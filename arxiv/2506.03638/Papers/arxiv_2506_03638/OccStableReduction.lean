module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, J B Krishnashree,
   Girija Limaye, Meghana Nasre, "Stability Notions for Hospital Residents with Sizes",
   arXiv:2506.03638, https://arxiv.org/abs/2506.03638. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03638.CSMTICheck
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Section 3 Reduction: `(3,3)-COM-SMTI` to Bounded Occupancy-Stable HRS

This module defines the polynomial-time reduction of Section 3 (`main.tex:315-403`, Figure 3 /
`fig:mssm_reduction`) from `(3,3)-COM-SMTI` to bounded HRS instances (`s ≤ 2`, `q ≤ 2`, preference
list lengths `≤ 4`), proves its validity, boundedness, explicit gadget lookup lemmas, and
polynomial-time computability.

## Main definitions

* `Papers.arxiv_2506_03638.occAgentBase`, `occHospBase`: gadget block base indices for man `k`.
* `Papers.arxiv_2506_03638.csmtiToOccHRSCore`, `csmtiToOccHRS`: Section 3 reduction from
  `RawCSMTI` to `RawHRS`.
* `Papers.arxiv_2506_03638.occNoInstance`: canonical bounded NO-instance of
  `BoundedAgentPerfectOccStableHRS`.

## Main results

* `Papers.arxiv_2506_03638.csmtiToOccHRSCore_isValid`: validity of the reduced HRS instance.
* `Papers.arxiv_2506_03638.csmtiToOccHRSCore_isBounded24`: parameter bounds (`s ≤ 2`, `q ≤ 2`,
  preference lengths `≤ 4`).
* `Papers.arxiv_2506_03638.computableInPolyTime_csmtiToOccHRS`: polynomial-time computability.
-/

public section

namespace Papers.arxiv_2506_03638

open Cslib.Algorithms.Lean.StableMatching Turing.MultiTapeTM

/-! ### Section 3 Gadget Construction (`fig:mssm_reduction`) -/

/-- Starting agent ID for man `k`'s gadget in the Section 3 reduction (`6` agents per tied man,
`2` agents per strict man). -/
@[expose] def occAgentBase (I : RawCSMTI) (k : ℕ) : ℕ :=
  manOffset 6 2 I k

/-- Starting hospital ID for man `k`'s gadget in the Section 3 reduction (`n` woman hospitals
followed by `4` hospitals per tied man and `1` hospital per strict man). -/
@[expose] def occHospBase (I : RawCSMTI) (k : ℕ) : ℕ :=
  I.womanPref.length + manOffset 4 1 I k

/-- Agent preference lists in man `k`'s Section 3 gadget (`main.tex:343-380`). -/
@[expose] def occManAgentPrefs (I : RawCSMTI) (k : ℕ) : List (List ℕ) :=
  let H := occHospBase I k
  match I.manPref.getD k default with
  | .tied w_a w_b =>
    [[H, w_a, H + 2], [H + 1, w_b, H + 3], [H, H + 1], [H + 1, H], [H + 2], [H + 3]]
  | .strict w_e w_f w_g =>
    [[w_e, w_f, w_g, H], [H]]

/-- Agent sizes in man `k`'s Section 3 gadget (`main.tex:317-319`). -/
@[expose] def occManAgentSizes (I : RawCSMTI) (k : ℕ) : List ℕ :=
  if (I.manPref.getD k default).isTied then [2, 2, 1, 1, 1, 1] else [2, 1]

/-- Hospital preference lists in man `k`'s Section 3 gadget (`main.tex:359-390`). -/
@[expose] def occManHospPrefs (I : RawCSMTI) (k : ℕ) : List (List ℕ) :=
  let A := occAgentBase I k
  if (I.manPref.getD k default).isTied then
    [[A + 3, A, A + 2], [A + 2, A + 1, A + 3], [A + 4, A], [A + 5, A + 1]]
  else
    [[A + 1, A]]

/-- Hospital capacities in man `k`'s Section 3 gadget (all capacities equal `2`). -/
@[expose] def occManHospCaps (I : RawCSMTI) (k : ℕ) : List ℕ :=
  if (I.manPref.getD k default).isTied then [2, 2, 2, 2] else [2]

/-- Core Section 3 reduction mapping a valid `(3,3)-COM-SMTI` instance `I` to the bounded HRS
instance `G` of `main.tex:315-401`. -/
@[expose] def csmtiToOccHRSCore (I : RawCSMTI) : RawHRS where
  numAgents := manOffset 6 2 I I.manPref.length
  numHospitals := I.womanPref.length + manOffset 4 1 I I.manPref.length
  agentPref := (List.range I.manPref.length).flatMap (occManAgentPrefs I)
  hospPref :=
    (List.range I.womanPref.length).map (womanHospPref 6 2 I) ++
    (List.range I.manPref.length).flatMap (occManHospPrefs I)
  agentSize := (List.range I.manPref.length).flatMap (occManAgentSizes I)
  hospCap :=
    List.replicate I.womanPref.length 2 ++
    (List.range I.manPref.length).flatMap (occManHospCaps I)

/-- Canonical bounded valid NO-instance for `BoundedAgentPerfectOccStableHRS`: two size-2 agents
competing for one capacity-2 hospital (cannot match both agents). -/
@[expose] def occNoInstance : RawHRS where
  numAgents := 2
  numHospitals := 1
  agentPref := [[0], [0]]
  hospPref := [[0, 1]]
  agentSize := [2, 2]
  hospCap := [2]

/-- Total Section 3 reduction from `RawCSMTI` to `RawHRS`, guarding validity with
`csmtiSyntaxCheck`. -/
@[expose] def csmtiToOccHRS (I : RawCSMTI) : RawHRS :=
  if csmtiSyntaxCheck I then csmtiToOccHRSCore I else occNoInstance

/-- Offset formula for `occAgentBase`. -/
theorem occAgentBase_eq_offset (I : RawCSMTI) (k : ℕ) :
    occAgentBase I k = manOffset 6 2 I k := rfl

/-- Offset formula for `occHospBase`. -/
theorem occHospBase_eq_offset (I : RawCSMTI) (k : ℕ) :
    occHospBase I k = I.womanPref.length + manOffset 4 1 I k := rfl

/-- Every man-gadget hospital base is at least `I.womanPref.length`. -/
theorem occHospBase_ge_womanPref (I : RawCSMTI) (k : ℕ) :
    I.womanPref.length ≤ occHospBase I k := Nat.le_add_right _ _

/-- Agent count of `csmtiToOccHRSCore I`. -/
theorem csmtiToOccHRSCore_numAgents (I : RawCSMTI) :
    (csmtiToOccHRSCore I).numAgents = manOffset 6 2 I I.manPref.length := rfl

/-- Hospital count of `csmtiToOccHRSCore I`. -/
theorem csmtiToOccHRSCore_numHospitals (I : RawCSMTI) :
    (csmtiToOccHRSCore I).numHospitals =
      I.womanPref.length + manOffset 4 1 I I.manPref.length := rfl

/-- Evaluation of `csmtiToOccHRS` when `csmtiSyntaxCheck I = true`. -/
theorem csmtiToOccHRS_of_check {I : RawCSMTI} (h : csmtiSyntaxCheck I = true) :
    csmtiToOccHRS I = csmtiToOccHRSCore I := by
  unfold csmtiToOccHRS; simp [h]

/-- Evaluation of `csmtiToOccHRS` when `csmtiSyntaxCheck I = false`. -/
theorem csmtiToOccHRS_of_not_check {I : RawCSMTI} (h : csmtiSyntaxCheck I = false) :
    csmtiToOccHRS I = occNoInstance := by
  unfold csmtiToOccHRS; simp [h]

/-- Agent preference block of a tied man in Section 3. -/
theorem occManAgentPrefs_of_tied (I : RawCSMTI) {k wa wb : ℕ}
    (h : I.manPref.getD k default = .tied wa wb) :
    occManAgentPrefs I k =
      let H := occHospBase I k
      [[H, wa, H + 2], [H + 1, wb, H + 3], [H, H + 1], [H + 1, H], [H + 2], [H + 3]] := by
  unfold occManAgentPrefs; rw [h]

/-- Agent preference block of a strict man in Section 3. -/
theorem occManAgentPrefs_of_strict (I : RawCSMTI) {k we wf wg : ℕ}
    (h : I.manPref.getD k default = .strict we wf wg) :
    occManAgentPrefs I k = [[we, wf, wg, occHospBase I k], [occHospBase I k]] := by
  unfold occManAgentPrefs; rw [h]

/-- Agent size block of a tied man in Section 3. -/
theorem occManAgentSizes_of_tied (I : RawCSMTI) {k wa wb : ℕ}
    (h : I.manPref.getD k default = .tied wa wb) :
    occManAgentSizes I k = [2, 2, 1, 1, 1, 1] := by
  unfold occManAgentSizes; rw [h]; rfl

/-- Agent size block of a strict man in Section 3. -/
theorem occManAgentSizes_of_strict (I : RawCSMTI) {k we wf wg : ℕ}
    (h : I.manPref.getD k default = .strict we wf wg) :
    occManAgentSizes I k = [2, 1] := by
  unfold occManAgentSizes; rw [h]; rfl

/-- Hospital preference block of a tied man in Section 3. -/
theorem occManHospPrefs_of_tied (I : RawCSMTI) {k wa wb : ℕ}
    (h : I.manPref.getD k default = .tied wa wb) :
    occManHospPrefs I k =
      let A := occAgentBase I k
      [[A + 3, A, A + 2], [A + 2, A + 1, A + 3], [A + 4, A], [A + 5, A + 1]] := by
  unfold occManHospPrefs; rw [h]; rfl

/-- Hospital preference block of a strict man in Section 3. -/
theorem occManHospPrefs_of_strict (I : RawCSMTI) {k we wf wg : ℕ}
    (h : I.manPref.getD k default = .strict we wf wg) :
    occManHospPrefs I k = [[occAgentBase I k + 1, occAgentBase I k]] := by
  unfold occManHospPrefs; rw [h]; rfl

/-! ### Lookup Lemmas for `csmtiToOccHRSCore` -/

private theorem length_occManAgentPrefs (I : RawCSMTI) (k : ℕ) :
    (occManAgentPrefs I k).length = manBlockSize 6 2 I k := by
  cases h : I.manPref.getD k default with
  | tied _ _ => rw [occManAgentPrefs_of_tied I h, manBlockSize_of_tied _ _ _ h]; rfl
  | strict _ _ _ => rw [occManAgentPrefs_of_strict I h, manBlockSize_of_strict _ _ _ h]; rfl

private theorem length_occManAgentSizes (I : RawCSMTI) (k : ℕ) :
    (occManAgentSizes I k).length = manBlockSize 6 2 I k := by
  cases h : I.manPref.getD k default with
  | tied _ _ => rw [occManAgentSizes_of_tied I h, manBlockSize_of_tied _ _ _ h]; rfl
  | strict _ _ _ => rw [occManAgentSizes_of_strict I h, manBlockSize_of_strict _ _ _ h]; rfl

private theorem length_occManHospPrefs (I : RawCSMTI) (k : ℕ) :
    (occManHospPrefs I k).length = manBlockSize 4 1 I k := by
  cases h : I.manPref.getD k default with
  | tied _ _ => rw [occManHospPrefs_of_tied I h, manBlockSize_of_tied _ _ _ h]; rfl
  | strict _ _ _ => rw [occManHospPrefs_of_strict I h, manBlockSize_of_strict _ _ _ h]; rfl

private theorem length_occManHospCaps (I : RawCSMTI) (k : ℕ) :
    (occManHospCaps I k).length = manBlockSize 4 1 I k := by
  cases h : I.manPref.getD k default with
  | tied _ _ => unfold occManHospCaps; rw [h, manBlockSize_of_tied _ _ _ h]; rfl
  | strict _ _ _ => unfold occManHospCaps; rw [h, manBlockSize_of_strict _ _ _ h]; rfl

/-- Lookup of an agent's preference list in `csmtiToOccHRSCore I`. -/
theorem occ_agentPref_getD (I : RawCSMTI) {k r : ℕ} (hk : k < I.manPref.length)
    (hr : r < manBlockSize 6 2 I k) :
    (csmtiToOccHRSCore I).agentPref.getD (occAgentBase I k + r) [] =
      (occManAgentPrefs I k).getD r [] :=
  getD_flatMap_manBlock 6 2 I (occManAgentPrefs I) [] (fun i _ => length_occManAgentPrefs I i)
    le_rfl hk hr

/-- Lookup of an agent's size in `csmtiToOccHRSCore I`. -/
theorem occ_agentSize_getD (I : RawCSMTI) {k r : ℕ} (hk : k < I.manPref.length)
    (hr : r < manBlockSize 6 2 I k) :
    (csmtiToOccHRSCore I).agentSize.getD (occAgentBase I k + r) 0 =
      (occManAgentSizes I k).getD r 0 :=
  getD_flatMap_manBlock 6 2 I (occManAgentSizes I) 0 (fun i _ => length_occManAgentSizes I i)
    le_rfl hk hr

/-- Lookup of a woman hospital's preference list in `csmtiToOccHRSCore I`. -/
theorem occ_hospPref_getD_woman (I : RawCSMTI) {w : ℕ} (hw : w < I.womanPref.length) :
    (csmtiToOccHRSCore I).hospPref.getD w [] = womanHospPref 6 2 I w := by
  have hlt : w < (csmtiToOccHRSCore I).hospPref.length := by
    simp only [csmtiToOccHRSCore, List.length_append, List.length_map, List.length_range]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [csmtiToOccHRSCore]
  rw [List.getElem_append_left (by simp [hw])]
  simp

/-- Lookup of a man-gadget hospital's preference list in `csmtiToOccHRSCore I`. -/
theorem occ_hospPref_getD_man (I : RawCSMTI) {k r : ℕ} (hk : k < I.manPref.length)
    (hr : r < manBlockSize 4 1 I k) :
    (csmtiToOccHRSCore I).hospPref.getD (occHospBase I k + r) [] =
      (occManHospPrefs I k).getD r [] := by
  have hlen2 : ((List.range I.manPref.length).flatMap (occManHospPrefs I)).length =
      manOffset 4 1 I I.manPref.length :=
    length_flatMap_manBlock 4 1 I (occManHospPrefs I) (fun i _ => length_occManHospPrefs I i) le_rfl
  have hlt2 : manOffset 4 1 I k + r < manOffset 4 1 I I.manPref.length := by
    have hs := manOffset_succ 4 1 I hk
    have hm := manOffset_mono 4 1 I (k₁ := k + 1) (k₂ := I.manPref.length) (by omega) le_rfl
    omega
  have hlt : occHospBase I k + r < (csmtiToOccHRSCore I).hospPref.length := by
    simp only [csmtiToOccHRSCore, occHospBase, List.length_append, List.length_map,
      List.length_range, hlen2]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [csmtiToOccHRSCore, occHospBase]
  have hge : ((List.range I.womanPref.length).map (womanHospPref 6 2 I)).length ≤
      I.womanPref.length + manOffset 4 1 I k + r := by simp; omega
  rw [List.getElem_append_right hge]
  have hsub : I.womanPref.length + manOffset 4 1 I k + r -
      ((List.range I.womanPref.length).map (womanHospPref 6 2 I)).length =
      manOffset 4 1 I k + r := by simp; omega
  have hget := getD_flatMap_manBlock 4 1 I (occManHospPrefs I) []
    (fun i _ => length_occManHospPrefs I i) le_rfl hk hr
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hget
  simpa only [hsub] using hget

/-- Every hospital in `csmtiToOccHRSCore I` has capacity `2`. -/
theorem occ_hospCap_getD (I : RawCSMTI) {h : ℕ} (hh : h < (csmtiToOccHRSCore I).numHospitals) :
    (csmtiToOccHRSCore I).hospCap.getD h 0 = 2 := by
  have hlen2 : ((List.range I.manPref.length).flatMap (occManHospCaps I)).length =
      manOffset 4 1 I I.manPref.length :=
    length_flatMap_manBlock 4 1 I (occManHospCaps I) (fun i _ => length_occManHospCaps I i) le_rfl
  have hlt : h < (csmtiToOccHRSCore I).hospCap.length := by
    simp only [csmtiToOccHRSCore, List.length_append, List.length_replicate, hlen2] at hh ⊢
    exact hh
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [csmtiToOccHRSCore]
  by_cases hw : h < I.womanPref.length
  · rw [List.getElem_append_left (by simp [hw])]
    simp
  · have hge : (List.replicate I.womanPref.length 2).length ≤ h := by simp; omega
    rw [List.getElem_append_right hge]
    have hsub_lt : h - (List.replicate I.womanPref.length 2).length <
        manOffset 4 1 I I.manPref.length := by
      simp only [csmtiToOccHRSCore] at hh; simp; omega
    obtain ⟨k, hk, r, hr, heq⟩ := exists_manBlock_of_lt 4 1 I le_rfl hsub_lt
    have hget := getD_flatMap_manBlock 4 1 I (occManHospCaps I) 0
      (fun i _ => length_occManHospCaps I i) le_rfl hk hr
    have hget' : ((List.range I.manPref.length).flatMap (occManHospCaps I)).getD
        (h - (List.replicate I.womanPref.length 2).length) 0 = (occManHospCaps I k).getD r 0 := by
      rwa [heq]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hget'
    rw [hget']
    unfold occManHospCaps
    cases hmp : I.manPref.getD k default with
    | tied _ _ =>
      rw [manBlockSize_of_tied _ _ _ hmp] at hr
      simp only [ManPref.isTied_tied, ↓reduceIte]
      interval_cases r <;> rfl
    | strict _ _ _ =>
      rw [manBlockSize_of_strict _ _ _ hmp] at hr
      simp only [ManPref.isTied_strict, Bool.false_eq_true, ↓reduceIte]
      interval_cases r; rfl

/-- Bound on man `k`'s agent block inside `(csmtiToOccHRSCore I).numAgents`. -/
theorem occAgentBase_add_lt (I : RawCSMTI) {k r : ℕ} (hk : k < I.manPref.length)
    (hr : r < manBlockSize 6 2 I k) :
    occAgentBase I k + r < (csmtiToOccHRSCore I).numAgents := by
  have hs := manOffset_succ 6 2 I hk
  have hm := manOffset_mono 6 2 I (k₁ := k + 1) (k₂ := I.manPref.length) (by omega) le_rfl
  change manOffset 6 2 I k + r < manOffset 6 2 I I.manPref.length
  omega

/-- Bound on man `k`'s hospital block inside `(csmtiToOccHRSCore I).numHospitals`. -/
theorem occHospBase_add_lt (I : RawCSMTI) {k r : ℕ} (hk : k < I.manPref.length)
    (hr : r < manBlockSize 4 1 I k) :
    occHospBase I k + r < (csmtiToOccHRSCore I).numHospitals := by
  have hs := manOffset_succ 4 1 I hk
  have hm := manOffset_mono 4 1 I (k₁ := k + 1) (k₂ := I.manPref.length) (by omega) le_rfl
  change I.womanPref.length + manOffset 4 1 I k + r <
    I.womanPref.length + manOffset 4 1 I I.manPref.length
  omega

/-! ### Validity and Boundedness of `csmtiToOccHRSCore` -/

/-- For every valid `(3,3)-COM-SMTI` instance `I`, `csmtiToOccHRSCore I` is a valid `RawHRS`. -/
theorem csmtiToOccHRSCore_isValid (I : RawCSMTI) (hI : I.IsValid) :
    (csmtiToOccHRSCore I).IsValid := by
  have hmlen : I.manPref.length = I.num := hI.manPref_length
  have hwlen : I.womanPref.length = I.num := hI.womanPref_length
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact length_flatMap_manBlock 6 2 I (occManAgentPrefs I)
      (fun i _ => length_occManAgentPrefs I i) le_rfl
  · simp only [csmtiToOccHRSCore, List.length_append, List.length_map, List.length_range,
      length_flatMap_manBlock 4 1 I (occManHospPrefs I) (fun i _ => length_occManHospPrefs I i)
        le_rfl]
  · exact length_flatMap_manBlock 6 2 I (occManAgentSizes I)
      (fun i _ => length_occManAgentSizes I i) le_rfl
  · simp only [csmtiToOccHRSCore, List.length_append, List.length_replicate,
      length_flatMap_manBlock 4 1 I (occManHospCaps I) (fun i _ => length_occManHospCaps I i)
        le_rfl]
  · intro a ha
    obtain ⟨k, hk, r, hr, rfl⟩ := exists_manBlock_of_lt 6 2 I le_rfl ha
    change 0 < (csmtiToOccHRSCore I).agentSize.getD (occAgentBase I k + r) 0
    rw [occ_agentSize_getD I hk hr]
    cases hmp : I.manPref.getD k default with
    | tied _ _ =>
      rw [occManAgentSizes_of_tied I hmp]; rw [manBlockSize_of_tied _ _ _ hmp] at hr
      interval_cases r <;> decide
    | strict _ _ _ =>
      rw [occManAgentSizes_of_strict I hmp]; rw [manBlockSize_of_strict _ _ _ hmp] at hr
      interval_cases r <;> decide
  · intro h hh
    rw [occ_hospCap_getD I hh]; decide
  · intro a ha
    obtain ⟨k, hk, r, hr, rfl⟩ := exists_manBlock_of_lt 6 2 I le_rfl ha
    change ((csmtiToOccHRSCore I).agentPref.getD (occAgentBase I k + r) []).Nodup
    rw [occ_agentPref_getD I hk hr]
    have hmv := hI.manPref_valid k (by omega)
    have hHge : I.num ≤ occHospBase I k := by simp [occHospBase, hwlen]
    cases hmp : I.manPref.getD k default with
    | tied wa wb =>
      rw [occManAgentPrefs_of_tied I hmp]; rw [manBlockSize_of_tied _ _ _ hmp] at hr
      simp only [hmp, ManPref.women_tied, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, List.nodup_nil, and_true, forall_eq_or_imp, forall_eq] at hmv
      interval_cases r <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] <;>
        repeat' (first | omega | trivial | constructor)
    | strict we wf wg =>
      rw [occManAgentPrefs_of_strict I hmp]; rw [manBlockSize_of_strict _ _ _ hmp] at hr
      simp only [hmp, ManPref.women_strict, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, List.nodup_nil, and_true, forall_eq_or_imp, forall_eq] at hmv
      interval_cases r <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] <;>
        repeat' (first | omega | trivial | constructor)
  · intro h hh
    by_cases hw : h < I.womanPref.length
    · rw [occ_hospPref_getD_woman I hw]
      exact womanHospPref_nodup 6 2 (by decide) (by decide) I hI (by omega)
    · have hsub : h - I.womanPref.length < manOffset 4 1 I I.manPref.length := by
        simp only [csmtiToOccHRSCore] at hh; omega
      obtain ⟨k, hk, r, hr, heq⟩ := exists_manBlock_of_lt 4 1 I le_rfl hsub
      have hh_eq : h = occHospBase I k + r := by simp only [occHospBase]; omega
      rw [hh_eq, occ_hospPref_getD_man I hk hr]
      cases hmp : I.manPref.getD k default with
      | tied _ _ =>
        rw [occManHospPrefs_of_tied I hmp]; rw [manBlockSize_of_tied _ _ _ hmp] at hr
        interval_cases r <;>
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] <;>
          repeat' (first | omega | trivial | constructor)
      | strict _ _ _ =>
        rw [occManHospPrefs_of_strict I hmp]; rw [manBlockSize_of_strict _ _ _ hmp] at hr
        interval_cases r
        simp only [List.getD_cons_zero, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          or_false, not_false_eq_true, List.nodup_nil, and_true]
        omega
  · intro a ha h hh
    obtain ⟨k, hk, r, hr, rfl⟩ := exists_manBlock_of_lt 6 2 I le_rfl ha
    change h ∈ (csmtiToOccHRSCore I).agentPref.getD (occAgentBase I k + r) [] at hh
    rw [occ_agentPref_getD I hk hr] at hh
    have hmv := hI.manPref_valid k (by omega)
    cases hmp : I.manPref.getD k default with
    | tied wa wb =>
      rw [occManAgentPrefs_of_tied I hmp] at hh; rw [manBlockSize_of_tied _ _ _ hmp] at hr
      simp only [hmp, ManPref.women_tied, forall_eq_or_imp, forall_eq, List.mem_cons,
        List.not_mem_nil, or_false] at hmv
      have hbh : manBlockSize 4 1 I k = 4 := manBlockSize_of_tied 4 1 I hmp
      have hH0 := occHospBase_add_lt I hk (r := 0) (by omega)
      have hH1 := occHospBase_add_lt I hk (r := 1) (by omega)
      have hH2 := occHospBase_add_lt I hk (r := 2) (by omega)
      have hH3 := occHospBase_add_lt I hk (r := 3) (by omega)
      have hNle : I.num ≤ (csmtiToOccHRSCore I).numHospitals := by
        simp only [csmtiToOccHRSCore, hwlen]; omega
      interval_cases r <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
          or_false] at hh <;>
        omega
    | strict we wf wg =>
      rw [occManAgentPrefs_of_strict I hmp] at hh; rw [manBlockSize_of_strict _ _ _ hmp] at hr
      simp only [hmp, ManPref.women_strict, forall_eq_or_imp, forall_eq, List.mem_cons,
        List.not_mem_nil, or_false] at hmv
      have hbh : manBlockSize 4 1 I k = 1 := manBlockSize_of_strict 4 1 I hmp
      have hH0 := occHospBase_add_lt I hk (r := 0) (by omega)
      have hNle : I.num ≤ (csmtiToOccHRSCore I).numHospitals := by
        simp only [csmtiToOccHRSCore, hwlen]; omega
      interval_cases r <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
          or_false] at hh <;>
        omega
  · intro h hh a ha
    by_cases hw : h < I.womanPref.length
    · rw [occ_hospPref_getD_woman I hw] at ha
      have hlt := womanHospPref_lt 6 2 (by decide) (by decide) I hI (by omega) ha
      simpa only [csmtiToOccHRSCore, hmlen] using hlt
    · have hsub : h - I.womanPref.length < manOffset 4 1 I I.manPref.length := by
        simp only [csmtiToOccHRSCore] at hh; omega
      obtain ⟨k, hk, r, hr, heq⟩ := exists_manBlock_of_lt 4 1 I le_rfl hsub
      have hh_eq : h = occHospBase I k + r := by simp only [occHospBase]; omega
      rw [hh_eq, occ_hospPref_getD_man I hk hr] at ha
      cases hmp : I.manPref.getD k default with
      | tied wa wb =>
        rw [occManHospPrefs_of_tied I hmp] at ha; rw [manBlockSize_of_tied _ _ _ hmp] at hr
        have hba : manBlockSize 6 2 I k = 6 := manBlockSize_of_tied 6 2 I hmp
        have hA : ∀ j < 6, occAgentBase I k + j < (csmtiToOccHRSCore I).numAgents := fun j hj =>
          occAgentBase_add_lt I hk (r := j) (by omega)
        have h0 := hA 0 (by decide); have h1 := hA 1 (by decide); have h2 := hA 2 (by decide)
        have h3 := hA 3 (by decide); have h4 := hA 4 (by decide); have h5 := hA 5 (by decide)
        interval_cases r <;>
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
            or_false] at ha <;>
          omega
      | strict we wf wg =>
        rw [occManHospPrefs_of_strict I hmp] at ha; rw [manBlockSize_of_strict _ _ _ hmp] at hr
        have hba : manBlockSize 6 2 I k = 2 := manBlockSize_of_strict 6 2 I hmp
        have h0 := occAgentBase_add_lt I hk (r := 0) (by omega)
        have h1 := occAgentBase_add_lt I hk (r := 1) (by omega)
        interval_cases r
        simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at ha
        omega
  · intro a ha h hh
    obtain ⟨k₁, hk₁, r₁, hr₁, rfl⟩ := exists_manBlock_of_lt 6 2 I le_rfl ha
    change h ∈ (csmtiToOccHRSCore I).agentPref.getD (occAgentBase I k₁ + r₁) [] ↔
      occAgentBase I k₁ + r₁ ∈ (csmtiToOccHRSCore I).hospPref.getD h []
    rw [occ_agentPref_getD I hk₁ hr₁]
    by_cases hw : h < I.womanPref.length
    · rw [occ_hospPref_getD_woman I hw, womanHospPref_eq_map, List.mem_map]
      have hHge : I.womanPref.length ≤ occHospBase I k₁ := by simp [occHospBase]
      have hmv := hI.manPref_valid k₁ (by omega)
      have hmut := hI.mutual_accept k₁ (by omega) h (by omega)
      have hinj_eq : ∀ m ∈ I.womanPref.getD h [],
          manAgentForWoman 6 2 I h m = occAgentBase I k₁ + r₁ ↔
            m = k₁ ∧
              match I.manPref.getD k₁ default with
              | .strict _ _ _ => r₁ = 0
              | .tied wa _ => (h = wa ∧ r₁ = 0) ∨ (h ≠ wa ∧ r₁ = 1) := by
        intro m hm
        have hm_lt : m < I.manPref.length := by
          rw [hmlen]; exact (hI.womanPref_valid h (by omega)).2.2 m hm
        constructor
        · intro heq
          have hdec : ∃ r' < manBlockSize 6 2 I m,
              manAgentForWoman 6 2 I h m = manOffset 6 2 I m + r' ∧
              match I.manPref.getD m default with
              | .strict _ _ _ => r' = 0
              | .tied wa _ => (h = wa ∧ r' = 0) ∨ (h ≠ wa ∧ r' = 1) := by
            cases hmp' : I.manPref.getD m default with
            | strict _ _ _ =>
              exact ⟨0, by rw [manBlockSize_of_strict _ _ _ hmp']; omega,
                by rw [manAgentForWoman_of_strict _ _ _ hmp']; simp, rfl⟩
            | tied wa _ =>
              by_cases hwa : h = wa
              · exact ⟨0, by rw [manBlockSize_of_tied _ _ _ hmp']; omega,
                  by rw [manAgentForWoman_of_tied_left _ _ _ hmp' hwa]; simp, Or.inl ⟨hwa, rfl⟩⟩
              · exact ⟨1, by rw [manBlockSize_of_tied _ _ _ hmp']; omega,
                  by rw [manAgentForWoman_of_tied_right _ _ _ hmp' hwa], Or.inr ⟨hwa, rfl⟩⟩
          obtain ⟨r', hr', hform, hcond⟩ := hdec
          have hu := manBlock_unique 6 2 I hm_lt hk₁ hr' hr₁ (hform.symm.trans heq)
          obtain ⟨rfl, rfl⟩ := hu
          exact ⟨rfl, hcond⟩
        · rintro ⟨hm_eq, hcond⟩
          subst hm_eq
          unfold occAgentBase
          cases hmp : I.manPref.getD m default with
          | strict _ _ _ =>
            simp only [hmp] at hcond; subst hcond
            rw [manAgentForWoman_of_strict _ _ _ hmp]; simp
          | tied wa wb =>
            simp only [hmp] at hcond
            rcases hcond with ⟨rfl, rfl⟩ | ⟨hne, rfl⟩
            · rw [manAgentForWoman_of_tied_left _ _ _ hmp rfl]; simp
            · rw [manAgentForWoman_of_tied_right _ _ _ hmp hne]
      cases hmp : I.manPref.getD k₁ default with
      | tied wa wb =>
        rw [occManAgentPrefs_of_tied I hmp]; rw [manBlockSize_of_tied _ _ _ hmp] at hr₁
        simp only [hmp, ManPref.women_tied, List.mem_cons, List.not_mem_nil, or_false] at hmv hmut
        interval_cases r₁ <;>
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
            or_false]
        · constructor
          · intro hmem
            have hwa : h = wa := by omega
            subst hwa
            exact ⟨k₁, hmut.1 (Or.inl rfl), (hinj_eq k₁ (hmut.1 (Or.inl rfl))).2
              ⟨rfl, by rw [hmp]; exact Or.inl ⟨rfl, rfl⟩⟩⟩
          · rintro ⟨m, hm, heq⟩
            obtain ⟨rfl, hcond⟩ := (hinj_eq m hm).1 heq
            simp only [hmp] at hcond
            rcases hcond with ⟨rfl, _⟩ | ⟨_, hbad⟩
            · exact Or.inr (Or.inl rfl)
            · omega
        · constructor
          · intro hmem
            have hwb : h = wb := by omega
            subst hwb
            have hne : h ≠ wa := by omega
            exact ⟨k₁, hmut.1 (Or.inr rfl), (hinj_eq k₁ (hmut.1 (Or.inr rfl))).2
              ⟨rfl, by rw [hmp]; exact Or.inr ⟨hne, rfl⟩⟩⟩
          · rintro ⟨m, hm, heq⟩
            obtain ⟨rfl, hcond⟩ := (hinj_eq m hm).1 heq
            simp only [hmp] at hcond
            have hwb : h = wa ∨ h = wb := hmut.2 hm
            rcases hcond with ⟨_, hbad⟩ | ⟨hne, _⟩
            · omega
            · exact Or.inr (Or.inl (by omega))
        · constructor
          · intro hmem; omega
          · rintro ⟨m, hm, heq⟩
            obtain ⟨rfl, hcond⟩ := (hinj_eq m hm).1 heq
            simp only [hmp] at hcond; omega
        · constructor
          · intro hmem; omega
          · rintro ⟨m, hm, heq⟩
            obtain ⟨rfl, hcond⟩ := (hinj_eq m hm).1 heq
            simp only [hmp] at hcond; omega
        · constructor
          · intro hmem; omega
          · rintro ⟨m, hm, heq⟩
            obtain ⟨rfl, hcond⟩ := (hinj_eq m hm).1 heq
            simp only [hmp] at hcond; omega
        · constructor
          · intro hmem; omega
          · rintro ⟨m, hm, heq⟩
            obtain ⟨rfl, hcond⟩ := (hinj_eq m hm).1 heq
            simp only [hmp] at hcond; omega
      | strict we wf wg =>
        rw [occManAgentPrefs_of_strict I hmp]; rw [manBlockSize_of_strict _ _ _ hmp] at hr₁
        simp only [hmp, ManPref.women_strict, List.mem_cons, List.not_mem_nil, or_false] at hmv hmut
        interval_cases r₁ <;>
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
            or_false]
        · constructor
          · intro hmem
            have hw3 : h = we ∨ h = wf ∨ h = wg := by omega
            exact ⟨k₁, hmut.1 hw3, (hinj_eq k₁ (hmut.1 hw3)).2 ⟨rfl, by simp only [hmp]⟩⟩
          · rintro ⟨m, hm, heq⟩
            obtain ⟨rfl, _⟩ := (hinj_eq m hm).1 heq
            rcases hmut.2 hm with rfl | rfl | rfl <;> simp
        · constructor
          · intro hmem; omega
          · rintro ⟨m, hm, heq⟩
            obtain ⟨rfl, hcond⟩ := (hinj_eq m hm).1 heq
            simp only [hmp] at hcond; omega
    · -- Man gadget hospital h = occHospBase I k₂ + r₂
      have hsub : h - I.womanPref.length < manOffset 4 1 I I.manPref.length := by
        simp only [csmtiToOccHRSCore] at hh; omega
      obtain ⟨k₂, hk₂, r₂, hr₂, heq⟩ := exists_manBlock_of_lt 4 1 I le_rfl hsub
      have hh_eq : h = occHospBase I k₂ + r₂ := by simp only [occHospBase]; omega
      rw [hh_eq, occ_hospPref_getD_man I hk₂ hr₂]
      have hHge : I.num ≤ occHospBase I k₂ := by simp [occHospBase, hwlen]
      have hmv₁ := hI.manPref_valid k₁ (by omega)
      by_cases hk_eq : k₁ = k₂
      · subst hk_eq
        cases hmp : I.manPref.getD k₁ default with
        | tied wa wb =>
          rw [occManAgentPrefs_of_tied I hmp, occManHospPrefs_of_tied I hmp]
          rw [manBlockSize_of_tied _ _ _ hmp] at hr₁ hr₂
          simp only [hmp, ManPref.women_tied, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq] at hmv₁
          rcases hmv₁ with ⟨_, ⟨hwa, hwb⟩, _⟩
          interval_cases r₁ <;> interval_cases r₂ <;>
            simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
              or_false, add_zero, Nat.add_right_cancel_iff, Nat.left_eq_add, Nat.add_eq_left,
              Nat.reduceEqDiff, or_true, true_or, false_or, iff_self] <;>
            (constructor <;> intro h' <;> first | exact False.elim h' | omega)
        | strict we wf wg =>
          rw [occManAgentPrefs_of_strict I hmp, occManHospPrefs_of_strict I hmp]
          rw [manBlockSize_of_strict _ _ _ hmp] at hr₁ hr₂
          interval_cases r₁ <;> interval_cases r₂ <;>
            simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
              or_false, add_zero, Nat.left_eq_add, Nat.add_eq_left,
              Nat.reduceEqDiff, or_true, iff_self]
      · -- k₁ ≠ k₂: neither side holds by manBlock_unique!
        have hdisjH : ∀ u < manBlockSize 4 1 I k₁,
            occHospBase I k₂ + r₂ ≠ occHospBase I k₁ + u := by
          intro u hu heqH
          simp only [occHospBase] at heqH
          have := (manBlock_unique 4 1 I hk₂ hk₁ hr₂ hu (by omega)).1
          exact hk_eq this.symm
        have hdisjA : ∀ u < manBlockSize 6 2 I k₂,
            occAgentBase I k₁ + r₁ ≠ occAgentBase I k₂ + u := by
          intro u hu heqA
          have := (manBlock_unique 6 2 I hk₁ hk₂ hr₁ hu heqA).1
          exact hk_eq this
        constructor
        · intro hmem
          exfalso
          cases hmp : I.manPref.getD k₁ default with
          | tied wa wb =>
            rw [occManAgentPrefs_of_tied I hmp] at hmem; rw [manBlockSize_of_tied _ _ _ hmp] at hr₁
            simp only [hmp, ManPref.women_tied, forall_eq_or_imp, forall_eq, List.mem_cons,
              List.not_mem_nil, or_false] at hmv₁
            have hbh : manBlockSize 4 1 I k₁ = 4 := manBlockSize_of_tied 4 1 I hmp
            have h0 := hdisjH 0 (by omega)
            have h1 := hdisjH 1 (by omega)
            have h2 := hdisjH 2 (by omega)
            have h3 := hdisjH 3 (by omega)
            interval_cases r₁ <;>
              simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
                or_false] at hmem <;>
              omega
          | strict we wf wg =>
            rw [occManAgentPrefs_of_strict I hmp] at hmem
            rw [manBlockSize_of_strict _ _ _ hmp] at hr₁
            simp only [hmp, ManPref.women_strict, forall_eq_or_imp, forall_eq, List.mem_cons,
              List.not_mem_nil, or_false] at hmv₁
            have hbh : manBlockSize 4 1 I k₁ = 1 := manBlockSize_of_strict 4 1 I hmp
            have h0 := hdisjH 0 (by omega)
            interval_cases r₁ <;>
              simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
                or_false] at hmem <;>
              omega
        · intro hmem
          exfalso
          cases hmp : I.manPref.getD k₂ default with
          | tied wa wb =>
            rw [occManHospPrefs_of_tied I hmp] at hmem; rw [manBlockSize_of_tied _ _ _ hmp] at hr₂
            have hba : manBlockSize 6 2 I k₂ = 6 := manBlockSize_of_tied 6 2 I hmp
            have h0 := hdisjA 0 (by omega); have h1 := hdisjA 1 (by omega)
            have h2 := hdisjA 2 (by omega); have h3 := hdisjA 3 (by omega)
            have h4 := hdisjA 4 (by omega); have h5 := hdisjA 5 (by omega)
            interval_cases r₂ <;>
              simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
                or_false] at hmem <;>
              omega
          | strict we wf wg =>
            rw [occManHospPrefs_of_strict I hmp] at hmem
            rw [manBlockSize_of_strict _ _ _ hmp] at hr₂
            have hba : manBlockSize 6 2 I k₂ = 2 := manBlockSize_of_strict 6 2 I hmp
            have h0 := hdisjA 0 (by omega); have h1 := hdisjA 1 (by omega)
            interval_cases r₂
            simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hmem
            omega

/-- Every valid `(3,3)-COM-SMTI` instance reduces to a bounded (`s ≤ 2`, `q ≤ 2`, preference
lengths `≤ 4`) HRS instance (`thm:occ_stable_hardness`). -/
theorem csmtiToOccHRSCore_isBounded24 (I : RawCSMTI) (hI : I.IsValid) :
    ((csmtiToOccHRSCore I).toHRSInstance (csmtiToOccHRSCore_isValid I hI)).IsBounded24 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    rw [RawHRS.agentSize_toHRSInstance]
    obtain ⟨k, hk, r, hr, heq⟩ := exists_manBlock_of_lt 6 2 I le_rfl a.isLt
    rw [show a.val = occAgentBase I k + r from heq, occ_agentSize_getD I hk hr]
    cases hmp : I.manPref.getD k default with
    | tied _ _ =>
      rw [occManAgentSizes_of_tied I hmp]; rw [manBlockSize_of_tied _ _ _ hmp] at hr
      interval_cases r <;> decide
    | strict _ _ _ =>
      rw [occManAgentSizes_of_strict I hmp]; rw [manBlockSize_of_strict _ _ _ hmp] at hr
      interval_cases r <;> decide
  · intro h
    rw [RawHRS.hospCap_toHRSInstance, occ_hospCap_getD I h.isLt]
  · intro a
    rw [RawHRS.length_toHRSInstance_agentPref]
    obtain ⟨k, hk, r, hr, heq⟩ := exists_manBlock_of_lt 6 2 I le_rfl a.isLt
    rw [show a.val = occAgentBase I k + r from heq, occ_agentPref_getD I hk hr]
    cases hmp : I.manPref.getD k default with
    | tied _ _ =>
      rw [occManAgentPrefs_of_tied I hmp]; rw [manBlockSize_of_tied _ _ _ hmp] at hr
      interval_cases r <;> simp
    | strict _ _ _ =>
      rw [occManAgentPrefs_of_strict I hmp]; rw [manBlockSize_of_strict _ _ _ hmp] at hr
      interval_cases r <;> simp
  · intro h
    rw [RawHRS.length_toHRSInstance_hospPref]
    by_cases hw : h.val < I.womanPref.length
    · rw [occ_hospPref_getD_woman I hw, womanHospPref_eq_map, List.length_map]
      have hlen := (hI.womanPref_valid h.val (by rw [← hI.womanPref_length]; exact hw)).1
      omega
    · have hsub : h.val - I.womanPref.length < manOffset 4 1 I I.manPref.length := by
        have hlt := h.isLt; simp only [csmtiToOccHRSCore] at hlt; omega
      obtain ⟨k, hk, r, hr, heq⟩ := exists_manBlock_of_lt 4 1 I le_rfl hsub
      have hh_eq : h.val = occHospBase I k + r := by simp only [occHospBase]; omega
      rw [hh_eq, occ_hospPref_getD_man I hk hr]
      cases hmp : I.manPref.getD k default with
      | tied _ _ =>
        rw [occManHospPrefs_of_tied I hmp]; rw [manBlockSize_of_tied _ _ _ hmp] at hr
        interval_cases r <;> simp
      | strict _ _ _ =>
        rw [occManHospPrefs_of_strict I hmp]; rw [manBlockSize_of_strict _ _ _ hmp] at hr
        interval_cases r; simp

/-- `occNoInstance` is a valid `RawHRS`. -/
theorem occNoInstance_isValid : occNoInstance.IsValid := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; change a < 2 at ha; interval_cases a <;> decide
  · intro h hh; change h < 1 at hh; interval_cases h; decide
  · intro a ha; change a < 2 at ha; interval_cases a <;> decide
  · intro h hh; change h < 1 at hh; interval_cases h; decide
  · intro a ha h hh; change a < 2 at ha; change h < 1
    interval_cases a <;> simp [occNoInstance] at hh <;> omega
  · intro h hh a ha; change h < 1 at hh; change a < 2
    interval_cases h; simp [occNoInstance] at ha; omega
  · intro a ha h hh; change a < 2 at ha; change h < 1 at hh
    interval_cases a <;> interval_cases h <;> decide

/-- Sum of all agent sizes in `occNoInstance` is `4`. -/
theorem occNoInstance_sum_agentSize (hx : occNoInstance.IsValid) :
    ∑ a : Fin occNoInstance.numAgents, (occNoInstance.toHRSInstance hx).agentSize a = 4 := by
  simp only [RawHRS.agentSize_toHRSInstance]
  change ∑ a : Fin 2, occNoInstance.agentSize.getD a.val 0 = 4
  simp [Fin.sum_univ_two, occNoInstance]

/-- `occNoInstance` admits no $\mathcal{A}$-perfect occupancy-stable matching. -/
theorem occNoInstance_not_mem : occNoInstance ∉ BoundedAgentPerfectOccStableHRS := by
  rw [mem_boundedAgentPerfectOccStableHRS_iff]
  rintro ⟨hx, _, M, ⟨hM, _⟩, hperf⟩
  have hcap := hM.2 ⟨0, by decide⟩
  have ha0 : M.hospital ⟨0, by decide⟩ = some ⟨0, by decide⟩ := by
    obtain ⟨h, hh⟩ := Option.isSome_iff_exists.1 (hperf ⟨0, by decide⟩)
    have hlt : h.val < 1 := by simpa [occNoInstance] using h.isLt
    have h0 : h = ⟨0, by decide⟩ := Fin.ext (show h.val = 0 by omega)
    rwa [h0] at hh
  have ha1 : M.hospital ⟨1, by decide⟩ = some ⟨0, by decide⟩ := by
    obtain ⟨h, hh⟩ := Option.isSome_iff_exists.1 (hperf ⟨1, by decide⟩)
    have hlt : h.val < 1 := by simpa [occNoInstance] using h.isLt
    have h0 : h = ⟨0, by decide⟩ := Fin.ext (show h.val = 0 by omega)
    rwa [h0] at hh
  have hres : M.residents ⟨0, by decide⟩ = Finset.univ := by
    ext a
    simp only [ManyToOneMatching.mem_residents, Finset.mem_univ, iff_true]
    fin_cases a
    · exact ha0
    · exact ha1
  have hocc : (occNoInstance.toHRSInstance hx).occupancy M ⟨0, by decide⟩ = 4 := by
    change ∑ a ∈ M.residents ⟨0, by decide⟩, (occNoInstance.toHRSInstance hx).agentSize a = 4
    rw [hres]
    simp only [RawHRS.agentSize_toHRSInstance]
    change ∑ a : Fin 2, occNoInstance.agentSize.getD a.val 0 = 4
    simp [Fin.sum_univ_two, occNoInstance]
  have hq : (occNoInstance.toHRSInstance hx).hospCap ⟨0, by decide⟩ = 2 := by
    rw [RawHRS.hospCap_toHRSInstance]; rfl
  omega

/-! ### Polynomial-Time Computability of `csmtiToOccHRS` -/

private theorem computableInPolyTime_occHospBase :
    ComputableInPolyTime (fun p : RawCSMTI × ℕ => occHospBase p.1 p.2)
      (encPair encRawCSMTI encNat) encNat :=
  ComputableInPolyTime.binary_add.comp
    ((computableInPolyTime_toNat
        ((ComputableInPolyTime.length_list (encList encNat)).comp
          (computableInPolyTime_rawCSMTI_womanPref.comp (ComputableInPolyTime.fst _ _)))).prod
      (computableInPolyTime_manOffset 4 1))

private theorem computableInPolyTime_csmtiToOccHRSCore :
    ComputableInPolyTime csmtiToOccHRSCore encRawCSMTI encRawHRS := by
  have hmp := computableInPolyTime_rawCSMTI_manPref
  have hwp := computableInPolyTime_rawCSMTI_womanPref
  have hmlenU := (ComputableInPolyTime.length_list encManPref).comp hmp
  have hwlenU := (ComputableInPolyTime.length_list (encList encNat)).comp hwp
  have hmlenB := computableInPolyTime_toNat hmlenU
  have hwlenB := computableInPolyTime_toNat hwlenU
  have hmrange := computableInPolyTime_range_unary hmlenU
  have hwrange := computableInPolyTime_range_unary hwlenU
  have hnumA : ComputableInPolyTime (fun I : RawCSMTI => manOffset 6 2 I I.manPref.length)
      encRawCSMTI encNat :=
    (computableInPolyTime_manOffset 6 2).comp (ComputableInPolyTime.id'.prod hmlenB)
  have hnumH : ComputableInPolyTime
      (fun I : RawCSMTI => I.womanPref.length + manOffset 4 1 I I.manPref.length)
      encRawCSMTI encNat :=
    ComputableInPolyTime.binary_add.comp
      (hwlenB.prod ((computableInPolyTime_manOffset 4 1).comp
        (ComputableInPolyTime.id'.prod hmlenB)))
  have haddC : ∀ {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ} (c : ℕ),
      ComputableInPolyTime f encIn encNat →
      ComputableInPolyTime (fun x => f x + c) encIn encNat :=
    fun c hf => ComputableInPolyTime.binary_add.comp (hf.prod (ComputableInPolyTime.const c))
  have hmanAP : ComputableInPolyTime (fun p : RawCSMTI × ℕ => occManAgentPrefs p.1 p.2)
      (encPair encRawCSMTI encUnary) (encList (encList encNat)) := by
    have hI := ComputableInPolyTime.fst encRawCSMTI encUnary
    have hkU := ComputableInPolyTime.snd encRawCSMTI encUnary
    have hkB := computableInPolyTime_toNat hkU
    have hH := computableInPolyTime_occHospBase.comp (hI.prod hkB)
    have hget := ComputableInPolyTime.listGetDWithInput (hmp.comp hI) hkU default
    have hStrict : ComputableInPolyTime
        (fun q : (RawCSMTI × ℕ) × (ℕ × ℕ × ℕ) =>
          [[q.2.1, q.2.2.1, q.2.2.2, occHospBase q.1.1 q.1.2], [occHospBase q.1.1 q.1.2]])
        (encPair (encPair encRawCSMTI encUnary) (encPair encNat (encPair encNat encNat)))
        (encList (encList encNat)) := by
      have hH' := hH.comp (ComputableInPolyTime.fst (encPair encRawCSMTI encUnary)
        (encPair encNat (encPair encNat encNat)))
      have hsnd := ComputableInPolyTime.snd (encPair encRawCSMTI encUnary)
        (encPair encNat (encPair encNat encNat))
      have hw1 := (ComputableInPolyTime.fst encNat (encPair encNat encNat)).comp hsnd
      have hw2 := (ComputableInPolyTime.fst encNat encNat).comp
        ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hsnd)
      have hw3 := (ComputableInPolyTime.snd encNat encNat).comp
        ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hsnd)
      exact computableInPolyTime_list2
        (computableInPolyTime_list4 hw1 hw2 hw3 hH')
        (computableInPolyTime_list1 hH')
    have hTied : ComputableInPolyTime
        (fun q : (RawCSMTI × ℕ) × (ℕ × ℕ) =>
          let H := occHospBase q.1.1 q.1.2
          [[H, q.2.1, H + 2], [H + 1, q.2.2, H + 3], [H, H + 1], [H + 1, H], [H + 2], [H + 3]])
        (encPair (encPair encRawCSMTI encUnary) (encPair encNat encNat))
        (encList (encList encNat)) := by
      have hH' := hH.comp (ComputableInPolyTime.fst (encPair encRawCSMTI encUnary)
        (encPair encNat encNat))
      have hsnd := ComputableInPolyTime.snd (encPair encRawCSMTI encUnary) (encPair encNat encNat)
      have hwa := (ComputableInPolyTime.fst encNat encNat).comp hsnd
      have hwb := (ComputableInPolyTime.snd encNat encNat).comp hsnd
      exact computableInPolyTime_list6
        (computableInPolyTime_list3 hH' hwa (haddC 2 hH'))
        (computableInPolyTime_list3 (haddC 1 hH') hwb (haddC 3 hH'))
        (computableInPolyTime_list2 hH' (haddC 1 hH'))
        (computableInPolyTime_list2 (haddC 1 hH') hH')
        (computableInPolyTime_list1 (haddC 2 hH'))
        (computableInPolyTime_list1 (haddC 3 hH'))
    have hc := computableInPolyTime_manPref_cases hget hStrict hTied
    convert hc using 1
    funext p
    dsimp only [Function.comp_def, occManAgentPrefs]
    cases p.1.manPref.getD p.2 default <;> rfl
  have hap : ComputableInPolyTime (fun I : RawCSMTI => (csmtiToOccHRSCore I).agentPref)
      encRawCSMTI (encList (encList encNat)) :=
    ComputableInPolyTime.flatMapWithInput hmrange hmanAP
  have hmanHP : ComputableInPolyTime (fun p : RawCSMTI × ℕ => occManHospPrefs p.1 p.2)
      (encPair encRawCSMTI encUnary) (encList (encList encNat)) := by
    have hI := ComputableInPolyTime.fst encRawCSMTI encUnary
    have hkU := ComputableInPolyTime.snd encRawCSMTI encUnary
    have hkB := computableInPolyTime_toNat hkU
    have hA := (computableInPolyTime_manOffset 6 2).comp (hI.prod hkB)
    have htied := computableInPolyTime_manPref_isTied.comp
      (ComputableInPolyTime.listGetDWithInput (hmp.comp hI) hkU default)
    exact htied.ite
      (computableInPolyTime_list4
        (computableInPolyTime_list3 (haddC 3 hA) hA (haddC 2 hA))
        (computableInPolyTime_list3 (haddC 2 hA) (haddC 1 hA) (haddC 3 hA))
        (computableInPolyTime_list2 (haddC 4 hA) hA)
        (computableInPolyTime_list2 (haddC 5 hA) (haddC 1 hA)))
      (computableInPolyTime_list1 (computableInPolyTime_list2 (haddC 1 hA) hA))
  have hhp : ComputableInPolyTime (fun I : RawCSMTI => (csmtiToOccHRSCore I).hospPref)
      encRawCSMTI (encList (encList encNat)) :=
    (ComputableInPolyTime.listAppend (encList encNat)).comp
      ((ComputableInPolyTime.mapWithInput hwrange (computableInPolyTime_womanHospPref 6 2)).prod
        (ComputableInPolyTime.flatMapWithInput hmrange hmanHP))
  have hmanAS : ComputableInPolyTime (fun p : RawCSMTI × ℕ => occManAgentSizes p.1 p.2)
      (encPair encRawCSMTI encUnary) (encList encNat) := by
    have htied := computableInPolyTime_manPref_isTied.comp
      (ComputableInPolyTime.listGetDWithInput
        (hmp.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _) default)
    exact htied.ite (ComputableInPolyTime.const [2, 2, 1, 1, 1, 1])
      (ComputableInPolyTime.const [2, 1])
  have has : ComputableInPolyTime (fun I : RawCSMTI => (csmtiToOccHRSCore I).agentSize)
      encRawCSMTI (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput hmrange hmanAS
  have hmanHC : ComputableInPolyTime (fun p : RawCSMTI × ℕ => occManHospCaps p.1 p.2)
      (encPair encRawCSMTI encUnary) (encList encNat) := by
    have htied := computableInPolyTime_manPref_isTied.comp
      (ComputableInPolyTime.listGetDWithInput
        (hmp.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _) default)
    exact htied.ite (ComputableInPolyTime.const [2, 2, 2, 2]) (ComputableInPolyTime.const [2])
  have hhc : ComputableInPolyTime (fun I : RawCSMTI => (csmtiToOccHRSCore I).hospCap)
      encRawCSMTI (encList encNat) :=
    (ComputableInPolyTime.listAppend encNat).comp
      ((ComputableInPolyTime.replicate hwlenU (ComputableInPolyTime.const 2)).prod
        (ComputableInPolyTime.flatMapWithInput hmrange hmanHC))
  exact computableInPolyTime_rawHRS_mk hnumA hnumH hap hhp has hhc

/-- The total Section 3 reduction `csmtiToOccHRS` is computable in polynomial time. -/
theorem computableInPolyTime_csmtiToOccHRS :
    ComputableInPolyTime csmtiToOccHRS encRawCSMTI encRawHRS := by
  unfold csmtiToOccHRS
  exact computableInPolyTime_csmtiSyntaxCheck.ite
    computableInPolyTime_csmtiToOccHRSCore (ComputableInPolyTime.const occNoInstance)

end Papers.arxiv_2506_03638
