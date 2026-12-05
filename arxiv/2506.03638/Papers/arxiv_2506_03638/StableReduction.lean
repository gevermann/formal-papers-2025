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
import Mathlib.Tactic.IntervalCases

/-!
# Section 4 Reduction: `(3,3)-COM-SMTI` to Non-Unit Degree-1 Stable HRS

This module defines the polynomial-time reduction of Section 4 (`main.tex:493-605`, Figure 4 /
`fig:nonunit_reduction`) from `(3,3)-COM-SMTI` to HRS instances in which every non-unit sized agent
(`s(a) > 1`) has preference list of length `1`, proves its validity, the degree-1 property for
non-unit agents, explicit gadget lookup lemmas, and polynomial-time computability.

## Main definitions

* `Papers.arxiv_2506_03638.stAgentBase`, `stHospBase`: gadget block base indices for man `k`.
* `Papers.arxiv_2506_03638.csmtiToStableHRSCore`, `csmtiToStableHRS`: Section 4 reduction from
  `RawCSMTI` to `RawHRS`.
* `Papers.arxiv_2506_03638.stableNoInstance`: canonical NO-instance (`fig1Instance.toRawHRS`)
  of `NonUnitDegOneStableHRS`.

## Main results

* `Papers.arxiv_2506_03638.csmtiToStableHRSCore_isValid`: validity of the reduced HRS instance.
* `Papers.arxiv_2506_03638.csmtiToStableHRSCore_nonUnit_degOne`: every non-unit agent has
  degree `1`.
* `Papers.arxiv_2506_03638.computableInPolyTime_csmtiToStableHRS`: polynomial-time computability.
-/

public section

namespace Papers.arxiv_2506_03638

open Turing.MultiTapeTM

/-! ### Section 4 Gadget Construction (`fig:nonunit_reduction`) -/

/-- Starting agent ID for man `k`'s gadget in the Section 4 reduction (`12` agents per tied man,
`4` agents per strict man). -/
@[expose] def stAgentBase (I : RawCSMTI) (k : ℕ) : ℕ :=
  manOffset 12 4 I k

/-- Starting hospital ID for man `k`'s gadget in the Section 4 reduction (`n` woman hospitals
followed by `8` hospitals per tied man and `3` hospitals per strict man). -/
@[expose] def stHospBase (I : RawCSMTI) (k : ℕ) : ℕ :=
  I.womanPref.length + manOffset 8 3 I k

/-- Agent preference lists in man `k`'s Section 4 gadget (`main.tex:536-579`). -/
@[expose] def stManAgentPrefs (I : RawCSMTI) (k : ℕ) : List (List ℕ) :=
  let H := stHospBase I k
  match I.manPref.getD k default with
  | .tied wa wb =>
    [ [H, wa, H + 2], [H + 1, wb, H + 5], [H + 1, H], [H, H + 1], [H], [H + 1],
      [H + 2, H + 3, H + 4], [H + 4, H + 3], [H + 4],
      [H + 5, H + 6, H + 7], [H + 7, H + 6], [H + 7] ]
  | .strict we wf wg =>
    [ [we, wf, wg, H], [H, H + 1, H + 2], [H + 2, H + 1], [H + 2] ]

/-- Agent sizes in man `k`'s Section 4 gadget (`main.tex:498-508`). -/
@[expose] def stManAgentSizes (I : RawCSMTI) (k : ℕ) : List ℕ :=
  if (I.manPref.getD k default).isTied then
    [1, 1, 1, 1, 3, 3, 1, 1, 3, 1, 1, 3]
  else
    [1, 1, 1, 3]

/-- Hospital preference lists in man `k`'s Section 4 gadget (`main.tex:555-592`). -/
@[expose] def stManHospPrefs (I : RawCSMTI) (k : ℕ) : List (List ℕ) :=
  let A := stAgentBase I k
  if (I.manPref.getD k default).isTied then
    [ [A + 2, A + 4, A, A + 3], [A + 3, A + 5, A + 1, A + 2],
      [A, A + 6], [A + 7, A + 6], [A + 6, A + 8, A + 7],
      [A + 1, A + 9], [A + 10, A + 9], [A + 9, A + 11, A + 10] ]
  else
    [ [A, A + 1], [A + 2, A + 1], [A + 1, A + 3, A + 2] ]

/-- Hospital capacities in man `k`'s Section 4 gadget (`main.tex:500-510`). -/
@[expose] def stManHospCaps (I : RawCSMTI) (k : ℕ) : List ℕ :=
  if (I.manPref.getD k default).isTied then [3, 3, 1, 1, 3, 1, 1, 3] else [1, 1, 3]

/-- Core Section 4 reduction mapping a valid `(3,3)-COM-SMTI` instance `I` to the HRS instance `G`
of `main.tex:493-602` in which every non-unit agent has degree `1`. -/
@[expose] def csmtiToStableHRSCore (I : RawCSMTI) : RawHRS where
  numAgents := manOffset 12 4 I I.manPref.length
  numHospitals := I.womanPref.length + manOffset 8 3 I I.manPref.length
  agentPref := (List.range I.manPref.length).flatMap (stManAgentPrefs I)
  hospPref :=
    (List.range I.womanPref.length).map (womanHospPref 12 4 I) ++
    (List.range I.manPref.length).flatMap (stManHospPrefs I)
  agentSize := (List.range I.manPref.length).flatMap (stManAgentSizes I)
  hospCap :=
    List.replicate I.womanPref.length 1 ++
    (List.range I.manPref.length).flatMap (stManHospCaps I)

/-- Canonical valid NO-instance for `NonUnitDegOneStableHRS`: Figure 1 (`fig1Instance`), whose
sole non-unit agent `a₃` has size `2` and degree `1`, and which admits no stable matching. -/
@[expose] def stableNoInstance : RawHRS := fig1Instance.toRawHRS

/-- Total Section 4 reduction from `RawCSMTI` to `RawHRS`, guarding validity with
`csmtiSyntaxCheck`. -/
@[expose] def csmtiToStableHRS (I : RawCSMTI) : RawHRS :=
  if csmtiSyntaxCheck I then csmtiToStableHRSCore I else stableNoInstance

/-- Offset formula for `stAgentBase`. -/
theorem stAgentBase_eq_offset (I : RawCSMTI) (k : ℕ) :
    stAgentBase I k = manOffset 12 4 I k := rfl

/-- Offset formula for `stHospBase`. -/
theorem stHospBase_eq_offset (I : RawCSMTI) (k : ℕ) :
    stHospBase I k = I.womanPref.length + manOffset 8 3 I k := rfl

/-- Every man-gadget hospital base is at least `I.womanPref.length`. -/
theorem stHospBase_ge_womanPref (I : RawCSMTI) (k : ℕ) :
    I.womanPref.length ≤ stHospBase I k := Nat.le_add_right _ _

/-- Agent count of `csmtiToStableHRSCore I`. -/
theorem csmtiToStableHRSCore_numAgents (I : RawCSMTI) :
    (csmtiToStableHRSCore I).numAgents = manOffset 12 4 I I.manPref.length := rfl

/-- Hospital count of `csmtiToStableHRSCore I`. -/
theorem csmtiToStableHRSCore_numHospitals (I : RawCSMTI) :
    (csmtiToStableHRSCore I).numHospitals =
      I.womanPref.length + manOffset 8 3 I I.manPref.length := rfl

/-- Evaluation of `csmtiToStableHRS` when `csmtiSyntaxCheck I = true`. -/
theorem csmtiToStableHRS_of_check {I : RawCSMTI} (h : csmtiSyntaxCheck I = true) :
    csmtiToStableHRS I = csmtiToStableHRSCore I := by
  unfold csmtiToStableHRS; simp [h]

/-- Evaluation of `csmtiToStableHRS` when `csmtiSyntaxCheck I = false`. -/
theorem csmtiToStableHRS_of_not_check {I : RawCSMTI} (h : csmtiSyntaxCheck I = false) :
    csmtiToStableHRS I = stableNoInstance := by
  unfold csmtiToStableHRS; simp [h]

/-- Agent preference block of a tied man in Section 4. -/
theorem stManAgentPrefs_of_tied (I : RawCSMTI) {k wa wb : ℕ}
    (h : I.manPref.getD k default = .tied wa wb) :
    stManAgentPrefs I k =
      let H := stHospBase I k
      [ [H, wa, H + 2], [H + 1, wb, H + 5], [H + 1, H], [H, H + 1], [H], [H + 1],
        [H + 2, H + 3, H + 4], [H + 4, H + 3], [H + 4],
        [H + 5, H + 6, H + 7], [H + 7, H + 6], [H + 7] ] := by
  unfold stManAgentPrefs; rw [h]

/-- Agent preference block of a strict man in Section 4. -/
theorem stManAgentPrefs_of_strict (I : RawCSMTI) {k we wf wg : ℕ}
    (h : I.manPref.getD k default = .strict we wf wg) :
    stManAgentPrefs I k =
      let H := stHospBase I k
      [ [we, wf, wg, H], [H, H + 1, H + 2], [H + 2, H + 1], [H + 2] ] := by
  unfold stManAgentPrefs; rw [h]

/-- Agent size block of a tied man in Section 4. -/
theorem stManAgentSizes_of_tied (I : RawCSMTI) {k wa wb : ℕ}
    (h : I.manPref.getD k default = .tied wa wb) :
    stManAgentSizes I k = [1, 1, 1, 1, 3, 3, 1, 1, 3, 1, 1, 3] := by
  unfold stManAgentSizes; rw [h]; rfl

/-- Agent size block of a strict man in Section 4. -/
theorem stManAgentSizes_of_strict (I : RawCSMTI) {k we wf wg : ℕ}
    (h : I.manPref.getD k default = .strict we wf wg) :
    stManAgentSizes I k = [1, 1, 1, 3] := by
  unfold stManAgentSizes; rw [h]; rfl

/-- Hospital preference block of a tied man in Section 4. -/
theorem stManHospPrefs_of_tied (I : RawCSMTI) {k wa wb : ℕ}
    (h : I.manPref.getD k default = .tied wa wb) :
    stManHospPrefs I k =
      let A := stAgentBase I k
      [ [A + 2, A + 4, A, A + 3], [A + 3, A + 5, A + 1, A + 2],
        [A, A + 6], [A + 7, A + 6], [A + 6, A + 8, A + 7],
        [A + 1, A + 9], [A + 10, A + 9], [A + 9, A + 11, A + 10] ] := by
  unfold stManHospPrefs; rw [h]; rfl

/-- Hospital preference block of a strict man in Section 4. -/
theorem stManHospPrefs_of_strict (I : RawCSMTI) {k we wf wg : ℕ}
    (h : I.manPref.getD k default = .strict we wf wg) :
    stManHospPrefs I k =
      let A := stAgentBase I k
      [ [A, A + 1], [A + 2, A + 1], [A + 1, A + 3, A + 2] ] := by
  unfold stManHospPrefs; rw [h]; rfl

/-- Hospital capacity block of a tied man in Section 4. -/
theorem stManHospCaps_of_tied (I : RawCSMTI) {k wa wb : ℕ}
    (h : I.manPref.getD k default = .tied wa wb) :
    stManHospCaps I k = [3, 3, 1, 1, 3, 1, 1, 3] := by
  unfold stManHospCaps; rw [h]; rfl

/-- Hospital capacity block of a strict man in Section 4. -/
theorem stManHospCaps_of_strict (I : RawCSMTI) {k we wf wg : ℕ}
    (h : I.manPref.getD k default = .strict we wf wg) :
    stManHospCaps I k = [1, 1, 3] := by
  unfold stManHospCaps; rw [h]; rfl

/-! ### Lookup Lemmas for `csmtiToStableHRSCore` -/

private theorem length_stManAgentPrefs (I : RawCSMTI) (k : ℕ) :
    (stManAgentPrefs I k).length = manBlockSize 12 4 I k := by
  cases h : I.manPref.getD k default with
  | tied _ _ => rw [stManAgentPrefs_of_tied I h, manBlockSize_of_tied _ _ _ h]; rfl
  | strict _ _ _ => rw [stManAgentPrefs_of_strict I h, manBlockSize_of_strict _ _ _ h]; rfl

private theorem length_stManAgentSizes (I : RawCSMTI) (k : ℕ) :
    (stManAgentSizes I k).length = manBlockSize 12 4 I k := by
  cases h : I.manPref.getD k default with
  | tied _ _ => rw [stManAgentSizes_of_tied I h, manBlockSize_of_tied _ _ _ h]; rfl
  | strict _ _ _ => rw [stManAgentSizes_of_strict I h, manBlockSize_of_strict _ _ _ h]; rfl

private theorem length_stManHospPrefs (I : RawCSMTI) (k : ℕ) :
    (stManHospPrefs I k).length = manBlockSize 8 3 I k := by
  cases h : I.manPref.getD k default with
  | tied _ _ => rw [stManHospPrefs_of_tied I h, manBlockSize_of_tied _ _ _ h]; rfl
  | strict _ _ _ => rw [stManHospPrefs_of_strict I h, manBlockSize_of_strict _ _ _ h]; rfl

private theorem length_stManHospCaps (I : RawCSMTI) (k : ℕ) :
    (stManHospCaps I k).length = manBlockSize 8 3 I k := by
  cases h : I.manPref.getD k default with
  | tied _ _ => rw [stManHospCaps_of_tied I h, manBlockSize_of_tied _ _ _ h]; rfl
  | strict _ _ _ => rw [stManHospCaps_of_strict I h, manBlockSize_of_strict _ _ _ h]; rfl

/-- Lookup of an agent's preference list in `csmtiToStableHRSCore I`. -/
theorem st_agentPref_getD (I : RawCSMTI) {k r : ℕ} (hk : k < I.manPref.length)
    (hr : r < manBlockSize 12 4 I k) :
    (csmtiToStableHRSCore I).agentPref.getD (stAgentBase I k + r) [] =
      (stManAgentPrefs I k).getD r [] :=
  getD_flatMap_manBlock 12 4 I (stManAgentPrefs I) [] (fun i _ => length_stManAgentPrefs I i)
    le_rfl hk hr

/-- Lookup of an agent's size in `csmtiToStableHRSCore I`. -/
theorem st_agentSize_getD (I : RawCSMTI) {k r : ℕ} (hk : k < I.manPref.length)
    (hr : r < manBlockSize 12 4 I k) :
    (csmtiToStableHRSCore I).agentSize.getD (stAgentBase I k + r) 0 =
      (stManAgentSizes I k).getD r 0 :=
  getD_flatMap_manBlock 12 4 I (stManAgentSizes I) 0 (fun i _ => length_stManAgentSizes I i)
    le_rfl hk hr

/-- Lookup of a woman hospital's preference list in `csmtiToStableHRSCore I`. -/
theorem st_hospPref_getD_woman (I : RawCSMTI) {w : ℕ} (hw : w < I.womanPref.length) :
    (csmtiToStableHRSCore I).hospPref.getD w [] = womanHospPref 12 4 I w := by
  have hlt : w < (csmtiToStableHRSCore I).hospPref.length := by
    simp only [csmtiToStableHRSCore, List.length_append, List.length_map, List.length_range]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [csmtiToStableHRSCore]
  rw [List.getElem_append_left (by simp [hw])]
  simp

/-- Lookup of a man-gadget hospital's preference list in `csmtiToStableHRSCore I`. -/
theorem st_hospPref_getD_man (I : RawCSMTI) {k r : ℕ} (hk : k < I.manPref.length)
    (hr : r < manBlockSize 8 3 I k) :
    (csmtiToStableHRSCore I).hospPref.getD (stHospBase I k + r) [] =
      (stManHospPrefs I k).getD r [] := by
  have hlen2 : ((List.range I.manPref.length).flatMap (stManHospPrefs I)).length =
      manOffset 8 3 I I.manPref.length :=
    length_flatMap_manBlock 8 3 I (stManHospPrefs I) (fun i _ => length_stManHospPrefs I i) le_rfl
  have hlt2 : manOffset 8 3 I k + r < manOffset 8 3 I I.manPref.length := by
    have hs := manOffset_succ 8 3 I hk
    have hm := manOffset_mono 8 3 I (k₁ := k + 1) (k₂ := I.manPref.length) (by omega) le_rfl
    omega
  have hlt : stHospBase I k + r < (csmtiToStableHRSCore I).hospPref.length := by
    simp only [csmtiToStableHRSCore, stHospBase, List.length_append, List.length_map,
      List.length_range, hlen2]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [csmtiToStableHRSCore, stHospBase]
  have hge : ((List.range I.womanPref.length).map (womanHospPref 12 4 I)).length ≤
      I.womanPref.length + manOffset 8 3 I k + r := by simp; omega
  rw [List.getElem_append_right hge]
  have hsub : I.womanPref.length + manOffset 8 3 I k + r -
      ((List.range I.womanPref.length).map (womanHospPref 12 4 I)).length =
      manOffset 8 3 I k + r := by simp; omega
  have hget := getD_flatMap_manBlock 8 3 I (stManHospPrefs I) []
    (fun i _ => length_stManHospPrefs I i) le_rfl hk hr
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hget
  simpa only [hsub] using hget

/-- Capacity of a woman hospital in `csmtiToStableHRSCore I` is `1`. -/
theorem st_hospCap_getD_woman (I : RawCSMTI) {w : ℕ} (hw : w < I.womanPref.length) :
    (csmtiToStableHRSCore I).hospCap.getD w 0 = 1 := by
  have hlt : w < (csmtiToStableHRSCore I).hospCap.length := by
    simp only [csmtiToStableHRSCore, List.length_append, List.length_replicate]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [csmtiToStableHRSCore]
  rw [List.getElem_append_left (by simp [hw])]
  simp

/-- Lookup of a man-gadget hospital's capacity in `csmtiToStableHRSCore I`. -/
theorem st_hospCap_getD_man (I : RawCSMTI) {k r : ℕ} (hk : k < I.manPref.length)
    (hr : r < manBlockSize 8 3 I k) :
    (csmtiToStableHRSCore I).hospCap.getD (stHospBase I k + r) 0 =
      (stManHospCaps I k).getD r 0 := by
  have hlen2 : ((List.range I.manPref.length).flatMap (stManHospCaps I)).length =
      manOffset 8 3 I I.manPref.length :=
    length_flatMap_manBlock 8 3 I (stManHospCaps I) (fun i _ => length_stManHospCaps I i) le_rfl
  have hlt2 : manOffset 8 3 I k + r < manOffset 8 3 I I.manPref.length := by
    have hs := manOffset_succ 8 3 I hk
    have hm := manOffset_mono 8 3 I (k₁ := k + 1) (k₂ := I.manPref.length) (by omega) le_rfl
    omega
  have hlt : stHospBase I k + r < (csmtiToStableHRSCore I).hospCap.length := by
    simp only [csmtiToStableHRSCore, stHospBase, List.length_append, List.length_replicate, hlen2]
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [csmtiToStableHRSCore, stHospBase]
  have hge : (List.replicate I.womanPref.length 1).length ≤
      I.womanPref.length + manOffset 8 3 I k + r := by simp; omega
  rw [List.getElem_append_right hge]
  have hsub : I.womanPref.length + manOffset 8 3 I k + r -
      (List.replicate I.womanPref.length 1).length = manOffset 8 3 I k + r := by simp; omega
  have hget := getD_flatMap_manBlock 8 3 I (stManHospCaps I) 0
    (fun i _ => length_stManHospCaps I i) le_rfl hk hr
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hget
  simpa only [hsub] using hget

/-- Bound on man `k`'s agent block inside `(csmtiToStableHRSCore I).numAgents`. -/
theorem stAgentBase_add_lt (I : RawCSMTI) {k r : ℕ} (hk : k < I.manPref.length)
    (hr : r < manBlockSize 12 4 I k) :
    stAgentBase I k + r < (csmtiToStableHRSCore I).numAgents := by
  have hs := manOffset_succ 12 4 I hk
  have hm := manOffset_mono 12 4 I (k₁ := k + 1) (k₂ := I.manPref.length) (by omega) le_rfl
  change manOffset 12 4 I k + r < manOffset 12 4 I I.manPref.length
  omega

/-- Bound on man `k`'s hospital block inside `(csmtiToStableHRSCore I).numHospitals`. -/
theorem stHospBase_add_lt (I : RawCSMTI) {k r : ℕ} (hk : k < I.manPref.length)
    (hr : r < manBlockSize 8 3 I k) :
    stHospBase I k + r < (csmtiToStableHRSCore I).numHospitals := by
  have hs := manOffset_succ 8 3 I hk
  have hm := manOffset_mono 8 3 I (k₁ := k + 1) (k₂ := I.manPref.length) (by omega) le_rfl
  change I.womanPref.length + manOffset 8 3 I k + r <
    I.womanPref.length + manOffset 8 3 I I.manPref.length
  omega

/-! ### Validity and Non-Unit Degree-1 Property of `csmtiToStableHRSCore` -/

/-- For every valid `(3,3)-COM-SMTI` instance `I`, `csmtiToStableHRSCore I` is a valid `RawHRS`. -/
theorem csmtiToStableHRSCore_isValid (I : RawCSMTI) (hI : I.IsValid) :
    (csmtiToStableHRSCore I).IsValid := by
  have hmlen : I.manPref.length = I.num := hI.manPref_length
  have hwlen : I.womanPref.length = I.num := hI.womanPref_length
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact length_flatMap_manBlock 12 4 I (stManAgentPrefs I)
      (fun i _ => length_stManAgentPrefs I i) le_rfl
  · simp only [csmtiToStableHRSCore, List.length_append, List.length_map, List.length_range,
      length_flatMap_manBlock 8 3 I (stManHospPrefs I) (fun i _ => length_stManHospPrefs I i)
        le_rfl]
  · exact length_flatMap_manBlock 12 4 I (stManAgentSizes I)
      (fun i _ => length_stManAgentSizes I i) le_rfl
  · simp only [csmtiToStableHRSCore, List.length_append, List.length_replicate,
      length_flatMap_manBlock 8 3 I (stManHospCaps I) (fun i _ => length_stManHospCaps I i) le_rfl]
  · intro a ha
    obtain ⟨k, hk, r, hr, rfl⟩ := exists_manBlock_of_lt 12 4 I le_rfl ha
    change 0 < (csmtiToStableHRSCore I).agentSize.getD (stAgentBase I k + r) 0
    rw [st_agentSize_getD I hk hr]
    cases hmp : I.manPref.getD k default with
    | tied _ _ =>
      rw [stManAgentSizes_of_tied I hmp]; rw [manBlockSize_of_tied _ _ _ hmp] at hr
      interval_cases r <;> decide
    | strict _ _ _ =>
      rw [stManAgentSizes_of_strict I hmp]; rw [manBlockSize_of_strict _ _ _ hmp] at hr
      interval_cases r <;> decide
  · intro h hh
    by_cases hw : h < I.womanPref.length
    · rw [st_hospCap_getD_woman I hw]; decide
    · have hsub : h - I.womanPref.length < manOffset 8 3 I I.manPref.length := by
        simp only [csmtiToStableHRSCore] at hh; omega
      obtain ⟨k, hk, r, hr, heq⟩ := exists_manBlock_of_lt 8 3 I le_rfl hsub
      have hh_eq : h = stHospBase I k + r := by simp only [stHospBase]; omega
      rw [hh_eq, st_hospCap_getD_man I hk hr]
      cases hmp : I.manPref.getD k default with
      | tied _ _ =>
        rw [stManHospCaps_of_tied I hmp]; rw [manBlockSize_of_tied _ _ _ hmp] at hr
        interval_cases r <;> decide
      | strict _ _ _ =>
        rw [stManHospCaps_of_strict I hmp]; rw [manBlockSize_of_strict _ _ _ hmp] at hr
        interval_cases r <;> decide
  · intro a ha
    obtain ⟨k, hk, r, hr, rfl⟩ := exists_manBlock_of_lt 12 4 I le_rfl ha
    change ((csmtiToStableHRSCore I).agentPref.getD (stAgentBase I k + r) []).Nodup
    rw [st_agentPref_getD I hk hr]
    have hmv := hI.manPref_valid k (by omega)
    have hHge : I.num ≤ stHospBase I k := by simp [stHospBase, hwlen]
    cases hmp : I.manPref.getD k default with
    | tied wa wb =>
      rw [stManAgentPrefs_of_tied I hmp]; rw [manBlockSize_of_tied _ _ _ hmp] at hr
      simp only [hmp, ManPref.women_tied, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, List.nodup_nil, and_true, forall_eq_or_imp, forall_eq] at hmv
      interval_cases r <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] <;>
        repeat' (first | omega | trivial | constructor)
    | strict we wf wg =>
      rw [stManAgentPrefs_of_strict I hmp]; rw [manBlockSize_of_strict _ _ _ hmp] at hr
      simp only [hmp, ManPref.women_strict, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, List.nodup_nil, and_true, forall_eq_or_imp, forall_eq] at hmv
      interval_cases r <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] <;>
        repeat' (first | omega | trivial | constructor)
  · intro h hh
    by_cases hw : h < I.womanPref.length
    · rw [st_hospPref_getD_woman I hw]
      exact womanHospPref_nodup 12 4 (by decide) (by decide) I hI (by omega)
    · have hsub : h - I.womanPref.length < manOffset 8 3 I I.manPref.length := by
        simp only [csmtiToStableHRSCore] at hh; omega
      obtain ⟨k, hk, r, hr, heq⟩ := exists_manBlock_of_lt 8 3 I le_rfl hsub
      have hh_eq : h = stHospBase I k + r := by simp only [stHospBase]; omega
      rw [hh_eq, st_hospPref_getD_man I hk hr]
      cases hmp : I.manPref.getD k default with
      | tied _ _ =>
        rw [stManHospPrefs_of_tied I hmp]; rw [manBlockSize_of_tied _ _ _ hmp] at hr
        interval_cases r <;>
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] <;>
          repeat' (first | omega | trivial | constructor)
      | strict _ _ _ =>
        rw [stManHospPrefs_of_strict I hmp]; rw [manBlockSize_of_strict _ _ _ hmp] at hr
        interval_cases r <;>
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] <;>
          repeat' (first | omega | trivial | constructor)
  · intro a ha h hh
    obtain ⟨k, hk, r, hr, rfl⟩ := exists_manBlock_of_lt 12 4 I le_rfl ha
    change h ∈ (csmtiToStableHRSCore I).agentPref.getD (stAgentBase I k + r) [] at hh
    rw [st_agentPref_getD I hk hr] at hh
    have hmv := hI.manPref_valid k (by omega)
    cases hmp : I.manPref.getD k default with
    | tied wa wb =>
      rw [stManAgentPrefs_of_tied I hmp] at hh; rw [manBlockSize_of_tied _ _ _ hmp] at hr
      simp only [hmp, ManPref.women_tied, forall_eq_or_imp, forall_eq, List.mem_cons,
        List.not_mem_nil, or_false] at hmv
      have hbh : manBlockSize 8 3 I k = 8 := manBlockSize_of_tied 8 3 I hmp
      have hH : ∀ u < 8, stHospBase I k + u < (csmtiToStableHRSCore I).numHospitals := fun u hu =>
        stHospBase_add_lt I hk (r := u) (by omega)
      have h0 := hH 0 (by decide); have h1 := hH 1 (by decide); have h2 := hH 2 (by decide)
      have h3 := hH 3 (by decide); have h4 := hH 4 (by decide); have h5 := hH 5 (by decide)
      have h6 := hH 6 (by decide); have h7 := hH 7 (by decide)
      have hNle : I.num ≤ (csmtiToStableHRSCore I).numHospitals := by
        simp only [csmtiToStableHRSCore, hwlen]; omega
      interval_cases r <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
          or_false] at hh <;>
        omega
    | strict we wf wg =>
      rw [stManAgentPrefs_of_strict I hmp] at hh; rw [manBlockSize_of_strict _ _ _ hmp] at hr
      simp only [hmp, ManPref.women_strict, forall_eq_or_imp, forall_eq, List.mem_cons,
        List.not_mem_nil, or_false] at hmv
      have hbh : manBlockSize 8 3 I k = 3 := manBlockSize_of_strict 8 3 I hmp
      have h0 := stHospBase_add_lt I hk (r := 0) (by omega)
      have h1 := stHospBase_add_lt I hk (r := 1) (by omega)
      have h2 := stHospBase_add_lt I hk (r := 2) (by omega)
      have hNle : I.num ≤ (csmtiToStableHRSCore I).numHospitals := by
        simp only [csmtiToStableHRSCore, hwlen]; omega
      interval_cases r <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
          or_false] at hh <;>
        omega
  · intro h hh a ha
    by_cases hw : h < I.womanPref.length
    · rw [st_hospPref_getD_woman I hw] at ha
      have hlt := womanHospPref_lt 12 4 (by decide) (by decide) I hI (by omega) ha
      simpa only [csmtiToStableHRSCore, hmlen] using hlt
    · have hsub : h - I.womanPref.length < manOffset 8 3 I I.manPref.length := by
        simp only [csmtiToStableHRSCore] at hh; omega
      obtain ⟨k, hk, r, hr, heq⟩ := exists_manBlock_of_lt 8 3 I le_rfl hsub
      have hh_eq : h = stHospBase I k + r := by simp only [stHospBase]; omega
      rw [hh_eq, st_hospPref_getD_man I hk hr] at ha
      cases hmp : I.manPref.getD k default with
      | tied wa wb =>
        rw [stManHospPrefs_of_tied I hmp] at ha; rw [manBlockSize_of_tied _ _ _ hmp] at hr
        have hba : manBlockSize 12 4 I k = 12 := manBlockSize_of_tied 12 4 I hmp
        have hA : ∀ u < 12, stAgentBase I k + u < (csmtiToStableHRSCore I).numAgents := fun u hu =>
          stAgentBase_add_lt I hk (r := u) (by omega)
        have h0 := hA 0 (by decide); have h1 := hA 1 (by decide); have h2 := hA 2 (by decide)
        have h3 := hA 3 (by decide); have h4 := hA 4 (by decide); have h5 := hA 5 (by decide)
        have h6 := hA 6 (by decide); have h7 := hA 7 (by decide); have h8 := hA 8 (by decide)
        have h9 := hA 9 (by decide); have h10 := hA 10 (by decide); have h11 := hA 11 (by decide)
        interval_cases r <;>
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
            or_false] at ha <;>
          omega
      | strict we wf wg =>
        rw [stManHospPrefs_of_strict I hmp] at ha; rw [manBlockSize_of_strict _ _ _ hmp] at hr
        have hba : manBlockSize 12 4 I k = 4 := manBlockSize_of_strict 12 4 I hmp
        have h0 := stAgentBase_add_lt I hk (r := 0) (by omega)
        have h1 := stAgentBase_add_lt I hk (r := 1) (by omega)
        have h2 := stAgentBase_add_lt I hk (r := 2) (by omega)
        have h3 := stAgentBase_add_lt I hk (r := 3) (by omega)
        interval_cases r <;>
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
            or_false] at ha <;>
          omega
  · intro a ha h hh
    obtain ⟨k₁, hk₁, r₁, hr₁, rfl⟩ := exists_manBlock_of_lt 12 4 I le_rfl ha
    change h ∈ (csmtiToStableHRSCore I).agentPref.getD (stAgentBase I k₁ + r₁) [] ↔
      stAgentBase I k₁ + r₁ ∈ (csmtiToStableHRSCore I).hospPref.getD h []
    rw [st_agentPref_getD I hk₁ hr₁]
    by_cases hw : h < I.womanPref.length
    · rw [st_hospPref_getD_woman I hw, womanHospPref_eq_map, List.mem_map]
      have hHge : I.womanPref.length ≤ stHospBase I k₁ := by simp [stHospBase]
      have hmv := hI.manPref_valid k₁ (by omega)
      have hmut := hI.mutual_accept k₁ (by omega) h (by omega)
      have hinj_eq : ∀ m ∈ I.womanPref.getD h [],
          manAgentForWoman 12 4 I h m = stAgentBase I k₁ + r₁ ↔
            m = k₁ ∧
              match I.manPref.getD k₁ default with
              | .strict _ _ _ => r₁ = 0
              | .tied wa _ => (h = wa ∧ r₁ = 0) ∨ (h ≠ wa ∧ r₁ = 1) := by
        intro m hm
        have hm_lt : m < I.manPref.length := by
          rw [hmlen]; exact (hI.womanPref_valid h (by omega)).2.2 m hm
        constructor
        · intro heq
          have hdec : ∃ r' < manBlockSize 12 4 I m,
              manAgentForWoman 12 4 I h m = manOffset 12 4 I m + r' ∧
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
          obtain ⟨rfl, rfl⟩ := manBlock_unique 12 4 I hm_lt hk₁ hr' hr₁ (hform.symm.trans heq)
          exact ⟨rfl, hcond⟩
        · rintro ⟨hm_eq, hcond⟩
          subst hm_eq
          unfold stAgentBase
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
        rw [stManAgentPrefs_of_tied I hmp]; rw [manBlockSize_of_tied _ _ _ hmp] at hr₁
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
        all_goals
          constructor
          · intro hmem; omega
          · rintro ⟨m, hm, heq⟩
            obtain ⟨rfl, hcond⟩ := (hinj_eq m hm).1 heq
            simp only [hmp] at hcond; omega
      | strict we wf wg =>
        rw [stManAgentPrefs_of_strict I hmp]; rw [manBlockSize_of_strict _ _ _ hmp] at hr₁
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
        all_goals
          constructor
          · intro hmem; omega
          · rintro ⟨m, hm, heq⟩
            obtain ⟨rfl, hcond⟩ := (hinj_eq m hm).1 heq
            simp only [hmp] at hcond; omega
    · have hsub : h - I.womanPref.length < manOffset 8 3 I I.manPref.length := by
        simp only [csmtiToStableHRSCore] at hh; omega
      obtain ⟨k₂, hk₂, r₂, hr₂, heq⟩ := exists_manBlock_of_lt 8 3 I le_rfl hsub
      have hh_eq : h = stHospBase I k₂ + r₂ := by simp only [stHospBase]; omega
      rw [hh_eq, st_hospPref_getD_man I hk₂ hr₂]
      have hHge : I.num ≤ stHospBase I k₂ := by simp [stHospBase, hwlen]
      have hmv₁ := hI.manPref_valid k₁ (by omega)
      by_cases hk_eq : k₁ = k₂
      · subst hk_eq
        cases hmp : I.manPref.getD k₁ default with
        | tied wa wb =>
          rw [stManAgentPrefs_of_tied I hmp, stManHospPrefs_of_tied I hmp]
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
          rw [stManAgentPrefs_of_strict I hmp, stManHospPrefs_of_strict I hmp]
          rw [manBlockSize_of_strict _ _ _ hmp] at hr₁ hr₂
          simp only [hmp, ManPref.women_strict, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq] at hmv₁
          rcases hmv₁ with ⟨_, ⟨hwe, hwf, hwg⟩, _⟩
          interval_cases r₁ <;> interval_cases r₂ <;>
            simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
              or_false, add_zero, Nat.add_right_cancel_iff, Nat.left_eq_add, Nat.add_eq_left,
              Nat.reduceEqDiff, or_true, iff_self] <;>
            (constructor <;> intro h' <;> first | exact False.elim h' | omega)
      · have hdisjH : ∀ u < manBlockSize 8 3 I k₁, stHospBase I k₂ + r₂ ≠ stHospBase I k₁ + u := by
          intro u hu heqH
          simp only [stHospBase] at heqH
          exact hk_eq (manBlock_unique 8 3 I hk₂ hk₁ hr₂ hu (by omega)).1.symm
        have hdisjA : ∀ u < manBlockSize 12 4 I k₂,
            stAgentBase I k₁ + r₁ ≠ stAgentBase I k₂ + u := by
          intro u hu heqA
          exact hk_eq (manBlock_unique 12 4 I hk₁ hk₂ hr₁ hu heqA).1
        constructor
        · intro hmem
          exfalso
          cases hmp : I.manPref.getD k₁ default with
          | tied wa wb =>
            rw [stManAgentPrefs_of_tied I hmp] at hmem; rw [manBlockSize_of_tied _ _ _ hmp] at hr₁
            simp only [hmp, ManPref.women_tied, forall_eq_or_imp, forall_eq, List.mem_cons,
              List.not_mem_nil, or_false] at hmv₁
            have hbh : manBlockSize 8 3 I k₁ = 8 := manBlockSize_of_tied 8 3 I hmp
            have h0 := hdisjH 0 (by omega); have h1 := hdisjH 1 (by omega)
            have h2 := hdisjH 2 (by omega); have h3 := hdisjH 3 (by omega)
            have h4 := hdisjH 4 (by omega); have h5 := hdisjH 5 (by omega)
            have h6 := hdisjH 6 (by omega); have h7 := hdisjH 7 (by omega)
            interval_cases r₁ <;>
              simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
                or_false] at hmem <;>
              omega
          | strict we wf wg =>
            rw [stManAgentPrefs_of_strict I hmp] at hmem
            rw [manBlockSize_of_strict _ _ _ hmp] at hr₁
            simp only [hmp, ManPref.women_strict, forall_eq_or_imp, forall_eq, List.mem_cons,
              List.not_mem_nil, or_false] at hmv₁
            have hbh : manBlockSize 8 3 I k₁ = 3 := manBlockSize_of_strict 8 3 I hmp
            have h0 := hdisjH 0 (by omega); have h1 := hdisjH 1 (by omega)
            have h2 := hdisjH 2 (by omega)
            interval_cases r₁ <;>
              simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
                or_false] at hmem <;>
              omega
        · intro hmem
          exfalso
          cases hmp : I.manPref.getD k₂ default with
          | tied wa wb =>
            rw [stManHospPrefs_of_tied I hmp] at hmem; rw [manBlockSize_of_tied _ _ _ hmp] at hr₂
            have hba : manBlockSize 12 4 I k₂ = 12 := manBlockSize_of_tied 12 4 I hmp
            have h0 := hdisjA 0 (by omega); have h1 := hdisjA 1 (by omega)
            have h2 := hdisjA 2 (by omega); have h3 := hdisjA 3 (by omega)
            have h4 := hdisjA 4 (by omega); have h5 := hdisjA 5 (by omega)
            have h6 := hdisjA 6 (by omega); have h7 := hdisjA 7 (by omega)
            have h8 := hdisjA 8 (by omega); have h9 := hdisjA 9 (by omega)
            have h10 := hdisjA 10 (by omega); have h11 := hdisjA 11 (by omega)
            interval_cases r₂ <;>
              simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
                or_false] at hmem <;>
              omega
          | strict we wf wg =>
            rw [stManHospPrefs_of_strict I hmp] at hmem
            rw [manBlockSize_of_strict _ _ _ hmp] at hr₂
            have hba : manBlockSize 12 4 I k₂ = 4 := manBlockSize_of_strict 12 4 I hmp
            have h0 := hdisjA 0 (by omega); have h1 := hdisjA 1 (by omega)
            have h2 := hdisjA 2 (by omega); have h3 := hdisjA 3 (by omega)
            interval_cases r₂ <;>
              simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
                or_false] at hmem <;>
              omega

/-- Every non-unit agent (`s(a) > 1`) in `csmtiToStableHRSCore I` has preference list length `1`
(`thm:nonunit_Reduction`). -/
theorem csmtiToStableHRSCore_nonUnit_degOne (I : RawCSMTI) (hI : I.IsValid)
    (a : Fin (csmtiToStableHRSCore I).numAgents)
    (hnu : ((csmtiToStableHRSCore I).toHRSInstance
      (csmtiToStableHRSCore_isValid I hI)).IsNonUnit a) :
    (((csmtiToStableHRSCore I).toHRSInstance
      (csmtiToStableHRSCore_isValid I hI)).agentPref a).length = 1 := by
  rw [HRSInstance.isNonUnit_iff, RawHRS.agentSize_toHRSInstance] at hnu
  rw [RawHRS.length_toHRSInstance_agentPref]
  obtain ⟨k, hk, r, hr, heq⟩ := exists_manBlock_of_lt 12 4 I le_rfl a.isLt
  have hsz_eq :
      (csmtiToStableHRSCore I).agentSize.getD a.val 0 = (stManAgentSizes I k).getD r 0 := by
    rw [show a.val = stAgentBase I k + r from heq]; exact st_agentSize_getD I hk hr
  have hap_eq :
      (csmtiToStableHRSCore I).agentPref.getD a.val [] = (stManAgentPrefs I k).getD r [] := by
    rw [show a.val = stAgentBase I k + r from heq]; exact st_agentPref_getD I hk hr
  rw [hsz_eq] at hnu
  rw [hap_eq]
  cases hmp : I.manPref.getD k default with
  | tied _ _ =>
    rw [stManAgentSizes_of_tied I hmp] at hnu
    rw [stManAgentPrefs_of_tied I hmp]; rw [manBlockSize_of_tied _ _ _ hmp] at hr
    interval_cases r <;> simp at hnu ⊢
  | strict _ _ _ =>
    rw [stManAgentSizes_of_strict I hmp] at hnu
    rw [stManAgentPrefs_of_strict I hmp]; rw [manBlockSize_of_strict _ _ _ hmp] at hr
    interval_cases r <;> simp at hnu ⊢

/-- `stableNoInstance` admits no stable matching (`fig1_not_exists_isStable`). -/
theorem stableNoInstance_not_mem : stableNoInstance ∉ NonUnitDegOneStableHRS := by
  rw [mem_nonUnitDegOneStableHRS_iff]
  rintro ⟨hx, _, M, hM⟩
  have heq : stableNoInstance.toHRSInstance hx = fig1Instance := by
    have hproof : hx = fig1Instance.isValid_toRawHRS := rfl
    simpa only [stableNoInstance, hproof] using fig1Instance.toHRSInstance_toRawHRS
  rw [heq] at hM
  exact fig1_not_exists_isStable ⟨M, hM⟩

/-! ### Polynomial-Time Computability of `csmtiToStableHRS` -/

private theorem computableInPolyTime_stHospBase :
    ComputableInPolyTime (fun p : RawCSMTI × ℕ => stHospBase p.1 p.2)
      (encPair encRawCSMTI encNat) encNat :=
  ComputableInPolyTime.binary_add.comp
    ((computableInPolyTime_toNat
        ((ComputableInPolyTime.length_list (encList encNat)).comp
          (computableInPolyTime_rawCSMTI_womanPref.comp
            (ComputableInPolyTime.fst encRawCSMTI encNat)))).prod
      (computableInPolyTime_manOffset 8 3))

private theorem computableInPolyTime_csmtiToStableHRSCore :
    ComputableInPolyTime csmtiToStableHRSCore encRawCSMTI encRawHRS := by
  have hmp := computableInPolyTime_rawCSMTI_manPref
  have hwp := computableInPolyTime_rawCSMTI_womanPref
  have hmlenU := (ComputableInPolyTime.length_list encManPref).comp hmp
  have hwlenU := (ComputableInPolyTime.length_list (encList encNat)).comp hwp
  have hmlenB := computableInPolyTime_toNat hmlenU
  have hwlenB := computableInPolyTime_toNat hwlenU
  have hmrange := computableInPolyTime_range_unary hmlenU
  have hwrange := computableInPolyTime_range_unary hwlenU
  have hnumA : ComputableInPolyTime (fun I : RawCSMTI => manOffset 12 4 I I.manPref.length)
      encRawCSMTI encNat :=
    (computableInPolyTime_manOffset 12 4).comp (ComputableInPolyTime.id'.prod hmlenB)
  have hnumH : ComputableInPolyTime
      (fun I : RawCSMTI => I.womanPref.length + manOffset 8 3 I I.manPref.length)
      encRawCSMTI encNat :=
    ComputableInPolyTime.binary_add.comp
      (hwlenB.prod ((computableInPolyTime_manOffset 8 3).comp
        (ComputableInPolyTime.id'.prod hmlenB)))
  have haddC : ∀ {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ} (c : ℕ),
      ComputableInPolyTime f encIn encNat →
      ComputableInPolyTime (fun x => f x + c) encIn encNat :=
    fun c hf => ComputableInPolyTime.binary_add.comp (hf.prod (ComputableInPolyTime.const c))
  have hmanAP : ComputableInPolyTime (fun p : RawCSMTI × ℕ => stManAgentPrefs p.1 p.2)
      (encPair encRawCSMTI encUnary) (encList (encList encNat)) := by
    have hI := ComputableInPolyTime.fst encRawCSMTI encUnary
    have hkU := ComputableInPolyTime.snd encRawCSMTI encUnary
    have hkB := computableInPolyTime_toNat hkU
    have hH := computableInPolyTime_stHospBase.comp (hI.prod hkB)
    have hget := ComputableInPolyTime.listGetDWithInput (hmp.comp hI) hkU default
    have hStrict : ComputableInPolyTime
        (fun q : (RawCSMTI × ℕ) × (ℕ × ℕ × ℕ) =>
          let H := stHospBase q.1.1 q.1.2
          [[q.2.1, q.2.2.1, q.2.2.2, H], [H, H + 1, H + 2], [H + 2, H + 1], [H + 2]])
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
      exact computableInPolyTime_list4
        (computableInPolyTime_list4 hw1 hw2 hw3 hH')
        (computableInPolyTime_list3 hH' (haddC 1 hH') (haddC 2 hH'))
        (computableInPolyTime_list2 (haddC 2 hH') (haddC 1 hH'))
        (computableInPolyTime_list1 (haddC 2 hH'))
    have hTied : ComputableInPolyTime
        (fun q : (RawCSMTI × ℕ) × (ℕ × ℕ) =>
          let H := stHospBase q.1.1 q.1.2
          [ [H, q.2.1, H + 2], [H + 1, q.2.2, H + 5], [H + 1, H], [H, H + 1], [H], [H + 1],
            [H + 2, H + 3, H + 4], [H + 4, H + 3], [H + 4],
            [H + 5, H + 6, H + 7], [H + 7, H + 6], [H + 7] ])
        (encPair (encPair encRawCSMTI encUnary) (encPair encNat encNat))
        (encList (encList encNat)) := by
      have hH' := hH.comp (ComputableInPolyTime.fst (encPair encRawCSMTI encUnary)
        (encPair encNat encNat))
      have hsnd := ComputableInPolyTime.snd (encPair encRawCSMTI encUnary) (encPair encNat encNat)
      have hwa := (ComputableInPolyTime.fst encNat encNat).comp hsnd
      have hwb := (ComputableInPolyTime.snd encNat encNat).comp hsnd
      have hpart1 := computableInPolyTime_list6
        (computableInPolyTime_list3 hH' hwa (haddC 2 hH'))
        (computableInPolyTime_list3 (haddC 1 hH') hwb (haddC 5 hH'))
        (computableInPolyTime_list2 (haddC 1 hH') hH')
        (computableInPolyTime_list2 hH' (haddC 1 hH'))
        (computableInPolyTime_list1 hH')
        (computableInPolyTime_list1 (haddC 1 hH'))
      have hpart2 := computableInPolyTime_list6
        (computableInPolyTime_list3 (haddC 2 hH') (haddC 3 hH') (haddC 4 hH'))
        (computableInPolyTime_list2 (haddC 4 hH') (haddC 3 hH'))
        (computableInPolyTime_list1 (haddC 4 hH'))
        (computableInPolyTime_list3 (haddC 5 hH') (haddC 6 hH') (haddC 7 hH'))
        (computableInPolyTime_list2 (haddC 7 hH') (haddC 6 hH'))
        (computableInPolyTime_list1 (haddC 7 hH'))
      exact (ComputableInPolyTime.listAppend (encList encNat)).comp (hpart1.prod hpart2)
    have hc := computableInPolyTime_manPref_cases hget hStrict hTied
    convert hc using 1
    funext p
    dsimp only [Function.comp_def, stManAgentPrefs]
    cases p.1.manPref.getD p.2 default <;> rfl
  have hap : ComputableInPolyTime (fun I : RawCSMTI => (csmtiToStableHRSCore I).agentPref)
      encRawCSMTI (encList (encList encNat)) :=
    ComputableInPolyTime.flatMapWithInput hmrange hmanAP
  have hmanHP : ComputableInPolyTime (fun p : RawCSMTI × ℕ => stManHospPrefs p.1 p.2)
      (encPair encRawCSMTI encUnary) (encList (encList encNat)) := by
    have hI := ComputableInPolyTime.fst encRawCSMTI encUnary
    have hkU := ComputableInPolyTime.snd encRawCSMTI encUnary
    have hkB := computableInPolyTime_toNat hkU
    have hA := (computableInPolyTime_manOffset 12 4).comp (hI.prod hkB)
    have htied := computableInPolyTime_manPref_isTied.comp
      (ComputableInPolyTime.listGetDWithInput (hmp.comp hI) hkU default)
    have hTiedList := (ComputableInPolyTime.listAppend (encList encNat)).comp
      ((computableInPolyTime_list4
          (computableInPolyTime_list4 (haddC 2 hA) (haddC 4 hA) hA (haddC 3 hA))
          (computableInPolyTime_list4 (haddC 3 hA) (haddC 5 hA) (haddC 1 hA) (haddC 2 hA))
          (computableInPolyTime_list2 hA (haddC 6 hA))
          (computableInPolyTime_list2 (haddC 7 hA) (haddC 6 hA))).prod
        (computableInPolyTime_list4
          (computableInPolyTime_list3 (haddC 6 hA) (haddC 8 hA) (haddC 7 hA))
          (computableInPolyTime_list2 (haddC 1 hA) (haddC 9 hA))
          (computableInPolyTime_list2 (haddC 10 hA) (haddC 9 hA))
          (computableInPolyTime_list3 (haddC 9 hA) (haddC 11 hA) (haddC 10 hA))))
    have hStrictList := computableInPolyTime_list3
      (computableInPolyTime_list2 hA (haddC 1 hA))
      (computableInPolyTime_list2 (haddC 2 hA) (haddC 1 hA))
      (computableInPolyTime_list3 (haddC 1 hA) (haddC 3 hA) (haddC 2 hA))
    exact htied.ite hTiedList hStrictList
  have hhp : ComputableInPolyTime (fun I : RawCSMTI => (csmtiToStableHRSCore I).hospPref)
      encRawCSMTI (encList (encList encNat)) :=
    (ComputableInPolyTime.listAppend (encList encNat)).comp
      ((ComputableInPolyTime.mapWithInput hwrange (computableInPolyTime_womanHospPref 12 4)).prod
        (ComputableInPolyTime.flatMapWithInput hmrange hmanHP))
  have hmanAS : ComputableInPolyTime (fun p : RawCSMTI × ℕ => stManAgentSizes p.1 p.2)
      (encPair encRawCSMTI encUnary) (encList encNat) := by
    have htied := computableInPolyTime_manPref_isTied.comp
      (ComputableInPolyTime.listGetDWithInput
        (hmp.comp (ComputableInPolyTime.fst encRawCSMTI encUnary))
        (ComputableInPolyTime.snd encRawCSMTI encUnary) default)
    exact htied.ite (ComputableInPolyTime.const [1, 1, 1, 1, 3, 3, 1, 1, 3, 1, 1, 3])
      (ComputableInPolyTime.const [1, 1, 1, 3])
  have has : ComputableInPolyTime (fun I : RawCSMTI => (csmtiToStableHRSCore I).agentSize)
      encRawCSMTI (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput hmrange hmanAS
  have hmanHC : ComputableInPolyTime (fun p : RawCSMTI × ℕ => stManHospCaps p.1 p.2)
      (encPair encRawCSMTI encUnary) (encList encNat) := by
    have htied := computableInPolyTime_manPref_isTied.comp
      (ComputableInPolyTime.listGetDWithInput
        (hmp.comp (ComputableInPolyTime.fst encRawCSMTI encUnary))
        (ComputableInPolyTime.snd encRawCSMTI encUnary) default)
    exact htied.ite (ComputableInPolyTime.const [3, 3, 1, 1, 3, 1, 1, 3])
      (ComputableInPolyTime.const [1, 1, 3])
  have hhc : ComputableInPolyTime (fun I : RawCSMTI => (csmtiToStableHRSCore I).hospCap)
      encRawCSMTI (encList encNat) :=
    (ComputableInPolyTime.listAppend encNat).comp
      ((ComputableInPolyTime.replicate hwlenU (ComputableInPolyTime.const 1)).prod
        (ComputableInPolyTime.flatMapWithInput hmrange hmanHC))
  exact computableInPolyTime_rawHRS_mk hnumA hnumH hap hhp has hhc

/-- The total Section 4 reduction `csmtiToStableHRS` is computable in polynomial time. -/
theorem computableInPolyTime_csmtiToStableHRS :
    ComputableInPolyTime csmtiToStableHRS encRawCSMTI encRawHRS := by
  unfold csmtiToStableHRS
  exact computableInPolyTime_csmtiSyntaxCheck.ite
    computableInPolyTime_csmtiToStableHRSCore (ComputableInPolyTime.const stableNoInstance)

end Papers.arxiv_2506_03638
