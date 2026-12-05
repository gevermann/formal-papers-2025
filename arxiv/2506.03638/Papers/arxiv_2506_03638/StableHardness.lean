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

public import Papers.arxiv_2506_03638.StableLemmas
import Mathlib.Tactic.IntervalCases

/-!
# Section 4 Correctness and Theorem 2: NP-Hardness of Non-Unit Degree-1 Stable HRS

This module proves the bidirectional correctness lemmas (`lem:reducXtoG`, `lem:reducXtoI`,
`main.tex:663-710`) for the Section 4 reduction `csmtiToStableHRSCore` and establishes
**Theorem 2** (`thm:nonunit_Reduction`): deciding whether an HRS instance in which every non-unit
agent (`s(a) > 1`) has preference list of length `1` admits a stable matching is NP-hard.

## Main results

* `Papers.arxiv_2506_03638.lem_reducXtoG` (`lem:reducXtoG`): completeness of the reduction.
* `Papers.arxiv_2506_03638.lem_reducXtoI` (`lem:reducXtoI`): soundness of the reduction.
* `Papers.arxiv_2506_03638.csmtiToStableHRS_mem_iff`: membership equivalence for the total
  reduction `csmtiToStableHRS`.
* `Papers.arxiv_2506_03638.theorem_nonunit_reduction` (**Theorem 2**, `thm:nonunit_Reduction`).
-/

public section

namespace Papers.arxiv_2506_03638

open Cslib.Algorithms.Lean.StableMatching Cslib.Complexity

private theorem fin_val_ne {n : ℕ} {a b : Fin n} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

private theorem sum_pair_le_occupancy {m n : ℕ} {G : HRSInstance m n} {M : HRSMatching m n}
    {a₁ a₂ : Fin m} {h : Fin n} (hne : a₁ ≠ a₂) (h1 : M.hospital a₁ = some h)
    (h2 : M.hospital a₂ = some h) :
    G.agentSize a₁ + G.agentSize a₂ ≤ G.occupancy M h := by
  have hsub : ({a₁, a₂} : Finset (Fin m)) ⊆ M.residents h := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (ManyToOneMatching.mem_residents).2 h1
    · exact (ManyToOneMatching.mem_residents).2 h2
  have hle := G.sum_agentSize_le_occupancy M h hsub
  rwa [Finset.sum_pair hne] at hle

private theorem idxOf_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} {l : List α} (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y)
    {a : α} (ha : a ∈ l) : (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons]
    by_cases hax : x = a
    · subst hax; simp [List.idxOf_cons_self]
    · have hfx : f x ≠ f a := fun heq => hax (hinj x (List.mem_cons_self ..) a ha heq)
      have ha' : a ∈ xs := (List.mem_cons.1 ha).resolve_left (Ne.symm hax)
      rw [List.idxOf_cons_ne _ hfx, List.idxOf_cons_ne _ hax]
      exact congrArg Nat.succ
        (ih (fun u hu v hv => hinj u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv)) ha')

private noncomputable def stDecompA (I : RawCSMTI)
    (a : Fin (csmtiToStableHRSCore I).numAgents) :
    { p : ℕ × ℕ // p.1 < I.manPref.length ∧ p.2 < manBlockSize 12 4 I p.1 ∧
        a.val = stAgentBase I p.1 + p.2 } := by
  have hex : ∃ p : ℕ × ℕ, p.1 < I.manPref.length ∧ p.2 < manBlockSize 12 4 I p.1 ∧
      a.val = stAgentBase I p.1 + p.2 := by
    obtain ⟨k, hk, r, hr, heq⟩ := exists_manBlock_of_lt 12 4 I le_rfl a.isLt
    exact ⟨(k, r), hk, hr, heq⟩
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

private theorem stDecompA_eq (I : RawCSMTI) (a : Fin (csmtiToStableHRSCore I).numAgents)
    {k r : ℕ} (hk : k < I.manPref.length) (hr : r < manBlockSize 12 4 I k)
    (heq : a.val = stAgentBase I k + r) :
    (stDecompA I a).1 = (k, r) := by
  obtain ⟨⟨k', r'⟩, hk', hr', heq'⟩ := stDecompA I a
  obtain ⟨rfl, rfl⟩ := manBlock_unique 12 4 I hk' hk hr' hr (heq'.symm.trans heq)
  rfl

/-! ### Completeness (`lem:reducXtoG`) -/

private noncomputable def stHospOfAux (I : RawCSMTI) (hI : I.IsValid) (M : Fin I.num → Fin I.num)
    (k r : ℕ) (hk : k < I.manPref.length) :
    Option (Fin (csmtiToStableHRSCore I).numHospitals) :=
  have hmlen : I.manPref.length = I.num := hI.manPref_length
  have hwlen : I.womanPref.length = I.num := hI.womanPref_length
  have hkN : k < I.num := by omega
  match hmp : I.manPref.getD k default with
  | .tied wa _ =>
    have hbh : manBlockSize 8 3 I k = 8 := manBlockSize_of_tied 8 3 I hmp
    if (M ⟨k, hkN⟩).val = wa then
      if r = 0 then some (stFinW I (by rw [hwlen]; exact (M ⟨k, hkN⟩).isLt))
      else if r = 1 then some (stFinH I hk (r := 1) (by omega))
      else if r = 2 then some (stFinH I hk (r := 1) (by omega))
      else if r = 3 then some (stFinH I hk (r := 1) (by omega))
      else if r = 4 then some (stFinH I hk (r := 0) (by omega))
      else if r = 5 then none
      else if r = 6 then some (stFinH I hk (r := 2) (by omega))
      else if r = 7 then some (stFinH I hk (r := 3) (by omega))
      else if r = 8 then some (stFinH I hk (r := 4) (by omega))
      else if r = 9 then some (stFinH I hk (r := 5) (by omega))
      else if r = 10 then some (stFinH I hk (r := 6) (by omega))
      else some (stFinH I hk (r := 7) (by omega))
    else
      if r = 0 then some (stFinH I hk (r := 0) (by omega))
      else if r = 1 then some (stFinW I (by rw [hwlen]; exact (M ⟨k, hkN⟩).isLt))
      else if r = 2 then some (stFinH I hk (r := 0) (by omega))
      else if r = 3 then some (stFinH I hk (r := 0) (by omega))
      else if r = 4 then none
      else if r = 5 then some (stFinH I hk (r := 1) (by omega))
      else if r = 6 then some (stFinH I hk (r := 2) (by omega))
      else if r = 7 then some (stFinH I hk (r := 3) (by omega))
      else if r = 8 then some (stFinH I hk (r := 4) (by omega))
      else if r = 9 then some (stFinH I hk (r := 5) (by omega))
      else if r = 10 then some (stFinH I hk (r := 6) (by omega))
      else some (stFinH I hk (r := 7) (by omega))
  | .strict _ _ _ =>
    have hbh : manBlockSize 8 3 I k = 3 := manBlockSize_of_strict 8 3 I hmp
    if r = 0 then some (stFinW I (by rw [hwlen]; exact (M ⟨k, hkN⟩).isLt))
    else if r = 1 then some (stFinH I hk (r := 0) (by omega))
    else if r = 2 then some (stFinH I hk (r := 1) (by omega))
    else some (stFinH I hk (r := 2) (by omega))

private theorem stHospOfAux_congr (I : RawCSMTI) (hI : I.IsValid) (M : Fin I.num → Fin I.num)
    {k₁ k₂ r₁ r₂ : ℕ} (hk₁ : k₁ < I.manPref.length) (hk₂ : k₂ < I.manPref.length)
    (hk : k₁ = k₂) (hr : r₁ = r₂) :
    stHospOfAux I hI M k₁ r₁ hk₁ = stHospOfAux I hI M k₂ r₂ hk₂ := by
  subst hk hr; rfl

private noncomputable def stMatchingOf (I : RawCSMTI) (hI : I.IsValid) (M : Fin I.num → Fin I.num) :
    HRSMatching (csmtiToStableHRSCore I).numAgents (csmtiToStableHRSCore I).numHospitals :=
  ⟨fun a => stHospOfAux I hI M (stDecompA I a).1.1 (stDecompA I a).1.2 (stDecompA I a).2.1⟩

private theorem stMatchingOf_tied_a (I : RawCSMTI) (hI : I.IsValid) (M : Fin I.num → Fin I.num)
    {k wa wb r : ℕ} (hk : k < I.manPref.length) (hr : r < manBlockSize 12 4 I k)
    (hmp : I.manPref.getD k default = .tied wa wb)
    (hMa : (M ⟨k, by have := hI.manPref_length; omega⟩).val = wa) :
    let hbh : manBlockSize 8 3 I k = 8 := manBlockSize_of_tied 8 3 I hmp
    (stMatchingOf I hI M).hospital (stFinA I hk hr) =
      if r = 0 then
        some (stFinW I (by rw [hI.womanPref_length]; exact (M ⟨k, by
          have := hI.manPref_length; omega⟩).isLt))
      else if r = 1 then some (stFinH I hk (r := 1) (by omega))
      else if r = 2 then some (stFinH I hk (r := 1) (by omega))
      else if r = 3 then some (stFinH I hk (r := 1) (by omega))
      else if r = 4 then some (stFinH I hk (r := 0) (by omega))
      else if r = 5 then none
      else if r = 6 then some (stFinH I hk (r := 2) (by omega))
      else if r = 7 then some (stFinH I hk (r := 3) (by omega))
      else if r = 8 then some (stFinH I hk (r := 4) (by omega))
      else if r = 9 then some (stFinH I hk (r := 5) (by omega))
      else if r = 10 then some (stFinH I hk (r := 6) (by omega))
      else some (stFinH I hk (r := 7) (by omega)) := by
  have hd : (stDecompA I (stFinA I hk hr)).1 = (k, r) := stDecompA_eq I _ hk hr rfl
  change stHospOfAux I hI M _ _ _ = _
  rw [stHospOfAux_congr I hI M _ hk (congrArg Prod.fst hd) (congrArg Prod.snd hd)]
  unfold stHospOfAux
  split
  · rename_i wa' wb' heq
    rw [hmp] at heq; injection heq with hwa' hwb'; subst hwa'
    simp only [hMa, ↓reduceIte]
  · rename_i we wf wg heq; rw [hmp] at heq; cases heq

private theorem stMatchingOf_tied_b (I : RawCSMTI) (hI : I.IsValid) (M : Fin I.num → Fin I.num)
    {k wa wb r : ℕ} (hk : k < I.manPref.length) (hr : r < manBlockSize 12 4 I k)
    (hmp : I.manPref.getD k default = .tied wa wb)
    (hMb : (M ⟨k, by have := hI.manPref_length; omega⟩).val ≠ wa) :
    let hbh : manBlockSize 8 3 I k = 8 := manBlockSize_of_tied 8 3 I hmp
    (stMatchingOf I hI M).hospital (stFinA I hk hr) =
      if r = 0 then some (stFinH I hk (r := 0) (by omega))
      else if r = 1 then
        some (stFinW I (by rw [hI.womanPref_length]; exact (M ⟨k, by
          have := hI.manPref_length; omega⟩).isLt))
      else if r = 2 then some (stFinH I hk (r := 0) (by omega))
      else if r = 3 then some (stFinH I hk (r := 0) (by omega))
      else if r = 4 then none
      else if r = 5 then some (stFinH I hk (r := 1) (by omega))
      else if r = 6 then some (stFinH I hk (r := 2) (by omega))
      else if r = 7 then some (stFinH I hk (r := 3) (by omega))
      else if r = 8 then some (stFinH I hk (r := 4) (by omega))
      else if r = 9 then some (stFinH I hk (r := 5) (by omega))
      else if r = 10 then some (stFinH I hk (r := 6) (by omega))
      else some (stFinH I hk (r := 7) (by omega)) := by
  have hd : (stDecompA I (stFinA I hk hr)).1 = (k, r) := stDecompA_eq I _ hk hr rfl
  change stHospOfAux I hI M _ _ _ = _
  rw [stHospOfAux_congr I hI M _ hk (congrArg Prod.fst hd) (congrArg Prod.snd hd)]
  unfold stHospOfAux
  split
  · rename_i wa' wb' heq
    rw [hmp] at heq; injection heq with hwa' hwb'; subst hwa'
    simp only [hMb, ↓reduceIte]
  · rename_i we wf wg heq; rw [hmp] at heq; cases heq

private theorem stMatchingOf_strict (I : RawCSMTI) (hI : I.IsValid) (M : Fin I.num → Fin I.num)
    {k we wf wg r : ℕ} (hk : k < I.manPref.length) (hr : r < manBlockSize 12 4 I k)
    (hmp : I.manPref.getD k default = .strict we wf wg) :
    let hbh : manBlockSize 8 3 I k = 3 := manBlockSize_of_strict 8 3 I hmp
    (stMatchingOf I hI M).hospital (stFinA I hk hr) =
      if r = 0 then
        some (stFinW I (by rw [hI.womanPref_length]; exact (M ⟨k, by
          have := hI.manPref_length; omega⟩).isLt))
      else if r = 1 then some (stFinH I hk (r := 0) (by omega))
      else if r = 2 then some (stFinH I hk (r := 1) (by omega))
      else some (stFinH I hk (r := 2) (by omega)) := by
  have hd : (stDecompA I (stFinA I hk hr)).1 = (k, r) := stDecompA_eq I _ hk hr rfl
  change stHospOfAux I hI M _ _ _ = _
  rw [stHospOfAux_congr I hI M _ hk (congrArg Prod.fst hd) (congrArg Prod.snd hd)]
  unfold stHospOfAux
  split
  · rename_i wa' wb' heq; rw [hmp] at heq; cases heq
  · rfl

private theorem stMatchingOf_hIR (I : RawCSMTI) (hI : I.IsValid) (M : Fin I.num → Fin I.num)
    (hacc : ∀ m : Fin I.num, (M m).val ∈ (I.manPref.getD m.val default).women) :
    let G := (csmtiToStableHRSCore I).toHRSInstance (csmtiToStableHRSCore_isValid I hI)
    ∀ a h, (stMatchingOf I hI M).hospital a = some h → h ∈ G.agentPref a := by
  intro G a h ha_eq
  have hmlen : I.manPref.length = I.num := hI.manPref_length
  obtain ⟨⟨k, r⟩, hk, hr, heq_a⟩ := stDecompA I a; dsimp only at hk hr heq_a
  have ha_fin : a = stFinA I hk hr := Fin.ext heq_a
  subst ha_fin
  rw [RawHRS.mem_toHRSInstance_agentPref,
    show (stFinA I hk hr).val = stAgentBase I k + r from rfl, st_agentPref_getD I hk hr]
  have hm_acc := hacc ⟨k, by omega⟩
  cases hmp : I.manPref.getD k default with
  | tied wa wb =>
    rw [stManAgentPrefs_of_tied I hmp]
    rw [hmp] at hm_acc
    simp only [ManPref.women_tied, List.mem_cons, List.not_mem_nil, or_false] at hm_acc
    have hba : manBlockSize 12 4 I k = 12 := manBlockSize_of_tied 12 4 I hmp
    by_cases hMa : (M ⟨k, by omega⟩).val = wa
    · have hval := stMatchingOf_tied_a I hI M hk hr hmp hMa
      rw [ha_eq] at hval
      have hr12 : r < 12 := by omega
      interval_cases r <;>
        simp only [↓reduceIte, reduceCtorEq, Nat.one_ne_zero, Nat.reduceEqDiff] at hval <;>
        (have hv := congrArg Fin.val (Option.some.inj hval.symm);
         simp [hMa] at hv; simp [hv])
    · have hMb : (M ⟨k, by omega⟩).val = wb := hm_acc.resolve_left hMa
      have hval := stMatchingOf_tied_b I hI M hk hr hmp hMa
      rw [ha_eq] at hval
      have hr12 : r < 12 := by omega
      interval_cases r <;>
        simp only [↓reduceIte, reduceCtorEq, Nat.one_ne_zero, Nat.reduceEqDiff] at hval <;>
        (have hv := congrArg Fin.val (Option.some.inj hval.symm);
         simp [hMb] at hv; simp [hv])
  | strict we wf wg =>
    rw [stManAgentPrefs_of_strict I hmp]
    rw [hmp] at hm_acc
    simp only [ManPref.women_strict, List.mem_cons, List.not_mem_nil, or_false] at hm_acc
    have hba : manBlockSize 12 4 I k = 4 := manBlockSize_of_strict 12 4 I hmp
    have hval := stMatchingOf_strict I hI M hk hr hmp
    rw [ha_eq] at hval
    have hr4 : r < 4 := by omega
    interval_cases r <;> simp only [↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff] at hval
    · have hv := congrArg Fin.val (Option.some.inj hval.symm)
      simp only [stFinW_val] at hv; rw [← hv]
      simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false]
      rcases hm_acc with h1 | h2 | h3 <;> [exact Or.inl h1; exact Or.inr (Or.inl h2);
        exact Or.inr (Or.inr (Or.inl h3))]
    · have hv := congrArg Fin.val (Option.some.inj hval.symm)
      simp only [stFinH_val, Nat.add_zero] at hv; simp [hv]
    · have hv := congrArg Fin.val (Option.some.inj hval.symm)
      simp only [stFinH_val] at hv; simp [hv]
    · have hv := congrArg Fin.val (Option.some.inj hval.symm)
      simp only [stFinH_val] at hv; simp [hv]

private theorem stMatchingOf_res_woman (I : RawCSMTI) (hI : I.IsValid) (M : Fin I.num → Fin I.num)
    (hbij : Function.Bijective M)
    (hacc : ∀ m : Fin I.num, (M m).val ∈ (I.manPref.getD m.val default).women)
    {w : Fin I.num} (hw : w.val < I.womanPref.length) {m' : Fin I.num} (hm' : M m' = w) :
    ∃ hlt : manAgentForWoman 12 4 I w.val m'.val < (csmtiToStableHRSCore I).numAgents,
      (stMatchingOf I hI M).residents (stFinW I hw) =
        {⟨manAgentForWoman 12 4 I w.val m'.val, hlt⟩} := by
  have hmlen : I.manPref.length = I.num := hI.manPref_length
  have hwlen : I.womanPref.length = I.num := hI.womanPref_length
  have hm'_lt : m'.val < I.manPref.length := by omega
  have hm'_acc := hacc m'
  rw [hm'] at hm'_acc
  have hm'_in_w : m'.val ∈ I.womanPref.getD w.val [] :=
    (hI.mutual_accept m'.val m'.isLt w.val w.isLt).1 hm'_acc
  have hlt := womanHospPref_lt 12 4 (by decide) (by decide) I hI w.isLt
    (a := manAgentForWoman 12 4 I w.val m'.val)
    (by rw [womanHospPref_eq_map]; exact List.mem_map.2 ⟨m'.val, hm'_in_w, rfl⟩)
  have hlt' : manAgentForWoman 12 4 I w.val m'.val < (csmtiToStableHRSCore I).numAgents := by
    rwa [csmtiToStableHRSCore_numAgents, hmlen]
  refine ⟨hlt', ?_⟩
  let am' : Fin (csmtiToStableHRSCore I).numAgents :=
    ⟨manAgentForWoman 12 4 I w.val m'.val, hlt'⟩
  have hmw : (M m').val = w.val := congrArg Fin.val hm'
  have ham'_eq : (stMatchingOf I hI M).hospital am' = some (stFinW I hw) := by
    cases hmp : I.manPref.getD m'.val default with
    | tied wa wb =>
      rw [hmp] at hm'_acc
      simp only [ManPref.women_tied, List.mem_cons, List.not_mem_nil, or_false] at hm'_acc
      have hba : manBlockSize 12 4 I m'.val = 12 := manBlockSize_of_tied 12 4 I hmp
      by_cases hwa : w.val = wa
      · have ham_fin : am' = stFinA I hm'_lt (r := 0) (by omega) :=
          Fin.ext (by
            simp [am', stAgentBase_eq_offset, manAgentForWoman_of_tied_left 12 4 I hmp hwa])
        rw [ham_fin, stMatchingOf_tied_a I hI M hm'_lt (by omega) hmp (by rw [hm', hwa])]
        simp only [↓reduceIte]; congr 1; exact Fin.ext hmw
      · have ham_fin : am' = stFinA I hm'_lt (r := 1) (by omega) :=
          Fin.ext (by
            simp [am', stAgentBase_eq_offset, manAgentForWoman_of_tied_right 12 4 I hmp hwa])
        rw [ham_fin, stMatchingOf_tied_b I hI M hm'_lt (by omega) hmp (by rw [hm']; exact hwa)]
        simp only [Nat.one_ne_zero, ↓reduceIte]; congr 1; exact Fin.ext hmw
    | strict we wf wg =>
      have hba : manBlockSize 12 4 I m'.val = 4 := manBlockSize_of_strict 12 4 I hmp
      have ham_fin : am' = stFinA I hm'_lt (r := 0) (by omega) :=
        Fin.ext (by simp [am', stAgentBase_eq_offset, manAgentForWoman_of_strict 12 4 I hmp])
      rw [ham_fin, stMatchingOf_strict I hI M hm'_lt (by omega) hmp]
      simp only [↓reduceIte]; congr 1; exact Fin.ext hmw
  ext a
  simp only [ManyToOneMatching.mem_residents, Finset.mem_singleton]
  constructor
  · intro ha
    obtain ⟨⟨k, r⟩, hk, hr, heq_a⟩ := stDecompA I a; dsimp only at hk hr heq_a
    have ha_fin : a = stFinA I hk hr := Fin.ext heq_a
    subst ha_fin
    have hHge : I.womanPref.length ≤ stHospBase I k := stHospBase_ge_womanPref I k
    cases hmp : I.manPref.getD k default with
    | tied wa wb =>
      have hba : manBlockSize 12 4 I k = 12 := manBlockSize_of_tied 12 4 I hmp
      by_cases hMa : (M ⟨k, by omega⟩).val = wa
      · have hval := stMatchingOf_tied_a I hI M hk hr hmp hMa
        rw [ha] at hval
        have hr12 : r < 12 := by omega
        interval_cases r <;>
          simp only [↓reduceIte, reduceCtorEq, Nat.one_ne_zero, Nat.reduceEqDiff] at hval
        · have hMk : M ⟨k, by omega⟩ = w := by
            have hv := congrArg Fin.val (Option.some.inj hval)
            exact Fin.ext (by simpa using hv.symm)
          have hkm' : (⟨k, by omega⟩ : Fin I.num) = m' := hbij.1 (hMk.trans hm'.symm)
          have hkeq : k = m'.val := congrArg Fin.val hkm'
          apply Fin.ext
          simp [stAgentBase_eq_offset, ← hkeq,
            manAgentForWoman_of_tied_left 12 4 I hmp
              (show w.val = wa from (congrArg Fin.val hMk).symm.trans hMa)]
        all_goals
          have hv := congrArg Fin.val (Option.some.inj hval)
          simp only [stFinW_val, stFinH_val] at hv; omega
      · have hval := stMatchingOf_tied_b I hI M hk hr hmp hMa
        rw [ha] at hval
        have hr12 : r < 12 := by omega
        interval_cases r <;>
          simp only [↓reduceIte, reduceCtorEq, Nat.one_ne_zero, Nat.reduceEqDiff] at hval
        · have hv := congrArg Fin.val (Option.some.inj hval)
          simp only [stFinW_val, stFinH_val] at hv; omega
        · have hMk : M ⟨k, by omega⟩ = w := by
            have hv := congrArg Fin.val (Option.some.inj hval)
            exact Fin.ext (by simpa using hv.symm)
          have hkm' : (⟨k, by omega⟩ : Fin I.num) = m' := hbij.1 (hMk.trans hm'.symm)
          have hkeq : k = m'.val := congrArg Fin.val hkm'
          have hne_wa : w.val ≠ wa := by rw [← congrArg Fin.val hMk]; exact hMa
          apply Fin.ext
          simp [stAgentBase_eq_offset, ← hkeq,
            manAgentForWoman_of_tied_right 12 4 I hmp hne_wa]
        all_goals
          have hv := congrArg Fin.val (Option.some.inj hval)
          simp only [stFinW_val, stFinH_val] at hv; omega
    | strict we wf wg =>
      have hba : manBlockSize 12 4 I k = 4 := manBlockSize_of_strict 12 4 I hmp
      have hval := stMatchingOf_strict I hI M hk hr hmp
      rw [ha] at hval
      have hr4 : r < 4 := by omega
      interval_cases r <;> simp only [↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff] at hval
      · have hMk : M ⟨k, by omega⟩ = w := by
          have hv := congrArg Fin.val (Option.some.inj hval)
          exact Fin.ext (by simpa using hv.symm)
        have hkm' : (⟨k, by omega⟩ : Fin I.num) = m' := hbij.1 (hMk.trans hm'.symm)
        have hkeq : k = m'.val := congrArg Fin.val hkm'
        apply Fin.ext
        simp [stAgentBase_eq_offset, ← hkeq, manAgentForWoman_of_strict 12 4 I hmp]
      all_goals
        have hv := congrArg Fin.val (Option.some.inj hval)
        simp only [stFinW_val, stFinH_val] at hv; omega
  · rintro rfl; exact ham'_eq

private theorem st_sz_manAgent (I : RawCSMTI) (hI : I.IsValid) (w m : Fin I.num)
    (hlt : manAgentForWoman 12 4 I w.val m.val < (csmtiToStableHRSCore I).numAgents) :
    ((csmtiToStableHRSCore I).toHRSInstance (csmtiToStableHRSCore_isValid I hI)).agentSize
      ⟨manAgentForWoman 12 4 I w.val m.val, hlt⟩ = 1 := by
  have hm' : m.val < I.manPref.length := by have := hI.manPref_length; omega
  rw [RawHRS.agentSize_toHRSInstance]; dsimp
  cases hmp : I.manPref.getD m.val default with
  | strict _ _ _ =>
    rw [manAgentForWoman_of_strict 12 4 I hmp,
      show manOffset 12 4 I m.val = stAgentBase I m.val + 0 from rfl,
      st_agentSize_getD I hm' (by rw [manBlockSize_of_strict 12 4 I hmp]; omega),
      stManAgentSizes_of_strict I hmp]; rfl
  | tied wa wb =>
    by_cases hwa : w.val = wa
    · rw [manAgentForWoman_of_tied_left 12 4 I hmp hwa,
        show manOffset 12 4 I m.val = stAgentBase I m.val + 0 from rfl,
        st_agentSize_getD I hm' (by rw [manBlockSize_of_tied 12 4 I hmp]; omega),
        stManAgentSizes_of_tied I hmp]; rfl
    · rw [manAgentForWoman_of_tied_right 12 4 I hmp hwa,
        show manOffset 12 4 I m.val + 1 = stAgentBase I m.val + 1 from rfl,
        st_agentSize_getD I hm' (r := 1) (by rw [manBlockSize_of_tied 12 4 I hmp]; omega),
        stManAgentSizes_of_tied I hmp]; rfl

private theorem stMatchingOf_cap (I : RawCSMTI) (hI : I.IsValid) (M : Fin I.num → Fin I.num)
    (hbij : Function.Bijective M)
    (hacc : ∀ m : Fin I.num, (M m).val ∈ (I.manPref.getD m.val default).women) :
    let G := (csmtiToStableHRSCore I).toHRSInstance (csmtiToStableHRSCore_isValid I hI)
    ∀ h, G.occupancy (stMatchingOf I hI M) h ≤ G.hospCap h := by
  intro G h
  have hmlen : I.manPref.length = I.num := hI.manPref_length
  have hwlen : I.womanPref.length = I.num := hI.womanPref_length
  have hIR := stMatchingOf_hIR I hI M hacc
  have hres_man_same_block : ∀ {k r₂ : ℕ} (hk : k < I.manPref.length)
      (hr₂ : r₂ < manBlockSize 8 3 I k) {x : Fin (csmtiToStableHRSCore I).numAgents},
      x ∈ (stMatchingOf I hI M).residents (stFinH I hk hr₂) →
      ∃ r₁, ∃ hr₁ : r₁ < manBlockSize 12 4 I k, x = stFinA I hk hr₁ := by
    intro k r₂ hk hr₂ x hx
    have hx' := (ManyToOneMatching.mem_residents).1 hx
    have hmem := (RawHRS.mem_toHRSInstance_hospPref _ _ (stFinH I hk hr₂) x).1
      ((G.mutual_accept x (stFinH I hk hr₂)).1 (hIR x _ hx'))
    rw [show (stFinH I hk hr₂).val = stHospBase I k + r₂ from rfl,
      st_hospPref_getD_man I hk hr₂] at hmem
    cases hmp : I.manPref.getD k default with
    | tied _ _ =>
      rw [stManHospPrefs_of_tied I hmp] at hmem
      rw [manBlockSize_of_tied 8 3 I hmp] at hr₂
      have hba : manBlockSize 12 4 I k = 12 := manBlockSize_of_tied 12 4 I hmp
      interval_cases r₂ <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
          or_false] at hmem
      · rcases hmem with h | h | h | h
        · exact ⟨2, by omega, Fin.ext h⟩
        · exact ⟨4, by omega, Fin.ext h⟩
        · exact ⟨0, by omega, Fin.ext h⟩
        · exact ⟨3, by omega, Fin.ext h⟩
      · rcases hmem with h | h | h | h
        · exact ⟨3, by omega, Fin.ext h⟩
        · exact ⟨5, by omega, Fin.ext h⟩
        · exact ⟨1, by omega, Fin.ext h⟩
        · exact ⟨2, by omega, Fin.ext h⟩
      · rcases hmem with h | h
        · exact ⟨0, by omega, Fin.ext h⟩
        · exact ⟨6, by omega, Fin.ext h⟩
      · rcases hmem with h | h
        · exact ⟨7, by omega, Fin.ext h⟩
        · exact ⟨6, by omega, Fin.ext h⟩
      · rcases hmem with h | h | h
        · exact ⟨6, by omega, Fin.ext h⟩
        · exact ⟨8, by omega, Fin.ext h⟩
        · exact ⟨7, by omega, Fin.ext h⟩
      · rcases hmem with h | h
        · exact ⟨1, by omega, Fin.ext h⟩
        · exact ⟨9, by omega, Fin.ext h⟩
      · rcases hmem with h | h
        · exact ⟨10, by omega, Fin.ext h⟩
        · exact ⟨9, by omega, Fin.ext h⟩
      · rcases hmem with h | h | h
        · exact ⟨9, by omega, Fin.ext h⟩
        · exact ⟨11, by omega, Fin.ext h⟩
        · exact ⟨10, by omega, Fin.ext h⟩
    | strict _ _ _ =>
      rw [stManHospPrefs_of_strict I hmp] at hmem
      rw [manBlockSize_of_strict 8 3 I hmp] at hr₂
      have hba : manBlockSize 12 4 I k = 4 := manBlockSize_of_strict 12 4 I hmp
      interval_cases r₂ <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
          or_false] at hmem
      · rcases hmem with h | h
        · exact ⟨0, by omega, Fin.ext h⟩
        · exact ⟨1, by omega, Fin.ext h⟩
      · rcases hmem with h | h
        · exact ⟨2, by omega, Fin.ext h⟩
        · exact ⟨1, by omega, Fin.ext h⟩
      · rcases hmem with h | h | h
        · exact ⟨1, by omega, Fin.ext h⟩
        · exact ⟨3, by omega, Fin.ext h⟩
        · exact ⟨2, by omega, Fin.ext h⟩
  by_cases hw : h.val < I.womanPref.length
  · obtain ⟨m', hm'⟩ := hbij.2 ⟨h.val, by omega⟩
    obtain ⟨hlt, hres⟩ := stMatchingOf_res_woman I hI M hbij hacc hw hm'
    have hh_eq : h = stFinW I hw := Fin.ext rfl
    rw [hh_eq, G.occupancy_of_residents_singleton hres,
      st_sz_manAgent I hI ⟨h.val, by omega⟩ m' hlt, RawHRS.hospCap_toHRSInstance,
      show (stFinW I hw).val = h.val from rfl, st_hospCap_getD_woman I hw]
  · have hsub : h.val - I.womanPref.length < manOffset 8 3 I I.manPref.length := by
      have hlt := Nat.lt_of_lt_of_eq h.isLt (csmtiToStableHRSCore_numHospitals I); omega
    obtain ⟨k, hk, r₂, hr₂, heq⟩ := exists_manBlock_of_lt 8 3 I le_rfl hsub
    have hh_eq : h = stFinH I hk hr₂ := Fin.ext (by rw [stFinH_val, stHospBase_eq_offset]; omega)
    rw [hh_eq]
    have hHge : I.womanPref.length ≤ stHospBase I k := stHospBase_ge_womanPref I k
    cases hmp : I.manPref.getD k default with
    | tied wa wb =>
      have hba : manBlockSize 12 4 I k = 12 := manBlockSize_of_tied 12 4 I hmp
      have hbh : manBlockSize 8 3 I k = 8 := manBlockSize_of_tied 8 3 I hmp
      have hsz_r : ∀ (r : ℕ) (hr : r < 12), G.agentSize (stFinA I hk (r := r) (by omega)) =
          (if r = 4 ∨ r = 5 ∨ r = 8 ∨ r = 11 then 3 else 1) := by
        intro r hr
        rw [RawHRS.agentSize_toHRSInstance, show (stFinA I hk (by omega)).val =
          stAgentBase I k + r from rfl, st_agentSize_getD I hk (by omega),
          stManAgentSizes_of_tied I hmp]
        interval_cases r <;> decide
      have hq_r : G.hospCap (stFinH I hk hr₂) =
          (if r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 4 ∨ r₂ = 7 then 3 else 1) := by
        rw [RawHRS.hospCap_toHRSInstance, show (stFinH I hk hr₂).val =
          stHospBase I k + r₂ from rfl, st_hospCap_getD_man I hk hr₂,
          stManHospCaps_of_tied I hmp]
        have hr8 : r₂ < 8 := by omega
        interval_cases r₂ <;> decide
      rw [hq_r]
      have hr8 : r₂ < 8 := by omega
      by_cases hMa : (M ⟨k, by omega⟩).val = wa
      · have hsub_res : ∀ x ∈ (stMatchingOf I hI M).residents (stFinH I hk hr₂),
            x ∈ (if r₂ = 0 then {stFinA I hk (r := 4) (by omega)}
              else if r₂ = 1 then {stFinA I hk (r := 1) (by omega),
                stFinA I hk (r := 2) (by omega), stFinA I hk (r := 3) (by omega)}
              else if r₂ = 2 then {stFinA I hk (r := 6) (by omega)}
              else if r₂ = 3 then {stFinA I hk (r := 7) (by omega)}
              else if r₂ = 4 then {stFinA I hk (r := 8) (by omega)}
              else if r₂ = 5 then {stFinA I hk (r := 9) (by omega)}
              else if r₂ = 6 then {stFinA I hk (r := 10) (by omega)}
              else {stFinA I hk (r := 11) (by omega)} :
              Finset (Fin (csmtiToStableHRSCore I).numAgents)) := by
          intro x hx
          obtain ⟨r₁, hr₁, rfl⟩ := hres_man_same_block hk hr₂ hx
          have hx' := (ManyToOneMatching.mem_residents).1 hx
          rw [stMatchingOf_tied_a I hI M hk hr₁ hmp hMa] at hx'
          have hr12 : r₁ < 12 := by omega
          interval_cases r₁ <;>
            simp only [↓reduceIte, reduceCtorEq, Nat.one_ne_zero, Nat.reduceEqDiff] at hx'
          · have hv := congrArg Fin.val (Option.some.inj hx')
            simp only [stFinW_val, stFinH_val] at hv
            have hltM := (M ⟨k, by omega⟩).isLt; omega
          all_goals
            have hv := congrArg Fin.val (Option.some.inj hx'); simp only [stFinH_val] at hv
            have hr2_val := Nat.add_left_cancel hv.symm; subst hr2_val; simp
        have hle := Finset.sum_le_sum_of_subset (f := G.agentSize) hsub_res
        change ∑ x ∈ (stMatchingOf I hI M).residents (stFinH I hk hr₂), G.agentSize x ≤ _
        refine le_trans hle ?_
        interval_cases r₂ <;> simp only [↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff]
        all_goals first
        | (rw [Finset.sum_singleton, hsz_r _ (by decide)]; decide)
        | (rw [Finset.sum_insert (by simp [Fin.ext_iff]),
            Finset.sum_pair (fin_val_ne (by simp only [stFinA_val]; omega)),
            hsz_r _ (by decide), hsz_r _ (by decide), hsz_r _ (by decide)]; decide)
      · have hsub_res : ∀ x ∈ (stMatchingOf I hI M).residents (stFinH I hk hr₂),
            x ∈ (if r₂ = 0 then {stFinA I hk (r := 0) (by omega),
                stFinA I hk (r := 2) (by omega), stFinA I hk (r := 3) (by omega)}
              else if r₂ = 1 then {stFinA I hk (r := 5) (by omega)}
              else if r₂ = 2 then {stFinA I hk (r := 6) (by omega)}
              else if r₂ = 3 then {stFinA I hk (r := 7) (by omega)}
              else if r₂ = 4 then {stFinA I hk (r := 8) (by omega)}
              else if r₂ = 5 then {stFinA I hk (r := 9) (by omega)}
              else if r₂ = 6 then {stFinA I hk (r := 10) (by omega)}
              else {stFinA I hk (r := 11) (by omega)} :
              Finset (Fin (csmtiToStableHRSCore I).numAgents)) := by
          intro x hx
          obtain ⟨r₁, hr₁, rfl⟩ := hres_man_same_block hk hr₂ hx
          have hx' := (ManyToOneMatching.mem_residents).1 hx
          rw [stMatchingOf_tied_b I hI M hk hr₁ hmp hMa] at hx'
          have hr12 : r₁ < 12 := by omega
          interval_cases r₁ <;>
            simp only [↓reduceIte, reduceCtorEq, Nat.one_ne_zero, Nat.reduceEqDiff] at hx'
          · have hv := congrArg Fin.val (Option.some.inj hx'); simp only [stFinH_val] at hv
            have hr2_val : r₂ = 0 := by omega
            subst hr2_val; simp
          · have hv := congrArg Fin.val (Option.some.inj hx')
            simp only [stFinW_val, stFinH_val] at hv
            have hltM := (M ⟨k, by omega⟩).isLt; omega
          all_goals
            have hv := congrArg Fin.val (Option.some.inj hx'); simp only [stFinH_val] at hv
            have hr2_val := Nat.add_left_cancel hv.symm; subst hr2_val; simp
        have hle := Finset.sum_le_sum_of_subset (f := G.agentSize) hsub_res
        change ∑ x ∈ (stMatchingOf I hI M).residents (stFinH I hk hr₂), G.agentSize x ≤ _
        refine le_trans hle ?_
        interval_cases r₂ <;> simp only [↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff]
        all_goals first
        | (rw [Finset.sum_singleton, hsz_r _ (by decide)]; decide)
        | (rw [Finset.sum_insert (by simp [Fin.ext_iff]),
            Finset.sum_pair (fin_val_ne (by simp only [stFinA_val]; omega)),
            hsz_r _ (by decide), hsz_r _ (by decide), hsz_r _ (by decide)]; decide)
    | strict we wf wg =>
      have hba : manBlockSize 12 4 I k = 4 := manBlockSize_of_strict 12 4 I hmp
      have hbh : manBlockSize 8 3 I k = 3 := manBlockSize_of_strict 8 3 I hmp
      have hsz_r : ∀ (r : ℕ) (hr : r < 4), G.agentSize (stFinA I hk (r := r) (by omega)) =
          (if r = 3 then 3 else 1) := by
        intro r hr
        rw [RawHRS.agentSize_toHRSInstance, show (stFinA I hk (by omega)).val =
          stAgentBase I k + r from rfl, st_agentSize_getD I hk (by omega),
          stManAgentSizes_of_strict I hmp]
        interval_cases r <;> decide
      have hq_r : G.hospCap (stFinH I hk hr₂) = (if r₂ = 2 then 3 else 1) := by
        rw [RawHRS.hospCap_toHRSInstance, show (stFinH I hk hr₂).val =
          stHospBase I k + r₂ from rfl, st_hospCap_getD_man I hk hr₂,
          stManHospCaps_of_strict I hmp]
        have hr3 : r₂ < 3 := by omega
        interval_cases r₂ <;> decide
      rw [hq_r]
      have hr3 : r₂ < 3 := by omega
      have hsub_res : ∀ x ∈ (stMatchingOf I hI M).residents (stFinH I hk hr₂),
          x ∈ (if r₂ = 0 then {stFinA I hk (r := 1) (by omega)}
            else if r₂ = 1 then {stFinA I hk (r := 2) (by omega)}
            else {stFinA I hk (r := 3) (by omega)} :
            Finset (Fin (csmtiToStableHRSCore I).numAgents)) := by
        intro x hx
        obtain ⟨r₁, hr₁, rfl⟩ := hres_man_same_block hk hr₂ hx
        have hx' := (ManyToOneMatching.mem_residents).1 hx
        rw [stMatchingOf_strict I hI M hk hr₁ hmp] at hx'
        have hr4 : r₁ < 4 := by omega
        interval_cases r₁ <;> simp only [↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff] at hx'
        · have hv := congrArg Fin.val (Option.some.inj hx')
          simp only [stFinW_val, stFinH_val] at hv
          have hltM := (M ⟨k, by omega⟩).isLt; omega
        all_goals
          have hv := congrArg Fin.val (Option.some.inj hx'); simp only [stFinH_val] at hv
          have hr2_val := Nat.add_left_cancel hv.symm; subst hr2_val; simp
      have hle := Finset.sum_le_sum_of_subset (f := G.agentSize) hsub_res
      change ∑ x ∈ (stMatchingOf I hI M).residents (stFinH I hk hr₂), G.agentSize x ≤ _
      refine le_trans hle ?_
      interval_cases r₂ <;> simp only [↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff,
        Finset.sum_singleton] <;> rw [hsz_r] <;> decide

private theorem st_no_block_full_better {m n : ℕ} {G : HRSInstance m n} {N : HRSMatching m n}
    {a b : Fin m} {h : Fin n} (hb : N.hospital b = some h) (hsq : G.agentSize b = G.hospCap h)
    (hpref : G.HospPrefers h b a) : ¬ G.IsBlockingPair N a h := by
  intro ⟨_, _, _, X, hXsub, hXpref, hcap⟩
  have hb_mem : b ∈ N.residents h := (ManyToOneMatching.mem_residents).2 hb
  have hb_notX : b ∉ X := fun hbX => G.hospPrefers_asymm hpref (hXpref b hbX)
  have hXsub' : X ⊆ (N.residents h).erase b := Finset.subset_erase.2 ⟨hXsub, hb_notX⟩
  have hsum_erase : ∑ x ∈ (N.residents h).erase b, G.agentSize x + G.agentSize b =
      G.occupancy N h := Finset.sum_erase_add _ _ hb_mem
  have hXle : ∑ x ∈ X, G.agentSize x ≤ ∑ x ∈ (N.residents h).erase b, G.agentSize x :=
    Finset.sum_le_sum_of_subset hXsub'
  have ha_pos := G.agentSize_pos a
  omega

private theorem st_no_block_3_better {m n : ℕ} {G : HRSInstance m n} {N : HRSMatching m n}
    {a b₁ b₂ b₃ : Fin m} {h : Fin n}
    (hCap : G.occupancy N h ≤ G.hospCap h)
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃)
    (hb1 : N.hospital b₁ = some h) (hb2 : N.hospital b₂ = some h) (hb3 : N.hospital b₃ = some h)
    (hs1 : G.agentSize b₁ = 1) (hs2 : G.agentSize b₂ = 1) (hs3 : G.agentSize b₃ = 1)
    (hsa : G.agentSize a = 3) (hqh : G.hospCap h = 3)
    (hpref : G.HospPrefers h b₁ a) : ¬ G.IsBlockingPair N a h := by
  intro ⟨_, _, _, X, hXsub, hXpref, hcap⟩
  have hsub3 : ({b₁, b₂, b₃} : Finset _) ⊆ N.residents h := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact (ManyToOneMatching.mem_residents).2 ‹_›
  have hb1_mem : b₁ ∈ N.residents h := (ManyToOneMatching.mem_residents).2 hb1
  have hb1_notX : b₁ ∉ X := fun hbX => G.hospPrefers_asymm hpref (hXpref b₁ hbX)
  have hXsub' : X ⊆ (N.residents h).erase b₁ := Finset.subset_erase.2 ⟨hXsub, hb1_notX⟩
  have hsum_erase : ∑ x ∈ (N.residents h).erase b₁, G.agentSize x + G.agentSize b₁ =
      G.occupancy N h := Finset.sum_erase_add _ _ hb1_mem
  have hXle : ∑ x ∈ X, G.agentSize x ≤ ∑ x ∈ (N.residents h).erase b₁, G.agentSize x :=
    Finset.sum_le_sum_of_subset hXsub'
  have hocc_ge : 3 ≤ G.occupancy N h := by
    have hle := Finset.sum_le_sum_of_subset (f := G.agentSize) hsub3
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, hs1, hs2, hs3] at hle
    exact hle
  omega

/-- **Lemma (`lem:reducXtoG`, `main.tex:663`)**: If `I` admits a complete stable matching `M`, then
the Section 4 reduced HRS instance `G` admits a stable matching `M'` (constructed via `T_j^a`,
`T_j^b`, `S_j^1`, `S_j^2`, `{(a_s, h_i)}`, and `S_s`). -/
theorem lem_reducXtoG (I : RawCSMTI) (hI : I.IsValid) (hM : I.HasCompleteStableMatching) :
    ∃ N : HRSMatching (csmtiToStableHRSCore I).numAgents (csmtiToStableHRSCore I).numHospitals,
      ((csmtiToStableHRSCore I).toHRSInstance (csmtiToStableHRSCore_isValid I hI)).IsStable N := by
  classical
  set G := (csmtiToStableHRSCore I).toHRSInstance (csmtiToStableHRSCore_isValid I hI)
  obtain ⟨M, hbij, hacc, hstab⟩ := hM
  have hmlen : I.manPref.length = I.num := hI.manPref_length
  have hwlen : I.womanPref.length = I.num := hI.womanPref_length
  let N := stMatchingOf I hI M
  have hIR := stMatchingOf_hIR I hI M hacc
  have hCap := stMatchingOf_cap I hI M hbij hacc
  have hN_tied_a := fun {k wa wb r : ℕ} hk hr hmp hMa =>
    stMatchingOf_tied_a I hI M (k := k) (wa := wa) (wb := wb) (r := r) hk hr hmp hMa
  have hN_tied_b := fun {k wa wb r : ℕ} hk hr hmp hMb =>
    stMatchingOf_tied_b I hI M (k := k) (wa := wa) (wb := wb) (r := r) hk hr hmp hMb
  have hN_strict := fun {k we wf wg r : ℕ} hk hr hmp =>
    stMatchingOf_strict I hI M (k := k) (we := we) (wf := wf) (wg := wg) (r := r) hk hr hmp
  have hres_woman := @stMatchingOf_res_woman I hI M hbij hacc
  have hsz_manAgent : ∀ (w m : Fin I.num)
      (hlt : manAgentForWoman 12 4 I w.val m.val < (csmtiToStableHRSCore I).numAgents),
      G.agentSize ⟨manAgentForWoman 12 4 I w.val m.val, hlt⟩ = 1 :=
    fun w m hlt => st_sz_manAgent I hI w m hlt
  have hno_block_full_better := @st_no_block_full_better _ _ G N
  have hno_block_3_better := fun {a b₁ b₂ b₃ h} =>
    @st_no_block_3_better _ _ G N a b₁ b₂ b₃ h (hCap h)
  -- Prove N is stable!
  refine ⟨N, ⟨hIR, hCap⟩, fun a h hbp => ?_⟩
  obtain ⟨⟨k, r⟩, hk, hr, heq_a⟩ := stDecompA I a; dsimp only at hk hr heq_a
  have ha_fin : a = stFinA I hk hr := Fin.ext heq_a
  subst ha_fin
  have hHge : I.womanPref.length ≤ stHospBase I k := stHospBase_ge_womanPref I k
  have hmem_h : h.val ∈ (stManAgentPrefs I k).getD r [] := by
    have hm := (RawHRS.mem_toHRSInstance_agentPref _ _ (stFinA I hk hr) h).1 hbp.1
    rwa [show (stFinA I hk hr).val = stAgentBase I k + r from rfl,
      st_agentPref_getD I hk hr] at hm
  have hpref_a := hbp.2.2.1
  -- Helper: if agent a is matched to its first choice h0, it cannot prefer any h
  have hfirst_no_block : ∀ {h0 : Fin (csmtiToStableHRSCore I).numHospitals},
      N.hospital (stFinA I hk hr) = some h0 →
      ((csmtiToStableHRSCore I).agentPref.getD (stAgentBase I k + r) []).idxOf h0.val = 0 →
      False := by
    intro h0 hN0 hidx0
    rw [hN0, G.agentPrefers_iff] at hpref_a
    have hlt := hpref_a.2
    change (G.agentPref (stFinA I hk hr)).idxOf h < (G.agentPref (stFinA I hk hr)).idxOf h0 at hlt
    rw [RawHRS.idxOf_toHRSInstance_agentPref, RawHRS.idxOf_toHRSInstance_agentPref] at hlt
    change ((csmtiToStableHRSCore I).agentPref.getD (stAgentBase I k + r) []).idxOf h.val <
      ((csmtiToStableHRSCore I).agentPref.getD (stAgentBase I k + r) []).idxOf h0.val at hlt
    omega
  -- Helper: if agent a is matched to 2nd choice h1 (idx 1) and prefers h, then h has idx 0
  have hsecond_only_first : ∀ {h1 : Fin (csmtiToStableHRSCore I).numHospitals},
      N.hospital (stFinA I hk hr) = some h1 →
      ((csmtiToStableHRSCore I).agentPref.getD (stAgentBase I k + r) []).idxOf h1.val = 1 →
      ((csmtiToStableHRSCore I).agentPref.getD (stAgentBase I k + r) []).idxOf h.val = 0 := by
    intro h1 hN1 hidx1
    rw [hN1, G.agentPrefers_iff] at hpref_a
    have hlt := hpref_a.2
    change (G.agentPref (stFinA I hk hr)).idxOf h < (G.agentPref (stFinA I hk hr)).idxOf h1 at hlt
    rw [RawHRS.idxOf_toHRSInstance_agentPref, RawHRS.idxOf_toHRSInstance_agentPref] at hlt
    change ((csmtiToStableHRSCore I).agentPref.getD (stAgentBase I k + r) []).idxOf h.val <
      ((csmtiToStableHRSCore I).agentPref.getD (stAgentBase I k + r) []).idxOf h1.val at hlt
    omega
  cases hmp : I.manPref.getD k default with
  | tied wa wb =>
    have hba : manBlockSize 12 4 I k = 12 := manBlockSize_of_tied 12 4 I hmp
    have hbh : manBlockSize 8 3 I k = 8 := manBlockSize_of_tied 8 3 I hmp
    have hwa_lt : wa < I.womanPref.length := by
      have hm := (hI.manPref_valid k (by omega)).2.1
      rw [hmp] at hm; rw [hwlen]; exact hm wa (by simp [ManPref.women_tied])
    have hwb_lt : wb < I.womanPref.length := by
      have hm := (hI.manPref_valid k (by omega)).2.1
      rw [hmp] at hm; rw [hwlen]; exact hm wb (by simp [ManPref.women_tied])
    have hsz_r : ∀ (r' : ℕ) (hr' : r' < 12), G.agentSize (stFinA I hk (r := r') (by omega)) =
        (if r' = 4 ∨ r' = 5 ∨ r' = 8 ∨ r' = 11 then 3 else 1) := by
      intro r' hr'
      rw [RawHRS.agentSize_toHRSInstance, show (stFinA I hk (by omega)).val =
        stAgentBase I k + r' from rfl, st_agentSize_getD I hk (by omega),
        stManAgentSizes_of_tied I hmp]
      interval_cases r' <;> decide
    have hq_r : ∀ (r₂ : ℕ) (hr₂ : r₂ < 8), G.hospCap (stFinH I hk (r := r₂) (by omega)) =
        (if r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 4 ∨ r₂ = 7 then 3 else 1) := by
      intro r₂ hr₂
      rw [RawHRS.hospCap_toHRSInstance, show (stFinH I hk (by omega)).val =
        stHospBase I k + r₂ from rfl, st_hospCap_getD_man I hk (by omega),
        stManHospCaps_of_tied I hmp]
      interval_cases r₂ <;> decide
    -- Common proxy check for r ∈ {6..11} (independent of T_j^a vs T_j^b!)
    have hproxy_tied : ∀ (hN6 : N.hospital (stFinA I hk (r := 6) (by omega)) =
          some (stFinH I hk (r := 2) (by omega)))
        (hN7 : N.hospital (stFinA I hk (r := 7) (by omega)) =
          some (stFinH I hk (r := 3) (by omega)))
        (hN8 : N.hospital (stFinA I hk (r := 8) (by omega)) =
          some (stFinH I hk (r := 4) (by omega)))
        (hN9 : N.hospital (stFinA I hk (r := 9) (by omega)) =
          some (stFinH I hk (r := 5) (by omega)))
        (hN10 : N.hospital (stFinA I hk (r := 10) (by omega)) =
          some (stFinH I hk (r := 6) (by omega)))
        (hN11 : N.hospital (stFinA I hk (r := 11) (by omega)) =
          some (stFinH I hk (r := 7) (by omega))),
        6 ≤ r → False := by
      intro hN6 hN7 hN8 hN9 hN10 hN11 hr6
      have hr12 : r < 12 := by omega
      interval_cases r
      · exact hfirst_no_block hN6
          (by rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp]; simp)
      · have h0 := hsecond_only_first hN7 (by
          rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp]
          simp only [stFinH_val, List.getD_cons_zero, List.getD_cons_succ]
          rw [List.idxOf_cons_ne _ (by omega)]; simp)
        rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp] at h0
        rw [stManAgentPrefs_of_tied I hmp] at hmem_h
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
          or_false] at hmem_h
        have hh_eq : h = stFinH I hk (r := 4) (by omega) := by
          rcases hmem_h with hv | hv
          · exact Fin.ext hv
          · rw [hv] at h0; simp only [List.getD_cons_zero, List.getD_cons_succ] at h0
            rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self] at h0; omega
        rw [hh_eq] at hbp
        refine hno_block_full_better hN8
          (by rw [hsz_r 8 (by decide), hq_r 4 (by decide)]; decide) ?_ hbp
        have hph : (csmtiToStableHRSCore I).hospPref.getD (stFinH I hk (r := 4) (by omega)).val [] =
            [stAgentBase I k + 6, stAgentBase I k + 8, stAgentBase I k + 7] := by
          rw [stFinH_val, st_hospPref_getD_man I hk (by omega), stManHospPrefs_of_tied I hmp]; rfl
        refine ⟨(RawHRS.mem_toHRSInstance_hospPref _ _ _ _).2 (by rw [hph]; simp),
          (RawHRS.mem_toHRSInstance_hospPref _ _ _ _).2 (by rw [hph]; simp), ?_⟩
        change (G.hospPref _).idxOf _ < (G.hospPref _).idxOf _
        rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref, hph]
        simp only [stFinA_val]
        rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self,
          List.idxOf_cons_ne _ (by omega), List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self]
        omega
      · exact hfirst_no_block hN8
          (by rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp]; simp)
      · exact hfirst_no_block hN9
          (by rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp]; simp)
      · have h0 := hsecond_only_first hN10 (by
          rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp]
          simp only [stFinH_val, List.getD_cons_zero, List.getD_cons_succ]
          rw [List.idxOf_cons_ne _ (by omega)]; simp)
        rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp] at h0
        rw [stManAgentPrefs_of_tied I hmp] at hmem_h
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
          or_false] at hmem_h
        have hh_eq : h = stFinH I hk (r := 7) (by omega) := by
          rcases hmem_h with hv | hv
          · exact Fin.ext hv
          · rw [hv] at h0; simp only [List.getD_cons_zero, List.getD_cons_succ] at h0
            rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self] at h0; omega
        rw [hh_eq] at hbp
        refine hno_block_full_better hN11
          (by rw [hsz_r 11 (by decide), hq_r 7 (by decide)]; decide) ?_ hbp
        have hph : (csmtiToStableHRSCore I).hospPref.getD (stFinH I hk (r := 7) (by omega)).val [] =
            [stAgentBase I k + 9, stAgentBase I k + 11, stAgentBase I k + 10] := by
          rw [stFinH_val, st_hospPref_getD_man I hk (by omega), stManHospPrefs_of_tied I hmp]; rfl
        refine ⟨(RawHRS.mem_toHRSInstance_hospPref _ _ _ _).2 (by rw [hph]; simp),
          (RawHRS.mem_toHRSInstance_hospPref _ _ _ _).2 (by rw [hph]; simp), ?_⟩
        change (G.hospPref _).idxOf _ < (G.hospPref _).idxOf _
        rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref, hph]
        simp only [stFinA_val]
        rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self,
          List.idxOf_cons_ne _ (by omega), List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self]
        omega
      · exact hfirst_no_block hN11
          (by rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp]; simp)
    by_cases hMa : (M ⟨k, by omega⟩).val = wa
    · by_cases hr6 : 6 ≤ r
      · exact hproxy_tied
          (by simpa using hN_tied_a hk (r := 6) (by omega) hmp hMa)
          (by simpa using hN_tied_a hk (r := 7) (by omega) hmp hMa)
          (by simpa using hN_tied_a hk (r := 8) (by omega) hmp hMa)
          (by simpa using hN_tied_a hk (r := 9) (by omega) hmp hMa)
          (by simpa using hN_tied_a hk (r := 10) (by omega) hmp hMa)
          (by simpa using hN_tied_a hk (r := 11) (by omega) hmp hMa) hr6
      · have hr6' : r < 6 := by omega
        have hph1 :
            (csmtiToStableHRSCore I).hospPref.getD (stFinH I hk (r := 0) (by omega)).val [] =
            [stAgentBase I k + 2, stAgentBase I k + 4, stAgentBase I k, stAgentBase I k + 3] := by
          rw [show (stFinH I hk (r := 0) (by omega)).val = stHospBase I k + 0 from rfl,
            st_hospPref_getD_man I hk (by omega), stManHospPrefs_of_tied I hmp]; rfl
        have hph2 :
            (csmtiToStableHRSCore I).hospPref.getD (stFinH I hk (r := 1) (by omega)).val [] =
              [stAgentBase I k + 3, stAgentBase I k + 5, stAgentBase I k + 1,
                stAgentBase I k + 2] := by
          rw [stFinH_val, st_hospPref_getD_man I hk (by omega), stManHospPrefs_of_tied I hmp]; rfl
        have hN4 : N.hospital (stFinA I hk (r := 4) (by omega)) =
            some (stFinH I hk (r := 0) (by omega)) := by
          simpa using hN_tied_a hk (r := 4) (by omega) hmp hMa
        interval_cases r
        · -- r = 0 (a_j^1): matched to wa (idx 1), only prefers h_j^1 (idx 0), blocked by a_j^5
          have hN0 : N.hospital (stFinA I hk hr) =
              some (stFinW I (by rw [hwlen]; exact (M ⟨k, by omega⟩).isLt)) := by
            simpa using hN_tied_a hk hr hmp hMa
          have h0 := hsecond_only_first hN0 (by
            rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp]
            simp only [stFinW_val]
            rw [hMa, List.getD_cons_zero, List.idxOf_cons_ne _ (by omega)]; simp)
          rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp] at h0
          rw [stManAgentPrefs_of_tied I hmp] at hmem_h
          simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hmem_h
          have hh_eq : h = stFinH I hk (r := 0) (by omega) := by
            rcases hmem_h with hv | hv | hv
            · exact Fin.ext hv
            · rw [hv] at h0; simp only [List.getD_cons_zero] at h0
              rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self] at h0; omega
            · rw [hv] at h0; simp only [List.getD_cons_zero] at h0
              rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_ne _ (by omega),
                List.idxOf_cons_self] at h0; omega
          rw [hh_eq] at hbp
          refine hno_block_full_better hN4 (by rw [hsz_r 4 (by decide), hq_r 0 (by decide)]; decide)
            ?_ hbp
          refine ⟨(RawHRS.mem_toHRSInstance_hospPref _ _ _ _).2 (by rw [hph1]; simp),
            (RawHRS.mem_toHRSInstance_hospPref _ _ _ _).2 (by rw [hph1]; simp), ?_⟩
          change (G.hospPref _).idxOf _ < (G.hospPref _).idxOf _
          rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref, hph1]
          simp only [stFinA_val, Nat.add_zero]
          rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self,
            List.idxOf_cons_ne _ (by omega), List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self]
          omega
        · exact hfirst_no_block (by simpa using hN_tied_a hk hr hmp hMa)
            (by rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp]; simp)
        · exact hfirst_no_block (by simpa using hN_tied_a hk hr hmp hMa)
            (by rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp]; simp)
        · -- r = 3 (a_j^4): matched to h_j^2 (idx 1), only prefers h_j^1 (idx 0), blocked by a_j^5
          have hN3 : N.hospital (stFinA I hk hr) = some (stFinH I hk (r := 1) (by omega)) := by
            simpa using hN_tied_a hk hr hmp hMa
          have h0 := hsecond_only_first hN3 (by
            rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp]
            simp only [stFinH_val, List.getD_cons_zero, List.getD_cons_succ]
            rw [List.idxOf_cons_ne _ (by omega)]; simp)
          rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp] at h0
          rw [stManAgentPrefs_of_tied I hmp] at hmem_h
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
            or_false] at hmem_h
          have hh_eq : h = stFinH I hk (r := 0) (by omega) := by
            rcases hmem_h with hv | hv
            · exact Fin.ext hv
            · rw [hv] at h0; simp only [List.getD_cons_zero, List.getD_cons_succ] at h0
              rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self] at h0; omega
          rw [hh_eq] at hbp
          refine hno_block_full_better hN4 (by rw [hsz_r 4 (by decide), hq_r 0 (by decide)]; decide)
            ?_ hbp
          refine ⟨(RawHRS.mem_toHRSInstance_hospPref _ _ _ _).2 (by rw [hph1]; simp),
            (RawHRS.mem_toHRSInstance_hospPref _ _ _ _).2 (by rw [hph1]; simp), ?_⟩
          change (G.hospPref _).idxOf _ < (G.hospPref _).idxOf _
          rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref, hph1]
          simp only [stFinA_val]
          rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self,
            List.idxOf_cons_ne _ (by omega), List.idxOf_cons_ne _ (by omega),
            List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self]
          omega
        · exact hfirst_no_block hN4
            (by rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp]; simp)
        · -- r = 5 (a_j^6): unmatched, only choice h_j^2, blocked by {a_j^4, a_j^2, a_j^3}
          rw [stManAgentPrefs_of_tied I hmp] at hmem_h
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
            or_false] at hmem_h
          have hh_eq : h = stFinH I hk (r := 1) (by omega) := Fin.ext hmem_h
          rw [hh_eq] at hbp
          refine hno_block_3_better
            (b₁ := stFinA I hk (r := 3) (by omega))
            (b₂ := stFinA I hk (r := 1) (by omega))
            (b₃ := stFinA I hk (r := 2) (by omega))
            (fin_val_ne (by simp only [stFinA_val]; omega))
            (fin_val_ne (by simp only [stFinA_val]; omega))
            (fin_val_ne (by simp only [stFinA_val]; omega))
            (by simpa using hN_tied_a hk (r := 3) (by omega) hmp hMa)
            (by simpa using hN_tied_a hk (r := 1) (by omega) hmp hMa)
            (by simpa using hN_tied_a hk (r := 2) (by omega) hmp hMa)
            (by rw [hsz_r 3 (by decide)]; decide)
            (by rw [hsz_r 1 (by decide)]; decide)
            (by rw [hsz_r 2 (by decide)]; decide)
            (by rw [hsz_r 5 (by decide)]; decide)
            (by rw [hq_r 1 (by decide)]; decide) ?_ hbp
          refine ⟨(RawHRS.mem_toHRSInstance_hospPref _ _ _ _).2 (by rw [hph2]; simp),
            (RawHRS.mem_toHRSInstance_hospPref _ _ _ _).2 (by rw [hph2]; simp), ?_⟩
          change (G.hospPref _).idxOf _ < (G.hospPref _).idxOf _
          rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref, hph2]
          simp only [stFinA_val]
          rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self]
          omega
    · -- T_j^b branch
      have hMb : (M ⟨k, by omega⟩).val = wb := by
        have hm_acc := hacc ⟨k, by omega⟩
        rw [hmp] at hm_acc
        simp only [ManPref.women_tied, List.mem_cons, List.not_mem_nil, or_false] at hm_acc
        exact hm_acc.resolve_left hMa
      by_cases hr6 : 6 ≤ r
      · exact hproxy_tied
          (by simpa using hN_tied_b hk (r := 6) (by omega) hmp hMa)
          (by simpa using hN_tied_b hk (r := 7) (by omega) hmp hMa)
          (by simpa using hN_tied_b hk (r := 8) (by omega) hmp hMa)
          (by simpa using hN_tied_b hk (r := 9) (by omega) hmp hMa)
          (by simpa using hN_tied_b hk (r := 10) (by omega) hmp hMa)
          (by simpa using hN_tied_b hk (r := 11) (by omega) hmp hMa) hr6
      · have hr6' : r < 6 := by omega
        have hph1 :
            (csmtiToStableHRSCore I).hospPref.getD (stFinH I hk (r := 0) (by omega)).val [] =
            [stAgentBase I k + 2, stAgentBase I k + 4, stAgentBase I k, stAgentBase I k + 3] := by
          rw [show (stFinH I hk (r := 0) (by omega)).val = stHospBase I k + 0 from rfl,
            st_hospPref_getD_man I hk (by omega), stManHospPrefs_of_tied I hmp]; rfl
        have hph2 :
            (csmtiToStableHRSCore I).hospPref.getD (stFinH I hk (r := 1) (by omega)).val [] =
              [stAgentBase I k + 3, stAgentBase I k + 5, stAgentBase I k + 1,
                stAgentBase I k + 2] := by
          rw [stFinH_val, st_hospPref_getD_man I hk (by omega), stManHospPrefs_of_tied I hmp]; rfl
        have hN5 : N.hospital (stFinA I hk (r := 5) (by omega)) =
            some (stFinH I hk (r := 1) (by omega)) := by
          simpa using hN_tied_b hk (r := 5) (by omega) hmp hMa
        interval_cases r
        · exact hfirst_no_block (by simpa using hN_tied_b hk hr hmp hMa)
            (by rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp]; simp)
        · -- r = 1 (a_j^2): matched to wb (idx 1), only prefers h_j^2 (idx 0), blocked by a_j^6
          have hN1 : N.hospital (stFinA I hk hr) =
              some (stFinW I (by rw [hwlen]; exact (M ⟨k, by omega⟩).isLt)) := by
            simpa using hN_tied_b hk hr hmp hMa
          have h0 := hsecond_only_first hN1 (by
            rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp]
            simp only [stFinW_val]
            rw [hMb, List.getD_cons_succ, List.getD_cons_zero,
              List.idxOf_cons_ne _ (by omega)]; simp)
          rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp] at h0
          rw [stManAgentPrefs_of_tied I hmp] at hmem_h
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
            or_false] at hmem_h
          have hh_eq : h = stFinH I hk (r := 1) (by omega) := by
            rcases hmem_h with hv | hv | hv
            · exact Fin.ext hv
            · rw [hv] at h0; simp only [List.getD_cons_zero, List.getD_cons_succ] at h0
              rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self] at h0; omega
            · rw [hv] at h0; simp only [List.getD_cons_zero, List.getD_cons_succ] at h0
              rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_ne _ (by omega),
                List.idxOf_cons_self] at h0; omega
          rw [hh_eq] at hbp
          refine hno_block_full_better hN5 (by rw [hsz_r 5 (by decide), hq_r 1 (by decide)]; decide)
            ?_ hbp
          refine ⟨(RawHRS.mem_toHRSInstance_hospPref _ _ _ _).2 (by rw [hph2]; simp),
            (RawHRS.mem_toHRSInstance_hospPref _ _ _ _).2 (by rw [hph2]; simp), ?_⟩
          change (G.hospPref _).idxOf _ < (G.hospPref _).idxOf _
          rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref, hph2]
          simp only [stFinA_val]
          rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self,
            List.idxOf_cons_ne _ (by omega), List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self]
          omega
        · -- r = 2 (a_j^3): matched to h_j^1 (idx 1), only prefers h_j^2 (idx 0), blocked by a_j^6
          have hN2 : N.hospital (stFinA I hk hr) = some (stFinH I hk (r := 0) (by omega)) := by
            simpa using hN_tied_b hk hr hmp hMa
          have h0 := hsecond_only_first hN2 (by
            rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp]
            simp only [stFinH_val, List.getD_cons_zero, List.getD_cons_succ]
            rw [List.idxOf_cons_ne _ (by omega)]; simp)
          rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp] at h0
          rw [stManAgentPrefs_of_tied I hmp] at hmem_h
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
            or_false] at hmem_h
          have hh_eq : h = stFinH I hk (r := 1) (by omega) := by
            rcases hmem_h with hv | hv
            · exact Fin.ext hv
            · rw [hv] at h0; simp only [List.getD_cons_zero, List.getD_cons_succ] at h0
              rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self] at h0; omega
          rw [hh_eq] at hbp
          refine hno_block_full_better hN5 (by rw [hsz_r 5 (by decide), hq_r 1 (by decide)]; decide)
            ?_ hbp
          refine ⟨(RawHRS.mem_toHRSInstance_hospPref _ _ _ _).2 (by rw [hph2]; simp),
            (RawHRS.mem_toHRSInstance_hospPref _ _ _ _).2 (by rw [hph2]; simp), ?_⟩
          change (G.hospPref _).idxOf _ < (G.hospPref _).idxOf _
          rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref, hph2]
          simp only [stFinA_val]
          rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self,
            List.idxOf_cons_ne _ (by omega), List.idxOf_cons_ne _ (by omega),
            List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self]
          omega
        · exact hfirst_no_block (by simpa using hN_tied_b hk hr hmp hMa)
            (by rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp]; simp)
        · -- r = 4 (a_j^5): unmatched, only choice h_j^1, blocked by {a_j^3, a_j^1, a_j^4}
          rw [stManAgentPrefs_of_tied I hmp] at hmem_h
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
            or_false] at hmem_h
          have hh_eq : h = stFinH I hk (r := 0) (by omega) := Fin.ext hmem_h
          rw [hh_eq] at hbp
          refine hno_block_3_better
            (b₁ := stFinA I hk (r := 2) (by omega))
            (b₂ := stFinA I hk (r := 0) (by omega))
            (b₃ := stFinA I hk (r := 3) (by omega))
            (fin_val_ne (by simp only [stFinA_val]; omega))
            (fin_val_ne (by simp only [stFinA_val]; omega))
            (fin_val_ne (by simp only [stFinA_val]; omega))
            (by simpa using hN_tied_b hk (r := 2) (by omega) hmp hMa)
            (by simpa using hN_tied_b hk (r := 0) (by omega) hmp hMa)
            (by simpa using hN_tied_b hk (r := 3) (by omega) hmp hMa)
            (by rw [hsz_r 2 (by decide)]; decide)
            (by rw [hsz_r 0 (by decide)]; decide)
            (by rw [hsz_r 3 (by decide)]; decide)
            (by rw [hsz_r 4 (by decide)]; decide)
            (by rw [hq_r 0 (by decide)]; decide) ?_ hbp
          refine ⟨(RawHRS.mem_toHRSInstance_hospPref _ _ _ _).2 (by rw [hph1]; simp),
            (RawHRS.mem_toHRSInstance_hospPref _ _ _ _).2 (by rw [hph1]; simp), ?_⟩
          change (G.hospPref _).idxOf _ < (G.hospPref _).idxOf _
          rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref, hph1]
          simp only [stFinA_val]
          rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self]
          omega
        · exact hfirst_no_block hN5
            (by rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_tied I hmp]; simp)
  | strict we wf wg =>
    have hba : manBlockSize 12 4 I k = 4 := manBlockSize_of_strict 12 4 I hmp
    have hbh : manBlockSize 8 3 I k = 3 := manBlockSize_of_strict 8 3 I hmp
    have hr4 : r < 4 := by omega
    interval_cases r
    · -- r = 0 (a_s): matched to M k; any strictly preferred h is a woman blocking M!
      have hN0 : N.hospital (stFinA I hk hr) =
          some (stFinW I (by rw [hwlen]; exact (M ⟨k, by omega⟩).isLt)) := by
        simpa using hN_strict hk hr hmp
      rw [hN0, G.agentPrefers_iff] at hpref_a
      have hlt_a := hpref_a.2
      change (G.agentPref (stFinA I hk hr)).idxOf h <
        (G.agentPref (stFinA I hk hr)).idxOf (stFinW I _) at hlt_a
      rw [RawHRS.idxOf_toHRSInstance_agentPref, RawHRS.idxOf_toHRSInstance_agentPref,
        show (stFinA I hk hr).val = stAgentBase I k + 0 from rfl,
        st_agentPref_getD I hk hr] at hlt_a
      rw [stManAgentPrefs_of_strict I hmp] at hlt_a hmem_h
      simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hmem_h
      have hnd := (hI.manPref_valid k (by omega)).1
      rw [hmp] at hnd
      simp only [ManPref.women_strict, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, not_false_eq_true, List.nodup_nil, and_true] at hnd
      have hmv := (hI.manPref_valid k (by omega)).2.1
      rw [hmp] at hmv
      simp only [ManPref.women_strict, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hmv
      rcases hmv with ⟨hwe, hwf, hwg⟩
      have hMk_acc := hacc ⟨k, by omega⟩
      rw [hmp] at hMk_acc
      simp only [ManPref.women_strict, List.mem_cons, List.not_mem_nil, or_false] at hMk_acc
      have hidx_eq : ∀ u ∈ [we, wf, wg],
          [we, wf, wg, stHospBase I k].idxOf u = [we, wf, wg].idxOf u := by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · simp [List.idxOf_cons_self]
        · simp [List.idxOf_cons_ne _ hnd.1.1, List.idxOf_cons_self]
        · simp [List.idxOf_cons_ne _ hnd.1.2, List.idxOf_cons_ne _ hnd.2]
      have hidx_H : [we, wf, wg, stHospBase I k].idxOf (stHospBase I k) = 3 := by
        rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_ne _ (by omega),
          List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self]
      have hidx_Mk_lt : [we, wf, wg, stHospBase I k].idxOf (M ⟨k, by omega⟩).val < 3 := by
        rw [hidx_eq _ (by simpa using hMk_acc)]
        exact List.idxOf_lt_length_of_mem (by simpa using hMk_acc)
      have hh_w3 : h.val ∈ [we, wf, wg] := by
        rcases hmem_h with hv | hv | hv | hv
        · simp [hv]
        · simp [hv]
        · simp [hv]
        · rw [hv] at hlt_a
          change [we, wf, wg, stHospBase I k].idxOf (stHospBase I k) <
            [we, wf, wg, stHospBase I k].idxOf (M ⟨k, by omega⟩).val at hlt_a
          omega
      have hw_lt_N : h.val < I.num := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh_w3; omega
      have hw_lt : h.val < I.womanPref.length := by omega
      obtain ⟨m', hm'⟩ := hbij.2 ⟨h.val, hw_lt_N⟩
      obtain ⟨hlt_am', hres_w⟩ := hres_woman hw_lt hm'
      have hh_fin : h = stFinW I hw_lt := Fin.ext rfl
      let am' : Fin (csmtiToStableHRSCore I).numAgents :=
        ⟨manAgentForWoman 12 4 I h.val m'.val, hlt_am'⟩
      obtain ⟨_, _, _, X, hXsub, hXpref, hcap⟩ := hbp
      have hsz_as : G.agentSize (stFinA I hk hr) = 1 := by
        rw [RawHRS.agentSize_toHRSInstance,
          show (stFinA I hk hr).val = stAgentBase I k + 0 from rfl,
          st_agentSize_getD I hk hr, stManAgentSizes_of_strict I hmp]; rfl
      have hsz_am' : G.agentSize am' = 1 := hsz_manAgent ⟨h.val, hw_lt_N⟩ m' hlt_am'
      have hq_w : G.hospCap h = 1 := by
        rw [RawHRS.hospCap_toHRSInstance, st_hospCap_getD_woman I hw_lt]
      have hocc_w : G.occupancy N h = 1 := by
        rw [hh_fin, G.occupancy_of_residents_singleton hres_w]; exact hsz_am'
      have ham'_in_X : am' ∈ X := by
        by_contra hnot
        have hXe : X = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx; have hx' := hXsub hx; rw [hh_fin, hres_w, Finset.mem_singleton] at hx'
          have hx'' : x = am' := hx'; exact hnot (hx'' ▸ hx)
        rw [hXe, Finset.sum_empty, hocc_w, hsz_as, hq_w] at hcap; omega
      have hh_pref := hXpref am' ham'_in_X
      have hm'_acc : h.val ∈ (I.manPref.getD m'.val default).women := by
        have := hacc m'; rwa [hm'] at this
      have hm'_in_w : m'.val ∈ I.womanPref.getD h.val [] :=
        (hI.mutual_accept m'.val m'.isLt h.val hw_lt_N).1 hm'_acc
      have hk_in_w : k ∈ I.womanPref.getD h.val [] :=
        (hI.mutual_accept k (by omega) h.val hw_lt_N).1 (by rw [hmp]; exact hh_w3)
      have hinj_w : ∀ x ∈ I.womanPref.getD h.val [], ∀ y ∈ I.womanPref.getD h.val [],
          manAgentForWoman 12 4 I h.val x = manAgentForWoman 12 4 I h.val y → x = y := by
        intro x hx y hy heq
        exact manAgentForWoman_inj 12 4 (by decide) (by decide) I h.val
          (by rw [hmlen]; exact (hI.womanPref_valid h.val hw_lt_N).2.2 x hx)
          (by rw [hmlen]; exact (hI.womanPref_valid h.val hw_lt_N).2.2 y hy) heq
      have hidxw :
          (I.womanPref.getD h.val []).idxOf k < (I.womanPref.getD h.val []).idxOf m'.val := by
        have hlt_h := hh_pref.2.2
        change (G.hospPref h).idxOf _ < (G.hospPref h).idxOf _ at hlt_h
        rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref,
          st_hospPref_getD_woman I hw_lt, womanHospPref_eq_map] at hlt_h
        have has_eq : (stFinA I hk hr).val = manAgentForWoman 12 4 I h.val k := by
          rw [manAgentForWoman_of_strict 12 4 I hmp, stFinA_val, stAgentBase_eq_offset]; simp
        rw [has_eq, show am'.val = manAgentForWoman 12 4 I h.val m'.val from rfl,
          idxOf_map_inj hinj_w hk_in_w, idxOf_map_inj hinj_w hm'_in_w] at hlt_h
        exact hlt_h
      have hmp_lt : [we, wf, wg].idxOf h.val < [we, wf, wg].idxOf (M ⟨k, by omega⟩).val := by
        change [we, wf, wg, stHospBase I k].idxOf h.val <
          [we, wf, wg, stHospBase I k].idxOf (M ⟨k, by omega⟩).val at hlt_a
        rwa [hidx_eq _ hh_w3, hidx_eq _ (by simpa using hMk_acc)] at hlt_a
      exact hstab ⟨k, by omega⟩ ⟨h.val, hw_lt_N⟩ (by rw [hmp]; exact hh_w3)
        (by rw [hmp]; exact ⟨hh_w3, by simpa using hMk_acc, hmp_lt⟩) m' hm'
        ⟨hk_in_w, hm'_in_w, hidxw⟩
    · exact hfirst_no_block (by simpa using hN_strict hk hr hmp)
        (by rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_strict I hmp]; simp)
    · -- r = 2 (q_{s,2}): matched to p_{s,2} (idx 1), only prefers p_{s,3}, blocked by q_{s,3}
      have hN2 : N.hospital (stFinA I hk hr) = some (stFinH I hk (r := 1) (by omega)) := by
        simpa using hN_strict hk hr hmp
      have hN3 : N.hospital (stFinA I hk (r := 3) (by omega)) =
          some (stFinH I hk (r := 2) (by omega)) := by
        simpa using hN_strict hk (r := 3) (by omega) hmp
      have h0 := hsecond_only_first hN2 (by
        rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_strict I hmp]
        simp only [stFinH_val, List.getD_cons_zero, List.getD_cons_succ]
        rw [List.idxOf_cons_ne _ (by omega)]; simp)
      rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_strict I hmp] at h0
      rw [stManAgentPrefs_of_strict I hmp] at hmem_h
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
        or_false] at hmem_h
      have hh_eq : h = stFinH I hk (r := 2) (by omega) := by
        rcases hmem_h with hv | hv
        · exact Fin.ext hv
        · rw [hv] at h0; simp only [List.getD_cons_zero, List.getD_cons_succ] at h0
          rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self] at h0; omega
      rw [hh_eq] at hbp
      refine hno_block_full_better hN3 (by
        rw [RawHRS.agentSize_toHRSInstance, RawHRS.hospCap_toHRSInstance]
        simp only [stFinA_val, stFinH_val]
        rw [st_agentSize_getD I hk (by omega), st_hospCap_getD_man I hk (by omega),
          stManAgentSizes_of_strict I hmp, stManHospCaps_of_strict I hmp]; rfl) ?_ hbp
      have hph : (csmtiToStableHRSCore I).hospPref.getD (stFinH I hk (r := 2) (by omega)).val [] =
          [stAgentBase I k + 1, stAgentBase I k + 3, stAgentBase I k + 2] := by
        rw [stFinH_val, st_hospPref_getD_man I hk (by omega), stManHospPrefs_of_strict I hmp]; rfl
      refine ⟨(RawHRS.mem_toHRSInstance_hospPref _ _ _ _).2 (by rw [hph]; simp),
        (RawHRS.mem_toHRSInstance_hospPref _ _ _ _).2 (by rw [hph]; simp), ?_⟩
      change (G.hospPref _).idxOf _ < (G.hospPref _).idxOf _
      rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref, hph]
      simp only [stFinA_val]
      rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self,
        List.idxOf_cons_ne _ (by omega), List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self]
      omega
    · exact hfirst_no_block (by simpa using hN_strict hk hr hmp)
        (by rw [st_agentPref_getD I hk hr, stManAgentPrefs_of_strict I hmp]; simp)

/-! ### Soundness (`lem:reducXtoI`) and Theorem 2 (`thm:nonunit_Reduction`) -/

/-- **Lemma (`lem:reducXtoI`, `main.tex:687`)**: If the Section 4 reduced HRS instance `G` admits
a stable matching `N`, then `I` admits a complete stable matching `M`. -/
theorem lem_reducXtoI (I : RawCSMTI) (hI : I.IsValid)
    (hN_ex : ∃ N : HRSMatching (csmtiToStableHRSCore I).numAgents
        (csmtiToStableHRSCore I).numHospitals,
      ((csmtiToStableHRSCore I).toHRSInstance (csmtiToStableHRSCore_isValid I hI)).IsStable N) :
    I.HasCompleteStableMatching := by
  classical
  set G := (csmtiToStableHRSCore I).toHRSInstance (csmtiToStableHRSCore_isValid I hI)
  obtain ⟨N, hN⟩ := hN_ex
  have hmlen : I.manPref.length = I.num := hI.manPref_length
  have hwlen : I.womanPref.length = I.num := hI.womanPref_length
  -- Extract each man's matched woman in I via lem_reducXTj and lem_j_to_s
  have hman_w : ∀ m : Fin I.num, ∃ w : Fin I.num,
      w.val ∈ (I.manPref.getD m.val default).women ∧
      ∃ hlt : manAgentForWoman 12 4 I w.val m.val < (csmtiToStableHRSCore I).numAgents,
        N.hospital ⟨manAgentForWoman 12 4 I w.val m.val, hlt⟩ =
          some (stFinW I (by rw [hwlen]; exact w.isLt)) := by
    intro m
    have hm' : m.val < I.manPref.length := by omega
    cases hmp : I.manPref.getD m.val default with
    | tied wa wb =>
      have hba : manBlockSize 12 4 I m.val = 12 := manBlockSize_of_tied 12 4 I hmp
      have hwa_lt : wa < I.num := (hI.manPref_valid m.val m.isLt).2.1 wa
        (by rw [hmp]; simp [ManPref.women_tied])
      have hwb_lt : wb < I.num := (hI.manPref_valid m.val m.isLt).2.1 wb
        (by rw [hmp]; simp [ManPref.women_tied])
      have hne_ab : wb ≠ wa := by
        have hlt := (hI.manPref_valid m.val m.isLt).2.2; rw [hmp] at hlt; omega
      rcases lem_reducXTj I hI m.isLt hmp hN with ⟨h1, _, _, _, _⟩ | ⟨_, h2, _, _, _⟩
      · refine ⟨⟨wa, hwa_lt⟩, by simp [ManPref.women_tied], ?_⟩
        have heq : manAgentForWoman 12 4 I wa m.val = stAgentBase I m.val + 0 := by
          rw [manAgentForWoman_of_tied_left 12 4 I hmp rfl, stAgentBase_eq_offset]; simp
        have hlt_a : manAgentForWoman 12 4 I wa m.val < (csmtiToStableHRSCore I).numAgents := by
          rw [heq]; exact stAgentBase_add_lt I hm' (by omega)
        refine ⟨hlt_a, ?_⟩
        have hfin : (⟨manAgentForWoman 12 4 I wa m.val, hlt_a⟩ :
            Fin (csmtiToStableHRSCore I).numAgents) = stFinA I hm' (r := 0) (by omega) :=
          Fin.ext heq
        rw [hfin, h1]
      · refine ⟨⟨wb, hwb_lt⟩, by simp [ManPref.women_tied], ?_⟩
        have heq : manAgentForWoman 12 4 I wb m.val = stAgentBase I m.val + 1 := by
          rw [manAgentForWoman_of_tied_right 12 4 I hmp hne_ab, stAgentBase_eq_offset]
        have hlt_a : manAgentForWoman 12 4 I wb m.val < (csmtiToStableHRSCore I).numAgents := by
          rw [heq]; exact stAgentBase_add_lt I hm' (by omega)
        refine ⟨hlt_a, ?_⟩
        have hfin : (⟨manAgentForWoman 12 4 I wb m.val, hlt_a⟩ :
            Fin (csmtiToStableHRSCore I).numAgents) = stFinA I hm' (r := 1) (by omega) :=
          Fin.ext heq
        rw [hfin, h2]
    | strict we wf wg =>
      have hba : manBlockSize 12 4 I m.val = 4 := manBlockSize_of_strict 12 4 I hmp
      have hbh : manBlockSize 8 3 I m.val = 3 := manBlockSize_of_strict 8 3 I hmp
      obtain ⟨hne_p, hsome⟩ := lem_j_to_s I hI m.isLt hmp hN
      let as0 := stFinA I hm' (r := 0) (by omega)
      obtain ⟨h, hh⟩ := Option.isSome_iff_exists.1 hsome
      have hmem := (RawHRS.mem_toHRSInstance_agentPref _ _ as0 h).1 (hN.1.1 as0 h hh)
      rw [show as0.val = stAgentBase I m.val + 0 from rfl, st_agentPref_getD I hm' (by omega),
        stManAgentPrefs_of_strict I hmp] at hmem
      simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hh_w3 : h.val ∈ [we, wf, wg] := by
        rcases hmem with hv | hv | hv | hv
        · simp [hv]
        · simp [hv]
        · simp [hv]
        · exact absurd (by rw [hh]; exact congrArg some (Fin.ext hv)) hne_p
      have hw_lt : h.val < I.num :=
        (hI.manPref_valid m.val m.isLt).2.1 h.val (by rw [hmp]; exact hh_w3)
      refine ⟨⟨h.val, hw_lt⟩, hh_w3, ?_⟩
      have heq : manAgentForWoman 12 4 I h.val m.val = as0.val := by
        rw [manAgentForWoman_of_strict 12 4 I hmp]; simp [as0, stAgentBase_eq_offset]
      have hlt_a : manAgentForWoman 12 4 I h.val m.val < (csmtiToStableHRSCore I).numAgents := by
        rw [heq]; exact as0.isLt
      refine ⟨hlt_a, ?_⟩
      have hfin : (⟨manAgentForWoman 12 4 I h.val m.val, hlt_a⟩ :
          Fin (csmtiToStableHRSCore I).numAgents) = as0 := Fin.ext heq
      rw [hfin, hh]; congr 1
  let M : Fin I.num → Fin I.num := fun m => Classical.choose (hman_w m)
  have hM_spec : ∀ m, (M m).val ∈ (I.manPref.getD m.val default).women ∧
      ∃ hlt : manAgentForWoman 12 4 I (M m).val m.val < (csmtiToStableHRSCore I).numAgents,
        N.hospital ⟨manAgentForWoman 12 4 I (M m).val m.val, hlt⟩ =
          some (stFinW I (by rw [hwlen]; exact (M m).isLt)) :=
    fun m => Classical.choose_spec (hman_w m)
  have hsz_manAgent : ∀ (w m : Fin I.num)
      (hlt : manAgentForWoman 12 4 I w.val m.val < (csmtiToStableHRSCore I).numAgents),
      G.agentSize ⟨manAgentForWoman 12 4 I w.val m.val, hlt⟩ = 1 :=
    fun w m hlt => st_sz_manAgent I hI w m hlt
  -- Injectivity (hence bijectivity) of M: q(w) = 1 and each resident has size 1!
  have hinj : Function.Injective M := by
    intro m₁ m₂ heq
    by_contra hne
    obtain ⟨_, ha₁, hN₁⟩ := hM_spec m₁
    obtain ⟨_, ha₂, hN₂⟩ := hM_spec m₂
    generalize hw_eq : M m₁ = w₁ at ha₁ hN₁ heq
    subst heq
    have hneA : (⟨manAgentForWoman 12 4 I (M m₂).val m₁.val, ha₁⟩ :
        Fin (csmtiToStableHRSCore I).numAgents) ≠
        ⟨manAgentForWoman 12 4 I (M m₂).val m₂.val, ha₂⟩ := by
      intro hEq
      have hv := congrArg Fin.val hEq
      exact hne (Fin.ext (manAgentForWoman_inj 12 4 (by decide) (by decide) I (M m₂).val
        (by omega) (by omega) hv))
    have hle := sum_pair_le_occupancy (G := G) hneA hN₁ hN₂
    have hs1 := hsz_manAgent (M m₂) m₁ ha₁
    have hs2 := hsz_manAgent (M m₂) m₂ ha₂
    have hcap := hN.1.2 (stFinW I (by rw [hwlen]; exact (M m₂).isLt))
    have hq : G.hospCap (stFinW I (by rw [hwlen]; exact (M m₂).isLt)) = 1 := by
      rw [RawHRS.hospCap_toHRSInstance]
      exact st_hospCap_getD_woman I (w := (M m₂).val) (by rw [hwlen]; exact (M m₂).isLt)
    omega
  refine ⟨M, Finite.injective_iff_bijective.1 hinj, fun m => (hM_spec m).1, ?_⟩
  -- Stability of M: only strict men can block, and any blocking pair (s, w) blocks N in G!
  intro s w hw_acc hs_pref m' hm' hw_pref
  cases hmp : I.manPref.getD s.val default with
  | tied _ _ => rw [hmp] at hs_pref; exact hs_pref
  | strict we wf wg =>
    have hs' : s.val < I.manPref.length := by omega
    have hba : manBlockSize 12 4 I s.val = 4 := manBlockSize_of_strict 12 4 I hmp
    let as0 := stFinA I hs' (r := 0) (by omega)
    let hwH := stFinW I (by rw [hwlen]; exact w.isLt)
    obtain ⟨hMs_acc, ha_s, hN_s⟩ := hM_spec s
    obtain ⟨hm'_acc, ha_m', hN_m'⟩ := hM_spec m'
    have has0_eq : (⟨manAgentForWoman 12 4 I (M s).val s.val, ha_s⟩ :
        Fin (csmtiToStableHRSCore I).numAgents) = as0 :=
      Fin.ext (by
        change manAgentForWoman 12 4 I (M s).val s.val = as0.val
        rw [manAgentForWoman_of_strict 12 4 I hmp]; simp [as0, stAgentBase_eq_offset])
    rw [has0_eq] at hN_s
    have ha_m'' : manAgentForWoman 12 4 I w.val m'.val < (csmtiToStableHRSCore I).numAgents := by
      rw [← hm']; exact ha_m'
    let am' : Fin (csmtiToStableHRSCore I).numAgents :=
      ⟨manAgentForWoman 12 4 I w.val m'.val, ha_m''⟩
    have hN_m'' : N.hospital am' = some hwH := by
      have heq_a : am' = ⟨manAgentForWoman 12 4 I (M m').val m'.val, ha_m'⟩ :=
        Fin.ext (by simp [am', hm'])
      have heq_h : hwH = stFinW I (by rw [hwlen]; exact (M m').isLt) :=
        Fin.ext (by simp [hwH, hm'])
      rw [heq_a, heq_h]; exact hN_m'
    have hres_w : N.residents hwH = {am'} := by
      ext x
      simp only [ManyToOneMatching.mem_residents, Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hne
        have hle := sum_pair_le_occupancy (G := G) hne hx hN_m''
        have hsz_x := G.agentSize_pos x
        have hsz_m' : G.agentSize am' = 1 := hsz_manAgent w m' ha_m''
        have hcap := hN.1.2 hwH
        have hq : G.hospCap hwH = 1 := by
          rw [RawHRS.hospCap_toHRSInstance]
          exact st_hospCap_getD_woman I (w := w.val) (by rw [hwlen]; exact w.isLt)
        omega
      · rintro rfl; exact hN_m''
    have hapref : G.AgentPrefers as0 hwH (N.hospital as0) := by
      rw [hN_s, G.agentPrefers_iff]
      have hp : (csmtiToStableHRSCore I).agentPref.getD as0.val [] =
          [we, wf, wg, stHospBase I s.val] := by
        rw [show as0.val = stAgentBase I s.val + 0 from rfl, st_agentPref_getD I hs' (by omega),
          stManAgentPrefs_of_strict I hmp]; rfl
      rw [hmp] at hs_pref
      rcases hs_pref with ⟨hw3, hMs3, hidx3⟩
      have hnd := (hI.manPref_valid s.val s.isLt).1
      rw [hmp] at hnd
      simp only [ManPref.women_strict, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, not_false_eq_true, List.nodup_nil, and_true] at hnd
      have hpref_eq : ∀ u ∈ [we, wf, wg],
          [we, wf, wg, stHospBase I s.val].idxOf u = [we, wf, wg].idxOf u := by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · simp [List.idxOf_cons_self]
        · simp [List.idxOf_cons_ne _ hnd.1.1, List.idxOf_cons_self]
        · simp [List.idxOf_cons_ne _ hnd.1.2, List.idxOf_cons_ne _ hnd.2]
      refine ⟨(RawHRS.mem_toHRSInstance_agentPref _ _ as0 hwH).2
        (by rw [hp]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw3 ⊢; tauto), ?_⟩
      change (G.agentPref as0).idxOf hwH < (G.agentPref as0).idxOf (stFinW I _)
      rw [RawHRS.idxOf_toHRSInstance_agentPref, RawHRS.idxOf_toHRSInstance_agentPref, hp]
      change [we, wf, wg, stHospBase I s.val].idxOf w.val <
        [we, wf, wg, stHospBase I s.val].idxOf (M s).val
      rwa [hpref_eq w.val hw3, hpref_eq (M s).val hMs3]
    have hhpref : G.HospPrefers hwH as0 am' := by
      rcases hw_pref with ⟨hs_in, hm'_in, hidxw⟩
      have hinj_w : ∀ x ∈ I.womanPref.getD w.val [], ∀ y ∈ I.womanPref.getD w.val [],
          manAgentForWoman 12 4 I w.val x = manAgentForWoman 12 4 I w.val y → x = y := by
        intro x hx y hy heq
        exact manAgentForWoman_inj 12 4 (by decide) (by decide) I w.val
          (by rw [hmlen]; exact (hI.womanPref_valid w.val w.isLt).2.2 x hx)
          (by rw [hmlen]; exact (hI.womanPref_valid w.val w.isLt).2.2 y hy) heq
      have has0_val : as0.val = manAgentForWoman 12 4 I w.val s.val := by
        rw [manAgentForWoman_of_strict 12 4 I hmp]; simp [as0, stAgentBase_eq_offset]
      refine ⟨(RawHRS.mem_toHRSInstance_hospPref _ _ hwH as0).2
          (by rw [show hwH.val = w.val from rfl, st_hospPref_getD_woman I (by omega),
                womanHospPref_eq_map, List.mem_map]; exact ⟨s.val, hs_in, has0_val.symm⟩),
        (RawHRS.mem_toHRSInstance_hospPref _ _ hwH am').2
          (by rw [show hwH.val = w.val from rfl, st_hospPref_getD_woman I (by omega),
                womanHospPref_eq_map, List.mem_map]; exact ⟨m'.val, hm'_in, rfl⟩), ?_⟩
      change (G.hospPref hwH).idxOf as0 < (G.hospPref hwH).idxOf am'
      rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref,
        show hwH.val = w.val from rfl, st_hospPref_getD_woman I (by omega), womanHospPref_eq_map,
        has0_val, show am'.val = manAgentForWoman 12 4 I w.val m'.val from rfl,
        idxOf_map_inj hinj_w hs_in, idxOf_map_inj hinj_w hm'_in]
      exact hidxw
    have hsz_as0 : G.agentSize as0 = 1 := by
      rw [← has0_eq]; exact hsz_manAgent (M s) s ha_s
    have hsz_am' : G.agentSize am' = 1 := hsz_manAgent w m' ha_m''
    have hq : G.hospCap hwH = 1 := by
      rw [RawHRS.hospCap_toHRSInstance]
      exact st_hospCap_getD_woman I (w := w.val) (by rw [hwlen]; exact w.isLt)
    exact hN.2 as0 hwH (G.isBlockingPair_of_prefers hapref {am'}
      (by rw [hres_w]) (fun b hb => by rwa [Finset.mem_singleton.1 hb])
      (by rw [G.occupancy_of_residents_singleton hres_w, Finset.sum_singleton, hsz_as0,
            hsz_am', hq]))

/-- Exact membership equivalence for the total Section 4 reduction `csmtiToStableHRS`. -/
theorem csmtiToStableHRS_mem_iff (I : RawCSMTI) :
    I ∈ CSMTILanguage ↔ csmtiToStableHRS I ∈ NonUnitDegOneStableHRS := by
  by_cases hsyn : csmtiSyntaxCheck I = true
  · have hI : I.IsValid := (csmtiSyntaxCheck_iff I).1 hsyn
    rw [csmtiToStableHRS_of_check hsyn, mem_csmtiLanguage_iff, mem_nonUnitDegOneStableHRS_iff]
    simp only [hI, true_and]
    exact ⟨fun h => ⟨csmtiToStableHRSCore_isValid I hI,
        csmtiToStableHRSCore_nonUnit_degOne I hI, lem_reducXtoG I hI h⟩,
      fun ⟨_, _, h⟩ => lem_reducXtoI I hI h⟩
  · have hfalse : csmtiSyntaxCheck I = false := Bool.eq_false_iff.2 hsyn
    have hnot : ¬ I.IsValid := fun h => hsyn ((csmtiSyntaxCheck_iff I).2 h)
    rw [csmtiToStableHRS_of_not_check hfalse, mem_csmtiLanguage_iff]
    simp only [hnot, false_and, false_iff]
    exact stableNoInstance_not_mem

/-- **Theorem 2 (`thm:nonunit_Reduction`, `main.tex:193-196`, Section 4)**: Deciding whether an
HRS instance admits a stable matching is NP-hard even when every non-unit sized agent (`s(a) > 1`)
has preference list of length `1`. -/
theorem theorem_nonunit_reduction :
    NPHard encRawHRS NonUnitDegOneStableHRS :=
  csmti_npHard.trans ⟨csmtiToStableHRS, computableInPolyTime_csmtiToStableHRS,
    csmtiToStableHRS_mem_iff⟩

end Papers.arxiv_2506_03638
