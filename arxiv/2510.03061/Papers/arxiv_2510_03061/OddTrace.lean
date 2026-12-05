module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Jeff Xu, "Smooth
   Trade-off for Tensor PCA via Sharp Bounds for Kikuchi Matrices", arXiv:2510.03061,
   https://arxiv.org/abs/2510.03061. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2510_03061.Defs
public import Papers.arxiv_2510_03061.Spectral
public import Papers.arxiv_2510_03061.OddWalks
public import Papers.arxiv_2510_03061.OddTraceEnc

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Expected Trace-Moment Bound for Odd-`r` Kikuchi Matrices

This module proves `odd_sharp_trace_moment_bound` (`assignmentscheme.tex:598-610`)
using the injective vertex-based step encoder `SharpOddCode` and `sharpOddWeight_sum_le`.
-/

public section

namespace Papers.arxiv_2510_03061

open MeasureTheory ProbabilityTheory
open scoped symmDiff

section SharpOddTraceBound

private def SharpOddCode.statusPair {n h ℓ q : ℕ} :
    SharpOddCode n h ℓ q → EdgeAppearance × EdgeAppearance
  | .ff .. => (.first, .first)
  | .llFull .. | .llPartial .. => (.last, .last)
  | .fl .. => (.first, .last)
  | .lf .. => (.last, .first)
  | .fh .. => (.first, .middle)
  | .hf .. => (.middle, .first)
  | .lh .. => (.last, .middle)
  | .hl .. => (.middle, .last)
  | .hh .. => (.middle, .middle)

private noncomputable def oddOutEquiv {n ℓ h : ℕ} (I : SubsetIdx n ℓ) :
    {A : Finset (Fin n) // A ∈ I.1.powersetCard h} ≃ Fin (ℓ.choose h) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_powersetCard, I.2])

private noncomputable def oddDepartedList {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q)
    (t : Fin (2 * q)) : List (Fin n) :=
  ((List.finRange (2 * q)).filter (· < t)).flatMap fun t' ↦
    (insert (P.stepCfg t').1
      ((P.boundary t').1 \ (P.boundary (finRotate (2 * q) t')).1)).sort (· ≤ ·)

private noncomputable def oddOpenEdgesList {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q)
    (t : Fin (2 * q)) : List (SubsetIdx n r) := by
  classical
  exact (List.finRange (4 * q)).filterMap fun i ↦
    let p := oddSlotIdxInv i
    if p.1 < t ∧ oddSlotStatus P p = .first ∧
        ∀ t' < t, ∀ b : Bool, P.edge (t', b) = P.edge p → oddSlotStatus P (t', b) ≠ .last
    then some (P.edge p) else none

private theorem oddDepartedList_length_le {n r ℓ q : ℕ} (hr : Odd r)
    (P : OddTraceWalk n r ℓ q) (t : Fin (2 * q)) :
    (oddDepartedList P t).length ≤ 2 * q * (2 * (r / 2) + 1) := by
  have hr_eq : 2 * (r / 2) + 1 = r := by rcases hr with ⟨k, rfl⟩; omega
  simp only [oddDepartedList, List.length_flatMap]
  have hle : ∀ t' ∈ (List.finRange (2 * q)).filter (· < t),
      ((insert (P.stepCfg t').1
        ((P.boundary t').1 \ (P.boundary (finRotate (2 * q) t')).1)).sort (· ≤ ·)).length ≤
        2 * (r / 2) + 1 := by
    intro t' _
    rw [Finset.length_sort]
    have hsd : ((P.boundary t').1 \ (P.boundary (finRotate (2 * q) t')).1).card = 2 * (r / 2) := by
      have h1 := card_symmDiff_eq_two_mul_card_sdiff
        ((P.boundary t').2.trans (P.boundary (finRotate (2 * q) t')).2.symm)
      have h2 := (P.step_card t').2; omega
    exact (Finset.card_insert_le _ _).trans (by omega)
  have hsum_le : ∀ (l : List (Fin (2 * q))),
      (∀ t' ∈ l,
        ((insert (P.stepCfg t').1
          ((P.boundary t').1 \ (P.boundary (finRotate (2 * q) t')).1)).sort (· ≤ ·)).length ≤
          2 * (r / 2) + 1) →
      (l.map fun t' ↦
        ((insert (P.stepCfg t').1
          ((P.boundary t').1 \ (P.boundary (finRotate (2 * q) t')).1)).sort (· ≤ ·)).length).sum
        ≤ l.length * (2 * (r / 2) + 1) := by
    intro l; induction l with
    | nil => simp
    | cons a tl ih =>
      intro hl
      have ha := hl a (by simp)
      have htl := ih (fun t' ht' ↦ hl t' (by simp [ht']))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.add_mul, one_mul]
      omega
  calc (((List.finRange (2 * q)).filter (· < t)).map fun t' ↦
          ((insert (P.stepCfg t').1
            ((P.boundary t').1 \ (P.boundary (finRotate (2 * q) t')).1)).sort (· ≤ ·)).length).sum
      ≤ ((List.finRange (2 * q)).filter (· < t)).length * (2 * (r / 2) + 1) := hsum_le _ hle
    _ ≤ (List.finRange (2 * q)).length * (2 * (r / 2) + 1) :=
        Nat.mul_le_mul_right _ (List.length_filter_le _ _)
    _ = 2 * q * (2 * (r / 2) + 1) := by simp [List.length_finRange]

private theorem mem_oddDepartedList_of_not_first {n r ℓ q : ℕ} (hq : 1 ≤ q)
    (P : OddTraceWalk n r ℓ q) (t : Fin (2 * q)) (v : Fin n)
    (hv : v ∈ insert (P.stepCfg t).1 ((P.boundary (finRotate (2 * q) t)).1 \ (P.boundary t).1))
    (hnotF : ¬ isFirstVertexOdd P t v) : v ∈ oddDepartedList P t := by
  classical
  have hv_not_St : v ∉ (P.boundary t).1 := by
    rcases Finset.mem_insert.mp hv with rfl | hsd
    · have hcfg := P.stepCfg_mem t
      simp only [mem_kikuchiOddStepSet, Finset.mem_union] at hcfg
      exact fun hx ↦ hcfg.1 (Or.inl hx)
    · exact (Finset.mem_sdiff.mp hsd).2
  have hex : ∃ t₁ : Fin (2 * q), t₁ < t ∧ v ∈ oddStepVerts P t₁ := by
    by_cases hv0 : v ∈ (P.boundary ⟨0, by omega⟩).1
    · have ht0 : (⟨0, by omega⟩ : Fin (2 * q)) < t := by
        rcases Nat.eq_zero_or_pos t.val with h0 | hpos
        · exfalso; exact hv_not_St ((Fin.ext h0 : t = ⟨0, by omega⟩) ▸ hv0)
        · exact hpos
      exact ⟨⟨0, by omega⟩, ht0, by
        simp only [mem_oddStepVerts]; exact Or.inr (Or.inl hv0)⟩
    · by_contra hall; push Not at hall
      exact hnotF ⟨hv0, hv, hall⟩
  let S := Finset.univ.filter fun t₁ : Fin (2 * q) ↦ t₁ < t ∧ v ∈ oddStepVerts P t₁
  have hSne : S.Nonempty := by
    rcases hex with ⟨t₁, h1, h2⟩
    exact ⟨t₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
  let tMax := S.max' hSne
  have htMax := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  have htMax_lt : tMax.val < t.val := htMax.2.1
  have hv_not_next : v ∉ (P.boundary (finRotate (2 * q) tMax)).1 := by
    have hlt_next : tMax.val + 1 < 2 * q := by have := t.isLt; omega
    have hrot : finRotate (2 * q) tMax = ⟨tMax.val + 1, hlt_next⟩ := by
      apply Fin.ext; rw [finRotate_val_of_lt hlt_next]
    rw [hrot]
    intro hmem
    by_cases heq : tMax.val + 1 = t.val
    · exact hv_not_St ((Fin.ext heq : (⟨tMax.val + 1, hlt_next⟩ : Fin (2 * q)) = t) ▸ hmem)
    · have hlt' : (⟨tMax.val + 1, hlt_next⟩ : Fin (2 * q)) < t := by
        change tMax.val + 1 < t.val; omega
      have hmemS : (⟨tMax.val + 1, hlt_next⟩ : Fin (2 * q)) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', by
          simp only [mem_oddStepVerts]
          exact Or.inr (Or.inl hmem)⟩
      exact not_lt_of_ge (Finset.le_max' S _ hmemS) (show tMax.val < tMax.val + 1 by omega)
  have hv_ins : v ∈ insert (P.stepCfg tMax).1
      ((P.boundary tMax).1 \ (P.boundary (finRotate (2 * q) tMax)).1) := by
    have hmem := htMax.2.2
    simp only [mem_oddStepVerts] at hmem
    simp only [Finset.mem_insert, Finset.mem_sdiff]
    rcases hmem with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hv_not_next⟩
    · exact (hv_not_next h).elim
  simp only [oddDepartedList, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    Finset.mem_sort]
  exact ⟨tMax, decide_eq_true htMax.2.1, hv_ins⟩

private theorem oddOpenEdgesList_length_le {n r ℓ q : ℕ}
    (P : OddTraceWalk n r ℓ q) (t : Fin (2 * q)) :
    (oddOpenEdgesList P t).length ≤ 4 * q := by
  refine (List.length_filterMap_le _ _).trans_eq ?_
  simp [List.length_finRange]

private theorem mem_oddOpenEdgesList_of_ne_first {n r ℓ q : ℕ} (hr3 : 3 ≤ r)
    (P : OddTraceWalk n r ℓ q) (t : Fin (2 * q)) (b : Bool)
    (hne : oddSlotStatus P (t, b) ≠ .first) : P.edge (t, b) ∈ oddOpenEdgesList P t := by
  classical
  have hnotF : ¬ ∀ p', oddSlotIdx p' < oddSlotIdx (t, b) → P.edge p' ≠ P.edge (t, b) := by
    intro hall; exact hne ((oddSlotStatus_eq_first_iff P (t, b)).mpr hall)
  push Not at hnotF
  let S := Finset.univ.filter fun p : Fin (2 * q) × Bool ↦ P.edge p = P.edge (t, b)
  let F := S.image oddSlotIdx
  have hFne : F.Nonempty :=
    ⟨oddSlotIdx (t, b),
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)⟩
  let iMin := F.min' hFne
  let pMin := (oddSlotEquiv q).symm iMin
  have hiMin : oddSlotIdx pMin = iMin := (oddSlotEquiv q).apply_symm_apply iMin
  have hpMin_mem : pMin ∈ S := by
    rcases Finset.mem_image.mp (Finset.min'_mem F hFne) with ⟨p, hp, hpi⟩
    have hpeq : p = pMin := (oddSlotEquiv q).injective (hpi.trans hiMin.symm)
    rwa [← hpeq]
  have hpMin_eq : P.edge pMin = P.edge (t, b) := (Finset.mem_filter.mp hpMin_mem).2
  have hpMin_lt_slot : oddSlotIdx pMin < oddSlotIdx (t, b) := by
    rcases hnotF with ⟨p', hp'lt, hp'eq⟩
    have hp'F : oddSlotIdx p' ∈ F :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'eq⟩)
    exact lt_of_le_of_lt (hiMin.symm ▸ Finset.min'_le F _ hp'F) hp'lt
  have hpMin_lt_t : pMin.1 < t := by
    rw [Fin.lt_def, oddSlotIdx_val, oddSlotIdx_val] at hpMin_lt_slot
    have hne_t : pMin.1 ≠ t := by
      intro hEq
      cases hp2 : pMin.2 <;> cases b <;> simp [hEq, hp2] at hpMin_lt_slot
      exact oddTraceWalk_edge_false_ne_true hr3 P t (by
        have : pMin = (t, false) := Prod.ext hEq hp2
        rw [← this]; exact hpMin_eq)
    have hle : pMin.1.val ≤ t.val := by
      cases hp2 : pMin.2 <;> cases b <;> simp [hp2] at hpMin_lt_slot <;> omega
    exact lt_of_le_of_ne hle hne_t
  have hpMin_first : oddSlotStatus P pMin = .first := by
    rw [oddSlotStatus_eq_first_iff]
    intro p' hp' he'
    have hp'F : oddSlotIdx p' ∈ F :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.trans hpMin_eq⟩)
    exact not_lt_of_ge (hiMin.symm ▸ Finset.min'_le F _ hp'F) hp'
  have hnot_last : ∀ t' < t, ∀ b' : Bool, P.edge (t', b') = P.edge pMin →
      oddSlotStatus P (t', b') ≠ .last := by
    intro t' ht' b' he' hlast
    have hgt := ((oddSlotStatus_eq_last_iff P (t', b')).mp hlast).2
    have hlt_s : oddSlotIdx (t', b') < oddSlotIdx (t, b) := by
      rw [Fin.lt_def, oddSlotIdx_val, oddSlotIdx_val]
      change t'.val < t.val at ht'
      cases b' <;> cases b <;> simp <;> omega
    exact hgt (t, b) hlt_s (he'.trans hpMin_eq).symm
  simp only [oddOpenEdgesList, List.mem_filterMap, List.mem_finRange, true_and]
  refine ⟨iMin, ?_⟩
  have hinv : oddSlotIdxInv iMin = pMin := rfl
  rw [hinv, ite_eq_left ⟨hpMin_lt_t, hpMin_first, hnot_last⟩]
  exact congrArg some hpMin_eq

private noncomputable def mkOddVecCode {n r ℓ q : ℕ} (hq : 1 ≤ q) (P : OddTraceWalk n r ℓ q)
    (t : Fin (2 * q)) (V : Finset (Fin n)) (hVc : V.card = r / 2) :
    Fin (r / 2) → Fin n ⊕ Fin (2 * q * (2 * (r / 2) + 1)) := by
  classical
  exact fun i ↦
    let Vsort := V.sort (· ≤ ·)
    let v := Vsort.get ⟨i.val, by rw [Finset.length_sort, hVc]; exact i.isLt⟩
    if isFirstVertexOdd P t v then .inl v
    else
      let idx := (oddDepartedList P t).idxOf v
      if hlt : idx < 2 * q * (2 * (r / 2) + 1) then .inr ⟨idx, hlt⟩
      else .inr ⟨0, Nat.mul_pos (by omega) (by omega)⟩

private noncomputable def mkOddOpenIdx {n r ℓ q : ℕ} (hq : 1 ≤ q) (P : OddTraceWalk n r ℓ q)
    (t : Fin (2 * q)) (b : Bool) : Fin (4 * q) :=
  let idx := (oddOpenEdgesList P t).idxOf (P.edge (t, b))
  if hlt : idx < 4 * q then ⟨idx, hlt⟩ else ⟨0, by omega⟩

private noncomputable def mkOddPosInEdge {n r h : ℕ} (e : SubsetIdx n r) (w : Fin n) :
    Fin (2 * h + 1) :=
  let idx := (e.1.sort (· ≤ ·)).idxOf w
  if hlt : idx < 2 * h + 1 then ⟨idx, hlt⟩ else ⟨0, by omega⟩

private noncomputable def encodeOddSharp {n r ℓ q : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hq : 1 ≤ q)
    (P : OddTraceWalk n r ℓ q) : SubsetIdx n ℓ × (Fin (2 * q) → SharpOddCode n (r / 2) ℓ q) := by
  classical
  let h := r / 2
  have hh : 1 ≤ h := by omega
  have hr_eq : 2 * h + 1 = r := by rcases hr with ⟨k, rfl⟩; omega
  exact (P.boundary ⟨0, by omega⟩, fun t ↦
    let hcfg := P.stepCfg_mem t
    have hUA_mem : (P.stepCfg t).2.1 ∈ (P.boundary t).1.powersetCard h := by
      simp only [mem_kikuchiOddStepSet] at hcfg
      exact Finset.mem_powersetCard.mpr ⟨hcfg.2.1.1.trans Finset.sdiff_subset, hcfg.2.1.2⟩
    let uA := oddOutEquiv (h := h) (P.boundary t) ⟨(P.stepCfg t).2.1, hUA_mem⟩
    let UB := ((P.boundary t).1 \ (P.boundary (finRotate (2 * q) t)).1) \ (P.stepCfg t).2.1
    have hUB_card : UB.card = h := by
      simp only [mem_kikuchiOddStepSet] at hcfg
      have hsd : ((P.boundary t).1 \ (P.boundary (finRotate (2 * q) t)).1).card = 2 * h := by
        have h1 := card_symmDiff_eq_two_mul_card_sdiff
          ((P.boundary t).2.trans (P.boundary (finRotate (2 * q) t)).2.symm)
        have h2 := (P.step_card t).2; omega
      rw [Finset.card_sdiff_of_subset hcfg.2.1.1, hsd, hcfg.2.1.2]; omega
    let uB := oddOutEquiv (h := h) (P.boundary t)
      ⟨UB, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans Finset.sdiff_subset, hUB_card⟩⟩
    have hVA_card : (P.stepCfg t).2.2.card = h := by
      simp only [mem_kikuchiOddStepSet] at hcfg
      exact hcfg.2.2.2
    let VB := ((P.boundary (finRotate (2 * q) t)).1 \ (P.boundary t).1) \ (P.stepCfg t).2.2
    have hVB_card : VB.card = h := by
      simp only [mem_kikuchiOddStepSet] at hcfg
      have hsd : ((P.boundary (finRotate (2 * q) t)).1 \ (P.boundary t).1).card = 2 * h := by
        have h1 := card_symmDiff_eq_two_mul_card_sdiff
          ((P.boundary (finRotate (2 * q) t)).2.trans (P.boundary t).2.symm)
        rw [symmDiff_comm] at h1; have h2 := (P.step_card t).2; omega
      rw [Finset.card_sdiff_of_subset hcfg.2.2.1, hsd, hcfg.2.2.2]; omega
    let cA := mkOddVecCode hq P t (P.stepCfg t).2.2 hVA_card
    let cB := mkOddVecCode hq P t VB hVB_card
    let w := (P.stepCfg t).1
    let cw : Fin n ⊕ Fin (2 * q * (2 * h + 1)) :=
      if isFirstVertexOdd P t w then .inl w
      else
        let idx := (oddDepartedList P t).idxOf w
        if hlt : idx < 2 * q * (2 * h + 1) then .inr ⟨idx, hlt⟩
        else .inr ⟨0, Nat.mul_pos (by omega) (by omega)⟩
    let lastSet := Finset.univ.filter fun v : Fin n ↦ isLastVertexOdd P t v
    have hlast_le_r : lastSet.card ≤ 2 * h + 1 := by
      have hsub : lastSet ⊆ insert w ((P.boundary t).1 \ (P.boundary (finRotate (2 * q) t)).1) :=
        fun v hv ↦ (Finset.mem_filter.mp hv).2.2.1
      have hsd : ((P.boundary t).1 \ (P.boundary (finRotate (2 * q) t)).1).card = 2 * h := by
        have h1 := card_symmDiff_eq_two_mul_card_sdiff
          ((P.boundary t).2.trans (P.boundary (finRotate (2 * q) t)).2.symm)
        have h2 := (P.step_card t).2; omega
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
    match oddSlotStatus P (t, false), oddSlotStatus P (t, true) with
    | .first, .first => .ff uA uB cA cB cw
    | .last, .last =>
        if hfull : lastSet.card = 2 * h + 1 then
          have hUAn : (P.stepCfg t).2.1.Nonempty := by
            rw [← Finset.card_pos, (by
              simp only [mem_kikuchiOddStepSet] at hcfg
              exact hcfg.2.1.2 : (P.stepCfg t).2.1.card = h)]
            omega
          let vA := (P.stepCfg t).2.1.min' hUAn
          have hvA_in_S : vA ∈ (P.boundary t).1 := by
            simp only [mem_kikuchiOddStepSet] at hcfg
            exact (Finset.mem_sdiff.mp (hcfg.2.1.1 (Finset.min'_mem _ hUAn))).1
          let Ssort := (P.boundary t).1.sort (· ≤ ·)
          have hSlen : Ssort.length = ℓ := by rw [Finset.length_sort, (P.boundary t).2]
          have hvA_mem : vA ∈ Ssort := (Finset.mem_sort _).mpr hvA_in_S
          let jIdx := Ssort.idxOf vA
          have hj_lt : jIdx < ℓ := hSlen ▸ List.idxOf_lt_length_of_mem hvA_mem
          .llFull ⟨jIdx, hj_lt⟩ (mkOddPosInEdge (P.edge (t, false)) w)
        else
          .llPartial ⟨lastSet.card, by omega⟩
            (mkOddOpenIdx hq P t false) (mkOddOpenIdx hq P t true)
    | .first, .last =>
        let b' : Fin (h + 1) :=
          if hlt : lastSet.card < h + 1 then ⟨lastSet.card, hlt⟩ else ⟨0, by omega⟩
        .fl b' uA cA (mkOddOpenIdx hq P t true) (mkOddPosInEdge (P.edge (t, true)) w)
    | .last, .first =>
        let b' : Fin (h + 1) :=
          if hlt : lastSet.card < h + 1 then ⟨lastSet.card, hlt⟩ else ⟨0, by omega⟩
        .lf b' (mkOddOpenIdx hq P t false) (mkOddPosInEdge (P.edge (t, false)) w) uB cB
    | .first, .middle =>
        .fh uA cA (mkOddOpenIdx hq P t true) (mkOddPosInEdge (P.edge (t, true)) w)
    | .middle, .first =>
        .hf (mkOddOpenIdx hq P t false) (mkOddPosInEdge (P.edge (t, false)) w) uB cB
    | .last, .middle =>
        let b' : Fin (h + 1) :=
          if hlt : lastSet.card < h + 1 then ⟨lastSet.card, hlt⟩ else ⟨0, by omega⟩
        .lh b' (mkOddOpenIdx hq P t false) (mkOddOpenIdx hq P t true)
    | .middle, .last =>
        let b' : Fin (h + 1) :=
          if hlt : lastSet.card < h + 1 then ⟨lastSet.card, hlt⟩ else ⟨0, by omega⟩
        .hl b' (mkOddOpenIdx hq P t false) (mkOddOpenIdx hq P t true)
    | .middle, .middle => .hh (mkOddOpenIdx hq P t false) (mkOddOpenIdx hq P t true))

private theorem encodeOddSharp_statusPair {n r ℓ q : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hq : 1 ≤ q)
    (P : OddTraceWalk n r ℓ q) (t : Fin (2 * q)) :
    ((encodeOddSharp hr hr3 hq P).2 t).statusPair =
      (oddSlotStatus P (t, false), oddSlotStatus P (t, true)) := by
  classical
  dsimp only [encodeOddSharp]
  cases oddSlotStatus P (t, false) <;> cases oddSlotStatus P (t, true) <;>
    simp only [SharpOddCode.statusPair]
  split_ifs <;> rfl

private theorem encodeOddSharp_injective {n r ℓ q : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hq : 1 ≤ q) :
    Function.Injective (encodeOddSharp (n := n) (ℓ := ℓ) hr hr3 hq) := by
  classical
  let h := r / 2
  have hh : 1 ≤ h := by omega
  have hr_eq : 2 * h + 1 = r := by rcases hr with ⟨k, rfl⟩; omega
  have hdecode_vec : ∀ (P₁ P₂ : OddTraceWalk n r ℓ q) (tm : Fin (2 * q))
      (hdep_eq : oddDepartedList P₁ tm = oddDepartedList P₂ tm)
      (V₁ V₂ : Finset (Fin n)) (hV₁c : V₁.card = h) (hV₂c : V₂.card = h)
      (hV₁sub : V₁ ⊆ (P₁.boundary (finRotate (2 * q) tm)).1 \ (P₁.boundary tm).1)
      (hV₂sub : V₂ ⊆ (P₂.boundary (finRotate (2 * q) tm)).1 \ (P₂.boundary tm).1),
      mkOddVecCode hq P₁ tm V₁ hV₁c = mkOddVecCode hq P₂ tm V₂ hV₂c → V₁ = V₂ := by
    intro P₁ P₂ tm hdep_eq V₁ V₂ hV₁c hV₂c hV₁sub hV₂sub hc
    let L₁ := V₁.sort (· ≤ ·)
    let L₂ := V₂.sort (· ≤ ·)
    have hL₁ : L₁.length = h := by rw [Finset.length_sort, hV₁c]
    have hL₂ : L₂.length = h := by rw [Finset.length_sort, hV₂c]
    have hget : ∀ i : Fin h,
        L₁.get ⟨i.val, hL₁.symm ▸ i.isLt⟩ = L₂.get ⟨i.val, hL₂.symm ▸ i.isLt⟩ := by
      intro i
      have hci := congrFun hc i
      dsimp only [mkOddVecCode] at hci
      set v₁ := L₁.get ⟨i.val, hL₁.symm ▸ i.isLt⟩
      set v₂ := L₂.get ⟨i.val, hL₂.symm ▸ i.isLt⟩
      have hv₁_in : v₁ ∈ insert (P₁.stepCfg tm).1
          ((P₁.boundary (finRotate (2 * q) tm)).1 \ (P₁.boundary tm).1) :=
        Finset.mem_insert_of_mem (hV₁sub ((Finset.mem_sort _).mp (List.get_mem _ _)))
      have hv₂_in : v₂ ∈ insert (P₂.stepCfg tm).1
          ((P₂.boundary (finRotate (2 * q) tm)).1 \ (P₂.boundary tm).1) :=
        Finset.mem_insert_of_mem (hV₂sub ((Finset.mem_sort _).mp (List.get_mem _ _)))
      by_cases hf1 : isFirstVertexOdd P₁ tm v₁
      · by_cases hf2 : isFirstVertexOdd P₂ tm v₂
        · rw [ite_eq_left hf1, ite_eq_left hf2] at hci
          exact Sum.inl.inj hci
        · rw [ite_eq_left hf1, ite_eq_right hf2] at hci
          exfalso; split_ifs at hci
      · by_cases hf2 : isFirstVertexOdd P₂ tm v₂
        · rw [ite_eq_right hf1, ite_eq_left hf2] at hci
          exfalso; split_ifs at hci
        · rw [ite_eq_right hf1, ite_eq_right hf2] at hci
          have hm1 := mem_oddDepartedList_of_not_first hq P₁ tm v₁ hv₁_in hf1
          have hm2 := mem_oddDepartedList_of_not_first hq P₂ tm v₂ hv₂_in hf2
          have hi1 := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm1)
            (oddDepartedList_length_le hr P₁ tm)
          have hi2 := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm2)
            (oddDepartedList_length_le hr P₂ tm)
          rw [dite_eq_left hi1, dite_eq_left hi2] at hci
          have hidx := congrArg Fin.val (Sum.inr.inj hci)
          dsimp only at hidx
          rw [hdep_eq] at hidx hm1
          exact (List.idxOf_inj hm1).mp hidx
    have hlist_eq : L₁ = L₂ :=
      List.ext_get (hL₁.trans hL₂.symm) fun idx h1' _ ↦ hget ⟨idx, hL₁ ▸ h1'⟩
    ext x
    rw [← Finset.mem_sort (r := (· ≤ ·)), ← Finset.mem_sort (r := (· ≤ ·))]
    change x ∈ L₁ ↔ x ∈ L₂
    rw [hlist_eq]
  have hdecode_open : ∀ (P₁ P₂ : OddTraceWalk n r ℓ q) (tm : Fin (2 * q)) (b : Bool)
      (hopen_eq : oddOpenEdgesList P₁ tm = oddOpenEdgesList P₂ tm)
      (hne1 : oddSlotStatus P₁ (tm, b) ≠ .first) (hne2 : oddSlotStatus P₂ (tm, b) ≠ .first),
      mkOddOpenIdx hq P₁ tm b = mkOddOpenIdx hq P₂ tm b → P₁.edge (tm, b) = P₂.edge (tm, b) := by
    intro P₁ P₂ tm b hopen_eq hne1 hne2 hmk
    have hm1 := mem_oddOpenEdgesList_of_ne_first hr3 P₁ tm b hne1
    have hm2 := mem_oddOpenEdgesList_of_ne_first hr3 P₂ tm b hne2
    have hl1 := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm1) (oddOpenEdgesList_length_le P₁ tm)
    have hl2 := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm2) (oddOpenEdgesList_length_le P₂ tm)
    dsimp only [mkOddOpenIdx] at hmk
    rw [dite_eq_left hl1, dite_eq_left hl2] at hmk
    have hidx := congrArg Fin.val hmk
    dsimp only at hidx
    rw [hopen_eq] at hidx hm1
    exact (List.idxOf_inj hm1).mp hidx
  have hdecode_pos : ∀ (e : SubsetIdx n r) (w₁ w₂ : Fin n) (hw₁ : w₁ ∈ e.1) (hw₂ : w₂ ∈ e.1),
      mkOddPosInEdge (h := h) e w₁ = mkOddPosInEdge (h := h) e w₂ → w₁ = w₂ := by
    intro e w₁ w₂ hw₁ hw₂ hmk
    have hm1 : w₁ ∈ e.1.sort (· ≤ ·) := (Finset.mem_sort _).mpr hw₁
    have hm2 : w₂ ∈ e.1.sort (· ≤ ·) := (Finset.mem_sort _).mpr hw₂
    have hlen : (e.1.sort (· ≤ ·)).length = 2 * h + 1 := by
      rw [Finset.length_sort, e.2, hr_eq]
    have hl1 : (e.1.sort (· ≤ ·)).idxOf w₁ < 2 * h + 1 :=
      hlen ▸ List.idxOf_lt_length_of_mem hm1
    have hl2 : (e.1.sort (· ≤ ·)).idxOf w₂ < 2 * h + 1 :=
      hlen ▸ List.idxOf_lt_length_of_mem hm2
    dsimp only [mkOddPosInEdge] at hmk
    rw [dite_eq_left hl1, dite_eq_left hl2] at hmk
    exact (List.idxOf_inj hm1).mp (congrArg Fin.val hmk)
  have hU_inj : ∀ {I₁ I₂ : SubsetIdx n ℓ} (_hI : I₁ = I₂)
      {A₁ : {A // A ∈ I₁.1.powersetCard h}} {A₂ : {A // A ∈ I₂.1.powersetCard h}},
      oddOutEquiv I₁ A₁ = oddOutEquiv I₂ A₂ → A₁.1 = A₂.1 := by
    rintro I₁ _ rfl A₁ A₂ heq; exact congrArg Subtype.val ((oddOutEquiv I₁).injective heq)
  intro P₁ P₂ henc
  have hS0 : P₁.boundary ⟨0, by omega⟩ = P₂.boundary ⟨0, by omega⟩ := congrArg Prod.fst henc
  have hcode : ∀ t, (encodeOddSharp hr hr3 hq P₁).2 t = (encodeOddSharp hr hr3 hq P₂).2 t :=
    fun t ↦ congrFun (congrArg Prod.snd henc) t
  have hind : ∀ k : ℕ, k ≤ 2 * q →
      (∀ t : Fin (2 * q), t.val < k →
        P₁.boundary t = P₂.boundary t ∧
        P₁.boundary (finRotate (2 * q) t) = P₂.boundary (finRotate (2 * q) t) ∧
        P₁.stepCfg t = P₂.stepCfg t ∧
        P₁.edge (t, false) = P₂.edge (t, false) ∧
        P₁.edge (t, true) = P₂.edge (t, true) ∧
        oddSlotStatus P₁ (t, false) = oddSlotStatus P₂ (t, false) ∧
        oddSlotStatus P₁ (t, true) = oddSlotStatus P₂ (t, true)) ∧
      (∀ hlt : k < 2 * q, P₁.boundary ⟨k, hlt⟩ = P₂.boundary ⟨k, hlt⟩) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun t ht ↦ (Nat.not_lt_zero _ ht).elim, fun _ ↦ hS0⟩
    | succ m ih =>
      obtain ⟨ih_prev, ih_cur⟩ := ih (by omega)
      have hltm : m < 2 * q := by omega
      let tm : Fin (2 * q) := ⟨m, hltm⟩
      have hSm : P₁.boundary tm = P₂.boundary tm := ih_cur hltm
      have hdep_eq : oddDepartedList P₁ tm = oddDepartedList P₂ tm := by
        simp only [oddDepartedList]
        refine List.flatMap_congr fun t' ht' ↦ ?_
        have hp := ih_prev t' (of_decide_eq_true (List.mem_filter.mp ht').2)
        rw [hp.1, hp.2.1, hp.2.2.1]
      have hopen_eq : oddOpenEdgesList P₁ tm = oddOpenEdgesList P₂ tm := by
        simp only [oddOpenEdgesList]
        refine List.filterMap_congr fun i _ ↦ ?_
        set p := oddSlotIdxInv i
        by_cases hlt : p.1 < tm
        · have hp := ih_prev p.1 hlt
          have hedge_p : P₁.edge p = P₂.edge p := by
            cases hb : p.2
            · have : p = (p.1, false) := Prod.ext rfl hb
              rw [this]; exact hp.2.2.2.1
            · have : p = (p.1, true) := Prod.ext rfl hb
              rw [this]; exact hp.2.2.2.2.1
          have hstat_p : oddSlotStatus P₁ p = oddSlotStatus P₂ p := by
            cases hb : p.2
            · have : p = (p.1, false) := Prod.ext rfl hb
              rw [this]; exact hp.2.2.2.2.2.1
            · have : p = (p.1, true) := Prod.ext rfl hb
              rw [this]; exact hp.2.2.2.2.2.2
          have hall_eq : (∀ t' < tm, ∀ b : Bool, P₁.edge (t', b) = P₁.edge p →
                oddSlotStatus P₁ (t', b) ≠ .last) ↔
              (∀ t' < tm, ∀ b : Bool, P₂.edge (t', b) = P₂.edge p →
                oddSlotStatus P₂ (t', b) ≠ .last) := by
            constructor <;> intro ha t' ht' b hse
            · have hp' := ih_prev t' ht'
              have hb_e : P₁.edge (t', b) = P₂.edge (t', b) := by
                cases b <;> [exact hp'.2.2.2.1; exact hp'.2.2.2.2.1]
              have hb_s : oddSlotStatus P₁ (t', b) = oddSlotStatus P₂ (t', b) := by
                cases b <;> [exact hp'.2.2.2.2.2.1; exact hp'.2.2.2.2.2.2]
              rw [← hb_s]
              exact ha t' ht' b (by rw [hb_e, hedge_p]; exact hse)
            · have hp' := ih_prev t' ht'
              have hb_e : P₁.edge (t', b) = P₂.edge (t', b) := by
                cases b <;> [exact hp'.2.2.2.1; exact hp'.2.2.2.2.1]
              have hb_s : oddSlotStatus P₁ (t', b) = oddSlotStatus P₂ (t', b) := by
                cases b <;> [exact hp'.2.2.2.2.2.1; exact hp'.2.2.2.2.2.2]
              rw [hb_s]
              exact ha t' ht' b (by rw [← hb_e, ← hedge_p]; exact hse)
          have hcond_eq : (p.1 < tm ∧ oddSlotStatus P₁ p = .first ∧
              ∀ t' < tm, ∀ b : Bool, P₁.edge (t', b) = P₁.edge p →
                oddSlotStatus P₁ (t', b) ≠ .last) ↔
              (p.1 < tm ∧ oddSlotStatus P₂ p = .first ∧
              ∀ t' < tm, ∀ b : Bool, P₂.edge (t', b) = P₂.edge p →
                oddSlotStatus P₂ (t', b) ≠ .last) :=
            and_congr Iff.rfl (and_congr (by rw [hstat_p]) hall_eq)
          by_cases hc : p.1 < tm ∧ oddSlotStatus P₁ p = .first ∧
              ∀ t' < tm, ∀ b : Bool, P₁.edge (t', b) = P₁.edge p →
                oddSlotStatus P₁ (t', b) ≠ .last
          · rw [ite_eq_left hc, ite_eq_left (hcond_eq.mp hc), hedge_p]
          · rw [ite_eq_right hc, ite_eq_right (mt hcond_eq.mpr hc)]
        · simp [hlt]
      have hcm := hcode tm
      have hstat_pair : oddSlotStatus P₁ (tm, false) = oddSlotStatus P₂ (tm, false) ∧
          oddSlotStatus P₁ (tm, true) = oddSlotStatus P₂ (tm, true) := by
        have ht := congrArg SharpOddCode.statusPair hcm
        rw [encodeOddSharp_statusPair, encodeOddSharp_statusPair] at ht
        exact Prod.mk.inj ht
      have hedges : P₁.edge (tm, false) = P₂.edge (tm, false) ∧
          P₁.edge (tm, true) = P₂.edge (tm, true) := by
        have hca : oddSlotStatus P₁ (tm, false) = .first ∨
            oddSlotStatus P₁ (tm, false) = .middle ∨
            oddSlotStatus P₁ (tm, false) = .last := by cases oddSlotStatus P₁ (tm, false) <;> simp
        have hcb : oddSlotStatus P₁ (tm, true) = .first ∨
            oddSlotStatus P₁ (tm, true) = .middle ∨
            oddSlotStatus P₁ (tm, true) = .last := by cases oddSlotStatus P₁ (tm, true) <;> simp
        rcases hca with h1a | h1a | h1a <;> rcases hcb with h1b | h1b | h1b
        · have h2a := hstat_pair.1.symm.trans h1a; have h2b := hstat_pair.2.symm.trans h1b
          dsimp only [encodeOddSharp] at hcm; simp only [h1a, h1b, h2a, h2b] at hcm
          rcases SharpOddCode.ff.inj hcm with ⟨huA, huB, hcA, hcB, hcw⟩
          have hUA_eq : (P₁.stepCfg tm).2.1 = (P₂.stepCfg tm).2.1 := hU_inj hSm huA
          have hUB_eq : ((P₁.boundary tm).1 \ (P₁.boundary (finRotate (2 * q) tm)).1) \
              (P₁.stepCfg tm).2.1 =
              ((P₂.boundary tm).1 \ (P₂.boundary (finRotate (2 * q) tm)).1) \
              (P₂.stepCfg tm).2.1 := hU_inj hSm huB
          have hVA_eq : (P₁.stepCfg tm).2.2 = (P₂.stepCfg tm).2.2 := by
            have hc1 := P₁.stepCfg_mem tm; have hc2 := P₂.stepCfg_mem tm
            simp only [mem_kikuchiOddStepSet] at hc1 hc2
            exact hdecode_vec P₁ P₂ tm hdep_eq _ _ hc1.2.2.2 hc2.2.2.2 hc1.2.2.1 hc2.2.2.1 hcA
          have hVB_eq : ((P₁.boundary (finRotate (2 * q) tm)).1 \ (P₁.boundary tm).1) \
              (P₁.stepCfg tm).2.2 =
              ((P₂.boundary (finRotate (2 * q) tm)).1 \ (P₂.boundary tm).1) \
              (P₂.stepCfg tm).2.2 :=
            hdecode_vec P₁ P₂ tm hdep_eq _ _ _ _ Finset.sdiff_subset Finset.sdiff_subset hcB
          have hw_eq : (P₁.stepCfg tm).1 = (P₂.stepCfg tm).1 := by
            by_cases hf1 : isFirstVertexOdd P₁ tm (P₁.stepCfg tm).1
            · by_cases hf2 : isFirstVertexOdd P₂ tm (P₂.stepCfg tm).1
              · rw [ite_eq_left hf1, ite_eq_left hf2] at hcw
                exact Sum.inl.inj hcw
              · rw [ite_eq_left hf1, ite_eq_right hf2] at hcw
                exfalso; split_ifs at hcw
            · by_cases hf2 : isFirstVertexOdd P₂ tm (P₂.stepCfg tm).1
              · rw [ite_eq_right hf1, ite_eq_left hf2] at hcw
                exfalso; split_ifs at hcw
              · rw [ite_eq_right hf1, ite_eq_right hf2] at hcw
                have hm1 := mem_oddDepartedList_of_not_first hq P₁ tm (P₁.stepCfg tm).1
                  (Finset.mem_insert_self _ _) hf1
                have hm2 := mem_oddDepartedList_of_not_first hq P₂ tm (P₂.stepCfg tm).1
                  (Finset.mem_insert_self _ _) hf2
                have hi1 := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm1)
                  (oddDepartedList_length_le hr P₁ tm)
                have hi2 := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm2)
                  (oddDepartedList_length_le hr P₂ tm)
                rw [dite_eq_left hi1, dite_eq_left hi2] at hcw
                have hidx := congrArg Fin.val (Sum.inr.inj hcw)
                dsimp only at hidx
                rw [hdep_eq] at hidx hm1
                exact (List.idxOf_inj hm1).mp hidx
          constructor
          · apply Subtype.ext
            simp only [OddTraceWalk.edge_val_false, kikuchiOddEdge₁_eq_insert, hUA_eq, hVA_eq,
              hw_eq]
          · apply Subtype.ext
            simp only [OddTraceWalk.edge_val_true, kikuchiOddEdge₂_eq_insert, hUB_eq, hVB_eq, hw_eq]
        · have h2a := hstat_pair.1.symm.trans h1a; have h2b := hstat_pair.2.symm.trans h1b
          dsimp only [encodeOddSharp] at hcm; simp only [h1a, h1b, h2a, h2b] at hcm
          rcases SharpOddCode.fh.inj hcm with ⟨huA, hcA, hkB, hpos⟩
          have heB := hdecode_open P₁ P₂ tm true hopen_eq (by simp [h1b]) (by simp [h2b]) hkB
          have hw_eq : (P₁.stepCfg tm).1 = (P₂.stepCfg tm).1 := by
            rw [heB] at hpos
            have hw1 : (P₁.stepCfg tm).1 ∈ (P₂.edge (tm, true)).1 := by
              rw [← heB]; simp [OddTraceWalk.edge_val_true, kikuchiOddEdge₂_eq_insert]
            have hw2 : (P₂.stepCfg tm).1 ∈ (P₂.edge (tm, true)).1 := by
              simp [OddTraceWalk.edge_val_true, kikuchiOddEdge₂_eq_insert]
            exact hdecode_pos (P₂.edge (tm, true)) _ _ hw1 hw2 hpos
          have hUA_eq : (P₁.stepCfg tm).2.1 = (P₂.stepCfg tm).2.1 := hU_inj hSm huA
          have hVA_eq : (P₁.stepCfg tm).2.2 = (P₂.stepCfg tm).2.2 := by
            have hc1 := P₁.stepCfg_mem tm; have hc2 := P₂.stepCfg_mem tm
            simp only [mem_kikuchiOddStepSet] at hc1 hc2
            exact hdecode_vec P₁ P₂ tm hdep_eq _ _ hc1.2.2.2 hc2.2.2.2 hc1.2.2.1 hc2.2.2.1 hcA
          exact ⟨Subtype.ext (by
            simp only [OddTraceWalk.edge_val_false, kikuchiOddEdge₁_eq_insert, hUA_eq, hVA_eq,
              hw_eq]), heB⟩
        · have h2a := hstat_pair.1.symm.trans h1a; have h2b := hstat_pair.2.symm.trans h1b
          dsimp only [encodeOddSharp] at hcm; simp only [h1a, h1b, h2a, h2b] at hcm
          rcases SharpOddCode.fl.inj hcm with ⟨_, huA, hcA, hkB, hpos⟩
          have heB := hdecode_open P₁ P₂ tm true hopen_eq (by simp [h1b]) (by simp [h2b]) hkB
          have hw_eq : (P₁.stepCfg tm).1 = (P₂.stepCfg tm).1 := by
            rw [heB] at hpos
            have hw1 : (P₁.stepCfg tm).1 ∈ (P₂.edge (tm, true)).1 := by
              rw [← heB]; simp [OddTraceWalk.edge_val_true, kikuchiOddEdge₂_eq_insert]
            have hw2 : (P₂.stepCfg tm).1 ∈ (P₂.edge (tm, true)).1 := by
              simp [OddTraceWalk.edge_val_true, kikuchiOddEdge₂_eq_insert]
            exact hdecode_pos (P₂.edge (tm, true)) _ _ hw1 hw2 hpos
          have hUA_eq : (P₁.stepCfg tm).2.1 = (P₂.stepCfg tm).2.1 := hU_inj hSm huA
          have hVA_eq : (P₁.stepCfg tm).2.2 = (P₂.stepCfg tm).2.2 := by
            have hc1 := P₁.stepCfg_mem tm; have hc2 := P₂.stepCfg_mem tm
            simp only [mem_kikuchiOddStepSet] at hc1 hc2
            exact hdecode_vec P₁ P₂ tm hdep_eq _ _ hc1.2.2.2 hc2.2.2.2 hc1.2.2.1 hc2.2.2.1 hcA
          exact ⟨Subtype.ext (by
            simp only [OddTraceWalk.edge_val_false, kikuchiOddEdge₁_eq_insert, hUA_eq, hVA_eq,
              hw_eq]), heB⟩
        · have h2a := hstat_pair.1.symm.trans h1a; have h2b := hstat_pair.2.symm.trans h1b
          dsimp only [encodeOddSharp] at hcm; simp only [h1a, h1b, h2a, h2b] at hcm
          rcases SharpOddCode.hf.inj hcm with ⟨hkA, hpos, huB, hcB⟩
          have heA := hdecode_open P₁ P₂ tm false hopen_eq (by simp [h1a]) (by simp [h2a]) hkA
          have hw_eq : (P₁.stepCfg tm).1 = (P₂.stepCfg tm).1 := by
            rw [heA] at hpos
            have hw1 : (P₁.stepCfg tm).1 ∈ (P₂.edge (tm, false)).1 := by
              rw [← heA]; simp [OddTraceWalk.edge_val_false, kikuchiOddEdge₁_eq_insert]
            have hw2 : (P₂.stepCfg tm).1 ∈ (P₂.edge (tm, false)).1 := by
              simp [OddTraceWalk.edge_val_false, kikuchiOddEdge₁_eq_insert]
            exact hdecode_pos (P₂.edge (tm, false)) _ _ hw1 hw2 hpos
          have hUB_eq : ((P₁.boundary tm).1 \ (P₁.boundary (finRotate (2 * q) tm)).1) \
              (P₁.stepCfg tm).2.1 =
              ((P₂.boundary tm).1 \ (P₂.boundary (finRotate (2 * q) tm)).1) \
              (P₂.stepCfg tm).2.1 := hU_inj hSm huB
          have hVB_eq : ((P₁.boundary (finRotate (2 * q) tm)).1 \ (P₁.boundary tm).1) \
              (P₁.stepCfg tm).2.2 =
              ((P₂.boundary (finRotate (2 * q) tm)).1 \ (P₂.boundary tm).1) \
              (P₂.stepCfg tm).2.2 :=
            hdecode_vec P₁ P₂ tm hdep_eq _ _ _ _ Finset.sdiff_subset Finset.sdiff_subset hcB
          exact ⟨heA, Subtype.ext (by
            simp only [OddTraceWalk.edge_val_true, kikuchiOddEdge₂_eq_insert, hUB_eq, hVB_eq,
              hw_eq])⟩
        · have h2a := hstat_pair.1.symm.trans h1a; have h2b := hstat_pair.2.symm.trans h1b
          dsimp only [encodeOddSharp] at hcm; simp only [h1a, h1b, h2a, h2b] at hcm
          rcases SharpOddCode.hh.inj hcm with ⟨hkA, hkB⟩
          exact ⟨hdecode_open P₁ P₂ tm false hopen_eq (by simp [h1a]) (by simp [h2a]) hkA,
            hdecode_open P₁ P₂ tm true hopen_eq (by simp [h1b]) (by simp [h2b]) hkB⟩
        · have h2a := hstat_pair.1.symm.trans h1a; have h2b := hstat_pair.2.symm.trans h1b
          dsimp only [encodeOddSharp] at hcm; simp only [h1a, h1b, h2a, h2b] at hcm
          rcases SharpOddCode.hl.inj hcm with ⟨_, hkA, hkB⟩
          exact ⟨hdecode_open P₁ P₂ tm false hopen_eq (by simp [h1a]) (by simp [h2a]) hkA,
            hdecode_open P₁ P₂ tm true hopen_eq (by simp [h1b]) (by simp [h2b]) hkB⟩
        · have h2a := hstat_pair.1.symm.trans h1a; have h2b := hstat_pair.2.symm.trans h1b
          dsimp only [encodeOddSharp] at hcm; simp only [h1a, h1b, h2a, h2b] at hcm
          rcases SharpOddCode.lf.inj hcm with ⟨_, hkA, hpos, huB, hcB⟩
          have heA := hdecode_open P₁ P₂ tm false hopen_eq (by simp [h1a]) (by simp [h2a]) hkA
          have hw_eq : (P₁.stepCfg tm).1 = (P₂.stepCfg tm).1 := by
            rw [heA] at hpos
            have hw1 : (P₁.stepCfg tm).1 ∈ (P₂.edge (tm, false)).1 := by
              rw [← heA]; simp [OddTraceWalk.edge_val_false, kikuchiOddEdge₁_eq_insert]
            have hw2 : (P₂.stepCfg tm).1 ∈ (P₂.edge (tm, false)).1 := by
              simp [OddTraceWalk.edge_val_false, kikuchiOddEdge₁_eq_insert]
            exact hdecode_pos (P₂.edge (tm, false)) _ _ hw1 hw2 hpos
          have hUB_eq : ((P₁.boundary tm).1 \ (P₁.boundary (finRotate (2 * q) tm)).1) \
              (P₁.stepCfg tm).2.1 =
              ((P₂.boundary tm).1 \ (P₂.boundary (finRotate (2 * q) tm)).1) \
              (P₂.stepCfg tm).2.1 := hU_inj hSm huB
          have hVB_eq : ((P₁.boundary (finRotate (2 * q) tm)).1 \ (P₁.boundary tm).1) \
              (P₁.stepCfg tm).2.2 =
              ((P₂.boundary (finRotate (2 * q) tm)).1 \ (P₂.boundary tm).1) \
              (P₂.stepCfg tm).2.2 :=
            hdecode_vec P₁ P₂ tm hdep_eq _ _ _ _ Finset.sdiff_subset Finset.sdiff_subset hcB
          exact ⟨heA, Subtype.ext (by
            simp only [OddTraceWalk.edge_val_true, kikuchiOddEdge₂_eq_insert, hUB_eq, hVB_eq,
              hw_eq])⟩
        · have h2a := hstat_pair.1.symm.trans h1a; have h2b := hstat_pair.2.symm.trans h1b
          dsimp only [encodeOddSharp] at hcm; simp only [h1a, h1b, h2a, h2b] at hcm
          rcases SharpOddCode.lh.inj hcm with ⟨_, hkA, hkB⟩
          exact ⟨hdecode_open P₁ P₂ tm false hopen_eq (by simp [h1a]) (by simp [h2a]) hkA,
            hdecode_open P₁ P₂ tm true hopen_eq (by simp [h1b]) (by simp [h2b]) hkB⟩
        · have h2a := hstat_pair.1.symm.trans h1a; have h2b := hstat_pair.2.symm.trans h1b
          dsimp only [encodeOddSharp] at hcm; simp only [h1a, h1b, h2a, h2b] at hcm
          by_cases hf1 : (Finset.univ.filter fun v : Fin n ↦ isLastVertexOdd P₁ tm v).card =
              2 * h + 1
          · by_cases hf2 : (Finset.univ.filter fun v : Fin n ↦ isLastVertexOdd P₂ tm v).card =
                2 * h + 1
            · rw [dite_eq_left hf1, dite_eq_left hf2] at hcm
              rcases SharpOddCode.llFull.inj hcm with ⟨hj, hpos⟩
              have hjval := congrArg Fin.val hj
              let S1 := (P₁.boundary tm).1.sort (· ≤ ·)
              let S2 := (P₂.boundary tm).1.sort (· ≤ ·)
              have hS12 : S1 = S2 := by simp [S1, S2, hSm]
              have hUAn1 : (P₁.stepCfg tm).2.1.Nonempty := by
                have hc := P₁.stepCfg_mem tm
                simp only [mem_kikuchiOddStepSet] at hc
                rw [← Finset.card_pos, hc.2.1.2]; omega
              have hUAn2 : (P₂.stepCfg tm).2.1.Nonempty := by
                have hc := P₂.stepCfg_mem tm
                simp only [mem_kikuchiOddStepSet] at hc
                rw [← Finset.card_pos, hc.2.1.2]; omega
              let v1 := (P₁.stepCfg tm).2.1.min' hUAn1
              let v2 := (P₂.stepCfg tm).2.1.min' hUAn2
              have hv1_UA : v1 ∈ (P₁.stepCfg tm).2.1 := Finset.min'_mem _ hUAn1
              have hv2_UA : v2 ∈ (P₂.stepCfg tm).2.1 := Finset.min'_mem _ hUAn2
              have hv1_in_S : v1 ∈ (P₁.boundary tm).1 := by
                have hc := P₁.stepCfg_mem tm
                simp only [mem_kikuchiOddStepSet] at hc
                exact (Finset.mem_sdiff.mp (hc.2.1.1 hv1_UA)).1
              have hv1_mem : v1 ∈ S1 := (Finset.mem_sort _).mpr hv1_in_S
              change S1.idxOf v1 = S2.idxOf v2 at hjval
              rw [hS12] at hv1_mem hjval
              have hv_eq : v1 = v2 := (List.idxOf_inj hv1_mem).mp hjval
              have hlast2_eq :
                  (Finset.univ.filter fun v : Fin n ↦ isLastVertexOdd P₂ tm v) =
                  insert (P₂.stepCfg tm).1
                    ((P₂.boundary tm).1 \ (P₂.boundary (finRotate (2 * q) tm)).1) := by
                refine Finset.eq_of_subset_of_card_le
                  (fun v hv ↦ (Finset.mem_filter.mp hv).2.2.1) ?_
                have hsd : ((P₂.boundary tm).1 \ (P₂.boundary (finRotate (2 * q) tm)).1).card =
                    2 * h := by
                  have h1 := card_symmDiff_eq_two_mul_card_sdiff
                    ((P₂.boundary tm).2.trans (P₂.boundary (finRotate (2 * q) tm)).2.symm)
                  have h2 := (P₂.step_card tm).2; omega
                have hc_ins : (insert (P₂.stepCfg tm).1
                    ((P₂.boundary tm).1 \ (P₂.boundary (finRotate (2 * q) tm)).1)).card ≤
                    2 * h + 1 := (Finset.card_insert_le _ _).trans (by omega)
                omega
              have hv2_last : isLastVertexOdd P₂ tm v2 := by
                have hc := P₂.stepCfg_mem tm
                simp only [mem_kikuchiOddStepSet] at hc
                have hmem : v2 ∈ insert (P₂.stepCfg tm).1
                    ((P₂.boundary tm).1 \ (P₂.boundary (finRotate (2 * q) tm)).1) :=
                  Finset.mem_insert_of_mem (hc.2.1.1 hv2_UA)
                rw [← hlast2_eq] at hmem
                exact (Finset.mem_filter.mp hmem).2
              have hw2_last : isLastVertexOdd P₂ tm (P₂.stepCfg tm).1 := by
                have hmem : (P₂.stepCfg tm).1 ∈ insert (P₂.stepCfg tm).1
                    ((P₂.boundary tm).1 \ (P₂.boundary (finRotate (2 * q) tm)).1) :=
                  Finset.mem_insert_self _ _
                rw [← hlast2_eq] at hmem
                exact (Finset.mem_filter.mp hmem).2
              have hopen_to_P2 : ∀ e ∈ oddOpenEdgesList P₁ tm,
                  (∃ t' < tm, ∃ b : Bool, P₂.edge (t', b) = e) ∧
                  (∀ t' < tm, ∀ b : Bool, P₂.edge (t', b) = e →
                    oddSlotStatus P₂ (t', b) ≠ .last) := by
                intro e he
                rw [hopen_eq] at he
                simp only [oddOpenEdgesList, List.mem_filterMap, List.mem_finRange, true_and] at he
                rcases he with ⟨i, hi⟩
                split_ifs at hi with hcond
                rcases Option.some.inj hi with heq_e
                exact ⟨⟨(oddSlotIdxInv i).1, hcond.1, (oddSlotIdxInv i).2, heq_e⟩,
                  fun t' ht' b hse ↦ hcond.2.2 t' ht' b (hse.trans heq_e.symm)⟩
              have heA : P₁.edge (tm, false) = P₂.edge (tm, false) := by
                have hm1 := mem_oddOpenEdgesList_of_ne_first hr3 P₁ tm false (by simp [h1a])
                rcases hopen_to_P2 _ hm1 with ⟨hprev, hopen⟩
                have hv2_in_eA1 : v2 ∈ (P₁.edge (tm, false)).1 := by
                  rw [← hv_eq]
                  simp [OddTraceWalk.edge_val_false, kikuchiOddEdge₁_eq_insert, hv1_UA]
                have hpair := odd_open_edge_at_lastVertex_mem_pair P₂ tm hv2_last hprev hopen
                  hv2_in_eA1
                rcases hpair with h | h
                · exact h
                · exfalso
                  rw [h] at hv2_in_eA1
                  have hc := P₂.stepCfg_mem tm
                  simp only [mem_kikuchiOddStepSet, Finset.mem_union] at hc
                  simp only [OddTraceWalk.edge_val_true, kikuchiOddEdge₂_eq_insert,
                    Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff] at hv2_in_eA1
                  rcases hv2_in_eA1 with hw | ⟨_, hnot⟩ | ⟨hvJ, _⟩
                  · exact hc.1 (Or.inl (hw ▸ (Finset.mem_sdiff.mp (hc.2.1.1 hv2_UA)).1))
                  · exact hnot hv2_UA
                  · exact hvJ.2 (Finset.mem_sdiff.mp (hc.2.1.1 hv2_UA)).1
              have hw_eq : (P₁.stepCfg tm).1 = (P₂.stepCfg tm).1 := by
                rw [heA] at hpos
                have hw1 : (P₁.stepCfg tm).1 ∈ (P₂.edge (tm, false)).1 := by
                  rw [← heA]; simp [OddTraceWalk.edge_val_false, kikuchiOddEdge₁_eq_insert]
                have hw2 : (P₂.stepCfg tm).1 ∈ (P₂.edge (tm, false)).1 := by
                  simp [OddTraceWalk.edge_val_false, kikuchiOddEdge₁_eq_insert]
                exact hdecode_pos (P₂.edge (tm, false)) _ _ hw1 hw2 hpos
              have heB : P₁.edge (tm, true) = P₂.edge (tm, true) := by
                have hm1 := mem_oddOpenEdgesList_of_ne_first hr3 P₁ tm true (by simp [h1b])
                rcases hopen_to_P2 _ hm1 with ⟨hprev, hopen⟩
                have hw2_in_eB1 : (P₂.stepCfg tm).1 ∈ (P₁.edge (tm, true)).1 := by
                  rw [← hw_eq]; simp [OddTraceWalk.edge_val_true, kikuchiOddEdge₂_eq_insert]
                have hpair := odd_open_edge_at_lastVertex_mem_pair P₂ tm hw2_last hprev hopen
                  hw2_in_eB1
                rcases hpair with h | h
                · exfalso
                  exact oddTraceWalk_edge_false_ne_true hr3 P₁ tm (heA.trans h.symm)
                · exact h
              exact ⟨heA, heB⟩
            · rw [dite_eq_left hf1, dite_eq_right hf2] at hcm; cases hcm
          · by_cases hf2 : (Finset.univ.filter fun v : Fin n ↦ isLastVertexOdd P₂ tm v).card =
                2 * h + 1
            · rw [dite_eq_right hf1, dite_eq_left hf2] at hcm; cases hcm
            · rw [dite_eq_right hf1, dite_eq_right hf2] at hcm
              rcases SharpOddCode.llPartial.inj hcm with ⟨_, hkA, hkB⟩
              exact ⟨hdecode_open P₁ P₂ tm false hopen_eq (by simp [h1a]) (by simp [h2a]) hkA,
                hdecode_open P₁ P₂ tm true hopen_eq (by simp [h1b]) (by simp [h2b]) hkB⟩
      have hstep_det : P₁.boundary (finRotate (2 * q) tm) = P₂.boundary (finRotate (2 * q) tm) ∧
          P₁.stepCfg tm = P₂.stepCfg tm := by
        have he1 : kikuchiOddEdge₁ (P₁.stepCfg tm) = kikuchiOddEdge₁ (P₂.stepCfg tm) := by
          have := congrArg Subtype.val hedges.1
          simpa [OddTraceWalk.edge_val_false] using this
        have he2 : kikuchiOddEdge₂ (P₁.boundary tm) (P₁.boundary (finRotate (2 * q) tm))
            (P₁.stepCfg tm) =
            kikuchiOddEdge₂ (P₂.boundary tm) (P₂.boundary (finRotate (2 * q) tm))
            (P₂.stepCfg tm) := by
          have := congrArg Subtype.val hedges.2
          simpa [OddTraceWalk.edge_val_true] using this
        rw [hSm] at he2
        exact kikuchiOddStep_determined_by_edges
          (hSm ▸ P₁.stepCfg_mem tm) (P₂.stepCfg_mem tm) he1 he2
      refine ⟨fun t ht ↦ ?_, fun hlt ↦ ?_⟩
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt' | heq'
        · exact ih_prev t hlt'
        · have hteq : t = tm := Fin.ext heq'
          rw [hteq]
          exact ⟨hSm, hstep_det.1, hstep_det.2, hedges.1, hedges.2, hstat_pair.1, hstat_pair.2⟩
      · have hrot : finRotate (2 * q) tm = ⟨m + 1, hlt⟩ := by
          apply Fin.ext; rw [finRotate_val_of_lt (by change m + 1 < 2 * q; omega)]
        rw [← hrot]; exact hstep_det.1
  apply OddTraceWalk.ext
  · funext t; exact ((hind (2 * q) le_rfl).1 t t.isLt).1
  · funext t; exact ((hind (2 * q) le_rfl).1 t t.isLt).2.2.1

private theorem encodeOddSharp_dom {n r ℓ q : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) (hq : 1 ≤ q)
    {μ : SubsetIdx n r → Measure ℝ} [∀ e, IsProbabilityMeasure (μ e)]
    (hmom2 : ∀ e, ∫ y : ℝ, y ^ 2 ∂(μ e) ≤ 1)
    (hmom : ∀ e (t : ℕ), Even t → 0 ≤ ∫ y : ℝ, y ^ t ∂(μ e) ∧
      ∫ y : ℝ, y ^ t ∂(μ e) ≤ ((2 * t : ℝ)) ^ ((t : ℝ) / 2))
    (P : OddTraceWalk n r ℓ q) :
    (∏ e : SubsetIdx n r, ∫ y : ℝ, y ^ P.edgeMul e ∂(μ e)) ≤
      ∏ t : Fin (2 * q), sharpOddWeight ((encodeOddSharp hr hr3 hq P).2 t) := by
  classical
  let h := r / 2
  have hh : 1 ≤ h := by omega
  have hr_eq : 2 * h + 1 = r := by rcases hr with ⟨k, rfl⟩; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  let s := Real.sqrt (ℓ : ℝ)
  let q4 := Real.sqrt s
  let sn := Real.sqrt (n : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hℓ_pos
  have hq4_pos : 0 < q4 := Real.sqrt_pos.mpr hs_pos
  have hsn_pos : 0 < sn := Real.sqrt_pos.mpr hn_pos
  have hs_ge1 : (1 : ℝ) ≤ s := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    simpa [s] using Real.sqrt_le_sqrt h1
  have hq4_ge1 : (1 : ℝ) ≤ q4 := by simpa [q4] using Real.sqrt_le_sqrt hs_ge1
  have hval_le : (∏ e : SubsetIdx n r, ∫ y : ℝ, y ^ P.edgeMul e ∂(μ e)) ≤
      ∏ p : Fin (2 * q) × Bool, if oddSlotStatus P p = .middle then (8 * q : ℝ) else 1 := by
    have hidx_inv : ∀ i : Fin (4 * q), oddSlotIdx (oddSlotIdxInv i) = i :=
      (oddSlotEquiv q).apply_symm_apply
    have hinv_idx : ∀ p : Fin (2 * q) × Bool, oddSlotIdxInv (oddSlotIdx p) = p :=
      (oddSlotEquiv q).symm_apply_apply
    have hmid_eq : ∀ i : Fin (4 * q),
        oddSlotStatus P (oddSlotIdxInv i) = .middle ↔
          (∃ i' < i, P.edge (oddSlotIdxInv i') = P.edge (oddSlotIdxInv i)) ∧
          (∃ i' > i, P.edge (oddSlotIdxInv i') = P.edge (oddSlotIdxInv i)) := by
      intro i
      rw [oddSlotStatus_eq_middle_iff]
      have h1eq : (∃ p', oddSlotIdx p' < oddSlotIdx (oddSlotIdxInv i) ∧
          P.edge p' = P.edge (oddSlotIdxInv i)) ↔
          ∃ i' < i, P.edge (oddSlotIdxInv i') = P.edge (oddSlotIdxInv i) := by
        rw [hidx_inv i]
        constructor
        · rintro ⟨p', hp', he'⟩; exact ⟨oddSlotIdx p', hp', by simpa [hinv_idx p'] using he'⟩
        · rintro ⟨i', hi', he'⟩; exact ⟨oddSlotIdxInv i', by rwa [hidx_inv i'], he'⟩
      have h2eq : (∃ p', oddSlotIdx (oddSlotIdxInv i) < oddSlotIdx p' ∧
          P.edge p' = P.edge (oddSlotIdxInv i)) ↔
          ∃ i' > i, P.edge (oddSlotIdxInv i') = P.edge (oddSlotIdxInv i) := by
        rw [hidx_inv i]
        constructor
        · rintro ⟨p', hp', he'⟩; exact ⟨oddSlotIdx p', hp', by simpa [hinv_idx p'] using he'⟩
        · rintro ⟨i', hi', he'⟩; exact ⟨oddSlotIdxInv i', by rwa [hidx_inv i'], he'⟩
      exact and_congr h1eq h2eq
    have hrew : (∏ p : Fin (2 * q) × Bool,
        if oddSlotStatus P p = .middle then (8 * q : ℝ) else 1) =
        ∏ e : SubsetIdx n r, (8 * q : ℝ) ^ (P.edgeMul e - 2) := by
      rw [← Fintype.prod_equiv (oddSlotEquiv q).symm _
        (fun p ↦ if oddSlotStatus P p = .middle then (8 * q : ℝ) else 1) (fun _ ↦ rfl)]
      refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans
        ((prod_middle_slots_eq_prod_edge_sub_two (fun i ↦ P.edge (oddSlotIdxInv i))
          (8 * q : ℝ) (fun e he1 ↦ by
            have hev := P.even_mul e
            have hcard_eq : (Finset.univ.filter fun i : Fin (4 * q) ↦
                P.edge (oddSlotIdxInv i) = e).card =
                (Finset.univ.filter fun p : Fin (2 * q) × Bool ↦
                  (if p.2 then kikuchiOddEdge₂ (P.boundary p.1)
                      (P.boundary (finRotate (2 * q) p.1)) (P.stepCfg p.1)
                    else kikuchiOddEdge₁ (P.stepCfg p.1)) = e.1).card := by
              refine Finset.card_bij (fun i _ ↦ oddSlotIdxInv i)
                (fun i hi ↦ ?_) (fun a _ b _ h ↦ (oddSlotEquiv q).symm.injective h)
                (fun p hp ↦ ⟨oddSlotIdx p, ?_, hinv_idx p⟩)
              · have hpe := (Finset.mem_filter.mp hi).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                have := congrArg Subtype.val hpe
                rwa [OddTraceWalk.edge_val] at this
              · have hpe := (Finset.mem_filter.mp hp).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rw [hinv_idx p]
                apply Subtype.ext
                rw [OddTraceWalk.edge_val]; exact hpe
            rw [hcard_eq] at he1; rcases hev with ⟨k, hk⟩; omega)).trans ?_)
      · change (if oddSlotStatus P (oddSlotIdxInv i) = .middle then (8 * q : ℝ) else 1) = _
        by_cases hm : oddSlotStatus P (oddSlotIdxInv i) = .middle
        · rw [ite_eq_left hm, ite_eq_left ((hmid_eq i).mp hm)]
        · rw [ite_eq_right hm, ite_eq_right (mt (hmid_eq i).mpr hm)]
      · refine Finset.prod_congr rfl fun e _ ↦ ?_
        congr 2
        refine Finset.card_bij (fun i _ ↦ oddSlotIdxInv i)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
          (fun a _ b _ h ↦ (oddSlotEquiv q).symm.injective h)
          (fun p hp ↦ ⟨oddSlotIdx p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hinv_idx p]; exact (Finset.mem_filter.mp hp).2⟩, hinv_idx p⟩)
    rw [hrew]
    refine Finset.prod_le_prod₀ (fun e _ ↦ (hmom e _ (P.even_edgeMul e)).1) (fun e _ ↦ ?_)
    · have hev : Even (P.edgeMul e) := P.even_edgeMul e
      by_cases h0 : P.edgeMul e = 0
      · rw [h0]; simp
      · have h2 : 2 ≤ P.edgeMul e := by rcases hev with ⟨k, hk⟩; omega
        rcases eq_or_lt_of_le h2 with h_eq2 | hgt2
        · rw [← h_eq2]; simpa using hmom2 e
        · have h4 : 4 ≤ P.edgeMul e := by rcases hev with ⟨k, hk⟩; omega
          have hle4q : P.edgeMul e ≤ 2 * (2 * q) := by
            have h1 : P.edgeMul e ≤ Fintype.card (Fin (2 * q) × Bool) := Finset.card_le_univ _
            simp at h1; omega
          have hcomp := edgeValue_assignment_complete (q := 2 * q) h4 hle4q hev
          have h8 : ((4 * (2 * q) : ℕ) : ℝ) = (8 * q : ℝ) := by push_cast; ring
          rw [h8] at hcomp
          exact (hmom e _ hev).2.trans hcomp
  have hweight_ge :
      (∏ p : Fin (2 * q) × Bool, if oddSlotStatus P p = .middle then (8 * q : ℝ) else 1) ≤
        ∏ t : Fin (2 * q), sharpOddWeight ((encodeOddSharp hr hr3 hq P).2 t) := by
    let a : Fin (2 * q) → ℕ := fun t ↦
      (Finset.univ.filter fun v : Fin n ↦ isFirstVertexOdd P t v).card
    let b : Fin (2 * q) → ℕ := fun t ↦
      (Finset.univ.filter fun v : Fin n ↦ isLastVertexOdd P t v).card
    let isLLFull : Fin (2 * q) → Prop := fun t ↦
      oddSlotStatus P (t, false) = .last ∧ oddSlotStatus P (t, true) = .last ∧ b t = 2 * h + 1
    have hterm : ∀ t : Fin (2 * q), sharpOddWeight ((encodeOddSharp hr hr3 hq P).2 t) =
        (if oddSlotStatus P (t, false) = .middle then (8 * q : ℝ) else 1) *
        (if oddSlotStatus P (t, true) = .middle then (8 * q : ℝ) else 1) *
        (if oddSlotStatus P (t, false) = .first then (s⁻¹) ^ h else 1) *
        (if oddSlotStatus P (t, true) = .first then (s⁻¹) ^ h else 1) *
        (if oddSlotStatus P (t, false) = .last then s ^ h else 1) *
        (if oddSlotStatus P (t, true) = .last then s ^ h else 1) *
        (if oddSlotStatus P (t, false) = .first then q4 else 1) *
        (if oddSlotStatus P (t, true) = .first then q4 else 1) *
        (if isLLFull t then (q4⁻¹) ^ 2 else 1) *
        (sn⁻¹) ^ (a t) * sn ^ (b t) := by
      intro t
      have hcfg := P.stepCfg_mem t
      have hVA_card : (P.stepCfg t).2.2.card = h := by
        simp only [mem_kikuchiOddStepSet] at hcfg
        exact hcfg.2.2.2
      let VB := ((P.boundary (finRotate (2 * q) t)).1 \ (P.boundary t).1) \ (P.stepCfg t).2.2
      have hVB_card : VB.card = h := by
        simp only [mem_kikuchiOddStepSet] at hcfg
        have hsd : ((P.boundary (finRotate (2 * q) t)).1 \ (P.boundary t).1).card = 2 * h := by
          have h1 := card_symmDiff_eq_two_mul_card_sdiff
            ((P.boundary (finRotate (2 * q) t)).2.trans (P.boundary t).2.symm)
          rw [symmDiff_comm] at h1; have h2 := (P.step_card t).2; omega
        rw [Finset.card_sdiff_of_subset hcfg.2.2.1, hsd, hcfg.2.2.2]; omega
      have hcount_vec : ∀ (V : Finset (Fin n)) (hVc : V.card = h),
          countNewOdd (mkOddVecCode hq P t V hVc) =
            (Finset.univ.filter fun v : Fin n ↦ v ∈ V ∧ isFirstVertexOdd P t v).card := by
        intro V hVc
        have hVlen : (V.sort (· ≤ ·)).length = h := by rw [Finset.length_sort, hVc]
        simp only [countNewOdd_eq_card, mkOddVecCode]
        refine Finset.card_bij
          (fun i _ ↦ (V.sort (· ≤ ·)).get ⟨i.val, hVlen ▸ i.isLt⟩)
          (fun i hi ↦ ?_) (fun i₁ _ i₂ _ heq ↦ ?_) (fun v hv ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          refine ⟨(Finset.mem_sort _).mp (List.get_mem _ _), ?_⟩
          by_contra hnf
          rw [ite_eq_right hnf] at hi
          split_ifs at hi <;> simp at hi
        · have := (List.Nodup.get_inj_iff (V.sort_nodup (· ≤ ·))).mp heq
          simpa [Fin.ext_iff] using this
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have hvm : v ∈ V.sort (· ≤ ·) := (Finset.mem_sort _).mpr hv.1
          let idx := (V.sort (· ≤ ·)).idxOf v
          have hidx_lt : idx < h := hVlen ▸ List.idxOf_lt_length_of_mem hvm
          have hget : (V.sort (· ≤ ·)).get ⟨idx, hVlen.symm ▸ hidx_lt⟩ = v :=
            List.getElem_idxOf (List.idxOf_lt_length_of_mem hvm)
          refine ⟨⟨idx, hidx_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hget⟩
          dsimp only; rw [hget, ite_eq_left hv.2]; rfl
      have ha_part : a t =
          (Finset.univ.filter fun v : Fin n ↦ v ∈ (P.stepCfg t).2.2 ∧
            isFirstVertexOdd P t v).card +
          (Finset.univ.filter fun v : Fin n ↦ v ∈ VB ∧ isFirstVertexOdd P t v).card +
          (if isFirstVertexOdd P t (P.stepCfg t).1 then 1 else 0) := by
        have hVA_sub : (P.stepCfg t).2.2 ⊆
            (P.boundary (finRotate (2 * q) t)).1 \ (P.boundary t).1 := by
          simp only [mem_kikuchiOddStepSet] at hcfg
          exact hcfg.2.2.1
        have hdisj1 : Disjoint
            (Finset.univ.filter fun v : Fin n ↦ v ∈ (P.stepCfg t).2.2 ∧ isFirstVertexOdd P t v)
            (Finset.univ.filter fun v : Fin n ↦ v ∈ VB ∧ isFirstVertexOdd P t v) := by
          rw [Finset.disjoint_left]; intro v hv1 hv2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv2).2.1).2
            (Finset.mem_filter.mp hv1).2.1
        have hdisj2 : Disjoint
            ((Finset.univ.filter fun v : Fin n ↦ v ∈ (P.stepCfg t).2.2 ∧ isFirstVertexOdd P t v) ∪
             (Finset.univ.filter fun v : Fin n ↦ v ∈ VB ∧ isFirstVertexOdd P t v))
            (Finset.univ.filter fun v : Fin n ↦ v = (P.stepCfg t).1 ∧
              isFirstVertexOdd P t v) := by
          rw [Finset.disjoint_left]; intro v hv1 hv2
          have hvw : v = (P.stepCfg t).1 := (Finset.mem_filter.mp hv2).2.1
          subst hvw
          simp only [mem_kikuchiOddStepSet, Finset.mem_union] at hcfg
          rcases Finset.mem_union.mp hv1 with h | h
          · exact hcfg.1 (Or.inr (Finset.mem_sdiff.mp (hVA_sub (Finset.mem_filter.mp h).2.1)).1)
          · exact hcfg.1 (Or.inr (Finset.mem_sdiff.mp
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).2.1).1).1)
        have hunion : (Finset.univ.filter fun v : Fin n ↦ isFirstVertexOdd P t v) =
            ((Finset.univ.filter fun v : Fin n ↦ v ∈ (P.stepCfg t).2.2 ∧ isFirstVertexOdd P t v) ∪
             (Finset.univ.filter fun v : Fin n ↦ v ∈ VB ∧ isFirstVertexOdd P t v)) ∪
            (Finset.univ.filter fun v : Fin n ↦ v = (P.stepCfg t).1 ∧
              isFirstVertexOdd P t v) := by
          ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hv
            rcases Finset.mem_insert.mp hv.2.1 with h | h
            · exact Or.inr ⟨h, hv⟩
            · by_cases hmem : v ∈ (P.stepCfg t).2.2
              · exact Or.inl (Or.inl ⟨hmem, hv⟩)
              · exact Or.inl (Or.inr ⟨Finset.mem_sdiff.mpr ⟨h, hmem⟩, hv⟩)
          · rintro ((⟨_, hv⟩ | ⟨_, hv⟩) | ⟨_, hv⟩) <;> exact hv
        have hcard_w : (Finset.univ.filter fun v : Fin n ↦
            v = (P.stepCfg t).1 ∧ isFirstVertexOdd P t v).card =
            if isFirstVertexOdd P t (P.stepCfg t).1 then 1 else 0 := by
          split_ifs with hw
          · have : (Finset.univ.filter fun v : Fin n ↦
                v = (P.stepCfg t).1 ∧ isFirstVertexOdd P t v) = {(P.stepCfg t).1} := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ hw⟩⟩
            rw [this, Finset.card_singleton]
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            rintro v _ ⟨rfl, h⟩; exact hw h
        dsimp only [a]
        rw [hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
          hcard_w]
      have ha_noA : oddSlotStatus P (t, false) ≠ .first →
          (Finset.univ.filter fun v : Fin n ↦
            v ∈ (P.stepCfg t).2.2 ∧ isFirstVertexOdd P t v).card = 0 := by
        intro hne; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro v _ ⟨hvA, hvf⟩
        exact hne ((odd_meta_appearance hr3 P t false (by
          simp [OddTraceWalk.edge_val_false, kikuchiOddEdge₁_eq_insert, hvA])).1 hvf)
      have ha_noB : oddSlotStatus P (t, true) ≠ .first →
          (Finset.univ.filter fun v : Fin n ↦ v ∈ VB ∧ isFirstVertexOdd P t v).card = 0 := by
        intro hne; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro v _ ⟨hvB, hvf⟩
        exact hne ((odd_meta_appearance hr3 P t true (by
          simp only [OddTraceWalk.edge_val_true, kikuchiOddEdge₂_eq_insert, Finset.mem_insert,
            Finset.mem_union]
          exact Or.inr (Or.inr hvB))).1 hvf)
      have ha_noW : (oddSlotStatus P (t, false) ≠ .first ∨ oddSlotStatus P (t, true) ≠ .first) →
          ¬ isFirstVertexOdd P t (P.stepCfg t).1 := by
        rintro (hne | hne) hwf
        · exact hne ((odd_meta_appearance hr3 P t false (by
            simp [OddTraceWalk.edge_val_false, kikuchiOddEdge₁_eq_insert])).1 hwf)
        · exact hne ((odd_meta_appearance hr3 P t true (by
            simp [OddTraceWalk.edge_val_true, kikuchiOddEdge₂_eq_insert])).1 hwf)
      have hb_zero : oddSlotStatus P (t, false) ≠ .last → oddSlotStatus P (t, true) ≠ .last →
          b t = 0 := by
        intro h1 h2; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ hvl
        rcases Finset.mem_insert.mp hvl.2.1 with rfl | hsd
        · exact h1 ((odd_meta_appearance hr3 P t false (by
            simp [OddTraceWalk.edge_val_false, kikuchiOddEdge₁_eq_insert])).2 hvl)
        · by_cases hmem : v ∈ (P.stepCfg t).2.1
          · exact h1 ((odd_meta_appearance hr3 P t false (by
              simp [OddTraceWalk.edge_val_false, kikuchiOddEdge₁_eq_insert, hmem])).2 hvl)
          · exact h2 ((odd_meta_appearance hr3 P t true (by
              simp only [OddTraceWalk.edge_val_true, kikuchiOddEdge₂_eq_insert, Finset.mem_insert,
                Finset.mem_union, Finset.mem_sdiff]
              exact Or.inr (Or.inl ⟨Finset.mem_sdiff.mp hsd, hmem⟩))).2 hvl)
      have hb_le_h_of_notA : oddSlotStatus P (t, false) ≠ .last → b t ≤ h := by
        intro h1
        have hsub : (Finset.univ.filter fun v : Fin n ↦ isLastVertexOdd P t v) ⊆
            ((P.boundary t).1 \ (P.boundary (finRotate (2 * q) t)).1) \ (P.stepCfg t).2.1 := by
          intro v hv
          have hvl := (Finset.mem_filter.mp hv).2
          rcases Finset.mem_insert.mp hvl.2.1 with rfl | hsd
          · exact (h1 ((odd_meta_appearance hr3 P t false (by
              simp [OddTraceWalk.edge_val_false, kikuchiOddEdge₁_eq_insert])).2 hvl)).elim
          · refine Finset.mem_sdiff.mpr ⟨hsd, fun hmem ↦ ?_⟩
            exact h1 ((odd_meta_appearance hr3 P t false (by
              simp [OddTraceWalk.edge_val_false, kikuchiOddEdge₁_eq_insert, hmem])).2 hvl)
        have hUB_c : (((P.boundary t).1 \ (P.boundary (finRotate (2 * q) t)).1) \
            (P.stepCfg t).2.1).card = h := by
          simp only [mem_kikuchiOddStepSet] at hcfg
          have hsd : ((P.boundary t).1 \ (P.boundary (finRotate (2 * q) t)).1).card = 2 * h := by
            have h1' := card_symmDiff_eq_two_mul_card_sdiff
              ((P.boundary t).2.trans (P.boundary (finRotate (2 * q) t)).2.symm)
            have h2' := (P.step_card t).2; omega
          rw [Finset.card_sdiff_of_subset hcfg.2.1.1, hsd, hcfg.2.1.2]; omega
        exact (Finset.card_le_card hsub).trans_eq hUB_c
      have hb_le_h_of_notB : oddSlotStatus P (t, true) ≠ .last → b t ≤ h := by
        intro h2
        have hsub : (Finset.univ.filter fun v : Fin n ↦ isLastVertexOdd P t v) ⊆
            (P.stepCfg t).2.1 := by
          intro v hv
          have hvl := (Finset.mem_filter.mp hv).2
          rcases Finset.mem_insert.mp hvl.2.1 with rfl | hsd
          · exact (h2 ((odd_meta_appearance hr3 P t true (by
              simp [OddTraceWalk.edge_val_true, kikuchiOddEdge₂_eq_insert])).2 hvl)).elim
          · by_contra hmem
            exact h2 ((odd_meta_appearance hr3 P t true (by
              simp only [OddTraceWalk.edge_val_true, kikuchiOddEdge₂_eq_insert, Finset.mem_insert,
                Finset.mem_union, Finset.mem_sdiff]
              exact Or.inr (Or.inl ⟨Finset.mem_sdiff.mp hsd, hmem⟩))).2 hvl)
        have hUA_c : (P.stepCfg t).2.1.card = h := by
          simp only [mem_kikuchiOddStepSet] at hcfg
          exact hcfg.2.1.2
        exact (Finset.card_le_card hsub).trans_eq hUA_c
      have hq4_sq : q4 * q4 = s := Real.mul_self_sqrt hs_pos.le
      have hq4_inv_sq : (q4⁻¹) ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt hs_pos.le]
      have hs_pow_2h : (s⁻¹) ^ h * (s⁻¹) ^ h = (s⁻¹) ^ (2 * h) := by rw [two_mul, pow_add]
      have hs_pow_2h' : s ^ h * s ^ h = s ^ (2 * h) := by rw [two_mul, pow_add]
      have hs_cancel : (s⁻¹) ^ h * s ^ h = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hs_pos.ne', one_pow]
      have hca : oddSlotStatus P (t, false) = .first ∨ oddSlotStatus P (t, false) = .middle ∨
          oddSlotStatus P (t, false) = .last := by cases oddSlotStatus P (t, false) <;> simp
      have hcb : oddSlotStatus P (t, true) = .first ∨ oddSlotStatus P (t, true) = .middle ∨
          oddSlotStatus P (t, true) = .last := by cases oddSlotStatus P (t, true) <;> simp
      rcases hca with h1a | h1a | h1a <;> rcases hcb with h1b | h1b | h1b
      · dsimp only [encodeOddSharp]; simp only [h1a, h1b]
        have hbt : b t = 0 := hb_zero (by simp [h1a]) (by simp [h1b])
        have hcntA := hcount_vec (P.stepCfg t).2.2 hVA_card
        have hcntB := hcount_vec VB hVB_card
        have hcw_eq : (if (if isFirstVertexOdd P t (P.stepCfg t).1
            then (Sum.inl (P.stepCfg t).1 : Fin n ⊕ Fin (2 * q * (2 * h + 1)))
            else if hlt : (oddDepartedList P t).idxOf (P.stepCfg t).1 < 2 * q * (2 * h + 1)
            then Sum.inr ⟨(oddDepartedList P t).idxOf (P.stepCfg t).1, hlt⟩
            else Sum.inr ⟨0, Nat.mul_pos (by omega) (by omega)⟩).isLeft
            then 1 else 0) = if isFirstVertexOdd P t (P.stepCfg t).1 then 1 else 0 := by
          split_ifs <;> simp_all
        simp only [h1a, h1b, sharpOddWeight_ff, hbt, isLLFull, reduceCtorEq, false_and, ↓reduceIte,
          pow_zero, mul_one, one_mul]
        dsimp only [VB, h] at hcntB hcw_eq ha_part ⊢
        rw [hcntA, hcntB, hcw_eq, ← ha_part]
        dsimp only [s, q4, sn] at hs_pow_2h hq4_sq ⊢
        rw [← hs_pow_2h]
        have hq4_mul : ∀ x y : ℝ,
            x * Real.sqrt (Real.sqrt (ℓ : ℝ)) * Real.sqrt (Real.sqrt (ℓ : ℝ)) * y =
            x * (Real.sqrt (Real.sqrt (ℓ : ℝ)) * Real.sqrt (Real.sqrt (ℓ : ℝ))) * y := by
          intros; ring
        rw [hq4_mul, hq4_sq]
        ring
      · dsimp only [encodeOddSharp]; simp only [h1a, h1b]
        have hbt : b t = 0 := hb_zero (by simp [h1a]) (by simp [h1b])
        have hat : a t = countNewOdd (mkOddVecCode hq P t (P.stepCfg t).2.2 hVA_card) := by
          rw [hcount_vec, ha_part, ha_noB (by simp [h1b]),
            ite_eq_right (ha_noW (Or.inr (by simp [h1b])))]
          omega
        simp only [h1a, h1b, sharpOddWeight_fh, hbt, hat, isLLFull, reduceCtorEq, false_and,
          ↓reduceIte, pow_zero, mul_one, one_mul]
        dsimp only [s, q4, sn]; ring
      · dsimp only [encodeOddSharp]; simp only [h1a, h1b]
        have hblt : b t < h + 1 := Nat.lt_succ_of_le (hb_le_h_of_notA (by simp [h1a]))
        have hat : a t = countNewOdd (mkOddVecCode hq P t (P.stepCfg t).2.2 hVA_card) := by
          rw [hcount_vec, ha_part, ha_noB (by simp [h1b]),
            ite_eq_right (ha_noW (Or.inr (by simp [h1b])))]
          omega
        dsimp only [b] at hblt
        rw [dite_eq_left hblt]
        simp only [h1a, h1b, sharpOddWeight_fl, hat, isLLFull, reduceCtorEq, false_and, ↓reduceIte,
          mul_one, one_mul, b]
        dsimp only [s, q4, sn] at hs_cancel ⊢
        rw [hs_cancel]; ring
      · dsimp only [encodeOddSharp]; simp only [h1a, h1b]
        have hbt : b t = 0 := hb_zero (by simp [h1a]) (by simp [h1b])
        have hat : a t = countNewOdd (mkOddVecCode hq P t VB hVB_card) := by
          rw [hcount_vec, ha_part, ha_noA (by simp [h1a]),
            ite_eq_right (ha_noW (Or.inl (by simp [h1a])))]
          omega
        simp only [h1a, h1b, sharpOddWeight_hf, hbt, hat, isLLFull, reduceCtorEq, false_and,
          ↓reduceIte, pow_zero, mul_one]
        dsimp only [s, q4, sn]; ring
      · dsimp only [encodeOddSharp]; simp only [h1a, h1b]
        have hat : a t = 0 := by
          rw [ha_part, ha_noA (by simp [h1a]), ha_noB (by simp [h1b]),
            ite_eq_right (ha_noW (Or.inl (by simp [h1a])))]
        have hbt : b t = 0 := hb_zero (by simp [h1a]) (by simp [h1b])
        simp only [h1a, h1b, sharpOddWeight_hh, hat, hbt, isLLFull, reduceCtorEq, false_and,
          ↓reduceIte, pow_zero, mul_one]
        ring
      · dsimp only [encodeOddSharp]; simp only [h1a, h1b]
        have hat : a t = 0 := by
          rw [ha_part, ha_noA (by simp [h1a]), ha_noB (by simp [h1b]),
            ite_eq_right (ha_noW (Or.inl (by simp [h1a])))]
        have hblt : b t < h + 1 := Nat.lt_succ_of_le (hb_le_h_of_notA (by simp [h1a]))
        dsimp only [b] at hblt
        rw [dite_eq_left hblt]
        simp only [h1a, h1b, sharpOddWeight_hl, hat, isLLFull, reduceCtorEq, false_and, ↓reduceIte,
          pow_zero, mul_one, b]
        dsimp only [s, q4, sn]
      · dsimp only [encodeOddSharp]; simp only [h1a, h1b]
        have hblt : b t < h + 1 := Nat.lt_succ_of_le (hb_le_h_of_notB (by simp [h1b]))
        have hat : a t = countNewOdd (mkOddVecCode hq P t VB hVB_card) := by
          rw [hcount_vec, ha_part, ha_noA (by simp [h1a]),
            ite_eq_right (ha_noW (Or.inl (by simp [h1a])))]
          omega
        dsimp only [b] at hblt
        rw [dite_eq_left hblt]
        simp only [h1a, h1b, sharpOddWeight_lf, hat, isLLFull, reduceCtorEq, true_and, false_and,
          ↓reduceIte, mul_one, one_mul, b]
        dsimp only [s, q4, sn, VB] at hs_cancel ⊢
        rw [hs_cancel]
        ring
      · dsimp only [encodeOddSharp]; simp only [h1a, h1b]
        have hat : a t = 0 := by
          rw [ha_part, ha_noA (by simp [h1a]), ha_noB (by simp [h1b]),
            ite_eq_right (ha_noW (Or.inl (by simp [h1a])))]
        have hblt : b t < h + 1 := Nat.lt_succ_of_le (hb_le_h_of_notB (by simp [h1b]))
        dsimp only [b] at hblt
        rw [dite_eq_left hblt]
        simp only [h1a, h1b, sharpOddWeight_lh, hat, isLLFull, reduceCtorEq, true_and, false_and,
          ↓reduceIte, pow_zero, mul_one, one_mul, b]
        dsimp only [s, q4, sn]
      · dsimp only [encodeOddSharp]; simp only [h1a, h1b]
        have hat : a t = 0 := by
          rw [ha_part, ha_noA (by simp [h1a]), ha_noB (by simp [h1b]),
            ite_eq_right (ha_noW (Or.inl (by simp [h1a])))]
        by_cases hfull : b t = 2 * h + 1
        · rw [dite_eq_left hfull]
          simp only [sharpOddWeight_llFull, h1a, h1b, hat, isLLFull, hfull, reduceCtorEq, true_and,
            ↓reduceIte, pow_zero, mul_one, one_mul]
          dsimp only [s, q4, sn] at hq4_inv_sq hs_pow_2h' ⊢
          rw [hq4_inv_sq, ← hs_pow_2h']; ring
        · rw [dite_eq_right hfull]
          simp only [sharpOddWeight_llPartial, h1a, h1b, hat, isLLFull, hfull, reduceCtorEq,
            and_false, ↓reduceIte, pow_zero, mul_one, one_mul]
          dsimp only [s, q4, sn] at hs_pow_2h' ⊢
          rw [← hs_pow_2h']
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    have hFL := oddTraceWalk_card_first_eq_card_last P
    have hab := sum_firstVertexOdd_eq_sum_lastVertexOdd hq P
    have hsplit_card : ∀ st : EdgeAppearance,
        (Finset.univ.filter fun p : Fin (2 * q) × Bool ↦ oddSlotStatus P p = st).card =
          (Finset.univ.filter fun t : Fin (2 * q) ↦ oddSlotStatus P (t, false) = st).card +
          (Finset.univ.filter fun t : Fin (2 * q) ↦ oddSlotStatus P (t, true) = st).card := by
      intro st
      have := Finset.sum_boole (R := ℕ) (s := Finset.univ)
        (p := fun p : Fin (2 * q) × Bool ↦ oddSlotStatus P p = st)
      simp only [Nat.cast_id] at this
      rw [← this, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_bool]
      have h0 := Finset.sum_boole (R := ℕ) (s := Finset.univ)
        (p := fun t : Fin (2 * q) ↦ oddSlotStatus P (t, false) = st)
      have h1 := Finset.sum_boole (R := ℕ) (s := Finset.univ)
        (p := fun t : Fin (2 * q) ↦ oddSlotStatus P (t, true) = st)
      simp only [Nat.cast_id] at h0 h1
      rw [h0, h1, add_comm]
    have hF_split := hsplit_card .first
    have hL_split := hsplit_card .last
    have hM_split : (8 * (q : ℝ)) ^
          (Finset.univ.filter fun p : Fin (2 * q) × Bool ↦ oddSlotStatus P p = .middle).card =
        (8 * (q : ℝ)) ^ (Finset.univ.filter fun t : Fin (2 * q) ↦
          oddSlotStatus P (t, false) = .middle).card *
        (8 * (q : ℝ)) ^ (Finset.univ.filter fun t : Fin (2 * q) ↦
          oddSlotStatus P (t, true) = .middle).card := by
      rw [hsplit_card .middle, pow_add]
    have hLL_le : 2 * (Finset.univ.filter isLLFull).card ≤
        (Finset.univ.filter fun t : Fin (2 * q) ↦ oddSlotStatus P (t, false) = .first).card +
        (Finset.univ.filter fun t : Fin (2 * q) ↦ oddSlotStatus P (t, true) = .first).card := by
      rw [← hF_split, hFL, hL_split]
      have h1 : (Finset.univ.filter isLLFull).card ≤
          (Finset.univ.filter fun t : Fin (2 * q) ↦ oddSlotStatus P (t, false) = .last).card :=
        Finset.card_le_card fun t ht ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩
      have h2 : (Finset.univ.filter isLLFull).card ≤
          (Finset.univ.filter fun t : Fin (2 * q) ↦ oddSlotStatus P (t, true) = .last).card :=
        Finset.card_le_card fun t ht ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2.1⟩
      omega
    have hc1 : (((s⁻¹) ^ h) ^ (Finset.univ.filter fun t ↦ oddSlotStatus P (t, false) =
      .first).card *
          ((s⁻¹) ^ h) ^ (Finset.univ.filter fun t ↦ oddSlotStatus P (t, true) = .first).card) *
        ((s ^ h) ^ (Finset.univ.filter fun t ↦ oddSlotStatus P (t, false) = .last).card *
          (s ^ h) ^ (Finset.univ.filter fun t ↦ oddSlotStatus P (t, true) = .last).card) = 1 := by
      rw [← pow_add, ← pow_add, ← hF_split, ← hL_split, hFL, ← mul_pow, ← mul_pow,
        inv_mul_cancel₀ hs_pos.ne', one_pow, one_pow]
    have hc2 : (sn⁻¹) ^ (∑ t : Fin (2 * q), a t) * sn ^ (∑ t : Fin (2 * q), b t) = 1 := by
      rw [← hab, ← mul_pow, inv_mul_cancel₀ hsn_pos.ne', one_pow]
    have hc3 : (1 : ℝ) ≤ (q4 ^ (Finset.univ.filter fun t ↦ oddSlotStatus P (t, false) =
      .first).card *
          q4 ^ (Finset.univ.filter fun t ↦ oddSlotStatus P (t, true) = .first).card) *
        ((q4⁻¹) ^ 2) ^ (Finset.univ.filter isLLFull).card := by
      rw [← pow_add, ← pow_mul]
      have hsplit_q4 : q4 ^ ((Finset.univ.filter fun t ↦ oddSlotStatus P (t, false) =
        .first).card +
            (Finset.univ.filter fun t ↦ oddSlotStatus P (t, true) = .first).card) =
          q4 ^ ((Finset.univ.filter fun t ↦ oddSlotStatus P (t, false) = .first).card +
            (Finset.univ.filter fun t ↦ oddSlotStatus P (t, true) = .first).card -
            2 * (Finset.univ.filter isLLFull).card) *
          q4 ^ (2 * (Finset.univ.filter isLLFull).card) := by
        rw [← pow_add, Nat.sub_add_cancel hLL_le]
      rw [hsplit_q4, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq4_pos.ne', one_pow, mul_one]
      exact one_le_pow₀ hq4_ge1
    rw [hM_split]
    set Mprod := (8 * (q : ℝ)) ^
        (Finset.univ.filter fun t : Fin (2 * q) ↦ oddSlotStatus P (t, false) = .middle).card *
      (8 * (q : ℝ)) ^
        (Finset.univ.filter fun t : Fin (2 * q) ↦ oddSlotStatus P (t, true) = .middle).card
    have hM_nn : 0 ≤ Mprod := by positivity
    calc Mprod = Mprod * 1 * 1 * 1 := by ring
      _ ≤ Mprod * 1 *
          ((q4 ^ (Finset.univ.filter fun t ↦ oddSlotStatus P (t, false) = .first).card *
            q4 ^ (Finset.univ.filter fun t ↦ oddSlotStatus P (t, true) = .first).card) *
          ((q4⁻¹) ^ 2) ^ (Finset.univ.filter isLLFull).card) * 1 := by gcongr
      _ = Mprod *
          ((((s⁻¹) ^ h) ^ (Finset.univ.filter fun t ↦ oddSlotStatus P (t, false) = .first).card *
            ((s⁻¹) ^ h) ^ (Finset.univ.filter fun t ↦ oddSlotStatus P (t, true) = .first).card) *
          ((s ^ h) ^ (Finset.univ.filter fun t ↦ oddSlotStatus P (t, false) = .last).card *
            (s ^ h) ^ (Finset.univ.filter fun t ↦ oddSlotStatus P (t, true) = .last).card)) *
          ((q4 ^ (Finset.univ.filter fun t ↦ oddSlotStatus P (t, false) = .first).card *
            q4 ^ (Finset.univ.filter fun t ↦ oddSlotStatus P (t, true) = .first).card) *
          ((q4⁻¹) ^ 2) ^ (Finset.univ.filter isLLFull).card) *
          ((sn⁻¹) ^ (∑ t : Fin (2 * q), a t) * sn ^ (∑ t : Fin (2 * q), b t)) := by rw [hc1, hc2]
      _ = _ := by dsimp only [Mprod]; ring
  exact hval_le.trans hweight_ge

/-- **Sharp Odd-`r` Expected Trace-Moment Bound** (`assignmentscheme.tex:598-610`):
for any odd `r ≥ 3`, `ℓ ≥ 1`, `n ≥ 1`, `q ≥ 1` with `16 * r^2 * q^2 ≤ √n`, and any symmetric
product measure `Measure.pi μ` whose odd moments vanish and even moments satisfy
`0 ≤ E[g^t] ≤ (2t)^{t/2}`,
`E[Tr(M_ℓ(G)^{2q})] ≤ choose n ℓ · ((2^r + 4 · 2^{(r-1)/2} + r + 4) · (√(n · ℓ))^r)^{2q}`. -/
theorem odd_sharp_trace_moment_bound {n r ℓ q : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hqr : 16 * (r : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ))
    {μ : SubsetIdx n r → Measure ℝ} [∀ e, IsProbabilityMeasure (μ e)]
    (hodd : ∀ e k, ∫ y : ℝ, y ^ (2 * k + 1) ∂(μ e) = 0)
    (hmom2 : ∀ e, ∫ y : ℝ, y ^ 2 ∂(μ e) ≤ 1)
    (hmom : ∀ e (t : ℕ), Even t → 0 ≤ ∫ y : ℝ, y ^ t ∂(μ e) ∧
      ∫ y : ℝ, y ^ t ∂(μ e) ≤ ((2 * t : ℝ)) ^ ((t : ℝ) / 2))
    (hint : ∀ e m, m ≤ 4 * q → Integrable (fun y : ℝ ↦ y ^ m) (μ e)) :
    (∫ G : SymTensor n r, (kikuchiMatrixOdd n r ℓ G ^ (2 * q)).trace ∂(Measure.pi μ)) ≤
      (n.choose ℓ : ℝ) *
        (((2 ^ r + 4 * 2 ^ (r / 2) + r + 4 : ℕ) : ℝ) *
          (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r) ^ (2 * q) := by
  classical
  let h := r / 2
  have hh : 1 ≤ h := by omega
  have hr_eq : 2 * h + 1 = r := by rcases hr with ⟨k, rfl⟩; omega
  have hqr' : 16 * ((2 * h + 1 : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) := by
    rwa [hr_eq]
  rw [integral_trace_pow_kikuchiOdd_eq_sum_walks hq hodd hint]
  have hinj := encodeOddSharp_injective (n := n) (ℓ := ℓ) hr hr3 hq
  have hdom : ∀ P : OddTraceWalk n r ℓ q,
      (∏ e : SubsetIdx n r, ∫ y : ℝ, y ^ P.edgeMul e ∂(μ e)) ≤
        ∏ t : Fin (2 * q), sharpOddWeight ((encodeOddSharp hr hr3 hq P).2 t) :=
    encodeOddSharp_dom hr hr3 hℓ hn hq hmom2 hmom
  have hψ_nn : ∀ d : SharpOddCode n h ℓ q, 0 ≤ sharpOddWeight d := sharpOddWeight_nonneg
  calc ∑ P : OddTraceWalk n r ℓ q,
        ∏ e : SubsetIdx n r, ∫ y : ℝ, y ^ P.edgeMul e ∂(μ e)
      ≤ ∑ P : OddTraceWalk n r ℓ q,
        ∏ t : Fin (2 * q), sharpOddWeight ((encodeOddSharp hr hr3 hq P).2 t) :=
        Finset.sum_le_sum fun P _ ↦ hdom P
    _ ≤ ∑ x : SubsetIdx n ℓ × (Fin (2 * q) → SharpOddCode n h ℓ q),
        ∏ t : Fin (2 * q), sharpOddWeight (x.2 t) := by
        rw [← Finset.sum_image (f := fun x ↦ ∏ t : Fin (2 * q), sharpOddWeight (x.2 t))
          (g := encodeOddSharp hr hr3 hq) (fun _ _ _ _ h ↦ hinj h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ ↦ Finset.prod_nonneg fun t _ ↦ hψ_nn _)
    _ = (n.choose ℓ : ℝ) * (∑ d : SharpOddCode n h ℓ q, sharpOddWeight d) ^ (2 * q) := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, card_subsetIdx, nsmul_eq_mul,
          ← Fintype.prod_sum, Finset.prod_const, Fintype.card_fin]
    _ ≤ (n.choose ℓ : ℝ) *
        (((2 ^ r + 4 * 2 ^ (r / 2) + r + 4 : ℕ) : ℝ) *
          (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r) ^ (2 * q) := by
        gcongr
        · exact Finset.sum_nonneg fun d _ ↦ hψ_nn d
        · have hstep := sharpOddWeight_sum_le (n := n) (h := h) (ℓ := ℓ) (q := q)
            hh hℓ hn hq hqr'
          simpa [hr_eq, h] using hstep

end SharpOddTraceBound

end Papers.arxiv_2510_03061
