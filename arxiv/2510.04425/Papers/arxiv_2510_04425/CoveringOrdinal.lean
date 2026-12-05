module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Ankang Sun, Zunyu Wang, Yu Zhou,
   "Bin Packing and Covering: Pushing the Frontier on the Maximin Share Fairness",
   arXiv:2510.04425, https://arxiv.org/abs/2510.04425. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04425.CoveringOrdinalBase
public import Papers.arxiv_2510_04425.CoveringOrdinalWeight

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Threshold Weight Theorem and Theorem 2 (`3 / 4`-OMMS for Bin Covering)

This module completes Section 4 (`sec::goods`) of Bo Li, Ankang Sun, Zunyu Wang, and Yu Zhou,
*Bin Packing and Covering: Pushing the Frontier on the Maximin Share Fairness* (`arXiv:2510.04425`).

## Main results

* `exists_threshold_weight_le_four_thirds_coverVal`: for any finite set `A` of items with sizes in
  `(0, 1]`, there exists a threshold `t* ∈ (0, 1 / 3]` and a valid unit bin covering of `k` bins
  from `A` with `∑ e ∈ A, weightFn t* (s e) ≤ (4 / 3) * k + 4 / 3`.
* `exists_three_quarters_coveringOMMS`: Theorem 2 (`thm:cover:ordinal`, `main.tex:564-567`),
  showing every bin covering instance admits a `(3 / 4, 7 / 4)`-OMMS allocation via Round-Robin
  on IDO instances and Lemma 1 (`exists_coveringOMMS_of_ido`).
-/

public section

namespace Papers.arxiv_2510_04425

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Residual Combination Helper and Threshold Weight Theorem -/

section ThresholdWalk

/-- Combines the covered `Core` with a `K`-free residual `u0Set ∪ m0Set ∪ L_rem` when
`W_t(m0Set ∪ L_rem) ≤ 4 / 3` and either `m0Set` is nonempty or `W_t(L_rem) ≤ 2 / 3`. -/
private theorem combine_residual_no_K {m : ℕ} {s : Fin m → ℝ}
    {A Core u0Set m0Set L_rem : Finset (Fin m)} {t : ℝ} (ht : 0 < t) (ht3 : t ≤ 1 / 3)
    {k_core : ℕ}
    (hdisj_CR : Disjoint Core (u0Set ∪ m0Set ∪ L_rem))
    (hunion_CR : Core ∪ (u0Set ∪ m0Set ∪ L_rem) = A)
    (hdisj_um : Disjoint u0Set m0Set) (hdisj_uL : Disjoint u0Set L_rem)
    (hdisj_mL : Disjoint m0Set L_rem)
    (hcore_cov : CanCover 1 s Core k_core)
    (hcore_w : ∑ e ∈ Core, weightFn t (s e) ≤ (4 / 3 : ℝ) * (k_core : ℝ))
    (hu0_card : u0Set.card ≤ 1)
    (hu0_bd : ∀ e ∈ u0Set, 1 / 2 < s e ∧ s e ≤ 1 - t)
    (hm0_card : m0Set.card ≤ 1)
    (hm0_bd : ∀ e ∈ m0Set, (1 - t) / 2 ≤ s e ∧ s e ≤ 1 / 2)
    (hL_bd : ∀ e ∈ L_rem, 0 < s e ∧ s e ≤ t)
    (hmL_w : ∑ e ∈ m0Set ∪ L_rem, weightFn t (s e) ≤ 4 / 3)
    (hm0_or_L : m0Set.Nonempty ∨ ∑ e ∈ L_rem, weightFn t (s e) ≤ 2 / 3) :
    ∃ k : ℕ, CanCover 1 s A k ∧
      ∑ e ∈ A, weightFn t (s e) ≤ (4 / 3 : ℝ) * (k : ℝ) + 4 / 3 := by
  have hu0_w : ∑ e ∈ u0Set, weightFn t (s e) ≤ 2 / 3 := by
    by_cases h0 : u0Set.card = 0
    · rw [Finset.card_eq_zero.1 h0, Finset.sum_empty]; norm_num
    · obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.1 (by omega : u0Set.card = 1)
      rw [hu₀, Finset.sum_singleton]
      exact weightFn_le_two_thirds ht ht3 (hu0_bd u₀ (by rw [hu₀]; simp)).2
  have hdisj_u_mL : Disjoint u0Set (m0Set ∪ L_rem) :=
    Finset.disjoint_union_right.2 ⟨hdisj_um, hdisj_uL⟩
  have hsum_A : ∑ e ∈ A, weightFn t (s e) =
      ∑ e ∈ Core, weightFn t (s e) + ∑ e ∈ u0Set, weightFn t (s e) +
      ∑ e ∈ m0Set ∪ L_rem, weightFn t (s e) := by
    rw [← hunion_CR, Finset.sum_union hdisj_CR, Finset.union_assoc, Finset.sum_union hdisj_u_mL]
    ring
  by_cases h0 : u0Set.card = 0
  · refine ⟨k_core, hcore_cov.mono_set (hunion_CR ▸ Finset.subset_union_left), ?_⟩
    rw [hsum_A, Finset.card_eq_zero.1 h0, Finset.sum_empty]; linarith
  · obtain ⟨u₀, hu₀Eq⟩ := Finset.card_eq_one.1 (by omega : u0Set.card = 1)
    by_cases hcover_rem : 1 ≤ ∑ e ∈ u0Set ∪ m0Set ∪ L_rem, s e
    · have hcov1 : CanCover 1 s (u0Set ∪ m0Set ∪ L_rem) 1 :=
        ⟨fun _ => u0Set ∪ m0Set ∪ L_rem, fun _ => Finset.Subset.rfl,
          fun a b hab => (hab (Subsingleton.elim a b)).elim, fun _ => hcover_rem⟩
      refine ⟨k_core + 1, hunion_CR ▸ canCover_union_add hdisj_CR hcore_cov hcov1, ?_⟩
      rw [hsum_A]; push_cast; linarith
    · refine ⟨k_core, hcore_cov.mono_set (hunion_CR ▸ Finset.subset_union_left), ?_⟩
      have hL_w : ∑ e ∈ L_rem, weightFn t (s e) = (∑ e ∈ L_rem, s e) / (3 * t) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun e he => weightFn_of_le_t (hL_bd e he).2
      have hsum_rem : ∑ e ∈ u0Set ∪ m0Set ∪ L_rem, s e =
          s u₀ + ∑ e ∈ m0Set, s e + ∑ e ∈ L_rem, s e := by
        rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨hdisj_uL, hdisj_mL⟩),
          Finset.sum_union hdisj_um, hu₀Eq, Finset.sum_singleton]
      have h3t : 0 < 3 * t := by linarith
      by_cases hm0 : m0Set.card = 0
      · have hm0E : m0Set = ∅ := Finset.card_eq_zero.1 hm0
        rcases hm0_or_L with hne | hL_le23
        · exact (Finset.not_nonempty_empty (hm0E ▸ hne)).elim
        · rw [hsum_A, hm0E, Finset.empty_union]; linarith
      · obtain ⟨m₀, hm₀Eq⟩ := Finset.card_eq_one.1 (by omega : m0Set.card = 1)
        have hm0_in := hm0_bd m₀ (by rw [hm₀Eq]; simp)
        have hu0_in := hu0_bd u₀ (by rw [hu₀Eq]; simp)
        rw [hm₀Eq, Finset.sum_singleton] at hsum_rem
        rw [hm₀Eq] at hcover_rem
        have hL_nn : 0 ≤ ∑ e ∈ L_rem, s e := Finset.sum_nonneg fun e he => (hL_bd e he).1.le
        have hu0_mid : s u₀ ≤ (1 + t) / 2 := by linarith
        have hwu0 : weightFn t (s u₀) = 1 / 2 + (s u₀ - 1 / 2) / (3 * t) :=
          weightFn_of_M ht ht3 (by linarith) hu0_mid
        have hwm0 : weightFn t (s m₀) = 1 / 2 + (s m₀ - 1 / 2) / (3 * t) :=
          weightFn_of_M ht ht3 hm0_in.1 (by linarith)
        have hsum_umL : ∑ e ∈ u0Set, weightFn t (s e) + ∑ e ∈ m0Set ∪ L_rem, weightFn t (s e) =
            1 + (s u₀ + s m₀ + ∑ e ∈ L_rem, s e - 1) / (3 * t) := by
          rw [hu₀Eq, Finset.sum_singleton, Finset.sum_union hdisj_mL, hm₀Eq, Finset.sum_singleton,
            hwu0, hwm0, hL_w]
          field_simp; ring
        have hneg : (s u₀ + s m₀ + ∑ e ∈ L_rem, s e - 1) / (3 * t) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) h3t.le
        rw [hsum_A]
        linarith

/-- Discrete intermediate value step: if `P 0` holds and `¬ P r`, there is a step `j < r` where
`P j` holds and `¬ P (j + 1)`. -/
private theorem exists_transition_step {P : ℕ → Prop} {r : ℕ} (h0 : P 0) (hr : ¬ P r) :
    ∃ j < r, P j ∧ ¬ P (j + 1) := by
  classical
  induction r with
  | zero => exact (hr h0).elim
  | succ r ih =>
    by_cases hPr : P r
    · exact ⟨r, Nat.lt_succ_self r, hPr, hr⟩
    · obtain ⟨j, hj, hPj, hnot⟩ := ih hPr
      exact ⟨j, Nat.lt_succ_of_lt hj, hPj, hnot⟩

/-- **Threshold Weight Theorem**: for any finite set `A` of items with sizes in `(0, 1]`, there
exists `t* ∈ (0, 1 / 3]` and a valid bin covering of `k` unit bins from `A` such that
`∑ e ∈ A, weightFn t* (s e) ≤ (4 / 3) * k + 4 / 3`. -/
theorem exists_threshold_weight_le_four_thirds_coverVal {m : ℕ} {s : Fin m → ℝ}
    (hs_pos : ∀ e, 0 < s e) (hs_le : ∀ e, s e ≤ 1) (A : Finset (Fin m)) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 3 ∧
      ∃ k : ℕ, CanCover 1 s A k ∧
        ∑ e ∈ A, weightFn t (s e) ≤ (4 / 3 : ℝ) * (k : ℝ) + 4 / 3 := by
  classical
  let isMove : Fin m → Prop := fun e =>
    (2 / 3 ≤ s e ∧ s e < 1) ∨ (1 / 3 < s e ∧ s e < 1 / 2) ∨ s e ≤ 1 / 3
  let critTime : Fin m → ℝ := fun e =>
    if 2 / 3 ≤ s e ∧ s e < 1 then 1 - s e
    else if 1 / 3 < s e ∧ s e < 1 / 2 then 1 - 2 * s e
    else s e
  let movSet : Finset (Fin m) := A.filter fun e => isMove e
  let eMov := movSet.equivFin
  let πMov := Tuple.sort (fun k : Fin movSet.card => critTime (eMov.symm k).1)
  let movList : List (Fin m) := List.ofFn fun k : Fin movSet.card => (eMov.symm (πMov k)).1
  have hmov_len : movList.length = movSet.card := by simp [movList]
  have hmov_mem : ∀ e, e ∈ movList ↔ e ∈ movSet := fun e => by
    simp only [movList, List.mem_ofFn]
    exact ⟨fun ⟨k, hk⟩ => hk ▸ (eMov.symm _).2,
      fun he => ⟨πMov.symm (eMov ⟨e, he⟩), by simp⟩⟩
  have hmov_nodup : movList.Nodup := by
    simp only [movList, List.nodup_ofFn]
    intro a b hEq
    exact πMov.injective (eMov.symm.injective (Subtype.ext hEq))
  have hmov_sorted : movList.Pairwise fun a b => critTime a ≤ critTime b := by
    simp only [movList, List.pairwise_ofFn]
    intro a b hab
    exact Tuple.monotone_sort (fun k : Fin movSet.card => critTime (eMov.symm k).1) hab.le
  let doneSet (j : ℕ) : Finset (Fin m) := (movList.take j).toFinset
  let state (j : ℕ) : FivePart m := {
    U := A.filter fun e => (1 / 2 < s e ∧ s e < 2 / 3) ∨
      (2 / 3 ≤ s e ∧ s e < 1 ∧ e ∉ doneSet j)
    H := A.filter fun e => s e = 1 ∨ (2 / 3 ≤ s e ∧ s e < 1 ∧ e ∈ doneSet j)
    M := A.filter fun e => s e = 1 / 2 ∨ (1 / 3 < s e ∧ s e < 1 / 2 ∧ e ∈ doneSet j)
    K := A.filter fun e => ((1 / 3 < s e ∧ s e < 1 / 2) ∨ s e ≤ 1 / 3) ∧ e ∉ doneSet j
    L := A.filter fun e => s e ≤ 1 / 3 ∧ e ∈ doneSet j
  }
  have hcrit_bounds : ∀ e ∈ movSet, 0 < critTime e ∧ critTime e ≤ 1 / 3 := by
    intro e he
    have hm : isMove e := (Finset.mem_filter.1 he).2
    have hpos := hs_pos e
    unfold critTime
    split_ifs with h1 h2
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · rcases hm with h1' | h2' | h3'
      · exact (h1 h1').elim
      · exact (h2 h2').elim
      · exact ⟨hpos, h3'⟩
  -- Validity of `state j` at any separating threshold `t ∈ (0, 1 / 3]`.
  have hvalid : ∀ (j : ℕ) (t : ℝ), 0 < t → t ≤ 1 / 3 →
      (∀ e ∈ doneSet j, critTime e ≤ t) →
      (∀ e ∈ movSet, e ∉ doneSet j → t ≤ critTime e) →
      (state j).Valid s A t := by
    intro j t ht ht3 hle hge
    have hdisj : ∀ (p q : Fin m → Prop) [DecidablePred p] [DecidablePred q],
        (∀ e ∈ A, ¬ (p e ∧ q e)) → Disjoint (A.filter p) (A.filter q) := fun p q _ _ h =>
      Finset.disjoint_left.2 fun e h1 h2 =>
        h e (Finset.mem_filter.1 h1).1 ⟨(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine hdisj _ _ fun e _ h => ?_
      rcases h with ⟨h1 | ⟨_, _, h1⟩, h2 | ⟨_, _, h2⟩⟩
      · linarith
      · linarith
      · linarith
      · exact h1 h2
    · refine hdisj _ _ fun e _ h => ?_
      rcases h with ⟨h1 | h1, h2 | h2⟩ <;> linarith
    · refine hdisj _ _ fun e _ h => ?_
      rcases h with ⟨h1 | h1, ⟨h2 | h2, _⟩⟩ <;> linarith
    · refine hdisj _ _ fun e _ h => ?_
      rcases h with ⟨h1 | h1, ⟨h2, _⟩⟩ <;> linarith
    · refine hdisj _ _ fun e _ h => ?_
      rcases h with ⟨h1 | h1, h2 | h2⟩ <;> linarith
    · refine hdisj _ _ fun e _ h => ?_
      rcases h with ⟨h1 | h1, ⟨h2 | h2, _⟩⟩ <;> linarith
    · refine hdisj _ _ fun e _ h => ?_
      rcases h with ⟨h1 | h1, ⟨h2, _⟩⟩ <;> linarith
    · refine hdisj _ _ fun e _ h => ?_
      rcases h with ⟨h1 | ⟨_, _, h1⟩, ⟨h2 | h2, hnot⟩⟩
      · linarith
      · linarith
      · exact hnot h1
      · linarith
    · refine hdisj _ _ fun e _ h => ?_
      rcases h with ⟨h1 | h1, ⟨h2, _⟩⟩ <;> linarith
    · refine hdisj _ _ fun e _ h => ?_
      exact h.1.2 h.2.2
    · ext e
      simp only [state, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((((h | h) | h) | h) | h) <;> exact h.1
      · intro heA
        have hs1 := hs_le e
        by_cases h1 : s e = 1
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨heA, Or.inl h1⟩)))
        · by_cases h23 : 2 / 3 ≤ s e
          · by_cases hd : e ∈ doneSet j
            · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨heA, Or.inr ⟨h23, lt_of_le_of_ne hs1 h1, hd⟩⟩)))
            · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨heA, Or.inr ⟨h23, lt_of_le_of_ne hs1 h1, hd⟩⟩)))
          · by_cases h12 : 1 / 2 < s e
            · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨heA, Or.inl ⟨h12, not_le.1 h23⟩⟩)))
            · by_cases heq12 : s e = 1 / 2
              · exact Or.inl (Or.inl (Or.inr ⟨heA, Or.inl heq12⟩))
              · by_cases h13 : 1 / 3 < s e
                · by_cases hd : e ∈ doneSet j
                  · exact Or.inl (Or.inl (Or.inr ⟨heA, Or.inr ⟨h13,
                    lt_of_le_of_ne (not_lt.1 h12) heq12, hd⟩⟩))
                  · exact Or.inl (Or.inr ⟨heA, Or.inl ⟨h13, lt_of_le_of_ne (not_lt.1 h12) heq12⟩,
                    hd⟩)
                · by_cases hd : e ∈ doneSet j
                  · exact Or.inr ⟨heA, not_lt.1 h13, hd⟩
                  · exact Or.inl (Or.inr ⟨heA, Or.inr (not_lt.1 h13), hd⟩)
    · intro e he
      obtain ⟨heA, hU⟩ := Finset.mem_filter.1 he
      rcases hU with ⟨h1, h2⟩ | ⟨h1, h2, hnot⟩
      · exact ⟨h1, by linarith⟩
      · have hmem : e ∈ movSet := Finset.mem_filter.2 ⟨heA, Or.inl ⟨h1, h2⟩⟩
        have hct := hge e hmem hnot
        have hct_eq : critTime e = 1 - s e := ite_eq_left ⟨h1, h2⟩
        rw [hct_eq] at hct
        exact ⟨by linarith, by linarith⟩
    · intro e he
      obtain ⟨_, hH⟩ := Finset.mem_filter.1 he
      rcases hH with h1 | ⟨h1, h2, hd⟩
      · exact ⟨by linarith, by linarith⟩
      · have hct := hle e hd
        have hct_eq : critTime e = 1 - s e := ite_eq_left ⟨h1, h2⟩
        rw [hct_eq] at hct
        exact ⟨by linarith, h2.le⟩
    · intro e he
      obtain ⟨_, hM⟩ := Finset.mem_filter.1 he
      rcases hM with h1 | ⟨h1, h2, hd⟩
      · exact ⟨by linarith, by linarith⟩
      · have hct := hle e hd
        have hct_eq : critTime e = 1 - 2 * s e := by
          unfold critTime
          rw [ite_eq_right (by intro h; linarith), ite_eq_left ⟨h1, h2⟩]
        rw [hct_eq] at hct
        exact ⟨by linarith, h2.le⟩
    · intro e he
      obtain ⟨heA, hK, hnot⟩ := Finset.mem_filter.1 he
      rcases hK with ⟨h1, h2⟩ | h1
      · have hmem : e ∈ movSet := Finset.mem_filter.2 ⟨heA, Or.inr (Or.inl ⟨h1, h2⟩)⟩
        have hct := hge e hmem hnot
        have hct_eq : critTime e = 1 - 2 * s e := by
          unfold critTime
          rw [ite_eq_right (by intro h; linarith), ite_eq_left ⟨h1, h2⟩]
        rw [hct_eq] at hct
        exact ⟨by linarith, by linarith⟩
      · have hmem : e ∈ movSet := Finset.mem_filter.2 ⟨heA, Or.inr (Or.inr h1)⟩
        have hct := hge e hmem hnot
        have hct_eq : critTime e = s e := by
          unfold critTime
          rw [ite_eq_right (by intro h; linarith), ite_eq_right (by intro h; linarith)]
        rw [hct_eq] at hct
        exact ⟨hct, by linarith⟩
    · intro e he
      obtain ⟨_, h1, hd⟩ := Finset.mem_filter.1 he
      have hct := hle e hd
      have hct_eq : critTime e = s e := by
        unfold critTime
        rw [ite_eq_right (by intro h; linarith), ite_eq_right (by intro h; linarith)]
      rw [hct_eq] at hct
      exact ⟨hs_pos e, hct⟩
  -- Helper predicate: `Cov j` means `state j` has `DeficitsCovered`.
  let Cov (j : ℕ) : Prop :=
    DeficitsCovered s (hmDeficits s (state j).H (state j).M) (state j).K.card (state j).L
  -- At `j = 0`, `doneSet 0 = ∅`, so every bin of `hmBins` has exact sum `1` and `hmDeficits = []`.
  have hCov0 : Cov 0 := by
    have hdone0 : doneSet 0 = ∅ := by simp [doneSet]
    have hH0 : ∀ h ∈ (state 0).H, s h = 1 := by
      intro h hh
      rcases (Finset.mem_filter.1 hh).2 with h1 | ⟨_, _, hd⟩
      · exact h1
      · rw [hdone0] at hd; simp at hd
    have hM0 : ∀ y ∈ (state 0).M, s y = 1 / 2 := by
      intro y hy
      rcases (Finset.mem_filter.1 hy).2 with h1 | ⟨_, _, hd⟩
      · exact h1
      · rw [hdone0] at hd; simp at hd
    have hdef_nil : hmDeficits s (state 0).H (state 0).M = [] :=
      hmDeficits_eq_nil_of_eq_one_half hH0 hM0
    unfold Cov
    rw [hdef_nil]
    refine ⟨∅, by simp, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  -- Split on whether `Cov movList.length` holds!
  by_cases hCovEnd : Cov movList.length
  · -- **Case A**: `state r` at `t = 1 / 3` (`K = ∅`, `W_{1/3} = id`) is covered!
    have hdoneEnd : doneSet movList.length = movSet := by
      ext e
      simp [doneSet, hmov_mem]
    have hvalEnd : (state movList.length).Valid s A (1 / 3) := by
      refine hvalid movList.length (1 / 3) (by norm_num) le_rfl ?_ ?_
      · intro e he; rw [hdoneEnd] at he; exact (hcrit_bounds e he).2
      · intro e he hnot; rw [hdoneEnd] at hnot; exact (hnot he).elim
    have hKend : (state movList.length).K = ∅ := by
      ext e
      simp only [state, hdoneEnd, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro heA hK hnot
      refine hnot (Finset.mem_filter.2 ⟨heA, ?_⟩)
      rcases hK with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    obtain ⟨k_core, Core, K_rem, L_rem, hdisj_CR, hunion_CR, hKrem_sub, hLrem_sub, _,
      hcore_cov, hcore_w, _, _, _⟩ := extract_covered_core (by norm_num) le_rfl hvalEnd hCovEnd
    have hKrem_e : K_rem = ∅ := Finset.subset_empty.1 (hKend ▸ hKrem_sub)
    let u0Set : Finset (Fin m) := (tailOpt (descSort s (state movList.length).U)).elim ∅ ({·})
    let m0Set : Finset (Fin m) := (tailOpt (descSort s (state movList.length).M)).elim ∅ ({·})
    let Q := u0Set ∪ m0Set
    have hu0_sub : u0Set ⊆ (state movList.length).U := by
      intro e he; unfold u0Set at he
      cases hu : tailOpt (descSort s (state movList.length).U) with
      | none => rw [hu] at he; simp at he
      | some u =>
        rw [hu] at he; rw [Finset.mem_singleton.1 he]
        exact (mem_descSort _ _ u).1 (tailOpt_mem_of_some hu)
    have hm0_sub : m0Set ⊆ (state movList.length).M := by
      intro e he; unfold m0Set at he
      cases hm : tailOpt (descSort s (state movList.length).M) with
      | none => rw [hm] at he; simp at he
      | some u =>
        rw [hm] at he; rw [Finset.mem_singleton.1 he]
        exact (mem_descSort _ _ u).1 (tailOpt_mem_of_some hm)
    have hdisj_QL : Disjoint Q L_rem :=
      Finset.disjoint_union_left.2
        ⟨hvalEnd.2.2.2.1.mono hu0_sub hLrem_sub, hvalEnd.2.2.2.2.2.2.2.2.1.mono hm0_sub hLrem_sub⟩
    have hdisj_um : Disjoint u0Set m0Set := hvalEnd.2.1.mono hu0_sub hm0_sub
    have hQ_le : ∑ e ∈ Q, s e ≤ 4 / 3 := by
      rw [Finset.sum_union hdisj_um]
      have hu_le : ∑ e ∈ u0Set, s e ≤ 2 / 3 := by
        unfold u0Set
        cases hu : tailOpt (descSort s (state movList.length).U) with
        | none => simp; norm_num
        | some u =>
          simp only [Option.elim_some, Finset.sum_singleton]
          have := hvalEnd.2.2.2.2.2.2.2.2.2.2.2.1 u
            ((mem_descSort _ _ u).1 (tailOpt_mem_of_some hu))
          linarith
      have hm_le : ∑ e ∈ m0Set, s e ≤ 1 / 2 := by
        unfold m0Set
        cases hm : tailOpt (descSort s (state movList.length).M) with
        | none => simp
        | some u =>
          simp only [Option.elim_some, Finset.sum_singleton]
          exact (hvalEnd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u
            ((mem_descSort _ _ u).1 (tailOpt_mem_of_some hm))).2
      linarith
    have hL_le : ∀ e ∈ L_rem, s e ≤ 1 / 3 := fun e he =>
      (hvalEnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 e (hLrem_sub he)).2
    obtain ⟨k_rem, hrem_cov, hrem_sum⟩ := greedy_pack_at_one_third hs_pos hdisj_QL hQ_le hL_le
    have hRem_eq : u0Set ∪ m0Set ∪ K_rem ∪ L_rem = Q ∪ L_rem := by simp [Q, hKrem_e]
    rw [hRem_eq] at hdisj_CR hunion_CR
    refine ⟨1 / 3, by norm_num, le_rfl, k_core + k_rem,
      hunion_CR ▸ canCover_union_add hdisj_CR hcore_cov hrem_cov, ?_⟩
    rw [← hunion_CR, Finset.sum_union hdisj_CR]
    have hW_rem : ∑ e ∈ Q ∪ L_rem, weightFn (1 / 3) (s e) = ∑ e ∈ Q ∪ L_rem, s e :=
      Finset.sum_congr rfl fun e _ => weightFn_one_third (s e)
    rw [hW_rem]; push_cast; linarith
  · -- **Case B**: find the first failing move `j < movList.length` (`Cov j ∧ ¬ Cov (j + 1)`).
    obtain ⟨j, hjlt, hCovj, hnotCovj1⟩ := exists_transition_step hCov0 hCovEnd
    let x : Fin m := movList[j]
    have hx_mov : x ∈ movSet := (hmov_mem x).1 (List.getElem_mem hjlt)
    have hxA : x ∈ A := (Finset.mem_filter.1 hx_mov).1
    have hx_not_done : x ∉ doneSet j := by
      intro hmem
      have htake : x ∈ movList.take j := List.mem_toFinset.1 hmem
      obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem htake
      rw [List.length_take] at hi
      have hi_lt : i < j := lt_of_lt_of_le hi (Nat.min_le_left _ _)
      rw [List.getElem_take] at hEq
      have hnd := List.pairwise_iff_getElem.1 hmov_nodup i j (lt_trans hi_lt hjlt) hjlt hi_lt
      exact hnd hEq
    have hdone_succ : doneSet (j + 1) = insert x (doneSet j) := by
      ext e
      simp only [doneSet, List.mem_toFinset, Finset.mem_insert]
      rw [List.take_succ_eq_append_getElem hjlt, List.mem_append, List.mem_singleton, or_comm]
    let tStar : ℝ := critTime x
    have htStar : 0 < tStar := (hcrit_bounds x hx_mov).1
    have htStar3 : tStar ≤ 1 / 3 := (hcrit_bounds x hx_mov).2
    have hdone_le : ∀ e ∈ doneSet j, critTime e ≤ tStar := by
      intro e he
      have htake : e ∈ movList.take j := List.mem_toFinset.1 he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem htake
      rw [List.length_take] at hi
      have hi_lt : i < j := lt_of_lt_of_le hi (Nat.min_le_left _ _)
      rw [List.getElem_take]
      exact (List.pairwise_iff_getElem.1 hmov_sorted) i j (lt_trans hi_lt hjlt) hjlt hi_lt
    have hrem_ge : ∀ e ∈ movSet, e ∉ doneSet j → tStar ≤ critTime e := by
      intro e he hnot
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hmov_mem e).2 he)
      have hij : j ≤ i := by
        by_contra hlt
        have hlt' : i < j := Nat.lt_of_not_ge hlt
        apply hnot
        refine List.mem_toFinset.2 ?_
        have hlen : i < (movList.take j).length := by rw [List.length_take]; omega
        have hget : (movList.take j)[i]'hlen = movList[i] := List.getElem_take
        rw [← hget]
        exact List.getElem_mem hlen
      rcases eq_or_lt_of_le hij with rfl | hgt
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.1 hmov_sorted) j i hjlt hi hgt
    have hvalj : (state j).Valid s A tStar := hvalid j tStar htStar htStar3 hdone_le hrem_ge
    obtain ⟨k_core, Core, K_rem, L_rem, hdisj_CR, hunion_CR, hKrem_sub, hLrem_sub, hKrem_card,
      hcore_cov, hcore_w, hext1, hext2, hext3⟩ := extract_covered_core htStar htStar3 hvalj hCovj
    let u0Set : Finset (Fin m) := (tailOpt (descSort s (state j).U)).elim ∅ ({·})
    let m0Set : Finset (Fin m) := (tailOpt (descSort s (state j).M)).elim ∅ ({·})
    have hu0_card : u0Set.card ≤ 1 := by
      unfold u0Set; cases tailOpt (descSort s (state j).U) <;> simp
    have hm0_card : m0Set.card ≤ 1 := by
      unfold m0Set; cases tailOpt (descSort s (state j).M) <;> simp
    have hu0_sub : u0Set ⊆ (state j).U := by
      intro e he; unfold u0Set at he
      cases hu : tailOpt (descSort s (state j).U) with
      | none => rw [hu] at he; simp at he
      | some u =>
        rw [hu] at he; rw [Finset.mem_singleton.1 he]
        exact (mem_descSort _ _ u).1 (tailOpt_mem_of_some hu)
    have hm0_sub : m0Set ⊆ (state j).M := by
      intro e he; unfold m0Set at he
      cases hm : tailOpt (descSort s (state j).M) with
      | none => rw [hm] at he; simp at he
      | some u =>
        rw [hm] at he; rw [Finset.mem_singleton.1 he]
        exact (mem_descSort _ _ u).1 (tailOpt_mem_of_some hm)
    have hdisj_um : Disjoint u0Set m0Set := hvalj.2.1.mono hu0_sub hm0_sub
    have hdisj_uL : Disjoint u0Set L_rem := hvalj.2.2.2.1.mono hu0_sub hLrem_sub
    have hdisj_mL : Disjoint m0Set L_rem := hvalj.2.2.2.2.2.2.2.2.1.mono hm0_sub hLrem_sub
    have hu0_bd : ∀ e ∈ u0Set, 1 / 2 < s e ∧ s e ≤ 1 - tStar := fun e he =>
      hvalj.2.2.2.2.2.2.2.2.2.2.2.1 e (hu0_sub he)
    have hm0_bd : ∀ e ∈ m0Set, (1 - tStar) / 2 ≤ s e ∧ s e ≤ 1 / 2 := fun e he =>
      hvalj.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e (hm0_sub he)
    have hL_bd : ∀ e ∈ L_rem, 0 < s e ∧ s e ≤ tStar := fun e he =>
      hvalj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 e (hLrem_sub he)
    have hLrem_w_eq : ∑ e ∈ L_rem, weightFn tStar (s e) = (∑ e ∈ L_rem, s e) / (3 * tStar) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun e he => weightFn_of_le_t (hL_bd e he).2
    have h3t : 0 < 3 * tStar := by linarith
    -- Helper: if `k ≥ ds.length`, then `DeficitsCovered s ds k L` always holds trivially!
    have hcov_of_ge : ∀ (ds' : List ℝ) (k' : ℕ) (L' : Finset (Fin m)),
        ds'.length ≤ k' → DeficitsCovered s ds' k' L' := fun ds' k' L' hle =>
      ⟨Finset.univ, by simp [Nat.min_eq_right hle], fun _ => ∅,
        fun _ h => (h (Finset.mem_univ _)).elim, fun _ _ => rfl,
        fun _ _ _ => Finset.disjoint_empty_left _, fun _ h => (h (Finset.mem_univ _)).elim⟩
    -- Now split on the three move types of `x ∈ movSet`!
    rcases (Finset.mem_filter.1 hx_mov).2 with ⟨hx23, hxlt1⟩ | ⟨hx13, hxlt12⟩ | hxle13
    · -- **Move 1 (`U → H`)**: `2 / 3 ≤ s x < 1`, `tStar = 1 - s x`, `s x = 1 - tStar`.
      have htStar_eq : tStar = 1 - s x := ite_eq_left ⟨hx23, hxlt1⟩
      have hH_succ : (state (j + 1)).H = insert x (state j).H := by
        ext e
        simp only [state, hdone_succ, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨heA, h1 | ⟨h2, h3, rfl | hd⟩⟩
          · exact Or.inr ⟨heA, Or.inl h1⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨heA, Or.inr ⟨h2, h3, hd⟩⟩
        · rintro (rfl | ⟨heA, h1 | ⟨h2, h3, hd⟩⟩)
          · exact ⟨hxA, Or.inr ⟨hx23, hxlt1, Or.inl rfl⟩⟩
          · exact ⟨heA, Or.inl h1⟩
          · exact ⟨heA, Or.inr ⟨h2, h3, Or.inr hd⟩⟩
      have hM_succ : (state (j + 1)).M = (state j).M := by
        ext e; simp only [state, hdone_succ, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨heA, h1 | ⟨h2, h3, rfl | hd⟩⟩
          · exact ⟨heA, Or.inl h1⟩
          · linarith
          · exact ⟨heA, Or.inr ⟨h2, h3, hd⟩⟩
        · rintro ⟨heA, h1 | ⟨h2, h3, hd⟩⟩
          · exact ⟨heA, Or.inl h1⟩
          · exact ⟨heA, Or.inr ⟨h2, h3, Or.inr hd⟩⟩
      have hK_succ : (state (j + 1)).K = (state j).K := by
        ext e; simp only [state, hdone_succ, Finset.mem_filter, Finset.mem_insert, not_or]
        constructor
        · rintro ⟨heA, hK, _, hnot⟩; exact ⟨heA, hK, hnot⟩
        · rintro ⟨heA, hK, hnot⟩
          refine ⟨heA, hK, fun hEq => ?_, hnot⟩
          subst hEq; rcases hK with ⟨_, _⟩ | _ <;> linarith
      have hL_succ : (state (j + 1)).L = (state j).L := by
        ext e; simp only [state, hdone_succ, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨heA, hle, rfl | hd⟩
          · linarith
          · exact ⟨heA, hle, hd⟩
        · rintro ⟨heA, hle, hd⟩; exact ⟨heA, hle, Or.inr hd⟩
      have hx_notH : x ∉ (state j).H := by
        intro hxH; rcases (Finset.mem_filter.1 hxH).2 with h1 | ⟨_, _, hd⟩
        · linarith
        · exact hx_not_done hd
      have hminH : ∀ h ∈ (state j).H, s x ≤ s h := fun h hh => by
        have := (hvalj.2.2.2.2.2.2.2.2.2.2.2.2.1 h hh).1; linarith
      have hperm := hmDeficits_move_U_to_H (M := (state j).M) hx_notH hminH hxlt1
      have hnot_app : ¬ DeficitsCovered s (hmDeficits s (state j).H (state j).M ++ [tStar])
          (state j).K.card (state j).L := by
        intro hcov
        apply hnotCovj1
        unfold Cov
        rw [hH_succ, hM_succ, hK_succ, hL_succ]
        exact deficitsCovered_of_perm hperm.symm (by simpa [htStar_eq] using hcov)
      have hLrem_lt : ∑ e ∈ L_rem, s e < tStar := by
        by_contra hge
        exact hnot_app (hext1 tStar (not_lt.1 hge))
      have hKle : (state j).K.card ≤ (hmDeficits s (state j).H (state j).M).length := by
        by_contra hgt
        exact hnot_app (hcov_of_ge _ _ _ (by simp; omega))
      have hKrem_e : K_rem = ∅ := Finset.card_eq_zero.1 (by rw [hKrem_card]; omega)
      have hLrem_w_lt : ∑ e ∈ L_rem, weightFn tStar (s e) < 1 / 3 := by
        rw [hLrem_w_eq]
        calc (∑ e ∈ L_rem, s e) / (3 * tStar) < tStar / (3 * tStar) :=
              div_lt_div_of_pos_right hLrem_lt h3t
          _ = 1 / 3 := by field_simp
      have hm0_w : ∑ e ∈ m0Set, weightFn tStar (s e) ≤ 1 / 2 := by
        unfold m0Set
        cases hm : tailOpt (descSort s (state j).M) with
        | none => simp
        | some u =>
          simp only [Option.elim_some, Finset.sum_singleton]
          have h12 : weightFn tStar (1 / 2) = 1 / 2 := by
            rw [weightFn_of_M htStar htStar3 (by linarith) (by linarith)]; simp
          rw [← h12]
          exact weightFn_mono htStar htStar3
            (hm0_bd u (by unfold m0Set; rw [hm]; simp)).2
      have hmL_w : ∑ e ∈ m0Set ∪ L_rem, weightFn tStar (s e) ≤ 4 / 3 := by
        rw [Finset.sum_union hdisj_mL]; linarith
      rw [hKrem_e, Finset.union_empty] at hdisj_CR hunion_CR
      exact ⟨tStar, htStar, htStar3, combine_residual_no_K htStar htStar3 hdisj_CR hunion_CR
        hdisj_um hdisj_uL hdisj_mL hcore_cov hcore_w hu0_card hu0_bd hm0_card hm0_bd hL_bd
        hmL_w (Or.inr (by linarith))⟩
    · -- **Move 2 (`K → M`)**: `1 / 3 < s x < 1 / 2`, `tStar = 1 - 2 * s x`.
      have htStar_eq : tStar = 1 - 2 * s x := by
        unfold tStar critTime
        rw [ite_eq_right (by intro h; linarith), ite_eq_left ⟨hx13, hxlt12⟩]
      have hx_inK : x ∈ (state j).K :=
        Finset.mem_filter.2 ⟨hxA, Or.inl ⟨hx13, hxlt12⟩, hx_not_done⟩
      have hH_succ : (state (j + 1)).H = (state j).H := by
        ext e; simp only [state, hdone_succ, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨heA, h1 | ⟨h2, h3, rfl | hd⟩⟩
          · exact ⟨heA, Or.inl h1⟩
          · linarith
          · exact ⟨heA, Or.inr ⟨h2, h3, hd⟩⟩
        · rintro ⟨heA, h1 | ⟨h2, h3, hd⟩⟩
          · exact ⟨heA, Or.inl h1⟩
          · exact ⟨heA, Or.inr ⟨h2, h3, Or.inr hd⟩⟩
      have hM_succ : (state (j + 1)).M = insert x (state j).M := by
        ext e; simp only [state, hdone_succ, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨heA, h1 | ⟨h2, h3, rfl | hd⟩⟩
          · exact Or.inr ⟨heA, Or.inl h1⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨heA, Or.inr ⟨h2, h3, hd⟩⟩
        · rintro (rfl | ⟨heA, h1 | ⟨h2, h3, hd⟩⟩)
          · exact ⟨hxA, Or.inr ⟨hx13, hxlt12, Or.inl rfl⟩⟩
          · exact ⟨heA, Or.inl h1⟩
          · exact ⟨heA, Or.inr ⟨h2, h3, Or.inr hd⟩⟩
      have hK_succ : (state (j + 1)).K = (state j).K.erase x := by
        ext e; simp only [state, hdone_succ, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_insert, not_or]
        constructor
        · rintro ⟨heA, hK, hne, hnot⟩; exact ⟨hne, heA, hK, hnot⟩
        · rintro ⟨hne, heA, hK, hnot⟩; exact ⟨heA, hK, hne, hnot⟩
      have hL_succ : (state (j + 1)).L = (state j).L := by
        ext e; simp only [state, hdone_succ, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨heA, hle, rfl | hd⟩
          · linarith
          · exact ⟨heA, hle, hd⟩
        · rintro ⟨heA, hle, hd⟩; exact ⟨heA, hle, Or.inr hd⟩
      have hKcard_succ : (state (j + 1)).K.card = (state j).K.card - 1 :=
        hK_succ ▸ Finset.card_erase_of_mem hx_inK
      have hKpos : 1 ≤ (state j).K.card := Finset.card_pos.2 ⟨x, hx_inK⟩
      have hx_notM : x ∉ (state j).M := by
        intro hxM; rcases (Finset.mem_filter.1 hxM).2 with h1 | ⟨_, _, hd⟩
        · linarith
        · exact hx_not_done hd
      have hminM : ∀ y ∈ (state j).M, s x ≤ s y := fun y hy => by
        have := (hvalj.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y hy).1; linarith
      by_cases hMeven : (state j).M.card % 2 = 0
      · -- **Move 2a (`|M|` even)**: deficits unchanged, `K` shrinks by 1, `m0Set = ∅`.
        have hdef_eq := hmDeficits_move_K_to_M_even (H := (state j).H) hx_notM hminM hMeven
        have hnot_cov : ¬ DeficitsCovered s (hmDeficits s (state j).H (state j).M)
            ((state j).K.card - 1) (state j).L := by
          intro hcov
          apply hnotCovj1
          unfold Cov
          rw [hH_succ, hM_succ, hKcard_succ, hL_succ, hdef_eq]
          exact hcov
        have hKle : (state j).K.card ≤ (hmDeficits s (state j).H (state j).M).length := by
          by_contra hgt
          exact hnot_cov (hcov_of_ge _ _ _ (by omega))
        have hKrem_e : K_rem = ∅ := Finset.card_eq_zero.1 (by rw [hKrem_card]; omega)
        have hLrem_lt : ∑ e ∈ L_rem, s e < tStar := by
          by_contra hge
          exact hnot_cov (hext2 hKle hKpos (not_lt.1 hge))
        have hLrem_w_lt : ∑ e ∈ L_rem, weightFn tStar (s e) < 1 / 3 := by
          rw [hLrem_w_eq]
          calc (∑ e ∈ L_rem, s e) / (3 * tStar) < tStar / (3 * tStar) :=
                div_lt_div_of_pos_right hLrem_lt h3t
            _ = 1 / 3 := by field_simp
        have hm0_e : m0Set = ∅ := by
          unfold m0Set
          rw [tailOpt_eq_none_of_even _ (by rw [descSort_length]; exact hMeven)]; rfl
        have hmL_w : ∑ e ∈ m0Set ∪ L_rem, weightFn tStar (s e) ≤ 4 / 3 := by
          rw [hm0_e, Finset.empty_union]; linarith
        rw [hKrem_e, Finset.union_empty] at hdisj_CR hunion_CR
        exact ⟨tStar, htStar, htStar3, combine_residual_no_K htStar htStar3 hdisj_CR hunion_CR
          hdisj_um hdisj_uL hdisj_mL hcore_cov hcore_w hu0_card hu0_bd hm0_card hm0_bd hL_bd
          hmL_w (Or.inr (by linarith))⟩
      · -- **Move 2b (`|M|` odd)**: `m₀` pairs with `x`, appending deficit `δ₂ = 1 - (s m₀ + s x)`.
        have hModd : (state j).M.card % 2 = 1 := by omega
        obtain ⟨m₀, hm₀_tail, _⟩ := pairList_append_singleton_of_odd (descSort s (state j).M) x
          (by rw [descSort_length]; exact hModd)
        have hm0_eq : m0Set = {m₀} := by unfold m0Set; rw [hm₀_tail]; rfl
        have hm0_inM : m₀ ∈ (state j).M := (mem_descSort _ _ m₀).1 (tailOpt_mem_of_some hm₀_tail)
        have hm0_s := hvalj.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m₀ hm0_inM
        have hlt1 : s m₀ + s x < 1 := by linarith
        let δ₂ : ℝ := 1 - (s m₀ + s x)
        have hδ₂_pos : 0 < δ₂ := by dsimp [δ₂]; linarith
        have hdef_eq := hmDeficits_move_K_to_M_odd (H :=
          (state j).H) hx_notM hminM hm₀_tail hModd hlt1
        have hnot_cov : ¬ DeficitsCovered s (hmDeficits s (state j).H (state j).M ++ [δ₂])
            ((state j).K.card - 1) (state j).L := by
          intro hcov
          apply hnotCovj1
          unfold Cov
          rw [hH_succ, hM_succ, hKcard_succ, hL_succ, hdef_eq]
          exact hcov
        have hwm0 : weightFn tStar (s m₀) = 2 / 3 - δ₂ / (3 * tStar) := by
          rw [weightFn_of_M htStar htStar3 hm0_s.1 (by linarith)]
          dsimp [δ₂]; rw [htStar_eq]
          have hne : (1 : ℝ) - 2 * s x ≠ 0 := by linarith
          field_simp; ring
        have hKle1 : (state j).K.card ≤ (hmDeficits s (state j).H (state j).M).length + 1 := by
          by_contra hgt
          exact hnot_cov (hcov_of_ge _ _ _ (by simp; omega))
        by_cases hKeq : (state j).K.card = (hmDeficits s (state j).H (state j).M).length + 1
        · -- **Subcase 2b-i (`|K_rem| = 1`)**: `W(m₀) + W(k₀) + W(L_rem) < 1`.
          have hKrem_one : K_rem.card = 1 := by rw [hKrem_card, hKeq]; omega
          obtain ⟨k₀, hk₀Eq⟩ := Finset.card_eq_one.1 hKrem_one
          have hk₀_inK : k₀ ∈ (state j).K := hKrem_sub (by rw [hk₀Eq]; simp)
          have hk₀_s := hvalj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k₀ hk₀_inK
          have hwk0 : weightFn tStar (s k₀) = 1 / 3 := weightFn_of_K htStar hk₀_s.1 hk₀_s.2
          have hLrem_lt : ∑ e ∈ L_rem, s e < δ₂ := by
            by_contra hge
            apply hnot_cov
            -- `K.card - 1 = ds.length`, cover `0..ds.length-1` by `K` and last deficit `δ₂` by
            -- `L_rem ⊆ L`.
            let ds := hmDeficits s (state j).H (state j).M
            have hds_eq : ds.length = (hmDeficits s (state j).H (state j).M).length := rfl
            let Kidx' : Finset (Fin (ds ++ [δ₂]).length) :=
              Finset.univ.filter fun i => i.val < ds.length
            let f' : Fin (ds ++ [δ₂]).length → Finset (Fin m) := fun i =>
              if i.val < ds.length then ∅ else L_rem
            refine ⟨Kidx', ?_, f', ?_, ?_, ?_, ?_⟩
            · have hcard : Kidx'.card = ds.length := by
                have hbij : Kidx'.card = (Finset.range ds.length).card := by
                  refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
                  · intro i hi; exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
                  · intro a _ b _ h; exact Fin.ext h
                  · intro v hv
                    have hv' := Finset.mem_range.1 hv
                    exact ⟨⟨v, by simp; omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv'⟩, rfl⟩
                rw [hbij, Finset.card_range]
              rw [hcard, hKeq]; simp [hds_eq]
            · intro i _; simp only [f']; split_ifs
              · exact Finset.empty_subset _
              · exact hLrem_sub
            · intro i hi; simp only [f', ite_eq_left (Finset.mem_filter.1 hi).2]
            · intro a b hab
              simp only [f']
              split_ifs with ha hb
              · exact Finset.disjoint_empty_left _
              · exact Finset.disjoint_empty_left _
              · exact Finset.disjoint_empty_right _
              · have hal := a.isLt; have hbl := b.isLt; simp at hal hbl
                exact (hab (Fin.ext (by omega))).elim
            · intro i hi
              have hnotlt : ¬ (i.val < ds.length) := fun h =>
                hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
              simp only [f', ite_eq_right hnotlt]
              have hil := i.isLt; simp at hil
              have hieq : i.val = ds.length := by omega
              have hget : (ds ++ [δ₂])[i] = δ₂ := by simp [hieq]
              rw [hget]; exact not_lt.1 hge
          have hLrem_w_lt : ∑ e ∈ L_rem, weightFn tStar (s e) < δ₂ / (3 * tStar) := by
            rw [hLrem_w_eq]; exact div_lt_div_of_pos_right hLrem_lt h3t
          have hdisj_mk : Disjoint m0Set K_rem := hvalj.2.2.2.2.2.2.2.1.mono hm0_sub hKrem_sub
          have hdisj_kL : Disjoint K_rem L_rem :=
            hvalj.2.2.2.2.2.2.2.2.2.1.mono hKrem_sub hLrem_sub
          have hdisj_uk : Disjoint u0Set K_rem := hvalj.2.2.1.mono hu0_sub hKrem_sub
          have hRem_w : ∑ e ∈ u0Set ∪ m0Set ∪ K_rem ∪ L_rem, weightFn tStar (s e) =
              ∑ e ∈ u0Set, weightFn tStar (s e) + weightFn tStar (s m₀) +
              weightFn tStar (s k₀) + ∑ e ∈ L_rem, weightFn tStar (s e) := by
            rw [Finset.sum_union (Finset.disjoint_union_left.2
                  ⟨Finset.disjoint_union_left.2 ⟨hdisj_uL, hdisj_mL⟩, hdisj_kL⟩),
              Finset.sum_union (Finset.disjoint_union_left.2 ⟨hdisj_uk, hdisj_mk⟩),
              Finset.sum_union hdisj_um, hm0_eq, hk₀Eq, Finset.sum_singleton, Finset.sum_singleton]
          refine ⟨tStar, htStar, htStar3, ?_⟩
          by_cases hu0 : u0Set.card = 0
          · refine ⟨k_core, hcore_cov.mono_set (hunion_CR ▸ Finset.subset_union_left), ?_⟩
            rw [← hunion_CR, Finset.sum_union hdisj_CR, hRem_w, Finset.card_eq_zero.1 hu0,
              Finset.sum_empty]
            linarith
          · obtain ⟨u₀, hu₀Eq⟩ := Finset.card_eq_one.1 (by omega : u0Set.card = 1)
            have hu₀_s := hu0_bd u₀ (by rw [hu₀Eq]; simp)
            have hwu0 : weightFn tStar (s u₀) ≤ 2 / 3 :=
              weightFn_le_two_thirds htStar htStar3 hu₀_s.2
            have hRem_ge1 : 1 ≤ ∑ e ∈ u0Set ∪ m0Set ∪ K_rem ∪ L_rem, s e := by
              rw [Finset.sum_union (Finset.disjoint_union_left.2
                    ⟨Finset.disjoint_union_left.2 ⟨hdisj_uL, hdisj_mL⟩, hdisj_kL⟩),
                Finset.sum_union (Finset.disjoint_union_left.2 ⟨hdisj_uk, hdisj_mk⟩),
                Finset.sum_union hdisj_um, hu₀Eq, hm0_eq, hk₀Eq,
                Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
              have hLnn : 0 ≤ ∑ e ∈ L_rem, s e := Finset.sum_nonneg fun e he => (hL_bd e he).1.le
              linarith [hu₀_s.1, hm0_s.1, hk₀_s.1]
            have hcov1 : CanCover 1 s (u0Set ∪ m0Set ∪ K_rem ∪ L_rem) 1 :=
              ⟨fun _ => u0Set ∪ m0Set ∪ K_rem ∪ L_rem, fun _ => Finset.Subset.rfl,
                fun a b hab => (hab (Subsingleton.elim a b)).elim, fun _ => hRem_ge1⟩
            refine ⟨k_core + 1, hunion_CR ▸ canCover_union_add hdisj_CR hcore_cov hcov1, ?_⟩
            rw [← hunion_CR, Finset.sum_union hdisj_CR, hRem_w, hu₀Eq, Finset.sum_singleton]
            push_cast; linarith
        · -- **Subcase 2b-ii (`|K_rem| = 0`)**: `s(L_rem) < 2 * tStar + δ₂`, cancelling `δ₂`!
          have hKle : (state j).K.card ≤ (hmDeficits s (state j).H (state j).M).length := by omega
          have hKrem_e : K_rem = ∅ := Finset.card_eq_zero.1 (by rw [hKrem_card]; omega)
          have hLrem_lt : ∑ e ∈ L_rem, s e < 2 * tStar + δ₂ := by
            by_cases hlt_t : ∑ e ∈ L_rem, s e < tStar
            · linarith
            · obtain ⟨L₁, hL₁sub, hL₁ge, hL₁lt⟩ := exists_minimal_cover_subset htStar
                (fun e he => (hL_bd e he).1) (fun e he => (hL_bd e he).2) (not_lt.1 hlt_t)
              have hL₂lt : ∑ e ∈ L_rem \ L₁, s e < δ₂ := by
                by_contra hge
                exact hnot_cov (hext3 δ₂ ⟨L₁, hL₁sub, hL₁ge, not_lt.1 hge⟩ hKle hKpos)
              have hsplit : ∑ e ∈ L₁, s e + ∑ e ∈ L_rem \ L₁, s e = ∑ e ∈ L_rem, s e := by
                rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hL₁sub]
              linarith
          have hLrem_w_lt : ∑ e ∈ L_rem, weightFn tStar (s e) < 2 / 3 + δ₂ / (3 * tStar) := by
            rw [hLrem_w_eq]
            calc (∑ e ∈ L_rem, s e) / (3 * tStar) < (2 * tStar + δ₂) / (3 * tStar) :=
                  div_lt_div_of_pos_right hLrem_lt h3t
              _ = 2 / 3 + δ₂ / (3 * tStar) := by field_simp
          have hmL_w : ∑ e ∈ m0Set ∪ L_rem, weightFn tStar (s e) ≤ 4 / 3 := by
            rw [Finset.sum_union hdisj_mL, hm0_eq, Finset.sum_singleton, hwm0]
            linarith
          rw [hKrem_e, Finset.union_empty] at hdisj_CR hunion_CR
          exact ⟨tStar, htStar, htStar3, combine_residual_no_K htStar htStar3 hdisj_CR hunion_CR
            hdisj_um hdisj_uL hdisj_mL hcore_cov hcore_w hu0_card hu0_bd hm0_card hm0_bd hL_bd
            hmL_w (Or.inl ⟨m₀, by change m₀ ∈ m0Set; rw [hm0_eq]; simp⟩)⟩
    · -- **Move 3 (`K → L`)**: `s x ≤ 1 / 3`, `tStar = s x`; impossible since `Cov j → Cov (j + 1)`!
      exfalso
      have htStar_eq : tStar = s x := by
        unfold tStar critTime
        rw [ite_eq_right (by intro h; linarith), ite_eq_right (by intro h; linarith)]
      have hx_inK : x ∈ (state j).K :=
        Finset.mem_filter.2 ⟨hxA, Or.inr hxle13, hx_not_done⟩
      have hx_notL : x ∉ (state j).L := fun h => hx_not_done (Finset.mem_filter.1 h).2.2
      have hH_succ : (state (j + 1)).H = (state j).H := by
        ext e; simp only [state, hdone_succ, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨heA, h1 | ⟨h2, h3, rfl | hd⟩⟩
          · exact ⟨heA, Or.inl h1⟩
          · linarith
          · exact ⟨heA, Or.inr ⟨h2, h3, hd⟩⟩
        · rintro ⟨heA, h1 | ⟨h2, h3, hd⟩⟩
          · exact ⟨heA, Or.inl h1⟩
          · exact ⟨heA, Or.inr ⟨h2, h3, Or.inr hd⟩⟩
      have hM_succ : (state (j + 1)).M = (state j).M := by
        ext e; simp only [state, hdone_succ, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨heA, h1 | ⟨h2, h3, rfl | hd⟩⟩
          · exact ⟨heA, Or.inl h1⟩
          · linarith
          · exact ⟨heA, Or.inr ⟨h2, h3, hd⟩⟩
        · rintro ⟨heA, h1 | ⟨h2, h3, hd⟩⟩
          · exact ⟨heA, Or.inl h1⟩
          · exact ⟨heA, Or.inr ⟨h2, h3, Or.inr hd⟩⟩
      have hK_succ : (state (j + 1)).K = (state j).K.erase x := by
        ext e; simp only [state, hdone_succ, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_insert, not_or]
        constructor
        · rintro ⟨heA, hK, hne, hnot⟩; exact ⟨hne, heA, hK, hnot⟩
        · rintro ⟨hne, heA, hK, hnot⟩; exact ⟨heA, hK, hne, hnot⟩
      have hL_succ : (state (j + 1)).L = insert x (state j).L := by
        ext e; simp only [state, hdone_succ, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨heA, hle, rfl | hd⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨heA, hle, hd⟩
        · rintro (rfl | ⟨heA, hle, hd⟩)
          · exact ⟨hxA, hxle13, Or.inl rfl⟩
          · exact ⟨heA, hle, Or.inr hd⟩
      have hKcard_succ : (state (j + 1)).K.card = (state j).K.card - 1 :=
        hK_succ ▸ Finset.card_erase_of_mem hx_inK
      apply hnotCovj1
      unfold Cov
      rw [hH_succ, hM_succ, hKcard_succ, hL_succ]
      let ds := hmDeficits s (state j).H (state j).M
      have hds_eq : ds.length = (hmDeficits s (state j).H (state j).M).length := rfl
      by_cases hKgt : ds.length < (state j).K.card
      · exact hcov_of_ge ds ((state j).K.card - 1) (insert x (state j).L) (by omega)
      · -- Drop one `i₀ ∈ Kidx` and cover `ds[i₀] ≤ tStar = s x` using `{x}`!
        obtain ⟨Kidx, hKcard, f, hfsub, hfempty, hfdisj, hfcov⟩ := hCovj
        have hKpos : 1 ≤ (state j).K.card := Finset.card_pos.2 ⟨x, hx_inK⟩
        have hKidx_ne : Kidx.Nonempty := Finset.card_pos.1 (by rw [hKcard]; omega)
        obtain ⟨i₀, hi₀⟩ := hKidx_ne
        have hds_le : ds[i₀] ≤ s x := by
          rw [← htStar_eq]
          exact hmDeficits_mem_le
            (fun h hh => (hvalj.2.2.2.2.2.2.2.2.2.2.2.2.1 h hh).1)
            (fun y hy => (hvalj.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y hy).1)
            (List.getElem_mem _)
        refine ⟨Kidx.erase i₀, by rw [Finset.card_erase_of_mem hi₀, hKcard]; omega,
          fun i => if i = i₀ then {x} else f i, ?_, ?_, ?_, ?_⟩
        · intro i hi
          dsimp only
          split_ifs with hEq
          · exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
          · have hnot : i ∉ Kidx := fun hK => hi (Finset.mem_erase.2 ⟨hEq, hK⟩)
            exact (hfsub i hnot).trans (Finset.subset_insert _ _)
        · intro i hi
          dsimp only
          rw [ite_eq_right (Finset.mem_erase.1 hi).1]
          exact hfempty i (Finset.mem_of_mem_erase hi)
        · intro a b hab
          dsimp only
          split_ifs with ha hb
          · exact (hab (ha.trans hb.symm)).elim
          · by_cases hbK : b ∈ Kidx
            · rw [hfempty b hbK]; exact Finset.disjoint_empty_right _
            · exact Finset.disjoint_singleton_left.2 fun hxmem => hx_notL (hfsub b hbK hxmem)
          · by_cases haK : a ∈ Kidx
            · rw [hfempty a haK]; exact Finset.disjoint_empty_left _
            · exact Finset.disjoint_singleton_right.2 fun hxmem => hx_notL (hfsub a haK hxmem)
          · exact hfdisj hab
        · intro i hi
          dsimp only
          split_ifs with hEq
          · subst hEq; rw [Finset.sum_singleton]; exact hds_le
          · exact hfcov i fun hK => hi (Finset.mem_erase.2 ⟨hEq, hK⟩)

end ThresholdWalk

/-! ### Theorem 2 (`thm:cover:ordinal`, `main.tex:564-567`) -/

section Theorem2

/-- **Theorem 2 (IDO case)**: on an IDO bin covering instance, Round-Robin
(`I.toAdditiveValuation.roundRobin hn`) produces a `(3 / 4, 7 / 4)`-OMMS allocation. -/
theorem roundRobin_is_three_quarters_coveringOMMS {n m : ℕ} {I : FairAllocationInstance n m}
    (hn : 0 < n) (hido : I.IsIDO) :
    I.IsCoveringOMMS hn (3 / 4) (7 / 4) (I.toAdditiveValuation.roundRobin hn) := by
  refine ⟨I.toAdditiveValuation.isComplete_roundRobin hn, fun i => ?_⟩
  let Alast : Finset (Fin m) := AdditiveValuation.rrTurns n m ⟨n - 1, by omega⟩
  obtain ⟨t, ht, ht3, k, hkcov, hksum⟩ :=
    exists_threshold_weight_le_four_thirds_coverVal (I.size_pos i) (I.size_le_one i) Alast
  -- Step 1: Lower bound total `W_t` over all items `Finset.univ` by `n * κ_i`.
  have hW_total : (n : ℝ) * (I.coverMMS hn i : ℝ) ≤ ∑ e : Fin m, weightFn t (I.size i e) := by
    obtain ⟨X, hXcomp, hXval⟩ := I.exists_coverMMS_partition hn i
    have hXbin : ∀ j : Fin n, (I.coverMMS hn i : ℝ) ≤
      ∑ e ∈ X.bundle j, weightFn t (I.size i e) := by
      intro j
      obtain ⟨B, hBsub, hBdisj, hBval⟩ := (I.le_coverVal_iff i _ _).1 (hXval j)
      calc (I.coverMMS hn i : ℝ)
          = ∑ _r : Fin (I.coverMMS hn i), (1 : ℝ) := by simp
        _ ≤ ∑ r : Fin (I.coverMMS hn i), ∑ e ∈ B r, weightFn t (I.size i e) :=
            Finset.sum_le_sum fun r _ => one_le_sum_weightFn_of_one_le_sum ht ht3
              (fun e _ => I.size_nonneg i e) (hBval r)
        _ = ∑ e ∈ Finset.univ.biUnion B, weightFn t (I.size i e) :=
            (Finset.sum_biUnion (fun a _ b _ hab => hBdisj hab)).symm
        _ ≤ ∑ e ∈ X.bundle j, weightFn t (I.size i e) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.2 fun r _ => hBsub r)
              fun e _ _ => weightFn_nonneg ht ht3 (I.size_nonneg i e)
    have hunion : Finset.univ.biUnion X.bundle = (Finset.univ : Finset (Fin m)) :=
      BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.1 hXcomp
    calc (n : ℝ) * (I.coverMMS hn i : ℝ)
        = ∑ _j : Fin n, (I.coverMMS hn i : ℝ) := by simp
      _ ≤ ∑ j : Fin n, ∑ e ∈ X.bundle j, weightFn t (I.size i e) :=
          Finset.sum_le_sum fun j _ => hXbin j
      _ = ∑ e ∈ Finset.univ.biUnion X.bundle, weightFn t (I.size i e) :=
          (Finset.sum_biUnion (fun a _ b _ hab => X.pairwiseDisjoint hab)).symm
      _ = ∑ e : Fin m, weightFn t (I.size i e) := by rw [hunion]
  -- Step 2: Apply the general Round-Robin lower bound to the antitone weight `e ↦ W_t(s_i(e))`.
  have hw_anti : Antitone (fun e : Fin m => weightFn t (I.size i e)) := fun a b hab =>
    weightFn_mono ht ht3 (hido i hab)
  have hrr := sum_interval_le_roundRobin_last hn hw_anti
    (fun e => weightFn_nonneg ht ht3 (I.size_nonneg i e)) zero_le_one 0 m
    (fun e _ _ => weightFn_le_one ht ht3 (I.size_le_one i e))
  have hTuniv : (Finset.univ.filter fun e : Fin m => 0 ≤ e.val ∧ e.val < m) = Finset.univ := by
    ext e; simp
  rw [hTuniv, Finset.univ_inter, mul_one] at hrr
  -- Step 3: Compare `k ≤ I.coverVal i Alast ≤ I.coverVal i (A.bundle i)`.
  have hk_le : k ≤ I.coverVal i ((I.toAdditiveValuation.roundRobin hn).bundle i) := by
    calc k ≤ I.coverVal i Alast := (I.le_coverVal_iff i Alast k).2 hkcov
      _ = I.coverVal i ((I.toAdditiveValuation.roundRobin hn).bundle ⟨n - 1, by omega⟩) := by
          rw [bundle_roundRobin_of_ido hn hido ⟨n - 1, by omega⟩]
      _ ≤ I.coverVal i ((I.toAdditiveValuation.roundRobin hn).bundle i) :=
          coverVal_roundRobin_ge_last hn hido i i
  have hk_cast : (k : ℝ) ≤ (I.coverVal i ((I.toAdditiveValuation.roundRobin hn).bundle i) : ℝ) :=
    Nat.cast_le.2 hk_le
  have hcast_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hcast_n] at hrr
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hmul : (n : ℝ) * ((3 / 4 : ℝ) * (I.coverMMS hn i : ℝ) - 7 / 4) ≤
      (n : ℝ) * (k : ℝ) := by
    nlinarith
  have hfinal : (3 / 4 : ℝ) * (I.coverMMS hn i : ℝ) - 7 / 4 ≤ (k : ℝ) :=
    le_of_mul_le_mul_left hmul hn_pos
  linarith

/-- **Theorem 2** (`thm:cover:ordinal`, `main.tex:564-567`): for any bin covering instance with
`n > 0` agents, a `(3 / 4, 7 / 4)`-OMMS allocation exists. -/
theorem exists_three_quarters_coveringOMMS {n m : ℕ} (I : FairAllocationInstance n m)
    (hn : 0 < n) :
    ∃ A : BundleAllocation n m, I.IsCoveringOMMS hn (3 / 4) (7 / 4) A :=
  exists_coveringOMMS_of_ido I hn
    ⟨(idoInstance I).toAdditiveValuation.roundRobin hn,
      roundRobin_is_three_quarters_coveringOMMS hn (isIDO_idoInstance I)⟩

end Theorem2

end Papers.arxiv_2510_04425
