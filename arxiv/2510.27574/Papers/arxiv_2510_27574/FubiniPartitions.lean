module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camilo Barreto, Melissa Beerbower, Jennifer
   Elder, Pamela E. Harris, Lucy Martinez, José L. Ramírez, Samuel Ramírez, Grant Shirley,
   Julio C. Vásquez, "Lucky Cars in Fubini Rankings and Unit Fubini Rankings",
   arXiv:2510.27574, https://arxiv.org/abs/2510.27574. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27574.Defs
public import PaperLib.Combinatorics.Enumerative.BooleanChainBound
public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Multinomial

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Fubini Rankings, Lucky Cars, and Ordered Set Partitions

This module formalizes the parking property and lucky-car characterization for Fubini rankings,
the explicit bijection between Fubini rankings and ordered set partitions (and surjections),
and the resulting enumeration formulas, positive-composition multinomial sums, and recurrence.
-/

public section

namespace Papers.arxiv_2510_27574

open Finset

/-! ### 1. Parking property and lucky cars in Fubini rankings -/

section ParkingAndLucky

/-- Every Fubini ranking is a parking function. -/
theorem isParkingFunction_of_isFubiniRanking {n : ℕ} {x : Fin n → Fin n}
    (hx : IsFubiniRanking x) : Combinatorics.IsParkingFunction x := by
  rw [Combinatorics.isParkingFunction_iff]; intro j
  by_cases hall : ∀ i : Fin n, x i ≤ j
  · have hS : (Finset.univ.filter fun i : Fin n ↦ x i ≤ j) = Finset.univ :=
      Finset.filter_eq_self.mpr fun i _ ↦ hall i
    simp [hS]
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    have hne : ((Finset.univ.image x).filter (j < ·)).Nonempty :=
      ⟨x i, mem_filter.mpr ⟨mem_image_of_mem x (mem_univ i), lt_of_not_ge hi⟩⟩
    let r := ((Finset.univ.image x).filter (j < ·)).min' hne
    have hr := mem_filter.mp (min'_mem _ hne)
    obtain ⟨i₀, _, hi₀⟩ := mem_image.mp hr.1
    have hcard : (Finset.univ.filter fun k : Fin n ↦ x k < r).card = r.1 := by
      simpa [r, hi₀] using (isFubiniRanking_iff.mp hx) i₀
    have hsub : (Finset.univ.filter fun k : Fin n ↦ x k < r) ⊆
        Finset.univ.filter fun k : Fin n ↦ x k ≤ j := fun k hk ↦ by
      refine mem_filter.mpr ⟨mem_univ k, not_lt.mp fun hjk ↦ ?_⟩
      exact not_lt_of_ge (min'_le _ (x k) (mem_filter.mpr
        ⟨mem_image_of_mem x (mem_univ k), hjk⟩)) (mem_filter.mp hk).2
    exact (Nat.succ_le_of_lt (Fin.lt_def.mp hr.2)).trans (hcard ▸ card_le_card hsub)

/-- The finset of Fubini rankings of length `n` is a subset of `parkingFunctions n`. -/
theorem fubiniRankings_subset_parkingFunctions (n : ℕ) :
    fubiniRankings n ⊆ Combinatorics.parkingFunctions n := fun _ hx ↦
  Combinatorics.mem_parkingFunctions.mpr
    (isParkingFunction_of_isFubiniRanking (mem_fubiniRankings.mp hx))

/-- If `r < s` and rank `s` occurs in a Fubini ranking `x`, then `r + occupationCount x r ≤ s`. -/
theorem add_occupationCount_le_of_isFubiniRanking_of_lt {n : ℕ} {x : Fin n → Fin n}
    (hx : IsFubiniRanking x) {r s : Fin n} (hrs : r < s)
    (hs : 0 < Combinatorics.occupationCount x s) :
    r.1 + Combinatorics.occupationCount x r ≤ s.1 := by
  by_cases hr : 0 < Combinatorics.occupationCount x r
  · have hsub : insert r (Finset.univ.filter (· < r)) ⊆ Finset.univ.filter (· < s) :=
      fun t ht ↦ by
        simp only [mem_insert, mem_filter, mem_univ, true_and] at ht ⊢
        rcases ht with rfl | htr <;> [exact hrs; exact htr.trans hrs]
    have hle := sum_le_sum_of_subset hsub (f := Combinatorics.occupationCount x)
    rw [sum_insert (by simp), isFubiniRanking_iff_occupationCount.mp hx r hr,
      isFubiniRanking_iff_occupationCount.mp hx s hs, add_comm] at hle
    exact hle
  · rw [Nat.eq_zero_of_not_pos hr, add_zero]; exact Nat.le_of_lt (Fin.lt_def.mp hrs)

/-- For any rank `r` occurring in a Fubini ranking `x` of length `n`,
`r + occupationCount x r ≤ n`. -/
theorem add_occupationCount_le_card_of_isFubiniRanking {n : ℕ} {x : Fin n → Fin n}
    (hx : IsFubiniRanking x) {r : Fin n} (hr : 0 < Combinatorics.occupationCount x r) :
    r.1 + Combinatorics.occupationCount x r ≤ n := by
  obtain ⟨i, hi⟩ := card_pos.mp (by rwa [← Combinatorics.occupationCount_apply])
  have hlt : (Finset.univ.filter fun j : Fin n ↦ x j < r).card = r.1 :=
    (mem_filter.mp hi).2 ▸ (isFubiniRanking_iff.mp hx) i
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ x j < r)
      (Finset.univ.filter fun j : Fin n ↦ x j = r) :=
    disjoint_filter.mpr fun _ _ h₁ h₂ ↦ ne_of_lt h₁ h₂
  rw [Combinatorics.occupationCount_apply, ← hlt, ← card_union_of_disjoint hdisj]
  exact (card_le_univ _).trans_eq (Fintype.card_fin n)

private lemma card_filter_lt_eq_lt_occ {n : ℕ} (x : Fin n → Fin n) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ j < i ∧ x j = x i).card + 1 ≤
      Combinatorics.occupationCount x (x i) := by
  let A := Finset.univ.filter fun j : Fin n ↦ j < i ∧ x j = x i
  rw [Combinatorics.occupationCount_apply,
    ← card_insert_of_notMem (s := A) (a := i) (by simp [A])]
  refine card_le_card fun j hj ↦ ?_
  simp only [A, mem_insert, mem_filter, mem_univ, true_and] at hj ⊢
  rcases hj with rfl | ⟨_, h⟩ <;> [rfl; exact h]

private lemma card_prefixTie_lt {n : ℕ} (x : Fin n → Fin n) {i j : Fin n}
    (hji : j < i) (hx : x j = x i) :
    (Finset.univ.filter fun k : Fin n ↦ k < j ∧ x k = x j).card <
      (Finset.univ.filter fun k : Fin n ↦ k < i ∧ x k = x i).card := by
  let Aj := Finset.univ.filter fun k : Fin n ↦ k < j ∧ x k = x j
  rw [← Nat.add_one_le_iff, ← card_insert_of_notMem (s := Aj) (a := j) (by simp [Aj])]
  refine card_le_card fun k hk ↦ ?_
  rcases mem_insert.mp hk with hkj | hk'
  · rw [hkj]; exact mem_filter.mpr ⟨mem_univ j, hji, hx⟩
  · have h := mem_filter.mp hk'
    exact mem_filter.mpr ⟨mem_univ k, h.2.1.trans hji, h.2.2.trans hx⟩

/-- Exact parking outcome formula for a Fubini ranking `x`: each competitor `i` parks in slot
`x i + #{j < i | x j = x i}`. -/
theorem parkingOutcome_of_isFubiniRanking {n : ℕ} {x : Fin n → Fin n}
    (hx : IsFubiniRanking x) (i : Fin n) :
    (Combinatorics.parkingOutcome (isParkingFunction_of_isFubiniRanking hx) i).1 =
      (x i).1 + (Finset.univ.filter fun j : Fin n ↦ j < i ∧ x j = x i).card := by
  let pf := isParkingFunction_of_isFubiniRanking hx
  change (Combinatorics.parkingOutcome pf i).1 = _
  induction hi : i.1 using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    let A := Finset.univ.filter fun j : Fin n ↦ j < i ∧ x j = x i
    have hA_lt := card_filter_lt_eq_lt_occ x i
    have hocc_pos : 0 < Combinatorics.occupationCount x (x i) :=
      Nat.lt_of_lt_of_le (Nat.succ_pos _) hA_lt
    have hbound : (x i).1 + A.card < n := by
      have := add_occupationCount_le_card_of_isFubiniRanking hx hocc_pos
      change A.card + 1 ≤ _ at hA_lt; omega
    let s : Fin n := ⟨(x i).1 + A.card, hbound⟩
    have hleast := Combinatorics.isLeast_parkingOutcome pf i
    have hs_in : s ∈ {t : Fin n | x i ≤ t ∧ ∀ j : Fin n, j < i →
        Combinatorics.parkingOutcome pf j ≠ t} := by
      refine ⟨Fin.le_def.mpr (Nat.le_add_right _ _), fun j hji hj_out ↦ ?_⟩
      have hs_eq : (x i).1 + A.card = (Combinatorics.parkingOutcome pf j).1 := by rw [hj_out]
      rw [ih j.1 (hi ▸ Fin.lt_def.mp hji) j rfl] at hs_eq
      let Aj := Finset.univ.filter fun k : Fin n ↦ k < j ∧ x k = x j
      have hAj_lt := card_filter_lt_eq_lt_occ x j
      change (x i).1 + A.card = (x j).1 + Aj.card at hs_eq
      rcases lt_trichotomy (x j) (x i) with hlt | heq | hgt
      · have := add_occupationCount_le_of_isFubiniRanking_of_lt hx hlt hocc_pos
        change Aj.card + 1 ≤ _ at hAj_lt; omega
      · have hlt := card_prefixTie_lt x hji heq
        change Aj.card < A.card at hlt; rw [heq] at hs_eq; omega
      · have hocc_j : 0 < Combinatorics.occupationCount x (x j) :=
          Nat.lt_of_lt_of_le (Nat.succ_pos _) hAj_lt
        have := add_occupationCount_le_of_isFubiniRanking_of_lt hx hgt hocc_j
        change A.card + 1 ≤ _ at hA_lt; omega
    have hle_s : (Combinatorics.parkingOutcome pf i).1 ≤ s.1 := Fin.le_def.mp (hleast.2 hs_in)
    have hs_le : s.1 ≤ (Combinatorics.parkingOutcome pf i).1 := by
      by_contra hlt_si
      have hlt : Combinatorics.parkingOutcome pf i < s := Fin.lt_def.mpr (Nat.lt_of_not_ge hlt_si)
      have hxt : (x i).1 ≤ (Combinatorics.parkingOutcome pf i).1 := Fin.le_def.mp hleast.1.1
      have hd_lt : (Combinatorics.parkingOutcome pf i).1 - (x i).1 < A.card := by
        have hlt_val : (Combinatorics.parkingOutcome pf i).1 < s.1 := Fin.lt_def.mp hlt
        change (Combinatorics.parkingOutcome pf i).1 < (x i).1 + A.card at hlt_val; omega
      have hj_lt : ∀ j ∈ A,
          (Combinatorics.parkingOutcome pf j).1 - (x i).1 < A.card ∧
            (x i).1 ≤ (Combinatorics.parkingOutcome pf j).1 := fun j hj ↦ by
        have hj' := mem_filter.mp hj
        have hj_eq := ih j.1 (hi ▸ Fin.lt_def.mp hj'.2.1) j rfl
        have hlt' := card_prefixTie_lt x hj'.2.1 hj'.2.2
        have hxi_eq : (x j).1 = (x i).1 := congrArg Fin.val hj'.2.2
        change _ < A.card at hlt'; rw [hxi_eq] at hj_eq; omega
      let f : {j : Fin n // j ∈ A} → Fin A.card :=
        fun j ↦ ⟨(Combinatorics.parkingOutcome pf j.1).1 - (x i).1, (hj_lt j.1 j.2).1⟩
      have hinj : Function.Injective f := fun j₁ j₂ h ↦ Subtype.ext <|
        (Combinatorics.parkingOutcome pf).injective <| Fin.ext <| by
          have h1 := (hj_lt j₁.1 j₁.2).2; have h2 := (hj_lt j₂.1 j₂.2).2
          have hv : (f j₁).1 = (f j₂).1 := congrArg Fin.val h
          dsimp [f] at hv; omega
      have hsurj : Function.Surjective f :=
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩).2
      obtain ⟨⟨j, hjA⟩, hjf⟩ := hsurj ⟨(Combinatorics.parkingOutcome pf i).1 - (x i).1, hd_lt⟩
      have hout_eq : Combinatorics.parkingOutcome pf j = Combinatorics.parkingOutcome pf i :=
        Fin.ext <| by
          have h1 := (hj_lt j hjA).2; have hv := congrArg Fin.val hjf; dsimp [f] at hv; omega
      exact hleast.1.2 j (mem_filter.mp hjA).2.1 hout_eq
    exact le_antisymm hle_s hs_le

/-- In a Fubini ranking `x`, the lucky cars are precisely the first cars to prefer each distinct
rank. -/
theorem luckyCars_of_isFubiniRanking {n : ℕ} {x : Fin n → Fin n} (hx : IsFubiniRanking x) :
    luckyCars x =
      Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin n, j < i → x j ≠ x i := by
  let pf := isParkingFunction_of_isFubiniRanking hx; ext i
  rw [mem_luckyCars_iff_parkingOutcome_eq pf, mem_filter, Fin.ext_iff,
    parkingOutcome_of_isFubiniRanking hx i]
  simp only [mem_univ, true_and, Nat.add_eq_left, card_eq_zero,
    eq_empty_iff_forall_notMem, mem_filter, not_and]

/-- The number of lucky cars in a Fubini ranking `x` equals the number of distinct ranks appearing
in `x`. -/
theorem luckyCount_of_isFubiniRanking {n : ℕ} {x : Fin n → Fin n} (hx : IsFubiniRanking x) :
    luckyCount x = (Finset.univ.image x).card := by
  rw [luckyCount_def, luckyCars_of_isFubiniRanking hx]
  refine card_bij (fun i _ ↦ x i) (fun i _ ↦ mem_image_of_mem x (mem_univ i)) ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd heq ((mem_filter.mp hi₂).2 i₁ hlt)
    · rfl
    · exact absurd heq.symm ((mem_filter.mp hi₁).2 i₂ hgt)
  · intro r hr; let T := Finset.univ.filter fun i : Fin n ↦ x i = r
    obtain ⟨i, _, hi⟩ := mem_image.mp hr
    have hne : T.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
    have hxi₀ : x (T.min' hne) = r := (mem_filter.mp (T.min'_mem hne)).2
    refine ⟨T.min' hne, mem_filter.mpr ⟨mem_univ _, fun j hji hxj ↦ ?_⟩, hxi₀⟩
    exact not_lt_of_ge (T.min'_le j (mem_filter.mpr ⟨mem_univ j, hxj.trans hxi₀⟩)) hji

/-- In a nonempty Fubini ranking, the smallest distinct rank is `0`. -/
theorem orderEmbOfFin_image_zero {n k : ℕ} {x : Fin n → Fin n} (hx : IsFubiniRanking x)
    (hk : (Finset.univ.image x).card = k) (hk0 : 0 < k) (hn : 0 < n) :
    (Finset.univ.image x).orderEmbOfFin hk ⟨0, hk0⟩ = ⟨0, hn⟩ := by
  obtain ⟨i, hi⟩ := isFubiniRanking_zero_mem_range hn hx
  obtain ⟨ℓ, hℓ⟩ : (⟨0, hn⟩ : Fin n) ∈ Set.range ((Finset.univ.image x).orderEmbOfFin hk) := by
    rw [range_orderEmbOfFin]; exact mem_image.mpr ⟨i, mem_univ i, hi⟩
  have hle := ((Finset.univ.image x).orderEmbOfFin hk).monotone
    (show (⟨0, hk0⟩ : Fin k) ≤ ℓ from Nat.zero_le ℓ.1)
  rw [hℓ] at hle; exact Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_def.mp hle))

/-- For a Fubini ranking `x`, the `ℓ`-th distinct rank equals the sum of the occupation counts of
all smaller distinct ranks. -/
theorem val_orderEmbOfFin_image_eq_sum {n k : ℕ} {x : Fin n → Fin n} (hx : IsFubiniRanking x)
    (hk : (Finset.univ.image x).card = k) (ℓ : Fin k) :
    ((Finset.univ.image x).orderEmbOfFin hk ℓ).1 =
      ∑ m ∈ Finset.univ.filter (· < ℓ),
        Combinatorics.occupationCount x ((Finset.univ.image x).orderEmbOfFin hk m) := by
  let r := (Finset.univ.image x).orderEmbOfFin hk
  obtain ⟨i, _, hi⟩ := mem_image.mp (orderEmbOfFin_mem (Finset.univ.image x) hk ℓ)
  have hocc : 0 < Combinatorics.occupationCount x (r ℓ) := by
    rw [Combinatorics.occupationCount_apply, card_pos]; exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hsub : (Finset.univ.filter (· < ℓ)).image r ⊆ Finset.univ.filter (· < r ℓ) := by
    intro s hs; obtain ⟨m, hm, rfl⟩ := mem_image.mp hs
    exact mem_filter.mpr ⟨mem_univ _, r.lt_iff_lt.mpr (mem_filter.mp hm).2⟩
  have hzero : ∀ s ∈ Finset.univ.filter (· < r ℓ),
      s ∉ (Finset.univ.filter (· < ℓ)).image r → Combinatorics.occupationCount x s = 0 := by
    intro s hs hnot; by_contra hne
    obtain ⟨j, hj⟩ := card_pos.mp
      (by rwa [← Combinatorics.occupationCount_apply, Nat.pos_iff_ne_zero])
    obtain ⟨m, rfl⟩ : s ∈ Set.range r := by
      rw [range_orderEmbOfFin]; exact mem_image.mpr ⟨j, mem_univ j, (mem_filter.mp hj).2⟩
    exact hnot (mem_image_of_mem r (mem_filter.mpr
      ⟨mem_univ m, r.lt_iff_lt.mp (mem_filter.mp hs).2⟩))
  rw [← isFubiniRanking_iff_occupationCount.mp hx (r ℓ) hocc, ← sum_subset hsub hzero,
    sum_image (fun _ _ _ _ h ↦ r.injective h)]

end ParkingAndLucky

/-! ### 2. Bijection with ordered set partitions and surjections -/

section OrderedSetPartitionBijection

/-- The ordered set partition of `Fin n` into `k` blocks induced by grouping competitors by their
rank in `x`. -/
def fubiniToOrderedSetPartition {n k : ℕ} (x : Fin n → Fin n)
    (hk : (Finset.univ.image x).card = k) : Fin k → Finset (Fin n) :=
  fun ℓ ↦ Finset.univ.filter fun j : Fin n ↦ x j = (Finset.univ.image x).orderEmbOfFin hk ℓ

/-- Definitional unfolding of `fubiniToOrderedSetPartition`. -/
theorem fubiniToOrderedSetPartition_def {n k : ℕ} (x : Fin n → Fin n)
    (hk : (Finset.univ.image x).card = k) : fubiniToOrderedSetPartition x hk =
      fun ℓ ↦ Finset.univ.filter fun j : Fin n ↦ x j = (Finset.univ.image x).orderEmbOfFin hk ℓ :=
  by rfl

/-- Application formula for `fubiniToOrderedSetPartition`. -/
@[simp]
theorem fubiniToOrderedSetPartition_apply {n k : ℕ} (x : Fin n → Fin n)
    (hk : (Finset.univ.image x).card = k) (ℓ : Fin k) : fubiniToOrderedSetPartition x hk ℓ =
      Finset.univ.filter fun j : Fin n ↦ x j = (Finset.univ.image x).orderEmbOfFin hk ℓ := by rfl

/-- Membership characterization for blocks of `fubiniToOrderedSetPartition`. -/
theorem mem_fubiniToOrderedSetPartition {n k : ℕ} (x : Fin n → Fin n)
    (hk : (Finset.univ.image x).card = k) {ℓ : Fin k} {j : Fin n} :
    j ∈ fubiniToOrderedSetPartition x hk ℓ ↔
      x j = (Finset.univ.image x).orderEmbOfFin hk ℓ := by
  simp [fubiniToOrderedSetPartition_apply]

/-- `fubiniToOrderedSetPartition x hk` is an ordered set partition of `Fin n`. -/
theorem isOrderedSetPartition_fubiniToOrderedSetPartition {n k : ℕ} (x : Fin n → Fin n)
    (hk : (Finset.univ.image x).card = k) :
    IsOrderedSetPartition (fubiniToOrderedSetPartition x hk) := by
  rw [isOrderedSetPartition_iff]; refine ⟨fun ℓ ↦ ?_, fun ℓ₁ ℓ₂ hne ↦ ?_, ?_⟩
  · obtain ⟨j, _, hj⟩ := mem_image.mp (orderEmbOfFin_mem _ hk ℓ)
    exact ⟨j, (mem_fubiniToOrderedSetPartition x hk).mpr hj⟩
  · rw [Function.onFun, disjoint_left]; intro j hj₁ hj₂
    rw [mem_fubiniToOrderedSetPartition] at hj₁ hj₂
    exact hne (((Finset.univ.image x).orderEmbOfFin hk).injective (hj₁.symm.trans hj₂))
  · ext j; simp only [mem_biUnion, mem_univ, true_and, mem_fubiniToOrderedSetPartition, iff_true]
    have hj : x j ∈ Set.range ((Finset.univ.image x).orderEmbOfFin hk) := by
      rw [range_orderEmbOfFin]; exact mem_image_of_mem x (mem_univ j)
    exact (Set.mem_range.mp hj).imp fun _ h ↦ h.symm

/-- For a Fubini ranking `x`, blocks of `fubiniToOrderedSetPartition x hk` match cumulative
block-size prefix sums. -/
theorem fubiniToOrderedSetPartition_eq_filter_sum {n k : ℕ} {x : Fin n → Fin n}
    (hx : IsFubiniRanking x) (hk : (Finset.univ.image x).card = k) (ℓ : Fin k) :
    fubiniToOrderedSetPartition x hk ℓ = Finset.univ.filter fun j : Fin n ↦
      (x j).1 = ∑ m ∈ Finset.univ.filter (· < ℓ),
        (fubiniToOrderedSetPartition x hk m).card := by
  have hcard : ∀ m : Fin k, (fubiniToOrderedSetPartition x hk m).card =
      Combinatorics.occupationCount x ((Finset.univ.image x).orderEmbOfFin hk m) := fun m ↦ by
    rw [fubiniToOrderedSetPartition_apply, Combinatorics.occupationCount_apply]
  simp_rw [hcard, ← val_orderEmbOfFin_image_eq_sum hx hk ℓ]; ext j
  simp only [mem_fubiniToOrderedSetPartition, mem_filter, mem_univ, true_and, Fin.ext_iff]

/-- Every element of `Fin n` belongs to a unique block of an ordered set partition `B`. -/
theorem existsUnique_mem_block {n k : ℕ} {B : Fin k → Finset (Fin n)}
    (hB : IsOrderedSetPartition B) (i : Fin n) : ∃! ℓ : Fin k, i ∈ B ℓ := by
  obtain ⟨ℓ, _, hℓ⟩ := mem_biUnion.mp ((isOrderedSetPartition_iff.mp hB).2.2 ▸ mem_univ i)
  exact ⟨ℓ, hℓ, fun _ hm ↦ by_contra fun hne ↦
    disjoint_left.mp ((isOrderedSetPartition_iff.mp hB).2.1 hne) hm hℓ⟩

/-- The unique block index `ℓ : Fin k` such that `i ∈ B ℓ` for an ordered set partition `B`. -/
def orderedSetPartitionBlock {n k : ℕ} (B : Fin k → Finset (Fin n))
    (hB : IsOrderedSetPartition B) (i : Fin n) : Fin k :=
  (Finset.univ.filter fun ℓ : Fin k ↦ i ∈ B ℓ).min' <|
    let ⟨ℓ, hℓ, _⟩ := existsUnique_mem_block hB i; ⟨ℓ, mem_filter.mpr ⟨mem_univ ℓ, hℓ⟩⟩

/-- Definitional unfolding of `orderedSetPartitionBlock`. -/
theorem orderedSetPartitionBlock_def {n k : ℕ} (B : Fin k → Finset (Fin n))
    (hB : IsOrderedSetPartition B) (i : Fin n) : orderedSetPartitionBlock B hB i =
      (Finset.univ.filter fun ℓ : Fin k ↦ i ∈ B ℓ).min'
        (let ⟨ℓ, hℓ, _⟩ := existsUnique_mem_block hB i
         ⟨ℓ, mem_filter.mpr ⟨mem_univ ℓ, hℓ⟩⟩) := by rfl

private lemma mem_orderedSetPartitionBlock {n k : ℕ} {B : Fin k → Finset (Fin n)}
    (hB : IsOrderedSetPartition B) (i : Fin n) : i ∈ B (orderedSetPartitionBlock B hB i) :=
  (mem_filter.mp (min'_mem (Finset.univ.filter fun ℓ : Fin k ↦ i ∈ B ℓ)
    (let ⟨ℓ, hℓ, _⟩ := existsUnique_mem_block hB i; ⟨ℓ, mem_filter.mpr ⟨mem_univ ℓ, hℓ⟩⟩))).2

/-- Characterization of `orderedSetPartitionBlock B hB i = ℓ`. -/
theorem orderedSetPartitionBlock_eq_iff {n k : ℕ} {B : Fin k → Finset (Fin n)}
    (hB : IsOrderedSetPartition B) {i : Fin n} {ℓ : Fin k} :
    orderedSetPartitionBlock B hB i = ℓ ↔ i ∈ B ℓ :=
  ⟨fun h ↦ h ▸ mem_orderedSetPartitionBlock hB i,
    fun hi ↦ (existsUnique_mem_block hB i).unique (mem_orderedSetPartitionBlock hB i) hi⟩

/-- Strict upper bound on prefix block sizes in an ordered set partition of `Fin n`. -/
theorem sum_lt_card_lt_of_isOrderedSetPartition {n k : ℕ} {B : Fin k → Finset (Fin n)}
    (hB : IsOrderedSetPartition B) (ℓ : Fin k) :
    ∑ m ∈ Finset.univ.filter (· < ℓ), (B m).card < n := by
  have hsum : ∑ m : Fin k, (B m).card = n := by
    rw [← card_biUnion fun _ _ _ _ h ↦ (isOrderedSetPartition_iff.mp hB).2.1 h,
      (isOrderedSetPartition_iff.mp hB).2.2, card_univ, Fintype.card_fin]
  have hle := sum_le_sum_of_subset
    (subset_univ (insert ℓ (Finset.univ.filter (· < ℓ)))) (f := fun m ↦ (B m).card)
  rw [sum_insert (by simp), hsum] at hle
  have hpos : 0 < (B ℓ).card := card_pos.mpr ((isOrderedSetPartition_iff.mp hB).1 ℓ); omega

/-- The Fubini ranking associated to an ordered set partition `B` of `Fin n` into `k` blocks:
elements of block `ℓ` receive rank `∑ m < ℓ, |B m|`. -/
def orderedSetPartitionToFubini {n k : ℕ} (B : Fin k → Finset (Fin n))
    (hB : IsOrderedSetPartition B) : Fin n → Fin n := fun i ↦
  ⟨∑ m ∈ Finset.univ.filter (· < orderedSetPartitionBlock B hB i), (B m).card,
    sum_lt_card_lt_of_isOrderedSetPartition hB (orderedSetPartitionBlock B hB i)⟩

/-- Definitional unfolding of `orderedSetPartitionToFubini`. -/
theorem orderedSetPartitionToFubini_def {n k : ℕ} (B : Fin k → Finset (Fin n))
    (hB : IsOrderedSetPartition B) : orderedSetPartitionToFubini B hB = fun i ↦
      ⟨∑ m ∈ Finset.univ.filter (· < orderedSetPartitionBlock B hB i), (B m).card,
        sum_lt_card_lt_of_isOrderedSetPartition hB (orderedSetPartitionBlock B hB i)⟩ := by rfl

/-- Explicit rank value of `orderedSetPartitionToFubini B hB` on elements of block `ℓ`. -/
theorem orderedSetPartitionToFubini_eq_of_mem {n k : ℕ} {B : Fin k → Finset (Fin n)}
    (hB : IsOrderedSetPartition B) {i : Fin n} {ℓ : Fin k} (hi : i ∈ B ℓ) :
    (orderedSetPartitionToFubini B hB i).1 = ∑ m ∈ Finset.univ.filter (· < ℓ), (B m).card := by
  rw [orderedSetPartitionToFubini_def]; dsimp only
  rw [(orderedSetPartitionBlock_eq_iff hB).mpr hi]

private lemma prefixSum_strictMono_of_isOrderedSetPartition {n k : ℕ}
    {B : Fin k → Finset (Fin n)} (hB : IsOrderedSetPartition B) :
    StrictMono (fun ℓ : Fin k ↦ (⟨∑ m ∈ Finset.univ.filter (· < ℓ), (B m).card,
      sum_lt_card_lt_of_isOrderedSetPartition hB ℓ⟩ : Fin n)) := by
  intro a b hab; rw [Fin.lt_def]
  have hsub : insert a (Finset.univ.filter (· < a)) ⊆ Finset.univ.filter (· < b) :=
    fun m hm ↦ by
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hm ⊢
      rcases hm with rfl | hma <;> [exact hab; exact hma.trans hab]
  have hle := sum_le_sum_of_subset hsub (f := fun m ↦ (B m).card)
  rw [sum_insert (by simp)] at hle
  have hpos : 0 < (B a).card := card_pos.mpr ((isOrderedSetPartition_iff.mp hB).1 a)
  dsimp only; omega

/-- `orderedSetPartitionToFubini B hB` is a Fubini ranking. -/
theorem isFubiniRanking_orderedSetPartitionToFubini {n k : ℕ} (B : Fin k → Finset (Fin n))
    (hB : IsOrderedSetPartition B) : IsFubiniRanking (orderedSetPartitionToFubini B hB) := by
  rw [isFubiniRanking_iff]; intro i
  have hmono := prefixSum_strictMono_of_isOrderedSetPartition hB
  have hfilter : (Finset.univ.filter fun j : Fin n ↦
      orderedSetPartitionToFubini B hB j < orderedSetPartitionToFubini B hB i) =
      (Finset.univ.filter (· < orderedSetPartitionBlock B hB i)).biUnion B := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    refine ⟨fun hj ↦ ⟨orderedSetPartitionBlock B hB j, hmono.lt_iff_lt.mp hj,
        mem_orderedSetPartitionBlock hB j⟩, fun ⟨m, hm, hjm⟩ ↦ ?_⟩
    rw [Fin.lt_def, orderedSetPartitionToFubini_eq_of_mem hB hjm,
      orderedSetPartitionToFubini_eq_of_mem hB (mem_orderedSetPartitionBlock hB i)]
    exact Fin.lt_def.mp (hmono hm)
  rw [hfilter, card_biUnion (fun _ _ _ _ h ↦ (isOrderedSetPartition_iff.mp hB).2.1 h),
    orderedSetPartitionToFubini_eq_of_mem hB (mem_orderedSetPartitionBlock hB i)]

/-- The Fubini ranking `orderedSetPartitionToFubini B hB` has `k` lucky cars. -/
theorem luckyCount_orderedSetPartitionToFubini {n k : ℕ} (B : Fin k → Finset (Fin n))
    (hB : IsOrderedSetPartition B) :
    luckyCount (orderedSetPartitionToFubini B hB) = k := by
  rw [luckyCount_of_isFubiniRanking (isFubiniRanking_orderedSetPartitionToFubini B hB)]
  let g : Fin k → Fin n := fun ℓ ↦ ⟨∑ m ∈ Finset.univ.filter (· < ℓ), (B m).card,
    sum_lt_card_lt_of_isOrderedSetPartition hB ℓ⟩
  have himg : Finset.univ.image (orderedSetPartitionToFubini B hB) = Finset.univ.image g := by
    ext r; simp only [mem_image, mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨orderedSetPartitionBlock B hB i, hi⟩, fun ⟨ℓ, hℓ⟩ ↦ ?_⟩
    obtain ⟨i, hi⟩ := (isOrderedSetPartition_iff.mp hB).1 ℓ
    exact ⟨i, hℓ ▸ Fin.ext (orderedSetPartitionToFubini_eq_of_mem hB hi)⟩
  have hinj := (prefixSum_strictMono_of_isOrderedSetPartition hB).injective
  rw [himg, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- Left inverse: `fubiniToOrderedSetPartition` recovers `B` from `orderedSetPartitionToFubini`.
-/
theorem fubiniToOrderedSetPartition_orderedSetPartitionToFubini {n k : ℕ}
    (B : Fin k → Finset (Fin n)) (hB : IsOrderedSetPartition B)
    (hk : (Finset.univ.image (orderedSetPartitionToFubini B hB)).card = k) :
    fubiniToOrderedSetPartition (orderedSetPartitionToFubini B hB) hk = B := by
  let g : Fin k → Fin n := fun ℓ ↦ ⟨∑ m ∈ Finset.univ.filter (· < ℓ), (B m).card,
    sum_lt_card_lt_of_isOrderedSetPartition hB ℓ⟩
  have hg_rng : ∀ ℓ, g ℓ ∈ Finset.univ.image (orderedSetPartitionToFubini B hB) := fun ℓ ↦
    let ⟨i, hi⟩ := (isOrderedSetPartition_iff.mp hB).1 ℓ
    mem_image.mpr ⟨i, mem_univ i, Fin.ext (orderedSetPartitionToFubini_eq_of_mem hB hi)⟩
  have heq := (orderEmbOfFin_unique hk hg_rng
    (prefixSum_strictMono_of_isOrderedSetPartition hB)).symm
  ext ℓ j; rw [mem_fubiniToOrderedSetPartition, congrFun heq ℓ]
  refine ⟨fun h ↦ ?_, fun hj ↦ Fin.ext (orderedSetPartitionToFubini_eq_of_mem hB hj)⟩
  exact (prefixSum_strictMono_of_isOrderedSetPartition hB).injective h ▸
    mem_orderedSetPartitionBlock hB j

/-- Right inverse: `orderedSetPartitionToFubini` recovers `x` from `fubiniToOrderedSetPartition`.
-/
theorem orderedSetPartitionToFubini_fubiniToOrderedSetPartition {n k : ℕ} {x : Fin n → Fin n}
    (hx : IsFubiniRanking x) (hk : (Finset.univ.image x).card = k) :
    orderedSetPartitionToFubini (fubiniToOrderedSetPartition x hk)
      (isOrderedSetPartition_fubiniToOrderedSetPartition x hk) = x := by
  ext i
  obtain ⟨ℓ, hℓ⟩ := Set.mem_range.mp (by
    rw [range_orderEmbOfFin]; exact mem_image_of_mem x (mem_univ i) :
    x i ∈ Set.range ((Finset.univ.image x).orderEmbOfFin hk))
  have hm := (mem_fubiniToOrderedSetPartition x hk).mpr hℓ.symm
  rw [orderedSetPartitionToFubini_eq_of_mem _ hm, ← hℓ]
  have hcard : ∀ m : Fin k, (fubiniToOrderedSetPartition x hk m).card =
      Combinatorics.occupationCount x ((Finset.univ.image x).orderEmbOfFin hk m) := fun m ↦ by
    rw [fubiniToOrderedSetPartition_apply, Combinatorics.occupationCount_apply]
  simp_rw [hcard, ← val_orderEmbOfFin_image_eq_sum hx hk ℓ]

/-- Explicit bijection between `n`-competitor Fubini rankings with `k` lucky cars and ordered
set partitions of `Fin n` into `k` blocks. -/
def fubiniEquivOrderedSetPartitions (n k : ℕ) :
    {x : Fin n → Fin n // x ∈ fubiniRankings n ∧ luckyCount x = k} ≃
      {B : Fin k → Finset (Fin n) // B ∈ orderedSetPartitions n k} where
  toFun x := ⟨fubiniToOrderedSetPartition x.1
      ((luckyCount_of_isFubiniRanking (mem_fubiniRankings.mp x.2.1)).symm.trans x.2.2),
    mem_orderedSetPartitions.mpr (isOrderedSetPartition_fubiniToOrderedSetPartition x.1 _)⟩
  invFun B := ⟨orderedSetPartitionToFubini B.1 (mem_orderedSetPartitions.mp B.2),
    mem_fubiniRankings.mpr (isFubiniRanking_orderedSetPartitionToFubini B.1 _),
    luckyCount_orderedSetPartitionToFubini B.1 _⟩
  left_inv x := Subtype.ext (orderedSetPartitionToFubini_fubiniToOrderedSetPartition
    (mem_fubiniRankings.mp x.2.1) _)
  right_inv B := Subtype.ext (fubiniToOrderedSetPartition_orderedSetPartitionToFubini B.1
    (mem_orderedSetPartitions.mp B.2) _)

/-- Forward evaluation of `fubiniEquivOrderedSetPartitions`. -/
@[simp]
theorem fubiniEquivOrderedSetPartitions_apply (n k : ℕ)
    (x : {x : Fin n → Fin n // x ∈ fubiniRankings n ∧ luckyCount x = k}) :
    (fubiniEquivOrderedSetPartitions n k x).1 = fubiniToOrderedSetPartition x.1
      ((luckyCount_of_isFubiniRanking (mem_fubiniRankings.mp x.2.1)).symm.trans x.2.2) := by rfl

/-- Inverse evaluation of `fubiniEquivOrderedSetPartitions`. -/
@[simp]
theorem fubiniEquivOrderedSetPartitions_symm_apply (n k : ℕ)
    (B : {B : Fin k → Finset (Fin n) // B ∈ orderedSetPartitions n k}) :
    ((fubiniEquivOrderedSetPartitions n k).symm B).1 =
      orderedSetPartitionToFubini B.1 (mem_orderedSetPartitions.mp B.2) := by rfl

private lemma isOrderedSetPartition_fibers {n k : ℕ} (f : Fin n → Fin k)
    (hf : Function.Surjective f) :
    IsOrderedSetPartition fun ℓ : Fin k ↦ Finset.univ.filter fun i : Fin n ↦ f i = ℓ :=
  isOrderedSetPartition_iff.mpr
    ⟨fun ℓ ↦ let ⟨i, hi⟩ := hf ℓ; ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩,
     fun _ _ hab ↦ disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hab (h₁.symm.trans h₂),
     by ext i; simp⟩

/-- Explicit bijection between ordered set partitions of `Fin n` into `k` blocks and
surjections `Fin n → Fin k`. -/
def orderedSetPartitionsEquivSurjections (n k : ℕ) :
    {B : Fin k → Finset (Fin n) // B ∈ orderedSetPartitions n k} ≃
      {f : Fin n → Fin k // Function.Surjective f} where
  toFun B := ⟨orderedSetPartitionBlock B.1 (mem_orderedSetPartitions.mp B.2), fun ℓ ↦
    let ⟨i, hi⟩ := (isOrderedSetPartition_iff.mp (mem_orderedSetPartitions.mp B.2)).1 ℓ
    ⟨i, (orderedSetPartitionBlock_eq_iff _).mpr hi⟩⟩
  invFun f := ⟨_, mem_orderedSetPartitions.mpr (isOrderedSetPartition_fibers f.1 f.2)⟩
  left_inv B := by
    ext ℓ i; simp [orderedSetPartitionBlock_eq_iff (mem_orderedSetPartitions.mp B.2)]
  right_inv f := Subtype.ext (funext fun _ ↦
    (orderedSetPartitionBlock_eq_iff (isOrderedSetPartition_fibers f.1 f.2)).mpr
      (mem_filter.mpr ⟨mem_univ _, rfl⟩))

/-- Forward evaluation of `orderedSetPartitionsEquivSurjections` at element `i`. -/
@[simp]
theorem orderedSetPartitionsEquivSurjections_apply (n k : ℕ)
    (B : {B : Fin k → Finset (Fin n) // B ∈ orderedSetPartitions n k}) (i : Fin n) :
    i ∈ B.1 ((orderedSetPartitionsEquivSurjections n k B).1 i) :=
  mem_orderedSetPartitionBlock (mem_orderedSetPartitions.mp B.2) i

/-- Inverse evaluation of `orderedSetPartitionsEquivSurjections`. -/
@[simp]
theorem orderedSetPartitionsEquivSurjections_symm_apply (n k : ℕ)
    (f : {f : Fin n → Fin k // Function.Surjective f}) (ℓ : Fin k) :
    ((orderedSetPartitionsEquivSurjections n k).symm f).1 ℓ =
      Finset.univ.filter fun i : Fin n ↦ f.1 i = ℓ := by rfl

/-- The number of ordered set partitions of `Fin n` into `k` blocks is `k! * S(n, k)`. -/
theorem card_orderedSetPartitions (n k : ℕ) :
    (orderedSetPartitions n k).card = k.factorial * n.stirlingSecond k := by
  classical
  rw [← Fintype.card_coe (orderedSetPartitions n k),
    Fintype.card_congr (orderedSetPartitionsEquivSurjections n k), Fintype.card_surjective,
    Fintype.card_fin, Fintype.card_fin]

end OrderedSetPartitionBijection

/-! ### 3. Enumeration formulas, composition sums, and recurrence -/

section EnumerationIdentities

/-- `f_FR(n, k) = k! * S(n, k)`: the number of `n`-competitor Fubini rankings with `k` lucky cars
equals the number of ordered set partitions of `Fin n` into `k` blocks. -/
theorem fubiniLuckyCount_eq_factorial_mul_stirlingSecond (n k : ℕ) :
    fubiniLuckyCount n k = k.factorial * n.stirlingSecond k := by
  classical
  rw [fubiniLuckyCount_def, ← Fintype.card_coe]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_filter),
    Fintype.card_congr (fubiniEquivOrderedSetPartitions n k),
    Fintype.card_coe, card_orderedSetPartitions]

/-- Total number of Fubini rankings of length `n` equals the `n`-th ordered Bell number. -/
theorem card_fubiniRankings_eq_orderedBell (n : ℕ) :
    (fubiniRankings n).card = Nat.orderedBell n := by
  have hmaps : ∀ x ∈ fubiniRankings n, luckyCount x ∈ Finset.range (n + 1) :=
    fun x _ ↦ mem_range.mpr (Nat.lt_succ_of_le (luckyCount_le x))
  rw [card_eq_sum_card_fiberwise hmaps, Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond]
  exact sum_congr rfl fun k _ ↦ by
    rw [← fubiniLuckyCount_def, fubiniLuckyCount_eq_factorial_mul_stirlingSecond]

/-- For `n ≥ 1`, `|FR_n| = ∑ k ∈ Icc 1 n, k! * S(n, k)`. -/
theorem card_fubiniRankings_eq_sum_Icc {n : ℕ} (hn : 1 ≤ n) :
    (fubiniRankings n).card = ∑ k ∈ Finset.Icc 1 n, k.factorial * n.stirlingSecond k := by
  rcases n with _ | m; · omega
  rw [card_fubiniRankings_eq_orderedBell, Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond]
  have h0 : (0 : ℕ) ∈ Finset.range (m + 1 + 1) := mem_range.mpr (Nat.succ_pos _)
  rw [← add_sum_erase _ _ h0, Nat.stirlingSecond_succ_zero, mul_zero, zero_add]
  congr 1; ext k; simp only [mem_erase, ne_eq, mem_range, mem_Icc]; omega

private def disjPart {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (k : ℕ)
    (c : Fin k → ℕ) : Finset (Fin k → Finset α) :=
  Finset.univ.filter fun B ↦
    (∀ ℓ₁ ℓ₂, ℓ₁ ≠ ℓ₂ → Disjoint (B ℓ₁) (B ℓ₂)) ∧ Finset.univ.biUnion B = s ∧
      ∀ ℓ, (B ℓ).card = c ℓ

private lemma card_disjPart_eq_multinomial {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (k : ℕ) (s : Finset α) (c : Fin k → ℕ),
      (∑ ℓ : Fin k, c ℓ) = s.card → (disjPart s k c).card = Nat.multinomial Finset.univ c
  | 0, s, c, hc => by
    have hs : s = ∅ := card_eq_zero.mp (by simpa using hc.symm)
    have huni : Unique {B : Fin 0 → Finset α // B ∈ disjPart s 0 c} :=
      ⟨⟨⟨Fin.elim0, mem_filter.mpr
        ⟨mem_univ _, fun ℓ₁ ↦ ℓ₁.elim0, by simp [hs], fun ℓ ↦ ℓ.elim0⟩⟩⟩,
        fun _ ↦ Subtype.ext (funext fun ℓ ↦ ℓ.elim0)⟩
    rw [← Fintype.card_coe, Fintype.card_unique, Finset.univ_eq_empty, Nat.multinomial_empty]
  | k + 1, s, c, hc => by
    rw [Fin.sum_univ_succ] at hc; have hle : c 0 ≤ s.card := by omega
    let T := (s.powersetCard (c 0)).sigma fun A ↦ disjPart (s \ A) k (c ∘ Fin.succ)
    have hbij : (disjPart s (k + 1) c).card = T.card := by
      refine card_bij (fun B _ ↦ ⟨B 0, fun ℓ ↦ B ℓ.succ⟩) (fun B hB ↦ ?_)
        (fun B₁ _ B₂ _ h ↦ ?_) (fun ⟨A, B'⟩ hT ↦ ?_)
      · obtain ⟨hpw, huni, hcards⟩ := (mem_filter.mp hB).2
        refine mem_sigma.mpr ⟨mem_powersetCard.mpr
          ⟨(subset_biUnion_of_mem B (mem_univ 0)).trans_eq huni, hcards 0⟩,
          mem_filter.mpr ⟨mem_univ _, fun _ _ h ↦ hpw _ _ ((Fin.succ_injective _).ne h), ?_,
            fun ℓ ↦ hcards ℓ.succ⟩⟩
        ext x; simp only [mem_biUnion, mem_univ, true_and, mem_sdiff, ← huni]
        refine ⟨fun ⟨ℓ, hℓ⟩ ↦ ⟨⟨ℓ.succ, hℓ⟩, disjoint_left.mp
          (hpw _ _ (Fin.succ_ne_zero ℓ)) hℓ⟩, fun ⟨⟨m, hm⟩, hm0⟩ ↦ ?_⟩
        cases m using Fin.cases with | zero => exact absurd hm hm0 | succ ℓ => exact ⟨ℓ, hm⟩
      · have h0 : B₁ 0 = B₂ 0 := congrArg Sigma.fst h
        have hs : (fun ℓ : Fin k ↦ B₁ ℓ.succ) = (fun ℓ : Fin k ↦ B₂ ℓ.succ) :=
          congrArg Sigma.snd h
        exact funext fun m ↦ Fin.cases h0 (fun ℓ ↦ congrFun hs ℓ) m
      · obtain ⟨hA, hB'⟩ := mem_sigma.mp hT
        obtain ⟨hAs, hAc⟩ := mem_powersetCard.mp hA
        obtain ⟨hpw, huni, hcards⟩ := (mem_filter.mp hB').2
        refine ⟨Fin.cons A B', mem_filter.mpr ⟨mem_univ _, fun ℓ₁ ↦ ?_, ?_, fun ℓ ↦ ?_⟩,
          by simp [Fin.cons_zero, Fin.cons_succ]⟩
        · cases ℓ₁ using Fin.cases with
          | zero => intro ℓ₂ hne; cases ℓ₂ using Fin.cases with
            | zero => exact absurd rfl hne
            | succ m =>
              rw [Fin.cons_zero, Fin.cons_succ]
              exact disjoint_sdiff_self_right.mono_right
                ((subset_biUnion_of_mem B' (mem_univ m)).trans_eq huni)
          | succ m => intro ℓ₂ hne; cases ℓ₂ using Fin.cases with
            | zero =>
              rw [Fin.cons_zero, Fin.cons_succ]
              exact disjoint_sdiff_self_left.mono_left
                ((subset_biUnion_of_mem B' (mem_univ m)).trans_eq huni)
            | succ p =>
              rw [Fin.cons_succ, Fin.cons_succ]
              exact hpw m p (fun h ↦ hne (congrArg Fin.succ h))
        · ext x; simp only [mem_biUnion, mem_univ, true_and]
          refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hxs ↦ ?_⟩
          · cases m using Fin.cases with
            | zero => exact hAs (by simpa using hm)
            | succ ℓ =>
              exact sdiff_subset (huni ▸ mem_biUnion.mpr ⟨ℓ, mem_univ _, by simpa using hm⟩)
          · by_cases hxA : x ∈ A
            · exact ⟨0, by simpa using hxA⟩
            · obtain ⟨ℓ, _, hℓ⟩ := mem_biUnion.mp (huni.symm ▸ mem_sdiff.mpr ⟨hxs, hxA⟩)
              exact ⟨ℓ.succ, by simpa using hℓ⟩
        · cases ℓ using Fin.cases with | zero => simpa using hAc | succ m => simpa using hcards m
    have hih : ∀ A ∈ s.powersetCard (c 0),
        (disjPart (s \ A) k (c ∘ Fin.succ)).card = Nat.multinomial Finset.univ (c ∘ Fin.succ) :=
      fun A hA ↦ card_disjPart_eq_multinomial k (s \ A) (c ∘ Fin.succ) (by
        rw [card_sdiff_of_subset (mem_powersetCard.mp hA).1, (mem_powersetCard.mp hA).2]
        dsimp [Function.comp]; omega)
    have hsum : T.card = s.card.choose (c 0) * Nat.multinomial Finset.univ (c ∘ Fin.succ) := by
      simp only [T, card_sigma]; rw [sum_congr rfl hih, sum_const, card_powersetCard, smul_eq_mul]
    rw [hbij, hsum]
    have hspec := Nat.multinomial_spec (s := Finset.univ) (f := c ∘ Fin.succ)
    have hsub : ∑ ℓ : Fin k, (c ∘ Fin.succ) ℓ = s.card - c 0 := by dsimp; omega
    rw [hsub] at hspec
    have hmul : (∏ ℓ : Fin (k + 1), Nat.factorial (c ℓ)) *
        (s.card.choose (c 0) * Nat.multinomial Finset.univ (c ∘ Fin.succ)) =
        (∏ ℓ : Fin (k + 1), Nat.factorial (c ℓ)) * Nat.multinomial Finset.univ c := by
      rw [Nat.multinomial_spec, Fin.sum_univ_succ, hc, Fin.prod_univ_succ]
      calc Nat.factorial (c 0) * (∏ x : Fin k, Nat.factorial (c x.succ)) *
            (s.card.choose (c 0) * Nat.multinomial Finset.univ (c ∘ Fin.succ))
          = s.card.choose (c 0) * Nat.factorial (c 0) *
              ((∏ x : Fin k, Nat.factorial ((c ∘ Fin.succ) x)) *
                Nat.multinomial Finset.univ (c ∘ Fin.succ)) := by dsimp [Function.comp]; ring
        _ = (s.card.choose (c 0) * Nat.factorial (c 0)) * Nat.factorial (s.card - c 0) := by
            rw [hspec]
        _ = Nat.factorial s.card := Nat.choose_mul_factorial_mul_factorial hle
    exact Nat.mul_left_cancel (prod_pos fun _ _ ↦ Nat.factorial_pos _) hmul

private lemma list_ofFn_getElem! {k : ℕ} {L : List ℕ} (hLen : L.length = k) :
    List.ofFn (fun i : Fin k ↦ L[i.1]!) = L :=
  List.ext_getElem (by simp [hLen]) fun i hi _ ↦ by
    simp [show i < L.length by simpa [hLen] using hi]

/-- Formula expressing `f_FR(n, k)` as the sum of multinomial coefficients over all positive
compositions of `n` into `k` parts. -/
theorem fubiniLuckyCount_eq_sum_posCompositions (n k : ℕ) :
    fubiniLuckyCount n k =
      ∑ L ∈ Combinatorics.posCompositionsOfLength k n,
        Nat.multinomial Finset.univ (fun i : Fin k ↦ L[i.1]!) := by
  classical
  have hcard_eq : fubiniLuckyCount n k = (orderedSetPartitions n k).card := by
    rw [fubiniLuckyCount_def, ← Fintype.card_coe, ← Fintype.card_coe (orderedSetPartitions n k)]
    exact Fintype.card_congr
      ((Equiv.subtypeEquivRight fun _ ↦ mem_filter).trans (fubiniEquivOrderedSetPartitions n k))
  let sizes : (Fin k → Finset (Fin n)) → List ℕ := fun B ↦ List.ofFn fun ℓ : Fin k ↦ (B ℓ).card
  rw [hcard_eq, card_eq_sum_card_fiberwise (t := Combinatorics.posCompositionsOfLength k n)
    (f := sizes) fun B hB ↦ by
      simp only [mem_coe] at hB ⊢
      have hB' := isOrderedSetPartition_iff.mp (mem_orderedSetPartitions.mp hB)
      rw [Combinatorics.mem_posCompositionsOfLength_iff]
      refine ⟨List.length_ofFn, fun a ha ↦ ?_, ?_⟩
      · obtain ⟨ℓ, rfl⟩ := List.mem_ofFn.mp ha; exact card_pos.mpr (hB'.1 ℓ)
      · rw [List.sum_ofFn, ← card_biUnion (fun _ _ _ _ h ↦ hB'.2.1 h), hB'.2.2, card_univ,
          Fintype.card_fin]]
  refine sum_congr rfl fun L hL ↦ ?_
  obtain ⟨hLen, hPos, hSum⟩ := Combinatorics.mem_posCompositionsOfLength_iff.mp hL
  have hfib : ((orderedSetPartitions n k).filter fun B ↦ sizes B = L) =
      disjPart Finset.univ k (fun ℓ : Fin k ↦ L[ℓ.1]!) := by
    ext B; simp only [mem_filter, mem_orderedSetPartitions, isOrderedSetPartition_iff, disjPart,
      mem_univ, true_and, Pairwise, Function.onFun]
    refine ⟨fun ⟨⟨_, hpw, huni⟩, hsz⟩ ↦ ⟨hpw, huni, fun ℓ ↦ ?_⟩, fun ⟨hpw, huni, hcards⟩ ↦ ?_⟩
    · simpa [sizes, ℓ.2] using congrArg (fun M : List ℕ ↦ M[ℓ.1]!) hsz
    · refine ⟨⟨fun ℓ ↦ card_pos.mp ?_, hpw, huni⟩, ?_⟩
      · have hlt : ℓ.1 < L.length := hLen ▸ ℓ.2
        rw [hcards ℓ]
        exact Nat.succ_le_iff.mp (by simpa [hlt] using hPos _ (List.getElem_mem hlt))
      · exact List.ext_getElem (by simp [sizes, hLen]) fun i hi _ ↦ by
          have hi_k : i < k := by simpa [sizes] using hi
          simp [sizes, hcards ⟨i, hi_k⟩, show i < L.length from hLen ▸ hi_k]
  rw [hfib]; refine card_disjPart_eq_multinomial k Finset.univ (fun ℓ : Fin k ↦ L[ℓ.1]!) ?_
  rw [← List.sum_ofFn, list_ofFn_getElem! hLen, hSum, card_univ, Fintype.card_fin]

/-- Quotient form `n! / ∏ c_i!` of the positive-composition sum for `f_FR(n, k)`. -/
theorem fubiniLuckyCount_eq_sum_posCompositions_div (n k : ℕ) :
    fubiniLuckyCount n k =
      ∑ L ∈ Combinatorics.posCompositionsOfLength k n,
        n.factorial / (L.map Nat.factorial).prod := by
  rw [fubiniLuckyCount_eq_sum_posCompositions]; refine sum_congr rfl fun L hL ↦ ?_
  obtain ⟨hLen, _, hSum⟩ := Combinatorics.mem_posCompositionsOfLength_iff.mp hL
  have hof := list_ofFn_getElem! hLen
  have hsum_eq : ∑ i : Fin k, L[i.1]! = n := by rw [← List.sum_ofFn, hof, hSum]
  have hspec := Nat.multinomial_spec (s := Finset.univ) (f := fun i : Fin k ↦ L[i.1]!)
  rw [hsum_eq] at hspec
  have hprod : (∏ i : Fin k, (L[i.1]!).factorial) = (L.map Nat.factorial).prod := by
    rw [← List.prod_ofFn]; conv_rhs => rw [← hof, List.map_ofFn]
    rfl
  have hpos : 0 < (L.map Nat.factorial).prod := by
    rw [← hprod]; exact prod_pos fun _ _ ↦ Nat.factorial_pos _
  rw [hprod] at hspec; exact Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt hpos) hspec

/-- Recurrence relation for `f_FR(n, k)` for `n, k ≥ 1`:
`f_FR(n, k) = k * (f_FR(n - 1, k) + f_FR(n - 1, k - 1))`. -/
theorem fubiniLuckyCount_rec {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    fubiniLuckyCount n k =
      k * (fubiniLuckyCount (n - 1) k + fubiniLuckyCount (n - 1) (k - 1)) := by
  rcases n with _ | n'; · omega
  rcases k with _ | k'; · omega
  simp only [Nat.succ_sub_one, fubiniLuckyCount_eq_factorial_mul_stirlingSecond,
    Nat.stirlingSecond_succ_succ, Nat.factorial_succ]; ring

/-- Vanishing of `f_FR(n, k)` when `n < k`. -/
theorem fubiniLuckyCount_eq_zero_of_lt {n k : ℕ} (h : n < k) : fubiniLuckyCount n k = 0 := by
  rw [fubiniLuckyCount_eq_factorial_mul_stirlingSecond, Nat.stirlingSecond_eq_zero_of_lt h,
    mul_zero]

/-- Witness values matching `|FR_3| = 13` and `f_FR(3, 2) = 6`. -/
theorem fubiniRankings_three_witness :
    (fubiniRankings 3).card = 13 ∧ fubiniLuckyCount 3 2 = 6 :=
  ⟨by rw [card_fubiniRankings_eq_orderedBell, Nat.orderedBell_three],
   by rw [fubiniLuckyCount_eq_factorial_mul_stirlingSecond, Nat.stirlingSecond_succ_self_left]
      norm_num⟩

end EnumerationIdentities

end Papers.arxiv_2510_27574

