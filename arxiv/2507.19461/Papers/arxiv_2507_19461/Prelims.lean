module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Aniket Murhekar, "Existence of
   2-EFX Allocations of Chores", arXiv:2507.19461, https://arxiv.org/abs/2507.19461. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19461.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries: First Welfare Theorem and Price Envy-Freeness

This module proves the preliminary results of Section 2 of Garg and Murhekar,
*"Existence of 2-EFX Allocations of Chores"* (`arXiv:2507.19461`):

* **Proposition 1 (`thm:fpo`, `main.tex:221-223`)**: First Welfare Theorem — every complete MPB
  allocation (fractional or integral) is fractionally Pareto-optimal (`fPO`), hence `PO`.
* **Lemma 1 (`lem:pEF1impliesEF1`, `main.tex:236-261`)**: For any complete integral MPB allocation
  `(X, p)`:
  - (i) if `(X, p)` is `α`-pEF`k`, then `X` is `α`-EF`k` and `fPO`;
  - (ii) if `(X, p)` is `α`-pEFX, then `X` is `α`-EFX and `fPO`.
* Auxiliary MPB ratio identities, nonemptiness of bundles in complete `pEF1` allocations when
  `n ≤ m`, and the trivial `m ≤ n` exact EFX existence lemma.
-/

public section

namespace Papers.arxiv_2507_19461

open Cslib.GameTheory.FairDivision.Indivisible

namespace ChoreInstance

variable {n m : ℕ} (I : ChoreInstance n m)

/-- Every fractionally Pareto-optimal integral allocation is Pareto-optimal (`main.tex:210`). -/
theorem isPO_of_isFPO {X : BundleAllocation n m} (hfpo : I.IsFPO X) : I.IsPO X := by
  rw [I.isFPO_iff, I.isFPOFrac_iff] at hfpo
  rw [I.isPO_iff]
  refine ⟨hfpo.1, ?_⟩
  rintro ⟨Y, hYcomp, hYle, h, hYlt⟩
  refine hfpo.2.2 ⟨toFractional Y, isFractionalAllocation_toFractional hYcomp, fun i ↦ ?_, h, ?_⟩
  · simpa only [I.fracDisutility_toFractional] using hYle i
  · simpa only [I.fracDisutility_toFractional] using hYlt

/-- Minimum-pain-per-buck ratio `α_i = min_{j ∈ M} d_{ij} / p_j` of agent `i` when `0 < m`
(`main.tex:215`), and `1` when `m = 0`. -/
noncomputable def mpbRatio (p : Fin m → ℝ) (i : Fin n) : ℝ :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    (Finset.univ.image fun j : Fin m ↦ I.disutility i j / p j).min' (h.image _)
  else 1

theorem mpbRatio_pos {p : Fin m → ℝ} (hp : ∀ j, 0 < p j) (i : Fin n) :
    0 < I.mpbRatio p i := by
  unfold mpbRatio
  split_ifs with h
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.1
      ((Finset.univ.image fun j : Fin m ↦ I.disutility i j / p j).min'_mem (h.image _))
    rw [← hj]
    exact div_pos (I.disutility_pos i j) (hp j)
  · exact zero_lt_one

theorem mpbRatio_mul_price_le {p : Fin m → ℝ} (hp : ∀ j, 0 < p j) (i : Fin n) (j : Fin m) :
    I.mpbRatio p i * p j ≤ I.disutility i j := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨j, Finset.mem_univ j⟩
  have hle : I.mpbRatio p i ≤ I.disutility i j / p j := by
    rw [mpbRatio, dite_eq_left hne]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  exact (le_div_iff₀ (hp j)).1 hle

theorem mpbRatio_mul_price_eq_of_pos {x : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hmpb : I.IsMPBFrac x p) {i : Fin n} {j : Fin m} (hx : 0 < x i j) :
    I.mpbRatio p i * p j = I.disutility i j := by
  rw [I.isMPBFrac_iff] at hmpb
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨j, Finset.mem_univ j⟩
  have heq : I.mpbRatio p i = I.disutility i j / p j := by
    apply le_antisymm
    · rw [mpbRatio, dite_eq_left hne]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · rw [mpbRatio, dite_eq_left hne]
      refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hy
      exact hmpb.2 i j k hx
  rw [heq, div_mul_cancel₀ _ (hmpb.1 j).ne']

theorem mpbRatio_mul_price_eq_of_mem {X : BundleAllocation n m} {p : Fin m → ℝ}
    (hmpb : I.IsMPB X p) {i : Fin n} {j : Fin m} (hj : j ∈ X.bundle i) :
    I.mpbRatio p i * p j = I.disutility i j := by
  refine I.mpbRatio_mul_price_eq_of_pos (I.isMPB_iff_isMPBFrac.1 hmpb) ?_
  rw [toFractional_apply_of_mem hj]
  exact zero_lt_one

theorem mpbRatio_mul_priceSum_le_bundleDisutility {p : Fin m → ℝ} (hp : ∀ j, 0 < p j)
    (i : Fin n) (S : Finset (Fin m)) :
    I.mpbRatio p i * priceSum p S ≤ I.bundleDisutility i S := by
  rw [priceSum_eq_sum, I.bundleDisutility_eq_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ I.mpbRatio_mul_price_le hp i j

theorem bundleDisutility_eq_mpbRatio_mul_priceSum {X : BundleAllocation n m} {p : Fin m → ℝ}
    (hmpb : I.IsMPB X p) {i : Fin n} {S : Finset (Fin m)} (hS : S ⊆ X.bundle i) :
    I.bundleDisutility i S = I.mpbRatio p i * priceSum p S := by
  rw [priceSum_eq_sum, I.bundleDisutility_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ (I.mpbRatio_mul_price_eq_of_mem hmpb (hS hj)).symm

/-- **Proposition 1 (`thm:fpo`, First Welfare Theorem, `main.tex:221-223`)**:
If `(x, p)` is a complete fractional MPB allocation, then `x` is fractionally Pareto-optimal. -/
theorem first_welfare_theorem {x : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hfrac : IsFractionalAllocation x) (hmpb : I.IsMPBFrac x p) :
    I.IsFPOFrac x := by
  have hmpb' := (I.isMPBFrac_iff).1 hmpb
  have hfrac' := (isFractionalAllocation_iff).1 hfrac
  rw [I.isFPOFrac_iff]
  refine ⟨hfrac, ?_⟩
  rintro ⟨y, hyfrac, hyle, h₀, hylt⟩
  have hyfrac' := (isFractionalAllocation_iff).1 hyfrac
  have hx_eq : ∀ i : Fin n, I.fracDisutility x i = I.mpbRatio p i * ∑ j : Fin m, p j * x i j := by
    intro i
    rw [I.fracDisutility_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases (hfrac'.1 i j).lt_or_eq with hpos | hzero
    · rw [← mul_assoc, I.mpbRatio_mul_price_eq_of_pos hmpb hpos]
    · simp [← hzero]
  have hy_ge : ∀ i : Fin n, I.mpbRatio p i * ∑ j : Fin m, p j * y i j ≤ I.fracDisutility y i := by
    intro i
    rw [I.fracDisutility_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (I.mpbRatio_mul_price_le hmpb'.1 i j) (hyfrac'.1 i j)
  have hple : ∀ i : Fin n, ∑ j : Fin m, p j * y i j ≤ ∑ j : Fin m, p j * x i j := fun i ↦ by
    have hmul : I.mpbRatio p i * ∑ j : Fin m, p j * y i j ≤
        I.mpbRatio p i * ∑ j : Fin m, p j * x i j :=
      (hy_ge i).trans ((hyle i).trans (hx_eq i).le)
    exact le_of_mul_le_mul_left hmul (I.mpbRatio_pos hmpb'.1 i)
  have hplt : ∑ j : Fin m, p j * y h₀ j < ∑ j : Fin m, p j * x h₀ j := by
    have hmul : I.mpbRatio p h₀ * ∑ j : Fin m, p j * y h₀ j <
        I.mpbRatio p h₀ * ∑ j : Fin m, p j * x h₀ j :=
      (hy_ge h₀).trans_lt (hylt.trans_eq (hx_eq h₀))
    exact lt_of_mul_lt_mul_left hmul (I.mpbRatio_pos hmpb'.1 h₀).le
  have hsum_lt : ∑ i : Fin n, ∑ j : Fin m, p j * y i j <
      ∑ i : Fin n, ∑ j : Fin m, p j * x i j :=
    Finset.sum_lt_sum (fun i _ ↦ hple i) ⟨h₀, Finset.mem_univ h₀, hplt⟩
  have hsum_y : ∑ i : Fin n, ∑ j : Fin m, p j * y i j = ∑ j : Fin m, p j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, hyfrac'.2 j, mul_one]
  have hsum_x : ∑ i : Fin n, ∑ j : Fin m, p j * x i j = ∑ j : Fin m, p j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, hfrac'.2 j, mul_one]
  linarith

/-- Integral specialization of **Proposition 1 (`thm:fpo`, `main.tex:221-223`)**: every complete
integral MPB allocation `(X, p)` is `fPO`. -/
theorem first_welfare_theorem_integral {X : BundleAllocation n m} {p : Fin m → ℝ}
    (hX : X.IsComplete) (hmpb : I.IsMPB X p) : I.IsFPO X :=
  (I.isFPO_iff).2 ⟨hX, I.first_welfare_theorem (isFractionalAllocation_toFractional hX)
    (I.isMPB_iff_isMPBFrac.1 hmpb)⟩

/-- **Lemma 1(i) (`lem:pEF1impliesEF1`, `main.tex:236-252`)**: If `(X, p)` is a complete integral
MPB allocation that is `α`-pEF`k` (`0 ≤ α`), then `X` is `α`-EF`k` and `fPO`. -/
theorem mpb_pefk_implies_efk_fpo {X : BundleAllocation n m} {p : Fin m → ℝ} {alpha : ℝ} {k : ℕ}
    (halpha : 0 ≤ alpha) (hX : X.IsComplete) (hmpb : I.IsMPB X p)
    (hpef : IsAlphaPEFk p alpha k X) :
    I.IsLambdaEFk alpha k X ∧ I.IsFPO X := by
  have hp : ∀ j, 0 < p j := ((I.isMPB_iff).1 hmpb).1
  refine ⟨(I.isLambdaEFk_iff).2 fun i h ↦ ?_, I.first_welfare_theorem_integral hX hmpb⟩
  obtain ⟨S, hSsub, hScard, hSle⟩ := (isAlphaPEFk_iff.1 hpef) i h
  refine ⟨S, hSsub, hScard, ?_⟩
  have hαpos : 0 < I.mpbRatio p i := I.mpbRatio_pos hp i
  calc
    I.bundleDisutility i (X.bundle i \ S)
        = I.mpbRatio p i * priceSum p (X.bundle i \ S) :=
          I.bundleDisutility_eq_mpbRatio_mul_priceSum hmpb Finset.sdiff_subset
    _ ≤ I.mpbRatio p i * (alpha * priceSum p (X.bundle h)) :=
          mul_le_mul_of_nonneg_left hSle hαpos.le
    _ = alpha * (I.mpbRatio p i * priceSum p (X.bundle h)) := by ring
    _ ≤ alpha * I.bundleDisutility i (X.bundle h) :=
          mul_le_mul_of_nonneg_left
            (I.mpbRatio_mul_priceSum_le_bundleDisutility hp i (X.bundle h)) halpha

/-- **Lemma 1(ii) (`lem:pEF1impliesEF1`, `main.tex:236-261`)**: If `(X, p)` is a complete integral
MPB allocation that is `α`-pEFX (`0 ≤ α`), then `X` is `α`-EFX and `fPO`. -/
theorem mpb_pefx_implies_efx_fpo {X : BundleAllocation n m} {p : Fin m → ℝ} {alpha : ℝ}
    (halpha : 0 ≤ alpha) (hX : X.IsComplete) (hmpb : I.IsMPB X p)
    (hpefx : IsAlphaPEFX p alpha X) :
    I.IsLambdaEFX alpha X ∧ I.IsFPO X := by
  have hp : ∀ j, 0 < p j := ((I.isMPB_iff).1 hmpb).1
  refine ⟨(I.isLambdaEFX_iff).2 fun i ↦ (I.isLambdaEFXFor_iff).2 fun h j hj ↦ ?_,
    I.first_welfare_theorem_integral hX hmpb⟩
  have hαpos : 0 < I.mpbRatio p i := I.mpbRatio_pos hp i
  calc
    I.bundleDisutility i (X.bundle i \ {j})
        = I.mpbRatio p i * priceSum p (X.bundle i \ {j}) :=
          I.bundleDisutility_eq_mpbRatio_mul_priceSum hmpb Finset.sdiff_subset
    _ ≤ I.mpbRatio p i * (alpha * priceSum p (X.bundle h)) :=
          mul_le_mul_of_nonneg_left ((isAlphaPEFX_iff.1 hpefx) i h j hj) hαpos.le
    _ = alpha * (I.mpbRatio p i * priceSum p (X.bundle h)) := by ring
    _ ≤ alpha * I.bundleDisutility i (X.bundle h) :=
          mul_le_mul_of_nonneg_left
            (I.mpbRatio_mul_priceSum_le_bundleDisutility hp i (X.bundle h)) halpha

/-- In any complete `pEF1` allocation with strictly positive chore prices and `n ≤ m`, every agent
receives at least one chore (`|X_i| ≥ 1`). -/
theorem nonempty_bundle_of_isPEF1 {X : BundleAllocation n m} {p : Fin m → ℝ}
    (hp : ∀ j, 0 < p j) (hX : X.IsComplete) (hpef : IsPEF1 p X) (hnm : n ≤ m) (i : Fin n) :
    (X.bundle i).Nonempty := by
  by_contra hEmp
  rw [Finset.not_nonempty_iff_eq_empty] at hEmp
  have hle1 : ∀ a : Fin n, (X.bundle a).card ≤ 1 := by
    intro a
    obtain ⟨S, hSsub, hScard, hSle⟩ := (isAlphaPEFk_iff.1 (isPEF1_iff.1 hpef)) a i
    rw [hEmp, priceSum_empty, mul_zero] at hSle
    have hdiff_empty : X.bundle a \ S = ∅ := by
      by_contra hne
      have hpos : 0 < priceSum p (X.bundle a \ S) := by
        rw [priceSum_eq_sum]
        exact Finset.sum_pos (fun j _ ↦ hp j) (Finset.nonempty_iff_ne_empty.2 hne)
      linarith
    have hsubS : X.bundle a ⊆ S := Finset.sdiff_eq_empty_iff_subset.1 hdiff_empty
    exact (Finset.card_le_card hsubS).trans hScard
  have hsum_card : ∑ a : Fin n, (X.bundle a).card = m := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) X.bundle :=
      fun a _ b _ hab ↦ X.pairwiseDisjoint hab
    rw [← Finset.card_biUnion hdisj]
    have hbi : (Finset.univ.biUnion X.bundle) = Finset.univ :=
      (BundleAllocation.isComplete_iff_allocatedGoods_eq_univ).1 hX
    rw [hbi, Finset.card_univ, Fintype.card_fin]
  have hsum_lt : ∑ a : Fin n, (X.bundle a).card < n := by
    calc
      ∑ a : Fin n, (X.bundle a).card
          < ∑ _a : Fin n, (1 : ℕ) :=
            Finset.sum_lt_sum (fun a _ ↦ hle1 a) ⟨i, Finset.mem_univ i, by simp [hEmp]⟩
      _ = n := by simp
  omega

/-- For `m ≤ n`, there always exists a complete allocation in which every agent receives at most
one chore, which is trivially `EFX` (hence `λ`-EFX for every `λ ≥ 0`). -/
theorem exists_efx_of_le (hmn : m ≤ n) :
    ∃ X : BundleAllocation n m, X.IsComplete ∧ I.IsEFX X := by
  let f : Fin m → Fin n := fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩
  refine ⟨BundleAllocation.ofAssignment f, BundleAllocation.isComplete_ofAssignment f, ?_⟩
  rw [I.isEFX_iff, I.isLambdaEFX_iff]
  intro i
  refine I.isLambdaEFXFor_of_card_le_one (by norm_num) ?_
  refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
  have hfa : f a = i := (BundleAllocation.mem_ofAssignment).1 ha
  have hfb : f b = i := (BundleAllocation.mem_ofAssignment).1 hb
  have hval : a.val = b.val := by
    have := congrArg Fin.val (hfa.trans hfb.symm)
    simpa [f] using this
  exact Fin.ext hval

end ChoreInstance

end Papers.arxiv_2507_19461
