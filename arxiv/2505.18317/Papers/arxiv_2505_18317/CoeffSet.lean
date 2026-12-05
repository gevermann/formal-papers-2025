/-
Copyright (c) 2025 Jacob Kewarth (source paper, CC BY 4.0).
Adapted from "On the Rigidity of the Roots of Power Series with Constrained Coefficients"
(https://arxiv.org/abs/2505.18317), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/).
Modifications: Formalized in Lean 4; provided without warranties of any kind;
no endorsement by the original author is implied.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Coefficient Sets, Normalization, Gaps, and Polynomial Recursion

Foundational definitions and finite-combinatorial, metric, and algebraic lemmas for constrained
coefficient sets in `Sigma_Sets.tex`:

1. Symmetry (`IsSymmetricCoeffSet`), normalization (`IsNormalizedCoeffSet`, `IsNormalizationOf`),
   existence of normalizations, uniqueness up to sign, and exact uniqueness for symmetric sets.
2. Extrema and coefficient ratio bounds (`minPosNorm`, `maxAbsCoeff`, `coeffRatioMax`).
3. Consecutive elements (`IsConsecutiveIn`), relative and total gaps (`relativeGap`, `totalGap`),
   scale invariance of `totalGap`, unified interval-hitting lemmas, and integer coefficient set
   (`IsIntCoeffSet`) characterizations.
4. Cauchy's annulus bound for roots of complex polynomials with nonzero constant term
   (`inv_add_one_le_norm_and_norm_le_add_one_of_poly_root`, `cauchy_polynomial_root_annulus`).
5. The 1-step recursion sequence (`oneStepSeq`), its polynomial factorization identity
   (`mul_sum_oneStepSeq_eq`), and the polynomial root criterion
   (`poly_eval_inv_eq_zero_iff_oneStepSeq_eq_zero`,
   `polynomial_eval_inv_eq_zero_iff_oneStepSeq_eq_zero`).

## Main declarations

* `Papers.«arxiv-2505.18317».IsSymmetricCoeffSet`,
  `Papers.«arxiv-2505.18317».isSymmetricCoeffSet_def`,
  `Papers.«arxiv-2505.18317».isSymmetricCoeffSet_iff`,
  `Papers.«arxiv-2505.18317».neg_mem_of_isSymmetricCoeffSet`,
  `Papers.«arxiv-2505.18317».isSymmetricCoeffSet_image_ofReal`,
  `Papers.«arxiv-2505.18317».isSymmetricCoeffSet_image_intCast`.
* `Papers.«arxiv-2505.18317».IsNormalizedCoeffSet`,
  `Papers.«arxiv-2505.18317».isNormalizedCoeffSet_def`,
  `Papers.«arxiv-2505.18317».IsNormalizedCoeffSet.neg_one_mem`,
  `Papers.«arxiv-2505.18317».IsNormalizedCoeffSet.eq_one_or_neg_one_of_abs_lt_two`,
  `Papers.«arxiv-2505.18317».IsNormalizationOf`,
  `Papers.«arxiv-2505.18317».isNormalizationOf_def`,
  `Papers.«arxiv-2505.18317».exists_isNormalizationOf`,
  `Papers.«arxiv-2505.18317».isNormalizationOf_eq_or_neg`,
  `Papers.«arxiv-2505.18317».isNormalizationOf_unique_of_isSymmetricCoeffSet`.
* `Papers.«arxiv-2505.18317».minPosNorm`, `Papers.«arxiv-2505.18317».minPosNorm_def`,
  `Papers.«arxiv-2505.18317».minPosNorm_pos_of_finite`,
  `Papers.«arxiv-2505.18317».minPosNorm_eq_one_of_isNormalizedCoeffSet`,
  `Papers.«arxiv-2505.18317».maxAbsCoeff`, `Papers.«arxiv-2505.18317».maxAbsCoeff_def`,
  `Papers.«arxiv-2505.18317».norm_le_maxAbsCoeff`,
  `Papers.«arxiv-2505.18317».maxAbsCoeff_nonneg`,
  `Papers.«arxiv-2505.18317».exists_mem_norm_eq_maxAbsCoeff`,
  `Papers.«arxiv-2505.18317».maxAbsCoeff_mem_of_isSymmetric_finite`,
  `Papers.«arxiv-2505.18317».coeffRatioMax`, `Papers.«arxiv-2505.18317».coeffRatioMax_def`,
  `Papers.«arxiv-2505.18317».coeffRatioMax_eq_div`,
  `Papers.«arxiv-2505.18317».coeffRatioMax_image_ofReal_of_isNormalizedCoeffSet`.
* `Papers.«arxiv-2505.18317».IsConsecutiveIn`, `Papers.«arxiv-2505.18317».isConsecutiveIn_def`,
  `Papers.«arxiv-2505.18317».relativeGap`, `Papers.«arxiv-2505.18317».relativeGap_def`,
  `Papers.«arxiv-2505.18317».totalGap`, `Papers.«arxiv-2505.18317».totalGap_def`,
  `Papers.«arxiv-2505.18317».totalGap_nonneg`,
  `Papers.«arxiv-2505.18317».relativeGap_le_totalGap_of_isConsecutiveIn`,
  `Papers.«arxiv-2505.18317».exists_isConsecutiveIn_eq_totalGap`,
  `Papers.«arxiv-2505.18317».totalGap_image_mul_eq`,
  `Papers.«arxiv-2505.18317».exists_mem_Icc_of_consecutive_sub_le`,
  `Papers.«arxiv-2505.18317».exists_mem_abs_add_le_one_of_totalGap_le_two`,
  `Papers.«arxiv-2505.18317».exists_mem_add_mem_Icc_zero_one_of_totalGap_le_one`.
* `Papers.«arxiv-2505.18317».IsIntCoeffSet`, `Papers.«arxiv-2505.18317».isIntCoeffSet_def`,
  `Papers.«arxiv-2505.18317».exists_nat_totalGap_eq_of_isIntCoeffSet`,
  `Papers.«arxiv-2505.18317».totalGap_le_two_of_forall_mem_or_add_one_mem`.
* `Papers.«arxiv-2505.18317».inv_add_one_le_norm_and_norm_le_add_one_of_poly_root`,
  `Papers.«arxiv-2505.18317».inv_add_one_le_norm_and_norm_le_add_one_of_polynomial_root`,
  `Papers.«arxiv-2505.18317».cauchy_polynomial_root_annulus`.
* `Papers.«arxiv-2505.18317».oneStepSeq`, `Papers.«arxiv-2505.18317».oneStepSeq_zero`,
  `Papers.«arxiv-2505.18317».oneStepSeq_succ`, `Papers.«arxiv-2505.18317».mul_sum_oneStepSeq_eq`,
  `Papers.«arxiv-2505.18317».sum_mul_inv_pow_eq_oneStepSeq_mul_inv_pow`,
  `Papers.«arxiv-2505.18317».poly_eval_inv_eq_zero_iff_oneStepSeq_eq_zero`,
  `Papers.«arxiv-2505.18317».polynomial_eval_inv_eq_zero_iff_oneStepSeq_eq_zero`.

## Source correspondence

Corresponds to `Sigma_Sets.tex` (`arXiv:2505.18317v1`):
* Section 2 (lines 176–210): Cauchy root annulus estimate, symmetry, normalization, relative gap,
  and total gap.
* Section 3.1 (lines 311–326): unified interval-hitting and integer-gap lemmas used for real
  root intervals.
* Section 3.2 (lines 230–232, 454–466): 1-step recursion sequence and finite-degree polynomial
  zero criterion.
-/

@[expose] public section

namespace Papers.arxiv_2505_18317

open scoped Pointwise

/-! ### Symmetry and normalization -/

/-- A subset `S` of a type with negation is symmetric when `-S = S`. -/
def IsSymmetricCoeffSet {α : Type*} [Neg α] (S : Set α) : Prop :=
  -S = S

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».IsSymmetricCoeffSet`. -/
theorem isSymmetricCoeffSet_def {α : Type*} [Neg α] (S : Set α) :
    IsSymmetricCoeffSet S ↔ -S = S :=
  Iff.rfl

@[simp, grind =]
theorem isSymmetricCoeffSet_iff {α : Type*} [Neg α] {S : Set α} :
    IsSymmetricCoeffSet S ↔ ∀ x, x ∈ S ↔ -x ∈ S := by
  rw [isSymmetricCoeffSet_def, Set.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [Set.mem_neg]
  exact iff_comm

/-- Membership in a symmetric coefficient set is closed under negation. -/
theorem neg_mem_of_isSymmetricCoeffSet {α : Type*} [Neg α] {S : Set α}
    (hS : IsSymmetricCoeffSet S) {x : α} (hx : x ∈ S) : -x ∈ S :=
  (isSymmetricCoeffSet_iff.mp hS x).mp hx

/-- The embedding of a symmetric real coefficient set into `ℂ` is symmetric. -/
theorem isSymmetricCoeffSet_image_ofReal {S : Set ℝ} (hS : IsSymmetricCoeffSet S) :
    IsSymmetricCoeffSet (Complex.ofReal '' S) := by
  rw [isSymmetricCoeffSet_iff]
  intro z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨-x, neg_mem_of_isSymmetricCoeffSet hS hx, by simp⟩
  · rintro ⟨x, hx, hzx⟩
    have hz : z = ((-x : ℝ) : ℂ) := by
      have hneg := congrArg Neg.neg hzx
      simpa using hneg.symm
    exact ⟨-x, neg_mem_of_isSymmetricCoeffSet hS hx, hz.symm⟩

/-- The embedding of a symmetric integer coefficient set into `ℝ` is symmetric. -/
theorem isSymmetricCoeffSet_image_intCast {S : Set ℤ} (hS : IsSymmetricCoeffSet S) :
    IsSymmetricCoeffSet (((↑) : ℤ → ℝ) '' S) := by
  rw [isSymmetricCoeffSet_iff]
  intro x
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨-k, neg_mem_of_isSymmetricCoeffSet hS hk, by simp⟩
  · rintro ⟨k, hk, hkx⟩
    have hx : x = ((-k : ℤ) : ℝ) := by
      have hneg := congrArg Neg.neg hkx
      simpa using hneg.symm
    exact ⟨-k, neg_mem_of_isSymmetricCoeffSet hS hk, hx.symm⟩

/-- A real coefficient set `S` is normalized when it is finite, nonempty, contains `1`, and every
nonzero element `s ∈ S` satisfies `1 ≤ |s|`. -/
def IsNormalizedCoeffSet (S : Set ℝ) : Prop :=
  S.Finite ∧ S.Nonempty ∧ (1 : ℝ) ∈ S ∧ ∀ s ∈ S, s ≠ 0 → 1 ≤ |s|

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».IsNormalizedCoeffSet`. -/
theorem isNormalizedCoeffSet_def (S : Set ℝ) :
    IsNormalizedCoeffSet S ↔
      S.Finite ∧ S.Nonempty ∧ (1 : ℝ) ∈ S ∧ ∀ s ∈ S, s ≠ 0 → 1 ≤ |s| :=
  Iff.rfl

/-- Finiteness of a normalized coefficient set. -/
theorem IsNormalizedCoeffSet.finite {S : Set ℝ} (hS : IsNormalizedCoeffSet S) : S.Finite :=
  hS.1

/-- Nonemptiness of a normalized coefficient set. -/
theorem IsNormalizedCoeffSet.nonempty {S : Set ℝ} (hS : IsNormalizedCoeffSet S) : S.Nonempty :=
  hS.2.1

/-- Every normalized coefficient set contains `1`. -/
theorem IsNormalizedCoeffSet.one_mem {S : Set ℝ} (hS : IsNormalizedCoeffSet S) : (1 : ℝ) ∈ S :=
  hS.2.2.1

/-- Every nonzero element of a normalized coefficient set has absolute value at least `1`. -/
theorem IsNormalizedCoeffSet.one_le_abs {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    {s : ℝ} (hs : s ∈ S) (hs0 : s ≠ 0) : 1 ≤ |s| :=
  hS.2.2.2 s hs hs0

/-- A symmetric normalized coefficient set contains `-1`. -/
theorem IsNormalizedCoeffSet.neg_one_mem {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    (hsym : IsSymmetricCoeffSet S) : (-1 : ℝ) ∈ S :=
  neg_mem_of_isSymmetricCoeffSet hsym hS.one_mem

/-- `S` is a normalization of `T` when `S` is normalized and `T = c • S` for some `c ≠ 0`. -/
def IsNormalizationOf (S T : Set ℝ) : Prop :=
  IsNormalizedCoeffSet S ∧ ∃ c : ℝ, c ≠ 0 ∧ T = (c * ·) '' S

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».IsNormalizationOf`. -/
theorem isNormalizationOf_def (S T : Set ℝ) :
    IsNormalizationOf S T ↔ IsNormalizedCoeffSet S ∧ ∃ c : ℝ, c ≠ 0 ∧ T = (c * ·) '' S :=
  Iff.rfl

/-- Normalization preserves symmetry of real coefficient sets. -/
theorem isSymmetricCoeffSet_of_isNormalizationOf {S T : Set ℝ}
    (hsym : IsSymmetricCoeffSet T) (hnorm : IsNormalizationOf S T) :
    IsSymmetricCoeffSet S := by
  rcases hnorm with ⟨_, c, hc, rfl⟩
  rw [isSymmetricCoeffSet_iff]
  intro x
  have hmem : ∀ y : ℝ, c * y ∈ (c * ·) '' S ↔ y ∈ S := fun y ↦
    ⟨fun ⟨z, hz, hzy⟩ ↦ (mul_left_cancel₀ hc hzy) ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
  calc
    x ∈ S ↔ c * x ∈ (c * ·) '' S := (hmem x).symm
    _ ↔ -(c * x) ∈ (c * ·) '' S := isSymmetricCoeffSet_iff.mp hsym (c * x)
    _ ↔ c * (-x) ∈ (c * ·) '' S := by rw [mul_neg]
    _ ↔ -x ∈ S := hmem (-x)

/-- Any two normalizations of the same real coefficient set agree up to sign. -/
theorem isNormalizationOf_eq_or_neg {S₁ S₂ T : Set ℝ}
    (h₁ : IsNormalizationOf S₁ T) (h₂ : IsNormalizationOf S₂ T) :
    S₁ = S₂ ∨ S₁ = -S₂ := by
  rcases h₁ with ⟨hS₁, c₁, hc₁, hT₁⟩
  rcases h₂ with ⟨hS₂, c₂, hc₂, hT₂⟩
  have hc₁_mem : c₁ ∈ T := hT₁ ▸ ⟨1, hS₁.one_mem, mul_one c₁⟩
  have hc₂_mem : c₂ ∈ T := hT₂ ▸ ⟨1, hS₂.one_mem, mul_one c₂⟩
  rw [hT₂] at hc₁_mem
  rw [hT₁] at hc₂_mem
  rcases hc₁_mem with ⟨s₂, hs₂, hs₂_eq⟩
  rcases hc₂_mem with ⟨s₁, hs₁, hs₁_eq⟩
  change c₂ * s₂ = c₁ at hs₂_eq
  change c₁ * s₁ = c₂ at hs₁_eq
  have hs₂_ne : s₂ ≠ 0 := by
    intro h0
    apply hc₁
    simpa [h0] using hs₂_eq.symm
  have hs₁_ne : s₁ ≠ 0 := by
    intro h0
    apply hc₂
    simpa [h0] using hs₁_eq.symm
  have hle₁ : |c₂| ≤ |c₁| := by
    calc
      |c₂| = |c₂| * 1 := (mul_one |c₂|).symm
      _ ≤ |c₂| * |s₂| := mul_le_mul_of_nonneg_left (hS₂.one_le_abs hs₂ hs₂_ne) (abs_nonneg c₂)
      _ = |c₁| := by rw [← abs_mul, hs₂_eq]
  have hle₂ : |c₁| ≤ |c₂| := by
    calc
      |c₁| = |c₁| * 1 := (mul_one |c₁|).symm
      _ ≤ |c₁| * |s₁| := mul_le_mul_of_nonneg_left (hS₁.one_le_abs hs₁ hs₁_ne) (abs_nonneg c₁)
      _ = |c₂| := by rw [← abs_mul, hs₁_eq]
  rcases abs_eq_abs.mp (le_antisymm hle₂ hle₁) with hcc | hcc
  · left
    ext x
    have h1 : x ∈ S₁ ↔ c₁ * x ∈ T := by
      rw [hT₁]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ (mul_left_cancel₀ hc₁ hyx) ▸ hy⟩
    have h2 : x ∈ S₂ ↔ c₁ * x ∈ T := by
      rw [hT₂, hcc]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ (mul_left_cancel₀ hc₂ hyx) ▸ hy⟩
    exact h1.trans h2.symm
  · right
    ext x
    have h1 : x ∈ S₁ ↔ c₁ * x ∈ T := by
      rw [hT₁]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ (mul_left_cancel₀ hc₁ hyx) ▸ hy⟩
    have h2 : -x ∈ S₂ ↔ c₁ * x ∈ T := by
      rw [hT₂, hcc, neg_mul, ← mul_neg]
      exact ⟨fun hx ↦ ⟨-x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ (mul_left_cancel₀ hc₂ hyx) ▸ hy⟩
    exact h1.trans (h2.symm.trans (Set.mem_neg (s := S₂) (a := x)).symm)

/-- A symmetric real coefficient set has at most one normalization. -/
theorem isNormalizationOf_unique_of_isSymmetricCoeffSet {S₁ S₂ T : Set ℝ}
    (hsym : IsSymmetricCoeffSet T) (h₁ : IsNormalizationOf S₁ T) (h₂ : IsNormalizationOf S₂ T) :
    S₁ = S₂ := by
  rcases isNormalizationOf_eq_or_neg h₁ h₂ with rfl | hneg
  · rfl
  · rw [hneg]
    exact isSymmetricCoeffSet_of_isNormalizationOf hsym h₂

/-! ### Extrema and ratio bounds -/

/-- Minimum nonzero norm among elements of `S`, defaulting to `0` when `S \ {0}` is empty. -/
noncomputable def minPosNorm {α : Type*} [Zero α] [Norm α] (S : Set α) : ℝ :=
  sInf ((fun s ↦ ‖s‖) '' (S \ {0}))

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».minPosNorm`. -/
theorem minPosNorm_def {α : Type*} [Zero α] [Norm α] (S : Set α) :
    minPosNorm S = sInf ((fun s ↦ ‖s‖) '' (S \ {0})) :=
  rfl

/-- `minPosNorm S` is always nonnegative for seminormed additive groups. -/
theorem minPosNorm_nonneg {α : Type*} [SeminormedAddGroup α] (S : Set α) :
    0 ≤ minPosNorm S := by
  rw [minPosNorm_def]
  apply Real.sInf_nonneg
  rintro _ ⟨s, _, rfl⟩
  exact norm_nonneg s

/-- Every nonzero element `s ∈ S` has norm at least `minPosNorm S`. -/
theorem minPosNorm_le_norm {α : Type*} [SeminormedAddGroup α] {S : Set α} {s : α}
    (hs : s ∈ S) (hs0 : s ≠ 0) : minPosNorm S ≤ ‖s‖ := by
  rw [minPosNorm_def]
  refine csInf_le ⟨0, ?_⟩ ⟨s, ⟨hs, hs0⟩, rfl⟩
  rintro _ ⟨t, _, rfl⟩
  exact norm_nonneg t

/-- On a finite set with a nonzero element, `minPosNorm S` is attained at some nonzero `t ∈ S`. -/
theorem exists_mem_norm_eq_minPosNorm {α : Type*} [NormedAddGroup α] {S : Set α}
    (hfin : S.Finite) (hne : ∃ s ∈ S, s ≠ 0) :
    ∃ t ∈ S, t ≠ 0 ∧ ‖t‖ = minPosNorm S := by
  classical
  let A : Set ℝ := (fun s ↦ ‖s‖) '' (S \ {0})
  have hAfin : A.Finite := (hfin.subset Set.sdiff_subset).image _
  have hAne : A.Nonempty := by
    rcases hne with ⟨s, hs, hs0⟩
    exact ⟨‖s‖, s, ⟨hs, hs0⟩, rfl⟩
  have hmin : hAfin.toFinset.min' (hAfin.toFinset_nonempty.mpr hAne) ∈ A :=
    (hAfin.mem_toFinset).mp (Finset.min'_mem _ _)
  have hsInf : sInf A = hAfin.toFinset.min' (hAfin.toFinset_nonempty.mpr hAne) := by
    apply le_antisymm
    · exact csInf_le ⟨0, fun _ ⟨t, _, ht⟩ ↦ ht ▸ norm_nonneg t⟩ hmin
    · exact le_csInf hAne fun x hx ↦ Finset.min'_le _ _ (hAfin.mem_toFinset.mpr hx)
  rcases hmin with ⟨t, ⟨ht, ht0⟩, hteq⟩
  exact ⟨t, ht, ht0, hteq.trans (minPosNorm_def S ▸ hsInf).symm⟩

/-- On a finite set with a nonzero element, `minPosNorm S` is strictly positive. -/
theorem minPosNorm_pos_of_finite {α : Type*} [NormedAddGroup α] {S : Set α}
    (hfin : S.Finite) (hne : ∃ s ∈ S, s ≠ 0) :
    0 < minPosNorm S := by
  rcases exists_mem_norm_eq_minPosNorm hfin hne with ⟨t, _, ht0, hteq⟩
  rw [← hteq]
  exact norm_pos_iff.mpr ht0

/-- Every normalized real coefficient set has `minPosNorm S = 1`. -/
theorem minPosNorm_eq_one_of_isNormalizedCoeffSet {S : Set ℝ} (hS : IsNormalizedCoeffSet S) :
    minPosNorm S = 1 := by
  apply le_antisymm
  · simpa using minPosNorm_le_norm hS.one_mem one_ne_zero
  · rw [minPosNorm_def]
    refine le_csInf ⟨‖(1 : ℝ)‖, 1, ⟨hS.one_mem, one_ne_zero⟩, rfl⟩ ?_
    rintro _ ⟨s, ⟨hs, hs0⟩, rfl⟩
    simpa [Real.norm_eq_abs] using hS.one_le_abs hs hs0

/-- Embedding `S : Set ℝ` into `ℂ` preserves `minPosNorm`. -/
theorem minPosNorm_image_ofReal (S : Set ℝ) :
    minPosNorm (Complex.ofReal '' S) = minPosNorm S := by
  simp only [minPosNorm_def]
  congr 1
  ext x
  constructor
  · rintro ⟨z, ⟨⟨s, hs, rfl⟩, hz0⟩, rfl⟩
    have hs0 : s ≠ 0 := fun h0 ↦ hz0 (by simp [h0])
    exact ⟨s, ⟨hs, hs0⟩, by simp⟩
  · rintro ⟨s, ⟨hs, hs0⟩, rfl⟩
    have hz0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
    exact ⟨(s : ℂ), ⟨⟨s, hs, rfl⟩, hz0⟩, by simp⟩

/-- Scaling a set of real numbers by `c ≠ 0` scales `minPosNorm` by `|c|`. -/
theorem minPosNorm_image_mul {S : Set ℝ} {c : ℝ} (hc : c ≠ 0) :
    minPosNorm ((c * ·) '' S) = |c| * minPosNorm S := by
  have himg : ((fun s : ℝ ↦ ‖s‖) '' (((c * ·) '' S) \ {0})) =
      (|c| * ·) '' ((fun s : ℝ ↦ ‖s‖) '' (S \ {0})) := by
    ext x
    constructor
    · rintro ⟨y, ⟨⟨s, hs, rfl⟩, hy0⟩, rfl⟩
      have hs0 : s ≠ 0 := fun h0 ↦ hy0 (by simp [h0])
      refine ⟨‖s‖, ⟨s, ⟨hs, hs0⟩, rfl⟩, ?_⟩
      simp [Real.norm_eq_abs]
    · rintro ⟨r, ⟨s, ⟨hs, hs0⟩, rfl⟩, rfl⟩
      refine ⟨c * s, ⟨⟨s, hs, rfl⟩, mul_ne_zero hc hs0⟩, ?_⟩
      simp [Real.norm_eq_abs]
  rw [minPosNorm_def, minPosNorm_def, himg]
  let A : Set ℝ := (fun s : ℝ ↦ ‖s‖) '' (S \ {0})
  change sInf ((|c| * ·) '' A) = |c| * sInf A
  by_cases hne : A.Nonempty
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hbdd : BddBelow A := ⟨0, fun _ ⟨s, _, hs⟩ ↦ hs ▸ norm_nonneg s⟩
    have hbdd_mul : BddBelow ((|c| * ·) '' A) :=
      ⟨0, fun _ ⟨r, hr, hr_eq⟩ ↦ hr_eq ▸ mul_nonneg hc_pos.le
        (by rcases hr with ⟨s, _, rfl⟩; exact norm_nonneg s)⟩
    apply le_antisymm
    · rw [← div_le_iff₀' hc_pos]
      refine le_csInf hne fun r hr ↦ ?_
      rw [div_le_iff₀' hc_pos]
      exact csInf_le hbdd_mul ⟨r, hr, rfl⟩
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨r, hr, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd hr) hc_pos.le
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

/-- Every finite set of real numbers containing a nonzero element admits a normalization. -/
theorem exists_isNormalizationOf {T : Set ℝ} (hfin : T.Finite) (hne : ∃ t ∈ T, t ≠ 0) :
    ∃ S : Set ℝ, IsNormalizationOf S T := by
  rcases exists_mem_norm_eq_minPosNorm hfin hne with ⟨c, hcT, hc0, hceq⟩
  have hc_pos : 0 < |c| := abs_pos.mpr hc0
  have hceq' : |c| = minPosNorm T := by simpa [Real.norm_eq_abs] using hceq
  refine ⟨(c⁻¹ * ·) '' T, ?_, c, hc0, ?_⟩
  · refine ⟨hfin.image _, ⟨1, c, hcT, inv_mul_cancel₀ hc0⟩, ⟨c, hcT, inv_mul_cancel₀ hc0⟩, ?_⟩
    rintro s ⟨t, htT, rfl⟩ hs0
    have ht0 : t ≠ 0 := fun h0 ↦ hs0 (by simp [h0])
    have hle' : minPosNorm T ≤ |t| := by
      simpa [Real.norm_eq_abs] using minPosNorm_le_norm htT ht0
    have hle : |c| ≤ |t| := hceq'.symm ▸ hle'
    rw [abs_mul, abs_inv]
    calc
      1 = |c|⁻¹ * |c| := (inv_mul_cancel₀ hc_pos.ne').symm
      _ ≤ |c|⁻¹ * |t| := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (abs_nonneg c))
  · ext t
    constructor
    · intro ht
      exact ⟨c⁻¹ * t, ⟨t, ht, rfl⟩, mul_inv_cancel_left₀ hc0 t⟩
    · rintro ⟨s, ⟨t', ht', rfl⟩, rfl⟩
      simpa [mul_inv_cancel_left₀ hc0 t'] using ht'

/-- Maximum norm of elements of `S`, defaulting to `0` on empty or unbounded sets. -/
noncomputable def maxAbsCoeff {α : Type*} [Norm α] (S : Set α) : ℝ :=
  sSup ((fun s ↦ ‖s‖) '' S)

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».maxAbsCoeff`. -/
theorem maxAbsCoeff_def {α : Type*} [Norm α] (S : Set α) :
    maxAbsCoeff S = sSup ((fun s ↦ ‖s‖) '' S) :=
  rfl

/-- `maxAbsCoeff S` is unconditionally nonnegative on any seminormed additive group. -/
theorem maxAbsCoeff_nonneg {α : Type*} [SeminormedAddGroup α] (S : Set α) :
    0 ≤ maxAbsCoeff S := by
  rw [maxAbsCoeff_def]
  apply Real.sSup_nonneg
  rintro _ ⟨s, _, rfl⟩
  exact norm_nonneg s

/-- Every element of a bounded set `S` has norm at most `maxAbsCoeff S`. -/
theorem norm_le_maxAbsCoeff {α : Type*} [SeminormedAddGroup α] {S : Set α}
    (hbdd : Bornology.IsBounded S) {s : α} (hs : s ∈ S) :
    ‖s‖ ≤ maxAbsCoeff S := by
  rw [maxAbsCoeff_def]
  refine le_csSup ?_ ⟨s, hs, rfl⟩
  rcases hbdd.exists_norm_le with ⟨C, hC⟩
  exact ⟨C, fun _ ⟨t, ht, hteq⟩ ↦ hteq ▸ hC t ht⟩

/-- Every element of a finite set `S` has norm at most `maxAbsCoeff S`. -/
theorem norm_le_maxAbsCoeff_of_finite {α : Type*} [SeminormedAddGroup α] {S : Set α}
    (hfin : S.Finite) {s : α} (hs : s ∈ S) :
    ‖s‖ ≤ maxAbsCoeff S :=
  norm_le_maxAbsCoeff hfin.isBounded hs

/-- On a finite nonempty set, `maxAbsCoeff S` is attained by some element `s ∈ S`. -/
theorem exists_mem_norm_eq_maxAbsCoeff {α : Type*} [SeminormedAddGroup α] {S : Set α}
    (hfin : S.Finite) (hne : S.Nonempty) :
    ∃ s ∈ S, ‖s‖ = maxAbsCoeff S := by
  classical
  let A : Set ℝ := (fun s ↦ ‖s‖) '' S
  have hAfin : A.Finite := hfin.image _
  have hAne : A.Nonempty := hne.image _
  have hmax : hAfin.toFinset.max' (hAfin.toFinset_nonempty.mpr hAne) ∈ A :=
    (hAfin.mem_toFinset).mp (Finset.max'_mem _ _)
  have hsSup : sSup A = hAfin.toFinset.max' (hAfin.toFinset_nonempty.mpr hAne) := by
    apply le_antisymm
    · exact csSup_le hAne fun x hx ↦ Finset.le_max' _ _ (hAfin.mem_toFinset.mpr hx)
    · exact le_csSup hAfin.bddAbove hmax
  rcases hmax with ⟨s, hs, hseq⟩
  exact ⟨s, hs, hseq.trans (maxAbsCoeff_def S ▸ hsSup).symm⟩

/-- Upper-bound characterization of `maxAbsCoeff` on bounded sets. -/
theorem maxAbsCoeff_le_iff {α : Type*} [SeminormedAddGroup α] {S : Set α}
    (hbdd : Bornology.IsBounded S) {M : ℝ} (hM : 0 ≤ M) :
    maxAbsCoeff S ≤ M ↔ ∀ s ∈ S, ‖s‖ ≤ M := by
  constructor
  · intro hle s hs
    exact (norm_le_maxAbsCoeff hbdd hs).trans hle
  · intro hbound
    rw [maxAbsCoeff_def]
    by_cases hne : S.Nonempty
    · exact csSup_le (hne.image _) fun _ ⟨s, hs, hseq⟩ ↦ hseq ▸ hbound s hs
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simpa [hne] using hM

/-- A normalized real coefficient set satisfies `1 ≤ maxAbsCoeff S`. -/
theorem one_le_maxAbsCoeff_of_isNormalizedCoeffSet {S : Set ℝ} (hS : IsNormalizedCoeffSet S) :
    1 ≤ maxAbsCoeff S := by
  simpa using norm_le_maxAbsCoeff_of_finite hS.finite hS.one_mem

/-- For a finite nonempty symmetric real set, `maxAbsCoeff S` belongs to `S`. -/
theorem maxAbsCoeff_mem_of_isSymmetric_finite {S : Set ℝ}
    (hfin : S.Finite) (hne : S.Nonempty) (hsym : IsSymmetricCoeffSet S) :
    maxAbsCoeff S ∈ S := by
  rcases exists_mem_norm_eq_maxAbsCoeff hfin hne with ⟨s, hs, hseq⟩
  have hsabs : |s| = maxAbsCoeff S := by simpa [Real.norm_eq_abs] using hseq
  rcases abs_eq (maxAbsCoeff_nonneg S) |>.mp hsabs with rfl | hneg
  · exact hs
  · have hns := neg_mem_of_isSymmetricCoeffSet hsym hs
    have heq : -s = maxAbsCoeff S := by linarith
    exact heq ▸ hns

/-- For a finite nonempty symmetric real set, `-maxAbsCoeff S` belongs to `S`. -/
theorem neg_maxAbsCoeff_mem_of_isSymmetric_finite {S : Set ℝ}
    (hfin : S.Finite) (hne : S.Nonempty) (hsym : IsSymmetricCoeffSet S) :
    -maxAbsCoeff S ∈ S :=
  neg_mem_of_isSymmetricCoeffSet hsym (maxAbsCoeff_mem_of_isSymmetric_finite hfin hne hsym)

/-- For a finite nonempty symmetric real set, `sSup S = maxAbsCoeff S`. -/
theorem sSup_eq_maxAbsCoeff_of_isSymmetric_finite {S : Set ℝ}
    (hfin : S.Finite) (hne : S.Nonempty) (hsym : IsSymmetricCoeffSet S) :
    sSup S = maxAbsCoeff S := by
  apply le_antisymm
  · refine csSup_le hne fun s hs ↦ ?_
    have hle : |s| ≤ maxAbsCoeff S := by
      simpa [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hfin hs
    exact (le_abs_self s).trans hle
  · exact le_csSup hfin.bddAbove (maxAbsCoeff_mem_of_isSymmetric_finite hfin hne hsym)

/-- For a finite nonempty symmetric real set, `sInf S = -maxAbsCoeff S`. -/
theorem sInf_eq_neg_maxAbsCoeff_of_isSymmetric_finite {S : Set ℝ}
    (hfin : S.Finite) (hne : S.Nonempty) (hsym : IsSymmetricCoeffSet S) :
    sInf S = -maxAbsCoeff S := by
  apply le_antisymm
  · exact csInf_le hfin.bddBelow (neg_maxAbsCoeff_mem_of_isSymmetric_finite hfin hne hsym)
  · refine le_csInf hne fun s hs ↦ ?_
    have hle : |s| ≤ maxAbsCoeff S := by
      simpa [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hfin hs
    exact neg_le.mp ((neg_le_abs s).trans hle)

/-- Embedding `S : Set ℝ` into `ℂ` preserves `maxAbsCoeff`. -/
theorem maxAbsCoeff_image_ofReal (S : Set ℝ) :
    maxAbsCoeff (Complex.ofReal '' S) = maxAbsCoeff S := by
  simp only [maxAbsCoeff_def]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, by simp⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(s : ℂ), ⟨s, hs, rfl⟩, by simp⟩

/-- Maximum pairwise coefficient ratio `‖s‖ / ‖t‖` for `s, t ∈ S` with `t ≠ 0`. -/
noncomputable def coeffRatioMax (S : Set ℂ) : ℝ :=
  sSup {x : ℝ | ∃ s ∈ S, ∃ t ∈ S, t ≠ 0 ∧ x = ‖s‖ / ‖t‖}

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».coeffRatioMax`. -/
theorem coeffRatioMax_def (S : Set ℂ) :
    coeffRatioMax S = sSup {x : ℝ | ∃ s ∈ S, ∃ t ∈ S, t ≠ 0 ∧ x = ‖s‖ / ‖t‖} :=
  rfl

/-- `coeffRatioMax S` is unconditionally nonnegative. -/
theorem coeffRatioMax_nonneg (S : Set ℂ) : 0 ≤ coeffRatioMax S := by
  rw [coeffRatioMax_def]
  apply Real.sSup_nonneg
  rintro x ⟨s, _, t, _, _, rfl⟩
  exact div_nonneg (norm_nonneg s) (norm_nonneg t)

/-- On a finite complex set with a nonzero element, `coeffRatioMax S` equals
`maxAbsCoeff S / minPosNorm S`. -/
theorem coeffRatioMax_eq_div {S : Set ℂ} (hfin : S.Finite) (hne : ∃ t ∈ S, t ≠ 0) :
    coeffRatioMax S = maxAbsCoeff S / minPosNorm S := by
  let R : Set ℝ := {x : ℝ | ∃ s ∈ S, ∃ t ∈ S, t ≠ 0 ∧ x = ‖s‖ / ‖t‖}
  have hm_pos : 0 < minPosNorm S := minPosNorm_pos_of_finite hfin hne
  have hS_ne : S.Nonempty := let ⟨t, ht, _⟩ := hne; ⟨t, ht⟩
  have hR_ne : R.Nonempty := by
    rcases hne with ⟨t, ht, ht0⟩
    exact ⟨‖t‖ / ‖t‖, t, ht, t, ht, ht0, rfl⟩
  have hR_le : ∀ x ∈ R, x ≤ maxAbsCoeff S / minPosNorm S := by
    rintro x ⟨s, hs, t, ht, ht0, rfl⟩
    exact div_le_div₀ (maxAbsCoeff_nonneg S) (norm_le_maxAbsCoeff_of_finite hfin hs)
      hm_pos (minPosNorm_le_norm ht ht0)
  have hR_bdd : BddAbove R := ⟨maxAbsCoeff S / minPosNorm S, hR_le⟩
  apply le_antisymm
  · rw [coeffRatioMax_def]
    exact csSup_le hR_ne hR_le
  · rcases exists_mem_norm_eq_maxAbsCoeff hfin hS_ne with ⟨s₀, hs₀, hs₀_eq⟩
    rcases exists_mem_norm_eq_minPosNorm hfin hne with ⟨t₀, ht₀, ht₀0, ht₀_eq⟩
    rw [← hs₀_eq, ← ht₀_eq, coeffRatioMax_def]
    exact le_csSup hR_bdd ⟨s₀, hs₀, t₀, ht₀, ht₀0, rfl⟩

/-- On a finite complex set with a nonzero element, `1 ≤ coeffRatioMax S`. -/
theorem one_le_coeffRatioMax {S : Set ℂ} (hfin : S.Finite) (hne : ∃ t ∈ S, t ≠ 0) :
    1 ≤ coeffRatioMax S := by
  rw [coeffRatioMax_eq_div hfin hne]
  rcases hne with ⟨t, ht, ht0⟩
  have hm_pos : 0 < minPosNorm S := minPosNorm_pos_of_finite hfin ⟨t, ht, ht0⟩
  exact (one_le_div hm_pos).mpr
    ((minPosNorm_le_norm ht ht0).trans (norm_le_maxAbsCoeff_of_finite hfin ht))

/-- On a finite complex set, every nonzero-denominator ratio `‖s‖ / ‖t‖` is at most
`coeffRatioMax S`. -/
theorem div_norm_le_coeffRatioMax {S : Set ℂ} (hfin : S.Finite)
    {s t : ℂ} (hs : s ∈ S) (ht : t ∈ S) (ht0 : t ≠ 0) :
    ‖s‖ / ‖t‖ ≤ coeffRatioMax S := by
  rw [coeffRatioMax_eq_div hfin ⟨t, ht, ht0⟩]
  exact div_le_div₀ (maxAbsCoeff_nonneg S) (norm_le_maxAbsCoeff_of_finite hfin hs)
    (minPosNorm_pos_of_finite hfin ⟨t, ht, ht0⟩) (minPosNorm_le_norm ht ht0)

/-- For a normalized real coefficient set embedded in `ℂ`, `coeffRatioMax` equals
`maxAbsCoeff S`. -/
theorem coeffRatioMax_image_ofReal_of_isNormalizedCoeffSet {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) :
    coeffRatioMax (Complex.ofReal '' S) = maxAbsCoeff S := by
  have hfin : (Complex.ofReal '' S).Finite := hS.finite.image _
  have hne : ∃ t ∈ Complex.ofReal '' S, t ≠ 0 :=
    ⟨1, ⟨1, hS.one_mem, by simp⟩, one_ne_zero⟩
  rw [coeffRatioMax_eq_div hfin hne, maxAbsCoeff_image_ofReal, minPosNorm_image_ofReal,
    minPosNorm_eq_one_of_isNormalizedCoeffSet hS, div_one]

/-! ### Consecutive elements, relative gaps, total gap, and interval hitting -/

/-- `a` and `b` are consecutive elements of `S : Set ℝ` when `a, b ∈ S`, `a < b`, and no
element of `S` lies strictly between `a` and `b`. -/
def IsConsecutiveIn (S : Set ℝ) (a b : ℝ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a < b ∧ ∀ x ∈ S, ¬ (a < x ∧ x < b)

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».IsConsecutiveIn`. -/
theorem isConsecutiveIn_def (S : Set ℝ) (a b : ℝ) :
    IsConsecutiveIn S a b ↔ a ∈ S ∧ b ∈ S ∧ a < b ∧ ∀ x ∈ S, ¬ (a < x ∧ x < b) :=
  Iff.rfl

/-- Relative gap between two real numbers `s` and `t` with respect to `S`. -/
noncomputable def relativeGap (S : Set ℝ) (s t : ℝ) : ℝ :=
  |s - t| / minPosNorm S

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».relativeGap`. -/
theorem relativeGap_def (S : Set ℝ) (s t : ℝ) :
    relativeGap S s t = |s - t| / minPosNorm S :=
  rfl

/-- `relativeGap S s t` is nonnegative. -/
theorem relativeGap_nonneg (S : Set ℝ) (s t : ℝ) : 0 ≤ relativeGap S s t :=
  div_nonneg (abs_nonneg _) (minPosNorm_nonneg S)

/-- For a normalized real coefficient set, `relativeGap S s t = |s - t|`. -/
theorem relativeGap_eq_abs_sub_of_isNormalizedCoeffSet {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (s t : ℝ) :
    relativeGap S s t = |s - t| := by
  rw [relativeGap_def, minPosNorm_eq_one_of_isNormalizedCoeffSet hS, div_one]

/-- Total gap of `S : Set ℝ`, defined as the supremum of relative gaps between consecutive
elements of `S` (defaulting to `0` when `S` has no consecutive pair). -/
noncomputable def totalGap (S : Set ℝ) : ℝ :=
  sSup {g : ℝ | ∃ a b : ℝ, IsConsecutiveIn S a b ∧ g = relativeGap S a b}

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».totalGap`. -/
theorem totalGap_def (S : Set ℝ) :
    totalGap S = sSup {g : ℝ | ∃ a b : ℝ, IsConsecutiveIn S a b ∧ g = relativeGap S a b} :=
  rfl

/-- `totalGap S` is unconditionally nonnegative. -/
theorem totalGap_nonneg (S : Set ℝ) : 0 ≤ totalGap S := by
  rw [totalGap_def]
  apply Real.sSup_nonneg
  rintro g ⟨a, b, _, rfl⟩
  exact relativeGap_nonneg S a b

private theorem bddAbove_gapSet_of_finite {S : Set ℝ} (hfin : S.Finite) :
    BddAbove {g : ℝ | ∃ a b : ℝ, IsConsecutiveIn S a b ∧ g = relativeGap S a b} := by
  have hsub : {g : ℝ | ∃ a b : ℝ, IsConsecutiveIn S a b ∧ g = relativeGap S a b} ⊆
      (fun p : ℝ × ℝ ↦ relativeGap S p.1 p.2) '' (S ×ˢ S) := by
    rintro g ⟨a, b, ⟨ha, hb, _, _⟩, rfl⟩
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  exact (((hfin.prod hfin).image _).bddAbove).mono hsub

/-- On a finite set, the relative gap between any consecutive pair is at most `totalGap S`. -/
theorem relativeGap_le_totalGap_of_isConsecutiveIn {S : Set ℝ} (hfin : S.Finite)
    {a b : ℝ} (hab : IsConsecutiveIn S a b) :
    relativeGap S a b ≤ totalGap S := by
  rw [totalGap_def]
  exact le_csSup (bddAbove_gapSet_of_finite hfin) ⟨a, b, hab, rfl⟩

/-- On a finite normalized set, `b - a ≤ totalGap S` for any consecutive pair `a, b`. -/
theorem sub_le_totalGap_of_isConsecutiveIn {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    {a b : ℝ} (hab : IsConsecutiveIn S a b) :
    b - a ≤ totalGap S := by
  have hle := relativeGap_le_totalGap_of_isConsecutiveIn hS.finite hab
  rw [relativeGap_eq_abs_sub_of_isNormalizedCoeffSet hS, abs_sub_comm,
    abs_of_pos (sub_pos.mpr hab.2.2.1)] at hle
  exact hle

private theorem exists_isConsecutiveIn_of_lt {S : Set ℝ} (hfin : S.Finite)
    {a₀ b₀ : ℝ} (ha₀ : a₀ ∈ S) (hb₀ : b₀ ∈ S) (hlt : a₀ < b₀) :
    ∃ b : ℝ, IsConsecutiveIn S a₀ b := by
  classical
  let U : Set ℝ := {x ∈ S | a₀ < x}
  have hUfin : U.Finite := hfin.subset fun _ hx ↦ hx.1
  have hUne : U.Nonempty := ⟨b₀, hb₀, hlt⟩
  let b : ℝ := hUfin.toFinset.min' (hUfin.toFinset_nonempty.mpr hUne)
  have hbU : b ∈ U := (hUfin.mem_toFinset).mp (Finset.min'_mem _ _)
  refine ⟨b, ha₀, hbU.1, hbU.2, fun x hxS ⟨hax, hxb⟩ ↦ ?_⟩
  have hle : b ≤ x := Finset.min'_le _ _ (hUfin.mem_toFinset.mpr ⟨hxS, hax⟩)
  exact not_lt_of_ge hle hxb

/-- On a finite set containing two distinct elements, `totalGap S` is attained by a consecutive
pair in `S`. -/
theorem exists_isConsecutiveIn_eq_totalGap {S : Set ℝ} (hfin : S.Finite)
    (htwo : ∃ a ∈ S, ∃ b ∈ S, a < b) :
    ∃ a b : ℝ, IsConsecutiveIn S a b ∧ relativeGap S a b = totalGap S := by
  classical
  let G : Set ℝ := {g : ℝ | ∃ a b : ℝ, IsConsecutiveIn S a b ∧ g = relativeGap S a b}
  have hGfin : G.Finite := by
    refine ((hfin.prod hfin).image (fun p : ℝ × ℝ ↦ relativeGap S p.1 p.2)).subset ?_
    rintro g ⟨a, b, ⟨ha, hb, _, _⟩, rfl⟩
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  have hGne : G.Nonempty := by
    rcases htwo with ⟨a, ha, b, hb, hlt⟩
    rcases exists_isConsecutiveIn_of_lt hfin ha hb hlt with ⟨b', hb'⟩
    exact ⟨relativeGap S a b', a, b', hb', rfl⟩
  have hmax : hGfin.toFinset.max' (hGfin.toFinset_nonempty.mpr hGne) ∈ G :=
    (hGfin.mem_toFinset).mp (Finset.max'_mem _ _)
  have hsSup : totalGap S = hGfin.toFinset.max' (hGfin.toFinset_nonempty.mpr hGne) := by
    rw [totalGap_def]
    apply le_antisymm
    · exact csSup_le hGne fun g hg ↦ Finset.le_max' _ _ (hGfin.mem_toFinset.mpr hg)
    · exact le_csSup hGfin.bddAbove hmax
  rcases hmax with ⟨a, b, hab, hgeq⟩
  exact ⟨a, b, hab, hgeq.symm.trans hsSup.symm⟩

/-- Scaling a real coefficient set by any nonzero factor `c ≠ 0` preserves `totalGap`. -/
theorem totalGap_image_mul_eq {S : Set ℝ} {c : ℝ} (hc : c ≠ 0) :
    totalGap ((c * ·) '' S) = totalGap S := by
  rw [totalGap_def, totalGap_def]
  congr 1
  ext g
  have hgap : ∀ a b : ℝ, relativeGap ((c * ·) '' S) (c * a) (c * b) = relativeGap S a b := by
    intro a b
    rw [relativeGap_def, relativeGap_def, minPosNorm_image_mul hc, ← mul_sub, abs_mul]
    by_cases h0 : minPosNorm S = 0
    · simp [h0]
    · exact mul_div_mul_left _ _ (abs_ne_zero.mpr hc)
  constructor
  · rintro ⟨u, v, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, huv, hno⟩, rfl⟩
    dsimp only at huv ⊢
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · have hba : b < a := by nlinarith
      refine ⟨b, a, ⟨hb, ha, hba, fun x hxS ⟨hbx, hxa⟩ ↦ ?_⟩, ?_⟩
      · apply hno (c * x) ⟨x, hxS, rfl⟩
        constructor <;> nlinarith
      · rw [hgap a b, relativeGap_def, relativeGap_def, abs_sub_comm]
    · have hab : a < b := by nlinarith
      refine ⟨a, b, ⟨ha, hb, hab, fun x hxS ⟨hax, hxb⟩ ↦ ?_⟩, hgap a b⟩
      apply hno (c * x) ⟨x, hxS, rfl⟩
      constructor <;> nlinarith
  · rintro ⟨a, b, ⟨ha, hb, hab, hno⟩, rfl⟩
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · refine ⟨c * b, c * a, ⟨⟨b, hb, rfl⟩, ⟨a, ha, rfl⟩, by nlinarith, ?_⟩, ?_⟩
      · rintro _ ⟨x, hxS, rfl⟩ ⟨h1, h2⟩
        apply hno x hxS
        constructor <;> nlinarith
      · rw [hgap b a, relativeGap_def, relativeGap_def, abs_sub_comm]
    · refine ⟨c * a, c * b, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, by nlinarith, ?_⟩, ?_⟩
      · rintro _ ⟨x, hxS, rfl⟩ ⟨h1, h2⟩
        apply hno x hxS
        constructor <;> nlinarith
      · exact (hgap a b).symm

/-- Unified interval-hitting lemma: if `S` is finite with consecutive gaps bounded by `g`,
`a_min, a_max ∈ S`, `a_min ≤ v`, `u ≤ a_max`, and `g ≤ v - u`, then `S` meets `[u, v]`. -/
theorem exists_mem_Icc_of_consecutive_sub_le {S : Set ℝ} (hfin : S.Finite)
    {a_min a_max g u v : ℝ} (hmin : a_min ∈ S) (hmax : a_max ∈ S)
    (hgap : ∀ a b : ℝ, IsConsecutiveIn S a b → b - a ≤ g)
    (hmin_le : a_min ≤ v) (hle_max : u ≤ a_max) (hwidth : g ≤ v - u) :
    ∃ s ∈ S, u ≤ s ∧ s ≤ v := by
  classical
  by_contra hnone
  push Not at hnone
  have huv : u ≤ v := by
    by_contra hvu
    have hvu' : v < u := lt_of_not_ge hvu
    by_cases hmm : a_max ≤ a_min
    · linarith
    · have hlt : a_min < a_max := lt_of_not_ge hmm
      rcases exists_isConsecutiveIn_of_lt hfin hmin hmax hlt with ⟨b, hb⟩
      have hba := hgap a_min b hb
      have hpos : 0 < b - a_min := sub_pos.mpr hb.2.2.1
      linarith
  have hmin_lt : a_min < u := by
    by_contra hge
    have hu : u ≤ a_min := le_of_not_gt hge
    exact absurd hmin_le (not_le_of_gt (hnone a_min hmin hu))
  have hmax_gt : v < a_max := by
    by_cases hu : u ≤ a_max
    · exact hnone a_max hmax hu
    · exact absurd hle_max hu
  let A : Set ℝ := {s ∈ S | s < u}
  let B : Set ℝ := {s ∈ S | v < s}
  have hAfin : A.Finite := hfin.subset fun _ hx ↦ hx.1
  have hBfin : B.Finite := hfin.subset fun _ hx ↦ hx.1
  have hAne : A.Nonempty := ⟨a_min, hmin, hmin_lt⟩
  have hBne : B.Nonempty := ⟨a_max, hmax, hmax_gt⟩
  let a : ℝ := hAfin.toFinset.max' (hAfin.toFinset_nonempty.mpr hAne)
  let b : ℝ := hBfin.toFinset.min' (hBfin.toFinset_nonempty.mpr hBne)
  have haA : a ∈ A := (hAfin.mem_toFinset).mp (Finset.max'_mem _ _)
  have hbB : b ∈ B := (hBfin.mem_toFinset).mp (Finset.min'_mem _ _)
  have hab_lt : a < b := lt_of_lt_of_le haA.2 (le_trans huv hbB.2.le)
  have hconsec : IsConsecutiveIn S a b := by
    refine ⟨haA.1, hbB.1, hab_lt, fun x hxS ⟨hax, hxb⟩ ↦ ?_⟩
    by_cases hxu : x < u
    · exact not_lt_of_ge (Finset.le_max' _ _ (hAfin.mem_toFinset.mpr ⟨hxS, hxu⟩)) hax
    · have hvx : v < x := hnone x hxS (le_of_not_gt hxu)
      exact not_lt_of_ge (Finset.min'_le _ _ (hBfin.mem_toFinset.mpr ⟨hxS, hvx⟩)) hxb
  have hba := hgap a b hconsec
  linarith [haA.2, hbB.2]

/-- Specialization of the unified interval-hitting lemma to a normalized coefficient set `S`
with gap bound `totalGap S ≤ v - u`. -/
theorem exists_mem_Icc_of_totalGap_le {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    {a_min a_max u v : ℝ} (hmin : a_min ∈ S) (hmax : a_max ∈ S)
    (hmin_le : a_min ≤ v) (hle_max : u ≤ a_max) (hwidth : totalGap S ≤ v - u) :
    ∃ s ∈ S, u ≤ s ∧ s ≤ v :=
  exists_mem_Icc_of_consecutive_sub_le hS.finite hmin hmax
    (fun _ _ hab ↦ sub_le_totalGap_of_isConsecutiveIn hS hab) hmin_le hle_max hwidth

/-- If `S` is normalized with `-M, M ∈ S` and `totalGap S ≤ 2`, then for every `x` with
`|x| ≤ M + 1` there exists `s ∈ S` satisfying `|s + x| ≤ 1`. -/
theorem exists_mem_abs_add_le_one_of_totalGap_le_two {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    {M x : ℝ} (hneg : -M ∈ S) (hpos : M ∈ S) (hgap : totalGap S ≤ 2) (hx : |x| ≤ M + 1) :
    ∃ s ∈ S, |s + x| ≤ 1 := by
  have hx_bounds : -(M + 1) ≤ x ∧ x ≤ M + 1 := abs_le.mp hx
  rcases exists_mem_Icc_of_totalGap_le hS hneg hpos (u := -x - 1) (v := -x + 1)
      (by linarith) (by linarith) (by linarith) with ⟨s, hs, hlo, hhi⟩
  exact ⟨s, hs, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- If `S` is normalized with `-M, M ∈ S` and `totalGap S ≤ 1`, then for every `x` with
`-M ≤ x ≤ M + 1` there exists `s ∈ S` satisfying `0 ≤ s + x ∧ s + x ≤ 1`. -/
theorem exists_mem_add_mem_Icc_zero_one_of_totalGap_le_one {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) {M x : ℝ} (hneg : -M ∈ S) (hpos : M ∈ S)
    (hgap : totalGap S ≤ 1) (hx_lo : -M ≤ x) (hx_hi : x ≤ M + 1) :
    ∃ s ∈ S, 0 ≤ s + x ∧ s + x ≤ 1 := by
  rcases exists_mem_Icc_of_totalGap_le hS hneg hpos (u := -x) (v := 1 - x)
      (by linarith) (by linarith) (by linarith) with ⟨s, hs, hlo, hhi⟩
  exact ⟨s, hs, by linarith, by linarith⟩

/-- A real coefficient set `S` is an integer coefficient set when every element of `S` is an
integer cast. -/
def IsIntCoeffSet (S : Set ℝ) : Prop :=
  ∀ s ∈ S, ∃ k : ℤ, (k : ℝ) = s

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».IsIntCoeffSet`. -/
theorem isIntCoeffSet_def (S : Set ℝ) :
    IsIntCoeffSet S ↔ ∀ s ∈ S, ∃ k : ℤ, (k : ℝ) = s :=
  Iff.rfl

@[simp]
theorem isIntCoeffSet_image_intCast (S₀ : Set ℤ) :
    IsIntCoeffSet (((↑) : ℤ → ℝ) '' S₀) := by
  rintro s ⟨k, _, rfl⟩
  exact ⟨k, rfl⟩

@[simp]
theorem isIntCoeffSet_neg_iff {S : Set ℝ} :
    IsIntCoeffSet (-S) ↔ IsIntCoeffSet S := by
  constructor
  · intro h s hs
    have hns : -s ∈ -S := by simpa using hs
    rcases h (-s) hns with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    simpa [Int.cast_neg] using congrArg Neg.neg hk
  · intro h s hs
    rcases h (-s) (Set.mem_neg.mp hs) with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    simpa [Int.cast_neg] using congrArg Neg.neg hk

/-- The real image of a finite integer set containing `1` is a normalized coefficient set. -/
theorem isNormalizedCoeffSet_image_intCast {S₀ : Set ℤ} (hfin : S₀.Finite)
    (hone : (1 : ℤ) ∈ S₀) :
    IsNormalizedCoeffSet (((↑) : ℤ → ℝ) '' S₀) := by
  refine ⟨hfin.image _, ⟨(1 : ℝ), 1, hone, by simp⟩, ⟨1, hone, by simp⟩, ?_⟩
  rintro s ⟨k, _, rfl⟩ hk0
  have hk_ne : k ≠ 0 := fun h0 ↦ hk0 (by simp [h0])
  have hk_abs : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
  exact_mod_cast hk_abs

/-- In a normalized integer coefficient set, any nonzero element `s` with `|s| < 2` equals `1`
or `-1`. -/
theorem IsNormalizedCoeffSet.eq_one_or_neg_one_of_abs_lt_two {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hInt : IsIntCoeffSet S) {s : ℝ}
    (hs : s ∈ S) (hs0 : s ≠ 0) (hlt : |s| < 2) :
    s = 1 ∨ s = -1 := by
  rcases hInt s hs with ⟨k, rfl⟩
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := hS.one_le_abs hs hs0
  have h1z : (1 : ℤ) ≤ |k| := by exact_mod_cast h1
  have h2z : |k| < (2 : ℤ) := by exact_mod_cast hlt
  have hkz : |k| = 1 := by omega
  rcases abs_eq (by omega : (0 : ℤ) ≤ 1) |>.mp hkz with rfl | rfl <;> simp

/-- For a normalized integer coefficient set with at least two elements, `totalGap S` is a
positive natural number. -/
theorem exists_nat_totalGap_eq_of_isIntCoeffSet {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hInt : IsIntCoeffSet S) (htwo : S.Nontrivial) :
    ∃ n : ℕ, 1 ≤ n ∧ totalGap S = n := by
  rcases htwo with ⟨x, hx, y, hy, hxy⟩
  have hlt : ∃ a ∈ S, ∃ b ∈ S, a < b := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, hx, y, hy, h⟩
    · exact ⟨y, hy, x, hx, h⟩
  rcases exists_isConsecutiveIn_eq_totalGap hS.finite hlt with ⟨a, b, hab, hgap⟩
  rcases hInt a hab.1 with ⟨i, rfl⟩
  rcases hInt b hab.2.1 with ⟨j, rfl⟩
  have hij : i < j := by exact_mod_cast hab.2.2.1
  have hdiff_pos : 1 ≤ j - i := by omega
  refine ⟨(j - i).toNat, by omega, ?_⟩
  rw [← hgap, relativeGap_eq_abs_sub_of_isNormalizedCoeffSet hS, abs_sub_comm,
    abs_of_pos (sub_pos.mpr hab.2.2.1)]
  have hcast : (((j - i).toNat : ℕ) : ℤ) = j - i := Int.toNat_of_nonneg (by omega)
  exact_mod_cast hcast.symm

/-- For a normalized integer coefficient set with at least two elements, `1 ≤ totalGap S`. -/
theorem one_le_totalGap_of_isIntCoeffSet {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hInt : IsIntCoeffSet S) (htwo : S.Nontrivial) :
    1 ≤ totalGap S := by
  rcases exists_nat_totalGap_eq_of_isIntCoeffSet hS hInt htwo with ⟨n, hn, hgap⟩
  rw [hgap]
  exact_mod_cast hn

/-- For a normalized integer coefficient set with at least two elements, `totalGap S ≤ 2` if
and only if `totalGap S = 1 ∨ totalGap S = 2`. -/
theorem totalGap_le_two_iff_of_isIntCoeffSet {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hInt : IsIntCoeffSet S) (htwo : S.Nontrivial) :
    totalGap S ≤ 2 ↔ totalGap S = 1 ∨ totalGap S = 2 := by
  rcases exists_nat_totalGap_eq_of_isIntCoeffSet hS hInt htwo with ⟨n, hn, hgap⟩
  rw [hgap]
  constructor
  · intro hle
    have hn2 : n ≤ 2 := by exact_mod_cast hle
    have hcases : n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl <;> simp
  · rintro (h | h) <;> linarith

/-- For a normalized integer coefficient set with at least two elements, `¬ totalGap S ≤ 2` if
and only if `3 ≤ totalGap S`. -/
theorem not_totalGap_le_two_iff_three_le_of_isIntCoeffSet {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hInt : IsIntCoeffSet S) (htwo : S.Nontrivial) :
    ¬ totalGap S ≤ 2 ↔ 3 ≤ totalGap S := by
  rcases exists_nat_totalGap_eq_of_isIntCoeffSet hS hInt htwo with ⟨n, _, hgap⟩
  rw [hgap]
  constructor
  · intro hnot
    have h2 : ¬ n ≤ 2 := fun h ↦ hnot (by exact_mod_cast h)
    have h3 : 3 ≤ n := by omega
    exact_mod_cast h3
  · intro h3 h2
    linarith

/-- If `S` is a symmetric normalized integer coefficient set and every integer `k` with
`|k| < maxAbsCoeff S` satisfies `(k : ℝ) ∈ S ∨ ((k + 1 : ℤ) : ℝ) ∈ S`, then `totalGap S ≤ 2`. -/
theorem totalGap_le_two_of_forall_mem_or_add_one_mem {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) (hInt : IsIntCoeffSet S)
    (hstep : ∀ k : ℤ, |(k : ℝ)| < maxAbsCoeff S → (k : ℝ) ∈ S ∨ ((k + 1 : ℤ) : ℝ) ∈ S) :
    totalGap S ≤ 2 := by
  have htwo : ∃ a ∈ S, ∃ b ∈ S, a < b :=
    ⟨-1, hS.neg_one_mem hsym, 1, hS.one_mem, by norm_num⟩
  rcases exists_isConsecutiveIn_eq_totalGap hS.finite htwo with ⟨a, b, hab, hgap⟩
  rw [← hgap, relativeGap_eq_abs_sub_of_isNormalizedCoeffSet hS, abs_sub_comm,
    abs_of_pos (sub_pos.mpr hab.2.2.1)]
  by_contra hgt
  have h2lt : 2 < b - a := lt_of_not_ge hgt
  rcases hInt a hab.1 with ⟨i, rfl⟩
  rcases hInt b hab.2.1 with ⟨j, rfl⟩
  have hji : 3 ≤ j - i := by
    have hij_real : (2 : ℝ) < ((j - i : ℤ) : ℝ) := by
      push_cast
      exact h2lt
    have hij_int : (2 : ℤ) < j - i := by exact_mod_cast hij_real
    omega
  have ha_abs : |(i : ℝ)| ≤ maxAbsCoeff S := by
    simpa [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite hab.1
  have hb_abs : |(j : ℝ)| ≤ maxAbsCoeff S := by
    simpa [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite hab.2.1
  have ha_lo : -maxAbsCoeff S ≤ (i : ℝ) := (abs_le.mp ha_abs).1
  have hb_hi : (j : ℝ) ≤ maxAbsCoeff S := (abs_le.mp hb_abs).2
  have hk_abs : |((i + 1 : ℤ) : ℝ)| < maxAbsCoeff S := by
    rw [abs_lt]
    push_cast
    constructor
    · linarith
    · have hij2 : ((i + 2 : ℤ) : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast (by omega : i + 2 ≤ j)
      push_cast at hij2
      linarith
  rcases hstep (i + 1) hk_abs with h1 | h2
  · apply hab.2.2.2 ((i + 1 : ℤ) : ℝ) h1
    push_cast
    constructor
    · linarith
    · have hij2 : ((i + 1 : ℤ) : ℝ) < (j : ℝ) := by
        exact_mod_cast (by omega : i + 1 < j)
      push_cast at hij2
      exact hij2
  · apply hab.2.2.2 (((i + 1) + 1 : ℤ) : ℝ) h2
    push_cast
    constructor
    · linarith
    · have hij3 : ((i + 2 : ℤ) : ℝ) < (j : ℝ) := by
        exact_mod_cast (by omega : i + 2 < j)
      push_cast at hij3
      linarith

/-! ### Cauchy polynomial root annulus bound -/

/-- Any root `z` of a complex polynomial `∑ j ≤ n, p j * z ^ j = 0` with `p 0 ≠ 0` and
coefficient ratio bound `‖p j‖ / ‖p i‖ ≤ M` (`p i ≠ 0`) lies in the annulus
`(M + 1)⁻¹ ≤ ‖z‖ ≤ M + 1`. -/
theorem inv_add_one_le_norm_and_norm_le_add_one_of_poly_root {n : ℕ} {p : ℕ → ℂ} {z : ℂ}
    {M : ℝ} (hz : ∑ j ∈ Finset.range (n + 1), p j * z ^ j = 0) (hp0 : p 0 ≠ 0)
    (hM : ∀ i ≤ n, ∀ j ≤ n, p i ≠ 0 → ‖p j‖ / ‖p i‖ ≤ M) :
    (M + 1)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ M + 1 := by
  have h1M : 1 ≤ M := by
    have h00 := hM 0 (Nat.zero_le n) 0 (Nat.zero_le n) hp0
    rwa [div_self (norm_ne_zero_iff.mpr hp0)] at h00
  have hMp_pos : 0 < M + 1 := by linarith
  have hp0_pos : 0 < ‖p 0‖ := norm_pos_iff.mpr hp0
  have hz_ne : z ≠ 0 := by
    intro h0
    apply hp0
    have hsplit := Finset.sum_range_succ' (fun j ↦ p j * z ^ j) n
    rw [hz, h0] at hsplit
    simpa using hsplit.symm
  constructor
  · by_contra hlt
    have hz_lt_inv : ‖z‖ < (M + 1)⁻¹ := lt_of_not_ge hlt
    have hz_lt_one : ‖z‖ < 1 := lt_of_lt_of_le hz_lt_inv (inv_le_one_of_one_le₀ (by linarith))
    have hmul_lt : (M + 1) * ‖z‖ < 1 := by
      calc
        (M + 1) * ‖z‖ < (M + 1) * (M + 1)⁻¹ := mul_lt_mul_of_pos_left hz_lt_inv hMp_pos
        _ = 1 := mul_inv_cancel₀ hMp_pos.ne'
    have hp0_eq : p 0 = -∑ j ∈ Finset.range n, p (j + 1) * z ^ (j + 1) := by
      have hsplit := Finset.sum_range_succ' (fun j ↦ p j * z ^ j) n
      rw [hz] at hsplit
      simp only [pow_zero, mul_one] at hsplit
      exact eq_neg_of_add_eq_zero_right hsplit.symm
    have hnorm_le : ‖p 0‖ ≤ ∑ j ∈ Finset.range n, M * ‖p 0‖ * ‖z‖ ^ (j + 1) := by
      nth_rw 1 [hp0_eq]
      rw [norm_neg]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      have hj_le : j + 1 ≤ n := Finset.mem_range.mp hj
      have hrat : ‖p (j + 1)‖ ≤ M * ‖p 0‖ :=
        (div_le_iff₀ hp0_pos).mp (hM 0 (Nat.zero_le n) (j + 1) hj_le hp0)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right hrat (pow_nonneg (norm_nonneg z) _)
    have hsum_eq :
        (1 - ‖z‖) * ∑ j ∈ Finset.range n, ‖z‖ ^ (j + 1) = ‖z‖ * (1 - ‖z‖ ^ n) := by
      have hgeom : (1 - ‖z‖) * ∑ j ∈ Finset.range n, ‖z‖ ^ j = 1 - ‖z‖ ^ n := by
        have h := mul_neg_geom_sum ‖z‖ n
        linarith
      calc
        (1 - ‖z‖) * ∑ j ∈ Finset.range n, ‖z‖ ^ (j + 1)
            = (1 - ‖z‖) * (‖z‖ * ∑ j ∈ Finset.range n, ‖z‖ ^ j) := by
                simp only [pow_succ', ← Finset.mul_sum]
        _ = ‖z‖ * ((1 - ‖z‖) * ∑ j ∈ Finset.range n, ‖z‖ ^ j) := by ring
        _ = ‖z‖ * (1 - ‖z‖ ^ n) := by rw [hgeom]
    have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt_one
    have hbound : ‖p 0‖ * (1 - ‖z‖) ≤ M * ‖p 0‖ * ‖z‖ := by
      calc
        ‖p 0‖ * (1 - ‖z‖)
            ≤ (1 - ‖z‖) * ∑ j ∈ Finset.range n, M * ‖p 0‖ * ‖z‖ ^ (j + 1) := by
                rw [mul_comm ‖p 0‖ (1 - ‖z‖)]
                exact mul_le_mul_of_nonneg_left hnorm_le h1z_pos.le
        _ = M * ‖p 0‖ * ((1 - ‖z‖) * ∑ j ∈ Finset.range n, ‖z‖ ^ (j + 1)) := by
              rw [← Finset.mul_sum]; ring
        _ = M * ‖p 0‖ * (‖z‖ * (1 - ‖z‖ ^ n)) := by rw [hsum_eq]
        _ ≤ M * ‖p 0‖ * (‖z‖ * 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
              linarith [pow_nonneg (norm_nonneg z) n]
        _ = M * ‖p 0‖ * ‖z‖ := by ring
    have hle1 : 1 - ‖z‖ ≤ M * ‖z‖ := by
      have hsub : 0 ≤ (M * ‖z‖ - (1 - ‖z‖)) * ‖p 0‖ := by linarith
      have hfac := nonneg_of_mul_nonneg_left hsub hp0_pos
      linarith
    linarith
  · by_contra hgt
    have hz_gt : M + 1 < ‖z‖ := lt_of_not_ge hgt
    have hz_gt_one : 1 < ‖z‖ := lt_of_le_of_lt (by linarith) hz_gt
    have hz_pos : 0 < ‖z‖ := lt_trans zero_lt_one hz_gt_one
    classical
    let nz : Finset ℕ := (Finset.range (n + 1)).filter (fun j ↦ p j ≠ 0)
    have h0_mem : 0 ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), hp0⟩
    let d : ℕ := nz.max' ⟨0, h0_mem⟩
    have hd_mem : d ∈ nz := Finset.max'_mem nz ⟨0, h0_mem⟩
    have hd_le : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hd_mem).1)
    have hpd : p d ≠ 0 := (Finset.mem_filter.mp hd_mem).2
    have hpd_pos : 0 < ‖p d‖ := norm_pos_iff.mpr hpd
    have hsum_d : ∑ j ∈ Finset.range (d + 1), p j * z ^ j = 0 := by
      have hsplit : Finset.range (n + 1) = Finset.range (d + 1) ∪ Finset.Ico (d + 1) (n + 1) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range (d + 1)) (Finset.Ico (d + 1) (n + 1)) :=
        Finset.disjoint_iff_ne.mpr fun a ha b hb ↦ by
          simp only [Finset.mem_range] at ha
          simp only [Finset.mem_Ico] at hb
          omega
      rw [hsplit, Finset.sum_union hdisj] at hz
      have htail : ∑ j ∈ Finset.Ico (d + 1) (n + 1), p j * z ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj' := Finset.mem_Ico.mp hj
        have hpj0 : p j = 0 := by
          by_contra hpj
          have hmem : j ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj'.2, hpj⟩
          have hle := Finset.le_max' nz j hmem
          omega
        simp [hpj0]
      simpa [htail] using hz
    have hpd_eq : p d * z ^ d = -∑ j ∈ Finset.range d, p j * z ^ j :=
      eq_neg_of_add_eq_zero_right (by simpa [Finset.sum_range_succ] using hsum_d)
    have hnorm_le : ‖p d‖ * ‖z‖ ^ d ≤ ∑ j ∈ Finset.range d, M * ‖p d‖ * ‖z‖ ^ j := by
      have hnorm_lhs : ‖p d * z ^ d‖ = ‖p d‖ * ‖z‖ ^ d := by rw [norm_mul, norm_pow]
      rw [← hnorm_lhs, hpd_eq, norm_neg]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      have hj_le : j ≤ n := (Finset.mem_range.mp hj).le.trans hd_le
      have hrat : ‖p j‖ ≤ M * ‖p d‖ :=
        (div_le_iff₀ hpd_pos).mp (hM d hd_le j hj_le hpd)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right hrat (pow_nonneg (norm_nonneg z) _)
    have hz1_pos : 0 < ‖z‖ - 1 := sub_pos.mpr hz_gt_one
    have hgeom : (‖z‖ - 1) * ∑ j ∈ Finset.range d, ‖z‖ ^ j = ‖z‖ ^ d - 1 := by
      have h := mul_neg_geom_sum ‖z‖ d
      linarith
    have hbound : ‖p d‖ * ‖z‖ ^ d * (‖z‖ - 1) ≤ M * ‖p d‖ * (‖z‖ ^ d - 1) := by
      calc
        ‖p d‖ * ‖z‖ ^ d * (‖z‖ - 1)
            = (‖z‖ - 1) * (‖p d‖ * ‖z‖ ^ d) := by ring
        _ ≤ (‖z‖ - 1) * ∑ j ∈ Finset.range d, M * ‖p d‖ * ‖z‖ ^ j :=
              mul_le_mul_of_nonneg_left hnorm_le hz1_pos.le
        _ = M * ‖p d‖ * ((‖z‖ - 1) * ∑ j ∈ Finset.range d, ‖z‖ ^ j) := by
              rw [← Finset.mul_sum]; ring
        _ = M * ‖p d‖ * (‖z‖ ^ d - 1) := by rw [hgeom]
    have hlt_rhs : M * ‖p d‖ * (‖z‖ ^ d - 1) < M * ‖p d‖ * ‖z‖ ^ d := by
      refine mul_lt_mul_of_pos_left (sub_lt_self _ one_pos) (mul_pos (by linarith) hpd_pos)
    have hlt_lhs : ‖p d‖ * ‖z‖ ^ d * (‖z‖ - 1) < M * (‖p d‖ * ‖z‖ ^ d) := by
      linarith
    have hpos_pow : 0 < ‖p d‖ * ‖z‖ ^ d := mul_pos hpd_pos (pow_pos hz_pos d)
    have hsub_lt : ‖z‖ - 1 < M := by
      have hneg : (‖z‖ - 1 - M) * (‖p d‖ * ‖z‖ ^ d) < 0 := by linarith
      have hfac := neg_of_mul_neg_left hneg hpos_pow.le
      linarith
    linarith

/-- Polynomial formulation of Cauchy's root annulus bound for `P : Polynomial ℂ` with
`P.coeff 0 ≠ 0`. -/
theorem inv_add_one_le_norm_and_norm_le_add_one_of_polynomial_root (P : Polynomial ℂ)
    {z : ℂ} {M : ℝ} (hz : P.eval z = 0) (hp0 : P.coeff 0 ≠ 0)
    (hM : ∀ i ≤ P.natDegree, ∀ j ≤ P.natDegree, P.coeff i ≠ 0 → ‖P.coeff j‖ / ‖P.coeff i‖ ≤ M) :
    (M + 1)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ M + 1 := by
  rw [Polynomial.eval_eq_sum_range] at hz
  exact inv_add_one_le_norm_and_norm_le_add_one_of_poly_root hz hp0 hM

/-- Any root `z` of a polynomial with coefficients in a finite set `S : Set ℂ` and nonzero
constant term lies in the annulus `(coeffRatioMax S + 1)⁻¹ ≤ ‖z‖ ≤ coeffRatioMax S + 1`. -/
theorem cauchy_polynomial_root_annulus {S : Set ℂ} (hfin : S.Finite) {n : ℕ} {p : ℕ → ℂ}
    {z : ℂ} (hpS : ∀ j ≤ n, p j ∈ S) (hp0 : p 0 ≠ 0)
    (hz : ∑ j ∈ Finset.range (n + 1), p j * z ^ j = 0) :
    (coeffRatioMax S + 1)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ coeffRatioMax S + 1 :=
  inv_add_one_le_norm_and_norm_le_add_one_of_poly_root hz hp0 fun i hi j hj hi0 ↦
    div_norm_le_coeffRatioMax hfin (hpS j hj) (hpS i hi) hi0

/-! ### 1-step recursion sequence and polynomial zero criterion -/

/-- The 1-step Horner/quotient recursion sequence defined by `q₀ = p₀` and
`q_{j+1} = p_{j+1} + r * q_j`. -/
def oneStepSeq {R : Type*} [Semiring R] (p : ℕ → R) (r : R) : ℕ → R
  | 0 => p 0
  | j + 1 => p (j + 1) + r * oneStepSeq p r j

@[simp, grind =]
theorem oneStepSeq_zero {R : Type*} [Semiring R] (p : ℕ → R) (r : R) :
    oneStepSeq p r 0 = p 0 :=
  rfl

@[simp, grind =]
theorem oneStepSeq_succ {R : Type*} [Semiring R] (p : ℕ → R) (r : R) (j : ℕ) :
    oneStepSeq p r (j + 1) = p (j + 1) + r * oneStepSeq p r j :=
  rfl

/-- Recovering `p (j + 1)` from consecutive terms of `oneStepSeq p r`. -/
theorem eq_sub_mul_oneStepSeq {R : Type*} [Ring R] (p : ℕ → R) (r : R) (j : ℕ) :
    p (j + 1) = oneStepSeq p r (j + 1) - r * oneStepSeq p r j := by
  rw [oneStepSeq_succ, add_sub_cancel_right]

/-- Ring homomorphisms commute with `oneStepSeq`. -/
theorem oneStepSeq_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (p : ℕ → R) (r : R) (j : ℕ) :
    oneStepSeq (fun k ↦ f (p k)) (f r) j = f (oneStepSeq p r j) := by
  induction j with
  | zero => simp
  | succ j ih => simp [ih]

/-- Left multiplication by a constant commutes with `oneStepSeq`. -/
theorem oneStepSeq_const_mul {R : Type*} [CommSemiring R] (c : R) (p : ℕ → R) (r : R) (j : ℕ) :
    oneStepSeq (fun k ↦ c * p k) r j = c * oneStepSeq p r j := by
  induction j with
  | zero => simp
  | succ j ih =>
      simp only [oneStepSeq_succ, ih]
      ring

/-- Negating the coefficient sequence negates `oneStepSeq`. -/
theorem oneStepSeq_neg {R : Type*} [Ring R] (p : ℕ → R) (r : R) (j : ℕ) :
    oneStepSeq (fun k ↦ -p k) r j = -oneStepSeq p r j := by
  induction j with
  | zero => simp
  | succ j ih =>
      simp only [oneStepSeq_succ, ih, mul_neg, neg_add]

/-- Algebraic polynomial identity connecting `oneStepSeq p r` and partial sums of `∑ p_j z^j`. -/
theorem mul_sum_oneStepSeq_eq {R : Type*} [CommRing R] (p : ℕ → R) (r z : R) (n : ℕ) :
    (1 - r * z) * ∑ j ∈ Finset.range (n + 1), oneStepSeq p r j * z ^ j =
      (∑ j ∈ Finset.range (n + 1), p j * z ^ j) - r * oneStepSeq p r n * z ^ (n + 1) := by
  induction n with
  | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, oneStepSeq_zero, pow_zero, mul_one, pow_one]
      ring
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih,
        Finset.sum_range_succ (fun j ↦ p j * z ^ j) (n + 1), oneStepSeq_succ]
      ring

/-- Evaluation of a polynomial at `r⁻¹` in terms of `oneStepSeq p r n` for `r ≠ 0`. -/
theorem sum_mul_inv_pow_eq_oneStepSeq_mul_inv_pow {K : Type*} [Field K]
    (p : ℕ → K) {r : K} (hr : r ≠ 0) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), p j * (r⁻¹) ^ j = oneStepSeq p r n * (r⁻¹) ^ n := by
  have hid := mul_sum_oneStepSeq_eq p r r⁻¹ n
  rw [mul_inv_cancel₀ hr, sub_self, zero_mul] at hid
  have hterm : r * oneStepSeq p r n * (r⁻¹) ^ (n + 1) = oneStepSeq p r n * (r⁻¹) ^ n := by
    rw [pow_succ']
    calc
      r * oneStepSeq p r n * (r⁻¹ * (r⁻¹) ^ n) = (r * r⁻¹) * (oneStepSeq p r n * (r⁻¹) ^ n) := by
        ring
      _ = oneStepSeq p r n * (r⁻¹) ^ n := by rw [mul_inv_cancel₀ hr, one_mul]
  rw [hterm] at hid
  exact (sub_eq_zero.mp hid.symm)

/-- Polynomial zero criterion for the 1-step recursion (`r ≠ 0`): `∑_{j=0}^n p_j (1/r)^j = 0`
if and only if `oneStepSeq p r n = 0`. -/
theorem poly_eval_inv_eq_zero_iff_oneStepSeq_eq_zero {K : Type*} [Field K]
    (p : ℕ → K) {r : K} (hr : r ≠ 0) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), p j * (1 / r) ^ j = 0 ↔ oneStepSeq p r n = 0 := by
  simp only [one_div, sum_mul_inv_pow_eq_oneStepSeq_mul_inv_pow p hr n, mul_eq_zero]
  have hpow : (r⁻¹) ^ n ≠ 0 := pow_ne_zero n (inv_ne_zero hr)
  tauto

/-- Polynomial zero criterion for `P : Polynomial K` and `n ≥ P.natDegree` (`r ≠ 0`):
`P.eval (1 / r) = 0` if and only if `oneStepSeq (fun j ↦ P.coeff j) r n = 0`. -/
theorem polynomial_eval_inv_eq_zero_iff_oneStepSeq_eq_zero_of_le {K : Type*} [Field K]
    (P : Polynomial K) {r : K} (hr : r ≠ 0) {n : ℕ} (hn : P.natDegree ≤ n) :
    P.eval (1 / r) = 0 ↔ oneStepSeq (fun j ↦ P.coeff j) r n = 0 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  exact poly_eval_inv_eq_zero_iff_oneStepSeq_eq_zero (fun j ↦ P.coeff j) hr n

/-- Polynomial zero criterion for `P : Polynomial K` (`r ≠ 0`): `P.eval (1 / r) = 0` if and
only if `oneStepSeq (fun j ↦ P.coeff j) r P.natDegree = 0`. -/
theorem polynomial_eval_inv_eq_zero_iff_oneStepSeq_eq_zero {K : Type*} [Field K]
    (P : Polynomial K) {r : K} (hr : r ≠ 0) :
    P.eval (1 / r) = 0 ↔ oneStepSeq (fun j ↦ P.coeff j) r P.natDegree = 0 :=
  polynomial_eval_inv_eq_zero_iff_oneStepSeq_eq_zero_of_le P hr le_rfl

end Papers.arxiv_2505_18317
