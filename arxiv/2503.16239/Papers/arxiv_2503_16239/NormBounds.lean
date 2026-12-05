module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih-Yu Chang, "Generalized Double Operator Integrals: Finite Dimensions", arXiv:2503.16239v1,
https://arxiv.org/abs/2503.16239. Original paper copyright (c) 2025 Shih-Yu Chang, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2503_16239.AuxiliaryLemmas
public import Papers.arxiv_2503_16239.GDOIDefs

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Norm Bounds for Generalized Double Operator Integrals

This module formalizes Section 4 (Theorem 4) of Shih-Yu Chang, *Generalized Double Operator
Integrals: Finite Dimensions* (`arXiv:2503.16239v1`), establishing Frobenius-norm upper and lower
bounds for `gdoi β X₁ X₂ Y`:

1. **Unconditional bounds and counterexamples**: the reverse-triangle lower bound
   (`gdoi_norm_lower_bound_perm`, Eq. `eq2: thm: GDOI norm`) holds for all matrices `X₁, X₂, Y`
   via Lemma 3 (`converse_triangle_frobenius_norm_perm`). Explicit `2 × 2` counterexamples
   (`counterexample_thm_gdoi_norm_upper`, `counterexample_thm_gdoi_norm_lower`) show that the
   literal `max |β| ‖Y‖` upper bound (`eq1: thm: GDOI norm`) and `min β ‖Y‖` lower bound
   (`eq3: thm: GDOI norm`) fail for non-Hermitian `X₁, X₂` due to oblique spectral projectors
   having Frobenius norm `> 1`.
2. **Hermitian specialization**: when `X₁, X₂` are Hermitian, their spectral projectors are
   mutually orthogonal projections in the Frobenius inner product, so `gdoi` and `convDOI` satisfy
   the exact `max |β| ‖Y‖` upper bound (`gdoi_norm_le_of_isHermitian`,
   `convDOI_norm_le_of_isHermitian`) and the `min` lower bound (`gdoi_norm_ge_min_of_isHermitian`,
   `convDOI_norm_ge_min_of_isHermitian`).
3. **General non-Hermitian norm bounds**: exact bounds for arbitrary matrices `X₁, X₂` in
   terms of the spectral projector norms `‖spectralProj X_j lam_j‖` and nilpotent powers
   `‖(spectralNilp X_j lam_j) ^ q_j‖` (`gdoiPartPP_norm_le`, `gdoi_norm_le`).

## Main declarations

* `Papers.arxiv_2503_16239.gdoiPartPP_norm_le_of_isHermitian`,
  `Papers.arxiv_2503_16239.gdoi_norm_le_of_isHermitian`,
  `Papers.arxiv_2503_16239.convDOI_norm_le_of_isHermitian`,
  `Papers.arxiv_2503_16239.gdoiPartPP_norm_ge_min_of_isHermitian`,
  `Papers.arxiv_2503_16239.gdoi_norm_ge_min_of_isHermitian`,
  `Papers.arxiv_2503_16239.convDOI_norm_ge_min_of_isHermitian`:
  Hermitian Theorem 4 upper and lower bounds.
* `Papers.arxiv_2503_16239.gdoiPartPP_norm_le`, `Papers.arxiv_2503_16239.gdoi_norm_le`: general
  upper bounds for
  arbitrary non-Hermitian `X₁, X₂` with projector-norm factors.
* `Papers.arxiv_2503_16239.gdoi_norm_lower_bound_perm`: unconditional sorted reverse-triangle
  lower bound
  (`eq2: thm: GDOI norm`).
* `Papers.arxiv_2503_16239.counterexample_thm_gdoi_norm_upper`,
  `Papers.arxiv_2503_16239.counterexample_thm_gdoi_norm_lower`: `2 × 2` non-Hermitian
  counterexamples to
  Eqs. (`eq1: thm: GDOI norm`) and (`eq3: thm: GDOI norm`).

## Source correspondence

* `SpecialCase_and_DOI_v6.tex`:
  - Theorem 4 (`\label{thm: GDOI norm}`, lines 828–935), Eqs. (`eq1: thm: GDOI norm`),
    (`eq2: thm: GDOI norm`), (`eq3: thm: GDOI norm`).

## Formalization Notes

* Theorem 4 (`eq1: thm: GDOI norm`, `eq3: thm: GDOI norm`, lines 832–864): the upper bound with
  projector-free coefficients (`max |β| ‖Y‖` and nilpotent `max` pullouts) and the lower bound
  with `min β ‖Y‖` rely on pulling scalar extrema out of sums weighted by `P₁ Y P₂`, which is
  valid for Hermitian/normal matrices (`gdoi_norm_le_of_isHermitian`,
  `gdoi_norm_ge_min_of_isHermitian`) via Frobenius orthogonality of projections, but fails for
  general non-Hermitian matrices with oblique spectral projectors
  (`counterexample_thm_gdoi_norm_upper`, `counterexample_thm_gdoi_norm_lower`). The general sorted
  reverse-triangle bound (`gdoi_norm_lower_bound_perm`) holds unconditionally, and `gdoi_norm_le`
  gives the sharp general upper bound.
-/

@[expose] public section

namespace Papers.arxiv_2503_16239

open Complex Filter Finset Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace ENNReal NNReal

section OrthogonalityHelpers

private lemma norm_sum_sq_eq_sum_sq_of_inner_eq_zero {α ι : Type*}
    [Fintype ι] [DecidableEq ι] (s : Finset α) (f : α → Matrix ι ι ℂ)
    (horth : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ⟪f x, f y⟫_ℂ = 0) :
    ‖∑ x ∈ s, f x‖ ^ 2 = ∑ x ∈ s, ‖f x‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsum0 : ⟪f a, ∑ x ∈ t, f x⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun x hx ↦
        horth a (Finset.mem_insert_self a t) x (Finset.mem_insert_of_mem hx)
          (ne_of_mem_of_not_mem hx ha).symm
    have hadd := @norm_add_sq ℂ (Matrix ι ι ℂ) _ _ _ (f a) (∑ x ∈ t, f x)
    rw [hsum0, map_zero, mul_zero, add_zero] at hadd
    rw [hadd, ih fun x hx y hy hxy ↦
      horth x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy]

private lemma frobenius_norm_sq_eq_sum_hermitian_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (A : Matrix ι ι ℂ) :
    ‖A‖ ^ 2 = ∑ lam ∈ eigFinset X, ‖spectralProj X lam * A‖ ^ 2 := by
  have hsum : ∑ lam ∈ eigFinset X, spectralProj X lam * A = A := by
    rw [← Finset.sum_mul, sum_spectralProj, one_mul]
  have horth : ∀ lam ∈ eigFinset X, ∀ mu ∈ eigFinset X, lam ≠ mu →
      ⟪spectralProj X lam * A, spectralProj X mu * A⟫_ℂ = 0 := by
    intro lam _ mu _ hne
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
      (isHermitian_spectralProj_of_isHermitian hX lam).eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (spectralProj X lam) (spectralProj X mu) A,
      spectralProj_mul_of_ne hne, zero_mul, mul_zero, Matrix.trace_zero]
  conv_lhs => rw [← hsum]
  exact norm_sum_sq_eq_sum_sq_of_inner_eq_zero (eigFinset X) _ horth

private lemma frobenius_norm_sq_eq_sum_hermitian_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (A : Matrix ι ι ℂ) :
    ‖A‖ ^ 2 = ∑ lam ∈ eigFinset X, ‖A * spectralProj X lam‖ ^ 2 := by
  have hsum : ∑ lam ∈ eigFinset X, A * spectralProj X lam = A := by
    rw [← Finset.mul_sum, sum_spectralProj, mul_one]
  have horth : ∀ lam ∈ eigFinset X, ∀ mu ∈ eigFinset X, lam ≠ mu →
      ⟪A * spectralProj X lam, A * spectralProj X mu⟫_ℂ = 0 := by
    intro lam _ mu _ hne
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
      (isHermitian_spectralProj_of_isHermitian hX lam).eq, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, Matrix.mul_assoc A (spectralProj X mu) (spectralProj X lam),
      spectralProj_mul_of_ne hne.symm, mul_zero, zero_mul, Matrix.trace_zero]
  conv_lhs => rw [← hsum]
  exact norm_sum_sq_eq_sum_sq_of_inner_eq_zero (eigFinset X) _ horth

/-- Orthogonality of Frobenius norm under bilateral Hermitian spectral projections:
`‖∑ (λ₁, λ₂), c(λ₁, λ₂) • (P₁(λ₁) Y P₂(λ₂))‖ ^ 2 =
∑ λ₁, ∑ λ₂, ‖c(λ₁, λ₂)‖ ^ 2 * ‖P₁(λ₁) Y P₂(λ₂)‖ ^ 2`. -/
theorem frobenius_norm_sq_sum_spectralProj_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X₁ X₂ : Matrix ι ι ℂ} (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian)
    (c : ℂ × ℂ → ℂ) (Y : Matrix ι ι ℂ) :
    ‖∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        c (lam₁, lam₂) • (spectralProj X₁ lam₁ * Y * spectralProj X₂ lam₂)‖ ^ 2 =
      ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ‖c (lam₁, lam₂)‖ ^ 2 * ‖spectralProj X₁ lam₁ * Y * spectralProj X₂ lam₂‖ ^ 2 := by
  have houter : ∀ lam₁ ∈ eigFinset X₁, ∀ mu₁ ∈ eigFinset X₁, lam₁ ≠ mu₁ →
      ⟪∑ lam₂ ∈ eigFinset X₂, c (lam₁, lam₂) • (spectralProj X₁ lam₁ * Y * spectralProj X₂ lam₂),
        ∑ mu₂ ∈ eigFinset X₂,
          c (mu₁, mu₂) • (spectralProj X₁ mu₁ * Y * spectralProj X₂ mu₂)⟫_ℂ = 0 := by
    intro lam₁ _ mu₁ _ hne
    have hL : ∑ lam₂ ∈ eigFinset X₂,
          c (lam₁, lam₂) • (spectralProj X₁ lam₁ * Y * spectralProj X₂ lam₂) =
        spectralProj X₁ lam₁ * ∑ lam₂ ∈ eigFinset X₂,
          c (lam₁, lam₂) • (Y * spectralProj X₂ lam₂) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [mul_smul_comm, mul_assoc]
    have hR : ∑ mu₂ ∈ eigFinset X₂,
          c (mu₁, mu₂) • (spectralProj X₁ mu₁ * Y * spectralProj X₂ mu₂) =
        spectralProj X₁ mu₁ * ∑ mu₂ ∈ eigFinset X₂,
          c (mu₁, mu₂) • (Y * spectralProj X₂ mu₂) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [mul_smul_comm, mul_assoc]
    rw [hL, hR, Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
      (isHermitian_spectralProj_of_isHermitian hX₁ lam₁).eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (spectralProj X₁ lam₁) (spectralProj X₁ mu₁),
      spectralProj_mul_of_ne hne, zero_mul, mul_zero, Matrix.trace_zero]
  rw [norm_sum_sq_eq_sum_sq_of_inner_eq_zero (eigFinset X₁) _ houter]
  refine Finset.sum_congr rfl fun lam₁ _ ↦ ?_
  have hinner : ∀ lam₂ ∈ eigFinset X₂, ∀ mu₂ ∈ eigFinset X₂, lam₂ ≠ mu₂ →
      ⟪c (lam₁, lam₂) • (spectralProj X₁ lam₁ * Y * spectralProj X₂ lam₂),
        c (lam₁, mu₂) • (spectralProj X₁ lam₁ * Y * spectralProj X₂ mu₂)⟫_ℂ = 0 := by
    intro lam₂ _ mu₂ _ hne
    have hi : ⟪spectralProj X₁ lam₁ * Y * spectralProj X₂ lam₂,
        spectralProj X₁ lam₁ * Y * spectralProj X₂ mu₂⟫_ℂ = 0 := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
        (isHermitian_spectralProj_of_isHermitian hX₂ lam₂).eq, Matrix.trace_mul_comm,
        Matrix.mul_assoc (spectralProj X₁ lam₁ * Y) (spectralProj X₂ mu₂),
        ← Matrix.mul_assoc (spectralProj X₂ mu₂) (spectralProj X₂ lam₂),
        spectralProj_mul_of_ne hne.symm, zero_mul, mul_zero, Matrix.trace_zero]
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_smul,
      smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hi,
      mul_zero, mul_zero]
  rw [norm_sum_sq_eq_sum_sq_of_inner_eq_zero (eigFinset X₂) _ hinner]
  refine Finset.sum_congr rfl fun lam₂ _ ↦ ?_
  rw [norm_smul, mul_pow]

/-- Partition of `‖Y‖ ^ 2` under left and right Hermitian spectral projections of `X₁, X₂`. -/
theorem frobenius_norm_sq_eq_sum_bilateral_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X₁ X₂ : Matrix ι ι ℂ} (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian) (Y : Matrix ι ι ℂ) :
    ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ‖spectralProj X₁ lam₁ * Y * spectralProj X₂ lam₂‖ ^ 2 = ‖Y‖ ^ 2 := by
  have hleft := frobenius_norm_sq_eq_sum_hermitian_left hX₁ Y
  have hright : ∀ lam₁ ∈ eigFinset X₁,
      ∑ lam₂ ∈ eigFinset X₂, ‖spectralProj X₁ lam₁ * Y * spectralProj X₂ lam₂‖ ^ 2 =
        ‖spectralProj X₁ lam₁ * Y‖ ^ 2 := fun lam₁ _ ↦
    (frobenius_norm_sq_eq_sum_hermitian_right hX₂ (spectralProj X₁ lam₁ * Y)).symm
  rw [Finset.sum_congr rfl hright, ← hleft]

end OrthogonalityHelpers

/-! ### 1. Hermitian Upper and Lower Norm Bounds for GDOI and Conventional DOI -/

section HermitianBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma frobenius_norm_sum_bilateral_le_mul {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian)
    (c : ℂ × ℂ → ℂ) (Y : Matrix ι ι ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ‖c (lam₁, lam₂)‖ ≤ M) :
    ‖∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        c (lam₁, lam₂) • (spectralProj X₁ lam₁ * Y * spectralProj X₂ lam₂)‖ ≤ M * ‖Y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))).mp ?_
  rw [frobenius_norm_sq_sum_spectralProj_of_isHermitian hX₁ hX₂ c Y, mul_pow,
    ← frobenius_norm_sq_eq_sum_bilateral_hermitian hX₁ hX₂ Y, Finset.mul_sum]
  refine Finset.sum_le_sum fun lam₁ h₁ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun lam₂ h₂ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hM lam₁ h₁ lam₂ h₂) 2) (sq_nonneg _)

/-- Hermitian upper bound for `convDOI` (Theorem 4 Part I, `eq4-1: thm: GDOI norm`). -/
theorem convDOI_norm_le_of_isHermitian (β : ℂ × ℂ → ℂ) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian) (Y : Matrix ι ι ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ‖β (lam₁, lam₂)‖ ≤ M) :
    ‖convDOI β X₁ X₂ Y‖ ≤ M * ‖Y‖ := by
  rw [convDOI_def]
  exact frobenius_norm_sum_bilateral_le_mul hX₁ hX₂ β Y hM0 hM

/-- Hermitian upper bound for `gdoiPartPP` in terms of any uniform bound `M ≥ 0` on
`‖β (lam₁, lam₂)‖` over `eigFinset X₁ × eigFinset X₂`. -/
theorem gdoiPartPP_norm_le_of_isHermitian (β : ℂ × ℂ → ℂ) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian) (Y : Matrix ι ι ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ‖β (lam₁, lam₂)‖ ≤ M) :
    ‖gdoiPartPP β X₁ X₂ Y‖ ≤ M * ‖Y‖ := by
  rw [gdoiPartPP_def]
  exact frobenius_norm_sum_bilateral_le_mul hX₁ hX₂ β Y hM0 hM

/-- Hermitian Theorem 4 upper bound (`eq1: thm: GDOI norm`): for Hermitian `X₁, X₂`, the
nilpotent parts vanish and `‖gdoi β X₁ X₂ Y‖ ≤ M * ‖Y‖` whenever `M` bounds `‖β‖` on the
joint spectrum. -/
theorem gdoi_norm_le_of_isHermitian (β : ℂ × ℂ → ℂ) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian) (Y : Matrix ι ι ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ‖β (lam₁, lam₂)‖ ≤ M) :
    ‖gdoi β X₁ X₂ Y‖ ≤ M * ‖Y‖ := by
  rw [gdoi_eq_convDOI_of_isHermitian β hX₁ hX₂ Y]
  exact convDOI_norm_le_of_isHermitian β hX₁ hX₂ Y hM0 hM

/-- Supremum specialization of `gdoi_norm_le_of_isHermitian` matching the literal `max |β|`
coefficient of Theorem 4 (`eq1: thm: GDOI norm`). -/
theorem gdoi_norm_le_sup_of_isHermitian [Nonempty ι] (β : ℂ × ℂ → ℂ) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian) (Y : Matrix ι ι ℂ) :
    ‖gdoi β X₁ X₂ Y‖ ≤
      ((eigFinset X₁ ×ˢ eigFinset X₂).sup'
        ((eigFinset_nonempty X₁).product (eigFinset_nonempty X₂))
        (fun p ↦ ‖β p‖)) * ‖Y‖ := by
  have hne := (eigFinset_nonempty X₁).product (eigFinset_nonempty X₂)
  obtain ⟨p₀, hp₀⟩ := hne
  exact gdoi_norm_le_of_isHermitian β hX₁ hX₂ Y
    ((norm_nonneg (β p₀)).trans (Finset.le_sup' (fun p : ℂ × ℂ ↦ ‖β p‖) hp₀))
    fun lam₁ h₁ lam₂ h₂ ↦ Finset.le_sup' (fun p : ℂ × ℂ ↦ ‖β p‖) (Finset.mem_product.mpr ⟨h₁, h₂⟩)

/-- Hermitian lower bound for `gdoiPartPP` (`eq3: thm: GDOI norm` main term): when
`0 ≤ m ≤ ‖β (lam₁, lam₂)‖` on `eigFinset X₁ × eigFinset X₂`, `m * ‖Y‖ ≤ ‖gdoiPartPP β X₁ X₂ Y‖`. -/
theorem gdoiPartPP_norm_ge_min_of_isHermitian (β : ℂ × ℂ → ℂ) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian) (Y : Matrix ι ι ℂ) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, m ≤ ‖β (lam₁, lam₂)‖) :
    m * ‖Y‖ ≤ ‖gdoiPartPP β X₁ X₂ Y‖ := by
  refine (sq_le_sq₀ (mul_nonneg hm0 (norm_nonneg _)) (norm_nonneg _)).mp ?_
  rw [gdoiPartPP_def, frobenius_norm_sq_sum_spectralProj_of_isHermitian hX₁ hX₂ β Y, mul_pow,
    ← frobenius_norm_sq_eq_sum_bilateral_hermitian hX₁ hX₂ Y, Finset.mul_sum]
  refine Finset.sum_le_sum fun lam₁ h₁ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun lam₂ h₂ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hm0 (hm lam₁ h₁ lam₂ h₂) 2) (sq_nonneg _)

/-- Hermitian lower bound for `convDOI` (`eq3: thm: GDOI norm`). -/
theorem convDOI_norm_ge_min_of_isHermitian (β : ℂ × ℂ → ℂ) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian) (Y : Matrix ι ι ℂ) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, m ≤ ‖β (lam₁, lam₂)‖) :
    m * ‖Y‖ ≤ ‖convDOI β X₁ X₂ Y‖ := by
  have hpp := gdoiPartPP_norm_ge_min_of_isHermitian β hX₁ hX₂ Y hm0 hm
  simpa only [gdoiPartPP_def, ← convDOI_def] using hpp

/-- Hermitian lower bound for `gdoi` (`eq3: thm: GDOI norm`). -/
theorem gdoi_norm_ge_min_of_isHermitian (β : ℂ × ℂ → ℂ) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian) (Y : Matrix ι ι ℂ) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, m ≤ ‖β (lam₁, lam₂)‖) :
    m * ‖Y‖ ≤ ‖gdoi β X₁ X₂ Y‖ := by
  rw [gdoi_eq_convDOI_of_isHermitian β hX₁ hX₂ Y]
  exact convDOI_norm_ge_min_of_isHermitian β hX₁ hX₂ Y hm0 hm

/-- Hermitian identity-left-factor upper bound for `Y * P` sums when `X₂` is Hermitian and `A`
is arbitrary: `‖∑ lam₂, c lam₂ • (A * spectralProj X₂ lam₂)‖ ≤ M * ‖A‖`. -/
theorem norm_sum_spectralProj_mul_le_of_isHermitian {X₂ : Matrix ι ι ℂ} (hX₂ : X₂.IsHermitian)
    (A : Matrix ι ι ℂ) (c : ℂ → ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ lam₂ ∈ eigFinset X₂, ‖c lam₂‖ ≤ M) :
    ‖∑ lam₂ ∈ eigFinset X₂, c lam₂ • (A * spectralProj X₂ lam₂)‖ ≤ M * ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))).mp ?_
  have horth : ∀ lam₂ ∈ eigFinset X₂, ∀ mu₂ ∈ eigFinset X₂, lam₂ ≠ mu₂ →
      ⟪c lam₂ • (A * spectralProj X₂ lam₂), c mu₂ • (A * spectralProj X₂ mu₂)⟫_ℂ = 0 := by
    intro lam₂ _ mu₂ _ hne
    have hi : ⟪A * spectralProj X₂ lam₂, A * spectralProj X₂ mu₂⟫_ℂ = 0 := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
        (isHermitian_spectralProj_of_isHermitian hX₂ lam₂).eq, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, Matrix.mul_assoc A (spectralProj X₂ mu₂) (spectralProj X₂ lam₂),
        spectralProj_mul_of_ne hne.symm, mul_zero, zero_mul, Matrix.trace_zero]
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_smul,
      smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hi,
      mul_zero, mul_zero]
  rw [norm_sum_sq_eq_sum_sq_of_inner_eq_zero (eigFinset X₂) _ horth, mul_pow,
    frobenius_norm_sq_eq_sum_hermitian_right hX₂ A, Finset.mul_sum]
  refine Finset.sum_le_sum fun lam₂ h₂ ↦ ?_
  rw [norm_smul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hM lam₂ h₂) 2) (sq_nonneg _)

end HermitianBounds

/-! ### 2. General Non-Hermitian Upper Bounds (with Projector-Norm Factors) -/

section GeneralUpperBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma frobenius_norm_mul3_le (A Y B : Matrix ι ι ℂ) :
    ‖A * Y * B‖ ≤ ‖A‖ * ‖B‖ * ‖Y‖ := by
  calc
    ‖A * Y * B‖ ≤ ‖A * Y‖ * ‖B‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ (‖A‖ * ‖Y‖) * ‖B‖ :=
      mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
    _ = ‖A‖ * ‖B‖ * ‖Y‖ := by ring

/-- General norm upper bound for `gdoiPartPP` with explicit spectral-projector norms. -/
theorem gdoiPartPP_norm_le (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    ‖gdoiPartPP β X₁ X₂ Y‖ ≤
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ‖β (lam₁, lam₂)‖ * ‖spectralProj X₁ lam₁‖ * ‖spectralProj X₂ lam₂‖) * ‖Y‖ := by
  rw [gdoiPartPP_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun lam₁ _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun lam₂ _ ↦ ?_)
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (frobenius_norm_mul3_le _ Y _) (norm_nonneg _)).trans_eq
    (by ring)

/-- General norm upper bound for `gdoiPartPN` with explicit left projector and right nilpotent
norms. -/
theorem gdoiPartPN_norm_le (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    ‖gdoiPartPN β X₁ X₂ Y‖ ≤
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
          (‖bivarPartialDeriv 0 q₂ β lam₁ lam₂‖ / (q₂.factorial : ℝ)) *
            ‖spectralProj X₁ lam₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖) * ‖Y‖ := by
  rw [gdoiPartPN_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun lam₁ _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun lam₂ _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ _ ↦ ?_)
  rw [norm_smul, norm_div, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (frobenius_norm_mul3_le _ Y _) (by positivity)).trans_eq
    (by ring)

/-- General norm upper bound for `gdoiPartNP` with explicit left nilpotent and right projector
norms. -/
theorem gdoiPartNP_norm_le (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    ‖gdoiPartNP β X₁ X₂ Y‖ ≤
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
          (‖bivarPartialDeriv q₁ 0 β lam₁ lam₂‖ / (q₁.factorial : ℝ)) *
            ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖spectralProj X₂ lam₂‖) * ‖Y‖ := by
  rw [gdoiPartNP_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun lam₁ _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun lam₂ _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₁ _ ↦ ?_)
  rw [norm_smul, norm_div, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (frobenius_norm_mul3_le _ Y _) (by positivity)).trans_eq
    (by ring)

/-- General norm upper bound for `gdoiPartNN` with explicit nilpotent-power norms. -/
theorem gdoiPartNN_norm_le (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    ‖gdoiPartNN β X₁ X₂ Y‖ ≤
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
          (‖bivarPartialDeriv q₁ q₂ β lam₁ lam₂‖ / ((q₁.factorial : ℝ) * (q₂.factorial : ℝ))) *
            ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖) * ‖Y‖ := by
  rw [gdoiPartNN_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun lam₁ _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun lam₂ _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₁ _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ _ ↦ ?_)
  rw [norm_smul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (frobenius_norm_mul3_le _ Y _) (by positivity)).trans_eq
    (by ring)

/-- General sharp Frobenius norm upper bound for `gdoi β X₁ X₂ Y` for arbitrary non-Hermitian
matrices `X₁, X₂`, combining `gdoiPartPP_norm_le`, `gdoiPartPN_norm_le`, `gdoiPartNP_norm_le`,
and `gdoiPartNN_norm_le`. -/
theorem gdoi_norm_le (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    ‖gdoi β X₁ X₂ Y‖ ≤
      ((∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ‖β (lam₁, lam₂)‖ * ‖spectralProj X₁ lam₁‖ * ‖spectralProj X₂ lam₂‖) +
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
          (‖bivarPartialDeriv 0 q₂ β lam₁ lam₂‖ / (q₂.factorial : ℝ)) *
            ‖spectralProj X₁ lam₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖) +
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
          (‖bivarPartialDeriv q₁ 0 β lam₁ lam₂‖ / (q₁.factorial : ℝ)) *
            ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖spectralProj X₂ lam₂‖) +
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
          (‖bivarPartialDeriv q₁ q₂ β lam₁ lam₂‖ / ((q₁.factorial : ℝ) * (q₂.factorial : ℝ))) *
            ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖)) * ‖Y‖ := by
  rw [gdoi_eq_add_parts]
  have htri : ‖gdoiPartPP β X₁ X₂ Y + gdoiPartPN β X₁ X₂ Y +
        gdoiPartNP β X₁ X₂ Y + gdoiPartNN β X₁ X₂ Y‖ ≤
      ‖gdoiPartPP β X₁ X₂ Y‖ + ‖gdoiPartPN β X₁ X₂ Y‖ +
        ‖gdoiPartNP β X₁ X₂ Y‖ + ‖gdoiPartNN β X₁ X₂ Y‖ :=
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl)
  refine htri.trans ?_
  have h1 := gdoiPartPP_norm_le β X₁ X₂ Y
  have h2 := gdoiPartPN_norm_le β X₁ X₂ Y
  have h3 := gdoiPartNP_norm_le β X₁ X₂ Y
  have h4 := gdoiPartNN_norm_le β X₁ X₂ Y
  simp only [add_mul]
  linarith

/-- Uniform-bound specialization of `gdoi_norm_le`: if `M₀` bounds `‖β‖`, `M₂ q₂` bounds
`‖∂₂^{q₂} β / q₂!‖`, `M₁ q₁` bounds `‖∂₁^{q₁} β / q₁!‖`, and `M₁₂ q₁ q₂` bounds
`‖∂₁^{q₁} ∂₂^{q₂} β / (q₁! q₂!)‖` on `eigFinset X₁ × eigFinset X₂`, then `‖gdoi β X₁ X₂ Y‖`
satisfies the pulled-out projector-weighted bound. -/
theorem gdoi_norm_le_of_bounds (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ)
    {M₀ : ℝ} {M₂ : ℕ → ℝ} {M₁ : ℕ → ℝ} {M₁₂ : ℕ → ℕ → ℝ}
    (hM₀ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ‖β (lam₁, lam₂)‖ ≤ M₀)
    (hM₂ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      ∀ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
        ‖bivarPartialDeriv 0 q₂ β lam₁ lam₂‖ / (q₂.factorial : ℝ) ≤ M₂ q₂)
    (hM₁ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      ∀ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
        ‖bivarPartialDeriv q₁ 0 β lam₁ lam₂‖ / (q₁.factorial : ℝ) ≤ M₁ q₁)
    (hM₁₂ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      ∀ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
      ∀ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
        ‖bivarPartialDeriv q₁ q₂ β lam₁ lam₂‖ / ((q₁.factorial : ℝ) * (q₂.factorial : ℝ)) ≤
          M₁₂ q₁ q₂) :
    ‖gdoi β X₁ X₂ Y‖ ≤
      (M₀ * (∑ lam₁ ∈ eigFinset X₁, ‖spectralProj X₁ lam₁‖) *
          (∑ lam₂ ∈ eigFinset X₂, ‖spectralProj X₂ lam₂‖) +
        (∑ lam₁ ∈ eigFinset X₁, ‖spectralProj X₁ lam₁‖) *
          (∑ lam₂ ∈ eigFinset X₂, ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
            M₂ q₂ * ‖(spectralNilp X₂ lam₂) ^ q₂‖) +
        (∑ lam₂ ∈ eigFinset X₂, ‖spectralProj X₂ lam₂‖) *
          (∑ lam₁ ∈ eigFinset X₁, ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
            M₁ q₁ * ‖(spectralNilp X₁ lam₁) ^ q₁‖) +
        ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
          ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
          ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
            M₁₂ q₁ q₂ * ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖) * ‖Y‖ := by
  refine (gdoi_norm_le β X₁ X₂ Y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg Y))
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · calc
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
          ‖β (lam₁, lam₂)‖ * ‖spectralProj X₁ lam₁‖ * ‖spectralProj X₂ lam₂‖)
          ≤ ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
              M₀ * ‖spectralProj X₁ lam₁‖ * ‖spectralProj X₂ lam₂‖ :=
            Finset.sum_le_sum fun lam₁ h₁ ↦ Finset.sum_le_sum fun lam₂ h₂ ↦
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hM₀ lam₁ h₁ lam₂ h₂) (norm_nonneg _)) (norm_nonneg _)
      _ = M₀ * (∑ lam₁ ∈ eigFinset X₁, ‖spectralProj X₁ lam₁‖) *
            (∑ lam₂ ∈ eigFinset X₂, ‖spectralProj X₂ lam₂‖) := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
  · have hstep :
        (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
          ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
            (‖bivarPartialDeriv 0 q₂ β lam₁ lam₂‖ / (q₂.factorial : ℝ)) *
              ‖spectralProj X₁ lam₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖) ≤
          ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
            ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
              M₂ q₂ * ‖spectralProj X₁ lam₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖ :=
      Finset.sum_le_sum fun lam₁ h₁ ↦ Finset.sum_le_sum fun lam₂ h₂ ↦
        Finset.sum_le_sum fun q₂ hq₂ ↦
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hM₂ lam₁ h₁ lam₂ h₂ q₂ hq₂) (norm_nonneg _))
            (norm_nonneg _)
    refine hstep.trans_eq ?_
    simp_rw [mul_assoc, mul_left_comm _ ‖spectralProj X₁ _‖, ← Finset.mul_sum, ← Finset.sum_mul]
  · have hstep :
        (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
          ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
            (‖bivarPartialDeriv q₁ 0 β lam₁ lam₂‖ / (q₁.factorial : ℝ)) *
              ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖spectralProj X₂ lam₂‖) ≤
          ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
            ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
              M₁ q₁ * ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖spectralProj X₂ lam₂‖ :=
      Finset.sum_le_sum fun lam₁ h₁ ↦ Finset.sum_le_sum fun lam₂ h₂ ↦
        Finset.sum_le_sum fun q₁ hq₁ ↦
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hM₁ lam₁ h₁ lam₂ h₂ q₁ hq₁) (norm_nonneg _))
            (norm_nonneg _)
    refine hstep.trans_eq ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, Finset.sum_mul]
    simp [Finset.mul_sum, mul_comm, mul_assoc]
  · exact Finset.sum_le_sum fun lam₁ h₁ ↦ Finset.sum_le_sum fun lam₂ h₂ ↦
      Finset.sum_le_sum fun q₁ hq₁ ↦ Finset.sum_le_sum fun q₂ hq₂ ↦
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hM₁₂ lam₁ h₁ lam₂ h₂ q₁ hq₁ q₂ hq₂) (norm_nonneg _))
          (norm_nonneg _)

end GeneralUpperBounds

/-! ### 3. Unconditional Sorted Reverse-Triangle Lower Bound (`eq2: thm: GDOI norm`) -/

section GeneralLowerBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The 4-tuple `[gdoiPartPP, gdoiPartPN, gdoiPartNP, gdoiPartNN]` used in Eq.
(`eq1-1: thm: GDOI norm`). -/
noncomputable def gdoiPartsVec (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    Fin 4 → Matrix ι ι ℂ :=
  ![gdoiPartPP β X₁ X₂ Y, gdoiPartPN β X₁ X₂ Y, gdoiPartNP β X₁ X₂ Y, gdoiPartNN β X₁ X₂ Y]

/-- Definitional unfolding of `Papers.arxiv_2503_16239.gdoiPartsVec`. -/
theorem gdoiPartsVec_def (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    gdoiPartsVec β X₁ X₂ Y =
      ![gdoiPartPP β X₁ X₂ Y, gdoiPartPN β X₁ X₂ Y,
        gdoiPartNP β X₁ X₂ Y, gdoiPartNN β X₁ X₂ Y] := rfl

@[simp, grind =]
theorem gdoiPartsVec_zero (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    gdoiPartsVec β X₁ X₂ Y 0 = gdoiPartPP β X₁ X₂ Y := rfl

@[simp, grind =]
theorem gdoiPartsVec_one (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    gdoiPartsVec β X₁ X₂ Y 1 = gdoiPartPN β X₁ X₂ Y := rfl

@[simp, grind =]
theorem gdoiPartsVec_two (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    gdoiPartsVec β X₁ X₂ Y 2 = gdoiPartNP β X₁ X₂ Y := rfl

@[simp, grind =]
theorem gdoiPartsVec_three (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    gdoiPartsVec β X₁ X₂ Y 3 = gdoiPartNN β X₁ X₂ Y := rfl

/-- Unconditional Theorem 4 lower bound (`eq2: thm: GDOI norm`): for any permutation `σ` (in
particular, the antitone norm-sorting permutation),
`max 0 (‖A_{σ 0}‖ - ∑ i : Fin 3, ‖A_{σ i.succ}‖) ≤ ‖gdoi β X₁ X₂ Y‖`. -/
theorem gdoi_norm_lower_bound_perm (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ)
    (σ : Equiv.Perm (Fin 4)) :
    max 0 (‖gdoiPartsVec β X₁ X₂ Y (σ 0)‖ -
        ∑ i : Fin 3, ‖gdoiPartsVec β X₁ X₂ Y (σ i.succ)‖) ≤
      ‖gdoi β X₁ X₂ Y‖ := by
  have hsum : ∑ i : Fin 4, gdoiPartsVec β X₁ X₂ Y i = gdoi β X₁ X₂ Y := by
    rw [gdoi_eq_add_parts]
    simp [gdoiPartsVec, Fin.sum_univ_four, add_assoc]
  rw [← hsum]
  exact converse_triangle_frobenius_norm_perm (gdoiPartsVec β X₁ X₂ Y) σ

/-- Existence of a norm-decreasing permutation `σ` satisfying the sorted reverse-triangle lower
bound of Theorem 4 (`eq2: thm: GDOI norm`). -/
theorem exists_gdoi_norm_lower_bound_sorted (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    ∃ σ : Equiv.Perm (Fin 4),
      Antitone (fun i ↦ ‖gdoiPartsVec β X₁ X₂ Y (σ i)‖) ∧
        max 0 (‖gdoiPartsVec β X₁ X₂ Y (σ 0)‖ -
            ∑ i : Fin 3, ‖gdoiPartsVec β X₁ X₂ Y (σ i.succ)‖) ≤
          ‖gdoi β X₁ X₂ Y‖ := by
  obtain ⟨σ, hanti⟩ := exists_perm_antitone_norm (gdoiPartsVec β X₁ X₂ Y)
  exact ⟨σ, hanti, gdoi_norm_lower_bound_perm β X₁ X₂ Y σ⟩

end GeneralLowerBound

/-! ### 4. Counterexamples to Literal Non-Hermitian Bounds (`eq1`, `eq3`) -/

section Counterexamples

private lemma matrix_fin2_det_zero_ne (X : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    z ∈ eigFinset X ↔ (z - X 0 0) * (z - X 1 1) - X 0 1 * X 1 0 = 0 := by
  rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Matrix.isUnit_iff_isUnit_det]
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, isUnit_iff_ne_zero, not_not]
  simp

private def ceX₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 10], ![0, 1]]
private def ceX₂ : Matrix (Fin 2) (Fin 2) ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ)
private def ceY : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![10, 0], ![-1, 0]]

private lemma eigFinset_ceX₁ : eigFinset ceX₁ = ({0, 1} : Finset ℂ) := by
  ext z
  simp only [matrix_fin2_det_zero_ne, ceX₁, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero, mul_eq_zero,
    sub_eq_zero, Finset.mem_insert, Finset.mem_singleton]

private lemma eigFinset_ceX₂ : eigFinset ceX₂ = ({1} : Finset ℂ) := by
  ext z
  simp only [matrix_fin2_det_zero_ne, ceX₂, Matrix.one_apply, Fin.isValue, Finset.mem_singleton]
  norm_num [sub_eq_zero]

private lemma ceX₁_spectralNilp_zero :
    ∀ lam ∈ eigFinset ceX₁, spectralNilp ceX₁ lam = 0 := by
  have hnilp0 : (spectralNilp ceX₁ 0) ^ 2 = 0 := by
    simpa only [Fintype.card_fin] using
      pow_card_eq_zero_of_isNilpotent (isNilpotent_spectralNilp ceX₁ 0)
  have hnilp1 : (spectralNilp ceX₁ 1) ^ 2 = 0 := by
    simpa only [Fintype.card_fin] using
      pow_card_eq_zero_of_isNilpotent (isNilpotent_spectralNilp ceX₁ 1)
  have hP0_mul : ceX₁ * spectralProj ceX₁ 0 = spectralNilp ceX₁ 0 := by
    simpa only [zero_smul, zero_add] using mul_spectralProj_eq ceX₁ 0
  have hP1_mul : ceX₁ * spectralProj ceX₁ 1 = spectralProj ceX₁ 1 + spectralNilp ceX₁ 1 := by
    simpa only [one_smul] using mul_spectralProj_eq ceX₁ 1
  have h00 : spectralNilp ceX₁ 0 = 0 := by
    have h1 : ceX₁ * (1 - ceX₁) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ceX₁, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two]
    have hkill : spectralNilp ceX₁ 0 * (1 - ceX₁) = 0 := by
      rw [spectralNilp_eq_sub_smul_mul_spectralProj, zero_smul, sub_zero, Matrix.mul_assoc]
      calc
        ceX₁ * (spectralProj ceX₁ 0 * (1 - ceX₁))
            = (ceX₁ * spectralProj ceX₁ 0) * (1 - ceX₁) := by rw [← Matrix.mul_assoc]
        _ = (spectralProj ceX₁ 0 * ceX₁) * (1 - ceX₁) := by
              rw [(commute_self_spectralProj ceX₁ 0).eq]
        _ = spectralProj ceX₁ 0 * (ceX₁ * (1 - ceX₁)) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [h1, mul_zero]
    have hkill' : spectralNilp ceX₁ 0 * (spectralProj ceX₁ 0 - spectralNilp ceX₁ 0) = 0 := by
      calc
        spectralNilp ceX₁ 0 * (spectralProj ceX₁ 0 - spectralNilp ceX₁ 0)
            = spectralNilp ceX₁ 0 * ((1 - ceX₁) * spectralProj ceX₁ 0) := by
              rw [sub_mul, one_mul, hP0_mul]
        _ = (spectralNilp ceX₁ 0 * (1 - ceX₁)) * spectralProj ceX₁ 0 := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hkill, zero_mul]
    rw [mul_sub, spectralNilp_mul_spectralProj ceX₁ 0 0, ite_eq_left rfl, ← sq, hnilp0,
      sub_zero] at hkill'
    exact hkill'
  have h11 : spectralNilp ceX₁ 1 = 0 := by
    have h10 : (ceX₁ - 1) * ceX₁ = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ceX₁, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two]
    have hkill : spectralNilp ceX₁ 1 * ceX₁ = 0 := by
      rw [spectralNilp_eq_sub_smul_mul_spectralProj, one_smul, Matrix.mul_assoc]
      calc
        (ceX₁ - 1) * (spectralProj ceX₁ 1 * ceX₁)
            = ((ceX₁ - 1) * spectralProj ceX₁ 1) * ceX₁ := by rw [← Matrix.mul_assoc]
        _ = (spectralProj ceX₁ 1 * (ceX₁ - 1)) * ceX₁ := by
              rw [((commute_self_spectralProj ceX₁ 1).sub_left (Commute.one_left _)).eq]
        _ = spectralProj ceX₁ 1 * ((ceX₁ - 1) * ceX₁) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [h10, mul_zero]
    have hkill' : spectralNilp ceX₁ 1 * (spectralProj ceX₁ 1 + spectralNilp ceX₁ 1) = 0 := by
      calc
        spectralNilp ceX₁ 1 * (spectralProj ceX₁ 1 + spectralNilp ceX₁ 1)
            = spectralNilp ceX₁ 1 * (ceX₁ * spectralProj ceX₁ 1) := by rw [hP1_mul]
        _ = (spectralNilp ceX₁ 1 * ceX₁) * spectralProj ceX₁ 1 := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hkill, zero_mul]
    rw [mul_add, spectralNilp_mul_spectralProj ceX₁ 1 1, ite_eq_left rfl, ← sq, hnilp1,
      add_zero] at hkill'
    exact hkill'
  intro lam hlam
  rw [eigFinset_ceX₁, Finset.mem_insert, Finset.mem_singleton] at hlam
  rcases hlam with rfl | rfl
  · exact h00
  · exact h11

private lemma ceX₁_spectralProj_zero_one :
    spectralProj ceX₁ 0 = 1 - ceX₁ ∧ spectralProj ceX₁ 1 = ceX₁ := by
  have h0 := ceX₁_spectralNilp_zero 0 (by rw [eigFinset_ceX₁]; simp)
  have h1 := ceX₁_spectralNilp_zero 1 (by rw [eigFinset_ceX₁]; simp)
  have hsum := sum_spectralProj ceX₁
  rw [eigFinset_ceX₁, Finset.sum_pair (by norm_num)] at hsum
  have hXeq := eq_sum_spectralProj_add_sum_spectralNilp ceX₁
  rw [eigFinset_ceX₁, Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num), zero_smul,
    one_smul, h0, h1, add_zero, zero_add, add_zero] at hXeq
  have hP1 : spectralProj ceX₁ 1 = ceX₁ := hXeq.symm
  have hP0 : spectralProj ceX₁ 0 = 1 - ceX₁ := by
    rw [hP1] at hsum
    exact eq_sub_of_add_eq hsum
  exact ⟨hP0, hP1⟩

private lemma ceX₂_spectralProj_one : spectralProj ceX₂ 1 = 1 := by
  have h := sum_spectralProj ceX₂
  rw [eigFinset_ceX₂, Finset.sum_singleton] at h
  exact h

private lemma ceX₂_spectralNilp_zero :
    ∀ lam ∈ eigFinset ceX₂, spectralNilp ceX₂ lam = 0 := by
  intro lam _
  have hX2 : ceX₂.IsHermitian := by simp [ceX₂, Matrix.isHermitian_one]
  exact spectralNilp_eq_zero_of_isHermitian hX2 lam

private lemma gdoi_ce_eval (β : ℂ × ℂ → ℂ) :
    gdoi β ceX₁ ceX₂ ceY =
      β (0, 1) • ((1 - ceX₁) * ceY) + β (1, 1) • (ceX₁ * ceY) := by
  rw [gdoi_eq_add_parts]
  have hnilp1 : ∀ lam₁ ∈ eigFinset ceX₁, nilpotencyClass (spectralNilp ceX₁ lam₁) = 1 :=
    fun lam₁ h ↦ nilpotencyClass_eq_one.mpr (ceX₁_spectralNilp_zero lam₁ h)
  have hnilp2 : ∀ lam₂ ∈ eigFinset ceX₂, nilpotencyClass (spectralNilp ceX₂ lam₂) = 1 :=
    fun lam₂ h ↦ nilpotencyClass_eq_one.mpr (ceX₂_spectralNilp_zero lam₂ h)
  have hPN : gdoiPartPN β ceX₁ ceX₂ ceY = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun lam₂ h₂ ↦ by simp [hnilp2 lam₂ h₂]
  have hNP : gdoiPartNP β ceX₁ ceX₂ ceY = 0 :=
    Finset.sum_eq_zero fun lam₁ h₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hnilp1 lam₁ h₁]
  have hNN : gdoiPartNN β ceX₁ ceX₂ ceY = 0 :=
    Finset.sum_eq_zero fun lam₁ h₁ ↦ Finset.sum_eq_zero fun lam₂ h₂ ↦ by
      simp [hnilp1 lam₁ h₁, hnilp2 lam₂ h₂]
  rw [hPN, hNP, hNN, add_zero, add_zero, add_zero, gdoiPartPP_def, eigFinset_ceX₁, eigFinset_ceX₂,
    Finset.sum_pair (by norm_num), Finset.sum_singleton, Finset.sum_singleton,
    ceX₂_spectralProj_one, ceX₁_spectralProj_zero_one.1, ceX₁_spectralProj_zero_one.2]
  simp

private lemma ceY_norm_sq : ‖ceY‖ ^ 2 = 101 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [ceY, Complex.normSq_apply]; norm_num

/-- Counterexample showing that Eq. (`eq1: thm: GDOI norm`) of Theorem 4 fails for general
non-Hermitian matrices: with `X₁ = !![0, 10; 0, 1]`, `X₂ = 1`, `Y = !![10, 0; -1, 0]`, and the
entire bivariate polynomial `β (z₁, z₂) = 1 - 2 * z₁`, all nilpotent parts vanish (`X₁` and `X₂`
have simple eigenvalues `{0, 1}` and `{1}`), `max |β| = 1`, `‖Y‖ = √101`, yet
`‖gdoi β X₁ X₂ Y‖ = √901 > ‖Y‖`. -/
theorem counterexample_thm_gdoi_norm_upper :
    ∃ (X₁ X₂ Y : Matrix (Fin 2) (Fin 2) ℂ) (β : ℂ × ℂ → ℂ),
      AnalyticOnNhd ℂ β Set.univ ∧
      (∀ lam₁ ∈ eigFinset X₁, spectralNilp X₁ lam₁ = 0) ∧
      (∀ lam₂ ∈ eigFinset X₂, spectralNilp X₂ lam₂ = 0) ∧
      (∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ‖β (lam₁, lam₂)‖ = 1) ∧
      ‖Y‖ < ‖gdoi β X₁ X₂ Y‖ := by
  let β : ℂ × ℂ → ℂ := fun p ↦ 1 - 2 * p.1
  have hβ : AnalyticOnNhd ℂ β Set.univ := fun p _ ↦
    analyticAt_const.sub (analyticAt_const.mul ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p))
  refine ⟨ceX₁, ceX₂, ceY, β, hβ, ceX₁_spectralNilp_zero, ceX₂_spectralNilp_zero, ?_, ?_⟩
  · intro lam₁ h₁ lam₂ _
    rw [eigFinset_ceX₁, Finset.mem_insert, Finset.mem_singleton] at h₁
    rcases h₁ with rfl | rfl <;> norm_num [β]
  · have hev : gdoi β ceX₁ ceX₂ ceY = Matrix.of ![![30, 0], ![1, 0]] := by
      rw [gdoi_ce_eval β]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [β, ceX₁, ceY, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
          Fin.sum_univ_two] <;> norm_num
    have hgn : ‖gdoi β ceX₁ ceX₂ ceY‖ ^ 2 = 901 := by
      rw [hev, Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Complex.normSq_apply]; norm_num
    refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [ceY_norm_sq, hgn]; norm_num

/-- Counterexample showing that Eq. (`eq3: thm: GDOI norm`) of Theorem 4 fails for general
non-Hermitian matrices: with the same `X₁, X₂, Y` and the entire bivariate polynomial
`β (z₁, z₂) = 1 + z₁`, all nilpotent parts vanish (`A₂ = A₃ = A₄ = 0`),
`1 ≤ (β (lam₁, lam₂)).re` on the spectrum, yet `‖gdoi β X₁ X₂ Y‖ = 2 < 1 * ‖Y‖`. -/
theorem counterexample_thm_gdoi_norm_lower :
    ∃ (X₁ X₂ Y : Matrix (Fin 2) (Fin 2) ℂ) (β : ℂ × ℂ → ℂ),
      AnalyticOnNhd ℂ β Set.univ ∧
      (∀ lam₁ ∈ eigFinset X₁, spectralNilp X₁ lam₁ = 0) ∧
      (∀ lam₂ ∈ eigFinset X₂, spectralNilp X₂ lam₂ = 0) ∧
      (∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
        (β (lam₁, lam₂)).im = 0 ∧ 1 ≤ (β (lam₁, lam₂)).re) ∧
      ‖gdoi β X₁ X₂ Y‖ < 1 * ‖Y‖ := by
  let β : ℂ × ℂ → ℂ := fun p ↦ 1 + p.1
  have hβ : AnalyticOnNhd ℂ β Set.univ := fun p _ ↦
    analyticAt_const.add ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p)
  refine ⟨ceX₁, ceX₂, ceY, β, hβ, ceX₁_spectralNilp_zero, ceX₂_spectralNilp_zero, ?_, ?_⟩
  · intro lam₁ h₁ lam₂ _
    rw [eigFinset_ceX₁, Finset.mem_insert, Finset.mem_singleton] at h₁
    rcases h₁ with rfl | rfl <;> simp [β]
  · have hev : gdoi β ceX₁ ceX₂ ceY = Matrix.of ![![0, 0], ![-2, 0]] := by
      rw [gdoi_ce_eval β]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [β, ceX₁, ceY, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
          Fin.sum_univ_two] <;> norm_num
    have hgn : ‖gdoi β ceX₁ ceX₂ ceY‖ ^ 2 = 4 := by
      rw [hev, Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Complex.normSq_apply]; norm_num
    rw [one_mul]
    refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [ceY_norm_sq, hgn]; norm_num

end Counterexamples

end Papers.arxiv_2503_16239
