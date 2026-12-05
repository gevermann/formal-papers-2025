module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, "Nonexpansive Mappings
   in Two-Time-Scale Stochastic Approximation: Finite-Time Analysis", arXiv:2501.10806,
   https://arxiv.org/abs/2501.10806, DOI: https://doi.org/10.1137/25m1725000. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Matrix Bounds for Positive Definite and Semidefinite Operators

Spectral coercivity, operator-norm Lipschitzness, nonsingular invertibility, and cocoercivity
for symmetric positive definite and positive semidefinite real matrices acting on
`EuclideanSpace ℝ ι`.

## Main declarations

* `Papers.arxiv_2501_10806.exists_spectral_bounds_of_posDef`
* `Papers.arxiv_2501_10806.isStronglyMonotoneOperator_toEuclideanCLM_of_posDef`
* `Papers.arxiv_2501_10806.exists_cocoercive_of_posSemidef`
* `Papers.arxiv_2501_10806.exists_cocoercive_add_const_of_posSemidef`

## Source correspondence

* `\label{coro:linear}` in `article_arXiv.tex`, Section
  `\label{sec:applications}` and Appendix `\label{app:applications-proof}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_10806

/-! ### 1. Positive Definite and Positive Semidefinite Matrix Operators -/

section MatrixOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral expansion of `‖Matrix.toEuclideanCLM A x‖ ^ 2` in the orthonormal eigenvector basis
of a real Hermitian matrix `A`. -/
private lemma norm_sq_toEuclideanCLM_eq_sum_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 =
      ∑ i, (hA.eigenvalues i) ^ 2 * ⟪hA.eigenvectorBasis i, x⟫_ℝ ^ 2 := by
  let b := hA.eigenvectorBasis
  have hx : x = ∑ i, ⟪b i, x⟫_ℝ • b i := (b.sum_repr' x).symm
  have hAx : Matrix.toEuclideanCLM (𝕜 := ℝ) A x =
      ∑ i, (hA.eigenvalues i * ⟪b i, x⟫_ℝ) • b i := by
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Matrix.toEuclideanCLM_apply, hA.toEuclideanLin_eigenvectorBasis, smul_smul,
      mul_comm]
    rfl
  rw [hAx, ← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [starRingEnd_apply, star_trivial]
  ring

/-- Spectral expansion of `⟪Matrix.toEuclideanCLM A x, x⟫_ℝ` in the orthonormal eigenvector basis
of a real Hermitian matrix `A`. -/
private lemma inner_toEuclideanCLM_eq_sum_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ ι) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A x, x⟫_ℝ =
      ∑ i, hA.eigenvalues i * ⟪hA.eigenvectorBasis i, x⟫_ℝ ^ 2 := by
  let b := hA.eigenvectorBasis
  have hx : x = ∑ i, ⟪b i, x⟫_ℝ • b i := (b.sum_repr' x).symm
  rw [real_inner_comm]
  conv_lhs => rw [hx, Matrix.toEuclideanCLM_apply]
  rw [hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change hA.eigenvalues i * ‖⟪b i, x⟫_ℝ‖ ^ 2 = hA.eigenvalues i * ⟪b i, x⟫_ℝ ^ 2
  rw [Real.norm_eq_abs, sq_abs]

/-- Parseval identity for the orthonormal eigenvector basis of a real Hermitian matrix `A`. -/
private lemma norm_sq_eq_sum_eigenbasis {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i, ⟪hA.eigenvectorBasis i, x⟫_ℝ ^ 2 := by
  let b := hA.eigenvectorBasis
  have hx : x = ∑ i, ⟪b i, x⟫_ℝ • b i := (b.sum_repr' x).symm
  conv_lhs => rw [hx]
  rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [starRingEnd_apply, star_trivial, sq]
  rfl

/-- **Spectral coercivity, operator-norm bound, and invertibility for positive definite matrices**:
for any positive definite real matrix `A : Matrix ι ι ℝ` on a nonempty finite index type `ι`,
there exist `0 < lmin ≤ lmax` such that `T_A = Matrix.toEuclideanCLM A` satisfies
`lmin * ‖x‖ ^ 2 ≤ ⟪T_A x, x⟫_ℝ` and `‖T_A x‖ ≤ lmax * ‖x‖` for all `x`, while `A.det` is a
unit so `A⁻¹ * A = 1`, `A * A⁻¹ = 1`, and `T_A (Matrix.toEuclideanCLM A⁻¹ v) = v`. -/
theorem exists_spectral_bounds_of_posDef [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ lmin lmax : ℝ,
      0 < lmin ∧ lmin ≤ lmax ∧
      (∀ x : EuclideanSpace ℝ ι,
        lmin * ‖x‖ ^ 2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A x, x⟫_ℝ) ∧
      (∀ x : EuclideanSpace ℝ ι,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ≤ lmax * ‖x‖) ∧
      IsUnit A.det ∧
      A⁻¹ * A = 1 ∧ A * A⁻¹ = 1 ∧
      ∀ v : EuclideanSpace ℝ ι,
        Matrix.toEuclideanCLM (𝕜 := ℝ) A (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ v) = v := by
  have hH : A.IsHermitian := hA.isHermitian
  have huniv : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  obtain ⟨i_min, -, hi_min⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues huniv
  obtain ⟨i_max, -, hi_max⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues huniv
  let lmin : ℝ := hH.eigenvalues i_min
  let lmax : ℝ := hH.eigenvalues i_max
  have hmin_pos : 0 < lmin := hA.eigenvalues_pos i_min
  have hmin_le_max : lmin ≤ lmax := hi_min i_max (Finset.mem_univ _)
  have hdet_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  refine ⟨lmin, lmax, hmin_pos, hmin_le_max, ?_, ?_, hdet_unit,
    Matrix.nonsing_inv_mul A hdet_unit, Matrix.mul_nonsing_inv A hdet_unit,
    fun v ↦ Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hA.det_pos.ne' v⟩
  · intro x
    rw [inner_toEuclideanCLM_eq_sum_eigenvalues hH x, norm_sq_eq_sum_eigenbasis hH x,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hi_min i (Finset.mem_univ i)) (sq_nonneg _)
  · intro x
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 ≤ (lmax * ‖x‖) ^ 2 := by
      rw [norm_sq_toEuclideanCLM_eq_sum_eigenvalues hH x, mul_pow,
        norm_sq_eq_sum_eigenbasis hH x, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi_pos : 0 ≤ hH.eigenvalues i := (hA.eigenvalues_pos i).le
      have hi_le : hH.eigenvalues i ≤ lmax := hi_max i (Finset.mem_univ i)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hi_pos hi_le 2) (sq_nonneg _)
    have hrhs_nn : 0 ≤ lmax * ‖x‖ := mul_nonneg (hmin_pos.le.trans hmin_le_max) (norm_nonneg x)
    exact (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp hsq

/-- Any positive definite real matrix `A` on a nonempty finite index type `ι` induces a strongly
monotone linear operator `Matrix.toEuclideanCLM A` on `EuclideanSpace ℝ ι` with positive
monotonicity constant `lmin` and operator Lipschitz constant `lmax ≥ lmin`. -/
theorem isStronglyMonotoneOperator_toEuclideanCLM_of_posDef [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) :
    ∃ lmin lmax : ℝ,
      0 < lmin ∧ lmin ≤ lmax ∧
      IsStronglyMonotoneOperator lmin (fun x : EuclideanSpace ℝ ι ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) A x) ∧
      ∀ x y : EuclideanSpace ℝ ι,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x - Matrix.toEuclideanCLM (𝕜 := ℝ) A y‖ ≤
          lmax * ‖x - y‖ := by
  obtain ⟨lmin, lmax, hpos, hle, hcoerc, hlip, -, -, -, -⟩ :=
    exists_spectral_bounds_of_posDef hA
  refine ⟨lmin, lmax, hpos, hle, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [← map_sub]
    exact hcoerc (x - y)
  · rw [← map_sub]
    exact hlip (x - y)

/-- **Spectral cocoercivity for nonzero positive semidefinite matrices**: if `Δ : Matrix ι ι ℝ` is
positive semidefinite and nonzero, then there exists `lmax > 0` such that
`‖Matrix.toEuclideanCLM Δ y‖ ≤ lmax * ‖y‖` for all `y` and `Matrix.toEuclideanCLM Δ` is
`(1 / lmax)`-cocoercive. -/
theorem exists_cocoercive_of_posSemidef {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosSemidef) (hΔ_ne : Δ ≠ 0) :
    ∃ lmax : ℝ,
      0 < lmax ∧
      (∀ y : EuclideanSpace ℝ ι, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Δ y‖ ≤ lmax * ‖y‖) ∧
      IsCocoercive (1 / lmax) (fun y : EuclideanSpace ℝ ι ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) Δ y) := by
  have hH : Δ.IsHermitian := hΔ.isHermitian
  have heig_ne : hH.eigenvalues ≠ 0 := by
    intro h0
    exact hΔ_ne (hH.eigenvalues_eq_zero_iff.mp h0)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp heig_ne
  have hnonempty : Nonempty ι := ⟨i₀⟩
  obtain ⟨i_max, -, hi_max⟩ :=
    Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  let lmax : ℝ := hH.eigenvalues i_max
  have hi₀_pos : 0 < hH.eigenvalues i₀ :=
    lt_of_le_of_ne (hΔ.eigenvalues_nonneg i₀) (Ne.symm hi₀)
  have hmax_pos : 0 < lmax := hi₀_pos.trans_le (hi_max i₀ (Finset.mem_univ i₀))
  refine ⟨lmax, hmax_pos, ?_, ?_⟩
  · intro y
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Δ y‖ ^ 2 ≤ (lmax * ‖y‖) ^ 2 := by
      rw [norm_sq_toEuclideanCLM_eq_sum_eigenvalues hH y, mul_pow,
        norm_sq_eq_sum_eigenbasis hH y, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hΔ.eigenvalues_nonneg i) (hi_max i (Finset.mem_univ i)) 2)
        (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hmax_pos.le (norm_nonneg y))).mp hsq
  · intro y₁ y₂
    rw [← map_sub, one_div_mul_eq_div, div_le_iff₀ hmax_pos, mul_comm]
    rw [norm_sq_toEuclideanCLM_eq_sum_eigenvalues hH (y₁ - y₂),
      inner_toEuclideanCLM_eq_sum_eigenvalues hH (y₁ - y₂), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_nn : 0 ≤ hH.eigenvalues i := hΔ.eigenvalues_nonneg i
    have hi_le : hH.eigenvalues i ≤ lmax := hi_max i (Finset.mem_univ i)
    have hmul : (hH.eigenvalues i) ^ 2 ≤ lmax * hH.eigenvalues i := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hi_le hi_nn
    calc (hH.eigenvalues i) ^ 2 * ⟪hH.eigenvectorBasis i, y₁ - y₂⟫_ℝ ^ 2
        ≤ (lmax * hH.eigenvalues i) * ⟪hH.eigenvectorBasis i, y₁ - y₂⟫_ℝ ^ 2 :=
          mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
      _ = lmax * (hH.eigenvalues i * ⟪hH.eigenvectorBasis i, y₁ - y₂⟫_ℝ ^ 2) := by ring

/-- Affine shifts of a nonzero positive semidefinite matrix operator `y ↦ T_Δ y + b` inherit
`(1 / lmax)`-cocoercivity and `lmax`-Lipschitzness. -/
theorem exists_cocoercive_add_const_of_posSemidef {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosSemidef)
    (hΔ_ne : Δ ≠ 0) (b : EuclideanSpace ℝ ι) :
    ∃ lmax : ℝ,
      0 < lmax ∧
      (∀ y : EuclideanSpace ℝ ι, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Δ y‖ ≤ lmax * ‖y‖) ∧
      IsCocoercive (1 / lmax) (fun y : EuclideanSpace ℝ ι ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) Δ y + b) := by
  obtain ⟨lmax, hpos, hlip, hcoc⟩ := exists_cocoercive_of_posSemidef hΔ hΔ_ne
  refine ⟨lmax, hpos, hlip, fun y₁ y₂ ↦ ?_⟩
  simpa only [add_sub_add_right_eq_sub] using hcoc y₁ y₂

end MatrixOperators

end Papers.arxiv_2501_10806
