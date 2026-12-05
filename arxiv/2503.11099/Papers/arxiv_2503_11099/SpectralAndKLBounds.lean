module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Bhattacharyya, Weiming Feng, Piyush
   Srivastava, "Approximating the Total Variation Distance between Gaussians", arXiv:2503.11099
   (v1), https://arxiv.org/abs/2503.11099v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2503_11099.GaussianTVBounds
public import Papers.arxiv_2503_11099.Preliminaries

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.InformationTheory.KullbackLeibler.AbsLogRatio
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Perturbation, Gaussian KL–Pinsker Bounds, and Eigenvalue Stability

Formalization of the linear-algebraic and information-theoretic prerequisites in Appendix B
(`sec:algor-with-appr`, lines 1358–1511) of `arXiv:2503.11099v1` (*Approximating the Total
Variation Distance between Gaussians* by Arnab Bhattacharyya, Weiming Feng, and Piyush Srivastava),
covering extreme eigenvalues and condition numbers of positive-definite matrices, Weyl's eigenvalue
perturbation bound, the spectral trace bound, repaired Kullback–Leibler / Pinsker upper bounds on
multivariate Gaussian total variation distance together with an explicit rank-2 counterexample to
the printed display formula, and eigenvalue / condition-number stability under approximate matrix
diagonalization.

## Main declarations

* `maxEigenvalue`, `minEigenvalue`, `condNumber`: extreme eigenvalues and spectral condition number
  `κ(A) = λ_max(A) / λ_min(A)` of a positive-definite real `n × n` matrix (`[NeZero n]`), together
  with `maxEigenvalue_eq_norm`, `norm_inv_eq_inv_minEigenvalue`, `one_le_condNumber`, Weyl's
  eigenvalue perturbation bound `weyl_eigenvalue_perturbation`, and the spectral trace bound
  `abs_trace_le_mul_norm`.
* `probTVDist_multivariateGaussian_le_kl_bound`,
  `probTVDist_multivariateGaussian_same_mean_le_kl_bound`,
  `probTVDist_multivariateGaussian_std_le_kl_bound`, `fact_tv_paper_formula_counterexample`:
  repaired Kullback–Leibler / Pinsker upper bounds on multivariate Gaussian `probTVDist` and a
  rank-2 rational positive-definite counterexample showing that the display formulas in
  `arXiv:2503.11099v1` (`ms.tex`, lines 1464 and 1466) have strictly positive radicand yet
  underestimate `probTVDist`.
* `IsApproxDiag`, `norm_transpose_mul_self_sub_one_le`, `isApproxDiag_exactEigenData`,
  `exists_nondiag_rat_isApproxDiag`: approximate diagonalization guarantee, near-unitary residual
  bound `‖Qᵀ * Q - 1‖ ≤ δ`, singular-value operator-norm / invertibility / determinant helpers, and
  non-vacuous spectral and rational instantiations.
* `approxDiag_maxEigenvalue_le`, `approxDiag_minEigenvalue_ge`, `approxDiag_condNumber_le`,
  `approxDiag_eigenvalue_and_condNumber_bounds`, `condNumber_diag_le_two_mul`,
  `det_le_pow_mul_det_of_norm_sub_le`, `norm_diagonal_sq_eq`: eigenvalue, determinant, and
  condition-number stability bounds for approximate diagonalizations.

## Source correspondence

* `arXiv:2503.11099v1` (`ms.tex`), Appendix B (`sec:algor-with-appr`, lines 1358–1511):
  - Condition number definition (lines 1408–1413): `maxEigenvalue`, `minEigenvalue`, `condNumber`,
    `maxEigenvalue_eq_norm`, `one_le_condNumber`.
  - `\label{item-lin-fact-weyl}` (lines 1472–1478): `weyl_eigenvalue_perturbation`,
    `abs_maxEigenvalue_sub_le_norm`, `abs_minEigenvalue_sub_le_norm`.
  - `\label{item-lin-trace}` (lines 1479–1482): `abs_trace_le_mul_norm`.
  - `\label{fact:TV}` (lines 1458–1467): `fact_tv_paper_formula_counterexample`,
    `probTVDist_multivariateGaussian_le_kl_bound`,
    `probTVDist_multivariateGaussian_same_mean_le_kl_bound`,
    `probTVDist_multivariateGaussian_std_le_kl_bound`.
  - `\label{eq-oracle-guarantee}` and `‖Qᵀ Q - I‖ ≤ δ` (lines 1375–1397): `IsApproxDiag`,
    `norm_transpose_mul_self_sub_one_le`, `isApproxDiag_exactEigenData`,
    `exists_nondiag_rat_isApproxDiag`.
  - `\label{clm-estimate-lambda}` (lines 1485–1511): `approxDiag_maxEigenvalue_le`,
    `approxDiag_minEigenvalue_ge`, `approxDiag_condNumber_le`,
    `approxDiag_eigenvalue_and_condNumber_bounds`.

## Formalization Notes

* `\label{fact:TV}` (`arXiv:2503.11099v1`, `ms.tex`, lines 1464 and 1466): the stated upper bound
  writes `(1 / 2) * √(tr(Σ₁ Σ₂⁻¹) - n + (μ₁ - μ₂)ᵀ Σ₁⁻¹ (μ₁ - μ₂) + ln(det Σ₁ / det Σ₂))` and,
  for `μ₁ = μ₂` and `Σ₂ = I_n`, `(1 / 2) * √(tr(Σ₁) - n + ln(det Σ₁))`. Relative to Pinsker's
  inequality applied to the multivariate Gaussian Kullback–Leibler divergence (Devroye, Mehrabian,
  and Reddad, Proposition 2.1), the precision matrix in the quadratic mean term is `Σ₂⁻¹` rather
  than `Σ₁⁻¹`, and the log-determinant term is `ln(det Σ₂ / det Σ₁) = -ln(det Σ₁ / det Σ₂)` rather
  than `+ln(det Σ₁ / det Σ₂)`. Theorem `fact_tv_paper_formula_counterexample` exhibits rank-2
  rational positive-definite covariance matrices `Σ₁ = diag(3, 1 / 9)` and `Σ₂ = I₂` with
  `μ₁ = μ₂ = 0` for which `tr(Σ₁) - 2 + ln(det Σ₁) > 0` while `probTVDist` strictly exceeds the
  printed bound; `probTVDist_multivariateGaussian_le_kl_bound` and
  `probTVDist_multivariateGaussian_std_le_kl_bound` prove the repaired bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_11099

open scoped ENNReal NNReal Real Matrix MatrixOrder RealInnerProductSpace
open scoped Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory Real Set

/-! ### 1. Spectral Norm, Extreme Eigenvalues, Weyl's Inequality, Trace Bound, and Conditioning -/

section SpectralPreliminaries

/-- Maximum eigenvalue `λ_max(A)` of a real positive-definite `n × n` matrix (`[NeZero n]`). -/
def maxEigenvalue {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) : ℝ :=
  hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- Minimum eigenvalue `λ_min(A)` of a real positive-definite `n × n` matrix (`[NeZero n]`). -/
def minEigenvalue {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) : ℝ :=
  hA.isHermitian.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Spectral condition number `κ(A) = λ_max(A) / λ_min(A)` of a real positive-definite `n × n`
matrix (`[NeZero n]`). -/
def condNumber {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) : ℝ :=
  maxEigenvalue A hA / minEigenvalue A hA

/-- Definitional unfolding of `maxEigenvalue` in terms of `eigenvalues₀`. -/
lemma maxEigenvalue_def {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    maxEigenvalue A hA = hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := (rfl)

/-- Definitional unfolding of `minEigenvalue` in terms of `eigenvalues₀`. -/
lemma minEigenvalue_def {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    minEigenvalue A hA =
      hA.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := (rfl)

/-- Definitional unfolding of `condNumber` as `maxEigenvalue / minEigenvalue`. -/
lemma condNumber_def {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    condNumber A hA = maxEigenvalue A hA / minEigenvalue A hA := (rfl)

private lemma maxEigenvalue_eq_isHermitian {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) : maxEigenvalue A hA = hA.isHermitian.maxEigenvalue := by
  rw [maxEigenvalue_def, hA.isHermitian.maxEigenvalue_def]

private lemma minEigenvalue_eq_isHermitian {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) : minEigenvalue A hA = hA.isHermitian.minEigenvalue := by
  rw [minEigenvalue_def, hA.isHermitian.minEigenvalue_eq_eigenvalues₀_last]

/-- The minimum eigenvalue of a positive-definite `n × n` matrix (`[NeZero n]`) is positive. -/
theorem minEigenvalue_pos {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    0 < minEigenvalue A hA := by
  rw [minEigenvalue_eq_isHermitian]
  exact hA.minEigenvalue_pos

/-- The minimum eigenvalue is at most the maximum eigenvalue for positive-definite `A`. -/
theorem minEigenvalue_le_maxEigenvalue {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) : minEigenvalue A hA ≤ maxEigenvalue A hA := by
  rw [minEigenvalue_eq_isHermitian, maxEigenvalue_eq_isHermitian]
  exact hA.isHermitian.minEigenvalue_le_maxEigenvalue

/-- Every sorted eigenvalue in `eigenvalues₀` is at least `minEigenvalue A hA`. -/
theorem minEigenvalue_le_eigenvalues₀ {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (k : Fin (Fintype.card (Fin n))) :
    minEigenvalue A hA ≤ hA.isHermitian.eigenvalues₀ k := by
  rw [minEigenvalue_eq_isHermitian]
  exact hA.isHermitian.minEigenvalue_le_eigenvalues₀ k

/-- The maximum eigenvalue of a positive-definite `n × n` matrix (`[NeZero n]`) is positive. -/
theorem maxEigenvalue_pos {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    0 < maxEigenvalue A hA :=
  (minEigenvalue_pos A hA).trans_le (minEigenvalue_le_maxEigenvalue A hA)

/-- For a positive-definite matrix `A`, `maxEigenvalue A hA` equals the Euclidean operator norm
`‖A‖`. -/
theorem maxEigenvalue_eq_norm {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    maxEigenvalue A hA = ‖A‖ := by
  rw [maxEigenvalue_eq_isHermitian, hA.posSemidef.l2_opNorm_eq_maxEigenvalue]

/-- For a positive-definite matrix `A`, the Euclidean operator norm of `A⁻¹` equals
`(minEigenvalue A hA)⁻¹`. -/
theorem norm_inv_eq_inv_minEigenvalue {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) : ‖A⁻¹‖ = (minEigenvalue A hA)⁻¹ := by
  rw [minEigenvalue_eq_isHermitian]
  exact hA.l2_opNorm_inv_eq_inv_minEigenvalue

/-- The spectral condition number of any positive-definite `n × n` matrix (`[NeZero n]`) is at
least `1`. -/
theorem one_le_condNumber {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    1 ≤ condNumber A hA := by
  rw [condNumber_def, one_le_div (minEigenvalue_pos A hA)]
  exact minEigenvalue_le_maxEigenvalue A hA

/-- The spectral condition number of any positive-definite `n × n` matrix (`[NeZero n]`) is
strictly positive. -/
theorem condNumber_pos {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    0 < condNumber A hA :=
  lt_of_lt_of_le zero_lt_one (one_le_condNumber A hA)

/-- Weyl's eigenvalue perturbation inequality for `n × n` real symmetric matrices: corresponding
sorted eigenvalues in `eigenvalues₀` differ in absolute value by at most the Euclidean operator
norm `‖A - B‖`. -/
theorem weyl_eigenvalue_perturbation {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin n) :
    |hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) -
      hB.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)| ≤ ‖A - B‖ :=
  hA.abs_eigenvalues₀_sub_le_norm hB (Fin.cast (Fintype.card_fin n).symm i)

/-- Weyl's perturbation bound specialized to `maxEigenvalue` of positive-definite matrices. -/
theorem abs_maxEigenvalue_sub_le_norm {n : ℕ} [NeZero n] {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    |maxEigenvalue A hA - maxEigenvalue B hB| ≤ ‖A - B‖ := by
  rw [maxEigenvalue_eq_isHermitian, maxEigenvalue_eq_isHermitian]
  exact hA.isHermitian.abs_maxEigenvalue_sub_le_l2_opNorm hB.isHermitian

/-- Weyl's perturbation bound specialized to `minEigenvalue` of positive-definite matrices. -/
theorem abs_minEigenvalue_sub_le_norm {n : ℕ} [NeZero n] {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    |minEigenvalue A hA - minEigenvalue B hB| ≤ ‖A - B‖ := by
  rw [minEigenvalue_eq_isHermitian, minEigenvalue_eq_isHermitian]
  exact hA.isHermitian.abs_minEigenvalue_sub_le_l2_opNorm hB.isHermitian

/-- Spectral trace bound: for every `n × n` real matrix `A`, `|A.trace| ≤ n * ‖A‖` in the Euclidean
operator norm. -/
theorem abs_trace_le_mul_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.trace| ≤ (n : ℝ) * ‖A‖ := by
  simpa only [Real.norm_eq_abs, Fintype.card_fin] using Matrix.norm_trace_le_card_mul_l2_opNorm A

end SpectralPreliminaries

/-! ### 2. Repaired Gaussian KL–Pinsker TV Bounds and Counterexample to Printed Formula -/

section GaussianKLTVBounds

/-- Repaired Kullback–Leibler / Pinsker upper bound on normalized total variation distance between
nondegenerate multivariate Gaussians:
`probTVDist (N(μ₁, S₁)) (N(μ₂, S₂)) ≤ (1 / 2) * √(tr(S₁ S₂⁻¹) - n + ⟪μ₁ - μ₂, S₂⁻¹(μ₁ - μ₂)⟫ +
log(det S₂ / det S₁))`. -/
theorem probTVDist_multivariateGaussian_le_kl_bound {n : ℕ}
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    probTVDist (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) ≤
      (1 / 2 : ℝ) * Real.sqrt ((S₁ * S₂⁻¹).trace - (n : ℝ) +
        ⟪μ₁ - μ₂, S₂⁻¹.toEuclideanLin (μ₁ - μ₂)⟫ + Real.log (S₂.det / S₁.det)) := by
  have hfin := InformationTheory.klDiv_multivariateGaussian_ne_top (m₁ := μ₁) (m₂ := μ₂) hS₁ hS₂
  have hpinsk := InformationTheory.half_mul_tvDist_le_sqrt_toReal_klDiv_div_two hfin
  rw [← probTVDist_def] at hpinsk
  have hkl := InformationTheory.toReal_klDiv_multivariateGaussian μ₁ μ₂ hS₁ hS₂
  have htr : (S₂⁻¹ * S₁).trace = (S₁ * S₂⁻¹).trace := Matrix.trace_mul_comm S₂⁻¹ S₁
  have hquad : ⟪μ₂ - μ₁, S₂⁻¹.toEuclideanLin (μ₂ - μ₁)⟫ =
      ⟪μ₁ - μ₂, S₂⁻¹.toEuclideanLin (μ₁ - μ₂)⟫ := by
    have hneg : μ₂ - μ₁ = -(μ₁ - μ₂) := by abel
    rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hdiv :
      (InformationTheory.klDiv (multivariateGaussian μ₁ S₁)
          (multivariateGaussian μ₂ S₂)).toReal / 2 =
        (1 / 4 : ℝ) * ((S₁ * S₂⁻¹).trace - (n : ℝ) +
          ⟪μ₁ - μ₂, S₂⁻¹.toEuclideanLin (μ₁ - μ₂)⟫ + Real.log (S₂.det / S₁.det)) := by
    rw [hkl, Fintype.card_fin, htr, hquad]
    ring
  rw [hdiv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
    show Real.sqrt (1 / 4 : ℝ) = (1 / 2 : ℝ) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hpinsk
  exact hpinsk

/-- Equal-mean specialization of `probTVDist_multivariateGaussian_le_kl_bound`. -/
theorem probTVDist_multivariateGaussian_same_mean_le_kl_bound {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    probTVDist (multivariateGaussian μ S₁) (multivariateGaussian μ S₂) ≤
      (1 / 2 : ℝ) * Real.sqrt ((S₁ * S₂⁻¹).trace - (n : ℝ) + Real.log (S₂.det / S₁.det)) := by
  have h := probTVDist_multivariateGaussian_le_kl_bound μ μ hS₁ hS₂
  simpa only [sub_self, map_zero, inner_zero_right, add_zero] using h

/-- Centered standard-reference specialization of `probTVDist_multivariateGaussian_le_kl_bound`:
`probTVDist (N(0, S₁)) (N(0, I_n)) ≤ (1 / 2) * √(tr(S₁) - n - log(det S₁))`. -/
theorem probTVDist_multivariateGaussian_std_le_kl_bound {n : ℕ}
    {S₁ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosDef) :
    probTVDist (multivariateGaussian 0 S₁) (multivariateGaussian 0 1) ≤
      (1 / 2 : ℝ) * Real.sqrt (S₁.trace - (n : ℝ) - Real.log S₁.det) := by
  have h := probTVDist_multivariateGaussian_same_mean_le_kl_bound 0 hS₁ Matrix.PosDef.one
  have hlog : Real.log ((1 : Matrix (Fin n) (Fin n) ℝ).det / S₁.det) = -Real.log S₁.det := by
    rw [Matrix.det_one, one_div, Real.log_inv]
  rw [inv_one, Matrix.mul_one, hlog, ← sub_eq_add_neg] at h
  exact h

private lemma log_three_bounds : (1 : ℝ) < Real.log 3 ∧ Real.log 3 < 10 / 9 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_d9.trans_le (by norm_num)
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp1 : (27 / 10 : ℝ) < Real.exp 1 :=
      lt_of_le_of_lt (by norm_num) Real.exp_one_gt_d9
    have hpow10 : (27 / 10 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have hexp10 : (Real.exp 1) ^ 10 = Real.exp 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h39 : (3 : ℝ) ^ 9 < Real.exp 10 := by
      linarith [hpow10, hexp10, show (3 : ℝ) ^ 9 < (27 / 10 : ℝ) ^ 10 by norm_num]
    have hpow9 : (3 : ℝ) ^ 9 < (Real.exp (10 / 9 : ℝ)) ^ 9 := by
      rwa [← Real.exp_nat_mul, show (9 : ℕ) * (10 / 9 : ℝ) = 10 by norm_num]
    by_contra! hle
    have hle9 : (Real.exp (10 / 9 : ℝ)) ^ 9 ≤ (3 : ℝ) ^ 9 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hle 9
    linarith

private lemma erf_one_div_sqrt_two_ge :
    (7 / 6 : ℝ) / √π ≤ TauCeti.Real.erf (1 / √2) := by
  have hpi_pos : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by fun_prop
  set c : ℝ := 1 / √2
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hpoly_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) c,
      HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 3) (1 - t ^ 2) t := fun t _ ↦
    (hasDerivAt_id t).sub (by simpa using (hasDerivAt_pow 3 t).div_const 3)
  have hcont_poly : Continuous (fun t : ℝ ↦ 1 - t ^ 2) := by fun_prop
  have hpoly_int : ∫ t in (0 : ℝ)..c, (1 - t ^ 2) = c - c ^ 3 / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hpoly_deriv
      (hcont_poly.intervalIntegrable (μ := volume) 0 c)]; ring
  have hint_ge : c - c ^ 3 / 3 ≤ ∫ t in (0 : ℝ)..c, Real.exp (-t ^ 2) := by
    rw [← hpoly_int]
    refine intervalIntegral.integral_mono_on (by positivity)
      (hcont_poly.intervalIntegrable (μ := volume) 0 c)
      (hcont.intervalIntegrable (μ := volume) 0 c) fun t _ ↦ ?_
    linarith [Real.add_one_le_exp (-t ^ 2)]
  have hc_val : 2 * (c - c ^ 3 / 3) = (5 / 6 : ℝ) * √2 := by
    have hc2 : c ^ 2 = 1 / 2 := by simp [c]
    have hc3 : c ^ 3 = c / 2 := by rw [show c ^ 3 = c ^ 2 * c by ring, hc2]; ring
    have hc_sqrt : c = √2 / 2 := by
      rw [show c = 1 / √2 from rfl, div_eq_div_iff hsqrt2_pos.ne' (by norm_num)]; simp
    rw [hc3, hc_sqrt]; ring
  have hsqrt2_ge : (7 / 5 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  rw [TauCeti.Real.erf_def, show (2 / √π) * (∫ t in (0 : ℝ)..c, Real.exp (-t ^ 2)) =
    (2 * ∫ t in (0 : ℝ)..c, Real.exp (-t ^ 2)) / √π by ring]
  exact div_le_div_of_nonneg_right (by nlinarith) hpi_pos.le

private lemma erf_one_div_three_sqrt_two_le :
    TauCeti.Real.erf ((1 / 3 : ℝ) / √2) ≤ (1 / 2 : ℝ) / √π := by
  have hpi_pos : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_ge : (4 / 3 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  set b : ℝ := (1 / 3 : ℝ) / √2
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by fun_prop
  have hint_le : ∫ t in (0 : ℝ)..b, Real.exp (-t ^ 2) ≤ b := by
    calc
      ∫ t in (0 : ℝ)..b, Real.exp (-t ^ 2) ≤ ∫ _ in (0 : ℝ)..b, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by positivity)
          (hcont.intervalIntegrable (μ := volume) 0 b)
          (continuous_const.intervalIntegrable (μ := volume) 0 b)
          fun t _ ↦ Real.exp_le_one_iff.mpr (by nlinarith)
      _ = b := by simp
  have h2b_le : 2 * b ≤ 1 / 2 := by
    dsimp only [b]
    rw [show 2 * ((1 / 3 : ℝ) / √2) = (2 / 3 : ℝ) / √2 by ring, div_le_iff₀ hsqrt2_pos]; linarith
  rw [TauCeti.Real.erf_def, show (2 / √π) * (∫ t in (0 : ℝ)..b, Real.exp (-t ^ 2)) =
    (2 * ∫ t in (0 : ℝ)..b, Real.exp (-t ^ 2)) / √π by ring]
  exact div_le_div_of_nonneg_right (by linarith) hpi_pos.le

/-- Rank-2 rational positive-definite counterexample to the printed Gaussian KL–Pinsker formula in
`arXiv:2503.11099v1`: for `S₁ = diag(3, 1 / 9)` and `S₂ = I₂` with `μ₁ = μ₂ = 0`, both covariance
matrices are positive definite, the printed radicand `S₁.trace - 2 + log(S₁.det)` is strictly
positive, yet `probTVDist (N(0, S₁)) (N(0, I₂))` strictly exceeds both the printed equal-mean
standard-reference bound and the printed general bound. -/
theorem fact_tv_paper_formula_counterexample :
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1 / 9]
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let μ₁ : EuclideanSpace ℝ (Fin 2) := 0
    let μ₂ : EuclideanSpace ℝ (Fin 2) := 0
    S₁.PosDef ∧ S₂.PosDef ∧
      0 < S₁.trace - 2 + Real.log S₁.det ∧
      (1 / 2 : ℝ) * Real.sqrt (S₁.trace - 2 + Real.log S₁.det) <
        probTVDist (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) ∧
      (1 / 2 : ℝ) * Real.sqrt ((S₁ * S₂⁻¹).trace - 2 +
          ⟪μ₁ - μ₂, S₁⁻¹.toEuclideanLin (μ₁ - μ₂)⟫ + Real.log (S₁.det / S₂.det)) <
        probTVDist (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) := by
  dsimp only
  set d : Fin 2 → ℝ := ![3, 1 / 9]
  set S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  have hd_pos : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hS₁ : S₁.PosDef := Matrix.PosDef.diagonal hd_pos
  have hS₂ : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have htr : S₁.trace = 28 / 9 := by simp [S₁, d, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hdet : S₁.det = 1 / 3 := by simp [S₁, d, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hlog_det : Real.log S₁.det = -Real.log 3 := by rw [hdet, one_div, Real.log_inv]
  obtain ⟨hlog_gt, hlog_lt⟩ := log_three_bounds
  have hrad_pos : 0 < S₁.trace - 2 + Real.log S₁.det := by rw [htr, hlog_det]; linarith
  have hrad_lt : S₁.trace - 2 + Real.log S₁.det < 1 / 9 := by rw [htr, hlog_det]; linarith
  have hrhs_lt : (1 / 2 : ℝ) * Real.sqrt (S₁.trace - 2 + Real.log S₁.det) < 1 / 6 := by
    have hsq_lt : Real.sqrt (S₁.trace - 2 + Real.log S₁.det) < 1 / 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    linarith
  have htv_ge_coord :
      probTVDist (gaussianReal 0 (1 / 9 : ℝ≥0)) (gaussianReal 0 1) ≤
        probTVDist (multivariateGaussian 0 S₁) (multivariateGaussian 0 1) := by
    rw [probTVDist_multivariateGaussian_diagonal_eq_pi 0 (fun i ↦ (hd_pos i).le)]
    let P : Fin 2 → Measure ℝ := fun i ↦ gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)).ofLp i)
      (Real.toNNReal (d i))
    let Q : Fin 2 → Measure ℝ := fun _ ↦ gaussianReal 0 1
    have hP1 : P 1 = gaussianReal 0 (1 / 9 : ℝ≥0) := by
      dsimp [P, d]
      congr 1
      ext
      norm_num
    have hmpP : (Measure.pi P).map (Function.eval (1 : Fin 2)) = P 1 :=
      (MeasureTheory.measurePreserving_eval (μ := P) (1 : Fin 2)).map_eq
    have hmpQ : (Measure.pi Q).map (Function.eval (1 : Fin 2)) = Q 1 :=
      (MeasureTheory.measurePreserving_eval (μ := Q) (1 : Fin 2)).map_eq
    rw [← hP1]
    change probTVDist (P 1) (Q 1) ≤ probTVDist (Measure.pi P) (Measure.pi Q)
    rw [← hmpP, ← hmpQ]
    exact probTVDist_map_le _ _ (measurable_pi_apply (1 : Fin 2))
  have hcoord_ge : (1 / 3 : ℝ) ≤ probTVDist (gaussianReal 0 (1 / 9 : ℝ≥0)) (gaussianReal 0 1) := by
    rw [probTVDist_eq_iSup_abs]
    have hbdd : BddAbove (Set.range fun A : {A : Set ℝ // MeasurableSet A} ↦
        |(gaussianReal 0 (1 / 9 : ℝ≥0)).real A.1 - (gaussianReal 0 1).real A.1|) := by
      refine ⟨2, fun _ ⟨A, hA⟩ ↦ hA ▸ ?_⟩
      have hp0 : 0 ≤ (gaussianReal 0 (1 / 9 : ℝ≥0)).real A.1 := measureReal_nonneg
      have hp1 : (gaussianReal 0 (1 / 9 : ℝ≥0)).real A.1 ≤ 1 := by
        simpa only [probReal_univ] using
          measureReal_mono (μ := gaussianReal 0 (1 / 9 : ℝ≥0)) (Set.subset_univ A.1)
      have hq0 : 0 ≤ (gaussianReal 0 1).real A.1 := measureReal_nonneg
      have hq1 : (gaussianReal 0 1).real A.1 ≤ 1 := by
        simpa only [probReal_univ] using
          measureReal_mono (μ := gaussianReal 0 1) (Set.subset_univ A.1)
      rw [abs_le]
      constructor <;> linarith
    refine le_trans ?_ (le_ciSup hbdd ⟨Set.Icc (-1 / 3 : ℝ) (1 / 3), measurableSet_Icc⟩)
    have hIcc1 : (gaussianReal 0 (1 / 9 : ℝ≥0)).real (Set.Icc (-1 / 3) (1 / 3)) =
        TauCeti.Real.erf (1 / √2) := by
      rw [gaussianReal_Icc_eq_erf 0 (by norm_num) (by norm_num : (-1 / 3 : ℝ) ≤ 1 / 3)]
      have hsqrt_eq : √(2 * ((1 / 9 : ℝ≥0) : ℝ)) = √2 / 3 := by
        rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
          show (2 : ℝ) * (1 / 9 : ℝ) = 2 / 9 by ring, Real.sqrt_div (by norm_num),
          show √(9 : ℝ) = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [hsqrt_eq]
      have hpos : (1 / 3 - 0 : ℝ) / (√2 / 3) = 1 / √2 := by
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        ring
      have hneg : (-1 / 3 - 0 : ℝ) / (√2 / 3) = -(1 / √2) := by
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        ring
      rw [hpos, hneg, TauCeti.Real.erf_neg]
      ring
    have hIcc2 : (gaussianReal 0 1).real (Set.Icc (-1 / 3) (1 / 3)) =
        TauCeti.Real.erf ((1 / 3 : ℝ) / √2) := by
      rw [gaussianReal_Icc_eq_erf 0 one_ne_zero (by norm_num : (-1 / 3 : ℝ) ≤ 1 / 3)]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have hneg : (-1 / 3 : ℝ) / √2 = -((1 / 3 : ℝ) / √2) := by ring
      rw [hneg, TauCeti.Real.erf_neg]
      ring
    rw [hIcc1, hIcc2]
    have hpi_pos : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    have hpi_le : √π ≤ 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    have hsub_pi : (7 / 6 : ℝ) / √π - (1 / 2 : ℝ) / √π = (2 / 3 : ℝ) / √π := by ring
    have hdiff_ge : (2 / 3 : ℝ) / √π ≤
        TauCeti.Real.erf (1 / √2) - TauCeti.Real.erf ((1 / 3 : ℝ) / √2) := by
      linarith [erf_one_div_sqrt_two_ge, erf_one_div_three_sqrt_two_le, hsub_pi]
    have hthird : (1 / 3 : ℝ) ≤ (2 / 3 : ℝ) / √π := by
      rw [le_div_iff₀ hpi_pos]
      linarith
    exact (hthird.trans hdiff_ge).trans (le_abs_self _)
  have hmain_lt :
      (1 / 2 : ℝ) * Real.sqrt (S₁.trace - 2 + Real.log S₁.det) <
        probTVDist (multivariateGaussian 0 S₁) (multivariateGaussian 0 1) :=
    lt_of_lt_of_le hrhs_lt (le_trans (by norm_num) (hcoord_ge.trans htv_ge_coord))
  have hgen_eq :
      (1 / 2 : ℝ) * Real.sqrt ((S₁ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).trace - 2 +
        ⟪(0 : EuclideanSpace ℝ (Fin 2)) - 0,
          S₁⁻¹.toEuclideanLin ((0 : EuclideanSpace ℝ (Fin 2)) - 0)⟫ +
        Real.log (S₁.det / (1 : Matrix (Fin 2) (Fin 2) ℝ).det)) =
      (1 / 2 : ℝ) * Real.sqrt (S₁.trace - 2 + Real.log S₁.det) := by
    simp
  exact ⟨hS₁, hS₂, hrad_pos, hmain_lt, hgen_eq ▸ hmain_lt⟩

end GaussianKLTVBounds

/-! ### 3. Approximate Diagonalization Guarantee and Eigenvalue Stability -/

section ApproxDiagStability

/-- Mathematical guarantee of an approximate diagonalization `(s, Q)` of `A` at relative accuracy
`δ`: strictly positive square-root eigenvalues `s i > 0`, singular values of `Q` in
`[1 - δ / 3, 1 + δ / 3]`, and spectral residual `‖A - Q * diag(s^2) * Qᵀ‖ ≤ δ * ‖A‖`. -/
def IsApproxDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (s : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, 0 < s i) ∧
  (∀ v : EuclideanSpace ℝ (Fin n),
    (1 - δ / 3) * ‖v‖ ≤ ‖Q.toEuclideanLin v‖ ∧
      ‖Q.toEuclideanLin v‖ ≤ (1 + δ / 3) * ‖v‖) ∧
  ‖A - Q * Matrix.diagonal (fun i ↦ (s i) ^ 2) * Qᵀ‖ ≤ δ * ‖A‖

/-- Equivalence unfolding `IsApproxDiag` into its three defining clauses. -/
@[simp]
lemma isApproxDiag_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (s : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsApproxDiag A δ s Q ↔
      (∀ i, 0 < s i) ∧
      (∀ v : EuclideanSpace ℝ (Fin n),
        (1 - δ / 3) * ‖v‖ ≤ ‖Q.toEuclideanLin v‖ ∧
          ‖Q.toEuclideanLin v‖ ≤ (1 + δ / 3) * ‖v‖) ∧
      ‖A - Q * Matrix.diagonal (fun i ↦ (s i) ^ 2) * Qᵀ‖ ≤ δ * ‖A‖ := (Iff.rfl)

/-- Every approximate square-root eigenvalue returned by `IsApproxDiag` is strictly positive. -/
lemma IsApproxDiag.s_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ} {s : Fin n → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (h : IsApproxDiag A δ s Q) : ∀ i, 0 < s i := h.1

private lemma norm_transpose_real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

private lemma toEuclideanCLM_apply_eq_toEuclideanLin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) M v = M.toEuclideanLin v :=
  DFunLike.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin M) v

private lemma ofLp_toEuclideanLin_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp := by
  rw [← toEuclideanCLM_apply_eq_toEuclideanLin]
  exact Matrix.ofLp_toEuclideanCLM M v

private lemma inner_toEuclideanLin_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, M.toEuclideanLin v⟫ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [← toEuclideanCLM_apply_eq_toEuclideanLin]
  exact Matrix.inner_toEuclideanCLM M u v

private lemma toEuclideanLin_mul_apply {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    M.toEuclideanLin (N.toEuclideanLin v) = (M * N).toEuclideanLin v := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_toEuclideanLin_apply, ofLp_toEuclideanLin_apply, ofLp_toEuclideanLin_apply,
    Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_toEuclideanLin_apply, Matrix.one_mulVec]

private lemma norm_toEuclideanLin_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [← toEuclideanCLM_apply_eq_toEuclideanLin, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm v

private lemma inner_transpose_mul_self {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, (Qᵀ * Q).toEuclideanLin v⟫ = ‖Q.toEuclideanLin v‖ ^ 2 := by
  have h1 := inner_toEuclideanLin_apply (Qᵀ * Q) v v
  have h2 : v.ofLp ⬝ᵥ ((Qᵀ * Q) *ᵥ v.ofLp) = (Q *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h3 : ‖Q.toEuclideanLin v‖ ^ 2 = (Q *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanLin_apply]
    simp [dotProduct, Real.norm_eq_abs, sq]
  linarith

/-- Exact spectral diagonalization satisfies `IsApproxDiag A δ` for every `0 ≤ δ` and every
positive-definite matrix `A`. -/
theorem isApproxDiag_exactEigenData {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    IsApproxDiag A δ (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i))
      (exactEigenData A hA.isHermitian).2 := by
  obtain ⟨_, hQtQ, hspec⟩ := exactEigenData_spec A hA.isHermitian
  set Q : Matrix (Fin n) (Fin n) ℝ := (exactEigenData A hA.isHermitian).2
  have hd_eq : (exactEigenData A hA.isHermitian).1 = hA.isHermitian.eigenvalues := rfl
  rw [isApproxDiag_iff]
  refine ⟨fun i ↦ Real.sqrt_pos.mpr (hA.eigenvalues_pos i), fun v ↦ ?_, ?_⟩
  · have hnorm_sq : ‖Q.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← inner_transpose_mul_self Q v, hQtQ, toEuclideanLin_one_apply,
        real_inner_self_eq_norm_sq]
    have hnorm : ‖Q.toEuclideanLin v‖ = ‖v‖ := by
      nlinarith [norm_nonneg (Q.toEuclideanLin v), norm_nonneg v]
    rw [hnorm]
    exact ⟨mul_le_of_le_one_left (norm_nonneg v) (by linarith),
      le_mul_of_one_le_left (norm_nonneg v) (by linarith)⟩
  · have hsq : (fun i ↦ (Real.sqrt (hA.isHermitian.eigenvalues i)) ^ 2) =
        (exactEigenData A hA.isHermitian).1 := by
      rw [hd_eq]
      funext i
      exact Real.sq_sqrt (hA.eigenvalues_pos i).le
    rw [hsq, ← hspec, sub_self, norm_zero]
    exact mul_nonneg hδ (norm_nonneg A)

/-- Non-vacuous rational `2 × 2` witness for `IsApproxDiag`: there exist a non-diagonal rational
positive-definite matrix `A : Matrix (Fin 2) (Fin 2) ℚ`, rational `s : Fin 2 → ℚ`, and rational
`Q : Matrix (Fin 2) (Fin 2) ℚ` such that `A ≠ Q * diag(s^2) * Qᵀ` and `(s, Q)` satisfies
`IsApproxDiag` at accuracy `δ = 1 / 10`. -/
theorem exists_nondiag_rat_isApproxDiag :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ) (s : Fin 2 → ℚ) (Q : Matrix (Fin 2) (Fin 2) ℚ),
      ¬ A.IsDiag ∧ (A.map (Rat.cast : ℚ → ℝ)).PosDef ∧
      A ≠ Q * Matrix.diagonal (fun i ↦ (s i) ^ 2) * Qᵀ ∧
      IsApproxDiag (A.map (Rat.cast : ℚ → ℝ)) (1 / 10 : ℝ)
        (fun i ↦ (s i : ℝ)) (Q.map (Rat.cast : ℚ → ℝ)) := by
  let Q : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (3 / 5 : ℚ) else -4 / 5)
      else (if j = 0 then (4 / 5 : ℚ) else 3 / 5)
  let s : Fin 2 → ℚ := ![2, 1]
  let A₀ : Matrix (Fin 2) (Fin 2) ℚ := Q * Matrix.diagonal (fun i ↦ (s i) ^ 2) * Qᵀ
  let A : Matrix (Fin 2) (Fin 2) ℚ := A₀ + (1 / 10 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)
  set QR : Matrix (Fin 2) (Fin 2) ℝ := Q.map (Rat.cast : ℚ → ℝ)
  refine ⟨A, s, Q, ?_, ?_, ?_, ?_⟩
  · intro hdiag
    have h01 : A 0 1 = 0 := hdiag (by decide : (0 : Fin 2) ≠ 1)
    have hval : A 0 1 = 36 / 25 := by
      simp [A, A₀, Q, s, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]; norm_num
    linarith
  · set M : Matrix (Fin 2) (Fin 2) ℝ :=
      QR * Matrix.diagonal (fun i : Fin 2 ↦ ((s i : ℝ)) ^ 2) * QRᵀ +
        (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hAR_eq : A.map (Rat.cast : ℚ → ℝ) = M := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, A, A₀, QR, Q, s, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
    have hM : M.PosDef := by
      have hsym : M.IsHermitian := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [M, QR, Q, s, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] <;>
          norm_num
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
      simp only [star_trivial]
      have hx_pos : 0 < x ⬝ᵥ x := Matrix.dotProduct_self_star_pos_iff.mpr hx
      have hpsd :
          0 ≤ x ⬝ᵥ ((QR * Matrix.diagonal (fun i : Fin 2 ↦ ((s i : ℝ)) ^ 2) * QRᵀ) *ᵥ x) := by
        have hconj := (Matrix.PosSemidef.diagonal fun i : Fin 2 ↦
          sq_nonneg (s i : ℝ)).mul_mul_conjTranspose_same QR
        simpa only [RCLike.re_to_real, Matrix.conjTranspose_eq_transpose_of_trivial,
          star_trivial] using hconj.re_dotProduct_nonneg x
      have hadd_dot : x ⬝ᵥ (M *ᵥ x) =
          x ⬝ᵥ ((QR * Matrix.diagonal (fun i : Fin 2 ↦ ((s i : ℝ)) ^ 2) * QRᵀ) *ᵥ x) +
            (1 / 10 : ℝ) * (x ⬝ᵥ x) := by
        dsimp only [M]
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul]
      linarith
    exact hAR_eq.symm ▸ hM
  · intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) heq
    dsimp [A, A₀] at h00; simp at h00
  · have hQtQ_real : QRᵀ * QR = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [QR, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [isApproxDiag_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [s], fun v ↦ ?_, ?_⟩
    · have hnorm_sq : ‖QR.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← inner_transpose_mul_self QR v, hQtQ_real, toEuclideanLin_one_apply,
          real_inner_self_eq_norm_sq]
      have hnorm : ‖QR.toEuclideanLin v‖ = ‖v‖ := by
        nlinarith [norm_nonneg (QR.toEuclideanLin v), norm_nonneg v]
      rw [hnorm]
      exact ⟨mul_le_of_le_one_left (norm_nonneg v) (by norm_num),
        le_mul_of_one_le_left (norm_nonneg v) (by norm_num)⟩
    · have hsub_eq : A.map (Rat.cast : ℚ → ℝ) -
          QR * Matrix.diagonal (fun i : Fin 2 ↦ ((s i : ℝ)) ^ 2) * QRᵀ =
          (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [A, A₀, QR, Q, s, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
      rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
      have hone_le : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
      have hA_ge_one : (1 : ℝ) ≤ ‖A.map (Rat.cast : ℚ → ℝ)‖ := by
        have h00 := Matrix.norm_apply_le_l2_opNorm (A.map (Rat.cast : ℚ → ℝ)) 0 0
        have hval00 : (A.map (Rat.cast : ℚ → ℝ)) 0 0 = 52 / 25 + 1 / 10 := by
          simp [A, A₀, Q, s, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]; norm_num
        rw [hval00, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h00
        linarith
      nlinarith

private lemma norm_transpose_mul_self_sub_one_le_of_le_three {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 3)
    (hQ : ∀ v : EuclideanSpace ℝ (Fin n),
      (1 - δ / 3) * ‖v‖ ≤ ‖Q.toEuclideanLin v‖ ∧
        ‖Q.toEuclideanLin v‖ ≤ (1 + δ / 3) * ‖v‖) :
    ‖Qᵀ * Q - 1‖ ≤ δ := by
  set M : Matrix (Fin n) (Fin n) ℝ := Qᵀ * Q - 1
  have hM : M.IsHermitian := by
    ext i j; simp [M, Matrix.mul_apply, Matrix.one_apply, eq_comm, mul_comm]
  rw [hM.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg hδ0).mpr fun i ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := hM.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hM.eigenvectorBasis.norm_eq_one i
  have hu_eig : M.toEuclideanLin u = (hM.eigenvalues i) • u := by
    apply WithLp.ofLp_injective 2
    rw [ofLp_toEuclideanLin_apply]; exact hM.mulVec_eigenvectorBasis i
  have hinner_M : ⟪u, M.toEuclideanLin u⟫ = hM.eigenvalues i := by
    rw [hu_eig, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]; ring
  have hinner_diff : ⟪u, M.toEuclideanLin u⟫ = ‖Q.toEuclideanLin u‖ ^ 2 - 1 := by
    calc
      ⟪u, M.toEuclideanLin u⟫ = ⟪u, (Qᵀ * Q).toEuclideanLin u⟫ -
          ⟪u, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u⟫ := by
        simp only [M, map_sub, LinearMap.sub_apply, inner_sub_right]
      _ = ‖Q.toEuclideanLin u‖ ^ 2 - 1 := by
        rw [inner_transpose_mul_self, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq, hu_norm]
        ring
  obtain ⟨hq_lo, hq_hi⟩ := hQ u
  rw [hu_norm, mul_one] at hq_lo hq_hi
  have hq_nn : 0 ≤ ‖Q.toEuclideanLin u‖ := norm_nonneg _
  rw [Real.norm_eq_abs, ← hinner_M, hinner_diff, abs_le]
  constructor <;> nlinarith

/-- If every singular value of `Q` lies in `[1 - δ / 3, 1 + δ / 3]` for `0 < δ ≤ 3 / 2`, then
`‖Qᵀ * Q - 1‖ ≤ δ` in Euclidean operator norm. -/
theorem norm_transpose_mul_self_sub_one_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 3 / 2)
    (hQ : ∀ v : EuclideanSpace ℝ (Fin n),
      (1 - δ / 3) * ‖v‖ ≤ ‖Q.toEuclideanLin v‖ ∧
        ‖Q.toEuclideanLin v‖ ≤ (1 + δ / 3) * ‖v‖) :
    ‖Qᵀ * Q - 1‖ ≤ δ :=
  norm_transpose_mul_self_sub_one_le_of_le_three hδ_pos.le (by linarith) hQ

/-- Upper singular-value bound `(1 + δ / 3)` yields Euclidean operator norm bound
`‖Q‖ ≤ 1 + δ / 3`. -/
theorem norm_le_of_sv_bounds {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hQ : ∀ v : EuclideanSpace ℝ (Fin n),
      (1 - δ / 3) * ‖v‖ ≤ ‖Q.toEuclideanLin v‖ ∧
        ‖Q.toEuclideanLin v‖ ≤ (1 + δ / 3) * ‖v‖) :
    ‖Q‖ ≤ 1 + δ / 3 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v ↦ ?_
  rw [toEuclideanCLM_apply_eq_toEuclideanLin]; exact (hQ v).2

/-- When `δ < 3` and every singular value of `Q` lies in `[1 - δ / 3, 1 + δ / 3]`, the Gram matrix
`Qᵀ * Q` is strictly positive definite. -/
theorem posDef_transpose_mul_self_of_sv_bounds {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {δ : ℝ} (hδ3 : δ < 3)
    (hQ : ∀ v : EuclideanSpace ℝ (Fin n),
      (1 - δ / 3) * ‖v‖ ≤ ‖Q.toEuclideanLin v‖ ∧
        ‖Q.toEuclideanLin v‖ ≤ (1 + δ / 3) * ‖v‖) :
    (Qᵀ * Q).PosDef := by
  have hsym : (Qᵀ * Q).IsHermitian := by ext i j; simp [Matrix.mul_apply, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  simp only [star_trivial]
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hv_pos : 0 < ‖v‖ :=
    norm_pos_iff.mpr fun hv0 ↦ hx (by simpa [v] using congrArg WithLp.ofLp hv0)
  have hpos_q : 0 < ‖Q.toEuclideanLin v‖ := lt_of_lt_of_le (by nlinarith) (hQ v).1
  have hdot : x ⬝ᵥ ((Qᵀ * Q) *ᵥ x) = ‖Q.toEuclideanLin v‖ ^ 2 := by
    rw [← inner_transpose_mul_self Q v, inner_toEuclideanLin_apply]
  rw [hdot]; positivity

/-- When `δ < 3` and every singular value of `Q` lies in `[1 - δ / 3, 1 + δ / 3]`, `Q` is
invertible (`IsUnit Q`) and `‖Q⁻¹‖ ≤ (1 - δ / 3)⁻¹`. -/
theorem isUnit_and_norm_inv_le_of_sv_bounds {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {δ : ℝ} (hδ3 : δ < 3)
    (hQ : ∀ v : EuclideanSpace ℝ (Fin n),
      (1 - δ / 3) * ‖v‖ ≤ ‖Q.toEuclideanLin v‖ ∧
        ‖Q.toEuclideanLin v‖ ≤ (1 + δ / 3) * ‖v‖) :
    IsUnit Q ∧ ‖Q⁻¹‖ ≤ (1 - δ / 3)⁻¹ := by
  have hQQ := posDef_transpose_mul_self_of_sv_bounds hδ3 hQ
  have hdet_pos : 0 < (Qᵀ * Q).det := hQQ.det_pos
  rw [Matrix.det_mul, Matrix.det_transpose] at hdet_pos
  have hdet_ne : Q.det ≠ 0 := fun h0 ↦ by simp [h0] at hdet_pos
  refine ⟨(Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr hdet_ne), ?_⟩
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  have hpos : 0 < 1 - δ / 3 := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hpos.le) fun w ↦ ?_
  rw [toEuclideanCLM_apply_eq_toEuclideanLin]
  have hmul : Q.toEuclideanLin (Q⁻¹.toEuclideanLin w) = w := by
    rw [toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hdet_ne),
      toEuclideanLin_one_apply]
  have hlo := (hQ (Q⁻¹.toEuclideanLin w)).1
  rw [hmul] at hlo
  rwa [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]

/-- Two-sided singular-value bounds `[1 - δ / 3, 1 + δ / 3]` for `Q` (`0 ≤ δ < 3`) transfer to the
transpose `Qᵀ`. -/
theorem sv_bounds_transpose {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ3 : δ < 3)
    (hQ : ∀ v : EuclideanSpace ℝ (Fin n),
      (1 - δ / 3) * ‖v‖ ≤ ‖Q.toEuclideanLin v‖ ∧
        ‖Q.toEuclideanLin v‖ ≤ (1 + δ / 3) * ‖v‖)
    (v : EuclideanSpace ℝ (Fin n)) :
    (1 - δ / 3) * ‖v‖ ≤ ‖Qᵀ.toEuclideanLin v‖ ∧
      ‖Qᵀ.toEuclideanLin v‖ ≤ (1 + δ / 3) * ‖v‖ := by
  obtain ⟨hunit, hinv_le⟩ := isUnit_and_norm_inv_le_of_sv_bounds hδ3 hQ
  have hnorm_Qt : ‖Qᵀ‖ ≤ 1 + δ / 3 := by
    rw [norm_transpose_real]; exact norm_le_of_sv_bounds hδ0 hQ
  constructor
  · have hpos : 0 < 1 - δ / 3 := by linarith
    have hdet_ne : Q.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det Q).mp hunit)
    have hprod : (Q⁻¹)ᵀ * Qᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hdet_ne),
        Matrix.transpose_one]
    have hmul : (Q⁻¹)ᵀ.toEuclideanLin (Qᵀ.toEuclideanLin v) = v := by
      rw [toEuclideanLin_mul_apply, hprod, toEuclideanLin_one_apply]
    have hle_op := norm_toEuclideanLin_le (Q⁻¹)ᵀ (Qᵀ.toEuclideanLin v)
    rw [hmul, norm_transpose_real] at hle_op
    have hbound : ‖v‖ ≤ (1 - δ / 3)⁻¹ * ‖Qᵀ.toEuclideanLin v‖ :=
      hle_op.trans (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _))
    rwa [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm] at hbound
  · exact (norm_toEuclideanLin_le Qᵀ v).trans
      (mul_le_mul_of_nonneg_right hnorm_Qt (norm_nonneg v))

/-- Lower bound `(1 - δ / 3) ^ (2 * n) ≤ Q.det ^ 2` when `δ < 3` and every singular value of `Q`
lies in `[1 - δ / 3, 1 + δ / 3]`. -/
theorem det_sq_ge_of_sv_bounds {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hδ3 : δ < 3)
    (hQ : ∀ v : EuclideanSpace ℝ (Fin n),
      (1 - δ / 3) * ‖v‖ ≤ ‖Q.toEuclideanLin v‖ ∧
        ‖Q.toEuclideanLin v‖ ≤ (1 + δ / 3) * ‖v‖) :
    (1 - δ / 3) ^ (2 * n) ≤ Q.det ^ 2 := by
  have hQQ := posDef_transpose_mul_self_of_sv_bounds hδ3 hQ
  have hdet_eq : Q.det ^ 2 = ∏ i : Fin n, hQQ.isHermitian.eigenvalues i := by
    have h1 : (Qᵀ * Q).det = Q.det ^ 2 := by rw [Matrix.det_mul, Matrix.det_transpose, sq]
    simpa [← h1] using hQQ.isHermitian.det_eq_prod_eigenvalues
  rw [hdet_eq, pow_mul]
  have hconst : ((1 - δ / 3) ^ 2) ^ n = ∏ _ : Fin n, (1 - δ / 3) ^ 2 := by simp
  rw [hconst]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i _ ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := hQQ.isHermitian.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hQQ.isHermitian.eigenvectorBasis.norm_eq_one i
  have hu_eig : (Qᵀ * Q).toEuclideanLin u = (hQQ.isHermitian.eigenvalues i) • u := by
    apply WithLp.ofLp_injective 2
    rw [ofLp_toEuclideanLin_apply]; exact hQQ.isHermitian.mulVec_eigenvectorBasis i
  have heig_eq : hQQ.isHermitian.eigenvalues i = ‖Q.toEuclideanLin u‖ ^ 2 := by
    have h := inner_transpose_mul_self Q u
    rw [hu_eig, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm] at h
    linarith
  have hlo : 1 - δ / 3 ≤ ‖Q.toEuclideanLin u‖ := by
    simpa only [hu_norm, mul_one] using (hQ u).1
  rw [heig_eq]
  exact pow_le_pow_left₀ (by linarith) hlo 2

private lemma diagonal_maxEigenvalue_exists {n : ℕ} [NeZero n] {d : Fin n → ℝ}
    (hd : ∀ i, 0 < d i) :
    ∃ i₀ : Fin n, d i₀ = maxEigenvalue (Matrix.diagonal d) (Matrix.PosDef.diagonal hd) := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  refine ⟨i₀, le_antisymm ?_ ?_⟩
  · rw [maxEigenvalue_eq_norm, Matrix.l2_opNorm_diagonal]
    simpa only [Real.norm_eq_abs, abs_of_pos (hd i₀)] using norm_le_pi_norm d i₀
  · rw [maxEigenvalue_eq_norm, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (hd i₀).le).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (hd j)]
    exact hi₀ j (Finset.mem_univ j)

/-- Explicit inverse formula `(Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹)` for a
diagonal matrix with nonzero entries. -/
theorem diagonal_inv_eq {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hd i]
  · simp [hij]

private lemma diagonal_minEigenvalue_exists {n : ℕ} [NeZero n] {d : Fin n → ℝ}
    (hd : ∀ i, 0 < d i) :
    ∃ i₁ : Fin n, d i₁ = minEigenvalue (Matrix.diagonal d) (Matrix.PosDef.diagonal hd) := by
  have hΛ := Matrix.PosDef.diagonal hd
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  have hinv_eq : (minEigenvalue (Matrix.diagonal d) hΛ)⁻¹ = (d i₁)⁻¹ := by
    rw [← norm_inv_eq_inv_minEigenvalue, diagonal_inv_eq (fun i ↦ (hd i).ne'),
      Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (hd i₁).le)).mpr fun j ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hd j))]
      exact inv_anti₀ (hd i₁) (hi₁ j (Finset.mem_univ j))
    · simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hd i₁))] using
        norm_le_pi_norm (fun i ↦ (d i)⁻¹) i₁
  exact ⟨i₁, inv_injective hinv_eq.symm⟩

/-- Congruence `U * M * Uᵀ` of a positive-definite real matrix `M` by an invertible matrix `U` is
positive definite. -/
theorem posDef_conj_of_isUnit {n : ℕ} {U M : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsUnit U) (hM : M.PosDef) : (U * M * Uᵀ).PosDef := by
  have hU_t : IsUnit Uᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hstar : star Uᵀ = U := by ext i j; simp
  simpa only [hstar] using (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := M) hU_t).mpr hM

private lemma inner_conj_diagonal_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, (Q * Matrix.diagonal d * Qᵀ).toEuclideanLin v⟫ =
      (Qᵀ.toEuclideanLin v).ofLp ⬝ᵥ (Matrix.diagonal d *ᵥ (Qᵀ.toEuclideanLin v).ofLp) := by
  have hvQ : v.ofLp ᵥ* Q = Qᵀ *ᵥ v.ofLp := by
    simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose Qᵀ v.ofLp
  rw [inner_toEuclideanLin_apply, ofLp_toEuclideanLin_apply, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec v.ofLp Q (Matrix.diagonal d * Qᵀ), Matrix.dotProduct_mulVec,
    hvQ, ← Matrix.mulVec_mulVec v.ofLp (Matrix.diagonal d) Qᵀ]

private lemma exists_rayleigh_eq_diag_entry {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hunitQ : IsUnit Q) (d : Fin n → ℝ) (i : Fin n) :
    ∃ v : EuclideanSpace ℝ (Fin n),
      ‖Qᵀ.toEuclideanLin v‖ = 1 ∧
        ⟪v, (Q * Matrix.diagonal d * Qᵀ).toEuclideanLin v⟫ = d i := by
  let w : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i (1 : ℝ)
  have hdetQ : Q.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det Q).mp hunitQ)
  let v : EuclideanSpace ℝ (Fin n) := (Q⁻¹)ᵀ.toEuclideanLin w
  have hQt_v : Qᵀ.toEuclideanLin v = w := by
    have hprod : Qᵀ * (Q⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hdetQ),
        Matrix.transpose_one]
    dsimp only [v]
    rw [toEuclideanLin_mul_apply, hprod, toEuclideanLin_one_apply]
  refine ⟨v, by simp [hQt_v, w, PiLp.norm_single], ?_⟩
  rw [inner_conj_diagonal_apply, hQt_v]
  simp [w, Matrix.mulVec_diagonal, dotProduct]

/-- Upper eigenvalue stability under approximate diagonalization: for positive-definite `A`,
`0 < δ`, `δ * condNumber A hA < 1`, and `IsApproxDiag A δ s Q` with `Λ = diag(s^2)`,
`maxEigenvalue Λ hΛ ≤ (1 + δ) ^ 3 * maxEigenvalue A hA`. -/
theorem approxDiag_maxEigenvalue_le {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_cond : δ * condNumber A hA < 1)
    {s : Fin n → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} (happrox : IsApproxDiag A δ s Q) :
    let Λ := Matrix.diagonal (fun i ↦ (s i) ^ 2)
    let hΛ : Λ.PosDef := Matrix.PosDef.diagonal (fun i ↦ sq_pos_of_pos (happrox.s_pos i))
    maxEigenvalue Λ hΛ ≤ (1 + δ) ^ 3 * maxEigenvalue A hA := by
  dsimp only
  obtain ⟨hs_pos, hQ_sv, hres⟩ := isApproxDiag_iff A δ s Q |>.mp happrox
  set d : Fin n → ℝ := fun i ↦ (s i) ^ 2
  have hd_pos : ∀ i, 0 < d i := fun i ↦ sq_pos_of_pos (hs_pos i)
  set Λ := Matrix.diagonal d
  have hΛ : Λ.PosDef := Matrix.PosDef.diagonal hd_pos
  have hδ_lt_one : δ < 1 := by nlinarith [one_le_condNumber A hA]
  obtain ⟨hunitQ, _⟩ := isUnit_and_norm_inv_le_of_sv_bounds (by linarith) hQ_sv
  set B := Q * Λ * Qᵀ
  change ‖A - B‖ ≤ δ * ‖A‖ at hres
  have hB : B.PosDef := posDef_conj_of_isUnit hunitQ hΛ
  have hweyl : maxEigenvalue B hB - maxEigenvalue A hA ≤ δ * maxEigenvalue A hA := by
    have hw := (abs_le.mp (abs_maxEigenvalue_sub_le_norm hA hB)).1
    nlinarith [hw, hres, maxEigenvalue_eq_norm A hA]
  obtain ⟨i₀, hi₀⟩ := diagonal_maxEigenvalue_exists hd_pos
  obtain ⟨v, hQt_norm, hquad⟩ := exists_rayleigh_eq_diag_entry hunitQ d i₀
  have hv_norm_bound : (1 - δ / 3) * ‖v‖ ≤ 1 := by
    simpa only [hQt_norm] using (sv_bounds_transpose hδ_pos.le (by linarith) hQ_sv v).1
  have hrayleigh : ⟪v, B.toEuclideanLin v⟫ ≤ maxEigenvalue B hB * ‖v‖ ^ 2 := by
    rw [maxEigenvalue_eq_isHermitian]
    simpa only [RCLike.re_to_real] using hB.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq v
  have hsq_v : (1 - δ / 3) ^ 2 * ‖v‖ ^ 2 ≤ 1 := by
    have hprod := pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg v)) hv_norm_bound 2
    linarith [show ((1 - δ / 3) * ‖v‖) ^ 2 = (1 - δ / 3) ^ 2 * ‖v‖ ^ 2 by ring]
  have hΛ_le_B : (1 - δ / 3) ^ 2 * maxEigenvalue Λ hΛ ≤ maxEigenvalue B hB := by
    calc
      (1 - δ / 3) ^ 2 * maxEigenvalue Λ hΛ = (1 - δ / 3) ^ 2 * ⟪v, B.toEuclideanLin v⟫ := by
        rw [hquad, hi₀]
      _ ≤ (1 - δ / 3) ^ 2 * (maxEigenvalue B hB * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hrayleigh (sq_nonneg _)
      _ = maxEigenvalue B hB * ((1 - δ / 3) ^ 2 * ‖v‖ ^ 2) := by ring
      _ ≤ maxEigenvalue B hB := by nlinarith [maxEigenvalue_pos B hB]
  have hpoly : 1 + δ ≤ (1 - δ / 3) ^ 2 * (1 + δ) ^ 3 := by
    have h2 := pow_le_pow_left₀ zero_le_one (by nlinarith : 1 ≤ (1 + δ) * (1 - δ / 3)) 2
    nlinarith [show ((1 + δ) * (1 - δ / 3)) ^ 2 * (1 + δ) =
      (1 - δ / 3) ^ 2 * (1 + δ) ^ 3 by ring]
  have hstep : (1 - δ / 3) ^ 2 * maxEigenvalue Λ hΛ ≤
      (1 - δ / 3) ^ 2 * ((1 + δ) ^ 3 * maxEigenvalue A hA) := by
    calc
      (1 - δ / 3) ^ 2 * maxEigenvalue Λ hΛ ≤ (1 + δ) * maxEigenvalue A hA := by linarith
      _ ≤ ((1 - δ / 3) ^ 2 * (1 + δ) ^ 3) * maxEigenvalue A hA :=
        mul_le_mul_of_nonneg_right hpoly (maxEigenvalue_pos A hA).le
      _ = (1 - δ / 3) ^ 2 * ((1 + δ) ^ 3 * maxEigenvalue A hA) := by ring
  exact le_of_mul_le_mul_left hstep (sq_pos_of_pos (by linarith))

/-- Lower eigenvalue stability under approximate diagonalization: for positive-definite `A`,
`0 < δ`, `δ * condNumber A hA < 1`, and `IsApproxDiag A δ s Q` with `Λ = diag(s^2)`,
`((1 - δ * condNumber A hA) * minEigenvalue A hA) / (1 + δ) ^ 2 ≤ minEigenvalue Λ hΛ`. -/
theorem approxDiag_minEigenvalue_ge {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_cond : δ * condNumber A hA < 1)
    {s : Fin n → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} (happrox : IsApproxDiag A δ s Q) :
    let Λ := Matrix.diagonal (fun i ↦ (s i) ^ 2)
    let hΛ : Λ.PosDef := Matrix.PosDef.diagonal (fun i ↦ sq_pos_of_pos (happrox.s_pos i))
    ((1 - δ * condNumber A hA) * minEigenvalue A hA) / (1 + δ) ^ 2 ≤ minEigenvalue Λ hΛ := by
  dsimp only
  obtain ⟨hs_pos, hQ_sv, hres⟩ := isApproxDiag_iff A δ s Q |>.mp happrox
  set d : Fin n → ℝ := fun i ↦ (s i) ^ 2
  have hd_pos : ∀ i, 0 < d i := fun i ↦ sq_pos_of_pos (hs_pos i)
  set Λ := Matrix.diagonal d
  have hΛ : Λ.PosDef := Matrix.PosDef.diagonal hd_pos
  have hδ_lt_one : δ < 1 := by nlinarith [one_le_condNumber A hA]
  obtain ⟨hunitQ, _⟩ := isUnit_and_norm_inv_le_of_sv_bounds (by linarith) hQ_sv
  set B := Q * Λ * Qᵀ
  change ‖A - B‖ ≤ δ * ‖A‖ at hres
  have hB : B.PosDef := posDef_conj_of_isUnit hunitQ hΛ
  have hcond_mul : condNumber A hA * minEigenvalue A hA = maxEigenvalue A hA := by
    rw [condNumber_def, div_mul_cancel₀ _ (minEigenvalue_pos A hA).ne']
  have hweyl : (1 - δ * condNumber A hA) * minEigenvalue A hA ≤ minEigenvalue B hB := by
    have hw := (abs_le.mp (abs_minEigenvalue_sub_le_norm hA hB)).2
    nlinarith [hw, hres, maxEigenvalue_eq_norm A hA, hcond_mul]
  obtain ⟨i₁, hi₁⟩ := diagonal_minEigenvalue_exists hd_pos
  obtain ⟨v, hQt_norm, hquad⟩ := exists_rayleigh_eq_diag_entry hunitQ d i₁
  have hv_norm_ge : 1 ≤ (1 + δ / 3) * ‖v‖ := by
    simpa only [hQt_norm] using (sv_bounds_transpose hδ_pos.le (by linarith) hQ_sv v).2
  have hrayleigh : minEigenvalue B hB * ‖v‖ ^ 2 ≤ ⟪v, B.toEuclideanLin v⟫ := by
    rw [minEigenvalue_eq_isHermitian]
    simpa only [RCLike.re_to_real] using hB.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner v
  have hsq_v : 1 ≤ (1 + δ / 3) ^ 2 * ‖v‖ ^ 2 := by
    have hprod := pow_le_pow_left₀ zero_le_one hv_norm_ge 2
    linarith [show ((1 + δ / 3) * ‖v‖) ^ 2 = (1 + δ / 3) ^ 2 * ‖v‖ ^ 2 by ring]
  have hB_le_Λ : minEigenvalue B hB ≤ (1 + δ) ^ 2 * minEigenvalue Λ hΛ := by
    have hstep1 : minEigenvalue B hB ≤ (1 + δ / 3) ^ 2 * minEigenvalue Λ hΛ := by
      calc
        minEigenvalue B hB ≤ minEigenvalue B hB * ((1 + δ / 3) ^ 2 * ‖v‖ ^ 2) := by
          nlinarith [minEigenvalue_pos B hB]
        _ = (1 + δ / 3) ^ 2 * (minEigenvalue B hB * ‖v‖ ^ 2) := by ring
        _ ≤ (1 + δ / 3) ^ 2 * ⟪v, B.toEuclideanLin v⟫ :=
          mul_le_mul_of_nonneg_left hrayleigh (sq_nonneg _)
        _ = (1 + δ / 3) ^ 2 * minEigenvalue Λ hΛ := by rw [hquad, hi₁]
    exact hstep1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) (by linarith) 2) (minEigenvalue_pos Λ hΛ).le)
  rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
  linarith [hweyl, hB_le_Λ]

/-- Condition-number stability under approximate diagonalization: for positive-definite `A`,
`0 < δ`, `δ * condNumber A hA < 1`, and `IsApproxDiag A δ s Q` with `Λ = diag(s^2)`,
`condNumber Λ hΛ ≤ (1 + δ) ^ 5 * (condNumber A hA / (1 - δ * condNumber A hA))`. -/
theorem approxDiag_condNumber_le {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_cond : δ * condNumber A hA < 1)
    {s : Fin n → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} (happrox : IsApproxDiag A δ s Q) :
    let Λ := Matrix.diagonal (fun i ↦ (s i) ^ 2)
    let hΛ : Λ.PosDef := Matrix.PosDef.diagonal (fun i ↦ sq_pos_of_pos (happrox.s_pos i))
    condNumber Λ hΛ ≤ (1 + δ) ^ 5 * (condNumber A hA / (1 - δ * condNumber A hA)) := by
  dsimp only
  set Λ := Matrix.diagonal (fun i ↦ (s i) ^ 2)
  have hΛ : Λ.PosDef := Matrix.PosDef.diagonal (fun i ↦ sq_pos_of_pos (happrox.s_pos i))
  have hmax := approxDiag_maxEigenvalue_le hA hδ_pos hδ_cond happrox
  have hmin := approxDiag_minEigenvalue_ge hA hδ_pos hδ_cond happrox
  have hA_min_pos : 0 < minEigenvalue A hA := minEigenvalue_pos A hA
  have hA_max_pos : 0 < maxEigenvalue A hA := maxEigenvalue_pos A hA
  have h1m_pos : 0 < 1 - δ * condNumber A hA := sub_pos.mpr hδ_cond
  have hlow_pos : 0 < ((1 - δ * condNumber A hA) * minEigenvalue A hA) / (1 + δ) ^ 2 :=
    div_pos (mul_pos h1m_pos hA_min_pos) (sq_pos_of_pos (by linarith))
  rw [condNumber_def]
  calc
    maxEigenvalue Λ hΛ / minEigenvalue Λ hΛ
        ≤ ((1 + δ) ^ 3 * maxEigenvalue A hA) /
            (((1 - δ * condNumber A hA) * minEigenvalue A hA) / (1 + δ) ^ 2) :=
          div_le_div₀ (mul_nonneg (pow_nonneg (by linarith) 3) hA_max_pos.le) hmax hlow_pos hmin
    _ = (1 + δ) ^ 5 * (condNumber A hA / (1 - δ * condNumber A hA)) := by
          rw [condNumber_def]
          field_simp [hA_min_pos.ne', h1m_pos.ne', (by linarith : (1 + δ) ≠ 0)]

/-- Combined eigenvalue and condition-number stability bounds under approximate diagonalization. -/
theorem approxDiag_eigenvalue_and_condNumber_bounds {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_cond : δ * condNumber A hA < 1) {s : Fin n → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (happrox : IsApproxDiag A δ s Q) :
    let Λ := Matrix.diagonal (fun i ↦ (s i) ^ 2)
    let hΛ : Λ.PosDef := Matrix.PosDef.diagonal (fun i ↦ sq_pos_of_pos (happrox.s_pos i))
    maxEigenvalue Λ hΛ ≤ (1 + δ) ^ 3 * maxEigenvalue A hA ∧
      ((1 - δ * condNumber A hA) * minEigenvalue A hA) / (1 + δ) ^ 2 ≤ minEigenvalue Λ hΛ ∧
      condNumber Λ hΛ ≤ (1 + δ) ^ 5 * (condNumber A hA / (1 - δ * condNumber A hA)) :=
  ⟨approxDiag_maxEigenvalue_le hA hδ_pos hδ_cond happrox,
    approxDiag_minEigenvalue_ge hA hδ_pos hδ_cond happrox,
    approxDiag_condNumber_le hA hδ_pos hδ_cond happrox⟩

private lemma det_eq_prod_eigenvalues₀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    M.det = ∏ k : Fin (Fintype.card (Fin n)), hM.eigenvalues₀ k := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  rw [hM.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← Equiv.prod_comp e hM.eigenvalues]
  exact Finset.prod_congr rfl fun k _ ↦ hM.eigenvalues_apply_equivOfCardEq k

/-- Weyl-based determinant upper perturbation bound: if `A` and `B` are positive definite, `0 ≤ δ`,
and `‖A - B‖ ≤ δ * ‖A‖`, then `B.det ≤ (1 + δ * condNumber A hA) ^ n * A.det`. -/
theorem det_le_pow_mul_det_of_norm_sub_le {n : ℕ} [NeZero n]
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef) {δ : ℝ} (hδ : 0 ≤ δ)
    (hres : ‖A - B‖ ≤ δ * ‖A‖) :
    B.det ≤ (1 + δ * condNumber A hA) ^ n * A.det := by
  rw [det_eq_prod_eigenvalues₀ hA.isHermitian, det_eq_prod_eigenvalues₀ hB.isHermitian]
  have hcard : (1 + δ * condNumber A hA) ^ n =
      ∏ _ : Fin (Fintype.card (Fin n)), (1 + δ * condNumber A hA) := by
    simp [Fintype.card_fin]
  rw [hcard, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
  · exact (minEigenvalue_pos B hB).le.trans (minEigenvalue_le_eigenvalues₀ B hB k)
  · have hw := (abs_le.mp (hA.isHermitian.abs_eigenvalues₀_sub_le_norm hB.isHermitian k)).1
    have hnormA : ‖A‖ = condNumber A hA * minEigenvalue A hA := by
      rw [← maxEigenvalue_eq_norm A hA, condNumber_def,
        div_mul_cancel₀ _ (minEigenvalue_pos A hA).ne']
    have hmin_le : minEigenvalue A hA ≤ hA.isHermitian.eigenvalues₀ k :=
      minEigenvalue_le_eigenvalues₀ A hA k
    have hprod_le : δ * ‖A‖ ≤ δ * condNumber A hA * hA.isHermitian.eigenvalues₀ k := by
      rw [hnormA, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hmin_le (mul_nonneg hδ (condNumber_pos A hA).le)
    rw [add_mul, one_mul]
    linarith [hres]

/-- For strictly positive entries `s i > 0`, `‖Matrix.diagonal s‖ ^ 2` equals
`‖Matrix.diagonal (fun i ↦ (s i) ^ 2)‖` in Euclidean operator norm. -/
theorem norm_diagonal_sq_eq {n : ℕ} [NeZero n] {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) :
    ‖Matrix.diagonal s‖ ^ 2 = ‖Matrix.diagonal (fun i ↦ (s i) ^ 2)‖ := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  have h1 : ‖Matrix.diagonal s‖ = s i₀ := by
    rw [Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (hs i₀).le).mpr fun j ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_pos (hs j)]; exact hi₀ j (Finset.mem_univ j)
    · have hle := norm_le_pi_norm s i₀
      rwa [Real.norm_eq_abs, abs_of_pos (hs i₀)] at hle
  have h2 : ‖Matrix.diagonal (fun i ↦ (s i) ^ 2)‖ = (s i₀) ^ 2 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun j ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos (hs j))]
      exact pow_le_pow_left₀ (hs j).le (hi₀ j (Finset.mem_univ j)) 2
    · have hle := norm_le_pi_norm (fun i ↦ (s i) ^ 2) i₀
      rwa [Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos (hs i₀))] at hle
  rw [h1, h2]

/-- Quantitative specialization of `approxDiag_condNumber_le` and `approxDiag_minEigenvalue_ge` for
`δ * condNumber A hA ≤ 1 / 10`: `condNumber Λ hΛ ≤ 2 * condNumber A hA` and
`(minEigenvalue Λ hΛ)⁻¹ ≤ 2 / minEigenvalue A hA`. -/
theorem condNumber_diag_le_two_mul {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_κ : δ * condNumber A hA ≤ 1 / 10)
    {s : Fin n → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} (happrox : IsApproxDiag A δ s Q) :
    let Λ := Matrix.diagonal (fun i ↦ (s i) ^ 2)
    let hΛ : Λ.PosDef := Matrix.PosDef.diagonal (fun i ↦ sq_pos_of_pos (happrox.s_pos i))
    condNumber Λ hΛ ≤ 2 * condNumber A hA ∧
      (minEigenvalue Λ hΛ)⁻¹ ≤ 2 / minEigenvalue A hA := by
  dsimp only
  have hκA_ge : 1 ≤ condNumber A hA := one_le_condNumber A hA
  have hδ_le : δ ≤ 1 / 10 := by nlinarith
  set Λ := Matrix.diagonal (fun i ↦ (s i) ^ 2)
  have hΛ : Λ.PosDef := Matrix.PosDef.diagonal (fun i ↦ sq_pos_of_pos (happrox.s_pos i))
  constructor
  · have hc := approxDiag_condNumber_le hA hδ_pos (by linarith) happrox
    have hpow : (1 + δ) ^ 5 ≤ (11 / 10 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
    have hdiv : condNumber A hA / (1 - δ * condNumber A hA) ≤ condNumber A hA / (9 / 10) :=
      div_le_div_of_nonneg_left (condNumber_pos A hA).le (by norm_num) (by linarith)
    calc
      condNumber Λ hΛ ≤ (1 + δ) ^ 5 * (condNumber A hA / (1 - δ * condNumber A hA)) := hc
      _ ≤ (11 / 10 : ℝ) ^ 5 * (condNumber A hA / (9 / 10)) :=
        mul_le_mul hpow hdiv (div_nonneg (condNumber_pos A hA).le (by linarith)) (by positivity)
      _ ≤ 2 * condNumber A hA := by linarith [condNumber_pos A hA]
  · have hm := approxDiag_minEigenvalue_ge hA hδ_pos (by linarith) happrox
    have hA_min_pos : 0 < minEigenvalue A hA := minEigenvalue_pos A hA
    have hlow_pos : 0 < ((1 - δ * condNumber A hA) * minEigenvalue A hA) / (1 + δ) ^ 2 :=
      div_pos (mul_pos (by linarith) hA_min_pos) (sq_pos_of_pos (by linarith))
    have hinv_le := inv_anti₀ hlow_pos hm
    rw [inv_div] at hinv_le
    calc
      (minEigenvalue Λ hΛ)⁻¹
          ≤ (1 + δ) ^ 2 / ((1 - δ * condNumber A hA) * minEigenvalue A hA) := hinv_le
      _ ≤ (11 / 10 : ℝ) ^ 2 / ((9 / 10) * minEigenvalue A hA) := by
        refine div_le_div₀ (by positivity)
          (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith) hA_min_pos.le)
      _ ≤ 2 / minEigenvalue A hA := by
        rw [div_le_div_iff₀ (by positivity) hA_min_pos]
        linarith

end ApproxDiagStability

end Papers.arxiv_2503_11099
