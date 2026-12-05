module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhrajyoty Roy, Abhik Ghosh, Ayanendranath
   Basu, "Robust Rank Estimation for Noisy Matrices", arXiv:2510.19583 (v1),
   https://arxiv.org/abs/2510.19583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Core Definitions and Gaussian DPD Integrals for DICMR

This module establishes the shared matrix decomposition carriers, density power divergence (DPD)
objectives, Divergence Information Criterion for Matrix Rank (DICMR), and exact power-weighted
standard normal integrals from Sections 1 and 3 of Subhrajyoty Roy, Abhik Ghosh, and Ayanendranath
Basu, *"Robust Rank Estimation for Noisy Matrices"*, arXiv:2510.19583v1, under standard Lean axioms.

All singular value factorizations are represented via the canonical `Matrix.CompactSVD` carrier,
Frobenius norms via `Matrix.Norms.Frobenius`, and standard Gaussian densities via
`ProbabilityTheory.gaussianPDFReal 0 1`.

## Main declarations

* `Papers.«arxiv-2510.19583».lsnMatrix`: low-rank plus sparse plus scaled dense noise matrix
  decomposition
  $\mathbf{X} = \mathbf{L} + \mathbf{S} + \frac{\sigma}{\sqrt{\max(n, p)}} \mathbf{N}$.
* `Papers.«arxiv-2510.19583».NoisyCompactSVD`: rank-$r$ singular value factorization extending
  `Matrix.CompactSVD n p r` with noise scale parameter $\sigma$, together with rank bound
  `NoisyCompactSVD.rank_eval_le`.
* `Papers.«arxiv-2510.19583».frobenius_norm_sq_eq_sum_sq`: identity relating the canonical squared
  Frobenius norm `‖A‖ ^ 2` to the entrywise sum of squares $\sum_{i,j} A_{ij}^2$.
* `Papers.«arxiv-2510.19583».densityPowerIntegral`, `Papers.«arxiv-2510.19583».dpdVTerm`,
  `Papers.«arxiv-2510.19583».dpdObjective`, `Papers.«arxiv-2510.19583».dpdPopulationObjective`, and
  `Papers.«arxiv-2510.19583».dpdObjectiveZero`: empirical, population, and limiting ($\alpha \to 0$)
  density power divergence objectives for rank-$r$ matrix approximation.
* `Papers.«arxiv-2510.19583».bhhj_integrand_nonneg`: pointwise Basu–Harris–Hjort–Jones convexity
  inequality ensuring non-negativity of the population DPD divergence above the true model value.
* `Papers.«arxiv-2510.19583».dpdPenaltyConst`, `Papers.«arxiv-2510.19583».dicmrPenalty`,
  `Papers.«arxiv-2510.19583».dicmr`, and `Papers.«arxiv-2510.19583».dicmrNormal`: the penalty
  integral $C_\alpha^f$, general DICMR criterion, and closed-form Gaussian DICMR criterion.
* `Papers.«arxiv-2510.19583».integral_gaussianPDFReal_rpow`,
  `Papers.«arxiv-2510.19583».integral_sq_mul_gaussianPDFReal_rpow`,
  `Papers.«arxiv-2510.19583».integral_pow_four_mul_gaussianPDFReal_rpow`,
  `Papers.«arxiv-2510.19583».dpdPenaltyConst_gaussianPDFReal`,
  `Papers.«arxiv-2510.19583».dpdPenaltyConst_two_mul_div_gaussianPDFReal`, and
  `Papers.«arxiv-2510.19583».dicmr_gaussianPDFReal_eq_dicmrNormal`: exact power-weighted Gaussian
  integrals and specialization of `dicmr` to `dicmrNormal` for `gaussianPDFReal 0 1`.

## Source correspondence

* Section 1 (`\label{sec:rank-intro}`), Eq. (1) (`\label{eqn:rank-lsn-decomp}`) $\leftrightarrow$
  `lsnMatrix`, `NoisyCompactSVD`, `NoisyCompactSVD.rank_eval_le`.
* Section 3 (`\label{sec:rank-dicmr}`), Eqs. (7), (8), (11), (13), (14), (15)
  (`\label{eqn:rank-dpd-objective}`, `\label{eqn:rank-H-function-zero}`,
  `\label{eqn:rank-Q-function}`, `\label{eqn:rank-Cf-defn}`, `\label{eqn:rank-dicmr}`,
  `\label{eqn:rank-dicmr-normal}`) and line 207 $\leftrightarrow$ `densityPowerIntegral`,
  `dpdVTerm`, `dpdObjective`, `dpdPopulationObjective`, `dpdObjectiveZero`, `dpdPenaltyConst`,
  `dpdPenaltyConst_gaussianPDFReal`, `dpdPenaltyConst_two_mul_div_gaussianPDFReal`,
  `dicmrPenalty`, `dicmr`, `dicmrNormal`, `dicmr_gaussianPDFReal_eq_dicmrNormal`.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius NNReal Topology
open MeasureTheory ProbabilityTheory Real Set Filter

namespace Papers.arxiv_2510_19583

/-! ## Section 1: LSN Matrix Decomposition and Rank-$r$ Compact SVD Parameterization -/

/-- The low-rank plus sparse plus scaled dense noise (LSN) matrix decomposition
$\mathbf{X} = \mathbf{L} + \mathbf{S} + \frac{\sigma}{\sqrt{\max(n, p)}} \mathbf{N}$ for an
$n \times p$ data matrix. -/
noncomputable def lsnMatrix {n p : ℕ} (L S N : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  L + S + (σ / Real.sqrt (max n p : ℝ)) • N

/-- Definitional unfolding of `lsnMatrix`. -/
theorem lsnMatrix_def {n p : ℕ} (L S N : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ) :
    lsnMatrix L S N σ = L + S + (σ / Real.sqrt (max n p : ℝ)) • N := by
  rfl

/-- Entrywise evaluation of `lsnMatrix`. -/
@[simp]
theorem lsnMatrix_apply {n p : ℕ} (L S N : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ)
    (i : Fin n) (j : Fin p) :
    lsnMatrix L S N σ i j = L i j + S i j + (σ / Real.sqrt (max n p : ℝ)) * N i j := by
  simp [lsnMatrix]

/-- When the noise scale $\sigma = 0$, the LSN decomposition reduces to
$\mathbf{L} + \mathbf{S}$. -/
@[simp]
theorem lsnMatrix_zero_noise {n p : ℕ} (L S N : Matrix (Fin n) (Fin p) ℝ) :
    lsnMatrix L S N 0 = L + S := by
  simp [lsnMatrix]

/-- When the sparse matrix $\mathbf{S} = 0$, the LSN decomposition reduces to
$\mathbf{L} + \frac{\sigma}{\sqrt{\max(n, p)}} \mathbf{N}$. -/
@[simp]
theorem lsnMatrix_zero_sparse {n p : ℕ} (L N : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ) :
    lsnMatrix L 0 N σ = L + (σ / Real.sqrt (max n p : ℝ)) • N := by
  simp [lsnMatrix]

/-- Rank-$r$ singular value factorization $\boldsymbol{\theta} = (\mathbf{U}, \boldsymbol{\lambda},
\mathbf{V}, \sigma)$ extending `Matrix.CompactSVD n p r` with a noise scale parameter $\sigma$. -/
@[ext]
structure NoisyCompactSVD (n p r : ℕ) extends Matrix.CompactSVD n p r where
  /-- The noise standard deviation parameter $\sigma$. -/
  sigma : ℝ

namespace NoisyCompactSVD

variable {n p r : ℕ}

/-- For rank $r = 0$, the reconstructed low-rank matrix `θ.eval` is the zero matrix. -/
@[simp]
theorem eval_zero (θ : NoisyCompactSVD n p 0) :
    θ.eval = 0 := by
  ext i j
  simp [Matrix.CompactSVD.eval_apply]

/-- For rank $r = 1$, the $(i, j)$ entry of the reconstructed matrix `θ.eval` is
$\lambda_1 u_{1i} v_{1j}$. -/
theorem eval_one_apply (θ : NoisyCompactSVD n p 1) (i : Fin n) (j : Fin p) :
    θ.eval i j = θ.s 0 * θ.U i 0 * θ.V j 0 := by
  rw [Matrix.CompactSVD.eval_apply, Fin.sum_univ_one]
  ring

/-- The matrix rank of the reconstructed rank-$r$ matrix `θ.eval` is at most $r$. -/
theorem rank_eval_le (θ : NoisyCompactSVD n p r) :
    θ.eval.rank ≤ r := by
  rw [Matrix.CompactSVD.eval_def]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

end NoisyCompactSVD

/-! ## Canonical Frobenius Norm Identities -/

/-- The squared Frobenius norm `‖A‖ ^ 2` equals the sum of squared entries
$\sum_{i=1}^n \sum_{j=1}^p A_{ij}^2$. -/
theorem frobenius_norm_sq_eq_sum_sq {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin p, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin p, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
  have hexp : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
  rw [hexp, Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- The squared Frobenius norm equals $\mathrm{Tr}(\mathbf{A}^{\mathsf{T}} \mathbf{A})$. -/
theorem frobenius_norm_sq_eq_trace_transpose_mul {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    ‖A‖ ^ 2 = (A.transpose * A).trace := by
  rw [frobenius_norm_sq_eq_sum_sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

/-! ## Section 3: Density Power Divergence Objectives and DICMR -/

/-- The model density power integral $\int_{\mathbb{R}} f(|x|)^{1+\alpha}\,dx$. -/
noncomputable def densityPowerIntegral (f : ℝ → ℝ) (α : ℝ) : ℝ :=
  ∫ x : ℝ, (f |x|) ^ (1 + α)

/-- Definitional unfolding of `densityPowerIntegral`. -/
theorem densityPowerIntegral_def (f : ℝ → ℝ) (α : ℝ) :
    densityPowerIntegral f α = ∫ x : ℝ, (f |x|) ^ (1 + α) := by
  rfl

/-- The $(i, j)$ entrywise density power divergence $V$-term
$V_{ij,\alpha}(\boldsymbol{\theta}; x) = \sigma^{-\alpha}\left[\int f^{1+\alpha} -
\left(1 + \frac{1}{\alpha}\right)
f^\alpha\left(\left|\frac{x - \sum_{k=1}^r \lambda_k u_{ki} v_{kj}}{\sigma}\right|\right)
\right]$. -/
noncomputable def dpdVTerm {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p r) (i : Fin n) (j : Fin p) (x : ℝ) : ℝ :=
  θ.sigma ^ (-α) *
    (densityPowerIntegral f α -
      (1 + 1 / α) * (f (|(x - θ.eval i j) / θ.sigma|)) ^ α)

/-- Definitional unfolding of `dpdVTerm`. -/
theorem dpdVTerm_def {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p r) (i : Fin n) (j : Fin p) (x : ℝ) :
    dpdVTerm f α θ i j x =
      θ.sigma ^ (-α) *
        (densityPowerIntegral f α -
          (1 + 1 / α) * (f (|(x - θ.eval i j) / θ.sigma|)) ^ α) := by
  rfl

/-- The empirical density power divergence objective function
$H_\alpha^{(r)}(\boldsymbol{\theta}; \mathbf{X}) =
\frac{1}{np} \sum_{i=1}^n \sum_{j=1}^p V_{ij,\alpha}(\boldsymbol{\theta}; X_{ij})$. -/
noncomputable def dpdObjective {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (1 / ((n : ℝ) * (p : ℝ))) * ∑ i : Fin n, ∑ j : Fin p, dpdVTerm f α θ i j (X i j)

/-- Definitional unfolding of `dpdObjective`. -/
theorem dpdObjective_def {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ) :
    dpdObjective f α θ X =
      (1 / ((n : ℝ) * (p : ℝ))) * ∑ i : Fin n, ∑ j : Fin p, dpdVTerm f α θ i j (X i j) := by
  rfl

/-- Algebraic expansion of `dpdObjective` factoring out $\sigma^{-\alpha} \int f^{1+\alpha}$ for
$n \ne 0$ and $p \ne 0$. -/
theorem dpdObjective_eq_sub_avg {n p r : ℕ} (hn : n ≠ 0) (hp : p ≠ 0) (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ) :
    dpdObjective f α θ X =
      θ.sigma ^ (-α) * densityPowerIntegral f α -
        (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) *
          ∑ i : Fin n, ∑ j : Fin p,
            θ.sigma ^ (-α) * (f (|(X i j - θ.eval i j) / θ.sigma|)) ^ α := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hp' : (n : ℝ) * (p : ℝ) ≠ 0 := mul_ne_zero hn' (Nat.cast_ne_zero.mpr hp)
  unfold dpdObjective dpdVTerm
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hmul :
      ∑ x : Fin n, ∑ x_1 : Fin p,
          θ.sigma ^ (-α) * ((1 + 1 / α) * f (|(X x x_1 - θ.eval x x_1) / θ.sigma|) ^ α) =
        (1 + 1 / α) * ∑ x : Fin n, ∑ x_1 : Fin p,
          θ.sigma ^ (-α) * f (|(X x x_1 - θ.eval x x_1) / θ.sigma|) ^ α := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hmul]
  field_simp

/-- The population density power divergence objective function
$Q_\alpha^{(r)}(\boldsymbol{\theta}) =
\frac{1}{np} \sum_{i=1}^n \sum_{j=1}^p \int_{\mathbb{R}} V_{ij,\alpha}^{(r)}(\boldsymbol{\theta}; x)
g_{ij}(x)\,dx$. -/
noncomputable def dpdPopulationObjective {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p r) (g : Fin n → Fin p → ℝ → ℝ) : ℝ :=
  (1 / ((n : ℝ) * (p : ℝ))) *
    ∑ i : Fin n, ∑ j : Fin p, ∫ x : ℝ, dpdVTerm f α θ i j x * g i j x

/-- Definitional unfolding of `dpdPopulationObjective`. -/
theorem dpdPopulationObjective_def {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p r) (g : Fin n → Fin p → ℝ → ℝ) :
    dpdPopulationObjective f α θ g =
      (1 / ((n : ℝ) * (p : ℝ))) *
        ∑ i : Fin n, ∑ j : Fin p, ∫ x : ℝ, dpdVTerm f α θ i j x * g i j x := by
  rfl

/-- Pointwise Basu–Harris–Hjort–Jones convexity inequality: for $u, v \ge 0$ and $\alpha > 0$,
$u^{1+\alpha} - \left(1 + \frac{1}{\alpha}\right) v u^\alpha + \frac{1}{\alpha} v^{1+\alpha}
\ge 0$. -/
theorem bhhj_integrand_nonneg {α u v : ℝ} (hα : 0 < α) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ u ^ (1 + α) - (1 + 1 / α) * v * u ^ α + (1 / α) * v ^ (1 + α) := by
  have h1a : 0 < 1 + α := by linarith
  have hw1 : 0 ≤ α / (1 + α) := div_nonneg hα.le h1a.le
  have hw2 : 0 ≤ 1 / (1 + α) := div_nonneg zero_le_one h1a.le
  have hw_sum : α / (1 + α) + 1 / (1 + α) = 1 := by field_simp; ring
  have ha : 0 ≤ u ^ (1 + α) := Real.rpow_nonneg hu _
  have hb : 0 ≤ v ^ (1 + α) := Real.rpow_nonneg hv _
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha hb hw_sum
  rw [← Real.rpow_mul hu, ← Real.rpow_mul hv] at hgm
  have hexp1 : (1 + α) * (α / (1 + α)) = α := by field_simp
  have hexp2 : (1 + α) * (1 / (1 + α)) = 1 := by field_simp
  rw [hexp1, hexp2, Real.rpow_one] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm (div_nonneg h1a.le hα.le)
  have hcoef1 : (1 + α) / α * (u ^ α * v) = (1 + 1 / α) * v * u ^ α := by
    field_simp
    ring
  have hcoef2 :
      (1 + α) / α * (α / (1 + α) * u ^ (1 + α) + 1 / (1 + α) * v ^ (1 + α)) =
        u ^ (1 + α) + (1 / α) * v ^ (1 + α) := by
    have h1a0 : 1 + α ≠ 0 := h1a.ne'
    have hα0 : α ≠ 0 := hα.ne'
    field_simp
  rw [hcoef1, hcoef2] at hmul
  linarith

/-- The limiting Gaussian DPD objective
$H_0^{(r),\phi}(\boldsymbol{\theta}; \mathbf{X}) = (2\sigma^2)^{-1} \frac{1}{np}
\sum_{i=1}^n \sum_{j=1}^p \left(X_{ij} - \sum_{k=1}^r \lambda_k u_{ki} v_{kj}\right)^2$. -/
noncomputable def dpdObjectiveZero {n p r : ℕ}
    (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (2 * θ.sigma ^ 2)⁻¹ * (1 / ((n : ℝ) * (p : ℝ))) *
    ∑ i : Fin n, ∑ j : Fin p, (X i j - θ.eval i j) ^ 2

/-- Definitional unfolding of `dpdObjectiveZero`. -/
theorem dpdObjectiveZero_def {n p r : ℕ}
    (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ) :
    dpdObjectiveZero θ X =
      (2 * θ.sigma ^ 2)⁻¹ * (1 / ((n : ℝ) * (p : ℝ))) *
        ∑ i : Fin n, ∑ j : Fin p, (X i j - θ.eval i j) ^ 2 := by
  rfl

/-- The limiting Gaussian objective `dpdObjectiveZero` equals $(2\sigma^2 np)^{-1}$ times the
squared Frobenius norm `‖X - θ.eval‖ ^ 2`. -/
theorem dpdObjectiveZero_eq_frobenius_norm_sq {n p r : ℕ}
    (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ) :
    dpdObjectiveZero θ X =
      (2 * θ.sigma ^ 2)⁻¹ * (1 / ((n : ℝ) * (p : ℝ))) * ‖X - θ.eval‖ ^ 2 := by
  rw [dpdObjectiveZero_def, frobenius_norm_sq_eq_sum_sq]
  rfl

/-- The model penalty integral
$C_\alpha^f = \int_{\mathbb{R}} (f'(|x|))^2 f(|x|)^{\alpha-1}\,dx$. -/
noncomputable def dpdPenaltyConst (f : ℝ → ℝ) (α : ℝ) : ℝ :=
  ∫ x : ℝ, (deriv f |x|) ^ 2 * (f |x|) ^ (α - 1)

/-- Definitional unfolding of `dpdPenaltyConst`. -/
theorem dpdPenaltyConst_def (f : ℝ → ℝ) (α : ℝ) :
    dpdPenaltyConst f α = ∫ x : ℝ, (deriv f |x|) ^ 2 * (f |x|) ^ (α - 1) := by
  rfl

/-- The DICMR penalty term
$\frac{r(n+p)}{2np} \sigma^{-\alpha} \frac{C_{2\alpha}^f}{C_\alpha^f}$. -/
noncomputable def dicmrPenalty (f : ℝ → ℝ) (α : ℝ) (n p r : ℕ) (σ : ℝ) : ℝ :=
  ((r : ℝ) * ((n : ℝ) + (p : ℝ)) / (2 * (n : ℝ) * (p : ℝ))) *
    σ ^ (-α) * (dpdPenaltyConst f (2 * α) / dpdPenaltyConst f α)

/-- Definitional unfolding of `dicmrPenalty`. -/
theorem dicmrPenalty_def (f : ℝ → ℝ) (α : ℝ) (n p r : ℕ) (σ : ℝ) :
    dicmrPenalty f α n p r σ =
      ((r : ℝ) * ((n : ℝ) + (p : ℝ)) / (2 * (n : ℝ) * (p : ℝ))) *
        σ ^ (-α) * (dpdPenaltyConst f (2 * α) / dpdPenaltyConst f α) := by
  rfl

/-- For rank $r = 0$, the DICMR penalty vanishes. -/
@[simp]
theorem dicmrPenalty_zero (f : ℝ → ℝ) (α : ℝ) (n p : ℕ) (σ : ℝ) :
    dicmrPenalty f α n p 0 σ = 0 := by
  simp [dicmrPenalty]

/-- The Divergence Information Criterion for Matrix Rank (DICMR):
$\mathrm{DICMR}_\alpha(r) = H_\alpha^{(r)}(\widehat{\boldsymbol{\theta}}_\alpha^{(r)}, \mathbf{X})
+ \frac{r(n+p)}{2np} (\widehat{\sigma}_\alpha^{(r)})^{-\alpha} \frac{C_{2\alpha}^f}{C_\alpha^f}$. -/
noncomputable def dicmr {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  dpdObjective f α θ X + dicmrPenalty f α n p r θ.sigma

/-- Definitional unfolding of `dicmr`. -/
theorem dicmr_def {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ) :
    dicmr f α θ X = dpdObjective f α θ X + dicmrPenalty f α n p r θ.sigma := by
  rfl

/-- For rank $r = 0$, $\mathrm{DICMR}_\alpha(0)$ equals the unpenalized DPD objective
$H_\alpha^{(0)}(\widehat{\boldsymbol{\theta}}_\alpha^{(0)}, \mathbf{X})$. -/
@[simp]
theorem dicmr_zero_rank {n p : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p 0) (X : Matrix (Fin n) (Fin p) ℝ) :
    dicmr f α θ X = dpdObjective f α θ X := by
  simp [dicmr]

/-- The closed-form Gaussian Divergence Information Criterion for Matrix Rank
$\mathrm{DICMR}_\alpha^\phi(r) =
H_\alpha^{(r),\phi}(\widehat{\boldsymbol{\theta}}_\alpha^{(r)}, \mathbf{X}) +
\frac{r(n+p)}{2np} (2\pi)^{-\alpha/2} (\widehat{\sigma}_\alpha^{(r)})^{-\alpha}
\left(\frac{1+\alpha}{1+2\alpha}\right)^{3/2}$. -/
noncomputable def dicmrNormal {n p r : ℕ} (α : ℝ)
    (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  dpdObjective (gaussianPDFReal 0 1) α θ X +
    ((r : ℝ) * ((n : ℝ) + (p : ℝ)) / (2 * (n : ℝ) * (p : ℝ))) *
      (2 * Real.pi) ^ (-α / 2) * θ.sigma ^ (-α) *
      ((1 + α) / (1 + 2 * α)) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `dicmrNormal`. -/
theorem dicmrNormal_def {n p r : ℕ} (α : ℝ)
    (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ) :
    dicmrNormal α θ X =
      dpdObjective (gaussianPDFReal 0 1) α θ X +
        ((r : ℝ) * ((n : ℝ) + (p : ℝ)) / (2 * (n : ℝ) * (p : ℝ))) *
          (2 * Real.pi) ^ (-α / 2) * θ.sigma ^ (-α) *
          ((1 + α) / (1 + 2 * α)) ^ ((3 : ℝ) / 2) := by
  rfl

/-! ## Standard Normal Density (`gaussianPDFReal 0 1`) Properties and Power Integrals -/

/-- Explicit exponential form of the standard normal density `gaussianPDFReal 0 1`. -/
theorem gaussianPDFReal_zero_one_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  have h2pi : 0 ≤ 2 * Real.pi := (mul_pos two_pos Real.pi_pos).le
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi]
  congr 2
  ring

/-- The standard normal density is strictly positive everywhere. -/
theorem gaussianPDFReal_zero_one_pos (x : ℝ) : 0 < gaussianPDFReal 0 1 x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

/-- The standard normal density is symmetric about zero. -/
@[simp]
theorem gaussianPDFReal_zero_one_neg (x : ℝ) :
    gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
  simp [gaussianPDFReal_zero_one_eq]

/-- The standard normal density is invariant under taking absolute values. -/
@[simp]
theorem gaussianPDFReal_zero_one_abs (x : ℝ) :
    gaussianPDFReal 0 1 |x| = gaussianPDFReal 0 1 x := by
  simp [gaussianPDFReal_zero_one_eq]

/-- Value of the standard normal density at the origin. -/
@[simp]
theorem gaussianPDFReal_zero_one_zero :
    gaussianPDFReal 0 1 0 = (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
  simp [gaussianPDFReal_zero_one_eq]

/-- The standard normal density attains its global maximum $(2\pi)^{-1/2}$ at $x = 0$. -/
theorem gaussianPDFReal_zero_one_le_zero (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ gaussianPDFReal 0 1 0 := by
  rw [gaussianPDFReal_zero_one_zero, gaussianPDFReal_zero_one_eq]
  refine mul_le_of_le_one_right (Real.rpow_nonneg (mul_pos two_pos Real.pi_pos).le _) ?_
  rw [Real.exp_le_one_iff]
  have hsq : 0 ≤ x ^ 2 := sq_nonneg x
  linarith

/-- Derivative of `gaussianPDFReal 0 1` at $x \in \mathbb{R}$ is $-x \phi(x)$. -/
theorem hasDerivAt_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have hfun : gaussianPDFReal 0 1 =
      fun y : ℝ ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-y ^ 2 / 2) :=
    funext gaussianPDFReal_zero_one_eq
  rw [hfun]
  have hquad : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const (2 : ℝ)) using 1
    push_cast
    ring
  convert (hquad.exp.const_mul ((2 * Real.pi) ^ (-(1 : ℝ) / 2))) using 1
  ring

/-- `deriv (gaussianPDFReal 0 1) x = -x * gaussianPDFReal 0 1 x`. -/
@[simp]
theorem deriv_gaussianPDFReal_zero_one (x : ℝ) :
    deriv (gaussianPDFReal 0 1) x = -x * gaussianPDFReal 0 1 x :=
  (hasDerivAt_gaussianPDFReal_zero_one x).deriv

private lemma gaussianPDFReal_rpow_eq {α : ℝ} (x : ℝ) :
    (gaussianPDFReal 0 1 x) ^ (1 + α) =
      (2 * Real.pi) ^ (-(1 + α) / 2) * Real.exp (-((1 + α) / 2) * x ^ 2) := by
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  rw [gaussianPDFReal_zero_one_eq,
    Real.mul_rpow (Real.rpow_nonneg h2pi.le _) (Real.exp_pos _).le,
    ← Real.rpow_mul h2pi.le, ← Real.exp_mul]
  congr 1 <;> congr 1 <;> ring

private lemma integral_even_pow_mul_exp_neg_mul_sq (m : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, x ^ (2 * m) * Real.exp (-b * x ^ 2)) =
      b ^ (-((2 * (m : ℝ) + 1) / 2)) * Real.Gamma ((2 * (m : ℝ) + 1) / 2) := by
  have hq : (-1 : ℝ) < (2 * m : ℕ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg (2 * m))
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  calc
    (∫ x : ℝ, x ^ (2 * m) * Real.exp (-b * x ^ 2))
        = ∫ x : ℝ, (fun y : ℝ ↦ y ^ ((2 * m : ℕ) : ℝ) * Real.exp (-b * y ^ 2)) |x| := by
      congr with x
      simp only [Real.rpow_natCast, sq_abs, pow_mul]
    _ = 2 * ∫ x : ℝ in Ioi 0, x ^ ((2 * m : ℕ) : ℝ) * Real.exp (-b * x ^ 2) :=
      integral_comp_abs (f := fun y : ℝ ↦ y ^ ((2 * m : ℕ) : ℝ) * Real.exp (-b * y ^ 2))
    _ = 2 * (b ^ (-(((2 * m : ℕ) : ℝ) + 1) / 2) * (1 / 2) *
          Real.Gamma ((((2 * m : ℕ) : ℝ) + 1) / 2)) := by
      congr 1
      rw [← integral_rpow_mul_exp_neg_mul_rpow two_pos hq hb]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [Real.rpow_two]
    _ = b ^ (-((2 * (m : ℝ) + 1) / 2)) * Real.Gamma ((2 * (m : ℝ) + 1) / 2) := by
      rw [hcast, neg_div]
      ring

private lemma two_pi_rpow_mul_half_rpow {α : ℝ} (hα : -1 < α) (m : ℝ) :
    (2 * Real.pi) ^ (-(1 + α) / 2) *
        (((1 + α) / 2) ^ (-(m + 1 / 2)) * ((2 : ℝ) ^ (-m) * Real.sqrt Real.pi)) =
      (2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(m + 1 / 2)) := by
  have h1a : 0 < 1 + α := by linarith
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hdiv :
      ((1 + α) / 2) ^ (-(m + 1 / 2)) =
        (1 + α) ^ (-(m + 1 / 2)) * (2 : ℝ) ^ (m + 1 / 2) := by
    rw [div_eq_mul_inv, Real.mul_rpow h1a.le (inv_nonneg.mpr two_pos.le),
      Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_neg]
  have h2pow : (2 : ℝ) ^ (m + 1 / 2) * (2 : ℝ) ^ (-m) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  have h2pi_half :
      (2 : ℝ) ^ (1 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ) = (2 * Real.pi) ^ (1 / 2 : ℝ) :=
    (Real.mul_rpow two_pos.le Real.pi_pos.le).symm
  have hexp :
      (2 * Real.pi) ^ (-(1 + α) / 2) * (2 * Real.pi) ^ (1 / 2 : ℝ) =
        (2 * Real.pi) ^ (-α / 2) := by
    rw [← Real.rpow_add h2pi]
    congr 1
    ring
  rw [hdiv, Real.sqrt_eq_rpow]
  calc
    (2 * Real.pi) ^ (-(1 + α) / 2) *
        ((1 + α) ^ (-(m + 1 / 2)) * (2 : ℝ) ^ (m + 1 / 2) *
          ((2 : ℝ) ^ (-m) * Real.pi ^ (1 / 2 : ℝ)))
        = (2 * Real.pi) ^ (-(1 + α) / 2) *
            (((2 : ℝ) ^ (m + 1 / 2) * (2 : ℝ) ^ (-m)) * Real.pi ^ (1 / 2 : ℝ)) *
            (1 + α) ^ (-(m + 1 / 2)) := by ring
    _ = (2 * Real.pi) ^ (-(1 + α) / 2) *
          ((2 : ℝ) ^ (1 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ)) *
          (1 + α) ^ (-(m + 1 / 2)) := by rw [h2pow]
    _ = ((2 * Real.pi) ^ (-(1 + α) / 2) * (2 * Real.pi) ^ (1 / 2 : ℝ)) *
          (1 + α) ^ (-(m + 1 / 2)) := by rw [h2pi_half]
    _ = (2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(m + 1 / 2)) := by rw [hexp]

/-- Integrability of $x^{2m} \phi(x)^{1+\alpha}$ over $\mathbb{R}$ for $\alpha > -1$. -/
theorem integrable_even_pow_mul_gaussianPDFReal_rpow (m : ℕ) {α : ℝ} (hα : -1 < α) :
    Integrable (fun x : ℝ ↦ x ^ (2 * m) * (gaussianPDFReal 0 1 x) ^ (1 + α)) := by
  have hb : 0 < (1 + α) / 2 := by linarith
  have hs : (-1 : ℝ) < (2 * m : ℕ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
  have hint := (integrable_rpow_mul_exp_neg_mul_sq hb hs).const_mul
    ((2 * Real.pi) ^ (-(1 + α) / 2))
  refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.rpow_natCast, gaussianPDFReal_rpow_eq]
  ring

/-- For $\alpha > -1$, $\int_{\mathbb{R}} \phi(x)^{1+\alpha}\,dx =
(2\pi)^{-\alpha/2} (1+\alpha)^{-1/2}$. -/
theorem integral_gaussianPDFReal_rpow {α : ℝ} (hα : -1 < α) :
    (∫ x : ℝ, (gaussianPDFReal 0 1 x) ^ (1 + α)) =
      (2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(1 : ℝ) / 2) := by
  have hb : 0 < (1 + α) / 2 := by linarith
  have h0 := integral_even_pow_mul_exp_neg_mul_sq 0 hb
  simp only [Nat.mul_zero, pow_zero, one_mul, Nat.cast_zero] at h0
  have hhalf : (2 * (0 : ℝ) + 1) / 2 = (1 / 2 : ℝ) := by ring
  rw [hhalf, Real.Gamma_one_half_eq] at h0
  calc
    (∫ x : ℝ, (gaussianPDFReal 0 1 x) ^ (1 + α))
        = (2 * Real.pi) ^ (-(1 + α) / 2) * ∫ x : ℝ, Real.exp (-((1 + α) / 2) * x ^ 2) := by
      simp_rw [gaussianPDFReal_rpow_eq]
      exact integral_const_mul _ _
    _ = (2 * Real.pi) ^ (-(1 + α) / 2) *
          (((1 + α) / 2) ^ (-((0 : ℝ) + 1 / 2)) *
            ((2 : ℝ) ^ (-(0 : ℝ)) * Real.sqrt Real.pi)) := by
      rw [h0]
      simp
    _ = (2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(1 : ℝ) / 2) := by
      simpa [neg_div] using two_pi_rpow_mul_half_rpow hα 0

/-- For $\alpha > -1$, `densityPowerIntegral (gaussianPDFReal 0 1) α` evaluates to
$(2\pi)^{-\alpha/2} (1+\alpha)^{-1/2}$. -/
theorem densityPowerIntegral_gaussianPDFReal {α : ℝ} (hα : -1 < α) :
    densityPowerIntegral (gaussianPDFReal 0 1) α =
      (2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(1 : ℝ) / 2) := by
  unfold densityPowerIntegral
  simp_rw [gaussianPDFReal_zero_one_abs]
  exact integral_gaussianPDFReal_rpow hα

/-- For $\alpha > -1$, $\int_{\mathbb{R}} x^2 \phi(x)^{1+\alpha}\,dx =
(2\pi)^{-\alpha/2} (1+\alpha)^{-3/2}$. -/
theorem integral_sq_mul_gaussianPDFReal_rpow {α : ℝ} (hα : -1 < α) :
    (∫ x : ℝ, x ^ 2 * (gaussianPDFReal 0 1 x) ^ (1 + α)) =
      (2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(3 : ℝ) / 2) := by
  have hb : 0 < (1 + α) / 2 := by linarith
  have h1 := integral_even_pow_mul_exp_neg_mul_sq 1 hb
  simp only [Nat.mul_one, Nat.cast_one] at h1
  have hGamma :
      Real.Gamma ((2 * (1 : ℝ) + 1) / 2) = (2 : ℝ) ^ (-(1 : ℝ)) * Real.sqrt Real.pi := by
    have hsplit : ((2 * (1 : ℝ) + 1) / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [hsplit, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.rpow_neg_one]
    ring
  calc
    (∫ x : ℝ, x ^ 2 * (gaussianPDFReal 0 1 x) ^ (1 + α))
        = (2 * Real.pi) ^ (-(1 + α) / 2) *
            ∫ x : ℝ, x ^ 2 * Real.exp (-((1 + α) / 2) * x ^ 2) := by
      rw [← integral_const_mul]
      congr with x
      rw [gaussianPDFReal_rpow_eq]
      ring
    _ = (2 * Real.pi) ^ (-(1 + α) / 2) *
          (((1 + α) / 2) ^ (-((1 : ℝ) + 1 / 2)) *
            ((2 : ℝ) ^ (-(1 : ℝ)) * Real.sqrt Real.pi)) := by
      rw [h1, hGamma]
      norm_num
    _ = (2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(3 : ℝ) / 2) := by
      convert two_pi_rpow_mul_half_rpow hα 1 using 2
      norm_num

/-- For $\alpha > -1$, $\int_{\mathbb{R}} x^4 \phi(x)^{1+\alpha}\,dx =
3 (2\pi)^{-\alpha/2} (1+\alpha)^{-5/2}$. -/
theorem integral_pow_four_mul_gaussianPDFReal_rpow {α : ℝ} (hα : -1 < α) :
    (∫ x : ℝ, x ^ 4 * (gaussianPDFReal 0 1 x) ^ (1 + α)) =
      3 * (2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(5 : ℝ) / 2) := by
  have hb : 0 < (1 + α) / 2 := by linarith
  have h2 := integral_even_pow_mul_exp_neg_mul_sq 2 hb
  have hmul2 : 2 * 2 = 4 := rfl
  rw [hmul2, Nat.cast_ofNat] at h2
  have hGamma :
      Real.Gamma ((2 * (2 : ℝ) + 1) / 2) =
        3 * ((2 : ℝ) ^ (-(2 : ℝ)) * Real.sqrt Real.pi) := by
    have hsplit1 : ((2 * (2 : ℝ) + 1) / 2 : ℝ) = 3 / 2 + 1 := by norm_num
    have hsplit2 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [hsplit1, Real.Gamma_add_one (by norm_num), hsplit2, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    norm_num
    ring
  calc
    (∫ x : ℝ, x ^ 4 * (gaussianPDFReal 0 1 x) ^ (1 + α))
        = (2 * Real.pi) ^ (-(1 + α) / 2) *
            ∫ x : ℝ, x ^ 4 * Real.exp (-((1 + α) / 2) * x ^ 2) := by
      rw [← integral_const_mul]
      congr with x
      rw [gaussianPDFReal_rpow_eq]
      ring
    _ = 3 * ((2 * Real.pi) ^ (-(1 + α) / 2) *
          (((1 + α) / 2) ^ (-((2 : ℝ) + 1 / 2)) *
            ((2 : ℝ) ^ (-(2 : ℝ)) * Real.sqrt Real.pi))) := by
      rw [h2, hGamma]
      norm_num
      ring
    _ = 3 * (2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(5 : ℝ) / 2) := by
      rw [two_pi_rpow_mul_half_rpow hα 2]
      norm_num
      ring

/-- For `gaussianPDFReal 0 1` and $\alpha > -1$, the penalty constant evaluates to
$C_\alpha^\phi = (2\pi)^{-\alpha/2} (1+\alpha)^{-3/2}$. -/
theorem dpdPenaltyConst_gaussianPDFReal {α : ℝ} (hα : -1 < α) :
    dpdPenaltyConst (gaussianPDFReal 0 1) α =
      (2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(3 : ℝ) / 2) := by
  unfold dpdPenaltyConst
  have hcongr :
      (fun x : ℝ ↦ (deriv (gaussianPDFReal 0 1) |x|) ^ 2 *
          (gaussianPDFReal 0 1 |x|) ^ (α - 1)) =
        fun x : ℝ ↦ x ^ 2 * (gaussianPDFReal 0 1 x) ^ (1 + α) := by
    ext x
    rw [deriv_gaussianPDFReal_zero_one, gaussianPDFReal_zero_one_abs]
    have hpos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_zero_one_pos x
    have hsq : (-|x| * gaussianPDFReal 0 1 x) ^ 2 =
        x ^ 2 * (gaussianPDFReal 0 1 x) ^ (2 : ℝ) := by
      rw [mul_pow, neg_sq, sq_abs, Real.rpow_two]
    rw [hsq, mul_assoc, ← Real.rpow_add hpos]
    congr 2
    ring
  rw [hcongr]
  exact integral_sq_mul_gaussianPDFReal_rpow hα

/-- For `gaussianPDFReal 0 1` and $\alpha > -1/2$, the penalty ratio
$C_{2\alpha}^\phi / C_\alpha^\phi$ equals
$(2\pi)^{-\alpha/2} \left(\frac{1+\alpha}{1+2\alpha}\right)^{3/2}$. -/
theorem dpdPenaltyConst_two_mul_div_gaussianPDFReal {α : ℝ} (hα : -1 / 2 < α) :
    dpdPenaltyConst (gaussianPDFReal 0 1) (2 * α) /
        dpdPenaltyConst (gaussianPDFReal 0 1) α =
      (2 * Real.pi) ^ (-α / 2) * ((1 + α) / (1 + 2 * α)) ^ ((3 : ℝ) / 2) := by
  have hα1 : -1 < α := by linarith
  have hα2 : -1 < 2 * α := by linarith
  have h1a : 0 < 1 + α := by linarith
  have h12a : 0 < 1 + 2 * α := by linarith
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  rw [dpdPenaltyConst_gaussianPDFReal hα2, dpdPenaltyConst_gaussianPDFReal hα1]
  have hpi_div :
      (2 * Real.pi) ^ (-(2 * α) / 2) / (2 * Real.pi) ^ (-α / 2) =
        (2 * Real.pi) ^ (-α / 2) := by
    rw [← Real.rpow_sub h2pi]
    congr 1
    ring
  have hrpow_div :
      (1 + 2 * α) ^ (-(3 : ℝ) / 2) / (1 + α) ^ (-(3 : ℝ) / 2) =
        ((1 + α) / (1 + 2 * α)) ^ ((3 : ℝ) / 2) := by
    have hneg1 : (1 + 2 * α) ^ (-(3 : ℝ) / 2) = ((1 + 2 * α) ^ ((3 : ℝ) / 2))⁻¹ := by
      rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg h12a.le]
    have hneg2 : (1 + α) ^ (-(3 : ℝ) / 2) = ((1 + α) ^ ((3 : ℝ) / 2))⁻¹ := by
      rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg h1a.le]
    rw [hneg1, hneg2, Real.div_rpow h1a.le h12a.le, inv_div_inv]
  calc
    (2 * Real.pi) ^ (-(2 * α) / 2) * (1 + 2 * α) ^ (-(3 : ℝ) / 2) /
        ((2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(3 : ℝ) / 2))
        = ((2 * Real.pi) ^ (-(2 * α) / 2) / (2 * Real.pi) ^ (-α / 2)) *
            ((1 + 2 * α) ^ (-(3 : ℝ) / 2) / (1 + α) ^ (-(3 : ℝ) / 2)) := by
      ring
    _ = (2 * Real.pi) ^ (-α / 2) * ((1 + α) / (1 + 2 * α)) ^ ((3 : ℝ) / 2) := by
      rw [hpi_div, hrpow_div]

/-- For `gaussianPDFReal 0 1` and $\alpha > -1/2$, the general `dicmr` criterion coincides with
`dicmrNormal`. -/
theorem dicmr_gaussianPDFReal_eq_dicmrNormal {n p r : ℕ} {α : ℝ} (hα : -1 / 2 < α)
    (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ) :
    dicmr (gaussianPDFReal 0 1) α θ X = dicmrNormal α θ X := by
  unfold dicmr dicmrPenalty dicmrNormal
  rw [dpdPenaltyConst_two_mul_div_gaussianPDFReal hα]
  ring

end Papers.arxiv_2510_19583
