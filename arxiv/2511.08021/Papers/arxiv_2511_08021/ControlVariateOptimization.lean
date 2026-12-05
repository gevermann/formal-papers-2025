module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laurent Mertz, "A control
   variate method based on polynomial approximation of Brownian path", arXiv:2511.08021,
   https://arxiv.org/abs/2511.08021v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Standard Monte Carlo and Control Variate Complexity Optimization

This module formalizes the complexity optimization and estimator error analysis for standard
Monte Carlo and control variate Monte Carlo methods from Garnier and Mertz (`arXiv:2511.08021v1`):

1. **Standard Monte Carlo optimization**: empirical estimator `stdMCEstimator`, exact probability-
   space mean squared error decomposition (`mse_stdMCEstimator_eq`), weak-order upper bound
   (`mse_stdMCEstimator_le`), continuous and discrete ceiling parameter choices (`stdMCOptH`,
   `stdMCOptM`, `stdMCOptMNat`), global AM--GM lower bound (`stdMC_lower_bound`), first-order
   criticality (`deriv_stdMCObjective_eq_zero_iff`), and Euler--Maruyama / second-order
   specializations (`-2 / 3` and `-4 / 5`).
2. **Control variate estimator and optimal coefficient**: empirical estimator `cvEstimator`,
   generalized `λ`-weighted estimator `cvEstimatorWithCoeff`, empirical optimal coefficient
   `cvOptCoeff` and estimator `cvOptEstimator` with empirical variance-minimization optimality
   (`cvOptCoeff_minimizes_empirical_variance`), unbiasedness transfer under identical marginal
   distributions (`estimatorBias_cvEstimator_eq`), exact probability-space MSE identity
   (`meanSquaredError_cvEstimator_eq`, `meanSquaredError_cvEstimator_eq_of_indepFun`), and the
   Lipschitz weak/strong-order MSE bound (`meanSquaredError_cvEstimator_le`).
3. **Control variate complexity optimization**: theoretical error bound `cvErrorBound` and cost
   `cvCost`, parameter scaling (`cvOptH`, `cvOptHp`, `cvOptM`, `cvOptMp`, `cvOptMNat`,
   `cvOptMpNat`), Appendix B.1 remarks on admissibility and remainder dominance
   (`app_lag1_remark1_iff`, `tendsto_cvOptHp_rpow_div_cvOptH_rpow_zero`), error attainment
   (`cvErrorBound_cvOpt_le`, `meanSquaredError_cvEstimator_cvOptNat_le`), global weighted AM--GM
   lower bound (`cvErrorBound_ge`), Euler--Maruyama (`-6 / 7`) and SRA1 (`-12 / 13`)
   specializations, and strict complexity exponent advantages over primary and secondary standard
   Monte Carlo.

See `Papers/arxiv_2511_08021/LagrangeAnalysis.lean` for the reduced Lagrange partial derivatives
and critical-point uniqueness theorem (`cvReducedLeadObjective_critical_iff`), and
`Papers/arxiv_2511_08021/ConcreteWitness.lean` for an infinite-product Gaussian realization
instantiating all bounds with strictly positive variances.

## Main declarations

- `stdMCEstimator`, `stdMCErrorBound`, `stdMCCost`, `stdMCOptH`, `stdMCOptM`, `stdMCOptMNat`
- `mse_stdMCEstimator_eq`, `mse_stdMCEstimator_le`, `stdMCOpt_error_eq`,
  `stdMCOptNat_error_le`, `stdMC_lower_bound`, `stdMCOpt_euler_exponent`,
  `stdMCOpt_second_order_exponent`
- `cvEstimator`, `cvEstimatorWithCoeff`, `cvSampleCov`, `cvSampleVar`, `cvOptCoeff`,
  `cvOptEstimator`, `cvOptCoeff_minimizes_empirical_variance`
- `estimatorBias_cvEstimator_eq`, `meanSquaredError_cvEstimator_eq`,
  `meanSquaredError_cvEstimator_eq_of_indepFun`, `meanSquaredError_cvEstimator_le`
- `cvErrorBound`, `cvCost`, `cvOptH`, `cvOptHp`, `cvOptM`, `cvOptMp`, `cvOptMNat`, `cvOptMpNat`
- `app_lag1_remark1_iff`, `cvOptHp_rpow_le_cvOptH_rpow`, `cvErrorBound_cvOpt_le`,
  `meanSquaredError_cvEstimator_cvOptNat_le`, `cvErrorBound_ge`,
  `stdMC_exponent_lt_cv_exponent`, `secondary_stdMC_exponent_lt_cv_exponent`

## Source correspondence

- Section 3.2 (`subsec:MCstandard`, `eq:st_MC`, `eq:st_optimized_parameters`,
  `eq:st_optimized_error`, `rem:euler`, lines 338--390): Section `StandardMonteCarlo`.
- Section 3.4 (`subsec:optimcv`, `eq:defIMMp`, Remark on `\hat{J}`, Bias, Quadratic error,
  `prop:error`, `eq:cv_optimized_parameters`, `eq:cv_optimized_error`, Remarks, lines 583--749):
  Sections `ControlVariateEstimator` and `CVOptimization`.
- Appendix B.1 (`app:lag1`, lines 1846--1860): `app_lag1_remark1_iff`, `app_lag1_remark2_ratio_eq`,
  `cvOptHp_rpow_le_cvOptH_rpow`, `tendsto_cvOptHp_rpow_div_cvOptH_rpow_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Finset Filter ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2511_08021

private lemma sq_le_mul_rpow_two_of_abs_le {b c h p : ℝ} (hh : 0 ≤ h)
    (hb : |b| ≤ c * h ^ p) : b ^ 2 ≤ c ^ 2 * h ^ (2 * p) := by
  have h1 : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
  have h2 : |b| ^ 2 ≤ (c * h ^ p) ^ 2 := pow_le_pow_left₀ (abs_nonneg b) hb 2
  have h3 : (c * h ^ p) ^ 2 = c ^ 2 * h ^ (2 * p) := by
    rw [mul_pow, ← Real.rpow_natCast (h ^ p) 2, ← Real.rpow_mul hh]
    congr 2; ring
  linarith

private lemma int_sq_le_of_sqrt_le {I c h p : ℝ} (hI : 0 ≤ I) (hh : 0 ≤ h)
    (hle : I ^ (1 / 2 : ℝ) ≤ c * h ^ p) : I ≤ c ^ 2 * h ^ (2 * p) := by
  have hsqrt_sq : I = (I ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast (I ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hI]; norm_num
  have h1 : (I ^ (1 / 2 : ℝ)) ^ 2 ≤ (c * h ^ p) ^ 2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg hI _) hle 2
  have h2 : (c * h ^ p) ^ 2 = c ^ 2 * h ^ (2 * p) := by
    rw [mul_pow, ← Real.rpow_natCast (h ^ p) 2, ← Real.rpow_mul hh]
    congr 2; ring
  linarith

section StandardMonteCarlo

/-- The standard Monte Carlo estimator $\hat{I}_{M'}^{h'} = (M')^{-1} \sum_{k'=0}^{M'-1} X_{k'}$
using $M'$ evaluations. -/
noncomputable def stdMCEstimator (M' : ℕ) (X : ℕ → ℝ) : ℝ := mcSampleMean M' X

/-- Definitional expansion of `stdMCEstimator` via `mcSampleMean`. -/
lemma stdMCEstimator_def (M' : ℕ) (X : ℕ → ℝ) :
    stdMCEstimator M' X = mcSampleMean M' X := rfl

/-- Expanded sum evaluation formula for `stdMCEstimator`. -/
@[simp, grind =]
lemma stdMCEstimator_apply (M' : ℕ) (X : ℕ → ℝ) :
    stdMCEstimator M' X = (M' : ℝ)⁻¹ * ∑ k' ∈ range M', X k' := rfl

/-- Normalized standard Monte Carlo quadratic error bound $(h')^{2\alpha} + (M')^{-1}$. -/
noncomputable def stdMCErrorBound (α h' M' : ℝ) : ℝ := h' ^ (2 * α) + 1 / M'

/-- Definitional expansion of `stdMCErrorBound`. -/
lemma stdMCErrorBound_def (α h' M' : ℝ) :
    stdMCErrorBound α h' M' = h' ^ (2 * α) + 1 / M' := rfl

/-- Definitional evaluation formula for `stdMCErrorBound`. -/
@[simp, grind =]
lemma stdMCErrorBound_apply (α h' M' : ℝ) :
    stdMCErrorBound α h' M' = h' ^ (2 * α) + 1 / M' := rfl

/-- Standard Monte Carlo computational cost $M' / h'$. -/
noncomputable def stdMCCost (h' M' : ℝ) : ℝ := M' / h'

/-- Definitional expansion of `stdMCCost`. -/
lemma stdMCCost_def (h' M' : ℝ) : stdMCCost h' M' = M' / h' := rfl

/-- Definitional evaluation formula for `stdMCCost`. -/
@[simp, grind =]
lemma stdMCCost_apply (h' M' : ℝ) : stdMCCost h' M' = M' / h' := rfl

/-- Optimal standard Monte Carlo time step $h' = \mathcal{C}^{-1 / (2\alpha + 1)}$. -/
noncomputable def stdMCOptH (α C : ℝ) : ℝ := C ^ (-1 / (2 * α + 1))

/-- Definitional evaluation formula for `stdMCOptH`. -/
@[simp, grind =]
lemma stdMCOptH_apply (α C : ℝ) : stdMCOptH α C = C ^ (-1 / (2 * α + 1)) := rfl

/-- Optimal standard Monte Carlo sample count $M' = \mathcal{C}^{2\alpha / (2\alpha + 1)}$. -/
noncomputable def stdMCOptM (α C : ℝ) : ℝ := C ^ (2 * α / (2 * α + 1))

/-- Definitional evaluation formula for `stdMCOptM`. -/
@[simp, grind =]
lemma stdMCOptM_apply (α C : ℝ) : stdMCOptM α C = C ^ (2 * α / (2 * α + 1)) := rfl

/-- Discrete ceiling standard Monte Carlo sample count
$\lceil \mathcal{C}^{2\alpha / (2\alpha + 1)} \rceil_+$. -/
noncomputable def stdMCOptMNat (α C : ℝ) : ℕ := ⌈stdMCOptM α C⌉₊

/-- Definitional evaluation formula for `stdMCOptMNat`. -/
@[simp, grind =]
lemma stdMCOptMNat_apply (α C : ℝ) : stdMCOptMNat α C = ⌈stdMCOptM α C⌉₊ := rfl

/-- Exact probability-space mean squared error decomposition for `stdMCEstimator`: under
homoscedastic, pairwise uncorrelated $L^2(P)$ observations $k' \mapsto F(X'_{k'})$,
$\mathrm{MSE}(\hat{I}_{M'}^{h'}, I; P) =
(\mathbb{E}[F(X'_0)] - I)^2 + \mathrm{Var}(F(X'_0)) / M'$. -/
theorem mse_stdMCEstimator_eq {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M' : ℕ} (hM' : 1 ≤ M') {X' : ℕ → Ω → E} {F : E → ℝ} {I : ℝ}
    (hmem : ∀ k' < M', MemLp (fun ω ↦ F (X' k' ω)) 2 P)
    (hmean : ∀ k' < M', ∫ ω, F (X' k' ω) ∂P = ∫ ω, F (X' 0 ω) ∂P)
    (hvar : ∀ k' < M', variance (fun ω ↦ F (X' k' ω)) P = variance (fun ω ↦ F (X' 0 ω)) P)
    (hcov : ∀ i < M', ∀ j < M', i ≠ j →
      cov[fun ω ↦ F (X' i ω), fun ω ↦ F (X' j ω); P] = 0) :
    meanSquaredError (fun ω ↦ stdMCEstimator M' (fun k' ↦ F (X' k' ω))) I P =
      (∫ ω, F (X' 0 ω) ∂P - I) ^ 2 + variance (fun ω ↦ F (X' 0 ω)) P / (M' : ℝ) := by
  have hint : ∀ k' < M', Integrable (fun ω ↦ F (X' k' ω)) P :=
    fun k' hk' ↦ (hmem k' hk').integrable one_le_two
  have hmem_est : MemLp (fun ω ↦ stdMCEstimator M' (fun k' ↦ F (X' k' ω))) 2 P :=
    memLp_mcSampleMean hmem
  rw [meanSquaredError_eq_variance_add_estimatorBias_sq hmem_est I]
  change variance (fun ω ↦ mcSampleMean M' (fun k' ↦ F (X' k' ω))) P +
      (estimatorBias (fun ω ↦ mcSampleMean M' (fun k' ↦ F (X' k' ω))) I P) ^ 2 =
    (∫ ω, F (X' 0 ω) ∂P - I) ^ 2 + variance (fun ω ↦ F (X' 0 ω)) P / (M' : ℝ)
  rw [variance_mcSampleMean_of_cov_eq_zero hM' hmem hvar hcov, estimatorBias_apply,
    integral_mcSampleMean_eq hM' hint hmean, add_comm]

/-- I.i.d. version of `mse_stdMCEstimator_eq` for identically distributed, pairwise independent
copies `X' k'` of `X' 0` composed with a measurable functional `F`. -/
theorem mse_stdMCEstimator_eq_of_identDistrib_indepFun {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {M' : ℕ} (hM' : 1 ≤ M')
    {X' : ℕ → Ω → E} {F : E → ℝ} {I : ℝ} (hF : Measurable F)
    (hmem0 : MemLp (fun ω ↦ F (X' 0 ω)) 2 P)
    (hident : ∀ k' < M', IdentDistrib (X' k') (X' 0) P P)
    (hindep : Pairwise fun i j ↦ IndepFun (X' i) (X' j) P) :
    meanSquaredError (fun ω ↦ stdMCEstimator M' (fun k' ↦ F (X' k' ω))) I P =
      (∫ ω, F (X' 0 ω) ∂P - I) ^ 2 + variance (fun ω ↦ F (X' 0 ω)) P / (M' : ℝ) := by
  have hidentF : ∀ k' < M', IdentDistrib (fun ω ↦ F (X' k' ω)) (fun ω ↦ F (X' 0 ω)) P P :=
    fun k' hk' ↦ (hident k' hk').comp hF
  have hmem : ∀ k' < M', MemLp (fun ω ↦ F (X' k' ω)) 2 P :=
    fun k' hk' ↦ (hidentF k' hk').symm.memLp_snd hmem0
  refine mse_stdMCEstimator_eq hM' hmem (fun k' hk' ↦ (hidentF k' hk').integral_eq)
    (fun k' hk' ↦ (hidentF k' hk').variance_eq) fun i hi j hj hij ↦
    ((hindep hij).comp hF hF).covariance_eq_zero (hmem i hi) (hmem j hj)

/-- Mean squared error upper bound for `stdMCEstimator` under weak convergence order $\alpha$ and
variance bound $V$. -/
theorem mse_stdMCEstimator_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M' : ℕ} (hM' : 1 ≤ M') {X' : ℕ → Ω → E} {F : E → ℝ} {I : ℝ}
    {α C_α V h' : ℝ} (hh' : 0 ≤ h')
    (hmem : ∀ k' < M', MemLp (fun ω ↦ F (X' k' ω)) 2 P)
    (hmean : ∀ k' < M', ∫ ω, F (X' k' ω) ∂P = ∫ ω, F (X' 0 ω) ∂P)
    (hvar : ∀ k' < M', variance (fun ω ↦ F (X' k' ω)) P = variance (fun ω ↦ F (X' 0 ω)) P)
    (hcov : ∀ i < M', ∀ j < M', i ≠ j →
      cov[fun ω ↦ F (X' i ω), fun ω ↦ F (X' j ω); P] = 0)
    (hbias : |∫ ω, F (X' 0 ω) ∂P - I| ≤ C_α * h' ^ α)
    (hV : variance (fun ω ↦ F (X' 0 ω)) P ≤ V) :
    meanSquaredError (fun ω ↦ stdMCEstimator M' (fun k' ↦ F (X' k' ω))) I P ≤
      C_α ^ 2 * h' ^ (2 * α) + V / (M' : ℝ) := by
  rw [mse_stdMCEstimator_eq hM' hmem hmean hvar hcov]
  exact add_le_add (sq_le_mul_rpow_two_of_abs_le hh' hbias)
    (div_le_div_of_nonneg_right hV (Nat.cast_nonneg M'))

/-- The continuous optimal parameters `(stdMCOptH α C, stdMCOptM α C)` achieve exact cost
`C`. -/
theorem stdMCCost_stdMCOpt_eq {α C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    stdMCCost (stdMCOptH α C) (stdMCOptM α C) = C := by
  have hden : 2 * α + 1 ≠ 0 := by linarith
  rw [stdMCCost_apply, stdMCOptM_apply, stdMCOptH_apply, ← Real.rpow_sub hC]
  have hexp : 2 * α / (2 * α + 1) - -1 / (2 * α + 1) = 1 := by field_simp [hden]; ring
  rw [hexp, Real.rpow_one]

/-- Exact error value achieved by `(stdMCOptH α C, stdMCOptM α C)`:
$C_\alpha^2 (h')^{2\alpha} + V / M' = (C_\alpha^2 + V) \mathcal{C}^{-2\alpha / (2\alpha + 1)}$. -/
theorem stdMCOpt_error_eq (α : ℝ) {C : ℝ} (hC : 0 < C) (C_α V : ℝ) :
    C_α ^ 2 * (stdMCOptH α C) ^ (2 * α) + V / (stdMCOptM α C) =
      (C_α ^ 2 + V) * C ^ (-2 * α / (2 * α + 1)) := by
  rw [stdMCOptH_apply, stdMCOptM_apply, ← Real.rpow_mul hC.le, div_eq_mul_inv V,
    ← Real.rpow_neg hC.le]
  have e1 : -1 / (2 * α + 1) * (2 * α) = -2 * α / (2 * α + 1) := by ring
  have e2 : -(2 * α / (2 * α + 1)) = -2 * α / (2 * α + 1) := by ring
  rw [e1, e2]; ring

/-- Normalized error bound attained by `(stdMCOptH α C, stdMCOptM α C)`. -/
theorem stdMCErrorBound_stdMCOpt_eq (α : ℝ) {C : ℝ} (hC : 0 < C) :
    stdMCErrorBound α (stdMCOptH α C) (stdMCOptM α C) = 2 * C ^ (-2 * α / (2 * α + 1)) := by
  have h := stdMCOpt_error_eq α hC 1 1
  simp only [one_pow, stdMCErrorBound_apply, one_mul] at h ⊢; linarith

/-- Strict positivity of the discrete optimal sample count `stdMCOptMNat α C` for `C > 0`. -/
theorem stdMCOptMNat_pos (α : ℝ) {C : ℝ} (hC : 0 < C) : 1 ≤ stdMCOptMNat α C := by
  rw [stdMCOptMNat_apply]; exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hC _)

/-- Cost bound for the discrete ceiling sample count: for `α > 0` and `C ≥ 1`,
`stdMCCost (stdMCOptH α C) (stdMCOptMNat α C) ≤ 2 * C`. -/
theorem stdMCCost_stdMCOptNat_le {α C : ℝ} (hα : 0 < α) (hC : 1 ≤ C) :
    stdMCCost (stdMCOptH α C) (stdMCOptMNat α C : ℝ) ≤ 2 * C := by
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hH_pos : 0 < stdMCOptH α C := Real.rpow_pos_of_pos hC0 _
  have hceil : (stdMCOptMNat α C : ℝ) ≤ stdMCOptM α C + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hC0.le _)).le
  have hinv_le : (stdMCOptH α C)⁻¹ ≤ C := by
    rw [stdMCOptH_apply, ← Real.rpow_neg hC0.le]
    have hexp : -(-1 / (2 * α + 1)) ≤ 1 := by
      rw [neg_div, neg_neg, div_le_one (by linarith)]; linarith
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC hexp
  calc stdMCCost (stdMCOptH α C) (stdMCOptMNat α C : ℝ)
      ≤ (stdMCOptM α C + 1) / stdMCOptH α C := div_le_div_of_nonneg_right hceil hH_pos.le
    _ = stdMCCost (stdMCOptH α C) (stdMCOptM α C) + (stdMCOptH α C)⁻¹ := by
        rw [stdMCCost_apply, add_div, one_div]
    _ ≤ C + C := add_le_add (stdMCCost_stdMCOpt_eq hα hC0).le hinv_le
    _ = 2 * C := by ring

/-- Error bound attained by the discrete ceiling sample count `stdMCOptMNat α C`. -/
theorem stdMCOptNat_error_le (α : ℝ) {C : ℝ} (hC : 0 < C) (C_α : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    C_α ^ 2 * (stdMCOptH α C) ^ (2 * α) + V / (stdMCOptMNat α C : ℝ) ≤
      (C_α ^ 2 + V) * C ^ (-2 * α / (2 * α + 1)) := by
  have hdiv : V / (stdMCOptMNat α C : ℝ) ≤ V / stdMCOptM α C :=
    div_le_div_of_nonneg_left hV (Real.rpow_pos_of_pos hC _) (Nat.le_ceil _)
  have hle : C_α ^ 2 * (stdMCOptH α C) ^ (2 * α) + V / (stdMCOptMNat α C : ℝ) ≤
      C_α ^ 2 * (stdMCOptH α C) ^ (2 * α) + V / stdMCOptM α C :=
    add_le_add (le_refl _) hdiv
  calc C_α ^ 2 * (stdMCOptH α C) ^ (2 * α) + V / (stdMCOptMNat α C : ℝ)
      ≤ C_α ^ 2 * (stdMCOptH α C) ^ (2 * α) + V / stdMCOptM α C := hle
    _ = (C_α ^ 2 + V) * C ^ (-2 * α / (2 * α + 1)) := stdMCOpt_error_eq α hC C_α V

/-- Probability-space standard MC MSE attainment with discrete ceiling sample count
`stdMCOptMNat α C` under cost budget `≤ 2 * C`. -/
theorem mse_stdMCEstimator_stdMCOptNat_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α C C_α V : ℝ} (hα : 0 < α) (hC : 1 ≤ C)
    {X' : ℕ → Ω → E} {F : E → ℝ} {I : ℝ}
    (hmem : ∀ k' < stdMCOptMNat α C, MemLp (fun ω ↦ F (X' k' ω)) 2 P)
    (hmean : ∀ k' < stdMCOptMNat α C, ∫ ω, F (X' k' ω) ∂P = ∫ ω, F (X' 0 ω) ∂P)
    (hvar : ∀ k' < stdMCOptMNat α C,
      variance (fun ω ↦ F (X' k' ω)) P = variance (fun ω ↦ F (X' 0 ω)) P)
    (hcov : ∀ i < stdMCOptMNat α C, ∀ j < stdMCOptMNat α C, i ≠ j →
      cov[fun ω ↦ F (X' i ω), fun ω ↦ F (X' j ω); P] = 0)
    (hbias : |∫ ω, F (X' 0 ω) ∂P - I| ≤ C_α * (stdMCOptH α C) ^ α)
    (hV : variance (fun ω ↦ F (X' 0 ω)) P ≤ V) :
    meanSquaredError (fun ω ↦ stdMCEstimator (stdMCOptMNat α C) (fun k' ↦ F (X' k' ω))) I P ≤
      (C_α ^ 2 + V) * C ^ (-2 * α / (2 * α + 1)) ∧
      stdMCCost (stdMCOptH α C) (stdMCOptMNat α C : ℝ) ≤ 2 * C := by
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hmse := mse_stdMCEstimator_le (stdMCOptMNat_pos α hC0) (Real.rpow_nonneg hC0.le _)
    hmem hmean hvar hcov hbias hV
  exact ⟨hmse.trans (stdMCOptNat_error_le α hC0 C_α ((variance_nonneg _ P).trans hV)),
    stdMCCost_stdMCOptNat_le hα hC⟩

/-- Global lower bound for standard Monte Carlo via weighted AM--GM: for any `h' > 0, M' > 0`
with `M' / h' ≤ C`, `α > 0`, `C_α : ℝ`, and `V ≥ 0`,
`c * C ^ (-2 * α / (2 * α + 1)) ≤ C_α ^ 2 * h' ^ (2 * α) + V / M'` with the sharp constant
`c = ((2 * α + 1) * C_α ^ 2) ^ (1 / (2 * α + 1)) *`
`((2 * α + 1) / (2 * α) * V) ^ (2 * α / (2 * α + 1))`. -/
theorem stdMC_lower_bound {α C V h' M' : ℝ} (hα : 0 < α) (C_α : ℝ) (hV : 0 ≤ V)
    (hh' : 0 < h') (hM' : 0 < M') (hcost : M' / h' ≤ C) :
    ((2 * α + 1) * C_α ^ 2) ^ (1 / (2 * α + 1)) *
        ((2 * α + 1) / (2 * α) * V) ^ (2 * α / (2 * α + 1)) *
        C ^ (-2 * α / (2 * α + 1)) ≤
      C_α ^ 2 * h' ^ (2 * α) + V / M' := by
  have hden : 0 < 2 * α + 1 := by linarith
  let w₁ : ℝ := 1 / (2 * α + 1)
  let w₂ : ℝ := 2 * α / (2 * α + 1)
  have hw₁ : 0 < w₁ := div_pos zero_lt_one hden
  have hw₂ : 0 < w₂ := div_pos (by linarith) hden
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hden.ne']; ring
  let p₁ : ℝ := (C_α ^ 2 * h' ^ (2 * α)) / w₁
  let p₂ : ℝ := (V / M') / w₂
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (p₁ := p₁) (p₂ := p₂)
    hw₁.le hw₂.le (by positivity) (by positivity) hw_sum
  have harith : w₁ * p₁ + w₂ * p₂ = C_α ^ 2 * h' ^ (2 * α) + V / M' := by
    dsimp [p₁, p₂]; field_simp [hw₁.ne', hw₂.ne']
  have hpow₁ : p₁ ^ w₁ = ((2 * α + 1) * C_α ^ 2) ^ w₁ * h' ^ (2 * α / (2 * α + 1)) := by
    have hb : p₁ = ((2 * α + 1) * C_α ^ 2) * h' ^ (2 * α) := by
      dsimp [p₁, w₁]; field_simp [hden.ne']
    rw [hb, Real.mul_rpow (by positivity) (Real.rpow_nonneg hh'.le _), ← Real.rpow_mul hh'.le]
    congr 2; dsimp [w₁]; ring
  have hpow₂ : p₂ ^ w₂ = ((2 * α + 1) / (2 * α) * V) ^ w₂ * M' ^ (-2 * α / (2 * α + 1)) := by
    have hb : p₂ = ((2 * α + 1) / (2 * α) * V) * M'⁻¹ := by
      dsimp [p₂, w₂]; field_simp [hden.ne', hα.ne']
    rw [hb, Real.mul_rpow (by positivity) (inv_nonneg.mpr hM'.le), Real.inv_rpow hM'.le,
      ← Real.rpow_neg hM'.le]
    congr 2; dsimp [w₂]; ring
  have hcomb : h' ^ (2 * α / (2 * α + 1)) * M' ^ (-2 * α / (2 * α + 1)) =
      (M' / h') ^ (-2 * α / (2 * α + 1)) := by
    have he1 : (M' / h') ^ (-2 * α / (2 * α + 1)) =
        M' ^ (-2 * α / (2 * α + 1)) * h' ^ (2 * α / (2 * α + 1)) := by
      rw [Real.div_rpow hM'.le hh'.le, div_eq_mul_inv, ← Real.rpow_neg hh'.le]
      congr 2; ring
    rw [he1, mul_comm]
  have hmono : C ^ (-2 * α / (2 * α + 1)) ≤ (M' / h') ^ (-2 * α / (2 * α + 1)) :=
    Real.rpow_le_rpow_of_nonpos (div_pos hM' hh') hcost
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)
  calc ((2 * α + 1) * C_α ^ 2) ^ w₁ * ((2 * α + 1) / (2 * α) * V) ^ w₂ *
        C ^ (-2 * α / (2 * α + 1))
      ≤ ((2 * α + 1) * C_α ^ 2) ^ w₁ * ((2 * α + 1) / (2 * α) * V) ^ w₂ *
          (M' / h') ^ (-2 * α / (2 * α + 1)) := by gcongr
    _ = p₁ ^ w₁ * p₂ ^ w₂ := by rw [hpow₁, hpow₂, ← hcomb]; ring
    _ ≤ w₁ * p₁ + w₂ * p₂ := hamgm
    _ = C_α ^ 2 * h' ^ (2 * α) + V / M' := harith

/-- Derivative of $h' \mapsto (h')^{2\alpha} + (\mathcal{C} h')^{-1}$ at $h' > 0$. -/
theorem hasDerivAt_stdMCObjective {α C h' : ℝ} (hC : C ≠ 0) (hh' : 0 < h') :
    HasDerivAt (fun x ↦ x ^ (2 * α) + (C * x)⁻¹)
      (2 * α * h' ^ (2 * α - 1) - (C * h' ^ 2)⁻¹) h' := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (2 * α)) (2 * α * h' ^ (2 * α - 1)) h' := by
    simpa using Real.hasDerivAt_rpow_const (p := 2 * α) (Or.inl hh'.ne')
  have hd2 : HasDerivAt (fun x : ℝ ↦ (C * x)⁻¹) (-(C * h' ^ 2)⁻¹) h' := by
    have hmul : HasDerivAt (fun x : ℝ ↦ C * x) C h' := by
      simpa using (hasDerivAt_id h').const_mul C
    convert hmul.inv (mul_ne_zero hC hh'.ne') using 1
    field_simp [hC, hh'.ne']
  convert hd1.add hd2 using 1

/-- First-order criticality characterization for $h' \mapsto (h')^{2\alpha} + (\mathcal{C} h')^{-1}$
at $h' > 0$. -/
theorem deriv_stdMCObjective_eq_zero_iff {α C h' : ℝ} (hα : 0 < α) (hC : 0 < C) (hh' : 0 < h') :
    deriv (fun x ↦ x ^ (2 * α) + (C * x)⁻¹) h' = 0 ↔
      h' = (2 * α * C) ^ (-1 / (2 * α + 1)) := by
  rw [(hasDerivAt_stdMCObjective hC.ne' hh').deriv, sub_eq_zero]
  have hden : 0 < 2 * α + 1 := by linarith
  have h2αC : 0 < 2 * α * C := by positivity
  have heq : 2 * α * h' ^ (2 * α - 1) = (C * h' ^ 2)⁻¹ ↔ h' ^ (2 * α + 1) = (2 * α * C)⁻¹ := by
    have hsplit : h' ^ (2 * α + 1) = h' ^ (2 * α - 1) * h' ^ 2 := by
      rw [← Real.rpow_two h', ← Real.rpow_add hh']; congr 1; ring
    rw [hsplit]
    constructor <;> intro h
    · have := congrArg (fun t ↦ t * (h' ^ 2 / (2 * α))) h
      field_simp [hα.ne', hC.ne', hh'.ne'] at this ⊢; linarith
    · have := congrArg (fun t ↦ t * (2 * α / h' ^ 2)) h
      field_simp [hα.ne', hC.ne', hh'.ne'] at this ⊢; linarith
  rw [heq]
  constructor
  · intro h
    calc h' = (h' ^ (2 * α + 1)) ^ (1 / (2 * α + 1)) := by
          rw [← Real.rpow_mul hh'.le, mul_one_div_cancel hden.ne', Real.rpow_one]
      _ = ((2 * α * C)⁻¹) ^ (1 / (2 * α + 1)) := by rw [h]
      _ = (2 * α * C) ^ (-1 / (2 * α + 1)) := by
          rw [Real.inv_rpow h2αC.le, ← Real.rpow_neg h2αC.le, neg_div]
  · intro h
    rw [h, ← Real.rpow_mul h2αC.le, neg_div, neg_mul, one_div_mul_cancel hden.ne',
      Real.rpow_neg h2αC.le, Real.rpow_one]

/-- Remark `rem:euler` (Euler--Maruyama): optimal standard MC rate exponent at $\alpha = 1$ is
$-2 / 3$. -/
theorem stdMCOpt_euler_exponent : -(2 * (1 : ℝ)) / (2 * 1 + 1) = -2 / 3 := by norm_num

/-- Remark `rem:euler` (second-order schemes / SRA1): optimal standard MC rate exponent at
$\alpha = 2$ is $-4 / 5$. -/
theorem stdMCOpt_second_order_exponent : -(2 * (2 : ℝ)) / (2 * 2 + 1) = -4 / 5 := by norm_num

/-- Concrete Euler--Maruyama ($\alpha = 1$) standard MC bound $\le (C_1^2 + V) \mathcal{C}^{-2/3}$.
-/
theorem stdMCOptNat_euler_error_le {C : ℝ} (hC : 0 < C) (C₁ : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    C₁ ^ 2 * (stdMCOptH 1 C) ^ (2 : ℝ) + V / (stdMCOptMNat 1 C : ℝ) ≤
      (C₁ ^ 2 + V) * C ^ (-2 / 3 : ℝ) := by
  convert stdMCOptNat_error_le 1 hC C₁ hV using 2 <;> norm_num

/-- Concrete second-order ($\alpha = 2$) standard MC bound $\le (C_2^2 + V) \mathcal{C}^{-4/5}$. -/
theorem stdMCOptNat_second_order_error_le {C : ℝ} (hC : 0 < C) (C₂ : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    C₂ ^ 2 * (stdMCOptH 2 C) ^ (4 : ℝ) + V / (stdMCOptMNat 2 C : ℝ) ≤
      (C₂ ^ 2 + V) * C ^ (-4 / 5 : ℝ) := by
  convert stdMCOptNat_error_le 2 hC C₂ hV using 2 <;> norm_num

end StandardMonteCarlo

section ControlVariateEstimator

/-- The control variate Monte Carlo estimator (`eq:defIMMp`)
$\hat{I}_{M,M'}^{h,h'} = M^{-1} \sum_{k=0}^{M-1} F(\check{X}_k) +
(M')^{-1} \sum_{k'=0}^{M'-1} [F(X'_{k'}) - F(\hat{X}_{k'})]$. -/
noncomputable def cvEstimator (M M' : ℕ) (Fcheck Fp Fhat : ℕ → ℝ) : ℝ :=
  mcSampleMean M Fcheck + mcSampleMean M' (fun k' ↦ Fp k' - Fhat k')

/-- Definitional expansion of `cvEstimator` via `mcSampleMean`. -/
lemma cvEstimator_def (M M' : ℕ) (Fcheck Fp Fhat : ℕ → ℝ) :
    cvEstimator M M' Fcheck Fp Fhat =
      mcSampleMean M Fcheck + mcSampleMean M' (fun k' ↦ Fp k' - Fhat k') := rfl

/-- Expanded double-sum evaluation formula for `cvEstimator`. -/
@[simp, grind =]
lemma cvEstimator_apply (M M' : ℕ) (Fcheck Fp Fhat : ℕ → ℝ) :
    cvEstimator M M' Fcheck Fp Fhat =
      (M : ℝ)⁻¹ * ∑ k ∈ range M, Fcheck k +
        (M' : ℝ)⁻¹ * ∑ k' ∈ range M', (Fp k' - Fhat k') := rfl

/-- Control variate estimator with general control coefficient $\lambda \in \mathbb{R}$. -/
noncomputable def cvEstimatorWithCoeff (lam : ℝ) (M M' : ℕ) (Fcheck Fp Fhat : ℕ → ℝ) : ℝ :=
  lam * mcSampleMean M Fcheck + mcSampleMean M' (fun k' ↦ Fp k' - lam * Fhat k')

/-- Definitional expansion of `cvEstimatorWithCoeff`. -/
lemma cvEstimatorWithCoeff_def (lam : ℝ) (M M' : ℕ) (Fcheck Fp Fhat : ℕ → ℝ) :
    cvEstimatorWithCoeff lam M M' Fcheck Fp Fhat =
      lam * mcSampleMean M Fcheck + mcSampleMean M' (fun k' ↦ Fp k' - lam * Fhat k') := rfl

/-- Expanded evaluation formula for `cvEstimatorWithCoeff`. -/
@[simp, grind =]
lemma cvEstimatorWithCoeff_apply (lam : ℝ) (M M' : ℕ) (Fcheck Fp Fhat : ℕ → ℝ) :
    cvEstimatorWithCoeff lam M M' Fcheck Fp Fhat =
      lam * ((M : ℝ)⁻¹ * ∑ k ∈ range M, Fcheck k) +
        (M' : ℝ)⁻¹ * ∑ k' ∈ range M', (Fp k' - lam * Fhat k') := rfl

/-- Setting $\lambda = 1$ in `cvEstimatorWithCoeff` recovers `cvEstimator`. -/
lemma cvEstimatorWithCoeff_one (M M' : ℕ) (Fcheck Fp Fhat : ℕ → ℝ) :
    cvEstimatorWithCoeff 1 M M' Fcheck Fp Fhat = cvEstimator M M' Fcheck Fp Fhat := by
  simp only [cvEstimatorWithCoeff_def, cvEstimator_def, one_mul]

/-- Empirical covariance of `Fp` and `Fhat` over `M'` samples. -/
noncomputable def cvSampleCov (M' : ℕ) (Fp Fhat : ℕ → ℝ) : ℝ :=
  mcSampleMean M' (fun k' ↦ Fp k' * Fhat k') - mcSampleMean M' Fp * mcSampleMean M' Fhat

/-- Definitional evaluation formula for `cvSampleCov`. -/
@[simp, grind =]
lemma cvSampleCov_apply (M' : ℕ) (Fp Fhat : ℕ → ℝ) :
    cvSampleCov M' Fp Fhat =
      mcSampleMean M' (fun k' ↦ Fp k' * Fhat k') - mcSampleMean M' Fp * mcSampleMean M' Fhat := rfl

/-- Empirical variance of `Fhat` over `M'` samples. -/
noncomputable def cvSampleVar (M' : ℕ) (Fhat : ℕ → ℝ) : ℝ :=
  mcSampleMean M' (fun k' ↦ Fhat k' ^ 2) - (mcSampleMean M' Fhat) ^ 2

/-- Definitional evaluation formula for `cvSampleVar`. -/
@[simp, grind =]
lemma cvSampleVar_apply (M' : ℕ) (Fhat : ℕ → ℝ) :
    cvSampleVar M' Fhat = mcSampleMean M' (fun k' ↦ Fhat k' ^ 2) - (mcSampleMean M' Fhat) ^ 2 := rfl

/-- Centered representation of `cvSampleCov` for $M' \ge 1$. -/
theorem cvSampleCov_eq_centered {M' : ℕ} (hM' : 1 ≤ M') (Fp Fhat : ℕ → ℝ) :
    cvSampleCov M' Fp Fhat =
      mcSampleMean M' (fun k' ↦ (Fp k' - mcSampleMean M' Fp) *
        (Fhat k' - mcSampleMean M' Fhat)) := by
  have hM0 : (M' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum1 : ∑ k' ∈ range M', Fp k' = (M' : ℝ) * mcSampleMean M' Fp := by
    rw [mcSampleMean_apply, ← mul_assoc, mul_inv_cancel₀ hM0, one_mul]
  have hsum2 : ∑ k' ∈ range M', Fhat k' = (M' : ℝ) * mcSampleMean M' Fhat := by
    rw [mcSampleMean_apply, ← mul_assoc, mul_inv_cancel₀ hM0, one_mul]
  have hsum : ∑ k' ∈ range M', (Fp k' - mcSampleMean M' Fp) * (Fhat k' - mcSampleMean M' Fhat) =
      (∑ k' ∈ range M', Fp k' * Fhat k') -
        (M' : ℝ) * (mcSampleMean M' Fp * mcSampleMean M' Fhat) := by
    calc ∑ k' ∈ range M', (Fp k' - mcSampleMean M' Fp) * (Fhat k' - mcSampleMean M' Fhat)
        = ∑ k' ∈ range M', (Fp k' * Fhat k' - mcSampleMean M' Fhat * Fp k' -
            mcSampleMean M' Fp * Fhat k' + mcSampleMean M' Fp * mcSampleMean M' Fhat) :=
          sum_congr rfl fun k' _ ↦ by ring
      _ = (∑ k' ∈ range M', Fp k' * Fhat k') - mcSampleMean M' Fhat * (∑ k' ∈ range M', Fp k') -
            mcSampleMean M' Fp * (∑ k' ∈ range M', Fhat k') +
            (M' : ℝ) * (mcSampleMean M' Fp * mcSampleMean M' Fhat) := by
          simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
            nsmul_eq_mul]; ring
      _ = (∑ k' ∈ range M', Fp k' * Fhat k') -
            (M' : ℝ) * (mcSampleMean M' Fp * mcSampleMean M' Fhat) := by
          rw [hsum1, hsum2]; ring
  rw [cvSampleCov_apply]
  calc mcSampleMean M' (fun k' ↦ Fp k' * Fhat k') - mcSampleMean M' Fp * mcSampleMean M' Fhat
      = (M' : ℝ)⁻¹ * ((∑ k' ∈ range M', Fp k' * Fhat k') -
          (M' : ℝ) * (mcSampleMean M' Fp * mcSampleMean M' Fhat)) := by
        rw [mcSampleMean_apply, mul_sub, ← mul_assoc, inv_mul_cancel₀ hM0, one_mul]
    _ = mcSampleMean M' (fun k' ↦ (Fp k' - mcSampleMean M' Fp) *
          (Fhat k' - mcSampleMean M' Fhat)) := by
        rw [← hsum]; rfl

/-- Centered representation of `cvSampleVar` for $M' \ge 1$. -/
theorem cvSampleVar_eq_centered {M' : ℕ} (hM' : 1 ≤ M') (Fhat : ℕ → ℝ) :
    cvSampleVar M' Fhat =
      mcSampleMean M' (fun k' ↦ (Fhat k' - mcSampleMean M' Fhat) ^ 2) := by
  have h := cvSampleCov_eq_centered hM' Fhat Fhat
  simpa only [cvSampleCov_apply, cvSampleVar_apply, sq] using h

/-- Nonnegativity of `cvSampleVar` for every $M' \in \mathbb{N}$. -/
theorem cvSampleVar_nonneg (M' : ℕ) (Fhat : ℕ → ℝ) : 0 ≤ cvSampleVar M' Fhat := by
  rcases eq_or_ne M' 0 with rfl | hM0
  · simp [cvSampleVar_apply]
  · rw [cvSampleVar_eq_centered (Nat.one_le_iff_ne_zero.mpr hM0), mcSampleMean_apply]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M')) (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Empirical optimal control variate coefficient $\hat{\lambda}_{M'}^{h,h'}$ from Subsection
`subsec:optimcv`, guarded to return `1` when `cvSampleVar M' Fhat = 0`. -/
noncomputable def cvOptCoeff (M' : ℕ) (Fp Fhat : ℕ → ℝ) : ℝ :=
  if cvSampleVar M' Fhat = 0 then 1 else cvSampleCov M' Fp Fhat / cvSampleVar M' Fhat

/-- Definitional expansion of `cvOptCoeff`. -/
lemma cvOptCoeff_def (M' : ℕ) (Fp Fhat : ℕ → ℝ) :
    cvOptCoeff M' Fp Fhat =
      if cvSampleVar M' Fhat = 0 then 1 else cvSampleCov M' Fp Fhat / cvSampleVar M' Fhat := rfl

/-- Exact ratio formula for `cvOptCoeff` when `cvSampleVar M' Fhat ≠ 0`. -/
theorem cvOptCoeff_eq_div {M' : ℕ} {Fp Fhat : ℕ → ℝ} (hden : cvSampleVar M' Fhat ≠ 0) :
    cvOptCoeff M' Fp Fhat =
      (mcSampleMean M' (fun k' ↦ Fp k' * Fhat k') -
        mcSampleMean M' Fp * mcSampleMean M' Fhat) /
      (mcSampleMean M' (fun k' ↦ Fhat k' ^ 2) - (mcSampleMean M' Fhat) ^ 2) := by
  rw [cvOptCoeff_def]; split_ifs with h
  · exact absurd h hden
  · rfl

/-- Guard formula for `cvOptCoeff` when `cvSampleVar M' Fhat = 0`. -/
theorem cvOptCoeff_of_var_eq_zero {M' : ℕ} {Fp Fhat : ℕ → ℝ} (hden : cvSampleVar M' Fhat = 0) :
    cvOptCoeff M' Fp Fhat = 1 := by
  rw [cvOptCoeff_def]; split_ifs; rfl

/-- The optimal-coefficient control variate estimator $\hat{J}_{M,M'}^{h,h'}$ from Subsection
`subsec:optimcv`. -/
noncomputable def cvOptEstimator (M M' : ℕ) (Fcheck Fp Fhat : ℕ → ℝ) : ℝ :=
  cvEstimatorWithCoeff (cvOptCoeff M' Fp Fhat) M M' Fcheck Fp Fhat

/-- Definitional evaluation formula for `cvOptEstimator`. -/
@[simp, grind =]
lemma cvOptEstimator_apply (M M' : ℕ) (Fcheck Fp Fhat : ℕ → ℝ) :
    cvOptEstimator M M' Fcheck Fp Fhat =
      cvOptCoeff M' Fp Fhat * mcSampleMean M Fcheck +
        mcSampleMean M' (fun k' ↦ Fp k' - cvOptCoeff M' Fp Fhat * Fhat k') := rfl

/-- Empirical variance-minimization optimality of `cvOptCoeff`: for $M' \ge 1$ with nonzero
`cvSampleVar M' Fhat`, `lam = cvOptCoeff M' Fp Fhat` minimizes
`cvSampleVar M' (fun k' ↦ Fp k' - lam * Fhat k')` over all `lam : ℝ`. -/
theorem cvOptCoeff_minimizes_empirical_variance {M' : ℕ} (hM' : 1 ≤ M')
    {Fp Fhat : ℕ → ℝ} (hden : cvSampleVar M' Fhat ≠ 0) (lam : ℝ) :
    cvSampleVar M' (fun k' ↦ Fp k' - cvOptCoeff M' Fp Fhat * Fhat k') ≤
      cvSampleVar M' (fun k' ↦ Fp k' - lam * Fhat k') := by
  have hvar_pos : 0 < cvSampleVar M' Fhat :=
    lt_of_le_of_ne (cvSampleVar_nonneg M' Fhat) (Ne.symm hden)
  have hquad : ∀ l : ℝ, cvSampleVar M' (fun k' ↦ Fp k' - l * Fhat k') =
      cvSampleVar M' Fp - 2 * l * cvSampleCov M' Fp Fhat + l ^ 2 * cvSampleVar M' Fhat := by
    intro l
    rw [cvSampleVar_eq_centered hM', cvSampleVar_eq_centered hM', cvSampleCov_eq_centered hM',
      cvSampleVar_eq_centered hM']
    have hmean_lin : mcSampleMean M' (fun k' ↦ Fp k' - l * Fhat k') =
        mcSampleMean M' Fp - l * mcSampleMean M' Fhat := by
      rw [mcSampleMean_sub, mcSampleMean_const_mul]
    have hpt : (fun k' ↦ (Fp k' - l * Fhat k' -
        mcSampleMean M' (fun j ↦ Fp j - l * Fhat j)) ^ 2) =
        fun k' ↦ (Fp k' - mcSampleMean M' Fp) ^ 2 -
          2 * l * ((Fp k' - mcSampleMean M' Fp) * (Fhat k' - mcSampleMean M' Fhat)) +
          l ^ 2 * (Fhat k' - mcSampleMean M' Fhat) ^ 2 := by
      ext k'; rw [hmean_lin]; ring
    rw [hpt, mcSampleMean_add, mcSampleMean_sub, mcSampleMean_const_mul, mcSampleMean_const_mul]
  rw [hquad (cvOptCoeff M' Fp Fhat), hquad lam, cvOptCoeff_def]
  split_ifs with h
  · exact absurd h hden
  · have hdiff : (cvSampleVar M' Fp - 2 * lam * cvSampleCov M' Fp Fhat +
          lam ^ 2 * cvSampleVar M' Fhat) -
        (cvSampleVar M' Fp - 2 * (cvSampleCov M' Fp Fhat / cvSampleVar M' Fhat) *
            cvSampleCov M' Fp Fhat +
          (cvSampleCov M' Fp Fhat / cvSampleVar M' Fhat) ^ 2 * cvSampleVar M' Fhat) =
        cvSampleVar M' Fhat * (lam - cvSampleCov M' Fp Fhat / cvSampleVar M' Fhat) ^ 2 := by
      field_simp [hden]; ring
    linarith [mul_nonneg hvar_pos.le
      (sq_nonneg (lam - cvSampleCov M' Fp Fhat / cvSampleVar M' Fhat))]

/-- Bias identity for `cvEstimator`: when `M, M' ≥ 1`, all copies in each block have common
integrable marginals, and `IdentDistrib (F ∘ Xhat 0) (F ∘ Xcheck 0) P P`,
$\mathbb{E}[\hat{I}_{M,M'}^{h,h'}] - \mathbb{E}[F(X)] = \mathbb{E}[F(X'_0) - F(X)]$. -/
theorem estimatorBias_cvEstimator_eq {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M M' : ℕ} (hM : 1 ≤ M) (hM' : 1 ≤ M')
    {Xcheck Xp Xhat : ℕ → Ω → E} {X : Ω → E} {F : E → ℝ}
    (hFcheck0 : Integrable (fun ω ↦ F (Xcheck 0 ω)) P)
    (hFp0 : Integrable (fun ω ↦ F (Xp 0 ω)) P)
    (hFhat0 : Integrable (fun ω ↦ F (Xhat 0 ω)) P)
    (hFX : Integrable (fun ω ↦ F (X ω)) P)
    (hIdent_check : ∀ k < M,
      IdentDistrib (fun ω ↦ F (Xcheck k ω)) (fun ω ↦ F (Xcheck 0 ω)) P P)
    (hIdent_p : ∀ k' < M',
      IdentDistrib (fun ω ↦ F (Xp k' ω)) (fun ω ↦ F (Xp 0 ω)) P P)
    (hIdent_hat : ∀ k' < M',
      IdentDistrib (fun ω ↦ F (Xhat k' ω)) (fun ω ↦ F (Xhat 0 ω)) P P)
    (hIdent_hat_check :
      IdentDistrib (fun ω ↦ F (Xhat 0 ω)) (fun ω ↦ F (Xcheck 0 ω)) P P) :
    estimatorBias (fun ω ↦ cvEstimator M M' (fun k ↦ F (Xcheck k ω))
        (fun k' ↦ F (Xp k' ω)) (fun k' ↦ F (Xhat k' ω)))
      (∫ ω, F (X ω) ∂P) P = ∫ ω, (F (Xp 0 ω) - F (X ω)) ∂P := by
  have hcheck_int : ∀ k < M, Integrable (fun ω ↦ F (Xcheck k ω)) P :=
    fun k hk ↦ (hIdent_check k hk).symm.integrable_snd hFcheck0
  have hp_int : ∀ k' < M', Integrable (fun ω ↦ F (Xp k' ω)) P :=
    fun k' hk' ↦ (hIdent_p k' hk').symm.integrable_snd hFp0
  have hhat_int : ∀ k' < M', Integrable (fun ω ↦ F (Xhat k' ω)) P :=
    fun k' hk' ↦ (hIdent_hat k' hk').symm.integrable_snd hFhat0
  have hdiff_int : ∀ k' < M', Integrable (fun ω ↦ F (Xp k' ω) - F (Xhat k' ω)) P :=
    fun k' hk' ↦ (hp_int k' hk').sub (hhat_int k' hk')
  have hmean_check : ∀ k < M, ∫ ω, F (Xcheck k ω) ∂P = ∫ ω, F (Xcheck 0 ω) ∂P :=
    fun k hk ↦ (hIdent_check k hk).integral_eq
  have hmean_diff : ∀ k' < M', ∫ ω, (F (Xp k' ω) - F (Xhat k' ω)) ∂P =
      ∫ ω, F (Xp 0 ω) ∂P - ∫ ω, F (Xcheck 0 ω) ∂P := fun k' hk' ↦ by
    rw [integral_sub (hp_int k' hk') (hhat_int k' hk'), (hIdent_p k' hk').integral_eq,
      (hIdent_hat k' hk').integral_eq, hIdent_hat_check.integral_eq]
  rw [estimatorBias_apply]
  calc (∫ ω, cvEstimator M M' (fun k ↦ F (Xcheck k ω))
          (fun k' ↦ F (Xp k' ω)) (fun k' ↦ F (Xhat k' ω)) ∂P) - ∫ ω, F (X ω) ∂P
      = (∫ ω, mcSampleMean M (fun k ↦ F (Xcheck k ω)) ∂P +
          ∫ ω, mcSampleMean M' (fun k' ↦ F (Xp k' ω) - F (Xhat k' ω)) ∂P) -
          ∫ ω, F (X ω) ∂P := by
        rw [← integral_add (integrable_mcSampleMean hcheck_int)
          (integrable_mcSampleMean hdiff_int)]; rfl
    _ = ∫ ω, F (Xp 0 ω) ∂P - ∫ ω, F (X ω) ∂P := by
        rw [integral_mcSampleMean_eq hM hcheck_int hmean_check,
          integral_mcSampleMean_eq hM' hdiff_int hmean_diff]; ring
    _ = ∫ ω, (F (Xp 0 ω) - F (X ω)) ∂P := (integral_sub hFp0 hFX).symm

/-- `IdentDistrib`-on-`E` variant of `estimatorBias_cvEstimator_eq` for measurable `F : E → ℝ`. -/
theorem estimatorBias_cvEstimator_eq_of_identDistrib {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {M M' : ℕ} (hM : 1 ≤ M)
    (hM' : 1 ≤ M') {Xcheck Xp Xhat : ℕ → Ω → E} {X : Ω → E} {F : E → ℝ} (hF : Measurable F)
    (hFcheck0 : Integrable (fun ω ↦ F (Xcheck 0 ω)) P)
    (hFp0 : Integrable (fun ω ↦ F (Xp 0 ω)) P)
    (hFhat0 : Integrable (fun ω ↦ F (Xhat 0 ω)) P) (hFX : Integrable (fun ω ↦ F (X ω)) P)
    (hIdent_check : ∀ k < M, IdentDistrib (Xcheck k) (Xcheck 0) P P)
    (hIdent_p : ∀ k' < M', IdentDistrib (Xp k') (Xp 0) P P)
    (hIdent_hat : ∀ k' < M', IdentDistrib (Xhat k') (Xhat 0) P P)
    (hIdent_hat_check : IdentDistrib (Xhat 0) (Xcheck 0) P P) :
    estimatorBias (fun ω ↦ cvEstimator M M' (fun k ↦ F (Xcheck k ω))
        (fun k' ↦ F (Xp k' ω)) (fun k' ↦ F (Xhat k' ω)))
      (∫ ω, F (X ω) ∂P) P = ∫ ω, (F (Xp 0 ω) - F (X ω)) ∂P :=
  estimatorBias_cvEstimator_eq hM hM' hFcheck0 hFp0 hFhat0 hFX
    (fun k hk ↦ (hIdent_check k hk).comp hF) (fun k' hk' ↦ (hIdent_p k' hk').comp hF)
    (fun k' hk' ↦ (hIdent_hat k' hk').comp hF) (hIdent_hat_check.comp hF)

/-- Exact probability-space MSE identity for `cvEstimator`:
$\mathrm{MSE} = (\mathbb{E}[F(X'_0)] - \mathbb{E}[F(X)])^2 + \mathrm{Var}(F(\check{X}_0)) / M +
\mathrm{Var}(F(X'_0) - F(\hat{X}_0)) / M'$. -/
theorem meanSquaredError_cvEstimator_eq {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M M' : ℕ} (hM : 1 ≤ M) (hM' : 1 ≤ M')
    {Xcheck Xp Xhat : ℕ → Ω → E} {X : Ω → E} {F : E → ℝ}
    (hFcheck : ∀ k < M, MemLp (fun ω ↦ F (Xcheck k ω)) 2 P)
    (hFp : ∀ k' < M', MemLp (fun ω ↦ F (Xp k' ω)) 2 P)
    (hFhat : ∀ k' < M', MemLp (fun ω ↦ F (Xhat k' ω)) 2 P)
    (hFX : Integrable (fun ω ↦ F (X ω)) P)
    (hIdent_check : ∀ k < M,
      IdentDistrib (fun ω ↦ F (Xcheck k ω)) (fun ω ↦ F (Xcheck 0 ω)) P P)
    (hIdent_p : ∀ k' < M', IdentDistrib (fun ω ↦ F (Xp k' ω)) (fun ω ↦ F (Xp 0 ω)) P P)
    (hIdent_hat : ∀ k' < M', IdentDistrib (fun ω ↦ F (Xhat k' ω)) (fun ω ↦ F (Xhat 0 ω)) P P)
    (hIdent_hat_check : IdentDistrib (fun ω ↦ F (Xhat 0 ω)) (fun ω ↦ F (Xcheck 0 ω)) P P)
    (hvar_diff : ∀ k' < M', variance (fun ω ↦ F (Xp k' ω) - F (Xhat k' ω)) P =
      variance (fun ω ↦ F (Xp 0 ω) - F (Xhat 0 ω)) P)
    (hcov_check : ∀ i < M, ∀ j < M, i ≠ j →
      cov[fun ω ↦ F (Xcheck i ω), fun ω ↦ F (Xcheck j ω); P] = 0)
    (hcov_diff : ∀ i < M', ∀ j < M', i ≠ j →
      cov[fun ω ↦ F (Xp i ω) - F (Xhat i ω), fun ω ↦ F (Xp j ω) - F (Xhat j ω); P] = 0)
    (hcov_cross : ∀ k < M, ∀ k' < M',
      cov[fun ω ↦ F (Xcheck k ω), fun ω ↦ F (Xp k' ω) - F (Xhat k' ω); P] = 0) :
    meanSquaredError (fun ω ↦ cvEstimator M M' (fun k ↦ F (Xcheck k ω))
        (fun k' ↦ F (Xp k' ω)) (fun k' ↦ F (Xhat k' ω))) (∫ ω, F (X ω) ∂P) P =
      (∫ ω, F (Xp 0 ω) ∂P - ∫ ω, F (X ω) ∂P) ^ 2 +
        variance (fun ω ↦ F (Xcheck 0 ω)) P / (M : ℝ) +
        variance (fun ω ↦ F (Xp 0 ω) - F (Xhat 0 ω)) P / (M' : ℝ) := by
  let S₁ : Ω → ℝ := fun ω ↦ mcSampleMean M (fun k ↦ F (Xcheck k ω))
  let S₂ : Ω → ℝ := fun ω ↦ mcSampleMean M' (fun k' ↦ F (Xp k' ω) - F (Xhat k' ω))
  have hdiff_L2 : ∀ k' < M', MemLp (fun ω ↦ F (Xp k' ω) - F (Xhat k' ω)) 2 P :=
    fun k' hk' ↦ (hFp k' hk').sub (hFhat k' hk')
  have hS₁ : MemLp S₁ 2 P := memLp_mcSampleMean hFcheck
  have hS₂ : MemLp S₂ 2 P := memLp_mcSampleMean hdiff_L2
  have hcov_S : cov[S₁, S₂; P] = 0 := by
    rw [covariance_mcSampleMean_mcSampleMean hFcheck hdiff_L2]
    have hzero : ∑ k ∈ range M, ∑ k' ∈ range M',
        cov[fun ω ↦ F (Xcheck k ω), fun ω ↦ F (Xp k' ω) - F (Xhat k' ω); P] = 0 :=
      sum_eq_zero fun k hk ↦ sum_eq_zero fun k' hk' ↦
        hcov_cross k (mem_range.mp hk) k' (mem_range.mp hk')
    rw [hzero, mul_zero]
  have hvar_est : variance (fun ω ↦ S₁ ω + S₂ ω) P =
      variance (fun ω ↦ F (Xcheck 0 ω)) P / (M : ℝ) +
        variance (fun ω ↦ F (Xp 0 ω) - F (Xhat 0 ω)) P / (M' : ℝ) := by
    rw [variance_fun_add hS₁ hS₂, hcov_S, mul_zero, add_zero,
      variance_mcSampleMean_of_cov_eq_zero hM hFcheck (fun k hk ↦ (hIdent_check k hk).variance_eq)
        hcov_check,
      variance_mcSampleMean_of_cov_eq_zero hM' hdiff_L2 hvar_diff hcov_diff]
  have hbias := estimatorBias_cvEstimator_eq hM hM'
    ((hFcheck 0 (by omega)).integrable one_le_two) ((hFp 0 (by omega)).integrable one_le_two)
    ((hFhat 0 (by omega)).integrable one_le_two) hFX hIdent_check hIdent_p hIdent_hat
    hIdent_hat_check
  have hbias_sub : ∫ ω, (F (Xp 0 ω) - F (X ω)) ∂P =
      ∫ ω, F (Xp 0 ω) ∂P - ∫ ω, F (X ω) ∂P :=
    integral_sub ((hFp 0 (by omega)).integrable one_le_two) hFX
  have hS_eq : (fun ω ↦ cvEstimator M M' (fun k ↦ F (Xcheck k ω)) (fun k' ↦ F (Xp k' ω))
      (fun k' ↦ F (Xhat k' ω))) = S₁ + S₂ := rfl
  rw [hS_eq, meanSquaredError_eq_variance_add_estimatorBias_sq (hS₁.add hS₂) (∫ ω, F (X ω) ∂P)]
  change variance (fun ω ↦ S₁ ω + S₂ ω) P +
      (estimatorBias (fun ω ↦ cvEstimator M M' (fun k ↦ F (Xcheck k ω))
        (fun k' ↦ F (Xp k' ω)) (fun k' ↦ F (Xhat k' ω))) (∫ ω, F (X ω) ∂P) P) ^ 2 = _
  rw [hvar_est, hbias, hbias_sub]
  ring

/-- I.i.d.-block version of `meanSquaredError_cvEstimator_eq` matching `eq:defIMMp` in Subsection
`subsec:optimcv`. -/
theorem meanSquaredError_cvEstimator_eq_of_indepFun {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {M M' : ℕ} (hM : 1 ≤ M)
    (hM' : 1 ≤ M') {Xcheck Xp Xhat : ℕ → Ω → E} {X : Ω → E} {F : E → ℝ} (hF : Measurable F)
    (hFcheck0 : MemLp (fun ω ↦ F (Xcheck 0 ω)) 2 P)
    (hFp0 : MemLp (fun ω ↦ F (Xp 0 ω)) 2 P) (hFhat0 : MemLp (fun ω ↦ F (Xhat 0 ω)) 2 P)
    (hFX : Integrable (fun ω ↦ F (X ω)) P)
    (hIdent_check : ∀ k < M, IdentDistrib (Xcheck k) (Xcheck 0) P P)
    (hIdent_pair : ∀ k' < M',
      IdentDistrib (fun ω ↦ (Xp k' ω, Xhat k' ω)) (fun ω ↦ (Xp 0 ω, Xhat 0 ω)) P P)
    (hIdent_hat_check : IdentDistrib (Xhat 0) (Xcheck 0) P P)
    (hindep_check : Pairwise fun i j ↦ IndepFun (Xcheck i) (Xcheck j) P)
    (hindep_pair : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xp i ω, Xhat i ω)) (fun ω ↦ (Xp j ω, Xhat j ω)) P)
    (hindep_cross : ∀ k < M, ∀ k' < M', IndepFun (Xcheck k) (fun ω ↦ (Xp k' ω, Xhat k' ω)) P) :
    meanSquaredError (fun ω ↦ cvEstimator M M' (fun k ↦ F (Xcheck k ω))
        (fun k' ↦ F (Xp k' ω)) (fun k' ↦ F (Xhat k' ω))) (∫ ω, F (X ω) ∂P) P =
      (∫ ω, F (Xp 0 ω) ∂P - ∫ ω, F (X ω) ∂P) ^ 2 +
        variance (fun ω ↦ F (Xcheck 0 ω)) P / (M : ℝ) +
        variance (fun ω ↦ F (Xp 0 ω) - F (Xhat 0 ω)) P / (M' : ℝ) := by
  have hIdent_p : ∀ k' < M', IdentDistrib (Xp k') (Xp 0) P P :=
    fun k' hk' ↦ (hIdent_pair k' hk').comp measurable_fst
  have hIdent_hat : ∀ k' < M', IdentDistrib (Xhat k') (Xhat 0) P P :=
    fun k' hk' ↦ (hIdent_pair k' hk').comp measurable_snd
  have hFcheck : ∀ k < M, MemLp (fun ω ↦ F (Xcheck k ω)) 2 P :=
    fun k hk ↦ ((hIdent_check k hk).comp hF).symm.memLp_snd hFcheck0
  have hFp : ∀ k' < M', MemLp (fun ω ↦ F (Xp k' ω)) 2 P :=
    fun k' hk' ↦ ((hIdent_p k' hk').comp hF).symm.memLp_snd hFp0
  have hFhat : ∀ k' < M', MemLp (fun ω ↦ F (Xhat k' ω)) 2 P :=
    fun k' hk' ↦ ((hIdent_hat k' hk').comp hF).symm.memLp_snd hFhat0
  have hsub_meas : Measurable (fun p : E × E ↦ F p.1 - F p.2) :=
    (hF.comp measurable_fst).sub (hF.comp measurable_snd)
  refine meanSquaredError_cvEstimator_eq hM hM' hFcheck hFp hFhat hFX
    (fun k hk ↦ (hIdent_check k hk).comp hF) (fun k' hk' ↦ (hIdent_p k' hk').comp hF)
    (fun k' hk' ↦ (hIdent_hat k' hk').comp hF) (hIdent_hat_check.comp hF)
    (fun k' hk' ↦ ((hIdent_pair k' hk').comp hsub_meas).variance_eq)
    (fun i hi j hj hij ↦ ((hindep_check hij).comp hF hF).covariance_eq_zero
      (hFcheck i hi) (hFcheck j hj))
    (fun i hi j hj hij ↦ ((hindep_pair hij).comp hsub_meas hsub_meas).covariance_eq_zero
      ((hFp i hi).sub (hFhat i hi)) ((hFp j hj).sub (hFhat j hj)))
    (fun k hk k' hk' ↦ ((hindep_cross k hk k' hk').comp hF hsub_meas).covariance_eq_zero
      (hFcheck k hk) ((hFp k' hk').sub (hFhat k' hk')))

/-- Lipschitz + weak/strong-order MSE upper bound for `cvEstimator`:
$\mathrm{MSE} \le C_\alpha^2 (h')^{2\alpha} + V_0 / M +
2 L_F^2 (C_\beta^2 (h')^{2\beta} + C_\gamma^2 h^{2\gamma}) / M'$. -/
theorem meanSquaredError_cvEstimator_le {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P] {M M' : ℕ}
    (hM : 1 ≤ M) (hM' : 1 ≤ M') {Xcheck Xp Xhat : ℕ → Ω → E} {X : Ω → E} {F : E → ℝ}
    {L_F C_α C_β C_γ V₀ α β γ h h' : ℝ} (hL_F : 0 ≤ L_F) (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hLip : ∀ x y, |F x - F y| ≤ L_F * ‖x - y‖)
    (hFcheck : ∀ k < M, MemLp (fun ω ↦ F (Xcheck k ω)) 2 P)
    (hFp : ∀ k' < M', MemLp (fun ω ↦ F (Xp k' ω)) 2 P)
    (hFhat : ∀ k' < M', MemLp (fun ω ↦ F (Xhat k' ω)) 2 P)
    (hFX : Integrable (fun ω ↦ F (X ω)) P)
    (hint_p_err : Integrable (fun ω ↦ ‖Xp 0 ω - X ω‖ ^ 2) P)
    (hint_hat_err : Integrable (fun ω ↦ ‖Xhat 0 ω - X ω‖ ^ 2) P)
    (hIdent_check : ∀ k < M, IdentDistrib (fun ω ↦ F (Xcheck k ω)) (fun ω ↦ F (Xcheck 0 ω)) P P)
    (hIdent_p : ∀ k' < M', IdentDistrib (fun ω ↦ F (Xp k' ω)) (fun ω ↦ F (Xp 0 ω)) P P)
    (hIdent_hat : ∀ k' < M', IdentDistrib (fun ω ↦ F (Xhat k' ω)) (fun ω ↦ F (Xhat 0 ω)) P P)
    (hIdent_hat_check : IdentDistrib (fun ω ↦ F (Xhat 0 ω)) (fun ω ↦ F (Xcheck 0 ω)) P P)
    (hvar_diff : ∀ k' < M', variance (fun ω ↦ F (Xp k' ω) - F (Xhat k' ω)) P =
      variance (fun ω ↦ F (Xp 0 ω) - F (Xhat 0 ω)) P)
    (hcov_check : ∀ i < M, ∀ j < M, i ≠ j →
      cov[fun ω ↦ F (Xcheck i ω), fun ω ↦ F (Xcheck j ω); P] = 0)
    (hcov_diff : ∀ i < M', ∀ j < M', i ≠ j →
      cov[fun ω ↦ F (Xp i ω) - F (Xhat i ω), fun ω ↦ F (Xp j ω) - F (Xhat j ω); P] = 0)
    (hcov_cross : ∀ k < M, ∀ k' < M',
      cov[fun ω ↦ F (Xcheck k ω), fun ω ↦ F (Xp k' ω) - F (Xhat k' ω); P] = 0)
    (hweak : |∫ ω, F (Xp 0 ω) ∂P - ∫ ω, F (X ω) ∂P| ≤ C_α * h' ^ α)
    (hstrong_p : (∫ ω, ‖Xp 0 ω - X ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ C_β * h' ^ β)
    (hstrong_hat : (∫ ω, ‖Xhat 0 ω - X ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ C_γ * h ^ γ)
    (hV₀ : variance (fun ω ↦ F (Xcheck 0 ω)) P ≤ V₀) :
    meanSquaredError (fun ω ↦ cvEstimator M M' (fun k ↦ F (Xcheck k ω))
        (fun k' ↦ F (Xp k' ω)) (fun k' ↦ F (Xhat k' ω))) (∫ ω, F (X ω) ∂P) P ≤
      C_α ^ 2 * h' ^ (2 * α) + V₀ / (M : ℝ) +
        2 * L_F ^ 2 * (C_β ^ 2 * h' ^ (2 * β) + C_γ ^ 2 * h ^ (2 * γ)) / (M' : ℝ) := by
  rw [meanSquaredError_cvEstimator_eq hM hM' hFcheck hFp hFhat hFX hIdent_check hIdent_p
    hIdent_hat hIdent_hat_check hvar_diff hcov_check hcov_diff hcov_cross]
  have hbias_sq := sq_le_mul_rpow_two_of_abs_le hh' hweak
  have hp_sq := int_sq_le_of_sqrt_le (integral_nonneg fun _ ↦ sq_nonneg _) hh' hstrong_p
  have hhat_sq := int_sq_le_of_sqrt_le (integral_nonneg fun _ ↦ sq_nonneg _) hh hstrong_hat
  have hdiff_L2 : MemLp (fun ω ↦ F (Xp 0 ω) - F (Xhat 0 ω)) 2 P :=
    (hFp 0 (by omega)).sub (hFhat 0 (by omega))
  have hvar_diff_le : variance (fun ω ↦ F (Xp 0 ω) - F (Xhat 0 ω)) P ≤
      2 * L_F ^ 2 * (C_β ^ 2 * h' ^ (2 * β) + C_γ ^ 2 * h ^ (2 * γ)) := by
    have h1 := variance_le_expectation_sq hdiff_L2.aestronglyMeasurable
    have hpt : ∀ ω, (F (Xp 0 ω) - F (Xhat 0 ω)) ^ 2 ≤
        2 * L_F ^ 2 * (‖Xp 0 ω - X ω‖ ^ 2 + ‖Xhat 0 ω - X ω‖ ^ 2) := by
      intro ω
      have htri : ‖Xp 0 ω - Xhat 0 ω‖ ≤ ‖Xp 0 ω - X ω‖ + ‖Xhat 0 ω - X ω‖ := by
        simpa [norm_sub_rev (X ω) (Xhat 0 ω)] using
          norm_sub_le_norm_sub_add_norm_sub (Xp 0 ω) (X ω) (Xhat 0 ω)
      have hsq_lip : (F (Xp 0 ω) - F (Xhat 0 ω)) ^ 2 ≤
          L_F ^ 2 * (‖Xp 0 ω - X ω‖ + ‖Xhat 0 ω - X ω‖) ^ 2 := by
        rw [← sq_abs (F (Xp 0 ω) - F (Xhat 0 ω)), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((hLip (Xp 0 ω) (Xhat 0 ω)).trans (mul_le_mul_of_nonneg_left htri hL_F)) 2
      have h2ab : (‖Xp 0 ω - X ω‖ + ‖Xhat 0 ω - X ω‖) ^ 2 ≤
          2 * (‖Xp 0 ω - X ω‖ ^ 2 + ‖Xhat 0 ω - X ω‖ ^ 2) := by
        nlinarith [sq_nonneg (‖Xp 0 ω - X ω‖ - ‖Xhat 0 ω - X ω‖)]
      calc (F (Xp 0 ω) - F (Xhat 0 ω)) ^ 2
          ≤ L_F ^ 2 * (‖Xp 0 ω - X ω‖ + ‖Xhat 0 ω - X ω‖) ^ 2 := hsq_lip
        _ ≤ L_F ^ 2 * (2 * (‖Xp 0 ω - X ω‖ ^ 2 + ‖Xhat 0 ω - X ω‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h2ab (sq_nonneg L_F)
        _ = 2 * L_F ^ 2 * (‖Xp 0 ω - X ω‖ ^ 2 + ‖Xhat 0 ω - X ω‖ ^ 2) := by ring
    have h2 : ∫ ω, (F (Xp 0 ω) - F (Xhat 0 ω)) ^ 2 ∂P ≤
        2 * L_F ^ 2 * (∫ ω, ‖Xp 0 ω - X ω‖ ^ 2 ∂P + ∫ ω, ‖Xhat 0 ω - X ω‖ ^ 2 ∂P) := by
      have hmono := integral_mono hdiff_L2.integrable_sq
        ((hint_p_err.add hint_hat_err).const_mul (2 * L_F ^ 2)) hpt
      have heq : ∫ ω, 2 * L_F ^ 2 * (‖Xp 0 ω - X ω‖ ^ 2 + ‖Xhat 0 ω - X ω‖ ^ 2) ∂P =
          2 * L_F ^ 2 * (∫ ω, ‖Xp 0 ω - X ω‖ ^ 2 ∂P + ∫ ω, ‖Xhat 0 ω - X ω‖ ^ 2 ∂P) := by
        rw [integral_const_mul, integral_add hint_p_err hint_hat_err]
      exact hmono.trans_eq heq
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (add_le_add hp_sq hhat_sq) (by positivity)))
  exact add_le_add (add_le_add hbias_sq (div_le_div_of_nonneg_right hV₀ (Nat.cast_nonneg M)))
    (div_le_div_of_nonneg_right hvar_diff_le (Nat.cast_nonneg M'))

end ControlVariateEstimator

section CVOptimization

/-- Normalized control variate quadratic error bound
$(h')^{2\alpha} + M^{-1} + (h^{2\gamma} + (h')^{2\beta}) / M'$. -/
noncomputable def cvErrorBound (α β γ h h' M M' : ℝ) : ℝ :=
  h' ^ (2 * α) + 1 / M + (h ^ (2 * γ) + h' ^ (2 * β)) / M'

/-- Definitional expansion of `cvErrorBound`. -/
lemma cvErrorBound_def (α β γ h h' M M' : ℝ) :
    cvErrorBound α β γ h h' M M' = h' ^ (2 * α) + 1 / M + (h ^ (2 * γ) + h' ^ (2 * β)) / M' :=
  rfl

/-- Definitional evaluation formula for `cvErrorBound`. -/
@[simp, grind =]
lemma cvErrorBound_apply (α β γ h h' M M' : ℝ) :
    cvErrorBound α β γ h h' M M' = h' ^ (2 * α) + 1 / M + (h ^ (2 * γ) + h' ^ (2 * β)) / M' :=
  rfl

/-- Control variate computational cost $M / h + M' / h'$. -/
noncomputable def cvCost (h h' M M' : ℝ) : ℝ := M / h + M' / h'

/-- Definitional expansion of `cvCost`. -/
lemma cvCost_def (h h' M M' : ℝ) : cvCost h h' M M' = M / h + M' / h' := rfl

/-- Definitional evaluation formula for `cvCost`. -/
@[simp, grind =]
lemma cvCost_apply (h h' M M' : ℝ) : cvCost h h' M M' = M / h + M' / h' := rfl

/-- Optimal coarse time step $h = \mathcal{C}^{-1 / (4\alpha\gamma + 2\alpha + 1)}$
(`eq:cv_optimized_parameters`). -/
noncomputable def cvOptH (α γ C : ℝ) : ℝ := C ^ (-1 / (4 * α * γ + 2 * α + 1))

/-- Definitional evaluation formula for `cvOptH`. -/
@[simp, grind =]
lemma cvOptH_apply (α γ C : ℝ) : cvOptH α γ C = C ^ (-1 / (4 * α * γ + 2 * α + 1)) := rfl

/-- Optimal fine time step $h' = \mathcal{C}^{-(2\gamma + 1) / (4\alpha\gamma + 2\alpha + 1)}$
(`eq:cv_optimized_parameters`). -/
noncomputable def cvOptHp (α γ C : ℝ) : ℝ := C ^ (-(2 * γ + 1) / (4 * α * γ + 2 * α + 1))

/-- Definitional evaluation formula for `cvOptHp`. -/
@[simp, grind =]
lemma cvOptHp_apply (α γ C : ℝ) :
    cvOptHp α γ C = C ^ (-(2 * γ + 1) / (4 * α * γ + 2 * α + 1)) := rfl

/-- Optimal coarse sample count
$M = \mathcal{C}^{(4\alpha\gamma + 2\alpha) / (4\alpha\gamma + 2\alpha + 1)}$
(`eq:cv_optimized_parameters`). -/
noncomputable def cvOptM (α γ C : ℝ) : ℝ :=
  C ^ ((4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1))

/-- Definitional evaluation formula for `cvOptM`. -/
@[simp, grind =]
lemma cvOptM_apply (α γ C : ℝ) :
    cvOptM α γ C = C ^ ((4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) := rfl

/-- Optimal coupled sample count
$M' = \mathcal{C}^{(4\alpha\gamma + 2\alpha - 2\gamma) / (4\alpha\gamma + 2\alpha + 1)}$
(`eq:cv_optimized_parameters`). -/
noncomputable def cvOptMp (α γ C : ℝ) : ℝ :=
  C ^ ((4 * α * γ + 2 * α - 2 * γ) / (4 * α * γ + 2 * α + 1))

/-- Definitional evaluation formula for `cvOptMp`. -/
@[simp, grind =]
lemma cvOptMp_apply (α γ C : ℝ) :
    cvOptMp α γ C = C ^ ((4 * α * γ + 2 * α - 2 * γ) / (4 * α * γ + 2 * α + 1)) := rfl

/-- Discrete ceiling coarse sample count `⌈cvOptM α γ C⌉₊`. -/
noncomputable def cvOptMNat (α γ C : ℝ) : ℕ := ⌈cvOptM α γ C⌉₊

/-- Discrete ceiling coupled sample count `⌈cvOptMp α γ C⌉₊`. -/
noncomputable def cvOptMpNat (α γ C : ℝ) : ℕ := ⌈cvOptMp α γ C⌉₊

/-- Appendix `app:lag1` Remark 1: when $2\gamma + 1 > 0$, positivity of
$4\alpha\gamma + 2\alpha - 2\gamma$ is equivalent to $\alpha > \gamma / (2\gamma + 1)$. -/
theorem app_lag1_remark1_iff {α γ : ℝ} (hγ : 0 < 2 * γ + 1) :
    0 < 4 * α * γ + 2 * α - 2 * γ ↔ γ / (2 * γ + 1) < α := by
  rw [div_lt_iff₀ hγ]; constructor <;> intro h <;> linarith

/-- Appendix `app:lag1` Remark 2 ratio formula: for `0 < C`,
`(cvOptHp α γ C) ^ (2 * β) / (cvOptH α γ C) ^ (2 * γ) =
(cvOptH α γ C) ^ (4 * γ * β + 2 * β - 2 * γ)`. -/
theorem app_lag1_remark2_ratio_eq {α β γ C : ℝ} (hC : 0 < C) :
    (cvOptHp α γ C) ^ (2 * β) / (cvOptH α γ C) ^ (2 * γ) =
      (cvOptH α γ C) ^ (4 * γ * β + 2 * β - 2 * γ) := by
  rw [cvOptHp_apply, cvOptH_apply, ← Real.rpow_mul hC.le, ← Real.rpow_mul hC.le,
    ← Real.rpow_mul hC.le, ← Real.rpow_sub hC]
  congr 1; ring

/-- Under `β > γ / (2 * γ + 1)` and `C ≥ 1` (`α, γ > 0`),
`(cvOptHp α γ C) ^ (2 * β) ≤ (cvOptH α γ C) ^ (2 * γ)`. -/
theorem cvOptHp_rpow_le_cvOptH_rpow {α β γ C : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hβ : γ / (2 * γ + 1) < β) (hC : 1 ≤ C) :
    (cvOptHp α γ C) ^ (2 * β) ≤ (cvOptH α γ C) ^ (2 * γ) := by
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hH_pos : 0 < cvOptH α γ C := Real.rpow_pos_of_pos hC0 _
  have hH_le_one : cvOptH α γ C ≤ 1 := by
    rw [cvOptH_apply]
    exact Real.rpow_le_one_of_one_le_of_nonpos hC
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hexp_pos : 0 < 4 * γ * β + 2 * β - 2 * γ := by
    have h := (app_lag1_remark1_iff (by linarith)).mpr hβ; linarith
  have hratio : (cvOptHp α γ C) ^ (2 * β) / (cvOptH α γ C) ^ (2 * γ) ≤ 1 := by
    rw [app_lag1_remark2_ratio_eq hC0]
    exact Real.rpow_le_one hH_pos.le hH_le_one hexp_pos.le
  exact (div_le_one (Real.rpow_pos_of_pos hH_pos _)).mp hratio

/-- Asymptotic dominance in Appendix `app:lag1` Remark 2: under `β > γ / (2 * γ + 1)` and
`α, γ > 0`, `(cvOptHp α γ C) ^ (2 * β) / (cvOptH α γ C) ^ (2 * γ) → 0` as `C → ∞`. -/
theorem tendsto_cvOptHp_rpow_div_cvOptH_rpow_zero {α β γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hβ : γ / (2 * γ + 1) < β) :
    Tendsto (fun C ↦ (cvOptHp α γ C) ^ (2 * β) / (cvOptH α γ C) ^ (2 * γ)) atTop (𝓝 0) := by
  have hD : 0 < 4 * α * γ + 2 * α + 1 := by positivity
  have hexp_pos : 0 < 4 * γ * β + 2 * β - 2 * γ := by
    have h := (app_lag1_remark1_iff (by linarith)).mpr hβ; linarith
  let p : ℝ := -(4 * γ * β + 2 * β - 2 * γ) / (4 * α * γ + 2 * α + 1)
  have hp : p < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hexp_pos) hD
  have h_eq : ∀ᶠ C in atTop,
      (cvOptHp α γ C) ^ (2 * β) / (cvOptH α γ C) ^ (2 * γ) = C ^ p := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with C hC
    rw [app_lag1_remark2_ratio_eq hC, cvOptH_apply, ← Real.rpow_mul hC.le]
    congr 1; dsimp [p]; ring
  exact (tendsto_rpow_neg_atTop (neg_pos.mpr hp)).congr' (by
    filter_upwards [h_eq] with C hC; simpa [p] using hC.symm)

/-- Total computational cost of `(cvOptH, cvOptHp, cvOptM, cvOptMp)` equals `2 * C`. -/
theorem cvCost_cvOpt_eq {α γ C : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hC : 0 < C) :
    cvCost (cvOptH α γ C) (cvOptHp α γ C) (cvOptM α γ C) (cvOptMp α γ C) = 2 * C := by
  have hD : 4 * α * γ + 2 * α + 1 ≠ 0 := by positivity
  rw [cvCost_apply, cvOptH_apply, cvOptHp_apply, cvOptM_apply, cvOptMp_apply,
    ← Real.rpow_sub hC, ← Real.rpow_sub hC]
  have h1 : (4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1) - -1 / (4 * α * γ + 2 * α + 1) = 1 := by
    field_simp [hD]; ring
  have h2 : (4 * α * γ + 2 * α - 2 * γ) / (4 * α * γ + 2 * α + 1) -
      -(2 * γ + 1) / (4 * α * γ + 2 * α + 1) = 1 := by
    field_simp [hD]; ring
  rw [h1, h2, Real.rpow_one]; ring

/-- Discrete ceiling cost bound: when `α > γ / (2 * γ + 1)`, `γ > 0`, and `C ≥ 1`,
`cvCost (cvOptH α γ C) (cvOptHp α γ C) cvOptMNat cvOptMpNat ≤ 4 * C`. -/
theorem cvCost_cvOptNat_le {α γ C : ℝ} (hγ : 0 < γ) (hα : γ / (2 * γ + 1) < α)
    (hC : 1 ≤ C) :
    cvCost (cvOptH α γ C) (cvOptHp α γ C) (cvOptMNat α γ C : ℝ) (cvOptMpNat α γ C : ℝ) ≤
      4 * C := by
  have hα_pos : 0 < α := lt_trans (div_pos hγ (by linarith)) hα
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hH_pos : 0 < cvOptH α γ C := Real.rpow_pos_of_pos hC0 _
  have hHp_pos : 0 < cvOptHp α γ C := Real.rpow_pos_of_pos hC0 _
  have hD : 0 < 4 * α * γ + 2 * α + 1 := by positivity
  have hceil1 : (cvOptMNat α γ C : ℝ) ≤ cvOptM α γ C + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hC0.le _)).le
  have hceil2 : (cvOptMpNat α γ C : ℝ) ≤ cvOptMp α γ C + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hC0.le _)).le
  have hinv1 : (cvOptH α γ C)⁻¹ ≤ C := by
    rw [cvOptH_apply, ← Real.rpow_neg hC0.le]
    have hexp : -(-1 / (4 * α * γ + 2 * α + 1)) ≤ 1 := by
      rw [neg_div, neg_neg, div_le_one hD]; linarith [mul_nonneg hα_pos.le hγ.le]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC hexp
  have hinv2 : (cvOptHp α γ C)⁻¹ ≤ C := by
    rw [cvOptHp_apply, ← Real.rpow_neg hC0.le]
    have hnum_pos : 0 < 4 * α * γ + 2 * α - 2 * γ :=
      (app_lag1_remark1_iff (by linarith)).mpr hα
    have hexp : -(-(2 * γ + 1) / (4 * α * γ + 2 * α + 1)) ≤ 1 := by
      rw [neg_div, neg_neg, div_le_one hD]; linarith
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC hexp
  calc cvCost (cvOptH α γ C) (cvOptHp α γ C) (cvOptMNat α γ C : ℝ) (cvOptMpNat α γ C : ℝ)
      ≤ (cvOptM α γ C + 1) / cvOptH α γ C + (cvOptMp α γ C + 1) / cvOptHp α γ C :=
        add_le_add (div_le_div_of_nonneg_right hceil1 hH_pos.le)
          (div_le_div_of_nonneg_right hceil2 hHp_pos.le)
    _ = cvCost (cvOptH α γ C) (cvOptHp α γ C) (cvOptM α γ C) (cvOptMp α γ C) +
          (cvOptH α γ C)⁻¹ + (cvOptHp α γ C)⁻¹ := by
        rw [cvCost_apply, add_div, add_div, one_div, one_div]; ring
    _ ≤ 2 * C + C + C := add_le_add (add_le_add (cvCost_cvOpt_eq hα_pos hγ hC0).le hinv1) hinv2
    _ = 4 * C := by ring

/-- Proposition `prop:error` (attainment): under `α, β > γ / (2 * γ + 1)`, `γ > 0`, and `C ≥ 1`,
`cvErrorBound ≤ 4 * C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1))`. -/
theorem cvErrorBound_cvOpt_le {α β γ C : ℝ} (hγ : 0 < γ)
    (hα : γ / (2 * γ + 1) < α) (hβ : γ / (2 * γ + 1) < β) (hC : 1 ≤ C) :
    cvErrorBound α β γ (cvOptH α γ C) (cvOptHp α γ C) (cvOptM α γ C) (cvOptMp α γ C) ≤
      4 * C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) := by
  have hα_pos : 0 < α := lt_trans (div_pos hγ (by linarith)) hα
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hMp_pos : 0 < cvOptMp α γ C := Real.rpow_pos_of_pos hC0 _
  have ht1 : (cvOptHp α γ C) ^ (2 * α) =
      C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) := by
    rw [cvOptHp_apply, ← Real.rpow_mul hC0.le]; congr 1; ring
  have ht2 : 1 / cvOptM α γ C =
      C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) := by
    rw [cvOptM_apply, one_div, ← Real.rpow_neg hC0.le]; congr 1; ring
  have ht3 : (cvOptH α γ C) ^ (2 * γ) / cvOptMp α γ C =
      C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) := by
    rw [cvOptH_apply, cvOptMp_apply, ← Real.rpow_mul hC0.le, ← Real.rpow_sub hC0]; congr 1; ring
  have ht4 := div_le_div_of_nonneg_right (cvOptHp_rpow_le_cvOptH_rpow hα_pos hγ hβ hC) hMp_pos.le
  rw [cvErrorBound_apply, add_div, ht1, ht2]
  linarith [ht3, ht4]

/-- Discrete ceiling attainment for Proposition `prop:error`: with `M = ⌈cvOptM α γ C⌉₊` and
`M' = ⌈cvOptMp α γ C⌉₊`, both `M, M' ≥ 1`, `cvCost ≤ 4 * C`, and
`cvErrorBound ≤ 4 * C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1))`. -/
theorem cvErrorBound_cvOptNat_le {α β γ C : ℝ} (hγ : 0 < γ)
    (hα : γ / (2 * γ + 1) < α) (hβ : γ / (2 * γ + 1) < β) (hC : 1 ≤ C) :
    1 ≤ cvOptMNat α γ C ∧ 1 ≤ cvOptMpNat α γ C ∧
      cvErrorBound α β γ (cvOptH α γ C) (cvOptHp α γ C)
        (cvOptMNat α γ C : ℝ) (cvOptMpNat α γ C : ℝ) ≤
        4 * C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) ∧
      cvCost (cvOptH α γ C) (cvOptHp α γ C) (cvOptMNat α γ C : ℝ) (cvOptMpNat α γ C : ℝ) ≤
        4 * C := by
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hM_pos : 0 < cvOptM α γ C := Real.rpow_pos_of_pos hC0 _
  have hMp_pos : 0 < cvOptMp α γ C := Real.rpow_pos_of_pos hC0 _
  have hnum_nn : 0 ≤ (cvOptH α γ C) ^ (2 * γ) + (cvOptHp α γ C) ^ (2 * β) :=
    add_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hC0.le _) _)
      (Real.rpow_nonneg (Real.rpow_nonneg hC0.le _) _)
  have hle : cvErrorBound α β γ (cvOptH α γ C) (cvOptHp α γ C)
        (cvOptMNat α γ C : ℝ) (cvOptMpNat α γ C : ℝ) ≤
      cvErrorBound α β γ (cvOptH α γ C) (cvOptHp α γ C) (cvOptM α γ C) (cvOptMp α γ C) := by
    rw [cvErrorBound_apply, cvErrorBound_apply]
    exact add_le_add (add_le_add (le_refl _) (div_le_div_of_nonneg_left zero_le_one hM_pos
      (Nat.le_ceil _))) (div_le_div_of_nonneg_left hnum_nn hMp_pos (Nat.le_ceil _))
  exact ⟨Nat.ceil_pos.mpr hM_pos, Nat.ceil_pos.mpr hMp_pos,
    hle.trans (cvErrorBound_cvOpt_le hγ hα hβ hC), cvCost_cvOptNat_le hγ hα hC⟩

/-- Probability-space Proposition `prop:error` attainment: `cvEstimator` at
`(cvOptH, cvOptHp, cvOptMNat, cvOptMpNat)` achieves
`MSE ≤ K * (4 * C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)))` and `cvCost ≤ 4 * C`. -/
theorem meanSquaredError_cvEstimator_cvOptNat_le {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xcheck Xp Xhat : ℕ → Ω → E} {X : Ω → E} {F : E → ℝ}
    {L_F C_α C_β C_γ V₀ α β γ C : ℝ} (hL_F : 0 ≤ L_F) (hγ : 0 < γ)
    (hα : γ / (2 * γ + 1) < α) (hβ : γ / (2 * γ + 1) < β) (hC : 1 ≤ C)
    (hLip : ∀ x y, |F x - F y| ≤ L_F * ‖x - y‖)
    (hFcheck : ∀ k < cvOptMNat α γ C, MemLp (fun ω ↦ F (Xcheck k ω)) 2 P)
    (hFp : ∀ k' < cvOptMpNat α γ C, MemLp (fun ω ↦ F (Xp k' ω)) 2 P)
    (hFhat : ∀ k' < cvOptMpNat α γ C, MemLp (fun ω ↦ F (Xhat k' ω)) 2 P)
    (hFX : Integrable (fun ω ↦ F (X ω)) P)
    (hint_p_err : Integrable (fun ω ↦ ‖Xp 0 ω - X ω‖ ^ 2) P)
    (hint_hat_err : Integrable (fun ω ↦ ‖Xhat 0 ω - X ω‖ ^ 2) P)
    (hIdent_check : ∀ k < cvOptMNat α γ C,
      IdentDistrib (fun ω ↦ F (Xcheck k ω)) (fun ω ↦ F (Xcheck 0 ω)) P P)
    (hIdent_p : ∀ k' < cvOptMpNat α γ C,
      IdentDistrib (fun ω ↦ F (Xp k' ω)) (fun ω ↦ F (Xp 0 ω)) P P)
    (hIdent_hat : ∀ k' < cvOptMpNat α γ C,
      IdentDistrib (fun ω ↦ F (Xhat k' ω)) (fun ω ↦ F (Xhat 0 ω)) P P)
    (hIdent_hat_check : IdentDistrib (fun ω ↦ F (Xhat 0 ω)) (fun ω ↦ F (Xcheck 0 ω)) P P)
    (hvar_diff : ∀ k' < cvOptMpNat α γ C,
      variance (fun ω ↦ F (Xp k' ω) - F (Xhat k' ω)) P =
        variance (fun ω ↦ F (Xp 0 ω) - F (Xhat 0 ω)) P)
    (hcov_check : ∀ i < cvOptMNat α γ C, ∀ j < cvOptMNat α γ C, i ≠ j →
      cov[fun ω ↦ F (Xcheck i ω), fun ω ↦ F (Xcheck j ω); P] = 0)
    (hcov_diff : ∀ i < cvOptMpNat α γ C, ∀ j < cvOptMpNat α γ C, i ≠ j →
      cov[fun ω ↦ F (Xp i ω) - F (Xhat i ω), fun ω ↦ F (Xp j ω) - F (Xhat j ω); P] = 0)
    (hcov_cross : ∀ k < cvOptMNat α γ C, ∀ k' < cvOptMpNat α γ C,
      cov[fun ω ↦ F (Xcheck k ω), fun ω ↦ F (Xp k' ω) - F (Xhat k' ω); P] = 0)
    (hweak : |∫ ω, F (Xp 0 ω) ∂P - ∫ ω, F (X ω) ∂P| ≤ C_α * (cvOptHp α γ C) ^ α)
    (hstrong_p : (∫ ω, ‖Xp 0 ω - X ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ C_β * (cvOptHp α γ C) ^ β)
    (hstrong_hat : (∫ ω, ‖Xhat 0 ω - X ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ C_γ * (cvOptH α γ C) ^ γ)
    (hV₀ : variance (fun ω ↦ F (Xcheck 0 ω)) P ≤ V₀) :
    meanSquaredError (fun ω ↦ cvEstimator (cvOptMNat α γ C) (cvOptMpNat α γ C)
        (fun k ↦ F (Xcheck k ω)) (fun k' ↦ F (Xp k' ω)) (fun k' ↦ F (Xhat k' ω)))
      (∫ ω, F (X ω) ∂P) P ≤
      max (C_α ^ 2) (max V₀ (2 * L_F ^ 2 * max (C_β ^ 2) (C_γ ^ 2))) *
        (4 * C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1))) ∧
      cvCost (cvOptH α γ C) (cvOptHp α γ C) (cvOptMNat α γ C : ℝ) (cvOptMpNat α γ C : ℝ) ≤
        4 * C := by
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hH_nn : 0 ≤ cvOptH α γ C := Real.rpow_nonneg hC0.le _
  have hHp_nn : 0 ≤ cvOptHp α γ C := Real.rpow_nonneg hC0.le _
  obtain ⟨hM_pos, hMp_pos, hbound, hcost⟩ := cvErrorBound_cvOptNat_le (β := β) hγ hα hβ hC
  have hmse := meanSquaredError_cvEstimator_le hM_pos hMp_pos hL_F hH_nn hHp_nn hLip
    hFcheck hFp hFhat hFX hint_p_err hint_hat_err hIdent_check hIdent_p hIdent_hat
    hIdent_hat_check hvar_diff hcov_check hcov_diff hcov_cross hweak hstrong_p hstrong_hat hV₀
  let K : ℝ := max (C_α ^ 2) (max V₀ (2 * L_F ^ 2 * max (C_β ^ 2) (C_γ ^ 2)))
  have hK1 : C_α ^ 2 ≤ K := le_max_left _ _
  have hK2 : V₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : 2 * L_F ^ 2 * max (C_β ^ 2) (C_γ ^ 2) ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hK_nn : 0 ≤ K := (sq_nonneg C_α).trans hK1
  have hM'_pos : (0 : ℝ) < (cvOptMpNat α γ C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_posR : (0 : ℝ) < (cvOptMNat α γ C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm1 : C_α ^ 2 * (cvOptHp α γ C) ^ (2 * α) ≤ K * (cvOptHp α γ C) ^ (2 * α) :=
    mul_le_mul_of_nonneg_right hK1 (Real.rpow_nonneg hHp_nn _)
  have hterm2 : V₀ / (cvOptMNat α γ C : ℝ) ≤ K * (1 / (cvOptMNat α γ C : ℝ)) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right hK2 hM_posR.le
  have hterm3 : 2 * L_F ^ 2 * (C_β ^ 2 * (cvOptHp α γ C) ^ (2 * β) +
        C_γ ^ 2 * (cvOptH α γ C) ^ (2 * γ)) / (cvOptMpNat α γ C : ℝ) ≤
      K * (((cvOptH α γ C) ^ (2 * γ) + (cvOptHp α γ C) ^ (2 * β)) /
        (cvOptMpNat α γ C : ℝ)) := by
    rw [mul_div_assoc]
    have hnum : 2 * L_F ^ 2 * (C_β ^ 2 * (cvOptHp α γ C) ^ (2 * β) +
          C_γ ^ 2 * (cvOptH α γ C) ^ (2 * γ)) ≤
        K * ((cvOptH α γ C) ^ (2 * γ) + (cvOptHp α γ C) ^ (2 * β)) := by
      calc 2 * L_F ^ 2 * (C_β ^ 2 * (cvOptHp α γ C) ^ (2 * β) +
              C_γ ^ 2 * (cvOptH α γ C) ^ (2 * γ))
          ≤ 2 * L_F ^ 2 * (max (C_β ^ 2) (C_γ ^ 2) * (cvOptHp α γ C) ^ (2 * β) +
              max (C_β ^ 2) (C_γ ^ 2) * (cvOptH α γ C) ^ (2 * γ)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
            · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hHp_nn _)
            · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hH_nn _)
        _ = (2 * L_F ^ 2 * max (C_β ^ 2) (C_γ ^ 2)) *
              ((cvOptH α γ C) ^ (2 * γ) + (cvOptHp α γ C) ^ (2 * β)) := by ring
        _ ≤ K * ((cvOptH α γ C) ^ (2 * γ) + (cvOptHp α γ C) ^ (2 * β)) :=
            mul_le_mul_of_nonneg_right hK3
              (add_nonneg (Real.rpow_nonneg hH_nn _) (Real.rpow_nonneg hHp_nn _))
    simpa [mul_div_assoc] using div_le_div_of_nonneg_right hnum hM'_pos.le
  have hcomb : C_α ^ 2 * (cvOptHp α γ C) ^ (2 * α) + V₀ / (cvOptMNat α γ C : ℝ) +
      2 * L_F ^ 2 * (C_β ^ 2 * (cvOptHp α γ C) ^ (2 * β) +
        C_γ ^ 2 * (cvOptH α γ C) ^ (2 * γ)) / (cvOptMpNat α γ C : ℝ) ≤
      K * cvErrorBound α β γ (cvOptH α γ C) (cvOptHp α γ C)
        (cvOptMNat α γ C : ℝ) (cvOptMpNat α γ C : ℝ) := by
    rw [cvErrorBound_apply]
    exact (add_le_add (add_le_add hterm1 hterm2) hterm3).trans_eq (by ring)
  exact ⟨hmse.trans (hcomb.trans (mul_le_mul_of_nonneg_left hbound hK_nn)), hcost⟩

/-- Global weighted AM--GM optimality lower bound:
for ANY `h, h', M, M' > 0` with `M / h + M' / h' ≤ C` and `α, γ > 0`,
`C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) ≤ cvErrorBound α β γ h h' M M'`. -/
theorem cvErrorBound_ge {α β γ C h h' M M' : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hh : 0 < h) (hh' : 0 < h') (hM : 0 < M) (hM' : 0 < M')
    (hcost : M / h + M' / h' ≤ C) :
    1 * C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) ≤
      cvErrorBound α β γ h h' M M' := by
  let D : ℝ := 4 * α * γ + 2 * α + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let w₁ : ℝ := 1 / D
  let w₂ : ℝ := 4 * α * γ / D
  let w₃ : ℝ := 2 * α / D
  have hw_sum : w₁ + w₂ + w₃ = 1 := by dsimp [w₁, w₂, w₃, D]; field_simp [hD.ne']; ring
  let p₁ : ℝ := h' ^ (2 * α)
  let p₂ : ℝ := 1 / M
  let p₃ : ℝ := h ^ (2 * γ) / M'
  have ham := Real.geom_mean_le_arith_mean3_weighted (p₁ := p₁) (p₂ := p₂) (p₃ := p₃)
    (div_nonneg zero_le_one hD.le) (div_nonneg (by positivity) hD.le)
    (div_nonneg (by positivity) hD.le) (Real.rpow_nonneg hh'.le _)
    (one_div_nonneg.mpr hM.le) (div_nonneg (Real.rpow_nonneg hh.le _) hM'.le) hw_sum
  have hle_sum : w₁ * p₁ + w₂ * p₂ + w₃ * p₃ ≤ p₁ + p₂ + p₃ := by
    have h1 : w₁ ≤ 1 := (div_le_one hD).mpr (by dsimp [D]; linarith [mul_nonneg hα.le hγ.le])
    have h2 : w₂ ≤ 1 := (div_le_one hD).mpr (by dsimp [D]; linarith)
    have h3 : w₃ ≤ 1 := (div_le_one hD).mpr (by dsimp [D]; linarith [mul_nonneg hα.le hγ.le])
    nlinarith [Real.rpow_nonneg hh'.le (2 * α), one_div_nonneg.mpr hM.le,
      div_nonneg (Real.rpow_nonneg hh.le (2 * γ)) hM'.le]
  have hA_pow : C ^ (-4 * α * γ / D) ≤ (M / h) ^ (-4 * α * γ / D) :=
    Real.rpow_le_rpow_of_nonpos (div_pos hM hh)
      (le_trans (le_add_of_nonneg_right (div_nonneg hM'.le hh'.le)) hcost)
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hD.le)
  have hB_pow : C ^ (-2 * α / D) ≤ (M' / h') ^ (-2 * α / D) :=
    Real.rpow_le_rpow_of_nonpos (div_pos hM' hh')
      (le_trans (le_add_of_nonneg_left (div_nonneg hM.le hh.le)) hcost)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le)
  have hprod : (M / h) ^ (-4 * α * γ / D) * (M' / h') ^ (-2 * α / D) =
      p₁ ^ w₁ * p₂ ^ w₂ * p₃ ^ w₃ := by
    have hA : (M / h) ^ (-4 * α * γ / D) = M ^ (-4 * α * γ / D) * h ^ (4 * α * γ / D) := by
      rw [Real.div_rpow hM.le hh.le, div_eq_mul_inv, ← Real.rpow_neg hh.le]; congr 2; ring
    have hB : (M' / h') ^ (-2 * α / D) = M' ^ (-2 * α / D) * h' ^ (2 * α / D) := by
      rw [Real.div_rpow hM'.le hh'.le, div_eq_mul_inv, ← Real.rpow_neg hh'.le]; congr 2; ring
    have hp1 : p₁ ^ w₁ = h' ^ (2 * α / D) := by
      dsimp [p₁, w₁]; rw [← Real.rpow_mul hh'.le]; congr 1; ring
    have hp2 : p₂ ^ w₂ = M ^ (-4 * α * γ / D) := by
      dsimp [p₂, w₂]; rw [one_div, Real.inv_rpow hM.le, ← Real.rpow_neg hM.le]; congr 1; ring
    have hp3 : p₃ ^ w₃ = h ^ (4 * α * γ / D) * M' ^ (-2 * α / D) := by
      dsimp [p₃, w₃]
      rw [Real.div_rpow (Real.rpow_nonneg hh.le _) hM'.le, div_eq_mul_inv,
        ← Real.rpow_mul hh.le, ← Real.rpow_neg hM'.le]
      have e1 : 2 * γ * (2 * α / D) = 4 * α * γ / D := by ring
      have e2 : -(2 * α / D) = -2 * α / D := by ring
      rw [e1, e2]
    rw [hA, hB, hp1, hp2, hp3]; ring
  have hdrop : p₁ + p₂ + p₃ ≤ cvErrorBound α β γ h h' M M' := by
    change h' ^ (2 * α) + 1 / M + h ^ (2 * γ) / M' ≤
      h' ^ (2 * α) + 1 / M + (h ^ (2 * γ) + h' ^ (2 * β)) / M'
    rw [add_div]
    linarith [div_nonneg (Real.rpow_nonneg hh'.le (2 * β)) hM'.le]
  have hC0 : 0 < C := lt_of_lt_of_le (add_pos (div_pos hM hh) (div_pos hM' hh')) hcost
  have hC_split : C ^ (-(4 * α * γ + 2 * α) / D) =
      C ^ (-4 * α * γ / D) * C ^ (-2 * α / D) := by
    rw [← Real.rpow_add hC0]; congr 1; ring
  rw [one_mul, hC_split]
  calc C ^ (-4 * α * γ / D) * C ^ (-2 * α / D)
      ≤ (M / h) ^ (-4 * α * γ / D) * (M' / h') ^ (-2 * α / D) :=
        mul_le_mul hA_pow hB_pow (Real.rpow_nonneg hC0.le _)
          (Real.rpow_nonneg (div_pos hM hh).le _)
    _ = p₁ ^ w₁ * p₂ ^ w₂ * p₃ ^ w₃ := hprod
    _ ≤ w₁ * p₁ + w₂ * p₂ + w₃ * p₃ := ham
    _ ≤ p₁ + p₂ + p₃ := hle_sum
    _ ≤ cvErrorBound α β γ h h' M M' := hdrop

/-- Specialization of Proposition `prop:error` to Euler--Maruyama ($\alpha = 1, \beta = 1/2,
\gamma = 1$): optimal error rate exponent $-6 / 7$. -/
theorem cvOpt_euler_parabola_exponent :
    -(4 * (1 : ℝ) * 1 + 2 * 1) / (4 * 1 * 1 + 2 * 1 + 1) = -6 / 7 := by norm_num

/-- Concrete Euler--Maruyama + parabola error bound $\le 4 \mathcal{C}^{-6/7}$ for $\mathcal{C} \ge
1$. -/
theorem cvErrorBound_euler_parabola_le {C : ℝ} (hC : 1 ≤ C) :
    cvErrorBound 1 (1 / 2) 1 (cvOptH 1 1 C) (cvOptHp 1 1 C) (cvOptM 1 1 C) (cvOptMp 1 1 C) ≤
      4 * C ^ (-6 / 7 : ℝ) := by
  convert cvErrorBound_cvOpt_le (α := 1) (β := 1 / 2) (γ := 1) (C := C)
    one_pos (by norm_num) (by norm_num) hC using 2; norm_num

/-- Specialization of Proposition `prop:error` to SRA1 ($\alpha = 2, \beta = 3/2, \gamma = 1$):
optimal error rate exponent $-12 / 13$. -/
theorem cvOpt_sra1_parabola_exponent :
    -(4 * (2 : ℝ) * 1 + 2 * 2) / (4 * 2 * 1 + 2 * 2 + 1) = -12 / 13 := by norm_num

/-- Concrete SRA1 + parabola error bound $\le 4 \mathcal{C}^{-12/13}$ for $\mathcal{C} \ge 1$. -/
theorem cvErrorBound_sra1_parabola_le {C : ℝ} (hC : 1 ≤ C) :
    cvErrorBound 2 (3 / 2) 1 (cvOptH 2 1 C) (cvOptHp 2 1 C) (cvOptM 2 1 C) (cvOptMp 2 1 C) ≤
      4 * C ^ (-12 / 13 : ℝ) := by
  convert cvErrorBound_cvOpt_le (α := 2) (β := 3 / 2) (γ := 1) (C := C)
    one_pos (by norm_num) (by norm_num) hC using 2; norm_num

/-- Strict complexity exponent advantage over standard Monte Carlo using the primary scheme
($2\alpha / (2\alpha + 1) < (4\alpha\gamma + 2\alpha) / (4\alpha\gamma + 2\alpha + 1)$). -/
theorem stdMC_exponent_lt_cv_exponent {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    2 * α / (2 * α + 1) < (4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1) := by
  rw [div_lt_div_iff₀ (by linarith) (by positivity)]
  nlinarith [mul_pos hα hγ]

/-- Strict complexity exponent advantage over standard Monte Carlo using the secondary scheme
alone ($2\gamma / (2\gamma + 1) < (4\alpha\gamma + 2\alpha) / (4\alpha\gamma + 2\alpha + 1)$
when $\alpha > \gamma / (2\gamma + 1)$). -/
theorem secondary_stdMC_exponent_lt_cv_exponent {α γ : ℝ} (hγ : 0 < γ)
    (hα : γ / (2 * γ + 1) < α) :
    2 * γ / (2 * γ + 1) < (4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1) := by
  have hα_pos : 0 < α := lt_trans (div_pos hγ (by linarith)) hα
  have hnum_pos : 0 < 4 * α * γ + 2 * α - 2 * γ :=
    (app_lag1_remark1_iff (by linarith)).mpr hα
  rw [div_lt_div_iff₀ (by linarith) (by positivity)]
  linarith

/-- Strict asymptotic cost-decay rate dominance over primary standard Monte Carlo for `C > 1`. -/
theorem cv_rate_lt_stdMC_rate {α γ C : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hC : 1 < C) :
    C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) < C ^ (-2 * α / (2 * α + 1)) := by
  refine Real.rpow_lt_rpow_of_exponent_lt hC ?_
  have hlt := stdMC_exponent_lt_cv_exponent hα hγ
  have h1 : -(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1) =
      -((4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) := by ring
  have h2 : -2 * α / (2 * α + 1) = -(2 * α / (2 * α + 1)) := by ring
  linarith

/-- Strict asymptotic cost-decay rate dominance over secondary standard Monte Carlo for `C > 1`.
-/
theorem cv_rate_lt_secondary_stdMC_rate {α γ C : ℝ} (hγ : 0 < γ)
    (hα : γ / (2 * γ + 1) < α) (hC : 1 < C) :
    C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) < C ^ (-2 * γ / (2 * γ + 1)) := by
  refine Real.rpow_lt_rpow_of_exponent_lt hC ?_
  have hlt := secondary_stdMC_exponent_lt_cv_exponent hγ hα
  have h1 : -(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1) =
      -((4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) := by ring
  have h2 : -2 * γ / (2 * γ + 1) = -(2 * γ / (2 * γ + 1)) := by ring
  linarith

end CVOptimization

end Papers.arxiv_2511_08021
