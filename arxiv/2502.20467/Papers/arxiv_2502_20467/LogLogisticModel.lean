module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María González-Calderón, María Jaenada,
   Leandro Pardo, "Robust statistical inference for accelerated life-tests with one-shot devices
   under log-logistic distributions", arXiv:2502.20467, https://arxiv.org/abs/2502.20467.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.LogLogistic.Basic
public import TauCeti.Probability.Distributions.LogLogistic.Moments

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Log-Logistic Accelerated Life-Test Model and Likelihood Divergence

This module formalizes Section 2 and the analytical identities of Section 6 of González-Calderón,
Jaenada, and Pardo (`arXiv:2502.20467`) on top of `TauCeti.Probability.logLogisticMeasure`:

1. **Parameter space and log-linear link**: `ParamSpace J` as
   `EuclideanSpace ℝ (Fin (J + 1) ⊕ Fin (J + 1))`, coordinate extractors `aParam` / `bParam`, and
   the log-linear stress links `logLinearAlpha` and `logLinearBeta`.
2. **Log-logistic density, CDF, survival, hazard, and unimodality**: exact algebraic matches to
   `TauCeti.Probability.logLogisticPDFReal` and `TauCeti.Probability.logLogisticMeasure`,
   antitonicity of the hazard rate for `0 < β ≤ 1`, and strict unimodality with unique global
   maximum at `t = α * (β - 1) ^ (1 / β)` for `1 < β`.
3. **One-shot device likelihood and weighted Kullback–Leibler divergence**: `modelFailureProb`,
   `modelSurvivalProb`, `empFailureProp`, `altLikelihood`, `bernoulliKL`, `weightedKL`, and the
   exact relation `WD_KL(θ) = c - (1 / K) * log L(θ)`.
4. **Fréchet derivative of the failure probability and mean lifetime**: exact gradient
   `modelFailureGrad` and `HasFDerivAt` for `modelFailureProb`, plus the trigonometric mean
   lifetime formula `α * (π / β) / sin (π / β)` for `1 < β`.

## Main declarations

* `Papers.arxiv_2502_20467.ParamSpace`, `aParam`, `bParam`, `logLinearAlpha`, `logLinearBeta`.
* `Papers.arxiv_2502_20467.logLogisticHazard`, `antitoneOn_logLogisticHazard_of_le_one`,
  `strictMonoOn_logLogisticHazard_Ioc`, `strictAntiOn_logLogisticHazard_Ici`,
  `logLogisticHazard_le_peak`.
* `Papers.arxiv_2502_20467.modelFailureProb`, `modelSurvivalProb`, `altLikelihood`,
  `bernoulliKL`, `weightedKL`, `weightedKL_eq_sub_inv_mul_log_altLikelihood`,
  `isMaxOn_log_altLikelihood_iff_isMinOn_weightedKL`.
* `Papers.arxiv_2502_20467.modelFailureGrad`, `hasFDerivAt_modelFailureProb`,
  `logLogisticMean_eq_pi_div_sin`.

## Source correspondence

* Section 2: `\label{eq:Fdensity}`, `\label{eq:relacion_wdkl}`.
* Appendix A.3: `\label{eq:derFaj}`, `\label{eq:derFbj}`.
* Section 6.2: mean lifetime formula `E[T_{ik}] = (α_i * π / β_i) / sin(π / β_i)`.

## Formalization Notes

* In Section 2 (before the log-linear link equations), the paper states that for `β_i > 1` the
  hazard rate attains its maximum at `((α_i - 1) / β_i) ^ (1 / α_i)`. The true unique global
  maximizer on `(0, ∞)` is `α_i * (β_i - 1) ^ (1 / β_i)` (`logLogisticHazard_le_peak`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2502_20467

/-! ### 1. Parameter Space and Log-Linear Stress Link -/

section ParamSpace

/-- Parameter space `ℝ^{2(J+1)}` for the log-linear accelerated life-test model with `J` stress
factors (plus intercept `j = 0`), indexed by `Fin (J + 1) ⊕ Fin (J + 1)`. -/
abbrev ParamSpace (J : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (J + 1) ⊕ Fin (J + 1))

/-- Scale regression coefficients `a_0, ..., a_J` extracted from `θ : ParamSpace J`. -/
def aParam {J : ℕ} (θ : ParamSpace J) (j : Fin (J + 1)) : ℝ :=
  θ (Sum.inl j)

/-- Shape regression coefficients `b_0, ..., b_J` extracted from `θ : ParamSpace J`. -/
def bParam {J : ℕ} (θ : ParamSpace J) (j : Fin (J + 1)) : ℝ :=
  θ (Sum.inr j)

/-- Unfolding lemma for `aParam`. -/
theorem aParam_def {J : ℕ} (θ : ParamSpace J) (j : Fin (J + 1)) :
    aParam θ j = θ (Sum.inl j) := rfl

/-- Unfolding lemma for `bParam`. -/
theorem bParam_def {J : ℕ} (θ : ParamSpace J) (j : Fin (J + 1)) :
    bParam θ j = θ (Sum.inr j) := rfl

/-- Evaluation of `aParam` on a `WithLp.toLp 2` sum-indexed vector. -/
@[simp, grind =]
theorem aParam_toLp {J : ℕ} (f : Fin (J + 1) ⊕ Fin (J + 1) → ℝ) (j : Fin (J + 1)) :
    aParam (toLp 2 f) j = f (Sum.inl j) := rfl

/-- Evaluation of `bParam` on a `WithLp.toLp 2` sum-indexed vector. -/
@[simp, grind =]
theorem bParam_toLp {J : ℕ} (f : Fin (J + 1) ⊕ Fin (J + 1) → ℝ) (j : Fin (J + 1)) :
    bParam (toLp 2 f) j = f (Sum.inr j) := rfl

/-- Construct a `ParamSpace J` parameter vector from separate `a` and `b` coefficient tuples. -/
def mkParam {J : ℕ} (a b : Fin (J + 1) → ℝ) : ParamSpace J :=
  toLp 2 (Sum.elim a b)

/-- Unfolding lemma for `mkParam`. -/
theorem mkParam_def {J : ℕ} (a b : Fin (J + 1) → ℝ) :
    mkParam a b = toLp 2 (Sum.elim a b) := rfl

@[simp, grind =]
theorem aParam_mkParam {J : ℕ} (a b : Fin (J + 1) → ℝ) (j : Fin (J + 1)) :
    aParam (mkParam a b) j = a j := rfl

@[simp, grind =]
theorem bParam_mkParam {J : ℕ} (a b : Fin (J + 1) → ℝ) (j : Fin (J + 1)) :
    bParam (mkParam a b) j = b j := rfl

@[simp, grind =]
theorem mkParam_apply_inl {J : ℕ} (a b : Fin (J + 1) → ℝ) (j : Fin (J + 1)) :
    mkParam a b (Sum.inl j) = a j := rfl

@[simp, grind =]
theorem mkParam_apply_inr {J : ℕ} (a b : Fin (J + 1) → ℝ) (j : Fin (J + 1)) :
    mkParam a b (Sum.inr j) = b j := rfl

/-- Log-linear scale parameter `α_i = exp (∑ j, a_j * x_{ij})`. -/
def logLinearAlpha {J : ℕ} (x : Fin (J + 1) → ℝ) (θ : ParamSpace J) : ℝ :=
  Real.exp (∑ j : Fin (J + 1), aParam θ j * x j)

/-- Log-linear shape parameter `β_i = exp (∑ j, b_j * x_{ij})`. -/
def logLinearBeta {J : ℕ} (x : Fin (J + 1) → ℝ) (θ : ParamSpace J) : ℝ :=
  Real.exp (∑ j : Fin (J + 1), bParam θ j * x j)

/-- Unfolding lemma for `logLinearAlpha`. -/
theorem logLinearAlpha_def {J : ℕ} (x : Fin (J + 1) → ℝ) (θ : ParamSpace J) :
    logLinearAlpha x θ = Real.exp (∑ j : Fin (J + 1), aParam θ j * x j) := rfl

/-- Unfolding lemma for `logLinearBeta`. -/
theorem logLinearBeta_def {J : ℕ} (x : Fin (J + 1) → ℝ) (θ : ParamSpace J) :
    logLinearBeta x θ = Real.exp (∑ j : Fin (J + 1), bParam θ j * x j) := rfl

/-- `logLinearAlpha` is strictly positive for all `x` and `θ`. -/
theorem logLinearAlpha_pos {J : ℕ} (x : Fin (J + 1) → ℝ) (θ : ParamSpace J) :
    0 < logLinearAlpha x θ :=
  Real.exp_pos _

/-- `logLinearBeta` is strictly positive for all `x` and `θ`. -/
theorem logLinearBeta_pos {J : ℕ} (x : Fin (J + 1) → ℝ) (θ : ParamSpace J) :
    0 < logLinearBeta x θ :=
  Real.exp_pos _

/-- Logarithm of `logLinearAlpha`. -/
@[simp, grind =]
theorem log_logLinearAlpha {J : ℕ} (x : Fin (J + 1) → ℝ) (θ : ParamSpace J) :
    Real.log (logLinearAlpha x θ) = ∑ j : Fin (J + 1), aParam θ j * x j :=
  Real.log_exp _

/-- Logarithm of `logLinearBeta`. -/
@[simp, grind =]
theorem log_logLinearBeta {J : ℕ} (x : Fin (J + 1) → ℝ) (θ : ParamSpace J) :
    Real.log (logLinearBeta x θ) = ∑ j : Fin (J + 1), bParam θ j * x j :=
  Real.log_exp _

private lemma inner_mkParam_left {J : ℕ} (x : Fin (J + 1) → ℝ) (θ : ParamSpace J) :
    ⟪mkParam x 0, θ⟫ = ∑ j : Fin (J + 1), aParam θ j * x j := by
  simp only [mkParam, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, aParam]

private lemma inner_mkParam_right {J : ℕ} (x : Fin (J + 1) → ℝ) (θ : ParamSpace J) :
    ⟪mkParam 0 x, θ⟫ = ∑ j : Fin (J + 1), bParam θ j * x j := by
  simp only [mkParam, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add, bParam]

/-- Fréchet derivative of `logLinearAlpha x` at `θ`. -/
theorem hasFDerivAt_logLinearAlpha {J : ℕ} (x : Fin (J + 1) → ℝ) (θ : ParamSpace J) :
    HasFDerivAt (logLinearAlpha x)
      (innerSL ℝ (logLinearAlpha x θ • mkParam x 0)) θ := by
  have heq : logLinearAlpha x = fun θ' ↦ Real.exp ⟪mkParam x 0, θ'⟫ := by
    ext θ'; rw [logLinearAlpha_def, inner_mkParam_left]
  rw [heq]
  have hlin : HasFDerivAt (fun θ' ↦ ⟪mkParam x 0, θ'⟫) (innerSL ℝ (mkParam x 0)) θ :=
    (innerSL ℝ (mkParam x 0)).hasFDerivAt
  refine ((Real.hasDerivAt_exp ⟪mkParam x 0, θ⟫).comp_hasFDerivAt θ hlin).congr_fderiv ?_
  ext h
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
    inner_smul_left, conj_trivial, inner_mkParam_left]

/-- Fréchet derivative of `logLinearBeta x` at `θ`. -/
theorem hasFDerivAt_logLinearBeta {J : ℕ} (x : Fin (J + 1) → ℝ) (θ : ParamSpace J) :
    HasFDerivAt (logLinearBeta x)
      (innerSL ℝ (logLinearBeta x θ • mkParam 0 x)) θ := by
  have heq : logLinearBeta x = fun θ' ↦ Real.exp ⟪mkParam 0 x, θ'⟫ := by
    ext θ'; rw [logLinearBeta_def, inner_mkParam_right]
  rw [heq]
  have hlin : HasFDerivAt (fun θ' ↦ ⟪mkParam 0 x, θ'⟫) (innerSL ℝ (mkParam 0 x)) θ :=
    (innerSL ℝ (mkParam 0 x)).hasFDerivAt
  refine ((Real.hasDerivAt_exp ⟪mkParam 0 x, θ⟫).comp_hasFDerivAt θ hlin).congr_fderiv ?_
  ext h
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
    inner_smul_left, conj_trivial, inner_mkParam_right]

end ParamSpace

/-! ### 2. Log-Logistic Density, CDF, Survival, Hazard, and Unimodality -/

section LogLogisticFunctions

/-- Paper form of the log-logistic density matching
`TauCeti.Probability.logLogisticPDFReal`. -/
theorem logLogisticPDF_eq_paper {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    logLogisticPDFReal α β t = (β * α ^ β * t ^ (β - 1)) / (t ^ β + α ^ β) ^ 2 := by
  rw [logLogisticPDFReal_of_pos hα hβ ht]
  have h1 : (t / α) ^ (β - 1) = t ^ (β - 1) / α ^ (β - 1) :=
    Real.div_rpow ht.le hα.le (β - 1)
  have h2 : (t / α) ^ β = t ^ β / α ^ β := Real.div_rpow ht.le hα.le β
  have hαb : α ^ β = α * α ^ (β - 1) := by
    conv_lhs => rw [show β = 1 + (β - 1) by ring]
    rw [Real.rpow_add hα, Real.rpow_one]
  have hα_pos : 0 < α ^ β := Real.rpow_pos_of_pos hα β
  have hα1_pos : 0 < α ^ (β - 1) := Real.rpow_pos_of_pos hα (β - 1)
  have hden : 0 < t ^ β + α ^ β := by positivity
  rw [h1, h2]
  field_simp [hα.ne', hα_pos.ne', hα1_pos.ne', hden.ne']
  rw [hαb]
  ring

/-- Paper form of the log-logistic cumulative distribution function
matching `ProbabilityTheory.cdf (TauCeti.Probability.logLogisticMeasure α β) t`. -/
theorem logLogisticCDF_eq_paper {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    cdf (logLogisticMeasure α β) t = t ^ β / (t ^ β + α ^ β) := by
  rw [cdf_logLogisticMeasure_eq hα hβ, ite_eq_right ht.not_ge]
  have hdiv : (t / α) ^ (-β) = α ^ β / t ^ β := by
    rw [Real.rpow_neg (div_pos ht hα).le, Real.div_rpow ht.le hα.le, inv_div]
  have ht_pos : 0 < t ^ β := Real.rpow_pos_of_pos ht β
  have hden : 0 < t ^ β + α ^ β := by positivity
  rw [hdiv]
  field_simp [ht_pos.ne', hden.ne']

/-- Paper form of the log-logistic survival function matching
`1 - ProbabilityTheory.cdf (TauCeti.Probability.logLogisticMeasure α β) t`. -/
theorem logLogisticSurvival_eq_paper {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    1 - cdf (logLogisticMeasure α β) t = α ^ β / (t ^ β + α ^ β) := by
  rw [one_sub_cdf_logLogisticMeasure hα hβ ht.le, Real.div_rpow ht.le hα.le]
  have hα_pos : 0 < α ^ β := Real.rpow_pos_of_pos hα β
  have hden : 0 < t ^ β + α ^ β := by positivity
  field_simp [hα_pos.ne', hden.ne']
  ring

/-- Log-logistic hazard rate function `h_{α, β}(t) = β * t ^ (β - 1) / (t ^ β + α ^ β)`. -/
def logLogisticHazard (α β t : ℝ) : ℝ :=
  β * t ^ (β - 1) / (t ^ β + α ^ β)

/-- Unfolding lemma for `logLogisticHazard`. -/
theorem logLogisticHazard_def (α β t : ℝ) :
    logLogisticHazard α β t = β * t ^ (β - 1) / (t ^ β + α ^ β) := rfl

/-- Paper form of the log-logistic hazard rate matching
`TauCeti.Probability.logLogisticPDFReal_div_one_sub_cdf`. -/
theorem logLogisticHazard_eq_pdf_div_survival {α β t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    logLogisticPDFReal α β t / (1 - cdf (logLogisticMeasure α β) t) =
      logLogisticHazard α β t := by
  rw [logLogisticPDF_eq_paper hα hβ ht, logLogisticSurvival_eq_paper hα hβ ht,
    logLogisticHazard_def]
  have hα_pos : 0 < α ^ β := Real.rpow_pos_of_pos hα β
  have hden : 0 < t ^ β + α ^ β := by positivity
  field_simp [hα_pos.ne', hden.ne']

/-- For `0 < β ≤ 1` and `0 < α`, the log-logistic hazard rate is antitone (monotonically
nonincreasing) on `(0, ∞)`. -/
theorem antitoneOn_logLogisticHazard_of_le_one {α β : ℝ}
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    AntitoneOn (logLogisticHazard α β) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rw [Set.mem_Ioi] at ht₁ ht₂
  rw [logLogisticHazard_def, logLogisticHazard_def]
  have hrew (t : ℝ) (ht : 0 < t) :
      β * t ^ (β - 1) / (t ^ β + α ^ β) = β / (t + α ^ β * t ^ (1 - β)) := by
    have hpow : t ^ β = t * t ^ (β - 1) := by
      conv_lhs => rw [show β = 1 + (β - 1) by ring]
      rw [Real.rpow_add ht, Real.rpow_one]
    have hinv : t ^ (1 - β) = (t ^ (β - 1))⁻¹ := by
      rw [show (1 - β : ℝ) = -(β - 1) by ring, Real.rpow_neg ht.le]
    have ht1 : 0 < t ^ (β - 1) := Real.rpow_pos_of_pos ht _
    rw [hpow, hinv]
    field_simp [ht1.ne']
  rw [hrew t₁ ht₁, hrew t₂ ht₂]
  have hden1 : 0 < t₁ + α ^ β * t₁ ^ (1 - β) := by positivity
  have hpow_le : t₁ ^ (1 - β) ≤ t₂ ^ (1 - β) :=
    Real.rpow_le_rpow ht₁.le hle (sub_nonneg.mpr hβ1)
  have hden_le : t₁ + α ^ β * t₁ ^ (1 - β) ≤ t₂ + α ^ β * t₂ ^ (1 - β) :=
    add_le_add hle (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hα.le _))
  exact div_le_div_of_nonneg_left hβ0.le hden1 hden_le

private lemma hasDerivAt_logLogisticHazard {α β t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    HasDerivAt (logLogisticHazard α β)
      (β * t ^ (β - 2) * ((β - 1) * α ^ β - t ^ β) / (t ^ β + α ^ β) ^ 2) t := by
  have hnum : HasDerivAt (fun s : ℝ ↦ β * s ^ (β - 1)) (β * ((β - 1) * t ^ (β - 2))) t := by
    have h := (Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl ht.ne')).const_mul β
    convert h using 1
    ring_nf
  have hden : HasDerivAt (fun s : ℝ ↦ s ^ β + α ^ β) (β * t ^ (β - 1)) t := by
    simpa using (Real.hasDerivAt_rpow_const (p := β) (Or.inl ht.ne')).add_const (α ^ β)
  have hden_ne : t ^ β + α ^ β ≠ 0 := by positivity
  have hq := hnum.div hden hden_ne
  refine hq.congr_deriv ?_
  have htpow : t ^ (β - 1) * t ^ (β - 1) = t ^ (β - 2) * t ^ β := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1; ring
  field_simp [hden_ne]
  linear_combination -(β ^ 2) * htpow

/-- Unique peak location `α * (β - 1) ^ (1 / β)` of the log-logistic hazard rate for `1 < β`. -/
def logLogisticHazardPeak (α β : ℝ) : ℝ :=
  α * (β - 1) ^ (1 / β)

/-- Unfolding lemma for `logLogisticHazardPeak`. -/
theorem logLogisticHazardPeak_def (α β : ℝ) :
    logLogisticHazardPeak α β = α * (β - 1) ^ (1 / β) := rfl

/-- Positivity of `logLogisticHazardPeak` for `0 < α` and `1 < β`. -/
theorem logLogisticHazardPeak_pos {α β : ℝ} (hα : 0 < α) (hβ : 1 < β) :
    0 < logLogisticHazardPeak α β := by
  rw [logLogisticHazardPeak_def]
  exact mul_pos hα (Real.rpow_pos_of_pos (sub_pos.mpr hβ) _)

private lemma rpow_logLogisticHazardPeak {α β : ℝ} (hα : 0 < α) (hβ : 1 < β) :
    (logLogisticHazardPeak α β) ^ β = (β - 1) * α ^ β := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  rw [logLogisticHazardPeak_def, Real.mul_rpow hα.le (Real.rpow_nonneg (sub_pos.mpr hβ).le _),
    ← Real.rpow_mul (sub_pos.mpr hβ).le, one_div_mul_cancel hβpos.ne', Real.rpow_one, mul_comm]

/-- For `1 < β` and `0 < α`, `logLogisticHazard α β` is strictly increasing on
`(0, α * (β - 1) ^ (1 / β)]`. -/
theorem strictMonoOn_logLogisticHazard_Ioc {α β : ℝ} (hα : 0 < α) (hβ : 1 < β) :
    StrictMonoOn (logLogisticHazard α β) (Set.Ioc 0 (logLogisticHazardPeak α β)) := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 _) ?_ ?_
  · intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    exact (hasDerivAt_logLogisticHazard hα ht.1).continuousAt
  · intro t ht
    rw [interior_Ioc] at ht
    rw [(hasDerivAt_logLogisticHazard hα ht.1).deriv]
    have hlt : t ^ β < (β - 1) * α ^ β := by
      rw [← rpow_logLogisticHazardPeak hα hβ]
      exact Real.rpow_lt_rpow ht.1.le ht.2 hβpos
    have hnum_pos : 0 < β * t ^ (β - 2) * ((β - 1) * α ^ β - t ^ β) :=
      mul_pos (mul_pos hβpos (Real.rpow_pos_of_pos ht.1 _)) (sub_pos.mpr hlt)
    have hden_pos : 0 < (t ^ β + α ^ β) ^ 2 := by
      have : 0 < t ^ β := Real.rpow_pos_of_pos ht.1 β
      have : 0 < α ^ β := Real.rpow_pos_of_pos hα β
      positivity
    exact div_pos hnum_pos hden_pos

/-- For `1 < β` and `0 < α`, `logLogisticHazard α β` is strictly decreasing on
`[α * (β - 1) ^ (1 / β), ∞)`. -/
theorem strictAntiOn_logLogisticHazard_Ici {α β : ℝ} (hα : 0 < α) (hβ : 1 < β) :
    StrictAntiOn (logLogisticHazard α β) (Set.Ici (logLogisticHazardPeak α β)) := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have hpeak_pos := logLogisticHazardPeak_pos hα hβ
  refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ ?_
  · intro t ht
    exact (hasDerivAt_logLogisticHazard hα (hpeak_pos.trans_le ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := hpeak_pos.trans ht
    rw [(hasDerivAt_logLogisticHazard hα ht_pos).deriv]
    have hgt : (β - 1) * α ^ β < t ^ β := by
      rw [← rpow_logLogisticHazardPeak hα hβ]
      exact Real.rpow_lt_rpow hpeak_pos.le ht hβpos
    have hnum_neg : β * t ^ (β - 2) * ((β - 1) * α ^ β - t ^ β) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hβpos (Real.rpow_pos_of_pos ht_pos _)) (sub_neg.mpr hgt)
    have hden_pos : 0 < (t ^ β + α ^ β) ^ 2 := by
      have : 0 < t ^ β := Real.rpow_pos_of_pos ht_pos β
      have : 0 < α ^ β := Real.rpow_pos_of_pos hα β
      positivity
    exact div_neg_of_neg_of_pos hnum_neg hden_pos

/-- For `1 < β` and `0 < α`, `t = α * (β - 1) ^ (1 / β)` is the unique global maximizer of
`logLogisticHazard α β` on `(0, ∞)`. -/
theorem logLogisticHazard_le_peak {α β t : ℝ} (hα : 0 < α) (hβ : 1 < β) (ht : 0 < t) :
    logLogisticHazard α β t ≤ logLogisticHazard α β (logLogisticHazardPeak α β) := by
  rcases le_total t (logLogisticHazardPeak α β) with hle | hge
  · exact (strictMonoOn_logLogisticHazard_Ioc hα hβ).monotoneOn
      ⟨ht, hle⟩ ⟨logLogisticHazardPeak_pos hα hβ, le_rfl⟩ hle
  · exact (strictAntiOn_logLogisticHazard_Ici hα hβ).antitoneOn le_rfl hge hge

end LogLogisticFunctions

/-! ### 3. One-Shot Device Model Probabilities, Likelihood, and Weighted KL Divergence -/

section LikelihoodAndKL

/-- Theoretical failure probability `F_{α_i, β_i}(τ_i, x_i)` before inspection time `τ_i` under
stratum `i`, defined directly via `TauCeti.Probability.logLogisticMeasure`. -/
def modelFailureProb {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ : ParamSpace J) (i : Fin I) : ℝ :=
  cdf (logLogisticMeasure (logLinearAlpha (x i) θ) (logLinearBeta (x i) θ)) (τ i)

/-- Theoretical survival (reliability) probability `R_{α_i, β_i}(τ_i, x_i) = 1 - F_i(τ_i)`. -/
def modelSurvivalProb {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ : ParamSpace J) (i : Fin I) : ℝ :=
  1 - modelFailureProb x τ θ i

/-- Unfolding lemma for `modelFailureProb`. -/
theorem modelFailureProb_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ : ParamSpace J) (i : Fin I) :
    modelFailureProb x τ θ i =
      cdf (logLogisticMeasure (logLinearAlpha (x i) θ) (logLinearBeta (x i) θ)) (τ i) := rfl

/-- Unfolding lemma for `modelSurvivalProb`. -/
theorem modelSurvivalProb_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ : ParamSpace J) (i : Fin I) :
    modelSurvivalProb x τ θ i = 1 - modelFailureProb x τ θ i := rfl

@[simp, grind =]
theorem modelFailureProb_add_modelSurvivalProb {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) (θ : ParamSpace J) (i : Fin I) :
    modelFailureProb x τ θ i + modelSurvivalProb x τ θ i = 1 := by
  rw [modelSurvivalProb_def]; ring

/-- Closed-form expression `τ_i ^ β_i / (τ_i ^ β_i + α_i ^ β_i)` for `modelFailureProb`. -/
theorem modelFailureProb_eq {I J : ℕ} {x : Fin I → Fin (J + 1) → ℝ} {τ : Fin I → ℝ}
    (θ : ParamSpace J) {i : Fin I} (hτ : 0 < τ i) :
    modelFailureProb x τ θ i =
      (τ i) ^ logLinearBeta (x i) θ /
        ((τ i) ^ logLinearBeta (x i) θ +
          (logLinearAlpha (x i) θ) ^ logLinearBeta (x i) θ) :=
  logLogisticCDF_eq_paper (logLinearAlpha_pos _ _) (logLinearBeta_pos _ _) hτ

/-- Closed-form expression `α_i ^ β_i / (τ_i ^ β_i + α_i ^ β_i)` for `modelSurvivalProb`. -/
theorem modelSurvivalProb_eq {I J : ℕ} {x : Fin I → Fin (J + 1) → ℝ} {τ : Fin I → ℝ}
    (θ : ParamSpace J) {i : Fin I} (hτ : 0 < τ i) :
    modelSurvivalProb x τ θ i =
      (logLinearAlpha (x i) θ) ^ logLinearBeta (x i) θ /
        ((τ i) ^ logLinearBeta (x i) θ +
          (logLinearAlpha (x i) θ) ^ logLinearBeta (x i) θ) :=
  logLogisticSurvival_eq_paper (logLinearAlpha_pos _ _) (logLinearBeta_pos _ _) hτ

theorem modelFailureProb_pos {I J : ℕ} {x : Fin I → Fin (J + 1) → ℝ} {τ : Fin I → ℝ}
    (θ : ParamSpace J) {i : Fin I} (hτ : 0 < τ i) :
    0 < modelFailureProb x τ θ i := by
  rw [modelFailureProb_eq θ hτ]
  have h1 : 0 < (τ i) ^ logLinearBeta (x i) θ := Real.rpow_pos_of_pos hτ _
  have h2 : 0 < (logLinearAlpha (x i) θ) ^ logLinearBeta (x i) θ :=
    Real.rpow_pos_of_pos (logLinearAlpha_pos _ _) _
  positivity

theorem modelSurvivalProb_pos {I J : ℕ} {x : Fin I → Fin (J + 1) → ℝ} {τ : Fin I → ℝ}
    (θ : ParamSpace J) {i : Fin I} (hτ : 0 < τ i) :
    0 < modelSurvivalProb x τ θ i := by
  rw [modelSurvivalProb_eq θ hτ]
  have h1 : 0 < (τ i) ^ logLinearBeta (x i) θ := Real.rpow_pos_of_pos hτ _
  have h2 : 0 < (logLinearAlpha (x i) θ) ^ logLinearBeta (x i) θ :=
    Real.rpow_pos_of_pos (logLinearAlpha_pos _ _) _
  positivity

theorem modelFailureProb_lt_one {I J : ℕ} {x : Fin I → Fin (J + 1) → ℝ} {τ : Fin I → ℝ}
    (θ : ParamSpace J) {i : Fin I} (hτ : 0 < τ i) :
    modelFailureProb x τ θ i < 1 := by
  linarith [modelSurvivalProb_pos (x := x) θ hτ, modelFailureProb_add_modelSurvivalProb x τ θ i]

/-- Empirical failure proportion `n_i / K_i` in stratum `i`. -/
def empFailureProp {I : ℕ} (K n : Fin I → ℕ) (i : Fin I) : ℝ :=
  (n i : ℝ) / (K i : ℝ)

/-- Unfolding lemma for `empFailureProp`. -/
theorem empFailureProp_def {I : ℕ} (K n : Fin I → ℕ) (i : Fin I) :
    empFailureProp K n i = (n i : ℝ) / (K i : ℝ) := rfl

/-- Total device count `K = ∑ i, K_i`. -/
def totalDevices {I : ℕ} (K : Fin I → ℕ) : ℕ :=
  ∑ i : Fin I, K i

/-- Unfolding lemma for `totalDevices`. -/
theorem totalDevices_def {I : ℕ} (K : Fin I → ℕ) :
    totalDevices K = ∑ i : Fin I, K i := rfl

/-- Theoretical Bernoulli probability vector `(F_i(θ), R_i(θ))` for stratum `i`. -/
def modelProbVec {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ : ParamSpace J) (i : Fin I) : Fin 2 → ℝ :=
  ![modelFailureProb x τ θ i, modelSurvivalProb x τ θ i]

/-- Unfolding lemma for `modelProbVec`. -/
theorem modelProbVec_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ : ParamSpace J) (i : Fin I) :
    modelProbVec x τ θ i = ![modelFailureProb x τ θ i, modelSurvivalProb x τ θ i] := rfl

/-- Empirical Bernoulli probability vector `(n_i / K_i, 1 - n_i / K_i)` for stratum `i`. -/
def empProbVec {I : ℕ} (K n : Fin I → ℕ) (i : Fin I) : Fin 2 → ℝ :=
  ![empFailureProp K n i, 1 - empFailureProp K n i]

/-- Unfolding lemma for `empProbVec`. -/
theorem empProbVec_def {I : ℕ} (K n : Fin I → ℕ) (i : Fin I) :
    empProbVec K n i = ![empFailureProp K n i, 1 - empFailureProp K n i] := rfl

/-- One-shot device accelerated life-test likelihood function `L(θ)`. -/
def altLikelihood {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (θ : ParamSpace J) : ℝ :=
  ∏ i : Fin I, (modelFailureProb x τ θ i) ^ (n i) * (modelSurvivalProb x τ θ i) ^ (K i - n i)

/-- Unfolding lemma for `altLikelihood`. -/
theorem altLikelihood_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (θ : ParamSpace J) :
    altLikelihood x τ K n θ =
      ∏ i : Fin I, (modelFailureProb x τ θ i) ^ (n i) *
        (modelSurvivalProb x τ θ i) ^ (K i - n i) := rfl

/-- Positivity of `altLikelihood` when all inspection times are positive. -/
theorem altLikelihood_pos {I J : ℕ} {x : Fin I → Fin (J + 1) → ℝ} {τ : Fin I → ℝ}
    (K n : Fin I → ℕ) (θ : ParamSpace J) (hτ : ∀ i, 0 < τ i) :
    0 < altLikelihood x τ K n θ :=
  Finset.prod_pos fun i _ ↦
    mul_pos (pow_pos (modelFailureProb_pos θ (hτ i)) _)
      (pow_pos (modelSurvivalProb_pos θ (hτ i)) _)

/-- Binary Kullback–Leibler divergence between `Bernoulli(p)` and `Bernoulli(q)`. -/
def bernoulliKL (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- Unfolding lemma for `bernoulliKL`. -/
theorem bernoulliKL_def (p q : ℝ) :
    bernoulliKL p q = p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := rfl

/-- Weighted Kullback–Leibler divergence `WD_{KL}(θ)` across all strata. -/
def weightedKL {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (θ : ParamSpace J) : ℝ :=
  ∑ i : Fin I, ((K i : ℝ) / (totalDevices K : ℝ)) *
    bernoulliKL (empFailureProp K n i) (modelFailureProb x τ θ i)

/-- Unfolding lemma for `weightedKL`. -/
theorem weightedKL_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (θ : ParamSpace J) :
    weightedKL x τ K n θ =
      ∑ i : Fin I, ((K i : ℝ) / (totalDevices K : ℝ)) *
        bernoulliKL (empFailureProp K n i) (modelFailureProb x τ θ i) := rfl

/-- Data-only entropy constant `c` in `WD_{KL}(θ) = c - (1 / K) * log L(θ)`. -/
def weightedKLConst {I : ℕ} (K n : Fin I → ℕ) : ℝ :=
  ∑ i : Fin I, ((K i : ℝ) / (totalDevices K : ℝ)) *
    (empFailureProp K n i * Real.log (empFailureProp K n i) +
      (1 - empFailureProp K n i) * Real.log (1 - empFailureProp K n i))

/-- Unfolding lemma for `weightedKLConst`. -/
theorem weightedKLConst_def {I : ℕ} (K n : Fin I → ℕ) :
    weightedKLConst K n =
      ∑ i : Fin I, ((K i : ℝ) / (totalDevices K : ℝ)) *
        (empFailureProp K n i * Real.log (empFailureProp K n i) +
          (1 - empFailureProp K n i) * Real.log (1 - empFailureProp K n i)) := rfl

private lemma mul_log_div_eq {p q : ℝ} (hp0 : 0 ≤ p) (hq : 0 < q) :
    p * Real.log (p / q) = p * Real.log p - p * Real.log q := by
  rcases eq_or_lt_of_le hp0 with rfl | hp
  · simp
  · rw [Real.log_div hp.ne' hq.ne', mul_sub]

/-- **Equation \eqref{eq:relacion_wdkl}**: exact identity `WD_{KL}(θ) = c - (1 / K) * log L(θ)`. -/
theorem weightedKL_eq_sub_inv_mul_log_altLikelihood {I J : ℕ}
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K n : Fin I → ℕ)
    (hτ : ∀ i, 0 < τ i) (hK : ∀ i, 0 < K i) (hn : ∀ i, n i ≤ K i)
    (hKtot : 0 < totalDevices K) (θ : ParamSpace J) :
    weightedKL x τ K n θ =
      weightedKLConst K n - (1 / (totalDevices K : ℝ)) * Real.log (altLikelihood x τ K n θ) := by
  have hKtot_pos : (0 : ℝ) < (totalDevices K : ℝ) := Nat.cast_pos.mpr hKtot
  have hlog_prod : Real.log (altLikelihood x τ K n θ) =
      ∑ i : Fin I, ((n i : ℝ) * Real.log (modelFailureProb x τ θ i) +
        ((K i - n i : ℕ) : ℝ) * Real.log (modelSurvivalProb x τ θ i)) := by
    rw [altLikelihood_def, Real.log_prod]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.log_mul (pow_pos (modelFailureProb_pos θ (hτ i)) _).ne'
        (pow_pos (modelSurvivalProb_pos θ (hτ i)) _).ne',
        Real.log_pow, Real.log_pow]
    · intro i _
      exact mul_ne_zero (pow_pos (modelFailureProb_pos θ (hτ i)) _).ne'
        (pow_pos (modelSurvivalProb_pos θ (hτ i)) _).ne'
  rw [weightedKL_def, weightedKLConst, hlog_prod, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hKi : (0 : ℝ) < (K i : ℝ) := Nat.cast_pos.mpr (hK i)
  have hp0 : 0 ≤ empFailureProp K n i := by
    rw [empFailureProp_def]; positivity
  have hp1 : 0 ≤ 1 - empFailureProp K n i := by
    rw [empFailureProp_def, sub_nonneg, div_le_one hKi]
    exact Nat.cast_le.mpr (hn i)
  have hF : 0 < modelFailureProb x τ θ i := modelFailureProb_pos θ (hτ i)
  have hR : 0 < modelSurvivalProb x τ θ i := modelSurvivalProb_pos θ (hτ i)
  rw [bernoulliKL_def, ← modelSurvivalProb_def, mul_log_div_eq hp0 hF, mul_log_div_eq hp1 hR,
    modelSurvivalProb_def, empFailureProp_def]
  have hsub : ((K i - n i : ℕ) : ℝ) = (K i : ℝ) - (n i : ℝ) := Nat.cast_sub (hn i)
  rw [hsub]
  field_simp [hKi.ne', hKtot_pos.ne']
  ring

/-- Maximizing `log L(θ)` over a subset `S ⊆ ParamSpace J` is equivalent to minimizing
`WD_{KL}(θ)` over `S`. -/
theorem isMaxOn_log_altLikelihood_iff_isMinOn_weightedKL {I J : ℕ}
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K n : Fin I → ℕ)
    (hτ : ∀ i, 0 < τ i) (hK : ∀ i, 0 < K i) (hn : ∀ i, n i ≤ K i)
    (hKtot : 0 < totalDevices K) (S : Set (ParamSpace J)) (θ₀ : ParamSpace J) :
    IsMaxOn (fun θ ↦ Real.log (altLikelihood x τ K n θ)) S θ₀ ↔
      IsMinOn (weightedKL x τ K n) S θ₀ := by
  have hKtot_pos : (0 : ℝ) < (totalDevices K : ℝ) := Nat.cast_pos.mpr hKtot
  have heq (θ : ParamSpace J) : weightedKL x τ K n θ =
      weightedKLConst K n - (1 / (totalDevices K : ℝ)) * Real.log (altLikelihood x τ K n θ) :=
    weightedKL_eq_sub_inv_mul_log_altLikelihood x τ K n hτ hK hn hKtot θ
  constructor
  · intro h θ hθ
    change weightedKL x τ K n θ₀ ≤ weightedKL x τ K n θ
    rw [heq θ₀, heq θ]
    have hle : Real.log (altLikelihood x τ K n θ) ≤ Real.log (altLikelihood x τ K n θ₀) := h hθ
    have hmul : (1 / (totalDevices K : ℝ)) * Real.log (altLikelihood x τ K n θ) ≤
        (1 / (totalDevices K : ℝ)) * Real.log (altLikelihood x τ K n θ₀) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    linarith
  · intro h θ hθ
    have hle : weightedKL x τ K n θ₀ ≤ weightedKL x τ K n θ := h hθ
    rw [heq θ₀, heq θ] at hle
    have hmul : (1 / (totalDevices K : ℝ)) * Real.log (altLikelihood x τ K n θ) ≤
        (1 / (totalDevices K : ℝ)) * Real.log (altLikelihood x τ K n θ₀) := by linarith
    exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 1 / (totalDevices K : ℝ))).mp hmul

end LikelihoodAndKL

/-! ### 4. Fréchet Derivative of Failure Probability and Mean Lifetime Formula -/

section DerivativeAndMean

/-- Gradient vector `∇_θ F_i(θ)`:
`F_i * R_i * (-β_i * x_i, log(τ_i / α_i) * β_i * x_i)`. -/
def modelFailureGrad {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ : ParamSpace J) (i : Fin I) : ParamSpace J :=
  let F := modelFailureProb x τ θ i
  let R := modelSurvivalProb x τ θ i
  let α := logLinearAlpha (x i) θ
  let β := logLinearBeta (x i) θ
  mkParam
    (fun j ↦ -(F * R * β * x i j))
    (fun j ↦ F * R * Real.log (τ i / α) * β * x i j)

/-- Unfolding lemma for `modelFailureGrad`. -/
theorem modelFailureGrad_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ : ParamSpace J) (i : Fin I) :
    modelFailureGrad x τ θ i =
      mkParam
        (fun j ↦ -(modelFailureProb x τ θ i * modelSurvivalProb x τ θ i *
          logLinearBeta (x i) θ * x i j))
        (fun j ↦ modelFailureProb x τ θ i * modelSurvivalProb x τ θ i *
          Real.log (τ i / logLinearAlpha (x i) θ) * logLinearBeta (x i) θ * x i j) := rfl

@[simp, grind =]
theorem aParam_modelFailureGrad {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ : ParamSpace J) (i : Fin I) (j : Fin (J + 1)) :
    aParam (modelFailureGrad x τ θ i) j =
      -(modelFailureProb x τ θ i * modelSurvivalProb x τ θ i *
        logLinearBeta (x i) θ * x i j) := by
  simp [modelFailureGrad_def]

@[simp, grind =]
theorem bParam_modelFailureGrad {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ : ParamSpace J) (i : Fin I) (j : Fin (J + 1)) :
    bParam (modelFailureGrad x τ θ i) j =
      modelFailureProb x τ θ i * modelSurvivalProb x τ θ i *
        Real.log (τ i / logLinearAlpha (x i) θ) * logLinearBeta (x i) θ * x i j := by
  simp [modelFailureGrad_def]

/-- Exact Fréchet derivative of `θ ↦ modelFailureProb x τ θ i` at `θ` when `0 < τ i`. -/
theorem hasFDerivAt_modelFailureProb {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    {i : Fin I} (hτ : 0 < τ i) (θ : ParamSpace J) :
    HasFDerivAt (fun θ' ↦ modelFailureProb x τ θ' i)
      (innerSL ℝ (modelFailureGrad x τ θ i)) θ := by
  let L : ParamSpace J → ℝ := fun θ' ↦
    logLinearBeta (x i) θ' * (Real.log (τ i) - Real.log (logLinearAlpha (x i) θ'))
  have heq : (fun θ' ↦ modelFailureProb x τ θ' i) = fun θ' ↦ (1 + Real.exp (-L θ'))⁻¹ := by
    ext θ'
    rw [modelFailureProb_eq θ' hτ]
    have hα : 0 < logLinearAlpha (x i) θ' := logLinearAlpha_pos _ _
    have hL : Real.exp (L θ') = (τ i / logLinearAlpha (x i) θ') ^ logLinearBeta (x i) θ' := by
      rw [Real.rpow_def_of_pos (div_pos hτ hα), Real.log_div hτ.ne' hα.ne', mul_comm]
    have hrpow : (τ i) ^ logLinearBeta (x i) θ' /
        ((τ i) ^ logLinearBeta (x i) θ' + (logLinearAlpha (x i) θ') ^ logLinearBeta (x i) θ') =
        (1 + (Real.exp (L θ'))⁻¹)⁻¹ := by
      rw [hL, Real.div_rpow hτ.le hα.le, inv_div]
      have hα_pos : 0 < (logLinearAlpha (x i) θ') ^ logLinearBeta (x i) θ' :=
        Real.rpow_pos_of_pos hα _
      have ht_pos : 0 < (τ i) ^ logLinearBeta (x i) θ' := Real.rpow_pos_of_pos hτ _
      have hden : 0 < (τ i) ^ logLinearBeta (x i) θ' +
          (logLinearAlpha (x i) θ') ^ logLinearBeta (x i) θ' := by positivity
      field_simp [hα_pos.ne', ht_pos.ne', hden.ne']
    rw [hrpow, Real.exp_neg]
  rw [heq]
  have hlogα : HasFDerivAt (fun θ' ↦ Real.log (logLinearAlpha (x i) θ'))
      (innerSL ℝ (mkParam (x i) 0)) θ := by
    refine ((Real.hasDerivAt_log (logLinearAlpha_pos (x i) θ).ne').comp_hasFDerivAt θ
      (hasFDerivAt_logLinearAlpha (x i) θ)).congr_fderiv ?_
    ext h'
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
      inner_smul_left, conj_trivial]
    field_simp [(logLinearAlpha_pos (x i) θ).ne']
  have hsub : HasFDerivAt (fun θ' ↦ Real.log (τ i) - Real.log (logLinearAlpha (x i) θ'))
      (-(innerSL ℝ (mkParam (x i) 0))) θ :=
    hlogα.const_sub (Real.log (τ i))
  have hL_deriv : HasFDerivAt L
      (logLinearBeta (x i) θ • (-(innerSL ℝ (mkParam (x i) 0))) +
        (Real.log (τ i) - Real.log (logLinearAlpha (x i) θ)) •
          innerSL ℝ (logLinearBeta (x i) θ • mkParam 0 (x i))) θ :=
    (hasFDerivAt_logLinearBeta (x i) θ).mul hsub
  have hexp_negL : HasFDerivAt (fun θ' ↦ 1 + Real.exp (-L θ'))
      (-(Real.exp (-L θ)) • (logLinearBeta (x i) θ • (-(innerSL ℝ (mkParam (x i) 0))) +
        (Real.log (τ i) - Real.log (logLinearAlpha (x i) θ)) •
          innerSL ℝ (logLinearBeta (x i) θ • mkParam 0 (x i)))) θ := by
    refine (((Real.hasDerivAt_exp (-L θ)).comp_hasFDerivAt θ hL_deriv.neg).const_add 1
      ).congr_fderiv ?_
    ext h'
    simp only [FunLike.coe_smul, FunLike.coe_neg, FunLike.coe_add, Pi.smul_apply, Pi.neg_apply,
      Pi.add_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hden_ne : 1 + Real.exp (-L θ) ≠ 0 := by positivity
  refine ((hasDerivAt_inv hden_ne).comp_hasFDerivAt θ hexp_negL).congr_fderiv ?_
  ext h'
  have hα : 0 < logLinearAlpha (x i) θ := logLinearAlpha_pos _ _
  have hF_eq : (1 + Real.exp (-L θ))⁻¹ = modelFailureProb x τ θ i := by
    have h := congrFun heq θ
    exact h.symm
  have hFR : Real.exp (-L θ) / (1 + Real.exp (-L θ)) ^ 2 =
      modelFailureProb x τ θ i * modelSurvivalProb x τ θ i := by
    rw [modelSurvivalProb_def, ← hF_eq]
    have hpos : 0 < 1 + Real.exp (-L θ) := by positivity
    field_simp [hpos.ne']
    ring
  have hgrad_inner : ⟪modelFailureGrad x τ θ i, h'⟫ =
      modelFailureProb x τ θ i * modelSurvivalProb x τ θ i *
        logLinearBeta (x i) θ *
        (-⟪mkParam (x i) 0, h'⟫ +
          Real.log (τ i / logLinearAlpha (x i) θ) * ⟪mkParam 0 (x i), h'⟫) := by
    rw [inner_mkParam_left, inner_mkParam_right, modelFailureGrad_def, mkParam, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, aParam, bParam, mul_add, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [FunLike.coe_neg, FunLike.coe_smul, FunLike.coe_add, Pi.neg_apply, Pi.smul_apply,
    Pi.add_apply, innerSL_apply_apply, smul_eq_mul, ← Real.log_div hτ.ne' hα.ne',
    inner_smul_left, conj_trivial]
  rw [hgrad_inner, ← hFR]
  field_simp [hden_ne]

/-- Mean lifetime of a log-logistic variable (`β > 1`) in trigonometric form
`E[T] = (α * π / β) / sin(π / β)` (Section 6.2). -/
theorem logLogisticMean_eq_pi_div_sin {α β : ℝ} (hα : 0 < α) (hβ : 1 < β) :
    ∫ t, t ∂logLogisticMeasure α β = (α * Real.pi / β) / Real.sin (Real.pi / β) := by
  rw [integral_id_logLogisticMeasure hα hβ]
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have hinv_pos : 0 < 1 / β := one_div_pos.mpr hβpos
  have hinv_lt : 1 / β < 1 := (div_lt_one hβpos).mpr hβ
  have hgamma_add : Real.Gamma (1 + 1 / β) = (1 / β) * Real.Gamma (1 / β) := by
    rw [add_comm]
    exact Real.Gamma_add_one hinv_pos.ne'
  have hrefl : Real.Gamma (1 / β) * Real.Gamma (1 - 1 / β) = Real.pi / Real.sin (Real.pi / β) := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / β)
    simpa [mul_comm, div_eq_mul_inv] using h
  rw [hgamma_add, mul_assoc, mul_assoc, hrefl]
  ring

end DerivativeAndMean

end Papers.arxiv_2502_20467

end
