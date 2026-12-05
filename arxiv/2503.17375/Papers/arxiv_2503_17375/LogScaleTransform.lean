module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott A. McKinley, Gary A. Hoover,
   "Inequality and Mobility in a Minimal Model for Evolving Income Distributions",
   arXiv:2503.17375 (v1), https://arxiv.org/abs/2503.17375. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17375.Defs
public import PaperLib.Probability.Distributions.LogNormalGini
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.LogNormal.Quantile
public import TauCeti.Probability.Distributions.Gaussian.Quantile
import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Log-Scale Transformations, Initial Fits, and Cohort Dynamics for `arXiv:2503.17375v1`

This module formalizes Appendix A (`app:numerical:sde`, `app:numerical:H`) and Section 4
(`sec:numerical:init`, `sec:numerical:dynamic`, `sec:numerical:mobility` cohort equations) of
McKinley and Hoover (*Inequality and Mobility in a Minimal Model for Evolving Income
Distributions*, `arXiv:2503.17375v1`) under standard Lean axioms.

## Main Definitions

* `Papers.«arxiv-2503.17375».logTransform`, `invLogTransform`, `gammaDrift`,
  `logDensityTransform`, `logCDFTransform` — the shifted and scaled log-coordinate
  transformations `φ_t(x)`, `ψ_t(y)`, centered growth drift `γ(q) = α(q) - α(0)`, and
  transformed density/CDF `h(y, t)` and `H(y, t)`.
* `Papers.«arxiv-2503.17375».fitMeanMedian`, `fitMeanGini`, `fitMedianGini` — log-normal
  parameter estimators for `(μ, σ)` from pairs of `(mean, median, Gini)` benchmarks, including
  the `^2` repair in the Mean/Gini estimator (`fitMeanGini_missing_sq_counterexample`).
* `Papers.«arxiv-2503.17375».fittedAlpha`, `fittedFlatRate` — mean-matching calibration of `α̂`
  and `R_*` over horizon `T`.
* `Papers.«arxiv-2503.17375».IsCohortIncomeProcess`, `IsCohortPDFSolution` — initial-percentile
  cohort SDE and Fokker–Planck PDE driven by the full-population CDF `F(x, t)`.

## Main Results

* `isItoProcess_log_of_const_growth`, `log_indist_of_const_growth` — logarithmic representation of
  geometric Brownian motion (`eq:defn-Y`).
* `hasDerivAt_logCDFTransform`, `logCDFTransform_eq_integral_Iic` — derivative and change of
  variables for `H(y, t)` and `h(y, t)` (`eq:distr-transform`).
* `isItoProcess_logTransform` — log-scale Itô SDE for `Y(t) = φ_t(X(t))` (`eq:log-sde`).
* `logPDFPDE_of_incomePDFPDE` — log-scale PDF conservation PDE (`eq:log-pde`).
* `logCDFPDE_of_logPDFPDE` — repaired log-scale CDF PDE integrated from `-∞`, paired with
  `logCDF_zero_lower_limit_counterexample` refuting the paper's `∫_0^y` lower-limit claim.
* `logCDFPDE_porous_media` — porous-media reduction for power-law `α(q) = a + δ q^ν`
  (`eq:log-pde-nu`).
* `fitMeanMedian_spec`, `fitMeanGini_spec`, `fitMedianGini_spec`, `exp_mean_fittedAlpha`,
  `infinitesimalMean_fittedFlatRate`, `isItoProcess_logTransform_cohort`,
  `cohortLogPDFPDE_of_cohortPDFSolution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_17375

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators NNReal Topology

/-! ### Appendix A.1: Log-Scale Coordinate Transformations and Drift -/

/-- Log-scale coordinate transformation `φ_t(x) = (log x - (μ₀ + (a - β) * t)) / σ₀`. -/
def logTransform (μ₀ σ₀ a β t x : ℝ) : ℝ :=
  (Real.log x - (μ₀ + (a - β) * t)) / σ₀

/-- Unapplied definitional equation for `logTransform`. -/
theorem logTransform_def :
    logTransform = fun (μ₀ σ₀ a β t x : ℝ) ↦
      (Real.log x - (μ₀ + (a - β) * t)) / σ₀ := (rfl)

/-- Applied characterization of `logTransform`. -/
@[simp, grind =]
theorem logTransform_apply (μ₀ σ₀ a β t x : ℝ) :
    logTransform μ₀ σ₀ a β t x = (Real.log x - (μ₀ + (a - β) * t)) / σ₀ := (rfl)

/-- Inverse log-scale transformation `ψ_t(y) = exp (σ₀ * y + μ₀ + (a - β) * t)`. -/
def invLogTransform (μ₀ σ₀ a β t y : ℝ) : ℝ :=
  Real.exp (σ₀ * y + μ₀ + (a - β) * t)

/-- Unapplied definitional equation for `invLogTransform`. -/
theorem invLogTransform_def :
    invLogTransform = fun (μ₀ σ₀ a β t y : ℝ) ↦
      Real.exp (σ₀ * y + μ₀ + (a - β) * t) := (rfl)

/-- Applied characterization of `invLogTransform`. -/
@[simp, grind =]
theorem invLogTransform_apply (μ₀ σ₀ a β t y : ℝ) :
    invLogTransform μ₀ σ₀ a β t y = Real.exp (σ₀ * y + μ₀ + (a - β) * t) := (rfl)

/-- `invLogTransform` is always strictly positive. -/
theorem invLogTransform_pos (μ₀ σ₀ a β t y : ℝ) : 0 < invLogTransform μ₀ σ₀ a β t y := by
  rw [invLogTransform_apply]; exact Real.exp_pos _

/-- Left inverse identity `φ_t(ψ_t(y)) = y` when `σ₀ ≠ 0`. -/
theorem logTransform_invLogTransform {σ₀ : ℝ} (hσ : σ₀ ≠ 0) (μ₀ a β t y : ℝ) :
    logTransform μ₀ σ₀ a β t (invLogTransform μ₀ σ₀ a β t y) = y := by
  rw [logTransform_apply, invLogTransform_apply, Real.log_exp,
    show σ₀ * y + μ₀ + (a - β) * t - (μ₀ + (a - β) * t) = σ₀ * y by ring,
    mul_div_cancel_left₀ _ hσ]

/-- Right inverse identity `ψ_t(φ_t(x)) = x` for `x > 0` and `σ₀ ≠ 0`. -/
theorem invLogTransform_logTransform {σ₀ : ℝ} (hσ : σ₀ ≠ 0) (μ₀ a β t : ℝ) {x : ℝ}
    (hx : 0 < x) :
    invLogTransform μ₀ σ₀ a β t (logTransform μ₀ σ₀ a β t x) = x := by
  rw [invLogTransform_apply, logTransform_apply, mul_div_cancel₀ _ hσ,
    show Real.log x - (μ₀ + (a - β) * t) + μ₀ + (a - β) * t = Real.log x by ring,
    Real.exp_log hx]

/-- Spatial derivative of `y ↦ invLogTransform μ₀ σ₀ a β t y`. -/
theorem hasDerivAt_invLogTransform_y (μ₀ σ₀ a β t y : ℝ) :
    HasDerivAt (fun η ↦ invLogTransform μ₀ σ₀ a β t η)
      (σ₀ * invLogTransform μ₀ σ₀ a β t y) y := by
  have hlin : HasDerivAt (fun η : ℝ ↦ σ₀ * η + μ₀ + (a - β) * t) σ₀ y := by
    simpa using (((hasDerivAt_id y).const_mul σ₀).add_const μ₀).add_const ((a - β) * t)
  convert hlin.exp using 1
  · ext η; simp [invLogTransform_apply]
  · simp [invLogTransform_apply, mul_comm]

/-- Temporal derivative of `τ ↦ invLogTransform μ₀ σ₀ a β τ y`. -/
theorem hasDerivAt_invLogTransform_t (μ₀ σ₀ a β t y : ℝ) :
    HasDerivAt (fun τ ↦ invLogTransform μ₀ σ₀ a β τ y)
      ((a - β) * invLogTransform μ₀ σ₀ a β t y) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ σ₀ * y + μ₀ + (a - β) * τ) (a - β) t := by
    simpa using (((hasDerivAt_id t).const_mul (a - β)).const_add (σ₀ * y + μ₀))
  convert hlin.exp using 1
  · ext τ; simp [invLogTransform_apply]
  · simp [invLogTransform_apply, mul_comm]

/-- Smoothness of `y ↦ invLogTransform μ₀ σ₀ a β t y`. -/
theorem contDiff_invLogTransform_y (μ₀ σ₀ a β t : ℝ) :
    ContDiff ℝ 2 (fun η ↦ invLogTransform μ₀ σ₀ a β t η) := by
  rw [show (fun η ↦ invLogTransform μ₀ σ₀ a β t η) =
      fun η ↦ Real.exp (σ₀ * η + μ₀ + (a - β) * t) from
        funext fun η ↦ invLogTransform_apply μ₀ σ₀ a β t η]
  exact (((contDiff_const.mul contDiff_id).add contDiff_const).add contDiff_const).exp

/-- Spatial derivative of `x ↦ logTransform μ₀ σ₀ a β t x` for `x > 0`. -/
theorem hasDerivAt_logTransform_x (μ₀ σ₀ a β t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun ξ ↦ logTransform μ₀ σ₀ a β t ξ) (x⁻¹ / σ₀) x := by
  convert ((Real.hasDerivAt_log hx.ne').sub_const (μ₀ + (a - β) * t)).div_const σ₀ using 1
  ext ξ; exact logTransform_apply μ₀ σ₀ a β t ξ

/-- Temporal derivative of `τ ↦ logTransform μ₀ σ₀ a β τ x`. -/
theorem hasDerivAt_logTransform_t (μ₀ σ₀ a β t x : ℝ) :
    HasDerivAt (fun τ ↦ logTransform μ₀ σ₀ a β τ x) (-(a - β) / σ₀) t := by
  have hmul : HasDerivAt (fun τ : ℝ ↦ (a - β) * τ) (a - β) t := by
    simpa using (hasDerivAt_id t).const_mul (a - β)
  have hlin : HasDerivAt (fun τ : ℝ ↦ Real.log x - (μ₀ + (a - β) * τ)) (0 - (a - β)) t :=
    (hasDerivAt_const t (Real.log x)).sub (hmul.const_add μ₀)
  simpa [zero_sub, logTransform_apply] using hlin.div_const σ₀

/-- Centered infinitesimal drift `γ(q) = α(q) - α(0)` (`eq:defn-alpha-gamma`). -/
def gammaDrift (R : ℝ → ℝ) (q : ℝ) : ℝ :=
  infinitesimalMean R q - infinitesimalMean R 0

/-- Unapplied definitional equation for `gammaDrift`. -/
theorem gammaDrift_def :
    gammaDrift = fun (R : ℝ → ℝ) (q : ℝ) ↦
      infinitesimalMean R q - infinitesimalMean R 0 := (rfl)

/-- Applied characterization of `gammaDrift`. -/
@[simp, grind =]
theorem gammaDrift_apply (R : ℝ → ℝ) (q : ℝ) :
    gammaDrift R q = infinitesimalMean R q - infinitesimalMean R 0 := (rfl)

/-- Decomposition `α(q) = α(0) + γ(q)`. -/
theorem infinitesimalMean_eq_add_gammaDrift (R : ℝ → ℝ) (q : ℝ) :
    infinitesimalMean R q = infinitesimalMean R 0 + gammaDrift R q := by
  rw [gammaDrift_apply]; ring

/-- Log-transformed probability density `h(y, t) = σ₀ * ψ_t(y) * f(ψ_t(y), t)`
(`eq:distr-transform`). -/
def logDensityTransform (μ₀ σ₀ a β : ℝ) (f : ℝ → ℝ → ℝ) (y t : ℝ) : ℝ :=
  σ₀ * invLogTransform μ₀ σ₀ a β t y * f (invLogTransform μ₀ σ₀ a β t y) t

/-- Unapplied definitional equation for `logDensityTransform`. -/
theorem logDensityTransform_def :
    logDensityTransform = fun (μ₀ σ₀ a β : ℝ) (f : ℝ → ℝ → ℝ) (y t : ℝ) ↦
      σ₀ * invLogTransform μ₀ σ₀ a β t y * f (invLogTransform μ₀ σ₀ a β t y) t := (rfl)

/-- Applied characterization of `logDensityTransform`. -/
@[simp, grind =]
theorem logDensityTransform_apply (μ₀ σ₀ a β : ℝ) (f : ℝ → ℝ → ℝ) (y t : ℝ) :
    logDensityTransform μ₀ σ₀ a β f y t =
      σ₀ * invLogTransform μ₀ σ₀ a β t y * f (invLogTransform μ₀ σ₀ a β t y) t := (rfl)

/-- Log-transformed CDF `H(y, t) = F(ψ_t(y), t)` (`eq:distr-transform`). -/
def logCDFTransform (μ₀ σ₀ a β : ℝ) (F : ℝ → ℝ → ℝ) (y t : ℝ) : ℝ :=
  F (invLogTransform μ₀ σ₀ a β t y) t

/-- Unapplied definitional equation for `logCDFTransform`. -/
theorem logCDFTransform_def :
    logCDFTransform = fun (μ₀ σ₀ a β : ℝ) (F : ℝ → ℝ → ℝ) (y t : ℝ) ↦
      F (invLogTransform μ₀ σ₀ a β t y) t := (rfl)

/-- Applied characterization of `logCDFTransform`. -/
@[simp, grind =]
theorem logCDFTransform_apply (μ₀ σ₀ a β : ℝ) (F : ℝ → ℝ → ℝ) (y t : ℝ) :
    logCDFTransform μ₀ σ₀ a β F y t = F (invLogTransform μ₀ σ₀ a β t y) t := (rfl)

/-- Derivative relation `∂_y H(y, t) = h(y, t)` (`eq:distr-transform`). -/
theorem hasDerivAt_logCDFTransform (μ₀ σ₀ a β : ℝ) (f F : ℝ → ℝ → ℝ) (y t : ℝ)
    (hF : HasDerivAt (fun ξ ↦ F ξ t) (f (invLogTransform μ₀ σ₀ a β t y) t)
      (invLogTransform μ₀ σ₀ a β t y)) :
    HasDerivAt (fun η ↦ logCDFTransform μ₀ σ₀ a β F η t)
      (logDensityTransform μ₀ σ₀ a β f y t) y := by
  have hcomp := hF.comp y (hasDerivAt_invLogTransform_y μ₀ σ₀ a β t y)
  convert hcomp using 1
  · ext η; exact logCDFTransform_apply μ₀ σ₀ a β F η t
  · rw [logDensityTransform_apply]; ring

/-- Integral change-of-variables relation `∫_{-∞}^y h(η, t) dη = ∫_{(0, ψ_t(y)]} f(ξ, t) dξ`
for `σ₀ > 0` (`eq:distr-transform`). -/
theorem integral_Iic_logDensityTransform (μ₀ : ℝ) {σ₀ : ℝ} (hσ : 0 < σ₀) (a β : ℝ)
    (f : ℝ → ℝ → ℝ) (y t : ℝ) :
    ∫ η in Set.Iic y, logDensityTransform μ₀ σ₀ a β f η t =
      ∫ ξ in Set.Ioc 0 (invLogTransform μ₀ σ₀ a β t y), f ξ t := by
  let ψ : ℝ → ℝ := fun η ↦ invLogTransform μ₀ σ₀ a β t η
  let ψ' : ℝ → ℝ := fun η ↦ σ₀ * ψ η
  have hψ_deriv : ∀ η ∈ Set.Iic y, HasDerivWithinAt ψ (ψ' η) (Set.Iic y) η :=
    fun η _ ↦ (hasDerivAt_invLogTransform_y μ₀ σ₀ a β t η).hasDerivWithinAt
  have hψ_inj : Set.InjOn ψ (Set.Iic y) := fun η₁ _ η₂ _ h ↦ by
    have hlog := congrArg Real.log h
    simp only [ψ, invLogTransform_apply, Real.log_exp] at hlog
    exact mul_left_cancel₀ hσ.ne' (by linarith)
  have hψ_im : ψ '' Set.Iic y = Set.Ioc 0 (ψ y) := by
    ext ξ
    simp only [Set.mem_image, Set.mem_Iic, Set.mem_Ioc, ψ, invLogTransform_apply]
    constructor
    · rintro ⟨η, hη, rfl⟩
      refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr ?_⟩
      linarith [mul_le_mul_of_nonneg_left hη hσ.le]
    · rintro ⟨hξ0, hξy⟩
      refine ⟨(Real.log ξ - (μ₀ + (a - β) * t)) / σ₀, ?_, ?_⟩
      · have hlog := Real.log_le_log hξ0 hξy
        rw [Real.log_exp] at hlog
        exact (div_le_iff₀' hσ).mpr (by linarith)
      · rw [mul_div_cancel₀ _ hσ.ne']
        have hsum : Real.log ξ - (μ₀ + (a - β) * t) + μ₀ + (a - β) * t = Real.log ξ := by ring
        rw [hsum, Real.exp_log hξ0]
  have heq := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Iic
    hψ_deriv hψ_inj (fun ξ ↦ f ξ t)
  rw [hψ_im] at heq
  rw [heq]
  refine setIntegral_congr_fun measurableSet_Iic fun η _ ↦ ?_
  rw [logDensityTransform_apply, smul_eq_mul,
    abs_of_pos (mul_pos hσ (invLogTransform_pos _ _ _ _ _ _))]

/-- When `F(x, t) = ∫ ξ in (0 : ℝ)..x, f ξ t` and `σ₀ > 0`, `∫_{-∞}^y h(η, t) dη = H(y, t)`
(`eq:distr-transform`). -/
theorem logCDFTransform_eq_integral_Iic (μ₀ : ℝ) {σ₀ : ℝ} (hσ : 0 < σ₀) (a β : ℝ)
    (f F : ℝ → ℝ → ℝ) (y t : ℝ)
    (hF : F (invLogTransform μ₀ σ₀ a β t y) t =
      ∫ ξ in (0 : ℝ)..(invLogTransform μ₀ σ₀ a β t y), f ξ t) :
    logCDFTransform μ₀ σ₀ a β F y t =
      ∫ η in Set.Iic y, logDensityTransform μ₀ σ₀ a β f η t := by
  rw [integral_Iic_logDensityTransform μ₀ hσ a β f y t, logCDFTransform_apply, hF,
    intervalIntegral.integral_of_le (invLogTransform_pos μ₀ σ₀ a β t y).le]

/-! ### Appendix A.1: Log-Scale Itô SDE (`eq:defn-Y`, `eq:log-sde`) -/

private lemma deriv_log_on_Ioi {x : ℝ} (hx : 0 < x) :
    deriv Real.log x = x⁻¹ ∧ deriv (deriv Real.log) x = -(x ^ 2)⁻¹ := by
  have hd1 : deriv Real.log x = x⁻¹ := (Real.hasDerivAt_log hx.ne').deriv
  have hev : deriv Real.log =ᶠ[nhds x] fun ξ : ℝ ↦ ξ⁻¹ := by
    filter_upwards [Ioi_mem_nhds hx] with ξ hξ
    exact (Real.hasDerivAt_log hξ.ne').deriv
  have hd2 : deriv (deriv Real.log) x = -(x ^ 2)⁻¹ := by
    rw [Filter.EventuallyEq.deriv_eq hev, (hasDerivAt_inv hx.ne').deriv]
  exact ⟨hd1, hd2⟩

private lemma isItoProcess_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {Z μ σ : ℝ≥0 → Ω → ℝ} (hZ : IsItoProcess ℱ W P Z μ σ) (c : ℝ) :
    IsItoProcess ℱ W P (fun u ω ↦ c * Z u ω) (fun u ω ↦ c * μ u ω)
      (fun u ω ↦ c * σ u ω) := by
  have hW := hZ.isFilteredPreBrownian
  refine ⟨hW, hZ.ae_continuous_W, hZ.isStronglyPredictable_X.const_mul c,
    hZ.ae_continuous_X.mono fun _ hc ↦ continuous_const.mul hc,
    hZ.stronglyPredictable_drift.const_mul c,
    hZ.ae_integrableOn_drift.mono fun _ hi T ↦ (hi T).const_mul c,
    hZ.locallyBrownianIntegrable_diff.const_mul c, ?_⟩
  filter_upwards [hZ.eq_indist,
    hW.localItoIntegral_const_mul_indist hZ.ae_continuous_W c hZ.locallyBrownianIntegrable_diff]
    with ω hz hcm t
  have hmul := congrArg (c * ·) (hz t)
  rw [mul_add, mul_add, ← integral_const_mul, ← hcm t] at hmul
  exact hmul

private lemma isItoProcess_linear_time {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (r : ℝ) :
    IsItoProcess ℱ W P (fun u _ ↦ r * (u : ℝ)) (fun _ _ ↦ r) 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hpred : IsStronglyPredictable ℱ (fun (u : ℝ≥0) (_ : Ω) ↦ r * (u : ℝ)) :=
    ((continuous_const.mul NNReal.continuous_coe).measurable.comp
      ℱ.measurable_fst_predictable).stronglyMeasurable
  refine ⟨hW, hc, hpred, .of_forall fun _ ↦ continuous_const.mul NNReal.continuous_coe,
    stronglyMeasurable_const,
    .of_forall (fun _ T ↦ integrableOn_const (hs := by
      rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)),
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
  rw [h0 t]
  simp only [NNReal.coe_zero, mul_zero, zero_add, Pi.zero_apply, add_zero, setIntegral_const,
    smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
  ring

private lemma isItoProcess_congr_drift_diff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {Z μ₁ σ₁ μ₂ σ₂ : ℝ≥0 → Ω → ℝ} (hZ : IsItoProcess ℱ W P Z μ₁ σ₁)
    (hμ₂_pred : IsStronglyPredictable ℱ μ₂)
    (hσ₂_loc : LocallyBrownianIntegrable ℱ P σ₂)
    (hμ_ae : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, μ₁ u ω = μ₂ u ω)
    (hσ_ae : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, σ₁ u ω = σ₂ u ω) :
    IsItoProcess ℱ W P Z μ₂ σ₂ := by
  have hW := hZ.isFilteredPreBrownian
  have hμ₂_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ₂ s ω) (Ioc 0 T) nnvolume := by
    filter_upwards [hZ.ae_integrableOn_drift, hμ_ae] with ω hi heq T
    exact (hi T).congr_fun (fun s _ ↦ heq s) measurableSet_Ioc
  have hloc_congr : hW.localItoIntegral σ₁ ≡ᵐ[P] hW.localItoIntegral σ₂ := by
    refine hW.localItoIntegral_congr_indist hZ.ae_continuous_W
      hZ.locallyBrownianIntegrable_diff hσ₂_loc.isStronglyPredictable fun T ↦ ?_
    filter_upwards [hσ_ae] with ω heq
    exact Filter.Eventually.of_forall fun s ↦ heq s
  refine ⟨hW, hZ.ae_continuous_W, hZ.isStronglyPredictable_X, hZ.ae_continuous_X,
    hμ₂_pred, hμ₂_int, hσ₂_loc, ?_⟩
  filter_upwards [hZ.eq_indist, hμ_ae, hloc_congr] with ω hz heq hloc t
  have h1 := hz t
  have hint : ∫ s in Ioc 0 t, μ₁ s ω ∂nnvolume = ∫ s in Ioc 0 t, μ₂ s ω ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ heq s
  rw [hint, hloc t] at h1
  exact h1

/-- Constant-`R` logarithmic representation (`eq:defn-Y`): if `X` solves the agent-based SDE with
constant growth `R _ = Rstar` and stays strictly positive `P`-a.s., then `log ∘ X` is an Itô
process with constant drift `α - β` and constant diffusion `√(2β)`. -/
theorem isItoProcess_log_of_const_growth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {Rstar V : ℝ} {F : ℝ → ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsAgentIncomeProcess (fun _ ↦ Rstar) V F 0 ℱ W P X)
    (hX_pos : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, 0 < X u ω) :
    IsItoProcess ℱ W P (fun u ω ↦ Real.log (X u ω))
      (fun _ _ ↦ infinitesimalMean (fun _ ↦ Rstar) 0 - infinitesimalVar V)
      (fun _ _ ↦ √(2 * infinitesimalVar V)) := by
  have hX' := (isAgentIncomeProcess_iff (fun _ ↦ Rstar) V F 0 ℱ W P X).mp hX
  have hW := hX'.isFilteredPreBrownian
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hlog_cd : ContDiffOn ℝ 2 Real.log (Set.Ioi 0) :=
    fun x hx ↦ (Real.contDiffAt_log.mpr (Set.mem_Ioi.mp hx).ne').contDiffWithinAt
  have hcomp := hX'.comp_contDiffOn isOpen_Ioi hlog_cd Real.measurable_log hX_pos
  refine isItoProcess_congr_drift_diff hcomp stronglyMeasurable_const
    ((locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const) ?_ ?_
  · filter_upwards [hX_pos] with ω hpos u
    have hx := hpos u
    obtain ⟨hd1, hd2⟩ := deriv_log_on_Ioi hx
    rw [hd1, hd2, infinitesimalMean_apply, infinitesimalMean_apply]
    have hsq : √(2 * infinitesimalVar V) ^ 2 = 2 * infinitesimalVar V :=
      Real.sq_sqrt (mul_nonneg zero_le_two (infinitesimalVar_nonneg V))
    have hne : X u ω ≠ 0 := hx.ne'
    calc (X u ω)⁻¹ * (Real.log (1 + Rstar / 100) * X u ω) +
          (1 / 2) * -(X u ω ^ 2)⁻¹ * (√(2 * infinitesimalVar V) * X u ω) ^ 2
        = Real.log (1 + Rstar / 100) - (1 / 2) * √(2 * infinitesimalVar V) ^ 2 := by
          field_simp [hne]; ring
      _ = Real.log (1 + Rstar / 100) - infinitesimalVar V := by rw [hsq]; ring
  · filter_upwards [hX_pos] with ω hpos u
    have hx := hpos u
    obtain ⟨hd1, _⟩ := deriv_log_on_Ioi hx
    rw [hd1]
    have hne : X u ω ≠ 0 := hx.ne'
    field_simp [hne]

/-- Integral form of `eq:defn-Y`: for constant growth `R _ = Rstar`,
`log (X u ω) = log (X 0 ω) + (α - β) * u + √(2β) * W u ω` up to `P`-indistinguishability. -/
theorem log_indist_of_const_growth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {Rstar V : ℝ} {F : ℝ → ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsAgentIncomeProcess (fun _ ↦ Rstar) V F 0 ℱ W P X)
    (hX_pos : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, 0 < X u ω) :
    (fun u ω ↦ Real.log (X u ω)) ≡ᵐ[P] fun u ω ↦
      Real.log (X 0 ω) +
        (infinitesimalMean (fun _ ↦ Rstar) 0 - infinitesimalVar V) * (u : ℝ) +
        √(2 * infinitesimalVar V) * W u ω := by
  have hlog := isItoProcess_log_of_const_growth hX hX_pos
  have hW := hlog.isFilteredPreBrownian
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hconst := hW.localItoIntegral_const_indist hlog.ae_continuous_W
    (ξ := fun _ ↦ √(2 * infinitesimalVar V)) stronglyMeasurable_const
  filter_upwards [hlog.eq_indist, hconst, hW.eval_zero_ae_eq_zero] with ω heq hito hW0 u
  have hu := heq u
  rw [hito u, hW0, sub_zero, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
    tsub_zero, ENNReal.coe_toReal, mul_comm (u : ℝ)] at hu
  exact hu

/-- General log-scale SDE (`eq:log-sde`): for `σ₀ ≠ 0`, `a = α(0)`, `β = infinitesimalVar V`,
the transformed process `Y(t) = φ_t(X(t))` solves `dY = (γ(H(Y, t))/σ₀) dt + (√(2β)/σ₀) dW`. -/
theorem isItoProcess_logTransform {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {R : ℝ → ℝ} {V μ₀ σ₀ : ℝ} {F : ℝ → ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hσ : σ₀ ≠ 0) (hR_meas : Measurable R)
    (hF_meas : Measurable (Function.uncurry F))
    (hX : IsAgentIncomeProcess R V F 0 ℱ W P X)
    (hX_pos : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, 0 < X u ω) :
    let a := infinitesimalMean R 0
    let β := infinitesimalVar V
    let Y : ℝ≥0 → Ω → ℝ := fun u ω ↦ logTransform μ₀ σ₀ a β u (X u ω)
    let H := logCDFTransform μ₀ σ₀ a β F
    IsItoProcess ℱ W P Y
      (fun u ω ↦ gammaDrift R (H (Y u ω) u) / σ₀)
      (fun _ _ ↦ √(2 * β) / σ₀) := by
  intro a β Y H
  have hX' := (isAgentIncomeProcess_iff R V F 0 ℱ W P X).mp hX
  have hW := hX'.isFilteredPreBrownian
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hlog_cd : ContDiffOn ℝ 2 Real.log (Set.Ioi 0) :=
    fun x hx ↦ (Real.contDiffAt_log.mpr (Set.mem_Ioi.mp hx).ne').contDiffWithinAt
  have hcomp := hX'.comp_contDiffOn isOpen_Ioi hlog_cd Real.measurable_log hX_pos
  have hconst := IsItoProcess.const hW hX'.ae_continuous_W
    (ξ := fun _ ↦ -μ₀) stronglyMeasurable_const
  have hlin := isItoProcess_linear_time hW hX'.ae_continuous_W (-(a - β))
  have hsum := (hcomp.add hconst).add hlin
  have hscaled := isItoProcess_const_mul hsum σ₀⁻¹
  have hY_eq :
      (fun (u : ℝ≥0) (ω : Ω) ↦
        σ₀⁻¹ * (((fun (t : ℝ≥0) (ω : Ω) ↦ Real.log (X t ω)) +
          fun (_ : ℝ≥0) (_ : Ω) ↦ -μ₀) +
          fun (u : ℝ≥0) (_ : Ω) ↦ -(a - β) * (u : ℝ)) u ω) = Y := by
    ext u ω
    simp only [Pi.add_apply, Y, logTransform_apply]
    ring
  rw [hY_eq] at hscaled
  have hμ₂_pred : IsStronglyPredictable ℱ (fun u ω ↦ gammaDrift R (H (Y u ω) u) / σ₀) := by
    have hY_meas : Measurable[ℱ.predictable] (Function.uncurry Y) :=
      hscaled.isStronglyPredictable_X.measurable
    have hu_meas : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (p.1 : ℝ)) :=
      NNReal.continuous_coe.measurable.comp ℱ.measurable_fst_predictable
    have hinv_meas : Measurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ invLogTransform μ₀ σ₀ a β (p.1 : ℝ) (Y p.1 p.2)) := by
      have hexp_arg : Measurable[ℱ.predictable]
          (fun p : ℝ≥0 × Ω ↦ σ₀ * Y p.1 p.2 + μ₀ + (a - β) * (p.1 : ℝ)) :=
        (((measurable_const.mul hY_meas).add measurable_const).add
          (measurable_const.mul hu_meas))
      simpa [Function.comp_def, invLogTransform_apply] using Real.measurable_exp.comp hexp_arg
    have hF_comp : Measurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ H (Y p.1 p.2) (p.1 : ℝ)) := by
      simpa only [Function.comp_def, H, logCDFTransform_apply, Function.uncurry] using
        hF_meas.comp (hinv_meas.prodMk hu_meas)
    have hα_meas : Measurable (infinitesimalMean R) := by
      rw [infinitesimalMean_def]
      simpa [Function.comp_def] using
        Real.measurable_log.comp ((hR_meas.div_const 100).const_add 1)
    have hγ_meas : Measurable (gammaDrift R) := hα_meas.sub measurable_const
    exact ((hγ_meas.comp hF_comp).div_const σ₀).stronglyMeasurable
  have hσ₂_loc : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ √(2 * β) / σ₀) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  refine isItoProcess_congr_drift_diff hscaled hμ₂_pred hσ₂_loc ?_ ?_
  · filter_upwards [hX_pos] with ω hpos u
    have hx := hpos u
    have hne : X u ω ≠ 0 := hx.ne'
    obtain ⟨hd1, hd2⟩ := deriv_log_on_Ioi hx
    have hinv : invLogTransform μ₀ σ₀ a β (u : ℝ) (Y u ω) = X u ω :=
      invLogTransform_logTransform hσ μ₀ a β (u : ℝ) hx
    have hH_eq : H (Y u ω) (u : ℝ) = F (X u ω) ((0 : ℝ≥0) + u) := by
      simp only [H, logCDFTransform_apply, hinv, NNReal.coe_zero, zero_add]
    have hsq : √(2 * β) ^ 2 = 2 * β :=
      Real.sq_sqrt (mul_nonneg zero_le_two (infinitesimalVar_nonneg V))
    simp only [Pi.add_apply, add_zero, hH_eq]
    rw [hd1, hd2, gammaDrift_apply]
    change σ₀⁻¹ * ((X u ω)⁻¹ * (infinitesimalMean R (F (X u ω) (0 + (u : ℝ))) * X u ω) +
        (1 / 2) * -(X u ω ^ 2)⁻¹ * (√(2 * β) * X u ω) ^ 2 + -(a - β)) =
      (infinitesimalMean R (F (X u ω) (0 + (u : ℝ))) - a) / σ₀
    have hmid : (X u ω)⁻¹ * (infinitesimalMean R (F (X u ω) (0 + (u : ℝ))) * X u ω) +
        (1 / 2) * -(X u ω ^ 2)⁻¹ * (√(2 * β) * X u ω) ^ 2 + -(a - β) =
        infinitesimalMean R (F (X u ω) (0 + (u : ℝ))) - a := by
      calc (X u ω)⁻¹ * (infinitesimalMean R (F (X u ω) (0 + (u : ℝ))) * X u ω) +
            (1 / 2) * -(X u ω ^ 2)⁻¹ * (√(2 * β) * X u ω) ^ 2 + -(a - β)
          = infinitesimalMean R (F (X u ω) (0 + (u : ℝ))) - (1 / 2) * √(2 * β) ^ 2 -
              (a - β) := by
            field_simp [hne]; ring
        _ = infinitesimalMean R (F (X u ω) (0 + (u : ℝ))) - a := by rw [hsq]; ring
    rw [hmid, div_eq_inv_mul]
  · filter_upwards [hX_pos] with ω hpos u
    have hx := hpos u
    have hne : X u ω ≠ 0 := hx.ne'
    obtain ⟨hd1, _⟩ := deriv_log_on_Ioi hx
    simp only [Pi.add_apply, Pi.zero_apply, add_zero]
    rw [hd1, div_eq_inv_mul]
    change σ₀⁻¹ * ((X u ω)⁻¹ * (√(2 * β) * X u ω)) = σ₀⁻¹ * √(2 * β)
    field_simp [hne]

/-! ### Appendix A.2: Log-Scale PDE, `-∞` CDF Repair, and Porous Media Reduction -/

private lemma hasDerivAt_invLogTransform_pair (μ₀ σ₀ a β t y : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (invLogTransform μ₀ σ₀ a β τ y, τ))
      ((a - β) * invLogTransform μ₀ σ₀ a β t y, 1) t :=
  HasDerivAt.prodMk (hasDerivAt_invLogTransform_t μ₀ σ₀ a β t y) (hasDerivAt_id t)

private lemma logPDFPDE_of_linear_pde
    {R : ℝ → ℝ} {V : ℝ} {f F : ℝ → ℝ → ℝ}
    {μ₀ σ₀ : ℝ} (hσ : σ₀ ≠ 0)
    (hPDE : ∀ x > 0, ∀ t > (0 : ℝ),
      DifferentiableAt ℝ (f x) t ∧
        DifferentiableAt ℝ (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * f ξ t) x ∧
        DifferentiableAt ℝ (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t) x ∧
        DifferentiableAt ℝ (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t)) x ∧
        deriv (f x) t + deriv (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * f ξ t) x =
          deriv (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t)) x)
    (hC1 : ContDiffOn ℝ 1 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    {t : ℝ} (ht : 0 < t)
    (hC2 : ContDiffOn ℝ 2 (fun ξ ↦ f ξ t) (Set.Ioi 0))
    (y : ℝ) :
    let a := infinitesimalMean R 0
    let β := infinitesimalVar V
    let h := logDensityTransform μ₀ σ₀ a β f
    let H := logCDFTransform μ₀ σ₀ a β F
    deriv (h y) t + (1 / σ₀) * deriv (fun η ↦ gammaDrift R (H η t) * h η t) y =
      (β / σ₀ ^ 2) * deriv (deriv (fun η ↦ h η t)) y := by
  intro a β h H
  let ψ : ℝ → ℝ → ℝ := fun τ η ↦ invLogTransform μ₀ σ₀ a β τ η
  let x : ℝ := ψ t y
  have hx : 0 < x := invLogTransform_pos μ₀ σ₀ a β t y
  obtain ⟨_, hdiff_g1, _, _, h_eq_pde⟩ := hPDE x hx t ht
  have hC2_xf : ContDiffOn ℝ 2 (fun ξ : ℝ ↦ ξ * f ξ t) (Set.Ioi 0) :=
    contDiffOn_id.mul hC2
  have hg2_diff : ∀ ξ ∈ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ (fun ζ : ℝ ↦ ζ * f ζ t) ξ := fun ξ hξ ↦
    (hC2_xf.contDiffAt (Ioi_mem_nhds hξ)).differentiableAt (by decide)
  have hf_diff_x : DifferentiableAt ℝ (fun ξ ↦ f ξ t) x :=
    (hC2.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by decide)
  have hxt_mem : (x, t) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := ⟨hx, ht⟩
  have hopen_xt : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hf_at : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (x, t)) (x, t) :=
    ((hC1.contDiffAt (hopen_xt.mem_nhds hxt_mem)).differentiableAt one_ne_zero).hasFDerivAt
  have hL10 : fderiv ℝ (Function.uncurry f) (x, t) (1, 0) = deriv (fun ξ ↦ f ξ t) x := by
    have hpair1 : HasDerivAt (fun ξ : ℝ ↦ (ξ, t)) (1, 0) x :=
      HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x t)
    have hcomp := hf_at.comp_hasDerivAt (f := fun ξ : ℝ ↦ (ξ, t)) x hpair1
    simpa [Function.comp_def, Function.uncurry] using hcomp.deriv.symm
  have hL01 : fderiv ℝ (Function.uncurry f) (x, t) (0, 1) = deriv (f x) t := by
    have hpair2 : HasDerivAt (fun τ : ℝ ↦ (x, τ)) (0, 1) t :=
      HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t)
    have hcomp := hf_at.comp_hasDerivAt (f := fun τ : ℝ ↦ (x, τ)) t hpair2
    simpa [Function.comp_def, Function.uncurry] using hcomp.deriv.symm
  have hf_tau : HasDerivAt (fun τ ↦ f (ψ τ y) τ)
      ((a - β) * x * deriv (fun ξ ↦ f ξ t) x + deriv (f x) t) t := by
    have hcomp := hf_at.comp_hasDerivAt
      (f := fun τ : ℝ ↦ (invLogTransform μ₀ σ₀ a β τ y, τ)) t
      (hasDerivAt_invLogTransform_pair μ₀ σ₀ a β t y)
    have hlin : fderiv ℝ (Function.uncurry f) (x, t) ((a - β) * x, 1) =
        (a - β) * x * deriv (fun ξ ↦ f ξ t) x + deriv (f x) t := by
      have hvec : ((a - β) * x, (1 : ℝ)) = ((a - β) * x) • (1, 0) + (1 : ℝ) • (0, 1) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul, hL10, hL01]
    rw [hlin] at hcomp
    simpa [Function.comp_def, Function.uncurry, ψ] using hcomp
  have hh_t : deriv (h y) t =
      σ₀ * (a - β) * x * f x t +
        σ₀ * x * ((a - β) * x * deriv (fun ξ ↦ f ξ t) x + deriv (f x) t) := by
    have hpref : HasDerivAt (fun τ ↦ σ₀ * ψ τ y) (σ₀ * ((a - β) * x)) t :=
      (hasDerivAt_invLogTransform_t μ₀ σ₀ a β t y).const_mul σ₀
    have hmul : HasDerivAt (h y)
        (σ₀ * ((a - β) * x) * f (ψ t y) t +
          σ₀ * ψ t y * ((a - β) * x * deriv (fun ξ ↦ f ξ t) x + deriv (f x) t)) t :=
      (hpref.mul hf_tau).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ by
          simp only [h, logDensityTransform_apply, ψ, Pi.mul_apply])
    rw [hmul.deriv]
    ring
  let g₁ : ℝ → ℝ := fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * f ξ t
  let g₂ : ℝ → ℝ := fun ξ ↦ ξ * f ξ t
  have hg₂_x : deriv g₂ x = f x t + x * deriv (fun ξ ↦ f ξ t) x := by
    have hprod : HasDerivAt g₂ (1 * f x t + x * deriv (fun ξ ↦ f ξ t) x) x :=
      ((hasDerivAt_id x).mul hf_diff_x.hasDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ξ ↦ by simp only [g₂, Pi.mul_apply, id_eq])
    simpa using hprod.deriv
  have hflux_y : deriv (fun η ↦ gammaDrift R (H η t) * h η t) y =
      (σ₀ * deriv g₁ x - σ₀ * a * deriv g₂ x) * (σ₀ * x) := by
    have hdiff_sub : HasDerivAt (fun ξ ↦ σ₀ * g₁ ξ - σ₀ * a * g₂ ξ)
        (σ₀ * deriv g₁ x - σ₀ * a * deriv g₂ x) x :=
      (hdiff_g1.hasDerivAt.const_mul σ₀).sub ((hg2_diff x hx).hasDerivAt.const_mul (σ₀ * a))
    have hcomp : HasDerivAt (fun η ↦ gammaDrift R (H η t) * h η t)
        ((σ₀ * deriv g₁ x - σ₀ * a * deriv g₂ x) * (σ₀ * x)) y :=
      (hdiff_sub.comp y (hasDerivAt_invLogTransform_y μ₀ σ₀ a β t y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun η ↦ by
          simp only [Function.comp_def, g₁, g₂, H, h, logCDFTransform_apply,
            logDensityTransform_apply, gammaDrift_apply, a]
          ring)
    exact hcomp.deriv
  let g₃ : ℝ → ℝ := fun ξ ↦ ξ * deriv g₂ ξ
  have hg₂_C2 : ContDiffOn ℝ 2 g₂ (Set.Ioi 0) := hC2_xf
  have hdg₂_diff : DifferentiableAt ℝ (deriv g₂) x := by
    have hd1 : ContDiffOn ℝ 1 (deriv g₂) (Set.Ioi 0) :=
      hg₂_C2.deriv_of_isOpen isOpen_Ioi (by norm_num)
    exact (hd1.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by decide)
  have hh_deriv_all : ∀ η : ℝ,
      deriv (fun ζ ↦ h ζ t) η = σ₀ ^ 2 * g₃ (ψ t η) := fun η ↦ by
    have hη_pos : 0 < ψ t η := invLogTransform_pos μ₀ σ₀ a β t η
    have hcomp : HasDerivAt (fun ζ ↦ h ζ t)
        (σ₀ * deriv g₂ (ψ t η) * (σ₀ * ψ t η)) η :=
      (((hg2_diff (ψ t η) hη_pos).hasDerivAt.const_mul σ₀).comp η
        (hasDerivAt_invLogTransform_y μ₀ σ₀ a β t η)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ζ ↦ by
          simp only [Function.comp_def, h, logDensityTransform_apply, ψ]
          ring)
    rw [hcomp.deriv]
    dsimp [g₃]
    ring
  have hh_y2 : deriv (deriv (fun η ↦ h η t)) y =
      σ₀ ^ 2 * deriv g₃ x * (σ₀ * x) := by
    have hg₃_diff : HasDerivAt g₃ (deriv g₃ x) x :=
      ((hasDerivAt_id x).mul hdg₂_diff.hasDerivAt).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (deriv (fun η ↦ h η t))
        (σ₀ ^ 2 * deriv g₃ x * (σ₀ * x)) y :=
      ((hg₃_diff.const_mul (σ₀ ^ 2)).comp y
        (hasDerivAt_invLogTransform_y μ₀ σ₀ a β t y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun η ↦ by
          simp only [Function.comp_def]
          exact hh_deriv_all η)
    exact hcomp.deriv
  have hdiff_ev : deriv (fun ξ ↦ β * ξ ^ 2 * f ξ t) =ᶠ[nhds x]
      fun ξ ↦ β * g₂ ξ + β * g₃ ξ := by
    filter_upwards [Ioi_mem_nhds hx] with ξ hξ
    have hg₂_ξ := (hg2_diff ξ hξ).hasDerivAt
    have hξ_id : HasDerivAt (fun ζ : ℝ ↦ β * ζ) β ξ := by
      simpa using (hasDerivAt_id ξ).const_mul β
    have hprod : HasDerivAt (fun ζ ↦ β * ζ ^ 2 * f ζ t)
        (β * g₂ ξ + β * ξ * deriv g₂ ξ) ξ :=
      (hξ_id.mul hg₂_ξ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ζ ↦ by simp only [Pi.mul_apply]; ring)
    rw [hprod.deriv]
    dsimp [g₃]
    ring
  have h_diff2 : deriv (deriv (fun ξ ↦ β * ξ ^ 2 * f ξ t)) x =
      β * deriv g₂ x + β * deriv g₃ x := by
    rw [Filter.EventuallyEq.deriv_eq hdiff_ev]
    have hsum : HasDerivAt (fun ζ ↦ β * g₂ ζ + β * g₃ ζ)
        (β * deriv g₂ x + β * (1 * deriv g₂ x + x * deriv (deriv g₂) x)) x :=
      (((hg2_diff x hx).hasDerivAt.const_mul β).add
        (((hasDerivAt_id x).mul hdg₂_diff.hasDerivAt).const_mul β)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ζ ↦ by
          simp only [g₂, g₃, Pi.add_apply, Pi.mul_apply, id_eq])
    have hg₃_x : deriv g₃ x = deriv g₂ x + x * deriv (deriv g₂) x := by
      have hg₃_d : HasDerivAt g₃ (1 * deriv g₂ x + x * deriv (deriv g₂) x) x :=
        ((hasDerivAt_id x).mul hdg₂_diff.hasDerivAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun ζ ↦ by simp only [g₃, Pi.mul_apply, id_eq])
      simpa using hg₃_d.deriv
    rw [hsum.deriv, hg₃_x, one_mul]
  have hh_t' : deriv (h y) t =
      σ₀ * x * deriv (f x) t + σ₀ * (a - β) * x * deriv g₂ x := by
    rw [hh_t, hg₂_x]; ring
  rw [hh_t', hflux_y, hh_y2]
  have hcalc : σ₀ * x * deriv (f x) t + σ₀ * (a - β) * x * deriv g₂ x +
      1 / σ₀ * ((σ₀ * deriv g₁ x - σ₀ * a * deriv g₂ x) * (σ₀ * x)) =
      σ₀ * x * (deriv (f x) t + deriv g₁ x - β * deriv g₂ x) := by
    field_simp [hσ]
    ring
  rw [hcalc]
  have h_rhs : β / σ₀ ^ 2 * (σ₀ ^ 2 * deriv g₃ x * (σ₀ * x)) =
      σ₀ * x * (β * deriv g₃ x) := by
    field_simp [hσ]
  rw [h_rhs]
  have h_pde' : deriv (f x) t + deriv g₁ x = β * deriv g₂ x + β * deriv g₃ x := by
    have h0 := h_eq_pde
    dsimp [g₁]
    rw [← h_diff2]
    exact h0
  rw [h_pde']
  ring

/-- Log-scale PDF conservation PDE (`eq:log-pde`): if `(f, F)` is a `C^{2,1}` classical solution
of `IsIncomePDFSolution` (`t₀ = 0`), then `h = logDensityTransform` and `H = logCDFTransform`
(with `a = α(0)`, `β = infinitesimalVar V`) solve the log-scale conservation PDE and satisfy the
initial condition `h(y, 0) = σ₀ exp(σ₀ y + μ₀) f₀(exp(σ₀ y + μ₀))`. -/
theorem logPDFPDE_of_incomePDFPDE
    {R : ℝ → ℝ} {V : ℝ} {f₀ : ℝ → ℝ} {f F : ℝ → ℝ → ℝ}
    {μ₀ σ₀ : ℝ} (hσ : σ₀ ≠ 0)
    (hPDF : IsIncomePDFSolution R V 0 f₀ f F)
    (hC1 : ContDiffOn ℝ 1 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    {t : ℝ} (ht : 0 < t)
    (hC2 : ContDiffOn ℝ 2 (fun ξ ↦ f ξ t) (Set.Ioi 0))
    (y : ℝ) :
    let a := infinitesimalMean R 0
    let β := infinitesimalVar V
    let h := logDensityTransform μ₀ σ₀ a β f
    let H := logCDFTransform μ₀ σ₀ a β F
    deriv (h y) t + (1 / σ₀) * deriv (fun η ↦ gammaDrift R (H η t) * h η t) y =
      (β / σ₀ ^ 2) * deriv (deriv (fun η ↦ h η t)) y ∧
      h y 0 = σ₀ * Real.exp (σ₀ * y + μ₀) * f₀ (Real.exp (σ₀ * y + μ₀)) := by
  intro a β h H
  refine ⟨logPDFPDE_of_linear_pde hσ (isIncomePDFSolution_iff R V 0 f₀ f F |>.mp hPDF).2.1
    hC1 ht hC2 y, ?_⟩
  have h0 := (isIncomePDFSolution_iff R V 0 f₀ f F |>.mp hPDF).2.2.1
    (Real.exp (σ₀ * y + μ₀)) (Real.exp_pos _).le
  simp only [h, logDensityTransform_apply, invLogTransform_apply, mul_zero, add_zero, h0]

/-- Smoothness of `η ↦ logDensityTransform μ₀ σ₀ a β f η t` from `ContDiffOn ℝ 2` of `f(·, t)` on
`(0, ∞)`. -/
theorem contDiff_logDensityTransform (μ₀ σ₀ a β : ℝ) {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hC2 : ContDiffOn ℝ 2 (fun ξ ↦ f ξ t) (Set.Ioi 0)) :
    ContDiff ℝ 2 (fun η ↦ logDensityTransform μ₀ σ₀ a β f η t) := by
  have hψ := contDiff_invLogTransform_y μ₀ σ₀ a β t
  have hf_comp : ContDiff ℝ 2 (fun η ↦ f (invLogTransform μ₀ σ₀ a β t η) t) := by
    rw [contDiff_iff_contDiffAt]
    intro η
    have hmem : invLogTransform μ₀ σ₀ a β t η ∈ Set.Ioi (0 : ℝ) :=
      invLogTransform_pos μ₀ σ₀ a β t η
    exact (hC2.contDiffAt (Ioi_mem_nhds hmem)).comp η hψ.contDiffAt
  have hfun : (fun η ↦ logDensityTransform μ₀ σ₀ a β f η t) =
      fun η ↦ σ₀ * invLogTransform μ₀ σ₀ a β t η * f (invLogTransform μ₀ σ₀ a β t η) t := by
    ext η; exact logDensityTransform_apply μ₀ σ₀ a β f η t
  rw [hfun]
  exact (contDiff_const.mul hψ).mul hf_comp

/-- General flux-vanishing derivation of the repaired log-scale CDF PDE integrated from `-∞`. -/
theorem logCDFPDE_of_logPDFPDE_of_flux
    {R : ℝ → ℝ} {V : ℝ} {σ₀ : ℝ} (hσ : σ₀ ≠ 0) {h H : ℝ → ℝ → ℝ} {t y : ℝ}
    (hPDE : ∀ η ≤ y,
      deriv (h η) t + (1 / σ₀) * deriv (fun ζ ↦ gammaDrift R (H ζ t) * h ζ t) η =
        (infinitesimalVar V / σ₀ ^ 2) * deriv (deriv (fun ζ ↦ h ζ t)) η)
    (hH_eq_y : H y =ᶠ[nhds t] fun τ ↦ ∫ ζ in Set.Iic y, h ζ τ)
    (hH_eq_x : ∀ η < y + 1, H η t = ∫ ζ in Set.Iic η, h ζ t)
    (hh_C2 : ContDiff ℝ 2 (fun η ↦ h η t))
    (hFlux_diff : ∀ η ≤ y, DifferentiableAt ℝ (fun ζ ↦ gammaDrift R (H ζ t) * h ζ t) η)
    (hh_int : IntegrableOn (fun η ↦ h η t) (Set.Iic (y + 1)))
    (hh_dt_int : IntegrableOn (fun η ↦ deriv (h η) t) (Set.Iic y))
    (hLeibniz : HasDerivAt (fun τ ↦ ∫ η in Set.Iic y, h η τ)
      (∫ η in Set.Iic y, deriv (h η) t) t)
    (hFlux_bot : Filter.Tendsto (fun η ↦ gammaDrift R (H η t) * h η t) Filter.atBot (nhds 0))
    (hh'_bot : Filter.Tendsto (deriv (fun η ↦ h η t)) Filter.atBot (nhds 0)) :
    deriv (H y) t + (1 / σ₀) * gammaDrift R (H y t) * h y t =
      (infinitesimalVar V / σ₀ ^ 2) * deriv (deriv (fun η ↦ H η t)) y := by
  have hHt : deriv (H y) t = ∫ η in Set.Iic y, deriv (h η) t :=
    (hLeibniz.congr_of_eventuallyEq hH_eq_y).deriv
  have hh_cont : Continuous (fun η ↦ h η t) := hh_C2.continuous
  have hH_deriv_x : ∀ η < y + 1, HasDerivAt (fun ζ ↦ H ζ t) (h η t) η := by
    intro η hη
    let a₀ := η - 1
    have ha₀ : a₀ < η := by linarith
    have hint_int : IntervalIntegrable (fun ζ ↦ h ζ t) volume a₀ η :=
      hh_cont.intervalIntegrable a₀ η
    have hsm : StronglyMeasurableAtFilter (fun ζ ↦ h ζ t) (nhds η) volume :=
      hh_cont.stronglyMeasurable.stronglyMeasurableAtFilter
    have hftc := (intervalIntegral.integral_hasDerivAt_right hint_int hsm
      hh_cont.continuousAt).const_add (∫ ζ in Set.Iic a₀, h ζ t)
    refine hftc.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ha₀ hη] with ζ hζ
    have hint_a₀ : IntegrableOn (fun u ↦ h u t) (Set.Iic a₀) :=
      hh_int.mono_set (Set.Iic_subset_Iic.mpr (by linarith [hζ.2]))
    have hint_ζ : IntegrableOn (fun u ↦ h u t) (Set.Iic ζ) :=
      hh_int.mono_set (Set.Iic_subset_Iic.mpr hζ.2.le)
    have hsub := intervalIntegral.integral_Iic_sub_Iic hint_a₀ hint_ζ
    rw [← hsub, hH_eq_x ζ hζ.2]
    ring
  have hH_xx : deriv (deriv (fun η ↦ H η t)) y = deriv (fun η ↦ h η t) y := by
    have hev : deriv (fun η ↦ H η t) =ᶠ[nhds y] fun η ↦ h η t := by
      filter_upwards [Iio_mem_nhds (by linarith : y < y + 1)] with η hη
      exact (hH_deriv_x η hη).deriv
    exact Filter.EventuallyEq.deriv_eq hev
  have hh'_diff : Differentiable ℝ (deriv (fun ζ ↦ h ζ t)) :=
    (hh_C2.deriv' (n := 1)).differentiable one_ne_zero
  have hh''_cont : Continuous (deriv (deriv (fun ζ ↦ h ζ t))) :=
    (hh_C2.deriv' (n := 1)).continuous_deriv_one
  let β := infinitesimalVar V
  have hint_a_y : ∀ a ≤ y,
      ∫ η in a..y, deriv (h η) t =
        (β / σ₀ ^ 2) * (deriv (fun ζ ↦ h ζ t) y - deriv (fun ζ ↦ h ζ t) a) -
          (1 / σ₀) * (gammaDrift R (H y t) * h y t - gammaDrift R (H a t) * h a t) := by
    intro a hay
    have hdt_int : IntervalIntegrable (fun η ↦ deriv (h η) t) volume a y := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hay]
      exact hh_dt_int.mono_set Set.Ioc_subset_Iic_self
    have hh''_int : IntervalIntegrable (deriv (deriv (fun ζ ↦ h ζ t))) volume a y :=
      hh''_cont.intervalIntegrable a y
    have hIcc : Set.uIcc a y ⊆ Set.Iic y := by
      rw [Set.uIcc_of_le hay]; exact fun _ hz ↦ hz.2
    have hflux_int : IntervalIntegrable
        (deriv (fun ζ ↦ gammaDrift R (H ζ t) * h ζ t)) volume a y := by
      have heq_on : Set.EqOn (deriv (fun ζ ↦ gammaDrift R (H ζ t) * h ζ t))
          (fun η ↦ σ₀ * ((β / σ₀ ^ 2) * deriv (deriv (fun ζ ↦ h ζ t)) η - deriv (h η) t))
          (Set.uIcc a y) := fun η hη ↦ by
        have hp := hPDE η (hIcc hη)
        field_simp [hσ] at hp ⊢
        linarith
      exact (((hh''_int.const_mul (β / σ₀ ^ 2)).sub hdt_int).const_mul σ₀).congr
        (fun η hη ↦ (heq_on (Set.uIoc_subset_uIcc hη)).symm)
    have hftc_h' : ∫ η in a..y, deriv (deriv (fun ζ ↦ h ζ t)) η =
        deriv (fun ζ ↦ h ζ t) y - deriv (fun ζ ↦ h ζ t) a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun η _ ↦ (hh'_diff η).hasDerivAt) hh''_int
    have hftc_flux : ∫ η in a..y, deriv (fun ζ ↦ gammaDrift R (H ζ t) * h ζ t) η =
        gammaDrift R (H y t) * h y t - gammaDrift R (H a t) * h a t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun η hη ↦ (hFlux_diff η (hIcc hη)).hasDerivAt) hflux_int
    have h_split : ∫ η in a..y, deriv (h η) t =
        (β / σ₀ ^ 2) * (∫ η in a..y, deriv (deriv (fun ζ ↦ h ζ t)) η) -
          (1 / σ₀) * (∫ η in a..y, deriv (fun ζ ↦ gammaDrift R (H ζ t) * h ζ t) η) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hh''_int.const_mul _) (hflux_int.const_mul _)]
      refine intervalIntegral.integral_congr fun η hη ↦ ?_
      linarith [hPDE η (hIcc hη)]
    rw [h_split, hftc_h', hftc_flux]
  have h_lhs : Filter.Tendsto (fun a ↦ ∫ η in a..y, deriv (h η) t)
      Filter.atBot (nhds (∫ η in Set.Iic y, deriv (h η) t)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Iic y hh_dt_int tendsto_id
  have h_rhs : Filter.Tendsto (fun a ↦
      (β / σ₀ ^ 2) * (deriv (fun ζ ↦ h ζ t) y - deriv (fun ζ ↦ h ζ t) a) -
        (1 / σ₀) * (gammaDrift R (H y t) * h y t - gammaDrift R (H a t) * h a t))
      Filter.atBot
      (nhds ((β / σ₀ ^ 2) * deriv (fun ζ ↦ h ζ t) y -
        (1 / σ₀) * (gammaDrift R (H y t) * h y t))) := by
    have h1 := ((tendsto_const_nhds (x := deriv (fun ζ ↦ h ζ t) y)).sub hh'_bot).const_mul
      (β / σ₀ ^ 2)
    have h2 := ((tendsto_const_nhds (x := gammaDrift R (H y t) * h y t)).sub hFlux_bot).const_mul
      (1 / σ₀)
    simpa only [sub_zero] using h1.sub h2
  have h_eq := tendsto_nhds_unique
    (h_lhs.congr' (eventually_le_atBot y |>.mono fun a ha ↦ hint_a_y a ha)) h_rhs
  rw [hHt, hH_xx]
  linarith

/-- Repaired `-∞`-boundary derivation of the log-scale CDF PDE (repairing the erroneous `∫_0^y`
and `h(0, t) = ∂_y h(0, t) = 0` claims at `income_ineq.tex:885-889`): when `(R, V)` is admissible,
`h ≥ 0`, `H(y, t) ≤ 1`, `H(η, t) = ∫_{-∞}^η h(ζ, t) dζ`, and `h, ∂_η h → 0` as `η → -∞`, `H`
satisfies `∂_t H + (1/σ₀) γ(H) h = (β/σ₀²) ∂_{yy} H`. -/
theorem logCDFPDE_of_logPDFPDE
    {R : ℝ → ℝ} {V : ℝ} (hRV : IsAdmissibleGrowthVar R V)
    {σ₀ : ℝ} (hσ : σ₀ ≠ 0) {h H : ℝ → ℝ → ℝ} {t y : ℝ}
    (hPDE : ∀ η ≤ y,
      deriv (h η) t + (1 / σ₀) * deriv (fun ζ ↦ gammaDrift R (H ζ t) * h ζ t) η =
        (infinitesimalVar V / σ₀ ^ 2) * deriv (deriv (fun ζ ↦ h ζ t)) η)
    (hH_eq_y : H y =ᶠ[nhds t] fun τ ↦ ∫ ζ in Set.Iic y, h ζ τ)
    (hH_eq_x : ∀ η < y + 1, H η t = ∫ ζ in Set.Iic η, h ζ t)
    (hh_nonneg : ∀ η ≤ y, 0 ≤ h η t)
    (hH_le : H y t ≤ 1)
    (hh_C2 : ContDiff ℝ 2 (fun η ↦ h η t))
    (hFlux_diff : ∀ η ≤ y, DifferentiableAt ℝ (fun ζ ↦ gammaDrift R (H ζ t) * h ζ t) η)
    (hh_int : IntegrableOn (fun η ↦ h η t) (Set.Iic (y + 1)))
    (hh_dt_int : IntegrableOn (fun η ↦ deriv (h η) t) (Set.Iic y))
    (hLeibniz : HasDerivAt (fun τ ↦ ∫ η in Set.Iic y, h η τ)
      (∫ η in Set.Iic y, deriv (h η) t) t)
    (hh_bot : Filter.Tendsto (fun η ↦ h η t) Filter.atBot (nhds 0))
    (hh'_bot : Filter.Tendsto (deriv (fun η ↦ h η t)) Filter.atBot (nhds 0)) :
    deriv (H y) t + (1 / σ₀) * gammaDrift R (H y t) * h y t =
      (infinitesimalVar V / σ₀ ^ 2) * deriv (deriv (fun η ↦ H η t)) y := by
  have hH_bot : Filter.Tendsto (fun η ↦ H η t) Filter.atBot (nhds 0) := by
    refine (MeasureTheory.tendsto_integral_Iic_zero (μ := volume) (a := id)
      (f := fun ζ ↦ h ζ t) tendsto_id).congr' ?_
    filter_upwards [eventually_le_atBot y] with η hη
    exact (hH_eq_x η (by linarith)).symm
  have hH_mem : ∀ᶠ η in Filter.atBot, H η t ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [eventually_le_atBot y] with η hη
    have hint_y : IntegrableOn (fun ζ ↦ h ζ t) (Set.Iic y) :=
      hh_int.mono_set (Set.Iic_subset_Iic.mpr (by linarith))
    rw [hH_eq_x η (by linarith)]
    refine ⟨?_, ?_⟩
    · refine setIntegral_nonneg measurableSet_Iic fun ζ hζ ↦ hh_nonneg ζ (hζ.trans hη)
    · have hsub : Set.Iic η ≤ᵐ[volume] Set.Iic y := by
        change ∀ᵐ ζ ∂volume, ζ ∈ Set.Iic η → ζ ∈ Set.Iic y
        exact Filter.Eventually.of_forall fun ζ hζ ↦ Set.Iic_subset_Iic.mpr hη hζ
      have hmono : ∫ ζ in Set.Iic η, h ζ t ≤ ∫ ζ in Set.Iic y, h ζ t :=
        setIntegral_mono_set hint_y
          ((ae_restrict_mem measurableSet_Iic).mono fun ζ hζ ↦ hh_nonneg ζ hζ) hsub
      exact hmono.trans (le_of_eq_of_le (hH_eq_x y (by linarith)).symm hH_le)
  have hγ_cont : ContinuousWithinAt (gammaDrift R) (Set.Icc 0 1) 0 := by
    have hα_cont : ContinuousOn (infinitesimalMean R) (Set.Icc 0 1) :=
      (contDiffOn_infinitesimalMean hRV).continuousOn
    exact (hα_cont 0 (Set.left_mem_Icc.mpr zero_le_one)).sub continuousWithinAt_const
  have hγ_bot : Filter.Tendsto (fun η ↦ gammaDrift R (H η t)) Filter.atBot (nhds 0) := by
    have h0 : gammaDrift R 0 = 0 := by simp [gammaDrift_apply]
    rw [← h0]
    exact hγ_cont.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hH_bot, hH_mem⟩)
  have hFlux_bot :
      Filter.Tendsto (fun η ↦ gammaDrift R (H η t) * h η t) Filter.atBot (nhds 0) := by
    simpa only [mul_zero] using hγ_bot.mul hh_bot
  exact logCDFPDE_of_logPDFPDE_of_flux hσ hPDE hH_eq_y hH_eq_x hh_C2 hFlux_diff hh_int hh_dt_int
    hLeibniz hFlux_bot hh'_bot

/-- Counterexample (`income_ineq.tex:885-889`): the lower limit `0` in
`∫_{0}^y h(η, t) dη` fails to reproduce `H(y, t) = F(ψ_t(y), t)` even for the standard
admissible log-normal density `f(x, t) = logNormalPDFReal 0 1 x` (at `y = 0`, the zero-lower-limit
integral vanishes whereas `H(0, 0) = 1/2` and `h(0, 0) = (√(2π))⁻¹ ≠ 0`). -/
theorem logCDF_zero_lower_limit_counterexample :
    ∃ (μ₀ σ₀ a β t : ℝ) (f F : ℝ → ℝ → ℝ),
      0 < σ₀ ∧
      IsAdmissibleInitialPDF (fun ξ ↦ f ξ t) ∧
      (∀ x ≥ 0, F x t = ∫ ξ in (0 : ℝ)..x, f ξ t) ∧
      ∫ η in (0 : ℝ)..0, logDensityTransform μ₀ σ₀ a β f η t = 0 ∧
      logCDFTransform μ₀ σ₀ a β F 0 t = 1 / 2 ∧
      logDensityTransform μ₀ σ₀ a β f 0 t ≠ 0 ∧
      ∫ η in (0 : ℝ)..0, logDensityTransform μ₀ σ₀ a β f η t ≠
        logCDFTransform μ₀ σ₀ a β F 0 t := by
  let f : ℝ → ℝ → ℝ := fun ξ _ ↦ TauCeti.Probability.logNormalPDFReal 0 1 ξ
  let F : ℝ → ℝ → ℝ := fun ξ _ ↦ cdf (TauCeti.Probability.logNormalMeasure 0 1) ξ
  refine ⟨0, 1, 0, 0, 0, f, F, zero_lt_one, isAdmissibleInitialPDF_logNormalPDFReal 0 one_ne_zero,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp only [F, f, intervalIntegral.integral_same]
      rw [cdf_eq_real, Measure.real_def, TauCeti.Probability.logNormalMeasure_Iic_zero,
        ENNReal.toReal_zero]
    · simp only [F, f]
      rw [cdf_eq_real, TauCeti.Probability.logNormalMeasure_eq_withDensity 0 one_ne_zero,
        Measure.real_def, withDensity_apply _ measurableSet_Iic]
      have hsub : ∫⁻ ξ in Set.Iic x, TauCeti.Probability.logNormalPDF 0 1 ξ =
          ∫⁻ ξ in Set.Ioc 0 x, TauCeti.Probability.logNormalPDF 0 1 ξ := by
        have hIic : Set.Iic x = Set.Iic 0 ∪ Set.Ioc 0 x := by
          ext ξ; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
          exact ⟨fun hξ ↦ (le_or_gt ξ 0).imp id (fun h0 ↦ ⟨h0, hξ⟩),
            Or.rec (fun h0 ↦ h0.trans hx_pos.le) And.right⟩
        rw [hIic, lintegral_union measurableSet_Ioc (Set.Iic_disjoint_Ioc (le_refl (0 : ℝ)))]
        have hz : ∫⁻ ξ in Set.Iic (0 : ℝ), TauCeti.Probability.logNormalPDF 0 1 ξ = 0 := by
          rw [setLIntegral_eq_zero_iff' measurableSet_Iic
            (TauCeti.Probability.measurable_logNormalPDF 0 1).aemeasurable]
          exact Filter.Eventually.of_forall fun ξ hξ ↦
            TauCeti.Probability.logNormalPDF_of_nonpos hξ 0 1
        rw [hz, zero_add]
      rw [hsub]
      have hlt_top : ∫⁻ ξ in Set.Ioc 0 x, TauCeti.Probability.logNormalPDF 0 1 ξ < ⊤ := by
        calc ∫⁻ ξ in Set.Ioc 0 x, TauCeti.Probability.logNormalPDF 0 1 ξ
            ≤ ∫⁻ ξ, TauCeti.Probability.logNormalPDF 0 1 ξ := setLIntegral_le_lintegral _ _
          _ = 1 := by
              rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
                ← TauCeti.Probability.logNormalMeasure_eq_withDensity 0 one_ne_zero]
              simp
          _ < ⊤ := ENNReal.one_lt_top
      have h_int : IntegrableOn (TauCeti.Probability.logNormalPDFReal 0 1) (Set.Ioc 0 x) := by
        refine ⟨(TauCeti.Probability.measurable_logNormalPDFReal 0 1).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_def]
        have heq_lint : ∫⁻ ξ in Set.Ioc 0 x, ‖TauCeti.Probability.logNormalPDFReal 0 1 ξ‖ₑ =
            ∫⁻ ξ in Set.Ioc 0 x, TauCeti.Probability.logNormalPDF 0 1 ξ := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (TauCeti.Probability.logNormalPDFReal_nonneg 0 1 ξ),
            ← TauCeti.Probability.logNormalPDF_eq_ofReal 0 1 ξ]
        rw [heq_lint]; exact hlt_top
      rw [intervalIntegral.integral_of_le hx_pos.le, integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall (TauCeti.Probability.logNormalPDFReal_nonneg 0 1))
        h_int.aestronglyMeasurable]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ ?_
      exact TauCeti.Probability.logNormalPDF_eq_ofReal 0 1 ξ
  · exact intervalIntegral.integral_same
  · simp only [logCDFTransform_apply, invLogTransform_apply, mul_zero, add_zero, Real.exp_zero, F]
    rw [TauCeti.Probability.cdf_logNormalMeasure_eq 0 one_ne_zero 1]
    simp [Real.log_one, TauCeti.Real.erf_zero]
  · simp only [logDensityTransform_apply, invLogTransform_apply, mul_zero, add_zero,
      Real.exp_zero, one_mul, f]
    exact (TauCeti.Probability.logNormalPDFReal_pos 0 one_ne_zero zero_lt_one).ne'
  · rw [intervalIntegral.integral_same]
    simp only [logCDFTransform_apply, invLogTransform_apply, mul_zero, add_zero, Real.exp_zero, F]
    rw [TauCeti.Probability.cdf_logNormalMeasure_eq 0 one_ne_zero 1]
    norm_num [Real.log_one, TauCeti.Real.erf_zero]

/-- Universal negation of the `∫_{0}^y` claim at `income_ineq.tex:885`. -/
theorem logCDF_zero_lower_limit_not_forall :
    ¬ ∀ (μ₀ σ₀ a β : ℝ) (f F : ℝ → ℝ → ℝ) (y t : ℝ),
      0 < σ₀ → (∀ x ≥ 0, F x t = ∫ ξ in (0 : ℝ)..x, f ξ t) →
      ∫ η in (0 : ℝ)..y, logDensityTransform μ₀ σ₀ a β f η t =
        logCDFTransform μ₀ σ₀ a β F y t := by
  intro hall
  obtain ⟨μ₀, σ₀, a, β, t, f, F, hσ, _, hF, _, _, _, hne⟩ :=
    logCDF_zero_lower_limit_counterexample
  exact hne (hall μ₀ σ₀ a β f F 0 t hσ hF)

/-- Porous-media flux identity (`eq:log-pde-nu`): when `α(q) = a + δ q^ν` with `ν > 0` and
`0 ≤ H(y, t)` with `∂_y H(y, t) = h(y, t)`,
`(1/σ₀) γ(H(y, t)) h(y, t) = (δ / ((ν + 1) σ₀)) ∂_y (H(y, t)^{ν + 1})`. -/
theorem gammaDrift_mul_eq_porous_media {R : ℝ → ℝ} {a δ ν σ₀ : ℝ}
    {h H : ℝ → ℝ → ℝ} {t y : ℝ} (hσ : σ₀ ≠ 0) (hν : 0 < ν)
    (hR : ∀ q ≥ 0, infinitesimalMean R q = a + δ * q ^ ν)
    (hH0 : 0 ≤ H y t)
    (hHy : HasDerivAt (fun η ↦ H η t) (h y t) y) :
    (1 / σ₀) * gammaDrift R (H y t) * h y t =
      (δ / ((ν + 1) * σ₀)) * deriv (fun η ↦ H η t ^ (ν + 1)) y := by
  have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ (ν + 1)) ((ν + 1) * H y t ^ ((ν + 1) - 1)) (H y t) :=
    Real.hasDerivAt_rpow_const (Or.inr (by linarith))
  have hcomp := hrpow.comp y hHy
  have hd_eq : deriv (fun η ↦ H η t ^ (ν + 1)) y = (ν + 1) * H y t ^ ν * h y t := by
    simpa [Function.comp_def, add_sub_cancel_right] using hcomp.deriv
  rw [hd_eq, gammaDrift_apply, hR (H y t) hH0, hR 0 le_rfl, Real.zero_rpow hν.ne', mul_zero,
    add_zero]
  have hν1 : ν + 1 ≠ 0 := by linarith
  field_simp [hσ, hν1]; ring

/-- Porous-media log-scale CDF PDE (`eq:log-pde-nu`): under `α(q) = a + δ q^ν` (`ν > 0`),
`∂_t H + (δ / ((ν + 1) σ₀)) ∂_y(H^{ν + 1}) = (β / σ₀²) ∂_{yy} H`. -/
theorem logCDFPDE_porous_media {R : ℝ → ℝ} {V a δ ν σ₀ : ℝ}
    {h H : ℝ → ℝ → ℝ} {t y : ℝ} (hσ : σ₀ ≠ 0) (hν : 0 < ν)
    (hR : ∀ q ≥ 0, infinitesimalMean R q = a + δ * q ^ ν)
    (hH0 : 0 ≤ H y t)
    (hHy : HasDerivAt (fun η ↦ H η t) (h y t) y)
    (hCDFPDE : deriv (H y) t + (1 / σ₀) * gammaDrift R (H y t) * h y t =
      (infinitesimalVar V / σ₀ ^ 2) * deriv (deriv (fun η ↦ H η t)) y) :
    deriv (H y) t + (δ / ((ν + 1) * σ₀)) * deriv (fun η ↦ H η t ^ (ν + 1)) y =
      (infinitesimalVar V / σ₀ ^ 2) * deriv (deriv (fun η ↦ H η t)) y := by
  rw [← gammaDrift_mul_eq_porous_media hσ hν hR hH0 hHy]; exact hCDFPDE

/-! ### Section 4.1: Log-Normal Parameter Fits (`tab:lognormal-init`) & `eq:699-703` -/

/-- Mean/Median estimator (`tab:lognormal-init`):
`(μ̂, σ̂) = (log Med, √(2 (log E - log Med)))`. -/
def fitMeanMedian (E Med : ℝ) : ℝ × ℝ :=
  (Real.log Med, √(2 * (Real.log E - Real.log Med)))

/-- Unapplied definitional equation for `fitMeanMedian`. -/
theorem fitMeanMedian_def :
    fitMeanMedian = fun (E Med : ℝ) ↦
      (Real.log Med, √(2 * (Real.log E - Real.log Med))) := (rfl)

/-- Applied characterization of `fitMeanMedian`. -/
@[simp, grind =]
theorem fitMeanMedian_apply (E Med : ℝ) :
    fitMeanMedian E Med = (Real.log Med, √(2 * (Real.log E - Real.log Med))) := (rfl)

/-- Repaired Mean/Gini estimator (`tab:lognormal-init`, L660 with `^2` repair):
`(μ̂, σ̂) = (log E - (Φ⁻¹((G + 1) / 2))², √2 * Φ⁻¹((G + 1) / 2))`. -/
def fitMeanGini (E G : ℝ) : ℝ × ℝ :=
  (Real.log E - ((gaussianReal 0 1).quantile ((G + 1) / 2)) ^ 2,
    √2 * (gaussianReal 0 1).quantile ((G + 1) / 2))

/-- Unapplied definitional equation for `fitMeanGini`. -/
theorem fitMeanGini_def :
    fitMeanGini = fun (E G : ℝ) ↦
      (Real.log E - ((gaussianReal 0 1).quantile ((G + 1) / 2)) ^ 2,
        √2 * (gaussianReal 0 1).quantile ((G + 1) / 2)) := (rfl)

/-- Applied characterization of `fitMeanGini`. -/
@[simp, grind =]
theorem fitMeanGini_apply (E G : ℝ) :
    fitMeanGini E G =
      (Real.log E - ((gaussianReal 0 1).quantile ((G + 1) / 2)) ^ 2,
        √2 * (gaussianReal 0 1).quantile ((G + 1) / 2)) := (rfl)

/-- Median/Gini estimator (`tab:lognormal-init`):
`(μ̂, σ̂) = (log Med, √2 * Φ⁻¹((G + 1) / 2))`. -/
def fitMedianGini (Med G : ℝ) : ℝ × ℝ :=
  (Real.log Med, √2 * (gaussianReal 0 1).quantile ((G + 1) / 2))

/-- Unapplied definitional equation for `fitMedianGini`. -/
theorem fitMedianGini_def :
    fitMedianGini = fun (Med G : ℝ) ↦
      (Real.log Med, √2 * (gaussianReal 0 1).quantile ((G + 1) / 2)) := (rfl)

/-- Applied characterization of `fitMedianGini`. -/
@[simp, grind =]
theorem fitMedianGini_apply (Med G : ℝ) :
    fitMedianGini Med G = (Real.log Med, √2 * (gaussianReal 0 1).quantile ((G + 1) / 2)) := (rfl)

private lemma gaussian_quantile_gini_logNormal {μ σ : ℝ} (hσ : 0 ≤ σ) :
    (gaussianReal 0 1).quantile
        ((giniIndex (logNormalMeasure μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) + 1) / 2) =
      σ / √2 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hsqrt : √((v : ℝ) / 2) = σ / √2 := by
    change √(σ ^ 2 / 2) = σ / √2
    rw [Real.sqrt_div (sq_nonneg σ) 2, Real.sqrt_sq hσ]
  have hp : (giniIndex (logNormalMeasure μ v) + 1) / 2 = cdf (gaussianReal 0 1) (σ / √2) := by
    rw [giniIndex_logNormalMeasure, hsqrt]
    ring
  have hp_mem : (giniIndex (logNormalMeasure μ v) + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hp]
    exact ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one hp_mem]
  have h2p : 2 * ((giniIndex (logNormalMeasure μ v) + 1) / 2) - 1 = TauCeti.Real.erf (σ / 2) := by
    rw [hp, TauCeti.Probability.cdf_gaussianReal_zero_one]
    have hdiv : (σ / √2) / √2 = σ / 2 := by
      rw [div_div, Real.mul_self_sqrt zero_le_two]
    rw [hdiv]
    ring
  rw [h2p, Real.erfInv_erf]
  have hsqrt2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [eq_div_iff hsqrt2]
  calc √2 * (σ / 2) * √2 = σ * ((√2 * √2) / 2) := by ring
    _ = σ := by rw [Real.mul_self_sqrt zero_le_two]; ring

/-- Exact parameter recovery for `fitMeanMedian` on `logNormalMeasure μ ⟨σ^2, _⟩` (`σ ≥ 0`). -/
theorem fitMeanMedian_spec (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    let ν := logNormalMeasure μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)
    fitMeanMedian (∫ x, x ∂ν) (ν.quantile (1 / 2)) = (μ, σ) := by
  intro ν
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change fitMeanMedian (∫ x, x ∂logNormalMeasure μ v)
    ((logNormalMeasure μ v).quantile (1 / 2)) = (μ, σ)
  rw [fitMeanMedian_apply, integral_id_logNormalMeasure μ v, median_logNormalMeasure μ v,
    Real.log_exp, Real.log_exp]
  refine Prod.ext rfl ?_
  have harg : 2 * (μ + (v : ℝ) / 2 - μ) = σ ^ 2 := by
    change 2 * (μ + σ ^ 2 / 2 - μ) = σ ^ 2
    ring
  rw [harg, Real.sqrt_sq hσ]

/-- Exact parameter recovery for the repaired `fitMeanGini` on `logNormalMeasure μ ⟨σ^2, _⟩`
(`σ ≥ 0`). -/
theorem fitMeanGini_spec (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    let ν := logNormalMeasure μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)
    fitMeanGini (∫ x, x ∂ν) (giniIndex ν) = (μ, σ) := by
  intro ν
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hq : (gaussianReal 0 1).quantile ((giniIndex (logNormalMeasure μ v) + 1) / 2) =
      σ / √2 := gaussian_quantile_gini_logNormal hσ
  change fitMeanGini (∫ x, x ∂logNormalMeasure μ v) (giniIndex (logNormalMeasure μ v)) = (μ, σ)
  rw [fitMeanGini_apply, integral_id_logNormalMeasure μ v, Real.log_exp, hq]
  have hsqrt2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  refine Prod.ext ?_ (mul_div_cancel₀ _ hsqrt2)
  change μ + σ ^ 2 / 2 - (σ / √2) ^ 2 = μ
  rw [div_pow, Real.sq_sqrt zero_le_two]
  ring

/-- Exact parameter recovery for `fitMedianGini` on `logNormalMeasure μ ⟨σ^2, _⟩` (`σ ≥ 0`). -/
theorem fitMedianGini_spec (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    let ν := logNormalMeasure μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)
    fitMedianGini (ν.quantile (1 / 2)) (giniIndex ν) = (μ, σ) := by
  intro ν
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hq : (gaussianReal 0 1).quantile ((giniIndex (logNormalMeasure μ v) + 1) / 2) =
      σ / √2 := gaussian_quantile_gini_logNormal hσ
  change fitMedianGini ((logNormalMeasure μ v).quantile (1 / 2))
    (giniIndex (logNormalMeasure μ v)) = (μ, σ)
  rw [fitMedianGini_apply, median_logNormalMeasure μ v, Real.log_exp, hq]
  have hsqrt2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  exact Prod.ext rfl (mul_div_cancel₀ _ hsqrt2)

/-- Exact parameter recovery for `fitMeanGini` when `X` has law `logNormalMeasure μ ⟨σ^2, _⟩`. -/
theorem fitMeanGini_spec_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ σ : ℝ} (hσ : 0 ≤ σ)
    (hX : HasLaw X (logNormalMeasure μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) P) :
    fitMeanGini (∫ ω, X ω ∂P) (giniIndex (P.map X)) = (μ, σ) := by
  rw [hX.integral_eq, hX.map_eq]; exact fitMeanGini_spec μ hσ

/-- Counterexample (`income_ineq.tex:660`, `tab:lognormal-init`): the paper's
un-squared formula `ln E - Φ⁻¹((G + 1)/2)` fails to recover `μ` on `logNormalMeasure 0 4`
(`μ = 0, σ = 2`), yielding `2 - √2 ≠ 0`, whereas the repaired `fitMeanGini` recovers `0`. -/
theorem fitMeanGini_missing_sq_counterexample :
    let ν := logNormalMeasure 0 (⟨(2 : ℝ) ^ 2, sq_nonneg 2⟩ : ℝ≥0)
    let E := ∫ x, x ∂ν
    let G := giniIndex ν
    Real.log E - (gaussianReal 0 1).quantile ((G + 1) / 2) = 2 - √2 ∧
      Real.log E - (gaussianReal 0 1).quantile ((G + 1) / 2) ≠ (0 : ℝ) ∧
      (fitMeanGini E G).1 = 0 := by
  intro ν E G
  let v : ℝ≥0 := ⟨(2 : ℝ) ^ 2, sq_nonneg 2⟩
  have hq : (gaussianReal 0 1).quantile ((G + 1) / 2) = √2 := by
    have hq0 : (gaussianReal 0 1).quantile ((giniIndex (logNormalMeasure 0 v) + 1) / 2) =
        (2 : ℝ) / √2 := gaussian_quantile_gini_logNormal (by norm_num : (0 : ℝ) ≤ 2)
    change (gaussianReal 0 1).quantile ((giniIndex (logNormalMeasure 0 v) + 1) / 2) = √2
    rw [hq0]
    have hsqrt2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    rw [div_eq_iff hsqrt2, Real.mul_self_sqrt zero_le_two]
  have hlogE : Real.log E = 2 := by
    change Real.log (∫ x, x ∂logNormalMeasure 0 v) = 2
    rw [integral_id_logNormalMeasure 0 v, Real.log_exp]
    change (0 : ℝ) + (2 : ℝ) ^ 2 / 2 = 2
    norm_num
  have hfit := congrArg Prod.fst (fitMeanGini_spec 0 (by norm_num : (0 : ℝ) ≤ 2))
  refine ⟨by rw [hlogE, hq], ?_, hfit⟩
  rw [hlogE, hq]
  have hlt : √2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  linarith

/-- Universal negation of the un-squared L660 Mean/Gini estimator formula. -/
theorem fitMeanGini_missing_sq_not_forall :
    ¬ ∀ (μ σ : ℝ), 0 < σ →
      let ν := logNormalMeasure μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)
      Real.log (∫ x, x ∂ν) - (gaussianReal 0 1).quantile ((giniIndex ν + 1) / 2) = μ := by
  intro hall
  obtain ⟨_, hne, _⟩ := fitMeanGini_missing_sq_counterexample
  exact hne (hall 0 2 two_pos)

/-- Mean-matching infinitesimal drift `α̂ = (log M_final - (μ₀ + σ₀² / 2)) / T` (`eq:699`). -/
def fittedAlpha (μ₀ σ₀ T M_final : ℝ) : ℝ :=
  (Real.log M_final - (μ₀ + σ₀ ^ 2 / 2)) / T

/-- Unapplied definitional equation for `fittedAlpha`. -/
theorem fittedAlpha_def :
    fittedAlpha = fun (μ₀ σ₀ T M_final : ℝ) ↦
      (Real.log M_final - (μ₀ + σ₀ ^ 2 / 2)) / T := (rfl)

/-- Applied characterization of `fittedAlpha`. -/
@[simp, grind =]
theorem fittedAlpha_apply (μ₀ σ₀ T M_final : ℝ) :
    fittedAlpha μ₀ σ₀ T M_final = (Real.log M_final - (μ₀ + σ₀ ^ 2 / 2)) / T := (rfl)

/-- Mean-matching flat growth rate `R_* = 100 * (exp α̂ - 1)` (`eq:703`). -/
def fittedFlatRate (μ₀ σ₀ T M_final : ℝ) : ℝ :=
  100 * (Real.exp (fittedAlpha μ₀ σ₀ T M_final) - 1)

/-- Unapplied definitional equation for `fittedFlatRate`. -/
theorem fittedFlatRate_def :
    fittedFlatRate = fun (μ₀ σ₀ T M_final : ℝ) ↦
      100 * (Real.exp (fittedAlpha μ₀ σ₀ T M_final) - 1) := (rfl)

/-- Applied characterization of `fittedFlatRate`. -/
@[simp, grind =]
theorem fittedFlatRate_apply (μ₀ σ₀ T M_final : ℝ) :
    fittedFlatRate μ₀ σ₀ T M_final =
      100 * (Real.exp (fittedAlpha μ₀ σ₀ T M_final) - 1) := (rfl)

/-- At horizon `T ≠ 0` and target mean `M_final > 0`, `exp (μ₀ + σ₀²/2 + α̂ T) = M_final`
(`eq:699`). -/
theorem exp_mean_fittedAlpha (μ₀ σ₀ : ℝ) {T M_final : ℝ} (hT : T ≠ 0) (hM : 0 < M_final) :
    Real.exp (μ₀ + σ₀ ^ 2 / 2 + fittedAlpha μ₀ σ₀ T M_final * T) = M_final := by
  rw [fittedAlpha_apply, div_mul_cancel₀ _ hT,
    show μ₀ + σ₀ ^ 2 / 2 + (Real.log M_final - (μ₀ + σ₀ ^ 2 / 2)) = Real.log M_final by ring,
    Real.exp_log hM]

/-- The calibrated flat growth rate always satisfies `R_* > -100`. -/
theorem fittedFlatRate_gt_neg_hundred (μ₀ σ₀ T M_final : ℝ) :
    -100 < fittedFlatRate μ₀ σ₀ T M_final := by
  rw [fittedFlatRate_apply]; linarith [Real.exp_pos (fittedAlpha μ₀ σ₀ T M_final)]

/-- Evaluating `infinitesimalMean` at the constant curve `fun _ ↦ fittedFlatRate ...` recovers
`fittedAlpha` (`eq:703`). -/
theorem infinitesimalMean_fittedFlatRate (μ₀ σ₀ T M_final p : ℝ) :
    infinitesimalMean (fun _ ↦ fittedFlatRate μ₀ σ₀ T M_final) p =
      fittedAlpha μ₀ σ₀ T M_final := by
  rw [infinitesimalMean_apply, fittedFlatRate_apply,
    show 1 + 100 * (Real.exp (fittedAlpha μ₀ σ₀ T M_final) - 1) / 100 =
      Real.exp (fittedAlpha μ₀ σ₀ T M_final) by ring, Real.log_exp]

/-- At time `T > 0`, the flat-`R` log-normal law with `R_* = fittedFlatRate` has exact mean
`M_final`. -/
theorem integral_id_logNormalMeasure_fittedAlpha (μ₀ σ₀ : ℝ) {V T M_final : ℝ}
    (hT : 0 < T) (hM : 0 < M_final) :
    let α := fittedAlpha μ₀ σ₀ T M_final
    let β := infinitesimalVar V
    ∫ x, x ∂logNormalMeasure (μ₀ + (α - β) * T)
      (⟨σ₀ ^ 2 + 2 * β * T, add_nonneg (sq_nonneg σ₀)
        (mul_nonneg (mul_nonneg zero_le_two (infinitesimalVar_nonneg V)) hT.le)⟩ : ℝ≥0) =
      M_final := by
  intro α β
  let v : ℝ≥0 := ⟨σ₀ ^ 2 + 2 * β * T, add_nonneg (sq_nonneg σ₀)
    (mul_nonneg (mul_nonneg zero_le_two (infinitesimalVar_nonneg V)) hT.le)⟩
  change ∫ x, x ∂logNormalMeasure (μ₀ + (α - β) * T) v = M_final
  rw [integral_id_logNormalMeasure (μ₀ + (α - β) * T) v]
  have harg : μ₀ + (α - β) * T + (v : ℝ) / 2 = μ₀ + σ₀ ^ 2 / 2 + α * T := by
    change μ₀ + (α - β) * T + (σ₀ ^ 2 + 2 * β * T) / 2 = μ₀ + σ₀ ^ 2 / 2 + α * T; ring
  rw [harg, exp_mean_fittedAlpha μ₀ σ₀ hT.ne' hM]

/-! ### Section 4.2: Cohort Process and Log-Scale Cohort Dynamics (`eq:767-773`) -/

/-- Cohort income process (`eq:767-768`): `Xtilde` solves the agent-based SDE driven by the
full-population CDF `F(x, t)` starting at `Xtilde 0 ω = Q p 0` (`P`-a.s.). -/
def IsCohortIncomeProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (R : ℝ → ℝ) (V : ℝ) (F Q : ℝ → ℝ → ℝ) (p : ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (Xtilde : ℝ≥0 → Ω → ℝ) : Prop :=
  IsAgentIncomeProcess R V F 0 ℱ W P Xtilde ∧ ∀ᵐ ω ∂P, Xtilde 0 ω = Q p 0

/-- Unapplied definitional equation for `IsCohortIncomeProcess`. -/
theorem isCohortIncomeProcess_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (R : ℝ → ℝ) (V : ℝ) (F Q : ℝ → ℝ → ℝ) (p : ℝ) :
    IsCohortIncomeProcess (mΩ := mΩ) R V F Q p = fun ℱ W P Xtilde ↦
      IsAgentIncomeProcess R V F 0 ℱ W P Xtilde ∧ ∀ᵐ ω ∂P, Xtilde 0 ω = Q p 0 := (rfl)

/-- Characterization of `IsCohortIncomeProcess`. -/
@[simp, grind =]
theorem isCohortIncomeProcess_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (R : ℝ → ℝ) (V : ℝ) (F Q : ℝ → ℝ → ℝ) (p : ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (Xtilde : ℝ≥0 → Ω → ℝ) :
    IsCohortIncomeProcess R V F Q p ℱ W P Xtilde ↔
      IsAgentIncomeProcess R V F 0 ℱ W P Xtilde ∧ ∀ᵐ ω ∂P, Xtilde 0 ω = Q p 0 := Iff.rfl

/-- Classical cohort PDF PDE predicate (`eq:773`): `ftilde` solves the linear transport-diffusion
PDE driven by the fixed background full-population CDF `F(x, t)`. -/
def IsCohortPDFSolution (R : ℝ → ℝ) (V : ℝ) (F ftilde : ℝ → ℝ → ℝ) : Prop :=
  ∀ x > 0, ∀ t > (0 : ℝ),
    DifferentiableAt ℝ (ftilde x) t ∧
      DifferentiableAt ℝ (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * ftilde ξ t) x ∧
      DifferentiableAt ℝ (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * ftilde ξ t) x ∧
      DifferentiableAt ℝ (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * ftilde ξ t)) x ∧
      deriv (ftilde x) t + deriv (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * ftilde ξ t) x =
        deriv (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * ftilde ξ t)) x

/-- Unapplied definitional equation for `IsCohortPDFSolution`. -/
theorem isCohortPDFSolution_def :
    IsCohortPDFSolution = fun (R : ℝ → ℝ) (V : ℝ) (F ftilde : ℝ → ℝ → ℝ) ↦
      ∀ x > 0, ∀ t > (0 : ℝ),
        DifferentiableAt ℝ (ftilde x) t ∧
          DifferentiableAt ℝ (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * ftilde ξ t) x ∧
          DifferentiableAt ℝ (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * ftilde ξ t) x ∧
          DifferentiableAt ℝ (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * ftilde ξ t)) x ∧
          deriv (ftilde x) t + deriv (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * ftilde ξ t) x =
            deriv (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * ftilde ξ t)) x := (rfl)

/-- Characterization of `IsCohortPDFSolution`. -/
@[simp, grind =]
theorem isCohortPDFSolution_iff (R : ℝ → ℝ) (V : ℝ) (F ftilde : ℝ → ℝ → ℝ) :
    IsCohortPDFSolution R V F ftilde ↔
      ∀ x > 0, ∀ t > (0 : ℝ),
        DifferentiableAt ℝ (ftilde x) t ∧
          DifferentiableAt ℝ (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * ftilde ξ t) x ∧
          DifferentiableAt ℝ (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * ftilde ξ t) x ∧
          DifferentiableAt ℝ (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * ftilde ξ t)) x ∧
          deriv (ftilde x) t + deriv (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * ftilde ξ t) x =
            deriv (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * ftilde ξ t)) x := Iff.rfl

/-- Log-scale cohort SDE: if `Xtilde` is an `IsCohortIncomeProcess` driven by the full-population
CDF `F` with strictly positive paths `P`-a.s., then `Ytilde(t) = φ_t(Xtilde(t))` satisfies the
log-scale Itô SDE with drift `γ(H(Ytilde(t), t)) / σ₀`, diffusion `√(2β) / σ₀`, and initial
value `(log (Q p 0) - μ₀) / σ₀` (`P`-a.s.). -/
theorem isItoProcess_logTransform_cohort {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {R : ℝ → ℝ} {V μ₀ σ₀ : ℝ} {F Q : ℝ → ℝ → ℝ} {p : ℝ} {Xtilde : ℝ≥0 → Ω → ℝ}
    (hσ : σ₀ ≠ 0) (hR_meas : Measurable R)
    (hF_meas : Measurable (Function.uncurry F))
    (hX : IsCohortIncomeProcess R V F Q p ℱ W P Xtilde)
    (hX_pos : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, 0 < Xtilde u ω) :
    let a := infinitesimalMean R 0
    let β := infinitesimalVar V
    let Ytilde : ℝ≥0 → Ω → ℝ := fun u ω ↦ logTransform μ₀ σ₀ a β u (Xtilde u ω)
    let H := logCDFTransform μ₀ σ₀ a β F
    IsItoProcess ℱ W P Ytilde
        (fun u ω ↦ gammaDrift R (H (Ytilde u ω) u) / σ₀)
        (fun _ _ ↦ √(2 * β) / σ₀) ∧
      ∀ᵐ ω ∂P, Ytilde 0 ω = (Real.log (Q p 0) - μ₀) / σ₀ := by
  intro a β Ytilde H
  obtain ⟨hAgent, hInit⟩ := (isCohortIncomeProcess_iff R V F Q p ℱ W P Xtilde).mp hX
  refine ⟨isItoProcess_logTransform hσ hR_meas hF_meas hAgent hX_pos, ?_⟩
  filter_upwards [hInit] with ω hω
  simp only [Ytilde, logTransform_apply, hω, NNReal.coe_zero, mul_zero, add_zero]

/-- Constant-`R` cohort logarithmic integral representation: when `R _ = Rstar`, the cohort
process satisfies `log (Xtilde u ω) = log (Q p 0) + (α - β) * u + √(2β) * W u ω` up to
`P`-indistinguishability. -/
theorem cohort_log_indist_of_const_growth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {Rstar V : ℝ} {F Q : ℝ → ℝ → ℝ} {p : ℝ} {Xtilde : ℝ≥0 → Ω → ℝ}
    (hX : IsCohortIncomeProcess (fun _ ↦ Rstar) V F Q p ℱ W P Xtilde)
    (hX_pos : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, 0 < Xtilde u ω) :
    (fun u ω ↦ Real.log (Xtilde u ω)) ≡ᵐ[P] fun u ω ↦
      Real.log (Q p 0) +
        (infinitesimalMean (fun _ ↦ Rstar) 0 - infinitesimalVar V) * (u : ℝ) +
        √(2 * infinitesimalVar V) * W u ω := by
  obtain ⟨hAgent, hInit⟩ :=
    (isCohortIncomeProcess_iff (fun _ ↦ Rstar) V F Q p ℱ W P Xtilde).mp hX
  have hind := log_indist_of_const_growth hAgent hX_pos
  filter_upwards [hind, hInit] with ω hω h0 u
  rw [hω u, h0]

/-- Log-scale linear transport-diffusion PDE for the cohort density `ftilde` (`eq:773`):
`htilde = logDensityTransform μ₀ σ₀ a β ftilde` satisfies
`∂_t htilde + (1 / σ₀) ∂_y (γ(H(y, t)) htilde) = (β / σ₀²) ∂_{yy} htilde`. -/
theorem cohortLogPDFPDE_of_cohortPDFSolution
    {R : ℝ → ℝ} {V : ℝ} {F ftilde : ℝ → ℝ → ℝ}
    {μ₀ σ₀ : ℝ} (hσ : σ₀ ≠ 0)
    (hCohort : IsCohortPDFSolution R V F ftilde)
    (hC1 : ContDiffOn ℝ 1 (Function.uncurry ftilde) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    {t : ℝ} (ht : 0 < t)
    (hC2 : ContDiffOn ℝ 2 (fun ξ ↦ ftilde ξ t) (Set.Ioi 0))
    (y : ℝ) :
    let a := infinitesimalMean R 0
    let β := infinitesimalVar V
    let htilde := logDensityTransform μ₀ σ₀ a β ftilde
    let H := logCDFTransform μ₀ σ₀ a β F
    deriv (htilde y) t + (1 / σ₀) * deriv (fun η ↦ gammaDrift R (H η t) * htilde η t) y =
      (β / σ₀ ^ 2) * deriv (deriv (fun η ↦ htilde η t)) y :=
  logPDFPDE_of_linear_pde hσ ((isCohortPDFSolution_iff R V F ftilde).mp hCohort) hC1 ht hC2 y

/-- Non-vacuity witness for `IsCohortPDFSolution`: at zero growth and zero variability (`R = 0`,
`V = 0`), a stationary nondegenerate log-normal density solves `IsCohortPDFSolution`. -/
theorem isCohortPDFSolution_witness :
    IsCohortPDFSolution (fun _ ↦ 0) 0
      (fun ξ _ ↦ cdf (logNormalMeasure 0 1) ξ)
      (fun ξ _ ↦ logNormalPDFReal 0 1 ξ) := by
  rw [isCohortPDFSolution_iff]
  intro x _ t _
  simp only [infinitesimalMean_apply, zero_div, add_zero, Real.log_one, zero_mul,
    infinitesimalVar_zero]
  refine ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _, ?_, ?_⟩
  · simp only [deriv_const']; exact differentiableAt_const _
  · simp only [deriv_const', add_zero]

end Papers.arxiv_2503_17375

end
end
