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
public import PaperLib.Probability.FunctionalLimit.Donsker
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.LogNormal.Quantile
public import TauCeti.Probability.Distributions.Gaussian.Quantile
import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Independence.Sup
import TauCeti.Probability.Quantile

/-!
# Flat Growth Rate Model and Log-Normal Dynamics for `arXiv:2503.17375v1`

This module formalizes Section 3.1 of McKinley and Hoover (*Inequality and Mobility in a Minimal
Model for Evolving Income Distributions*, `arXiv:2503.17375v1`) under standard Lean axioms,
covering Assumptions `a:lognormal-init` and `a:flat-rp` and all propositions and corollaries
under constant `R(p) = R_*`:

* `Papers.«arxiv-2503.17375».flatMu`, `flatVar`, `flatVarNN`, `flatLogNormalMeasure`, `flatPDF`,
  `flatCDF`, `flatTransitionKernel` — evolving log-normal law, density, CDF, and transition
  kernel for flat growth `R(p) = R_*`.
* `Papers.«arxiv-2503.17375».isAgentIncomeProcess_gbm`, `gbm_eq_indist_of_isAgentIncomeProcess`,
  `hasLaw_gbm`, `hasLaw_of_isAgentIncomeProcess_flat`, `flatLogNormal_isIncomePDFSolution`,
  `flatLogNormal_isIncomeCDFSolution`, `flatLogNormal_unshifted_pde_counterexample`,
  `incomePDFSolution_t0_ic_counterexample`, `flatGrowth_wiener_witness` (`prop:lognormal-main`) —
  GBM exact solution, uniqueness, log-normal preservation, PDE verification, counterexamples for
  `income_ineq.tex:190, 290`, and joint witness.
* `Papers.«arxiv-2503.17375».flatLogNormal_mean`, `flatLogNormal_median`,
  `flatLogNormal_gini`, `standardNormalQuantile_cdf`, `flatLogNormal_quantile`,
  `flatLogNormal_median_of_quantile` (`cor:lognormal-mmg`) — closed-form mean, median, Gini
  index, and quantiles.
* `Papers.«arxiv-2503.17375».oneYearGrowth_mean`, `oneYearGrowth_var`, `oneYearGrowth_sd`
  (`cor:one-year-lognormal`) — one-year growth mean, variance, and standard deviation.
* `Papers.«arxiv-2503.17375».flatLogNormal_gic_at`, `flatLogNormal_gic` (`prop:lognormal-gic`) —
  Growth Incidence Curve for the flat-`R(p)` log-normal model.
* `Papers.«arxiv-2503.17375».mobilityTimeFactor`, `flatLogNormal_mobility_eq`,
  `flatLogNormal_mobility_eq_zero_t0`, `flatLogNormal_mobility_eq_of_sigma_zero_at_t0`,
  `flatLogNormal_mobility_t0_counterexample` (`prop:lognormal-mobility`) — `(P₁ → P₂)`-mobility
  with the repaired `T₁ - t₀` time shift and counterexample to the unshifted `T₁` formula.
* `Papers.«arxiv-2503.17375».flatLogNormal_mobility_tendsto_tau_atTop`,
  `flatLogNormal_mobility_tendsto_T_atTop` (`cor:mobility-limits`) — asymptotic limits in the
  time horizon `τ → ∞` and the starting time `T → ∞`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_17375

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators NNReal Topology

/-! ### Assumptions and Log-Normal Parameters (`a:lognormal-init`, `a:flat-rp`) -/

/-- Log-mean parameter `μ(t) = μ₀ + (α - β) * t` (`eq:X-lognormal-param`). -/
def flatMu (μ₀ α β t : ℝ) : ℝ := μ₀ + (α - β) * t

/-- Unapplied definitional equation for `flatMu`. -/
theorem flatMu_def : flatMu = fun (μ₀ α β t : ℝ) ↦ μ₀ + (α - β) * t := (rfl)

/-- Applied characterization of `flatMu`. -/
@[simp, grind =]
theorem flatMu_apply (μ₀ α β t : ℝ) : flatMu μ₀ α β t = μ₀ + (α - β) * t := (rfl)

/-- Log-variance parameter `σ²(t) = σ₀² + 2 * β * t` (`eq:X-lognormal-param`). -/
def flatVar (σ₀ β t : ℝ) : ℝ := σ₀ ^ 2 + 2 * β * t

/-- Unapplied definitional equation for `flatVar`. -/
theorem flatVar_def : flatVar = fun (σ₀ β t : ℝ) ↦ σ₀ ^ 2 + 2 * β * t := (rfl)

/-- Applied characterization of `flatVar`. -/
@[simp, grind =]
theorem flatVar_apply (σ₀ β t : ℝ) : flatVar σ₀ β t = σ₀ ^ 2 + 2 * β * t := (rfl)

/-- Nonnegativity of `flatVar` for `0 ≤ β` and `0 ≤ t`. -/
theorem flatVar_nonneg {σ₀ β t : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) : 0 ≤ flatVar σ₀ β t := by
  rw [flatVar_apply]; positivity

/-- Strict positivity of `flatVar` when `σ₀ ≠ 0`, `0 ≤ β`, and `0 ≤ t`. -/
theorem flatVar_pos_of_ne_zero {σ₀ β t : ℝ} (hσ₀ : σ₀ ≠ 0) (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    0 < flatVar σ₀ β t := by
  have := sq_pos_of_ne_zero hσ₀; rw [flatVar_apply]; positivity

/-- Strict positivity of `flatVar` when `0 < β` and `0 < t`. -/
theorem flatVar_pos_of_pos {σ₀ β t : ℝ} (hβ : 0 < β) (ht : 0 < t) : 0 < flatVar σ₀ β t := by
  rw [flatVar_apply]; positivity

/-- Nonnegative real coercion of `flatVar` for `TauCeti.Probability.logNormalMeasure`. -/
def flatVarNN (σ₀ β t : ℝ) : ℝ≥0 := (flatVar σ₀ β t).toNNReal

/-- Unapplied definitional equation for `flatVarNN`. -/
theorem flatVarNN_def : flatVarNN = fun (σ₀ β t : ℝ) ↦ (flatVar σ₀ β t).toNNReal := (rfl)

/-- Applied characterization of `flatVarNN`. -/
@[simp, grind =]
theorem flatVarNN_apply (σ₀ β t : ℝ) : flatVarNN σ₀ β t = (flatVar σ₀ β t).toNNReal := (rfl)

/-- Coercion of `flatVarNN` to `ℝ` for `0 ≤ β` and `0 ≤ t`. -/
theorem coe_flatVarNN {σ₀ β t : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    (flatVarNN σ₀ β t : ℝ) = flatVar σ₀ β t := by
  rw [flatVarNN_apply, Real.coe_toNNReal _ (flatVar_nonneg hβ ht)]

/-- `flatVarNN` is nonzero whenever `flatVar` is strictly positive. -/
theorem flatVarNN_ne_zero_of_pos {σ₀ β t : ℝ} (h : 0 < flatVar σ₀ β t) :
    flatVarNN σ₀ β t ≠ 0 := by
  rw [flatVarNN_apply]; exact ne_of_gt (Real.toNNReal_pos.mpr h)

/-- Evolving log-normal income distribution `LogNorm(μ(t - t₀), σ²(t - t₀))` under flat
growth `R(p) = R_*` starting from `LogNorm(μ₀, σ₀²)` at time `t₀`. -/
def flatLogNormalMeasure (μ₀ σ₀ Rstar V t₀ t : ℝ) : Measure ℝ :=
  logNormalMeasure
    (flatMu μ₀ (infinitesimalMean (fun _ ↦ Rstar) 0) (infinitesimalVar V) (t - t₀))
    (flatVarNN σ₀ (infinitesimalVar V) (t - t₀))

/-- Unapplied definitional equation for `flatLogNormalMeasure`. -/
theorem flatLogNormalMeasure_def :
    flatLogNormalMeasure = fun (μ₀ σ₀ Rstar V t₀ t : ℝ) ↦
      logNormalMeasure
        (flatMu μ₀ (infinitesimalMean (fun _ ↦ Rstar) 0) (infinitesimalVar V) (t - t₀))
        (flatVarNN σ₀ (infinitesimalVar V) (t - t₀)) := (rfl)

/-- Applied characterization of `flatLogNormalMeasure`. -/
@[simp, grind =]
theorem flatLogNormalMeasure_apply (μ₀ σ₀ Rstar V t₀ t : ℝ) :
    flatLogNormalMeasure μ₀ σ₀ Rstar V t₀ t =
      logNormalMeasure
        (flatMu μ₀ (infinitesimalMean (fun _ ↦ Rstar) 0) (infinitesimalVar V) (t - t₀))
        (flatVarNN σ₀ (infinitesimalVar V) (t - t₀)) := (rfl)

/-- `flatLogNormalMeasure` is a probability measure. -/
instance isProbabilityMeasure_flatLogNormalMeasure (μ₀ σ₀ Rstar V t₀ t : ℝ) :
    IsProbabilityMeasure (flatLogNormalMeasure μ₀ σ₀ Rstar V t₀ t) := by
  rw [flatLogNormalMeasure_apply]; infer_instance

/-- Evolving log-normal PDF `f(x, t)` under flat growth `R(p) = R_*`. -/
def flatPDF (μ₀ σ₀ Rstar V t₀ x t : ℝ) : ℝ :=
  logNormalPDFReal
    (flatMu μ₀ (infinitesimalMean (fun _ ↦ Rstar) 0) (infinitesimalVar V) (t - t₀))
    (flatVarNN σ₀ (infinitesimalVar V) (t - t₀)) x

/-- Unapplied definitional equation for `flatPDF`. -/
theorem flatPDF_def :
    flatPDF = fun (μ₀ σ₀ Rstar V t₀ x t : ℝ) ↦
      logNormalPDFReal
        (flatMu μ₀ (infinitesimalMean (fun _ ↦ Rstar) 0) (infinitesimalVar V) (t - t₀))
        (flatVarNN σ₀ (infinitesimalVar V) (t - t₀)) x := (rfl)

/-- Applied characterization of `flatPDF`. -/
@[simp, grind =]
theorem flatPDF_apply (μ₀ σ₀ Rstar V t₀ x t : ℝ) :
    flatPDF μ₀ σ₀ Rstar V t₀ x t =
      logNormalPDFReal
        (flatMu μ₀ (infinitesimalMean (fun _ ↦ Rstar) 0) (infinitesimalVar V) (t - t₀))
        (flatVarNN σ₀ (infinitesimalVar V) (t - t₀)) x := (rfl)

/-- Evolving log-normal CDF `F(x, t)` under flat growth `R(p) = R_*`. -/
def flatCDF (μ₀ σ₀ Rstar V t₀ x t : ℝ) : ℝ :=
  cdf (flatLogNormalMeasure μ₀ σ₀ Rstar V t₀ t) x

/-- Unapplied definitional equation for `flatCDF`. -/
theorem flatCDF_def :
    flatCDF = fun (μ₀ σ₀ Rstar V t₀ x t : ℝ) ↦
      cdf (flatLogNormalMeasure μ₀ σ₀ Rstar V t₀ t) x := (rfl)

/-- Applied characterization of `flatCDF`. -/
@[simp, grind =]
theorem flatCDF_apply (μ₀ σ₀ Rstar V t₀ x t : ℝ) :
    flatCDF μ₀ σ₀ Rstar V t₀ x t = cdf (flatLogNormalMeasure μ₀ σ₀ Rstar V t₀ t) x := (rfl)

/-- Transition kernel `κ(T₁, x, T₂)` of the flat-`R(p)` agent-based SDE from income `x > 0` at
time `T₁` to time `T₂ ≥ T₁`. -/
def flatTransitionKernel (Rstar V T₁ x T₂ : ℝ) : Measure ℝ :=
  flatLogNormalMeasure (Real.log x) 0 Rstar V T₁ T₂

/-- Unapplied definitional equation for `flatTransitionKernel`. -/
theorem flatTransitionKernel_def :
    flatTransitionKernel = fun (Rstar V T₁ x T₂ : ℝ) ↦
      flatLogNormalMeasure (Real.log x) 0 Rstar V T₁ T₂ := (rfl)

/-- Applied characterization of `flatTransitionKernel`. -/
@[simp, grind =]
theorem flatTransitionKernel_apply (Rstar V T₁ x T₂ : ℝ) :
    flatTransitionKernel Rstar V T₁ x T₂ =
      flatLogNormalMeasure (Real.log x) 0 Rstar V T₁ T₂ := (rfl)

/-- `flatTransitionKernel` is a probability measure. -/
instance isProbabilityMeasure_flatTransitionKernel (Rstar V T₁ x T₂ : ℝ) :
    IsProbabilityMeasure (flatTransitionKernel Rstar V T₁ x T₂) := by
  rw [flatTransitionKernel_apply]; infer_instance

/-- Any nondegenerate log-normal initial density (`σ₀ ≠ 0`) satisfies
`IsAdmissibleInitialPDF` (`a:lognormal-init`). -/
theorem isAdmissibleInitialPDF_flatPDF (μ₀ : ℝ) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (Rstar V t₀ : ℝ) :
    IsAdmissibleInitialPDF (fun x ↦ flatPDF μ₀ σ₀ Rstar V t₀ x t₀) := by
  have hv : flatVarNN σ₀ (infinitesimalVar V) 0 ≠ 0 :=
    flatVarNN_ne_zero_of_pos (flatVar_pos_of_ne_zero hσ₀ (infinitesimalVar_nonneg V) le_rfl)
  simpa only [flatPDF_apply, sub_self, flatMu_apply, mul_zero, add_zero] using
    isAdmissibleInitialPDF_logNormalPDFReal μ₀ hv

/-- Any constant nonnegative growth rate `R(p) = R_* ≥ 0` and variability `V ≥ 0` satisfy
`IsAdmissibleGrowthVar` (`a:flat-rp`). -/
theorem isAdmissibleGrowthVar_flat {Rstar V : ℝ} (hR : 0 ≤ Rstar) (hV : 0 ≤ V) :
    IsAdmissibleGrowthVar (fun _ ↦ Rstar) V := by
  rw [isAdmissibleGrowthVar_iff]
  refine ⟨contDiffOn_const, monotoneOn_const, fun _ _ ↦ hR, by linarith, hV⟩

/-! ### Proposition `prop:lognormal-main`: GBM Solution, Uniqueness, and PDE Verification -/

/-- Exact geometric Brownian motion formula (`eq:X-gbm`) solves the flat-`R(p)` agent-based
income SDE `IsAgentIncomeProcess` for any CDF argument `F` (`prop:lognormal-main`). -/
theorem isAgentIncomeProcess_gbm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_pos : ∀ ω, 0 < X₀ ω) (Rstar V : ℝ) (F : ℝ → ℝ → ℝ) (t₀ : ℝ≥0) :
    IsAgentIncomeProcess (fun _ ↦ Rstar) V F t₀ ℱ W P
      (fun u ω ↦ X₀ ω * Real.exp
        ((infinitesimalMean (fun _ ↦ Rstar) 0 - infinitesimalVar V) * (u : ℝ) +
          √(2 * infinitesimalVar V) * W u ω)) := by
  let α : ℝ := infinitesimalMean (fun _ ↦ Rstar) 0
  let β : ℝ := infinitesimalVar V
  let c : ℝ := α - β
  let s : ℝ := √(2 * β)
  let Z₀ : ℝ≥0 → Ω → ℝ := fun _ ω ↦ Real.log (X₀ ω)
  let Z₁ : ℝ≥0 → Ω → ℝ := fun u _ ↦ c * (u : ℝ)
  let Z₂ : ℝ≥0 → Ω → ℝ := fun u ω ↦ s * W u ω
  let zf : ℝ≥0 → Ω → ℝ := 0
  let cf : ℝ≥0 → Ω → ℝ := fun _ _ ↦ c
  let sf : ℝ≥0 → Ω → ℝ := fun _ _ ↦ s
  have hlogX₀ : StronglyMeasurable[ℱ 0] (fun ω ↦ Real.log (X₀ ω)) :=
    (Real.measurable_log.comp hX₀.measurable).stronglyMeasurable
  have hI₀ : IsItoProcess ℱ W P Z₀ zf zf := IsItoProcess.const hW hcW hlogX₀
  have hZ₁_adapt : StronglyAdapted ℱ Z₁ := fun _ ↦ stronglyMeasurable_const
  have hZ₁_pred : IsStronglyPredictable ℱ Z₁ := hZ₁_adapt.isStronglyPredictable_of_continuous
    fun _ ↦ continuous_const.mul NNReal.continuous_coe
  have hI₁ : IsItoProcess ℱ W P Z₁ cf zf := by
    have := (hW.hasLaw_eval 0).isProbabilityMeasure
    refine ⟨hW, hcW, hZ₁_pred, .of_forall fun _ ↦ continuous_const.mul NNReal.continuous_coe,
      stronglyMeasurable_const, .of_forall fun _ T ↦
        integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top),
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    filter_upwards [hW.localItoIntegral_zero_indist hcW] with ω h0 t
    simp only [Z₁, NNReal.coe_zero, mul_zero, zero_add, h0 t, zf, Pi.zero_apply, add_zero,
      setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal, cf]
    ring
  have hI₂_raw := (IsItoProcess.of_brownian hW hcW hWp).comp_contDiff
    (contDiff_const.mul contDiff_id : ContDiff ℝ 2 (fun y : ℝ ↦ s * y))
  have hd_lin : ∀ y : ℝ, deriv (fun z : ℝ ↦ s * z) y = s := fun y ↦ by simp
  have hd_lin_fn : deriv (fun z : ℝ ↦ s * z) = fun _ ↦ s := funext hd_lin
  have hI₂ : IsItoProcess ℱ W P Z₂ zf sf := by
    have hμ : (fun (t : ℝ≥0) ω ↦ deriv (fun y : ℝ ↦ s * y) (W t ω) * (0 : ℝ≥0 → Ω → ℝ) t ω +
        (1 / 2) * deriv (deriv (fun y : ℝ ↦ s * y)) (W t ω) * ((1 : ℝ≥0 → Ω → ℝ) t ω) ^ 2) =
        zf := by ext t ω; simp [hd_lin, hd_lin_fn, zf]
    have hσ : (fun (t : ℝ≥0) ω ↦ deriv (fun y : ℝ ↦ s * y) (W t ω) * (1 : ℝ≥0 → Ω → ℝ) t ω) =
        sf := by ext t ω; simp [hd_lin, sf]
    rwa [hμ, hσ] at hI₂_raw
  have hexp := ((hI₀.add hI₁).add hI₂).comp_contDiff (Real.contDiff_exp.of_le le_top)
  have hproc : (fun (u : ℝ≥0) ω ↦ Real.exp (((Z₀ + Z₁) + Z₂) u ω)) =
      fun (u : ℝ≥0) ω ↦ X₀ ω * Real.exp (c * (u : ℝ) + s * W u ω) := by
    ext u ω
    simp only [Pi.add_apply, Z₀, Z₁, Z₂, add_assoc, Real.exp_add, Real.exp_log (hX₀_pos ω)]
  have hs2 : s ^ 2 = 2 * β := Real.sq_sqrt (mul_nonneg two_pos.le (infinitesimalVar_nonneg V))
  have hdrift : (fun (u : ℝ≥0) ω ↦
      deriv Real.exp (((Z₀ + Z₁) + Z₂) u ω) * (((zf + cf) + zf) u ω) +
      (1 / 2) * deriv (deriv Real.exp) (((Z₀ + Z₁) + Z₂) u ω) * (((zf + zf) + sf) u ω) ^ 2) =
      fun (u : ℝ≥0) ω ↦ infinitesimalMean (fun _ ↦ Rstar)
        (F (X₀ ω * Real.exp (c * (u : ℝ) + s * W u ω)) ((t₀ : ℝ) + u)) *
          (X₀ ω * Real.exp (c * (u : ℝ) + s * W u ω)) := by
    ext u ω
    have heq := congrFun (congrFun hproc u) ω
    have hc : c = Real.log (1 + Rstar / 100) - β := by simp only [c, α, infinitesimalMean_apply]
    rw [Real.deriv_exp, Real.deriv_exp, heq]
    simp only [Pi.add_apply, zf, Pi.zero_apply, cf, sf, zero_add, add_zero,
      infinitesimalMean_apply, hc]
    rw [hs2]; ring
  have hdiff : (fun (u : ℝ≥0) ω ↦
      deriv Real.exp (((Z₀ + Z₁) + Z₂) u ω) * (((zf + zf) + sf) u ω)) =
      fun (u : ℝ≥0) ω ↦ s * (X₀ ω * Real.exp (c * (u : ℝ) + s * W u ω)) := by
    ext u ω; rw [Real.deriv_exp, congrFun (congrFun hproc u) ω]
    simp only [Pi.add_apply, zf, Pi.zero_apply, sf]; ring
  rw [isAgentIncomeProcess_iff]; rwa [hproc, hdrift, hdiff] at hexp

/-- Uniqueness for strictly positive solutions of the flat-`R(p)` agent-based SDE (`eq:X-gbm`):
every positive solution is `P`-indistinguishable from the explicit GBM formula. -/
theorem gbm_eq_indist_of_isAgentIncomeProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {Rstar V : ℝ} {F : ℝ → ℝ → ℝ} {t₀ : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsAgentIncomeProcess (fun _ ↦ Rstar) V F t₀ ℱ W P X)
    (hX_pos : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, 0 < X u ω) :
    X ≡ᵐ[P] fun u ω ↦ X 0 ω * Real.exp
      ((infinitesimalMean (fun _ ↦ Rstar) 0 - infinitesimalVar V) * (u : ℝ) +
        √(2 * infinitesimalVar V) * W u ω) := by
  rw [isAgentIncomeProcess_iff] at hX
  have hW := hX.isFilteredPreBrownian
  have hcW := hX.ae_continuous_W
  let α : ℝ := infinitesimalMean (fun _ ↦ Rstar) 0
  let β : ℝ := infinitesimalVar V
  have hlog_c2 : ContDiffOn ℝ 2 Real.log (Ioi 0) :=
    Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx
  have hlog_ito := hX.comp_contDiffOn isOpen_Ioi hlog_c2 Real.measurable_log hX_pos
  have hβ : 0 ≤ β := infinitesimalVar_nonneg V
  have hs2 : √(2 * β) ^ 2 = 2 * β := Real.sq_sqrt (by positivity)
  have hd1 : ∀ {x : ℝ}, 0 < x → deriv Real.log x = x⁻¹ := fun hx ↦
    (Real.hasDerivAt_log hx.ne').deriv
  have hd2 : ∀ {x : ℝ}, 0 < x → deriv (deriv Real.log) x = -(x ^ 2)⁻¹ := fun {x} hx ↦ by
    have heq : deriv Real.log =ᶠ[nhds x] fun y : ℝ ↦ y⁻¹ := by
      filter_upwards [Ioi_mem_nhds hx] with y hy; exact (Real.hasDerivAt_log hy.ne').deriv
    rw [heq.deriv_eq, (hasDerivAt_inv hx.ne').deriv]
  have hG_adapt : StronglyAdapted ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ √(2 * β)) :=
    fun _ ↦ stronglyMeasurable_const
  have hG_pred := hG_adapt.isStronglyPredictable_of_continuous fun _ ↦ continuous_const
  have hσ_indist :
      hW.localItoIntegral (fun u ω ↦ deriv Real.log (X u ω) * (√(2 * β) * X u ω)) ≡ᵐ[P]
      fun u ω ↦ √(2 * β) * W u ω := by
    have hcongr := hW.localItoIntegral_congr_indist hcW hlog_ito.locallyBrownianIntegrable_diff
      hG_pred (fun _ ↦ by
        filter_upwards [hX_pos] with ω hω
        refine .of_forall fun s ↦ ?_
        have hs := hω s; rw [hd1 hs]; dsimp only [β]; field_simp [hs.ne'])
    have hconst := hW.localItoIntegral_const_indist hcW
      (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ √(2 * β)))
    refine hcongr.trans (hconst.trans ?_)
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω h0 t; simp [h0]
  filter_upwards [hlog_ito.eq_indist, hσ_indist, hX_pos] with ω hlog hσ hω_pos u
  have hlu := hlog u
  have hint : ∫ s in Ioc 0 u,
      (deriv Real.log (X s ω) * (infinitesimalMean (fun _ ↦ Rstar) (F (X s ω) ((t₀ : ℝ) + s)) *
        X s ω) +
      1 / 2 * deriv (deriv Real.log) (X s ω) * (√(2 * β) * X s ω) ^ 2) ∂nnvolume =
      (α - β) * (u : ℝ) := by
    have heq : ∫ s in Ioc 0 u,
        (deriv Real.log (X s ω) * (infinitesimalMean (fun _ ↦ Rstar) (F (X s ω) ((t₀ : ℝ) + s)) *
          X s ω) +
        1 / 2 * deriv (deriv Real.log) (X s ω) * (√(2 * β) * X s ω) ^ 2) ∂nnvolume =
        ∫ _ in Ioc 0 u, (α - β) ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      have hs := hω_pos s
      have hα : α = Real.log (1 + Rstar / 100) := infinitesimalMean_apply _ _
      rw [hd1 hs, hd2 hs, infinitesimalMean_apply, hα]; field_simp [hs.ne']; rw [hs2]; ring
    rw [heq, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal, mul_comm]
  rw [hint, hσ u] at hlu
  have hexp_eq := congrArg Real.exp hlu
  rwa [Real.exp_log (hω_pos u), Real.exp_add, Real.exp_add, Real.exp_log (hω_pos 0),
    mul_assoc, ← Real.exp_add] at hexp_eq

private lemma hasLaw_exp_gaussianReal (m : ℝ) (v : ℝ≥0) :
    HasLaw Real.exp (logNormalMeasure m v) (gaussianReal m v) :=
  ⟨Real.measurable_exp.aemeasurable, (logNormalMeasure_map_exp m v).symm⟩

/-- Preservation of log-normality (`eq:X-lognormal`): if `X₀ ~ LogNorm(μ₀, σ₀²)` is
`ℱ 0`-measurable, then the GBM process at time `u ≥ 0` has law
`LogNorm(flatMu μ₀ α β u, flatVarNN σ₀ β u)`. -/
theorem hasLaw_gbm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) {X₀ : Ω → ℝ} (hX₀_meas : Measurable[ℱ 0] X₀)
    {μ₀ σ₀ Rstar V : ℝ}
    (hX₀_law : HasLaw X₀ (logNormalMeasure μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) P)
    (u : ℝ≥0) :
    HasLaw (fun ω ↦ X₀ ω * Real.exp
      ((infinitesimalMean (fun _ ↦ Rstar) 0 - infinitesimalVar V) * (u : ℝ) +
        √(2 * infinitesimalVar V) * W u ω))
      (logNormalMeasure
        (flatMu μ₀ (infinitesimalMean (fun _ ↦ Rstar) 0) (infinitesimalVar V) u)
        (flatVarNN σ₀ (infinitesimalVar V) u)) P := by
  let α : ℝ := infinitesimalMean (fun _ ↦ Rstar) 0
  let β : ℝ := infinitesimalVar V
  have hβ : 0 ≤ β := infinitesimalVar_nonneg V
  let v₀ : ℝ≥0 := NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)
  let vu : ℝ≥0 := NNReal.mk (2 * β * (u : ℝ)) (by positivity)
  have hlog_law : HasLaw (fun ω ↦ Real.log (X₀ ω)) (gaussianReal μ₀ v₀) P := by
    refine HasLaw.comp ⟨Real.measurable_log.aemeasurable, ?_⟩ hX₀_law
    rw [logNormalMeasure_map_exp, Measure.map_map Real.measurable_log Real.measurable_exp,
      show Real.log ∘ Real.exp = id from funext Real.log_exp, Measure.map_id]
  have hsW_law : HasLaw (fun ω ↦ √(2 * β) * W u ω) (gaussianReal 0 vu) P := by
    have hmul := gaussianReal_const_mul (hW.hasLaw_eval u) √(2 * β)
    have hv_eq : NNReal.mk (√(2 * β) ^ 2) (sq_nonneg _) * u = vu := by
      ext; rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_mk, Real.sq_sqrt (by positivity)]
    rwa [mul_zero, hv_eq] at hmul
  have hindep : IndepFun (fun ω ↦ Real.log (X₀ ω)) (fun ω ↦ √(2 * β) * W u ω) P :=
    ((hW.indepFun_eval_of_measurable_zero hX₀_meas u).comp
      (measurable_const_mul √(2 * β)) Real.measurable_log).symm
  have hv_sum : v₀ + vu = flatVarNN σ₀ β u := by
    ext; rw [NNReal.coe_add, NNReal.coe_mk, NNReal.coe_mk, coe_flatVarNN hβ u.coe_nonneg,
      flatVar_apply]
  have hsum_law : HasLaw (fun ω ↦ Real.log (X₀ ω) + √(2 * β) * W u ω)
      (gaussianReal μ₀ (flatVarNN σ₀ β u)) P := by
    have hadd : HasLaw ((fun ω ↦ Real.log (X₀ ω)) + (fun ω ↦ √(2 * β) * W u ω))
        (gaussianReal (μ₀ + 0) (v₀ + vu)) P :=
      ⟨hlog_law.aemeasurable.add hsW_law.aemeasurable,
        gaussianReal_add_gaussianReal_of_indepFun hindep hlog_law hsW_law⟩
    rwa [add_zero, hv_sum] at hadd
  have hshift_law := gaussianReal_add_const hsum_law ((α - β) * (u : ℝ))
  have hexp_law : HasLaw (fun ω ↦ Real.exp (Real.log (X₀ ω) + √(2 * β) * W u ω +
      (α - β) * (u : ℝ))) (logNormalMeasure (flatMu μ₀ α β u) (flatVarNN σ₀ β u)) P :=
    ((hasLaw_exp_gaussianReal _ _).comp hshift_law).congr (.of_forall fun _ ↦ rfl)
  refine hexp_law.congr ?_
  have hX₀_pos : ∀ᵐ ω ∂P, 0 < X₀ ω :=
    ae_of_ae_map hX₀_law.aemeasurable (hX₀_law.map_eq ▸ ae_pos_logNormalMeasure μ₀ v₀)
  filter_upwards [hX₀_pos] with ω hω
  rw [show Real.log (X₀ ω) + √(2 * β) * W u ω + (α - β) * (u : ℝ) =
      Real.log (X₀ ω) + ((α - β) * (u : ℝ) + √(2 * β) * W u ω) by ring,
    Real.exp_add (Real.log (X₀ ω)) _, Real.exp_log hω]

/-- Any positive solution of the flat-`R(p)` agent-based SDE starting from `LogNorm(μ₀, σ₀²)`
has evolving law `flatLogNormalMeasure μ₀ σ₀ Rstar V t₀ (t₀ + u)`. -/
theorem hasLaw_of_isAgentIncomeProcess_flat {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {μ₀ σ₀ Rstar V : ℝ} {F : ℝ → ℝ → ℝ} {t₀ : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsAgentIncomeProcess (fun _ ↦ Rstar) V F t₀ ℱ W P X)
    (hX_pos : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, 0 < X u ω)
    (hX₀_law : HasLaw (X 0) (logNormalMeasure μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) P)
    (u : ℝ≥0) :
    HasLaw (X u) (flatLogNormalMeasure μ₀ σ₀ Rstar V t₀ ((t₀ : ℝ) + u)) P := by
  have hX_ito := (isAgentIncomeProcess_iff _ _ _ _ _ _ _ _).mp hX
  have hX₀_meas : Measurable[ℱ 0] (X 0) := (hX_ito.stronglyAdapted_X 0).measurable
  have hlaw :=
    hasLaw_gbm (Rstar := Rstar) (V := V) hX_ito.isFilteredPreBrownian hX₀_meas hX₀_law u
  have h_ae : X u =ᵐ[P] fun ω ↦ X 0 ω * Real.exp
      ((infinitesimalMean (fun _ ↦ Rstar) 0 - infinitesimalVar V) * (u : ℝ) +
        √(2 * infinitesimalVar V) * W u ω) :=
    (gbm_eq_indist_of_isAgentIncomeProcess hX hX_pos).mono fun _ hω ↦ hω u
  simpa only [flatLogNormalMeasure_apply, add_sub_cancel_left] using hlaw.congr h_ae

private lemma logNormalMeasure_eq_withDensity_ofReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    logNormalMeasure m v =
      volume.withDensity fun u ↦ ENNReal.ofReal (logNormalPDFReal m v u) := by
  rw [logNormalMeasure_eq_withDensity m hv]; congr 1; ext u; exact logNormalPDF_eq_ofReal m v u

private lemma hasDerivAt_flatPDF_t (μ₀ σ₀ Rstar V t₀ : ℝ) {x t : ℝ}
    (hσ₀ : σ₀ ≠ 0) (hx : 0 < x) (ht : t₀ < t) :
    let α := infinitesimalMean (fun _ ↦ Rstar) 0
    let β := infinitesimalVar V
    let v := flatVar σ₀ β (t - t₀)
    let y := Real.log x - flatMu μ₀ α β (t - t₀)
    HasDerivAt (flatPDF μ₀ σ₀ Rstar V t₀ x)
      (flatPDF μ₀ σ₀ Rstar V t₀ x t * (-β / v + (α - β) * y / v + β * y ^ 2 / v ^ 2)) t := by
  intro α β v y
  have hβ : 0 ≤ β := infinitesimalVar_nonneg V
  let μfn : ℝ → ℝ := fun τ ↦ flatMu μ₀ α β (τ - t₀)
  let vfn : ℝ → ℝ := fun τ ↦ flatVar σ₀ β (τ - t₀)
  let g : ℝ → ℝ := fun τ ↦
    (x * √(2 * π * vfn τ))⁻¹ * Real.exp (-(Real.log x - μfn τ) ^ 2 / (2 * vfn τ))
  have hv_pos : 0 < v := flatVar_pos_of_ne_zero hσ₀ hβ (sub_nonneg.mpr ht.le)
  have hev : flatPDF μ₀ σ₀ Rstar V t₀ x =ᶠ[nhds t] g := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    rw [flatPDF_apply, logNormalPDFReal_of_pos hx, coe_flatVarNN hβ (sub_nonneg.mpr hτ.le)]
  have hμd : HasDerivAt μfn (α - β) t := by
    simpa [μfn, flatMu_apply] using
      (((hasDerivAt_id t).sub_const t₀).const_mul (α - β)).const_add μ₀
  have hvd : HasDerivAt vfn (2 * β) t := by
    simpa [vfn, flatVar_apply] using
      (((hasDerivAt_id t).sub_const t₀).const_mul (2 * β)).const_add (σ₀ ^ 2)
  have h2πv_pos : 0 < 2 * π * v := by positivity
  have hsqrt : HasDerivAt (fun τ ↦ √(2 * π * vfn τ))
      (2 * π * (2 * β) / (2 * √(2 * π * v))) t := (hvd.const_mul (2 * π)).sqrt h2πv_pos.ne'
  have hpre := (hsqrt.const_mul x).inv (mul_pos hx (Real.sqrt_pos.mpr h2πv_pos)).ne'
  have hyfn : HasDerivAt (fun τ ↦ Real.log x - μfn τ) (-(α - β)) t := by
    simpa [Pi.sub_def] using (hasDerivAt_const t (Real.log x)).sub hμd
  have hy2 : HasDerivAt (fun τ ↦ -(Real.log x - μfn τ) ^ 2) (-((2 * y) * -(α - β))) t := by
    simpa [y, μfn, Pi.neg_def] using (hyfn.pow 2).neg
  have hexp_arg : HasDerivAt (fun τ ↦ -(Real.log x - μfn τ) ^ 2 / (2 * vfn τ))
      ((-((2 * y) * -(α - β)) * (2 * v) - -(y ^ 2) * (2 * (2 * β))) / (2 * v) ^ 2) t :=
    hy2.div (hvd.const_mul 2) (by positivity)
  refine ((hpre.mul hexp_arg.exp).congr_of_eventuallyEq hev).congr_deriv ?_
  have hpdf_eq : flatPDF μ₀ σ₀ Rstar V t₀ x t =
      (x * √(2 * π * v))⁻¹ * Real.exp (-(y ^ 2) / (2 * v)) := by
    rw [flatPDF_apply, logNormalPDFReal_of_pos hx, coe_flatVarNN hβ (sub_nonneg.mpr ht.le)]
  rw [hpdf_eq]
  have hvfn : vfn t = v := rfl
  have hE1 : Real.exp (-(Real.log x - μfn t) ^ 2 / (2 * vfn t)) = Real.exp (-(y ^ 2) / (2 * v)) :=
    rfl
  have hsqrt_ne : √(2 * π * v) ≠ 0 := (Real.sqrt_pos.mpr h2πv_pos).ne'
  have hsq : √(2 * π * v) ^ 2 = 2 * π * v := Real.sq_sqrt h2πv_pos.le
  simp only [Pi.inv_apply]
  rw [hvfn, hE1]
  set E : ℝ := Real.exp (-(y ^ 2) / (2 * v))
  field_simp [hx.ne', hv_pos.ne', hsqrt_ne, Real.pi_ne_zero]
  rw [hsq]; ring

private lemma hasDerivAt_x_mul_flatPDF (μ₀ σ₀ Rstar V t₀ : ℝ) {t ξ : ℝ}
    (hσ₀ : σ₀ ≠ 0) (ht : t₀ ≤ t) (hξ : 0 < ξ) :
    let α := infinitesimalMean (fun _ ↦ Rstar) 0
    let β := infinitesimalVar V
    let v := flatVar σ₀ β (t - t₀)
    let y := Real.log ξ - flatMu μ₀ α β (t - t₀)
    HasDerivAt (fun u ↦ u * flatPDF μ₀ σ₀ Rstar V t₀ u t)
      (-(y / v) * flatPDF μ₀ σ₀ Rstar V t₀ ξ t) ξ := by
  intro α β v y
  have hβ : 0 ≤ β := infinitesimalVar_nonneg V
  have hv_pos : 0 < v := flatVar_pos_of_ne_zero hσ₀ hβ (sub_nonneg.mpr ht)
  let c : ℝ := (√(2 * π * v))⁻¹
  let g : ℝ → ℝ := fun u ↦ c * Real.exp (-(Real.log u - flatMu μ₀ α β (t - t₀)) ^ 2 / (2 * v))
  have hev : (fun u ↦ u * flatPDF μ₀ σ₀ Rstar V t₀ u t) =ᶠ[nhds ξ] g := by
    filter_upwards [Ioi_mem_nhds hξ] with u hu
    rw [flatPDF_apply, logNormalPDFReal_of_pos hu, coe_flatVarNN hβ (sub_nonneg.mpr ht)]
    dsimp only [c, g]
    rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]
  have hlogd : HasDerivAt (fun u ↦ Real.log u - flatMu μ₀ α β (t - t₀)) ξ⁻¹ ξ := by
    simpa using (Real.hasDerivAt_log hξ.ne').sub_const (flatMu μ₀ α β (t - t₀))
  have harg : HasDerivAt (fun u ↦ -(Real.log u - flatMu μ₀ α β (t - t₀)) ^ 2 / (2 * v))
      (-((2 * y) * ξ⁻¹) / (2 * v)) ξ := by
    simpa [y, Pi.neg_def] using ((hlogd.pow 2).neg).div_const (2 * v)
  have hgd : HasDerivAt g
      (c * (Real.exp (-(y ^ 2) / (2 * v)) * (-((2 * y) * ξ⁻¹) / (2 * v)))) ξ := by
    simpa [g, y] using (harg.exp).const_mul c
  refine (hgd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [flatPDF_apply, logNormalPDFReal_of_pos hξ, coe_flatVarNN hβ (sub_nonneg.mpr ht)]
  simp only [c, v, y]
  have hsqrt_ne : √(2 * π * (σ₀ ^ 2 + 2 * β * (t - t₀))) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hξ.ne', hv_pos.ne', hsqrt_ne]; ring

private lemma hasDerivAt_x_sq_mul_flatPDF (μ₀ σ₀ Rstar V t₀ : ℝ) {t ξ : ℝ}
    (hσ₀ : σ₀ ≠ 0) (ht : t₀ ≤ t) (hξ : 0 < ξ) :
    let α := infinitesimalMean (fun _ ↦ Rstar) 0
    let β := infinitesimalVar V
    let v := flatVar σ₀ β (t - t₀)
    let y := Real.log ξ - flatMu μ₀ α β (t - t₀)
    HasDerivAt (fun u ↦ u ^ 2 * flatPDF μ₀ σ₀ Rstar V t₀ u t)
      (ξ * flatPDF μ₀ σ₀ Rstar V t₀ ξ t * (1 - y / v)) ξ := by
  intro α β v y
  have hd1 := hasDerivAt_x_mul_flatPDF μ₀ σ₀ Rstar V t₀ hσ₀ ht hξ
  refine (((hasDerivAt_id ξ).mul hd1).congr_of_eventuallyEq
    (.of_forall fun u ↦ by simp [sq, mul_assoc])).congr_deriv ?_
  simp only [id_eq, one_mul]; ring

private lemma hasDerivAt_deriv_x_sq_mul_flatPDF (μ₀ σ₀ Rstar V t₀ : ℝ) {t ξ : ℝ}
    (hσ₀ : σ₀ ≠ 0) (ht : t₀ ≤ t) (hξ : 0 < ξ) :
    let α := infinitesimalMean (fun _ ↦ Rstar) 0
    let β := infinitesimalVar V
    let v := flatVar σ₀ β (t - t₀)
    let y := Real.log ξ - flatMu μ₀ α β (t - t₀)
    HasDerivAt (deriv (fun u ↦ u ^ 2 * flatPDF μ₀ σ₀ Rstar V t₀ u t))
      (flatPDF μ₀ σ₀ Rstar V t₀ ξ t * (-1 / v - y / v + y ^ 2 / v ^ 2)) ξ := by
  intro α β v y
  have hv_pos : 0 < v :=
    flatVar_pos_of_ne_zero hσ₀ (infinitesimalVar_nonneg V) (sub_nonneg.mpr ht)
  let m : ℝ := flatMu μ₀ α β (t - t₀)
  have hev : deriv (fun u ↦ u ^ 2 * flatPDF μ₀ σ₀ Rstar V t₀ u t) =ᶠ[nhds ξ]
      fun u ↦ (u * flatPDF μ₀ σ₀ Rstar V t₀ u t) * (1 - (Real.log u - m) / v) := by
    filter_upwards [Ioi_mem_nhds hξ] with u hu
    exact (hasDerivAt_x_sq_mul_flatPDF μ₀ σ₀ Rstar V t₀ hσ₀ ht hu).deriv
  have hd_xf := hasDerivAt_x_mul_flatPDF μ₀ σ₀ Rstar V t₀ hσ₀ ht hξ
  have hd_fac : HasDerivAt (fun u ↦ 1 - (Real.log u - m) / v) (-(ξ⁻¹ / v)) ξ := by
    simpa [Pi.sub_def] using
      (hasDerivAt_const ξ (1 : ℝ)).sub (((Real.hasDerivAt_log hξ.ne').sub_const m).div_const v)
  refine ((hd_xf.mul hd_fac).congr_of_eventuallyEq hev).congr_deriv ?_
  change (-(y / v) * flatPDF μ₀ σ₀ Rstar V t₀ ξ t) * (1 - y / v) +
      (ξ * flatPDF μ₀ σ₀ Rstar V t₀ ξ t) * -(ξ⁻¹ / v) =
    flatPDF μ₀ σ₀ Rstar V t₀ ξ t * (-1 / v - y / v + y ^ 2 / v ^ 2)
  field_simp [hξ.ne', hv_pos.ne']; ring

/-- The evolving log-normal density `flatPDF` and CDF `flatCDF` solve the population PDF PDE
(`eq:defn-pde-pdf`) when `σ₀ ≠ 0` (`prop:lognormal-main`). -/
theorem flatLogNormal_isIncomePDFSolution (μ₀ : ℝ) {σ₀ Rstar V t₀ : ℝ} (hσ₀ : σ₀ ≠ 0) :
    IsIncomePDFSolution (fun _ ↦ Rstar) V t₀
      (logNormalPDFReal μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)))
      (flatPDF μ₀ σ₀ Rstar V t₀) (flatCDF μ₀ σ₀ Rstar V t₀) := by
  let α : ℝ := infinitesimalMean (fun _ ↦ Rstar) 0
  let β : ℝ := infinitesimalVar V
  have hβ : 0 ≤ β := infinitesimalVar_nonneg V
  rw [isIncomePDFSolution_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _ t ht
    have hv_ne : flatVarNN σ₀ β (t - t₀) ≠ 0 :=
      flatVarNN_ne_zero_of_pos (flatVar_pos_of_ne_zero hσ₀ hβ (sub_nonneg.mpr ht))
    let m : ℝ := flatMu μ₀ α β (t - t₀)
    let v : ℝ≥0 := flatVarNN σ₀ β (t - t₀)
    have hcdf0 : cdf (logNormalMeasure m v) 0 = 0 := by
      rw [cdf_logNormalMeasure_eq m hv_ne 0, ite_eq_left le_rfl]
    have hsub := cdf_sub_cdf_eq_integral_of_eq_withDensity
      (logNormalMeasure_eq_withDensity_ofReal m hv_ne)
      (measurable_logNormalPDFReal m v).aemeasurable
      (.of_forall (logNormalPDFReal_nonneg m v)) 0 x
    rw [hcdf0, sub_zero] at hsub
    simpa only [flatCDF_apply, flatLogNormalMeasure_apply, flatPDF_apply] using hsub
  · intro x hx t ht
    have hdt := hasDerivAt_flatPDF_t μ₀ σ₀ Rstar V t₀ hσ₀ hx ht
    have hd_drift_base := hasDerivAt_x_mul_flatPDF μ₀ σ₀ Rstar V t₀ hσ₀ ht.le hx
    have hev_drift : (fun ξ ↦ infinitesimalMean (fun _ ↦ Rstar) (flatCDF μ₀ σ₀ Rstar V t₀ ξ t) *
        ξ * flatPDF μ₀ σ₀ Rstar V t₀ ξ t) =
        fun ξ ↦ α * (ξ * flatPDF μ₀ σ₀ Rstar V t₀ ξ t) := by
      ext ξ; simp only [α, infinitesimalMean_apply, mul_assoc]
    have hd_drift := hev_drift ▸ hd_drift_base.const_mul α
    have hd_diff_base := hasDerivAt_x_sq_mul_flatPDF μ₀ σ₀ Rstar V t₀ hσ₀ ht.le hx
    have hev_diff : (fun ξ ↦ β * ξ ^ 2 * flatPDF μ₀ σ₀ Rstar V t₀ ξ t) =
        fun ξ ↦ β * (ξ ^ 2 * flatPDF μ₀ σ₀ Rstar V t₀ ξ t) := by ext ξ; ring
    have hd_diff := hev_diff ▸ hd_diff_base.const_mul β
    have hd_diff2_base := hasDerivAt_deriv_x_sq_mul_flatPDF μ₀ σ₀ Rstar V t₀ hσ₀ ht.le hx
    have hev_deriv : deriv (fun ξ ↦ β * ξ ^ 2 * flatPDF μ₀ σ₀ Rstar V t₀ ξ t) =
        fun ξ ↦ β * deriv (fun u ↦ u ^ 2 * flatPDF μ₀ σ₀ Rstar V t₀ u t) ξ := by
      ext ξ; rw [hev_diff, deriv_const_mul_field]
    have hd_diff2 := hev_deriv ▸ hd_diff2_base.const_mul β
    refine ⟨hdt.differentiableAt, hd_drift.differentiableAt, hd_diff.differentiableAt,
      hd_diff2.differentiableAt, ?_⟩
    rw [hdt.deriv, hd_drift.deriv, hd_diff2.deriv]; ring
  · intro x _
    simp only [flatPDF_apply, sub_self, flatMu_apply, mul_zero, add_zero, flatVarNN_apply,
      flatVar_apply, Real.toNNReal_of_nonneg (sq_nonneg σ₀)]
  · intro t _
    rw [flatPDF_apply]; exact logNormalPDFReal_of_nonpos le_rfl _ _

private lemma hasDerivAt_flatCDF_t (μ₀ σ₀ Rstar V t₀ : ℝ) {x t : ℝ}
    (hσ₀ : σ₀ ≠ 0) (hx : 0 < x) (ht : t₀ < t) :
    let α := infinitesimalMean (fun _ ↦ Rstar) 0
    let β := infinitesimalVar V
    let v := flatVar σ₀ β (t - t₀)
    let y := Real.log x - flatMu μ₀ α β (t - t₀)
    HasDerivAt (flatCDF μ₀ σ₀ Rstar V t₀ x)
      (x * flatPDF μ₀ σ₀ Rstar V t₀ x t * (-(α - β) - y * β / v)) t := by
  intro α β v y
  have hβ : 0 ≤ β := infinitesimalVar_nonneg V
  let μfn : ℝ → ℝ := fun τ ↦ flatMu μ₀ α β (τ - t₀)
  let vfn : ℝ → ℝ := fun τ ↦ flatVar σ₀ β (τ - t₀)
  let g : ℝ → ℝ := fun τ ↦ (1 + TauCeti.Real.erf ((Real.log x - μfn τ) / √(2 * vfn τ))) / 2
  have hv_pos : 0 < v := flatVar_pos_of_ne_zero hσ₀ hβ (sub_nonneg.mpr ht.le)
  have hev : flatCDF μ₀ σ₀ Rstar V t₀ x =ᶠ[nhds t] g := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    have hnn := flatVarNN_ne_zero_of_pos (flatVar_pos_of_ne_zero hσ₀ hβ (sub_nonneg.mpr hτ.le))
    rw [flatCDF_apply, flatLogNormalMeasure_apply, cdf_logNormalMeasure_eq _ hnn,
      ite_eq_right (not_le.mpr hx), coe_flatVarNN hβ (sub_nonneg.mpr hτ.le)]
  have hμd : HasDerivAt μfn (α - β) t := by
    simpa [μfn, flatMu_apply] using
      (((hasDerivAt_id t).sub_const t₀).const_mul (α - β)).const_add μ₀
  have hvd : HasDerivAt vfn (2 * β) t := by
    simpa [vfn, flatVar_apply] using
      (((hasDerivAt_id t).sub_const t₀).const_mul (2 * β)).const_add (σ₀ ^ 2)
  have hyfn : HasDerivAt (fun τ ↦ Real.log x - μfn τ) (-(α - β)) t := by
    simpa [Pi.sub_def] using (hasDerivAt_const t (Real.log x)).sub hμd
  have h2v_pos : 0 < 2 * v := by positivity
  have hsqrt : HasDerivAt (fun τ ↦ √(2 * vfn τ)) (2 * (2 * β) / (2 * √(2 * v))) t :=
    (hvd.const_mul 2).sqrt h2v_pos.ne'
  have harg : HasDerivAt (fun τ ↦ (Real.log x - μfn τ) / √(2 * vfn τ))
      ((-(α - β) * √(2 * v) - y * (2 * (2 * β) / (2 * √(2 * v)))) / √(2 * v) ^ 2) t :=
    hyfn.div hsqrt (Real.sqrt_pos.mpr h2v_pos).ne'
  have herf := (TauCeti.Real.hasDerivAt_erf (y / √(2 * v))).comp t harg
  have hgd : HasDerivAt g
      ((2 / √π * Real.exp (-(y / √(2 * v)) ^ 2) *
        ((-(α - β) * √(2 * v) - y * (2 * (2 * β) / (2 * √(2 * v)))) /
          √(2 * v) ^ 2)) / 2) t := by
    simpa [g, Pi.add_def] using (herf.const_add 1).div_const 2
  refine (hgd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [flatPDF_apply, logNormalPDFReal_of_pos hx, coe_flatVarNN hβ (sub_nonneg.mpr ht.le)]
  have hsqrt_2v_ne : √(2 * v) ≠ 0 := (Real.sqrt_pos.mpr h2v_pos).ne'
  have hsqrt_pi_ne : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq2v : √(2 * v) ^ 2 = 2 * v := Real.sq_sqrt h2v_pos.le
  have hsq_prod : √(2 * π * v) = √π * √(2 * v) := by
    rw [show 2 * π * v = π * (2 * v) by ring, Real.sqrt_mul Real.pi_pos.le]
  rw [show -((y / √(2 * v)) ^ 2) = -(y ^ 2) / (2 * v) by rw [div_pow, hsq2v]; ring,
    hsq2v, hsq_prod]
  set E : ℝ := Real.exp (-(y ^ 2) / (2 * v))
  change (2 / √π * E * ((-(α - β) * √(2 * v) -
      y * (2 * (2 * β) / (2 * √(2 * v)))) / (2 * v))) / 2 =
    x * ((x * (√π * √(2 * v)))⁻¹ * E) * (-(α - β) - y * β / v)
  field_simp [hx.ne', hv_pos.ne', hsqrt_2v_ne, hsqrt_pi_ne]; rw [hsq2v]; ring

private lemma hasDerivAt_flatCDF_x (μ₀ σ₀ Rstar V t₀ : ℝ) {t ξ : ℝ}
    (hσ₀ : σ₀ ≠ 0) (ht : t₀ ≤ t) (hξ : 0 < ξ) :
    HasDerivAt (fun u ↦ flatCDF μ₀ σ₀ Rstar V t₀ u t) (flatPDF μ₀ σ₀ Rstar V t₀ ξ t) ξ := by
  have hβ : 0 ≤ infinitesimalVar V := infinitesimalVar_nonneg V
  have hv_ne : flatVarNN σ₀ (infinitesimalVar V) (t - t₀) ≠ 0 :=
    flatVarNN_ne_zero_of_pos (flatVar_pos_of_ne_zero hσ₀ hβ (sub_nonneg.mpr ht))
  let m : ℝ := flatMu μ₀ (infinitesimalMean (fun _ ↦ Rstar) 0) (infinitesimalVar V) (t - t₀)
  let v : ℝ≥0 := flatVarNN σ₀ (infinitesimalVar V) (t - t₀)
  have hcont : ContinuousAt (logNormalPDFReal m v) ξ := by
    have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv_ne)
    have h1 : ContinuousAt (fun u : ℝ ↦ (u * √(2 * π * (v : ℝ)))⁻¹) ξ :=
      (continuousAt_id.mul continuousAt_const).inv₀
        (mul_ne_zero hξ.ne' (Real.sqrt_pos.mpr (by positivity)).ne')
    have h2 : ContinuousAt (fun u : ℝ ↦ -(Real.log u - m) ^ 2 / (2 * (v : ℝ))) ξ :=
      ((((Real.continuousAt_log hξ.ne').sub continuousAt_const).pow 2).neg).div_const _
    refine (h1.mul (Real.continuous_exp.continuousAt.comp h2)).congr ?_
    filter_upwards [Ioi_mem_nhds hξ] with u hu
    exact (logNormalPDFReal_of_pos hu m v).symm
  exact hasDerivAt_cdf_of_eq_withDensity (logNormalMeasure_eq_withDensity_ofReal m hv_ne)
    (measurable_logNormalPDFReal m v).aemeasurable
    (.of_forall (logNormalPDFReal_nonneg m v)) hcont

private lemma hasDerivAt_flatCDF_xx (μ₀ σ₀ Rstar V t₀ : ℝ) {t ξ : ℝ}
    (hσ₀ : σ₀ ≠ 0) (ht : t₀ ≤ t) (hξ : 0 < ξ) :
    let α := infinitesimalMean (fun _ ↦ Rstar) 0
    let β := infinitesimalVar V
    let v := flatVar σ₀ β (t - t₀)
    let y := Real.log ξ - flatMu μ₀ α β (t - t₀)
    HasDerivAt (deriv (fun u ↦ flatCDF μ₀ σ₀ Rstar V t₀ u t))
      (flatPDF μ₀ σ₀ Rstar V t₀ ξ t * (-1 / ξ - y / (v * ξ))) ξ := by
  intro α β v y
  have hv_pos : 0 < v :=
    flatVar_pos_of_ne_zero hσ₀ (infinitesimalVar_nonneg V) (sub_nonneg.mpr ht)
  have hev : deriv (fun u ↦ flatCDF μ₀ σ₀ Rstar V t₀ u t) =ᶠ[nhds ξ]
      fun u ↦ flatPDF μ₀ σ₀ Rstar V t₀ u t := by
    filter_upwards [Ioi_mem_nhds hξ] with u hu
    exact (hasDerivAt_flatCDF_x μ₀ σ₀ Rstar V t₀ hσ₀ ht hu).deriv
  have hxf := hasDerivAt_x_mul_flatPDF μ₀ σ₀ Rstar V t₀ hσ₀ ht hξ
  have hev2 : (fun u ↦ u⁻¹ * (u * flatPDF μ₀ σ₀ Rstar V t₀ u t)) =ᶠ[nhds ξ]
      fun u ↦ flatPDF μ₀ σ₀ Rstar V t₀ u t := by
    filter_upwards [Ioi_mem_nhds hξ] with u hu; field_simp [hu.ne']
  refine (((hasDerivAt_inv hξ.ne').mul hxf).congr_of_eventuallyEq
    (hev.trans hev2.symm)).congr_deriv ?_
  change -(ξ ^ 2)⁻¹ * (ξ * flatPDF μ₀ σ₀ Rstar V t₀ ξ t) +
      ξ⁻¹ * (-(y / v) * flatPDF μ₀ σ₀ Rstar V t₀ ξ t) =
    flatPDF μ₀ σ₀ Rstar V t₀ ξ t * (-1 / ξ - y / (v * ξ))
  field_simp [hξ.ne', hv_pos.ne']; ring

/-- The evolving log-normal CDF `flatCDF` solves the autonomous CDF PDE (`eq:defn-pde-cdf`)
when `σ₀ ≠ 0` (`prop:lognormal-main`). -/
theorem flatLogNormal_isIncomeCDFSolution (μ₀ : ℝ) {σ₀ Rstar V t₀ : ℝ} (hσ₀ : σ₀ ≠ 0) :
    IsIncomeCDFSolution (fun _ ↦ Rstar) V t₀
      (fun x ↦ cdf (logNormalMeasure μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) x)
      (flatCDF μ₀ σ₀ Rstar V t₀) := by
  let α : ℝ := infinitesimalMean (fun _ ↦ Rstar) 0
  let β : ℝ := infinitesimalVar V
  have hβ : 0 ≤ β := infinitesimalVar_nonneg V
  rw [isIncomeCDFSolution_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx t ht
    have hdt := hasDerivAt_flatCDF_t μ₀ σ₀ Rstar V t₀ hσ₀ hx ht
    have hdx := hasDerivAt_flatCDF_x μ₀ σ₀ Rstar V t₀ hσ₀ ht.le hx
    have hdxx := hasDerivAt_flatCDF_xx μ₀ σ₀ Rstar V t₀ hσ₀ ht.le hx
    refine ⟨hdt.differentiableAt, hdx.differentiableAt, hdxx.differentiableAt, ?_⟩
    have hα : infinitesimalMean (fun _ ↦ Rstar) (flatCDF μ₀ σ₀ Rstar V t₀ x t) = α := by
      simp only [α, infinitesimalMean_apply]
    rw [hdt.deriv, hdx.deriv, hdxx.deriv, hα]
    have hv_pos : 0 < flatVar σ₀ β (t - t₀) :=
      flatVar_pos_of_ne_zero hσ₀ hβ (sub_nonneg.mpr ht.le)
    field_simp [hx.ne', hv_pos.ne']; ring
  · intro x _
    simp only [flatCDF_apply, flatLogNormalMeasure_apply, sub_self, flatMu_apply, mul_zero,
      add_zero, flatVarNN_apply, flatVar_apply, Real.toNNReal_of_nonneg (sq_nonneg σ₀)]
  · intro t ht
    have hv_ne := flatVarNN_ne_zero_of_pos (flatVar_pos_of_ne_zero hσ₀ hβ (sub_nonneg.mpr ht.le))
    rw [flatCDF_apply, flatLogNormalMeasure_apply, cdf_logNormalMeasure_eq _ hv_ne 0,
      ite_eq_left le_rfl]
  · intro t _; exact tendsto_cdf_atTop (flatLogNormalMeasure μ₀ σ₀ Rstar V t₀ t)

/-- Counterexample (`prop:lognormal-main`, `income_ineq.tex:290`): the unshifted
`LogNorm(μ(t), σ²(t))` density and CDF fail `defn:pde-model` initial conditions when `t₀ > 0`
and disagree with `flatPDF` and `flatCDF` for `t > t₀`. -/
theorem flatLogNormal_unshifted_pde_counterexample :
    ¬ ∀ (μ₀ σ₀ Rstar V t₀ : ℝ), 0 < σ₀ → 0 ≤ Rstar → 0 < V → 0 < t₀ →
      let α := infinitesimalMean (fun _ ↦ Rstar) 0
      let β := infinitesimalVar V
      let f₀ := logNormalPDFReal μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))
      let F₀ := fun x ↦ cdf (logNormalMeasure μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) x
      let f_un := fun x t ↦ logNormalPDFReal (flatMu μ₀ α β t) (flatVarNN σ₀ β t) x
      let F_un := fun x t ↦ cdf (logNormalMeasure (flatMu μ₀ α β t) (flatVarNN σ₀ β t)) x
      IsIncomePDFSolution (fun _ ↦ Rstar) V t₀ f₀ f_un F_un ∨
        IsIncomeCDFSolution (fun _ ↦ Rstar) V t₀ F₀ F_un ∨
        (∀ x > 0, ∀ t > t₀, flatPDF μ₀ σ₀ Rstar V t₀ x t = f_un x t) ∨
        (∀ x > 0, ∀ t > t₀, flatCDF μ₀ σ₀ Rstar V t₀ x t = F_un x t) := by
  intro h
  have hcase := h 0 1 0 100 1 one_pos le_rfl (by norm_num) one_pos
  dsimp only at hcase
  set β : ℝ := infinitesimalVar 100
  have hβ : 0 < β := infinitesimalVar_pos_iff.mpr (by norm_num)
  have hα : infinitesimalMean (fun _ ↦ (0 : ℝ)) 0 = 0 := by simp [infinitesimalMean_apply]
  let v₀ : ℝ≥0 := NNReal.mk (1 ^ 2) (sq_nonneg 1)
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by have := congrArg NNReal.toReal h0; norm_num [v₀] at this
  have hne : ∀ k : ℝ, 0 ≤ k → flatVarNN 1 β k ≠ 0 := fun k hk ↦
    flatVarNN_ne_zero_of_pos (flatVar_pos_of_ne_zero one_ne_zero hβ.le hk)
  have hvc : ∀ k : ℝ, 0 ≤ k → (flatVarNN 1 β k : ℝ) = 1 + 2 * β * k := fun k hk ↦ by
    rw [coe_flatVarNN hβ.le hk, flatVar_apply]; ring
  have hβ_eq : infinitesimalVar 100 = β := rfl
  have hinv : ∀ (a b : ℝ), 0 < a → a < b → (√(2 * π * b))⁻¹ < (√(2 * π * a))⁻¹ := fun a b ha hab ↦
    inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_lt_sqrt (by positivity) (by nlinarith [Real.pi_pos]))
  rcases hcase with hPDF | hCDF | hfp | hFc
  · have heq := ((isIncomePDFSolution_iff _ _ _ _ _ _).mp hPDF).2.2.1 1 zero_le_one
    rw [logNormalPDFReal_of_pos zero_lt_one, logNormalPDFReal_of_pos zero_lt_one,
      hvc 1 zero_le_one, show (v₀ : ℝ) = 1 by norm_num [v₀]] at heq
    simp only [hα, flatMu_apply, zero_sub, zero_add, mul_one, Real.log_one, sub_zero, neg_zero,
      zero_pow two_ne_zero, zero_div, Real.exp_zero, one_mul, neg_sq] at heq
    have hexp := Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hβ)) (by positivity) :
        -(β ^ 2) / (2 * (1 + 2 * β)) < 0)
    have hmul := mul_lt_mul' (hinv 1 (1 + 2 * β) one_pos (by linarith)).le hexp
      (by positivity) (by positivity)
    simp only [mul_one] at hmul; linarith
  · have heq := ((isIncomeCDFSolution_iff _ _ _ _ _).mp hCDF).2.1 1 zero_le_one
    rw [cdf_logNormalMeasure_eq _ (hne 1 zero_le_one), cdf_logNormalMeasure_eq _ hv₀_ne,
      ite_eq_right (not_le.mpr zero_lt_one), ite_eq_right (not_le.mpr zero_lt_one),
      hvc 1 zero_le_one, show (v₀ : ℝ) = 1 by norm_num [v₀]] at heq
    simp only [hα, flatMu_apply, zero_sub, zero_add, mul_one, Real.log_one, sub_zero, zero_div,
      TauCeti.Real.erf_zero, sub_neg_eq_add] at heq
    have hpos : 0 < TauCeti.Real.erf (β / √(2 * (1 + 2 * β))) := TauCeti.Real.erf_zero ▸
      TauCeti.Real.strictMono_erf (div_pos hβ (Real.sqrt_pos.mpr (by linarith)))
    linarith
  · have heq := hfp 1 zero_lt_one 2 one_lt_two
    simp only [flatPDF_apply, hα, flatMu_apply, zero_sub, zero_add, neg_mul,
      show (2 - 1 : ℝ) = 1 by norm_num, mul_one] at heq
    rw [logNormalPDFReal_of_pos zero_lt_one, logNormalPDFReal_of_pos zero_lt_one,
      hvc 1 zero_le_one, hvc 2 (by norm_num)] at heq
    simp only [hβ_eq, Real.log_one, zero_sub, neg_neg, one_mul, mul_comm β 2] at heq
    have hexp : Real.exp (-((2 * β) ^ 2) / (2 * (1 + 2 * β * 2))) <
        Real.exp (-(β ^ 2) / (2 * (1 + 2 * β * 1))) := by
      rw [neg_div, neg_div, Real.exp_lt_exp, neg_lt_neg_iff,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hβ]
    have hmul := mul_lt_mul'
      (hinv (1 + 2 * β * 1) (1 + 2 * β * 2) (by positivity) (by linarith)).le hexp
      (Real.exp_nonneg _) (by positivity)
    linarith
  · have heq := hFc 1 zero_lt_one 2 one_lt_two
    simp only [flatCDF_apply, flatLogNormalMeasure_apply, hα, flatMu_apply, zero_sub, zero_add,
      neg_mul, show (2 - 1 : ℝ) = 1 by norm_num, mul_one] at heq
    rw [cdf_logNormalMeasure_eq _ (hne 1 zero_le_one),
      cdf_logNormalMeasure_eq _ (hne 2 (by norm_num)), ite_eq_right (not_le.mpr zero_lt_one),
      ite_eq_right (not_le.mpr zero_lt_one), hvc 1 zero_le_one, hvc 2 (by norm_num)] at heq
    simp only [hβ_eq, Real.log_one, sub_neg_eq_add, zero_add, mul_comm β 2] at heq
    have hsq : (β / √(2 * (1 + 2 * β * 1))) ^ 2 < ((2 * β) / √(2 * (1 + 2 * β * 2))) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos hβ]
    have hlt := TauCeti.Real.strictMono_erf (lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq); linarith

/-- Counterexample (`defn:pde-model`, `income_ineq.tex:190`): the printed
initial condition `f(x, 0) = f₀(x)` fails for `t₀ > 0` (`IsIncomePDFSolution` sets
`f(x, t₀) = f₀(x)` and leaves `t < t₀` unconstrained, witnessed at `t₀ = 1, R_* = 0, V = 100`). -/
theorem incomePDFSolution_t0_ic_counterexample :
    ¬ ∀ (R : ℝ → ℝ) (V t₀ : ℝ) (f₀ F₀ : ℝ → ℝ) (f F : ℝ → ℝ → ℝ),
      IsAdmissibleGrowthVar R V → IsAdmissibleInitialPDF f₀ →
      (∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ) →
      0 < t₀ → IsIncomePDFSolution R V t₀ f₀ f F → IsIncomeCDFSolution R V t₀ F₀ F →
      ∀ x ≥ 0, f x 0 = f₀ x := by
  intro h
  let R : ℝ → ℝ := fun _ ↦ 0; let v₀ : ℝ≥0 := NNReal.mk (1 ^ 2) (sq_nonneg 1)
  let f₀ : ℝ → ℝ := logNormalPDFReal 0 v₀; let F₀ : ℝ → ℝ := fun x ↦ cdf (logNormalMeasure 0 v₀) x
  let f : ℝ → ℝ → ℝ := fun x t ↦ if t < 1 then 0 else flatPDF 0 1 0 100 1 x t
  let F : ℝ → ℝ → ℝ := flatCDF 0 1 0 100 1
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by have := congrArg NNReal.toReal h0; norm_num [v₀] at this
  have hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ := fun x _ ↦ by
    have h0 : cdf (logNormalMeasure 0 v₀) 0 = 0 := by
      rw [cdf_logNormalMeasure_eq 0 hv₀_ne 0, ite_eq_left le_rfl]
    simpa only [F₀, f₀, h0, sub_zero] using cdf_sub_cdf_eq_integral_of_eq_withDensity
      (logNormalMeasure_eq_withDensity_ofReal 0 hv₀_ne)
      (measurable_logNormalPDFReal 0 v₀).aemeasurable
      (.of_forall (logNormalPDFReal_nonneg 0 v₀)) 0 x
  have hPDFb := ((isIncomePDFSolution_iff R 100 1 f₀ (flatPDF 0 1 0 100 1) F).mp
    (flatLogNormal_isIncomePDFSolution 0 (Rstar := 0) (V := 100) (t₀ := 1) one_ne_zero))
  have hPDF : IsIncomePDFSolution R 100 1 f₀ f F := by
    rw [isIncomePDFSolution_iff]
    refine ⟨fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_, fun x hx ↦ ?_, fun t ht ↦ ?_⟩
    · simp only [f, ite_eq_right (not_lt.mpr ht)]; exact hPDFb.1 x hx t ht
    · obtain ⟨hdt, hd1, hd2, hd3, hpde⟩ := hPDFb.2.1 x hx t ht
      have hev : f x =ᶠ[nhds t] flatPDF 0 1 0 100 1 x :=
        Eventually.mono (Ioi_mem_nhds ht) fun τ (hτ : 1 < τ) ↦ ite_eq_right (not_lt.mpr hτ.le)
      have hfx : ∀ ξ, f ξ t = flatPDF 0 1 0 100 1 ξ t := fun ξ ↦ ite_eq_right (not_lt.mpr ht.le)
      simpa only [hev.differentiableAt_iff, hev.deriv_eq, hfx] using ⟨hdt, hd1, hd2, hd3, hpde⟩
    · simp only [f, ite_eq_right (lt_irrefl (1 : ℝ))]; exact hPDFb.2.2.1 x hx
    · simp only [f, ite_eq_right (not_lt.mpr ht.le)]; exact hPDFb.2.2.2 t ht
  have h0 := h R 100 1 f₀ F₀ f F (isAdmissibleGrowthVar_flat le_rfl (by norm_num))
    (isAdmissibleInitialPDF_logNormalPDFReal 0 hv₀_ne) hF₀ zero_lt_one hPDF
    (flatLogNormal_isIncomeCDFSolution 0 (Rstar := 0) (V := 100) (t₀ := 1) one_ne_zero)
    1 zero_le_one
  have hpos : 0 < f₀ 1 := logNormalPDFReal_pos 0 hv₀_ne zero_lt_one
  simp only [f, ite_eq_left zero_lt_one] at h0; linarith

/-- Concrete non-vacuity witness on `ℝ × (ℕ → C(unitInterval, ℝ))` with product measure
`(logNormalMeasure μ₀ (NNReal.mk (σ₀^2) _)).prod stdWienerInfinitePi` witnessing the admissible
inputs, filtered Brownian motion, positive agent-based SDE solution, evolving log-normal law,
and PDF/CDF PDE solutions simultaneously. -/
theorem flatGrowth_wiener_witness (μ₀ : ℝ) {σ₀ Rstar V : ℝ}
    (hσ₀ : 0 < σ₀) (hR : 0 ≤ Rstar) (hV : 0 ≤ V) (t₀ : ℝ≥0) :
    let v₀ : ℝ≥0 := NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)
    let P : Measure (ℝ × (ℕ → C(unitInterval, ℝ))) :=
      (logNormalMeasure μ₀ v₀).prod stdWienerInfinitePi
    Nontrivial (ℝ × (ℕ → C(unitInterval, ℝ))) ∧
      IsAdmissibleGrowthVar (fun _ ↦ Rstar) V ∧
      IsAdmissibleInitialPDF (fun x ↦ flatPDF μ₀ σ₀ Rstar V t₀ x t₀) ∧
      ∃ (ℱ : Filtration ℝ≥0 inferInstance) (W X : ℝ≥0 → (ℝ × (ℕ → C(unitInterval, ℝ))) → ℝ),
        IsFilteredPreBrownianReal ℱ W P ∧ HasLaw (X 0) (logNormalMeasure μ₀ v₀) P ∧
          IsAgentIncomeProcess (fun _ ↦ Rstar) V (flatCDF μ₀ σ₀ Rstar V t₀) t₀ ℱ W P X ∧
          (∀ u : ℝ≥0, HasLaw (X u) (flatLogNormalMeasure μ₀ σ₀ Rstar V t₀ ((t₀ : ℝ) + u)) P) ∧
          IsIncomePDFSolution (fun _ ↦ Rstar) V t₀ (logNormalPDFReal μ₀ v₀)
            (flatPDF μ₀ σ₀ Rstar V t₀) (flatCDF μ₀ σ₀ Rstar V t₀) ∧
          IsIncomeCDFSolution (fun _ ↦ Rstar) V t₀
            (fun x ↦ cdf (logNormalMeasure μ₀ v₀) x) (flatCDF μ₀ σ₀ Rstar V t₀) := by
  intro v₀ P
  let Ω₀ := ℝ × (ℕ → C(unitInterval, ℝ))
  let hm : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ_W := Filtration.natural gluedWienerProcess hm
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀) :=
    { seq := fun s ↦ MeasurableSpace.comap Prod.fst inferInstance ⊔ (ℱ_W s).comap Prod.snd
      mono' := fun s t hst ↦ sup_le_sup_left (MeasurableSpace.comap_mono (ℱ_W.mono hst)) _
      le' := fun s ↦ sup_le measurable_fst.comap_le
        ((MeasurableSpace.comap_mono (ℱ_W.le s)).trans measurable_snd.comap_le) }
  let W : ℝ≥0 → Ω₀ → ℝ := fun t ω ↦ gluedWienerProcess t ω.2
  let X₀ : Ω₀ → ℝ := fun ω ↦ if 0 < ω.1 then ω.1 else 1
  let X : ℝ≥0 → Ω₀ → ℝ := fun u ω ↦ X₀ ω * Real.exp
    ((infinitesimalMean (fun _ ↦ Rstar) 0 - infinitesimalVar V) * (u : ℝ) +
      √(2 * infinitesimalVar V) * W u ω)
  have hW_nat := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hW_adapt : Adapted ℱ W := fun t ↦ ((hW_nat.adapted t).comp
    (Measurable.of_comap_le le_rfl)).mono (le_sup_right : (ℱ_W t).comap Prod.snd ≤ ℱ t) le_rfl
  have hW_cont : ∀ ω, Continuous (fun t ↦ W t ω) := fun ω ↦ continuous_gluedWienerProcess ω.2
  have hW_0 : ∀ᵐ ω ∂P, W 0 ω = 0 := .of_forall fun ω ↦ gluedWienerProcess_zero ω.2
  have hmp : MeasurePreserving Prod.snd P stdWienerInfinitePi := MeasureTheory.measurePreserving_snd
  have hW_law : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → HasLaw (W t - W s) (gaussianReal 0 (t - s)) P :=
    fun s t hst ↦ (hasLaw_sub_gluedWienerProcess hst).comp
      ⟨measurable_snd.aemeasurable, hmp.map_eq⟩
  have hW_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (W t - W s) inferInstance) (ℱ s) P := by
    intro s t hst
    have hdiff_m := (measurable_gluedWienerProcess t).sub (measurable_gluedWienerProcess s)
    have hm_eq : MeasurableSpace.comap (W t - W s) inferInstance = MeasurableSpace.comap Prod.snd
        (MeasurableSpace.comap (gluedWienerProcess t - gluedWienerProcess s) inferInstance) := by
      rw [MeasurableSpace.comap_comp]; rfl
    have hindep1 : Indep ((ℱ_W s).comap Prod.snd)
        (MeasurableSpace.comap (W t - W s) inferInstance) P := by
      have hsub := hW_nat.indep_sub hst; rw [hm_eq, Indep_iff]; rw [Indep_iff] at hsub
      rintro A B ⟨A₀, hA₀, rfl⟩ ⟨B₀, hB₀, rfl⟩
      have hA₀' := ℱ_W.le s _ hA₀; have hB₀' := hdiff_m.comap_le _ hB₀
      rw [← Set.preimage_inter, hmp.measure_preimage (hA₀'.inter hB₀').nullMeasurableSet,
        hmp.measure_preimage hA₀'.nullMeasurableSet, hmp.measure_preimage hB₀'.nullMeasurableSet,
        mul_comm, ← hsub B₀ A₀ hB₀ hA₀, Set.inter_comm]
    have hindep2 : Indep (MeasurableSpace.comap Prod.fst inferInstance)
        ((ℱ_W s).comap Prod.snd ⊔ MeasurableSpace.comap (W t - W s) inferInstance) P := by
      have hprod : Indep (MeasurableSpace.comap Prod.fst inferInstance)
          (MeasurableSpace.comap Prod.snd inferInstance) P :=
        (IndepFun_iff_Indep Prod.fst Prod.snd P).mp (indepFun_prod measurable_id measurable_id)
      refine indep_of_indep_of_le_right hprod (sup_le (MeasurableSpace.comap_mono (ℱ_W.le s)) ?_)
      rw [hm_eq]; exact MeasurableSpace.comap_mono hdiff_m.comap_le
    have hsup := Indep.sup_left hindep1 hindep2
      ((MeasurableSpace.comap_mono (ℱ_W.le s)).trans measurable_snd.comap_le)
      measurable_fst.comap_le (hm_eq ▸ (MeasurableSpace.comap_mono hdiff_m.comap_le).trans
        measurable_snd.comap_le)
    rw [show ℱ s = (ℱ_W s).comap Prod.snd ⊔ MeasurableSpace.comap Prod.fst inferInstance from
      sup_comm _ _]; exact hsup.symm
  have hW := Adapted.isFilteredPreBrownianReal hW_adapt hW_0 hW_law hW_indep
  have hX₀_meas : Measurable[ℱ 0] X₀ :=
    ((Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_id measurable_const).comp (Measurable.of_comap_le le_rfl)).mono
      (le_sup_left : MeasurableSpace.comap Prod.fst inferInstance ≤ ℱ 0) le_rfl
  have hX₀_pos : ∀ ω, 0 < X₀ ω := fun ω ↦ by
    dsimp only [X₀]; split_ifs with h <;> [exact h; exact zero_lt_one]
  have hX₀_law : HasLaw X₀ (logNormalMeasure μ₀ v₀) P := by
    have hfst : HasLaw Prod.fst (logNormalMeasure μ₀ v₀) P :=
      ⟨measurable_fst.aemeasurable, MeasureTheory.measurePreserving_fst.map_eq⟩
    refine hfst.congr ?_
    filter_upwards [MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.ae
      (ae_pos_logNormalMeasure μ₀ v₀)] with ω hω
    simp only [X₀, hω, ↓reduceIte]
  have hX_sde := isAgentIncomeProcess_gbm hW (.of_forall hW_cont)
    (hW_adapt.stronglyAdapted.isStronglyPredictable_of_continuous hW_cont)
    hX₀_meas.stronglyMeasurable hX₀_pos Rstar V (flatCDF μ₀ σ₀ Rstar V t₀) t₀
  have hX_pos : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, 0 < X u ω :=
    .of_forall fun ω u ↦ mul_pos (hX₀_pos ω) (Real.exp_pos _)
  have hX_0_eq : X 0 = X₀ := by ext ω; simp [X, W, gluedWienerProcess_zero]
  have hX₀_law' : HasLaw (X 0) (logNormalMeasure μ₀ v₀) P := by rwa [hX_0_eq]
  refine ⟨inferInstance, isAdmissibleGrowthVar_flat hR hV,
    isAdmissibleInitialPDF_flatPDF μ₀ hσ₀.ne' Rstar V t₀, ℱ, W, X, hW, hX₀_law', hX_sde,
    fun u ↦ hasLaw_of_isAgentIncomeProcess_flat hX_sde hX_pos hX₀_law' u,
    flatLogNormal_isIncomePDFSolution μ₀ hσ₀.ne', flatLogNormal_isIncomeCDFSolution μ₀ hσ₀.ne'⟩

/-! ### Corollary `cor:lognormal-mmg`: Mean, Median, Gini Index, and Quantiles -/

/-- Closed-form mean income under the flat-`R(p)` log-normal distribution (`eq:X-lognormal-mmg`):
`E[X(t)] = exp(μ₀ + σ₀² / 2 + α * (t - t₀))`. -/
theorem flatLogNormal_mean (μ₀ σ₀ Rstar V : ℝ) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    ∫ x, x ∂flatLogNormalMeasure μ₀ σ₀ Rstar V t₀ t =
      Real.exp (μ₀ + σ₀ ^ 2 / 2 + infinitesimalMean (fun _ ↦ Rstar) 0 * (t - t₀)) := by
  rw [flatLogNormalMeasure_apply, integral_id_logNormalMeasure,
    coe_flatVarNN (infinitesimalVar_nonneg V) (sub_nonneg.mpr ht)]
  simp only [flatMu_apply, flatVar_apply]; congr 1; ring

/-- Closed-form median income under the flat-`R(p)` log-normal distribution
(`eq:X-lognormal-mmg`): `Med(X(t)) = exp(μ₀ + (α - β) * (t - t₀))`. -/
theorem flatLogNormal_median (μ₀ σ₀ Rstar V t₀ t : ℝ) :
    quantileOfMeasure (flatLogNormalMeasure μ₀ σ₀ Rstar V t₀) (1 / 2) t =
      Real.exp (μ₀ + (infinitesimalMean (fun _ ↦ Rstar) 0 - infinitesimalVar V) * (t - t₀)) := by
  rw [quantileOfMeasure_apply, flatLogNormalMeasure_apply, median_logNormalMeasure, flatMu_apply]

/-- Closed-form Gini index under the flat-`R(p)` log-normal distribution
(`eq:X-lognormal-mmg`): `G(X(t)) = 2 * Φ(√((1 / 2) * (σ₀² + 2 * β * (t - t₀)))) - 1`. -/
theorem flatLogNormal_gini (μ₀ σ₀ Rstar V : ℝ) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    giniIndex (flatLogNormalMeasure μ₀ σ₀ Rstar V t₀ t) =
      2 * cdf (gaussianReal 0 1)
        (√((1 / 2) * (σ₀ ^ 2 + 2 * infinitesimalVar V * (t - t₀)))) - 1 := by
  rw [flatLogNormalMeasure_apply, giniIndex_logNormalMeasure,
    coe_flatVarNN (infinitesimalVar_nonneg V) (sub_nonneg.mpr ht), flatVar_apply,
    div_eq_inv_mul, one_div]

/-- Defining property of the standard normal quantile `ζ_p = Φ⁻¹(p)` (`eq:Z-percentile`):
`cdf (gaussianReal 0 1) ζ_p = p` for `p ∈ (0, 1)`. -/
theorem standardNormalQuantile_cdf {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile p) = p := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hp.1 hp.2

/-- Closed-form `p`-quantile `Q_p(t) = exp(μ(t - t₀) + σ(t - t₀) * ζ_p)` under the flat-`R(p)`
log-normal distribution (`eq:lognormal-percentile`) for `p ∈ (0, 1)`. -/
theorem flatLogNormal_quantile (μ₀ σ₀ Rstar V : ℝ) {t₀ t p : ℝ}
    (ht : t₀ ≤ t) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    quantileOfMeasure (flatLogNormalMeasure μ₀ σ₀ Rstar V t₀) p t =
      Real.exp
        (flatMu μ₀ (infinitesimalMean (fun _ ↦ Rstar) 0) (infinitesimalVar V) (t - t₀) +
          √(flatVar σ₀ (infinitesimalVar V) (t - t₀)) * (gaussianReal 0 1).quantile p) := by
  rw [quantileOfMeasure_apply, flatLogNormalMeasure_apply, quantile_logNormalMeasure _ _ hp,
    quantile_gaussianReal_zero_one hp,
    coe_flatVarNN (infinitesimalVar_nonneg V) (sub_nonneg.mpr ht)]
  congr 2
  have hv_nonneg := flatVar_nonneg (σ₀ := σ₀) (infinitesimalVar_nonneg V) (sub_nonneg.mpr ht)
  rw [mul_comm (2 : ℝ) _, Real.sqrt_mul hv_nonneg 2, mul_assoc]

/-- The standard normal `0.5`-quantile vanishes (`ζ_{0.5} = 0`), recovering the median formula
from the general quantile formula (`cor:lognormal-mmg`). -/
theorem flatLogNormal_median_of_quantile (μ₀ σ₀ Rstar V : ℝ) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    (gaussianReal 0 1).quantile (1 / 2) = 0 ∧
      quantileOfMeasure (flatLogNormalMeasure μ₀ σ₀ Rstar V t₀) (1 / 2) t =
        Real.exp
          (flatMu μ₀ (infinitesimalMean (fun _ ↦ Rstar) 0) (infinitesimalVar V) (t - t₀)) := by
  have hζ : (gaussianReal 0 1).quantile (1 / 2) = 0 := by
    rw [quantile_gaussianReal_zero_one (by norm_num)]; norm_num [Real.erfInv_zero]
  refine ⟨hζ, ?_⟩
  rw [flatLogNormal_quantile μ₀ σ₀ Rstar V ht (by norm_num), hζ, mul_zero, add_zero]

/-! ### Corollary `cor:one-year-lognormal`: One-Year Growth Mean and Standard Deviation -/

private theorem hasLaw_oneYearGrowth_of_isAgentIncomeProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {Rstar V : ℝ} {F : ℝ → ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsAgentIncomeProcess (fun _ ↦ Rstar) V F 0 ℱ W P X)
    (hX_pos : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, 0 < X u ω) :
    HasLaw (fun ω ↦ X 1 ω / X 0 ω)
      (logNormalMeasure (infinitesimalMean (fun _ ↦ Rstar) 0 - infinitesimalVar V)
        (NNReal.mk (2 * infinitesimalVar V)
          (mul_nonneg two_pos.le (infinitesimalVar_nonneg V)))) P := by
  have hW := ((isAgentIncomeProcess_iff _ _ _ _ _ _ _ _).mp hX).isFilteredPreBrownian
  let α : ℝ := infinitesimalMean (fun _ ↦ Rstar) 0
  let β : ℝ := infinitesimalVar V
  have hβ : 0 ≤ β := infinitesimalVar_nonneg V
  let v₁ : ℝ≥0 := NNReal.mk (2 * β) (mul_nonneg two_pos.le hβ)
  have hW1 : HasLaw (W 1) (gaussianReal 0 1) P := hW.hasLaw_eval 1
  have hsW1 : HasLaw (fun ω ↦ √(2 * β) * W 1 ω) (gaussianReal 0 v₁) P := by
    have hmul := gaussianReal_const_mul hW1 √(2 * β)
    have hv_eq : NNReal.mk (√(2 * β) ^ 2) (sq_nonneg _) * (1 : ℝ≥0) = v₁ := by
      ext; rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, mul_one, NNReal.coe_mk,
        Real.sq_sqrt (by positivity)]
    rwa [mul_zero, hv_eq] at hmul
  have hshift := gaussianReal_add_const hsW1 (α - β)
  rw [zero_add] at hshift
  have hexp : HasLaw (fun ω ↦ Real.exp (α - β + √(2 * β) * W 1 ω))
      (logNormalMeasure (α - β) v₁) P := by
    have hcomp : HasLaw Real.exp (logNormalMeasure (α - β) v₁) (gaussianReal (α - β) v₁) :=
      ⟨Real.measurable_exp.aemeasurable, (logNormalMeasure_map_exp _ _).symm⟩
    exact (hcomp.comp hshift).congr (.of_forall fun ω ↦ by simp [add_comm])
  refine hexp.congr ?_
  filter_upwards [gbm_eq_indist_of_isAgentIncomeProcess hX hX_pos, hX_pos] with ω hω hpos
  have h1 := hω 1
  simp only [NNReal.coe_one, mul_one] at h1
  rw [h1, mul_div_cancel_left₀ _ (hpos 0).ne']

/-- Mean of the one-year income growth ratio `X(1) / X(0)` (`eq:one-year-lognormal`):
`E[X(1) / X(0)] = 1 + R_* / 100`. -/
theorem oneYearGrowth_mean {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {Rstar V : ℝ} {F : ℝ → ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsAgentIncomeProcess (fun _ ↦ Rstar) V F 0 ℱ W P X)
    (hX_pos : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, 0 < X u ω) (hR : -100 < Rstar) :
    ∫ ω, X 1 ω / X 0 ω ∂P = 1 + Rstar / 100 := by
  rw [(hasLaw_oneYearGrowth_of_isAgentIncomeProcess hX hX_pos).integral_eq,
    integral_id_logNormalMeasure, NNReal.coe_mk]
  rw [show infinitesimalMean (fun _ ↦ Rstar) 0 - infinitesimalVar V +
      2 * infinitesimalVar V / 2 = infinitesimalMean (fun _ ↦ Rstar) 0 by ring,
    exp_infinitesimalMean hR]

/-- Variance of the one-year income growth ratio `X(1) / X(0)` (`cor:one-year-lognormal`):
`Var(X(1) / X(0)) = (V / 100)² * (1 + R_* / 100)²`. -/
theorem oneYearGrowth_var {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {Rstar V : ℝ} {F : ℝ → ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsAgentIncomeProcess (fun _ ↦ Rstar) V F 0 ℱ W P X)
    (hX_pos : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, 0 < X u ω) (hR : -100 < Rstar) :
    Var[fun ω ↦ X 1 ω / X 0 ω; P] = (V / 100) ^ 2 * (1 + Rstar / 100) ^ 2 := by
  rw [(hasLaw_oneYearGrowth_of_isAgentIncomeProcess hX hX_pos).variance_eq,
    variance_id_logNormalMeasure, NNReal.coe_mk]
  rw [show 2 * (infinitesimalMean (fun _ ↦ Rstar) 0 - infinitesimalVar V) +
      2 * infinitesimalVar V = 2 * infinitesimalMean (fun _ ↦ Rstar) 0 by ring,
    exp_two_mul_infinitesimalVar V,
    show 2 * infinitesimalMean (fun _ ↦ Rstar) 0 =
      ((2 : ℕ) : ℝ) * infinitesimalMean (fun _ ↦ Rstar) 0 by push_cast; ring,
    Real.exp_nat_mul, exp_infinitesimalMean hR]
  ring

/-- Standard deviation of the one-year income growth ratio `X(1) / X(0)`
(`eq:one-year-lognormal`): `SD(X(1) / X(0)) = (V / 100) * (1 + R_* / 100)`. -/
theorem oneYearGrowth_sd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {Rstar V : ℝ} {F : ℝ → ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsAgentIncomeProcess (fun _ ↦ Rstar) V F 0 ℱ W P X)
    (hX_pos : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, 0 < X u ω) (hV : 0 ≤ V) (hR : -100 < Rstar) :
    √Var[fun ω ↦ X 1 ω / X 0 ω; P] = (V / 100) * (1 + Rstar / 100) := by
  rw [oneYearGrowth_var hX hX_pos hR, ← mul_pow, Real.sqrt_sq]
  exact mul_nonneg (by positivity) (by linarith)

/-! ### Proposition `prop:lognormal-gic`: Growth Incidence Curve under Flat `R(p)` -/

/-- Growth Incidence Curve at any time `t ≥ t₀` under flat `R(p) = R_*` and log-normal initial
condition (`prop:lognormal-gic`). -/
theorem flatLogNormal_gic_at (μ₀ : ℝ) {σ₀ Rstar V t₀ t p : ℝ}
    (hσ₀ : 0 < σ₀) (ht : t₀ ≤ t) (hR : -100 < Rstar) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let β := infinitesimalVar V
    let s := √(flatVar σ₀ β (t - t₀))
    let ζ := (gaussianReal 0 1).quantile p
    measureGIC (flatLogNormalMeasure μ₀ σ₀ Rstar V t₀) p t =
      Rstar + 100 * (1 + Rstar / 100) *
        (Real.exp ((√(1 + Real.log (1 + (V / 100) ^ 2) / s ^ 2) - 1) * s * ζ) /
          √(1 + (V / 100) ^ 2) - 1) := by
  intro β s ζ
  have hβ : 0 ≤ β := infinitesimalVar_nonneg V
  rw [measureGIC_apply, growthIncidenceCurve_apply,
    flatLogNormal_quantile μ₀ σ₀ Rstar V (by linarith : t₀ ≤ t + 1) hp,
    flatLogNormal_quantile μ₀ σ₀ Rstar V ht hp, ← Real.exp_sub]
  have hv_pos := flatVar_pos_of_ne_zero hσ₀.ne' hβ (sub_nonneg.mpr ht)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hv_pos
  have hs_sq : s ^ 2 = flatVar σ₀ β (t - t₀) := Real.sq_sqrt hv_pos.le
  have hdiff_mu : flatMu μ₀ (infinitesimalMean (fun _ ↦ Rstar) 0) β (t + 1 - t₀) -
      flatMu μ₀ (infinitesimalMean (fun _ ↦ Rstar) 0) β (t - t₀) =
      infinitesimalMean (fun _ ↦ Rstar) 0 - β := by simp only [flatMu_apply]; ring
  have hsqrt_next : √(flatVar σ₀ β (t + 1 - t₀)) =
      √(1 + Real.log (1 + (V / 100) ^ 2) / s ^ 2) * s := by
    have hvar_next : flatVar σ₀ β (t + 1 - t₀) = s ^ 2 + 2 * β := by
      rw [hs_sq]; simp only [flatVar_apply]; ring
    have hlog_eq : Real.log (1 + (V / 100) ^ 2) = 2 * β := by
      simp only [β, infinitesimalVar_apply]; ring
    rw [hvar_next, hlog_eq,
      show s ^ 2 + 2 * β = (1 + 2 * β / s ^ 2) * s ^ 2 by field_simp [hs_pos.ne'],
      Real.sqrt_mul (by positivity), Real.sqrt_sq hs_pos.le]
  have harg : flatMu μ₀ (infinitesimalMean (fun _ ↦ Rstar) 0) β (t + 1 - t₀) +
        √(flatVar σ₀ β (t + 1 - t₀)) * ζ -
      (flatMu μ₀ (infinitesimalMean (fun _ ↦ Rstar) 0) β (t - t₀) + s * ζ) =
      infinitesimalMean (fun _ ↦ Rstar) 0 + (-β) +
        (√(1 + Real.log (1 + (V / 100) ^ 2) / s ^ 2) - 1) * s * ζ := by
    calc _ = (flatMu μ₀ (infinitesimalMean (fun _ ↦ Rstar) 0) β (t + 1 - t₀) -
          flatMu μ₀ (infinitesimalMean (fun _ ↦ Rstar) 0) β (t - t₀)) +
        (√(flatVar σ₀ β (t + 1 - t₀)) - s) * ζ := by ring
      _ = _ := by rw [hdiff_mu, hsqrt_next]; ring
  have hexp_neg_beta : Real.exp (-β) = (√(1 + (V / 100) ^ 2))⁻¹ := by
    have h2 : Real.exp β ^ 2 = 1 + (V / 100) ^ 2 := by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * β = 2 * β by push_cast; ring,
        exp_two_mul_infinitesimalVar V]
    rw [Real.exp_neg, ← h2, Real.sqrt_sq (Real.exp_pos β).le]
  rw [harg, Real.exp_add, Real.exp_add, exp_infinitesimalMean hR, hexp_neg_beta, div_eq_mul_inv]
  ring

/-- Growth Incidence Curve at the initial time `t₀` under flat `R(p) = R_*` (`eq:gic-lognormal`).
-/
theorem flatLogNormal_gic (μ₀ : ℝ) {σ₀ Rstar V t₀ p : ℝ}
    (hσ₀ : 0 < σ₀) (hR : -100 < Rstar) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    measureGIC (flatLogNormalMeasure μ₀ σ₀ Rstar V t₀) p t₀ =
      Rstar + 100 * (1 + Rstar / 100) *
        (Real.exp
            ((√(1 + Real.log (1 + (V / 100) ^ 2) / σ₀ ^ 2) - 1) *
              σ₀ * (gaussianReal 0 1).quantile p) /
          √(1 + (V / 100) ^ 2) - 1) := by
  have h := flatLogNormal_gic_at (V := V) (t := t₀) μ₀ hσ₀ le_rfl hR hp
  have hs : √(flatVar σ₀ (infinitesimalVar V) (t₀ - t₀)) = σ₀ := by
    simp only [sub_self, flatVar_apply, mul_zero, add_zero, Real.sqrt_sq hσ₀.le]
  simpa only [hs] using h

/-! ### Theorem `prop:lognormal-mobility` and Corollary `cor:mobility-limits` -/

/-- Time factor `ρ(T) = 2 * β / (σ₀² + 2 * β * T)` appearing in `(P₁ → P₂)`-mobility. -/
def mobilityTimeFactor (σ₀ β T : ℝ) : ℝ := 2 * β / (σ₀ ^ 2 + 2 * β * T)

/-- Unapplied definitional equation for `mobilityTimeFactor`. -/
theorem mobilityTimeFactor_def :
    mobilityTimeFactor = fun (σ₀ β T : ℝ) ↦ 2 * β / (σ₀ ^ 2 + 2 * β * T) := (rfl)

/-- Applied characterization of `mobilityTimeFactor`. -/
@[simp, grind =]
theorem mobilityTimeFactor_apply (σ₀ β T : ℝ) :
    mobilityTimeFactor σ₀ β T = 2 * β / (σ₀ ^ 2 + 2 * β * T) := (rfl)

/-- The agent-based process starting from deterministic income `x > 0` at time `T₁` has
distribution `flatTransitionKernel Rstar V T₁ x T₂` at time `T₂ ≥ T₁`. -/
theorem hasLaw_gbm_shift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) {Rstar V x : ℝ} (hx : 0 < x)
    (T₁ : ℝ) (τ : ℝ≥0) :
    HasLaw (fun ω ↦ x * Real.exp
      ((infinitesimalMean (fun _ ↦ Rstar) 0 - infinitesimalVar V) * (τ : ℝ) +
        √(2 * infinitesimalVar V) * W τ ω))
      (flatTransitionKernel Rstar V T₁ x (T₁ + τ)) P := by
  let v₀ : ℝ≥0 := NNReal.mk (0 ^ 2) (sq_nonneg 0)
  have hX₀ : HasLaw (fun _ : Ω ↦ x) (logNormalMeasure (Real.log x) v₀) P := by
    have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
    refine ⟨measurable_const.aemeasurable, ?_⟩
    rw [show v₀ = 0 by ext; simp [v₀], logNormalMeasure_zero_var, Real.exp_log hx,
      Measure.map_const, measure_univ, one_smul]
  have h := hasLaw_gbm (Rstar := Rstar) (V := V) hW measurable_const hX₀ τ
  simpa only [flatTransitionKernel_apply, flatLogNormalMeasure_apply, add_sub_cancel_left] using h

private lemma logNormalMeasure_real_Ici_exp (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (thr : ℝ) :
    (logNormalMeasure m v).real (Set.Ici (Real.exp thr)) =
      1 - cdf (gaussianReal 0 1) ((thr - m) / √(v : ℝ)) := by
  have : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  have hpre : Real.exp ⁻¹' Set.Ici (Real.exp thr) = Set.Ici thr := by
    ext y; simp only [Set.mem_preimage, Set.mem_Ici, Real.exp_le_exp]
  rw [logNormalMeasure_map_exp, map_measureReal_apply Real.measurable_exp measurableSet_Ici,
    hpre, measureReal_congr Ioi_ae_eq_Ici.symm, Measure.measureReal_Ioi_eq_one_sub_cdf,
    cdf_gaussianReal_eq_cdf_zero_one m hv thr]

/-- Repaired `(P₁ → P₂)`-mobility formula (`prop:lognormal-mobility`): for `t₀ ≤ T₁ < T₂`,
`τ = T₂ - T₁ > 0`, `σ₀ ≠ 0 ∨ t₀ < T₁`, `V > 0`, and `P₁, P₂ ∈ (0, 100)`, the mobility equals
`1 - Φ((√(1 + ρ(T₁ - t₀) * τ) * ζ_{p₂} - ζ_{p₁}) / √(ρ(T₁ - t₀) * τ))`, using the shifted time
argument `T₁ - t₀` in `ρ`. -/
theorem flatLogNormal_mobility_eq (μ₀ : ℝ) {σ₀ Rstar V t₀ T₁ T₂ P₁ P₂ : ℝ}
    (hV : 0 < V) (ht₀T₁ : t₀ ≤ T₁) (hT₁T₂ : T₁ < T₂)
    (h_nondeg : σ₀ ≠ 0 ∨ t₀ < T₁) (hP₁ : P₁ / 100 ∈ Set.Ioo (0 : ℝ) 1)
    (hP₂ : P₂ / 100 ∈ Set.Ioo (0 : ℝ) 1) :
    let β := infinitesimalVar V
    let τ := T₂ - T₁
    let ρ := mobilityTimeFactor σ₀ β (T₁ - t₀)
    let ζ₁ := (gaussianReal 0 1).quantile (P₁ / 100)
    let ζ₂ := (gaussianReal 0 1).quantile (P₂ / 100)
    measureMobility (flatTransitionKernel Rstar V) (flatLogNormalMeasure μ₀ σ₀ Rstar V)
        t₀ T₁ T₂ P₁ P₂ =
      1 - cdf (gaussianReal 0 1) ((√(1 + ρ * τ) * ζ₂ - ζ₁) / √(ρ * τ)) := by
  intro β τ ρ ζ₁ ζ₂
  let α : ℝ := infinitesimalMean (fun _ ↦ Rstar) 0
  have hβ_pos : 0 < β := infinitesimalVar_pos_iff.mpr hV.ne'
  have hτ_pos : 0 < τ := sub_pos.mpr hT₁T₂
  have hv₁_pos : 0 < flatVar σ₀ β (T₁ - t₀) := by
    rcases h_nondeg with hσ | ht
    · exact flatVar_pos_of_ne_zero hσ hβ_pos.le (sub_nonneg.mpr ht₀T₁)
    · exact flatVar_pos_of_pos hβ_pos (sub_pos.mpr ht)
  have hv₂_pos : 0 < flatVar σ₀ β (T₂ - t₀) :=
    lt_of_lt_of_le hv₁_pos (by simp only [flatVar_apply]; nlinarith [hβ_pos, hT₁T₂])
  let v₁ := flatVar σ₀ β (T₁ - t₀)
  let v₂ := flatVar σ₀ β (T₂ - t₀)
  rw [measureMobility_apply, mobility_apply, flatLogNormal_quantile μ₀ σ₀ Rstar V ht₀T₁ hP₁,
    flatLogNormal_quantile μ₀ σ₀ Rstar V (ht₀T₁.trans hT₁T₂.le) hP₂,
    flatTransitionKernel_apply, flatLogNormalMeasure_apply, Real.log_exp]
  let m_step : ℝ := flatMu (flatMu μ₀ α β (T₁ - t₀) + √v₁ * ζ₁) α β (T₂ - T₁)
  let v_step : ℝ≥0 := flatVarNN 0 β (T₂ - T₁)
  have hv_step_ne : v_step ≠ 0 := flatVarNN_ne_zero_of_pos (flatVar_pos_of_pos hβ_pos hτ_pos)
  let thr : ℝ := flatMu μ₀ α β (T₂ - t₀) + √v₂ * ζ₂
  change (logNormalMeasure m_step v_step).real (Set.Ici (Real.exp thr)) = _
  rw [logNormalMeasure_real_Ici_exp m_step hv_step_ne thr, coe_flatVarNN hβ_pos.le hτ_pos.le]
  congr 2
  have hv_step_eq : flatVar 0 β (T₂ - T₁) = 2 * β * τ := by
    simp only [flatVar_apply, zero_pow two_ne_zero, zero_add]; rfl
  have hm_step_eq : m_step = flatMu μ₀ α β (T₂ - t₀) + √v₁ * ζ₁ := by
    simp only [m_step, flatMu_apply]; ring
  have hv₂_eq : v₂ = v₁ + 2 * β * τ := by simp only [v₂, v₁, flatVar_apply, τ]; ring
  have h1ρτ : √(1 + ρ * τ) = √v₂ / √v₁ := by
    rw [show ρ = 2 * β / v₁ from rfl,
      show 1 + 2 * β / v₁ * τ = v₂ / v₁ by rw [hv₂_eq, add_div, div_self hv₁_pos.ne']; ring,
      Real.sqrt_div hv₂_pos.le v₁]
  have hρτ : √(ρ * τ) = √(2 * β * τ) / √v₁ := by
    rw [show ρ = 2 * β / v₁ from rfl, show 2 * β / v₁ * τ = (2 * β * τ) / v₁ by ring,
      Real.sqrt_div (by positivity) v₁]
  rw [hv_step_eq, hm_step_eq, h1ρτ, hρτ]
  have hsqrt_v₁ : √v₁ ≠ 0 := (Real.sqrt_pos.mpr hv₁_pos).ne'
  have hsqrt_2βτ : √(2 * β * τ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsqrt_v₁, hsqrt_2βτ]; ring

/-- When `t₀ = 0`, `mobilityTimeFactor σ₀ β (T₁ - 0)` equals `mobilityTimeFactor σ₀ β T₁`. -/
theorem flatLogNormal_mobility_eq_zero_t0 (μ₀ : ℝ) {σ₀ Rstar V T₁ T₂ P₁ P₂ : ℝ}
    (hV : 0 < V) (ht₀T₁ : 0 ≤ T₁) (hT₁T₂ : T₁ < T₂)
    (h_nondeg : σ₀ ≠ 0 ∨ 0 < T₁) (hP₁ : P₁ / 100 ∈ Set.Ioo (0 : ℝ) 1)
    (hP₂ : P₂ / 100 ∈ Set.Ioo (0 : ℝ) 1) :
    let β := infinitesimalVar V
    let τ := T₂ - T₁
    let ρ := mobilityTimeFactor σ₀ β T₁
    let ζ₁ := (gaussianReal 0 1).quantile (P₁ / 100)
    let ζ₂ := (gaussianReal 0 1).quantile (P₂ / 100)
    measureMobility (flatTransitionKernel Rstar V) (flatLogNormalMeasure μ₀ σ₀ Rstar V)
        0 T₁ T₂ P₁ P₂ =
      1 - cdf (gaussianReal 0 1) ((√(1 + ρ * τ) * ζ₂ - ζ₁) / √(ρ * τ)) := by
  simpa only [sub_zero] using flatLogNormal_mobility_eq μ₀ hV ht₀T₁ hT₁T₂ h_nondeg hP₁ hP₂

/-- At the singular boundary `σ₀ = 0` and `T₁ = t₀` (Dirac initial distribution), mobility
collapses to `1 - P₂ / 100`. -/
theorem flatLogNormal_mobility_eq_of_sigma_zero_at_t0 (μ₀ Rstar : ℝ) {V t₀ T₂ P₁ P₂ : ℝ}
    (hV : 0 < V) (ht₀T₂ : t₀ < T₂) (hP₁ : P₁ / 100 ∈ Set.Ioo (0 : ℝ) 1)
    (hP₂ : P₂ / 100 ∈ Set.Ioo (0 : ℝ) 1) :
    measureMobility (flatTransitionKernel Rstar V) (flatLogNormalMeasure μ₀ 0 Rstar V)
        t₀ t₀ T₂ P₁ P₂ = 1 - P₂ / 100 := by
  let α : ℝ := infinitesimalMean (fun _ ↦ Rstar) 0
  let β : ℝ := infinitesimalVar V
  have hβ_pos : 0 < β := infinitesimalVar_pos_iff.mpr hV.ne'
  have hτ_pos : 0 < T₂ - t₀ := sub_pos.mpr ht₀T₂
  have hq₁ : quantileOfMeasure (flatLogNormalMeasure μ₀ 0 Rstar V t₀) (P₁ / 100) t₀ =
      Real.exp μ₀ := by
    have h := flatLogNormal_quantile μ₀ 0 Rstar V (t₀ := t₀) (t := t₀) le_rfl hP₁
    simpa only [sub_self, flatMu_apply, flatVar_apply, mul_zero, add_zero,
      zero_pow two_ne_zero, Real.sqrt_zero, zero_mul] using h
  have hq₂ : quantileOfMeasure (flatLogNormalMeasure μ₀ 0 Rstar V t₀) (P₂ / 100) T₂ =
      Real.exp (flatMu μ₀ α β (T₂ - t₀) + √(2 * β * (T₂ - t₀)) *
        (gaussianReal 0 1).quantile (P₂ / 100)) := by
    have h := flatLogNormal_quantile μ₀ 0 Rstar V (t₀ := t₀) (t := T₂) ht₀T₂.le hP₂
    simpa only [flatVar_apply, zero_pow two_ne_zero, zero_add] using h
  rw [measureMobility_apply, mobility_apply, hq₁, hq₂, flatTransitionKernel_apply,
    flatLogNormalMeasure_apply, Real.log_exp]
  let m : ℝ := flatMu μ₀ α β (T₂ - t₀)
  let v : ℝ≥0 := flatVarNN 0 β (T₂ - t₀)
  have hv_ne : v ≠ 0 := flatVarNN_ne_zero_of_pos (flatVar_pos_of_pos hβ_pos hτ_pos)
  let thr : ℝ := m + √(2 * β * (T₂ - t₀)) * (gaussianReal 0 1).quantile (P₂ / 100)
  change (logNormalMeasure m v).real (Set.Ici (Real.exp thr)) = _
  rw [logNormalMeasure_real_Ici_exp m hv_ne thr, coe_flatVarNN hβ_pos.le hτ_pos.le,
    show flatVar 0 β (T₂ - t₀) = 2 * β * (T₂ - t₀) by simp [flatVar_apply]]
  have harg : (thr - m) / √(2 * β * (T₂ - t₀)) = (gaussianReal 0 1).quantile (P₂ / 100) := by
    have hs : √(2 * β * (T₂ - t₀)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [thr]; field_simp [hs]; ring
  rw [harg, standardNormalQuantile_cdf hP₂]

/-- Counterexample (`prop:lognormal-mobility`, `income_ineq.tex:411, 415`): the unshifted
formula in `eq:lognormal-mobility` using `ρ(T₁) = 2β / (σ₀² + 2β T₁)` instead of `ρ(T₁ - t₀)`
is false for `t₀ > 0` (evaluated at `t₀ = 1, T₁ = 1, T₂ = 2, P₁ = 20, P₂ = 50, σ₀ = 1, V = 100`). -/
theorem flatLogNormal_mobility_t0_counterexample :
    ¬ ∀ (μ₀ σ₀ Rstar V t₀ T₁ τ P₁ P₂ : ℝ),
      0 < σ₀ → 0 ≤ Rstar → 0 < V → 0 ≤ t₀ → t₀ ≤ T₁ → 0 < τ → 0 < P₁ → P₁ < P₂ → P₂ < 100 →
        measureMobility (flatTransitionKernel Rstar V) (flatLogNormalMeasure μ₀ σ₀ Rstar V)
            t₀ T₁ (T₁ + τ) P₁ P₂ =
          1 - cdf (gaussianReal 0 1)
            ((√(1 + mobilityTimeFactor σ₀ (infinitesimalVar V) T₁ * τ) *
                (gaussianReal 0 1).quantile (P₂ / 100) -
              (gaussianReal 0 1).quantile (P₁ / 100)) /
              √(mobilityTimeFactor σ₀ (infinitesimalVar V) T₁ * τ)) := by
  intro h
  have hcex := h 0 1 0 100 1 1 1 20 50 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htrue := flatLogNormal_mobility_eq (μ₀ := 0) (σ₀ := 1) (Rstar := 0) (V := 100)
    (t₀ := 1) (T₁ := 1) (T₂ := 2) (P₁ := 20) (P₂ := 50)
    (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  rw [show (1 + 1 : ℝ) = 2 by norm_num, htrue] at hcex
  have hζ₂ : (gaussianReal 0 1).quantile (50 / 100) = 0 := by
    rw [show (50 / 100 : ℝ) = 1 / 2 by norm_num, quantile_gaussianReal_zero_one (by norm_num)]
    norm_num [Real.erfInv_zero]
  have hζ₁_neg : (gaussianReal 0 1).quantile (20 / 100) < 0 := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact (Measure.strictMonoOn_quantile_of_noAtoms (gaussianReal 0 1)
      (by norm_num : (20 / 100 : ℝ) ∈ Set.Ioo 0 1)
      (by norm_num : (50 / 100 : ℝ) ∈ Set.Ioo 0 1) (by norm_num)).trans_eq hζ₂
  let β := infinitesimalVar 100
  have hβ : 0 < β := infinitesimalVar_pos_iff.mpr (by norm_num)
  have hρ0 : mobilityTimeFactor 1 β (1 - 1) * 1 = 2 * β := by simp [mobilityTimeFactor_apply]
  have hρ1 : mobilityTimeFactor 1 β 1 * 1 = 2 * β / (1 + 2 * β) := by
    simp [mobilityTimeFactor_apply]
  have hρ_lt : mobilityTimeFactor 1 β 1 * 1 < mobilityTimeFactor 1 β (1 - 1) * 1 := by
    rw [hρ0, hρ1]; exact div_lt_self (by positivity) (by linarith)
  have hρ1_pos : 0 < mobilityTimeFactor 1 β 1 * 1 := by rw [hρ1]; positivity
  have harg_lt :
      ((√(1 + mobilityTimeFactor 1 β (1 - 1) * 1) * (gaussianReal 0 1).quantile (50 / 100) -
        (gaussianReal 0 1).quantile (20 / 100)) / √(mobilityTimeFactor 1 β (1 - 1) * 1)) <
      ((√(1 + mobilityTimeFactor 1 β 1 * 1) * (gaussianReal 0 1).quantile (50 / 100) -
        (gaussianReal 0 1).quantile (20 / 100)) / √(mobilityTimeFactor 1 β 1 * 1)) := by
    simp only [hζ₂, mul_zero, zero_sub]
    exact div_lt_div_of_pos_left (neg_pos.mpr hζ₁_neg) (Real.sqrt_pos.mpr hρ1_pos)
      (Real.sqrt_lt_sqrt hρ1_pos.le hρ_lt)
  have hcdf_lt := strictMono_cdf_gaussianReal 0 one_ne_zero harg_lt
  simp only [show (2 - 1 : ℝ) = 1 by norm_num] at hcex
  linarith

/-- Long-horizon mobility limit (`cor:mobility-limits`, first equation): for any fixed starting
time `T > t₀`, `lim_{τ → ∞} M(t₀, T, T + τ; P₁, P₂) = 1 - P₂ / 100`. -/
theorem flatLogNormal_mobility_tendsto_tau_atTop (μ₀ : ℝ) {σ₀ Rstar V t₀ T P₁ P₂ : ℝ}
    (hV : 0 < V) (ht₀T : t₀ < T)
    (hP₁ : P₁ / 100 ∈ Set.Ioo (0 : ℝ) 1) (hP₂ : P₂ / 100 ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun τ ↦ measureMobility (flatTransitionKernel Rstar V) (flatLogNormalMeasure μ₀ σ₀ Rstar V)
        t₀ T (T + τ) P₁ P₂)
      atTop (nhds (1 - P₂ / 100)) := by
  let β := infinitesimalVar V; let ρ := mobilityTimeFactor σ₀ β (T - t₀)
  let ζ₁ := (gaussianReal 0 1).quantile (P₁ / 100)
  let ζ₂ := (gaussianReal 0 1).quantile (P₂ / 100)
  have hβ : 0 < β := infinitesimalVar_pos_iff.mpr hV.ne'
  have hρ_pos : 0 < ρ := by
    have hv := flatVar_pos_of_pos (σ₀ := σ₀) hβ (sub_pos.mpr ht₀T)
    simp only [ρ, mobilityTimeFactor_apply]; exact div_pos (by positivity) hv
  have hev : (fun τ ↦ measureMobility (flatTransitionKernel Rstar V)
        (flatLogNormalMeasure μ₀ σ₀ Rstar V) t₀ T (T + τ) P₁ P₂) =ᶠ[atTop]
      fun τ ↦ 1 - cdf (gaussianReal 0 1) (√(1 / (ρ * τ) + 1) * ζ₂ - ζ₁ / √(ρ * τ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have hmob := flatLogNormal_mobility_eq (σ₀ := σ₀) (Rstar := Rstar) μ₀ hV ht₀T.le
      (lt_add_of_pos_right T hτ) (Or.inr ht₀T) hP₁ hP₂
    rw [hmob]; simp only [add_sub_cancel_left]; congr 2
    have hρτ : 0 < ρ * τ := mul_pos hρ_pos hτ
    have h1 : √(1 + ρ * τ) / √(ρ * τ) = √(1 / (ρ * τ) + 1) := by
      rw [← Real.sqrt_div (by positivity),
        show (1 + ρ * τ) / (ρ * τ) = 1 / (ρ * τ) + 1 by field_simp [hρτ.ne']]
    change (√(1 + ρ * τ) * ζ₂ - ζ₁) / √(ρ * τ) = _; rw [sub_div, mul_div_right_comm, h1]
  refine Tendsto.congr' hev.symm ?_
  have hρτ_top : Tendsto (fun τ : ℝ ↦ ρ * τ) atTop atTop := tendsto_id.const_mul_atTop hρ_pos
  have hsqrt_inv : Tendsto (fun τ : ℝ ↦ √(1 / (ρ * τ) + 1)) atTop (nhds 1) := by
    simpa only [zero_add, Real.sqrt_one] using
      (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hρτ_top).add_const 1).sqrt
  have hsqrt_top : Tendsto (fun τ : ℝ ↦ √(ρ * τ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ by
      obtain ⟨R, hR⟩ := tendsto_atTop_atTop.mp hρτ_top (max M 0 ^ 2)
      exact ⟨R, fun τ hτ ↦ (le_max_left M 0).trans
        ((Real.sqrt_sq (le_max_right M 0)) ▸ Real.sqrt_le_sqrt (hR τ hτ))⟩
  have harg : Tendsto (fun τ : ℝ ↦ √(1 / (ρ * τ) + 1) * ζ₂ - ζ₁ / √(ρ * τ)) atTop (nhds ζ₂) := by
    simpa only [one_mul, sub_zero] using
      (hsqrt_inv.mul_const ζ₂).sub ((tendsto_const_nhds (x := ζ₁)).div_atTop hsqrt_top)
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [← standardNormalQuantile_cdf hP₂]
  exact (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)).continuousAt.tendsto.comp harg)

/-- Late-start mobility limit (`cor:mobility-limits`, second equation): for any fixed horizon
`τ > 0` and `0 < P₁ < P₂ < 100`, `lim_{T → ∞} M(t₀, T, T + τ; P₁, P₂) = 0`. -/
theorem flatLogNormal_mobility_tendsto_T_atTop (μ₀ : ℝ) {σ₀ Rstar V t₀ τ P₁ P₂ : ℝ}
    (hV : 0 < V) (hτ : 0 < τ) (hP₁0 : 0 < P₁) (hP₁₂ : P₁ < P₂) (hP₂1 : P₂ < 100) :
    Tendsto
      (fun T ↦ measureMobility (flatTransitionKernel Rstar V) (flatLogNormalMeasure μ₀ σ₀ Rstar V)
        t₀ T (T + τ) P₁ P₂)
      atTop (nhds 0) := by
  let β := infinitesimalVar V
  let ζ₁ := (gaussianReal 0 1).quantile (P₁ / 100)
  let ζ₂ := (gaussianReal 0 1).quantile (P₂ / 100)
  have hβ : 0 < β := infinitesimalVar_pos_iff.mpr hV.ne'
  have hP₁ : P₁ / 100 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hP₂ : P₂ / 100 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hev : (fun T ↦ measureMobility (flatTransitionKernel Rstar V)
        (flatLogNormalMeasure μ₀ σ₀ Rstar V) t₀ T (T + τ) P₁ P₂) =ᶠ[atTop]
      fun T ↦ 1 - cdf (gaussianReal 0 1)
        ((√(1 + mobilityTimeFactor σ₀ β (T - t₀) * τ) * ζ₂ - ζ₁) /
          √(mobilityTimeFactor σ₀ β (T - t₀) * τ)) := by
    filter_upwards [eventually_gt_atTop t₀] with T hT
    simpa only [add_sub_cancel_left] using flatLogNormal_mobility_eq (σ₀ := σ₀) (Rstar := Rstar)
      μ₀ hV hT.le (lt_add_of_pos_right T hτ) (Or.inr hT) hP₁ hP₂
  refine Tendsto.congr' hev.symm ?_
  have hdenom_top : Tendsto (fun T : ℝ ↦ σ₀ ^ 2 + 2 * β * (T - t₀)) atTop atTop := by
    have hsub : Tendsto (fun T : ℝ ↦ T - t₀) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
    exact tendsto_const_nhds.add_atTop (hsub.const_mul_atTop (by positivity))
  have hρ_zero : Tendsto (fun T : ℝ ↦ mobilityTimeFactor σ₀ β (T - t₀) * τ) atTop (nhds 0) := by
    have h := ((tendsto_const_nhds (x := 2 * β)).div_atTop hdenom_top).mul_const τ
    rw [zero_mul] at h; simpa only [mobilityTimeFactor_apply] using h
  have hnum_lim : Tendsto (fun T : ℝ ↦ √(1 + mobilityTimeFactor σ₀ β (T - t₀) * τ) * ζ₂ - ζ₁)
      atTop (nhds (ζ₂ - ζ₁)) := by
    simpa only [add_zero, Real.sqrt_one, one_mul] using
      (((tendsto_const_nhds (x := (1 : ℝ))).add hρ_zero).sqrt.mul_const ζ₂).sub_const ζ₁
  have hζ_pos : 0 < ζ₂ - ζ₁ := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact sub_pos.mpr
      (Measure.strictMonoOn_quantile_of_noAtoms (gaussianReal 0 1) hP₁ hP₂ (by linarith))
  have hinv_top :
      Tendsto (fun T : ℝ ↦ (√(mobilityTimeFactor σ₀ β (T - t₀) * τ))⁻¹) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun M ↦ eventually_atTop.mp ?_
    have hpos : ∀ᶠ T in atTop, 0 < mobilityTimeFactor σ₀ β (T - t₀) * τ :=
      Eventually.mono (eventually_gt_atTop t₀) fun T hT ↦ by
        have hv : 0 < σ₀ ^ 2 + 2 * β * (T - t₀) := by positivity
        simp only [mobilityTimeFactor_apply]; positivity
    filter_upwards [hpos, hρ_zero.eventually (gt_mem_nhds (by positivity :
      (0 : ℝ) < (max M 1)⁻¹ ^ 2))] with T hTp hTs
    have hle1 : √(mobilityTimeFactor σ₀ β (T - t₀) * τ) < (max M 1)⁻¹ :=
      (Real.sqrt_lt_sqrt hTp.le hTs).trans_eq (Real.sqrt_sq (by positivity))
    exact (le_max_left M 1).trans ((le_inv_comm₀ (zero_lt_one.trans_le (le_max_right M 1))
      (Real.sqrt_pos.mpr hTp)).mpr hle1.le)
  have harg_top : Tendsto (fun T : ℝ ↦ (√(1 + mobilityTimeFactor σ₀ β (T - t₀) * τ) * ζ₂ - ζ₁) /
      √(mobilityTimeFactor σ₀ β (T - t₀) * τ)) atTop atTop := by
    simp only [div_eq_mul_inv]; exact hnum_lim.pos_mul_atTop hζ_pos hinv_top
  simpa only [sub_self, Function.comp_apply] using (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_cdf_atTop (gaussianReal 0 1)).comp harg_top)

end Papers.arxiv_2503_17375
