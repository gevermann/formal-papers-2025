module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadezhda Gribkova, Mengqi Wang, Ričardas
   Zitikis, "Fundamentals of non-parametric statistical inference for integrated quantiles",
   arXiv:2501.17722, https://arxiv.org/abs/2501.17722, DOI:
   https://doi.org/10.1016/j.risk.2025.100026. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17722.SrsInference

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Risk and Economic Inequality Curves: TVaR, Lorenz and Gini Inference, and Pareto Illustrations

Upside tail-value-at-risk, downside tail-value-at-risk, Lorenz curves, and Gini curves under simple
random sampling, together with ratio linearization expansions, central limit theorems, closed-form
Type I Pareto ($\mathrm{Pareto}(1, 3)$) curves, and a joint intended-domain non-vacuity witness.

## Main declarations

* `Papers.«arxiv-2501.17722».upsideTVaR`, `Papers.«arxiv-2501.17722».downsideTVaR`,
  `Papers.«arxiv-2501.17722».lorenzCurve`, `Papers.«arxiv-2501.17722».giniCurve`,
  `Papers.«arxiv-2501.17722».giniCurve_eq_one_sub_lorenzCurve`,
  `Papers.«arxiv-2501.17722».lorenzInfluenceRV`, `Papers.«arxiv-2501.17722».giniInfluenceRV`:
  four risk and inequality functionals, Gini–Lorenz decomposition, and centered influence variables.
* `Papers.«arxiv-2501.17722».tendstoInMeasure_upsideTVaR_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».integral_upsideTVaR_srsEmpiricalCdf_le`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_upsideTVaR_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».tendstoInMeasure_downsideTVaR_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».le_integral_downsideTVaR_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_downsideTVaR_srsEmpiricalCdf`: consistency,
  finite-sample bias sign bounds, and asymptotic normality for upside and downside TVaR.
* `Papers.«arxiv-2501.17722».tendstoInMeasure_lorenzCurve_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».tendstoInMeasure_giniCurve_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».ratio_sub_eq_linear_add_rem`,
  `Papers.«arxiv-2501.17722».sqrt_mul_lorenzCurve_srsEmpiricalCdf_sub_tendstoInMeasure`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_lorenzCurve_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».sqrt_mul_giniCurve_srsEmpiricalCdf_sub_tendstoInMeasure`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_giniCurve_srsEmpiricalCdf`: consistency, exact
  ratio decomposition, $\sqrt{n}$ influence expansions, and central limit theorems for Lorenz and
  Gini curves.
* `Papers.«arxiv-2501.17722».genInvCdf_pareto_one_three`,
  `Papers.«arxiv-2501.17722».upsideTVaR_pareto_one_three`,
  `Papers.«arxiv-2501.17722».downsideTVaR_pareto_one_three`,
  `Papers.«arxiv-2501.17722».lorenzCurve_pareto_one_three`,
  `Papers.«arxiv-2501.17722».giniCurve_pareto_one_three`,
  `Papers.«arxiv-2501.17722».exists_pareto_one_three_joint_srs_witness`: Type I Pareto
  ($x_0 = 1$, $\alpha = 3$) closed-form curves and joint probability-space non-vacuity witness.

## Source correspondence

Formalizes Nadezhda Gribkova, Mengqi Wang, and Ričardas Zitikis, *Fundamentals of non-parametric
statistical inference for integrated quantiles*, `arXiv:2501.17722v3`
(`IntegratedQ-21.tex`):
* `\eqref{ill-ATVaR-0}`, `\eqref{ill-FTVaR-0}`, `\eqref{ill-Lorenz-0}`, `\eqref{ill-Gini-0}`,
  `\eqref{ill-mean-0}`: `upsideTVaR`, `downsideTVaR`, `lorenzCurve`, `giniCurve`,
  `giniCurve_eq_one_sub_lorenzCurve`.
* `\label{illustration-1}`, `\eqref{ill-ATVaR-1}`, `\eqref{ill-ATVaR-2}`, `\eqref{ill-ATVaR-3}`,
  `\eqref{ill-ATVaR-4}`: `tendstoInMeasure_upsideTVaR_srsEmpiricalCdf`,
  `integral_upsideTVaR_srsEmpiricalCdf_le`, `eventually_integral_upsideTVaR_srsEmpiricalCdf_le`,
  `integral_upsideTVaR_srsEmpiricalCdf_le_of_isMomentCdf_one`,
  `variance_upsideTVaR_eq_double_integral`, `tendstoInDistribution_upsideTVaR_srsEmpiricalCdf`,
  `upsideTVaR_pareto_one_three`.
* `\label{illustration-2}`, `\eqref{ill-FTVaR-1}`, `\eqref{ill-FTVaR-2}`, `\eqref{ill-FTVaR-3}`,
  `\eqref{ill-FTVaR-4}`: `tendstoInMeasure_downsideTVaR_srsEmpiricalCdf`,
  `le_integral_downsideTVaR_srsEmpiricalCdf`, `eventually_le_integral_downsideTVaR_srsEmpiricalCdf`,
  `le_integral_downsideTVaR_srsEmpiricalCdf_of_isMomentCdf_one`,
  `variance_downsideTVaR_eq_double_integral`, `tendstoInDistribution_downsideTVaR_srsEmpiricalCdf`,
  `downsideTVaR_pareto_one_three`.
* `\label{illustration-3}`, `\eqref{ill-LC-1}`, `\eqref{ill-LC-3}`, `\eqref{ill-LC-4}`,
  `\label{LC-clt}`, `\eqref{eq-LC-1a}`, `\eqref{eq-LC-2}`: `lorenzInfluenceRV`,
  `lorenzInfluenceRV_eq_setIntegral`, `tendstoInMeasure_lorenzCurve_srsEmpiricalCdf`,
  `ratio_sub_eq_linear_add_rem`, `sqrt_mul_lorenzCurve_srsEmpiricalCdf_sub_tendstoInMeasure`,
  `tendstoInDistribution_lorenzCurve_srsEmpiricalCdf`, `lorenzCurve_pareto_one_three`.
* `\label{illustration-4}`, `\eqref{ill-GC-1}`, `\eqref{ill-GC-3}`, `\eqref{ill-GC-4a}`,
  `\label{GC-clt}`: `giniInfluenceRV`, `giniInfluenceRV_eq_setIntegral`,
  `tendstoInMeasure_giniCurve_srsEmpiricalCdf`,
  `sqrt_mul_giniCurve_srsEmpiricalCdf_sub_tendstoInMeasure`,
  `tendstoInDistribution_giniCurve_srsEmpiricalCdf`, `giniCurve_pareto_one_three`.
-/

public section

namespace Papers.arxiv_2501_17722

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Definitions, Gini–Lorenz decomposition, and centered influence random variables -/

section DefinitionsAndInfluence

/-- Upside tail-value-at-risk $(1 - p)^{-1} \int_p^1 F^{-1}(u)\,\mathrm{d}u$. -/
noncomputable def upsideTVaR (F : ℝ → ℝ) (p : ℝ) : ℝ := (1 - p)⁻¹ * upperLayerInt F p

theorem upsideTVaR_def (F : ℝ → ℝ) : upsideTVaR F = fun p ↦ (1 - p)⁻¹ * upperLayerInt F p := (rfl)

@[simp, grind =]
theorem upsideTVaR_apply (F : ℝ → ℝ) (p : ℝ) : upsideTVaR F p = (1 - p)⁻¹ * upperLayerInt F p :=
  (rfl)

/-- Downside tail-value-at-risk $p^{-1} \int_0^p F^{-1}(u)\,\mathrm{d}u$. -/
noncomputable def downsideTVaR (F : ℝ → ℝ) (p : ℝ) : ℝ := p⁻¹ * lowerLayerInt F p

theorem downsideTVaR_def (F : ℝ → ℝ) : downsideTVaR F = fun p ↦ p⁻¹ * lowerLayerInt F p := (rfl)

@[simp, grind =]
theorem downsideTVaR_apply (F : ℝ → ℝ) (p : ℝ) : downsideTVaR F p = p⁻¹ * lowerLayerInt F p := (rfl)

/-- Lorenz curve $\mu^{-1} \int_0^p F^{-1}(u)\,\mathrm{d}u$ where $\mu = \mathrm{cdfMean}(F)$. -/
noncomputable def lorenzCurve (F : ℝ → ℝ) (p : ℝ) : ℝ := (cdfMean F)⁻¹ * lowerLayerInt F p

theorem lorenzCurve_def (F : ℝ → ℝ) :
    lorenzCurve F = fun p ↦ (cdfMean F)⁻¹ * lowerLayerInt F p := (rfl)

@[simp, grind =]
theorem lorenzCurve_apply (F : ℝ → ℝ) (p : ℝ) :
    lorenzCurve F p = (cdfMean F)⁻¹ * lowerLayerInt F p := (rfl)

/-- Gini curve $\mu^{-1} \left(\int_{1-p}^1 F^{-1}(u)\,\mathrm{d}u -
\int_0^p F^{-1}(u)\,\mathrm{d}u\right)$ where $\mu = \mathrm{cdfMean}(F)$. -/
noncomputable def giniCurve (F : ℝ → ℝ) (p : ℝ) : ℝ :=
  (cdfMean F)⁻¹ * (upperLayerInt F (1 - p) - lowerLayerInt F p)

theorem giniCurve_def (F : ℝ → ℝ) :
    giniCurve F = fun p ↦ (cdfMean F)⁻¹ * (upperLayerInt F (1 - p) - lowerLayerInt F p) := (rfl)

@[simp, grind =]
theorem giniCurve_apply (F : ℝ → ℝ) (p : ℝ) :
    giniCurve F p = (cdfMean F)⁻¹ * (upperLayerInt F (1 - p) - lowerLayerInt F p) := (rfl)

/-- Decomposition `giniCurve F p = 1 - lorenzCurve F (1 - p) - lorenzCurve F p` when
`IsNonzeroMeanMomentCdf 1 F` and `p ∈ Set.Ioo 0 1`. -/
theorem giniCurve_eq_one_sub_lorenzCurve {F : ℝ → ℝ} (hF : IsNonzeroMeanMomentCdf 1 F)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    giniCurve F p = 1 - lorenzCurve F (1 - p) - lorenzCurve F p := by
  have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  have hpart := lowerLayerInt_add_upperLayerInt_eq_cdfMean hF.isMomentCdf h1p
  have hμ := hF.cdfMean_ne_zero
  rw [giniCurve_apply, lorenzCurve_apply, lorenzCurve_apply,
    show upperLayerInt F (1 - p) = cdfMean F - lowerLayerInt F (1 - p) by linarith]
  field_simp [hμ]

/-- Centered Lorenz influence function $Y_{\mathrm{LC}}(p)$ evaluated at an observation $x$. -/
noncomputable def lorenzInfluenceRV (F : ℝ → ℝ) (p x : ℝ) : ℝ :=
  (cdfMean F)⁻¹ * (lowerExcessRV F p x - ∫ t in Set.Iic (genInvCdf F p), F t) +
    (lorenzCurve F p / cdfMean F) * (x - cdfMean F)

theorem lorenzInfluenceRV_def (F : ℝ → ℝ) (p : ℝ) :
    lorenzInfluenceRV F p = fun x ↦
      (cdfMean F)⁻¹ * (lowerExcessRV F p x - ∫ t in Set.Iic (genInvCdf F p), F t) +
        (lorenzCurve F p / cdfMean F) * (x - cdfMean F) := (rfl)

@[simp, grind =]
theorem lorenzInfluenceRV_apply (F : ℝ → ℝ) (p x : ℝ) :
    lorenzInfluenceRV F p x =
      (cdfMean F)⁻¹ * (lowerExcessRV F p x - ∫ t in Set.Iic (genInvCdf F p), F t) +
        (lorenzCurve F p / cdfMean F) * (x - cdfMean F) := (rfl)

/-- Centered Gini influence function $Y_{\mathrm{GC}}(p) = Y_{\mathrm{LC}}(1 - p) +
Y_{\mathrm{LC}}(p)$ evaluated at an observation $x$. -/
noncomputable def giniInfluenceRV (F : ℝ → ℝ) (p x : ℝ) : ℝ :=
  lorenzInfluenceRV F (1 - p) x + lorenzInfluenceRV F p x

theorem giniInfluenceRV_def (F : ℝ → ℝ) (p : ℝ) :
    giniInfluenceRV F p = fun x ↦ lorenzInfluenceRV F (1 - p) x + lorenzInfluenceRV F p x := (rfl)

@[simp, grind =]
theorem giniInfluenceRV_apply (F : ℝ → ℝ) (p x : ℝ) :
    giniInfluenceRV F p x = lorenzInfluenceRV F (1 - p) x + lorenzInfluenceRV F p x := (rfl)

/-- `lorenzInfluenceRV F p` is Borel-measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_lorenzInfluenceRV (F : ℝ → ℝ) (p : ℝ) : Measurable (lorenzInfluenceRV F p) := by
  rw [lorenzInfluenceRV_def]; fun_prop

/-- `giniInfluenceRV F p` is Borel-measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_giniInfluenceRV (F : ℝ → ℝ) (p : ℝ) : Measurable (giniInfluenceRV F p) := by
  rw [giniInfluenceRV_def]; fun_prop

private lemma integrableOn_indicator_Iic_self (q x : ℝ) :
    IntegrableOn (fun t ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) x) (Set.Iic q) := by
  have hfun : (fun t : ℝ ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) x) =
      (Set.Ici x).indicator (fun _ ↦ (1 : ℝ)) := by ext t; simp [Set.indicator_apply]
  rw [hfun, IntegrableOn, integrable_indicator_iff measurableSet_Ici, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ici, Set.Ici_inter_Iic]
  exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

/-- Indicator-integral representation of `lorenzInfluenceRV` over `(-∞, genInvCdf F p]`. -/
theorem lorenzInfluenceRV_eq_setIntegral {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (x : ℝ) :
    lorenzInfluenceRV F p x =
      (cdfMean F)⁻¹ * (∫ t in Set.Iic (genInvCdf F p),
          ((Set.Iic t).indicator (1 : ℝ → ℝ) x - F t)) +
        (lorenzCurve F p / cdfMean F) * (x - cdfMean F) := by
  rw [lorenzInfluenceRV_apply, lowerExcessRV_eq_setIntegral_indicator F p x,
    ← integral_sub (integrableOn_indicator_Iic_self (genInvCdf F p) x) (hF.integrableOn_Iic hp)]

/-- Indicator-integral representation of `giniInfluenceRV` with coefficient
`(1 - giniCurve F p) / cdfMean F` when `IsNonzeroMeanMomentCdf 1 F` and `p ∈ Set.Ioo 0 1`. -/
theorem giniInfluenceRV_eq_setIntegral {F : ℝ → ℝ} (hF : IsNonzeroMeanMomentCdf 1 F)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (x : ℝ) :
    giniInfluenceRV F p x =
      (cdfMean F)⁻¹ * (∫ t in Set.Iic (genInvCdf F (1 - p)),
          ((Set.Iic t).indicator (1 : ℝ → ℝ) x - F t)) +
        (cdfMean F)⁻¹ * (∫ t in Set.Iic (genInvCdf F p),
          ((Set.Iic t).indicator (1 : ℝ → ℝ) x - F t)) +
        ((1 - giniCurve F p) / cdfMean F) * (x - cdfMean F) := by
  have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  rw [giniInfluenceRV_apply, lorenzInfluenceRV_eq_setIntegral hF.lower h1p x,
    lorenzInfluenceRV_eq_setIntegral hF.lower hp x, giniCurve_eq_one_sub_lorenzCurve hF hp]
  ring

section InfluenceMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma integrable_and_mean_of_moment_one {F : ℝ → ℝ} (hF : IsMomentCdf 1 F) {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) :
    Integrable X P ∧ ∫ ω, X ω ∂P = cdfMean F := by
  have hmap := map_eq_stieltjesMeasure_of_cdf_eq hF.isCdf hX hFX
  have hi := (isMomentCdf_one_iff_integrable_id hF.isCdf).mp hF
  rw [← hmap] at hi
  refine ⟨(integrable_map_measure aestronglyMeasurable_id hX).mp hi, ?_⟩
  rw [cdfMean_eq_integral_stieltjes hF.isCdf, ← hmap]
  exact (integral_map hX aestronglyMeasurable_id).symm

private lemma memLp_two_of_moment_two {F : ℝ → ℝ} (hF : IsMomentCdf 2 F) {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) :
    MemLp X 2 P := by
  have hmap := map_eq_stieltjesMeasure_of_cdf_eq hF.isCdf hX hFX
  have hi : Integrable (fun x : ℝ ↦ x ^ 2) hF.isCdf.toStieltjesFunction.measure := by
    simpa only [Real.rpow_two, sq_abs] using
      (isMomentCdf_iff_integrable_abs_rpow zero_lt_two hF.isCdf).mp hF
  rw [← hmap] at hi
  exact (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr
    ((integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable hX).mp hi)

/-- `lorenzInfluenceRV F p (X ω)` is integrable when `IsMomentCdf 1 F` and `p ∈ Set.Ioo 0 1`. -/
theorem integrable_lorenzInfluenceRV {F : ℝ → ℝ} (hF : IsMomentCdf 1 F) {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    Integrable (fun ω ↦ lorenzInfluenceRV F p (X ω)) P :=
  (((hF.lower.integrable_lowerExcessRV hX hFX hp).sub (integrable_const _)).const_mul _).add
    (((integrable_and_mean_of_moment_one hF hX hFX).1.sub (integrable_const _)).const_mul _)

/-- `lorenzInfluenceRV F p (X ω)` has mean zero when `IsMomentCdf 1 F` and `p ∈ Set.Ioo 0 1`. -/
theorem integral_lorenzInfluenceRV_eq_zero {F : ℝ → ℝ} (hF : IsMomentCdf 1 F) {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    ∫ ω, lorenzInfluenceRV F p (X ω) ∂P = 0 := by
  obtain ⟨hX_int, hX_mean⟩ := integrable_and_mean_of_moment_one hF hX hFX
  have hL_int := hF.lower.integrable_lowerExcessRV hX hFX hp
  have hL_mean := hF.lower.integral_lowerExcessRV_eq_setIntegral hX hFX hp
  have hi1 : Integrable (fun ω ↦
      (cdfMean F)⁻¹ * (lowerExcessRV F p (X ω) - ∫ t in Set.Iic (genInvCdf F p), F t)) P :=
    (hL_int.sub (integrable_const _)).const_mul _
  have hi2 : Integrable (fun ω ↦ lorenzCurve F p / cdfMean F * (X ω - cdfMean F)) P :=
    (hX_int.sub (integrable_const _)).const_mul _
  simp_rw [lorenzInfluenceRV_apply]
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_sub hL_int (integrable_const _), integral_sub hX_int (integrable_const _),
    integral_const, integral_const, probReal_univ, one_smul, one_smul, hL_mean, hX_mean]
  ring

/-- `giniInfluenceRV F p (X ω)` has mean zero when `IsMomentCdf 1 F` and `p ∈ Set.Ioo 0 1`. -/
theorem integral_giniInfluenceRV_eq_zero {F : ℝ → ℝ} (hF : IsMomentCdf 1 F) {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    ∫ ω, giniInfluenceRV F p (X ω) ∂P = 0 := by
  have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  simp_rw [giniInfluenceRV_apply]
  rw [integral_add (integrable_lorenzInfluenceRV hF hX hFX h1p)
      (integrable_lorenzInfluenceRV hF hX hFX hp),
    integral_lorenzInfluenceRV_eq_zero hF hX hFX h1p,
    integral_lorenzInfluenceRV_eq_zero hF hX hFX hp, add_zero]

/-- `lorenzInfluenceRV F p (X ω)` belongs to `L²(P)` when `IsMomentCdf 2 F`. -/
theorem memLp_two_lorenzInfluenceRV {F : ℝ → ℝ} (hF : IsMomentCdf 2 F) {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) (p : ℝ) :
    MemLp (fun ω ↦ lorenzInfluenceRV F p (X ω)) 2 P :=
  (((hF.lower.memLp_two_lowerExcessRV hX hFX).sub (memLp_const _)).const_mul _).add
    (((memLp_two_of_moment_two hF hX hFX).sub (memLp_const _)).const_mul _)

/-- `giniInfluenceRV F p (X ω)` belongs to `L²(P)` when `IsMomentCdf 2 F`. -/
theorem memLp_two_giniInfluenceRV {F : ℝ → ℝ} (hF : IsMomentCdf 2 F) {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) (p : ℝ) :
    MemLp (fun ω ↦ giniInfluenceRV F p (X ω)) 2 P :=
  (memLp_two_lorenzInfluenceRV hF hX hFX (1 - p)).add (memLp_two_lorenzInfluenceRV hF hX hFX p)

/-- Variance of `lorenzInfluenceRV F p (X ω)` equals its raw second moment when `IsMomentCdf 2 F`
and `p ∈ Set.Ioo 0 1`. -/
theorem variance_lorenzInfluenceRV_eq_integral_sq {F : ℝ → ℝ} (hF : IsMomentCdf 2 F) {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    Var[fun ω ↦ lorenzInfluenceRV F p (X ω); P] = ∫ ω, (lorenzInfluenceRV F p (X ω)) ^ 2 ∂P :=
  variance_of_integral_eq_zero ((measurable_lorenzInfluenceRV F p).comp_aemeasurable hX)
    (integral_lorenzInfluenceRV_eq_zero hF.to_one hX hFX hp)

/-- Variance of `giniInfluenceRV F p (X ω)` equals its raw second moment when `IsMomentCdf 2 F`
and `p ∈ Set.Ioo 0 1`. -/
theorem variance_giniInfluenceRV_eq_integral_sq {F : ℝ → ℝ} (hF : IsMomentCdf 2 F) {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    Var[fun ω ↦ giniInfluenceRV F p (X ω); P] = ∫ ω, (giniInfluenceRV F p (X ω)) ^ 2 ∂P :=
  variance_of_integral_eq_zero ((measurable_giniInfluenceRV F p).comp_aemeasurable hX)
    (integral_giniInfluenceRV_eq_zero hF.to_one hX hFX hp)

end InfluenceMoments

end DefinitionsAndInfluence

/-! ### Convergence-in-probability, continuous-mapping, and Gaussian rescaling helpers -/

section ProbabilityHelpers

private lemma tendstoInMeasure_const_mul_ric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : ℕ → Ω → ℝ} {a : ℝ} (c : ℝ)
    (hA : TendstoInMeasure P A atTop (fun _ ↦ a)) :
    TendstoInMeasure P (fun n ω ↦ c * A n ω) atTop (fun _ ↦ c * a) := by
  rw [tendstoInMeasure_iff_tendsto_measureReal_lt] at hA ⊢
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    have he : {ω : Ω | ε < |0 * A n ω - 0 * a|} = ∅ := by ext ω; simp [not_lt.mpr hε.le]
    dsimp only
    rw [he, measureReal_empty]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hA (ε / |c|) (div_pos hε hc_pos))
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
    simp only [Set.mem_ofPred_eq, ← mul_sub, abs_mul] at hω ⊢
    exact (div_lt_iff₀' hc_pos).mpr hω

private lemma tendstoInMeasure_of_continuousAt₂ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : ℕ → Ω → ℝ} {a b : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : ContinuousAt (fun q : ℝ × ℝ ↦ φ q.1 q.2) (a, b))
    (hA : TendstoInMeasure P A atTop (fun _ ↦ a))
    (hB : TendstoInMeasure P B atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun n ω ↦ φ (A n ω) (B n ω)) atTop (fun _ ↦ φ a b) := by
  rw [tendstoInMeasure_iff_tendsto_measureReal_lt] at hA hB ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hφ ε hε
  have hsum : Tendsto (fun n ↦ P.real {ω | δ / 2 < |A n ω - a|} +
      P.real {ω | δ / 2 < |B n ω - b|}) atTop (𝓝 0) := by
    simpa only [add_zero] using (hA (δ / 2) (half_pos hδ)).add (hB (δ / 2) (half_pos hδ))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  have hsub : {ω | ε < |φ (A n ω) (B n ω) - φ a b|} ⊆
      {ω | δ / 2 < |A n ω - a|} ∪ {ω | δ / 2 < |B n ω - b|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hle
    have hdist : dist (A n ω, B n ω) (a, b) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨hle.1.trans_lt (half_lt_self hδ), hle.2.trans_lt (half_lt_self hδ)⟩
    have hlt := hball hdist
    rw [Real.dist_eq] at hlt
    exact hω.not_gt hlt
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)

private lemma tendstoInMeasure_add_ric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : ℕ → Ω → ℝ} {a b : ℝ}
    (hA : TendstoInMeasure P A atTop (fun _ ↦ a))
    (hB : TendstoInMeasure P B atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun n ω ↦ A n ω + B n ω) atTop (fun _ ↦ a + b) :=
  tendstoInMeasure_of_continuousAt₂ (continuous_fst.add continuous_snd).continuousAt hA hB

private lemma tendstoInMeasure_sub_ric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : ℕ → Ω → ℝ} {a b : ℝ}
    (hA : TendstoInMeasure P A atTop (fun _ ↦ a))
    (hB : TendstoInMeasure P B atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun n ω ↦ A n ω - B n ω) atTop (fun _ ↦ a - b) :=
  tendstoInMeasure_of_continuousAt₂ (continuous_fst.sub continuous_snd).continuousAt hA hB

private lemma tendstoInMeasure_mul_zero_of_tight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : ℕ → Ω → ℝ}
    (hA : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop, P.real {ω | K < |A n ω|} < η)
    (hB : TendstoInMeasure P B atTop (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ω ↦ A n ω * B n ω) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_tendsto_measureReal_lt] at hB ⊢
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨K, hK, hAK⟩ := hA (η / 2) (half_pos hη)
  have hBK := (Metric.tendsto_nhds.mp (hB (ε / K) (div_pos hε hK))) (η / 2) (half_pos hη)
  filter_upwards [hAK, hBK] with n hnA hnB
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hnB ⊢
  simp only [sub_zero] at hnB
  have hsub : {ω | ε < |A n ω * B n ω - 0|} ⊆
      {ω | K < |A n ω|} ∪ {ω | ε / K < |B n ω|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, sub_zero, abs_mul, Set.mem_union] at hω ⊢
    by_contra! hle
    have hmul : |A n ω| * |B n ω| ≤ K * (ε / K) :=
      mul_le_mul hle.1 hle.2 (abs_nonneg _) hK.le
    rw [mul_div_cancel₀ ε hK.ne'] at hmul
    exact hω.not_ge hmul
  calc P.real {ω | ε < |A n ω * B n ω - 0|}
      ≤ P.real {ω | K < |A n ω|} + P.real {ω | ε / K < |B n ω|} :=
        (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
    _ < η / 2 + η / 2 := add_lt_add hnA hnB
    _ = η := add_halves η

private lemma isTight_add_zero_ric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A R : ℕ → Ω → ℝ}
    (hA : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop, P.real {ω | K < |A n ω|} < η)
    (hR : TendstoInMeasure P R atTop (fun _ ↦ 0)) :
    ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop, P.real {ω | K < |A n ω + R n ω|} < η := by
  intro η hη
  obtain ⟨K, hK, hAK⟩ := hA (η / 2) (half_pos hη)
  have hR1 := (Metric.tendsto_nhds.mp ((tendstoInMeasure_iff_tendsto_measureReal_lt.mp hR)
    1 zero_lt_one)) (η / 2) (half_pos hη)
  refine ⟨K + 1, by positivity, ?_⟩
  filter_upwards [hAK, hR1] with n hnA hnR
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hnR
  have hsub : {ω | K + 1 < |A n ω + R n ω|} ⊆
      {ω | K < |A n ω|} ∪ {ω | 1 < |R n ω - 0|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, sub_zero, Set.mem_union] at hω ⊢
    by_contra! hle
    linarith [abs_add_le (A n ω) (R n ω)]
  calc P.real {ω | K + 1 < |A n ω + R n ω|}
      ≤ P.real {ω | K < |A n ω|} + P.real {ω | 1 < |R n ω - 0|} :=
        (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
    _ < η / 2 + η / 2 := add_lt_add hnA hnR
    _ = η := add_halves η

private lemma isTight_sqrt_mul_sampleMean_sub_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    (hY_lp : MemLp (Y 0) 2 P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P) :
    ∀ η > 0, ∃ K > 0, ∀ᶠ (n : ℕ) in atTop,
      P.real {ω | K < |√(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω - ∫ ω', Y 0 ω' ∂P)|} <
        η := by
  intro η hη
  let m := ∫ ω, Y 0 ω ∂P
  let Z : ℕ → Ω → ℝ := fun i ω ↦ Y i ω - m
  have hZ_meas (i : ℕ) : Measurable (Z i) := (hY_meas i).sub_const m
  have hZ_lp (i : ℕ) : MemLp (Z i) 2 P :=
    (((hY_ident i).symm.memLp_snd hY_lp)).sub (memLp_const m)
  have hZ_indep : iIndepFun Z P :=
    hY_indep.comp (fun _ y ↦ y - m) (fun _ ↦ measurable_id.sub_const m)
  have hZ_var (i : ℕ) : Var[Z i; P] = Var[Y 0; P] := by
    have hsub : Var[Z i; P] = Var[Y i; P] := variance_sub_const (hY_meas i).aestronglyMeasurable m
    rw [hsub, (hY_ident i).variance_eq]
  set v := Var[Y 0; P]
  have hv_nn : 0 ≤ v := variance_nonneg _ _
  let K : ℝ := max 1 ((v + 1) / η)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  refine ⟨K, hK_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let S : Ω → ℝ := fun ω ↦ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω - m)
  have hS_eq (ω : Ω) : S ω = (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, Z i ω := by
    have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    dsimp only [S, Z]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn_pos.ne', hsqrt_ne]
    rw [hsq]
  have hZ_sum_lp : ∀ s : Finset ℕ, MemLp (fun ω ↦ ∑ i ∈ s, Z i ω) 2 P := fun s ↦ by
    classical
    refine Finset.induction_on s (by simp) fun a t hat ih ↦ ?_
    simp_rw [Finset.sum_insert hat]
    exact (hZ_lp a).add ih
  have hS_meas : Measurable S :=
    (((Finset.measurable_sum _ fun i _ ↦ hY_meas i).const_mul _).sub_const _).const_mul _
  have hS_lp : MemLp S 2 P := by
    rw [funext hS_eq]
    exact (hZ_sum_lp (Finset.range n)).const_mul (√(n : ℝ))⁻¹
  have hS_mean : ∫ ω, S ω ∂P = 0 := by
    simp_rw [hS_eq]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hZ_lp i).integrable one_le_two,
      Finset.sum_eq_zero fun i _ ↦ by
        dsimp only [Z]
        rw [integral_sub (((hY_ident i).symm.memLp_snd hY_lp).integrable one_le_two)
          (integrable_const m), (hY_ident i).integral_eq, integral_const, probReal_univ,
          one_smul, sub_self],
      mul_zero]
  have hS_sq_int : ∫ ω, (S ω) ^ 2 ∂P = v := by
    rw [← variance_of_integral_eq_zero hS_meas.aemeasurable hS_mean,
      show S = fun ω ↦ (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, Z i ω from funext hS_eq,
      variance_const_mul,
      show (fun ω ↦ ∑ i ∈ Finset.range n, Z i ω) = ∑ i ∈ Finset.range n, Z i by ext ω; simp,
      ProbabilityTheory.variance_sum' (fun i _ ↦ hZ_lp i)]
    have hdiag : ∀ i ∈ Finset.range n, ∑ j ∈ Finset.range n, cov[Z i, Z j; P] = v := fun i hi ↦ by
      rw [Finset.sum_eq_single i
        (fun j _ hji ↦ (hZ_indep.indepFun hji.symm).covariance_eq_zero (hZ_lp i) (hZ_lp j))
        (fun hni ↦ absurd hi hni), covariance_self (hZ_meas i).aemeasurable, hZ_var i]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      inv_pow, Real.sq_sqrt hn_pos.le, inv_mul_cancel_left₀ hn_pos.ne']
  have hcheb := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Eventually.of_forall fun ω ↦ sq_nonneg (S ω)) hS_lp.integrable_sq (K ^ 2)
  rw [hS_sq_int] at hcheb
  have hsub : {ω | K < |S ω|} ⊆ {ω | K ^ 2 ≤ (S ω) ^ 2} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← sq_abs (S ω)]
    exact pow_le_pow_left₀ hK_pos.le hω.le 2
  have hle : K ^ 2 * P.real {ω | K < |S ω|} ≤ v :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P _))
      (sq_nonneg K)).trans hcheb
  have hv_lt : v < η * K ^ 2 := by
    have hK_ge : (v + 1) / η ≤ K := le_max_right _ _
    have h1 : v + 1 ≤ η * K := by rw [mul_comm]; exact (div_le_iff₀ hη).mp hK_ge
    have hK_sq : K ≤ K ^ 2 := by nlinarith
    nlinarith
  have hmul_lt : K ^ 2 * P.real {ω | K < |S ω|} < K ^ 2 * η := by linarith
  exact (mul_lt_mul_iff_right₀ (pow_pos hK_pos 2)).mp hmul_lt

private lemma hasLaw_const_mul_of_inv_sq_gaussianReal {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {Z : Ω' → ℝ} {c V : ℝ} (hc : c ≠ 0) (hV : 0 ≤ V)
    (hZ : HasLaw Z (gaussianReal 0 ((c ^ 2)⁻¹ * V).toNNReal) P') :
    HasLaw (fun ω' ↦ c * Z ω') (gaussianReal 0 V.toNNReal) P' := by
  have h := gaussianReal_const_mul hZ c
  have hvar : NNReal.mk (c ^ 2) (sq_nonneg c) * ((c ^ 2)⁻¹ * V).toNNReal = V.toNNReal := by
    ext
    rw [NNReal.coe_mul, NNReal.coe_mk,
      Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr (sq_nonneg c)) hV),
      Real.coe_toNNReal V hV, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hc), one_mul]
  rw [mul_zero, hvar] at h
  exact h

end ProbabilityHelpers

/-! ### Upside TVaR and downside TV@R: consistency, bias bounds, and asymptotic normality -/

section TVaRInference

variable {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- Consistency in probability of the SRS upside TVaR estimator when `IsUpperMomentCdf 1 F` and
`p ∈ Set.Ioo 0 1`. -/
theorem tendstoInMeasure_upsideTVaR_srsEmpiricalCdf {F : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    TendstoInMeasure P (fun n ω ↦ upsideTVaR (srsEmpiricalCdf X n ω) p) atTop
      (fun _ ↦ upsideTVaR F p) := by
  simp_rw [upsideTVaR_apply]
  exact tendstoInMeasure_const_mul_ric (1 - p)⁻¹
    (tendstoInMeasure_upperLayerInt_srsEmpiricalCdf hF hX hindep hFX hp)

/-- Consistency in probability of the SRS downside TV@R estimator when `IsLowerMomentCdf 1 F` and
`p ∈ Set.Ioo 0 1`. -/
theorem tendstoInMeasure_downsideTVaR_srsEmpiricalCdf {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    TendstoInMeasure P (fun n ω ↦ downsideTVaR (srsEmpiricalCdf X n ω) p) atTop
      (fun _ ↦ downsideTVaR F p) := by
  simp_rw [downsideTVaR_apply]
  exact tendstoInMeasure_const_mul_ric p⁻¹
    (tendstoInMeasure_lowerLayerInt_srsEmpiricalCdf hF hX hindep hFX hp)

/-- Non-positive finite-sample bias of `upsideTVaR (srsEmpiricalCdf X n ω) p` under
`IsUpperMomentCdf 1 F`, `IsSenTailCdf ε F`, and `1 < ε * ⌈n * p⌉`. -/
theorem integral_upsideTVaR_srsEmpiricalCdf_le {ε : ℝ} {F : ℝ → ℝ}
    (hF : IsUpperMomentCdf 1 F) (hSen : IsSenTailCdf ε F) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : 1 ≤ n) (hpow : 1 < ε * (Nat.ceil ((n : ℝ) * p) : ℝ)) :
    ∫ ω, upsideTVaR (srsEmpiricalCdf X n ω) p ∂P ≤ upsideTVaR F p := by
  have hbias := upperLayerBias_srsEmpiricalCdf_nonpos hF hSen hX hindep hFX hp hn hpow
  rw [upperLayerBias_apply, sub_nonpos] at hbias
  simp_rw [upsideTVaR_apply]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hbias (inv_nonneg.mpr (sub_nonneg.mpr hp.2.le))

/-- Eventually-in-`n` non-positive bias of `upsideTVaR (srsEmpiricalCdf X n ω) p` under
`IsUpperMomentCdf 1 F` and `IsSenTailCdf ε F`. -/
theorem eventually_integral_upsideTVaR_srsEmpiricalCdf_le {ε : ℝ} {F : ℝ → ℝ}
    (hF : IsUpperMomentCdf 1 F) (hSen : IsSenTailCdf ε F) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∀ᶠ n in atTop, ∫ ω, upsideTVaR (srsEmpiricalCdf X n ω) p ∂P ≤ upsideTVaR F p := by
  filter_upwards [eventually_upperLayerBias_srsEmpiricalCdf_nonpos hF hSen hX hindep hFX hp]
    with n ⟨_, hbias⟩
  rw [upperLayerBias_apply, sub_nonpos] at hbias
  simp_rw [upsideTVaR_apply]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hbias (inv_nonneg.mpr (sub_nonneg.mpr hp.2.le))

/-- All-`n ≥ 1` non-positive bias of `upsideTVaR (srsEmpiricalCdf X n ω) p` when
`IsMomentCdf 1 F`. -/
theorem integral_upsideTVaR_srsEmpiricalCdf_le_of_isMomentCdf_one {F : ℝ → ℝ}
    (hF : IsMomentCdf 1 F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, upsideTVaR (srsEmpiricalCdf X n ω) p ∂P ≤ upsideTVaR F p := by
  have hbias := (upperLayerBias_srsEmpiricalCdf_nonpos_of_isMomentCdf_one hF hX hFX hp hn).2.2
  rw [upperLayerBias_apply, sub_nonpos] at hbias
  simp_rw [upsideTVaR_apply]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hbias (inv_nonneg.mpr (sub_nonneg.mpr hp.2.le))

/-- Non-negative finite-sample bias of `downsideTVaR (srsEmpiricalCdf X n ω) p` under
`IsLowerMomentCdf 1 F`, `IsSenTailCdf ε F`, and `1 < ε * (n - ⌈n * p⌉ + 1)`. -/
theorem le_integral_downsideTVaR_srsEmpiricalCdf {ε : ℝ} {F : ℝ → ℝ}
    (hF : IsLowerMomentCdf 1 F) (hSen : IsSenTailCdf ε F) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : 1 ≤ n) (hpow : 1 < ε * ((n - Nat.ceil ((n : ℝ) * p) + 1 : ℕ) : ℝ)) :
    downsideTVaR F p ≤ ∫ ω, downsideTVaR (srsEmpiricalCdf X n ω) p ∂P := by
  have hbias := lowerLayerBias_srsEmpiricalCdf_nonneg hF hSen hX hindep hFX hp hn hpow
  rw [lowerLayerBias_apply, sub_nonneg] at hbias
  simp_rw [downsideTVaR_apply]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hbias (inv_nonneg.mpr hp.1.le)

/-- Eventually-in-`n` non-negative bias of `downsideTVaR (srsEmpiricalCdf X n ω) p` under
`IsLowerMomentCdf 1 F` and `IsSenTailCdf ε F`. -/
theorem eventually_le_integral_downsideTVaR_srsEmpiricalCdf {ε : ℝ} {F : ℝ → ℝ}
    (hF : IsLowerMomentCdf 1 F) (hSen : IsSenTailCdf ε F) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∀ᶠ n in atTop, downsideTVaR F p ≤ ∫ ω, downsideTVaR (srsEmpiricalCdf X n ω) p ∂P := by
  filter_upwards [eventually_lowerLayerBias_srsEmpiricalCdf_nonneg hF hSen hX hindep hFX hp]
    with n ⟨_, hbias⟩
  rw [lowerLayerBias_apply, sub_nonneg] at hbias
  simp_rw [downsideTVaR_apply]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hbias (inv_nonneg.mpr hp.1.le)

/-- All-`n ≥ 1` non-negative bias of `downsideTVaR (srsEmpiricalCdf X n ω) p` when
`IsMomentCdf 1 F`. -/
theorem le_integral_downsideTVaR_srsEmpiricalCdf_of_isMomentCdf_one {F : ℝ → ℝ}
    (hF : IsMomentCdf 1 F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : 1 ≤ n) :
    downsideTVaR F p ≤ ∫ ω, downsideTVaR (srsEmpiricalCdf X n ω) p ∂P := by
  have hbias := (lowerLayerBias_srsEmpiricalCdf_nonneg_of_isMomentCdf_one hF hX hFX hp hn).2.2
  rw [lowerLayerBias_apply, sub_nonneg] at hbias
  simp_rw [downsideTVaR_apply]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hbias (inv_nonneg.mpr hp.1.le)

/-- Double-integral covariance-kernel formula for the asymptotic variance of `upsideTVaR`. -/
theorem variance_upsideTVaR_eq_double_integral {F : ℝ → ℝ} (hF : IsUpperMomentCdf 2 F)
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) (p : ℝ) :
    Var[fun ω ↦ (1 - p)⁻¹ * upperExcessRV F p (X ω); P] =
      ((1 - p) ^ 2)⁻¹ * ∫ x in Set.Ioi (genInvCdf F p), ∫ y in Set.Ioi (genInvCdf F p),
        (F (min x y) - F x * F y) := by
  rw [variance_const_mul, inv_pow, hF.variance_upperExcessRV_eq_double_integral hX hFX]

/-- Double-integral covariance-kernel formula for the asymptotic variance of `downsideTVaR`. -/
theorem variance_downsideTVaR_eq_double_integral {F : ℝ → ℝ} (hF : IsLowerMomentCdf 2 F)
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) (p : ℝ) :
    Var[fun ω ↦ p⁻¹ * lowerExcessRV F p (X ω); P] =
      (p ^ 2)⁻¹ * ∫ x in Set.Iic (genInvCdf F p), ∫ y in Set.Iic (genInvCdf F p),
        (F (min x y) - F x * F y) := by
  rw [variance_const_mul, inv_pow, hF.variance_lowerExcessRV_eq_double_integral hX hFX]

/-- Asymptotic normality of `upsideTVaR (srsEmpiricalCdf X n ω) p` with explicit double-integral
variance when `IsUpperMomentCdf 2 F` and `genInvCdf F` is continuous at `p ∈ Set.Ioo 0 1`. -/
theorem tendstoInDistribution_upsideTVaR_srsEmpiricalCdf {F : ℝ → ℝ}
    (hF : IsUpperMomentCdf 2 F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0
      (((1 - p) ^ 2)⁻¹ * ∫ x in Set.Ioi (genInvCdf F p), ∫ y in Set.Ioi (genInvCdf F p),
        (F (min x y) - F x * F y)).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (upsideTVaR (srsEmpiricalCdf X n ω) p - upsideTVaR F p))
      atTop Z (fun _ ↦ P) P' := by
  have hc : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  rw [← hF.variance_upperExcessRV_eq_double_integral (hX 0).aemeasurable (hFX 0)] at hZ
  have hW := hasLaw_const_mul_of_inv_sq_gaussianReal hc (variance_nonneg _ _) hZ
  have hclt := tendstoInDistribution_upperLayerInt_srsEmpiricalCdf hF hX hindep hFX hp hcont hW
  have hcomp := hclt.continuous_comp (g := fun y : ℝ ↦ (1 - p)⁻¹ * y)
    (continuous_const.mul continuous_id)
  have hZ_eq : ((fun y : ℝ ↦ (1 - p)⁻¹ * y) ∘ fun ω' ↦ (1 - p) * Z ω') = Z := by
    ext ω'; dsimp only [Function.comp_apply]; rw [inv_mul_cancel_left₀ hc]
  have hX_eq : (fun (n : ℕ) ↦ (fun y : ℝ ↦ (1 - p)⁻¹ * y) ∘
      fun ω ↦ √(n : ℝ) * (upperLayerInt (srsEmpiricalCdf X n ω) p - upperLayerInt F p)) =
      fun (n : ℕ) ω ↦ √(n : ℝ) * (upsideTVaR (srsEmpiricalCdf X n ω) p - upsideTVaR F p) := by
    ext n ω; dsimp only [Function.comp_apply]; rw [upsideTVaR_apply, upsideTVaR_apply]; ring
  rwa [hZ_eq, hX_eq] at hcomp

/-- Asymptotic normality of `downsideTVaR (srsEmpiricalCdf X n ω) p` with explicit double-integral
variance when `IsLowerMomentCdf 2 F` and `genInvCdf F` is continuous at `p ∈ Set.Ioo 0 1`. -/
theorem tendstoInDistribution_downsideTVaR_srsEmpiricalCdf {F : ℝ → ℝ}
    (hF : IsLowerMomentCdf 2 F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0
      ((p ^ 2)⁻¹ * ∫ x in Set.Iic (genInvCdf F p), ∫ y in Set.Iic (genInvCdf F p),
        (F (min x y) - F x * F y)).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (downsideTVaR (srsEmpiricalCdf X n ω) p - downsideTVaR F p))
      atTop Z (fun _ ↦ P) P' := by
  have hc : p ≠ 0 := hp.1.ne'
  rw [← hF.variance_lowerExcessRV_eq_double_integral (hX 0).aemeasurable (hFX 0)] at hZ
  have hW := hasLaw_const_mul_of_inv_sq_gaussianReal hc (variance_nonneg _ _) hZ
  have hclt := tendstoInDistribution_lowerLayerInt_srsEmpiricalCdf hF hX hindep hFX hp hcont hW
  have hcomp := hclt.continuous_comp (g := fun y : ℝ ↦ p⁻¹ * y)
    (continuous_const.mul continuous_id)
  have hZ_eq : ((fun y : ℝ ↦ p⁻¹ * y) ∘ fun ω' ↦ p * Z ω') = Z := by
    ext ω'; dsimp only [Function.comp_apply]; rw [inv_mul_cancel_left₀ hc]
  have hX_eq : (fun (n : ℕ) ↦ (fun y : ℝ ↦ p⁻¹ * y) ∘
      fun ω ↦ √(n : ℝ) * (lowerLayerInt (srsEmpiricalCdf X n ω) p - lowerLayerInt F p)) =
      fun (n : ℕ) ω ↦ √(n : ℝ) * (downsideTVaR (srsEmpiricalCdf X n ω) p - downsideTVaR F p) := by
    ext n ω; dsimp only [Function.comp_apply]; rw [downsideTVaR_apply, downsideTVaR_apply]; ring
  rwa [hZ_eq, hX_eq] at hcomp

end TVaRInference

/-! ### Lorenz and Gini curves: consistency, ratio linearization, and central limit theorems -/

section LorenzAndGiniInference

variable {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- Consistency in probability of `lorenzCurve (srsEmpiricalCdf X n ω) p` when
`IsNonzeroMeanMomentCdf 1 F` and `p ∈ Set.Ioo 0 1`. -/
theorem tendstoInMeasure_lorenzCurve_srsEmpiricalCdf {F : ℝ → ℝ} (hF : IsNonzeroMeanMomentCdf 1 F)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    TendstoInMeasure P (fun n ω ↦ lorenzCurve (srsEmpiricalCdf X n ω) p) atTop
      (fun _ ↦ lorenzCurve F p) := by
  simp_rw [lorenzCurve_apply]
  exact tendstoInMeasure_of_continuousAt₂ (φ := fun x y ↦ x⁻¹ * y)
    ((continuousAt_fst.inv₀ hF.cdfMean_ne_zero).mul continuousAt_snd)
    (tendstoInMeasure_cdfMean_srsEmpiricalCdf hF.isMomentCdf hX hindep hFX)
    (tendstoInMeasure_lowerLayerInt_srsEmpiricalCdf hF.lower hX hindep hFX hp)

/-- Consistency in probability of `giniCurve (srsEmpiricalCdf X n ω) p` when
`IsNonzeroMeanMomentCdf 1 F` and `p ∈ Set.Ioo 0 1`. -/
theorem tendstoInMeasure_giniCurve_srsEmpiricalCdf {F : ℝ → ℝ} (hF : IsNonzeroMeanMomentCdf 1 F)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    TendstoInMeasure P (fun n ω ↦ giniCurve (srsEmpiricalCdf X n ω) p) atTop
      (fun _ ↦ giniCurve F p) := by
  have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  simp_rw [giniCurve_apply]
  exact tendstoInMeasure_of_continuousAt₂ (φ := fun x y ↦ x⁻¹ * y)
    ((continuousAt_fst.inv₀ hF.cdfMean_ne_zero).mul continuousAt_snd)
    (tendstoInMeasure_cdfMean_srsEmpiricalCdf hF.isMomentCdf hX hindep hFX)
    (tendstoInMeasure_sub_ric
      (tendstoInMeasure_upperLayerInt_srsEmpiricalCdf hF.upper hX hindep hFX h1p)
      (tendstoInMeasure_lowerLayerInt_srsEmpiricalCdf hF.lower hX hindep hFX hp))

/-- Exact decomposition of a ratio difference `θ_n / μ_n - θ / μ` into linear main terms and
quadratic remainder terms when `μ ≠ 0` and `μ_n ≠ 0`. -/
theorem ratio_sub_eq_linear_add_rem {θ_n μ_n θ μ : ℝ} (hμ : μ ≠ 0) (hμn : μ_n ≠ 0) :
    θ_n / μ_n - θ / μ =
      (μ⁻¹ * (θ_n - θ) - (θ / μ ^ 2) * (μ_n - μ)) +
        ((θ / (μ ^ 2 * μ_n)) * (μ_n - μ) ^ 2 - (μ * μ_n)⁻¹ * (θ_n - θ) * (μ_n - μ)) := by
  field_simp [hμ, hμn]; ring

private lemma tendstoInMeasure_zero_of_congr_on_event {A B : ℕ → Ω → ℝ} {E : ℕ → Set Ω}
    (hcompl : Tendsto (fun n ↦ P.real (E n)ᶜ) atTop (𝓝 0))
    (heq : ∀ᶠ n in atTop, ∀ ω ∈ E n, A n ω = B n ω)
    (hB : TendstoInMeasure P B atTop (fun _ ↦ 0)) :
    TendstoInMeasure P A atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_tendsto_measureReal_lt] at hB ⊢
  intro ε hε
  have hsum : Tendsto (fun n ↦ P.real {ω | ε < |B n ω - 0|} + P.real (E n)ᶜ) atTop (𝓝 0) := by
    simpa only [add_zero] using (hB ε hε).add hcompl
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) (heq.mono fun n hn ↦ ?_)
    hsum
  have hsub : {ω | ε < |A n ω - 0|} ⊆ {ω | ε < |B n ω - 0|} ∪ (E n)ᶜ := fun ω hω ↦ by
    by_cases hE : ω ∈ E n
    · left; simpa only [Set.mem_ofPred_eq, ← hn ω hE] using hω
    · exact Or.inr hE
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)

omit [MeasurableSpace Ω] in
private lemma integrableOn_srsEmpiricalCdf_Iic (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (q : ℝ) :
    IntegrableOn (srsEmpiricalCdf X n ω) (Set.Iic q) := by
  rw [srsEmpiricalCdf_def, IntegrableOn]
  have hsum : ∀ s : Finset ℕ, Integrable (fun x ↦ ∑ i ∈ s,
      (Set.Iic x).indicator (1 : ℝ → ℝ) (X i ω)) (volume.restrict (Set.Iic q)) := fun s ↦ by
    classical
    refine Finset.induction_on s (by simp) fun a t hat ih ↦ ?_
    simp_rw [Finset.sum_insert hat]
    exact (integrableOn_indicator_Iic_self q (X a ω)).add ih
  exact (hsum (Finset.range n)).const_mul _

/-- Asymptotic $\sqrt{n}$ influence-function expansion in probability for
`lorenzCurve (srsEmpiricalCdf X n ω) p` when `IsNonzeroMeanMomentCdf 2 F` and `genInvCdf F` is
continuous at `p ∈ Set.Ioo 0 1`. -/
theorem sqrt_mul_lorenzCurve_srsEmpiricalCdf_sub_tendstoInMeasure {F : ℝ → ℝ}
    (hF : IsNonzeroMeanMomentCdf 2 F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (lorenzCurve (srsEmpiricalCdf X n ω) p - lorenzCurve F p) -
        (-(√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, lorenzInfluenceRV F p (X i ω)))
      atTop (fun _ ↦ 0) := by
  have hF1 := hF.to_one
  set μ := cdfMean F with hμ_def
  set θ := lowerLayerInt F p with hθ_def
  have hμ : μ ≠ 0 := hF.cdfMean_ne_zero
  have hμ_pos : 0 < |μ| / 2 := half_pos (abs_pos.mpr hμ)
  set μ_n : ℕ → Ω → ℝ := fun n ω ↦ cdfMean (srsEmpiricalCdf X n ω) with hμn_def
  set θ_n : ℕ → Ω → ℝ := fun n ω ↦ lowerLayerInt (srsEmpiricalCdf X n ω) p with hθn_def
  have hμ_cons : TendstoInMeasure P μ_n atTop (fun _ ↦ μ) :=
    tendstoInMeasure_cdfMean_srsEmpiricalCdf hF1.isMomentCdf hX hindep hFX
  have hE_compl : Tendsto (fun n ↦ P.real {ω | |μ_n n ω - μ| ≤ |μ| / 2}ᶜ) atTop (𝓝 0) := by
    have hc : ∀ n, {ω | |μ_n n ω - μ| ≤ |μ| / 2}ᶜ = {ω | |μ| / 2 < |μ_n n ω - μ|} := by
      intro n; ext ω; simp
    simp_rw [hc]
    exact (tendstoInMeasure_iff_tendsto_measureReal_lt.mp hμ_cons) (|μ| / 2) hμ_pos
  have hidentX (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by
      rw [map_eq_stieltjesMeasure_of_cdf_eq hF.isCdf (hX i).aemeasurable (hFX i),
        map_eq_stieltjesMeasure_of_cdf_eq hF.isCdf (hX 0).aemeasurable (hFX 0)]⟩
  have hX0_mean : ∫ ω, X 0 ω ∂P = μ :=
    (integrable_and_mean_of_moment_one hF1.isMomentCdf (hX 0).aemeasurable (hFX 0)).2
  have hU_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ (n : ℕ) in atTop,
      P.real {ω | K < |√(n : ℝ) * (μ_n n ω - μ)|} < η := by
    intro η hη
    obtain ⟨K, hK, ht⟩ := isTight_sqrt_mul_sampleMean_sub_iid hX
      (memLp_two_of_moment_two hF.isMomentCdf (hX 0).aemeasurable (hFX 0)) hindep hidentX η hη
    refine ⟨K, hK, ?_⟩
    filter_upwards [eventually_ge_atTop 1, ht] with n hn htn
    have heq (ω : Ω) : μ_n n ω - μ = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω - ∫ ω', X 0 ω' ∂P := by
      rw [hX0_mean, hμn_def]; exact congrArg (· - μ) (cdfMean_srsEmpiricalCdf X hn ω)
    simpa only [heq] using htn
  set W : ℕ → Ω → ℝ := fun n ω ↦
    √(n : ℝ) * ∫ x in Set.Iic (genInvCdf F p), (F x - srsEmpiricalCdf X n ω x) with hW_def
  have hL_exp : TendstoInMeasure P (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_n n ω - θ) - W n ω) atTop
      (fun _ ↦ 0) :=
    sqrt_mul_lowerLayerInt_srsEmpiricalCdf_sub_tendstoInMeasure hF1.lower hX hindep hFX hp hcont
  have hW_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ (n : ℕ) in atTop, P.real {ω | K < |W n ω|} < η := by
    let Y : ℕ → Ω → ℝ := fun i ω ↦ lowerExcessRV F p (X i ω)
    have hmeas_l := measurable_lowerExcessRV F p
    intro η hη
    obtain ⟨K, hK, ht⟩ := isTight_sqrt_mul_sampleMean_sub_iid (Y := Y)
      (fun i ↦ hmeas_l.comp (hX i))
      (hF.lower.memLp_two_lowerExcessRV (hX 0).aemeasurable (hFX 0))
      (hindep.comp (fun _ ↦ lowerExcessRV F p) (fun _ ↦ hmeas_l))
      (fun i ↦ (hidentX i).comp hmeas_l) η hη
    refine ⟨K, hK, ?_⟩
    filter_upwards [eventually_ge_atTop 1, ht] with n _ htn
    have hWn (ω : Ω) : |W n ω| =
        |√(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω - ∫ ω', Y 0 ω' ∂P)| := by
      have hsub_int : ∫ x in Set.Iic (genInvCdf F p), (F x - srsEmpiricalCdf X n ω x) =
          (∫ x in Set.Iic (genInvCdf F p), F x) -
            ∫ x in Set.Iic (genInvCdf F p), srsEmpiricalCdf X n ω x :=
        integral_sub (hF1.lower.integrableOn_Iic hp)
          (integrableOn_srsEmpiricalCdf_Iic X n ω (genInvCdf F p))
      rw [hW_def]
      dsimp only
      rw [hsub_int, setIntegral_srsEmpiricalCdf_Iic X F p n ω,
        ← hF1.lower.integral_lowerExcessRV_eq_setIntegral (hX 0).aemeasurable (hFX 0) hp,
        ← neg_sub, mul_neg, abs_neg]
    simpa only [hWn] using htn
  have hV_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ (n : ℕ) in atTop,
      P.real {ω | K < |√(n : ℝ) * (θ_n n ω - θ)|} < η := by
    have hsum := isTight_add_zero_ric hW_tight hL_exp
    intro η hη
    obtain ⟨K, hK, ht⟩ := hsum η hη
    refine ⟨K, hK, ht.mono fun n hn ↦ ?_⟩
    have hset : {ω | K < |W n ω + (√(n : ℝ) * (θ_n n ω - θ) - W n ω)|} =
        {ω | K < |√(n : ℝ) * (θ_n n ω - θ)|} := by
      ext ω; simp only [Set.mem_ofPred_eq, add_sub_cancel]
    rwa [hset] at hn
  have hdiff0 : TendstoInMeasure P (fun n ω ↦ μ_n n ω - μ) atTop (fun _ ↦ 0) := by
    rw [tendstoInMeasure_iff_tendsto_measureReal_lt]
    intro ε hε
    simpa only [sub_zero] using (tendstoInMeasure_iff_tendsto_measureReal_lt.mp hμ_cons) ε hε
  have hrem1 : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (√(n : ℝ) * (μ_n n ω - μ)) *
        ((θ / (μ ^ 2 * μ_n n ω)) * (μ_n n ω - μ))) atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_mul_zero_of_tight hU_tight ?_
    have hc : ContinuousAt (fun q : ℝ × ℝ ↦ (θ / (μ ^ 2 * q.1)) * q.2) (μ, 0) :=
      ((continuousAt_const.div (continuousAt_const.mul continuousAt_fst)
        (mul_ne_zero (pow_ne_zero 2 hμ) hμ)).mul continuousAt_snd)
    have hcm := tendstoInMeasure_of_continuousAt₂ (φ := fun x y ↦ (θ / (μ ^ 2 * x)) * y)
      hc hμ_cons hdiff0
    simpa only [mul_zero] using hcm
  have hrem2 : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (√(n : ℝ) * (θ_n n ω - θ)) *
        ((μ * μ_n n ω)⁻¹ * (μ_n n ω - μ))) atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_mul_zero_of_tight hV_tight ?_
    have hc : ContinuousAt (fun q : ℝ × ℝ ↦ (μ * q.1)⁻¹ * q.2) (μ, 0) :=
      (((continuousAt_const.mul continuousAt_fst).inv₀ (mul_ne_zero hμ hμ)).mul continuousAt_snd)
    have hcm := tendstoInMeasure_of_continuousAt₂ (φ := fun x y ↦ (μ * x)⁻¹ * y) hc hμ_cons hdiff0
    simpa only [mul_zero] using hcm
  have hcomb : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ μ⁻¹ * (√(n : ℝ) * (θ_n n ω - θ) - W n ω) +
        ((√(n : ℝ) * (μ_n n ω - μ)) * ((θ / (μ ^ 2 * μ_n n ω)) * (μ_n n ω - μ)) -
          (√(n : ℝ) * (θ_n n ω - θ)) * ((μ * μ_n n ω)⁻¹ * (μ_n n ω - μ))))
      atTop (fun _ ↦ 0) := by
    have h1 := tendstoInMeasure_add_ric (tendstoInMeasure_const_mul_ric μ⁻¹ hL_exp)
      (tendstoInMeasure_sub_ric hrem1 hrem2)
    simpa only [mul_zero, sub_self, add_zero] using h1
  refine tendstoInMeasure_zero_of_congr_on_event hE_compl ?_ hcomb
  filter_upwards [eventually_ge_atTop 1] with n hn ω hω
  have hμn_ne : μ_n n ω ≠ 0 := by
    intro h0
    change |μ_n n ω - μ| ≤ |μ| / 2 at hω
    rw [h0, zero_sub, abs_neg] at hω
    linarith [abs_pos.mpr hμ]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hratio := ratio_sub_eq_linear_add_rem (θ_n := θ_n n ω) (θ := θ) hμ hμn_ne
  have hW_sum : W n ω = -(√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
      (lowerExcessRV F p (X i ω) - ∫ t in Set.Iic (genInvCdf F p), F t) := by
    have hsub_int : ∫ x in Set.Iic (genInvCdf F p), (F x - srsEmpiricalCdf X n ω x) =
        (∫ x in Set.Iic (genInvCdf F p), F x) -
          ∫ x in Set.Iic (genInvCdf F p), srsEmpiricalCdf X n ω x :=
      integral_sub (hF1.lower.integrableOn_Iic hp)
        (integrableOn_srsEmpiricalCdf_Iic X n ω (genInvCdf F p))
    rw [hW_def]
    dsimp only
    rw [hsub_int, setIntegral_srsEmpiricalCdf_Iic X F p n ω, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn_pos.ne', hsqrt_ne]
    rw [hsq]; ring
  have hμ_sum : √(n : ℝ) * (μ_n n ω - μ) =
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (X i ω - μ) := by
    rw [hμn_def]
    dsimp only
    rw [cdfMean_srsEmpiricalCdf X hn ω, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    field_simp [hn_pos.ne', hsqrt_ne]
    rw [hsq]
  have hsum_inf : ∑ i ∈ Finset.range n, lorenzInfluenceRV F p (X i ω) =
      μ⁻¹ * (∑ i ∈ Finset.range n,
        (lowerExcessRV F p (X i ω) - ∫ t in Set.Iic (genInvCdf F p), F t)) +
        (θ / μ ^ 2) * ∑ i ∈ Finset.range n, (X i ω - μ) := by
    simp_rw [lorenzInfluenceRV_apply, lorenzCurve_apply, ← hμ_def, ← hθ_def]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 2; field_simp [hμ]
  have hlc : lorenzCurve (srsEmpiricalCdf X n ω) p - lorenzCurve F p =
      θ_n n ω / μ_n n ω - θ / μ := by
    rw [lorenzCurve_apply, lorenzCurve_apply, hμn_def, hθn_def, ← hμ_def, ← hθ_def]
    dsimp only
    simp only [div_eq_inv_mul]
  rw [hlc, hratio, hsum_inf]
  linear_combination (-(θ / μ ^ 2)) * hμ_sum + μ⁻¹ * hW_sum

omit [IsProbabilityMeasure P] in
private lemma aemeasurable_sqrt_natCast_mul_ric {g : ℕ → Ω → ℝ}
    (hg : ∀ n ≥ 1, Measurable (g n)) (n : ℕ) :
    AEMeasurable (fun ω ↦ √(n : ℝ) * g n ω) P := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (fun ω : Ω ↦ √((0 : ℕ) : ℝ) * g 0 ω) = fun _ ↦ 0 := by
      ext ω; rw [Nat.cast_zero, Real.sqrt_zero, zero_mul]
    rw [h0]; exact aemeasurable_const
  · exact ((hg n hn).const_mul _).aemeasurable

/-- Asymptotic normality of `lorenzCurve (srsEmpiricalCdf X n ω) p` when
`IsNonzeroMeanMomentCdf 2 F` and `genInvCdf F` is continuous at `p ∈ Set.Ioo 0 1`. -/
theorem tendstoInDistribution_lorenzCurve_srsEmpiricalCdf {F : ℝ → ℝ}
    (hF : IsNonzeroMeanMomentCdf 2 F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p)
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (Var[fun ω ↦ lorenzInfluenceRV F p (X 0 ω); P]).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (lorenzCurve (srsEmpiricalCdf X n ω) p - lorenzCurve F p))
      atTop Z (fun _ ↦ P) P' := by
  have hidentX (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by
      rw [map_eq_stieltjesMeasure_of_cdf_eq hF.isCdf (hX i).aemeasurable (hFX i),
        map_eq_stieltjesMeasure_of_cdf_eq hF.isCdf (hX 0).aemeasurable (hFX 0)]⟩
  let Y : ℕ → Ω → ℝ := fun i ↦ lorenzInfluenceRV F p ∘ X i
  have hmeas_l := measurable_lorenzInfluenceRV F p
  have hnegZ : HasLaw (fun ω' ↦ -Z ω') (gaussianReal 0 (Var[Y 0; P]).toNNReal) P' := by
    have h := gaussianReal_neg hZ; rw [neg_zero] at h; exact h
  have hclt0 := tendstoInDistribution_inv_sqrt_mul_sum_sub hnegZ
    (memLp_two_lorenzInfluenceRV hF.isMomentCdf (hX 0).aemeasurable (hFX 0) p)
    (hindep.comp (fun _ ↦ lorenzInfluenceRV F p) (fun _ ↦ hmeas_l))
    (fun i ↦ (hidentX i).comp hmeas_l)
  rw [show ∫ ω, Y 0 ω ∂P = 0 from
    integral_lorenzInfluenceRV_eq_zero hF.to_one.isMomentCdf (hX 0).aemeasurable (hFX 0) hp]
    at hclt0
  have hclt_neg := hclt0.continuous_comp (g := Neg.neg) continuous_neg
  have hZ_eq : (Neg.neg ∘ fun ω' ↦ -Z ω') = Z := by ext ω'; exact neg_neg (Z ω')
  have hY_eq : (fun (n : ℕ) ↦ Neg.neg ∘
      fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, Y i ω - (n : ℝ) * 0)) =
      fun (n : ℕ) ω ↦ -(√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, lorenzInfluenceRV F p (X i ω) := by
    ext n ω; dsimp only [Function.comp_apply, Y]; ring
  rw [hZ_eq, hY_eq] at hclt_neg
  refine (tendstoInDistribution_iff_of_tendstoInMeasure_sub
    (X := fun (n : ℕ) ω ↦ √(n : ℝ) * (lorenzCurve (srsEmpiricalCdf X n ω) p - lorenzCurve F p))
    (Y := fun (n : ℕ) ω ↦ -(√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, lorenzInfluenceRV F p (X i ω))
    (aemeasurable_sqrt_natCast_mul_ric fun n hn ↦ by
      simp_rw [lorenzCurve_apply]
      have hmeas_mean : Measurable (fun ω ↦ cdfMean (srsEmpiricalCdf X n ω)) := by
        simp_rw [cdfMean_srsEmpiricalCdf X hn]
        exact (Finset.measurable_sum _ fun i _ ↦ hX i).const_mul _
      exact ((hmeas_mean.inv.mul (measurable_lowerLayerInt_eval (isCdf_srsEmpiricalCdf X hn)
        (measurable_srsEmpiricalCdf fun i _ ↦ hX i) hp)).sub_const _))
    (fun n ↦ ((Finset.measurable_sum _ fun i _ ↦ hmeas_l.comp (hX i)).const_mul _).aemeasurable)
    (sqrt_mul_lorenzCurve_srsEmpiricalCdf_sub_tendstoInMeasure hF hX hindep hFX hp hcont)).mpr
    hclt_neg

/-- Asymptotic $\sqrt{n}$ influence-function expansion in probability for
`giniCurve (srsEmpiricalCdf X n ω) p` when `IsNonzeroMeanMomentCdf 2 F` and `genInvCdf F` is
continuous at `p` and `1 - p` (`p ∈ Set.Ioo 0 1`). -/
theorem sqrt_mul_giniCurve_srsEmpiricalCdf_sub_tendstoInMeasure {F : ℝ → ℝ}
    (hF : IsNonzeroMeanMomentCdf 2 F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcont_p : ContinuousAt (genInvCdf F) p)
    (hcont_1p : ContinuousAt (genInvCdf F) (1 - p)) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (giniCurve (srsEmpiricalCdf X n ω) p - giniCurve F p) -
        (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, giniInfluenceRV F p (X i ω))
      atTop (fun _ ↦ 0) := by
  have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  have hF1 := hF.to_one
  set μ := cdfMean F
  have hμ : μ ≠ 0 := hF.cdfMean_ne_zero
  set μ_n : ℕ → Ω → ℝ := fun n ω ↦ cdfMean (srsEmpiricalCdf X n ω)
  have hμ_cons : TendstoInMeasure P μ_n atTop (fun _ ↦ μ) :=
    tendstoInMeasure_cdfMean_srsEmpiricalCdf hF1.isMomentCdf hX hindep hFX
  have hE_compl : Tendsto (fun n ↦ P.real {ω | |μ_n n ω - μ| ≤ |μ| / 2}ᶜ) atTop (𝓝 0) := by
    have hc : ∀ n, {ω | |μ_n n ω - μ| ≤ |μ| / 2}ᶜ = {ω | |μ| / 2 < |μ_n n ω - μ|} := by
      intro n; ext ω; simp
    simp_rw [hc]
    exact (tendstoInMeasure_iff_tendsto_measureReal_lt.mp hμ_cons) (|μ| / 2)
      (half_pos (abs_pos.mpr hμ))
  have hLC_p := sqrt_mul_lorenzCurve_srsEmpiricalCdf_sub_tendstoInMeasure hF hX hindep hFX hp
    hcont_p
  have hLC_1p := sqrt_mul_lorenzCurve_srsEmpiricalCdf_sub_tendstoInMeasure hF hX hindep hFX h1p
    hcont_1p
  have hcomb : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (-1 : ℝ) *
          (√(n : ℝ) * (lorenzCurve (srsEmpiricalCdf X n ω) (1 - p) - lorenzCurve F (1 - p)) -
            (-(√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, lorenzInfluenceRV F (1 - p) (X i ω))) +
        (-1 : ℝ) *
          (√(n : ℝ) * (lorenzCurve (srsEmpiricalCdf X n ω) p - lorenzCurve F p) -
            (-(√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, lorenzInfluenceRV F p (X i ω))))
      atTop (fun _ ↦ 0) := by
    have h1 := tendstoInMeasure_add_ric (tendstoInMeasure_const_mul_ric (-1) hLC_1p)
      (tendstoInMeasure_const_mul_ric (-1) hLC_p)
    simpa only [mul_zero, add_zero] using h1
  refine tendstoInMeasure_zero_of_congr_on_event hE_compl ?_ hcomb
  filter_upwards [eventually_ge_atTop 1] with n hn ω hω
  have hμn_ne : cdfMean (srsEmpiricalCdf X n ω) ≠ 0 := by
    intro h0
    change |cdfMean (srsEmpiricalCdf X n ω) - μ| ≤ |μ| / 2 at hω
    rw [h0, zero_sub, abs_neg] at hω
    linarith [abs_pos.mpr hμ]
  have hFn_nz : IsNonzeroMeanMomentCdf 1 (srsEmpiricalCdf X n ω) :=
    isNonzeroMeanMomentCdf_iff.mpr ⟨isMomentCdf_srsEmpiricalCdf X zero_lt_one hn ω, hμn_ne⟩
  rw [giniCurve_eq_one_sub_lorenzCurve hFn_nz hp, giniCurve_eq_one_sub_lorenzCurve hF1 hp]
  simp_rw [giniInfluenceRV_apply]
  rw [Finset.sum_add_distrib]
  generalize lorenzCurve (srsEmpiricalCdf X n ω) (1 - p) = a1
  generalize lorenzCurve F (1 - p) = b1
  generalize lorenzCurve (srsEmpiricalCdf X n ω) p = a2
  generalize lorenzCurve F p = b2
  generalize ∑ i ∈ Finset.range n, lorenzInfluenceRV F (1 - p) (X i ω) = s1
  generalize ∑ i ∈ Finset.range n, lorenzInfluenceRV F p (X i ω) = s2
  ring

/-- Asymptotic normality of `giniCurve (srsEmpiricalCdf X n ω) p` when `IsNonzeroMeanMomentCdf 2 F`
and `genInvCdf F` is continuous at `p` and `1 - p` (`p ∈ Set.Ioo 0 1`). -/
theorem tendstoInDistribution_giniCurve_srsEmpiricalCdf {F : ℝ → ℝ}
    (hF : IsNonzeroMeanMomentCdf 2 F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcont_p : ContinuousAt (genInvCdf F) p)
    (hcont_1p : ContinuousAt (genInvCdf F) (1 - p))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (Var[fun ω ↦ giniInfluenceRV F p (X 0 ω); P]).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (giniCurve (srsEmpiricalCdf X n ω) p - giniCurve F p))
      atTop Z (fun _ ↦ P) P' := by
  have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  have hidentX (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by
      rw [map_eq_stieltjesMeasure_of_cdf_eq hF.isCdf (hX i).aemeasurable (hFX i),
        map_eq_stieltjesMeasure_of_cdf_eq hF.isCdf (hX 0).aemeasurable (hFX 0)]⟩
  let Y : ℕ → Ω → ℝ := fun i ↦ giniInfluenceRV F p ∘ X i
  have hmeas_g := measurable_giniInfluenceRV F p
  rw [show (fun ω ↦ giniInfluenceRV F p (X 0 ω)) = Y 0 from rfl] at hZ
  have hclt0 := tendstoInDistribution_inv_sqrt_mul_sum_sub hZ
    (memLp_two_giniInfluenceRV hF.isMomentCdf (hX 0).aemeasurable (hFX 0) p)
    (hindep.comp (fun _ ↦ giniInfluenceRV F p) (fun _ ↦ hmeas_g))
    (fun i ↦ (hidentX i).comp hmeas_g)
  rw [show ∫ ω, Y 0 ω ∂P = 0 from
    integral_giniInfluenceRV_eq_zero hF.to_one.isMomentCdf (hX 0).aemeasurable (hFX 0) hp]
    at hclt0
  have hY_eq : (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, Y i ω - (n : ℝ) * 0)) =
      fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, giniInfluenceRV F p (X i ω) := by
    ext n ω; dsimp only [Function.comp_apply, Y]; rw [mul_zero, sub_zero]
  rw [hY_eq] at hclt0
  have hY_meas (n : ℕ) : AEMeasurable
      (fun ω ↦ (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, giniInfluenceRV F p (X i ω)) P :=
    ((Finset.measurable_sum _ fun i _ ↦
      show Measurable (fun ω ↦ giniInfluenceRV F p (X i ω)) from
        hmeas_g.comp (hX i)).const_mul _).aemeasurable
  refine (tendstoInDistribution_iff_of_tendstoInMeasure_sub
    (X := fun (n : ℕ) ω ↦ √(n : ℝ) * (giniCurve (srsEmpiricalCdf X n ω) p - giniCurve F p))
    (Y := fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, giniInfluenceRV F p (X i ω))
    (aemeasurable_sqrt_natCast_mul_ric fun n hn ↦ by
      simp_rw [giniCurve_apply]
      have hmeas_mean : Measurable (fun ω ↦ cdfMean (srsEmpiricalCdf X n ω)) := by
        simp_rw [cdfMean_srsEmpiricalCdf X hn]
        exact (Finset.measurable_sum _ fun i _ ↦ hX i).const_mul _
      exact ((hmeas_mean.inv.mul ((measurable_upperLayerInt_eval (isCdf_srsEmpiricalCdf X hn)
          (measurable_srsEmpiricalCdf fun i _ ↦ hX i) h1p).sub
        (measurable_lowerLayerInt_eval (isCdf_srsEmpiricalCdf X hn)
          (measurable_srsEmpiricalCdf fun i _ ↦ hX i) hp))).sub_const _))
    hY_meas
    (sqrt_mul_giniCurve_srsEmpiricalCdf_sub_tendstoInMeasure hF hX hindep hFX hp hcont_p
      hcont_1p)).mpr hclt0

end LorenzAndGiniInference

/-! ### Type I Pareto ($\mathrm{Pareto}(1, 3)$) closed-form curves and joint non-vacuity witness -/

section ParetoIllustrations

private lemma isProbabilityMeasure_pareto_one_three : IsProbabilityMeasure (paretoMeasure 1 3) :=
  isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)

private lemma stieltjesMeasure_cdf_pareto_one_three :
    (isCdf_cdf (paretoMeasure 1 3)).toStieltjesFunction.measure = paretoMeasure 1 3 := by
  have : IsProbabilityMeasure (paretoMeasure 1 3) := isProbabilityMeasure_pareto_one_three
  have : IsProbabilityMeasure (isCdf_cdf (paretoMeasure 1 3)).toStieltjesFunction.measure :=
    (isCdf_cdf (paretoMeasure 1 3)).isProbabilityMeasure_measure
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [← ofReal_cdf, ← ofReal_cdf, (isCdf_cdf (paretoMeasure 1 3)).cdf_measure]

/-- Closed-form quantile function $(1 - p)^{-1/3}$ of `paretoMeasure 1 3` on `Set.Ioo 0 1`. -/
theorem genInvCdf_pareto_one_three {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    genInvCdf (cdf (paretoMeasure 1 3)) p = (1 - p) ^ (-(1 / 3 : ℝ)) := by
  have : IsProbabilityMeasure (paretoMeasure 1 3) := isProbabilityMeasure_pareto_one_three
  set F : ℝ → ℝ := ⇑(cdf (paretoMeasure 1 3))
  have hFc : IsCdf F := isCdf_cdf (paretoMeasure 1 3)
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have h1p_lt : 1 - p < 1 := sub_lt_self 1 hp.1
  set q : ℝ := (1 - p) ^ (-(1 / 3 : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos h1p _
  have hq3 : q ^ (3 : ℝ) = (1 - p)⁻¹ := by
    rw [← Real.rpow_mul h1p.le, show -(1 / 3 : ℝ) * 3 = -1 by norm_num, Real.rpow_neg_one]
  have hq_gt_one : 1 < q := by
    by_contra! hle
    have hle3 : q ^ (3 : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow hq_pos.le hle (by norm_num : (0 : ℝ) ≤ 3)
    have hgt1 : 1 < (1 - p)⁻¹ := one_lt_inv₀ h1p |>.mpr h1p_lt
    linarith
  have hFq : F q = p := by
    dsimp only [F]
    rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one (by norm_num) q,
      ite_eq_right (not_lt.mpr hq_gt_one.le), one_div, Real.inv_rpow hq_pos.le, hq3, inv_inv]
    ring
  refine le_antisymm (hFc.genInvCdf_le_of_le hp.1 hFq.symm.le) ?_
  by_contra! hlt
  have hle_p : p ≤ F (genInvCdf F p) := (hFc.genInvCdf_le_iff hp.1 hp.2).mp le_rfl
  set x := genInvCdf F p
  dsimp only [F] at hle_p
  rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one (by norm_num) x] at hle_p
  split_ifs at hle_p with hx1
  · linarith [hp.1]
  · push Not at hx1
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    have hinv_lt : 1 / q < 1 / x := one_div_lt_one_div_of_lt hx_pos hlt
    have hrpow_lt : (1 / q) ^ (3 : ℝ) < (1 / x) ^ (3 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) hinv_lt (by norm_num)
    have h1q3 : (1 / q) ^ (3 : ℝ) = 1 - p := by
      rw [one_div, Real.inv_rpow hq_pos.le, hq3, inv_inv]
    linarith

/-- Continuity of `genInvCdf (cdf (paretoMeasure 1 3))` at every `p ∈ Set.Ioo 0 1`. -/
theorem continuousAt_genInvCdf_pareto_one_three {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ContinuousAt (genInvCdf (cdf (paretoMeasure 1 3))) p := by
  have hc : ContinuousAt (fun u : ℝ ↦ (1 - u) ^ (-(1 / 3 : ℝ))) p :=
    (continuousAt_const.sub continuousAt_id).rpow continuousAt_const
      (Or.inl (sub_pos.mpr hp.2).ne')
  exact hc.congr (eventually_of_mem (Ioo_mem_nhds hp.1 hp.2) fun u hu ↦
    (genInvCdf_pareto_one_three hu).symm)

/-- The population mean `cdfMean (cdf (paretoMeasure 1 3))` equals `3 / 2`. -/
theorem cdfMean_pareto_one_three : cdfMean (cdf (paretoMeasure 1 3)) = 3 / 2 := by
  have : IsProbabilityMeasure (paretoMeasure 1 3) := isProbabilityMeasure_pareto_one_three
  rw [cdfMean_eq_integral_stieltjes (isCdf_cdf (paretoMeasure 1 3)),
    stieltjesMeasure_cdf_pareto_one_three,
    TauCeti.Probability.integral_id_paretoMeasure zero_lt_one (by norm_num)]
  norm_num

/-- `cdf (paretoMeasure 1 3)` belongs to `IsNonzeroMeanMomentCdf 2`. -/
theorem isNonzeroMeanMomentCdf_two_pareto_one_three :
    IsNonzeroMeanMomentCdf 2 (cdf (paretoMeasure 1 3)) := by
  have : IsProbabilityMeasure (paretoMeasure 1 3) := isProbabilityMeasure_pareto_one_three
  have hFc : IsCdf (cdf (paretoMeasure 1 3)) := isCdf_cdf (paretoMeasure 1 3)
  refine isNonzeroMeanMomentCdf_iff.mpr
    ⟨(isMomentCdf_iff_integrable_abs_rpow zero_lt_two hFc).mpr ?_, ?_⟩
  · rw [stieltjesMeasure_cdf_pareto_one_three]
    simp_rw [Real.rpow_two, sq_abs]
    exact (TauCeti.Probability.integrable_sq_paretoMeasure_iff zero_lt_one (by norm_num)).mpr
      (by norm_num)
  · rw [cdfMean_pareto_one_three]; norm_num

/-- Closed-form upper-layer integral `(3 / 2) * (1 - p) ^ (2 / 3)` for `paretoMeasure 1 3`. -/
theorem upperLayerInt_pareto_one_three {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    upperLayerInt (cdf (paretoMeasure 1 3)) p = (3 / 2 : ℝ) * (1 - p) ^ (2 / 3 : ℝ) := by
  have hcongr : ∫ u in Set.Ioo p 1, genInvCdf (cdf (paretoMeasure 1 3)) u =
      ∫ u in Set.Ioo p 1, (1 - u) ^ (-(1 / 3 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
      genInvCdf_pareto_one_three ⟨hp.1.trans hu.1, hu.2⟩
  rw [upperLayerInt_apply, hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hp.2.le,
    intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v ^ (-(1 / 3 : ℝ))) 1,
    sub_self, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 3 : ℝ)))]
  rw [show (-(1 / 3 : ℝ)) + 1 = (2 / 3 : ℝ) by norm_num,
    Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), sub_zero]
  ring

/-- Closed-form lower-layer integral `(3 / 2) * (1 - (1 - p) ^ (2 / 3))` for `paretoMeasure 1 3`. -/
theorem lowerLayerInt_pareto_one_three {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    lowerLayerInt (cdf (paretoMeasure 1 3)) p = (3 / 2 : ℝ) * (1 - (1 - p) ^ (2 / 3 : ℝ)) := by
  have hpart := lowerLayerInt_add_upperLayerInt_eq_cdfMean
    isNonzeroMeanMomentCdf_two_pareto_one_three.to_one.isMomentCdf hp
  rw [cdfMean_pareto_one_three, upperLayerInt_pareto_one_three hp] at hpart
  linarith

/-- Closed-form upside TVaR `(3 / 2) * (1 - p) ^ (-(1 / 3))` for `paretoMeasure 1 3`. -/
theorem upsideTVaR_pareto_one_three {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    upsideTVaR (cdf (paretoMeasure 1 3)) p = (3 / 2 : ℝ) * (1 - p) ^ (-(1 / 3 : ℝ)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  rw [upsideTVaR_apply, upperLayerInt_pareto_one_three hp, ← Real.rpow_neg_one (1 - p)]
  calc (1 - p) ^ (-1 : ℝ) * ((3 / 2 : ℝ) * (1 - p) ^ (2 / 3 : ℝ))
      = (3 / 2 : ℝ) * ((1 - p) ^ (-1 : ℝ) * (1 - p) ^ (2 / 3 : ℝ)) := by ring
    _ = (3 / 2 : ℝ) * (1 - p) ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add h1p]; norm_num

/-- Closed-form downside TV@R `p⁻¹ * (3 / 2) * (1 - (1 - p) ^ (2 / 3))` for `paretoMeasure 1 3`. -/
theorem downsideTVaR_pareto_one_three {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    downsideTVaR (cdf (paretoMeasure 1 3)) p =
      p⁻¹ * (3 / 2 : ℝ) * (1 - (1 - p) ^ (2 / 3 : ℝ)) := by
  rw [downsideTVaR_apply, lowerLayerInt_pareto_one_three hp, mul_assoc]

/-- Closed-form Lorenz curve `1 - (1 - p) ^ (2 / 3)` for `paretoMeasure 1 3`. -/
theorem lorenzCurve_pareto_one_three {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    lorenzCurve (cdf (paretoMeasure 1 3)) p = 1 - (1 - p) ^ (2 / 3 : ℝ) := by
  rw [lorenzCurve_apply, cdfMean_pareto_one_three, lowerLayerInt_pareto_one_three hp]
  ring

/-- Closed-form Gini curve `(1 - p) ^ (2 / 3) + p ^ (2 / 3) - 1` for `paretoMeasure 1 3`. -/
theorem giniCurve_pareto_one_three {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    giniCurve (cdf (paretoMeasure 1 3)) p = (1 - p) ^ (2 / 3 : ℝ) + p ^ (2 / 3 : ℝ) - 1 := by
  have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  rw [giniCurve_eq_one_sub_lorenzCurve isNonzeroMeanMomentCdf_two_pareto_one_three.to_one hp,
    lorenzCurve_pareto_one_three h1p, lorenzCurve_pareto_one_three hp, sub_sub_cancel 1 p]
  ring

/-- Joint intended-domain non-vacuity witness on
`Measure.infinitePi (fun _ : ℕ ↦ paretoMeasure 1 3)` instantiating all hypotheses of the SRS upside
TVaR, downside TV@R, Lorenz, and Gini consistency, bias, and asymptotic normality theorems
simultaneously. -/
theorem exists_pareto_one_three_joint_srs_witness :
    let ν : Measure ℝ := paretoMeasure 1 3
    let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    let F : ℝ → ℝ := ⇑(cdf ν)
    have : IsProbabilityMeasure ν := isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
    IsProbabilityMeasure P₀ ∧
      (∀ i, Measurable (X i)) ∧
      iIndepFun X P₀ ∧
      (∀ i x, P₀.real {ω | X i ω ≤ x} = F x) ∧
      IsNonzeroMeanMomentCdf 2 F ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        ContinuousAt (genInvCdf F) p ∧
        ContinuousAt (genInvCdf F) (1 - p) ∧
        TendstoInMeasure P₀ (fun n ω ↦ lorenzCurve (srsEmpiricalCdf X n ω) p) atTop
          (fun _ ↦ 1 - (1 - p) ^ (2 / 3 : ℝ)) ∧
        TendstoInMeasure P₀ (fun n ω ↦ giniCurve (srsEmpiricalCdf X n ω) p) atTop
          (fun _ ↦ (1 - p) ^ (2 / 3 : ℝ) + p ^ (2 / 3 : ℝ) - 1) := by
  intro ν P₀ X F _
  have hX_meas : ∀ i, Measurable (X i) := measurable_pi_apply
  have hX_indep : iIndepFun X P₀ := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)
  have hFX (i : ℕ) (x : ℝ) : P₀.real {ω | X i ω ≤ x} = F x := by
    have heval : P₀.map (X i) = ν := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).map_eq
    change P₀.real (X i ⁻¹' Set.Iic x) = cdf ν x
    rw [cdf_eq_real, ← heval, Measure.real_def, Measure.real_def,
      Measure.map_apply (hX_meas i) measurableSet_Iic]
  have hF2 : IsNonzeroMeanMomentCdf 2 F := isNonzeroMeanMomentCdf_two_pareto_one_three
  refine ⟨inferInstance, hX_meas, hX_indep, hFX, hF2, fun p hp ↦ ?_⟩
  have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  refine ⟨continuousAt_genInvCdf_pareto_one_three hp,
    continuousAt_genInvCdf_pareto_one_three h1p, ?_, ?_⟩
  · rw [← lorenzCurve_pareto_one_three hp]
    exact tendstoInMeasure_lorenzCurve_srsEmpiricalCdf hF2.to_one hX_meas hX_indep hFX hp
  · rw [← giniCurve_pareto_one_three hp]
    exact tendstoInMeasure_giniCurve_srsEmpiricalCdf hF2.to_one hX_meas hX_indep hFX hp

end ParetoIllustrations

end Papers.arxiv_2501_17722
