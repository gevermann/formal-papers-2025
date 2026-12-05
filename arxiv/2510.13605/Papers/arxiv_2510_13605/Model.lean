module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexsandro A. Ferreira, Gauss M. Cordeiro,
   "The generalized Marshall-Olkin Lomax distribution with applications to AIDS and COVID-19
   data", arXiv:2510.13605v1, https://arxiv.org/abs/2510.13605. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Distortion
public import PaperLib.Statistics.Survival.HazardAging
public import TauCeti.Probability.Distributions.GeneralizedPareto.Hazard

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Cdf.Density

/-!
# The Generalized Marshall–Olkin Lomax (GMOL) Distribution

This module formalizes the foundational distribution theory of the generalized Marshall–Olkin
Lomax (GMOL) family from Ferreira and Cordeiro (`arXiv:2510.13605v1`) in Lean with standard
axioms:

1. **Generalized Marshall–Olkin (GMO) distortion and generator**: the rational unit-interval
   distortion `gmoDistortion`, its survival factorization `one_sub_gmoDistortion`, derivative
   `hasDerivAt_gmoDistortion`, strict monotonicity on `[0, 1]`, `ProbabilityTheory.IsDistortionFun`
   witness, open unit-interval bijection, and induced generated cumulative distribution and density
   operators `gmoCdf` and `gmoPdf`.
2. **Baseline Lomax distribution**: the cumulative distribution `lomaxCdf`, density `lomaxPdf`, and
   real Borel law `lomaxMeasure`, together with exact bridges `lomaxPdf_eq_generalizedParetoPDFReal`
   and `lomaxMeasure_eq_generalizedParetoMeasure` to `TauCeti`'s generalized Pareto family at scale
   `β / τ` and shape `1 / τ`, yielding normalization, `ProbabilityTheory.cdf`, survival, and hazard
   rate `τ / (β + x)`.
3. **GMOL distribution**: the cumulative distribution `gmolCdf`, repaired probability density
   `gmolPdf`, repaired hazard rate `gmolHrf`, and real Borel probability measure `gmolMeasure`,
   with derivative chain rule, unit-integral normalization, `ProbabilityTheory.cdf` recovery,
   survival identities, and agreement of `ProbabilityTheory.hazardRate (gmolMeasure α lam τ β)`
   with `gmolHrf`.
4. **Special submodels, statement-discrepancy counterexamples, and intended-domain non-vacuity**:
   the Marshall–Olkin Lomax (`lam = 1`), transmuted Lomax (`α = 1`, with sharp characterization
   `lam ∈ [0, 2]`), M-Lomax (`α = 1 / 2`, `lam = 1`), and baseline Lomax (`α = 1`, `lam = 1`)
   reductions; concrete counterexamples documenting three typographical/domain discrepancies in
   the compiled preprint; and a joint non-vacuity witness at the non-degenerate parameter vector
   `(α, lam, τ, β) = (1 / 5, 3 / 5, 1 / 2, 4 / 5)`.

## Main declarations

* `Papers.«arxiv-2510.13605».gmoDistortion`, `Papers.«arxiv-2510.13605».gmoCdf`,
  `Papers.«arxiv-2510.13605».gmoPdf`: GMO rational distortion and generated CDF/PDF operators.
* `Papers.«arxiv-2510.13605».lomaxCdf`, `Papers.«arxiv-2510.13605».lomaxPdf`,
  `Papers.«arxiv-2510.13605».lomaxMeasure`: baseline Lomax CDF, PDF, and measure bridged to
  `TauCeti.Probability.generalizedParetoMeasure`.
* `Papers.«arxiv-2510.13605».gmolCdf`, `Papers.«arxiv-2510.13605».gmolPdf`,
  `Papers.«arxiv-2510.13605».gmolHrf`, `Papers.«arxiv-2510.13605».gmolMeasure`: GMOL CDF, PDF,
  hazard rate function, and probability measure on `ℝ`.
* `Papers.«arxiv-2510.13605».isCdf_gmolCdf_one_iff`,
  `Papers.«arxiv-2510.13605».gmolPdf_unbracketed_ne_deriv`,
  `Papers.«arxiv-2510.13605».gmolHrf_printed_ne_hazard`,
  `Papers.«arxiv-2510.13605».gmolCdf_one_neg_half_neg`,
  `Papers.«arxiv-2510.13605».gmol_table1_scenario1_nonvacuity`: sharp transmuted-Lomax range,
  source-discrepancy counterexamples, and non-degenerate intended-domain witness.

## Source correspondence

Cited from `GMOL.tex` (`arXiv:2510.13605v1`, Section 2
`\label{sec2}`):
* `\label{MGOcdf}` (lines 87–91): `gmoDistortion`, `gmoDistortion_denom_pos`,
  `gmoDistortion_deriv_num_pos`, `gmoDistortion_deriv_pos`, `gmoCdf`, `gmoPdf`,
  `isDistortionFun_gmoDistortion`, `isCdf_gmoCdf`, `hasDerivAt_gmoCdf`.
* `\label{Lomaxcdf}`, `\label{Lomaxpdf}` (lines 93–101): `lomaxCdf`, `lomaxPdf`, `lomaxMeasure`,
  `lomaxPdf_eq_generalizedParetoPDFReal`, `lomaxMeasure_eq_generalizedParetoMeasure`,
  `cdf_lomaxMeasure`, `hazardRate_lomaxMeasure`.
* Unnumbered GMOL CDF display and `\label{GMOLpdf}` with accompanying HRF display (lines 103–116):
  `gmolCdf`, `gmolPdf`, `gmolHrf`, `gmolMeasure`, `gmolCdf_of_pos`, `hasDerivAt_gmolCdf`,
  `integral_gmolPdf_eq_one`, `isProbabilityMeasure_gmolMeasure`, `cdf_gmolMeasure`,
  `gmolHrf_eq_div_survival`, `hazardRate_gmolMeasure`.
* Special submodels (lines 117–118): `gmolCdf_lam_one`, `gmolPdf_lam_one`, `gmolHrf_lam_one`,
  `gmolCdf_alpha_one`, `gmolPdf_alpha_one`, `isCdf_gmolCdf_one_iff`, `gmolCdf_half_one`,
  `gmolCdf_one_one`, `gmolPdf_one_one`, `gmolHrf_one_one`, `gmolMeasure_one_one`.
* Simulation parameter scenario 1 in `\label{TB1GMOL}` (line 327):
  `gmol_table1_scenario1_nonvacuity`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2510_13605

/-! ### 1. Generalized Marshall–Olkin (GMO) distortion and generator -/

section GmoGenerator

/-- The generalized Marshall–Olkin rational distortion function
`(lam * u + (1 - lam) * u ^ 2) / (α + (1 - α) * u)` on `ℝ`. -/
def gmoDistortion (α lam u : ℝ) : ℝ :=
  (lam * u + (1 - lam) * u ^ 2) / (α + (1 - α) * u)

/-- Definitional unfolding of `gmoDistortion`. -/
theorem gmoDistortion_def (α lam u : ℝ) :
    gmoDistortion α lam u = (lam * u + (1 - lam) * u ^ 2) / (α + (1 - α) * u) := by
  rfl

/-- At `u = 0` with `α ≠ 0`, `gmoDistortion α lam 0 = 0`. -/
@[simp, grind =]
theorem gmoDistortion_zero {α lam : ℝ} (hα : α ≠ 0) : gmoDistortion α lam 0 = 0 := by
  rw [gmoDistortion_def, div_eq_iff (by simpa using hα)]
  ring

/-- At `u = 1`, `gmoDistortion α lam 1 = 1` for all real parameters `α` and `lam`. -/
@[simp, grind =]
theorem gmoDistortion_one (α lam : ℝ) : gmoDistortion α lam 1 = 1 := by
  rw [gmoDistortion_def]
  ring

private lemma gmoDistortion_denom_pos_of_nonneg {α u : ℝ} (hα : α ∈ Set.Ioc 0 1) (hu : 0 ≤ u) :
    0 < α + (1 - α) * u := by
  nlinarith [hα.1, hα.2, mul_nonneg (sub_nonneg.mpr hα.2) hu]

/-- For `α ∈ (0, 1]` and `u ∈ [0, 1]`, the GMO denominator `α + (1 - α) * u` is strictly
positive. -/
theorem gmoDistortion_denom_pos {α u : ℝ} (hα : α ∈ Set.Ioc 0 1) (hu : u ∈ Set.Icc 0 1) :
    0 < α + (1 - α) * u :=
  gmoDistortion_denom_pos_of_nonneg hα hu.1

/-- Factored survival complement `1 - gmoDistortion α lam u` away from denominator zeros. -/
theorem one_sub_gmoDistortion {α lam u : ℝ} (hd : α + (1 - α) * u ≠ 0) :
    1 - gmoDistortion α lam u =
      (1 - u) * (α + (1 - lam) * u) / (α + (1 - α) * u) := by
  rw [gmoDistortion_def, one_sub_div hd]
  congr 1
  ring

/-- Derivative of `gmoDistortion α lam` at any point `u` where `α + (1 - α) * u ≠ 0`. -/
theorem hasDerivAt_gmoDistortion {α lam u : ℝ} (hd : α + (1 - α) * u ≠ 0) :
    HasDerivAt (gmoDistortion α lam)
      (((1 - α) * (1 - lam) * u ^ 2 + 2 * α * (1 - lam) * u + α * lam) /
        (α + (1 - α) * u) ^ 2) u := by
  have hnum : HasDerivAt (fun t : ℝ ↦ lam * t + (1 - lam) * t ^ 2)
      (lam * 1 + (1 - lam) * (2 * u ^ (2 - 1) * 1)) u :=
    ((hasDerivAt_id u).const_mul lam).add (((hasDerivAt_id u).pow 2).const_mul (1 - lam))
  have hden : HasDerivAt (fun t : ℝ ↦ α + (1 - α) * t) ((1 - α) * 1) u :=
    ((hasDerivAt_id u).const_mul (1 - α)).const_add α
  exact (hnum.div hden hd).congr_deriv (by ring)

/-- For `α ∈ (0, 1]`, `lam ∈ [0, 1]`, and `u > 0`, the quadratic numerator in the derivative of
`gmoDistortion` is strictly positive. -/
theorem gmoDistortion_deriv_num_pos {α lam u : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hu : 0 < u) :
    0 < (1 - α) * (1 - lam) * u ^ 2 + 2 * α * (1 - lam) * u + α * lam := by
  have hsq : 0 ≤ (1 - α) * (1 - lam) * u ^ 2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) (sub_nonneg.mpr hlam.2)) (sq_nonneg u)
  have hlin : 0 < 2 * (1 - lam) * u + lam := by
    nlinarith [hlam.1, hlam.2, hu]
  nlinarith [hα.1, mul_pos hα.1 hlin]

/-- Strict positivity of the derivative expression of `gmoDistortion α lam` on `Set.Ioo 0 1` when
`α ∈ (0, 1]` and `lam ∈ [0, 1]`. -/
theorem gmoDistortion_deriv_pos {α lam u : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hu : u ∈ Set.Ioo 0 1) :
    0 < ((1 - α) * (1 - lam) * u ^ 2 + 2 * α * (1 - lam) * u + α * lam) /
      (α + (1 - α) * u) ^ 2 :=
  div_pos (gmoDistortion_deriv_num_pos hα hlam hu.1)
    (sq_pos_of_pos (gmoDistortion_denom_pos_of_nonneg hα hu.1.le))

/-- Continuity of `gmoDistortion α lam` on `Set.Icc 0 1` for `α ∈ (0, 1]`. -/
theorem continuousOn_gmoDistortion {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (lam : ℝ) :
    ContinuousOn (gmoDistortion α lam) (Set.Icc 0 1) := by
  rw [funext (gmoDistortion_def α lam)]
  exact ContinuousOn.div (by fun_prop) (by fun_prop)
    fun u hu ↦ (gmoDistortion_denom_pos hα hu).ne'

/-- Strict monotonicity of `gmoDistortion α lam` on `Set.Icc 0 1` for `α ∈ (0, 1]` and
`lam ∈ [0, 1]`. -/
theorem strictMonoOn_gmoDistortion {α lam : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) :
    StrictMonoOn (gmoDistortion α lam) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuousOn_gmoDistortion hα lam) ?_
  rw [interior_Icc]
  intro u hu
  rw [(hasDerivAt_gmoDistortion (gmoDistortion_denom_pos_of_nonneg hα hu.1.le).ne').deriv]
  exact gmoDistortion_deriv_pos hα hlam hu

/-- For `α ∈ (0, 1]` and `lam ∈ [0, 1]`, `gmoDistortion α lam` is a univariate probability
distortion function on `[0, 1]`. -/
theorem isDistortionFun_gmoDistortion {α lam : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) :
    ProbabilityTheory.IsDistortionFun (gmoDistortion α lam) where
  continuousOn := continuousOn_gmoDistortion hα lam
  monotoneOn := (strictMonoOn_gmoDistortion hα hlam).monotoneOn
  map_zero := gmoDistortion_zero hα.1.ne'
  map_one := gmoDistortion_one α lam

/-- For `α ∈ (0, 1]`, `lam ∈ [0, 1]`, and `u ∈ (0, 1)`, `gmoDistortion α lam u ∈ (0, 1)`. -/
theorem gmoDistortion_mem_Ioo {α lam u : ℝ} (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1)
    (hu : u ∈ Set.Ioo 0 1) :
    gmoDistortion α lam u ∈ Set.Ioo 0 1 := by
  have hmono := strictMonoOn_gmoDistortion hα hlam
  have hu_Icc : u ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self hu
  refine ⟨?_, ?_⟩
  · simpa only [gmoDistortion_zero hα.1.ne'] using hmono ⟨le_rfl, zero_le_one⟩ hu_Icc hu.1
  · simpa only [gmoDistortion_one α lam] using hmono hu_Icc ⟨zero_le_one, le_rfl⟩ hu.2

/-- For `α ∈ (0, 1]` and `lam ∈ [0, 1]`, `gmoDistortion α lam` restricts to a bijection from
`Set.Ioo 0 1` onto `Set.Ioo 0 1`. -/
theorem bijOn_gmoDistortion_Ioo {α lam : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) :
    Set.BijOn (gmoDistortion α lam) (Set.Ioo 0 1) (Set.Ioo 0 1) := by
  refine ⟨fun u hu ↦ gmoDistortion_mem_Ioo hα hlam hu,
    ((strictMonoOn_gmoDistortion hα hlam).mono Set.Ioo_subset_Icc_self).injOn, ?_⟩
  have hivt := intermediate_value_Ioo (zero_le_one' ℝ) (continuousOn_gmoDistortion hα lam)
  rwa [gmoDistortion_zero hα.1.ne', gmoDistortion_one α lam] at hivt

/-- Cumulative distribution function generated from a baseline `G : ℝ → ℝ` by the GMO distortion
with parameters `α` and `lam`. -/
def gmoCdf (α lam : ℝ) (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  gmoDistortion α lam (G x)

/-- Function-level unfolding of `gmoCdf`. -/
theorem gmoCdf_def (α lam : ℝ) (G : ℝ → ℝ) :
    gmoCdf α lam G = fun x ↦ gmoDistortion α lam (G x) := by
  rfl

/-- Pointwise evaluation of `gmoCdf`. -/
@[simp, grind =]
theorem gmoCdf_apply (α lam : ℝ) (G : ℝ → ℝ) (x : ℝ) :
    gmoCdf α lam G x = gmoDistortion α lam (G x) := by
  rfl

/-- Probability density function associated with `gmoCdf α lam G` for baseline CDF `G` and
baseline density `g`. -/
def gmoPdf (α lam : ℝ) (G g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((1 - α) * (1 - lam) * G x ^ 2 + 2 * α * (1 - lam) * G x + α * lam) * g x /
    (α + (1 - α) * G x) ^ 2

/-- Function-level unfolding of `gmoPdf`. -/
theorem gmoPdf_def (α lam : ℝ) (G g : ℝ → ℝ) :
    gmoPdf α lam G g = fun x ↦
      ((1 - α) * (1 - lam) * G x ^ 2 + 2 * α * (1 - lam) * G x + α * lam) * g x /
        (α + (1 - α) * G x) ^ 2 := by
  rfl

/-- Pointwise evaluation of `gmoPdf`. -/
@[simp, grind =]
theorem gmoPdf_apply (α lam : ℝ) (G g : ℝ → ℝ) (x : ℝ) :
    gmoPdf α lam G g x =
      ((1 - α) * (1 - lam) * G x ^ 2 + 2 * α * (1 - lam) * G x + α * lam) * g x /
        (α + (1 - α) * G x) ^ 2 := by
  rfl

/-- If `G` is a cumulative distribution function, `α ∈ (0, 1]`, and `lam ∈ [0, 1]`, then
`gmoCdf α lam G` is a cumulative distribution function. -/
theorem isCdf_gmoCdf {G : ℝ → ℝ} {α lam : ℝ} (hG : ProbabilityTheory.IsCdf G)
    (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1) :
    ProbabilityTheory.IsCdf (gmoCdf α lam G) :=
  hG.comp_isDistortionFun (isDistortionFun_gmoDistortion hα hlam)

/-- Chain-rule derivative of `gmoCdf α lam G` at `x` when `G` has derivative `g x` at `x` and
`α + (1 - α) * G x ≠ 0`. -/
theorem hasDerivAt_gmoCdf {α lam : ℝ} {G g : ℝ → ℝ} {x : ℝ}
    (hG : HasDerivAt G (g x) x) (hd : α + (1 - α) * G x ≠ 0) :
    HasDerivAt (gmoCdf α lam G) (gmoPdf α lam G g x) x :=
  ((hasDerivAt_gmoDistortion hd).comp x hG).congr_deriv (div_mul_eq_mul_div _ _ _)

end GmoGenerator

/-! ### 2. Baseline Lomax distribution and `TauCeti` generalized Pareto bridge -/

section Lomax

/-- Cumulative distribution function of the baseline Lomax distribution with shape `τ` and scale
`β`, equal to `1 - (β * (β + x)⁻¹) ^ τ` for `x > 0` and `0` for `x ≤ 0`. -/
def lomaxCdf (τ β x : ℝ) : ℝ :=
  if 0 < x then 1 - (β * (β + x)⁻¹) ^ τ else 0

/-- Definitional unfolding of `lomaxCdf`. -/
theorem lomaxCdf_def (τ β x : ℝ) :
    lomaxCdf τ β x = if 0 < x then 1 - (β * (β + x)⁻¹) ^ τ else 0 := by
  rfl

/-- Evaluation of `lomaxCdf` on the positive half-line `(0, ∞)`. -/
@[simp, grind =]
theorem lomaxCdf_of_pos {τ β x : ℝ} (hx : 0 < x) :
    lomaxCdf τ β x = 1 - (β * (β + x)⁻¹) ^ τ := by
  rw [lomaxCdf_def, ite_eq_left hx]

/-- Evaluation of `lomaxCdf` on the nonpositive half-line `(-∞, 0]`. -/
@[simp, grind =]
theorem lomaxCdf_of_nonpos {τ β x : ℝ} (hx : x ≤ 0) : lomaxCdf τ β x = 0 := by
  rw [lomaxCdf_def, ite_eq_right (not_lt.mpr hx)]

/-- At the origin, `lomaxCdf τ β 0 = 0`. -/
theorem lomaxCdf_zero (τ β : ℝ) : lomaxCdf τ β 0 = 0 :=
  lomaxCdf_of_nonpos le_rfl

/-- On `(0, ∞)` with `τ > 0` and `β > 0`, `lomaxCdf τ β x` lies strictly inside `(0, 1)`. -/
theorem lomaxCdf_mem_Ioo {τ β x : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (hx : 0 < x) :
    lomaxCdf τ β x ∈ Set.Ioo 0 1 := by
  rw [lomaxCdf_of_pos hx]
  have hbx : 0 < β + x := add_pos hβ hx
  have hrat_pos : 0 < β * (β + x)⁻¹ := mul_pos hβ (inv_pos.mpr hbx)
  have hrat_lt : β * (β + x)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hbx]
    linarith
  have hrpow_pos : 0 < (β * (β + x)⁻¹) ^ τ := Real.rpow_pos_of_pos hrat_pos τ
  have hrpow_lt : (β * (β + x)⁻¹) ^ τ < 1 := Real.rpow_lt_one hrat_pos.le hrat_lt hτ
  exact ⟨by linarith, by linarith⟩

/-- For `τ > 0` and `β > 0`, `lomaxCdf τ β` is everywhere nonnegative on `ℝ`. -/
theorem lomaxCdf_nonneg {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (x : ℝ) : 0 ≤ lomaxCdf τ β x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [lomaxCdf_of_nonpos hx]
  · exact (lomaxCdf_mem_Ioo hτ hβ hx).1.le

/-- For `τ > 0` and `β > 0`, `lomaxCdf τ β x < 1` at every real `x`. -/
theorem lomaxCdf_lt_one {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (x : ℝ) : lomaxCdf τ β x < 1 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [lomaxCdf_of_nonpos hx]
    exact zero_lt_one
  · exact (lomaxCdf_mem_Ioo hτ hβ hx).2

/-- Survival complement `1 - lomaxCdf τ β x = (β * (β + x)⁻¹) ^ τ` for `x > 0`. -/
theorem one_sub_lomaxCdf_of_pos {τ β x : ℝ} (hx : 0 < x) :
    1 - lomaxCdf τ β x = (β * (β + x)⁻¹) ^ τ := by
  rw [lomaxCdf_of_pos hx, sub_sub_cancel]

/-- Quotient power form `1 - lomaxCdf τ β x = β ^ τ / (β + x) ^ τ` for `β > 0` and `x > 0`. -/
theorem one_sub_lomaxCdf_eq_div_of_pos {τ β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    1 - lomaxCdf τ β x = β ^ τ / (β + x) ^ τ := by
  rw [one_sub_lomaxCdf_of_pos hx, ← div_eq_mul_inv, Real.div_rpow hβ.le (add_pos hβ hx).le]

/-- Explicit quantile evaluation of `lomaxCdf τ β` at `β * ((1 - u) ^ (-1 / τ) - 1)` for
`u ∈ (0, 1)`. -/
theorem lomaxCdf_inv_of_mem_Ioo {τ β u : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (hu : u ∈ Set.Ioo 0 1) :
    0 < β * ((1 - u) ^ (-1 / τ) - 1) ∧
      lomaxCdf τ β (β * ((1 - u) ^ (-1 / τ) - 1)) = u := by
  have hu1_pos : 0 < 1 - u := sub_pos.mpr hu.2
  have hu1_lt : 1 - u < 1 := by linarith [hu.1]
  have hrpow_gt : 1 < (1 - u) ^ (-1 / τ) := by
    rw [neg_div, Real.rpow_neg hu1_pos.le, one_lt_inv₀ (Real.rpow_pos_of_pos hu1_pos _)]
    exact Real.rpow_lt_one hu1_pos.le hu1_lt (one_div_pos.mpr hτ)
  have hx : 0 < β * ((1 - u) ^ (-1 / τ) - 1) := mul_pos hβ (sub_pos.mpr hrpow_gt)
  refine ⟨hx, ?_⟩
  rw [lomaxCdf_of_pos hx]
  have hsum : β + β * ((1 - u) ^ (-1 / τ) - 1) = β * (1 - u) ^ (-1 / τ) := by ring
  have hA_ne : (1 - u) ^ (-1 / τ) ≠ 0 := (Real.rpow_pos_of_pos hu1_pos _).ne'
  have hrat : β * (β + β * ((1 - u) ^ (-1 / τ) - 1))⁻¹ = ((1 - u) ^ (-1 / τ))⁻¹ := by
    rw [hsum]
    field_simp
  rw [hrat, neg_div, Real.rpow_neg hu1_pos.le, inv_inv, ← Real.rpow_mul hu1_pos.le,
    one_div_mul_cancel hτ.ne', Real.rpow_one, sub_sub_cancel]

/-- Probability density function of the baseline Lomax distribution with shape `τ` and scale `β`,
equal to `τ * β ^ τ / (β + x) ^ (τ + 1)` for `x > 0` and `0` for `x ≤ 0`. -/
def lomaxPdf (τ β x : ℝ) : ℝ :=
  if 0 < x then τ * β ^ τ / (β + x) ^ (τ + 1) else 0

/-- Definitional unfolding of `lomaxPdf`. -/
theorem lomaxPdf_def (τ β x : ℝ) :
    lomaxPdf τ β x = if 0 < x then τ * β ^ τ / (β + x) ^ (τ + 1) else 0 := by
  rfl

/-- Evaluation of `lomaxPdf` on `(0, ∞)`. -/
@[simp, grind =]
theorem lomaxPdf_of_pos {τ β x : ℝ} (hx : 0 < x) :
    lomaxPdf τ β x = τ * β ^ τ / (β + x) ^ (τ + 1) := by
  rw [lomaxPdf_def, ite_eq_left hx]

/-- Evaluation of `lomaxPdf` on `(-∞, 0]`. -/
@[simp, grind =]
theorem lomaxPdf_of_nonpos {τ β x : ℝ} (hx : x ≤ 0) : lomaxPdf τ β x = 0 := by
  rw [lomaxPdf_def, ite_eq_right (not_lt.mpr hx)]

/-- Strict positivity of `lomaxPdf τ β x` for `τ > 0`, `β > 0`, and `x > 0`. -/
theorem lomaxPdf_pos {τ β x : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (hx : 0 < x) :
    0 < lomaxPdf τ β x := by
  rw [lomaxPdf_of_pos hx]
  exact div_pos (mul_pos hτ (Real.rpow_pos_of_pos hβ τ))
    (Real.rpow_pos_of_pos (add_pos hβ hx) (τ + 1))

/-- Nonnegativity of `lomaxPdf τ β` everywhere on `ℝ` for `τ > 0` and `β > 0`. -/
theorem lomaxPdf_nonneg {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (x : ℝ) : 0 ≤ lomaxPdf τ β x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [lomaxPdf_of_nonpos hx]
  · exact (lomaxPdf_pos hτ hβ hx).le

/-- Borel measurability of `lomaxPdf τ β`. -/
@[fun_prop]
theorem measurable_lomaxPdf (τ β : ℝ) : Measurable (lomaxPdf τ β) := by
  rw [funext (lomaxPdf_def τ β)]
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- Continuity of `lomaxPdf τ β` at every `x > 0` when `β > 0`. -/
theorem continuousAt_lomaxPdf {τ β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    ContinuousAt (lomaxPdf τ β) x := by
  have heq : lomaxPdf τ β =ᶠ[𝓝 x] fun t ↦ τ * β ^ τ / (β + t) ^ (τ + 1) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using lomaxPdf_of_pos ht
  refine ContinuousAt.congr_of_eventuallyEq ?_ heq
  have hbx : 0 < β + x := add_pos hβ hx
  exact continuousAt_const.div
    ((continuousAt_const.add continuousAt_id).rpow continuousAt_const (Or.inl hbx.ne'))
    (Real.rpow_pos_of_pos hbx (τ + 1)).ne'

/-- Continuity of `lomaxPdf τ β` on `Set.Ioi 0` when `β > 0`. -/
theorem continuousOn_lomaxPdf_Ioi {τ β : ℝ} (hβ : 0 < β) :
    ContinuousOn (lomaxPdf τ β) (Set.Ioi 0) :=
  fun _ hx ↦ (continuousAt_lomaxPdf hβ hx).continuousWithinAt

/-- Power-weighted Lomax density identity `(k + 1) * lomaxPdf τ β x * (1 - lomaxCdf τ β x) ^ k =
lomaxPdf ((k + 1) * τ) β x` for `β > 0`, real `τ`, `k : ℕ`, and all `x : ℝ`. -/
theorem lomaxPdf_mul_one_sub_lomaxCdf_pow {β : ℝ} (hβ : 0 < β) (τ : ℝ) (k : ℕ) (x : ℝ) :
    ((k : ℝ) + 1) * lomaxPdf τ β x * (1 - lomaxCdf τ β x) ^ k =
      lomaxPdf (((k : ℝ) + 1) * τ) β x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [lomaxPdf_of_nonpos hx, lomaxPdf_of_nonpos hx, mul_zero, zero_mul]
  · have hbx : 0 < β + x := add_pos hβ hx
    rw [lomaxPdf_of_pos hx, lomaxPdf_of_pos hx, one_sub_lomaxCdf_eq_div_of_pos hβ hx, div_pow,
      ← Real.rpow_mul_natCast hβ.le, ← Real.rpow_mul_natCast hbx.le]
    have hnum_pow : β ^ τ * β ^ (τ * (k : ℝ)) = β ^ (((k : ℝ) + 1) * τ) := by
      rw [← Real.rpow_add hβ]
      congr 1
      ring
    have hden_pow : (β + x) ^ (τ + 1) * (β + x) ^ (τ * (k : ℝ)) =
        (β + x) ^ (((k : ℝ) + 1) * τ + 1) := by
      rw [← Real.rpow_add hbx]
      congr 1
      ring
    calc
      ((k : ℝ) + 1) * (τ * β ^ τ / (β + x) ^ (τ + 1)) *
          (β ^ (τ * (k : ℝ)) / (β + x) ^ (τ * (k : ℝ)))
        = (((k : ℝ) + 1) * τ) * (β ^ τ * β ^ (τ * (k : ℝ))) /
            ((β + x) ^ (τ + 1) * (β + x) ^ (τ * (k : ℝ))) := by ring
      _ = (((k : ℝ) + 1) * τ) * β ^ (((k : ℝ) + 1) * τ) /
            (β + x) ^ (((k : ℝ) + 1) * τ + 1) := by rw [hnum_pow, hden_pow]

/-- Real Borel measure on `ℝ` with density `lomaxPdf τ β` with respect to Lebesgue measure. -/
def lomaxMeasure (τ β : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (lomaxPdf τ β x)

/-- Definitional unfolding of `lomaxMeasure`. -/
theorem lomaxMeasure_def (τ β : ℝ) :
    lomaxMeasure τ β = volume.withDensity fun x ↦ ENNReal.ofReal (lomaxPdf τ β x) := by
  rfl

/-- Exact bridge identifying `lomaxPdf τ β` with `TauCeti`'s generalized Pareto real density at
scale `β / τ` and positive shape `1 / τ`. -/
theorem lomaxPdf_eq_generalizedParetoPDFReal {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) :
    lomaxPdf τ β = TauCeti.Probability.generalizedParetoPDFReal (β / τ) (1 / τ) := by
  ext x
  rcases le_or_gt x 0 with hx | hx
  · rw [lomaxPdf_of_nonpos hx, TauCeti.Probability.generalizedParetoPDFReal_of_nonpos hx]
  · have hs : 0 < β / τ := div_pos hβ hτ
    have hξ : (1 / τ : ℝ) ≠ 0 := one_div_ne_zero hτ.ne'
    have hbx : 0 < β + x := add_pos hβ hx
    have hbase : 1 + 1 / τ * x / (β / τ) = (β + x) / β := by
      field_simp
    have hb : 0 < 1 + 1 / τ * x / (β / τ) := hbase ▸ div_pos hbx hβ
    rw [lomaxPdf_of_pos hx,
      TauCeti.Probability.generalizedParetoPDFReal_of_shape_ne_zero hs hξ hx hb, hbase,
      show -(1 / τ)⁻¹ - 1 = -(τ + 1) by rw [one_div, inv_inv]; ring,
      Real.rpow_neg (div_nonneg hbx.le hβ.le), Real.div_rpow hbx.le hβ.le, inv_div,
      Real.rpow_add_one hβ.ne' τ]
    field_simp

/-- Exact measure bridge identifying `lomaxMeasure τ β` with
`TauCeti.Probability.generalizedParetoMeasure (β / τ) (1 / τ)` for `τ > 0` and `β > 0`. -/
theorem lomaxMeasure_eq_generalizedParetoMeasure {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) :
    lomaxMeasure τ β = TauCeti.Probability.generalizedParetoMeasure (β / τ) (1 / τ) := by
  rw [lomaxMeasure_def, lomaxPdf_eq_generalizedParetoPDFReal hτ hβ,
    TauCeti.Probability.generalizedParetoMeasure_eq_withDensity,
    funext (TauCeti.Probability.generalizedParetoPDF_eq_ofReal (β / τ) (1 / τ))]

/-- For `τ > 0` and `β > 0`, `lomaxMeasure τ β` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_lomaxMeasure {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) :
    IsProbabilityMeasure (lomaxMeasure τ β) := by
  rw [lomaxMeasure_eq_generalizedParetoMeasure hτ hβ]
  exact TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure (div_pos hβ hτ) (1 / τ)

/-- Every singleton has measure zero under `lomaxMeasure τ β`. -/
instance nullSingletonClass_lomaxMeasure (τ β : ℝ) :
    NullSingletonClass (lomaxMeasure τ β) :=
  ⟨fun x ↦ withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩

/-- Lebesgue integrability of `lomaxPdf τ β` for `τ > 0` and `β > 0`. -/
theorem integrable_lomaxPdf {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) :
    Integrable (lomaxPdf τ β) := by
  rw [lomaxPdf_eq_generalizedParetoPDFReal hτ hβ]
  exact TauCeti.Probability.integrable_generalizedParetoPDFReal (β / τ) (1 / τ)

/-- The Lebesgue integral of `lomaxPdf τ β` over `ℝ` equals `1` when `τ > 0` and `β > 0`. -/
theorem integral_lomaxPdf_eq_one {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) :
    ∫ x, lomaxPdf τ β x = 1 := by
  rw [lomaxPdf_eq_generalizedParetoPDFReal hτ hβ]
  exact TauCeti.Probability.integral_generalizedParetoPDFReal_eq_one (div_pos hβ hτ) (1 / τ)

/-- Integrability under `lomaxMeasure τ β` reduces to Lebesgue integrability against `lomaxPdf τ β`
for `τ > 0` and `β > 0`. -/
theorem integrable_lomaxMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) {g : ℝ → E} :
    Integrable g (lomaxMeasure τ β) ↔ Integrable fun x ↦ lomaxPdf τ β x • g x :=
  TauCeti.Probability.integrable_withDensity_ofReal_iff (measurable_lomaxPdf τ β).aemeasurable
    (ae_of_all _ (lomaxPdf_nonneg hτ hβ))

/-- Integration under `lomaxMeasure τ β` equals density-weighted Lebesgue integration for
`τ > 0` and `β > 0`. -/
theorem integral_lomaxMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (g : ℝ → E) :
    ∫ x, g x ∂lomaxMeasure τ β = ∫ x, lomaxPdf τ β x • g x :=
  TauCeti.Probability.integral_withDensity_ofReal (measurable_lomaxPdf τ β).aemeasurable
    (ae_of_all _ (lomaxPdf_nonneg hτ hβ)) g

/-- Pointwise agreement of `ProbabilityTheory.cdf (lomaxMeasure τ β)` with `lomaxCdf τ β`. -/
@[simp, grind =]
theorem cdf_lomaxMeasure_apply {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (x : ℝ) :
    ProbabilityTheory.cdf (lomaxMeasure τ β) x = lomaxCdf τ β x := by
  rw [lomaxMeasure_eq_generalizedParetoMeasure hτ hβ]
  have hs : 0 < β / τ := div_pos hβ hτ
  rcases le_or_gt x 0 with hx | hx
  · rw [TauCeti.Probability.cdf_generalizedParetoMeasure_of_nonpos hs (1 / τ) hx,
      lomaxCdf_of_nonpos hx]
  · have hξ : (1 / τ : ℝ) ≠ 0 := one_div_ne_zero hτ.ne'
    have hbx : 0 < β + x := add_pos hβ hx
    have hbase : 1 + 1 / τ * x / (β / τ) = (β + x) / β := by
      field_simp
    have hw : 0 < 1 + 1 / τ * x / (β / τ) := hbase ▸ div_pos hbx hβ
    rw [TauCeti.Probability.cdf_generalizedParetoMeasure_of_shape_ne_zero hs hξ hx.le hw,
      lomaxCdf_of_pos hx, hbase, show -1 / (1 / τ) = -τ by field_simp,
      Real.rpow_neg (div_nonneg hbx.le hβ.le), Real.div_rpow hbx.le hβ.le, inv_div,
      ← Real.div_rpow hβ.le hbx.le, div_eq_mul_inv]

/-- Function-level identity `⇑(ProbabilityTheory.cdf (lomaxMeasure τ β)) = lomaxCdf τ β` for
`τ > 0` and `β > 0`. -/
theorem cdf_lomaxMeasure {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) :
    ⇑(ProbabilityTheory.cdf (lomaxMeasure τ β)) = lomaxCdf τ β :=
  funext (cdf_lomaxMeasure_apply hτ hβ)

/-- For `τ > 0` and `β > 0`, `lomaxCdf τ β` satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_lomaxCdf {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) :
    ProbabilityTheory.IsCdf (lomaxCdf τ β) :=
  cdf_lomaxMeasure hτ hβ ▸ ProbabilityTheory.isCdf_cdf (lomaxMeasure τ β)

/-- Continuity of `lomaxCdf τ β` on `ℝ` for `τ > 0` and `β > 0`. -/
theorem continuous_lomaxCdf {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) :
    Continuous (lomaxCdf τ β) := by
  have : IsProbabilityMeasure (lomaxMeasure τ β) := isProbabilityMeasure_lomaxMeasure hτ hβ
  rw [← cdf_lomaxMeasure hτ hβ]
  exact Measure.continuous_cdf_of_noAtoms (lomaxMeasure τ β)

/-- Strict monotonicity of `lomaxCdf τ β` on `[0, ∞)` for `τ > 0` and `β > 0`. -/
theorem strictMonoOn_lomaxCdf_Ici {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) :
    StrictMonoOn (lomaxCdf τ β) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hy_pos : 0 < y := lt_of_le_of_lt hx hxy
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [lomaxCdf_zero]
    exact (lomaxCdf_mem_Ioo hτ hβ hy_pos).1
  · rw [lomaxCdf_of_pos hx_pos, lomaxCdf_of_pos hy_pos]
    have hbx : 0 < β + x := add_pos hβ hx_pos
    have hby : 0 < β + y := add_pos hβ hy_pos
    have hinv : (β + y)⁻¹ < (β + x)⁻¹ := inv_strictAnti₀ hbx (by linarith)
    have hmul : β * (β + y)⁻¹ < β * (β + x)⁻¹ := mul_lt_mul_of_pos_left hinv hβ
    have hrpow : (β * (β + y)⁻¹) ^ τ < (β * (β + x)⁻¹) ^ τ :=
      Real.rpow_lt_rpow (mul_nonneg hβ.le (inv_nonneg.mpr hby.le)) hmul hτ
    linarith

/-- Closed-form lower quantile `ProbabilityTheory.genInvCdf (lomaxCdf τ β) u =
β * ((1 - u) ^ (-1 / τ) - 1)` on `(0, 1)` for `τ > 0` and `β > 0`. -/
theorem genInvCdf_lomaxCdf_of_mem_Ioo {τ β u : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    (hu : u ∈ Set.Ioo 0 1) :
    ProbabilityTheory.genInvCdf (lomaxCdf τ β) u = β * ((1 - u) ^ (-1 / τ) - 1) := by
  set x₀ : ℝ := β * ((1 - u) ^ (-1 / τ) - 1)
  have ⟨hx₀_pos, hx₀_eq⟩ : 0 < x₀ ∧ lomaxCdf τ β x₀ = u := lomaxCdf_inv_of_mem_Ioo hτ hβ hu
  refine eq_of_forall_ge_iff fun y ↦ ?_
  rw [(isCdf_lomaxCdf hτ hβ).genInvCdf_le_iff hu.1 hu.2]
  rcases lt_or_ge y 0 with hy | hy
  · rw [lomaxCdf_of_nonpos hy.le]
    exact ⟨fun h ↦ (hu.1.not_ge h).elim, fun h ↦ (hy.not_ge (hx₀_pos.le.trans h)).elim⟩
  · rw [← hx₀_eq]
    exact (strictMonoOn_lomaxCdf_Ici hτ hβ).le_iff_le hx₀_pos.le hy

/-- On `(0, ∞)` with `τ > 0` and `β > 0`, `lomaxCdf τ β` has derivative `lomaxPdf τ β x` at `x`. -/
theorem hasDerivAt_lomaxCdf {τ β x : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (hx : 0 < x) :
    HasDerivAt (lomaxCdf τ β) (lomaxPdf τ β x) x := by
  have : IsProbabilityMeasure (lomaxMeasure τ β) := isProbabilityMeasure_lomaxMeasure hτ hβ
  rw [← cdf_lomaxMeasure hτ hβ]
  exact TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity (lomaxMeasure_def τ β)
    (measurable_lomaxPdf τ β).aemeasurable (ae_of_all _ (lomaxPdf_nonneg hτ hβ))
    (continuousAt_lomaxPdf hβ hx)

/-- Survival function of `lomaxMeasure τ β` at any real `x` when `τ > 0` and `β > 0`. -/
theorem survivalFun_lomaxMeasure {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (x : ℝ) :
    ProbabilityTheory.survivalFun (lomaxMeasure τ β) x = 1 - lomaxCdf τ β x := by
  rw [ProbabilityTheory.survivalFun_def, cdf_lomaxMeasure_apply hτ hβ]

/-- Right-hand hazard rate `τ / (β + x)` of `lomaxMeasure τ β` at `x > 0` for `τ > 0` and
`β > 0`. -/
theorem hazardRate_lomaxMeasure {τ β x : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (hx : 0 < x) :
    ProbabilityTheory.hazardRate (lomaxMeasure τ β) x = τ / (β + x) := by
  have hcdf_deriv : HasDerivAt (ProbabilityTheory.cdf (lomaxMeasure τ β)) (lomaxPdf τ β x) x := by
    rw [cdf_lomaxMeasure hτ hβ]
    exact hasDerivAt_lomaxCdf hτ hβ hx
  have hsurv_pos : 0 < ProbabilityTheory.survivalFun (lomaxMeasure τ β) x := by
    rw [survivalFun_lomaxMeasure hτ hβ x]
    exact sub_pos.mpr (lomaxCdf_lt_one hτ hβ x)
  rw [ProbabilityTheory.hazardRate_eq_div_of_hasDerivAt hcdf_deriv hsurv_pos,
    survivalFun_lomaxMeasure hτ hβ x, one_sub_lomaxCdf_eq_div_of_pos hβ hx, lomaxPdf_of_pos hx,
    Real.rpow_add_one (add_pos hβ hx).ne' τ]
  have hb_ne : β ^ τ ≠ 0 := (Real.rpow_pos_of_pos hβ τ).ne'
  have hbx_ne : (β + x) ^ τ ≠ 0 := (Real.rpow_pos_of_pos (add_pos hβ hx) τ).ne'
  have hbx_pos : β + x ≠ 0 := (add_pos hβ hx).ne'
  field_simp

end Lomax

/-! ### 3. The GMOL distribution: CDF, PDF, HRF, and probability measure -/

section GmolDistribution

/-- Cumulative distribution function of the generalized Marshall–Olkin Lomax (GMOL) distribution
with parameters `(α, lam, τ, β)`. -/
def gmolCdf (α lam τ β x : ℝ) : ℝ :=
  gmoCdf α lam (lomaxCdf τ β) x

/-- Definitional unfolding of `gmolCdf`. -/
theorem gmolCdf_def (α lam τ β x : ℝ) :
    gmolCdf α lam τ β x = gmoCdf α lam (lomaxCdf τ β) x := by
  rfl

/-- Composition representation `gmolCdf α lam τ β = gmoDistortion α lam ∘ lomaxCdf τ β`. -/
theorem gmolCdf_eq_comp (α lam τ β : ℝ) :
    gmolCdf α lam τ β = gmoDistortion α lam ∘ lomaxCdf τ β := by
  ext x
  rw [gmolCdf_def, gmoCdf_apply, Function.comp_apply]

/-- Closed-form expression for `gmolCdf α lam τ β x` on `(0, ∞)`. -/
@[simp, grind =]
theorem gmolCdf_of_pos {α lam τ β x : ℝ} (hx : 0 < x) :
    gmolCdf α lam τ β x =
      (lam * (1 - (β * (β + x)⁻¹) ^ τ) +
        (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) ^ 2) /
        (α + (1 - α) * (1 - (β * (β + x)⁻¹) ^ τ)) := by
  rw [gmolCdf_def, gmoCdf_apply, gmoDistortion_def, lomaxCdf_of_pos hx]

/-- On `(-∞, 0]` with `α ≠ 0`, `gmolCdf α lam τ β x = 0`. -/
@[simp, grind =]
theorem gmolCdf_of_nonpos {α lam τ β x : ℝ} (hα : α ≠ 0) (hx : x ≤ 0) :
    gmolCdf α lam τ β x = 0 := by
  rw [gmolCdf_def, gmoCdf_apply, lomaxCdf_of_nonpos hx, gmoDistortion_zero hα]

/-- At the origin with `α ≠ 0`, `gmolCdf α lam τ β 0 = 0`. -/
theorem gmolCdf_zero {α lam τ β : ℝ} (hα : α ≠ 0) : gmolCdf α lam τ β 0 = 0 :=
  gmolCdf_of_nonpos hα le_rfl

/-- Factored survival complement `1 - gmolCdf α lam τ β x` on `(0, ∞)` for `α ∈ (0, 1]`,
`τ > 0`, and `β > 0`. -/
theorem one_sub_gmolCdf_of_pos {α lam τ β x : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hτ : 0 < τ) (hβ : 0 < β) (hx : 0 < x) :
    1 - gmolCdf α lam τ β x =
      (β * (β + x)⁻¹) ^ τ *
        (α + (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ)) /
        (α + (1 - α) * (1 - (β * (β + x)⁻¹) ^ τ)) := by
  have hd : α + (1 - α) * lomaxCdf τ β x ≠ 0 :=
    (gmoDistortion_denom_pos_of_nonneg hα (lomaxCdf_nonneg hτ hβ x)).ne'
  rw [gmolCdf_def, gmoCdf_apply, one_sub_gmoDistortion hd, one_sub_lomaxCdf_of_pos hx,
    lomaxCdf_of_pos hx]

/-- For `α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, and `β > 0`, `gmolCdf α lam τ β` is a cumulative
distribution function. -/
theorem isCdf_gmolCdf {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1)
    (hτ : 0 < τ) (hβ : 0 < β) :
    ProbabilityTheory.IsCdf (gmolCdf α lam τ β) :=
  isCdf_gmoCdf (isCdf_lomaxCdf hτ hβ) hα hlam

/-- Continuity of `gmolCdf α lam τ β` on `ℝ` for `α ∈ (0, 1]`, `τ > 0`, and `β > 0`. -/
theorem continuous_gmolCdf {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1) (hτ : 0 < τ) (hβ : 0 < β) :
    Continuous (gmolCdf α lam τ β) := by
  have hmaps : Set.MapsTo (lomaxCdf τ β) Set.univ (Set.Icc 0 1) :=
    fun x _ ↦ ⟨lomaxCdf_nonneg hτ hβ x, (lomaxCdf_lt_one hτ hβ x).le⟩
  rw [funext (gmolCdf_def α lam τ β), gmoCdf_def, ← continuousOn_univ]
  exact (continuousOn_gmoDistortion hα lam).comp (continuous_lomaxCdf hτ hβ).continuousOn hmaps

/-- Strict monotonicity of `gmolCdf α lam τ β` on `[0, ∞)` for `α ∈ (0, 1]`, `lam ∈ [0, 1]`,
`τ > 0`, and `β > 0`. -/
theorem strictMonoOn_gmolCdf_Ici {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) :
    StrictMonoOn (gmolCdf α lam τ β) (Set.Ici 0) :=
  (strictMonoOn_gmoDistortion hα hlam).comp (strictMonoOn_lomaxCdf_Ici hτ hβ)
    fun x _ ↦ ⟨lomaxCdf_nonneg hτ hβ x, (lomaxCdf_lt_one hτ hβ x).le⟩

/-- On `(0, ∞)` with `α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, and `β > 0`, `gmolCdf α lam τ β x`
lies strictly inside `(0, 1)`. -/
theorem gmolCdf_mem_Ioo {α lam τ β x : ℝ} (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1)
    (hτ : 0 < τ) (hβ : 0 < β) (hx : 0 < x) :
    gmolCdf α lam τ β x ∈ Set.Ioo 0 1 :=
  gmoDistortion_mem_Ioo hα hlam (lomaxCdf_mem_Ioo hτ hβ hx)

/-- Repaired probability density function of the GMOL distribution on `ℝ`, with brackets enclosing
the three-term quadratic numerator factor in `1 - (β * (β + x)⁻¹) ^ τ`. -/
def gmolPdf (α lam τ β x : ℝ) : ℝ :=
  if 0 < x then
    τ * β ^ τ *
      ((1 - α) * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) ^ 2 +
        2 * α * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) + α * lam) /
      ((β + x) ^ (τ + 1) * (α + (1 - α) * (1 - (β * (β + x)⁻¹) ^ τ)) ^ 2)
  else 0

/-- Definitional unfolding of `gmolPdf`. -/
theorem gmolPdf_def (α lam τ β x : ℝ) :
    gmolPdf α lam τ β x =
      if 0 < x then
        τ * β ^ τ *
          ((1 - α) * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) ^ 2 +
            2 * α * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) + α * lam) /
          ((β + x) ^ (τ + 1) * (α + (1 - α) * (1 - (β * (β + x)⁻¹) ^ τ)) ^ 2)
      else 0 := by
  rfl

/-- Evaluation of `gmolPdf` on `(0, ∞)`. -/
@[simp, grind =]
theorem gmolPdf_of_pos {α lam τ β x : ℝ} (hx : 0 < x) :
    gmolPdf α lam τ β x =
      τ * β ^ τ *
        ((1 - α) * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) ^ 2 +
          2 * α * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) + α * lam) /
        ((β + x) ^ (τ + 1) * (α + (1 - α) * (1 - (β * (β + x)⁻¹) ^ τ)) ^ 2) := by
  rw [gmolPdf_def, ite_eq_left hx]

/-- Evaluation of `gmolPdf` on `(-∞, 0]`. -/
@[simp, grind =]
theorem gmolPdf_of_nonpos {α lam τ β x : ℝ} (hx : x ≤ 0) : gmolPdf α lam τ β x = 0 := by
  rw [gmolPdf_def, ite_eq_right (not_lt.mpr hx)]

/-- Exact identity expressing `gmolPdf` as `gmoPdf α lam (lomaxCdf τ β) (lomaxPdf τ β)` at every
real argument `x`. -/
theorem gmolPdf_eq_gmoPdf (α lam τ β x : ℝ) :
    gmolPdf α lam τ β x = gmoPdf α lam (lomaxCdf τ β) (lomaxPdf τ β) x := by
  rw [gmolPdf_def, gmoPdf_apply]
  by_cases hx : 0 < x
  · rw [ite_eq_left hx, lomaxCdf_of_pos hx, lomaxPdf_of_pos hx, mul_div_assoc',
      mul_comm _ (τ * β ^ τ), div_div]
  · rw [ite_eq_right hx, lomaxPdf_of_nonpos (not_lt.mp hx), mul_zero, zero_div]

/-- Strict positivity of `gmolPdf α lam τ β x` on `(0, ∞)` when `α ∈ (0, 1]`, `lam ∈ [0, 1]`,
`τ > 0`, and `β > 0`. -/
theorem gmolPdf_pos {α lam τ β x : ℝ} (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1)
    (hτ : 0 < τ) (hβ : 0 < β) (hx : 0 < x) :
    0 < gmolPdf α lam τ β x := by
  rw [gmolPdf_eq_gmoPdf, gmoPdf_apply]
  have hu := lomaxCdf_mem_Ioo hτ hβ hx
  exact div_pos (mul_pos (gmoDistortion_deriv_num_pos hα hlam hu.1) (lomaxPdf_pos hτ hβ hx))
    (sq_pos_of_pos (gmoDistortion_denom_pos_of_nonneg hα hu.1.le))

/-- Nonnegativity of `gmolPdf α lam τ β` everywhere on `ℝ` for `α ∈ (0, 1]`, `lam ∈ [0, 1]`,
`τ > 0`, and `β > 0`. -/
theorem gmolPdf_nonneg {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1)
    (hτ : 0 < τ) (hβ : 0 < β) (x : ℝ) :
    0 ≤ gmolPdf α lam τ β x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [gmolPdf_of_nonpos hx]
  · exact (gmolPdf_pos hα hlam hτ hβ hx).le

/-- Borel measurability of `gmolPdf α lam τ β`. -/
@[fun_prop]
theorem measurable_gmolPdf (α lam τ β : ℝ) : Measurable (gmolPdf α lam τ β) := by
  rw [funext (gmolPdf_def α lam τ β)]
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- Continuity of `gmolPdf α lam τ β` at every `x > 0` when `α ∈ (0, 1]`, `τ > 0`, and `β > 0`. -/
theorem continuousAt_gmolPdf {α lam τ β x : ℝ} (hα : α ∈ Set.Ioc 0 1) (hτ : 0 < τ) (hβ : 0 < β)
    (hx : 0 < x) :
    ContinuousAt (gmolPdf α lam τ β) x := by
  rw [funext (gmolPdf_eq_gmoPdf α lam τ β), gmoPdf_def]
  have hG : ContinuousAt (lomaxCdf τ β) x := (continuous_lomaxCdf hτ hβ).continuousAt
  have hg : ContinuousAt (lomaxPdf τ β) x := continuousAt_lomaxPdf hβ hx
  have hd : (α + (1 - α) * lomaxCdf τ β x) ^ 2 ≠ 0 :=
    (sq_pos_of_pos (gmoDistortion_denom_pos_of_nonneg hα (lomaxCdf_nonneg hτ hβ x))).ne'
  have hnum : ContinuousAt
      (fun t ↦ ((1 - α) * (1 - lam) * lomaxCdf τ β t ^ 2 +
        2 * α * (1 - lam) * lomaxCdf τ β t + α * lam) * lomaxPdf τ β t) x :=
    (((continuousAt_const.mul (hG.pow 2)).add (continuousAt_const.mul hG)).add
      continuousAt_const).mul hg
  have hden : ContinuousAt (fun t ↦ (α + (1 - α) * lomaxCdf τ β t) ^ 2) x :=
    (continuousAt_const.add (continuousAt_const.mul hG)).pow 2
  exact hnum.div hden hd

/-- Continuity of `gmolPdf α lam τ β` on `Set.Ioi 0` when `α ∈ (0, 1]`, `τ > 0`, and `β > 0`. -/
theorem continuousOn_gmolPdf_Ioi {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1) (hτ : 0 < τ)
    (hβ : 0 < β) :
    ContinuousOn (gmolPdf α lam τ β) (Set.Ioi 0) :=
  fun _ hx ↦ (continuousAt_gmolPdf hα hτ hβ hx).continuousWithinAt

/-- Logarithmic decomposition of `gmolPdf α lam τ β x` on `(0, ∞)` matching the single-observation
log-density summand in maximum likelihood estimation. -/
theorem log_gmolPdf_of_pos {α lam τ β x : ℝ} (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1)
    (hτ : 0 < τ) (hβ : 0 < β) (hx : 0 < x) :
    Real.log (gmolPdf α lam τ β x) =
      Real.log (τ * β ^ τ) +
        Real.log ((1 - α) * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) ^ 2 +
          2 * α * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) + α * lam) -
        (τ + 1) * Real.log (β + x) -
        2 * Real.log (α + (1 - α) * (1 - (β * (β + x)⁻¹) ^ τ)) := by
  have hu := lomaxCdf_mem_Ioo hτ hβ hx
  rw [lomaxCdf_of_pos hx] at hu
  have h1 : 0 < τ * β ^ τ := mul_pos hτ (Real.rpow_pos_of_pos hβ τ)
  have h2 : 0 < (1 - α) * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) ^ 2 +
      2 * α * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) + α * lam :=
    gmoDistortion_deriv_num_pos hα hlam hu.1
  have hbx : 0 < β + x := add_pos hβ hx
  have h3 : 0 < (β + x) ^ (τ + 1) := Real.rpow_pos_of_pos hbx (τ + 1)
  have h4 : 0 < α + (1 - α) * (1 - (β * (β + x)⁻¹) ^ τ) :=
    gmoDistortion_denom_pos_of_nonneg hα hu.1.le
  rw [gmolPdf_of_pos hx, Real.log_div (mul_pos h1 h2).ne' (mul_pos h3 (sq_pos_of_pos h4)).ne',
    Real.log_mul h1.ne' h2.ne', Real.log_mul h3.ne' (sq_pos_of_pos h4).ne',
    Real.log_rpow hbx, Real.log_pow]
  ring

/-- On `(0, ∞)` with `α ∈ (0, 1]`, `τ > 0`, and `β > 0`, `gmolCdf α lam τ β` has derivative
`gmolPdf α lam τ β x` at `x`. -/
theorem hasDerivAt_gmolCdf {α lam τ β x : ℝ} (hα : α ∈ Set.Ioc 0 1) (hτ : 0 < τ) (hβ : 0 < β)
    (hx : 0 < x) :
    HasDerivAt (gmolCdf α lam τ β) (gmolPdf α lam τ β x) x := by
  rw [gmolPdf_eq_gmoPdf]
  exact hasDerivAt_gmoCdf (hasDerivAt_lomaxCdf hτ hβ hx)
    (gmoDistortion_denom_pos_of_nonneg hα (lomaxCdf_nonneg hτ hβ x)).ne'

/-- Lebesgue integrability of `gmolPdf α lam τ β` on `(0, ∞)` for `α ∈ (0, 1]`, `lam ∈ [0, 1]`,
`τ > 0`, and `β > 0`. -/
theorem integrableOn_gmolPdf_Ioi {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) :
    IntegrableOn (gmolPdf α lam τ β) (Set.Ioi 0) := by
  have hF := isCdf_gmolCdf hα hlam hτ hβ
  exact integrableOn_Ioi_deriv_of_nonneg (hF.continuousWithinAt_Ici 0)
    (fun x hx ↦ hasDerivAt_gmolCdf hα hτ hβ hx)
    (fun x _ ↦ gmolPdf_nonneg hα hlam hτ hβ x) hF.tendsto_atTop

/-- Lebesgue integrability of `gmolPdf α lam τ β` over `ℝ` for `α ∈ (0, 1]`, `lam ∈ [0, 1]`,
`τ > 0`, and `β > 0`. -/
theorem integrable_gmolPdf {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1)
    (hτ : 0 < τ) (hβ : 0 < β) :
    Integrable (gmolPdf α lam τ β) := by
  have hind : (Set.Ioi (0 : ℝ)).indicator (gmolPdf α lam τ β) = gmolPdf α lam τ β := by
    ext x
    by_cases hx : 0 < x
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, gmolPdf_of_nonpos (not_lt.mp hx)]
  rw [← hind, integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_gmolPdf_Ioi hα hlam hτ hβ

/-- The integral of `gmolPdf α lam τ β` over `(0, ∞)` equals `1` for `α ∈ (0, 1]`, `lam ∈ [0, 1]`,
`τ > 0`, and `β > 0`. -/
theorem integral_gmolPdf_Ioi_eq_one {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) :
    ∫ x in Set.Ioi 0, gmolPdf α lam τ β x = 1 := by
  have hF := isCdf_gmolCdf hα hlam hτ hβ
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (hF.continuousWithinAt_Ici 0)
    (fun x hx ↦ hasDerivAt_gmolCdf hα hτ hβ hx)
    (fun x _ ↦ gmolPdf_nonneg hα hlam hτ hβ x) hF.tendsto_atTop,
    gmolCdf_zero hα.1.ne', sub_zero]

/-- The integral of `gmolPdf α lam τ β` over `ℝ` equals `1` for `α ∈ (0, 1]`, `lam ∈ [0, 1]`,
`τ > 0`, and `β > 0`. -/
theorem integral_gmolPdf_eq_one {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1)
    (hτ : 0 < τ) (hβ : 0 < β) :
    ∫ x, gmolPdf α lam τ β x = 1 := by
  have hind : (Set.Ioi (0 : ℝ)).indicator (gmolPdf α lam τ β) = gmolPdf α lam τ β := by
    ext x
    by_cases hx : 0 < x
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, gmolPdf_of_nonpos (not_lt.mp hx)]
  rw [← hind, integral_indicator measurableSet_Ioi]
  exact integral_gmolPdf_Ioi_eq_one hα hlam hτ hβ

/-- Real Borel measure on `ℝ` with density `gmolPdf α lam τ β` with respect to Lebesgue measure. -/
def gmolMeasure (α lam τ β : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (gmolPdf α lam τ β x)

/-- Definitional unfolding of `gmolMeasure`. -/
theorem gmolMeasure_def (α lam τ β : ℝ) :
    gmolMeasure α lam τ β = volume.withDensity fun x ↦ ENNReal.ofReal (gmolPdf α lam τ β x) := by
  rfl

/-- Every singleton has measure zero under `gmolMeasure α lam τ β`. -/
instance nullSingletonClass_gmolMeasure (α lam τ β : ℝ) :
    NullSingletonClass (gmolMeasure α lam τ β) :=
  ⟨fun x ↦ withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩

/-- Any nonpositive closed ray `(-∞, x]` (`x ≤ 0`) has zero mass under `gmolMeasure α lam τ β`. -/
theorem gmolMeasure_Iic_of_nonpos {α lam τ β x : ℝ} (hx : x ≤ 0) :
    gmolMeasure α lam τ β (Set.Iic x) = 0 := by
  have hcongr : Set.EqOn (fun y ↦ ENNReal.ofReal (gmolPdf α lam τ β y)) (fun _ ↦ 0) (Set.Iic x) :=
    fun y hy ↦ by simp [gmolPdf_of_nonpos (hy.trans hx)]
  rw [gmolMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic hcongr, lintegral_zero]

/-- Wait-free support property: almost every draw from `gmolMeasure α lam τ β` is strictly
positive. -/
theorem ae_pos_gmolMeasure (α lam τ β : ℝ) :
    ∀ᵐ x ∂gmolMeasure α lam τ β, 0 < x := by
  rw [ae_iff]
  simpa only [not_lt, ← Set.Iic_def] using gmolMeasure_Iic_of_nonpos le_rfl

/-- For `α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, and `β > 0`, `gmolMeasure α lam τ β` is a
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_gmolMeasure {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) :
    IsProbabilityMeasure (gmolMeasure α lam τ β) := by
  refine ⟨?_⟩
  rw [gmolMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gmolPdf hα hlam hτ hβ)
      (ae_of_all _ (gmolPdf_nonneg hα hlam hτ hβ)),
    integral_gmolPdf_eq_one hα hlam hτ hβ, ENNReal.ofReal_one]

/-- Integrability under `gmolMeasure α lam τ β` reduces to Lebesgue integrability against
`gmolPdf α lam τ β` for `α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, and `β > 0`. -/
theorem integrable_gmolMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1)
    (hτ : 0 < τ) (hβ : 0 < β) {g : ℝ → E} :
    Integrable g (gmolMeasure α lam τ β) ↔ Integrable fun x ↦ gmolPdf α lam τ β x • g x :=
  TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_gmolPdf α lam τ β).aemeasurable (ae_of_all _ (gmolPdf_nonneg hα hlam hτ hβ))

/-- Integration under `gmolMeasure α lam τ β` equals density-weighted Lebesgue integration for
`α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, and `β > 0`. -/
theorem integral_gmolMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1)
    (hτ : 0 < τ) (hβ : 0 < β) (g : ℝ → E) :
    ∫ x, g x ∂gmolMeasure α lam τ β = ∫ x, gmolPdf α lam τ β x • g x :=
  TauCeti.Probability.integral_withDensity_ofReal
    (measurable_gmolPdf α lam τ β).aemeasurable (ae_of_all _ (gmolPdf_nonneg hα hlam hτ hβ)) g

/-- Pointwise agreement of `ProbabilityTheory.cdf (gmolMeasure α lam τ β)` with
`gmolCdf α lam τ β` for `α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, and `β > 0`. -/
@[simp, grind =]
theorem cdf_gmolMeasure_apply {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1)
    (hτ : 0 < τ) (hβ : 0 < β) (x : ℝ) :
    ProbabilityTheory.cdf (gmolMeasure α lam τ β) x = gmolCdf α lam τ β x := by
  have : IsProbabilityMeasure (gmolMeasure α lam τ β) :=
    isProbabilityMeasure_gmolMeasure hα hlam hτ hβ
  have hcdf_nonpos : ∀ y ≤ (0 : ℝ), ProbabilityTheory.cdf (gmolMeasure α lam τ β) y = 0 :=
    fun y hy ↦ by
      rw [ProbabilityTheory.cdf_eq_real, measureReal_def, gmolMeasure_Iic_of_nonpos hy,
        ENNReal.toReal_zero]
  rcases le_or_gt x 0 with hx | hx
  · rw [hcdf_nonpos x hx, gmolCdf_of_nonpos hα.1.ne' hx]
  · have hsub := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity
      (gmolMeasure_def α lam τ β) (measurable_gmolPdf α lam τ β).aemeasurable
      (ae_of_all _ (gmolPdf_nonneg hα hlam hτ hβ)) 0 x
    rw [hcdf_nonpos 0 le_rfl, sub_zero] at hsub
    have hftc : ∫ t in (0 : ℝ)..x, gmolPdf α lam τ β t =
        gmolCdf α lam τ β x - gmolCdf α lam τ β 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le
        (continuous_gmolCdf hα hτ hβ).continuousOn (fun t ht ↦ hasDerivAt_gmolCdf hα hτ hβ ht.1)
        (integrable_gmolPdf hα hlam hτ hβ).intervalIntegrable
    rw [hsub, hftc, gmolCdf_zero hα.1.ne', sub_zero]

/-- Function-level identity `⇑(ProbabilityTheory.cdf (gmolMeasure α lam τ β)) = gmolCdf α lam τ β`
for `α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, and `β > 0`. -/
theorem cdf_gmolMeasure {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1)
    (hτ : 0 < τ) (hβ : 0 < β) :
    ⇑(ProbabilityTheory.cdf (gmolMeasure α lam τ β)) = gmolCdf α lam τ β :=
  funext (cdf_gmolMeasure_apply hα hlam hτ hβ)

/-- Quantile bridge expressing `(gmolMeasure α lam τ β).quantile u` via `lomaxCdf` and
`distortionQuantile (gmoDistortion α lam)` for `u ≤ 1`. -/
theorem quantile_gmolMeasure {α lam τ β u : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (hu : u ≤ 1) :
    (gmolMeasure α lam τ β).quantile u =
      ProbabilityTheory.genInvCdf (lomaxCdf τ β)
        (ProbabilityTheory.distortionQuantile (gmoDistortion α lam) u) := by
  rw [← ProbabilityTheory.genInvCdf_cdf, cdf_gmolMeasure hα hlam hτ hβ, gmolCdf_eq_comp,
    (isDistortionFun_gmoDistortion hα hlam).genInvCdf_comp (isCdf_lomaxCdf hτ hβ) hu]

/-- Survival function `ProbabilityTheory.survivalFun (gmolMeasure α lam τ β)` at any real `x` for
`α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, and `β > 0`. -/
theorem survivalFun_gmolMeasure {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (x : ℝ) :
    ProbabilityTheory.survivalFun (gmolMeasure α lam τ β) x = 1 - gmolCdf α lam τ β x := by
  rw [ProbabilityTheory.survivalFun_def, cdf_gmolMeasure_apply hα hlam hτ hβ]

/-- Repaired hazard rate function of the GMOL distribution on `ℝ`, cancelling the Lomax survival
factor `β ^ τ / (β + x) ^ τ` and bracketing the three-term quadratic numerator. -/
def gmolHrf (α lam τ β x : ℝ) : ℝ :=
  if 0 < x then
    τ *
      ((1 - α) * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) ^ 2 +
        2 * α * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) + α * lam) /
      ((β + x) * (α + (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ)) *
        (α + (1 - α) * (1 - (β * (β + x)⁻¹) ^ τ)))
  else 0

/-- Definitional unfolding of `gmolHrf`. -/
theorem gmolHrf_def (α lam τ β x : ℝ) :
    gmolHrf α lam τ β x =
      if 0 < x then
        τ *
          ((1 - α) * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) ^ 2 +
            2 * α * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) + α * lam) /
          ((β + x) * (α + (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ)) *
            (α + (1 - α) * (1 - (β * (β + x)⁻¹) ^ τ)))
      else 0 := by
  rfl

/-- Evaluation of `gmolHrf` on `(0, ∞)`. -/
@[simp, grind =]
theorem gmolHrf_of_pos {α lam τ β x : ℝ} (hx : 0 < x) :
    gmolHrf α lam τ β x =
      τ *
        ((1 - α) * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) ^ 2 +
          2 * α * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) + α * lam) /
        ((β + x) * (α + (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ)) *
          (α + (1 - α) * (1 - (β * (β + x)⁻¹) ^ τ))) := by
  rw [gmolHrf_def, ite_eq_left hx]

/-- Evaluation of `gmolHrf` on `(-∞, 0]`. -/
@[simp, grind =]
theorem gmolHrf_of_nonpos {α lam τ β x : ℝ} (hx : x ≤ 0) : gmolHrf α lam τ β x = 0 := by
  rw [gmolHrf_def, ite_eq_right (not_lt.mpr hx)]

/-- Hazard ratio identity `gmolHrf α lam τ β x = gmolPdf α lam τ β x / (1 - gmolCdf α lam τ β x)`
on `(0, ∞)` for `α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, and `β > 0`. -/
theorem gmolHrf_eq_div_survival {α lam τ β x : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (hx : 0 < x) :
    gmolHrf α lam τ β x = gmolPdf α lam τ β x / (1 - gmolCdf α lam τ β x) := by
  have hu := lomaxCdf_mem_Ioo hτ hβ hx
  rw [lomaxCdf_of_pos hx] at hu
  set u : ℝ := 1 - (β * (β + x)⁻¹) ^ τ
  have hd₁ : 0 < α + (1 - lam) * u := by
    nlinarith [hα.1, hlam.2, mul_nonneg (sub_nonneg.mpr hlam.2) hu.1.le]
  have hd₂ : 0 < α + (1 - α) * u := gmoDistortion_denom_pos_of_nonneg hα hu.1.le
  have hbx : 0 < β + x := add_pos hβ hx
  have hb_pow : β ^ τ ≠ 0 := (Real.rpow_pos_of_pos hβ τ).ne'
  have hbx_pow : (β + x) ^ τ ≠ 0 := (Real.rpow_pos_of_pos hbx τ).ne'
  have hrpow_div : (β * (β + x)⁻¹) ^ τ = β ^ τ / (β + x) ^ τ := by
    rw [← div_eq_mul_inv, Real.div_rpow hβ.le hbx.le]
  rw [gmolHrf_of_pos hx, gmolPdf_of_pos hx, one_sub_gmolCdf_of_pos hα hτ hβ hx]
  change τ * ((1 - α) * (1 - lam) * u ^ 2 + 2 * α * (1 - lam) * u + α * lam) /
      ((β + x) * (α + (1 - lam) * u) * (α + (1 - α) * u)) =
    τ * β ^ τ * ((1 - α) * (1 - lam) * u ^ 2 + 2 * α * (1 - lam) * u + α * lam) /
      ((β + x) ^ (τ + 1) * (α + (1 - α) * u) ^ 2) /
      ((β * (β + x)⁻¹) ^ τ * (α + (1 - lam) * u) / (α + (1 - α) * u))
  rw [hrpow_div, Real.rpow_add_one hbx.ne' τ]
  have hd₁_ne : α + (1 - lam) * u ≠ 0 := hd₁.ne'
  have hd₂_ne : α + (1 - α) * u ≠ 0 := hd₂.ne'
  have hbx_ne : β + x ≠ 0 := hbx.ne'
  field_simp

/-- Right-hand hazard rate `ProbabilityTheory.hazardRate (gmolMeasure α lam τ β) x` equals
`gmolHrf α lam τ β x` on `(0, ∞)` for `α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, and `β > 0`. -/
theorem hazardRate_gmolMeasure {α lam τ β x : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (hx : 0 < x) :
    ProbabilityTheory.hazardRate (gmolMeasure α lam τ β) x = gmolHrf α lam τ β x := by
  have hcdf_deriv :
      HasDerivAt (ProbabilityTheory.cdf (gmolMeasure α lam τ β)) (gmolPdf α lam τ β x) x := by
    rw [cdf_gmolMeasure hα hlam hτ hβ]
    exact hasDerivAt_gmolCdf hα hτ hβ hx
  have hsurv_pos : 0 < ProbabilityTheory.survivalFun (gmolMeasure α lam τ β) x := by
    rw [survivalFun_gmolMeasure hα hlam hτ hβ x]
    exact sub_pos.mpr (gmolCdf_mem_Ioo hα hlam hτ hβ hx).2
  rw [ProbabilityTheory.hazardRate_eq_div_of_hasDerivAt hcdf_deriv hsurv_pos,
    survivalFun_gmolMeasure hα hlam hτ hβ x, gmolHrf_eq_div_survival hα hlam hτ hβ hx]

end GmolDistribution

/-! ### 4. Special cases, source-discrepancy counterexamples, and non-vacuity witness -/

section SpecialCasesAndCounterexamples

/-- Marshall–Olkin Lomax (MOL) reduction (`lam = 1`) of `gmolCdf`. -/
theorem gmolCdf_lam_one (α τ β x : ℝ) :
    gmolCdf α 1 τ β x = lomaxCdf τ β x / (α + (1 - α) * lomaxCdf τ β x) := by
  rw [gmolCdf_def, gmoCdf_apply, gmoDistortion_def]
  congr 1
  ring

/-- Marshall–Olkin Lomax (MOL) reduction (`lam = 1`) of `gmolPdf`. -/
theorem gmolPdf_lam_one (α τ β x : ℝ) :
    gmolPdf α 1 τ β x =
      α * lomaxPdf τ β x / (α + (1 - α) * lomaxCdf τ β x) ^ 2 := by
  rw [gmolPdf_eq_gmoPdf, gmoPdf_apply]
  congr 1
  ring

/-- Marshall–Olkin Lomax (MOL) reduction (`lam = 1`) of `gmolHrf` for `α ≠ 0`. -/
theorem gmolHrf_lam_one {α : ℝ} (hα : α ≠ 0) (τ β x : ℝ) :
    gmolHrf α 1 τ β x =
      if 0 < x then τ / ((β + x) * (α + (1 - α) * (1 - (β * (β + x)⁻¹) ^ τ))) else 0 := by
  rw [gmolHrf_def]
  split_ifs with hx
  · simp only [sub_self, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    rw [show τ * α = α * τ by ring,
      show (β + x) * α * (α + (1 - α) * (1 - (β * (β + x)⁻¹) ^ τ)) =
        α * ((β + x) * (α + (1 - α) * (1 - (β * (β + x)⁻¹) ^ τ))) by ring,
      mul_div_mul_left _ _ hα]
  · rfl

/-- Transmuted Lomax reduction (`α = 1`) of `gmolCdf`. -/
theorem gmolCdf_alpha_one (lam τ β x : ℝ) :
    gmolCdf 1 lam τ β x = lam * lomaxCdf τ β x + (1 - lam) * lomaxCdf τ β x ^ 2 := by
  rw [gmolCdf_def, gmoCdf_apply, gmoDistortion_def]
  ring

/-- Transmuted Lomax reduction (`α = 1`) of `gmolPdf`. -/
theorem gmolPdf_alpha_one (lam τ β x : ℝ) :
    gmolPdf 1 lam τ β x =
      (lam + 2 * (1 - lam) * lomaxCdf τ β x) * lomaxPdf τ β x := by
  rw [gmolPdf_eq_gmoPdf, gmoPdf_apply]
  ring

/-- Sharp transmuted-Lomax cumulative distribution characterization at `α = 1`: for `τ > 0` and
`β > 0`, `gmolCdf 1 lam τ β` satisfies `ProbabilityTheory.IsCdf` if and only if `lam ∈ [0, 2]`. -/
theorem isCdf_gmolCdf_one_iff {lam τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) :
    ProbabilityTheory.IsCdf (gmolCdf 1 lam τ β) ↔ lam ∈ Set.Icc 0 2 := by
  constructor
  · intro hF
    refine ⟨?_, ?_⟩
    · by_contra! hlt
      set u : ℝ := -lam / (2 * (1 - lam))
      have hden_pos : 0 < 2 * (1 - lam) := by linarith
      have hsub_ne : 1 - lam ≠ 0 := by linarith
      have hu_mem : u ∈ Set.Ioo 0 1 := by
        refine ⟨div_pos (neg_pos.mpr hlt) hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩
      obtain ⟨_, hx_eq⟩ := lomaxCdf_inv_of_mem_Ioo hτ hβ hu_mem
      have hval : gmolCdf 1 lam τ β (β * ((1 - u) ^ (-1 / τ) - 1)) = u * (lam / 2) := by
        rw [gmolCdf_alpha_one, hx_eq]
        have hlin : lam + (1 - lam) * u = lam / 2 := by
          dsimp [u]
          field_simp
          ring
        calc
          lam * u + (1 - lam) * u ^ 2 = u * (lam + (1 - lam) * u) := by ring
          _ = u * (lam / 2) := by rw [hlin]
      have hneg : gmolCdf 1 lam τ β (β * ((1 - u) ^ (-1 / τ) - 1)) < 0 := by
        rw [hval]
        exact mul_neg_of_pos_of_neg hu_mem.1 (by linarith)
      exact hneg.not_ge (hF.nonneg _)
    · by_contra! hgt
      set u : ℝ := lam / (2 * (lam - 1))
      have hden_pos : 0 < 2 * (lam - 1) := by linarith
      have hsub_ne : lam - 1 ≠ 0 := by linarith
      have hu_mem : u ∈ Set.Ioo 0 1 := by
        refine ⟨div_pos (by linarith) hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩
      obtain ⟨_, hx_eq⟩ := lomaxCdf_inv_of_mem_Ioo hτ hβ hu_mem
      have hval : 1 - gmolCdf 1 lam τ β (β * ((1 - u) ^ (-1 / τ) - 1)) =
          (1 - u) * ((2 - lam) / 2) := by
        rw [gmolCdf_alpha_one, hx_eq]
        have hlin : 1 + (1 - lam) * u = (2 - lam) / 2 := by
          dsimp [u]
          field_simp
          ring
        calc
          1 - (lam * u + (1 - lam) * u ^ 2) = (1 - u) * (1 + (1 - lam) * u) := by ring
          _ = (1 - u) * ((2 - lam) / 2) := by rw [hlin]
      have hgt_one : 1 < gmolCdf 1 lam τ β (β * ((1 - u) ^ (-1 / τ) - 1)) := by
        have hneg : 1 - gmolCdf 1 lam τ β (β * ((1 - u) ^ (-1 / τ) - 1)) < 0 := by
          rw [hval]
          exact mul_neg_of_pos_of_neg (sub_pos.mpr hu_mem.2) (by linarith)
        linarith
      exact hgt_one.not_ge (hF.le_one _)
  · intro hlam
    have hcont : ContinuousOn (gmoDistortion 1 lam) (Set.Icc 0 1) :=
      continuousOn_gmoDistortion ⟨zero_lt_one, le_rfl⟩ lam
    have hd : ProbabilityTheory.IsDistortionFun (gmoDistortion 1 lam) := by
      refine ⟨hcont, ?_, gmoDistortion_zero one_ne_zero, gmoDistortion_one 1 lam⟩
      intro u hu v hv huv
      rw [gmoDistortion_def, gmoDistortion_def]
      have hmid : 0 ≤ (u + v) / 2 := by linarith [hu.1, hv.1]
      have hmid1 : (u + v) / 2 ≤ 1 := by linarith [hu.2, hv.2]
      have hslope : 0 ≤ lam + (1 - lam) * (u + v) := by
        have hid : lam + (1 - lam) * (u + v) =
            (1 - (u + v) / 2) * lam + ((u + v) / 2) * (2 - lam) := by ring
        rw [hid]
        nlinarith [hlam.1, hlam.2]
      have hdiff : (lam * v + (1 - lam) * v ^ 2) / (1 + (1 - 1) * v) -
          (lam * u + (1 - lam) * u ^ 2) / (1 + (1 - 1) * u) =
            (v - u) * (lam + (1 - lam) * (u + v)) := by ring
      linarith [mul_nonneg (sub_nonneg.mpr huv) hslope]
    exact (isCdf_lomaxCdf hτ hβ).comp_isDistortionFun hd

/-- M-Lomax special-case reduction (`α = 1 / 2`, `lam = 1`) of `gmolCdf`. -/
theorem gmolCdf_half_one (τ β x : ℝ) :
    gmolCdf (1 / 2) 1 τ β x = 2 * lomaxCdf τ β x / (1 + lomaxCdf τ β x) := by
  rw [gmolCdf_lam_one, ← mul_div_mul_left (lomaxCdf τ β x) _ (two_ne_zero' ℝ)]
  congr 1; ring

/-- Baseline Lomax reduction (`α = 1`, `lam = 1`) of `gmolCdf`. -/
theorem gmolCdf_one_one (τ β x : ℝ) : gmolCdf 1 1 τ β x = lomaxCdf τ β x := by
  rw [gmolCdf_alpha_one]
  ring

/-- Baseline Lomax reduction (`α = 1`, `lam = 1`) of `gmolPdf`. -/
theorem gmolPdf_one_one (τ β x : ℝ) : gmolPdf 1 1 τ β x = lomaxPdf τ β x := by
  rw [gmolPdf_alpha_one]
  ring

/-- Baseline Lomax reduction (`α = 1`, `lam = 1`) of `gmolHrf`. -/
theorem gmolHrf_one_one (τ β x : ℝ) :
    gmolHrf 1 1 τ β x = if 0 < x then τ / (β + x) else 0 := by
  rw [gmolHrf_lam_one one_ne_zero]
  split_ifs <;> ring_nf

/-- Baseline Lomax reduction (`α = 1`, `lam = 1`) of `gmolMeasure`. -/
theorem gmolMeasure_one_one (τ β : ℝ) : gmolMeasure 1 1 τ β = lomaxMeasure τ β := by
  rw [gmolMeasure_def, lomaxMeasure_def, funext (gmolPdf_one_one τ β)]

/-- Literal unbracketed GMOL density expression printed in the source display, where `τ * β ^ τ`
multiplies only the quadratic `(1 - G(x)) ^ 2` term rather than the entire three-term numerator. -/
def gmolPdfUnbracketed (α lam τ β x : ℝ) : ℝ :=
  if 0 < x then
    (τ * β ^ τ * (1 - α) * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) ^ 2 +
      2 * α * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) + α * lam) /
      ((β + x) ^ (τ + 1) * (α + (1 - α) * (1 - (β * (β + x)⁻¹) ^ τ)) ^ 2)
  else 0

/-- Definitional unfolding of `gmolPdfUnbracketed`. -/
theorem gmolPdfUnbracketed_def (α lam τ β x : ℝ) :
    gmolPdfUnbracketed α lam τ β x =
      if 0 < x then
        (τ * β ^ τ * (1 - α) * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) ^ 2 +
          2 * α * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) + α * lam) /
          ((β + x) ^ (τ + 1) * (α + (1 - α) * (1 - (β * (β + x)⁻¹) ^ τ)) ^ 2)
      else 0 := by
  rfl

/-- At `(α, lam, τ, β, x) = (1, 1, 2, 1, 1)` (satisfying `α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`,
`β > 0`, `x > 0`), `gmolPdfUnbracketed` evaluates to `1 / 8`, whereas both `gmolPdf` and
`deriv (gmolCdf 1 1 2 1) 1` equal `1 / 4`. -/
theorem gmolPdf_unbracketed_ne_deriv :
    gmolPdfUnbracketed 1 1 2 1 1 = 1 / 8 ∧
      gmolPdf 1 1 2 1 1 = 1 / 4 ∧
      deriv (gmolCdf 1 1 2 1) 1 = 1 / 4 ∧
      gmolPdfUnbracketed 1 1 2 1 1 ≠ deriv (gmolCdf 1 1 2 1) 1 := by
  have hpos : (0 : ℝ) < 1 := zero_lt_one
  have hunbr : gmolPdfUnbracketed 1 1 2 1 1 = 1 / 8 := by
    rw [gmolPdfUnbracketed_def, ite_eq_left hpos]
    norm_num
  have hpdf : gmolPdf 1 1 2 1 1 = 1 / 4 := by
    rw [gmolPdf_one_one, lomaxPdf_of_pos hpos]
    norm_num
  have hderiv : deriv (gmolCdf 1 1 2 1) 1 = 1 / 4 := by
    rw [(hasDerivAt_gmolCdf ⟨zero_lt_one, le_rfl⟩ two_pos zero_lt_one hpos).deriv, hpdf]
  exact ⟨hunbr, hpdf, hderiv, by rw [hunbr, hderiv]; norm_num⟩

/-- At `(α, lam, τ, β) = (1, 1, 2, 1)`, the unbracketed expression `gmolPdfUnbracketed 1 1 2 1`
integrates to `1 / 2 ≠ 1` over `(0, ∞)`. -/
theorem integral_gmolPdfUnbracketed_Ioi_eq_half :
    (∫ x in Set.Ioi (0 : ℝ), gmolPdfUnbracketed 1 1 2 1 x) = 1 / 2 ∧
      (∫ x in Set.Ioi (0 : ℝ), gmolPdfUnbracketed 1 1 2 1 x) ≠ 1 := by
  have hhalf : ∀ x : ℝ, gmolPdfUnbracketed 1 1 2 1 x = (1 / 2 : ℝ) * lomaxPdf 2 1 x := by
    intro x
    rw [gmolPdfUnbracketed_def, lomaxPdf_def]
    split_ifs with hx
    · simp only [sub_self, mul_zero, zero_mul, add_zero, mul_one, one_pow]
      ring
    · ring
  have hind : (Set.Ioi (0 : ℝ)).indicator (lomaxPdf 2 1) = lomaxPdf 2 1 := by
    ext x
    by_cases hx : 0 < x
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, lomaxPdf_of_nonpos (not_lt.mp hx)]
  have hint_eq : (∫ x in Set.Ioi (0 : ℝ), gmolPdfUnbracketed 1 1 2 1 x) = 1 / 2 := by
    simp_rw [hhalf]
    rw [integral_const_mul, ← integral_indicator measurableSet_Ioi, hind,
      integral_lomaxPdf_eq_one two_pos zero_lt_one, mul_one]
  exact ⟨hint_eq, by rw [hint_eq]; norm_num⟩

/-- Literal GMOL hazard rate expression printed in the source display, retaining
`(β + x) ^ (τ + 1)` in the denominator and omitting brackets around the numerator quadratic. -/
def gmolHrfPrinted (α lam τ β x : ℝ) : ℝ :=
  if 0 < x then
    (τ * β ^ τ * (1 - α) * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) ^ 2 +
      2 * α * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) + α * lam) /
      ((β + x) ^ (τ + 1) * (α + (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ)) *
        (α + (1 - α) * (1 - (β * (β + x)⁻¹) ^ τ)))
  else 0

/-- Definitional unfolding of `gmolHrfPrinted`. -/
theorem gmolHrfPrinted_def (α lam τ β x : ℝ) :
    gmolHrfPrinted α lam τ β x =
      if 0 < x then
        (τ * β ^ τ * (1 - α) * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) ^ 2 +
          2 * α * (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) + α * lam) /
          ((β + x) ^ (τ + 1) * (α + (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ)) *
            (α + (1 - α) * (1 - (β * (β + x)⁻¹) ^ τ)))
      else 0 := by
  rfl

/-- At `(α, lam, τ, β, x) = (1, 1, 2, 1, 1)`, the printed HRF evaluates to `1 / 8` (and the
numerator-bracketed variant retaining `β ^ τ / (β + x) ^ (τ + 1)` evaluates to `1 / 4`), whereas
both `gmolHrf 1 1 2 1 1` and `ProbabilityTheory.hazardRate (gmolMeasure 1 1 2 1) 1` equal `1`. -/
theorem gmolHrf_printed_ne_hazard :
    gmolHrfPrinted 1 1 2 1 1 = 1 / 8 ∧
      (2 : ℝ) * (1 : ℝ) ^ (2 : ℝ) * 1 / (((1 : ℝ) + 1) ^ ((2 : ℝ) + 1) * 1 * 1) = 1 / 4 ∧
      gmolHrf 1 1 2 1 1 = 1 ∧
      ProbabilityTheory.hazardRate (gmolMeasure 1 1 2 1) 1 = 1 ∧
      gmolHrfPrinted 1 1 2 1 1 ≠ ProbabilityTheory.hazardRate (gmolMeasure 1 1 2 1) 1 := by
  have hpos : (0 : ℝ) < 1 := zero_lt_one
  have hprinted : gmolHrfPrinted 1 1 2 1 1 = 1 / 8 := by
    rw [gmolHrfPrinted_def, ite_eq_left hpos]
    norm_num
  have hbrack : (2 : ℝ) * (1 : ℝ) ^ (2 : ℝ) * 1 / (((1 : ℝ) + 1) ^ ((2 : ℝ) + 1) * 1 * 1) =
      1 / 4 := by
    norm_num
  have hhrf : gmolHrf 1 1 2 1 1 = 1 := by
    rw [gmolHrf_one_one, ite_eq_left hpos]
    norm_num
  have hhaz : ProbabilityTheory.hazardRate (gmolMeasure 1 1 2 1) 1 = 1 := by
    rw [hazardRate_gmolMeasure ⟨zero_lt_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ two_pos zero_lt_one
      hpos, hhrf]
  exact ⟨hprinted, hbrack, hhrf, hhaz, by rw [hprinted, hhaz]; norm_num⟩

/-- At `α = 1` and `lam = -1 / 2` (which satisfies `|lam| ≤ 1`), `gmolCdf 1 (-1 / 2) 1 1 (1 / 4) =
-1 / 25 < 0`, so `gmolCdf 1 (-1 / 2) 1 1` is not a cumulative distribution function. -/
theorem gmolCdf_one_neg_half_neg :
    |(-1 / 2 : ℝ)| ≤ 1 ∧
      gmolCdf 1 (-1 / 2) 1 1 (1 / 4) = -1 / 25 ∧
      gmolCdf 1 (-1 / 2) 1 1 (1 / 4) < 0 ∧
      ¬ ProbabilityTheory.IsCdf (gmolCdf 1 (-1 / 2) 1 1) := by
  have habs : |(-1 / 2 : ℝ)| ≤ 1 := by norm_num
  have hval : gmolCdf 1 (-1 / 2) 1 1 (1 / 4) = -1 / 25 := by
    rw [gmolCdf_alpha_one, lomaxCdf_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    norm_num
  exact ⟨habs, hval, by rw [hval]; norm_num,
    fun hF ↦ (by rw [hval]; norm_num : ¬ (0 : ℝ) ≤ gmolCdf 1 (-1 / 2) 1 1 (1 / 4))
      (hF.nonneg (1 / 4))⟩

/-- Joint intended-domain non-vacuity witness at the non-degenerate parameter vector
`(α, lam, τ, β) = (1 / 5, 3 / 5, 1 / 2, 4 / 5)` with `α ≠ 1` and `lam ≠ 1`: establishes
probability-measure normalization, `IsCdf`, strict density positivity on `(0, ∞)`, exact CDF
recovery, and exact hazard-rate agreement. -/
theorem gmol_table1_scenario1_nonvacuity :
    (1 / 5 : ℝ) ∈ Set.Ioc 0 1 ∧
      (3 / 5 : ℝ) ∈ Set.Icc 0 1 ∧
      (1 / 5 : ℝ) ≠ 1 ∧
      (3 / 5 : ℝ) ≠ 1 ∧
      IsProbabilityMeasure (gmolMeasure (1 / 5) (3 / 5) (1 / 2) (4 / 5)) ∧
      ProbabilityTheory.IsCdf (gmolCdf (1 / 5) (3 / 5) (1 / 2) (4 / 5)) ∧
      (∀ x > 0, 0 < gmolPdf (1 / 5) (3 / 5) (1 / 2) (4 / 5) x) ∧
      ⇑(ProbabilityTheory.cdf (gmolMeasure (1 / 5) (3 / 5) (1 / 2) (4 / 5))) =
        gmolCdf (1 / 5) (3 / 5) (1 / 2) (4 / 5) ∧
      ∀ x > 0,
        ProbabilityTheory.hazardRate (gmolMeasure (1 / 5) (3 / 5) (1 / 2) (4 / 5)) x =
          gmolHrf (1 / 5) (3 / 5) (1 / 2) (4 / 5) x := by
  have hα : (1 / 5 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hlam : (3 / 5 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hτ : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < 4 / 5 := by norm_num
  exact ⟨hα, hlam, by norm_num, by norm_num,
    isProbabilityMeasure_gmolMeasure hα hlam hτ hβ,
    isCdf_gmolCdf hα hlam hτ hβ,
    fun _ hx ↦ gmolPdf_pos hα hlam hτ hβ hx,
    cdf_gmolMeasure hα hlam hτ hβ,
    fun _ hx ↦ hazardRate_gmolMeasure hα hlam hτ hβ hx⟩

end SpecialCasesAndCounterexamples

end Papers.arxiv_2510_13605
