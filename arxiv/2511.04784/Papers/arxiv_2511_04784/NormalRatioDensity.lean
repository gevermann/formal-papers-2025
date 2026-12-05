module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Maleki Almani, "Insights into
   Tail-Based and Order Statistics", arXiv:2511.04784, https://arxiv.org/abs/2511.04784.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Geary–Hinkley Decorrelation and Exact Normal Ratio Densities

Geary–Hinkley decorrelation and Hinkley's exact uncorrelated and correlated normal ratio
probability density functions for Hamidreza Maleki Almani, *Insights into Tail-Based and Order
Statistics* (`arXiv:2511.04784`), proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.04784».uncorrelatedNormalRatioA`,
  `Papers.«arxiv-2511.04784».uncorrelatedNormalRatioB`,
  `Papers.«arxiv-2511.04784».uncorrelatedNormalRatioPDF`,
  `Papers.«arxiv-2511.04784».gearyHinkley_decorrelation`,
  `Papers.«arxiv-2511.04784».uncorrelatedNormalRatio_exponent_identity`,
  `Papers.«arxiv-2511.04784».map_div_gaussianReal_eq_withDensity`,
  `Papers.«arxiv-2511.04784».map_div_sub_offset_multivariateGaussian_eq_withDensity`: Geary–Hinkley
  decorrelation and exact Hinkley density of a ratio of independent normal random variables and of
  a correlated bivariate Gaussian ratio after offset subtraction.
* `Papers.«arxiv-2511.04784».correlatedNormalRatioA`,
  `Papers.«arxiv-2511.04784».correlatedNormalRatioB`,
  `Papers.«arxiv-2511.04784».correlatedNormalRatioPDF`,
  `Papers.«arxiv-2511.04784».correlatedNormalRatio_exponent_identity`,
  `Papers.«arxiv-2511.04784».correlatedNormalRatioPDF_eq_uncorrelatedNormalRatioPDF_sub`,
  `Papers.«arxiv-2511.04784».map_add_div_gaussianReal_eq_withDensity`,
  `Papers.«arxiv-2511.04784».map_div_multivariateGaussian_eq_withDensity`: exact density of a
  correlated normal ratio via offset translation and directly from a correlated bivariate Gaussian
  law.

## Source correspondence

From `Ptail.tex` (`arXiv:2511.04784`, Section 6
`\label{sect: Asymp.Dist.Lamb}`, lines 940–1063):
* Lemma 6.2 (`\label{lmm: offset}`, lines 940–963): `gearyHinkley_decorrelation`,
  `uncorrelatedNormalRatio_exponent_identity`, `map_div_gaussianReal_eq_withDensity`, and
  `map_div_sub_offset_multivariateGaussian_eq_withDensity`.
* Theorem 6.3 (`\label{thm: exactratio}`, lines 1023–1041):
  `correlatedNormalRatio_exponent_identity`,
  `correlatedNormalRatioPDF_eq_uncorrelatedNormalRatioPDF_sub`,
  `map_add_div_gaussianReal_eq_withDensity`, and `map_div_multivariateGaussian_eq_withDensity`.

-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal MeasureTheory Topology

namespace Papers.arxiv_2511_04784

/-! ### 2. Geary–Hinkley Decorrelation and Uncorrelated Normal Ratio Density (Lemma 6.2) -/

/-- Scale denominator $\widetilde{A}(t) = \sqrt{t^2 / \tilde{\sigma}_n^2 + 1 / \sigma^2}$ in
Hinkley's uncorrelated normal ratio density. -/
def uncorrelatedNormalRatioA (σ_tilde σ t : ℝ) : ℝ :=
  √(t ^ 2 / σ_tilde ^ 2 + 1 / σ ^ 2)
/-- Unfolding identity for `uncorrelatedNormalRatioA`. -/
theorem uncorrelatedNormalRatioA_def (σ_tilde σ t : ℝ) :
    uncorrelatedNormalRatioA σ_tilde σ t = √(t ^ 2 / σ_tilde ^ 2 + 1 / σ ^ 2) := (rfl)
/-- Pointwise evaluation of `uncorrelatedNormalRatioA`. -/
@[simp, grind =] theorem uncorrelatedNormalRatioA_apply (σ_tilde σ t : ℝ) :
    uncorrelatedNormalRatioA σ_tilde σ t = √(t ^ 2 / σ_tilde ^ 2 + 1 / σ ^ 2) := (rfl)

/-- Linear numerator $\widetilde{B}(t) = (\tilde{\mu}_n / \tilde{\sigma}_n^2) t + \mu / \sigma^2$ in
Hinkley's uncorrelated normal ratio density. -/
def uncorrelatedNormalRatioB (μ_tilde σ_tilde μ σ t : ℝ) : ℝ :=
  (μ_tilde / σ_tilde ^ 2) * t + μ / σ ^ 2
/-- Unfolding identity for `uncorrelatedNormalRatioB`. -/
theorem uncorrelatedNormalRatioB_def (μ_tilde σ_tilde μ σ t : ℝ) :
    uncorrelatedNormalRatioB μ_tilde σ_tilde μ σ t =
      (μ_tilde / σ_tilde ^ 2) * t + μ / σ ^ 2 := (rfl)
/-- Pointwise evaluation of `uncorrelatedNormalRatioB`. -/
@[simp, grind =] theorem uncorrelatedNormalRatioB_apply (μ_tilde σ_tilde μ σ t : ℝ) :
    uncorrelatedNormalRatioB μ_tilde σ_tilde μ σ t =
      (μ_tilde / σ_tilde ^ 2) * t + μ / σ ^ 2 := (rfl)

/-- Exact probability density function $f_{\widetilde{\Lambda}_n}(t)$ of the ratio of two
independent noncentral normal random variables $\mathcal{N}(\tilde{\mu}_n, \tilde{\sigma}_n^2 / n)$
and $\mathcal{N}(\mu, \sigma^2 / n)$ (Lemma 6.2, display `(6.4)`). -/
def uncorrelatedNormalRatioPDF (n : ℕ) (μ_tilde σ_tilde μ σ t : ℝ) : ℝ :=
  √((n : ℝ) / (2 * Real.pi * σ ^ 2 * σ_tilde ^ 2)) *
    (uncorrelatedNormalRatioB μ_tilde σ_tilde μ σ t /
      uncorrelatedNormalRatioA σ_tilde σ t ^ 3) *
    Real.exp (-((n : ℝ) / 2) * (μ ^ 2 / σ ^ 2) *
      ((t - μ_tilde / μ) ^ 2 / (t ^ 2 + σ_tilde ^ 2 / σ ^ 2))) *
    TauCeti.Real.erf ((uncorrelatedNormalRatioB μ_tilde σ_tilde μ σ t /
      uncorrelatedNormalRatioA σ_tilde σ t) * √((n : ℝ) / 2)) +
  Real.exp (-((n : ℝ) / 2) * (μ_tilde ^ 2 / σ_tilde ^ 2 + μ ^ 2 / σ ^ 2)) /
    (Real.pi * σ * σ_tilde * uncorrelatedNormalRatioA σ_tilde σ t ^ 2)
/-- Unfolding identity for `uncorrelatedNormalRatioPDF`. -/
theorem uncorrelatedNormalRatioPDF_def (n : ℕ) (μ_tilde σ_tilde μ σ t : ℝ) :
    uncorrelatedNormalRatioPDF n μ_tilde σ_tilde μ σ t =
      √((n : ℝ) / (2 * Real.pi * σ ^ 2 * σ_tilde ^ 2)) *
        (uncorrelatedNormalRatioB μ_tilde σ_tilde μ σ t /
          uncorrelatedNormalRatioA σ_tilde σ t ^ 3) *
        Real.exp (-((n : ℝ) / 2) * (μ ^ 2 / σ ^ 2) *
          ((t - μ_tilde / μ) ^ 2 / (t ^ 2 + σ_tilde ^ 2 / σ ^ 2))) *
        TauCeti.Real.erf ((uncorrelatedNormalRatioB μ_tilde σ_tilde μ σ t /
          uncorrelatedNormalRatioA σ_tilde σ t) * √((n : ℝ) / 2)) +
      Real.exp (-((n : ℝ) / 2) * (μ_tilde ^ 2 / σ_tilde ^ 2 + μ ^ 2 / σ ^ 2)) /
        (Real.pi * σ * σ_tilde * uncorrelatedNormalRatioA σ_tilde σ t ^ 2) := (rfl)
/-- Pointwise evaluation of `uncorrelatedNormalRatioPDF`. -/
@[simp, grind =] theorem uncorrelatedNormalRatioPDF_apply (n : ℕ) (μ_tilde σ_tilde μ σ t : ℝ) :
    uncorrelatedNormalRatioPDF n μ_tilde σ_tilde μ σ t =
      √((n : ℝ) / (2 * Real.pi * σ ^ 2 * σ_tilde ^ 2)) *
        (uncorrelatedNormalRatioB μ_tilde σ_tilde μ σ t /
          uncorrelatedNormalRatioA σ_tilde σ t ^ 3) *
        Real.exp (-((n : ℝ) / 2) * (μ ^ 2 / σ ^ 2) *
          ((t - μ_tilde / μ) ^ 2 / (t ^ 2 + σ_tilde ^ 2 / σ ^ 2))) *
        TauCeti.Real.erf ((uncorrelatedNormalRatioB μ_tilde σ_tilde μ σ t /
          uncorrelatedNormalRatioA σ_tilde σ t) * √((n : ℝ) / 2)) +
      Real.exp (-((n : ℝ) / 2) * (μ_tilde ^ 2 / σ_tilde ^ 2 + μ ^ 2 / σ ^ 2)) /
        (Real.pi * σ * σ_tilde * uncorrelatedNormalRatioA σ_tilde σ t ^ 2) := (rfl)

/-- Nonnegativity of `uncorrelatedNormalRatioPDF` for nonnegative scale parameters `0 ≤ σ_tilde` and
`0 ≤ σ`. -/
theorem uncorrelatedNormalRatioPDF_nonneg (n : ℕ) (μ_tilde : ℝ) {σ_tilde : ℝ} (hσt : 0 ≤ σ_tilde)
    (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) :
    0 ≤ uncorrelatedNormalRatioPDF n μ_tilde σ_tilde μ σ t := by
  rw [uncorrelatedNormalRatioPDF_apply]
  set A := uncorrelatedNormalRatioA σ_tilde σ t
  set B := uncorrelatedNormalRatioB μ_tilde σ_tilde μ σ t
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hterm2 : 0 ≤ Real.exp (-((n : ℝ) / 2) * (μ_tilde ^ 2 / σ_tilde ^ 2 + μ ^ 2 / σ ^ 2)) /
      (Real.pi * σ * σ_tilde * A ^ 2) := div_nonneg (Real.exp_pos _).le (by positivity)
  have hBerf : 0 ≤ (B / A ^ 3) * TauCeti.Real.erf ((B / A) * √((n : ℝ) / 2)) := by
    rcases le_or_gt 0 B with hB | hB
    · exact mul_nonneg (div_nonneg hB (pow_nonneg hA_nn 3))
        (TauCeti.Real.erf_nonneg (mul_nonneg (div_nonneg hB hA_nn) (Real.sqrt_nonneg _)))
    · have harg_le : (B / A) * √((n : ℝ) / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hB.le hA_nn)
          (Real.sqrt_nonneg _)
      have hpos := TauCeti.Real.erf_nonneg
        (x := -((B / A) * √((n : ℝ) / 2))) (neg_nonneg.mpr harg_le)
      rw [TauCeti.Real.erf_neg] at hpos
      exact mul_nonneg_of_nonpos_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg hB.le (pow_nonneg hA_nn 3)) (by linarith)
  have hterm1 : 0 ≤ √((n : ℝ) / (2 * Real.pi * σ ^ 2 * σ_tilde ^ 2)) * (B / A ^ 3) *
      Real.exp (-((n : ℝ) / 2) * (μ ^ 2 / σ ^ 2) *
        ((t - μ_tilde / μ) ^ 2 / (t ^ 2 + σ_tilde ^ 2 / σ ^ 2))) *
      TauCeti.Real.erf ((B / A) * √((n : ℝ) / 2)) := by
    calc 0 ≤ (√((n : ℝ) / (2 * Real.pi * σ ^ 2 * σ_tilde ^ 2)) *
          Real.exp (-((n : ℝ) / 2) * (μ ^ 2 / σ ^ 2) *
            ((t - μ_tilde / μ) ^ 2 / (t ^ 2 + σ_tilde ^ 2 / σ ^ 2)))) *
          ((B / A ^ 3) * TauCeti.Real.erf ((B / A) * √((n : ℝ) / 2))) :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) hBerf
      _ = _ := by ring
  linarith

/-- **Geary–Hinkley decorrelation transformation** (Lemma 6.2): subtracting $(c_n / \sigma^2) z$
from $u$ produces an uncorrelated variable $\tilde{u} = u - (c_n / \sigma^2) z$ with variance
$(\sigma_n^2 - c_n^2 / \sigma^2) / n$ and decomposes the shifted ratio
$(\mu_n + u) / (\mu + z) - c_n / \sigma^2$ into $((\mu_n - \mu c_n / \sigma^2) + \tilde{u}) /
(\mu + z)$. -/
theorem gearyHinkley_decorrelation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {u z : Ω → ℝ} (hu : MemLp u 2 P) (hz : MemLp z 2 P)
    {n : ℕ} (hn : (n : ℝ) ≠ 0) {σ_n σ c_n : ℝ} (hσ : σ ≠ 0)
    (hcov : ProbabilityTheory.covariance u z P = c_n / (n : ℝ))
    (hvar_u : ProbabilityTheory.variance u P = σ_n ^ 2 / (n : ℝ))
    (hvar_z : ProbabilityTheory.variance z P = σ ^ 2 / (n : ℝ)) :
    let u_tilde : Ω → ℝ := fun ω ↦ u ω - (c_n / σ ^ 2) * z ω
    ProbabilityTheory.covariance u_tilde z P = 0 ∧
      ProbabilityTheory.variance u_tilde P = (σ_n ^ 2 - c_n ^ 2 / σ ^ 2) / (n : ℝ) ∧
      ∀ (μ_n μ : ℝ) (ω : Ω), μ + z ω ≠ 0 →
        (μ_n + u ω) / (μ + z ω) - c_n / σ ^ 2 =
          ((μ_n - μ * c_n / σ ^ 2) + u_tilde ω) / (μ + z ω) := by
  dsimp only
  let α : ℝ := c_n / σ ^ 2
  have hsub : (fun ω ↦ u ω - α * z ω) = u - α • z := funext fun ω ↦ rfl
  have hadd : (fun ω ↦ u ω - α * z ω) = u + (-α) • z :=
    funext fun ω ↦ by simp [sub_eq_add_neg]
  have hcov_tilde : ProbabilityTheory.covariance (fun ω ↦ u ω - α * z ω) z P = 0 := by
    rw [hsub, ProbabilityTheory.covariance_sub_left hu (hz.const_smul α) hz,
      ProbabilityTheory.covariance_smul_left,
      ProbabilityTheory.covariance_self hz.aemeasurable, hcov, hvar_z]
    dsimp [α]; field_simp [hn, hσ]; ring
  have hvar_tilde : ProbabilityTheory.variance (fun ω ↦ u ω - α * z ω) P =
      (σ_n ^ 2 - c_n ^ 2 / σ ^ 2) / (n : ℝ) := by
    rw [hadd, ProbabilityTheory.variance_add hu (hz.const_smul (-α)),
      ProbabilityTheory.variance_smul, ProbabilityTheory.covariance_smul_right,
      hvar_u, hvar_z, hcov]
    dsimp [α]; field_simp [hn, hσ]; ring
  refine ⟨hcov_tilde, hvar_tilde, fun μ_n μ ω hden ↦ ?_⟩
  field_simp [hden, hσ]; ring

/-- Exponent completion-of-squares identity for Hinkley's uncorrelated normal ratio density
(display `(6.5)`, line 1014). -/
theorem uncorrelatedNormalRatio_exponent_identity {μ_tilde σ_tilde μ σ t : ℝ}
    (hσt : σ_tilde ≠ 0) (hσ : σ ≠ 0) (hμ : μ ≠ 0) :
    (1 / 2 : ℝ) * ((μ_tilde ^ 2 / σ_tilde ^ 2 + μ ^ 2 / σ ^ 2) -
      uncorrelatedNormalRatioB μ_tilde σ_tilde μ σ t ^ 2 /
        uncorrelatedNormalRatioA σ_tilde σ t ^ 2) =
    (1 / 2 : ℝ) * (μ ^ 2 / σ ^ 2) *
      ((t - μ_tilde / μ) ^ 2 / (t ^ 2 + σ_tilde ^ 2 / σ ^ 2)) := by
  have hA_pos : 0 < t ^ 2 / σ_tilde ^ 2 + 1 / σ ^ 2 := by positivity
  have hA_sq : uncorrelatedNormalRatioA σ_tilde σ t ^ 2 = t ^ 2 / σ_tilde ^ 2 + 1 / σ ^ 2 :=
    Real.sq_sqrt hA_pos.le
  have hden2 : t ^ 2 + σ_tilde ^ 2 / σ ^ 2 ≠ 0 := by positivity
  rw [uncorrelatedNormalRatioB_apply, hA_sq]
  field_simp [hσt, hσ, hμ, hA_pos.ne', hden2]; ring

private lemma integral_Ioi_mul_exp_neg_sq {α m₀ : ℝ} (hα : 0 < α) :
    (∫ y in Set.Ioi (0 : ℝ), (y - m₀) * Real.exp (-α * (y - m₀) ^ 2)) =
      (2 * α)⁻¹ * Real.exp (-α * m₀ ^ 2) := by
  let F : ℝ → ℝ := fun y ↦ -(2 * α)⁻¹ * Real.exp (-α * (y - m₀) ^ 2)
  have hF_deriv : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt F ((y - m₀) * Real.exp (-α * (y - m₀) ^ 2)) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun x ↦ -α * (x - m₀) ^ 2) (-α * (2 * (y - m₀))) y := by
      simpa using (((hasDerivAt_id y).sub_const m₀).pow 2).const_mul (-α)
    refine (h1.exp.const_mul (-(2 * α)⁻¹)).congr_deriv ?_
    field_simp [hα.ne']
  have hF_lim : Tendsto F atTop (nhds 0) := by
    have hquad : Tendsto (fun y : ℝ ↦ -α * (y - m₀) ^ 2) atTop atBot :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_id.atTop_add (tendsto_const_nhds (x := -m₀)))).const_mul_atTop_of_neg
        (neg_lt_zero.mpr hα)
    simpa [F] using (Real.tendsto_exp_atBot.comp hquad).const_mul (-(2 * α)⁻¹)
  simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv
    ((integrable_mul_exp_neg_mul_sq hα).comp_sub_right m₀).integrableOn hF_lim

private lemma integral_Iic_neg_mul_exp_neg_sq {α m₀ : ℝ} (hα : 0 < α) :
    (∫ y in Set.Iic (0 : ℝ), -(y - m₀) * Real.exp (-α * (y - m₀) ^ 2)) =
      (2 * α)⁻¹ * Real.exp (-α * m₀ ^ 2) := by
  rw [MeasureTheory.integral_Iic_eq_integral_Iio,
    ← MeasureTheory.integral_indicator measurableSet_Iio,
    ← MeasureTheory.integral_neg_eq_self
      (fun u ↦ (Set.Iio (0 : ℝ)).indicator
        (fun x ↦ -(x - m₀) * Real.exp (-α * (x - m₀) ^ 2)) u)]
  have hcongr : (∫ y : ℝ, (Set.Iio (0 : ℝ)).indicator
        (fun x ↦ -(x - m₀) * Real.exp (-α * (x - m₀) ^ 2)) (-y)) =
      ∫ y : ℝ, (Set.Ioi (0 : ℝ)).indicator
        (fun x ↦ (x - (-m₀)) * Real.exp (-α * (x - (-m₀)) ^ 2)) y := by
    congr 1; ext y; by_cases hy : 0 < y
    · have hy' : -y ∈ Set.Iio (0 : ℝ) := by simp [hy]
      simp [hy, hy']; ring_nf
    · have hy' : -y ∉ Set.Iio (0 : ℝ) := by simp [hy]
      simp [hy, hy']
  rw [hcongr, MeasureTheory.integral_indicator measurableSet_Ioi,
    integral_Ioi_mul_exp_neg_sq hα]
  ring_nf

private lemma integral_Ioi_sub_Iic_exp_neg_sq {α m₀ : ℝ} (hα : 0 < α) :
    (∫ y in Set.Ioi (0 : ℝ), Real.exp (-α * (y - m₀) ^ 2)) -
      (∫ y in Set.Iic (0 : ℝ), Real.exp (-α * (y - m₀) ^ 2)) =
    √(Real.pi / α) * TauCeti.Real.erf (√α * m₀) := by
  have hint_g : Integrable (fun u : ℝ ↦ Real.exp (-α * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq hα
  have hshift_Ioi : (∫ y in Set.Ioi (0 : ℝ), Real.exp (-α * (y - m₀) ^ 2)) =
      ∫ u in Set.Ioi (-m₀), Real.exp (-α * u ^ 2) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_sub_right_eq_self
        (fun u ↦ (Set.Ioi (-m₀)).indicator (fun x ↦ Real.exp (-α * x ^ 2)) u) m₀]
    congr 1; ext y; by_cases hy : 0 < y <;> simp [hy]
  have hshift_Iic : (∫ y in Set.Iic (0 : ℝ), Real.exp (-α * (y - m₀) ^ 2)) =
      ∫ u in Set.Iic (-m₀), Real.exp (-α * u ^ 2) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iic,
      ← MeasureTheory.integral_indicator measurableSet_Iic,
      ← MeasureTheory.integral_sub_right_eq_self
        (fun u ↦ (Set.Iic (-m₀)).indicator (fun x ↦ Real.exp (-α * x ^ 2)) u) m₀]
    congr 1; ext y; by_cases hy : y ≤ 0 <;> simp [hy]
  rw [hshift_Ioi, hshift_Iic]
  suffices hnonneg : ∀ c : ℝ, 0 ≤ c →
      (∫ u in Set.Ioi (-c), Real.exp (-α * u ^ 2)) -
        (∫ u in Set.Iic (-c), Real.exp (-α * u ^ 2)) =
      √(Real.pi / α) * TauCeti.Real.erf (√α * c) by
    rcases le_or_gt 0 m₀ with hm | hm
    · exact hnonneg m₀ hm
    · have h1 := hnonneg (-m₀) (by linarith)
      rw [neg_neg, mul_neg, TauCeti.Real.erf_neg, mul_neg] at h1
      have hneg_Ioi : (∫ u in Set.Ioi m₀, Real.exp (-α * u ^ 2)) =
          ∫ u in Set.Iic (-m₀), Real.exp (-α * u ^ 2) := by
        rw [MeasureTheory.integral_Iic_eq_integral_Iio,
          ← MeasureTheory.integral_indicator measurableSet_Ioi,
          ← MeasureTheory.integral_indicator measurableSet_Iio,
          ← MeasureTheory.integral_neg_eq_self
            (fun u ↦ (Set.Iio (-m₀)).indicator (fun x ↦ Real.exp (-α * x ^ 2)) u)]
        congr 1; ext u; by_cases hu : m₀ < u <;> simp [hu]
      have hneg_Iic : (∫ u in Set.Iic m₀, Real.exp (-α * u ^ 2)) =
          ∫ u in Set.Ioi (-m₀), Real.exp (-α * u ^ 2) := by
        rw [MeasureTheory.integral_Iic_eq_integral_Iio,
          ← MeasureTheory.integral_indicator measurableSet_Iio,
          ← MeasureTheory.integral_indicator measurableSet_Ioi,
          ← MeasureTheory.integral_neg_eq_self
            (fun u ↦ (Set.Ioi (-m₀)).indicator (fun x ↦ Real.exp (-α * x ^ 2)) u)]
        congr 1; ext u; by_cases hu : u < m₀ <;> simp [hu]
      linarith
  intro c hc
  have hIoc_symm : (∫ u in Set.Ioc (-c) 0, Real.exp (-α * u ^ 2)) =
      ∫ u in Set.Ioc 0 c, Real.exp (-α * u ^ 2) := by
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_neg_eq_self
        (fun u ↦ (Set.Ioo 0 c).indicator (fun x ↦ Real.exp (-α * x ^ 2)) u)]
    congr 1; ext u; by_cases hu : -c < u ∧ u < 0
    · have hu' : -u ∈ Set.Ioo 0 c := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simp [hu, hu']
    · have hu' : -u ∉ Set.Ioo 0 c := fun h ↦ hu ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [hu, hu']
  have hIic_symm : (∫ u in Set.Iic (-c), Real.exp (-α * u ^ 2)) =
      ∫ u in Set.Ioi c, Real.exp (-α * u ^ 2) := by
    rw [MeasureTheory.integral_Iic_eq_integral_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_neg_eq_self
        (fun u ↦ (Set.Ioi c).indicator (fun x ↦ Real.exp (-α * x ^ 2)) u)]
    congr 1; ext u; by_cases hu : u < -c
    · simp [hu, show c < -u by linarith]
    · simp [hu, show ¬(c < -u) by linarith]
  have hsplit1 : (∫ u in Set.Ioi (-c), Real.exp (-α * u ^ 2)) =
      (∫ u in Set.Ioc (-c) 0, Real.exp (-α * u ^ 2)) +
        ∫ u in Set.Ioi 0, Real.exp (-α * u ^ 2) := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint_g.integrableOn hint_g.integrableOn, Set.Ioc_union_Ioi_eq_Ioi (by linarith)]
  have hsplit2 : (∫ u in Set.Ioi 0, Real.exp (-α * u ^ 2)) =
      (∫ u in Set.Ioc 0 c, Real.exp (-α * u ^ 2)) +
        ∫ u in Set.Ioi c, Real.exp (-α * u ^ 2) := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint_g.integrableOn hint_g.integrableOn, Set.Ioc_union_Ioi_eq_Ioi hc]
  have hdiff : (∫ u in Set.Ioi (-c), Real.exp (-α * u ^ 2)) -
      (∫ u in Set.Iic (-c), Real.exp (-α * u ^ 2)) =
      2 * ∫ u in (0 : ℝ)..c, Real.exp (-α * u ^ 2) := by
    rw [intervalIntegral.integral_of_le hc, hsplit1, hsplit2, hIoc_symm, hIic_symm]; ring
  rw [hdiff, TauCeti.Real.erf_def]
  have hsqrt_pos : 0 < √α := Real.sqrt_pos.mpr hα
  have hsub : (∫ w in (0 : ℝ)..(√α * c), Real.exp (-w ^ 2)) =
      √α * ∫ u in (0 : ℝ)..c, Real.exp (-α * u ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun w : ℝ ↦ Real.exp (-w ^ 2)) hsqrt_pos.ne' (a := 0) (b := c)
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hrew : (∫ u in (0 : ℝ)..c, Real.exp (-(√α * u) ^ 2)) =
        ∫ u in (0 : ℝ)..c, Real.exp (-α * u ^ 2) :=
      intervalIntegral.integral_congr fun u _ ↦ by
        congr 1; rw [mul_pow, Real.sq_sqrt hα.le]; ring
    rw [hrew] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
  rw [hsub, Real.sqrt_div Real.pi_pos.le]
  field_simp [hsqrt_pos.ne']

private lemma integrable_abs_mul_exp_neg_sq {α m₀ : ℝ} (hα : 0 < α) :
    Integrable (fun y : ℝ ↦ |y| * Real.exp (-α * (y - m₀) ^ 2)) volume := by
  have hg1 : Integrable (fun u : ℝ ↦ |u| * Real.exp (-α * u ^ 2)) volume :=
    (integrable_mul_exp_neg_mul_sq hα).norm.congr (Eventually.of_forall fun u ↦ by
      simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
  have hg : Integrable (fun u : ℝ ↦ (|u| + |m₀|) * Real.exp (-α * u ^ 2)) volume :=
    (hg1.add ((integrable_exp_neg_mul_sq hα).const_mul |m₀|)).congr
      (Eventually.of_forall fun u ↦ by simp only [Pi.add_apply]; ring)
  refine (hg.comp_sub_right m₀).mono'
    ((continuous_abs.mul (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)))).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg y) (Real.exp_pos _).le)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc |y| = |(y - m₀) + m₀| := by ring_nf
    _ ≤ |y - m₀| + |m₀| := abs_add_le _ _

private lemma integral_abs_mul_exp_neg_sq {α m₀ : ℝ} (hα : 0 < α) :
    (∫ y : ℝ, |y| * Real.exp (-α * (y - m₀) ^ 2)) =
      α⁻¹ * Real.exp (-α * m₀ ^ 2) +
        m₀ * √(Real.pi / α) * TauCeti.Real.erf (√α * m₀) := by
  have hsplit : (∫ y : ℝ, |y| * Real.exp (-α * (y - m₀) ^ 2)) =
      (∫ y in Set.Iic (0 : ℝ), |y| * Real.exp (-α * (y - m₀) ^ 2)) +
        ∫ y in Set.Ioi (0 : ℝ), |y| * Real.exp (-α * (y - m₀) ^ 2) := by
    rw [← Set.compl_Iic]
    exact (integral_add_compl (μ := volume) (s := Set.Iic (0 : ℝ))
      measurableSet_Iic (integrable_abs_mul_exp_neg_sq hα)).symm
  have hint_g_shift : Integrable (fun y : ℝ ↦ Real.exp (-α * (y - m₀) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hα).comp_sub_right m₀
  have hpos_part : (∫ y in Set.Ioi (0 : ℝ), |y| * Real.exp (-α * (y - m₀) ^ 2)) =
      (2 * α)⁻¹ * Real.exp (-α * m₀ ^ 2) +
        m₀ * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-α * (y - m₀) ^ 2) := by
    have hcongr : (∫ y in Set.Ioi (0 : ℝ), |y| * Real.exp (-α * (y - m₀) ^ 2)) =
        ∫ y in Set.Ioi (0 : ℝ), ((y - m₀) * Real.exp (-α * (y - m₀) ^ 2) +
          m₀ * Real.exp (-α * (y - m₀) ^ 2)) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by rw [abs_of_pos hy]; ring
    rw [hcongr, integral_add ((integrable_mul_exp_neg_mul_sq hα).comp_sub_right m₀).integrableOn
      (hint_g_shift.const_mul m₀).integrableOn, integral_Ioi_mul_exp_neg_sq hα, integral_const_mul]
  have hneg_part : (∫ y in Set.Iic (0 : ℝ), |y| * Real.exp (-α * (y - m₀) ^ 2)) =
      (2 * α)⁻¹ * Real.exp (-α * m₀ ^ 2) -
        m₀ * ∫ y in Set.Iic (0 : ℝ), Real.exp (-α * (y - m₀) ^ 2) := by
    have hcongr : (∫ y in Set.Iic (0 : ℝ), |y| * Real.exp (-α * (y - m₀) ^ 2)) =
        ∫ y in Set.Iic (0 : ℝ), (-(y - m₀) * Real.exp (-α * (y - m₀) ^ 2) +
          (-m₀) * Real.exp (-α * (y - m₀) ^ 2)) :=
      setIntegral_congr_fun measurableSet_Iic fun y hy ↦ by rw [abs_of_nonpos hy]; ring
    have hint_neg : IntegrableOn (fun y : ℝ ↦ -(y - m₀) * Real.exp (-α * (y - m₀) ^ 2))
        (Set.Iic (0 : ℝ)) volume :=
      (((integrable_mul_exp_neg_mul_sq hα).neg).comp_sub_right m₀).integrableOn.congr_fun
        (fun y _ ↦ by simp only [Pi.neg_apply]; ring) measurableSet_Iic
    rw [hcongr, integral_add hint_neg
      (hint_g_shift.const_mul (-m₀)).integrableOn, integral_Iic_neg_mul_exp_neg_sq hα,
      integral_const_mul]
    ring
  have hhalf : (2 * α)⁻¹ * Real.exp (-α * m₀ ^ 2) + (2 * α)⁻¹ * Real.exp (-α * m₀ ^ 2) =
      α⁻¹ * Real.exp (-α * m₀ ^ 2) := by field_simp [hα.ne']; ring
  calc (∫ y : ℝ, |y| * Real.exp (-α * (y - m₀) ^ 2))
      = ((2 * α)⁻¹ * Real.exp (-α * m₀ ^ 2) -
          m₀ * ∫ y in Set.Iic (0 : ℝ), Real.exp (-α * (y - m₀) ^ 2)) +
        ((2 * α)⁻¹ * Real.exp (-α * m₀ ^ 2) +
          m₀ * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-α * (y - m₀) ^ 2)) := by
        rw [hsplit, hneg_part, hpos_part]
    _ = ((2 * α)⁻¹ * Real.exp (-α * m₀ ^ 2) + (2 * α)⁻¹ * Real.exp (-α * m₀ ^ 2)) +
        m₀ * ((∫ y in Set.Ioi (0 : ℝ), Real.exp (-α * (y - m₀) ^ 2)) -
          (∫ y in Set.Iic (0 : ℝ), Real.exp (-α * (y - m₀) ^ 2))) := by ring
    _ = α⁻¹ * Real.exp (-α * m₀ ^ 2) +
        m₀ * √(Real.pi / α) * TauCeti.Real.erf (√α * m₀) := by
        rw [hhalf, integral_Ioi_sub_Iic_exp_neg_sq (m₀ := m₀) hα]; ring

private lemma gaussian_product_quad_identity {n : ℕ} (hn : 1 ≤ n)
    {μ_tilde σ_tilde μ σ t y : ℝ} (hσt : 0 < σ_tilde) (hσ : 0 < σ) :
    let A := uncorrelatedNormalRatioA σ_tilde σ t;
    let B := uncorrelatedNormalRatioB μ_tilde σ_tilde μ σ t;
    -(t * y - μ_tilde) ^ 2 / (2 * (σ_tilde ^ 2 / (n : ℝ))) +
      -(y - μ) ^ 2 / (2 * (σ ^ 2 / (n : ℝ))) =
    -((n : ℝ) / 2) * ((μ_tilde ^ 2 / σ_tilde ^ 2 + μ ^ 2 / σ ^ 2) - B ^ 2 / A ^ 2) +
      (-((n : ℝ) * A ^ 2 / 2) * (y - B / A ^ 2) ^ 2) := by
  dsimp only [uncorrelatedNormalRatioB]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hA_sq_pos : 0 < t ^ 2 / σ_tilde ^ 2 + 1 / σ ^ 2 := by positivity
  have hA_sq : uncorrelatedNormalRatioA σ_tilde σ t ^ 2 = t ^ 2 / σ_tilde ^ 2 + 1 / σ ^ 2 :=
    Real.sq_sqrt hA_sq_pos.le
  rw [hA_sq]
  field_simp [hn_pos.ne', hσt.ne', hσ.ne', hA_sq_pos.ne']
  ring

private lemma hinkley_inner_integral {n : ℕ} (hn : 1 ≤ n) {μ_tilde σ_tilde μ σ t : ℝ}
    (hσt : 0 < σ_tilde) (hσ : 0 < σ) (hμ : μ ≠ 0) :
    let v₁ : ℝ≥0 := ⟨σ_tilde ^ 2 / (n : ℝ), by positivity⟩
    let v₂ : ℝ≥0 := ⟨σ ^ 2 / (n : ℝ), by positivity⟩
    (∫ y : ℝ, |y| * ProbabilityTheory.gaussianPDFReal μ_tilde v₁ (t * y) *
        ProbabilityTheory.gaussianPDFReal μ v₂ y) =
      uncorrelatedNormalRatioPDF n μ_tilde σ_tilde μ σ t := by
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let v₁ : ℝ≥0 := ⟨σ_tilde ^ 2 / (n : ℝ), by positivity⟩
  let v₂ : ℝ≥0 := ⟨σ ^ 2 / (n : ℝ), by positivity⟩
  let A : ℝ := uncorrelatedNormalRatioA σ_tilde σ t
  let B : ℝ := uncorrelatedNormalRatioB μ_tilde σ_tilde μ σ t
  have hA_sq_pos : 0 < t ^ 2 / σ_tilde ^ 2 + 1 / σ ^ 2 := by positivity
  have hA_pos : 0 < A := Real.sqrt_pos.mpr hA_sq_pos
  have hA_sq : A ^ 2 = t ^ 2 / σ_tilde ^ 2 + 1 / σ ^ 2 := Real.sq_sqrt hA_sq_pos.le
  let α : ℝ := (n : ℝ) * A ^ 2 / 2
  let m₀ : ℝ := B / A ^ 2
  have hα_pos : 0 < α := by positivity
  let C_exp : ℝ := -((n : ℝ) / 2) * ((μ_tilde ^ 2 / σ_tilde ^ 2 + μ ^ 2 / σ ^ 2) - B ^ 2 / A ^ 2)
  have hpt_eq (y : ℝ) :
      |y| * ProbabilityTheory.gaussianPDFReal μ_tilde v₁ (t * y) *
        ProbabilityTheory.gaussianPDFReal μ v₂ y =
      ((√(2 * Real.pi * (v₁ : ℝ)) * √(2 * Real.pi * (v₂ : ℝ)))⁻¹ * Real.exp C_exp) *
        (|y| * Real.exp (-α * (y - m₀) ^ 2)) := by
    rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
    have hv₁_coe : (v₁ : ℝ) = σ_tilde ^ 2 / (n : ℝ) := rfl
    have hv₂_coe : (v₂ : ℝ) = σ ^ 2 / (n : ℝ) := rfl
    have hquad := gaussian_product_quad_identity (μ_tilde := μ_tilde) (μ := μ) (t := t) (y := y)
      hn hσt hσ
    calc _ = ((√(2 * Real.pi * (v₁ : ℝ)) * √(2 * Real.pi * (v₂ : ℝ)))⁻¹ *
            (Real.exp (-(t * y - μ_tilde) ^ 2 / (2 * (σ_tilde ^ 2 / (n : ℝ)))) *
              Real.exp (-(y - μ) ^ 2 / (2 * (σ ^ 2 / (n : ℝ)))))) * |y| := by
          rw [hv₁_coe, hv₂_coe]; ring
      _ = ((√(2 * Real.pi * (v₁ : ℝ)) * √(2 * Real.pi * (v₂ : ℝ)))⁻¹ *
            Real.exp (C_exp + (-α * (y - m₀) ^ 2))) * |y| := by rw [← Real.exp_add, hquad]
      _ = _ := by rw [Real.exp_add]; ring
  conv_lhs => arg 2; ext y; rw [hpt_eq y]
  rw [integral_const_mul, integral_abs_mul_exp_neg_sq hα_pos]
  have hsqrt_prod : √(2 * Real.pi * (v₁ : ℝ)) * √(2 * Real.pi * (v₂ : ℝ)) =
      2 * Real.pi * σ * σ_tilde / (n : ℝ) := by
    have hv₁_coe : (v₁ : ℝ) = σ_tilde ^ 2 / (n : ℝ) := rfl
    have hv₂_coe : (v₂ : ℝ) = σ ^ 2 / (n : ℝ) := rfl
    rw [hv₁_coe, hv₂_coe, ← Real.sqrt_mul (by positivity)]
    have hsq : (2 * Real.pi * (σ_tilde ^ 2 / (n : ℝ))) * (2 * Real.pi * (σ ^ 2 / (n : ℝ))) =
        (2 * Real.pi * σ * σ_tilde / (n : ℝ)) ^ 2 := by field_simp [hn_pos.ne']
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hexp_shift : Real.exp C_exp * Real.exp (-α * m₀ ^ 2) =
      Real.exp (-((n : ℝ) / 2) * (μ_tilde ^ 2 / σ_tilde ^ 2 + μ ^ 2 / σ ^ 2)) := by
    rw [← Real.exp_add]; congr 1; dsimp [C_exp, α, m₀]
    field_simp [(sq_pos_of_pos hA_pos).ne']; ring
  have hexp_erf : C_exp = -((n : ℝ) / 2) * (μ ^ 2 / σ ^ 2) *
      ((t - μ_tilde / μ) ^ 2 / (t ^ 2 + σ_tilde ^ 2 / σ ^ 2)) := by
    have hid := uncorrelatedNormalRatio_exponent_identity
      (μ_tilde := μ_tilde) hσt.ne' hσ.ne' hμ (t := t)
    calc C_exp = -(n : ℝ) * ((1 / 2 : ℝ) *
          ((μ_tilde ^ 2 / σ_tilde ^ 2 + μ ^ 2 / σ ^ 2) - B ^ 2 / A ^ 2)) := by dsimp [C_exp]; ring
      _ = -(n : ℝ) * ((1 / 2 : ℝ) * (μ ^ 2 / σ ^ 2) *
          ((t - μ_tilde / μ) ^ 2 / (t ^ 2 + σ_tilde ^ 2 / σ ^ 2))) := by dsimp [B, A]; rw [hid]
      _ = _ := by ring
  have hden_α : √α = A * √((n : ℝ) / 2) := by
    dsimp [α]
    rw [show (n : ℝ) * A ^ 2 / 2 = A ^ 2 * ((n : ℝ) / 2) by ring,
      Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA_pos.le]
  have harg_erf : √α * m₀ = (B / A) * √((n : ℝ) / 2) := by
    rw [hden_α]; dsimp [m₀]; field_simp [hA_pos.ne']
  have hpref_erf : (√(2 * Real.pi * (v₁ : ℝ)) * √(2 * Real.pi * (v₂ : ℝ)))⁻¹ *
      (m₀ * √(Real.pi / α)) =
      √((n : ℝ) / (2 * Real.pi * σ ^ 2 * σ_tilde ^ 2)) * (B / A ^ 3) := by
    rw [hsqrt_prod, Real.sqrt_div Real.pi_pos.le, hden_α, Real.sqrt_div hn_pos.le 2]
    dsimp [m₀]
    have hbig : √((n : ℝ) / (2 * Real.pi * σ ^ 2 * σ_tilde ^ 2)) =
        √(n : ℝ) / (√2 * √Real.pi * σ * σ_tilde) := by
      rw [Real.sqrt_div hn_pos.le]; congr 1
      have hsq : (√2 * √Real.pi * σ * σ_tilde) ^ 2 = 2 * Real.pi * σ ^ 2 * σ_tilde ^ 2 := by
        calc _ = (√2 ^ 2) * (√Real.pi ^ 2) * σ ^ 2 * σ_tilde ^ 2 := by ring
          _ = 2 * Real.pi * σ ^ 2 * σ_tilde ^ 2 := by
            rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt Real.pi_pos.le]
      rw [← hsq, Real.sqrt_sq (by positivity)]
    rw [hbig]
    have hpi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have h2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    calc (2 * Real.pi * σ * σ_tilde / (n : ℝ))⁻¹ *
          (B / A ^ 2 * (√Real.pi / (A * (√(n : ℝ) / √2))))
        = ((n : ℝ) / (2 * Real.pi * σ * σ_tilde)) *
            (B / A ^ 2 * (√Real.pi / (A * (√(n : ℝ) / √2)))) := by rw [inv_div]
      _ = (√(n : ℝ) ^ 2 / (√2 ^ 2 * √Real.pi ^ 2 * σ * σ_tilde)) *
            (B / A ^ 2 * (√Real.pi / (A * (√(n : ℝ) / √2)))) := by
          rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt zero_le_two, Real.sq_sqrt Real.pi_pos.le]
      _ = (√(n : ℝ) / (√2 * √Real.pi * σ * σ_tilde)) * (B / A ^ 3) := by
          field_simp [hn_ne, hpi_ne, h2_ne, hA_pos.ne', hσ.ne', hσt.ne']
  have hpref_const : (√(2 * Real.pi * (v₁ : ℝ)) * √(2 * Real.pi * (v₂ : ℝ)))⁻¹ * α⁻¹ =
      (Real.pi * σ * σ_tilde * A ^ 2)⁻¹ := by
    rw [hsqrt_prod]; dsimp [α]
    field_simp [hn_pos.ne', hσ.ne', hσt.ne', (sq_pos_of_pos hA_pos).ne']
  rw [uncorrelatedNormalRatioPDF_apply]
  dsimp only [A, B] at hpref_erf hpref_const hexp_erf hexp_shift harg_erf
  calc ((√(2 * Real.pi * (v₁ : ℝ)) * √(2 * Real.pi * (v₂ : ℝ)))⁻¹ * Real.exp C_exp) *
          (α⁻¹ * Real.exp (-α * m₀ ^ 2) + m₀ * √(Real.pi / α) * TauCeti.Real.erf (√α * m₀))
      = ((√(2 * Real.pi * (v₁ : ℝ)) * √(2 * Real.pi * (v₂ : ℝ)))⁻¹ *
            (m₀ * √(Real.pi / α))) * Real.exp C_exp * TauCeti.Real.erf (√α * m₀) +
          ((√(2 * Real.pi * (v₁ : ℝ)) * √(2 * Real.pi * (v₂ : ℝ)))⁻¹ * α⁻¹) *
            (Real.exp C_exp * Real.exp (-α * m₀ ^ 2)) := by ring
    _ = _ := by
        rw [hpref_erf, hexp_shift, hexp_erf, harg_erf, hpref_const, div_eq_inv_mul]; ring

/-- **Exact probability density of a ratio of independent normal random variables** (Lemma 6.2;
Hinkley 1969): if $X \sim \mathcal{N}(\tilde{\mu}_n, \tilde{\sigma}_n^2 / n)$ and
$Y \sim \mathcal{N}(\mu, \sigma^2 / n)$ are independent with $\tilde{\sigma}_n > 0$, $\sigma > 0$,
$\mu \ne 0$, and $n \ge 1$, then the law of $X / Y$ has Lebesgue density
`uncorrelatedNormalRatioPDF n μ_tilde σ_tilde μ σ`. -/
theorem map_div_gaussianReal_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {n : ℕ} (hn : 1 ≤ n) {μ_tilde σ_tilde μ σ : ℝ}
    (hσt : 0 < σ_tilde) (hσ : 0 < σ) (hμ : μ ≠ 0)
    (hindep : ProbabilityTheory.IndepFun X Y P)
    (hX : ProbabilityTheory.HasLaw X
      (ProbabilityTheory.gaussianReal μ_tilde
        ⟨σ_tilde ^ 2 / (n : ℝ), by positivity⟩) P)
    (hY : ProbabilityTheory.HasLaw Y
      (ProbabilityTheory.gaussianReal μ
        ⟨σ ^ 2 / (n : ℝ), by positivity⟩) P) :
    P.map (fun ω ↦ X ω / Y ω) =
      volume.withDensity
        (fun t ↦ ENNReal.ofReal (uncorrelatedNormalRatioPDF n μ_tilde σ_tilde μ σ t)) := by
  let _ : IsProbabilityMeasure P :=
    @ProbabilityTheory.HasLaw.isProbabilityMeasure _ _ _ _ _ _ P
      (ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _) hX
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let v₁ : ℝ≥0 := ⟨σ_tilde ^ 2 / (n : ℝ), by positivity⟩
  let v₂ : ℝ≥0 := ⟨σ ^ 2 / (n : ℝ), by positivity⟩
  have hv₁ : v₁ ≠ 0 := by
    intro h; have h0 : (v₁ : ℝ) = 0 := congrArg NNReal.toReal h; dsimp [v₁] at h0
    have hpos : (0 : ℝ) < σ_tilde ^ 2 / (n : ℝ) := by positivity
    exact hpos.ne' h0
  have hv₂ : v₂ ≠ 0 := by
    intro h; have h0 : (v₂ : ℝ) = 0 := congrArg NNReal.toReal h; dsimp [v₂] at h0
    have hpos : (0 : ℝ) < σ ^ 2 / (n : ℝ) := by positivity
    exact hpos.ne' h0
  let ν₁ : Measure ℝ := ProbabilityTheory.gaussianReal μ_tilde v₁
  let ν₂ : Measure ℝ := ProbabilityTheory.gaussianReal μ v₂
  have hXY : P.map (fun ω ↦ (X ω, Y ω)) = ν₁.prod ν₂ := (hindep.hasLaw_prod hX hY).map_eq
  have hdiv_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 / p.2) := measurable_fst.div measurable_snd
  have hdiv_map : P.map (fun ω ↦ X ω / Y ω) =
      (ν₁.prod ν₂).map (fun p : ℝ × ℝ ↦ p.1 / p.2) := by
    have hcomp : (fun ω ↦ X ω / Y ω) = (fun p : ℝ × ℝ ↦ p.1 / p.2) ∘ (fun ω ↦ (X ω, Y ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      hdiv_meas.aemeasurable (hindep.hasLaw_prod hX hY).aemeasurable, hXY]
  rw [hdiv_map]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hdiv_meas hs, withDensity_apply _ hs,
    Measure.prod_apply_symm (hdiv_meas hs)]
  have hinner_y : ∀ᵐ y ∂ν₂,
      ν₁ ((fun x ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 / p.2) ⁻¹' s)) =
      ∫⁻ t in s, ENNReal.ofReal (|y| * ProbabilityTheory.gaussianPDFReal μ_tilde v₁ (t * y))
        ∂volume := by
    have hne0 : ∀ᵐ y ∂ν₂, y ≠ 0 := by
      have : NullSingletonClass ν₂ := nullSingletonClass_gaussianReal hv₂
      rw [ae_iff]; simp
    filter_upwards [hne0] with y hy0
    have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 / p.2) ⁻¹' s) =
        (fun x : ℝ ↦ x / y) ⁻¹' s := rfl
    have hdiv_y : Measurable (fun x : ℝ ↦ x / y) := measurable_id.div_const y
    dsimp only [ν₁]
    rw [hpre, ProbabilityTheory.gaussianReal_of_var_ne_zero μ_tilde hv₁,
      withDensity_apply _ (hs.preimage hdiv_y),
      ← MeasureTheory.lintegral_indicator (hs.preimage hdiv_y)]
    have hmeas_ind : Measurable (fun x : ℝ ↦ ((fun z : ℝ ↦ z / y) ⁻¹' s).indicator
        (ProbabilityTheory.gaussianPDF μ_tilde v₁) x) :=
      Measurable.indicator (ProbabilityTheory.measurable_gaussianPDF _ _) (hs.preimage hdiv_y)
    have hmul_y : Measurable (fun t : ℝ ↦ t * y) := measurable_id.mul_const y
    have hconv := MeasureTheory.lintegral_map (μ := volume) hmeas_ind hmul_y
    rw [Real.map_volume_mul_right hy0, MeasureTheory.lintegral_smul_measure, smul_eq_mul] at hconv
    have hscale : ENNReal.ofReal |y| * ENNReal.ofReal |y⁻¹| = 1 := by
      rw [← ENNReal.ofReal_mul (abs_nonneg y), ← abs_mul, mul_inv_cancel₀ hy0, abs_one,
        ENNReal.ofReal_one]
    have hstep : (∫⁻ x, ((fun z : ℝ ↦ z / y) ⁻¹' s).indicator
          (ProbabilityTheory.gaussianPDF μ_tilde v₁) x) =
        ∫⁻ t, ENNReal.ofReal |y| * ((fun z : ℝ ↦ z / y) ⁻¹' s).indicator
          (ProbabilityTheory.gaussianPDF μ_tilde v₁) (t * y) := by
      calc _ = (ENNReal.ofReal |y| * ENNReal.ofReal |y⁻¹|) *
              ∫⁻ x, ((fun z : ℝ ↦ z / y) ⁻¹' s).indicator
                (ProbabilityTheory.gaussianPDF μ_tilde v₁) x := by rw [hscale, one_mul]
        _ = ENNReal.ofReal |y| * (ENNReal.ofReal |y⁻¹| *
              ∫⁻ x, ((fun z : ℝ ↦ z / y) ⁻¹' s).indicator
                (ProbabilityTheory.gaussianPDF μ_tilde v₁) x) := by rw [mul_assoc]
        _ = ENNReal.ofReal |y| * ∫⁻ t, ((fun z : ℝ ↦ z / y) ⁻¹' s).indicator
              (ProbabilityTheory.gaussianPDF μ_tilde v₁) (t * y) := by rw [hconv]
        _ = _ := (MeasureTheory.lintegral_const_mul _
              (hmeas_ind.comp (measurable_id.mul_const y))).symm
    rw [hstep, ← MeasureTheory.lintegral_indicator hs]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ s
    · have hmem : t * y ∈ (fun x : ℝ ↦ x / y) ⁻¹' s := by simp [mul_div_cancel_right₀ t hy0, ht]
      simp only [Set.indicator_of_mem ht, Set.indicator_of_mem hmem,
        ProbabilityTheory.gaussianPDF_def, ← ENNReal.ofReal_mul (abs_nonneg y)]
    · have hnmem : t * y ∉ (fun x : ℝ ↦ x / y) ⁻¹' s := by simp [mul_div_cancel_right₀ t hy0, ht]
      simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnmem]
  have houter : (∫⁻ y, ν₁ ((fun x ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 / p.2) ⁻¹' s)) ∂ν₂) =
      ∫⁻ y, (∫⁻ t in s, ENNReal.ofReal (|y| * ProbabilityTheory.gaussianPDFReal μ_tilde v₁ (t * y) *
        ProbabilityTheory.gaussianPDFReal μ v₂ y) ∂volume) ∂volume := by
    rw [lintegral_congr_ae hinner_y]
    dsimp only [ν₂]
    have hg_meas : Measurable (fun y : ℝ ↦
        ∫⁻ t in s, ENNReal.ofReal (|y| * ProbabilityTheory.gaussianPDFReal μ_tilde v₁ (t * y))
          ∂volume) := by
      classical
      have hm : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal
          (|p.2| * ProbabilityTheory.gaussianPDFReal μ_tilde v₁ (p.1 * p.2))) :=
        ENNReal.measurable_ofReal.comp ((continuous_abs.comp continuous_snd).measurable.mul
          ((ProbabilityTheory.measurable_gaussianPDFReal _ _).comp
            (measurable_fst.mul measurable_snd)))
      have hite : Measurable (fun p : ℝ × ℝ ↦
          if p.1 ∈ s then ENNReal.ofReal
            (|p.2| * ProbabilityTheory.gaussianPDFReal μ_tilde v₁ (p.1 * p.2)) else 0) :=
        Measurable.ite (measurable_fst hs) hm measurable_const
      have hite_int : Measurable (fun y : ℝ ↦ ∫⁻ t : ℝ,
          (if t ∈ s then ENNReal.ofReal
            (|y| * ProbabilityTheory.gaussianPDFReal μ_tilde v₁ (t * y)) else 0) ∂volume) :=
        Measurable.lintegral_prod_left' hite
      convert hite_int using 1
      ext y
      rw [← MeasureTheory.lintegral_indicator hs]
      rfl
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero μ hv₂,
      MeasureTheory.lintegral_withDensity_eq_lintegral_mul _
        (ProbabilityTheory.measurable_gaussianPDF _ _) hg_meas]
    refine lintegral_congr fun y ↦ ?_
    simp only [Pi.mul_apply]
    have hind_meas : Measurable (s.indicator (fun t : ℝ ↦
        ENNReal.ofReal (|y| * ProbabilityTheory.gaussianPDFReal μ_tilde v₁ (t * y)))) :=
      Measurable.indicator (ENNReal.measurable_ofReal.comp (measurable_const.mul
        ((ProbabilityTheory.measurable_gaussianPDFReal _ _).comp
          (measurable_id.mul_const y)))) hs
    rw [← MeasureTheory.lintegral_indicator hs, ← MeasureTheory.lintegral_indicator hs,
      ← MeasureTheory.lintegral_const_mul _ hind_meas]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ s
    · simp only [Set.indicator_of_mem ht, ProbabilityTheory.gaussianPDF_def,
        ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
      congr 1; ring
    · simp [Set.indicator_of_notMem ht]
  rw [houter, MeasureTheory.lintegral_lintegral_swap]
  · refine setLIntegral_congr_fun hs fun t _ ↦ ?_
    let A : ℝ := uncorrelatedNormalRatioA σ_tilde σ t
    let B : ℝ := uncorrelatedNormalRatioB μ_tilde σ_tilde μ σ t
    let α : ℝ := (n : ℝ) * A ^ 2 / 2
    let m₀ : ℝ := B / A ^ 2
    let C_exp : ℝ := -((n : ℝ) / 2) * ((μ_tilde ^ 2 / σ_tilde ^ 2 + μ ^ 2 / σ ^ 2) - B ^ 2 / A ^ 2)
    have hα_pos : 0 < α := by
      have : 0 < A := Real.sqrt_pos.mpr (by positivity); positivity
    have hint_y : Integrable (fun y : ℝ ↦
        |y| * ProbabilityTheory.gaussianPDFReal μ_tilde v₁ (t * y) *
          ProbabilityTheory.gaussianPDFReal μ v₂ y) volume := by
      refine ((integrable_abs_mul_exp_neg_sq (m₀ := m₀) hα_pos).const_mul
        ((√(2 * Real.pi * (v₁ : ℝ)) * √(2 * Real.pi * (v₂ : ℝ)))⁻¹ * Real.exp C_exp)).congr
        (Eventually.of_forall fun y ↦ ?_)
      rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
      have hv₁_coe : (v₁ : ℝ) = σ_tilde ^ 2 / (n : ℝ) := rfl
      have hv₂_coe : (v₂ : ℝ) = σ ^ 2 / (n : ℝ) := rfl
      have hquad := gaussian_product_quad_identity (μ_tilde := μ_tilde) (μ := μ) (t := t) (y := y)
        hn hσt hσ
      calc ((√(2 * Real.pi * (v₁ : ℝ)) * √(2 * Real.pi * (v₂ : ℝ)))⁻¹ * Real.exp C_exp) *
              (|y| * Real.exp (-α * (y - m₀) ^ 2))
          _ = ((√(2 * Real.pi * (v₁ : ℝ)) * √(2 * Real.pi * (v₂ : ℝ)))⁻¹ *
                Real.exp (C_exp + (-α * (y - m₀) ^ 2))) * |y| := by rw [Real.exp_add]; ring
          _ = ((√(2 * Real.pi * (v₁ : ℝ)) * √(2 * Real.pi * (v₂ : ℝ)))⁻¹ *
                (Real.exp (-(t * y - μ_tilde) ^ 2 / (2 * (σ_tilde ^ 2 / (n : ℝ)))) *
                  Real.exp (-(y - μ) ^ 2 / (2 * (σ ^ 2 / (n : ℝ)))))) * |y| := by
                rw [← hquad, Real.exp_add]
          _ = |y| *
                ((√(2 * Real.pi * (v₁ : ℝ)))⁻¹ *
                  Real.exp (-(t * y - μ_tilde) ^ 2 / (2 * (v₁ : ℝ)))) *
                ((√(2 * Real.pi * (v₂ : ℝ)))⁻¹ *
                  Real.exp (-(y - μ) ^ 2 / (2 * (v₂ : ℝ)))) := by
                rw [hv₁_coe, hv₂_coe, mul_inv]; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y (Eventually.of_forall fun y ↦
      mul_nonneg (mul_nonneg (abs_nonneg y)
        (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _))
        (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)),
      hinkley_inner_integral hn hσt hσ hμ]
  · exact (ENNReal.measurable_ofReal.comp
      (((continuous_abs.comp continuous_fst).measurable.mul
        ((ProbabilityTheory.measurable_gaussianPDFReal _ _).comp
          (measurable_snd.mul measurable_fst))).mul
        ((ProbabilityTheory.measurable_gaussianPDFReal _ _).comp measurable_fst))).aemeasurable

/-! ### 3. Correlated Normal Ratio Density via Offset Translation (Theorem 6.3) -/

/-- Scale denominator $A(t) = \sqrt{(t - c_n / \sigma^2)^2 / (\sigma_n^2 - c_n^2 / \sigma^2) +
1 / \sigma^2}$ in the correlated normal ratio density. -/
def correlatedNormalRatioA (σ_n σ c_n t : ℝ) : ℝ :=
  √((t - c_n / σ ^ 2) ^ 2 / (σ_n ^ 2 - c_n ^ 2 / σ ^ 2) + 1 / σ ^ 2)
/-- Unfolding identity for `correlatedNormalRatioA`. -/
theorem correlatedNormalRatioA_def (σ_n σ c_n t : ℝ) :
    correlatedNormalRatioA σ_n σ c_n t =
      √((t - c_n / σ ^ 2) ^ 2 / (σ_n ^ 2 - c_n ^ 2 / σ ^ 2) + 1 / σ ^ 2) := (rfl)
/-- Pointwise evaluation of `correlatedNormalRatioA`. -/
@[simp, grind =] theorem correlatedNormalRatioA_apply (σ_n σ c_n t : ℝ) :
    correlatedNormalRatioA σ_n σ c_n t =
      √((t - c_n / σ ^ 2) ^ 2 / (σ_n ^ 2 - c_n ^ 2 / σ ^ 2) + 1 / σ ^ 2) := (rfl)

/-- Linear numerator $B(t) = \frac{\mu_n - c_n \mu / \sigma^2}{\sigma_n^2 - c_n^2 / \sigma^2}
(t - c_n / \sigma^2) + \mu / \sigma^2$ in the correlated normal ratio density. -/
def correlatedNormalRatioB (μ_n σ_n μ σ c_n t : ℝ) : ℝ :=
  ((μ_n - c_n * μ / σ ^ 2) / (σ_n ^ 2 - c_n ^ 2 / σ ^ 2)) * (t - c_n / σ ^ 2) + μ / σ ^ 2
/-- Unfolding identity for `correlatedNormalRatioB`. -/
theorem correlatedNormalRatioB_def (μ_n σ_n μ σ c_n t : ℝ) :
    correlatedNormalRatioB μ_n σ_n μ σ c_n t =
      ((μ_n - c_n * μ / σ ^ 2) / (σ_n ^ 2 - c_n ^ 2 / σ ^ 2)) * (t - c_n / σ ^ 2) + μ / σ ^ 2 :=
  (rfl)
/-- Pointwise evaluation of `correlatedNormalRatioB`. -/
@[simp, grind =] theorem correlatedNormalRatioB_apply (μ_n σ_n μ σ c_n t : ℝ) :
    correlatedNormalRatioB μ_n σ_n μ σ c_n t =
      ((μ_n - c_n * μ / σ ^ 2) / (σ_n ^ 2 - c_n ^ 2 / σ ^ 2)) * (t - c_n / σ ^ 2) + μ / σ ^ 2 :=
  (rfl)

/-- Exact probability density function $f_{\Lambda_n}(t)$ of a ratio of correlated noncentral
normal variables with means $(\mu_n, \mu)$, variances $(\sigma_n^2 / n, \sigma^2 / n)$, and
covariance $c_n / n$ (Theorem 6.3, display `(6.6)` `\eqref{eq: Ratio.Dist}`). -/
def correlatedNormalRatioPDF (n : ℕ) (μ_n σ_n μ σ c_n t : ℝ) : ℝ :=
  let ρ_n := c_n / (σ * σ_n)
  let r_sq := (μ_n - c_n * μ / σ ^ 2) ^ 2 / (σ_n ^ 2 - c_n ^ 2 / σ ^ 2) + μ ^ 2 / σ ^ 2
  √((n : ℝ) / (2 * Real.pi * (σ ^ 2 * σ_n ^ 2 - c_n ^ 2))) *
    (correlatedNormalRatioB μ_n σ_n μ σ c_n t /
      correlatedNormalRatioA σ_n σ c_n t ^ 3) *
    TauCeti.Real.erf ((correlatedNormalRatioB μ_n σ_n μ σ c_n t /
      correlatedNormalRatioA σ_n σ c_n t) * √((n : ℝ) / 2)) *
    Real.exp (-((n : ℝ) / 2) * (μ ^ 2 / σ ^ 2) *
      ((t - μ_n / μ) ^ 2 / ((t - σ_n / σ) ^ 2 + 2 * t * (1 - ρ_n) * σ_n / σ))) +
  Real.exp (-((n : ℝ) / 2) * r_sq) /
    (Real.pi * correlatedNormalRatioA σ_n σ c_n t ^ 2 * √(σ ^ 2 * σ_n ^ 2 - c_n ^ 2))
/-- Unfolding identity for `correlatedNormalRatioPDF`. -/
theorem correlatedNormalRatioPDF_def (n : ℕ) (μ_n σ_n μ σ c_n t : ℝ) :
    correlatedNormalRatioPDF n μ_n σ_n μ σ c_n t =
      let ρ_n := c_n / (σ * σ_n)
      let r_sq := (μ_n - c_n * μ / σ ^ 2) ^ 2 / (σ_n ^ 2 - c_n ^ 2 / σ ^ 2) + μ ^ 2 / σ ^ 2
      √((n : ℝ) / (2 * Real.pi * (σ ^ 2 * σ_n ^ 2 - c_n ^ 2))) *
        (correlatedNormalRatioB μ_n σ_n μ σ c_n t /
          correlatedNormalRatioA σ_n σ c_n t ^ 3) *
        TauCeti.Real.erf ((correlatedNormalRatioB μ_n σ_n μ σ c_n t /
          correlatedNormalRatioA σ_n σ c_n t) * √((n : ℝ) / 2)) *
        Real.exp (-((n : ℝ) / 2) * (μ ^ 2 / σ ^ 2) *
          ((t - μ_n / μ) ^ 2 / ((t - σ_n / σ) ^ 2 + 2 * t * (1 - ρ_n) * σ_n / σ))) +
      Real.exp (-((n : ℝ) / 2) * r_sq) /
        (Real.pi * correlatedNormalRatioA σ_n σ c_n t ^ 2 * √(σ ^ 2 * σ_n ^ 2 - c_n ^ 2)) :=
  (rfl)
/-- Pointwise evaluation of `correlatedNormalRatioPDF`. -/
@[simp, grind =] theorem correlatedNormalRatioPDF_apply (n : ℕ) (μ_n σ_n μ σ c_n t : ℝ) :
    correlatedNormalRatioPDF n μ_n σ_n μ σ c_n t =
      let ρ_n := c_n / (σ * σ_n)
      let r_sq := (μ_n - c_n * μ / σ ^ 2) ^ 2 / (σ_n ^ 2 - c_n ^ 2 / σ ^ 2) + μ ^ 2 / σ ^ 2
      √((n : ℝ) / (2 * Real.pi * (σ ^ 2 * σ_n ^ 2 - c_n ^ 2))) *
        (correlatedNormalRatioB μ_n σ_n μ σ c_n t /
          correlatedNormalRatioA σ_n σ c_n t ^ 3) *
        TauCeti.Real.erf ((correlatedNormalRatioB μ_n σ_n μ σ c_n t /
          correlatedNormalRatioA σ_n σ c_n t) * √((n : ℝ) / 2)) *
        Real.exp (-((n : ℝ) / 2) * (μ ^ 2 / σ ^ 2) *
          ((t - μ_n / μ) ^ 2 / ((t - σ_n / σ) ^ 2 + 2 * t * (1 - ρ_n) * σ_n / σ))) +
      Real.exp (-((n : ℝ) / 2) * r_sq) /
        (Real.pi * correlatedNormalRatioA σ_n σ c_n t ^ 2 * √(σ ^ 2 * σ_n ^ 2 - c_n ^ 2)) :=
  (rfl)

/-- Algebraic exponent equivalence between the shifted uncorrelated normal ratio density at
$t - c_n / \sigma^2$ and the correlated normal ratio density at $t$ (display `(6.7)`, line 1059). -/
theorem correlatedNormalRatio_exponent_identity {μ_n σ_n μ σ c_n t : ℝ}
    (hσ : σ ≠ 0) (hσn : σ_n ≠ 0) (hμ : μ ≠ 0) :
    let μ_tilde := μ_n - μ * c_n / σ ^ 2
    let σ_tilde_sq := σ_n ^ 2 - c_n ^ 2 / σ ^ 2
    let ρ_n := c_n / (σ * σ_n)
    ((t - c_n / σ ^ 2) - μ_tilde / μ) ^ 2 / ((t - c_n / σ ^ 2) ^ 2 + σ_tilde_sq / σ ^ 2) =
      (t - μ_n / μ) ^ 2 / ((t - σ_n / σ) ^ 2 + 2 * t * (1 - ρ_n) * σ_n / σ) := by
  dsimp only
  have hnum : (t - c_n / σ ^ 2) - (μ_n - μ * c_n / σ ^ 2) / μ = t - μ_n / μ := by
    field_simp [hμ, hσ]; ring
  have hden : (t - c_n / σ ^ 2) ^ 2 + (σ_n ^ 2 - c_n ^ 2 / σ ^ 2) / σ ^ 2 =
      (t - σ_n / σ) ^ 2 + 2 * t * (1 - c_n / (σ * σ_n)) * σ_n / σ := by
    field_simp [hσ, hσn]; ring
  rw [hnum, hden]

/-- Exact translation identity `correlatedNormalRatioPDF n μ_n σ_n μ σ c_n t =
uncorrelatedNormalRatioPDF n (μ_n - μ * c_n / σ ^ 2) √(σ_n ^ 2 - c_n ^ 2 / σ ^ 2) μ σ
(t - c_n / σ ^ 2)` when `0 < σ`, `0 < σ_n`, `μ ≠ 0`, and `c_n ^ 2 < σ ^ 2 * σ_n ^ 2`. -/
theorem correlatedNormalRatioPDF_eq_uncorrelatedNormalRatioPDF_sub
    (n : ℕ) {μ_n σ_n μ σ c_n : ℝ} (hσ : 0 < σ) (hσn : 0 < σ_n) (hμ : μ ≠ 0)
    (hdet : c_n ^ 2 < σ ^ 2 * σ_n ^ 2) (t : ℝ) :
    correlatedNormalRatioPDF n μ_n σ_n μ σ c_n t =
      uncorrelatedNormalRatioPDF n (μ_n - μ * c_n / σ ^ 2)
        √(σ_n ^ 2 - c_n ^ 2 / σ ^ 2) μ σ (t - c_n / σ ^ 2) := by
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hdiff_pos : 0 < σ_n ^ 2 - c_n ^ 2 / σ ^ 2 := by
    rw [sub_pos, div_lt_iff₀ hσ2_pos]; linarith
  let σ_tilde : ℝ := √(σ_n ^ 2 - c_n ^ 2 / σ ^ 2)
  have hσt_sq : σ_tilde ^ 2 = σ_n ^ 2 - c_n ^ 2 / σ ^ 2 := Real.sq_sqrt hdiff_pos.le
  have hA_eq : correlatedNormalRatioA σ_n σ c_n t =
      uncorrelatedNormalRatioA σ_tilde σ (t - c_n / σ ^ 2) := by
    rw [correlatedNormalRatioA_apply, uncorrelatedNormalRatioA_apply, hσt_sq]
  have hB_eq : correlatedNormalRatioB μ_n σ_n μ σ c_n t =
      uncorrelatedNormalRatioB (μ_n - μ * c_n / σ ^ 2) σ_tilde μ σ (t - c_n / σ ^ 2) := by
    rw [correlatedNormalRatioB_apply, uncorrelatedNormalRatioB_apply, hσt_sq]; congr 2; ring
  have hprod_sq : σ ^ 2 * σ_tilde ^ 2 = σ ^ 2 * σ_n ^ 2 - c_n ^ 2 := by
    rw [hσt_sq]; field_simp [hσ.ne']
  have hprod_sq' : 2 * Real.pi * σ ^ 2 * σ_tilde ^ 2 =
      2 * Real.pi * (σ ^ 2 * σ_n ^ 2 - c_n ^ 2) := by
    calc 2 * Real.pi * σ ^ 2 * σ_tilde ^ 2 = 2 * Real.pi * (σ ^ 2 * σ_tilde ^ 2) := by ring
      _ = 2 * Real.pi * (σ ^ 2 * σ_n ^ 2 - c_n ^ 2) := by rw [hprod_sq]
  have hprod_lin : σ * σ_tilde = √(σ ^ 2 * σ_n ^ 2 - c_n ^ 2) := by
    rw [← hprod_sq, Real.sqrt_mul hσ2_pos.le, Real.sqrt_sq hσ.le,
      Real.sqrt_sq (Real.sqrt_nonneg _)]
  have hprod_lin' : Real.pi * σ * σ_tilde = Real.pi * √(σ ^ 2 * σ_n ^ 2 - c_n ^ 2) := by
    calc Real.pi * σ * σ_tilde = Real.pi * (σ * σ_tilde) := by ring
      _ = Real.pi * √(σ ^ 2 * σ_n ^ 2 - c_n ^ 2) := by rw [hprod_lin]
  have hexp_eq := correlatedNormalRatio_exponent_identity
    (μ_n := μ_n) (σ_n := σ_n) (μ := μ) (σ := σ) (c_n := c_n) (t := t) hσ.ne' hσn.ne' hμ
  dsimp only at hexp_eq
  rw [correlatedNormalRatioPDF_apply, uncorrelatedNormalRatioPDF_apply]
  dsimp only
  change _ = √((n : ℝ) / (2 * Real.pi * σ ^ 2 * σ_tilde ^ 2)) *
    (uncorrelatedNormalRatioB (μ_n - μ * c_n / σ ^ 2) σ_tilde μ σ (t - c_n / σ ^ 2) /
      uncorrelatedNormalRatioA σ_tilde σ (t - c_n / σ ^ 2) ^ 3) *
    Real.exp (-((n : ℝ) / 2) * (μ ^ 2 / σ ^ 2) *
      (((t - c_n / σ ^ 2) - (μ_n - μ * c_n / σ ^ 2) / μ) ^ 2 /
        ((t - c_n / σ ^ 2) ^ 2 + σ_tilde ^ 2 / σ ^ 2))) *
    TauCeti.Real.erf ((uncorrelatedNormalRatioB (μ_n - μ * c_n / σ ^ 2) σ_tilde μ σ
        (t - c_n / σ ^ 2) /
      uncorrelatedNormalRatioA σ_tilde σ (t - c_n / σ ^ 2)) * √((n : ℝ) / 2)) +
    Real.exp (-((n : ℝ) / 2) *
      ((μ_n - μ * c_n / σ ^ 2) ^ 2 / σ_tilde ^ 2 + μ ^ 2 / σ ^ 2)) /
      (Real.pi * σ * σ_tilde * uncorrelatedNormalRatioA σ_tilde σ (t - c_n / σ ^ 2) ^ 2)
  rw [← hA_eq, ← hB_eq, ← hexp_eq, hprod_sq', hprod_lin', hσt_sq]
  have hr_eq : (μ_n - c_n * μ / σ ^ 2) ^ 2 / (σ_n ^ 2 - c_n ^ 2 / σ ^ 2) + μ ^ 2 / σ ^ 2 =
      (μ_n - μ * c_n / σ ^ 2) ^ 2 / (σ_n ^ 2 - c_n ^ 2 / σ ^ 2) + μ ^ 2 / σ ^ 2 := by ring
  rw [hr_eq]; ring

/-- **Exact probability density of a correlated normal ratio** (Theorem 6.3): shifting the
decorrelated ratio $\widetilde{X} / Y$ by the constant offset $c_n / \sigma^2$ produces a measure
with Lebesgue density `correlatedNormalRatioPDF n μ_n σ_n μ σ c_n`. -/
theorem map_add_div_gaussianReal_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_tilde Y : Ω → ℝ} {n : ℕ} (hn : 1 ≤ n) {μ_n σ_n μ σ c_n : ℝ}
    (hσ : 0 < σ) (hσn : 0 < σ_n) (hμ : μ ≠ 0) (hdet : c_n ^ 2 < σ ^ 2 * σ_n ^ 2)
    (hindep : ProbabilityTheory.IndepFun X_tilde Y P)
    (hX : ProbabilityTheory.HasLaw X_tilde
      (ProbabilityTheory.gaussianReal (μ_n - μ * c_n / σ ^ 2)
        ⟨(σ_n ^ 2 - c_n ^ 2 / σ ^ 2) / (n : ℝ), by
          have : 0 < σ_n ^ 2 - c_n ^ 2 / σ ^ 2 := by
            rw [sub_pos, div_lt_iff₀ (sq_pos_of_pos hσ)]; linarith
          positivity⟩) P)
    (hY : ProbabilityTheory.HasLaw Y
      (ProbabilityTheory.gaussianReal μ
        ⟨σ ^ 2 / (n : ℝ), by positivity⟩) P) :
    P.map (fun ω ↦ c_n / σ ^ 2 + X_tilde ω / Y ω) =
      volume.withDensity
        (fun t ↦ ENNReal.ofReal (correlatedNormalRatioPDF n μ_n σ_n μ σ c_n t)) := by
  let _ : IsProbabilityMeasure P :=
    @ProbabilityTheory.HasLaw.isProbabilityMeasure _ _ _ _ _ _ P
      (ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _) hX
  have hdiff_pos : 0 < σ_n ^ 2 - c_n ^ 2 / σ ^ 2 := by
    rw [sub_pos, div_lt_iff₀ (sq_pos_of_pos hσ)]; linarith
  let σ_tilde : ℝ := √(σ_n ^ 2 - c_n ^ 2 / σ ^ 2)
  have hσt_pos : 0 < σ_tilde := Real.sqrt_pos.mpr hdiff_pos
  have hv_eq : (⟨(σ_n ^ 2 - c_n ^ 2 / σ ^ 2) / (n : ℝ), by positivity⟩ : ℝ≥0) =
      ⟨σ_tilde ^ 2 / (n : ℝ), by positivity⟩ := by
    ext; dsimp [σ_tilde]; rw [Real.sq_sqrt hdiff_pos.le]
  have hunc := map_div_gaussianReal_eq_withDensity hn hσt_pos hσ hμ hindep (hv_eq ▸ hX) hY
  have hadd_meas : Measurable (fun u : ℝ ↦ c_n / σ ^ 2 + u) := measurable_const_add _
  have hcomp : (fun ω ↦ c_n / σ ^ 2 + X_tilde ω / Y ω) =
      (fun u ↦ c_n / σ ^ 2 + u) ∘ (fun ω ↦ X_tilde ω / Y ω) := rfl
  have hdiv_aem : AEMeasurable (fun ω ↦ X_tilde ω / Y ω) P :=
    hX.aemeasurable.div hY.aemeasurable
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hadd_meas.aemeasurable hdiv_aem, hunc]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hadd_meas hs,
    withDensity_apply _ (hs.preimage hadd_meas), withDensity_apply _ hs]
  let c : ℝ := c_n / σ ^ 2
  rw [← MeasureTheory.lintegral_indicator hs,
    ← MeasureTheory.lintegral_indicator (hs.preimage hadd_meas),
    ← MeasureTheory.lintegral_add_left_eq_self
      (fun u ↦ s.indicator (fun t ↦ ENNReal.ofReal
        (correlatedNormalRatioPDF n μ_n σ_n μ σ c_n t)) u) c]
  refine lintegral_congr fun u ↦ ?_
  have hmem : u ∈ (fun x ↦ c_n / σ ^ 2 + x) ⁻¹' s ↔ c + u ∈ s := Iff.rfl
  by_cases hu : c + u ∈ s
  · simp only [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.mpr hu)]
    congr 1
    rw [correlatedNormalRatioPDF_eq_uncorrelatedNormalRatioPDF_sub n hσ hσn hμ hdet (c + u)]
    simp only [c, add_sub_cancel_left, σ_tilde]
  · simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hmem.mp hu)]

private lemma posSemidef_bivariateNormalRatioCov {n : ℕ} (hn : 1 ≤ n)
    {σ_n σ c_n : ℝ} (hσ : 0 < σ) (hdet : c_n ^ 2 < σ ^ 2 * σ_n ^ 2) :
    (!![σ_n ^ 2 / (n : ℝ), c_n / (n : ℝ);
        c_n / (n : ℝ), σ ^ 2 / (n : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
    have hdet_nn : 0 ≤ σ ^ 2 * σ_n ^ 2 - c_n ^ 2 := sub_nonneg.mpr hdet.le
    have hquad : star x ⬝ᵥ
        Matrix.mulVec !![σ_n ^ 2 / (n : ℝ), c_n / (n : ℝ);
            c_n / (n : ℝ), σ ^ 2 / (n : ℝ)] x =
        ((σ ^ 2 * x 1 + c_n * x 0) ^ 2 + (σ ^ 2 * σ_n ^ 2 - c_n ^ 2) * x 0 ^ 2) /
          ((n : ℝ) * σ ^ 2) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hn_pos.ne', hσ2_pos.ne']; ring
    rw [hquad]
    exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hdet_nn (sq_nonneg _)))
      (mul_pos hn_pos hσ2_pos).le

/-- **Geary–Hinkley decorrelation and exact ratio density from a correlated bivariate Gaussian
law** (Lemma 6.2): if $(X, Y)$ has bivariate normal distribution with mean $(\mu_n, \mu)$ and
covariance matrix $\frac{1}{n}\begin{pmatrix} \sigma_n^2 & c_n \\ c_n & \sigma^2 \end{pmatrix}$
with $\sigma > 0$, $\mu \ne 0$, $c_n^2 < \sigma^2 \sigma_n^2$, and $n \ge 1$, then
$X - (c_n / \sigma^2) Y$ and $Y$ are independent and the law of $X / Y - c_n / \sigma^2$ has
Lebesgue density
`uncorrelatedNormalRatioPDF n (μ_n - μ * c_n / σ ^ 2) √(σ_n ^ 2 - c_n ^ 2 / σ ^ 2) μ σ`. -/
theorem map_div_sub_offset_multivariateGaussian_eq_withDensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    {n : ℕ} (hn : 1 ≤ n) {μ_n σ_n μ σ c_n : ℝ}
    (hσ : 0 < σ) (hμ : μ ≠ 0) (hdet : c_n ^ 2 < σ ^ 2 * σ_n ^ 2)
    (hXY : ProbabilityTheory.HasLaw (fun ω ↦ WithLp.toLp 2 ![X ω, Y ω])
      (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 ![μ_n, μ])
        !![σ_n ^ 2 / (n : ℝ), c_n / (n : ℝ);
           c_n / (n : ℝ), σ ^ 2 / (n : ℝ)]) P) :
    ProbabilityTheory.IndepFun (fun ω ↦ X ω - (c_n / σ ^ 2) * Y ω) Y P ∧
      P.map (fun ω ↦ X ω / Y ω - c_n / σ ^ 2) =
        volume.withDensity
          (fun t ↦ ENNReal.ofReal
            (uncorrelatedNormalRatioPDF n (μ_n - μ * c_n / σ ^ 2)
              √(σ_n ^ 2 - c_n ^ 2 / σ ^ 2) μ σ t)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hdiff_pos : 0 < σ_n ^ 2 - c_n ^ 2 / σ ^ 2 := by
    rw [sub_pos, div_lt_iff₀ hσ2_pos]; linarith
  let σ_tilde : ℝ := √(σ_n ^ 2 - c_n ^ 2 / σ ^ 2)
  have hσt_pos : 0 < σ_tilde := Real.sqrt_pos.mpr hdiff_pos
  have hσt_sq : σ_tilde ^ 2 = σ_n ^ 2 - c_n ^ 2 / σ ^ 2 := Real.sq_sqrt hdiff_pos.le
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ_n, μ]
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    !![σ_n ^ 2 / (n : ℝ), c_n / (n : ℝ); c_n / (n : ℝ), σ ^ 2 / (n : ℝ)]
  have hS : S.PosSemidef := posSemidef_bivariateNormalRatioCov hn hσ hdet
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), -(c_n / σ ^ 2); (0 : ℝ), (1 : ℝ)]
  let m' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ_n - μ * c_n / σ ^ 2, μ]
  let S' : Matrix (Fin 2) (Fin 2) ℝ :=
    !![σ_tilde ^ 2 / (n : ℝ), (0 : ℝ); (0 : ℝ), σ ^ 2 / (n : ℝ)]
  have hm' : L.toEuclideanLin m + 0 = m' := by
    ext i; fin_cases i
    · simp [L, m, m', Matrix.toEuclideanLin]; ring
    · simp [L, m, m', Matrix.toEuclideanLin]
  have hS'_eq : L * S * L.transpose = S' := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, S, S', Matrix.mul_apply, Fin.sum_univ_two, hσt_sq]
    · field_simp [hn_pos.ne', hσ2_pos.ne']; ring
    · field_simp [hn_pos.ne', hσ2_pos.ne']; ring
    · field_simp [hn_pos.ne', hσ2_pos.ne']; ring
  have hS' : S'.PosSemidef := by
    rw [← hS'_eq]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same L
  let X_tilde : Ω → ℝ := fun ω ↦ X ω - (c_n / σ ^ 2) * Y ω
  let Z : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 ![X ω, Y ω]
  let W : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 ![X_tilde ω, Y ω]
  have hW_eq : W = (fun x : EuclideanSpace ℝ (Fin 2) ↦ L.toEuclideanLin x + 0) ∘ Z := by
    ext ω i; fin_cases i
    · simp [W, Z, X_tilde, L, Matrix.toEuclideanLin]; ring
    · simp [W, Z, L, Matrix.toEuclideanLin]
  have hL_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ L.toEuclideanLin x + 0) :=
    (L.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
  have hL_law : ProbabilityTheory.HasLaw
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ L.toEuclideanLin x + 0)
      (ProbabilityTheory.multivariateGaussian m' S')
      (ProbabilityTheory.multivariateGaussian m S) :=
    ⟨hL_meas.aemeasurable, by
      rw [TauCeti.Probability.map_affine_multivariateGaussian m hS L 0, hm', hS'_eq]⟩
  have hW_law : ProbabilityTheory.HasLaw W (ProbabilityTheory.multivariateGaussian m' S') P := by
    rw [hW_eq]
    exact hL_law.comp hXY
  have hW_gauss : ProbabilityTheory.HasGaussianLaw W P := hW_law.hasGaussianLaw
  let projPair : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2))
  have hpair_gauss : ProbabilityTheory.HasGaussianLaw (fun ω ↦ (X_tilde ω, Y ω)) P := by
    have hcomp : (fun ω ↦ (X_tilde ω, Y ω)) = fun ω ↦ projPair (W ω) := by
      ext ω <;> simp [projPair, W]
    rw [hcomp]
    exact hW_gauss.map_fun projPair
  have hcov_zero : cov[X_tilde, Y; P] = 0 := by
    have hX_eq : X_tilde = (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ∘ W := rfl
    have hY_eq : Y = (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ∘ W := rfl
    rw [hX_eq, hY_eq, hW_law.covariance_comp (by fun_prop) (by fun_prop),
      ProbabilityTheory.covariance_eval_multivariateGaussian hS' 0 1]
    simp [S']
  have hindep : ProbabilityTheory.IndepFun X_tilde Y P :=
    hpair_gauss.indepFun_of_covariance_eq_zero hcov_zero
  let v₁ : ℝ≥0 := ⟨σ_tilde ^ 2 / (n : ℝ), by positivity⟩
  let v₂ : ℝ≥0 := ⟨σ ^ 2 / (n : ℝ), by positivity⟩
  have hv₁_eq : (S' 0 0).toNNReal = v₁ :=
    Real.toNNReal_of_nonneg (div_nonneg (sq_nonneg _) hn_pos.le)
  have hv₂_eq : (S' 1 1).toNNReal = v₂ :=
    Real.toNNReal_of_nonneg (div_nonneg (sq_nonneg _) hn_pos.le)
  have hX_tilde_law : ProbabilityTheory.HasLaw X_tilde
      (ProbabilityTheory.gaussianReal (μ_n - μ * c_n / σ ^ 2) v₁) P := by
    have hm0 : m' 0 = μ_n - μ * c_n / σ ^ 2 := by simp [m']
    have h0 := (ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (μ := m') hS' (i := 0)).fun_comp_hasLaw hW_law
    rw [hm0, hv₁_eq] at h0
    exact h0
  have hY_law : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal μ v₂) P := by
    have hm1 : m' 1 = μ := by simp [m']
    have h1 := (ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (μ := m') hS' (i := 1)).fun_comp_hasLaw hW_law
    rw [hm1, hv₂_eq] at h1
    exact h1
  refine ⟨hindep, ?_⟩
  have hv₂_ne : v₂ ≠ 0 := by
    intro h; have h0 : (v₂ : ℝ) = 0 := congrArg NNReal.toReal h; dsimp [v₂] at h0
    exact (div_pos hσ2_pos hn_pos).ne' h0
  have hne0_gauss : ∀ᵐ y ∂(ProbabilityTheory.gaussianReal μ v₂), y ≠ 0 := by
    have : NullSingletonClass (ProbabilityTheory.gaussianReal μ v₂) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal hv₂_ne
    rw [ae_iff]; simp
  have hne0 : ∀ᵐ ω ∂P, Y ω ≠ 0 :=
    ae_of_ae_map hY_law.aemeasurable (hY_law.map_eq ▸ hne0_gauss)
  have hae : (fun ω ↦ X ω / Y ω - c_n / σ ^ 2) =ᵐ[P] (fun ω ↦ X_tilde ω / Y ω) := by
    filter_upwards [hne0] with ω hYω
    dsimp only [X_tilde]
    rw [sub_div, mul_div_cancel_right₀ _ hYω]
  rw [Measure.map_congr hae]
  exact map_div_gaussianReal_eq_withDensity hn hσt_pos hσ hμ hindep hX_tilde_law hY_law

/-- **Exact probability density of a correlated bivariate normal ratio** (Theorem 6.3): if
$(X, Y)$ has bivariate normal distribution with mean $(\mu_n, \mu)$ and covariance matrix
$\frac{1}{n}\begin{pmatrix} \sigma_n^2 & c_n \\ c_n & \sigma^2 \end{pmatrix}$ satisfying
$\sigma > 0$, $\sigma_n > 0$, $\mu \ne 0$, $c_n^2 < \sigma^2 \sigma_n^2$, and $n \ge 1$, then the
law of $X / Y$ has Lebesgue density `correlatedNormalRatioPDF n μ_n σ_n μ σ c_n`. -/
theorem map_div_multivariateGaussian_eq_withDensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    {n : ℕ} (hn : 1 ≤ n) {μ_n σ_n μ σ c_n : ℝ}
    (hσ : 0 < σ) (hσn : 0 < σ_n) (hμ : μ ≠ 0) (hdet : c_n ^ 2 < σ ^ 2 * σ_n ^ 2)
    (hXY : ProbabilityTheory.HasLaw (fun ω ↦ WithLp.toLp 2 ![X ω, Y ω])
      (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 ![μ_n, μ])
        !![σ_n ^ 2 / (n : ℝ), c_n / (n : ℝ);
           c_n / (n : ℝ), σ ^ 2 / (n : ℝ)]) P) :
    P.map (fun ω ↦ X ω / Y ω) =
      volume.withDensity
        (fun t ↦ ENNReal.ofReal (correlatedNormalRatioPDF n μ_n σ_n μ σ c_n t)) := by
  have hsub :=
    (map_div_sub_offset_multivariateGaussian_eq_withDensity hn hσ hμ hdet hXY).2
  have hX_aem : AEMeasurable X P := by
    have hcomp : X = (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ∘
        (fun ω ↦ WithLp.toLp 2 ![X ω, Y ω]) := rfl
    rw [hcomp]
    exact (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp_aemeasurable
      hXY.aemeasurable
  have hY_aem : AEMeasurable Y P := by
    have hcomp : Y = (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ∘
        (fun ω ↦ WithLp.toLp 2 ![X ω, Y ω]) := rfl
    rw [hcomp]
    exact (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp_aemeasurable
      hXY.aemeasurable
  have hsub_aem : AEMeasurable (fun ω ↦ X ω / Y ω - c_n / σ ^ 2) P :=
    (hX_aem.div hY_aem).sub_const _
  have hadd_meas : Measurable (fun u : ℝ ↦ c_n / σ ^ 2 + u) := measurable_const_add _
  have hcomp : (fun ω ↦ X ω / Y ω) =
      (fun u ↦ c_n / σ ^ 2 + u) ∘ (fun ω ↦ X ω / Y ω - c_n / σ ^ 2) :=
    funext fun ω ↦ by dsimp only [Function.comp_apply]; ring
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hadd_meas.aemeasurable hsub_aem, hsub]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hadd_meas hs,
    withDensity_apply _ (hs.preimage hadd_meas), withDensity_apply _ hs]
  let c : ℝ := c_n / σ ^ 2
  rw [← MeasureTheory.lintegral_indicator hs,
    ← MeasureTheory.lintegral_indicator (hs.preimage hadd_meas),
    ← MeasureTheory.lintegral_add_left_eq_self
      (fun u ↦ s.indicator (fun t ↦ ENNReal.ofReal
        (correlatedNormalRatioPDF n μ_n σ_n μ σ c_n t)) u) c]
  refine lintegral_congr fun u ↦ ?_
  have hmem : u ∈ (fun x ↦ c_n / σ ^ 2 + x) ⁻¹' s ↔ c + u ∈ s := Iff.rfl
  by_cases hu : c + u ∈ s
  · simp only [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.mpr hu)]
    congr 1
    rw [correlatedNormalRatioPDF_eq_uncorrelatedNormalRatioPDF_sub n hσ hσn hμ hdet (c + u)]
    simp only [c, add_sub_cancel_left]
  · simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hmem.mp hu)]

end Papers.arxiv_2511_04784
