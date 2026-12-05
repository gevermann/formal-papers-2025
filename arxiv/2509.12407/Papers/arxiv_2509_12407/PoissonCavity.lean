module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Catanzaro, Rajat Subhra Hazra,
   Diego Garlaschelli, "Spectra of random graphs with discrete scale invariance",
   arXiv:2509.12407, https://arxiv.org/abs/2509.12407. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2509_12407.BulkResolvent
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.Laplace
public import TauCeti.Probability.RandomMeasure.LaplaceFunctional

import PaperLib.Probability.SpinGlassConformalKPZ.ParetoIntegral
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Pareto.Scaling

/-!
# Poisson Point Process Limit, Limiting Cavity Operator, and Stieltjes Inversion

This module formalizes the Poisson point process bulk derivation, limiting self-consistent cavity
operator, Laplace-functional convergence of rescaled i.i.d. `Pareto(1, α)` fitnesses, and
Sokhotski–Plemelj Stieltjes inversion for the Multi-Scale Model (MSM) of random graphs with
discrete scale invariance (`arXiv:2509.12407`, `IDRM.tex`, Section
"Bulk Spectrum Characterization", subsection "Poisson Point Process", proved under standard Lean
axioms):

1. **Limiting Poisson cavity operator and exact `x^α Γ(1 - α)` fractional-Laplace kernel**:
   `cavityOpLimit` and `avgCavityStieltjesLimit`, exact evaluation
   `∫₀^∞ (1 - e^{-xy}) α y^{-(1 + α)} dy = x^α Γ(1 - α)` for `0 < α < 1` and `0 ≤ x`, upper
   half-plane Herglotz preservation, continuity on `[0, ∞)`, unweighted and `y^{α / 2}`-weighted
   Lipschitz stability, and continuous Herglotz fixed-point existence and uniqueness when
   `2 Γ(1 - α / 2) < (Im z)²`.
2. **LePage power-law intensity pushforward and Campbell's expectation formula**:
   pushforward of Lebesgue measure on `(0, ∞)` along `t ↦ t^{-(1 / α)}` onto
   `paretoTailIntensity α`, induced mapping of unit-rate Poisson random measures, canonical
   Poisson realization via `Measure.poissonLaw`, Campbell's mean formula for the marked linear
   functional `Φ_x(N)`, and expectation representation `(-z - 𝔼[Φ_x(N)])⁻¹` of `cavityOpLimit`.
3. **Laplace-functional convergence of the rescaled i.i.d. `Pareto(1, α)` empirical process**:
   convergence of `(paretoSampleMeasure α n).laplaceFunctional (rescaledParetoPointProcess α n)`
   to `(paretoTailIntensity α).poissonLaw.laplaceFunctional id` for all nonnegative measurable
   test functions `f` with `1 - e^{-f}` integrable against `paretoTailIntensity α`, specialized
   directly to the MSM cavity kernel `y ↦ θ (1 - e^{-x y})`.
4. **Sokhotski–Plemelj Stieltjes inversion and sign counterexample**:
   interval Stieltjes inversion with prefactor `+π⁻¹` recovering
   `μ(a, b) + (μ{a} + μ{b}) / 2` for the empirical spectral measure `μ` of `A / √n`, together with
   a genuine non-empty MSM counterexample (`n = 2`, `α = 1 / 2`, `G = ⊤`) refuting the `-π⁻¹`
   sign.

## Main declarations

- `Papers.arxiv_2509_12407.cavityOpLimit`, `Papers.arxiv_2509_12407.avgCavityStieltjesLimit`,
  `Papers.arxiv_2509_12407.integrableOn_msmLimitKernel`,
  `Papers.arxiv_2509_12407.integral_msmLimitKernel`,
  `Papers.arxiv_2509_12407.im_cavityOpLimit_pos`,
  `Papers.arxiv_2509_12407.norm_cavityOpLimit_le`,
  `Papers.arxiv_2509_12407.norm_cavityOpLimit_sub_le`,
  `Papers.arxiv_2509_12407.continuousOn_cavityOpLimit`,
  `Papers.arxiv_2509_12407.norm_cavityOpLimit_sub_le_of_rpow`,
  `Papers.arxiv_2509_12407.fixedPoint_cavityOpLimit_unique_on_Ici`,
  `Papers.arxiv_2509_12407.exists_fixedPoint_cavityOpLimit`.
- `Papers.arxiv_2509_12407.paretoTailIntensity`,
  `Papers.arxiv_2509_12407.poissonCavityFunctional`,
  `Papers.arxiv_2509_12407.exists_poissonRandomMeasure_paretoTailIntensity`,
  `Papers.arxiv_2509_12407.map_rpow_neg_inv_volume_Ioi_eq_paretoTailIntensity`,
  `Papers.arxiv_2509_12407.isPoissonRandomMeasure_map_rpow_neg_inv`,
  `Papers.arxiv_2509_12407.integral_poisson_cavity_eq`,
  `Papers.arxiv_2509_12407.cavityOpLimit_eq_inv_neg_sub_expectation`.
- `Papers.arxiv_2509_12407.paretoSampleMeasure`,
  `Papers.arxiv_2509_12407.rescaledParetoPointProcess`,
  `Papers.arxiv_2509_12407.tendsto_laplaceFunctional_rescaledParetoPointProcess`,
  `Papers.arxiv_2509_12407.tendsto_laplaceFunctional_rescaledPareto_msmKernel`.
- `Papers.arxiv_2509_12407.tendsto_stieltjesTransform_inversion_interval`,
  `Papers.arxiv_2509_12407.counterexample_stieltjes_inversion_minus_sign`.

## Source correspondence

Corresponds to `IDRM.tex`:
- `\label{eq:FPinf}` and fitness-averaged bulk Stieltjes transform (`lines 886–911`):
  `cavityOpLimit`, `avgCavityStieltjesLimit`,
  `avgCavityStieltjesLimit_eq_avgCavityStieltjesFinite`, `integrableOn_msmLimitKernel`,
  `integral_msmLimitKernel`, `im_cavityOpLimit_pos`, `norm_cavityOpLimit_le`,
  `norm_cavityOpLimit_sub_le`, `continuousOn_cavityOpLimit`,
  `norm_cavityOpLimit_sub_le_of_rpow`, `fixedPoint_cavityOpLimit_unique_on_Ici`,
  `exists_fixedPoint_cavityOpLimit`.
- LePage representation and Campbell mean of `Φ_x(N)` (`lines 850–890`): `paretoTailIntensity`,
  `poissonCavityFunctional`, `exists_poissonRandomMeasure_paretoTailIntensity`,
  `map_rpow_neg_inv_volume_Ioi_eq_paretoTailIntensity`,
  `isPoissonRandomMeasure_map_rpow_neg_inv`, `integrable_paretoTailIntensity_cavity`,
  `ae_integrable_poisson_cavity`, `integrable_poissonCavityFunctional`,
  `integral_poisson_cavity_eq`, `cavityOpLimit_eq_inv_neg_sub_expectation`.
- Rescaled i.i.d. `Pareto(α)` point process convergence (`lines 846–867`): `paretoSampleMeasure`,
  `rescaledParetoPointProcess`, `tendsto_laplaceFunctional_rescaledParetoPointProcess`,
  `tendsto_laplaceFunctional_rescaledPareto_msmKernel`.
- Sokhotski–Plemelj Stieltjes inversion (`lines 906–910`):
  `tendsto_stieltjesTransform_inversion_interval`,
  `counterexample_stieltjes_inversion_minus_sign`.

## Formalization Notes

1. On line 909 of `IDRM.tex` (`arXiv:2509.12407`), the Sokhotski–Plemelj inversion formula is
   written with a minus sign as `ρ_H(λ) = -(1 / π) lim_{ε → 0⁺} Im g(λ + i ε)`. However, lines
   807, 830, and 895 define the resolvent with sign convention `G(z) = (A_n / √n - z I)⁻¹`, i.e.,
   `∫ (t - z)⁻¹ dμ(t)`, for which `Im G_{ii}(λ + i ε) > 0` and `Im S_n(λ + i ε) > 0` whenever
   `ε > 0` (`im_stieltjesTransform_pos`). Consequently, `-π⁻¹ Im g(λ + i ε) < 0` on the upper half
   plane (`counterexample_stieltjes_inversion_minus_sign`), and the nonnegative spectral measure
   is recovered with prefactor `+π⁻¹` (`tendsto_stieltjesTransform_inversion_interval`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_12407

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal Topology

/-! ### 1. Limiting Poisson Cavity Operator and Exact `x^α Γ(1 - α)` Kernel -/

section LimitingCavityOperator

/-- Limiting Poisson self-consistent cavity integral operator for `g(x; z)` against the power-law
intensity `α y^{-(1 + α)} dy` on `(0, ∞)`. -/
def cavityOpLimit (α : ℝ) (z : ℂ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (-z - ∫ y in Set.Ioi (0 : ℝ),
    g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) *
      (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ))⁻¹

/-- Definitional formula for `cavityOpLimit`. -/
theorem cavityOpLimit_def (α : ℝ) (z : ℂ) (g : ℝ → ℂ) (x : ℝ) :
    cavityOpLimit α z g x =
      (-z - ∫ y in Set.Ioi (0 : ℝ),
        g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) *
          (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ))⁻¹ := by
  rfl

@[simp]
theorem cavityOpLimit_zero_right (α : ℝ) (z : ℂ) (g : ℝ → ℂ) :
    cavityOpLimit α z g 0 = -z⁻¹ := by
  simp [cavityOpLimit_def]

/-- Fitness-averaged limiting bulk Stieltjes transform `g(z) = ∫_{0}^{∞} g(x) ρ_α(x) dx` against
the `Pareto(1, α)` density `paretoPDFReal 1 α` supported on `[1, ∞)`. -/
def avgCavityStieltjesLimit (α : ℝ) (g : ℝ → ℂ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), g x * ((ProbabilityTheory.paretoPDFReal 1 α x : ℝ) : ℂ)

/-- Definitional formula for `avgCavityStieltjesLimit`. -/
theorem avgCavityStieltjesLimit_def (α : ℝ) (g : ℝ → ℂ) :
    avgCavityStieltjesLimit α g =
      ∫ x in Set.Ioi (0 : ℝ), g x * ((ProbabilityTheory.paretoPDFReal 1 α x : ℝ) : ℂ) := by
  rfl

/-- Agreement of `avgCavityStieltjesLimit α g` over `(0, ∞)` with `avgCavityStieltjesFinite α g`
over `(1, ∞)`, since `paretoPDFReal 1 α` vanishes on `(0, 1)`. -/
theorem avgCavityStieltjesLimit_eq_avgCavityStieltjesFinite (α : ℝ) (g : ℝ → ℂ) :
    avgCavityStieltjesLimit α g = avgCavityStieltjesFinite α g := by
  rw [avgCavityStieltjesLimit_def, avgCavityStieltjesFinite_def,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  have hne1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
    rw [ae_iff]
    simp
  filter_upwards [hne1] with x hx1
  by_cases hx_gt1 : 1 < x
  · have hx_gt0 : 0 < x := zero_lt_one.trans hx_gt1
    rw [Set.indicator_of_mem (Set.mem_Ioi.2 hx_gt0), Set.indicator_of_mem (Set.mem_Ioi.2 hx_gt1)]
  · have hx_lt1 : x < 1 := lt_of_le_of_ne (not_lt.1 hx_gt1) hx1
    have hpdf0 : ProbabilityTheory.paretoPDFReal 1 α x = 0 := by
      simp [ProbabilityTheory.paretoPDFReal, not_le.2 hx_lt1]
    by_cases hx_gt0 : 0 < x <;> simp [hx_gt0, hx_gt1, hpdf0]

/-- Exact integrability of the limiting MSM cavity kernel: for `0 < α < 1` and `0 ≤ x`,
`y ↦ (1 - exp (-(x * y))) * (α * y ^ (-(1 + α)))` is integrable on `(0, ∞)`. -/
theorem integrableOn_msmLimitKernel {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    IntegrableOn (fun y : ℝ ↦ (1 - Real.exp (-(x * y))) * (α * y ^ (-(1 + α))))
      (Set.Ioi (0 : ℝ)) := by
  have h : IntegrableOn (fun y : ℝ ↦ α * (y ^ (-α - 1) * (1 - Real.exp (-y * x))))
      (Set.Ioi (0 : ℝ)) :=
    (ProbabilityTheory.integrableOn_rpow_one_sub_exp hα0 hα1 hx).const_mul α
  refine h.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  rw [show -(1 + α) = -α - 1 by ring, show -(x * y) = -y * x by ring]
  ring

/-- Exact Gamma evaluation of the limiting MSM cavity kernel: for `0 < α < 1` and `0 ≤ x`,
`∫_{0}^{∞} (1 - exp (-(x * y))) * (α * y ^ (-(1 + α))) dy = x ^ α * Γ(1 - α)`. -/
theorem integral_msmLimitKernel {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    (∫ y in Set.Ioi (0 : ℝ), (1 - Real.exp (-(x * y))) * (α * y ^ (-(1 + α)))) =
      x ^ α * Real.Gamma (1 - α) := by
  have hcongr : (∫ y in Set.Ioi (0 : ℝ), (1 - Real.exp (-(x * y))) * (α * y ^ (-(1 + α)))) =
      α * ∫ y in Set.Ioi (0 : ℝ), y ^ (-α - 1) * (1 - Real.exp (-y * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [show -(1 + α) = -α - 1 by ring, show -(x * y) = -y * x by ring]
    ring
  rw [hcongr, ProbabilityTheory.integral_rpow_one_sub_exp hα0 hα1 hx,
    ProbabilityTheory.paretoPowConst_def]
  field_simp [hα0.ne']

/-- Integrability of the integrand in `cavityOpLimit` on `(0, ∞)` for measurable bounded `g`. -/
theorem integrableOn_cavityOpLimit_integrand {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x)
    {g : ℝ → ℂ} (hg : Measurable g) (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (0 : ℝ), ‖g y‖ ≤ C) :
    IntegrableOn (fun y : ℝ ↦
        g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) * (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, hC⟩ := hg_bdd
  have hmeas : Measurable (fun y : ℝ ↦
      g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) * (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)) :=
    (hg.mul (Complex.measurable_ofReal.comp
      (measurable_const.sub (((measurable_const.mul measurable_id).neg).exp)))).mul
      (Complex.measurable_ofReal.comp ((measurable_id.pow_const _).const_mul α))
  refine ((integrableOn_msmLimitKernel hα0 hα1 hx).const_mul (max C 0)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  have hk0 : 0 ≤ 1 - Real.exp (-(x * y)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hdens0 : 0 ≤ α * y ^ (-(1 + α)) := mul_nonneg hα0.le (Real.rpow_nonneg hy.le _)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0,
    Complex.norm_real, Real.norm_of_nonneg hdens0]
  calc ‖g y‖ * (1 - Real.exp (-(x * y))) * (α * y ^ (-(1 + α)))
      ≤ max C 0 * (1 - Real.exp (-(x * y))) * (α * y ^ (-(1 + α))) := by
        gcongr
        exact (hC y hy).trans (le_max_left C 0)
    _ = max C 0 * ((1 - Real.exp (-(x * y))) * (α * y ^ (-(1 + α)))) := by ring

private lemma im_cavityOpLimit_integral_nonneg {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x)
    {g : ℝ → ℂ} (hg : Measurable g) (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (0 : ℝ), ‖g y‖ ≤ C)
    (hg_im : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ (g y).im) :
    0 ≤ (∫ y in Set.Ioi (0 : ℝ),
        g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) *
          (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)).im := by
  have hint := integrableOn_cavityOpLimit_integrand hα0 hα1 hx hg hg_bdd
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
  refine setIntegral_nonneg measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  have hk0 : 0 ≤ 1 - Real.exp (-(x * y)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hdens0 : 0 ≤ α * y ^ (-(1 + α)) := mul_nonneg hα0.le (Real.rpow_nonneg hy.le _)
  simp only [Complex.imCLM_apply, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
  exact mul_nonneg (mul_nonneg (hg_im y hy) hk0) hdens0

/-- The denominator of `cavityOpLimit α z g x` has imaginary part at most `-Im z`, hence is
nonzero and has norm at least `Im z` whenever `0 < α < 1`, `0 < Im z`, and `0 ≤ x`. -/
theorem cavityOpLimit_denom_bounds {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ} (hz : 0 < z.im)
    (hx : 0 ≤ x) {g : ℝ → ℂ} (hg : Measurable g)
    (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (0 : ℝ), ‖g y‖ ≤ C)
    (hg_im : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ (g y).im) :
    (-z - ∫ y in Set.Ioi (0 : ℝ),
        g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) *
          (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)).im ≤ -z.im ∧
      (-z - ∫ y in Set.Ioi (0 : ℝ),
        g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) *
          (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)) ≠ 0 ∧
      z.im ≤ ‖-z - ∫ y in Set.Ioi (0 : ℝ),
        g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) *
          (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)‖ := by
  have him0 := im_cavityOpLimit_integral_nonneg hα0 hα1 hx hg hg_bdd hg_im
  have him_le : (-z - ∫ y in Set.Ioi (0 : ℝ),
      g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) *
        (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)).im ≤ -z.im := by
    simp only [sub_im, neg_im]
    linarith
  obtain ⟨hne, hnorm, -, -⟩ := inv_herglotz_of_im_le_neg hz him_le
  exact ⟨him_le, hne, hnorm⟩

/-- Herglotz preservation for `cavityOpLimit` (imaginary part): if `0 < α < 1`, `0 < Im z`,
`0 ≤ x`, and `g` is bounded measurable on `(0, ∞)` with `Im (g y) ≥ 0`, then
`0 < Im (cavityOpLimit α z g x)`. -/
theorem im_cavityOpLimit_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ} (hz : 0 < z.im)
    (hx : 0 ≤ x) {g : ℝ → ℂ} (hg : Measurable g)
    (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (0 : ℝ), ‖g y‖ ≤ C)
    (hg_im : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ (g y).im) :
    0 < (cavityOpLimit α z g x).im := by
  rw [cavityOpLimit_def]
  exact (inv_herglotz_of_im_le_neg hz
    (cavityOpLimit_denom_bounds hα0 hα1 hz hx hg hg_bdd hg_im).1).2.2.1

/-- Herglotz preservation for `cavityOpLimit` (norm bound): under the same hypotheses,
`‖cavityOpLimit α z g x‖ ≤ (Im z)⁻¹`. -/
theorem norm_cavityOpLimit_le {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ} (hz : 0 < z.im)
    (hx : 0 ≤ x) {g : ℝ → ℂ} (hg : Measurable g)
    (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (0 : ℝ), ‖g y‖ ≤ C)
    (hg_im : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ (g y).im) :
    ‖cavityOpLimit α z g x‖ ≤ (z.im)⁻¹ := by
  rw [cavityOpLimit_def]
  exact (inv_herglotz_of_im_le_neg hz
    (cavityOpLimit_denom_bounds hα0 hα1 hz hx hg hg_bdd hg_im).1).2.2.2

/-- Pointwise Lipschitz stability of `cavityOpLimit`: for Herglotz bounded measurable profiles
`g₁, g₂` with `‖g₁ y - g₂ y‖ ≤ δ` on `(0, ∞)`,
`‖cavityOpLimit α z g₁ x - cavityOpLimit α z g₂ x‖ ≤ (Im z)⁻² * (x ^ α * Γ(1 - α)) * δ`. -/
theorem norm_cavityOpLimit_sub_le {α x δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ} (hz : 0 < z.im)
    (hx : 0 ≤ x) {g₁ g₂ : ℝ → ℂ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hg₁_bdd : ∃ C, ∀ y ∈ Set.Ioi (0 : ℝ), ‖g₁ y‖ ≤ C)
    (hg₂_bdd : ∃ C, ∀ y ∈ Set.Ioi (0 : ℝ), ‖g₂ y‖ ≤ C)
    (hg₁_im : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ (g₁ y).im)
    (hg₂_im : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ (g₂ y).im)
    (hdiff : ∀ y ∈ Set.Ioi (0 : ℝ), ‖g₁ y - g₂ y‖ ≤ δ) :
    ‖cavityOpLimit α z g₁ x - cavityOpLimit α z g₂ x‖ ≤
      (z.im)⁻¹ ^ 2 * (x ^ α * Real.Gamma (1 - α)) * δ := by
  have hb₁ := cavityOpLimit_denom_bounds hα0 hα1 hz hx hg₁ hg₁_bdd hg₁_im
  have hb₂ := cavityOpLimit_denom_bounds hα0 hα1 hz hx hg₂ hg₂_bdd hg₂_im
  have hint₁ := integrableOn_cavityOpLimit_integrand hα0 hα1 hx hg₁ hg₁_bdd
  have hint₂ := integrableOn_cavityOpLimit_integrand hα0 hα1 hx hg₂ hg₂_bdd
  rw [cavityOpLimit_def, cavityOpLimit_def]
  refine (norm_inv_sub_inv_le_of_im_le_neg hz hb₁.1 hb₂.1).trans ?_
  have hsub_eq : (-z - ∫ y in Set.Ioi (0 : ℝ),
        g₁ y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) * (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)) -
      (-z - ∫ y in Set.Ioi (0 : ℝ),
        g₂ y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) * (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)) =
      -(∫ y in Set.Ioi (0 : ℝ),
        (g₁ y - g₂ y) * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) *
          (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)) := by
    rw [sub_sub_sub_cancel_left, ← neg_sub, ← integral_sub hint₁ hint₂]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
  rw [hsub_eq, norm_neg]
  have hint_diff : ‖∫ y in Set.Ioi (0 : ℝ),
      (g₁ y - g₂ y) * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) *
        (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)‖ ≤ (x ^ α * Real.Gamma (1 - α)) * δ := by
    calc ‖∫ y in Set.Ioi (0 : ℝ),
          (g₁ y - g₂ y) * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) *
            (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)‖
        ≤ ∫ y in Set.Ioi (0 : ℝ),
            ‖(g₁ y - g₂ y) * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) *
              (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Set.Ioi (0 : ℝ),
            δ * ((1 - Real.exp (-(x * y))) * (α * y ^ (-(1 + α)))) := by
          refine setIntegral_mono_on (hint₁.sub hint₂ |>.congr_fun (fun y _ ↦ by simp; ring)
            measurableSet_Ioi).norm ((integrableOn_msmLimitKernel hα0 hα1 hx).const_mul δ)
            measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
          have hk0 : 0 ≤ 1 - Real.exp (-(x * y)) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
          have hdens0 : 0 ≤ α * y ^ (-(1 + α)) := mul_nonneg hα0.le (Real.rpow_nonneg hy.le _)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0,
            Complex.norm_real, Real.norm_of_nonneg hdens0]
          calc ‖g₁ y - g₂ y‖ * (1 - Real.exp (-(x * y))) * (α * y ^ (-(1 + α)))
              ≤ δ * (1 - Real.exp (-(x * y))) * (α * y ^ (-(1 + α))) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hdiff y hy) hk0) hdens0
            _ = δ * ((1 - Real.exp (-(x * y))) * (α * y ^ (-(1 + α)))) := by ring
      _ = (x ^ α * Real.Gamma (1 - α)) * δ := by
          rw [integral_const_mul, integral_msmLimitKernel hα0 hα1 hx, mul_comm]
  calc (z.im)⁻¹ ^ 2 * ‖∫ y in Set.Ioi (0 : ℝ),
          (g₁ y - g₂ y) * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) *
            (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)‖
      ≤ (z.im)⁻¹ ^ 2 * ((x ^ α * Real.Gamma (1 - α)) * δ) :=
        mul_le_mul_of_nonneg_left hint_diff (by positivity)
    _ = (z.im)⁻¹ ^ 2 * (x ^ α * Real.Gamma (1 - α)) * δ := by ring

/-- Continuity of `cavityOpLimit α z g` on `[0, ∞)` whenever `0 < α < 1`, `0 < Im z`, and `g` is
bounded measurable on `(0, ∞)` with nonnegative imaginary part. -/
theorem continuousOn_cavityOpLimit {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ} (hz : 0 < z.im)
    {g : ℝ → ℂ} (hg : Measurable g) (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (0 : ℝ), ‖g y‖ ≤ C)
    (hg_im : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ (g y).im) :
    ContinuousOn (cavityOpLimit α z g) (Set.Ici (0 : ℝ)) := by
  obtain ⟨C, hC⟩ := hg_bdd
  let F : ℝ → ℝ → ℂ := fun x y ↦
    g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) * (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)
  have hI_Icc : ∀ {R : ℝ}, 0 ≤ R →
      ContinuousOn (fun x ↦ ∫ y in Set.Ioi (0 : ℝ), F x y) (Set.Icc (0 : ℝ) R) := by
    intro R hR
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun y ↦ max C 0 * ((1 - Real.exp (-(R * y))) * (α * y ^ (-(1 + α)))))
      (fun x hx ↦
        (integrableOn_cavityOpLimit_integrand hα0 hα1 hx.1 hg ⟨C, hC⟩).aestronglyMeasurable)
      (fun x hx ↦ ?_) ((integrableOn_msmLimitKernel hα0 hα1 hR).const_mul (max C 0))
      (Filter.Eventually.of_forall fun y ↦ ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.sub (Real.continuous_exp.comp
          (continuous_id.mul continuous_const).neg)))).mul continuous_const).continuousOn)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hk0 : 0 ≤ 1 - Real.exp (-(x * y)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.1]))
    have hk_le : 1 - Real.exp (-(x * y)) ≤ 1 - Real.exp (-(R * y)) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [hx.2])) 1
    have hdens0 : 0 ≤ α * y ^ (-(1 + α)) := mul_nonneg hα0.le (Real.rpow_nonneg hy.le _)
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0,
      Complex.norm_real, Real.norm_of_nonneg hdens0]
    calc ‖g y‖ * (1 - Real.exp (-(x * y))) * (α * y ^ (-(1 + α)))
        ≤ max C 0 * (1 - Real.exp (-(R * y))) * (α * y ^ (-(1 + α))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul ((hC y hy).trans (le_max_left C 0)) hk_le hk0 (le_max_right C 0)) hdens0
      _ = max C 0 * ((1 - Real.exp (-(R * y))) * (α * y ^ (-(1 + α)))) := by ring
  have hI_Ici : ContinuousOn (fun x ↦ ∫ y in Set.Ioi (0 : ℝ), F x y) (Set.Ici (0 : ℝ)) := by
    intro x (hx : 0 ≤ x)
    refine (hI_Icc (by linarith : 0 ≤ x + 1) x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici (0 : ℝ))
      (Iio_mem_nhds (by linarith : x < x + 1))) (fun t ht ↦ ⟨ht.1, ht.2.le⟩)
  exact (continuousOn_const.sub hI_Ici).inv₀ fun x hx ↦
    (cavityOpLimit_denom_bounds hα0 hα1 hz hx hg ⟨C, hC⟩ hg_im).2.1

/-- Weighted Lipschitz stability of `cavityOpLimit` in the `y ^ (α / 2)` gauge: if
`‖g₁ y - g₂ y‖ ≤ δ * y ^ (α / 2)` on `(0, ∞)`, then for `0 < α < 1`, `0 < Im z`, and `0 ≤ x`,
`‖cavityOpLimit α z g₁ x - cavityOpLimit α z g₂ x‖ ≤ (2 Γ(1 - α / 2) / (Im z)²) δ x ^ (α / 2)`. -/
theorem norm_cavityOpLimit_sub_le_of_rpow {α x δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℂ} (hz : 0 < z.im) (hx : 0 ≤ x)
    {g₁ g₂ : ℝ → ℂ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hg₁_bdd : ∃ C, ∀ y ∈ Set.Ioi (0 : ℝ), ‖g₁ y‖ ≤ C)
    (hg₂_bdd : ∃ C, ∀ y ∈ Set.Ioi (0 : ℝ), ‖g₂ y‖ ≤ C)
    (hg₁_im : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ (g₁ y).im)
    (hg₂_im : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ (g₂ y).im)
    (hdiff : ∀ y ∈ Set.Ioi (0 : ℝ), ‖g₁ y - g₂ y‖ ≤ δ * y ^ (α / 2)) :
    ‖cavityOpLimit α z g₁ x - cavityOpLimit α z g₂ x‖ ≤
      (2 * Real.Gamma (1 - α / 2) / z.im ^ 2) * δ * x ^ (α / 2) := by
  have hαh0 : 0 < α / 2 := by linarith
  have hαh1 : α / 2 < 1 := by linarith
  have hb₁ := cavityOpLimit_denom_bounds hα0 hα1 hz hx hg₁ hg₁_bdd hg₁_im
  have hb₂ := cavityOpLimit_denom_bounds hα0 hα1 hz hx hg₂ hg₂_bdd hg₂_im
  have hint₁ := integrableOn_cavityOpLimit_integrand hα0 hα1 hx hg₁ hg₁_bdd
  have hint₂ := integrableOn_cavityOpLimit_integrand hα0 hα1 hx hg₂ hg₂_bdd
  rw [cavityOpLimit_def, cavityOpLimit_def]
  refine (norm_inv_sub_inv_le_of_im_le_neg hz hb₁.1 hb₂.1).trans ?_
  have hsub_eq : (-z - ∫ y in Set.Ioi (0 : ℝ),
        g₁ y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) * (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)) -
      (-z - ∫ y in Set.Ioi (0 : ℝ),
        g₂ y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) * (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)) =
      -(∫ y in Set.Ioi (0 : ℝ), (g₁ y - g₂ y) * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) *
        (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)) := by
    rw [sub_sub_sub_cancel_left, ← neg_sub, ← integral_sub hint₁ hint₂]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
  rw [hsub_eq, norm_neg]
  have hint_diff : ‖∫ y in Set.Ioi (0 : ℝ), (g₁ y - g₂ y) * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) *
      (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)‖ ≤
      (2 * δ) * (x ^ (α / 2) * Real.Gamma (1 - α / 2)) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ y in Set.Ioi (0 : ℝ), ‖(g₁ y - g₂ y) * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) *
            (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)‖
        ≤ ∫ y in Set.Ioi (0 : ℝ),
            (2 * δ) * ((1 - Real.exp (-(x * y))) * ((α / 2) * y ^ (-(1 + α / 2)))) := by
          refine setIntegral_mono_on (hint₁.sub hint₂ |>.congr_fun (fun y _ ↦ by simp; ring)
            measurableSet_Ioi).norm
            ((integrableOn_msmLimitKernel hαh0 hαh1 hx).const_mul (2 * δ))
            measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
          have hk0 : 0 ≤ 1 - Real.exp (-(x * y)) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
          have hdens0 : 0 ≤ α * y ^ (-(1 + α)) := mul_nonneg hα0.le (Real.rpow_nonneg hy.le _)
          have hrpow : y ^ (α / 2) * y ^ (-(1 + α)) = y ^ (-(1 + α / 2)) := by
            rw [← Real.rpow_add hy]; congr 1; ring
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0,
            Complex.norm_real, Real.norm_of_nonneg hdens0]
          calc ‖g₁ y - g₂ y‖ * (1 - Real.exp (-(x * y))) * (α * y ^ (-(1 + α)))
              ≤ (δ * y ^ (α / 2)) * (1 - Real.exp (-(x * y))) * (α * y ^ (-(1 + α))) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hdiff y hy) hk0) hdens0
            _ = (2 * δ) * ((1 - Real.exp (-(x * y))) * ((α / 2) * y ^ (-(1 + α / 2)))) := by
                rw [← hrpow]; ring
      _ = (2 * δ) * (x ^ (α / 2) * Real.Gamma (1 - α / 2)) := by
          rw [integral_const_mul, integral_msmLimitKernel hαh0 hαh1 hx]
  calc (z.im)⁻¹ ^ 2 * ‖∫ y in Set.Ioi (0 : ℝ),
          (g₁ y - g₂ y) * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) *
            (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)‖
      ≤ (z.im)⁻¹ ^ 2 * ((2 * δ) * (x ^ (α / 2) * Real.Gamma (1 - α / 2))) :=
        mul_le_mul_of_nonneg_left hint_diff (by positivity)
    _ = (2 * Real.Gamma (1 - α / 2) / z.im ^ 2) * δ * x ^ (α / 2) := by field_simp [hz.ne']

private lemma norm_cavityOpLimit_add_inv_le_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℂ} (hz : 0 < z.im) {g : ℝ → ℂ} (hg : Measurable g)
    (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (0 : ℝ), ‖g y‖ ≤ C)
    (hg_im : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ (g y).im) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, 0 ≤ x →
      ‖cavityOpLimit α z g x - (-z⁻¹)‖ ≤ M * x ^ (α / 2) := by
  obtain ⟨C, hC⟩ := hg_bdd
  let M : ℝ := max ((z.im)⁻¹ ^ 2 * Real.Gamma (1 - α) * max C 0) (2 * (z.im)⁻¹)
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_right _ _)
  refine ⟨M, hM0, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [cavityOpLimit_zero_right, sub_self, norm_zero]; positivity
  · rcases le_or_gt x 1 with hx_le1 | hx_gt1
    · have hsub := norm_cavityOpLimit_sub_le (δ := max C 0) hα0 hα1 hz hx
        hg (measurable_const : Measurable (fun _ : ℝ ↦ (0 : ℂ)))
        ⟨C, hC⟩ ⟨0, fun _ _ ↦ by simp⟩ hg_im (fun _ _ ↦ by simp)
        (fun y hy ↦ by simpa using (hC y hy).trans (le_max_left C 0))
      rw [show cavityOpLimit α z (fun _ : ℝ ↦ (0 : ℂ)) x = -z⁻¹ by simp [cavityOpLimit_def]] at hsub
      have hgamma : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
      have hrpow : x ^ α ≤ x ^ (α / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 (by linarith)
      have hcoeff0 : 0 ≤ (z.im)⁻¹ ^ 2 * Real.Gamma (1 - α) * max C 0 := by positivity
      calc ‖cavityOpLimit α z g x - (-z⁻¹)‖
          ≤ (z.im)⁻¹ ^ 2 * (x ^ α * Real.Gamma (1 - α)) * max C 0 := hsub
        _ = ((z.im)⁻¹ ^ 2 * Real.Gamma (1 - α) * max C 0) * x ^ α := by ring
        _ ≤ M * x ^ (α / 2) := mul_le_mul (le_max_left _ _) hrpow (Real.rpow_nonneg hx _) hM0
    · have hnorm_g := norm_cavityOpLimit_le hα0 hα1 hz hx hg ⟨C, hC⟩ hg_im
      have hnorm_z : ‖-z⁻¹‖ ≤ (z.im)⁻¹ := by
        rw [← inv_neg]; exact (inv_herglotz_of_im_le_neg hz (by simp)).2.2.2
      calc ‖cavityOpLimit α z g x - (-z⁻¹)‖
          ≤ ‖cavityOpLimit α z g x‖ + ‖-z⁻¹‖ := norm_sub_le _ _
        _ ≤ (2 * (z.im)⁻¹) * 1 := by linarith
        _ ≤ M * x ^ (α / 2) :=
            mul_le_mul (le_max_right _ _) (Real.one_le_rpow hx_gt1.le (by linarith)) zero_le_one hM0

/-- Uniqueness on `[0, ∞)` of bounded measurable Herglotz fixed points of `cavityOpLimit α z`
whenever `0 < α < 1`, `0 < Im z`, and `2 Γ(1 - α / 2) < (Im z)²`. -/
theorem fixedPoint_cavityOpLimit_unique_on_Ici {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℂ} (hz0 : 0 < z.im) (hz : 2 * Real.Gamma (1 - α / 2) < z.im ^ 2)
    {g₁ g₂ : ℝ → ℂ}
    (hg₁ : Measurable g₁) (hg₁_bdd : ∃ C, ∀ y ∈ Set.Ioi (0 : ℝ), ‖g₁ y‖ ≤ C)
    (hg₁_im : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ (g₁ y).im)
    (hfp₁ : ∀ x, 0 ≤ x → g₁ x = cavityOpLimit α z g₁ x)
    (hg₂ : Measurable g₂) (hg₂_bdd : ∃ C, ∀ y ∈ Set.Ioi (0 : ℝ), ‖g₂ y‖ ≤ C)
    (hg₂_im : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ (g₂ y).im)
    (hfp₂ : ∀ x, 0 ≤ x → g₂ x = cavityOpLimit α z g₂ x) :
    ∀ x, 0 ≤ x → g₁ x = g₂ x := by
  obtain ⟨M₁, _, hM₁⟩ := norm_cavityOpLimit_add_inv_le_rpow hα0 hα1 hz0 hg₁ hg₁_bdd hg₁_im
  obtain ⟨M₂, _, hM₂⟩ := norm_cavityOpLimit_add_inv_le_rpow hα0 hα1 hz0 hg₂ hg₂_bdd hg₂_im
  let q : ℝ := 2 * Real.Gamma (1 - α / 2) / z.im ^ 2
  have hgamma : 0 < Real.Gamma (1 - α / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hq0 : 0 < q := div_pos (by positivity) (pow_pos hz0 2)
  have hq1 : q < 1 := (div_lt_one (pow_pos hz0 2)).mpr hz
  have h_iter : ∀ m : ℕ, ∀ x, 0 ≤ x → ‖g₁ x - g₂ x‖ ≤ q ^ m * (M₁ + M₂) * x ^ (α / 2) := by
    intro m
    induction m with
    | zero =>
      intro x hx
      rw [pow_zero, one_mul, hfp₁ x hx, hfp₂ x hx]
      calc ‖cavityOpLimit α z g₁ x - cavityOpLimit α z g₂ x‖
          = ‖(cavityOpLimit α z g₁ x - (-z⁻¹)) - (cavityOpLimit α z g₂ x - (-z⁻¹))‖ := by
              congr 1; ring
        _ ≤ ‖cavityOpLimit α z g₁ x - (-z⁻¹)‖ + ‖cavityOpLimit α z g₂ x - (-z⁻¹)‖ :=
            norm_sub_le _ _
        _ ≤ (M₁ + M₂) * x ^ (α / 2) := by linarith [hM₁ x hx, hM₂ x hx]
    | succ m ih =>
      intro x hx
      rw [hfp₁ x hx, hfp₂ x hx]
      have hstep := norm_cavityOpLimit_sub_le_of_rpow (δ := q ^ m * (M₁ + M₂))
        hα0 hα1 hz0 hx hg₁ hg₂ hg₁_bdd hg₂_bdd hg₁_im hg₂_im (fun y (hy : 0 < y) ↦ ih y hy.le)
      calc ‖cavityOpLimit α z g₁ x - cavityOpLimit α z g₂ x‖
          ≤ q * (q ^ m * (M₁ + M₂)) * x ^ (α / 2) := hstep
        _ = q ^ (m + 1) * (M₁ + M₂) * x ^ (α / 2) := by ring
  intro x hx
  have hlim : Tendsto (fun m : ℕ ↦ q ^ m * (M₁ + M₂) * x ^ (α / 2)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const (M₁ + M₂)).mul_const
      (x ^ (α / 2))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun m ↦ h_iter m x hx)))

private def picardLimit (α : ℝ) (z : ℂ) : ℕ → ℝ → ℂ
  | 0 => fun _ ↦ -z⁻¹
  | m + 1 => fun x ↦ cavityOpLimit α z (picardLimit α z m) (max x 0)

private lemma picardLimit_max_zero (α : ℝ) (z : ℂ) (m : ℕ) (x : ℝ) :
    picardLimit α z m (max x 0) = picardLimit α z m x := by
  cases m with | zero => rfl | succ m => simp [picardLimit]

private lemma picardLimit_props {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ} (hz0 : 0 < z.im)
    (m : ℕ) : Continuous (picardLimit α z m) ∧
      (∀ x, 0 < (picardLimit α z m x).im) ∧ (∀ x, ‖picardLimit α z m x‖ ≤ (z.im)⁻¹) := by
  induction m with
  | zero =>
    have hinv := inv_herglotz_of_im_le_neg hz0 (w := -z) (by simp)
    refine ⟨continuous_const, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simpa only [picardLimit, inv_neg] using hinv.2.2.1
    · simpa only [picardLimit, inv_neg] using hinv.2.2.2
  | succ m ih =>
    obtain ⟨hcont, him, hnorm⟩ := ih
    have hbdd : ∃ C, ∀ y ∈ Set.Ioi (0 : ℝ), ‖picardLimit α z m y‖ ≤ C :=
      ⟨(z.im)⁻¹, fun y _ ↦ hnorm y⟩
    have him0 : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ (picardLimit α z m y).im := fun y _ ↦ (him y).le
    exact ⟨(continuousOn_cavityOpLimit hα0 hα1 hz0 hcont.measurable hbdd him0).comp_continuous
        (continuous_id.max continuous_const) (fun x ↦ le_max_right x 0),
      fun x ↦ im_cavityOpLimit_pos hα0 hα1 hz0 (le_max_right x 0) hcont.measurable hbdd him0,
      fun x ↦ norm_cavityOpLimit_le hα0 hα1 hz0 (le_max_right x 0) hcont.measurable hbdd him0⟩

/-- Existence of a continuous Herglotz fixed point of `cavityOpLimit α z` on `[0, ∞)` whenever
`0 < α < 1`, `0 < Im z`, and `2 Γ(1 - α / 2) < (Im z)²`. -/
theorem exists_fixedPoint_cavityOpLimit {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℂ} (hz0 : 0 < z.im) (hz : 2 * Real.Gamma (1 - α / 2) < z.im ^ 2) :
    ∃ g : ℝ → ℂ, Continuous g ∧ (∀ x, 0 < (g x).im) ∧ (∀ x, ‖g x‖ ≤ (z.im)⁻¹) ∧
      ∀ x, 0 ≤ x → g x = cavityOpLimit α z g x := by
  let q : ℝ := 2 * Real.Gamma (1 - α / 2) / z.im ^ 2
  have hgamma : 0 < Real.Gamma (1 - α / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hq0 : 0 < q := div_pos (by positivity) (pow_pos hz0 2)
  have hq1 : q < 1 := (div_lt_one (pow_pos hz0 2)).mpr hz
  have hprops := picardLimit_props hα0 hα1 hz0
  obtain ⟨M₀, hM₀_nonneg, hM₀⟩ := norm_cavityOpLimit_add_inv_le_rpow hα0 hα1 hz0
    (hprops 0).1.measurable ⟨(z.im)⁻¹, fun y _ ↦ (hprops 0).2.2 y⟩
    (fun y _ ↦ ((hprops 0).2.1 y).le)
  let d : ℕ → ℝ → ℂ := fun m x ↦ picardLimit α z (m + 1) x - picardLimit α z m x
  have hd_bound : ∀ m x, ‖d m x‖ ≤ q ^ m * M₀ * (max x 0) ^ (α / 2) := by
    intro m
    induction m with
    | zero =>
      intro x; simpa [d, picardLimit, pow_zero, one_mul] using hM₀ (max x 0) (le_max_right x 0)
    | succ m ih =>
      intro x
      have hstep := norm_cavityOpLimit_sub_le_of_rpow (δ := q ^ m * M₀)
        hα0 hα1 hz0 (le_max_right x 0) (hprops (m + 1)).1.measurable (hprops m).1.measurable
        ⟨(z.im)⁻¹, fun y _ ↦ (hprops (m + 1)).2.2 y⟩ ⟨(z.im)⁻¹, fun y _ ↦ (hprops m).2.2 y⟩
        (fun y _ ↦ ((hprops (m + 1)).2.1 y).le) (fun y _ ↦ ((hprops m).2.1 y).le)
        (fun y (hy : 0 < y) ↦ by simpa [d, max_eq_left hy.le] using ih y)
      calc ‖d (m + 1) x‖ ≤ q * (q ^ m * M₀) * (max x 0) ^ (α / 2) := hstep
        _ = q ^ (m + 1) * M₀ * (max x 0) ^ (α / 2) := by ring
  let g : ℝ → ℂ := fun x ↦ -z⁻¹ + ∑' m : ℕ, d m x
  have hsum_maj : ∀ x : ℝ, Summable (fun m : ℕ ↦ q ^ m * M₀ * (max x 0) ^ (α / 2)) := fun x ↦
    ((summable_geometric_of_lt_one hq0.le hq1).mul_right M₀).mul_right ((max x 0) ^ (α / 2))
  have hsum_norm : ∀ x : ℝ, Summable (fun m : ℕ ↦ ‖d m x‖) := fun x ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ hd_bound m x) (hsum_maj x)
  have hg_cont : Continuous g := by
    have hcont_Iic : ∀ {R : ℝ}, 0 ≤ R → ContinuousOn (fun x ↦ ∑' m : ℕ, d m x) (Set.Iic R) := by
      intro R hR
      refine continuousOn_tsum
        (fun m ↦ ((hprops (m + 1)).1.sub (hprops m).1).continuousOn)
        (((summable_geometric_of_lt_one hq0.le hq1).mul_right M₀).mul_right (R ^ (α / 2)))
        (fun m x (hx : x ≤ R) ↦ (hd_bound m x).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (le_max_right x 0) (max_le hx hR) (by linarith)) (by positivity)))
    refine continuous_const.add (continuous_iff_continuousAt.mpr fun x ↦ ?_)
    exact (hcont_Iic (by positivity : 0 ≤ max x 0 + 1)).continuousAt (Filter.mem_of_superset
      (Iio_mem_nhds (lt_add_of_le_of_pos (le_max_left x 0) one_pos)) Iio_subset_Iic_self)
  have htail : ∀ k : ℕ, ∀ x : ℝ,
      ‖picardLimit α z k x - g x‖ ≤ ((1 - q)⁻¹ * q ^ k * M₀) * (max x 0) ^ (α / 2) := by
    intro k x
    have hsplit := (hsum_norm x).of_norm.sum_add_tsum_nat_add k
    have htel := Finset.sum_range_sub (fun i ↦ picardLimit α z i x) k
    have hsub_eq : picardLimit α z k x - g x = -(∑' i : ℕ, d (i + k) x) := by
      dsimp only [g]
      rw [← hsplit]
      dsimp only [d]
      rw [htel]
      have h0 : picardLimit α z 0 x = -z⁻¹ := rfl
      rw [h0]
      ring
    rw [hsub_eq, norm_neg]
    calc ‖∑' i : ℕ, d (i + k) x‖
        ≤ ∑' i : ℕ, ‖d (i + k) x‖ :=
          norm_tsum_le_tsum_norm ((hsum_norm x).comp_injective (add_left_injective k))
      _ ≤ ∑' i : ℕ, (q ^ (i + k) * M₀ * (max x 0) ^ (α / 2)) :=
          ((hsum_norm x).comp_injective (add_left_injective k)).tsum_le_tsum
            (fun i ↦ hd_bound (i + k) x) ((hsum_maj x).comp_injective (add_left_injective k))
      _ = ∑' i : ℕ, q ^ i * (q ^ k * M₀ * (max x 0) ^ (α / 2)) :=
          tsum_congr fun i ↦ by rw [pow_add]; ring
      _ = ((1 - q)⁻¹ * q ^ k * M₀) * (max x 0) ^ (α / 2) := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one hq0.le hq1]; ring
  have htendsto : ∀ x : ℝ, Tendsto (fun k : ℕ ↦ picardLimit α z k x) atTop (𝓝 (g x)) := fun x ↦
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ htail k x) (by simpa using ((((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
        ).const_mul (1 - q)⁻¹).mul_const M₀).mul_const ((max x 0) ^ (α / 2)))))
  have hg_im0 : ∀ x : ℝ, 0 ≤ (g x).im := fun x ↦
    ge_of_tendsto ((Complex.continuous_im.continuousAt).tendsto.comp (htendsto x))
      (Filter.Eventually.of_forall fun k ↦ ((hprops k).2.1 x).le)
  have hg_norm : ∀ x : ℝ, ‖g x‖ ≤ (z.im)⁻¹ := fun x ↦
    le_of_tendsto ((continuous_norm.continuousAt).tendsto.comp (htendsto x))
      (Filter.Eventually.of_forall fun k ↦ (hprops k).2.2 x)
  have hg_fp : ∀ x : ℝ, 0 ≤ x → g x = cavityOpLimit α z g x := by
    intro x hx
    refine tendsto_nhds_unique ((htendsto x).comp (tendsto_add_atTop_nat 1)) ?_
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (by simpa using (((((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
        ).const_mul (1 - q)⁻¹).mul_const M₀).const_mul q).mul_const (x ^ (α / 2)))))
    dsimp only [Function.comp_def]
    rw [show picardLimit α z (k + 1) x = cavityOpLimit α z (picardLimit α z k) x by
      simp [picardLimit, max_eq_left hx]]
    exact norm_cavityOpLimit_sub_le_of_rpow (δ := (1 - q)⁻¹ * q ^ k * M₀)
      hα0 hα1 hz0 hx (hprops k).1.measurable hg_cont.measurable
      ⟨(z.im)⁻¹, fun y _ ↦ (hprops k).2.2 y⟩ ⟨(z.im)⁻¹, fun y _ ↦ hg_norm y⟩
      (fun y _ ↦ ((hprops k).2.1 y).le) (fun y _ ↦ hg_im0 y)
      (fun y (hy : 0 < y) ↦ by simpa [max_eq_left hy.le] using htail k y)
  have hg_im_pos : ∀ x : ℝ, 0 < (g x).im := by
    intro x
    have hg_max : g (max x 0) = g x := by dsimp only [g, d]; simp only [picardLimit_max_zero]
    rw [← hg_max, hg_fp (max x 0) (le_max_right x 0)]
    exact im_cavityOpLimit_pos hα0 hα1 hz0 (le_max_right x 0) hg_cont.measurable
      ⟨(z.im)⁻¹, fun y _ ↦ hg_norm y⟩ (fun y _ ↦ hg_im0 y)
  exact ⟨g, hg_cont, hg_im_pos, hg_norm, hg_fp⟩

end LimitingCavityOperator

/-! ### 2. LePage Power-Law Intensity Pushforward and Campbell's Formula -/

section PoissonCampbellAndLePage

/-- Pareto-tail intensity measure `Λ_α(dy) = 1_{(0, ∞)}(y) α y^{-(1 + α)} dy` of the limiting
rescaled fitness Poisson point process on `ℝ`. -/
def paretoTailIntensity (α : ℝ) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then α * y ^ (-(1 + α)) else 0))

/-- Definitional formula for `paretoTailIntensity`. -/
theorem paretoTailIntensity_def (α : ℝ) :
    paretoTailIntensity α =
      volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then α * y ^ (-(1 + α)) else 0)) := by
  rfl

/-- `paretoTailIntensity α` is `SigmaFinite` on `ℝ` for every `α : ℝ`. -/
instance instSigmaFiniteParetoTailIntensity (α : ℝ) : SigmaFinite (paretoTailIntensity α) := by
  rw [paretoTailIntensity_def]
  infer_instance

/-- Marked Poisson linear functional `Φ_x(μ) = ∫ g(y) (1 - e^{-x y}) dμ(y)`. -/
def poissonCavityFunctional (g : ℝ → ℂ) (x : ℝ) (μ : Measure ℝ) : ℂ :=
  ∫ y, g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) ∂μ

/-- Definitional formula for `poissonCavityFunctional`. -/
theorem poissonCavityFunctional_def (g : ℝ → ℂ) (x : ℝ) (μ : Measure ℝ) :
    poissonCavityFunctional g x μ = ∫ y, g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) ∂μ := by
  rfl

/-- Canonical realization of a Poisson random measure with intensity `paretoTailIntensity α` on
`Measure ℝ`. -/
theorem exists_poissonRandomMeasure_paretoTailIntensity (α : ℝ) :
    IsPoissonRandomMeasure (paretoTailIntensity α).poissonLaw id (paretoTailIntensity α) :=
  isPoissonRandomMeasure_poissonLaw (paretoTailIntensity α)

/-- LePage power-law intensity transformation: for `0 < α`, pushing forward Lebesgue measure on
`(0, ∞)` along `t ↦ t ^ (-(1 / α))` yields `paretoTailIntensity α`. -/
theorem map_rpow_neg_inv_volume_Ioi_eq_paretoTailIntensity {α : ℝ} (hα : 0 < α) :
    (volume.restrict (Set.Ioi (0 : ℝ))).map (fun t : ℝ ↦ t ^ (-(1 / α))) =
      paretoTailIntensity α := by
  let φ : ℝ → ℝ := fun t ↦ t ^ (-(1 / α))
  let ψ : ℝ → ℝ := fun y ↦ y ^ (-α)
  have hφ_meas : Measurable φ := measurable_id.pow_const _
  ext s hs
  rw [Measure.map_apply hφ_meas hs, Measure.restrict_apply (hφ_meas hs),
    paretoTailIntensity_def, withDensity_apply _ hs]
  have himg : ψ '' (s ∩ Set.Ioi (0 : ℝ)) = φ ⁻¹' s ∩ Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
    constructor
    · rintro ⟨y, ⟨hys, hy0⟩, rfl⟩
      refine ⟨?_, Real.rpow_pos_of_pos hy0 _⟩
      dsimp only [φ, ψ]
      rw [← Real.rpow_mul hy0.le, show (-α) * -(1 / α) = 1 by field_simp [hα.ne'], Real.rpow_one]
      exact hys
    · rintro ⟨hts, ht0⟩
      refine ⟨φ t, ⟨hts, Real.rpow_pos_of_pos ht0 _⟩, ?_⟩
      dsimp only [φ, ψ]
      rw [← Real.rpow_mul ht0.le, show -(1 / α) * (-α) = 1 by field_simp [hα.ne'], Real.rpow_one]
  have hinj : Set.InjOn ψ (s ∩ Set.Ioi (0 : ℝ)) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have h₁ : φ (ψ y₁) = y₁ := by
      dsimp only [φ, ψ]
      rw [← Real.rpow_mul hy₁.2.le, show (-α) * -(1 / α) = 1 by field_simp [hα.ne'],
        Real.rpow_one]
    have h₂ : φ (ψ y₂) = y₂ := by
      dsimp only [φ, ψ]
      rw [← Real.rpow_mul hy₂.2.le, show (-α) * -(1 / α) = 1 by field_simp [hα.ne'],
        Real.rpow_one]
    rw [← h₁, ← h₂, hEq]
  have hderiv : ∀ y ∈ s ∩ Set.Ioi (0 : ℝ),
      HasDerivWithinAt ψ (-α * y ^ (-α - 1)) (s ∩ Set.Ioi (0 : ℝ)) y :=
    fun y hy ↦ (Real.hasDerivAt_rpow_const (p := -α) (Or.inl hy.2.ne')).hasDerivWithinAt
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ioi)
    hderiv hinj 1
  simp only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ, mul_one] at hjac
  rw [← himg, hjac, ← lintegral_indicator (hs.inter measurableSet_Ioi),
    ← lintegral_indicator hs]
  refine lintegral_congr fun y ↦ ?_
  by_cases hys : y ∈ s <;> by_cases hy0 : 0 < y
  · simp only [Set.mem_inter_iff, Set.mem_Ioi, hys, hy0, and_self, Set.indicator_of_mem,
      ↓reduceIte, neg_mul, abs_neg,
      abs_of_pos (mul_pos hα (Real.rpow_pos_of_pos hy0 _)),
      show -α - 1 = -(1 + α) by ring]
  · simp [hys, hy0]
  · simp [hys]
  · simp [hys]

/-- LePage Poisson mapping theorem: if `N` is a unit-rate homogeneous Poisson random measure on
`(0, ∞)`, then its power-law pushforward `ω ↦ (N ω).map (fun t ↦ t ^ (-(1 / α)))` is a Poisson
random measure with intensity `paretoTailIntensity α`. -/
theorem isPoissonRandomMeasure_map_rpow_neg_inv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ} {α : ℝ} (hα : 0 < α)
    (hN : IsPoissonRandomMeasure P N (volume.restrict (Set.Ioi (0 : ℝ)))) :
    IsPoissonRandomMeasure P (fun ω ↦ (N ω).map (fun t : ℝ ↦ t ^ (-(1 / α))))
      (paretoTailIntensity α) :=
  map_rpow_neg_inv_volume_Ioi_eq_paretoTailIntensity hα ▸ hN.map (measurable_id.pow_const _)

private lemma measurable_paretoTailDensity_ennreal (α : ℝ) :
    Measurable (fun y : ℝ ↦ ENNReal.ofReal (if 0 < y then α * y ^ (-(1 + α)) else 0)) :=
  (Measurable.ite measurableSet_Ioi ((measurable_id.pow_const _).const_mul α)
    measurable_const).ennreal_ofReal

/-- Intensity integrability of the Poisson cavity kernel: for `0 < α < 1`, `0 ≤ x`, and
measurable `g` bounded on `(0, ∞)`, `y ↦ g y * (1 - exp (-(x * y)))` is integrable against
`paretoTailIntensity α`. -/
theorem integrable_paretoTailIntensity_cavity {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x)
    {g : ℝ → ℂ} (hg : Measurable g) (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (0 : ℝ), ‖g y‖ ≤ C) :
    Integrable (fun y : ℝ ↦ g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ))
      (paretoTailIntensity α) := by
  rw [paretoTailIntensity_def,
    integrable_withDensity_iff_integrable_smul' (measurable_paretoTailDensity_ennreal α)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hind : (fun y : ℝ ↦
      (ENNReal.ofReal (if 0 < y then α * y ^ (-(1 + α)) else 0)).toReal •
        (g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ))) =
      (Set.Ioi (0 : ℝ)).indicator (fun y ↦
        g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) * (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)) := by
    ext y
    by_cases hy : 0 < y
    · have hdens0 : 0 ≤ α * y ^ (-(1 + α)) := mul_nonneg hα0.le (Real.rpow_nonneg hy.le _)
      simp only [Set.mem_Ioi, hy, ↓reduceIte, ENNReal.toReal_ofReal hdens0, Set.indicator_of_mem,
        Complex.real_smul]
      ring
    · simp [hy]
  rw [hind, integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_cavityOpLimit_integrand hα0 hα1 hx hg hg_bdd

/-- Almost-sure pathwise integrability of `Φ_x(N)`: for any Poisson random measure `N` with
intensity `paretoTailIntensity α` (`0 < α < 1`), `0 ≤ x`, and measurable `g` bounded on `(0, ∞)`,
`y ↦ g y * (1 - exp (-(x * y)))` is almost surely `N ω`-integrable. -/
theorem ae_integrable_poisson_cavity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ} {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x)
    (hN : IsPoissonRandomMeasure P N (paretoTailIntensity α))
    {g : ℝ → ℂ} (hg : Measurable g) (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (0 : ℝ), ‖g y‖ ≤ C) :
    ∀ᵐ ω ∂P, Integrable (fun y : ℝ ↦ g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ)) (N ω) := by
  let F : ℝ → ℂ := fun y ↦ g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ)
  have hF_meas : Measurable F :=
    hg.mul (Complex.measurable_ofReal.comp
      (measurable_const.sub (((measurable_const.mul measurable_id).neg).exp)))
  have hF_int := integrable_paretoTailIntensity_cavity hα0 hα1 hx hg hg_bdd
  filter_upwards [hN.ae_integrable hF_meas.norm hF_int.norm] with ω hω
  exact (integrable_norm_iff hF_meas.aestronglyMeasurable).mp hω

private lemma complex_campbell_bochner {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ} {Λ : Measure ℝ}
    (hN : IsPoissonRandomMeasure P N Λ) {F : ℝ → ℂ} (hF_meas : Measurable F)
    (hF_int : Integrable F Λ) :
    Integrable (fun ω ↦ ∫ y, F y ∂N ω) P ∧ ∫ ω, (∫ y, F y ∂N ω) ∂P = ∫ y, F y ∂Λ := by
  have hre_meas : Measurable fun y ↦ (F y).re := Complex.measurable_re.comp hF_meas
  have him_meas : Measurable fun y ↦ (F y).im := Complex.measurable_im.comp hF_meas
  have hre_int : Integrable (fun y ↦ (F y).re) Λ := Complex.reCLM.integrable_comp hF_int
  have him_int : Integrable (fun y ↦ (F y).im) Λ := Complex.imCLM.integrable_comp hF_int
  have hae_F : ∀ᵐ ω ∂P, Integrable F (N ω) := by
    filter_upwards [hN.ae_integrable hF_meas.norm hF_int.norm] with ω hω
    exact (integrable_norm_iff hF_meas.aestronglyMeasurable).mp hω
  have hae_decomp : (fun ω ↦ ∫ y, F y ∂N ω) =ᵐ[P]
      fun ω ↦ ((∫ y, (F y).re ∂N ω : ℝ) : ℂ) + ((∫ y, (F y).im ∂N ω : ℝ) : ℂ) * Complex.I := by
    filter_upwards [hae_F] with ω hω
    have hre_comm : (∫ y, F y ∂N ω).re = ∫ y, (F y).re ∂N ω :=
      (Complex.reCLM.integral_comp_comm hω).symm
    have him_comm : (∫ y, F y ∂N ω).im = ∫ y, (F y).im ∂N ω :=
      (Complex.imCLM.integral_comp_comm hω).symm
    rw [← hre_comm, ← him_comm, Complex.re_add_im]
  have hP_re := hN.integrable_integral hre_meas hre_int
  have hP_im := hN.integrable_integral him_meas him_int
  have hP_comb : Integrable
      (fun ω ↦ ((∫ y, (F y).re ∂N ω : ℝ) : ℂ) + ((∫ y, (F y).im ∂N ω : ℝ) : ℂ) * Complex.I) P :=
    (Complex.ofRealCLM.integrable_comp hP_re).add
      ((Complex.ofRealCLM.integrable_comp hP_im).mul_const Complex.I)
  refine ⟨hP_comb.congr hae_decomp.symm, ?_⟩
  have hcomm_re : ∫ ω, ((∫ y, (F y).re ∂N ω : ℝ) : ℂ) ∂P =
      ((∫ ω, (∫ y, (F y).re ∂N ω) ∂P : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hP_re
  have hcomm_im : ∫ ω, ((∫ y, (F y).im ∂N ω : ℝ) : ℂ) ∂P =
      ((∫ ω, (∫ y, (F y).im ∂N ω) ∂P : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hP_im
  have hint_split : ∫ ω, ((∫ y, (F y).re ∂N ω : ℝ) : ℂ) +
      ((∫ y, (F y).im ∂N ω : ℝ) : ℂ) * Complex.I ∂P =
      (∫ ω, ((∫ y, (F y).re ∂N ω : ℝ) : ℂ) ∂P) +
        (∫ ω, ((∫ y, (F y).im ∂N ω : ℝ) : ℂ) ∂P) * Complex.I :=
    (integral_add (Complex.ofRealCLM.integrable_comp hP_re)
      ((Complex.ofRealCLM.integrable_comp hP_im).mul_const Complex.I)).trans
        (congrArg _ (integral_mul_const Complex.I _))
  have hΛ_re : ∫ y, (F y).re ∂Λ = (∫ y, F y ∂Λ).re := Complex.reCLM.integral_comp_comm hF_int
  have hΛ_im : ∫ y, (F y).im ∂Λ = (∫ y, F y ∂Λ).im := Complex.imCLM.integral_comp_comm hF_int
  rw [integral_congr_ae hae_decomp, hint_split, hcomm_re, hcomm_im,
    hN.integral_integral_eq hre_meas hre_int, hN.integral_integral_eq him_meas him_int,
    hΛ_re, hΛ_im, Complex.re_add_im]

/-- `P`-integrability of the Poisson linear functional `ω ↦ poissonCavityFunctional g x (N ω)`. -/
theorem integrable_poissonCavityFunctional {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ} {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x)
    (hN : IsPoissonRandomMeasure P N (paretoTailIntensity α))
    {g : ℝ → ℂ} (hg : Measurable g) (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (0 : ℝ), ‖g y‖ ≤ C) :
    Integrable (fun ω ↦ poissonCavityFunctional g x (N ω)) P := by
  have hF_meas : Measurable (fun y : ℝ ↦ g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ)) :=
    hg.mul (Complex.measurable_ofReal.comp
      (measurable_const.sub (((measurable_const.mul measurable_id).neg).exp)))
  exact (complex_campbell_bochner hN hF_meas
    (integrable_paretoTailIntensity_cavity hα0 hα1 hx hg hg_bdd)).1

/-- Campbell's formula for the Poisson point process linear functional `Φ_x(N)`:
for any Poisson random measure `N` with intensity `paretoTailIntensity α` (`0 < α < 1`), `0 ≤ x`,
and measurable `g : ℝ → ℂ` bounded on `(0, ∞)`,
`𝔼[∫ g(y)(1 - e^{-x y}) dN(y)] = ∫_{0}^{∞} g(y)(1 - e^{-x y}) α y^{-(1 + α)} dy`. -/
theorem integral_poisson_cavity_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ} {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x)
    (hN : IsPoissonRandomMeasure P N (paretoTailIntensity α))
    {g : ℝ → ℂ} (hg : Measurable g) (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (0 : ℝ), ‖g y‖ ≤ C) :
    ∫ ω, (∫ y, g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) ∂(N ω)) ∂P =
      ∫ y in Set.Ioi (0 : ℝ),
        g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) * (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ) := by
  have hF_meas : Measurable (fun y : ℝ ↦ g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ)) :=
    hg.mul (Complex.measurable_ofReal.comp
      (measurable_const.sub (((measurable_const.mul measurable_id).neg).exp)))
  rw [(complex_campbell_bochner hN hF_meas
    (integrable_paretoTailIntensity_cavity hα0 hα1 hx hg hg_bdd)).2,
    paretoTailIntensity_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_paretoTailDensity_ennreal α)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hind : (fun y : ℝ ↦
      (ENNReal.ofReal (if 0 < y then α * y ^ (-(1 + α)) else 0)).toReal •
        (g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ))) =
      (Set.Ioi (0 : ℝ)).indicator (fun y ↦
        g y * ((1 - Real.exp (-(x * y)) : ℝ) : ℂ) * (((α : ℝ) * y ^ (-(1 + α)) : ℝ) : ℂ)) := by
    ext y
    by_cases hy : 0 < y
    · have hdens0 : 0 ≤ α * y ^ (-(1 + α)) := mul_nonneg hα0.le (Real.rpow_nonneg hy.le _)
      simp only [Set.mem_Ioi, hy, ↓reduceIte, ENNReal.toReal_ofReal hdens0, Set.indicator_of_mem,
        Complex.real_smul]
      ring
    · simp [hy]
  rw [hind, integral_indicator measurableSet_Ioi]

/-- Representation of `cavityOpLimit α z g x` via the Campbell expectation `(-z - 𝔼[Φ_x(N)])⁻¹`
of any Poisson random measure `N` with intensity `paretoTailIntensity α`. -/
theorem cavityOpLimit_eq_inv_neg_sub_expectation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ} {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℂ) (hx : 0 ≤ x)
    (hN : IsPoissonRandomMeasure P N (paretoTailIntensity α))
    {g : ℝ → ℂ} (hg : Measurable g) (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (0 : ℝ), ‖g y‖ ≤ C) :
    cavityOpLimit α z g x = (-z - ∫ ω, poissonCavityFunctional g x (N ω) ∂P)⁻¹ := by
  rw [cavityOpLimit_def, ← integral_poisson_cavity_eq hα0 hα1 hx hN hg hg_bdd]
  rfl

end PoissonCampbellAndLePage

/-! ### 3. Laplace-Functional Convergence of the Rescaled i.i.d. `Pareto(1, α)` Point Process -/

section ParetoPointProcessConvergence

/-- Joint law of `n` independent `Pareto(1, α)` vertex fitnesses on `Fin n → ℝ`. -/
def paretoSampleMeasure (α : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ paretoMeasure 1 α

/-- Definitional formula for `paretoSampleMeasure`. -/
theorem paretoSampleMeasure_def (α : ℝ) (n : ℕ) :
    paretoSampleMeasure α n = Measure.pi fun _ ↦ paretoMeasure 1 α := by
  rfl

/-- Rescaled empirical fitness point process `N_n = ∑_{j = 1}^n δ_{x_j / n^{1 / α}}` on `ℝ`. -/
def rescaledParetoPointProcess (α : ℝ) (n : ℕ) (x : Fin n → ℝ) : Measure ℝ :=
  ∑ j : Fin n, Measure.dirac (x j / (n : ℝ) ^ (1 / α))

/-- Definitional formula for `rescaledParetoPointProcess`. -/
theorem rescaledParetoPointProcess_def (α : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    rescaledParetoPointProcess α n x = ∑ j : Fin n, Measure.dirac (x j / (n : ℝ) ^ (1 / α)) := by
  rfl

private lemma coe_expNeg_ofReal {r : ℝ} (hr : 0 ≤ r) :
    (ENNReal.expNeg (ENNReal.ofReal r) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-r)) := by
  have hcoe : ENNReal.ofReal r = ((Real.toNNReal r : ℝ≥0) : ℝ≥0∞) := rfl
  rw [hcoe, ENNReal.expNeg_coe, Real.coe_toNNReal r hr]
  rfl

private lemma lintegral_finset_sum_measure' {ι : Type*} (S : Finset ι) (ν : ι → Measure ℝ)
    (F : ℝ → ℝ≥0∞) :
    ∫⁻ y, F y ∂(∑ j ∈ S, ν j) = ∑ j ∈ S, ∫⁻ y, F y ∂(ν j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, lintegral_add_measure, ih]

private lemma laplaceFunctional_rescaledPareto_eq_pow {α : ℝ} (hα : 0 < α) (n : ℕ)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (paretoSampleMeasure α n).laplaceFunctional (rescaledParetoPointProcess α n) F =
      (∫⁻ w, (ENNReal.expNeg (F (w / (n : ℝ) ^ (1 / α))) : ℝ≥0∞) ∂paretoMeasure 1 α) ^ n := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) := paretoMeasure_one_isProbabilityMeasure hα
  let s : ℝ := (n : ℝ) ^ (1 / α)
  rw [Measure.laplaceFunctional_def, paretoSampleMeasure_def]
  have hsum : ∀ x : Fin n → ℝ,
      (ENNReal.expNeg (∫⁻ y, F y ∂rescaledParetoPointProcess α n x) : ℝ≥0∞) =
        ∏ j : Fin n, (ENNReal.expNeg (F (x j / s)) : ℝ≥0∞) := fun x ↦ by
    rw [rescaledParetoPointProcess_def, lintegral_finset_sum_measure']
    have hdir : (∑ j : Fin n, ∫⁻ y, F y ∂Measure.dirac (x j / s)) =
        ∑ j : Fin n, F (x j / s) :=
      Finset.sum_congr rfl fun j _ ↦ lintegral_dirac' _ hF
    rw [hdir, ENNReal.expNeg_sum]
    push_cast
    rfl
  simp_rw [hsum]
  have hgm : Measurable fun w : ℝ ↦ (ENNReal.expNeg (F (w / s)) : ℝ≥0∞) :=
    ENNReal.continuous_coe.measurable.comp
      (ENNReal.measurable_expNeg.comp (hF.comp (measurable_id.div_const s)))
  rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin n ↦ paretoMeasure 1 α) (fun _ ↦ hgm),
    Finset.prod_const, Finset.card_fin]

private lemma one_sub_integral_exp_neg_rescaledPareto {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y) :
    1 - (∫ w, Real.exp (-f (w / (n : ℝ) ^ (1 / α))) ∂paretoMeasure 1 α) =
      (n : ℝ)⁻¹ * ∫ y in Set.Ioi (msmScale α n),
        (1 - Real.exp (-f y)) * (α * y ^ (-(1 + α))) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) := paretoMeasure_one_isProbabilityMeasure hα
  let s : ℝ := (n : ℝ) ^ (1 / α)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hscale_eq : s⁻¹ = msmScale α n := by
    rw [msmScale_def, Real.rpow_neg hn_pos.le]
  have hint_exp : Integrable (fun w ↦ Real.exp (-f (w / s))) (paretoMeasure 1 α) := by
    refine Integrable.of_bound
      ((hf_meas.comp (measurable_id.div_const s)).neg.exp).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (hf_nonneg _))
  have hsub : 1 - (∫ w, Real.exp (-f (w / s)) ∂paretoMeasure 1 α) =
      ∫ w, (1 - Real.exp (-f (w / s))) ∂paretoMeasure 1 α := by
    rw [integral_sub (integrable_const 1) hint_exp, integral_const]
    simp
  rw [hsub]
  have hdiv_eq : (fun w : ℝ ↦ 1 - Real.exp (-f (w / s))) =
      fun w ↦ 1 - Real.exp (-f (msmScale α n * w)) := by
    ext w
    rw [div_eq_inv_mul, hscale_eq]
  have hmap := TauCeti.Probability.paretoMeasure_map_const_mul zero_lt_one hα
    (msmScale_pos (α := α) hn)
  rw [mul_one] at hmap
  have hg_meas : Measurable fun y : ℝ ↦ 1 - Real.exp (-f y) :=
    measurable_const.sub hf_meas.neg.exp
  have hint_map := integral_map (μ := paretoMeasure 1 α)
    (measurable_const_mul (msmScale α n)).aemeasurable hg_meas.aestronglyMeasurable
  rw [hdiv_eq, ← hint_map, hmap,
    TauCeti.Probability.integral_paretoMeasure_eq (msmScale_nonneg α n) hα.le]
  have hpow_scale : (msmScale α n) ^ α = (n : ℝ)⁻¹ := by
    rw [msmScale_def, ← Real.rpow_mul hn_pos.le,
      show -(1 / α) * α = (-1 : ℝ) by field_simp [hα.ne'], Real.rpow_neg_one]
  have hind : (fun y : ℝ ↦ ProbabilityTheory.paretoPDFReal (msmScale α n) α y •
        (1 - Real.exp (-f y))) =
      (Set.Ici (msmScale α n)).indicator (fun y ↦
        (n : ℝ)⁻¹ * ((1 - Real.exp (-f y)) * (α * y ^ (-(1 + α))))) := by
    ext y
    by_cases hy : msmScale α n ≤ y
    · simp only [ProbabilityTheory.paretoPDFReal, hy, ↓reduceIte, smul_eq_mul,
        Set.indicator_of_mem (Set.mem_Ici.2 hy), hpow_scale,
        show -(α + 1) = -(1 + α) by ring]
      ring
    · simp [ProbabilityTheory.paretoPDFReal, hy]
  rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul]

private lemma tendsto_one_sub_div_pow_atTop {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (1 - a n / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-L))) := by
  have hu : Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (𝓝 0) :=
    ha.div_atTop tendsto_natCast_atTop_atTop
  have hev_half : ∀ᶠ n : ℕ in atTop, a n / (n : ℝ) < 1 / 2 :=
    hu.eventually (gt_mem_nhds (by norm_num))
  have hlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 - a n / (n : ℝ))) atTop (𝓝 (-L)) := by
    have hden : Tendsto (fun n : ℕ ↦ 1 - a n / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hu
    have hlow : Tendsto (fun n : ℕ ↦ -a n / (1 - a n / (n : ℝ))) atTop (𝓝 (-L)) := by
      simpa [Pi.div_def] using ha.neg.div hden one_ne_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow ha.neg ?_ ?_
    · filter_upwards [hev_half, eventually_ge_atTop (1 : ℕ)] with n hlt hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
      set t : ℝ := a n / (n : ℝ)
      have ht1 : 0 < 1 - t := by linarith
      have hexp : (1 - t)⁻¹ ≤ Real.exp (t / (1 - t)) := by
        have h1 : t / (1 - t) + 1 = (1 - t)⁻¹ := by field_simp [ht1.ne']; ring
        exact h1 ▸ Real.add_one_le_exp (t / (1 - t))
      have hlog_inv : -Real.log (1 - t) ≤ t / (1 - t) := by
        have h2 := Real.log_le_log (inv_pos.2 ht1) hexp
        simpa [Real.log_inv, Real.log_exp] using h2
      have hmul : (n : ℝ) * (t / (1 - t)) = a n / (1 - t) := by
        dsimp only [t]
        field_simp [hn_pos.ne', ht1.ne']
      have h3 : (n : ℝ) * (-Real.log (1 - t)) ≤ a n / (1 - t) :=
        hmul ▸ mul_le_mul_of_nonneg_left hlog_inv hn_pos.le
      linarith [neg_div (1 - t) (a n)]
    · filter_upwards [hev_half, eventually_ge_atTop (1 : ℕ)] with n hlt hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
      set t : ℝ := a n / (n : ℝ)
      have ht1 : 0 < 1 - t := by linarith
      have hexp : 1 - t ≤ Real.exp (-t) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-t)
      have hlog_le : Real.log (1 - t) ≤ -t := by
        simpa [Real.log_exp] using Real.log_le_log ht1 hexp
      have hmul : (n : ℝ) * (-t) = -a n := by
        dsimp only [t]
        field_simp [hn_pos.ne']
      exact (mul_le_mul_of_nonneg_left hlog_le hn_pos.le).trans_eq hmul
  refine (Real.continuous_exp.tendsto (-L) |>.comp hlog).congr' ?_
  filter_upwards [hev_half] with n hlt
  have hpos : 0 < 1 - a n / (n : ℝ) := by linarith
  dsimp only [Function.comp_def]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]

/-- Laplace-functional convergence of the rescaled i.i.d. `Pareto(1, α)` empirical point process
to the Poisson point process with intensity `paretoTailIntensity α`. -/
theorem tendsto_laplaceFunctional_rescaledParetoPointProcess {α : ℝ} (hα : 0 < α)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_int : Integrable (fun y ↦ 1 - Real.exp (-f y)) (paretoTailIntensity α)) :
    Tendsto
      (fun n : ℕ ↦ (paretoSampleMeasure α n).laplaceFunctional
        (rescaledParetoPointProcess α n) (fun y ↦ ENNReal.ofReal (f y)))
      atTop
      (𝓝 ((paretoTailIntensity α).poissonLaw.laplaceFunctional id
        (fun y ↦ ENNReal.ofReal (f y)))) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) := paretoMeasure_one_isProbabilityMeasure hα
  let g : ℝ → ℝ := fun y ↦ (1 - Real.exp (-f y)) * (α * y ^ (-(1 + α)))
  have h1sub_nn : ∀ y, 0 ≤ 1 - Real.exp (-f y) :=
    fun y ↦ sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (hf_nonneg y)))
  have hg_intOn : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    have hwd := hf_int
    rw [paretoTailIntensity_def,
      integrable_withDensity_iff_integrable_smul' (measurable_paretoTailDensity_ennreal α)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hwd
    have hind : (fun y : ℝ ↦
        (ENNReal.ofReal (if 0 < y then α * y ^ (-(1 + α)) else 0)).toReal •
          (1 - Real.exp (-f y))) = (Set.Ioi (0 : ℝ)).indicator g := by
      ext y
      by_cases hy : 0 < y
      · have hdens0 : 0 ≤ α * y ^ (-(1 + α)) := mul_nonneg hα.le (Real.rpow_nonneg hy.le _)
        simp only [Set.mem_Ioi, hy, ↓reduceIte, ENNReal.toReal_ofReal hdens0,
          Set.indicator_of_mem, smul_eq_mul, g]
        ring
      · simp [hy]
    rwa [hind, integrable_indicator_iff measurableSet_Ioi] at hwd
  let I : ℝ := ∫ y in Set.Ioi (0 : ℝ), g y
  have hI_eq : ∫ y, (1 - Real.exp (-f y)) ∂paretoTailIntensity α = I := by
    rw [paretoTailIntensity_def,
      integral_withDensity_eq_integral_toReal_smul (measurable_paretoTailDensity_ennreal α)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hind : (fun y : ℝ ↦
        (ENNReal.ofReal (if 0 < y then α * y ^ (-(1 + α)) else 0)).toReal •
          (1 - Real.exp (-f y))) = (Set.Ioi (0 : ℝ)).indicator g := by
      ext y
      by_cases hy : 0 < y
      · have hdens0 : 0 ≤ α * y ^ (-(1 + α)) := mul_nonneg hα.le (Real.rpow_nonneg hy.le _)
        simp only [Set.mem_Ioi, hy, ↓reduceIte, ENNReal.toReal_ofReal hdens0,
          Set.indicator_of_mem, smul_eq_mul, g]
        ring
      · simp [hy]
    rw [hind, integral_indicator measurableSet_Ioi]
  let In : ℕ → ℝ := fun n ↦ ∫ y in Set.Ioi (msmScale α n), g y
  have hg_meas : Measurable g :=
    (measurable_const.sub hf_meas.neg.exp).mul ((measurable_id.pow_const _).const_mul α)
  have hIn_tendsto : Tendsto In atTop (𝓝 I) := by
    have hFn : In = fun n ↦ ∫ y, (Set.Ioi (msmScale α n)).indicator g y :=
      funext fun _ ↦ (integral_indicator measurableSet_Ioi).symm
    have hF0 : I = ∫ y, (Set.Ioi (0 : ℝ)).indicator g y :=
      (integral_indicator measurableSet_Ioi).symm
    rw [hFn, hF0]
    refine tendsto_integral_of_dominated_convergence ((Set.Ioi (0 : ℝ)).indicator g)
      (fun n ↦ (hg_meas.indicator measurableSet_Ioi).aestronglyMeasurable)
      ((integrable_indicator_iff measurableSet_Ioi).2 hg_intOn) ?_ ?_
    · intro n
      refine Filter.Eventually.of_forall fun y ↦ ?_
      by_cases hy : msmScale α n < y
      · have hy0 : 0 < y := lt_of_le_of_lt (msmScale_nonneg α n) hy
        have hgy_nn : 0 ≤ g y :=
          mul_nonneg (h1sub_nn y) (mul_nonneg hα.le (Real.rpow_nonneg hy0.le _))
        rw [Set.indicator_of_mem (Set.mem_Ioi.2 hy), Set.indicator_of_mem (Set.mem_Ioi.2 hy0),
          Real.norm_of_nonneg hgy_nn]
      · rw [Set.indicator_of_notMem (fun hm : y ∈ Set.Ioi _ ↦ hy hm), norm_zero]
        by_cases hy0 : 0 < y
        · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hy0)]
          exact mul_nonneg (h1sub_nn y) (mul_nonneg hα.le (Real.rpow_nonneg hy0.le _))
        · rw [Set.indicator_of_notMem (fun hm : y ∈ Set.Ioi _ ↦ hy0 hm)]
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      by_cases hy0 : 0 < y
      · refine tendsto_const_nhds.congr' ?_
        have hev : ∀ᶠ n in atTop, msmScale α n ∈ Set.Ioo 0 y :=
          (tendsto_msmScale_atTop hα).eventually (Ioo_mem_nhdsGT hy0)
        filter_upwards [hev] with n hn
        rw [Set.indicator_of_mem (Set.mem_Ioi.2 hy0), Set.indicator_of_mem (Set.mem_Ioi.2 hn.2)]
      · rw [Set.indicator_of_notMem (fun hm : y ∈ Set.Ioi _ ↦ hy0 hm)]
        refine tendsto_const_nhds.congr fun n ↦ ?_
        have hnot : y ∉ Set.Ioi (msmScale α n) :=
          fun hm ↦ hy0 (lt_of_le_of_lt (msmScale_nonneg α n) hm)
        rw [Set.indicator_of_notMem hnot]
  have hpow_real := tendsto_one_sub_div_pow_atTop hIn_tendsto
  have hpow_ennreal := ENNReal.continuous_ofReal.tendsto (Real.exp (-I)) |>.comp hpow_real
  have hRHS : (paretoTailIntensity α).poissonLaw.laplaceFunctional id
      (fun y ↦ ENNReal.ofReal (f y)) = ENNReal.ofReal (Real.exp (-I)) := by
    rw [Measure.laplaceFunctional_poissonLaw _ hf_meas.ennreal_ofReal]
    have hterm : (fun y ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal (f y)) : ℝ≥0∞)) =
        fun y ↦ ENNReal.ofReal (1 - Real.exp (-f y)) := by
      ext y
      rw [coe_expNeg_ofReal (hf_nonneg y), ← ENNReal.ofReal_one,
        ENNReal.ofReal_sub 1 (Real.exp_pos _).le]
    have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun y hy0 ↦
      mul_nonneg (h1sub_nn y) (mul_nonneg hα.le (Real.rpow_nonneg hy0.le _))
    rw [hterm, ← ofReal_integral_eq_lintegral_ofReal hf_int
      (Filter.Eventually.of_forall h1sub_nn), hI_eq, coe_expNeg_ofReal hI_nn]
  rw [hRHS]
  have hu : Tendsto (fun n : ℕ ↦ In n / (n : ℝ)) atTop (𝓝 0) :=
    hIn_tendsto.div_atTop tendsto_natCast_atTop_atTop
  refine hpow_ennreal.congr' ?_
  filter_upwards [hu.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop (1 : ℕ)] with n hlt hn1
  dsimp only [Function.comp_def]
  rw [laplaceFunctional_rescaledPareto_eq_pow hα n hf_meas.ennreal_ofReal]
  let s : ℝ := (n : ℝ) ^ (1 / α)
  have hint_exp : Integrable (fun w ↦ Real.exp (-f (w / s))) (paretoMeasure 1 α) := by
    refine Integrable.of_bound
      ((hf_meas.comp (measurable_id.div_const s)).neg.exp).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (hf_nonneg _))
  have hlin : (∫⁻ w, (ENNReal.expNeg (ENNReal.ofReal (f (w / s))) : ℝ≥0∞) ∂paretoMeasure 1 α) =
      ENNReal.ofReal (1 - In n / (n : ℝ)) := by
    have hpt : (fun w ↦ (ENNReal.expNeg (ENNReal.ofReal (f (w / s))) : ℝ≥0∞)) =
        fun w ↦ ENNReal.ofReal (Real.exp (-f (w / s))) :=
      funext fun w ↦ coe_expNeg_ofReal (hf_nonneg _)
    have hval : ∫ w, Real.exp (-f (w / s)) ∂paretoMeasure 1 α = 1 - In n / (n : ℝ) := by
      have h1 := one_sub_integral_exp_neg_rescaledPareto hα hn1 hf_meas hf_nonneg
      dsimp only [In, g] at *
      linarith [div_eq_inv_mul (In n) (n : ℝ)]
    rw [hpt, ← ofReal_integral_eq_lintegral_ofReal hint_exp
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), hval]
  rw [hlin, ← ENNReal.ofReal_pow (by linarith)]

/-- Specialization of `tendsto_laplaceFunctional_rescaledParetoPointProcess` to the scaled MSM
link kernel `y ↦ θ * (1 - exp(-(x * y)))` for `0 < α < 1`, `0 ≤ θ`, and `0 ≤ x`. -/
theorem tendsto_laplaceFunctional_rescaledPareto_msmKernel {α θ x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 ≤ θ) (hx : 0 ≤ x) :
    Tendsto
      (fun n : ℕ ↦ (paretoSampleMeasure α n).laplaceFunctional
        (rescaledParetoPointProcess α n)
        (fun y ↦ ENNReal.ofReal (θ * (1 - Real.exp (-(x * y))))))
      atTop
      (𝓝 ((paretoTailIntensity α).poissonLaw.laplaceFunctional id
        (fun y ↦ ENNReal.ofReal (θ * (1 - Real.exp (-(x * y))))))) := by
  let f : ℝ → ℝ := fun y ↦ max (θ * (1 - Real.exp (-(x * y)))) 0
  have hofReal : (fun y ↦ ENNReal.ofReal (θ * (1 - Real.exp (-(x * y))))) =
      fun y ↦ ENNReal.ofReal (f y) := by
    ext y
    by_cases h : 0 ≤ θ * (1 - Real.exp (-(x * y)))
    · simp [f, max_eq_left h]
    · have hle : θ * (1 - Real.exp (-(x * y))) ≤ 0 := le_of_not_ge h
      simp [f, max_eq_right hle, ENNReal.ofReal_eq_zero.2 hle]
  rw [hofReal]
  have hf_meas : Measurable f :=
    ((measurable_const.sub (((measurable_const.mul measurable_id).neg).exp)).const_mul θ).max
      measurable_const
  refine tendsto_laplaceFunctional_rescaledParetoPointProcess hα0 hf_meas
    (fun y ↦ le_max_right _ _) ?_
  rw [paretoTailIntensity_def,
    integrable_withDensity_iff_integrable_smul' (measurable_paretoTailDensity_ennreal α)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hmeas_smul : Measurable (fun y : ℝ ↦
      (ENNReal.ofReal (if 0 < y then α * y ^ (-(1 + α)) else 0)).toReal •
        (1 - Real.exp (-f y))) :=
    (measurable_paretoTailDensity_ennreal α).ennreal_toReal.smul
      (measurable_const.sub hf_meas.neg.exp)
  refine ((integrable_indicator_iff measurableSet_Ioi).2
    ((integrableOn_msmLimitKernel hα0 hα1 hx).const_mul θ)).mono'
      hmeas_smul.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun y ↦ ?_
  by_cases hy : 0 < y
  · have hdens0 : 0 ≤ α * y ^ (-(1 + α)) := mul_nonneg hα0.le (Real.rpow_nonneg hy.le _)
    have hk0 : 0 ≤ 1 - Real.exp (-(x * y)) :=
      sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith))
    have hfy : f y = θ * (1 - Real.exp (-(x * y))) := max_eq_left (mul_nonneg hθ hk0)
    have h1sub_nn : 0 ≤ 1 - Real.exp (-f y) :=
      sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (le_max_right _ _)))
    have h1sub_le : 1 - Real.exp (-f y) ≤ f y := by
      have hexp := Real.add_one_le_exp (-f y)
      linarith
    simp only [Set.mem_Ioi, hy, ↓reduceIte, ENNReal.toReal_ofReal hdens0, smul_eq_mul,
      Set.indicator_of_mem, Real.norm_of_nonneg (mul_nonneg hdens0 h1sub_nn)]
    calc (α * y ^ (-(1 + α))) * (1 - Real.exp (-f y))
        ≤ (α * y ^ (-(1 + α))) * f y := mul_le_mul_of_nonneg_left h1sub_le hdens0
      _ = θ * ((1 - Real.exp (-(x * y))) * (α * y ^ (-(1 + α)))) := by rw [hfy]; ring
  · simp [hy]

end ParetoPointProcessConvergence

/-! ### 4. Sokhotski–Plemelj Stieltjes Inversion and `-π⁻¹` Sign Counterexample -/

section StieltjesInversion

/-- Sokhotski–Plemelj interval Stieltjes inversion for the empirical spectral measure of `A / √n`:
for any nonempty symmetric real matrix `A` and interval endpoints `a < b`,
`π⁻¹ ∫_a^b Im S_n(E + i ε) dE → μ(a, b) + (μ{a} + μ{b}) / 2` as `ε → 0⁺`. -/
theorem tendsto_stieltjesTransform_inversion_interval {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {a b : ℝ} (hab : a < b) :
    Tendsto
      (fun ε : ℝ ↦ Real.pi⁻¹ *
        ∫ E in a..b, (stieltjesTransform A ((E : ℂ) + (ε : ℂ) * Complex.I)).im)
      (𝓝[>] 0)
      (𝓝 (((((Real.sqrt n)⁻¹ • A).spectralMeasure
            (isHermitian_real_scaledMatrix hA) : Measure ℝ)).real (Set.Ioo a b) +
          (((((Real.sqrt n)⁻¹ • A).spectralMeasure
            (isHermitian_real_scaledMatrix hA) : Measure ℝ)).real {a} +
           ((((Real.sqrt n)⁻¹ • A).spectralMeasure
            (isHermitian_real_scaledMatrix hA) : Measure ℝ)).real {b}) / 2)) := by
  let μ : Measure ℝ :=
    (((Real.sqrt n)⁻¹ • A).spectralMeasure (isHermitian_real_scaledMatrix hA) : Measure ℝ)
  have hinv := MeasureTheory.tendsto_intervalIntegral_im_resolventTransform (μ := μ) hab
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  congr 1
  refine intervalIntegral.integral_congr fun E _ ↦ ?_
  have him : (((E : ℂ) + (ε : ℂ) * Complex.I)).im ≠ 0 := by
    simp [hε.ne']
  rw [stieltjesTransform_eq_resolventTransform hA him, spectralMeasure_scaledMatrix_eq_real hA]

/-- Genuine Multi-Scale Model counterexample refuting the `-π⁻¹` sign in Sokhotski–Plemelj
Stieltjes inversion: for `n = 2`, Pareto exponent `α = 1 / 2 ∈ (0, 1)`, quantile fitnesses
`x_j = detParetoWeight (1 / 2) 2 (j + 1) ≥ 1`, and the positive-probability 1-edge complete graph
`G = ⊤ : SimpleGraph (Fin 2)`, the empirical spectral measure of `(√2)⁻¹ • msmAdjMatrix G` assigns
mass `+1` to `(-1, 1)`, whereas `-π⁻¹ ∫_{-1}^1 Im S_2(E + i ε) dE` is strictly negative for all
`ε > 0` and converges to `-1` as `ε → 0⁺`. -/
theorem counterexample_stieltjes_inversion_minus_sign :
    let α : ℝ := 1 / 2
    let ε₂ : ℝ := msmScale α 2
    let x : Fin 2 → ℝ := fun j ↦ detParetoWeight α 2 (j.1 + 1)
    let G : SimpleGraph (Fin 2) := ⊤
    G.Adj 0 1 ∧
      (∀ j, 1 ≤ x j) ∧
      0 < msmGraphMeasure ε₂ (msmScale_nonneg α 2) x
        (fun j ↦ detParetoWeight_nonneg α 2 (j.1 + 1)) {G} ∧
      ((((Real.sqrt (2 : ℕ))⁻¹ • msmAdjMatrix G).spectralMeasure
        (isHermitian_real_scaledMatrix (isSymm_msmAdjMatrix G)) : Measure ℝ)).real
          (Set.Ioo (-1 : ℝ) 1) = 1 ∧
      (∀ ε : ℝ, 0 < ε →
        -Real.pi⁻¹ * ∫ E in (-1 : ℝ)..1,
          (stieltjesTransform (msmAdjMatrix G) ((E : ℂ) + (ε : ℂ) * Complex.I)).im < 0) ∧
      Tendsto
        (fun ε : ℝ ↦ -Real.pi⁻¹ * ∫ E in (-1 : ℝ)..1,
          (stieltjesTransform (msmAdjMatrix G) ((E : ℂ) + (ε : ℂ) * Complex.I)).im)
        (𝓝[>] 0) (𝓝 (-1)) := by
  dsimp only
  let α : ℝ := 1 / 2
  let ε₂ : ℝ := msmScale α 2
  let x : Fin 2 → ℝ := fun j ↦ detParetoWeight α 2 (j.1 + 1)
  let G : SimpleGraph (Fin 2) := ⊤
  have hadj : G.Adj 0 1 := by decide
  have hx1 : ∀ j : Fin 2, 1 ≤ x j := fun j ↦ by
    fin_cases j <;> exact one_le_detParetoWeight (by norm_num) (by decide) (by decide)
  have hG_prob : 0 < msmGraphMeasure ε₂ (msmScale_nonneg α 2) x
      (fun j ↦ detParetoWeight_nonneg α 2 (j.1 + 1)) {G} := by
    have hset : ({G} : Set (SimpleGraph (Fin 2))) =
        {H : SimpleGraph (Fin 2) |
          (∀ e ∈ ({s(0, 1)} : Finset (Sym2 (Fin 2))), e ∈ H.edgeSet) ∧
            (∀ e ∈ (∅ : Finset (Sym2 (Fin 2))), e ∉ H.edgeSet)} := by
      ext H
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq,
        SimpleGraph.mem_edgeSet, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, G]
      refine ⟨fun h ↦ by subst h; decide, fun h01 ↦ ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h01, H.adj_comm]
    rw [hset, msmGraphMeasure_def, SimpleGraph.inhomogeneousRandomMeasure_cylinder
      (msmEdgeProb ε₂ (msmScale_nonneg α 2) x (fun j ↦ detParetoWeight_nonneg α 2 (j.1 + 1)))
      (A := {s(0, 1)}) (B := ∅) (fun _ h ↦ by rw [Finset.mem_singleton.1 h]; decide)
      (fun _ h ↦ (Finset.notMem_empty _ h).elim) (Finset.disjoint_empty_right _)]
    simp only [Finset.prod_singleton, Finset.prod_empty, mul_one, coe_msmEdgeProb_mk,
      ENNReal.ofReal_pos]
    rw [msmExpectedMatrix_apply_of_ne ε₂ x (by decide : (0 : Fin 2) ≠ 1)]
    have hε_pos : 0 < ε₂ := msmScale_pos (by decide)
    have hx0 : 0 < x 0 := lt_of_lt_of_le one_pos (hx1 0)
    have hx1_pos : 0 < x 1 := lt_of_lt_of_le one_pos (hx1 1)
    exact msmLinkProb_pos (mul_pos (mul_pos hε_pos hx0) hx1_pos)
  let M : Matrix (Fin 2) (Fin 2) ℝ := (Real.sqrt (2 : ℕ))⁻¹ • msmAdjMatrix G
  let hM : M.IsHermitian := isHermitian_real_scaledMatrix (isSymm_msmAdjMatrix G)
  let μ : Measure ℝ := (M.spectralMeasure hM : Measure ℝ)
  have htr1 : M.trace = 0 := by
    simp [M, Matrix.trace_fin_two, G]
  have htr2 : (M ^ 2).trace = 1 := by
    rw [sq, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, M, Matrix.smul_apply, smul_eq_mul,
      msmAdjMatrix_apply, G, SimpleGraph.top_adj, ne_eq, Fin.isValue]
    norm_num
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    norm_num
  have hm1 : hM.eigenvalues 0 + hM.eigenvalues 1 = 0 := by
    have ha := Matrix.integral_spectralMeasure M hM (fun t : ℝ ↦ t ^ 1)
    have hb := Matrix.integral_pow_spectralMeasure M hM 1
    rw [ha] at hb
    simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, Fin.sum_univ_two, pow_one, htr1,
      RCLike.re_to_real, mul_zero] at hb
    linarith
  have hm2 : (hM.eigenvalues 0) ^ 2 + (hM.eigenvalues 1) ^ 2 = 1 := by
    have ha := Matrix.integral_spectralMeasure M hM (fun t : ℝ ↦ t ^ 2)
    have hb := Matrix.integral_pow_spectralMeasure M hM 2
    rw [ha] at hb
    simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, Fin.sum_univ_two, htr2,
      RCLike.re_to_real, mul_one] at hb
    linarith
  have heig_sq : ∀ i : Fin 2, (hM.eigenvalues i) ^ 2 = 1 / 2 := by
    have hneg : hM.eigenvalues 1 = -hM.eigenvalues 0 := by linarith
    have h0 : (hM.eigenvalues 0) ^ 2 = 1 / 2 := by rw [hneg] at hm2; linarith
    have h1 : (hM.eigenvalues 1) ^ 2 = 1 / 2 := by rw [hneg]; linarith
    intro i
    fin_cases i <;> assumption
  have heig : ∀ i : Fin 2, hM.eigenvalues i ∈ Set.Ioo (-1 : ℝ) 1 := fun i ↦ by
    have hlt : |hM.eigenvalues i| < 1 :=
      (sq_lt_one_iff_abs_lt_one (hM.eigenvalues i)).1 (by linarith [heig_sq i])
    exact abs_lt.1 hlt
  have hμ_Ioo_real : μ.real (Set.Ioo (-1 : ℝ) 1) = 1 := by
    have hμ_Ioo : μ (Set.Ioo (-1 : ℝ) 1) = 1 := by
      rw [Matrix.spectralMeasure_apply M hM measurableSet_Ioo]
      simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two,
        Set.indicator_of_mem (heig 0), Set.indicator_of_mem (heig 1), Pi.one_apply]
      have h11 : (1 : ℝ≥0∞) + 1 = (2 : ℝ≥0∞) := one_add_one_eq_two
      rw [h11]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    simp [measureReal_def, hμ_Ioo]
  have hμ_end : ∀ c : ℝ, c ∉ Set.Ioo (-1 : ℝ) 1 → μ.real {c} = 0 := fun c hc ↦ by
    have hc0 : μ {c} = 0 := by
      rw [Matrix.spectralMeasure_apply M hM (measurableSet_singleton c)]
      have hne : ∀ i : Fin 2, hM.eigenvalues i ∉ ({c} : Set ℝ) := fun i hi ↦
        hc (Set.mem_singleton_iff.1 hi ▸ heig i)
      rw [Fin.sum_univ_two, Set.indicator_of_notMem (hne 0), Set.indicator_of_notMem (hne 1)]
      simp
    simp [measureReal_def, hc0]
  have hneg_for_pos : ∀ ε : ℝ, 0 < ε →
      -Real.pi⁻¹ * ∫ E in (-1 : ℝ)..1,
        (stieltjesTransform (msmAdjMatrix G) ((E : ℂ) + (ε : ℂ) * Complex.I)).im < 0 := by
    intro ε hε
    have hcongr : (∫ E in (-1 : ℝ)..1,
          (stieltjesTransform (msmAdjMatrix G) ((E : ℂ) + (ε : ℂ) * Complex.I)).im) =
        ∫ E in (-1 : ℝ)..1, (resolventTransform μ ((E : ℂ) + (ε : ℂ) * Complex.I)).im := by
      refine intervalIntegral.integral_congr fun E _ ↦ ?_
      have him : (((E : ℂ) + (ε : ℂ) * Complex.I)).im ≠ 0 := by simp [hε.ne']
      rw [stieltjesTransform_eq_resolventTransform (isSymm_msmAdjMatrix G) him,
        spectralMeasure_scaledMatrix_eq_real (isSymm_msmAdjMatrix G)]
    rw [hcongr, MeasureTheory.intervalIntegral_im_resolventTransform (-1) 1 ε,
      Matrix.integral_spectralMeasure M hM]
    simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.2 Real.pi_pos))
      (mul_pos (by norm_num) (Finset.sum_pos (fun i _ ↦ sub_pos.2
        (Real.arctan_strictMono (div_lt_div_of_pos_right (by linarith) hε))) Finset.univ_nonempty))
  have hlim_pos := tendsto_stieltjesTransform_inversion_interval (isSymm_msmAdjMatrix G)
    (a := -1) (b := 1) (by norm_num)
  have hlim_val : μ.real (Set.Ioo (-1 : ℝ) 1) + (μ.real {-1} + μ.real {1}) / 2 = 1 := by
    rw [hμ_Ioo_real, hμ_end (-1) (by simp), hμ_end 1 (by simp)]
    norm_num
  dsimp only [μ, M, hM] at hlim_val
  rw [hlim_val] at hlim_pos
  exact ⟨hadj, hx1, hG_prob, hμ_Ioo_real, hneg_for_pos, by simpa only [neg_mul] using hlim_pos.neg⟩

end StieltjesInversion

end Papers.arxiv_2509_12407

end
