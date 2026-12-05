module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giuseppe Toscani,
   "Energy distance and evolution problems: a promising tool for kinetic equations",
   arXiv:2510.09123, https://arxiv.org/abs/2510.09123v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2510_09123.FokkerPlanck1DCalc

import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2510_09123.CramerDistance
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Linear 1D Fokker–Planck Equation and Ornstein–Uhlenbeck Convergence

This module formalizes Section 3.1 (the linear 1D Fokker–Planck equation on `ℝ`) of Auricchio and
Toscani, *"Energy distance and evolution problems: a promising tool for kinetic equations"*
(`arXiv:2510.09123`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_09123.LinearFP1D`,
  `Papers.arxiv_2510_09123.LinearFP1D.hasDerivAt_densityCDF`,
  `Papers.arxiv_2510_09123.LinearFP1D.hasDerivAt_cramerDist`,
  `Papers.arxiv_2510_09123.LinearFP1D.cramerDist_exp_decay`: classical solution structure,
  CDF form, Cramér dissipation identity, and exponential convergence at rate `e^{-t}` for the 1D
  linear Fokker–Planck equation.
* `Papers.arxiv_2510_09123.ouEquilibriumDensity`,
  `Papers.arxiv_2510_09123.ouEquilibriumDensity_stationary`,
  `Papers.arxiv_2510_09123.ouDensitySol`,
  `Papers.arxiv_2510_09123.ouDensitySol_pde`,
  `Papers.arxiv_2510_09123.ouEquilibriumLinearFP1D`,
  `Papers.arxiv_2510_09123.ouSolLinearFP1D`,
  `Papers.arxiv_2510_09123.ouDensitySol_cramerDist_exp_decay`: concrete Ornstein–Uhlenbeck
  solutions and non-degenerate exponential convergence to equilibrium.

## Source correspondence

- `Energy-RM.tex`, Section 3 (`\label{sec:FP}`, lines 367–387):
  - Eq. `(3.1)`–`(3.4)`:
    `LinearFP1D`, `LinearFP1D.hasDerivAt_densityCDF`, `LinearFP1D.hasDerivAt_cramerDist`,
    `LinearFP1D.cramerDist_exp_decay`, `ouEquilibriumLinearFP1D`, `ouSolLinearFP1D`,
    `ouDensitySol_cramerDist_exp_decay`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2510_09123

noncomputable section

/-! ### 1. Linear 1D Fokker–Planck equation -/

/-- A regular classical probability-density solution family `f(t, x)` to the 1D linear
Fokker–Planck equation `∂_t f = ∂_x (σ ∂_x f + x f)` with constant diffusion `σ > 0`, extending
on an open time interval `(-tNeg, ∞)` around `[0, ∞)`. -/
structure LinearFP1D (σ : ℝ) where
  /-- Probability density `f(t, x)`. -/
  f : ℝ → ℝ → ℝ
  /-- Time derivative `∂_t f(t, x)`. -/
  ft : ℝ → ℝ → ℝ
  /-- First spatial derivative `∂_x f(t, x)`. -/
  fx : ℝ → ℝ → ℝ
  /-- Second spatial derivative `∂_{xx} f(t, x)`. -/
  fxx : ℝ → ℝ → ℝ
  /-- Left time extension margin so `[0, ∞) ⊂ (-tNeg, ∞)`. -/
  tNeg : ℝ
  htNeg : 0 < tNeg
  hσ : 0 < σ
  nonneg : ∀ t, -tNeg < t → ∀ x, 0 ≤ f t x
  integrable : ∀ t, -tNeg < t → Integrable (f t)
  mass_one : ∀ t, -tNeg < t → ∫ x, f t x = 1
  hasDerivAt_t : ∀ t, -tNeg < t → ∀ x, HasDerivAt (fun s ↦ f s x) (ft t x) t
  hasDerivAt_x : ∀ t, -tNeg < t → ∀ x, HasDerivAt (f t) (fx t x) x
  hasDerivAt_xx : ∀ t, -tNeg < t → ∀ x, HasDerivAt (fx t) (fxx t x) x
  continuous_fx : ∀ t, -tNeg < t → Continuous (fx t)
  continuous_fxx : ∀ t, -tNeg < t → Continuous (fxx t)
  integrable_ft : ∀ t, -tNeg < t → Integrable (ft t)
  integrable_fx : ∀ t, -tNeg < t → Integrable (fx t)
  integrable_mul_x : ∀ t, -tNeg < t → Integrable (fun x ↦ x * f t x)
  pde : ∀ t, -tNeg < t → ∀ x, ft t x = σ * fxx t x + (f t x + x * fx t x)
  loc_dom_ft : ∀ t₀, -tNeg < t₀ → ∃ ε > 0, ∃ bound : ℝ → ℝ, Integrable bound ∧
    (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (f t) volume) ∧
    (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (ft t) volume) ∧
    (∀ᵐ x, ∀ t ∈ Metric.ball t₀ ε, ‖ft t x‖ ≤ bound x) ∧
    (∀ᵐ x, ∀ t ∈ Metric.ball t₀ ε, HasDerivAt (fun s ↦ f s x) (ft t x) t)
  loc_dom_flux : ∀ t₀ ≥ 0, ∃ ε > 0, ∃ bound : ℝ → ℝ, Integrable bound ∧
    ∀ᵐ x, ∀ t ∈ Metric.ball t₀ ε, ‖σ * fx t x + x * f t x‖ ≤ bound x
  tendsto_flux_zero : ∀ t, -tNeg < t →
    Tendsto (fun x ↦ σ * fx t x + x * f t x) atBot (𝓝 0) ∧
    Tendsto (fun x ↦ σ * fx t x + x * f t x) atTop (𝓝 0)

namespace LinearFP1D

private theorem hasDerivAt_densityCDF_of_gt {σ : ℝ} (sol : LinearFP1D σ) {t : ℝ}
    (ht : -sol.tNeg < t) (x : ℝ) :
    HasDerivAt (fun s ↦ densityCDF (sol.f s) x) (σ * sol.fx t x + x * sol.f t x) t := by
  refine hasDerivAt_densityCDF_of_flux (flux := fun s y ↦ σ * sol.fx s y + y * sol.f s y)
    (sol.integrable t ht) (sol.integrable_ft t ht) ?_ ?_
    (sol.tendsto_flux_zero t ht).1 (sol.loc_dom_ft t ht) x
  · have heq : sol.ft t = fun y ↦ σ * sol.fxx t y + (sol.f t y + y * sol.fx t y) :=
      funext (sol.pde t ht)
    rw [heq]
    exact (continuous_const.mul (sol.continuous_fxx t ht)).add
      ((continuous_of_forall_hasDerivAt (sol.hasDerivAt_x t ht)).add
        (continuous_id'.mul (sol.continuous_fx t ht)))
  · intro y
    rw [sol.pde t ht y]
    have h1 := (sol.hasDerivAt_xx t ht y).const_mul σ
    have h2 := (hasDerivAt_id' y).fun_mul (sol.hasDerivAt_x t ht y)
    exact (h1.fun_add h2).congr_deriv (by ring)

/-- CDF form of the linear 1D Fokker–Planck equation:
`∂_t F(t, x) = σ ∂_x f(t, x) + x f(t, x)`. -/
theorem hasDerivAt_densityCDF {σ : ℝ} (sol : LinearFP1D σ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun s ↦ densityCDF (sol.f s) x) (σ * sol.fx t x + x * sol.f t x) t :=
  sol.hasDerivAt_densityCDF_of_gt (by linarith [sol.htNeg]) x

/-- Spatial derivative of `densityCDF (f t)` is `f t`. -/
theorem hasDerivAt_densityCDF_x {σ : ℝ} (sol : LinearFP1D σ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (densityCDF (sol.f t)) (sol.f t x) x :=
  hasDerivAt_densityCDF_x_of_continuous
    (continuous_of_forall_hasDerivAt (sol.hasDerivAt_x t (by linarith [sol.htNeg])))
    (sol.integrable t (by linarith [sol.htNeg])) x

/-- Cramér dissipation identity for two solutions of the 1D linear Fokker–Planck equation:
`d/dt ∫ (F - G)² = -2σ ∫ (f - g)² - ∫ (F - G)²`. -/
theorem hasDerivAt_cramerDist {σ : ℝ} (sol₁ sol₂ : LinearFP1D σ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ cramerDistDensity1D (sol₁.f s) (sol₂.f s))
      (-2 * σ * (∫ x, (sol₁.f t x - sol₂.f t x) ^ 2) -
        cramerDistDensity1D (sol₁.f t) (sol₂.f t)) t := by
  have ht1 : -sol₁.tNeg < t := by linarith [sol₁.htNeg]
  have ht2 : -sol₂.tNeg < t := by linarith [sol₂.htNeg]
  have hc1 := continuous_of_forall_hasDerivAt (sol₁.hasDerivAt_x t ht1)
  have hc2 := continuous_of_forall_hasDerivAt (sol₂.hasDerivAt_x t ht2)
  have hd := hasDerivAt_cramerDistDensity1D_of_flux
    (flux₁ := fun s x ↦ σ * sol₁.fx s x + x * sol₁.f s x)
    (flux₂ := fun s x ↦ σ * sol₂.fx s x + x * sol₂.f s x)
    sol₁.htNeg sol₂.htNeg ht sol₁.nonneg sol₂.nonneg sol₁.integrable sol₂.integrable
    sol₁.mass_one sol₂.mass_one
    (fun s hs ↦ continuous_of_forall_hasDerivAt (sol₁.hasDerivAt_x s hs))
    (fun s hs ↦ continuous_of_forall_hasDerivAt (sol₂.hasDerivAt_x s hs))
    (sol₁.integrable_mul_x t ht1) (sol₂.integrable_mul_x t ht2)
    ((continuous_const.mul (sol₁.continuous_fx t ht1)).add (continuous_id'.mul hc1))
    ((continuous_const.mul (sol₂.continuous_fx t ht2)).add (continuous_id'.mul hc2))
    (fun s hs ↦ sol₁.hasDerivAt_densityCDF_of_gt hs)
    (fun s hs ↦ sol₂.hasDerivAt_densityCDF_of_gt hs)
    (sol₁.loc_dom_flux t ht) (sol₂.loc_dom_flux t ht)
  have h_int_cdf_fx := integrable_cdf_sub_mul_sub (sol₁.nonneg t ht1) (sol₂.nonneg t ht2)
    (sol₁.integrable t ht1) (sol₂.integrable t ht2) (sol₁.mass_one t ht1) (sol₂.mass_one t ht2)
    hc1 hc2 (sol₁.continuous_fx t ht1) (sol₂.continuous_fx t ht2)
    (sol₁.integrable_fx t ht1) (sol₂.integrable_fx t ht2)
  have h_int_x_cdf_f : Integrable (fun x ↦
      x * (densityCDF (sol₁.f t) x - densityCDF (sol₂.f t) x) * (sol₁.f t x - sol₂.f t x)) :=
    (integrable_cdf_sub_mul_sub (sol₁.nonneg t ht1) (sol₂.nonneg t ht2)
      (sol₁.integrable t ht1) (sol₂.integrable t ht2) (sol₁.mass_one t ht1) (sol₂.mass_one t ht2)
      hc1 hc2 (by fun_prop) (by fun_prop)
      (sol₁.integrable_mul_x t ht1) (sol₂.integrable_mul_x t ht2)).congr (ae_of_all _ fun x ↦ by
        dsimp only; ring)
  have ht1_lim := tendsto_zero_of_integrable_deriv (sol₁.continuous_fx t ht1)
    (sol₁.integrable t ht1) (sol₁.integrable_fx t ht1) (sol₁.hasDerivAt_x t ht1)
  have ht2_lim := tendsto_zero_of_integrable_deriv (sol₂.continuous_fx t ht2)
    (sol₂.integrable t ht2) (sol₂.integrable_fx t ht2) (sol₂.hasDerivAt_x t ht2)
  obtain ⟨M₁, _, hM₁⟩ := bounded_of_continuous_tendsto_zero hc1 ht1_lim.1 ht1_lim.2
  obtain ⟨M₂, _, hM₂⟩ := bounded_of_continuous_tendsto_zero hc2 ht2_lim.1 ht2_lim.2
  have hsq_int : Integrable (fun x ↦ (sol₁.f t x - sol₂.f t x) * (sol₁.f t x - sol₂.f t x)) := by
    refine (((sol₁.integrable t ht1).sub (sol₂.integrable t ht2)).norm.const_mul
      (M₁ + M₂)).mono' ((hc1.sub hc2).mul (hc1.sub hc2)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hM₁ x) (hM₂ x)))
      (abs_nonneg _)
  have h_ibp1 :
      ∫ x, (densityCDF (sol₁.f t) x - densityCDF (sol₂.f t) x) * (sol₁.fx t x - sol₂.fx t x) =
        -∫ x, (sol₁.f t x - sol₂.f t x) ^ 2 := by
    rw [show (fun x ↦ (densityCDF (sol₁.f t) x - densityCDF (sol₂.f t) x) *
          (sol₁.fx t x - sol₂.fx t x)) =
        fun x ↦ (sol₁.fx t x - sol₂.fx t x) *
          (densityCDF (sol₁.f t) x - densityCDF (sol₂.f t) x) by ext x; ring,
      show (fun x ↦ (sol₁.f t x - sol₂.f t x) ^ 2) =
        fun x ↦ (sol₁.f t x - sol₂.f t x) * (sol₁.f t x - sol₂.f t x) by ext x; ring]
    exact integral_deriv_mul_eq_neg_of_tendsto_zero
      (fun x ↦ (sol₁.hasDerivAt_x t ht1 x).fun_sub (sol₂.hasDerivAt_x t ht2 x))
      (fun x ↦ (sol₁.hasDerivAt_densityCDF_x ht x).fun_sub (sol₂.hasDerivAt_densityCDF_x ht x))
      ((sol₁.continuous_fx t ht1).sub (sol₂.continuous_fx t ht2)) (hc1.sub hc2)
      (h_int_cdf_fx.congr (ae_of_all _ fun x ↦ by dsimp only; ring)) hsq_int
      (tendsto_mul_cdf_sub_zero_of_tendsto (sol₁.nonneg t ht1) (sol₂.nonneg t ht2)
        (sol₁.integrable t ht1) (sol₂.integrable t ht2) (sol₁.mass_one t ht1)
        (sol₂.mass_one t ht2) ht1_lim.1 ht2_lim.1)
      (tendsto_mul_cdf_sub_zero_of_tendsto (sol₁.nonneg t ht1) (sol₂.nonneg t ht2)
        (sol₁.integrable t ht1) (sol₂.integrable t ht2) (sol₁.mass_one t ht1)
        (sol₂.mass_one t ht2) ht1_lim.2 ht2_lim.2)
  have h_ibp2 := integral_x_cdf_sub_f_sub_eq_neg_cramer (sol₁.nonneg t ht1) (sol₂.nonneg t ht2)
    (sol₁.integrable t ht1) (sol₂.integrable t ht2) (sol₁.mass_one t ht1) (sol₂.mass_one t ht2)
    hc1 hc2 (sol₁.integrable_mul_x t ht1) (sol₂.integrable_mul_x t ht2)
  have hrw : (fun x ↦ (densityCDF (sol₁.f t) x - densityCDF (sol₂.f t) x) *
        ((σ * sol₁.fx t x + x * sol₁.f t x) - (σ * sol₂.fx t x + x * sol₂.f t x))) =
      fun x ↦ σ * ((densityCDF (sol₁.f t) x - densityCDF (sol₂.f t) x) *
        (sol₁.fx t x - sol₂.fx t x)) +
        x * (densityCDF (sol₁.f t) x - densityCDF (sol₂.f t) x) *
          (sol₁.f t x - sol₂.f t x) := by ext x; ring
  have hsplit :
      2 * (∫ x, (densityCDF (sol₁.f t) x - densityCDF (sol₂.f t) x) *
          ((σ * sol₁.fx t x + x * sol₁.f t x) - (σ * sol₂.fx t x + x * sol₂.f t x))) =
        -2 * σ * (∫ x, (sol₁.f t x - sol₂.f t x) ^ 2) -
          cramerDistDensity1D (sol₁.f t) (sol₂.f t) := by
    rw [hrw, integral_add (h_int_cdf_fx.const_mul σ) h_int_x_cdf_f, integral_const_mul,
      mul_add, ← mul_assoc, h_ibp1, h_ibp2]
    ring
  rwa [hsplit] at hd

/-- Exponential Cramér-distance decay `d(f(t), g(t)) ≤ d(f(0), g(0)) e^{-t}` for two solutions of
the 1D linear Fokker–Planck equation. -/
theorem cramerDist_exp_decay {σ : ℝ} (sol₁ sol₂ : LinearFP1D σ) {t : ℝ} (ht : 0 ≤ t) :
    cramerDistDensity1D (sol₁.f t) (sol₂.f t) ≤
      cramerDistDensity1D (sol₁.f 0) (sol₂.f 0) * Real.exp (-t) := by
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun r ↦ cramerDistDensity1D (sol₁.f r) (sol₂.f r))
      (-2 * σ * (∫ x, (sol₁.f s x - sol₂.f s x) ^ 2) -
        cramerDistDensity1D (sol₁.f s) (sol₂.f s)) s := fun s hs ↦
    hasDerivAt_cramerDist sol₁ sol₂ hs
  have hle : ∀ s ∈ Ici (0 : ℝ),
      -2 * σ * (∫ x, (sol₁.f s x - sol₂.f s x) ^ 2) -
        cramerDistDensity1D (sol₁.f s) (sol₂.f s) ≤
        -(1 : ℝ) * cramerDistDensity1D (sol₁.f s) (sol₂.f s) := by
    intro s _
    have h1 : 0 ≤ 2 * σ * (∫ x, (sol₁.f s x - sol₂.f s x) ^ 2) :=
      mul_nonneg (mul_nonneg zero_le_two sol₁.hσ.le) (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  simpa using TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hd hle ht

end LinearFP1D

/-! ### Concrete Ornstein–Uhlenbeck solutions to 1D linear Fokker–Planck -/

/-- Stationary centered Gaussian probability density `f_∞(x) = (2πσ)^{-1/2} exp(-x²/(2σ))`
for the 1D linear Fokker–Planck equation. -/
def ouEquilibriumDensity (σ x : ℝ) : ℝ :=
  gaussianPDFReal 0 σ.toNNReal x

lemma ouEquilibriumDensity_def (σ x : ℝ) :
    ouEquilibriumDensity σ x = gaussianPDFReal 0 σ.toNNReal x := rfl

lemma ouEquilibriumDensity_eq {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ouEquilibriumDensity σ x = (Real.sqrt (2 * Real.pi * σ))⁻¹ * Real.exp (-x ^ 2 / (2 * σ)) := by
  rw [ouEquilibriumDensity_def, gaussianPDFReal_def]
  simp only [Real.coe_toNNReal σ hσ.le, sub_zero]

/-- Ornstein–Uhlenbeck transition density starting from a Dirac delta at `x₀` shifted by time
`t₀ > 0`: `t ↦ N(x₀ e^{-(t + t₀)}, σ (1 - e^{-2(t + t₀)}))`, solving `∂_t f = ∂_x(σ ∂_x f + x f)`.
-/
def ouDensitySol (σ x₀ t₀ t x : ℝ) : ℝ :=
  let τ := t + t₀
  let m := x₀ * Real.exp (-τ)
  let v := σ * (1 - Real.exp (-2 * τ))
  (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * v))

private lemma ou_variance_pos {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    0 < σ * (1 - Real.exp (-2 * τ)) :=
  mul_pos hσ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

/-- Verification that `ouEquilibriumDensity σ` is a stationary classical solution of
`∂_x (σ ∂_x f + x f) = 0`. -/
theorem ouEquilibriumDensity_stationary {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    let f := ouEquilibriumDensity σ
    let fx := fun y ↦ -(y / σ) * f y
    let fxx := fun y ↦ (y ^ 2 / σ ^ 2 - 1 / σ) * f y
    HasDerivAt f (fx x) x ∧ HasDerivAt fx (fxx x) x ∧ σ * fxx x + (f x + x * fx x) = 0 := by
  intro f fx fxx
  have heq : f = fun y ↦ (Real.sqrt (2 * Real.pi * σ))⁻¹ * Real.exp (-y ^ 2 / (2 * σ)) :=
    funext (ouEquilibriumDensity_eq hσ)
  have hfx : HasDerivAt f (fx x) x := by
    rw [heq]
    have h1 : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (2 * σ)) (-(x / σ)) x := by
      refine ((hasDerivAt_pow 2 x).neg.div_const (2 * σ)).congr_deriv ?_
      field_simp [hσ.ne']; ring
    refine (h1.exp.const_mul _).congr_deriv ?_
    simp only [fx, heq]; ring
  have hfxx : HasDerivAt fx (fxx x) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y / σ)) (-(1 / σ)) x :=
      ((hasDerivAt_id' x).div_const σ).fun_neg
    refine (h1.fun_mul hfx).congr_deriv ?_
    simp only [fxx, fx]; field_simp [hσ.ne']; ring
  refine ⟨hfx, hfxx, ?_⟩
  simp only [fxx, fx]; field_simp [hσ.ne']; ring

private lemma ouDensitySol_pde_of_pos {σ x₀ t₀ t : ℝ} (hσ : 0 < σ) (hτ : 0 < t + t₀) (x : ℝ) :
    let f := fun s y ↦ ouDensitySol σ x₀ t₀ s y
    let fx := fun s y ↦ -((y - x₀ * Real.exp (-(s + t₀))) /
        (σ * (1 - Real.exp (-2 * (s + t₀))))) * f s y
    let fxx := fun s y ↦ (((y - x₀ * Real.exp (-(s + t₀))) /
        (σ * (1 - Real.exp (-2 * (s + t₀))))) ^ 2 -
        (σ * (1 - Real.exp (-2 * (s + t₀))))⁻¹) * f s y
    let ft := fun s y ↦
      let ms := x₀ * Real.exp (-(s + t₀))
      let vs := σ * (1 - Real.exp (-2 * (s + t₀)))
      let m' := -ms
      let v' := 2 * σ * Real.exp (-2 * (s + t₀))
      (-(v' / (2 * vs)) +
        ((y - ms) * m' * vs + (y - ms) ^ 2 * v' / 2) / vs ^ 2) * f s y
    HasDerivAt (fun s ↦ f s x) (ft t x) t ∧
      HasDerivAt (f t) (fx t x) x ∧
      HasDerivAt (fx t) (fxx t x) x ∧
      ft t x = σ * fxx t x + (f t x + x * fx t x) := by
  intro f fx fxx ft
  set τ := t + t₀
  set m := x₀ * Real.exp (-τ)
  set v := σ * (1 - Real.exp (-2 * τ))
  have hv : 0 < v := ou_variance_pos hσ hτ
  have hv_ne : v ≠ 0 := hv.ne'
  have h2πv : 0 < 2 * Real.pi * v := by positivity
  have hfx : HasDerivAt (f t) (fx t x) x := by
    have harg : HasDerivAt (fun y : ℝ ↦ -(y - m) ^ 2 / (2 * v)) (-((x - m) / v)) x := by
      refine ((((hasDerivAt_id' x).sub_const m).fun_pow 2).fun_neg.div_const
        (2 * v)).congr_deriv ?_
      field_simp [hv_ne]; ring
    change HasDerivAt (fun y ↦ (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(y - m) ^ 2 / (2 * v)))
      (fx t x) x
    refine (harg.exp.const_mul _).congr_deriv ?_
    simp only [fx, f, ouDensitySol, m, v, τ]; ring
  have hfxx : HasDerivAt (fx t) (fxx t x) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -((y - m) / v)) (-(v⁻¹)) x := by
      refine ((((hasDerivAt_id' x).sub_const m).div_const v).fun_neg).congr_deriv
        (by simp [one_div])
    change HasDerivAt (fun y ↦ -((y - m) / v) * f t y) (fxx t x) x
    refine (h1.fun_mul hfx).congr_deriv ?_
    simp only [fxx, fx, m, v, τ]; ring
  have hft : HasDerivAt (fun s ↦ f s x) (ft t x) t := by
    set ms : ℝ → ℝ := fun s ↦ x₀ * Real.exp (-(s + t₀))
    set vs : ℝ → ℝ := fun s ↦ σ * (1 - Real.exp (-2 * (s + t₀)))
    set m' := -m
    set v' := 2 * σ * Real.exp (-2 * τ)
    have hm_d : HasDerivAt ms m' t :=
      (((((hasDerivAt_id' t).add_const t₀).fun_neg).exp).const_mul x₀).congr_deriv
        (by simp only [m', m, τ]; ring_nf)
    have hv_d : HasDerivAt vs v' t := by
      have harg : HasDerivAt (fun s : ℝ ↦ -2 * (s + t₀)) (-2) t :=
        (((hasDerivAt_id' t).add_const t₀).const_mul (-2)).congr_deriv (by ring)
      exact (((hasDerivAt_const t (1 : ℝ)).fun_sub harg.exp).const_mul σ).congr_deriv
        (by simp only [v', τ]; ring_nf)
    have hsqrt : HasDerivAt (fun s ↦ (Real.sqrt (2 * Real.pi * vs s))⁻¹)
        (-(v' / (2 * v)) * (Real.sqrt (2 * Real.pi * v))⁻¹) t := by
      have hrt := ((hv_d.const_mul (2 * Real.pi)).sqrt h2πv.ne').inv (Real.sqrt_ne_zero'.mpr h2πv)
      refine hrt.congr_deriv ?_
      have hvt : vs t = v := rfl
      rw [hvt]
      have hsq : (Real.sqrt (2 * Real.pi * v)) ^ 2 = 2 * Real.pi * v := Real.sq_sqrt h2πv.le
      rw [hsq]
      field_simp [Real.pi_ne_zero, hv_ne]
    have hexp : HasDerivAt (fun s ↦ Real.exp (-(x - ms s) ^ 2 / (2 * vs s)))
        (((x - m) * m' * v + (x - m) ^ 2 * v' / 2) / v ^ 2 *
          Real.exp (-(x - m) ^ 2 / (2 * v))) t := by
      have hnum : HasDerivAt (fun s ↦ -(x - ms s) ^ 2) (2 * (x - m) * m') t := by
        refine ((((hasDerivAt_const t x).fun_sub hm_d).fun_pow 2).fun_neg).congr_deriv ?_
        have hmt : ms t = m := rfl
        rw [hmt]; ring
      have hq := hnum.fun_div (hv_d.const_mul 2) (by positivity : 2 * v ≠ 0)
      refine hq.exp.congr_deriv ?_
      have hmt : ms t = m := rfl
      have hvt : vs t = v := rfl
      rw [hmt, hvt]
      change Real.exp (-(x - m) ^ 2 / (2 * v)) *
          ((2 * (x - m) * m' * (2 * v) - -(x - m) ^ 2 * (2 * v')) / (2 * v) ^ 2) = _
      field_simp [hv_ne]; ring
    change HasDerivAt (fun s ↦ (Real.sqrt (2 * Real.pi * vs s))⁻¹ *
      Real.exp (-(x - ms s) ^ 2 / (2 * vs s))) (ft t x) t
    refine (hsqrt.fun_mul hexp).congr_deriv ?_
    have heq_f : f t x = (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * v)) :=
      rfl
    have heq_ft : ft t x = (-(v' / (2 * v)) +
        ((x - m) * m' * v + (x - m) ^ 2 * v' / 2) / v ^ 2) * f t x := rfl
    rw [heq_ft, heq_f]
    ring
  refine ⟨hft, hfx, hfxx, ?_⟩
  have heq_ft : ft t x = (-(2 * σ * Real.exp (-2 * τ) / (2 * v)) +
      ((x - m) * -m * v + (x - m) ^ 2 * (2 * σ * Real.exp (-2 * τ)) / 2) / v ^ 2) * f t x := rfl
  have heq_fx : fx t x = -((x - m) / v) * f t x := rfl
  have heq_fxx : fxx t x = (((x - m) / v) ^ 2 - v⁻¹) * f t x := rfl
  rw [heq_ft, heq_fx, heq_fxx]
  have hv_eq : σ * Real.exp (-(2 * τ)) = σ - v := by
    simp only [v]; rw [show (-2 : ℝ) * τ = -(2 * τ) by ring]; ring
  rw [show σ * ((((x - m) / v) ^ 2 - v⁻¹) * f t x) + (f t x + x * (-((x - m) / v) * f t x)) =
      (σ * ((x - m) / v) ^ 2 - σ * v⁻¹ + 1 - x * ((x - m) / v)) * f t x by ring]
  congr 1
  field_simp [hv_ne]
  nlinarith [hv_eq]

/-- The Ornstein–Uhlenbeck density `ouDensitySol σ x₀ t₀ t x` solves the 1D linear Fokker–Planck
PDE identically for all `t ≥ 0` and `x ∈ ℝ`. -/
theorem ouDensitySol_pde {σ x₀ t₀ t : ℝ} (hσ : 0 < σ) (ht₀ : 0 < t₀) (ht : 0 ≤ t) (x : ℝ) :
    let f := fun s y ↦ ouDensitySol σ x₀ t₀ s y
    let fx := fun s y ↦ -((y - x₀ * Real.exp (-(s + t₀))) /
        (σ * (1 - Real.exp (-2 * (s + t₀))))) * f s y
    let fxx := fun s y ↦ (((y - x₀ * Real.exp (-(s + t₀))) /
        (σ * (1 - Real.exp (-2 * (s + t₀))))) ^ 2 -
        (σ * (1 - Real.exp (-2 * (s + t₀))))⁻¹) * f s y
    let ft := fun s y ↦
      let ms := x₀ * Real.exp (-(s + t₀))
      let vs := σ * (1 - Real.exp (-2 * (s + t₀)))
      let m' := -ms
      let v' := 2 * σ * Real.exp (-2 * (s + t₀))
      (-(v' / (2 * vs)) +
        ((y - ms) * m' * vs + (y - ms) ^ 2 * v' / 2) / vs ^ 2) * f s y
    HasDerivAt (fun s ↦ f s x) (ft t x) t ∧
      HasDerivAt (f t) (fx t x) x ∧
      HasDerivAt (fx t) (fxx t x) x ∧
      ft t x = σ * fxx t x + (f t x + x * fx t x) :=
  ouDensitySol_pde_of_pos hσ (by linarith) x

/-- Concrete stationary `LinearFP1D σ` instance given by the centered Gaussian equilibrium
`ouEquilibriumDensity σ`. -/
def ouEquilibriumLinearFP1D {σ : ℝ} (hσ : 0 < σ) : LinearFP1D σ where
  f _ x := ouEquilibriumDensity σ x
  ft _ _ := 0
  fx _ x := -(x / σ) * ouEquilibriumDensity σ x
  fxx _ x := (x ^ 2 / σ ^ 2 - 1 / σ) * ouEquilibriumDensity σ x
  tNeg := 1
  htNeg := one_pos
  hσ := hσ
  nonneg _ _ x := gaussianPDFReal_nonneg 0 σ.toNNReal x
  integrable _ _ := integrable_gaussianPDFReal 0 σ.toNNReal
  mass_one _ _ := integral_gaussianPDFReal_eq_one 0 (by simp [hσ])
  hasDerivAt_t _ _ x := hasDerivAt_const _ (ouEquilibriumDensity σ x)
  hasDerivAt_x _ _ x := (ouEquilibriumDensity_stationary hσ x).1
  hasDerivAt_xx _ _ x := (ouEquilibriumDensity_stationary hσ x).2.1
  continuous_fx _ _ := by simp_rw [ouEquilibriumDensity_eq hσ]; fun_prop
  continuous_fxx _ _ := by simp_rw [ouEquilibriumDensity_eq hσ]; fun_prop
  integrable_ft _ _ := integrable_zero _ _ _
  integrable_fx _ _ := by
    have h := TauCeti.integrable_eval_mul_gaussianEnvelope 0
      (Polynomial.C (-((Real.sqrt (2 * Real.pi * σ))⁻¹ / σ)) * Polynomial.X)
      (w := σ.toNNReal) (by simp [hσ])
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sub_zero,
      Real.coe_toNNReal σ hσ.le, ouEquilibriumDensity_eq hσ]
    ring
  integrable_mul_x _ _ := by
    have h := TauCeti.integrable_eval_mul_gaussianEnvelope 0
      (Polynomial.C (Real.sqrt (2 * Real.pi * σ))⁻¹ * Polynomial.X)
      (w := σ.toNNReal) (by simp [hσ])
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sub_zero,
      Real.coe_toNNReal σ hσ.le, ouEquilibriumDensity_eq hσ]
    ring
  pde _ _ x := (ouEquilibriumDensity_stationary hσ x).2.2.symm
  loc_dom_ft _ _ := ⟨1, one_pos, fun _ ↦ 0, integrable_zero _ _ _,
    fun _ _ ↦ (measurable_gaussianPDFReal 0 σ.toNNReal).aestronglyMeasurable,
    fun _ _ ↦ aestronglyMeasurable_zero, ae_of_all _ fun _ _ _ ↦ by simp,
    ae_of_all _ fun x t _ ↦ hasDerivAt_const t (ouEquilibriumDensity σ x)⟩
  loc_dom_flux _ _ := ⟨1, one_pos, fun _ ↦ 0, integrable_zero _ _ _,
    ae_of_all _ fun x _ _ ↦ by
      simp only [ouEquilibriumDensity_eq hσ, Real.norm_eq_abs]
      have h0 : σ * (-(x / σ) * ((Real.sqrt (2 * Real.pi * σ))⁻¹ *
          Real.exp (-x ^ 2 / (2 * σ)))) + x * ((Real.sqrt (2 * Real.pi * σ))⁻¹ *
          Real.exp (-x ^ 2 / (2 * σ))) = 0 := by field_simp [hσ.ne']; ring
      rw [h0, abs_zero]⟩
  tendsto_flux_zero _ _ := by
    have h0 : ∀ x, σ * (-(x / σ) * ouEquilibriumDensity σ x) + x * ouEquilibriumDensity σ x = 0 :=
      fun x ↦ by field_simp [hσ.ne']; ring
    simp_rw [h0]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

private lemma exp_neg_sq_div_le_gaussian {x m M v σ : ℝ} (hm : |m| ≤ M) (hv : 0 < v) (hvs : v ≤ σ) :
    Real.exp (-(x - m) ^ 2 / (2 * v)) ≤
      Real.exp (M ^ 2 / (2 * σ)) * Real.exp (-x ^ 2 / (4 * σ)) := by
  have hσ : 0 < σ := hv.trans_le hvs
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rcases le_or_gt (x ^ 2 / 2) (M ^ 2) with hle | hlt
  · have h1 : -(x - m) ^ 2 / (2 * v) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have h2 : 0 ≤ M ^ 2 / (2 * σ) + -x ^ 2 / (4 * σ) := by
      rw [show M ^ 2 / (2 * σ) + -x ^ 2 / (4 * σ) = (2 * M ^ 2 - x ^ 2) / (4 * σ) by
        field_simp; ring]
      exact div_nonneg (by linarith) (by positivity)
    exact h1.trans h2
  · have hm2 : m ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg ((abs_nonneg m).trans hm)])
    have hxm : x ^ 2 / 2 - M ^ 2 ≤ (x - m) ^ 2 := by
      nlinarith [sq_nonneg (|x| - 2 * M), sq_abs x, abs_mul_abs_self x,
        mul_le_mul_of_nonneg_left hm (abs_nonneg x), abs_mul x m, le_abs_self (x * m)]
    have hdiv : (x ^ 2 / 2 - M ^ 2) / (2 * σ) ≤ (x - m) ^ 2 / (2 * v) := by
      calc (x ^ 2 / 2 - M ^ 2) / (2 * σ)
          ≤ (x ^ 2 / 2 - M ^ 2) / (2 * v) :=
            div_le_div_of_nonneg_left (sub_pos.mpr hlt).le (by positivity) (by linarith)
        _ ≤ (x - m) ^ 2 / (2 * v) := div_le_div_of_nonneg_right hxm (by positivity)
    have hrw : -((x ^ 2 / 2 - M ^ 2) / (2 * σ)) = M ^ 2 / (2 * σ) + -x ^ 2 / (4 * σ) := by
      field_simp; ring
    rw [neg_div, neg_div]
    rw [neg_div] at hrw
    linarith

private lemma integrable_one_add_sq_mul_gaussian {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun x : ℝ ↦ (1 + x ^ 2) * Real.exp (-x ^ 2 / (4 * σ))) := by
  have h := TauCeti.integrable_eval_mul_gaussianEnvelope 0 (1 + Polynomial.X ^ 2)
    (w := (2 * σ).toNNReal) (by simp [hσ])
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
    sub_zero, Real.coe_toNNReal (2 * σ) (by positivity)]
  ring_nf

private lemma ouSol_dom_exists {σ : ℝ} (hσ : 0 < σ) (x₀ : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ Kft Kflux : ℝ, 0 ≤ Kft ∧ 0 ≤ Kflux ∧ ∀ s, -(t₀ / 2) ≤ s → ∀ x : ℝ,
      let ms := x₀ * Real.exp (-(s + t₀))
      let vs := σ * (1 - Real.exp (-2 * (s + t₀)))
      let v' := 2 * σ * Real.exp (-2 * (s + t₀))
      ‖(-(v' / (2 * vs)) + ((x - ms) * (-ms) * vs + (x - ms) ^ 2 * v' / 2) / vs ^ 2) *
          ouDensitySol σ x₀ t₀ s x‖ ≤ Kft * ((1 + x ^ 2) * Real.exp (-x ^ 2 / (4 * σ))) ∧
      ‖σ * (-((x - ms) / vs) * ouDensitySol σ x₀ t₀ s x) + x * ouDensitySol σ x₀ t₀ s x‖ ≤
          Kflux * ((1 + x ^ 2) * Real.exp (-x ^ 2 / (4 * σ))) := by
  set vmin := σ * (1 - Real.exp (-t₀))
  set M := |x₀| * Real.exp (-(t₀ / 2))
  set vmax' := 2 * σ * Real.exp (-t₀)
  set C0 := (Real.sqrt (2 * Real.pi * vmin))⁻¹ * Real.exp (M ^ 2 / (2 * σ))
  set Kft := C0 * (vmax' / (2 * vmin) + (M * σ * (1 + M) + vmax' * (1 + M ^ 2)) / vmin ^ 2 + 1)
  set Kflux := C0 * (σ / vmin * (1 + M) + 1)
  have hvmin : 0 < vmin := mul_pos hσ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hM0 : 0 ≤ M := by positivity
  refine ⟨Kft, Kflux, by positivity, by positivity, fun s hs x ↦ ?_⟩
  dsimp only
  set ms := x₀ * Real.exp (-(s + t₀))
  set vs := σ * (1 - Real.exp (-2 * (s + t₀)))
  set v' := 2 * σ * Real.exp (-2 * (s + t₀))
  have hv : 0 < vs := ou_variance_pos hσ (by linarith)
  have hvs : vs ≤ σ := by dsimp only [vs]; nlinarith [Real.exp_pos (-2 * (s + t₀))]
  have hv_lo : vmin ≤ vs := by
    have : Real.exp (-2 * (s + t₀)) ≤ Real.exp (-t₀) := Real.exp_le_exp.mpr (by linarith)
    dsimp only [vmin, vs]; nlinarith
  have hm : |ms| ≤ M := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)
  have hv' : v' ≤ vmax' := by
    have : Real.exp (-2 * (s + t₀)) ≤ Real.exp (-t₀) := Real.exp_le_exp.mpr (by linarith)
    dsimp only [v', vmax']; nlinarith
  have hv'_nn : 0 ≤ v' := by positivity
  have hf_le : |ouDensitySol σ x₀ t₀ s x| ≤ C0 * Real.exp (-x ^ 2 / (4 * σ)) := by
    dsimp only [ouDensitySol]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
      abs_of_pos (Real.exp_pos _)]
    have hrt : (Real.sqrt (2 * Real.pi * vs))⁻¹ ≤ (Real.sqrt (2 * Real.pi * vmin))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by gcongr))
    have hexp := exp_neg_sq_div_le_gaussian hm hv hvs (x := x)
    calc (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(x - ms) ^ 2 / (2 * vs))
        ≤ (Real.sqrt (2 * Real.pi * vmin))⁻¹ *
            (Real.exp (M ^ 2 / (2 * σ)) * Real.exp (-x ^ 2 / (4 * σ))) := by gcongr
      _ = C0 * Real.exp (-x ^ 2 / (4 * σ)) := by ring
  have hax : |x| ≤ 1 + x ^ 2 := by
    rcases le_or_gt |x| 1 with h | h <;> [linarith [sq_nonneg x]; nlinarith [sq_abs x]]
  have hxm_le : |x - ms| ≤ (1 + M) * (1 + x ^ 2) := by
    have := (abs_sub x ms).trans (add_le_add hax hm)
    nlinarith [sq_nonneg x]
  constructor
  · have ha : |(x - ms) * (-ms) * vs| ≤ (M * σ * (1 + M)) * (1 + x ^ 2) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hv]
      calc |x - ms| * |ms| * vs ≤ ((1 + M) * (1 + x ^ 2)) * M * σ := by gcongr
        _ = (M * σ * (1 + M)) * (1 + x ^ 2) := by ring
    have hb : |(x - ms) ^ 2 * v' / 2| ≤ (vmax' * (1 + M ^ 2)) * (1 + x ^ 2) := by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg hv'_nn]
      have hm2 : ms ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM0])
      have hxm2 : (x - ms) ^ 2 / 2 ≤ (1 + M ^ 2) * (1 + x ^ 2) := by
        nlinarith [sq_nonneg (x + ms), sq_nonneg x, sq_nonneg M]
      calc (x - ms) ^ 2 * v' / 2 = (x - ms) ^ 2 / 2 * v' := by ring
        _ ≤ ((1 + M ^ 2) * (1 + x ^ 2)) * vmax' := mul_le_mul hxm2 hv' hv'_nn (by positivity)
        _ = vmax' * (1 + M ^ 2) * (1 + x ^ 2) := by ring
    have hdiv1 : |-(v' / (2 * vs))| ≤ vmax' / (2 * vmin) := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact div_le_div₀ (by positivity) hv' (by positivity) (by linarith)
    have hdiv2 : |((x - ms) * (-ms) * vs + (x - ms) ^ 2 * v' / 2) / vs ^ 2| ≤
        ((M * σ * (1 + M) + vmax' * (1 + M ^ 2)) / vmin ^ 2) * (1 + x ^ 2) := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hv)]
      have hsum : |(x - ms) * (-ms) * vs + (x - ms) ^ 2 * v' / 2| ≤
          (M * σ * (1 + M) + vmax' * (1 + M ^ 2)) * (1 + x ^ 2) := by
        linarith [abs_add_le ((x - ms) * (-ms) * vs) ((x - ms) ^ 2 * v' / 2)]
      calc |(x - ms) * (-ms) * vs + (x - ms) ^ 2 * v' / 2| / vs ^ 2
          ≤ ((M * σ * (1 + M) + vmax' * (1 + M ^ 2)) * (1 + x ^ 2)) / vmin ^ 2 :=
            div_le_div₀ (by positivity) hsum (sq_pos_of_pos hvmin) (by gcongr)
        _ = _ := by ring
    have hfac : |-(v' / (2 * vs)) + ((x - ms) * (-ms) * vs + (x - ms) ^ 2 * v' / 2) / vs ^ 2| ≤
        (vmax' / (2 * vmin) + (M * σ * (1 + M) + vmax' * (1 + M ^ 2)) / vmin ^ 2 + 1) *
          (1 + x ^ 2) := by
      have h1 : |-(v' / (2 * vs))| ≤ (vmax' / (2 * vmin)) * (1 + x ^ 2) := by
        nlinarith [sq_nonneg x, show 0 ≤ vmax' / (2 * vmin) by positivity]
      linarith [abs_add_le (-(v' / (2 * vs)))
        (((x - ms) * (-ms) * vs + (x - ms) ^ 2 * v' / 2) / vs ^ 2), sq_nonneg x]
    rw [Real.norm_eq_abs, abs_mul]
    calc |-(v' / (2 * vs)) + ((x - ms) * (-ms) * vs + (x - ms) ^ 2 * v' / 2) / vs ^ 2| *
          |ouDensitySol σ x₀ t₀ s x|
        ≤ _ := mul_le_mul hfac hf_le (abs_nonneg _) (by positivity)
      _ = Kft * ((1 + x ^ 2) * Real.exp (-x ^ 2 / (4 * σ))) := by ring
  · have hfac : |x - σ / vs * (x - ms)| ≤ (σ / vmin * (1 + M) + 1) * (1 + x ^ 2) := by
      have h1 : |σ / vs * (x - ms)| ≤ (σ / vmin * (1 + M)) * (1 + x ^ 2) := by
        rw [abs_mul, abs_of_pos (div_pos hσ hv)]
        calc σ / vs * |x - ms| ≤ (σ / vmin) * ((1 + M) * (1 + x ^ 2)) :=
              mul_le_mul (div_le_div_of_nonneg_left hσ.le hvmin hv_lo) hxm_le (abs_nonneg _)
                (div_pos hσ hvmin).le
          _ = _ := by ring
      exact (abs_sub _ _).trans (by linarith)
    rw [show σ * (-((x - ms) / vs) * ouDensitySol σ x₀ t₀ s x) + x * ouDensitySol σ x₀ t₀ s x =
        (x - σ / vs * (x - ms)) * ouDensitySol σ x₀ t₀ s x by ring, Real.norm_eq_abs, abs_mul]
    calc |x - σ / vs * (x - ms)| * |ouDensitySol σ x₀ t₀ s x|
        ≤ _ := mul_le_mul hfac hf_le (abs_nonneg _) (by positivity)
      _ = Kflux * ((1 + x ^ 2) * Real.exp (-x ^ 2 / (4 * σ))) := by ring

/-- Concrete non-stationary `LinearFP1D σ` instance given by the Ornstein–Uhlenbeck
transition density `ouDensitySol σ x₀ t₀`. -/
def ouSolLinearFP1D {σ : ℝ} (hσ : 0 < σ) (x₀ : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    LinearFP1D σ where
  f s x := ouDensitySol σ x₀ t₀ s x
  ft s y :=
    let ms := x₀ * Real.exp (-(s + t₀))
    let vs := σ * (1 - Real.exp (-2 * (s + t₀)))
    let m' := -ms
    let v' := 2 * σ * Real.exp (-2 * (s + t₀))
    (-(v' / (2 * vs)) +
      ((y - ms) * m' * vs + (y - ms) ^ 2 * v' / 2) / vs ^ 2) * ouDensitySol σ x₀ t₀ s y
  fx s y := -((y - x₀ * Real.exp (-(s + t₀))) /
      (σ * (1 - Real.exp (-2 * (s + t₀))))) * ouDensitySol σ x₀ t₀ s y
  fxx s y := (((y - x₀ * Real.exp (-(s + t₀))) /
      (σ * (1 - Real.exp (-2 * (s + t₀))))) ^ 2 -
      (σ * (1 - Real.exp (-2 * (s + t₀))))⁻¹) * ouDensitySol σ x₀ t₀ s y
  tNeg := t₀ / 2
  htNeg := half_pos ht₀
  hσ := hσ
  nonneg _ _ _ := by dsimp only [ouDensitySol]; positivity
  integrable s hs := by
    have hv : 0 < σ * (1 - Real.exp (-2 * (s + t₀))) := ou_variance_pos hσ (by linarith)
    have heq : (fun x ↦ ouDensitySol σ x₀ t₀ s x) =
        gaussianPDFReal (x₀ * Real.exp (-(s + t₀)))
          (σ * (1 - Real.exp (-2 * (s + t₀)))).toNNReal := by
      ext x; simp only [ouDensitySol, gaussianPDFReal_def, Real.coe_toNNReal _ hv.le]
    rw [heq]; exact integrable_gaussianPDFReal _ _
  mass_one s hs := by
    have hv : 0 < σ * (1 - Real.exp (-2 * (s + t₀))) := ou_variance_pos hσ (by linarith)
    have heq : (fun x ↦ ouDensitySol σ x₀ t₀ s x) =
        gaussianPDFReal (x₀ * Real.exp (-(s + t₀)))
          (σ * (1 - Real.exp (-2 * (s + t₀)))).toNNReal := by
      ext x; simp only [ouDensitySol, gaussianPDFReal_def, Real.coe_toNNReal _ hv.le]
    rw [heq]
    exact integral_gaussianPDFReal_eq_one _ (by
      rw [ne_eq, Real.toNNReal_eq_zero]; exact hv.not_ge)
  hasDerivAt_t s hs x := by exact (ouDensitySol_pde_of_pos hσ (by linarith) x).1
  hasDerivAt_x s hs x := by exact (ouDensitySol_pde_of_pos hσ (by linarith) x).2.1
  hasDerivAt_xx s hs x := by exact (ouDensitySol_pde_of_pos hσ (by linarith) x).2.2.1
  continuous_fx _ _ := by dsimp only [ouDensitySol]; fun_prop
  continuous_fxx _ _ := by dsimp only [ouDensitySol]; fun_prop
  integrable_ft s hs := by
    obtain ⟨Kft, _, _, _, hdom⟩ := ouSol_dom_exists hσ x₀ ht₀
    exact ((integrable_one_add_sq_mul_gaussian hσ).const_mul Kft).mono'
      (by dsimp only [ouDensitySol]; fun_prop) (ae_of_all _ fun x ↦ (hdom s hs.le x).1)
  integrable_fx s hs := by
    have hv : 0 < σ * (1 - Real.exp (-2 * (s + t₀))) := ou_variance_pos hσ (by linarith)
    set v := σ * (1 - Real.exp (-2 * (s + t₀)))
    set m := x₀ * Real.exp (-(s + t₀))
    have h := TauCeti.integrable_eval_mul_gaussianEnvelope m
      (Polynomial.C (-(Real.sqrt (2 * Real.pi * v))⁻¹ / v) * (Polynomial.X - Polynomial.C m))
      (w := v.toNNReal) (by simp [hv])
    refine h.congr (ae_of_all _ fun y ↦ ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      ouDensitySol, Real.coe_toNNReal _ hv.le]
    dsimp only [v, m]; ring
  integrable_mul_x s hs := by
    have hv : 0 < σ * (1 - Real.exp (-2 * (s + t₀))) := ou_variance_pos hσ (by linarith)
    set v := σ * (1 - Real.exp (-2 * (s + t₀)))
    set m := x₀ * Real.exp (-(s + t₀))
    have h := TauCeti.integrable_eval_mul_gaussianEnvelope m
      (Polynomial.C (Real.sqrt (2 * Real.pi * v))⁻¹ * Polynomial.X)
      (w := v.toNNReal) (by simp [hv])
    refine h.congr (ae_of_all _ fun y ↦ ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ouDensitySol,
      Real.coe_toNNReal _ hv.le]
    dsimp only [v, m]; ring
  pde s hs x := by exact (ouDensitySol_pde_of_pos hσ (by linarith) x).2.2.2
  loc_dom_ft t_c ht_c := by
    obtain ⟨Kft, _, _, _, hdom⟩ := ouSol_dom_exists hσ x₀ ht₀
    refine ⟨(t_c + t₀ / 2) / 2, by linarith,
      fun x ↦ Kft * ((1 + x ^ 2) * Real.exp (-x ^ 2 / (4 * σ))),
      (integrable_one_add_sq_mul_gaussian hσ).const_mul Kft,
      fun s _ ↦ by dsimp only [ouDensitySol]; fun_prop,
      fun s _ ↦ by dsimp only [ouDensitySol]; fun_prop,
      ae_of_all _ fun x s hs ↦ ?_, ae_of_all _ fun x s hs ↦ ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; exact (hdom s (by linarith) x).1
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      exact (ouDensitySol_pde_of_pos hσ (by linarith) x).1
  loc_dom_flux t_c ht_c := by
    obtain ⟨_, Kflux, _, _, hdom⟩ := ouSol_dom_exists hσ x₀ ht₀
    refine ⟨t₀ / 2, half_pos ht₀,
      fun x ↦ Kflux * ((1 + x ^ 2) * Real.exp (-x ^ 2 / (4 * σ))),
      (integrable_one_add_sq_mul_gaussian hσ).const_mul Kflux, ae_of_all _ fun x s hs ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; exact (hdom s (by linarith) x).2
  tendsto_flux_zero s hs := by
    have hv : 0 < σ * (1 - Real.exp (-2 * (s + t₀))) := ou_variance_pos hσ (by linarith)
    have hvs : σ * (1 - Real.exp (-2 * (s + t₀))) ≤ σ := by
      nlinarith [Real.exp_pos (-2 * (s + t₀))]
    set v := σ * (1 - Real.exp (-2 * (s + t₀)))
    set m := x₀ * Real.exp (-(s + t₀))
    have h1 := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1 / (4 * σ)) (by positivity) 1
    have h0 := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1 / (4 * σ)) (by positivity) 0
    set C0 := (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (|m| ^ 2 / (2 * σ))
    have hlim : Tendsto (fun x : ℝ ↦ C0 * ((1 + σ / v) * (|x| ^ (1 : ℝ) *
        Real.exp (-(1 / (4 * σ)) * x ^ 2)) + (σ / v * |m|) * (|x| ^ (0 : ℝ) *
        Real.exp (-(1 / (4 * σ)) * x ^ 2)))) (cocompact ℝ) (𝓝 0) := by
      simpa using ((h1.const_mul (1 + σ / v)).add (h0.const_mul (σ / v * |m|))).const_mul C0
    have hnorm : Tendsto (fun x ↦ σ * (-((x - m) / v) * ouDensitySol σ x₀ t₀ s x) +
        x * ouDensitySol σ x₀ t₀ s x) (cocompact ℝ) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun x ↦ ?_) hlim)
      have hexp := exp_neg_sq_div_le_gaussian (le_refl |m|) hv hvs (x := x)
      have hf_le : |ouDensitySol σ x₀ t₀ s x| ≤ C0 * Real.exp (-(1 / (4 * σ)) * x ^ 2) := by
        dsimp only [ouDensitySol]
        rw [abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
          abs_of_pos (Real.exp_pos _), show -(1 / (4 * σ)) * x ^ 2 = -x ^ 2 / (4 * σ) by ring]
        calc (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * v))
            ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ *
                (Real.exp (|m| ^ 2 / (2 * σ)) * Real.exp (-x ^ 2 / (4 * σ))) := by gcongr
          _ = C0 * Real.exp (-x ^ 2 / (4 * σ)) := by ring
      have hfac : |x - σ / v * (x - m)| ≤ (1 + σ / v) * |x| + σ / v * |m| := by
        rw [show x - σ / v * (x - m) = (1 - σ / v) * x + (σ / v) * m by ring]
        calc |(1 - σ / v) * x + σ / v * m| ≤ |(1 - σ / v) * x| + |σ / v * m| := abs_add_le _ _
          _ = |1 - σ / v| * |x| + (σ / v) * |m| := by
              rw [abs_mul, abs_mul, abs_of_pos (div_pos hσ hv)]
          _ ≤ (1 + σ / v) * |x| + (σ / v) * |m| := by
              gcongr; exact (abs_sub 1 (σ / v)).trans (by rw [abs_one, abs_of_pos (div_pos hσ hv)])
      rw [show σ * (-((x - m) / v) * ouDensitySol σ x₀ t₀ s x) + x * ouDensitySol σ x₀ t₀ s x =
          (x - σ / v * (x - m)) * ouDensitySol σ x₀ t₀ s x by ring, Real.norm_eq_abs, abs_mul]
      calc |x - σ / v * (x - m)| * |ouDensitySol σ x₀ t₀ s x|
          ≤ ((1 + σ / v) * |x| + σ / v * |m|) * (C0 * Real.exp (-(1 / (4 * σ)) * x ^ 2)) := by
            gcongr
        _ = C0 * ((1 + σ / v) * (|x| ^ (1 : ℝ) * Real.exp (-(1 / (4 * σ)) * x ^ 2)) +
              (σ / v * |m|) * (|x| ^ (0 : ℝ) * Real.exp (-(1 / (4 * σ)) * x ^ 2))) := by
            simp only [Real.rpow_one, Real.rpow_zero]; ring
    exact ⟨hnorm.mono_left atBot_le_cocompact, hnorm.mono_left atTop_le_cocompact⟩

/-- Application of `LinearFP1D.cramerDist_exp_decay` to the non-stationary Ornstein–Uhlenbeck
solution `ouSolLinearFP1D` versus the stationary equilibrium `ouEquilibriumLinearFP1D`: when
`x₀ ≠ 0`, the initial Cramér distance is strictly positive and decays at least as fast as
`e^{-t}` for all `t ≥ 0`. -/
theorem ouDensitySol_cramerDist_exp_decay {σ : ℝ} (hσ : 0 < σ) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {t : ℝ} (ht : 0 ≤ t) :
    0 < cramerDistDensity1D (ouDensitySol σ x₀ t₀ 0) (ouEquilibriumDensity σ) ∧
      cramerDistDensity1D (ouDensitySol σ x₀ t₀ t) (ouEquilibriumDensity σ) ≤
        cramerDistDensity1D (ouDensitySol σ x₀ t₀ 0) (ouEquilibriumDensity σ) * Real.exp (-t) := by
  let sol := ouSolLinearFP1D hσ x₀ ht₀
  let eqSol := ouEquilibriumLinearFP1D hσ
  refine ⟨?_, LinearFP1D.cramerDist_exp_decay sol eqSol ht⟩
  have hnn : 0 ≤ cramerDistDensity1D (ouDensitySol σ x₀ t₀ 0) (ouEquilibriumDensity σ) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ ?_)
  set m₀ := x₀ * Real.exp (-t₀)
  set v₀ := σ * (1 - Real.exp (-2 * t₀))
  have hv₀ : 0 < v₀ := ou_variance_pos hσ ht₀
  have h1 : (fun x ↦ ouDensitySol σ x₀ t₀ 0 x) = gaussianPDFReal m₀ v₀.toNNReal := by
    ext x
    simp only [ouDensitySol, zero_add, gaussianPDFReal_def, Real.coe_toNNReal _ hv₀.le]
    rfl
  have h2 : ouEquilibriumDensity σ = gaussianPDFReal 0 σ.toNNReal := rfl
  have hm1 : HasFiniteMoment (gaussianReal m₀ v₀.toNNReal) 1 := by
    rw [hasFiniteMoment_one_iff_integrable_id]
    exact (TauCeti.integrable_pow_gaussianReal m₀ v₀.toNNReal 1).congr (ae_of_all _ fun _ ↦ by simp)
  have hm2 : HasFiniteMoment (gaussianReal 0 σ.toNNReal) 1 := by
    rw [hasFiniteMoment_one_iff_integrable_id]
    exact (TauCeti.integrable_pow_gaussianReal 0 σ.toNNReal 1).congr (ae_of_all _ fun _ ↦ by simp)
  have hcram : cramerDist (gaussianReal m₀ v₀.toNNReal) (gaussianReal 0 σ.toNNReal) = 0 := by
    have hg1 : gaussianReal m₀ v₀.toNNReal =
        volume.withDensity (ENNReal.ofReal ∘ gaussianPDFReal m₀ v₀.toNNReal) := by
      rw [gaussianReal_of_var_ne_zero m₀ (by simp [hv₀])]; rfl
    have hg2 : gaussianReal 0 σ.toNNReal =
        volume.withDensity (ENNReal.ofReal ∘ gaussianPDFReal 0 σ.toNNReal) := by
      rw [gaussianReal_of_var_ne_zero 0 (by simp [hσ])]; rfl
    have hc1 : ∀ x, cdf (gaussianReal m₀ v₀.toNNReal) x =
        densityCDF (ouDensitySol σ x₀ t₀ 0) x := fun x ↦ by
      rw [hg1, ← densityCDF_eq_cdf_withDensity (ae_of_all _ (gaussianPDFReal_nonneg _ _))
        (integrable_gaussianPDFReal _ _) (integral_gaussianPDFReal_eq_one _ (by simp [hv₀])) x,
        ← h1]
    have hc2 : ∀ x, cdf (gaussianReal 0 σ.toNNReal) x =
        densityCDF (ouEquilibriumDensity σ) x := fun x ↦ by
      rw [hg2, ← densityCDF_eq_cdf_withDensity (ae_of_all _ (gaussianPDFReal_nonneg _ _))
        (integrable_gaussianPDFReal _ _) (integral_gaussianPDFReal_eq_one _ (by simp [hσ])) x,
        ← h2]
    rw [cramerDist_def]
    simp_rw [hc1, hc2]
    exact h0
  have heq_meas : gaussianReal m₀ v₀.toNNReal = gaussianReal 0 σ.toNNReal :=
    (cramerDist_eq_zero_iff hm1 hm2).mp hcram
  have hmean := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) heq_meas
  simp only [integral_id_gaussianReal] at hmean
  exact hx₀ (mul_eq_zero.mp hmean |>.resolve_right (Real.exp_pos _).ne')


end

end Papers.arxiv_2510_09123
