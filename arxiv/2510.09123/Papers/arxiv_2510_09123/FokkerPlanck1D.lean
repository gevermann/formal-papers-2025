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

public import Papers.arxiv_2510_09123.FokkerPlanck1DCalc
public import Papers.arxiv_2510_09123.FokkerPlanck1DLinear

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.ODE.Gronwall

/-!
# One-Dimensional Porous-Medium Fokker–Planck Equation and Barenblatt Profile

This module exports the 1D CDF calculus toolkit (`Papers/arxiv_2510_09123/FokkerPlanck1DCalc.lean`)
and linear 1D Fokker–Planck theory (`Papers/arxiv_2510_09123/FokkerPlanck1DLinear.lean`), and
formalizes Section 3.2 (the porous-medium 1D Fokker–Planck equation and Barenblatt equilibrium) of
Auricchio and Toscani, *"Energy distance and evolution problems: a promising tool for kinetic
equations"* (`arXiv:2510.09123`), under standard Lean axioms. Socio-economic models on `(0, ∞)`
and `(-1, 1)` are formalized in `Papers/arxiv_2510_09123/FokkerPlanck1DSocioEcon.lean`.

## Main declarations

* `Papers.arxiv_2510_09123.PorousFP1D`,
  `Papers.arxiv_2510_09123.PorousFP1D.hasDerivAt_densityCDF`,
  `Papers.arxiv_2510_09123.PorousFP1D.hasDerivAt_cramerDist`,
  `Papers.arxiv_2510_09123.PorousFP1D.cramerDist_exp_decay`: porous-medium classical solution
  structure, CDF form, Cramér dissipation identity, and exponential decay at rate `e^{-t}`.
* `Papers.arxiv_2510_09123.barenblattRepairedDensity`,
  `Papers.arxiv_2510_09123.barenblattRepairedDensity_stationary`,
  `Papers.arxiv_2510_09123.barenblattStationaryPorousFP1D`,
  `Papers.arxiv_2510_09123.barenblattStationaryPorousFP1D_unitMass`,
  `Papers.arxiv_2510_09123.barenblattErratum_counterexample`: repaired compactly supported
  Barenblatt stationary solution (`p = 4 / 3`) and counterexample refuting the unrescaled
  source profile.

## Source correspondence

- `Energy-RM.tex`, Section 3 (`\label{sec:FP}`, lines 388–410):
  - Eq. `(3.5)`–`(3.7)`:
    `PorousFP1D`, `PorousFP1D.hasDerivAt_densityCDF`, `PorousFP1D.hasDerivAt_cramerDist`,
    `PorousFP1D.cramerDist_exp_decay`, `barenblattRepairedDensity`,
    `barenblattRepairedDensity_stationary`, `barenblattStationaryPorousFP1D`,
    `barenblattStationaryPorousFP1D_unitMass`, `barenblattErratum_counterexample`.

## Formalization Notes

* In Section 3 (`\label{Bar}`, Eq. `(3.6)`), the equilibrium profile for `\label{poro}` is
  written as `(C² - x²)^{1/(p-1)}`, omitting the positive part `(·)_+` and the scaling factor
  `(p - 1)/(2p)` inside the bracket (making the stated formula negative/undefined for `|x| > C`
  and failing the stationary PDE `∂_x(∂_x(f^p) + x f) = 0` on `(-C, C)` whenever `p ≠ 1`). The
  repaired profile is `barenblattRepairedDensity`, verified in
  `barenblattRepairedDensity_stationary`, `barenblattStationaryPorousFP1D`, and
  `barenblattErratum_counterexample`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2510_09123

noncomputable section

/-! ### 2. Porous-medium 1D Fokker–Planck equation and Barenblatt equilibrium -/

/-- A regular classical probability-density solution family `f(t, x)` to the 1D porous-medium
Fokker–Planck equation `∂_t f = ∂_x (∂_x (f^p) + x f)` with `p > 1`. -/
structure PorousFP1D (p : ℝ) where
  /-- Probability density `f(t, x)`. -/
  f : ℝ → ℝ → ℝ
  /-- Time derivative `∂_t f(t, x)`. -/
  ft : ℝ → ℝ → ℝ
  /-- First spatial derivative `∂_x (f(t, x)^p)`. -/
  fp_x : ℝ → ℝ → ℝ
  /-- Second spatial derivative `∂_{xx} (f(t, x)^p)`. -/
  fp_xx : ℝ → ℝ → ℝ
  /-- First spatial derivative `∂_x f(t, x)`. -/
  fx : ℝ → ℝ → ℝ
  /-- Left time extension margin so `[0, ∞) ⊂ (-tNeg, ∞)`. -/
  tNeg : ℝ
  htNeg : 0 < tNeg
  hp : 1 < p
  nonneg : ∀ t, -tNeg < t → ∀ x, 0 ≤ f t x
  integrable : ∀ t, -tNeg < t → Integrable (f t)
  mass_one : ∀ t, -tNeg < t → ∫ x, f t x = 1
  hasDerivAt_t : ∀ t, -tNeg < t → ∀ x, HasDerivAt (fun s ↦ f s x) (ft t x) t
  hasDerivAt_x : ∀ t, -tNeg < t → ∀ x, HasDerivAt (f t) (fx t x) x
  hasDerivAt_fp_x : ∀ t, -tNeg < t → ∀ x, HasDerivAt (fun y ↦ (f t y) ^ p) (fp_x t x) x
  hasDerivAt_fp_xx : ∀ t, -tNeg < t → ∀ x, HasDerivAt (fp_x t) (fp_xx t x) x
  continuous_fx : ∀ t, -tNeg < t → Continuous (fx t)
  continuous_fp_x : ∀ t, -tNeg < t → Continuous (fp_x t)
  continuous_fp_xx : ∀ t, -tNeg < t → Continuous (fp_xx t)
  integrable_ft : ∀ t, -tNeg < t → Integrable (ft t)
  integrable_fp_x : ∀ t, -tNeg < t → Integrable (fp_x t)
  integrable_mul_x : ∀ t, -tNeg < t → Integrable (fun x ↦ x * f t x)
  pde : ∀ t, -tNeg < t → ∀ x, ft t x = fp_xx t x + (f t x + x * fx t x)
  loc_dom_ft : ∀ t₀, -tNeg < t₀ → ∃ ε > 0, ∃ bound : ℝ → ℝ, Integrable bound ∧
    (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (f t) volume) ∧
    (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (ft t) volume) ∧
    (∀ᵐ x, ∀ t ∈ Metric.ball t₀ ε, ‖ft t x‖ ≤ bound x) ∧
    (∀ᵐ x, ∀ t ∈ Metric.ball t₀ ε, HasDerivAt (fun s ↦ f s x) (ft t x) t)
  loc_dom_flux : ∀ t₀ ≥ 0, ∃ ε > 0, ∃ bound : ℝ → ℝ, Integrable bound ∧
    ∀ᵐ x, ∀ t ∈ Metric.ball t₀ ε, ‖fp_x t x + x * f t x‖ ≤ bound x
  tendsto_flux_zero : ∀ t, -tNeg < t →
    Tendsto (fun x ↦ fp_x t x + x * f t x) atBot (𝓝 0) ∧
    Tendsto (fun x ↦ fp_x t x + x * f t x) atTop (𝓝 0)
  tendsto_f_zero : ∀ t, -tNeg < t →
    Tendsto (f t) atBot (𝓝 0) ∧ Tendsto (f t) atTop (𝓝 0)

namespace PorousFP1D

private theorem hasDerivAt_densityCDF_of_gt {p : ℝ} (sol : PorousFP1D p) {t : ℝ}
    (ht : -sol.tNeg < t) (x : ℝ) :
    HasDerivAt (fun s ↦ densityCDF (sol.f s) x) (sol.fp_x t x + x * sol.f t x) t := by
  refine hasDerivAt_densityCDF_of_flux (flux := fun s y ↦ sol.fp_x s y + y * sol.f s y)
    (sol.integrable t ht) (sol.integrable_ft t ht) ?_ ?_
    (sol.tendsto_flux_zero t ht).1 (sol.loc_dom_ft t ht) x
  · have heq : sol.ft t = fun y ↦ sol.fp_xx t y + (sol.f t y + y * sol.fx t y) :=
      funext (sol.pde t ht)
    rw [heq]
    exact (sol.continuous_fp_xx t ht).add
      ((continuous_of_forall_hasDerivAt (sol.hasDerivAt_x t ht)).add
        (continuous_id'.mul (sol.continuous_fx t ht)))
  · intro y
    rw [sol.pde t ht y]
    have h1 := sol.hasDerivAt_fp_xx t ht y
    have h2 := (hasDerivAt_id' y).fun_mul (sol.hasDerivAt_x t ht y)
    exact (h1.fun_add h2).congr_deriv (by ring)

/-- CDF form of the 1D porous-medium Fokker–Planck equation:
`∂_t F(t, x) = ∂_x(f(t, x)^p) + x f(t, x)`. -/
theorem hasDerivAt_densityCDF {p : ℝ} (sol : PorousFP1D p) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun s ↦ densityCDF (sol.f s) x) (sol.fp_x t x + x * sol.f t x) t :=
  sol.hasDerivAt_densityCDF_of_gt (by linarith [sol.htNeg]) x

/-- Spatial derivative of `densityCDF (f t)` is `f t`. -/
theorem hasDerivAt_densityCDF_x {p : ℝ} (sol : PorousFP1D p) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (densityCDF (sol.f t)) (sol.f t x) x :=
  hasDerivAt_densityCDF_x_of_continuous
    (continuous_of_forall_hasDerivAt (sol.hasDerivAt_x t (by linarith [sol.htNeg])))
    (sol.integrable t (by linarith [sol.htNeg])) x

/-- Cramér dissipation identity for two solutions of the 1D porous-medium Fokker–Planck equation:
`d/dt ∫ (F - G)² = -2 ∫ (f - g)(f^p - g^p) - ∫ (F - G)²`. -/
theorem hasDerivAt_cramerDist {p : ℝ} (sol₁ sol₂ : PorousFP1D p) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ cramerDistDensity1D (sol₁.f s) (sol₂.f s))
      (-2 * (∫ x, (sol₁.f t x - sol₂.f t x) * ((sol₁.f t x) ^ p - (sol₂.f t x) ^ p)) -
        cramerDistDensity1D (sol₁.f t) (sol₂.f t)) t := by
  have ht1 : -sol₁.tNeg < t := by linarith [sol₁.htNeg]
  have ht2 : -sol₂.tNeg < t := by linarith [sol₂.htNeg]
  have hc1 := continuous_of_forall_hasDerivAt (sol₁.hasDerivAt_x t ht1)
  have hc2 := continuous_of_forall_hasDerivAt (sol₂.hasDerivAt_x t ht2)
  have hd := hasDerivAt_cramerDistDensity1D_of_flux
    (flux₁ := fun s x ↦ sol₁.fp_x s x + x * sol₁.f s x)
    (flux₂ := fun s x ↦ sol₂.fp_x s x + x * sol₂.f s x)
    sol₁.htNeg sol₂.htNeg ht sol₁.nonneg sol₂.nonneg sol₁.integrable sol₂.integrable
    sol₁.mass_one sol₂.mass_one
    (fun s hs ↦ continuous_of_forall_hasDerivAt (sol₁.hasDerivAt_x s hs))
    (fun s hs ↦ continuous_of_forall_hasDerivAt (sol₂.hasDerivAt_x s hs))
    (sol₁.integrable_mul_x t ht1) (sol₂.integrable_mul_x t ht2)
    ((sol₁.continuous_fp_x t ht1).add (continuous_id'.mul hc1))
    ((sol₂.continuous_fp_x t ht2).add (continuous_id'.mul hc2))
    (fun s hs ↦ sol₁.hasDerivAt_densityCDF_of_gt hs)
    (fun s hs ↦ sol₂.hasDerivAt_densityCDF_of_gt hs)
    (sol₁.loc_dom_flux t ht) (sol₂.loc_dom_flux t ht)
  have h_int_cdf_fpx := integrable_cdf_sub_mul_sub (sol₁.nonneg t ht1) (sol₂.nonneg t ht2)
    (sol₁.integrable t ht1) (sol₂.integrable t ht2) (sol₁.mass_one t ht1) (sol₂.mass_one t ht2)
    hc1 hc2 (sol₁.continuous_fp_x t ht1) (sol₂.continuous_fp_x t ht2)
    (sol₁.integrable_fp_x t ht1) (sol₂.integrable_fp_x t ht2)
  have h_int_diff_fp : Integrable (fun x ↦
      (sol₁.f t x - sol₂.f t x) * ((sol₁.f t x) ^ p - (sol₂.f t x) ^ p)) := by
    obtain ⟨M₁, _, hM₁⟩ := bounded_of_continuous_tendsto_zero hc1
      (sol₁.tendsto_f_zero t ht1).1 (sol₁.tendsto_f_zero t ht1).2
    obtain ⟨M₂, _, hM₂⟩ := bounded_of_continuous_tendsto_zero hc2
      (sol₂.tendsto_f_zero t ht2).1 (sol₂.tendsto_f_zero t ht2).2
    have hm_diff : AEStronglyMeasurable
        (fun x ↦ (sol₁.f t x - sol₂.f t x) * ((sol₁.f t x) ^ p - (sol₂.f t x) ^ p)) volume :=
      ((hc1.sub hc2).mul ((hc1.rpow_const (fun _ ↦ Or.inr (by linarith [sol₁.hp]))).sub
        (hc2.rpow_const (fun _ ↦ Or.inr (by linarith [sol₁.hp]))))).aestronglyMeasurable
    refine (((sol₁.integrable t ht1).const_mul (M₁ ^ p)).add
      ((sol₂.integrable t ht2).const_mul (M₂ ^ p))).mono' hm_diff (ae_of_all _ fun x ↦ ?_)
    have ha := sol₁.nonneg t ht1 x
    have hb := sol₂.nonneg t ht2 x
    have hnn : 0 ≤ (sol₁.f t x - sol₂.f t x) * ((sol₁.f t x) ^ p - (sol₂.f t x) ^ p) := by
      rcases le_total (sol₁.f t x) (sol₂.f t x) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (Real.rpow_le_rpow ha h (by linarith [sol₁.hp])))
      · exact mul_nonneg (sub_nonneg.mpr h)
          (sub_nonneg.mpr (Real.rpow_le_rpow hb h (by linarith [sol₁.hp])))
    have ha_le : sol₁.f t x * (sol₁.f t x) ^ p ≤ M₁ ^ p * sol₁.f t x := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow ha ((le_abs_self _).trans (hM₁ x)) (by linarith [sol₁.hp])) ha
    have hb_le : sol₂.f t x * (sol₂.f t x) ^ p ≤ M₂ ^ p * sol₂.f t x := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hb ((le_abs_self _).trans (hM₂ x)) (by linarith [sol₁.hp])) hb
    rw [Real.norm_of_nonneg hnn]
    calc (sol₁.f t x - sol₂.f t x) * ((sol₁.f t x) ^ p - (sol₂.f t x) ^ p)
        = sol₁.f t x * (sol₁.f t x) ^ p + sol₂.f t x * (sol₂.f t x) ^ p -
            (sol₁.f t x * (sol₂.f t x) ^ p + sol₂.f t x * (sol₁.f t x) ^ p) := by ring
      _ ≤ sol₁.f t x * (sol₁.f t x) ^ p + sol₂.f t x * (sol₂.f t x) ^ p := by
          linarith [mul_nonneg ha (Real.rpow_nonneg hb p), mul_nonneg hb (Real.rpow_nonneg ha p)]
      _ ≤ M₁ ^ p * sol₁.f t x + M₂ ^ p * sol₂.f t x := add_le_add ha_le hb_le
  have h_int_x_cdf_f : Integrable (fun x ↦
      x * (densityCDF (sol₁.f t) x - densityCDF (sol₂.f t) x) * (sol₁.f t x - sol₂.f t x)) :=
    (integrable_cdf_sub_mul_sub (sol₁.nonneg t ht1) (sol₂.nonneg t ht2)
      (sol₁.integrable t ht1) (sol₂.integrable t ht2) (sol₁.mass_one t ht1) (sol₂.mass_one t ht2)
      hc1 hc2 (by fun_prop) (by fun_prop)
      (sol₁.integrable_mul_x t ht1) (sol₂.integrable_mul_x t ht2)).congr (ae_of_all _ fun x ↦ by
        dsimp only; ring)
  have h_ibp1 :
      ∫ x, (densityCDF (sol₁.f t) x - densityCDF (sol₂.f t) x) *
          (sol₁.fp_x t x - sol₂.fp_x t x) =
        -∫ x, (sol₁.f t x - sol₂.f t x) * ((sol₁.f t x) ^ p - (sol₂.f t x) ^ p) := by
    have hpow_lim (sol : PorousFP1D p) (F : Filter ℝ) (hF : Tendsto (sol.f t) F (𝓝 0)) :
        Tendsto (fun x ↦ (sol.f t x) ^ p) F (𝓝 0) := by
      have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow (by linarith [sol.hp])
      rw [← h0]
      exact (Real.continuousAt_rpow_const 0 p (Or.inr (by linarith [sol.hp]))).tendsto.comp hF
    rw [show (fun x ↦ (densityCDF (sol₁.f t) x - densityCDF (sol₂.f t) x) *
          (sol₁.fp_x t x - sol₂.fp_x t x)) =
        fun x ↦ (sol₁.fp_x t x - sol₂.fp_x t x) *
          (densityCDF (sol₁.f t) x - densityCDF (sol₂.f t) x) by ext x; ring,
      show (fun x ↦ (sol₁.f t x - sol₂.f t x) * ((sol₁.f t x) ^ p - (sol₂.f t x) ^ p)) =
        fun x ↦ ((sol₁.f t x) ^ p - (sol₂.f t x) ^ p) * (sol₁.f t x - sol₂.f t x) by
          ext x; ring]
    exact integral_deriv_mul_eq_neg_of_tendsto_zero
      (fun x ↦ (sol₁.hasDerivAt_fp_x t ht1 x).fun_sub (sol₂.hasDerivAt_fp_x t ht2 x))
      (fun x ↦ (sol₁.hasDerivAt_densityCDF_x ht x).fun_sub (sol₂.hasDerivAt_densityCDF_x ht x))
      ((sol₁.continuous_fp_x t ht1).sub (sol₂.continuous_fp_x t ht2)) (hc1.sub hc2)
      (h_int_cdf_fpx.congr (ae_of_all _ fun x ↦ by dsimp only; ring))
      (h_int_diff_fp.congr (ae_of_all _ fun x ↦ by dsimp only; ring))
      (tendsto_mul_cdf_sub_zero_of_tendsto (sol₁.nonneg t ht1) (sol₂.nonneg t ht2)
        (sol₁.integrable t ht1) (sol₂.integrable t ht2) (sol₁.mass_one t ht1)
        (sol₂.mass_one t ht2) (hpow_lim sol₁ atBot (sol₁.tendsto_f_zero t ht1).1)
        (hpow_lim sol₂ atBot (sol₂.tendsto_f_zero t ht2).1))
      (tendsto_mul_cdf_sub_zero_of_tendsto (sol₁.nonneg t ht1) (sol₂.nonneg t ht2)
        (sol₁.integrable t ht1) (sol₂.integrable t ht2) (sol₁.mass_one t ht1)
        (sol₂.mass_one t ht2) (hpow_lim sol₁ atTop (sol₁.tendsto_f_zero t ht1).2)
        (hpow_lim sol₂ atTop (sol₂.tendsto_f_zero t ht2).2))
  have h_ibp2 := integral_x_cdf_sub_f_sub_eq_neg_cramer (sol₁.nonneg t ht1) (sol₂.nonneg t ht2)
    (sol₁.integrable t ht1) (sol₂.integrable t ht2) (sol₁.mass_one t ht1) (sol₂.mass_one t ht2)
    hc1 hc2 (sol₁.integrable_mul_x t ht1) (sol₂.integrable_mul_x t ht2)
  have hrw : (fun x ↦ (densityCDF (sol₁.f t) x - densityCDF (sol₂.f t) x) *
        ((sol₁.fp_x t x + x * sol₁.f t x) - (sol₂.fp_x t x + x * sol₂.f t x))) =
      fun x ↦ (densityCDF (sol₁.f t) x - densityCDF (sol₂.f t) x) *
        (sol₁.fp_x t x - sol₂.fp_x t x) +
        x * (densityCDF (sol₁.f t) x - densityCDF (sol₂.f t) x) *
          (sol₁.f t x - sol₂.f t x) := by ext x; ring
  have hsplit :
      2 * (∫ x, (densityCDF (sol₁.f t) x - densityCDF (sol₂.f t) x) *
          ((sol₁.fp_x t x + x * sol₁.f t x) - (sol₂.fp_x t x + x * sol₂.f t x))) =
        -2 * (∫ x, (sol₁.f t x - sol₂.f t x) * ((sol₁.f t x) ^ p - (sol₂.f t x) ^ p)) -
          cramerDistDensity1D (sol₁.f t) (sol₂.f t) := by
    rw [hrw, integral_add h_int_cdf_fpx h_int_x_cdf_f, mul_add, h_ibp1, h_ibp2]
    ring
  rwa [hsplit] at hd

/-- Exponential Cramér-distance decay `d(f(t), g(t)) ≤ d(f(0), g(0)) e^{-t}` for two solutions of
the 1D porous-medium Fokker–Planck equation with `p > 1`. -/
theorem cramerDist_exp_decay {p : ℝ} (sol₁ sol₂ : PorousFP1D p) {t : ℝ} (ht : 0 ≤ t) :
    cramerDistDensity1D (sol₁.f t) (sol₂.f t) ≤
      cramerDistDensity1D (sol₁.f 0) (sol₂.f 0) * Real.exp (-t) := by
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun r ↦ cramerDistDensity1D (sol₁.f r) (sol₂.f r))
      (-2 * (∫ x, (sol₁.f s x - sol₂.f s x) * ((sol₁.f s x) ^ p - (sol₂.f s x) ^ p)) -
        cramerDistDensity1D (sol₁.f s) (sol₂.f s)) s := fun s hs ↦
    hasDerivAt_cramerDist sol₁ sol₂ hs
  have hle : ∀ s ∈ Ici (0 : ℝ),
      -2 * (∫ x, (sol₁.f s x - sol₂.f s x) * ((sol₁.f s x) ^ p - (sol₂.f s x) ^ p)) -
        cramerDistDensity1D (sol₁.f s) (sol₂.f s) ≤
        -(1 : ℝ) * cramerDistDensity1D (sol₁.f s) (sol₂.f s) := by
    intro s (hs : 0 ≤ s)
    have hnn : 0 ≤ ∫ x, (sol₁.f s x - sol₂.f s x) * ((sol₁.f s x) ^ p - (sol₂.f s x) ^ p) := by
      refine integral_nonneg fun x ↦ ?_
      have h1 := sol₁.nonneg s (by linarith [sol₁.htNeg]) x
      have h2 := sol₂.nonneg s (by linarith [sol₂.htNeg]) x
      rcases le_total (sol₁.f s x) (sol₂.f s x) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (Real.rpow_le_rpow h1 h (by linarith [sol₁.hp])))
      · exact mul_nonneg (sub_nonneg.mpr h)
          (sub_nonneg.mpr (Real.rpow_le_rpow h2 h (by linarith [sol₁.hp])))
    linarith
  simpa using TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hd hle ht

end PorousFP1D

/-- Repaired Barenblatt equilibrium density for `∂_t f = ∂_x(∂_x(f^p) + x f)` (`p > 1`):
`f_∞(x) = (max (C^2 - (p - 1)/(2p) x^2) 0)^{1/(p - 1)}`. -/
def barenblattRepairedDensity (p C x : ℝ) : ℝ :=
  (max (C ^ 2 - (p - 1) / (2 * p) * x ^ 2) 0) ^ (1 / (p - 1))

lemma barenblattRepairedDensity_def (p C x : ℝ) :
    barenblattRepairedDensity p C x =
      (max (C ^ 2 - (p - 1) / (2 * p) * x ^ 2) 0) ^ (1 / (p - 1)) := rfl

/-- On the interior of its support `C^2 - (p - 1)/(2p) x^2 > 0`, the repaired Barenblatt profile
satisfies the stationary flux balance `∂_x(f^p) + x f = 0` identically. -/
theorem barenblattRepairedDensity_stationary {p C x : ℝ} (hp : 1 < p)
    (hx : (p - 1) / (2 * p) * x ^ 2 < C ^ 2) :
    let f := barenblattRepairedDensity p C
    HasDerivAt (fun y ↦ (f y) ^ p) (-(x * f x)) x ∧
      (let fx := -(x / p) * (C ^ 2 - (p - 1) / (2 * p) * x ^ 2) ^ (1 / (p - 1) - 1)
       HasDerivAt f fx x) := by
  intro f
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq : 0 < C ^ 2 - (p - 1) / (2 * p) * x ^ 2 := sub_pos.mpr hx
  have harg : HasDerivAt (fun y : ℝ ↦ C ^ 2 - (p - 1) / (2 * p) * y ^ 2)
      (-((p - 1) / p * x)) x :=
    ((hasDerivAt_const x (C ^ 2)).fun_sub ((hasDerivAt_pow 2 x).const_mul
      ((p - 1) / (2 * p)))).congr_deriv (by ring)
  have hmax : (fun y : ℝ ↦ max (C ^ 2 - (p - 1) / (2 * p) * y ^ 2) 0) =ᶠ[𝓝 x]
      fun y ↦ C ^ 2 - (p - 1) / (2 * p) * y ^ 2 := by
    have hc : Continuous (fun y : ℝ ↦ C ^ 2 - (p - 1) / (2 * p) * y ^ 2) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hq)] with y hy
    exact max_eq_left hy.le
  have hfp_eq : (fun y ↦ (f y) ^ p) =ᶠ[𝓝 x]
      fun y ↦ (C ^ 2 - (p - 1) / (2 * p) * y ^ 2) ^ (p / (p - 1)) := by
    filter_upwards [hmax] with y hy
    dsimp only [f, barenblattRepairedDensity]
    have hy_nn : 0 ≤ C ^ 2 - (p - 1) / (2 * p) * y ^ 2 := (le_max_right _ _).trans_eq hy
    rw [hy, ← Real.rpow_mul hy_nn]; congr 1; field_simp [hp1.ne']
  have h_fp_deriv : HasDerivAt (fun y ↦ (f y) ^ p) (-(x * f x)) x := by
    refine ((harg.rpow_const (p := p / (p - 1)) (Or.inl hq.ne')).congr_of_eventuallyEq
      hfp_eq).congr_deriv ?_
    dsimp only [f, barenblattRepairedDensity]
    rw [max_eq_left hq.le, show p / (p - 1) - 1 = 1 / (p - 1) by field_simp [hp1.ne']; ring]
    field_simp [hp1.ne', hp0.ne']
  have hf_eq : f =ᶠ[𝓝 x] fun y ↦ (C ^ 2 - (p - 1) / (2 * p) * y ^ 2) ^ (1 / (p - 1)) := by
    filter_upwards [hmax] with y hy; dsimp only [f, barenblattRepairedDensity]; rw [hy]
  have hf_deriv : HasDerivAt f
      (-(x / p) * (C ^ 2 - (p - 1) / (2 * p) * x ^ 2) ^ (1 / (p - 1) - 1)) x := by
    refine ((harg.rpow_const (p := 1 / (p - 1)) (Or.inl hq.ne')).congr_of_eventuallyEq
      hf_eq).congr_deriv ?_
    field_simp [hp1.ne', hp0.ne']
  exact ⟨h_fp_deriv, hf_deriv⟩

private lemma barenblatt_four_thirds_eq (C x : ℝ) :
    barenblattRepairedDensity (4 / 3) C x = (max (C ^ 2 - x ^ 2 / 8) 0) ^ 3 := by
  dsimp only [barenblattRepairedDensity]
  rw [show (4 / 3 - 1) / (2 * (4 / 3)) * x ^ 2 = x ^ 2 / 8 by ring,
    show (1 : ℝ) / (4 / 3 - 1) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma hasDerivAt_max_pow_at_root {q : ℝ → ℝ} {d : ℝ} {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hq : q x = 0) (hd : HasDerivAt q d x) :
    HasDerivAt (fun y ↦ (max (q y) 0) ^ k) 0 x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h_slope : Tendsto (slope q x) (𝓝[≠] x) (𝓝 d) := hasDerivAt_iff_tendsto_slope.mp hd
  have h_pow : Tendsto (fun y ↦ |q y - q x| ^ (k - 1)) (𝓝[≠] x) (𝓝 0) := by
    have hc : Tendsto (fun y ↦ |q y - q x| ^ (k - 1)) (𝓝 x) (𝓝 (|q x - q x| ^ (k - 1))) :=
      (((hd.continuousAt.sub continuousAt_const).abs).pow (k - 1)).tendsto
    have h0 : |q x - q x| ^ (k - 1) = 0 := by simp [zero_pow (by omega : k - 1 ≠ 0)]
    rw [h0] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun y ↦ |q y - q x| ^ (k - 1) * ‖slope q x y‖) (𝓝[≠] x) (𝓝 0) := by
    simpa using h_pow.mul h_slope.norm
  have hbd : ∀ᶠ y in 𝓝[≠] x, ‖slope (fun z ↦ (max (q z) 0) ^ k) x y‖ ≤
      |q y - q x| ^ (k - 1) * ‖slope q x y‖ := by
    refine Eventually.of_forall fun y ↦ ?_
    have hmax : max (q y) 0 ≤ |q y| := max_le (le_abs_self _) (abs_nonneg _)
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [slope_def_field, slope_def_field, hq, sub_zero, max_self, zero_pow (by omega : k ≠ 0),
      sub_zero, norm_div, norm_div, Real.norm_of_nonneg (pow_nonneg (le_max_right _ _) _),
      Real.norm_eq_abs, Real.norm_eq_abs]
    calc (max (q y) 0) ^ k / |y - x|
        = (max (q y) 0) ^ (k - 1) * (max (q y) 0 / |y - x|) := by
          conv_lhs => rw [hk_eq, pow_succ, mul_div_assoc]
      _ ≤ |q y| ^ (k - 1) * (|q y| / |y - x|) := by
          gcongr
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd hlim)

private lemma hasDerivAt_barenblatt_max_pow {C : ℝ} (k : ℕ) (hk : 2 ≤ k) (x : ℝ) :
    let q : ℝ → ℝ := fun y ↦ C ^ 2 - y ^ 2 / 8
    HasDerivAt (fun y ↦ (max (q y) 0) ^ k) (-(k : ℝ) / 4 * x * (max (q x) 0) ^ (k - 1)) x := by
  intro q
  have hq_d : ∀ y, HasDerivAt q (-y / 4) y := fun y ↦
    ((hasDerivAt_const y (C ^ 2)).fun_sub ((hasDerivAt_pow 2 y).div_const 8)).congr_deriv
      (by ring)
  have hcont_q : Continuous q := by dsimp only [q]; fun_prop
  rcases lt_trichotomy (q x) 0 with hlt | heq | hgt
  · have hev : (fun y ↦ (max (q y) 0) ^ k) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hcont_q.continuousAt.eventually (gt_mem_nhds hlt)] with y hy
      rw [max_eq_right hy.le, zero_pow (by omega)]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [max_eq_right hlt.le, zero_pow (by omega : k - 1 ≠ 0)]; ring
  · refine (hasDerivAt_max_pow_at_root hk heq (hq_d x)).congr_deriv ?_
    rw [heq, max_self, zero_pow (by omega : k - 1 ≠ 0)]; ring
  · have hev : (fun y ↦ (max (q y) 0) ^ k) =ᶠ[𝓝 x] fun y ↦ (q y) ^ k := by
      filter_upwards [hcont_q.continuousAt.eventually (lt_mem_nhds hgt)] with y hy
      rw [max_eq_left hy.le]
    refine (((hq_d x).pow k).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [max_eq_left hgt.le]; ring

private lemma barenblatt_compact_support_integrable {C : ℝ} (hC : 0 < C) {g : ℝ → ℝ}
    (hc : Continuous g) (hz : ∀ x, C ^ 2 - x ^ 2 / 8 ≤ 0 → g x = 0) :
    Integrable g := by
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(3 * C)) (b := 3 * C))
      fun x hx ↦ ?_)
  by_contra hxI
  have hgt : 3 * C < |x| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hxI
    rcases hxI with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hsq : (3 * C) ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact sq_le_sq' (by linarith) hgt.le
  exact hx (hz x (by nlinarith))

/-- Concrete stationary `PorousFP1D (4 / 3)` instance on `barenblattRepairedDensity (4 / 3) C`
given unit mass `∫ x, barenblattRepairedDensity (4 / 3) C x = 1`. -/
def barenblattStationaryPorousFP1D {C : ℝ} (hC : 0 < C)
    (hC_mass : ∫ x, barenblattRepairedDensity (4 / 3) C x = 1) : PorousFP1D (4 / 3) where
  f _ x := barenblattRepairedDensity (4 / 3) C x
  ft _ _ := 0
  fp_x _ x := -x * (max (C ^ 2 - x ^ 2 / 8) 0) ^ 3
  fp_xx _ x := -(max (C ^ 2 - x ^ 2 / 8) 0) ^ 3 +
    (3 / 4) * x ^ 2 * (max (C ^ 2 - x ^ 2 / 8) 0) ^ 2
  fx _ x := -(3 / 4) * x * (max (C ^ 2 - x ^ 2 / 8) 0) ^ 2
  tNeg := 1
  htNeg := one_pos
  hp := by norm_num
  nonneg _ _ x := by
    dsimp only [barenblattRepairedDensity]; exact Real.rpow_nonneg (le_max_right _ _) _
  integrable _ _ := by
    exact barenblatt_compact_support_integrable hC
      (by simp only [barenblattRepairedDensity]; fun_prop)
      fun x hx ↦ by rw [barenblatt_four_thirds_eq, max_eq_right hx]; norm_num
  mass_one _ _ := hC_mass
  hasDerivAt_t _ _ x := hasDerivAt_const _ _
  hasDerivAt_x _ _ x := by
    rw [show barenblattRepairedDensity (4 / 3) C = fun y ↦ (max (C ^ 2 - y ^ 2 / 8) 0) ^ 3 from
      funext (barenblatt_four_thirds_eq C)]
    refine (hasDerivAt_barenblatt_max_pow (C := C) 3 (by omega) x).congr_deriv ?_; norm_num
  hasDerivAt_fp_x _ _ x := by
    have heq : (fun y ↦ (barenblattRepairedDensity (4 / 3) C y) ^ (4 / 3 : ℝ)) =
        fun y ↦ (max (C ^ 2 - y ^ 2 / 8) 0) ^ (4 : ℕ) := by
      ext y
      rw [barenblatt_four_thirds_eq C y, ← Real.rpow_natCast, ← Real.rpow_mul (le_max_right _ _)]
      norm_num
    rw [heq]
    refine (hasDerivAt_barenblatt_max_pow (C := C) 4 (by omega) x).congr_deriv ?_; norm_num
  hasDerivAt_fp_xx _ _ x := by
    have hd := ((hasDerivAt_id' x).fun_neg).fun_mul
      (hasDerivAt_barenblatt_max_pow (C := C) 3 (by omega) x)
    refine hd.congr_deriv ?_
    norm_num; ring
  continuous_fx _ _ := by fun_prop
  continuous_fp_x _ _ := by fun_prop
  continuous_fp_xx _ _ := by fun_prop
  integrable_ft _ _ := integrable_zero _ _ _
  integrable_fp_x _ _ := by
    exact barenblatt_compact_support_integrable hC (by fun_prop) fun x hx ↦ by
      rw [max_eq_right hx]; norm_num
  integrable_mul_x _ _ := by
    exact barenblatt_compact_support_integrable hC
      (by simp only [barenblattRepairedDensity]; fun_prop) fun x hx ↦ by
      rw [barenblatt_four_thirds_eq, max_eq_right hx]; norm_num
  pde _ _ x := by rw [barenblatt_four_thirds_eq]; ring
  loc_dom_ft _ _ := ⟨1, one_pos, fun _ ↦ 0, integrable_zero _ _ _,
    fun _ _ ↦ by dsimp only [barenblattRepairedDensity]; fun_prop,
    fun _ _ ↦ aestronglyMeasurable_zero, ae_of_all _ fun _ _ _ ↦ by simp,
    ae_of_all _ fun x t _ ↦ hasDerivAt_const t (barenblattRepairedDensity (4 / 3) C x)⟩
  loc_dom_flux _ _ := ⟨1, one_pos, fun _ ↦ 0, integrable_zero _ _ _,
    ae_of_all _ fun x _ _ ↦ by
      rw [barenblatt_four_thirds_eq,
        show -x * max (C ^ 2 - x ^ 2 / 8) 0 ^ 3 + x * max (C ^ 2 - x ^ 2 / 8) 0 ^ 3 = 0 by ring,
        norm_zero]⟩
  tendsto_flux_zero _ _ := by
    have h0 : ∀ x, -x * (max (C ^ 2 - x ^ 2 / 8) 0) ^ 3 +
        x * barenblattRepairedDensity (4 / 3) C x = 0 := fun x ↦ by
      rw [barenblatt_four_thirds_eq]; ring
    simp_rw [h0]; exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  tendsto_f_zero _ _ := by
    have h0 : ∀ᶠ x in atBot, barenblattRepairedDensity (4 / 3) C x = 0 := by
      filter_upwards [eventually_lt_atBot (-(3 * C))] with x hx
      rw [barenblatt_four_thirds_eq, max_eq_right (by nlinarith)]; norm_num
    have h1 : ∀ᶠ x in atTop, barenblattRepairedDensity (4 / 3) C x = 0 := by
      filter_upwards [eventually_gt_atTop (3 * C)] with x hx
      rw [barenblatt_four_thirds_eq, max_eq_right (by nlinarith)]; norm_num
    exact ⟨(tendsto_const_nhds (x := (0 : ℝ))).congr' (h0.mono fun _ hx ↦ hx.symm),
      (tendsto_const_nhds (x := (0 : ℝ))).congr' (h1.mono fun _ hx ↦ hx.symm)⟩

/-- Exact total mass `∫ x, barenblattRepairedDensity (4 / 3) C x = (64 √2 / 35) * C^7` for
`C > 0`. -/
theorem barenblattRepairedDensity_four_thirds_integral {C : ℝ} (hC : 0 < C) :
    ∫ x, barenblattRepairedDensity (4 / 3) C x = 64 * Real.sqrt 2 / 35 * C ^ 7 := by
  set R := 2 * Real.sqrt 2 * C
  have hR : 0 < R := by positivity
  have hR2 : R ^ 2 = 8 * C ^ 2 := by
    dsimp only [R]
    calc (2 * Real.sqrt 2 * C) ^ 2 = 4 * (Real.sqrt 2) ^ 2 * C ^ 2 := by ring
      _ = 4 * 2 * C ^ 2 := by rw [Real.sq_sqrt zero_le_two]
      _ = 8 * C ^ 2 := by ring
  have h_compl : ∀ x ∉ Ioc (-R) R, barenblattRepairedDensity (4 / 3) C x = 0 := fun x hx ↦ by
    have hle : C ^ 2 - x ^ 2 / 8 ≤ 0 := by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
      have hsq : R ^ 2 ≤ x ^ 2 := by rcases hx with h | h <;> nlinarith
      nlinarith [hR2]
    rw [barenblatt_four_thirds_eq, max_eq_right hle]; norm_num
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_compl,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have h_eq : EqOn (barenblattRepairedDensity (4 / 3) C)
      (fun x ↦ C ^ 6 - 3 / 8 * C ^ 4 * x ^ 2 + 3 / 64 * C ^ 2 * x ^ 4 - 1 / 512 * x ^ 6)
      (Set.uIcc (-R) R) := fun x hx ↦ by
    rw [Set.uIcc_of_le (by linarith : -R ≤ R)] at hx
    have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [hx.1, hx.2]
    rw [barenblatt_four_thirds_eq, max_eq_left (by nlinarith [hR2])]; ring
  rw [intervalIntegral.integral_congr h_eq]
  have hd : ∀ x ∈ Set.uIcc (-R) R,
      HasDerivAt (fun y : ℝ ↦ C ^ 6 * y - 1 / 8 * C ^ 4 * y ^ 3 +
          3 / 320 * C ^ 2 * y ^ 5 - 1 / 3584 * y ^ 7)
        (C ^ 6 - 3 / 8 * C ^ 4 * x ^ 2 + 3 / 64 * C ^ 2 * x ^ 4 - 1 / 512 * x ^ 6) x := by
    intro x _
    have h1 := ((hasDerivAt_id x : HasDerivAt (fun y : ℝ ↦ y) 1 x).const_mul (C ^ 6)).fun_sub
      ((hasDerivAt_pow 3 x).const_mul (1 / 8 * C ^ 4))
    have h2 := (h1.fun_add ((hasDerivAt_pow 5 x).const_mul (3 / 320 * C ^ 2))).fun_sub
      ((hasDerivAt_pow 7 x).const_mul (1 / 3584 : ℝ))
    refine h2.congr_deriv ?_; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ ↦ C ^ 6 - 3 / 8 * C ^ 4 * x ^ 2 +
      3 / 64 * C ^ 2 * x ^ 4 - 1 / 512 * x ^ 6).intervalIntegrable (-R) R)]
  have hR4 : R ^ 4 = 64 * C ^ 4 := by calc R ^ 4 = (R ^ 2) ^ 2 := by ring
    _ = 64 * C ^ 4 := by rw [hR2]; ring
  have hR6 : R ^ 6 = 512 * C ^ 6 := by calc R ^ 6 = (R ^ 2) ^ 3 := by ring
    _ = 512 * C ^ 6 := by rw [hR2]; ring
  calc (C ^ 6 * R - 1 / 8 * C ^ 4 * R ^ 3 + 3 / 320 * C ^ 2 * R ^ 5 - 1 / 3584 * R ^ 7) -
        (C ^ 6 * (-R) - 1 / 8 * C ^ 4 * (-R) ^ 3 + 3 / 320 * C ^ 2 * (-R) ^ 5 -
          1 / 3584 * (-R) ^ 7)
      = 2 * (C ^ 6 * R - 1 / 8 * C ^ 4 * (R * R ^ 2) + 3 / 320 * C ^ 2 * (R * R ^ 4) -
          1 / 3584 * (R * R ^ 6)) := by ring
    _ = 2 * (C ^ 6 * R - 1 / 8 * C ^ 4 * (R * (8 * C ^ 2)) +
          3 / 320 * C ^ 2 * (R * (64 * C ^ 4)) - 1 / 3584 * (R * (512 * C ^ 6))) := by
        rw [hR2, hR4, hR6]
    _ = 64 * Real.sqrt 2 / 35 * C ^ 7 := by dsimp only [R]; ring

/-- Unit-mass Barenblatt radius parameter `C = (35 / (64 √2))^{1/7}` for `p = 4 / 3`. -/
def barenblattUnitMassC : ℝ :=
  (35 / (64 * Real.sqrt 2)) ^ ((1 : ℝ) / 7)

lemma barenblattUnitMassC_pos : 0 < barenblattUnitMassC := by
  dsimp only [barenblattUnitMassC]; positivity

/-- Concrete unconditional stationary `PorousFP1D (4 / 3)` instance normalized to unit mass. -/
def barenblattStationaryPorousFP1D_unitMass : PorousFP1D (4 / 3) :=
  barenblattStationaryPorousFP1D barenblattUnitMassC_pos <| by
    rw [barenblattRepairedDensity_four_thirds_integral barenblattUnitMassC_pos]
    have hpow : barenblattUnitMassC ^ 7 = 35 / (64 * Real.sqrt 2) := by
      dsimp only [barenblattUnitMassC]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hpow]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']

/-- Counterexample refuting the unrescaled source Barenblatt profile: for `p = 2` and any `C > 0`,
`g(x) = (C^2 - x^2)^{1/(p - 1)} = C^2 - x^2` fails both the stationary flux balance
`∂_x(g^2) + x g = 0` and the stationary PDE `∂_x(∂_x(g^2) + x g) = 0` at `x = C / 2` (with
derivative `-3 C^2 / 4 ≠ 0`), and becomes strictly negative (`-3 C^2 < 0`) outside `|x| ≤ C`. -/
theorem barenblattErratum_counterexample {C : ℝ} (hC : 0 < C) :
    let g := fun x : ℝ ↦ (C ^ 2 - x ^ 2) ^ (1 / ((2 : ℝ) - 1))
    HasDerivAt (fun x : ℝ ↦ deriv (fun y ↦ (g y) ^ (2 : ℝ)) x + x * g x)
      (-(3 : ℝ) / 4 * C ^ 2) (C / 2) ∧
      deriv (fun x : ℝ ↦ deriv (fun y ↦ (g y) ^ (2 : ℝ)) x + x * g x) (C / 2) ≠ 0 ∧
      deriv (fun y ↦ (g y) ^ (2 : ℝ)) (C / 2) + (C / 2) * g (C / 2) ≠ 0 ∧
      g (2 * C) < 0 := by
  intro g
  have hg_eq : g = fun x : ℝ ↦ C ^ 2 - x ^ 2 := by
    ext x; dsimp only [g]; rw [show (1 : ℝ) / (2 - 1) = 1 by norm_num, Real.rpow_one]
  have hg2 : (fun x : ℝ ↦ (g x) ^ (2 : ℝ)) = fun x : ℝ ↦ (C ^ 2 - x ^ 2) ^ 2 := by
    ext x; rw [hg_eq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_deriv_g2 : ∀ x, HasDerivAt (fun y ↦ (g y) ^ (2 : ℝ)) (-4 * C ^ 2 * x + 4 * x ^ 3) x := by
    intro x; rw [hg2]
    refine (((hasDerivAt_const x (C ^ 2)).fun_sub (hasDerivAt_pow 2 x)).fun_pow 2).congr_deriv ?_
    norm_num; ring
  have hflux_eq : (fun x : ℝ ↦ deriv (fun y ↦ (g y) ^ (2 : ℝ)) x + x * g x) =
      fun x ↦ -3 * C ^ 2 * x + 3 * x ^ 3 := by
    ext x; rw [(h_deriv_g2 x).deriv, hg_eq]; ring
  have h_pde_deriv : HasDerivAt (fun x : ℝ ↦ deriv (fun y ↦ (g y) ^ (2 : ℝ)) x + x * g x)
      (-(3 : ℝ) / 4 * C ^ 2) (C / 2) := by
    rw [hflux_eq]
    refine (((hasDerivAt_id (C / 2) : HasDerivAt (fun y : ℝ ↦ y) 1 (C / 2)).const_mul
      (-3 * C ^ 2)).fun_add ((hasDerivAt_pow 3 (C / 2)).const_mul 3)).congr_deriv ?_
    norm_num; ring
  refine ⟨h_pde_deriv, ?_, ?_, ?_⟩
  · rw [h_pde_deriv.deriv]; nlinarith [sq_pos_of_pos hC]
  · rw [(h_deriv_g2 (C / 2)).deriv, hg_eq]
    rw [show (-4 * C ^ 2 * (C / 2) + 4 * (C / 2) ^ 3) +
        C / 2 * (C ^ 2 - (C / 2) ^ 2) = -(9 : ℝ) / 8 * C ^ 3 by ring]
    nlinarith [pow_pos hC 3]
  · rw [hg_eq]; nlinarith [sq_pos_of_pos hC]


end

end Papers.arxiv_2510_09123
