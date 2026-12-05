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

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2510_09123.EnergyDistance
public import Papers.arxiv_2510_09123.KernelIBP
public import Papers.arxiv_2510_09123.NegOrderEnergy

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Multidimensional Linear Fokker–Planck Equation and Energy Dissipation

This module exports the negative-order energy distance
(`Papers/arxiv_2510_09123/NegOrderEnergy.lean`) and singular-kernel slice integration by parts
(`Papers/arxiv_2510_09123/KernelIBP.lean`), and formalizes the energy-distance evolution theorems
from Section 4 of Auricchio and Toscani, *"Energy distance and evolution problems: a promising tool
for kinetic equations"* (`arXiv:2510.09123`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_09123.LinearDriftSol`, `Papers.arxiv_2510_09123.HeatEquationSol`,
  `Papers.arxiv_2510_09123.LinearFokkerPlanckND`: regular classical probability-density
  solutions to the linear drift equation `∂_t f = ∇ · (x f)`, the heat equation `∂_t f = Δf`,
  and the full multidimensional Fokker–Planck equation `∂_t f = Δf + ∇ · (x f)`.
* `Papers.arxiv_2510_09123.hasDerivAt_energyDistDensity`,
  `Papers.arxiv_2510_09123.LinearDriftSol.hasDerivAt_energyDist`,
  `Papers.arxiv_2510_09123.LinearDriftSol.energyDist_exp_decay`,
  `Papers.arxiv_2510_09123.HeatEquationSol.hasDerivAt_energyDist`,
  `Papers.arxiv_2510_09123.LinearFokkerPlanckND.hasDerivAt_energyDist`,
  `Papers.arxiv_2510_09123.LinearFokkerPlanckND.energyDist_exp_decay`: exact energy-distance
  dissipation identities and exponential decay `E_α(f(t), g(t)) ≤ E_α(f(0), g(0)) e^{-α t}`.
* `Papers.arxiv_2510_09123.gaussianEquilibriumND`,
  `Papers.arxiv_2510_09123.gaussianEquilibriumND_stationary`: stationary unit-variance Gaussian
  `f_∞(x) = (2π)^{-n/2} exp(-‖x‖²/2)`.

## Source correspondence

- `Energy-RM.tex`, Section 4 (`\label{sec:RN}`, lines 468–552):
  - Eq. `(4.1)`–`(4.3)`: `LinearFokkerPlanckND`,
    `LinearDriftSol`, `HeatEquationSol`.
  - Eq. `(4.4)`: `hasDerivAt_energyDistDensity`.
  - Eq. `(4.5)`–`(4.7)`:
    `LinearDriftSol.hasDerivAt_energyDist`, `LinearDriftSol.energyDist_exp_decay`.
  - Eq. `(4.8)`–`(4.9)`: `HeatEquationSol.hasDerivAt_energyDist`.
  - Eq. `(4.15)`: `LinearFokkerPlanckND.hasDerivAt_energyDist`,
    `LinearFokkerPlanckND.energyDist_exp_decay`, `gaussianEquilibriumND`,
    `gaussianEquilibriumND_stationary`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Metric Set Filter InnerProductSpace Laplacian
open scoped Real ENNReal RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2510_09123

noncomputable section

section PDEEvolutionND

/-- A regular classical probability-density solution family `f(t, x)` to the linear drift equation
`∂_t f = ∇ · (x f)` (`= n f + ⟪x, ∇f⟫`) on `E`. -/
structure LinearDriftSol (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] where
  /-- Probability density function `f(t, x)` at time `t` and spatial point `x`. -/
  f : ℝ → E → ℝ
  /-- Partial time derivative `∂_t f(t, x)`. -/
  ft : ℝ → E → ℝ
  /-- Spatial Fréchet derivative `Df(t, x)` with respect to `x`. -/
  fx : ℝ → E → (E →L[ℝ] ℝ)
  nonneg : ∀ t ≥ 0, ∀ x, 0 ≤ f t x
  integrable : ∀ t ≥ 0, Integrable (f t)
  mass_one : ∀ t ≥ 0, ∫ x, f t x = 1
  hasDerivAt_t : ∀ t ≥ 0, ∀ x, HasDerivAt (fun s ↦ f s x) (ft t x) t
  hasFDerivAt_x : ∀ t ≥ 0, ∀ x, HasFDerivAt (f t) (fx t x) x
  continuous_fx : ∀ t ≥ 0, Continuous (fx t)
  integrable_ft : ∀ t ≥ 0, Integrable (ft t)
  bounded_mul_norm : ∀ t ≥ 0, ∃ M : ℝ, ∀ x : E, (1 + ‖x‖) * |f t x| ≤ M
  loc_dom_ft : ∀ t₀ ≥ 0, ∃ ε > 0, ∃ B : E → ℝ,
    Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * B x) ∧
    (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (f t) volume) ∧
    (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (ft t) volume) ∧
    (∀ x : E, ∀ t ∈ Metric.ball t₀ ε, |f t x| ≤ B x ∧ |ft t x| ≤ B x) ∧
    (∀ x : E, ∀ t ∈ Metric.ball t₀ ε, HasDerivAt (fun s ↦ f s x) (ft t x) t)
  pde : ∀ t ≥ 0, ∀ x, ft t x = (Module.finrank ℝ E : ℝ) * f t x + fx t x x

/-- A regular classical probability-density solution family `f(t, x)` to the heat equation
`∂_t f = Δf` on `E`. -/
structure HeatEquationSol (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] where
  /-- Probability density function `f(t, x)` at time `t` and spatial point `x`. -/
  f : ℝ → E → ℝ
  /-- Partial time derivative `∂_t f(t, x)`. -/
  ft : ℝ → E → ℝ
  nonneg : ∀ t ≥ 0, ∀ x, 0 ≤ f t x
  integrable : ∀ t ≥ 0, Integrable (f t)
  mass_one : ∀ t ≥ 0, ∫ x, f t x = 1
  contDiff_x : ∀ t ≥ 0, ContDiff ℝ 2 (f t)
  /-- Spatial integrability of the first Fréchet derivative `Df(t, ·)`. -/
  integrable_fderiv : ∀ t ≥ 0, Integrable (fderiv ℝ (f t))
  /-- Spatial integrability of the second iterated Fréchet derivative `D²f(t, ·)`. -/
  integrable_iteratedFDeriv_two : ∀ t ≥ 0, Integrable (iteratedFDeriv ℝ 2 (f t))
  hasDerivAt_t : ∀ t ≥ 0, ∀ x, HasDerivAt (fun s ↦ f s x) (ft t x) t
  integrable_ft : ∀ t ≥ 0, Integrable (ft t)
  bounded : ∀ t ≥ 0, ∃ M : ℝ, ∀ x : E, |f t x| ≤ M
  loc_dom_ft : ∀ t₀ ≥ 0, ∃ ε > 0, ∃ B : E → ℝ,
    Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * B x) ∧
    (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (f t) volume) ∧
    (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (ft t) volume) ∧
    (∀ x : E, ∀ t ∈ Metric.ball t₀ ε, |f t x| ≤ B x ∧ |ft t x| ≤ B x) ∧
    (∀ x : E, ∀ t ∈ Metric.ball t₀ ε, HasDerivAt (fun s ↦ f s x) (ft t x) t)
  pde : ∀ t ≥ 0, ∀ x, ft t x = Δ (f t) x

/-- A regular classical probability-density solution family `f(t, x)` to the multidimensional
linear Fokker–Planck equation `∂_t f = Δf + ∇ · (x f)` (`= Δf + n f + ⟪x, ∇f⟫`) on `E`. -/
structure LinearFokkerPlanckND (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] where
  /-- Probability density function `f(t, x)` at time `t` and spatial point `x`. -/
  f : ℝ → E → ℝ
  /-- Partial time derivative `∂_t f(t, x)`. -/
  ft : ℝ → E → ℝ
  /-- Spatial Fréchet derivative `Df(t, x)` with respect to `x`. -/
  fx : ℝ → E → (E →L[ℝ] ℝ)
  nonneg : ∀ t ≥ 0, ∀ x, 0 ≤ f t x
  integrable : ∀ t ≥ 0, Integrable (f t)
  mass_one : ∀ t ≥ 0, ∫ x, f t x = 1
  contDiff_x : ∀ t ≥ 0, ContDiff ℝ 2 (f t)
  hasDerivAt_t : ∀ t ≥ 0, ∀ x, HasDerivAt (fun s ↦ f s x) (ft t x) t
  hasFDerivAt_x : ∀ t ≥ 0, ∀ x, HasFDerivAt (f t) (fx t x) x
  continuous_fx : ∀ t ≥ 0, Continuous (fx t)
  integrable_ft : ∀ t ≥ 0, Integrable (ft t)
  bounded_mul_norm : ∀ t ≥ 0, ∃ M : ℝ, ∀ x : E, (1 + ‖x‖) * |f t x| ≤ M
  integrable_norm_sq_laplacian : ∀ t ≥ 0, Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * |Δ (f t) x|)
  loc_dom_ft : ∀ t₀ ≥ 0, ∃ ε > 0, ∃ B : E → ℝ,
    Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * B x) ∧
    (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (f t) volume) ∧
    (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (ft t) volume) ∧
    (∀ x : E, ∀ t ∈ Metric.ball t₀ ε, |f t x| ≤ B x ∧ |ft t x| ≤ B x) ∧
    (∀ x : E, ∀ t ∈ Metric.ball t₀ ε, HasDerivAt (fun s ↦ f s x) (ft t x) t)
  pde : ∀ t ≥ 0, ∀ x, ft t x = Δ (f t) x + (Module.finrank ℝ E : ℝ) * f t x + fx t x x

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_B_and_rpow {B : E → ℝ} {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    (hB : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * B x)) :
    Integrable B ∧ Integrable (fun x : E ↦ ‖x‖ ^ α * B x) := by
  have hB_m : AEStronglyMeasurable B volume := by
    have heq : B = fun x : E ↦ ((1 + ‖x‖ ^ 2) * B x) * (1 + ‖x‖ ^ 2)⁻¹ := by
      ext x
      have hpos : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    rw [heq]
    exact hB.aestronglyMeasurable.mul (by fun_prop)
  have hB_int : Integrable B := by
    refine hB.mono hB_m (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [sq_nonneg ‖x‖])
  have hB_α : Integrable (fun x : E ↦ ‖x‖ ^ α * B x) := by
    refine hB.mono ((continuous_norm.rpow_const fun _ ↦ Or.inr hα0).aestronglyMeasurable.mul hB_m)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_nonneg (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)]
    have hpow : ‖x‖ ^ α ≤ 1 + ‖x‖ ^ 2 := by
      rcases le_total ‖x‖ 1 with hle | hle
      · exact (Real.rpow_le_one (norm_nonneg _) hle hα0).trans (by linarith [sq_nonneg ‖x‖])
      · have hle2 : ‖x‖ ^ α ≤ ‖x‖ ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hle hα2
        rw [Real.rpow_two] at hle2
        linarith
    exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
  exact ⟨hB_int, hB_α⟩

private lemma integrable_kernel_mul_prod_of_dom {u v B₁ B₂ : E → ℝ}
    {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    (hu_m : AEStronglyMeasurable u volume) (hv_m : AEStronglyMeasurable v volume)
    (hB₁ : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * B₁ x))
    (hB₂ : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * B₂ x))
    (hu : ∀ x : E, |u x| ≤ B₁ x) (hv : ∀ x : E, |v x| ≤ B₂ x) :
    Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ α * (u p.1 * v p.2)) := by
  obtain ⟨hB₁_int, hB₁_α⟩ := integrable_B_and_rpow hα0 hα2 hB₁
  obtain ⟨hB₂_int, hB₂_α⟩ := integrable_B_and_rpow hα0 hα2 hB₂
  rw [Measure.volume_eq_prod E E]
  have hbound : Integrable (fun p : E × E ↦ (2 : ℝ) ^ α *
      ((‖p.1‖ ^ α * B₁ p.1) * B₂ p.2 + B₁ p.1 * (‖p.2‖ ^ α * B₂ p.2)))
      (volume.prod volume) :=
    ((hB₁_α.mul_prod hB₂_int).add (hB₁_int.mul_prod hB₂_α)).const_mul ((2 : ℝ) ^ α)
  have hm : AEStronglyMeasurable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ α * (u p.1 * v p.2))
      (volume.prod volume) :=
    ((continuous_fst.sub continuous_snd).norm.rpow_const
      fun _ ↦ Or.inr hα0).aestronglyMeasurable.mul (hu_m.comp_fst.mul hv_m.comp_snd)
  refine hbound.mono' hm (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have htri : ‖p.1 - p.2‖ ^ α ≤ (2 : ℝ) ^ α * (‖p.1‖ ^ α + ‖p.2‖ ^ α) := by
    have h2 : ‖p.1 - p.2‖ ≤ 2 * max ‖p.1‖ ‖p.2‖ := by
      calc ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le p.1 p.2
        _ ≤ max ‖p.1‖ ‖p.2‖ + max ‖p.1‖ ‖p.2‖ :=
            add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max ‖p.1‖ ‖p.2‖ := by ring
    calc ‖p.1 - p.2‖ ^ α ≤ (2 * max ‖p.1‖ ‖p.2‖) ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) h2 hα0
      _ = (2 : ℝ) ^ α * (max ‖p.1‖ ‖p.2‖) ^ α :=
          Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg _))
      _ ≤ (2 : ℝ) ^ α * (‖p.1‖ ^ α + ‖p.2‖ ^ α) := by
          gcongr
          rcases le_total ‖p.1‖ ‖p.2‖ with h | h
          · rw [max_eq_right h]
            exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) α)
          · rw [max_eq_left h]
            exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) α)
  have h1 : 0 ≤ B₁ p.1 := (abs_nonneg _).trans (hu p.1)
  have h2 : 0 ≤ B₂ p.2 := (abs_nonneg _).trans (hv p.2)
  calc ‖p.1 - p.2‖ ^ α * (|u p.1| * |v p.2|)
      ≤ ((2 : ℝ) ^ α * (‖p.1‖ ^ α + ‖p.2‖ ^ α)) * (B₁ p.1 * B₂ p.2) :=
        mul_le_mul htri (mul_le_mul (hu p.1) (hv p.2) (abs_nonneg _) h1) (by positivity)
          (by positivity)
    _ = (2 : ℝ) ^ α *
          ((‖p.1‖ ^ α * B₁ p.1) * B₂ p.2 + B₁ p.1 * (‖p.2‖ ^ α * B₂ p.2)) := by ring

private lemma integrable_drift_symm_kernel (hn : 1 ≤ Module.finrank ℝ E)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {h : E → ℝ}
    (hm : AEStronglyMeasurable h volume)
    (hh_bd : ∃ M : ℝ, ∀ x : E, (1 + ‖x‖) * |h x| ≤ M)
    (hh_mom : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * |h x|)) :
    Integrable (fun p : E × E ↦
      ‖p.1 - p.2‖ ^ (α - 2) * ⟪p.1, p.1 - p.2⟫_ℝ * (h p.1 * h p.2)) := by
  have hm_all : AEStronglyMeasurable (fun p : E × E ↦
      ‖p.1 - p.2‖ ^ (α - 2) * ⟪p.1, p.1 - p.2⟫_ℝ * (h p.1 * h p.2)) volume :=
    ((((continuous_fst.sub continuous_snd).norm.measurable.pow_const _).mul
      (continuous_fst.inner
        (continuous_fst.sub continuous_snd)).measurable).aestronglyMeasurable).mul
      (hm.comp_fst.mul hm.comp_snd)
  obtain ⟨M, hM⟩ := hh_bd
  have hM0 : 0 ≤ M := (mul_nonneg (by positivity) (abs_nonneg (h 0))).trans (hM 0)
  have hh_int : Integrable h := by
    refine hh_mom.mono' hm (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [sq_nonneg ‖x‖])
  rcases le_or_gt 1 α with hα1 | hα1
  · have hm_int : Integrable (fun x : E ↦ (1 + ‖x‖) * |h x|) := by
      refine (hh_mom.const_mul 2).mono'
        ((continuous_const.add continuous_norm).aestronglyMeasurable.mul hm.norm)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
      have h1x : 1 + ‖x‖ ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - 1)]
      calc (1 + ‖x‖) * |h x| ≤ (2 * (1 + ‖x‖ ^ 2)) * |h x| :=
            mul_le_mul_of_nonneg_right h1x (abs_nonneg _)
        _ = 2 * ((1 + ‖x‖ ^ 2) * |h x|) := by ring
    rw [Measure.volume_eq_prod E E]
    have hbd : Integrable (fun p : E × E ↦
        2 * (((1 + ‖p.1‖ ^ 2) * |h p.1|) * ((1 + ‖p.2‖) * |h p.2|))) (volume.prod volume) :=
      (hh_mom.mul_prod hm_int).const_mul 2
    refine hbd.mono' (by simpa [Measure.volume_eq_prod] using hm_all) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_mul]
    have hpow : ‖p.1 - p.2‖ ^ (α - 2) * |⟪p.1, p.1 - p.2⟫_ℝ| ≤
        (1 + ‖p.1 - p.2‖) * ‖p.1‖ := by
      by_cases hp : p.1 = p.2
      · rw [hp]; simp
      · have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
        have h_up : ‖p.1 - p.2‖ ^ (α - 1) ≤ 1 + ‖p.1 - p.2‖ := by
          rcases le_total ‖p.1 - p.2‖ 1 with hle | hle
          · exact le_add_of_le_of_nonneg (Real.rpow_le_one (norm_nonneg _) hle (by linarith))
              (norm_nonneg _)
          · exact le_add_of_nonneg_of_le zero_le_one
              (Real.rpow_le_self_of_one_le hle (by linarith))
        calc ‖p.1 - p.2‖ ^ (α - 2) * |⟪p.1, p.1 - p.2⟫_ℝ|
            ≤ ‖p.1 - p.2‖ ^ (α - 2) * (‖p.1‖ * ‖p.1 - p.2‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm p.1 (p.1 - p.2))
                (Real.rpow_nonneg hpos.le _)
          _ = (‖p.1 - p.2‖ ^ (α - 2) * ‖p.1 - p.2‖ ^ (1 : ℝ)) * ‖p.1‖ := by
              rw [Real.rpow_one]; ring
          _ = ‖p.1 - p.2‖ ^ (α - 1) * ‖p.1‖ := by rw [← Real.rpow_add hpos]; ring_nf
          _ ≤ (1 + ‖p.1 - p.2‖) * ‖p.1‖ := mul_le_mul_of_nonneg_right h_up (norm_nonneg _)
    have hn_le : (1 + ‖p.1 - p.2‖) * ‖p.1‖ ≤ 2 * (1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖) := by
      have ht : ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le p.1 p.2
      nlinarith [sq_nonneg (‖p.1‖ - 1), norm_nonneg p.1, norm_nonneg p.2,
        mul_nonneg (sq_nonneg ‖p.1‖) (norm_nonneg p.2)]
    calc ‖p.1 - p.2‖ ^ (α - 2) * |⟪p.1, p.1 - p.2⟫_ℝ| * (|h p.1| * |h p.2|)
        ≤ (1 + ‖p.1 - p.2‖) * ‖p.1‖ * (|h p.1| * |h p.2|) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ (2 * (1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖)) * (|h p.1| * |h p.2|) :=
          mul_le_mul_of_nonneg_right hn_le (by positivity)
      _ = 2 * (((1 + ‖p.1‖ ^ 2) * |h p.1|) * ((1 + ‖p.2‖) * |h p.2|)) := by ring
  · have h_xh : Integrable (fun x : E ↦ ‖x‖ * |h x|) := by
      refine hh_mom.mono' (continuous_norm.aestronglyMeasurable.mul hm.norm)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖x‖ - 1)]) (abs_nonneg _)
    have hh_abs : Integrable (fun y : E ↦ |h y|) :=
      hh_int.norm.congr (ae_of_all _ fun y ↦ Real.norm_eq_abs (h y))
    have hbd_h : ∃ M' : ℝ, ∀ y : E, |(|h y|)| ≤ M' := ⟨M, fun y ↦ by
      rw [abs_abs]
      exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [norm_nonneg y])).trans (hM y)⟩
    have hn1 : -(Module.finrank ℝ E : ℝ) < α - 1 := by
      have : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
      linarith
    have h_dom := integrable_norm_sub_rpow_mul_prod_of_nonpos (s := α - 1) hn1 (by linarith)
      h_xh hh_abs hbd_h
    refine h_dom.mono' hm_all (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (p.1 - p.2)) _), abs_mul]
    by_cases hp : p.1 = p.2
    · have hz : ‖p.2 - p.2‖ ^ (α - 2) * |⟪p.2, p.2 - p.2⟫_ℝ| * (|h p.2| * |h p.2|) = 0 := by simp
      rw [hp, hz]; positivity
    · have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
      calc ‖p.1 - p.2‖ ^ (α - 2) * |⟪p.1, p.1 - p.2⟫_ℝ| * (|h p.1| * |h p.2|)
          ≤ ‖p.1 - p.2‖ ^ (α - 2) * (‖p.1‖ * ‖p.1 - p.2‖) * (|h p.1| * |h p.2|) := by
            gcongr; exact abs_real_inner_le_norm p.1 (p.1 - p.2)
        _ = (‖p.1 - p.2‖ ^ (α - 2) * ‖p.1 - p.2‖ ^ (1 : ℝ)) * (‖p.1‖ * |h p.1| * |h p.2|) := by
            rw [Real.rpow_one]; ring
        _ = ‖p.1 - p.2‖ ^ (α - 1) * (‖p.1‖ * |h p.1| * |h p.2|) := by
            rw [← Real.rpow_add hpos]; ring_nf

/-- Differentiation of `t ↦ energyDistDensity α (f₁ t) (f₂ t)` for two evolving families with
local integrable second-moment bounds:
`d/dt E_α(f₁(t), f₂(t)) = - ∫ ‖x - y‖^α (f₁(y) - f₂(y)) ∂_t(f₁(x) - f₂(x)) dx dy
  - ∫ ‖x - y‖^α (f₁(x) - f₂(x)) ∂_t(f₁(y) - f₂(y)) dx dy`. -/
theorem hasDerivAt_energyDistDensity
    {f₁ f₂ ft₁ ft₂ : ℝ → E → ℝ} {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) {t₀ : ℝ}
    (hloc₁ : ∃ ε > 0, ∃ B : E → ℝ,
      Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * B x) ∧
      (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (f₁ t) volume) ∧
      (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (ft₁ t) volume) ∧
      (∀ x : E, ∀ t ∈ Metric.ball t₀ ε, |f₁ t x| ≤ B x ∧ |ft₁ t x| ≤ B x) ∧
      (∀ x : E, ∀ t ∈ Metric.ball t₀ ε, HasDerivAt (fun s ↦ f₁ s x) (ft₁ t x) t))
    (hloc₂ : ∃ ε > 0, ∃ B : E → ℝ,
      Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * B x) ∧
      (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (f₂ t) volume) ∧
      (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (ft₂ t) volume) ∧
      (∀ x : E, ∀ t ∈ Metric.ball t₀ ε, |f₂ t x| ≤ B x ∧ |ft₂ t x| ≤ B x) ∧
      (∀ x : E, ∀ t ∈ Metric.ball t₀ ε, HasDerivAt (fun s ↦ f₂ s x) (ft₂ t x) t)) :
    HasDerivAt (fun s ↦ energyDistDensity α (f₁ s) (f₂ s))
      (-(∫ p : E × E, ‖p.1 - p.2‖ ^ α * (f₁ t₀ p.2 - f₂ t₀ p.2) * (ft₁ t₀ p.1 - ft₂ t₀ p.1)) -
        (∫ p : E × E, ‖p.1 - p.2‖ ^ α * (f₁ t₀ p.1 - f₂ t₀ p.1) * (ft₁ t₀ p.2 - ft₂ t₀ p.2)))
      t₀ := by
  obtain ⟨ε₁, hε₁, B₁, hB₁, hm_f1, hm_ft1, hbd₁, hder₁⟩ := hloc₁
  obtain ⟨ε₂, hε₂, B₂, hB₂, hm_f2, hm_ft2, hbd₂, hder₂⟩ := hloc₂
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  let B : E → ℝ := fun x ↦ B₁ x + B₂ x
  have hB : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * B x) := by
    refine (hB₁.add hB₂).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, B]; ring
  obtain ⟨hB_int, hB_α⟩ := integrable_B_and_rpow hα0 hα2 hB
  have hbd_f (t : ℝ) (ht : t ∈ Metric.ball t₀ ε) (x : E) : |f₁ t x - f₂ t x| ≤ B x := by
    have h1 := (hbd₁ x t (Metric.ball_subset_ball (min_le_left _ _) ht)).1
    have h2 := (hbd₂ x t (Metric.ball_subset_ball (min_le_right _ _) ht)).1
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hbd_ft (t : ℝ) (ht : t ∈ Metric.ball t₀ ε) (x : E) : |ft₁ t x - ft₂ t x| ≤ B x := by
    have h1 := (hbd₁ x t (Metric.ball_subset_ball (min_le_left _ _) ht)).2
    have h2 := (hbd₂ x t (Metric.ball_subset_ball (min_le_right _ _) ht)).2
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hm_f (t : ℝ) (ht : t ∈ Metric.ball t₀ ε) :
      AEStronglyMeasurable (fun x ↦ f₁ t x - f₂ t x) volume :=
    (hm_f1 t (Metric.ball_subset_ball (min_le_left _ _) ht)).sub
      (hm_f2 t (Metric.ball_subset_ball (min_le_right _ _) ht))
  have hm_ft (t : ℝ) (ht : t ∈ Metric.ball t₀ ε) :
      AEStronglyMeasurable (fun x ↦ ft₁ t x - ft₂ t x) volume :=
    (hm_ft1 t (Metric.ball_subset_ball (min_le_left _ _) ht)).sub
      (hm_ft2 t (Metric.ball_subset_ball (min_le_right _ _) ht))
  have ht0_mem : t₀ ∈ Metric.ball t₀ ε := Metric.mem_ball_self hε
  have hm_kernel : AEStronglyMeasurable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ α) volume :=
    ((continuous_fst.sub continuous_snd).norm.rpow_const
      fun _ ↦ Or.inr hα0).aestronglyMeasurable
  have hm_prod : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun p : E × E ↦
      ‖p.1 - p.2‖ ^ α * ((f₁ t p.1 - f₂ t p.1) * (f₁ t p.2 - f₂ t p.2))) volume := by
    filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
    rw [Measure.volume_eq_prod E E]
    have hm_k : AEStronglyMeasurable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ α)
        (volume.prod volume) := by
      simpa [Measure.volume_eq_prod] using hm_kernel
    exact hm_k.mul ((hm_f t ht).comp_fst.mul (hm_f t ht).comp_snd)
  have hi_0 : Integrable (fun p : E × E ↦
      ‖p.1 - p.2‖ ^ α * ((f₁ t₀ p.1 - f₂ t₀ p.1) * (f₁ t₀ p.2 - f₂ t₀ p.2))) :=
    integrable_kernel_mul_prod_of_dom hα0 hα2 (hm_f t₀ ht0_mem) (hm_f t₀ ht0_mem) hB hB
      (hbd_f t₀ ht0_mem) (hbd_f t₀ ht0_mem)
  have hi_t1 : Integrable (fun p : E × E ↦
      ‖p.1 - p.2‖ ^ α * ((ft₁ t₀ p.1 - ft₂ t₀ p.1) * (f₁ t₀ p.2 - f₂ t₀ p.2))) :=
    integrable_kernel_mul_prod_of_dom hα0 hα2 (hm_ft t₀ ht0_mem) (hm_f t₀ ht0_mem) hB hB
      (hbd_ft t₀ ht0_mem) (hbd_f t₀ ht0_mem)
  have hi_t2 : Integrable (fun p : E × E ↦
      ‖p.1 - p.2‖ ^ α * ((f₁ t₀ p.1 - f₂ t₀ p.1) * (ft₁ t₀ p.2 - ft₂ t₀ p.2))) :=
    integrable_kernel_mul_prod_of_dom hα0 hα2 (hm_f t₀ ht0_mem) (hm_ft t₀ ht0_mem) hB hB
      (hbd_f t₀ ht0_mem) (hbd_ft t₀ ht0_mem)
  have hm_deriv : AEStronglyMeasurable (fun p : E × E ↦
      ‖p.1 - p.2‖ ^ α * ((ft₁ t₀ p.1 - ft₂ t₀ p.1) * (f₁ t₀ p.2 - f₂ t₀ p.2) +
        (f₁ t₀ p.1 - f₂ t₀ p.1) * (ft₁ t₀ p.2 - ft₂ t₀ p.2))) volume := by
    have hi_sum : Integrable (fun p : E × E ↦
        ‖p.1 - p.2‖ ^ α * ((ft₁ t₀ p.1 - ft₂ t₀ p.1) * (f₁ t₀ p.2 - f₂ t₀ p.2) +
          (f₁ t₀ p.1 - f₂ t₀ p.1) * (ft₁ t₀ p.2 - ft₂ t₀ p.2))) :=
      (hi_t1.add hi_t2).congr (ae_of_all _ fun p ↦ by simp only [Pi.add_apply]; ring)
    exact hi_sum.aestronglyMeasurable
  let bound : E × E → ℝ := fun p ↦
    (2 : ℝ) ^ (α + 1) * ((‖p.1‖ ^ α * B p.1) * B p.2 + B p.1 * (‖p.2‖ ^ α * B p.2))
  have hb : Integrable bound := by
    rw [Measure.volume_eq_prod E E]
    exact ((hB_α.mul_prod hB_int).add (hB_int.mul_prod hB_α)).const_mul ((2 : ℝ) ^ (α + 1))
  have hbound : ∀ᵐ p : E × E, ∀ t ∈ Metric.ball t₀ ε,
      ‖‖p.1 - p.2‖ ^ α * ((ft₁ t p.1 - ft₂ t p.1) * (f₁ t p.2 - f₂ t p.2) +
        (f₁ t p.1 - f₂ t p.1) * (ft₁ t p.2 - ft₂ t p.2))‖ ≤ bound p := by
    refine ae_of_all _ fun p t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have htri : ‖p.1 - p.2‖ ^ α ≤ (2 : ℝ) ^ α * (‖p.1‖ ^ α + ‖p.2‖ ^ α) := by
      have h2 : ‖p.1 - p.2‖ ≤ 2 * max ‖p.1‖ ‖p.2‖ := by
        calc ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le p.1 p.2
          _ ≤ max ‖p.1‖ ‖p.2‖ + max ‖p.1‖ ‖p.2‖ :=
              add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = 2 * max ‖p.1‖ ‖p.2‖ := by ring
      calc ‖p.1 - p.2‖ ^ α ≤ (2 * max ‖p.1‖ ‖p.2‖) ^ α :=
            Real.rpow_le_rpow (norm_nonneg _) h2 hα0
        _ = (2 : ℝ) ^ α * (max ‖p.1‖ ‖p.2‖) ^ α :=
            Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg _))
        _ ≤ (2 : ℝ) ^ α * (‖p.1‖ ^ α + ‖p.2‖ ^ α) := by
            gcongr
            rcases le_total ‖p.1‖ ‖p.2‖ with h | h
            · rw [max_eq_right h]
              exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) α)
            · rw [max_eq_left h]
              exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) α)
    have h_abs_s : |(ft₁ t p.1 - ft₂ t p.1) * (f₁ t p.2 - f₂ t p.2) +
        (f₁ t p.1 - f₂ t p.1) * (ft₁ t p.2 - ft₂ t p.2)| ≤ 2 * (B p.1 * B p.2) := by
      have ha1 := abs_mul (ft₁ t p.1 - ft₂ t p.1) (f₁ t p.2 - f₂ t p.2)
      have ha2 := abs_mul (f₁ t p.1 - f₂ t p.1) (ft₁ t p.2 - ft₂ t p.2)
      calc |(ft₁ t p.1 - ft₂ t p.1) * (f₁ t p.2 - f₂ t p.2) +
            (f₁ t p.1 - f₂ t p.1) * (ft₁ t p.2 - ft₂ t p.2)|
          ≤ |ft₁ t p.1 - ft₂ t p.1| * |f₁ t p.2 - f₂ t p.2| +
            |f₁ t p.1 - f₂ t p.1| * |ft₁ t p.2 - ft₂ t p.2| :=
            (abs_add_le _ _).trans (by rw [ha1, ha2])
        _ ≤ B p.1 * B p.2 + B p.1 * B p.2 := add_le_add
            (mul_le_mul (hbd_ft t ht p.1) (hbd_f t ht p.2) (abs_nonneg _)
              ((abs_nonneg _).trans (hbd_ft t ht p.1)))
            (mul_le_mul (hbd_f t ht p.1) (hbd_ft t ht p.2) (abs_nonneg _)
              ((abs_nonneg _).trans (hbd_f t ht p.1)))
        _ = 2 * (B p.1 * B p.2) := by ring
    calc ‖p.1 - p.2‖ ^ α * |(ft₁ t p.1 - ft₂ t p.1) * (f₁ t p.2 - f₂ t p.2) +
          (f₁ t p.1 - f₂ t p.1) * (ft₁ t p.2 - ft₂ t p.2)|
        ≤ ((2 : ℝ) ^ α * (‖p.1‖ ^ α + ‖p.2‖ ^ α)) * (2 * (B p.1 * B p.2)) :=
          mul_le_mul htri h_abs_s (abs_nonneg _) (by positivity)
      _ = bound p := by
          simp only [bound, Real.rpow_add zero_lt_two, Real.rpow_one]; ring
  have hd_raw : HasDerivAt (fun s ↦
      ∫ p : E × E, ‖p.1 - p.2‖ ^ α * ((f₁ s p.1 - f₂ s p.1) * (f₁ s p.2 - f₂ s p.2)))
      (∫ p : E × E, ‖p.1 - p.2‖ ^ α * ((ft₁ t₀ p.1 - ft₂ t₀ p.1) * (f₁ t₀ p.2 - f₂ t₀ p.2) +
        (f₁ t₀ p.1 - f₂ t₀ p.1) * (ft₁ t₀ p.2 - ft₂ t₀ p.2))) t₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ hε)
      hm_prod hi_0 hm_deriv hbound hb ?_).2
    refine ae_of_all _ fun p t ht ↦ ?_
    have h1 := (hder₁ p.1 t (Metric.ball_subset_ball (min_le_left _ _) ht)).sub
      (hder₂ p.1 t (Metric.ball_subset_ball (min_le_right _ _) ht))
    have h2 := (hder₁ p.2 t (Metric.ball_subset_ball (min_le_left _ _) ht)).sub
      (hder₂ p.2 t (Metric.ball_subset_ball (min_le_right _ _) ht))
    exact (h1.mul h2).const_mul (‖p.1 - p.2‖ ^ α)
  have h_int_1 : Integrable (fun p : E × E ↦
      ‖p.1 - p.2‖ ^ α * (f₁ t₀ p.2 - f₂ t₀ p.2) * (ft₁ t₀ p.1 - ft₂ t₀ p.1)) :=
    hi_t1.congr (ae_of_all _ fun p ↦ by ring)
  have h_int_2 : Integrable (fun p : E × E ↦
      ‖p.1 - p.2‖ ^ α * (f₁ t₀ p.1 - f₂ t₀ p.1) * (ft₁ t₀ p.2 - ft₂ t₀ p.2)) :=
    hi_t2.congr (ae_of_all _ fun p ↦ by ring)
  have heval : ∫ p : E × E, ‖p.1 - p.2‖ ^ α *
        ((ft₁ t₀ p.1 - ft₂ t₀ p.1) * (f₁ t₀ p.2 - f₂ t₀ p.2) +
          (f₁ t₀ p.1 - f₂ t₀ p.1) * (ft₁ t₀ p.2 - ft₂ t₀ p.2)) =
      (∫ p : E × E, ‖p.1 - p.2‖ ^ α * (f₁ t₀ p.2 - f₂ t₀ p.2) * (ft₁ t₀ p.1 - ft₂ t₀ p.1)) +
        (∫ p : E × E, ‖p.1 - p.2‖ ^ α * (f₁ t₀ p.1 - f₂ t₀ p.1) * (ft₁ t₀ p.2 - ft₂ t₀ p.2)) := by
    have hrw : (fun p : E × E ↦ ‖p.1 - p.2‖ ^ α *
          ((ft₁ t₀ p.1 - ft₂ t₀ p.1) * (f₁ t₀ p.2 - f₂ t₀ p.2) +
            (f₁ t₀ p.1 - f₂ t₀ p.1) * (ft₁ t₀ p.2 - ft₂ t₀ p.2))) =
        fun p : E × E ↦
          ‖p.1 - p.2‖ ^ α * (f₁ t₀ p.2 - f₂ t₀ p.2) * (ft₁ t₀ p.1 - ft₂ t₀ p.1) +
            ‖p.1 - p.2‖ ^ α * (f₁ t₀ p.1 - f₂ t₀ p.1) * (ft₁ t₀ p.2 - ft₂ t₀ p.2) := by
      ext p; ring
    rw [hrw, integral_add h_int_1 h_int_2]
  have hd_eq : (fun s : ℝ ↦ energyDistDensity α (f₁ s) (f₂ s)) =
      fun s ↦ -∫ p : E × E, ‖p.1 - p.2‖ ^ α * ((f₁ s p.1 - f₂ s p.1) * (f₁ s p.2 - f₂ s p.2)) := by
    ext s; rw [energyDistDensity_def]
  rw [hd_eq]
  refine hd_raw.neg.congr_deriv ?_
  rw [heval]; ring

private lemma drift_ibp_identity (hn : 1 ≤ Module.finrank ℝ E) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {h : E → ℝ} {hx : E → (E →L[ℝ] ℝ)}
    (hh_der : ∀ x : E, HasFDerivAt h (hx x) x) (hh_cont : Continuous hx)
    (hh_bd : ∃ M : ℝ, ∀ x : E, (1 + ‖x‖) * |h x| ≤ M)
    (hh_mom : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * |h x|))
    (hdiv_mom : Integrable (fun x : E ↦
      (1 + ‖x‖ ^ 2) * |(Module.finrank ℝ E : ℝ) * h x + hx x x|)) :
    -(∫ p : E × E, ‖p.1 - p.2‖ ^ α * h p.2 * ((Module.finrank ℝ E : ℝ) * h p.1 + hx p.1 p.1)) -
      (∫ p : E × E, ‖p.1 - p.2‖ ^ α * h p.1 * ((Module.finrank ℝ E : ℝ) * h p.2 + hx p.2 p.2)) =
      -α * (- ∫ p : E × E, ‖p.1 - p.2‖ ^ α * (h p.1 * h p.2)) := by
  have hh_cont_f : Continuous h := continuous_iff_continuousAt.mpr fun x ↦ (hh_der x).continuousAt
  have hm_h : AEStronglyMeasurable h volume := hh_cont_f.aestronglyMeasurable
  have hm_div :
      AEStronglyMeasurable (fun x : E ↦ (Module.finrank ℝ E : ℝ) * h x + hx x x) volume :=
    ((continuous_const.mul hh_cont_f).add (hh_cont.clm_apply continuous_id)).aestronglyMeasurable
  have hB_h : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * |h x|) := hh_mom
  have hB_div : Integrable (fun x : E ↦
      (1 + ‖x‖ ^ 2) * |(Module.finrank ℝ E : ℝ) * h x + hx x x|) := hdiv_mom
  have h_term1_int : Integrable (fun p : E × E ↦
      ‖p.1 - p.2‖ ^ α * h p.2 * ((Module.finrank ℝ E : ℝ) * h p.1 + hx p.1 p.1)) :=
    (integrable_kernel_mul_prod_of_dom hα0.le hα2.le hm_div hm_h hB_div hB_h
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)).congr (ae_of_all _ fun p ↦ by ring)
  have h_symm_int : Integrable (fun p : E × E ↦
      ‖p.1 - p.2‖ ^ (α - 2) * ⟪p.1, p.1 - p.2⟫_ℝ * (h p.1 * h p.2)) :=
    integrable_drift_symm_kernel hn hα0 hα2 hm_h hh_bd hh_mom
  have hswap_lhs :
      ∫ p : E × E, ‖p.1 - p.2‖ ^ α * h p.1 * ((Module.finrank ℝ E : ℝ) * h p.2 + hx p.2 p.2) =
        ∫ p : E × E,
          ‖p.1 - p.2‖ ^ α * h p.2 * ((Module.finrank ℝ E : ℝ) * h p.1 + hx p.1 p.1) := by
    rw [Measure.volume_eq_prod E E,
      ← integral_prod_swap (fun p : E × E ↦
        ‖p.1 - p.2‖ ^ α * h p.2 * ((Module.finrank ℝ E : ℝ) * h p.1 + hx p.1 p.1))]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [norm_sub_rev])
  have h1_eval :
      ∫ p : E × E, ‖p.1 - p.2‖ ^ α * h p.2 * ((Module.finrank ℝ E : ℝ) * h p.1 + hx p.1 p.1) =
        -(α * ∫ p : E × E, ‖p.1 - p.2‖ ^ (α - 2) * ⟪p.1, p.1 - p.2⟫_ℝ * (h p.1 * h p.2)) := by
    rw [Measure.volume_eq_prod E E] at h_term1_int h_symm_int ⊢
    rw [integral_prod_symm _ h_term1_int, integral_prod_symm _ h_symm_int, ← integral_const_mul,
      ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have heq1 : (fun x : E ↦ ‖x - y‖ ^ α * h y * ((Module.finrank ℝ E : ℝ) * h x + hx x x)) =
        fun x ↦ h y * (‖x - y‖ ^ α * ((Module.finrank ℝ E : ℝ) * h x + hx x x)) := by ext x; ring
    have heq2 : (fun x : E ↦ ‖x - y‖ ^ (α - 2) * ⟪x, x - y⟫_ℝ * (h x * h y)) =
        fun x ↦ h y * (‖x - y‖ ^ (α - 2) * ⟪x, x - y⟫_ℝ * h x) := by ext x; ring
    rw [heq1, heq2, integral_const_mul, integral_const_mul,
      drift_ibp_slice hn hα0 hα2 hh_der hh_cont hh_bd hh_mom hdiv_mom y]
    ring
  have hswap_symm :
      ∫ p : E × E, ‖p.1 - p.2‖ ^ (α - 2) * ⟪p.1, p.1 - p.2⟫_ℝ * (h p.1 * h p.2) =
        ∫ p : E × E, ‖p.1 - p.2‖ ^ (α - 2) * ⟪p.2, p.2 - p.1⟫_ℝ * (h p.1 * h p.2) := by
    rw [Measure.volume_eq_prod E E,
      ← integral_prod_swap (fun p : E × E ↦
        ‖p.1 - p.2‖ ^ (α - 2) * ⟪p.1, p.1 - p.2⟫_ℝ * (h p.1 * h p.2))]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      simp [norm_sub_rev, mul_comm (h p.1) (h p.2)])
  have h_sum_symm :
      2 * ∫ p : E × E, ‖p.1 - p.2‖ ^ (α - 2) * ⟪p.1, p.1 - p.2⟫_ℝ * (h p.1 * h p.2) =
        ∫ p : E × E, ‖p.1 - p.2‖ ^ α * (h p.1 * h p.2) := by
    have h_swap_int : Integrable (fun p : E × E ↦
        ‖p.1 - p.2‖ ^ (α - 2) * ⟪p.2, p.2 - p.1⟫_ℝ * (h p.1 * h p.2)) := by
      rw [Measure.volume_eq_prod E E] at h_symm_int ⊢
      have hs := (Measure.measurePreserving_swap (μ := (volume : Measure E))
        (ν := (volume : Measure E))).integrable_comp_of_integrable h_symm_int
      refine hs.congr (ae_of_all _ fun p ↦ ?_)
      simp [norm_sub_rev, mul_comm (h p.1) (h p.2)]
    have h_add_eq :
        2 * ∫ p : E × E, ‖p.1 - p.2‖ ^ (α - 2) * ⟪p.1, p.1 - p.2⟫_ℝ * (h p.1 * h p.2) =
          ∫ p : E × E, (‖p.1 - p.2‖ ^ (α - 2) * ⟪p.1, p.1 - p.2⟫_ℝ * (h p.1 * h p.2) +
            ‖p.1 - p.2‖ ^ (α - 2) * ⟪p.2, p.2 - p.1⟫_ℝ * (h p.1 * h p.2)) := by
      rw [integral_add h_symm_int h_swap_int, ← hswap_symm]; ring
    rw [h_add_eq]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    by_cases hp : p.1 = p.2
    · rw [hp]; simp [Real.zero_rpow hα0.ne']
    · have hnorm : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
      have hinner : ⟪p.1, p.1 - p.2⟫_ℝ + ⟪p.2, p.2 - p.1⟫_ℝ = ‖p.1 - p.2‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_sub_right]
        ring
      have hrpow : ‖p.1 - p.2‖ ^ (α - 2) * ‖p.1 - p.2‖ ^ 2 = ‖p.1 - p.2‖ ^ α := by
        rw [← Real.rpow_natCast ‖p.1 - p.2‖ 2, ← Real.rpow_add hnorm, Nat.cast_ofNat]
        congr 1; ring
      calc ‖p.1 - p.2‖ ^ (α - 2) * ⟪p.1, p.1 - p.2⟫_ℝ * (h p.1 * h p.2) +
            ‖p.1 - p.2‖ ^ (α - 2) * ⟪p.2, p.2 - p.1⟫_ℝ * (h p.1 * h p.2)
          = ‖p.1 - p.2‖ ^ (α - 2) * (⟪p.1, p.1 - p.2⟫_ℝ + ⟪p.2, p.2 - p.1⟫_ℝ) *
              (h p.1 * h p.2) := by ring
        _ = (‖p.1 - p.2‖ ^ (α - 2) * ‖p.1 - p.2‖ ^ 2) * (h p.1 * h p.2) := by rw [hinner]
        _ = ‖p.1 - p.2‖ ^ α * (h p.1 * h p.2) := by rw [hrpow]
  calc -(∫ p : E × E, ‖p.1 - p.2‖ ^ α * h p.2 * ((Module.finrank ℝ E : ℝ) * h p.1 + hx p.1 p.1)) -
        (∫ p : E × E, ‖p.1 - p.2‖ ^ α * h p.1 * ((Module.finrank ℝ E : ℝ) * h p.2 + hx p.2 p.2))
      = 2 * (α * ∫ p : E × E, ‖p.1 - p.2‖ ^ (α - 2) * ⟪p.1, p.1 - p.2⟫_ℝ * (h p.1 * h p.2)) := by
          rw [hswap_lhs, h1_eval]; ring
    _ = α * (2 * ∫ p : E × E, ‖p.1 - p.2‖ ^ (α - 2) * ⟪p.1, p.1 - p.2⟫_ℝ * (h p.1 * h p.2)) := by
          ring
    _ = -α * (-∫ p : E × E, ‖p.1 - p.2‖ ^ α * (h p.1 * h p.2)) := by rw [h_sum_symm]; ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma laplacian_sub_eq {f₁ f₂ : E → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (x : E) : Δ f₁ x - Δ f₂ x = Δ (fun z ↦ f₁ z - f₂ z) x := by
  have heq_f : (fun z ↦ f₁ z - f₂ z) = f₁ - f₂ := rfl
  rw [heq_f, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
    TauCeti.laplacian_eq_traceL]
  have hfd1 : fderiv ℝ (f₁ - f₂) = fderiv ℝ f₁ - fderiv ℝ f₂ := by
    ext z v
    exact (fderiv_sub (hf₁.differentiable two_ne_zero z)
      (hf₂.differentiable two_ne_zero z)) |> fun h ↦ by simp [h]
  have hfd2 : fderiv ℝ (fderiv ℝ f₁ - fderiv ℝ f₂) x =
      fderiv ℝ (fderiv ℝ f₁) x - fderiv ℝ (fderiv ℝ f₂) x :=
    fderiv_sub ((hf₁.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x)
      ((hf₂.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x)
  rw [hfd1, hfd2, map_sub]

namespace LinearDriftSol

/-- Exponential dissipation of `E_α(f₁(t), f₂(t))` along the linear drift equation:
`d/dt E_α(f₁(t), f₂(t)) = -α E_α(f₁(t), f₂(t))` for `dim E ≥ 1` and `0 < α < 2`. -/
theorem hasDerivAt_energyDist (hn : 1 ≤ Module.finrank ℝ E) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (sol₁ sol₂ : LinearDriftSol E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ energyDistDensity α (sol₁.f s) (sol₂.f s))
      (-α * energyDistDensity α (sol₁.f t) (sol₂.f t)) t := by
  have hd :=
    hasDerivAt_energyDistDensity hα0.le hα2.le (sol₁.loc_dom_ft t ht) (sol₂.loc_dom_ft t ht)
  obtain ⟨ε₁, hε₁, B₁, hB₁, _, _, hbd₁, _⟩ := sol₁.loc_dom_ft t ht
  obtain ⟨ε₂, hε₂, B₂, hB₂, _, _, hbd₂, _⟩ := sol₂.loc_dom_ft t ht
  have hh_bd : ∃ M : ℝ, ∀ x : E, (1 + ‖x‖) * |sol₁.f t x - sol₂.f t x| ≤ M := by
    obtain ⟨M₁, hM₁⟩ := sol₁.bounded_mul_norm t ht
    obtain ⟨M₂, hM₂⟩ := sol₂.bounded_mul_norm t ht
    refine ⟨M₁ + M₂, fun x ↦ ?_⟩
    calc (1 + ‖x‖) * |sol₁.f t x - sol₂.f t x|
        ≤ (1 + ‖x‖) * (|sol₁.f t x| + |sol₂.f t x|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
      _ = (1 + ‖x‖) * |sol₁.f t x| + (1 + ‖x‖) * |sol₂.f t x| := by ring
      _ ≤ M₁ + M₂ := add_le_add (hM₁ x) (hM₂ x)
  have hh_mom : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * |sol₁.f t x - sol₂.f t x|) := by
    refine (hB₁.add hB₂).mono ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((by fun_prop : Continuous fun x : E ↦ 1 + ‖x‖ ^ 2).aestronglyMeasurable).mul
        ((sol₁.integrable t ht).aestronglyMeasurable.sub
          (sol₂.integrable t ht).aestronglyMeasurable).norm
    · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _)), Real.norm_eq_abs]
      have h0 := (abs_nonneg _).trans (hbd₁ x t (Metric.mem_ball_self hε₁)).1
      have h1 := (abs_nonneg _).trans (hbd₂ x t (Metric.mem_ball_self hε₂)).1
      rw [Pi.add_apply, abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) h0)
        (mul_nonneg (by positivity) h1))]
      have hsub := (abs_sub _ _).trans (add_le_add
        (hbd₁ x t (Metric.mem_ball_self hε₁)).1 (hbd₂ x t (Metric.mem_ball_self hε₂)).1)
      nlinarith [sq_nonneg ‖x‖]
  have hdiv_mom : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) *
      |(Module.finrank ℝ E : ℝ) * (sol₁.f t x - sol₂.f t x) +
        (sol₁.fx t x - sol₂.fx t x) x|) := by
    refine (hB₁.add hB₂).mono ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((by fun_prop : Continuous fun x : E ↦ 1 + ‖x‖ ^ 2).aestronglyMeasurable).mul
        (((sol₁.integrable_ft t ht).aestronglyMeasurable.sub
          (sol₂.integrable_ft t ht).aestronglyMeasurable).norm.congr (ae_of_all _ fun x ↦ by
            dsimp only [Pi.sub_apply]
            rw [Real.norm_eq_abs, sol₁.pde t ht x, sol₂.pde t ht x, sub_apply]
            congr 1; ring))
    · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _)), Real.norm_eq_abs]
      have h0 := (abs_nonneg _).trans (hbd₁ x t (Metric.mem_ball_self hε₁)).2
      have h1 := (abs_nonneg _).trans (hbd₂ x t (Metric.mem_ball_self hε₂)).2
      rw [Pi.add_apply, abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) h0)
        (mul_nonneg (by positivity) h1))]
      have heq : (Module.finrank ℝ E : ℝ) * (sol₁.f t x - sol₂.f t x) +
          (sol₁.fx t x - sol₂.fx t x) x = sol₁.ft t x - sol₂.ft t x := by
        rw [sol₁.pde t ht x, sol₂.pde t ht x, sub_apply]; ring
      rw [heq]
      have hsub := (abs_sub _ _).trans (add_le_add
        (hbd₁ x t (Metric.mem_ball_self hε₁)).2 (hbd₂ x t (Metric.mem_ball_self hε₂)).2)
      nlinarith [sq_nonneg ‖x‖]
  have h_ibp := drift_ibp_identity hn hα0 hα2
    (fun x ↦ (sol₁.hasFDerivAt_x t ht x).sub (sol₂.hasFDerivAt_x t ht x))
    ((sol₁.continuous_fx t ht).sub (sol₂.continuous_fx t ht)) hh_bd hh_mom hdiv_mom
  dsimp only [Pi.sub_apply] at h_ibp
  refine hd.congr_deriv ?_
  have h1 : (fun p : E × E ↦ ‖p.1 - p.2‖ ^ α * (sol₁.f t p.2 - sol₂.f t p.2) *
        (sol₁.ft t p.1 - sol₂.ft t p.1)) =
      fun p ↦ ‖p.1 - p.2‖ ^ α * (sol₁.f t p.2 - sol₂.f t p.2) *
        ((Module.finrank ℝ E : ℝ) * (sol₁.f t p.1 - sol₂.f t p.1) +
          (sol₁.fx t p.1 - sol₂.fx t p.1) p.1) := by
    ext p; rw [sol₁.pde t ht p.1, sol₂.pde t ht p.1]; simp only [sub_apply]; ring
  have h2 : (fun p : E × E ↦ ‖p.1 - p.2‖ ^ α * (sol₁.f t p.1 - sol₂.f t p.1) *
        (sol₁.ft t p.2 - sol₂.ft t p.2)) =
      fun p ↦ ‖p.1 - p.2‖ ^ α * (sol₁.f t p.1 - sol₂.f t p.1) *
        ((Module.finrank ℝ E : ℝ) * (sol₁.f t p.2 - sol₂.f t p.2) +
          (sol₁.fx t p.2 - sol₂.fx t p.2) p.2) := by
    ext p; rw [sol₁.pde t ht p.2, sol₂.pde t ht p.2]; simp only [sub_apply]; ring
  have h_en : energyDistDensity α (sol₁.f t) (sol₂.f t) =
      -∫ p : E × E, ‖p.1 - p.2‖ ^ α *
        ((sol₁.f t p.1 - sol₂.f t p.1) * (sol₁.f t p.2 - sol₂.f t p.2)) := by
    rw [energyDistDensity_def]
  rw [h1, h2, h_ibp, h_en]

/-- Exponential decay `E_α(f₁(t), f₂(t)) ≤ E_α(f₁(0), f₂(0)) e^{-α t}` along the linear drift
equation (`dim E ≥ 1`, `0 < α < 2`). -/
theorem energyDist_exp_decay (hn : 1 ≤ Module.finrank ℝ E) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (sol₁ sol₂ : LinearDriftSol E) {t : ℝ} (ht : 0 ≤ t) :
    energyDistDensity α (sol₁.f t) (sol₂.f t) ≤
      energyDistDensity α (sol₁.f 0) (sol₂.f 0) * Real.exp (-α * t) := by
  simpa only [sub_zero, neg_mul] using TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul
    (fun s hs ↦ hasDerivAt_energyDist hn hα0 hα2 sol₁ sol₂ hs) (fun _ _ ↦ le_rfl) ht

end LinearDriftSol

namespace HeatEquationSol

/-- Energy dissipation identity for two solutions of the heat equation `∂_t f = Δf` (`n ≥ 2`,
`0 < α < 2`):
`d/dt E_α(f₁(t), f₂(t)) = -2 α (n - 2 + α) E_{-(2-α)}(f₁(t), f₂(t))`. -/
theorem hasDerivAt_energyDist (hn : 2 ≤ Module.finrank ℝ E) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (sol₁ sol₂ : HeatEquationSol E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ energyDistDensity α (sol₁.f s) (sol₂.f s))
      (-2 * α * ((Module.finrank ℝ E : ℝ) - 2 + α) *
        negEnergyDistDensity α (sol₁.f t) (sol₂.f t)) t := by
  have hd :=
    hasDerivAt_energyDistDensity hα0.le hα2.le (sol₁.loc_dom_ft t ht) (sol₂.loc_dom_ft t ht)
  obtain ⟨ε₁, hε₁, B₁, hB₁, _, _, hbd₁, _⟩ := sol₁.loc_dom_ft t ht
  obtain ⟨ε₂, hε₂, B₂, hB₂, _, _, hbd₂, _⟩ := sol₂.loc_dom_ft t ht
  let h : E → ℝ := fun x ↦ sol₁.f t x - sol₂.f t x
  have hh_cd : ContDiff ℝ 2 h := (sol₁.contDiff_x t ht).sub (sol₂.contDiff_x t ht)
  have hh_int : Integrable h := (sol₁.integrable t ht).sub (sol₂.integrable t ht)
  have hh_bd : ∃ M : ℝ, ∀ x : E, |h x| ≤ M := by
    obtain ⟨M₁, hM₁⟩ := sol₁.bounded t ht
    obtain ⟨M₂, hM₂⟩ := sol₂.bounded t ht
    exact ⟨M₁ + M₂, fun x ↦ (abs_sub _ _).trans (add_le_add (hM₁ x) (hM₂ x))⟩
  have hΔ_eq (x : E) : Δ h x = sol₁.ft t x - sol₂.ft t x := by
    rw [sol₁.pde t ht x, sol₂.pde t ht x]
    exact (laplacian_sub_eq (sol₁.contDiff_x t ht) (sol₂.contDiff_x t ht) x).symm
  have hΔ_mom : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * |Δ h x|) := by
    refine (hB₁.add hB₂).mono ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((by fun_prop : Continuous fun x : E ↦ 1 + ‖x‖ ^ 2).aestronglyMeasurable).mul
        hh_cd.continuous_laplacian.abs.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _)), Real.norm_eq_abs]
      have h0 := (abs_nonneg _).trans (hbd₁ x t (Metric.mem_ball_self hε₁)).2
      have h1 := (abs_nonneg _).trans (hbd₂ x t (Metric.mem_ball_self hε₂)).2
      rw [Pi.add_apply, abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) h0)
        (mul_nonneg (by positivity) h1)), hΔ_eq x]
      have hsub := (abs_sub _ _).trans (add_le_add
        (hbd₁ x t (Metric.mem_ball_self hε₁)).2 (hbd₂ x t (Metric.mem_ball_self hε₂)).2)
      nlinarith [sq_nonneg ‖x‖]
  have h_term1_int : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ α * h p.2 * Δ h p.1) := by
    have hB_t1 : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * (B₁ x + B₂ x)) :=
      (hB₁.add hB₂).congr (ae_of_all _ fun x ↦ by simp only [Pi.add_apply]; ring)
    exact (integrable_kernel_mul_prod_of_dom hα0.le hα2.le
      hh_cd.continuous_laplacian.aestronglyMeasurable hh_cd.continuous.aestronglyMeasurable
      hB_t1 hB_t1
      (fun x ↦ by rw [hΔ_eq x]; exact (abs_sub _ _).trans (add_le_add
        (hbd₁ x t (Metric.mem_ball_self hε₁)).2 (hbd₂ x t (Metric.mem_ball_self hε₂)).2))
      (fun x ↦ (abs_sub _ _).trans (add_le_add
        (hbd₁ x t (Metric.mem_ball_self hε₁)).1 (hbd₂ x t (Metric.mem_ball_self hε₂)).1))).congr
      (ae_of_all _ fun p ↦ by ring)
  have h_neg_int : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (-(2 - α)) * (h p.2 * h p.1)) := by
    have hn2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    exact (integrable_norm_sub_rpow_mul_prod_of_nonpos (s := -(2 - α)) (by linarith) (by linarith)
      hh_int hh_int hh_bd).congr (ae_of_all _ fun p ↦ by ring)
  have h_swap_terms :
      ∫ p : E × E, ‖p.1 - p.2‖ ^ α * h p.1 * (sol₁.ft t p.2 - sol₂.ft t p.2) =
        ∫ p : E × E, ‖p.1 - p.2‖ ^ α * h p.2 * (sol₁.ft t p.1 - sol₂.ft t p.1) := by
    rw [Measure.volume_eq_prod E E,
      ← integral_prod_swap (fun p : E × E ↦ ‖p.1 - p.2‖ ^ α * h p.2 *
        (sol₁.ft t p.1 - sol₂.ft t p.1))]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [norm_sub_rev])
  have h1_eval :
      ∫ p : E × E, ‖p.1 - p.2‖ ^ α * h p.2 * (sol₁.ft t p.1 - sol₂.ft t p.1) =
        α * ((Module.finrank ℝ E : ℝ) - 2 + α) *
          negEnergyDistDensity α (sol₁.f t) (sol₂.f t) := by
    have hrew :
        (∫ p : E × E, ‖p.1 - p.2‖ ^ α * h p.2 * (sol₁.ft t p.1 - sol₂.ft t p.1)) =
          ∫ p : E × E, ‖p.1 - p.2‖ ^ α * h p.2 * Δ h p.1 :=
      integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [hΔ_eq p.1])
    rw [hrew]
    rw [Measure.volume_eq_prod E E] at h_term1_int h_neg_int
    rw [Measure.volume_eq_prod E E, integral_prod_symm _ h_term1_int, negEnergyDistDensity_def,
      Measure.volume_eq_prod E E, integral_prod_symm _ h_neg_int, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have heq1 : (fun x : E ↦ ‖x - y‖ ^ α * h y * Δ h x) =
        fun x ↦ h y * (‖x - y‖ ^ α * Δ h x) := by ext x; ring
    have heq2 : (fun x : E ↦ ‖x - y‖ ^ (-(2 - α)) * (h y * h x)) =
        fun x ↦ h y * (‖x - y‖ ^ (-(2 - α)) * h x) := by ext x; ring
    rw [heq1, heq2, integral_const_mul, integral_const_mul,
      laplacian_ibp_slice hn hα0 hα2 hh_cd hh_bd hh_int hΔ_mom y]
    ring
  rw [h_swap_terms, h1_eval] at hd
  exact hd.congr_deriv (by ring)

end HeatEquationSol

namespace LinearFokkerPlanckND

/-- Energy dissipation identity for two solutions of the multidimensional linear Fokker–Planck
equation `∂_t f = Δf + ∇ · (x f)` (`n ≥ 2`, `0 < α < 2`):
`d/dt E_α(f₁(t), f₂(t)) = -2 α (n - 2 + α) E_{-(2-α)}(f₁(t), f₂(t)) - α E_α(f₁(t), f₂(t))`. -/
theorem hasDerivAt_energyDist (hn : 2 ≤ Module.finrank ℝ E) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (sol₁ sol₂ : LinearFokkerPlanckND E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ energyDistDensity α (sol₁.f s) (sol₂.f s))
      (-2 * α * ((Module.finrank ℝ E : ℝ) - 2 + α) *
          negEnergyDistDensity α (sol₁.f t) (sol₂.f t) -
        α * energyDistDensity α (sol₁.f t) (sol₂.f t)) t := by
  have hd :=
    hasDerivAt_energyDistDensity hα0.le hα2.le (sol₁.loc_dom_ft t ht) (sol₂.loc_dom_ft t ht)
  obtain ⟨ε₁, hε₁, B₁, hB₁, _, _, hbd₁, _⟩ := sol₁.loc_dom_ft t ht
  obtain ⟨ε₂, hε₂, B₂, hB₂, _, _, hbd₂, _⟩ := sol₂.loc_dom_ft t ht
  let h : E → ℝ := fun x ↦ sol₁.f t x - sol₂.f t x
  let hx : E → (E →L[ℝ] ℝ) := fun x ↦ sol₁.fx t x - sol₂.fx t x
  have hh_cd : ContDiff ℝ 2 h := (sol₁.contDiff_x t ht).sub (sol₂.contDiff_x t ht)
  have hh_int : Integrable h := (sol₁.integrable t ht).sub (sol₂.integrable t ht)
  have hh_bd_mul : ∃ M : ℝ, ∀ x : E, (1 + ‖x‖) * |h x| ≤ M := by
    obtain ⟨M₁, hM₁⟩ := sol₁.bounded_mul_norm t ht
    obtain ⟨M₂, hM₂⟩ := sol₂.bounded_mul_norm t ht
    refine ⟨M₁ + M₂, fun x ↦ ?_⟩
    calc (1 + ‖x‖) * |h x| ≤ (1 + ‖x‖) * (|sol₁.f t x| + |sol₂.f t x|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
      _ = (1 + ‖x‖) * |sol₁.f t x| + (1 + ‖x‖) * |sol₂.f t x| := by ring
      _ ≤ M₁ + M₂ := add_le_add (hM₁ x) (hM₂ x)
  have hh_bd : ∃ M : ℝ, ∀ x : E, |h x| ≤ M := by
    obtain ⟨M, hM⟩ := hh_bd_mul
    exact ⟨M, fun x ↦ (le_mul_of_one_le_left (abs_nonneg _)
      (by linarith [norm_nonneg x])).trans (hM x)⟩
  have hh_mom : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * |h x|) := by
    refine (hB₁.add hB₂).mono ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((by fun_prop : Continuous fun x : E ↦ 1 + ‖x‖ ^ 2).aestronglyMeasurable).mul
        hh_cd.continuous.abs.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _)), Real.norm_eq_abs]
      have h0 := (abs_nonneg _).trans (hbd₁ x t (Metric.mem_ball_self hε₁)).1
      have h1 := (abs_nonneg _).trans (hbd₂ x t (Metric.mem_ball_self hε₂)).1
      rw [Pi.add_apply, abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) h0)
        (mul_nonneg (by positivity) h1))]
      have hsub := (abs_sub _ _).trans (add_le_add
        (hbd₁ x t (Metric.mem_ball_self hε₁)).1 (hbd₂ x t (Metric.mem_ball_self hε₂)).1)
      nlinarith [sq_nonneg ‖x‖]
  have hΔ_mom : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * |Δ h x|) := by
    refine ((sol₁.integrable_norm_sq_laplacian t ht).add
      (sol₂.integrable_norm_sq_laplacian t ht)).mono ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((by fun_prop : Continuous fun x : E ↦ 1 + ‖x‖ ^ 2).aestronglyMeasurable).mul
        hh_cd.continuous_laplacian.abs.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _)), Real.norm_eq_abs,
        Pi.add_apply, abs_of_nonneg (add_nonneg
          (mul_nonneg (by positivity) (abs_nonneg (Δ (sol₁.f t) x)))
          (mul_nonneg (by positivity) (abs_nonneg (Δ (sol₂.f t) x)))),
        ← laplacian_sub_eq (sol₁.contDiff_x t ht) (sol₂.contDiff_x t ht) x]
      calc (1 + ‖x‖ ^ 2) * |Δ (sol₁.f t) x - Δ (sol₂.f t) x|
          ≤ (1 + ‖x‖ ^ 2) * (|Δ (sol₁.f t) x| + |Δ (sol₂.f t) x|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
        _ = (1 + ‖x‖ ^ 2) * |Δ (sol₁.f t) x| + (1 + ‖x‖ ^ 2) * |Δ (sol₂.f t) x| := by ring
  have h_pde_split (x : E) :
      sol₁.ft t x - sol₂.ft t x =
        Δ h x + ((Module.finrank ℝ E : ℝ) * h x + hx x x) := by
    rw [sol₁.pde t ht x, sol₂.pde t ht x, ← laplacian_sub_eq (sol₁.contDiff_x t ht)
      (sol₂.contDiff_x t ht) x]
    simp only [h, hx, sub_apply]; ring
  have hh_der : ∀ x : E, HasFDerivAt h (hx x) x :=
    fun x ↦ (sol₁.hasFDerivAt_x t ht x).sub (sol₂.hasFDerivAt_x t ht x)
  have hh_cont : Continuous hx := (sol₁.continuous_fx t ht).sub (sol₂.continuous_fx t ht)
  have hdiv_mom : Integrable (fun x : E ↦
      (1 + ‖x‖ ^ 2) * |(Module.finrank ℝ E : ℝ) * h x + hx x x|) := by
    have hft_mom : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * |sol₁.ft t x - sol₂.ft t x|) := by
      refine (hB₁.add hB₂).mono ?_ (ae_of_all _ fun x ↦ ?_)
      · exact ((by fun_prop : Continuous fun x : E ↦ 1 + ‖x‖ ^ 2).aestronglyMeasurable).mul
          ((sol₁.integrable_ft t ht).aestronglyMeasurable.sub
            (sol₂.integrable_ft t ht).aestronglyMeasurable).norm
      · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _)), Real.norm_eq_abs]
        have h0 := (abs_nonneg _).trans (hbd₁ x t (Metric.mem_ball_self hε₁)).2
        have h1 := (abs_nonneg _).trans (hbd₂ x t (Metric.mem_ball_self hε₂)).2
        rw [Pi.add_apply, abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) h0)
          (mul_nonneg (by positivity) h1))]
        have hsub := (abs_sub _ _).trans (add_le_add
          (hbd₁ x t (Metric.mem_ball_self hε₁)).2 (hbd₂ x t (Metric.mem_ball_self hε₂)).2)
        nlinarith [sq_nonneg ‖x‖]
    refine (hft_mom.add hΔ_mom).mono ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((by fun_prop : Continuous fun x : E ↦ 1 + ‖x‖ ^ 2).aestronglyMeasurable).mul
        (((continuous_const.mul hh_cd.continuous).add
          (hh_cont.clm_apply continuous_id)).abs.aestronglyMeasurable)
    · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _)), Real.norm_eq_abs,
        Pi.add_apply, abs_of_nonneg (add_nonneg
          (mul_nonneg (by positivity) (abs_nonneg (sol₁.ft t x - sol₂.ft t x)))
          (mul_nonneg (by positivity) (abs_nonneg (Δ h x))))]
      have heq_d : (Module.finrank ℝ E : ℝ) * h x + hx x x =
          (sol₁.ft t x - sol₂.ft t x) - Δ h x := by rw [h_pde_split x]; ring
      rw [heq_d]
      calc (1 + ‖x‖ ^ 2) * |sol₁.ft t x - sol₂.ft t x - Δ h x|
          ≤ (1 + ‖x‖ ^ 2) * (|sol₁.ft t x - sol₂.ft t x| + |Δ h x|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
        _ = (1 + ‖x‖ ^ 2) * |sol₁.ft t x - sol₂.ft t x| + (1 + ‖x‖ ^ 2) * |Δ h x| := by ring
  have hB_h : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * (B₁ x + B₂ x)) :=
    (hB₁.add hB₂).congr (ae_of_all _ fun x ↦ by simp only [Pi.add_apply]; ring)
  have h_term_lap_int : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ α * h p.2 * Δ h p.1) :=
    (integrable_kernel_mul_prod_of_dom hα0.le hα2.le
      hh_cd.continuous_laplacian.aestronglyMeasurable hh_cd.continuous.aestronglyMeasurable
      hΔ_mom hB_h (fun _ ↦ le_rfl) (fun x ↦
        (abs_sub _ _).trans (add_le_add (hbd₁ x t (Metric.mem_ball_self hε₁)).1
          (hbd₂ x t (Metric.mem_ball_self hε₂)).1))).congr (ae_of_all _ fun p ↦ by ring)
  have h_term_drift_int : Integrable (fun p : E × E ↦
      ‖p.1 - p.2‖ ^ α * h p.2 * ((Module.finrank ℝ E : ℝ) * h p.1 + hx p.1 p.1)) :=
    (integrable_kernel_mul_prod_of_dom hα0.le hα2.le
      (((continuous_const.mul hh_cd.continuous).add
        (hh_cont.clm_apply continuous_id)).aestronglyMeasurable)
      hh_cd.continuous.aestronglyMeasurable hdiv_mom hB_h (fun _ ↦ le_rfl) (fun x ↦
        (abs_sub _ _).trans (add_le_add (hbd₁ x t (Metric.mem_ball_self hε₁)).1
          (hbd₂ x t (Metric.mem_ball_self hε₂)).1))).congr
      (ae_of_all _ fun p ↦ by dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]; ring)
  have h_neg_int : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (-(2 - α)) * (h p.2 * h p.1)) := by
    have hn2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    exact (integrable_norm_sub_rpow_mul_prod_of_nonpos (s := -(2 - α)) (by linarith) (by linarith)
      hh_int hh_int hh_bd).congr (ae_of_all _ fun p ↦ by ring)
  have h_swap_terms :
      ∫ p : E × E, ‖p.1 - p.2‖ ^ α * h p.1 * (sol₁.ft t p.2 - sol₂.ft t p.2) =
        ∫ p : E × E, ‖p.1 - p.2‖ ^ α * h p.2 * (sol₁.ft t p.1 - sol₂.ft t p.1) := by
    rw [Measure.volume_eq_prod E E,
      ← integral_prod_swap (fun p : E × E ↦ ‖p.1 - p.2‖ ^ α * h p.2 *
        (sol₁.ft t p.1 - sol₂.ft t p.1))]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [norm_sub_rev])
  have h_lap_eval :
      ∫ p : E × E, ‖p.1 - p.2‖ ^ α * h p.2 * Δ h p.1 =
        α * ((Module.finrank ℝ E : ℝ) - 2 + α) *
          negEnergyDistDensity α (sol₁.f t) (sol₂.f t) := by
    rw [Measure.volume_eq_prod E E] at h_term_lap_int h_neg_int
    rw [Measure.volume_eq_prod E E, integral_prod_symm _ h_term_lap_int, negEnergyDistDensity_def,
      Measure.volume_eq_prod E E, integral_prod_symm _ h_neg_int, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have heq1 : (fun x : E ↦ ‖x - y‖ ^ α * h y * Δ h x) =
        fun x ↦ h y * (‖x - y‖ ^ α * Δ h x) := by ext x; ring
    have heq2 : (fun x : E ↦ ‖x - y‖ ^ (-(2 - α)) * (h y * h x)) =
        fun x ↦ h y * (‖x - y‖ ^ (-(2 - α)) * h x) := by ext x; ring
    rw [heq1, heq2, integral_const_mul, integral_const_mul,
      laplacian_ibp_slice hn hα0 hα2 hh_cd hh_bd hh_int hΔ_mom y]
    ring
  have h_drift_eval :=
    drift_ibp_identity (by omega) hα0 hα2 hh_der hh_cont hh_bd_mul hh_mom hdiv_mom
  have h_sum_term1 :
      ∫ p : E × E, ‖p.1 - p.2‖ ^ α * h p.2 * (sol₁.ft t p.1 - sol₂.ft t p.1) =
        (∫ p : E × E, ‖p.1 - p.2‖ ^ α * h p.2 * Δ h p.1) +
        (∫ p : E × E, ‖p.1 - p.2‖ ^ α * h p.2 *
          ((Module.finrank ℝ E : ℝ) * h p.1 + hx p.1 p.1)) := by
    rw [← integral_add h_term_lap_int h_term_drift_int]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only; rw [h_pde_split p.1]; ring
  have h_drift_single :
      -2 * ∫ p : E × E, ‖p.1 - p.2‖ ^ α * h p.2 *
          ((Module.finrank ℝ E : ℝ) * h p.1 + hx p.1 p.1) =
        -α * energyDistDensity α (sol₁.f t) (sol₂.f t) := by
    have hswap_d :
        ∫ p : E × E,
            ‖p.1 - p.2‖ ^ α * h p.1 * ((Module.finrank ℝ E : ℝ) * h p.2 + hx p.2 p.2) =
          ∫ p : E × E, ‖p.1 - p.2‖ ^ α * h p.2 *
            ((Module.finrank ℝ E : ℝ) * h p.1 + hx p.1 p.1) := by
      rw [Measure.volume_eq_prod E E,
        ← integral_prod_swap (fun p : E × E ↦ ‖p.1 - p.2‖ ^ α * h p.2 *
          ((Module.finrank ℝ E : ℝ) * h p.1 + hx p.1 p.1))]
      exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [norm_sub_rev])
    have h_en : energyDistDensity α (sol₁.f t) (sol₂.f t) =
        -∫ p : E × E, ‖p.1 - p.2‖ ^ α * (h p.1 * h p.2) := by
      rw [energyDistDensity_def]
    rw [hswap_d, ← h_en] at h_drift_eval
    linarith
  rw [h_swap_terms, h_sum_term1, h_lap_eval] at hd
  refine hd.congr_deriv ?_
  linarith

/-- Exponential decay `E_α(f₁(t), f₂(t)) ≤ E_α(f₁(0), f₂(0)) e^{-α t}` along the
multidimensional linear Fokker–Planck equation (`n ≥ 2`, `0 < α < 2`). -/
theorem energyDist_exp_decay (hn : 2 ≤ Module.finrank ℝ E) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (sol₁ sol₂ : LinearFokkerPlanckND E) {t : ℝ} (ht : 0 ≤ t) :
    energyDistDensity α (sol₁.f t) (sol₂.f t) ≤
      energyDistDensity α (sol₁.f 0) (sol₂.f 0) * Real.exp (-α * t) := by
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun r ↦ energyDistDensity α (sol₁.f r) (sol₂.f r))
      (-2 * α * ((Module.finrank ℝ E : ℝ) - 2 + α) *
          negEnergyDistDensity α (sol₁.f s) (sol₂.f s) -
        α * energyDistDensity α (sol₁.f s) (sol₂.f s)) s := fun s hs ↦
    hasDerivAt_energyDist hn hα0 hα2 sol₁ sol₂ hs
  have hle : ∀ s ∈ Ici (0 : ℝ),
      -2 * α * ((Module.finrank ℝ E : ℝ) - 2 + α) *
          negEnergyDistDensity α (sol₁.f s) (sol₂.f s) -
        α * energyDistDensity α (sol₁.f s) (sol₂.f s) ≤
        -α * energyDistDensity α (sol₁.f s) (sol₂.f s) := by
    intro s (hs : 0 ≤ s)
    have hn2 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 2 + α := by
      have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
      linarith
    have h_abs : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (-(2 - α)) *
        |(sol₁.f s p.1 - sol₂.f s p.1) * (sol₁.f s p.2 - sol₂.f s p.2)|) := by
      have hh_int : Integrable (fun x : E ↦ |sol₁.f s x - sol₂.f s x|) :=
        ((sol₁.integrable s hs).sub (sol₂.integrable s hs)).norm.congr
          (ae_of_all _ fun x ↦ Real.norm_eq_abs _)
      have hh_bd : ∃ M : ℝ, ∀ y : E, |(|sol₁.f s y - sol₂.f s y|)| ≤ M := by
        obtain ⟨M₁, hM₁⟩ := sol₁.bounded_mul_norm s hs
        obtain ⟨M₂, hM₂⟩ := sol₂.bounded_mul_norm s hs
        refine ⟨M₁ + M₂, fun y ↦ ?_⟩
        rw [abs_abs]
        exact (abs_sub _ _).trans (add_le_add
          ((le_mul_of_one_le_left (abs_nonneg _) (by linarith [norm_nonneg y])).trans (hM₁ y))
          ((le_mul_of_one_le_left (abs_nonneg _) (by linarith [norm_nonneg y])).trans (hM₂ y)))
      have hn_lt : -(Module.finrank ℝ E : ℝ) < -(2 - α) := by
        have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
        linarith
      exact (integrable_norm_sub_rpow_mul_prod_of_nonpos (s := -(2 - α)) hn_lt (by linarith)
        hh_int hh_int hh_bd).congr (ae_of_all _ fun p ↦ by simp [abs_mul])
    have hE_nn : 0 ≤ negEnergyDistDensity α (sol₁.f s) (sol₂.f s) :=
      negEnergyDistDensity_nonneg hn hα0 hα2 (sol₁.integrable s hs) (sol₂.integrable s hs) h_abs
    have hprod_nn : 0 ≤ 2 * α * ((Module.finrank ℝ E : ℝ) - 2 + α) *
        negEnergyDistDensity α (sol₁.f s) (sol₂.f s) := by positivity
    linarith
  simpa only [sub_zero, neg_mul] using TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hd hle ht

end LinearFokkerPlanckND

end PDEEvolutionND

/-! ### Stationary Gaussian Equilibrium in `ℝ^n` -/

section StationaryGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Stationary standard Gaussian probability density on `E`:
`f_∞(x) = (2π)^{-n/2} exp(-‖x‖² / 2)`. -/
def gaussianEquilibriumND (x : E) : ℝ :=
  (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)

lemma gaussianEquilibriumND_def (x : E) :
    gaussianEquilibriumND x =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := rfl

/-- Unit mass and stationary PDE balance `Δf_∞ + n f_∞ + ⟪x, ∇f_∞⟫ = 0` for
`gaussianEquilibriumND`. -/
theorem gaussianEquilibriumND_stationary
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (∫ x : E, gaussianEquilibriumND x = 1) ∧
      (∀ x : E, Δ (gaussianEquilibriumND : E → ℝ) x +
        (Module.finrank ℝ E : ℝ) * gaussianEquilibriumND x +
        fderiv ℝ (gaussianEquilibriumND : E → ℝ) x x = 0) := by
  have hmass : ∫ x : E, gaussianEquilibriumND x = 1 := by
    have h := TauCeti.integral_heatKernel (E := E) (t := (1 / 2 : ℝ)) (by norm_num)
    have heq : (gaussianEquilibriumND : E → ℝ) = TauCeti.heatKernel (1 / 2 : ℝ) := by
      ext x; rw [gaussianEquilibriumND_def, TauCeti.heatKernel_apply]; ring_nf
    rwa [heq]
  refine ⟨hmass, fun x ↦ ?_⟩
  have hK : (gaussianEquilibriumND : E → ℝ) = TauCeti.heatKernel (1 / 2 : ℝ) := by
    ext z; rw [gaussianEquilibriumND_def, TauCeti.heatKernel_apply]; ring_nf
  have hlap : Δ (gaussianEquilibriumND : E → ℝ) x =
      (‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)) * gaussianEquilibriumND x := by
    rw [hK, TauCeti.laplacian_heatKernel]; ring
  have hfderiv : fderiv ℝ (gaussianEquilibriumND : E → ℝ) x x =
      -(‖x‖ ^ 2) * gaussianEquilibriumND x := by
    have hd1 : HasFDerivAt (fun z : E ↦ -‖z‖ ^ 2 / 2) (-innerSL ℝ x) x := by
      have heq_f : (fun z : E ↦ -‖z‖ ^ 2 / 2) = fun z : E ↦ (-(1 / 2 : ℝ)) * ‖z‖ ^ 2 := by
        ext z; ring
      rw [heq_f]
      have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1 / 2 : ℝ))
      refine hd.congr_fderiv ?_
      ext v; simp [innerSL_apply_apply]
    have hd2 := hd1.exp.const_mul ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2))
    have hd_eq : (fun z : E ↦ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖z‖ ^ 2 / 2)) = gaussianEquilibriumND := rfl
    rw [hd_eq] at hd2
    rw [hd2.fderiv]
    simp only [smul_apply, neg_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul,
      gaussianEquilibriumND_def]
    ring
  rw [hlap, hfderiv]; ring

end StationaryGaussian

end

end Papers.arxiv_2510_09123
