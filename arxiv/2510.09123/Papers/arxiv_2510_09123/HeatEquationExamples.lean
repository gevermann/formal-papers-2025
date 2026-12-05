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

public import Papers.arxiv_2510_09123.FokkerPlanckND
public import Papers.arxiv_2510_09123.HeatEquationDecay

import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Heat Equation Decay Along Classical Solutions and Concrete Heat-Kernel Examples

This module applies the Fourier interpolation and ODE comparison estimates from
`Papers/arxiv_2510_09123/HeatEquationDecay.lean` to classical solutions `HeatEquationSol` of
Section 5 of Auricchio and Toscani, *"Energy distance and evolution problems: a promising tool for
kinetic equations"* (`arXiv:2510.09123`), constructs concrete Gaussian heat-kernel, linear-drift,
and Fokker–Planck solution instances, and provides a counterexample to the printed exponent in
Eq. `(5.9)`, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_09123.HeatEquationSol.hasDerivAt_energyDist_le`,
  `Papers.arxiv_2510_09123.HeatEquationSol.energyDist_poly_decay`,
  `Papers.arxiv_2510_09123.HeatEquationSol.energyDist_poly_decay_rate`: differential inequality
  and repaired polynomial `O(t^{-(2-α)/2})` energy-distance decay for `HeatEquationSol`.
* `Papers.arxiv_2510_09123.heatKernelSol`: fundamental shifted Gaussian heat-kernel solution
  `f(t, x) = (4π(t + t₀))^{-n/2} exp(-‖x - x₀‖² / (4(t + t₀)))` as a `HeatEquationSol`.
* `Papers.arxiv_2510_09123.linearDriftGaussianSol`,
  `Papers.arxiv_2510_09123.gaussianEquilibriumLinearFokkerPlanckND`: concrete rescaled-Gaussian
  solution to `∂_t f = ∇ · (x f)` (`LinearDriftSol`) and stationary Gaussian equilibrium
  solution to `∂_t f = Δf + ∇ · (x f)` (`LinearFokkerPlanckND`).
* `Papers.arxiv_2510_09123.heatEquation_poly_decay_exponent_erratum`: counterexample on shifted
  Gaussian heat-kernel solutions refuting the printed exponent `(2 - α) / 2` in Eq. `(5.9)`.

## Source correspondence

`Energy-RM.tex`, Section 5 (`\label{sec:heat}`, lines 594–613):
* Eqs. `(5.7)`–`(5.9)`:
  `HeatEquationSol.hasDerivAt_energyDist_le`, `HeatEquationSol.energyDist_poly_decay`,
  `HeatEquationSol.energyDist_poly_decay_rate`, `heatEquation_poly_decay_exponent_erratum`.
* Line 612 (fundamental Gaussian solution of the heat equation): `heatKernelSol`.

## Formalization Notes

In `Energy-RM.tex`, line 610 (Eq. `(5.9)`), the
exponent of `E_α(f₀, g₀)` in the denominator is printed as `(2 - α) / 2` instead of `2 / (2 - α)`;
`HeatEquationSol.energyDist_poly_decay` formalizes the corrected estimate and
`heatEquation_poly_decay_exponent_erratum` refutes the printed exponent on shifted Gaussian
heat-kernel solutions.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter InnerProductSpace Laplacian
open scoped Real ENNReal RealInnerProductSpace FourierTransform Convolution Topology

namespace Papers.arxiv_2510_09123

/-! ### Polynomial energy-distance decay along heat equation solutions -/

section HeatEquationSolDecay

private lemma integrable_norm_rpow_mul_heatSol {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (sol : HeatEquationSol E) {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : E ↦ ‖x‖ ^ α * sol.f t x) := by
  obtain ⟨ε, hε, B, hB, _, _, hbd, _⟩ := sol.loc_dom_ft t ht
  refine hB.mono' ((continuous_norm.rpow_const fun _ ↦ Or.inr hα0).aestronglyMeasurable.mul
    (sol.integrable t ht).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  have hnonneg : 0 ≤ sol.f t x := sol.nonneg t ht x
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hnonneg)]
  have hpow : ‖x‖ ^ α ≤ 1 + ‖x‖ ^ 2 := by
    rcases le_total ‖x‖ 1 with h | h
    · exact (Real.rpow_le_one (norm_nonneg _) h hα0).trans (by linarith [sq_nonneg ‖x‖])
    · have h2 := Real.rpow_le_rpow_of_exponent_le h hα2
      rw [Real.rpow_two] at h2; linarith
  have hbx : sol.f t x ≤ B x := (le_abs_self _).trans (hbd x t (Metric.mem_ball_self hε)).1
  exact mul_le_mul hpow hbx hnonneg (by positivity)

private lemma bddAbove_fourierDistOne_heatSol {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (sol₁ sol₂ : HeatEquationSol E) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove (Set.range fun ξ : E ↦
      ‖paperCharFunDensity (sol₁.f t) ξ - paperCharFunDensity (sol₂.f t) ξ‖ / ‖ξ‖) := by
  have hm1 : Integrable (fun x : E ↦ ‖x‖ * sol₁.f t x) := by
    simpa using integrable_norm_rpow_mul_heatSol sol₁ zero_le_one one_le_two ht
  have hm2 : Integrable (fun x : E ↦ ‖x‖ * sol₂.f t x) := by
    simpa using integrable_norm_rpow_mul_heatSol sol₂ zero_le_one one_le_two ht
  refine bddAbove_fourierDistOne_range (sol₁.integrable t ht) (sol₂.integrable t ht)
    ((sol₁.mass_one t ht).trans (sol₂.mass_one t ht).symm) ?_
  refine (hm1.add hm2).mono' ((continuous_norm.aestronglyMeasurable).mul
    ((sol₁.integrable t ht).aestronglyMeasurable.sub
      (sol₂.integrable t ht).aestronglyMeasurable).norm) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)), Pi.add_apply]
  have hsub : |sol₁.f t x - sol₂.f t x| ≤ sol₁.f t x + sol₂.f t x :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (sol₁.nonneg t ht x),
      abs_of_nonneg (sol₂.nonneg t ht x)])
  calc ‖x‖ * |sol₁.f t x - sol₂.f t x| ≤ ‖x‖ * (sol₁.f t x + sol₂.f t x) :=
        mul_le_mul_of_nonneg_left hsub (norm_nonneg _)
    _ = ‖x‖ * sol₁.f t x + ‖x‖ * sol₂.f t x := by ring

private lemma dom_laplacian_heatSol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (sol : HeatEquationSol E) :
    ∀ t₀ ≥ 0, ∃ ε > 0, ∃ bound : E → ℝ, Integrable bound ∧
      (∀ᵐ x : E, ∀ s ∈ ball t₀ ε ∩ Ici 0, ‖Δ (sol.f s) x‖ ≤ bound x) := by
  intro t₀ ht₀
  obtain ⟨ε, hε, B, hB, _, _, hbd, _⟩ := sol.loc_dom_ft t₀ ht₀
  refine ⟨ε, hε, fun x ↦ (1 + ‖x‖ ^ 2) * B x, hB, ae_of_all _ fun x s hs ↦ ?_⟩
  rw [Real.norm_eq_abs, ← sol.pde s hs.2 x]
  have h1 : |sol.ft s x| ≤ B x := (hbd x s hs.1).2
  exact h1.trans (le_mul_of_one_le_left ((abs_nonneg _).trans h1) (by linarith [sq_nonneg ‖x‖]))

private lemma neg_abs_int_heatSol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 2 ≤ Module.finrank ℝ E) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (sol₁ sol₂ : HeatEquationSol E) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (-(2 - α)) *
      |(sol₁.f t p.1 - sol₂.f t p.1) * (sol₁.f t p.2 - sol₂.f t p.2)|) := by
  have hn2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hh_int : Integrable (fun x : E ↦ |sol₁.f t x - sol₂.f t x|) :=
    ((sol₁.integrable t ht).sub (sol₂.integrable t ht)).norm.congr
      (ae_of_all _ fun x ↦ Real.norm_eq_abs _)
  have hh_bd : ∃ M : ℝ, ∀ x : E, |(|sol₁.f t x - sol₂.f t x|)| ≤ M := by
    obtain ⟨M₁, hM₁⟩ := sol₁.bounded t ht
    obtain ⟨M₂, hM₂⟩ := sol₂.bounded t ht
    exact ⟨M₁ + M₂, fun x ↦ by rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hM₁ x) (hM₂ x))⟩
  exact (integrable_norm_sub_rpow_mul_prod_of_nonpos (s := -(2 - α)) (by linarith) (by linarith)
    hh_int hh_int hh_bd).congr (ae_of_all _ fun p ↦ by simp [abs_mul])

namespace HeatEquationSol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Energy dissipation differential inequality for two solutions of `∂_t f = Δf` (`n ≥ 2`,
`0 < α < 2`): `d/dt E_α(f₁(t), f₂(t)) = -2 α (n - 2 + α) E_{-(2-α)}(f₁(t), f₂(t))` and
`-2 α (n - 2 + α) E_{-(2-α)}(f₁(t), f₂(t)) ≤ -C E_α(f₁(t), f₂(t))^{(4-α)/(2-α)}`,
where `C = heatDecayConst n α (fourierDistOne (f₁ 0) (f₂ 0))`. -/
theorem hasDerivAt_energyDist_le (hn : 2 ≤ Module.finrank ℝ E) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (sol₁ sol₂ : HeatEquationSol E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ energyDistDensity α (sol₁.f s) (sol₂.f s))
      (-2 * α * ((Module.finrank ℝ E : ℝ) - 2 + α) *
        negEnergyDistDensity α (sol₁.f t) (sol₂.f t)) t ∧
      -2 * α * ((Module.finrank ℝ E : ℝ) - 2 + α) *
        negEnergyDistDensity α (sol₁.f t) (sol₂.f t) ≤
        -heatDecayConst (Module.finrank ℝ E) α (fourierDistOne (sol₁.f 0) (sol₂.f 0)) *
          energyDistDensity α (sol₁.f t) (sol₂.f t) ^ ((4 - α) / (2 - α)) := by
  refine ⟨HeatEquationSol.hasDerivAt_energyDist hn hα0 hα2 sol₁ sol₂ ht, ?_⟩
  set n := Module.finrank ℝ E
  set d₀ := fourierDistOne (sol₁.f 0) (sol₂.f 0)
  set dt := fourierDistOne (sol₁.f t) (sol₂.f t)
  set E_pos := energyDistDensity α (sol₁.f t) (sol₂.f t)
  set E_neg := negEnergyDistDensity α (sol₁.f t) (sol₂.f t)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2a : 0 < 2 - α := by linarith
  have h4a : 0 < 4 - α := by linarith
  have hfα := integrable_norm_rpow_mul_heatSol sol₁ hα0.le hα2.le ht
  have hgα := integrable_norm_rpow_mul_heatSol sol₂ hα0.le hα2.le ht
  have h_abs := neg_abs_int_heatSol hn hα0 hα2 sol₁ sol₂ ht
  have hE_pos_nn : 0 ≤ E_pos := energyDistDensity_nonneg hα0 hα2
    (sol₁.integrable t ht).aestronglyMeasurable (sol₂.integrable t ht).aestronglyMeasurable
    (ae_of_all _ (sol₁.nonneg t ht)) (ae_of_all _ (sol₂.nonneg t ht))
    (sol₁.integrable t ht) (sol₂.integrable t ht)
    (sol₁.mass_one t ht) (sol₂.mass_one t ht) hfα hgα
  have hE_neg_nn : 0 ≤ E_neg :=
    negEnergyDistDensity_nonneg hn hα0 hα2 (sol₁.integrable t ht) (sol₂.integrable t ht) h_abs
  have hant := fourierDistOne_heat_antitone sol₁.integrable sol₂.integrable
    sol₁.contDiff_x sol₂.contDiff_x sol₁.integrable_fderiv sol₂.integrable_fderiv
    sol₁.integrable_iteratedFDeriv_two sol₂.integrable_iteratedFDeriv_two
    (fun s hs x ↦ by rw [← sol₁.pde s hs x]; exact sol₁.hasDerivAt_t s hs x)
    (fun s hs x ↦ by rw [← sol₂.pde s hs x]; exact sol₂.hasDerivAt_t s hs x)
    (dom_laplacian_heatSol sol₁) (dom_laplacian_heatSol sol₂)
    le_rfl ht (bddAbove_fourierDistOne_heatSol sol₁ sol₂ le_rfl)
  have hdt_le : dt ≤ d₀ := hant.2
  have hdt_nn : 0 ≤ dt := fourierDistOne_nonneg _ _
  have hd₀_nn : 0 ≤ d₀ := hdt_nn.trans hdt_le
  have hinterp : E_pos ≤ heatInterpConstD n α * dt ^ (4 / (4 - α)) *
      E_neg ^ ((2 - α) / (4 - α)) :=
    energyDistDensity_le_heatInterp hn hα0 hα2
      (ae_of_all _ (sol₁.nonneg t ht)) (ae_of_all _ (sol₂.nonneg t ht))
      (sol₁.integrable t ht) (sol₂.integrable t ht)
      (sol₁.mass_one t ht) (sol₂.mass_one t ht) hfα hgα h_abs hant.1
  rcases eq_or_lt_of_le hd₀_nn with hd0 | hd0_pos
  · have hdt0 : dt = 0 := le_antisymm (hd0 ▸ hdt_le) hdt_nn
    rw [hdt0, Real.zero_rpow (by positivity), mul_zero, zero_mul] at hinterp
    have hEp0 : E_pos = 0 := le_antisymm hinterp hE_pos_nn
    have hC0 : heatDecayConst n α d₀ = 0 := by
      have hexp_ne : -((4 - α) / (2 - α)) ≠ 0 := by
        have hp : 0 < (4 - α) / (2 - α) := div_pos h4a h2a
        linarith
      rw [heatDecayConst_def, ← hd0, Real.zero_rpow (by positivity), mul_zero,
        Real.zero_rpow hexp_ne, mul_zero]
    rw [hEp0, hC0, neg_zero, zero_mul]
    have hcoef : 0 ≤ 2 * α * ((n : ℝ) - 2 + α) := by positivity
    nlinarith
  · have hD_pos : 0 < heatInterpConstD n α := heatInterpConstD_pos hn hα0 hα2
    let K : ℝ := heatInterpConstD n α * d₀ ^ (4 / (4 - α))
    have hK_pos : 0 < K := by positivity
    have hinterp₀ : E_pos ≤ K * E_neg ^ ((2 - α) / (4 - α)) :=
      hinterp.trans (by dsimp only [K]; gcongr)
    have hp_pos : 0 < (4 - α) / (2 - α) := by positivity
    have hpow := Real.rpow_le_rpow hE_pos_nn hinterp₀ hp_pos.le
    rw [Real.mul_rpow hK_pos.le (Real.rpow_nonneg hE_neg_nn _),
      ← Real.rpow_mul hE_neg_nn,
      show ((2 - α) / (4 - α)) * ((4 - α) / (2 - α)) = 1 by field_simp [h2a.ne', h4a.ne'],
      Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow
      (Real.rpow_nonneg hK_pos.le (-((4 - α) / (2 - α))))
    rw [← mul_assoc, ← Real.rpow_add hK_pos, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
    have hcoef_pos : 0 < 2 * α * ((n : ℝ) - 2 + α) := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hmul hcoef_pos.le
    rw [← mul_assoc, ← heatDecayConst_def] at hscaled
    linarith

private lemma heatDecayConst_pos_of_energyDist_pos (hn : 2 ≤ Module.finrank ℝ E) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (sol₁ sol₂ : HeatEquationSol E)
    (hpos : 0 < energyDistDensity α (sol₁.f 0) (sol₂.f 0)) :
    0 < heatDecayConst (Module.finrank ℝ E) α (fourierDistOne (sol₁.f 0) (sol₂.f 0)) := by
  have hd_nn : 0 ≤ fourierDistOne (sol₁.f 0) (sol₂.f 0) := fourierDistOne_nonneg _ _
  have hd_pos : 0 < fourierDistOne (sol₁.f 0) (sol₂.f 0) := by
    refine lt_of_le_of_ne hd_nn (Ne.symm fun hd0 ↦ ?_)
    have hinterp := energyDistDensity_le_heatInterp hn hα0 hα2
      (ae_of_all _ (sol₁.nonneg 0 le_rfl)) (ae_of_all _ (sol₂.nonneg 0 le_rfl))
      (sol₁.integrable 0 le_rfl) (sol₂.integrable 0 le_rfl)
      (sol₁.mass_one 0 le_rfl) (sol₂.mass_one 0 le_rfl)
      (integrable_norm_rpow_mul_heatSol sol₁ hα0.le hα2.le le_rfl)
      (integrable_norm_rpow_mul_heatSol sol₂ hα0.le hα2.le le_rfl)
      (neg_abs_int_heatSol hn hα0 hα2 sol₁ sol₂ le_rfl)
      (bddAbove_fourierDistOne_heatSol sol₁ sol₂ le_rfl)
    have h4a : (4 / (4 - α) : ℝ) ≠ 0 := by
      have : 0 < 4 - α := by linarith
      positivity
    rw [hd0, Real.zero_rpow h4a, mul_zero, zero_mul] at hinterp
    linarith
  exact heatDecayConst_pos hn hα0 hα2 hd_pos

/-- Repaired polynomial decay estimate for two distinct solutions of the heat equation (`n ≥ 2`,
`0 < α < 2`):
`E_α(f₁(t), f₂(t)) ≤ (1 / E_α(f₁(0), f₂(0))^{2/(2-α)} + C (2/(2-α)) t)^{-(2-α)/2}`. -/
theorem energyDist_poly_decay (hn : 2 ≤ Module.finrank ℝ E) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (sol₁ sol₂ : HeatEquationSol E)
    (hpos : 0 < energyDistDensity α (sol₁.f 0) (sol₂.f 0)) {t : ℝ} (ht : 0 ≤ t) :
    energyDistDensity α (sol₁.f t) (sol₂.f t) ≤
      (1 / energyDistDensity α (sol₁.f 0) (sol₂.f 0) ^ (2 / (2 - α)) +
        heatDecayConst (Module.finrank ℝ E) α (fourierDistOne (sol₁.f 0) (sol₂.f 0)) *
          (2 / (2 - α)) * t) ^ (-(2 - α) / 2) := by
  have hC := heatDecayConst_pos_of_energyDist_pos hn hα0 hα2 sol₁ sol₂ hpos
  refine rpow_decay_of_hasDerivAt_le hα2 hC.le ?_ hpos
    (fun s hs ↦ (hasDerivAt_energyDist_le hn hα0 hα2 sol₁ sol₂ hs).1)
    (fun s hs ↦ (hasDerivAt_energyDist_le hn hα0 hα2 sol₁ sol₂ hs).2) ht
  intro s hs
  exact energyDistDensity_nonneg hα0 hα2
    (sol₁.integrable s hs).aestronglyMeasurable (sol₂.integrable s hs).aestronglyMeasurable
    (ae_of_all _ (sol₁.nonneg s hs)) (ae_of_all _ (sol₂.nonneg s hs))
    (sol₁.integrable s hs) (sol₂.integrable s hs)
    (sol₁.mass_one s hs) (sol₂.mass_one s hs)
    (integrable_norm_rpow_mul_heatSol sol₁ hα0.le hα2.le hs)
    (integrable_norm_rpow_mul_heatSol sol₂ hα0.le hα2.le hs)

/-- Explicit polynomial `O(t^{-(2-α)/2})` decay rate for two distinct solutions of the heat
equation (`n ≥ 2`, `0 < α < 2`, `t > 0`), with strictly positive decay constant
`C(α, n, d₁(f₀, g₀)) > 0`. -/
theorem energyDist_poly_decay_rate (hn : 2 ≤ Module.finrank ℝ E) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (sol₁ sol₂ : HeatEquationSol E)
    (hpos : 0 < energyDistDensity α (sol₁.f 0) (sol₂.f 0)) {t : ℝ} (ht : 0 < t) :
    0 < heatDecayConst (Module.finrank ℝ E) α (fourierDistOne (sol₁.f 0) (sol₂.f 0)) ∧
      energyDistDensity α (sol₁.f t) (sol₂.f t) ≤
        (heatDecayConst (Module.finrank ℝ E) α (fourierDistOne (sol₁.f 0) (sol₂.f 0)) *
          (2 / (2 - α))) ^ (-(2 - α) / 2) * t ^ (-(2 - α) / 2) := by
  have hC := heatDecayConst_pos_of_energyDist_pos hn hα0 hα2 sol₁ sol₂ hpos
  refine ⟨hC, rpow_decay_rate_of_hasDerivAt_le hα2 hC ?_ hpos
    (fun s hs ↦ (hasDerivAt_energyDist_le hn hα0 hα2 sol₁ sol₂ hs).1)
    (fun s hs ↦ (hasDerivAt_energyDist_le hn hα0 hα2 sol₁ sol₂ hs).2) ht⟩
  intro s hs
  exact energyDistDensity_nonneg hα0 hα2
    (sol₁.integrable s hs).aestronglyMeasurable (sol₂.integrable s hs).aestronglyMeasurable
    (ae_of_all _ (sol₁.nonneg s hs)) (ae_of_all _ (sol₂.nonneg s hs))
    (sol₁.integrable s hs) (sol₂.integrable s hs)
    (sol₁.mass_one s hs) (sol₂.mass_one s hs)
    (integrable_norm_rpow_mul_heatSol sol₁ hα0.le hα2.le hs)
    (integrable_norm_rpow_mul_heatSol sol₂ hα0.le hα2.le hs)

end HeatEquationSol

end HeatEquationSolDecay

/-! ### Concrete Gaussian Solutions and Eq. `(5.9)` Counterexample -/

section ConcreteHeatExamples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_one_add_norm_sq_mul_heatKernel {s : ℝ} (hs : 0 < s) (x₀ : E) :
    Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * TauCeti.heatKernel s (x - x₀)) := by
  obtain ⟨C, hC, hbd⟩ := TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := E) hs 2
  have hint : Integrable (fun x : E ↦ ((1 + ‖x₀‖) ^ 2 * C) *
      TauCeti.heatKernel (2 * s) (x - x₀)) :=
    ((TauCeti.integrable_heatKernel (E := E) (by positivity)).comp_sub_right x₀).const_mul _
  refine hint.mono' ((continuous_const.add (continuous_norm.pow 2)).aestronglyMeasurable.mul
    ((TauCeti.contDiff_heatKernel s (k := 2)).continuous.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  have hk_nn : 0 ≤ TauCeti.heatKernel s (x - x₀) := (TauCeti.heatKernel_pos hs _).le
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hk_nn)]
  have h1 : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x₀‖) ^ 2 * (1 + ‖x - x₀‖) ^ 2 := by
    have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - x₀) x₀
    calc 1 + ‖x‖ ^ 2 ≤ 1 + (‖x - x₀‖ + ‖x₀‖) ^ 2 := by gcongr
      _ ≤ ((1 + ‖x₀‖) * (1 + ‖x - x₀‖)) ^ 2 := by
          have ha : 0 ≤ ‖x - x₀‖ := norm_nonneg _
          have hb : 0 ≤ ‖x₀‖ := norm_nonneg _
          have hlin : 1 + ‖x - x₀‖ + ‖x₀‖ ≤ (1 + ‖x₀‖) * (1 + ‖x - x₀‖) := by nlinarith
          calc 1 + (‖x - x₀‖ + ‖x₀‖) ^ 2 ≤ (1 + ‖x - x₀‖ + ‖x₀‖) ^ 2 := by nlinarith
            _ ≤ ((1 + ‖x₀‖) * (1 + ‖x - x₀‖)) ^ 2 := by gcongr
      _ = (1 + ‖x₀‖) ^ 2 * (1 + ‖x - x₀‖) ^ 2 := by ring
  calc (1 + ‖x‖ ^ 2) * TauCeti.heatKernel s (x - x₀)
      ≤ ((1 + ‖x₀‖) ^ 2 * (1 + ‖x - x₀‖) ^ 2) * TauCeti.heatKernel s (x - x₀) :=
        mul_le_mul_of_nonneg_right h1 hk_nn
    _ = (1 + ‖x₀‖) ^ 2 * ((1 + ‖x - x₀‖) ^ 2 * TauCeti.heatKernel s (x - x₀)) := by ring
    _ ≤ (1 + ‖x₀‖) ^ 2 * (C * TauCeti.heatKernel (2 * s) (x - x₀)) :=
        mul_le_mul_of_nonneg_left (hbd (x - x₀)) (by positivity)
    _ = ((1 + ‖x₀‖) ^ 2 * C) * TauCeti.heatKernel (2 * s) (x - x₀) := by ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma abs_laplacian_heatKernel_le {s : ℝ} (hs : 0 < s) (z : E) :
    |Δ (TauCeti.heatKernel s : E → ℝ) z| ≤
      (1 / (4 * s ^ 2) + (Module.finrank ℝ E : ℝ) / (2 * s)) *
        (1 + ‖z‖ ^ 2) * TauCeti.heatKernel s z := by
  rw [TauCeti.laplacian_heatKernel, abs_mul,
    abs_of_pos (TauCeti.heatKernel_pos hs z)]
  have habs : |‖z‖ ^ 2 / (4 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)| ≤
      (1 / (4 * s ^ 2) + (Module.finrank ℝ E : ℝ) / (2 * s)) * (1 + ‖z‖ ^ 2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have h1 : ‖z‖ ^ 2 / (4 * s ^ 2) = 1 / (4 * s ^ 2) * ‖z‖ ^ 2 := by ring
    rw [h1]
    nlinarith [sq_nonneg ‖z‖, show (0 : ℝ) < 1 / (4 * s ^ 2) by positivity,
      show (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / (2 * s) by positivity]
  exact mul_le_mul_of_nonneg_right habs (TauCeti.heatKernel_pos hs z).le

/-- Fundamental shifted Gaussian heat-kernel solution
`f(t, x) = (4π(t + t₀))^{-n/2} exp(-‖x - x₀‖² / (4(t + t₀)))` (`t₀ > 0`, `x₀ : E`) to the
multidimensional linear diffusion equation `∂_t f = Δf`. When `x₀ = 0`, this is the Gaussian
fundamental solution of zero mean and variance `2(t + t₀)`. -/
def heatKernelSol {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : E) : HeatEquationSol E where
  f t x := TauCeti.heatKernel (t + t₀) (x - x₀)
  ft t x := Δ (TauCeti.heatKernel (t + t₀) : E → ℝ) (x - x₀)
  nonneg t _ x := (TauCeti.heatKernel_pos (by linarith) _).le
  integrable t ht := (TauCeti.integrable_heatKernel (by linarith)).comp_sub_right x₀
  mass_one t ht := by
    rw [MeasureTheory.integral_sub_right_eq_self]
    exact TauCeti.integral_heatKernel (by linarith)
  contDiff_x t _ := (TauCeti.contDiff_heatKernel (t + t₀)).comp (contDiff_id.sub contDiff_const)
  integrable_fderiv t ht := by
    have heq : fderiv ℝ (fun y : E ↦ TauCeti.heatKernel (t + t₀) (y - x₀)) =
        fun y : E ↦ fderiv ℝ (TauCeti.heatKernel (t + t₀) : E → ℝ) (y - x₀) := by
      ext y v
      have hd := ((TauCeti.contDiff_heatKernel (t + t₀) (k := 2)).differentiable
        two_ne_zero (y - x₀)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)
      simpa [Function.comp_def] using congr_fun (congr_arg DFunLike.coe hd.fderiv) v
    rw [heq]
    have h1 := (TauCeti.integrable_iteratedFDeriv_heatKernel (E := E)
      (by linarith : 0 < t + t₀) 1).comp_sub_right x₀
    refine h1.norm.mono' (((TauCeti.contDiff_heatKernel (t + t₀) (k := 2)).continuous_fderiv
      two_ne_zero).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_iteratedFDeriv_one]
  integrable_iteratedFDeriv_two t ht := by
    have heq : iteratedFDeriv ℝ 2 (fun y : E ↦ TauCeti.heatKernel (t + t₀) (y - x₀)) =
        fun y : E ↦ iteratedFDeriv ℝ 2 (TauCeti.heatKernel (t + t₀) : E → ℝ) (y - x₀) := by
      ext y m
      simpa [sub_eq_add_neg] using
        congr_fun (congr_arg DFunLike.coe
          (iteratedFDeriv_comp_add_right (𝕜 := ℝ)
            (f := (TauCeti.heatKernel (t + t₀) : E → ℝ)) 2 (-x₀) y)) m
    rw [heq]
    exact (TauCeti.integrable_iteratedFDeriv_heatKernel (E := E)
      (by linarith : 0 < t + t₀) 2).comp_sub_right x₀
  hasDerivAt_t t ht x := by
    simpa [Function.comp_def, mul_one] using
      (TauCeti.hasDerivAt_heatKernel (by linarith : 0 < t + t₀) (x - x₀)).comp t
        ((hasDerivAt_id t).add_const t₀)
  integrable_ft t ht := by
    set s := t + t₀
    have hs : 0 < s := by linarith
    let C0 := 1 / (4 * s ^ 2) + (Module.finrank ℝ E : ℝ) / (2 * s)
    have hint :=
      ((integrable_one_add_norm_sq_mul_heatKernel (E := E) hs 0).comp_sub_right x₀).const_mul C0
    refine hint.mono' (((TauCeti.contDiff_heatKernel s).continuous_laplacian).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    simpa [C0, sub_zero, mul_assoc] using abs_laplacian_heatKernel_le hs (x - x₀)
  bounded t ht := ⟨(4 * Real.pi * (t + t₀)) ^ (-(Module.finrank ℝ E : ℝ) / 2), fun x ↦ by
    rw [abs_of_pos (TauCeti.heatKernel_pos (by linarith) _)]
    exact TauCeti.heatKernel_le (by linarith) _⟩
  loc_dom_ft t₁ ht₁ := by
    let ε := t₀ / 2
    have hε : 0 < ε := by positivity
    let s₁ := t₀ / 2
    let s₂ := t₁ + 5 * t₀ / 2
    have hs₁ : 0 < s₁ := by positivity
    have hs₂ : 0 < s₂ := by positivity
    let K_scale := (s₂ / s₁) ^ ((Module.finrank ℝ E : ℝ) / 2)
    have hK_scale : 0 < K_scale := by positivity
    let C_lap := 1 / (4 * s₁ ^ 2) + (Module.finrank ℝ E : ℝ) / (2 * s₁)
    obtain ⟨C_poly, hC_poly, hpoly⟩ :=
      TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := E) hs₂ 2
    let C_tot := K_scale * C_poly + C_lap * K_scale * C_poly
    have hdom_int : Integrable (fun x : E ↦
        (1 + ‖x‖ ^ 2) * (C_tot * TauCeti.heatKernel (2 * s₂) (x - x₀))) :=
      ((integrable_one_add_norm_sq_mul_heatKernel (E := E)
        (by positivity : 0 < 2 * s₂) x₀).const_mul C_tot).congr
        (ae_of_all _ fun x ↦ by ring)
    refine ⟨ε, hε, fun x ↦ C_tot * TauCeti.heatKernel (2 * s₂) (x - x₀),
      hdom_int, ?_, ?_, ?_, ?_⟩
    · intro t _
      exact ((TauCeti.contDiff_heatKernel (t + t₀) (k := 2)).continuous.comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable
    · intro t _
      exact ((TauCeti.contDiff_heatKernel (t + t₀)).continuous_laplacian.comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable
    · intro x t ht_ball
      have hdist : |t - t₁| < ε := by simpa [Real.dist_eq] using ht_ball
      have hlo : s₁ < t + t₀ := by
        have := (abs_lt.mp hdist).1
        dsimp only [s₁, ε] at *; linarith
      have hhi : t + t₀ ≤ s₂ := by
        have := (abs_lt.mp hdist).2
        dsimp only [s₂, ε] at *; linarith
      have hs_pos : 0 < t + t₀ := hs₁.trans hlo
      have hk_bound : TauCeti.heatKernel (t + t₀) (x - x₀) ≤
          K_scale * TauCeti.heatKernel s₂ (x - x₀) := by
        refine (TauCeti.heatKernel_le_mul_heatKernel hs_pos hhi (x - x₀)).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (TauCeti.heatKernel_pos hs₂ _).le
        exact Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left hs₂.le hs₁ hlo.le) (by positivity)
      have hk_le_2s₂ : TauCeti.heatKernel s₂ (x - x₀) ≤
          C_poly * TauCeti.heatKernel (2 * s₂) (x - x₀) := by
        calc TauCeti.heatKernel s₂ (x - x₀)
            ≤ (1 + ‖x - x₀‖) ^ 2 * TauCeti.heatKernel s₂ (x - x₀) :=
              le_mul_of_one_le_left (TauCeti.heatKernel_pos hs₂ _).le
                (by nlinarith [norm_nonneg (x - x₀)])
          _ ≤ C_poly * TauCeti.heatKernel (2 * s₂) (x - x₀) := hpoly (x - x₀)
      refine ⟨?_, ?_⟩
      · rw [abs_of_pos (TauCeti.heatKernel_pos hs_pos _)]
        have hnn : 0 ≤ TauCeti.heatKernel (2 * s₂) (x - x₀) :=
          (TauCeti.heatKernel_pos (by positivity) _).le
        have hcoeff : K_scale * C_poly ≤ C_tot := by
          dsimp only [C_tot]
          linarith [show 0 ≤ C_lap * K_scale * C_poly by positivity]
        calc TauCeti.heatKernel (t + t₀) (x - x₀)
            ≤ K_scale * (C_poly * TauCeti.heatKernel (2 * s₂) (x - x₀)) :=
              hk_bound.trans (mul_le_mul_of_nonneg_left hk_le_2s₂ hK_scale.le)
          _ = (K_scale * C_poly) * TauCeti.heatKernel (2 * s₂) (x - x₀) := by ring
          _ ≤ C_tot * TauCeti.heatKernel (2 * s₂) (x - x₀) :=
              mul_le_mul_of_nonneg_right hcoeff hnn
      · calc |Δ (TauCeti.heatKernel (t + t₀) : E → ℝ) (x - x₀)|
            ≤ (1 / (4 * (t + t₀) ^ 2) + (Module.finrank ℝ E : ℝ) / (2 * (t + t₀))) *
                (1 + ‖x - x₀‖ ^ 2) * TauCeti.heatKernel (t + t₀) (x - x₀) :=
              abs_laplacian_heatKernel_le hs_pos (x - x₀)
          _ ≤ C_lap * ((1 + ‖x - x₀‖) ^ 2 * (K_scale * TauCeti.heatKernel s₂ (x - x₀))) := by
              have hcoef_le : 1 / (4 * (t + t₀) ^ 2) + (Module.finrank ℝ E : ℝ) / (2 * (t + t₀)) ≤
                  C_lap := by
                dsimp only [C_lap]
                gcongr
              have hsq_le : 1 + ‖x - x₀‖ ^ 2 ≤ (1 + ‖x - x₀‖) ^ 2 := by
                nlinarith [norm_nonneg (x - x₀)]
              have hk_pos : 0 ≤ TauCeti.heatKernel (t + t₀) (x - x₀) :=
                (TauCeti.heatKernel_pos hs_pos _).le
              calc (1 / (4 * (t + t₀) ^ 2) + (Module.finrank ℝ E : ℝ) / (2 * (t + t₀))) *
                    (1 + ‖x - x₀‖ ^ 2) * TauCeti.heatKernel (t + t₀) (x - x₀)
                  ≤ (C_lap * (1 + ‖x - x₀‖) ^ 2) * (K_scale * TauCeti.heatKernel s₂ (x - x₀)) :=
                    mul_le_mul (mul_le_mul hcoef_le hsq_le (by positivity) (by positivity))
                      hk_bound hk_pos (by positivity)
                _ = C_lap * ((1 + ‖x - x₀‖) ^ 2 * (K_scale * TauCeti.heatKernel s₂ (x - x₀))) := by
                    ring
          _ = C_lap * K_scale * ((1 + ‖x - x₀‖) ^ 2 * TauCeti.heatKernel s₂ (x - x₀)) := by ring
          _ ≤ C_lap * K_scale * (C_poly * TauCeti.heatKernel (2 * s₂) (x - x₀)) :=
              mul_le_mul_of_nonneg_left (hpoly (x - x₀)) (by positivity)
          _ ≤ C_tot * TauCeti.heatKernel (2 * s₂) (x - x₀) := by
              have hnn : 0 ≤ TauCeti.heatKernel (2 * s₂) (x - x₀) :=
                (TauCeti.heatKernel_pos (by positivity) _).le
              have hcoeff : C_lap * K_scale * C_poly ≤ C_tot := by
                dsimp only [C_tot]
                linarith [mul_nonneg hK_scale.le hC_poly.le]
              calc C_lap * K_scale * (C_poly * TauCeti.heatKernel (2 * s₂) (x - x₀))
                  = (C_lap * K_scale * C_poly) * TauCeti.heatKernel (2 * s₂) (x - x₀) := by ring
                _ ≤ C_tot * TauCeti.heatKernel (2 * s₂) (x - x₀) :=
                    mul_le_mul_of_nonneg_right hcoeff hnn
    · intro x t ht_ball
      have hdist : |t - t₁| < ε := by simpa [Real.dist_eq] using ht_ball
      have hs_pos : 0 < t + t₀ := by
        have := (abs_lt.mp hdist).1
        dsimp only [ε] at *; linarith
      simpa [Function.comp_def, mul_one] using
        (TauCeti.hasDerivAt_heatKernel hs_pos (x - x₀)).comp t
          ((hasDerivAt_id t).add_const t₀)
  pde t _ x := by
    simpa [sub_eq_add_neg] using
      (congr_fun (TauCeti.laplacian_comp_add_right
        (TauCeti.heatKernel (t + t₀) : E → ℝ) (-x₀)) x).symm

/-- Rescaled Gaussian solution `f(t, x) = TauCeti.heatKernel (exp(-2(t + t₀)) / 2) x` (`t₀ : ℝ`)
to the multidimensional linear drift equation `∂_t f = ∇ · (x f)` (`LinearDriftSol`). -/
def linearDriftGaussianSol (t₀ : ℝ) : LinearDriftSol E where
  f t x := TauCeti.heatKernel (Real.exp (-2 * (t + t₀)) / 2) x
  ft t x := (-2 * (Real.exp (-2 * (t + t₀)) / 2)) *
    Δ (TauCeti.heatKernel (Real.exp (-2 * (t + t₀)) / 2) : E → ℝ) x
  fx t x := fderiv ℝ (TauCeti.heatKernel (Real.exp (-2 * (t + t₀)) / 2) : E → ℝ) x
  nonneg t _ x := (TauCeti.heatKernel_pos (by positivity) x).le
  integrable t _ := TauCeti.integrable_heatKernel (by positivity)
  mass_one t _ := TauCeti.integral_heatKernel (by positivity)
  hasDerivAt_t t _ x := by
    have hs_pos : 0 < Real.exp (-2 * (t + t₀)) / 2 := by positivity
    have hs_deriv : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * (u + t₀)) / 2)
        (-2 * (Real.exp (-2 * (t + t₀)) / 2)) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ -2 * (u + t₀)) (-2) t := by
        simpa using ((hasDerivAt_id t).add_const t₀).const_mul (-2 : ℝ)
      exact (h1.exp.div_const 2).congr_deriv (by ring)
    simpa [Function.comp_def, mul_comm] using
      (TauCeti.hasDerivAt_heatKernel hs_pos x).comp t hs_deriv
  hasFDerivAt_x t _ x :=
    ((TauCeti.contDiff_heatKernel (Real.exp (-2 * (t + t₀)) / 2) (k := 2)).differentiable
      two_ne_zero x).hasFDerivAt
  continuous_fx t _ :=
    (TauCeti.contDiff_heatKernel (Real.exp (-2 * (t + t₀)) / 2) (k := 2)).continuous_fderiv
      two_ne_zero
  integrable_ft t _ := by
    set s := Real.exp (-2 * (t + t₀)) / 2
    have hs : 0 < s := by positivity
    let C0 := (2 * s) * (1 / (4 * s ^ 2) + (Module.finrank ℝ E : ℝ) / (2 * s))
    have hint :=
      ((integrable_one_add_norm_sq_mul_heatKernel (E := E) hs 0).const_mul C0).congr
        (ae_of_all _ fun x ↦ by simp only [sub_zero]; dsimp only [C0])
    refine hint.mono' ((TauCeti.contDiff_heatKernel s).continuous_laplacian.const_mul
      (-2 * s)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have habs2s : |-2 * s| = 2 * s := by
      rw [show (-2 : ℝ) * s = -(2 * s) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [Real.norm_eq_abs, abs_mul, habs2s]
    calc 2 * s * |Δ (TauCeti.heatKernel s : E → ℝ) x|
        ≤ 2 * s * ((1 / (4 * s ^ 2) + (Module.finrank ℝ E : ℝ) / (2 * s)) *
            (1 + ‖x‖ ^ 2) * TauCeti.heatKernel s x) :=
          mul_le_mul_of_nonneg_left (abs_laplacian_heatKernel_le hs x) (by positivity)
      _ = C0 * ((1 + ‖x‖ ^ 2) * TauCeti.heatKernel s x) := by dsimp only [C0]; ring
  bounded_mul_norm t _ := by
    set s := Real.exp (-2 * (t + t₀)) / 2
    have hs : 0 < s := by positivity
    obtain ⟨C, _, hbd⟩ := TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := E) hs 1
    refine ⟨C * (4 * Real.pi * (2 * s)) ^ (-(Module.finrank ℝ E : ℝ) / 2), fun x ↦ ?_⟩
    rw [abs_of_pos (TauCeti.heatKernel_pos hs x)]
    calc (1 + ‖x‖) * TauCeti.heatKernel s x
        ≤ C * TauCeti.heatKernel (2 * s) x := by simpa using hbd x
      _ ≤ C * (4 * Real.pi * (2 * s)) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
          have hk := TauCeti.heatKernel_le (E := E) (by positivity : 0 < 2 * s) x
          have hC_nn : 0 ≤ C := by
            have h0 := hbd 0
            simp only [norm_zero, add_zero, pow_one, one_mul] at h0
            exact nonneg_of_mul_nonneg_left ((TauCeti.heatKernel_pos hs 0).le.trans h0)
              (TauCeti.heatKernel_pos (by positivity) 0)
          exact mul_le_mul_of_nonneg_left hk hC_nn
  loc_dom_ft t₁ _ := by
    let s₁ := Real.exp (-2 * (t₁ + 1 + t₀)) / 2
    let s₂ := Real.exp (-2 * (t₁ - 1 + t₀)) / 2
    have hs₁ : 0 < s₁ := by positivity
    have hs₂ : 0 < s₂ := by positivity
    let K_scale := (s₂ / s₁) ^ ((Module.finrank ℝ E : ℝ) / 2)
    have hK_scale : 0 < K_scale := by positivity
    let C_lap := 1 / (4 * s₁ ^ 2) + (Module.finrank ℝ E : ℝ) / (2 * s₁)
    obtain ⟨C_poly, hC_poly, hpoly⟩ :=
      TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := E) hs₂ 2
    let C_tot := K_scale * C_poly + (2 * s₂) * C_lap * K_scale * C_poly
    have hdom_int : Integrable (fun x : E ↦
        (1 + ‖x‖ ^ 2) * (C_tot * TauCeti.heatKernel (2 * s₂) x)) :=
      ((integrable_one_add_norm_sq_mul_heatKernel (E := E)
        (by positivity : 0 < 2 * s₂) 0).const_mul C_tot).congr
        (ae_of_all _ fun x ↦ by simp only [sub_zero]; ring)
    refine ⟨1, zero_lt_one, fun x ↦ C_tot * TauCeti.heatKernel (2 * s₂) x,
      hdom_int, ?_, ?_, ?_, ?_⟩
    · intro t _
      exact (TauCeti.contDiff_heatKernel (Real.exp (-2 * (t + t₀)) / 2)
        (k := 2)).continuous.aestronglyMeasurable
    · intro t _
      exact ((TauCeti.contDiff_heatKernel
        (Real.exp (-2 * (t + t₀)) / 2)).continuous_laplacian.const_mul
        (-2 * (Real.exp (-2 * (t + t₀)) / 2))).aestronglyMeasurable
    · intro x t ht_ball
      have hdist : |t - t₁| < 1 := by simpa [Real.dist_eq] using ht_ball
      have hlo_t : t₁ - 1 < t := by linarith [(abs_lt.mp hdist).1]
      have hhi_t : t < t₁ + 1 := by linarith [(abs_lt.mp hdist).2]
      set s := Real.exp (-2 * (t + t₀)) / 2
      have hs_pos : 0 < s := by positivity
      have hlo : s₁ < s :=
        div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (by linarith)) zero_lt_two
      have hhi : s ≤ s₂ :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) zero_le_two
      have hk_bound : TauCeti.heatKernel s x ≤ K_scale * TauCeti.heatKernel s₂ x := by
        refine (TauCeti.heatKernel_le_mul_heatKernel hs_pos hhi x).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (TauCeti.heatKernel_pos hs₂ _).le
        exact Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left hs₂.le hs₁ hlo.le) (by positivity)
      have hk_le_2s₂ : TauCeti.heatKernel s₂ x ≤ C_poly * TauCeti.heatKernel (2 * s₂) x := by
        calc TauCeti.heatKernel s₂ x
            ≤ (1 + ‖x‖) ^ 2 * TauCeti.heatKernel s₂ x :=
              le_mul_of_one_le_left (TauCeti.heatKernel_pos hs₂ _).le
                (by nlinarith [norm_nonneg x])
          _ ≤ C_poly * TauCeti.heatKernel (2 * s₂) x := hpoly x
      have hnn : 0 ≤ TauCeti.heatKernel (2 * s₂) x :=
        (TauCeti.heatKernel_pos (by positivity) _).le
      refine ⟨?_, ?_⟩
      · rw [abs_of_pos (TauCeti.heatKernel_pos hs_pos _)]
        have hcoeff : K_scale * C_poly ≤ C_tot := by
          dsimp only [C_tot]
          linarith [show 0 ≤ (2 * s₂) * C_lap * K_scale * C_poly by positivity]
        calc TauCeti.heatKernel s x
            ≤ K_scale * (C_poly * TauCeti.heatKernel (2 * s₂) x) :=
              hk_bound.trans (mul_le_mul_of_nonneg_left hk_le_2s₂ hK_scale.le)
          _ = (K_scale * C_poly) * TauCeti.heatKernel (2 * s₂) x := by ring
          _ ≤ C_tot * TauCeti.heatKernel (2 * s₂) x :=
              mul_le_mul_of_nonneg_right hcoeff hnn
      · dsimp only
        have habs2s : |-2 * s| = 2 * s := by
          rw [show (-2 : ℝ) * s = -(2 * s) by ring, abs_neg, abs_of_pos (by positivity)]
        rw [abs_mul, habs2s]
        have hcoef_le : 1 / (4 * s ^ 2) + (Module.finrank ℝ E : ℝ) / (2 * s) ≤ C_lap := by
          dsimp only [C_lap]
          gcongr
        have hsq_le : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
        have hk_pos : 0 ≤ TauCeti.heatKernel s x := (TauCeti.heatKernel_pos hs_pos _).le
        have hcoeff : (2 * s₂) * C_lap * K_scale * C_poly ≤ C_tot := by
          dsimp only [C_tot]
          linarith [mul_nonneg hK_scale.le hC_poly.le]
        calc 2 * s * |Δ (TauCeti.heatKernel s : E → ℝ) x|
            ≤ (2 * s₂) * ((1 / (4 * s ^ 2) + (Module.finrank ℝ E : ℝ) / (2 * s)) *
                (1 + ‖x‖ ^ 2) * TauCeti.heatKernel s x) :=
              mul_le_mul (by linarith) (abs_laplacian_heatKernel_le hs_pos x)
                (abs_nonneg _) (by positivity)
          _ ≤ (2 * s₂) * (C_lap * (1 + ‖x‖) ^ 2 * (K_scale * TauCeti.heatKernel s₂ x)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul (mul_le_mul hcoef_le hsq_le (by positivity) (by positivity))
                hk_bound hk_pos (by positivity)
          _ = ((2 * s₂) * C_lap * K_scale) * ((1 + ‖x‖) ^ 2 * TauCeti.heatKernel s₂ x) := by ring
          _ ≤ ((2 * s₂) * C_lap * K_scale) * (C_poly * TauCeti.heatKernel (2 * s₂) x) :=
              mul_le_mul_of_nonneg_left (hpoly x) (by positivity)
          _ = ((2 * s₂) * C_lap * K_scale * C_poly) * TauCeti.heatKernel (2 * s₂) x := by ring
          _ ≤ C_tot * TauCeti.heatKernel (2 * s₂) x :=
              mul_le_mul_of_nonneg_right hcoeff hnn
    · intro x t _
      have hs_pos : 0 < Real.exp (-2 * (t + t₀)) / 2 := by positivity
      have hs_deriv : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * (u + t₀)) / 2)
          (-2 * (Real.exp (-2 * (t + t₀)) / 2)) t := by
        have h1 : HasDerivAt (fun u : ℝ ↦ -2 * (u + t₀)) (-2) t := by
          simpa using ((hasDerivAt_id t).add_const t₀).const_mul (-2 : ℝ)
        exact (h1.exp.div_const 2).congr_deriv (by ring)
      simpa [Function.comp_def, mul_comm] using
        (TauCeti.hasDerivAt_heatKernel hs_pos x).comp t hs_deriv
  pde t _ x := by
    set s := Real.exp (-2 * (t + t₀)) / 2
    have hs : 0 < s := by positivity
    have hf_eq : (TauCeti.heatKernel s : E → ℝ) =
        fun y : E ↦ (4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(1 / (4 * s)) * ⟪y, y⟫) := by
      ext y
      rw [TauCeti.heatKernel_apply, real_inner_self_eq_norm_sq]
      ring_nf
    have hinner : HasFDerivAt (fun y : E ↦ ⟪y, y⟫) ((2 : ℝ) • (innerSL ℝ x)) x := by
      refine ((hasFDerivAt_id x).inner (𝕜 := ℝ) (hasFDerivAt_id x)).congr_fderiv ?_
      ext v
      simp [fderivInnerCLM_apply, real_inner_comm v x, two_mul]
    have hexp_arg : HasFDerivAt (fun y : E ↦ -(1 / (4 * s)) * ⟪y, y⟫)
        ((-(1 / (2 * s))) • (innerSL ℝ x)) x := by
      refine (hinner.const_mul (-(1 / (4 * s)))).congr_fderiv ?_
      ext v
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    have hf_deriv : HasFDerivAt (TauCeti.heatKernel s : E → ℝ)
        (((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(1 / (4 * s)) * ⟪x, x⟫) * (-(1 / (2 * s)))) • (innerSL ℝ x)) x := by
      rw [hf_eq]
      refine ((hexp_arg.exp).const_mul
        ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2))).congr_fderiv ?_
      ext v
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    have hfx_xx : fderiv ℝ (TauCeti.heatKernel s : E → ℝ) x x =
        -(‖x‖ ^ 2 / (2 * s)) * TauCeti.heatKernel s x := by
      rw [hf_deriv.fderiv]
      simp only [smul_apply, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, smul_eq_mul]
      rw [TauCeti.heatKernel_apply]
      ring_nf
    rw [hfx_xx, TauCeti.laplacian_heatKernel]
    have hs_ne : s ≠ 0 := hs.ne'
    field_simp [hs_ne]
    ring

/-- Concrete exponential decay `E_α(f(t), g(t)) ≤ E_α(f₀, g₀) exp(-α t)` for two distinct
rescaled-Gaussian linear-drift solutions (`linearDriftGaussianSol 0` and
`linearDriftGaussianSol 1`). -/
theorem linearDriftGaussianSol_energyDist_exp_decay (hn : 1 ≤ Module.finrank ℝ E)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {t : ℝ} (ht : 0 ≤ t) :
    energyDistDensity α ((linearDriftGaussianSol (E := E) 0).f t)
      ((linearDriftGaussianSol (E := E) 1).f t) ≤
      energyDistDensity α ((linearDriftGaussianSol (E := E) 0).f 0)
        ((linearDriftGaussianSol (E := E) 1).f 0) * Real.exp (-α * t) :=
  LinearDriftSol.energyDist_exp_decay hn hα0 hα2
    (linearDriftGaussianSol 0) (linearDriftGaussianSol 1) ht

/-- Stationary standard Gaussian equilibrium solution `f(t, x) = gaussianEquilibriumND x`
to the multidimensional linear Fokker–Planck equation `∂_t f = Δf + ∇ · (x f)`
(`LinearFokkerPlanckND`). -/
def gaussianEquilibriumLinearFokkerPlanckND : LinearFokkerPlanckND E where
  f _ x := gaussianEquilibriumND x
  ft _ _ := 0
  fx _ x := fderiv ℝ (gaussianEquilibriumND : E → ℝ) x
  nonneg _ _ x := by
    rw [gaussianEquilibriumND_def]
    positivity
  integrable _ _ := by
    have heq : (gaussianEquilibriumND : E → ℝ) = TauCeti.heatKernel (1 / 2 : ℝ) := by
      ext x; rw [gaussianEquilibriumND_def, TauCeti.heatKernel_apply]; ring_nf
    rw [heq]; exact TauCeti.integrable_heatKernel (by norm_num)
  mass_one _ _ := gaussianEquilibriumND_stationary.1
  contDiff_x _ _ := by
    have heq : (gaussianEquilibriumND : E → ℝ) = TauCeti.heatKernel (1 / 2 : ℝ) := by
      ext x; rw [gaussianEquilibriumND_def, TauCeti.heatKernel_apply]; ring_nf
    rw [heq]; exact TauCeti.contDiff_heatKernel (1 / 2 : ℝ)
  hasDerivAt_t _ _ _ := hasDerivAt_const _ _
  hasFDerivAt_x _ _ x := by
    have heq : (gaussianEquilibriumND : E → ℝ) = TauCeti.heatKernel (1 / 2 : ℝ) := by
      ext y; rw [gaussianEquilibriumND_def, TauCeti.heatKernel_apply]; ring_nf
    rw [heq]
    exact ((TauCeti.contDiff_heatKernel (1 / 2 : ℝ) (k := 2)).differentiable
      two_ne_zero x).hasFDerivAt
  continuous_fx _ _ := by
    have heq : (gaussianEquilibriumND : E → ℝ) = TauCeti.heatKernel (1 / 2 : ℝ) := by
      ext y; rw [gaussianEquilibriumND_def, TauCeti.heatKernel_apply]; ring_nf
    rw [heq]
    exact (TauCeti.contDiff_heatKernel (1 / 2 : ℝ) (k := 2)).continuous_fderiv two_ne_zero
  integrable_ft _ _ := integrable_zero _ _ _
  bounded_mul_norm _ _ := by
    obtain ⟨C, _, hbd⟩ := TauCeti.exists_one_add_norm_pow_mul_heatKernel_le
      (E := E) (by norm_num : (0 : ℝ) < 1 / 2) 1
    refine ⟨C * (4 * Real.pi * 1) ^ (-(Module.finrank ℝ E : ℝ) / 2), fun x ↦ ?_⟩
    have heq : gaussianEquilibriumND x = TauCeti.heatKernel (1 / 2 : ℝ) x := by
      rw [gaussianEquilibriumND_def, TauCeti.heatKernel_apply]; ring_nf
    rw [heq, abs_of_pos (TauCeti.heatKernel_pos (by norm_num) x)]
    calc (1 + ‖x‖) * TauCeti.heatKernel (1 / 2 : ℝ) x
        ≤ C * TauCeti.heatKernel (2 * (1 / 2 : ℝ)) x := by simpa using hbd x
      _ ≤ C * (4 * Real.pi * 1) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
          have hk := TauCeti.heatKernel_le (E := E) (by norm_num : (0 : ℝ) < 1) x
          have hC_nn : 0 ≤ C := by
            have h0 := hbd 0
            simp only [norm_zero, add_zero, pow_one, one_mul] at h0
            have hp : 0 < TauCeti.heatKernel (2 * (1 / 2 : ℝ)) (0 : E) :=
              TauCeti.heatKernel_pos (by norm_num) 0
            nlinarith [TauCeti.heatKernel_pos (E := E) (by norm_num : (0 : ℝ) < 1 / 2) 0]
          have h21 : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
          rw [h21]
          exact mul_le_mul_of_nonneg_left hk hC_nn
  integrable_norm_sq_laplacian _ _ := by
    have heq : (gaussianEquilibriumND : E → ℝ) = TauCeti.heatKernel (1 / 2 : ℝ) := by
      ext y; rw [gaussianEquilibriumND_def, TauCeti.heatKernel_apply]; ring_nf
    rw [heq]
    let C0 := 1 / (4 * (1 / 2 : ℝ) ^ 2) + (Module.finrank ℝ E : ℝ) / (2 * (1 / 2 : ℝ))
    obtain ⟨C4, hC4, hpoly4⟩ :=
      TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := E) (by norm_num : (0 : ℝ) < 1 / 2) 4
    have hint :=
      ((TauCeti.integrable_heatKernel (E := E)
        (by norm_num : (0 : ℝ) < 2 * (1 / 2))).const_mul (C0 * C4))
    refine hint.mono' ((continuous_const.add (continuous_norm.pow 2)).aestronglyMeasurable.mul
      (TauCeti.contDiff_heatKernel (1 / 2 : ℝ)).continuous_laplacian.norm.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
    calc (1 + ‖x‖ ^ 2) * |Δ (TauCeti.heatKernel (1 / 2 : ℝ) : E → ℝ) x|
        ≤ (1 + ‖x‖ ^ 2) * (C0 * (1 + ‖x‖ ^ 2) * TauCeti.heatKernel (1 / 2 : ℝ) x) := by
          gcongr
          exact abs_laplacian_heatKernel_le (by norm_num) x
      _ = C0 * ((1 + ‖x‖ ^ 2) ^ 2 * TauCeti.heatKernel (1 / 2 : ℝ) x) := by ring
      _ ≤ C0 * ((1 + ‖x‖) ^ 4 * TauCeti.heatKernel (1 / 2 : ℝ) x) := by
          have h4 : (1 + ‖x‖ ^ 2) ^ 2 ≤ (1 + ‖x‖) ^ 4 := by
            nlinarith [norm_nonneg x, sq_nonneg ‖x‖]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h4 (TauCeti.heatKernel_pos (by norm_num) x).le)
            (by positivity)
      _ ≤ C0 * C4 * TauCeti.heatKernel (2 * (1 / 2 : ℝ)) x := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hpoly4 x) (by positivity)
  loc_dom_ft t₁ _ := by
    have heq : (gaussianEquilibriumND : E → ℝ) = TauCeti.heatKernel (1 / 2 : ℝ) := by
      ext y; rw [gaussianEquilibriumND_def, TauCeti.heatKernel_apply]; ring_nf
    refine ⟨1, zero_lt_one, fun x ↦ gaussianEquilibriumND x, ?_, ?_, ?_, ?_, ?_⟩
    · rw [heq]; exact (integrable_one_add_norm_sq_mul_heatKernel (E := E)
        (by norm_num : (0 : ℝ) < 1 / 2) 0).congr (ae_of_all _ fun x ↦ by simp)
    · intro _ _
      rw [heq]; exact (TauCeti.integrable_heatKernel (by norm_num)).aestronglyMeasurable
    · intro _ _
      exact aestronglyMeasurable_zero
    · intro x _ _
      refine ⟨?_, ?_⟩
      · rw [abs_of_nonneg (by rw [gaussianEquilibriumND_def]; positivity)]
      · dsimp only
        rw [abs_zero, gaussianEquilibriumND_def]
        positivity
    · intro x t _
      exact hasDerivAt_const t _
  pde _ _ x := by
    have hstat := gaussianEquilibriumND_stationary.2 x
    linarith

private lemma integral_norm_mul_heatKernel_quarter_le :
    ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ * TauCeti.heatKernel (1 / 4 : ℝ) x ≤ 6 := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  have hfin : (Module.finrank ℝ E2 : ℝ) = 2 := by simp [E2]
  have hdom : Integrable (fun x : E2 ↦ 6 * TauCeti.heatKernel (1 / 2 : ℝ) x) :=
    (TauCeti.integrable_heatKernel (by norm_num)).const_mul 6
  have hint_lhs : Integrable (fun x : E2 ↦ ‖x‖ * TauCeti.heatKernel (1 / 4 : ℝ) x) := by
    refine (integrable_one_add_norm_sq_mul_heatKernel (E := E2)
      (by norm_num : (0 : ℝ) < 1 / 4) 0).mono'
      (continuous_norm.aestronglyMeasurable.mul
        (TauCeti.contDiff_heatKernel (1 / 4 : ℝ) (k := 2)).continuous.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    simp only [sub_zero, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (TauCeti.heatKernel_pos (by norm_num : (0 : ℝ) < 1 / 4) _).le)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - 1)])
      (TauCeti.heatKernel_pos (by norm_num : (0 : ℝ) < 1 / 4) _).le
  have hpt : ∀ x : E2, ‖x‖ * TauCeti.heatKernel (1 / 4 : ℝ) x ≤
      6 * TauCeti.heatKernel (1 / 2 : ℝ) x := by
    intro x
    rw [TauCeti.heatKernel_apply, TauCeti.heatKernel_apply, hfin]
    have h1 : (4 * Real.pi * (1 / 4 : ℝ)) ^ (-(2 : ℝ) / 2) = Real.pi⁻¹ := by
      have : (4 * Real.pi * (1 / 4 : ℝ)) = Real.pi := by ring
      rw [this, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    have h2 : (4 * Real.pi * (1 / 2 : ℝ)) ^ (-(2 : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
      have : (4 * Real.pi * (1 / 2 : ℝ)) = 2 * Real.pi := by ring
      rw [this, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    rw [h1, h2]
    have hexp : 1 + ‖x‖ ^ 2 ≤ 3 * Real.exp (‖x‖ ^ 2 / 2) := by
      have h := Real.add_one_le_exp (‖x‖ ^ 2 / 2)
      have hexp_pos : 0 < Real.exp (‖x‖ ^ 2 / 2) := Real.exp_pos _
      linarith
    have hnorm : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - 1)]
    have hsplit : Real.exp (-‖x‖ ^ 2 / (4 * (1 / 4 : ℝ))) =
        Real.exp (-‖x‖ ^ 2 / (4 * (1 / 2 : ℝ))) * Real.exp (-(‖x‖ ^ 2 / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hcancel : Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-(‖x‖ ^ 2 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hexp_half : 0 ≤ Real.exp (-‖x‖ ^ 2 / (4 * (1 / 2 : ℝ))) := (Real.exp_pos _).le
    calc ‖x‖ *
          (Real.pi⁻¹ * (Real.exp (-‖x‖ ^ 2 / (4 * (1 / 2 : ℝ))) * Real.exp (-(‖x‖ ^ 2 / 2))))
        ≤ (3 * Real.exp (‖x‖ ^ 2 / 2)) *
            (Real.pi⁻¹ * (Real.exp (-‖x‖ ^ 2 / (4 * (1 / 2 : ℝ))) *
              Real.exp (-(‖x‖ ^ 2 / 2)))) := by
          gcongr
          linarith
      _ = 6 * ((2 * Real.pi)⁻¹ * Real.exp (-‖x‖ ^ 2 / (4 * (1 / 2 : ℝ)))) *
            (Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-(‖x‖ ^ 2 / 2))) := by
          field_simp [hpi.ne']
          norm_num
      _ = 6 * ((2 * Real.pi)⁻¹ * Real.exp (-‖x‖ ^ 2 / (4 * (1 / 2 : ℝ)))) := by
          rw [hcancel, mul_one]
  calc ∫ x : E2, ‖x‖ * TauCeti.heatKernel (1 / 4 : ℝ) x
      ≤ ∫ x : E2, 6 * TauCeti.heatKernel (1 / 2 : ℝ) x := integral_mono hint_lhs hdom hpt
    _ = 6 * ∫ x : E2, TauCeti.heatKernel (1 / 2 : ℝ) x := integral_const_mul _ _
    _ = 6 := by rw [TauCeti.integral_heatKernel (by norm_num), mul_one]

/-- **Counterexample to the printed denominator exponent in Eq. `(5.9)`** (`\label{new}`, line 610
of `Energy-RM.tex`):
for two shifted Gaussian heat-kernel solutions `sol₁ = heatKernelSol (1 / 4) 0` and
`sol₂ = heatKernelSol (1 / 4) (EuclideanSpace.single 0 30)` in `EuclideanSpace ℝ (Fin 2)` with
`α = 1`, we have `E_1(f₀, g₀) ≥ 12 > 1`, so at `t = 0` the printed Eq. `(5.9)` right-hand side
`(E_1(f₀, g₀)^{-(2 - 1)/2} + C · (2/(2 - 1)) · 0)^{-(2 - 1)/2} = E_1(f₀, g₀)^{1/4}` is strictly
less than `E_1(f₀, g₀)`. -/
theorem heatEquation_poly_decay_exponent_erratum :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let sol₁ : HeatEquationSol E2 := heatKernelSol (by norm_num : (0 : ℝ) < 1 / 4) 0
    let sol₂ : HeatEquationSol E2 :=
      heatKernelSol (by norm_num : (0 : ℝ) < 1 / 4) (EuclideanSpace.single 0 30)
    let E₀ := energyDistDensity 1 (sol₁.f 0) (sol₂.f 0)
    let C := heatDecayConst (Module.finrank ℝ E2) 1 (fourierDistOne (sol₁.f 0) (sol₂.f 0))
    12 ≤ E₀ ∧
      (1 / E₀ ^ ((2 - (1 : ℝ)) / 2) + C * (2 / (2 - (1 : ℝ))) * 0) ^ (-(2 - (1 : ℝ)) / 2) <
        energyDistDensity 1 (sol₁.f 0) (sol₂.f 0) := by
  intro E2 sol₁ sol₂ E₀ C
  have hE₀ : 12 ≤ E₀ := by
    dsimp only [E₀, sol₁, sol₂, heatKernelSol]
    let x₀ : E2 := EuclideanSpace.single 0 30
    have hx₀_norm : ‖x₀‖ = 30 := by
      have : x₀ = PiLp.single 2 (0 : Fin 2) (30 : ℝ) := rfl
      rw [this, PiLp.norm_single]
      norm_num
    have hf_int : Integrable (TauCeti.heatKernel (1 / 4 : ℝ) : E2 → ℝ) :=
      TauCeti.integrable_heatKernel (by norm_num)
    have hg_int : Integrable (fun x : E2 ↦ TauCeti.heatKernel (1 / 4 : ℝ) (x - x₀)) :=
      hf_int.comp_sub_right x₀
    have hf_m1 : Integrable (fun x : E2 ↦ ‖x‖ ^ (1 : ℝ) * TauCeti.heatKernel (1 / 4 : ℝ) x) := by
      refine (integrable_one_add_norm_sq_mul_heatKernel (E := E2)
        (by norm_num : (0 : ℝ) < 1 / 4) 0).mono'
        ((continuous_norm.rpow_const fun _ ↦ Or.inr zero_le_one).aestronglyMeasurable.mul
          hf_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      simp only [sub_zero, Real.rpow_one, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
        (TauCeti.heatKernel_pos (by norm_num : (0 : ℝ) < 1 / 4) _).le)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - 1)])
        (TauCeti.heatKernel_pos (by norm_num : (0 : ℝ) < 1 / 4) _).le
    have hg_m1 : Integrable (fun x : E2 ↦ ‖x‖ ^ (1 : ℝ) *
        TauCeti.heatKernel (1 / 4 : ℝ) (x - x₀)) := by
      refine (integrable_one_add_norm_sq_mul_heatKernel (E := E2)
        (by norm_num : (0 : ℝ) < 1 / 4) x₀).mono'
        ((continuous_norm.rpow_const fun _ ↦ Or.inr zero_le_one).aestronglyMeasurable.mul
          hg_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      simp only [Real.rpow_one, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
        (TauCeti.heatKernel_pos (by norm_num : (0 : ℝ) < 1 / 4) _).le)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - 1)])
        (TauCeti.heatKernel_pos (by norm_num : (0 : ℝ) < 1 / 4) _).le
    have hf_m1_abs : Integrable (fun x : E2 ↦
        ‖x‖ ^ (1 : ℝ) * |TauCeti.heatKernel (1 / 4 : ℝ) x|) :=
      hf_m1.congr (ae_of_all _ fun x ↦ by
        dsimp only
        rw [abs_of_pos (TauCeti.heatKernel_pos (by norm_num : (0 : ℝ) < 1 / 4) x)])
    have hg_m1_abs : Integrable (fun x : E2 ↦
        ‖x‖ ^ (1 : ℝ) * |TauCeti.heatKernel (1 / 4 : ℝ) (x - x₀)|) :=
      hg_m1.congr (ae_of_all _ fun x ↦ by
        dsimp only
        rw [abs_of_pos (TauCeti.heatKernel_pos (by norm_num : (0 : ℝ) < 1 / 4) (x - x₀))])
    have hfn1 : (fun x : E2 ↦ TauCeti.heatKernel (0 + 1 / 4 : ℝ) (x - 0)) =
        TauCeti.heatKernel (1 / 4 : ℝ) := by
      ext x; simp
    have hfn2 : (fun x : E2 ↦ TauCeti.heatKernel (0 + 1 / 4 : ℝ)
        (x - EuclideanSpace.single 0 30)) =
        fun x : E2 ↦ TauCeti.heatKernel (1 / 4 : ℝ) (x - x₀) := by
      ext x; simp [x₀]
    rw [hfn1, hfn2,
      energyDistDensity_eq_three_terms zero_le_one hf_int hg_int hf_m1_abs hg_m1_abs]
    simp only [Real.rpow_one]
    have hf_m1' : Integrable (fun x : E2 ↦ ‖x‖ * TauCeti.heatKernel (1 / 4 : ℝ) x) :=
      hf_m1.congr (ae_of_all _ fun x ↦ by simp)
    have h1_prod : Integrable (fun p : E2 × E2 ↦
        (‖p.1‖ * TauCeti.heatKernel (1 / 4 : ℝ) p.1) * TauCeti.heatKernel (1 / 4 : ℝ) p.2) :=
      hf_m1'.mul_prod hf_int
    have h2_prod : Integrable (fun p : E2 × E2 ↦
        TauCeti.heatKernel (1 / 4 : ℝ) p.1 * (‖p.2‖ * TauCeti.heatKernel (1 / 4 : ℝ) p.2)) :=
      hf_int.mul_prod hf_m1'
    have h3_prod : Integrable (fun p : E2 × E2 ↦
        30 * (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2)) :=
      (hf_int.mul_prod hf_int).const_mul 30
    have hcont_hk : Continuous (TauCeti.heatKernel (1 / 4 : ℝ) : E2 → ℝ) :=
      (TauCeti.contDiff_heatKernel (1 / 4 : ℝ) (k := 2)).continuous
    have h_self1 : (∫ p : E2 × E2, ‖p.1 - p.2‖ *
        (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2)) ≤ 12 := by
      have hint_prod : Integrable (fun p : E2 × E2 ↦ (‖p.1‖ + ‖p.2‖) *
          (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2)) :=
        (h1_prod.add h2_prod).congr (ae_of_all _ fun p ↦ by simp only [Pi.add_apply]; ring)
      have hint_lhs : Integrable (fun p : E2 × E2 ↦ ‖p.1 - p.2‖ *
          (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2)) := by
        refine hint_prod.mono' ((continuous_norm.comp (continuous_fst.sub continuous_snd)).mul
          ((hcont_hk.comp continuous_fst).mul
            (hcont_hk.comp continuous_snd))).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
        have hk_nn : 0 ≤ TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2 :=
          mul_nonneg (TauCeti.heatKernel_pos (by norm_num) _).le
            (TauCeti.heatKernel_pos (by norm_num) _).le
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hk_nn)]
        exact mul_le_mul_of_nonneg_right (norm_sub_le p.1 p.2) hk_nn
      calc (∫ p : E2 × E2, ‖p.1 - p.2‖ *
            (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2))
          ≤ ∫ p : E2 × E2, (‖p.1‖ + ‖p.2‖) *
              (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2) := by
            refine integral_mono hint_lhs hint_prod fun p ↦ ?_
            exact mul_le_mul_of_nonneg_right (norm_sub_le p.1 p.2)
              (mul_nonneg (TauCeti.heatKernel_pos (by norm_num) _).le
                (TauCeti.heatKernel_pos (by norm_num) _).le)
        _ = (∫ x : E2, ‖x‖ * TauCeti.heatKernel (1 / 4 : ℝ) x) *
              (∫ y : E2, TauCeti.heatKernel (1 / 4 : ℝ) y) +
            (∫ x : E2, TauCeti.heatKernel (1 / 4 : ℝ) x) *
              (∫ y : E2, ‖y‖ * TauCeti.heatKernel (1 / 4 : ℝ) y) := by
            have h_eq : (fun p : E2 × E2 ↦ (‖p.1‖ + ‖p.2‖) *
                (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2)) =
                (fun p : E2 × E2 ↦ (‖p.1‖ * TauCeti.heatKernel (1 / 4 : ℝ) p.1) *
                  TauCeti.heatKernel (1 / 4 : ℝ) p.2 +
                  TauCeti.heatKernel (1 / 4 : ℝ) p.1 *
                    (‖p.2‖ * TauCeti.heatKernel (1 / 4 : ℝ) p.2)) := by
              ext p; ring
            rw [h_eq, integral_add h1_prod h2_prod, Measure.volume_eq_prod,
              MeasureTheory.integral_prod_mul
                (fun x : E2 ↦ ‖x‖ * TauCeti.heatKernel (1 / 4 : ℝ) x)
                (TauCeti.heatKernel (1 / 4 : ℝ) : E2 → ℝ),
              MeasureTheory.integral_prod_mul
                (TauCeti.heatKernel (1 / 4 : ℝ) : E2 → ℝ)
                (fun y : E2 ↦ ‖y‖ * TauCeti.heatKernel (1 / 4 : ℝ) y)]
        _ ≤ 6 * 1 + 1 * 6 := by
            rw [TauCeti.integral_heatKernel (by norm_num)]
            linarith [integral_norm_mul_heatKernel_quarter_le]
        _ = 12 := by norm_num
    have h_self2 : (∫ p : E2 × E2, ‖p.1 - p.2‖ *
        (TauCeti.heatKernel (1 / 4 : ℝ) (p.1 - x₀) *
          TauCeti.heatKernel (1 / 4 : ℝ) (p.2 - x₀))) =
        ∫ p : E2 × E2, ‖p.1 - p.2‖ *
          (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2) := by
      have hint_s2 : Integrable (fun p : E2 × E2 ↦ ‖p.1 - p.2‖ *
          (TauCeti.heatKernel (1 / 4 : ℝ) (p.1 - x₀) *
            TauCeti.heatKernel (1 / 4 : ℝ) (p.2 - x₀))) (volume.prod volume) := by
        have hdom : Integrable (fun p : E2 × E2 ↦ (‖p.1‖ + ‖p.2‖) *
            (TauCeti.heatKernel (1 / 4 : ℝ) (p.1 - x₀) *
              TauCeti.heatKernel (1 / 4 : ℝ) (p.2 - x₀))) (volume.prod volume) := by
          have hg_m1' : Integrable (fun x : E2 ↦ ‖x‖ * TauCeti.heatKernel (1 / 4 : ℝ) (x - x₀)) :=
            hg_m1.congr (ae_of_all _ fun x ↦ by simp)
          have h1 := hg_m1'.mul_prod hg_int
          have h2 := hg_int.mul_prod hg_m1'
          exact (h1.add h2).congr (ae_of_all _ fun p ↦ by simp only [Pi.add_apply]; ring)
        refine hdom.mono' ((continuous_norm.comp (continuous_fst.sub continuous_snd)).mul
          ((hcont_hk.comp (continuous_fst.sub continuous_const)).mul
            (hcont_hk.comp (continuous_snd.sub continuous_const)))).aestronglyMeasurable
          (ae_of_all _ fun p ↦ ?_)
        have hk_nn : 0 ≤ TauCeti.heatKernel (1 / 4 : ℝ) (p.1 - x₀) *
            TauCeti.heatKernel (1 / 4 : ℝ) (p.2 - x₀) :=
          mul_nonneg (TauCeti.heatKernel_pos (by norm_num) _).le
            (TauCeti.heatKernel_pos (by norm_num) _).le
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hk_nn)]
        exact mul_le_mul_of_nonneg_right (norm_sub_le p.1 p.2) hk_nn
      have hint_s1 : Integrable (fun p : E2 × E2 ↦ ‖p.1 - p.2‖ *
          (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2))
          (volume.prod volume) := by
        have hdom : Integrable (fun p : E2 × E2 ↦ (‖p.1‖ + ‖p.2‖) *
            (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2))
            (volume.prod volume) :=
          ((hf_m1'.mul_prod hf_int).add (hf_int.mul_prod hf_m1')).congr
            (ae_of_all _ fun p ↦ by simp only [Pi.add_apply]; ring)
        refine hdom.mono' ((continuous_norm.comp (continuous_fst.sub continuous_snd)).mul
          ((hcont_hk.comp continuous_fst).mul
            (hcont_hk.comp continuous_snd))).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
        have hk_nn : 0 ≤ TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2 :=
          mul_nonneg (TauCeti.heatKernel_pos (by norm_num) _).le
            (TauCeti.heatKernel_pos (by norm_num) _).le
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hk_nn)]
        exact mul_le_mul_of_nonneg_right (norm_sub_le p.1 p.2) hk_nn
      rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_s2,
        MeasureTheory.integral_prod _ hint_s1]
      have hinner : ∀ x : E2, (∫ y : E2, ‖x - y‖ *
          (TauCeti.heatKernel (1 / 4 : ℝ) (x - x₀) * TauCeti.heatKernel (1 / 4 : ℝ) (y - x₀))) =
          ∫ y : E2, ‖(x - x₀) - y‖ *
            (TauCeti.heatKernel (1 / 4 : ℝ) (x - x₀) * TauCeti.heatKernel (1 / 4 : ℝ) y) := by
        intro x
        have hsub : (fun y : E2 ↦ ‖x - y‖ *
            (TauCeti.heatKernel (1 / 4 : ℝ) (x - x₀) * TauCeti.heatKernel (1 / 4 : ℝ) (y - x₀))) =
            fun y : E2 ↦ ‖(x - x₀) - (y - x₀)‖ *
              (TauCeti.heatKernel (1 / 4 : ℝ) (x - x₀) *
                TauCeti.heatKernel (1 / 4 : ℝ) (y - x₀)) := by
          ext y; simp [sub_sub_sub_cancel_right]
        rw [hsub]
        exact MeasureTheory.integral_sub_right_eq_self
          (fun y : E2 ↦ ‖(x - x₀) - y‖ *
            (TauCeti.heatKernel (1 / 4 : ℝ) (x - x₀) * TauCeti.heatKernel (1 / 4 : ℝ) y)) x₀
      simp_rw [hinner]
      exact MeasureTheory.integral_sub_right_eq_self
        (fun x : E2 ↦ ∫ y : E2, ‖x - y‖ *
          (TauCeti.heatKernel (1 / 4 : ℝ) x * TauCeti.heatKernel (1 / 4 : ℝ) y)) x₀
    have h_cross : 18 ≤ ∫ p : E2 × E2, ‖p.1 - p.2‖ *
        (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) (p.2 - x₀)) := by
      have hint_rhs : Integrable (fun p : E2 × E2 ↦ ‖p.1 - (p.2 + x₀)‖ *
          (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2)) := by
        have hdom : Integrable (fun p : E2 × E2 ↦ (‖p.1‖ + ‖p.2‖ + 30) *
            (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2)) :=
          ((h1_prod.add h2_prod).add h3_prod).congr
            (ae_of_all _ fun p ↦ by simp only [Pi.add_apply]; ring)
        have hae : AEStronglyMeasurable (fun p : E2 × E2 ↦ ‖p.1 - (p.2 + x₀)‖ *
            (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2)) volume :=
          ((continuous_norm.comp (continuous_fst.sub (continuous_snd.add continuous_const))).mul
            ((hcont_hk.comp continuous_fst).mul
              (hcont_hk.comp continuous_snd))).aestronglyMeasurable
        refine hdom.mono' hae (ae_of_all _ fun p ↦ ?_)
        have hk_nn : 0 ≤ TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2 :=
          mul_nonneg (TauCeti.heatKernel_pos (by norm_num) _).le
            (TauCeti.heatKernel_pos (by norm_num) _).le
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hk_nn)]
        refine mul_le_mul_of_nonneg_right ?_ hk_nn
        calc ‖p.1 - (p.2 + x₀)‖ ≤ ‖p.1‖ + ‖p.2 + x₀‖ := norm_sub_le _ _
          _ ≤ ‖p.1‖ + (‖p.2‖ + ‖x₀‖) := by gcongr; exact norm_add_le _ _
          _ = ‖p.1‖ + ‖p.2‖ + 30 := by rw [hx₀_norm]; ring
      have hint_cr : Integrable (fun p : E2 × E2 ↦ ‖p.1 - p.2‖ *
          (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) (p.2 - x₀)))
          (volume.prod volume) := by
        have hg_m1' : Integrable (fun x : E2 ↦ ‖x‖ * TauCeti.heatKernel (1 / 4 : ℝ) (x - x₀)) :=
          hg_m1.congr (ae_of_all _ fun x ↦ by simp)
        have hdom : Integrable (fun p : E2 × E2 ↦ (‖p.1‖ + ‖p.2‖) *
            (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) (p.2 - x₀)))
            (volume.prod volume) :=
          ((hf_m1'.mul_prod hg_int).add (hf_int.mul_prod hg_m1')).congr
            (ae_of_all _ fun p ↦ by simp only [Pi.add_apply]; ring)
        refine hdom.mono' ((continuous_norm.comp (continuous_fst.sub continuous_snd)).mul
          ((hcont_hk.comp continuous_fst).mul
            (hcont_hk.comp (continuous_snd.sub continuous_const)))).aestronglyMeasurable
          (ae_of_all _ fun p ↦ ?_)
        have hk_nn : 0 ≤ TauCeti.heatKernel (1 / 4 : ℝ) p.1 *
            TauCeti.heatKernel (1 / 4 : ℝ) (p.2 - x₀) :=
          mul_nonneg (TauCeti.heatKernel_pos (by norm_num) _).le
            (TauCeti.heatKernel_pos (by norm_num) _).le
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hk_nn)]
        exact mul_le_mul_of_nonneg_right (norm_sub_le p.1 p.2) hk_nn
      have hshift : (∫ p : E2 × E2, ‖p.1 - p.2‖ *
          (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) (p.2 - x₀))) =
          ∫ p : E2 × E2, ‖p.1 - (p.2 + x₀)‖ *
            (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2) := by
        rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_cr,
          MeasureTheory.integral_prod _ hint_rhs]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have hsub : (fun y : E2 ↦ ‖x - y‖ *
            (TauCeti.heatKernel (1 / 4 : ℝ) x * TauCeti.heatKernel (1 / 4 : ℝ) (y - x₀))) =
            fun y : E2 ↦ ‖x - ((y - x₀) + x₀)‖ *
              (TauCeti.heatKernel (1 / 4 : ℝ) x * TauCeti.heatKernel (1 / 4 : ℝ) (y - x₀)) := by
          ext y; simp [sub_add_cancel]
        dsimp only
        rw [hsub]
        exact MeasureTheory.integral_sub_right_eq_self
          (fun y : E2 ↦ ‖x - (y + x₀)‖ *
            (TauCeti.heatKernel (1 / 4 : ℝ) x * TauCeti.heatKernel (1 / 4 : ℝ) y)) x₀
      rw [hshift]
      have hint_lhs : Integrable (fun p : E2 × E2 ↦ (30 - ‖p.1‖ - ‖p.2‖) *
          (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2)) :=
        ((h3_prod.sub h1_prod).sub h2_prod).congr
          (ae_of_all _ fun p ↦ by simp only [Pi.sub_apply]; ring)
      calc 18 = 30 * (1 * 1) - 6 * 1 - 1 * 6 := by norm_num
        _ ≤ (∫ p : E2 × E2, (30 - ‖p.1‖ - ‖p.2‖) *
              (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2)) := by
            have h_eq : (fun p : E2 × E2 ↦ (30 - ‖p.1‖ - ‖p.2‖) *
                (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2)) =
                fun p : E2 × E2 ↦
                  (30 * (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2) -
                    (‖p.1‖ * TauCeti.heatKernel (1 / 4 : ℝ) p.1) *
                      TauCeti.heatKernel (1 / 4 : ℝ) p.2) -
                  TauCeti.heatKernel (1 / 4 : ℝ) p.1 *
                    (‖p.2‖ * TauCeti.heatKernel (1 / 4 : ℝ) p.2) := by
              ext p; ring
            have h31 : Integrable (fun p : E2 × E2 ↦
                30 * (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2) -
                  (‖p.1‖ * TauCeti.heatKernel (1 / 4 : ℝ) p.1) *
                    TauCeti.heatKernel (1 / 4 : ℝ) p.2) := h3_prod.sub h1_prod
            rw [h_eq, integral_sub h31 h2_prod, integral_sub h3_prod h1_prod,
              integral_const_mul, Measure.volume_eq_prod,
              MeasureTheory.integral_prod_mul
                (TauCeti.heatKernel (1 / 4 : ℝ) : E2 → ℝ)
                (TauCeti.heatKernel (1 / 4 : ℝ) : E2 → ℝ),
              MeasureTheory.integral_prod_mul
                (fun x : E2 ↦ ‖x‖ * TauCeti.heatKernel (1 / 4 : ℝ) x)
                (TauCeti.heatKernel (1 / 4 : ℝ) : E2 → ℝ),
              MeasureTheory.integral_prod_mul
                (TauCeti.heatKernel (1 / 4 : ℝ) : E2 → ℝ)
                (fun y : E2 ↦ ‖y‖ * TauCeti.heatKernel (1 / 4 : ℝ) y),
              TauCeti.integral_heatKernel (by norm_num)]
            linarith [integral_norm_mul_heatKernel_quarter_le]
        _ ≤ ∫ p : E2 × E2, ‖p.1 - (p.2 + x₀)‖ *
              (TauCeti.heatKernel (1 / 4 : ℝ) p.1 * TauCeti.heatKernel (1 / 4 : ℝ) p.2) := by
            refine integral_mono hint_lhs hint_rhs fun p ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_
              (mul_nonneg (TauCeti.heatKernel_pos (by norm_num) _).le
                (TauCeti.heatKernel_pos (by norm_num) _).le)
            have htri1 : ‖x₀‖ ≤ ‖p.1 - (p.2 + x₀)‖ + ‖p.1 - p.2‖ := by
              have : x₀ = (p.1 - p.2) - (p.1 - (p.2 + x₀)) := by abel
              calc ‖x₀‖ = ‖(p.1 - p.2) - (p.1 - (p.2 + x₀))‖ := congrArg norm this
                _ ≤ ‖p.1 - p.2‖ + ‖p.1 - (p.2 + x₀)‖ := norm_sub_le _ _
                _ = ‖p.1 - (p.2 + x₀)‖ + ‖p.1 - p.2‖ := add_comm _ _
            have htri2 : ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le p.1 p.2
            linarith
    linarith
  refine ⟨hE₀, ?_⟩
  change (1 / E₀ ^ ((2 - (1 : ℝ)) / 2) + C * (2 / (2 - (1 : ℝ))) * 0) ^ (-(2 - (1 : ℝ)) / 2) < E₀
  have hE₀_pos : 0 < E₀ := by linarith
  have hE₀_gt1 : 1 < E₀ := by linarith
  have hsimp : (1 / E₀ ^ ((2 - (1 : ℝ)) / 2) + C * (2 / (2 - (1 : ℝ))) * 0) ^ (-(2 - (1 : ℝ)) / 2) =
      E₀ ^ ((1 : ℝ) / 4) := by
    norm_num
    rw [one_div, ← Real.rpow_neg hE₀_pos.le, ← Real.rpow_mul hE₀_pos.le]
    norm_num
  rw [hsimp]
  calc E₀ ^ ((1 : ℝ) / 4) < E₀ ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hE₀_gt1 (by norm_num)
    _ = E₀ := Real.rpow_one E₀

end ConcreteHeatExamples

end Papers.arxiv_2510_09123
