module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrew Qing He, Wei Cai, "Learning Neural Pushforward Samplers for Distributions from
Fokker-Planck Equations by Weak Adversarial Training", arXiv:2509.14575,
https://arxiv.org/abs/2509.14575. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2509_14575.AdversarialLoss

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# One-Dimensional Analytical Steady-State Fokker–Planck Benchmarks

This module formalizes the one-dimensional steady-state analytical benchmarks and parameter-scaling
counterexamples from Sections 3.1 and 3.2 of He and Cai (`arXiv:2509.14575`):

1. **Section 3.1 — 1D Ornstein–Uhlenbeck Steady-State**:
   Exact steady-state PDE satisfaction `IsSteadyFPEStrongSolution`, unit normalization
   `IsProbabilityDensity`, weak-form vanishing `IsSteadyFPEWeakMeasureSolution` against
   `sinPlaneWaveFamily 1` (instantiating `isSteadyFPEWeakMeasureSolution_withDensity_of_strong` on
   the intended domain), global `ℝ≥0∞` minimax optimality
   `worstCasePopulationWeakLoss_steadyOU1D_eq_zero`, explicit specialization
   `(θ = 1, μ = 2, σ = √2)` yielding `(2π)^{-1/2} exp(-(x₀ - 2)² / 2)`, and compiling
   counterexamples for the Section 3.1.1 diffusion/sign discrepancies
   (`README.md#formalization-notes` Entry 3).
2. **Section 3.2 — 1D Double-Well Boltzmann Steady-State**:
   Bimodal potential `V(x) = (x₀² - 1)²` with global minima at `x₀ = ±1`, negative-gradient identity
   `doubleWell1DDrift = -∇ V`, finite positive partition integral
   `0 < ∫ exp(-2 V(x) / σ²) < ∞`, normalized probability density `doubleWell1DDensity`, and
   `IsSteadyFPEStrongSolution` for both unnormalized and normalized Boltzmann densities (`a = σ²`).

## Main declarations

- `Papers.arxiv_2509_14575.steadyOU1DDensity`,
  `Papers.arxiv_2509_14575.steadyOU1DDensity_paperParams`,
  `Papers.arxiv_2509_14575.isProbabilityDensity_steadyOU1DDensity`,
  `Papers.arxiv_2509_14575.isSteadyFPEStrongSolution_steadyOU1D`,
  `Papers.arxiv_2509_14575.isSteadyFPEWeakMeasureSolution_steadyOU1D`,
  `Papers.arxiv_2509_14575.worstCasePopulationWeakLoss_steadyOU1D_eq_zero`,
  `Papers.arxiv_2509_14575.steadyOU1D_halfDiff_counterexample`,
  `Papers.arxiv_2509_14575.steadyOU1D_sqrtSigma_counterexample`,
  `Papers.arxiv_2509_14575.steadyOU1D_flippedDriftSign_counterexample`.
- `Papers.arxiv_2509_14575.doubleWell1DPotential`,
  `Papers.arxiv_2509_14575.isMinOn_doubleWell1DPotential_one`,
  `Papers.arxiv_2509_14575.isMinOn_doubleWell1DPotential_neg_one`,
  `Papers.arxiv_2509_14575.doubleWell1DDrift`,
  `Papers.arxiv_2509_14575.doubleWell1DDrift_eq_neg_coordPartial`,
  `Papers.arxiv_2509_14575.doubleWell1DBoltzmann`,
  `Papers.arxiv_2509_14575.integrable_doubleWell1DBoltzmann`,
  `Papers.arxiv_2509_14575.integral_doubleWell1DBoltzmann_pos`,
  `Papers.arxiv_2509_14575.isSteadyFPEStrongSolution_doubleWell1DBoltzmann`,
  `Papers.arxiv_2509_14575.doubleWell1DDensity`,
  `Papers.arxiv_2509_14575.isProbabilityDensity_doubleWell1DDensity`,
  `Papers.arxiv_2509_14575.isSteadyFPEStrongSolution_doubleWell1DDensity`.

## Source correspondence

From `main.tex` (Sections 3.1 and 3.2):
- Section 3.1, Eqs. (24)–(26): `steadyOU1DDensity`,
  `steadyOU1DDensity_paperParams`, `isProbabilityDensity_steadyOU1DDensity`,
  `isSteadyFPEStrongSolution_steadyOU1D`, `isSteadyFPEWeakMeasureSolution_steadyOU1D`,
  `worstCasePopulationWeakLoss_steadyOU1D_eq_zero`, `steadyOU1D_halfDiff_counterexample`,
  `steadyOU1D_sqrtSigma_counterexample`, `steadyOU1D_flippedDriftSign_counterexample`.
- Section 3.2, Eqs. (27)–(28): `doubleWell1DPotential`, `isMinOn_doubleWell1DPotential_one`,
  `isMinOn_doubleWell1DPotential_neg_one`, `doubleWell1DDrift`,
  `doubleWell1DDrift_eq_neg_coordPartial`, `doubleWell1DBoltzmann`,
  `integrable_doubleWell1DBoltzmann`, `integral_doubleWell1DBoltzmann_pos`,
  `isSteadyFPEStrongSolution_doubleWell1DBoltzmann`, `doubleWell1DDensity`,
  `isProbabilityDensity_doubleWell1DDensity`,
  `isSteadyFPEStrongSolution_doubleWell1DDensity`.

## Formalization Notes

See `README.md#formalization-notes` (Entry 3): in Section 3.1.1 (`main.tex:277–290`, Eq. (24)
`\label{eq:1d_fpe}` and Eq. (25)), `a(x) = σ² / 2`, `-(σ / 2) ∂_x² ρ`, and `+∂_x((x - 2) ρ)`
conflict with the analytical stationary law `𝒩(μ, σ² / (2θ)) = 𝒩(2, 1)`, which requires
variance-form diffusion `a(x) = σ²` and restoring drift `b(x) = -θ(x - μ) = -(x - 2)`; witnessed by
`steadyOU1D_halfDiff_counterexample`, `steadyOU1D_sqrtSigma_counterexample`, and
`steadyOU1D_flippedDriftSign_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2509_14575

open ProbabilityTheory MeasureTheory Matrix
open scoped BigOperators ENNReal

/-! ### Helper Integrability and Calculus Lemmas -/

section Helpers1D

private lemma deriv_exp_neg_div_1d {V : ℝ → ℝ} {c x : ℝ}
    (hV : DifferentiableAt ℝ V x) (C : ℝ) :
    deriv (fun t ↦ C * Real.exp (-2 * V t / c)) x =
      (-2 * deriv V x / c) * (C * Real.exp (-2 * V x / c)) := by
  have hd1 : HasDerivAt (fun t ↦ -2 * V t / c) (-2 * deriv V x / c) x :=
    (hV.hasDerivAt.const_mul (-2)).div_const c
  have hd2 : HasDerivAt (fun t ↦ C * Real.exp (-2 * V t / c))
      (C * (Real.exp (-2 * V x / c) * (-2 * deriv V x / c))) x :=
    (hd1.exp).const_mul C
  rw [hd2.deriv]
  ring

private lemma coordPartial_boltzmann_1d {n : ℕ} {V : (Fin n → ℝ) → ℝ} {c C : ℝ}
    (i : Fin n) (x : Fin n → ℝ)
    (hV : DifferentiableAt ℝ (fun t ↦ V (Function.update x i t)) (x i)) :
    coordPartial i (fun y ↦ C * Real.exp (-2 * V y / c)) x =
      (-2 * coordPartial i V x / c) * (C * Real.exp (-2 * V x / c)) := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
  have h := deriv_exp_neg_div_1d (c := c) hV C (x := x i)
  simpa only [Function.update_self, Function.update_eq_self] using h

private lemma differentiable_coordPartial_of_contDiff_1d {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (i : Fin n) : Differentiable ℝ (coordPartial i f) := by
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hdf2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hcp : coordPartial i f =
      fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)) (fderiv ℝ f y) :=
    funext fun y ↦ by rw [coordPartial_apply, (hdf y).lineDeriv_eq_fderiv]; rfl
  rw [hcp]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).differentiable.comp hdf2

private lemma integrable_pow_mul_exp_neg_mul_sq_1d {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun u : ℝ ↦ u ^ k * Real.exp (-b * u ^ 2)) volume := by
  have hk0 : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hb hk0

private lemma integrable_pow_mul_shiftedGaussian_1d {m v : ℝ} (hv : 0 < v) (k : ℕ) :
    Integrable (fun u : ℝ ↦ u ^ k * Real.exp (-((u - m) ^ 2) / (2 * v))) volume := by
  have hshift :
      (fun u : ℝ ↦ (u + m) ^ k * Real.exp (-(u ^ 2) / (2 * v))) =
        fun u ↦ ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℝ) * m ^ (k - j)) *
            (u ^ j * Real.exp (-(1 / (2 * v)) * u ^ 2)) := by
    ext u
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : -(u ^ 2) / (2 * v) = -(1 / (2 * v)) * u ^ 2 := by ring
    rw [hexp]
    ring
  have hbase : Integrable (fun u : ℝ ↦ (u + m) ^ k * Real.exp (-(u ^ 2) / (2 * v))) volume := by
    rw [hshift]
    refine integrable_finsetSum _ fun j _ ↦ ?_
    exact (integrable_pow_mul_exp_neg_mul_sq_1d (by positivity : 0 < 1 / (2 * v)) j).const_mul _
  simpa only [sub_add_cancel] using hbase.comp_sub_right m

private lemma integrable_1d_funUnique {g : ℝ → ℝ} (hg : Integrable g volume) :
    Integrable (fun x : Fin 1 → ℝ ↦ g (x 0)) volume := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hcomp := hmp.integrable_comp_of_integrable hg
  simpa only [Function.comp_def, e, MeasurableEquiv.funUnique_apply, Fin.default_eq_zero] using
    hcomp

end Helpers1D

/-! ### Section 3.1: 1D Steady-State Ornstein–Uhlenbeck Benchmark -/

section SteadyOU1D

/-- 1D steady-state Ornstein–Uhlenbeck Gaussian density `𝒩(μ, σ² / (2θ))` on `Fin 1 → ℝ`:
`ρ(x) = √(θ / (π σ²)) exp(-θ (x₀ - μ)² / σ²)`. -/
noncomputable def steadyOU1DDensity (θ μ σ : ℝ) (x : Fin 1 → ℝ) : ℝ :=
  Real.sqrt (θ / (Real.pi * σ ^ 2)) * Real.exp (-θ * (x 0 - μ) ^ 2 / σ ^ 2)

lemma steadyOU1DDensity_def (θ μ σ : ℝ) :
    steadyOU1DDensity θ μ σ =
      fun x ↦ Real.sqrt (θ / (Real.pi * σ ^ 2)) * Real.exp (-θ * (x 0 - μ) ^ 2 / σ ^ 2) := rfl

@[simp, grind =]
lemma steadyOU1DDensity_apply (θ μ σ : ℝ) (x : Fin 1 → ℝ) :
    steadyOU1DDensity θ μ σ x =
      Real.sqrt (θ / (Real.pi * σ ^ 2)) * Real.exp (-θ * (x 0 - μ) ^ 2 / σ ^ 2) := rfl

/-- Canonical-parameter specialization `(θ = 1, μ = 2, σ = √2)` yielding the unit-variance
Gaussian `(2π)^{-1/2} exp(-(x₀ - 2)² / 2)`. -/
theorem steadyOU1DDensity_paperParams (x : Fin 1 → ℝ) :
    steadyOU1DDensity 1 2 (Real.sqrt 2) x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x 0 - 2) ^ 2) / 2) := by
  rw [steadyOU1DDensity_apply, Real.sq_sqrt two_pos.le]
  have hsqrt : Real.sqrt (1 / (Real.pi * 2)) = (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [one_div, Real.sqrt_inv, mul_comm]
  rw [hsqrt]
  congr 2
  ring

/-- For `θ > 0` and `σ ≠ 0`, `steadyOU1DDensity θ μ σ` is nonnegative and integrates to `1` over
`Fin 1 → ℝ`. -/
theorem isProbabilityDensity_steadyOU1DDensity {θ : ℝ} (hθ : 0 < θ) (μ : ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) :
    IsProbabilityDensity (steadyOU1DDensity θ μ σ) := by
  refine ⟨fun x ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le, ?_⟩
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  let g : ℝ → ℝ := fun t ↦
    Real.sqrt (θ / (Real.pi * σ ^ 2)) * Real.exp (-(θ / σ ^ 2) * (t - μ) ^ 2)
  have hrew : ∀ x : Fin 1 → ℝ, steadyOU1DDensity θ μ σ x = g (e x) := fun x ↦ by
    simp only [steadyOU1DDensity_apply, g, e, MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]
    congr 2; ring
  simp_rw [hrew]
  rw [hmp.integral_comp' g]
  dsimp only [g]
  rw [integral_const_mul, integral_sub_right_eq_self (f := fun t : ℝ ↦
    Real.exp (-(θ / σ ^ 2) * t ^ 2)) μ, integral_gaussian (θ / σ ^ 2)]
  have hpos1 : 0 < θ / (Real.pi * σ ^ 2) := by positivity
  rw [← Real.sqrt_mul hpos1.le]
  have hprod : (θ / (Real.pi * σ ^ 2)) * (Real.pi / (θ / σ ^ 2)) = 1 := by
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    field_simp [hθ.ne', Real.pi_ne_zero, hσ2]
  rw [hprod, Real.sqrt_one]

private lemma coordPartial_steadyOU1DDensity (θ μ σ : ℝ) (y : Fin 1 → ℝ) :
    coordPartial 0 (steadyOU1DDensity θ μ σ) y =
      (-2 * θ * (y 0 - μ) / σ ^ 2) * steadyOU1DDensity θ μ σ y := by
  rw [coordPartial_eq_deriv_update]
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sqrt (θ / (Real.pi * σ ^ 2)) *
        Real.exp (-θ * (t - μ) ^ 2 / σ ^ 2))
      ((-2 * θ * (y 0 - μ) / σ ^ 2) * steadyOU1DDensity θ μ σ y) (y 0) := by
    have hp : HasDerivAt (fun t : ℝ ↦ -θ * (t - μ) ^ 2 / σ ^ 2)
        (-2 * θ * (y 0 - μ) / σ ^ 2) (y 0) := by
      have hsub : HasDerivAt (fun t : ℝ ↦ t - μ) 1 (y 0) := (hasDerivAt_id (y 0)).sub_const μ
      have hsq : HasDerivAt (fun t : ℝ ↦ (t - μ) ^ 2) (2 * (y 0 - μ)) (y 0) :=
        (hsub.pow 2).congr_deriv (by ring)
      exact ((hsq.const_mul (-θ)).div_const (σ ^ 2)).congr_deriv (by ring)
    exact ((hp.exp).const_mul (Real.sqrt (θ / (Real.pi * σ ^ 2)))).congr_deriv
      (by simp only [steadyOU1DDensity_apply]; ring)
  have hfun : (fun t : ℝ ↦ steadyOU1DDensity θ μ σ (Function.update y 0 t)) =
      fun t : ℝ ↦ Real.sqrt (θ / (Real.pi * σ ^ 2)) *
        Real.exp (-θ * (t - μ) ^ 2 / σ ^ 2) := funext fun t ↦ by simp
  rw [hfun, hd.deriv]

/-- Exact strong-form satisfaction `IsSteadyFPEStrongSolution` for the 1D steady-state OU
Fokker–Planck operator with drift `b(x) = -θ(x - μ)` and variance-form diffusion `a(x) = σ² • I`. -/
theorem isSteadyFPEStrongSolution_steadyOU1D (θ μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    IsSteadyFPEStrongSolution (fun x _ ↦ -θ * (x 0 - μ))
      (fun _ ↦ σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (steadyOU1DDensity θ μ σ) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hrho_cd : ContDiff ℝ 2 (steadyOU1DDensity θ μ σ) := by
    change ContDiff ℝ 2 fun y : Fin 1 → ℝ ↦
      Real.sqrt (θ / (Real.pi * σ ^ 2)) * Real.exp (-θ * (y 0 - μ) ^ 2 / σ ^ 2)
    fun_prop
  have hd_a_rho : ∀ y : Fin 1 → ℝ,
      coordPartial 0 (fun z ↦ σ ^ 2 * steadyOU1DDensity θ μ σ z) y =
        (-2 * θ * (y 0 - μ)) * steadyOU1DDensity θ μ σ y := fun y ↦ by
    rw [coordPartial_eq_deriv_update, deriv_const_mul_field]
    have hcp := coordPartial_steadyOU1DDensity θ μ σ y
    rw [coordPartial_eq_deriv_update] at hcp
    rw [hcp]
    field_simp [hσ2]
  have hdiff_b : ∀ i : Fin 1,
      Differentiable ℝ (fun x ↦ (-θ * (x 0 - μ)) * steadyOU1DDensity θ μ σ x) := fun _ ↦
    ((contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).sub
      contDiff_const)).mul hrho_cd).differentiable two_ne_zero
  have hdiff_a : ∀ i j : Fin 1,
      Differentiable ℝ (fun x ↦ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j *
        steadyOU1DDensity θ μ σ x) := fun _ _ ↦
    (contDiff_const.mul hrho_cd).differentiable two_ne_zero
  have hdiff_da : ∀ i j : Fin 1, Differentiable ℝ (coordPartial j
      (fun y ↦ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j * steadyOU1DDensity θ μ σ y)) := by
    intro i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact differentiable_coordPartial_of_contDiff_1d (contDiff_const.mul hrho_cd) 0
  refine ⟨hdiff_b, hdiff_a, hdiff_da, fun x ↦ ?_⟩
  rw [fpeStrongOp_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hrho_at : HasDerivAt (fun t : ℝ ↦ steadyOU1DDensity θ μ σ (Function.update x 0 t))
      ((-2 * θ * (x 0 - μ) / σ ^ 2) * steadyOU1DDensity θ μ σ x) (x 0) := by
    have hcp := coordPartial_steadyOU1DDensity θ μ σ x
    rw [coordPartial_eq_deriv_update] at hcp
    have hdiff : DifferentiableAt ℝ
        (fun t : ℝ ↦ steadyOU1DDensity θ μ σ (Function.update x 0 t)) (x 0) :=
      ((hrho_cd.differentiable two_ne_zero).comp (differentiable_update_coord x 0)) (x 0)
    exact hcp ▸ hdiff.hasDerivAt
  have hd2_a_rho :
      coordPartial 0 (coordPartial 0 (fun z ↦ σ ^ 2 * steadyOU1DDensity θ μ σ z)) x =
        (-2 * θ + (-2 * θ * (x 0 - μ)) * (-2 * θ * (x 0 - μ) / σ ^ 2)) *
          steadyOU1DDensity θ μ σ x := by
    rw [show coordPartial 0 (fun z ↦ σ ^ 2 * steadyOU1DDensity θ μ σ z) =
        fun y ↦ (-2 * θ * (y 0 - μ)) * steadyOU1DDensity θ μ σ y from funext hd_a_rho,
      coordPartial_eq_deriv_update]
    have hlin : HasDerivAt (fun t : ℝ ↦ -2 * θ * (t - μ)) (-2 * θ) (x 0) :=
      (((hasDerivAt_id (x 0)).sub_const μ).const_mul (-2 * θ)).congr_deriv (by ring)
    have hfun : (fun t : ℝ ↦ (-2 * θ * (Function.update x 0 t 0 - μ)) *
          steadyOU1DDensity θ μ σ (Function.update x 0 t)) =
        ((fun t ↦ -2 * θ * (t - μ)) *
          fun t ↦ steadyOU1DDensity θ μ σ (Function.update x 0 t)) := by
      ext t; simp only [Function.update_self, Pi.mul_apply]
    rw [hfun, (hlin.mul hrho_at).deriv, Function.update_eq_self]
    ring
  have hd_b_rho : coordPartial 0 (fun y ↦ (-θ * (y 0 - μ)) * steadyOU1DDensity θ μ σ y) x =
      (-θ + (-θ * (x 0 - μ)) * (-2 * θ * (x 0 - μ) / σ ^ 2)) *
        steadyOU1DDensity θ μ σ x := by
    rw [coordPartial_eq_deriv_update]
    have hlin : HasDerivAt (fun t : ℝ ↦ -θ * (t - μ)) (-θ) (x 0) :=
      (((hasDerivAt_id (x 0)).sub_const μ).const_mul (-θ)).congr_deriv (by ring)
    have hfun : (fun t : ℝ ↦ (-θ * (Function.update x 0 t 0 - μ)) *
          steadyOU1DDensity θ μ σ (Function.update x 0 t)) =
        ((fun t ↦ -θ * (t - μ)) *
          fun t ↦ steadyOU1DDensity θ μ σ (Function.update x 0 t)) := by
      ext t; simp only [Function.update_self, Pi.mul_apply]
    rw [hfun, (hlin.mul hrho_at).deriv, Function.update_eq_self]
    ring
  rw [hd2_a_rho, hd_b_rho]
  ring

private lemma steadyOU1D_poly_integrable {θ : ℝ} (hθ : 0 < θ) (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {g : (Fin 1 → ℝ) → ℝ} (hg_cont : Continuous g) (C₀ C₂ : ℝ)
    (hle : ∀ x : Fin 1 → ℝ, ‖g x‖ ≤ (C₀ + C₂ * (x 0) ^ 2) * steadyOU1DDensity θ μ σ x) :
    Integrable g volume := by
  have hv_pos : 0 < σ ^ 2 / (2 * θ) := by positivity
  have hint_pow : ∀ k : ℕ,
      Integrable (fun x : Fin 1 → ℝ ↦ (x 0) ^ k * steadyOU1DDensity θ μ σ x) volume := fun k ↦ by
    have h1d := (integrable_pow_mul_shiftedGaussian_1d (m := μ) hv_pos k).const_mul
      (Real.sqrt (θ / (Real.pi * σ ^ 2)))
    refine (integrable_1d_funUnique h1d).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [steadyOU1DDensity_apply]
    have hexp : -((x 0 - μ) ^ 2) / (2 * (σ ^ 2 / (2 * θ))) = -θ * (x 0 - μ) ^ 2 / σ ^ 2 := by
      have hθne : θ ≠ 0 := hθ.ne'
      have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
      field_simp [hθne, hσ2]
    rw [hexp]
    ring
  have hint_dom : Integrable (fun x : Fin 1 → ℝ ↦
      (C₀ + C₂ * (x 0) ^ 2) * steadyOU1DDensity θ μ σ x) volume := by
    have hrew : (fun x : Fin 1 → ℝ ↦ (C₀ + C₂ * (x 0) ^ 2) * steadyOU1DDensity θ μ σ x) =
        fun x ↦ C₀ * ((x 0) ^ 0 * steadyOU1DDensity θ μ σ x) +
          C₂ * ((x 0) ^ 2 * steadyOU1DDensity θ μ σ x) := funext fun x ↦ by
      simp only [pow_zero, one_mul]; ring
    rw [hrew]
    exact ((hint_pow 0).const_mul _).add ((hint_pow 2).const_mul _)
  exact hint_dom.mono' hg_cont.aestronglyMeasurable (ae_of_all _ hle)

/-- Intended-domain weak-duality instantiation: for `θ > 0` and `σ ≠ 0`, the measure induced by
`steadyOU1DDensity θ μ σ` is a weak steady-state Fokker–Planck solution against
`sinPlaneWaveFamily 1`. -/
theorem isSteadyFPEWeakMeasureSolution_steadyOU1D {θ : ℝ} (hθ : 0 < θ) (μ : ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) :
    IsSteadyFPEWeakMeasureSolution (fun x _ ↦ -θ * (x 0 - μ))
      (fun _ ↦ σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (sinPlaneWaveFamily 1)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (steadyOU1DDensity θ μ σ x))) := by
  have hpdf := isProbabilityDensity_steadyOU1DDensity hθ μ hσ
  have hsol := isSteadyFPEStrongSolution_steadyOU1D θ μ hσ
  have hmeas : Measurable (steadyOU1DDensity θ μ σ) := by
    change Measurable fun x : Fin 1 → ℝ ↦
      Real.sqrt (θ / (Real.pi * σ ^ 2)) * Real.exp (-θ * (x 0 - μ) ^ 2 / σ ^ 2)
    fun_prop
  have hbd_lin : ∀ A B u : ℝ, |A * u + B| ≤ |A| + |B| + |A| * u ^ 2 := fun A B u ↦ by
    have hu : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
    have h1 : |A * u + B| ≤ |A| * |u| + |B| :=
      (abs_add_le _ _).trans (by rw [abs_mul])
    nlinarith [abs_nonneg A, abs_nonneg B]
  have hcp_a_fn : ∀ i j : Fin 1, ∀ y : Fin 1 → ℝ,
      coordPartial j (fun z ↦ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j *
        steadyOU1DDensity θ μ σ z) y =
        (-2 * θ * (y 0 - μ)) * steadyOU1DDensity θ μ σ y := fun i j y ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [coordPartial_eq_deriv_update, deriv_const_mul_field]
    have hcp := coordPartial_steadyOU1DDensity θ μ σ y
    rw [coordPartial_eq_deriv_update] at hcp
    rw [hcp]
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    field_simp [hσ2]
  have hrho_hd : ∀ y : Fin 1 → ℝ,
      HasDerivAt (fun t : ℝ ↦ steadyOU1DDensity θ μ σ (Function.update y 0 t))
        ((-2 * θ * (y 0 - μ) / σ ^ 2) * steadyOU1DDensity θ μ σ y) (y 0) := fun y ↦ by
    have hcp := coordPartial_steadyOU1DDensity θ μ σ y
    rw [coordPartial_eq_deriv_update] at hcp
    have hdiff : DifferentiableAt ℝ
        (fun t : ℝ ↦ steadyOU1DDensity θ μ σ (Function.update y 0 t)) (y 0) := by
      have hf : (fun t ↦ steadyOU1DDensity θ μ σ (Function.update y 0 t)) =
          fun t ↦ Real.sqrt (θ / (Real.pi * σ ^ 2)) *
            Real.exp (-θ * (t - μ) ^ 2 / σ ^ 2) := funext fun t ↦ by simp
      rw [hf]; fun_prop
    exact hcp ▸ hdiff.hasDerivAt
  refine isSteadyFPEWeakMeasureSolution_withDensity_of_strong _ _ hmeas hpdf hsol ?_
  intro f hf
  obtain ⟨w, β, rfl⟩ := hf
  have hcont_f : ContDiff ℝ 2 (sinPlaneWave w β) :=
    contDiff_planeWave (Real.contDiff_sin (n := 2)) w β
  have hcont_rho : Continuous (steadyOU1DDensity θ μ σ) := by
    rw [steadyOU1DDensity_def]; fun_prop
  have hcont_sin : Continuous (sinPlaneWave w β) := by
    rw [sinPlaneWave_def]; fun_prop
  have hcp_f : ∀ i : Fin 1, ∀ x : Fin 1 → ℝ, coordPartial i (sinPlaneWave w β) x =
      w i * Real.cos (dotProduct w x + β) := fun i x ↦ by
    change coordPartial i (planeWave Real.sin w β) x = _
    rw [coordPartial_planeWave _ _ i x Real.differentiableAt_sin, Real.deriv_sin]
  have hcont_cos : ∀ i : Fin 1,
      Continuous (fun x : Fin 1 → ℝ ↦ w i * Real.cos (dotProduct w x + β)) := fun _ ↦ by
    fun_prop
  have ha1_2θ : |-2 * θ| = 2 * |θ| := by
    rw [show -2 * θ = (-2 : ℝ) * θ by ring, abs_mul, abs_neg, abs_of_pos two_pos]
  have ha2_2θμ : |2 * θ * μ| = 2 * |θ * μ| := by
    rw [mul_assoc, abs_mul, abs_of_pos two_pos]
  refine ⟨hcont_f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hcont1 : Continuous (fun x : Fin 1 → ℝ ↦
        ((-θ * (x 0 - μ)) * steadyOU1DDensity θ μ σ x) * sinPlaneWave w β x) :=
      (((continuous_const.mul ((continuous_apply 0).sub continuous_const)).mul hcont_rho).mul
        hcont_sin)
    refine steadyOU1D_poly_integrable hθ μ hσ hcont1 (|θ| + |θ * μ|) |θ| fun x ↦ ?_
    have hnn := hpdf.1 x
    have h1 := hbd_lin (-θ) (θ * μ) (x 0)
    have hsin := Real.abs_sin_le_one (dotProduct w x + β)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hnn]
    calc |(-θ * (x 0 - μ))| * steadyOU1DDensity θ μ σ x * |sinPlaneWave w β x|
        ≤ (|θ| + |θ * μ| + |θ| * (x 0) ^ 2) * steadyOU1DDensity θ μ σ x * 1 := by
          gcongr
          · simpa only [show -θ * (x 0 - μ) = -θ * x 0 + θ * μ by ring, abs_neg] using h1
          · simpa [sinPlaneWave_apply] using hsin
      _ = (|θ| + |θ * μ| + |θ| * (x 0) ^ 2) * steadyOU1DDensity θ μ σ x := mul_one _
  · intro i
    have hcp_b : ∀ y : Fin 1 → ℝ,
        coordPartial i (fun z ↦ (-θ * (z 0 - μ)) * steadyOU1DDensity θ μ σ z) y =
          (-θ + (2 * θ ^ 2 / σ ^ 2) * (y 0 - μ) ^ 2) * steadyOU1DDensity θ μ σ y := fun y ↦ by
      rw [Subsingleton.elim i 0, coordPartial_eq_deriv_update]
      have hd1 : HasDerivAt (fun t : ℝ ↦ -θ * (t - μ)) (-θ) (y 0) :=
        (((hasDerivAt_id (y 0)).sub_const μ).const_mul (-θ)).congr_deriv (by ring)
      have hupd : (fun t : ℝ ↦ (-θ * (Function.update y 0 t 0 - μ)) *
            steadyOU1DDensity θ μ σ (Function.update y 0 t)) =
          ((fun t ↦ -θ * (t - μ)) *
            fun t ↦ steadyOU1DDensity θ μ σ (Function.update y 0 t)) := by
        ext t; simp [Pi.mul_apply]
      rw [hupd, (hd1.mul (hrho_hd y)).deriv, Function.update_eq_self]
      ring
    simp_rw [hcp_b]
    have hp : Continuous (fun x : Fin 1 → ℝ ↦ -θ + (2 * θ ^ 2 / σ ^ 2) * (x 0 - μ) ^ 2) := by
      fun_prop
    refine steadyOU1D_poly_integrable hθ μ hσ ((hp.mul hcont_rho).mul hcont_sin)
      (|θ| + (4 * θ ^ 2 / σ ^ 2) * μ ^ 2) (4 * θ ^ 2 / σ ^ 2) fun x ↦ ?_
    have hnn := hpdf.1 x
    have hsin := Real.abs_sin_le_one (dotProduct w x + β)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hnn]
    have hcoef_nn : 0 ≤ 2 * θ ^ 2 / σ ^ 2 := by positivity
    have hbd_c : |-θ + (2 * θ ^ 2 / σ ^ 2) * (x 0 - μ) ^ 2| ≤
        |θ| + (4 * θ ^ 2 / σ ^ 2) * μ ^ 2 + (4 * θ ^ 2 / σ ^ 2) * (x 0) ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_nonneg hcoef_nn, abs_of_nonneg (sq_nonneg (x 0 - μ))]
      have hsq2 : (x 0 - μ) ^ 2 ≤ 2 * (x 0) ^ 2 + 2 * μ ^ 2 := by
        nlinarith [sq_nonneg (x 0 + μ)]
      have hmul : (2 * θ ^ 2 / σ ^ 2) * (x 0 - μ) ^ 2 ≤
          (4 * θ ^ 2 / σ ^ 2) * μ ^ 2 + (4 * θ ^ 2 / σ ^ 2) * (x 0) ^ 2 :=
        (mul_le_mul_of_nonneg_left hsq2 hcoef_nn).trans_eq (by ring)
      linarith
    calc |-θ + 2 * θ ^ 2 / σ ^ 2 * (x 0 - μ) ^ 2| * steadyOU1DDensity θ μ σ x *
          |sinPlaneWave w β x|
        ≤ (|θ| + 4 * θ ^ 2 / σ ^ 2 * μ ^ 2 + 4 * θ ^ 2 / σ ^ 2 * (x 0) ^ 2) *
            steadyOU1DDensity θ μ σ x * 1 := by
          gcongr
          simpa [sinPlaneWave_apply] using hsin
      _ = _ := mul_one _
  · intro i
    simp_rw [hcp_f i]
    have hc1 : Continuous (fun x : Fin 1 → ℝ ↦ -θ * (x 0 - μ)) := by fun_prop
    refine steadyOU1D_poly_integrable hθ μ hσ ((hc1.mul hcont_rho).mul (hcont_cos i))
      ((|θ| + |θ * μ|) * |w i|) (|θ| * |w i|) fun x ↦ ?_
    have hnn := hpdf.1 x
    have hcos := Real.abs_cos_le_one (dotProduct w x + β)
    have h1 := hbd_lin (-θ) (θ * μ) (x 0)
    rw [Real.norm_eq_abs]
    calc |((-θ * (x 0 - μ)) * steadyOU1DDensity θ μ σ x) * (w i * Real.cos (dotProduct w x + β))|
        = |(-θ * (x 0 - μ))| * steadyOU1DDensity θ μ σ x *
            (|w i| * |Real.cos (dotProduct w x + β)|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hnn, abs_mul, abs_mul]
      _ ≤ (|θ| + |θ * μ| + |θ| * (x 0) ^ 2) * steadyOU1DDensity θ μ σ x * (|w i| * 1) := by
          gcongr
          simpa only [show -θ * (x 0 - μ) = -θ * x 0 + θ * μ by ring, abs_neg] using h1
      _ = ((|θ| + |θ * μ|) * |w i| + |θ| * |w i| * (x 0) ^ 2) *
          steadyOU1DDensity θ μ σ x := by ring
  · intro i j
    simp_rw [hcp_f i]
    refine steadyOU1D_poly_integrable hθ μ hσ
      ((continuous_const.mul hcont_rho).mul (hcont_cos i)) (σ ^ 2 * |w i|) 0 fun x ↦ ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, zero_mul, add_zero]
    have hnn := hpdf.1 x
    have hcos := Real.abs_cos_le_one (dotProduct w x + β)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg σ),
      abs_of_nonneg hnn]
    calc σ ^ 2 * steadyOU1DDensity θ μ σ x * (|w 0| * |Real.cos (dotProduct w x + β)|)
        ≤ σ ^ 2 * steadyOU1DDensity θ μ σ x * (|w 0| * 1) := by gcongr
      _ = σ ^ 2 * |w 0| * steadyOU1DDensity θ μ σ x := by ring
  · intro i j
    simp_rw [hcp_a_fn i j]
    have hc1 : Continuous (fun x : Fin 1 → ℝ ↦ -2 * θ * (x 0 - μ)) := by fun_prop
    refine steadyOU1D_poly_integrable hθ μ hσ ((hc1.mul hcont_rho).mul hcont_sin)
      (2 * |θ| + 2 * |θ * μ|) (2 * |θ|) fun x ↦ ?_
    have hnn := hpdf.1 x
    have hsin := Real.abs_sin_le_one (dotProduct w x + β)
    have h1 := hbd_lin (-2 * θ) (2 * θ * μ) (x 0)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hnn]
    calc |-2 * θ * (x 0 - μ)| * steadyOU1DDensity θ μ σ x * |sinPlaneWave w β x|
        ≤ (2 * |θ| + 2 * |θ * μ| + 2 * |θ| * (x 0) ^ 2) * steadyOU1DDensity θ μ σ x * 1 := by
          gcongr
          · rw [show -2 * θ * (x 0 - μ) = (-2 * θ) * x 0 + (2 * θ * μ) by ring]
            exact h1.trans_eq (by rw [ha1_2θ, ha2_2θμ])
          · simpa [sinPlaneWave_apply] using hsin
      _ = _ := mul_one _
  · intro i j
    have hcp2_a : ∀ y : Fin 1 → ℝ,
        coordPartial i (coordPartial j (fun z ↦ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j *
          steadyOU1DDensity θ μ σ z)) y =
          (-2 * θ + (4 * θ ^ 2 / σ ^ 2) * (y 0 - μ) ^ 2) * steadyOU1DDensity θ μ σ y := fun y ↦ by
      rw [show coordPartial j (fun z ↦ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j *
            steadyOU1DDensity θ μ σ z) =
          fun z ↦ (-2 * θ * (z 0 - μ)) * steadyOU1DDensity θ μ σ z from funext (hcp_a_fn i j),
        Subsingleton.elim i 0, coordPartial_eq_deriv_update]
      have hd1 : HasDerivAt (fun t : ℝ ↦ -2 * θ * (t - μ)) (-2 * θ) (y 0) :=
        (((hasDerivAt_id (y 0)).sub_const μ).const_mul (-2 * θ)).congr_deriv (by ring)
      have hupd : (fun t : ℝ ↦ (-2 * θ * (Function.update y 0 t 0 - μ)) *
            steadyOU1DDensity θ μ σ (Function.update y 0 t)) =
          ((fun t ↦ -2 * θ * (t - μ)) *
            fun t ↦ steadyOU1DDensity θ μ σ (Function.update y 0 t)) := by
        ext t; simp [Pi.mul_apply]
      rw [hupd, (hd1.mul (hrho_hd y)).deriv, Function.update_eq_self]
      ring
    simp_rw [hcp2_a]
    have hp : Continuous (fun x : Fin 1 → ℝ ↦ -2 * θ + (4 * θ ^ 2 / σ ^ 2) * (x 0 - μ) ^ 2) := by
      fun_prop
    refine steadyOU1D_poly_integrable hθ μ hσ ((hp.mul hcont_rho).mul hcont_sin)
      (2 * |θ| + (8 * θ ^ 2 / σ ^ 2) * μ ^ 2) (8 * θ ^ 2 / σ ^ 2) fun x ↦ ?_
    have hnn := hpdf.1 x
    have hsin := Real.abs_sin_le_one (dotProduct w x + β)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hnn]
    have hcoef_nn : 0 ≤ 4 * θ ^ 2 / σ ^ 2 := by positivity
    have hbd_c : |-2 * θ + (4 * θ ^ 2 / σ ^ 2) * (x 0 - μ) ^ 2| ≤
        2 * |θ| + (8 * θ ^ 2 / σ ^ 2) * μ ^ 2 + (8 * θ ^ 2 / σ ^ 2) * (x 0) ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [ha1_2θ, abs_mul, abs_of_nonneg hcoef_nn, abs_of_nonneg (sq_nonneg (x 0 - μ))]
      have hsq2 : (x 0 - μ) ^ 2 ≤ 2 * (x 0) ^ 2 + 2 * μ ^ 2 := by
        nlinarith [sq_nonneg (x 0 + μ)]
      have hmul : (4 * θ ^ 2 / σ ^ 2) * (x 0 - μ) ^ 2 ≤
          (8 * θ ^ 2 / σ ^ 2) * μ ^ 2 + (8 * θ ^ 2 / σ ^ 2) * (x 0) ^ 2 :=
        (mul_le_mul_of_nonneg_left hsq2 hcoef_nn).trans_eq (by ring)
      linarith
    calc |-2 * θ + 4 * θ ^ 2 / σ ^ 2 * (x 0 - μ) ^ 2| * steadyOU1DDensity θ μ σ x *
          |sinPlaneWave w β x|
        ≤ (2 * |θ| + 8 * θ ^ 2 / σ ^ 2 * μ ^ 2 + 8 * θ ^ 2 / σ ^ 2 * (x 0) ^ 2) *
            steadyOU1DDensity θ μ σ x * 1 := by
          gcongr
          simpa [sinPlaneWave_apply] using hsin
      _ = _ := mul_one _
  · intro i j
    simp_rw [hcp_a_fn i j, hcp_f i]
    have hc1 : Continuous (fun x : Fin 1 → ℝ ↦ -2 * θ * (x 0 - μ)) := by fun_prop
    refine steadyOU1D_poly_integrable hθ μ hσ ((hc1.mul hcont_rho).mul (hcont_cos i))
      ((2 * |θ| + 2 * |θ * μ|) * |w i|) ((2 * |θ|) * |w i|) fun x ↦ ?_
    have hnn := hpdf.1 x
    have hcos := Real.abs_cos_le_one (dotProduct w x + β)
    have h1 := hbd_lin (-2 * θ) (2 * θ * μ) (x 0)
    rw [Real.norm_eq_abs]
    calc |((-2 * θ * (x 0 - μ)) * steadyOU1DDensity θ μ σ x) *
            (w i * Real.cos (dotProduct w x + β))|
        = |-2 * θ * (x 0 - μ)| * steadyOU1DDensity θ μ σ x *
            (|w i| * |Real.cos (dotProduct w x + β)|) := by
          simp only [abs_mul, abs_of_nonneg hnn]
      _ ≤ (2 * |θ| + 2 * |θ * μ| + 2 * |θ| * (x 0) ^ 2) *
          steadyOU1DDensity θ μ σ x * (|w i| * 1) := by
          gcongr
          rw [show -2 * θ * (x 0 - μ) = (-2 * θ) * x 0 + (2 * θ * μ) by ring]
          exact h1.trans_eq (by rw [ha1_2θ, ha2_2θμ])
      _ = ((2 * |θ| + 2 * |θ * μ|) * |w i| + 2 * |θ| * |w i| * (x 0) ^ 2) *
          steadyOU1DDensity θ μ σ x := by ring
  · intro i j
    have hcp2_f : ∀ x : Fin 1 → ℝ, coordPartial j (coordPartial i (sinPlaneWave w β)) x =
        -(w j * w i) * Real.sin (dotProduct w x + β) := fun x ↦ by
      have hd2 : deriv (deriv Real.sin) = fun u ↦ -Real.sin u := by
        rw [Real.deriv_sin]; exact funext fun u ↦ (Real.hasDerivAt_cos u).deriv
      change coordPartial j (coordPartial i (planeWave Real.sin w β)) x = _
      rw [coordPartial_coordPartial_planeWave _ _ j i x
        Real.differentiable_sin (Real.deriv_sin ▸ Real.differentiableAt_cos), hd2]
      ring
    simp_rw [hcp2_f]
    have hc2 : Continuous (fun x : Fin 1 → ℝ ↦ -(w j * w i) * Real.sin (dotProduct w x + β)) := by
      fun_prop
    refine steadyOU1D_poly_integrable hθ μ hσ ((continuous_const.mul hcont_rho).mul hc2)
      (σ ^ 2 * (|w j| * |w i|)) 0 fun x ↦ ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, zero_mul, add_zero]
    have hnn := hpdf.1 x
    have hsin := Real.abs_sin_le_one (dotProduct w x + β)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_mul,
      abs_of_nonneg (sq_nonneg σ), abs_of_nonneg hnn]
    calc σ ^ 2 * steadyOU1DDensity θ μ σ x * ((|w 0| * |w 0|) * |Real.sin (dotProduct w x + β)|)
        ≤ σ ^ 2 * steadyOU1DDensity θ μ σ x * ((|w 0| * |w 0|) * 1) := by gcongr
      _ = σ ^ 2 * (|w 0| * |w 0|) * steadyOU1DDensity θ μ σ x := by ring

/-- Global `ℝ≥0∞` minimax optimality of the 1D steady OU density against `sinPlaneWaveFamily 1`. -/
theorem worstCasePopulationWeakLoss_steadyOU1D_eq_zero {θ : ℝ} (hθ : 0 < θ) (μ : ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (K : ℕ) :
    worstCasePopulationWeakLoss (fun x _ ↦ -θ * (x 0 - μ))
      (fun _ ↦ σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) K
      (volume.withDensity (fun x ↦ ENNReal.ofReal (steadyOU1DDensity θ μ σ x))) = 0 := by
  rw [worstCasePopulationWeakLoss_apply, ENNReal.iSup_eq_zero]
  intro η
  rw [populationWeakLoss_eq_zero_of_weakSolution (isSteadyFPEWeakMeasureSolution_steadyOU1D hθ μ hσ)
    η, ENNReal.ofReal_zero]

private lemma steadyOU1D_paper_derivatives_at_two :
    let x : Fin 1 → ℝ := fun _ ↦ 2
    0 < steadyOU1DDensity 1 2 (Real.sqrt 2) x ∧
    coordPartial 0
      (fun y : Fin 1 → ℝ ↦ -(y 0 - 2) * steadyOU1DDensity 1 2 (Real.sqrt 2) y) x =
      -(steadyOU1DDensity 1 2 (Real.sqrt 2) x) ∧
    coordPartial 0 (coordPartial 0
      (fun y : Fin 1 → ℝ ↦ (Real.sqrt 2) ^ 2 * steadyOU1DDensity 1 2 (Real.sqrt 2) y)) x =
      -2 * steadyOU1DDensity 1 2 (Real.sqrt 2) x := by
  intro x
  have hx0 : x 0 = 2 := rfl
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hpos : 0 < steadyOU1DDensity 1 2 (Real.sqrt 2) x := by
    rw [steadyOU1DDensity_apply]
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)
  have hd_b : coordPartial 0
      (fun y : Fin 1 → ℝ ↦ -(y 0 - 2) * steadyOU1DDensity 1 2 (Real.sqrt 2) y) x =
      -(steadyOU1DDensity 1 2 (Real.sqrt 2) x) := by
    rw [coordPartial_eq_deriv_update]
    have hfun : (fun t : ℝ ↦ -(Function.update x 0 t 0 - 2) *
          steadyOU1DDensity 1 2 (Real.sqrt 2) (Function.update x 0 t)) =
        ((fun t : ℝ ↦ -(t - 2)) *
          fun t : ℝ ↦ Real.sqrt (1 / (Real.pi * 2)) * Real.exp (-(t - 2) ^ 2 / 2)) := by
      ext t
      dsimp only [steadyOU1DDensity_apply, Pi.mul_apply]
      rw [Function.update_self, hsq, show -1 * (t - 2) ^ 2 / 2 = -(t - 2) ^ 2 / 2 by ring]
    rw [hfun, hx0]
    have hd_rho2 : HasDerivAt
        (fun t : ℝ ↦ Real.sqrt (1 / (Real.pi * 2)) * Real.exp (-(t - 2) ^ 2 / 2)) 0 2 := by
      have hp : HasDerivAt (fun t : ℝ ↦ -(t - 2) ^ 2 / 2) 0 2 := by
        have hsub : HasDerivAt (fun t : ℝ ↦ t - 2) 1 2 := (hasDerivAt_id (2 : ℝ)).sub_const 2
        exact (((hsub.pow 2).neg).div_const 2).congr_deriv (by norm_num)
      simpa using (hp.exp).const_mul (Real.sqrt (1 / (Real.pi * 2)))
    have hlin : HasDerivAt (fun t : ℝ ↦ -(t - 2)) (-1) 2 :=
      (((hasDerivAt_id (2 : ℝ)).sub_const 2).neg).congr_deriv (by norm_num)
    rw [(hlin.mul hd_rho2).deriv]
    dsimp only [steadyOU1DDensity_apply]
    rw [hsq, hx0, show -(2 - 2) ^ 2 / (2 : ℝ) = 0 by norm_num,
      show -1 * (2 - 2) ^ 2 / (2 : ℝ) = 0 by norm_num, Real.exp_zero]
    ring
  have hsol := (isSteadyFPEStrongSolution_steadyOU1D 1 2
    (Real.sqrt_ne_zero'.mpr two_pos)).2.2.2 x
  rw [fpeStrongOp_apply] at hsol
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    show ∀ y : Fin 1 → ℝ, -1 * (y 0 - 2) = -(y 0 - 2) from fun _ ↦ by ring] at hsol
  rw [hd_b] at hsol
  exact ⟨hpos, hd_b, by linarith⟩

private lemma coordPartial_scale_1d (c : ℝ) (g : (Fin 1 → ℝ) → ℝ) (y : Fin 1 → ℝ) :
    coordPartial 0 (fun z ↦ c * g z) y = c * coordPartial 0 g y := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
  exact deriv_const_mul_field c

private lemma coordPartial2_scale_1d (c : ℝ) (g : (Fin 1 → ℝ) → ℝ) (y : Fin 1 → ℝ) :
    coordPartial 0 (coordPartial 0 (fun z ↦ c * g z)) y =
      c * coordPartial 0 (coordPartial 0 g) y := by
  have h1 : coordPartial 0 (fun z ↦ c * g z) = fun z ↦ c * coordPartial 0 g z :=
    funext (coordPartial_scale_1d c g)
  rw [h1, coordPartial_scale_1d]

/-- Counterexample witnessing that using half the variance-form diffusion `a(x) = σ² / 2 = 1`
(`σ = √2, θ = 1, μ = 2`) fails to annihilate `(2π)^{-1/2} exp(-(x₀ - 2)² / 2)` at `x = 2`. -/
theorem steadyOU1D_halfDiff_counterexample :
    let x : Fin 1 → ℝ := fun _ ↦ 2
    fpeStrongOp (fun y _ ↦ -(y 0 - 2))
      (fun _ ↦ ((Real.sqrt 2) ^ 2 / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (steadyOU1DDensity 1 2 (Real.sqrt 2)) x ≠ 0 := by
  intro x
  obtain ⟨hpos, hd_b, hd2⟩ := steadyOU1D_paper_derivatives_at_two
  rw [fpeStrongOp_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hhalf : (fun y : Fin 1 → ℝ ↦ ((Real.sqrt 2) ^ 2 / 2) *
        steadyOU1DDensity 1 2 (Real.sqrt 2) y) =
      fun y ↦ (1 / 2 : ℝ) * ((Real.sqrt 2) ^ 2 * steadyOU1DDensity 1 2 (Real.sqrt 2) y) :=
    funext fun _ ↦ by ring
  rw [hhalf, coordPartial2_scale_1d, hd2, hd_b]
  linarith

/-- Counterexample witnessing that using `-(σ / 2) ∂_x² ρ` (`a = √2` instead of `σ² = 2`) fails
to annihilate `𝒩(2, 1)` at `x = 2`. -/
theorem steadyOU1D_sqrtSigma_counterexample :
    let x : Fin 1 → ℝ := fun _ ↦ 2
    fpeStrongOp (fun y _ ↦ -(y 0 - 2))
      (fun _ ↦ (Real.sqrt 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (steadyOU1DDensity 1 2 (Real.sqrt 2)) x ≠ 0 := by
  intro x
  obtain ⟨hpos, hd_b, hd2⟩ := steadyOU1D_paper_derivatives_at_two
  rw [fpeStrongOp_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hrew : (fun y : Fin 1 → ℝ ↦ Real.sqrt 2 * steadyOU1DDensity 1 2 (Real.sqrt 2) y) =
      fun y ↦ (Real.sqrt 2 / 2) *
        ((Real.sqrt 2) ^ 2 * steadyOU1DDensity 1 2 (Real.sqrt 2) y) := by
    ext y; rw [hsq]; ring
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    nlinarith [Real.sqrt_nonneg 2, hsq]
  rw [hrew, coordPartial2_scale_1d, hd2, hd_b]
  nlinarith

/-- Counterexample witnessing that using the positive-sign drift `b(x) = +(x - 2)` with `a = 2`
gives residual `+2 * ρ(2) ≠ 0` at `x = 2` on `𝒩(2, 1)`. -/
theorem steadyOU1D_flippedDriftSign_counterexample :
    let x : Fin 1 → ℝ := fun _ ↦ 2
    fpeStrongOp (fun y _ ↦ y 0 - 2)
      (fun _ ↦ ((Real.sqrt 2) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (steadyOU1DDensity 1 2 (Real.sqrt 2)) x =
      2 * steadyOU1DDensity 1 2 (Real.sqrt 2) x ∧
    fpeStrongOp (fun y _ ↦ y 0 - 2)
      (fun _ ↦ ((Real.sqrt 2) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (steadyOU1DDensity 1 2 (Real.sqrt 2)) x ≠ 0 := by
  intro x
  obtain ⟨hpos, hd_b, hd2⟩ := steadyOU1D_paper_derivatives_at_two
  have hd_b_pos : coordPartial 0
      (fun y : Fin 1 → ℝ ↦ (y 0 - 2) * steadyOU1DDensity 1 2 (Real.sqrt 2) y) x =
      steadyOU1DDensity 1 2 (Real.sqrt 2) x := by
    have hneg : (fun y : Fin 1 → ℝ ↦ -(y 0 - 2) * steadyOU1DDensity 1 2 (Real.sqrt 2) y) =
        fun y ↦ -(1 : ℝ) * ((y 0 - 2) * steadyOU1DDensity 1 2 (Real.sqrt 2) y) :=
      funext fun _ ↦ by ring
    rw [hneg, coordPartial_scale_1d] at hd_b
    linarith
  have heq : fpeStrongOp (fun y _ ↦ y 0 - 2)
      (fun _ ↦ ((Real.sqrt 2) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (steadyOU1DDensity 1 2 (Real.sqrt 2)) x =
      2 * steadyOU1DDensity 1 2 (Real.sqrt 2) x := by
    rw [fpeStrongOp_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [hd2, hd_b_pos]
    ring
  exact ⟨heq, heq ▸ (by positivity : 0 < 2 * steadyOU1DDensity 1 2 (Real.sqrt 2) x).ne'⟩

end SteadyOU1D

/-! ### Section 3.2: 1D Double-Well Boltzmann Steady State -/

section DoubleWell1D

/-- 1D double-well potential `V(x) = (x₀² - 1)²`. -/
def doubleWell1DPotential (x : Fin 1 → ℝ) : ℝ :=
  ((x 0) ^ 2 - 1) ^ 2

lemma doubleWell1DPotential_def :
    doubleWell1DPotential = fun x : Fin 1 → ℝ ↦ ((x 0) ^ 2 - 1) ^ 2 := rfl

@[simp, grind =]
lemma doubleWell1DPotential_apply (x : Fin 1 → ℝ) :
    doubleWell1DPotential x = ((x 0) ^ 2 - 1) ^ 2 := rfl

/-- `x₀ = 1` is a global minimum of `doubleWell1DPotential` (`V(1) = 0 ≤ V(x)`). -/
theorem isMinOn_doubleWell1DPotential_one :
    IsMinOn doubleWell1DPotential Set.univ (fun _ ↦ 1) := by
  intro x _
  change doubleWell1DPotential (fun _ ↦ 1) ≤ doubleWell1DPotential x
  simp [doubleWell1DPotential_apply, sq_nonneg]

/-- `x₀ = -1` is a global minimum of `doubleWell1DPotential` (`V(-1) = 0 ≤ V(x)`). -/
theorem isMinOn_doubleWell1DPotential_neg_one :
    IsMinOn doubleWell1DPotential Set.univ (fun _ ↦ -1) := by
  intro x _
  change doubleWell1DPotential (fun _ ↦ -1) ≤ doubleWell1DPotential x
  simp [doubleWell1DPotential_apply, sq_nonneg]

/-- Double-well drift `b(x) = -dV/dx = -4x₀(x₀² - 1)`. -/
def doubleWell1DDrift (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ -4 * x 0 * ((x 0) ^ 2 - 1)

lemma doubleWell1DDrift_def :
    doubleWell1DDrift = fun x : Fin 1 → ℝ ↦ fun _ ↦ -4 * x 0 * ((x 0) ^ 2 - 1) := rfl

@[simp, grind =]
lemma doubleWell1DDrift_apply (x : Fin 1 → ℝ) (i : Fin 1) :
    doubleWell1DDrift x i = -4 * x 0 * ((x 0) ^ 2 - 1) := rfl

/-- Exact negative-gradient verification `doubleWell1DDrift x 0 = -∂₀ doubleWell1DPotential x`. -/
theorem doubleWell1DDrift_eq_neg_coordPartial (x : Fin 1 → ℝ) :
    doubleWell1DDrift x 0 = -coordPartial 0 doubleWell1DPotential x := by
  rw [doubleWell1DDrift_apply, coordPartial_eq_deriv_update]
  have hfun : (fun t : ℝ ↦ doubleWell1DPotential (Function.update x 0 t)) =
      fun t ↦ (t ^ 2 - 1) ^ 2 := funext fun t ↦ by simp [doubleWell1DPotential_apply]
  have hV : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) (4 * x 0 * ((x 0) ^ 2 - 1)) (x 0) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * x 0) (x 0) :=
      ((hasDerivAt_pow 2 (x 0)).sub_const 1).congr_deriv (by ring)
    exact (h1.pow 2).congr_deriv (by ring)
  rw [hfun, hV.deriv]
  ring

/-- Unnormalized 1D double-well Boltzmann density `exp(-2 V(x) / σ²)`. -/
noncomputable def doubleWell1DBoltzmann (σ : ℝ) (x : Fin 1 → ℝ) : ℝ :=
  Real.exp (-2 * doubleWell1DPotential x / σ ^ 2)

lemma doubleWell1DBoltzmann_def (σ : ℝ) :
    doubleWell1DBoltzmann σ = fun x ↦ Real.exp (-2 * doubleWell1DPotential x / σ ^ 2) := rfl

@[simp, grind =]
lemma doubleWell1DBoltzmann_apply (σ : ℝ) (x : Fin 1 → ℝ) :
    doubleWell1DBoltzmann σ x = Real.exp (-2 * doubleWell1DPotential x / σ ^ 2) := rfl

/-- Finite normalizability of the 1D double-well Boltzmann density for all `σ ≠ 0`. -/
theorem integrable_doubleWell1DBoltzmann {σ : ℝ} (hσ : σ ≠ 0) :
    Integrable (doubleWell1DBoltzmann σ) volume := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hdom : Integrable (fun x : Fin 1 → ℝ ↦
      Real.exp (2 / σ ^ 2) * Real.exp (-(1 / σ ^ 2) * (x 0) ^ 2)) volume :=
    (integrable_1d_funUnique
      (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / σ ^ 2))).const_mul _
  have hmeas_b : AEStronglyMeasurable (doubleWell1DBoltzmann σ) volume := by
    have hcont : Continuous (doubleWell1DBoltzmann σ) := by
      change Continuous fun x : Fin 1 → ℝ ↦ Real.exp (-2 * ((x 0) ^ 2 - 1) ^ 2 / σ ^ 2)
      fun_prop
    exact hcont.aestronglyMeasurable
  refine hdom.mono' hmeas_b (ae_of_all _ fun x ↦ ?_)
  rw [doubleWell1DBoltzmann_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hpoly : -2 * ((x 0) ^ 2 - 1) ^ 2 ≤ 2 - (x 0) ^ 2 := by
    nlinarith [sq_nonneg ((x 0) ^ 2 - 3 / 4)]
  have hdiv : (-2 * doubleWell1DPotential x) / σ ^ 2 ≤ (2 - (x 0) ^ 2) / σ ^ 2 :=
    div_le_div_of_nonneg_right hpoly hσ2.le
  refine hdiv.trans_eq ?_
  ring

/-- Positivity of the normalizing partition integral `0 < ∫ x, doubleWell1DBoltzmann σ x` for
`σ ≠ 0`. -/
theorem integral_doubleWell1DBoltzmann_pos {σ : ℝ} (hσ : σ ≠ 0) :
    0 < ∫ x : Fin 1 → ℝ, doubleWell1DBoltzmann σ x := by
  refine integral_pos_of_integrable_nonneg_ne_zero ?_ (integrable_doubleWell1DBoltzmann hσ)
    (fun _ ↦ (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'
  change Continuous fun x : Fin 1 → ℝ ↦ Real.exp (-2 * ((x 0) ^ 2 - 1) ^ 2 / σ ^ 2)
  fun_prop

/-- Exact classical steady-state solution `IsSteadyFPEStrongSolution` for any multiple
`C * doubleWell1DBoltzmann σ` of the 1D double-well Boltzmann density (`a = σ² • I`). -/
theorem isSteadyFPEStrongSolution_doubleWell1DBoltzmann {σ : ℝ} (hσ : σ ≠ 0) (C : ℝ) :
    IsSteadyFPEStrongSolution doubleWell1DDrift (fun _ ↦ σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun x ↦ C * doubleWell1DBoltzmann σ x) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hboltz_cd : ContDiff ℝ 2 (fun x : Fin 1 → ℝ ↦ C * doubleWell1DBoltzmann σ x) := by
    change ContDiff ℝ 2 fun x : Fin 1 → ℝ ↦ C * Real.exp (-2 * ((x 0) ^ 2 - 1) ^ 2 / σ ^ 2)
    fun_prop
  have hdiff_b : ∀ i : Fin 1,
      Differentiable ℝ (fun x ↦ doubleWell1DDrift x i * (C * doubleWell1DBoltzmann σ x)) := by
    intro _
    have hdrift_cd : ContDiff ℝ 2 (fun x : Fin 1 → ℝ ↦ -4 * x 0 * ((x 0) ^ 2 - 1)) := by
      fun_prop
    exact (hdrift_cd.mul hboltz_cd).differentiable two_ne_zero
  have hdiff_a : ∀ i j : Fin 1, Differentiable ℝ (fun x ↦
      (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j * (C * doubleWell1DBoltzmann σ x)) := by
    intro _ _
    exact (contDiff_const.mul hboltz_cd).differentiable two_ne_zero
  have hdiff_da : ∀ i j : Fin 1, Differentiable ℝ (coordPartial j (fun y ↦
      (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j * (C * doubleWell1DBoltzmann σ y))) := by
    intro i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact differentiable_coordPartial_of_contDiff_1d (contDiff_const.mul hboltz_cd) 0
  refine ⟨hdiff_b, hdiff_a, hdiff_da, fun x ↦ ?_⟩
  rw [fpeStrongOp_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hd_boltz : ∀ y : Fin 1 → ℝ,
      coordPartial 0 (fun z ↦ C * doubleWell1DBoltzmann σ z) y =
        (2 * (-4 * y 0 * ((y 0) ^ 2 - 1)) / σ ^ 2) * (C * doubleWell1DBoltzmann σ y) := fun y ↦ by
    have hV : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) (4 * y 0 * ((y 0) ^ 2 - 1)) (y 0) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * y 0) (y 0) :=
        ((hasDerivAt_pow 2 (y 0)).sub_const 1).congr_deriv (by ring)
      exact (h1.pow 2).congr_deriv (by ring)
    have hcp := coordPartial_boltzmann_1d (V := doubleWell1DPotential) (c := σ ^ 2) (C := C) 0 y
      hV.differentiableAt
    have hV0 : coordPartial 0 doubleWell1DPotential y = 4 * y 0 * ((y 0) ^ 2 - 1) := by
      rw [coordPartial_eq_deriv_update]
      have hf : (fun t : ℝ ↦ doubleWell1DPotential (Function.update y 0 t)) =
          fun t ↦ (t ^ 2 - 1) ^ 2 := funext fun t ↦ by simp
      rw [hf, hV.deriv]
    simp_rw [doubleWell1DBoltzmann_apply]
    rw [hcp, hV0]
    ring
  have hd_a_boltz : ∀ y : Fin 1 → ℝ,
      coordPartial 0 (fun z ↦ σ ^ 2 * (C * doubleWell1DBoltzmann σ z)) y =
        (2 * (-4 * y 0 * ((y 0) ^ 2 - 1))) * (C * doubleWell1DBoltzmann σ y) := fun y ↦ by
    rw [coordPartial_eq_deriv_update, deriv_const_mul_field]
    have hcp := hd_boltz y
    rw [coordPartial_eq_deriv_update] at hcp
    rw [hcp]
    field_simp [hσ2]
  have hrho_at : HasDerivAt (fun t : ℝ ↦ C * doubleWell1DBoltzmann σ (Function.update x 0 t))
      ((2 * (-4 * x 0 * ((x 0) ^ 2 - 1)) / σ ^ 2) * (C * doubleWell1DBoltzmann σ x)) (x 0) := by
    have hcp := hd_boltz x
    rw [coordPartial_eq_deriv_update] at hcp
    have hdiff : DifferentiableAt ℝ
        (fun t : ℝ ↦ C * doubleWell1DBoltzmann σ (Function.update x 0 t)) (x 0) :=
      ((hboltz_cd.differentiable two_ne_zero).comp (differentiable_update_coord x 0)) (x 0)
    exact hcp ▸ hdiff.hasDerivAt
  have hb_at : HasDerivAt (fun t : ℝ ↦ -4 * t * (t ^ 2 - 1)) (-12 * (x 0) ^ 2 + 4) (x 0) := by
    have hpoly : (fun t : ℝ ↦ -4 * t * (t ^ 2 - 1)) = fun t ↦ -4 * t ^ 3 + 4 * t :=
      funext fun t ↦ by ring
    rw [hpoly]
    exact (((hasDerivAt_pow 3 (x 0)).const_mul (-4)).add
      ((hasDerivAt_id (x 0)).const_mul 4)).congr_deriv (by ring)
  have hd2_a : coordPartial 0 (coordPartial 0
      (fun z ↦ σ ^ 2 * (C * doubleWell1DBoltzmann σ z))) x =
      (2 * (-12 * (x 0) ^ 2 + 4) +
        (2 * (-4 * x 0 * ((x 0) ^ 2 - 1))) *
          (2 * (-4 * x 0 * ((x 0) ^ 2 - 1)) / σ ^ 2)) * (C * doubleWell1DBoltzmann σ x) := by
    rw [show coordPartial 0 (fun z ↦ σ ^ 2 * (C * doubleWell1DBoltzmann σ z)) =
        fun y ↦ (2 * (-4 * y 0 * ((y 0) ^ 2 - 1))) * (C * doubleWell1DBoltzmann σ y) from
      funext hd_a_boltz, coordPartial_eq_deriv_update]
    have hfun : (fun t : ℝ ↦ (2 * (-4 * Function.update x 0 t 0 *
          ((Function.update x 0 t 0) ^ 2 - 1))) *
          (C * doubleWell1DBoltzmann σ (Function.update x 0 t))) =
        ((fun t ↦ 2 * (-4 * t * (t ^ 2 - 1))) *
          fun t ↦ C * doubleWell1DBoltzmann σ (Function.update x 0 t)) := by
      ext t; simp only [Function.update_self, Pi.mul_apply]
    rw [hfun, ((hb_at.const_mul 2).mul hrho_at).deriv, Function.update_eq_self]
    ring
  have hd_b : coordPartial 0 (fun y ↦ doubleWell1DDrift y 0 * (C * doubleWell1DBoltzmann σ y)) x =
      ((-12 * (x 0) ^ 2 + 4) +
        (-4 * x 0 * ((x 0) ^ 2 - 1)) *
          (2 * (-4 * x 0 * ((x 0) ^ 2 - 1)) / σ ^ 2)) * (C * doubleWell1DBoltzmann σ x) := by
    rw [coordPartial_eq_deriv_update]
    have hfun : (fun t : ℝ ↦ doubleWell1DDrift (Function.update x 0 t) 0 *
          (C * doubleWell1DBoltzmann σ (Function.update x 0 t))) =
        ((fun t ↦ -4 * t * (t ^ 2 - 1)) *
          fun t ↦ C * doubleWell1DBoltzmann σ (Function.update x 0 t)) := by
      ext t; simp only [doubleWell1DDrift_apply, Function.update_self, Pi.mul_apply]
    rw [hfun, (hb_at.mul hrho_at).deriv, Function.update_eq_self]
    ring
  rw [hd2_a, hd_b]
  ring

/-- Normalized 1D double-well Boltzmann probability density
`Z(σ)⁻¹ exp(-2 V(x) / σ²)` where `Z(σ) = ∫ y, exp(-2 V(y) / σ²)`. -/
noncomputable def doubleWell1DDensity (σ : ℝ) (x : Fin 1 → ℝ) : ℝ :=
  (∫ y : Fin 1 → ℝ, doubleWell1DBoltzmann σ y)⁻¹ * doubleWell1DBoltzmann σ x

lemma doubleWell1DDensity_def (σ : ℝ) :
    doubleWell1DDensity σ = fun x ↦
      (∫ y : Fin 1 → ℝ, doubleWell1DBoltzmann σ y)⁻¹ * doubleWell1DBoltzmann σ x := rfl

@[simp, grind =]
lemma doubleWell1DDensity_apply (σ : ℝ) (x : Fin 1 → ℝ) :
    doubleWell1DDensity σ x =
      (∫ y : Fin 1 → ℝ, doubleWell1DBoltzmann σ y)⁻¹ * doubleWell1DBoltzmann σ x := rfl

/-- For `σ ≠ 0`, `doubleWell1DDensity σ` is a classical probability density
(`IsProbabilityDensity`). -/
theorem isProbabilityDensity_doubleWell1DDensity {σ : ℝ} (hσ : σ ≠ 0) :
    IsProbabilityDensity (doubleWell1DDensity σ) := by
  have hZ : 0 < ∫ y : Fin 1 → ℝ, doubleWell1DBoltzmann σ y := integral_doubleWell1DBoltzmann_pos hσ
  refine ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le, ?_⟩
  rw [doubleWell1DDensity_def, integral_const_mul, inv_mul_cancel₀ hZ.ne']

/-- For `σ ≠ 0`, the normalized probability density `doubleWell1DDensity σ` solves the 1D
double-well steady-state Fokker–Planck PDE (`IsSteadyFPEStrongSolution`). -/
theorem isSteadyFPEStrongSolution_doubleWell1DDensity {σ : ℝ} (hσ : σ ≠ 0) :
    IsSteadyFPEStrongSolution doubleWell1DDrift (fun _ ↦ σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (doubleWell1DDensity σ) :=
  isSteadyFPEStrongSolution_doubleWell1DBoltzmann hσ _

end DoubleWell1D

end Papers.arxiv_2509_14575
