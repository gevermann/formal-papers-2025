module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrew Qing He, Wei Cai, "Learning Neural Pushforward Samplers for Distributions from
Fokker-Planck Equations by Weak Adversarial Training", arXiv:2509.14575,
https://arxiv.org/abs/2509.14575. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2509_14575.SteadyOperators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Two-Dimensional Analytical Steady-State Fokker–Planck Benchmarks

This module formalizes the general 2D Gibbs–Boltzmann steady-state theorem with divergence-free
orthogonal drift and its concrete instantiations and discrepancy counterexamples from Sections 3.3
and 3.4 of He and Cai (`arXiv:2509.14575`):

1. **General 2D Gibbs–Boltzmann Steady-State Theorem**:
   `isSteadyFPEStrongSolution_boltzmann_2d` proves that for any `C³` potential `V : ℝ² → ℝ` and
   differentiable vector field `b_div` with `∇ · b_div = 0` and `b_div · ∇ V = 0`, every scaled
   Boltzmann density `C * exp(-2 V(x) / σ²)` satisfies `IsSteadyFPEStrongSolution` with drift
   `-∇ V + b_div` and isotropic variance-form diffusion `a = σ² • I`.
2. **Section 3.3 — 2D Double-Peak Boltzmann Steady-State**:
   Potential `V(x₁, x₂) = ((x₁ - 1)² + (x₂ - 1)²)((x₁ + 1)² + (x₂ + 1)²)` with global minima at
   `(1, 1)` and `(-1, -1)`, explicit gradient drift `doublePeak2DDrift = -∇ V`, finite positive
   partition integral, normalized density `doublePeak2DDensity`, `IsSteadyFPEStrongSolution`, and
   direct refutation of `a = (σ² / 2) • I` at `(1, 1)` (`README.md#formalization-notes` Entry 4).
3. **Section 3.4 — 2D Ring Potential with Rotational Drift**:
   Smooth ring potential `V(x₁, x₂) = (1/4)(x₁² + x₂² - r₀²)²` minimized on the circle
   `x₁² + x₂² = r₀²`, radial gradient drift `ring2DRadialDrift = -∇ V`, refutation of the extra
   factor of `2` in `b_radial` at `(1, 0)` (`README.md#formalization-notes` Entry 5),
   divergence-free rotational drift
   `b_tangent = ω(-x₂, x₁)^T`, orthogonality `b_tangent · ∇ V = 0`, rotational symmetry and closed
   form `exp(-(r² - r₀²)² / (2σ²))`, normalized density `ring2DDensity`,
   `IsSteadyFPEStrongSolution`, and direct refutation of `a = (σ² / 2) • I` at `(r₀, 0)`
   (`README.md#formalization-notes` Entry 4).

## Main declarations

- `Papers.arxiv_2509_14575.isSteadyFPEStrongSolution_boltzmann_2d`.
- `Papers.arxiv_2509_14575.doublePeak2DPotential`,
  `Papers.arxiv_2509_14575.isMinOn_doublePeak2DPotential_pos`,
  `Papers.arxiv_2509_14575.isMinOn_doublePeak2DPotential_neg`,
  `Papers.arxiv_2509_14575.doublePeak2DDrift`,
  `Papers.arxiv_2509_14575.doublePeak2DDrift_eq_neg_coordPartial`,
  `Papers.arxiv_2509_14575.doublePeak2DBoltzmann`,
  `Papers.arxiv_2509_14575.integrable_doublePeak2DBoltzmann`,
  `Papers.arxiv_2509_14575.integral_doublePeak2DBoltzmann_pos`,
  `Papers.arxiv_2509_14575.isSteadyFPEStrongSolution_doublePeak2DBoltzmann`,
  `Papers.arxiv_2509_14575.doublePeak2DDensity`,
  `Papers.arxiv_2509_14575.isProbabilityDensity_doublePeak2DDensity`,
  `Papers.arxiv_2509_14575.isSteadyFPEStrongSolution_doublePeak2DDensity`,
  `Papers.arxiv_2509_14575.doublePeak2D_halfDiff_counterexample`.
- `Papers.arxiv_2509_14575.ring2DPotential`,
  `Papers.arxiv_2509_14575.isMinOn_ring2DPotential_of_norm_sq_eq`,
  `Papers.arxiv_2509_14575.ring2DRadialDrift`,
  `Papers.arxiv_2509_14575.ring2DRadialDrift_eq_neg_coordPartial`,
  `Papers.arxiv_2509_14575.ring2D_gradient_factor_counterexample`,
  `Papers.arxiv_2509_14575.ring2DTangentDrift`,
  `Papers.arxiv_2509_14575.div_ring2DTangentDrift_eq_zero`,
  `Papers.arxiv_2509_14575.ring2DTangentDrift_dot_grad_eq_zero`,
  `Papers.arxiv_2509_14575.ring2DBoltzmann`,
  `Papers.arxiv_2509_14575.ring2DBoltzmann_eq_exp_ring`,
  `Papers.arxiv_2509_14575.ring2DBoltzmann_eq_of_sum_sq_eq`,
  `Papers.arxiv_2509_14575.integrable_ring2DBoltzmann`,
  `Papers.arxiv_2509_14575.integral_ring2DBoltzmann_pos`,
  `Papers.arxiv_2509_14575.isSteadyFPEStrongSolution_ring2DBoltzmann`,
  `Papers.arxiv_2509_14575.ring2DDensity`,
  `Papers.arxiv_2509_14575.isProbabilityDensity_ring2DDensity`,
  `Papers.arxiv_2509_14575.isSteadyFPEStrongSolution_ring2DDensity`,
  `Papers.arxiv_2509_14575.ring2D_halfDiff_counterexample`,
  `Papers.arxiv_2509_14575.diffusionScaling_2d_counterexample`.

## Source correspondence

From `main.tex` (Sections 3.3 and 3.4):
- Section 3.3, Eqs. (29)–(31): `doublePeak2DPotential`,
  `isMinOn_doublePeak2DPotential_pos`, `isMinOn_doublePeak2DPotential_neg`, `doublePeak2DDrift`,
  `doublePeak2DDrift_eq_neg_coordPartial`, `doublePeak2DBoltzmann`,
  `integrable_doublePeak2DBoltzmann`, `integral_doublePeak2DBoltzmann_pos`,
  `isSteadyFPEStrongSolution_doublePeak2DBoltzmann`, `doublePeak2DDensity`,
  `isProbabilityDensity_doublePeak2DDensity`, `isSteadyFPEStrongSolution_doublePeak2DDensity`,
  `doublePeak2D_halfDiff_counterexample`.
- Section 3.4, Eqs. (32)–(37): `isSteadyFPEStrongSolution_boltzmann_2d`,
  `ring2DPotential`, `isMinOn_ring2DPotential_of_norm_sq_eq`, `ring2DRadialDrift`,
  `ring2DRadialDrift_eq_neg_coordPartial`, `ring2D_gradient_factor_counterexample`,
  `ring2DTangentDrift`, `div_ring2DTangentDrift_eq_zero`, `ring2DTangentDrift_dot_grad_eq_zero`,
  `ring2DBoltzmann`, `ring2DBoltzmann_eq_exp_ring`, `ring2DBoltzmann_eq_of_sum_sq_eq`,
  `integrable_ring2DBoltzmann`, `integral_ring2DBoltzmann_pos`,
  `isSteadyFPEStrongSolution_ring2DBoltzmann`, `ring2DDensity`,
  `isProbabilityDensity_ring2DDensity`, `isSteadyFPEStrongSolution_ring2DDensity`,
  `ring2D_halfDiff_counterexample`, `diffusionScaling_2d_counterexample`.

## Formalization Notes

See `README.md#formalization-notes`:
- Entry 4 (Sections 3.3.1 & 3.4.1): `a = (σ² / 2) • I` vs variance-form `a = σ² • I` required for
  Boltzmann density `∝ exp(-2 V / σ²)`; witnessed by `doublePeak2D_halfDiff_counterexample`,
  `ring2D_halfDiff_counterexample`, and `diffusionScaling_2d_counterexample`.
- Entry 5 (Section 3.4.1 Eqs. (32)–(34)): factor-of-`2` discrepancy in `b_radial = -∇ V`;
  witnessed by `ring2D_gradient_factor_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2509_14575

open ProbabilityTheory MeasureTheory Matrix
open scoped BigOperators

/-! ### General 2D Gibbs–Boltzmann Steady-State Infrastructure -/

section PlanarBoltzmann

private lemma deriv_exp_neg_div_2d {V : ℝ → ℝ} {c x : ℝ}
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

private lemma coordPartial_boltzmann_2d {n : ℕ} {V : (Fin n → ℝ) → ℝ} {c C : ℝ}
    (i : Fin n) (x : Fin n → ℝ)
    (hV : DifferentiableAt ℝ (fun t ↦ V (Function.update x i t)) (x i)) :
    coordPartial i (fun y ↦ C * Real.exp (-2 * V y / c)) x =
      (-2 * coordPartial i V x / c) * (C * Real.exp (-2 * V x / c)) := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
  have h := deriv_exp_neg_div_2d (c := c) hV C (x := x i)
  simpa only [Function.update_self, Function.update_eq_self] using h

private lemma differentiable_coordPartial_of_contDiff_2d {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (i : Fin n) : Differentiable ℝ (coordPartial i f) := by
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hdf2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hcp : coordPartial i f =
      fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)) (fderiv ℝ f y) :=
    funext fun y ↦ by rw [coordPartial_apply, (hdf y).lineDeriv_eq_fderiv]; rfl
  rw [hcp]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).differentiable.comp hdf2

private lemma integrable_2d_prod_of_1d {f g : ℝ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    Integrable (fun x : Fin 2 → ℝ ↦ f (x 0) * g (x 1)) volume := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have hprod : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (volume.prod volume) := hf.mul_prod hg
  have hcomp := hmp.integrable_comp_of_integrable hprod
  simpa only [Function.comp_def, e, MeasurableEquiv.finTwoArrow_apply] using hcomp

/-- General 2D Gibbs–Boltzmann steady-state theorem with divergence-free orthogonal drift: if
`V : (Fin 2 → ℝ) → ℝ` is `C³`, `b_div` is differentiable with `∇ · b_div = 0` and
`b_div · ∇ V = 0`, and `σ ≠ 0`, then `C * exp(-2 V(x) / σ²)` is a classical strong solution of the
steady-state Fokker–Planck PDE with drift `-∇ V + b_div` and isotropic diffusion `σ² • I`. -/
theorem isSteadyFPEStrongSolution_boltzmann_2d {V : (Fin 2 → ℝ) → ℝ} (hV : ContDiff ℝ 3 V)
    {b_div : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hb_diff : ∀ i, Differentiable ℝ (fun y ↦ b_div y i))
    (hb_div_zero : ∀ y, ∑ i : Fin 2, coordPartial i (fun z ↦ b_div z i) y = 0)
    (hb_orth : ∀ y, ∑ i : Fin 2, b_div y i * coordPartial i V y = 0)
    {σ : ℝ} (hσ : σ ≠ 0) (C : ℝ) :
    IsSteadyFPEStrongSolution (fun y i ↦ -coordPartial i V y + b_div y i)
      (fun _ ↦ σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun y ↦ C * Real.exp (-2 * V y / σ ^ 2)) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hdV : Differentiable ℝ V := hV.differentiable (by norm_num)
  have hcpV_cd : ∀ i : Fin 2, ContDiff ℝ 2 (coordPartial i V) := fun i ↦ by
    have hdf1 : ContDiff ℝ 2 (fderiv ℝ V) := hV.fderiv_right (m := 2) (by norm_num)
    have hcp : coordPartial i V =
        fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)) (fderiv ℝ V y) :=
      funext fun y ↦ by rw [coordPartial_apply, (hdV y).lineDeriv_eq_fderiv]; rfl
    rw [hcp]
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).contDiff.comp hdf1
  have hd_cpV : ∀ i : Fin 2, Differentiable ℝ (coordPartial i V) :=
    fun i ↦ (hcpV_cd i).differentiable two_ne_zero
  let ρ : (Fin 2 → ℝ) → ℝ := fun y ↦ C * Real.exp (-2 * V y / σ ^ 2)
  have hρ_cd : ContDiff ℝ 2 ρ := by
    have hpow : ρ = fun y ↦ C * Real.exp ((-2 / σ ^ 2) * V y) :=
      funext fun y ↦ by simp only [ρ]; congr 2; ring
    rw [hpow]
    exact contDiff_const.mul ((contDiff_const.mul (hV.of_le (by norm_num))).exp)
  have hρ_diff : Differentiable ℝ ρ := hρ_cd.differentiable two_ne_zero
  have hdiff_b : ∀ i : Fin 2,
      Differentiable ℝ (fun y ↦ (-coordPartial i V y + b_div y i) * ρ y) := fun i ↦
    ((hd_cpV i).neg.add (hb_diff i)).mul hρ_diff
  have hdiff_a : ∀ i j : Fin 2,
      Differentiable ℝ (fun y ↦ (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j * ρ y) :=
    fun _ _ ↦ hρ_diff.const_mul _
  have hdiff_da : ∀ i j : Fin 2, Differentiable ℝ (coordPartial j
      (fun y ↦ (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j * ρ y)) := fun _ j ↦
    differentiable_coordPartial_of_contDiff_2d (contDiff_const.mul hρ_cd) j
  refine ⟨hdiff_b, hdiff_a, hdiff_da, fun x ↦ ?_⟩
  have hcp_ρ : ∀ i : Fin 2, ∀ y : Fin 2 → ℝ,
      coordPartial i ρ y = (-2 * coordPartial i V y / σ ^ 2) * ρ y := fun i y ↦
    coordPartial_boltzmann_2d i y ((hdV.comp (differentiable_update_coord y i)) (y i))
  have hdiff_i : ∀ i : Fin 2, coordPartial i (coordPartial i (fun y ↦ σ ^ 2 * ρ y)) x =
      (-2 * coordPartial i (coordPartial i V) x +
        (4 / σ ^ 2) * (coordPartial i V x) ^ 2) * ρ x := fun i ↦ by
    have hfirst : coordPartial i (fun y ↦ σ ^ 2 * ρ y) =
        fun y ↦ (-2 * coordPartial i V y) * ρ y := funext fun y ↦ by
      rw [coordPartial_eq_deriv_update, deriv_const_mul_field]
      have hcp := hcp_ρ i y
      rw [coordPartial_eq_deriv_update] at hcp
      rw [hcp]
      field_simp [hσ2]
    rw [hfirst, coordPartial_mul i ((hd_cpV i x).const_mul (-2)) (hρ_diff x)]
    have hcm : coordPartial i (fun z ↦ -2 * coordPartial i V z) x =
        -2 * coordPartial i (coordPartial i V) x := by
      rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
      exact deriv_const_mul_field (-2)
    rw [hcm, hcp_ρ i x]
    field_simp [hσ2]
    ring
  have hdrift_i : ∀ i : Fin 2,
      coordPartial i (fun y ↦ (-coordPartial i V y + b_div y i) * ρ y) x =
        (-coordPartial i (coordPartial i V) x + coordPartial i (fun z ↦ b_div z i) x +
          (-coordPartial i V x + b_div x i) * (-2 * coordPartial i V x / σ ^ 2)) * ρ x := by
    intro i
    have hdf_i : DifferentiableAt ℝ (fun y ↦ -coordPartial i V y + b_div y i) x :=
      (hd_cpV i x).neg.add (hb_diff i x)
    rw [coordPartial_mul i hdf_i (hρ_diff x)]
    have hdl : coordPartial i (fun z ↦ -coordPartial i V z + b_div z i) x =
        -coordPartial i (coordPartial i V) x + coordPartial i (fun z ↦ b_div z i) x := by
      rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
      have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ -coordPartial i V (Function.update x i t)) (x i) :=
        ((hd_cpV i).neg.comp (differentiable_update_coord x i)) (x i)
      have h2 : DifferentiableAt ℝ (fun t : ℝ ↦ b_div (Function.update x i t) i) (x i) :=
        ((hb_diff i).comp (differentiable_update_coord x i)) (x i)
      rw [deriv_fun_add h1 h2]
      congr 1
      exact deriv.neg
    rw [hdl, hcp_ρ i x]
    ring
  rw [fpeStrongOp_apply]
  have hdiag : ∑ i : Fin 2, ∑ j : Fin 2,
        coordPartial i (coordPartial j (fun y ↦ (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j * ρ y))
          x =
      ∑ i : Fin 2, coordPartial i (coordPartial i (fun y ↦ σ ^ 2 * ρ y)) x := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hzero : (fun y : Fin 2 → ℝ ↦
          (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j * ρ y) = fun _ ↦ 0 := by
        ext y; simp [hji.symm]
      rw [hzero]
      have hcp0 : coordPartial j (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
        funext fun y ↦ coordPartial_const j 0 y
      rw [hcp0, coordPartial_const]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  change -(1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
      coordPartial i (coordPartial j
        (fun y ↦ (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j * ρ y)) x +
      ∑ i : Fin 2, coordPartial i (fun y ↦ (-coordPartial i V y + b_div y i) * ρ y) x = 0
  rw [hdiag]
  simp_rw [hdiff_i, hdrift_i, ← Finset.sum_mul]
  have hcancel : -(1 / 2 : ℝ) * ∑ i : Fin 2, (-2 * coordPartial i (coordPartial i V) x +
          4 / σ ^ 2 * coordPartial i V x ^ 2) +
        ∑ i : Fin 2, (-coordPartial i (coordPartial i V) x +
          coordPartial i (fun z ↦ b_div z i) x +
          (-coordPartial i V x + b_div x i) * (-2 * coordPartial i V x / σ ^ 2)) = 0 := by
    have h1 : ∑ i : Fin 2, (-2 * coordPartial i (coordPartial i V) x +
          4 / σ ^ 2 * coordPartial i V x ^ 2) =
        -2 * ∑ i : Fin 2, coordPartial i (coordPartial i V) x +
          (4 / σ ^ 2) * ∑ i : Fin 2, coordPartial i V x ^ 2 := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ i : Fin 2, (-coordPartial i (coordPartial i V) x +
          coordPartial i (fun z ↦ b_div z i) x +
          (-coordPartial i V x + b_div x i) * (-2 * coordPartial i V x / σ ^ 2)) =
        -(∑ i : Fin 2, coordPartial i (coordPartial i V) x) +
          (∑ i : Fin 2, coordPartial i (fun z ↦ b_div z i) x) +
          (2 / σ ^ 2) * (∑ i : Fin 2, coordPartial i V x ^ 2) -
          (2 / σ ^ 2) * (∑ i : Fin 2, b_div x i * coordPartial i V x) := by
      have hterm : ∀ i : Fin 2, -coordPartial i (coordPartial i V) x +
            coordPartial i (fun z ↦ b_div z i) x +
            (-coordPartial i V x + b_div x i) * (-2 * coordPartial i V x / σ ^ 2) =
          (-coordPartial i (coordPartial i V) x + coordPartial i (fun z ↦ b_div z i) x) +
            (2 / σ ^ 2 * coordPartial i V x ^ 2 -
              2 / σ ^ 2 * (b_div x i * coordPartial i V x)) := fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum]
      ring
    rw [h1, h2, hb_div_zero x, hb_orth x]
    ring
  have hfactor : -(1 / 2 : ℝ) * ((∑ i : Fin 2, (-2 * coordPartial i (coordPartial i V) x +
        4 / σ ^ 2 * coordPartial i V x ^ 2)) * ρ x) +
      (∑ i : Fin 2, (-coordPartial i (coordPartial i V) x +
        coordPartial i (fun z ↦ b_div z i) x +
        (-coordPartial i V x + b_div x i) * (-2 * coordPartial i V x / σ ^ 2))) * ρ x =
      (-(1 / 2 : ℝ) * ∑ i : Fin 2, (-2 * coordPartial i (coordPartial i V) x +
        4 / σ ^ 2 * coordPartial i V x ^ 2) +
      ∑ i : Fin 2, (-coordPartial i (coordPartial i V) x +
        coordPartial i (fun z ↦ b_div z i) x +
        (-coordPartial i V x + b_div x i) * (-2 * coordPartial i V x / σ ^ 2))) * ρ x := by ring
  rw [hfactor, hcancel, zero_mul]

private lemma boltzmann_2d_halfDiff_nonzero {b : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {σ : ℝ} {ρ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hsol : fpeStrongOp b (fun _ ↦ σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ρ x = 0)
    (hdr : ∑ i : Fin 2, coordPartial i (fun y ↦ b y i * ρ y) x ≠ 0) :
    fpeStrongOp b (fun _ ↦ (σ ^ 2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ρ x ≠ 0 := by
  rw [fpeStrongOp_apply] at hsol ⊢
  have hlin : ∀ i j : Fin 2,
      coordPartial i (coordPartial j
        (fun y ↦ ((σ ^ 2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j * ρ y)) x =
      (1 / 2 : ℝ) * coordPartial i (coordPartial j
        (fun y ↦ (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j * ρ y)) x := fun i j ↦ by
    have hfun : (fun y ↦ ((σ ^ 2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j * ρ y) =
        fun y ↦ (1 / 2 : ℝ) * ((σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j * ρ y) := by
      ext y; simp [Matrix.smul_apply]; ring
    rw [hfun]
    have hc : ∀ (k : Fin 2) (g : (Fin 2 → ℝ) → ℝ) (z : Fin 2 → ℝ),
        coordPartial k (fun y ↦ (1 / 2 : ℝ) * g y) z = (1 / 2 : ℝ) * coordPartial k g z :=
      fun k g z ↦ by
        rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
        exact deriv_const_mul_field _
    rw [show coordPartial j (fun y ↦ (1 / 2 : ℝ) *
          ((σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j * ρ y)) =
        fun z ↦ (1 / 2 : ℝ) * coordPartial j
          (fun y ↦ (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j * ρ y) z from funext (hc j _),
      hc i]
  simp_rw [hlin, ← Finset.mul_sum]
  intro heq
  apply hdr
  linarith

end PlanarBoltzmann

/-! ### Section 3.3: 2D Double-Peak Boltzmann Steady State -/

section DoublePeak2D

/-- 2D double-well potential `V(x₁, x₂) = ((x₁ - 1)² + (x₂ - 1)²)((x₁ + 1)² + (x₂ + 1)²)`. -/
def doublePeak2DPotential (x : Fin 2 → ℝ) : ℝ :=
  ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2) * ((x 0 + 1) ^ 2 + (x 1 + 1) ^ 2)

lemma doublePeak2DPotential_def :
    doublePeak2DPotential =
      fun x : Fin 2 → ℝ ↦ ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2) * ((x 0 + 1) ^ 2 + (x 1 + 1) ^ 2) :=
  rfl

@[simp, grind =]
lemma doublePeak2DPotential_apply (x : Fin 2 → ℝ) :
    doublePeak2DPotential x =
      ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2) * ((x 0 + 1) ^ 2 + (x 1 + 1) ^ 2) := rfl

/-- `(1, 1)` is a global minimum of `doublePeak2DPotential` (`V(1, 1) = 0 ≤ V(x)`). -/
theorem isMinOn_doublePeak2DPotential_pos :
    IsMinOn doublePeak2DPotential Set.univ (fun _ ↦ 1) := by
  intro x _
  change doublePeak2DPotential (fun _ ↦ 1) ≤ doublePeak2DPotential x
  rw [doublePeak2DPotential_apply, doublePeak2DPotential_apply]
  have h0 : ((1 : ℝ) - 1) ^ 2 + ((1 : ℝ) - 1) ^ 2 = 0 := by norm_num
  rw [h0, zero_mul]
  positivity

/-- `(-1, -1)` is a global minimum of `doublePeak2DPotential` (`V(-1, -1) = 0 ≤ V(x)`). -/
theorem isMinOn_doublePeak2DPotential_neg :
    IsMinOn doublePeak2DPotential Set.univ (fun _ ↦ -1) := by
  intro x _
  change doublePeak2DPotential (fun _ ↦ -1) ≤ doublePeak2DPotential x
  rw [doublePeak2DPotential_apply, doublePeak2DPotential_apply]
  have h0 : ((-1 : ℝ) + 1) ^ 2 + ((-1 : ℝ) + 1) ^ 2 = 0 := by norm_num
  rw [h0, mul_zero]
  positivity

/-- 2D double-peak drift vector `b(x) = -∇ V(x)`. -/
def doublePeak2DDrift (x : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => -2 * (x 0 - 1) * ((x 0 + 1) ^ 2 + (x 1 + 1) ^ 2) -
      2 * (x 0 + 1) * ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2)
  | 1 => -2 * (x 1 - 1) * ((x 0 + 1) ^ 2 + (x 1 + 1) ^ 2) -
      2 * (x 1 + 1) * ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2)

lemma doublePeak2DDrift_def :
    doublePeak2DDrift = fun x : Fin 2 → ℝ ↦ fun i : Fin 2 ↦ match i with
      | 0 => -2 * (x 0 - 1) * ((x 0 + 1) ^ 2 + (x 1 + 1) ^ 2) -
          2 * (x 0 + 1) * ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2)
      | 1 => -2 * (x 1 - 1) * ((x 0 + 1) ^ 2 + (x 1 + 1) ^ 2) -
          2 * (x 1 + 1) * ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2) := by
  ext x i; fin_cases i <;> rfl

@[simp, grind =]
lemma doublePeak2DDrift_zero (x : Fin 2 → ℝ) :
    doublePeak2DDrift x 0 =
      -2 * (x 0 - 1) * ((x 0 + 1) ^ 2 + (x 1 + 1) ^ 2) -
        2 * (x 0 + 1) * ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2) := rfl

@[simp, grind =]
lemma doublePeak2DDrift_one (x : Fin 2 → ℝ) :
    doublePeak2DDrift x 1 =
      -2 * (x 1 - 1) * ((x 0 + 1) ^ 2 + (x 1 + 1) ^ 2) -
        2 * (x 1 + 1) * ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2) := rfl

/-- Verification that `doublePeak2DDrift` equals `-∇ doublePeak2DPotential`. -/
theorem doublePeak2DDrift_eq_neg_coordPartial (i : Fin 2) (x : Fin 2 → ℝ) :
    doublePeak2DDrift x i = -coordPartial i doublePeak2DPotential x := by
  fin_cases i
  · change doublePeak2DDrift x 0 = -coordPartial 0 doublePeak2DPotential x
    rw [coordPartial_eq_deriv_update]
    have hfun : (fun t : ℝ ↦ doublePeak2DPotential (Function.update x 0 t)) =
        ((fun t ↦ (t - 1) ^ 2 + (x 1 - 1) ^ 2) *
          fun t ↦ (t + 1) ^ 2 + (x 1 + 1) ^ 2) := by
      ext t; simp [doublePeak2DPotential_apply]
    rw [hfun]
    have hd1 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2 + (x 1 - 1) ^ 2) (2 * (x 0 - 1)) (x 0) :=
      ((((hasDerivAt_id (x 0)).sub_const 1).pow 2).add_const _).congr_deriv (by dsimp; ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ 2 + (x 1 + 1) ^ 2) (2 * (x 0 + 1)) (x 0) :=
      ((((hasDerivAt_id (x 0)).add_const 1).pow 2).add_const _).congr_deriv (by dsimp; ring)
    rw [(hd1.mul hd2).deriv, doublePeak2DDrift_zero]
    ring
  · change doublePeak2DDrift x 1 = -coordPartial 1 doublePeak2DPotential x
    rw [coordPartial_eq_deriv_update]
    have hfun : (fun t : ℝ ↦ doublePeak2DPotential (Function.update x 1 t)) =
        ((fun t ↦ (x 0 - 1) ^ 2 + (t - 1) ^ 2) *
          fun t ↦ (x 0 + 1) ^ 2 + (t + 1) ^ 2) := by
      ext t; simp [doublePeak2DPotential_apply]
    rw [hfun]
    have hd1 : HasDerivAt (fun t : ℝ ↦ (x 0 - 1) ^ 2 + (t - 1) ^ 2) (2 * (x 1 - 1)) (x 1) :=
      ((((hasDerivAt_id (x 1)).sub_const 1).pow 2).const_add _).congr_deriv (by dsimp; ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (x 0 + 1) ^ 2 + (t + 1) ^ 2) (2 * (x 1 + 1)) (x 1) :=
      ((((hasDerivAt_id (x 1)).add_const 1).pow 2).const_add _).congr_deriv (by dsimp; ring)
    rw [(hd1.mul hd2).deriv, doublePeak2DDrift_one]
    ring

/-- Unnormalized 2D double-peak Boltzmann density `exp(-2 V(x) / σ²)`. -/
noncomputable def doublePeak2DBoltzmann (σ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  Real.exp (-2 * doublePeak2DPotential x / σ ^ 2)

lemma doublePeak2DBoltzmann_def (σ : ℝ) :
    doublePeak2DBoltzmann σ = fun x ↦ Real.exp (-2 * doublePeak2DPotential x / σ ^ 2) := rfl

@[simp, grind =]
lemma doublePeak2DBoltzmann_apply (σ : ℝ) (x : Fin 2 → ℝ) :
    doublePeak2DBoltzmann σ x = Real.exp (-2 * doublePeak2DPotential x / σ ^ 2) := rfl

/-- Finite normalizability of the 2D double-peak Boltzmann density for all `σ ≠ 0`. -/
theorem integrable_doublePeak2DBoltzmann {σ : ℝ} (hσ : σ ≠ 0) :
    Integrable (doublePeak2DBoltzmann σ) volume := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hdom : Integrable (fun x : Fin 2 → ℝ ↦
      Real.exp (32 / σ ^ 2) *
        (Real.exp (-(1 / σ ^ 2) * (x 0) ^ 2) * Real.exp (-(1 / σ ^ 2) * (x 1) ^ 2)))
      volume :=
    (integrable_2d_prod_of_1d
      (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / σ ^ 2))
      (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / σ ^ 2))).const_mul _
  refine hdom.mono' (by change AEStronglyMeasurable (fun x : Fin 2 → ℝ ↦
      Real.exp (-2 * (((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2) *
        ((x 0 + 1) ^ 2 + (x 1 + 1) ^ 2)) / σ ^ 2)) volume; fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  rw [doublePeak2DBoltzmann_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add,
    ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hr2 : (x 0) ^ 2 + (x 1) ^ 2 ≤ 32 + 2 * doublePeak2DPotential x := by
    have hV : doublePeak2DPotential x =
        ((x 0) ^ 2 + (x 1) ^ 2 + 2) ^ 2 - 4 * (x 0 + x 1) ^ 2 := by
      simp only [doublePeak2DPotential_apply]; ring
    have hxy : (x 0 + x 1) ^ 2 ≤ 2 * ((x 0) ^ 2 + (x 1) ^ 2) := by
      nlinarith [sq_nonneg (x 0 - x 1)]
    have hr_sq : 0 ≤ ((x 0) ^ 2 + (x 1) ^ 2 - 3) ^ 2 := sq_nonneg _
    nlinarith [hV]
  have hpoly : -2 * doublePeak2DPotential x ≤ 32 - ((x 0) ^ 2 + (x 1) ^ 2) := by linarith
  have hdiv : (-2 * doublePeak2DPotential x) / σ ^ 2 ≤
      (32 - ((x 0) ^ 2 + (x 1) ^ 2)) / σ ^ 2 :=
    div_le_div_of_nonneg_right hpoly hσ2.le
  refine hdiv.trans_eq ?_
  ring

/-- Positivity of the normalizing partition integral `0 < ∫ x, doublePeak2DBoltzmann σ x` for
`σ ≠ 0`. -/
theorem integral_doublePeak2DBoltzmann_pos {σ : ℝ} (hσ : σ ≠ 0) :
    0 < ∫ x : Fin 2 → ℝ, doublePeak2DBoltzmann σ x := by
  refine integral_pos_of_integrable_nonneg_ne_zero ?_ (integrable_doublePeak2DBoltzmann hσ)
    (fun _ ↦ (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'
  change Continuous fun x : Fin 2 → ℝ ↦
    Real.exp (-2 * (((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2) *
      ((x 0 + 1) ^ 2 + (x 1 + 1) ^ 2)) / σ ^ 2)
  fun_prop

/-- Exact classical steady-state solution `IsSteadyFPEStrongSolution` for any scaled
2D double-peak Boltzmann density `C * doublePeak2DBoltzmann σ` (`a = σ² • I`). -/
theorem isSteadyFPEStrongSolution_doublePeak2DBoltzmann {σ : ℝ} (hσ : σ ≠ 0) (C : ℝ) :
    IsSteadyFPEStrongSolution doublePeak2DDrift
      (fun _ ↦ σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun x ↦ C * doublePeak2DBoltzmann σ x) := by
  have hV : ContDiff ℝ 3 doublePeak2DPotential := by
    change ContDiff ℝ 3 fun y : Fin 2 → ℝ ↦
      ((y 0 - 1) ^ 2 + (y 1 - 1) ^ 2) * ((y 0 + 1) ^ 2 + (y 1 + 1) ^ 2)
    fun_prop
  have hdrift_eq : doublePeak2DDrift = fun y i ↦ -coordPartial i doublePeak2DPotential y + 0 :=
    funext fun y ↦ funext fun i ↦ by rw [doublePeak2DDrift_eq_neg_coordPartial, add_zero]
  rw [hdrift_eq]
  exact isSteadyFPEStrongSolution_boltzmann_2d hV (fun _ ↦ differentiable_const 0)
    (fun _ ↦ by simp) (fun _ ↦ by simp) hσ C

/-- Normalized 2D double-peak Boltzmann probability density
`Z(σ)⁻¹ exp(-2 V(x) / σ²)` where `Z(σ) = ∫ y, exp(-2 V(y) / σ²)`. -/
noncomputable def doublePeak2DDensity (σ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (∫ y : Fin 2 → ℝ, doublePeak2DBoltzmann σ y)⁻¹ * doublePeak2DBoltzmann σ x

lemma doublePeak2DDensity_def (σ : ℝ) :
    doublePeak2DDensity σ = fun x ↦
      (∫ y : Fin 2 → ℝ, doublePeak2DBoltzmann σ y)⁻¹ * doublePeak2DBoltzmann σ x := rfl

@[simp, grind =]
lemma doublePeak2DDensity_apply (σ : ℝ) (x : Fin 2 → ℝ) :
    doublePeak2DDensity σ x =
      (∫ y : Fin 2 → ℝ, doublePeak2DBoltzmann σ y)⁻¹ * doublePeak2DBoltzmann σ x := rfl

/-- For `σ ≠ 0`, `doublePeak2DDensity σ` is a classical probability density. -/
theorem isProbabilityDensity_doublePeak2DDensity {σ : ℝ} (hσ : σ ≠ 0) :
    IsProbabilityDensity (doublePeak2DDensity σ) := by
  have hZ : 0 < ∫ y : Fin 2 → ℝ, doublePeak2DBoltzmann σ y := integral_doublePeak2DBoltzmann_pos hσ
  refine ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le, ?_⟩
  rw [doublePeak2DDensity_def, integral_const_mul, inv_mul_cancel₀ hZ.ne']

/-- For `σ ≠ 0`, `doublePeak2DDensity σ` satisfies `IsSteadyFPEStrongSolution` (`a = σ² • I`). -/
theorem isSteadyFPEStrongSolution_doublePeak2DDensity {σ : ℝ} (hσ : σ ≠ 0) :
    IsSteadyFPEStrongSolution doublePeak2DDrift
      (fun _ ↦ σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (doublePeak2DDensity σ) :=
  isSteadyFPEStrongSolution_doublePeak2DBoltzmann hσ _

/-- Direct counterexample on `doublePeak2DBoltzmann` at the minimum `(1, 1)`: using
`a = (σ² / 2) • I` fails to satisfy `ℒ† ρ(1, 1) = 0` for any `σ ≠ 0`. -/
theorem doublePeak2D_halfDiff_counterexample {σ : ℝ} (hσ : σ ≠ 0) :
    let x : Fin 2 → ℝ := fun _ ↦ 1
    fpeStrongOp doublePeak2DDrift
      (fun _ ↦ (σ ^ 2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (doublePeak2DBoltzmann σ) x ≠ 0 := by
  intro x
  have hsol := (isSteadyFPEStrongSolution_doublePeak2DBoltzmann hσ 1).2.2.2 x
  have hsol' : fpeStrongOp doublePeak2DDrift
      (fun _ ↦ σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (doublePeak2DBoltzmann σ) x = 0 := by
    simpa only [one_mul] using hsol
  refine boltzmann_2d_halfDiff_nonzero hsol' ?_
  have hV : doublePeak2DPotential x = 0 := by simp [doublePeak2DPotential_apply, x]
  have hboltz1 : doublePeak2DBoltzmann σ x = 1 := by
    rw [doublePeak2DBoltzmann_apply, hV, mul_zero, zero_div, Real.exp_zero]
  have hd_val : ∀ i : Fin 2, coordPartial i (fun y ↦ doublePeak2DDrift y i *
      doublePeak2DBoltzmann σ y) x = -16 := fun i ↦ by
    have hd1 : DifferentiableAt ℝ (fun y ↦ doublePeak2DDrift y i) x := by
      fin_cases i
      · simp only [doublePeak2DDrift_def]; fun_prop
      · simp only [doublePeak2DDrift_def]; fun_prop
    have hd2 : DifferentiableAt ℝ (doublePeak2DBoltzmann σ) x := by
      change DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ Real.exp (-2 * (((y 0 - 1) ^ 2 +
        (y 1 - 1) ^ 2) * ((y 0 + 1) ^ 2 + (y 1 + 1) ^ 2)) / σ ^ 2)) x
      fun_prop
    rw [coordPartial_mul i hd1 hd2, hboltz1]
    have hcp_b : doublePeak2DDrift x i = 0 := by
      fin_cases i <;> simp [doublePeak2DDrift_zero, doublePeak2DDrift_one, x]
    have hcp_db : coordPartial i (fun y ↦ doublePeak2DDrift y i) x = -16 := by
      have hp : HasDerivAt (fun t : ℝ ↦ -4 * t ^ 3 + -4 * t + 8) (-16) 1 :=
        ((((hasDerivAt_pow 3 (1 : ℝ)).const_mul (-4)).add
          ((hasDerivAt_id (1 : ℝ)).const_mul (-4))).add_const 8).congr_deriv (by norm_num)
      fin_cases i
      · change coordPartial 0 (fun y ↦ doublePeak2DDrift y 0) x = -16
        rw [coordPartial_eq_deriv_update]
        have hf : (fun t : ℝ ↦ doublePeak2DDrift (Function.update x 0 t) 0) =
            fun t ↦ -4 * t ^ 3 + -4 * t + 8 := by
          ext t
          simp only [doublePeak2DDrift_zero, Function.update_self,
            Function.update_of_ne Fin.zero_ne_one.symm, x]
          ring
        rw [hf]
        exact hp.deriv
      · change coordPartial 1 (fun y ↦ doublePeak2DDrift y 1) x = -16
        rw [coordPartial_eq_deriv_update]
        have hf : (fun t : ℝ ↦ doublePeak2DDrift (Function.update x 1 t) 1) =
            fun t ↦ -4 * t ^ 3 + -4 * t + 8 := by
          ext t
          simp only [doublePeak2DDrift_one, Function.update_self,
            Function.update_of_ne Fin.zero_ne_one, x]
          ring
        rw [hf]
        exact hp.deriv
    rw [hcp_b, hcp_db]
    ring
  rw [Fin.sum_univ_two, hd_val 0, hd_val 1]
  norm_num

end DoublePeak2D

/-! ### Section 3.4: 2D Ring Distribution with Rotational Drift -/

section Ring2D

/-- 2D ring potential `V(x₁, x₂) = (1/4)(x₁² + x₂² - r₀²)²`. -/
noncomputable def ring2DPotential (r₀ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 - r₀ ^ 2) ^ 2

lemma ring2DPotential_def (r₀ : ℝ) :
    ring2DPotential r₀ = fun x : Fin 2 → ℝ ↦ (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 - r₀ ^ 2) ^ 2 := rfl

@[simp, grind =]
lemma ring2DPotential_apply (r₀ : ℝ) (x : Fin 2 → ℝ) :
    ring2DPotential r₀ x = (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 - r₀ ^ 2) ^ 2 := rfl

/-- Every point `x` on the circle `x₀² + x₁² = r₀²` is a global minimum of `ring2DPotential r₀`. -/
theorem isMinOn_ring2DPotential_of_norm_sq_eq {r₀ : ℝ} {x : Fin 2 → ℝ}
    (hx : x 0 ^ 2 + x 1 ^ 2 = r₀ ^ 2) :
    IsMinOn (ring2DPotential r₀) Set.univ x := by
  intro y _
  change ring2DPotential r₀ x ≤ ring2DPotential r₀ y
  rw [ring2DPotential_apply, ring2DPotential_apply, hx, sub_self, zero_pow two_ne_zero, mul_zero]
  positivity

/-- Radial gradient drift `b_radial(x) = -∇ V(x)` for the ring potential. -/
def ring2DRadialDrift (r₀ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => -(x 0 ^ 2 + x 1 ^ 2 - r₀ ^ 2) * x 0
  | 1 => -(x 0 ^ 2 + x 1 ^ 2 - r₀ ^ 2) * x 1

lemma ring2DRadialDrift_def (r₀ : ℝ) :
    ring2DRadialDrift r₀ = fun x : Fin 2 → ℝ ↦ fun i : Fin 2 ↦ match i with
      | 0 => -(x 0 ^ 2 + x 1 ^ 2 - r₀ ^ 2) * x 0
      | 1 => -(x 0 ^ 2 + x 1 ^ 2 - r₀ ^ 2) * x 1 := by
  ext x i; fin_cases i <;> rfl

@[simp, grind =]
lemma ring2DRadialDrift_zero (r₀ : ℝ) (x : Fin 2 → ℝ) :
    ring2DRadialDrift r₀ x 0 = -(x 0 ^ 2 + x 1 ^ 2 - r₀ ^ 2) * x 0 := rfl

@[simp, grind =]
lemma ring2DRadialDrift_one (r₀ : ℝ) (x : Fin 2 → ℝ) :
    ring2DRadialDrift r₀ x 1 = -(x 0 ^ 2 + x 1 ^ 2 - r₀ ^ 2) * x 1 := rfl

/-- Exact negative-gradient identity `ring2DRadialDrift r₀ x i = -∂_i (ring2DPotential r₀) x`. -/
theorem ring2DRadialDrift_eq_neg_coordPartial (r₀ : ℝ) (i : Fin 2) (x : Fin 2 → ℝ) :
    ring2DRadialDrift r₀ x i = -coordPartial i (ring2DPotential r₀) x := by
  fin_cases i
  · change ring2DRadialDrift r₀ x 0 = -coordPartial 0 (ring2DPotential r₀) x
    rw [coordPartial_eq_deriv_update]
    have hfun : (fun t : ℝ ↦ ring2DPotential r₀ (Function.update x 0 t)) =
        fun t ↦ (1 / 4 : ℝ) * (t ^ 2 + x 1 ^ 2 - r₀ ^ 2) ^ 2 := by
      ext t; simp [ring2DPotential_apply]
    rw [hfun]
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + x 1 ^ 2 - r₀ ^ 2) (2 * x 0) (x 0) :=
      (((hasDerivAt_pow 2 (x 0)).add_const _).sub_const _).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * (t ^ 2 + x 1 ^ 2 - r₀ ^ 2) ^ 2)
        ((x 0 ^ 2 + x 1 ^ 2 - r₀ ^ 2) * x 0) (x 0) :=
      ((hd1.pow 2).const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
    rw [hd2.deriv, ring2DRadialDrift_zero]
    ring
  · change ring2DRadialDrift r₀ x 1 = -coordPartial 1 (ring2DPotential r₀) x
    rw [coordPartial_eq_deriv_update]
    have hfun : (fun t : ℝ ↦ ring2DPotential r₀ (Function.update x 1 t)) =
        fun t ↦ (1 / 4 : ℝ) * (x 0 ^ 2 + t ^ 2 - r₀ ^ 2) ^ 2 := by
      ext t; simp [ring2DPotential_apply]
    rw [hfun]
    have hd1 : HasDerivAt (fun t : ℝ ↦ x 0 ^ 2 + t ^ 2 - r₀ ^ 2) (2 * x 1) (x 1) :=
      (((hasDerivAt_pow 2 (x 1)).const_add _).sub_const _).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * (x 0 ^ 2 + t ^ 2 - r₀ ^ 2) ^ 2)
        ((x 0 ^ 2 + x 1 ^ 2 - r₀ ^ 2) * x 1) (x 1) :=
      ((hd1.pow 2).const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
    rw [hd2.deriv, ring2DRadialDrift_one]
    ring

/-- Counterexample witnessing the factor-of-2 discrepancy in `-∇ V` for the ring potential:
at `(1, 0)` with `r₀ = 2`, `-∂₀ V = 3 ≠ 6 = -2 (r² - r₀²) x₀`. -/
theorem ring2D_gradient_factor_counterexample :
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    (-coordPartial 0 (ring2DPotential 2) x) ≠ -2 * (x 0 ^ 2 + x 1 ^ 2 - 2 ^ 2) * x 0 := by
  intro x
  rw [← ring2DRadialDrift_eq_neg_coordPartial 2 0 x, ring2DRadialDrift_zero]
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 0 := rfl
  rw [hx0, hx1]
  norm_num

/-- Tangential rotational drift `b_tangent(x₁, x₂) = ω(-x₂, x₁)^T`. -/
def ring2DTangentDrift (ω : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => -ω * x 1
  | 1 => ω * x 0

lemma ring2DTangentDrift_def (ω : ℝ) :
    ring2DTangentDrift ω = fun x : Fin 2 → ℝ ↦ fun i : Fin 2 ↦ match i with
      | 0 => -ω * x 1
      | 1 => ω * x 0 := by
  ext x i; fin_cases i <;> rfl

@[simp, grind =]
lemma ring2DTangentDrift_zero (ω : ℝ) (x : Fin 2 → ℝ) :
    ring2DTangentDrift ω x 0 = -ω * x 1 := rfl

@[simp, grind =]
lemma ring2DTangentDrift_one (ω : ℝ) (x : Fin 2 → ℝ) :
    ring2DTangentDrift ω x 1 = ω * x 0 := rfl

/-- Divergence-free property of the rotational drift: `∇ · b_tangent = 0`. -/
theorem div_ring2DTangentDrift_eq_zero (ω : ℝ) (x : Fin 2 → ℝ) :
    ∑ i : Fin 2, coordPartial i (fun y ↦ ring2DTangentDrift ω y i) x = 0 := by
  rw [Fin.sum_univ_two, coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
  have h0 : (fun t : ℝ ↦ ring2DTangentDrift ω (Function.update x 0 t) 0) = fun _ ↦ -ω * x 1 := by
    ext t; simp [ring2DTangentDrift_zero]
  have h1 : (fun t : ℝ ↦ ring2DTangentDrift ω (Function.update x 1 t) 1) = fun _ ↦ ω * x 0 := by
    ext t; simp [ring2DTangentDrift_one]
  rw [h0, h1, deriv_const, deriv_const, add_zero]

/-- Orthogonality of `b_tangent` to `∇ V` for the radially symmetric ring potential:
`b_tangent(x) · ∇ V(x) = 0`. -/
theorem ring2DTangentDrift_dot_grad_eq_zero (r₀ ω : ℝ) (x : Fin 2 → ℝ) :
    dotProduct (ring2DTangentDrift ω x) (fun i ↦ coordPartial i (ring2DPotential r₀) x) = 0 := by
  simp only [dotProduct, Fin.sum_univ_two]
  have h0 : coordPartial 0 (ring2DPotential r₀) x = -ring2DRadialDrift r₀ x 0 := by
    rw [ring2DRadialDrift_eq_neg_coordPartial, neg_neg]
  have h1 : coordPartial 1 (ring2DPotential r₀) x = -ring2DRadialDrift r₀ x 1 := by
    rw [ring2DRadialDrift_eq_neg_coordPartial, neg_neg]
  rw [h0, h1, ring2DTangentDrift_zero, ring2DTangentDrift_one, ring2DRadialDrift_zero,
    ring2DRadialDrift_one]
  ring

/-- Unnormalized 2D ring Boltzmann density `exp(-2 V(x) / σ²)`. -/
noncomputable def ring2DBoltzmann (r₀ σ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  Real.exp (-2 * ring2DPotential r₀ x / σ ^ 2)

lemma ring2DBoltzmann_def (r₀ σ : ℝ) :
    ring2DBoltzmann r₀ σ = fun x ↦ Real.exp (-2 * ring2DPotential r₀ x / σ ^ 2) := rfl

@[simp, grind =]
lemma ring2DBoltzmann_apply (r₀ σ : ℝ) (x : Fin 2 → ℝ) :
    ring2DBoltzmann r₀ σ x = Real.exp (-2 * ring2DPotential r₀ x / σ ^ 2) := rfl

/-- Explicit radial-ring exponential form `exp(-(r² - r₀²)² / (2 σ²))` of `ring2DBoltzmann`. -/
theorem ring2DBoltzmann_eq_exp_ring (r₀ σ : ℝ) (x : Fin 2 → ℝ) :
    ring2DBoltzmann r₀ σ x = Real.exp (-((x 0 ^ 2 + x 1 ^ 2 - r₀ ^ 2) ^ 2) / (2 * σ ^ 2)) := by
  rw [ring2DBoltzmann_apply, ring2DPotential_apply]
  congr 1
  ring

/-- Exact rotational symmetry of `ring2DBoltzmann`: any two points on the same circle
`x₀² + x₁² = y₀² + y₁²` have identical Boltzmann density. -/
theorem ring2DBoltzmann_eq_of_sum_sq_eq (r₀ σ : ℝ) {x y : Fin 2 → ℝ}
    (hr : x 0 ^ 2 + x 1 ^ 2 = y 0 ^ 2 + y 1 ^ 2) :
    ring2DBoltzmann r₀ σ x = ring2DBoltzmann r₀ σ y := by
  rw [ring2DBoltzmann_eq_exp_ring, ring2DBoltzmann_eq_exp_ring, hr]

/-- Finite normalizability of the 2D ring Boltzmann density for all `r₀ : ℝ` and `σ ≠ 0`. -/
theorem integrable_ring2DBoltzmann (r₀ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    Integrable (ring2DBoltzmann r₀ σ) volume := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  let B : ℝ := (r₀ ^ 2 + 1) ^ 2 / 2 + 1
  have hdom : Integrable (fun x : Fin 2 → ℝ ↦
      Real.exp (B / σ ^ 2) *
        (Real.exp (-(1 / σ ^ 2) * (x 0) ^ 2) * Real.exp (-(1 / σ ^ 2) * (x 1) ^ 2)))
      volume :=
    (integrable_2d_prod_of_1d
      (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / σ ^ 2))
      (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / σ ^ 2))).const_mul _
  refine hdom.mono' (by change AEStronglyMeasurable (fun x : Fin 2 → ℝ ↦
      Real.exp (-2 * ((1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 - r₀ ^ 2) ^ 2) / σ ^ 2)) volume; fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  rw [ring2DBoltzmann_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add,
    ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hr2 : (x 0) ^ 2 + (x 1) ^ 2 ≤ B + 2 * ring2DPotential r₀ x := by
    have hV : 2 * ring2DPotential r₀ x = (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 - r₀ ^ 2) ^ 2 := by
      simp only [ring2DPotential_apply]; ring
    have hsq : 0 ≤ (x 0 ^ 2 + x 1 ^ 2 - (r₀ ^ 2 + 1)) ^ 2 := sq_nonneg _
    rw [hV]
    dsimp only [B]
    nlinarith
  have hpoly : -2 * ring2DPotential r₀ x ≤ B - ((x 0) ^ 2 + (x 1) ^ 2) := by linarith
  have hdiv : (-2 * ring2DPotential r₀ x) / σ ^ 2 ≤
      (B - ((x 0) ^ 2 + (x 1) ^ 2)) / σ ^ 2 :=
    div_le_div_of_nonneg_right hpoly hσ2.le
  refine hdiv.trans_eq ?_
  ring

/-- Positivity of the normalizing partition integral `0 < ∫ x, ring2DBoltzmann r₀ σ x` for
`σ ≠ 0`. -/
theorem integral_ring2DBoltzmann_pos (r₀ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    0 < ∫ x : Fin 2 → ℝ, ring2DBoltzmann r₀ σ x := by
  refine integral_pos_of_integrable_nonneg_ne_zero ?_ (integrable_ring2DBoltzmann r₀ hσ)
    (fun _ ↦ (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'
  change Continuous fun x : Fin 2 → ℝ ↦
    Real.exp (-2 * ((1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 - r₀ ^ 2) ^ 2) / σ ^ 2)
  fun_prop

/-- Exact classical steady-state solution `IsSteadyFPEStrongSolution` for any scaled
2D ring Boltzmann density `C * ring2DBoltzmann r₀ σ` (`a = σ² • I`), independent of the rotational
angular velocity `ω`. -/
theorem isSteadyFPEStrongSolution_ring2DBoltzmann (r₀ ω : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (C : ℝ) :
    IsSteadyFPEStrongSolution
      (fun y i ↦ ring2DRadialDrift r₀ y i + ring2DTangentDrift ω y i)
      (fun _ ↦ σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun x ↦ C * ring2DBoltzmann r₀ σ x) := by
  have hV : ContDiff ℝ 3 (ring2DPotential r₀) := by
    change ContDiff ℝ 3 fun y : Fin 2 → ℝ ↦ (1 / 4 : ℝ) * (y 0 ^ 2 + y 1 ^ 2 - r₀ ^ 2) ^ 2
    fun_prop
  have hdrift_eq : (fun y i ↦ ring2DRadialDrift r₀ y i + ring2DTangentDrift ω y i) =
      fun y i ↦ -coordPartial i (ring2DPotential r₀) y + ring2DTangentDrift ω y i :=
    funext fun y ↦ funext fun i ↦ by rw [ring2DRadialDrift_eq_neg_coordPartial]
  have hb_diff : ∀ i : Fin 2, Differentiable ℝ (fun y ↦ ring2DTangentDrift ω y i) := fun i ↦ by
    fin_cases i
    · change Differentiable ℝ (fun y : Fin 2 → ℝ ↦ -ω * y 1); fun_prop
    · change Differentiable ℝ (fun y : Fin 2 → ℝ ↦ ω * y 0); fun_prop
  have hb_orth : ∀ y : Fin 2 → ℝ,
      ∑ i : Fin 2, ring2DTangentDrift ω y i * coordPartial i (ring2DPotential r₀) y = 0 :=
    fun y ↦ ring2DTangentDrift_dot_grad_eq_zero r₀ ω y
  rw [hdrift_eq]
  exact isSteadyFPEStrongSolution_boltzmann_2d hV hb_diff
    (div_ring2DTangentDrift_eq_zero ω) hb_orth hσ C

/-- Normalized 2D ring Boltzmann probability density
`Z(r₀, σ)⁻¹ exp(-2 V(x) / σ²)` where `Z(r₀, σ) = ∫ y, exp(-2 V(y) / σ²)`. -/
noncomputable def ring2DDensity (r₀ σ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (∫ y : Fin 2 → ℝ, ring2DBoltzmann r₀ σ y)⁻¹ * ring2DBoltzmann r₀ σ x

lemma ring2DDensity_def (r₀ σ : ℝ) :
    ring2DDensity r₀ σ = fun x ↦
      (∫ y : Fin 2 → ℝ, ring2DBoltzmann r₀ σ y)⁻¹ * ring2DBoltzmann r₀ σ x := rfl

@[simp, grind =]
lemma ring2DDensity_apply (r₀ σ : ℝ) (x : Fin 2 → ℝ) :
    ring2DDensity r₀ σ x =
      (∫ y : Fin 2 → ℝ, ring2DBoltzmann r₀ σ y)⁻¹ * ring2DBoltzmann r₀ σ x := rfl

/-- For `σ ≠ 0`, `ring2DDensity r₀ σ` is a classical probability density. -/
theorem isProbabilityDensity_ring2DDensity (r₀ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    IsProbabilityDensity (ring2DDensity r₀ σ) := by
  have hZ : 0 < ∫ y : Fin 2 → ℝ, ring2DBoltzmann r₀ σ y := integral_ring2DBoltzmann_pos r₀ hσ
  refine ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le, ?_⟩
  rw [ring2DDensity_def, integral_const_mul, inv_mul_cancel₀ hZ.ne']

/-- For `σ ≠ 0`, `ring2DDensity r₀ σ` satisfies `IsSteadyFPEStrongSolution` with rotational drift
`ring2DRadialDrift r₀ + ring2DTangentDrift ω` and `a = σ² • I`. -/
theorem isSteadyFPEStrongSolution_ring2DDensity (r₀ ω : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    IsSteadyFPEStrongSolution
      (fun y i ↦ ring2DRadialDrift r₀ y i + ring2DTangentDrift ω y i)
      (fun _ ↦ σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (ring2DDensity r₀ σ) :=
  isSteadyFPEStrongSolution_ring2DBoltzmann r₀ ω hσ _

/-- Direct counterexample on `ring2DBoltzmann` at `(r₀, 0)` with `r₀ ≠ 0`: using
`a = (σ² / 2) • I` fails to satisfy `ℒ† ρ(r₀, 0) = 0` for any `σ ≠ 0`. -/
theorem ring2D_halfDiff_counterexample {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (ω : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then r₀ else 0
    fpeStrongOp (fun y i ↦ ring2DRadialDrift r₀ y i + ring2DTangentDrift ω y i)
      (fun _ ↦ (σ ^ 2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (ring2DBoltzmann r₀ σ) x ≠ 0 := by
  intro x
  have hsol := (isSteadyFPEStrongSolution_ring2DBoltzmann r₀ ω hσ 1).2.2.2 x
  have hsol' : fpeStrongOp (fun y i ↦ ring2DRadialDrift r₀ y i + ring2DTangentDrift ω y i)
      (fun _ ↦ σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (ring2DBoltzmann r₀ σ) x = 0 := by
    simpa only [one_mul] using hsol
  refine boltzmann_2d_halfDiff_nonzero hsol' ?_
  have hx0 : x 0 = r₀ := rfl
  have hx1 : x 1 = 0 := rfl
  have hV : ring2DPotential r₀ x = 0 := by simp [ring2DPotential_apply, hx0, hx1]
  have hboltz1 : ring2DBoltzmann r₀ σ x = 1 := by
    rw [ring2DBoltzmann_apply, hV, mul_zero, zero_div, Real.exp_zero]
  have hd_boltz : ∀ i : Fin 2, coordPartial i (ring2DBoltzmann r₀ σ) x = 0 := fun i ↦ by
    have hcp := coordPartial_boltzmann_2d (V := ring2DPotential r₀) (c := σ ^ 2) (C := 1) i x
    have hV0 : coordPartial i (ring2DPotential r₀) x = -ring2DRadialDrift r₀ x i := by
      rw [ring2DRadialDrift_eq_neg_coordPartial, neg_neg]
    have hrad0 : ring2DRadialDrift r₀ x i = 0 := by
      fin_cases i <;> simp [ring2DRadialDrift_zero, ring2DRadialDrift_one, hx0, hx1]
    have hd_upd :
        DifferentiableAt ℝ (fun t ↦ ring2DPotential r₀ (Function.update x i t)) (x i) := by
      have hcd : ContDiff ℝ 1 (ring2DPotential r₀) := by
        change ContDiff ℝ 1 fun y : Fin 2 → ℝ ↦ (1 / 4 : ℝ) * (y 0 ^ 2 + y 1 ^ 2 - r₀ ^ 2) ^ 2
        fun_prop
      exact ((hcd.differentiable one_ne_zero).comp (differentiable_update_coord x i)) (x i)
    have h1 : ring2DBoltzmann r₀ σ = fun y ↦ 1 * Real.exp (-2 * ring2DPotential r₀ y / σ ^ 2) :=
      funext fun _ ↦ (one_mul _).symm
    rw [h1, hcp hd_upd, hV0, hrad0]
    ring
  have hd_b0 : coordPartial 0 (fun y ↦ (ring2DRadialDrift r₀ y 0 + ring2DTangentDrift ω y 0) *
      ring2DBoltzmann r₀ σ y) x = -2 * r₀ ^ 2 := by
    have hd1 : DifferentiableAt ℝ
        (fun y ↦ ring2DRadialDrift r₀ y 0 + ring2DTangentDrift ω y 0) x := by
      simp only [ring2DRadialDrift_zero, ring2DTangentDrift_zero]; fun_prop
    have hd2 : DifferentiableAt ℝ (ring2DBoltzmann r₀ σ) x := by
      change DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦
        Real.exp (-2 * ((1 / 4 : ℝ) * (y 0 ^ 2 + y 1 ^ 2 - r₀ ^ 2) ^ 2) / σ ^ 2)) x
      fun_prop
    rw [coordPartial_mul 0 hd1 hd2, hboltz1, hd_boltz 0, mul_zero, add_zero, mul_one,
      coordPartial_eq_deriv_update]
    have hf : (fun t : ℝ ↦ ring2DRadialDrift r₀ (Function.update x 0 t) 0 +
        ring2DTangentDrift ω (Function.update x 0 t) 0) =
        fun t ↦ -(t ^ 2 - r₀ ^ 2) * t := by
      ext t; simp [ring2DRadialDrift_zero, ring2DTangentDrift_zero, hx1]
    have hp : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 - r₀ ^ 2) * t) (-2 * r₀ ^ 2) r₀ := by
      have hpoly : (fun t : ℝ ↦ -(t ^ 2 - r₀ ^ 2) * t) = fun t ↦ -t ^ 3 + r₀ ^ 2 * t :=
        funext fun t ↦ by ring
      rw [hpoly]
      exact (((hasDerivAt_pow 3 r₀).neg).add
        ((hasDerivAt_id r₀).const_mul (r₀ ^ 2))).congr_deriv (by ring)
    rw [hf, hx0, hp.deriv]
  have hd_b1 : coordPartial 1 (fun y ↦ (ring2DRadialDrift r₀ y 1 + ring2DTangentDrift ω y 1) *
      ring2DBoltzmann r₀ σ y) x = 0 := by
    have hd1 : DifferentiableAt ℝ
        (fun y ↦ ring2DRadialDrift r₀ y 1 + ring2DTangentDrift ω y 1) x := by
      simp only [ring2DRadialDrift_one, ring2DTangentDrift_one]; fun_prop
    have hd2 : DifferentiableAt ℝ (ring2DBoltzmann r₀ σ) x := by
      change DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦
        Real.exp (-2 * ((1 / 4 : ℝ) * (y 0 ^ 2 + y 1 ^ 2 - r₀ ^ 2) ^ 2) / σ ^ 2)) x
      fun_prop
    rw [coordPartial_mul 1 hd1 hd2, hboltz1, hd_boltz 1, mul_zero, add_zero, mul_one,
      coordPartial_eq_deriv_update]
    have hf : (fun t : ℝ ↦ ring2DRadialDrift r₀ (Function.update x 1 t) 1 +
        ring2DTangentDrift ω (Function.update x 1 t) 1) =
        fun t ↦ -(r₀ ^ 2 + t ^ 2 - r₀ ^ 2) * t + ω * r₀ := by
      ext t; simp [ring2DRadialDrift_one, ring2DTangentDrift_one, hx0]
    have hpoly : (fun t : ℝ ↦ -(r₀ ^ 2 + t ^ 2 - r₀ ^ 2) * t + ω * r₀) =
        fun t ↦ -t ^ 3 + ω * r₀ := funext fun t ↦ by ring
    have hp : HasDerivAt (fun t : ℝ ↦ -t ^ 3 + ω * r₀) 0 0 :=
      (((hasDerivAt_pow 3 (0 : ℝ)).neg).add_const (ω * r₀)).congr_deriv (by norm_num)
    rw [hf, hpoly, hx1, hp.deriv]
  rw [Fin.sum_univ_two, hd_b0, hd_b1, add_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hr₀)

/-- General 2D harmonic-potential counterexample illustrating `a = σ² • I` vs `a = (σ² / 2) • I`
at the origin. -/
theorem diffusionScaling_2d_counterexample :
    let V : (Fin 2 → ℝ) → ℝ := fun y ↦ (y 0 ^ 2 + y 1 ^ 2) / 2
    let b : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y i ↦ -y i
    let ρ : (Fin 2 → ℝ) → ℝ := fun y ↦ Real.exp (-2 * V y)
    fpeStrongOp b (fun _ ↦ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ρ 0 = 0 ∧
    fpeStrongOp b (fun _ ↦ (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ρ 0 ≠ 0 := by
  intro V b ρ
  have hV : ContDiff ℝ 3 V := by
    change ContDiff ℝ 3 fun y : Fin 2 → ℝ ↦ (y 0 ^ 2 + y 1 ^ 2) / 2
    fun_prop
  have hgrad : ∀ (y : Fin 2 → ℝ) (i : Fin 2), b y i = -coordPartial i V y + 0 := fun y i ↦ by
    fin_cases i
    · change b y 0 = -coordPartial 0 V y + 0
      rw [coordPartial_eq_deriv_update]
      have hf : (fun t : ℝ ↦ V (Function.update y 0 t)) = fun t ↦ (t ^ 2 + y 1 ^ 2) / 2 := by
        ext t; dsimp only [V]
        rw [Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm]
      rw [hf]
      have hd := (((hasDerivAt_pow 2 (y 0)).add_const (y 1 ^ 2)).div_const 2).congr_deriv (by ring)
      rw [hd.deriv]; dsimp only [b]; ring
    · change b y 1 = -coordPartial 1 V y + 0
      rw [coordPartial_eq_deriv_update]
      have hf : (fun t : ℝ ↦ V (Function.update y 1 t)) = fun t ↦ (y 0 ^ 2 + t ^ 2) / 2 := by
        ext t; dsimp only [V]
        rw [Function.update_self, Function.update_of_ne Fin.zero_ne_one]
      rw [hf]
      have hd := (((hasDerivAt_pow 2 (y 1)).const_add (y 0 ^ 2)).div_const 2).congr_deriv (by ring)
      rw [hd.deriv]; dsimp only [b]; ring
  have ha_eq : (fun _ : Fin 2 → ℝ ↦ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      fun _ ↦ (1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [one_pow]
  have ha_half_eq : (fun _ : Fin 2 → ℝ ↦ (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      fun _ ↦ ((1 : ℝ) ^ 2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [one_pow]
  have hsol_sq : fpeStrongOp b (fun _ ↦ (1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ρ 0 = 0 := by
    have hb_eq : b = fun y i ↦ -coordPartial i V y + 0 := funext fun y ↦ funext (hgrad y)
    have hρ_eq : ρ = fun y ↦ (1 : ℝ) * Real.exp (-2 * V y / (1 : ℝ) ^ 2) :=
      funext fun y ↦ by dsimp only [ρ]; rw [one_pow, div_one, one_mul]
    rw [hb_eq, hρ_eq]
    exact (isSteadyFPEStrongSolution_boltzmann_2d hV (fun _ ↦ differentiable_const 0)
      (fun _ ↦ by simp) (fun _ ↦ by simp) one_ne_zero 1).2.2.2 0
  have hsol1 : fpeStrongOp b (fun _ ↦ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ρ 0 = 0 := by
    rw [ha_eq]; exact hsol_sq
  refine ⟨hsol1, ?_⟩
  rw [ha_half_eq]
  refine boltzmann_2d_halfDiff_nonzero (σ := 1) hsol_sq ?_
  rw [Fin.sum_univ_two]
  have h1d : deriv ((fun t : ℝ ↦ -t) * fun t : ℝ ↦ Real.exp (-t ^ 2)) 0 = -1 := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2))
        (Real.exp (-(0 : ℝ) ^ 2) * -((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).neg).exp
    exact ((hd1.mul hd2).congr_deriv (by simp)).deriv
  have h0 : coordPartial 0 (fun y ↦ b y 0 * ρ y) 0 = -1 := by
    rw [coordPartial_eq_deriv_update]
    have hf : (fun t : ℝ ↦ b (Function.update (0 : Fin 2 → ℝ) 0 t) 0 *
          ρ (Function.update (0 : Fin 2 → ℝ) 0 t)) =
        ((fun t : ℝ ↦ -t) * fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
      ext t; dsimp only [b, ρ, V, Pi.mul_apply]
      rw [Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm, Pi.zero_apply]
      congr 1; congr 1; ring
    rw [hf, Pi.zero_apply, h1d]
  have h1 : coordPartial 1 (fun y ↦ b y 1 * ρ y) 0 = -1 := by
    rw [coordPartial_eq_deriv_update]
    have hf : (fun t : ℝ ↦ b (Function.update (0 : Fin 2 → ℝ) 1 t) 1 *
          ρ (Function.update (0 : Fin 2 → ℝ) 1 t)) =
        ((fun t : ℝ ↦ -t) * fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
      ext t; dsimp only [b, ρ, V, Pi.mul_apply]
      rw [Function.update_self, Function.update_of_ne Fin.zero_ne_one, Pi.zero_apply]
      congr 1; congr 1; ring
    rw [hf, Pi.zero_apply, h1d]
  rw [h0, h1]; norm_num

end Ring2D

end Papers.arxiv_2509_14575
