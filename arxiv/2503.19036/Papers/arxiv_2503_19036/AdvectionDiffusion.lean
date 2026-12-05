module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah A. Reeger, "Observations on Recurrent
   Loss in the Neural Network Model of a Partial Differential Equation: the Advection-Diffusion
   Equation", arXiv:2503.19036, https://arxiv.org/abs/2503.19036. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Advection-Diffusion PDE and Periodic Fourier Eigenmodes

This module formalizes the continuous periodic advection-diffusion operator, spatial Fourier
eigenmodes, modal evolution, exact Fourier series and partial-sum solutions, classical PDE
satisfaction, and asymptotic behavior from Jonah A. Reeger's paper *Observations on Recurrent Loss
in the Neural Network Model of a Partial Differential Equation: the Advection-Diffusion Equation*
(`arXiv:2503.19036`). Regularity-based initial Fourier coefficient decay and the 1-periodic smooth
bump initial condition are formalized in `InitialData`.

## Main declarations

* `advectionDiffusionOp`, `advectionDiffusionOpReal`, `advectionDiffusionOp_ofReal`:
  complex and real spatial advection-diffusion operators $\mathcal{L} = -c \partial_x +
  \nu \partial_x^2$ and complexification compatibility.
* `spatialFourierMode`, `periodic_spatialFourierMode`, `norm_spatialFourierMode`,
  `contDiff_spatialFourierMode`, `integral_spatialFourierMode_mul_conj`:
  $P$-periodic Fourier eigenmodes $\mathrm{e}^{i \frac{2\pi\omega}{P} x}$, smoothness, explicit
  spatial derivatives, identification with `fourier ω`, and $L^2([0, P])$ orthogonality.
* `advectionDiffusionEigenvalue`, `advectionDiffusionOp_spatialFourierMode`:
  exact eigenvalues $-i \frac{2\pi\omega}{P} c - (\frac{2\pi\omega}{P})^2 \nu$ and the
  eigenfunction identity $\mathcal{L} \mathrm{e}^{i \frac{2\pi\omega}{P} x} = \lambda_\omega
  \mathrm{e}^{i \frac{2\pi\omega}{P} x}$.
* `modalAmplitude`, `fourierSolutionSeries`, `fourierPartialSumSolution`:
  time-dependent modal amplitudes $b_\eta(t)$, infinite Fourier series solution, and symmetric
  truncated partial-sum solution.
* `hasDerivAt_fourierPartialSumSolution`, `hasDerivAt_fourierSolutionSeries`,
  `hasDerivWithinAt_fourierSolutionSeries_zero`, `hasDerivAt_fourierSolutionSeries_of_pos_nu`:
  exact PDE satisfaction for partial sums (for every truncation $M$) and for the infinite series
  (under second-moment summability when $\nu \ge 0$, or under mere coefficient summability for
  $t > 0$ when $\nu > 0$).
* `norm_fourierSolutionSeries_le`, `tendsto_modalAmplitude_zero`,
  `norm_fourierSolutionSeries_sub_zero_mode_le`, `tendstoUniformly_fourierSolutionSeries`,
  `tendstoUniformly_fourierPartialSumSolution`, `fourierSolutionSeries_zero_nu`:
  uniform boundedness for $\nu \ge 0$, exponential decay of nonzero modes and uniform
  convergence to the spatial mean $b_0(0)$ for $\nu > 0$, uniform convergence of partial sums, and
  pure-advection traveling-wave translation at $\nu = 0$.

All theorems in this module are proved under standard Lean axioms.

## Source correspondence

* `main.tex`, Section 2:
  * Continuous PDE and spatial operator $\mathcal{L}$ —
    `advectionDiffusionOp`, `advectionDiffusionOpReal`, `spatialFourierMode`,
    `advectionDiffusionEigenvalue`, `advectionDiffusionOp_spatialFourierMode`.
  * Modal ODE and series solution — `modalAmplitude`,
    `hasDerivAt_modalAmplitude`, `modalAmplitude_mul_spatialFourierMode`,
    `fourierSolutionSeries`, `hasDerivAt_fourierSolutionSeries`,
    `hasDerivAt_fourierSolutionSeries_of_pos_nu`, `fourierSolutionSeries_zero_nu`.
  * Asymptotic boundedness/decay for $\nu \ge 0$ and $\nu > 0$ — `norm_fourierSolutionSeries_le`,
    `tendsto_modalAmplitude_zero`, `norm_fourierSolutionSeries_sub_zero_mode_le`,
    `tendstoUniformly_fourierSolutionSeries`.
* `main.tex`, Section 8:
  * Partial-sum exact solution — `fourierPartialSumSolution`,
    `hasDerivAt_fourierPartialSumSolution`, `tendstoUniformly_fourierPartialSumSolution`.

## Formalization Notes

None for the statements formalized in this module.
-/

@[expose] public section

noncomputable section

open scoped Topology Interval ComplexConjugate
open Filter MeasureTheory Set

namespace Papers.arxiv_2503_19036

/-! ### 1. Advection-Diffusion Operator and Spatial Fourier Eigenmodes -/

/-- The complex-valued spatial advection-diffusion linear differential operator
`L u x = -c * ∂_x u x + ν * ∂_x^2 u x`. -/
def advectionDiffusionOp (c ν : ℂ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  -c * deriv u x + ν * deriv (deriv u) x

/-- Function-level definitional formula for `advectionDiffusionOp`. -/
theorem advectionDiffusionOp_def (c ν : ℂ) (u : ℝ → ℂ) :
    advectionDiffusionOp c ν u = fun x ↦ -c * deriv u x + ν * deriv (deriv u) x :=
  rfl

/-- Pointwise evaluation formula for `advectionDiffusionOp`. -/
@[simp, grind =]
theorem advectionDiffusionOp_apply (c ν : ℂ) (u : ℝ → ℂ) (x : ℝ) :
    advectionDiffusionOp c ν u x = -c * deriv u x + ν * deriv (deriv u) x :=
  rfl

/-- The real-valued spatial advection-diffusion linear differential operator
`L u x = -c * ∂_x u x + ν * ∂_x^2 u x`. -/
def advectionDiffusionOpReal (c ν : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -c * deriv u x + ν * deriv (deriv u) x

/-- Function-level definitional formula for `advectionDiffusionOpReal`. -/
theorem advectionDiffusionOpReal_def (c ν : ℝ) (u : ℝ → ℝ) :
    advectionDiffusionOpReal c ν u = fun x ↦ -c * deriv u x + ν * deriv (deriv u) x :=
  rfl

/-- Pointwise evaluation formula for `advectionDiffusionOpReal`. -/
@[simp, grind =]
theorem advectionDiffusionOpReal_apply (c ν : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    advectionDiffusionOpReal c ν u x = -c * deriv u x + ν * deriv (deriv u) x :=
  rfl

private lemma deriv_ofReal_comp (u : ℝ → ℝ) (x : ℝ) :
    deriv (fun y : ℝ ↦ (u y : ℂ)) x = ((deriv u x : ℝ) : ℂ) := by
  by_cases hu : DifferentiableAt ℝ u x
  · exact (HasDerivAt.ofReal_comp hu.hasDerivAt).deriv
  · have hnc : ¬ DifferentiableAt ℝ (fun y : ℝ ↦ (u y : ℂ)) x := fun hc ↦
      hu (Complex.reCLM.differentiableAt.comp x hc)
    rw [deriv_zero_of_not_differentiableAt hnc, deriv_zero_of_not_differentiableAt hu,
      Complex.ofReal_zero]

/-- Complexifying a real-valued function commutes unconditionally with `advectionDiffusionOp`. -/
theorem advectionDiffusionOp_ofReal (c ν : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    advectionDiffusionOp (c : ℂ) (ν : ℂ) (fun y : ℝ ↦ (u y : ℂ)) x =
      (advectionDiffusionOpReal c ν u x : ℂ) := by
  have h1 : deriv (fun y : ℝ ↦ (u y : ℂ)) = fun y : ℝ ↦ ((deriv u y : ℝ) : ℂ) :=
    funext (deriv_ofReal_comp u)
  simp only [advectionDiffusionOp_apply, advectionDiffusionOpReal_apply, h1, deriv_ofReal_comp]
  push_cast
  ring

/-- Scalar homogeneity of `advectionDiffusionOp` for twice-differentiable functions. -/
theorem advectionDiffusionOp_const_mul (c ν a : ℂ) {u : ℝ → ℂ} {x : ℝ}
    (hu : Differentiable ℝ u) (hu' : DifferentiableAt ℝ (deriv u) x) :
    advectionDiffusionOp c ν (fun y ↦ a * u y) x = a * advectionDiffusionOp c ν u x := by
  have hdu : (deriv fun y ↦ a * u y) = fun y ↦ a * deriv u y :=
    funext fun y ↦ deriv_const_mul a (hu y)
  simp only [advectionDiffusionOp_apply, hdu, deriv_const_mul a (hu x), deriv_const_mul a hu']
  ring

/-- Finite-sum linearity of `advectionDiffusionOp` for smooth summands. -/
theorem advectionDiffusionOp_finset_sum {ι : Type*} (s : Finset ι) (c ν : ℂ) (f : ι → ℝ → ℂ)
    (x : ℝ) (hf : ∀ i ∈ s, Differentiable ℝ (f i))
    (hf' : ∀ i ∈ s, DifferentiableAt ℝ (deriv (f i)) x) :
    advectionDiffusionOp c ν (fun y ↦ ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, advectionDiffusionOp c ν (f i) x := by
  have hsum_eq : (fun z ↦ ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := by ext z; simp
  have h1 : ∀ y, deriv (fun z ↦ ∑ i ∈ s, f i z) y = ∑ i ∈ s, deriv (f i) y := fun y ↦ by
    rw [hsum_eq]
    exact deriv_sum fun i hi ↦ hf i hi y
  have h1' : (deriv fun z ↦ ∑ i ∈ s, f i z) = fun y ↦ ∑ i ∈ s, deriv (f i) y := by ext y; exact h1 y
  have hsum_eq' : (fun y ↦ ∑ i ∈ s, deriv (f i) y) = ∑ i ∈ s, deriv (f i) := by ext y; simp
  rw [advectionDiffusionOp_apply, h1 x, h1', hsum_eq', deriv_sum hf']
  simp only [Finset.mul_sum, Finset.sum_add_distrib, advectionDiffusionOp_apply]

/-- The `P`-periodic complex spatial Fourier mode `x ↦ exp (I * (2 * π * ω / P) * x)`. -/
def spatialFourierMode (P : ℝ) (ω : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi * (ω : ℂ) / (P : ℂ)) * (x : ℂ))

/-- Function-level definitional formula for `spatialFourierMode`. -/
theorem spatialFourierMode_def (P : ℝ) (ω : ℤ) :
    spatialFourierMode P ω =
      fun x : ℝ ↦ Complex.exp (Complex.I * (2 * Real.pi * (ω : ℂ) / (P : ℂ)) * (x : ℂ)) :=
  rfl

/-- Pointwise evaluation formula for `spatialFourierMode`. -/
@[grind =]
theorem spatialFourierMode_apply (P : ℝ) (ω : ℤ) (x : ℝ) :
    spatialFourierMode P ω x =
      Complex.exp (Complex.I * (2 * Real.pi * (ω : ℂ) / (P : ℂ)) * (x : ℂ)) :=
  rfl

/-- The zeroth Fourier mode is identically `1`. -/
@[simp]
theorem spatialFourierMode_zero (P : ℝ) (x : ℝ) : spatialFourierMode P 0 x = 1 := by
  simp [spatialFourierMode]

/-- Every Fourier mode evaluates to `1` at `x = 0`. -/
@[simp]
theorem spatialFourierMode_at_zero (P : ℝ) (ω : ℤ) : spatialFourierMode P ω 0 = 1 := by
  simp [spatialFourierMode]

/-- Negating the frequency conjugates the spatial Fourier mode. -/
theorem spatialFourierMode_neg (P : ℝ) (ω : ℤ) (x : ℝ) :
    spatialFourierMode P (-ω) x = starRingEnd ℂ (spatialFourierMode P ω x) := by
  simp only [spatialFourierMode_apply, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_intCast, map_ofNat]
  push_cast
  ring

/-- Multiplying two spatial Fourier modes adds their integer frequencies. -/
theorem spatialFourierMode_add (P : ℝ) (ω₁ ω₂ : ℤ) (x : ℝ) :
    spatialFourierMode P (ω₁ + ω₂) x =
      spatialFourierMode P ω₁ x * spatialFourierMode P ω₂ x := by
  simp only [spatialFourierMode_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Identification of `spatialFourierMode` with Mathlib's `fourier` character on `AddCircle P`. -/
theorem spatialFourierMode_eq_fourier (P : ℝ) (ω : ℤ) (x : ℝ) :
    spatialFourierMode P ω x = fourier ω (x : AddCircle P) := by
  rw [fourier_coe_apply, spatialFourierMode_apply]
  congr 1
  ring

/-- Every `spatialFourierMode P ω` is `P`-periodic on `ℝ`. -/
theorem periodic_spatialFourierMode (P : ℝ) (ω : ℤ) :
    Function.Periodic (spatialFourierMode P ω) P := by
  intro x
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  · have hPc : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP
    simp only [spatialFourierMode_apply]
    rw [show Complex.I * (2 * Real.pi * (ω : ℂ) / (P : ℂ)) * ((x + P : ℝ) : ℂ) =
        Complex.I * (2 * Real.pi * (ω : ℂ) / (P : ℂ)) * (x : ℂ) +
          (ω : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every `spatialFourierMode` has unit modulus everywhere. -/
@[simp]
theorem norm_spatialFourierMode (P : ℝ) (ω : ℤ) (x : ℝ) :
    ‖spatialFourierMode P ω x‖ = 1 := by
  have hre : (Complex.I * (2 * Real.pi * (ω : ℂ) / (P : ℂ)) * (x : ℂ)).re = 0 := by
    have hreal : ((2 * Real.pi * (ω : ℝ) / P * x : ℝ) : ℂ) =
        (2 * Real.pi * (ω : ℂ) / (P : ℂ)) * (x : ℂ) := by
      push_cast; rfl
    rw [mul_assoc, ← hreal, Complex.I_mul, Complex.ofReal_im, Complex.ofReal_re]
    simp
  rw [spatialFourierMode_apply, Complex.norm_exp, hre, Real.exp_zero]

/-- Every `spatialFourierMode` is infinitely smooth (`C^∞`). -/
@[fun_prop]
theorem contDiff_spatialFourierMode (P : ℝ) (ω : ℤ) (n : ℕ∞) :
    ContDiff ℝ n (spatialFourierMode P ω) := by
  have hfun : spatialFourierMode P ω =
      fun x : ℝ ↦ Complex.exp ((Complex.I * (2 * Real.pi * (ω : ℂ) / (P : ℂ))) * (x : ℂ)) :=
    rfl
  rw [hfun]
  have h1 : ContDiff ℝ n (fun x : ℝ ↦
      (Complex.I * (2 * Real.pi * (ω : ℂ) / (P : ℂ))) * (x : ℂ)) :=
    (contDiff_const (𝕜 := ℝ) (E := ℝ) (F := ℂ)).mul
      (Complex.ofRealCLM.contDiff (n := n))
  exact (Complex.contDiff_exp (𝕜 := ℂ) (n := n)).restrict_scalars ℝ |>.comp h1

/-- First derivative of `spatialFourierMode`. -/
theorem hasDerivAt_spatialFourierMode (P : ℝ) (ω : ℤ) (x : ℝ) :
    HasDerivAt (spatialFourierMode P ω)
      (Complex.I * (2 * Real.pi * (ω : ℂ) / (P : ℂ)) * spatialFourierMode P ω x) x := by
  let a : ℂ := Complex.I * (2 * Real.pi * (ω : ℂ) / (P : ℂ))
  have hlin : HasDerivAt (fun y : ℝ ↦ a * (y : ℂ)) a x := by
    simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a
  have hs := (Complex.hasDerivAt_exp (a * (x : ℂ))).scomp x hlin
  change HasDerivAt (fun y : ℝ ↦ Complex.exp (a * (y : ℂ)))
    (a * Complex.exp (a * (x : ℂ))) x
  simpa only [Function.comp_def, smul_eq_mul] using hs

/-- Pointwise `deriv` formula for `spatialFourierMode`. -/
@[simp]
theorem deriv_spatialFourierMode (P : ℝ) (ω : ℤ) (x : ℝ) :
    deriv (spatialFourierMode P ω) x =
      Complex.I * (2 * Real.pi * (ω : ℂ) / (P : ℂ)) * spatialFourierMode P ω x :=
  (hasDerivAt_spatialFourierMode P ω x).deriv

/-- Second derivative of `spatialFourierMode`. -/
theorem hasDerivAt_deriv_spatialFourierMode (P : ℝ) (ω : ℤ) (x : ℝ) :
    HasDerivAt (deriv (spatialFourierMode P ω))
      (-((2 * Real.pi * (ω : ℂ) / (P : ℂ)) ^ 2) * spatialFourierMode P ω x) x := by
  have hfun : deriv (spatialFourierMode P ω) =
      fun y ↦ (Complex.I * (2 * Real.pi * (ω : ℂ) / (P : ℂ))) * spatialFourierMode P ω y :=
    funext (deriv_spatialFourierMode P ω)
  rw [hfun]
  have hd := (hasDerivAt_spatialFourierMode P ω x).const_mul
    (Complex.I * (2 * Real.pi * (ω : ℂ) / (P : ℂ)))
  convert hd using 1
  linear_combination -(2 * Real.pi * (ω : ℂ) / (P : ℂ)) ^ 2 *
    spatialFourierMode P ω x * Complex.I_sq

/-- Pointwise second `deriv` formula for `spatialFourierMode`. -/
@[simp]
theorem deriv_deriv_spatialFourierMode (P : ℝ) (ω : ℤ) (x : ℝ) :
    deriv (deriv (spatialFourierMode P ω)) x =
      -((2 * Real.pi * (ω : ℂ) / (P : ℂ)) ^ 2) * spatialFourierMode P ω x :=
  (hasDerivAt_deriv_spatialFourierMode P ω x).deriv

/-- $L^2([0, P])$ orthogonality of the spatial Fourier modes. -/
theorem integral_spatialFourierMode_mul_conj {P : ℝ} (hP : 0 < P) (η ξ : ℤ) :
    ∫ x in (0 : ℝ)..P, spatialFourierMode P η x * starRingEnd ℂ (spatialFourierMode P ξ x) =
      if η = ξ then (P : ℂ) else 0 := by
  have hprod : (fun x : ℝ ↦ spatialFourierMode P η x * starRingEnd ℂ (spatialFourierMode P ξ x)) =
      spatialFourierMode P (η - ξ) := by
    ext x
    rw [← spatialFourierMode_neg, sub_eq_add_neg, spatialFourierMode_add]
  rw [hprod]
  split_ifs with h
  · subst h
    simp only [sub_self]
    have hfun : spatialFourierMode P 0 = fun _ : ℝ ↦ (1 : ℂ) := by
      ext y; exact spatialFourierMode_zero P y
    rw [hfun, intervalIntegral.integral_const, Complex.real_smul, sub_zero, mul_one]
  · have hne : (η : ℂ) - (ξ : ℂ) ≠ 0 := by
      have hneZ : η - ξ ≠ 0 := sub_ne_zero.mpr h
      have : ((η - ξ : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hneZ
      simpa using this
    have hPc : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
    have hk : Complex.I * (2 * Real.pi * ((η - ξ : ℤ) : ℂ) / (P : ℂ)) ≠ 0 := by
      push_cast
      simp [hne, hPc, Real.pi_ne_zero]
    let F : ℝ → ℂ := fun x ↦
      (Complex.I * (2 * Real.pi * ((η - ξ : ℤ) : ℂ) / (P : ℂ)))⁻¹ *
        spatialFourierMode P (η - ξ) x
    have hF : ∀ x ∈ Set.uIcc 0 P, HasDerivAt F (spatialFourierMode P (η - ξ) x) x := fun x _ ↦ by
      have hd := (hasDerivAt_spatialFourierMode P (η - ξ) x).const_mul
        (Complex.I * (2 * Real.pi * ((η - ξ : ℤ) : ℂ) / (P : ℂ)))⁻¹
      simpa only [F, ← mul_assoc, inv_mul_cancel₀ hk, one_mul] using hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((contDiff_spatialFourierMode P (η - ξ) 0).continuous.intervalIntegrable 0 P)]
    have hper : spatialFourierMode P (η - ξ) P = spatialFourierMode P (η - ξ) 0 :=
      (periodic_spatialFourierMode P (η - ξ)).eq
    simp only [F, hper, sub_self]

/-- The eigenvalue of the advection-diffusion spatial operator `-c ∂_x + ν ∂_x^2` on the `ω`-th
`P`-periodic Fourier mode. -/
def advectionDiffusionEigenvalue (P c ν : ℝ) (ω : ℤ) : ℂ :=
  -Complex.I * (2 * Real.pi * (ω : ℂ) / (P : ℂ)) * (c : ℂ) -
    ((2 * Real.pi * (ω : ℂ) / (P : ℂ)) ^ 2) * (ν : ℂ)

/-- Function-level definitional formula for `advectionDiffusionEigenvalue`. -/
theorem advectionDiffusionEigenvalue_def (P c ν : ℝ) :
    advectionDiffusionEigenvalue P c ν = fun ω : ℤ ↦
      -Complex.I * (2 * Real.pi * (ω : ℂ) / (P : ℂ)) * (c : ℂ) -
        ((2 * Real.pi * (ω : ℂ) / (P : ℂ)) ^ 2) * (ν : ℂ) :=
  rfl

/-- Pointwise evaluation formula for `advectionDiffusionEigenvalue`. -/
@[grind =]
theorem advectionDiffusionEigenvalue_apply (P c ν : ℝ) (ω : ℤ) :
    advectionDiffusionEigenvalue P c ν ω =
      -Complex.I * (2 * Real.pi * (ω : ℂ) / (P : ℂ)) * (c : ℂ) -
        ((2 * Real.pi * (ω : ℂ) / (P : ℂ)) ^ 2) * (ν : ℂ) :=
  rfl

/-- Real part of `advectionDiffusionEigenvalue P c ν ω`. -/
@[simp]
theorem advectionDiffusionEigenvalue_re (P c ν : ℝ) (ω : ℤ) :
    (advectionDiffusionEigenvalue P c ν ω).re = -(2 * Real.pi * (ω : ℝ) / P) ^ 2 * ν := by
  have h1 : ((2 * Real.pi * (ω : ℝ) / P * c : ℝ) : ℂ) =
      (2 * Real.pi * (ω : ℂ) / (P : ℂ)) * (c : ℂ) := by push_cast; rfl
  have h2 : (((2 * Real.pi * (ω : ℝ) / P) ^ 2 * ν : ℝ) : ℂ) =
      ((2 * Real.pi * (ω : ℂ) / (P : ℂ)) ^ 2) * (ν : ℂ) := by push_cast; rfl
  rw [advectionDiffusionEigenvalue_apply]
  have hre1 : (-Complex.I * (2 * Real.pi * (ω : ℂ) / (P : ℂ)) * (c : ℂ)).re = 0 := by
    rw [neg_mul, neg_mul, mul_assoc, ← h1, Complex.neg_re, Complex.I_mul_re, Complex.ofReal_im]
    norm_num
  have hre2 : (((2 * Real.pi * (ω : ℂ) / (P : ℂ)) ^ 2) * (ν : ℂ)).re =
      (2 * Real.pi * (ω : ℝ) / P) ^ 2 * ν := by
    rw [← h2, Complex.ofReal_re]
  rw [Complex.sub_re, hre1, hre2, zero_sub, neg_mul]

/-- Imaginary part of `advectionDiffusionEigenvalue P c ν ω`. -/
@[simp]
theorem advectionDiffusionEigenvalue_im (P c ν : ℝ) (ω : ℤ) :
    (advectionDiffusionEigenvalue P c ν ω).im = -(2 * Real.pi * (ω : ℝ) / P) * c := by
  have h1 : ((2 * Real.pi * (ω : ℝ) / P * c : ℝ) : ℂ) =
      (2 * Real.pi * (ω : ℂ) / (P : ℂ)) * (c : ℂ) := by push_cast; rfl
  have h2 : (((2 * Real.pi * (ω : ℝ) / P) ^ 2 * ν : ℝ) : ℂ) =
      ((2 * Real.pi * (ω : ℂ) / (P : ℂ)) ^ 2) * (ν : ℂ) := by push_cast; rfl
  rw [advectionDiffusionEigenvalue_apply]
  have him1 : (-Complex.I * (2 * Real.pi * (ω : ℂ) / (P : ℂ)) * (c : ℂ)).im =
      -(2 * Real.pi * (ω : ℝ) / P) * c := by
    rw [neg_mul, neg_mul, mul_assoc, ← h1, Complex.neg_im, Complex.I_mul_im, Complex.ofReal_re,
      neg_mul]
  have him2 : (((2 * Real.pi * (ω : ℂ) / (P : ℂ)) ^ 2) * (ν : ℂ)).im = 0 := by
    rw [← h2, Complex.ofReal_im]
  rw [Complex.sub_im, him1, him2, sub_zero]

/-- The eigenvalue at frequency `0` vanishes identically. -/
@[simp]
theorem advectionDiffusionEigenvalue_zero (P c ν : ℝ) :
    advectionDiffusionEigenvalue P c ν 0 = 0 := by
  simp [advectionDiffusionEigenvalue]

/-- Negating the frequency conjugates `advectionDiffusionEigenvalue`. -/
theorem advectionDiffusionEigenvalue_neg (P c ν : ℝ) (ω : ℤ) :
    advectionDiffusionEigenvalue P c ν (-ω) =
      starRingEnd ℂ (advectionDiffusionEigenvalue P c ν ω) := by
  apply Complex.ext
  · simp only [advectionDiffusionEigenvalue_re, Complex.conj_re, Int.cast_neg]
    ring
  · simp only [advectionDiffusionEigenvalue_im, Complex.conj_im, Int.cast_neg]
    ring

/-- Nonnegative diffusivity yields eigenvalues with nonpositive real part. -/
theorem advectionDiffusionEigenvalue_re_nonpos {P c ν : ℝ} (hν : 0 ≤ ν) (ω : ℤ) :
    (advectionDiffusionEigenvalue P c ν ω).re ≤ 0 := by
  rw [advectionDiffusionEigenvalue_re]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hν

/-- Strictly positive diffusivity yields strictly negative real part on every nonzero mode. -/
theorem advectionDiffusionEigenvalue_re_neg {P c ν : ℝ} (hP : P ≠ 0) (hν : 0 < ν)
    {ω : ℤ} (hω : ω ≠ 0) :
    (advectionDiffusionEigenvalue P c ν ω).re < 0 := by
  rw [advectionDiffusionEigenvalue_re]
  have hωr : (ω : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hω
  have hsq : 0 < (2 * Real.pi * (ω : ℝ) / P) ^ 2 := by positivity
  nlinarith

/-- Every `spatialFourierMode P ω` is an exact eigenfunction of `advectionDiffusionOp c ν`. -/
theorem advectionDiffusionOp_spatialFourierMode (P c ν : ℝ) (ω : ℤ) (x : ℝ) :
    advectionDiffusionOp (c : ℂ) (ν : ℂ) (spatialFourierMode P ω) x =
      advectionDiffusionEigenvalue P c ν ω * spatialFourierMode P ω x := by
  simp only [advectionDiffusionOp_apply, deriv_spatialFourierMode,
    deriv_deriv_spatialFourierMode, advectionDiffusionEigenvalue_apply]
  ring

/-! ### 2. Time-Dependent Modal Amplitudes, Series Solutions, and Asymptotics -/

/-- Time-dependent modal amplitude `b_η(t) = b₀(η) * exp (λ_η * t)` solving the decoupled ODE
for mode `η`. -/
def modalAmplitude (P c ν : ℝ) (b₀ : ℤ → ℂ) (η : ℤ) (t : ℝ) : ℂ :=
  b₀ η * Complex.exp (advectionDiffusionEigenvalue P c ν η * (t : ℂ))

/-- Function-level definitional formula for `modalAmplitude`. -/
theorem modalAmplitude_def (P c ν : ℝ) (b₀ : ℤ → ℂ) (η : ℤ) :
    modalAmplitude P c ν b₀ η =
      fun t : ℝ ↦ b₀ η * Complex.exp (advectionDiffusionEigenvalue P c ν η * (t : ℂ)) :=
  rfl

/-- Pointwise evaluation formula for `modalAmplitude`. -/
@[grind =]
theorem modalAmplitude_apply (P c ν : ℝ) (b₀ : ℤ → ℂ) (η : ℤ) (t : ℝ) :
    modalAmplitude P c ν b₀ η t =
      b₀ η * Complex.exp (advectionDiffusionEigenvalue P c ν η * (t : ℂ)) :=
  rfl

/-- At `t = 0`, `modalAmplitude` equals the initial coefficient `b₀ η`. -/
@[simp]
theorem modalAmplitude_zero (P c ν : ℝ) (b₀ : ℤ → ℂ) (η : ℤ) :
    modalAmplitude P c ν b₀ η 0 = b₀ η := by
  simp [modalAmplitude]

/-- The `0`-th modal amplitude is constant in time. -/
@[simp]
theorem modalAmplitude_freq_zero (P c ν : ℝ) (b₀ : ℤ → ℂ) (t : ℝ) :
    modalAmplitude P c ν b₀ 0 t = b₀ 0 := by
  simp [modalAmplitude]

/-- Each modal amplitude solves the linear ODE `d/dt b_η(t) = λ_η b_η(t)`. -/
theorem hasDerivAt_modalAmplitude (P c ν : ℝ) (b₀ : ℤ → ℂ) (η : ℤ) (t : ℝ) :
    HasDerivAt (modalAmplitude P c ν b₀ η)
      (advectionDiffusionEigenvalue P c ν η * modalAmplitude P c ν b₀ η t) t := by
  let lam : ℂ := advectionDiffusionEigenvalue P c ν η
  have hlin : HasDerivAt (fun τ : ℝ ↦ lam * (τ : ℂ)) lam t := by
    simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul lam
  have hs := (Complex.hasDerivAt_exp (lam * (t : ℂ))).scomp t hlin
  change HasDerivAt (fun τ : ℝ ↦ b₀ η * Complex.exp (lam * (τ : ℂ)))
    (lam * (b₀ η * Complex.exp (lam * (t : ℂ)))) t
  have hcomp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (lam * (τ : ℂ)))
      (lam * Complex.exp (lam * (t : ℂ))) t := by
    simpa only [Function.comp_def, smul_eq_mul] using hs
  convert hcomp.const_mul (b₀ η) using 1
  ring

/-- Expanded-eigenvalue form of the modal amplitude ODE. -/
theorem hasDerivAt_modalAmplitude' (P c ν : ℝ) (b₀ : ℤ → ℂ) (η : ℤ) (t : ℝ) :
    HasDerivAt (modalAmplitude P c ν b₀ η)
      (-(Complex.I * (2 * Real.pi * (η : ℂ) / (P : ℂ)) * (c : ℂ) +
          ((2 * Real.pi * (η : ℂ) / (P : ℂ)) ^ 2) * (ν : ℂ)) *
        modalAmplitude P c ν b₀ η t) t := by
  convert hasDerivAt_modalAmplitude P c ν b₀ η t using 2
  rw [advectionDiffusionEigenvalue_apply]
  ring

/-- Exact modulus of the time-evolved modal amplitude. -/
theorem norm_modalAmplitude (P c ν : ℝ) (b₀ : ℤ → ℂ) (η : ℤ) (t : ℝ) :
    ‖modalAmplitude P c ν b₀ η t‖ =
      ‖b₀ η‖ * Real.exp (-((2 * Real.pi * (η : ℝ) / P) ^ 2 * ν * t)) := by
  rw [modalAmplitude_apply, norm_mul, Complex.norm_exp]
  congr 2
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    advectionDiffusionEigenvalue_re]
  ring

/-- For nonnegative diffusivity and time, each modal amplitude does not grow in modulus. -/
theorem norm_modalAmplitude_le {P c ν : ℝ} (hν : 0 ≤ ν) (b₀ : ℤ → ℂ) (η : ℤ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖modalAmplitude P c ν b₀ η t‖ ≤ ‖b₀ η‖ := by
  rw [norm_modalAmplitude]
  have harg : -((2 * Real.pi * (η : ℝ) / P) ^ 2 * ν * t) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg (mul_nonneg (sq_nonneg _) hν) ht)
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr harg)

/-- Translated-decaying wave form of each Fourier mode in the advection-diffusion solution. -/
theorem modalAmplitude_mul_spatialFourierMode (P c ν : ℝ) (b₀ : ℤ → ℂ) (η : ℤ) (x t : ℝ) :
    modalAmplitude P c ν b₀ η t * spatialFourierMode P η x =
      b₀ η * Complex.exp
        (Complex.I * (2 * Real.pi * (η : ℂ) / (P : ℂ)) * ((x : ℂ) - (c : ℂ) * (t : ℂ)) -
          (2 * Real.pi * (η : ℂ) / (P : ℂ)) ^ 2 * (ν : ℂ) * (t : ℂ)) := by
  rw [modalAmplitude_apply, spatialFourierMode_apply, mul_assoc, ← Complex.exp_add]
  congr 2
  rw [advectionDiffusionEigenvalue_apply]
  ring

/-- Full Fourier series solution of the periodic advection-diffusion initial value problem. -/
def fourierSolutionSeries (P c ν : ℝ) (b₀ : ℤ → ℂ) (x t : ℝ) : ℂ :=
  ∑' η : ℤ, modalAmplitude P c ν b₀ η t * spatialFourierMode P η x

/-- Function-level definitional formula for `fourierSolutionSeries`. -/
theorem fourierSolutionSeries_def (P c ν : ℝ) (b₀ : ℤ → ℂ) :
    fourierSolutionSeries P c ν b₀ =
      fun x t ↦ ∑' η : ℤ, modalAmplitude P c ν b₀ η t * spatialFourierMode P η x :=
  rfl

/-- Pointwise evaluation formula for `fourierSolutionSeries`. -/
@[simp, grind =]
theorem fourierSolutionSeries_apply (P c ν : ℝ) (b₀ : ℤ → ℂ) (x t : ℝ) :
    fourierSolutionSeries P c ν b₀ x t =
      ∑' η : ℤ, modalAmplitude P c ν b₀ η t * spatialFourierMode P η x :=
  rfl

/-- Truncated symmetric partial-sum solution of the periodic advection-diffusion equation. -/
def fourierPartialSumSolution (P c ν : ℝ) (M : ℕ) (b₀ : ℤ → ℂ) (x t : ℝ) : ℂ :=
  ∑ η ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), modalAmplitude P c ν b₀ η t * spatialFourierMode P η x

/-- Function-level definitional formula for `fourierPartialSumSolution`. -/
theorem fourierPartialSumSolution_def (P c ν : ℝ) (M : ℕ) (b₀ : ℤ → ℂ) :
    fourierPartialSumSolution P c ν M b₀ = fun x t ↦
      ∑ η ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        modalAmplitude P c ν b₀ η t * spatialFourierMode P η x :=
  rfl

/-- Pointwise evaluation formula for `fourierPartialSumSolution`. -/
@[simp, grind =]
theorem fourierPartialSumSolution_apply (P c ν : ℝ) (M : ℕ) (b₀ : ℤ → ℂ) (x t : ℝ) :
    fourierPartialSumSolution P c ν M b₀ x t =
      ∑ η ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        modalAmplitude P c ν b₀ η t * spatialFourierMode P η x :=
  rfl

/-- Spatial `P`-periodicity of `fourierSolutionSeries`. -/
theorem periodic_fourierSolutionSeries (P c ν : ℝ) (b₀ : ℤ → ℂ) (t : ℝ) :
    Function.Periodic (fun x ↦ fourierSolutionSeries P c ν b₀ x t) P := fun x ↦ by
  simp only [fourierSolutionSeries_apply]
  congr 1 with η
  rw [periodic_spatialFourierMode P η x]

/-- Spatial `P`-periodicity of `fourierPartialSumSolution`. -/
theorem periodic_fourierPartialSumSolution (P c ν : ℝ) (M : ℕ) (b₀ : ℤ → ℂ) (t : ℝ) :
    Function.Periodic (fun x ↦ fourierPartialSumSolution P c ν M b₀ x t) P := fun x ↦ by
  simp only [fourierPartialSumSolution_apply]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [periodic_spatialFourierMode P η x]

/-- Evaluation of `fourierSolutionSeries` at `t = 0`. -/
theorem fourierSolutionSeries_zero_time (P c ν : ℝ) (b₀ : ℤ → ℂ) (x : ℝ) :
    fourierSolutionSeries P c ν b₀ x 0 = ∑' η : ℤ, b₀ η * spatialFourierMode P η x := by
  simp [fourierSolutionSeries]

/-- Smoothness in `x` of every truncated partial-sum solution. -/
theorem contDiff_fourierPartialSumSolution_space (P c ν : ℝ) (M : ℕ) (b₀ : ℤ → ℂ) (t : ℝ)
    (n : ℕ∞) :
    ContDiff ℝ n (fun x ↦ fourierPartialSumSolution P c ν M b₀ x t) := by
  simp only [fourierPartialSumSolution_def]
  exact ContDiff.sum fun η _ ↦ contDiff_const.mul (contDiff_spatialFourierMode P η n)

/-- Every finite partial-sum solution satisfies the advection-diffusion PDE identically on
`ℝ × ℝ`. -/
theorem hasDerivAt_fourierPartialSumSolution (P c ν : ℝ) (M : ℕ) (b₀ : ℤ → ℂ) (x t : ℝ) :
    HasDerivAt (fun τ ↦ fourierPartialSumSolution P c ν M b₀ x τ)
      (advectionDiffusionOp (c : ℂ) (ν : ℂ)
        (fun y ↦ fourierPartialSumSolution P c ν M b₀ y t) x) t := by
  have hterm : HasDerivAt
      (fun τ ↦ ∑ η ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        modalAmplitude P c ν b₀ η τ * spatialFourierMode P η x)
      (∑ η ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (advectionDiffusionEigenvalue P c ν η * modalAmplitude P c ν b₀ η t) *
          spatialFourierMode P η x) t :=
    HasDerivAt.fun_sum fun η _ ↦
      (hasDerivAt_modalAmplitude P c ν b₀ η t).mul_const (spatialFourierMode P η x)
  have hop : advectionDiffusionOp (c : ℂ) (ν : ℂ)
      (fun y ↦ fourierPartialSumSolution P c ν M b₀ y t) x =
      ∑ η ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (advectionDiffusionEigenvalue P c ν η * modalAmplitude P c ν b₀ η t) *
          spatialFourierMode P η x := by
    simp only [fourierPartialSumSolution_def]
    rw [advectionDiffusionOp_finset_sum _ (c : ℂ) (ν : ℂ)
      (fun η y ↦ modalAmplitude P c ν b₀ η t * spatialFourierMode P η y) x
      (fun η _ ↦ ((contDiff_spatialFourierMode P η 1).differentiable one_ne_zero).const_mul _)
      (fun η _ ↦ by
        have h1 : deriv (fun y ↦ modalAmplitude P c ν b₀ η t * spatialFourierMode P η y) =
            fun y ↦ modalAmplitude P c ν b₀ η t * deriv (spatialFourierMode P η) y :=
          funext fun y ↦ deriv_const_mul _
            (((contDiff_spatialFourierMode P η 1).differentiable one_ne_zero) y)
        rw [h1]
        exact ((hasDerivAt_deriv_spatialFourierMode P η x).differentiableAt).const_mul _)]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [advectionDiffusionOp_const_mul (c : ℂ) (ν : ℂ) (modalAmplitude P c ν b₀ η t)
        ((contDiff_spatialFourierMode P η 1).differentiable one_ne_zero)
        (hasDerivAt_deriv_spatialFourierMode P η x).differentiableAt,
      advectionDiffusionOp_spatialFourierMode]
    ring
  rw [hop]
  exact hterm

private lemma summable_ite_zero (a : ℝ) : Summable fun η : ℤ ↦ if η = 0 then a else 0 := by
  refine summable_of_ne_finset_zero (s := {0}) fun η hη ↦ ?_
  simp only [Finset.mem_singleton] at hη
  simp [hη]

private lemma summable_abs_mul_norm_of_sq {b₀ : ℤ → ℂ}
    (h2 : Summable fun η : ℤ ↦ |(η : ℝ)| ^ 2 * ‖b₀ η‖) :
    Summable fun η : ℤ ↦ |(η : ℝ)| * ‖b₀ η‖ := by
  refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun η ↦ ?_)
    (h2.add (summable_ite_zero ‖b₀ 0‖))
  rcases eq_or_ne η 0 with rfl | hη
  · simp
  · have h1 : (1 : ℝ) ≤ |(η : ℝ)| := by exact_mod_cast Int.one_le_abs hη
    have hsq : |(η : ℝ)| ≤ |(η : ℝ)| ^ 2 := by nlinarith
    have hle : |(η : ℝ)| * ‖b₀ η‖ ≤ |(η : ℝ)| ^ 2 * ‖b₀ η‖ :=
      mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
    exact hle.trans (le_add_of_nonneg_right (by split_ifs <;> simp))

private lemma summable_norm_of_sq {b₀ : ℤ → ℂ}
    (h2 : Summable fun η : ℤ ↦ |(η : ℝ)| ^ 2 * ‖b₀ η‖) :
    Summable fun η : ℤ ↦ ‖b₀ η‖ := by
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun η ↦ ?_)
    (h2.add (summable_ite_zero ‖b₀ 0‖))
  rcases eq_or_ne η 0 with rfl | hη
  · simp
  · have h1 : (1 : ℝ) ≤ |(η : ℝ)| := by exact_mod_cast Int.one_le_abs hη
    have hsq : (1 : ℝ) ≤ |(η : ℝ)| ^ 2 := by nlinarith
    have hle : ‖b₀ η‖ ≤ |(η : ℝ)| ^ 2 * ‖b₀ η‖ := le_mul_of_one_le_left (norm_nonneg _) hsq
    exact hle.trans (le_add_of_nonneg_right (by split_ifs <;> simp))

private lemma norm_eigenvalue_mul_le (P c ν : ℝ) (η : ℤ) :
    ‖advectionDiffusionEigenvalue P c ν η‖ ≤
      (2 * Real.pi * |c| / |P|) * |(η : ℝ)| + (2 * Real.pi / P) ^ 2 * |ν| * |(η : ℝ)| ^ 2 := by
  have h1 : ‖-Complex.I * (2 * Real.pi * (η : ℂ) / (P : ℂ)) * (c : ℂ)‖ =
      (2 * Real.pi * |c| / |P|) * |(η : ℝ)| := by
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast]
    ring
  have h2 : ‖((2 * Real.pi * (η : ℂ) / (P : ℂ)) ^ 2) * (ν : ℂ)‖ =
      (2 * Real.pi / P) ^ 2 * |ν| * |(η : ℝ)| ^ 2 := by
    simp only [norm_mul, norm_pow, norm_div, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast]
    rw [div_pow, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  rw [advectionDiffusionEigenvalue_apply, sub_eq_add_neg]
  calc
    ‖-Complex.I * (2 * Real.pi * (η : ℂ) / (P : ℂ)) * (c : ℂ) +
        -(((2 * Real.pi * (η : ℂ) / (P : ℂ)) ^ 2) * (ν : ℂ))‖
      ≤ ‖-Complex.I * (2 * Real.pi * (η : ℂ) / (P : ℂ)) * (c : ℂ)‖ +
          ‖-(((2 * Real.pi * (η : ℂ) / (P : ℂ)) ^ 2) * (ν : ℂ))‖ := norm_add_le _ _
    _ = _ := by rw [norm_neg, h1, h2]

private lemma spatial_derivs_of_series {P c ν : ℝ} {b₀ : ℤ → ℂ} {t : ℝ}
    (h1 : Summable fun η : ℤ ↦ |(η : ℝ)| * ‖modalAmplitude P c ν b₀ η t‖)
    (h2 : Summable fun η : ℤ ↦ |(η : ℝ)| ^ 2 * ‖modalAmplitude P c ν b₀ η t‖)
    (h0 : Summable fun η : ℤ ↦ ‖modalAmplitude P c ν b₀ η t‖) (x : ℝ) :
    advectionDiffusionOp (c : ℂ) (ν : ℂ) (fun y ↦ fourierSolutionSeries P c ν b₀ y t) x =
      ∑' η : ℤ, advectionDiffusionEigenvalue P c ν η *
        modalAmplitude P c ν b₀ η t * spatialFourierMode P η x := by
  let g : ℤ → ℝ → ℂ := fun η y ↦ modalAmplitude P c ν b₀ η t * spatialFourierMode P η y
  let g' : ℤ → ℝ → ℂ := fun η y ↦
    (Complex.I * (2 * Real.pi * (η : ℂ) / (P : ℂ)) * modalAmplitude P c ν b₀ η t) *
      spatialFourierMode P η y
  let g'' : ℤ → ℝ → ℂ := fun η y ↦
    (-((2 * Real.pi * (η : ℂ) / (P : ℂ)) ^ 2) * modalAmplitude P c ν b₀ η t) *
      spatialFourierMode P η y
  let u1 : ℤ → ℝ := fun η ↦ (2 * Real.pi / |P|) * (|(η : ℝ)| * ‖modalAmplitude P c ν b₀ η t‖)
  let u2 : ℤ → ℝ := fun η ↦
    (2 * Real.pi / P) ^ 2 * (|(η : ℝ)| ^ 2 * ‖modalAmplitude P c ν b₀ η t‖)
  have hu1 : Summable u1 := h1.mul_left (2 * Real.pi / |P|)
  have hu2 : Summable u2 := h2.mul_left ((2 * Real.pi / P) ^ 2)
  have hg : ∀ η y, HasDerivAt (g η) (g' η y) y := fun η y ↦ by
    convert (hasDerivAt_spatialFourierMode P η y).const_mul (modalAmplitude P c ν b₀ η t) using 1
    simp only [g']; ring
  have hg' : ∀ η y, ‖g' η y‖ ≤ u1 η := fun η y ↦ by
    simp only [g', u1, norm_mul, Complex.norm_I, one_mul, norm_div, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast,
      norm_spatialFourierMode, mul_one]
    exact le_of_eq (by ring)
  have hg0 : Summable fun η ↦ g η 0 := .of_norm_bounded h0 fun η ↦ by simp [g]
  have hderiv1 : ∀ y, deriv (fun z ↦ fourierSolutionSeries P c ν b₀ z t) y = ∑' η, g' η y :=
    fun y ↦ (hasDerivAt_tsum hu1 hg hg' hg0 y).deriv
  have hd_fun : (deriv fun z ↦ fourierSolutionSeries P c ν b₀ z t) = fun y ↦ ∑' η, g' η y :=
    funext hderiv1
  have hgg' : ∀ η y, HasDerivAt (g' η) (g'' η y) y := fun η y ↦ by
    convert (hasDerivAt_spatialFourierMode P η y).const_mul
      (Complex.I * (2 * Real.pi * (η : ℂ) / (P : ℂ)) * modalAmplitude P c ν b₀ η t) using 1
    simp only [g'']
    linear_combination -(2 * Real.pi * (η : ℂ) / (P : ℂ)) ^ 2 *
      modalAmplitude P c ν b₀ η t * spatialFourierMode P η y * Complex.I_sq
  have hgg'' : ∀ η y, ‖g'' η y‖ ≤ u2 η := fun η y ↦ by
    simp only [g'', u2, norm_mul, norm_neg, norm_pow, norm_div, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast,
      norm_spatialFourierMode, mul_one]
    rw [div_pow, mul_pow, mul_pow, sq_abs, sq_abs]
    exact le_of_eq (by ring)
  have hgg0 : Summable fun η ↦ g' η 0 :=
    .of_norm_bounded hu1 fun η ↦ by simpa [g', u1] using hg' η 0
  have hderiv2 : deriv (deriv fun z ↦ fourierSolutionSeries P c ν b₀ z t) x = ∑' η, g'' η x := by
    rw [hd_fun]
    exact (hasDerivAt_tsum hu2 hgg' hgg'' hgg0 x).deriv
  have hs1 : Summable fun η ↦ (-c : ℂ) * g' η x :=
    (Summable.of_norm_bounded hu1 fun η ↦ hg' η x).mul_left (-c : ℂ)
  have hs2 : Summable fun η ↦ (ν : ℂ) * g'' η x :=
    (Summable.of_norm_bounded hu2 fun η ↦ hgg'' η x).mul_left (ν : ℂ)
  rw [advectionDiffusionOp_apply, hderiv1 x, hderiv2, ← tsum_mul_left, ← tsum_mul_left,
    ← hs1.tsum_add hs2]
  congr 1 with η
  simp only [g', g'', advectionDiffusionEigenvalue_apply]
  ring

/-- Under `0 ≤ ν` and `∑' η, |η|^2 * ‖b₀ η‖ < ∞`, the spatial operator `advectionDiffusionOp`
acts termwise on `fourierSolutionSeries` for every `t ≥ 0`. -/
theorem advectionDiffusionOp_fourierSolutionSeries {P c ν : ℝ} (hν : 0 ≤ ν) {b₀ : ℤ → ℂ}
    (hb : Summable fun η : ℤ ↦ |(η : ℝ)| ^ 2 * ‖b₀ η‖) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    advectionDiffusionOp (c : ℂ) (ν : ℂ) (fun y ↦ fourierSolutionSeries P c ν b₀ y t) x =
      ∑' η : ℤ, advectionDiffusionEigenvalue P c ν η *
        modalAmplitude P c ν b₀ η t * spatialFourierMode P η x := by
  refine spatial_derivs_of_series ?_ ?_ ?_ x
  · refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun η ↦ ?_) (summable_abs_mul_norm_of_sq hb)
    exact mul_le_mul_of_nonneg_left (norm_modalAmplitude_le hν b₀ η ht) (abs_nonneg _)
  · refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun η ↦ ?_) hb
    exact mul_le_mul_of_nonneg_left (norm_modalAmplitude_le hν b₀ η ht) (sq_nonneg _)
  · exact .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun η ↦ norm_modalAmplitude_le hν b₀ η ht)
      (summable_norm_of_sq hb)

/-- Under `0 ≤ ν` and `∑' η, |η|^2 * ‖b₀ η‖ < ∞`, `fourierSolutionSeries` satisfies the
advection-diffusion PDE classically for every `x : ℝ` and `t > 0`. -/
theorem hasDerivAt_fourierSolutionSeries {P c ν : ℝ} (hν : 0 ≤ ν) {b₀ : ℤ → ℂ}
    (hb : Summable fun η : ℤ ↦ |(η : ℝ)| ^ 2 * ‖b₀ η‖) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ fourierSolutionSeries P c ν b₀ x τ)
      (advectionDiffusionOp (c : ℂ) (ν : ℂ)
        (fun y ↦ fourierSolutionSeries P c ν b₀ y t) x) t := by
  let u : ℤ → ℝ := fun η ↦
    ((2 * Real.pi * |c| / |P|) * |(η : ℝ)| + (2 * Real.pi / P) ^ 2 * |ν| * |(η : ℝ)| ^ 2) *
      ‖b₀ η‖
  have hu : Summable u :=
    (((summable_abs_mul_norm_of_sq hb).mul_left (2 * Real.pi * |c| / |P|)).add
      (hb.mul_left ((2 * Real.pi / P) ^ 2 * |ν|))).congr fun η ↦ by simp only [u]; ring
  have hg : ∀ (η : ℤ) (τ : ℝ), τ ∈ Set.Ioi (0 : ℝ) →
      HasDerivAt (fun s ↦ modalAmplitude P c ν b₀ η s * spatialFourierMode P η x)
        (advectionDiffusionEigenvalue P c ν η *
          modalAmplitude P c ν b₀ η τ * spatialFourierMode P η x) τ := fun η τ _ ↦ by
    simpa [mul_assoc] using (hasDerivAt_modalAmplitude P c ν b₀ η τ).mul_const
      (spatialFourierMode P η x)
  have hg' : ∀ (η : ℤ) (τ : ℝ), τ ∈ Set.Ioi (0 : ℝ) →
      ‖advectionDiffusionEigenvalue P c ν η *
        modalAmplitude P c ν b₀ η τ * spatialFourierMode P η x‖ ≤ u η := fun η τ hτ ↦ by
    rw [norm_mul, norm_mul, norm_spatialFourierMode, mul_one]
    exact mul_le_mul (norm_eigenvalue_mul_le P c ν η)
      (norm_modalAmplitude_le hν b₀ η (le_of_lt hτ)) (norm_nonneg _) (by positivity)
  have hg0 : Summable fun η : ℤ ↦ modalAmplitude P c ν b₀ η 1 * spatialFourierMode P η x := by
    refine .of_norm_bounded (summable_norm_of_sq hb) fun η ↦ ?_
    rw [norm_mul, norm_spatialFourierMode, mul_one]
    exact norm_modalAmplitude_le hν b₀ η zero_le_one
  rw [advectionDiffusionOp_fourierSolutionSeries hν hb x ht.le]
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg hg'
    (Set.mem_Ioi.mpr zero_lt_one) hg0 (Set.mem_Ioi.mpr ht)

/-- At `t = 0`, `fourierSolutionSeries` satisfies the PDE as a right-hand derivative on `[0, ∞)`
under `0 ≤ ν` and `∑' η, |η|^2 * ‖b₀ η‖ < ∞`. -/
theorem hasDerivWithinAt_fourierSolutionSeries_zero {P c ν : ℝ} (hν : 0 ≤ ν) {b₀ : ℤ → ℂ}
    (hb : Summable fun η : ℤ ↦ |(η : ℝ)| ^ 2 * ‖b₀ η‖) (x : ℝ) :
    HasDerivWithinAt (fun τ ↦ fourierSolutionSeries P c ν b₀ x τ)
      (advectionDiffusionOp (c : ℂ) (ν : ℂ)
        (fun y ↦ fourierSolutionSeries P c ν b₀ y 0) x) (Set.Ici 0) 0 := by
  let bound : ℤ → ℝ := fun η ↦
    ((2 * Real.pi * |c| / |P|) * |(η : ℝ)| + (2 * Real.pi / P) ^ 2 * |ν| * |(η : ℝ)| ^ 2) *
      ‖b₀ η‖
  have hbound : Summable bound :=
    (((summable_abs_mul_norm_of_sq hb).mul_left (2 * Real.pi * |c| / |P|)).add
      (hb.mul_left ((2 * Real.pi / P) ^ 2 * |ν|))).congr fun η ↦ by simp only [bound]; ring
  have hsdiff : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext y
    simp [lt_iff_le_and_ne, ne_comm]
  rw [advectionDiffusionOp_fourierSolutionSeries hν hb x le_rfl,
    hasDerivWithinAt_iff_tendsto_slope, hsdiff]
  have h0b := summable_norm_of_sq hb
  have hsum_t (τ : ℝ) (hτ : 0 ≤ τ) :
      Summable fun η : ℤ ↦ modalAmplitude P c ν b₀ η τ * spatialFourierMode P η x := by
    refine .of_norm_bounded h0b fun η ↦ ?_
    rw [norm_mul, norm_spatialFourierMode, mul_one]
    exact norm_modalAmplitude_le hν b₀ η hτ
  have hslope_eq : ∀ τ ∈ Set.Ioi (0 : ℝ),
      slope (fun s ↦ fourierSolutionSeries P c ν b₀ x s) 0 τ =
        ∑' η : ℤ, τ⁻¹ • ((modalAmplitude P c ν b₀ η τ - modalAmplitude P c ν b₀ η 0) *
          spatialFourierMode P η x) := fun τ hτ ↦ by
    rw [slope_def_module, sub_zero, fourierSolutionSeries_apply, fourierSolutionSeries_apply,
      ← (hsum_t τ (Set.mem_Ioi.mp hτ).le).tsum_sub (hsum_t 0 le_rfl), ← tsum_const_smul'']
    congr 1 with η
    rw [sub_mul]
  have htend_dom : Tendsto (fun τ : ℝ ↦ ∑' η : ℤ,
      τ⁻¹ • ((modalAmplitude P c ν b₀ η τ - modalAmplitude P c ν b₀ η 0) *
        spatialFourierMode P η x)) (𝓝[>] (0 : ℝ))
      (𝓝 (∑' η : ℤ, advectionDiffusionEigenvalue P c ν η *
        modalAmplitude P c ν b₀ η 0 * spatialFourierMode P η x)) := by
    refine tendsto_tsum_of_dominated_convergence hbound ?_ ?_
    · intro η
      have hd := (hasDerivAt_modalAmplitude P c ν b₀ η 0).mul_const (spatialFourierMode P η x)
      have hts := hd.tendsto_slope_zero_right
      refine hts.congr fun τ ↦ ?_
      simp only [zero_add, sub_mul]
    · filter_upwards [self_mem_nhdsWithin] with τ hτ η
      have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
      have hmvt : ‖modalAmplitude P c ν b₀ η τ - modalAmplitude P c ν b₀ η 0‖ ≤
          (‖advectionDiffusionEigenvalue P c ν η‖ * ‖b₀ η‖) * ‖τ - 0‖ := by
        refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s _ ↦ (hasDerivAt_modalAmplitude P c ν b₀ η s).hasDerivWithinAt)
          (fun s hs ↦ ?_) (convex_Icc 0 τ) (Set.left_mem_Icc.mpr hτpos.le)
          (Set.right_mem_Icc.mpr hτpos.le)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_modalAmplitude_le hν b₀ η hs.1) (norm_nonneg _)
      rw [sub_zero, Real.norm_of_nonneg hτpos.le] at hmvt
      rw [norm_smul, norm_mul, norm_spatialFourierMode, mul_one, norm_inv,
        Real.norm_of_nonneg hτpos.le]
      calc
        τ⁻¹ * ‖modalAmplitude P c ν b₀ η τ - modalAmplitude P c ν b₀ η 0‖
          ≤ τ⁻¹ * ((‖advectionDiffusionEigenvalue P c ν η‖ * ‖b₀ η‖) * τ) := by gcongr
        _ = ‖advectionDiffusionEigenvalue P c ν η‖ * ‖b₀ η‖ := by field_simp
        _ ≤ bound η := mul_le_mul_of_nonneg_right (norm_eigenvalue_mul_le P c ν η) (norm_nonneg _)
  exact htend_dom.congr'
    (Eventually.mono (self_mem_nhdsWithin (s := Set.Ioi 0)) fun τ hτ ↦ (hslope_eq τ hτ).symm)

private lemma sq_mul_exp_neg_le {δ r : ℝ} (hδ : 0 < δ) :
    r ^ 2 * Real.exp (-(δ * r ^ 2)) ≤ δ⁻¹ := by
  have hle : δ * r ^ 2 ≤ Real.exp (δ * r ^ 2) := by linarith [Real.add_one_le_exp (δ * r ^ 2)]
  rw [show r ^ 2 * Real.exp (-(δ * r ^ 2)) =
      δ⁻¹ * ((δ * r ^ 2) * (Real.exp (δ * r ^ 2))⁻¹) by rw [Real.exp_neg]; field_simp]
  refine mul_le_of_le_one_right (inv_nonneg.mpr hδ.le) ?_
  rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact hle

private lemma abs_mul_exp_neg_le {δ r : ℝ} (hδ : 0 < δ) :
    |r| * Real.exp (-(δ * |r| ^ 2)) ≤ 1 + δ⁻¹ := by
  have hr : |r| ≤ 1 + |r| ^ 2 := by nlinarith [sq_nonneg (|r| - 1 / 2)]
  calc
    |r| * Real.exp (-(δ * |r| ^ 2))
      ≤ (1 + |r| ^ 2) * Real.exp (-(δ * |r| ^ 2)) :=
        mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le
    _ = Real.exp (-(δ * |r| ^ 2)) + |r| ^ 2 * Real.exp (-(δ * |r| ^ 2)) := by ring
    _ ≤ 1 + δ⁻¹ :=
        add_le_add (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
          (sq_mul_exp_neg_le hδ)

/-- For strictly positive diffusivity `ν > 0` (`P ≠ 0`), mere summability `∑' η, ‖b₀ η‖ < ∞`
already guarantees that `fourierSolutionSeries` is a classical solution of the PDE for every
`t > 0` and `x : ℝ`. -/
theorem hasDerivAt_fourierSolutionSeries_of_pos_nu {P c ν : ℝ} (hP : P ≠ 0) (hν : 0 < ν)
    {b₀ : ℤ → ℂ} (hb : Summable fun η : ℤ ↦ ‖b₀ η‖) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ fourierSolutionSeries P c ν b₀ x τ)
      (advectionDiffusionOp (c : ℂ) (ν : ℂ)
        (fun y ↦ fourierSolutionSeries P c ν b₀ y t) x) t := by
  let α : ℝ := (2 * Real.pi / P) ^ 2 * ν
  have hα : 0 < α := by positivity
  let δ : ℝ := α * (t / 2)
  have hδ : 0 < δ := by positivity
  have hexp_bound : ∀ (η : ℤ) {τ : ℝ}, t / 2 < τ →
      ‖modalAmplitude P c ν b₀ η τ‖ ≤ ‖b₀ η‖ * Real.exp (-(δ * |(η : ℝ)| ^ 2)) := by
    intro η τ hτ
    rw [norm_modalAmplitude]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have heq : (2 * Real.pi * (η : ℝ) / P) ^ 2 * ν * τ = α * |(η : ℝ)| ^ 2 * τ := by
      simp only [α, sq_abs]; ring
    have heqδ : δ * |(η : ℝ)| ^ 2 = α * |(η : ℝ)| ^ 2 * (t / 2) := by simp only [δ]; ring
    rw [heq, heqδ, neg_le_neg_iff]
    gcongr
  have h1t : Summable fun η : ℤ ↦ |(η : ℝ)| * ‖modalAmplitude P c ν b₀ η t‖ := by
    refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun η ↦ ?_) (hb.mul_left (1 + δ⁻¹))
    calc
      |(η : ℝ)| * ‖modalAmplitude P c ν b₀ η t‖
        ≤ |(η : ℝ)| * (‖b₀ η‖ * Real.exp (-(δ * |(η : ℝ)| ^ 2))) :=
          mul_le_mul_of_nonneg_left (hexp_bound η (half_lt_self ht)) (abs_nonneg _)
      _ = (|(η : ℝ)| * Real.exp (-(δ * |(η : ℝ)| ^ 2))) * ‖b₀ η‖ := by ring
      _ ≤ (1 + δ⁻¹) * ‖b₀ η‖ :=
          mul_le_mul_of_nonneg_right (abs_mul_exp_neg_le hδ) (norm_nonneg _)
  have h2t : Summable fun η : ℤ ↦ |(η : ℝ)| ^ 2 * ‖modalAmplitude P c ν b₀ η t‖ := by
    refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun η ↦ ?_) (hb.mul_left δ⁻¹)
    calc
      |(η : ℝ)| ^ 2 * ‖modalAmplitude P c ν b₀ η t‖
        ≤ |(η : ℝ)| ^ 2 * (‖b₀ η‖ * Real.exp (-(δ * |(η : ℝ)| ^ 2))) :=
          mul_le_mul_of_nonneg_left (hexp_bound η (half_lt_self ht)) (sq_nonneg _)
      _ = (|(η : ℝ)| ^ 2 * Real.exp (-(δ * |(η : ℝ)| ^ 2))) * ‖b₀ η‖ := by ring
      _ ≤ δ⁻¹ * ‖b₀ η‖ := mul_le_mul_of_nonneg_right (sq_mul_exp_neg_le hδ) (norm_nonneg _)
  have h0t : Summable fun η : ℤ ↦ ‖modalAmplitude P c ν b₀ η t‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun η ↦ norm_modalAmplitude_le hν.le b₀ η ht.le) hb
  let K : ℝ := (2 * Real.pi * |c| / |P|) * (1 + δ⁻¹) + (2 * Real.pi / P) ^ 2 * |ν| * δ⁻¹
  have hg : ∀ (η : ℤ) (τ : ℝ), τ ∈ Set.Ioi (t / 2) →
      HasDerivAt (fun s ↦ modalAmplitude P c ν b₀ η s * spatialFourierMode P η x)
        (advectionDiffusionEigenvalue P c ν η *
          modalAmplitude P c ν b₀ η τ * spatialFourierMode P η x) τ := fun η τ _ ↦ by
    simpa [mul_assoc] using (hasDerivAt_modalAmplitude P c ν b₀ η τ).mul_const
      (spatialFourierMode P η x)
  have hg' : ∀ (η : ℤ) (τ : ℝ), τ ∈ Set.Ioi (t / 2) →
      ‖advectionDiffusionEigenvalue P c ν η *
        modalAmplitude P c ν b₀ η τ * spatialFourierMode P η x‖ ≤ K * ‖b₀ η‖ := fun η τ hτ ↦ by
    rw [norm_mul, norm_mul, norm_spatialFourierMode, mul_one]
    have h1 := abs_mul_exp_neg_le (r := (η : ℝ)) hδ
    have h2 := sq_mul_exp_neg_le (r := |(η : ℝ)|) hδ
    calc
      ‖advectionDiffusionEigenvalue P c ν η‖ * ‖modalAmplitude P c ν b₀ η τ‖
        ≤ ((2 * Real.pi * |c| / |P|) * |(η : ℝ)| +
            (2 * Real.pi / P) ^ 2 * |ν| * |(η : ℝ)| ^ 2) *
            (‖b₀ η‖ * Real.exp (-(δ * |(η : ℝ)| ^ 2))) :=
          mul_le_mul (norm_eigenvalue_mul_le P c ν η) (hexp_bound η (Set.mem_Ioi.mp hτ))
            (norm_nonneg _) (by positivity)
      _ = ((2 * Real.pi * |c| / |P|) * (|(η : ℝ)| * Real.exp (-(δ * |(η : ℝ)| ^ 2))) +
            (2 * Real.pi / P) ^ 2 * |ν| *
              (|(η : ℝ)| ^ 2 * Real.exp (-(δ * |(η : ℝ)| ^ 2)))) * ‖b₀ η‖ := by ring
      _ ≤ K * ‖b₀ η‖ := by
          simp only [K]
          exact mul_le_mul_of_nonneg_right
            (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
              (mul_le_mul_of_nonneg_left h2 (by positivity)))
            (norm_nonneg _)
  have hg0 : Summable fun η : ℤ ↦ modalAmplitude P c ν b₀ η t * spatialFourierMode P η x := by
    refine .of_norm_bounded h0t fun η ↦ ?_
    rw [norm_mul, norm_spatialFourierMode, mul_one]
  rw [spatial_derivs_of_series h1t h2t h0t x]
  exact hasDerivAt_tsum_of_isPreconnected (hb.mul_left K) isOpen_Ioi isPreconnected_Ioi hg hg'
    (Set.mem_Ioi.mpr (half_lt_self ht)) hg0 (Set.mem_Ioi.mpr (half_lt_self ht))

/-- Uniform boundedness in `(x, t) ∈ ℝ × [0, ∞)` of `fourierSolutionSeries` when `ν ≥ 0` and
`∑' η, ‖b₀ η‖ < ∞`. -/
theorem norm_fourierSolutionSeries_le {P c ν : ℝ} (hν : 0 ≤ ν) {b₀ : ℤ → ℂ}
    (hb : Summable fun η : ℤ ↦ ‖b₀ η‖) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖fourierSolutionSeries P c ν b₀ x t‖ ≤ ∑' η : ℤ, ‖b₀ η‖ := by
  have hsum : Summable fun η : ℤ ↦
      ‖modalAmplitude P c ν b₀ η t * spatialFourierMode P η x‖ := by
    refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun η ↦ ?_) hb
    rw [norm_mul, norm_spatialFourierMode, mul_one]
    exact norm_modalAmplitude_le hν b₀ η ht
  calc
    ‖fourierSolutionSeries P c ν b₀ x t‖
      ≤ ∑' η : ℤ, ‖modalAmplitude P c ν b₀ η t * spatialFourierMode P η x‖ :=
        norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' η : ℤ, ‖b₀ η‖ := by
        refine hsum.tsum_le_tsum (fun η ↦ ?_) hb
        rw [norm_mul, norm_spatialFourierMode, mul_one]
        exact norm_modalAmplitude_le hν b₀ η ht

/-- For `ν > 0` and `P ≠ 0`, every nonzero modal amplitude decays exponentially to `0` as
`t → ∞`. -/
theorem tendsto_modalAmplitude_zero {P c ν : ℝ} (hP : P ≠ 0) (hν : 0 < ν) (b₀ : ℤ → ℂ)
    {η : ℤ} (hη : η ≠ 0) :
    Tendsto (fun t : ℝ ↦ modalAmplitude P c ν b₀ η t) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hr : 0 < (2 * Real.pi * (η : ℝ) / P) ^ 2 * ν := by
    have hηr : (η : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hη
    positivity
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-((2 * Real.pi * (η : ℝ) / P) ^ 2 * ν * t)))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hr))
  have hmain : Tendsto (fun t : ℝ ↦ ‖b₀ η‖ * Real.exp (-((2 * Real.pi * (η : ℝ) / P) ^ 2 * ν * t)))
      atTop (nhds 0) := by
    simpa using hexp.const_mul ‖b₀ η‖
  exact hmain.congr fun t ↦ (norm_modalAmplitude P c ν b₀ η t).symm

/-- Quantitative exponential decay of the uniform deviation of `fourierSolutionSeries` from its
zeroth mode `b₀ 0` when `ν ≥ 0` (`P ≠ 0`). -/
theorem norm_fourierSolutionSeries_sub_zero_mode_le {P c ν : ℝ} (hP : P ≠ 0) (hν : 0 ≤ ν)
    {b₀ : ℤ → ℂ} (hb : Summable fun η : ℤ ↦ ‖b₀ η‖) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖fourierSolutionSeries P c ν b₀ x t - b₀ 0‖ ≤
      Real.exp (-((2 * Real.pi / P) ^ 2 * ν * t)) * ∑' η : ℤ, ‖b₀ η‖ := by
  let term : ℤ → ℂ := fun η ↦ modalAmplitude P c ν b₀ η t * spatialFourierMode P η x
  have hterm_le_b : ∀ η : ℤ, ‖term η‖ ≤ ‖b₀ η‖ := fun η ↦ by
    rw [show term η = modalAmplitude P c ν b₀ η t * spatialFourierMode P η x from rfl,
      norm_mul, norm_spatialFourierMode, mul_one]
    exact norm_modalAmplitude_le hν b₀ η ht
  have hsum : Summable term := .of_norm_bounded hb hterm_le_b
  have h0 : term 0 = b₀ 0 := by simp [term]
  have hsplit : fourierSolutionSeries P c ν b₀ x t - b₀ 0 =
      ∑' η : ℤ, if η = 0 then 0 else term η := by
    have hite : Summable fun η : ℤ ↦ if η = 0 then (0 : ℂ) else term η := by
      refine .of_norm_bounded hb fun η ↦ ?_
      split_ifs
      · simp
      · exact hterm_le_b η
    rw [fourierSolutionSeries_apply, ← h0, ← hsum.sum_add_tsum_compl (s := {0}),
      ← hite.sum_add_tsum_compl (s := {0})]
    simp only [Finset.sum_singleton, ite_true, zero_add, add_sub_cancel_left]
    congr 1 with ⟨η, hη⟩
    have hη0 : η ≠ 0 := by simpa using hη
    simp [hη0]
  have hterm_le : ∀ η : ℤ, ‖if η = 0 then (0 : ℂ) else term η‖ ≤
      Real.exp (-((2 * Real.pi / P) ^ 2 * ν * t)) * ‖b₀ η‖ := by
    intro η
    split_ifs with hη
    · simp only [norm_zero]
      positivity
    · simp only [term, norm_mul, norm_spatialFourierMode, mul_one, norm_modalAmplitude]
      rw [mul_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have h1 : (1 : ℝ) ≤ (η : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ |(η : ℝ)| := by exact_mod_cast Int.one_le_abs hη
        nlinarith [sq_abs (η : ℝ)]
      have hle : (2 * Real.pi / P) ^ 2 * ν * t ≤ (2 * Real.pi * (η : ℝ) / P) ^ 2 * ν * t := by
        have hfac : 0 ≤ (2 * Real.pi / P) ^ 2 * ν * t := by positivity
        calc
          (2 * Real.pi / P) ^ 2 * ν * t = ((2 * Real.pi / P) ^ 2 * ν * t) * 1 := (mul_one _).symm
          _ ≤ ((2 * Real.pi / P) ^ 2 * ν * t) * (η : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1 hfac
          _ = (2 * Real.pi * (η : ℝ) / P) ^ 2 * ν * t := by ring
      linarith
  have hsum_ite : Summable fun η : ℤ ↦ ‖if η = 0 then (0 : ℂ) else term η‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hb.mul_left _)
  rw [hsplit]
  calc
    ‖∑' η : ℤ, if η = 0 then 0 else term η‖
      ≤ ∑' η : ℤ, ‖if η = 0 then 0 else term η‖ := norm_tsum_le_tsum_norm hsum_ite
    _ ≤ ∑' η : ℤ, Real.exp (-((2 * Real.pi / P) ^ 2 * ν * t)) * ‖b₀ η‖ :=
        hsum_ite.tsum_le_tsum hterm_le (hb.mul_left _)
    _ = Real.exp (-((2 * Real.pi / P) ^ 2 * ν * t)) * ∑' η : ℤ, ‖b₀ η‖ := tsum_mul_left

/-- When `ν > 0` (`P ≠ 0`), `fourierSolutionSeries` converges uniformly in `x : ℝ` to the
constant spatial mean `b₀ 0` as `t → ∞`. -/
theorem tendstoUniformly_fourierSolutionSeries {P c ν : ℝ} (hP : P ≠ 0) (hν : 0 < ν)
    {b₀ : ℤ → ℂ} (hb : Summable fun η : ℤ ↦ ‖b₀ η‖) :
    TendstoUniformly (fun t x ↦ fourierSolutionSeries P c ν b₀ x t) (fun _ ↦ b₀ 0) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hr : 0 < (2 * Real.pi / P) ^ 2 * ν := by positivity
  have hexp : Tendsto
      (fun t : ℝ ↦ Real.exp (-((2 * Real.pi / P) ^ 2 * ν * t)) * ∑' η : ℤ, ‖b₀ η‖)
      atTop (nhds 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-((2 * Real.pi / P) ^ 2 * ν * t))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hr))
    simpa using h0.mul_const (∑' η : ℤ, ‖b₀ η‖)
  filter_upwards [(hexp.eventually (gt_mem_nhds hε)), eventually_ge_atTop (0 : ℝ)] with t ht htnn x
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt (norm_fourierSolutionSeries_sub_zero_mode_le hP hν.le hb x htnn) ht

/-- Uniform convergence on `ℝ × [0, ∞)` of the symmetric partial sums
`fourierPartialSumSolution` to `fourierSolutionSeries` when `ν ≥ 0` and `∑' η, ‖b₀ η‖ < ∞`. -/
theorem tendstoUniformly_fourierPartialSumSolution {P c ν : ℝ} (hν : 0 ≤ ν) {b₀ : ℤ → ℂ}
    (hb : Summable fun η : ℤ ↦ ‖b₀ η‖) :
    TendstoUniformly
      (fun (M : ℕ) (p : ℝ × Set.Ici (0 : ℝ)) ↦
        fourierPartialSumSolution P c ν M b₀ p.1 p.2)
      (fun (p : ℝ × Set.Ici (0 : ℝ)) ↦ fourierSolutionSeries P c ν b₀ p.1 p.2) atTop := by
  have hfin : TendstoUniformly
      (fun (F : Finset ℤ) (p : ℝ × Set.Ici (0 : ℝ)) ↦
        ∑ η ∈ F, modalAmplitude P c ν b₀ η p.2 * spatialFourierMode P η p.1)
      (fun (p : ℝ × Set.Ici (0 : ℝ)) ↦ fourierSolutionSeries P c ν b₀ p.1 p.2) atTop := by
    rw [← tendstoUniformlyOn_univ]
    refine tendstoUniformlyOn_tsum hb fun η p _ ↦ ?_
    rw [norm_mul, norm_spatialFourierMode, mul_one]
    exact norm_modalAmplitude_le hν b₀ η p.2.2
  have htend : Tendsto (fun M : ℕ ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro F
    refine ⟨F.sup Int.natAbs, fun m hm η hη ↦ ?_⟩
    have hle : η.natAbs ≤ m := (Finset.le_sup (f := Int.natAbs) hη).trans hm
    have hle2 : |(η : ℤ)| ≤ (m : ℤ) := by
      have : (η.natAbs : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hle
      simpa only [← Int.abs_eq_natAbs] using this
    exact Finset.mem_Icc.mpr (abs_le.mp hle2)
  exact fun v hv ↦ htend.eventually (hfin v hv)

/-- At zero diffusion (`ν = 0`), `fourierSolutionSeries` translates the initial profile with
constant speed `c`: `u(x, t) = u(x - c t, 0)`. -/
theorem fourierSolutionSeries_zero_nu (P c : ℝ) (b₀ : ℤ → ℂ) (x t : ℝ) :
    fourierSolutionSeries P c 0 b₀ x t = fourierSolutionSeries P c 0 b₀ (x - c * t) 0 := by
  rw [fourierSolutionSeries_apply, fourierSolutionSeries_zero_time]
  congr 1 with η
  rw [modalAmplitude_mul_spatialFourierMode, spatialFourierMode_apply]
  push_cast
  ring_nf

end Papers.arxiv_2503_19036
