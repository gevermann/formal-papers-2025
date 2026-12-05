module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel, "Tube Rupture in Aperiodic
   Nonlinear Oscillators: Theory and Simulation", arXiv:2512.00121,
   https://arxiv.org/abs/2512.00121v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Perturbative Forcing Series and Second-Order Frequency-Shift Absence

Formalization of the second-order perturbative expansion
$$y(\tau) = y_0 + \varepsilon y_1(\tau) + \varepsilon^2 y_2(\tau)$$
for the third-order forcing ODE $y''' + 4 y' = \varepsilon y^{-5/2} \cos\tau$ with
$y(0) = y_0$, $y'(0) = y''(0) = 0$ from Section 2 of Johannes Hagel, *Tube Rupture in Aperiodic
Nonlinear Oscillators: Theory and Simulation* (`arXiv:2512.00121`).

## Main declarations

* `forcingPerturb1`, `forcingPerturb2Osc`, `forcingPerturb2`: explicit first-order and
  second-order perturbative corrections in $y(\tau)$, decomposing $y_2(\tau)$ into its purely
  $2\pi$-periodic oscillatory part $y_{2,\mathrm{osc}}(\tau)$ and the secular part
  $\frac{5}{96 y_0^6} \tau \sin(2\tau)$.
* `hasDerivAt_forcingPerturb1`, `hasDerivAt_deriv_forcingPerturb1`, `forcingPerturb1_ode`:
  verification that $y_1$ solves $y_1''' + 4 y_1' = y_0^{-5/2} \cos\tau$ with zero initial data.
* `hasDerivAt_forcingPerturb2`, `hasDerivAt_deriv_forcingPerturb2`, `forcingPerturb2_ode`:
  verification that $y_2$ solves $y_2''' + 4 y_2' = -\frac{5}{2} y_0^{-7/2} y_1(\tau) \cos\tau$
  with zero initial data.
* `forcingPerturb1_add_two_pi`, `forcingPerturb1_int_mul_pi`, `forcingPerturb2Osc_add_two_pi`,
  and `forcingPerturb2_int_mul_pi`: exact absence of any frequency shift up to second order in
  $\varepsilon$, and vanishing of the secular part of $y_2$ at every stroboscopic sample
  $\tau = n\pi$ ($n \in \mathbb{Z}$).

## Source correspondence

* Section 2 (`paper3.tex`, lines 125–130, 227–256): perturbative expansion of $y(\tau)$ and
  exact absence of frequency shift up to $O(\varepsilon^2)$.

## Formalization Notes

* None in the forcing perturbation formulas verified here.
-/

@[expose] public section

namespace Papers.arxiv_2512_00121

/-! ### First-Order Perturbative Forcing Solution -/

/-- First-order perturbative forcing correction
$$y_1(\tau) = \frac{\sin\tau - \frac{1}{2}\sin(2\tau)}{3 y_0^{5/2}}$$
solving $y_1''' + 4 y_1' = y_0^{-5/2}\cos\tau$ with $y_1(0) = y_1'(0) = y_1''(0) = 0$. -/
noncomputable def forcingPerturb1 (y₀ τ : ℝ) : ℝ :=
  (Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ ((5 : ℝ) / 2))

/-- Definitional unfolding of `forcingPerturb1`. -/
theorem forcingPerturb1_def (y₀ τ : ℝ) :
    forcingPerturb1 y₀ τ = (Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ ((5 : ℝ) / 2)) :=
  rfl

/-- Initial value $y_1(0) = 0$. -/
@[simp]
theorem forcingPerturb1_zero (y₀ : ℝ) : forcingPerturb1 y₀ 0 = 0 := by
  simp [forcingPerturb1]

/-- Exact $2\pi$-periodicity of $y_1(\tau)$ (zero frequency shift at order $\varepsilon$). -/
theorem forcingPerturb1_add_two_pi (y₀ τ : ℝ) :
    forcingPerturb1 y₀ (τ + 2 * Real.pi) = forcingPerturb1 y₀ τ := by
  rw [forcingPerturb1_def, forcingPerturb1_def, Real.sin_add_two_pi]
  have harg : 2 * (τ + 2 * Real.pi) = 2 * τ + 2 * Real.pi + 2 * Real.pi := by ring
  rw [harg, Real.sin_add_two_pi, Real.sin_add_two_pi]

/-- Vanishing of $y_1$ at every stroboscopic sample point $\tau = n\pi$ ($n \in \mathbb{Z}$). -/
@[simp]
theorem forcingPerturb1_int_mul_pi (y₀ : ℝ) (n : ℤ) :
    forcingPerturb1 y₀ ((n : ℝ) * Real.pi) = 0 := by
  rw [forcingPerturb1_def, Real.sin_int_mul_pi]
  have harg : 2 * ((n : ℝ) * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [harg, Real.sin_int_mul_pi]
  ring

private lemma hasDerivAt_cos_mul (k : ℝ) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (k * t)) (-k * Real.sin (k * τ)) τ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k τ := by
    simpa using (hasDerivAt_id τ).const_mul k
  have hraw := (Real.hasDerivAt_cos (k * τ)).comp τ hlin
  exact hraw.congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (k : ℝ) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (k * t)) (k * Real.cos (k * τ)) τ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k τ := by
    simpa using (hasDerivAt_id τ).const_mul k
  have hraw := (Real.hasDerivAt_sin (k * τ)).comp τ hlin
  exact hraw.congr_deriv (by ring)

private lemma hasDerivAt_tau_sin_two (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.sin (2 * t))
      (Real.sin (2 * τ) + 2 * τ * Real.cos (2 * τ)) τ := by
  have hraw := (hasDerivAt_id τ).mul (hasDerivAt_sin_mul 2 τ)
  exact hraw.congr_deriv (by simp; ring)

private lemma hasDerivAt_tau_cos_two (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.cos (2 * t))
      (Real.cos (2 * τ) - 2 * τ * Real.sin (2 * τ)) τ := by
  have hraw := (hasDerivAt_id τ).mul (hasDerivAt_cos_mul 2 τ)
  exact hraw.congr_deriv (by simp; ring)

/-- First derivative $y_1'(\tau) = \frac{\cos\tau - \cos(2\tau)}{3 y_0^{5/2}}$. -/
theorem hasDerivAt_forcingPerturb1 (y₀ τ : ℝ) :
    HasDerivAt (forcingPerturb1 y₀)
      ((Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2))) τ := by
  have h1 := Real.hasDerivAt_sin τ
  have h2 := (hasDerivAt_sin_mul 2 τ).div_const 2
  have hraw := (h1.sub h2).div_const (3 * y₀ ^ ((5 : ℝ) / 2))
  refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [forcingPerturb1_def]
    dsimp
  · ring

/-- Initial first derivative $y_1'(0) = 0$. -/
@[simp]
theorem deriv_forcingPerturb1_zero (y₀ : ℝ) : deriv (forcingPerturb1 y₀) 0 = 0 := by
  rw [(hasDerivAt_forcingPerturb1 y₀ 0).deriv]
  simp

/-- Second derivative $y_1''(\tau) = \frac{-\sin\tau + 2\sin(2\tau)}{3 y_0^{5/2}}$. -/
theorem hasDerivAt_deriv_forcingPerturb1 (y₀ τ : ℝ) :
    HasDerivAt (deriv (forcingPerturb1 y₀))
      ((-Real.sin τ + 2 * Real.sin (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2))) τ := by
  have hd : deriv (forcingPerturb1 y₀) =
      fun t : ℝ ↦ (Real.cos t - Real.cos (2 * t)) / (3 * y₀ ^ ((5 : ℝ) / 2)) :=
    funext fun t ↦ (hasDerivAt_forcingPerturb1 y₀ t).deriv
  rw [hd]
  have h1 := Real.hasDerivAt_cos τ
  have h2 := hasDerivAt_cos_mul 2 τ
  have hraw := (h1.sub h2).div_const (3 * y₀ ^ ((5 : ℝ) / 2))
  refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · dsimp
  · ring

/-- Initial second derivative $y_1''(0) = 0$. -/
@[simp]
theorem deriv2_forcingPerturb1_zero (y₀ : ℝ) : deriv (deriv (forcingPerturb1 y₀)) 0 = 0 := by
  rw [(hasDerivAt_deriv_forcingPerturb1 y₀ 0).deriv]
  simp

/-- Third-order ODE $y_1'''(\tau) + 4 y_1'(\tau) = y_0^{-5/2}\cos\tau$ satisfied by
`forcingPerturb1` for $y_0 > 0$. -/
theorem forcingPerturb1_ode {y₀ : ℝ} (hy₀ : 0 < y₀) (τ : ℝ) :
    HasDerivAt (deriv (deriv (forcingPerturb1 y₀)))
        ((-Real.cos τ + 4 * Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2))) τ ∧
      deriv (deriv (deriv (forcingPerturb1 y₀))) τ + 4 * deriv (forcingPerturb1 y₀) τ =
        y₀ ^ (-(5 : ℝ) / 2) * Real.cos τ := by
  have hd2 : deriv (deriv (forcingPerturb1 y₀)) =
      fun t : ℝ ↦ (-Real.sin t + 2 * Real.sin (2 * t)) / (3 * y₀ ^ ((5 : ℝ) / 2)) :=
    funext fun t ↦ (hasDerivAt_deriv_forcingPerturb1 y₀ t).deriv
  have h3 : HasDerivAt (deriv (deriv (forcingPerturb1 y₀)))
      ((-Real.cos τ + 4 * Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2))) τ := by
    rw [hd2]
    have h1 := (Real.hasDerivAt_sin τ).neg
    have h2 := (hasDerivAt_sin_mul 2 τ).const_mul 2
    have hraw := (h1.add h2).div_const (3 * y₀ ^ ((5 : ℝ) / 2))
    refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · dsimp
    · ring
  refine ⟨h3, ?_⟩
  rw [h3.deriv, (hasDerivAt_forcingPerturb1 y₀ τ).deriv]
  have hneg : y₀ ^ (-(5 : ℝ) / 2) = (y₀ ^ ((5 : ℝ) / 2))⁻¹ := by
    rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by ring, Real.rpow_neg hy₀.le]
  have hy52_ne : y₀ ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hy₀ _).ne'
  rw [hneg]
  field_simp
  ring

/-! ### Second-Order Perturbative Forcing Solution -/

/-- Purely $2\pi$-periodic oscillatory component of the second-order forcing correction:
$$y_{2,\mathrm{osc}}(\tau) = \frac{5 - 20\cos\tau + 11\cos(2\tau) + 4\cos(3\tau)}{288 y_0^6}.$$ -/
noncomputable def forcingPerturb2Osc (y₀ τ : ℝ) : ℝ :=
  (5 - 20 * Real.cos τ + 11 * Real.cos (2 * τ) + 4 * Real.cos (3 * τ)) / (288 * y₀ ^ 6)

/-- Full second-order perturbative forcing correction
$$y_2(\tau) = y_{2,\mathrm{osc}}(\tau) + \frac{5\tau\sin(2\tau)}{96 y_0^6}$$
solving $y_2''' + 4 y_2' = -\frac{5}{2} y_0^{-7/2} y_1(\tau) \cos\tau$ with
$y_2(0) = y_2'(0) = y_2''(0) = 0$. -/
noncomputable def forcingPerturb2 (y₀ τ : ℝ) : ℝ :=
  forcingPerturb2Osc y₀ τ + 5 * τ * Real.sin (2 * τ) / (96 * y₀ ^ 6)

/-- Definitional unfolding of `forcingPerturb2Osc`. -/
theorem forcingPerturb2Osc_def (y₀ τ : ℝ) :
    forcingPerturb2Osc y₀ τ =
      (5 - 20 * Real.cos τ + 11 * Real.cos (2 * τ) + 4 * Real.cos (3 * τ)) / (288 * y₀ ^ 6) :=
  rfl

/-- Definitional unfolding of `forcingPerturb2`. -/
theorem forcingPerturb2_def (y₀ τ : ℝ) :
    forcingPerturb2 y₀ τ = forcingPerturb2Osc y₀ τ + 5 * τ * Real.sin (2 * τ) / (96 * y₀ ^ 6) :=
  rfl

/-- Initial value $y_2(0) = 0$. -/
@[simp]
theorem forcingPerturb2_zero (y₀ : ℝ) : forcingPerturb2 y₀ 0 = 0 := by
  rw [forcingPerturb2_def, forcingPerturb2Osc_def]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero]
  ring

/-- Exact $2\pi$-periodicity of the oscillatory component $y_{2,\mathrm{osc}}(\tau)$. -/
theorem forcingPerturb2Osc_add_two_pi (y₀ τ : ℝ) :
    forcingPerturb2Osc y₀ (τ + 2 * Real.pi) = forcingPerturb2Osc y₀ τ := by
  rw [forcingPerturb2Osc_def, forcingPerturb2Osc_def, Real.cos_add_two_pi]
  have h2 : 2 * (τ + 2 * Real.pi) = 2 * τ + 2 * Real.pi + 2 * Real.pi := by ring
  have h3 : 3 * (τ + 2 * Real.pi) =
      3 * τ + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi := by ring
  rw [h2, h3]
  simp only [Real.cos_add_two_pi]

/-- At stroboscopic sample times $\tau = n\pi$ ($n \in \mathbb{Z}$), the secular part of
$y_2(\tau)$ vanishes identically, leaving only $y_{2,\mathrm{osc}}(n\pi)$. -/
theorem forcingPerturb2_int_mul_pi (y₀ : ℝ) (n : ℤ) :
    forcingPerturb2 y₀ ((n : ℝ) * Real.pi) = forcingPerturb2Osc y₀ ((n : ℝ) * Real.pi) := by
  rw [forcingPerturb2_def]
  have harg : 2 * ((n : ℝ) * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [harg, Real.sin_int_mul_pi]
  ring

/-- First derivative $y_2'(\tau)$ of the second-order forcing correction. -/
theorem hasDerivAt_forcingPerturb2 (y₀ τ : ℝ) :
    HasDerivAt (forcingPerturb2 y₀)
      ((20 * Real.sin τ - 7 * Real.sin (2 * τ) - 12 * Real.sin (3 * τ) +
        30 * τ * Real.cos (2 * τ)) / (288 * y₀ ^ 6)) τ := by
  have hfn : forcingPerturb2 y₀ = fun t : ℝ ↦
      (5 - 20 * Real.cos t + 11 * Real.cos (2 * t) + 4 * Real.cos (3 * t) +
        15 * t * Real.sin (2 * t)) / (288 * y₀ ^ 6) := by
    funext t
    rw [forcingPerturb2_def, forcingPerturb2Osc_def]
    ring
  rw [hfn]
  have h1 := (hasDerivAt_const τ (5 : ℝ)).sub ((Real.hasDerivAt_cos τ).const_mul 20)
  have h2 := (hasDerivAt_cos_mul 2 τ).const_mul 11
  have h3 := (hasDerivAt_cos_mul 3 τ).const_mul 4
  have h4 := (hasDerivAt_tau_sin_two τ).const_mul 15
  have hraw := (((h1.add h2).add h3).add h4).div_const (288 * y₀ ^ 6)
  refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · dsimp; ring
  · ring

/-- Initial first derivative $y_2'(0) = 0$. -/
@[simp]
theorem deriv_forcingPerturb2_zero (y₀ : ℝ) : deriv (forcingPerturb2 y₀) 0 = 0 := by
  rw [(hasDerivAt_forcingPerturb2 y₀ 0).deriv]
  simp

/-- Second derivative $y_2''(\tau)$ of the second-order forcing correction. -/
theorem hasDerivAt_deriv_forcingPerturb2 (y₀ τ : ℝ) :
    HasDerivAt (deriv (forcingPerturb2 y₀))
      ((20 * Real.cos τ + 16 * Real.cos (2 * τ) - 36 * Real.cos (3 * τ) -
        60 * τ * Real.sin (2 * τ)) / (288 * y₀ ^ 6)) τ := by
  have hd : deriv (forcingPerturb2 y₀) = fun t : ℝ ↦
      (20 * Real.sin t - 7 * Real.sin (2 * t) - 12 * Real.sin (3 * t) +
        30 * t * Real.cos (2 * t)) / (288 * y₀ ^ 6) :=
    funext fun t ↦ (hasDerivAt_forcingPerturb2 y₀ t).deriv
  rw [hd]
  have h1 := (Real.hasDerivAt_sin τ).const_mul 20
  have h2 := (hasDerivAt_sin_mul 2 τ).const_mul 7
  have h3 := (hasDerivAt_sin_mul 3 τ).const_mul 12
  have h4 := (hasDerivAt_tau_cos_two τ).const_mul 30
  have hraw := (((h1.sub h2).sub h3).add h4).div_const (288 * y₀ ^ 6)
  refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · dsimp; ring
  · ring

/-- Initial second derivative $y_2''(0) = 0$. -/
@[simp]
theorem deriv2_forcingPerturb2_zero (y₀ : ℝ) : deriv (deriv (forcingPerturb2 y₀)) 0 = 0 := by
  rw [(hasDerivAt_deriv_forcingPerturb2 y₀ 0).deriv]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero]
  ring

/-- Third-order ODE
$$y_2'''(\tau) + 4 y_2'(\tau) = -\frac{5}{2} y_0^{-7/2} y_1(\tau) \cos\tau$$
satisfied by `forcingPerturb2` for $y_0 > 0$. -/
theorem forcingPerturb2_ode {y₀ : ℝ} (hy₀ : 0 < y₀) (τ : ℝ) :
    HasDerivAt (deriv (deriv (forcingPerturb2 y₀)))
        ((-20 * Real.sin τ - 92 * Real.sin (2 * τ) + 108 * Real.sin (3 * τ) -
          120 * τ * Real.cos (2 * τ)) / (288 * y₀ ^ 6)) τ ∧
      deriv (deriv (deriv (forcingPerturb2 y₀))) τ + 4 * deriv (forcingPerturb2 y₀) τ =
        -(5 / 2) * y₀ ^ (-(7 : ℝ) / 2) * forcingPerturb1 y₀ τ * Real.cos τ := by
  have hd2 : deriv (deriv (forcingPerturb2 y₀)) = fun t : ℝ ↦
      (20 * Real.cos t + 16 * Real.cos (2 * t) - 36 * Real.cos (3 * t) -
        60 * t * Real.sin (2 * t)) / (288 * y₀ ^ 6) :=
    funext fun t ↦ (hasDerivAt_deriv_forcingPerturb2 y₀ t).deriv
  have h3 : HasDerivAt (deriv (deriv (forcingPerturb2 y₀)))
      ((-20 * Real.sin τ - 92 * Real.sin (2 * τ) + 108 * Real.sin (3 * τ) -
        120 * τ * Real.cos (2 * τ)) / (288 * y₀ ^ 6)) τ := by
    rw [hd2]
    have h1 := (Real.hasDerivAt_cos τ).const_mul 20
    have h2 := (hasDerivAt_cos_mul 2 τ).const_mul 16
    have h3' := (hasDerivAt_cos_mul 3 τ).const_mul 36
    have h4 := (hasDerivAt_tau_sin_two τ).const_mul 60
    have hraw := (((h1.add h2).sub h3').sub h4).div_const (288 * y₀ ^ 6)
    refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · dsimp; ring
    · ring
  refine ⟨h3, ?_⟩
  rw [h3.deriv, (hasDerivAt_forcingPerturb2 y₀ τ).deriv, forcingPerturb1_def]
  have hy6 : y₀ ^ (-(7 : ℝ) / 2) * (y₀ ^ ((5 : ℝ) / 2))⁻¹ = (y₀ ^ 6)⁻¹ := by
    have h1 : y₀ ^ (-(7 : ℝ) / 2) * (y₀ ^ ((5 : ℝ) / 2))⁻¹ =
        y₀ ^ (-(7 : ℝ) / 2) * y₀ ^ (-((5 : ℝ) / 2)) := by
      rw [← Real.rpow_neg hy₀.le]
    rw [h1, ← Real.rpow_add hy₀, show -(7 : ℝ) / 2 + -((5 : ℝ) / 2) = -(6 : ℝ) by ring,
      Real.rpow_neg hy₀.le, show (6 : ℝ) = (6 : ℕ) from rfl, Real.rpow_natCast]
  have hy6_ne : y₀ ^ 6 ≠ 0 := pow_ne_zero 6 hy₀.ne'
  have hy52_ne : y₀ ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hy₀ _).ne'
  have hsin2 : Real.sin (2 * τ) = 2 * Real.sin τ * Real.cos τ := Real.sin_two_mul τ
  have hsin3 : Real.sin (3 * τ) = 3 * Real.sin τ - 4 * Real.sin τ ^ 3 := by
    have h3' : 3 * τ = 2 * τ + τ := by ring
    rw [h3', Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    have hcs := Real.cos_sq_add_sin_sq τ
    linear_combination 4 * Real.sin τ * hcs
  have hsin_sq : Real.sin τ ^ 2 + Real.cos τ ^ 2 = 1 := Real.sin_sq_add_cos_sq τ
  rw [show -(5 / 2 : ℝ) * y₀ ^ (-(7 : ℝ) / 2) *
        ((Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ ((5 : ℝ) / 2))) * Real.cos τ =
      -(5 / 6) * (y₀ ^ (-(7 : ℝ) / 2) * (y₀ ^ ((5 : ℝ) / 2))⁻¹) *
        (Real.sin τ - Real.sin (2 * τ) / 2) * Real.cos τ by ring]
  rw [hy6, hsin2, hsin3]
  field_simp
  linear_combination -1440 * Real.sin τ * hsin_sq

end Papers.arxiv_2512_00121
