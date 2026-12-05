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
import Mathlib.Analysis.Calculus.Deriv.Pow
public import Papers.arxiv_2512_00121.OscillatorSystem
public import Papers.arxiv_2512_00121.PerturbativeForcing

/-!
# Integer-Harmonic Invariant Coefficients and Second-Order Invariance

Formalization of the integer-harmonic reduction of invariant coefficients $A_1(\tau)$–$A_6(\tau)$
and exact $O(\varepsilon^2)$ conservation of `fullInvariant` along trajectories driven by the
second-order perturbative coupling $g_{\mathrm{pert},2}(\tau)$ from Section 2 of Johannes Hagel,
*Tube Rupture in Aperiodic Nonlinear Oscillators: Theory and Simulation* (`arXiv:2512.00121`).

## Main declarations

* `coeffA3_eq_harmonics`, `coeffA5_eq_harmonics`, `coeffA6_eq_harmonics`: integer-harmonic
  reduction eliminating all half-angle products in `coeffA3`, `coeffA5`, and `coeffA6`, proving
  that all oscillatory contributions are $2\pi$-periodic with zero frequency shift.
* `invariantOrder1`, `invariantOrder2`, `fullInvariant_eq_order_expansion`: exact
  $\varepsilon$-polynomial decomposition
  $I(z, p, \tau) = I_0(z, p) + \varepsilon I_1(z, p, \tau) + \varepsilon^2 I_2(z, p, \tau)$.
* `pertCoupling2` and `invariantOrder3Residual`: the second-order Taylor expansion
  $g_{\mathrm{pert},2}(\tau)$ of $y(\tau)^{-5/2}$ around $y_0 + \varepsilon y_1 + \varepsilon^2 y_2$
  and the residual $O(\varepsilon^3)$ rate factor.
* `hasDerivAt_fullInvariant_pertCoupling2`: theorem proving that along any phase-space
  trajectory $(z, p)$ driven by $g_{\mathrm{pert},2}(\tau)$, the time derivative of
  `fullInvariant` vanishes identically at orders $\varepsilon^0$, $\varepsilon^1$, and
  $\varepsilon^2$, leaving a pure $O(\varepsilon^3)$ residual.

## Source correspondence

* Section 2 (`paper3.tex`, lines 131–212, 227–241): harmonic structure of $A_1$–$A_6$, absence of
  a frequency shift in `fullInvariant`, and $O(\varepsilon^2)$ invariance.

## Formalization Notes

* None in the harmonic reductions and second-order invariance identities verified here.
-/

@[expose] public section

namespace Papers.arxiv_2512_00121

/-! ### Integer-Harmonic Reduction of Second-Order Invariant Coefficients -/

private lemma two_mul_sin_mul_sin (a b : ℝ) :
    2 * Real.sin a * Real.sin b = Real.cos (a - b) - Real.cos (a + b) := by
  rw [Real.cos_sub, Real.cos_add]
  ring

private lemma sin_half_poly3 (τ : ℝ) :
    Real.sin (τ / 2) * (5 * Real.sin (τ / 2) - 15 * Real.sin (3 * τ / 2) -
        4 * Real.sin (5 * τ / 2)) =
      5 / 2 - 10 * Real.cos τ + 11 / 2 * Real.cos (2 * τ) + 2 * Real.cos (3 * τ) := by
  have h1 : 2 * Real.sin (τ / 2) * Real.sin (τ / 2) = 1 - Real.cos τ := by
    have h := two_mul_sin_mul_sin (τ / 2) (τ / 2)
    have h0 : τ / 2 - τ / 2 = 0 := by ring
    have ha : τ / 2 + τ / 2 = τ := by ring
    rw [h0, ha, Real.cos_zero] at h
    exact h
  have h2 : 2 * Real.sin (τ / 2) * Real.sin (3 * τ / 2) = Real.cos τ - Real.cos (2 * τ) := by
    have h := two_mul_sin_mul_sin (τ / 2) (3 * τ / 2)
    have hs : τ / 2 - 3 * τ / 2 = -τ := by ring
    have ha : τ / 2 + 3 * τ / 2 = 2 * τ := by ring
    rw [hs, ha, Real.cos_neg] at h
    exact h
  have h3 : 2 * Real.sin (τ / 2) * Real.sin (5 * τ / 2) =
      Real.cos (2 * τ) - Real.cos (3 * τ) := by
    have h := two_mul_sin_mul_sin (τ / 2) (5 * τ / 2)
    have hs : τ / 2 - 5 * τ / 2 = -(2 * τ) := by ring
    have ha : τ / 2 + 5 * τ / 2 = 3 * τ := by ring
    rw [hs, ha, Real.cos_neg] at h
    exact h
  calc
    Real.sin (τ / 2) * (5 * Real.sin (τ / 2) - 15 * Real.sin (3 * τ / 2) -
        4 * Real.sin (5 * τ / 2))
        = 5 / 2 * (2 * Real.sin (τ / 2) * Real.sin (τ / 2)) -
            15 / 2 * (2 * Real.sin (τ / 2) * Real.sin (3 * τ / 2)) -
            2 * (2 * Real.sin (τ / 2) * Real.sin (5 * τ / 2)) := by ring
    _ = 5 / 2 * (1 - Real.cos τ) - 15 / 2 * (Real.cos τ - Real.cos (2 * τ)) -
          2 * (Real.cos (2 * τ) - Real.cos (3 * τ)) := by rw [h1, h2, h3]
    _ = 5 / 2 - 10 * Real.cos τ + 11 / 2 * Real.cos (2 * τ) + 2 * Real.cos (3 * τ) := by ring

private lemma sin_half_poly6 (τ : ℝ) :
    Real.sin (τ / 2) * (20 * Real.sin (τ / 2) + 20 * Real.sin (3 * τ / 2) -
        11 * Real.sin (5 * τ / 2) + 5 * Real.sin (7 * τ / 2)) =
      10 - 31 / 2 * Real.cos (2 * τ) + 8 * Real.cos (3 * τ) - 5 / 2 * Real.cos (4 * τ) := by
  have h1 : 2 * Real.sin (τ / 2) * Real.sin (τ / 2) = 1 - Real.cos τ := by
    have h := two_mul_sin_mul_sin (τ / 2) (τ / 2)
    have h0 : τ / 2 - τ / 2 = 0 := by ring
    have ha : τ / 2 + τ / 2 = τ := by ring
    rw [h0, ha, Real.cos_zero] at h
    exact h
  have h2 : 2 * Real.sin (τ / 2) * Real.sin (3 * τ / 2) = Real.cos τ - Real.cos (2 * τ) := by
    have h := two_mul_sin_mul_sin (τ / 2) (3 * τ / 2)
    have hs : τ / 2 - 3 * τ / 2 = -τ := by ring
    have ha : τ / 2 + 3 * τ / 2 = 2 * τ := by ring
    rw [hs, ha, Real.cos_neg] at h
    exact h
  have h3 : 2 * Real.sin (τ / 2) * Real.sin (5 * τ / 2) =
      Real.cos (2 * τ) - Real.cos (3 * τ) := by
    have h := two_mul_sin_mul_sin (τ / 2) (5 * τ / 2)
    have hs : τ / 2 - 5 * τ / 2 = -(2 * τ) := by ring
    have ha : τ / 2 + 5 * τ / 2 = 3 * τ := by ring
    rw [hs, ha, Real.cos_neg] at h
    exact h
  have h4 : 2 * Real.sin (τ / 2) * Real.sin (7 * τ / 2) =
      Real.cos (3 * τ) - Real.cos (4 * τ) := by
    have h := two_mul_sin_mul_sin (τ / 2) (7 * τ / 2)
    have hs : τ / 2 - 7 * τ / 2 = -(3 * τ) := by ring
    have ha : τ / 2 + 7 * τ / 2 = 4 * τ := by ring
    rw [hs, ha, Real.cos_neg] at h
    exact h
  calc
    Real.sin (τ / 2) * (20 * Real.sin (τ / 2) + 20 * Real.sin (3 * τ / 2) -
        11 * Real.sin (5 * τ / 2) + 5 * Real.sin (7 * τ / 2))
        = 10 * (2 * Real.sin (τ / 2) * Real.sin (τ / 2)) +
            10 * (2 * Real.sin (τ / 2) * Real.sin (3 * τ / 2)) -
            11 / 2 * (2 * Real.sin (τ / 2) * Real.sin (5 * τ / 2)) +
            5 / 2 * (2 * Real.sin (τ / 2) * Real.sin (7 * τ / 2)) := by ring
    _ = 10 * (1 - Real.cos τ) + 10 * (Real.cos τ - Real.cos (2 * τ)) -
          11 / 2 * (Real.cos (2 * τ) - Real.cos (3 * τ)) +
          5 / 2 * (Real.cos (3 * τ) - Real.cos (4 * τ)) := by rw [h1, h2, h3, h4]
    _ = 10 - 31 / 2 * Real.cos (2 * τ) + 8 * Real.cos (3 * τ) - 5 / 2 * Real.cos (4 * τ) := by
          ring

private lemma sin_half_cos_sum (τ : ℝ) :
    Real.sin (τ / 2) * (15 * τ * Real.cos (τ / 2) + 15 * τ * Real.cos (3 * τ / 2)) =
      15 / 2 * τ * Real.sin (2 * τ) := by
  have hsum : Real.cos (τ / 2) + Real.cos (3 * τ / 2) = 2 * Real.cos τ * Real.cos (τ / 2) := by
    rw [Real.cos_add_cos]
    have h1 : (τ / 2 + 3 * τ / 2) / 2 = τ := by ring
    have h2 : (τ / 2 - 3 * τ / 2) / 2 = -(τ / 2) := by ring
    rw [h1, h2, Real.cos_neg]
  have hsin1 : 2 * Real.sin (τ / 2) * Real.cos (τ / 2) = Real.sin τ := by
    have h := (Real.sin_two_mul (τ / 2)).symm
    have harg : 2 * (τ / 2) = τ := by ring
    rwa [harg] at h
  have hsin2 : 2 * Real.sin τ * Real.cos τ = Real.sin (2 * τ) := (Real.sin_two_mul τ).symm
  calc
    Real.sin (τ / 2) * (15 * τ * Real.cos (τ / 2) + 15 * τ * Real.cos (3 * τ / 2))
        = 15 * τ * (Real.sin (τ / 2) * (Real.cos (τ / 2) + Real.cos (3 * τ / 2))) := by ring
    _ = 15 * τ * ((2 * Real.sin (τ / 2) * Real.cos (τ / 2)) * Real.cos τ) := by
          rw [hsum]
          ring
    _ = 15 / 2 * τ * (2 * Real.sin τ * Real.cos τ) := by
          rw [hsin1]
          ring
    _ = 15 / 2 * τ * Real.sin (2 * τ) := by rw [hsin2]

/-- Integer-harmonic form of `coeffA3` showing all half-angle products cancel into integer
harmonics $\cos\tau, \cos(2\tau), \cos(3\tau), \sin\tau, \sin(2\tau)$ plus the secular term
$\tau\sin(2\tau)$ when $y_0 > 0$. -/
theorem coeffA3_eq_harmonics {y₀ : ℝ} (hy₀ : 0 < y₀) (ε τ : ℝ) :
    coeffA3 y₀ ε τ =
      y₀ + ε * (Real.sin τ + Real.sin (2 * τ)) / (6 * y₀ ^ ((5 : ℝ) / 2)) +
        ε ^ 2 * (5 / 2 - 5 * Real.cos τ + 19 / 2 * Real.cos (2 * τ) -
          7 * Real.cos (3 * τ) - 15 / 2 * τ * Real.sin (2 * τ)) / (144 * y₀ ^ 6) := by
  rw [coeffA3_def]
  have hy6_ne : y₀ ^ 6 ≠ 0 := pow_ne_zero 6 hy₀.ne'
  have hy52_ne : y₀ ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hy₀ _).ne'
  have h72 : y₀ ^ ((7 : ℝ) / 2) = y₀ ^ 6 * (y₀ ^ ((5 : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg hy₀.le, ← Real.rpow_natCast y₀ 6, ← Real.rpow_add hy₀]
    congr 1
    norm_num
  have hsplit :
      Real.sin (τ / 2) * (15 * τ * Real.cos (τ / 2) + 15 * τ * Real.cos (3 * τ / 2) +
          5 * Real.sin (τ / 2) - 15 * Real.sin (3 * τ / 2) - 4 * Real.sin (5 * τ / 2)) =
        Real.sin (τ / 2) * (15 * τ * Real.cos (τ / 2) + 15 * τ * Real.cos (3 * τ / 2)) +
          Real.sin (τ / 2) * (5 * Real.sin (τ / 2) - 15 * Real.sin (3 * τ / 2) -
            4 * Real.sin (5 * τ / 2)) := by
    ring
  have hsc : Real.cos τ * Real.sin τ = Real.sin (2 * τ) / 2 := by
    rw [Real.sin_two_mul]
    ring
  calc
    y₀ - ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ ((5 : ℝ) / 2)) +
        1 / (144 * y₀ ^ 6) * (5 * ε ^ 2 * Real.cos τ + 4 * ε ^ 2 * Real.cos (2 * τ) -
          9 * ε ^ 2 * Real.cos (3 * τ) - 24 * y₀ ^ ((7 : ℝ) / 2) * ε * Real.sin τ +
          48 * y₀ ^ ((7 : ℝ) / 2) * ε * Real.sin (2 * τ) -
          15 * ε ^ 2 * τ * Real.sin (2 * τ)) +
        ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ 6) *
          (15 * τ * Real.cos (τ / 2) + 15 * τ * Real.cos (3 * τ / 2) +
            5 * Real.sin (τ / 2) - 15 * Real.sin (3 * τ / 2) - 4 * Real.sin (5 * τ / 2))
      = y₀ - ε * (-Real.sin τ + Real.cos τ * Real.sin τ) / (3 * y₀ ^ ((5 : ℝ) / 2)) +
          1 / (144 * y₀ ^ 6) * (5 * ε ^ 2 * Real.cos τ + 4 * ε ^ 2 * Real.cos (2 * τ) -
            9 * ε ^ 2 * Real.cos (3 * τ) - 24 * y₀ ^ ((7 : ℝ) / 2) * ε * Real.sin τ +
            48 * y₀ ^ ((7 : ℝ) / 2) * ε * Real.sin (2 * τ) -
            15 * ε ^ 2 * τ * Real.sin (2 * τ)) +
          ε ^ 2 / (144 * y₀ ^ 6) *
            (Real.sin (τ / 2) * (15 * τ * Real.cos (τ / 2) + 15 * τ * Real.cos (3 * τ / 2) +
              5 * Real.sin (τ / 2) - 15 * Real.sin (3 * τ / 2) -
              4 * Real.sin (5 * τ / 2))) := by ring
    _ = y₀ - ε * (-Real.sin τ + Real.sin (2 * τ) / 2) / (3 * y₀ ^ ((5 : ℝ) / 2)) +
          1 / (144 * y₀ ^ 6) * (5 * ε ^ 2 * Real.cos τ + 4 * ε ^ 2 * Real.cos (2 * τ) -
            9 * ε ^ 2 * Real.cos (3 * τ) -
            24 * (y₀ ^ 6 * (y₀ ^ ((5 : ℝ) / 2))⁻¹) * ε * Real.sin τ +
            48 * (y₀ ^ 6 * (y₀ ^ ((5 : ℝ) / 2))⁻¹) * ε * Real.sin (2 * τ) -
            15 * ε ^ 2 * τ * Real.sin (2 * τ)) +
          ε ^ 2 / (144 * y₀ ^ 6) * (15 / 2 * τ * Real.sin (2 * τ) +
            (5 / 2 - 10 * Real.cos τ + 11 / 2 * Real.cos (2 * τ) +
              2 * Real.cos (3 * τ))) := by
          rw [hsplit, sin_half_cos_sum, sin_half_poly3, h72, hsc]
    _ = _ := by
          field_simp
          ring

/-- Integer-harmonic form of `coeffA5` eliminating all half-angle products. -/
theorem coeffA5_eq_harmonics (y₀ ε τ : ℝ) :
    coeffA5 y₀ ε τ =
      y₀ + ε * (Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ ((5 : ℝ) / 2)) +
        ε ^ 2 * (5 / 2 - 10 * Real.cos τ + 11 / 2 * Real.cos (2 * τ) + 2 * Real.cos (3 * τ) +
          15 / 2 * τ * Real.sin (2 * τ)) / (144 * y₀ ^ 6) := by
  rw [coeffA5_def]
  have hsplit :
      Real.sin (τ / 2) * (15 * τ * Real.cos (τ / 2) + 15 * τ * Real.cos (3 * τ / 2) +
          5 * Real.sin (τ / 2) - 15 * Real.sin (3 * τ / 2) - 4 * Real.sin (5 * τ / 2)) =
        Real.sin (τ / 2) * (15 * τ * Real.cos (τ / 2) + 15 * τ * Real.cos (3 * τ / 2)) +
          Real.sin (τ / 2) * (5 * Real.sin (τ / 2) - 15 * Real.sin (3 * τ / 2) -
            4 * Real.sin (5 * τ / 2)) := by
    ring
  have hsin2 : 2 * Real.sin τ * Real.cos τ = Real.sin (2 * τ) := (Real.sin_two_mul τ).symm
  calc
    y₀ - ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ ((5 : ℝ) / 2)) +
        ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ 6) *
          (15 * τ * Real.cos (τ / 2) + 15 * τ * Real.cos (3 * τ / 2) +
            5 * Real.sin (τ / 2) - 15 * Real.sin (3 * τ / 2) - 4 * Real.sin (5 * τ / 2))
      = y₀ - ε * (-Real.sin τ + Real.sin τ * Real.cos τ) / (3 * y₀ ^ ((5 : ℝ) / 2)) +
          ε ^ 2 / (144 * y₀ ^ 6) * (Real.sin (τ / 2) * (15 * τ * Real.cos (τ / 2) +
            15 * τ * Real.cos (3 * τ / 2) + 5 * Real.sin (τ / 2) -
            15 * Real.sin (3 * τ / 2) - 4 * Real.sin (5 * τ / 2))) := by ring
    _ = y₀ - ε * (-Real.sin τ + Real.sin τ * Real.cos τ) / (3 * y₀ ^ ((5 : ℝ) / 2)) +
          ε ^ 2 / (144 * y₀ ^ 6) * (15 / 2 * τ * Real.sin (2 * τ) +
            (5 / 2 - 10 * Real.cos τ + 11 / 2 * Real.cos (2 * τ) + 2 * Real.cos (3 * τ))) := by
          rw [hsplit, sin_half_cos_sum, sin_half_poly3]
    _ = _ := by
          rw [show Real.sin τ * Real.cos τ = Real.sin (2 * τ) / 2 by linarith]
          ring

/-- Integer-harmonic form of `coeffA6` eliminating all half-angle products. -/
theorem coeffA6_eq_harmonics (y₀ ε τ : ℝ) :
    coeffA6 y₀ ε τ =
      2 / (3 * y₀ ^ ((3 : ℝ) / 2)) -
        ε * (Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ 5) +
        ε ^ 2 * (10 - 31 / 2 * Real.cos (2 * τ) + 8 * Real.cos (3 * τ) -
          5 / 2 * Real.cos (4 * τ) - 15 / 2 * τ * Real.sin (2 * τ)) /
          (144 * y₀ ^ ((17 : ℝ) / 2)) := by
  rw [coeffA6_def]
  have hsplit :
      Real.sin (τ / 2) * (-15 * τ * Real.cos (τ / 2) - 15 * τ * Real.cos (3 * τ / 2) +
          20 * Real.sin (τ / 2) + 20 * Real.sin (3 * τ / 2) - 11 * Real.sin (5 * τ / 2) +
          5 * Real.sin (7 * τ / 2)) =
        -(Real.sin (τ / 2) * (15 * τ * Real.cos (τ / 2) + 15 * τ * Real.cos (3 * τ / 2))) +
          Real.sin (τ / 2) * (20 * Real.sin (τ / 2) + 20 * Real.sin (3 * τ / 2) -
            11 * Real.sin (5 * τ / 2) + 5 * Real.sin (7 * τ / 2)) := by
    ring
  have hsin2 : 2 * Real.sin τ * Real.cos τ = Real.sin (2 * τ) := (Real.sin_two_mul τ).symm
  calc
    2 / (3 * y₀ ^ ((3 : ℝ) / 2)) + ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ 5) +
        ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ ((17 : ℝ) / 2)) *
          (-15 * τ * Real.cos (τ / 2) - 15 * τ * Real.cos (3 * τ / 2) +
            20 * Real.sin (τ / 2) + 20 * Real.sin (3 * τ / 2) - 11 * Real.sin (5 * τ / 2) +
            5 * Real.sin (7 * τ / 2))
      = 2 / (3 * y₀ ^ ((3 : ℝ) / 2)) +
          ε * (-Real.sin τ + Real.sin τ * Real.cos τ) / (3 * y₀ ^ 5) +
          ε ^ 2 / (144 * y₀ ^ ((17 : ℝ) / 2)) *
            (-(Real.sin (τ / 2) * (15 * τ * Real.cos (τ / 2) + 15 * τ * Real.cos (3 * τ / 2))) +
              Real.sin (τ / 2) * (20 * Real.sin (τ / 2) + 20 * Real.sin (3 * τ / 2) -
                11 * Real.sin (5 * τ / 2) + 5 * Real.sin (7 * τ / 2))) := by
          rw [← hsplit]
          ring
    _ = _ := by
          rw [sin_half_cos_sum, sin_half_poly6,
            show Real.sin τ * Real.cos τ = Real.sin (2 * τ) / 2 by linarith]
          ring

/-! ### Order-$\varepsilon^2$ Conservation of `fullInvariant` -/

/-- Order-$\varepsilon$ component $I_1(z, p, \tau)$ of `fullInvariant`. -/
noncomputable def invariantOrder1 (y₀ z p τ : ℝ) : ℝ :=
  1 / 2 * Real.sin τ * z + 1 / 2 * Real.cos τ * p +
    (Real.sin τ + Real.sin (2 * τ)) / (6 * y₀ ^ ((5 : ℝ) / 2)) * z ^ 2 -
    (Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2)) * (z * p) +
    (Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ ((5 : ℝ) / 2)) * p ^ 2 -
    (Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ 5) * z ^ 3

/-- Order-$\varepsilon^2$ component $I_2(z, p, \tau)$ of `fullInvariant`. -/
noncomputable def invariantOrder2 (y₀ z p τ : ℝ) : ℝ :=
  (5 / 2 - 5 * Real.cos τ + 19 / 2 * Real.cos (2 * τ) - 7 * Real.cos (3 * τ) -
      15 / 2 * τ * Real.sin (2 * τ)) / (144 * y₀ ^ 6) * z ^ 2 -
    (30 * τ * Real.cos (2 * τ) + 20 * Real.sin τ - 7 * Real.sin (2 * τ) -
      12 * Real.sin (3 * τ)) / (288 * y₀ ^ 6) * (z * p) +
    (5 / 2 - 10 * Real.cos τ + 11 / 2 * Real.cos (2 * τ) + 2 * Real.cos (3 * τ) +
      15 / 2 * τ * Real.sin (2 * τ)) / (144 * y₀ ^ 6) * p ^ 2 +
    (10 - 31 / 2 * Real.cos (2 * τ) + 8 * Real.cos (3 * τ) - 5 / 2 * Real.cos (4 * τ) -
      15 / 2 * τ * Real.sin (2 * τ)) / (144 * y₀ ^ ((17 : ℝ) / 2)) * z ^ 3

/-- Exact $\varepsilon$-polynomial expansion of `fullInvariant` for $y_0 > 0$:
$$I(z, p, \tau) = I_0(z, p) + \varepsilon I_1(z, p, \tau) + \varepsilon^2 I_2(z, p, \tau).$$ -/
theorem fullInvariant_eq_order_expansion {y₀ : ℝ} (hy₀ : 0 < y₀) (ε z p τ : ℝ) :
    fullInvariant y₀ ε z p τ =
      unperturbedInvariant y₀ z p + ε * invariantOrder1 y₀ z p τ +
        ε ^ 2 * invariantOrder2 y₀ z p τ := by
  rw [fullInvariant_def, coeffA1_def, coeffA2_def, coeffA3_eq_harmonics hy₀, coeffA4_def,
    coeffA5_eq_harmonics, coeffA6_eq_harmonics, unperturbedInvariant_def, invariantOrder1,
    invariantOrder2]
  ring

/-- Second-order Taylor expansion of the parametric coupling $g(\tau) = y(\tau)^{-5/2}$
around $y(\tau) = y_0 + \varepsilon y_1(\tau) + \varepsilon^2 y_2(\tau)$:
$$g_{\mathrm{pert},2}(\tau) = y_0^{-5/2} - \frac{5}{2} \varepsilon y_0^{-7/2} y_1(\tau) +
  \varepsilon^2 \left(\frac{35}{8} y_0^{-9/2} y_1(\tau)^2 -
    \frac{5}{2} y_0^{-7/2} y_2(\tau)\right).$$ -/
noncomputable def pertCoupling2 (y₀ ε τ : ℝ) : ℝ :=
  y₀ ^ (-(5 : ℝ) / 2) - 5 / 2 * ε * y₀ ^ (-(7 : ℝ) / 2) * forcingPerturb1 y₀ τ +
    ε ^ 2 * (35 / 8 * y₀ ^ (-(9 : ℝ) / 2) * forcingPerturb1 y₀ τ ^ 2 -
      5 / 2 * y₀ ^ (-(7 : ℝ) / 2) * forcingPerturb2 y₀ τ)

/-- Exact $O(\varepsilon^3)$ residual factor in $\frac{d}{d\tau} I(z(\tau), p(\tau), \tau)$
along the second-order perturbative oscillator system. -/
noncomputable def invariantOrder3Residual (y₀ ε z p τ : ℝ) : ℝ :=
  let g₁ := -(5 / 2) * y₀ ^ (-(7 : ℝ) / 2) * forcingPerturb1 y₀ τ
  let g₂ := 35 / 8 * y₀ ^ (-(9 : ℝ) / 2) * forcingPerturb1 y₀ τ ^ 2 -
    5 / 2 * y₀ ^ (-(7 : ℝ) / 2) * forcingPerturb2 y₀ τ
  let dpI₁ := 1 / 2 * Real.cos τ - (Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2)) * z +
    2 * (Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ ((5 : ℝ) / 2)) * p
  let dpI₂ := -(30 * τ * Real.cos (2 * τ) + 20 * Real.sin τ - 7 * Real.sin (2 * τ) -
      12 * Real.sin (3 * τ)) / (288 * y₀ ^ 6) * z +
    2 * (5 / 2 - 10 * Real.cos τ + 11 / 2 * Real.cos (2 * τ) + 2 * Real.cos (3 * τ) +
      15 / 2 * τ * Real.sin (2 * τ)) / (144 * y₀ ^ 6) * p
  (0 : ℝ) - z ^ 2 * (g₁ * dpI₂ + g₂ * dpI₁ + ε * g₂ * dpI₂)

private lemma hasDerivAt_cos_mul' (k τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (k * t)) (-k * Real.sin (k * τ)) τ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k τ := by
    simpa using (hasDerivAt_id τ).const_mul k
  exact ((Real.hasDerivAt_cos (k * τ)).comp τ hlin).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul' (k τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (k * t)) (k * Real.cos (k * τ)) τ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k τ := by
    simpa using (hasDerivAt_id τ).const_mul k
  exact ((Real.hasDerivAt_sin (k * τ)).comp τ hlin).congr_deriv (by ring)

private lemma hasDerivAt_tau_sin_two' (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.sin (2 * t))
      (Real.sin (2 * τ) + 2 * τ * Real.cos (2 * τ)) τ :=
  ((hasDerivAt_id τ).mul (hasDerivAt_sin_mul' 2 τ)).congr_deriv (by simp; ring)

private lemma hasDerivAt_tau_cos_two' (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.cos (2 * t))
      (Real.cos (2 * τ) - 2 * τ * Real.sin (2 * τ)) τ :=
  ((hasDerivAt_id τ).mul (hasDerivAt_cos_mul' 2 τ)).congr_deriv (by simp; ring)

private lemma rpow_prod_inv_laws {y₀ : ℝ} (hy₀ : 0 < y₀) :
    y₀ ^ (-(5 : ℝ) / 2) * (y₀ ^ ((5 : ℝ) / 2))⁻¹ = (y₀ ^ 5)⁻¹ ∧
      y₀ ^ (-(7 : ℝ) / 2) * (y₀ ^ ((5 : ℝ) / 2))⁻¹ = (y₀ ^ 6)⁻¹ ∧
      y₀ * y₀ ^ (-(7 : ℝ) / 2) = (y₀ ^ ((5 : ℝ) / 2))⁻¹ ∧
      y₀ ^ (-(9 : ℝ) / 2) * y₀ * (y₀ ^ ((5 : ℝ) / 2))⁻¹ * (y₀ ^ ((5 : ℝ) / 2))⁻¹ =
        (y₀ ^ ((17 : ℝ) / 2))⁻¹ ∧
      y₀ ^ (-(7 : ℝ) / 2) * (y₀ ^ 6)⁻¹ * y₀ = (y₀ ^ ((17 : ℝ) / 2))⁻¹ ∧
      y₀ ^ (-(7 : ℝ) / 2) * (y₀ ^ ((5 : ℝ) / 2))⁻¹ * (y₀ ^ ((5 : ℝ) / 2))⁻¹ =
        (y₀ ^ ((17 : ℝ) / 2))⁻¹ ∧
      y₀ ^ ((5 : ℝ) / 2) * y₀ ^ 6 = y₀ ^ ((17 : ℝ) / 2) := by
  have h52 : y₀ ^ (-(5 : ℝ) / 2) = y₀ ^ (-((5 : ℝ) / 2)) := by congr 1; ring
  have h2 : y₀ ^ (-(5 : ℝ) / 2) * (y₀ ^ ((5 : ℝ) / 2))⁻¹ = (y₀ ^ 5)⁻¹ := by
    rw [h52, ← Real.rpow_neg hy₀.le, ← Real.rpow_add hy₀,
      show -((5 : ℝ) / 2) + -((5 : ℝ) / 2) = -(5 : ℝ) by ring, Real.rpow_neg hy₀.le,
      show (5 : ℝ) = (5 : ℕ) from rfl, Real.rpow_natCast]
  have h3 : y₀ ^ (-(7 : ℝ) / 2) * (y₀ ^ ((5 : ℝ) / 2))⁻¹ = (y₀ ^ 6)⁻¹ := by
    rw [← Real.rpow_neg hy₀.le, show -(7 : ℝ) / 2 = -((7 : ℝ) / 2) by ring, ← Real.rpow_add hy₀,
      show -((7 : ℝ) / 2) + -((5 : ℝ) / 2) = -(6 : ℝ) by ring, Real.rpow_neg hy₀.le,
      show (6 : ℝ) = (6 : ℕ) from rfl, Real.rpow_natCast]
  have h4 : y₀ * y₀ ^ (-(7 : ℝ) / 2) = (y₀ ^ ((5 : ℝ) / 2))⁻¹ := by
    calc
      y₀ * y₀ ^ (-(7 : ℝ) / 2) = y₀ ^ (1 : ℝ) * y₀ ^ (-(7 : ℝ) / 2) := by rw [Real.rpow_one]
      _ = y₀ ^ ((1 : ℝ) + -(7 : ℝ) / 2) := by rw [← Real.rpow_add hy₀]
      _ = y₀ ^ (-((5 : ℝ) / 2)) := by congr 1; ring
      _ = (y₀ ^ ((5 : ℝ) / 2))⁻¹ := Real.rpow_neg hy₀.le _
  have h5 : y₀ ^ (-(9 : ℝ) / 2) * y₀ * (y₀ ^ ((5 : ℝ) / 2))⁻¹ * (y₀ ^ ((5 : ℝ) / 2))⁻¹ =
      (y₀ ^ ((17 : ℝ) / 2))⁻¹ := by
    calc
      y₀ ^ (-(9 : ℝ) / 2) * y₀ * (y₀ ^ ((5 : ℝ) / 2))⁻¹ * (y₀ ^ ((5 : ℝ) / 2))⁻¹
          = y₀ ^ (-(9 : ℝ) / 2) * y₀ ^ (1 : ℝ) *
              y₀ ^ (-((5 : ℝ) / 2)) * y₀ ^ (-((5 : ℝ) / 2)) := by
              rw [Real.rpow_one, Real.rpow_neg hy₀.le]
      _ = y₀ ^ (-(9 : ℝ) / 2 + 1 + -((5 : ℝ) / 2) + -((5 : ℝ) / 2)) := by
            rw [← Real.rpow_add hy₀, ← Real.rpow_add hy₀, ← Real.rpow_add hy₀]
      _ = y₀ ^ (-((17 : ℝ) / 2)) := by congr 1; ring
      _ = (y₀ ^ ((17 : ℝ) / 2))⁻¹ := Real.rpow_neg hy₀.le _
  have h6 : y₀ ^ (-(7 : ℝ) / 2) * (y₀ ^ 6)⁻¹ * y₀ = (y₀ ^ ((17 : ℝ) / 2))⁻¹ := by
    calc
      y₀ ^ (-(7 : ℝ) / 2) * (y₀ ^ 6)⁻¹ * y₀
          = y₀ ^ (-(7 : ℝ) / 2) * y₀ ^ (-(6 : ℝ)) * y₀ ^ (1 : ℝ) := by
              rw [Real.rpow_one, Real.rpow_neg hy₀.le, show (6 : ℝ) = (6 : ℕ) from rfl,
                Real.rpow_natCast]
      _ = y₀ ^ (-(7 : ℝ) / 2 + -(6 : ℝ) + 1) := by
            rw [← Real.rpow_add hy₀, ← Real.rpow_add hy₀]
      _ = y₀ ^ (-((17 : ℝ) / 2)) := by congr 1; ring
      _ = (y₀ ^ ((17 : ℝ) / 2))⁻¹ := Real.rpow_neg hy₀.le _
  have h7 : y₀ ^ (-(7 : ℝ) / 2) * (y₀ ^ ((5 : ℝ) / 2))⁻¹ * (y₀ ^ ((5 : ℝ) / 2))⁻¹ =
      (y₀ ^ ((17 : ℝ) / 2))⁻¹ := by
    calc
      y₀ ^ (-(7 : ℝ) / 2) * (y₀ ^ ((5 : ℝ) / 2))⁻¹ * (y₀ ^ ((5 : ℝ) / 2))⁻¹
          = y₀ ^ (-(7 : ℝ) / 2) * y₀ ^ (-((5 : ℝ) / 2)) * y₀ ^ (-((5 : ℝ) / 2)) := by
              rw [Real.rpow_neg hy₀.le]
      _ = y₀ ^ (-(7 : ℝ) / 2 + -((5 : ℝ) / 2) + -((5 : ℝ) / 2)) := by
            rw [← Real.rpow_add hy₀, ← Real.rpow_add hy₀]
      _ = y₀ ^ (-((17 : ℝ) / 2)) := by congr 1; ring
      _ = (y₀ ^ ((17 : ℝ) / 2))⁻¹ := Real.rpow_neg hy₀.le _
  have h8 : y₀ ^ ((5 : ℝ) / 2) * y₀ ^ 6 = y₀ ^ ((17 : ℝ) / 2) := by
    rw [← Real.rpow_natCast y₀ 6, ← Real.rpow_add hy₀]
    congr 1
    norm_num
  exact ⟨h2, h3, h4, h5, h6, h7, h8⟩

private lemma hasDerivAt_invariantOrder1 {y₀ ε : ℝ}
    {z p : ℝ → ℝ} (τ : ℝ) (hz : HasDerivAt z (p τ) τ)
    (hp : HasDerivAt p (-z τ - pertCoupling2 y₀ ε τ * z τ ^ 2) τ) :
    HasDerivAt (fun t ↦ invariantOrder1 y₀ (z t) (p t) t)
      ((1 / 2 * Real.cos τ * z τ + 1 / 2 * Real.sin τ * p τ -
          1 / 2 * Real.sin τ * p τ +
          1 / 2 * Real.cos τ * (-z τ - y₀ ^ (-(5 : ℝ) / 2) * z τ ^ 2) +
          ((Real.cos τ + 2 * Real.cos (2 * τ)) / (6 * y₀ ^ ((5 : ℝ) / 2)) * z τ ^ 2 +
            (Real.sin τ + Real.sin (2 * τ)) / (6 * y₀ ^ ((5 : ℝ) / 2)) * (2 * z τ * p τ)) -
          (((-Real.sin τ + 2 * Real.sin (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2))) * (z τ * p τ) +
            (Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2)) *
              (p τ ^ 2 + z τ * (-z τ - y₀ ^ (-(5 : ℝ) / 2) * z τ ^ 2))) +
          ((Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2)) * p τ ^ 2 +
            (Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ ((5 : ℝ) / 2)) *
              (2 * p τ * (-z τ - y₀ ^ (-(5 : ℝ) / 2) * z τ ^ 2))) -
          ((Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ 5) * z τ ^ 3 +
            (Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ 5) * (3 * z τ ^ 2 * p τ))) +
        (1 / 2 * Real.cos τ -
            (Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2)) * z τ +
            2 * (Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ ((5 : ℝ) / 2)) * p τ) *
          (-(pertCoupling2 y₀ ε τ - y₀ ^ (-(5 : ℝ) / 2)) * z τ ^ 2)) τ := by
  have hz2 : HasDerivAt (fun t ↦ z t ^ 2) (2 * z τ * p τ) τ :=
    (hz.pow 2).congr_deriv (by simp)
  have hz3 : HasDerivAt (fun t ↦ z t ^ 3) (3 * z τ ^ 2 * p τ) τ :=
    (hz.pow 3).congr_deriv (by simp)
  have hp2 : HasDerivAt (fun t ↦ p t ^ 2)
      (2 * p τ * (-z τ - pertCoupling2 y₀ ε τ * z τ ^ 2)) τ :=
    (hp.pow 2).congr_deriv (by simp)
  have hzp : HasDerivAt (fun t ↦ z t * p t)
      (p τ ^ 2 + z τ * (-z τ - pertCoupling2 y₀ ε τ * z τ ^ 2)) τ :=
    (hz.mul hp).congr_deriv (by simp; ring)
  have h1 := ((Real.hasDerivAt_sin τ).const_mul (1 / 2 : ℝ)).mul hz
  have h2 := ((Real.hasDerivAt_cos τ).const_mul (1 / 2 : ℝ)).mul hp
  have h3 := ((((Real.hasDerivAt_sin τ).add (hasDerivAt_sin_mul' 2 τ)).div_const
    (6 * y₀ ^ ((5 : ℝ) / 2)))).mul hz2
  have h4 := ((((Real.hasDerivAt_cos τ).sub (hasDerivAt_cos_mul' 2 τ)).div_const
    (3 * y₀ ^ ((5 : ℝ) / 2)))).mul hzp
  have h5 := ((((Real.hasDerivAt_sin τ).sub
    ((hasDerivAt_sin_mul' 2 τ).div_const 2)).div_const
    (3 * y₀ ^ ((5 : ℝ) / 2)))).mul hp2
  have h6 := ((((Real.hasDerivAt_sin τ).sub
    ((hasDerivAt_sin_mul' 2 τ).div_const 2)).div_const
    (3 * y₀ ^ 5))).mul hz3
  have hraw := ((((h1.add h2).add h3).sub h4).add h5).sub h6
  refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [invariantOrder1]
    dsimp
  · dsimp
    ring

private lemma hasDerivAt_invariantOrder2 {y₀ ε : ℝ}
    {z p : ℝ → ℝ} (τ : ℝ) (hz : HasDerivAt z (p τ) τ)
    (hp : HasDerivAt p (-z τ - pertCoupling2 y₀ ε τ * z τ ^ 2) τ) :
    HasDerivAt (fun t ↦ invariantOrder2 y₀ (z t) (p t) t)
      (((5 * Real.sin τ - 19 * Real.sin (2 * τ) + 21 * Real.sin (3 * τ) -
            15 / 2 * Real.sin (2 * τ) - 15 * τ * Real.cos (2 * τ)) / (144 * y₀ ^ 6) * z τ ^ 2 +
          (5 / 2 - 5 * Real.cos τ + 19 / 2 * Real.cos (2 * τ) - 7 * Real.cos (3 * τ) -
            15 / 2 * τ * Real.sin (2 * τ)) / (144 * y₀ ^ 6) * (2 * z τ * p τ) -
          ((30 * Real.cos (2 * τ) - 60 * τ * Real.sin (2 * τ) + 20 * Real.cos τ -
              14 * Real.cos (2 * τ) - 36 * Real.cos (3 * τ)) / (288 * y₀ ^ 6) * (z τ * p τ) +
            (30 * τ * Real.cos (2 * τ) + 20 * Real.sin τ - 7 * Real.sin (2 * τ) -
              12 * Real.sin (3 * τ)) / (288 * y₀ ^ 6) *
              (p τ ^ 2 + z τ * (-z τ - y₀ ^ (-(5 : ℝ) / 2) * z τ ^ 2))) +
          ((10 * Real.sin τ - 11 * Real.sin (2 * τ) - 6 * Real.sin (3 * τ) +
              15 / 2 * Real.sin (2 * τ) + 15 * τ * Real.cos (2 * τ)) / (144 * y₀ ^ 6) * p τ ^ 2 +
            (5 / 2 - 10 * Real.cos τ + 11 / 2 * Real.cos (2 * τ) + 2 * Real.cos (3 * τ) +
              15 / 2 * τ * Real.sin (2 * τ)) / (144 * y₀ ^ 6) *
              (2 * p τ * (-z τ - y₀ ^ (-(5 : ℝ) / 2) * z τ ^ 2))) +
          ((31 * Real.sin (2 * τ) - 24 * Real.sin (3 * τ) + 10 * Real.sin (4 * τ) -
              15 / 2 * Real.sin (2 * τ) - 15 * τ * Real.cos (2 * τ)) /
              (144 * y₀ ^ ((17 : ℝ) / 2)) * z τ ^ 3 +
            (10 - 31 / 2 * Real.cos (2 * τ) + 8 * Real.cos (3 * τ) - 5 / 2 * Real.cos (4 * τ) -
              15 / 2 * τ * Real.sin (2 * τ)) / (144 * y₀ ^ ((17 : ℝ) / 2)) *
              (3 * z τ ^ 2 * p τ))) +
        (-(30 * τ * Real.cos (2 * τ) + 20 * Real.sin τ - 7 * Real.sin (2 * τ) -
              12 * Real.sin (3 * τ)) / (288 * y₀ ^ 6) * z τ +
            2 * (5 / 2 - 10 * Real.cos τ + 11 / 2 * Real.cos (2 * τ) + 2 * Real.cos (3 * τ) +
              15 / 2 * τ * Real.sin (2 * τ)) / (144 * y₀ ^ 6) * p τ) *
          (-(pertCoupling2 y₀ ε τ - y₀ ^ (-(5 : ℝ) / 2)) * z τ ^ 2)) τ := by
  have hz2 : HasDerivAt (fun t ↦ z t ^ 2) (2 * z τ * p τ) τ :=
    (hz.pow 2).congr_deriv (by simp)
  have hz3 : HasDerivAt (fun t ↦ z t ^ 3) (3 * z τ ^ 2 * p τ) τ :=
    (hz.pow 3).congr_deriv (by simp)
  have hp2 : HasDerivAt (fun t ↦ p t ^ 2)
      (2 * p τ * (-z τ - pertCoupling2 y₀ ε τ * z τ ^ 2)) τ :=
    (hp.pow 2).congr_deriv (by simp)
  have hzp : HasDerivAt (fun t ↦ z t * p t)
      (p τ ^ 2 + z τ * (-z τ - pertCoupling2 y₀ ε τ * z τ ^ 2)) τ :=
    (hz.mul hp).congr_deriv (by simp; ring)
  have hc1 := ((((hasDerivAt_const τ (5 / 2 : ℝ)).sub
    ((Real.hasDerivAt_cos τ).const_mul 5)).add
    ((hasDerivAt_cos_mul' 2 τ).const_mul (19 / 2))).sub
    ((hasDerivAt_cos_mul' 3 τ).const_mul 7)).sub
    ((hasDerivAt_tau_sin_two' τ).const_mul (15 / 2))
  have hc1' := hc1.div_const (144 * y₀ ^ 6)
  have hc2 := ((((hasDerivAt_tau_cos_two' τ).const_mul 30).add
    ((Real.hasDerivAt_sin τ).const_mul 20)).sub
    ((hasDerivAt_sin_mul' 2 τ).const_mul 7)).sub
    ((hasDerivAt_sin_mul' 3 τ).const_mul 12)
  have hc2' := hc2.div_const (288 * y₀ ^ 6)
  have hc3 := ((((hasDerivAt_const τ (5 / 2 : ℝ)).sub
    ((Real.hasDerivAt_cos τ).const_mul 10)).add
    ((hasDerivAt_cos_mul' 2 τ).const_mul (11 / 2))).add
    ((hasDerivAt_cos_mul' 3 τ).const_mul 2)).add
    ((hasDerivAt_tau_sin_two' τ).const_mul (15 / 2))
  have hc3' := hc3.div_const (144 * y₀ ^ 6)
  have hc4 := ((((hasDerivAt_const τ (10 : ℝ)).sub
    ((hasDerivAt_cos_mul' 2 τ).const_mul (31 / 2))).add
    ((hasDerivAt_cos_mul' 3 τ).const_mul 8)).sub
    ((hasDerivAt_cos_mul' 4 τ).const_mul (5 / 2))).sub
    ((hasDerivAt_tau_sin_two' τ).const_mul (15 / 2))
  have hc4' := hc4.div_const (144 * y₀ ^ ((17 : ℝ) / 2))
  have h1 := hc1'.mul hz2
  have h2 := hc2'.mul hzp
  have h3 := hc3'.mul hp2
  have h4 := hc4'.mul hz3
  have hraw := ((h1.sub h2).add h3).add h4
  refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [invariantOrder2]
    dsimp
    ring
  · dsimp
    ring

private lemma order0_deriv_eq_zero {y₀ : ℝ} (hy₀ : 0 < y₀) (z p : ℝ) :
    2 * y₀ * p * (-z - y₀ ^ (-(5 : ℝ) / 2) * z ^ 2) + 2 * y₀ * z * p +
      2 * (3 * z ^ 2 * p) / (3 * y₀ ^ ((3 : ℝ) / 2)) = 0 := by
  have hy32_ne : y₀ ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hy₀ _).ne'
  have hr1 : y₀ * y₀ ^ (-(5 : ℝ) / 2) = (y₀ ^ ((3 : ℝ) / 2))⁻¹ := by
    calc
      y₀ * y₀ ^ (-(5 : ℝ) / 2) = y₀ ^ (1 : ℝ) * y₀ ^ (-(5 : ℝ) / 2) := by rw [Real.rpow_one]
      _ = y₀ ^ ((1 : ℝ) + -(5 : ℝ) / 2) := by rw [← Real.rpow_add hy₀]
      _ = y₀ ^ (-((3 : ℝ) / 2)) := by congr 1; ring
      _ = (y₀ ^ ((3 : ℝ) / 2))⁻¹ := Real.rpow_neg hy₀.le _
  calc
    2 * y₀ * p * (-z - y₀ ^ (-(5 : ℝ) / 2) * z ^ 2) + 2 * y₀ * z * p +
        2 * (3 * z ^ 2 * p) / (3 * y₀ ^ ((3 : ℝ) / 2))
      = -2 * y₀ * p * z - 2 * (y₀ * y₀ ^ (-(5 : ℝ) / 2)) * p * z ^ 2 +
          2 * y₀ * z * p + 2 * (3 * z ^ 2 * p) / (3 * y₀ ^ ((3 : ℝ) / 2)) := by ring
    _ = -2 * y₀ * p * z - 2 * (y₀ ^ ((3 : ℝ) / 2))⁻¹ * p * z ^ 2 +
          2 * y₀ * z * p + 2 * (3 * z ^ 2 * p) / (3 * y₀ ^ ((3 : ℝ) / 2)) := by rw [hr1]
    _ = 0 := by
          field_simp
          ring

private lemma order1_deriv_eq_zero {y₀ : ℝ} (hy₀ : 0 < y₀) (z p τ : ℝ) :
    (1 / 2 * Real.cos τ * z + 1 / 2 * Real.sin τ * p - 1 / 2 * Real.sin τ * p +
        1 / 2 * Real.cos τ * (-z - y₀ ^ (-(5 : ℝ) / 2) * z ^ 2) +
        ((Real.cos τ + 2 * Real.cos (2 * τ)) / (6 * y₀ ^ ((5 : ℝ) / 2)) * z ^ 2 +
          (Real.sin τ + Real.sin (2 * τ)) / (6 * y₀ ^ ((5 : ℝ) / 2)) * (2 * z * p)) -
        (((-Real.sin τ + 2 * Real.sin (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2))) * (z * p) +
          (Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2)) *
            (p ^ 2 + z * (-z - y₀ ^ (-(5 : ℝ) / 2) * z ^ 2))) +
        ((Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2)) * p ^ 2 +
          (Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ ((5 : ℝ) / 2)) *
            (2 * p * (-z - y₀ ^ (-(5 : ℝ) / 2) * z ^ 2))) -
        ((Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ 5) * z ^ 3 +
          (Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ 5) * (3 * z ^ 2 * p))) -
      2 * y₀ * p * (-(5 / 2) * y₀ ^ (-(7 : ℝ) / 2) * forcingPerturb1 y₀ τ) * z ^ 2 = 0 := by
  obtain ⟨r2, _, r4, _, _, _, _⟩ := rpow_prod_inv_laws hy₀
  have hy52_ne : y₀ ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hy₀ _).ne'
  have hy5_ne : y₀ ^ 5 ≠ 0 := pow_ne_zero 5 hy₀.ne'
  rw [forcingPerturb1_def]
  have hr0 : 1 / 2 * Real.cos τ * (-z - y₀ ^ (-(5 : ℝ) / 2) * z ^ 2) =
      -(1 / 2) * Real.cos τ * z - 1 / 2 * Real.cos τ * y₀ ^ (-(5 : ℝ) / 2) * z ^ 2 := by ring
  have hr2a : (Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2)) *
      (p ^ 2 + z * (-z - y₀ ^ (-(5 : ℝ) / 2) * z ^ 2)) =
      (Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2)) * p ^ 2 -
        (Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2)) * z ^ 2 -
        (Real.cos τ - Real.cos (2 * τ)) / 3 * (y₀ ^ (-(5 : ℝ) / 2) * (y₀ ^ ((5 : ℝ) / 2))⁻¹) *
          z ^ 3 := by
    ring
  have hr2b : (Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ ((5 : ℝ) / 2)) *
      (2 * p * (-z - y₀ ^ (-(5 : ℝ) / 2) * z ^ 2)) =
      -2 * (Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ ((5 : ℝ) / 2)) * (z * p) -
        2 * (Real.sin τ - Real.sin (2 * τ) / 2) / 3 *
          (y₀ ^ (-(5 : ℝ) / 2) * (y₀ ^ ((5 : ℝ) / 2))⁻¹) * (p * z ^ 2) := by
    ring
  have hr4a : 2 * y₀ * p * (-(5 / 2) * y₀ ^ (-(7 : ℝ) / 2) *
      ((Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ ((5 : ℝ) / 2)))) * z ^ 2 =
      -5 / 3 * (y₀ * y₀ ^ (-(7 : ℝ) / 2)) * (y₀ ^ ((5 : ℝ) / 2))⁻¹ *
        (Real.sin τ - Real.sin (2 * τ) / 2) * (p * z ^ 2) := by
    ring
  have hy52_inv : y₀ ^ (-(5 : ℝ) / 2) = (y₀ ^ ((5 : ℝ) / 2))⁻¹ := by
    rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by ring, Real.rpow_neg hy₀.le]
  have hy5_eq : y₀ ^ (5 : ℕ) = (y₀ ^ ((5 : ℝ) / 2)) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hy₀.le]
    norm_num
  rw [hr0, hr2a, hr2b, hr4a, r2, r4, hy52_inv, hy5_eq]
  have hsin2 : Real.sin (2 * τ) = 2 * Real.sin τ * Real.cos τ := Real.sin_two_mul τ
  have hcos2 : Real.cos (2 * τ) = 2 * Real.cos τ ^ 2 - 1 := Real.cos_two_mul τ
  have hcos_eq : Real.cos τ ^ 2 = 1 - Real.sin τ ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq τ]
  rw [hsin2, hcos2]
  field_simp
  rw [hcos_eq]
  ring

private lemma order2_deriv_eq_zero {y₀ : ℝ} (hy₀ : 0 < y₀) (z p τ : ℝ) :
    ((5 * Real.sin τ - 19 * Real.sin (2 * τ) + 21 * Real.sin (3 * τ) -
          15 / 2 * Real.sin (2 * τ) - 15 * τ * Real.cos (2 * τ)) / (144 * y₀ ^ 6) * z ^ 2 +
        (5 / 2 - 5 * Real.cos τ + 19 / 2 * Real.cos (2 * τ) - 7 * Real.cos (3 * τ) -
          15 / 2 * τ * Real.sin (2 * τ)) / (144 * y₀ ^ 6) * (2 * z * p) -
        ((30 * Real.cos (2 * τ) - 60 * τ * Real.sin (2 * τ) + 20 * Real.cos τ -
            14 * Real.cos (2 * τ) - 36 * Real.cos (3 * τ)) / (288 * y₀ ^ 6) * (z * p) +
          (30 * τ * Real.cos (2 * τ) + 20 * Real.sin τ - 7 * Real.sin (2 * τ) -
            12 * Real.sin (3 * τ)) / (288 * y₀ ^ 6) *
            (p ^ 2 + z * (-z - y₀ ^ (-(5 : ℝ) / 2) * z ^ 2))) +
        ((10 * Real.sin τ - 11 * Real.sin (2 * τ) - 6 * Real.sin (3 * τ) +
            15 / 2 * Real.sin (2 * τ) + 15 * τ * Real.cos (2 * τ)) / (144 * y₀ ^ 6) * p ^ 2 +
          (5 / 2 - 10 * Real.cos τ + 11 / 2 * Real.cos (2 * τ) + 2 * Real.cos (3 * τ) +
            15 / 2 * τ * Real.sin (2 * τ)) / (144 * y₀ ^ 6) *
            (2 * p * (-z - y₀ ^ (-(5 : ℝ) / 2) * z ^ 2))) +
        ((31 * Real.sin (2 * τ) - 24 * Real.sin (3 * τ) + 10 * Real.sin (4 * τ) -
            15 / 2 * Real.sin (2 * τ) - 15 * τ * Real.cos (2 * τ)) /
            (144 * y₀ ^ ((17 : ℝ) / 2)) * z ^ 3 +
          (10 - 31 / 2 * Real.cos (2 * τ) + 8 * Real.cos (3 * τ) - 5 / 2 * Real.cos (4 * τ) -
            15 / 2 * τ * Real.sin (2 * τ)) / (144 * y₀ ^ ((17 : ℝ) / 2)) * (3 * z ^ 2 * p))) -
      (1 / 2 * Real.cos τ -
          (Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2)) * z +
          2 * (Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ ((5 : ℝ) / 2)) * p) *
        (-(5 / 2) * y₀ ^ (-(7 : ℝ) / 2) * forcingPerturb1 y₀ τ * z ^ 2) -
      2 * y₀ * p *
        (35 / 8 * y₀ ^ (-(9 : ℝ) / 2) * forcingPerturb1 y₀ τ ^ 2 -
          5 / 2 * y₀ ^ (-(7 : ℝ) / 2) * forcingPerturb2 y₀ τ) *
        z ^ 2 = 0 := by
  obtain ⟨_, r3, _, r5, r6, r7, r8⟩ := rpow_prod_inv_laws hy₀
  rw [forcingPerturb1_def, forcingPerturb2_def, forcingPerturb2Osc_def]
  have hy52_inv : y₀ ^ (-(5 : ℝ) / 2) = (y₀ ^ ((5 : ℝ) / 2))⁻¹ := by
    rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by ring, Real.rpow_neg hy₀.le]
  have h17_inv1 : (y₀ ^ ((5 : ℝ) / 2))⁻¹ * (y₀ ^ 6)⁻¹ = (y₀ ^ ((17 : ℝ) / 2))⁻¹ := by
    rw [← r8, mul_inv]
  have hsplit_pow :
      ((5 * Real.sin τ - 19 * Real.sin (2 * τ) + 21 * Real.sin (3 * τ) -
            15 / 2 * Real.sin (2 * τ) - 15 * τ * Real.cos (2 * τ)) / (144 * y₀ ^ 6) * z ^ 2 +
          (5 / 2 - 5 * Real.cos τ + 19 / 2 * Real.cos (2 * τ) - 7 * Real.cos (3 * τ) -
            15 / 2 * τ * Real.sin (2 * τ)) / (144 * y₀ ^ 6) * (2 * z * p) -
          ((30 * Real.cos (2 * τ) - 60 * τ * Real.sin (2 * τ) + 20 * Real.cos τ -
              14 * Real.cos (2 * τ) - 36 * Real.cos (3 * τ)) / (288 * y₀ ^ 6) * (z * p) +
            (30 * τ * Real.cos (2 * τ) + 20 * Real.sin τ - 7 * Real.sin (2 * τ) -
              12 * Real.sin (3 * τ)) / (288 * y₀ ^ 6) *
              (p ^ 2 + z * (-z - y₀ ^ (-(5 : ℝ) / 2) * z ^ 2))) +
          ((10 * Real.sin τ - 11 * Real.sin (2 * τ) - 6 * Real.sin (3 * τ) +
              15 / 2 * Real.sin (2 * τ) + 15 * τ * Real.cos (2 * τ)) / (144 * y₀ ^ 6) * p ^ 2 +
            (5 / 2 - 10 * Real.cos τ + 11 / 2 * Real.cos (2 * τ) + 2 * Real.cos (3 * τ) +
              15 / 2 * τ * Real.sin (2 * τ)) / (144 * y₀ ^ 6) *
              (2 * p * (-z - y₀ ^ (-(5 : ℝ) / 2) * z ^ 2))) +
          ((31 * Real.sin (2 * τ) - 24 * Real.sin (3 * τ) + 10 * Real.sin (4 * τ) -
              15 / 2 * Real.sin (2 * τ) - 15 * τ * Real.cos (2 * τ)) /
              (144 * y₀ ^ ((17 : ℝ) / 2)) * z ^ 3 +
            (10 - 31 / 2 * Real.cos (2 * τ) + 8 * Real.cos (3 * τ) - 5 / 2 * Real.cos (4 * τ) -
              15 / 2 * τ * Real.sin (2 * τ)) / (144 * y₀ ^ ((17 : ℝ) / 2)) * (3 * z ^ 2 * p))) -
        (1 / 2 * Real.cos τ -
            (Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2)) * z +
            2 * (Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ ((5 : ℝ) / 2)) * p) *
          (-(5 / 2) * y₀ ^ (-(7 : ℝ) / 2) *
            ((Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ ((5 : ℝ) / 2))) * z ^ 2) -
        2 * y₀ * p *
          (35 / 8 * y₀ ^ (-(9 : ℝ) / 2) *
              ((Real.sin τ - Real.sin (2 * τ) / 2) / (3 * y₀ ^ ((5 : ℝ) / 2))) ^ 2 -
            5 / 2 * y₀ ^ (-(7 : ℝ) / 2) *
              ((5 - 20 * Real.cos τ + 11 * Real.cos (2 * τ) + 4 * Real.cos (3 * τ)) /
                  (288 * y₀ ^ 6) +
                5 * τ * Real.sin (2 * τ) / (96 * y₀ ^ 6))) *
          z ^ 2
      = ((5 * Real.sin τ - 19 * Real.sin (2 * τ) + 21 * Real.sin (3 * τ) -
              15 / 2 * Real.sin (2 * τ) - 15 * τ * Real.cos (2 * τ)) / 144 * z ^ 2 +
            (5 / 2 - 5 * Real.cos τ + 19 / 2 * Real.cos (2 * τ) - 7 * Real.cos (3 * τ) -
              15 / 2 * τ * Real.sin (2 * τ)) / 144 * (2 * z * p) -
            ((30 * Real.cos (2 * τ) - 60 * τ * Real.sin (2 * τ) + 20 * Real.cos τ -
                14 * Real.cos (2 * τ) - 36 * Real.cos (3 * τ)) / 288 * (z * p) +
              (30 * τ * Real.cos (2 * τ) + 20 * Real.sin τ - 7 * Real.sin (2 * τ) -
                12 * Real.sin (3 * τ)) / 288 * (p ^ 2 - z ^ 2)) +
            ((10 * Real.sin τ - 11 * Real.sin (2 * τ) - 6 * Real.sin (3 * τ) +
                15 / 2 * Real.sin (2 * τ) + 15 * τ * Real.cos (2 * τ)) / 144 * p ^ 2 -
              (5 / 2 - 10 * Real.cos τ + 11 / 2 * Real.cos (2 * τ) + 2 * Real.cos (3 * τ) +
                15 / 2 * τ * Real.sin (2 * τ)) / 144 * (2 * p * z))) * (y₀ ^ 6)⁻¹ +
          5 / 12 * Real.cos τ * (Real.sin τ - Real.sin (2 * τ) / 2) * z ^ 2 *
            (y₀ ^ (-(7 : ℝ) / 2) * (y₀ ^ ((5 : ℝ) / 2))⁻¹) +
          ((31 * Real.sin (2 * τ) - 24 * Real.sin (3 * τ) + 10 * Real.sin (4 * τ) -
              15 / 2 * Real.sin (2 * τ) - 15 * τ * Real.cos (2 * τ)) / 144 * z ^ 3 +
            (10 - 31 / 2 * Real.cos (2 * τ) + 8 * Real.cos (3 * τ) - 5 / 2 * Real.cos (4 * τ) -
              15 / 2 * τ * Real.sin (2 * τ)) / 144 * (3 * z ^ 2 * p)) * (y₀ ^ ((17 : ℝ) / 2))⁻¹ +
          (30 * τ * Real.cos (2 * τ) + 20 * Real.sin τ - 7 * Real.sin (2 * τ) -
            12 * Real.sin (3 * τ)) / 288 * z ^ 3 * ((y₀ ^ ((5 : ℝ) / 2))⁻¹ * (y₀ ^ 6)⁻¹) -
          (5 / 2 - 10 * Real.cos τ + 11 / 2 * Real.cos (2 * τ) + 2 * Real.cos (3 * τ) +
            15 / 2 * τ * Real.sin (2 * τ)) / 144 * (2 * p * z ^ 2) *
            ((y₀ ^ ((5 : ℝ) / 2))⁻¹ * (y₀ ^ 6)⁻¹) -
          5 / 18 * (Real.cos τ - Real.cos (2 * τ)) * (Real.sin τ - Real.sin (2 * τ) / 2) * z ^ 3 *
            (y₀ ^ (-(7 : ℝ) / 2) * (y₀ ^ ((5 : ℝ) / 2))⁻¹ * (y₀ ^ ((5 : ℝ) / 2))⁻¹) +
          5 / 9 * (Real.sin τ - Real.sin (2 * τ) / 2) ^ 2 * (p * z ^ 2) *
            (y₀ ^ (-(7 : ℝ) / 2) * (y₀ ^ ((5 : ℝ) / 2))⁻¹ * (y₀ ^ ((5 : ℝ) / 2))⁻¹) -
          35 / 36 * (Real.sin τ - Real.sin (2 * τ) / 2) ^ 2 * (p * z ^ 2) *
            (y₀ ^ (-(9 : ℝ) / 2) * y₀ * (y₀ ^ ((5 : ℝ) / 2))⁻¹ * (y₀ ^ ((5 : ℝ) / 2))⁻¹) +
          5 * ((5 - 20 * Real.cos τ + 11 * Real.cos (2 * τ) + 4 * Real.cos (3 * τ)) / 288 +
            5 * τ * Real.sin (2 * τ) / 96) * (p * z ^ 2) *
            (y₀ ^ (-(7 : ℝ) / 2) * (y₀ ^ 6)⁻¹ * y₀) := by
    rw [hy52_inv]
    ring
  rw [hsplit_pow, r7, r3, h17_inv1, r5, r6]
  have hsin2 : Real.sin (2 * τ) = 2 * Real.sin τ * Real.cos τ := Real.sin_two_mul τ
  have hcos2 : Real.cos (2 * τ) = 2 * Real.cos τ ^ 2 - 1 := Real.cos_two_mul τ
  have hcs := Real.cos_sq_add_sin_sq τ
  have hsin3 : Real.sin (3 * τ) = 3 * Real.sin τ - 4 * Real.sin τ ^ 3 := by
    rw [show 3 * τ = 2 * τ + τ by ring, Real.sin_add, hsin2, hcos2]
    linear_combination 4 * Real.sin τ * hcs
  have hcos3 : Real.cos (3 * τ) = 4 * Real.cos τ ^ 3 - 3 * Real.cos τ := by
    rw [show 3 * τ = 2 * τ + τ by ring, Real.cos_add, hsin2, hcos2]
    linear_combination -2 * Real.cos τ * hcs
  have hsin4 : Real.sin (4 * τ) =
      4 * Real.sin τ * Real.cos τ * (2 * Real.cos τ ^ 2 - 1) := by
    rw [show 4 * τ = 2 * (2 * τ) by ring, Real.sin_two_mul, hsin2, hcos2]
    ring
  have hcos4 : Real.cos (4 * τ) = 8 * Real.cos τ ^ 4 - 8 * Real.cos τ ^ 2 + 1 := by
    rw [show 4 * τ = 2 * (2 * τ) by ring, Real.cos_two_mul, hcos2]
    ring
  rw [hsin2, hcos2, hsin3, hcos3, hsin4, hcos4]
  set s := Real.sin τ
  set c := Real.cos τ
  have hid1 :
      ((5 * s - 19 * (2 * s * c) + 21 * (3 * s - 4 * s ^ 3) -
          15 / 2 * (2 * s * c) - 15 * τ * (2 * c ^ 2 - 1)) / 144 * z ^ 2 +
        (5 / 2 - 5 * c + 19 / 2 * (2 * c ^ 2 - 1) - 7 * (4 * c ^ 3 - 3 * c) -
          15 / 2 * τ * (2 * s * c)) / 144 * (2 * z * p) -
        ((30 * (2 * c ^ 2 - 1) - 60 * τ * (2 * s * c) + 20 * c -
            14 * (2 * c ^ 2 - 1) - 36 * (4 * c ^ 3 - 3 * c)) / 288 * (z * p) +
          (30 * τ * (2 * c ^ 2 - 1) + 20 * s - 7 * (2 * s * c) -
            12 * (3 * s - 4 * s ^ 3)) / 288 * (p ^ 2 - z ^ 2)) +
        ((10 * s - 11 * (2 * s * c) - 6 * (3 * s - 4 * s ^ 3) +
            15 / 2 * (2 * s * c) + 15 * τ * (2 * c ^ 2 - 1)) / 144 * p ^ 2 -
          (5 / 2 - 10 * c + 11 / 2 * (2 * c ^ 2 - 1) + 2 * (4 * c ^ 3 - 3 * c) +
            15 / 2 * τ * (2 * s * c)) / 144 * (2 * p * z))) +
        5 / 12 * c * (s - (2 * s * c) / 2) * z ^ 2 = 0 := by
    linear_combination -5 / 12 * s * z ^ 2 * hcs
  have hid2 :
      ((31 * (2 * s * c) - 24 * (3 * s - 4 * s ^ 3) +
          10 * (4 * s * c * (2 * c ^ 2 - 1)) - 15 / 2 * (2 * s * c) -
          15 * τ * (2 * c ^ 2 - 1)) / 144 * z ^ 3 +
        (10 - 31 / 2 * (2 * c ^ 2 - 1) + 8 * (4 * c ^ 3 - 3 * c) -
          5 / 2 * (8 * c ^ 4 - 8 * c ^ 2 + 1) - 15 / 2 * τ * (2 * s * c)) / 144 *
          (3 * z ^ 2 * p) +
        (30 * τ * (2 * c ^ 2 - 1) + 20 * s - 7 * (2 * s * c) -
          12 * (3 * s - 4 * s ^ 3)) / 288 * z ^ 3 -
        (5 / 2 - 10 * c + 11 / 2 * (2 * c ^ 2 - 1) + 2 * (4 * c ^ 3 - 3 * c) +
          15 / 2 * τ * (2 * s * c)) / 144 * (2 * p * z ^ 2) -
        5 / 18 * (c - (2 * c ^ 2 - 1)) * (s - (2 * s * c) / 2) * z ^ 3 +
        5 / 9 * (s - (2 * s * c) / 2) ^ 2 * (p * z ^ 2) -
        35 / 36 * (s - (2 * s * c) / 2) ^ 2 * (p * z ^ 2) +
        5 * ((5 - 20 * c + 11 * (2 * c ^ 2 - 1) + 4 * (4 * c ^ 3 - 3 * c)) / 288 +
          5 * τ * (2 * s * c) / 96) * (p * z ^ 2)) = 0 := by
    linear_combination (5 / 6 * s * z ^ 3 - 5 / 12 * (c - 1) ^ 2 * p * z ^ 2) * hcs
  linear_combination (y₀ ^ 6)⁻¹ * hid1 + (y₀ ^ ((17 : ℝ) / 2))⁻¹ * hid2

/-- Along any phase-space trajectory $(z, p)$ satisfying $z' = p$ and
$p' = -z - g_{\mathrm{pert},2}(\tau) z^2$ (with $y_0 > 0$), the time derivative of the full
second-order algebraic invariant $I(z(\tau), p(\tau), \tau)$ vanishes identically at orders
$\varepsilon^0$, $\varepsilon^1$, and $\varepsilon^2$, leaving a pure $O(\varepsilon^3)$
residual. -/
theorem hasDerivAt_fullInvariant_pertCoupling2 {y₀ ε : ℝ} (hy₀ : 0 < y₀) {z p : ℝ → ℝ}
    (h : IsOscillatorPhaseSolution (pertCoupling2 y₀ ε) z p) (τ : ℝ) :
    HasDerivAt (fun t ↦ fullInvariant y₀ ε (z t) (p t) t)
      (ε ^ 3 * invariantOrder3Residual y₀ ε (z τ) (p τ) τ) τ := by
  have hfun : (fun t ↦ fullInvariant y₀ ε (z t) (p t) t) =
      fun t ↦ unperturbedInvariant y₀ (z t) (p t) + ε * invariantOrder1 y₀ (z t) (p t) t +
        ε ^ 2 * invariantOrder2 y₀ (z t) (p t) t := by
    funext t
    exact fullInvariant_eq_order_expansion hy₀ ε (z t) (p t) t
  rw [hfun]
  obtain ⟨hz, hp⟩ := h τ
  have d0 : HasDerivAt (fun t ↦ unperturbedInvariant y₀ (z t) (p t))
      ((2 * y₀ * p τ * (-z τ - y₀ ^ (-(5 : ℝ) / 2) * z τ ^ 2) + 2 * y₀ * z τ * p τ +
          2 * (3 * z τ ^ 2 * p τ) / (3 * y₀ ^ ((3 : ℝ) / 2))) +
        2 * y₀ * p τ * (-(pertCoupling2 y₀ ε τ - y₀ ^ (-(5 : ℝ) / 2)) * z τ ^ 2)) τ := by
    have dp := (hp.pow 2).const_mul y₀
    have dz := (hz.pow 2).const_mul y₀
    have dz3 := (((hz.pow 3).const_mul 2).div_const (3 * y₀ ^ ((3 : ℝ) / 2)))
    have hraw := (dp.add dz).add dz3
    refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · rw [unperturbedInvariant_def]
      dsimp
    · dsimp
      simp only [pow_one]
      ring
  have d1 := (hasDerivAt_invariantOrder1 τ hz hp).const_mul ε
  have d2 := (hasDerivAt_invariantOrder2 τ hz hp).const_mul (ε ^ 2)
  have hsum := (d0.add d1).add d2
  refine hsum.congr_deriv ?_
  set g₁ := -(5 / 2) * y₀ ^ (-(7 : ℝ) / 2) * forcingPerturb1 y₀ τ
  set g₂ := 35 / 8 * y₀ ^ (-(9 : ℝ) / 2) * forcingPerturb1 y₀ τ ^ 2 -
    5 / 2 * y₀ ^ (-(7 : ℝ) / 2) * forcingPerturb2 y₀ τ
  have hg : pertCoupling2 y₀ ε τ - y₀ ^ (-(5 : ℝ) / 2) = ε * g₁ + ε ^ 2 * g₂ := by
    rw [pertCoupling2]
    ring
  rw [hg]
  have h0 := order0_deriv_eq_zero hy₀ (z τ) (p τ)
  have h1 := order1_deriv_eq_zero hy₀ (z τ) (p τ) τ
  have h2 := order2_deriv_eq_zero hy₀ (z τ) (p τ) τ
  rw [invariantOrder3Residual]
  linear_combination h0 + ε * h1 + ε ^ 2 * h2

end Papers.arxiv_2512_00121
