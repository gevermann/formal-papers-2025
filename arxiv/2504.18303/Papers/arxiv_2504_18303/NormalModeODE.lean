module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binqiang Xie, Yueyang Feng, Ying Zhang,
   "The stability of current vortex sheets with transverse magnetic field", arXiv:2504.18303,
   https://arxiv.org/abs/2504.18303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_18303.FrontSymbol

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Normal-Mode Helmholtz ODE, Laplace Transform, and Boundary Elimination

This module formalizes Section 3 and the fixed-frequency proof of Theorem 2.1 of Binqiang Xie,
Yueyang Feng, and Ying Zhang, *"The stability of current vortex sheets with transverse magnetic
field"*, `arXiv:2504.18303v1`, under standard Lean axioms.

At each Laplace–Fourier tangential frequency $(\tau, \eta) \in \mathbb{C} \times \mathbb{R}$ with
$\mathrm{Re}\,\tau > 0$, we formalize the Fourier-transformed front equation and half-space
wave-jump system, eliminate the perturbed transverse magnetic field to obtain the reduced
magneto-acoustic Helmholtz jump problem, establish second-order Laplace integration by parts on
$(0, \infty)$ and the Laplace-transformed Helmholtz resolvent equations, prove the hyperbolic
variation-of-parameters representation formulas on both half-lines, establish the asymptotic
exponential convolution decay, derive the Dirichlet-to-Neumann boundary system at the interface,
compute the sum of one-sided normal derivatives across the sheet, and deduce the second-order
pseudo-differential front equations in both raw and simplified symbol forms.

## Main declarations

- **Tangential-Fourier system and magnetic elimination**:
  `SatisfiesFourierFrontEq`, `IsFourierWaveJump`, `SatisfiesReducedFourierFrontEq`,
  `IsReducedFourierHelmholtzJump`, `fourierWaveJump_mag_eq_mul`,
  `reducedFourier_of_fourierWaveJump`.
- **Half-line Laplace transform and transformed Helmholtz equations**:
  `halfLineLaplace`, `halfLineLaplace_deriv`, `halfLineLaplace_deriv_deriv`,
  `helmholtz_upper_charPoly_eq_zero_iff`, `helmholtz_lower_charPoly_eq_zero_iff`,
  `laplace_upper_helmholtz_eq`, `laplace_upper_helmholtz`,
  `laplace_lower_helmholtz_eq`, `laplace_lower_helmholtz`.
- **Variation-of-parameters representation**:
  `helmholtz_upper_rep_of_ode`, `helmholtz_upper_rep`,
  `helmholtz_lower_rep_of_ode`, `helmholtz_lower_rep`.
- **Asymptotic convolution, boundary system, and fixed-frequency Theorem 2.1**:
  `integrableOn_exp_neg_mul_of_tendsto_zero`, `tendsto_exp_conv_zero`,
  `tendsto_exp_conv_muPlus_zero`, `tendsto_exp_conv_muMinus_zero`,
  `helmholtz_upper_boundary_rel`, `helmholtz_lower_boundary_rel`,
  `normalModeForcingW`, `normalModeForcingW_eq_halfLineLaplace`,
  `SatisfiesBoundarySystem413`, `satisfiesBoundarySystem413_of_boundary_rel`,
  `satisfiesBoundarySystem413_of_reducedHelmholtzJump`,
  `boundarySystem413_normal_deriv_sum`, `ode_normalMode_front_eq`,
  `ode_normalMode_front_eq_unit_speed`.

## Source correspondence

All references are to `main.tex` (`arXiv:2504.18303v1`):
- Section 2, Theorem 2.1 (`(3.7*)`–`(3.10*)`, lines 673–690) and Section 4 (`(4.29)`, line 1125):
  `normalModeForcingW`, `ode_normalMode_front_eq`, `ode_normalMode_front_eq_unit_speed`.
- Section 3 (`(4.1*)`, `(4.2*)`, `(4.1**)`, `(4.3*)`, `(4.4*)`, lines 834–870):
  `SatisfiesFourierFrontEq`, `IsFourierWaveJump`, `SatisfiesReducedFourierFrontEq`,
  `IsReducedFourierHelmholtzJump`, `fourierWaveJump_mag_eq_mul`,
  `reducedFourier_of_fourierWaveJump`.
- Section 3 (`(4.5)`–`(4.8)`, lines 872–904):
  `halfLineLaplace`, `halfLineLaplace_deriv_deriv`, `helmholtz_upper_charPoly_eq_zero_iff`,
  `helmholtz_lower_charPoly_eq_zero_iff`, `laplace_upper_helmholtz_eq`,
  `laplace_upper_helmholtz`, `laplace_lower_helmholtz_eq`, `laplace_lower_helmholtz`.
- Section 3 (`(4.9)`–`(4.14)`, `(3.16)`, `(3.155)`, lines 905–953):
  `helmholtz_upper_rep`, `helmholtz_lower_rep`, `tendsto_exp_conv_zero`,
  `helmholtz_upper_boundary_rel`, `helmholtz_lower_boundary_rel`, `SatisfiesBoundarySystem413`,
  `boundarySystem413_normal_deriv_sum`, `ode_normalMode_front_eq`.

## Formalization Notes

- In `arXiv:2504.18303v1`, Section 3 (line 850) writes the prose intermediate relation
  $\hat{h} = \hat{B}_2$, whereas the second equation of `(4.2*)` (line 844) yields
  $\hat{B}_2^\pm = \dot{B}_2^\pm \hat{h}^\pm$ whenever $\mathrm{Re}\,\tau > 0$
  (`fourierWaveJump_mag_eq_mul`), which is in fact the relation substituted by the authors to
  obtain `(4.1**)` and `(4.3*)` with $\bar{C}_B^2 = c^2 + (\dot{B}_2^\pm)^2 / \dot{\rho}$.
- Equations `(3.9*)` (line 684), `(4.14)` (line 940), and `(3.155)` (line 950) omit the factor
  $\bar{C}_B^2$ multiplying the forcing term $W$ when scaling the normal-derivative elimination
  of `(4.13)` by $\bar{C}_B^2$. We prove the exact identity retaining $\bar{C}_B^2$ in
  `boundarySystem413_normal_deriv_sum` and `ode_normalMode_front_eq`, together with the
  unit-speed specialization $\bar{C}_B = 1$ in `ode_normalMode_front_eq_unit_speed`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_18303

open Complex Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Tangential-Fourier System and Magnetic Elimination -/

/-- Tangential Fourier-transformed linearized front evolution equation at complex frequency
$(\tau, \eta)$ coupling $\hat{f}$ to the one-sided normal derivatives of $\hat{h}^\pm$ and
$\hat{B}_2^\pm$ at the flat interface. -/
def SatisfiesFourierFrontEq (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (fHat : ℂ)
    (hHatPos hHatNeg B₂HatPos B₂HatNeg : ℝ → ℂ) : Prop :=
  τ ^ 2 * fHat - (cfg.v₁Pos : ℂ) ^ 2 * (η : ℂ) ^ 2 * fHat +
    (1 / 2 : ℂ) * (cfg.c : ℂ) ^ 2 * (deriv hHatPos 0 + deriv hHatNeg 0) +
    (1 / 2 : ℂ) * (((cfg.B₂Pos / cfg.ρ₀ : ℝ) : ℂ) * deriv B₂HatPos 0 +
      ((cfg.B₂Neg / cfg.ρ₀ : ℝ) : ℂ) * deriv B₂HatNeg 0) = 0

theorem satisfiesFourierFrontEq_def (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (fHat : ℂ)
    (hHatPos hHatNeg B₂HatPos B₂HatNeg : ℝ → ℂ) :
    SatisfiesFourierFrontEq cfg τ η fHat hHatPos hHatNeg B₂HatPos B₂HatNeg =
      (τ ^ 2 * fHat - (cfg.v₁Pos : ℂ) ^ 2 * (η : ℂ) ^ 2 * fHat +
        (1 / 2 : ℂ) * (cfg.c : ℂ) ^ 2 * (deriv hHatPos 0 + deriv hHatNeg 0) +
        (1 / 2 : ℂ) * (((cfg.B₂Pos / cfg.ρ₀ : ℝ) : ℂ) * deriv B₂HatPos 0 +
          ((cfg.B₂Neg / cfg.ρ₀ : ℝ) : ℂ) * deriv B₂HatNeg 0) = 0) := by
  unfold SatisfiesFourierFrontEq; rfl

@[simp, grind =]
theorem satisfiesFourierFrontEq_iff (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (fHat : ℂ)
    (hHatPos hHatNeg B₂HatPos B₂HatNeg : ℝ → ℂ) :
    SatisfiesFourierFrontEq cfg τ η fHat hHatPos hHatNeg B₂HatPos B₂HatNeg ↔
      τ ^ 2 * fHat - (cfg.v₁Pos : ℂ) ^ 2 * (η : ℂ) ^ 2 * fHat +
        (1 / 2 : ℂ) * (cfg.c : ℂ) ^ 2 * (deriv hHatPos 0 + deriv hHatNeg 0) +
        (1 / 2 : ℂ) * (((cfg.B₂Pos / cfg.ρ₀ : ℝ) : ℂ) * deriv B₂HatPos 0 +
          ((cfg.B₂Neg / cfg.ρ₀ : ℝ) : ℂ) * deriv B₂HatNeg 0) = 0 := by
  rw [satisfiesFourierFrontEq_def]

/-- Tangential Fourier-transformed interior acoustic-magnetic wave equations on $(0, \infty)$ and
$(-\infty, 0)$ together with the total-pressure and normal-derivative jump conditions at $0$. -/
def IsFourierWaveJump (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (fHat : ℂ)
    (hHatPos hHatNeg B₂HatPos B₂HatNeg KHatPos KHatNeg : ℝ → ℂ) : Prop :=
  (∀ y > (0 : ℝ),
    (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 * hHatPos y +
      (cfg.c : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatPos y - (cfg.c : ℂ) ^ 2 * deriv (deriv hHatPos) y +
      ((cfg.B₂Pos / cfg.ρ₀ : ℝ) : ℂ) * (η : ℂ) ^ 2 * B₂HatPos y -
      ((cfg.B₂Pos / cfg.ρ₀ : ℝ) : ℂ) * deriv (deriv B₂HatPos) y = KHatPos y ∧
    (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 * B₂HatPos y -
      (cfg.B₂Pos : ℂ) * (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 * hHatPos y = 0) ∧
  (∀ x₃ < (0 : ℝ),
    (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 * hHatNeg x₃ +
      (cfg.c : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatNeg x₃ - (cfg.c : ℂ) ^ 2 * deriv (deriv hHatNeg) x₃ +
      ((cfg.B₂Neg / cfg.ρ₀ : ℝ) : ℂ) * (η : ℂ) ^ 2 * B₂HatNeg x₃ -
      ((cfg.B₂Neg / cfg.ρ₀ : ℝ) : ℂ) * deriv (deriv B₂HatNeg) x₃ = KHatNeg x₃ ∧
    (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 * B₂HatNeg x₃ -
      (cfg.B₂Neg : ℂ) * (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 * hHatNeg x₃ = 0) ∧
  ((cfg.c : ℂ) ^ 2 * hHatPos 0 + ((cfg.ρ₀⁻¹ * cfg.B₂Pos : ℝ) : ℂ) * B₂HatPos 0) -
    ((cfg.c : ℂ) ^ 2 * hHatNeg 0 + ((cfg.ρ₀⁻¹ * cfg.B₂Neg : ℝ) : ℂ) * B₂HatNeg 0) = 0 ∧
  ((cfg.c : ℂ) ^ 2 * deriv hHatPos 0 + ((cfg.ρ₀⁻¹ * cfg.B₂Pos : ℝ) : ℂ) * deriv B₂HatPos 0) -
    ((cfg.c : ℂ) ^ 2 * deriv hHatNeg 0 + ((cfg.ρ₀⁻¹ * cfg.B₂Neg : ℝ) : ℂ) * deriv B₂HatNeg 0) =
    -4 * I * τ * (η : ℂ) * fHat * (cfg.v₁Pos : ℂ)

theorem isFourierWaveJump_def (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (fHat : ℂ)
    (hHatPos hHatNeg B₂HatPos B₂HatNeg KHatPos KHatNeg : ℝ → ℂ) :
    IsFourierWaveJump cfg τ η fHat hHatPos hHatNeg B₂HatPos B₂HatNeg KHatPos KHatNeg =
      ((∀ y > (0 : ℝ),
        (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 * hHatPos y +
          (cfg.c : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatPos y - (cfg.c : ℂ) ^ 2 * deriv (deriv hHatPos) y +
          ((cfg.B₂Pos / cfg.ρ₀ : ℝ) : ℂ) * (η : ℂ) ^ 2 * B₂HatPos y -
          ((cfg.B₂Pos / cfg.ρ₀ : ℝ) : ℂ) * deriv (deriv B₂HatPos) y = KHatPos y ∧
        (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 * B₂HatPos y -
          (cfg.B₂Pos : ℂ) * (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 * hHatPos y = 0) ∧
      (∀ x₃ < (0 : ℝ),
        (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 * hHatNeg x₃ +
          (cfg.c : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatNeg x₃ - (cfg.c : ℂ) ^ 2 * deriv (deriv hHatNeg) x₃ +
          ((cfg.B₂Neg / cfg.ρ₀ : ℝ) : ℂ) * (η : ℂ) ^ 2 * B₂HatNeg x₃ -
          ((cfg.B₂Neg / cfg.ρ₀ : ℝ) : ℂ) * deriv (deriv B₂HatNeg) x₃ = KHatNeg x₃ ∧
        (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 * B₂HatNeg x₃ -
          (cfg.B₂Neg : ℂ) * (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 * hHatNeg x₃ = 0) ∧
      ((cfg.c : ℂ) ^ 2 * hHatPos 0 + ((cfg.ρ₀⁻¹ * cfg.B₂Pos : ℝ) : ℂ) * B₂HatPos 0) -
        ((cfg.c : ℂ) ^ 2 * hHatNeg 0 + ((cfg.ρ₀⁻¹ * cfg.B₂Neg : ℝ) : ℂ) * B₂HatNeg 0) = 0 ∧
      ((cfg.c : ℂ) ^ 2 * deriv hHatPos 0 + ((cfg.ρ₀⁻¹ * cfg.B₂Pos : ℝ) : ℂ) * deriv B₂HatPos 0) -
        ((cfg.c : ℂ) ^ 2 * deriv hHatNeg 0 + ((cfg.ρ₀⁻¹ * cfg.B₂Neg : ℝ) : ℂ) * deriv B₂HatNeg 0) =
        -4 * I * τ * (η : ℂ) * fHat * (cfg.v₁Pos : ℂ)) := by
  unfold IsFourierWaveJump; rfl

@[simp, grind =]
theorem isFourierWaveJump_iff (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (fHat : ℂ)
    (hHatPos hHatNeg B₂HatPos B₂HatNeg KHatPos KHatNeg : ℝ → ℂ) :
    IsFourierWaveJump cfg τ η fHat hHatPos hHatNeg B₂HatPos B₂HatNeg KHatPos KHatNeg ↔
      (∀ y > (0 : ℝ),
        (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 * hHatPos y +
          (cfg.c : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatPos y - (cfg.c : ℂ) ^ 2 * deriv (deriv hHatPos) y +
          ((cfg.B₂Pos / cfg.ρ₀ : ℝ) : ℂ) * (η : ℂ) ^ 2 * B₂HatPos y -
          ((cfg.B₂Pos / cfg.ρ₀ : ℝ) : ℂ) * deriv (deriv B₂HatPos) y = KHatPos y ∧
        (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 * B₂HatPos y -
          (cfg.B₂Pos : ℂ) * (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 * hHatPos y = 0) ∧
      (∀ x₃ < (0 : ℝ),
        (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 * hHatNeg x₃ +
          (cfg.c : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatNeg x₃ - (cfg.c : ℂ) ^ 2 * deriv (deriv hHatNeg) x₃ +
          ((cfg.B₂Neg / cfg.ρ₀ : ℝ) : ℂ) * (η : ℂ) ^ 2 * B₂HatNeg x₃ -
          ((cfg.B₂Neg / cfg.ρ₀ : ℝ) : ℂ) * deriv (deriv B₂HatNeg) x₃ = KHatNeg x₃ ∧
        (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 * B₂HatNeg x₃ -
          (cfg.B₂Neg : ℂ) * (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 * hHatNeg x₃ = 0) ∧
      ((cfg.c : ℂ) ^ 2 * hHatPos 0 + ((cfg.ρ₀⁻¹ * cfg.B₂Pos : ℝ) : ℂ) * B₂HatPos 0) -
        ((cfg.c : ℂ) ^ 2 * hHatNeg 0 + ((cfg.ρ₀⁻¹ * cfg.B₂Neg : ℝ) : ℂ) * B₂HatNeg 0) = 0 ∧
      ((cfg.c : ℂ) ^ 2 * deriv hHatPos 0 + ((cfg.ρ₀⁻¹ * cfg.B₂Pos : ℝ) : ℂ) * deriv B₂HatPos 0) -
        ((cfg.c : ℂ) ^ 2 * deriv hHatNeg 0 + ((cfg.ρ₀⁻¹ * cfg.B₂Neg : ℝ) : ℂ) * deriv B₂HatNeg 0) =
        -4 * I * τ * (η : ℂ) * fHat * (cfg.v₁Pos : ℂ) := by
  rw [isFourierWaveJump_def]

/-- Reduced tangential Fourier-transformed front equation after eliminating the transverse
magnetic perturbation in favor of the magneto-acoustic wave speed $\bar{C}_B$. -/
def SatisfiesReducedFourierFrontEq (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (fHat : ℂ)
    (hHatPos hHatNeg : ℝ → ℂ) : Prop :=
  τ ^ 2 * fHat - (cfg.v₁Pos : ℂ) ^ 2 * (η : ℂ) ^ 2 * fHat +
    ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 / 2) * (deriv hHatPos 0 + deriv hHatNeg 0) = 0

theorem satisfiesReducedFourierFrontEq_def (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (fHat : ℂ)
    (hHatPos hHatNeg : ℝ → ℂ) :
    SatisfiesReducedFourierFrontEq cfg τ η fHat hHatPos hHatNeg =
      (τ ^ 2 * fHat - (cfg.v₁Pos : ℂ) ^ 2 * (η : ℂ) ^ 2 * fHat +
        ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 / 2) * (deriv hHatPos 0 + deriv hHatNeg 0) = 0) := by
  unfold SatisfiesReducedFourierFrontEq; rfl

@[simp, grind =]
theorem satisfiesReducedFourierFrontEq_iff (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (fHat : ℂ)
    (hHatPos hHatNeg : ℝ → ℂ) :
    SatisfiesReducedFourierFrontEq cfg τ η fHat hHatPos hHatNeg ↔
      τ ^ 2 * fHat - (cfg.v₁Pos : ℂ) ^ 2 * (η : ℂ) ^ 2 * fHat +
        ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 / 2) * (deriv hHatPos 0 + deriv hHatNeg 0) = 0 := by
  rw [satisfiesReducedFourierFrontEq_def]

/-- Reduced tangential Fourier-transformed magneto-acoustic Helmholtz ODE and interface jump
system for the log-density perturbation profiles $\hat{h}^\pm$. -/
def IsReducedFourierHelmholtzJump (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (fHat : ℂ)
    (hHatPos hHatNeg KHatPos KHatNeg : ℝ → ℂ) : Prop :=
  (∀ y > (0 : ℝ),
    (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 * hHatPos y +
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatPos y -
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv (deriv hHatPos) y = KHatPos y) ∧
  (∀ x₃ < (0 : ℝ),
    (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 * hHatNeg x₃ +
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatNeg x₃ -
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv (deriv hHatNeg) x₃ = KHatNeg x₃) ∧
  (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * hHatPos 0 -
    (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * hHatNeg 0 = 0 ∧
  (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatPos 0 -
    (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatNeg 0 =
    -4 * I * τ * (η : ℂ) * fHat * (cfg.v₁Pos : ℂ)

theorem isReducedFourierHelmholtzJump_def (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (fHat : ℂ)
    (hHatPos hHatNeg KHatPos KHatNeg : ℝ → ℂ) :
    IsReducedFourierHelmholtzJump cfg τ η fHat hHatPos hHatNeg KHatPos KHatNeg =
      ((∀ y > (0 : ℝ),
        (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 * hHatPos y +
          (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatPos y -
          (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv (deriv hHatPos) y = KHatPos y) ∧
      (∀ x₃ < (0 : ℝ),
        (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 * hHatNeg x₃ +
          (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatNeg x₃ -
          (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv (deriv hHatNeg) x₃ = KHatNeg x₃) ∧
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * hHatPos 0 -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * hHatNeg 0 = 0 ∧
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatPos 0 -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatNeg 0 =
        -4 * I * τ * (η : ℂ) * fHat * (cfg.v₁Pos : ℂ)) := by
  unfold IsReducedFourierHelmholtzJump; rfl

@[simp, grind =]
theorem isReducedFourierHelmholtzJump_iff (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (fHat : ℂ)
    (hHatPos hHatNeg KHatPos KHatNeg : ℝ → ℂ) :
    IsReducedFourierHelmholtzJump cfg τ η fHat hHatPos hHatNeg KHatPos KHatNeg ↔
      (∀ y > (0 : ℝ),
        (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 * hHatPos y +
          (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatPos y -
          (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv (deriv hHatPos) y = KHatPos y) ∧
      (∀ x₃ < (0 : ℝ),
        (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 * hHatNeg x₃ +
          (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatNeg x₃ -
          (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv (deriv hHatNeg) x₃ = KHatNeg x₃) ∧
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * hHatPos 0 -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * hHatNeg 0 = 0 ∧
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatPos 0 -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatNeg 0 =
        -4 * I * τ * (η : ℂ) * fHat * (cfg.v₁Pos : ℂ) := by
  rw [isReducedFourierHelmholtzJump_def]

private lemma doppler_sq_ne_zero {τ : ℂ} (v η : ℝ) (hτ : 0 < τ.re) :
    (τ + I * (v : ℂ) * (η : ℂ)) ^ 2 ≠ 0 := by
  apply pow_ne_zero 2
  intro h0
  have hre : (τ + I * (v : ℂ) * (η : ℂ)).re = τ.re := by simp
  rw [h0, Complex.zero_re] at hre
  linarith

private lemma deriv_ofReal_mul (a : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    deriv (fun y : ℝ ↦ (a : ℂ) * g y) x = (a : ℂ) * deriv g x := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hg : DifferentiableAt ℝ g x
    · exact (hg.hasDerivAt.const_mul (a : ℂ)).deriv
    · have hag : ¬ DifferentiableAt ℝ (fun y : ℝ ↦ (a : ℂ) * g y) x := fun h ↦
        hg (by simpa [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr ha)] using
          h.const_mul (a : ℂ)⁻¹)
      rw [deriv_zero_of_not_differentiableAt hag, deriv_zero_of_not_differentiableAt hg, mul_zero]

private lemma eq_at_zero_of_eq_on_Ioi {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (heq : ∀ y > (0 : ℝ), u y = v y) : u 0 = v 0 := by
  have ht1 : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (u 0)) :=
    hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (v 0)) :=
    (hv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (heq y hy).symm)
  exact tendsto_nhds_unique ht1 ht2

private lemma eq_at_zero_of_eq_on_Iio {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (heq : ∀ y < (0 : ℝ), u y = v y) : u 0 = v 0 := by
  have ht1 : Tendsto u (𝓝[<] (0 : ℝ)) (𝓝 (u 0)) :=
    hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto u (𝓝[<] (0 : ℝ)) (𝓝 (v 0)) :=
    (hv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (heq y hy).symm)
  exact tendsto_nhds_unique ht1 ht2

/-- Proportionality $\hat{B}_2^\pm = \dot{B}_2^\pm \hat{h}^\pm$ together with its boundary
first-derivative and interior second-derivative consequences for $C^1$ normal profiles when
$\mathrm{Re}\,\tau > 0$. -/
theorem fourierWaveJump_mag_eq_mul (cfg : RectilinearConfig) {τ : ℂ} {η : ℝ} {fHat : ℂ}
    {hHatPos hHatNeg B₂HatPos B₂HatNeg KHatPos KHatNeg : ℝ → ℂ}
    (hτ : 0 < τ.re)
    (hhP : ContDiff ℝ 1 hHatPos) (hhN : ContDiff ℝ 1 hHatNeg)
    (hBP : ContDiff ℝ 1 B₂HatPos) (hBN : ContDiff ℝ 1 B₂HatNeg)
    (hWJ : IsFourierWaveJump cfg τ η fHat hHatPos hHatNeg B₂HatPos B₂HatNeg KHatPos KHatNeg) :
    (∀ y ≥ (0 : ℝ), B₂HatPos y = (cfg.B₂Pos : ℂ) * hHatPos y) ∧
      deriv B₂HatPos 0 = (cfg.B₂Pos : ℂ) * deriv hHatPos 0 ∧
      (∀ y > (0 : ℝ), deriv (deriv B₂HatPos) y = (cfg.B₂Pos : ℂ) * deriv (deriv hHatPos) y) ∧
      (∀ x₃ ≤ (0 : ℝ), B₂HatNeg x₃ = (cfg.B₂Neg : ℂ) * hHatNeg x₃) ∧
      deriv B₂HatNeg 0 = (cfg.B₂Neg : ℂ) * deriv hHatNeg 0 ∧
      (∀ x₃ < (0 : ℝ), deriv (deriv B₂HatNeg) x₃ = (cfg.B₂Neg : ℂ) * deriv (deriv hHatNeg) x₃) := by
  rw [isFourierWaveJump_iff] at hWJ
  obtain ⟨hUP, hLOW, _, _⟩ := hWJ
  have hP_pos : ∀ y > (0 : ℝ), B₂HatPos y = (cfg.B₂Pos : ℂ) * hHatPos y := fun y hy ↦ by
    have h2 := (hUP y hy).2
    have hfac : (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 *
        (B₂HatPos y - (cfg.B₂Pos : ℂ) * hHatPos y) = 0 := by linear_combination h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (doppler_sq_ne_zero _ _ hτ))
  have hP_zero : B₂HatPos 0 = (cfg.B₂Pos : ℂ) * hHatPos 0 :=
    eq_at_zero_of_eq_on_Ioi hBP.continuous (continuous_const.mul hhP.continuous) hP_pos
  have hP_nonneg : ∀ y ≥ (0 : ℝ), B₂HatPos y = (cfg.B₂Pos : ℂ) * hHatPos y := fun y hy ↦ by
    rcases eq_or_lt_of_le hy with rfl | hgt
    · exact hP_zero
    · exact hP_pos y hgt
  have hdP_pos : ∀ y > (0 : ℝ),
      deriv B₂HatPos y = (cfg.B₂Pos : ℂ) * deriv hHatPos y := fun y hy ↦ by
    have hev : B₂HatPos =ᶠ[𝓝 y] fun z ↦ (cfg.B₂Pos : ℂ) * hHatPos z :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz ↦ hP_pos z hz
    rw [hev.deriv_eq, deriv_ofReal_mul]
  have hdP_zero : deriv B₂HatPos 0 = (cfg.B₂Pos : ℂ) * deriv hHatPos 0 :=
    eq_at_zero_of_eq_on_Ioi (hBP.continuous_deriv le_rfl)
      (continuous_const.mul (hhP.continuous_deriv le_rfl)) hdP_pos
  have hddP_pos : ∀ y > (0 : ℝ),
      deriv (deriv B₂HatPos) y = (cfg.B₂Pos : ℂ) * deriv (deriv hHatPos) y := fun y hy ↦ by
    have hev : deriv B₂HatPos =ᶠ[𝓝 y] fun z ↦ (cfg.B₂Pos : ℂ) * deriv hHatPos z :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz ↦ hdP_pos z hz
    rw [hev.deriv_eq, deriv_ofReal_mul]
  have hN_neg : ∀ x₃ < (0 : ℝ), B₂HatNeg x₃ = (cfg.B₂Neg : ℂ) * hHatNeg x₃ := fun x₃ hx₃ ↦ by
    have h2 := (hLOW x₃ hx₃).2
    have hfac : (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 *
        (B₂HatNeg x₃ - (cfg.B₂Neg : ℂ) * hHatNeg x₃) = 0 := by linear_combination h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (doppler_sq_ne_zero _ _ hτ))
  have hN_zero : B₂HatNeg 0 = (cfg.B₂Neg : ℂ) * hHatNeg 0 :=
    eq_at_zero_of_eq_on_Iio hBN.continuous (continuous_const.mul hhN.continuous) hN_neg
  have hN_nonpos : ∀ x₃ ≤ (0 : ℝ), B₂HatNeg x₃ = (cfg.B₂Neg : ℂ) * hHatNeg x₃ := fun x₃ hx₃ ↦ by
    rcases eq_or_lt_of_le hx₃ with rfl | hlt
    · exact hN_zero
    · exact hN_neg x₃ hlt
  have hdN_neg : ∀ x₃ < (0 : ℝ),
      deriv B₂HatNeg x₃ = (cfg.B₂Neg : ℂ) * deriv hHatNeg x₃ := fun x₃ hx₃ ↦ by
    have hev : B₂HatNeg =ᶠ[𝓝 x₃] fun z ↦ (cfg.B₂Neg : ℂ) * hHatNeg z :=
      Filter.eventually_of_mem (Iio_mem_nhds hx₃) fun z hz ↦ hN_neg z hz
    rw [hev.deriv_eq, deriv_ofReal_mul]
  have hdN_zero : deriv B₂HatNeg 0 = (cfg.B₂Neg : ℂ) * deriv hHatNeg 0 :=
    eq_at_zero_of_eq_on_Iio (hBN.continuous_deriv le_rfl)
      (continuous_const.mul (hhN.continuous_deriv le_rfl)) hdN_neg
  have hddN_neg : ∀ x₃ < (0 : ℝ),
      deriv (deriv B₂HatNeg) x₃ = (cfg.B₂Neg : ℂ) * deriv (deriv hHatNeg) x₃ := fun x₃ hx₃ ↦ by
    have hev : deriv B₂HatNeg =ᶠ[𝓝 x₃] fun z ↦ (cfg.B₂Neg : ℂ) * deriv hHatNeg z :=
      Filter.eventually_of_mem (Iio_mem_nhds hx₃) fun z hz ↦ hdN_neg z hz
    rw [hev.deriv_eq, deriv_ofReal_mul]
  exact ⟨hP_nonneg, hdP_zero, hddP_pos, hN_nonpos, hdN_zero, hddN_neg⟩

private lemma speed_sq_pos_eq (cfg : RectilinearConfig) :
    (cfg.c : ℂ) ^ 2 + ((cfg.B₂Pos / cfg.ρ₀ : ℝ) : ℂ) * (cfg.B₂Pos : ℂ) =
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 := by
  have hr : cfg.c ^ 2 + cfg.B₂Pos / cfg.ρ₀ * cfg.B₂Pos = cfg.magnetoAcousticSpeed ^ 2 := by
    rw [cfg.magnetoAcousticSpeed_sq, RectilinearConfig.magnetoAcousticSpeedSq_def,
      RectilinearConfig.alfvenSpeedSq_def]; ring
  exact_mod_cast hr

private lemma speed_sq_neg_eq (cfg : RectilinearConfig) :
    (cfg.c : ℂ) ^ 2 + ((cfg.B₂Neg / cfg.ρ₀ : ℝ) : ℂ) * (cfg.B₂Neg : ℂ) =
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 := by
  have hr : cfg.c ^ 2 + cfg.B₂Neg / cfg.ρ₀ * cfg.B₂Neg = cfg.magnetoAcousticSpeed ^ 2 := by
    rw [cfg.magnetoAcousticSpeed_sq, RectilinearConfig.magnetoAcousticSpeedSq_def,
      ← cfg.alfvenSpeedSq_eq_B₂Neg]; ring
  exact_mod_cast hr

/-- Elimination of $\hat{B}_2^\pm$ from the tangential-Fourier front and wave-jump equations yields
the reduced magneto-acoustic front equation and Helmholtz jump system when
$\mathrm{Re}\,\tau > 0$. -/
theorem reducedFourier_of_fourierWaveJump (cfg : RectilinearConfig) {τ : ℂ} {η : ℝ} {fHat : ℂ}
    {hHatPos hHatNeg B₂HatPos B₂HatNeg KHatPos KHatNeg : ℝ → ℂ}
    (hτ : 0 < τ.re)
    (hhP : ContDiff ℝ 1 hHatPos) (hhN : ContDiff ℝ 1 hHatNeg)
    (hBP : ContDiff ℝ 1 B₂HatPos) (hBN : ContDiff ℝ 1 B₂HatNeg)
    (hFront : SatisfiesFourierFrontEq cfg τ η fHat hHatPos hHatNeg B₂HatPos B₂HatNeg)
    (hWJ : IsFourierWaveJump cfg τ η fHat hHatPos hHatNeg B₂HatPos B₂HatNeg KHatPos KHatNeg) :
    SatisfiesReducedFourierFrontEq cfg τ η fHat hHatPos hHatNeg ∧
      IsReducedFourierHelmholtzJump cfg τ η fHat hHatPos hHatNeg KHatPos KHatNeg := by
  obtain ⟨hP, hdP0, hddP, hN, hdN0, hddN⟩ :=
    fourierWaveJump_mag_eq_mul cfg hτ hhP hhN hBP hBN hWJ
  have hCP := speed_sq_pos_eq cfg
  have hCN := speed_sq_neg_eq cfg
  have hinvP : ((cfg.ρ₀⁻¹ * cfg.B₂Pos : ℝ) : ℂ) = ((cfg.B₂Pos / cfg.ρ₀ : ℝ) : ℂ) := by
    congr 1; ring
  have hinvN : ((cfg.ρ₀⁻¹ * cfg.B₂Neg : ℝ) : ℂ) = ((cfg.B₂Neg / cfg.ρ₀ : ℝ) : ℂ) := by
    congr 1; ring
  rw [satisfiesFourierFrontEq_iff] at hFront
  rw [isFourierWaveJump_iff] at hWJ
  obtain ⟨hUP, hLOW, hJ0, hJ1⟩ := hWJ
  refine ⟨?_, ?_⟩
  · rw [satisfiesReducedFourierFrontEq_iff]
    rw [hdP0, hdN0] at hFront
    linear_combination hFront - (1 / 2 : ℂ) * deriv hHatPos 0 * hCP -
      (1 / 2 : ℂ) * deriv hHatNeg 0 * hCN
  · rw [isReducedFourierHelmholtzJump_iff]
    refine ⟨fun y hy ↦ ?_, fun x₃ hx₃ ↦ ?_, ?_, ?_⟩
    · have h1 := (hUP y hy).1
      rw [hP y hy.le, hddP y hy] at h1
      linear_combination h1 - ((η : ℂ) ^ 2 * hHatPos y - deriv (deriv hHatPos) y) * hCP
    · have h1 := (hLOW x₃ hx₃).1
      rw [hN x₃ hx₃.le, hddN x₃ hx₃] at h1
      linear_combination h1 - ((η : ℂ) ^ 2 * hHatNeg x₃ - deriv (deriv hHatNeg) x₃) * hCN
    · rw [hP 0 le_rfl, hN 0 le_rfl, hinvP, hinvN] at hJ0
      linear_combination hJ0 - hHatPos 0 * hCP + hHatNeg 0 * hCN
    · rw [hdP0, hdN0, hinvP, hinvN] at hJ1
      linear_combination hJ1 - deriv hHatPos 0 * hCP + deriv hHatNeg 0 * hCN

/-! ### 2. Half-Line Laplace Transform and Transformed Helmholtz Equations -/

/-- Half-line Laplace transform $\mathcal{L}[g](s) = \int_0^\infty e^{-s y} g(y)\,dy$. -/
def halfLineLaplace (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), Complex.exp (-s * (y : ℂ)) * g y

theorem halfLineLaplace_def :
    halfLineLaplace = fun g s ↦ ∫ y in Ioi (0 : ℝ), Complex.exp (-s * (y : ℂ)) * g y := by
  unfold halfLineLaplace; rfl

@[simp, grind =]
theorem halfLineLaplace_apply (g : ℝ → ℂ) (s : ℂ) :
    halfLineLaplace g s = ∫ y in Ioi (0 : ℝ), Complex.exp (-s * (y : ℂ)) * g y := by
  rw [halfLineLaplace_def]

private lemma hasDerivAt_cexp_mul (a : ℂ) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) (a * Complex.exp (a * (y : ℂ))) y := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * (t : ℂ)) (a * 1) y :=
    Complex.ofRealCLM.hasDerivAt.const_mul a
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (a * (t : ℂ)))
      (Complex.exp (a * (y : ℂ)) * (a * 1)) y := (Complex.hasDerivAt_exp _).comp y hlin
  exact hexp.congr_deriv (by ring)

/-- First-order integration by parts for the half-line Laplace transform on $(0, \infty)$. -/
theorem halfLineLaplace_deriv {g : ℝ → ℂ} {s : ℂ} (hg : ContDiff ℝ 1 g)
    (hint₀ : IntegrableOn (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * g y) (Ioi 0) volume)
    (hint₁ : IntegrableOn (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * deriv g y) (Ioi 0) volume)
    (hlim : Tendsto (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * g y) atTop (𝓝 0)) :
    halfLineLaplace (deriv g) s = s * halfLineLaplace g s - g 0 := by
  have hdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hderiv : ∀ y ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * g t)
        ((-s) * (Complex.exp (-s * (y : ℂ)) * g y) +
          Complex.exp (-s * (y : ℂ)) * deriv g y) y := fun y _ ↦ by
    convert (hasDerivAt_cexp_mul (-s) y).mul (hdiff y).hasDerivAt using 1; ring
  have hint_sum : IntegrableOn
      (fun y : ℝ ↦ (-s) * (Complex.exp (-s * (y : ℂ)) * g y) +
        Complex.exp (-s * (y : ℂ)) * deriv g y) (Ioi 0) volume :=
    (hint₀.const_mul (-s)).add hint₁
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_sum hlim
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, zero_sub] at hftc
  rw [integral_add (hint₀.const_mul (-s)) hint₁, integral_const_mul] at hftc
  rw [halfLineLaplace_apply, halfLineLaplace_apply]
  linear_combination hftc

/-- Second-order integration by parts for the half-line Laplace transform on $(0, \infty)$. -/
theorem halfLineLaplace_deriv_deriv {g : ℝ → ℂ} {s : ℂ} (hg : ContDiff ℝ 2 g)
    (hint₀ : IntegrableOn (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * g y) (Ioi 0) volume)
    (hint₁ : IntegrableOn (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * deriv g y) (Ioi 0) volume)
    (hint₂ : IntegrableOn
      (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * deriv (deriv g) y) (Ioi 0) volume)
    (hlim₀ : Tendsto (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * g y) atTop (𝓝 0))
    (hlim₁ : Tendsto (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * deriv g y) atTop (𝓝 0)) :
    halfLineLaplace (deriv (deriv g)) s =
      s ^ 2 * halfLineLaplace g s - s * g 0 - deriv g 0 := by
  have hg₁ : ContDiff ℝ 1 g := hg.of_le one_le_two
  have hdg₁ : ContDiff ℝ 1 (deriv g) := ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2
  rw [halfLineLaplace_deriv hdg₁ hint₁ hint₂ hlim₁, halfLineLaplace_deriv hg₁ hint₀ hint₁ hlim₀]
  ring

/-- Characterization of the roots of the upper spatial characteristic polynomial. -/
theorem helmholtz_upper_charPoly_eq_zero_iff (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (s : ℂ) :
    (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * s ^ 2 -
        (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 = 0 ↔
      s = muPlus cfg τ η ∨ s = -muPlus cfg τ η := by
  have hC : (cfg.magnetoAcousticSpeed : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne'
  rw [← sq_eq_muPlus_sq_iff]
  constructor
  · intro h; field_simp [hC]; linear_combination h
  · intro h; field_simp [hC] at h; linear_combination h

/-- Characterization of the roots of the lower spatial characteristic polynomial. -/
theorem helmholtz_lower_charPoly_eq_zero_iff (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (s : ℂ) :
    (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * s ^ 2 -
        (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 = 0 ↔
      s = muMinus cfg τ η ∨ s = -muMinus cfg τ η := by
  have hC : (cfg.magnetoAcousticSpeed : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne'
  rw [← sq_eq_muMinus_sq_iff]
  constructor
  · intro h; field_simp [hC]; linear_combination h
  · intro h; field_simp [hC] at h; linear_combination h

/-- Laplace-transformed upper half-space Helmholtz equation before division by the characteristic
polynomial. -/
theorem laplace_upper_helmholtz_eq (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (s : ℂ)
    {hHatPos KHatPos : ℝ → ℂ} (hhP : ContDiff ℝ 2 hHatPos)
    (hODE : ∀ y > (0 : ℝ),
      (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 * hHatPos y +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatPos y -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv (deriv hHatPos) y = KHatPos y)
    (hint₀ : IntegrableOn (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * hHatPos y) (Ioi 0) volume)
    (hint₁ : IntegrableOn
      (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * deriv hHatPos y) (Ioi 0) volume)
    (hint₂ : IntegrableOn
      (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * deriv (deriv hHatPos) y) (Ioi 0) volume)
    (hlim₀ : Tendsto (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * hHatPos y) atTop (𝓝 0))
    (hlim₁ : Tendsto (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * deriv hHatPos y) atTop (𝓝 0)) :
    ((τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * s ^ 2) * halfLineLaplace hHatPos s =
      halfLineLaplace KHatPos s -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * s * hHatPos 0 -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatPos 0 := by
  set α : ℂ := (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 +
    (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2
  set C2 : ℂ := (cfg.magnetoAcousticSpeed : ℂ) ^ 2
  have hK_eq : EqOn (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * KHatPos y)
      (fun y : ℝ ↦ α * (Complex.exp (-s * (y : ℂ)) * hHatPos y) -
        C2 * (Complex.exp (-s * (y : ℂ)) * deriv (deriv hHatPos) y)) (Ioi 0) := fun y hy ↦ by
    dsimp only [α, C2]
    rw [← hODE y hy]
    ring
  have hLK : halfLineLaplace KHatPos s =
      α * halfLineLaplace hHatPos s - C2 * halfLineLaplace (deriv (deriv hHatPos)) s := by
    rw [halfLineLaplace_apply, setIntegral_congr_fun measurableSet_Ioi hK_eq,
      integral_sub (hint₀.const_mul α) (hint₂.const_mul C2), integral_const_mul,
      integral_const_mul, ← halfLineLaplace_apply, ← halfLineLaplace_apply]
  rw [hLK, halfLineLaplace_deriv_deriv hhP hint₀ hint₁ hint₂ hlim₀ hlim₁]
  dsimp only [α, C2]
  ring

/-- Resolved Laplace-transformed upper half-space Helmholtz equation away from the roots
$\pm \mu^+(\tau, \eta)$. -/
theorem laplace_upper_helmholtz (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) {s : ℂ}
    {hHatPos KHatPos : ℝ → ℂ} (hhP : ContDiff ℝ 2 hHatPos)
    (hODE : ∀ y > (0 : ℝ),
      (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 * hHatPos y +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatPos y -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv (deriv hHatPos) y = KHatPos y)
    (hs : s ≠ muPlus cfg τ η ∧ s ≠ -muPlus cfg τ η)
    (hint₀ : IntegrableOn (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * hHatPos y) (Ioi 0) volume)
    (hint₁ : IntegrableOn
      (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * deriv hHatPos y) (Ioi 0) volume)
    (hint₂ : IntegrableOn
      (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * deriv (deriv hHatPos) y) (Ioi 0) volume)
    (hlim₀ : Tendsto (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * hHatPos y) atTop (𝓝 0))
    (hlim₁ : Tendsto (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * deriv hHatPos y) atTop (𝓝 0)) :
    halfLineLaplace hHatPos s =
      ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 * s * hHatPos 0 +
          (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatPos 0) /
        ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 * s ^ 2 -
          (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 -
          (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2) -
      halfLineLaplace KHatPos s /
        ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 * s ^ 2 -
          (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 -
          (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2) := by
  have hden : (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * s ^ 2 -
      (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 -
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 ≠ 0 := by
    rw [ne_eq, helmholtz_upper_charPoly_eq_zero_iff]
    rintro (h1 | h2)
    · exact hs.1 h1
    · exact hs.2 h2
  have heq := laplace_upper_helmholtz_eq cfg τ η s hhP hODE hint₀ hint₁ hint₂ hlim₀ hlim₁
  rw [← sub_div, eq_div_iff hden]
  linear_combination -heq

private lemma contDiff_comp_neg {n : WithTop ℕ∞} {g : ℝ → ℂ} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun y : ℝ ↦ g (-y)) :=
  hg.comp contDiff_neg

private lemma deriv_comp_neg_apply (g : ℝ → ℂ) (y : ℝ) :
    deriv (fun t : ℝ ↦ g (-t)) y = -deriv g (-y) := by
  by_cases hg : DifferentiableAt ℝ g (-y)
  · have hc : HasDerivAt (fun t : ℝ ↦ g (-t)) ((-1 : ℝ) • deriv g (-y)) y :=
      hg.hasDerivAt.scomp y (hasDerivAt_neg y)
    simpa using hc.deriv
  · have hgn : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ g (-t)) y := fun h ↦ by
      have hy : DifferentiableAt ℝ (fun t : ℝ ↦ g (-t)) (-(-y)) := (neg_neg y).symm ▸ h
      have hcomp : HasDerivAt (fun t : ℝ ↦ g (-(-t)))
          ((-1 : ℝ) • deriv (fun t : ℝ ↦ g (-t)) (-(-y))) (-y) :=
        hy.hasDerivAt.scomp (-y) (hasDerivAt_neg (-y))
      exact hg ((hcomp.congr_of_eventuallyEq (.of_forall fun t ↦ by simp)).differentiableAt)
    rw [deriv_zero_of_not_differentiableAt hgn, deriv_zero_of_not_differentiableAt hg, neg_zero]

private lemma deriv_deriv_comp_neg_apply (g : ℝ → ℂ) (y : ℝ) :
    deriv (deriv (fun t : ℝ ↦ g (-t))) y = deriv (deriv g) (-y) := by
  have h1 : deriv (fun t : ℝ ↦ g (-t)) = -(fun t ↦ deriv g (-t)) :=
    funext fun t ↦ deriv_comp_neg_apply g t
  rw [h1, deriv.neg, deriv_comp_neg_apply, neg_neg]

/-- Laplace-transformed lower half-space Helmholtz equation for $y \mapsto \hat{h}^-(-y)$ before
division by the characteristic polynomial. -/
theorem laplace_lower_helmholtz_eq (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (s : ℂ)
    {hHatNeg KHatNeg : ℝ → ℂ} (hhN : ContDiff ℝ 2 hHatNeg)
    (hODE : ∀ x₃ < (0 : ℝ),
      (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 * hHatNeg x₃ +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatNeg x₃ -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv (deriv hHatNeg) x₃ = KHatNeg x₃)
    (hint₀ : IntegrableOn
      (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * hHatNeg (-y)) (Ioi 0) volume)
    (hint₁ : IntegrableOn
      (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * deriv hHatNeg (-y)) (Ioi 0) volume)
    (hint₂ : IntegrableOn
      (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * deriv (deriv hHatNeg) (-y)) (Ioi 0) volume)
    (hlim₀ : Tendsto (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * hHatNeg (-y)) atTop (𝓝 0))
    (hlim₁ : Tendsto
      (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * deriv hHatNeg (-y)) atTop (𝓝 0)) :
    ((τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * s ^ 2) *
        halfLineLaplace (fun y ↦ hHatNeg (-y)) s =
      halfLineLaplace (fun y ↦ KHatNeg (-y)) s -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * s * hHatNeg 0 +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatNeg 0 := by
  let gNeg : ℝ → ℂ := fun y ↦ hHatNeg (-y)
  have hgNeg : ContDiff ℝ 2 gNeg := contDiff_comp_neg hhN
  have hint₁' : IntegrableOn
      (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * deriv gNeg y) (Ioi 0) volume := by
    refine hint₁.neg.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    dsimp only [gNeg, Pi.neg_apply]; rw [deriv_comp_neg_apply]; ring
  have hint₂' : IntegrableOn
      (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * deriv (deriv gNeg) y) (Ioi 0) volume := by
    refine hint₂.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    dsimp only [gNeg]; rw [deriv_deriv_comp_neg_apply]
  have hlim₁' : Tendsto
      (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * deriv gNeg y) atTop (𝓝 0) := by
    have hneg := hlim₁.neg; rw [neg_zero] at hneg
    refine hneg.congr fun y ↦ ?_
    dsimp only [gNeg, Pi.neg_apply]; rw [deriv_comp_neg_apply]; ring
  set α : ℂ := (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 +
    (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2
  set C2 : ℂ := (cfg.magnetoAcousticSpeed : ℂ) ^ 2
  have hK_eq : EqOn (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * KHatNeg (-y))
      (fun y : ℝ ↦ α * (Complex.exp (-s * (y : ℂ)) * gNeg y) -
        C2 * (Complex.exp (-s * (y : ℂ)) * deriv (deriv gNeg) y)) (Ioi 0) := fun y hy ↦ by
    dsimp only [α, C2, gNeg]; rw [deriv_deriv_comp_neg_apply, ← hODE (-y) (neg_lt_zero.mpr hy)]
    ring
  have hLK : halfLineLaplace (fun y ↦ KHatNeg (-y)) s =
      α * halfLineLaplace gNeg s - C2 * halfLineLaplace (deriv (deriv gNeg)) s := by
    rw [halfLineLaplace_apply, setIntegral_congr_fun measurableSet_Ioi hK_eq,
      integral_sub (hint₀.const_mul α) (hint₂'.const_mul C2), integral_const_mul,
      integral_const_mul, ← halfLineLaplace_apply, ← halfLineLaplace_apply]
  have hibp := halfLineLaplace_deriv_deriv hgNeg hint₀ hint₁' hint₂' hlim₀ hlim₁'
  have hg0 : gNeg 0 = hHatNeg 0 := by simp [gNeg]
  have hdg0 : deriv gNeg 0 = -deriv hHatNeg 0 := by
    dsimp only [gNeg]; rw [deriv_comp_neg_apply, neg_zero]
  rw [hg0, hdg0] at hibp; dsimp only [gNeg] at hLK hibp; rw [hLK, hibp]; dsimp only [α, C2]; ring

/-- Resolved Laplace-transformed lower half-space Helmholtz equation for $y \mapsto \hat{h}^-(-y)$
away from the roots $\pm \mu^-(\tau, \eta)$. -/
theorem laplace_lower_helmholtz (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) {s : ℂ}
    {hHatNeg KHatNeg : ℝ → ℂ} (hhN : ContDiff ℝ 2 hHatNeg)
    (hODE : ∀ x₃ < (0 : ℝ),
      (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 * hHatNeg x₃ +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatNeg x₃ -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv (deriv hHatNeg) x₃ = KHatNeg x₃)
    (hs : s ≠ muMinus cfg τ η ∧ s ≠ -muMinus cfg τ η)
    (hint₀ : IntegrableOn
      (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * hHatNeg (-y)) (Ioi 0) volume)
    (hint₁ : IntegrableOn
      (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * deriv hHatNeg (-y)) (Ioi 0) volume)
    (hint₂ : IntegrableOn
      (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * deriv (deriv hHatNeg) (-y)) (Ioi 0) volume)
    (hlim₀ : Tendsto (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * hHatNeg (-y)) atTop (𝓝 0))
    (hlim₁ : Tendsto
      (fun y : ℝ ↦ Complex.exp (-s * (y : ℂ)) * deriv hHatNeg (-y)) atTop (𝓝 0)) :
    halfLineLaplace (fun y ↦ hHatNeg (-y)) s =
      ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 * s * hHatNeg 0 -
          (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatNeg 0) /
        ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 * s ^ 2 -
          (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 -
          (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2) -
      halfLineLaplace (fun y ↦ KHatNeg (-y)) s /
        ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 * s ^ 2 -
          (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 -
          (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2) := by
  have hden : (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * s ^ 2 -
      (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 -
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 ≠ 0 := by
    rw [ne_eq, helmholtz_lower_charPoly_eq_zero_iff]
    rintro (h1 | h2)
    · exact hs.1 h1
    · exact hs.2 h2
  have heq := laplace_lower_helmholtz_eq cfg τ η s hhN hODE hint₀ hint₁ hint₂ hlim₀ hlim₁
  rw [← sub_div, eq_div_iff hden]
  linear_combination -heq

/-! ### 3. Variation-of-Parameters Representation -/

private lemma variation_of_parameters_cosh_sinh {μ : ℂ} (hμ : μ ≠ 0) {u G : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hG : Continuous G)
    (hODE : ∀ y > (0 : ℝ), deriv (deriv u) y - μ ^ 2 * u y = -G y)
    {x₃ : ℝ} (hx₃ : 0 ≤ x₃) :
    u x₃ = u 0 * Complex.cosh (μ * (x₃ : ℂ)) +
      deriv u 0 * (Complex.sinh (μ * (x₃ : ℂ)) / μ) -
      ∫ y in (0 : ℝ)..x₃, (Complex.sinh (μ * ((x₃ - y : ℝ) : ℂ)) / μ) * G y := by
  obtain ⟨hdiff_u, hdu_c1⟩ := (contDiff_succ_iff_deriv (n := 1)).mp hu
  obtain ⟨hdiff_du, hcont_ddu⟩ := contDiff_one_iff_deriv.mp hdu_c1.2
  have hODE0 : deriv (deriv u) 0 - μ ^ 2 * u 0 = -G 0 :=
    eq_at_zero_of_eq_on_Ioi (hcont_ddu.sub (continuous_const.mul hu.continuous)) hG.neg hODE
  have hODE_nonneg : ∀ y ≥ (0 : ℝ), deriv (deriv u) y - μ ^ 2 * u y = -G y := fun y hy ↦ by
    rcases eq_or_lt_of_le hy with rfl | hgt
    · exact hODE0
    · exact hODE y hgt
  let aPlus : ℝ → ℂ := fun y ↦ Complex.exp (-μ * (y : ℂ)) * (deriv u y + μ * u y)
  let aMinus : ℝ → ℂ := fun y ↦ Complex.exp (μ * (y : ℂ)) * (deriv u y - μ * u y)
  have hdPlus : ∀ y ∈ uIcc (0 : ℝ) x₃,
      HasDerivAt aPlus (-Complex.exp (-μ * (y : ℂ)) * G y) y := fun y hy ↦ by
    rw [uIcc_of_le hx₃] at hy
    have hd1 := hasDerivAt_cexp_mul (-μ) y
    have hd2 : HasDerivAt (fun t : ℝ ↦ deriv u t + μ * u t)
        (deriv (deriv u) y + μ * deriv u y) y :=
      (hdiff_du y).hasDerivAt.add ((hdiff_u y).hasDerivAt.const_mul μ)
    refine (hd1.mul hd2).congr_deriv ?_
    linear_combination Complex.exp (-μ * (y : ℂ)) * hODE_nonneg y hy.1
  have hdMinus : ∀ y ∈ uIcc (0 : ℝ) x₃,
      HasDerivAt aMinus (-Complex.exp (μ * (y : ℂ)) * G y) y := fun y hy ↦ by
    rw [uIcc_of_le hx₃] at hy
    have hd1 := hasDerivAt_cexp_mul μ y
    have hd2 : HasDerivAt (fun t : ℝ ↦ deriv u t - μ * u t)
        (deriv (deriv u) y - μ * deriv u y) y :=
      (hdiff_du y).hasDerivAt.sub ((hdiff_u y).hasDerivAt.const_mul μ)
    refine (hd1.mul hd2).congr_deriv ?_
    linear_combination Complex.exp (μ * (y : ℂ)) * hODE_nonneg y hy.1
  have hintPlus : IntervalIntegrable
      (fun y : ℝ ↦ -Complex.exp (-μ * (y : ℂ)) * G y) volume 0 x₃ :=
    (Continuous.intervalIntegrable (by fun_prop) 0 x₃)
  have hintMinus : IntervalIntegrable
      (fun y : ℝ ↦ -Complex.exp (μ * (y : ℂ)) * G y) volume 0 x₃ :=
    (Continuous.intervalIntegrable (by fun_prop) 0 x₃)
  have hftcPlus := intervalIntegral.integral_eq_sub_of_hasDerivAt hdPlus hintPlus
  have hftcMinus := intervalIntegral.integral_eq_sub_of_hasDerivAt hdMinus hintMinus
  have hexp_cancel₁ : Complex.exp (μ * (x₃ : ℂ)) * Complex.exp (-μ * (x₃ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hexp_cancel₂ : Complex.exp (-μ * (x₃ : ℂ)) * Complex.exp (μ * (x₃ : ℂ)) = 1 := by
    rw [mul_comm, hexp_cancel₁]
  have hrelPlus : deriv u x₃ + μ * u x₃ =
      Complex.exp (μ * (x₃ : ℂ)) * (deriv u 0 + μ * u 0) -
        ∫ y in (0 : ℝ)..x₃, Complex.exp (μ * ((x₃ - y : ℝ) : ℂ)) * G y := by
    have hm := congr_arg (Complex.exp (μ * (x₃ : ℂ)) * ·) hftcPlus
    dsimp only [aPlus] at hm
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hm
    rw [← intervalIntegral.integral_const_mul] at hm
    have hcongr : (∫ y in (0 : ℝ)..x₃,
        Complex.exp (μ * (x₃ : ℂ)) * (-Complex.exp (-μ * (y : ℂ)) * G y)) =
        -(∫ y in (0 : ℝ)..x₃, Complex.exp (μ * ((x₃ - y : ℝ) : ℂ)) * G y) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have hexp : Complex.exp (μ * (x₃ : ℂ)) * Complex.exp (-μ * (y : ℂ)) =
          Complex.exp (μ * ((x₃ - y : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination -G y * hexp
    rw [hcongr, mul_sub, ← mul_assoc, hexp_cancel₁, one_mul] at hm
    linear_combination -hm
  have hrelMinus : deriv u x₃ - μ * u x₃ =
      Complex.exp (-μ * (x₃ : ℂ)) * (deriv u 0 - μ * u 0) -
        ∫ y in (0 : ℝ)..x₃, Complex.exp (-μ * ((x₃ - y : ℝ) : ℂ)) * G y := by
    have hm := congr_arg (Complex.exp (-μ * (x₃ : ℂ)) * ·) hftcMinus
    dsimp only [aMinus] at hm
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hm
    rw [← intervalIntegral.integral_const_mul] at hm
    have hcongr : (∫ y in (0 : ℝ)..x₃,
        Complex.exp (-μ * (x₃ : ℂ)) * (-Complex.exp (μ * (y : ℂ)) * G y)) =
        -(∫ y in (0 : ℝ)..x₃, Complex.exp (-μ * ((x₃ - y : ℝ) : ℂ)) * G y) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have hexp : Complex.exp (-μ * (x₃ : ℂ)) * Complex.exp (μ * (y : ℂ)) =
          Complex.exp (-μ * ((x₃ - y : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination -G y * hexp
    rw [hcongr, mul_sub, ← mul_assoc, hexp_cancel₂, one_mul] at hm
    linear_combination -hm
  have hi1 : IntervalIntegrable
      (fun y : ℝ ↦ Complex.exp (μ * ((x₃ - y : ℝ) : ℂ)) * G y) volume 0 x₃ :=
    Continuous.intervalIntegrable (by fun_prop) 0 x₃
  have hi2 : IntervalIntegrable
      (fun y : ℝ ↦ Complex.exp (-μ * ((x₃ - y : ℝ) : ℂ)) * G y) volume 0 x₃ :=
    Continuous.intervalIntegrable (by fun_prop) 0 x₃
  have hint_diff : (∫ y in (0 : ℝ)..x₃, (Complex.sinh (μ * ((x₃ - y : ℝ) : ℂ)) / μ) * G y) =
      ((∫ y in (0 : ℝ)..x₃, Complex.exp (μ * ((x₃ - y : ℝ) : ℂ)) * G y) -
        (∫ y in (0 : ℝ)..x₃, Complex.exp (-μ * ((x₃ - y : ℝ) : ℂ)) * G y)) / (2 * μ) := by
    rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [Complex.sinh]
    field_simp [hμ]
  rw [hint_diff, Complex.cosh, Complex.sinh]
  have h2μ : (2 : ℂ) * μ ≠ 0 := mul_ne_zero two_ne_zero hμ
  apply mul_left_cancel₀ h2μ
  field_simp [hμ]
  simp only [neg_mul] at hrelMinus ⊢
  linear_combination hrelPlus - hrelMinus

/-- Hyperbolic variation-of-parameters representation for any $C^2$ solution of the upper
half-space Helmholtz ODE when $\mathrm{Re}\,\tau > 0$. -/
theorem helmholtz_upper_rep_of_ode (cfg : RectilinearConfig) {τ : ℂ} {η : ℝ}
    {hHatPos KHatPos : ℝ → ℂ} (hτ : 0 < τ.re) (hhP : ContDiff ℝ 2 hHatPos)
    (hKP : Continuous KHatPos)
    (hODE : ∀ y > (0 : ℝ),
      (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 * hHatPos y +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatPos y -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv (deriv hHatPos) y = KHatPos y)
    {x₃ : ℝ} (hx₃ : 0 ≤ x₃) :
    hHatPos x₃ =
      hHatPos 0 * Complex.cosh (muPlus cfg τ η * (x₃ : ℂ)) +
        deriv hHatPos 0 * (Complex.sinh (muPlus cfg τ η * (x₃ : ℂ)) / muPlus cfg τ η) -
        ∫ y in (0 : ℝ)..x₃,
          (Complex.sinh (muPlus cfg τ η * ((x₃ - y : ℝ) : ℂ)) /
            ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 * muPlus cfg τ η)) * KHatPos y := by
  have hμ : muPlus cfg τ η ≠ 0 := fun h0 ↦ by
    have hre := re_muPlus_pos cfg η hτ
    rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hC : (cfg.magnetoAcousticSpeed : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne'
  have hODE' : ∀ y > (0 : ℝ),
      deriv (deriv hHatPos) y - muPlus cfg τ η ^ 2 * hHatPos y =
        -(KHatPos y / (cfg.magnetoAcousticSpeed : ℂ) ^ 2) := fun y hy ↦ by
    rw [muPlus_sq]
    apply mul_left_cancel₀ (pow_ne_zero 2 hC)
    field_simp [hC]
    linear_combination -(hODE y hy)
  have hrep := variation_of_parameters_cosh_sinh hμ hhP (hKP.div_const _) hODE' hx₃
  rw [hrep]
  congr 1
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  field_simp [hC, hμ]

/-- Hyperbolic variation-of-parameters representation for the upper profile of a solution to
`IsReducedFourierHelmholtzJump` when $\mathrm{Re}\,\tau > 0$. -/
theorem helmholtz_upper_rep (cfg : RectilinearConfig) {τ : ℂ} {η : ℝ} {fHat : ℂ}
    {hHatPos hHatNeg KHatPos KHatNeg : ℝ → ℂ} (hτ : 0 < τ.re)
    (hhP : ContDiff ℝ 2 hHatPos) (hKP : Continuous KHatPos)
    (hJump : IsReducedFourierHelmholtzJump cfg τ η fHat hHatPos hHatNeg KHatPos KHatNeg)
    {x₃ : ℝ} (hx₃ : 0 ≤ x₃) :
    hHatPos x₃ =
      hHatPos 0 * Complex.cosh (muPlus cfg τ η * (x₃ : ℂ)) +
        deriv hHatPos 0 * (Complex.sinh (muPlus cfg τ η * (x₃ : ℂ)) / muPlus cfg τ η) -
        ∫ y in (0 : ℝ)..x₃,
          (Complex.sinh (muPlus cfg τ η * ((x₃ - y : ℝ) : ℂ)) /
            ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 * muPlus cfg τ η)) * KHatPos y :=
  helmholtz_upper_rep_of_ode cfg hτ hhP hKP (isReducedFourierHelmholtzJump_iff _ _ _ _ _ _ _ _ |>.mp
    hJump).1 hx₃

/-- Hyperbolic variation-of-parameters representation for any $C^2$ solution of the lower
half-space Helmholtz ODE evaluated at $-x_3$ ($x_3 \ge 0$) when $\mathrm{Re}\,\tau > 0$. -/
theorem helmholtz_lower_rep_of_ode (cfg : RectilinearConfig) {τ : ℂ} {η : ℝ}
    {hHatNeg KHatNeg : ℝ → ℂ} (hτ : 0 < τ.re) (hhN : ContDiff ℝ 2 hHatNeg)
    (hKN : Continuous KHatNeg)
    (hODE : ∀ z < (0 : ℝ),
      (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 * hHatNeg z +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatNeg z -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv (deriv hHatNeg) z = KHatNeg z)
    {x₃ : ℝ} (hx₃ : 0 ≤ x₃) :
    hHatNeg (-x₃) =
      hHatNeg 0 * Complex.cosh (muMinus cfg τ η * (x₃ : ℂ)) -
        deriv hHatNeg 0 * (Complex.sinh (muMinus cfg τ η * (x₃ : ℂ)) / muMinus cfg τ η) -
        ∫ y in (0 : ℝ)..x₃,
          (Complex.sinh (muMinus cfg τ η * ((x₃ - y : ℝ) : ℂ)) /
            ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 * muMinus cfg τ η)) * KHatNeg (-y) := by
  have hμ : muMinus cfg τ η ≠ 0 := fun h0 ↦ by
    have hre := re_muMinus_pos cfg η hτ
    rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hC : (cfg.magnetoAcousticSpeed : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne'
  let gNeg : ℝ → ℂ := fun y ↦ hHatNeg (-y)
  have hgNeg : ContDiff ℝ 2 gNeg := contDiff_comp_neg hhN
  have hKNeg : Continuous (fun y : ℝ ↦ KHatNeg (-y) / (cfg.magnetoAcousticSpeed : ℂ) ^ 2) :=
    (hKN.comp continuous_neg).div_const _
  have hODE' : ∀ y > (0 : ℝ),
      deriv (deriv gNeg) y - muMinus cfg τ η ^ 2 * gNeg y =
        -(KHatNeg (-y) / (cfg.magnetoAcousticSpeed : ℂ) ^ 2) := fun y hy ↦ by
    dsimp only [gNeg]
    rw [deriv_deriv_comp_neg_apply, muMinus_sq]
    apply mul_left_cancel₀ (pow_ne_zero 2 hC)
    field_simp [hC]
    linear_combination -(hODE (-y) (neg_lt_zero.mpr hy))
  have hrep := variation_of_parameters_cosh_sinh hμ hgNeg hKNeg hODE' hx₃
  dsimp only [gNeg] at hrep
  rw [hrep, deriv_comp_neg_apply, neg_zero]
  have hcongr : (∫ y in (0 : ℝ)..x₃,
      (Complex.sinh (muMinus cfg τ η * ((x₃ - y : ℝ) : ℂ)) / muMinus cfg τ η) *
        (KHatNeg (-y) / (cfg.magnetoAcousticSpeed : ℂ) ^ 2)) =
      (∫ y in (0 : ℝ)..x₃,
        (Complex.sinh (muMinus cfg τ η * ((x₃ - y : ℝ) : ℂ)) /
          ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 * muMinus cfg τ η)) * KHatNeg (-y)) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    field_simp [hC, hμ]
  rw [hcongr]
  ring

/-- Hyperbolic variation-of-parameters representation for the lower profile of a solution to
`IsReducedFourierHelmholtzJump` when $\mathrm{Re}\,\tau > 0$. -/
theorem helmholtz_lower_rep (cfg : RectilinearConfig) {τ : ℂ} {η : ℝ} {fHat : ℂ}
    {hHatPos hHatNeg KHatPos KHatNeg : ℝ → ℂ} (hτ : 0 < τ.re)
    (hhN : ContDiff ℝ 2 hHatNeg) (hKN : Continuous KHatNeg)
    (hJump : IsReducedFourierHelmholtzJump cfg τ η fHat hHatPos hHatNeg KHatPos KHatNeg)
    {x₃ : ℝ} (hx₃ : 0 ≤ x₃) :
    hHatNeg (-x₃) =
      hHatNeg 0 * Complex.cosh (muMinus cfg τ η * (x₃ : ℂ)) -
        deriv hHatNeg 0 * (Complex.sinh (muMinus cfg τ η * (x₃ : ℂ)) / muMinus cfg τ η) -
        ∫ y in (0 : ℝ)..x₃,
          (Complex.sinh (muMinus cfg τ η * ((x₃ - y : ℝ) : ℂ)) /
            ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 * muMinus cfg τ η)) * KHatNeg (-y) :=
  helmholtz_lower_rep_of_ode cfg hτ hhN hKN (isReducedFourierHelmholtzJump_iff _ _ _ _ _ _ _ _ |>.mp
    hJump).2.1 hx₃

/-! ### 4. Asymptotic Convolution, Boundary System, and ODE Front Equation -/

private lemma exists_norm_bound_on_Ici_zero {g : ℝ → ℂ} (hg : Continuous g)
    (hlim : Tendsto g atTop (𝓝 0)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y ≥ (0 : ℝ), ‖g y‖ ≤ K := by
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let M : ℝ := max M₀ 0
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) M) hg.continuousOn
  refine ⟨max (max B 1) 0, le_max_right _ _, fun y hy ↦ ?_⟩
  rcases le_or_gt y M with hle | hgt
  · exact (hB y ⟨hy, hle⟩).trans ((le_max_left B 1).trans (le_max_left _ 0))
  · have hyM₀ : M₀ ≤ y := (le_max_left M₀ 0).trans hgt.le
    have hlt := hM₀ y hyM₀
    rw [dist_zero_right] at hlt
    exact hlt.le.trans ((le_max_right B 1).trans (le_max_left _ 0))

private lemma norm_cexp_neg_mul_ofReal (μ : ℂ) (t : ℝ) :
    ‖Complex.exp (-μ * (t : ℂ))‖ = Real.exp (-μ.re * t) := by
  rw [Complex.norm_exp]
  congr 1
  simp

private lemma tendsto_cexp_neg_mul_atTop {μ : ℂ} (hμ : 0 < μ.re) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-μ * (t : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_cexp_neg_mul_ofReal]
  exact Real.tendsto_exp_atBot.comp
    (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ))

/-- Exponential half-line integrability of $y \mapsto e^{-\mu y} g(y)$ on $(0, \infty)$ for
$\mathrm{Re}\,\mu > 0$ and continuous $g$ vanishing at $+\infty$. -/
theorem integrableOn_exp_neg_mul_of_tendsto_zero {μ : ℂ} (hμ : 0 < μ.re) {g : ℝ → ℂ}
    (hg : Continuous g) (hlim : Tendsto g atTop (𝓝 0)) :
    IntegrableOn (fun y : ℝ ↦ Complex.exp (-μ * (y : ℂ)) * g y) (Ioi 0) volume := by
  obtain ⟨K, _, hK⟩ := exists_norm_bound_on_Ici_zero hg hlim
  have hdom : IntegrableOn (fun y : ℝ ↦ K * Real.exp (-μ.re * y)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0).const_mul K
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ Complex.exp (-μ * (y : ℂ)) * g y) (volume.restrict (Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [norm_mul, norm_cexp_neg_mul_ofReal, mul_comm]
  exact mul_le_mul_of_nonneg_right (hK y hy.out.le) (Real.exp_pos _).le

/-- Asymptotic vanishing $\lim_{x_3 \to +\infty} \int_0^{x_3} e^{-\mu(x_3 - y)} g(y)\,dy = 0$ for
$\mathrm{Re}\,\mu > 0$ and continuous $g$ satisfying $\lim_{y \to +\infty} g(y) = 0$. -/
theorem tendsto_exp_conv_zero {μ : ℂ} (hμ : 0 < μ.re) {g : ℝ → ℂ}
    (hg : Continuous g) (hlim : Tendsto g atTop (𝓝 0)) :
    Tendsto
      (fun x₃ : ℝ ↦ ∫ y in (0 : ℝ)..x₃, Complex.exp (-μ * ((x₃ - y : ℝ) : ℂ)) * g y)
      atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_bound_on_Ici_zero hg hlim
  set r : ℝ := μ.re
  have hr : 0 < r := hμ
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < r * ε / 3 := by positivity
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hlim (r * ε / 3) hδ
  let T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right T₀ 0
  have hdecay : Tendsto
      (fun x₃ : ℝ ↦ (K * T * Real.exp (r * T)) * Real.exp (-r * x₃)) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))).const_mul
        (K * T * Real.exp (r * T))
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hdecay (ε / 3) (by positivity)
  refine ⟨max T T₁, fun x₃ hx₃ ↦ ?_⟩
  have hxT : T ≤ x₃ := (le_max_left T T₁).trans hx₃
  have hxT₁ : T₁ ≤ x₃ := (le_max_right T T₁).trans hx₃
  rw [dist_zero_right]
  let φ : ℝ → ℂ := fun y ↦ Complex.exp (-μ * ((x₃ - y : ℝ) : ℂ)) * g y
  have hφ_cont : Continuous φ := by unfold φ; fun_prop
  have hsplit : (∫ y in (0 : ℝ)..x₃, φ y) =
      (∫ y in (0 : ℝ)..T, φ y) + (∫ y in T..x₃, φ y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable 0 T) (hφ_cont.intervalIntegrable T x₃)).symm
  have hI₁ : ‖∫ y in (0 : ℝ)..T, φ y‖ < ε / 3 := by
    have hbnd : ∀ y ∈ Ioc (0 : ℝ) T, ‖φ y‖ ≤ K * Real.exp (-r * (x₃ - T)) := fun y hy ↦ by
      dsimp only [φ]
      rw [norm_mul, norm_cexp_neg_mul_ofReal]
      have hexp_le : Real.exp (-r * (x₃ - y)) ≤ Real.exp (-r * (x₃ - T)) :=
        Real.exp_le_exp.mpr (by nlinarith [hy.2])
      exact (mul_le_mul hexp_le (hK y hy.1.le) (norm_nonneg _) (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (C := K * Real.exp (-r * (x₃ - T))) fun y hy ↦ by
        rw [uIoc_of_le hT_nn] at hy; exact hbnd y hy
    rw [sub_zero, abs_of_nonneg hT_nn] at hle
    have hrew : K * Real.exp (-r * (x₃ - T)) * T =
        (K * T * Real.exp (r * T)) * Real.exp (-r * x₃) := by
      rw [show -r * (x₃ - T) = r * T + (-r * x₃) by ring, Real.exp_add]; ring
    rw [hrew] at hle
    have hlt := hT₁ x₃ hxT₁
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK0 hT_nn) (Real.exp_pos _).le)
        (Real.exp_pos _).le)] at hlt
    exact hle.trans_lt hlt
  have hI₂ : ‖∫ y in T..x₃, φ y‖ ≤ ε / 3 := by
    have hdom_int : IntervalIntegrable
        (fun y : ℝ ↦ (r * ε / 3) * Real.exp (-r * (x₃ - y))) volume T x₃ :=
      Continuous.intervalIntegrable (by fun_prop) T x₃
    have hbnd₂ : ∀ y ∈ Ioc T x₃,
        ‖φ y‖ ≤ (r * ε / 3) * Real.exp (-r * (x₃ - y)) := fun y hy ↦ by
      dsimp only [φ]
      rw [norm_mul, norm_cexp_neg_mul_ofReal, mul_comm]
      have hyT₀ : T₀ ≤ y := (le_max_left T₀ 0).trans hy.1.le
      have hgy := hT₀ y hyT₀
      rw [dist_zero_right] at hgy
      exact mul_le_mul_of_nonneg_right hgy.le (Real.exp_pos _).le
    have hle := intervalIntegral.norm_integral_le_of_norm_le hxT
      (Filter.Eventually.of_forall fun y hy ↦ hbnd₂ y hy) hdom_int
    have hprim : ∀ y ∈ uIcc T x₃,
        HasDerivAt (fun t : ℝ ↦ Real.exp (-r * (x₃ - t)) / r)
          (Real.exp (-r * (x₃ - y))) y := fun y _ ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ -r * (x₃ - t)) r y := by
        simpa using ((hasDerivAt_id y).const_sub x₃).const_mul (-r)
      refine (hd.exp.div_const r).congr_deriv ?_
      field_simp [hr.ne']
    have heval : (∫ y in T..x₃, Real.exp (-r * (x₃ - y))) =
        (1 - Real.exp (-r * (x₃ - T))) / r := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
        (Continuous.intervalIntegrable (by fun_prop) T x₃)]
      simp only [sub_self, mul_zero, Real.exp_zero]
      ring
    rw [intervalIntegral.integral_const_mul, heval] at hle
    have hexp_pos : 0 ≤ Real.exp (-r * (x₃ - T)) := (Real.exp_pos _).le
    have hval : (r * ε / 3) * ((1 - Real.exp (-r * (x₃ - T))) / r) ≤ ε / 3 := by
      have h1 : 1 - Real.exp (-r * (x₃ - T)) ≤ 1 := by linarith
      calc (r * ε / 3) * ((1 - Real.exp (-r * (x₃ - T))) / r)
          = (ε / 3) * (1 - Real.exp (-r * (x₃ - T))) := by field_simp [hr.ne']
        _ ≤ (ε / 3) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ε / 3 := mul_one _
    exact hle.trans hval
  rw [hsplit]
  calc ‖(∫ y in (0 : ℝ)..T, φ y) + (∫ y in T..x₃, φ y)‖
      ≤ ‖∫ y in (0 : ℝ)..T, φ y‖ + ‖∫ y in T..x₃, φ y‖ := norm_add_le _ _
    _ < ε / 3 + ε / 3 := add_lt_add_of_lt_of_le hI₁ hI₂
    _ < ε := by linarith

/-- Upper half-space asymptotic convolution limit for $\mu^+(\tau, \eta)$ when
$\mathrm{Re}\,\tau > 0$. -/
theorem tendsto_exp_conv_muPlus_zero (cfg : RectilinearConfig) {τ : ℂ} {η : ℝ}
    {KHatPos : ℝ → ℂ} (hτ : 0 < τ.re) (hKP : Continuous KHatPos)
    (hlim : Tendsto KHatPos atTop (𝓝 0)) :
    Tendsto (fun x₃ : ℝ ↦
      ∫ y in (0 : ℝ)..x₃, Complex.exp (-muPlus cfg τ η * ((x₃ - y : ℝ) : ℂ)) * KHatPos y)
      atTop (𝓝 0) :=
  tendsto_exp_conv_zero (re_muPlus_pos cfg η hτ) hKP hlim

/-- Lower half-space asymptotic convolution limit for $\mu^-(\tau, \eta)$ when
$\mathrm{Re}\,\tau > 0$. -/
theorem tendsto_exp_conv_muMinus_zero (cfg : RectilinearConfig) {τ : ℂ} {η : ℝ}
    {KHatNeg : ℝ → ℂ} (hτ : 0 < τ.re) (hKN : Continuous KHatNeg)
    (hlim : Tendsto (fun y : ℝ ↦ KHatNeg (-y)) atTop (𝓝 0)) :
    Tendsto (fun x₃ : ℝ ↦
      ∫ y in (0 : ℝ)..x₃,
        Complex.exp (-muMinus cfg τ η * ((x₃ - y : ℝ) : ℂ)) * KHatNeg (-y))
      atTop (𝓝 0) :=
  tendsto_exp_conv_zero (re_muMinus_pos cfg η hτ) (hKN.comp continuous_neg) hlim

private lemma asymptotic_boundary_relation {μ C2 : ℂ} (hμ : 0 < μ.re) (hC2 : C2 ≠ 0)
    {u K : ℝ → ℂ} (hK_cont : Continuous K)
    (hu_lim : Tendsto u atTop (𝓝 0)) (hK_lim : Tendsto K atTop (𝓝 0))
    (hrep : ∀ x₃ ≥ (0 : ℝ),
      u x₃ = u 0 * Complex.cosh (μ * (x₃ : ℂ)) +
        deriv u 0 * (Complex.sinh (μ * (x₃ : ℂ)) / μ) -
        ∫ y in (0 : ℝ)..x₃, (Complex.sinh (μ * ((x₃ - y : ℝ) : ℂ)) / (C2 * μ)) * K y) :
    u 0 + deriv u 0 / μ -
      ((C2 * μ)⁻¹ * ∫ y in Ioi (0 : ℝ), Complex.exp (-μ * (y : ℂ)) * K y) = 0 := by
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hμ; exact lt_irrefl 0 hμ
  have h2μ : 0 < (2 * μ).re := by simp [hμ]
  have hexp1 : Tendsto (fun x₃ : ℝ ↦ Complex.exp (-μ * (x₃ : ℂ))) atTop (𝓝 0) :=
    tendsto_cexp_neg_mul_atTop hμ
  have hexp2 : Tendsto (fun x₃ : ℝ ↦ Complex.exp (-(2 * μ) * (x₃ : ℂ))) atTop (𝓝 0) :=
    tendsto_cexp_neg_mul_atTop h2μ
  have hint_Ioi : IntegrableOn (fun y : ℝ ↦ Complex.exp (-μ * (y : ℂ)) * K y) (Ioi 0) volume :=
    integrableOn_exp_neg_mul_of_tendsto_zero hμ hK_cont hK_lim
  have ht_lap : Tendsto
      (fun x₃ : ℝ ↦ ∫ y in (0 : ℝ)..x₃, Complex.exp (-μ * (y : ℂ)) * K y)
      atTop (𝓝 (∫ y in Ioi (0 : ℝ), Complex.exp (-μ * (y : ℂ)) * K y)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi Filter.tendsto_id
  have ht_conv : Tendsto
      (fun x₃ : ℝ ↦ ∫ y in (0 : ℝ)..x₃, Complex.exp (-μ * ((x₃ - y : ℝ) : ℂ)) * K y)
      atTop (𝓝 0) :=
    tendsto_exp_conv_zero hμ hK_cont hK_lim
  have ht_lhs : Tendsto
      (fun x₃ : ℝ ↦ 2 * Complex.exp (-μ * (x₃ : ℂ)) * u x₃) atTop (𝓝 0) := by
    simpa using (hexp1.const_mul 2).mul hu_lim
  let rhsFun : ℝ → ℂ := fun x₃ ↦
    u 0 * (1 + Complex.exp (-(2 * μ) * (x₃ : ℂ))) +
      (deriv u 0 / μ) * (1 - Complex.exp (-(2 * μ) * (x₃ : ℂ))) -
      (C2 * μ)⁻¹ * ((∫ y in (0 : ℝ)..x₃, Complex.exp (-μ * (y : ℂ)) * K y) -
        Complex.exp (-μ * (x₃ : ℂ)) *
          (∫ y in (0 : ℝ)..x₃, Complex.exp (-μ * ((x₃ - y : ℝ) : ℂ)) * K y))
  have ht_rhs : Tendsto rhsFun atTop
      (𝓝 (u 0 + deriv u 0 / μ -
        ((C2 * μ)⁻¹ * ∫ y in Ioi (0 : ℝ), Complex.exp (-μ * (y : ℂ)) * K y))) := by
    dsimp only [rhsFun]
    have h1 : Tendsto (fun x₃ : ℝ ↦ u 0 * (1 + Complex.exp (-(2 * μ) * (x₃ : ℂ))))
        atTop (𝓝 (u 0)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℂ))).add hexp2).const_mul (u 0)
    have h2 : Tendsto (fun x₃ : ℝ ↦ (deriv u 0 / μ) * (1 - Complex.exp (-(2 * μ) * (x₃ : ℂ))))
        atTop (𝓝 (deriv u 0 / μ)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub hexp2).const_mul (deriv u 0 / μ)
    have h3 : Tendsto (fun x₃ : ℝ ↦
        (C2 * μ)⁻¹ * ((∫ y in (0 : ℝ)..x₃, Complex.exp (-μ * (y : ℂ)) * K y) -
          Complex.exp (-μ * (x₃ : ℂ)) *
            (∫ y in (0 : ℝ)..x₃, Complex.exp (-μ * ((x₃ - y : ℝ) : ℂ)) * K y)))
        atTop (𝓝 ((C2 * μ)⁻¹ * ∫ y in Ioi (0 : ℝ), Complex.exp (-μ * (y : ℂ)) * K y)) := by
      simpa using (ht_lap.sub (hexp1.mul ht_conv)).const_mul (C2 * μ)⁻¹
    exact (h1.add h2).sub h3
  have hev : (fun x₃ : ℝ ↦ 2 * Complex.exp (-μ * (x₃ : ℂ)) * u x₃) =ᶠ[atTop] rhsFun := by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with x₃ hx₃
    dsimp only [rhsFun]
    rw [hrep x₃ hx₃, mul_sub, ← intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable
        (fun y : ℝ ↦ Complex.exp (-μ * (y : ℂ)) * K y) volume 0 x₃ :=
      Continuous.intervalIntegrable (by fun_prop) 0 x₃
    have hi2 : IntervalIntegrable
        (fun y : ℝ ↦ Complex.exp (-μ * (x₃ : ℂ)) *
          (Complex.exp (-μ * ((x₃ - y : ℝ) : ℂ)) * K y)) volume 0 x₃ :=
      Continuous.intervalIntegrable (by fun_prop) 0 x₃
    have hint_eq : (∫ y in (0 : ℝ)..x₃, 2 * Complex.exp (-μ * (x₃ : ℂ)) *
        ((Complex.sinh (μ * ((x₃ - y : ℝ) : ℂ)) / (C2 * μ)) * K y)) =
        (C2 * μ)⁻¹ * ((∫ y in (0 : ℝ)..x₃, Complex.exp (-μ * (y : ℂ)) * K y) -
          Complex.exp (-μ * (x₃ : ℂ)) *
            (∫ y in (0 : ℝ)..x₃, Complex.exp (-μ * ((x₃ - y : ℝ) : ℂ)) * K y)) := by
      rw [← intervalIntegral.integral_const_mul (Complex.exp (-μ * (x₃ : ℂ))),
        ← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have he1 : Complex.exp (-μ * (x₃ : ℂ)) * Complex.exp (μ * ((x₃ - y : ℝ) : ℂ)) =
          Complex.exp (-μ * (y : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [Complex.sinh]
      field_simp [hC2, hμ_ne]
      simp only [neg_mul] at he1 ⊢
      linear_combination K y * he1
    have hc1 : Complex.exp (-μ * (x₃ : ℂ)) * Complex.exp (μ * (x₃ : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hc2 : Complex.exp (-μ * (x₃ : ℂ)) ^ 2 = Complex.exp (-(2 * μ) * (x₃ : ℂ)) := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    rw [hint_eq]
    congr 1
    rw [Complex.cosh, Complex.sinh]
    field_simp [hμ_ne]
    simp only [neg_mul, mul_assoc] at hc1 hc2 ⊢
    linear_combination (u 0 * μ + deriv u 0) * hc1 + (u 0 * μ - deriv u 0) * hc2
  exact (tendsto_nhds_unique (ht_lhs.congr' hev) ht_rhs).symm

/-- Asymptotic Dirichlet-to-Neumann relation at $x_3 = 0^+$ for the upper Helmholtz profile when
$\mathrm{Re}\,\tau > 0$, $\hat{h}^+(y) \to 0$, and $\hat{\mathcal{K}}^+(y) \to 0$ as
$y \to +\infty$. -/
theorem helmholtz_upper_boundary_rel (cfg : RectilinearConfig) {τ : ℂ} {η : ℝ}
    {hHatPos KHatPos : ℝ → ℂ} (hτ : 0 < τ.re) (hhP : ContDiff ℝ 2 hHatPos)
    (hKP : Continuous KHatPos)
    (hODE : ∀ y > (0 : ℝ),
      (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 * hHatPos y +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatPos y -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv (deriv hHatPos) y = KHatPos y)
    (hhP_lim : Tendsto hHatPos atTop (𝓝 0))
    (hKP_lim : Tendsto KHatPos atTop (𝓝 0)) :
    hHatPos 0 + deriv hHatPos 0 / muPlus cfg τ η -
      (((cfg.magnetoAcousticSpeed : ℂ) ^ 2 * muPlus cfg τ η)⁻¹ *
        ∫ y in Ioi (0 : ℝ), Complex.exp (-muPlus cfg τ η * (y : ℂ)) * KHatPos y) = 0 := by
  have hC2 : (cfg.magnetoAcousticSpeed : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne')
  exact asymptotic_boundary_relation (re_muPlus_pos cfg η hτ) hC2 hKP hhP_lim hKP_lim
    fun x₃ hx₃ ↦ helmholtz_upper_rep_of_ode cfg hτ hhP hKP hODE hx₃

/-- Asymptotic Dirichlet-to-Neumann relation at $x_3 = 0^-$ for the lower Helmholtz profile when
$\mathrm{Re}\,\tau > 0$, $\hat{h}^-(-y) \to 0$, and $\hat{\mathcal{K}}^-(-y) \to 0$ as
$y \to +\infty$. -/
theorem helmholtz_lower_boundary_rel (cfg : RectilinearConfig) {τ : ℂ} {η : ℝ}
    {hHatNeg KHatNeg : ℝ → ℂ} (hτ : 0 < τ.re) (hhN : ContDiff ℝ 2 hHatNeg)
    (hKN : Continuous KHatNeg)
    (hODE : ∀ z < (0 : ℝ),
      (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 * hHatNeg z +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHatNeg z -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv (deriv hHatNeg) z = KHatNeg z)
    (hhN_lim : Tendsto (fun y : ℝ ↦ hHatNeg (-y)) atTop (𝓝 0))
    (hKN_lim : Tendsto (fun y : ℝ ↦ KHatNeg (-y)) atTop (𝓝 0)) :
    hHatNeg 0 - deriv hHatNeg 0 / muMinus cfg τ η -
      (((cfg.magnetoAcousticSpeed : ℂ) ^ 2 * muMinus cfg τ η)⁻¹ *
        ∫ y in Ioi (0 : ℝ), Complex.exp (-muMinus cfg τ η * (y : ℂ)) * KHatNeg (-y)) = 0 := by
  have hC2 : (cfg.magnetoAcousticSpeed : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne')
  have hKN' : Continuous (fun y : ℝ ↦ KHatNeg (-y)) := hKN.comp continuous_neg
  have hrel := asymptotic_boundary_relation (re_muMinus_pos cfg η hτ) hC2 hKN' hhN_lim hKN_lim
    fun x₃ hx₃ ↦ by
      rw [neg_zero, deriv_comp_neg_apply, neg_zero, neg_mul, ← sub_eq_add_neg]
      exact helmholtz_lower_rep_of_ode cfg hτ hhN hKN hODE hx₃
  rw [neg_zero, deriv_comp_neg_apply, neg_zero, neg_div, ← sub_eq_add_neg] at hrel
  exact hrel

/-- Nonlocal normal-mode forcing functional $W(\tau, \eta)$ combining the upper and lower
exponential half-line integrals of $\hat{\mathcal{K}}^\pm$. -/
def normalModeForcingW (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ)
    (KHatPos KHatNeg : ℝ → ℂ) : ℂ :=
  ((muPlus cfg τ η * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
    ∫ y in Ioi (0 : ℝ), Complex.exp (-muPlus cfg τ η * (y : ℂ)) * KHatPos y) -
  ((muMinus cfg τ η * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
    ∫ y in Ioi (0 : ℝ), Complex.exp (-muMinus cfg τ η * (y : ℂ)) * KHatNeg (-y))

theorem normalModeForcingW_def :
    normalModeForcingW = fun cfg τ η KHatPos KHatNeg ↦
      ((muPlus cfg τ η * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
        ∫ y in Ioi (0 : ℝ), Complex.exp (-muPlus cfg τ η * (y : ℂ)) * KHatPos y) -
      ((muMinus cfg τ η * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
        ∫ y in Ioi (0 : ℝ), Complex.exp (-muMinus cfg τ η * (y : ℂ)) * KHatNeg (-y)) := by
  unfold normalModeForcingW; rfl

@[simp, grind =]
theorem normalModeForcingW_apply (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ)
    (KHatPos KHatNeg : ℝ → ℂ) :
    normalModeForcingW cfg τ η KHatPos KHatNeg =
      ((muPlus cfg τ η * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
        ∫ y in Ioi (0 : ℝ), Complex.exp (-muPlus cfg τ η * (y : ℂ)) * KHatPos y) -
      ((muMinus cfg τ η * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
        ∫ y in Ioi (0 : ℝ), Complex.exp (-muMinus cfg τ η * (y : ℂ)) * KHatNeg (-y)) := by
  rw [normalModeForcingW_def]

/-- Expression of `normalModeForcingW` in terms of `halfLineLaplace` evaluated at
$\mu^+(\tau, \eta)$ and $\mu^-(\tau, \eta)$. -/
theorem normalModeForcingW_eq_halfLineLaplace (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ)
    (KHatPos KHatNeg : ℝ → ℂ) :
    normalModeForcingW cfg τ η KHatPos KHatNeg =
      (muPlus cfg τ η * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
        halfLineLaplace KHatPos (muPlus cfg τ η) -
      (muMinus cfg τ η * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
        halfLineLaplace (fun y ↦ KHatNeg (-y)) (muMinus cfg τ η) := by
  rw [normalModeForcingW_apply, halfLineLaplace_apply, halfLineLaplace_apply]

/-- Four-by-four linear algebraic boundary system at $x_3 = 0$ coupling the interface traces
$\hat{h}^\pm(0)$ and normal derivatives $\partial_3 \hat{h}^\pm(0)$ to $\hat{f}$ and the half-line
Laplace integrals of $\hat{\mathcal{K}}^\pm$. -/
def SatisfiesBoundarySystem413 (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (fHat : ℂ)
    (hHatPos hHatNeg KHatPos KHatNeg : ℝ → ℂ) : Prop :=
  (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * hHatPos 0 -
    (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * hHatNeg 0 = 0 ∧
  (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatPos 0 -
    (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatNeg 0 =
    -4 * I * τ * (η : ℂ) * fHat * (cfg.v₁Pos : ℂ) ∧
  muPlus cfg τ η * hHatPos 0 + deriv hHatPos 0 =
    ((cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
      ∫ y in Ioi (0 : ℝ), Complex.exp (-muPlus cfg τ η * (y : ℂ)) * KHatPos y ∧
  muMinus cfg τ η * hHatNeg 0 - deriv hHatNeg 0 =
    ((cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
      ∫ y in Ioi (0 : ℝ), Complex.exp (-muMinus cfg τ η * (y : ℂ)) * KHatNeg (-y)

theorem satisfiesBoundarySystem413_def (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (fHat : ℂ)
    (hHatPos hHatNeg KHatPos KHatNeg : ℝ → ℂ) :
    SatisfiesBoundarySystem413 cfg τ η fHat hHatPos hHatNeg KHatPos KHatNeg =
      ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 * hHatPos 0 -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * hHatNeg 0 = 0 ∧
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatPos 0 -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatNeg 0 =
        -4 * I * τ * (η : ℂ) * fHat * (cfg.v₁Pos : ℂ) ∧
      muPlus cfg τ η * hHatPos 0 + deriv hHatPos 0 =
        ((cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
          ∫ y in Ioi (0 : ℝ), Complex.exp (-muPlus cfg τ η * (y : ℂ)) * KHatPos y ∧
      muMinus cfg τ η * hHatNeg 0 - deriv hHatNeg 0 =
        ((cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
          ∫ y in Ioi (0 : ℝ), Complex.exp (-muMinus cfg τ η * (y : ℂ)) * KHatNeg (-y)) := by
  unfold SatisfiesBoundarySystem413; rfl

@[simp, grind =]
theorem satisfiesBoundarySystem413_iff (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (fHat : ℂ)
    (hHatPos hHatNeg KHatPos KHatNeg : ℝ → ℂ) :
    SatisfiesBoundarySystem413 cfg τ η fHat hHatPos hHatNeg KHatPos KHatNeg ↔
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * hHatPos 0 -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * hHatNeg 0 = 0 ∧
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatPos 0 -
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatNeg 0 =
        -4 * I * τ * (η : ℂ) * fHat * (cfg.v₁Pos : ℂ) ∧
      muPlus cfg τ η * hHatPos 0 + deriv hHatPos 0 =
        ((cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
          ∫ y in Ioi (0 : ℝ), Complex.exp (-muPlus cfg τ η * (y : ℂ)) * KHatPos y ∧
      muMinus cfg τ η * hHatNeg 0 - deriv hHatNeg 0 =
        ((cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
          ∫ y in Ioi (0 : ℝ), Complex.exp (-muMinus cfg τ η * (y : ℂ)) * KHatNeg (-y) := by
  rw [satisfiesBoundarySystem413_def]

/-- Derivation of `SatisfiesBoundarySystem413` from the reduced Helmholtz jump conditions and the
asymptotic Dirichlet-to-Neumann relations on both half-spaces when $\mathrm{Re}\,\tau > 0$. -/
theorem satisfiesBoundarySystem413_of_boundary_rel (cfg : RectilinearConfig) {τ : ℂ} {η : ℝ}
    {fHat : ℂ} {hHatPos hHatNeg KHatPos KHatNeg : ℝ → ℂ} (hτ : 0 < τ.re)
    (hJump : IsReducedFourierHelmholtzJump cfg τ η fHat hHatPos hHatNeg KHatPos KHatNeg)
    (hRelP : hHatPos 0 + deriv hHatPos 0 / muPlus cfg τ η -
      (((cfg.magnetoAcousticSpeed : ℂ) ^ 2 * muPlus cfg τ η)⁻¹ *
        ∫ y in Ioi (0 : ℝ), Complex.exp (-muPlus cfg τ η * (y : ℂ)) * KHatPos y) = 0)
    (hRelN : hHatNeg 0 - deriv hHatNeg 0 / muMinus cfg τ η -
      (((cfg.magnetoAcousticSpeed : ℂ) ^ 2 * muMinus cfg τ η)⁻¹ *
        ∫ y in Ioi (0 : ℝ), Complex.exp (-muMinus cfg τ η * (y : ℂ)) * KHatNeg (-y)) = 0) :
    SatisfiesBoundarySystem413 cfg τ η fHat hHatPos hHatNeg KHatPos KHatNeg := by
  have hμP : muPlus cfg τ η ≠ 0 := fun h0 ↦ by
    have hre := re_muPlus_pos cfg η hτ
    rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hμN : muMinus cfg τ η ≠ 0 := fun h0 ↦ by
    have hre := re_muMinus_pos cfg η hτ
    rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hC : (cfg.magnetoAcousticSpeed : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne'
  rw [isReducedFourierHelmholtzJump_iff] at hJump
  obtain ⟨_, _, hJ0, hJ1⟩ := hJump
  rw [satisfiesBoundarySystem413_iff]
  refine ⟨hJ0, hJ1, ?_, ?_⟩
  · have hm := congr_arg (muPlus cfg τ η * ·) hRelP
    field_simp [hμP, hC] at hm ⊢
    linear_combination hm
  · have hm := congr_arg (muMinus cfg τ η * ·) hRelN
    field_simp [hμN, hC] at hm ⊢
    linear_combination hm

/-- Derivation of `SatisfiesBoundarySystem413` from `IsReducedFourierHelmholtzJump` and decay of
the normal profiles and forcing terms at infinity when $\mathrm{Re}\,\tau > 0$. -/
theorem satisfiesBoundarySystem413_of_reducedHelmholtzJump (cfg : RectilinearConfig) {τ : ℂ}
    {η : ℝ} {fHat : ℂ} {hHatPos hHatNeg KHatPos KHatNeg : ℝ → ℂ} (hτ : 0 < τ.re)
    (hhP : ContDiff ℝ 2 hHatPos) (hhN : ContDiff ℝ 2 hHatNeg)
    (hKP : Continuous KHatPos) (hKN : Continuous KHatNeg)
    (hJump : IsReducedFourierHelmholtzJump cfg τ η fHat hHatPos hHatNeg KHatPos KHatNeg)
    (hhP_lim : Tendsto hHatPos atTop (𝓝 0))
    (hhN_lim : Tendsto (fun y : ℝ ↦ hHatNeg (-y)) atTop (𝓝 0))
    (hKP_lim : Tendsto KHatPos atTop (𝓝 0))
    (hKN_lim : Tendsto (fun y : ℝ ↦ KHatNeg (-y)) atTop (𝓝 0)) :
    SatisfiesBoundarySystem413 cfg τ η fHat hHatPos hHatNeg KHatPos KHatNeg := by
  have hJ := (isReducedFourierHelmholtzJump_iff _ _ _ _ _ _ _ _).mp hJump
  exact satisfiesBoundarySystem413_of_boundary_rel cfg hτ hJump
    (helmholtz_upper_boundary_rel cfg hτ hhP hKP hJ.1 hhP_lim hKP_lim)
    (helmholtz_lower_boundary_rel cfg hτ hhN hKN hJ.2.1 hhN_lim hKN_lim)

/-- Exact algebraic formula for $\bar{C}_B^2 \partial_3 \hat{h}^+(0) +
\bar{C}_B^2 \partial_3 \hat{h}^-(0)$ obtained by eliminating $\hat{h}^\pm(0)$ from
`SatisfiesBoundarySystem413` when $\mathrm{Re}\,\tau > 0$. -/
theorem boundarySystem413_normal_deriv_sum (cfg : RectilinearConfig) {τ : ℂ} {η : ℝ} {fHat : ℂ}
    {hHatPos hHatNeg KHatPos KHatNeg : ℝ → ℂ} (hτ : 0 < τ.re)
    (hSys : SatisfiesBoundarySystem413 cfg τ η fHat hHatPos hHatNeg KHatPos KHatNeg) :
    (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatPos 0 +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatNeg 0 =
      -4 * I * τ * (η : ℂ) * fHat * (cfg.v₁Pos : ℂ) *
          ((muPlus cfg τ η - muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) +
        2 * (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
          ((muPlus cfg τ η * muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) *
          normalModeForcingW cfg τ η KHatPos KHatNeg := by
  have hμP : muPlus cfg τ η ≠ 0 := fun h0 ↦ by
    have hre := re_muPlus_pos cfg η hτ
    rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hμN : muMinus cfg τ η ≠ 0 := fun h0 ↦ by
    have hre := re_muMinus_pos cfg η hτ
    rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hsum : muPlus cfg τ η + muMinus cfg τ η ≠ 0 :=
    muPlus_add_muMinus_ne_zero_of_re_pos cfg η hτ
  have hC : (cfg.magnetoAcousticSpeed : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne'
  rw [satisfiesBoundarySystem413_iff] at hSys
  obtain ⟨hJ0, hJ1, hBC_P, hBC_N⟩ := hSys
  have hh0 : hHatPos 0 = hHatNeg 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hC)
    linear_combination hJ0
  rw [normalModeForcingW_apply]
  set IP : ℂ := ∫ y in Ioi (0 : ℝ), Complex.exp (-muPlus cfg τ η * (y : ℂ)) * KHatPos y
  set IN : ℂ := ∫ y in Ioi (0 : ℝ), Complex.exp (-muMinus cfg τ η * (y : ℂ)) * KHatNeg (-y)
  have hBC_P' : (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
      (muPlus cfg τ η * hHatPos 0 + deriv hHatPos 0) = IP := by
    rw [hBC_P]; field_simp [hC]
  have hBC_N' : (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
      (muMinus cfg τ η * hHatPos 0 - deriv hHatNeg 0) = IN := by
    rw [hh0, hBC_N]; field_simp [hC]
  apply mul_left_cancel₀ hsum
  field_simp [hsum, hμP, hμN, hC]
  linear_combination (muPlus cfg τ η - muMinus cfg τ η) * hJ1 +
    2 * muMinus cfg τ η * hBC_P' - 2 * muPlus cfg τ η * hBC_N'

/-- Fixed-frequency normal-mode reduction: for $\mathrm{Re}\,\tau > 0$, any $C^2$ normal profiles
and continuous forcing profiles satisfying the tangential-Fourier front and wave-jump equations
with decay at infinity satisfy the second-order pseudo-differential front equation in both
`rawFrontSymbol` and `frontSymbol` forms. -/
theorem ode_normalMode_front_eq (cfg : RectilinearConfig) {τ : ℂ} {η : ℝ} {fHat : ℂ}
    {hHatPos hHatNeg B₂HatPos B₂HatNeg KHatPos KHatNeg : ℝ → ℂ}
    (hτ : 0 < τ.re)
    (hhP : ContDiff ℝ 2 hHatPos) (hhN : ContDiff ℝ 2 hHatNeg)
    (hBP : ContDiff ℝ 2 B₂HatPos) (hBN : ContDiff ℝ 2 B₂HatNeg)
    (hKP : Continuous KHatPos) (hKN : Continuous KHatNeg)
    (hFront : SatisfiesFourierFrontEq cfg τ η fHat hHatPos hHatNeg B₂HatPos B₂HatNeg)
    (hWJ : IsFourierWaveJump cfg τ η fHat hHatPos hHatNeg B₂HatPos B₂HatNeg KHatPos KHatNeg)
    (hhP_lim : Tendsto hHatPos atTop (𝓝 0))
    (hhN_lim : Tendsto (fun y : ℝ ↦ hHatNeg (-y)) atTop (𝓝 0))
    (hKP_lim : Tendsto KHatPos atTop (𝓝 0))
    (hKN_lim : Tendsto (fun y : ℝ ↦ KHatNeg (-y)) atTop (𝓝 0)) :
    rawFrontSymbol cfg τ η * fHat +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
          ((muPlus cfg τ η * muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) *
          normalModeForcingW cfg τ η KHatPos KHatNeg = 0 ∧
      frontSymbol cfg τ η * fHat +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
          ((muPlus cfg τ η * muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) *
          normalModeForcingW cfg τ η KHatPos KHatNeg = 0 := by
  obtain ⟨hRedFront, hRedJump⟩ := reducedFourier_of_fourierWaveJump cfg hτ
    (hhP.of_le one_le_two) (hhN.of_le one_le_two)
    (hBP.of_le one_le_two) (hBN.of_le one_le_two) hFront hWJ
  have hSys := satisfiesBoundarySystem413_of_reducedHelmholtzJump cfg hτ hhP hhN hKP hKN hRedJump
    hhP_lim hhN_lim hKP_lim hKN_lim
  have hSum := boundarySystem413_normal_deriv_sum cfg hτ hSys
  rw [satisfiesReducedFourierFrontEq_iff] at hRedFront
  have hraw : rawFrontSymbol cfg τ η * fHat +
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
        ((muPlus cfg τ η * muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) *
        normalModeForcingW cfg τ η KHatPos KHatNeg = 0 := by
    rw [rawFrontSymbol_def]
    linear_combination hRedFront - (1 / 2 : ℂ) * hSum
  refine ⟨hraw, ?_⟩
  rwa [← rawFrontSymbol_eq_frontSymbol_of_re_pos cfg η hτ]

/-- Unit magneto-acoustic speed specialization ($\bar{C}_B = 1$) of `ode_normalMode_front_eq`,
matching the literal printed pseudo-differential front equation. -/
theorem ode_normalMode_front_eq_unit_speed (cfg : RectilinearConfig)
    (hUnit : cfg.magnetoAcousticSpeed = 1) {τ : ℂ} {η : ℝ} {fHat : ℂ}
    {hHatPos hHatNeg B₂HatPos B₂HatNeg KHatPos KHatNeg : ℝ → ℂ}
    (hτ : 0 < τ.re)
    (hhP : ContDiff ℝ 2 hHatPos) (hhN : ContDiff ℝ 2 hHatNeg)
    (hBP : ContDiff ℝ 2 B₂HatPos) (hBN : ContDiff ℝ 2 B₂HatNeg)
    (hKP : Continuous KHatPos) (hKN : Continuous KHatNeg)
    (hFront : SatisfiesFourierFrontEq cfg τ η fHat hHatPos hHatNeg B₂HatPos B₂HatNeg)
    (hWJ : IsFourierWaveJump cfg τ η fHat hHatPos hHatNeg B₂HatPos B₂HatNeg KHatPos KHatNeg)
    (hhP_lim : Tendsto hHatPos atTop (𝓝 0))
    (hhN_lim : Tendsto (fun y : ℝ ↦ hHatNeg (-y)) atTop (𝓝 0))
    (hKP_lim : Tendsto KHatPos atTop (𝓝 0))
    (hKN_lim : Tendsto (fun y : ℝ ↦ KHatNeg (-y)) atTop (𝓝 0)) :
    rawFrontSymbol cfg τ η * fHat +
        ((muPlus cfg τ η * muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) *
          normalModeForcingW cfg τ η KHatPos KHatNeg = 0 ∧
      frontSymbol cfg τ η * fHat +
        ((muPlus cfg τ η * muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) *
          normalModeForcingW cfg τ η KHatPos KHatNeg = 0 := by
  have h := ode_normalMode_front_eq cfg hτ hhP hhN hBP hBN hKP hKN hFront hWJ
    hhP_lim hhN_lim hKP_lim hKN_lim
  simpa [hUnit] using h

end Papers.arxiv_2504_18303
