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

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Oscillator System and Second-Order Algebraic Invariant

Formalization of the nonlinear aperiodically forced oscillator system and its second-order
algebraic invariant from Section 1 and Section 2 of Hagel (2025), *Tube Rupture in Aperiodic
Nonlinear Oscillators: Theory and Simulation*.

## Main declarations

* `forcingCoupling`: the parametric forcing function $g(\tau) = y(\tau)^{-5/2}$.
* `IsForcingSolution`: the weakly forced third-order ODE
  $y'''(\tau) + 4 y'(\tau) = \varepsilon y(\tau)^{-5/2} \cos\tau$ with $y(\tau) > 0$ and
  initial conditions $y(0) = y_0$, $y'(0) = 0$, $y''(0) = 0$.
* `isForcingSolution_const_zero`: verification that the constant function $\tau \mapsto y_0$
  solves the unperturbed ($\varepsilon = 0$) forcing equation when $y_0 > 0$.
* `IsOscillatorSolution` and `IsOscillatorPhaseSolution`: the second-order nonlinear oscillator
  $z'' + z + g(\tau) z^2 = 0$ and its first-order phase-space system $(z' = p, p' = -z - g z^2)$,
  related by `isOscillatorSolution_iff_phase` and `isOscillatorSolution_iff_phase_deriv`.
* `coeffA1`, `coeffA2`, `coeffA3`, `coeffA4`, `coeffA5`, `coeffA6`, and `fullInvariant`: the
  exact second-order algebraic invariant $I(z, p, \tau)$ in the extended phase space $(z, p, \tau)$.
* `unperturbedInvariant` and `fullInvariant_zero_eq_unperturbedInvariant`: the unperturbed
  ($\varepsilon = 0$) energy-type cubic invariant
  $I_0(z, p) = y_0 p^2 + y_0 z^2 + \frac{2}{3} y_0^{-3/2} z^3$ and its recovery from
  `fullInvariant` at $\varepsilon = 0$.
* `hasDerivAt_unperturbedInvariant` and `unperturbedInvariant_eq_of_isOscillatorPhaseSolution`:
  exact conservation of `unperturbedInvariant` along unperturbed oscillator trajectories.
* `unperturbedInvariant_subseparatrix_bounds`: strict boundedness
  $-y_0^{5/2} < z < \frac{1}{2} y_0^{5/2}$ and $|p| < y_0^{5/2}$ of the potential-well component
  around the origin on any sub-separatrix level set $I_0(z, p) = K$ with $K < \frac{1}{3} y_0^6$.

## Source correspondence

* Section 1 (`paper3.tex`, lines 64–72) and Section 2 (`paper3.tex`, lines 125–130):
  forcing coupling `forcingCoupling`, third-order forcing system `IsForcingSolution`, and
  second-order oscillator `IsOscillatorSolution` / `IsOscillatorPhaseSolution`.
* Section 2 (`paper3.tex`, lines 132–212): coefficient functions `coeffA1`–`coeffA6` and full
  second-order algebraic invariant `fullInvariant`.
* Section 2 (`paper3.tex`, lines 214–218): unperturbed ($\varepsilon = 0$) limit
  `unperturbedInvariant`, exact conservation along unperturbed trajectories, and
  sub-separatrix boundedness around $z = 0$.

## Formalization Notes

None for the definitions and invariant formulas in this module.
-/

@[expose] public section

namespace Papers.arxiv_2512_00121

/-! ### Coupled Forcing and Nonlinear Oscillator Equations -/

/-- The parametric forcing coefficient $g(\tau) = y(\tau)^{-5/2}$ coupling the third-order
forcing variable $y(\tau)$ to the nonlinear oscillator $z'' + z + g(\tau) z^2 = 0$. -/
noncomputable def forcingCoupling (y : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (y τ) ^ (-(5 : ℝ) / 2)

/-- Unfolding lemma for `forcingCoupling`. -/
theorem forcingCoupling_def (y : ℝ → ℝ) (τ : ℝ) :
    forcingCoupling y τ = (y τ) ^ (-(5 : ℝ) / 2) :=
  rfl

/-- Evaluating `forcingCoupling` on a constant function yields $y_0^{-5/2}$. -/
@[simp]
theorem forcingCoupling_const (y₀ τ : ℝ) :
    forcingCoupling (fun _ ↦ y₀) τ = y₀ ^ (-(5 : ℝ) / 2) :=
  rfl

/-- If $y(\tau) > 0$, then the forcing coupling $g(\tau) = y(\tau)^{-5/2}$ is strictly positive. -/
theorem forcingCoupling_pos {y : ℝ → ℝ} {τ : ℝ} (hy : 0 < y τ) :
    0 < forcingCoupling y τ :=
  Real.rpow_pos_of_pos hy _

/-- Predicate asserting that $y : \mathbb{R} \to \mathbb{R}$ is a strictly positive classical
solution of the weakly forced third-order ODE
$y'''(\tau) + 4 y'(\tau) = \varepsilon y(\tau)^{-5/2} \cos\tau$
with initial conditions $y(0) = y_0$, $y'(0) = 0$, and $y''(0) = 0$. -/
def IsForcingSolution (y₀ ε : ℝ) (y : ℝ → ℝ) : Prop :=
  (∀ τ, 0 < y τ) ∧
  (∀ τ, HasDerivAt y (deriv y τ) τ) ∧
  (∀ τ, HasDerivAt (deriv y) (deriv (deriv y) τ) τ) ∧
  (∀ τ, HasDerivAt (deriv (deriv y)) (deriv (deriv (deriv y)) τ) τ) ∧
  (∀ τ, deriv (deriv (deriv y)) τ + 4 * deriv y τ =
    ε * (y τ) ^ (-(5 : ℝ) / 2) * Real.cos τ) ∧
  y 0 = y₀ ∧
  deriv y 0 = 0 ∧
  deriv (deriv y) 0 = 0

/-- Unfolding lemma for `IsForcingSolution`. -/
theorem isForcingSolution_def (y₀ ε : ℝ) (y : ℝ → ℝ) :
    IsForcingSolution y₀ ε y ↔
      (∀ τ, 0 < y τ) ∧
      (∀ τ, HasDerivAt y (deriv y τ) τ) ∧
      (∀ τ, HasDerivAt (deriv y) (deriv (deriv y) τ) τ) ∧
      (∀ τ, HasDerivAt (deriv (deriv y)) (deriv (deriv (deriv y)) τ) τ) ∧
      (∀ τ, deriv (deriv (deriv y)) τ + 4 * deriv y τ =
        ε * (y τ) ^ (-(5 : ℝ) / 2) * Real.cos τ) ∧
      y 0 = y₀ ∧
      deriv y 0 = 0 ∧
      deriv (deriv y) 0 = 0 :=
  Iff.rfl

/-- Strict positivity of a forcing solution $y(\tau)$. -/
theorem IsForcingSolution.pos {y₀ ε : ℝ} {y : ℝ → ℝ}
    (h : IsForcingSolution y₀ ε y) (τ : ℝ) : 0 < y τ :=
  h.1 τ

/-- The third-order differential equation satisfied by a forcing solution $y(\tau)$. -/
theorem IsForcingSolution.ode {y₀ ε : ℝ} {y : ℝ → ℝ}
    (h : IsForcingSolution y₀ ε y) (τ : ℝ) :
    deriv (deriv (deriv y)) τ + 4 * deriv y τ = ε * (y τ) ^ (-(5 : ℝ) / 2) * Real.cos τ :=
  h.2.2.2.2.1 τ

/-- Initial value $y(0) = y_0$ of a forcing solution. -/
theorem IsForcingSolution.initial_val {y₀ ε : ℝ} {y : ℝ → ℝ}
    (h : IsForcingSolution y₀ ε y) : y 0 = y₀ :=
  h.2.2.2.2.2.1

/-- Initial first derivative $y'(0) = 0$ of a forcing solution. -/
theorem IsForcingSolution.initial_deriv {y₀ ε : ℝ} {y : ℝ → ℝ}
    (h : IsForcingSolution y₀ ε y) : deriv y 0 = 0 :=
  h.2.2.2.2.2.2.1

/-- Initial second derivative $y''(0) = 0$ of a forcing solution. -/
theorem IsForcingSolution.initial_deriv2 {y₀ ε : ℝ} {y : ℝ → ℝ}
    (h : IsForcingSolution y₀ ε y) : deriv (deriv y) 0 = 0 :=
  h.2.2.2.2.2.2.2

/-- In the unperturbed limit $\varepsilon = 0$, the constant function $\tau \mapsto y_0$ solves
the third-order forcing equation with initial data $(y_0, 0, 0)$ whenever $y_0 > 0$. -/
theorem isForcingSolution_const_zero {y₀ : ℝ} (hy₀ : 0 < y₀) :
    IsForcingSolution y₀ 0 (fun _ ↦ y₀) := by
  have hd1_pt : ∀ τ, deriv (fun _ : ℝ ↦ y₀) τ = 0 := fun τ ↦ deriv_const τ y₀
  have hd1 : deriv (fun _ : ℝ ↦ y₀) = fun _ ↦ 0 := funext hd1_pt
  have hd2_pt : ∀ τ, deriv (deriv (fun _ : ℝ ↦ y₀)) τ = 0 := fun τ ↦ by
    rw [hd1]
    exact deriv_const τ (0 : ℝ)
  have hd2 : deriv (deriv (fun _ : ℝ ↦ y₀)) = fun _ ↦ 0 := funext hd2_pt
  have hd3_pt : ∀ τ, deriv (deriv (deriv (fun _ : ℝ ↦ y₀))) τ = 0 := fun τ ↦ by
    rw [hd2]
    exact deriv_const τ (0 : ℝ)
  refine ⟨fun _ ↦ hy₀, ?_, ?_, ?_, ?_, rfl, hd1_pt 0, hd2_pt 0⟩
  · intro τ
    rw [hd1_pt τ]
    exact hasDerivAt_const τ y₀
  · intro τ
    rw [hd2_pt τ, hd1]
    exact hasDerivAt_const τ (0 : ℝ)
  · intro τ
    rw [hd3_pt τ, hd2]
    exact hasDerivAt_const τ (0 : ℝ)
  · intro τ
    rw [hd3_pt τ, hd1_pt τ]
    simp

/-- Predicate asserting that $z : \mathbb{R} \to \mathbb{R}$ is a classical solution of the
second-order nonlinear oscillator equation $z''(\tau) + z(\tau) + g(\tau) z(\tau)^2 = 0$. -/
def IsOscillatorSolution (g z : ℝ → ℝ) : Prop :=
  ∀ τ, HasDerivAt z (deriv z τ) τ ∧ HasDerivAt (deriv z) (-z τ - g τ * z τ ^ 2) τ

/-- Unfolding lemma for `IsOscillatorSolution`. -/
theorem isOscillatorSolution_def (g z : ℝ → ℝ) :
    IsOscillatorSolution g z ↔
      ∀ τ, HasDerivAt z (deriv z τ) τ ∧ HasDerivAt (deriv z) (-z τ - g τ * z τ ^ 2) τ :=
  Iff.rfl

/-- Predicate asserting that $(z, p) : \mathbb{R} \to \mathbb{R} \times \mathbb{R}$ solves the
first-order phase-space formulation $z'(\tau) = p(\tau)$,
$p'(\tau) = -z(\tau) - g(\tau) z(\tau)^2$ of the nonlinear oscillator. -/
def IsOscillatorPhaseSolution (g z p : ℝ → ℝ) : Prop :=
  ∀ τ, HasDerivAt z (p τ) τ ∧ HasDerivAt p (-z τ - g τ * z τ ^ 2) τ

/-- Unfolding lemma for `IsOscillatorPhaseSolution`. -/
theorem isOscillatorPhaseSolution_def (g z p : ℝ → ℝ) :
    IsOscillatorPhaseSolution g z p ↔
      ∀ τ, HasDerivAt z (p τ) τ ∧ HasDerivAt p (-z τ - g τ * z τ ^ 2) τ :=
  Iff.rfl

/-- Along any phase-space solution $(z, p)$, the momentum coordinate $p$ equals `deriv z`. -/
theorem IsOscillatorPhaseSolution.eq_deriv {g z p : ℝ → ℝ}
    (h : IsOscillatorPhaseSolution g z p) : p = deriv z :=
  funext fun τ ↦ (h τ).1.deriv.symm

/-- Every phase-space solution $(z, p)$ projects to a second-order solution $z$. -/
theorem IsOscillatorPhaseSolution.isOscillatorSolution {g z p : ℝ → ℝ}
    (h : IsOscillatorPhaseSolution g z p) : IsOscillatorSolution g z := by
  intro τ
  have hp := h.eq_deriv
  refine ⟨?_, ?_⟩
  · simpa [hp] using (h τ).1
  · simpa [hp] using (h τ).2

/-- Equivalence between the second-order oscillator equation for $z$ and the first-order
phase-space system for $(z, z')$. -/
theorem isOscillatorSolution_iff_phase_deriv (g z : ℝ → ℝ) :
    IsOscillatorSolution g z ↔ IsOscillatorPhaseSolution g z (deriv z) :=
  Iff.rfl

/-- Equivalence between the second-order oscillator equation for $z$ and the existence of a
conjugate momentum $p$ solving the first-order phase-space system. -/
theorem isOscillatorSolution_iff_phase (g z : ℝ → ℝ) :
    IsOscillatorSolution g z ↔ ∃ p, IsOscillatorPhaseSolution g z p :=
  ⟨fun h ↦ ⟨deriv z, h⟩, fun ⟨_, h⟩ ↦ h.isOscillatorSolution⟩

/-- The trivial equilibrium $(z, p) = (0, 0)$ is a phase-space solution for any forcing $g$. -/
theorem isOscillatorPhaseSolution_zero (g : ℝ → ℝ) :
    IsOscillatorPhaseSolution g (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro τ
  refine ⟨hasDerivAt_const τ (0 : ℝ), ?_⟩
  simpa using hasDerivAt_const τ (0 : ℝ)

/-! ### Second-Order Algebraic Invariant Coefficients -/

/-- First linear coefficient $A_1(\tau) = \frac{1}{2} \varepsilon \sin\tau$ of the second-order
algebraic invariant $I(z, p, \tau)$. -/
noncomputable def coeffA1 (ε τ : ℝ) : ℝ :=
  1 / 2 * ε * Real.sin τ

/-- Second linear coefficient $A_2(\tau) = \frac{1}{2} \varepsilon \cos\tau$ of the second-order
algebraic invariant $I(z, p, \tau)$. -/
noncomputable def coeffA2 (ε τ : ℝ) : ℝ :=
  1 / 2 * ε * Real.cos τ

/-- Quadratic $z^2$-coefficient $A_3(\tau)$ of the second-order algebraic invariant
$I(z, p, \tau)$. -/
noncomputable def coeffA3 (y₀ ε τ : ℝ) : ℝ :=
  y₀
    - ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ ((5 : ℝ) / 2))
    + 1 / (144 * y₀ ^ 6) * (
        5 * ε ^ 2 * Real.cos τ
        + 4 * ε ^ 2 * Real.cos (2 * τ)
        - 9 * ε ^ 2 * Real.cos (3 * τ)
        - 24 * y₀ ^ ((7 : ℝ) / 2) * ε * Real.sin τ
        + 48 * y₀ ^ ((7 : ℝ) / 2) * ε * Real.sin (2 * τ)
        - 15 * ε ^ 2 * τ * Real.sin (2 * τ))
    + ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ 6) * (
        15 * τ * Real.cos (τ / 2)
        + 15 * τ * Real.cos (3 * τ / 2)
        + 5 * Real.sin (τ / 2)
        - 15 * Real.sin (3 * τ / 2)
        - 4 * Real.sin (5 * τ / 2))

/-- Mixed quadratic $z p$-coefficient $A_4(\tau)$ of the second-order algebraic invariant
$I(z, p, \tau)$. -/
noncomputable def coeffA4 (y₀ ε τ : ℝ) : ℝ :=
  -(ε * (Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2)))
    - ε ^ 2 / (288 * y₀ ^ 6) * (
        30 * τ * Real.cos (2 * τ)
        + 20 * Real.sin τ
        - 7 * Real.sin (2 * τ)
        - 12 * Real.sin (3 * τ))

/-- Quadratic $p^2$-coefficient $A_5(\tau)$ of the second-order algebraic invariant
$I(z, p, \tau)$. -/
noncomputable def coeffA5 (y₀ ε τ : ℝ) : ℝ :=
  y₀
    - ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ ((5 : ℝ) / 2))
    + ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ 6) * (
        15 * τ * Real.cos (τ / 2)
        + 15 * τ * Real.cos (3 * τ / 2)
        + 5 * Real.sin (τ / 2)
        - 15 * Real.sin (3 * τ / 2)
        - 4 * Real.sin (5 * τ / 2))

/-- Cubic $z^3$-coefficient $A_6(\tau)$ of the second-order algebraic invariant
$I(z, p, \tau)$. -/
noncomputable def coeffA6 (y₀ ε τ : ℝ) : ℝ :=
  2 / (3 * y₀ ^ ((3 : ℝ) / 2))
    + ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ 5)
    + ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ ((17 : ℝ) / 2)) * (
        -15 * τ * Real.cos (τ / 2)
        - 15 * τ * Real.cos (3 * τ / 2)
        + 20 * Real.sin (τ / 2)
        + 20 * Real.sin (3 * τ / 2)
        - 11 * Real.sin (5 * τ / 2)
        + 5 * Real.sin (7 * τ / 2))

/-- Definitional unfolding of `coeffA1`. -/
theorem coeffA1_def (ε τ : ℝ) : coeffA1 ε τ = 1 / 2 * ε * Real.sin τ :=
  rfl

/-- Definitional unfolding of `coeffA2`. -/
theorem coeffA2_def (ε τ : ℝ) : coeffA2 ε τ = 1 / 2 * ε * Real.cos τ :=
  rfl

/-- Definitional unfolding of `coeffA3`. -/
theorem coeffA3_def (y₀ ε τ : ℝ) :
    coeffA3 y₀ ε τ =
      y₀
        - ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ ((5 : ℝ) / 2))
        + 1 / (144 * y₀ ^ 6) * (
            5 * ε ^ 2 * Real.cos τ
            + 4 * ε ^ 2 * Real.cos (2 * τ)
            - 9 * ε ^ 2 * Real.cos (3 * τ)
            - 24 * y₀ ^ ((7 : ℝ) / 2) * ε * Real.sin τ
            + 48 * y₀ ^ ((7 : ℝ) / 2) * ε * Real.sin (2 * τ)
            - 15 * ε ^ 2 * τ * Real.sin (2 * τ))
        + ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ 6) * (
            15 * τ * Real.cos (τ / 2)
            + 15 * τ * Real.cos (3 * τ / 2)
            + 5 * Real.sin (τ / 2)
            - 15 * Real.sin (3 * τ / 2)
            - 4 * Real.sin (5 * τ / 2)) :=
  rfl

/-- Definitional unfolding of `coeffA4`. -/
theorem coeffA4_def (y₀ ε τ : ℝ) :
    coeffA4 y₀ ε τ =
      -(ε * (Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2)))
        - ε ^ 2 / (288 * y₀ ^ 6) * (
            30 * τ * Real.cos (2 * τ)
            + 20 * Real.sin τ
            - 7 * Real.sin (2 * τ)
            - 12 * Real.sin (3 * τ)) :=
  rfl

/-- Definitional unfolding of `coeffA5`. -/
theorem coeffA5_def (y₀ ε τ : ℝ) :
    coeffA5 y₀ ε τ =
      y₀
        - ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ ((5 : ℝ) / 2))
        + ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ 6) * (
            15 * τ * Real.cos (τ / 2)
            + 15 * τ * Real.cos (3 * τ / 2)
            + 5 * Real.sin (τ / 2)
            - 15 * Real.sin (3 * τ / 2)
            - 4 * Real.sin (5 * τ / 2)) :=
  rfl

/-- Definitional unfolding of `coeffA6`. -/
theorem coeffA6_def (y₀ ε τ : ℝ) :
    coeffA6 y₀ ε τ =
      2 / (3 * y₀ ^ ((3 : ℝ) / 2))
        + ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ 5)
        + ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ ((17 : ℝ) / 2)) * (
            -15 * τ * Real.cos (τ / 2)
            - 15 * τ * Real.cos (3 * τ / 2)
            + 20 * Real.sin (τ / 2)
            + 20 * Real.sin (3 * τ / 2)
            - 11 * Real.sin (5 * τ / 2)
            + 5 * Real.sin (7 * τ / 2)) :=
  rfl

/-- At $\varepsilon = 0$, `coeffA1` vanishes identically. -/
@[simp]
theorem coeffA1_zero (τ : ℝ) : coeffA1 0 τ = 0 := by
  simp [coeffA1]

/-- At $\varepsilon = 0$, `coeffA2` vanishes identically. -/
@[simp]
theorem coeffA2_zero (τ : ℝ) : coeffA2 0 τ = 0 := by
  simp [coeffA2]

/-- At $\varepsilon = 0$, `coeffA3` reduces to $y_0$. -/
@[simp]
theorem coeffA3_zero (y₀ τ : ℝ) : coeffA3 y₀ 0 τ = y₀ := by
  simp [coeffA3]

/-- At $\varepsilon = 0$, `coeffA4` vanishes identically. -/
@[simp]
theorem coeffA4_zero (y₀ τ : ℝ) : coeffA4 y₀ 0 τ = 0 := by
  simp [coeffA4]

/-- At $\varepsilon = 0$, `coeffA5` reduces to $y_0$. -/
@[simp]
theorem coeffA5_zero (y₀ τ : ℝ) : coeffA5 y₀ 0 τ = y₀ := by
  simp [coeffA5]

/-- At $\varepsilon = 0$, `coeffA6` reduces to $\frac{2}{3 y_0^{3/2}}$. -/
@[simp]
theorem coeffA6_zero (y₀ τ : ℝ) : coeffA6 y₀ 0 τ = 2 / (3 * y₀ ^ ((3 : ℝ) / 2)) := by
  simp [coeffA6]

/-- The full second-order algebraic invariant
$I(z, p, \tau) = A_1(\tau) z + A_2(\tau) p + A_3(\tau) z^2 + A_4(\tau) z p
+ A_5(\tau) p^2 + A_6(\tau) z^3$
in the extended phase space $(z, p, \tau)$. -/
noncomputable def fullInvariant (y₀ ε z p τ : ℝ) : ℝ :=
  coeffA1 ε τ * z + coeffA2 ε τ * p + coeffA3 y₀ ε τ * z ^ 2 +
    coeffA4 y₀ ε τ * (z * p) + coeffA5 y₀ ε τ * p ^ 2 + coeffA6 y₀ ε τ * z ^ 3

/-- Unfolding lemma for `fullInvariant`. -/
theorem fullInvariant_def (y₀ ε z p τ : ℝ) :
    fullInvariant y₀ ε z p τ =
      coeffA1 ε τ * z + coeffA2 ε τ * p + coeffA3 y₀ ε τ * z ^ 2 +
        coeffA4 y₀ ε τ * (z * p) + coeffA5 y₀ ε τ * p ^ 2 + coeffA6 y₀ ε τ * z ^ 3 :=
  rfl

/-! ### Unperturbed Invariant, Conservation, and Sub-Separatrix Boundedness -/

/-- The unperturbed ($\varepsilon = 0$) cubic energy-type invariant
$I_0(z, p) = y_0 p^2 + y_0 z^2 + \frac{2 z^3}{3 y_0^{3/2}}$. -/
noncomputable def unperturbedInvariant (y₀ z p : ℝ) : ℝ :=
  y₀ * p ^ 2 + y₀ * z ^ 2 + 2 * z ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2))

/-- Unfolding lemma for `unperturbedInvariant`. -/
theorem unperturbedInvariant_def (y₀ z p : ℝ) :
    unperturbedInvariant y₀ z p =
      y₀ * p ^ 2 + y₀ * z ^ 2 + 2 * z ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2)) :=
  rfl

/-- At the origin $(z, p) = (0, 0)$, the unperturbed invariant vanishes. -/
@[simp]
theorem unperturbedInvariant_zero_zero (y₀ : ℝ) :
    unperturbedInvariant y₀ 0 0 = 0 := by
  simp [unperturbedInvariant]

/-- Time-reversal symmetry $I_0(z, -p) = I_0(z, p)$ of the unperturbed invariant. -/
@[simp]
theorem unperturbedInvariant_neg_p (y₀ z p : ℝ) :
    unperturbedInvariant y₀ z (-p) = unperturbedInvariant y₀ z p := by
  simp [unperturbedInvariant]

/-- At $\varepsilon = 0$, the full second-order invariant `fullInvariant` coincides identically
with `unperturbedInvariant`. -/
theorem fullInvariant_zero_eq_unperturbedInvariant (y₀ z p τ : ℝ) :
    fullInvariant y₀ 0 z p τ = unperturbedInvariant y₀ z p := by
  simp only [fullInvariant, unperturbedInvariant, coeffA1_zero, coeffA2_zero, coeffA3_zero,
    coeffA4_zero, coeffA5_zero, coeffA6_zero]
  ring

private lemma mul_rpow_neg_five_halves {y₀ : ℝ} (hy₀ : 0 < y₀) :
    y₀ * y₀ ^ (-(5 : ℝ) / 2) = (y₀ ^ ((3 : ℝ) / 2))⁻¹ := by
  calc y₀ * y₀ ^ (-(5 : ℝ) / 2)
      = y₀ ^ (1 : ℝ) * y₀ ^ (-(5 : ℝ) / 2) := by rw [Real.rpow_one]
    _ = y₀ ^ ((1 : ℝ) + -(5 : ℝ) / 2) := by rw [← Real.rpow_add hy₀]
    _ = y₀ ^ (-((3 : ℝ) / 2)) := by norm_num
    _ = (y₀ ^ ((3 : ℝ) / 2))⁻¹ := Real.rpow_neg hy₀.le _

/-- Along any solution $(z, p)$ of the unperturbed nonlinear oscillator
($g(\tau) \equiv y_0^{-5/2}$ with $y_0 > 0$), the time derivative of
$\tau \mapsto I_0(z(\tau), p(\tau))$ vanishes identically. -/
theorem hasDerivAt_unperturbedInvariant {y₀ : ℝ} {z p : ℝ → ℝ}
    (hy₀ : 0 < y₀)
    (h : IsOscillatorPhaseSolution (fun _ ↦ y₀ ^ (-(5 : ℝ) / 2)) z p)
    (τ : ℝ) :
    HasDerivAt (fun t ↦ unperturbedInvariant y₀ (z t) (p t)) 0 τ := by
  obtain ⟨hz, hp⟩ := h τ
  have hp2 : HasDerivAt (fun t ↦ y₀ * p t ^ 2)
      (y₀ * (2 * p τ ^ 1 * (-z τ - y₀ ^ (-(5 : ℝ) / 2) * z τ ^ 2))) τ :=
    (HasDerivAt.pow hp 2).const_mul y₀
  have hz2 : HasDerivAt (fun t ↦ y₀ * z t ^ 2) (y₀ * (2 * z τ ^ 1 * p τ)) τ :=
    (HasDerivAt.pow hz 2).const_mul y₀
  have hz3 : HasDerivAt (fun t ↦ 2 * z t ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2)))
      (2 * (3 * z τ ^ 2 * p τ) / (3 * y₀ ^ ((3 : ℝ) / 2))) τ :=
    ((HasDerivAt.pow hz 3).const_mul 2).div_const (3 * y₀ ^ ((3 : ℝ) / 2))
  have hsum : HasDerivAt (fun t ↦ unperturbedInvariant y₀ (z t) (p t))
      (y₀ * (2 * p τ ^ 1 * (-z τ - y₀ ^ (-(5 : ℝ) / 2) * z τ ^ 2)) +
        y₀ * (2 * z τ ^ 1 * p τ) +
        2 * (3 * z τ ^ 2 * p τ) / (3 * y₀ ^ ((3 : ℝ) / 2))) τ :=
    (hp2.add hz2).add hz3
  have hpow_ne : y₀ ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hy₀ _).ne'
  have hzero :
      y₀ * (2 * p τ ^ 1 * (-z τ - y₀ ^ (-(5 : ℝ) / 2) * z τ ^ 2)) +
        y₀ * (2 * z τ ^ 1 * p τ) +
        2 * (3 * z τ ^ 2 * p τ) / (3 * y₀ ^ ((3 : ℝ) / 2)) = 0 := by
    have hrpow : y₀ * y₀ ^ (-(5 : ℝ) / 2) = (y₀ ^ ((3 : ℝ) / 2))⁻¹ :=
      mul_rpow_neg_five_halves hy₀
    calc y₀ * (2 * p τ ^ 1 * (-z τ - y₀ ^ (-(5 : ℝ) / 2) * z τ ^ 2)) +
          y₀ * (2 * z τ ^ 1 * p τ) +
          2 * (3 * z τ ^ 2 * p τ) / (3 * y₀ ^ ((3 : ℝ) / 2))
        = -2 * y₀ * p τ * z τ - 2 * (y₀ * y₀ ^ (-(5 : ℝ) / 2)) * p τ * z τ ^ 2 +
            2 * y₀ * z τ * p τ + 2 * (3 * z τ ^ 2 * p τ) / (3 * y₀ ^ ((3 : ℝ) / 2)) := by ring
      _ = -2 * y₀ * p τ * z τ - 2 * (y₀ ^ ((3 : ℝ) / 2))⁻¹ * p τ * z τ ^ 2 +
            2 * y₀ * z τ * p τ + 2 * (3 * z τ ^ 2 * p τ) / (3 * y₀ ^ ((3 : ℝ) / 2)) := by
          rw [hrpow]
      _ = 0 := by
          field_simp [hpow_ne]
          ring
  rwa [hzero] at hsum

/-- Exact conservation of the unperturbed invariant $I_0(z(\tau), p(\tau)) = I_0(z(0), p(0))$
for all $\tau \in \mathbb{R}$ along any unperturbed phase-space solution. -/
theorem unperturbedInvariant_eq_of_isOscillatorPhaseSolution {y₀ : ℝ} {z p : ℝ → ℝ}
    (hy₀ : 0 < y₀)
    (h : IsOscillatorPhaseSolution (fun _ ↦ y₀ ^ (-(5 : ℝ) / 2)) z p)
    (τ : ℝ) :
    unperturbedInvariant y₀ (z τ) (p τ) = unperturbedInvariant y₀ (z 0) (p 0) :=
  is_const_of_deriv_eq_zero
    (fun t ↦ (hasDerivAt_unperturbedInvariant hy₀ h t).differentiableAt)
    (fun t ↦ (hasDerivAt_unperturbedInvariant hy₀ h t).deriv)
    τ 0

private lemma rpow_half_powers {y₀ : ℝ} (hy₀ : 0 < y₀) :
    let a := y₀ ^ ((1 : ℝ) / 2)
    0 < a ∧ a ^ 2 = y₀ ∧ a ^ 3 = y₀ ^ ((3 : ℝ) / 2) ∧
      a ^ 5 = y₀ ^ ((5 : ℝ) / 2) ∧ a ^ 12 = y₀ ^ 6 := by
  intro a
  have ha : 0 < a := Real.rpow_pos_of_pos hy₀ _
  have ha2 : a ^ 2 = y₀ := by
    calc a ^ 2 = (y₀ ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) := by norm_cast
      _ = y₀ ^ (((1 : ℝ) / 2) * 2) := by rw [← Real.rpow_mul hy₀.le]
      _ = y₀ := by norm_num
  have ha3 : a ^ 3 = y₀ ^ ((3 : ℝ) / 2) := by
    calc a ^ 3 = (y₀ ^ ((1 : ℝ) / 2)) ^ (3 : ℝ) := by norm_cast
      _ = y₀ ^ (((1 : ℝ) / 2) * 3) := by rw [← Real.rpow_mul hy₀.le]
      _ = y₀ ^ ((3 : ℝ) / 2) := by norm_num
  have ha5 : a ^ 5 = y₀ ^ ((5 : ℝ) / 2) := by
    calc a ^ 5 = (y₀ ^ ((1 : ℝ) / 2)) ^ (5 : ℝ) := by norm_cast
      _ = y₀ ^ (((1 : ℝ) / 2) * 5) := by rw [← Real.rpow_mul hy₀.le]
      _ = y₀ ^ ((5 : ℝ) / 2) := by norm_num
  have ha12 : a ^ 12 = y₀ ^ 6 := by
    calc a ^ 12 = (a ^ 2) ^ 6 := by ring
      _ = y₀ ^ 6 := by rw [ha2]
  exact ⟨ha, ha2, ha3, ha5, ha12⟩

/-- At the hyperbolic saddle point $(z, p) = (-y_0^{5/2}, 0)$, the unperturbed invariant
attains the critical separatrix value $\frac{1}{3} y_0^6$. -/
theorem unperturbedInvariant_saddle {y₀ : ℝ} (hy₀ : 0 < y₀) :
    unperturbedInvariant y₀ (-y₀ ^ ((5 : ℝ) / 2)) 0 = y₀ ^ 6 / 3 := by
  set a := y₀ ^ ((1 : ℝ) / 2)
  obtain ⟨ha, ha2, ha3, ha5, ha12⟩ := rpow_half_powers hy₀
  have ha3_ne : a ^ 3 ≠ 0 := (pow_pos ha 3).ne'
  calc unperturbedInvariant y₀ (-y₀ ^ ((5 : ℝ) / 2)) 0
      = unperturbedInvariant y₀ (-a ^ 5) 0 := by rw [ha5]
    _ = a ^ 2 * 0 ^ 2 + a ^ 2 * (-a ^ 5) ^ 2 + 2 * (-a ^ 5) ^ 3 / (3 * a ^ 3) := by
          rw [unperturbedInvariant, ha2, ha3]
    _ = a ^ 12 / 3 := by
          field_simp [ha3_ne]
          ring
    _ = y₀ ^ 6 / 3 := by rw [ha12]

/-- Sub-separatrix boundedness of the unperturbed invariant level set around the origin:
if $y_0 > 0$, $I_0(z, p) = K < \frac{1}{3} y_0^6$, and $(z, p)$ lies in the potential well
$z \ge -y_0^{5/2}$, then $-y_0^{5/2} < z < \frac{1}{2} y_0^{5/2}$ and $|p| < y_0^{5/2}$. -/
theorem unperturbedInvariant_subseparatrix_bounds {y₀ z p K : ℝ}
    (hy₀ : 0 < y₀) (hK : K < y₀ ^ 6 / 3)
    (hI : unperturbedInvariant y₀ z p = K) (hz : -y₀ ^ ((5 : ℝ) / 2) ≤ z) :
    -y₀ ^ ((5 : ℝ) / 2) < z ∧ z < y₀ ^ ((5 : ℝ) / 2) / 2 ∧ |p| < y₀ ^ ((5 : ℝ) / 2) := by
  set a := y₀ ^ ((1 : ℝ) / 2)
  obtain ⟨ha, ha2, ha3, ha5, ha12⟩ := rpow_half_powers hy₀
  rw [← ha12] at hK
  rw [← ha5] at hz ⊢
  have ha2_pos : 0 < a ^ 2 := pow_pos ha 2
  have ha3_pos : 0 < a ^ 3 := pow_pos ha 3
  have ha5_pos : 0 < a ^ 5 := pow_pos ha 5
  have hI' : a ^ 2 * p ^ 2 + (3 * a ^ 5 * z ^ 2 + 2 * z ^ 3) / (3 * a ^ 3) = K := by
    have ha3_ne : a ^ 3 ≠ 0 := ha3_pos.ne'
    calc a ^ 2 * p ^ 2 + (3 * a ^ 5 * z ^ 2 + 2 * z ^ 3) / (3 * a ^ 3)
        = a ^ 2 * p ^ 2 + a ^ 2 * z ^ 2 + 2 * z ^ 3 / (3 * a ^ 3) := by
            field_simp [ha3_ne]
            ring
      _ = unperturbedInvariant y₀ z p := by rw [unperturbedInvariant, ha2, ha3]
      _ = K := hI
  have hp2_nonneg : 0 ≤ a ^ 2 * p ^ 2 := mul_nonneg ha2_pos.le (sq_nonneg p)
  have hV_lt : (3 * a ^ 5 * z ^ 2 + 2 * z ^ 3) / (3 * a ^ 3) < a ^ 12 / 3 := by linarith
  have hpoly_lt : 3 * a ^ 5 * z ^ 2 + 2 * z ^ 3 < a ^ 15 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at hV_lt
    linarith
  have hfact : (z + a ^ 5) ^ 2 * (2 * z - a ^ 5) < 0 := by
    have hid : (z + a ^ 5) ^ 2 * (2 * z - a ^ 5) = 3 * a ^ 5 * z ^ 2 + 2 * z ^ 3 - a ^ 15 := by
      ring
    linarith
  have hz_ne : z + a ^ 5 ≠ 0 := by
    intro h0
    rw [h0] at hfact
    simp at hfact
  have hz_low : -a ^ 5 < z := by
    have : 0 < z + a ^ 5 := lt_of_le_of_ne (by linarith) hz_ne.symm
    linarith
  have hsq_pos : 0 < (z + a ^ 5) ^ 2 := sq_pos_of_ne_zero hz_ne
  have hz_high : z < a ^ 5 / 2 := by
    have : 2 * z - a ^ 5 < 0 := by nlinarith
    linarith
  have hV_nonneg : 0 ≤ (3 * a ^ 5 * z ^ 2 + 2 * z ^ 3) / (3 * a ^ 3) := by
    have hnum : 0 ≤ z ^ 2 * (3 * a ^ 5 + 2 * z) :=
      mul_nonneg (sq_nonneg z) (by linarith)
    have hnum' : 0 ≤ 3 * a ^ 5 * z ^ 2 + 2 * z ^ 3 := by linarith
    exact div_nonneg hnum' (by positivity)
  have hp_sq : p ^ 2 < (a ^ 5) ^ 2 := by
    have h1 : a ^ 2 * p ^ 2 < a ^ 2 * (a ^ 5) ^ 2 := by
      calc a ^ 2 * p ^ 2 ≤ K := by linarith
        _ < a ^ 12 / 3 := hK
        _ < a ^ 12 := by linarith [pow_pos ha 12]
        _ = a ^ 2 * (a ^ 5) ^ 2 := by ring
    exact lt_of_mul_lt_mul_left h1 ha2_pos.le
  have hp_abs : |p| < a ^ 5 := by
    rw [← abs_of_pos ha5_pos, ← sq_lt_sq]
    exact hp_sq
  exact ⟨hz_low, hz_high, hp_abs⟩

end Papers.arxiv_2512_00121
