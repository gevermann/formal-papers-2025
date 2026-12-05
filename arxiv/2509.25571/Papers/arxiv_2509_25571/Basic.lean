module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstić, Kwang Hak Kim, and
   Velimir Todorovski, "Half-Global Deadbeat Parking for Dubins Vehicle", arXiv:2509.25571 (v1),
   https://arxiv.org/abs/2509.25571. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polar Unicycle Kinematics, Distance-Scale Comparison, and Maximal Deadbeat Parking

Foundational definitions and analytic machinery for deadbeat parking of unicycle and Dubins vehicle
models in polar coordinates (`arXiv:2509.25571v1`, Section 2 and Appendix A), together with shared
backstepping algebra, connected-interval bootstrap invariance, exponential-polynomial decay bounds,
and maximal closed-loop finite-time parking existence and uniqueness:

1. **Cartesian and polar unicycle kinematics**: `IsCartesianUnicycleSolOn`, `IsPolarUnicycleSolOn`,
   `IsClosedLoopPolarSolOn`, polar-to-Cartesian coordinate maps `polarCartX`, `polarCartY`,
   `polarCartTheta`, kinematic equivalence with Cartesian trajectories, tangent-angle derivative
   formulas, and distance-derivative chain-rule identities.
2. **Distance-scale Lyapunov comparison**: boundary-domain differential inequalities on `[0, ρ₀]`
   (`lyapunov_le_rpow_of_derivWithin_ge`, `lyapunov_le_exp_inv_of_derivWithin_ge`) and
   trajectory-level comparison corollaries on `[0, T)` (`traj_le_rpow_of_deriv_le`,
   `traj_le_exp_inv_of_deriv_le`, `traj_eq_exp_inv_of_deriv_eq`, `traj_ge_exp_inv_of_deriv_ge`).
3. **Finite-time linear distance bounds**: `lemma2Horizon`, class-$\mathcal{K}$ linear distance
   upper bound `rho_le_linear_of_isClassK`, constant tangent-square bound
   `rho_le_linear_of_tan_sq_le`, and speed lower bound `rho_ge_sub_mul`.
4. **Backstepping matrix and condition-number bound**: `backstepBoundM`, `backstepMatrixP`,
   determinant and conjugate identities, and quadratic-form sandwich bounds.
5. **Bootstrap angle invariance and exponential-polynomial bounds**: connected-interval bootstrap
   closure on `[0, T)` (`abs_gamma_le_arctan_of_bootstrap`,
   `abs_delta_gamma_le_arctan_of_bootstrap`) and singular exponential bounds
   (`inv_mul_exp_neg_div_le`, `inv_sq_mul_exp_neg_div_le`, `inv_cube_mul_exp_neg_div_le`).
6. **Maximal closed-loop deadbeat parking**: `polarClosedLoopVec` and
   `exists_maximal_closedLoopPolarSol` via `ODE.exists_globalForwardODESol_or_compact_exit`.

## Main declarations

* `IsCartesianUnicycleSolOn`, `isCartesianUnicycleSolOn_def`, `isCartesianUnicycleSolOn_iff`
* `IsPolarUnicycleSolOn`, `isPolarUnicycleSolOn_def`, `isPolarUnicycleSolOn_iff`,
  `IsPolarUnicycleSolOn.hasDerivWithinAt_tan_gamma`,
  `IsPolarUnicycleSolOn.hasDerivWithinAt_tan_gamma_of_barOmega`,
  `IsPolarUnicycleSolOn.isCartesianUnicycleSolOn`, `IsPolarUnicycleSolOn.deriv_delta_of_comp_rho`,
  `IsPolarUnicycleSolOn.deriv_gamma_of_comp_rho`,
  `IsPolarUnicycleSolOn.deriv_delta_gamma_of_comp_rho`
* `polarCartX`, `polarCartY`, `polarCartTheta`, `polarCartX_sq_add_polarCartY_sq`,
  `sqrt_polarCartX_sq_add_polarCartY_sq`, `polarCartY_nonpos`, `polarCartX_zero`, `polarCartY_zero`,
  `polarCartTheta_zero`
* `IsClosedLoopPolarSolOn`, `isClosedLoopPolarSolOn_def`, `isClosedLoopPolarSolOn_iff`
* `lyapunov_le_rpow_of_derivWithin_ge`, `lyapunov_le_exp_inv_of_derivWithin_ge`,
  `traj_le_rpow_of_deriv_le`, `traj_le_exp_inv_of_deriv_le`, `traj_eq_exp_inv_of_deriv_eq`,
  `traj_ge_exp_inv_of_deriv_ge`
* `lemma2Horizon`, `lemma2Horizon_pos_of_nonneg`, `lemma2Horizon_pos`, `rho_le_linear_of_isClassK`,
  `rho_le_linear_of_tan_sq_le`, `rho_ge_sub_mul`
* `backstepBoundM`, `backstepMatrixP`, `one_le_backstepBoundM`, `backstepBoundM_pos`,
  `det_backstepMatrixP`, `backstepBoundM_mul_conj`, `dotProduct_backstepMatrixP_mulVec`,
  `sq_add_sq_backstep_le`, `sq_add_sq_le_backstep`, `sq_add_sq_le_backstepBoundM_sq_mul`
* `abs_delta_gamma_le_arctan_of_bootstrap`, `abs_gamma_le_arctan_of_bootstrap`,
  `inv_mul_exp_neg_div_le`, `inv_sq_mul_exp_neg_div_le`, `inv_cube_mul_exp_neg_div_le`
* `polarClosedLoopVec`, `contDiffOn_polarClosedLoopVec`, `exists_maximal_closedLoopPolarSol`

## Source correspondence

* `\eqref{eq:unicycle_polar}` (`\eqref{eq:unicycle_polar-rho}`, `\eqref{eq:unicycle_polar-delta}`,
  `\eqref{eq:unicycle_polar-gamma}`): `IsCartesianUnicycleSolOn`, `IsPolarUnicycleSolOn`,
  `polarCartX`, `polarCartY`, `polarCartTheta`, `IsPolarUnicycleSolOn.isCartesianUnicycleSolOn`,
  `IsClosedLoopPolarSolOn`.
* `\eqref{eq:unicycle_polardrho}` (`\eqref{eq:unicycle_polar-deltadrho}`,
  `\eqref{eq:unicycle_polar-gammadrho}`): `IsPolarUnicycleSolOn.deriv_delta_of_comp_rho`,
  `IsPolarUnicycleSolOn.deriv_gamma_of_comp_rho`,
  `IsPolarUnicycleSolOn.deriv_delta_gamma_of_comp_rho`.
* Lemma 1 (`\label{lem1}`, Appendix `\label{appA}`): `lyapunov_le_rpow_of_derivWithin_ge`,
  `lyapunov_le_exp_inv_of_derivWithin_ge`, together with trajectory-level forms
  `traj_le_rpow_of_deriv_le`, `traj_le_exp_inv_of_deriv_le`, `traj_eq_exp_inv_of_deriv_eq`,
  `traj_ge_exp_inv_of_deriv_ge`.
* Lemma 2 (`\label{lem2}`, Appendix `\label{appA}`): `lemma2Horizon`, `rho_le_linear_of_isClassK`,
  `rho_le_linear_of_tan_sq_le`, `rho_ge_sub_mul`.
* Backstepping condition factor `\eqref{eq:M}` and matrix $P(c_1)$: `backstepBoundM`,
  `backstepMatrixP`, `sq_add_sq_backstep_le`, `sq_add_sq_le_backstep`,
  `sq_add_sq_le_backstepBoundM_sq_mul`.
* Closed-loop maximal existence, finite-time parking $\rho(T) = 0$, and bootstrap / singular decay
  machinery across Sections 3–4: `abs_gamma_le_arctan_of_bootstrap`,
  `abs_delta_gamma_le_arctan_of_bootstrap`, `inv_mul_exp_neg_div_le`, `inv_sq_mul_exp_neg_div_le`,
  `inv_cube_mul_exp_neg_div_le`, `polarClosedLoopVec`, `exists_maximal_closedLoopPolarSol`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_25571

open Filter Function Metric Set Topology ODE

/-! ## 1. Cartesian and Polar Unicycle Kinematics -/

section Kinematics

/-- A triple of planar position and heading curves `(x, y, θ)` satisfies the Cartesian unicycle
kinematics $\dot{x} = v \cos\theta$, $\dot{y} = v \sin\theta$, $\dot{\theta} = \omega$ within
`s`. -/
def IsCartesianUnicycleSolOn (v ω : ℝ → ℝ) (s : Set ℝ) (x y θ : ℝ → ℝ) : Prop :=
  (∀ t ∈ s, HasDerivWithinAt x (v t * Real.cos (θ t)) s t) ∧
    (∀ t ∈ s, HasDerivWithinAt y (v t * Real.sin (θ t)) s t) ∧
    ∀ t ∈ s, HasDerivWithinAt θ (ω t) s t

/-- Defining equality for `Papers.arxiv_2509_25571.IsCartesianUnicycleSolOn`. -/
theorem isCartesianUnicycleSolOn_def (v ω : ℝ → ℝ) (s : Set ℝ) (x y θ : ℝ → ℝ) :
    IsCartesianUnicycleSolOn v ω s x y θ =
      ((∀ t ∈ s, HasDerivWithinAt x (v t * Real.cos (θ t)) s t) ∧
        (∀ t ∈ s, HasDerivWithinAt y (v t * Real.sin (θ t)) s t) ∧
        ∀ t ∈ s, HasDerivWithinAt θ (ω t) s t) := rfl

@[simp, grind =]
theorem isCartesianUnicycleSolOn_iff {v ω : ℝ → ℝ} {s : Set ℝ} {x y θ : ℝ → ℝ} :
    IsCartesianUnicycleSolOn v ω s x y θ ↔
      (∀ t ∈ s, HasDerivWithinAt x (v t * Real.cos (θ t)) s t) ∧
        (∀ t ∈ s, HasDerivWithinAt y (v t * Real.sin (θ t)) s t) ∧
        ∀ t ∈ s, HasDerivWithinAt θ (ω t) s t := Iff.rfl

namespace IsCartesianUnicycleSolOn

variable {v ω : ℝ → ℝ} {s : Set ℝ} {x y θ : ℝ → ℝ}

/-- Forward derivative of `x` within `s`. -/
theorem hasDerivWithinAt_x (h : IsCartesianUnicycleSolOn v ω s x y θ) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt x (v t * Real.cos (θ t)) s t := h.1 t ht

/-- Forward derivative of `y` within `s`. -/
theorem hasDerivWithinAt_y (h : IsCartesianUnicycleSolOn v ω s x y θ) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt y (v t * Real.sin (θ t)) s t := h.2.1 t ht

/-- Angular derivative of `θ` within `s`. -/
theorem hasDerivWithinAt_theta (h : IsCartesianUnicycleSolOn v ω s x y θ) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt θ (ω t) s t := h.2.2 t ht

/-- Continuity of `x` on `s`. -/
theorem continuousOn_x (h : IsCartesianUnicycleSolOn v ω s x y θ) : ContinuousOn x s :=
  fun _ ht ↦ (h.hasDerivWithinAt_x ht).continuousWithinAt

/-- Continuity of `y` on `s`. -/
theorem continuousOn_y (h : IsCartesianUnicycleSolOn v ω s x y θ) : ContinuousOn y s :=
  fun _ ht ↦ (h.hasDerivWithinAt_y ht).continuousWithinAt

/-- Continuity of `θ` on `s`. -/
theorem continuousOn_theta (h : IsCartesianUnicycleSolOn v ω s x y θ) : ContinuousOn θ s :=
  fun _ ht ↦ (h.hasDerivWithinAt_theta ht).continuousWithinAt

end IsCartesianUnicycleSolOn

/-- A triple `(ρ, δ, γ)` satisfies the polar unicycle kinematics $\dot{\rho} = -v \cos\gamma$,
$\dot{\delta} = (v / \rho) \sin\gamma$, $\dot{\gamma} = (v / \rho) \sin\gamma - \omega$ on `[0, T)`
if `0 < T` and `0 < ρ t` holds alongside the three differential equations within `Set.Ico 0 T`. -/
def IsPolarUnicycleSolOn (v ω : ℝ → ℝ) (T : ℝ) (ρ δ γ : ℝ → ℝ) : Prop :=
  0 < T ∧ (∀ t ∈ Ico 0 T, 0 < ρ t) ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt ρ (-v t * Real.cos (γ t)) (Ico 0 T) t) ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (v t / ρ t * Real.sin (γ t)) (Ico 0 T) t) ∧
    ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (v t / ρ t * Real.sin (γ t) - ω t) (Ico 0 T) t

/-- Defining equality for `Papers.arxiv_2509_25571.IsPolarUnicycleSolOn`. -/
theorem isPolarUnicycleSolOn_def (v ω : ℝ → ℝ) (T : ℝ) (ρ δ γ : ℝ → ℝ) :
    IsPolarUnicycleSolOn v ω T ρ δ γ =
      (0 < T ∧ (∀ t ∈ Ico 0 T, 0 < ρ t) ∧
        (∀ t ∈ Ico 0 T, HasDerivWithinAt ρ (-v t * Real.cos (γ t)) (Ico 0 T) t) ∧
        (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (v t / ρ t * Real.sin (γ t)) (Ico 0 T) t) ∧
        ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (v t / ρ t * Real.sin (γ t) - ω t) (Ico 0 T) t) := rfl

@[simp, grind =]
theorem isPolarUnicycleSolOn_iff {v ω : ℝ → ℝ} {T : ℝ} {ρ δ γ : ℝ → ℝ} :
    IsPolarUnicycleSolOn v ω T ρ δ γ ↔
      0 < T ∧ (∀ t ∈ Ico 0 T, 0 < ρ t) ∧
        (∀ t ∈ Ico 0 T, HasDerivWithinAt ρ (-v t * Real.cos (γ t)) (Ico 0 T) t) ∧
        (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (v t / ρ t * Real.sin (γ t)) (Ico 0 T) t) ∧
        ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (v t / ρ t * Real.sin (γ t) - ω t) (Ico 0 T) t :=
  Iff.rfl

/-- Polar-to-Cartesian horizontal coordinate $x = -\rho \cos\delta$. -/
noncomputable def polarCartX (ρ δ : ℝ) : ℝ := -ρ * Real.cos δ

/-- Polar-to-Cartesian vertical coordinate $y = -\rho \sin\delta$. -/
noncomputable def polarCartY (ρ δ : ℝ) : ℝ := -ρ * Real.sin δ

/-- Polar-to-Cartesian vehicle heading angle $\theta = \delta - \gamma$. -/
def polarCartTheta (δ γ : ℝ) : ℝ := δ - γ

/-- Defining equality for `Papers.arxiv_2509_25571.polarCartX`. -/
theorem polarCartX_def (ρ δ : ℝ) : polarCartX ρ δ = -ρ * Real.cos δ := rfl

/-- Defining equality for `Papers.arxiv_2509_25571.polarCartY`. -/
theorem polarCartY_def (ρ δ : ℝ) : polarCartY ρ δ = -ρ * Real.sin δ := rfl

/-- Defining equality for `Papers.arxiv_2509_25571.polarCartTheta`. -/
theorem polarCartTheta_def (δ γ : ℝ) : polarCartTheta δ γ = δ - γ := rfl

@[simp, grind =]
theorem polarCartX_apply (ρ δ : ℝ) : polarCartX ρ δ = -ρ * Real.cos δ := rfl

@[simp, grind =]
theorem polarCartY_apply (ρ δ : ℝ) : polarCartY ρ δ = -ρ * Real.sin δ := rfl

@[simp, grind =]
theorem polarCartTheta_apply (δ γ : ℝ) : polarCartTheta δ γ = δ - γ := rfl

/-- Squared Euclidean distance identity $x^2 + y^2 = \rho^2$ for polar coordinates. -/
theorem polarCartX_sq_add_polarCartY_sq (ρ δ : ℝ) :
    polarCartX ρ δ ^ 2 + polarCartY ρ δ ^ 2 = ρ ^ 2 := by
  calc
    polarCartX ρ δ ^ 2 + polarCartY ρ δ ^ 2
      = ρ ^ 2 * (Real.cos δ ^ 2 + Real.sin δ ^ 2) := by
        rw [polarCartX_apply, polarCartY_apply]; ring
    _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Euclidean norm identity $\sqrt{x^2 + y^2} = \rho$ for nonnegative radial distance `0 ≤ ρ`. -/
theorem sqrt_polarCartX_sq_add_polarCartY_sq {ρ : ℝ} (hρ : 0 ≤ ρ) (δ : ℝ) :
    Real.sqrt (polarCartX ρ δ ^ 2 + polarCartY ρ δ ^ 2) = ρ := by
  rw [polarCartX_sq_add_polarCartY_sq, Real.sqrt_sq hρ]

/-- Lower half-plane safety property: whenever `0 ≤ ρ` and `δ ∈ [0, π)`, the vertical Cartesian
coordinate satisfies `polarCartY ρ δ ≤ 0`. -/
theorem polarCartY_nonpos {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : δ ∈ Ico 0 Real.pi) :
    polarCartY ρ δ ≤ 0 := by
  rw [polarCartY_apply]
  have hsin : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ.1 hδ.2.le
  nlinarith

/-- At zero radial distance, the horizontal Cartesian coordinate vanishes. -/
theorem polarCartX_zero (δ : ℝ) : polarCartX 0 δ = 0 := by simp

/-- At zero radial distance, the vertical Cartesian coordinate vanishes. -/
theorem polarCartY_zero (δ : ℝ) : polarCartY 0 δ = 0 := by simp

/-- When both polar and line-of-sight angles vanish, the Cartesian heading angle vanishes. -/
theorem polarCartTheta_zero : polarCartTheta 0 0 = 0 := by simp

namespace IsPolarUnicycleSolOn

variable {v ω : ℝ → ℝ} {T : ℝ} {ρ δ γ : ℝ → ℝ}

/-- Positivity of the horizon `T` for a polar unicycle trajectory. -/
theorem pos (h : IsPolarUnicycleSolOn v ω T ρ δ γ) : 0 < T := h.1

/-- Strict positivity of the radial distance `ρ t` on `[0, T)`. -/
theorem rho_pos (h : IsPolarUnicycleSolOn v ω T ρ δ γ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 < ρ t := h.2.1 t ht

/-- Nonnegativity of `ρ t` on `[0, T)`. -/
theorem rho_nonneg (h : IsPolarUnicycleSolOn v ω T ρ δ γ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 ≤ ρ t := (h.rho_pos ht).le

/-- Nonvanishing of `ρ t` on `[0, T)`. -/
theorem rho_ne_zero (h : IsPolarUnicycleSolOn v ω T ρ δ γ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ρ t ≠ 0 := (h.rho_pos ht).ne'

/-- Derivative of `ρ` within `Set.Ico 0 T`. -/
theorem hasDerivWithinAt_rho (h : IsPolarUnicycleSolOn v ω T ρ δ γ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt ρ (-v t * Real.cos (γ t)) (Ico 0 T) t := h.2.2.1 t ht

/-- Derivative of `δ` within `Set.Ico 0 T`. -/
theorem hasDerivWithinAt_delta (h : IsPolarUnicycleSolOn v ω T ρ δ γ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt δ (v t / ρ t * Real.sin (γ t)) (Ico 0 T) t := h.2.2.2.1 t ht

/-- Derivative of `γ` within `Set.Ico 0 T`. -/
theorem hasDerivWithinAt_gamma (h : IsPolarUnicycleSolOn v ω T ρ δ γ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt γ (v t / ρ t * Real.sin (γ t) - ω t) (Ico 0 T) t := h.2.2.2.2 t ht

/-- Continuity of `ρ` on `Set.Ico 0 T`. -/
theorem continuousOn_rho (h : IsPolarUnicycleSolOn v ω T ρ δ γ) : ContinuousOn ρ (Ico 0 T) :=
  fun _ ht ↦ (h.hasDerivWithinAt_rho ht).continuousWithinAt

/-- Continuity of `δ` on `Set.Ico 0 T`. -/
theorem continuousOn_delta (h : IsPolarUnicycleSolOn v ω T ρ δ γ) : ContinuousOn δ (Ico 0 T) :=
  fun _ ht ↦ (h.hasDerivWithinAt_delta ht).continuousWithinAt

/-- Continuity of `γ` on `Set.Ico 0 T`. -/
theorem continuousOn_gamma (h : IsPolarUnicycleSolOn v ω T ρ δ γ) : ContinuousOn γ (Ico 0 T) :=
  fun _ ht ↦ (h.hasDerivWithinAt_gamma ht).continuousWithinAt

/-- Restriction of a polar unicycle trajectory from `[0, T)` to `[0, T')` for `0 < T' ≤ T`. -/
theorem restrict (h : IsPolarUnicycleSolOn v ω T ρ δ γ) {T' : ℝ} (h0 : 0 < T') (hT' : T' ≤ T) :
    IsPolarUnicycleSolOn v ω T' ρ δ γ :=
  ⟨h0, fun _ ht ↦ h.rho_pos (Ico_subset_Ico_right hT' ht),
    fun _ ht ↦ (h.hasDerivWithinAt_rho (Ico_subset_Ico_right hT' ht)).mono
      (Ico_subset_Ico_right hT'),
    fun _ ht ↦ (h.hasDerivWithinAt_delta (Ico_subset_Ico_right hT' ht)).mono
      (Ico_subset_Ico_right hT'),
    fun _ ht ↦ (h.hasDerivWithinAt_gamma (Ico_subset_Ico_right hT' ht)).mono
      (Ico_subset_Ico_right hT')⟩

/-- Derivative of `t ↦ Real.tan (γ t)` within `Set.Ico 0 T` whenever `Real.cos (γ t) ≠ 0`. -/
theorem hasDerivWithinAt_tan_gamma (h : IsPolarUnicycleSolOn v ω T ρ δ γ) {t : ℝ}
    (ht : t ∈ Ico 0 T) (hcos : Real.cos (γ t) ≠ 0) :
    HasDerivWithinAt (fun s ↦ Real.tan (γ s))
      ((v t / ρ t * Real.sin (γ t) - ω t) / Real.cos (γ t) ^ 2) (Ico 0 T) t :=
  ((Real.hasDerivAt_tan hcos).comp_hasDerivWithinAt t (h.hasDerivWithinAt_gamma ht)).congr_deriv
    (by ring)

/-- Feedback-linearized derivative of `t ↦ Real.tan (γ t)` under the steering law
$\omega(t) = (v(t) / \rho(t)) (\sin\gamma(t) + \cos^3\gamma(t)\, \bar{\omega})$. -/
theorem hasDerivWithinAt_tan_gamma_of_barOmega (h : IsPolarUnicycleSolOn v ω T ρ δ γ)
    {t ωbar : ℝ} (ht : t ∈ Ico 0 T) (hcos : Real.cos (γ t) ≠ 0)
    (hω : ω t = v t / ρ t * (Real.sin (γ t) + Real.cos (γ t) ^ 3 * ωbar)) :
    HasDerivWithinAt (fun s ↦ Real.tan (γ s))
      (-(v t * Real.cos (γ t) / ρ t) * ωbar) (Ico 0 T) t := by
  refine (h.hasDerivWithinAt_tan_gamma ht hcos).congr_deriv ?_
  rw [hω]
  field_simp [hcos]
  ring

/-- Every polar unicycle trajectory on `[0, T)` induces a Cartesian unicycle trajectory on
`Set.Ico 0 T` via `Papers.arxiv_2509_25571.polarCartX`, `Papers.arxiv_2509_25571.polarCartY`,
and `Papers.arxiv_2509_25571.polarCartTheta`. -/
theorem isCartesianUnicycleSolOn (h : IsPolarUnicycleSolOn v ω T ρ δ γ) :
    IsCartesianUnicycleSolOn v ω (Ico 0 T)
      (fun t ↦ polarCartX (ρ t) (δ t))
      (fun t ↦ polarCartY (ρ t) (δ t))
      (fun t ↦ polarCartTheta (δ t) (γ t)) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hcosδ : HasDerivWithinAt (fun s ↦ Real.cos (δ s))
        (-Real.sin (δ t) * (v t / ρ t * Real.sin (γ t))) (Ico 0 T) t :=
      (Real.hasDerivAt_cos (δ t)).comp_hasDerivWithinAt t (h.hasDerivWithinAt_delta ht)
    have hnegρ : HasDerivWithinAt (fun s ↦ -ρ s) (-(-v t * Real.cos (γ t))) (Ico 0 T) t :=
      (h.hasDerivWithinAt_rho ht).neg
    have hρ_ne := h.rho_ne_zero ht
    refine (hnegρ.mul hcosδ).congr_deriv ?_
    dsimp only [polarCartTheta_apply]
    rw [Real.cos_sub]
    field_simp [hρ_ne]
  · have hsinδ : HasDerivWithinAt (fun s ↦ Real.sin (δ s))
        (Real.cos (δ t) * (v t / ρ t * Real.sin (γ t))) (Ico 0 T) t :=
      (Real.hasDerivAt_sin (δ t)).comp_hasDerivWithinAt t (h.hasDerivWithinAt_delta ht)
    have hnegρ : HasDerivWithinAt (fun s ↦ -ρ s) (-(-v t * Real.cos (γ t))) (Ico 0 T) t :=
      (h.hasDerivWithinAt_rho ht).neg
    have hρ_ne := h.rho_ne_zero ht
    refine (hnegρ.mul hsinδ).congr_deriv ?_
    dsimp only [polarCartTheta_apply]
    rw [Real.sin_sub]
    field_simp [hρ_ne]
    ring
  · exact ((h.hasDerivWithinAt_delta ht).sub (h.hasDerivWithinAt_gamma ht)).congr_deriv (by ring)

/-- Distance-derivative chain-rule identity $d\delta / d\rho = -(1 / \rho) \tan\gamma$ when `δ`
factors as `δRho ∘ ρ` on `Set.Ico 0 T`. -/
theorem deriv_delta_of_comp_rho (h : IsPolarUnicycleSolOn v ω T ρ δ γ)
    {δRho : ℝ → ℝ} {s : Set ℝ} {t dδ : ℝ} (ht : t ∈ Ico 0 T)
    (hmaps : MapsTo ρ (Ico 0 T) s) (hδ : EqOn δ (δRho ∘ ρ) (Ico 0 T))
    (hdδ : HasDerivWithinAt δRho dδ s (ρ t))
    (hv : v t ≠ 0) (hcos : Real.cos (γ t) ≠ 0) :
    dδ = -(1 / ρ t) * Real.tan (γ t) := by
  have hcomp : HasDerivWithinAt δ (dδ * (-v t * Real.cos (γ t))) (Ico 0 T) t :=
    (hdδ.comp t (h.hasDerivWithinAt_rho ht) hmaps).congr hδ (hδ ht)
  have heq : dδ * (-v t * Real.cos (γ t)) = v t / ρ t * Real.sin (γ t) :=
    (uniqueDiffOn_Ico 0 T t ht).eq_deriv _ hcomp (h.hasDerivWithinAt_delta ht)
  have hρ_ne := h.rho_ne_zero ht
  have hden : -v t * Real.cos (γ t) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hv) hcos
  rw [Real.tan_eq_sin_div_cos]
  apply mul_right_cancel₀ hden
  rw [heq]
  field_simp [hρ_ne, hcos]

/-- Distance-derivative chain-rule identity
$d\gamma / d\rho = -(1 / \rho) \tan\gamma + \omega / (v \cos\gamma)$ when `γ` factors as
`γRho ∘ ρ` on `Set.Ico 0 T`. -/
theorem deriv_gamma_of_comp_rho (h : IsPolarUnicycleSolOn v ω T ρ δ γ)
    {γRho : ℝ → ℝ} {s : Set ℝ} {t dγ : ℝ} (ht : t ∈ Ico 0 T)
    (hmaps : MapsTo ρ (Ico 0 T) s) (hγ : EqOn γ (γRho ∘ ρ) (Ico 0 T))
    (hdγ : HasDerivWithinAt γRho dγ s (ρ t))
    (hv : v t ≠ 0) (hcos : Real.cos (γ t) ≠ 0) :
    dγ = -(1 / ρ t) * Real.tan (γ t) + ω t / (v t * Real.cos (γ t)) := by
  have hcomp : HasDerivWithinAt γ (dγ * (-v t * Real.cos (γ t))) (Ico 0 T) t :=
    (hdγ.comp t (h.hasDerivWithinAt_rho ht) hmaps).congr hγ (hγ ht)
  have heq : dγ * (-v t * Real.cos (γ t)) = v t / ρ t * Real.sin (γ t) - ω t :=
    (uniqueDiffOn_Ico 0 T t ht).eq_deriv _ hcomp (h.hasDerivWithinAt_gamma ht)
  have hρ_ne := h.rho_ne_zero ht
  have hden : -v t * Real.cos (γ t) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hv) hcos
  rw [Real.tan_eq_sin_div_cos]
  apply mul_right_cancel₀ hden
  rw [heq]
  field_simp [hρ_ne, hv, hcos]
  ring

/-- Combined distance-derivative system for `δ = δRho ∘ ρ` and `γ = γRho ∘ ρ` along a polar
unicycle trajectory with `v t ≠ 0` and `Real.cos (γ t) ≠ 0`. -/
theorem deriv_delta_gamma_of_comp_rho (h : IsPolarUnicycleSolOn v ω T ρ δ γ)
    {δRho γRho : ℝ → ℝ} {s : Set ℝ} {t dδ dγ : ℝ} (ht : t ∈ Ico 0 T)
    (hmaps : MapsTo ρ (Ico 0 T) s) (hδ : δ = δRho ∘ ρ) (hγ : γ = γRho ∘ ρ)
    (hdδ : HasDerivWithinAt δRho dδ s (ρ t)) (hdγ : HasDerivWithinAt γRho dγ s (ρ t))
    (hv : v t ≠ 0) (hcos : Real.cos (γ t) ≠ 0) :
    dδ = -(1 / ρ t) * Real.tan (γ t) ∧
      dγ = -(1 / ρ t) * Real.tan (γ t) + ω t / (v t * Real.cos (γ t)) :=
  ⟨h.deriv_delta_of_comp_rho ht hmaps (hδ ▸ eqOn_refl _ _) hdδ hv hcos,
    h.deriv_gamma_of_comp_rho ht hmaps (hγ ▸ eqOn_refl _ _) hdγ hv hcos⟩

end IsPolarUnicycleSolOn

/-- Closed-loop polar unicycle solution predicate on `[0, T)` for state-feedback laws `(vLaw, ωLaw)`
starting from `(ρ₀, δ₀, γ₀)`. -/
def IsClosedLoopPolarSolOn (vLaw ωLaw : ℝ → ℝ → ℝ → ℝ) (ρ₀ δ₀ γ₀ T : ℝ)
    (ρ δ γ : ℝ → ℝ) : Prop :=
  ρ 0 = ρ₀ ∧ δ 0 = δ₀ ∧ γ 0 = γ₀ ∧
    IsPolarUnicycleSolOn (fun t ↦ vLaw (ρ t) (δ t) (γ t)) (fun t ↦ ωLaw (ρ t) (δ t) (γ t)) T ρ δ γ

/-- Defining equality for `Papers.arxiv_2509_25571.IsClosedLoopPolarSolOn`. -/
theorem isClosedLoopPolarSolOn_def (vLaw ωLaw : ℝ → ℝ → ℝ → ℝ) (ρ₀ δ₀ γ₀ T : ℝ)
    (ρ δ γ : ℝ → ℝ) :
    IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T ρ δ γ =
      (ρ 0 = ρ₀ ∧ δ 0 = δ₀ ∧ γ 0 = γ₀ ∧
        IsPolarUnicycleSolOn (fun t ↦ vLaw (ρ t) (δ t) (γ t))
          (fun t ↦ ωLaw (ρ t) (δ t) (γ t)) T ρ δ γ) := rfl

@[simp, grind =]
theorem isClosedLoopPolarSolOn_iff {vLaw ωLaw : ℝ → ℝ → ℝ → ℝ} {ρ₀ δ₀ γ₀ T : ℝ}
    {ρ δ γ : ℝ → ℝ} :
    IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T ρ δ γ ↔
      ρ 0 = ρ₀ ∧ δ 0 = δ₀ ∧ γ 0 = γ₀ ∧
        IsPolarUnicycleSolOn (fun t ↦ vLaw (ρ t) (δ t) (γ t))
          (fun t ↦ ωLaw (ρ t) (δ t) (γ t)) T ρ δ γ := Iff.rfl

namespace IsClosedLoopPolarSolOn

variable {vLaw ωLaw : ℝ → ℝ → ℝ → ℝ} {ρ₀ δ₀ γ₀ T : ℝ} {ρ δ γ : ℝ → ℝ}

/-- Initial radial distance `ρ 0 = ρ₀`. -/
theorem rho_zero (h : IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T ρ δ γ) : ρ 0 = ρ₀ := h.1

/-- Initial polar angle `δ 0 = δ₀`. -/
theorem delta_zero (h : IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T ρ δ γ) : δ 0 = δ₀ := h.2.1

/-- Initial line-of-sight angle `γ 0 = γ₀`. -/
theorem gamma_zero (h : IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T ρ δ γ) : γ 0 = γ₀ := h.2.2.1

/-- Underlying open-loop polar trajectory predicate. -/
theorem isPolarUnicycleSolOn (h : IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T ρ δ γ) :
    IsPolarUnicycleSolOn (fun t ↦ vLaw (ρ t) (δ t) (γ t))
      (fun t ↦ ωLaw (ρ t) (δ t) (γ t)) T ρ δ γ := h.2.2.2

/-- Positivity of the horizon `T`. -/
theorem pos (h : IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T ρ δ γ) : 0 < T :=
  h.isPolarUnicycleSolOn.pos

/-- Strict positivity of `ρ t` on `[0, T)`. -/
theorem rho_pos (h : IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T ρ δ γ) {t : ℝ}
    (ht : t ∈ Ico 0 T) : 0 < ρ t := h.isPolarUnicycleSolOn.rho_pos ht

/-- Derivative of `ρ` within `Set.Ico 0 T`. -/
theorem hasDerivWithinAt_rho (h : IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T ρ δ γ) {t : ℝ}
    (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt ρ (-vLaw (ρ t) (δ t) (γ t) * Real.cos (γ t)) (Ico 0 T) t :=
  h.isPolarUnicycleSolOn.hasDerivWithinAt_rho ht

/-- Derivative of `δ` within `Set.Ico 0 T`. -/
theorem hasDerivWithinAt_delta (h : IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T ρ δ γ) {t : ℝ}
    (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt δ (vLaw (ρ t) (δ t) (γ t) / ρ t * Real.sin (γ t)) (Ico 0 T) t :=
  h.isPolarUnicycleSolOn.hasDerivWithinAt_delta ht

/-- Derivative of `γ` within `Set.Ico 0 T`. -/
theorem hasDerivWithinAt_gamma (h : IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T ρ δ γ) {t : ℝ}
    (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt γ
      (vLaw (ρ t) (δ t) (γ t) / ρ t * Real.sin (γ t) - ωLaw (ρ t) (δ t) (γ t)) (Ico 0 T) t :=
  h.isPolarUnicycleSolOn.hasDerivWithinAt_gamma ht

/-- Continuity of `ρ` on `Set.Ico 0 T`. -/
theorem continuousOn_rho (h : IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T ρ δ γ) :
    ContinuousOn ρ (Ico 0 T) := h.isPolarUnicycleSolOn.continuousOn_rho

/-- Continuity of `δ` on `Set.Ico 0 T`. -/
theorem continuousOn_delta (h : IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T ρ δ γ) :
    ContinuousOn δ (Ico 0 T) := h.isPolarUnicycleSolOn.continuousOn_delta

/-- Continuity of `γ` on `Set.Ico 0 T`. -/
theorem continuousOn_gamma (h : IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T ρ δ γ) :
    ContinuousOn γ (Ico 0 T) := h.isPolarUnicycleSolOn.continuousOn_gamma

/-- Restriction of a closed-loop polar trajectory to `[0, T')` for `0 < T' ≤ T`. -/
theorem restrict (h : IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T ρ δ γ) {T' : ℝ}
    (h0 : 0 < T') (hT' : T' ≤ T) :
    IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T' ρ δ γ :=
  ⟨h.rho_zero, h.delta_zero, h.gamma_zero, h.isPolarUnicycleSolOn.restrict h0 hT'⟩

/-- Associated Cartesian unicycle trajectory on `Set.Ico 0 T`. -/
theorem isCartesianUnicycleSolOn (h : IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T ρ δ γ) :
    IsCartesianUnicycleSolOn (fun t ↦ vLaw (ρ t) (δ t) (γ t))
      (fun t ↦ ωLaw (ρ t) (δ t) (γ t)) (Ico 0 T)
      (fun t ↦ polarCartX (ρ t) (δ t))
      (fun t ↦ polarCartY (ρ t) (δ t))
      (fun t ↦ polarCartTheta (δ t) (γ t)) :=
  h.isPolarUnicycleSolOn.isCartesianUnicycleSolOn

end IsClosedLoopPolarSolOn

end Kinematics

/-! ## 2. Distance-Scale Lyapunov Comparison and Trajectory Helpers -/

section LyapunovComparison

private lemma hasDerivAt_derivWithin_Icc_of_mem_Ioo {V : ℝ → ℝ} {ρ₀ r : ℝ}
    (hV : ContDiffOn ℝ 1 V (Icc 0 ρ₀)) (hr : r ∈ Ioo 0 ρ₀) :
    HasDerivAt V (derivWithin V (Icc 0 ρ₀) r) r := by
  have hnhds : Icc 0 ρ₀ ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
  have hdiff : DifferentiableAt ℝ V r :=
    ((hV r ⟨hr.1.le, hr.2.le⟩).contDiffAt hnhds).differentiableAt one_ne_zero
  rw [derivWithin_of_mem_nhds hnhds]
  exact hdiff.hasDerivAt

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn g (Icc a b))
    (hd : ∀ r ∈ Ioo a b, HasDerivAt g (g' r) r)
    (hnonneg : ∀ r ∈ Ioo a b, 0 ≤ g' r) :
    MonotoneOn g (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
    (fun r hr ↦
      (hd r (by simpa only [interior_Icc] using hr)).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by
      have hr' : r ∈ Ioo a b := by simpa only [interior_Icc] using hr
      rw [(hd r hr').deriv]
      exact hnonneg r hr')

private lemma antitoneOn_Ico_of_hasDerivWithinAt_nonpos {g g' : ℝ → ℝ} {T : ℝ}
    (hgd : ∀ s ∈ Ico 0 T, HasDerivWithinAt g (g' s) (Ico 0 T) s)
    (hle : ∀ s ∈ Ico 0 T, g' s ≤ 0) :
    AntitoneOn g (Ico 0 T) := by
  intro a ha b hb hab
  have hsub : Icc a b ⊆ Ico 0 T := fun s hs ↦ ⟨ha.1.trans hs.1, hs.2.trans_lt hb.2⟩
  have hcont : ContinuousOn g (Icc a b) :=
    fun s hs ↦ (hgd s (hsub hs)).continuousWithinAt.mono hsub
  have hd : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s := fun s hs ↦
    (hgd s ⟨ha.1.trans hs.1.le, hs.2.trans hb.2⟩).hasDerivAt
      (Ico_mem_nhds (ha.1.trans_lt hs.1) (hs.2.trans hb.2))
  exact antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont
    (fun s hs ↦
      (hd s (by simpa only [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      have hs' : s ∈ Ioo a b := by simpa only [interior_Icc] using hs
      rw [(hd s hs').deriv]
      exact hle s ⟨ha.1.trans hs'.1.le, hs'.2.trans hb.2⟩)
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- **Power-law distance comparison**: if `0 < a` and a continuously differentiable nonnegative
function `V` on `[0, ρ₀]` satisfies $(a / r)\, V(r) \le dV / dr$ on `(0, ρ₀]`, then
$V(\rho) \le V(\rho_0) (\rho / \rho_0)^a$ for every `ρ ∈ (0, ρ₀]`. -/
theorem lyapunov_le_rpow_of_derivWithin_ge {V : ℝ → ℝ} {a ρ₀ ρ : ℝ}
    (ha : 0 < a) (hV : ContDiffOn ℝ 1 V (Icc 0 ρ₀))
    (hV_nonneg : ∀ r ∈ Icc 0 ρ₀, 0 ≤ V r)
    (hderiv : ∀ r ∈ Ioc 0 ρ₀, a / r * V r ≤ derivWithin V (Icc 0 ρ₀) r)
    (hρ : ρ ∈ Ioc 0 ρ₀) :
    V ρ ≤ V ρ₀ * (ρ / ρ₀) ^ a := by
  have hρ₀_pos : 0 < ρ₀ := hρ.1.trans_le hρ.2
  rcases (hV_nonneg ρ ⟨hρ.1.le, hρ.2⟩).eq_or_lt with hVρ0 | hVρ_pos
  · rw [← hVρ0]
    exact mul_nonneg (hV_nonneg ρ₀ ⟨hρ₀_pos.le, le_rfl⟩)
      (Real.rpow_nonneg (div_nonneg hρ.1.le hρ₀_pos.le) a)
  · have hV_cont : ContinuousOn V (Icc ρ ρ₀) :=
      hV.continuousOn.mono (Icc_subset_Icc_left hρ.1.le)
    have hV_mono : MonotoneOn V (Icc ρ ρ₀) :=
      monotoneOn_Icc_of_hasDerivAt_nonneg hV_cont
        (fun r hr ↦ hasDerivAt_derivWithin_Icc_of_mem_Ioo hV ⟨hρ.1.trans hr.1, hr.2⟩)
        (fun r hr ↦ by
          have hr_pos : 0 < r := hρ.1.trans hr.1
          have hVr : 0 ≤ V r := hV_nonneg r ⟨hr_pos.le, hr.2.le⟩
          exact (mul_nonneg (div_nonneg ha.le hr_pos.le) hVr).trans
            (hderiv r ⟨hr_pos, hr.2.le⟩))
    have hVr_pos : ∀ r ∈ Icc ρ ρ₀, 0 < V r := fun r hr ↦
      hVρ_pos.trans_le (hV_mono ⟨le_rfl, hρ.2⟩ hr hr.1)
    let g : ℝ → ℝ := fun r ↦ Real.log (V r) - a * Real.log r
    have hg_cont : ContinuousOn g (Icc ρ ρ₀) :=
      (hV_cont.log fun r hr ↦ (hVr_pos r hr).ne').sub
        (continuousOn_const.mul (continuousOn_id.log fun r hr ↦ (hρ.1.trans_le hr.1).ne'))
    have hg_mono : MonotoneOn g (Icc ρ ρ₀) :=
      monotoneOn_Icc_of_hasDerivAt_nonneg hg_cont
        (fun r hr ↦
          ((hasDerivAt_derivWithin_Icc_of_mem_Ioo hV ⟨hρ.1.trans hr.1, hr.2⟩).log
            (hVr_pos r ⟨hr.1.le, hr.2.le⟩).ne').sub
            ((Real.hasDerivAt_log (hρ.1.trans hr.1).ne').const_mul a))
        (fun r hr ↦ by
          have hr_pos : 0 < r := hρ.1.trans hr.1
          have hVr : 0 < V r := hVr_pos r ⟨hr.1.le, hr.2.le⟩
          have hd := hderiv r ⟨hr_pos, hr.2.le⟩
          have hdiv : a * r⁻¹ ≤ derivWithin V (Icc 0 ρ₀) r / V r := by
            rw [le_div_iff₀ hVr]
            simpa only [div_eq_mul_inv] using hd
          linarith)
    have hgle := hg_mono ⟨le_rfl, hρ.2⟩ ⟨hρ.2, le_rfl⟩ hρ.2
    have hVρ₀_pos : 0 < V ρ₀ := hVr_pos ρ₀ ⟨hρ.2, le_rfl⟩
    have hlog_le : Real.log (V ρ) ≤ Real.log (V ρ₀ * (ρ / ρ₀) ^ a) := by
      rw [Real.log_mul hVρ₀_pos.ne' (Real.rpow_pos_of_pos (div_pos hρ.1 hρ₀_pos) a).ne',
        Real.log_rpow (div_pos hρ.1 hρ₀_pos), Real.log_div hρ.1.ne' hρ₀_pos.ne']
      dsimp only [g] at hgle
      linarith
    exact (Real.log_le_log_iff hVρ_pos
      (mul_pos hVρ₀_pos (Real.rpow_pos_of_pos (div_pos hρ.1 hρ₀_pos) a))).mp hlog_le

/-- **Exponential-inverse distance comparison**: if `0 < a` and a continuously differentiable
nonnegative function `V` on `[0, ρ₀]` satisfies $(a / r^2)\, V(r) \le dV / dr$ on `(0, ρ₀]`, then
$V(\rho) \le V(\rho_0) \exp(a (1 / \rho_0 - 1 / \rho))$ for every `ρ ∈ (0, ρ₀]`. -/
theorem lyapunov_le_exp_inv_of_derivWithin_ge {V : ℝ → ℝ} {a ρ₀ ρ : ℝ}
    (ha : 0 < a) (hV : ContDiffOn ℝ 1 V (Icc 0 ρ₀))
    (hV_nonneg : ∀ r ∈ Icc 0 ρ₀, 0 ≤ V r)
    (hderiv : ∀ r ∈ Ioc 0 ρ₀, a / r ^ 2 * V r ≤ derivWithin V (Icc 0 ρ₀) r)
    (hρ : ρ ∈ Ioc 0 ρ₀) :
    V ρ ≤ V ρ₀ * Real.exp (a * (1 / ρ₀ - 1 / ρ)) := by
  have hρ₀_pos : 0 < ρ₀ := hρ.1.trans_le hρ.2
  rcases (hV_nonneg ρ ⟨hρ.1.le, hρ.2⟩).eq_or_lt with hVρ0 | hVρ_pos
  · rw [← hVρ0]
    exact mul_nonneg (hV_nonneg ρ₀ ⟨hρ₀_pos.le, le_rfl⟩) (Real.exp_nonneg _)
  · have hV_cont : ContinuousOn V (Icc ρ ρ₀) :=
      hV.continuousOn.mono (Icc_subset_Icc_left hρ.1.le)
    have hV_mono : MonotoneOn V (Icc ρ ρ₀) :=
      monotoneOn_Icc_of_hasDerivAt_nonneg hV_cont
        (fun r hr ↦ hasDerivAt_derivWithin_Icc_of_mem_Ioo hV ⟨hρ.1.trans hr.1, hr.2⟩)
        (fun r hr ↦ by
          have hr_pos : 0 < r := hρ.1.trans hr.1
          have hVr : 0 ≤ V r := hV_nonneg r ⟨hr_pos.le, hr.2.le⟩
          exact (mul_nonneg (div_nonneg ha.le (sq_nonneg r)) hVr).trans
            (hderiv r ⟨hr_pos, hr.2.le⟩))
    have hVr_pos : ∀ r ∈ Icc ρ ρ₀, 0 < V r := fun r hr ↦
      hVρ_pos.trans_le (hV_mono ⟨le_rfl, hρ.2⟩ hr hr.1)
    let g : ℝ → ℝ := fun r ↦ Real.log (V r) + a * r⁻¹
    have hg_cont : ContinuousOn g (Icc ρ ρ₀) :=
      (hV_cont.log fun r hr ↦ (hVr_pos r hr).ne').add
        (continuousOn_const.mul (continuousOn_id.inv₀ fun r hr ↦ (hρ.1.trans_le hr.1).ne'))
    have hg_mono : MonotoneOn g (Icc ρ ρ₀) :=
      monotoneOn_Icc_of_hasDerivAt_nonneg hg_cont
        (fun r hr ↦
          ((hasDerivAt_derivWithin_Icc_of_mem_Ioo hV ⟨hρ.1.trans hr.1, hr.2⟩).log
            (hVr_pos r ⟨hr.1.le, hr.2.le⟩).ne').add
            (((hasDerivAt_id' r).inv (hρ.1.trans hr.1).ne').const_mul a))
        (fun r hr ↦ by
          have hr_pos : 0 < r := hρ.1.trans hr.1
          have hVr : 0 < V r := hVr_pos r ⟨hr.1.le, hr.2.le⟩
          have hd := hderiv r ⟨hr_pos, hr.2.le⟩
          have hdiv : a / r ^ 2 ≤ derivWithin V (Icc 0 ρ₀) r / V r :=
            (le_div_iff₀ hVr).mpr hd
          rw [show a * (-1 / r ^ 2) = -(a / r ^ 2) by ring]
          linarith)
    have hgle := hg_mono ⟨le_rfl, hρ.2⟩ ⟨hρ.2, le_rfl⟩ hρ.2
    have hVρ₀_pos : 0 < V ρ₀ := hVr_pos ρ₀ ⟨hρ.2, le_rfl⟩
    have hlog_le : Real.log (V ρ) ≤ Real.log (V ρ₀) + a * (1 / ρ₀ - 1 / ρ) := by
      dsimp only [g] at hgle
      simp only [one_div]
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log hVρ_pos, Real.exp_add, Real.exp_log hVρ₀_pos] at hexp

/-- **Trajectory power-law comparison on `[0, T)`**: if `ρ 0 = ρ₀`, `ρ t > 0`, and
$V'(t) \le (a \rho'(t) / \rho(t)) V(t)$ on `Set.Ico 0 T`, then
$V(t) \le V(0) (\rho(t) / \rho_0)^a$ for all `t ∈ Set.Ico 0 T`. -/
theorem traj_le_rpow_of_deriv_le {V V' ρ ρ' : ℝ → ℝ} {a ρ₀ T : ℝ}
    (hρ₀ : ρ 0 = ρ₀) (hρ_pos : ∀ t ∈ Ico 0 T, 0 < ρ t)
    (hVd : ∀ t ∈ Ico 0 T, HasDerivWithinAt V (V' t) (Ico 0 T) t)
    (hρd : ∀ t ∈ Ico 0 T, HasDerivWithinAt ρ (ρ' t) (Ico 0 T) t)
    (hle : ∀ t ∈ Ico 0 T, V' t ≤ (a * ρ' t / ρ t) * V t) :
    ∀ t ∈ Ico 0 T, V t ≤ V 0 * (ρ t / ρ₀) ^ a := by
  intro t ht
  have hT : 0 < T := ht.1.trans_lt ht.2
  have hρ₀_pos : 0 < ρ₀ := hρ₀ ▸ hρ_pos 0 ⟨le_rfl, hT⟩
  let g : ℝ → ℝ := fun s ↦ V s * (ρ s / ρ₀) ^ (-a)
  have hgd : ∀ s ∈ Ico 0 T, HasDerivWithinAt g
      ((V' s - (a * ρ' s / ρ s) * V s) * (ρ s / ρ₀) ^ (-a)) (Ico 0 T) s := by
    intro s hs
    have hq_pos : 0 < ρ s / ρ₀ := div_pos (hρ_pos s hs) hρ₀_pos
    have hpow : HasDerivWithinAt (fun u ↦ (ρ u / ρ₀) ^ (-a))
        (-(a * ρ' s / ρ s) * (ρ s / ρ₀) ^ (-a)) (Ico 0 T) s := by
      refine (((hρd s hs).div_const ρ₀).rpow_const (Or.inl hq_pos.ne')).congr_deriv ?_
      have hsub : (ρ s / ρ₀) ^ (-a - 1) = (ρ s / ρ₀) ^ (-a) / (ρ s / ρ₀) := by
        rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_neg_one, ← div_eq_mul_inv]
      rw [hsub]
      field_simp [hρ₀_pos.ne', (hρ_pos s hs).ne']
    exact ((hVd s hs).mul hpow).congr_deriv (by ring)
  have hanti := antitoneOn_Ico_of_hasDerivWithinAt_nonpos hgd fun s hs ↦
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle s hs))
      (Real.rpow_nonneg (div_nonneg (hρ_pos s hs).le hρ₀_pos.le) (-a))
  have hgt : g t ≤ g 0 := hanti ⟨le_rfl, hT⟩ ht ht.1
  have hqt_pos : 0 < ρ t / ρ₀ := div_pos (hρ_pos t ht) hρ₀_pos
  have hmul := mul_le_mul_of_nonneg_right hgt (Real.rpow_nonneg hqt_pos.le a)
  dsimp only [g] at hmul
  rw [hρ₀, div_self hρ₀_pos.ne', Real.one_rpow, mul_one, mul_assoc,
    ← Real.rpow_add hqt_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
  exact hmul

private lemma hasDerivWithinAt_mul_exp_div {V V' ρ ρ' : ℝ → ℝ} {a T s : ℝ}
    (hρ_ne : ρ s ≠ 0)
    (hVd : HasDerivWithinAt V (V' s) (Ico 0 T) s)
    (hρd : HasDerivWithinAt ρ (ρ' s) (Ico 0 T) s) :
    HasDerivWithinAt (fun u ↦ V u * Real.exp (a / ρ u))
      ((V' s - (a * ρ' s / ρ s ^ 2) * V s) * Real.exp (a / ρ s)) (Ico 0 T) s := by
  have hdiv : HasDerivWithinAt (fun u ↦ a / ρ u) (-(a * ρ' s / ρ s ^ 2)) (Ico 0 T) s :=
    (((hρd.inv hρ_ne).const_mul a).congr (fun u _ ↦ div_eq_mul_inv a (ρ u))
      (div_eq_mul_inv a (ρ s))).congr_deriv (by ring)
  exact (hVd.mul hdiv.exp).congr_deriv (by ring)

/-- **Trajectory exponential-inverse upper bound on `[0, T)`**: if `ρ 0 = ρ₀`, `ρ t > 0`, and
$V'(t) \le (a \rho'(t) / \rho(t)^2) V(t)$ on `Set.Ico 0 T`, then
$V(t) \le V(0) \exp(a (1 / \rho_0 - 1 / \rho(t)))$ for all `t ∈ Set.Ico 0 T`. -/
theorem traj_le_exp_inv_of_deriv_le {V V' ρ ρ' : ℝ → ℝ} {a ρ₀ T : ℝ}
    (hρ₀ : ρ 0 = ρ₀) (hρ_pos : ∀ t ∈ Ico 0 T, 0 < ρ t)
    (hVd : ∀ t ∈ Ico 0 T, HasDerivWithinAt V (V' t) (Ico 0 T) t)
    (hρd : ∀ t ∈ Ico 0 T, HasDerivWithinAt ρ (ρ' t) (Ico 0 T) t)
    (hle : ∀ t ∈ Ico 0 T, V' t ≤ (a * ρ' t / ρ t ^ 2) * V t) :
    ∀ t ∈ Ico 0 T, V t ≤ V 0 * Real.exp (a * (1 / ρ₀ - 1 / ρ t)) := by
  intro t ht
  have hT : 0 < T := ht.1.trans_lt ht.2
  let g : ℝ → ℝ := fun s ↦ V s * Real.exp (a / ρ s)
  have hanti := antitoneOn_Ico_of_hasDerivWithinAt_nonpos
    (fun s hs ↦ hasDerivWithinAt_mul_exp_div (hρ_pos s hs).ne' (hVd s hs) (hρd s hs))
    (fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle s hs)) (Real.exp_nonneg _))
  have hgt : g t ≤ g 0 := hanti ⟨le_rfl, hT⟩ ht ht.1
  have hmul := mul_le_mul_of_nonneg_right hgt (Real.exp_nonneg (-(a / ρ t)))
  dsimp only [g] at hmul
  rw [hρ₀, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
    mul_assoc, ← Real.exp_add] at hmul
  exact hmul.trans_eq (by congr 2; ring)

/-- **Trajectory exponential-inverse lower bound on `[0, T)`**: if `ρ 0 = ρ₀`, `ρ t > 0`, and
$(a \rho'(t) / \rho(t)^2) V(t) \le V'(t)$ on `Set.Ico 0 T`, then
$V(0) \exp(a (1 / \rho_0 - 1 / \rho(t))) \le V(t)$ for all `t ∈ Set.Ico 0 T`. -/
theorem traj_ge_exp_inv_of_deriv_ge {V V' ρ ρ' : ℝ → ℝ} {a ρ₀ T : ℝ}
    (hρ₀ : ρ 0 = ρ₀) (hρ_pos : ∀ t ∈ Ico 0 T, 0 < ρ t)
    (hVd : ∀ t ∈ Ico 0 T, HasDerivWithinAt V (V' t) (Ico 0 T) t)
    (hρd : ∀ t ∈ Ico 0 T, HasDerivWithinAt ρ (ρ' t) (Ico 0 T) t)
    (hge : ∀ t ∈ Ico 0 T, (a * ρ' t / ρ t ^ 2) * V t ≤ V' t) :
    ∀ t ∈ Ico 0 T, V 0 * Real.exp (a * (1 / ρ₀ - 1 / ρ t)) ≤ V t := by
  intro t ht
  have hneg := traj_le_exp_inv_of_deriv_le (V := fun s ↦ -V s) (V' := fun s ↦ -V' s)
    hρ₀ hρ_pos (fun s hs ↦ (hVd s hs).neg) hρd
    (fun s hs ↦ by rw [mul_neg]; exact neg_le_neg (hge s hs)) t ht
  exact neg_le_neg_iff.mp (hneg.trans_eq (neg_mul _ _))

/-- **Trajectory exponential-inverse exact identity on `[0, T)`**: if `0 < T`, `ρ 0 = ρ₀`,
`ρ t > 0`, and $V'(t) = (a \rho'(t) / \rho(t)^2) V(t)$ on `Set.Ico 0 T`, then
$V(t) = V(0) \exp(a (1 / \rho_0 - 1 / \rho(t)))$ for all `t ∈ Set.Ico 0 T`. -/
theorem traj_eq_exp_inv_of_deriv_eq {V V' ρ ρ' : ℝ → ℝ} {a ρ₀ T : ℝ}
    (hT : 0 < T) (hρ₀ : ρ 0 = ρ₀) (hρ_pos : ∀ t ∈ Ico 0 T, 0 < ρ t)
    (hVd : ∀ t ∈ Ico 0 T, HasDerivWithinAt V (V' t) (Ico 0 T) t)
    (hρd : ∀ t ∈ Ico 0 T, HasDerivWithinAt ρ (ρ' t) (Ico 0 T) t)
    (heq : ∀ t ∈ Ico 0 T, V' t = (a * ρ' t / ρ t ^ 2) * V t) :
    ∀ t ∈ Ico 0 T, V t = V 0 * Real.exp (a * (1 / ρ₀ - 1 / ρ t)) := by
  have h0_mem : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  let g : ℝ → ℝ := fun s ↦ V s * Real.exp (a / ρ s)
  have hgd0 : ∀ s ∈ Ico 0 T, HasDerivWithinAt g 0 (Ico 0 T) s := fun s hs ↦
    (hasDerivWithinAt_mul_exp_div (hρ_pos s hs).ne' (hVd s hs) (hρd s hs)).congr_deriv
      (by rw [heq s hs, sub_self, zero_mul])
  have hanti : AntitoneOn g (Ico 0 T) :=
    antitoneOn_Ico_of_hasDerivWithinAt_nonpos hgd0 fun _ _ ↦ le_rfl
  have hanti_neg : AntitoneOn (fun s ↦ -g s) (Ico 0 T) :=
    antitoneOn_Ico_of_hasDerivWithinAt_nonpos
      (fun s hs ↦ (hgd0 s hs).neg.congr_deriv neg_zero) fun _ _ ↦ le_rfl
  intro t ht
  have h1 : g t ≤ g 0 := hanti h0_mem ht ht.1
  have h2 : -g t ≤ -g 0 := hanti_neg h0_mem ht ht.1
  have hgeq : g t = g 0 := le_antisymm h1 (neg_le_neg_iff.mp h2)
  have hmul := congrArg (fun x ↦ x * Real.exp (-(a / ρ t))) hgeq
  dsimp only [g] at hmul
  rw [hρ₀, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
    mul_assoc, ← Real.exp_add] at hmul
  exact hmul.trans (by congr 2; ring)

end LyapunovComparison

/-! ## 3. Finite-Time Linear Distance Bounds -/

section DistanceBounds

/-- Deadbeat parking horizon bound $t_1 = (\rho_0 / v) \sqrt{1 + \alpha(1)}$ associated with a
comparison function `α` and constant speed `v`. -/
noncomputable def lemma2Horizon (ρ₀ v : ℝ) (α : ℝ → ℝ) : ℝ :=
  (ρ₀ / v) * Real.sqrt (1 + α 1)

/-- Defining equality for `Papers.arxiv_2509_25571.lemma2Horizon`. -/
theorem lemma2Horizon_def (ρ₀ v : ℝ) (α : ℝ → ℝ) :
    lemma2Horizon ρ₀ v α = (ρ₀ / v) * Real.sqrt (1 + α 1) := rfl

@[simp, grind =]
theorem lemma2Horizon_zero_left (v : ℝ) (α : ℝ → ℝ) : lemma2Horizon 0 v α = 0 := by
  simp [lemma2Horizon_def]

/-- Positivity of `Papers.arxiv_2509_25571.lemma2Horizon` when `0 < ρ₀`, `0 < v`, and `0 ≤ α 1`.
-/
theorem lemma2Horizon_pos_of_nonneg {ρ₀ v : ℝ} {α : ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hv : 0 < v) (hα : 0 ≤ α 1) :
    0 < lemma2Horizon ρ₀ v α := by
  rw [lemma2Horizon_def]
  exact mul_pos (div_pos hρ₀ hv) (Real.sqrt_pos.mpr (by linarith))

/-- Positivity of `Papers.arxiv_2509_25571.lemma2Horizon` for `0 < ρ₀`, `0 < v`, and `ODE.IsClassK
α`. -/
theorem lemma2Horizon_pos {ρ₀ v : ℝ} {α : ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hv : 0 < v) (hα : IsClassK α) :
    0 < lemma2Horizon ρ₀ v α :=
  lemma2Horizon_pos_of_nonneg hρ₀ hv (hα.nonneg zero_le_one)

/-- **Constant tangent-square linear distance bound**: if $\dot{\rho} = -v \cos\gamma$ with `0 < v`,
`0 < ρ₀`, `0 ≤ K`, `ρ 0 = ρ₀`, `0 < cos (γ t)`, and `tan (γ t) ^ 2 ≤ K` on `[0, T)`, then
$\rho(t) \le \rho_0 (1 - t / ((\rho_0 / v) \sqrt{1 + K}))$ for all `t ∈ Set.Ico 0 T`. -/
theorem rho_le_linear_of_tan_sq_le {ρ γ : ℝ → ℝ} {v ρ₀ K T : ℝ}
    (hv : 0 < v) (hρ₀_pos : 0 < ρ₀) (hK : 0 ≤ K) (hρ₀ : ρ 0 = ρ₀)
    (hρd : ∀ t ∈ Ico 0 T, HasDerivWithinAt ρ (-v * Real.cos (γ t)) (Ico 0 T) t)
    (hcos : ∀ t ∈ Ico 0 T, 0 < Real.cos (γ t))
    (htan : ∀ t ∈ Ico 0 T, Real.tan (γ t) ^ 2 ≤ K) :
    ∀ t ∈ Ico 0 T, ρ t ≤ ρ₀ * (1 - t / ((ρ₀ / v) * Real.sqrt (1 + K))) := by
  intro t ht
  have hT : 0 < T := ht.1.trans_lt ht.2
  have hsqrt_pos : 0 < Real.sqrt (1 + K) := Real.sqrt_pos.mpr (by linarith)
  let c : ℝ := v / Real.sqrt (1 + K)
  let g : ℝ → ℝ := fun s ↦ ρ s + c * s
  have hgd : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt g (-v * Real.cos (γ s) + c) (Ico 0 T) s := fun s hs ↦
    (hρd s hs).add (((hasDerivAt_id s).const_mul c).congr_deriv (mul_one c) |>.hasDerivWithinAt)
  have hgle : ∀ s ∈ Ico 0 T, -v * Real.cos (γ s) + c ≤ 0 := by
    intro s hs
    have hc_pos : 0 < Real.cos (γ s) := hcos s hs
    have hsec : 1 + Real.tan (γ s) ^ 2 = 1 / Real.cos (γ s) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hc_pos.ne']
      linarith [Real.sin_sq_add_cos_sq (γ s)]
    have hinv_le : 1 ≤ (1 + K) * Real.cos (γ s) ^ 2 := by
      have h1 : 1 / Real.cos (γ s) ^ 2 ≤ 1 + K := hsec ▸ add_le_add_right (htan s hs) 1
      rwa [div_le_iff₀ (sq_pos_of_pos hc_pos)] at h1
    have hsq : 1 ^ 2 ≤ (Real.sqrt (1 + K) * Real.cos (γ s)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), one_pow]
      exact hinv_le
    have hprod_ge : 1 ≤ Real.sqrt (1 + K) * Real.cos (γ s) := by
      have habs := (sq_le_sq.mp hsq)
      rwa [abs_one, abs_of_pos (mul_pos hsqrt_pos hc_pos)] at habs
    have hcos_ge : 1 / Real.sqrt (1 + K) ≤ Real.cos (γ s) := by
      rwa [div_le_iff₀ hsqrt_pos, mul_comm]
    have hvcos := mul_le_mul_of_nonpos_left hcos_ge (neg_nonpos.mpr hv.le)
    have hvcos' : -v * Real.cos (γ s) ≤ -c :=
      hvcos.trans_eq (by dsimp only [c]; ring)
    linarith
  have hanti := antitoneOn_Ico_of_hasDerivWithinAt_nonpos hgd hgle
  have hgt : g t ≤ g 0 := hanti ⟨le_rfl, hT⟩ ht ht.1
  dsimp only [g, c] at hgt
  rw [hρ₀, mul_zero, add_zero] at hgt
  have hrhs : ρ₀ - v / Real.sqrt (1 + K) * t =
      ρ₀ * (1 - t / ((ρ₀ / v) * Real.sqrt (1 + K))) := by
    field_simp [hρ₀_pos.ne', hv.ne', hsqrt_pos.ne']
  linarith

/-- **Class-$\mathcal{K}$ finite-time linear distance bound**: if $\dot{\rho} = -v \cos\gamma$ with
`0 < v`, `0 < ρ₀`, `ODE.IsClassK α`, `ρ 0 = ρ₀`, `0 ≤ ρ t`, `0 < cos (γ t)`, and
$\tan^2\gamma(t) \le \alpha(\rho(t) / \rho_0)$ on `[0, T)`, then
$\rho(t) \le \rho_0 (1 - t / t_1)$ for all `t ∈ Set.Ico 0 T`, where
`t₁ = Papers.arxiv_2509_25571.lemma2Horizon ρ₀ v α`. -/
theorem rho_le_linear_of_isClassK {ρ γ α : ℝ → ℝ} {v ρ₀ T : ℝ}
    (hv : 0 < v) (hρ₀_pos : 0 < ρ₀) (hα : IsClassK α) (hρ₀ : ρ 0 = ρ₀)
    (hρ_nonneg : ∀ t ∈ Ico 0 T, 0 ≤ ρ t)
    (hρd : ∀ t ∈ Ico 0 T, HasDerivWithinAt ρ (-v * Real.cos (γ t)) (Ico 0 T) t)
    (hcos : ∀ t ∈ Ico 0 T, 0 < Real.cos (γ t))
    (htan : ∀ t ∈ Ico 0 T, Real.tan (γ t) ^ 2 ≤ α (ρ t / ρ₀)) :
    ∀ t ∈ Ico 0 T, ρ t ≤ ρ₀ * (1 - t / lemma2Horizon ρ₀ v α) := by
  have hρ_anti : AntitoneOn ρ (Ico 0 T) :=
    antitoneOn_Ico_of_hasDerivWithinAt_nonpos hρd fun s hs ↦
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.le) (hcos s hs).le
  have htan_const : ∀ s ∈ Ico 0 T, Real.tan (γ s) ^ 2 ≤ α 1 := by
    intro s hs
    have hρ_le : ρ s ≤ ρ₀ := hρ₀ ▸ hρ_anti ⟨le_rfl, hs.1.trans_lt hs.2⟩ hs hs.1
    have hdiv_le : ρ s / ρ₀ ≤ 1 := (div_le_one hρ₀_pos).mpr hρ_le
    exact (htan s hs).trans
      (hα.monotoneOn (div_nonneg (hρ_nonneg s hs) hρ₀_pos.le) zero_le_one hdiv_le)
  simpa only [lemma2Horizon_def] using
    rho_le_linear_of_tan_sq_le hv hρ₀_pos (hα.nonneg zero_le_one) hρ₀ hρd hcos htan_const

/-- **Linear radial distance lower bound**: if `0 ≤ v`, `ρ 0 = ρ₀`, and
$\dot{\rho} = -v \cos\gamma$ on `[0, T)`, then $\rho_0 - v t \le \rho(t)$ for all
`t ∈ Set.Ico 0 T`. -/
theorem rho_ge_sub_mul {ρ γ : ℝ → ℝ} {v ρ₀ T : ℝ}
    (hv : 0 ≤ v) (hρ₀ : ρ 0 = ρ₀)
    (hρd : ∀ t ∈ Ico 0 T, HasDerivWithinAt ρ (-v * Real.cos (γ t)) (Ico 0 T) t) :
    ∀ t ∈ Ico 0 T, ρ₀ - v * t ≤ ρ t := by
  intro t ht
  have hT : 0 < T := ht.1.trans_lt ht.2
  let g : ℝ → ℝ := fun s ↦ ρ₀ - v * s - ρ s
  have hgd : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt g (-v - (-v * Real.cos (γ s))) (Ico 0 T) s := fun s hs ↦ by
    have hlin : HasDerivWithinAt (fun u ↦ ρ₀ - v * u) (-v) (Ico 0 T) s :=
      (((hasDerivAt_id s).const_mul v).const_sub ρ₀).congr_deriv (by ring) |>.hasDerivWithinAt
    exact hlin.sub (hρd s hs)
  have hanti := antitoneOn_Ico_of_hasDerivWithinAt_nonpos hgd fun s _ ↦ by
    nlinarith [Real.cos_le_one (γ s)]
  have hgt : g t ≤ g 0 := hanti ⟨le_rfl, hT⟩ ht ht.1
  dsimp only [g] at hgt
  linarith

end DistanceBounds

/-! ## 4. Backstepping Matrix and Condition-Number Factor -/

section BacksteppingAlgebra

/-- Condition-number square-root factor $M(s) = 1 + s^2 / 2 + s \sqrt{1 + s^2 / 4}$ of the
$2 \times 2$ backstepping Lyapunov matrix. -/
noncomputable def backstepBoundM (s : ℝ) : ℝ :=
  1 + s ^ 2 / 2 + s * Real.sqrt (1 + s ^ 2 / 4)

/-- Defining equality for `Papers.arxiv_2509_25571.backstepBoundM`. -/
theorem backstepBoundM_def (s : ℝ) :
    backstepBoundM s = 1 + s ^ 2 / 2 + s * Real.sqrt (1 + s ^ 2 / 4) := rfl

@[simp, grind =]
theorem backstepBoundM_zero : backstepBoundM 0 = 1 := by
  simp [backstepBoundM_def]

/-- Symmetric $2 \times 2$ backstepping matrix
$P(s) = \begin{bmatrix} 1 + s^2 & s \\ s & 1 \end{bmatrix}$. -/
def backstepMatrixP (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 + s ^ 2, s], ![s, 1]]

/-- Defining equality for `Papers.arxiv_2509_25571.backstepMatrixP`. -/
theorem backstepMatrixP_def (s : ℝ) :
    backstepMatrixP s = Matrix.of ![![1 + s ^ 2, s], ![s, 1]] := rfl

@[simp, grind =]
theorem backstepMatrixP_zero_zero (s : ℝ) : backstepMatrixP s 0 0 = 1 + s ^ 2 := rfl

@[simp, grind =]
theorem backstepMatrixP_zero_one (s : ℝ) : backstepMatrixP s 0 1 = s := rfl

@[simp, grind =]
theorem backstepMatrixP_one_zero (s : ℝ) : backstepMatrixP s 1 0 = s := rfl

@[simp, grind =]
theorem backstepMatrixP_one_one (s : ℝ) : backstepMatrixP s 1 1 = 1 := rfl

/-- The determinant of `Papers.arxiv_2509_25571.backstepMatrixP s` is `1`. -/
@[simp, grind =]
theorem det_backstepMatrixP (s : ℝ) : (backstepMatrixP s).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [backstepMatrixP_zero_zero, backstepMatrixP_one_one,
    backstepMatrixP_zero_one, backstepMatrixP_one_zero]
  ring

/-- Quadratic form identity $[x, y]\, P(s)\, [x, y]^\top = x^2 + (y + s x)^2$. -/
theorem dotProduct_backstepMatrixP_mulVec (s x y : ℝ) :
    dotProduct ![x, y] ((backstepMatrixP s).mulVec ![x, y]) = x ^ 2 + (y + s * x) ^ 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- For `0 ≤ s`, `1 ≤ backstepBoundM s`. -/
theorem one_le_backstepBoundM {s : ℝ} (hs : 0 ≤ s) : 1 ≤ backstepBoundM s := by
  rw [backstepBoundM_def]
  have h1 : 0 ≤ s ^ 2 / 2 := by positivity
  have h2 : 0 ≤ s * Real.sqrt (1 + s ^ 2 / 4) := by positivity
  linarith

/-- For `0 ≤ s`, `0 < backstepBoundM s`. -/
theorem backstepBoundM_pos {s : ℝ} (hs : 0 ≤ s) : 0 < backstepBoundM s :=
  zero_lt_one.trans_le (one_le_backstepBoundM hs)

/-- Conjugate eigenvalue product identity
$M(s) \cdot (1 + s^2 / 2 - s \sqrt{1 + s^2 / 4}) = 1$. -/
theorem backstepBoundM_mul_conj (s : ℝ) :
    backstepBoundM s * (1 + s ^ 2 / 2 - s * Real.sqrt (1 + s ^ 2 / 4)) = 1 := by
  rw [backstepBoundM_def]
  have hsq : Real.sqrt (1 + s ^ 2 / 4) ^ 2 = 1 + s ^ 2 / 4 :=
    Real.sq_sqrt (by positivity)
  nlinarith

/-- Upper eigenvalue bound for the backstepping quadratic form:
$x^2 + (y + s x)^2 \le M(s) (x^2 + y^2)$ for `0 ≤ s`. -/
theorem sq_add_sq_backstep_le {s : ℝ} (hs : 0 ≤ s) (x y : ℝ) :
    x ^ 2 + (y + s * x) ^ 2 ≤ backstepBoundM s * (x ^ 2 + y ^ 2) := by
  rw [backstepBoundM_def]
  let r : ℝ := Real.sqrt (1 + s ^ 2 / 4)
  have hr_sq : r ^ 2 = 1 + s ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have hr_pos : 0 < r + s / 2 := by
    have hr1 : 0 < r := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hcert : (r + s / 2) *
      ((1 + s ^ 2 / 2 + s * r) * (x ^ 2 + y ^ 2) - (x ^ 2 + (y + s * x) ^ 2)) =
      s * (x - (r + s / 2) * y) ^ 2 := by
    calc (r + s / 2) *
          ((1 + s ^ 2 / 2 + s * r) * (x ^ 2 + y ^ 2) - (x ^ 2 + (y + s * x) ^ 2))
      _ = s * (x - (r + s / 2) * y) ^ 2 + s * (r ^ 2 - (1 + s ^ 2 / 4)) * x ^ 2 := by ring
      _ = s * (x - (r + s / 2) * y) ^ 2 := by rw [hr_sq]; ring
  have hnonneg : 0 ≤ (r + s / 2) *
      ((1 + s ^ 2 / 2 + s * r) * (x ^ 2 + y ^ 2) - (x ^ 2 + (y + s * x) ^ 2)) := by
    rw [hcert]; positivity
  have hsub := nonneg_of_mul_nonneg_right hnonneg hr_pos
  linarith

/-- Inverse lower eigenvalue bound for the backstepping quadratic form:
$x^2 + y^2 \le M(s) (x^2 + (y + s x)^2)$ for `0 ≤ s`. -/
theorem sq_add_sq_le_backstep {s : ℝ} (hs : 0 ≤ s) (x y : ℝ) :
    x ^ 2 + y ^ 2 ≤ backstepBoundM s * (x ^ 2 + (y + s * x) ^ 2) := by
  have h := sq_add_sq_backstep_le hs (-x) (y + s * x)
  linarith [show (-x) ^ 2 + (y + s * x + s * (-x)) ^ 2 = x ^ 2 + y ^ 2 by ring,
    show (-x) ^ 2 + (y + s * x) ^ 2 = x ^ 2 + (y + s * x) ^ 2 by ring]

/-- Two-sided condition-number transfer: if
$x_1^2 + (y_1 + s x_1)^2 \le C (x_0^2 + (y_0 + s x_0)^2)$ with `0 ≤ s` and `0 ≤ C`, then
$x_1^2 + y_1^2 \le C\, M(s)^2 (x_0^2 + y_0^2)$. -/
theorem sq_add_sq_le_backstepBoundM_sq_mul {s C x₁ y₁ x₀ y₀ : ℝ}
    (hs : 0 ≤ s) (hC : 0 ≤ C)
    (h : x₁ ^ 2 + (y₁ + s * x₁) ^ 2 ≤ C * (x₀ ^ 2 + (y₀ + s * x₀) ^ 2)) :
    x₁ ^ 2 + y₁ ^ 2 ≤ C * backstepBoundM s ^ 2 * (x₀ ^ 2 + y₀ ^ 2) := by
  have hM : 0 ≤ backstepBoundM s := (backstepBoundM_pos hs).le
  calc
    x₁ ^ 2 + y₁ ^ 2
      ≤ backstepBoundM s * (x₁ ^ 2 + (y₁ + s * x₁) ^ 2) := sq_add_sq_le_backstep hs x₁ y₁
    _ ≤ backstepBoundM s * (C * (x₀ ^ 2 + (y₀ + s * x₀) ^ 2)) :=
        mul_le_mul_of_nonneg_left h hM
    _ ≤ backstepBoundM s * (C * (backstepBoundM s * (x₀ ^ 2 + y₀ ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sq_add_sq_backstep_le hs x₀ y₀) hC) hM
    _ = C * backstepBoundM s ^ 2 * (x₀ ^ 2 + y₀ ^ 2) := by ring

end BacksteppingAlgebra

/-! ## 5. Bootstrap Angle Invariance and Exponential-Polynomial Bounds -/

section BootstrapAndExpBounds

private lemma abs_le_arctan_sqrt_of_tan_sq_le {θ K : ℝ}
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hK : 0 ≤ K) (htan : Real.tan θ ^ 2 ≤ K) :
    |θ| ≤ Real.arctan (Real.sqrt K) := by
  have hsq : Real.tan θ ^ 2 ≤ Real.sqrt K ^ 2 := htan.trans_eq (Real.sq_sqrt hK).symm
  have habs_tan : |Real.tan θ| ≤ Real.sqrt K := by
    simpa only [abs_of_nonneg (Real.sqrt_nonneg K)] using sq_le_sq.mp hsq
  obtain ⟨hlow, hhigh⟩ := abs_le.mp habs_tan
  have h1 : -Real.arctan (Real.sqrt K) ≤ θ := by
    calc
      -Real.arctan (Real.sqrt K) = Real.arctan (-Real.sqrt K) := (Real.arctan_neg _).symm
      _ ≤ Real.arctan (Real.tan θ) := Real.arctan_mono hlow
      _ = θ := Real.arctan_tan hθ.1 hθ.2
  have h2 : θ ≤ Real.arctan (Real.sqrt K) := by
    calc
      θ = Real.arctan (Real.tan θ) := (Real.arctan_tan hθ.1 hθ.2).symm
      _ ≤ Real.arctan (Real.sqrt K) := Real.arctan_mono hhigh
  exact abs_le.mpr ⟨h1, h2⟩

/-- **Two-angle connected-interval bootstrap on `[0, T)`**: if continuous curves `δ, γ` start in
`(-π, π)` and `(-π / 2, π / 2)` respectively and satisfy the a priori bounds
$\tan^2(\delta(s)/2) \le K_1$ and $\tan^2\gamma(s) \le K_2$ on every initial subinterval `[0, t')`
on which `(δ, γ)` stays in `(-π, π) × (-π / 2, π / 2)`, then both angles remain strictly inside
their open intervals across `[0, T)` with $|\delta(t)| \le 2 \arctan\sqrt{K_1}$,
$|\gamma(t)| \le \arctan\sqrt{K_2}$, and $\cos\gamma(t) > 0$. -/
theorem abs_delta_gamma_le_arctan_of_bootstrap {δ γ : ℝ → ℝ} {T K₁ K₂ : ℝ}
    (hcontδ : ContinuousOn δ (Ico 0 T)) (hcontγ : ContinuousOn γ (Ico 0 T))
    (hδ0 : δ 0 ∈ Ioo (-Real.pi) Real.pi) (hγ0 : γ 0 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hboot : ∀ t' ∈ Ioc 0 T,
      (∀ s ∈ Ico 0 t', δ s ∈ Ioo (-Real.pi) Real.pi ∧ γ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) →
      ∀ s ∈ Ico 0 t', Real.tan (δ s / 2) ^ 2 ≤ K₁ ∧ Real.tan (γ s) ^ 2 ≤ K₂) :
    ∀ t ∈ Ico 0 T, |δ t| ≤ 2 * Real.arctan (Real.sqrt K₁) ∧ δ t ∈ Ioo (-Real.pi) Real.pi ∧
      |γ t| ≤ Real.arctan (Real.sqrt K₂) ∧ γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      0 < Real.cos (γ t) := by
  let φ : ℝ → ℝ := fun s ↦ max (|δ s| / 2) |γ s|
  have hφ_cont : ContinuousOn φ (Ico 0 T) :=
    (continuous_max.comp_continuousOn ((hcontδ.norm.div_const 2).prodMk hcontγ.norm)).congr
      fun _ _ ↦ rfl
  have hφ_iff : ∀ s, φ s < Real.pi / 2 ↔
      δ s ∈ Ioo (-Real.pi) Real.pi ∧ γ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro s
    simp only [φ, max_lt_iff, div_lt_iff₀ (two_pos : (0 : ℝ) < 2), abs_lt]
    constructor
    · rintro ⟨⟨hd1, hd2⟩, hg⟩; exact ⟨⟨by linarith, by linarith⟩, hg⟩
    · rintro ⟨⟨hd1, hd2⟩, hg⟩; exact ⟨⟨by linarith, by linarith⟩, hg⟩
  have hstay : ∀ u ∈ Ico 0 T, ∀ s ∈ Icc 0 u, φ s < Real.pi / 2 := by
    intro u hu
    by_contra hnot
    push Not at hnot
    obtain ⟨u₁, hu₁, hu₁_ge⟩ := hnot
    have hsub : Icc 0 u ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hu.2⟩
    let S : Set ℝ := {s ∈ Icc 0 u | Real.pi / 2 ≤ φ s}
    have hS_closed : IsClosed S :=
      (hφ_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tstar : ℝ := sInf S
    have htstar_mem : tstar ∈ S :=
      hS_closed.csInf_mem ⟨u₁, hu₁, hu₁_ge⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have hφ0 : φ 0 < Real.pi / 2 := (hφ_iff 0).mpr ⟨hδ0, hγ0⟩
    have htstar_pos : 0 < tstar :=
      lt_of_le_of_ne htstar_mem.1.1 fun h0 ↦ not_lt_of_ge (h0 ▸ htstar_mem.2) hφ0
    have hbefore : ∀ s ∈ Ico 0 tstar, φ s < Real.pi / 2 := fun s hs ↦
      by_contra fun hge ↦ not_le_of_gt hs.2
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, not_lt.mp hge⟩)
    have htan_before := hboot tstar ⟨htstar_pos, htstar_mem.1.2.trans hu.2.le⟩
      fun s hs ↦ (hφ_iff s).mp (hbefore s hs)
    let B : ℝ := max (Real.arctan (Real.sqrt K₁)) (Real.arctan (Real.sqrt K₂))
    have hB_lt : B < Real.pi / 2 :=
      max_lt (Real.arctan_lt_pi_div_two _) (Real.arctan_lt_pi_div_two _)
    have hφ_le_B : ∀ s ∈ Ico 0 tstar, φ s ≤ B := by
      intro s hs
      obtain ⟨hδs, hγs⟩ := (hφ_iff s).mp (hbefore s hs)
      obtain ⟨htδ, htγ⟩ := htan_before s hs
      have hδ_half : δ s / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hδs.1], by linarith [hδs.2]⟩
      have hb1 := abs_le_arctan_sqrt_of_tan_sq_le hδ_half hK₁ htδ
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hb1
      have hb2 := abs_le_arctan_sqrt_of_tan_sq_le hγs hK₂ htγ
      exact max_le (hb1.trans (le_max_left _ _)) (hb2.trans (le_max_right _ _))
    have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
    have hlim_le : φ tstar ≤ B :=
      le_of_tendsto ((hφ_cont tstar (hsub htstar_mem.1)).mono
        fun s (hs : s ∈ Ico 0 tstar) ↦ ⟨hs.1, hs.2.trans (htstar_mem.1.2.trans_lt hu.2)⟩)
        (eventually_nhdsWithin_of_forall hφ_le_B)
    linarith [htstar_mem.2]
  intro t ht
  let t' : ℝ := (t + T) / 2
  have ht'_ico : t' ∈ Ico 0 T := ⟨by dsimp [t']; linarith [ht.1, ht.2],
    by dsimp [t']; linarith [ht.2]⟩
  have ht'_ioc : t' ∈ Ioc 0 T := ⟨by dsimp [t']; linarith [ht.1, ht.2], ht'_ico.2.le⟩
  have ht_lt : t ∈ Ico 0 t' := ⟨ht.1, by dsimp [t']; linarith [ht.2]⟩
  have hin_all : ∀ s ∈ Ico 0 t',
      δ s ∈ Ioo (-Real.pi) Real.pi ∧ γ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun s hs ↦ (hφ_iff s).mp (hstay t' ht'_ico s ⟨hs.1, hs.2.le⟩)
  obtain ⟨hδt, hγt⟩ := hin_all t ht_lt
  obtain ⟨htδ, htγ⟩ := hboot t' ht'_ioc hin_all t ht_lt
  have hδ_half : δ t / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hδt.1], by linarith [hδt.2]⟩
  have hb1 := abs_le_arctan_sqrt_of_tan_sq_le hδ_half hK₁ htδ
  rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_le_iff₀ (two_pos : (0 : ℝ) < 2)] at hb1
  exact ⟨by linarith, hδt, abs_le_arctan_sqrt_of_tan_sq_le hγt hK₂ htγ, hγt,
    Real.cos_pos_of_mem_Ioo hγt⟩

/-- **Single-angle connected-interval bootstrap on `[0, T)`**: if a continuous curve `γ` starts in
`(-π / 2, π / 2)` and satisfies $\tan^2\gamma(s) \le K$ on every initial subinterval `[0, t')` on
which `γ` stays in `(-π / 2, π / 2)`, then `γ` remains in `(-π / 2, π / 2)` across `[0, T)` with
$|\gamma(t)| \le \arctan\sqrt{K}$ and $\cos\gamma(t) > 0$. -/
theorem abs_gamma_le_arctan_of_bootstrap {γ : ℝ → ℝ} {T K : ℝ}
    (hcont : ContinuousOn γ (Ico 0 T))
    (h0 : γ 0 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hK : 0 ≤ K)
    (hboot : ∀ t' ∈ Ioc 0 T,
      (∀ s ∈ Ico 0 t', γ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) →
      ∀ s ∈ Ico 0 t', Real.tan (γ s) ^ 2 ≤ K) :
    ∀ t ∈ Ico 0 T, |γ t| ≤ Real.arctan (Real.sqrt K) ∧
      γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ 0 < Real.cos (γ t) := by
  have htwo := abs_delta_gamma_le_arctan_of_bootstrap (δ := fun _ ↦ 0) (K₁ := 0)
    continuousOn_const hcont ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩ h0 le_rfl hK
    fun t' ht' hmem s hs ↦ ⟨by simp, hboot t' ht' (fun u hu ↦ (hmem u hu).2) s hs⟩
  exact fun t ht ↦ (htwo t ht).2.2

/-- Singular exponential bound $(1 / r) \exp(-c / r) \le 1 / c$ for `0 < c` and `0 < r`. -/
theorem inv_mul_exp_neg_div_le {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    (1 / r) * Real.exp (-c / r) ≤ 1 / c := by
  let x : ℝ := c / r
  have hx : 0 < x := div_pos hc hr
  have hexp_ge : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hprod : x * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos x)).mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hprod (one_div_nonneg.mpr hc.le)
  have hrew : (1 / c) * (x * Real.exp (-x)) = (1 / r) * Real.exp (-c / r) := by
    dsimp only [x]
    rw [show -c / r = -(c / r) by ring]
    field_simp [hc.ne', hr.ne']
  linarith

/-- Singular exponential bound $(1 / r^2) \exp(-c / r) \le 2 / c^2$ for `0 < c` and `0 < r`. -/
theorem inv_sq_mul_exp_neg_div_le {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    (1 / r ^ 2) * Real.exp (-c / r) ≤ 2 / c ^ 2 := by
  let x : ℝ := c / r
  have hx : 0 < x := div_pos hc hr
  have hsum := Real.sum_le_exp_of_nonneg hx.le 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
  have hx2 : x ^ 2 / 2 ≤ Real.exp x := by linarith
  have hprod : (x ^ 2 / 2) * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos x)).mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 / c ^ 2 by positivity)
  have hrew : (2 / c ^ 2) * ((x ^ 2 / 2) * Real.exp (-x)) = (1 / r ^ 2) * Real.exp (-c / r) := by
    dsimp only [x]
    rw [show -c / r = -(c / r) by ring]
    field_simp [hc.ne', hr.ne']
  linarith

/-- Singular exponential bound $(1 / r^3) \exp(-c / r) \le 6 / c^3$ for `0 < c` and `0 < r`. -/
theorem inv_cube_mul_exp_neg_div_le {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    (1 / r ^ 3) * Real.exp (-c / r) ≤ 6 / c ^ 3 := by
  let x : ℝ := c / r
  have hx : 0 < x := div_pos hc hr
  have hsum := Real.sum_le_exp_of_nonneg hx.le 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
  have hx2_nonneg : 0 ≤ x ^ 2 / 2 := by positivity
  have hx3 : x ^ 3 / 6 ≤ Real.exp x := by linarith
  have hprod : (x ^ 3 / 6) * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos x)).mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 6 / c ^ 3 by positivity)
  have hrew : (6 / c ^ 3) * ((x ^ 3 / 6) * Real.exp (-x)) = (1 / r ^ 3) * Real.exp (-c / r) := by
    dsimp only [x]
    rw [show -c / r = -(c / r) by ring]
    field_simp [hc.ne', hr.ne']
  linarith

end BootstrapAndExpBounds

/-! ## 6. Maximal Closed-Loop Deadbeat Parking Theorem -/

section MaximalClosedLoop

/-- Autonomous closed-loop vector field on `Fin 3 → ℝ` (with coordinates `z 0 = ρ`, `z 1 = δ`,
`z 2 = γ`) induced by state-feedback velocity and steering laws `(vLaw, ωLaw)`. -/
noncomputable def polarClosedLoopVec (vLaw ωLaw : ℝ → ℝ → ℝ → ℝ) (z : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  ![-vLaw (z 0) (z 1) (z 2) * Real.cos (z 2),
    vLaw (z 0) (z 1) (z 2) / z 0 * Real.sin (z 2),
    vLaw (z 0) (z 1) (z 2) / z 0 * Real.sin (z 2) - ωLaw (z 0) (z 1) (z 2)]

/-- Defining equality for `Papers.arxiv_2509_25571.polarClosedLoopVec`. -/
theorem polarClosedLoopVec_def (vLaw ωLaw : ℝ → ℝ → ℝ → ℝ) (z : Fin 3 → ℝ) :
    polarClosedLoopVec vLaw ωLaw z =
      ![-vLaw (z 0) (z 1) (z 2) * Real.cos (z 2),
        vLaw (z 0) (z 1) (z 2) / z 0 * Real.sin (z 2),
        vLaw (z 0) (z 1) (z 2) / z 0 * Real.sin (z 2) - ωLaw (z 0) (z 1) (z 2)] := rfl

@[simp, grind =]
theorem polarClosedLoopVec_zero (vLaw ωLaw : ℝ → ℝ → ℝ → ℝ) (z : Fin 3 → ℝ) :
    polarClosedLoopVec vLaw ωLaw z 0 = -vLaw (z 0) (z 1) (z 2) * Real.cos (z 2) := rfl

@[simp, grind =]
theorem polarClosedLoopVec_one (vLaw ωLaw : ℝ → ℝ → ℝ → ℝ) (z : Fin 3 → ℝ) :
    polarClosedLoopVec vLaw ωLaw z 1 = vLaw (z 0) (z 1) (z 2) / z 0 * Real.sin (z 2) := rfl

@[simp, grind =]
theorem polarClosedLoopVec_two (vLaw ωLaw : ℝ → ℝ → ℝ → ℝ) (z : Fin 3 → ℝ) :
    polarClosedLoopVec vLaw ωLaw z 2 =
      vLaw (z 0) (z 1) (z 2) / z 0 * Real.sin (z 2) - ωLaw (z 0) (z 1) (z 2) := rfl

/-- Smoothness criterion for `Papers.arxiv_2509_25571.polarClosedLoopVec`: if `vLaw` and `ωLaw`
are `C^n` on a set
`Ω ⊆ Fin 3 → ℝ` where `z 0 ≠ 0`, then `polarClosedLoopVec vLaw ωLaw` is `C^n` on `Ω`. -/
theorem contDiffOn_polarClosedLoopVec {vLaw ωLaw : ℝ → ℝ → ℝ → ℝ} {n : WithTop ℕ∞}
    {Ω : Set (Fin 3 → ℝ)} (hne : ∀ z ∈ Ω, z 0 ≠ 0)
    (hv : ContDiffOn ℝ n (fun z : Fin 3 → ℝ ↦ vLaw (z 0) (z 1) (z 2)) Ω)
    (hω : ContDiffOn ℝ n (fun z : Fin 3 → ℝ ↦ ωLaw (z 0) (z 1) (z 2)) Ω) :
    ContDiffOn ℝ n (polarClosedLoopVec vLaw ωLaw) Ω := by
  rw [contDiffOn_pi]
  intro i
  have hz0 : ContDiffOn ℝ n (fun z : Fin 3 → ℝ ↦ z 0) Ω := (contDiffOn_pi.mp contDiffOn_id) 0
  have hz2 : ContDiffOn ℝ n (fun z : Fin 3 → ℝ ↦ z 2) Ω := (contDiffOn_pi.mp contDiffOn_id) 2
  have hcos : ContDiffOn ℝ n (fun z : Fin 3 → ℝ ↦ Real.cos (z 2)) Ω :=
    Real.contDiff_cos.contDiffOn.comp hz2 (mapsTo_univ _ _)
  have hsin : ContDiffOn ℝ n (fun z : Fin 3 → ℝ ↦ Real.sin (z 2)) Ω :=
    Real.contDiff_sin.contDiffOn.comp hz2 (mapsTo_univ _ _)
  fin_cases i
  · exact hv.neg.mul hcos
  · exact (hv.div hz0 hne).mul hsin
  · exact ((hv.div hz0 hne).mul hsin).sub hω

private lemma isClosedLoopPolarSolOn_of_isForwardODESolIco
    {vLaw ωLaw : ℝ → ℝ → ℝ → ℝ} {Iδ : Set ℝ} {ρ₀ δ₀ γ₀ T' : ℝ} {z : ℝ → Fin 3 → ℝ}
    (hz : IsForwardODESolIco (polarClosedLoopVec vLaw ωLaw)
      {w : Fin 3 → ℝ | 0 < w 0 ∧ w 1 ∈ Iδ ∧ w 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}
      ![ρ₀, δ₀, γ₀] T' z) :
    IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T'
      (fun t ↦ z t 0) (fun t ↦ z t 1) (fun t ↦ z t 2) ∧
      ∀ t ∈ Ico 0 T', z t 1 ∈ Iδ ∧ z t 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  refine ⟨⟨congr_fun hz.apply_zero 0, congr_fun hz.apply_zero 1, congr_fun hz.apply_zero 2,
    hz.pos, fun t ht ↦ (hz.mem_domain ht).1,
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩, fun t ht ↦ (hz.mem_domain ht).2⟩
  · simpa only [polarClosedLoopVec_zero] using (hasDerivWithinAt_pi.mp (hz.hasDerivWithinAt ht)) 0
  · simpa only [polarClosedLoopVec_one] using (hasDerivWithinAt_pi.mp (hz.hasDerivWithinAt ht)) 1
  · simpa only [polarClosedLoopVec_two] using (hasDerivWithinAt_pi.mp (hz.hasDerivWithinAt ht)) 2

private lemma isForwardODESolIco_of_isClosedLoopPolarSolOn
    {vLaw ωLaw : ℝ → ℝ → ℝ → ℝ} {Iδ : Set ℝ} {ρ₀ δ₀ γ₀ T' : ℝ} {ρ' δ' γ' : ℝ → ℝ}
    (hsol : IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T' ρ' δ' γ')
    (hmem : ∀ t ∈ Ico 0 T', δ' t ∈ Iδ ∧ γ' t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    IsForwardODESolIco (polarClosedLoopVec vLaw ωLaw)
      {w : Fin 3 → ℝ | 0 < w 0 ∧ w 1 ∈ Iδ ∧ w 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}
      ![ρ₀, δ₀, γ₀] T' (fun t ↦ ![ρ' t, δ' t, γ' t]) := by
  refine ⟨hsol.pos, ?_, fun t ht ↦ ⟨hsol.rho_pos ht, hmem t ht⟩, fun t ht ↦ ?_⟩
  · ext i; fin_cases i
    · exact hsol.rho_zero
    · exact hsol.delta_zero
    · exact hsol.gamma_zero
  · rw [hasDerivWithinAt_pi]
    intro i
    fin_cases i
    · exact hsol.hasDerivWithinAt_rho ht
    · exact hsol.hasDerivWithinAt_delta ht
    · exact hsol.hasDerivWithinAt_gamma ht

/-- **General maximal closed-loop deadbeat parking theorem**: given an open polar-angle domain
`Iδ ⊆ ℝ`, a `C^1` closed-loop vector field `polarClosedLoopVec vLaw ωLaw` on
`Ω = {z | 0 < z 0 ∧ z 1 ∈ Iδ ∧ z 2 ∈ (-π/2, π/2)}` with positive forward velocity `vLaw > 0` on
`Ω`, initial state `(ρ₀, δ₀, γ₀) ∈ (0, ∞) × Iδ × (-π/2, π/2)`, a compact trapping set
`Kδγ ⊆ Iδ × (-π/2, π/2)` for the angular states, and a finite horizon bound `t₁ > 0` uniformly
bounding every closed-loop polar solution in `Iδ × (-π/2, π/2)`, there exist a unique maximal
parking time `0 < T ≤ t₁` and a closed-loop trajectory `(ρ, δ, γ)` on `[0, T)` remaining in
`Iδ × (-π/2, π/2)` such that $\lim_{t \to T^-} \rho(t) = 0$, `(ρ T, δ T, γ T) = (0, 0, 0)`, and
every closed-loop trajectory in `Iδ × (-π/2, π/2)` has horizon `T' ≤ T` and coincides with
`(ρ, δ, γ)` on `[0, T')`. -/
theorem exists_maximal_closedLoopPolarSol
    {vLaw ωLaw : ℝ → ℝ → ℝ → ℝ} {Iδ : Set ℝ} {Kδγ : Set (ℝ × ℝ)} {ρ₀ δ₀ γ₀ t₁ : ℝ}
    (hIδ : IsOpen Iδ)
    (hvec : ContDiffOn ℝ 1 (polarClosedLoopVec vLaw ωLaw)
      {z : Fin 3 → ℝ | 0 < z 0 ∧ z 1 ∈ Iδ ∧ z 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)})
    (hρ₀ : 0 < ρ₀) (hδ₀ : δ₀ ∈ Iδ) (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hv_pos : ∀ z ∈ {z : Fin 3 → ℝ | 0 < z 0 ∧ z 1 ∈ Iδ ∧
      z 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}, 0 < vLaw (z 0) (z 1) (z 2))
    (hKδγ : IsCompact Kδγ) (hKδγ_sub : Kδγ ⊆ Iδ ×ˢ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (ht₁ : 0 < t₁)
    (hapriori : ∀ (T' : ℝ) (ρ δ γ : ℝ → ℝ), 0 < T' →
      IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T' ρ δ γ →
      (∀ t ∈ Ico 0 T', δ t ∈ Iδ ∧ γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) →
      T' ≤ t₁ ∧ ∀ t ∈ Ico 0 T', (δ t, γ t) ∈ Kδγ) :
    ∃ (T : ℝ) (ρ δ γ : ℝ → ℝ),
      0 < T ∧ T ≤ t₁ ∧
      IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T ρ δ γ ∧
      (∀ t ∈ Ico 0 T, δ t ∈ Iδ ∧ γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      Tendsto ρ (𝓝[<] T) (𝓝 0) ∧ ρ T = 0 ∧ δ T = 0 ∧ γ T = 0 ∧
      ∀ (T' : ℝ) (ρ' δ' γ' : ℝ → ℝ), 0 < T' →
        IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T' ρ' δ' γ' →
        (∀ t ∈ Ico 0 T', δ' t ∈ Iδ ∧ γ' t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) →
        T' ≤ T ∧ EqOn ρ' ρ (Ico 0 T') ∧ EqOn δ' δ (Ico 0 T') ∧ EqOn γ' γ (Ico 0 T') := by
  let Ω : Set (Fin 3 → ℝ) :=
    {z : Fin 3 → ℝ | 0 < z 0 ∧ z 1 ∈ Iδ ∧ z 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}
  let F := polarClosedLoopVec vLaw ωLaw
  let z₀ : Fin 3 → ℝ := ![ρ₀, δ₀, γ₀]
  have hΩ_open : IsOpen Ω :=
    (isOpen_Ioi.preimage (continuous_apply 0)).inter
      ((hIδ.preimage (continuous_apply 1)).inter
        (isOpen_Ioo.preimage (continuous_apply 2)))
  have hz₀ : z₀ ∈ Ω := ⟨hρ₀, hδ₀, hγ₀⟩
  have hv_lip : LocallyLipschitzOn Ω F := by
    intro z hz
    obtain ⟨K, s, hs, hlip⟩ :=
      ((hvec z hz).contDiffAt (hΩ_open.mem_nhds hz)).exists_lipschitzOnWith
    exact ⟨K, s, nhdsWithin_le_nhds hs, hlip⟩
  rcases exists_globalForwardODESol_or_compact_exit hΩ_open hv_lip hz₀ with
    ⟨z, hz, _⟩ | ⟨T, hT_pos, z, hS_eq, hz, _, hexit⟩
  · have hT'_pos : 0 < t₁ + 1 := by linarith
    obtain ⟨hsol, hmem⟩ := isClosedLoopPolarSolOn_of_isForwardODESolIco (hz.restrict_Ico hT'_pos)
    have hle := (hapriori (t₁ + 1) _ _ _ hT'_pos hsol hmem).1
    linarith
  · obtain ⟨hsol_raw, hmem_raw⟩ := isClosedLoopPolarSolOn_of_isForwardODESolIco hz
    obtain ⟨hT_le, hK_mem_raw⟩ := hapriori T _ _ _ hT_pos hsol_raw hmem_raw
    let ρ : ℝ → ℝ := fun t ↦ if t < T then z t 0 else 0
    let δ : ℝ → ℝ := fun t ↦ if t < T then z t 1 else 0
    let γ : ℝ → ℝ := fun t ↦ if t < T then z t 2 else 0
    have hρ_eq : EqOn ρ (fun t ↦ z t 0) (Ico 0 T) := fun _ ht ↦ ite_eq_left ht.2
    have hδ_eq : EqOn δ (fun t ↦ z t 1) (Ico 0 T) := fun _ ht ↦ ite_eq_left ht.2
    have hγ_eq : EqOn γ (fun t ↦ z t 2) (Ico 0 T) := fun _ ht ↦ ite_eq_left ht.2
    have hsol : IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T ρ δ γ := by
      refine ⟨(hρ_eq ⟨le_rfl, hT_pos⟩).trans hsol_raw.rho_zero,
        (hδ_eq ⟨le_rfl, hT_pos⟩).trans hsol_raw.delta_zero,
        (hγ_eq ⟨le_rfl, hT_pos⟩).trans hsol_raw.gamma_zero,
        hT_pos, fun t ht ↦ by rw [hρ_eq ht]; exact hsol_raw.rho_pos ht,
        fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · dsimp only
        rw [hρ_eq ht, hδ_eq ht, hγ_eq ht]
        exact (hsol_raw.hasDerivWithinAt_rho ht).congr hρ_eq (hρ_eq ht)
      · dsimp only
        rw [hρ_eq ht, hδ_eq ht, hγ_eq ht]
        exact (hsol_raw.hasDerivWithinAt_delta ht).congr hδ_eq (hδ_eq ht)
      · dsimp only
        rw [hρ_eq ht, hδ_eq ht, hγ_eq ht]
        exact (hsol_raw.hasDerivWithinAt_gamma ht).congr hγ_eq (hγ_eq ht)
    have hmem : ∀ t ∈ Ico 0 T, δ t ∈ Iδ ∧ γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      intro t ht; rw [hδ_eq ht, hγ_eq ht]; exact hmem_raw t ht
    have hρ_anti : AntitoneOn (fun t ↦ z t 0) (Ico 0 T) :=
      antitoneOn_Ico_of_hasDerivWithinAt_nonpos
        (fun s hs ↦ hsol_raw.hasDerivWithinAt_rho hs)
        (fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (hv_pos (z s) (hz.mem_domain hs)).le)
          (Real.cos_pos_of_mem_Ioo (hmem_raw s hs).2).le)
    have htend : Tendsto ρ (𝓝[<] T) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let ε' : ℝ := min (ε / 2) ρ₀
      have hε'_pos : 0 < ε' := lt_min (half_pos hε) hρ₀
      have hε'_lt : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
      let emb : ℝ × ℝ × ℝ → Fin 3 → ℝ := fun p ↦ ![p.1, p.2.1, p.2.2]
      have hemb_cont : Continuous emb := by
        refine continuous_pi fun i ↦ ?_
        fin_cases i
        · exact continuous_fst
        · exact continuous_fst.comp continuous_snd
        · exact continuous_snd.comp continuous_snd
      let K : Set (Fin 3 → ℝ) := emb '' (Icc ε' ρ₀ ×ˢ Kδγ)
      have hK_comp : IsCompact K := (isCompact_Icc.prod hKδγ).image hemb_cont
      have hK_sub : K ⊆ Ω := by
        rintro _ ⟨⟨r, d, g⟩, ⟨hr, hdg⟩, rfl⟩
        exact ⟨hε'_pos.trans_le hr.1, (hKδγ_sub hdg).1, (hKδγ_sub hdg).2⟩
      obtain ⟨t₀, ht₀, hout⟩ := hexit K hK_comp hK_sub
      filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht
      have ht_ico : t ∈ Ico 0 T := ⟨ht₀.1.trans ht.1.le, ht.2⟩
      have hρt_pos : 0 < z t 0 := hsol_raw.rho_pos ht_ico
      have hρt_le : z t 0 ≤ ρ₀ :=
        hsol_raw.rho_zero ▸ hρ_anti ⟨le_rfl, hT_pos⟩ ht_ico ht_ico.1
      have hnot_ge : ¬ (ε' ≤ z t 0) := by
        intro hge
        apply hout t ⟨ht.1.le, ht.2⟩
        refine ⟨(z t 0, z t 1, z t 2), ⟨⟨hge, hρt_le⟩, hK_mem_raw t ht_ico⟩, ?_⟩
        ext i; fin_cases i <;> rfl
      rw [Real.dist_eq, sub_zero, hρ_eq ht_ico, abs_of_pos hρt_pos]
      exact (not_le.mp hnot_ge).trans hε'_lt
    refine ⟨T, ρ, δ, γ, hT_pos, hT_le, hsol, hmem, htend,
      ite_eq_right (lt_irrefl T), ite_eq_right (lt_irrefl T), ite_eq_right (lt_irrefl T),
      fun T' ρ' δ' γ' hT'_pos hsol' hmem' ↦ ?_⟩
    have hz' := isForwardODESolIco_of_isClosedLoopPolarSolOn hsol' hmem'
    have hT'_le : T' ≤ T := by
      by_contra hgt
      have hmemS : T ∈ forwardExistenceSet F Ω z₀ :=
        ⟨fun t ↦ ![ρ' t, δ' t, γ' t], hz'.restrict_Icc hT_pos.le (not_le.mp hgt)⟩
      rw [hS_eq] at hmemS
      exact lt_irrefl T hmemS.2
    have hz_rest : IsForwardODESolIco F Ω z₀ T' z :=
      ⟨hT'_pos, hz.apply_zero,
        fun t ht ↦ hz.mem_domain (Ico_subset_Ico_right hT'_le ht),
        fun t ht ↦ (hz.hasDerivWithinAt (Ico_subset_Ico_right hT'_le ht)).mono
          (Ico_subset_Ico_right hT'_le)⟩
    have heq := eqOn_Ico_of_locallyLipschitzOn hv_lip hz' hz_rest
    refine ⟨hT'_le, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hρ_eq (Ico_subset_Ico_right hT'_le ht)]
      exact congr_fun (heq ht) 0
    · rw [hδ_eq (Ico_subset_Ico_right hT'_le ht)]
      exact congr_fun (heq ht) 1
    · rw [hγ_eq (Ico_subset_Ico_right hT'_le ht)]
      exact congr_fun (heq ht) 2

end MaximalClosedLoop

end Papers.arxiv_2509_25571
