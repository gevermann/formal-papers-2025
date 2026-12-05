module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manfred Opper and Sebastian Reich,
"Digital Twins: McKean--Pontryagin Control for Partially Observed Physical Twins",
arXiv:2510.00937 (v3), https://arxiv.org/abs/2510.00937v3.
Original paper copyright (c) 2026 Manfred Opper and Sebastian Reich, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Controlled Lorenz-63 and Inverted Pendulum Benchmark Models

Deterministic physical-twin benchmark dynamical systems studied in Section 5 of Opper and Reich,
*Digital Twins: McKean--Pontryagin Control for Partially Observed Physical Twins*
(`arXiv:2510.00937v3`), formulated on canonical Euclidean state spaces
`EuclideanSpace ℝ (Fin 3)` and `EuclideanSpace ℝ (Fin 2)`:

1. **Controlled Lorenz-63 system**: vector field `lorenz63Drift`, control matrix
   `lorenz63ControlMat`, controlled drift `lorenz63ControlledDrift`, one-sided
   hinge-squared running cost `lorenz63RunningCost`, scalar second-component observation matrix
   `lorenz63ObsMat`, physical initial state `lorenz63InitPhys`, scalar control
   saturation `clampedControl1D`, and root-mean-square error diagnostics
   `lorenz63RMSEFormula` and `lorenz63CoordRMSE`. Establishes real-analyticity of
   the drift, the exact Jacobian `lorenz63Jacobian` and constant negative phase-space
   divergence `-(σ + 1 + b)` (`-41 / 3 < 0` at `(10, 28, 8 / 3)`), full classification of equilibria
   for `0 < σ`, `0 < b`, `1 < r`, the unstable positive real eigenvalue
   `lorenz63OriginUnstableEigval` at the origin, global `C¹` regularity and exact gradient
   of `lorenz63RunningCost` together with failure of `C²` regularity at `0` for `ρ ≠ 0`,
   and the control-threshold half-space barrier analysis separating `uMax = 100` from `uMax = 50`.
2. **Controlled damped inverted pendulum**: vector field `pendulumDrift`, state-dependent
   control matrix `pendulumControlMat`, controlled drift
   `pendulumControlledDrift`, quadratic running cost `pendulumRunningCost`, angle
   observation matrix `pendulumObsMat`, equilibria `pendulumStableEq` and
   `pendulumUnstableEq`, mechanical energy `pendulumMechEnergy`, and global flow
   `pendulumControlledFlow` via global Lipschitzness. Establishes real-analyticity, the
   exact Jacobian `pendulumJacobian`, non-vanishing state derivative of the control field,
   Hurwitz stability and mechanical energy dissipation at `(0, 0)`, saddle instability and positive
   real eigenvalue `pendulumUnstableEigval` at `(π, 0)`, full rank of the Kalman
   controllability matrix `pendulumKalmanControllabilityMat` and Hurwitz stabilization via
   `pendulumLinearFeedback`, and strict convexity and exact gradient of
   `pendulumRunningCost`.

## Main declarations

* Controlled Lorenz-63 definitions: `lorenz63Drift`, `lorenz63ControlMat`,
  `lorenz63ControlledDrift`, `lorenz63RunningCost`, `lorenz63ObsMat`,
  `lorenz63InitPhys`, `clampedControl1D`, `lorenz63RMSEFormula`,
  `lorenz63CoordRMSE`, `lorenz63Jacobian`,
  `lorenz63OriginUnstableEigval`.
* Controlled Lorenz-63 theorems: `contDiff_lorenz63Drift`,
  `toEuclideanLin_lorenz63Jacobian_eq_fderiv`, `divergence_lorenz63Drift`,
  `divergence_lorenz63Drift_classical_neg`, `lorenz63Drift_eq_zero_iff`,
  `lorenz63OriginUnstableEigval_pos`,
  `exists_unstable_eigenpair_lorenz63Jacobian_zero`,
  `lorenz63RunningCost_eq_zero_iff`, `contDiff_one_lorenz63RunningCost`,
  `gradient_lorenz63RunningCost`, `not_contDiffAt_two_lorenz63RunningCost_zero`,
  `exists_norm_le_and_lorenz63ControlledDrift_zero_nonneg_iff`,
  `lorenz63ControlledDrift_zero_nonneg_of_hasDerivAt`,
  `lorenz63_threshold_100_barrier`, `lorenz63_threshold_50_breach`.
* Inverted pendulum definitions: `pendulumDrift`, `pendulumControlMat`,
  `pendulumControlledDrift`, `pendulumRunningCost`, `pendulumObsMat`,
  `pendulumStableEq`, `pendulumUnstableEq`, `pendulumMechEnergy`,
  `pendulumJacobian`, `pendulumLipschitzConst`,
  `pendulumControlledFlow`, `pendulumUnstableEigval`,
  `pendulumKalmanControllabilityMat`, `pendulumLinearFeedback`,
  `pendulumClosedLoopJacobian`.
* Inverted pendulum theorems: `contDiff_pendulumDrift`,
  `toEuclideanLin_pendulumJacobian_eq_fderiv`,
  `fderiv_pendulumControlMat_apply`, `fderiv_pendulumControlMat_ne_zero`,
  `lipschitzWith_pendulumControlledDrift`, `hasDerivAt_pendulumControlledFlow`,
  `eq_pendulumControlledFlow`, `contDiff_pendulumControlledFlow`,
  `hasDerivAt_pendulumMechEnergy_comp`,
  `pendulumUnstableEigval_pos`, `exists_unstable_eigenpair_pendulumJacobian`,
  `det_pendulumKalmanControllabilityMat`,
  `toEuclideanLin_pendulumClosedLoopJacobian_eq_fderiv`,
  `hurwitz_pendulumClosedLoopJacobian_iff`, `strictConvexOn_pendulumRunningCost`,
  `gradient_pendulumRunningCost`.

## Source correspondence

* `arXiv:2510.00937v3`, Section 5:
  * Section 5.1: `lorenz63Drift`, `lorenz63ControlMat`,
    `lorenz63ControlledDrift`, `lorenz63RunningCost`, `lorenz63ObsMat`,
    `lorenz63InitPhys`, `clampedControl1D`, `lorenz63RMSEFormula`,
    `lorenz63CoordRMSE`, `contDiff_lorenz63Drift`,
    `toEuclideanLin_lorenz63Jacobian_eq_fderiv`, `divergence_lorenz63Drift`,
    `lorenz63Drift_eq_zero_iff`, `contDiff_one_lorenz63RunningCost`,
    `gradient_lorenz63RunningCost`, `not_contDiffAt_two_lorenz63RunningCost_zero`,
    `exists_norm_le_and_lorenz63ControlledDrift_zero_nonneg_iff`,
    `lorenz63ControlledDrift_zero_nonneg_of_hasDerivAt`,
    `lorenz63_threshold_100_barrier`, `lorenz63_threshold_50_breach`.
  * Section 5.2:
    `pendulumDrift`, `pendulumControlMat`, `pendulumControlledDrift`,
    `pendulumRunningCost`, `pendulumObsMat`, `pendulumStableEq`,
    `pendulumUnstableEq`, `pendulumMechEnergy`, `pendulumControlledFlow`,
    `contDiff_pendulumDrift`, `toEuclideanLin_pendulumJacobian_eq_fderiv`,
    `fderiv_pendulumControlMat_apply`, `lipschitzWith_pendulumControlledDrift`,
    `hasDerivAt_pendulumMechEnergy_comp`, `pendulumUnstableEigval_pos`,
    `det_pendulumKalmanControllabilityMat`,
    `hurwitz_pendulumClosedLoopJacobian_iff`,
    `strictConvexOn_pendulumRunningCost`, `gradient_pendulumRunningCost`.

## Formalization notes

In Section 5.1, the displayed formula for the estimation diagnostic writes
$\sqrt{\frac{1}{3}\|X_t^\dagger - m_t^x\|}$ with an unsquared Euclidean norm inside the square root;
both the literal formula (`lorenz63RMSEFormula`) and the coordinate root-mean-square error
(`lorenz63CoordRMSE`, with $\|X_t^\dagger - m_t^x\|^2$ inside the radical) are formalized
here, and `lorenz63RMSEFormula_eq_lorenz63CoordRMSE_iff` shows they coincide if and only if
$X_t^\dagger = m_t^x$ or $\|X_t^\dagger - m_t^x\| = 1$.
-/

public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped Gradient Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_00937

/-! ### Helper lemmas for low-dimensional Euclidean spaces -/

private lemma norm_fin_one_eq (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma norm_fin_one_le_iff {u : EuclideanSpace ℝ (Fin 1)} {M : ℝ} :
    ‖u‖ ≤ M ↔ |u 0| ≤ M := by
  rw [norm_fin_one_eq]

private lemma fin_three_ext {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma fin_two_ext {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-! ### Section 5.1: Controlled Lorenz-63 system -/

/-- Uncontrolled Lorenz-63 drift vector field
$b(x) = (\sigma(y - x), -xz + rx - y, xy - bz)^\top$ on $\mathbb{R}^3$. -/
def lorenz63Drift (σ r b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![σ * (x 1 - x 0), -x 0 * x 2 + r * x 0 - x 1, x 0 * x 1 - b * x 2]

/-- Definitional unfolding of `lorenz63Drift`. -/
theorem lorenz63Drift_def (σ r b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Drift σ r b x =
      WithLp.toLp 2 ![σ * (x 1 - x 0), -x 0 * x 2 + r * x 0 - x 1, x 0 * x 1 - b * x 2] := by
  rfl

@[simp, grind =]
theorem lorenz63Drift_apply (σ r b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lorenz63Drift σ r b x i =
      ![σ * (x 1 - x 0), -x 0 * x 2 + r * x 0 - x 1, x 0 * x 1 - b * x 2] i := by
  rfl

/-- Constant control actuation matrix $G = (1, 0, 0)^\top \in \mathbb{R}^{3 \times 1}$ acting on
the first component of the Lorenz-63 state. -/
def lorenz63ControlMat : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Definitional unfolding of `lorenz63ControlMat`. -/
theorem lorenz63ControlMat_def :
    lorenz63ControlMat = Matrix.of fun (i : Fin 3) (_ : Fin 1) ↦ if i = 0 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem lorenz63ControlMat_apply (i : Fin 3) (j : Fin 1) :
    lorenz63ControlMat i j = if i = 0 then 1 else 0 := by
  rfl

/-- Controlled Lorenz-63 drift $b(x) + G u$ on $\mathbb{R}^3$ with scalar control input
$u \in \mathbb{R}^1$. -/
def lorenz63ControlledDrift (σ r b : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 3) :=
  lorenz63Drift σ r b x + Matrix.toEuclideanLin lorenz63ControlMat u

/-- Definitional unfolding of `lorenz63ControlledDrift`. -/
theorem lorenz63ControlledDrift_def (σ r b : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 1)) :
    lorenz63ControlledDrift σ r b x u =
      lorenz63Drift σ r b x + Matrix.toEuclideanLin lorenz63ControlMat u := by
  rfl

@[simp, grind =]
theorem lorenz63ControlledDrift_apply (σ r b : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 1)) (i : Fin 3) :
    lorenz63ControlledDrift σ r b x u i =
      ![σ * (x 1 - x 0) + u 0, -x 0 * x 2 + r * x 0 - x 1, x 0 * x 1 - b * x 2] i := by
  fin_cases i <;>
    simp [lorenz63ControlledDrift, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]

/-- Running cost $c(x) = \frac{\rho}{2} (\min(x_0, 0))^2$ penalizing excursions of the first
Lorenz-63 state coordinate into the negative half-space $x_0 < 0$. -/
def lorenz63RunningCost (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (ρ / 2) * (min (x 0) 0) ^ 2

/-- Definitional unfolding of `lorenz63RunningCost`. -/
theorem lorenz63RunningCost_def (ρ : ℝ) :
    lorenz63RunningCost ρ = fun x ↦ (ρ / 2) * (min (x 0) 0) ^ 2 := by
  rfl

@[simp, grind =]
theorem lorenz63RunningCost_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenz63RunningCost ρ x = (ρ / 2) * (min (x 0) 0) ^ 2 := by
  rfl

/-- Observation matrix $H = (0, 1, 0) \in \mathbb{R}^{1 \times 3}$ extracting the second Lorenz-63
coordinate $h(x) = \mathrm{y} = x_1$. -/
def lorenz63ObsMat : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦ if j = 1 then 1 else 0

/-- Definitional unfolding of `lorenz63ObsMat`. -/
theorem lorenz63ObsMat_def :
    lorenz63ObsMat = Matrix.of fun (_ : Fin 1) (j : Fin 3) ↦ if j = 1 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem lorenz63ObsMat_apply (i : Fin 1) (j : Fin 3) :
    lorenz63ObsMat i j = if j = 1 then 1 else 0 := by
  rfl

/-- Applying `lorenz63ObsMat` projects `x` to `(x 1)`. -/
@[simp]
theorem toEuclideanLin_lorenz63ObsMat_apply (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin lorenz63ObsMat x = WithLp.toLp 2 ![x 1] := by
  ext i
  fin_cases i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Reference initial condition $X_0^\dagger = (7.8590, 7.1136, 27.2293)^\top$ of the physical
Lorenz-63 twin. -/
def lorenz63InitPhys : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![78590 / 10000, 71136 / 10000, 272293 / 10000]

/-- Definitional unfolding of `lorenz63InitPhys`. -/
theorem lorenz63InitPhys_def :
    lorenz63InitPhys = WithLp.toLp 2 ![78590 / 10000, 71136 / 10000, 272293 / 10000] := by
  rfl

@[simp, grind =]
theorem lorenz63InitPhys_apply (i : Fin 3) :
    lorenz63InitPhys i = ![78590 / 10000, 71136 / 10000, 272293 / 10000] i := by
  rfl

/-- Scalar control saturation clamping $u \in \mathbb{R}^1$ onto $[-u_{\max}, u_{\max}]$. -/
def clampedControl1D (uMax : ℝ) (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![max (-uMax) (min uMax (u 0))]

/-- Definitional unfolding of `clampedControl1D`. -/
theorem clampedControl1D_def (uMax : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    clampedControl1D uMax u = WithLp.toLp 2 ![max (-uMax) (min uMax (u 0))] := by
  rfl

@[simp, grind =]
theorem clampedControl1D_apply (uMax : ℝ) (u : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    clampedControl1D uMax u i = max (-uMax) (min uMax (u 0)) := by
  fin_cases i
  rfl

/-- For `0 ≤ uMax`, the clamped scalar control satisfies `‖clampedControl1D uMax u‖ ≤ uMax`. -/
theorem norm_clampedControl1D_le {uMax : ℝ} (huMax : 0 ≤ uMax) (u : EuclideanSpace ℝ (Fin 1)) :
    ‖clampedControl1D uMax u‖ ≤ uMax := by
  rw [norm_fin_one_le_iff, clampedControl1D_apply, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- If `‖u‖ ≤ uMax`, clamping at threshold `uMax` leaves `u` unchanged. -/
theorem clampedControl1D_eq_self {uMax : ℝ} {u : EuclideanSpace ℝ (Fin 1)} (hu : ‖u‖ ≤ uMax) :
    clampedControl1D uMax u = u := by
  rw [norm_fin_one_le_iff, abs_le] at hu
  ext i
  fin_cases i
  simp [min_eq_right hu.2, max_eq_right hu.1]

/-- Literal displayed estimation diagnostic $\sqrt{\frac{1}{3}\|x_{\mathrm{phys}} - m\|}$ from
Section 5.1. -/
def lorenz63RMSEFormula (xPhys m : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt ((1 / 3 : ℝ) * ‖xPhys - m‖)

/-- Definitional unfolding of `lorenz63RMSEFormula`. -/
theorem lorenz63RMSEFormula_def :
    lorenz63RMSEFormula = fun xPhys m ↦ Real.sqrt ((1 / 3 : ℝ) * ‖xPhys - m‖) := by
  rfl

@[simp, grind =]
theorem lorenz63RMSEFormula_apply (xPhys m : EuclideanSpace ℝ (Fin 3)) :
    lorenz63RMSEFormula xPhys m = Real.sqrt ((1 / 3 : ℝ) * ‖xPhys - m‖) := by
  rfl

/-- Coordinate root-mean-square estimation error
$\sqrt{\frac{1}{3}\|x_{\mathrm{phys}} - m\|^2} = \sqrt{\frac{1}{3}\sum_{i=0}^2 (x_{\mathrm{phys},i}
- m_i)^2}$ on $\mathbb{R}^3$. -/
def lorenz63CoordRMSE (xPhys m : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt ((1 / 3 : ℝ) * ‖xPhys - m‖ ^ 2)

/-- Definitional unfolding of `lorenz63CoordRMSE`. -/
theorem lorenz63CoordRMSE_def :
    lorenz63CoordRMSE = fun xPhys m ↦ Real.sqrt ((1 / 3 : ℝ) * ‖xPhys - m‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem lorenz63CoordRMSE_apply (xPhys m : EuclideanSpace ℝ (Fin 3)) :
    lorenz63CoordRMSE xPhys m = Real.sqrt ((1 / 3 : ℝ) * ‖xPhys - m‖ ^ 2) := by
  rfl

/-- Coordinate sum representation of `lorenz63CoordRMSE`. -/
theorem lorenz63CoordRMSE_eq_sqrt_sum (xPhys m : EuclideanSpace ℝ (Fin 3)) :
    lorenz63CoordRMSE xPhys m =
      Real.sqrt ((1 / 3 : ℝ) * ∑ i : Fin 3, (xPhys i - m i) ^ 2) := by
  rw [lorenz63CoordRMSE_apply, EuclideanSpace.real_norm_sq_eq]
  rfl

/-- The literal diagnostic `lorenz63RMSEFormula` agrees with the coordinate
root-mean-square error `lorenz63CoordRMSE` iff `xPhys = m` or `‖xPhys - m‖ = 1`. -/
theorem lorenz63RMSEFormula_eq_lorenz63CoordRMSE_iff (xPhys m : EuclideanSpace ℝ (Fin 3)) :
    lorenz63RMSEFormula xPhys m = lorenz63CoordRMSE xPhys m ↔ xPhys = m ∨ ‖xPhys - m‖ = 1 := by
  rw [lorenz63RMSEFormula_apply, lorenz63CoordRMSE_apply]
  have h1 : 0 ≤ (1 / 3 : ℝ) * ‖xPhys - m‖ := by positivity
  have h2 : 0 ≤ (1 / 3 : ℝ) * ‖xPhys - m‖ ^ 2 := by positivity
  rw [Real.sqrt_inj h1 h2]
  constructor
  · intro h
    have hmul : ‖xPhys - m‖ * (‖xPhys - m‖ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | hunit
    · exact Or.inl (sub_eq_zero.mp (norm_eq_zero.mp h0))
    · exact Or.inr (sub_eq_zero.mp hunit)
  · rintro (rfl | hunit)
    · simp
    · rw [hunit, one_pow]

/-- Smoothness (`C^ω`, hence `C^∞`) of the Lorenz-63 drift vector field on $\mathbb{R}^3$. -/
theorem contDiff_lorenz63Drift (σ r b : ℝ) : ContDiff ℝ ⊤ (lorenz63Drift σ r b) := by
  have hp0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) := contDiff_piLp_apply 2
  have hp1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) := contDiff_piLp_apply 2
  have hp2 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) := contDiff_piLp_apply 2
  refine (contDiff_piLp 2).2 fun i ↦ ?_
  fin_cases i
  · change ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦ σ * (x 1 - x 0))
    fun_prop
  · change ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦ -x 0 * x 2 + r * x 0 - x 1)
    fun_prop
  · change ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 * x 1 - b * x 2)
    fun_prop

/-- Jacobian matrix $D b(x)$ of the uncontrolled Lorenz-63 drift at $x \in \mathbb{R}^3$. -/
def lorenz63Jacobian (σ r b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-σ, σ, 0], ![r - x 2, -1, -x 0], ![x 1, x 0, -b]]

/-- Definitional unfolding of `lorenz63Jacobian`. -/
theorem lorenz63Jacobian_def (σ r b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Jacobian σ r b x =
      Matrix.of ![![-σ, σ, 0], ![r - x 2, -1, -x 0], ![x 1, x 0, -b]] := by
  rfl

@[simp, grind =]
theorem lorenz63Jacobian_apply (σ r b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    lorenz63Jacobian σ r b x i j =
      ![![-σ, σ, 0], ![r - x 2, -1, -x 0], ![x 1, x 0, -b]] i j := by
  rfl

/-- Exact Fréchet derivative of `lorenz63Drift` represented by
`lorenz63Jacobian`. -/
theorem hasFDerivAt_lorenz63Drift (σ r b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (lorenz63Drift σ r b)
      (Matrix.toEuclideanLin (lorenz63Jacobian σ r b x)).toContinuousLinearMap x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
  intro i
  rw [hasFDerivWithinAt_univ]
  have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (0 : Fin 3)
  have hp1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (1 : Fin 3)
  have hp2 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (2 : Fin 3)
  fin_cases i
  · refine ((hp1.sub hp0).const_mul σ).congr_fderiv ?_
    ext v
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring
  · refine (((hp0.neg.mul hp2).add (hp0.const_mul r)).sub hp1).congr_fderiv ?_
    ext v
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring
  · refine ((hp0.mul hp1).sub (hp2.const_mul b)).congr_fderiv ?_
    ext v
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring

/-- The Jacobian matrix `lorenz63Jacobian` represents `fderiv ℝ (lorenz63Drift σ r b) x`
on every tangent vector `v`. -/
theorem toEuclideanLin_lorenz63Jacobian_eq_fderiv (σ r b : ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (lorenz63Jacobian σ r b x) v =
      fderiv ℝ (lorenz63Drift σ r b) x v := by
  rw [(hasFDerivAt_lorenz63Drift σ r b x).fderiv]
  rfl

/-- Constant phase-space divergence $\nabla \cdot b(x) = -(\sigma + 1 + b)$ of the Lorenz-63
vector field across all of $\mathbb{R}^3$. -/
theorem divergence_lorenz63Drift (σ r b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3, (fderiv ℝ (lorenz63Drift σ r b) x (EuclideanSpace.single i 1)) i) =
      -(σ + 1 + b) := by
  simp_rw [← toEuclideanLin_lorenz63Jacobian_eq_fderiv]
  simp [Fin.sum_univ_three, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    EuclideanSpace.single, PiLp.toLp_apply]
  ring

/-- At the classical Lorenz-63 parameters $(\sigma, r, b) = (10, 28, 8 / 3)$, the phase-space
divergence equals $-41 / 3 < 0$ everywhere on $\mathbb{R}^3$. -/
theorem divergence_lorenz63Drift_classical_neg (x : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3,
      (fderiv ℝ (lorenz63Drift 10 28 (8 / 3)) x (EuclideanSpace.single i 1)) i) = -41 / 3 ∧
      (-41 / 3 : ℝ) < 0 := by
  rw [divergence_lorenz63Drift]
  norm_num

/-- Complete classification of the equilibria of the uncontrolled Lorenz-63 system for `0 < σ`,
`0 < b`, and `1 < r`: the origin and the symmetric convective pair
$(\pm\sqrt{b(r - 1)}, \pm\sqrt{b(r - 1)}, r - 1)^\top$. -/
theorem lorenz63Drift_eq_zero_iff {σ r b : ℝ} (hσ : 0 < σ) (hb : 0 < b) (hr : 1 < r)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Drift σ r b x = 0 ↔
      x = 0 ∨
        x = WithLp.toLp 2 ![Real.sqrt (b * (r - 1)), Real.sqrt (b * (r - 1)), r - 1] ∨
        x = WithLp.toLp 2 ![-Real.sqrt (b * (r - 1)), -Real.sqrt (b * (r - 1)), r - 1] := by
  have hbr : 0 ≤ b * (r - 1) := mul_nonneg hb.le (sub_nonneg.mpr hr.le)
  constructor
  · intro hx
    have h0 : σ * (x 1 - x 0) = 0 := by simpa using congrArg (fun v ↦ v 0) hx
    have h1 : -x 0 * x 2 + r * x 0 - x 1 = 0 := by simpa using congrArg (fun v ↦ v 1) hx
    have h2 : x 0 * x 1 - b * x 2 = 0 := by simpa using congrArg (fun v ↦ v 2) hx
    have hx10 : x 1 = x 0 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hσ.ne')
    have hfact : x 0 * (r - 1 - x 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfact with hx0 | hx2
    · left
      have hx1 : x 1 = 0 := by linarith
      have hbx2 : b * x 2 = 0 := by nlinarith
      have hx20 : x 2 = 0 := (mul_eq_zero.mp hbx2).resolve_left hb.ne'
      exact fin_three_ext hx0 hx1 hx20
    · right
      have hx2_eq : x 2 = r - 1 := by linarith
      have hsq : x 0 ^ 2 = Real.sqrt (b * (r - 1)) ^ 2 := by
        rw [Real.sq_sqrt hbr]
        rw [hx10, hx2_eq] at h2
        nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · left
        exact fin_three_ext hpos (hx10.trans hpos) hx2_eq
      · right
        exact fin_three_ext hneg (hx10.trans hneg) hx2_eq
  · rintro (rfl | rfl | rfl)
    · refine fin_three_ext ?_ ?_ ?_ <;> simp
    · refine fin_three_ext ?_ ?_ ?_
      · simp
      · simp
        ring
      · simp [Real.mul_self_sqrt hbr]
    · refine fin_three_ext ?_ ?_ ?_
      · simp
      · simp
        ring
      · simp [Real.mul_self_sqrt hbr]

/-- Unstable real eigenvalue
$\lambda_+(\sigma, r) = \frac{-(\sigma + 1) + \sqrt{(\sigma + 1)^2 + 4\sigma(r - 1)}}{2}$
of the Lorenz-63 Jacobian at the origin. -/
def lorenz63OriginUnstableEigval (σ r : ℝ) : ℝ :=
  (-(σ + 1) + Real.sqrt ((σ + 1) ^ 2 + 4 * σ * (r - 1))) / 2

/-- Definitional unfolding of `lorenz63OriginUnstableEigval`. -/
theorem lorenz63OriginUnstableEigval_def (σ r : ℝ) :
    lorenz63OriginUnstableEigval σ r =
      (-(σ + 1) + Real.sqrt ((σ + 1) ^ 2 + 4 * σ * (r - 1))) / 2 := by
  rfl

@[simp, grind =]
theorem lorenz63OriginUnstableEigval_apply (σ r : ℝ) :
    lorenz63OriginUnstableEigval σ r =
      (-(σ + 1) + Real.sqrt ((σ + 1) ^ 2 + 4 * σ * (r - 1))) / 2 := by
  rfl

/-- For `0 < σ` and `1 < r`, the origin eigenvalue `lorenz63OriginUnstableEigval σ r` is
strictly positive. -/
theorem lorenz63OriginUnstableEigval_pos {σ r : ℝ} (hσ : 0 < σ) (hr : 1 < r) :
    0 < lorenz63OriginUnstableEigval σ r := by
  rw [lorenz63OriginUnstableEigval_apply]
  have h1 : 0 < σ + 1 := by linarith
  have hpos : 0 < 4 * σ * (r - 1) := by positivity
  have hlt : σ + 1 < Real.sqrt ((σ + 1) ^ 2 + 4 * σ * (r - 1)) := by
    calc σ + 1 = Real.sqrt ((σ + 1) ^ 2) := (Real.sqrt_sq h1.le).symm
      _ < Real.sqrt ((σ + 1) ^ 2 + 4 * σ * (r - 1)) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith

/-- For `0 < σ` and `1 < r`, `lorenz63Jacobian σ r b 0` admits a nonzero real eigenvector
with strictly positive eigenvalue `lorenz63OriginUnstableEigval σ r > 0`. -/
theorem exists_unstable_eigenpair_lorenz63Jacobian_zero {σ r : ℝ} (hσ : 0 < σ) (hr : 1 < r)
    (b : ℝ) :
    0 < lorenz63OriginUnstableEigval σ r ∧
      ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧
        Matrix.toEuclideanLin (lorenz63Jacobian σ r b 0) v =
          lorenz63OriginUnstableEigval σ r • v := by
  refine ⟨lorenz63OriginUnstableEigval_pos hσ hr, ?_⟩
  set lam := lorenz63OriginUnstableEigval σ r with hlam
  refine ⟨WithLp.toLp 2 ![σ, lam + σ, 0], ?_, ?_⟩
  · intro hv
    have h0 : σ = 0 := by simpa using congrArg (fun w ↦ w 0) hv
    exact hσ.ne' h0
  · have hdisc : 0 ≤ (σ + 1) ^ 2 + 4 * σ * (r - 1) := by
      have : 0 ≤ 4 * σ * (r - 1) := mul_nonneg (by positivity) (sub_nonneg.mpr hr.le)
      positivity
    have hchar : lam ^ 2 + (σ + 1) * lam = σ * (r - 1) := by
      rw [hlam, lorenz63OriginUnstableEigval_apply]
      nlinarith [Real.sq_sqrt hdisc]
    refine fin_three_ext ?_ ?_ ?_ <;>
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, lorenz63Jacobian_apply, PiLp.zero_apply, PiLp.smul_apply,
        PiLp.toLp_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · ring
    · nlinarith [hchar]
    · ring

/-! #### Lorenz-63 running cost regularity, gradient, and crease non-`C²` sharpness -/

/-- Nonnegativity of `lorenz63RunningCost ρ` for `0 ≤ ρ`. -/
theorem lorenz63RunningCost_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ lorenz63RunningCost ρ x := by
  rw [lorenz63RunningCost_apply]
  positivity

/-- For `0 < ρ`, `lorenz63RunningCost ρ x = 0` holds if and only if `x` lies in the target
closed half-space `0 ≤ x 0`. -/
theorem lorenz63RunningCost_eq_zero_iff {ρ : ℝ} (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenz63RunningCost ρ x = 0 ↔ 0 ≤ x 0 := by
  rw [lorenz63RunningCost_apply, mul_eq_zero, sq_eq_zero_iff]
  have hρ2 : ρ / 2 ≠ 0 := by positivity
  simp [hρ2]

private def hingeHalfSq (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (min s 0) ^ 2

private lemma hasDerivAt_hingeHalfSq (s : ℝ) :
    HasDerivAt hingeHalfSq (min s 0) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have heq : hingeHalfSq =ᶠ[𝓝 s] fun t ↦ (1 / 2 : ℝ) * t ^ 2 := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      simp [hingeHalfSq, min_eq_left (le_of_lt ht)]
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) s s := by
      simpa using ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ))
    rw [min_eq_left hs.le]
    exact hd.congr_of_eventuallyEq heq
  · rw [min_self, hasDerivAt_iff_isLittleO_nhds_zero]
    have hquad : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ))
    rw [hasDerivAt_iff_isLittleO_nhds_zero] at hquad
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hquad
    refine Asymptotics.isBigO_of_le' (c := 1) (𝓝 0) fun h ↦ ?_
    simp only [hingeHalfSq, zero_add, min_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero, smul_zero, Real.norm_eq_abs, one_mul]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hle : (min h 0) ^ 2 ≤ h ^ 2 := by
      rcases le_total h 0 with hh | hh
      · rw [min_eq_left hh]
      · rw [min_eq_right hh]
        simpa using sq_nonneg h
    linarith
  · have heq : hingeHalfSq =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      simp [hingeHalfSq, min_eq_right (le_of_lt ht)]
    rw [min_eq_right hs.le]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq heq

private lemma contDiff_one_hingeHalfSq : ContDiff ℝ 1 hingeHalfSq := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_hingeHalfSq s).differentiableAt, ?_⟩
  have hderiv : deriv hingeHalfSq = fun s ↦ min s 0 :=
    funext fun s ↦ (hasDerivAt_hingeHalfSq s).deriv
  rw [hderiv]
  exact continuous_id.min continuous_const

/-- Global `C¹` smoothness of `lorenz63RunningCost ρ` across all of $\mathbb{R}^3$,
including across the switching hyperplane $x_0 = 0$. -/
theorem contDiff_one_lorenz63RunningCost (ρ : ℝ) : ContDiff ℝ 1 (lorenz63RunningCost ρ) := by
  have heq : lorenz63RunningCost ρ =
      (fun s ↦ ρ * hingeHalfSq s) ∘ fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 := by
    ext x
    simp [lorenz63RunningCost_apply, hingeHalfSq]
    ring
  rw [heq]
  exact (contDiff_const.mul contDiff_one_hingeHalfSq).comp (contDiff_piLp_apply 2)

/-- Exact Euclidean gradient $\nabla c(x) = (\rho \min(x_0, 0), 0, 0)^\top$ of
`lorenz63RunningCost` at every $x \in \mathbb{R}^3$. -/
theorem hasGradientAt_lorenz63RunningCost (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (lorenz63RunningCost ρ) (WithLp.toLp 2 ![ρ * min (x 0) 0, 0, 0]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1d : HasDerivAt (fun s ↦ ρ * hingeHalfSq s) (ρ * min (x 0) 0) (x 0) :=
    (hasDerivAt_hingeHalfSq (x 0)).const_mul ρ
  have hcomp := h1d.comp_hasFDerivAt x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (0 : Fin 3))
  have hfun : ((fun s ↦ ρ * hingeHalfSq s) ∘ fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) =
      lorenz63RunningCost ρ := by
    ext z
    simp [lorenz63RunningCost_apply, hingeHalfSq]
    ring
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- Gradient formula for `lorenz63RunningCost`. -/
@[simp]
theorem gradient_lorenz63RunningCost (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    gradient (lorenz63RunningCost ρ) x = WithLp.toLp 2 ![ρ * min (x 0) 0, 0, 0] := by
  exact (hasGradientAt_lorenz63RunningCost ρ x).gradient

/-- Sharpness of `C¹` regularity: for `ρ ≠ 0`, `lorenz63RunningCost ρ` is not `C²` at the
origin `0 ∈ ℝ³` due to the piecewise-linear kink in its gradient across `x 0 = 0`. -/
theorem not_contDiffAt_two_lorenz63RunningCost_zero {ρ : ℝ} (hρ : ρ ≠ 0) :
    ¬ ContDiffAt ℝ 2 (lorenz63RunningCost ρ) 0 := by
  intro h2
  let ι : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  have hι0 : ι 0 = 0 := map_zero ι
  have hcomp : ContDiffAt ℝ 2 ((lorenz63RunningCost ρ) ∘ ι) 0 :=
    ContDiffAt.comp 0 (by simpa [hι0] using h2) ι.contDiff.contDiffAt
  have hfun : (lorenz63RunningCost ρ) ∘ ι = fun t : ℝ ↦ ρ * hingeHalfSq t := by
    ext t
    simp [ι, lorenz63RunningCost_apply, hingeHalfSq, EuclideanSpace.single]
    ring
  rw [hfun] at hcomp
  have hd1 : ContDiffAt ℝ 1 (deriv (fun t : ℝ ↦ ρ * hingeHalfSq t)) 0 :=
    hcomp.derivWithin (m := 1) le_rfl
  have hderiv_eq : deriv (fun t : ℝ ↦ ρ * hingeHalfSq t) = fun t : ℝ ↦ ρ * min t 0 :=
    funext fun t ↦ ((hasDerivAt_hingeHalfSq t).const_mul ρ).deriv
  rw [hderiv_eq] at hd1
  have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ ρ * min t 0) 0 :=
    hd1.differentiableAt one_ne_zero
  have hleft : HasDerivWithinAt (fun t : ℝ ↦ ρ * min t 0) ρ (Iic 0) 0 := by
    have hd_lin : HasDerivWithinAt (fun t : ℝ ↦ ρ * t) ρ (Iic 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ρ).hasDerivWithinAt
    exact hd_lin.congr (fun t ht ↦ by simp [min_eq_left (mem_Iic.mp ht)]) (by simp)
  have hright : HasDerivWithinAt (fun t : ℝ ↦ ρ * min t 0) 0 (Ici 0) 0 := by
    have hd_zero : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Ici 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt
    exact hd_zero.congr (fun t ht ↦ by simp [min_eq_right (mem_Ici.mp ht)]) (by simp)
  have heq1 : deriv (fun t : ℝ ↦ ρ * min t 0) 0 = ρ :=
    (uniqueDiffOn_Iic (0 : ℝ) (0 : ℝ) (mem_Iic.mpr le_rfl)).eq_deriv (Iic 0)
      hdiff.hasDerivAt.hasDerivWithinAt hleft
  have heq2 : deriv (fun t : ℝ ↦ ρ * min t 0) 0 = 0 :=
    (uniqueDiffOn_Ici (0 : ℝ) (0 : ℝ) (mem_Ici.mpr le_rfl)).eq_deriv (Ici 0)
      hdiff.hasDerivAt.hasDerivWithinAt hright
  exact hρ (heq1.symm.trans heq2)

/-! #### Control-threshold half-space barrier analysis for Lorenz-63 -/

/-- Boundary barrier characterization on the hyperplane `x 0 = 0` (`0 ≤ uMax`): there exists an
admissible control `‖u‖ ≤ uMax` making the outward velocity `(lorenz63ControlledDrift σ r b x u) 0`
nonnegative if and only if `-uMax ≤ σ * x 1`. -/
theorem exists_norm_le_and_lorenz63ControlledDrift_zero_nonneg_iff
    {σ r b uMax : ℝ} (huMax : 0 ≤ uMax) {x : EuclideanSpace ℝ (Fin 3)} (hx0 : x 0 = 0) :
    (∃ u : EuclideanSpace ℝ (Fin 1),
        ‖u‖ ≤ uMax ∧ 0 ≤ lorenz63ControlledDrift σ r b x u 0) ↔
      -uMax ≤ σ * x 1 := by
  constructor
  · rintro ⟨u, hu, hvel⟩
    rw [norm_fin_one_le_iff, abs_le] at hu
    have hvel' : 0 ≤ σ * x 1 + u 0 := by
      simpa [hx0] using hvel
    linarith
  · intro hσy
    refine ⟨WithLp.toLp 2 ![uMax], ?_, ?_⟩
    · rw [norm_fin_one_le_iff]
      simp [abs_of_nonneg huMax]
    · rw [lorenz63ControlledDrift_apply]
      simp only [hx0, sub_zero, mul_zero, Fin.isValue, Matrix.cons_val_zero]
      linarith

/-- Positive half-space invariance of `x 0 ≥ 0` along any controlled Lorenz-63 trajectory on
`[0, T]`: if `0 ≤ X 0 0` and `0 ≤ σ * X t 1 + U t 0` for all `t ∈ [0, T]`, then integrating
factor `exp (σ * t)` forces `0 ≤ X t 0` throughout `[0, T]`. -/
theorem lorenz63ControlledDrift_zero_nonneg_of_hasDerivAt
    {σ r b T : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 3)} {U : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt X (lorenz63ControlledDrift σ r b (X t) (U t)) t)
    (h0 : 0 ≤ X 0 0) (hbar : ∀ t ∈ Icc 0 T, 0 ≤ σ * X t 1 + U t 0) :
    ∀ t ∈ Icc 0 T, 0 ≤ X t 0 := by
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  let g : ℝ → ℝ := fun s ↦ Real.exp (σ * s) * X s 0
  have hg_deriv : ∀ s ∈ Icc 0 t,
      HasDerivAt g (Real.exp (σ * s) * (σ * X s 1 + U s 0)) s := by
    intro s hs
    have hXs := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (X s) (0 : Fin 3)).comp_hasDerivAt s
      (hd s (hsub hs))
    have hexp : HasDerivAt (fun τ ↦ Real.exp (σ * τ)) (Real.exp (σ * s) * σ) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul σ).exp
    have hprod := hexp.mul hXs
    change HasDerivAt g _ s at hprod
    refine hprod.congr_deriv ?_
    simp
    ring
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
  have hg_mono : MonotoneOn g (Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hg_cont
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ mul_nonneg (Real.exp_pos _).le (hbar s (hsub (interior_subset hs))))
  have hle : g 0 ≤ g t := hg_mono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  have hg0 : 0 ≤ g 0 := by simpa [g] using h0
  exact nonneg_of_mul_nonneg_right (hg0.trans hle) (Real.exp_pos _)

/-- At `σ = 10` and saturation threshold `uMax = 100`, every state satisfying `|x 1| ≤ 10` admits a
clamped control in `[-100, 100]` enforcing `0 ≤ 10 * x 1 + u 0` (and hence nonnegative outward
velocity on `x 0 = 0`). -/
theorem lorenz63_threshold_100_barrier {x : EuclideanSpace ℝ (Fin 3)} (hx1 : |x 1| ≤ 10) :
    ∃ u₀ : EuclideanSpace ℝ (Fin 1),
      let u := clampedControl1D 100 u₀
      ‖u‖ ≤ 100 ∧ 0 ≤ 10 * x 1 + u 0 ∧
        (x 0 = 0 → 0 ≤ lorenz63ControlledDrift 10 28 (8 / 3) x u 0) := by
  refine ⟨WithLp.toLp 2 ![-10 * x 1], ?_⟩
  have habs : |-10 * x 1| ≤ 100 := by
    rw [abs_mul]
    norm_num
    linarith
  have hclamp : clampedControl1D 100 (WithLp.toLp 2 ![-10 * x 1]) =
      WithLp.toLp 2 ![-10 * x 1] := by
    refine clampedControl1D_eq_self ?_
    rw [norm_fin_one_le_iff]
    exact habs
  rw [hclamp]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_fin_one_le_iff]
    exact habs
  · simp
  · intro hx0
    simp [hx0]

/-- At `σ = 10` and saturation threshold `uMax = 50`, every boundary state with `x 0 = 0` and
`x 1 ∈ (-10, -5)` (in fact every `x 1 < -5`, such as `x 1 = -8`) forces strictly negative velocity
`(lorenz63ControlledDrift 10 28 (8 / 3) x u) 0 < 0` under EVERY control `‖u‖ ≤ 50`. -/
theorem lorenz63_threshold_50_breach {x : EuclideanSpace ℝ (Fin 3)} (hx0 : x 0 = 0)
    (hx1 : x 1 ∈ Ioo (-10 : ℝ) (-5 : ℝ)) {u : EuclideanSpace ℝ (Fin 1)} (hu : ‖u‖ ≤ 50) :
    lorenz63ControlledDrift 10 28 (8 / 3) x u 0 < 0 := by
  rw [norm_fin_one_le_iff, abs_le] at hu
  simp only [lorenz63ControlledDrift_apply, hx0, sub_zero, Fin.isValue, Matrix.cons_val_zero]
  linarith [hx1.2, hu.2]

/-! ### Section 5.2: Controlled damped inverted pendulum -/

/-- Uncontrolled damped inverted pendulum drift $b(\theta, v) = (v, -\sin\theta - \sigma v)^\top$
on $\mathbb{R}^2$. -/
def pendulumDrift (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, -Real.sin (x 0) - σ * x 1]

/-- Definitional unfolding of `pendulumDrift`. -/
theorem pendulumDrift_def (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumDrift σ x = WithLp.toLp 2 ![x 1, -Real.sin (x 0) - σ * x 1] := by
  rfl

@[simp, grind =]
theorem pendulumDrift_apply (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    pendulumDrift σ x i = ![x 1, -Real.sin (x 0) - σ * x 1] i := by
  rfl

/-- Position-dependent control matrix $G(\theta, v) = (0, \cos\theta)^\top \in
\mathbb{R}^{2 \times 1}$ of the inverted pendulum. -/
def pendulumControlMat (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 0 else Real.cos (x 0)

/-- Definitional unfolding of `pendulumControlMat`. -/
theorem pendulumControlMat_def (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumControlMat x =
      Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then 0 else Real.cos (x 0) := by
  rfl

@[simp, grind =]
theorem pendulumControlMat_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) (j : Fin 1) :
    pendulumControlMat x i j = if i = 0 then 0 else Real.cos (x 0) := by
  rfl

/-- Controlled damped inverted pendulum drift
$b(\theta, v) + G(\theta, v) u = (v, -\sin\theta - \sigma v + \cos(\theta) u_0)^\top$ on
$\mathbb{R}^2$. -/
def pendulumControlledDrift (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  pendulumDrift σ x + Matrix.toEuclideanLin (pendulumControlMat x) u

/-- Definitional unfolding of `pendulumControlledDrift`. -/
theorem pendulumControlledDrift_def (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    pendulumControlledDrift σ x u =
      pendulumDrift σ x + Matrix.toEuclideanLin (pendulumControlMat x) u := by
  rfl

@[simp, grind =]
theorem pendulumControlledDrift_apply (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    pendulumControlledDrift σ x u i =
      ![x 1, -Real.sin (x 0) - σ * x 1 + Real.cos (x 0) * u 0] i := by
  fin_cases i <;>
    simp [pendulumControlledDrift, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]

/-- Quadratic running cost $c(\theta, v) = \frac{\rho}{2}((\theta - \pi)^2 + v^2)$ penalizing
deviation from the upright equilibrium $(\pi, 0)^\top$. -/
def pendulumRunningCost (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (ρ / 2) * ((x 0 - Real.pi) ^ 2 + (x 1) ^ 2)

/-- Definitional unfolding of `pendulumRunningCost`. -/
theorem pendulumRunningCost_def (ρ : ℝ) :
    pendulumRunningCost ρ = fun x ↦ (ρ / 2) * ((x 0 - Real.pi) ^ 2 + (x 1) ^ 2) := by
  rfl

@[simp, grind =]
theorem pendulumRunningCost_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumRunningCost ρ x = (ρ / 2) * ((x 0 - Real.pi) ^ 2 + (x 1) ^ 2) := by
  rfl

/-- Observation matrix $H = (1, 0) \in \mathbb{R}^{1 \times 2}$ extracting the angle coordinate
$\theta$ of the inverted pendulum. -/
def pendulumObsMat : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Definitional unfolding of `pendulumObsMat`. -/
theorem pendulumObsMat_def :
    pendulumObsMat = Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem pendulumObsMat_apply (i : Fin 1) (j : Fin 2) :
    pendulumObsMat i j = if j = 0 then 1 else 0 := by
  rfl

/-- Applying `pendulumObsMat` projects `x = (θ, v)` to `(θ)`. -/
@[simp]
theorem toEuclideanLin_pendulumObsMat_apply (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin pendulumObsMat x = WithLp.toLp 2 ![x 0] := by
  ext i
  fin_cases i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Downward stable equilibrium $x_{\mathrm{s}} = (0, 0)^\top$ of the uncontrolled damped
pendulum. -/
def pendulumStableEq : EuclideanSpace ℝ (Fin 2) :=
  0

/-- Definitional unfolding of `pendulumStableEq`. -/
theorem pendulumStableEq_def : pendulumStableEq = 0 := by
  rfl

@[simp, grind =]
theorem pendulumStableEq_apply (i : Fin 2) : pendulumStableEq i = 0 := by
  rfl

/-- Upright unstable equilibrium $(\pi, 0)^\top$ of the uncontrolled pendulum. -/
def pendulumUnstableEq : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.pi, 0]

/-- Definitional unfolding of `pendulumUnstableEq`. -/
theorem pendulumUnstableEq_def : pendulumUnstableEq = WithLp.toLp 2 ![Real.pi, 0] := by
  rfl

@[simp, grind =]
theorem pendulumUnstableEq_apply (i : Fin 2) : pendulumUnstableEq i = ![Real.pi, 0] i := by
  rfl

/-- Mechanical energy $E(\theta, v) = \frac{1}{2} v^2 + (1 - \cos\theta)$ of the pendulum relative
to the downward equilibrium $(0, 0)^\top$. -/
def pendulumMechEnergy (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (x 1) ^ 2 + (1 - Real.cos (x 0))

/-- Definitional unfolding of `pendulumMechEnergy`. -/
theorem pendulumMechEnergy_def :
    pendulumMechEnergy = fun x ↦ (1 / 2 : ℝ) * (x 1) ^ 2 + (1 - Real.cos (x 0)) := by
  rfl

@[simp, grind =]
theorem pendulumMechEnergy_apply (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumMechEnergy x = (1 / 2 : ℝ) * (x 1) ^ 2 + (1 - Real.cos (x 0)) := by
  rfl

/-! #### Smoothness, Jacobian, and state-dependent control coupling -/

/-- Smoothness (`C^ω`, hence `C^∞`) of the uncontrolled damped inverted pendulum drift. -/
theorem contDiff_pendulumDrift (σ : ℝ) : ContDiff ℝ ⊤ (pendulumDrift σ) := by
  refine (contDiff_piLp 2).2 fun i ↦ ?_
  fin_cases i
  · change ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
    exact contDiff_piLp_apply 2
  · change ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ -Real.sin (x 0) - σ * x 1)
    exact (Real.contDiff_sin.comp (contDiff_piLp_apply 2)).neg.sub
      (contDiff_const.mul (contDiff_piLp_apply 2))

/-- Smoothness (`C^ω`, hence `C^∞`) of the controlled pendulum drift in the state variable. -/
theorem contDiff_pendulumControlledDrift (σ : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    ContDiff ℝ ⊤ (fun x ↦ pendulumControlledDrift σ x u) := by
  refine (contDiff_piLp 2).2 fun i ↦ ?_
  simp_rw [pendulumControlledDrift_apply]
  fin_cases i
  · change ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
    exact contDiff_piLp_apply 2
  · change ContDiff ℝ ⊤
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ -Real.sin (x 0) - σ * x 1 + Real.cos (x 0) * u 0)
    exact ((Real.contDiff_sin.comp (contDiff_piLp_apply 2)).neg.sub
      (contDiff_const.mul (contDiff_piLp_apply 2))).add
      ((Real.contDiff_cos.comp (contDiff_piLp_apply 2)).mul contDiff_const)

/-- Jacobian matrix $D b(\theta, v) = \begin{pmatrix} 0 & 1 \\ -\cos\theta & -\sigma \end{pmatrix}$
of the uncontrolled damped pendulum drift. -/
def pendulumJacobian (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-Real.cos (x 0), -σ]]

/-- Definitional unfolding of `pendulumJacobian`. -/
theorem pendulumJacobian_def (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumJacobian σ x = Matrix.of ![![0, 1], ![-Real.cos (x 0), -σ]] := by
  rfl

@[simp, grind =]
theorem pendulumJacobian_apply (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    pendulumJacobian σ x i j = ![![0, 1], ![-Real.cos (x 0), -σ]] i j := by
  rfl

/-- Exact Fréchet derivative of `pendulumDrift` represented by
`pendulumJacobian`. -/
theorem hasFDerivAt_pendulumDrift (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (pendulumDrift σ)
      (Matrix.toEuclideanLin (pendulumJacobian σ x)).toContinuousLinearMap x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
  intro i
  rw [hasFDerivWithinAt_univ]
  have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (0 : Fin 2)
  have hp1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (1 : Fin 2)
  fin_cases i
  · change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) _ x
    refine hp1.congr_fderiv ?_
    ext v
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -Real.sin (z 0) - σ * z 1) _ x
    have hsin := (Real.hasDerivAt_sin (x := x 0)).comp_hasFDerivAt x hp0
    have hcomb := hsin.neg.sub (hp1.const_mul σ)
    change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -Real.sin (z 0) - σ * z 1) _ x at hcomb
    refine hcomb.congr_fderiv ?_
    ext v
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- `pendulumJacobian` represents `fderiv ℝ (pendulumDrift σ) x` on every tangent
vector. -/
theorem toEuclideanLin_pendulumJacobian_eq_fderiv (σ : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin (pendulumJacobian σ x) v = fderiv ℝ (pendulumDrift σ) x v := by
  rw [(hasFDerivAt_pendulumDrift σ x).fderiv]
  rfl

/-- Exact state Fréchet derivative of the position-dependent control vector field
$z \mapsto G(z) u$:
$D_x(G(\cdot) u)(x)(\delta x) = (0, -u_0 \sin(x_0) \delta x_0)^\top$. -/
theorem fderiv_pendulumControlMat_apply (u : EuclideanSpace ℝ (Fin 1))
    (x dx : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z ↦ Matrix.toEuclideanLin (pendulumControlMat z) u) x dx =
      WithLp.toLp 2 ![0, -(u 0) * Real.sin (x 0) * dx 0] := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin (Matrix.of ![![0, 0], ![-(u 0) * Real.sin (x 0), 0]] :
      Matrix (Fin 2) (Fin 2) ℝ)).toContinuousLinearMap
  have hd : HasFDerivAt (fun z ↦ Matrix.toEuclideanLin (pendulumControlMat z) u) L x := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
    intro i
    rw [hasFDerivWithinAt_univ]
    have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (0 : Fin 2)
    fin_cases i
    · change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
          (Matrix.toEuclideanLin (pendulumControlMat z) u) 0) _ x
      have h0 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
          (Matrix.toEuclideanLin (pendulumControlMat z) u) 0) = fun _ ↦ 0 := by
        ext z
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [h0]
      refine (hasFDerivAt_const (0 : ℝ) x).congr_fderiv ?_
      ext v
      simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    · change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
          (Matrix.toEuclideanLin (pendulumControlMat z) u) 1) _ x
      have h1 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
          (Matrix.toEuclideanLin (pendulumControlMat z) u) 1) =
          fun z ↦ Real.cos (z 0) * u 0 := by
        ext z
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [h1]
      have hcos := (Real.hasDerivAt_cos (x := x 0)).comp_hasFDerivAt x hp0
      have hmul := hcos.mul_const (u 0)
      change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (z 0) * u 0) _ x at hmul
      refine hmul.congr_fderiv ?_
      ext v
      simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
      ring
  rw [hd.fderiv]
  refine fin_two_ext ?_ ?_ <;>
    simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

/-- Non-vanishing state derivative of `G(x) u` whenever `u 0 ≠ 0` and `Real.sin (x 0) ≠ 0`
(for example at `x 0 = π / 2`), confirming genuine state-dependent control coupling. -/
theorem fderiv_pendulumControlMat_ne_zero {u : EuclideanSpace ℝ (Fin 1)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : u 0 ≠ 0) (hx : Real.sin (x 0) ≠ 0) :
    fderiv ℝ (fun z ↦ Matrix.toEuclideanLin (pendulumControlMat z) u) x ≠ 0 := by
  intro h0
  have happ : (fderiv ℝ (fun z ↦ Matrix.toEuclideanLin (pendulumControlMat z) u) x
      (EuclideanSpace.single 0 1)) 1 = 0 := by
    rw [h0]
    rfl
  have he1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by
    simp [EuclideanSpace.single]
  rw [fderiv_pendulumControlMat_apply, he1] at happ
  simp only [Fin.isValue, Matrix.cons_val_one, mul_one] at happ
  exact mul_ne_zero (neg_ne_zero.mpr hu) hx happ

/-! #### Global Lipschitzness and global ODE flow on `ℝ` -/

/-- Explicit global Lipschitz constant `2 + |σ| + ‖u‖` for the controlled pendulum drift on
`EuclideanSpace ℝ (Fin 2)`. -/
def pendulumLipschitzConst (σ : ℝ) (u : EuclideanSpace ℝ (Fin 1)) : ℝ≥0 :=
  (2 + |σ| + ‖u‖).toNNReal

/-- Definitional unfolding of `pendulumLipschitzConst`. -/
theorem pendulumLipschitzConst_def (σ : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    pendulumLipschitzConst σ u = (2 + |σ| + ‖u‖).toNNReal := by
  rfl

@[simp, grind =]
theorem pendulumLipschitzConst_apply (σ : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    (pendulumLipschitzConst σ u : ℝ) = 2 + |σ| + ‖u‖ := by
  exact Real.coe_toNNReal _ (by positivity)

/-- For fixed `σ` and control `u`, `x ↦ pendulumControlledDrift σ x u` is globally Lipschitz on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_pendulumControlledDrift (σ : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    LipschitzWith (pendulumLipschitzConst σ u) (fun x ↦ pendulumControlledDrift σ x u) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [pendulumLipschitzConst_apply, dist_eq_norm, dist_eq_norm]
  have hc0 : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hc1 : |x 1 - y 1| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
  have hsin : |Real.sin (x 0) - Real.sin (y 0)| ≤ ‖x - y‖ :=
    (Real.abs_sin_sub_sin_le _ _).trans hc0
  have hcos : |Real.cos (x 0) - Real.cos (y 0)| ≤ ‖x - y‖ :=
    (Real.abs_cos_sub_cos_le _ _).trans hc0
  let d := pendulumControlledDrift σ x u - pendulumControlledDrift σ y u
  have hd0 : |d 0| ≤ ‖x - y‖ := by
    simpa [d] using hc1
  have hd1 : |d 1| ≤ (1 + |σ| + ‖u‖) * ‖x - y‖ := by
    have heq : d 1 = (-(Real.sin (x 0) - Real.sin (y 0)) + (-σ * (x 1 - y 1))) +
        (Real.cos (x 0) - Real.cos (y 0)) * u 0 := by
      simp [d]
      ring
    rw [heq]
    have htri1 := abs_add_le (-(Real.sin (x 0) - Real.sin (y 0)) + (-σ * (x 1 - y 1)))
      ((Real.cos (x 0) - Real.cos (y 0)) * u 0)
    have htri2 : |-(Real.sin (x 0) - Real.sin (y 0)) + (-σ * (x 1 - y 1))| ≤
        |Real.sin (x 0) - Real.sin (y 0)| + |σ| * |x 1 - y 1| := by
      calc |-(Real.sin (x 0) - Real.sin (y 0)) + (-σ * (x 1 - y 1))|
          ≤ |-(Real.sin (x 0) - Real.sin (y 0))| + |-σ * (x 1 - y 1)| := abs_add_le _ _
        _ = |Real.sin (x 0) - Real.sin (y 0)| + |σ| * |x 1 - y 1| := by
          rw [abs_neg, abs_mul, abs_neg]
    have hmul_σ : |σ| * |x 1 - y 1| ≤ |σ| * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left hc1 (abs_nonneg σ)
    have hmul_u : |(Real.cos (x 0) - Real.cos (y 0)) * u 0| ≤ ‖u‖ * ‖x - y‖ := by
      rw [abs_mul, ← norm_fin_one_eq u, mul_comm]
      exact mul_le_mul_of_nonneg_left hcos (norm_nonneg u)
    linarith
  have hnorm_le : ‖d‖ ≤ |d 0| + |d 1| := by
    rw [← sq_le_sq₀ (norm_nonneg d) (by positivity), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    have hnn : 0 ≤ |d 0| * |d 1| := by positivity
    nlinarith [sq_abs (d 0), sq_abs (d 1)]
  calc ‖d‖ ≤ |d 0| + |d 1| := hnorm_le
    _ ≤ ‖x - y‖ + (1 + |σ| + ‖u‖) * ‖x - y‖ := add_le_add hd0 hd1
    _ = (2 + |σ| + ‖u‖) * ‖x - y‖ := by ring

/-- Global smooth flow on $\mathbb{R}^2$ of the controlled damped inverted pendulum under constant
control input $u \in \mathbb{R}^1$, constructed via `TauCeti.flowOfLipschitz`. -/
def pendulumControlledFlow (σ : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    Flow ℝ (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.flowOfLipschitz (fun x ↦ pendulumControlledDrift σ x u)
    (lipschitzWith_pendulumControlledDrift σ u)

/-- Definitional unfolding of `pendulumControlledFlow`. -/
theorem pendulumControlledFlow_def (σ : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    pendulumControlledFlow σ u =
      TauCeti.flowOfLipschitz (fun x ↦ pendulumControlledDrift σ x u)
        (lipschitzWith_pendulumControlledDrift σ u) := by
  rfl

@[simp, grind =]
theorem pendulumControlledFlow_apply (σ : ℝ) (u : EuclideanSpace ℝ (Fin 1)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumControlledFlow σ u t x =
      TauCeti.flowOfLipschitz (fun z ↦ pendulumControlledDrift σ z u)
        (lipschitzWith_pendulumControlledDrift σ u) t x := by
  rfl

/-- Every orbit of `pendulumControlledFlow σ u` solves the controlled pendulum ODE on all
of `ℝ`. -/
theorem hasDerivAt_pendulumControlledFlow (σ : ℝ) (u : EuclideanSpace ℝ (Fin 1))
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ pendulumControlledFlow σ u s x₀)
      (pendulumControlledDrift σ (pendulumControlledFlow σ u t x₀) u) t := by
  exact TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_pendulumControlledDrift σ u) x₀ t

/-- Global uniqueness: every global trajectory solving the controlled pendulum ODE on `ℝ` coincides
with the orbit of `pendulumControlledFlow σ u` through its initial state. -/
theorem eq_pendulumControlledFlow {σ : ℝ} {u : EuclideanSpace ℝ (Fin 1)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t, HasDerivAt γ (pendulumControlledDrift σ (γ t) u) t) (t : ℝ) :
    γ t = pendulumControlledFlow σ u t (γ 0) := by
  exact TauCeti.eq_flowOfLipschitz (lipschitzWith_pendulumControlledDrift σ u) hγ t

/-- Joint `C^(n + 1)` smoothness in `(t, x)` of `pendulumControlledFlow σ u` for every
`n : ℕ`. -/
theorem contDiff_pendulumControlledFlow (n : ℕ) (σ : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    ContDiff ℝ (n + 1) (Function.uncurry (pendulumControlledFlow σ u)) := by
  exact TauCeti.contDiff_flowOfLipschitz n (fun x ↦ pendulumControlledDrift σ x u)
    (lipschitzWith_pendulumControlledDrift σ u)
    ((contDiff_pendulumControlledDrift σ u).of_le le_top)

/-! #### Uncontrolled equilibria, Lyapunov dissipation, and unstable upright eigenpair -/

/-- `pendulumStableEq = (0, 0)` is an equilibrium of `pendulumDrift σ`. -/
@[simp]
theorem pendulumDrift_pendulumStableEq (σ : ℝ) :
    pendulumDrift σ pendulumStableEq = 0 := by
  refine fin_two_ext ?_ ?_ <;> simp

/-- `pendulumUnstableEq = (π, 0)` is an equilibrium of `pendulumDrift σ`. -/
@[simp]
theorem pendulumDrift_pendulumUnstableEq (σ : ℝ) :
    pendulumDrift σ pendulumUnstableEq = 0 := by
  refine fin_two_ext ?_ ?_ <;> simp

/-- At the downward equilibrium `(0, 0)` for `0 < σ`, `pendulumJacobian σ pendulumStableEq` is
strictly Hurwitz (`trace = -σ < 0` and `det = 1 > 0`). -/
theorem trace_and_det_pendulumJacobian_stableEq {σ : ℝ} (hσ : 0 < σ) :
    (pendulumJacobian σ pendulumStableEq).trace = -σ ∧
      (pendulumJacobian σ pendulumStableEq).trace < 0 ∧
      (pendulumJacobian σ pendulumStableEq).det = 1 ∧
      0 < (pendulumJacobian σ pendulumStableEq).det := by
  have htr : (pendulumJacobian σ pendulumStableEq).trace = -σ := by
    simp [Matrix.trace_fin_two]
  have hdet : (pendulumJacobian σ pendulumStableEq).det = 1 := by
    simp [Matrix.det_fin_two]
  exact ⟨htr, by linarith, hdet, by linarith⟩

/-- At the critical damping value `σ = 2`, `pendulumJacobian 2 pendulumStableEq` has a double
Hurwitz eigenvalue `-1 < 0`, satisfying `(J + I)^2 = 0`. -/
theorem pendulumJacobian_two_stableEq_add_one_sq :
    (pendulumJacobian 2 pendulumStableEq + 1) ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Nonnegativity of `pendulumMechEnergy` on all of `ℝ²`, vanishing at `(0, 0)`. -/
theorem pendulumMechEnergy_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ pendulumMechEnergy x ∧ pendulumMechEnergy pendulumStableEq = 0 := by
  refine ⟨?_, by simp⟩
  rw [pendulumMechEnergy_apply]
  have hcos : Real.cos (x 0) ≤ 1 := Real.cos_le_one (x 0)
  have hsq : 0 ≤ (1 / 2 : ℝ) * (x 1) ^ 2 := by positivity
  linarith

/-- Lyapunov energy dissipation: along any trajectory solving the uncontrolled damped pendulum ODE
`X'(t) = pendulumDrift σ (X t)`, the mechanical energy satisfies
`d/dt E(X(t)) = -σ (X(t)_1)^2` (which is `≤ 0` for `0 ≤ σ`). -/
theorem hasDerivAt_pendulumMechEnergy_comp {σ t : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hX : HasDerivAt X (pendulumDrift σ (X t)) t) :
    HasDerivAt (fun s ↦ pendulumMechEnergy (X s)) (-σ * (X t 1) ^ 2) t := by
  have hX0 := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (X t) (0 : Fin 2)).comp_hasDerivAt t hX
  have hX1 := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (X t) (1 : Fin 2)).comp_hasDerivAt t hX
  have hkin := ((hX1.pow 2).const_mul (1 / 2 : ℝ))
  have hpot := (hasDerivAt_const t (1 : ℝ)).sub
    (HasDerivAt.comp t (Real.hasDerivAt_cos (x := X t 0)) hX0)
  have hsum := hkin.add hpot
  change HasDerivAt (fun s ↦ pendulumMechEnergy (X s)) _ t at hsum
  refine hsum.congr_deriv ?_
  simp
  ring

/-- At the upright equilibrium `(π, 0)`, `det (pendulumJacobian σ pendulumUnstableEq) = -1 < 0`
for every damping coefficient `σ : ℝ`. -/
theorem det_pendulumJacobian_unstableEq (σ : ℝ) :
    (pendulumJacobian σ pendulumUnstableEq).det = -1 ∧
      (pendulumJacobian σ pendulumUnstableEq).det < 0 := by
  have hdet : (pendulumJacobian σ pendulumUnstableEq).det = -1 := by
    simp [Matrix.det_fin_two]
  exact ⟨hdet, by linarith⟩

/-- Strictly positive unstable real eigenvalue
$\lambda_+(\sigma) = \frac{-\sigma + \sqrt{\sigma^2 + 4}}{2}$ of `pendulumJacobian` at `(π, 0)`. -/
def pendulumUnstableEigval (σ : ℝ) : ℝ :=
  (-σ + Real.sqrt (σ ^ 2 + 4)) / 2

/-- Definitional unfolding of `pendulumUnstableEigval`. -/
theorem pendulumUnstableEigval_def (σ : ℝ) :
    pendulumUnstableEigval σ = (-σ + Real.sqrt (σ ^ 2 + 4)) / 2 := by
  rfl

@[simp, grind =]
theorem pendulumUnstableEigval_apply (σ : ℝ) :
    pendulumUnstableEigval σ = (-σ + Real.sqrt (σ ^ 2 + 4)) / 2 := by
  rfl

/-- For every `σ : ℝ`, `pendulumUnstableEigval σ > 0`, and at `σ = 2` it equals
`√2 - 1 > 0`. -/
theorem pendulumUnstableEigval_pos (σ : ℝ) :
    0 < pendulumUnstableEigval σ ∧ pendulumUnstableEigval 2 = Real.sqrt 2 - 1 := by
  refine ⟨?_, ?_⟩
  · rw [pendulumUnstableEigval_apply]
    have habs : σ ≤ |σ| := le_abs_self σ
    have hlt : |σ| < Real.sqrt (σ ^ 2 + 4) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg σ) (by linarith)
    linarith
  · rw [pendulumUnstableEigval_apply]
    have h8 : Real.sqrt (2 ^ 2 + 4) = 2 * Real.sqrt 2 := by
      rw [show (2 : ℝ) ^ 2 + 4 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    rw [h8]
    ring

/-- Explicit unstable eigenpair of `pendulumJacobian σ pendulumUnstableEq` with eigenvalue
`pendulumUnstableEigval σ > 0`. -/
theorem exists_unstable_eigenpair_pendulumJacobian (σ : ℝ) :
    0 < pendulumUnstableEigval σ ∧
      ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧
        Matrix.toEuclideanLin (pendulumJacobian σ pendulumUnstableEq) v =
          pendulumUnstableEigval σ • v := by
  set lam := pendulumUnstableEigval σ with hlam
  refine ⟨(pendulumUnstableEigval_pos σ).1, ⟨WithLp.toLp 2 ![1, lam], ?_, ?_⟩⟩
  · intro hv
    have h0 : (1 : ℝ) = 0 := by simpa using congrArg (fun w ↦ w 0) hv
    norm_num at h0
  · have hchar : lam ^ 2 + σ * lam = 1 := by
      rw [hlam, pendulumUnstableEigval_apply]
      nlinarith [Real.sq_sqrt (show 0 ≤ σ ^ 2 + 4 by positivity)]
    refine fin_two_ext ?_ ?_ <;>
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, pendulumJacobian_apply, pendulumUnstableEq_apply, PiLp.smul_apply,
        PiLp.toLp_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.cos_pi]
    · ring
    · nlinarith [hchar]

/-! #### Linear controllability and Hurwitz feedback stabilization at `(π, 0)` -/

/-- Kalman controllability matrix $[B \mid A B] \in \mathbb{R}^{2 \times 2}$ of the linearized
inverted pendulum at `(π, 0)`, with `A = pendulumJacobian σ pendulumUnstableEq` and
`B = pendulumControlMat pendulumUnstableEq`. -/
def pendulumKalmanControllabilityMat (σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if j = 0 then pendulumControlMat pendulumUnstableEq i 0
    else (pendulumJacobian σ pendulumUnstableEq * pendulumControlMat pendulumUnstableEq) i 0

/-- Definitional unfolding of `pendulumKalmanControllabilityMat`. -/
theorem pendulumKalmanControllabilityMat_def (σ : ℝ) :
    pendulumKalmanControllabilityMat σ =
      Matrix.of fun i j ↦
        if j = 0 then pendulumControlMat pendulumUnstableEq i 0
        else (pendulumJacobian σ pendulumUnstableEq *
          pendulumControlMat pendulumUnstableEq) i 0 := by
  rfl

@[simp, grind =]
theorem pendulumKalmanControllabilityMat_apply (σ : ℝ) (i j : Fin 2) :
    pendulumKalmanControllabilityMat σ i j =
      if j = 0 then pendulumControlMat pendulumUnstableEq i 0
      else (pendulumJacobian σ pendulumUnstableEq * pendulumControlMat pendulumUnstableEq) i 0 := by
  rfl

/-- Full Kalman controllability rank at `(π, 0)` for every damping parameter `σ : ℝ`:
`det [B | A B] = -1 ≠ 0`. -/
theorem det_pendulumKalmanControllabilityMat (σ : ℝ) :
    (pendulumKalmanControllabilityMat σ).det = -1 ∧
      (pendulumKalmanControllabilityMat σ).det ≠ 0 := by
  have hdet : (pendulumKalmanControllabilityMat σ).det = -1 := by
    simp [Matrix.det_fin_two, Matrix.mul_apply]
  exact ⟨hdet, by linarith⟩

/-- Linear state-feedback law $u(\theta, v) = (k_1(\theta - \pi) + k_2 v)$ centered at the upright
equilibrium $(\pi, 0)^\top$. -/
def pendulumLinearFeedback (k₁ k₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![k₁ * (x 0 - Real.pi) + k₂ * x 1]

/-- Definitional unfolding of `pendulumLinearFeedback`. -/
theorem pendulumLinearFeedback_def (k₁ k₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumLinearFeedback k₁ k₂ x = WithLp.toLp 2 ![k₁ * (x 0 - Real.pi) + k₂ * x 1] := by
  rfl

@[simp, grind =]
theorem pendulumLinearFeedback_apply (k₁ k₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    pendulumLinearFeedback k₁ k₂ x i = k₁ * (x 0 - Real.pi) + k₂ * x 1 := by
  fin_cases i
  rfl

/-- Closed-loop Jacobian matrix
$A + B K = \begin{pmatrix} 0 & 1 \\ 1 - k_1 & -(\sigma + k_2) \end{pmatrix}$ of the nonlinear
pendulum under `pendulumLinearFeedback k₁ k₂` at `(π, 0)`. -/
def pendulumClosedLoopJacobian (σ k₁ k₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1 - k₁, -(σ + k₂)]]

/-- Definitional unfolding of `pendulumClosedLoopJacobian`. -/
theorem pendulumClosedLoopJacobian_def (σ k₁ k₂ : ℝ) :
    pendulumClosedLoopJacobian σ k₁ k₂ = Matrix.of ![![0, 1], ![1 - k₁, -(σ + k₂)]] := by
  rfl

@[simp, grind =]
theorem pendulumClosedLoopJacobian_apply (σ k₁ k₂ : ℝ) (i j : Fin 2) :
    pendulumClosedLoopJacobian σ k₁ k₂ i j = ![![0, 1], ![1 - k₁, -(σ + k₂)]] i j := by
  rfl

/-- `pendulumClosedLoopJacobian` coincides with `A + B K` AND gives the exact Fréchet
derivative of the nonlinear closed-loop vector field
`x ↦ pendulumControlledDrift σ x (pendulumLinearFeedback k₁ k₂ x)` at `(π, 0)`. -/
theorem toEuclideanLin_pendulumClosedLoopJacobian_eq_fderiv (σ k₁ k₂ : ℝ)
    (dx : EuclideanSpace ℝ (Fin 2)) :
    pendulumClosedLoopJacobian σ k₁ k₂ =
        pendulumJacobian σ pendulumUnstableEq +
          pendulumControlMat pendulumUnstableEq * Matrix.of ![![k₁, k₂]] ∧
      Matrix.toEuclideanLin (pendulumClosedLoopJacobian σ k₁ k₂) dx =
        fderiv ℝ (fun x ↦ pendulumControlledDrift σ x (pendulumLinearFeedback k₁ k₂ x))
          pendulumUnstableEq dx := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring
  · have hd : HasFDerivAt
        (fun x ↦ pendulumControlledDrift σ x (pendulumLinearFeedback k₁ k₂ x))
        (Matrix.toEuclideanLin (pendulumClosedLoopJacobian σ k₁ k₂)).toContinuousLinearMap
        pendulumUnstableEq := by
      rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
      intro i
      rw [hasFDerivWithinAt_univ]
      have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 pendulumUnstableEq (0 : Fin 2)
      have hp1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 pendulumUnstableEq (1 : Fin 2)
      simp_rw [pendulumControlledDrift_apply, pendulumLinearFeedback_apply]
      fin_cases i
      · change HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) _ pendulumUnstableEq
        refine hp1.congr_fderiv ?_
        ext v
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
      · change HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
            -Real.sin (x 0) - σ * x 1 + Real.cos (x 0) * (k₁ * (x 0 - Real.pi) + k₂ * x 1))
            _ pendulumUnstableEq
        have hsin :=
          (Real.hasDerivAt_sin (x := pendulumUnstableEq 0)).comp_hasFDerivAt pendulumUnstableEq hp0
        have hcos :=
          (Real.hasDerivAt_cos (x := pendulumUnstableEq 0)).comp_hasFDerivAt pendulumUnstableEq hp0
        have hfb : HasFDerivAt
            (fun x : EuclideanSpace ℝ (Fin 2) ↦ k₁ * (x 0 - Real.pi) + k₂ * x 1)
            (k₁ • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
              k₂ • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1)
            pendulumUnstableEq := by
          refine (((hp0.sub_const Real.pi).const_mul k₁).add (hp1.const_mul k₂)).congr_fderiv ?_
          ext v
          simp
        have hcomb := (hsin.neg.sub (hp1.const_mul σ)).add (hcos.mul hfb)
        change HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
            -Real.sin (x 0) - σ * x 1 + Real.cos (x 0) * (k₁ * (x 0 - Real.pi) + k₂ * x 1))
            _ pendulumUnstableEq at hcomb
        refine hcomb.congr_fderiv ?_
        ext v
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
        ring
    rw [hd.fderiv]
    rfl

/-- Necessary and sufficient Hurwitz stabilization condition at `(π, 0)`: the closed-loop Jacobian
has strictly negative trace and strictly positive determinant if and only if `1 < k₁` and
`-σ < k₂`. -/
theorem hurwitz_pendulumClosedLoopJacobian_iff (σ k₁ k₂ : ℝ) :
    ((pendulumClosedLoopJacobian σ k₁ k₂).trace < 0 ∧
        0 < (pendulumClosedLoopJacobian σ k₁ k₂).det) ↔
      1 < k₁ ∧ -σ < k₂ := by
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, pendulumClosedLoopJacobian_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> constructor <;> linarith

/-! #### Inverted pendulum running cost regularity, strict convexity, and gradient -/

/-- Exact Euclidean squared-norm identity `pendulumRunningCost ρ x = (ρ / 2) * ‖x - (π, 0)‖^2`. -/
theorem pendulumRunningCost_eq_mul_norm_sub_sq (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumRunningCost ρ x = (ρ / 2) * ‖x - pendulumUnstableEq‖ ^ 2 := by
  rw [pendulumRunningCost_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

/-- Smoothness (`C^ω`, hence `C^∞`) of `pendulumRunningCost ρ`. -/
theorem contDiff_pendulumRunningCost (ρ : ℝ) : ContDiff ℝ ⊤ (pendulumRunningCost ρ) := by
  rw [pendulumRunningCost_def]
  have hp0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := contDiff_piLp_apply 2
  have hp1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := contDiff_piLp_apply 2
  fun_prop

/-- Nonnegativity of `pendulumRunningCost ρ` for `0 ≤ ρ`. -/
theorem pendulumRunningCost_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ pendulumRunningCost ρ x := by
  rw [pendulumRunningCost_apply]
  positivity

/-- For `0 < ρ`, `pendulumRunningCost ρ x = 0` holds if and only if `x` is the target
upright equilibrium `pendulumUnstableEq`. -/
theorem pendulumRunningCost_eq_zero_iff {ρ : ℝ} (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumRunningCost ρ x = 0 ↔ x = pendulumUnstableEq := by
  rw [pendulumRunningCost_eq_mul_norm_sub_sq, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero]
  have hρ2 : ρ / 2 ≠ 0 := by positivity
  simp [hρ2]

/-- For `0 < ρ`, `pendulumRunningCost ρ` is strictly convex on all of `ℝ²`. -/
theorem strictConvexOn_pendulumRunningCost {ρ : ℝ} (hρ : 0 < ρ) :
    StrictConvexOn ℝ univ (pendulumRunningCost ρ) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [pendulumRunningCost_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hdiff_pos : 0 < (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : x 0 - y 0 = 0 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    have h1 : x 1 - y 1 = 0 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    exact hxy (fin_two_ext (sub_eq_zero.mp h0) (sub_eq_zero.mp h1))
  have hid : (a * x 0 + b * y 0 - Real.pi) ^ 2 + (a * x 1 + b * y 1) ^ 2 =
      a * ((x 0 - Real.pi) ^ 2 + (x 1) ^ 2) + b * ((y 0 - Real.pi) ^ 2 + (y 1) ^ 2) -
        a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    ring
  rw [hid]
  have hstrict : 0 < (ρ / 2) * (a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) := by positivity
  linarith

/-- Exact Euclidean gradient $\nabla c(x) = \rho (x - (\pi, 0)^\top)$ of
`pendulumRunningCost`. -/
@[simp]
theorem gradient_pendulumRunningCost (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (pendulumRunningCost ρ) x = ρ • (x - pendulumUnstableEq) := by
  have hfun : pendulumRunningCost ρ =
      (ρ / 2) • fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - pendulumUnstableEq‖ ^ 2 := by
    ext y
    exact pendulumRunningCost_eq_mul_norm_sub_sq ρ y
  rw [hfun, TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
    TauCeti.gradient_norm_sq_sub, smul_smul]
  congr 1
  ring

end Papers.arxiv_2510_00937
