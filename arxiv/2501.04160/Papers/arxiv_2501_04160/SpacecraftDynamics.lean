module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cristian F. Nino, Omkar Sudhir Patil, Christopher D. Petersen, Sean Phillips, and Warren E. Dixon,
"Collaborative Spacecraft Servicing under Partial Feedback using Lyapunov-based Deep Neural
Networks", arXiv:2501.04160 (v1), https://arxiv.org/abs/2501.04160. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_04160.InteractionGraph
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spacecraft Relative Motion Dynamics and Partial Feedback Measurement Model

This module formalizes Sections 3.1–3.3 of `arXiv:2501.04160v1`:

- **Section 3.1–3.2 (Spacecraft Relative Motion Dynamics)**: radar-to-Cartesian coordinate
  map `radarToCartesian` with Euclidean norm invariance `norm_sq_radarToCartesian`, orbital
  distance identity `radarDistanceSq_eq`, control effectiveness matrix `controlEffec`
  (`eq:controlEffec`) and its explicit inverse `controlEffecInv`, nonlinear drift `radarDrift`
  (`eq:drift`), orbital disturbance `radarDisturbance` (`eq:Disturbances`), second-order servicer
  and defunct spacecraft dynamics `ServicerDynamics` (`eq:Dynamics`) and `TargetDynamics`
  (`eq:Target Dynamics`), and boundedness predicates `TargetBounded` (`Assumption 1`) and
  `DisturbanceBounded`.
- **Section 3.3 (Partial Feedback & Synchronization)**: relative neighbor position `relPosMeas`
  (`eq:relative position`), partial target measurement `targetRelMeas` (`eq:measurement model`),
  tracking error `trackingError` (`eq:tracking error`), implementable relative position error
  `relPosError` (`eq: Implementable Position`) and synchronization identity
  `relPosError_eq_synchronization` (`eq:relative position sychronization`), and connectivity /
  trackability assumption `NetworkConnectedAndObserving` (`Assumption 2` + `Definition 1`).

## Main declarations

- `hasDerivAt_euclid_iff`, `hasDerivWithinAt_euclid_iff`
- `radarToCartesian`, `norm_sq_radarToCartesian`, `radarDistanceSq_eq`
- `controlEffec`, `controlEffecInv`, `controlEffec_mul_controlEffecInv`,
  `controlEffecInv_mul_controlEffec`, `radarDrift`, `radarDisturbance`
- `pack6`, `norm_sq_pack6`, `norm_pack6_le_add`, `norm_left_le_pack6`, `norm_right_le_pack6`,
  `contDiff_pack6`
- `ServicerDynamics`, `TargetDynamics`, `TargetBounded`, `DisturbanceBounded`
- `relPosMeas`, `targetRelMeas`, `trackingError`, `relPosError`,
  `relPosError_eq_synchronization`, `NetworkConnectedAndObserving`,
  `NetworkConnectedAndObserving.nonneg_b`,
  `NetworkConnectedAndObserving.interactionMatrix_posDef`

## Source correspondence

- Section 3.1 (`\label{eq:Dynamics}`, `\label{eq:drift}`, `\label{eq:controlEffec}`,
  `\label{eq:Disturbances}`): `radarToCartesian`, `norm_sq_radarToCartesian`,
  `radarDistanceSq_eq`, `controlEffec`, `controlEffecInv`, `radarDrift`, `radarDisturbance`,
  `ServicerDynamics`.
- Section 3.2 (`\label{eq:Target Dynamics}`, `Assumption 1` `\label{targetbounds}`):
  `TargetDynamics`, `TargetBounded`, `DisturbanceBounded`.
- Section 3.3 (`\label{eq:relative position}`, `\label{eq:measurement model}`,
  `\label{eq:tracking error}`, `\label{eq: Implementable Position}`,
  `\label{eq:relative position sychronization}`, `Assumption 2` `\label{thm:connected}`):
  `relPosMeas`, `targetRelMeas`, `trackingError`, `relPosError`,
  `relPosError_eq_synchronization`, `NetworkConnectedAndObserving`.

Because the closed-loop stability analysis requires only `C^1` regularity of the drift functions
`f_0, f_i` and uniform boundedness of the disturbance `\omega`, the stability theorems apply to
arbitrary `C^1` spacecraft dynamics and uniformly bounded disturbances.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_04160

/-! ### 1. Radar Kinematics, Control Effectiveness & Multi-Spacecraft Dynamics -/

section SpacecraftDynamics

/-- Coordinatewise characterization of `HasDerivAt` for curves in `EuclideanSpace ℝ (Fin d)`. -/
theorem hasDerivAt_euclid_iff {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d))
    (f' : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt f f' t ↔ ∀ a : Fin d, HasDerivAt (fun s ↦ f s a) (f' a) t := by
  refine ⟨fun hf a ↦ (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp_hasDerivAt t hf,
    fun h ↦ ?_⟩
  have hpi : HasDerivAt (fun s ↦ fun a : Fin d ↦ f s a) (fun a ↦ f' a) t :=
    (hasFDerivAt_pi.mpr fun a ↦ (h a).hasFDerivAt).hasDerivAt.congr_deriv (by ext a; simp)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t hpi

/-- Coordinatewise characterization of `HasDerivWithinAt` in `EuclideanSpace ℝ (Fin d)`. -/
theorem hasDerivWithinAt_euclid_iff {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d))
    (f' : EuclideanSpace ℝ (Fin d)) (S : Set ℝ) (t : ℝ) :
    HasDerivWithinAt f f' S t ↔ ∀ a : Fin d, HasDerivWithinAt (fun s ↦ f s a) (f' a) S t := by
  refine ⟨fun hf a ↦ (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp_hasDerivWithinAt t hf,
    fun h ↦ ?_⟩
  have hpi : HasDerivWithinAt (fun s ↦ fun a : Fin d ↦ f s a) (fun a ↦ f' a) S t :=
    (hasFDerivWithinAt_pi.mpr fun a ↦ (h a).hasFDerivWithinAt).hasDerivWithinAt.congr_deriv
      (by ext a; simp)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivWithinAt t hpi

/-- Radar-to-Cartesian relative position coordinate map sending `(σ, γ, φ)` (`q 0, q 1, q 2`) to
`[σ cos φ cos γ, σ cos φ sin γ, σ sin φ]` (Section 3.1). -/
noncomputable def radarToCartesian (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 0 * Real.cos (q 2) * Real.cos (q 1),
    q 0 * Real.cos (q 2) * Real.sin (q 1),
    q 0 * Real.sin (q 2)]

@[simp, grind =]
lemma radarToCartesian_zero (q : Fin 3 → ℝ) :
    radarToCartesian q 0 = q 0 * Real.cos (q 2) * Real.cos (q 1) := rfl

@[simp, grind =]
lemma radarToCartesian_one (q : Fin 3 → ℝ) :
    radarToCartesian q 1 = q 0 * Real.cos (q 2) * Real.sin (q 1) := rfl

@[simp, grind =]
lemma radarToCartesian_two (q : Fin 3 → ℝ) :
    radarToCartesian q 2 = q 0 * Real.sin (q 2) := rfl

/-- Euclidean squared-norm preservation under radar coordinates:
`(q^x)^2 + (q^y)^2 + (q^z)^2 = σ^2`. -/
theorem norm_sq_radarToCartesian (q : Fin 3 → ℝ) :
    ∑ a : Fin 3, radarToCartesian q a ^ 2 = q 0 ^ 2 := by
  rw [Fin.sum_univ_three]
  simp only [radarToCartesian_zero, radarToCartesian_one, radarToCartesian_two]
  have h1 : Real.cos (q 1) ^ 2 + Real.sin (q 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (q 1)
  have h2 : Real.cos (q 2) ^ 2 + Real.sin (q 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (q 2)
  calc
    (q 0 * Real.cos (q 2) * Real.cos (q 1)) ^ 2 +
        (q 0 * Real.cos (q 2) * Real.sin (q 1)) ^ 2 + (q 0 * Real.sin (q 2)) ^ 2
        = q 0 ^ 2 * Real.cos (q 2) ^ 2 * (Real.cos (q 1) ^ 2 + Real.sin (q 1) ^ 2) +
            q 0 ^ 2 * Real.sin (q 2) ^ 2 := by ring
    _ = q 0 ^ 2 * (Real.cos (q 2) ^ 2 + Real.sin (q 2) ^ 2) := by rw [h1]; ring
    _ = q 0 ^ 2 := by rw [h2, mul_one]

/-- Squared orbital radius identity linking rectangular Hill-Clohessy-Wiltshire coordinates to
radar range-azimuth-elevation coordinates (`eq:drift` denominator). -/
theorem radarDistanceSq_eq (rOrb : ℝ) (q : Fin 3 → ℝ) :
    (rOrb + radarToCartesian q 0) ^ 2 + radarToCartesian q 1 ^ 2 + radarToCartesian q 2 ^ 2 =
      rOrb ^ 2 + q 0 ^ 2 + 2 * rOrb * q 0 * Real.cos (q 1) * Real.cos (q 2) := by
  have hnorm := norm_sq_radarToCartesian q
  rw [Fin.sum_univ_three] at hnorm
  calc
    (rOrb + radarToCartesian q 0) ^ 2 + radarToCartesian q 1 ^ 2 + radarToCartesian q 2 ^ 2
        = rOrb ^ 2 + 2 * rOrb * radarToCartesian q 0 +
            (radarToCartesian q 0 ^ 2 + radarToCartesian q 1 ^ 2 + radarToCartesian q 2 ^ 2) := by
          ring
    _ = rOrb ^ 2 + 2 * rOrb * (q 0 * Real.cos (q 2) * Real.cos (q 1)) + q 0 ^ 2 := by
          rw [hnorm, radarToCartesian_zero]
    _ = rOrb ^ 2 + q 0 ^ 2 + 2 * rOrb * q 0 * Real.cos (q 1) * Real.cos (q 2) := by ring

/-- Radar control effectiveness matrix `g(q_i) = diag(1, 1/σ_i, 1/σ_i)` (`eq:controlEffec`). -/
noncomputable def controlEffec (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 1 / q 0, 1 / q 0]

/-- Explicit inverse `g(q_i)⁻¹ = diag(1, σ_i, σ_i)` of the radar control effectiveness matrix. -/
def controlEffecInv (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, q 0, q 0]

/-- Right inverse identity `g(q) * g(q)⁻¹ = I_3` whenever range `σ = q 0 ≠ 0`. -/
theorem controlEffec_mul_controlEffecInv {q : Fin 3 → ℝ} (hq : q 0 ≠ 0) :
    controlEffec q * controlEffecInv q = 1 := by
  rw [controlEffec, controlEffecInv, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hq]

/-- Left inverse identity `g(q)⁻¹ * g(q) = I_3` whenever range `σ = q 0 ≠ 0`. -/
theorem controlEffecInv_mul_controlEffec {q : Fin 3 → ℝ} (hq : q 0 ≠ 0) :
    controlEffecInv q * controlEffec q = 1 := by
  rw [controlEffec, controlEffecInv, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hq]

/-- Time derivative `\dot{q}_{cart} = (\dot{q}^x, \dot{q}^y, \dot{q}^z)` of `radarToCartesian`
along radar position `q = (\sigma, \gamma, \phi)` and velocity `\dot{q}` (Section 3.1). -/
noncomputable def radarCartesianVel (q qdot : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![qdot 0 * Real.cos (q 2) * Real.cos (q 1) -
      q 0 * qdot 2 * Real.sin (q 2) * Real.cos (q 1) -
      q 0 * Real.cos (q 2) * qdot 1 * Real.sin (q 1),
    qdot 0 * Real.cos (q 2) * Real.sin (q 1) -
      q 0 * qdot 2 * Real.sin (q 2) * Real.sin (q 1) +
      q 0 * Real.cos (q 2) * qdot 1 * Real.cos (q 1),
    qdot 0 * Real.sin (q 2) + q 0 * qdot 2 * Real.cos (q 2)]

/-- Chain-rule derivative of `radarToCartesian` along a differentiable trajectory `q`. -/
theorem hasDerivAt_radarToCartesian {q : ℝ → Fin 3 → ℝ} {qdot : Fin 3 → ℝ} {t : ℝ}
    (hq : ∀ a : Fin 3, HasDerivAt (fun s ↦ q s a) (qdot a) t) :
    ∀ a : Fin 3,
      HasDerivAt (fun s ↦ radarToCartesian (q s) a) (radarCartesianVel (q t) qdot a) t := by
  intro a
  fin_cases a
  · refine (((hq 0).mul ((hq 2).cos)).mul ((hq 1).cos)).congr_deriv ?_
    simp [radarCartesianVel]
    ring
  · refine (((hq 0).mul ((hq 2).cos)).mul ((hq 1).sin)).congr_deriv ?_
    simp [radarCartesianVel]
    ring
  · refine ((hq 0).mul ((hq 2).sin)).congr_deriv ?_
    simp [radarCartesianVel]
    ring

/-- Radar relative motion drift vector `f_i(q_i, \dot{q}_i)` (`eq:drift`). -/
noncomputable def radarDrift (μ rOrb : ℝ) (P D : Fin 3 → ℝ → ℝ) (q qdot : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  let cart := radarToCartesian q
  let cartDot := radarCartesianVel q qdot
  let denom := (rOrb ^ 2 + q 0 ^ 2 + 2 * rOrb * q 0 * Real.cos (q 1) * Real.cos (q 2)) ^ (3 / 2 : ℝ)
  ![q 0 * qdot 2 ^ 2 - μ * (rOrb * Real.cos (q 1) * Real.cos (q 2) + q 0) / denom +
      (μ / rOrb ^ 2) * Real.cos (q 1) * Real.cos (q 2) + P 0 (cart 0) + D 0 (cartDot 0),
    (μ * (rOrb * Real.sin (q 1) * (Real.cos (q 2))⁻¹)) / (q 0 * denom) +
      (μ / (rOrb ^ 2 * q 0)) * Real.sin (q 1) * (Real.cos (q 2))⁻¹ + P 1 (cart 1) + D 1 (cartDot 1),
    -(2 * qdot 0 * qdot 2) / q 0 - (μ / (rOrb ^ 2 * q 0)) * Real.cos (q 1) * Real.sin (q 2) +
      (μ * rOrb * Real.cos (q 1) * Real.sin (q 2)) / (q 0 * denom) +
      P 2 (cart 2) + D 2 (cartDot 2)]

lemma radarDrift_def (μ rOrb : ℝ) (P D : Fin 3 → ℝ → ℝ) (q qdot : Fin 3 → ℝ) :
    radarDrift μ rOrb P D q qdot =
      let cart := radarToCartesian q
      let cartDot := radarCartesianVel q qdot
      let denom :=
        (rOrb ^ 2 + q 0 ^ 2 + 2 * rOrb * q 0 * Real.cos (q 1) * Real.cos (q 2)) ^ (3 / 2 : ℝ)
      ![q 0 * qdot 2 ^ 2 - μ * (rOrb * Real.cos (q 1) * Real.cos (q 2) + q 0) / denom +
          (μ / rOrb ^ 2) * Real.cos (q 1) * Real.cos (q 2) + P 0 (cart 0) + D 0 (cartDot 0),
        (μ * (rOrb * Real.sin (q 1) * (Real.cos (q 2))⁻¹)) / (q 0 * denom) +
          (μ / (rOrb ^ 2 * q 0)) * Real.sin (q 1) * (Real.cos (q 2))⁻¹ +
          P 1 (cart 1) + D 1 (cartDot 1),
        -(2 * qdot 0 * qdot 2) / q 0 - (μ / (rOrb ^ 2 * q 0)) * Real.cos (q 1) * Real.sin (q 2) +
          (μ * rOrb * Real.cos (q 1) * Real.sin (q 2)) / (q 0 * denom) +
          P 2 (cart 2) + D 2 (cartDot 2)] := rfl

/-- Radar orbital angular-rate disturbance vector `\omega(\tau, \dot{\tau}, q_i, \dot{q}_i)`
(`eq:Disturbances`). -/
noncomputable def radarDisturbance (τ τdot : ℝ) (q qdot : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(τ ^ 2 + 2 * τ * qdot 1 + qdot 1 ^ 2) * q 0 * Real.cos (q 2) ^ 2,
    2 * (τ + qdot 1) * qdot 2 * Real.tan (q 2) - τdot - 2 * (τ + qdot 1) * (qdot 0 / q 0),
    -(1 / 2 : ℝ) * (τ + qdot 1) ^ 2]

/-- Concatenate two 3-vectors `x, y ∈ EuclideanSpace ℝ (Fin 3)` into `EuclideanSpace ℝ (Fin 6)`
(`κ_i = [η_i^T, \hat{ζ}_i^T]^T`, Section 4.1 footnote). -/
def pack6 (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 fun i : Fin 6 ↦
    if h : (i : ℕ) < 3 then x ⟨i, h⟩ else y ⟨(i : ℕ) - 3, by omega⟩

@[simp, grind =]
lemma pack6_apply_castAdd (x y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    pack6 x y (Fin.castAdd 3 i) = x i := by
  simp [pack6, i.isLt]

@[simp, grind =]
lemma pack6_apply_natAdd (x y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    pack6 x y (Fin.natAdd 3 i) = y i := by
  simp [pack6]

lemma pack6_sub (x1 y1 x2 y2 : EuclideanSpace ℝ (Fin 3)) :
    pack6 x1 y1 - pack6 x2 y2 = pack6 (x1 - x2) (y1 - y2) := by
  ext a
  fin_cases a <;> simp [pack6]

/-- Euclidean norm squared of `pack6 x y` equals `‖x‖ ^ 2 + ‖y‖ ^ 2`. -/
theorem norm_sq_pack6 (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖pack6 x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp [pack6]
  ring

/-- Euclidean norm triangle inequality for `pack6 x y`: `‖pack6 x y‖ ≤ ‖x‖ + ‖y‖`. -/
theorem norm_pack6_le_add (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖pack6 x y‖ ≤ ‖x‖ + ‖y‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_pack6, add_sq]
  nlinarith [norm_nonneg x, norm_nonneg y]

/-- First block norm bound `‖x‖ ≤ ‖pack6 x y‖`. -/
theorem norm_left_le_pack6 (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ≤ ‖pack6 x y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_pack6]
  linarith [sq_nonneg ‖y‖]

/-- Second block norm bound `‖y‖ ≤ ‖pack6 x y‖`. -/
theorem norm_right_le_pack6 (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖y‖ ≤ ‖pack6 x y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_pack6]
  linarith [sq_nonneg ‖x‖]

/-- Smoothness of `pack6` in both arguments. -/
theorem contDiff_pack6 {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      pack6 p.1 p.2) := by
  refine (PiLp.contDiff_toLp (p := 2)).comp ?_
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_fst
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_fst
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_fst
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd

/-- Second-order servicer spacecraft dynamics
`\ddot{q}_i = f_i(q_i, \dot{q}_i) + g(q_i) u_i + \omega` at time `t` (`eq:Dynamics`). -/
def ServicerDynamics (f : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (ω : ℝ → EuclideanSpace ℝ (Fin 3))
    (q qdot u : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Prop :=
  HasDerivAt q (qdot t) t ∧
    HasDerivAt qdot (f (pack6 (q t) (qdot t)) + (g (q t)).toEuclideanLin (u t) + ω t) t

/-- Second-order defunct target spacecraft dynamics `\ddot{q}_0 = f_0(q_0, \dot{q}_0)` at time `t`
(`eq:Target Dynamics`). -/
def TargetDynamics (f0 : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Prop :=
  HasDerivAt q0 (q0dot t) t ∧ HasDerivAt q0dot (f0 (pack6 (q0 t) (q0dot t))) t

/-- Assumption 1 (`\label{targetbounds}`): the defunct target spacecraft's position and velocity
remain uniformly bounded by known positive constants `\overline{q}_0, \overline{\dot{q}}_0 > 0`
for all `t ≥ t_0`. -/
def TargetBounded (q0Bar q0DotBar : ℝ) (q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3)) (t0 : ℝ) : Prop :=
  0 < q0Bar ∧ 0 < q0DotBar ∧ ∀ t ≥ t0, ‖q0 t‖ ≤ q0Bar ∧ ‖q0dot t‖ ≤ q0DotBar

/-- Uniform disturbance bound `\Vert \omega(t) \Vert \le \overline{\omega}` for all `t ≥ t_0`
(Section 3.2). -/
def DisturbanceBounded (ωBar : ℝ) (ω : ℝ → EuclideanSpace ℝ (Fin 3)) (t0 : ℝ) : Prop :=
  0 < ωBar ∧ ∀ t ≥ t0, ‖ω t‖ ≤ ωBar

end SpacecraftDynamics

/-! ### 2. Partial Relative Measurements, Tracking Error & Relative Position Error -/

section PartialMeasurements

/-- Relative position measurement `d_{i,j} = q_j - q_i` between neighboring servicers
(`eq:relative position`). -/
def relPosMeas {N : ℕ} (q : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) :
    EuclideanSpace ℝ (Fin 3) :=
  q j - q i

@[simp, grind =]
lemma relPosMeas_def {N : ℕ} (q : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) :
    relPosMeas q i j = q j - q i := rfl

/-- Partial relative target measurement `y_i = C_i (q_0 - q_i) ∈ ℝ^{m_i}`
(`eq:measurement model`). -/
noncomputable def targetRelMeas {m : ℕ} (C : Matrix (Fin m) (Fin 3) ℝ)
    (q0 qi : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin m) :=
  C.toEuclideanLin (q0 - qi)

@[simp, grind =]
lemma targetRelMeas_def {m : ℕ} (C : Matrix (Fin m) (Fin 3) ℝ)
    (q0 qi : EuclideanSpace ℝ (Fin 3)) :
    targetRelMeas C q0 qi = C.toEuclideanLin (q0 - qi) := rfl

/-- Tracking error `e_i = q_0 - q_i` of servicer `i` relative to the defunct spacecraft
(`eq:tracking error`). -/
def trackingError (q0 qi : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  q0 - qi

@[simp, grind =]
lemma trackingError_def (q0 qi : EuclideanSpace ℝ (Fin 3)) :
    trackingError q0 qi = q0 - qi := rfl

/-- Implementable relative position error
`\eta_i = \sum_{j \in \mathcal{N}_i} d_{i,j} + b_i C_i^T y_i` computed from neighbor relative
positions and partial target measurements (`eq: Implementable Position`). -/
noncomputable def relPosError {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (q0 : EuclideanSpace ℝ (Fin 3)) (q : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    EuclideanSpace ℝ (Fin 3) :=
  (∑ j ∈ G.neighborFinset i, relPosMeas q i j) +
    b i • ((C i)ᵀ.toEuclideanLin (targetRelMeas (C i) q0 (q i)))

lemma relPosError_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (q0 : EuclideanSpace ℝ (Fin 3)) (q : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    relPosError G b C q0 q i =
      (∑ j ∈ G.neighborFinset i, relPosMeas q i j) +
        b i • ((C i)ᵀ.toEuclideanLin (targetRelMeas (C i) q0 (q i))) := rfl

/-- Synchronization identity (`eq:relative position sychronization`):
`\eta_i = b_i C_i^T C_i e_i - \sum_{j \in \mathcal{N}_i} (e_j - e_i)` for all `i ∈ V`. -/
theorem relPosError_eq_synchronization {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (q0 : EuclideanSpace ℝ (Fin 3)) (q : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    relPosError G b C q0 q i =
      b i • (((C i)ᵀ * C i).toEuclideanLin (trackingError q0 (q i))) -
        ∑ j ∈ G.neighborFinset i, (trackingError q0 (q j) - trackingError q0 (q i)) := by
  ext a
  simp only [relPosError, relPosMeas, targetRelMeas, trackingError, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hsum_apply : ∀ (s : Finset (Fin N)) (f : Fin N → EuclideanSpace ℝ (Fin 3)),
      (∑ j ∈ s, f j).ofLp a = ∑ j ∈ s, (f j).ofLp a := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [Finset.sum_insert hj, ih]
  rw [hsum_apply, hsum_apply]
  have hdiff : ∀ j : Fin N, (q j - q i).ofLp a = -((q0 - q j).ofLp a - (q0 - q i).ofLp a) :=
    fun j ↦ by simp only [PiLp.sub_apply]; ring
  have hmul : (((C i)ᵀ).mulVec ((C i).mulVec (q0 - q i).ofLp)) a =
      (((C i)ᵀ * C i).mulVec (q0 - q i).ofLp) a := by
    rw [Matrix.mulVec_mulVec]
  simp_rw [hdiff, Finset.sum_neg_distrib, hmul, PiLp.sub_apply]
  ring

/-- Assumption 2 (`\label{thm:connected}`) paired with target trackability (`Definition 1`):
the communication graph `G` is connected, `b_i ∈ {0, 1}` with at least one `b_i = 1`, and the
collective observability matrix has rank `3`. -/
def NetworkConnectedAndObserving {N : ℕ} (G : SimpleGraph (Fin N)) (b : Fin N → ℝ)
    {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) : Prop :=
  G.Connected ∧ (∀ i, b i = 0 ∨ b i = 1) ∧ (∃ i, b i = 1) ∧ IsTrackable b C

lemma NetworkConnectedAndObserving.nonneg_b {N : ℕ} {G : SimpleGraph (Fin N)} {b : Fin N → ℝ}
    {m : Fin N → ℕ} {C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ}
    (hnet : NetworkConnectedAndObserving G b C) (i : Fin N) : 0 ≤ b i := by
  rcases hnet.2.1 i with h0 | h1 <;> linarith

/-- Under `NetworkConnectedAndObserving`, the augmented interaction matrix `\mathcal{H}` is
positive definite (`Lemma 1`). -/
theorem NetworkConnectedAndObserving.interactionMatrix_posDef {N : ℕ} [NeZero N]
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {b : Fin N → ℝ}
    {m : Fin N → ℕ} {C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ}
    (hnet : NetworkConnectedAndObserving G b C) :
    (interactionMatrix G b C).PosDef :=
  Papers.arxiv_2501_04160.interactionMatrix_posDef G hnet.1 hnet.nonneg_b C hnet.2.2.2

end PartialMeasurements

end Papers.arxiv_2501_04160
