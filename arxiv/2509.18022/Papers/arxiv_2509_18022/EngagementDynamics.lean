module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sabyasachi Mondal, Bhaskar Biswas, and Venkatraman Renganathan, "Cooperative missile guidance
design using Distributed Nonlinear Dynamic Inversion", arXiv:2509.18022 (v1),
https://arxiv.org/abs/2509.18022v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2509_18022/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Missile Engagement Dynamics

Formalization of the planar missile equations of motion, polar engagement kinematics, rotated
acceleration input transformation, and four-dimensional control-affine state-space model from
Sabyasachi Mondal, Bhaskar Biswas, and Venkatraman Renganathan, *Cooperative missile guidance
design using Distributed Nonlinear Dynamic Inversion* (`arXiv:2509.18022v1`), proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2509_18022.IsMissileTrajectoryAt`,
  `Papers.arxiv_2509_18022.IsPolarEngagementAt`,
  `Papers.arxiv_2509_18022.polar_engagement_kinematics`,
  `Papers.arxiv_2509_18022.cartesian_kinematics_of_polar_engagement`:
  planar missile dynamics and equivalence between Cartesian and polar engagement kinematics.
- `Papers.arxiv_2509_18022.engagementControlRot`,
  `Papers.arxiv_2509_18022.engagementControlRot_zero`,
  `Papers.arxiv_2509_18022.engagementControlRot_add`,
  `Papers.arxiv_2509_18022.det_engagementControlRot`,
  `Papers.arxiv_2509_18022.isUnit_engagementControlRot`,
  `Papers.arxiv_2509_18022.engagementControlRot_mul_neg`,
  `Papers.arxiv_2509_18022.engagementControlRot_inv`,
  `Papers.arxiv_2509_18022.engagementControlRot_transpose`,
  `Papers.arxiv_2509_18022.engagementControlRot_mem_orthogonalGroup`,
  `Papers.arxiv_2509_18022.engagementControlRot_inv_mulVec`,
  `Papers.arxiv_2509_18022.hasDerivAt_rangeRate_and_losRate_engagement`:
  rotated control input map, its one-parameter subgroup law, orthogonality and inverse, and exact
  second-order range and line-of-sight dynamics.
- `Papers.arxiv_2509_18022.counterexample_literal_dyn5`: concrete smooth approaching trajectory
  disproving the sign `+ u_{i_1}` printed in the literal range-acceleration equation.
- `Papers.arxiv_2509_18022.engagementDrift`,
  `Papers.arxiv_2509_18022.engagementInputMatrix`,
  `Papers.arxiv_2509_18022.engagement_stateSpace_eq`,
  `Papers.arxiv_2509_18022.engagementDriftLiteral`,
  `Papers.arxiv_2509_18022.engagementDriftLiteral_add_input_ne`,
  `Papers.arxiv_2509_18022.counterexample_literal_drift`:
  four-dimensional control-affine state-space representation and discrepancy of the literal
  drift vector that duplicates the control terms.

## Source correspondence

- Section 3 (`\eqref{dyn3}`–`\eqref{kin2}`):
  `Papers.arxiv_2509_18022.IsMissileTrajectoryAt`.
- Section 5 (`\eqref{dyn1}`–`\eqref{dyn2}`):
  `Papers.arxiv_2509_18022.IsPolarEngagementAt`,
  `Papers.arxiv_2509_18022.polar_engagement_kinematics`,
  `Papers.arxiv_2509_18022.cartesian_kinematics_of_polar_engagement`.
- Section 5 (`\eqref{dyn5}`–`\eqref{dyn6}` and rotated acceleration map):
  `Papers.arxiv_2509_18022.engagementControlRot`,
  `Papers.arxiv_2509_18022.engagementControlRot_inv_mulVec`,
  `Papers.arxiv_2509_18022.hasDerivAt_rangeRate_and_losRate_engagement`,
  `Papers.arxiv_2509_18022.counterexample_literal_dyn5`.
- Section 5 (`\eqref{ss1}`–`\eqref{ss4}` and control-affine split):
  `Papers.arxiv_2509_18022.engagementDrift`,
  `Papers.arxiv_2509_18022.engagementInputMatrix`,
  `Papers.arxiv_2509_18022.engagement_stateSpace_eq`,
  `Papers.arxiv_2509_18022.engagementDriftLiteral`,
  `Papers.arxiv_2509_18022.engagementDriftLiteral_add_input_ne`,
  `Papers.arxiv_2509_18022.counterexample_literal_drift`.

## Formalization Notes

Two sign/transcription discrepancies in Section 5 of `arXiv:2509.18022v1` (relative to the planar
missile dynamics in Section 3 and engagement derivation in Section 5) are recorded with compiling
counterexamples on physically valid trajectories and sharp repairs:
1. In the range-acceleration equation (`\eqref{dyn5}`), the control term is printed as `+ u_{i_1}`
   instead of `- u_{i_1}` (whereas the subsequent state-space equation `\eqref{ss2}` uses the
   correct sign `- u_{i_1}`); see `Papers.arxiv_2509_18022.counterexample_literal_dyn5` and
   `Papers.arxiv_2509_18022.hasDerivAt_rangeRate_and_losRate_engagement`.
2. In the control-affine drift display for $f(X_i)$, the control terms `- u_{i_1}` and
   `- u_{i_2} / x_{i_1}` are included inside $f(X_i)$ in addition to `g(X_i) U_i`, which
   double-counts the control input in `f(X_i) + g(X_i) U_i`; see
   `Papers.arxiv_2509_18022.engagementDriftLiteral_add_input_ne`,
   `Papers.arxiv_2509_18022.counterexample_literal_drift`, and
   `Papers.arxiv_2509_18022.engagement_stateSpace_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_18022

open Matrix
open scoped Matrix Topology

/-! ### 2D Missile Dynamics and Polar Engagement Kinematics -/

/-- A planar missile trajectory `(V, γ, x, z)` with tangential and normal accelerations
`(atAcc, anAcc)` satisfies the point-mass equations of motion at time `t`. -/
def IsMissileTrajectoryAt (V γ x z atAcc anAcc : ℝ → ℝ) (t : ℝ) : Prop :=
  V t ≠ 0 ∧
    HasDerivAt V (atAcc t) t ∧
    HasDerivAt γ (anAcc t / V t) t ∧
    HasDerivAt x (V t * Real.cos (γ t)) t ∧
    HasDerivAt z (V t * Real.sin (γ t)) t

theorem isMissileTrajectoryAt_def (V γ x z atAcc anAcc : ℝ → ℝ) (t : ℝ) :
    IsMissileTrajectoryAt V γ x z atAcc anAcc t =
      (V t ≠ 0 ∧ HasDerivAt V (atAcc t) t ∧ HasDerivAt γ (anAcc t / V t) t ∧
        HasDerivAt x (V t * Real.cos (γ t)) t ∧ HasDerivAt z (V t * Real.sin (γ t)) t) := by
  rfl

@[simp, grind =] theorem isMissileTrajectoryAt_iff (V γ x z atAcc anAcc : ℝ → ℝ) (t : ℝ) :
    IsMissileTrajectoryAt V γ x z atAcc anAcc t ↔
      V t ≠ 0 ∧ HasDerivAt V (atAcc t) t ∧ HasDerivAt γ (anAcc t / V t) t ∧
        HasDerivAt x (V t * Real.cos (γ t)) t ∧ HasDerivAt z (V t * Real.sin (γ t)) t := by
  rfl

/-- Polar engagement relation between a stationary target `(xT, zT)`, interceptor position
`(x t, z t)`, range `r t`, and line-of-sight angle `lam t` at time `t`. -/
def IsPolarEngagementAt (xT zT : ℝ) (x z r lam : ℝ → ℝ) (t : ℝ) : Prop :=
  xT - x t = r t * Real.cos (lam t) ∧ zT - z t = r t * Real.sin (lam t)

theorem isPolarEngagementAt_def (xT zT : ℝ) (x z r lam : ℝ → ℝ) (t : ℝ) :
    IsPolarEngagementAt xT zT x z r lam t =
      (xT - x t = r t * Real.cos (lam t) ∧ zT - z t = r t * Real.sin (lam t)) := by
  rfl

@[simp, grind =] theorem isPolarEngagementAt_iff (xT zT : ℝ) (x z r lam : ℝ → ℝ) (t : ℝ) :
    IsPolarEngagementAt xT zT x z r lam t ↔
      xT - x t = r t * Real.cos (lam t) ∧ zT - z t = r t * Real.sin (lam t) := by
  rfl

/-- Polar engagement kinematics derived from Cartesian missile kinematics: when the polar
relation holds in a neighborhood of `t` with `r t ≠ 0`, the range rate and line-of-sight rate
satisfy `r' = -V cos(γ - λ)` and `lam' = -(V sin(γ - λ)) / r`. -/
theorem polar_engagement_kinematics {xT zT r' lam' t : ℝ} {V γ x z r lam : ℝ → ℝ}
    (hx : HasDerivAt x (V t * Real.cos (γ t)) t)
    (hz : HasDerivAt z (V t * Real.sin (γ t)) t)
    (hr : HasDerivAt r r' t)
    (hlam : HasDerivAt lam lam' t)
    (hr0 : r t ≠ 0)
    (hpol : ∀ᶠ s in 𝓝 t, IsPolarEngagementAt xT zT x z r lam s) :
    r' = -(V t * Real.cos (γ t - lam t)) ∧ lam' = -(V t * Real.sin (γ t - lam t)) / r t := by
  have hx_lhs : HasDerivAt (fun s ↦ xT - x s) (-(V t * Real.cos (γ t))) t := by
    simpa only [zero_sub] using (hasDerivAt_const t xT).fun_sub hx
  have hz_lhs : HasDerivAt (fun s ↦ zT - z s) (-(V t * Real.sin (γ t))) t := by
    simpa only [zero_sub] using (hasDerivAt_const t zT).fun_sub hz
  have hx_rhs : HasDerivAt (fun s ↦ r s * Real.cos (lam s))
      (r' * Real.cos (lam t) + r t * (-Real.sin (lam t) * lam')) t :=
    hr.mul hlam.cos
  have hz_rhs : HasDerivAt (fun s ↦ r s * Real.sin (lam s))
      (r' * Real.sin (lam t) + r t * (Real.cos (lam t) * lam')) t :=
    hr.mul hlam.sin
  have heq_x : -(V t * Real.cos (γ t)) =
      r' * Real.cos (lam t) + r t * (-Real.sin (lam t) * lam') :=
    hx_lhs.unique (hx_rhs.congr_of_eventuallyEq (hpol.mono fun _ hs ↦ hs.1))
  have heq_z : -(V t * Real.sin (γ t)) =
      r' * Real.sin (lam t) + r t * (Real.cos (lam t) * lam') :=
    hz_lhs.unique (hz_rhs.congr_of_eventuallyEq (hpol.mono fun _ hs ↦ hs.2))
  have htrig := Real.cos_sq_add_sin_sq (lam t)
  have hr_eq : r' = -(V t * Real.cos (γ t - lam t)) := by
    rw [Real.cos_sub]
    linear_combination Real.cos (lam t) * heq_x.symm + Real.sin (lam t) * heq_z.symm - r' * htrig
  have hrlam_eq : r t * lam' = -(V t * Real.sin (γ t - lam t)) := by
    rw [Real.sin_sub]
    linear_combination
      -Real.sin (lam t) * heq_x.symm + Real.cos (lam t) * heq_z.symm - r t * lam' * htrig
  refine ⟨hr_eq, ?_⟩
  rw [eq_div_iff hr0]
  linarith

/-- Converse polar-to-Cartesian engagement kinematics: if `r` and `lam` satisfy the polar
engagement equations at `t` with `r t ≠ 0`, then the reconstructed Cartesian position
`(xT - r cos λ, zT - r sin λ)` satisfies the planar missile kinematics at `t`. -/
theorem cartesian_kinematics_of_polar_engagement {xT zT t : ℝ} {V γ r lam : ℝ → ℝ}
    (hr : HasDerivAt r (-(V t * Real.cos (γ t - lam t))) t)
    (hlam : HasDerivAt lam (-(V t * Real.sin (γ t - lam t)) / r t) t)
    (hr0 : r t ≠ 0) :
    HasDerivAt (fun s ↦ xT - r s * Real.cos (lam s)) (V t * Real.cos (γ t)) t ∧
      HasDerivAt (fun s ↦ zT - r s * Real.sin (lam s)) (V t * Real.sin (γ t)) t := by
  have hx0 : HasDerivAt (fun s ↦ xT - r s * Real.cos (lam s))
      (0 - (-(V t * Real.cos (γ t - lam t)) * Real.cos (lam t) +
        r t * (-Real.sin (lam t) * (-(V t * Real.sin (γ t - lam t)) / r t)))) t :=
    (hasDerivAt_const t xT).sub (hr.mul hlam.cos)
  have hz0 : HasDerivAt (fun s ↦ zT - r s * Real.sin (lam s))
      (0 - (-(V t * Real.cos (γ t - lam t)) * Real.sin (lam t) +
        r t * (Real.cos (lam t) * (-(V t * Real.sin (γ t - lam t)) / r t)))) t :=
    (hasDerivAt_const t zT).sub (hr.mul hlam.sin)
  refine ⟨?_, ?_⟩
  · convert hx0 using 1
    have hcos : Real.cos (γ t) =
        Real.cos (γ t - lam t) * Real.cos (lam t) - Real.sin (γ t - lam t) * Real.sin (lam t) := by
      rw [← Real.cos_add, sub_add_cancel]
    rw [hcos]
    field_simp [hr0]
    ring
  · convert hz0 using 1
    have hsin : Real.sin (γ t) =
        Real.sin (γ t - lam t) * Real.cos (lam t) + Real.cos (γ t - lam t) * Real.sin (lam t) := by
      rw [← Real.sin_add, sub_add_cancel]
    rw [hsin]
    field_simp [hr0]
    ring

/-! ### Rotated Control Map and Second-Order Engagement Dynamics -/

/-- The planar control rotation matrix mapping `(a_t, a_n)` to `(u_1, u_2)` by the lead angle
`φ = γ - λ`: `[[cos φ, -sin φ], [sin φ, cos φ]]`. -/
def engagementControlRot (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos φ
    | 0, 1 => -Real.sin φ
    | 1, 0 => Real.sin φ
    | 1, 1 => Real.cos φ

theorem engagementControlRot_def (φ : ℝ) :
    engagementControlRot φ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.cos φ
      | 0, 1 => -Real.sin φ
      | 1, 0 => Real.sin φ
      | 1, 1 => Real.cos φ := by
  rfl

@[simp, grind =] theorem engagementControlRot_zero_zero (φ : ℝ) :
    engagementControlRot φ 0 0 = Real.cos φ := by
  rfl

@[simp, grind =] theorem engagementControlRot_zero_one (φ : ℝ) :
    engagementControlRot φ 0 1 = -Real.sin φ := by
  rfl

@[simp, grind =] theorem engagementControlRot_one_zero (φ : ℝ) :
    engagementControlRot φ 1 0 = Real.sin φ := by
  rfl

@[simp, grind =] theorem engagementControlRot_one_one (φ : ℝ) :
    engagementControlRot φ 1 1 = Real.cos φ := by
  rfl

/-- First coordinate of the rotated acceleration vector
`engagementControlRot φ *ᵥ ![atAcc, anAcc]`. -/
@[simp, grind =] theorem engagementControlRot_mulVec_zero (φ atAcc anAcc : ℝ) :
    (engagementControlRot φ *ᵥ ![atAcc, anAcc]) 0 =
      Real.cos φ * atAcc - Real.sin φ * anAcc := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    engagementControlRot_zero_zero, engagementControlRot_zero_one]
  ring

/-- Second coordinate of the rotated acceleration vector
`engagementControlRot φ *ᵥ ![atAcc, anAcc]`. -/
@[simp, grind =] theorem engagementControlRot_mulVec_one (φ atAcc anAcc : ℝ) :
    (engagementControlRot φ *ᵥ ![atAcc, anAcc]) 1 =
      Real.sin φ * atAcc + Real.cos φ * anAcc := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    engagementControlRot_one_zero, engagementControlRot_one_one]

/-- At zero lead angle, `engagementControlRot 0` is the $2 \times 2$ identity matrix. -/
@[simp] theorem engagementControlRot_zero : engagementControlRot 0 = 1 := by
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp [Fin.forall_fin_two]

/-- Angle-addition law for `engagementControlRot`:
`engagementControlRot (φ₁ + φ₂) = engagementControlRot φ₁ * engagementControlRot φ₂`. -/
theorem engagementControlRot_add (φ₁ φ₂ : ℝ) :
    engagementControlRot (φ₁ + φ₂) = engagementControlRot φ₁ * engagementControlRot φ₂ := by
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    engagementControlRot_zero_zero, engagementControlRot_zero_one,
    engagementControlRot_one_zero, engagementControlRot_one_one,
    Real.cos_add, Real.sin_add]
  exact ⟨⟨by ring, by ring⟩, ⟨trivial, by ring⟩⟩

/-- The control rotation matrix has determinant `1`. -/
@[simp] theorem det_engagementControlRot (φ : ℝ) : (engagementControlRot φ).det = 1 := by
  rw [Matrix.det_fin_two, engagementControlRot_zero_zero, engagementControlRot_one_one,
    engagementControlRot_zero_one, engagementControlRot_one_zero]
  nlinarith [Real.cos_sq_add_sin_sq φ]

/-- The control rotation matrix is invertible for every lead angle `φ`. -/
theorem isUnit_engagementControlRot (φ : ℝ) : IsUnit (engagementControlRot φ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_engagementControlRot]
  exact isUnit_one

/-- Product of `engagementControlRot φ` with its reverse rotation `engagementControlRot (-φ)`. -/
theorem engagementControlRot_mul_neg (φ : ℝ) :
    engagementControlRot φ * engagementControlRot (-φ) = 1 := by
  rw [← engagementControlRot_add, add_neg_cancel, engagementControlRot_zero]

/-- Explicit inverse of `engagementControlRot φ`. -/
@[simp] theorem engagementControlRot_inv (φ : ℝ) :
    (engagementControlRot φ)⁻¹ = engagementControlRot (-φ) :=
  Matrix.inv_eq_right_inv (engagementControlRot_mul_neg φ)

/-- Transpose of `engagementControlRot φ`. -/
@[simp] theorem engagementControlRot_transpose (φ : ℝ) :
    (engagementControlRot φ)ᵀ = engagementControlRot (-φ) := by
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp [Fin.forall_fin_two]

/-- `engagementControlRot φ` belongs to the $2 \times 2$ real orthogonal group. -/
theorem engagementControlRot_mem_orthogonalGroup (φ : ℝ) :
    engagementControlRot φ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, engagementControlRot_transpose, engagementControlRot_mul_neg]

/-- Closed-form inverse control rotation recovering tangential and normal accelerations `(a_t, a_n)`
from rotated acceleration inputs `(u1, u2)`. -/
theorem engagementControlRot_inv_mulVec (φ u1 u2 : ℝ) :
    (engagementControlRot φ)⁻¹ *ᵥ ![u1, u2] =
      ![Real.cos φ * u1 + Real.sin φ * u2, -Real.sin φ * u1 + Real.cos φ * u2] := by
  rw [engagementControlRot_inv, funext_iff, Fin.forall_fin_two]
  simp only [engagementControlRot_mulVec_zero, engagementControlRot_mulVec_one,
    Real.cos_neg, Real.sin_neg, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by ring, trivial⟩

/-- Second-order engagement dynamics for the range rate `r'` and line-of-sight rate `lam'`:
differentiating the first-order polar engagement equations yields `r'' = r * lam'^2 - u_1` and
`lam'' = -(2 * r' * lam') / r - u_2 / r` for `u = engagementControlRot (γ - λ) *ᵥ ![a_t, a_n]`. -/
theorem hasDerivAt_rangeRate_and_losRate_engagement {V γ r lam r' lam' : ℝ → ℝ}
    {atAcc anAcc t : ℝ}
    (hV0 : V t ≠ 0) (hr0 : r t ≠ 0)
    (hV : HasDerivAt V atAcc t)
    (hγ : HasDerivAt γ (anAcc / V t) t)
    (hr : HasDerivAt r (r' t) t)
    (hlam : HasDerivAt lam (lam' t) t)
    (hkin : ∀ᶠ s in 𝓝 t,
      r' s = -(V s * Real.cos (γ s - lam s)) ∧
        lam' s = -(V s * Real.sin (γ s - lam s)) / r s) :
    HasDerivAt r'
        (r t * (lam' t) ^ 2 - (engagementControlRot (γ t - lam t) *ᵥ ![atAcc, anAcc]) 0) t ∧
      HasDerivAt lam'
        (-(2 * r' t * lam' t) / r t -
          (engagementControlRot (γ t - lam t) *ᵥ ![atAcc, anAcc]) 1 / r t) t := by
  have ht := hkin.self_of_nhds
  have hφ : HasDerivAt (fun s ↦ γ s - lam s) (anAcc / V t - lam' t) t := hγ.sub hlam
  have hcos : HasDerivAt (fun s ↦ Real.cos (γ s - lam s))
      (-Real.sin (γ t - lam t) * (anAcc / V t - lam' t)) t :=
    hφ.cos
  have hsin : HasDerivAt (fun s ↦ Real.sin (γ s - lam s))
      (Real.cos (γ t - lam t) * (anAcc / V t - lam' t)) t :=
    hφ.sin
  have hr'_raw : HasDerivAt (fun s ↦ -(V s * Real.cos (γ s - lam s)))
      (-(atAcc * Real.cos (γ t - lam t) +
        V t * (-Real.sin (γ t - lam t) * (anAcc / V t - lam' t)))) t :=
    (hV.mul hcos).neg
  have hlam'_raw : HasDerivAt (fun s ↦ -(V s * Real.sin (γ s - lam s)) / r s)
      (((-(atAcc * Real.sin (γ t - lam t) +
          V t * (Real.cos (γ t - lam t) * (anAcc / V t - lam' t)))) * r t -
        -(V t * Real.sin (γ t - lam t)) * r' t) / r t ^ 2) t :=
    (hV.mul hsin).neg.div hr hr0
  refine ⟨?_, ?_⟩
  · refine (hr'_raw.congr_of_eventuallyEq (hkin.mono fun _ hs ↦ hs.1)).congr_deriv ?_
    rw [engagementControlRot_mulVec_zero, ht.2]
    field_simp [hV0, hr0]
    ring
  · refine (hlam'_raw.congr_of_eventuallyEq (hkin.mono fun _ hs ↦ hs.2)).congr_deriv ?_
    rw [engagementControlRot_mulVec_one, ht.1, ht.2]
    field_simp [hV0, hr0]
    ring

/-- Concrete smooth approaching missile trajectory on `[0, 10]` targeting `(0, 2000)` that
satisfies every standing assumption of the planar engagement model while refuting the literal
range-acceleration sign `+ u_1`: at every `t ∈ [0, 10]`, `r''(t) = -1 = r λ'^2 - u_1` whereas
`r λ'^2 + u_1 = 1 ≠ -1`. -/
theorem counterexample_literal_dyn5 :
    let V : ℝ → ℝ := fun t ↦ 100 + t
    let γ : ℝ → ℝ := fun _ ↦ Real.pi / 2
    let atAcc : ℝ → ℝ := fun _ ↦ 1
    let anAcc : ℝ → ℝ := fun _ ↦ 0
    let r : ℝ → ℝ := fun t ↦ 2000 - 100 * t - t ^ 2 / 2
    let r' : ℝ → ℝ := fun t ↦ -(100 + t)
    let lam : ℝ → ℝ := fun _ ↦ Real.pi / 2
    let lam' : ℝ → ℝ := fun _ ↦ 0
    let x : ℝ → ℝ := fun _ ↦ 0
    let z : ℝ → ℝ := fun t ↦ 100 * t + t ^ 2 / 2
    ∀ t ∈ Set.Icc (0 : ℝ) 10,
      0 < V t ∧ 0 < r t ∧ r' t < 0 ∧ 0 < -(r t / r' t) ∧
      IsMissileTrajectoryAt V γ x z atAcc anAcc t ∧
      IsPolarEngagementAt 0 2000 x z r lam t ∧
      HasDerivAt r (r' t) t ∧
      HasDerivAt lam (lam' t) t ∧
      r' t = -(V t * Real.cos (γ t - lam t)) ∧
      lam' t = -(V t * Real.sin (γ t - lam t)) / r t ∧
      (engagementControlRot (γ t - lam t) *ᵥ ![atAcc t, anAcc t]) 0 = 1 ∧
      HasDerivAt r' (-1) t ∧
      r t * (lam' t) ^ 2 - (engagementControlRot (γ t - lam t) *ᵥ ![atAcc t, anAcc t]) 0 = -1 ∧
      r t * (lam' t) ^ 2 + (engagementControlRot (γ t - lam t) *ᵥ ![atAcc t, anAcc t]) 0 = 1 ∧
      ¬ HasDerivAt r'
        (r t * (lam' t) ^ 2 + (engagementControlRot (γ t - lam t) *ᵥ ![atAcc t, anAcc t]) 0) t := by
  intro V γ atAcc anAcc r r' lam lam' x z t ⟨ht0, ht10⟩
  have hV_pos : 0 < V t := by dsimp [V]; linarith
  have hr_pos : 0 < r t := by dsimp [r]; nlinarith
  have hr'_neg : r' t < 0 := by dsimp [r']; linarith
  have htgo_pos : 0 < -(r t / r' t) := by
    rw [neg_pos]
    exact div_neg_of_pos_of_neg hr_pos hr'_neg
  have hV_deriv : HasDerivAt V (atAcc t) t := by
    simpa [V, atAcc] using (hasDerivAt_const t (100 : ℝ)).fun_add (hasDerivAt_id t)
  have hγ_deriv : HasDerivAt γ (anAcc t / V t) t := by
    simpa [γ, anAcc] using hasDerivAt_const t (Real.pi / 2)
  have hx_deriv : HasDerivAt x (V t * Real.cos (γ t)) t := by
    simpa [x, γ, Real.cos_pi_div_two] using hasDerivAt_const t (0 : ℝ)
  have hz_deriv : HasDerivAt z (V t * Real.sin (γ t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 100 * s) 100 t := by
      simpa using (hasDerivAt_id t).const_mul (100 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)) using 1
      ring
    convert h1.fun_add h2 using 1
    simp [V, γ, Real.sin_pi_div_two]
  have hr_deriv : HasDerivAt r (r' t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2000 - 100 * s) (-100) t := by
      simpa using (hasDerivAt_const t (2000 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul (100 : ℝ))
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)) using 1
      ring
    convert h1.fun_sub h2 using 1
    dsimp [r']
    ring
  have hlam_deriv : HasDerivAt lam (lam' t) t := by
    simpa [lam, lam'] using hasDerivAt_const t (Real.pi / 2)
  have hr''_deriv : HasDerivAt r' (-1) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 100 + s) 1 t := by
      simpa using (hasDerivAt_const t (100 : ℝ)).fun_add (hasDerivAt_id t)
    exact h1.fun_neg
  have hu0 : (engagementControlRot (γ t - lam t) *ᵥ ![atAcc t, anAcc t]) 0 = 1 := by
    rw [engagementControlRot_mulVec_zero]
    simp [γ, lam, atAcc, anAcc]
  have hsub_val :
      r t * (lam' t) ^ 2 - (engagementControlRot (γ t - lam t) *ᵥ ![atAcc t, anAcc t]) 0 = -1 := by
    rw [hu0]
    simp [lam']
  have hadd_val :
      r t * (lam' t) ^ 2 + (engagementControlRot (γ t - lam t) *ᵥ ![atAcc t, anAcc t]) 0 = 1 := by
    rw [hu0]
    simp [lam']
  refine ⟨hV_pos, hr_pos, hr'_neg, htgo_pos, ⟨hV_pos.ne', hV_deriv, hγ_deriv, hx_deriv, hz_deriv⟩,
    ⟨?_, ?_⟩, hr_deriv, hlam_deriv, ?_, ?_, hu0, hr''_deriv, hsub_val, hadd_val, ?_⟩
  · simp [x, lam, Real.cos_pi_div_two]
  · simp only [z, r, lam, Real.sin_pi_div_two, mul_one]
    ring
  · simp [r', V, γ, lam]
  · simp [lam', γ, lam]
  · intro hlit
    rw [hadd_val] at hlit
    have hcontra : (-1 : ℝ) = 1 := hr''_deriv.unique hlit
    norm_num at hcontra

/-! ### 4D Control-Affine State-Space Representation -/

/-- Drift vector field `f(X)` of the four-dimensional engagement state `X = (r, r', λ, λ')`. -/
def engagementDrift (X : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![X 1, X 0 * (X 3) ^ 2, X 3, -(2 * X 1 * X 3) / X 0]

theorem engagementDrift_def (X : Fin 4 → ℝ) :
    engagementDrift X = ![X 1, X 0 * (X 3) ^ 2, X 3, -(2 * X 1 * X 3) / X 0] := by
  rfl

@[simp, grind =] theorem engagementDrift_zero (X : Fin 4 → ℝ) :
    engagementDrift X 0 = X 1 := by
  rfl

@[simp, grind =] theorem engagementDrift_one (X : Fin 4 → ℝ) :
    engagementDrift X 1 = X 0 * (X 3) ^ 2 := by
  rfl

@[simp, grind =] theorem engagementDrift_two (X : Fin 4 → ℝ) :
    engagementDrift X 2 = X 3 := by
  rfl

@[simp, grind =] theorem engagementDrift_three (X : Fin 4 → ℝ) :
    engagementDrift X 3 = -(2 * X 1 * X 3) / X 0 := by
  rfl

/-- Control-input matrix `g(X) ∈ ℝ^{4 × 2}` of the four-dimensional engagement state-space
system. -/
def engagementInputMatrix (X : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 1, 0 => -1
    | 3, 1 => -(X 0)⁻¹
    | _, _ => 0

theorem engagementInputMatrix_def (X : Fin 4 → ℝ) :
    engagementInputMatrix X = Matrix.of fun i j ↦ match i, j with
      | 1, 0 => -1
      | 3, 1 => -(X 0)⁻¹
      | _, _ => 0 := by
  rfl

@[simp, grind =] theorem engagementInputMatrix_zero_zero (X : Fin 4 → ℝ) :
    engagementInputMatrix X 0 0 = 0 := by rfl
@[simp, grind =] theorem engagementInputMatrix_zero_one (X : Fin 4 → ℝ) :
    engagementInputMatrix X 0 1 = 0 := by rfl
@[simp, grind =] theorem engagementInputMatrix_one_zero (X : Fin 4 → ℝ) :
    engagementInputMatrix X 1 0 = -1 := by rfl
@[simp, grind =] theorem engagementInputMatrix_one_one (X : Fin 4 → ℝ) :
    engagementInputMatrix X 1 1 = 0 := by rfl
@[simp, grind =] theorem engagementInputMatrix_two_zero (X : Fin 4 → ℝ) :
    engagementInputMatrix X 2 0 = 0 := by rfl
@[simp, grind =] theorem engagementInputMatrix_two_one (X : Fin 4 → ℝ) :
    engagementInputMatrix X 2 1 = 0 := by rfl
@[simp, grind =] theorem engagementInputMatrix_three_zero (X : Fin 4 → ℝ) :
    engagementInputMatrix X 3 0 = 0 := by rfl
@[simp, grind =] theorem engagementInputMatrix_three_one (X : Fin 4 → ℝ) :
    engagementInputMatrix X 3 1 = -(X 0)⁻¹ := by rfl

@[simp, grind =] theorem engagementInputMatrix_mulVec_zero (X : Fin 4 → ℝ) (U : Fin 2 → ℝ) :
    (engagementInputMatrix X *ᵥ U) 0 = 0 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =] theorem engagementInputMatrix_mulVec_one (X : Fin 4 → ℝ) (U : Fin 2 → ℝ) :
    (engagementInputMatrix X *ᵥ U) 1 = -U 0 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =] theorem engagementInputMatrix_mulVec_two (X : Fin 4 → ℝ) (U : Fin 2 → ℝ) :
    (engagementInputMatrix X *ᵥ U) 2 = 0 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =] theorem engagementInputMatrix_mulVec_three (X : Fin 4 → ℝ) (U : Fin 2 → ℝ) :
    (engagementInputMatrix X *ᵥ U) 3 = -(U 1 / X 0) := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two, engagementInputMatrix_three_zero,
    engagementInputMatrix_three_one, zero_mul, zero_add]
  ring

/-- The control-affine vector field `engagementDrift X + engagementInputMatrix X *ᵥ U` recovers
all four component state-space equations of the planar engagement system. -/
theorem engagement_stateSpace_eq (X : Fin 4 → ℝ) (U : Fin 2 → ℝ) :
    (engagementDrift X + engagementInputMatrix X *ᵥ U) 0 = X 1 ∧
      (engagementDrift X + engagementInputMatrix X *ᵥ U) 1 = X 0 * (X 3) ^ 2 - U 0 ∧
      (engagementDrift X + engagementInputMatrix X *ᵥ U) 2 = X 3 ∧
      (engagementDrift X + engagementInputMatrix X *ᵥ U) 3 =
        -(2 * X 1 * X 3) / X 0 - U 1 / X 0 := by
  simp only [Pi.add_apply, engagementDrift_zero, engagementDrift_one, engagementDrift_two,
    engagementDrift_three, engagementInputMatrix_mulVec_zero, engagementInputMatrix_mulVec_one,
    engagementInputMatrix_mulVec_two, engagementInputMatrix_mulVec_three]
  exact ⟨add_zero _, sub_eq_add_neg _ _, add_zero _, sub_eq_add_neg _ _⟩

/-- The literal drift display printed in the source paper, which retains the control terms
`-U 0` and `-U 1 / X 0` inside `f(X)` despite also adding `g(X) U`. -/
def engagementDriftLiteral (X : Fin 4 → ℝ) (U : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![X 1, X 0 * (X 3) ^ 2 - U 0, X 3, -(2 * X 1 * X 3) / X 0 - U 1 / X 0]

theorem engagementDriftLiteral_def (X : Fin 4 → ℝ) (U : Fin 2 → ℝ) :
    engagementDriftLiteral X U =
      ![X 1, X 0 * (X 3) ^ 2 - U 0, X 3, -(2 * X 1 * X 3) / X 0 - U 1 / X 0] := by
  rfl

@[simp, grind =] theorem engagementDriftLiteral_zero (X : Fin 4 → ℝ) (U : Fin 2 → ℝ) :
    engagementDriftLiteral X U 0 = X 1 := by rfl
@[simp, grind =] theorem engagementDriftLiteral_one (X : Fin 4 → ℝ) (U : Fin 2 → ℝ) :
    engagementDriftLiteral X U 1 = X 0 * (X 3) ^ 2 - U 0 := by rfl
@[simp, grind =] theorem engagementDriftLiteral_two (X : Fin 4 → ℝ) (U : Fin 2 → ℝ) :
    engagementDriftLiteral X U 2 = X 3 := by rfl
@[simp, grind =] theorem engagementDriftLiteral_three (X : Fin 4 → ℝ) (U : Fin 2 → ℝ) :
    engagementDriftLiteral X U 3 = -(2 * X 1 * X 3) / X 0 - U 1 / X 0 := by rfl

/-- Whenever `X 0 ≠ 0` and `U ≠ 0`, adding `engagementInputMatrix X *ᵥ U` to the literal drift
vector `engagementDriftLiteral X U` disagrees with the engagement state-space dynamics. -/
theorem engagementDriftLiteral_add_input_ne {X : Fin 4 → ℝ} {U : Fin 2 → ℝ}
    (hX0 : X 0 ≠ 0) (hU : U ≠ 0) :
    engagementDriftLiteral X U + engagementInputMatrix X *ᵥ U ≠
      engagementDrift X + engagementInputMatrix X *ᵥ U := by
  intro heq
  apply hU
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Pi.zero_apply]
  constructor
  · have h1 := congrFun heq 1
    simp only [Pi.add_apply, engagementDriftLiteral_one, engagementDrift_one,
      engagementInputMatrix_mulVec_one] at h1
    linarith
  · have h3 := congrFun heq 3
    simp only [Pi.add_apply, engagementDriftLiteral_three, engagementDrift_three,
      engagementInputMatrix_mulVec_three] at h3
    have hdiv : U 1 / X 0 = 0 := by linarith
    exact (div_eq_zero_iff.mp hdiv).resolve_right hX0

/-- Concrete physically valid state `X = (2000, -100, π/2, 0)` and control `U = (1, 0)` showing
that the literal drift display double-counts the range-acceleration input (`-2 ≠ -1`). -/
theorem counterexample_literal_drift :
    let X : Fin 4 → ℝ := ![2000, -100, Real.pi / 2, 0]
    let U : Fin 2 → ℝ := ![1, 0]
    0 < X 0 ∧ X 1 < 0 ∧ 0 < -(X 0 / X 1) ∧
      (engagementDriftLiteral X U + engagementInputMatrix X *ᵥ U) 1 = -2 ∧
      (engagementDrift X + engagementInputMatrix X *ᵥ U) 1 = -1 ∧
      engagementDriftLiteral X U + engagementInputMatrix X *ᵥ U ≠
        engagementDrift X + engagementInputMatrix X *ᵥ U := by
  intro X U
  have h1_lit : (engagementDriftLiteral X U + engagementInputMatrix X *ᵥ U) 1 = -2 := by
    simp only [Pi.add_apply, engagementDriftLiteral_one, engagementInputMatrix_mulVec_one]
    norm_num [X, U]
  have h1_true : (engagementDrift X + engagementInputMatrix X *ᵥ U) 1 = -1 := by
    simp only [Pi.add_apply, engagementDrift_one, engagementInputMatrix_mulVec_one]
    norm_num [X, U]
  refine ⟨by norm_num [X], by norm_num [X], by norm_num [X], h1_lit, h1_true, ?_⟩
  intro heq
  have hcontra := congrFun heq 1
  rw [h1_lit, h1_true] at hcontra
  norm_num at hcontra

end Papers.arxiv_2509_18022

end
