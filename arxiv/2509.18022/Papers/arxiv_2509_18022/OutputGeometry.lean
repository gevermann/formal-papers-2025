module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sabyasachi Mondal, Bhaskar Biswas, and Venkatraman Renganathan, "Cooperative missile guidance
design using Distributed Nonlinear Dynamic Inversion", arXiv:2509.18022 (v1),
https://arxiv.org/abs/2509.18022v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2509_18022/README.md. -/

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2509_18022.EngagementDynamics

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Engagement Output-Space Geometry and Decoupling Matrix

Formalization of the time-to-go and line-of-sight-rate output map, its exact Fréchet derivative,
output-space drift vector, $2 \times 2$ decoupling matrix and explicit inverse, and closed-form
time-to-go differentiation from Sabyasachi Mondal, Bhaskar Biswas, and Venkatraman Renganathan,
*Cooperative missile guidance design using Distributed Nonlinear Dynamic Inversion*
(`arXiv:2509.18022v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_18022.engagementTimeToGo`,
  `Papers.arxiv_2509_18022.engagementOutput`,
  `Papers.arxiv_2509_18022.engagementOutputJacobian`,
  `Papers.arxiv_2509_18022.hasFDerivAt_engagementOutput`,
  `Papers.arxiv_2509_18022.fderiv_engagementOutput`:
  estimated time-to-go, planar engagement output vector `Y(X) = (t_{go}(X), λ')`, Jacobian matrix,
  and exact Fréchet derivative whenever `X 1 ≠ 0`.
- `Papers.arxiv_2509_18022.engagementOutputDrift`,
  `Papers.arxiv_2509_18022.engagementOutputInputMatrix`,
  `Papers.arxiv_2509_18022.engagementOutputJacobian_mulVec_drift`,
  `Papers.arxiv_2509_18022.engagementOutputJacobian_mul_inputMatrix`,
  `Papers.arxiv_2509_18022.det_engagementOutputInputMatrix`,
  `Papers.arxiv_2509_18022.isUnit_engagementOutputInputMatrix`,
  `Papers.arxiv_2509_18022.inv_engagementOutputInputMatrix`,
  `Papers.arxiv_2509_18022.engagementOutputInputMatrix_inv_mulVec`:
  output-space drift vector `f_Y(X)`, decoupling matrix `g_Y(X)`, Lie-derivative and decoupling
  identities, determinant, invertibility, and explicit closed-form inverse.
- `Papers.arxiv_2509_18022.hasDerivAt_engagementOutput`,
  `Papers.arxiv_2509_18022.hasDerivAt_engagementTimeToGo`:
  output dynamics and closed-form time-to-go rate along any control-affine state-space trajectory.

## Source correspondence

- Section 3 (`\eqref{yi}`):
  `Papers.arxiv_2509_18022.engagementOutput`.
- Section 5 (`\eqref{y}`, `\eqref{tgo}`, `\eqref{tgod}`):
  `Papers.arxiv_2509_18022.engagementTimeToGo`,
  `Papers.arxiv_2509_18022.engagementOutput`,
  `Papers.arxiv_2509_18022.engagementOutputJacobian`,
  `Papers.arxiv_2509_18022.hasFDerivAt_engagementOutput`,
  `Papers.arxiv_2509_18022.fderiv_engagementOutput`,
  `Papers.arxiv_2509_18022.engagementOutputDrift`,
  `Papers.arxiv_2509_18022.engagementOutputInputMatrix`,
  `Papers.arxiv_2509_18022.engagementOutputJacobian_mulVec_drift`,
  `Papers.arxiv_2509_18022.engagementOutputJacobian_mul_inputMatrix`,
  `Papers.arxiv_2509_18022.det_engagementOutputInputMatrix`,
  `Papers.arxiv_2509_18022.isUnit_engagementOutputInputMatrix`,
  `Papers.arxiv_2509_18022.inv_engagementOutputInputMatrix`,
  `Papers.arxiv_2509_18022.engagementOutputInputMatrix_inv_mulVec`,
  `Papers.arxiv_2509_18022.hasDerivAt_engagementOutput`,
  `Papers.arxiv_2509_18022.hasDerivAt_engagementTimeToGo`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_18022

open Matrix
open scoped Matrix

/-! ### Output Map, Fréchet Derivative, Decoupling Matrix, and Time-to-Go Rate -/

/-- Estimated time-to-go `t_{go}(X) = -x_1 / x_2 = -r / r'`. -/
def engagementTimeToGo (X : Fin 4 → ℝ) : ℝ :=
  -(X 0 / X 1)

theorem engagementTimeToGo_def (X : Fin 4 → ℝ) :
    engagementTimeToGo X = -(X 0 / X 1) := by
  rfl

/-- Engagement output vector `Y(X) = (t_{go}(X), λ') = (-(X 0 / X 1), X 3)`. -/
def engagementOutput (X : Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![engagementTimeToGo X, X 3]

theorem engagementOutput_def (X : Fin 4 → ℝ) :
    engagementOutput X = ![engagementTimeToGo X, X 3] := by
  rfl

@[simp, grind =] theorem engagementOutput_zero (X : Fin 4 → ℝ) :
    engagementOutput X 0 = engagementTimeToGo X := by
  rfl

@[simp, grind =] theorem engagementOutput_one (X : Fin 4 → ℝ) :
    engagementOutput X 1 = X 3 := by
  rfl

/-- Jacobian matrix `∂Y/∂X ∈ ℝ^{2 × 4}` of the engagement output map `engagementOutput`. -/
def engagementOutputJacobian (X : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(X 1)⁻¹
    | 0, 1 => X 0 / (X 1) ^ 2
    | 1, 3 => 1
    | _, _ => 0

theorem engagementOutputJacobian_def (X : Fin 4 → ℝ) :
    engagementOutputJacobian X = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -(X 1)⁻¹
      | 0, 1 => X 0 / (X 1) ^ 2
      | 1, 3 => 1
      | _, _ => 0 := by
  rfl

@[simp, grind =] theorem engagementOutputJacobian_zero_zero (X : Fin 4 → ℝ) :
    engagementOutputJacobian X 0 0 = -(X 1)⁻¹ := by rfl
@[simp, grind =] theorem engagementOutputJacobian_zero_one (X : Fin 4 → ℝ) :
    engagementOutputJacobian X 0 1 = X 0 / (X 1) ^ 2 := by rfl
@[simp, grind =] theorem engagementOutputJacobian_zero_two (X : Fin 4 → ℝ) :
    engagementOutputJacobian X 0 2 = 0 := by rfl
@[simp, grind =] theorem engagementOutputJacobian_zero_three (X : Fin 4 → ℝ) :
    engagementOutputJacobian X 0 3 = 0 := by rfl
@[simp, grind =] theorem engagementOutputJacobian_one_zero (X : Fin 4 → ℝ) :
    engagementOutputJacobian X 1 0 = 0 := by rfl
@[simp, grind =] theorem engagementOutputJacobian_one_one (X : Fin 4 → ℝ) :
    engagementOutputJacobian X 1 1 = 0 := by rfl
@[simp, grind =] theorem engagementOutputJacobian_one_two (X : Fin 4 → ℝ) :
    engagementOutputJacobian X 1 2 = 0 := by rfl
@[simp, grind =] theorem engagementOutputJacobian_one_three (X : Fin 4 → ℝ) :
    engagementOutputJacobian X 1 3 = 1 := by rfl

/-- Exact Fréchet derivative of `engagementOutput` at any state `X` with nonzero range rate
`X 1 ≠ 0`, represented by left multiplication by `engagementOutputJacobian X`. -/
theorem hasFDerivAt_engagementOutput {X : Fin 4 → ℝ} (hX1 : X 1 ≠ 0) :
    HasFDerivAt engagementOutput
      (engagementOutputJacobian X).mulVecLin.toContinuousLinearMap X := by
  rw [hasFDerivAt_pi', Fin.forall_fin_two]
  constructor
  · let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0
    let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1
    have hinv : HasFDerivAt (fun Y : Fin 4 → ℝ ↦ (Y 1)⁻¹) (-(X 1 ^ 2)⁻¹ • p1) X :=
      (hasDerivAt_inv hX1).comp_hasFDerivAt X p1.hasFDerivAt
    have h0 : HasFDerivAt (fun Y : Fin 4 → ℝ ↦ -(Y 0 * (Y 1)⁻¹))
        (-(X 0 • (-(X 1 ^ 2)⁻¹ • p1) + (X 1)⁻¹ • p0)) X :=
      (p0.hasFDerivAt.fun_mul hinv).fun_neg
    simp only [engagementOutput_zero, engagementTimeToGo_def, div_eq_mul_inv]
    refine h0.congr_fderiv ?_
    ext v
    simp only [p0, p1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_four,
      engagementOutputJacobian_zero_zero, engagementOutputJacobian_zero_one,
      engagementOutputJacobian_zero_two, engagementOutputJacobian_zero_three,
      neg_apply, add_apply, smul_apply, smul_eq_mul]
    field_simp [hX1]
    ring
  · simp only [engagementOutput_one]
    refine (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).hasFDerivAt.congr_fderiv
      ?_
    ext v
    simp [mulVec, dotProduct, Fin.sum_univ_four]

/-- Closed-form `fderiv` of `engagementOutput` whenever `X 1 ≠ 0`. -/
theorem fderiv_engagementOutput {X : Fin 4 → ℝ} (hX1 : X 1 ≠ 0) :
    fderiv ℝ engagementOutput X =
      (engagementOutputJacobian X).mulVecLin.toContinuousLinearMap :=
  (hasFDerivAt_engagementOutput hX1).fderiv

/-- Output-space drift vector `f_Y(X) = (∂Y/∂X) f(X)`. -/
def engagementOutputDrift (X : Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![-1 + (X 0) ^ 2 * (X 3) ^ 2 / (X 1) ^ 2, -(2 * X 1 * X 3) / X 0]

theorem engagementOutputDrift_def (X : Fin 4 → ℝ) :
    engagementOutputDrift X =
      ![-1 + (X 0) ^ 2 * (X 3) ^ 2 / (X 1) ^ 2, -(2 * X 1 * X 3) / X 0] := by
  rfl

@[simp, grind =] theorem engagementOutputDrift_zero (X : Fin 4 → ℝ) :
    engagementOutputDrift X 0 = -1 + (X 0) ^ 2 * (X 3) ^ 2 / (X 1) ^ 2 := by
  rfl

@[simp, grind =] theorem engagementOutputDrift_one (X : Fin 4 → ℝ) :
    engagementOutputDrift X 1 = -(2 * X 1 * X 3) / X 0 := by
  rfl

/-- Output-space decoupling matrix `g_Y(X) = (∂Y/∂X) g(X) ∈ ℝ^{2 × 2}`. -/
def engagementOutputInputMatrix (X : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(X 0 / (X 1) ^ 2)
    | 1, 1 => -(X 0)⁻¹
    | _, _ => 0

theorem engagementOutputInputMatrix_def (X : Fin 4 → ℝ) :
    engagementOutputInputMatrix X = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -(X 0 / (X 1) ^ 2)
      | 1, 1 => -(X 0)⁻¹
      | _, _ => 0 := by
  rfl

@[simp, grind =] theorem engagementOutputInputMatrix_zero_zero (X : Fin 4 → ℝ) :
    engagementOutputInputMatrix X 0 0 = -(X 0 / (X 1) ^ 2) := by rfl
@[simp, grind =] theorem engagementOutputInputMatrix_zero_one (X : Fin 4 → ℝ) :
    engagementOutputInputMatrix X 0 1 = 0 := by rfl
@[simp, grind =] theorem engagementOutputInputMatrix_one_zero (X : Fin 4 → ℝ) :
    engagementOutputInputMatrix X 1 0 = 0 := by rfl
@[simp, grind =] theorem engagementOutputInputMatrix_one_one (X : Fin 4 → ℝ) :
    engagementOutputInputMatrix X 1 1 = -(X 0)⁻¹ := by rfl

@[simp, grind =] theorem engagementOutputInputMatrix_mulVec_zero (X : Fin 4 → ℝ)
    (U : Fin 2 → ℝ) :
    (engagementOutputInputMatrix X *ᵥ U) 0 = -(X 0 / (X 1) ^ 2) * U 0 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =] theorem engagementOutputInputMatrix_mulVec_one (X : Fin 4 → ℝ)
    (U : Fin 2 → ℝ) :
    (engagementOutputInputMatrix X *ᵥ U) 1 = -(U 1 / X 0) := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two, engagementOutputInputMatrix_one_zero,
    engagementOutputInputMatrix_one_one, zero_mul, zero_add]
  ring

/-- Lie derivative identity `(∂Y/∂X) f(X) = f_Y(X)` whenever `X 1 ≠ 0`. -/
theorem engagementOutputJacobian_mulVec_drift {X : Fin 4 → ℝ} (hX1 : X 1 ≠ 0) :
    engagementOutputJacobian X *ᵥ engagementDrift X = engagementOutputDrift X := by
  rw [funext_iff, Fin.forall_fin_two]
  constructor
  · simp only [mulVec, dotProduct, Fin.sum_univ_four, engagementOutputJacobian_zero_zero,
      engagementOutputJacobian_zero_one, engagementOutputJacobian_zero_two,
      engagementOutputJacobian_zero_three, engagementDrift_zero, engagementDrift_one,
      engagementDrift_two, engagementDrift_three, engagementOutputDrift_zero]
    field_simp [hX1]
    ring
  · simp [mulVec, dotProduct, Fin.sum_univ_four]

/-- Decoupling matrix identity `(∂Y/∂X) g(X) = g_Y(X)`. -/
theorem engagementOutputJacobian_mul_inputMatrix (X : Fin 4 → ℝ) :
    engagementOutputJacobian X * engagementInputMatrix X = engagementOutputInputMatrix X := by
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_four]

/-- Determinant of the $2 \times 2$ output decoupling matrix `g_Y(X)`:
`det (g_Y(X)) = 1 / (X 1)^2` whenever `X 0 ≠ 0`. -/
theorem det_engagementOutputInputMatrix {X : Fin 4 → ℝ} (hX0 : X 0 ≠ 0) :
    (engagementOutputInputMatrix X).det = 1 / (X 1) ^ 2 := by
  rw [Matrix.det_fin_two, engagementOutputInputMatrix_zero_zero,
    engagementOutputInputMatrix_one_one, engagementOutputInputMatrix_zero_one,
    engagementOutputInputMatrix_one_zero]
  field_simp [hX0]
  ring

/-- The output decoupling matrix `g_Y(X)` is invertible whenever `X 0 ≠ 0` and `X 1 ≠ 0`. -/
theorem isUnit_engagementOutputInputMatrix {X : Fin 4 → ℝ} (hX0 : X 0 ≠ 0) (hX1 : X 1 ≠ 0) :
    IsUnit (engagementOutputInputMatrix X) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_engagementOutputInputMatrix hX0]
  exact isUnit_iff_ne_zero.mpr (one_div_ne_zero (pow_ne_zero 2 hX1))

/-- Explicit inverse of the diagonal output decoupling matrix `g_Y(X)` when `X 0 ≠ 0` and
`X 1 ≠ 0`. -/
theorem inv_engagementOutputInputMatrix {X : Fin 4 → ℝ} (hX0 : X 0 ≠ 0) (hX1 : X 1 ≠ 0) :
    (engagementOutputInputMatrix X)⁻¹ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -((X 1) ^ 2 / X 0)
      | 1, 1 => -(X 0)
      | _, _ => 0 := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    engagementOutputInputMatrix_zero_zero, engagementOutputInputMatrix_zero_one,
    engagementOutputInputMatrix_one_zero, engagementOutputInputMatrix_one_one,
    Matrix.of_apply, Matrix.one_apply, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
    mul_zero, zero_mul, add_zero, zero_add]
  exact ⟨⟨by field_simp [hX0, hX1], trivial⟩, ⟨trivial, by field_simp [hX0]⟩⟩

/-- Closed-form evaluation of `(engagementOutputInputMatrix X)⁻¹ *ᵥ v` when `X 0 ≠ 0` and
`X 1 ≠ 0`. -/
theorem engagementOutputInputMatrix_inv_mulVec {X : Fin 4 → ℝ}
    (hX0 : X 0 ≠ 0) (hX1 : X 1 ≠ 0) (v : Fin 2 → ℝ) :
    (engagementOutputInputMatrix X)⁻¹ *ᵥ v =
      ![-((X 1) ^ 2 / X 0) * v 0, -(X 0) * v 1] := by
  rw [inv_engagementOutputInputMatrix hX0 hX1, funext_iff, Fin.forall_fin_two]
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- Output dynamics along a state-space trajectory `X`: if `X' = f(X) + g(X) U` at time `t`
with `X t 1 ≠ 0`, then `Y(X)' = f_Y(X) + g_Y(X) U` at `t`. -/
theorem hasDerivAt_engagementOutput {X : ℝ → Fin 4 → ℝ} {U : Fin 2 → ℝ} {t : ℝ}
    (hX : HasDerivAt X (engagementDrift (X t) + engagementInputMatrix (X t) *ᵥ U) t)
    (hX1 : X t 1 ≠ 0) :
    HasDerivAt (fun s ↦ engagementOutput (X s))
      (engagementOutputDrift (X t) + engagementOutputInputMatrix (X t) *ᵥ U) t := by
  have hcomp := (hasFDerivAt_engagementOutput hX1).comp_hasDerivAt t hX
  refine hcomp.congr_deriv ?_
  change engagementOutputJacobian (X t) *ᵥ
      (engagementDrift (X t) + engagementInputMatrix (X t) *ᵥ U) = _
  rw [mulVec_add, engagementOutputJacobian_mulVec_drift hX1, mulVec_mulVec,
    engagementOutputJacobian_mul_inputMatrix]

/-- Closed-form time-to-go rate along a state-space trajectory `X`:
`d/dt t_{go}(X(t)) = -1 + x_1^2 x_4^2 / x_2^2 - (x_1 / x_2^2) u_1`. -/
theorem hasDerivAt_engagementTimeToGo {X : ℝ → Fin 4 → ℝ} {U : Fin 2 → ℝ} {t : ℝ}
    (hX : HasDerivAt X (engagementDrift (X t) + engagementInputMatrix (X t) *ᵥ U) t)
    (hX1 : X t 1 ≠ 0) :
    HasDerivAt (fun s ↦ engagementTimeToGo (X s))
      (-1 + (X t 0) ^ 2 * (X t 3) ^ 2 / (X t 1) ^ 2 - (X t 0 / (X t 1) ^ 2) * U 0) t := by
  have hY := (hasDerivAt_pi.mp (hasDerivAt_engagementOutput hX hX1)) 0
  refine hY.congr_deriv ?_
  simp only [Pi.add_apply, engagementOutputDrift_zero, engagementOutputInputMatrix_mulVec_zero]
  ring

end Papers.arxiv_2509_18022

end
