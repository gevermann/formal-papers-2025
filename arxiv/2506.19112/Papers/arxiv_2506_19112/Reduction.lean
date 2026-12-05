module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rom Levy, Ari Dantus, Zitao Yu, Yizhar Or,
   "Analysis and experiments of the dissipative Twistcar: direction reversal and asymptotic
   approximations", arXiv:2506.19112 (v3), https://arxiv.org/abs/2506.19112. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19112.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Section IV: Body-Frame Transformation and Nonholonomic Reduction

This module formalizes the first half of Section IV (Eqs. (17)–(22)) of Levy, Dantus, Yu, and Or,
*Analysis and experiments of the dissipative Twistcar: direction reversal and asymptotic
approximations* (`arXiv:2506.19112v3`):

1. **Body-frame velocity transformation `R_b(θ)` (Eqs. (17)–(18))**:
   defines the proper orthogonal rotation `bodyRotMatrix θ`, proves `det R_b(θ) = 1`,
   `R_b(θ)ᵀ R_b(θ) = I`, and `W(q) R_b(θ) = W_b(φ)`.
2. **Reduced velocity parameterization and equations of motion (Eqs. (20)–(22))**: defines
   `S_r(φ)`, `S(θ, φ) = R_b(θ) S_r(φ)`, and `Ṡ`, proves the nullspace characterization
   `W(q) q̇ = 0 ↔ ∃ v_r, q̇ = S(θ, φ) v_r`, and derives the reduced `2 × 2` system
   `M_r(φ) v̇_r + B_r(φ, v_r) + D_r(φ, v_r) = F_r` free of Lagrange multipliers.

The scalar forward-speed ODE, nondimensionalization, and Eq. (24) composite-body theorem
(Eqs. (23)–(27)) are formalized in `Papers.arxiv_2506_19112.Nondim`.
All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2506_19112

open Real Matrix

@[expose] public section

noncomputable section

/-! ### 1. Body-frame velocity transformation `R_b(θ)` (Eqs. (17)–(18)) -/

/-- Orthogonal transformation `R_b(θ) ∈ SO(2) × I₂` mapping body-frame velocities
`v_b = [v_∥, v_⊥, θ̇, φ̇]ᵀ` to generalized velocities `q̇ = R_b(θ) v_b` (Section IV, Eq. (17)). -/
def bodyRotMatrix (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![cos θ, -sin θ, 0, 0],
             ![sin θ,  cos θ, 0, 0],
             ![0,      0,     1, 0],
             ![0,      0,     0, 1]]

theorem bodyRotMatrix_def (θ : ℝ) :
    bodyRotMatrix θ =
      Matrix.of ![![cos θ, -sin θ, 0, 0],
                 ![sin θ,  cos θ, 0, 0],
                 ![0,      0,     1, 0],
                 ![0,      0,     0, 1]] := rfl

@[simp] theorem bodyRotMatrix_apply (θ : ℝ) (i j : Fin 4) :
    bodyRotMatrix θ i j =
      ![![cos θ, -sin θ, 0, 0],
        ![sin θ,  cos θ, 0, 0],
        ![0,      0,     1, 0],
        ![0,      0,     0, 1]] i j := rfl

/-- Body-frame no-skid constraint matrix `W_b(φ) = W(q) R_b(θ) ∈ ℝ^{2 × 4}`
(Section IV, Eq. (18)). -/
def bodyConstraintMatrix (p : TwistcarParams) (φ : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     -sin φ, cos φ, p.l₁ * cos φ + p.l₂, p.l₂]

theorem bodyConstraintMatrix_def (p : TwistcarParams) (φ : ℝ) :
    bodyConstraintMatrix p φ =
      !![0, 1, 0, 0;
         -sin φ, cos φ, p.l₁ * cos φ + p.l₂, p.l₂] := rfl

@[simp] theorem bodyConstraintMatrix_apply (p : TwistcarParams) (φ : ℝ) (i : Fin 2) (j : Fin 4) :
    bodyConstraintMatrix p φ i j =
      !![0, 1, 0, 0;
         -sin φ, cos φ, p.l₁ * cos φ + p.l₂, p.l₂] i j := rfl

/-- `det R_b(θ) = 1` for all `θ ∈ ℝ`. -/
theorem bodyRotMatrix_det (θ : ℝ) : (bodyRotMatrix θ).det = 1 := by
  rw [Matrix.det_fin_four]
  simp only [bodyRotMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  linear_combination sin_sq_add_cos_sq θ

/-- `R_b(θ)` is orthogonal: `R_b(θ)ᵀ R_b(θ) = I₄`. -/
theorem bodyRotMatrix_orthog (θ : ℝ) : (bodyRotMatrix θ)ᵀ * bodyRotMatrix θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  · linear_combination sin_sq_add_cos_sq θ
  · ring
  · ring
  · linear_combination sin_sq_add_cos_sq θ

/-- Transforming the no-skid constraint matrix to body coordinates yields `W(q) R_b(θ) = W_b(φ)`
(Section IV, Eq. (18)). -/
theorem constraintMatrix_mul_bodyRotMatrix (p : TwistcarParams) (q : GenCoord) :
    constraintMatrix p q * bodyRotMatrix (q 2) = bodyConstraintMatrix p (q 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [constraintMatrix_def, Matrix.mul_apply, Fin.sum_univ_four, Real.sin_add, Real.cos_add]
  · ring
  · linear_combination sin_sq_add_cos_sq (q 2)
  · linear_combination -sin (q 3) * sin_sq_add_cos_sq (q 2)
  · linear_combination cos (q 3) * sin_sq_add_cos_sq (q 2)
  · ring

/-! ### 2. Reduced velocity parameterization `S_r` and `S = R_b S_r` (Eqs. (20)–(22)) -/

/-- Reduced body-frame velocity parameterization `S_r(φ) ∈ ℝ^{4 × 2}` satisfying
`v_b = S_r(φ) v_r` for `v_r = [v_∥, φ̇]ᵀ` (Section IV, Eq. (20)). -/
def reducedBodyMap (p : TwistcarParams) (φ : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 0;
     0, 0;
     sin φ / (p.l₂ + p.l₁ * cos φ), -p.l₂ / (p.l₂ + p.l₁ * cos φ);
     0, 1]

theorem reducedBodyMap_def (p : TwistcarParams) (φ : ℝ) :
    reducedBodyMap p φ =
      !![1, 0;
         0, 0;
         sin φ / (p.l₂ + p.l₁ * cos φ), -p.l₂ / (p.l₂ + p.l₁ * cos φ);
         0, 1] := rfl

@[simp] theorem reducedBodyMap_apply (p : TwistcarParams) (φ : ℝ) (i : Fin 4) (j : Fin 2) :
    reducedBodyMap p φ i j =
      !![1, 0;
         0, 0;
         sin φ / (p.l₂ + p.l₁ * cos φ), -p.l₂ / (p.l₂ + p.l₁ * cos φ);
         0, 1] i j := rfl

/-- Full reduced velocity parameterization `S(θ, φ) = R_b(θ) S_r(φ) ∈ ℝ^{4 × 2}` mapping
`v_r = [v_∥, φ̇]ᵀ` to `q̇ = S(θ, φ) v_r` (Section IV, Eq. (21)). -/
def reducedFullMap (p : TwistcarParams) (θ φ : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  bodyRotMatrix θ * reducedBodyMap p φ

theorem reducedFullMap_def (p : TwistcarParams) (θ φ : ℝ) :
    reducedFullMap p θ φ = bodyRotMatrix θ * reducedBodyMap p φ := rfl

@[simp] theorem reducedFullMap_0_0 (p : TwistcarParams) (θ φ : ℝ) :
    reducedFullMap p θ φ 0 0 = cos θ := by
  simp [reducedFullMap_def, Matrix.mul_apply, Fin.sum_univ_four]

@[simp] theorem reducedFullMap_0_1 (p : TwistcarParams) (θ φ : ℝ) :
    reducedFullMap p θ φ 0 1 = 0 := by
  simp [reducedFullMap_def, Matrix.mul_apply, Fin.sum_univ_four]

@[simp] theorem reducedFullMap_1_0 (p : TwistcarParams) (θ φ : ℝ) :
    reducedFullMap p θ φ 1 0 = sin θ := by
  simp [reducedFullMap_def, Matrix.mul_apply, Fin.sum_univ_four]

@[simp] theorem reducedFullMap_1_1 (p : TwistcarParams) (θ φ : ℝ) :
    reducedFullMap p θ φ 1 1 = 0 := by
  simp [reducedFullMap_def, Matrix.mul_apply, Fin.sum_univ_four]

@[simp] theorem reducedFullMap_2_0 (p : TwistcarParams) (θ φ : ℝ) :
    reducedFullMap p θ φ 2 0 = sin φ / (p.l₂ + p.l₁ * cos φ) := by
  simp [reducedFullMap_def, Matrix.mul_apply, Fin.sum_univ_four]

@[simp] theorem reducedFullMap_2_1 (p : TwistcarParams) (θ φ : ℝ) :
    reducedFullMap p θ φ 2 1 = -p.l₂ / (p.l₂ + p.l₁ * cos φ) := by
  simp [reducedFullMap_def, Matrix.mul_apply, Fin.sum_univ_four]

@[simp] theorem reducedFullMap_3_0 (p : TwistcarParams) (θ φ : ℝ) :
    reducedFullMap p θ φ 3 0 = 0 := by
  simp [reducedFullMap_def, Matrix.mul_apply, Fin.sum_univ_four]

@[simp] theorem reducedFullMap_3_1 (p : TwistcarParams) (θ φ : ℝ) :
    reducedFullMap p θ φ 3 1 = 1 := by
  simp [reducedFullMap_def, Matrix.mul_apply, Fin.sum_univ_four]

/-- The columns of `S_r(φ)` span the nullspace of `W_b(φ)` whenever `l₂ + l₁ cos φ ≠ 0`. -/
theorem bodyConstraintMatrix_mul_reducedBodyMap (p : TwistcarParams) (φ : ℝ)
    (hdenom : p.l₂ + p.l₁ * cos φ ≠ 0) :
    bodyConstraintMatrix p φ * reducedBodyMap p φ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  · field_simp [hdenom]; ring
  · field_simp [hdenom]; ring

/-- The columns of `S(θ, φ)` satisfy `W(q) S(θ, φ) = 0` whenever `l₂ + l₁ cos φ ≠ 0`. -/
theorem constraintMatrix_mul_reducedFullMap (p : TwistcarParams) (q : GenCoord)
    (hdenom : p.l₂ + p.l₁ * cos (q 3) ≠ 0) :
    constraintMatrix p q * reducedFullMap p (q 2) (q 3) = 0 := by
  rw [reducedFullMap_def, ← Matrix.mul_assoc, constraintMatrix_mul_bodyRotMatrix,
    bodyConstraintMatrix_mul_reducedBodyMap p (q 3) hdenom]

/-- Exact characterization of admissible generalized velocities: when `l₂ + l₁ cos φ ≠ 0`,
`W(q) q̇ = 0` holds if and only if `q̇ = S(θ, φ) v_r` for some `v_r = [v_∥, φ̇]ᵀ`. -/
theorem constraintMatrix_mulVec_eq_zero_iff (p : TwistcarParams) (q : GenCoord)
    (hdenom : p.l₂ + p.l₁ * cos (q 3) ≠ 0) (dq : GenVel) :
    (constraintMatrix p q).mulVec dq = 0 ↔
      ∃ vr : ReducedVel, dq = (reducedFullMap p (q 2) (q 3)).mulVec vr := by
  constructor
  · intro hW
    have h0 : -sin (q 2) * dq 0 + cos (q 2) * dq 1 = 0 := by
      simpa [constraintMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hW 0
    have h1 : -sin (q 2 + q 3) * dq 0 + cos (q 2 + q 3) * dq 1 +
        (p.l₂ + p.l₁ * cos (q 3)) * dq 2 + p.l₂ * dq 3 = 0 := by
      simpa [constraintMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hW 1
    refine ⟨![cos (q 2) * dq 0 + sin (q 2) * dq 1, dq 3], ?_⟩
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -dq 0 * sin_sq_add_cos_sq (q 2) - sin (q 2) * h0
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -dq 1 * sin_sq_add_cos_sq (q 2) + cos (q 2) * h0
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have h20 : reducedFullMap p (q 2) (q 3) ⟨2, by decide⟩ 0 =
          sin (q 3) / (p.l₂ + p.l₁ * cos (q 3)) := reducedFullMap_2_0 p (q 2) (q 3)
      have h21 : reducedFullMap p (q 2) (q 3) ⟨2, by decide⟩ 1 =
          -p.l₂ / (p.l₂ + p.l₁ * cos (q 3)) := reducedFullMap_2_1 p (q 2) (q 3)
      rw [show dq ⟨2, by decide⟩ = dq 2 from rfl, h20, h21]
      have h1' : -sin (q 3) * (cos (q 2) * dq 0 + sin (q 2) * dq 1) +
          (p.l₂ + p.l₁ * cos (q 3)) * dq 2 + p.l₂ * dq 3 = 0 := by
        rw [Real.sin_add, Real.cos_add] at h1
        linear_combination h1 - cos (q 3) * h0
      field_simp [hdenom]
      linear_combination h1'
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rintro ⟨vr, rfl⟩
    rw [Matrix.mulVec_mulVec, constraintMatrix_mul_reducedFullMap p q hdenom, Matrix.zero_mulVec]

/-- Reduced steering kinematic coefficient `s₁(φ) = sin φ / (l₂ + l₁ cos φ)`. -/
def redS1 (p : TwistcarParams) (φ : ℝ) : ℝ :=
  sin φ / (p.l₂ + p.l₁ * cos φ)

theorem redS1_def (p : TwistcarParams) (φ : ℝ) :
    redS1 p φ = sin φ / (p.l₂ + p.l₁ * cos φ) := rfl

/-- Reduced steering kinematic coefficient `s₂(φ) = -l₂ / (l₂ + l₁ cos φ)`. -/
def redS2 (p : TwistcarParams) (φ : ℝ) : ℝ :=
  -p.l₂ / (p.l₂ + p.l₁ * cos φ)

theorem redS2_def (p : TwistcarParams) (φ : ℝ) :
    redS2 p φ = -p.l₂ / (p.l₂ + p.l₁ * cos φ) := rfl

/-- Derivative `ds₁/dφ = (l₂ cos φ + l₁) / (l₂ + l₁ cos φ)²`. -/
def redDS1 (p : TwistcarParams) (φ : ℝ) : ℝ :=
  (p.l₂ * cos φ + p.l₁) / (p.l₂ + p.l₁ * cos φ) ^ 2

theorem redDS1_def (p : TwistcarParams) (φ : ℝ) :
    redDS1 p φ = (p.l₂ * cos φ + p.l₁) / (p.l₂ + p.l₁ * cos φ) ^ 2 := rfl

/-- Derivative `ds₂/dφ = -l₁ l₂ sin φ / (l₂ + l₁ cos φ)²`. -/
def redDS2 (p : TwistcarParams) (φ : ℝ) : ℝ :=
  -p.l₁ * p.l₂ * sin φ / (p.l₂ + p.l₁ * cos φ) ^ 2

theorem redDS2_def (p : TwistcarParams) (φ : ℝ) :
    redDS2 p φ = -p.l₁ * p.l₂ * sin φ / (p.l₂ + p.l₁ * cos φ) ^ 2 := rfl

/-- Constrained body yaw rate `θ̇ = s₁(φ) v_∥ + s₂(φ) φ̇`. -/
def redYawRate (p : TwistcarParams) (φ : ℝ) (vr : ReducedVel) : ℝ :=
  redS1 p φ * vr 0 + redS2 p φ * vr 1

theorem redYawRate_def (p : TwistcarParams) (φ : ℝ) (vr : ReducedVel) :
    redYawRate p φ vr = redS1 p φ * vr 0 + redS2 p φ * vr 1 := rfl

/-- Convective yaw-acceleration coefficient `(ds₁/dφ v_∥ + ds₂/dφ φ̇) φ̇`. -/
def redAlpha3 (p : TwistcarParams) (φ : ℝ) (vr : ReducedVel) : ℝ :=
  (redDS1 p φ * vr 0 + redDS2 p φ * vr 1) * vr 1

theorem redAlpha3_def (p : TwistcarParams) (φ : ℝ) (vr : ReducedVel) :
    redAlpha3 p φ vr = (redDS1 p φ * vr 0 + redDS2 p φ * vr 1) * vr 1 := rfl

/-- Time derivative `Ṡ(θ, φ, v_r) ∈ ℝ^{4 × 2}` along a constrained trajectory with
`θ̇ = (S_r(φ) v_r)_2` and `φ̇ = v_r(1)`. -/
def reducedFullMapDot (p : TwistcarParams) (θ φ : ℝ) (vr : ReducedVel) :
    Matrix (Fin 4) (Fin 2) ℝ :=
  let dθ := redYawRate p φ vr
  !![-dθ * sin θ, 0;
     dθ * cos θ, 0;
     redDS1 p φ * vr 1, redDS2 p φ * vr 1;
     0, 0]

theorem reducedFullMapDot_def (p : TwistcarParams) (θ φ : ℝ) (vr : ReducedVel) :
    reducedFullMapDot p θ φ vr =
      let dθ := redYawRate p φ vr
      !![-dθ * sin θ, 0;
         dθ * cos θ, 0;
         redDS1 p φ * vr 1, redDS2 p φ * vr 1;
         0, 0] := rfl

/-- Reduced `2 × 2` mass matrix `M_r(φ) = S(θ, φ)ᵀ M(q) S(θ, φ)` (independent of `x, y, θ`,
Section IV, Eq. (22)). -/
def reducedMassMatrix (p : TwistcarParams) (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let mTot := p.m₀ + p.m₁ + p.m₂
  let h2 := p.m₂ * p.b₂
  let i11 := p.m₀ * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.J₁ +
             p.m₂ * (p.l₁ ^ 2 + p.b₂ ^ 2 + 2 * p.l₁ * p.b₂ * cos φ) + p.J₂
  let i12 := p.m₂ * (p.b₂ ^ 2 + p.l₁ * p.b₂ * cos φ) + p.J₂
  let i22 := p.m₂ * p.b₂ ^ 2 + p.J₂
  let s₁ := redS1 p φ
  let s₂ := redS2 p φ
  let m00 := mTot - 2 * h2 * sin φ * s₁ + i11 * s₁ ^ 2
  let m01 := -h2 * sin φ * (s₂ + 1) + i11 * s₁ * s₂ + i12 * s₁
  let m11 := i11 * s₂ ^ 2 + 2 * i12 * s₂ + i22
  !![m00, m01;
     m01, m11]

theorem reducedMassMatrix_def (p : TwistcarParams) (φ : ℝ) :
    reducedMassMatrix p φ =
      let mTot := p.m₀ + p.m₁ + p.m₂
      let h2 := p.m₂ * p.b₂
      let i11 := p.m₀ * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.J₁ +
                 p.m₂ * (p.l₁ ^ 2 + p.b₂ ^ 2 + 2 * p.l₁ * p.b₂ * cos φ) + p.J₂
      let i12 := p.m₂ * (p.b₂ ^ 2 + p.l₁ * p.b₂ * cos φ) + p.J₂
      let i22 := p.m₂ * p.b₂ ^ 2 + p.J₂
      let s₁ := redS1 p φ
      let s₂ := redS2 p φ
      let m00 := mTot - 2 * h2 * sin φ * s₁ + i11 * s₁ ^ 2
      let m01 := -h2 * sin φ * (s₂ + 1) + i11 * s₁ * s₂ + i12 * s₁
      let m11 := i11 * s₂ ^ 2 + 2 * i12 * s₂ + i22
      !![m00, m01;
         m01, m11] := rfl

/-- Reduced Coriolis and centrifugal vector `B_r(φ, v_r) = Sᵀ M Ṡ v_r + Sᵀ B(q, S v_r) ∈ ℝ²`
(independent of `x, y, θ`, Section IV, Eq. (22)). -/
def reducedCoriolisVector (p : TwistcarParams) (φ : ℝ) (vr : ReducedVel) : Fin 2 → ℝ :=
  let h1 := p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁
  let h2 := p.m₂ * p.b₂
  let c12 := p.m₂ * p.l₁ * p.b₂ * sin φ
  let i11 := p.m₀ * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.J₁ +
             p.m₂ * (p.l₁ ^ 2 + p.b₂ ^ 2 + 2 * p.l₁ * p.b₂ * cos φ) + p.J₂
  let i12 := p.m₂ * (p.b₂ ^ 2 + p.l₁ * p.b₂ * cos φ) + p.J₂
  let s₁ := redS1 p φ
  let s₂ := redS2 p φ
  let dθ := redYawRate p φ vr
  let α3 := redAlpha3 p φ vr
  ![s₁ * (h1 + h2 * cos φ) * dθ * vr 0 + (i11 * s₁ - h2 * sin φ) * α3 -
      h1 * dθ ^ 2 - h2 * cos φ * (dθ + vr 1) ^ 2 - s₁ * c12 * (2 * dθ + vr 1) * vr 1,
    ((h1 + h2 * cos φ) * s₂ + h2 * cos φ) * dθ * vr 0 + (i11 * s₂ + i12) * α3 -
      s₂ * c12 * (2 * dθ + vr 1) * vr 1 + c12 * dθ ^ 2]

theorem reducedCoriolisVector_def (p : TwistcarParams) (φ : ℝ) (vr : ReducedVel) :
    reducedCoriolisVector p φ vr =
      let h1 := p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁
      let h2 := p.m₂ * p.b₂
      let c12 := p.m₂ * p.l₁ * p.b₂ * sin φ
      let i11 := p.m₀ * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.J₁ +
                 p.m₂ * (p.l₁ ^ 2 + p.b₂ ^ 2 + 2 * p.l₁ * p.b₂ * cos φ) + p.J₂
      let i12 := p.m₂ * (p.b₂ ^ 2 + p.l₁ * p.b₂ * cos φ) + p.J₂
      let s₁ := redS1 p φ
      let s₂ := redS2 p φ
      let dθ := redYawRate p φ vr
      let α3 := redAlpha3 p φ vr
      ![s₁ * (h1 + h2 * cos φ) * dθ * vr 0 + (i11 * s₁ - h2 * sin φ) * α3 -
          h1 * dθ ^ 2 - h2 * cos φ * (dθ + vr 1) ^ 2 - s₁ * c12 * (2 * dθ + vr 1) * vr 1,
        ((h1 + h2 * cos φ) * s₂ + h2 * cos φ) * dθ * vr 0 + (i11 * s₂ + i12) * α3 -
          s₂ * c12 * (2 * dθ + vr 1) * vr 1 + c12 * dθ ^ 2] := rfl

/-- Reduced viscous rolling dissipation vector `D_r(φ, v_r) = Sᵀ D(q, S v_r) ∈ ℝ²`
(independent of `x, y, θ`, Section IV, Eq. (22)). -/
def reducedDissipationVector (p : TwistcarParams) (φ : ℝ) (vr : ReducedVel) : Fin 2 → ℝ :=
  let s₁ := redS1 p φ
  let s₂ := redS2 p φ
  let f3 := cos φ + p.l₁ * sin φ * s₁
  let g3 := p.l₁ * sin φ * s₂
  ![p.c * ((2 + 2 * p.d ^ 2 * s₁ ^ 2 + f3 ^ 2) * vr 0 +
           (2 * p.d ^ 2 * s₁ * s₂ + f3 * g3) * vr 1),
    p.c * ((2 * p.d ^ 2 * s₁ * s₂ + f3 * g3) * vr 0 +
           (2 * p.d ^ 2 * s₂ ^ 2 + g3 ^ 2) * vr 1)]

theorem reducedDissipationVector_def (p : TwistcarParams) (φ : ℝ) (vr : ReducedVel) :
    reducedDissipationVector p φ vr =
      let s₁ := redS1 p φ
      let s₂ := redS2 p φ
      let f3 := cos φ + p.l₁ * sin φ * s₁
      let g3 := p.l₁ * sin φ * s₂
      ![p.c * ((2 + 2 * p.d ^ 2 * s₁ ^ 2 + f3 ^ 2) * vr 0 +
               (2 * p.d ^ 2 * s₁ * s₂ + f3 * g3) * vr 1),
        p.c * ((2 * p.d ^ 2 * s₁ * s₂ + f3 * g3) * vr 0 +
               (2 * p.d ^ 2 * s₂ ^ 2 + g3 ^ 2) * vr 1)] := rfl

/-- Reduced generalized force `F_r = Sᵀ F_q(τ) = [0, τ]ᵀ` (Section IV, Eq. (22)). -/
def reducedForce (τ : ℝ) : Fin 2 → ℝ :=
  ![0, τ]

theorem reducedForce_def (τ : ℝ) : reducedForce τ = ![0, τ] := rfl

private lemma massMatrix_entry (p : TwistcarParams) (q : GenCoord) (i j : Fin 4) :
    massMatrix p q i j =
      let mTot := p.m₀ + p.m₁ + p.m₂
      let h1 := p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁
      let h2 := p.m₂ * p.b₂
      let i11 := p.m₀ * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.J₁ +
                 p.m₂ * (p.l₁ ^ 2 + p.b₂ ^ 2 + 2 * p.l₁ * p.b₂ * cos (q 3)) + p.J₂
      let i12 := p.m₂ * (p.b₂ ^ 2 + p.l₁ * p.b₂ * cos (q 3)) + p.J₂
      let i22 := p.m₂ * p.b₂ ^ 2 + p.J₂
      let sθ := sin (q 2)
      let cθ := cos (q 2)
      let sθφ := sin (q 2 + q 3)
      let cθφ := cos (q 2 + q 3)
      match i, j with
      | 0, 0 | 1, 1 => mTot
      | 0, 2 | 2, 0 => -h1 * sθ - h2 * sθφ
      | 0, 3 | 3, 0 => -h2 * sθφ
      | 1, 2 | 2, 1 => h1 * cθ + h2 * cθφ
      | 1, 3 | 3, 1 => h2 * cθφ
      | 2, 2 => i11
      | 2, 3 | 3, 2 => i12
      | 3, 3 => i22
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma coriolisVector_entry (p : TwistcarParams) (q : GenCoord) (dq : GenVel) (i : Fin 4) :
    coriolisVector p q dq i =
      let h1 := p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁
      let h2 := p.m₂ * p.b₂
      let c12 := p.m₂ * p.l₁ * p.b₂ * sin (q 3)
      match i with
      | 0 => -h1 * cos (q 2) * dq 2 ^ 2 - h2 * cos (q 2 + q 3) * (dq 2 + dq 3) ^ 2
      | 1 => -h1 * sin (q 2) * dq 2 ^ 2 - h2 * sin (q 2 + q 3) * (dq 2 + dq 3) ^ 2
      | 2 => -c12 * (2 * dq 2 + dq 3) * dq 3
      | 3 => c12 * dq 2 ^ 2 := by
  fin_cases i <;> rfl

private lemma reducedMassMatrix_entry (p : TwistcarParams) (φ : ℝ) (i j : Fin 2) :
    reducedMassMatrix p φ i j =
      let mTot := p.m₀ + p.m₁ + p.m₂
      let h2 := p.m₂ * p.b₂
      let i11 := p.m₀ * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.J₁ +
                 p.m₂ * (p.l₁ ^ 2 + p.b₂ ^ 2 + 2 * p.l₁ * p.b₂ * cos φ) + p.J₂
      let i12 := p.m₂ * (p.b₂ ^ 2 + p.l₁ * p.b₂ * cos φ) + p.J₂
      let i22 := p.m₂ * p.b₂ ^ 2 + p.J₂
      let s₁ := redS1 p φ
      let s₂ := redS2 p φ
      match i, j with
      | 0, 0 => mTot - 2 * h2 * sin φ * s₁ + i11 * s₁ ^ 2
      | 0, 1 | 1, 0 => -h2 * sin φ * (s₂ + 1) + i11 * s₁ * s₂ + i12 * s₁
      | 1, 1 => i11 * s₂ ^ 2 + 2 * i12 * s₂ + i22 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma reducedFullMapDot_entry (p : TwistcarParams) (θ φ : ℝ) (vr : ReducedVel)
    (i : Fin 4) (j : Fin 2) :
    reducedFullMapDot p θ φ vr i j =
      let dθ := redYawRate p φ vr
      match i, j with
      | 0, 0 => -dθ * sin θ
      | 1, 0 => dθ * cos θ
      | 2, 0 => redDS1 p φ * vr 1
      | 2, 1 => redDS2 p φ * vr 1
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Projection identity `M_r(φ) = S(θ, φ)ᵀ M(q) S(θ, φ)`. -/
theorem reducedMassMatrix_eq (p : TwistcarParams) (q : GenCoord) :
    reducedMassMatrix p (q 3) =
      (reducedFullMap p (q 2) (q 3))ᵀ * massMatrix p q * reducedFullMap p (q 2) (q 3) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      reducedMassMatrix_entry, redS1, massMatrix_entry, reducedFullMap_0_0, reducedFullMap_1_0,
      reducedFullMap_2_0, reducedFullMap_3_0]
    rw [Real.sin_add, Real.cos_add]
    linear_combination -(p.m₀ + p.m₁ + p.m₂ -
      2 * (p.m₂ * p.b₂) * sin (q 3) * (sin (q 3) / (p.l₂ + p.l₁ * cos (q 3)))) *
      sin_sq_add_cos_sq (q 2)
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_four, reducedMassMatrix_entry, redS1, redS2, massMatrix_entry,
      reducedFullMap_0_0, reducedFullMap_0_1, reducedFullMap_1_0, reducedFullMap_1_1,
      reducedFullMap_2_0, reducedFullMap_2_1, reducedFullMap_3_0, reducedFullMap_3_1]
    rw [Real.sin_add, Real.cos_add]
    linear_combination (p.m₂ * p.b₂) * sin (q 3) *
      (-p.l₂ / (p.l₂ + p.l₁ * cos (q 3)) + 1) * sin_sq_add_cos_sq (q 2)
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_four, reducedMassMatrix_entry, redS1, redS2, massMatrix_entry,
      reducedFullMap_0_0, reducedFullMap_0_1, reducedFullMap_1_0, reducedFullMap_1_1,
      reducedFullMap_2_0, reducedFullMap_2_1, reducedFullMap_3_0, reducedFullMap_3_1]
    rw [Real.sin_add, Real.cos_add]
    linear_combination (p.m₂ * p.b₂) * sin (q 3) *
      (-p.l₂ / (p.l₂ + p.l₁ * cos (q 3)) + 1) * sin_sq_add_cos_sq (q 2)
  · simp only [Fin.mk_one, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      reducedMassMatrix_entry, redS2, massMatrix_entry, reducedFullMap_0_1, reducedFullMap_1_1,
      reducedFullMap_2_1, reducedFullMap_3_1]
    ring

/-- Projection identity `B_r(φ, v_r) = Sᵀ (M(q) Ṡ v_r + B(q, S v_r))`. -/
theorem reducedCoriolisVector_eq (p : TwistcarParams) (q : GenCoord) (vr : ReducedVel) :
    reducedCoriolisVector p (q 3) vr =
      (reducedFullMap p (q 2) (q 3))ᵀ.mulVec
        ((massMatrix p q).mulVec ((reducedFullMapDot p (q 2) (q 3) vr).mulVec vr) +
          coriolisVector p q ((reducedFullMap p (q 2) (q 3)).mulVec vr)) := by
  ext i
  rw [reducedCoriolisVector_def]
  dsimp only
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply,
      Fin.sum_univ_four, Fin.sum_univ_two, massMatrix_entry, coriolisVector_entry,
      reducedFullMapDot_entry, redS1, redS2, redDS1, redDS2, redYawRate, redAlpha3,
      reducedFullMap_0_0, reducedFullMap_1_0, reducedFullMap_2_0, reducedFullMap_2_1,
      reducedFullMap_3_0, reducedFullMap_3_1, Matrix.cons_val_zero,
      div_eq_mul_inv, ← inv_pow]
    rw [Real.sin_add, Real.cos_add]
    set s₁ := sin (q 3) * (p.l₂ + p.l₁ * cos (q 3))⁻¹
    set s₂ := -p.l₂ * (p.l₂ + p.l₁ * cos (q 3))⁻¹
    set ds₁ := (p.l₂ * cos (q 3) + p.l₁) * (p.l₂ + p.l₁ * cos (q 3))⁻¹ ^ 2
    set ds₂ := -p.l₁ * p.l₂ * sin (q 3) * (p.l₂ + p.l₁ * cos (q 3))⁻¹ ^ 2
    set dθ := s₁ * vr 0 + s₂ * vr 1
    set α3 := (ds₁ * vr 0 + ds₂ * vr 1) * vr 1
    set h1 := p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁
    set h2 := p.m₂ * p.b₂
    linear_combination
      -(s₁ * (h1 + h2 * cos (q 3)) * dθ * vr 0 - h2 * sin (q 3) * α3 - h1 * dθ ^ 2 -
        h2 * cos (q 3) * (dθ + vr 1) ^ 2) * sin_sq_add_cos_sq (q 2)
  · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply,
      Fin.sum_univ_four, Fin.sum_univ_two, massMatrix_entry, coriolisVector_entry,
      reducedFullMapDot_entry, redS1, redS2, redDS1, redDS2, redYawRate, redAlpha3,
      reducedFullMap_0_1, reducedFullMap_1_1, reducedFullMap_2_0, reducedFullMap_2_1,
      reducedFullMap_3_0, reducedFullMap_3_1, Matrix.cons_val_zero, Matrix.cons_val_one,
      div_eq_mul_inv, ← inv_pow]
    rw [Real.sin_add, Real.cos_add]
    set s₁ := sin (q 3) * (p.l₂ + p.l₁ * cos (q 3))⁻¹
    set s₂ := -p.l₂ * (p.l₂ + p.l₁ * cos (q 3))⁻¹
    set dθ := s₁ * vr 0 + s₂ * vr 1
    set h1 := p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁
    set h2 := p.m₂ * p.b₂
    linear_combination
      -(((h1 + h2 * cos (q 3)) * s₂ + h2 * cos (q 3)) * dθ * vr 0) * sin_sq_add_cos_sq (q 2)

private lemma rollJac1_mulVec_reducedFullMap (p : TwistcarParams) (q : GenCoord) (vr : ReducedVel) :
    (rollJac1 p q).mulVec ((reducedFullMap p (q 2) (q 3)).mulVec vr) =
      ![vr 0 - p.d * ((sin (q 3) / (p.l₂ + p.l₁ * cos (q 3))) * vr 0 +
        (-p.l₂ / (p.l₂ + p.l₁ * cos (q 3))) * vr 1)] := by
  ext i
  fin_cases i
  simp [rollJac1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  linear_combination vr 0 * sin_sq_add_cos_sq (q 2)

private lemma rollJac2_mulVec_reducedFullMap (p : TwistcarParams) (q : GenCoord) (vr : ReducedVel) :
    (rollJac2 p q).mulVec ((reducedFullMap p (q 2) (q 3)).mulVec vr) =
      ![vr 0 + p.d * ((sin (q 3) / (p.l₂ + p.l₁ * cos (q 3))) * vr 0 +
        (-p.l₂ / (p.l₂ + p.l₁ * cos (q 3))) * vr 1)] := by
  ext i
  fin_cases i
  simp [rollJac2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  linear_combination vr 0 * sin_sq_add_cos_sq (q 2)

private lemma rollJac3_mulVec_reducedFullMap (p : TwistcarParams) (q : GenCoord) (vr : ReducedVel) :
    (rollJac3 p q).mulVec ((reducedFullMap p (q 2) (q 3)).mulVec vr) =
      ![(cos (q 3) + p.l₁ * sin (q 3) * (sin (q 3) / (p.l₂ + p.l₁ * cos (q 3)))) * vr 0 +
        (p.l₁ * sin (q 3) * (-p.l₂ / (p.l₂ + p.l₁ * cos (q 3)))) * vr 1] := by
  ext i
  fin_cases i
  simp only [rollJac3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
    reducedFullMap_0_0, reducedFullMap_0_1, reducedFullMap_1_0, reducedFullMap_1_1,
    reducedFullMap_2_0, reducedFullMap_2_1, reducedFullMap_3_0, reducedFullMap_3_1,
    Matrix.of_apply, Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.zero_eta]
  rw [Real.sin_add, Real.cos_add]
  linear_combination cos (q 3) * vr 0 * sin_sq_add_cos_sq (q 2)

/-- Projection identity `D_r(φ, v_r) = Sᵀ D(q, S v_r)`. -/
theorem reducedDissipationVector_eq (p : TwistcarParams) (q : GenCoord) (vr : ReducedVel) :
    reducedDissipationVector p (q 3) vr =
      (reducedFullMap p (q 2) (q 3))ᵀ.mulVec
        (dissipationVector p q ((reducedFullMap p (q 2) (q 3)).mulVec vr)) := by
  set S := reducedFullMap p (q 2) (q 3)
  rw [dissipationVector_def, dissipationMatrix_def, Matrix.smul_mulVec, Matrix.mulVec_smul,
    Matrix.add_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
    ← Matrix.mulVec_mulVec (S.mulVec vr), ← Matrix.mulVec_mulVec (S.mulVec vr),
    ← Matrix.mulVec_mulVec (S.mulVec vr),
    rollJac1_mulVec_reducedFullMap, rollJac2_mulVec_reducedFullMap, rollJac3_mulVec_reducedFullMap]
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, Pi.add_apply, smul_eq_mul, S,
      reducedDissipationVector_def, redS1, redS2, rollJac1_def, rollJac2_def, rollJac3_def,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four, Fin.sum_univ_one,
      reducedFullMap_0_0, reducedFullMap_0_1, reducedFullMap_1_0, reducedFullMap_1_1,
      reducedFullMap_2_0, reducedFullMap_2_1, reducedFullMap_3_0, reducedFullMap_3_1,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  · rw [Real.sin_add, Real.cos_add]
    linear_combination
      -(p.c * (2 * vr 0 + cos (q 3) * ((cos (q 3) +
        p.l₁ * sin (q 3) * (sin (q 3) / (p.l₂ + p.l₁ * cos (q 3)))) * vr 0 +
        p.l₁ * sin (q 3) * (-p.l₂ / (p.l₂ + p.l₁ * cos (q 3))) * vr 1))) *
        sin_sq_add_cos_sq (q 2)
  · ring

/-- Projection identity `S(θ, φ)ᵀ F_q(τ) = [0, τ]ᵀ`. -/
theorem reducedFullMap_transpose_mulVec_genForce (p : TwistcarParams) (θ φ τ : ℝ) :
    (reducedFullMap p θ φ)ᵀ.mulVec (genForce τ) = reducedForce τ := by
  ext i
  fin_cases i <;>
    simp [reducedForce_def, genForce_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Constraint force annihilation: `S(θ, φ)ᵀ W(q)ᵀ = 0` whenever `l₂ + l₁ cos φ ≠ 0`. -/
theorem reducedFullMap_transpose_mul_constraintMatrix_transpose (p : TwistcarParams)
    (q : GenCoord) (hdenom : p.l₂ + p.l₁ * cos (q 3) ≠ 0) :
    (reducedFullMap p (q 2) (q 3))ᵀ * (constraintMatrix p q)ᵀ = 0 := by
  rw [← Matrix.transpose_mul, constraintMatrix_mul_reducedFullMap p q hdenom,
    Matrix.transpose_zero]

/-- Reduced equations of motion (Section IV, Eq. (22)): projecting the constrained DAE
`M q̈ + B + D = F_q(τ) + Wᵀ Λ` onto `S(θ, φ)ᵀ` eliminates the constraint forces `Wᵀ Λ` and yields
`M_r(φ) v̇_r + B_r(φ, v_r) + D_r(φ, v_r) = F_r`. -/
theorem reduced_equations_of_motion (p : TwistcarParams) (q : GenCoord) (dq ddq : GenVel)
    (τ : ℝ) (Λ : Fin 2 → ℝ) (vr dvr : ReducedVel)
    (hdenom : p.l₂ + p.l₁ * cos (q 3) ≠ 0)
    (hdyn : SatisfiesConstrainedDyn p q dq ddq τ Λ)
    (hdq : dq = (reducedFullMap p (q 2) (q 3)).mulVec vr)
    (hddq : ddq = (reducedFullMap p (q 2) (q 3)).mulVec dvr +
      (reducedFullMapDot p (q 2) (q 3) vr).mulVec vr) :
    (reducedMassMatrix p (q 3)).mulVec dvr +
      reducedCoriolisVector p (q 3) vr +
      reducedDissipationVector p (q 3) vr =
      reducedForce τ := by
  set S := reducedFullMap p (q 2) (q 3)
  rw [satisfiesConstrainedDyn_def] at hdyn
  have hproj : Sᵀ.mulVec ((massMatrix p q).mulVec ddq +
      coriolisVector p q dq + dissipationVector p q dq) =
      Sᵀ.mulVec (genForce τ + (constraintMatrix p q)ᵀ.mulVec Λ) :=
    congrArg Sᵀ.mulVec hdyn
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_mulVec Λ Sᵀ (constraintMatrix p q)ᵀ,
    reducedFullMap_transpose_mul_constraintMatrix_transpose p q hdenom,
    Matrix.zero_mulVec, add_zero, reducedFullMap_transpose_mulVec_genForce] at hproj
  rw [hddq, hdq, Matrix.mulVec_add, Matrix.mulVec_add] at hproj
  have hM : Sᵀ.mulVec ((massMatrix p q).mulVec (S.mulVec dvr)) =
      (reducedMassMatrix p (q 3)).mulVec dvr := by
    rw [reducedMassMatrix_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hM, add_assoc ((reducedMassMatrix p (q 3)).mulVec dvr),
    ← Matrix.mulVec_add, ← reducedCoriolisVector_eq, ← reducedDissipationVector_eq] at hproj
  exact hproj

/-- First-principles entrywise time derivative of `S(θ(s), φ(s))` along a trajectory satisfying
`θ̇ = s₁(φ) v_∥ + s₂(φ) φ̇` and `φ̇ = v_r(1)` whenever `l₂ + l₁ cos φ(t) ≠ 0` (Section IV). -/
theorem reducedFullMap_hasDerivAt (p : TwistcarParams) (θ φ : ℝ → ℝ) (vr : ℝ → ReducedVel)
    (t : ℝ)
    (hθ : HasDerivAt θ (redYawRate p (φ t) (vr t)) t)
    (hφ : HasDerivAt φ (vr t 1) t)
    (hdenom : p.l₂ + p.l₁ * cos (φ t) ≠ 0) :
    ∀ i : Fin 4, ∀ j : Fin 2,
      HasDerivAt (fun s => reducedFullMap p (θ s) (φ s) i j)
        (reducedFullMapDot p (θ t) (φ t) (vr t) i j) t := by
  have hsinφ : HasDerivAt (fun s => sin (φ s)) (cos (φ t) * vr t 1) t :=
    HasDerivAt.sin hφ
  have hcosφ : HasDerivAt (fun s => cos (φ s)) (-sin (φ t) * vr t 1) t :=
    HasDerivAt.cos hφ
  have hden : HasDerivAt (fun s => p.l₂ + p.l₁ * cos (φ s))
      (p.l₁ * (-sin (φ t) * vr t 1)) t :=
    (hcosφ.const_mul p.l₁).const_add p.l₂
  intro i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, reducedFullMap_0_0, reducedFullMapDot_entry]
    convert HasDerivAt.cos hθ using 1
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, reducedFullMap_0_1, reducedFullMapDot_entry]
    exact hasDerivAt_const t (0 : ℝ)
  · simp only [Fin.mk_one, Fin.zero_eta, reducedFullMap_1_0, reducedFullMapDot_entry]
    convert HasDerivAt.sin hθ using 1
    ring
  · simp only [Fin.mk_one, reducedFullMap_1_1, reducedFullMapDot_entry]
    exact hasDerivAt_const t (0 : ℝ)
  · simp only [Fin.reduceFinMk, Fin.zero_eta, reducedFullMap_2_0, reducedFullMapDot_entry,
      redDS1_def]
    convert hsinφ.div hden hdenom using 1
    have hnum :
        cos (φ t) * vr t 1 * (p.l₂ + p.l₁ * cos (φ t)) -
            sin (φ t) * (p.l₁ * (-sin (φ t) * vr t 1)) =
          (p.l₂ * cos (φ t) + p.l₁) * vr t 1 := by
      linear_combination p.l₁ * vr t 1 * sin_sq_add_cos_sq (φ t)
    rw [hnum]
    ring
  · simp only [Fin.reduceFinMk, Fin.mk_one, reducedFullMap_2_1, reducedFullMapDot_entry,
      redDS2_def]
    convert (hasDerivAt_const t (-p.l₂)).div hden hdenom using 1
    field_simp [hdenom]
    ring
  · simp only [Fin.reduceFinMk, Fin.zero_eta, reducedFullMap_3_0, reducedFullMapDot_entry]
    exact hasDerivAt_const t (0 : ℝ)
  · simp only [Fin.reduceFinMk, Fin.mk_one, reducedFullMap_3_1, reducedFullMapDot_entry]
    exact hasDerivAt_const t (1 : ℝ)

/-- Product rule for constrained generalized acceleration `q̈ = S(θ, φ) v̇_r + Ṡ(θ, φ, v_r) v_r`
along a trajectory whenever `l₂ + l₁ cos φ(t) ≠ 0` (Section IV). -/
theorem reduced_acc_of_hasDerivAt (p : TwistcarParams) (θ φ : ℝ → ℝ) (vr dvr : ℝ → ReducedVel)
    (t : ℝ)
    (hθ : HasDerivAt θ (redYawRate p (φ t) (vr t)) t)
    (hφ : HasDerivAt φ (vr t 1) t)
    (hvr : HasDerivAt vr (dvr t) t)
    (hdenom : p.l₂ + p.l₁ * cos (φ t) ≠ 0) :
    HasDerivAt (fun s => (reducedFullMap p (θ s) (φ s)).mulVec (vr s))
      ((reducedFullMap p (θ t) (φ t)).mulVec (dvr t) +
        (reducedFullMapDot p (θ t) (φ t) (vr t)).mulVec (vr t)) t := by
  have hS := reducedFullMap_hasDerivAt p θ φ vr t hθ hφ hdenom
  have hv : ∀ j : Fin 2, HasDerivAt (fun s => vr s j) (dvr t j) t :=
    fun j => (hasDerivAt_pi.mp hvr) j
  refine hasDerivAt_pi.mpr fun i => ?_
  have hrow :
      HasDerivAt
        (fun s => reducedFullMap p (θ s) (φ s) i 0 * vr s 0 +
          reducedFullMap p (θ s) (φ s) i 1 * vr s 1)
        ((reducedFullMapDot p (θ t) (φ t) (vr t) i 0 * vr t 0 +
            reducedFullMap p (θ t) (φ t) i 0 * dvr t 0) +
          (reducedFullMapDot p (θ t) (φ t) (vr t) i 1 * vr t 1 +
            reducedFullMap p (θ t) (φ t) i 1 * dvr t 1)) t :=
    ((hS i 0).mul (hv 0)).add ((hS i 1).mul (hv 1))
  convert hrow using 1
  · ext s
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

end

end

end Papers.arxiv_2506_19112
