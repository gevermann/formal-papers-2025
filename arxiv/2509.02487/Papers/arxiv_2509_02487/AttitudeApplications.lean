module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayur Sawant, Abdelhamid Tayebi,
   "Constrained Stabilization on the n-Sphere with Conic and Star-shaped Constraints",
   arXiv:2509.02487v1, https://arxiv.org/abs/2509.02487v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Constrained Attitude Stabilization on $\mathbb{S}^2$ and $\mathbb{S}^3$

Lean 4 formalization under standard Lean axioms of the attitude-control applications in Section 6
of Mayur Sawant and Abdelhamid Tayebi, *Constrained Stabilization on the $n$-Sphere with Conic and
Star-shaped Constraints* (`arXiv:2509.02487`, `main.tex`).

## Main declarations

- **Spherical tangent projection**: `Papers.«arxiv-2509.02487».projMatrix`,
  `Papers.«arxiv-2509.02487».projMatrix_def`, `Papers.«arxiv-2509.02487».projMatrix_apply`,
  `Papers.«arxiv-2509.02487».projMatrix_mulVec`,
  `Papers.«arxiv-2509.02487».projMatrix_transpose`,
  `Papers.«arxiv-2509.02487».projMatrix_mulVec_self`,
  `Papers.«arxiv-2509.02487».dotProduct_projMatrix_mulVec`,
  `Papers.«arxiv-2509.02487».projMatrix_mul_self`.
- **Reduced attitude control on $\mathbb{S}^2$**: `Papers.«arxiv-2509.02487».e3`,
  `Papers.«arxiv-2509.02487».reducedPointing`, `Papers.«arxiv-2509.02487».reducedPointing_def`,
  `Papers.«arxiv-2509.02487».reducedPointing_apply`,
  `Papers.«arxiv-2509.02487».reducedPointing_dotProduct_self`,
  `Papers.«arxiv-2509.02487».reducedPointing_mem_unitSphere`,
  `Papers.«arxiv-2509.02487».neg_crossProductMatrix_sq_eq_projMatrix`,
  `Papers.«arxiv-2509.02487».hasDerivAt_reducedPointing`,
  `Papers.«arxiv-2509.02487».reducedAttitude_closedLoop`.
- **Unit-quaternion attitude control on $\mathbb{S}^3$**:
  `Papers.«arxiv-2509.02487».quatKinematicMatrix`,
  `Papers.«arxiv-2509.02487».quatKinematicMatrix_def`,
  `Papers.«arxiv-2509.02487».quatKinematicMatrix_zero`,
  `Papers.«arxiv-2509.02487».quatKinematicMatrix_succ`,
  `Papers.«arxiv-2509.02487».quatKinematicMatrix_mulVec`,
  `Papers.«arxiv-2509.02487».quatKinematicMatrix_transpose_mulVec`,
  `Papers.«arxiv-2509.02487».quatKinematicMatrix_transpose_mul_self`,
  `Papers.«arxiv-2509.02487».quatKinematicMatrix_mul_transpose`,
  `Papers.«arxiv-2509.02487».fullAttitude_closedLoop`.
- **Concrete witnesses**: `Papers.«arxiv-2509.02487».witnessRotX`,
  `Papers.«arxiv-2509.02487».witnessRotX_zero`, `Papers.«arxiv-2509.02487».witnessRotX_mem_SO3`,
  `Papers.«arxiv-2509.02487».witnessSO3_one_mem_unitSphere`,
  `Papers.«arxiv-2509.02487».witnessSO3_one_proj`,
  `Papers.«arxiv-2509.02487».witnessSO3_one_closedLoop`,
  `Papers.«arxiv-2509.02487».witnessQuatTarget`,
  `Papers.«arxiv-2509.02487».witnessQuatTarget_unit`,
  `Papers.«arxiv-2509.02487».witnessQuatTarget_identities`,
  `Papers.«arxiv-2509.02487».witnessQuatTarget_closedLoop`,
  `Papers.«arxiv-2509.02487».witnessQuatObstacle`,
  `Papers.«arxiv-2509.02487».witnessQuatObstacle_unit`,
  `Papers.«arxiv-2509.02487».witnessQuatObstacle_identities`,
  `Papers.«arxiv-2509.02487».witnessQuatObstacle_closedLoop`.

## Source correspondence

From `main.tex`:
- Section 2 (`\label{notations}`, `\label{orthogonal_projection_operator_formula}`):
  `projMatrix`, `projMatrix_mulVec`.
- Section 3 (`\label{section:n-sphere-problem-formulation}`, `\label{system_dynamics}`):
  closed-loop spherical kinematics $\dot{\mathbf{x}} = \mathbf{P}(\mathbf{x})\mathbf{u}$.
- Section 6.1 (`\label{section:application}`, `\label{rotation_matrix_dynamics}`,
  `\label{xdot_expression_rotation_matrix}`, `\label{angular_velocity_reduced_attitude_control}`):
  `e3`, `reducedPointing`, `reducedPointing_mem_unitSphere`,
  `neg_crossProductMatrix_sq_eq_projMatrix`, `hasDerivAt_reducedPointing`,
  `reducedAttitude_closedLoop`.
- Section 6.2 (`\label{quaternion_kinematics}`, `\label{omega_representation_using_control_u}`):
  `quatKinematicMatrix`, `quatKinematicMatrix_transpose_mul_self`,
  `quatKinematicMatrix_mul_transpose`, `fullAttitude_closedLoop`.
- Section 7.3 (simulation vectors $\mathbf{x}_d = [1, 0, 0, 0]^\top$ and
  $\mathbf{g}_1 = [-0.5, -0.5, -0.5, -0.5]^\top$): `witnessQuatTarget_*`,
  `witnessQuatObstacle_*`.
-/

@[expose] public section

namespace Papers.arxiv_2509_02487

open Matrix

/-! ### Orthogonal projection onto the spherical tangent space -/

section Projection

/-- Orthogonal projection matrix $\mathbf{P}(\mathbf{x}) = \mathbf{I}_m - \mathbf{x}\mathbf{x}^\top$
onto the tangent hyperplane $\mathbf{x}^\perp \subset \mathbb{R}^m$. -/
def projMatrix {m : ℕ} (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - Matrix.vecMulVec x x

/-- Definitional expansion of `projMatrix`. -/
theorem projMatrix_def {m : ℕ} (x : Fin m → ℝ) :
    projMatrix x = 1 - Matrix.vecMulVec x x := rfl

/-- Entrywise evaluation of `projMatrix`. -/
@[simp, grind =]
theorem projMatrix_apply {m : ℕ} (x : Fin m → ℝ) (i j : Fin m) :
    projMatrix x i j = if i = j then 1 - x i * x j else -(x i * x j) := by
  by_cases h : i = j <;> simp [projMatrix, Matrix.vecMulVec_apply, h]

/-- Action of `projMatrix`: `(projMatrix x) *ᵥ u = u - (x ⬝ᵥ u) • x`. -/
@[simp, grind =]
theorem projMatrix_mulVec {m : ℕ} (x u : Fin m → ℝ) :
    projMatrix x *ᵥ u = u - (x ⬝ᵥ u) • x := by
  rw [projMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul]

/-- `projMatrix` is symmetric. -/
@[simp]
theorem projMatrix_transpose {m : ℕ} (x : Fin m → ℝ) :
    (projMatrix x)ᵀ = projMatrix x := by
  ext i j
  simp [eq_comm, mul_comm]

/-- For a unit vector `x` (`x ⬝ᵥ x = 1`), `x` lies in the kernel of `projMatrix x`. -/
theorem projMatrix_mulVec_self {m : ℕ} {x : Fin m → ℝ} (hx : x ⬝ᵥ x = 1) :
    projMatrix x *ᵥ x = 0 := by
  rw [projMatrix_mulVec, hx, one_smul, sub_self]

/-- For a unit vector `x` (`x ⬝ᵥ x = 1`), `projMatrix x *ᵥ u` is orthogonal to `x`. -/
theorem dotProduct_projMatrix_mulVec {m : ℕ} {x : Fin m → ℝ} (hx : x ⬝ᵥ x = 1) (u : Fin m → ℝ) :
    x ⬝ᵥ (projMatrix x *ᵥ u) = 0 := by
  rw [projMatrix_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hx, mul_one, sub_self]

/-- For a unit vector `x` (`x ⬝ᵥ x = 1`), `projMatrix x` is idempotent. -/
theorem projMatrix_mul_self {m : ℕ} {x : Fin m → ℝ} (hx : x ⬝ᵥ x = 1) :
    projMatrix x * projMatrix x = projMatrix x := by
  refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  rw [← Matrix.mulVec_mulVec, projMatrix_mulVec, projMatrix_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hx, mul_one, sub_self, zero_smul, sub_zero]

end Projection

/-! ### Section 6.1: Reduced attitude control on $\mathbb{S}^2$ -/

section ReducedAttitude

/-- Third standard basis vector $\mathbf{e}_3 = [0, 0, 1]^\top$ in $\mathbb{R}^3$. -/
def e3 : Fin 3 → ℝ := ![0, 0, 1]

/-- Definitional expansion of `e3`. -/
theorem e3_def : e3 = ![0, 0, 1] := rfl

@[simp, grind =] theorem e3_zero : e3 0 = 0 := rfl
@[simp, grind =] theorem e3_one : e3 1 = 0 := rfl
@[simp, grind =] theorem e3_two : e3 2 = 1 := rfl

/-- The third standard basis vector `e3` has unit dot-product norm. -/
@[simp]
theorem e3_dotProduct_self : e3 ⬝ᵥ e3 = 1 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- Reduced attitude pointing direction $\mathbf{x} = \mathbf{R}^\top \mathbf{e}_3$ in the body
frame for a rotation matrix `R`. -/
def reducedPointing (R : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ := Rᵀ *ᵥ e3

/-- Definitional expansion of `reducedPointing`. -/
theorem reducedPointing_def (R : Matrix (Fin 3) (Fin 3) ℝ) :
    reducedPointing R = Rᵀ *ᵥ e3 := rfl

/-- `reducedPointing R` equals the third row of `R`. -/
@[simp, grind =]
theorem reducedPointing_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    reducedPointing R i = R 2 i := by
  simp [reducedPointing, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- For `R ∈ SO(3)`, the reduced pointing direction `reducedPointing R` has unit dot-product
norm. -/
theorem reducedPointing_dotProduct_self {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    reducedPointing R ⬝ᵥ reducedPointing R = 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hR
  rw [reducedPointing_def, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.mulVec_mulVec, hR.1, Matrix.one_mulVec, e3_dotProduct_self]

/-- For `R ∈ SO(3)`, the reduced pointing vector `Rᵀ *ᵥ e3` lies on the unit sphere
$\mathbb{S}^2$ in `EuclideanSpace ℝ (Fin 3)`. -/
theorem reducedPointing_mem_unitSphere {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ‖(WithLp.toLp 2 (reducedPointing R) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 (reducedPointing R) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [dotProduct, sq] using reducedPointing_dotProduct_self hR
  nlinarith [norm_nonneg (WithLp.toLp 2 (reducedPointing R) : EuclideanSpace ℝ (Fin 3))]

/-- For every unit vector `x : Fin 3 → ℝ` (`x ⬝ᵥ x = 1`),
`-(\widehat{x})^2 = I₃ - x xᵀ = P(x)`. -/
theorem neg_crossProductMatrix_sq_eq_projMatrix {x : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) :
    -(TauCeti.crossProductMatrix ℝ x) ^ 2 = projMatrix x := by
  rw [dotProduct, Fin.sum_univ_three] at hx
  ext i j
  rw [Matrix.neg_apply, pow_two, Matrix.mul_apply, projMatrix_apply,
    TauCeti.crossProductMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> linarith

section Calculus

open scoped Matrix.Norms.Elementwise

private noncomputable def reducedPointingCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.mkContinuous
    { toFun := reducedPointing
      map_add' := fun A B ↦ by
        rw [reducedPointing_def, Matrix.transpose_add, Matrix.add_mulVec]; rfl
      map_smul' := fun c A ↦ by
        rw [reducedPointing_def, Matrix.transpose_smul, Matrix.smul_mulVec]; rfl }
    1 fun M ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg M)]
      intro i
      simpa [reducedPointing_apply] using Matrix.norm_apply_le_norm M

/-- Kinematic derivative of the reduced pointing direction: if `R` satisfies `Ṙ(t) = R(t) ω^`,
then `(Rᵀ e₃)̇(t) = (R(t)ᵀ e₃) × ω`. -/
theorem hasDerivAt_reducedPointing {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ω : Fin 3 → ℝ} {t : ℝ}
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ ω) t) :
    HasDerivAt (fun s ↦ (R s)ᵀ *ᵥ e3) (reducedPointing (R t) ⨯₃ ω) t := by
  have hL := reducedPointingCLM.hasFDerivAt.comp_hasDerivAt t hR
  have hval : reducedPointingCLM (R t * TauCeti.crossProductMatrix ℝ ω) =
      reducedPointing (R t) ⨯₃ ω := by
    change (R t * TauCeti.crossProductMatrix ℝ ω)ᵀ *ᵥ e3 = reducedPointing (R t) ⨯₃ ω
    rw [Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix, Matrix.neg_mul,
      Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← reducedPointing_def,
      TauCeti.crossProductMatrix_mulVec, cross_anticomm]
  rw [← hval]; exact hL

/-- Closed-loop reduced attitude kinematics on $\mathbb{S}^2$: setting `ω t = -(x t × u (x t))`
along `x s = (R s)ᵀ *ᵥ e3` with `R t ∈ SO(3)` yields `ẋ(t) = P(x(t)) u(x(t))`. -/
theorem reducedAttitude_closedLoop {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {x ω : ℝ → Fin 3 → ℝ} {u : (Fin 3 → ℝ) → Fin 3 → ℝ} {t : ℝ}
    (hx : ∀ s, x s = (R s)ᵀ *ᵥ e3)
    (hRso : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (ω t)) t)
    (hω : ω t = -(x t ⨯₃ u (x t))) :
    HasDerivAt x (projMatrix (x t) *ᵥ u (x t)) t := by
  have hdx := hasDerivAt_reducedPointing hR
  have hxfn : (fun s ↦ (R s)ᵀ *ᵥ e3) = x := funext fun s ↦ (hx s).symm
  have hx0 : reducedPointing (R t) = x t := by rw [reducedPointing_def, ← hx t]
  have hx_unit : x t ⬝ᵥ x t = 1 := hx0 ▸ reducedPointing_dotProduct_self hRso
  have hrhs : reducedPointing (R t) ⨯₃ ω t = projMatrix (x t) *ᵥ u (x t) := by
    rw [hx0, hω, LinearMap.map_neg, ← TauCeti.crossProductMatrix_mulVec,
      ← TauCeti.crossProductMatrix_mulVec, ← Matrix.neg_mulVec, Matrix.mulVec_mulVec,
      neg_mul, ← pow_two, neg_crossProductMatrix_sq_eq_projMatrix hx_unit]
  rw [hxfn, hrhs] at hdx; exact hdx

end Calculus

end ReducedAttitude

/-! ### Section 6.2: Full attitude control using the unit quaternion on $\mathbb{S}^3$ -/

section FullAttitude

/-- Unit-quaternion kinematic matrix $\mathbf{A}(\mathbf{x}) = \begin{bmatrix} -\mathbf{q}^\top \\
\eta \mathbf{I}_3 + \mathbf{q}^\times \end{bmatrix}$ for `x = ![η, q 0, q 1, q 2]`. -/
def quatKinematicMatrix (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (match i with
    | 0 => ![-x 1, -x 2, -x 3]
    | 1 => ![x 0, -x 3, x 2]
    | 2 => ![x 3, x 0, -x 1]
    | 3 => ![-x 2, x 1, x 0]) j

/-- Definitional expansion of `SphereStabilization.quatKinematicMatrix`. -/
theorem quatKinematicMatrix_def (x : Fin 4 → ℝ) :
    quatKinematicMatrix x = Matrix.of fun i j ↦ (match i with
      | 0 => ![-x 1, -x 2, -x 3]
      | 1 => ![x 0, -x 3, x 2]
      | 2 => ![x 3, x 0, -x 1]
      | 3 => ![-x 2, x 1, x 0]) j := rfl

/-- Top row (`-qᵀ`) of `SphereStabilization.quatKinematicMatrix`. -/
@[simp, grind =]
theorem quatKinematicMatrix_zero (x : Fin 4 → ℝ) (j : Fin 3) :
    quatKinematicMatrix x 0 j = -x j.succ := by
  fin_cases j <;> rfl

/-- Lower `3 × 3` block (`η I₃ + q^`) of `SphereStabilization.quatKinematicMatrix`. -/
@[simp, grind =]
theorem quatKinematicMatrix_succ (x : Fin 4 → ℝ) (i j : Fin 3) :
    quatKinematicMatrix x i.succ j =
      (x 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        TauCeti.crossProductMatrix ℝ (fun k ↦ x k.succ)) i j := by
  fin_cases i <;> fin_cases j <;> simp [quatKinematicMatrix, TauCeti.crossProductMatrix_apply]

/-- Matrix-vector product `quatKinematicMatrix x *ᵥ ω`. -/
theorem quatKinematicMatrix_mulVec (x : Fin 4 → ℝ) (ω : Fin 3 → ℝ) :
    quatKinematicMatrix x *ᵥ ω =
      ![-(x 1 * ω 0 + x 2 * ω 1 + x 3 * ω 2),
        x 0 * ω 0 - x 3 * ω 1 + x 2 * ω 2,
        x 3 * ω 0 + x 0 * ω 1 - x 1 * ω 2,
        -x 2 * ω 0 + x 1 * ω 1 + x 0 * ω 2] := by
  ext i
  fin_cases i <;>
    simp [quatKinematicMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- Matrix-vector product `(quatKinematicMatrix x)ᵀ *ᵥ u`. -/
theorem quatKinematicMatrix_transpose_mulVec (x u : Fin 4 → ℝ) :
    (quatKinematicMatrix x)ᵀ *ᵥ u =
      ![-x 1 * u 0 + x 0 * u 1 + x 3 * u 2 - x 2 * u 3,
        -x 2 * u 0 - x 3 * u 1 + x 0 * u 2 + x 1 * u 3,
        -x 3 * u 0 + x 2 * u 1 - x 1 * u 2 + x 0 * u 3] := by
  ext i
  fin_cases i <;>
    simp [quatKinematicMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

/-- Left orthogonality of `quatKinematicMatrix`: for unit quaternions `x ⬝ᵥ x = 1`,
`A(x)ᵀ A(x) = I₃`. -/
theorem quatKinematicMatrix_transpose_mul_self {x : Fin 4 → ℝ} (hx : x ⬝ᵥ x = 1) :
    (quatKinematicMatrix x)ᵀ * quatKinematicMatrix x = 1 := by
  rw [dotProduct, Fin.sum_univ_four] at hx
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [quatKinematicMatrix_def] <;> linarith

/-- Outer product of `quatKinematicMatrix`: for unit quaternions `x ⬝ᵥ x = 1`,
`A(x) A(x)ᵀ = I₄ - x xᵀ = P(x)`. -/
theorem quatKinematicMatrix_mul_transpose {x : Fin 4 → ℝ} (hx : x ⬝ᵥ x = 1) :
    quatKinematicMatrix x * (quatKinematicMatrix x)ᵀ = projMatrix x := by
  rw [dotProduct, Fin.sum_univ_four] at hx
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, projMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [quatKinematicMatrix_def] <;> linarith

/-- Closed-loop full attitude kinematics on $\mathbb{S}^3$: if `x(t)` is a unit quaternion
satisfying `ẋ(t) = (1/2) A(x(t)) ω(t)` with feedback `ω(t) = 2 A(x(t))ᵀ u(x(t))`, then
`ẋ(t) = P(x(t)) u(x(t))`. -/
theorem fullAttitude_closedLoop {x : ℝ → Fin 4 → ℝ} {ω : ℝ → Fin 3 → ℝ}
    {u : (Fin 4 → ℝ) → Fin 4 → ℝ} {t : ℝ}
    (hx : x t ⬝ᵥ x t = 1)
    (hdx : HasDerivAt x ((1 / 2 : ℝ) • (quatKinematicMatrix (x t) *ᵥ ω t)) t)
    (hω : ω t = (2 : ℝ) • ((quatKinematicMatrix (x t))ᵀ *ᵥ u (x t))) :
    HasDerivAt x (projMatrix (x t) *ᵥ u (x t)) t := by
  have hrhs : (1 / 2 : ℝ) • (quatKinematicMatrix (x t) *ᵥ ω t) =
      projMatrix (x t) *ᵥ u (x t) := by
    rw [hω, Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec,
      quatKinematicMatrix_mul_transpose hx]
    norm_num
  rw [hrhs] at hdx
  exact hdx

end FullAttitude

/-! ### Concrete witnesses on $\mathbb{S}^2$ and $\mathbb{S}^3$ -/

section Witnesses

open scoped Matrix.Norms.Elementwise

private noncomputable def matrixOfCLM (m n : ℕ) :
    (Fin m → Fin n → ℝ) →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by rw [one_mul]; exact le_rfl

/-- Rotation matrix around the first body axis by angle `s`, passing through `1` at `s = 0`. -/
noncomputable def witnessRotX (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (match i with
    | 0 => ![1, 0, 0]
    | 1 => ![0, Real.cos s, -Real.sin s]
    | 2 => ![0, Real.sin s, Real.cos s]) j

/-- At `s = 0`, `witnessRotX 0` is the identity matrix `1 ∈ SO(3)`. -/
theorem witnessRotX_zero : witnessRotX 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessRotX]

/-- For every angle `s`, `witnessRotX s` lies in `SO(3)`. -/
theorem witnessRotX_mem_SO3 (s : ℝ) :
    witnessRotX s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessRotX, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
    · nlinarith [Real.sin_sq_add_cos_sq s]
    · ring
    · ring
    · nlinarith [Real.sin_sq_add_cos_sq s]
  · rw [Matrix.det_fin_three]; simp [witnessRotX]
    nlinarith [Real.sin_sq_add_cos_sq s]

/-- Witness on $\mathbb{S}^2$ at `R = 1`: `reducedPointing 1 = e3` lies on the unit sphere. -/
theorem witnessSO3_one_mem_unitSphere :
    reducedPointing (1 : Matrix (Fin 3) (Fin 3) ℝ) = e3 ∧
      ‖(WithLp.toLp 2 (reducedPointing (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
        EuclideanSpace ℝ (Fin 3))‖ = 1 :=
  ⟨by simp [reducedPointing_def], reducedPointing_mem_unitSphere (one_mem _)⟩

/-- Witness on $\mathbb{S}^2$ at `R = 1`: `-(e3^)^2 = P(e3)` and
`P(e3) *ᵥ [0, 1, 3]ᵀ = [0, 1, 0]ᵀ`. -/
theorem witnessSO3_one_proj :
    -(TauCeti.crossProductMatrix ℝ (reducedPointing (1 : Matrix (Fin 3) (Fin 3) ℝ))) ^ 2 =
        projMatrix (reducedPointing (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      projMatrix (reducedPointing (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ![0, 1, 3] = ![0, 1, 0] := by
  refine ⟨neg_crossProductMatrix_sq_eq_projMatrix (reducedPointing_dotProduct_self (one_mem _)),
    ?_⟩
  ext i
  fin_cases i <;> simp [projMatrix_mulVec, reducedPointing_def, dotProduct, Fin.sum_univ_three]

/-- Closed-loop witness on $\mathbb{S}^2$ along `witnessRotX` through `R = 1` at `t = 0`. -/
theorem witnessSO3_one_closedLoop :
    witnessRotX 0 = 1 ∧
      HasDerivAt (fun s ↦ (witnessRotX s)ᵀ *ᵥ e3) ![0, 1, 0] 0 := by
  refine ⟨witnessRotX_zero, ?_⟩
  have hE : HasDerivAt (fun s i j ↦ witnessRotX s i j)
      (fun i j ↦ (TauCeti.crossProductMatrix ℝ ![1, 0, 0]) i j) 0 := by
    rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
    fin_cases i <;> fin_cases j
    · simpa [witnessRotX, TauCeti.crossProductMatrix_apply] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · simpa [witnessRotX, TauCeti.crossProductMatrix_apply] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [witnessRotX, TauCeti.crossProductMatrix_apply] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [witnessRotX, TauCeti.crossProductMatrix_apply] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [witnessRotX, TauCeti.crossProductMatrix_apply] using Real.hasDerivAt_cos 0
    · simpa [witnessRotX, TauCeti.crossProductMatrix_apply] using (Real.hasDerivAt_sin 0).fun_neg
    · simpa [witnessRotX, TauCeti.crossProductMatrix_apply] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [witnessRotX, TauCeti.crossProductMatrix_apply] using Real.hasDerivAt_sin 0
    · simpa [witnessRotX, TauCeti.crossProductMatrix_apply] using Real.hasDerivAt_cos 0
  have hR : HasDerivAt witnessRotX
      (witnessRotX 0 * TauCeti.crossProductMatrix ℝ ![1, 0, 0]) 0 := by
    have hE' := (matrixOfCLM 3 3).hasFDerivAt.comp_hasDerivAt 0 hE
    have hv : matrixOfCLM 3 3 (fun i j ↦ (TauCeti.crossProductMatrix ℝ ![1, 0, 0]) i j) =
        witnessRotX 0 * TauCeti.crossProductMatrix ℝ ![1, 0, 0] := by
      rw [witnessRotX_zero, Matrix.one_mul]; rfl
    rw [← hv]; exact hE'
  have hcl := reducedAttitude_closedLoop
    (R := witnessRotX) (x := fun s ↦ (witnessRotX s)ᵀ *ᵥ e3)
    (ω := fun _ ↦ ![1, 0, 0]) (u := fun _ ↦ ![0, 1, 3]) (t := 0)
    (fun _ ↦ rfl) (witnessRotX_mem_SO3 0) hR (by
      ext i; fin_cases i <;> simp [cross_apply, witnessRotX_zero])
  have hproj : projMatrix ((witnessRotX 0)ᵀ *ᵥ e3) *ᵥ ![0, 1, 3] = ![0, 1, 0] := by
    rw [witnessRotX_zero, Matrix.transpose_one, Matrix.one_mulVec]
    ext i; fin_cases i <;> simp [projMatrix_mulVec, dotProduct, Fin.sum_univ_three]
  rwa [hproj] at hcl

/-- Target unit quaternion $\mathbf{x}_d = [1, 0, 0, 0]^\top$ from Section 7.3 of the source. -/
def witnessQuatTarget : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- `witnessQuatTarget` lies on $\mathbb{S}^3$. -/
theorem witnessQuatTarget_unit : witnessQuatTarget ⬝ᵥ witnessQuatTarget = 1 := by
  simp [witnessQuatTarget, dotProduct, Fin.sum_univ_four]

/-- Instantiation of `quatKinematicMatrix` identities and nontrivial tangent projection at
`x = ![1, 0, 0, 0]`. -/
theorem witnessQuatTarget_identities :
    (quatKinematicMatrix witnessQuatTarget)ᵀ * quatKinematicMatrix witnessQuatTarget = 1 ∧
      quatKinematicMatrix witnessQuatTarget * (quatKinematicMatrix witnessQuatTarget)ᵀ =
        projMatrix witnessQuatTarget ∧
      projMatrix witnessQuatTarget *ᵥ ![5, 1, 2, 3] = ![0, 1, 2, 3] := by
  refine ⟨quatKinematicMatrix_transpose_mul_self witnessQuatTarget_unit,
    quatKinematicMatrix_mul_transpose witnessQuatTarget_unit, ?_⟩
  ext i
  fin_cases i <;> simp [projMatrix_mulVec, witnessQuatTarget, dotProduct, Fin.sum_univ_four]

/-- Closed-loop full-attitude witness on $\mathbb{S}^3$ through `x = ![1, 0, 0, 0]` at `t = 0`. -/
theorem witnessQuatTarget_closedLoop :
    let x : ℝ → Fin 4 → ℝ := fun s ↦ ![Real.cos s, Real.sin s, 0, 0]
    x 0 = witnessQuatTarget ∧ (∀ s, x s ⬝ᵥ x s = 1) ∧ HasDerivAt x ![0, 1, 0, 0] 0 := by
  intro x
  refine ⟨by ext i; fin_cases i <;> simp [x, witnessQuatTarget], fun s ↦ ?_, ?_⟩
  · simp [x, dotProduct, Fin.sum_univ_four]
    simpa [sq] using Real.cos_sq_add_sin_sq s
  · have hmul : (1 / 2 : ℝ) • (quatKinematicMatrix (x 0) *ᵥ ![2, 0, 0]) = ![0, 1, 0, 0] := by
      rw [quatKinematicMatrix_mulVec]; ext i; fin_cases i <;> simp [x]
    have hdx0 : HasDerivAt x ![0, 1, 0, 0] 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · simpa [x] using Real.hasDerivAt_cos 0
      · simpa [x] using Real.hasDerivAt_sin 0
      · exact hasDerivAt_const 0 (0 : ℝ)
      · exact hasDerivAt_const 0 (0 : ℝ)
    have hdx : HasDerivAt x ((1 / 2 : ℝ) • (quatKinematicMatrix (x 0) *ᵥ ![2, 0, 0])) 0 := by
      rwa [hmul]
    have hcl := fullAttitude_closedLoop (x := x) (ω := fun _ ↦ ![2, 0, 0])
      (u := fun _ ↦ ![5, 1, 0, 0]) (t := 0)
      (by simp [x, dotProduct, Fin.sum_univ_four]) hdx (by
        rw [quatKinematicMatrix_transpose_mulVec]; ext i; fin_cases i <;> simp [x])
    have hproj : projMatrix (x 0) *ᵥ ![5, 1, 0, 0] = ![0, 1, 0, 0] := by
      ext i; fin_cases i <;> simp [x, projMatrix_mulVec, dotProduct, Fin.sum_univ_four]
    rwa [hproj] at hcl

/-- Star-shaped constraint interior unit quaternion $\mathbf{g}_1 = [-1/2, -1/2, -1/2, -1/2]^\top$
from Section 7.3 of the source. -/
noncomputable def witnessQuatObstacle : Fin 4 → ℝ := ![-1 / 2, -1 / 2, -1 / 2, -1 / 2]

/-- `witnessQuatObstacle` lies on $\mathbb{S}^3$. -/
theorem witnessQuatObstacle_unit : witnessQuatObstacle ⬝ᵥ witnessQuatObstacle = 1 := by
  simp [witnessQuatObstacle, dotProduct, Fin.sum_univ_four]
  norm_num

/-- Instantiation of `quatKinematicMatrix` identities and nontrivial tangent projection at
`x = ![-1/2, -1/2, -1/2, -1/2]`. -/
theorem witnessQuatObstacle_identities :
    (quatKinematicMatrix witnessQuatObstacle)ᵀ * quatKinematicMatrix witnessQuatObstacle = 1 ∧
      quatKinematicMatrix witnessQuatObstacle * (quatKinematicMatrix witnessQuatObstacle)ᵀ =
        projMatrix witnessQuatObstacle ∧
      projMatrix witnessQuatObstacle *ᵥ ![4, 0, 0, 0] = ![3, -1, -1, -1] := by
  refine ⟨quatKinematicMatrix_transpose_mul_self witnessQuatObstacle_unit,
    quatKinematicMatrix_mul_transpose witnessQuatObstacle_unit, ?_⟩
  ext i
  fin_cases i <;>
    · simp [projMatrix_mulVec, witnessQuatObstacle, dotProduct, Fin.sum_univ_four]; norm_num

/-- Closed-loop full-attitude witness on $\mathbb{S}^3$ through
`x = ![-1/2, -1/2, -1/2, -1/2]` at `t = 0`. -/
theorem witnessQuatObstacle_closedLoop :
    let v : Fin 4 → ℝ := ![1 / 2, -1 / 2, -1 / 2, 1 / 2]
    let x : ℝ → Fin 4 → ℝ := fun s ↦ Real.cos s • witnessQuatObstacle + Real.sin s • v
    x 0 = witnessQuatObstacle ∧ (∀ s, x s ⬝ᵥ x s = 1) ∧
      HasDerivAt x ![1 / 2, -1 / 2, -1 / 2, 1 / 2] 0 := by
  intro v x
  have hv_unit : v ⬝ᵥ v = 1 := by simp [v, dotProduct, Fin.sum_univ_four]; norm_num
  have hxv : witnessQuatObstacle ⬝ᵥ v = 0 := by
    simp [witnessQuatObstacle, v, dotProduct, Fin.sum_univ_four]; norm_num
  refine ⟨by simp [x], fun s ↦ ?_, ?_⟩
  · simp only [x, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      witnessQuatObstacle_unit, hv_unit, hxv, dotProduct_comm v witnessQuatObstacle]
    nlinarith [Real.sin_sq_add_cos_sq s]
  · have hdx0 : HasDerivAt x v 0 := by
      have h1 : HasDerivAt (fun s ↦ Real.cos s • witnessQuatObstacle) 0 0 := by
        simpa using (Real.hasDerivAt_cos 0).smul_const witnessQuatObstacle
      have h2 : HasDerivAt (fun s ↦ Real.sin s • v) v 0 := by
        simpa using (Real.hasDerivAt_sin 0).smul_const v
      simpa [x] using h1.fun_add h2
    have hv_eq : v = (1 / 2 : ℝ) • (quatKinematicMatrix (x 0) *ᵥ ![2, 0, 0]) := by
      rw [quatKinematicMatrix_mulVec]; ext i
      fin_cases i <;> simp [x, v, witnessQuatObstacle] <;> norm_num
    have hdx : HasDerivAt x ((1 / 2 : ℝ) • (quatKinematicMatrix (x 0) *ᵥ ![2, 0, 0])) 0 := by
      rwa [← hv_eq]
    have hcl := fullAttitude_closedLoop (x := x) (ω := fun _ ↦ ![2, 0, 0])
      (u := fun _ ↦ ![0, -1, -1, 0]) (t := 0)
      (by simp [x, witnessQuatObstacle_unit]) hdx (by
        rw [quatKinematicMatrix_transpose_mulVec]
        ext i; fin_cases i <;> simp [x, witnessQuatObstacle]; norm_num)
    have hproj : projMatrix (x 0) *ᵥ ![0, -1, -1, 0] = ![1 / 2, -1 / 2, -1 / 2, 1 / 2] := by
      ext i; fin_cases i <;>
        simp [x, witnessQuatObstacle, projMatrix_mulVec, dotProduct, Fin.sum_univ_four]
      all_goals norm_num
    rwa [hproj] at hcl

end Witnesses

end Papers.arxiv_2509_02487
