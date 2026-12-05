module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihao Lu, Wanyu Zhang, "Enhanced PDHG for
   Linear Programming with Online Preconditioning", arXiv:2506.17650,
   https://arxiv.org/abs/2506.17650. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import PaperLib.Optimization.LinearProgramming.StrongDuality
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Preliminaries: Preconditioned PDHG for Linear Programming

Formalizes the core mathematical preliminaries (notations, standard-form LP saddle-point
formulation, and preconditioned PDHG iteration and metric convergence) from Haihao Lu and Wanyu
Zhang, *Enhanced PDHG for Linear Programming with Online Preconditioning* (`arXiv:2506.17650`):

1. **Matrix square roots, Frobenius inner product, and orthant projection**: `ofMatrix` /
   `toMatrix`, `inner_ofMatrix`, `CFC.sqrt` identities (`posDef_cfcSqrt`, `cfcSqrt_diagonal`), and
   `projNonneg` on `ProperCone.nonnegOrthant`.
2. **Standard-form LP saddle-point formulation**: `lpLagrangian`, difference identities
   (`lpLagrangian_sub_left`, `lpLagrangian_sub_right`), `IsSaddlePoint`, and equivalence with
   primal–dual optimality (`isSaddlePoint_iff_primal_dual_optimal`).
3. **Preconditioned PDHG and coupled metric convergence**: `precondPdhgStep`, fixed points
   (`isFixedPt_precondPdhgStep_iff_isSaddlePoint`), `precondMetricQuad`, positivity
   (`precondMetricQuad_pos_of_scaled_norm_lt_one`), `precondPdhg_metric_fejer_descent`, the
   non-diagonal counterexample (`precondPdhg_nonDiag_counterexample`), and a joint-hypothesis
   non-vacuity witness (`precondPdhg_fejer_nonvacuity_witness`).

## Main declarations

- `Papers.«arxiv-2506.17650».ofMatrix`, `Papers.«arxiv-2506.17650».toMatrix`,
  `Papers.«arxiv-2506.17650».inner_ofMatrix`, `Papers.«arxiv-2506.17650».posDef_cfcSqrt`,
  `Papers.«arxiv-2506.17650».projNonneg`, `Papers.«arxiv-2506.17650».lpLagrangian`,
  `Papers.«arxiv-2506.17650».IsSaddlePoint`,
  `Papers.«arxiv-2506.17650».isSaddlePoint_iff_primal_dual_optimal`,
  `Papers.«arxiv-2506.17650».precondPdhgStep`,
  `Papers.«arxiv-2506.17650».isFixedPt_precondPdhgStep_iff_isSaddlePoint`,
  `Papers.«arxiv-2506.17650».precondMetricQuad`,
  `Papers.«arxiv-2506.17650».precondPdhg_metric_fejer_descent`,
  `Papers.«arxiv-2506.17650».precondPdhg_nonDiag_counterexample`,
  `Papers.«arxiv-2506.17650».precondPdhg_fejer_nonvacuity_witness`.

## Source correspondence

Formalizes Section 1 (Notations) and the LP saddle-point and preconditioned PDHG portions of
Section 2 (Preliminaries) of `draft.tex` (`arXiv:2506.17650v1`).

## Formalization notes

1. **Diagonal preconditioner hypothesis in preconditioned PDHG**
   (`draft.tex:116-123`): Section 2 of `draft.tex` writes
   preconditioned PDHG for general symmetric positive-definite matrices $T \in \mathbb{S}^n_{++}$
   using the Euclidean projection $\mathrm{proj}_{\mathbb{R}^n_+}$ rather than the
   $T^{-1}$-metric projection. For non-diagonal $T \in \mathbb{S}^n_{++}$ (such as
   $T = \frac{1}{10}\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ with $\Sigma = 1$,
   $A = \begin{pmatrix} 1 & 1 \end{pmatrix}$, where $\|\Sigma^{1/2} A T^{1/2}\|_2 < 1$ so the
   coupled $M$-metric is strictly positive definite), fixed points of preconditioned PDHG need not
   be LP saddle points and both the $M$-metric Fejér inequality and $M$-metric monotonicity can
   fail (`precondPdhg_nonDiag_counterexample`), whereas both fixed-point equivalence and Fejér
   descent hold whenever $T$ is diagonal positive definite
   (`isFixedPt_precondPdhgStep_iff_isSaddlePoint`, `precondPdhg_metric_fejer_descent`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2506_17650

/-! ### 1. Matrix square roots, Frobenius inner product, and orthant projection -/

section FrobeniusAndSqrt

/-- Embeds a real `m × n` matrix into `EuclideanSpace ℝ (Fin m × Fin n)` with the Frobenius
inner product. -/
def ofMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : EuclideanSpace ℝ (Fin m × Fin n) :=
  WithLp.toLp 2 fun p ↦ A p.1 p.2

/-- Definitional formula for `ofMatrix`. -/
lemma ofMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ofMatrix A = WithLp.toLp 2 fun p ↦ A p.1 p.2 := rfl

/-- Coordinate evaluation of `ofMatrix A` at `(i, j)`. -/
@[simp, grind =]
lemma ofMatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin m × Fin n) :
    (ofMatrix A).ofLp p = A p.1 p.2 := rfl

/-- Reshapes a vector in `EuclideanSpace ℝ (Fin m × Fin n)` back into an `m × n` real matrix. -/
def toMatrix {m n : ℕ} (P : EuclideanSpace ℝ (Fin m × Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ P.ofLp (i, j)

/-- Definitional formula for `toMatrix`. -/
lemma toMatrix_def {m n : ℕ} (P : EuclideanSpace ℝ (Fin m × Fin n)) :
    toMatrix P = Matrix.of fun i j ↦ P.ofLp (i, j) := rfl

/-- Entry evaluation of `toMatrix P` at `(i, j)`. -/
@[simp, grind =]
lemma toMatrix_apply {m n : ℕ} (P : EuclideanSpace ℝ (Fin m × Fin n)) (i : Fin m) (j : Fin n) :
    toMatrix P i j = P.ofLp (i, j) := rfl

/-- `toMatrix` is a left inverse to `ofMatrix`. -/
@[simp] lemma toMatrix_ofMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    toMatrix (ofMatrix A) = A := by ext i j; rfl

/-- `ofMatrix` is a left inverse to `toMatrix`. -/
@[simp] lemma ofMatrix_toMatrix {m n : ℕ} (P : EuclideanSpace ℝ (Fin m × Fin n)) :
    ofMatrix (toMatrix P) = P := by ext ⟨i, j⟩; rfl

/-- `ofMatrix` preserves zero. -/
@[simp] lemma ofMatrix_zero {m n : ℕ} : ofMatrix (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := rfl

/-- `ofMatrix` preserves addition. -/
@[simp] lemma ofMatrix_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    ofMatrix (A + B) = ofMatrix A + ofMatrix B := rfl

/-- `ofMatrix` preserves negation. -/
@[simp] lemma ofMatrix_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ofMatrix (-A) = -ofMatrix A := rfl

/-- `ofMatrix` preserves subtraction. -/
@[simp] lemma ofMatrix_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    ofMatrix (A - B) = ofMatrix A - ofMatrix B := rfl

/-- `ofMatrix` preserves scalar multiplication. -/
@[simp] lemma ofMatrix_smul {m n : ℕ} (r : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ofMatrix (r • A) = r • ofMatrix A := rfl

/-- `toMatrix` preserves zero. -/
@[simp] lemma toMatrix_zero {m n : ℕ} : toMatrix (0 : EuclideanSpace ℝ (Fin m × Fin n)) = 0 := rfl

/-- `toMatrix` preserves addition. -/
@[simp] lemma toMatrix_add {m n : ℕ} (P Q : EuclideanSpace ℝ (Fin m × Fin n)) :
    toMatrix (P + Q) = toMatrix P + toMatrix Q := rfl

/-- `toMatrix` preserves negation. -/
@[simp] lemma toMatrix_neg {m n : ℕ} (P : EuclideanSpace ℝ (Fin m × Fin n)) :
    toMatrix (-P) = -toMatrix P := rfl

/-- `toMatrix` preserves subtraction. -/
@[simp] lemma toMatrix_sub {m n : ℕ} (P Q : EuclideanSpace ℝ (Fin m × Fin n)) :
    toMatrix (P - Q) = toMatrix P - toMatrix Q := rfl

/-- `toMatrix` preserves scalar multiplication. -/
@[simp] lemma toMatrix_smul {m n : ℕ} (r : ℝ) (P : EuclideanSpace ℝ (Fin m × Fin n)) :
    toMatrix (r • P) = r • toMatrix P := rfl

/-- Linear equivalence between `Matrix (Fin m) (Fin n) ℝ` and
`EuclideanSpace ℝ (Fin m × Fin n)` given by `ofMatrix` and `toMatrix`. -/
def matrixFrobeniusEquiv (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin n) where
  toFun := ofMatrix; invFun := toMatrix; left_inv := toMatrix_ofMatrix
  right_inv := ofMatrix_toMatrix; map_add' := ofMatrix_add; map_smul' := ofMatrix_smul

/-- The Euclidean inner product of `ofMatrix A` and `ofMatrix B` equals the Frobenius inner
product `∑ i, ∑ j, A i j * B i j`. -/
theorem inner_ofMatrix {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    ⟪ofMatrix A, ofMatrix B⟫_ℝ = ∑ i, ∑ j, A i j * B i j := by
  simp only [PiLp.inner_apply, ofMatrix_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  exact Fintype.sum_prod_type fun p : Fin m × Fin n ↦ A p.1 p.2 * B p.1 p.2

/-- The Euclidean inner product on `EuclideanSpace ℝ (Fin m × Fin n)` expressed in matrix
entries. -/
theorem inner_toMatrix {m n : ℕ} (P Q : EuclideanSpace ℝ (Fin m × Fin n)) :
    ⟪P, Q⟫_ℝ = ∑ i, ∑ j, toMatrix P i j * toMatrix Q i j := by
  simpa using inner_ofMatrix (toMatrix P) (toMatrix Q)

private lemma cfcSqrt_mul_cfcSqrt {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosSemidef) :
    CFC.sqrt T * CFC.sqrt T = T := CFC.sqrt_mul_sqrt_self T hT.nonneg

/-- The continuous functional calculus square root `CFC.sqrt T` of a positive-definite real
matrix `T` is positive definite. -/
theorem posDef_cfcSqrt {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosDef) :
    (CFC.sqrt T).PosDef :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg T)).posDef_iff_isUnit.mpr
    (isUnit_of_mul_isUnit_left (cfcSqrt_mul_cfcSqrt hT.posSemidef ▸ hT.isUnit))

/-- The inverse `(CFC.sqrt T)⁻¹` of the square root of a positive-definite real matrix `T` is
positive definite. -/
theorem posDef_cfcSqrt_inv {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosDef) :
    (CFC.sqrt T)⁻¹.PosDef := (posDef_cfcSqrt hT).inv

/-- Symmetric congruence identity `(CFC.sqrt T)⁻¹ * T * (CFC.sqrt T)⁻¹ = 1` for `T.PosDef`. -/
theorem cfcSqrt_inv_mul_mul_cfcSqrt_inv {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosDef) :
    (CFC.sqrt T)⁻¹ * T * (CFC.sqrt T)⁻¹ = 1 := by
  set S := CFC.sqrt T; have hdet : IsUnit S.det := Ne.isUnit (posDef_cfcSqrt hT).det_pos.ne'
  rw [← cfcSqrt_mul_cfcSqrt hT.posSemidef, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul S hdet, Matrix.one_mul, Matrix.mul_nonsing_inv S hdet]

/-- Dual symmetric congruence identity `CFC.sqrt T * T⁻¹ * CFC.sqrt T = 1` for `T.PosDef`. -/
theorem cfcSqrt_mul_inv_mul_cfcSqrt {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosDef) :
    CFC.sqrt T * T⁻¹ * CFC.sqrt T = 1 := by
  set S := CFC.sqrt T; have hdet : IsUnit S.det := Ne.isUnit (posDef_cfcSqrt hT).det_pos.ne'
  rw [← cfcSqrt_mul_cfcSqrt hT.posSemidef, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv S hdet, Matrix.one_mul, Matrix.nonsing_inv_mul S hdet]

/-- `CFC.sqrt` of a nonnegative diagonal matrix is the diagonal matrix of entrywise square roots. -/
theorem cfcSqrt_diagonal {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ √(d i)) := by
  refine (CFC.sqrt_eq_iff (Matrix.diagonal d) (Matrix.diagonal fun i ↦ √(d i))
    (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.diagonal hd))
    (Matrix.nonneg_iff_posSemidef.mpr
      (Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (d i)))).mpr ?_
  rw [Matrix.diagonal_mul_diagonal]; ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [Real.mul_self_sqrt (hd i)]
  · simp [hij]

/-- Euclidean projection onto the nonnegative orthant `ProperCone.nonnegOrthant (Fin n)`. -/
noncomputable def projNonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := (ProperCone.nonnegOrthant (Fin n)).proj x

/-- Definitional formula for `projNonneg`. -/
lemma projNonneg_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    projNonneg x = (ProperCone.nonnegOrthant (Fin n)).proj x := rfl

/-- Coordinatewise formula `(projNonneg x).ofLp j = max (x.ofLp j) 0`. -/
@[simp, grind =] lemma projNonneg_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (projNonneg x).ofLp j = max (x.ofLp j) 0 := ProperCone.nonnegOrthant_proj_apply x j

/-- Every coordinate of `projNonneg x` is nonnegative. -/
theorem projNonneg_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    0 ≤ (projNonneg x).ofLp j := ProperCone.proj_mem (ProperCone.nonnegOrthant (Fin n)) x j

/-- Variational inequality for `projNonneg`: `⟪x - projNonneg x, y - projNonneg x⟫_ℝ ≤ 0` for any
coordinatewise nonnegative `y`. -/
theorem inner_sub_projNonneg_nonpos {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    (hy : ∀ j, 0 ≤ y.ofLp j) :
    ⟪x - projNonneg x, y - projNonneg x⟫_ℝ ≤ 0 := ProperCone.inner_sub_proj_le_zero hy

/-- Complementarity characterization of `projNonneg`: `p = projNonneg x` if and only if `p` is
coordinatewise nonnegative, `⟪x - p, p⟫_ℝ = 0`, and `x.ofLp j ≤ p.ofLp j` for all `j`. -/
theorem eq_projNonneg_iff {n : ℕ} {x p : EuclideanSpace ℝ (Fin n)} :
    p = projNonneg x ↔
      (∀ j, 0 ≤ p.ofLp j) ∧ ⟪x - p, p⟫_ℝ = 0 ∧ ∀ j, x.ofLp j ≤ p.ofLp j := by
  rw [projNonneg_def, ProperCone.eq_proj_iff, ProperCone.mem_nonnegOrthant_iff,
    ProperCone.mem_polar_iff_neg_mem_innerDual,
    (ProperCone.isSelfDual_nonnegOrthant (Fin n)).innerDual_eq, ProperCone.mem_nonnegOrthant_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun j ↦ by simp [sub_nonneg]

/-- `projNonneg` is idempotent. -/
@[simp] theorem projNonneg_idem {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    projNonneg (projNonneg x) = projNonneg x :=
  ProperCone.proj_idem (ProperCone.nonnegOrthant (Fin n)) x

/-- `projNonneg` is `1`-Lipschitz (non-expansive). -/
theorem lipschitzWith_one_projNonneg (n : ℕ) : LipschitzWith 1 (projNonneg (n := n)) :=
  ProperCone.lipschitzWith_one_proj (ProperCone.nonnegOrthant (Fin n))

end FrobeniusAndSqrt

/-! ### 2. Standard-form LP saddle-point formulation -/

section SaddlePoint

/-- Lagrangian `L(x, λ) = ⟪c, x⟫ - ⟪λ, A x⟫ + ⟪b, λ⟫` for the standard-form LP
`min {cᵀ x : A x = b, x ≥ 0}`. -/
def lpLagrangian {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪c, x⟫_ℝ - ⟪lam, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫_ℝ + ⟪b, lam⟫_ℝ

/-- Definitional formula for `lpLagrangian`. -/
lemma lpLagrangian_def {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    lpLagrangian c A b x lam =
      ⟪c, x⟫_ℝ - ⟪lam, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫_ℝ + ⟪b, lam⟫_ℝ := rfl

private lemma inner_toLp_mulVec {m n : ℕ} (lam : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪lam, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫_ℝ = ⟪WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp), x⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Left difference identity for the LP Lagrangian:
`L(x', λ) - L(x, λ) = ⟪c - Aᵀ λ, x' - x⟫`. -/
theorem lpLagrangian_sub_left {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x x' : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    lpLagrangian c A b x' lam - lpLagrangian c A b x lam =
      ⟪c - WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp), x' - x⟫_ℝ := by
  have hA : WithLp.toLp 2 (A *ᵥ x'.ofLp) - WithLp.toLp 2 (A *ᵥ x.ofLp) =
      WithLp.toLp 2 (A *ᵥ (x' - x).ofLp) := by ext i; simp [Matrix.mulVec_sub]
  calc lpLagrangian c A b x' lam - lpLagrangian c A b x lam
      = (⟪c, x'⟫_ℝ - ⟪c, x⟫_ℝ) -
          (⟪lam, WithLp.toLp 2 (A *ᵥ x'.ofLp)⟫_ℝ - ⟪lam, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫_ℝ) := by
        simp only [lpLagrangian_def]; ring
    _ = ⟪c - WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp), x' - x⟫_ℝ := by
        rw [← inner_sub_right, ← inner_sub_right, hA, inner_toLp_mulVec, inner_sub_left]

/-- Right difference identity for the LP Lagrangian:
`L(x, λ) - L(x, λ') = -⟪λ' - λ, b - A x⟫`. -/
theorem lpLagrangian_sub_right {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam lam' : EuclideanSpace ℝ (Fin m)) :
    lpLagrangian c A b x lam - lpLagrangian c A b x lam' =
      -⟪lam' - lam, b - WithLp.toLp 2 (A *ᵥ x.ofLp)⟫_ℝ := by
  have h1 : ⟪b, lam⟫_ℝ - ⟪b, lam'⟫_ℝ = -⟪lam' - lam, b⟫_ℝ := by
    rw [← inner_sub_right (𝕜 := ℝ), real_inner_comm, ← inner_neg_left, neg_sub]
  rw [lpLagrangian_def, lpLagrangian_def, inner_sub_right (𝕜 := ℝ)]
  linarith [h1, (inner_sub_left (𝕜 := ℝ) lam' lam (WithLp.toLp 2 (A *ᵥ x.ofLp))).symm]

/-- A pair `(xStar, lamStar)` is a saddle point of the LP Lagrangian `lpLagrangian c A b` if
`xStar ≥ 0` and `L(xStar, lam) ≤ L(xStar, lamStar) ≤ L(x, lamStar)` for all `x ≥ 0` and `lam`. -/
def IsSaddlePoint {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ j, 0 ≤ xStar.ofLp j) ∧ ∀ x lam, (∀ j, 0 ≤ x.ofLp j) →
    lpLagrangian c A b xStar lam ≤ lpLagrangian c A b xStar lamStar ∧
      lpLagrangian c A b xStar lamStar ≤ lpLagrangian c A b x lamStar

/-- Definitional formula for `IsSaddlePoint`. -/
lemma isSaddlePoint_def {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin m)) :
    IsSaddlePoint c A b xStar lamStar = ((∀ j, 0 ≤ xStar.ofLp j) ∧
      ∀ x lam, (∀ j, 0 ≤ x.ofLp j) →
        lpLagrangian c A b xStar lam ≤ lpLagrangian c A b xStar lamStar ∧
          lpLagrangian c A b xStar lamStar ≤ lpLagrangian c A b x lamStar) := rfl

/-- Characterization of `IsSaddlePoint`. -/
@[simp, grind =]
lemma isSaddlePoint_iff {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin m)) :
    IsSaddlePoint c A b xStar lamStar ↔ (∀ j, 0 ≤ xStar.ofLp j) ∧
      ∀ x lam, (∀ j, 0 ≤ x.ofLp j) →
        lpLagrangian c A b xStar lam ≤ lpLagrangian c A b xStar lamStar ∧
          lpLagrangian c A b xStar lamStar ≤ lpLagrangian c A b x lamStar := .rfl

/-- Karush–Kuhn–Tucker (KKT) characterization of LP saddle points: `(xStar, lamStar)` is a
saddle point if and only if `xStar ≥ 0`, `A *ᵥ xStar = b`, `c - Aᵀ *ᵥ lamStar ≥ 0`, and
complementary slackness `⟪c - Aᵀ *ᵥ lamStar, xStar⟫ = 0` holds. -/
theorem isSaddlePoint_iff_kkt {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m)) :
    IsSaddlePoint c A b xStar lamStar ↔
      (∀ j, 0 ≤ xStar.ofLp j) ∧ A *ᵥ xStar.ofLp = b.ofLp ∧
      (∀ j, 0 ≤ c.ofLp j - (Aᵀ *ᵥ lamStar.ofLp) j) ∧
      ⟪c - WithLp.toLp 2 (Aᵀ *ᵥ lamStar.ofLp), xStar⟫_ℝ = 0 := by
  refine ⟨fun ⟨hxStar, h⟩ ↦ ?_,
    fun ⟨hxStar, hprimal, hdual, hcs⟩ ↦ ⟨hxStar, fun x lam hx ↦ ⟨?_, ?_⟩⟩⟩
  · have hdual : ∀ j, 0 ≤ c.ofLp j - (Aᵀ *ᵥ lamStar.ofLp) j := fun j ↦ by
      have hx' : ∀ k, 0 ≤ (xStar + EuclideanSpace.single j (1 : ℝ)).ofLp k := fun k ↦ by
        rcases eq_or_ne k j with rfl | hkj
        · simpa using add_nonneg (hxStar k) zero_le_one
        · simpa [hkj] using hxStar k
      have hsub := sub_nonneg.mpr (h (xStar + EuclideanSpace.single j (1 : ℝ)) lamStar hx').2
      rw [lpLagrangian_sub_left, add_sub_cancel_left] at hsub
      simpa [PiLp.inner_apply] using hsub
    refine ⟨hxStar, ?_, hdual, ?_⟩
    · set r := b - WithLp.toLp 2 (A *ᵥ xStar.ofLp)
      have hsub := sub_nonneg.mpr (h xStar (lamStar + r) hxStar).1
      rw [lpLagrangian_sub_right, add_sub_cancel_left, real_inner_self_eq_norm_sq,
        neg_nonneg] at hsub
      have hr0 : r = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsub (sq_nonneg _)))
      ext i
      exact (sub_eq_zero.mp (congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i) hr0)).symm
    · have hsub0 := sub_nonneg.mpr (h 0 lamStar (fun _ ↦ le_rfl)).2
      rw [lpLagrangian_sub_left, zero_sub, inner_neg_right, neg_nonneg] at hsub0
      exact le_antisymm hsub0 (by
        rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun j _ ↦ by
          simpa [mul_comm] using mul_nonneg (hdual j) (hxStar j))
  · rw [← sub_nonneg, lpLagrangian_sub_right, show b - WithLp.toLp 2 (A *ᵥ xStar.ofLp) = 0 by
      ext i; exact sub_eq_zero.mpr (congrFun hprimal i).symm]
    simp
  · rw [← sub_nonneg, lpLagrangian_sub_left, inner_sub_right, hcs, sub_zero, PiLp.inner_apply]
    exact Finset.sum_nonneg fun j _ ↦ by simpa [mul_comm] using mul_nonneg (hdual j) (hx j)

/-- A pair `(xStar, lamStar)` is a saddle point of `lpLagrangian c A b` if and only if `xStar` is
primal optimal and `lamStar` is dual optimal for the standard-form LP `(A, b, c)`. -/
theorem isSaddlePoint_iff_primal_dual_optimal {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m)) :
    IsSaddlePoint c A b xStar lamStar ↔
      LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp ∧
        LinearProgramming.IsDualOptimal A b.ofLp c.ofLp lamStar.ofLp := by
  rw [isSaddlePoint_iff_kkt]
  refine ⟨fun ⟨hxStar, hprimal, hdual, hcs⟩ ↦ ?_, fun ⟨hxOpt, hyOpt⟩ ↦ ?_⟩
  · have hxP : LinearProgramming.IsPrimalFeasible A b.ofLp xStar.ofLp := ⟨hprimal, hxStar⟩
    have hyD : LinearProgramming.IsDualFeasible A c.ofLp lamStar.ofLp :=
      fun j ↦ sub_nonneg.mp (hdual j)
    have hcs' : ∀ j, LinearProgramming.dualSlack A c.ofLp lamStar.ofLp j * xStar.ofLp j = 0 :=
      fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (hyD.dualSlack_nonneg k) (hxStar k)).mp
        (by simpa [PiLp.inner_apply, LinearProgramming.dualSlack_apply, mul_comm] using hcs)
        j (Finset.mem_univ j)
    exact ⟨LinearProgramming.isPrimalOptimal_of_complementary_slackness hxP hyD hcs',
      LinearProgramming.isDualOptimal_of_complementary_slackness hxP hyD hcs'⟩
  · obtain ⟨y, hyD, hEq⟩ := LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal hxOpt
    have hcs := (LinearProgramming.complementary_slackness_iff
      hxOpt.isPrimalFeasible hyOpt.isDualFeasible).mp (le_antisymm
        (hEq.symm.trans_le (hyOpt.dotProduct_le hyD))
        (LinearProgramming.weak_duality hxOpt.isPrimalFeasible hyOpt.isDualFeasible))
    refine ⟨hxOpt.isPrimalFeasible.2, hxOpt.isPrimalFeasible.1,
      fun j ↦ sub_nonneg.mpr (hyOpt.isDualFeasible.le j), ?_⟩
    rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      simpa [LinearProgramming.dualSlack_apply, mul_comm] using hcs j

end SaddlePoint

/-! ### 3. Preconditioned PDHG iteration and coupled metric convergence -/

section PreconditionedPDHG

/-- One step of the preconditioned Primal–Dual Hybrid Gradient (PDHG) algorithm with primal
preconditioner `T` and dual preconditioner `Sigma`:
`xNext = projNonneg (x - T *ᵥ (c - Aᵀ *ᵥ lam))`,
`lamNext = lam + Sigma *ᵥ (b - A *ᵥ (2 • xNext - x))`. -/
def precondPdhgStep {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (T : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  let xNext := projNonneg (x - WithLp.toLp 2 (T *ᵥ (c.ofLp - Aᵀ *ᵥ lam.ofLp)))
  (xNext, lam + WithLp.toLp 2 (Sigma *ᵥ (b.ofLp - A *ᵥ (2 • xNext.ofLp - x.ofLp))))

/-- Definitional formula for `precondPdhgStep`. -/
lemma precondPdhgStep_def {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (T : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    precondPdhgStep c A b T Sigma x lam =
      (projNonneg (x - WithLp.toLp 2 (T *ᵥ (c.ofLp - Aᵀ *ᵥ lam.ofLp))),
        lam + WithLp.toLp 2 (Sigma *ᵥ (b.ofLp - A *ᵥ
          (2 • (projNonneg (x - WithLp.toLp 2 (T *ᵥ (c.ofLp - Aᵀ *ᵥ lam.ofLp)))).ofLp -
            x.ofLp)))) := rfl

/-- Primal coordinate projection of `precondPdhgStep`. -/
@[simp, grind =]
lemma precondPdhgStep_fst {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (T : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    (precondPdhgStep c A b T Sigma x lam).1 =
      projNonneg (x - WithLp.toLp 2 (T *ᵥ (c.ofLp - Aᵀ *ᵥ lam.ofLp))) := rfl

/-- Dual coordinate projection of `precondPdhgStep`. -/
@[simp, grind =]
lemma precondPdhgStep_snd {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (T : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    (precondPdhgStep c A b T Sigma x lam).2 =
      lam + WithLp.toLp 2 (Sigma *ᵥ (b.ofLp - A *ᵥ
        (2 • (precondPdhgStep c A b T Sigma x lam).1.ofLp - x.ofLp))) := rfl

private lemma eq_max_sub_mul_iff {u r τ : ℝ} (hτ : 0 < τ) :
    u = max (u - τ * r) 0 ↔ 0 ≤ u ∧ 0 ≤ r ∧ u * r = 0 := by
  refine ⟨fun h ↦ ⟨h ▸ le_max_right _ _, ?_, ?_⟩, fun ⟨hu, hr, hur⟩ ↦ ?_⟩
  · have hle : u - τ * r ≤ u := by nth_rw 2 [h]; exact le_max_left _ _
    nlinarith
  · rcases le_total (u - τ * r) 0 with h0 | h0
    · rw [max_eq_right h0] at h; rw [h, zero_mul]
    · rw [max_eq_left h0] at h; rcases mul_eq_zero.mp (by linarith : τ * r = 0) with _ | hr0
      · linarith
      · simp [hr0]
  · rcases mul_eq_zero.mp hur with rfl | rfl <;> simp [mul_nonneg hτ.le hr, max_eq_left hu]

/-- Fixed points of `precondPdhgStep` coincide with saddle points of `lpLagrangian` whenever `T`
is diagonal positive definite and `Sigma` is positive definite. -/
theorem isFixedPt_precondPdhgStep_iff_isSaddlePoint {m n : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (T : Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Matrix (Fin m) (Fin m) ℝ) (hT : T.PosDef) (hTdiag : T.IsDiag)
    (hS : Sigma.PosDef) (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin m)) :
    Function.IsFixedPt (fun z ↦ precondPdhgStep c A b T Sigma z.1 z.2) (xStar, lamStar) ↔
      IsSaddlePoint c A b xStar lamStar := by
  change precondPdhgStep c A b T Sigma xStar lamStar = (xStar, lamStar) ↔ _
  rw [Prod.ext_iff, isSaddlePoint_iff_kkt]
  have hTmul : ∀ v : Fin n → ℝ, ∀ j, (T *ᵥ v) j = T j j * v j := fun v j ↦ by
    conv_lhs => rw [← hTdiag.diagonal_diag, Matrix.mulVec_diagonal, Matrix.diag_apply]
  have hfst : (precondPdhgStep c A b T Sigma xStar lamStar).1 = xStar ↔
      (∀ j, 0 ≤ xStar.ofLp j) ∧ (∀ j, 0 ≤ c.ofLp j - (Aᵀ *ᵥ lamStar.ofLp) j) ∧
      ⟪c - WithLp.toLp 2 (Aᵀ *ᵥ lamStar.ofLp), xStar⟫_ℝ = 0 := by
    rw [show (precondPdhgStep c A b T Sigma xStar lamStar).1 = xStar ↔
        ∀ j, (precondPdhgStep c A b T Sigma xStar lamStar).1.ofLp j = xStar.ofLp j from
      ⟨fun h j ↦ congrArg (fun v ↦ v.ofLp j) h, fun h ↦ WithLp.ofLp_injective 2 (funext h)⟩]
    simp only [precondPdhgStep_fst, projNonneg_apply, WithLp.ofLp_sub, Pi.sub_apply, hTmul]
    rw [forall_congr' fun j ↦ eq_comm.trans (eq_max_sub_mul_iff (hT.diag_pos (i := j))),
      forall_and, forall_and]
    refine and_congr_right fun hxStar ↦ and_congr_right fun hdual ↦ ?_
    rw [PiLp.inner_apply]
    refine ⟨fun hsum ↦ Finset.sum_eq_zero fun j _ ↦ ?_, fun hsum j ↦ ?_⟩
    · simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
      rw [← hsum j, mul_comm]
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hxStar k) (hdual k)).mp
        (by simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hsum)
        j (Finset.mem_univ j)
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hxStar, hprimal, hdual, hcs⟩ ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨hxStar, hdual, hcs⟩ := hfst.mp h1; rw [precondPdhgStep_snd, h1] at h2
    have h2' : Sigma *ᵥ (b.ofLp - A *ᵥ xStar.ofLp) = 0 := by
      simpa [two_smul, add_sub_cancel_left] using
        congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ (v - lamStar).ofLp) h2
    exact ⟨hxStar, (sub_eq_zero.mp
      (hS.mulVec_injective.eq_iff' (Matrix.mulVec_zero Sigma) |>.mp h2')).symm, hdual, hcs⟩
  · exact hfst.mpr ⟨hxStar, hdual, hcs⟩
  · rw [precondPdhgStep_snd, hfst.mpr ⟨hxStar, hdual, hcs⟩]; ext i; simp [hprimal, two_smul]

/-- Coupled `M`-metric quadratic form
`uᵀ T⁻¹ u + 2 ⟪v, A u⟫ + vᵀ Sigma⁻¹ v` on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)`. -/
def precondMetricQuad {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  u.ofLp ⬝ᵥ (T⁻¹ *ᵥ u.ofLp) + 2 * ⟪v, WithLp.toLp 2 (A *ᵥ u.ofLp)⟫_ℝ +
    v.ofLp ⬝ᵥ (Sigma⁻¹ *ᵥ v.ofLp)

/-- Definitional formula for `precondMetricQuad`. -/
lemma precondMetricQuad_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    precondMetricQuad A T Sigma u v = u.ofLp ⬝ᵥ (T⁻¹ *ᵥ u.ofLp) +
      2 * ⟪v, WithLp.toLp 2 (A *ᵥ u.ofLp)⟫_ℝ + v.ofLp ⬝ᵥ (Sigma⁻¹ *ᵥ v.ofLp) := rfl

/-- Associated coupled `M`-metric symmetric bilinear form on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)`. -/
def precondMetricInner {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (u₁ : EuclideanSpace ℝ (Fin n)) (v₁ : EuclideanSpace ℝ (Fin m))
    (u₂ : EuclideanSpace ℝ (Fin n)) (v₂ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  u₁.ofLp ⬝ᵥ (T⁻¹ *ᵥ u₂.ofLp) + ⟪v₁, WithLp.toLp 2 (A *ᵥ u₂.ofLp)⟫_ℝ +
    ⟪v₂, WithLp.toLp 2 (A *ᵥ u₁.ofLp)⟫_ℝ + v₁.ofLp ⬝ᵥ (Sigma⁻¹ *ᵥ v₂.ofLp)

/-- `precondMetricInner` evaluated on the diagonal equals `precondMetricQuad`. -/
@[simp] lemma precondMetricInner_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    precondMetricInner A T Sigma u v u v = precondMetricQuad A T Sigma u v := by
  simp only [precondMetricInner, precondMetricQuad_def]; ring

private lemma dotProduct_inv_mulVec_comm {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.PosDef) (u₁ u₂ : Fin n → ℝ) : u₁ ⬝ᵥ (T⁻¹ *ᵥ u₂) = u₂ ⬝ᵥ (T⁻¹ *ᵥ u₁) := by
  rw [dotProduct_comm u₁ (T⁻¹ *ᵥ u₂), Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hT.inv.isHermitian.isSymm]

private lemma precondMetricQuad_sub_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (hT : T.PosDef) (hS : Sigma.PosDef)
    (u u' : EuclideanSpace ℝ (Fin n)) (v v' : EuclideanSpace ℝ (Fin m)) :
    precondMetricQuad A T Sigma u v - precondMetricQuad A T Sigma u' v' -
        precondMetricQuad A T Sigma (u' - u) (v' - v) =
      2 * precondMetricInner A T Sigma u' v' (u - u') (v - v') := by
  rw [precondMetricQuad_def, precondMetricQuad_def, precondMetricQuad_def, precondMetricInner,
    show WithLp.toLp 2 (A *ᵥ (u' - u).ofLp) =
      WithLp.toLp 2 (A *ᵥ u'.ofLp) - WithLp.toLp 2 (A *ᵥ u.ofLp) by ext i; simp [Matrix.mulVec_sub],
    show WithLp.toLp 2 (A *ᵥ (u - u').ofLp) =
      WithLp.toLp 2 (A *ᵥ u.ofLp) - WithLp.toLp 2 (A *ᵥ u'.ofLp) by ext i; simp [Matrix.mulVec_sub]]
  simp only [WithLp.ofLp_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, inner_sub_left,
    inner_sub_right]
  linarith [dotProduct_inv_mulVec_comm hT u.ofLp u'.ofLp,
    dotProduct_inv_mulVec_comm hS v.ofLp v'.ofLp]

private lemma norm_sq_cfcSqrt_inv_mulVec {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.PosDef) (u : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 ((CFC.sqrt T)⁻¹ *ᵥ u.ofLp)‖ ^ 2 = u.ofLp ⬝ᵥ (T⁻¹ *ᵥ u.ofLp) := by
  set S := CFC.sqrt T
  have hdot : (∑ j : Fin n, ‖((WithLp.toLp 2 (S⁻¹ *ᵥ u.ofLp)).ofLp j)‖ ^ 2) =
      (S⁻¹ *ᵥ u.ofLp) ⬝ᵥ (S⁻¹ *ᵥ u.ofLp) := by
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [dotProduct, sq]
  rw [EuclideanSpace.norm_sq_eq, hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (posDef_cfcSqrt_inv hT).isHermitian.isSymm, Matrix.mulVec_mulVec,
    show S⁻¹ * S⁻¹ = T⁻¹ by rw [← cfcSqrt_mul_cfcSqrt hT.posSemidef, Matrix.mul_inv_rev],
    dotProduct_comm]

/-- Strict positivity of `precondMetricQuad` on nonzero pairs `(u, v) ≠ (0, 0)` whenever
`T.PosDef`, `Sigma.PosDef`, and `‖CFC.sqrt Sigma * A * CFC.sqrt T‖ < 1`. -/
theorem precondMetricQuad_pos_of_scaled_norm_lt_one {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Matrix (Fin m) (Fin m) ℝ) (hT : T.PosDef) (hS : Sigma.PosDef)
    (hnorm : ‖CFC.sqrt Sigma * A * CFC.sqrt T‖ < 1)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m))
    (huv : (u, v) ≠ (0, 0)) :
    0 < precondMetricQuad A T Sigma u v := by
  set ST := CFC.sqrt T; set SS := CFC.sqrt Sigma
  have hST : ST.PosDef := posDef_cfcSqrt hT; have hSS : SS.PosDef := posDef_cfcSqrt hS
  set uHat : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (ST⁻¹ *ᵥ u.ofLp)
  set vHat : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (SS⁻¹ *ᵥ v.ofLp)
  have hu_sq : ‖uHat‖ ^ 2 = u.ofLp ⬝ᵥ (T⁻¹ *ᵥ u.ofLp) := norm_sq_cfcSqrt_inv_mulVec hT u
  have hv_sq : ‖vHat‖ ^ 2 = v.ofLp ⬝ᵥ (Sigma⁻¹ *ᵥ v.ofLp) := norm_sq_cfcSqrt_inv_mulVec hS v
  have hA_eq : A = SS⁻¹ * (SS * A * ST) * ST⁻¹ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv ST (Ne.isUnit hST.det_pos.ne'), Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul SS (Ne.isUnit hSS.det_pos.ne'), Matrix.one_mul]
  have hcross : ⟪v, WithLp.toLp 2 (A *ᵥ u.ofLp)⟫_ℝ =
      ⟪vHat, WithLp.toLp 2 ((SS * A * ST) *ᵥ uHat.ofLp)⟫_ℝ := by
    rw [show ⟪v, WithLp.toLp 2 (A *ᵥ u.ofLp)⟫_ℝ = v.ofLp ⬝ᵥ (A *ᵥ u.ofLp) by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm],
      show ⟪vHat, WithLp.toLp 2 ((SS * A * ST) *ᵥ uHat.ofLp)⟫_ℝ =
          vHat.ofLp ⬝ᵥ ((SS * A * ST) *ᵥ uHat.ofLp) by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]]
    conv_lhs => rw [hA_eq]
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSS.inv.isHermitian.isSymm]
  have hcs : |⟪vHat, WithLp.toLp 2 ((SS * A * ST) *ᵥ uHat.ofLp)⟫_ℝ| ≤
      ‖SS * A * ST‖ * ‖uHat‖ * ‖vHat‖ := by
    calc |⟪vHat, WithLp.toLp 2 ((SS * A * ST) *ᵥ uHat.ofLp)⟫_ℝ|
        ≤ ‖vHat‖ * ‖WithLp.toLp 2 ((SS * A * ST) *ᵥ uHat.ofLp)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖vHat‖ * (‖SS * A * ST‖ * ‖uHat‖) :=
          mul_le_mul_of_nonneg_left ((SS * A * ST).l2_opNorm_mulVec uHat) (norm_nonneg vHat)
      _ = ‖SS * A * ST‖ * ‖uHat‖ * ‖vHat‖ := by ring
  have hcross_ge : -(‖SS * A * ST‖ * ‖uHat‖ * ‖vHat‖) ≤ ⟪v, WithLp.toLp 2 (A *ᵥ u.ofLp)⟫_ℝ := by
    rw [hcross]; exact (abs_le.mp hcs).1
  have hquad_ge : (1 - ‖SS * A * ST‖) * (‖uHat‖ ^ 2 + ‖vHat‖ ^ 2) +
      ‖SS * A * ST‖ * (‖uHat‖ - ‖vHat‖) ^ 2 ≤ precondMetricQuad A T Sigma u v := by
    rw [precondMetricQuad_def, ← hu_sq, ← hv_sq]; nlinarith
  have hpos_sum : 0 < ‖uHat‖ ^ 2 + ‖vHat‖ ^ 2 := by
    by_contra hle; push Not at hle
    have hu0 : ‖uHat‖ = 0 := by nlinarith [sq_nonneg ‖uHat‖, sq_nonneg ‖vHat‖]
    have hv0 : ‖vHat‖ = 0 := by nlinarith [sq_nonneg ‖uHat‖, sq_nonneg ‖vHat‖]
    exact huv (Prod.ext
      (WithLp.ofLp_injective 2 (hST.inv.mulVec_injective
        ((congrArg WithLp.ofLp (norm_eq_zero.mp hu0)).trans (Matrix.mulVec_zero _).symm)))
      (WithLp.ofLp_injective 2 (hSS.inv.mulVec_injective
        ((congrArg WithLp.ofLp (norm_eq_zero.mp hv0)).trans (Matrix.mulVec_zero _).symm))))
  linarith [mul_pos (sub_pos.mpr hnorm) hpos_sum,
    mul_nonneg (norm_nonneg (SS * A * ST)) (sq_nonneg (‖uHat‖ - ‖vHat‖))]

private lemma inv_diagonal_eq {n : ℕ} (d : Fin n → ℝ) (hd : ∀ j, d j ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun j ↦ (d j)⁻¹) := by
  refine Matrix.inv_eq_left_inv ?_; rw [Matrix.diagonal_mul_diagonal]; ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [inv_mul_cancel₀ (hd i)]
  · simp [hij]

/-- One-step `M`-metric Fejér descent inequality for preconditioned PDHG: when `T` is diagonal
positive definite and `Sigma` is positive definite, at any saddle point `(xStar, lamStar)` of
`lpLagrangian c A b`, one step `(xNext, lamNext) = precondPdhgStep c A b T Sigma x lam`
satisfies `‖zNext - zStar‖_M² ≤ ‖z - zStar‖_M² - ‖zNext - z‖_M²`. -/
theorem precondPdhg_metric_fejer_descent {m n : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (T : Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Matrix (Fin m) (Fin m) ℝ) (hT : T.PosDef) (hTdiag : T.IsDiag)
    (hS : Sigma.PosDef) {xStar : EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsaddle : IsSaddlePoint c A b xStar lamStar)
    (x xNext : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m))
    (hstep : (xNext, lamNext) = precondPdhgStep c A b T Sigma x lam) :
    precondMetricQuad A T Sigma (xNext - xStar) (lamNext - lamStar) ≤
      precondMetricQuad A T Sigma (x - xStar) (lam - lamStar) -
        precondMetricQuad A T Sigma (xNext - x) (lamNext - lam) := by
  obtain ⟨hxStar, hprimal, _, _⟩ := (isSaddlePoint_iff_kkt c A b xStar lamStar).mp hsaddle
  have hxEq' : (precondPdhgStep c A b T Sigma x lam).1 = xNext := (congrArg Prod.fst hstep).symm
  have hxEq : xNext = projNonneg (x - WithLp.toLp 2 (T *ᵥ (c.ofLp - Aᵀ *ᵥ lam.ofLp))) := hxEq'.symm
  have hlamEq : lamNext =
      lam + WithLp.toLp 2 (Sigma *ᵥ (b.ofLp - A *ᵥ (2 • xNext.ofLp - x.ofLp))) := by
    have h := congrArg Prod.snd hstep; rwa [precondPdhgStep_snd, hxEq'] at h
  have hT_eq : T = Matrix.diagonal (Matrix.diag T) := hTdiag.diagonal_diag.symm
  have hT_pos : ∀ j, 0 < T j j := fun j ↦ hT.diag_pos (i := j)
  have hTinv_eq : T⁻¹ = Matrix.diagonal (fun j ↦ (T j j)⁻¹) := by
    conv_lhs => rw [hT_eq]
    rw [inv_diagonal_eq (Matrix.diag T) (fun j ↦ (hT_pos j).ne')]; rfl
  have hT_mulVec : ∀ v : Fin n → ℝ, ∀ j, (T *ᵥ v) j = T j j * v j := fun v j ↦ by
    conv_lhs => rw [hT_eq, Matrix.mulVec_diagonal, Matrix.diag_apply]
  have hTinv_mulVec : ∀ v : Fin n → ℝ, ∀ j, (T⁻¹ *ᵥ v) j = (T j j)⁻¹ * v j := fun v j ↦ by
    rw [hTinv_eq, Matrix.mulVec_diagonal]
  set z := x - WithLp.toLp 2 (T *ᵥ (c.ofLp - Aᵀ *ᵥ lam.ofLp))
  have hvi_sum :
      ⟪c - WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp), xNext - xStar⟫_ℝ ≤
        (xNext - xStar).ofLp ⬝ᵥ (T⁻¹ *ᵥ (x - xNext).ofLp) := by
    have hle_sum : ∑ j : Fin n,
        (T j j)⁻¹ * (z.ofLp j - xNext.ofLp j) * (xStar.ofLp j - xNext.ofLp j) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ ↦ ?_
      have hle : (z.ofLp j - xNext.ofLp j) * (xStar.ofLp j - xNext.ofLp j) ≤ 0 := by
        rw [hxEq, projNonneg_apply]; rcases le_total (z.ofLp j) 0 with hj | hj
        · rw [max_eq_right hj, sub_zero, sub_zero]
          exact mul_nonpos_of_nonpos_of_nonneg hj (hxStar j)
        · rw [max_eq_left hj, sub_self, zero_mul]
      rw [mul_assoc]; exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hT_pos j).le) hle
    have hterm : ∀ j : Fin n,
        (T j j)⁻¹ * (z.ofLp j - xNext.ofLp j) * (xStar.ofLp j - xNext.ofLp j) =
          (c.ofLp j - (Aᵀ *ᵥ lam.ofLp) j) * (xNext.ofLp j - xStar.ofLp j) -
            (xNext.ofLp j - xStar.ofLp j) * (T⁻¹ *ᵥ (x - xNext).ofLp) j := fun j ↦ by
      have hz_j : z.ofLp j = x.ofLp j - T j j * (c.ofLp j - (Aᵀ *ᵥ lam.ofLp) j) := by
        simp [z, hT_mulVec]
      have hTne : T j j ≠ 0 := (hT_pos j).ne'
      rw [hz_j, hTinv_mulVec]; simp only [WithLp.ofLp_sub, Pi.sub_apply]; field_simp; ring
    simp_rw [hterm, Finset.sum_sub_distrib, sub_nonpos] at hle_sum
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using hle_sum
  have hsaddle_x : 0 ≤ ⟪c - WithLp.toLp 2 (Aᵀ *ᵥ lamStar.ofLp), xNext - xStar⟫_ℝ := by
    have hle := (hsaddle.2 xNext lamStar (fun j ↦ by rw [hxEq]; exact projNonneg_nonneg z j)).2
    rwa [← sub_nonneg, lpLagrangian_sub_left] at hle
  have hprimal_ineq : 0 ≤ (xNext - xStar).ofLp ⬝ᵥ (T⁻¹ *ᵥ (x - xNext).ofLp) +
      ⟪lam - lamStar, WithLp.toLp 2 (A *ᵥ (xNext - xStar).ofLp)⟫_ℝ := by
    rw [show c - WithLp.toLp 2 (Aᵀ *ᵥ lamStar.ofLp) = (c - WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp)) +
        WithLp.toLp 2 (Aᵀ *ᵥ (lam - lamStar).ofLp) by ext j; simp [Matrix.mulVec_sub],
      inner_add_left, ← inner_toLp_mulVec] at hsaddle_x
    linarith
  have hdual_eq : (lamNext - lamStar).ofLp ⬝ᵥ (Sigma⁻¹ *ᵥ (lam - lamNext).ofLp) =
      2 * ⟪lamNext - lamStar, WithLp.toLp 2 (A *ᵥ (xNext - xStar).ofLp)⟫_ℝ -
        ⟪lamNext - lamStar, WithLp.toLp 2 (A *ᵥ (x - xStar).ofLp)⟫_ℝ := by
    have hdiff : Sigma⁻¹ *ᵥ (lam - lamNext).ofLp =
        A *ᵥ (2 • (xNext - xStar).ofLp - (x - xStar).ofLp) := by
      have hlam_sub : (lamNext - lam).ofLp =
          Sigma *ᵥ (b.ofLp - A *ᵥ (2 • xNext.ofLp - x.ofLp)) := by
        simpa [add_sub_cancel_left] using
          congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ (v - lam).ofLp) hlamEq
      calc Sigma⁻¹ *ᵥ (lam - lamNext).ofLp
          = -(Sigma⁻¹ *ᵥ (lamNext - lam).ofLp) := by
              rw [WithLp.ofLp_sub, ← neg_sub lamNext.ofLp lam.ofLp, Matrix.mulVec_neg]; rfl
        _ = -(Sigma⁻¹ *ᵥ (Sigma *ᵥ (b.ofLp - A *ᵥ (2 • xNext.ofLp - x.ofLp)))) := by rw [hlam_sub]
        _ = -(b.ofLp - A *ᵥ (2 • xNext.ofLp - x.ofLp)) := by
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Sigma (Ne.isUnit hS.det_pos.ne'),
                Matrix.one_mulVec]
        _ = A *ᵥ (2 • xNext.ofLp - x.ofLp) - A *ᵥ xStar.ofLp := by rw [hprimal]; abel
        _ = A *ᵥ (2 • (xNext - xStar).ofLp - (x - xStar).ofLp) := by
              rw [← Matrix.mulVec_sub]; congr 1; ext j; simp [two_smul]; ring
    rw [hdiff, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
      nsmul_eq_mul, Nat.cast_ofNat]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
  have hinner_nonneg : 0 ≤ precondMetricInner A T Sigma
      (xNext - xStar) (lamNext - lamStar) (x - xNext) (lam - lamNext) := by
    rw [precondMetricInner, hdual_eq,
      show WithLp.toLp 2 (A *ᵥ (x - xNext).ofLp) = WithLp.toLp 2 (A *ᵥ (x - xStar).ofLp) -
          WithLp.toLp 2 (A *ᵥ (xNext - xStar).ofLp) by ext i; simp [Matrix.mulVec_sub],
      show lam - lamNext = (lam - lamStar) - (lamNext - lamStar) by abel]
    simp only [inner_sub_right, inner_sub_left] at hprimal_ineq ⊢; linarith
  have hthree := precondMetricQuad_sub_sub A T Sigma hT hS
    (x - xStar) (xNext - xStar) (lam - lamStar) (lamNext - lamStar)
  rw [show (xNext - xStar) - (x - xStar) = xNext - x by abel,
    show (lamNext - lamStar) - (lam - lamStar) = lamNext - lam by abel,
    show (x - xStar) - (xNext - xStar) = x - xNext by abel,
    show (lam - lamStar) - (lamNext - lamStar) = lam - lamNext by abel] at hthree
  linarith

private lemma lagr_2x1 (c₁ c₂ b x₁ x₂ l : ℝ) :
    lpLagrangian (WithLp.toLp 2 ![c₁, c₂]) (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ)
      (WithLp.toLp 2 ![b]) (WithLp.toLp 2 ![x₁, x₂]) (WithLp.toLp 2 ![l]) =
    c₁ * x₁ + c₂ * x₂ - l * (x₁ + x₂) + b * l := by
  simp only [lpLagrangian_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two]; norm_num; ring

private lemma l2_opNorm_row1_mul_cfcSqrt_le {n : ℕ} (A : Matrix (Fin 1) (Fin n) ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosDef) {r : ℝ} (hr : 0 ≤ r)
    (hquad : (Aᵀ *ᵥ ![1]) ⬝ᵥ (T *ᵥ (Aᵀ *ᵥ ![1])) ≤ r ^ 2) :
    ‖CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) * A * CFC.sqrt T‖ ≤ r := by
  rw [CFC.sqrt_one, Matrix.one_mul, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun u ↦ ?_
  change ‖WithLp.toLp 2 ((A * CFC.sqrt T) *ᵥ u.ofLp)‖ ≤ r * ‖u‖
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hr (norm_nonneg u)) ?_
  set v : Fin n → ℝ := Aᵀ *ᵥ ![1]
  set w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (CFC.sqrt T *ᵥ v)
  have hS_symm : (CFC.sqrt T)ᵀ = CFC.sqrt T := (posDef_cfcSqrt hT).isHermitian.isSymm
  have hcoord : ((A * CFC.sqrt T) *ᵥ u.ofLp) 0 = ⟪w, u⟫_ℝ := by
    rw [← Matrix.mulVec_mulVec]
    have hA0 : ∀ y : Fin n → ℝ, (A *ᵥ y) 0 = v ⬝ᵥ y := fun y ↦ by
      simp [v, Matrix.mulVec, dotProduct]
    rw [hA0, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm,
      show ⟪w, u⟫_ℝ = w.ofLp ⬝ᵥ u.ofLp by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]]
  have hnorm_lhs : ‖WithLp.toLp 2 ((A * CFC.sqrt T) *ᵥ u.ofLp)‖ ^ 2 = ⟪w, u⟫_ℝ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs,
      hcoord]
  have hw_sq : ‖w‖ ^ 2 = v ⬝ᵥ (T *ᵥ v) := by
    rw [EuclideanSpace.norm_sq_eq,
      show (∑ j : Fin n, ‖w.ofLp j‖ ^ 2) = (CFC.sqrt T *ᵥ v) ⬝ᵥ (CFC.sqrt T *ᵥ v) by
        simp only [w, Real.norm_eq_abs, sq_abs]; simp only [dotProduct, sq],
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm, Matrix.mulVec_mulVec,
      cfcSqrt_mul_cfcSqrt hT.posSemidef, dotProduct_comm]
  rw [hnorm_lhs, mul_pow]
  calc ⟪w, u⟫_ℝ ^ 2
      = |⟪w, u⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖w‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w u) 2
    _ = ‖w‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _
    _ = (v ⬝ᵥ (T *ᵥ v)) * ‖u‖ ^ 2 := by rw [hw_sq]
    _ ≤ r ^ 2 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hquad (sq_nonneg _)

private lemma step_2x1 (c₁ c₂ x₁ x₂ b l : ℝ) :
    precondPdhgStep (WithLp.toLp 2 ![c₁, c₂]) (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ)
      (WithLp.toLp 2 ![b]) ((1 / 10 : ℝ) • (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.toLp 2 ![x₁, x₂]) (WithLp.toLp 2 ![l]) =
    let x₁' := max (x₁ - (1 / 10) * (2 * (c₁ - l) + (c₂ - l))) 0
    let x₂' := max (x₂ - (1 / 10) * ((c₁ - l) + 2 * (c₂ - l))) 0
    (WithLp.toLp 2 ![x₁', x₂'], WithLp.toLp 2 ![l + (b - (2 * x₁' - x₁ + (2 * x₂' - x₂)))]) := by
  have hfst : (precondPdhgStep (WithLp.toLp 2 ![c₁, c₂])
      (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ) (WithLp.toLp 2 ![b])
      ((1 / 10 : ℝ) • (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (WithLp.toLp 2 ![x₁, x₂]) (WithLp.toLp 2 ![l])).1 =
      WithLp.toLp 2 ![max (x₁ - (1 / 10) * (2 * (c₁ - l) + (c₂ - l))) 0,
        max (x₂ - (1 / 10) * ((c₁ - l) + 2 * (c₂ - l))) 0] := by
    ext j; fin_cases j <;>
    · simp only [precondPdhgStep, projNonneg_apply, WithLp.ofLp_sub, Pi.sub_apply, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_one,
        Fin.sum_univ_two]
      norm_num; ring_nf
  refine Prod.ext hfst ?_; rw [precondPdhgStep_snd, hfst]; ext i; fin_cases i
  simp only [WithLp.ofLp_add, Pi.add_apply, two_smul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, Matrix.one_apply]
  norm_num; ring

private lemma quad_2x1 (x₁ x₂ l : ℝ) :
    precondMetricQuad (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ)
      ((1 / 10 : ℝ) • (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (WithLp.toLp 2 ![x₁, x₂]) (WithLp.toLp 2 ![l]) =
    (20 / 3) * x₁ ^ 2 - (20 / 3) * x₁ * x₂ + (20 / 3) * x₂ ^ 2 + 2 * l * (x₁ + x₂) + l ^ 2 := by
  rw [precondMetricQuad_def,
    show ((1 / 10 : ℝ) • (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      !![20 / 3, -10 / 3; -10 / 3, 20 / 3] from Matrix.inv_eq_left_inv (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num),
    inv_one, Matrix.one_mulVec]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, Matrix.mulVec,
    Fin.sum_univ_one, Fin.sum_univ_two]; norm_num; ring

/-- Non-diagonal `T.PosDef` counterexample to preconditioned PDHG: for the symmetric
positive-definite matrix `T = (1 / 10 : ℝ) • !![2, 1; 1, 2]`, `Sigma = 1`, and `A = !![1, 1]`,
the scaled operator norm satisfies `‖CFC.sqrt Sigma * A * CFC.sqrt T‖ < 1` (so the coupled
`M`-metric is strictly positive definite), yet `(xStar, lamStar) = (!₂[1, 0], !₂[10])` is a fixed
point of `precondPdhgStep` that fails to be a saddle point, and both the `M`-metric Fejér
inequality and `M`-metric monotonicity fail at `(x, lam) = (!₂[1, 1], 0)`. -/
theorem precondPdhg_nonDiag_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ)
      (Sigma : Matrix (Fin 1) (Fin 1) ℝ),
      T.PosDef ∧ ¬ T.IsDiag ∧ Sigma.PosDef ∧ ‖CFC.sqrt Sigma * A * CFC.sqrt T‖ < 1 ∧
      (∃ (c xStar : EuclideanSpace ℝ (Fin 2)) (b lamStar : EuclideanSpace ℝ (Fin 1)),
        Function.IsFixedPt (fun z ↦ precondPdhgStep c A b T Sigma z.1 z.2) (xStar, lamStar) ∧
          ¬ IsSaddlePoint c A b xStar lamStar) ∧
      (∃ (c xStar x xNext : EuclideanSpace ℝ (Fin 2))
          (b lamStar lam lamNext : EuclideanSpace ℝ (Fin 1)),
        IsSaddlePoint c A b xStar lamStar ∧
          (xNext, lamNext) = precondPdhgStep c A b T Sigma x lam ∧
          0 < precondMetricQuad A T Sigma (xNext - x) (lamNext - lam) ∧
          precondMetricQuad A T Sigma (x - xStar) (lam - lamStar) <
            precondMetricQuad A T Sigma (xNext - xStar) (lamNext - lamStar) ∧
          precondMetricQuad A T Sigma (x - xStar) (lam - lamStar) -
              precondMetricQuad A T Sigma (xNext - x) (lamNext - lam) <
            precondMetricQuad A T Sigma (xNext - xStar) (lamNext - lamStar)) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
  let T : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • !![2, 1; 1, 2]
  let Sigma : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hT : T.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [T], fun v hv ↦ ?_⟩
    have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext fun i ↦ by fin_cases i <;> simp [h])
    rw [show star v ⬝ᵥ (T *ᵥ v) = (1 / 10) * (v 0 ^ 2 + v 1 ^ 2 + (v 0 + v 1) ^ 2) by
      simp only [T, star_trivial, dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_two]
      norm_num; ring]
    rcases hv' with h0 | h1 <;> positivity
  have hT_nondiag : ¬ T.IsDiag := by
    intro hdiag
    have h01 := hdiag (show (0 : Fin 2) ≠ 1 by decide)
    norm_num [T] at h01
  have hnorm : ‖CFC.sqrt Sigma * A * CFC.sqrt T‖ < 1 := by
    have hle : ‖CFC.sqrt Sigma * A * CFC.sqrt T‖ ≤ 9 / 10 := by
      refine l2_opNorm_row1_mul_cfcSqrt_le A hT (by norm_num) ?_
      simp only [A, T, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_one, Fin.sum_univ_two]
      norm_num
    linarith
  refine ⟨A, T, Sigma, hT, hT_nondiag, Matrix.PosDef.one, hnorm, ?_, ?_⟩
  · let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 30]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![10]
    refine ⟨c, xStar, b, lamStar, ?_, ?_⟩
    · change precondPdhgStep c A b T Sigma xStar lamStar = (xStar, lamStar)
      dsimp only [c, A, b, T, Sigma, xStar, lamStar]; rw [step_2x1]; norm_num
    · intro hs
      have hle := (hs.2 (WithLp.toLp 2 ![2, 0]) lamStar (fun j ↦ by fin_cases j <;> simp)).2
      dsimp only [c, A, b, xStar, lamStar] at hle; rw [lagr_2x1, lagr_2x1] at hle; linarith
  · let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 10]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let lamStar : EuclideanSpace ℝ (Fin 1) := 0
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let lam : EuclideanSpace ℝ (Fin 1) := 0
    let xNext : EuclideanSpace ℝ (Fin 2) := 0
    let lamNext : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3]
    refine ⟨c, xStar, x, xNext, b, lamStar, lam, lamNext, ?_, ?_, ?_⟩
    · rw [isSaddlePoint_iff_kkt]
      refine ⟨fun j ↦ by fin_cases j <;> simp [xStar], ?_, fun j ↦ ?_, ?_⟩
      · ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, xStar, b]
      · fin_cases j <;> simp [Matrix.mulVec, dotProduct, c, A, lamStar]
      · simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, c, A,
          xStar, lamStar]
    · have hs : precondPdhgStep c A b T Sigma x lam = (xNext, lamNext) := by
        have hlam0 : lam = WithLp.toLp 2 ![0] := by ext i; fin_cases i; simp [lam]
        have hxNext0 : xNext = WithLp.toLp 2 ![0, 0] := by ext j; fin_cases j <;> simp [xNext]
        rw [hlam0, hxNext0]
        dsimp only [c, A, b, T, Sigma, x, lamNext]; rw [step_2x1]; norm_num
      exact hs.symm
    · rw [show x - xStar = WithLp.toLp 2 ![0, 1] by ext j; fin_cases j <;> simp [x, xStar],
        show lam - lamStar = WithLp.toLp 2 ![0] by ext i; fin_cases i; simp [lam, lamStar],
        show xNext - x = WithLp.toLp 2 ![-1, -1] by ext j; fin_cases j <;> simp [xNext, x],
        show lamNext - lam = WithLp.toLp 2 ![3] by ext i; fin_cases i; simp [lamNext, lam],
        show xNext - xStar = WithLp.toLp 2 ![-1, 0] by ext j; fin_cases j <;> simp [xNext, xStar]]
      dsimp only [A, T, Sigma]; rw [quad_2x1, quad_2x1, quad_2x1]
      refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `precondPdhg_metric_fejer_descent`
and `precondMetricQuad_pos_of_scaled_norm_lt_one`: exhibits a concrete LP with nonzero saddle
point `(xStar, lamStar)`, diagonal positive-definite preconditioners `(T, Sigma)` satisfying
`‖CFC.sqrt Sigma * A * CFC.sqrt T‖ < 1`, a non-optimal iterate `(x, lam) ≠ (xStar, lamStar)`,
strictly positive initial `M`-metric distance, and Fejér descent for one preconditioned PDHG
step. -/
theorem precondPdhg_fejer_nonvacuity_witness :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ)
      (Sigma : Matrix (Fin 1) (Fin 1) ℝ) (c xStar x xNext : EuclideanSpace ℝ (Fin 2))
      (b lamStar lam lamNext : EuclideanSpace ℝ (Fin 1)),
      T.PosDef ∧ T.IsDiag ∧ Sigma.PosDef ∧ ‖CFC.sqrt Sigma * A * CFC.sqrt T‖ < 1 ∧
      IsSaddlePoint c A b xStar lamStar ∧ xStar ≠ 0 ∧ lamStar ≠ 0 ∧
      (x, lam) ≠ (xStar, lamStar) ∧
      (xNext, lamNext) = precondPdhgStep c A b T Sigma x lam ∧
      0 < precondMetricQuad A T Sigma (x - xStar) (lam - lamStar) ∧
      precondMetricQuad A T Sigma (xNext - xStar) (lamNext - lamStar) ≤
        precondMetricQuad A T Sigma (x - xStar) (lam - lamStar) -
          precondMetricQuad A T Sigma (xNext - x) (lamNext - lam) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
  let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![1 / 4, 1 / 4] : Fin 2 → ℝ)
  let Sigma : Matrix (Fin 1) (Fin 1) ℝ := 1
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let lam : EuclideanSpace ℝ (Fin 1) := 0
  let step := precondPdhgStep c A b T Sigma x lam
  have hT : T.PosDef := Matrix.PosDef.diagonal (fun j ↦ by fin_cases j <;> norm_num)
  have hTdiag : T.IsDiag := Matrix.isDiag_diagonal _
  have hS : Sigma.PosDef := Matrix.PosDef.one
  have hnorm : ‖CFC.sqrt Sigma * A * CFC.sqrt T‖ < 1 := by
    have hle : ‖CFC.sqrt Sigma * A * CFC.sqrt T‖ ≤ 3 / 4 := by
      refine l2_opNorm_row1_mul_cfcSqrt_le A hT (by norm_num) ?_
      simp only [A, T, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.diagonal_apply,
        Fin.sum_univ_one, Fin.sum_univ_two]
      norm_num
    linarith
  have hsaddle : IsSaddlePoint c A b xStar lamStar := by
    rw [isSaddlePoint_iff_kkt]
    refine ⟨fun j ↦ by fin_cases j <;> simp [xStar], ?_, fun j ↦ ?_, ?_⟩
    · ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, xStar, b]
    · fin_cases j <;> simp [Matrix.mulVec, dotProduct, c, A, lamStar]
    · simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, c, A,
        xStar, lamStar]
  have hxStar_ne : xStar ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    norm_num [xStar] at h0
  have hlamStar_ne : lamStar ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    norm_num [lamStar] at h0
  have hne : (x, lam) ≠ (xStar, lamStar) := by
    intro h
    have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦ p.1.ofLp 1) h
    norm_num [x, xStar] at hx
  have hdiff_ne : (x - xStar, lam - lamStar) ≠ (0, 0) := by
    intro h
    exact hne (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h))
      (sub_eq_zero.mp (congrArg Prod.snd h)))
  exact ⟨A, T, Sigma, c, xStar, x, step.1, b, lamStar, lam, step.2,
    hT, hTdiag, hS, hnorm, hsaddle, hxStar_ne, hlamStar_ne, hne, rfl,
    precondMetricQuad_pos_of_scaled_norm_lt_one A T Sigma hT hS hnorm
      (x - xStar) (lam - lamStar) hdiff_ne,
    precondPdhg_metric_fejer_descent c A b T Sigma hT hTdiag hS hsaddle
      x step.1 lam step.2 rfl⟩

end PreconditionedPDHG

end Papers.arxiv_2506_17650

end
