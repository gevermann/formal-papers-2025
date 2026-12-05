module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn Linehan, Radu Balan, "CUR Matrix
   Approximation through Convex Optimization for Feature Selection", arXiv:2505.16032v1,
   https://arxiv.org/abs/2505.16032v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Dynamics.FixedPoints.Basic
public import Papers.arxiv_2505_16032.Defs

import PaperLib.Analysis.FixedPoint.StronglyNonexpansive.Opial

/-!
# Kronecker Operator Bounds, Proximal Nonexpansiveness, and Fixed-Point Convergence

This module establishes the spectral, operator-norm, proximal, and fixed-point convergence lemmas
underlying the convergence analysis of the surrogate-functional iteration in Section 4.1 of Linehan
and Balan (`arXiv:2505.16032v1`), together with the corresponding row-selection operator bounds.

## Main declarations

* `Papers.arxiv_2505_16032.isSymm_kronecker_gram`,
  `Papers.arxiv_2505_16032.posSemidef_kronecker_gram`,
  `Papers.arxiv_2505_16032.vec_dotProduct_kronecker_gram_mulVec_vec`,
  `Papers.arxiv_2505_16032.vec_dotProduct_kronecker_gram_mulVec_vec_eq_norm_sq`,
  `Papers.arxiv_2505_16032.vec_dotProduct_kronecker_gram_mulVec_vec_eq_norm_sqrt_sq`: symmetry,
  positive semidefiniteness, and Frobenius / matrix-square-root quadratic-form identities for
  `(Xᵀ * X) ⊗ₖ (X * Xᵀ)`.
* `Papers.arxiv_2505_16032.spectralNorm_kronecker_gram_le_singularValue_zero_pow_four`,
  `Papers.arxiv_2505_16032.singularValue_zero_pow_four_eq_spectralNorm_pow_four`,
  `Papers.arxiv_2505_16032.spectralNorm_kronecker_gram_le_spectralNorm_pow_four`,
  `Papers.arxiv_2505_16032.spectralNorm_row_kronecker_gram_le`: spectral-norm bounds for the
  column- and row-selection Kronecker Gram matrices.
* `Papers.arxiv_2505_16032.opNorm_surrogateLinearOp_le`,
  `Papers.arxiv_2505_16032.vec_surrogateLinearOp`,
  `Papers.arxiv_2505_16032.opNorm_surrogateLinearOp_eq_spectralNorm`,
  `Papers.arxiv_2505_16032.spectralNorm_mu_sub_kronecker_gram_le`: operator-norm bound and
  Kronecker matrix representation for `\mathscr{L}(U) = μ U - X Xᵀ U Xᵀ X`.
* `Papers.arxiv_2505_16032.linftyProx_variational_ineq`,
  `Papers.arxiv_2505_16032.firmlyNonexpansive_linftyProx`,
  `Papers.arxiv_2505_16032.nonexpansive_linftyProx`,
  `Papers.arxiv_2505_16032.nonexpansive_surrogateStep`,
  `Papers.arxiv_2505_16032.lipschitzWith_one_surrogateStep`,
  `Papers.arxiv_2505_16032.isNonexpansiveOn_surrogateStep`,
  `Papers.arxiv_2505_16032.nonexpansive_rowSurrogateStep`,
  `Papers.arxiv_2505_16032.lipschitzWith_one_rowSurrogateStep`,
  `Papers.arxiv_2505_16032.isNonexpansiveOn_rowSurrogateStep`: first-order variational inequality
  and firm nonexpansiveness of the Euclidean `ℓ_∞` proximal map, and Frobenius nonexpansiveness of
  the column- and row-selection surrogate update maps.
* `Papers.arxiv_2505_16032.tendsto_iterate_of_nonexpansive_of_asymptoticallyRegular`,
  `Papers.arxiv_2505_16032.fixedPoints_nonempty_iff_exists_isBounded_orbit`: finite-dimensional
  fixed-point convergence for nonexpansive, asymptotically regular matrix maps with a nonempty
  fixed-point set (and equivalence with boundedness of an orbit).

## Source correspondence

* Section 4.1 (`main.tex:380-490`) and Section 3.3 (`main.tex:294`):
  - `\label{lemma:psd}` (`main.tex:380-397`): `isSymm_kronecker_gram`, `posSemidef_kronecker_gram`,
    `vec_dotProduct_kronecker_gram_mulVec_vec`, `frobenius_inner_gram_sandwich_eq_trace`,
    `vec_dotProduct_kronecker_gram_mulVec_vec_eq_norm_sq`,
    `vec_dotProduct_kronecker_gram_mulVec_vec_eq_norm_sqrt_sq`.
  - `\label{lemma:sigma_bound}` (`main.tex:399-428`) and row analog (`main.tex:294`):
    `spectralNorm_kronecker_gram_le_singularValue_zero_pow_four`,
    `singularValue_zero_pow_four_eq_spectralNorm_pow_four`,
    `spectralNorm_kronecker_gram_le_spectralNorm_pow_four`, `spectralNorm_row_kronecker_gram_le`.
  - `\label{lem:L_opnorm}` (`main.tex:430-449`): `opNorm_surrogateLinearOp_le`,
    `vec_surrogateLinearOp`, `opNorm_surrogateLinearOp_eq_spectralNorm`,
    `spectralNorm_mu_sub_kronecker_gram_le`.
  - `\label{lem:nonexp}` (`main.tex:451-474`) and row analog (`main.tex:294, 345`):
    `linftyProx_variational_ineq`, `firmlyNonexpansive_linftyProx`, `nonexpansive_linftyProx`,
    `nonexpansive_surrogateStep`, `lipschitzWith_one_surrogateStep`,
    `isNonexpansiveOn_surrogateStep`, `nonexpansive_rowSurrogateStep`,
    `lipschitzWith_one_rowSurrogateStep`, `isNonexpansiveOn_rowSurrogateStep`.
  - `\label{thm:conv_maintext}` (`main.tex:487-490`):
    `tendsto_iterate_of_nonexpansive_of_asymptoticallyRegular`,
    `fixedPoints_nonempty_iff_exists_isBounded_orbit`.

## Formalization Notes

* See `README.md#formalization-notes` for `\label{thm:conv_maintext}` (`main.tex:487-490`),
  where convergence of `T^k(W^0)` to a fixed point requires `(Function.fixedPoints T).Nonempty`
  (equivalently, a bounded orbit).
-/

public section

namespace Papers.arxiv_2505_16032

open Matrix
open scoped InnerProductSpace Kronecker Matrix.Norms.Frobenius NNReal

/-! ### 1. Symmetry, Positive Semidefiniteness, and Quadratic Forms of Kronecker Gram Matrices -/

section KroneckerGram

private theorem posSemidef_transpose_mul_self_real {m n : Type*} [Fintype m] [Finite n]
    (A : Matrix m n ℝ) : (Aᵀ * A).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A

private theorem posSemidef_mul_transpose_self_real {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) : (A * Aᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A

/-- The Kronecker Gram matrix `(Xᵀ * X) ⊗ₖ (X * Xᵀ)` is symmetric. -/
theorem isSymm_kronecker_gram {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    ((Xᵀ * X) ⊗ₖ (X * Xᵀ)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_kronecker, transpose_mul, transpose_transpose,
    transpose_mul, transpose_transpose]

/-- The row-selection Kronecker Gram matrix `(Xᵀ * X) ⊗ₖ (C * Cᵀ)` is symmetric. -/
theorem isSymm_row_kronecker_gram {m n c : Type*} [Fintype m] [Fintype c]
    (X : Matrix m n ℝ) (C : Matrix m c ℝ) :
    ((Xᵀ * X) ⊗ₖ (C * Cᵀ)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_kronecker, transpose_mul, transpose_transpose,
    transpose_mul, transpose_transpose]

/-- The Kronecker Gram matrix `(Xᵀ * X) ⊗ₖ (X * Xᵀ)` is positive semidefinite. -/
theorem posSemidef_kronecker_gram {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    ((Xᵀ * X) ⊗ₖ (X * Xᵀ)).PosSemidef :=
  (posSemidef_transpose_mul_self_real X).kronecker (posSemidef_mul_transpose_self_real X)

/-- The row-selection Kronecker Gram matrix `(Xᵀ * X) ⊗ₖ (C * Cᵀ)` is positive semidefinite. -/
theorem posSemidef_row_kronecker_gram {m n c : Type*} [Fintype m] [Finite n] [Fintype c]
    (X : Matrix m n ℝ) (C : Matrix m c ℝ) :
    ((Xᵀ * X) ⊗ₖ (C * Cᵀ)).PosSemidef :=
  (posSemidef_transpose_mul_self_real X).kronecker (posSemidef_mul_transpose_self_real C)

private theorem vec_dotProduct_vec {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    A.vec ⬝ᵥ B.vec = ⟪A, B⟫_ℝ := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm, Matrix.frobenius_real_inner_eq_sum_mul]
  rfl

/-- Vectorized quadratic-form identity relating `(Xᵀ * X) ⊗ₖ (X * Xᵀ)` on `V.vec` to the Frobenius
inner product `⟪(X * Xᵀ) * V * (Xᵀ * X), V⟫_ℝ`. -/
theorem vec_dotProduct_kronecker_gram_mulVec_vec {m n : Type*} [Fintype m] [Fintype n]
    (X V : Matrix m n ℝ) :
    V.vec ⬝ᵥ (((Xᵀ * X) ⊗ₖ (X * Xᵀ)) *ᵥ V.vec) = ⟪(X * Xᵀ) * V * (Xᵀ * X), V⟫_ℝ := by
  have hmul : ((Xᵀ * X) ⊗ₖ (X * Xᵀ)) *ᵥ V.vec = ((X * Xᵀ) * V * (Xᵀ * X)).vec := by
    rw [Matrix.kronecker_mulVec_vec, transpose_mul, transpose_transpose]
  rw [hmul, vec_dotProduct_vec, real_inner_comm]

/-- Trace representation `⟪(X * Xᵀ) * V * (Xᵀ * X), V⟫_ℝ = ((X * Xᵀ) * V * (Xᵀ * X) * Vᵀ).trace`
of the Frobenius sandwich inner product. -/
theorem frobenius_inner_gram_sandwich_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (X V : Matrix m n ℝ) :
    ⟪(X * Xᵀ) * V * (Xᵀ * X), V⟫_ℝ = ((X * Xᵀ) * V * (Xᵀ * X) * Vᵀ).trace := by
  rw [real_inner_comm, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, trace_mul_comm]

/-- The Frobenius sandwich quadratic form `⟪(X * Xᵀ) * V * (Xᵀ * X), V⟫_ℝ` equals the squared
Frobenius norm `‖Xᵀ * V * Xᵀ‖ ^ 2`. -/
theorem frobenius_inner_gram_sandwich_eq_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (X V : Matrix m n ℝ) :
    ⟪(X * Xᵀ) * V * (Xᵀ * X), V⟫_ℝ = ‖Xᵀ * V * Xᵀ‖ ^ 2 := by
  rw [frobenius_inner_gram_sandwich_eq_trace, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
  calc
    ((X * Xᵀ) * V * (Xᵀ * X) * Vᵀ).trace
      = ((X * Xᵀ * V * Xᵀ) * (X * Vᵀ)).trace := by simp only [Matrix.mul_assoc]
    _ = ((X * Vᵀ) * (X * Xᵀ * V * Xᵀ)).trace := trace_mul_comm _ _
    _ = ((Xᵀ * V * Xᵀ)ᵀ * (Xᵀ * V * Xᵀ)).trace := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Evaluating the quadratic form of `(Xᵀ * X) ⊗ₖ (X * Xᵀ)` at `V.vec` yields `‖Xᵀ * V * Xᵀ‖ ^ 2`.
-/
theorem vec_dotProduct_kronecker_gram_mulVec_vec_eq_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (X V : Matrix m n ℝ) :
    V.vec ⬝ᵥ (((Xᵀ * X) ⊗ₖ (X * Xᵀ)) *ᵥ V.vec) = ‖Xᵀ * V * Xᵀ‖ ^ 2 := by
  rw [vec_dotProduct_kronecker_gram_mulVec_vec, frobenius_inner_gram_sandwich_eq_norm_sq]

open scoped MatrixOrder in
/-- Matrix-square-root factorization of the quadratic form of `(Xᵀ * X) ⊗ₖ (X * Xᵀ)` at `V.vec`:
it equals `‖CFC.sqrt (X * Xᵀ) * V * CFC.sqrt (Xᵀ * X)‖ ^ 2`. -/
theorem vec_dotProduct_kronecker_gram_mulVec_vec_eq_norm_sqrt_sq {m n : Type*}
    [Fintype m] [Fintype n] (X V : Matrix m n ℝ) :
    V.vec ⬝ᵥ (((Xᵀ * X) ⊗ₖ (X * Xᵀ)) *ᵥ V.vec) =
      ‖(let _ := Classical.decEq m; CFC.sqrt (X * Xᵀ)) * V *
        (let _ := Classical.decEq n; CFC.sqrt (Xᵀ * X))‖ ^ 2 := by
  classical
  let S₁ : Matrix m m ℝ := CFC.sqrt (X * Xᵀ)
  let S₂ : Matrix n n ℝ := CFC.sqrt (Xᵀ * X)
  have hS₁_symm : S₁ᵀ = S₁ := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (X * Xᵀ))).isHermitian.eq]
  have hS₂_symm : S₂ᵀ = S₂ := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Xᵀ * X))).isHermitian.eq]
  have hS₁_sq : S₁ * S₁ = X * Xᵀ :=
    CFC.sqrt_mul_sqrt_self (X * Xᵀ) (posSemidef_mul_transpose_self_real X).nonneg
  have hS₂_sq : S₂ * S₂ = Xᵀ * X :=
    CFC.sqrt_mul_sqrt_self (Xᵀ * X) (posSemidef_transpose_mul_self_real X).nonneg
  rw [vec_dotProduct_kronecker_gram_mulVec_vec, frobenius_inner_gram_sandwich_eq_trace,
    ← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]
  change ((X * Xᵀ) * V * (Xᵀ * X) * Vᵀ).trace = ((S₁ * V * S₂)ᵀ * (S₁ * V * S₂)).trace
  have hprod : (S₁ * V * S₂)ᵀ * (S₁ * V * S₂) = (S₂ * Vᵀ * (X * Xᵀ) * V) * S₂ := by
    simp only [transpose_mul, hS₁_symm, hS₂_symm, Matrix.mul_assoc]
    calc
      S₂ * (Vᵀ * (S₁ * (S₁ * (V * S₂))))
        = S₂ * (Vᵀ * ((S₁ * S₁) * (V * S₂))) := by simp only [Matrix.mul_assoc]
      _ = S₂ * (Vᵀ * (X * (Xᵀ * (V * S₂)))) := by
          rw [hS₁_sq]; simp only [Matrix.mul_assoc]
  calc
    ((X * Xᵀ) * V * (Xᵀ * X) * Vᵀ).trace
      = (((X * Xᵀ) * V) * ((Xᵀ * X) * Vᵀ)).trace := by simp only [Matrix.mul_assoc]
    _ = (((Xᵀ * X) * Vᵀ) * ((X * Xᵀ) * V)).trace := trace_mul_comm _ _
    _ = ((S₂ * S₂) * Vᵀ * (X * Xᵀ) * V).trace := by rw [← hS₂_sq]; simp only [Matrix.mul_assoc]
    _ = (S₂ * (S₂ * Vᵀ * (X * Xᵀ) * V)).trace := by simp only [Matrix.mul_assoc]
    _ = ((S₂ * Vᵀ * (X * Xᵀ) * V) * S₂).trace := trace_mul_comm _ _
    _ = ((S₁ * V * S₂)ᵀ * (S₁ * V * S₂)).trace := by rw [hprod]

end KroneckerGram

/-! ### 2. Spectral-Norm Bounds for Kronecker Gram Matrices -/

section SpectralNormBounds

private theorem norm_toLp_vec {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖WithLp.toLp 2 A.vec‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_toLp_vec A)

private theorem vec_vecLinearEquiv_symm {m n : Type*} (w : n × m → ℝ) :
    ((Matrix.vecLinearEquiv ℝ m n).symm w).vec = w := by
  rw [← Matrix.coe_vecLinearEquiv (R := ℝ)]
  exact (Matrix.vecLinearEquiv ℝ m n).apply_symm_apply w

/-- The fourth power of the largest singular value `X.singularValue 0` equals the fourth power of
the spectral norm `Matrix.spectralNorm X`. -/
theorem singularValue_zero_pow_four_eq_spectralNorm_pow_four {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (X : Matrix m n ℝ) :
    (X.singularValue 0) ^ 4 = Matrix.spectralNorm X ^ 4 := by
  rw [Matrix.singularValue_zero_eq_spectralNorm]

/-- Spectral-norm bound for the row-selection Kronecker Gram matrix:
`Matrix.spectralNorm ((Xᵀ * X) ⊗ₖ (C * Cᵀ)) ≤`
`Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2`. -/
theorem spectralNorm_row_kronecker_gram_le {m n c : Type*} [Fintype m] [Fintype n] [Fintype c]
    [DecidableEq m] [DecidableEq n] [DecidableEq c] (X : Matrix m n ℝ) (C : Matrix m c ℝ) :
    Matrix.spectralNorm ((Xᵀ * X) ⊗ₖ (C * Cᵀ)) ≤
      Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 := by
  refine (Matrix.spectralNorm_le_iff (by positivity)).mpr fun v ↦ ?_
  let V : Matrix m n ℝ := (Matrix.vecLinearEquiv ℝ m n).symm v.ofLp
  have hV_vec : V.vec = v.ofLp := vec_vecLinearEquiv_symm v.ofLp
  have hV_norm : ‖V‖ = ‖v‖ := by
    rw [← norm_toLp_vec V, hV_vec]
  have hact : ((Xᵀ * X) ⊗ₖ (C * Cᵀ)).toEuclideanLin v =
      WithLp.toLp 2 (((C * Cᵀ) * V * (Xᵀ * X)).vec) := by
    apply WithLp.ofLp_injective
    change ((Xᵀ * X) ⊗ₖ (C * Cᵀ)) *ᵥ v.ofLp = ((C * Cᵀ) * V * (Xᵀ * X)).vec
    rw [← hV_vec, Matrix.kronecker_mulVec_vec, transpose_mul, transpose_transpose]
  rw [hact, norm_toLp_vec]
  calc
    ‖(C * Cᵀ) * V * (Xᵀ * X)‖
      ≤ ‖(C * Cᵀ) * V‖ * Matrix.spectralNorm (Xᵀ * X) :=
        Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _
    _ ≤ (Matrix.spectralNorm (C * Cᵀ) * ‖V‖) * Matrix.spectralNorm (Xᵀ * X) :=
        mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _)
          (Matrix.spectralNorm_nonneg _)
    _ = Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 * ‖v‖ := by
        rw [Matrix.spectralNorm_mul_transpose_self, Matrix.spectralNorm_transpose_mul_self,
          hV_norm]
        ring

/-- Spectral-norm bound for the column-selection Kronecker Gram matrix:
`Matrix.spectralNorm ((Xᵀ * X) ⊗ₖ (X * Xᵀ)) ≤ Matrix.spectralNorm X ^ 4`. -/
theorem spectralNorm_kronecker_gram_le_spectralNorm_pow_four {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix m n ℝ) :
    Matrix.spectralNorm ((Xᵀ * X) ⊗ₖ (X * Xᵀ)) ≤ Matrix.spectralNorm X ^ 4 := by
  refine (spectralNorm_row_kronecker_gram_le X X).trans_eq ?_
  ring

/-- Spectral-norm bound in terms of the largest singular value:
`Matrix.spectralNorm ((Xᵀ * X) ⊗ₖ (X * Xᵀ)) ≤ (X.singularValue 0) ^ 4`. -/
theorem spectralNorm_kronecker_gram_le_singularValue_zero_pow_four {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] (X : Matrix m n ℝ) :
    Matrix.spectralNorm ((Xᵀ * X) ⊗ₖ (X * Xᵀ)) ≤ (X.singularValue 0) ^ 4 := by
  rw [singularValue_zero_pow_four_eq_spectralNorm_pow_four]
  exact spectralNorm_kronecker_gram_le_spectralNorm_pow_four X

end SpectralNormBounds

/-! ### 3. Operator-Norm Bounds for the Surrogate Linear Operator -/

section SurrogateLinearOpBounds

private theorem frob_inner_smul_left {p q : Type*} [Fintype p] [Fintype q]
    (r : ℝ) (A B : Matrix p q ℝ) : ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left r A B

private theorem frob_inner_smul_right {p q : Type*} [Fintype p] [Fintype q]
    (r : ℝ) (A B : Matrix p q ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frob_inner_smul_left, real_inner_comm]

/-- Polarization bound for a self-adjoint Frobenius matrix operator `P` satisfying
`0 ≤ ⟪P W, W⟫_ℝ ≤ μ * ‖W‖ ^ 2`: for every `U`, `‖μ • U - P U‖ ≤ μ * ‖U‖`. -/
private theorem norm_smul_sub_le_of_quad_bounds {p q : Type*} [Fintype p] [Fintype q]
    (P : Matrix p q ℝ →ₗ[ℝ] Matrix p q ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hsym : ∀ U V : Matrix p q ℝ, ⟪P U, V⟫_ℝ = ⟪U, P V⟫_ℝ)
    (hnonneg : ∀ W : Matrix p q ℝ, 0 ≤ ⟪P W, W⟫_ℝ)
    (hupper : ∀ W : Matrix p q ℝ, ⟪P W, W⟫_ℝ ≤ μ * ‖W‖ ^ 2)
    (U : Matrix p q ℝ) :
    ‖μ • U - P U‖ ≤ μ * ‖U‖ := by
  let R : Matrix p q ℝ →ₗ[ℝ] Matrix p q ℝ := (μ / 2) • LinearMap.id - P
  have hR_apply : ∀ W : Matrix p q ℝ, R W = (μ / 2) • W - P W := fun _ ↦ rfl
  have hR_sym : ∀ A B : Matrix p q ℝ, ⟪R A, B⟫_ℝ = ⟪A, R B⟫_ℝ := fun A B ↦ by
    rw [hR_apply, hR_apply, inner_sub_left, inner_sub_right, frob_inner_smul_left,
      frob_inner_smul_right, hsym A B]
  have hR_quad_upper : ∀ W : Matrix p q ℝ, ⟪R W, W⟫_ℝ ≤ (μ / 2) * ‖W‖ ^ 2 := fun W ↦ by
    rw [hR_apply, inner_sub_left, frob_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [hnonneg W]
  have hR_quad_lower : ∀ W : Matrix p q ℝ, -(μ / 2) * ‖W‖ ^ 2 ≤ ⟪R W, W⟫_ℝ := fun W ↦ by
    rw [hR_apply, inner_sub_left, frob_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [hupper W]
  have hpol : ∀ A B : Matrix p q ℝ, 4 * ⟪R A, B⟫_ℝ ≤ μ * (‖A‖ ^ 2 + ‖B‖ ^ 2) := fun A B ↦ by
    have hdiff : ⟪R (A + B), A + B⟫_ℝ - ⟪R (A - B), A - B⟫_ℝ = 4 * ⟪R A, B⟫_ℝ := by
      rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
        inner_sub_left, inner_sub_right, inner_sub_right, hR_sym B A, real_inner_comm B (R A)]
      ring
    have hparμ :
        (μ / 2) * (‖A + B‖ ^ 2 + ‖A - B‖ ^ 2) = μ * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    linarith [hR_quad_upper (A + B), hR_quad_lower (A - B)]
  have hR_norm : ‖R U‖ ≤ (μ / 2) * ‖U‖ := by
    by_cases hU : U = 0
    · subst hU; simp
    · by_cases hRU : R U = 0
      · rw [hRU, norm_zero]; positivity
      · have hU_pos : 0 < ‖U‖ := norm_pos_iff.mpr hU
        have hRU_pos : 0 < ‖R U‖ := norm_pos_iff.mpr hRU
        let V : Matrix p q ℝ := (‖U‖ / ‖R U‖) • R U
        have hV_norm : ‖V‖ = ‖U‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hU_pos hRU_pos),
            div_mul_cancel₀ _ hRU_pos.ne']
        have hV_inner : ⟪R U, V⟫_ℝ = ‖U‖ * ‖R U‖ := by
          dsimp only [V]
          rw [frob_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hRU_pos.ne']
        have hstep := hpol U V
        rw [hV_inner, hV_norm] at hstep
        nlinarith
  have hdecomp : μ • U - P U = (μ / 2) • U + R U := by
    ext i j
    simp only [hR_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hdecomp]
  calc
    ‖(μ / 2) • U + R U‖ ≤ ‖(μ / 2) • U‖ + ‖R U‖ := norm_add_le _ _
    _ = (μ / 2) * ‖U‖ + ‖R U‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ (μ / 2) * ‖U‖ + (μ / 2) * ‖U‖ := add_le_add_right hR_norm _
    _ = μ * ‖U‖ := by ring

/-- Pointwise Frobenius bound `‖surrogateLinearOp X μ U‖ ≤ μ * ‖U‖` whenever
`Matrix.spectralNorm X ^ 4 ≤ μ`. -/
theorem norm_surrogateLinearOp_apply_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) {μ : ℝ} (hμ : Matrix.spectralNorm X ^ 4 ≤ μ) (U : Matrix m n ℝ) :
    ‖surrogateLinearOp X μ U‖ ≤ μ * ‖U‖ := by
  have hμ_nonneg : 0 ≤ μ := (by positivity : 0 ≤ Matrix.spectralNorm X ^ 4).trans hμ
  let P : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ :=
    { toFun := fun U ↦ X * Xᵀ * U * Xᵀ * X
      map_add' := fun U V ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c U ↦ by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }
  rw [surrogateLinearOp_apply]
  refine norm_smul_sub_le_of_quad_bounds P hμ_nonneg ?_ ?_ ?_ U
  · intro A B
    change ⟪X * Xᵀ * A * Xᵀ * X, B⟫_ℝ = ⟪A, X * Xᵀ * B * Xᵀ * X⟫_ℝ
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      conjTranspose_eq_transpose_of_trivial]
    calc
      ((X * Xᵀ * A * Xᵀ * X)ᵀ * B).trace
        = ((Xᵀ * X) * (Aᵀ * X * Xᵀ * B)).trace := by
            simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = ((Aᵀ * X * Xᵀ * B) * (Xᵀ * X)).trace := trace_mul_comm _ _
      _ = (Aᵀ * (X * Xᵀ * B * Xᵀ * X)).trace := by simp only [Matrix.mul_assoc]
  · intro W
    have hassoc : X * Xᵀ * W * Xᵀ * X = (X * Xᵀ) * W * (Xᵀ * X) := by
      simp only [Matrix.mul_assoc]
    change 0 ≤ ⟪X * Xᵀ * W * Xᵀ * X, W⟫_ℝ
    rw [hassoc, frobenius_inner_gram_sandwich_eq_norm_sq]
    positivity
  · intro W
    have hassoc : X * Xᵀ * W * Xᵀ * X = (X * Xᵀ) * W * (Xᵀ * X) := by
      simp only [Matrix.mul_assoc]
    change ⟪X * Xᵀ * W * Xᵀ * X, W⟫_ℝ ≤ μ * ‖W‖ ^ 2
    rw [hassoc, frobenius_inner_gram_sandwich_eq_norm_sq,
      ← Matrix.frobenius_norm_transpose (Xᵀ * W * Xᵀ)]
    have htr : (Xᵀ * W * Xᵀ)ᵀ = X * (Wᵀ * X) := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [htr]
    have hnorm : ‖X * (Wᵀ * X)‖ ≤ Matrix.spectralNorm X ^ 2 * ‖W‖ := by
      calc
        ‖X * (Wᵀ * X)‖ ≤ Matrix.spectralNorm X * ‖Wᵀ * X‖ :=
          Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _
        _ ≤ Matrix.spectralNorm X * (‖Wᵀ‖ * Matrix.spectralNorm X) :=
          mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _)
            (Matrix.spectralNorm_nonneg _)
        _ = Matrix.spectralNorm X ^ 2 * ‖W‖ := by
          rw [Matrix.frobenius_norm_transpose]; ring
    calc
      ‖X * (Wᵀ * X)‖ ^ 2 ≤ (Matrix.spectralNorm X ^ 2 * ‖W‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = Matrix.spectralNorm X ^ 4 * ‖W‖ ^ 2 := by ring
      _ ≤ μ * ‖W‖ ^ 2 := mul_le_mul_of_nonneg_right hμ (sq_nonneg _)

/-- When `Matrix.spectralNorm X ^ 4 ≤ μ`, the Frobenius operator norm of
`LinearMap.toContinuousLinearMap (surrogateLinearOp X μ)` (`U ↦ μ • U - X * Xᵀ * U * Xᵀ * X`) is
at most `μ`. -/
theorem opNorm_surrogateLinearOp_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) {μ : ℝ} (hμ : Matrix.spectralNorm X ^ 4 ≤ μ) :
    (LinearMap.toContinuousLinearMap (surrogateLinearOp X μ)).opNorm ≤ μ :=
  @ContinuousLinearMap.opNorm_le_bound ℝ ℝ (Matrix m n ℝ) (Matrix m n ℝ) _ _ _ _ _ _ _
    (LinearMap.toContinuousLinearMap (surrogateLinearOp X μ)) μ
    ((by positivity : 0 ≤ Matrix.spectralNorm X ^ 4).trans hμ)
    (norm_surrogateLinearOp_apply_le X hμ)

/-- Difference identity for `rowSurrogateAuxMatrix`:
`rowSurrogateAuxMatrix X C μ_R Z - rowSurrogateAuxMatrix X C μ_R Z' =
  μ_R • (Z - Z') - Cᵀ * C * (Z - Z') * X * Xᵀ`. -/
theorem rowSurrogateAuxMatrix_sub {m n c : Type*} [Fintype m] [Fintype n] [Fintype c]
    (X : Matrix m n ℝ) (C : Matrix m c ℝ) (μ_R : ℝ) (Z Z' : Matrix c m ℝ) :
    rowSurrogateAuxMatrix X C μ_R Z - rowSurrogateAuxMatrix X C μ_R Z' =
      μ_R • (Z - Z') - Cᵀ * C * (Z - Z') * X * Xᵀ := by
  rw [rowSurrogateAuxMatrix_def, rowSurrogateAuxMatrix_def]
  simp only [smul_sub, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- Frobenius Lipschitz bound on `rowSurrogateAuxMatrix` when
`Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 ≤ μ_R`. -/
theorem norm_rowSurrogateAuxMatrix_sub_le {m n c : Type*} [Fintype m] [Fintype n] [Fintype c]
    [DecidableEq n] [DecidableEq c] (X : Matrix m n ℝ) (C : Matrix m c ℝ) {μ_R : ℝ}
    (hμ : Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 ≤ μ_R) (Z Z' : Matrix c m ℝ) :
    ‖rowSurrogateAuxMatrix X C μ_R Z - rowSurrogateAuxMatrix X C μ_R Z'‖ ≤ μ_R * ‖Z - Z'‖ := by
  have hμ_nonneg : 0 ≤ μ_R :=
    (by positivity : 0 ≤ Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2).trans hμ
  let P : Matrix c m ℝ →ₗ[ℝ] Matrix c m ℝ :=
    { toFun := fun U ↦ Cᵀ * C * U * X * Xᵀ
      map_add' := fun U V ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun a U ↦ by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }
  have hquad : ∀ W : Matrix c m ℝ, ⟪Cᵀ * C * W * X * Xᵀ, W⟫_ℝ = ‖C * (W * X)‖ ^ 2 := fun W ↦ by
    rw [real_inner_comm, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
    calc
      (Wᵀ * (Cᵀ * C * W * X * Xᵀ)).trace
        = ((Wᵀ * Cᵀ * C * W * X) * Xᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Xᵀ * (Wᵀ * Cᵀ * C * W * X)).trace := trace_mul_comm _ _
      _ = ((C * (W * X))ᵀ * (C * (W * X))).trace := by
          simp only [transpose_mul, Matrix.mul_assoc]
  rw [rowSurrogateAuxMatrix_sub]
  refine norm_smul_sub_le_of_quad_bounds P hμ_nonneg ?_ ?_ ?_ (Z - Z')
  · intro A B
    change ⟪Cᵀ * C * A * X * Xᵀ, B⟫_ℝ = ⟪A, Cᵀ * C * B * X * Xᵀ⟫_ℝ
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      conjTranspose_eq_transpose_of_trivial]
    calc
      ((Cᵀ * C * A * X * Xᵀ)ᵀ * B).trace
        = ((X * Xᵀ) * (Aᵀ * Cᵀ * C * B)).trace := by
            simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = ((Aᵀ * Cᵀ * C * B) * (X * Xᵀ)).trace := trace_mul_comm _ _
      _ = (Aᵀ * (Cᵀ * C * B * X * Xᵀ)).trace := by simp only [Matrix.mul_assoc]
  · intro W
    change 0 ≤ ⟪Cᵀ * C * W * X * Xᵀ, W⟫_ℝ
    rw [hquad W]; positivity
  · intro W
    have hnorm : ‖C * (W * X)‖ ≤ Matrix.spectralNorm C * Matrix.spectralNorm X * ‖W‖ := by
      calc
        ‖C * (W * X)‖ ≤ Matrix.spectralNorm C * ‖W * X‖ :=
          Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _
        _ ≤ Matrix.spectralNorm C * (‖W‖ * Matrix.spectralNorm X) :=
          mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _)
            (Matrix.spectralNorm_nonneg _)
        _ = Matrix.spectralNorm C * Matrix.spectralNorm X * ‖W‖ := by ring
    change ⟪Cᵀ * C * W * X * Xᵀ, W⟫_ℝ ≤ μ_R * ‖W‖ ^ 2
    rw [hquad W]
    calc
      ‖C * (W * X)‖ ^ 2 ≤ (Matrix.spectralNorm C * Matrix.spectralNorm X * ‖W‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2) * ‖W‖ ^ 2 := by ring
      _ ≤ μ_R * ‖W‖ ^ 2 := mul_le_mul_of_nonneg_right hμ (sq_nonneg _)

/-- Column-stacking vectorization turns `surrogateLinearOp X μ U` into matrix-vector multiplication
by `μ • 1 - (Xᵀ * X) ⊗ₖ (X * Xᵀ)`. -/
theorem vec_surrogateLinearOp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix m n ℝ) (μ : ℝ) (U : Matrix m n ℝ) :
    (surrogateLinearOp X μ U).vec =
      (μ • (1 : Matrix (n × m) (n × m) ℝ) - (Xᵀ * X) ⊗ₖ (X * Xᵀ)) *ᵥ U.vec := by
  rw [surrogateLinearOp_apply, sub_mulVec, smul_mulVec, one_mulVec, Matrix.kronecker_mulVec_vec,
    transpose_mul, transpose_transpose, ← Matrix.vec_smul, ← Matrix.vec_sub]
  simp only [Matrix.mul_assoc]

/-- The Frobenius operator norm of `LinearMap.toContinuousLinearMap (surrogateLinearOp X μ)`
equals the Euclidean spectral norm of its Kronecker matrix representation
`μ • 1 - (Xᵀ * X) ⊗ₖ (X * Xᵀ)`. -/
theorem opNorm_surrogateLinearOp_eq_spectralNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix m n ℝ) (μ : ℝ) :
    (LinearMap.toContinuousLinearMap (surrogateLinearOp X μ)).opNorm =
      Matrix.spectralNorm (μ • (1 : Matrix (n × m) (n × m) ℝ) - (Xᵀ * X) ⊗ₖ (X * Xᵀ)) := by
  refine le_antisymm ?_ ?_
  · refine @ContinuousLinearMap.opNorm_le_bound ℝ ℝ (Matrix m n ℝ) (Matrix m n ℝ)
      _ _ _ _ _ _ _ (LinearMap.toContinuousLinearMap (surrogateLinearOp X μ))
      (Matrix.spectralNorm (μ • (1 : Matrix (n × m) (n × m) ℝ) - (Xᵀ * X) ⊗ₖ (X * Xᵀ)))
      (Matrix.spectralNorm_nonneg _) fun U ↦ ?_
    let v : EuclideanSpace ℝ (n × m) := WithLp.toLp 2 U.vec
    have hv_norm : ‖v‖ = ‖U‖ := norm_toLp_vec U
    have hact :
        (μ • (1 : Matrix (n × m) (n × m) ℝ) - (Xᵀ * X) ⊗ₖ (X * Xᵀ)).toEuclideanLin v =
          WithLp.toLp 2 (surrogateLinearOp X μ U).vec := by
      apply WithLp.ofLp_injective
      exact (vec_surrogateLinearOp X μ U).symm
    change ‖surrogateLinearOp X μ U‖ ≤ _
    rw [← norm_toLp_vec (surrogateLinearOp X μ U), ← hact, ← hv_norm]
    exact Matrix.norm_toEuclideanLin_le_spectralNorm _ v
  · have hnonneg : 0 ≤ (LinearMap.toContinuousLinearMap (surrogateLinearOp X μ)).opNorm :=
      Real.sInf_nonneg fun _ h ↦ h.1
    refine (Matrix.spectralNorm_le_iff hnonneg).mpr fun v ↦ ?_
    let U : Matrix m n ℝ := (Matrix.vecLinearEquiv ℝ m n).symm v.ofLp
    have hU_vec : U.vec = v.ofLp := vec_vecLinearEquiv_symm v.ofLp
    have hU_norm : ‖U‖ = ‖v‖ := by rw [← norm_toLp_vec U, hU_vec]
    have hact :
        (μ • (1 : Matrix (n × m) (n × m) ℝ) - (Xᵀ * X) ⊗ₖ (X * Xᵀ)).toEuclideanLin v =
          WithLp.toLp 2 (surrogateLinearOp X μ U).vec := by
      apply WithLp.ofLp_injective
      change (μ • (1 : Matrix (n × m) (n × m) ℝ) - (Xᵀ * X) ⊗ₖ (X * Xᵀ)) *ᵥ v.ofLp = _
      rw [← hU_vec, vec_surrogateLinearOp]
    rw [hact, norm_toLp_vec, ← hU_norm]
    exact @ContinuousLinearMap.le_opNorm ℝ ℝ (Matrix m n ℝ) (Matrix m n ℝ)
      _ _ _ _ _ _ (RingHom.id ℝ) _ (LinearMap.toContinuousLinearMap (surrogateLinearOp X μ)) U

/-- Spectral-norm bound `Matrix.spectralNorm (μ • 1 - (Xᵀ * X) ⊗ₖ (X * Xᵀ)) ≤ μ` whenever
`Matrix.spectralNorm X ^ 4 ≤ μ`. -/
theorem spectralNorm_mu_sub_kronecker_gram_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix m n ℝ) {μ : ℝ}
    (hμ : Matrix.spectralNorm X ^ 4 ≤ μ) :
    Matrix.spectralNorm (μ • (1 : Matrix (n × m) (n × m) ℝ) - (Xᵀ * X) ⊗ₖ (X * Xᵀ)) ≤ μ := by
  rw [← opNorm_surrogateLinearOp_eq_spectralNorm]
  exact opNorm_surrogateLinearOp_le X hμ

end SurrogateLinearOpBounds

/-! ### 4. Proximal Variational Inequality, Firm Nonexpansiveness, and Surrogate Step Contraction -/

section ProximalAndSurrogateNonexpansive

/-- First-order variational inequality characterizing `linftyProx α x` for `0 ≤ α`:
`0 ≤ α * (‖z‖ - ‖linftyProx α x‖) + ⟪z - linftyProx α x, linftyProx α x - x⟫_2` for all `z`. -/
theorem linftyProx_variational_ineq {m : Type*} [Fintype m] {α : ℝ} (hα : 0 ≤ α)
    (x z : m → ℝ) :
    0 ≤ α * (‖z‖ - ‖linftyProx α x‖) +
      ⟪WithLp.toLp 2 (z - linftyProx α x), WithLp.toLp 2 (linftyProx α x - x)⟫_ℝ := by
  let p : m → ℝ := linftyProx α x
  let u : EuclideanSpace ℝ m := WithLp.toLp 2 (p - x)
  let d : EuclideanSpace ℝ m := WithLp.toLp 2 (z - p)
  let A : ℝ := α * (‖z‖ - ‖p‖) + ⟪d, u⟫_ℝ
  let B : ℝ := (1 / 2 : ℝ) * ‖d‖ ^ 2
  change 0 ≤ A
  have hB_nonneg : 0 ≤ B := by positivity
  have hquad_ineq : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ A + B * t := by
    intro t ht ht1
    let yt : m → ℝ := (1 - t) • p + t • z
    have hmin : linftyProxObjective α x p ≤ linftyProxObjective α x yt :=
      isMinOn_linftyProx hα x (Set.mem_univ yt)
    rw [linftyProxObjective_def, linftyProxObjective_def] at hmin
    have hyt_sub : WithLp.toLp 2 (yt - x) = u + t • d :=
      (WithLp.linearEquiv 2 ℝ (m → ℝ)).injective <| funext fun j ↦ by
        change ((1 - t) * p j + t * z j) - x j = (p j - x j) + t * (z j - p j)
        ring
    have hnorm_yt : ‖yt‖ ≤ (1 - t) * ‖p‖ + t * ‖z‖ := by
      calc
        ‖(1 - t) • p + t • z‖ ≤ ‖(1 - t) • p‖ + ‖t • z‖ := norm_add_le _ _
        _ = (1 - t) * ‖p‖ + t * ‖z‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith), abs_of_pos ht]
    have hpen : α * ‖yt‖ ≤ α * ‖p‖ + t * (α * (‖z‖ - ‖p‖)) := by
      have := mul_le_mul_of_nonneg_left hnorm_yt hα
      linarith
    have hsq : ‖WithLp.toLp 2 (yt - x)‖ ^ 2 =
        ‖u‖ ^ 2 + 2 * t * ⟪d, u⟫_ℝ + t ^ 2 * ‖d‖ ^ 2 := by
      rw [hyt_sub, norm_add_sq_real, real_inner_smul_right, real_inner_comm u d,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow]
      ring
    have hcomb : 0 ≤ t * (A + B * t) := by
      dsimp only [A, B]
      have hmin' : (1 / 2 : ℝ) * ‖u‖ ^ 2 + α * ‖p‖ ≤
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 (yt - x)‖ ^ 2 + α * ‖yt‖ := hmin
      rw [hsq] at hmin'
      linarith
    exact nonneg_of_mul_nonneg_right hcomb ht
  by_contra! hA_neg
  let t : ℝ := min 1 (-A / (2 * B + 1))
  have hdenom_pos : 0 < 2 * B + 1 := by linarith
  have hfrac_pos : 0 < -A / (2 * B + 1) := div_pos (by linarith) hdenom_pos
  have ht_pos : 0 < t := lt_min zero_lt_one hfrac_pos
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_frac : t ≤ -A / (2 * B + 1) := min_le_right _ _
  have hBt : B * t ≤ -A / 2 := by
    have h1 : B * t ≤ B * (-A / (2 * B + 1)) := mul_le_mul_of_nonneg_left ht_le_frac hB_nonneg
    have h2 : B * (-A / (2 * B + 1)) ≤ -A / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ hdenom_pos zero_lt_two]
      nlinarith
    exact h1.trans h2
  linarith [hquad_ineq t ht_pos ht_le_one]

/-- Firm nonexpansiveness of the Euclidean proximal map `linftyProx α` for `0 ≤ α`:
`‖linftyProx α x - linftyProx α x'‖_2 ^ 2 ≤ ⟪linftyProx α x - linftyProx α x', x - x'⟫_2`. -/
theorem firmlyNonexpansive_linftyProx {m : Type*} [Fintype m] {α : ℝ} (hα : 0 ≤ α)
    (x x' : m → ℝ) :
    ‖WithLp.toLp 2 (linftyProx α x - linftyProx α x')‖ ^ 2 ≤
      ⟪WithLp.toLp 2 (linftyProx α x - linftyProx α x'), WithLp.toLp 2 (x - x')⟫_ℝ := by
  let p : m → ℝ := linftyProx α x
  let p' : m → ℝ := linftyProx α x'
  have h1 := linftyProx_variational_ineq hα x p'
  have h2 := linftyProx_variational_ineq hα x' p
  have hneg : WithLp.toLp 2 (p' - p) = -WithLp.toLp 2 (p - p') :=
    (WithLp.linearEquiv 2 ℝ (m → ℝ)).injective <| funext fun j ↦ by
      change p' j - p j = -(p j - p' j); ring
  have hdiff : WithLp.toLp 2 (p' - x') - WithLp.toLp 2 (p - x) =
      WithLp.toLp 2 (x - x') - WithLp.toLp 2 (p - p') :=
    (WithLp.linearEquiv 2 ℝ (m → ℝ)).injective <| funext fun j ↦ by
      change (p' j - x' j) - (p j - x j) = (x j - x' j) - (p j - p' j); ring
  change ‖WithLp.toLp 2 (p - p')‖ ^ 2 ≤ ⟪WithLp.toLp 2 (p - p'), WithLp.toLp 2 (x - x')⟫_ℝ
  have hsum : 0 ≤ ⟪WithLp.toLp 2 (p' - p), WithLp.toLp 2 (p - x)⟫_ℝ +
      ⟪WithLp.toLp 2 (p - p'), WithLp.toLp 2 (p' - x')⟫_ℝ := by linarith
  rw [hneg, inner_neg_left] at hsum
  have hinner :
      ⟪WithLp.toLp 2 (p - p'), WithLp.toLp 2 (p' - x')⟫_ℝ -
        ⟪WithLp.toLp 2 (p - p'), WithLp.toLp 2 (p - x)⟫_ℝ =
      ⟪WithLp.toLp 2 (p - p'), WithLp.toLp 2 (x - x')⟫_ℝ -
        ‖WithLp.toLp 2 (p - p')‖ ^ 2 := by
    rw [← inner_sub_right, hdiff, inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

/-- Euclidean nonexpansiveness of `linftyProx α` for `0 ≤ α`:
`‖linftyProx α x - linftyProx α x'‖_2 ≤ ‖x - x'‖_2`. -/
theorem nonexpansive_linftyProx {m : Type*} [Fintype m] {α : ℝ} (hα : 0 ≤ α) (x x' : m → ℝ) :
    ‖WithLp.toLp 2 (linftyProx α x - linftyProx α x')‖ ≤ ‖WithLp.toLp 2 (x - x')‖ := by
  let u : EuclideanSpace ℝ m := WithLp.toLp 2 (linftyProx α x - linftyProx α x')
  let v : EuclideanSpace ℝ m := WithLp.toLp 2 (x - x')
  have hfirm : ‖u‖ ^ 2 ≤ ⟪u, v⟫_ℝ := firmlyNonexpansive_linftyProx hα x x'
  have hcs : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
  have hu : 0 ≤ ‖u‖ := norm_nonneg u
  have hv : 0 ≤ ‖v‖ := norm_nonneg v
  nlinarith

private theorem sum_row_norm_sq_eq_frobenius_norm_sq {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n m ℝ) :
    (∑ i : n, ‖WithLp.toLp 2 (A i)‖ ^ 2) = ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Frobenius nonexpansiveness of the column-selection surrogate step `surrogateStep X μ lamC`
whenever `0 < μ`, `0 ≤ lamC`, and `Matrix.spectralNorm X ^ 4 ≤ μ`. -/
theorem nonexpansive_surrogateStep {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) {μ lamC : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lamC)
    (hbound : Matrix.spectralNorm X ^ 4 ≤ μ) (Z Z' : Matrix n m ℝ) :
    ‖surrogateStep X μ lamC Z - surrogateStep X μ lamC Z'‖ ≤ ‖Z - Z'‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← sum_row_norm_sq_eq_frobenius_norm_sq]
  have hα : 0 ≤ lamC / (2 * μ) := div_nonneg hlam (by positivity)
  let Δ : Matrix n m ℝ := μ⁻¹ • (surrogateAuxMatrix X μ Z - surrogateAuxMatrix X μ Z')ᵀ
  have hrows :
      (∑ i : n, ‖WithLp.toLp 2 ((surrogateStep X μ lamC Z - surrogateStep X μ lamC Z') i)‖ ^ 2) ≤
        ∑ i : n, ‖WithLp.toLp 2 (Δ i)‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow_sub : (surrogateStep X μ lamC Z - surrogateStep X μ lamC Z') i =
        linftyProx (lamC / (2 * μ)) (μ⁻¹ • (surrogateAuxMatrix X μ Z)ᵀ i) -
          linftyProx (lamC / (2 * μ)) (μ⁻¹ • (surrogateAuxMatrix X μ Z')ᵀ i) := by
      ext j; simp only [Matrix.sub_apply, Pi.sub_apply, surrogateStep_row]
    have hΔ_row : μ⁻¹ • (surrogateAuxMatrix X μ Z)ᵀ i - μ⁻¹ • (surrogateAuxMatrix X μ Z')ᵀ i =
        Δ i := by
      ext j; simp [Δ, mul_sub]
    rw [hrow_sub, ← hΔ_row]
    exact pow_le_pow_left₀ (norm_nonneg _) (nonexpansive_linftyProx hα _ _) 2
  rw [sum_row_norm_sq_eq_frobenius_norm_sq Δ] at hrows
  have hΔ_norm : ‖Δ‖ ≤ ‖Z - Z'‖ := by
    dsimp only [Δ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ), Matrix.frobenius_norm_transpose,
      surrogateAuxMatrix_sub]
    calc
      μ⁻¹ * ‖surrogateLinearOp X μ (Z - Z')ᵀ‖
        ≤ μ⁻¹ * (μ * ‖(Z - Z')ᵀ‖) :=
          mul_le_mul_of_nonneg_left (norm_surrogateLinearOp_apply_le X hbound _)
            (inv_nonneg.mpr hμ.le)
      _ = ‖Z - Z'‖ := by
          rw [Matrix.frobenius_norm_transpose, inv_mul_cancel_left₀ hμ.ne']
  exact hrows.trans (pow_le_pow_left₀ (norm_nonneg _) hΔ_norm 2)

/-- `surrogateStep X μ lamC` is `1`-Lipschitz in the Frobenius metric when `0 < μ`, `0 ≤ lamC`, and
`Matrix.spectralNorm X ^ 4 ≤ μ`. -/
theorem lipschitzWith_one_surrogateStep {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) {μ lamC : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lamC)
    (hbound : Matrix.spectralNorm X ^ 4 ≤ μ) :
    LipschitzWith 1 (surrogateStep X μ lamC) :=
  LipschitzWith.of_dist_le_mul fun Z Z' ↦ by
    simpa [dist_eq_norm] using nonexpansive_surrogateStep X hμ hlam hbound Z Z'

/-- Frobenius nonexpansiveness of the row-selection surrogate step `rowSurrogateStep X C μ_R lamR`
whenever `0 < μ_R`, `0 ≤ lamR`, and `Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 ≤ μ_R`.
-/
theorem nonexpansive_rowSurrogateStep {m n c : Type*} [Fintype m] [Fintype n] [Fintype c]
    [DecidableEq n] [DecidableEq c] (X : Matrix m n ℝ) (C : Matrix m c ℝ) {μ_R lamR : ℝ}
    (hμ : 0 < μ_R) (hlam : 0 ≤ lamR)
    (hbound : Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 ≤ μ_R)
    (Z Z' : Matrix c m ℝ) :
    ‖rowSurrogateStep X C μ_R lamR Z - rowSurrogateStep X C μ_R lamR Z'‖ ≤ ‖Z - Z'‖ := by
  rw [← Matrix.frobenius_norm_transpose
    (rowSurrogateStep X C μ_R lamR Z - rowSurrogateStep X C μ_R lamR Z'), transpose_sub]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← sum_row_norm_sq_eq_frobenius_norm_sq]
  have hα : 0 ≤ lamR / (2 * μ_R) := div_nonneg hlam (by positivity)
  let Δ : Matrix m c ℝ :=
    μ_R⁻¹ • (rowSurrogateAuxMatrix X C μ_R Z - rowSurrogateAuxMatrix X C μ_R Z')ᵀ
  have hrows :
      (∑ j : m,
        ‖WithLp.toLp 2
          (((rowSurrogateStep X C μ_R lamR Z)ᵀ - (rowSurrogateStep X C μ_R lamR Z')ᵀ) j)‖ ^ 2) ≤
        ∑ j : m, ‖WithLp.toLp 2 (Δ j)‖ ^ 2 := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hrow_sub :
        ((rowSurrogateStep X C μ_R lamR Z)ᵀ - (rowSurrogateStep X C μ_R lamR Z')ᵀ) j =
          linftyProx (lamR / (2 * μ_R)) (μ_R⁻¹ • (rowSurrogateAuxMatrix X C μ_R Z)ᵀ j) -
            linftyProx (lamR / (2 * μ_R)) (μ_R⁻¹ • (rowSurrogateAuxMatrix X C μ_R Z')ᵀ j) := by
      rw [rowSurrogateStep_def, rowSurrogateStep_def, transpose_transpose, transpose_transpose]
      rfl
    have hΔ_row :
        μ_R⁻¹ • (rowSurrogateAuxMatrix X C μ_R Z)ᵀ j -
          μ_R⁻¹ • (rowSurrogateAuxMatrix X C μ_R Z')ᵀ j = Δ j := by
      ext i; simp [Δ, mul_sub]
    rw [hrow_sub, ← hΔ_row]
    exact pow_le_pow_left₀ (norm_nonneg _) (nonexpansive_linftyProx hα _ _) 2
  rw [sum_row_norm_sq_eq_frobenius_norm_sq Δ] at hrows
  have hΔ_norm : ‖Δ‖ ≤ ‖Z - Z'‖ := by
    dsimp only [Δ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ), Matrix.frobenius_norm_transpose]
    calc
      μ_R⁻¹ * ‖rowSurrogateAuxMatrix X C μ_R Z - rowSurrogateAuxMatrix X C μ_R Z'‖
        ≤ μ_R⁻¹ * (μ_R * ‖Z - Z'‖) :=
          mul_le_mul_of_nonneg_left (norm_rowSurrogateAuxMatrix_sub_le X C hbound Z Z')
            (inv_nonneg.mpr hμ.le)
      _ = ‖Z - Z'‖ := inv_mul_cancel_left₀ hμ.ne' _
  exact hrows.trans (pow_le_pow_left₀ (norm_nonneg _) hΔ_norm 2)

/-- `rowSurrogateStep X C μ_R lamR` is `1`-Lipschitz in the Frobenius metric when `0 < μ_R`,
`0 ≤ lamR`, and `Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 ≤ μ_R`. -/
theorem lipschitzWith_one_rowSurrogateStep {m n c : Type*} [Fintype m] [Fintype n] [Fintype c]
    [DecidableEq n] [DecidableEq c] (X : Matrix m n ℝ) (C : Matrix m c ℝ) {μ_R lamR : ℝ}
    (hμ : 0 < μ_R) (hlam : 0 ≤ lamR)
    (hbound : Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 ≤ μ_R) :
    LipschitzWith 1 (rowSurrogateStep X C μ_R lamR) :=
  LipschitzWith.of_dist_le_mul fun Z Z' ↦ by
    simpa [dist_eq_norm] using nonexpansive_rowSurrogateStep X C hμ hlam hbound Z Z'

end ProximalAndSurrogateNonexpansive

/-! ### 5. Fixed-Point Convergence for Nonexpansive Asymptotically Regular Matrix Maps -/

section FixedPointConvergence

/-- `surrogateStep X μ lamC` satisfies `IsNonexpansiveOn Set.univ` whenever `0 < μ`, `0 ≤ lamC`,
and `Matrix.spectralNorm X ^ 4 ≤ μ`. -/
theorem isNonexpansiveOn_surrogateStep {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) {μ lamC : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lamC)
    (hbound : Matrix.spectralNorm X ^ 4 ≤ μ) :
    IsNonexpansiveOn Set.univ (surrogateStep X μ lamC) :=
  fun Z _ Z' _ ↦ nonexpansive_surrogateStep X hμ hlam hbound Z Z'

/-- `rowSurrogateStep X C μ_R lamR` satisfies `IsNonexpansiveOn Set.univ` whenever `0 < μ_R`,
`0 ≤ lamR`, and `Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 ≤ μ_R`. -/
theorem isNonexpansiveOn_rowSurrogateStep {m n c : Type*} [Fintype m] [Fintype n] [Fintype c]
    [DecidableEq n] [DecidableEq c] (X : Matrix m n ℝ) (C : Matrix m c ℝ) {μ_R lamR : ℝ}
    (hμ : 0 < μ_R) (hlam : 0 ≤ lamR)
    (hbound : Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 ≤ μ_R) :
    IsNonexpansiveOn Set.univ (rowSurrogateStep X C μ_R lamR) :=
  fun Z _ Z' _ ↦ nonexpansive_rowSurrogateStep X C hμ hlam hbound Z Z'

variable {n m : Type*} [Fintype n] [Fintype m]

private theorem exists_subseq_tendsto_fixedPoint_of_isBounded
    {T : Matrix n m ℝ → Matrix n m ℝ} (hT : IsNonexpansiveOn Set.univ T)
    (hreg : IsAsymptoticallyRegularOn Set.univ T) {W₀ : Matrix n m ℝ}
    (hbdd : Bornology.IsBounded (Set.range fun k : ℕ ↦ T^[k] W₀)) :
    ∃ W_star ∈ Function.fixedPoints T, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (fun j : ℕ ↦ T^[φ j] W₀) Filter.atTop (nhds W_star) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Matrix n m ℝ) |>.mp hbdd
  obtain ⟨W_star, _, φ, hφ_mono, hφ_conv⟩ :=
    (isCompact_closedBall (0 : Matrix n m ℝ) R).tendsto_subseq fun k ↦ hR ⟨k, rfl⟩
  have hstep_zero :
      Filter.Tendsto (fun j : ℕ ↦ ‖T (T^[φ j] W₀) - T^[φ j] W₀‖) Filter.atTop (nhds 0) := by
    have hcomp := (hreg W₀ (Set.mem_univ W₀)).comp hφ_mono.tendsto_atTop
    refine hcomp.congr fun j ↦ ?_
    rw [Function.comp_apply, Function.iterate_succ_apply']
  have hcont : Continuous T := continuousOn_univ.mp hT.continuousOn
  have hstep_lim :
      Filter.Tendsto (fun j : ℕ ↦ ‖T (T^[φ j] W₀) - T^[φ j] W₀‖)
        Filter.atTop (nhds ‖T W_star - W_star‖) :=
    (((hcont.tendsto W_star).comp hφ_conv).sub hφ_conv).norm
  have hnorm_eq : ‖T W_star - W_star‖ = 0 := tendsto_nhds_unique hstep_lim hstep_zero
  have hfix : W_star ∈ Function.fixedPoints T := sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq)
  exact ⟨W_star, hfix, φ, hφ_mono, hφ_conv⟩

/-- If `T : Matrix n m ℝ → Matrix n m ℝ` is Frobenius-nonexpansive (`IsNonexpansiveOn Set.univ`),
asymptotically regular (`IsAsymptoticallyRegularOn Set.univ`), and has at least one fixed point,
then for every initial matrix `W₀` the iterate sequence `T^[k] W₀` converges as `k → ∞` to a fixed
point of `T`. -/
theorem tendsto_iterate_of_nonexpansive_of_asymptoticallyRegular
    {T : Matrix n m ℝ → Matrix n m ℝ} (hT : IsNonexpansiveOn Set.univ T)
    (hreg : IsAsymptoticallyRegularOn Set.univ T) (hfix : (Function.fixedPoints T).Nonempty)
    (W₀ : Matrix n m ℝ) :
    ∃ W_star ∈ Function.fixedPoints T,
      Filter.Tendsto (fun k : ℕ ↦ T^[k] W₀) Filter.atTop (nhds W_star) := by
  let toEuc : Matrix n m ℝ → EuclideanSpace ℝ (m × n) := fun A ↦ WithLp.toLp 2 A.vec
  let ofEuc : EuclideanSpace ℝ (m × n) → Matrix n m ℝ :=
    fun v ↦ (Matrix.vecLinearEquiv ℝ n m).symm v.ofLp
  have hleft : ∀ A : Matrix n m ℝ, ofEuc (toEuc A) = A := fun A ↦ by
    change (Matrix.vecLinearEquiv ℝ n m).symm A.vec = A
    rw [← Matrix.coe_vecLinearEquiv (R := ℝ)]
    exact (Matrix.vecLinearEquiv ℝ n m).symm_apply_apply A
  have hright : ∀ v : EuclideanSpace ℝ (m × n), toEuc (ofEuc v) = v := fun v ↦
    WithLp.ofLp_injective (p := 2) (vec_vecLinearEquiv_symm v.ofLp)
  have htoEuc_sub : ∀ A B : Matrix n m ℝ, toEuc A - toEuc B = toEuc (A - B) := fun A B ↦
    WithLp.ofLp_injective (p := 2) (Matrix.vec_sub A B).symm
  have hnorm_toEuc : ∀ A B : Matrix n m ℝ, ‖toEuc A - toEuc B‖ = ‖A - B‖ := fun A B ↦ by
    rw [htoEuc_sub]; exact norm_toLp_vec (A - B)
  let T' : EuclideanSpace ℝ (m × n) → EuclideanSpace ℝ (m × n) := fun v ↦ toEuc (T (ofEuc v))
  have hiter : ∀ k : ℕ, (T')^[k] (toEuc W₀) = toEuc (T^[k] W₀) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      change toEuc (T (ofEuc (toEuc (T^[k] W₀)))) = _
      rw [hleft]
  have hT'_lip : LipschitzWith 1 T' :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      dsimp only [T']
      rw [hnorm_toEuc]
      exact (hT (Set.mem_univ _) (Set.mem_univ _)).trans_eq
        (by rw [← hnorm_toEuc, hright, hright])
  have hT'_areg : IsAsymptoticallyRegularOn Set.univ T' := fun v _ ↦ by
    have hiter_v : ∀ k : ℕ, (T')^[k] v = toEuc (T^[k] (ofEuc v)) := fun k ↦ by
      induction k with
      | zero => exact (hright v).symm
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        change toEuc (T (ofEuc (toEuc (T^[k] (ofEuc v))))) = _
        rw [hleft]
    have hnorm_eq :
        (fun k ↦ ‖(T')^[k + 1] v - (T')^[k] v‖) =
          fun k ↦ ‖T^[k + 1] (ofEuc v) - T^[k] (ofEuc v)‖ := by
      ext k; rw [hiter_v (k + 1), hiter_v k, hnorm_toEuc]
    rw [hnorm_eq]
    exact hreg (ofEuc v) (Set.mem_univ _)
  have hT'_fix : (Function.fixedPoints T').Nonempty := by
    obtain ⟨p, hp⟩ := hfix
    refine ⟨toEuc p, ?_⟩
    change toEuc (T (ofEuc (toEuc p))) = toEuc p
    rw [hleft, hp.eq]
  obtain ⟨v_star, ⟨hv_fix, hv_weak⟩, -⟩ :=
    PaperLib.StronglyNonexpansive.opial_tendsto_toWeakSpace_univ
      hT'_lip hT'_areg hT'_fix (toEuc W₀)
  have hv_norm : Filter.Tendsto (fun k ↦ (T')^[k] (toEuc W₀)) Filter.atTop (nhds v_star) :=
    PaperLib.StronglyNonexpansive.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hv_weak
  have hcont_ofEuc : Continuous ofEuc :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
        ← hnorm_toEuc (ofEuc u) (ofEuc v), hright, hright]).continuous
  have hfix_ofEuc : ofEuc v_star ∈ Function.fixedPoints T := by
    have h1 : toEuc (T (ofEuc v_star)) = toEuc (ofEuc v_star) := by
      simpa [T', hright v_star] using hv_fix.eq
    have h2 := congrArg ofEuc h1
    rwa [hleft, hleft] at h2
  refine ⟨ofEuc v_star, hfix_ofEuc, ?_⟩
  have hlim := (hcont_ofEuc.tendsto v_star).comp hv_norm
  refine hlim.congr fun k ↦ ?_
  dsimp only [Function.comp_def]
  rw [hiter, hleft]

/-- For a Frobenius-nonexpansive (`IsNonexpansiveOn Set.univ`) and asymptotically regular
(`IsAsymptoticallyRegularOn Set.univ`) map `T : Matrix n m ℝ → Matrix n m ℝ`, `T` possesses a fixed
point if and only if at least one orbit `{T^[k] W₀}` is bounded. -/
theorem fixedPoints_nonempty_iff_exists_isBounded_orbit
    {T : Matrix n m ℝ → Matrix n m ℝ} (hT : IsNonexpansiveOn Set.univ T)
    (hreg : IsAsymptoticallyRegularOn Set.univ T) :
    (Function.fixedPoints T).Nonempty ↔
      ∃ W₀ : Matrix n m ℝ, Bornology.IsBounded (Set.range fun k : ℕ ↦ T^[k] W₀) := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, ?_⟩, fun ⟨W₀, hbdd⟩ ↦ ?_⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨‖p‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [(hp.iterate k).eq]
  · obtain ⟨W_star, hW_fix, -⟩ := exists_subseq_tendsto_fixedPoint_of_isBounded hT hreg hbdd
    exact ⟨W_star, hW_fix⟩

end FixedPointConvergence

end Papers.arxiv_2505_16032
