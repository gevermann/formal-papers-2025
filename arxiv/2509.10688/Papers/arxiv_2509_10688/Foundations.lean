module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Shan Chen, Hongguo Xu, "Combined
   perturbation bounds for eigenstructure of Hermitian matrices and singular structure of
   general matrices", arXiv:2509.10688v1, https://arxiv.org/abs/2509.10688v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Overlap
public import TauCeti.Analysis.InnerProductSpace.Projection.FrobeniusSine
public import TauCeti.Analysis.Matrix.HoffmanWielandt
public import TauCeti.Analysis.Matrix.SingularValues

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Foundations for Combined Eigenstructure and Singular-Structure Perturbation Bounds

This module develops the foundational matrix norms, ordered eigenvalue and singular-value diagonal
matrices, and canonical angle Frobenius sine identities under standard Lean axioms for the
combined perturbation bounds of Xiao Shan Chen and Hongguo Xu (`arXiv:2509.10688`). Block
decompositions and matrix differential/integral calculus live in `BlockCalculus`.

## Main declarations

- `Papers.«arxiv-2509.10688».frobNorm`, `Papers.«arxiv-2509.10688».opNorm`: Frobenius norm
  `‖A‖_F` and Euclidean spectral norm `‖A‖_2` on complex rectangular matrices, with isometric
  invariance, reindexing invariance, trace/sum-of-squares identities, and mixed operator–Frobenius
  submultiplicativity (`frobNorm_mul_le_opNorm_mul_frobNorm`,
  `frobNorm_mul_le_frobNorm_mul_opNorm`).
- `Papers.«arxiv-2509.10688».eigDownVec`, `Papers.«arxiv-2509.10688».eigDown`,
  `Papers.«arxiv-2509.10688».singDownVec`, `Papers.«arxiv-2509.10688».singDown`,
  `Papers.«arxiv-2509.10688».tallDiagPad`: nonincreasingly ordered eigenvalue and singular-value
  diagonal matrices $\mathrm{Eig}^{\downarrow}(A)$ and $\mathrm{Sing}^{\downarrow}(B)$, unitary
  and tall zero-padded SVD invariance, Hoffman–Wielandt inequalities (`frobNorm_eigDown_sub_le`,
  `frobNorm_singDown_sub_le`), and Weyl/Mirsky spectral-norm perturbation bounds.
- `Papers.«arxiv-2509.10688».sinThetaMat`, `Papers.«arxiv-2509.10688».sinThetaFrob`,
  `Papers.«arxiv-2509.10688».sinThetaOp`, `Papers.«arxiv-2509.10688».colSpan`: canonical-angle
  sine matrix $\sin\Theta(U_1, U_2)$ via the Hermitian continuous functional calculus, bridge to
  `Submodule.sinThetaFrobenius`, complementary orthonormal-block identity, and unconditional frame
  distance bound `sinThetaFrob U₁ U₂ ≤ frobNorm (U₂ - U₁)`.

## Source correspondence

- `combinedbounds-arXiv.tex`, Section 1 (Eq. (1.1),
  canonical angle definition), Section 2 (Eq. (2.17), Remark 2.2, Eq. (2.19)), and
  Section 3 (Lemma 3.1, Eq. (3.1), Eq. (3.2)).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2509_10688

/-! ### 1. Matrix Frobenius and Spectral Norms -/

/-- The Frobenius norm `‖A‖_F` of a complex `m × n` matrix `A`, defined via
`Matrix.frobeniusNormedAddCommGroup`. -/
def frobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  @Norm.norm (Matrix m n ℂ) Matrix.frobeniusNormedAddCommGroup.toNorm A

/-- Definitional expansion of `frobNorm`. -/
theorem frobNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm A = @Norm.norm (Matrix m n ℂ) Matrix.frobeniusNormedAddCommGroup.toNorm A := rfl

section FrobNormAPI

open scoped Matrix.Norms.Frobenius

private theorem frobNorm_eq_scoped {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm A = ‖A‖ := rfl

/-- The Frobenius norm is nonnegative. -/
theorem frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobNorm A := by
  rw [frobNorm_eq_scoped]; exact norm_nonneg A

/-- The Frobenius norm of the zero matrix is zero. -/
@[simp, grind =]
theorem frobNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobNorm (0 : Matrix m n ℂ) = 0 := by rw [frobNorm_eq_scoped, norm_zero]

/-- The Frobenius norm vanishes if and only if the matrix is zero. -/
@[simp, grind =]
theorem frobNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm A = 0 ↔ A = 0 := by rw [frobNorm_eq_scoped, norm_eq_zero]

/-- Negation preserves the Frobenius norm. -/
@[simp, grind =]
theorem frobNorm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm (-A) = frobNorm A := by rw [frobNorm_eq_scoped, frobNorm_eq_scoped, norm_neg]

/-- Symmetry of Frobenius distance: `‖A - B‖_F = ‖B - A‖_F`. -/
theorem frobNorm_sub_comm {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNorm (A - B) = frobNorm (B - A) := by
  rw [frobNorm_eq_scoped, frobNorm_eq_scoped, norm_sub_rev]

/-- Triangle inequality for the Frobenius norm. -/
theorem frobNorm_triangle {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  rw [frobNorm_eq_scoped, frobNorm_eq_scoped, frobNorm_eq_scoped]; exact norm_add_le A B

/-- Subtraction triangle inequality for the Frobenius norm. -/
theorem frobNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  simpa only [sub_eq_add_neg, frobNorm_neg] using frobNorm_triangle A (-B)

/-- Scalar homogeneity of the Frobenius norm. -/
@[simp, grind =]
theorem frobNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (A : Matrix m n ℂ) :
    frobNorm (c • A) = ‖c‖ * frobNorm A := by
  rw [frobNorm_eq_scoped, frobNorm_eq_scoped, norm_smul]

/-- Real scalar homogeneity of the Frobenius norm. -/
@[simp, grind =]
theorem frobNorm_real_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℂ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  rw [frobNorm_eq_scoped, frobNorm_eq_scoped, norm_smul, Real.norm_eq_abs]

/-- The squared Frobenius norm equals the sum of squared moduli of all entries. -/
theorem frobNorm_sq_eq_sum_norm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm A ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [frobNorm_eq_scoped, Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Complex.normSq_eq_norm_sq]

/-- The squared Frobenius norm equals the real part of `(Aᴴ * A).trace`. -/
theorem frobNorm_sq_eq_re_trace {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm A ^ 2 = Complex.re (Aᴴ * A).trace := by
  rw [frobNorm_eq_scoped, ← RCLike.re_eq_complex_re,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- Complex cast of the squared Frobenius norm equals `(Aᴴ * A).trace`. -/
theorem ofReal_frobNorm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    ((frobNorm A ^ 2 : ℝ) : ℂ) = (Aᴴ * A).trace := by
  rw [frobNorm_eq_scoped, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  push_cast; rfl

/-- Conjugate transposition preserves the Frobenius norm. -/
@[simp, grind =]
theorem frobNorm_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm Aᴴ = frobNorm A := by
  rw [frobNorm_eq_scoped, frobNorm_eq_scoped, Matrix.frobenius_norm_conjTranspose]

/-- Reindexing rows and columns along equivalences preserves the Frobenius norm. -/
theorem frobNorm_reindex {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (em : m ≃ m') (en : n ≃ n') (A : Matrix m n ℂ) :
    frobNorm (Matrix.reindex em en A) = frobNorm A := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_sq_eq_sum_norm_sq, frobNorm_sq_eq_sum_norm_sq]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  refine (Equiv.sum_comp em.symm fun i ↦ ∑ j : n', ‖A i (en.symm j)‖ ^ 2).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp en.symm fun j ↦ ‖A i j‖ ^ 2

/-- Submatrix reindexing along equivalences preserves the Frobenius norm. -/
@[simp, grind =]
theorem frobNorm_submatrix_equiv {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] (em : m' ≃ m) (en : n' ≃ n) (A : Matrix m n ℂ) :
    frobNorm (A.submatrix em en) = frobNorm A := by
  simpa only [Matrix.reindex_apply, Equiv.symm_symm] using frobNorm_reindex em.symm en.symm A

/-- Left multiplication by any matrix with orthonormal columns (`Uᴴ * U = 1`, including rectangular
isometries) preserves the Frobenius norm. -/
theorem frobNorm_unitary_mul {p m n : Type*} [Fintype p] [Fintype m] [DecidableEq m] [Fintype n]
    {U : Matrix p m ℂ} (hU : Uᴴ * U = 1) (A : Matrix m n ℂ) :
    frobNorm (U * A) = frobNorm A := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_sq_eq_re_trace, frobNorm_sq_eq_re_trace, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hU, Matrix.one_mul]

/-- Right multiplication by any matrix with orthonormal rows (`V * Vᴴ = 1`, including rectangular
co-isometries and `Vᴴ` for orthonormal-column `V`) preserves the Frobenius norm. -/
theorem frobNorm_mul_unitary_right {m n q : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype q] {V : Matrix n q ℂ} (hV : V * Vᴴ = 1) (A : Matrix m n ℂ) :
    frobNorm (A * V) = frobNorm A := by
  rw [← frobNorm_conjTranspose (A * V), Matrix.conjTranspose_mul,
    frobNorm_unitary_mul (by rw [Matrix.conjTranspose_conjTranspose, hV]), frobNorm_conjTranspose]

/-- Left multiplication by a unitary matrix preserves the Frobenius norm. -/
theorem frobNorm_mem_unitaryGroup_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) :
    frobNorm (U * A) = frobNorm A :=
  frobNorm_unitary_mul (by simpa only [Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff'.mp hU) A

/-- Right multiplication by a unitary matrix preserves the Frobenius norm. -/
theorem frobNorm_mul_mem_unitaryGroup {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {V : Matrix n n ℂ} (hV : V ∈ Matrix.unitaryGroup n ℂ) (A : Matrix m n ℂ) :
    frobNorm (A * V) = frobNorm A :=
  frobNorm_mul_unitary_right (by simpa only [Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff.mp hV) A

/-- Squared Frobenius norm of the identity matrix equals `Fintype.card n`. -/
@[simp, grind =]
theorem frobNorm_one_sq {n : Type*} [Fintype n] [DecidableEq n] :
    frobNorm (1 : Matrix n n ℂ) ^ 2 = (Fintype.card n : ℝ) := by
  rw [frobNorm_sq_eq_re_trace, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one]; simp

/-- Squared Frobenius norm of a diagonal matrix with real entries coerced to `ℂ`. -/
theorem frobNorm_diagonal_ofReal_sq {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    frobNorm (Matrix.diagonal fun i ↦ (d i : ℂ)) ^ 2 = ∑ i, d i ^ 2 := by
  rw [frobNorm_sq_eq_sum_norm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Complex.norm_real, sq_abs]
  · intro j _ hji; rw [Matrix.diagonal_apply_ne _ (Ne.symm hji), norm_zero, sq, mul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

end FrobNormAPI

/-- The Euclidean spectral (operator) norm `‖A‖_2` of a complex `m × n` matrix `A`, matching
`Matrix.Norms.L2Operator`. -/
def opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖

/-- Definitional expansion of `opNorm`. -/
theorem opNorm_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) :
    opNorm A = ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖ := rfl

section OpNormAPI

open scoped Matrix.Norms.L2Operator

private theorem opNorm_eq_scoped {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : opNorm A = ‖A‖ := rfl

/-- The spectral norm is nonnegative. -/
theorem opNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) :
    0 ≤ opNorm A := by rw [opNorm_eq_scoped]; exact norm_nonneg A

/-- The spectral norm of the zero matrix is zero. -/
@[simp, grind =]
theorem opNorm_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    opNorm (0 : Matrix m n ℂ) = 0 := by rw [opNorm_eq_scoped, norm_zero]

/-- Negation preserves the spectral norm. -/
@[simp, grind =]
theorem opNorm_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) :
    opNorm (-A) = opNorm A := by rw [opNorm_eq_scoped, opNorm_eq_scoped, norm_neg]

/-- Symmetry of spectral distance: `‖A - B‖_2 = ‖B - A‖_2`. -/
theorem opNorm_sub_comm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) : opNorm (A - B) = opNorm (B - A) := by
  rw [opNorm_eq_scoped, opNorm_eq_scoped, norm_sub_rev]

/-- Triangle inequality for the spectral norm. -/
theorem opNorm_triangle {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) : opNorm (A + B) ≤ opNorm A + opNorm B := by
  rw [opNorm_eq_scoped, opNorm_eq_scoped, opNorm_eq_scoped]; exact norm_add_le A B

/-- Scalar homogeneity of the spectral norm. -/
@[simp, grind =]
theorem opNorm_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (c : ℂ) (A : Matrix m n ℂ) : opNorm (c • A) = ‖c‖ * opNorm A := by
  rw [opNorm_eq_scoped, opNorm_eq_scoped, norm_smul]

/-- Real scalar homogeneity of the spectral norm. -/
@[simp, grind =]
theorem opNorm_real_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (c : ℝ) (A : Matrix m n ℂ) : opNorm (c • A) = |c| * opNorm A := by
  rw [opNorm_eq_scoped, opNorm_eq_scoped,
    RCLike.real_smul_eq_coe_smul (K := ℂ) c A, norm_smul, RCLike.norm_ofReal]

/-- Submultiplicativity of the spectral norm. -/
theorem opNorm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    opNorm (A * B) ≤ opNorm A * opNorm B := by
  rw [opNorm_eq_scoped, opNorm_eq_scoped, opNorm_eq_scoped]; exact Matrix.l2_opNorm_mul A B

/-- Conjugate transposition preserves the spectral norm. -/
@[simp, grind =]
theorem opNorm_conjTranspose {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : opNorm Aᴴ = opNorm A := by
  rw [opNorm_eq_scoped, opNorm_eq_scoped]; exact Matrix.l2_opNorm_conjTranspose A

/-- The spectral norm equals the largest singular value `σ₀(A)`. -/
theorem opNorm_eq_singularValues_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : opNorm A = A.toEuclideanLin.singularValues 0 :=
  LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero A.toEuclideanLin

/-- Reindexing rows and columns along equivalences preserves singular values. -/
theorem singularValues_toEuclideanLin_reindex {m n m' n' : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (em : m ≃ m') (en : n ≃ n') (A : Matrix m n ℂ) :
    (Matrix.reindex em en A).toEuclideanLin.singularValues =
      A.toEuclideanLin.singularValues := by
  let Um : EuclideanSpace ℂ m ≃ₗᵢ[ℂ] EuclideanSpace ℂ m' :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ _ em
  let Un : EuclideanSpace ℂ n' ≃ₗᵢ[ℂ] EuclideanSpace ℂ n :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ _ en.symm
  have hcomp : (Matrix.reindex em en A).toEuclideanLin =
      (Um : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m') ∘ₗ
        A.toEuclideanLin ∘ₗ (Un : EuclideanSpace ℂ n' →ₗ[ℂ] EuclideanSpace ℂ n) := by
    ext x i'
    change ∑ j' : n', A (em.symm i') (en.symm j') * x.ofLp j' =
      ∑ j : n, A (em.symm i') j * x.ofLp (en j)
    have hsum := Equiv.sum_comp en.symm fun j ↦ A (em.symm i') j * x.ofLp (en j)
    simpa only [Equiv.apply_symm_apply] using hsum
  rw [hcomp, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

/-- Reindexing rows and columns along equivalences preserves the spectral norm. -/
theorem opNorm_reindex {m n m' n' : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [Fintype n'] [DecidableEq n'] (em : m ≃ m') (en : n ≃ n') (A : Matrix m n ℂ) :
    opNorm (Matrix.reindex em en A) = opNorm A := by
  rw [opNorm_eq_singularValues_zero, opNorm_eq_singularValues_zero,
    singularValues_toEuclideanLin_reindex]

/-- Submatrix reindexing along equivalences preserves the spectral norm. -/
@[simp, grind =]
theorem opNorm_submatrix_equiv {m n m' n' : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [Fintype n'] [DecidableEq n'] (em : m' ≃ m) (en : n' ≃ n) (A : Matrix m n ℂ) :
    opNorm (A.submatrix em en) = opNorm A := by
  simpa only [Matrix.reindex_apply, Equiv.symm_symm] using opNorm_reindex em.symm en.symm A

/-- Mixed operator–Frobenius submultiplicativity on the left:
`‖A * B‖_F ≤ ‖A‖_2 * ‖B‖_F`. -/
theorem frobNorm_mul_le_opNorm_mul_frobNorm {l m n : Type*} [Fintype l] [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    frobNorm (A * B) ≤ opNorm A * frobNorm B := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (opNorm_nonneg A) (frobNorm_nonneg B))).mp ?_
  rw [frobNorm_sq_eq_sum_norm_sq, Finset.sum_comm, mul_pow, frobNorm_sq_eq_sum_norm_sq,
    Finset.sum_comm (s := (Finset.univ : Finset m)) (t := (Finset.univ : Finset n)), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let v : EuclideanSpace ℂ m := WithLp.toLp 2 fun k ↦ B k j
  have hv : ‖v‖ ^ 2 = ∑ k : m, ‖B k j‖ ^ 2 := EuclideanSpace.norm_sq_eq v
  have hAv : ‖(EuclideanSpace.equiv l ℂ).symm (A *ᵥ v.ofLp)‖ ^ 2 = ∑ i : l, ‖(A * B) i j‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq ((EuclideanSpace.equiv l ℂ).symm (A *ᵥ v.ofLp))
  rw [← hv, ← hAv, ← mul_pow]
  have hle : ‖(EuclideanSpace.equiv l ℂ).symm (A *ᵥ v.ofLp)‖ ≤ opNorm A * ‖v‖ := by
    rw [opNorm_eq_scoped]; exact A.l2_opNorm_mulVec v
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Mixed Frobenius–operator submultiplicativity on the right:
`‖A * B‖_F ≤ ‖A‖_F * ‖B‖_2`. -/
theorem frobNorm_mul_le_frobNorm_mul_opNorm {l m n : Type*} [Fintype l] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    frobNorm (A * B) ≤ frobNorm A * opNorm B := by
  classical
  calc
    frobNorm (A * B) = frobNorm (A * B)ᴴ := (frobNorm_conjTranspose _).symm
    _ = frobNorm (Bᴴ * Aᴴ) := by rw [Matrix.conjTranspose_mul]
    _ ≤ opNorm Bᴴ * frobNorm Aᴴ := frobNorm_mul_le_opNorm_mul_frobNorm Bᴴ Aᴴ
    _ = frobNorm A * opNorm B := by rw [opNorm_conjTranspose, frobNorm_conjTranspose, mul_comm]

/-- The spectral norm never exceeds the Frobenius norm: `‖A‖_2 ≤ ‖A‖_F`. -/
theorem opNorm_le_frobNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : opNorm A ≤ frobNorm A := by
  rw [opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobNorm_nonneg A) (norm_nonneg x))).mp ?_
  rw [mul_pow, frobNorm_sq_eq_sum_norm_sq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    ‖(A.toEuclideanLin x).ofLp i‖ ^ 2 = ‖∑ j : n, A i j * x.ofLp j‖ ^ 2 := rfl
    _ ≤ (∑ j : n, ‖A i j * x.ofLp j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ j : n, ‖A i j‖ * ‖x.ofLp j‖) ^ 2 := by simp_rw [norm_mul]
    _ ≤ (∑ j : n, ‖A i j‖ ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x.ofLp j‖)

end OpNormAPI

/-! ### 2. Ordered Eigenvalue and Singular-Value Diagonal Matrices & Perturbation Bounds -/

/-- Nonincreasingly ordered real eigenvalues of a Hermitian matrix `A : Matrix n n ℂ`, defaulting
to `0` outside the Hermitian locus. -/
def eigDownVec {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Fin (Fintype.card n) → ℝ :=
  if hA : A.IsHermitian then hA.eigenvalues₀ else 0

/-- Definitional expansion of `eigDownVec`. -/
theorem eigDownVec_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    eigDownVec A = if hA : A.IsHermitian then hA.eigenvalues₀ else 0 := rfl

/-- Diagonal matrix $\mathrm{Eig}^{\downarrow}(A)$ of nonincreasingly ordered eigenvalues of `A`. -/
def eigDown {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ :=
  Matrix.diagonal fun i ↦ (eigDownVec A i : ℂ)

/-- Definitional expansion of `eigDown`. -/
theorem eigDown_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    eigDown A = Matrix.diagonal fun i ↦ (eigDownVec A i : ℂ) := rfl

/-- For Hermitian `A`, `eigDownVec A` agrees with `hA.eigenvalues₀`. -/
@[simp, grind =]
theorem eigDownVec_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    eigDownVec A = hA.eigenvalues₀ := dite_eq_left hA

/-- `eigDownVec A` is nonincreasing (`Antitone`). -/
theorem eigDownVec_antitone {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Antitone (eigDownVec A) := by
  rw [eigDownVec_def]; split_ifs with hA
  · exact hA.eigenvalues₀_antitone
  · exact antitone_const

/-- Diagonal entry of `eigDown A`. -/
@[simp, grind =]
theorem eigDown_apply_same {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (i : Fin (Fintype.card n)) :
    eigDown A i i = (eigDownVec A i : ℂ) := Matrix.diagonal_apply_eq _ i

/-- Two Hermitian matrices of equal characteristic polynomial have identical `eigDownVec` up to
cardinality congruence. -/
theorem eigDownVec_eq_of_charpoly_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hcard : Fintype.card m = Fintype.card n)
    (hcp : A.charpoly = B.charpoly) (i : Fin (Fintype.card n)) :
    eigDownVec A (Fin.cast hcard.symm i) = eigDownVec B i := by
  rw [eigDownVec_of_isHermitian hA, eigDownVec_of_isHermitian hB]
  have hlist : List.ofFn hA.eigenvalues₀ = List.ofFn hB.eigenvalues₀ := by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hcp]
  have hget := congrArg (fun l : List ℝ ↦ l[i.1]?) hlist
  simp only [List.getElem?_ofFn] at hget
  rw [dite_eq_left (hcard.symm ▸ i.2), dite_eq_left i.2] at hget
  exact Option.some.inj hget

/-- Unitary similarity invariance of `eigDown`: if `U ∈ Matrix.unitaryGroup n ℂ` and `A` is
Hermitian, then `eigDown (U * A * Uᴴ) = eigDown A`. -/
theorem eigDown_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {U A : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (hA : A.IsHermitian) :
    eigDown (U * A * Uᴴ) = eigDown A := by
  have hUAU : (U * A * Uᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq]
    simp only [Matrix.mul_assoc]
  have hUU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hcp : (U * A * Uᴴ).charpoly = A.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc Uᴴ U A, hUU, Matrix.one_mul]
  ext i j; rw [eigDown_def, eigDown_def]
  obtain rfl | hij := eq_or_ne i j
  · simp only [Matrix.diagonal_apply_eq]
    exact congrArg Complex.ofReal (eigDownVec_eq_of_charpoly_eq hUAU hA rfl hcp i)
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- Conjugate unitary similarity invariance of `eigDown`: if `U ∈ Matrix.unitaryGroup n ℂ` and `A`
is Hermitian, then `eigDown (Uᴴ * A * U) = eigDown A`. -/
theorem eigDown_conjTranspose_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {U A : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (hA : A.IsHermitian) :
    eigDown (Uᴴ * A * U) = eigDown A := by
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
  simpa only [Matrix.conjTranspose_conjTranspose] using eigDown_unitary_conj hUstar hA

/-- Reindexing invariance of `eigDown` along `e : m ≃ n` via `finCongr (Fintype.card_congr e)`. -/
theorem eigDown_reindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    eigDown (Matrix.reindex e e A) =
      Matrix.reindex (finCongr (Fintype.card_congr e)) (finCongr (Fintype.card_congr e))
        (eigDown A) := by
  have hAe : (Matrix.reindex e e A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_reindex, hA.eq]
  have hcp : (Matrix.reindex e e A).charpoly = A.charpoly := Matrix.charpoly_reindex e A
  have hcard : Fintype.card m = Fintype.card n := Fintype.card_congr e
  ext i j
  change Matrix.diagonal (fun k ↦ (eigDownVec (Matrix.reindex e e A) k : ℂ)) i j =
    Matrix.diagonal (fun k ↦ (eigDownVec A k : ℂ))
      ((finCongr hcard).symm i) ((finCongr hcard).symm j)
  obtain rfl | hij := eq_or_ne i j
  · simp only [Matrix.diagonal_apply_eq]
    have hvec := eigDownVec_eq_of_charpoly_eq hA hAe hcard hcp.symm i
    simpa [finCongr] using congrArg Complex.ofReal hvec.symm
  · have hij' : (finCongr hcard).symm i ≠ (finCongr hcard).symm j :=
      (finCongr hcard).symm.injective.ne hij
    rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij']

/-- Squared Hoffman–Wielandt inequality for `eigDown`:
`‖Eig^↓(B) - Eig^↓(A)‖_F^2 ≤ ‖B - A‖_F^2` for Hermitian matrices `A` and `B`. -/
theorem frobNorm_eigDown_sub_sq_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    frobNorm (eigDown B - eigDown A) ^ 2 ≤ frobNorm (B - A) ^ 2 := by
  have hdiag : eigDown B - eigDown A =
      Matrix.diagonal fun i ↦ ((hB.eigenvalues₀ i - hA.eigenvalues₀ i : ℝ) : ℂ) := by
    ext i j
    rw [Matrix.sub_apply, eigDown_def, eigDown_def, eigDownVec_of_isHermitian hA,
      eigDownVec_of_isHermitian hB]
    obtain rfl | hij := eq_or_ne i j
    · simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hdiag, frobNorm_diagonal_ofReal_sq]
  open scoped Matrix.Norms.Frobenius in
  exact hB.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hA

/-- Hoffman–Wielandt inequality for `eigDown`:
`‖Eig^↓(B) - Eig^↓(A)‖_F ≤ ‖B - A‖_F` for Hermitian matrices `A` and `B`. -/
theorem frobNorm_eigDown_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    frobNorm (eigDown B - eigDown A) ≤ frobNorm (B - A) :=
  le_of_sq_le_sq (frobNorm_eigDown_sub_sq_le hA hB) (frobNorm_nonneg _)

/-- Additive perturbation form of the Hoffman–Wielandt inequality:
`‖Eig^↓(A + ΔA) - Eig^↓(A)‖_F ≤ ‖ΔA‖_F`. -/
theorem frobNorm_eigDown_add_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {A ΔA : Matrix n n ℂ} (hA : A.IsHermitian) (hA' : (A + ΔA).IsHermitian) :
    frobNorm (eigDown (A + ΔA) - eigDown A) ≤ frobNorm ΔA := by
  simpa only [add_sub_cancel_left] using frobNorm_eigDown_sub_le hA hA'

/-- Weyl's Hermitian eigenvalue perturbation inequality:
`|eigDownVec A i - eigDownVec B i| ≤ opNorm (A - B)`. -/
theorem abs_eigDownVec_sub_le_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin (Fintype.card n)) :
    |eigDownVec A i - eigDownVec B i| ≤ opNorm (A - B) := by
  rw [eigDownVec_of_isHermitian hA, eigDownVec_of_isHermitian hB]
  open scoped Matrix.Norms.L2Operator in
  exact hA.abs_eigenvalues₀_sub_le_norm hB i

/-- Spectral matching consequence of Weyl's perturbation bound: for Hermitian `A` and `B`, every
`μ ∈ spectrum ℂ B` lies within `opNorm (B - A)` of some `ν ∈ spectrum ℂ A`. -/
theorem exists_mem_spectrum_norm_sub_le_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ B) :
    ∃ ν ∈ spectrum ℂ A, ‖μ - ν‖ ≤ opNorm (B - A) := by
  rw [hB.spectrum_eq_image_range] at hμ
  rcases hμ with ⟨r, ⟨j, rfl⟩, rfl⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let k : Fin (Fintype.card n) := e.symm j
  have hkB : hB.eigenvalues j = eigDownVec B k := by rw [eigDownVec_of_isHermitian hB]; rfl
  have hkA : hA.eigenvalues j = eigDownVec A k := by rw [eigDownVec_of_isHermitian hA]; rfl
  refine ⟨(hA.eigenvalues j : ℂ), ?_, ?_⟩
  · rw [hA.spectrum_eq_image_range]; exact ⟨hA.eigenvalues j, ⟨j, rfl⟩, rfl⟩
  · rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      hkB, hkA]
    exact abs_eigDownVec_sub_le_opNorm hB hA k

/-- Nonincreasingly ordered singular values of `B : Matrix m n ℂ`, indexed by
`Fin (Fintype.card n)` via `(Matrix.toEuclideanLin B).singularValues`. -/
def singDownVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n ℂ) :
    Fin (Fintype.card n) → ℝ :=
  fun i : Fin (Fintype.card n) ↦ (Matrix.toEuclideanLin B).singularValues i.1

/-- Definitional expansion of `singDownVec`. -/
theorem singDownVec_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) :
    singDownVec B = fun i : Fin (Fintype.card n) ↦ (Matrix.toEuclideanLin B).singularValues i.1 :=
  rfl

/-- Entrywise expansion of `singDownVec`. -/
@[simp, grind =]
theorem singDownVec_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) (i : Fin (Fintype.card n)) :
    singDownVec B i = (Matrix.toEuclideanLin B).singularValues i.1 := rfl

/-- Diagonal matrix $\mathrm{Sing}^{\downarrow}(B)$ of the `card n` nonincreasingly ordered
singular values of `B : Matrix m n ℂ`. -/
def singDown {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n ℂ) :
    Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ :=
  Matrix.diagonal fun i ↦ (singDownVec B i : ℂ)

/-- Definitional expansion of `singDown`. -/
theorem singDown_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n ℂ) :
    singDown B = Matrix.diagonal fun i ↦ (singDownVec B i : ℂ) := rfl

/-- Every entry of `singDownVec B` is nonnegative. -/
theorem singDownVec_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) (i : Fin (Fintype.card n)) :
    0 ≤ singDownVec B i := LinearMap.singularValues_nonneg _ i.1

/-- `singDownVec B` is nonincreasing (`Antitone`). -/
theorem singDownVec_antitone {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) : Antitone (singDownVec B) :=
  fun _ _ hij ↦ (Matrix.toEuclideanLin B).singularValues_antitone hij

/-- Diagonal entry of `singDown B`. -/
@[simp, grind =]
theorem singDown_apply_same {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) (i : Fin (Fintype.card n)) :
    singDown B i i = (singDownVec B i : ℂ) := Matrix.diagonal_apply_eq _ i

/-- Left multiplication by any matrix with orthonormal columns (`Wᴴ * W = 1`, including rectangular
isometries) preserves `singDownVec`. -/
theorem singDownVec_isometry_mul {p m n : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {W : Matrix p m ℂ} (hW : Wᴴ * W = 1) (B : Matrix m n ℂ) :
    singDownVec (W * B) = singDownVec B := by
  classical
  ext i
  simp only [singDownVec_apply]
  have hnorm : ∀ x : EuclideanSpace ℂ n,
      ‖(W * B).toEuclideanLin x‖ = ‖B.toEuclideanLin x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hcomp : (W * B).toEuclideanLin x = W.toEuclideanLin (B.toEuclideanLin x) := by
      ext k; exact (congrFun (Matrix.mulVec_mulVec x.ofLp W B) k).symm
    have hinner := W.inner_toEuclideanLin_toEuclideanLin (1 : Matrix p p ℂ) (B.toEuclideanLin x)
    have h1 : (1 : Matrix p p ℂ).toEuclideanLin (W.toEuclideanLin (B.toEuclideanLin x)) =
        W.toEuclideanLin (B.toEuclideanLin x) := by
      ext k; exact congrFun (Matrix.one_mulVec _) k
    have h2 : (Wᴴ * (1 : Matrix p p ℂ) * W).toEuclideanLin (B.toEuclideanLin x) =
        B.toEuclideanLin x := by
      rw [Matrix.mul_one, hW]; ext k; exact congrFun (Matrix.one_mulVec _) k
    rw [h1, h2] at hinner
    simpa only [hcomp, inner_self_eq_norm_sq (𝕜 := ℂ)] using congrArg RCLike.re hinner
  exact DFunLike.congr_fun (LinearMap.singularValues_eq_of_norm_apply_eq hnorm) i.1

/-- Left multiplication by an isometric matrix (`Wᴴ * W = 1`) preserves `singDown`. -/
theorem singDown_isometry_mul {p m n : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {W : Matrix p m ℂ} (hW : Wᴴ * W = 1) (B : Matrix m n ℂ) :
    singDown (W * B) = singDown B := by
  simp only [singDown_def, singDownVec_isometry_mul hW]

/-- Two-sided unitary invariance of `singDown`: for `W ∈ Matrix.unitaryGroup m ℂ` and
`V ∈ Matrix.unitaryGroup n ℂ`, `singDown (W * B * Vᴴ) = singDown B`. -/
theorem singDown_unitary_mul_conjTranspose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {W : Matrix m m ℂ} {V : Matrix n n ℂ}
    (hW : W ∈ Matrix.unitaryGroup m ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ) (B : Matrix m n ℂ) :
    singDown (W * B * Vᴴ) = singDown B := by
  ext i j; rw [singDown_def, singDown_def]
  have hVstar : Vᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hV
  have hsv : (W * B * Vᴴ).toEuclideanLin.singularValues = B.toEuclideanLin.singularValues := by
    rw [Matrix.singularValues_toEuclideanLin_mul_unitary (W * B) ⟨Vᴴ, hVstar⟩,
      Matrix.singularValues_toEuclideanLin_unitary_mul B ⟨W, hW⟩]
  simp only [singDownVec_apply, hsv]

/-- Two-sided unitary invariance of `singDown` (`W * B * V`). -/
theorem singDown_unitary_mul_unitary {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {W : Matrix m m ℂ} {V : Matrix n n ℂ}
    (hW : W ∈ Matrix.unitaryGroup m ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ) (B : Matrix m n ℂ) :
    singDown (W * B * V) = singDown B := by
  have hVstar : Vᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hV
  simpa only [Matrix.conjTranspose_conjTranspose] using
    singDown_unitary_mul_conjTranspose hW hVstar B

/-- Tall zero-padded embedding $\begin{bmatrix} S \\ 0 \end{bmatrix} \in \mathbb{C}^{m \times n}$
of an `n × n` matrix `S` into `m × n` (`n ≤ m`) by appending `m - n` zero rows. -/
def tallDiagPad {m n : ℕ} (_hmn : n ≤ m) (S : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if h : i.1 < n then S ⟨i.1, h⟩ j else 0

/-- Definitional expansion of `tallDiagPad`. -/
theorem tallDiagPad_def {m n : ℕ} (hmn : n ≤ m) (S : Matrix (Fin n) (Fin n) ℂ) :
    tallDiagPad hmn S = Matrix.of fun i j ↦ if h : i.1 < n then S ⟨i.1, h⟩ j else 0 := rfl

/-- Entrywise formula for `tallDiagPad`. -/
@[simp, grind =]
theorem tallDiagPad_apply {m n : ℕ} (hmn : n ≤ m) (S : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin m) (j : Fin n) :
    tallDiagPad hmn S i j = if h : i.1 < n then S ⟨i.1, h⟩ j else 0 := rfl

/-- `tallDiagPad` preserves matrix addition. -/
@[simp, grind =]
theorem tallDiagPad_add {m n : ℕ} (hmn : n ≤ m) (S₁ S₂ : Matrix (Fin n) (Fin n) ℂ) :
    tallDiagPad hmn (S₁ + S₂) = tallDiagPad hmn S₁ + tallDiagPad hmn S₂ := by
  ext i j; simp only [tallDiagPad_apply, Matrix.add_apply]; split_ifs <;> simp

/-- `tallDiagPad` maps `0` to `0`. -/
@[simp]
theorem tallDiagPad_zero {m n : ℕ} (hmn : n ≤ m) :
    tallDiagPad hmn (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by ext i j; simp [tallDiagPad_apply]

/-- `tallDiagPad hmn S` factors as `tallDiagPad hmn 1 * S`, where `tallDiagPad hmn 1` has
orthonormal columns. -/
theorem tallDiagPad_eq_mul {m n : ℕ} (hmn : n ≤ m) (S : Matrix (Fin n) (Fin n) ℂ) :
    tallDiagPad hmn S = tallDiagPad hmn 1 * S := by
  ext i j
  simp only [tallDiagPad_apply, Matrix.mul_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
    · simp
    · intro k _ hki
      rw [Matrix.one_apply_ne (Ne.symm hki : (⟨i.1, hi⟩ : Fin n) ≠ k), zero_mul]
    · intro hk; exact False.elim (hk (Finset.mem_univ _))
  · simp

/-- The tall identity padding `tallDiagPad hmn 1` has orthonormal columns. -/
@[simp]
theorem conjTranspose_tallDiagPad_one_mul_self {m n : ℕ} (hmn : n ≤ m) :
    (tallDiagPad hmn (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ *
      tallDiagPad hmn (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tallDiagPad_apply]
  rw [Finset.sum_eq_single (Fin.castLE hmn i)]
  · have hi : (Fin.castLE hmn i).1 < n := i.2
    have hidx : (⟨(Fin.castLE hmn i).1, hi⟩ : Fin n) = i := Fin.ext rfl
    rw [dite_eq_left hi, hidx, Matrix.one_apply_eq, star_one, one_mul, dite_eq_left hi, hidx]
  · intro k _ hki
    split_ifs with hk
    · have hik : (⟨k.1, hk⟩ : Fin n) ≠ i := fun h ↦
        hki (Fin.ext (by simpa [Fin.ext_iff] using h))
      rw [Matrix.one_apply_ne hik, star_zero, zero_mul]
    · simp
  · intro hi; exact False.elim (hi (Finset.mem_univ _))

/-- `tallDiagPad` preserves `singDown`. -/
@[simp, grind =]
theorem singDown_tallDiagPad {m n : ℕ} (hmn : n ≤ m) (S : Matrix (Fin n) (Fin n) ℂ) :
    singDown (tallDiagPad hmn S) = singDown S := by
  rw [tallDiagPad_eq_mul hmn S, singDown_isometry_mul (conjTranspose_tallDiagPad_one_mul_self hmn)]

/-- Singular-value invariance for tall block-SVD factorizations: for
`W ∈ Matrix.unitaryGroup (Fin m) ℂ` and `V ∈ Matrix.unitaryGroup (Fin n) ℂ`,
`singDown (W * tallDiagPad hmn S * Vᴴ) = singDown S`. -/
theorem singDown_unitary_mul_tallDiagPad_mul_conjTranspose {m n : ℕ} (hmn : n ≤ m)
    {W : Matrix (Fin m) (Fin m) ℂ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin m) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) :
    singDown (W * tallDiagPad hmn S * Vᴴ) = singDown S := by
  rw [singDown_unitary_mul_conjTranspose hW hV, singDown_tallDiagPad]

/-- Squared singular-value Hoffman–Wielandt inequality: when `Fintype.card n ≤ Fintype.card m`,
`frobNorm (singDown Btilde - singDown B) ^ 2 ≤ frobNorm (Btilde - B) ^ 2`. -/
theorem frobNorm_singDown_sub_sq_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (hmn : Fintype.card n ≤ Fintype.card m) (B Btilde : Matrix m n ℂ) :
    frobNorm (singDown Btilde - singDown B) ^ 2 ≤ frobNorm (Btilde - B) ^ 2 := by
  have hdiag : singDown Btilde - singDown B =
      Matrix.diagonal fun i ↦ ((singDownVec Btilde i - singDownVec B i : ℝ) : ℂ) := by
    ext i j; rw [Matrix.sub_apply, singDown_def, singDown_def]
    obtain rfl | hij := eq_or_ne i j
    · simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hdiag, frobNorm_diagonal_ofReal_sq]
  have hmin : min (Fintype.card n) (Fintype.card m) = Fintype.card n := Nat.min_eq_left hmn
  let e : Fin (Fintype.card n) ≃ Fin (min (Fintype.card n) (Fintype.card m)) := finCongr hmin.symm
  have hsum : ∑ i : Fin (Fintype.card n), (singDownVec Btilde i - singDownVec B i) ^ 2 =
      ∑ j : Fin (min (Fintype.card n) (Fintype.card m)),
        ((Matrix.toEuclideanLin Btilde).singularValues j.1 -
          (Matrix.toEuclideanLin B).singularValues j.1) ^ 2 := by
    symm
    refine (Equiv.sum_comp e fun j ↦
      ((Matrix.toEuclideanLin Btilde).singularValues j.1 -
        (Matrix.toEuclideanLin B).singularValues j.1) ^ 2).symm.trans ?_
    rfl
  rw [hsum]
  open scoped Matrix.Norms.Frobenius in
  exact Matrix.sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq Btilde B

/-- Singular-value Hoffman–Wielandt inequality: when `Fintype.card n ≤ Fintype.card m`,
`frobNorm (singDown Btilde - singDown B) ≤ frobNorm (Btilde - B)`. -/
theorem frobNorm_singDown_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (hmn : Fintype.card n ≤ Fintype.card m) (B Btilde : Matrix m n ℂ) :
    frobNorm (singDown Btilde - singDown B) ≤ frobNorm (Btilde - B) :=
  le_of_sq_le_sq (frobNorm_singDown_sub_sq_le hmn B Btilde) (frobNorm_nonneg _)

/-- Additive perturbation form of the singular-value Hoffman–Wielandt inequality:
`frobNorm (singDown (B + ΔB) - singDown B) ≤ frobNorm ΔB` when
`Fintype.card n ≤ Fintype.card m`. -/
theorem frobNorm_singDown_add_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (hmn : Fintype.card n ≤ Fintype.card m) (B ΔB : Matrix m n ℂ) :
    frobNorm (singDown (B + ΔB) - singDown B) ≤ frobNorm ΔB := by
  simpa only [add_sub_cancel_left] using frobNorm_singDown_sub_le hmn B (B + ΔB)

/-- Mirsky / Weyl singular-value perturbation bound in the spectral norm:
`|singDownVec Btilde i - singDownVec B i| ≤ opNorm (Btilde - B)`. -/
theorem abs_singDownVec_sub_le_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B Btilde : Matrix m n ℂ) (i : Fin (Fintype.card n)) :
    |singDownVec Btilde i - singDownVec B i| ≤ opNorm (Btilde - B) := by
  simpa only [singDownVec_apply, opNorm_def, map_sub] using
    LinearMap.abs_singularValues_sub_singularValues_le
      (Matrix.toEuclideanLin Btilde) (Matrix.toEuclideanLin B) i.1

/-! ### 3. Canonical Angle Sine Frobenius Norm -/

/-- Canonical-angle sine matrix $\sin\Theta(U_1, U_2)$ of two `m × r` matrices `U₁, U₂`, defined
via the Hermitian continuous functional calculus as
`cfc (fun x ↦ √(max 0 (1 - x))) ((U₁ᴴ U₂)(U₁ᴴ U₂)ᴴ)`. For orthonormal-column frames, this equals
$\sin(\arccos((U_1^H U_2 U_2^H U_1)^{1/2}))$. -/
def sinThetaMat {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (U₁ U₂ : Matrix m r ℂ) : Matrix r r ℂ :=
  cfc (fun x : ℝ ↦ Real.sqrt (max 0 (1 - x))) ((U₁ᴴ * U₂) * (U₁ᴴ * U₂)ᴴ)

/-- Definitional expansion of `sinThetaMat`. -/
theorem sinThetaMat_def {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (U₁ U₂ : Matrix m r ℂ) :
    sinThetaMat U₁ U₂ =
      cfc (fun x : ℝ ↦ Real.sqrt (max 0 (1 - x))) ((U₁ᴴ * U₂) * (U₁ᴴ * U₂)ᴴ) := rfl

/-- Frobenius norm `‖sin Θ(U₁, U₂)‖_F` of the canonical-angle sine matrix. -/
def sinThetaFrob {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (U₁ U₂ : Matrix m r ℂ) : ℝ :=
  frobNorm (sinThetaMat U₁ U₂)

/-- Definitional expansion of `sinThetaFrob`. -/
theorem sinThetaFrob_def {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (U₁ U₂ : Matrix m r ℂ) :
    sinThetaFrob U₁ U₂ = frobNorm (sinThetaMat U₁ U₂) := rfl

/-- Spectral norm `‖sin Θ(U₁, U₂)‖_2` of the canonical-angle sine matrix. -/
def sinThetaOp {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (U₁ U₂ : Matrix m r ℂ) : ℝ :=
  opNorm (sinThetaMat U₁ U₂)

/-- Definitional expansion of `sinThetaOp`. -/
theorem sinThetaOp_def {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (U₁ U₂ : Matrix m r ℂ) :
    sinThetaOp U₁ U₂ = opNorm (sinThetaMat U₁ U₂) := rfl

/-- `sinThetaFrob` is nonnegative. -/
theorem sinThetaFrob_nonneg {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (U₁ U₂ : Matrix m r ℂ) : 0 ≤ sinThetaFrob U₁ U₂ :=
  frobNorm_nonneg _

/-- `sinThetaOp` is nonnegative. -/
theorem sinThetaOp_nonneg {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (U₁ U₂ : Matrix m r ℂ) : 0 ≤ sinThetaOp U₁ U₂ :=
  opNorm_nonneg _

/-- `sinThetaOp U₁ U₂ ≤ sinThetaFrob U₁ U₂`. -/
theorem sinThetaOp_le_sinThetaFrob {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (U₁ U₂ : Matrix m r ℂ) : sinThetaOp U₁ U₂ ≤ sinThetaFrob U₁ U₂ :=
  opNorm_le_frobNorm _

/-- Column space $\mathcal{R}(U) \subseteq \mathbb{C}^m$ of `U : Matrix m r ℂ` inside
`EuclideanSpace ℂ m`. -/
def colSpan {m r : Type*} [Fintype r] [DecidableEq r]
    (U : Matrix m r ℂ) : Submodule ℂ (EuclideanSpace ℂ m) :=
  LinearMap.range U.toEuclideanLin

/-- Definitional expansion of `colSpan`. -/
theorem colSpan_def {m r : Type*} [Fintype r] [DecidableEq r]
    (U : Matrix m r ℂ) :
    colSpan U = LinearMap.range U.toEuclideanLin := rfl

private theorem overlap_gram_assoc {m r : Type*} [Fintype m] [Fintype r]
    (U₁ U₂ : Matrix m r ℂ) :
    (U₁ᴴ * U₂) * (U₁ᴴ * U₂)ᴴ = U₁ᴴ * U₂ * U₂ᴴ * U₁ := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- If `U₁ᴴ * U₁ = 1` and `U₂ᴴ * U₂ = 1`, the overlap matrix `U₁ᴴ * U₂` is a spectral contraction:
`opNorm (U₁ᴴ * U₂) ≤ 1`. -/
theorem opNorm_conjTranspose_mul_le_one {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {U₁ U₂ : Matrix m r ℂ} (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) :
    opNorm (U₁ᴴ * U₂) ≤ 1 := by
  classical
  have hnorm_U : ∀ {V : Matrix m r ℂ}, Vᴴ * V = 1 → opNorm V ≤ 1 := fun {V} hV ↦ by
    rw [opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    change ‖V.toEuclideanLin x‖ ≤ ‖x‖
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hinner := V.inner_toEuclideanLin_toEuclideanLin (1 : Matrix m m ℂ) x
    have h1 : (1 : Matrix m m ℂ).toEuclideanLin (V.toEuclideanLin x) = V.toEuclideanLin x := by
      ext k; exact congrFun (Matrix.one_mulVec _) k
    have h2 : (Vᴴ * (1 : Matrix m m ℂ) * V).toEuclideanLin x = x := by
      rw [Matrix.mul_one, hV]; ext k; exact congrFun (Matrix.one_mulVec _) k
    rw [h1, h2] at hinner
    have hre : ‖V.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      simpa only [inner_self_eq_norm_sq (𝕜 := ℂ)] using congrArg RCLike.re hinner
    exact hre.le
  calc
    opNorm (U₁ᴴ * U₂) ≤ opNorm U₁ᴴ * opNorm U₂ := opNorm_mul_le U₁ᴴ U₂
    _ = opNorm U₁ * opNorm U₂ := by rw [opNorm_conjTranspose]
    _ ≤ 1 * 1 := mul_le_mul (hnorm_U hU₁) (hnorm_U hU₂) (opNorm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- For `U₁ᴴ * U₁ = 1` and `U₂ᴴ * U₂ = 1`, every eigenvalue of `G = (U₁ᴴ * U₂) * (U₁ᴴ * U₂)ᴴ`
lies in `[0, 1]`. -/
theorem eigenvalues_overlapGram_mem_Icc {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {U₁ U₂ : Matrix m r ℂ} (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) (i : r) :
    (Matrix.isHermitian_mul_conjTranspose_self (U₁ᴴ * U₂)).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  let M := U₁ᴴ * U₂
  refine ⟨Matrix.eigenvalues_self_mul_conjTranspose_nonneg M i, ?_⟩
  open scoped Matrix.Norms.L2Operator in
  have hop : ‖M * Mᴴ‖ ≤ 1 := by
    have hle1 : ‖M‖ ≤ 1 := opNorm_conjTranspose_mul_le_one hU₁ hU₂
    calc
      ‖M * Mᴴ‖ ≤ ‖M‖ * ‖Mᴴ‖ := Matrix.l2_opNorm_mul M Mᴴ
      _ = ‖M‖ * ‖M‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ 1 * 1 := mul_le_mul hle1 hle1 (norm_nonneg M) zero_le_one
      _ = 1 := one_mul 1
  rw [(Matrix.isHermitian_mul_conjTranspose_self M).l2_opNorm_eq_norm_eigenvalues] at hop
  have hpi := norm_le_pi_norm (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues i
  rw [Real.norm_eq_abs] at hpi
  exact (le_abs_self _).trans (hpi.trans hop)

/-- Every real spectral value of `U₁ᴴ * U₂ * U₂ᴴ * U₁` lies in `[0, 1]` when `U₁ᴴ * U₁ = 1` and
`U₂ᴴ * U₂ = 1`. -/
theorem spectrum_real_overlapGram_subset_Icc {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {U₁ U₂ : Matrix m r ℂ} (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) :
    spectrum ℝ (U₁ᴴ * U₂ * U₂ᴴ * U₁) ⊆ Set.Icc (0 : ℝ) 1 := by
  rw [← overlap_gram_assoc,
    (Matrix.isHermitian_mul_conjTranspose_self (U₁ᴴ * U₂)).spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact eigenvalues_overlapGram_mem_Icc hU₁ hU₂ i

/-- When `U₁ᴴ * U₁ = 1` and `U₂ᴴ * U₂ = 1`, `sinThetaMat U₁ U₂` coincides with
`cfc (fun x ↦ Real.sin (Real.arccos (Real.sqrt x))) (U₁ᴴ * U₂ * U₂ᴴ * U₁)`. -/
theorem sinThetaMat_eq_cfc_sin_arccos_sqrt {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {U₁ U₂ : Matrix m r ℂ} (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) :
    sinThetaMat U₁ U₂ =
      cfc (fun x : ℝ ↦ Real.sin (Real.arccos (Real.sqrt x))) (U₁ᴴ * U₂ * U₂ᴴ * U₁) := by
  rw [sinThetaMat_def, overlap_gram_assoc]
  refine cfc_congr fun x hx ↦ ?_
  obtain ⟨hx0, hx1⟩ := spectrum_real_overlapGram_subset_Icc hU₁ hU₂ hx
  rw [Real.sin_arccos, Real.sq_sqrt hx0, max_eq_right (sub_nonneg.mpr hx1)]

/-- `sinThetaMat U₁ U₂` is Hermitian. -/
theorem isHermitian_sinThetaMat {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (U₁ U₂ : Matrix m r ℂ) : (sinThetaMat U₁ U₂).IsHermitian := by
  rw [sinThetaMat_def]
  exact cfc_predicate _ _

/-- When `U₁ᴴ * U₁ = 1` and `U₂ᴴ * U₂ = 1`, the square of `sinThetaMat U₁ U₂` equals the
canonical-angle squared-sine matrix `1 - U₁ᴴ * U₂ * U₂ᴴ * U₁`. -/
theorem sinThetaMat_mul_self {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {U₁ U₂ : Matrix m r ℂ} (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) :
    sinThetaMat U₁ U₂ * sinThetaMat U₁ U₂ = 1 - U₁ᴴ * U₂ * U₂ᴴ * U₁ := by
  let G := (U₁ᴴ * U₂) * (U₁ᴴ * U₂)ᴴ
  have hG : G.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self (U₁ᴴ * U₂)
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ G) := G.finite_real_spectrum.continuousOn f
  rw [sinThetaMat_def, ← _root_.cfc_mul _ _ G (hcont _) (hcont _)]
  have hcongr : cfc (fun x : ℝ ↦ Real.sqrt (max 0 (1 - x)) * Real.sqrt (max 0 (1 - x))) G =
      cfc (fun x : ℝ ↦ (1 : ℝ) - x) G := by
    refine cfc_congr fun x hx ↦ ?_
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 :=
      spectrum_real_overlapGram_subset_Icc hU₁ hU₂ (by rwa [← overlap_gram_assoc])
    rw [max_eq_right (sub_nonneg.mpr hx'.2), Real.mul_self_sqrt (sub_nonneg.mpr hx'.2)]
  have hsub : cfc (fun x : ℝ ↦ (1 : ℝ) - x) G =
      cfc (fun _ : ℝ ↦ (1 : ℝ)) G - cfc (fun x : ℝ ↦ x) G :=
    cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ x) (a := G) (hcont _) (hcont _)
  rw [hcongr, hsub, cfc_const (1 : ℝ) G hG.isSelfAdjoint, cfc_id' ℝ G hG.isSelfAdjoint,
    Algebra.algebraMap_eq_smul_one, one_smul]
  exact congrArg (1 - ·) (overlap_gram_assoc U₁ U₂)

/-- Exact overlap formula for the squared Frobenius sine:
`sinThetaFrob U₁ U₂ ^ 2 = Fintype.card r - frobNorm (U₁ᴴ * U₂) ^ 2` when `U₁ᴴ * U₁ = 1` and
`U₂ᴴ * U₂ = 1`. -/
theorem sinThetaFrob_sq_eq_card_sub_frobNorm_sq {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] {U₁ U₂ : Matrix m r ℂ} (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) :
    sinThetaFrob U₁ U₂ ^ 2 = (Fintype.card r : ℝ) - frobNorm (U₁ᴴ * U₂) ^ 2 := by
  rw [sinThetaFrob_def, frobNorm_sq_eq_re_trace, (isHermitian_sinThetaMat U₁ U₂).eq,
    sinThetaMat_mul_self hU₁ hU₂, Matrix.trace_sub, Matrix.trace_one]
  have htr : (U₁ᴴ * U₂ * U₂ᴴ * U₁).trace = ((U₁ᴴ * U₂)ᴴ * (U₁ᴴ * U₂)).trace := by
    rw [← overlap_gram_assoc, Matrix.trace_mul_comm (U₁ᴴ * U₂)]
  rw [htr, RCLike.re_eq_complex_re.symm, map_sub, RCLike.re_eq_complex_re,
    ← frobNorm_sq_eq_re_trace]
  simp

/-- Bridge from `sinThetaFrob` to TauCeti's subspace Frobenius sine `Submodule.sinThetaFrobenius`:
when `U₁ᴴ * U₁ = 1` and `U₂ᴴ * U₂ = 1`,
`Submodule.sinThetaFrobenius (colSpan U₁) (colSpan U₂) = sinThetaFrob U₁ U₂`. -/
theorem colSpan_sinThetaFrobenius_eq_sinThetaFrob {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] {U₁ U₂ : Matrix m r ℂ} (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) :
    Submodule.sinThetaFrobenius (colSpan U₁) (colSpan U₂) = sinThetaFrob U₁ U₂ := by
  let u₁ : r → EuclideanSpace ℂ m := fun j ↦ U₁.toEuclideanLin (EuclideanSpace.single j 1)
  let u₂ : r → EuclideanSpace ℂ m := fun j ↦ U₂.toEuclideanLin (EuclideanSpace.single j 1)
  have hcol : ∀ (U : Matrix m r ℂ) (j : r) (k : m),
      (U.toEuclideanLin (EuclideanSpace.single j (1 : ℂ))).ofLp k = U k j := fun U j k ↦ by
    change (U *ᵥ (EuclideanSpace.single j (1 : ℂ)).ofLp) k = U k j
    simp [Matrix.mulVec_single]
  have horth_fam : ∀ {U : Matrix m r ℂ}, Uᴴ * U = 1 →
      Orthonormal ℂ (fun j : r ↦ U.toEuclideanLin (EuclideanSpace.single j 1)) := fun {U} hU ↦ by
    rw [orthonormal_iff_ite]
    intro i j
    rw [PiLp.inner_apply]
    simp only [hcol U, RCLike.inner_apply]
    have hij := congrFun (congrFun hU i) j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm] using hij
  have hspan_fam : ∀ (U : Matrix m r ℂ),
      Submodule.span ℂ (Set.range (fun j : r ↦ U.toEuclideanLin (EuclideanSpace.single j 1))) =
        colSpan U := fun U ↦ by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨EuclideanSpace.single j 1, rfl⟩
    · rintro _ ⟨x, rfl⟩
      have hx : x = ∑ j : r, x.ofLp j • EuclideanSpace.single j (1 : ℂ) := by
        ext k
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          PiLp.ofLp_single, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hx, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hu₁ : Orthonormal ℂ u₁ := horth_fam hU₁
  have hu₂ : Orthonormal ℂ u₂ := horth_fam hU₂
  refine (sq_eq_sq₀ (Submodule.sinThetaFrobenius_nonneg _ _) (sinThetaFrob_nonneg _ _)).mp ?_
  rw [Submodule.sq_sinThetaFrobenius_eq_sinThetaSq_of_orthonormal (colSpan U₂) (colSpan U₁)
    hu₂ hu₁ (hspan_fam U₂) (hspan_fam U₁),
    TauCeti.sinThetaSq_comm hu₂ hu₁, TauCeti.sinThetaSq_eq_card_sub_sum_norm_inner_sq,
    sinThetaFrob_sq_eq_card_sub_frobNorm_sq hU₁ hU₂, frobNorm_sq_eq_sum_norm_sq, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  rw [PiLp.inner_apply]
  simp only [u₁, u₂, hcol, RCLike.inner_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, mul_comm]

/-- Complementary orthonormal-block identity for `sinThetaFrob`: if `U₁ᴴ * U₁ = 1`,
`U₁ * U₁ᴴ + U_perp * U_perpᴴ = 1`, and `U₂ᴴ * U₂ = 1`, then
`sinThetaFrob U₁ U₂ ^ 2 = frobNorm (U_perpᴴ * U₂) ^ 2`. -/
theorem sinThetaFrob_sq_eq_frobNorm_compl_mul_sq {m r s : Type*} [Fintype m] [DecidableEq m]
    [Fintype r] [DecidableEq r] [Fintype s]
    {U₁ U₂ : Matrix m r ℂ} {U_perp : Matrix m s ℂ}
    (hU₁ : U₁ᴴ * U₁ = 1) (hsum : U₁ * U₁ᴴ + U_perp * U_perpᴴ = 1) (hU₂ : U₂ᴴ * U₂ = 1) :
    sinThetaFrob U₁ U₂ ^ 2 = frobNorm (U_perpᴴ * U₂) ^ 2 := by
  rw [sinThetaFrob_sq_eq_card_sub_frobNorm_sq hU₁ hU₂, frobNorm_sq_eq_re_trace,
    frobNorm_sq_eq_re_trace]
  have hid : (U₂ᴴ * U₁ * U₁ᴴ * U₂).trace + (U₂ᴴ * U_perp * U_perpᴴ * U₂).trace =
      (Fintype.card r : ℂ) := by
    have hmul : U₂ᴴ * U₁ * U₁ᴴ * U₂ + U₂ᴴ * U_perp * U_perpᴴ * U₂ =
        U₂ᴴ * (U₁ * U₁ᴴ + U_perp * U_perpᴴ) * U₂ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    calc
      (U₂ᴴ * U₁ * U₁ᴴ * U₂).trace + (U₂ᴴ * U_perp * U_perpᴴ * U₂).trace
          = (U₂ᴴ * (U₁ * U₁ᴴ + U_perp * U_perpᴴ) * U₂).trace := by
            rw [← Matrix.trace_add, hmul]
      _ = (U₂ᴴ * (1 : Matrix m m ℂ) * U₂).trace := by rw [hsum]
      _ = (1 : Matrix r r ℂ).trace := by rw [Matrix.mul_one, hU₂]
      _ = (Fintype.card r : ℂ) := by simp
  have h1 : ((U₁ᴴ * U₂)ᴴ * (U₁ᴴ * U₂)).trace = (U₂ᴴ * U₁ * U₁ᴴ * U₂).trace := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h2 : ((U_perpᴴ * U₂)ᴴ * (U_perpᴴ * U₂)).trace = (U₂ᴴ * U_perp * U_perpᴴ * U₂).trace := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hre := congrArg Complex.re hid
  simp only [Complex.add_re, Complex.natCast_re] at hre
  rw [h1, h2]
  linarith

/-- Exact identity `‖U₂ - U₁‖_F^2 = ‖U₁ᴴ U₂ - I_r‖_F^2 + ‖sin Θ(U₁, U₂)‖_F^2` for any two
orthonormal-column matrices `U₁, U₂ : Matrix m r ℂ`. -/
theorem frobNorm_sub_sq_eq_frobNorm_overlap_sub_one_sq_add_sinThetaFrob_sq
    {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {U₁ U₂ : Matrix m r ℂ} (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) :
    frobNorm (U₂ - U₁) ^ 2 = frobNorm (U₁ᴴ * U₂ - 1) ^ 2 + sinThetaFrob U₁ U₂ ^ 2 := by
  rw [sinThetaFrob_sq_eq_card_sub_frobNorm_sq hU₁ hU₂,
    frobNorm_sq_eq_re_trace (U₂ - U₁), frobNorm_sq_eq_re_trace (U₁ᴴ * U₂ - 1),
    frobNorm_sq_eq_re_trace (U₁ᴴ * U₂)]
  have hexp1 : (U₂ - U₁)ᴴ * (U₂ - U₁) =
      (1 : Matrix r r ℂ) + 1 - (U₂ᴴ * U₁ + U₁ᴴ * U₂) := by
    calc
      (U₂ - U₁)ᴴ * (U₂ - U₁) = U₂ᴴ * U₂ - U₂ᴴ * U₁ - (U₁ᴴ * U₂ - U₁ᴴ * U₁) := by
        rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      _ = (1 : Matrix r r ℂ) - U₂ᴴ * U₁ - (U₁ᴴ * U₂ - 1) := by rw [hU₂, hU₁]
      _ = (1 : Matrix r r ℂ) + 1 - (U₂ᴴ * U₁ + U₁ᴴ * U₂) := by abel
  have hexp2 : (U₁ᴴ * U₂ - 1)ᴴ * (U₁ᴴ * U₂ - 1) =
      (U₁ᴴ * U₂)ᴴ * (U₁ᴴ * U₂) + 1 - (U₂ᴴ * U₁ + U₁ᴴ * U₂) := by
    calc
      (U₁ᴴ * U₂ - 1)ᴴ * (U₁ᴴ * U₂ - 1)
          = (U₁ᴴ * U₂)ᴴ * (U₁ᴴ * U₂) - (U₁ᴴ * U₂)ᴴ * 1 - (1 * (U₁ᴴ * U₂) - 1 * 1) := by
            rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
              Matrix.mul_sub, Matrix.mul_sub]
      _ = (U₁ᴴ * U₂)ᴴ * (U₁ᴴ * U₂) - U₂ᴴ * U₁ - (U₁ᴴ * U₂ - 1) := by
            rw [Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
              Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = (U₁ᴴ * U₂)ᴴ * (U₁ᴴ * U₂) + 1 - (U₂ᴴ * U₁ + U₁ᴴ * U₂) := by abel
  rw [hexp1, hexp2]
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one, Complex.sub_re,
    Complex.add_re, Complex.natCast_re]
  ring

/-- Exact Pythagorean decomposition of frame distance for a complementary orthonormal block
`U_perp`: `frobNorm (U₂ - U₁) ^ 2 = frobNorm (U₁ᴴ * U₂ - 1) ^ 2 + frobNorm (U_perpᴴ * U₂) ^ 2`. -/
theorem frobNorm_sub_sq_eq_add_frobNorm_compl_mul_sq {m r s : Type*} [Fintype m] [DecidableEq m]
    [Fintype r] [DecidableEq r] [Fintype s]
    {U₁ U₂ : Matrix m r ℂ} {U_perp : Matrix m s ℂ}
    (hU₁ : U₁ᴴ * U₁ = 1) (hsum : U₁ * U₁ᴴ + U_perp * U_perpᴴ = 1) (hU₂ : U₂ᴴ * U₂ = 1) :
    frobNorm (U₂ - U₁) ^ 2 = frobNorm (U₁ᴴ * U₂ - 1) ^ 2 + frobNorm (U_perpᴴ * U₂) ^ 2 := by
  rw [frobNorm_sub_sq_eq_frobNorm_overlap_sub_one_sq_add_sinThetaFrob_sq hU₁ hU₂,
    sinThetaFrob_sq_eq_frobNorm_compl_mul_sq hU₁ hsum hU₂]

/-- Unconditional squared frame-distance bound: for any `U₁, U₂ : Matrix m r ℂ` with
`U₁ᴴ * U₁ = 1` and `U₂ᴴ * U₂ = 1`, `sinThetaFrob U₁ U₂ ^ 2 ≤ frobNorm (U₂ - U₁) ^ 2`. -/
theorem sinThetaFrob_sq_le_frobNorm_sub_sq {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {U₁ U₂ : Matrix m r ℂ} (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) :
    sinThetaFrob U₁ U₂ ^ 2 ≤ frobNorm (U₂ - U₁) ^ 2 := by
  rw [frobNorm_sub_sq_eq_frobNorm_overlap_sub_one_sq_add_sinThetaFrob_sq hU₁ hU₂]
  linarith [sq_nonneg (frobNorm (U₁ᴴ * U₂ - 1))]

/-- Unconditional frame-distance bound: for any `U₁, U₂ : Matrix m r ℂ` with
`U₁ᴴ * U₁ = 1` and `U₂ᴴ * U₂ = 1`, `sinThetaFrob U₁ U₂ ≤ frobNorm (U₂ - U₁)`. -/
theorem sinThetaFrob_le_frobNorm_sub {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {U₁ U₂ : Matrix m r ℂ} (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) :
    sinThetaFrob U₁ U₂ ≤ frobNorm (U₂ - U₁) :=
  le_of_sq_le_sq (sinThetaFrob_sq_le_frobNorm_sub_sq hU₁ hU₂) (frobNorm_nonneg _)

end Papers.arxiv_2509_10688
