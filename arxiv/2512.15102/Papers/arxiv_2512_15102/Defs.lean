module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank de Hoog, Markus Hegland,
   "Determinant-Based Error Bounds for CUR Matrix Approximation: Oversampling and Volume
   Sampling", arXiv:2512.15102, https://arxiv.org/abs/2512.15102. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

/-!
# Core Definitions, Pseudoinverse, Compound Matrices, and Cauchy–Binet Identities

This module establishes the foundational linear-algebraic carriers and identities for the
determinant-based error analysis of CUR matrix approximations:

- Matrix Moore–Penrose pseudoinverse `pseudoInverse` built from the canonical Euclidean linear map
  Moore–Penrose inverse, its four Penrose identities, its explicit Gram formula on matrices of full
  column rank, and Stewart's optimal middle factor `optimalMiddleFactor`.
- Permutation matrices `IsPermutationMatrix` and equivalence under row/column permutations
  `PermEquivalent`, together with Frobenius-norm invariance.
- Gram determinants `gramDet`, compound matrices `compoundMatrix`, the Cauchy–Binet formula
  `det_mul_eq_sum_minors`, the squared compound-norm Gram identities `cauchy_binet_identities`, and
  the row-addition Gram determinant increment `gramDet_increment_first_rows`.
- Rectangular CUR approximations `curApprox`, block partitions `curBlockA`–`curBlockD`, and the
  deterministic block Frobenius error decomposition `curApprox_frobenius_error_sq`.

## Main declarations

* `Papers.«arxiv-2512.15102».pseudoInverse`
* `Papers.«arxiv-2512.15102».optimalMiddleFactor`
* `Papers.«arxiv-2512.15102».frobenius_error_optimalMiddleFactor_le`
* `Papers.«arxiv-2512.15102».gramDet`
* `Papers.«arxiv-2512.15102».compoundMatrix`
* `Papers.«arxiv-2512.15102».det_mul_eq_sum_minors`
* `Papers.«arxiv-2512.15102».cauchy_binet_identities`
* `Papers.«arxiv-2512.15102».gramDet_increment_first_rows`
* `Papers.«arxiv-2512.15102».PermEquivalent`
* `Papers.«arxiv-2512.15102».curApprox`
* `Papers.«arxiv-2512.15102».curApprox_frobenius_error_sq`

## Source correspondence

* Optimal middle factor (`section1.tex`, eq. (1), `arXiv:2512.15102`):
  `optimalMiddleFactor`, `frobenius_error_optimalMiddleFactor_le`.
* Compound matrix and Cauchy–Binet identities (`section2.tex`, `prop:cauchy-binet`,
  `arXiv:2512.15102`): `compoundMatrix`, `gramDet_eq_compoundMatrix_norm_sq`,
  `cauchy_binet_identities`.
* Gram determinant increment (`section2.tex`, `lem:gram-increment`, `eq:gram-inc`,
  `arXiv:2512.15102`): `gramDet_increment_first_rows`.
* Random/deterministic CUR approximation, block partition, permutation equivalence, and block error
  formula (`section3.tex`, Definitions 2–4 and `prop:cur-error`, `arXiv:2512.15102`):
  `curApprox`, `curBlockA`, `curBlockB`, `curBlockC`, `curBlockD`, `IsPermutationMatrix`,
  `PermEquivalent`, `curApprox_frobenius_error_sq`.
-/

namespace Papers.arxiv_2512_15102

scoped[Papers.arxiv_2512_15102] attribute [instance]
  Matrix.frobeniusSeminormedAddCommGroup
  Matrix.frobeniusNormedAddCommGroup
  Matrix.frobeniusNormedSpace

open scoped Matrix Papers.arxiv_2512_15102

public section

section FrobeniusAndEuclidean

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The squared Frobenius norm of a real matrix equals the sum of squares of its entries. -/
theorem frobenius_norm_sq_eq_sum (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : n, ‖M i j‖ ^ (2 : ℝ) := by
    positivity
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnonneg]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- The squared Frobenius norm of a real matrix equals the trace of its Gram matrix `Mᵀ * M`. -/
theorem frobenius_norm_sq_eq_trace (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [frobenius_norm_sq_eq_sum, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

/-- Two real matrices are orthogonal in Frobenius inner product when `trace (Xᵀ * Y) = 0`, yielding
the Pythagorean identity `‖X + Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2`. -/
theorem frobenius_norm_sq_add_of_trace_mul_eq_zero (X Y : Matrix m n ℝ)
    (hXY : (Xᵀ * Y).trace = 0) :
    ‖X + Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum,
    ← Finset.sum_add_distrib]
  have hsum : ∑ i : m, ∑ j : n, X i j * Y i j = 0 := by
    have htr : (Xᵀ * Y).trace = ∑ i : m, ∑ j : n, X i j * Y i j := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_comm
    linarith
  calc
    ∑ i : m, ∑ j : n, (X + Y) i j ^ 2
      = ∑ i : m, ∑ j : n, (X i j ^ 2 + Y i j ^ 2 + 2 * (X i j * Y i j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.add_apply]
          ring
    _ = (∑ i : m, ∑ j : n, (X i j ^ 2 + Y i j ^ 2)) +
          2 * ∑ i : m, ∑ j : n, X i j * Y i j := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ i : m, ∑ j : n, (X i j ^ 2 + Y i j ^ 2) := by rw [hsum, mul_zero, add_zero]
    _ = ∑ i : m, (∑ j : n, X i j ^ 2 + ∑ j : n, Y i j ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib

/-- The squared Euclidean norm of `WithLp.toLp 2 v` equals the dot product `v ⬝ᵥ v`. -/
theorem euclidean_norm_sq_eq_dotProduct (v : m → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- The squared Euclidean norm of `WithLp.toLp 2 v` equals the sum of squared coordinates. -/
theorem euclidean_norm_sq_eq_sum (v : m → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i, v i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs]

end FrobeniusAndEuclidean

section GramPosDef

/-- A real matrix `A` has injective `mulVecLin` if and only if its Gram matrix `Aᵀ * A` is positive
definite. -/
theorem posDef_transpose_mul_self_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (Aᵀ * A).PosDef ↔ Function.Injective A.mulVecLin := by
  constructor
  · intro hPD u v huv
    have h0 : A *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]
      exact huv
    by_contra hne
    have hpos := hPD.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    have hzero : star (u - v) ⬝ᵥ ((Aᵀ * A) *ᵥ (u - v)) = 0 := by
      rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero, dotProduct_zero]
    exact lt_irrefl (0 : ℝ) (hzero ▸ hpos)
  · intro hinj
    have hHerm : (Aᵀ * A).IsHermitian := by
      simp [Matrix.IsHermitian, Matrix.transpose_mul]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    have hAx : A *ᵥ x ≠ 0 := fun h0 ↦ hx (hinj (by simpa using h0))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hAx
    have hsq : 0 < (A *ᵥ x) i ^ 2 := sq_pos_of_ne_zero hi
    have hsum : (A *ᵥ x) i ^ 2 ≤ ∑ k : m, (A *ᵥ x) k ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hdot : star x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = ∑ k : m, (A *ᵥ x) k ^ 2 := by
      calc
        star x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = x ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x)) := by
          rw [star_trivial, Matrix.mulVec_mulVec]
        _ = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = ∑ k : m, (A *ᵥ x) k ^ 2 := by
          simp [dotProduct, sq]
    linarith

/-- If `A` has full column rank (`Function.Injective A.mulVecLin`), its Gram determinant
`(Aᵀ * A).det` is strictly positive. -/
theorem det_transpose_mul_self_pos_of_injective {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} (hA : Function.Injective A.mulVecLin) :
    0 < (Aᵀ * A).det :=
  ((posDef_transpose_mul_self_iff A).mpr hA).det_pos

end GramPosDef

section PseudoInverse

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The Moore–Penrose pseudoinverse `A⁺` of a real matrix `A : Matrix m n ℝ`, transported from the
Moore–Penrose inverse of the associated Euclidean linear map `A.toEuclideanLin`. -/
noncomputable def pseudoInverse (A : Matrix m n ℝ) : Matrix n m ℝ :=
  Matrix.toEuclideanLin.symm A.toEuclideanLin.moorePenroseInverse

@[simp]
theorem toEuclideanLin_pseudoInverse (A : Matrix m n ℝ) :
    (pseudoInverse A).toEuclideanLin = A.toEuclideanLin.moorePenroseInverse :=
  Matrix.toEuclideanLin.apply_symm_apply _

/-- First Moore–Penrose equation for matrices: `A * A⁺ * A = A`. -/
@[simp]
theorem mul_pseudoInverse_mul (A : Matrix m n ℝ) :
    A * pseudoInverse A * A = A := by
  apply Matrix.toEuclideanLin.injective
  simpa only [Matrix.toLpLin_mul_same, toEuclideanLin_pseudoInverse, LinearMap.comp_assoc] using
    A.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self

/-- Second Moore–Penrose equation for matrices: `A⁺ * A * A⁺ = A⁺`. -/
@[simp]
theorem pseudoInverse_mul_self_mul (A : Matrix m n ℝ) :
    pseudoInverse A * A * pseudoInverse A = pseudoInverse A := by
  apply Matrix.toEuclideanLin.injective
  simpa only [Matrix.toLpLin_mul_same, toEuclideanLin_pseudoInverse, LinearMap.comp_assoc] using
    A.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self'

/-- Third Moore–Penrose equation for real matrices: `(A * A⁺)ᵀ = A * A⁺`. -/
theorem transpose_mul_pseudoInverse (A : Matrix m n ℝ) :
    (A * pseudoInverse A)ᵀ = A * pseudoInverse A := by
  have hsymm : (A * pseudoInverse A).toEuclideanLin.IsSymmetric := by
    rw [Matrix.toLpLin_mul_same, toEuclideanLin_pseudoInverse]
    exact A.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp
  exact Matrix.isSymmetric_toEuclideanLin_iff.mp hsymm

/-- Fourth Moore–Penrose equation for real matrices: `(A⁺ * A)ᵀ = A⁺ * A`. -/
theorem transpose_pseudoInverse_mul (A : Matrix m n ℝ) :
    (pseudoInverse A * A)ᵀ = pseudoInverse A * A := by
  have hsymm : (pseudoInverse A * A).toEuclideanLin.IsSymmetric := by
    rw [Matrix.toLpLin_mul_same, toEuclideanLin_pseudoInverse]
    exact A.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp'
  exact Matrix.isSymmetric_toEuclideanLin_iff.mp hsymm

/-- Uniqueness characterization of `pseudoInverse`: any matrix satisfying the four Penrose
equations equals `pseudoInverse A`. -/
theorem eq_pseudoInverse_of_penrose {A : Matrix m n ℝ} {B : Matrix n m ℝ}
    (h₁ : A * B * A = A) (h₂ : B * A * B = B)
    (h₃ : (A * B)ᵀ = A * B) (h₄ : (B * A)ᵀ = B * A) :
    B = pseudoInverse A := by
  have hMP : A.toEuclideanLin.IsMoorePenroseInverse B.toEuclideanLin :=
    Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose h₁ h₂
      (by simpa [Matrix.IsHermitian] using h₃)
      (by simpa [Matrix.IsHermitian] using h₄)
  have heq : B.toEuclideanLin = A.toEuclideanLin.moorePenroseInverse :=
    (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse A.toEuclideanLin).mp hMP
  exact Matrix.toEuclideanLin.injective (heq.trans (toEuclideanLin_pseudoInverse A).symm)

@[simp]
theorem pseudoInverse_zero : pseudoInverse (0 : Matrix m n ℝ) = 0 := by
  symm
  exact eq_pseudoInverse_of_penrose (by simp) (by simp) (by simp) (by simp)

/-- Equivariance of the Moore–Penrose pseudoinverse under bijective row and column reindexing. -/
theorem pseudoInverse_submatrix_equiv {m' n' : Type*} [Fintype m'] [DecidableEq m']
    [Fintype n'] [DecidableEq n'] (A : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    pseudoInverse (A.submatrix e₁ e₂) = (pseudoInverse A).submatrix e₂ e₁ := by
  symm
  refine eq_pseudoInverse_of_penrose ?_ ?_ ?_ ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, mul_pseudoInverse_mul]
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, pseudoInverse_mul_self_mul]
  · rw [Matrix.submatrix_mul_equiv, Matrix.transpose_submatrix, transpose_mul_pseudoInverse]
  · rw [Matrix.submatrix_mul_equiv, Matrix.transpose_submatrix, transpose_pseudoInverse_mul]

/-- The residual projection `1 - A * A⁺` annihilates `Aᵀ` on the left: `Aᵀ * (1 - A * A⁺) = 0`. -/
@[simp]
theorem transpose_mul_one_sub_mul_pseudoInverse (A : Matrix m n ℝ) :
    Aᵀ * (1 - A * pseudoInverse A) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one]
  have h : Aᵀ * (A * pseudoInverse A) = Aᵀ := by
    conv_lhs => rw [← transpose_mul_pseudoInverse A, ← Matrix.transpose_mul, mul_pseudoInverse_mul]
  rw [h, sub_self]

/-- The residual projector `1 - A * A⁺` is symmetric. -/
theorem transpose_one_sub_mul_pseudoInverse (A : Matrix m n ℝ) :
    (1 - A * pseudoInverse A)ᵀ = 1 - A * pseudoInverse A := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, transpose_mul_pseudoInverse]

/-- The residual projector `1 - A * A⁺` is idempotent. -/
theorem one_sub_mul_pseudoInverse_mul_self (A : Matrix m n ℝ) :
    (1 - A * pseudoInverse A) * (1 - A * pseudoInverse A) = 1 - A * pseudoInverse A := by
  have hidem : (A * pseudoInverse A) * (A * pseudoInverse A) = A * pseudoInverse A := by
    rw [← Matrix.mul_assoc, mul_pseudoInverse_mul]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hidem, sub_self, sub_zero]

/-- If `A` has full column rank, `A⁺ * A = 1`. -/
theorem pseudoInverse_mul_self_of_injective {A : Matrix m n ℝ}
    (hA : Function.Injective A.mulVecLin) :
    pseudoInverse A * A = 1 := by
  have hinjE : Function.Injective A.toEuclideanLin := by
    intro u v huv
    have h' : A *ᵥ u.ofLp = A *ᵥ v.ofLp := by
      simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp huv
    exact WithLp.ofLp_injective 2 (hA h')
  apply Matrix.toEuclideanLin.injective
  have hmul : (pseudoInverse A * A).toEuclideanLin =
      A.toEuclideanLin.moorePenroseInverse ∘ₗ A.toEuclideanLin := by
    simp only [Matrix.toLpLin_mul_same, toEuclideanLin_pseudoInverse]
  rw [hmul, A.toEuclideanLin.moorePenroseInverse_comp_of_injective hinjE]
  ext x
  simp

/-- If `A` has full column rank, `pseudoInverse A = (Aᵀ * A)⁻¹ * Aᵀ`. -/
theorem pseudoInverse_eq_inv_gram_mul_transpose {A : Matrix m n ℝ}
    (hA : Function.Injective A.mulVecLin) :
    pseudoInverse A = (Aᵀ * A)⁻¹ * Aᵀ := by
  have hdet : IsUnit (Aᵀ * A).det :=
    isUnit_iff_ne_zero.mpr (det_transpose_mul_self_pos_of_injective hA).ne'
  have hinv_mul : (Aᵀ * A)⁻¹ * (Aᵀ * A) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hsymm_inv : ((Aᵀ * A)⁻¹)ᵀ = (Aᵀ * A)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  symm
  refine eq_pseudoInverse_of_penrose ?_ ?_ ?_ ?_
  · calc
      A * ((Aᵀ * A)⁻¹ * Aᵀ) * A = A * ((Aᵀ * A)⁻¹ * (Aᵀ * A)) := by simp [Matrix.mul_assoc]
      _ = A := by rw [hinv_mul, Matrix.mul_one]
  · calc
      ((Aᵀ * A)⁻¹ * Aᵀ) * A * ((Aᵀ * A)⁻¹ * Aᵀ)
        = ((Aᵀ * A)⁻¹ * (Aᵀ * A)) * ((Aᵀ * A)⁻¹ * Aᵀ) := by simp [Matrix.mul_assoc]
      _ = (Aᵀ * A)⁻¹ * Aᵀ := by rw [hinv_mul, Matrix.one_mul]
  · simp [Matrix.transpose_mul, hsymm_inv, Matrix.mul_assoc]
  · have h4 : ((Aᵀ * A)⁻¹ * Aᵀ) * A = 1 := by
      rw [Matrix.mul_assoc, hinv_mul]
    rw [h4, Matrix.transpose_one]

/-- If `A` has full column rank, the orthogonal projector onto its column space satisfies
`A * A⁺ = A * (Aᵀ * A)⁻¹ * Aᵀ`. -/
theorem mul_pseudoInverse_eq_of_injective {A : Matrix m n ℝ}
    (hA : Function.Injective A.mulVecLin) :
    A * pseudoInverse A = A * (Aᵀ * A)⁻¹ * Aᵀ := by
  rw [pseudoInverse_eq_inv_gram_mul_transpose hA, Matrix.mul_assoc]

/-- Stewart's theoretically optimal CUR middle factor `U⋆ = C⁺ * M * R⁺` minimizing the Frobenius
approximation error `‖C * U * R - M‖` over all middle matrices `U`. -/
noncomputable def optimalMiddleFactor {r k : Type*} [Fintype r] [DecidableEq r]
    [Fintype k] [DecidableEq k] (C : Matrix m k ℝ) (M : Matrix m n ℝ) (R : Matrix r n ℝ) :
    Matrix k r ℝ :=
  pseudoInverse C * M * pseudoInverse R

/-- For any matrices `C`, `M`, `R` and any candidate middle factor `U`, Stewart's choice
`optimalMiddleFactor C M R = C⁺ * M * R⁺` minimizes the squared Frobenius error
`‖C * U * R - M‖ ^ 2`. -/
theorem frobenius_error_optimalMiddleFactor_le {r k : Type*} [Fintype r] [DecidableEq r]
    [Fintype k] [DecidableEq k] (C : Matrix m k ℝ) (M : Matrix m n ℝ) (R : Matrix r n ℝ)
    (U : Matrix k r ℝ) :
    ‖C * optimalMiddleFactor C M R * R - M‖ ^ 2 ≤ ‖C * U * R - M‖ ^ 2 := by
  set U0 := optimalMiddleFactor C M R
  set W := C * (U - U0) * R
  set Z := C * U0 * R - M
  have hsplit : C * U * R - M = W + Z := by
    simp only [W, Z, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hPC : (C * pseudoInverse C) * W = W := by
    simp only [W, ← Matrix.mul_assoc, mul_pseudoInverse_mul]
  have hQR : W * (pseudoInverse R * R) = W := by
    calc
      W * (pseudoInverse R * R) = C * (U - U0) * (R * pseudoInverse R * R) := by
        simp only [W, Matrix.mul_assoc]
      _ = W := by rw [mul_pseudoInverse_mul]
  have horth : (Wᵀ * Z).trace = 0 := by
    have hZ : Z = (C * pseudoInverse C) * M * (pseudoInverse R * R) - M := by
      simp only [Z, U0, optimalMiddleFactor, Matrix.mul_assoc]
    rw [hZ, Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero]
    calc
      (Wᵀ * ((C * pseudoInverse C) * M * (pseudoInverse R * R))).trace
        = (((Wᵀ * (C * pseudoInverse C)) * M) * (pseudoInverse R * R)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((pseudoInverse R * R) * ((Wᵀ * (C * pseudoInverse C)) * M)).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((((C * pseudoInverse C) * W * (pseudoInverse R * R))ᵀ) * M).trace := by
            congr 1
            have h1 : (pseudoInverse R * R) * ((Wᵀ * (C * pseudoInverse C)) * M) =
                ((pseudoInverse R * R)ᵀ * Wᵀ * (C * pseudoInverse C)ᵀ) * M := by
              rw [transpose_pseudoInverse_mul, transpose_mul_pseudoInverse]
              simp only [Matrix.mul_assoc]
            rw [h1]
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Wᵀ * M).trace := by rw [hPC, hQR]
  rw [hsplit, frobenius_norm_sq_add_of_trace_mul_eq_zero W Z horth]
  linarith [sq_nonneg ‖W‖]

end PseudoInverse

section PermHelpers

private lemma permMatrix_mul_matrix {m n : Type*} [Fintype m] [DecidableEq m]
    (σ : Equiv.Perm m) (M : Matrix m n ℝ) :
    σ.permMatrix ℝ * M = M.submatrix σ id := by
  ext i j
  rw [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_eq_single (σ i)]
  · simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro b _ hb
    have hne : σ i ≠ b := hb.symm
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private lemma matrix_mul_permMatrix {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (τ : Equiv.Perm n) :
    M * τ.permMatrix ℝ = M.submatrix id τ.symm := by
  ext i j
  rw [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_eq_single (τ.symm j)]
  · simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro b _ hb
    have hne : τ b ≠ j := fun h ↦ hb (by rw [← h, Equiv.symm_apply_apply])
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

end PermHelpers

section PermutationsAndBlocks

/-- A square matrix `P` is a permutation matrix if it arises from a permutation `σ : Equiv.Perm m`
via `σ.permMatrix ℝ`. -/
def IsPermutationMatrix {m : Type*} [DecidableEq m] (P : Matrix m m ℝ) : Prop :=
  ∃ σ : Equiv.Perm m, P = σ.permMatrix ℝ

/-- Two matrices `N, M : Matrix m n ℝ` are equivalent under row and column permutations (`N ~ M`)
if `N = P * M * Q` for permutation matrices `P` and `Q`. -/
def PermEquivalent {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (N M : Matrix m n ℝ) : Prop :=
  ∃ P : Matrix m m ℝ, ∃ Q : Matrix n n ℝ,
    IsPermutationMatrix P ∧ IsPermutationMatrix Q ∧ N = P * M * Q

section PermEquivAPI

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Characterization of `PermEquivalent` via bijective row and column reindexing `submatrix`. -/
theorem permEquivalent_iff_submatrix {N M : Matrix m n ℝ} :
    PermEquivalent N M ↔ ∃ (σ : Equiv.Perm m) (τ : Equiv.Perm n), N = M.submatrix σ τ := by
  constructor
  · rintro ⟨P, Q, ⟨σ, rfl⟩, ⟨τ, rfl⟩, rfl⟩
    refine ⟨σ, τ.symm, ?_⟩
    rw [permMatrix_mul_matrix, matrix_mul_permMatrix]
    rfl
  · rintro ⟨σ, τ, rfl⟩
    refine ⟨σ.permMatrix ℝ, (τ⁻¹ : Equiv.Perm n).permMatrix ℝ, ⟨σ, rfl⟩, ⟨τ⁻¹, rfl⟩, ?_⟩
    rw [permMatrix_mul_matrix, matrix_mul_permMatrix]
    ext i j
    simp [Equiv.Perm.inv_def]

theorem PermEquivalent.refl (M : Matrix m n ℝ) : PermEquivalent M M :=
  permEquivalent_iff_submatrix.mpr ⟨Equiv.refl m, Equiv.refl n, rfl⟩

theorem PermEquivalent.symm {N M : Matrix m n ℝ} (h : PermEquivalent N M) :
    PermEquivalent M N := by
  obtain ⟨σ, τ, rfl⟩ := permEquivalent_iff_submatrix.mp h
  refine permEquivalent_iff_submatrix.mpr ⟨σ.symm, τ.symm, ?_⟩
  ext i j
  simp

theorem PermEquivalent.trans {L N M : Matrix m n ℝ}
    (h₁ : PermEquivalent L N) (h₂ : PermEquivalent N M) : PermEquivalent L M := by
  obtain ⟨σ₁, τ₁, rfl⟩ := permEquivalent_iff_submatrix.mp h₁
  obtain ⟨σ₂, τ₂, rfl⟩ := permEquivalent_iff_submatrix.mp h₂
  exact permEquivalent_iff_submatrix.mpr ⟨σ₁.trans σ₂, τ₁.trans τ₂, rfl⟩

/-- The Frobenius norm is invariant under row and column permutation equivalence. -/
theorem frobenius_norm_eq_of_permEquivalent {N M : Matrix m n ℝ} (h : PermEquivalent N M) :
    ‖N‖ = ‖M‖ := by
  obtain ⟨σ, τ, rfl⟩ := permEquivalent_iff_submatrix.mp h
  have hsq : ‖M.submatrix σ τ‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
    refine Equiv.sum_comp σ (fun i ↦ ∑ j : n, M i (τ j) ^ 2) |>.trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp τ (fun j ↦ M i j ^ 2)
  nlinarith [norm_nonneg (M.submatrix σ τ), norm_nonneg M]

end PermEquivAPI

/-- The selected intersection block `A = M_{I, J}` for subsets `I` and `J`. -/
def curBlockA {m n : Type*} (M : Matrix m n ℝ) (I : Finset m) (J : Finset n) : Matrix I J ℝ :=
  M.submatrix Subtype.val Subtype.val

@[simp]
theorem curBlockA_apply {m n : Type*} (M : Matrix m n ℝ) (I : Finset m) (J : Finset n)
    (i : I) (j : J) :
    curBlockA M I J i j = M i.1 j.1 := by
  rfl

/-- The off-diagonal selected-row block `B = M_{I, Jᶜ}`. -/
def curBlockB {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (I : Finset m) (J : Finset n) : Matrix I (↑Jᶜ : Type _) ℝ :=
  M.submatrix Subtype.val Subtype.val

@[simp]
theorem curBlockB_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (I : Finset m) (J : Finset n) (i : I) (j : (↑Jᶜ : Type _)) :
    curBlockB M I J i j = M i.1 j.1 := by
  rfl

/-- The off-diagonal selected-column block `C = M_{Iᶜ, J}`. -/
def curBlockC {m n : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m n ℝ) (I : Finset m) (J : Finset n) : Matrix (↑Iᶜ : Type _) J ℝ :=
  M.submatrix Subtype.val Subtype.val

@[simp]
theorem curBlockC_apply {m n : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m n ℝ) (I : Finset m) (J : Finset n) (i : (↑Iᶜ : Type _)) (j : J) :
    curBlockC M I J i j = M i.1 j.1 := by
  rfl

/-- The unselected residual block `D = M_{Iᶜ, Jᶜ}`. -/
def curBlockD {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (I : Finset m) (J : Finset n) :
    Matrix (↑Iᶜ : Type _) (↑Jᶜ : Type _) ℝ :=
  M.submatrix Subtype.val Subtype.val

@[simp]
theorem curBlockD_apply {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (I : Finset m) (J : Finset n)
    (i : (↑Iᶜ : Type _)) (j : (↑Jᶜ : Type _)) :
    curBlockD M I J i j = M i.1 j.1 := by
  rfl

/-- Canonical partition equivalence `(I ⊕ Iᶜ) ≃ m` induced by a finite subset `I : Finset m`. -/
def finsetSumComplEquiv {m : Type*} [Fintype m] [DecidableEq m] (I : Finset m) :
    I ⊕ (↑Iᶜ : Type _) ≃ m where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun x := if hx : x ∈ I then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
  left_inv := by
    rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · simp [hx]
    · simp [Finset.mem_compl.mp hx]
  right_inv x := by
    by_cases hx : x ∈ I <;> simp [hx]

/-- The CUR matrix approximation `M_{:,J} * M_{I,J}⁺ * M_{I,:}` associated with row subset `I` and
column subset `J`. -/
noncomputable def curApprox {m n : Type*} [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℝ) (I : Finset m) (J : Finset n) : Matrix m n ℝ :=
  M.submatrix id (Subtype.val : J → n) *
    pseudoInverse (curBlockA M I J) *
    M.submatrix (Subtype.val : I → m) id

theorem curApprox_def {m n : Type*} [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℝ) (I : Finset m) (J : Finset n) :
    curApprox M I J =
      M.submatrix id (Subtype.val : J → n) *
        pseudoInverse (curBlockA M I J) *
        M.submatrix (Subtype.val : I → m) id := by
  rfl

section CurBlocksAPI

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Under the partition equivalences `I ⊕ Iᶜ ≃ m` and `J ⊕ Jᶜ ≃ n`, a matrix `M` decomposes into
`Matrix.fromBlocks A B C D`. -/
theorem submatrix_finsetSumComplEquiv_eq_fromBlocks (M : Matrix m n ℝ)
    (I : Finset m) (J : Finset n) :
    M.submatrix (finsetSumComplEquiv I) (finsetSumComplEquiv J) =
      Matrix.fromBlocks (curBlockA M I J) (curBlockB M I J)
        (curBlockC M I J) (curBlockD M I J) := by
  ext i j
  rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases j with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rfl

/-- Squared Frobenius norm decomposition along row and column subset partitions `I ⊕ Iᶜ` and
`J ⊕ Jᶜ`. -/
theorem frobenius_norm_sq_eq_blocks (M : Matrix m n ℝ) (I : Finset m) (J : Finset n) :
    ‖M‖ ^ 2 = ‖curBlockA M I J‖ ^ 2 + ‖curBlockB M I J‖ ^ 2 +
      ‖curBlockC M I J‖ ^ 2 + ‖curBlockD M I J‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum]
  rw [← (finsetSumComplEquiv I).sum_comp]
  simp_rw [← (finsetSumComplEquiv J).sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib]
  simp only [finsetSumComplEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
    curBlockA, curBlockB, curBlockC, curBlockD, Matrix.submatrix_apply]
  ring

/-- Deterministic block error formula for the CUR approximation: whenever the intersection block
`A = M_{I,J}` has full column rank, the squared Frobenius error `‖curApprox M I J - M‖ ^ 2` splits
into `‖(1 - A * A⁺) * B‖ ^ 2 + ‖C * A⁺ * B - D‖ ^ 2`. -/
theorem curApprox_frobenius_error_sq (M : Matrix m n ℝ) (I : Finset m) (J : Finset n)
    (hA : Function.Injective (curBlockA M I J).mulVecLin) :
    ‖curApprox M I J - M‖ ^ 2 =
      ‖(1 - curBlockA M I J * pseudoInverse (curBlockA M I J)) * curBlockB M I J‖ ^ 2 +
      ‖curBlockC M I J * pseudoInverse (curBlockA M I J) * curBlockB M I J -
        curBlockD M I J‖ ^ 2 := by
  set E := curApprox M I J - M
  rw [frobenius_norm_sq_eq_blocks E I J]
  have hEA : curBlockA E I J = curBlockA M I J * pseudoInverse (curBlockA M I J) *
      curBlockA M I J - curBlockA M I J := by
    ext i j
    simp only [E, curApprox, curBlockA, Matrix.sub_apply, Matrix.submatrix_apply,
      Matrix.mul_apply, id_eq]
  have hEB : curBlockB E I J = -((1 - curBlockA M I J * pseudoInverse (curBlockA M I J)) *
      curBlockB M I J) := by
    ext i j
    rw [Matrix.sub_mul, Matrix.one_mul]
    simp only [E, curApprox, curBlockA, curBlockB, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
    ring
  have hEC : curBlockC E I J = curBlockC M I J * (pseudoInverse (curBlockA M I J) *
      curBlockA M I J) - curBlockC M I J := by
    ext i j
    rw [← Matrix.mul_assoc]
    simp only [E, curApprox, curBlockA, curBlockC, Matrix.sub_apply, Matrix.submatrix_apply,
      Matrix.mul_apply, id_eq]
  have hED : curBlockD E I J = curBlockC M I J * pseudoInverse (curBlockA M I J) *
      curBlockB M I J - curBlockD M I J := by
    ext i j
    simp only [E, curApprox, curBlockA, curBlockB, curBlockC, curBlockD, Matrix.sub_apply,
      Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
  rw [mul_pseudoInverse_mul, sub_self] at hEA
  rw [pseudoInverse_mul_self_of_injective hA, Matrix.mul_one, sub_self] at hEC
  simp only [hEA, hEB, hEC, hED, norm_zero, norm_neg]
  ring

end CurBlocksAPI

end PermutationsAndBlocks

section CompoundAndCauchyBinet

/-- Squared volume (Gramian determinant) `det (Aᵀ * A)` of a real matrix `A`. -/
def gramDet {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) : ℝ :=
  (Aᵀ * A).det

theorem gramDet_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    gramDet A = (Aᵀ * A).det := by
  rfl

/-- Gram determinant invariance under bijective row and column reindexing. -/
theorem gramDet_submatrix_equiv {m n m' n' : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [Fintype n'] [DecidableEq n'] (A : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    gramDet (A.submatrix e₁ e₂) = gramDet A := by
  have hmul : (A.submatrix e₁ e₂)ᵀ * A.submatrix e₁ e₂ = (Aᵀ * A).submatrix e₂ e₂ := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
    exact e₁.sum_comp (fun i ↦ A i (e₂ j₁) * A i (e₂ j₂))
  rw [gramDet, hmul]
  exact Matrix.det_reindex_self e₂.symm (Aᵀ * A)

/-- The `k`-th order minor `det (M_{I, J})` of `M : Matrix (Fin m) (Fin n) ℝ` indexed by subsets
`I` and `J` of cardinality `k` with their canonical increasing enumerations. -/
def orderedMinor {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin m)) (hI : I.card = k) (J : Finset (Fin n)) (hJ : J.card = k) : ℝ :=
  (M.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det

/-- The `k`-th compound matrix `C_k(M)` of `M : Matrix (Fin m) (Fin n) ℝ`, indexed by `k`-element
row subsets in `powersetCard k univ` and `k`-element column subsets in `powersetCard k univ`, whose
entries are the `k`-th order minors of `M`. -/
def compoundMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Matrix ((Finset.univ : Finset (Fin m)).powersetCard k)
      ((Finset.univ : Finset (Fin n)).powersetCard k) ℝ :=
  Matrix.of fun I J ↦
    orderedMinor M I.1 (Finset.mem_powersetCard.mp I.2).2 J.1 (Finset.mem_powersetCard.mp J.2).2

@[simp]
theorem compoundMatrix_apply {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (I : (Finset.univ : Finset (Fin m)).powersetCard k)
    (J : (Finset.univ : Finset (Fin n)).powersetCard k) :
    compoundMatrix M k I J =
      orderedMinor M I.1 (Finset.mem_powersetCard.mp I.2).2 J.1
        (Finset.mem_powersetCard.mp J.2).2 := by
  rfl

/-- Squared Frobenius norm of the `k`-th compound matrix `C_k(M)` as the sum of Gram determinants
of all `k × k` submatrices of `M`. -/
theorem frobenius_norm_sq_compoundMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    ‖compoundMatrix M k‖ ^ 2 =
      ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          gramDet (M.submatrix (Subtype.val : I → Fin m) (Subtype.val : J → Fin n)) := by
  rw [frobenius_norm_sq_eq_sum]
  rw [← Finset.sum_attach ((Finset.univ : Finset (Fin m)).powersetCard k)]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← Finset.sum_attach ((Finset.univ : Finset (Fin n)).powersetCard k)]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hIk : I.1.card = k := (Finset.mem_powersetCard.mp I.2).2
  have hJk : J.1.card = k := (Finset.mem_powersetCard.mp J.2).2
  simp only [compoundMatrix_apply, orderedMinor]
  have heq := gramDet_submatrix_equiv (M.submatrix (Subtype.val : I.1 → Fin m)
    (Subtype.val : J.1 → Fin n)) (I.1.orderIsoOfFin hIk).toEquiv (J.1.orderIsoOfFin hJk).toEquiv
  have hsub : (M.submatrix (Subtype.val : I.1 → Fin m) (Subtype.val : J.1 → Fin n)).submatrix
      (I.1.orderIsoOfFin hIk).toEquiv (J.1.orderIsoOfFin hJk).toEquiv =
      M.submatrix (I.1.orderEmbOfFin hIk) (J.1.orderEmbOfFin hJk) := rfl
  rw [hsub] at heq
  rw [← heq, gramDet, Matrix.det_mul, Matrix.det_transpose, sq]

private lemma fin_strictMono_eq_id {k : ℕ} (f : Fin k → Fin k) (hf : StrictMono f) :
    f = id := by
  funext x
  have hle : x ≤ f x := hf.id_le x
  let g : Fin k → Fin k := fun y ↦ (f y.rev).rev
  have hg : StrictMono g := fun a b hab ↦ Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab))
  have hrev : x.rev ≤ g x.rev := hg.id_le x.rev
  have hge : f x ≤ x := by
    simpa [g, Fin.rev_rev, Fin.le_rev_iff] using hrev
  exact le_antisymm hge hle

private lemma orderEmbOfFin_univ {k : ℕ} (hk : (Finset.univ : Finset (Fin k)).card = k) :
    ⇑((Finset.univ : Finset (Fin k)).orderEmbOfFin hk) = id :=
  fin_strictMono_eq_id _ ((Finset.univ : Finset (Fin k)).orderEmbOfFin hk).strictMono

/-- **Cauchy–Binet formula**: for `A : Matrix (Fin k) (Fin r) R` and `B : Matrix (Fin r) (Fin k) R`
over any commutative ring `R`, `det (A * B)` equals the sum over all `k`-element subsets `I` of
`Fin r` of `det (A_{:, I}) * det (B_{I, :})`. -/
theorem det_mul_eq_sum_minors {R : Type*} [CommRing R] {r k : ℕ}
    (A : Matrix (Fin k) (Fin r) R) (B : Matrix (Fin r) (Fin k) R) :
    (A * B).det =
      ∑ I : (Finset.univ : Finset (Fin r)).powersetCard k,
        (A.submatrix id (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2)).det *
          (B.submatrix (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2) id).det := by
  have hexpand : (A * B).det =
      ∑ f : Fin k → Fin r, (A.submatrix id f).det * ∏ j : Fin k, B (f j) j := by
    rw [Matrix.det_apply]
    simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.submatrix_apply, id_eq, Finset.prod_mul_distrib, smul_mul_assoc]
  rw [hexpand]
  have hfilter : (∑ f : Fin k → Fin r, (A.submatrix id f).det * ∏ j : Fin k, B (f j) j) =
      ∑ f ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin r) → Prop),
        (A.submatrix id f).det * ∏ j : Fin k, B (f j) j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hfinj ↦ ?_
    have hnot : ¬Function.Injective f := fun hf ↦
      hfinj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
    obtain ⟨j₁, j₂, heq, hne⟩ := Function.not_injective_iff.mp hnot
    have hdet0 : (A.submatrix id f).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun i ↦ by simp [heq])
    rw [hdet0, zero_mul]
  rw [hfilter, ← Finset.sum_coe_sort]
  let Φ : (Finset.univ : Finset (Fin r)).powersetCard k × Equiv.Perm (Fin k) →
      {f : Fin k → Fin r // f ∈ Finset.univ.filter Function.Injective} :=
    fun ⟨I, τ⟩ ↦
      ⟨fun j ↦ I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2 (τ j),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2).injective.comp τ.injective⟩⟩
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · rintro ⟨I₁, τ₁⟩ ⟨I₂, τ₂⟩ hEq
      have hfun : ∀ j, I₁.1.orderEmbOfFin (Finset.mem_powersetCard.mp I₁.2).2 (τ₁ j) =
          I₂.1.orderEmbOfFin (Finset.mem_powersetCard.mp I₂.2).2 (τ₂ j) :=
        congrFun (Subtype.mk.inj hEq)
      have himg : ∀ (I : (Finset.univ : Finset (Fin r)).powersetCard k) (τ : Equiv.Perm (Fin k)),
          Finset.univ.image (fun j ↦
            I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2 (τ j)) = I.1 := by
        intro I τ
        have hinj_comp : Function.Injective (fun j ↦
            I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2 (τ j)) :=
          (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2).injective.comp τ.injective
        have hsub : Finset.univ.image (fun j ↦
            I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2 (τ j)) ⊆ I.1 := by
          intro y hy
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.orderEmbOfFin_mem I.1 _ (τ j)
        have hcard : (Finset.univ.image (fun j ↦
            I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2 (τ j))).card = I.1.card := by
          rw [Finset.card_image_of_injective _ hinj_comp,
            Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp I.2).2]
        exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      have hIeq : I₁ = I₂ := by
        apply Subtype.ext
        rw [← himg I₁ τ₁, ← himg I₂ τ₂]
        congr 1
        funext j
        exact hfun j
      subst hIeq
      have hτ : τ₁ = τ₂ := Equiv.ext fun j ↦
        (I₁.1.orderEmbOfFin (Finset.mem_powersetCard.mp I₁.2).2).injective (hfun j)
      rw [hτ]
    · rintro ⟨f, hf_mem⟩
      have hf : Function.Injective f := (Finset.mem_filter.mp hf_mem).2
      let s : Finset (Fin r) := Finset.univ.image f
      have hs_card : s.card = k := by
        rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
      have hs_mem : s ∈ (Finset.univ : Finset (Fin r)).powersetCard k :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs_card⟩
      let fEquiv : Fin k ≃ s := Equiv.ofBijective
        (fun j ↦ ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩)
        ⟨fun a b hab ↦ hf (Subtype.mk.inj hab), fun ⟨y, hy⟩ ↦ by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨a, rfl⟩⟩
      let eIso : Fin k ≃o s := s.orderIsoOfFin hs_card
      let τ : Equiv.Perm (Fin k) := fEquiv.trans eIso.toEquiv.symm
      refine ⟨(⟨s, hs_mem⟩, τ), Subtype.ext (funext fun j ↦ ?_)⟩
      change (eIso (eIso.symm (fEquiv j))).1 = f j
      rw [OrderIso.apply_symm_apply]
      rfl
  rw [← Fintype.sum_bijective Φ hΦ_bij _
    (fun x : {f : Fin k → Fin r // f ∈ Finset.univ.filter Function.Injective} ↦
      (A.submatrix id x.1).det * ∏ j : Fin k, B (x.1 j) j)
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  set eI := I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2
  calc
    (∑ τ : Equiv.Perm (Fin k),
        (A.submatrix id (fun j ↦ eI (τ j))).det * ∏ j : Fin k, B (eI (τ j)) j)
      = ∑ τ : Equiv.Perm (Fin k),
          (((Equiv.Perm.sign τ : ℤ) : R) * (A.submatrix id eI).det) *
            ∏ j : Fin k, (B.submatrix eI id) (τ j) j := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        have hperm : A.submatrix id (fun j ↦ eI (τ j)) = (A.submatrix id eI).submatrix id τ := rfl
        rw [hperm, Matrix.det_permute']
        rfl
    _ = (A.submatrix id eI).det *
          ∑ τ : Equiv.Perm (Fin k),
            Equiv.Perm.sign τ • ∏ j : Fin k, (B.submatrix eI id) (τ j) j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul]
        ring
    _ = (A.submatrix id eI).det * (B.submatrix eI id).det := by
        rw [← Matrix.det_apply]

/-- For any real matrix `A : Matrix (Fin r) (Fin k) ℝ`, its Gram determinant `det (Aᵀ * A)` equals
the sum of squared `k × k` row minors of `A`. -/
theorem gramDet_eq_sum_row_minors_sq {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ) :
    gramDet A =
      ∑ I : (Finset.univ : Finset (Fin r)).powersetCard k,
        (A.submatrix (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2) id).det ^ 2 := by
  rw [gramDet, det_mul_eq_sum_minors]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have htr : Aᵀ.submatrix id (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2) =
      (A.submatrix (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2) id)ᵀ := rfl
  rw [htr, Matrix.det_transpose, sq]

/-- For any real matrix `A : Matrix (Fin r) (Fin k) ℝ`, its Gram determinant `det (Aᵀ * A)` equals
the squared Frobenius norm of its `k`-th compound matrix `C_k(A)`. -/
theorem gramDet_eq_compoundMatrix_norm_sq {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ) :
    gramDet A = ‖compoundMatrix A k‖ ^ 2 := by
  rw [gramDet_eq_sum_row_minors_sq, frobenius_norm_sq_compoundMatrix]
  rw [← Finset.sum_attach ((Finset.univ : Finset (Fin r)).powersetCard k)]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  let U : Finset (Fin k) := Finset.univ
  have huniv : U.powersetCard k = {U} := by
    simpa only [U, Finset.card_univ, Fintype.card_fin] using Finset.powersetCard_self U
  rw [show (Finset.univ : Finset (Fin k)).powersetCard k = {U} from huniv, Finset.sum_singleton]
  have hIk : I.1.card = k := (Finset.mem_powersetCard.mp I.2).2
  let eU : Fin k ≃ U :=
    { toFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have heq := gramDet_submatrix_equiv
    (A.submatrix (Subtype.val : I.1 → Fin r) (Subtype.val : U → Fin k))
    (I.1.orderIsoOfFin hIk).toEquiv eU
  have hsub : (A.submatrix (Subtype.val : I.1 → Fin r) (Subtype.val : U → Fin k)).submatrix
      (I.1.orderIsoOfFin hIk).toEquiv eU =
      A.submatrix (I.1.orderEmbOfFin hIk) id := rfl
  rw [hsub] at heq
  rw [← heq, gramDet, Matrix.det_mul, Matrix.det_transpose, sq]

/-- **Cauchy–Binet identities** (`prop:cauchy-binet`): for `A ∈ ℝ^{r × k}`,
`Y ∈ ℝ^{r × (k + 1)}`, and `X ∈ ℝ^{(r + 1) × (k + 1)}`, the Gram determinants of `A`, `Y`, and `X`
equal the squared Frobenius norms of `C_k(A)`, `C_{k+1}(Y)`, and `C_{k+1}(X)`. -/
theorem cauchy_binet_identities {r k : ℕ}
    (A : Matrix (Fin r) (Fin k) ℝ)
    (Y : Matrix (Fin r) (Fin (k + 1)) ℝ)
    (X : Matrix (Fin (r + 1)) (Fin (k + 1)) ℝ) :
    gramDet A = ‖compoundMatrix A k‖ ^ 2 ∧
      gramDet Y = ‖compoundMatrix Y (k + 1)‖ ^ 2 ∧
      gramDet X = ‖compoundMatrix X (k + 1)‖ ^ 2 :=
  ⟨gramDet_eq_compoundMatrix_norm_sq A,
    gramDet_eq_compoundMatrix_norm_sq Y,
    gramDet_eq_compoundMatrix_norm_sq X⟩

private lemma orderEmbOfFin_map_castSucc {r m : ℕ} (J : Finset (Fin r)) (hJ : J.card = m)
    (hJ' : (J.map Fin.castSuccEmb).card = m) (j : Fin m) :
    (J.map Fin.castSuccEmb).orderEmbOfFin hJ' j = Fin.castSucc (J.orderEmbOfFin hJ j) := by
  classical
  let f := J.orderEmbOfFin hJ
  let g := (J.map Fin.castSuccEmb).orderEmbOfFin hJ'
  have hmem : ∀ i : Fin m, ∃ l : Fin m, g l = Fin.castSucc (f i) := by
    intro i
    have hi : Fin.castSucc (f i) ∈ (J.map Fin.castSuccEmb : Set (Fin (r + 1))) :=
      Finset.mem_coe.mpr (Finset.mem_map_of_mem Fin.castSuccEmb (Finset.orderEmbOfFin_mem J hJ i))
    have hrange := Finset.range_orderEmbOfFin (J.map Fin.castSuccEmb) hJ'
    have hmem_range : Fin.castSucc (f i) ∈ Set.range g := by
      rw [hrange]
      exact hi
    exact Set.mem_range.mp hmem_range
  let idx : Fin m → Fin m := fun i ↦ Classical.choose (hmem i)
  have hspec : ∀ i : Fin m, g (idx i) = Fin.castSucc (f i) :=
    fun i ↦ Classical.choose_spec (hmem i)
  have hstrict : StrictMono idx := by
    intro a b hab
    have hlt : g (idx a) < g (idx b) := by
      rw [hspec a, hspec b]
      exact Fin.castSucc_lt_castSucc_iff.mpr (f.strictMono hab)
    exact g.strictMono.lt_iff_lt.mp hlt
  have hid : idx = id := fin_strictMono_eq_id idx hstrict
  have h := hspec j
  rw [hid, id_eq] at h
  exact h

/-- **Gram determinant increment when adding a row** (`lem:gram-increment`): for
`X : Matrix (Fin (r + 1)) (Fin (k + 1)) ℝ` and its first `r` rows
`Y = X.submatrix Fin.castSucc id`, `det (Xᵀ * X) - det (Yᵀ * Y)` equals the sum of squared
`(k + 1) × (k + 1)` row minors `det (X_{H, :}) ^ 2` over row subsets `H` not contained in the first
`r` rows. -/
theorem gramDet_increment_first_rows {r k : ℕ}
    (X : Matrix (Fin (r + 1)) (Fin (k + 1)) ℝ) :
    gramDet X - gramDet (X.submatrix Fin.castSucc id) =
      ∑ H ∈ ((Finset.univ : Finset (Fin (r + 1))).powersetCard (k + 1)).attach.filter
          (fun H ↦ ¬H.1 ⊆ Finset.univ.map Fin.castSuccEmb),
        (X.submatrix (H.1.orderEmbOfFin (Finset.mem_powersetCard.mp H.2).2) id).det ^ 2 := by
  rw [gramDet_eq_sum_row_minors_sq X, gramDet_eq_sum_row_minors_sq (X.submatrix Fin.castSucc id)]
  let S := ((Finset.univ : Finset (Fin (r + 1))).powersetCard (k + 1)).attach
  let T := ((Finset.univ : Finset (Fin r)).powersetCard (k + 1)).attach
  have hXsum : (∑ I : (Finset.univ : Finset (Fin (r + 1))).powersetCard (k + 1),
      (X.submatrix (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2) id).det ^ 2) =
      ∑ H ∈ S, (X.submatrix (H.1.orderEmbOfFin (Finset.mem_powersetCard.mp H.2).2) id).det ^ 2 :=
    rfl
  have hYsum : (∑ I : (Finset.univ : Finset (Fin r)).powersetCard (k + 1),
      ((X.submatrix Fin.castSucc id).submatrix
        (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2) id).det ^ 2) =
      ∑ I ∈ T, ((X.submatrix Fin.castSucc id).submatrix
        (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2) id).det ^ 2 :=
    rfl
  rw [hXsum, hYsum, ← Finset.sum_filter_add_sum_filter_not S
    (fun H ↦ H.1 ⊆ Finset.univ.map Fin.castSuccEmb)]
  have hYeq : (∑ I ∈ T,
      ((X.submatrix Fin.castSucc id).submatrix
        (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2) id).det ^ 2) =
      ∑ H ∈ S.filter (fun H ↦ H.1 ⊆ Finset.univ.map Fin.castSuccEmb),
        (X.submatrix (H.1.orderEmbOfFin (Finset.mem_powersetCard.mp H.2).2) id).det ^ 2 := by
    refine Finset.sum_bij
      (fun I _ ↦ ⟨I.1.map Fin.castSuccEmb, by
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_map, (Finset.mem_powersetCard.mp I.2).2]⟩)
      (fun I _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_attach _ _, Finset.map_subset_map.mpr (Finset.subset_univ _)⟩)
      (fun I₁ _ I₂ _ heq ↦ Subtype.ext (Finset.map_inj.mp (Subtype.mk.inj heq)))
      (fun H hH ↦ by
        have hsub : H.1 ⊆ Finset.univ.map Fin.castSuccEmb := (Finset.mem_filter.mp hH).2
        let I0 : Finset (Fin r) := Finset.univ.filter (fun a ↦ Fin.castSucc a ∈ H.1)
        have hmap : I0.map Fin.castSuccEmb = H.1 := by
          ext x
          simp only [I0, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.castSuccEmb_apply]
          refine ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hx ↦ ?_⟩
          obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (hsub hx)
          exact ⟨a, hx, rfl⟩
        have hI0mem : I0 ∈ (Finset.univ : Finset (Fin r)).powersetCard (k + 1) := by
          refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          have hc := congrArg Finset.card hmap
          rw [Finset.card_map, (Finset.mem_powersetCard.mp H.2).2] at hc
          exact hc
        exact ⟨⟨I0, hI0mem⟩, Finset.mem_attach _ _, Subtype.ext hmap⟩)
      (fun I _ ↦ by
        have hIc : I.1.card = k + 1 := (Finset.mem_powersetCard.mp I.2).2
        have hMc : (I.1.map Fin.castSuccEmb).card = k + 1 := by rw [Finset.card_map, hIc]
        congr 2
        ext i j
        simp [orderEmbOfFin_map_castSucc I.1 hIc hMc i])
  rw [hYeq]
  ring

end CompoundAndCauchyBinet

end

end Papers.arxiv_2512_15102
