module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kleyn, "Continuous Group of
   Transformations", arXiv:2510.15925 (v1), https://arxiv.org/abs/2510.15925. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15925.LinearAlgebra
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Pi

/-!
# Matrix Products, Vector Space Types, Matrices of Maps, and Direct Sums (Chapter 3, §§3.7-3.10)

Formalization of Chapter 3, Sections 3.7-3.10 of Aleks Kleyn, *Continuous Group of Transformations*
(`arXiv:2510.15925v1`): `rc` and `cr` matrix products over non-commutative rings, the four vector
space types (`Left`/`Right` × `ColVec`/`RowVec`), `rc` and `cr` compositions of matrices of linear
maps, `A`-linear maps of diagrams of representations, and partial linear map decompositions on
finite direct sums.

## Main declarations

- Section 3.7: `rcProd`, `rcProd_eq_mul`, `rcProd_assoc`, `rcProd_one`, `one_rcProd`,
  `rcProd_transpose`, `crProd`, `crProd_eq_transpose_rcProd`, `crProd_transpose`, `crProd_assoc`,
  `crProd_one`, `one_crProd`, `crProd_eq_rcProd_comm`, `rcProd_ne_crProd_matrix`,
  `crProd_ne_rcProd_swap_quaternion`.
- Section 3.8: `rcSMul`, `crSMul`, `rcSMulRight`, `crSMulRight`, `leftColLinComb`,
  `leftRowLinComb`, `rightColLinComb`, `rightRowLinComb`, `leftColLinComb_eq_crProd`,
  `leftRowLinComb_eq_rcProd`, `rightColLinComb_eq_rcProd`, `rightRowLinComb_eq_crProd`.
- Section 3.9: `rcComp`, `rcCompVec`, `rcCompCol`, `crComp`, `crCompVec`, `crCompRow`,
  `rcComp_assoc`, `crComp_assoc`, `rcCompVec_rcComp`, `crCompVec_crComp`,
  `piLinearMapEquivMatrix`, `piLinearMapEquivMatrix_comp`.
- Section 3.10: `IsALinearMap`, `isALinearMap_of_algebra_semilinear`, `isALinearMap_of_linearMap`,
  `partialLinearMap`, `piLinearMap_eq_sum_partial`, `piLinearMap_partial_unique`,
  `partialLinearMap_comp`, `piLinearMapEquiv`, `directSumPartialLinearMap`,
  `directSum_map_eq_sum_partial`, `directSumLinearMapEquivPi`.

## Source correspondence

- `Linear.2025.English.tex` / `Stmt.Representation.Eq.tex` / `Stmt.Module.Eq.tex`:
  - Section 3.7 (`\ShowText{matrix operations 1}`, `\ShowText{two matrix products}`): `rc` and `cr`
    matrix products, associativity, distributivity, transposes, and non-commutative examples.
  - Section 3.8 (`\ShowText{Vector Space Type 2025}`): `linear combination in module type`.
  - Section 3.9 (`\ShowText{matrix of maps 09 2025}`): `RCcirc` and `CRcirc` products on matrices
    of linear maps and vector/column/row evaluations.
  - Section 3.10 (`\ShowText{Linear Map of A-Vector Space}`): `linear map A module`,
    `map of direct sum of modules`.

-/

@[expose] public section

namespace Papers.arxiv_2510_15925

open Matrix
open scoped DirectSum

/-! ### Section 3.7: Matrix Operations (`rc`-product and `cr`-product) -/

section MatrixProducts

/-- Row-over-column (`rc`) product of matrices `A : Matrix m k α` and `B : Matrix k n α`,
with entry `(rcProd A B) i j = ∑ p : k, A i p * B p j`. -/
def rcProd {α m k n : Type*} [Fintype k] [Mul α] [AddCommMonoid α]
    (A : Matrix m k α) (B : Matrix k n α) : Matrix m n α :=
  Matrix.of fun i j ↦ ∑ p : k, A i p * B p j

@[simp, grind =]
theorem rcProd_apply {α m k n : Type*} [Fintype k] [Mul α] [AddCommMonoid α]
    (A : Matrix m k α) (B : Matrix k n α) (i : m) (j : n) :
    rcProd A B i j = ∑ p : k, A i p * B p j := rfl

/-- `rcProd` coincides with Mathlib's matrix multiplication `A * B`. -/
theorem rcProd_eq_mul {α m k n : Type*} [Fintype k] [Mul α] [AddCommMonoid α]
    (A : Matrix m k α) (B : Matrix k n α) : rcProd A B = A * B := by
  ext i j; simp [Matrix.mul_apply]

/-- Associativity of `rcProd` over any non-unital associative semiring. -/
theorem rcProd_assoc {α m k₁ k₂ n : Type*} [Fintype k₁] [Fintype k₂] [NonUnitalSemiring α]
    (A : Matrix m k₁ α) (B : Matrix k₁ k₂ α) (C : Matrix k₂ n α) :
    rcProd (rcProd A B) C = rcProd A (rcProd B C) := by
  ext i j
  simp only [rcProd_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Left distributivity of `rcProd` over matrix addition. -/
theorem rcProd_add {α m k n : Type*} [Fintype k] [NonUnitalNonAssocSemiring α]
    (A : Matrix m k α) (B₁ B₂ : Matrix k n α) :
    rcProd A (B₁ + B₂) = rcProd A B₁ + rcProd A B₂ := by
  ext i j; simp [mul_add, Finset.sum_add_distrib]

/-- Right distributivity of `rcProd` over matrix addition. -/
theorem add_rcProd {α m k n : Type*} [Fintype k] [NonUnitalNonAssocSemiring α]
    (A₁ A₂ : Matrix m k α) (B : Matrix k n α) :
    rcProd (A₁ + A₂) B = rcProd A₁ B + rcProd A₂ B := by
  ext i j; simp [add_mul, Finset.sum_add_distrib]

/-- Right scalar compatibility for `rcProd`. -/
theorem rcProd_smul {R α m k n : Type*} [Fintype k] [Monoid R] [Mul α] [AddCommMonoid α]
    [DistribMulAction R α] [SMulCommClass R α α] (r : R) (A : Matrix m k α) (B : Matrix k n α) :
    rcProd A (r • B) = r • rcProd A B := by
  ext i j; simp [mul_smul_comm, Finset.smul_sum]

/-- Left scalar compatibility for `rcProd`. -/
theorem smul_rcProd {R α m k n : Type*} [Fintype k] [Monoid R] [Mul α] [AddCommMonoid α]
    [DistribMulAction R α] [IsScalarTower R α α] (r : R) (A : Matrix m k α) (B : Matrix k n α) :
    rcProd (r • A) B = r • rcProd A B := by
  ext i j; simp [smul_mul_assoc, Finset.smul_sum]

/-- Right identity law for `rcProd`. -/
theorem rcProd_one {α m n : Type*} [Fintype n] [DecidableEq n] [Semiring α]
    (A : Matrix m n α) : rcProd A (1 : Matrix n n α) = A := by
  rw [rcProd_eq_mul, Matrix.mul_one]

/-- Left identity law for `rcProd`. -/
theorem one_rcProd {α m n : Type*} [Fintype m] [DecidableEq m] [Semiring α]
    (A : Matrix m n α) : rcProd (1 : Matrix m m α) A = A := by
  rw [rcProd_eq_mul, Matrix.one_mul]

/-- Column-over-row (`cr`) product of `A : Matrix k m α` and `B : Matrix n k α`.
Matching Kleyn's `cr-product, matrices` (`PMatrix a m p ⋆_cr PMatrix b p n`),
the output has `n` rows (`j : n`) and `m` columns (`i : m`), with entry
`(crProd A B) j i = ∑ p : k, A p i * B j p` (`a^p_i * b^j_p`). -/
def crProd {α m k n : Type*} [Fintype k] [Mul α] [AddCommMonoid α]
    (A : Matrix k m α) (B : Matrix n k α) : Matrix n m α :=
  Matrix.of fun j i ↦ ∑ p : k, A p i * B j p

@[simp, grind =]
theorem crProd_apply {α m k n : Type*} [Fintype k] [Mul α] [AddCommMonoid α]
    (A : Matrix k m α) (B : Matrix n k α) (j : n) (i : m) :
    crProd A B j i = ∑ p : k, A p i * B j p := rfl

/-- Representation of `crProd` via `rcProd` and transpose: `crProd A B = (rcProd Aᵀ Bᵀ)ᵀ`. -/
theorem crProd_eq_transpose_rcProd {α m k n : Type*} [Fintype k] [Mul α] [AddCommMonoid α]
    (A : Matrix k m α) (B : Matrix n k α) : crProd A B = (rcProd Aᵀ Bᵀ)ᵀ := by
  ext j i; rfl

/-- Transpose of `rcProd` (`rc transpose`): `(rcProd A B)ᵀ = crProd Aᵀ Bᵀ`. -/
theorem rcProd_transpose {α m k n : Type*} [Fintype k] [Mul α] [AddCommMonoid α]
    (A : Matrix m k α) (B : Matrix k n α) : (rcProd A B)ᵀ = crProd Aᵀ Bᵀ := by
  ext j i; rfl

/-- Transpose of `crProd` (`cr transpose`): `(crProd A B)ᵀ = rcProd Aᵀ Bᵀ`. -/
theorem crProd_transpose {α m k n : Type*} [Fintype k] [Mul α] [AddCommMonoid α]
    (A : Matrix k m α) (B : Matrix n k α) : (crProd A B)ᵀ = rcProd Aᵀ Bᵀ := by
  ext i j; rfl

/-- Associativity of `crProd` over any non-unital associative semiring. -/
theorem crProd_assoc {α m k₁ k₂ n : Type*} [Fintype k₁] [Fintype k₂] [NonUnitalSemiring α]
    (A : Matrix k₁ m α) (B : Matrix k₂ k₁ α) (C : Matrix n k₂ α) :
    crProd (crProd A B) C = crProd A (crProd B C) := by
  ext l i
  simp only [crProd_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Left distributivity of `crProd` over matrix addition. -/
theorem crProd_add {α m k n : Type*} [Fintype k] [NonUnitalNonAssocSemiring α]
    (A : Matrix k m α) (B₁ B₂ : Matrix n k α) :
    crProd A (B₁ + B₂) = crProd A B₁ + crProd A B₂ := by
  ext j i; simp [mul_add, Finset.sum_add_distrib]

/-- Right distributivity of `crProd` over matrix addition. -/
theorem add_crProd {α m k n : Type*} [Fintype k] [NonUnitalNonAssocSemiring α]
    (A₁ A₂ : Matrix k m α) (B : Matrix n k α) :
    crProd (A₁ + A₂) B = crProd A₁ B + crProd A₂ B := by
  ext j i; simp [add_mul, Finset.sum_add_distrib]

/-- Right scalar compatibility for `crProd`. -/
theorem crProd_smul {R α m k n : Type*} [Fintype k] [Monoid R] [Mul α] [AddCommMonoid α]
    [DistribMulAction R α] [SMulCommClass R α α] (r : R) (A : Matrix k m α) (B : Matrix n k α) :
    crProd A (r • B) = r • crProd A B := by
  ext j i; simp [mul_smul_comm, Finset.smul_sum]

/-- Left scalar compatibility for `crProd`. -/
theorem smul_crProd {R α m k n : Type*} [Fintype k] [Monoid R] [Mul α] [AddCommMonoid α]
    [DistribMulAction R α] [IsScalarTower R α α] (r : R) (A : Matrix k m α) (B : Matrix n k α) :
    crProd (r • A) B = r • crProd A B := by
  ext j i; simp [smul_mul_assoc, Finset.smul_sum]

/-- Right identity law for `crProd`. -/
theorem crProd_one {α m k : Type*} [Fintype k] [DecidableEq k] [Semiring α]
    (A : Matrix k m α) : crProd A (1 : Matrix k k α) = A := by
  ext j i
  simp [crProd_apply, Matrix.one_apply]

/-- Left identity law for `crProd`. -/
theorem one_crProd {α k n : Type*} [Fintype k] [DecidableEq k] [Semiring α]
    (B : Matrix n k α) : crProd (1 : Matrix k k α) B = B := by
  ext j i
  simp [crProd_apply, Matrix.one_apply]

/-- Over a commutative semiring, `crProd A B` reduces to the reversed `rcProd B A`. -/
theorem crProd_eq_rcProd_comm {α m k n : Type*} [Fintype k] [CommSemiring α]
    (A : Matrix k m α) (B : Matrix n k α) : crProd A B = rcProd B A := by
  ext j i; simp [crProd_apply, rcProd_apply, mul_comm]

/-- Even over `ℚ`, `rcProd` and `crProd` of square matrices in the same order differ. -/
theorem rcProd_ne_crProd_matrix :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]
    rcProd A B ≠ crProd A B := by
  intro A B h
  have h00 := congrArg (fun M ↦ M 0 0) h
  simp [A, B, rcProd_apply, crProd_apply, Fin.sum_univ_two] at h00

/-- Over the non-commutative quaternion ring `ℍ[ℚ]`, `crProd A B ≠ rcProd B A`. -/
theorem crProd_ne_rcProd_swap_quaternion :
    let qi : Quaternion ℚ := ⟨0, 1, 0, 0⟩
    let qj : Quaternion ℚ := ⟨0, 0, 1, 0⟩
    let A : Matrix (Fin 2) (Fin 2) (Quaternion ℚ) := !![qi, 0; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) (Quaternion ℚ) := !![qj, 0; 0, 0]
    crProd A B ≠ rcProd B A := by
  intro qi qj A B h
  have h00 := congrArg (fun M ↦ (M 0 0).imK) h
  simp [qi, qj, A, B, crProd_apply, rcProd_apply, Fin.sum_univ_two] at h00
  norm_num at h00

end MatrixProducts

/-! ### Section 3.8: Vector Space Types and Matrix Linear Combinations -/

section VectorSpaceTypes

/-- Left-action `rc` matrix product of a scalar matrix `C : Matrix m k A` and a vector matrix
`X : Matrix k n V`. -/
def rcSMul {A V m k n : Type*} [Fintype k] [SMul A V] [AddCommMonoid V]
    (C : Matrix m k A) (X : Matrix k n V) : Matrix m n V :=
  Matrix.of fun i j ↦ ∑ p : k, C i p • X p j

/-- Left-action `cr` matrix product of a scalar matrix `C : Matrix k m A` and a vector matrix
`X : Matrix n k V`. -/
def crSMul {A V m k n : Type*} [Fintype k] [SMul A V] [AddCommMonoid V]
    (C : Matrix k m A) (X : Matrix n k V) : Matrix n m V :=
  Matrix.of fun j i ↦ ∑ p : k, C p i • X j p

/-- Right-action `rc` matrix product of a vector matrix `X : Matrix m k V` and a scalar matrix
`C : Matrix k n A` (`X i p ◁ C p j`). -/
def rcSMulRight {A V m k n : Type*} [Fintype k] [SMul Aᵐᵒᵖ V] [AddCommMonoid V]
    (X : Matrix m k V) (C : Matrix k n A) : Matrix m n V :=
  Matrix.of fun i j ↦ ∑ p : k, MulOpposite.op (C p j) • X i p

/-- Right-action `cr` matrix product of a vector matrix `X : Matrix k m V` and a scalar matrix
`C : Matrix n k A` (`X p i ◁ C j p`). -/
def crSMulRight {A V m k n : Type*} [Fintype k] [SMul Aᵐᵒᵖ V] [AddCommMonoid V]
    (X : Matrix k m V) (C : Matrix n k A) : Matrix n m V :=
  Matrix.of fun j i ↦ ∑ p : k, MulOpposite.op (C j p) • X p i

/-- Theorem (`linear combination in module type`, left-column): for a left `A`-module `V`,
a column of scalars `c : ColVec n A` and a row of vectors `e : RowVec n V` satisfy
`(crSMul c e) 0 0 = ∑ i, c i 0 • e 0 i`. -/
theorem leftColLinComb {A V : Type*} [SMul A V] [AddCommMonoid V] {n : ℕ}
    (c : ColVec n A) (e : RowVec n V) :
    crSMul c e 0 0 = ∑ i : Fin n, c i 0 • e 0 i := rfl

/-- Theorem (`linear combination in module type`, left-row): for a left `A`-module `V`,
a row of scalars `c : RowVec n A` and a column of vectors `e : ColVec n V` satisfy
`(rcSMul c e) 0 0 = ∑ i, c 0 i • e i 0`. -/
theorem leftRowLinComb {A V : Type*} [SMul A V] [AddCommMonoid V] {n : ℕ}
    (c : RowVec n A) (e : ColVec n V) :
    rcSMul c e 0 0 = ∑ i : Fin n, c 0 i • e i 0 := rfl

/-- Theorem (`linear combination in module type`, right-column): for a right `A`-module `V`,
a row of vectors `e : RowVec n V` and a column of scalars `c : ColVec n A` satisfy
`(rcSMulRight e c) 0 0 = ∑ i, MulOpposite.op (c i 0) • e 0 i`. -/
theorem rightColLinComb {A V : Type*} [SMul Aᵐᵒᵖ V] [AddCommMonoid V] {n : ℕ}
    (e : RowVec n V) (c : ColVec n A) :
    rcSMulRight e c 0 0 = ∑ i : Fin n, MulOpposite.op (c i 0) • e 0 i := rfl

/-- Theorem (`linear combination in module type`, right-row): for a right `A`-module `V`,
a column of vectors `e : ColVec n V` and a row of scalars `c : RowVec n A` satisfy
`(crSMulRight e c) 0 0 = ∑ i, MulOpposite.op (c 0 i) • e i 0`. -/
theorem rightRowLinComb {A V : Type*} [SMul Aᵐᵒᵖ V] [AddCommMonoid V] {n : ℕ}
    (e : ColVec n V) (c : RowVec n A) :
    crSMulRight e c 0 0 = ∑ i : Fin n, MulOpposite.op (c 0 i) • e i 0 := rfl

/-- Specialization of `leftColLinComb` to `V = A` (`crProd` of `ColVec` and `RowVec`). -/
theorem leftColLinComb_eq_crProd {A : Type*} [Mul A] [AddCommMonoid A] {n : ℕ}
    (c : ColVec n A) (e : RowVec n A) :
    crSMul c e = crProd c e := rfl

/-- Specialization of `leftRowLinComb` to `V = A` (`rcProd` of `RowVec` and `ColVec`). -/
theorem leftRowLinComb_eq_rcProd {A : Type*} [Mul A] [AddCommMonoid A] {n : ℕ}
    (c : RowVec n A) (e : ColVec n A) :
    rcSMul c e = rcProd c e := rfl

/-- Specialization of `rightColLinComb` to `V = A` viewed as a right `A`-module via `Aᵐᵒᵖ`:
`(rcSMulRight e c) 0 0 = (rcProd e c) 0 0`. -/
theorem rightColLinComb_eq_rcProd {A : Type*} [Semiring A] {n : ℕ}
    (e : RowVec n A) (c : ColVec n A) :
    rcSMulRight e c 0 0 = rcProd e c 0 0 := by
  simp [rcSMulRight, rcProd_apply]

/-- Specialization of `rightRowLinComb` to `V = A` viewed as a right `A`-module via `Aᵐᵒᵖ`:
`(crSMulRight e c) 0 0 = (crProd e c) 0 0`. -/
theorem rightRowLinComb_eq_crProd {A : Type*} [Semiring A] {n : ℕ}
    (e : ColVec n A) (c : RowVec n A) :
    crSMulRight e c 0 0 = crProd e c 0 0 := by
  simp [crSMulRight, crProd_apply]

/-- Coordinate recovery in the column module type `ColVec m A`: `colVecLinearEquiv` translates
`crSMul c e 0 0` into `∑ i, c i 0 • e 0 i`. -/
theorem colVec_linComb_apply {A : Type*} [Semiring A] {n m : ℕ}
    (c : ColVec n A) (e : RowVec n (ColVec m A)) (k : Fin m) :
    colVecLinearEquiv A A m (crSMul c e 0 0) k = ∑ i : Fin n, c i 0 * (e 0 i) k 0 := by
  rw [leftColLinComb, map_sum]
  simp [colVecLinearEquiv_apply]

/-- Coordinate recovery in the row module type `RowVec m A`: `rowVecLinearEquiv` translates
`rcSMul c e 0 0` into `∑ i, c 0 i * (e i 0) 0 k`. -/
theorem rowVec_linComb_apply {A : Type*} [Semiring A] {n m : ℕ}
    (c : RowVec n A) (e : ColVec n (RowVec m A)) (k : Fin m) :
    rowVecLinearEquiv A A m (rcSMul c e 0 0) k = ∑ i : Fin n, c 0 i * (e i 0) 0 k := by
  rw [leftRowLinComb, map_sum]
  simp [rowVecLinearEquiv_apply]

end VectorSpaceTypes

/-! ### Section 3.9: Matrices of Linear Maps (`RCcirc` and `CRcirc`) -/

section MatrixOfMaps

/-- `rc`-composition product (`RCo product`) of matrices of `R`-linear maps:
`(rcComp f g) i j = ∑ p : k, (f i p).comp (g p j)`. -/
def rcComp {R m k n : Type*} [Semiring R] [Fintype k] {U V W : Type*}
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W] [Module R U] [Module R V] [Module R W]
    (f : Matrix m k (W →ₗ[R] U)) (g : Matrix k n (V →ₗ[R] W)) : Matrix m n (V →ₗ[R] U) :=
  Matrix.of fun i j ↦ ∑ p : k, (f i p).comp (g p j)

@[simp, grind =]
theorem rcComp_apply {R m k n : Type*} [Semiring R] [Fintype k] {U V W : Type*}
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W] [Module R U] [Module R V] [Module R W]
    (f : Matrix m k (W →ₗ[R] U)) (g : Matrix k n (V →ₗ[R] W)) (i : m) (j : n) :
    rcComp f g i j = ∑ p : k, (f i p).comp (g p j) := rfl

/-- Application of a matrix of linear maps `f : Matrix m k (V →ₗ[R] W)` to a vector
`v : k → V` (`RCo product A`). -/
def rcCompVec {R m k : Type*} [Semiring R] [Fintype k] {V W : Type*}
    [AddCommMonoid V] [AddCommMonoid W] [Module R V] [Module R W]
    (f : Matrix m k (V →ₗ[R] W)) (v : k → V) : m → W :=
  fun i ↦ ∑ p : k, f i p (v p)

@[simp, grind =]
theorem rcCompVec_apply {R m k : Type*} [Semiring R] [Fintype k] {V W : Type*}
    [AddCommMonoid V] [AddCommMonoid W] [Module R V] [Module R W]
    (f : Matrix m k (V →ₗ[R] W)) (v : k → V) (i : m) :
    rcCompVec f v i = ∑ p : k, f i p (v p) := rfl

/-- Column-matrix application `rcCompCol f v` for `v : ColVec k V`. -/
def rcCompCol {R : Type*} {m k : ℕ} [Semiring R] {V W : Type*}
    [AddCommMonoid V] [AddCommMonoid W] [Module R V] [Module R W]
    (f : Matrix (Fin m) (Fin k) (V →ₗ[R] W)) (v : ColVec k V) : ColVec m W :=
  Matrix.of fun i _ ↦ ∑ p : Fin k, f i p (v p 0)

@[simp, grind =]
theorem rcCompCol_apply {R : Type*} {m k : ℕ} [Semiring R] {V W : Type*}
    [AddCommMonoid V] [AddCommMonoid W] [Module R V] [Module R W]
    (f : Matrix (Fin m) (Fin k) (V →ₗ[R] W)) (v : ColVec k V) (i : Fin m) :
    rcCompCol f v i 0 = ∑ p : Fin k, f i p (v p 0) := rfl

/-- `cr`-composition product (`CRo product`) of matrices of `R`-linear maps:
`(crComp f g) i j = ∑ p : k, (f p j).comp (g i p)`. -/
def crComp {R m k n : Type*} [Semiring R] [Fintype k] {U V W : Type*}
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W] [Module R U] [Module R V] [Module R W]
    (f : Matrix k n (W →ₗ[R] U)) (g : Matrix m k (V →ₗ[R] W)) : Matrix m n (V →ₗ[R] U) :=
  Matrix.of fun i j ↦ ∑ p : k, (f p j).comp (g i p)

@[simp, grind =]
theorem crComp_apply {R m k n : Type*} [Semiring R] [Fintype k] {U V W : Type*}
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W] [Module R U] [Module R V] [Module R W]
    (f : Matrix k n (W →ₗ[R] U)) (g : Matrix m k (V →ₗ[R] W)) (i : m) (j : n) :
    crComp f g i j = ∑ p : k, (f p j).comp (g i p) := rfl

/-- Application of `f : Matrix k n (V →ₗ[R] W)` to a vector `v : k → V` (`CRo product A`). -/
def crCompVec {R k n : Type*} [Semiring R] [Fintype k] {V W : Type*}
    [AddCommMonoid V] [AddCommMonoid W] [Module R V] [Module R W]
    (f : Matrix k n (V →ₗ[R] W)) (v : k → V) : n → W :=
  fun j ↦ ∑ p : k, f p j (v p)

@[simp, grind =]
theorem crCompVec_apply {R k n : Type*} [Semiring R] [Fintype k] {V W : Type*}
    [AddCommMonoid V] [AddCommMonoid W] [Module R V] [Module R W]
    (f : Matrix k n (V →ₗ[R] W)) (v : k → V) (j : n) :
    crCompVec f v j = ∑ p : k, f p j (v p) := rfl

/-- Row-matrix application `crCompRow f v` for `v : RowVec k V`. -/
def crCompRow {R : Type*} {k n : ℕ} [Semiring R] {V W : Type*}
    [AddCommMonoid V] [AddCommMonoid W] [Module R V] [Module R W]
    (f : Matrix (Fin k) (Fin n) (V →ₗ[R] W)) (v : RowVec k V) : RowVec n W :=
  Matrix.of fun _ j ↦ ∑ p : Fin k, f p j (v 0 p)

@[simp, grind =]
theorem crCompRow_apply {R : Type*} {k n : ℕ} [Semiring R] {V W : Type*}
    [AddCommMonoid V] [AddCommMonoid W] [Module R V] [Module R W]
    (f : Matrix (Fin k) (Fin n) (V →ₗ[R] W)) (v : RowVec k V) (j : Fin n) :
    crCompRow f v 0 j = ∑ p : Fin k, f p j (v 0 p) := rfl

/-- Associativity of `rcComp`. -/
theorem rcComp_assoc {R m k₁ k₂ n : Type*} [Semiring R] [Fintype k₁] [Fintype k₂]
    {T U V W : Type*} [AddCommMonoid T] [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
    [Module R T] [Module R U] [Module R V] [Module R W]
    (f : Matrix m k₁ (U →ₗ[R] T)) (g : Matrix k₁ k₂ (W →ₗ[R] U)) (h : Matrix k₂ n (V →ₗ[R] W)) :
    rcComp (rcComp f g) h = rcComp f (rcComp g h) := by
  ext i j x
  simp only [rcComp_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  exact Finset.sum_comm

/-- Associativity of `crComp`. -/
theorem crComp_assoc {R m k₁ k₂ n : Type*} [Semiring R] [Fintype k₁] [Fintype k₂]
    {T U V W : Type*} [AddCommMonoid T] [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
    [Module R T] [Module R U] [Module R V] [Module R W]
    (f : Matrix k₂ n (U →ₗ[R] T)) (g : Matrix k₁ k₂ (W →ₗ[R] U)) (h : Matrix m k₁ (V →ₗ[R] W)) :
    crComp (crComp f g) h = crComp f (crComp g h) := by
  ext i j x
  simp only [crComp_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  exact Finset.sum_comm

/-- Left distributivity of `rcComp` over addition. -/
theorem rcComp_add {R m k n : Type*} [Semiring R] [Fintype k] {U V W : Type*}
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W] [Module R U] [Module R V] [Module R W]
    (f : Matrix m k (W →ₗ[R] U)) (g₁ g₂ : Matrix k n (V →ₗ[R] W)) :
    rcComp f (g₁ + g₂) = rcComp f g₁ + rcComp f g₂ := by
  ext i j x; simp [Finset.sum_add_distrib]

/-- Right distributivity of `rcComp` over addition. -/
theorem add_rcComp {R m k n : Type*} [Semiring R] [Fintype k] {U V W : Type*}
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W] [Module R U] [Module R V] [Module R W]
    (f₁ f₂ : Matrix m k (W →ₗ[R] U)) (g : Matrix k n (V →ₗ[R] W)) :
    rcComp (f₁ + f₂) g = rcComp f₁ g + rcComp f₂ g := by
  ext i j x; simp [Finset.sum_add_distrib]

/-- Left distributivity of `crComp` over addition. -/
theorem crComp_add {R m k n : Type*} [Semiring R] [Fintype k] {U V W : Type*}
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W] [Module R U] [Module R V] [Module R W]
    (f : Matrix k n (W →ₗ[R] U)) (g₁ g₂ : Matrix m k (V →ₗ[R] W)) :
    crComp f (g₁ + g₂) = crComp f g₁ + crComp f g₂ := by
  ext i j x; simp [Finset.sum_add_distrib]

/-- Right distributivity of `crComp` over addition. -/
theorem add_crComp {R m k n : Type*} [Semiring R] [Fintype k] {U V W : Type*}
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W] [Module R U] [Module R V] [Module R W]
    (f₁ f₂ : Matrix k n (W →ₗ[R] U)) (g : Matrix m k (V →ₗ[R] W)) :
    crComp (f₁ + f₂) g = crComp f₁ g + crComp f₂ g := by
  ext i j x; simp [Finset.sum_add_distrib]

/-- Scalar compatibility on the left for `rcComp`. -/
theorem smul_rcComp {D m k n : Type*} [CommSemiring D] [Fintype k] {U V W : Type*}
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W] [Module D U] [Module D V] [Module D W]
    (d : D) (f : Matrix m k (W →ₗ[D] U)) (g : Matrix k n (V →ₗ[D] W)) :
    rcComp (d • f) g = d • rcComp f g := by
  ext i j x; simp [Finset.smul_sum]

/-- Scalar compatibility on the right for `rcComp`. -/
theorem rcComp_smul {D m k n : Type*} [CommSemiring D] [Fintype k] {U V W : Type*}
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W] [Module D U] [Module D V] [Module D W]
    (d : D) (f : Matrix m k (W →ₗ[D] U)) (g : Matrix k n (V →ₗ[D] W)) :
    rcComp f (d • g) = d • rcComp f g := by
  ext i j x; simp [Finset.smul_sum]

/-- Scalar compatibility on the left for `crComp`. -/
theorem smul_crComp {D m k n : Type*} [CommSemiring D] [Fintype k] {U V W : Type*}
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W] [Module D U] [Module D V] [Module D W]
    (d : D) (f : Matrix k n (W →ₗ[D] U)) (g : Matrix m k (V →ₗ[D] W)) :
    crComp (d • f) g = d • crComp f g := by
  ext i j x; simp [Finset.smul_sum]

/-- Scalar compatibility on the right for `crComp`. -/
theorem crComp_smul {D m k n : Type*} [CommSemiring D] [Fintype k] {U V W : Type*}
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W] [Module D U] [Module D V] [Module D W]
    (d : D) (f : Matrix k n (W →ₗ[D] U)) (g : Matrix m k (V →ₗ[D] W)) :
    crComp f (d • g) = d • crComp f g := by
  ext i j x; simp [Finset.smul_sum]

/-- Action compatibility for `rcCompVec`:
`rcCompVec (rcComp f g) v = rcCompVec f (rcCompVec g v)`. -/
theorem rcCompVec_rcComp {R m k n : Type*} [Semiring R] [Fintype k] [Fintype n] {U V W : Type*}
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W] [Module R U] [Module R V] [Module R W]
    (f : Matrix m k (W →ₗ[R] U)) (g : Matrix k n (V →ₗ[R] W)) (v : n → V) :
    rcCompVec (rcComp f g) v = rcCompVec f (rcCompVec g v) := by
  ext i
  simp only [rcCompVec_apply, rcComp_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  exact Finset.sum_comm

/-- Action compatibility for `rcCompCol`:
`rcCompCol (rcComp f g) v = rcCompCol f (rcCompCol g v)`. -/
theorem rcCompCol_rcComp {R : Type*} {m k n : ℕ} [Semiring R] {U V W : Type*}
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W] [Module R U] [Module R V] [Module R W]
    (f : Matrix (Fin m) (Fin k) (W →ₗ[R] U)) (g : Matrix (Fin k) (Fin n) (V →ₗ[R] W))
    (v : ColVec n V) :
    rcCompCol (rcComp f g) v = rcCompCol f (rcCompCol g v) := by
  ext i j; fin_cases j
  change rcCompCol (rcComp f g) v i 0 = rcCompCol f (rcCompCol g v) i 0
  simp only [rcCompCol_apply, rcComp_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  exact Finset.sum_comm

/-- Action compatibility for `crCompVec`:
`crCompVec (crComp f g) v = crCompVec f (crCompVec g v)`. -/
theorem crCompVec_crComp {R m k n : Type*} [Semiring R] [Fintype m] [Fintype k] {U V W : Type*}
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W] [Module R U] [Module R V] [Module R W]
    (f : Matrix k n (W →ₗ[R] U)) (g : Matrix m k (V →ₗ[R] W)) (v : m → V) :
    crCompVec (crComp f g) v = crCompVec f (crCompVec g v) := by
  ext j
  simp only [crCompVec_apply, crComp_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  exact Finset.sum_comm

/-- Action compatibility for `crCompRow`:
`crCompRow (crComp f g) v = crCompRow f (crCompRow g v)`. -/
theorem crCompRow_crComp {R : Type*} {m k n : ℕ} [Semiring R] {U V W : Type*}
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W] [Module R U] [Module R V] [Module R W]
    (f : Matrix (Fin k) (Fin n) (W →ₗ[R] U)) (g : Matrix (Fin m) (Fin k) (V →ₗ[R] W))
    (v : RowVec m V) :
    crCompRow (crComp f g) v = crCompRow f (crCompRow g v) := by
  ext i j; fin_cases i
  change crCompRow (crComp f g) v 0 j = crCompRow f (crCompRow g v) 0 j
  simp only [crCompRow_apply, crComp_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  exact Finset.sum_comm

/-- `D`-linear equivalence identifying linear maps `(ι₁ → V) →ₗ[D] (ι₂ → W)` with
`Matrix ι₂ ι₁ (V →ₗ[D] W)`. -/
def piLinearMapEquivMatrix {D ι₁ ι₂ V W : Type*} [CommSemiring D] [Fintype ι₁] [DecidableEq ι₁]
    [AddCommMonoid V] [AddCommMonoid W] [Module D V] [Module D W] :
    ((ι₁ → V) →ₗ[D] (ι₂ → W)) ≃ₗ[D] Matrix ι₂ ι₁ (V →ₗ[D] W) where
  toFun F := Matrix.of fun i j ↦ (LinearMap.proj i).comp (F.comp (LinearMap.single D (fun _ ↦ V) j))
  invFun M := LinearMap.pi fun i ↦ LinearMap.lsum D (fun _ ↦ V) D (fun j ↦ M i j)
  left_inv F := by
    apply LinearMap.ext; intro v; ext i
    simp only [LinearMap.pi_apply, LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Matrix.of_apply, LinearMap.single_apply]
    rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]
  right_inv M := by
    ext i j x
    simp [LinearMap.apply_single]
  map_add' F G := by ext i j x; rfl
  map_smul' d F := by ext i j x; rfl

@[simp, grind =]
theorem piLinearMapEquivMatrix_apply {D ι₁ ι₂ V W : Type*} [CommSemiring D]
    [Fintype ι₁] [DecidableEq ι₁] [AddCommMonoid V] [AddCommMonoid W] [Module D V] [Module D W]
    (F : (ι₁ → V) →ₗ[D] (ι₂ → W)) (i : ι₂) (j : ι₁) (x : V) :
    piLinearMapEquivMatrix F i j x = F (Pi.single j x) i := rfl

@[simp, grind =]
theorem piLinearMapEquivMatrix_symm_apply {D ι₁ ι₂ V W : Type*} [CommSemiring D]
    [Fintype ι₁] [DecidableEq ι₁] [AddCommMonoid V] [AddCommMonoid W] [Module D V] [Module D W]
    (M : Matrix ι₂ ι₁ (V →ₗ[D] W)) (v : ι₁ → V) :
    piLinearMapEquivMatrix.symm M v = rcCompVec M v := by
  ext i; simp [piLinearMapEquivMatrix]

/-- `piLinearMapEquivMatrix` sends composition `∘ₗ` of linear maps to `rcComp`. -/
theorem piLinearMapEquivMatrix_comp {D ι₁ ι₂ ι₃ U V W : Type*} [CommSemiring D]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W] [Module D U] [Module D V] [Module D W]
    (F : (ι₂ → W) →ₗ[D] (ι₃ → U)) (G : (ι₁ → V) →ₗ[D] (ι₂ → W)) :
    piLinearMapEquivMatrix (F.comp G) =
      rcComp (piLinearMapEquivMatrix F) (piLinearMapEquivMatrix G) := by
  ext i j x
  simp only [piLinearMapEquivMatrix_apply, rcComp_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]

end MatrixOfMaps

/-! ### Section 3.10: `A`-Linear Maps and Decomposition on Direct Sums -/

section DirectSumLinearMaps

/-- Morphism of diagrams of representations (`linear map A module`) between a left `A₁`-vector
space `V₁` over `D₁` and a left `A₂`-vector space `V₂` over `D₂`, intertwining the scalar rings,
algebras, and module actions. -/
def IsALinearMap {D₁ D₂ A₁ A₂ V₁ V₂ : Type*}
    [CommRing D₁] [CommRing D₂] [DivisionRing A₁] [DivisionRing A₂]
    [Algebra D₁ A₁] [Algebra D₂ A₂]
    [AddCommGroup V₁] [AddCommGroup V₂]
    [Module D₁ V₁] [Module D₂ V₂] [Module A₁ V₁] [Module A₂ V₂]
    (σD : D₁ →+* D₂) (σA : A₁ →+* A₂) (f : V₁ →+ V₂) : Prop :=
  (∀ (d : D₁) (a : A₁), σA (d • a) = σD d • σA a) ∧
    (∀ (d : D₁) (v : V₁), f (d • v) = σD d • f v) ∧
    (∀ (a : A₁) (v : V₁), f (a • v) = σA a • f v)

@[simp, grind =]
theorem isALinearMap_iff {D₁ D₂ A₁ A₂ V₁ V₂ : Type*}
    [CommRing D₁] [CommRing D₂] [DivisionRing A₁] [DivisionRing A₂]
    [Algebra D₁ A₁] [Algebra D₂ A₂]
    [AddCommGroup V₁] [AddCommGroup V₂]
    [Module D₁ V₁] [Module D₂ V₂] [Module A₁ V₁] [Module A₂ V₂]
    (σD : D₁ →+* D₂) (σA : A₁ →+* A₂) (f : V₁ →+ V₂) :
    IsALinearMap σD σA f ↔
      (∀ (d : D₁) (a : A₁), σA (d • a) = σD d • σA a) ∧
        (∀ (d : D₁) (v : V₁), f (d • v) = σD d • f v) ∧
        (∀ (a : A₁) (v : V₁), f (a • v) = σA a • f v) := Iff.rfl

/-- Under `[IsScalarTower Dᵢ Aᵢ Vᵢ]`, `D`-equivariance follows automatically from `A`-semilinearity
and algebra compatibility `σA (d • a) = σD d • σA a`. -/
theorem isALinearMap_of_algebra_semilinear {D₁ D₂ A₁ A₂ V₁ V₂ : Type*}
    [CommRing D₁] [CommRing D₂] [DivisionRing A₁] [DivisionRing A₂]
    [Algebra D₁ A₁] [Algebra D₂ A₂]
    [AddCommGroup V₁] [AddCommGroup V₂]
    [Module D₁ V₁] [Module D₂ V₂] [Module A₁ V₁] [Module A₂ V₂]
    [IsScalarTower D₁ A₁ V₁] [IsScalarTower D₂ A₂ V₂]
    {σD : D₁ →+* D₂} {σA : A₁ →+* A₂} {f : V₁ →+ V₂}
    (hσ : ∀ (d : D₁) (a : A₁), σA (d • a) = σD d • σA a)
    (hf : ∀ (a : A₁) (v : V₁), f (a • v) = σA a • f v) :
    IsALinearMap σD σA f := by
  refine ⟨hσ, fun d v ↦ ?_, hf⟩
  calc
    f (d • v) = f ((d • (1 : A₁)) • v) := by rw [smul_assoc, one_smul]
    _ = σA (d • (1 : A₁)) • f v := hf (d • (1 : A₁)) v
    _ = (σD d • σA 1) • f v := by rw [hσ d 1]
    _ = σD d • f v := by rw [map_one, smul_assoc, one_smul]

/-- Every `A`-linear map `f : V₁ →ₗ[A] V₂` between `A`-vector spaces over `D` satisfies
`IsALinearMap (RingHom.id D) (RingHom.id A) f.toAddMonoidHom`. -/
theorem isALinearMap_of_linearMap {D A V₁ V₂ : Type*}
    [CommRing D] [DivisionRing A] [Algebra D A]
    [AddCommGroup V₁] [AddCommGroup V₂]
    [Module D V₁] [Module D V₂] [Module A V₁] [Module A V₂]
    [IsScalarTower D A V₁] [IsScalarTower D A V₂] (f : V₁ →ₗ[A] V₂) :
    IsALinearMap (RingHom.id D) (RingHom.id A) f.toAddMonoidHom :=
  isALinearMap_of_algebra_semilinear (fun _ _ ↦ rfl) (fun a v ↦ f.map_smul a v)

/-- Package an `IsALinearMap` witness as an `A`-semilinear map `V₁ →ₛₗ[σA] V₂`. -/
def isALinearMap_toASemilinearMap {D₁ D₂ A₁ A₂ V₁ V₂ : Type*}
    [CommRing D₁] [CommRing D₂] [DivisionRing A₁] [DivisionRing A₂]
    [Algebra D₁ A₁] [Algebra D₂ A₂]
    [AddCommGroup V₁] [AddCommGroup V₂]
    [Module D₁ V₁] [Module D₂ V₂] [Module A₁ V₁] [Module A₂ V₂]
    {σD : D₁ →+* D₂} {σA : A₁ →+* A₂} {f : V₁ →+ V₂}
    (h : IsALinearMap σD σA f) : V₁ →ₛₗ[σA] V₂ where
  toFun := f
  map_add' := f.map_add
  map_smul' := h.2.2

/-- Package an `IsALinearMap` witness as a `D`-semilinear map `V₁ →ₛₗ[σD] V₂`. -/
def isALinearMap_toDSemilinearMap {D₁ D₂ A₁ A₂ V₁ V₂ : Type*}
    [CommRing D₁] [CommRing D₂] [DivisionRing A₁] [DivisionRing A₂]
    [Algebra D₁ A₁] [Algebra D₂ A₂]
    [AddCommGroup V₁] [AddCommGroup V₂]
    [Module D₁ V₁] [Module D₂ V₂] [Module A₁ V₁] [Module A₂ V₂]
    {σD : D₁ →+* D₂} {σA : A₁ →+* A₂} {f : V₁ →+ V₂}
    (h : IsALinearMap σD σA f) : V₁ →ₛₗ[σD] V₂ where
  toFun := f
  map_add' := f.map_add
  map_smul' := h.2.1

/-- Partial linear map `f i j : V j →ₗ[R] W i` associated to `f : (∀ j, V j) →ₗ[R] (∀ i, W i)`. -/
def partialLinearMap {R ι₁ ι₂ : Type*} [Semiring R] [DecidableEq ι₁]
    {V : ι₁ → Type*} {W : ι₂ → Type*}
    [∀ j, AddCommMonoid (V j)] [∀ i, AddCommMonoid (W i)]
    [∀ j, Module R (V j)] [∀ i, Module R (W i)]
    (f : (∀ j : ι₁, V j) →ₗ[R] (∀ i : ι₂, W i)) (i : ι₂) (j : ι₁) : V j →ₗ[R] W i :=
  (LinearMap.proj i).comp (f.comp (LinearMap.single R V j))

@[simp, grind =]
theorem partialLinearMap_apply {R ι₁ ι₂ : Type*} [Semiring R] [DecidableEq ι₁]
    {V : ι₁ → Type*} {W : ι₂ → Type*}
    [∀ j, AddCommMonoid (V j)] [∀ i, AddCommMonoid (W i)]
    [∀ j, Module R (V j)] [∀ i, Module R (W i)]
    (f : (∀ j : ι₁, V j) →ₗ[R] (∀ i : ι₂, W i)) (i : ι₂) (j : ι₁) (x : V j) :
    partialLinearMap f i j x = f (Pi.single j x) i := rfl

/-- Theorem (`map of direct sum of modules`, finite Pi form): every `R`-linear map
`f : (∀ j, V j) →ₗ[R] (∀ i, W i)` decomposes uniquely via its matrix of partial linear maps. -/
theorem piLinearMap_eq_sum_partial {R ι₁ ι₂ : Type*} [Semiring R] [Fintype ι₁] [DecidableEq ι₁]
    {V : ι₁ → Type*} {W : ι₂ → Type*}
    [∀ j, AddCommMonoid (V j)] [∀ i, AddCommMonoid (W i)]
    [∀ j, Module R (V j)] [∀ i, Module R (W i)]
    (f : (∀ j : ι₁, V j) →ₗ[R] (∀ i : ι₂, W i)) (v : ∀ j : ι₁, V j) (i : ι₂) :
    f v i = ∑ j : ι₁, partialLinearMap f i j (v j) := by
  simp only [partialLinearMap_apply, ← Finset.sum_apply, ← map_sum]
  rw [Finset.univ_sum_single]

/-- Uniqueness of the family of partial linear maps representing `f`. -/
theorem piLinearMap_partial_unique {R ι₁ ι₂ : Type*} [Semiring R] [Fintype ι₁] [DecidableEq ι₁]
    {V : ι₁ → Type*} {W : ι₂ → Type*}
    [∀ j, AddCommMonoid (V j)] [∀ i, AddCommMonoid (W i)]
    [∀ j, Module R (V j)] [∀ i, Module R (W i)]
    (f : (∀ j : ι₁, V j) →ₗ[R] (∀ i : ι₂, W i)) (M : (i : ι₂) → (j : ι₁) → V j →ₗ[R] W i)
    (hM : ∀ (v : ∀ j : ι₁, V j) (i : ι₂), f v i = ∑ j : ι₁, M i j (v j)) :
    M = partialLinearMap f := by
  ext i j x
  simpa [LinearMap.apply_single] using (hM (Pi.single j x) i).symm

/-- Composition law for partial linear maps:
`partialLinearMap (g ∘ₗ f) i j = ∑ p, (partialLinearMap g i p).comp (partialLinearMap f p j)`. -/
theorem partialLinearMap_comp {R ι₁ ι₂ ι₃ : Type*} [Semiring R]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {U : ι₃ → Type*} {V : ι₁ → Type*} {W : ι₂ → Type*}
    [∀ k, AddCommMonoid (U k)] [∀ j, AddCommMonoid (V j)] [∀ i, AddCommMonoid (W i)]
    [∀ k, Module R (U k)] [∀ j, Module R (V j)] [∀ i, Module R (W i)]
    (g : (∀ p : ι₂, W p) →ₗ[R] (∀ i : ι₃, U i)) (f : (∀ j : ι₁, V j) →ₗ[R] (∀ p : ι₂, W p))
    (i : ι₃) (j : ι₁) :
    partialLinearMap (g.comp f) i j =
      ∑ p : ι₂, (partialLinearMap g i p).comp (partialLinearMap f p j) := by
  ext x
  simp only [partialLinearMap_apply, LinearMap.comp_apply, LinearMap.sum_apply]
  rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]

/-- `D`-linear equivalence between maps of finite Pi direct sums and indexed families of
partial linear maps. -/
def piLinearMapEquiv {D ι₁ ι₂ : Type*} [CommSemiring D] [Fintype ι₁] [DecidableEq ι₁]
    {V : ι₁ → Type*} {W : ι₂ → Type*}
    [∀ j, AddCommMonoid (V j)] [∀ i, AddCommMonoid (W i)]
    [∀ j, Module D (V j)] [∀ i, Module D (W i)] :
    ((∀ j : ι₁, V j) →ₗ[D] (∀ i : ι₂, W i)) ≃ₗ[D] ((i : ι₂) → (j : ι₁) → V j →ₗ[D] W i) where
  toFun := partialLinearMap
  invFun M := LinearMap.pi fun i ↦ LinearMap.lsum D V D (fun j ↦ M i j)
  left_inv f := by
    apply LinearMap.ext; intro v; ext i
    simpa [LinearMap.lsum_apply] using (piLinearMap_eq_sum_partial f v i).symm
  right_inv M := by
    ext i j x
    simp [LinearMap.apply_single]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Partial linear map associated to a linear map `f : (⨁ j, V j) →ₗ[R] (⨁ i, W i)` between
direct sums over arbitrary semiring `R`. -/
def directSumPartialLinearMap {R ι₁ ι₂ : Type*} [Semiring R] [DecidableEq ι₁]
    {V : ι₁ → Type*} {W : ι₂ → Type*}
    [∀ j, AddCommMonoid (V j)] [∀ i, AddCommMonoid (W i)]
    [∀ j, Module R (V j)] [∀ i, Module R (W i)]
    (f : (⨁ j : ι₁, V j) →ₗ[R] (⨁ i : ι₂, W i)) (i : ι₂) (j : ι₁) : V j →ₗ[R] W i :=
  (DirectSum.component R ι₂ W i).comp (f.comp (DirectSum.lof R ι₁ V j))

/-- Theorem (`map of direct sum of modules`, `DirectSum` form): for finite index types, every
linear map `f : (⨁ j, V j) →ₗ[R] (⨁ i, W i)` acts componentwise as the sum of its partial
linear maps. -/
theorem directSum_map_eq_sum_partial {R ι₁ ι₂ : Type*} [Semiring R] [Fintype ι₁] [DecidableEq ι₁]
    {V : ι₁ → Type*} {W : ι₂ → Type*}
    [∀ j, AddCommMonoid (V j)] [∀ i, AddCommMonoid (W i)]
    [∀ j, Module R (V j)] [∀ i, Module R (W i)]
    (f : (⨁ j : ι₁, V j) →ₗ[R] (⨁ i : ι₂, W i)) (x : ⨁ j : ι₁, V j) (i : ι₂) :
    DirectSum.component R ι₂ W i (f x) =
      ∑ j : ι₁, directSumPartialLinearMap f i j (DirectSum.component R ι₁ V j x) := by
  let e := DirectSum.linearEquivFunOnFintype R ι₁ V
  have hx : x = ∑ j : ι₁, DirectSum.lof R ι₁ V j (DirectSum.component R ι₁ V j x) := by
    apply e.injective
    rw [map_sum]
    simp only [e, DirectSum.linearEquivFunOnFintype_lof]
    rw [Finset.univ_sum_single]
    rfl
  conv_lhs => rw [hx, map_sum, map_sum]
  rfl

/-- `D`-linear equivalence identifying linear maps between finite `DirectSum`s with linear maps
between the corresponding Pi direct sums via `DirectSum.linearEquivFunOnFintype`. -/
def directSumLinearMapEquivPi {D ι₁ ι₂ : Type*} [CommSemiring D] [Fintype ι₁] [Fintype ι₂]
    {V : ι₁ → Type*} {W : ι₂ → Type*}
    [∀ j, AddCommMonoid (V j)] [∀ i, AddCommMonoid (W i)]
    [∀ j, Module D (V j)] [∀ i, Module D (W i)] :
    ((⨁ j : ι₁, V j) →ₗ[D] (⨁ i : ι₂, W i)) ≃ₗ[D] ((∀ j : ι₁, V j) →ₗ[D] (∀ i : ι₂, W i)) where
  toFun f := (DirectSum.linearEquivFunOnFintype D ι₂ W).toLinearMap.comp
    (f.comp (DirectSum.linearEquivFunOnFintype D ι₁ V).symm.toLinearMap)
  invFun g := (DirectSum.linearEquivFunOnFintype D ι₂ W).symm.toLinearMap.comp
    (g.comp (DirectSum.linearEquivFunOnFintype D ι₁ V).toLinearMap)
  left_inv f := by
    apply LinearMap.ext; intro x
    simp
  right_inv g := by
    apply LinearMap.ext; intro v
    simp
  map_add' f₁ f₂ := by apply LinearMap.ext; intro v; rfl
  map_smul' d f := by apply LinearMap.ext; intro v; rfl

end DirectSumLinearMaps

end Papers.arxiv_2510_15925

end
