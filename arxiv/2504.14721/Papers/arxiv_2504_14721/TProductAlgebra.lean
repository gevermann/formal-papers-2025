module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenghan Mei, Ziqin He, Yidan Mei, Xin Mao,
   Anqi Dong, Ren Wang, Can Chen, "Data-driven model order reduction for T-Product-Based
   dynamical systems", arXiv:2504.14721 (v1), https://arxiv.org/abs/2504.14721. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD

/-!
# T-Product Algebra, T-Singular Value Decomposition, and T-Product Dynamical Systems

This module formalizes the foundational third-order tensor T-product algebra, Kronecker discrete
Fourier transform diagonalization, T-singular value decomposition (T-SVD), T-eigenvalue
decomposition (T-EVD), fractional F-diagonal powers, and discrete-time T-product-based dynamical
systems (TPDSs) from `arXiv:2504.14721v1` in Lean with standard axioms.

## Main declarations

1. **Third-order tensors & indexing**: `Tensor3`, `frontalSlice`, `tubeFiber`, `mapTensor3`,
   `tensor3ParamCount`.
2. **Block circulant, unfold/fold, and T-product**: `bcirc`, `unfold`, `fold`, `unfoldEquiv`,
   `unfoldLinearEquiv`, `tProd`, `unfold_tProd`, `tProd_frontalSlice`, `bcirc_tProd`,
   `tProd_assoc`.
3. **T-identity and T-powers**: `tId`, `bcirc_tId`, `tId_tProd`, `tProd_tId`, `bcirc_eq_one_iff`,
   `tPow`, `bcirc_tPow`, `tPow_add`.
4. **T-transpose, conjugate T-transpose, and T-symmetry**: `tTranspose`, `tConjTranspose`,
   `bcirc_tTranspose`, `bcirc_tConjTranspose`, `tTranspose_tProd`, `tConjTranspose_tProd`,
   `IsTSymm`, `IsTHermitian`, `isTSymm_iff_isSymm_bcirc`, `isTHermitian_iff_isHermitian_bcirc`.
5. **T-inverse and T-orthogonality**: `IsLeftTInverse`, `IsRightTInverse`, `IsTInverse`,
   `IsTInvertible`, `isTInverse_iff_bcirc`, `IsTInverse.unique`, `tInv`, `isTInverse_tInv`,
   `bcirc_tInv_of_isTInvertible`, `IsTOrthogonal`, `IsTUnitary`, `HasTOrthogonalCols`,
   `HasTUnitaryCols`, `isTOrthogonal_iff_bcirc`.
6. **Row, column, and `2 × 2` block tensors**: `rowBlockTensor`, `colBlockTensor`,
   `fromBlocksTensor`, `tTranspose_rowBlockTensor`, `tTranspose_colBlockTensor`,
   `tProd_rowBlockTensor_colBlockTensor`, `tProd_fromBlocksTensor`.
7. **F-diagonal tensors, Fourier domain, T-SVD, T-EVD, and fractional powers**: `IsFRectDiag`,
   `IsFDiag`, `singularTuple`, `eigenTuple`, `fourierBlock`, `realFourierBlock`,
   `invFourierTensor`, `dft_kronecker_bcirc_mul_conjTranspose`, `bcirc_invFourierTensor`,
   `fourierBlock_invFourierTensor`, `invFourierTensor_fourierBlock`, `fourierBlock_tProd`,
   `IsTSVD`, `IsTruncatedTSVD`, `IsComplexTSVD`, `IsTEVD`, `exists_complexTSVD`,
   `exists_isFDiag_not_isDiag_bcirc`, `fDiagSqrt`, `fDiagInvSqrt`, `tProd_fDiagSqrt_self`,
   `tProd_fDiagSqrt_fDiagInvSqrt`.
8. **LTI systems and TPDS state-output evolution**: `LinearSystem`, `TPDS`, `tpdsStep`,
   `tpdsOut`, `tpdsState`, `unfold_tpdsStep`, `unfold_tpdsOut`, `unfold_tpdsState_succ`.

## Source correspondence

- Section II-A, Definition 1 (`\xi`, `\mu`, `\mu^{-1}`, `\circledast`): `bcirc`, `unfold`, `fold`,
  `tProd`, `unfold_tProd`, `tProd_frontalSlice`, `bcirc_tProd`.
- Section II-A-1, Definition 2 (`\mathscr{I}`, `\mathscr{A}^k`, line 146 remark): `tId`,
  `bcirc_tId`, `bcirc_eq_one_iff`, `tPow`, `bcirc_tPow`.
- Section II-A-1, Definition 3 (`\mathscr{A}^\top`, T-symmetry): `tTranspose`, `tConjTranspose`,
  `IsTSymm`, `IsTHermitian`, `isTSymm_iff_isSymm_bcirc`.
- Section II-A-1, Definitions 4 & 5 (`\mathscr{A}^{-1}`, T-orthogonality): `IsLeftTInverse`,
  `IsRightTInverse`, `IsTInverse`, `IsTInvertible`, `tInv`, `IsTOrthogonal`, `IsTUnitary`,
  `HasTOrthogonalCols`, `HasTUnitaryCols`.
- Section II-A-1, Definition 6 (block tensors): `rowBlockTensor`, `colBlockTensor`,
  `fromBlocksTensor`.
- Section II-A-2, Definitions 7 & 8 and lines 160–178 & 363 (F-diagonal tensors, Kronecker DFT,
  T-SVD, non-diagonality of `\xi(\mathscr{S})`, T-EVD, `\mathscr{S}^{1/2}`, `\mathscr{S}^{-1/2}`):
  `IsFRectDiag`, `IsFDiag`, `singularTuple`, `eigenTuple`, `fourierBlock`, `invFourierTensor`,
  `dft_kronecker_bcirc_mul_conjTranspose`, `bcirc_invFourierTensor`, `IsTSVD`, `IsTruncatedTSVD`,
  `IsComplexTSVD`, `IsTEVD`, `exists_complexTSVD`, `exists_isFDiag_not_isDiag_bcirc`, `fDiagSqrt`,
  `fDiagInvSqrt`.
- Section II-B Eq. (4) and Section III Eqs. (5)–(6): `LinearSystem`, `TPDS`, `tpdsStep`,
  `tpdsOut`, `tpdsState`, `unfold_tpdsStep`, `unfold_tpdsOut`, `unfold_tpdsState_succ`.

## Formalization notes

- In Definition 7 (Eq. (2), line 155), the right factor of the T-SVD is printed with a
  typographical duplicate symbol `\mathscr{A} = \mathscr{U} \circledast \mathscr{S} \circledast
  \mathscr{U}^\top` while the immediately following clause (line 157) and the Fourier construction
  (lines 174–178) specify the right T-orthogonal factor `\mathscr{V} \in \mathbb{R}^{m \times m
  \times s}` with `\mathscr{A} = \mathscr{U} \circledast \mathscr{S} \circledast \mathscr{V}^\top`.
  We formalize `\mathscr{A} = \mathscr{U} \circledast \mathscr{S} \circledast \mathscr{V}^\top`.
-/

@[expose] public section

open scoped BigOperators Kronecker Matrix

namespace Papers.arxiv_2504_14721

/-! ### 1. Third-order tensor carrier and basic indexing -/

/-- A third-order tensor `\mathscr{A} \in R^{n \times m \times s}` represented by its `s` frontal
slices `Fin s → Matrix (Fin n) (Fin m) R`. -/
abbrev Tensor3 (n m s : ℕ) (R : Type*) : Type _ := Fin s → Matrix (Fin n) (Fin m) R

/-- The `k`-th frontal slice `\mathscr{A}_{::k} \in R^{n \times m}` of a third-order tensor. -/
def frontalSlice {n m s : ℕ} {R : Type*} (A : Tensor3 n m s R) (k : Fin s) :
    Matrix (Fin n) (Fin m) R := A k
theorem frontalSlice_def {n m s : ℕ} {R : Type*} (A : Tensor3 n m s R) (k : Fin s) :
    frontalSlice A k = A k := rfl
@[simp, grind =] theorem frontalSlice_apply {n m s : ℕ} {R : Type*} (A : Tensor3 n m s R)
    (k : Fin s) (i : Fin n) (j : Fin m) : frontalSlice A k i j = A k i j := rfl

/-- The `(i, j)` tube fiber `\mathscr{A}_{ij:} \in R^s` obtained by fixing row `i` and column `j`
and varying the frontal-slice index. -/
def tubeFiber {n m s : ℕ} {R : Type*} (A : Tensor3 n m s R) (i : Fin n) (j : Fin m) : Fin s → R :=
  fun k ↦ A k i j
theorem tubeFiber_def {n m s : ℕ} {R : Type*} (A : Tensor3 n m s R) (i : Fin n) (j : Fin m) :
    tubeFiber A i j = fun k ↦ A k i j := rfl
@[simp, grind =] theorem tubeFiber_apply {n m s : ℕ} {R : Type*} (A : Tensor3 n m s R)
    (i : Fin n) (j : Fin m) (k : Fin s) : tubeFiber A i j k = A k i j := rfl

/-- Entrywise application of a function `f : R → S` across all frontal slices of a third-order
tensor. -/
def mapTensor3 {n m s : ℕ} {R S : Type*} (f : R → S) (A : Tensor3 n m s R) : Tensor3 n m s S :=
  fun k ↦ (A k).map f
theorem mapTensor3_def {n m s : ℕ} {R S : Type*} (f : R → S) (A : Tensor3 n m s R) :
    mapTensor3 f A = fun k ↦ (A k).map f := rfl
@[simp, grind =] theorem mapTensor3_apply {n m s : ℕ} {R S : Type*} (f : R → S)
    (A : Tensor3 n m s R) (k : Fin s) (i : Fin n) (j : Fin m) :
    mapTensor3 f A k i j = f (A k i j) := rfl
@[simp] theorem mapTensor3_id {n m s : ℕ} {R : Type*} (A : Tensor3 n m s R) :
    mapTensor3 id A = A := rfl
theorem mapTensor3_comp {n m s : ℕ} {R S T : Type*} (g : S → T) (f : R → S)
    (A : Tensor3 n m s R) : mapTensor3 (g ∘ f) A = mapTensor3 g (mapTensor3 f A) := rfl

/-- Number of scalar parameters `n * m * s` in a third-order tensor of shape `n × m × s`. -/
def tensor3ParamCount (n m s : ℕ) : ℕ := n * m * s
theorem tensor3ParamCount_def (n m s : ℕ) : tensor3ParamCount n m s = n * m * s := rfl
@[simp, grind =] theorem tensor3ParamCount_eq_card (n m s : ℕ) :
    tensor3ParamCount n m s = Fintype.card (Fin s × Fin n × Fin m) := by
  simp [tensor3ParamCount, Fintype.card_prod, Nat.mul_comm, Nat.mul_left_comm]

/-! ### 2. Block circulant operator `\xi`, unfold/fold `\mu`/`\mu^{-1}`, and T-product -/

/-- The block circulant operator `\xi(\mathscr{A}) \in R^{(s \times n) \times (s \times m)}`
assembling frontal slices of `\mathscr{A}` into an `s × s` block-circulant matrix. -/
def bcirc {n m s : ℕ} {R : Type*} (A : Tensor3 n m s R) :
    Matrix (Fin s × Fin n) (Fin s × Fin m) R := Matrix.blockCirculant A
theorem bcirc_def {n m s : ℕ} {R : Type*} (A : Tensor3 n m s R) :
    bcirc A = Matrix.blockCirculant A := rfl
@[simp, grind =] theorem bcirc_apply {n m s : ℕ} {R : Type*} (A : Tensor3 n m s R)
    (i j : Fin s) (a : Fin n) (b : Fin m) : bcirc A (i, a) (j, b) = A (i - j) a b := rfl
theorem bcirc_col_zero {n m s : ℕ} [NeZero s] {R : Type*} (A : Tensor3 n m s R)
    (i : Fin s) (a : Fin n) (b : Fin m) : bcirc A (i, a) (0, b) = A i a b :=
  Matrix.blockCirculant_col_zero A i a b

/-- The block circulant operator `\xi` is injective for `s ≠ 0`. -/
theorem bcirc_injective {n m s : ℕ} [NeZero s] {R : Type*} :
    Function.Injective (bcirc : Tensor3 n m s R → _) := Matrix.blockCirculant_injective
@[simp] theorem bcirc_inj {n m s : ℕ} [NeZero s] {R : Type*} {A B : Tensor3 n m s R} :
    bcirc A = bcirc B ↔ A = B := Matrix.blockCirculant_inj
@[simp] theorem bcirc_zero {n m s : ℕ} {R : Type*} [Zero R] : bcirc (0 : Tensor3 n m s R) = 0 :=
  Matrix.blockCirculant_zero
theorem bcirc_add {n m s : ℕ} {R : Type*} [Add R] (A B : Tensor3 n m s R) :
    bcirc (A + B) = bcirc A + bcirc B := Matrix.blockCirculant_add A B
theorem bcirc_sub {n m s : ℕ} {R : Type*} [Sub R] (A B : Tensor3 n m s R) :
    bcirc (A - B) = bcirc A - bcirc B := Matrix.blockCirculant_sub A B
theorem bcirc_neg {n m s : ℕ} {R : Type*} [Neg R] (A : Tensor3 n m s R) :
    bcirc (-A) = -bcirc A := Matrix.blockCirculant_neg A
theorem bcirc_smul {n m s : ℕ} {R S : Type*} [SMul S R] (c : S) (A : Tensor3 n m s R) :
    bcirc (c • A) = c • bcirc A := Matrix.blockCirculant_smul c A
theorem map_bcirc {n m s : ℕ} {R S : Type*} (f : R → S) (A : Tensor3 n m s R) :
    (bcirc A).map f = bcirc (mapTensor3 f A) := Matrix.map_blockCirculant A f

/-- The unfold operator `\mu(\mathscr{B}) \in R^{(s \times m) \times h}` stacking the `s` frontal
slices vertically. -/
def unfold {m h s : ℕ} {R : Type*} (B : Tensor3 m h s R) : Matrix (Fin s × Fin m) (Fin h) R :=
  Matrix.of fun p j ↦ B p.1 p.2 j
theorem unfold_def {m h s : ℕ} {R : Type*} (B : Tensor3 m h s R) :
    unfold B = Matrix.of fun p j ↦ B p.1 p.2 j := rfl
@[simp, grind =] theorem unfold_apply {m h s : ℕ} {R : Type*} (B : Tensor3 m h s R)
    (k : Fin s) (i : Fin m) (j : Fin h) : unfold B (k, i) j = B k i j := rfl

/-- The inverse unfold (fold) operator `\mu^{-1}` reassembling a block column matrix into a
third-order tensor. -/
def fold {n h s : ℕ} {R : Type*} (M : Matrix (Fin s × Fin n) (Fin h) R) : Tensor3 n h s R :=
  fun k ↦ Matrix.of fun i j ↦ M (k, i) j
theorem fold_def {n h s : ℕ} {R : Type*} (M : Matrix (Fin s × Fin n) (Fin h) R) :
    fold M = fun k ↦ Matrix.of fun i j ↦ M (k, i) j := rfl
@[simp, grind =] theorem fold_apply {n h s : ℕ} {R : Type*} (M : Matrix (Fin s × Fin n) (Fin h) R)
    (k : Fin s) (i : Fin n) (j : Fin h) : fold M k i j = M (k, i) j := rfl
@[simp] theorem fold_unfold {n h s : ℕ} {R : Type*} (B : Tensor3 n h s R) :
    fold (unfold B) = B := rfl
@[simp] theorem unfold_fold {n h s : ℕ} {R : Type*} (M : Matrix (Fin s × Fin n) (Fin h) R) :
    unfold (fold M) = M := rfl
theorem unfold_injective {n h s : ℕ} {R : Type*} :
    Function.Injective (unfold : Tensor3 n h s R → _) :=
  Function.LeftInverse.injective fold_unfold
theorem fold_injective {n h s : ℕ} {R : Type*} :
    Function.Injective (fold : Matrix (Fin s × Fin n) (Fin h) R → _) :=
  Function.LeftInverse.injective unfold_fold
@[simp] theorem unfold_inj {n h s : ℕ} {R : Type*} {A B : Tensor3 n h s R} :
    unfold A = unfold B ↔ A = B := unfold_injective.eq_iff
@[simp] theorem fold_inj {n h s : ℕ} {R : Type*} {M N : Matrix (Fin s × Fin n) (Fin h) R} :
    fold M = fold N ↔ M = N := fold_injective.eq_iff
@[simp] theorem unfold_zero {n h s : ℕ} {R : Type*} [Zero R] :
    unfold (0 : Tensor3 n h s R) = 0 := rfl
theorem unfold_add {n h s : ℕ} {R : Type*} [Add R] (A B : Tensor3 n h s R) :
    unfold (A + B) = unfold A + unfold B := rfl
theorem unfold_sub {n h s : ℕ} {R : Type*} [Sub R] (A B : Tensor3 n h s R) :
    unfold (A - B) = unfold A - unfold B := rfl
theorem unfold_neg {n h s : ℕ} {R : Type*} [Neg R] (A : Tensor3 n h s R) :
    unfold (-A) = -unfold A := rfl
theorem unfold_smul {n h s : ℕ} {R S : Type*} [SMul S R] (c : S) (A : Tensor3 n h s R) :
    unfold (c • A) = c • unfold A := rfl
theorem map_unfold {n h s : ℕ} {R S : Type*} (f : R → S) (A : Tensor3 n h s R) :
    (unfold A).map f = unfold (mapTensor3 f A) := rfl
@[simp] theorem fold_zero {n h s : ℕ} {R : Type*} [Zero R] :
    fold (0 : Matrix (Fin s × Fin n) (Fin h) R) = 0 := rfl
theorem fold_add {n h s : ℕ} {R : Type*} [Add R] (M N : Matrix (Fin s × Fin n) (Fin h) R) :
    fold (M + N) = fold M + fold N := rfl
theorem fold_sub {n h s : ℕ} {R : Type*} [Sub R] (M N : Matrix (Fin s × Fin n) (Fin h) R) :
    fold (M - N) = fold M - fold N := rfl
theorem fold_neg {n h s : ℕ} {R : Type*} [Neg R] (M : Matrix (Fin s × Fin n) (Fin h) R) :
    fold (-M) = -fold M := rfl
theorem fold_smul {n h s : ℕ} {R S : Type*} [SMul S R] (c : S)
    (M : Matrix (Fin s × Fin n) (Fin h) R) : fold (c • M) = c • fold M := rfl

/-- Additive equivalence between `Tensor3 n h s R` and unfolded block-column matrices
`Matrix (Fin s × Fin n) (Fin h) R`. -/
def unfoldEquiv {n h s : ℕ} {R : Type*} [Add R] :
    Tensor3 n h s R ≃+ Matrix (Fin s × Fin n) (Fin h) R where
  toFun := unfold
  invFun := fold
  left_inv := fold_unfold
  right_inv := unfold_fold
  map_add' := unfold_add

/-- Linear equivalence between `Tensor3 n h s M` and unfolded block-column matrices
`Matrix (Fin s × Fin n) (Fin h) M`. -/
def unfoldLinearEquiv (R : Type*) {n h s : ℕ} {M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] : Tensor3 n h s M ≃ₗ[R] Matrix (Fin s × Fin n) (Fin h) M where
  toFun := unfold
  invFun := fold
  left_inv := fold_unfold
  right_inv := unfold_fold
  map_add' := unfold_add
  map_smul' := unfold_smul

/-- The T-product `\mathscr{A} \circledast \mathscr{B} = \mu^{-1}(\xi(\mathscr{A})\mu(\mathscr{B}))`
of two compatible third-order tensors. -/
def tProd {n m h s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Tensor3 n m s R) (B : Tensor3 m h s R) : Tensor3 n h s R :=
  fold (bcirc A * unfold B)
theorem tProd_def {n m h s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Tensor3 n m s R) (B : Tensor3 m h s R) : tProd A B = fold (bcirc A * unfold B) := rfl
@[simp] theorem unfold_tProd {n m h s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Tensor3 n m s R) (B : Tensor3 m h s R) : unfold (tProd A B) = bcirc A * unfold B := rfl

/-- Circular convolution formula for the `k`-th frontal slice of `\mathscr{A} \circledast
\mathscr{B}`. -/
theorem tProd_frontalSlice {n m h s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Tensor3 n m s R) (B : Tensor3 m h s R) (k : Fin s) :
    tProd A B k = ∑ d : Fin s, A (k - d) * B d := by
  ext i j
  rw [tProd_def, fold_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [Matrix.mul_apply]; rfl

/-- The block circulant operator `\xi` is multiplicative with respect to the T-product:
`\xi(\mathscr{A} \circledast \mathscr{B}) = \xi(\mathscr{A}) \xi(\mathscr{B})`. -/
@[simp] theorem bcirc_tProd {n m h s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Tensor3 n m s R) (B : Tensor3 m h s R) : bcirc (tProd A B) = bcirc A * bcirc B := by
  rw [bcirc_def, bcirc_def, bcirc_def, Matrix.blockCirculant_mul]
  exact congrArg Matrix.blockCirculant (funext (tProd_frontalSlice A B))

/-- Associativity of the T-product. -/
theorem tProd_assoc {n m h l s : ℕ} {R : Type*} [NonUnitalSemiring R]
    (A : Tensor3 n m s R) (B : Tensor3 m h s R) (C : Tensor3 h l s R) :
    tProd (tProd A B) C = tProd A (tProd B C) := by
  apply unfold_injective
  rw [unfold_tProd, bcirc_tProd, unfold_tProd, unfold_tProd, Matrix.mul_assoc]

theorem tProd_add {n m h s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Tensor3 n m s R) (B C : Tensor3 m h s R) : tProd A (B + C) = tProd A B + tProd A C := by
  apply unfold_injective
  rw [unfold_tProd, unfold_add, unfold_add, unfold_tProd, unfold_tProd, Matrix.mul_add]

theorem add_tProd {n m h s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A B : Tensor3 n m s R) (C : Tensor3 m h s R) : tProd (A + B) C = tProd A C + tProd B C := by
  apply unfold_injective
  rw [unfold_tProd, bcirc_add, unfold_add, unfold_tProd, unfold_tProd, Matrix.add_mul]

@[simp] theorem tProd_zero {n m h s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Tensor3 n m s R) : tProd A (0 : Tensor3 m h s R) = 0 := by
  apply unfold_injective; rw [unfold_tProd, unfold_zero, unfold_zero, Matrix.mul_zero]

@[simp] theorem zero_tProd {n m h s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (B : Tensor3 m h s R) : tProd (0 : Tensor3 n m s R) B = 0 := by
  apply unfold_injective; rw [unfold_tProd, bcirc_zero, unfold_zero, Matrix.zero_mul]

theorem tProd_sub {n m h s : ℕ} {R : Type*} [NonUnitalNonAssocRing R]
    (A : Tensor3 n m s R) (B C : Tensor3 m h s R) : tProd A (B - C) = tProd A B - tProd A C := by
  apply unfold_injective
  rw [unfold_tProd, unfold_sub, unfold_sub, unfold_tProd, unfold_tProd, Matrix.mul_sub]

theorem sub_tProd {n m h s : ℕ} {R : Type*} [NonUnitalNonAssocRing R]
    (A B : Tensor3 n m s R) (C : Tensor3 m h s R) : tProd (A - B) C = tProd A C - tProd B C := by
  apply unfold_injective
  rw [unfold_tProd, bcirc_sub, unfold_sub, unfold_tProd, unfold_tProd, Matrix.sub_mul]

theorem tProd_neg {n m h s : ℕ} {R : Type*} [NonUnitalNonAssocRing R]
    (A : Tensor3 n m s R) (B : Tensor3 m h s R) : tProd A (-B) = -tProd A B := by
  apply unfold_injective; rw [unfold_tProd, unfold_neg, unfold_neg, unfold_tProd, Matrix.mul_neg]

theorem neg_tProd {n m h s : ℕ} {R : Type*} [NonUnitalNonAssocRing R]
    (A : Tensor3 n m s R) (B : Tensor3 m h s R) : tProd (-A) B = -tProd A B := by
  apply unfold_injective; rw [unfold_tProd, bcirc_neg, unfold_neg, unfold_tProd, Matrix.neg_mul]

theorem smul_tProd {n m h s : ℕ} {S R : Type*} [NonUnitalNonAssocSemiring R]
    [DistribSMul S R] [IsScalarTower S R R] (c : S) (A : Tensor3 n m s R) (B : Tensor3 m h s R) :
    tProd (c • A) B = c • tProd A B := by
  apply unfold_injective
  ext ⟨k, i⟩ j
  simp only [unfold_tProd, unfold_smul, Matrix.mul_apply, Matrix.smul_apply, bcirc_smul,
    Finset.smul_sum, smul_mul_assoc]

theorem tProd_smul {n m h s : ℕ} {S R : Type*} [NonUnitalNonAssocSemiring R]
    [DistribSMul S R] [SMulCommClass S R R] (c : S) (A : Tensor3 n m s R) (B : Tensor3 m h s R) :
    tProd A (c • B) = c • tProd A B := by
  apply unfold_injective
  ext ⟨k, i⟩ j
  simp only [unfold_tProd, unfold_smul, Matrix.mul_apply, Matrix.smul_apply,
    Finset.smul_sum, mul_smul_comm]

theorem map_tProd {n m h s : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (A : Tensor3 n m s R) (B : Tensor3 m h s R) :
    mapTensor3 f (tProd A B) = tProd (mapTensor3 f A) (mapTensor3 f B) := by
  apply unfold_injective
  rw [← map_unfold, unfold_tProd, unfold_tProd, ← map_bcirc, ← map_unfold, Matrix.map_mul]

/-! ### 3. T-identity tensor `\mathscr{I}` and T-powers `\mathscr{A}^k` -/

/-- The T-identity tensor `\mathscr{I} \in R^{n \times n \times s}` whose first frontal slice is
the `n × n` identity matrix and whose remaining frontal slices are zero. -/
def tId (n s : ℕ) {R : Type*} [Zero R] [One R] : Tensor3 n n s R :=
  fun (k : Fin s) ↦ if (k : ℕ) = 0 then (1 : Matrix (Fin n) (Fin n) R) else 0
theorem tId_def (n s : ℕ) {R : Type*} [Zero R] [One R] :
    (tId n s : Tensor3 n n s R) =
      fun (k : Fin s) ↦ if (k : ℕ) = 0 then (1 : Matrix (Fin n) (Fin n) R) else 0 := rfl

theorem tId_eq_single (n s : ℕ) [NeZero s] {R : Type*} [Zero R] [One R] :
    (tId n s : Tensor3 n n s R) = Pi.single (0 : Fin s) (1 : Matrix (Fin n) (Fin n) R) := by
  ext k i j
  by_cases hk : k = 0
  · subst hk; simp [tId]
  · have hval : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [tId, hk, hval]

@[simp] theorem tId_apply_zero {n s : ℕ} [NeZero s] {R : Type*} [Zero R] [One R] :
    (tId n s : Tensor3 n n s R) 0 = 1 := by simp [tId]

theorem tId_apply_ne_zero {n s : ℕ} [NeZero s] {R : Type*} [Zero R] [One R]
    {k : Fin s} (hk : k ≠ 0) : (tId n s : Tensor3 n n s R) k = 0 := by
  have hval : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
  simp [tId, hval]

@[simp] theorem bcirc_tId {n s : ℕ} [NeZero s] {R : Type*} [Zero R] [One R] :
    bcirc (tId n s : Tensor3 n n s R) = 1 := by
  rw [tId_eq_single, bcirc_def, Matrix.blockCirculant_one]

@[simp] theorem tId_tProd {n m s : ℕ} [NeZero s] {R : Type*} [Semiring R] (A : Tensor3 n m s R) :
    tProd (tId n s) A = A := by
  apply unfold_injective; rw [unfold_tProd, bcirc_tId, Matrix.one_mul]

@[simp] theorem tProd_tId {n m s : ℕ} [NeZero s] {R : Type*} [Semiring R] (A : Tensor3 n m s R) :
    tProd A (tId m s) = A := by
  apply bcirc_injective; rw [bcirc_tProd, bcirc_tId, Matrix.mul_one]

/-- A third-order tensor `\mathscr{A}` is the T-identity if and only if `\xi(\mathscr{A})` is the
identity matrix. -/
theorem bcirc_eq_one_iff {n s : ℕ} [NeZero s] {R : Type*} [Zero R] [One R]
    {A : Tensor3 n n s R} : bcirc A = 1 ↔ A = tId n s := by
  rw [← bcirc_tId, bcirc_inj]

/-- Iterated T-power `\mathscr{A}^k` of a square third-order tensor (`\mathscr{A}^0 = \mathscr{I}`,
`\mathscr{A}^{k+1} = \mathscr{A}^k \circledast \mathscr{A}`). -/
def tPow {n s : ℕ} {R : Type*} [Semiring R] (A : Tensor3 n n s R) : ℕ → Tensor3 n n s R
  | 0 => tId n s
  | k + 1 => tProd (tPow A k) A
@[simp] theorem tPow_zero {n s : ℕ} {R : Type*} [Semiring R] (A : Tensor3 n n s R) :
    tPow A 0 = tId n s := rfl
theorem tPow_succ {n s : ℕ} {R : Type*} [Semiring R] (A : Tensor3 n n s R) (k : ℕ) :
    tPow A (k + 1) = tProd (tPow A k) A := rfl
@[simp] theorem tPow_one {n s : ℕ} [NeZero s] {R : Type*} [Semiring R] (A : Tensor3 n n s R) :
    tPow A 1 = A := tId_tProd A

@[simp] theorem bcirc_tPow {n s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (k : ℕ) : bcirc (tPow A k) = (bcirc A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [tPow_succ, bcirc_tProd, ih, pow_succ]

theorem tPow_add {n s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (k l : ℕ) : tPow A (k + l) = tProd (tPow A k) (tPow A l) := by
  apply bcirc_injective
  rw [bcirc_tPow, bcirc_tProd, bcirc_tPow, bcirc_tPow, pow_add]

theorem tPow_succ' {n s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (k : ℕ) : tPow A (k + 1) = tProd A (tPow A k) := by
  rw [Nat.add_comm, tPow_add, tPow_one]

/-! ### 4. T-transpose, conjugate T-transpose, and T-symmetry -/

/-- The T-transpose `\mathscr{A}^\top \in R^{m \times n \times s}` obtained by transposing each
frontal slice and reversing slices `1` through `s - 1` (`k \mapsto (\mathscr{A}_{::(-k)})^\top`). -/
def tTranspose {n m s : ℕ} {R : Type*} (A : Tensor3 n m s R) : Tensor3 m n s R :=
  fun k ↦ (A (-k))ᵀ
theorem tTranspose_def {n m s : ℕ} {R : Type*} (A : Tensor3 n m s R) :
    tTranspose A = fun k ↦ (A (-k))ᵀ := rfl
@[simp, grind =] theorem tTranspose_apply {n m s : ℕ} {R : Type*} (A : Tensor3 n m s R)
    (k : Fin s) (i : Fin m) (j : Fin n) : tTranspose A k i j = A (-k) j i := rfl

/-- The conjugate T-transpose `\mathscr{A}^* \in R^{m \times n \times s}` obtained by taking the
conjugate transpose of each frontal slice and reversing slices `1` through `s - 1`. -/
def tConjTranspose {n m s : ℕ} {R : Type*} [Star R] (A : Tensor3 n m s R) : Tensor3 m n s R :=
  fun k ↦ (A (-k))ᴴ
theorem tConjTranspose_def {n m s : ℕ} {R : Type*} [Star R] (A : Tensor3 n m s R) :
    tConjTranspose A = fun k ↦ (A (-k))ᴴ := rfl
@[simp, grind =] theorem tConjTranspose_apply {n m s : ℕ} {R : Type*} [Star R]
    (A : Tensor3 n m s R) (k : Fin s) (i : Fin m) (j : Fin n) :
    tConjTranspose A k i j = star (A (-k) j i) := rfl
theorem tConjTranspose_eq_tTranspose {n m s : ℕ} {R : Type*} [Star R] [TrivialStar R]
    (A : Tensor3 n m s R) : tConjTranspose A = tTranspose A := by ext k i j; simp
@[simp] theorem bcirc_tTranspose {n m s : ℕ} {R : Type*} (A : Tensor3 n m s R) :
    bcirc (tTranspose A) = (bcirc A)ᵀ := (Matrix.transpose_blockCirculant A).symm
@[simp] theorem bcirc_tConjTranspose {n m s : ℕ} {R : Type*} [Star R] (A : Tensor3 n m s R) :
    bcirc (tConjTranspose A) = (bcirc A)ᴴ := (Matrix.conjTranspose_blockCirculant A).symm

@[simp] theorem tTranspose_tTranspose {n m s : ℕ} {R : Type*} (A : Tensor3 n m s R) :
    tTranspose (tTranspose A) = A := by
  ext k i j
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact k.elim0
  · have : NeZero s := ⟨hs.ne'⟩; simp

@[simp] theorem tConjTranspose_tConjTranspose {n m s : ℕ} {R : Type*} [InvolutiveStar R]
    (A : Tensor3 n m s R) : tConjTranspose (tConjTranspose A) = A := by
  ext k i j
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact k.elim0
  · have : NeZero s := ⟨hs.ne'⟩; simp

@[simp] theorem tTranspose_zero {n m s : ℕ} {R : Type*} [Zero R] :
    tTranspose (0 : Tensor3 n m s R) = 0 := rfl
theorem tTranspose_add {n m s : ℕ} {R : Type*} [Add R] (A B : Tensor3 n m s R) :
    tTranspose (A + B) = tTranspose A + tTranspose B := rfl
theorem tTranspose_sub {n m s : ℕ} {R : Type*} [Sub R] (A B : Tensor3 n m s R) :
    tTranspose (A - B) = tTranspose A - tTranspose B := rfl
theorem tTranspose_neg {n m s : ℕ} {R : Type*} [Neg R] (A : Tensor3 n m s R) :
    tTranspose (-A) = -tTranspose A := rfl
theorem tTranspose_smul {n m s : ℕ} {S R : Type*} [SMul S R] (c : S) (A : Tensor3 n m s R) :
    tTranspose (c • A) = c • tTranspose A := rfl
@[simp] theorem tConjTranspose_zero {n m s : ℕ} {R : Type*} [AddMonoid R] [StarAddMonoid R] :
    tConjTranspose (0 : Tensor3 n m s R) = 0 := by ext k i j; simp
theorem tConjTranspose_add {n m s : ℕ} {R : Type*} [AddMonoid R] [StarAddMonoid R]
    (A B : Tensor3 n m s R) : tConjTranspose (A + B) = tConjTranspose A + tConjTranspose B := by
  ext k i j; simp
theorem tConjTranspose_sub {n m s : ℕ} {R : Type*} [AddGroup R] [StarAddMonoid R]
    (A B : Tensor3 n m s R) : tConjTranspose (A - B) = tConjTranspose A - tConjTranspose B := by
  ext k i j; simp

theorem tTranspose_tProd {n m h s : ℕ} {R : Type*} [CommSemiring R]
    (A : Tensor3 n m s R) (B : Tensor3 m h s R) :
    tTranspose (tProd A B) = tProd (tTranspose B) (tTranspose A) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · ext k; exact k.elim0
  · have : NeZero s := ⟨hs.ne'⟩
    apply bcirc_injective
    rw [bcirc_tTranspose, bcirc_tProd, Matrix.transpose_mul, bcirc_tProd, bcirc_tTranspose,
      bcirc_tTranspose]

theorem tConjTranspose_tProd {n m h s : ℕ} {R : Type*} [NonUnitalSemiring R] [StarRing R]
    (A : Tensor3 n m s R) (B : Tensor3 m h s R) :
    tConjTranspose (tProd A B) = tProd (tConjTranspose B) (tConjTranspose A) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · ext k; exact k.elim0
  · have : NeZero s := ⟨hs.ne'⟩
    apply bcirc_injective
    rw [bcirc_tConjTranspose, bcirc_tProd, Matrix.conjTranspose_mul, bcirc_tProd,
      bcirc_tConjTranspose, bcirc_tConjTranspose]

@[simp] theorem tTranspose_tId {n s : ℕ} {R : Type*} [Zero R] [One R] :
    tTranspose (tId n s : Tensor3 n n s R) = tId n s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · ext k; exact k.elim0
  · have : NeZero s := ⟨hs.ne'⟩
    apply bcirc_injective; rw [bcirc_tTranspose, bcirc_tId, Matrix.transpose_one]

@[simp] theorem tConjTranspose_tId {n s : ℕ} {R : Type*} [Semiring R] [StarRing R] :
    tConjTranspose (tId n s : Tensor3 n n s R) = tId n s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · ext k; exact k.elim0
  · have : NeZero s := ⟨hs.ne'⟩
    apply bcirc_injective; rw [bcirc_tConjTranspose, bcirc_tId, Matrix.conjTranspose_one]

theorem tTranspose_tPow {n s : ℕ} {R : Type*} [CommSemiring R]
    (A : Tensor3 n n s R) (k : ℕ) : tTranspose (tPow A k) = tPow (tTranspose A) k := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · ext j; exact j.elim0
  · have : NeZero s := ⟨hs.ne'⟩
    apply bcirc_injective
    rw [bcirc_tTranspose, bcirc_tPow, bcirc_tPow, bcirc_tTranspose, Matrix.transpose_pow]

theorem tConjTranspose_tPow {n s : ℕ} {R : Type*} [Semiring R] [StarRing R]
    (A : Tensor3 n n s R) (k : ℕ) : tConjTranspose (tPow A k) = tPow (tConjTranspose A) k := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · ext j; exact j.elim0
  · have : NeZero s := ⟨hs.ne'⟩
    apply bcirc_injective
    rw [bcirc_tConjTranspose, bcirc_tPow, bcirc_tPow, bcirc_tConjTranspose,
      Matrix.conjTranspose_pow]

/-- A third-order tensor `\mathscr{A} \in R^{n \times n \times s}` is **T-symmetric** if
`\mathscr{A}^\top = \mathscr{A}`. -/
def IsTSymm {n s : ℕ} {R : Type*} (A : Tensor3 n n s R) : Prop := tTranspose A = A
theorem isTSymm_def {n s : ℕ} {R : Type*} (A : Tensor3 n n s R) :
    IsTSymm A ↔ tTranspose A = A := Iff.rfl
@[simp, grind =] theorem isTSymm_iff {n s : ℕ} {R : Type*} {A : Tensor3 n n s R} :
    IsTSymm A ↔ tTranspose A = A := Iff.rfl

/-- A third-order tensor `\mathscr{A} \in R^{n \times n \times s}` is **T-Hermitian** if
`\mathscr{A}^* = \mathscr{A}`. -/
def IsTHermitian {n s : ℕ} {R : Type*} [Star R] (A : Tensor3 n n s R) : Prop :=
  tConjTranspose A = A
theorem isTHermitian_def {n s : ℕ} {R : Type*} [Star R] (A : Tensor3 n n s R) :
    IsTHermitian A ↔ tConjTranspose A = A := Iff.rfl
@[simp, grind =] theorem isTHermitian_iff {n s : ℕ} {R : Type*} [Star R] {A : Tensor3 n n s R} :
    IsTHermitian A ↔ tConjTranspose A = A := Iff.rfl

theorem isTSymm_iff_isSymm_bcirc {n s : ℕ} [NeZero s] {R : Type*} {A : Tensor3 n n s R} :
    IsTSymm A ↔ (bcirc A).IsSymm := by
  rw [isTSymm_iff, ← bcirc_inj, bcirc_tTranspose, Matrix.IsSymm]

theorem isTHermitian_iff_isHermitian_bcirc {n s : ℕ} [NeZero s] {R : Type*} [Star R]
    {A : Tensor3 n n s R} : IsTHermitian A ↔ (bcirc A).IsHermitian := by
  rw [isTHermitian_iff, ← bcirc_inj, bcirc_tConjTranspose, Matrix.IsHermitian]

theorem isTSymm_tProd_tTranspose_self {n m s : ℕ} {R : Type*} [CommSemiring R]
    (A : Tensor3 n m s R) : IsTSymm (tProd A (tTranspose A)) := by
  rw [isTSymm_iff, tTranspose_tProd, tTranspose_tTranspose]

theorem isTSymm_tTranspose_tProd_self {n m s : ℕ} {R : Type*} [CommSemiring R]
    (A : Tensor3 n m s R) : IsTSymm (tProd (tTranspose A) A) := by
  rw [isTSymm_iff, tTranspose_tProd, tTranspose_tTranspose]

theorem isTHermitian_tProd_tConjTranspose_self {n m s : ℕ} {R : Type*}
    [NonUnitalSemiring R] [StarRing R] (A : Tensor3 n m s R) :
    IsTHermitian (tProd A (tConjTranspose A)) := by
  rw [isTHermitian_iff, tConjTranspose_tProd, tConjTranspose_tConjTranspose]

theorem isTHermitian_tConjTranspose_tProd_self {n m s : ℕ} {R : Type*}
    [NonUnitalSemiring R] [StarRing R] (A : Tensor3 n m s R) :
    IsTHermitian (tProd (tConjTranspose A) A) := by
  rw [isTHermitian_iff, tConjTranspose_tProd, tConjTranspose_tConjTranspose]

/-! ### 5. T-inverse and T-orthogonality -/

/-- `\mathscr{B}` is a left T-inverse of `\mathscr{A}` if `\mathscr{B} \circledast \mathscr{A} =
\mathscr{I}`. -/
def IsLeftTInverse {n s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R]
    (A B : Tensor3 n n s R) : Prop := tProd B A = tId n s
theorem isLeftTInverse_def {n s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R]
    (A B : Tensor3 n n s R) : IsLeftTInverse A B ↔ tProd B A = tId n s := Iff.rfl
@[simp, grind =] theorem isLeftTInverse_iff {n s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] [One R] {A B : Tensor3 n n s R} :
    IsLeftTInverse A B ↔ tProd B A = tId n s := Iff.rfl

/-- `\mathscr{B}` is a right T-inverse of `\mathscr{A}` if `\mathscr{A} \circledast \mathscr{B} =
\mathscr{I}`. -/
def IsRightTInverse {n s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R]
    (A B : Tensor3 n n s R) : Prop := tProd A B = tId n s
theorem isRightTInverse_def {n s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R]
    (A B : Tensor3 n n s R) : IsRightTInverse A B ↔ tProd A B = tId n s := Iff.rfl
@[simp, grind =] theorem isRightTInverse_iff {n s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] [One R] {A B : Tensor3 n n s R} :
    IsRightTInverse A B ↔ tProd A B = tId n s := Iff.rfl

/-- `\mathscr{B}` is a two-sided T-inverse of `\mathscr{A}` if
`\mathscr{A} \circledast \mathscr{B} = \mathscr{I}` and
`\mathscr{B} \circledast \mathscr{A} = \mathscr{I}`. -/
def IsTInverse {n s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R]
    (A B : Tensor3 n n s R) : Prop := tProd A B = tId n s ∧ tProd B A = tId n s
theorem isTInverse_def {n s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R]
    (A B : Tensor3 n n s R) : IsTInverse A B ↔ tProd A B = tId n s ∧ tProd B A = tId n s := Iff.rfl
@[simp, grind =] theorem isTInverse_iff {n s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] [One R] {A B : Tensor3 n n s R} :
    IsTInverse A B ↔ tProd A B = tId n s ∧ tProd B A = tId n s := Iff.rfl

/-- `\mathscr{A}` is T-invertible if it admits a two-sided T-inverse. -/
def IsTInvertible {n s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R]
    (A : Tensor3 n n s R) : Prop := ∃ B, IsTInverse A B
theorem isTInvertible_def {n s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R]
    (A : Tensor3 n n s R) : IsTInvertible A ↔ ∃ B, IsTInverse A B := Iff.rfl

theorem isTInverse_iff_bcirc {n s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    {A B : Tensor3 n n s R} :
    IsTInverse A B ↔ bcirc A * bcirc B = 1 ∧ bcirc B * bcirc A = 1 := by
  rw [isTInverse_iff, ← bcirc_inj (A := tProd A B), ← bcirc_inj (A := tProd B A),
    bcirc_tProd, bcirc_tProd, bcirc_tId]

theorem IsTInverse.symm {n s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R]
    {A B : Tensor3 n n s R} (h : IsTInverse A B) : IsTInverse B A := ⟨h.2, h.1⟩

/-- Uniqueness of the two-sided T-inverse. -/
theorem IsTInverse.unique {n s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    {A B C : Tensor3 n n s R} (hB : IsTInverse A B) (hC : IsTInverse A C) : B = C := by
  calc
    B = tProd B (tId n s) := (tProd_tId B).symm
    _ = tProd B (tProd A C) := by rw [hC.1]
    _ = tProd (tProd B A) C := (tProd_assoc B A C).symm
    _ = tProd (tId n s) C := by rw [hB.2]
    _ = C := tId_tProd C

/-- The T-inverse `\mathscr{A}^{-1}` of a square third-order tensor (equal to the unique two-sided
T-inverse when `\mathscr{A}` is T-invertible, and `0` otherwise). -/
noncomputable def tInv {n s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R]
    (A : Tensor3 n n s R) : Tensor3 n n s R := by
  classical exact if h : IsTInvertible A then h.choose else 0

theorem isTInverse_tInv {n s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R]
    {A : Tensor3 n n s R} (h : IsTInvertible A) : IsTInverse A (tInv A) := by
  classical rw [tInv, dite_eq_left h]; exact h.choose_spec

theorem tInv_eq_of_isTInverse {n s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    {A B : Tensor3 n n s R} (h : IsTInverse A B) : tInv A = B :=
  (isTInverse_tInv ⟨B, h⟩).unique h

theorem tProd_tInv_self {n s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R]
    {A : Tensor3 n n s R} (h : IsTInvertible A) : tProd A (tInv A) = tId n s :=
  (isTInverse_tInv h).1

theorem tInv_tProd_self {n s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R]
    {A : Tensor3 n n s R} (h : IsTInvertible A) : tProd (tInv A) A = tId n s :=
  (isTInverse_tInv h).2

theorem bcirc_tInv_of_isTInvertible {n s : ℕ} [NeZero s] {R : Type*} [CommRing R]
    {A : Tensor3 n n s R} (h : IsTInvertible A) : bcirc (tInv A) = (bcirc A)⁻¹ := by
  have hinv := isTInverse_iff_bcirc.mp (isTInverse_tInv h)
  exact (Matrix.inv_eq_right_inv hinv.1).symm

/-- A square third-order tensor `\mathscr{U}` is **T-orthogonal** if
`\mathscr{U} \circledast \mathscr{U}^\top = \mathscr{I}` and
`\mathscr{U}^\top \circledast \mathscr{U} = \mathscr{I}`. -/
def IsTOrthogonal {n s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R]
    (U : Tensor3 n n s R) : Prop :=
  tProd U (tTranspose U) = tId n s ∧ tProd (tTranspose U) U = tId n s
theorem isTOrthogonal_def {n s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R]
    (U : Tensor3 n n s R) :
    IsTOrthogonal U ↔ tProd U (tTranspose U) = tId n s ∧ tProd (tTranspose U) U = tId n s :=
  Iff.rfl
@[simp, grind =] theorem isTOrthogonal_iff {n s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] [One R] {U : Tensor3 n n s R} :
    IsTOrthogonal U ↔ tProd U (tTranspose U) = tId n s ∧ tProd (tTranspose U) U = tId n s :=
  Iff.rfl

/-- A square third-order tensor `\mathscr{U}` is **T-unitary** if
`\mathscr{U} \circledast \mathscr{U}^* = \mathscr{I}` and
`\mathscr{U}^* \circledast \mathscr{U} = \mathscr{I}`. -/
def IsTUnitary {n s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R] [Star R]
    (U : Tensor3 n n s R) : Prop :=
  tProd U (tConjTranspose U) = tId n s ∧ tProd (tConjTranspose U) U = tId n s
theorem isTUnitary_def {n s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R] [Star R]
    (U : Tensor3 n n s R) :
    IsTUnitary U ↔ tProd U (tConjTranspose U) = tId n s ∧ tProd (tConjTranspose U) U = tId n s :=
  Iff.rfl
@[simp, grind =] theorem isTUnitary_iff {n s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] [One R] [Star R] {U : Tensor3 n n s R} :
    IsTUnitary U ↔ tProd U (tConjTranspose U) = tId n s ∧ tProd (tConjTranspose U) U = tId n s :=
  Iff.rfl

/-- A rectangular third-order tensor `\mathscr{U} \in R^{n \times r \times s}` has **T-orthogonal
columns** (partially T-orthogonal) if `\mathscr{U}^\top \circledast \mathscr{U} = \mathscr{I}_r`. -/
def HasTOrthogonalCols {n r s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R]
    (U : Tensor3 n r s R) : Prop := tProd (tTranspose U) U = tId r s
theorem hasTOrthogonalCols_def {n r s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R]
    (U : Tensor3 n r s R) : HasTOrthogonalCols U ↔ tProd (tTranspose U) U = tId r s := Iff.rfl
@[simp, grind =] theorem hasTOrthogonalCols_iff {n r s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] [One R] {U : Tensor3 n r s R} :
    HasTOrthogonalCols U ↔ tProd (tTranspose U) U = tId r s := Iff.rfl

/-- A rectangular third-order tensor `\mathscr{U} \in R^{n \times r \times s}` has **T-unitary
columns** if `\mathscr{U}^* \circledast \mathscr{U} = \mathscr{I}_r`. -/
def HasTUnitaryCols {n r s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R] [Star R]
    (U : Tensor3 n r s R) : Prop := tProd (tConjTranspose U) U = tId r s
theorem hasTUnitaryCols_def {n r s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R] [Star R]
    (U : Tensor3 n r s R) : HasTUnitaryCols U ↔ tProd (tConjTranspose U) U = tId r s := Iff.rfl
@[simp, grind =] theorem hasTUnitaryCols_iff {n r s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] [One R] [Star R] {U : Tensor3 n r s R} :
    HasTUnitaryCols U ↔ tProd (tConjTranspose U) U = tId r s := Iff.rfl

theorem isTOrthogonal_iff_bcirc {n s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    {U : Tensor3 n n s R} :
    IsTOrthogonal U ↔ bcirc U * (bcirc U)ᵀ = 1 ∧ (bcirc U)ᵀ * bcirc U = 1 := by
  rw [IsTOrthogonal, ← isTInverse_iff, isTInverse_iff_bcirc, bcirc_tTranspose]

theorem isTUnitary_iff_bcirc {n s : ℕ} [NeZero s] {R : Type*} [Semiring R] [Star R]
    {U : Tensor3 n n s R} :
    IsTUnitary U ↔ bcirc U * (bcirc U)ᴴ = 1 ∧ (bcirc U)ᴴ * bcirc U = 1 := by
  rw [IsTUnitary, ← isTInverse_iff, isTInverse_iff_bcirc, bcirc_tConjTranspose]

theorem hasTOrthogonalCols_iff_bcirc {n r s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    {U : Tensor3 n r s R} : HasTOrthogonalCols U ↔ (bcirc U)ᵀ * bcirc U = 1 := by
  rw [hasTOrthogonalCols_iff, ← bcirc_inj, bcirc_tProd, bcirc_tTranspose, bcirc_tId]

theorem hasTUnitaryCols_iff_bcirc {n r s : ℕ} [NeZero s] {R : Type*} [Semiring R] [Star R]
    {U : Tensor3 n r s R} : HasTUnitaryCols U ↔ (bcirc U)ᴴ * bcirc U = 1 := by
  rw [hasTUnitaryCols_iff, ← bcirc_inj, bcirc_tProd, bcirc_tConjTranspose, bcirc_tId]

theorem IsTOrthogonal.isTInverse_tTranspose {n s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] [One R] {U : Tensor3 n n s R} (h : IsTOrthogonal U) :
    IsTInverse U (tTranspose U) := h

theorem IsTUnitary.isTInverse_tConjTranspose {n s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] [One R] [Star R] {U : Tensor3 n n s R} (h : IsTUnitary U) :
    IsTInverse U (tConjTranspose U) := h

theorem isTOrthogonal_tTranspose {n s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] [One R] {U : Tensor3 n n s R} (h : IsTOrthogonal U) :
    IsTOrthogonal (tTranspose U) := by
  rw [IsTOrthogonal, tTranspose_tTranspose]; exact ⟨h.2, h.1⟩
alias IsTOrthogonal.tTranspose := isTOrthogonal_tTranspose

theorem isTUnitary_tConjTranspose {n s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] [One R] [InvolutiveStar R]
    {U : Tensor3 n n s R} (h : IsTUnitary U) : IsTUnitary (tConjTranspose U) := by
  rw [IsTUnitary, tConjTranspose_tConjTranspose]; exact ⟨h.2, h.1⟩
alias IsTUnitary.tConjTranspose := isTUnitary_tConjTranspose

theorem isTOrthogonal_tProd {n s : ℕ} [NeZero s] {R : Type*} [CommSemiring R]
    {U V : Tensor3 n n s R} (hU : IsTOrthogonal U) (hV : IsTOrthogonal V) :
    IsTOrthogonal (tProd U V) := by
  refine ⟨?_, ?_⟩
  · rw [tTranspose_tProd, tProd_assoc, ← tProd_assoc V, hV.1, tId_tProd, hU.1]
  · rw [tTranspose_tProd, tProd_assoc, ← tProd_assoc (tTranspose U), hU.2, tId_tProd, hV.2]
alias IsTOrthogonal.tProd := isTOrthogonal_tProd

theorem isTUnitary_tProd {n s : ℕ} [NeZero s] {R : Type*} [Semiring R] [StarRing R]
    {U V : Tensor3 n n s R} (hU : IsTUnitary U) (hV : IsTUnitary V) :
    IsTUnitary (tProd U V) := by
  refine ⟨?_, ?_⟩
  · rw [tConjTranspose_tProd, tProd_assoc, ← tProd_assoc V, hV.1, tId_tProd, hU.1]
  · rw [tConjTranspose_tProd, tProd_assoc, ← tProd_assoc (tConjTranspose U), hU.2, tId_tProd, hV.2]
alias IsTUnitary.tProd := isTUnitary_tProd

theorem isTOrthogonal_tId {n s : ℕ} [NeZero s] {R : Type*} [Semiring R] :
    IsTOrthogonal (tId n s : Tensor3 n n s R) := by simp [IsTOrthogonal]
theorem isTUnitary_tId {n s : ℕ} [NeZero s] {R : Type*} [Semiring R] [StarRing R] :
    IsTUnitary (tId n s : Tensor3 n n s R) := by simp [IsTUnitary]
theorem IsTOrthogonal.hasTOrthogonalCols {n s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] [One R] {U : Tensor3 n n s R} (h : IsTOrthogonal U) :
    HasTOrthogonalCols U := h.2
theorem IsTUnitary.hasTUnitaryCols {n s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] [One R] [Star R] {U : Tensor3 n n s R} (h : IsTUnitary U) :
    HasTUnitaryCols U := h.2

/-! ### 6. Row, column, and `2 × 2` block tensors -/

/-- Row block tensor `[\mathscr{A}\ \mathscr{B}] \in R^{n \times (m + h) \times s}` formed by
concatenating `\mathscr{A}` and `\mathscr{B}` along the second mode. -/
def rowBlockTensor {n m h s : ℕ} {R : Type*}
    (A : Tensor3 n m s R) (B : Tensor3 n h s R) : Tensor3 n (m + h) s R :=
  fun k ↦ Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ A k i j₁) (fun j₂ ↦ B k i j₂) j
theorem rowBlockTensor_def {n m h s : ℕ} {R : Type*}
    (A : Tensor3 n m s R) (B : Tensor3 n h s R) :
    rowBlockTensor A B =
      fun k ↦ Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ A k i j₁) (fun j₂ ↦ B k i j₂) j := rfl
@[simp, grind =] theorem rowBlockTensor_apply_castAdd {n m h s : ℕ} {R : Type*}
    (A : Tensor3 n m s R) (B : Tensor3 n h s R) (k : Fin s) (i : Fin n) (j : Fin m) :
    rowBlockTensor A B k i (Fin.castAdd h j) = A k i j := by simp [rowBlockTensor]
@[simp, grind =] theorem rowBlockTensor_apply_natAdd {n m h s : ℕ} {R : Type*}
    (A : Tensor3 n m s R) (B : Tensor3 n h s R) (k : Fin s) (i : Fin n) (j : Fin h) :
    rowBlockTensor A B k i (Fin.natAdd m j) = B k i j := by simp [rowBlockTensor]

/-- Column block tensor `[\mathscr{A}; \mathscr{B}] \in R^{(n + h) \times m \times s}` formed by
concatenating `\mathscr{A}` and `\mathscr{B}` along the first mode. -/
def colBlockTensor {n h m s : ℕ} {R : Type*}
    (A : Tensor3 n m s R) (B : Tensor3 h m s R) : Tensor3 (n + h) m s R :=
  fun k ↦ Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ A k i₁ j) (fun i₂ ↦ B k i₂ j) i
theorem colBlockTensor_def {n h m s : ℕ} {R : Type*}
    (A : Tensor3 n m s R) (B : Tensor3 h m s R) :
    colBlockTensor A B =
      fun k ↦ Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ A k i₁ j) (fun i₂ ↦ B k i₂ j) i := rfl
@[simp, grind =] theorem colBlockTensor_apply_castAdd {n h m s : ℕ} {R : Type*}
    (A : Tensor3 n m s R) (B : Tensor3 h m s R) (k : Fin s) (i : Fin n) (j : Fin m) :
    colBlockTensor A B k (Fin.castAdd h i) j = A k i j := by simp [colBlockTensor]
@[simp, grind =] theorem colBlockTensor_apply_natAdd {n h m s : ℕ} {R : Type*}
    (A : Tensor3 n m s R) (B : Tensor3 h m s R) (k : Fin s) (i : Fin h) (j : Fin m) :
    colBlockTensor A B k (Fin.natAdd n i) j = B k i j := by simp [colBlockTensor]

/-- Four-block `2 × 2` partitioned third-order tensor in `R^{(n₁ + n₂) \times (m₁ + m₂) \times s}`
assembled from four frontal-slice-compatible sub-tensors. -/
def fromBlocksTensor {n₁ n₂ m₁ m₂ s : ℕ} {R : Type*}
    (A₁₁ : Tensor3 n₁ m₁ s R) (A₁₂ : Tensor3 n₁ m₂ s R)
    (A₂₁ : Tensor3 n₂ m₁ s R) (A₂₂ : Tensor3 n₂ m₂ s R) : Tensor3 (n₁ + n₂) (m₁ + m₂) s R :=
  colBlockTensor (rowBlockTensor A₁₁ A₁₂) (rowBlockTensor A₂₁ A₂₂)
theorem fromBlocksTensor_def {n₁ n₂ m₁ m₂ s : ℕ} {R : Type*}
    (A₁₁ : Tensor3 n₁ m₁ s R) (A₁₂ : Tensor3 n₁ m₂ s R)
    (A₂₁ : Tensor3 n₂ m₁ s R) (A₂₂ : Tensor3 n₂ m₂ s R) :
    fromBlocksTensor A₁₁ A₁₂ A₂₁ A₂₂ =
      colBlockTensor (rowBlockTensor A₁₁ A₁₂) (rowBlockTensor A₂₁ A₂₂) := rfl

theorem colBlockTensor_rowBlockTensor {n₁ n₂ m₁ m₂ s : ℕ} {R : Type*}
    (A₁₁ : Tensor3 n₁ m₁ s R) (A₁₂ : Tensor3 n₁ m₂ s R)
    (A₂₁ : Tensor3 n₂ m₁ s R) (A₂₂ : Tensor3 n₂ m₂ s R) :
    colBlockTensor (rowBlockTensor A₁₁ A₁₂) (rowBlockTensor A₂₁ A₂₂) =
      rowBlockTensor (colBlockTensor A₁₁ A₂₁) (colBlockTensor A₁₂ A₂₂) := by
  ext k i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;> simp

theorem tTranspose_rowBlockTensor {n m h s : ℕ} {R : Type*}
    (A : Tensor3 n m s R) (B : Tensor3 n h s R) :
    tTranspose (rowBlockTensor A B) = colBlockTensor (tTranspose A) (tTranspose B) := by
  ext k i j; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp

theorem tTranspose_colBlockTensor {n h m s : ℕ} {R : Type*}
    (A : Tensor3 n m s R) (B : Tensor3 h m s R) :
    tTranspose (colBlockTensor A B) = rowBlockTensor (tTranspose A) (tTranspose B) := by
  ext k i j; refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;> simp

theorem tProd_rowBlockTensor {n m h₁ h₂ s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Tensor3 n m s R) (B₁ : Tensor3 m h₁ s R) (B₂ : Tensor3 m h₂ s R) :
    tProd A (rowBlockTensor B₁ B₂) = rowBlockTensor (tProd A B₁) (tProd A B₂) := by
  ext k i j
  refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;>
    simp [tProd_frontalSlice, Matrix.sum_apply, Matrix.mul_apply]

theorem colBlockTensor_tProd {n₁ n₂ m h s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A₁ : Tensor3 n₁ m s R) (A₂ : Tensor3 n₂ m s R) (B : Tensor3 m h s R) :
    tProd (colBlockTensor A₁ A₂) B = colBlockTensor (tProd A₁ B) (tProd A₂ B) := by
  ext k i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    simp [tProd_frontalSlice, Matrix.sum_apply, Matrix.mul_apply]

theorem tProd_rowBlockTensor_colBlockTensor {n m₁ m₂ h s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R]
    (A₁ : Tensor3 n m₁ s R) (A₂ : Tensor3 n m₂ s R)
    (B₁ : Tensor3 m₁ h s R) (B₂ : Tensor3 m₂ h s R) :
    tProd (rowBlockTensor A₁ A₂) (colBlockTensor B₁ B₂) = tProd A₁ B₁ + tProd A₂ B₂ := by
  ext k i j
  simp only [tProd_frontalSlice, Pi.add_apply, Matrix.add_apply, Matrix.sum_apply,
    ← Finset.sum_add_distrib, Matrix.mul_apply, Fin.sum_univ_add,
    rowBlockTensor_apply_castAdd, rowBlockTensor_apply_natAdd,
    colBlockTensor_apply_castAdd, colBlockTensor_apply_natAdd]

theorem tProd_fromBlocksTensor {n₁ n₂ m₁ m₂ h₁ h₂ s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R]
    (A₁₁ : Tensor3 n₁ m₁ s R) (A₁₂ : Tensor3 n₁ m₂ s R)
    (A₂₁ : Tensor3 n₂ m₁ s R) (A₂₂ : Tensor3 n₂ m₂ s R)
    (B₁₁ : Tensor3 m₁ h₁ s R) (B₁₂ : Tensor3 m₁ h₂ s R)
    (B₂₁ : Tensor3 m₂ h₁ s R) (B₂₂ : Tensor3 m₂ h₂ s R) :
    tProd (fromBlocksTensor A₁₁ A₁₂ A₂₁ A₂₂) (fromBlocksTensor B₁₁ B₁₂ B₂₁ B₂₂) =
      fromBlocksTensor
        (tProd A₁₁ B₁₁ + tProd A₁₂ B₂₁) (tProd A₁₁ B₁₂ + tProd A₁₂ B₂₂)
        (tProd A₂₁ B₁₁ + tProd A₂₂ B₂₁) (tProd A₂₁ B₁₂ + tProd A₂₂ B₂₂) := by
  rw [fromBlocksTensor_def, fromBlocksTensor_def, colBlockTensor_tProd,
    colBlockTensor_rowBlockTensor B₁₁ B₁₂ B₂₁ B₂₂, tProd_rowBlockTensor, tProd_rowBlockTensor,
    tProd_rowBlockTensor_colBlockTensor, tProd_rowBlockTensor_colBlockTensor,
    tProd_rowBlockTensor_colBlockTensor, tProd_rowBlockTensor_colBlockTensor,
    fromBlocksTensor_def]

/-! ### 7. F-diagonal tensors, Kronecker DFT diagonalization, T-SVD, T-EVD, and fractional powers -/

/-- A third-order tensor `\mathscr{S} \in R^{n \times m \times s}` is **F-rectangle diagonal** if
every frontal slice has zero entries off the main rectangular diagonal `(i : ℕ) = (j : ℕ)`. -/
def IsFRectDiag {n m s : ℕ} {R : Type*} [Zero R] (S : Tensor3 n m s R) : Prop :=
  ∀ (k : Fin s) (i : Fin n) (j : Fin m), (i : ℕ) ≠ (j : ℕ) → S k i j = 0
theorem isFRectDiag_def {n m s : ℕ} {R : Type*} [Zero R] (S : Tensor3 n m s R) :
    IsFRectDiag S ↔ ∀ (k : Fin s) (i : Fin n) (j : Fin m), (i : ℕ) ≠ (j : ℕ) → S k i j = 0 :=
  Iff.rfl
@[simp, grind =] theorem isFRectDiag_iff {n m s : ℕ} {R : Type*} [Zero R] {S : Tensor3 n m s R} :
    IsFRectDiag S ↔ ∀ (k : Fin s) (i : Fin n) (j : Fin m), (i : ℕ) ≠ (j : ℕ) → S k i j = 0 :=
  Iff.rfl

/-- A square third-order tensor `\mathscr{D} \in R^{n \times n \times s}` is **F-diagonal** if
every frontal slice is a diagonal matrix (`i ≠ j → D k i j = 0`). -/
def IsFDiag {n s : ℕ} {R : Type*} [Zero R] (D : Tensor3 n n s R) : Prop :=
  ∀ (k : Fin s) (i j : Fin n), i ≠ j → D k i j = 0
theorem isFDiag_def {n s : ℕ} {R : Type*} [Zero R] (D : Tensor3 n n s R) :
    IsFDiag D ↔ ∀ (k : Fin s) (i j : Fin n), i ≠ j → D k i j = 0 := Iff.rfl
@[simp, grind =] theorem isFDiag_iff {n s : ℕ} {R : Type*} [Zero R] {D : Tensor3 n n s R} :
    IsFDiag D ↔ ∀ (k : Fin s) (i j : Fin n), i ≠ j → D k i j = 0 := Iff.rfl

theorem isFDiag_iff_isFRectDiag {n s : ℕ} {R : Type*} [Zero R] {D : Tensor3 n n s R} :
    IsFDiag D ↔ IsFRectDiag D :=
  ⟨fun h k i j hij ↦ h k i j fun h' ↦ hij (congrArg Fin.val h'),
   fun h k i j hij ↦ h k i j (Fin.val_ne_of_ne hij)⟩

/-- The `j`-th singular tuple `\mathscr{S}_{jj:} \in R^s` of a third-order tensor
`\mathscr{S} \in R^{n \times m \times s}` for `j : Fin (min n m)`. -/
def singularTuple {n m s : ℕ} {R : Type*} (S : Tensor3 n m s R) (j : Fin (min n m)) : Fin s → R :=
  fun k ↦ S k (Fin.castLE (Nat.min_le_left n m) j) (Fin.castLE (Nat.min_le_right n m) j)
theorem singularTuple_def {n m s : ℕ} {R : Type*} (S : Tensor3 n m s R) (j : Fin (min n m)) :
    singularTuple S j =
      fun k ↦ S k (Fin.castLE (Nat.min_le_left n m) j) (Fin.castLE (Nat.min_le_right n m) j) := rfl
@[simp, grind =] theorem singularTuple_apply {n m s : ℕ} {R : Type*} (S : Tensor3 n m s R)
    (j : Fin (min n m)) (k : Fin s) :
    singularTuple S j k =
      S k (Fin.castLE (Nat.min_le_left n m) j) (Fin.castLE (Nat.min_le_right n m) j) := rfl

/-- The `j`-th eigentuple `\mathscr{D}_{jj:} \in R^s` of a square third-order tensor
`\mathscr{D} \in R^{n \times n \times s}`. -/
def eigenTuple {n s : ℕ} {R : Type*} (D : Tensor3 n n s R) (j : Fin n) : Fin s → R :=
  fun k ↦ D k j j
theorem eigenTuple_def {n s : ℕ} {R : Type*} (D : Tensor3 n n s R) (j : Fin n) :
    eigenTuple D j = fun k ↦ D k j j := rfl
@[simp, grind =] theorem eigenTuple_apply {n s : ℕ} {R : Type*} (D : Tensor3 n n s R)
    (j : Fin n) (k : Fin s) : eigenTuple D j k = D k j j := rfl

/-- The `k`-th Fourier frequency block `\textbf{A}_k \in \mathbb{C}^{n \times m}` of a complex
third-order tensor `\mathscr{A}` under the Kronecker discrete Fourier transform. -/
noncomputable def fourierBlock {n m s : ℕ} (A : Tensor3 n m s ℂ) (k : Fin s) :
    Matrix (Fin n) (Fin m) ℂ := Matrix.blockCirculantFreq A k
theorem fourierBlock_def {n m s : ℕ} (A : Tensor3 n m s ℂ) (k : Fin s) :
    fourierBlock A k = Matrix.blockCirculantFreq A k := rfl
@[simp, grind =] theorem fourierBlock_apply {n m s : ℕ} (A : Tensor3 n m s ℂ)
    (k : Fin s) (i : Fin n) (j : Fin m) :
    fourierBlock A k i j =
      ∑ d : Fin s,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (s : ℂ)) * A d i j :=
  Matrix.blockCirculantFreq_apply A k i j

/-- The `k`-th Fourier frequency block of a real third-order tensor `\mathscr{A} \in \mathbb{R}^{n
\times m \times s}`. -/
noncomputable def realFourierBlock {n m s : ℕ} (A : Tensor3 n m s ℝ) (k : Fin s) :
    Matrix (Fin n) (Fin m) ℂ := fourierBlock (mapTensor3 Complex.ofReal A) k
theorem realFourierBlock_def {n m s : ℕ} (A : Tensor3 n m s ℝ) (k : Fin s) :
    realFourierBlock A k = fourierBlock (mapTensor3 Complex.ofReal A) k := rfl

/-- Inverse discrete Fourier transform along the third mode, reconstructing a third-order tensor
from its `s` Fourier frequency blocks `B : Fin s → Matrix (Fin n) (Fin m) ℂ`. -/
noncomputable def invFourierTensor {n m s : ℕ} (B : Fin s → Matrix (Fin n) (Fin m) ℂ) :
    Tensor3 n m s ℂ :=
  fun (d : Fin s) ↦ (s : ℂ)⁻¹ •
    ∑ k : Fin s, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (s : ℂ)) • B k
theorem invFourierTensor_def {n m s : ℕ} (B : Fin s → Matrix (Fin n) (Fin m) ℂ) (d : Fin s) :
    invFourierTensor B d =
      (s : ℂ)⁻¹ •
        ∑ k : Fin s, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (s : ℂ)) • B k :=
  rfl
@[simp, grind =] theorem invFourierTensor_apply {n m s : ℕ} (B : Fin s → Matrix (Fin n) (Fin m) ℂ)
    (d : Fin s) (i : Fin n) (j : Fin m) :
    invFourierTensor B d i j =
      (s : ℂ)⁻¹ *
        ∑ k : Fin s,
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (s : ℂ)) * B k i j := by
  rw [invFourierTensor_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]; rfl

/-- **Kronecker DFT block-diagonalization of `\xi(\mathscr{A})`**:
`(\textbf{F}_s \otimes \textbf{I}_n) \xi(\mathscr{A}) (\textbf{F}_s^* \otimes \textbf{I}_m) =
\mathrm{blkdiag}(\textbf{A}_1, \dots, \textbf{A}_s)`. -/
theorem dft_kronecker_bcirc_mul_conjTranspose {n m s : ℕ} [NeZero s] (A : Tensor3 n m s ℂ) :
    (Matrix.posDFTMatrix s ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * bcirc A *
        ((Matrix.posDFTMatrix s)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) =
      Matrix.blockDiagRect (fourierBlock A) :=
  Matrix.posDFTMatrix_kronecker_one_mul_blockCirculant_mul_conjTranspose A

/-- Inverse Kronecker DFT factorization of `\xi(\mathscr{A})`. -/
theorem bcirc_eq_conjTranspose_dft_kronecker_mul_blockDiagRect {n m s : ℕ} [NeZero s]
    (A : Tensor3 n m s ℂ) :
    bcirc A =
      ((Matrix.posDFTMatrix s)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        Matrix.blockDiagRect (fourierBlock A) *
        (Matrix.posDFTMatrix s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) :=
  Matrix.blockCirculant_eq_conjTranspose_posDFTMatrix_mul_blockDiagRect A

private lemma conjTranspose_posDFTMatrix_mul_posDFTMatrix_entry {s : ℕ} [NeZero s]
    (i j k : Fin s) :
    (Matrix.posDFTMatrix s)ᴴ i k * Matrix.posDFTMatrix s k j =
      (s : ℂ)⁻¹ *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((i - j : Fin s) : ℂ) / (s : ℂ)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  rw [Matrix.conjTranspose_apply, Matrix.posDFTMatrix_apply, Matrix.posDFTMatrix_apply,
    RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
  have hsqrt : ((Real.sqrt s : ℂ)⁻¹) * ((Real.sqrt s : ℂ)⁻¹) = (s : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hs_pos.le, Complex.ofReal_natCast]
  have hconj :
      starRingEnd ℂ (2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (s : ℂ)) =
        -2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (s : ℂ) := by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]; ring
  rw [hconj]
  have hexp :
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (s : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (s : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((i - j : Fin s) : ℂ) / (s : ℂ)) := by
    rcases le_or_gt (j : ℕ) i with hij | hij
    · have hsub : ((i - j : Fin s) : ℕ) = (i : ℕ) - j := by
        have hi := i.isLt
        rw [Fin.val_sub, show s - j.val + i.val = (i.val - j.val) + s by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [← Complex.exp_add]; congr 1; rw [hsub, Nat.cast_sub hij]; ring
    · have hsub : ((i - j : Fin s) : ℕ) = s + (i : ℕ) - j := by
        have hj := j.isLt
        rw [Fin.val_sub, show s - j.val + i.val = s + i.val - j.val by omega,
          Nat.mod_eq_of_lt (by omega)]
      have hle : (j : ℕ) ≤ s + i := by omega
      rw [hsub, Nat.cast_sub hle, Nat.cast_add]
      have hsplit :
          -2 * Real.pi * Complex.I * (k : ℂ) * ((s : ℂ) + (i : ℂ) - (j : ℂ)) / (s : ℂ) =
            (-2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (s : ℂ) +
              2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (s : ℂ)) +
            ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hs_ne]; push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  calc
    (Real.sqrt s : ℂ)⁻¹ *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (s : ℂ)) *
        ((Real.sqrt s : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (s : ℂ)))
      = ((Real.sqrt s : ℂ)⁻¹ * (Real.sqrt s : ℂ)⁻¹) *
          (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (s : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (s : ℂ))) := by ring
    _ = (s : ℂ)⁻¹ *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((i - j : Fin s) : ℂ) / (s : ℂ)) := by
      rw [hsqrt, hexp]

/-- Block circulant of `invFourierTensor B` equals the inverse Kronecker DFT sandwich of
`Matrix.blockDiagRect B`. -/
theorem bcirc_invFourierTensor {n m s : ℕ} [NeZero s]
    (B : Fin s → Matrix (Fin n) (Fin m) ℂ) :
    bcirc (invFourierTensor B) =
      ((Matrix.posDFTMatrix s)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        Matrix.blockDiagRect B *
        (Matrix.posDFTMatrix s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  ext ⟨i, a⟩ ⟨j, c⟩
  rw [bcirc_apply, invFourierTensor_apply, Matrix.mul_kronecker_one_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.kronecker_one_mul_apply, Finset.sum_eq_single k]
  · simp only [Matrix.blockDiagRect_apply, ↓reduceIte]
    linear_combination B k a c * (conjTranspose_posDFTMatrix_mul_posDFTMatrix_entry i j k).symm
  · intro l _ hlk; simp [Matrix.blockDiagRect_apply, hlk]
  · exact fun hm ↦ absurd (Finset.mem_univ k) hm

@[simp] theorem fourierBlock_invFourierTensor {n m s : ℕ} [NeZero s]
    (B : Fin s → Matrix (Fin n) (Fin m) ℂ) : fourierBlock (invFourierTensor B) = B := by
  have hleft :
      (Matrix.posDFTMatrix s ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        ((Matrix.posDFTMatrix s)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.posDFTMatrix_mul_conjTranspose_self s, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hright :
      (Matrix.posDFTMatrix s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        ((Matrix.posDFTMatrix s)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.posDFTMatrix_mul_conjTranspose_self s, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hdiag : Matrix.blockDiagRect (fourierBlock (invFourierTensor B)) =
      Matrix.blockDiagRect B := by
    rw [← dft_kronecker_bcirc_mul_conjTranspose, bcirc_invFourierTensor]
    simp only [Matrix.mul_assoc]
    rw [hright, Matrix.mul_one, ← Matrix.mul_assoc, hleft, Matrix.one_mul]
  ext k a c
  simpa [Matrix.blockDiagRect_apply] using congrFun (congrFun hdiag (k, a)) (k, c)

@[simp] theorem invFourierTensor_fourierBlock {n m s : ℕ} [NeZero s] (A : Tensor3 n m s ℂ) :
    invFourierTensor (fourierBlock A) = A := by
  apply bcirc_injective
  rw [bcirc_invFourierTensor, ← bcirc_eq_conjTranspose_dft_kronecker_mul_blockDiagRect]

theorem eq_of_fourierBlock_eq {n m s : ℕ} [NeZero s] {A B : Tensor3 n m s ℂ}
    (h : ∀ k : Fin s, fourierBlock A k = fourierBlock B k) : A = B := by
  calc
    A = invFourierTensor (fourierBlock A) := (invFourierTensor_fourierBlock A).symm
    _ = invFourierTensor (fourierBlock B) := congrArg invFourierTensor (funext h)
    _ = B := invFourierTensor_fourierBlock B

@[simp] theorem fourierBlock_zero {n m s : ℕ} (k : Fin s) :
    fourierBlock (0 : Tensor3 n m s ℂ) k = 0 := by ext i j; simp

theorem fourierBlock_add {n m s : ℕ} (A B : Tensor3 n m s ℂ) (k : Fin s) :
    fourierBlock (A + B) k = fourierBlock A k + fourierBlock B k := by
  ext i j; simp [fourierBlock_apply, mul_add, Finset.sum_add_distrib]

theorem fourierBlock_sub {n m s : ℕ} (A B : Tensor3 n m s ℂ) (k : Fin s) :
    fourierBlock (A - B) k = fourierBlock A k - fourierBlock B k := by
  ext i j; simp [fourierBlock_apply, mul_sub, Finset.sum_sub_distrib]

/-- Pointwise matrix multiplication of Fourier frequency blocks under the T-product. -/
theorem fourierBlock_tProd {n m h s : ℕ} (A : Tensor3 n m s ℂ) (B : Tensor3 m h s ℂ)
    (k : Fin s) : fourierBlock (tProd A B) k = fourierBlock A k * fourierBlock B k := by
  have : NeZero s := ⟨(Fin.pos k).ne'⟩
  have hmid :
      ((Matrix.posDFTMatrix s)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        (Matrix.posDFTMatrix s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.posDFTMatrix_conjTranspose_mul_self s, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hdiag :
      Matrix.blockDiagRect (fourierBlock (tProd A B)) =
        Matrix.blockDiagRect (fun l ↦ fourierBlock A l * fourierBlock B l) := by
    rw [← dft_kronecker_bcirc_mul_conjTranspose, bcirc_tProd, ← Matrix.blockDiagRect_mul,
      ← dft_kronecker_bcirc_mul_conjTranspose A, ← dft_kronecker_bcirc_mul_conjTranspose B]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((Matrix.posDFTMatrix s)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))
      (Matrix.posDFTMatrix s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)), hmid, Matrix.one_mul]
  ext a c
  simpa [Matrix.blockDiagRect_apply] using congrFun (congrFun hdiag (k, a)) (k, c)

@[simp] theorem fourierBlock_tId {n s : ℕ} [NeZero s] (k : Fin s) :
    fourierBlock (tId n s) k = 1 := by
  have hdiag :
      Matrix.blockDiagRect (fourierBlock (tId n s)) =
        Matrix.blockDiagRect (fun _ : Fin s ↦ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [← dft_kronecker_bcirc_mul_conjTranspose, bcirc_tId, Matrix.mul_one,
      ← Matrix.mul_kronecker_mul, Matrix.posDFTMatrix_mul_conjTranspose_self s, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.blockDiagRect_one]
  ext a c
  simpa [Matrix.blockDiagRect_apply] using congrFun (congrFun hdiag (k, a)) (k, c)

@[simp] theorem fourierBlock_tConjTranspose {n m s : ℕ} (A : Tensor3 n m s ℂ) (k : Fin s) :
    fourierBlock (tConjTranspose A) k = (fourierBlock A k)ᴴ :=
  Matrix.blockCirculantFreq_conjTranspose_neg A k

theorem isFRectDiag_invFourierTensor {n m s : ℕ} {B : Fin s → Matrix (Fin n) (Fin m) ℂ}
    (hB : ∀ (k : Fin s) (i : Fin n) (j : Fin m), (i : ℕ) ≠ (j : ℕ) → B k i j = 0) :
    IsFRectDiag (invFourierTensor B) := fun d i j hij ↦ by
  rw [invFourierTensor_apply]; simp [hB _ i j hij]

theorem isFDiag_invFourierTensor {n s : ℕ} {B : Fin s → Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ (k : Fin s) (i j : Fin n), i ≠ j → B k i j = 0) :
    IsFDiag (invFourierTensor B) := fun d i j hij ↦ by
  rw [invFourierTensor_apply]; simp [hB _ i j hij]

theorem isTUnitary_invFourierTensor {n s : ℕ} [NeZero s]
    {U : Fin s → Matrix (Fin n) (Fin n) ℂ}
    (hU : ∀ k : Fin s, U k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    IsTUnitary (invFourierTensor U) := by
  refine ⟨eq_of_fourierBlock_eq fun k ↦ ?_, eq_of_fourierBlock_eq fun k ↦ ?_⟩
  · rw [fourierBlock_tProd, fourierBlock_tConjTranspose, fourierBlock_invFourierTensor,
      fourierBlock_tId, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp (hU k)]
  · rw [fourierBlock_tProd, fourierBlock_tConjTranspose, fourierBlock_invFourierTensor,
      fourierBlock_tId, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp (hU k)]

/-- Real **T-singular value decomposition (T-SVD)** predicate: `\mathscr{U}` and `\mathscr{V}` are
T-orthogonal, `\mathscr{S}` is F-rectangle diagonal, and
`\mathscr{A} = \mathscr{U} \circledast \mathscr{S} \circledast \mathscr{V}^\top`. -/
def IsTSVD {n m s : ℕ} (A : Tensor3 n m s ℝ) (U : Tensor3 n n s ℝ)
    (S : Tensor3 n m s ℝ) (V : Tensor3 m m s ℝ) : Prop :=
  IsTOrthogonal U ∧ IsTOrthogonal V ∧ IsFRectDiag S ∧ A = tProd (tProd U S) (tTranspose V)
theorem isTSVD_def {n m s : ℕ} (A : Tensor3 n m s ℝ) (U : Tensor3 n n s ℝ)
    (S : Tensor3 n m s ℝ) (V : Tensor3 m m s ℝ) :
    IsTSVD A U S V ↔
      IsTOrthogonal U ∧ IsTOrthogonal V ∧ IsFRectDiag S ∧ A = tProd (tProd U S) (tTranspose V) :=
  Iff.rfl

/-- Rank-`r` **truncated T-SVD** predicate: `\mathscr{U}` and `\mathscr{V}` have T-orthogonal
columns, `\mathscr{S} \in \mathbb{R}^{r \times r \times s}` is F-diagonal, and
`\mathscr{A} = \mathscr{U} \circledast \mathscr{S} \circledast \mathscr{V}^\top`. -/
def IsTruncatedTSVD {n m r s : ℕ} (A : Tensor3 n m s ℝ) (U : Tensor3 n r s ℝ)
    (S : Tensor3 r r s ℝ) (V : Tensor3 m r s ℝ) : Prop :=
  HasTOrthogonalCols U ∧ HasTOrthogonalCols V ∧ IsFDiag S ∧ A = tProd (tProd U S) (tTranspose V)
theorem isTruncatedTSVD_def {n m r s : ℕ} (A : Tensor3 n m s ℝ) (U : Tensor3 n r s ℝ)
    (S : Tensor3 r r s ℝ) (V : Tensor3 m r s ℝ) :
    IsTruncatedTSVD A U S V ↔
      HasTOrthogonalCols U ∧ HasTOrthogonalCols V ∧ IsFDiag S ∧
        A = tProd (tProd U S) (tTranspose V) :=
  Iff.rfl

/-- Complex **T-singular value decomposition (T-SVD)** predicate produced by the Fourier-domain
SVD algorithm: `\mathscr{U}` and `\mathscr{V}` are T-unitary, `\mathscr{S}` is F-rectangle
diagonal, and `\mathscr{A} = \mathscr{U} \circledast \mathscr{S} \circledast \mathscr{V}^*`. -/
def IsComplexTSVD {n m s : ℕ} (A : Tensor3 n m s ℂ) (U : Tensor3 n n s ℂ)
    (S : Tensor3 n m s ℂ) (V : Tensor3 m m s ℂ) : Prop :=
  IsTUnitary U ∧ IsTUnitary V ∧ IsFRectDiag S ∧ A = tProd (tProd U S) (tConjTranspose V)
theorem isComplexTSVD_def {n m s : ℕ} (A : Tensor3 n m s ℂ) (U : Tensor3 n n s ℂ)
    (S : Tensor3 n m s ℂ) (V : Tensor3 m m s ℂ) :
    IsComplexTSVD A U S V ↔
      IsTUnitary U ∧ IsTUnitary V ∧ IsFRectDiag S ∧ A = tProd (tProd U S) (tConjTranspose V) :=
  Iff.rfl

/-- **T-eigenvalue decomposition (T-EVD)** predicate: `\mathscr{A} = \mathscr{U} \circledast
\mathscr{D} \circledast \mathscr{U}^{-1}` with `\mathscr{D}` F-diagonal and `\mathscr{U}^{-1}` a
two-sided T-inverse of `\mathscr{U}`. -/
def IsTEVD {n s : ℕ} (A U D Uinv : Tensor3 n n s ℂ) : Prop :=
  IsTInverse U Uinv ∧ IsFDiag D ∧ A = tProd (tProd U D) Uinv
theorem isTEVD_def {n s : ℕ} (A U D Uinv : Tensor3 n n s ℂ) :
    IsTEVD A U D Uinv ↔ IsTInverse U Uinv ∧ IsFDiag D ∧ A = tProd (tProd U D) Uinv :=
  Iff.rfl

/-- **Existence of Fourier-domain T-SVD**: every third-order tensor `\mathscr{A} \in
\mathbb{C}^{n \times m \times s}` (`s ≠ 0`) admits a T-SVD constructed by taking the matrix SVD of
each Fourier frequency block `\textbf{A}_k` and applying the inverse Fourier transform. -/
theorem exists_complexTSVD {n m s : ℕ} [NeZero s] (A : Tensor3 n m s ℂ) :
    ∃ (U : Tensor3 n n s ℂ) (S : Tensor3 n m s ℂ) (V : Tensor3 m m s ℂ),
      IsComplexTSVD A U S V := by
  classical
  have hsvd : ∀ k : Fin s,
      ∃ (Uk : Matrix.unitaryGroup (Fin n) ℂ) (Vk : Matrix.unitaryGroup (Fin m) ℂ)
        (σk : Fin (min n m) → ℝ),
        Matrix.IsUnitaryFullSVD (fourierBlock A k) Uk σk Vk :=
    fun k ↦
      let ⟨Uk, Vk, σk, h, _⟩ := Matrix.exists_unitary_full_svd (fourierBlock A k)
      ⟨Uk, Vk, σk, h⟩
  choose Uk Vk σk hUk using hsvd
  let U : Tensor3 n n s ℂ := invFourierTensor fun k ↦ (Uk k : Matrix (Fin n) (Fin n) ℂ)
  let S : Tensor3 n m s ℂ :=
    invFourierTensor fun k ↦ Matrix.rectDiagMatrix fun i ↦ (σk k i : ℂ)
  let V : Tensor3 m m s ℂ := invFourierTensor fun k ↦ (Vk k : Matrix (Fin m) (Fin m) ℂ)
  refine ⟨U, S, V, isTUnitary_invFourierTensor fun k ↦ (Uk k).2,
    isTUnitary_invFourierTensor fun k ↦ (Vk k).2,
    isFRectDiag_invFourierTensor fun k i j hij ↦ by
      simp [Matrix.rectDiagMatrix_apply, hij], eq_of_fourierBlock_eq fun k ↦ ?_⟩
  rw [fourierBlock_tProd, fourierBlock_tProd, fourierBlock_tConjTranspose,
    fourierBlock_invFourierTensor, fourierBlock_invFourierTensor, fourierBlock_invFourierTensor]
  exact ((Matrix.isUnitaryFullSVD_def _ _ _ _).mp (hUk k)).2.2

/-- **Non-diagonality of `\xi(\mathscr{S})`**: an F-diagonal tensor `\mathscr{S}` need not have a
diagonal block-circulant matrix `\xi(\mathscr{S})`, distinguishing the T-SVD of `\mathscr{A}` from
the standard matrix SVD of `\xi(\mathscr{A})`. -/
theorem exists_isFDiag_not_isDiag_bcirc :
    ∃ S : Tensor3 1 1 2 ℝ, IsFDiag S ∧ ∀ d : Fin 2 × Fin 1 → ℝ, bcirc S ≠ Matrix.diagonal d := by
  refine ⟨fun _ ↦ 1, fun _ i j hij ↦ (hij (Subsingleton.elim i j)).elim, fun d hd ↦ ?_⟩
  have h01 := congrFun (congrFun hd (0, 0)) (1, 0)
  simp [bcirc_apply] at h01

/-- Fourier-domain principal F-diagonal square root `\mathscr{S}^{1/2} =
\xi^{-1}(\mathcal{F}^{-1}\{\mathcal{F}\{\xi(\mathscr{S})\}^{1/2}\})`. -/
noncomputable def fDiagSqrt {r s : ℕ} (S : Tensor3 r r s ℂ) : Tensor3 r r s ℂ :=
  invFourierTensor fun k ↦
    Matrix.diagonal fun i : Fin r ↦ (Real.sqrt (Matrix.diag (fourierBlock S k) i).re : ℂ)

/-- Fourier-domain inverse F-diagonal square root `\mathscr{S}^{-1/2} =
\xi^{-1}(\mathcal{F}^{-1}\{\mathcal{F}\{\xi(\mathscr{S})\}^{-1/2}\})`. -/
noncomputable def fDiagInvSqrt {r s : ℕ} (S : Tensor3 r r s ℂ) : Tensor3 r r s ℂ :=
  invFourierTensor fun k ↦
    Matrix.diagonal fun i : Fin r ↦ ((Real.sqrt (Matrix.diag (fourierBlock S k) i).re)⁻¹ : ℂ)

theorem isFDiag_fDiagSqrt {r s : ℕ} (S : Tensor3 r r s ℂ) : IsFDiag (fDiagSqrt S) :=
  isFDiag_invFourierTensor fun _ _ _ hij ↦ Matrix.diagonal_apply_ne _ hij

theorem isFDiag_fDiagInvSqrt {r s : ℕ} (S : Tensor3 r r s ℂ) : IsFDiag (fDiagInvSqrt S) :=
  isFDiag_invFourierTensor fun _ _ _ hij ↦ Matrix.diagonal_apply_ne _ hij

@[simp] theorem fourierBlock_fDiagSqrt {r s : ℕ} [NeZero s] (S : Tensor3 r r s ℂ) (k : Fin s) :
    fourierBlock (fDiagSqrt S) k =
      Matrix.diagonal fun i : Fin r ↦ (Real.sqrt (Matrix.diag (fourierBlock S k) i).re : ℂ) := by
  rw [fDiagSqrt, fourierBlock_invFourierTensor]

@[simp] theorem fourierBlock_fDiagInvSqrt {r s : ℕ} [NeZero s] (S : Tensor3 r r s ℂ) (k : Fin s) :
    fourierBlock (fDiagInvSqrt S) k =
      Matrix.diagonal fun i : Fin r ↦
        ((Real.sqrt (Matrix.diag (fourierBlock S k) i).re)⁻¹ : ℂ) := by
  rw [fDiagInvSqrt, fourierBlock_invFourierTensor]

@[simp] theorem tConjTranspose_fDiagSqrt {r s : ℕ} [NeZero s] (S : Tensor3 r r s ℂ) :
    tConjTranspose (fDiagSqrt S) = fDiagSqrt S := by
  refine eq_of_fourierBlock_eq fun k ↦ ?_
  rw [fourierBlock_tConjTranspose, fourierBlock_fDiagSqrt, Matrix.diagonal_conjTranspose]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  simp [RCLike.star_def]

@[simp] theorem tConjTranspose_fDiagInvSqrt {r s : ℕ} [NeZero s] (S : Tensor3 r r s ℂ) :
    tConjTranspose (fDiagInvSqrt S) = fDiagInvSqrt S := by
  refine eq_of_fourierBlock_eq fun k ↦ ?_
  rw [fourierBlock_tConjTranspose, fourierBlock_fDiagInvSqrt, Matrix.diagonal_conjTranspose]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  simp [RCLike.star_def]

/-- When the Fourier frequency blocks of `\mathscr{S}` are diagonal with nonnegative real entries
`\sigma_k`, `\mathscr{S}^{1/2} \circledast \mathscr{S}^{1/2} = \mathscr{S}`. -/
theorem tProd_fDiagSqrt_self {r s : ℕ} [NeZero s] {S : Tensor3 r r s ℂ}
    {σ : Fin s → Fin r → ℝ}
    (hS : ∀ k : Fin s, fourierBlock S k = Matrix.diagonal fun i ↦ (σ k i : ℂ))
    (hσ : ∀ (k : Fin s) (i : Fin r), 0 ≤ σ k i) :
    tProd (fDiagSqrt S) (fDiagSqrt S) = S := by
  refine eq_of_fourierBlock_eq fun k ↦ ?_
  rw [fourierBlock_tProd, fourierBlock_fDiagSqrt, Matrix.diagonal_mul_diagonal, hS k]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ k i)]

/-- When the Fourier frequency blocks of `\mathscr{S}` are diagonal with strictly positive real
entries `\sigma_k`, `\mathscr{S}^{1/2} \circledast \mathscr{S}^{-1/2} = \mathscr{I}`. -/
theorem tProd_fDiagSqrt_fDiagInvSqrt {r s : ℕ} [NeZero s] {S : Tensor3 r r s ℂ}
    {σ : Fin s → Fin r → ℝ}
    (hS : ∀ k : Fin s, fourierBlock S k = Matrix.diagonal fun i ↦ (σ k i : ℂ))
    (hσ : ∀ (k : Fin s) (i : Fin r), 0 < σ k i) :
    tProd (fDiagSqrt S) (fDiagInvSqrt S) = tId r s := by
  refine eq_of_fourierBlock_eq fun k ↦ ?_
  rw [fourierBlock_tProd, fourierBlock_fDiagSqrt, fourierBlock_fDiagInvSqrt,
    Matrix.diagonal_mul_diagonal, fourierBlock_tId, hS k, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  have hne : (Real.sqrt (σ k i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hσ k i)).ne'
  simp [hne]

/-- When the Fourier frequency blocks of `\mathscr{S}` are diagonal with strictly positive real
entries `\sigma_k`, `\mathscr{S}^{-1/2} \circledast \mathscr{S}^{1/2} = \mathscr{I}`. -/
theorem tProd_fDiagInvSqrt_fDiagSqrt {r s : ℕ} [NeZero s] {S : Tensor3 r r s ℂ}
    {σ : Fin s → Fin r → ℝ}
    (hS : ∀ k : Fin s, fourierBlock S k = Matrix.diagonal fun i ↦ (σ k i : ℂ))
    (hσ : ∀ (k : Fin s) (i : Fin r), 0 < σ k i) :
    tProd (fDiagInvSqrt S) (fDiagSqrt S) = tId r s := by
  refine eq_of_fourierBlock_eq fun k ↦ ?_
  rw [fourierBlock_tProd, fourierBlock_fDiagSqrt, fourierBlock_fDiagInvSqrt,
    Matrix.diagonal_mul_diagonal, fourierBlock_tId, hS k, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  have hne : (Real.sqrt (σ k i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hσ k i)).ne'
  simp [hne]

/-! ### 8. Discrete-time LTI system and input-output TPDS -/

/-- Discrete-time input-output linear time-invariant (LTI) dynamical system
`\textbf{x}(t+1) = \textbf{A}\textbf{x}(t) + \textbf{B}\textbf{u}(t)`,
`\textbf{y}(t) = \textbf{C}\textbf{x}(t)` with state dimension `n`, input dimension `m`, and
output dimension `l`. -/
structure LinearSystem (n m l : ℕ) (R : Type*) where
  /-- State transition matrix `\textbf{A} \in R^{n \times n}`. -/
  A : Matrix (Fin n) (Fin n) R
  /-- Control input matrix `\textbf{B} \in R^{n \times m}`. -/
  B : Matrix (Fin n) (Fin m) R
  /-- Output observation matrix `\textbf{C} \in R^{l \times n}`. -/
  C : Matrix (Fin l) (Fin n) R

/-- One-step state update `\textbf{A}\textbf{x} + \textbf{B}\textbf{u}` of a discrete-time LTI
system. -/
def LinearSystem.step {n m l : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : LinearSystem n m l R) (x : Fin n → R) (u : Fin m → R) : Fin n → R :=
  sys.A *ᵥ x + sys.B *ᵥ u

/-- Output map `\textbf{C}\textbf{x}` of a discrete-time LTI system. -/
def LinearSystem.output {n m l : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : LinearSystem n m l R) (x : Fin n → R) : Fin l → R :=
  sys.C *ᵥ x

/-- State trajectory `\textbf{x}(t)` of a discrete-time LTI system from initial state `x₀` under
input sequence `u`. -/
def LinearSystem.state {n m l : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : LinearSystem n m l R) (x₀ : Fin n → R) (u : ℕ → Fin m → R) : ℕ → Fin n → R
  | 0 => x₀
  | t + 1 => sys.step (sys.state x₀ u t) (u t)

/-- Discrete-time input-output T-product-based dynamical system (TPDS)
`\mathscr{X}(t+1) = \mathscr{A} \circledast \mathscr{X}(t) + \mathscr{B} \circledast
\mathscr{U}(t)`, `\mathscr{Y}(t) = \mathscr{C} \circledast \mathscr{X}(t)`. -/
structure TPDS (n m l s : ℕ) (R : Type*) where
  /-- State transition tensor `\mathscr{A} \in R^{n \times n \times s}`. -/
  A : Tensor3 n n s R
  /-- Control tensor `\mathscr{B} \in R^{n \times m \times s}`. -/
  B : Tensor3 n m s R
  /-- Output tensor `\mathscr{C} \in R^{l \times n \times s}`. -/
  C : Tensor3 l n s R

/-- One-step TPDS state transition
`\mathscr{A} \circledast \mathscr{X} + \mathscr{B} \circledast \mathscr{U}`. -/
def TPDS.tpdsStep {n m l s h : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : TPDS n m l s R) (X : Tensor3 n h s R) (U : Tensor3 m h s R) : Tensor3 n h s R :=
  tProd sys.A X + tProd sys.B U
export TPDS (tpdsStep)
theorem tpdsStep_def {n m l s h : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : TPDS n m l s R) (X : Tensor3 n h s R) (U : Tensor3 m h s R) :
    sys.tpdsStep X U = tProd sys.A X + tProd sys.B U := rfl

/-- TPDS observation output `\mathscr{Y} = \mathscr{C} \circledast \mathscr{X}`. -/
def TPDS.tpdsOut {n m l s h : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : TPDS n m l s R) (X : Tensor3 n h s R) : Tensor3 l h s R :=
  tProd sys.C X
export TPDS (tpdsOut)
theorem tpdsOut_def {n m l s h : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : TPDS n m l s R) (X : Tensor3 n h s R) : sys.tpdsOut X = tProd sys.C X := rfl

/-- TPDS state trajectory `\mathscr{X}(t)` starting from `\mathscr{X}(0) = X₀` under control input
sequence `U`. -/
def TPDS.tpdsState {n m l s h : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : TPDS n m l s R) (X₀ : Tensor3 n h s R) (U : ℕ → Tensor3 m h s R) :
    ℕ → Tensor3 n h s R
  | 0 => X₀
  | t + 1 => sys.tpdsStep (sys.tpdsState X₀ U t) (U t)
export TPDS (tpdsState)
@[simp] theorem tpdsState_zero {n m l s h : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : TPDS n m l s R) (X₀ : Tensor3 n h s R) (U : ℕ → Tensor3 m h s R) :
    sys.tpdsState X₀ U 0 = X₀ := rfl
theorem tpdsState_succ {n m l s h : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : TPDS n m l s R) (X₀ : Tensor3 n h s R) (U : ℕ → Tensor3 m h s R) (t : ℕ) :
    sys.tpdsState X₀ U (t + 1) = sys.tpdsStep (sys.tpdsState X₀ U t) (U t) := rfl

/-- **Unfolded linear representation of the TPDS state equation**:
`\mu(\mathscr{X}(t+1)) = \xi(\mathscr{A})\mu(\mathscr{X}(t)) +
\xi(\mathscr{B})\mu(\mathscr{U}(t))`. -/
theorem unfold_tpdsStep {n m l s h : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : TPDS n m l s R) (X : Tensor3 n h s R) (U : Tensor3 m h s R) :
    unfold (sys.tpdsStep X U) = bcirc sys.A * unfold X + bcirc sys.B * unfold U := by
  rw [tpdsStep_def, unfold_add, unfold_tProd, unfold_tProd]

/-- **Unfolded linear representation of the TPDS output equation**:
`\mu(\mathscr{Y}(t)) = \xi(\mathscr{C})\mu(\mathscr{X}(t))`. -/
theorem unfold_tpdsOut {n m l s h : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : TPDS n m l s R) (X : Tensor3 n h s R) :
    unfold (sys.tpdsOut X) = bcirc sys.C * unfold X :=
  unfold_tProd sys.C X

/-- Unfolded linear evolution along a TPDS trajectory `\mathscr{X}(t)`. -/
theorem unfold_tpdsState_succ {n m l s h : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : TPDS n m l s R) (X₀ : Tensor3 n h s R) (U : ℕ → Tensor3 m h s R) (t : ℕ) :
    unfold (sys.tpdsState X₀ U (t + 1)) =
      bcirc sys.A * unfold (sys.tpdsState X₀ U t) + bcirc sys.B * unfold (U t) := by
  rw [tpdsState_succ, unfold_tpdsStep]

/-- Zero-input TPDS trajectory is governed by T-powers of the state transition tensor:
`\mathscr{X}(t) = \mathscr{A}^t \circledast \mathscr{X}(0)`. -/
theorem tpdsState_zero_input {n m l s h : ℕ} [NeZero s] {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (X₀ : Tensor3 n h s R) (t : ℕ) :
    sys.tpdsState X₀ (fun _ ↦ 0) t = tProd (tPow sys.A t) X₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [tpdsState_succ, tpdsStep_def, ih, tProd_zero, add_zero, tPow_succ', tProd_assoc]

/-- Fourier-domain decoupling of the TPDS state transition into `s` independent matrix LTI state
updates. -/
theorem fourierBlock_tpdsStep {n m l s h : ℕ} (sys : TPDS n m l s ℂ)
    (X : Tensor3 n h s ℂ) (U : Tensor3 m h s ℂ) (k : Fin s) :
    fourierBlock (sys.tpdsStep X U) k =
      fourierBlock sys.A k * fourierBlock X k + fourierBlock sys.B k * fourierBlock U k := by
  rw [tpdsStep_def, fourierBlock_add, fourierBlock_tProd, fourierBlock_tProd]

/-- Fourier-domain decoupling of the TPDS output equation into `s` independent matrix output
maps. -/
theorem fourierBlock_tpdsOut {n m l s h : ℕ} (sys : TPDS n m l s ℂ)
    (X : Tensor3 n h s ℂ) (k : Fin s) :
    fourierBlock (sys.tpdsOut X) k = fourierBlock sys.C k * fourierBlock X k :=
  fourierBlock_tProd sys.C X k

end Papers.arxiv_2504_14721
