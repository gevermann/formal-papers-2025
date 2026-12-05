module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, Leonardo De Novellis,
   "Identifying Kronecker product factorizations", arXiv:2510.25292,
   https://arxiv.org/abs/2510.25292, DOI: https://doi.org/10.1016/j.laa.2026.07.016. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
import PaperLib.LinearAlgebra.SemiTensorProduct.Basic
public import Mathlib.NumberTheory.Divisors

/-!
# Core Definitions for Binary Kronecker Product Factorizations

Core definitions and APIs for binary matrices over `BoolSemifield`, sparsity patterns,
basis matrices, `Matrix.kroneckerReindex` associativity and multi-factor products `kronProd`,
decomposability, primality, compatible pairs, maximality, and factorization branches.

## Main declarations

* `sparsityPattern`, `coe_sparsityPattern_eq_supportPattern`, `nnz_eq_card_sparsityPattern`,
  `toBinaryMatrix`, `basisMatrix`, `eq_sum_basisMatrix`: sparsity support, canonical
  `Matrix.supportPattern`/`Matrix.nnz` bridges, binary indicator matrix, basis matrices, and
  basis expansion.
* `kroneckerReindex_single`, `kronProd`, `kronProd_append`: basis-matrix product and
  list-indexed Kronecker products.
* `HasPairFactorization`, `HasFactorization`, `IsDecomposable`, `IsPrimeMatrix`,
  `IsPrimeFactorization`, `compatiblePairs`, `IsMaximalMatrix`, `factorPairs`,
  `leftIndices`, `rightIndices`: factorization predicates and divisor-pair sets.
* `minimalByDvd`, `strictMultiples`, `IsBranch`, `branchesOf`, `sizesOfBranch`:
  constructive branch enumeration and factor-size extraction.

## Source correspondence

Formalizes the definitions in `Article.tex` (`arXiv:2510.25292`),
Sections 1–3 (Section 2 and Section 3).
-/

public section

namespace Papers.arxiv_2510_25292

open Matrix PaperLib.Matrix

section SparsityAndBasis

/-- Sparsity pattern `sp(X)` of a square matrix `X`, as the `Finset` of indices `(i, j)` with
`X i j ≠ 0`. -/
noncomputable def sparsityPattern {n : ℕ} {R : Type*} [Zero R]
    (X : Matrix (Fin n) (Fin n) R) : Finset (Fin n × Fin n) :=
  @Finset.filter (Fin n × Fin n) (fun p ↦ X p.1 p.2 ≠ 0) (Classical.decPred _) Finset.univ

theorem sparsityPattern_def {n : ℕ} {R : Type*} [Zero R] (X : Matrix (Fin n) (Fin n) R) :
    sparsityPattern X =
      @Finset.filter (Fin n × Fin n) (fun p ↦ X p.1 p.2 ≠ 0) (Classical.decPred _)
        Finset.univ := by rfl

@[simp, grind =]
theorem mem_sparsityPattern_iff {n : ℕ} {R : Type*} [Zero R]
    {X : Matrix (Fin n) (Fin n) R} {p : Fin n × Fin n} :
    p ∈ sparsityPattern X ↔ X p.1 p.2 ≠ 0 := by
  classical
  simp [sparsityPattern]

/-- Bridge between `Finset`-valued `sparsityPattern` and `Matrix.supportPattern`. -/
theorem coe_sparsityPattern_eq_supportPattern {n : ℕ} {R : Type*} [Zero R]
    (X : Matrix (Fin n) (Fin n) R) :
    (sparsityPattern X : Set (Fin n × Fin n)) = X.supportPattern := by
  ext p
  simp [mem_sparsityPattern_iff, Matrix.mem_supportPattern_iff]

/-- Number of nonzero entries `Matrix.nnz X` equals `(sparsityPattern X).card`
(`Article.tex:422`). -/
theorem nnz_eq_card_sparsityPattern {n : ℕ} {R : Type*} [Zero R]
    (X : Matrix (Fin n) (Fin n) R) :
    X.nnz = (sparsityPattern X).card := by
  rw [Matrix.nnz_def, ← coe_sparsityPattern_eq_supportPattern, Set.ncard_coe_finset]

/-- Binary sparsity matrix `A ∈ 𝔹^{n × n}` associated with a matrix `X` over a zero-bearing
type, setting `a_{ij} = 1` iff `X i j ≠ 0`. -/
noncomputable def toBinaryMatrix {n : ℕ} {R : Type*} [Zero R]
    (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) BoolSemifield :=
  Matrix.of fun i j ↦ @ite BoolSemifield (X i j = 0) (Classical.propDecidable _) 0 1

theorem toBinaryMatrix_def {n : ℕ} {R : Type*} [Zero R] (X : Matrix (Fin n) (Fin n) R) :
    toBinaryMatrix X =
      @Matrix.of (Fin n) (Fin n) BoolSemifield
        (fun i j ↦ @ite BoolSemifield (X i j = 0) (Classical.propDecidable _) 0 1) := by rfl

@[simp, grind =]
theorem toBinaryMatrix_apply {n : ℕ} {R : Type*} [Zero R]
    (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    toBinaryMatrix X i j = @ite BoolSemifield (X i j = 0) (Classical.propDecidable _) 0 1 := by rfl

/-- Characterization of `(i, j)` having entry `1` in `toBinaryMatrix X`. -/
theorem toBinaryMatrix_eq_one_iff {n : ℕ} {R : Type*} [Zero R]
    {X : Matrix (Fin n) (Fin n) R} {i j : Fin n} :
    toBinaryMatrix X i j = 1 ↔ X i j ≠ 0 := by
  simp only [toBinaryMatrix_apply]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Characterization of `(i, j)` having entry `0` in `toBinaryMatrix X`. -/
theorem toBinaryMatrix_eq_zero_iff {n : ℕ} {R : Type*} [Zero R]
    {X : Matrix (Fin n) (Fin n) R} {i j : Fin n} :
    toBinaryMatrix X i j = 0 ↔ X i j = 0 := by
  simp only [toBinaryMatrix_apply]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `toBinaryMatrix X = 0` iff `X = 0`. -/
theorem toBinaryMatrix_eq_zero_matrix_iff {n : ℕ} {R : Type*} [Zero R]
    (X : Matrix (Fin n) (Fin n) R) :
    toBinaryMatrix X = 0 ↔ X = 0 := by
  simp only [← Matrix.ext_iff, Matrix.zero_apply, toBinaryMatrix_eq_zero_iff]

/-- `toBinaryMatrix` is the identity on matrices already over `BoolSemifield`. -/
@[simp]
theorem toBinaryMatrix_boolSemifield {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    toBinaryMatrix A = A := by
  apply Matrix.ext
  intro i j
  rcases BoolSemifield.eq_zero_or_eq_one (A i j) with h | h <;> simp [h]

/-- Worst-case fill-in for matrix addition: `sp(X + Y) ⊆ sp(X) ∪ sp(Y)`. -/
theorem sparsityPattern_add_subset {n : ℕ} {R : Type*} [AddZeroClass R]
    (X Y : Matrix (Fin n) (Fin n) R) :
    sparsityPattern (X + Y) ⊆ sparsityPattern X ∪ sparsityPattern Y := by
  intro p hp
  simp only [mem_sparsityPattern_iff, Matrix.add_apply, Finset.mem_union] at hp ⊢
  by_contra h
  push Not at h
  exact hp (by simp [h.1, h.2])

/-- Entrywise inequality for the binary sparsity of a sum: `sp(X + Y) ≤ sp(X) + sp(Y)` over
`BoolSemifield`. -/
theorem toBinaryMatrix_add_le {n : ℕ} {R : Type*} [AddZeroClass R]
    (X Y : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    toBinaryMatrix (X + Y) i j ≤ toBinaryMatrix X i j + toBinaryMatrix Y i j := by
  by_cases hX : X i j = 0 <;> by_cases hY : Y i j = 0
  · simp [hX, hY]
  · simp [hX, hY]
  · simp [hX, hY]
  · simp only [toBinaryMatrix_apply, hX, hY, ↓reduceIte, BoolSemifield.add_idem]
    exact OrderTop.le_top _

/-- Canonical basis matrix `E_{ij} ∈ 𝔹^{n × n}` with a `1` at position `(i, j)` and `0`
elsewhere. -/
def basisMatrix {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) BoolSemifield :=
  Matrix.single i j 1

theorem basisMatrix_def {n : ℕ} (i j : Fin n) :
    (basisMatrix i j : Matrix (Fin n) (Fin n) BoolSemifield) = Matrix.single i j 1 := by rfl

@[simp, grind =]
theorem basisMatrix_apply {n : ℕ} (i j k l : Fin n) :
    basisMatrix i j k l = if i = k ∧ j = l then 1 else 0 := by rfl

/-- Basis matrix expansion `A = ∑_{(i,j) ∈ sp(A)} E_{ij}` over `BoolSemifield`. -/
theorem eq_sum_basisMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    A = ∑ p ∈ sparsityPattern A, basisMatrix p.1 p.2 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.sum_apply]
  rcases BoolSemifield.eq_zero_or_eq_one (A i j) with h | h
  · rw [h, eq_comm, Finset.sum_eq_zero]
    intro p hp
    simp only [mem_sparsityPattern_iff] at hp
    have hne : ¬(p.1 = i ∧ p.2 = j) := fun ⟨hi, hj⟩ ↦ hp (by rw [hi, hj, h])
    simp [basisMatrix_apply, hne]
  · have hmem : (i, j) ∈ sparsityPattern A := by simp [h]
    rw [h, eq_comm, Finset.sum_eq_single (i, j)]
    · simp
    · intro p _ hpne
      have hne : ¬(p.1 = i ∧ p.2 = j) := fun ⟨hi, hj⟩ ↦ hpne (Prod.ext hi hj)
      simp [basisMatrix_apply, hne]
    · intro hnot
      exact absurd hmem hnot

end SparsityAndBasis

section KroneckerProperties

/-- Kronecker product of two `Matrix.single` basis matrices under `kroneckerReindex`. -/
theorem kroneckerReindex_single {α : Type*} [MulZeroClass α] {m n : ℕ}
    (i₁ j₁ : Fin m) (i₂ j₂ : Fin n) (a b : α) :
    kroneckerReindex (Matrix.single i₁ j₁ a) (Matrix.single i₂ j₂ b) =
      Matrix.single (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) (a * b) := by
  apply Matrix.ext
  intro r c
  rcases finProdFinEquiv.surjective r with ⟨⟨r₁, r₂⟩, rfl⟩
  rcases finProdFinEquiv.surjective c with ⟨⟨c₁, c₂⟩, rfl⟩
  rw [kroneckerReindex_apply_finProdFinEquiv]
  simp only [Matrix.single_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hi1 : i₁ = r₁ <;> by_cases hj1 : j₁ = c₁ <;>
    by_cases hi2 : i₂ = r₂ <;> by_cases hj2 : j₂ = c₂ <;>
    simp [hi1, hj1, hi2, hj2]

/-- Kronecker product of two canonical basis matrices `E_{i₁ j₁} ⊗ E_{i₂ j₂}`. -/
theorem kroneckerReindex_basisMatrix {m n : ℕ} (i₁ j₁ : Fin m) (i₂ j₂ : Fin n) :
    kroneckerReindex (basisMatrix i₁ j₁) (basisMatrix i₂ j₂) =
      basisMatrix (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) := by
  simpa [basisMatrix] using kroneckerReindex_single i₁ j₁ i₂ j₂ (1 : BoolSemifield) 1

/-- `kroneckerReindex` distributes over finite sums on the left. -/
theorem kroneckerReindex_sum_left {ι α : Type*} [NonUnitalNonAssocSemiring α]
    {m n : ℕ} (s : Finset ι) (f : ι → Matrix (Fin m) (Fin m) α)
    (B : Matrix (Fin n) (Fin n) α) :
    kroneckerReindex (∑ i ∈ s, f i) B = ∑ i ∈ s, kroneckerReindex (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, kroneckerReindex_add_left, ih]

/-- `kroneckerReindex` distributes over finite sums on the right. -/
theorem kroneckerReindex_sum_right {ι α : Type*} [NonUnitalNonAssocSemiring α]
    {m n : ℕ} (A : Matrix (Fin m) (Fin m) α) (s : Finset ι)
    (g : ι → Matrix (Fin n) (Fin n) α) :
    kroneckerReindex A (∑ i ∈ s, g i) = ∑ i ∈ s, kroneckerReindex A (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, kroneckerReindex_add_right, ih]

/-- Binary sparsity matrix commutes with `kroneckerReindex` over any semiring without zero
divisors. -/
theorem toBinaryMatrix_kroneckerReindex {R : Type*} [Semiring R] [NoZeroDivisors R]
    {m n : ℕ} (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    toBinaryMatrix (kroneckerReindex A B) =
      kroneckerReindex (toBinaryMatrix A) (toBinaryMatrix B) := by
  apply Matrix.ext
  intro i j
  rw [kroneckerReindex_apply]
  by_cases hA : A i.divNat j.divNat = 0 <;> by_cases hB : B i.modNat j.modNat = 0
  · simp [kroneckerReindex_apply, hA, hB]
  · simp [kroneckerReindex_apply, hA, hB]
  · simp [kroneckerReindex_apply, hA, hB]
  · have hmul : A i.divNat j.divNat * B i.modNat j.modNat ≠ 0 := mul_ne_zero hA hB
    simp [kroneckerReindex_apply, hA, hB, hmul]

/-- A Kronecker product over a zero-divisor-free semiring is zero iff one factor is zero. -/
theorem kroneckerReindex_eq_zero_iff {α : Type*} [MulZeroClass α] [NoZeroDivisors α]
    {m n : ℕ} (A : Matrix (Fin m) (Fin m) α) (B : Matrix (Fin n) (Fin n) α) :
    kroneckerReindex A B = 0 ↔ A = 0 ∨ B = 0 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    rcases hne with ⟨hA, hB⟩
    have hA' : ∃ i₁ j₁, A i₁ j₁ ≠ 0 := by
      by_contra ha; push Not at ha; exact hA (Matrix.ext ha)
    have hB' : ∃ i₂ j₂, B i₂ j₂ ≠ 0 := by
      by_contra hb; push Not at hb; exact hB (Matrix.ext hb)
    rcases hA' with ⟨i₁, j₁, ha⟩
    rcases hB' with ⟨i₂, j₂, hb⟩
    have h0 := congrArg (fun M ↦ M (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂))) h
    rw [kroneckerReindex_apply_finProdFinEquiv, Matrix.zero_apply] at h0
    exact mul_ne_zero ha hb h0
  · rintro (rfl | rfl) <;> simp

/-- Reindexing a matrix by `finCongr rfl` is the identity. -/
theorem reindex_finCongr_rfl {n : ℕ} {α : Type*} (h : n = n) (M : Matrix (Fin n) (Fin n) α) :
    Matrix.reindex (finCongr h) (finCongr h) M = M := by
  apply Matrix.ext
  intro i j
  rfl

/-- Composing two `finCongr` reindexings combines the proofs. -/
theorem reindex_finCongr_trans {m n p : ℕ} {α : Type*} (h₁ : m = n) (h₂ : n = p)
    (M : Matrix (Fin m) (Fin m) α) :
    Matrix.reindex (finCongr h₂) (finCongr h₂) (Matrix.reindex (finCongr h₁) (finCongr h₁) M) =
      Matrix.reindex (finCongr (h₁.trans h₂)) (finCongr (h₁.trans h₂)) M := by
  subst h₁; subst h₂; rfl

end KroneckerProperties

section MultiFactorKronecker

/-- Total matrix dimension of a factor list, reducing definitionally on `[]` and `cons`. -/
@[expose] def kronDim {α : Type*} :
    List (Σ m : ℕ, Matrix (Fin m) (Fin m) α) → ℕ
  | [] => 1
  | ⟨m, _⟩ :: fs => m * kronDim fs

@[simp]
theorem kronDim_eq_prod {α : Type*} (fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) α)) :
    kronDim fs = (fs.map Sigma.fst).prod := by
  induction fs with
  | nil => rfl
  | cons x fs ih =>
    rcases x with ⟨m, A⟩
    simp [kronDim, List.prod_cons, ih]

/-- Multi-factor Kronecker product of a list of square matrices `fs`, yielding a square matrix
of dimension `kronDim fs` (which equals `(fs.map Sigma.fst).prod`). -/
def kronProd {α : Type*} [MulZeroOneClass α] :
    (fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) α)) →
      Matrix (Fin (kronDim fs)) (Fin (kronDim fs)) α
  | [] => (1 : Matrix (Fin 1) (Fin 1) α)
  | ⟨_, A⟩ :: fs => kroneckerReindex A (kronProd fs)

@[simp]
theorem kronProd_nil {α : Type*} [MulZeroOneClass α] :
    kronProd ([] : List (Σ m : ℕ, Matrix (Fin m) (Fin m) α)) = (1 : Matrix (Fin 1) (Fin 1) α) := by
  rfl

@[simp]
theorem kronProd_cons {α : Type*} [MulZeroOneClass α] {m : ℕ} (A : Matrix (Fin m) (Fin m) α)
    (fs : List (Σ k : ℕ, Matrix (Fin k) (Fin k) α)) :
    kronProd (⟨m, A⟩ :: fs) = kroneckerReindex A (kronProd fs) := by rfl

/-- Right Kronecker product with `1 : Matrix (Fin 1) (Fin 1) α` is `A` up to `m * 1 = m`. -/
theorem kroneckerReindex_one_fin_one {α : Type*} [MulZeroOneClass α] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) α) :
    Matrix.reindex (finCongr (Nat.mul_one m)) (finCongr (Nat.mul_one m))
        (kroneckerReindex A (1 : Matrix (Fin 1) (Fin 1) α)) = A := by
  apply Matrix.ext
  intro i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  have h1 : (finCongr (Nat.mul_one m)).symm i = finProdFinEquiv (i, (0 : Fin 1)) := by
    apply Fin.ext; dsimp [finProdFinEquiv]; simp
  have h2 : (finCongr (Nat.mul_one m)).symm j = finProdFinEquiv (j, (0 : Fin 1)) := by
    apply Fin.ext; dsimp [finProdFinEquiv]; simp
  rw [h1, h2, kroneckerReindex_apply_finProdFinEquiv]
  simp

/-- A singleton list `[⟨m, A⟩]` has Kronecker product `A` up to `m * 1 = m`. -/
theorem kronProd_singleton {α : Type*} [MulZeroOneClass α] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) α) :
    Matrix.reindex (finCongr (Nat.mul_one m)) (finCongr (Nat.mul_one m))
        (kronProd [⟨m, A⟩]) = A := by
  rw [kronProd_cons, kronProd_nil]
  exact kroneckerReindex_one_fin_one A

/-- Dimension equation for concatenating two factor lists. -/
theorem kronDim_append {α : Type*}
    (fs₁ fs₂ : List (Σ m : ℕ, Matrix (Fin m) (Fin m) α)) :
    kronDim (fs₁ ++ fs₂) = kronDim fs₁ * kronDim fs₂ := by
  simp [kronDim_eq_prod, List.prod_append]

private theorem kroneckerReindex_congr_right {α : Type*} [MulZeroOneClass α] {m n₁ n₂ : ℕ}
    (h : n₁ = n₂) (A : Matrix (Fin m) (Fin m) α) (B₁ : Matrix (Fin n₁) (Fin n₁) α)
    (B₂ : Matrix (Fin n₂) (Fin n₂) α)
    (hB : Matrix.reindex (finCongr h) (finCongr h) B₁ = B₂) :
    Matrix.reindex (finCongr (congrArg (m * ·) h)) (finCongr (congrArg (m * ·) h))
        (kroneckerReindex A B₁) =
      kroneckerReindex A B₂ := by
  subst h
  simp only [reindex_finCongr_rfl] at hB
  simp only [reindex_finCongr_rfl]
  exact congrArg (kroneckerReindex A) hB

private theorem kroneckerReindex_one_left {α : Type*} [MulZeroOneClass α] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) α) :
    Matrix.reindex (finCongr (Nat.one_mul k)) (finCongr (Nat.one_mul k))
        (kroneckerReindex (1 : Matrix (Fin 1) (Fin 1) α) M) = M := by
  apply Matrix.ext
  intro i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  have h1 : (finCongr (Nat.one_mul k)).symm i = finProdFinEquiv ((0 : Fin 1), i) := by
    apply Fin.ext; simp [finProdFinEquiv]
  have h2 : (finCongr (Nat.one_mul k)).symm j = finProdFinEquiv ((0 : Fin 1), j) := by
    apply Fin.ext; simp [finProdFinEquiv]
  rw [h1, h2, kroneckerReindex_apply_finProdFinEquiv]
  simp

/-- Associativity of multi-factor Kronecker products under list concatenation. -/
theorem kronProd_append {α : Type*} [Semiring α]
    (fs₁ fs₂ : List (Σ m : ℕ, Matrix (Fin m) (Fin m) α)) :
    Matrix.reindex (finCongr (kronDim_append fs₁ fs₂))
        (finCongr (kronDim_append fs₁ fs₂)) (kronProd (fs₁ ++ fs₂)) =
      kroneckerReindex (kronProd fs₁) (kronProd fs₂) := by
  induction fs₁ with
  | nil =>
    have h1 := kroneckerReindex_one_left (kronProd fs₂)
    have h2 : Matrix.reindex (finCongr (Nat.one_mul (kronDim fs₂)).symm)
        (finCongr (Nat.one_mul (kronDim fs₂)).symm) (kronProd fs₂) =
        kroneckerReindex (1 : Matrix (Fin 1) (Fin 1) α) (kronProd fs₂) := by
      conv_lhs => rw [← h1]
      rw [reindex_finCongr_trans, reindex_finCongr_rfl]
    exact h2
  | cons x fs₁ ih =>
    rcases x with ⟨m, A⟩
    have hcong := kroneckerReindex_congr_right (kronDim_append fs₁ fs₂) A
      (kronProd (fs₁ ++ fs₂)) (kroneckerReindex (kronProd fs₁) (kronProd fs₂)) ih
    have hassoc := Matrix.kroneckerReindex_assoc A (kronProd fs₁) (kronProd fs₂)
    have hre' : Matrix.reindex (finCongr (Nat.mul_assoc m (kronDim fs₁) (kronDim fs₂)).symm)
        (finCongr (Nat.mul_assoc m (kronDim fs₁) (kronDim fs₂)).symm)
        (kroneckerReindex A (kroneckerReindex (kronProd fs₁) (kronProd fs₂))) =
        kroneckerReindex (kroneckerReindex A (kronProd fs₁)) (kronProd fs₂) := by
      rw [← hassoc, reindex_finCongr_trans, reindex_finCongr_rfl]
    have hstep1 :
        Matrix.reindex (finCongr (kronDim_append (⟨m, A⟩ :: fs₁) fs₂))
            (finCongr (kronDim_append (⟨m, A⟩ :: fs₁) fs₂))
            (kronProd ((⟨m, A⟩ :: fs₁) ++ fs₂)) =
          Matrix.reindex (finCongr (Nat.mul_assoc m (kronDim fs₁) (kronDim fs₂)).symm)
            (finCongr (Nat.mul_assoc m (kronDim fs₁) (kronDim fs₂)).symm)
            (Matrix.reindex (finCongr (congrArg (m * ·) (kronDim_append fs₁ fs₂)))
              (finCongr (congrArg (m * ·) (kronDim_append fs₁ fs₂)))
              (kroneckerReindex A (kronProd (fs₁ ++ fs₂)))) := by
      rw [reindex_finCongr_trans]
      rfl
    exact hstep1.trans ((congrArg (Matrix.reindex (finCongr _) (finCongr _)) hcong).trans hre')

/-- A binary matrix `A` equals the Kronecker product of the factor list `fs`. -/
def IsFactorization {n : ℕ} {α : Type*} [MulZeroOneClass α] (A : Matrix (Fin n) (Fin n) α)
    (fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) α)) : Prop :=
  ∃ h : kronDim fs = n,
    A = Matrix.reindex (finCongr h) (finCongr h) (kronProd fs)

theorem isFactorization_def {n : ℕ} {α : Type*} [MulZeroOneClass α]
    (A : Matrix (Fin n) (Fin n) α) (fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) α)) :
    IsFactorization A fs =
      (∃ h : kronDim fs = n,
        A = Matrix.reindex (finCongr h) (finCongr h) (kronProd fs)) := by rfl

/-- `A` admits a Kronecker factorization with prescribed factor sizes `ns`. -/
def HasFactorization {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield)
    (ns : List ℕ) : Prop :=
  ∃ fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield),
    fs.map Sigma.fst = ns ∧ IsFactorization A fs

theorem hasFactorization_def {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield)
    (ns : List ℕ) :
    HasFactorization A ns =
      (∃ fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield),
        fs.map Sigma.fst = ns ∧ IsFactorization A fs) := by rfl

/-- `A` admits a length-2 `(n₁, n₂)` Kronecker factorization `A = A₁ ⊗ A₂`. -/
def HasPairFactorization {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield)
    (n₁ n₂ : ℕ) : Prop :=
  ∃ (h : n₁ * n₂ = n) (A₁ : Matrix (Fin n₁) (Fin n₁) BoolSemifield)
    (A₂ : Matrix (Fin n₂) (Fin n₂) BoolSemifield),
    A = Matrix.reindex (finCongr h) (finCongr h) (kroneckerReindex A₁ A₂)

theorem hasPairFactorization_def {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield)
    (n₁ n₂ : ℕ) :
    HasPairFactorization A n₁ n₂ =
      (∃ (h : n₁ * n₂ = n) (A₁ : Matrix (Fin n₁) (Fin n₁) BoolSemifield)
        (A₂ : Matrix (Fin n₂) (Fin n₂) BoolSemifield),
        A = Matrix.reindex (finCongr h) (finCongr h) (kroneckerReindex A₁ A₂)) := by rfl

private theorem kronProd_pair_eq {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) BoolSemifield)
    (A₂ : Matrix (Fin n₂) (Fin n₂) BoolSemifield) :
    Matrix.reindex (finCongr (show kronDim [⟨n₁, A₁⟩, ⟨n₂, A₂⟩] = n₁ * n₂ from by
        simp [kronDim]))
        (finCongr (show kronDim [⟨n₁, A₁⟩, ⟨n₂, A₂⟩] = n₁ * n₂ from by
        simp [kronDim]))
        (kronProd [⟨n₁, A₁⟩, ⟨n₂, A₂⟩]) = kroneckerReindex A₁ A₂ :=
  kroneckerReindex_congr_right (Nat.mul_one n₂) A₁ (kronProd [⟨n₂, A₂⟩]) A₂
    (kronProd_singleton A₂)

/-- Equivalence between length-2 tuple factorization `HasFactorization A [n₁, n₂]` and
`HasPairFactorization A n₁ n₂`. -/
theorem hasFactorization_pair_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield)
    (n₁ n₂ : ℕ) :
    HasFactorization A [n₁, n₂] ↔ HasPairFactorization A n₁ n₂ := by
  constructor
  · rintro ⟨fs, hmap, hprod, hA⟩
    rcases fs with _ | ⟨⟨m₁, A₁⟩, fs⟩; · simp at hmap
    rcases fs with _ | ⟨⟨m₂, A₂⟩, fs⟩; · simp at hmap
    rcases fs with _ | _; swap; · simp at hmap
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    have hm : m₁ * m₂ = n := by simpa [kronDim] using hprod
    refine ⟨hm, A₁, A₂, ?_⟩
    rw [hA, ← kronProd_pair_eq A₁ A₂, reindex_finCongr_trans]
  · rintro ⟨hm, A₁, A₂, hA⟩
    let fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield) := [⟨n₁, A₁⟩, ⟨n₂, A₂⟩]
    have hprod : kronDim fs = n := by simpa [fs, kronDim] using hm
    refine ⟨fs, rfl, hprod, ?_⟩
    rw [hA, ← kronProd_pair_eq A₁ A₂, reindex_finCongr_trans]

/-- Helper: extracting the first factor and combined tail factor from `kronProd fs` splits
a factorization of length `≥ 2` into a pair factorization. -/
theorem hasPairFactorization_of_cons {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) BoolSemifield}
    {B : Matrix (Fin m) (Fin m) BoolSemifield}
    {fs : List (Σ k : ℕ, Matrix (Fin k) (Fin k) BoolSemifield)}
    (hfs : IsFactorization A (⟨m, B⟩ :: fs)) :
    HasPairFactorization A m (kronDim fs) := by
  rcases hfs with ⟨hprod, hA⟩
  exact ⟨hprod, B, kronProd fs, hA⟩

end MultiFactorKronecker

section DecomposabilityAndBranches

/-- A binary matrix `A ∈ 𝔹^{n × n}` is decomposable if it admits a factorization of length
`ℓ > 1` into binary matrices of size `n_i > 1`. -/
def IsDecomposable {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) : Prop :=
  ∃ ns : List ℕ, 1 < ns.length ∧ (∀ m ∈ ns, 1 < m) ∧ HasFactorization A ns

theorem isDecomposable_def {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    IsDecomposable A =
      (∃ ns : List ℕ, 1 < ns.length ∧ (∀ m ∈ ns, 1 < m) ∧ HasFactorization A ns) := by rfl

/-- A binary matrix `A ∈ 𝔹^{n × n}` is prime if it cannot be decomposed. -/
def IsPrimeMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) : Prop :=
  ¬ IsDecomposable A

theorem isPrimeMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    IsPrimeMatrix A = ¬ IsDecomposable A := by rfl

/-- A factorization `fs` of `A` is prime if `fs` has length `> 1` and every factor matrix has
size `> 1` and is prime. -/
def IsPrimeFactorization {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield)
    (fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield)) : Prop :=
  1 < fs.length ∧ IsFactorization A fs ∧ ∀ f ∈ fs, 1 < f.1 ∧ IsPrimeMatrix f.2

theorem isPrimeFactorization_def {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield)
    (fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield)) :
    IsPrimeFactorization A fs =
      (1 < fs.length ∧ IsFactorization A fs ∧ ∀ f ∈ fs, 1 < f.1 ∧ IsPrimeMatrix f.2) := by rfl

/-- The set `𝒞` of compatible pairs `(n₁, n₂)` with `1 < n₁, n₂` and `n₁ * n₂ = n`. -/
def compatiblePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  n.divisorsAntidiagonal.filter fun p ↦ 1 < p.1 ∧ 1 < p.2

theorem compatiblePairs_def (n : ℕ) :
    compatiblePairs n = n.divisorsAntidiagonal.filter fun p ↦ 1 < p.1 ∧ 1 < p.2 := by rfl

@[simp, grind =]
theorem mem_compatiblePairs_iff {n : ℕ} {p : ℕ × ℕ} :
    p ∈ compatiblePairs n ↔ p.1 * p.2 = n ∧ 1 < p.1 ∧ 1 < p.2 := by
  simp only [compatiblePairs, Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨⟨hmul, _⟩, h1, h2⟩
    exact ⟨hmul, h1, h2⟩
  · rintro ⟨hmul, h1, h2⟩
    have hn : n ≠ 0 := by
      rw [← hmul]
      exact Nat.mul_ne_zero (by omega) (by omega)
    exact ⟨⟨hmul, hn⟩, h1, h2⟩

/-- A decomposable matrix `A ∈ 𝔹^{n × n}` is maximal if it admits an `(n₁, n₂)` factorization
for every compatible pair `(n₁, n₂) ∈ 𝒞`. -/
def IsMaximalMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) : Prop :=
  IsDecomposable A ∧ ∀ p ∈ compatiblePairs n, HasPairFactorization A p.1 p.2

theorem isMaximalMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    IsMaximalMatrix A =
      (IsDecomposable A ∧ ∀ p ∈ compatiblePairs n, HasPairFactorization A p.1 p.2) := by rfl

/-- The set `ℱ` of all compatible pairs `(n₁, n₂)` for which `A` is `(n₁, n₂)`-factorizable. -/
noncomputable def factorPairs {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    Finset (ℕ × ℕ) := by
  classical
  exact (compatiblePairs n).filter fun p ↦ HasPairFactorization A p.1 p.2

theorem factorPairs_def {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    factorPairs A =
      @Finset.filter (ℕ × ℕ) (fun p ↦ HasPairFactorization A p.1 p.2) (Classical.decPred _)
        (compatiblePairs n) := by rfl

@[simp]
theorem mem_factorPairs_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) BoolSemifield} {p : ℕ × ℕ} :
    p ∈ factorPairs A ↔ p ∈ compatiblePairs n ∧ HasPairFactorization A p.1 p.2 := by
  classical
  simp [factorPairs]

/-- Set `ℒ` of left factor sizes from a collection `F` of length-2 factorizations. -/
def leftIndicesOf (F : Finset (ℕ × ℕ)) : Finset ℕ :=
  F.image Prod.fst

theorem leftIndicesOf_def (F : Finset (ℕ × ℕ)) : leftIndicesOf F = F.image Prod.fst := by rfl

/-- Set `ℛ` of right factor sizes from a collection `F` of length-2 factorizations. -/
def rightIndicesOf (F : Finset (ℕ × ℕ)) : Finset ℕ :=
  F.image Prod.snd

theorem rightIndicesOf_def (F : Finset (ℕ × ℕ)) : rightIndicesOf F = F.image Prod.snd := by rfl

@[simp]
theorem mem_leftIndicesOf_iff {F : Finset (ℕ × ℕ)} {l : ℕ} :
    l ∈ leftIndicesOf F ↔ ∃ r : ℕ, (l, r) ∈ F := by
  simp [leftIndicesOf]

@[simp]
theorem mem_rightIndicesOf_iff {F : Finset (ℕ × ℕ)} {r : ℕ} :
    r ∈ rightIndicesOf F ↔ ∃ l : ℕ, (l, r) ∈ F := by
  simp [rightIndicesOf]

/-- Set `ℒ` of all left sizes in `factorPairs A`. -/
noncomputable def leftIndices {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) : Finset ℕ :=
  leftIndicesOf (factorPairs A)

theorem leftIndices_def {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    leftIndices A = leftIndicesOf (factorPairs A) := by rfl

/-- Set `ℛ` of all right sizes in `factorPairs A`. -/
noncomputable def rightIndices {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) : Finset ℕ :=
  rightIndicesOf (factorPairs A)

theorem rightIndices_def {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    rightIndices A = rightIndicesOf (factorPairs A) := by rfl

@[simp]
theorem mem_leftIndices_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) BoolSemifield} {l : ℕ} :
    l ∈ leftIndices A ↔ ∃ r : ℕ, (l, r) ∈ factorPairs A :=
  mem_leftIndicesOf_iff

@[simp]
theorem mem_rightIndices_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) BoolSemifield} {r : ℕ} :
    r ∈ rightIndices A ↔ ∃ l : ℕ, (l, r) ∈ factorPairs A :=
  mem_rightIndicesOf_iff

/-- Reduced set `overline(X)` obtained by eliminating elements of `X` that are proper multiples
of other elements of `X`. -/
def minimalByDvd (X : Finset ℕ) : Finset ℕ :=
  X.filter fun x ↦ ∀ y ∈ X, y ∣ x → y = x

theorem minimalByDvd_def (X : Finset ℕ) :
    minimalByDvd X = X.filter fun x ↦ ∀ y ∈ X, y ∣ x → y = x := by rfl

@[simp, grind =]
theorem mem_minimalByDvd_iff {X : Finset ℕ} {x : ℕ} :
    x ∈ minimalByDvd X ↔ x ∈ X ∧ ∀ y ∈ X, y ∣ x → y = x := by
  simp [minimalByDvd]

/-- Strict multiples of `a` inside `X`. -/
def strictMultiples (X : Finset ℕ) (a : ℕ) : Finset ℕ :=
  X.filter fun x ↦ a ∣ x ∧ a < x

theorem strictMultiples_def (X : Finset ℕ) (a : ℕ) :
    strictMultiples X a = X.filter fun x ↦ a ∣ x ∧ a < x := by rfl

@[simp, grind =]
theorem mem_strictMultiples_iff {X : Finset ℕ} {a x : ℕ} :
    x ∈ strictMultiples X a ↔ x ∈ X ∧ a ∣ x ∧ a < x := by
  simp [strictMultiples]

private theorem strictMultiples_card_lt {L : Finset ℕ} {cur x : ℕ}
    (hx : x ∈ strictMultiples L cur) :
    (strictMultiples L x).card < (strictMultiples L cur).card := by
  rw [mem_strictMultiples_iff] at hx
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x, ?_, ?_⟩
    · simp [hx.1, hx.2.1, hx.2.2]
    · simp
  · intro y hy
    rw [mem_strictMultiples_iff] at hy ⊢
    exact ⟨hy.1, hx.2.1.trans hy.2.1, hx.2.2.trans hy.2.2⟩

/-- Computable branch suffixes starting at `cur` within left-index set `L`. -/
def branchesFrom (L : Finset ℕ) (cur : ℕ) : Finset (List ℕ) :=
  let next := minimalByDvd (strictMultiples L cur)
  if _h : next = ∅ then {[cur]}
  else next.attach.biUnion fun ⟨x, hx⟩ ↦
    have _hx : (strictMultiples L x).card < (strictMultiples L cur).card :=
      strictMultiples_card_lt (Finset.mem_filter.mp hx).1
    (branchesFrom L x).map ⟨fun t ↦ cur :: t, fun _ _ h ↦ List.tail_eq_of_cons_eq h⟩
termination_by (strictMultiples L cur).card

/-- Equation lemma unfolding one step of `branchesFrom` cleanly. -/
theorem branchesFrom_eq (L : Finset ℕ) (cur : ℕ) :
    branchesFrom L cur =
      let next := minimalByDvd (strictMultiples L cur)
      if next = ∅ then {[cur]}
      else next.biUnion fun x ↦
        (branchesFrom L x).map ⟨fun t ↦ cur :: t, fun _ _ h ↦ List.tail_eq_of_cons_eq h⟩ := by
  conv_lhs => rw [branchesFrom.eq_def]
  dsimp only
  split_ifs
  · rfl
  · ext b
    simp

/-- Computable set of all branches generated by the left-index set `L`. -/
def branchesOf (L : Finset ℕ) : Finset (List ℕ) :=
  (minimalByDvd L).biUnion (branchesFrom L)

theorem branchesOf_def (L : Finset ℕ) :
    branchesOf L = (minimalByDvd L).biUnion (branchesFrom L) := by rfl

/-- Relational specification of a branch suffix starting at `cur` in `L`. -/
inductive IsBranchSuffix (L : Finset ℕ) : ℕ → List ℕ → Prop where
  | single {cur : ℕ} (hcur : cur ∈ L) (hempty : strictMultiples L cur = ∅) :
      IsBranchSuffix L cur [cur]
  | cons {cur x : ℕ} {bs : List ℕ} (hcur : cur ∈ L)
      (hx : x ∈ minimalByDvd (strictMultiples L cur)) (hbs : IsBranchSuffix L x bs) :
      IsBranchSuffix L cur (cur :: bs)

/-- A branch of `L` is a branch suffix starting at a minimal element `l₀ ∈ minimalByDvd L`. -/
def IsBranch (L : Finset ℕ) (b : List ℕ) : Prop :=
  ∃ l₀ ∈ minimalByDvd L, IsBranchSuffix L l₀ b

theorem isBranch_def (L : Finset ℕ) (b : List ℕ) :
    IsBranch L b = (∃ l₀ ∈ minimalByDvd L, IsBranchSuffix L l₀ b) := by rfl

/-- Helper converting a strictly increasing chain of left indices `[l₁, ..., l_q]` after `prev`
into quotient factor sizes `[l₁ / prev, ..., n / l_q]`. -/
def sizesStep (n prev : ℕ) : List ℕ → List ℕ
  | [] => [n / prev]
  | x :: xs => (x / prev) :: sizesStep n x xs

@[simp]
theorem sizesStep_nil (n prev : ℕ) : sizesStep n prev [] = [n / prev] := by rfl

@[simp]
theorem sizesStep_cons (n prev x : ℕ) (xs : List ℕ) :
    sizesStep n prev (x :: xs) = (x / prev) :: sizesStep n x xs := by rfl

/-- Factor size tuple `(l₀, l₁/l₀, ..., l_q/l_{q-1}, n/l_q)` extracted from a branch `b` for
dimension `n`. -/
def sizesOfBranch (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | l₀ :: rest => l₀ :: sizesStep n l₀ rest

@[simp]
theorem sizesOfBranch_nil (n : ℕ) : sizesOfBranch n [] = [] := by rfl

@[simp]
theorem sizesOfBranch_cons (n l₀ : ℕ) (rest : List ℕ) :
    sizesOfBranch n (l₀ :: rest) = l₀ :: sizesStep n l₀ rest := by rfl

end DecomposabilityAndBranches

end Papers.arxiv_2510_25292
