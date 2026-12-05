module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor A. Byzov, Igor A. Pushkarev,
   "Explicit construction of infinite families of strongly regular digraphs with parameters
   $((v+(2^{n+1}-4)t)2^{n-1}, k+(2^n-2)t, t, \lambda, t)$", arXiv:2509.25425,
   https://arxiv.org/abs/2509.25425, DOI: https://doi.org/10.17223/20710410/69/7. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.Defs
public import PaperLib.Combinatorics.BlockDesign.GroupDivisible
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker
public import PaperLib.LinearAlgebra.TraceNorm.RegularBlock
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Matrix, Block, and Kronecker Infrastructure for Strongly Regular Digraph Recurrences

This module develops `Fin`-indexed matrix, block, and Kronecker product lemmas on top of the
canonical `PaperLib` carriers `Matrix.rectAllOnes`, `Matrix.kroneckerReindex`,
`Matrix.reversal`, and `Matrix.HasConstRowSum`, for recursive constructions of directed strongly
regular graphs: dimension-cast reindexing, constant row/column-sum preservation across casts and
blocks, `Fin`-indexed Kronecker associativity and block decompositions, vertical/horizontal and
$2 \times 2$ / $4 \times 4$ block matrices, and the row-truncation operator $\alpha_s$.

## Main declarations

* `Papers.arxiv_2509_25425.castSize`: dimension-equality reindexing of `Fin`-indexed
  matrices.
* `Papers.arxiv_2509_25425.hasConstRowSum_of_mul_rectAllOnes`,
  `Papers.arxiv_2509_25425.hasConstRowSum_transpose_of_rectAllOnes_mul`,
  `Papers.arxiv_2509_25425.hasConstRowSum_rectAllOnes`,
  `Papers.arxiv_2509_25425.hasConstRowSum_reversal`,
  `Papers.arxiv_2509_25425.hasConstRowSum_castSize`,
  `Papers.arxiv_2509_25425.hasConstRowSum_kroneckerReindex`: constant row-sum and column-sum
  (via transpose) lemmas for `Matrix.HasConstRowSum`.
* `Papers.arxiv_2509_25425.kroneckerReindex_assoc`,
  `Papers.arxiv_2509_25425.kroneckerReindex_rectAllOnes`,
  `Papers.arxiv_2509_25425.kroneckerReindex_reversal_reversal`,
  `Papers.arxiv_2509_25425.isZeroOneMatrix_kroneckerReindex`,
  `Papers.arxiv_2509_25425.transpose_kroneckerReindex`,
  `Papers.arxiv_2509_25425.mul_kroneckerReindex_rectAllOnes_one_two`: `Fin`-indexed Kronecker
  product lemmas extending `Matrix.kroneckerReindex`.
* `Papers.arxiv_2509_25425.vStack`, `Papers.arxiv_2509_25425.hStack`,
  `Papers.arxiv_2509_25425.block2x2`, `Papers.arxiv_2509_25425.block4x4`: block-matrix
  constructors and `Fin 2` `Matrix.kroneckerReindex` block decompositions.
* `Papers.arxiv_2509_25425.alpha`: row-truncation operator extracting the leading
  $\lfloor m / s \rfloor$ rows of an $m \times l$ matrix.

## Source correspondence

Corresponds to the matrix notation, Kronecker product identities, $2 \times 2$ and $4 \times 4$
block decompositions, and row-truncation operator $\alpha_s$ in the source preprint
`arXiv:2509.25425`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Matrix
export PaperLib.Matrix (kroneckerReindex kroneckerReindex_def kroneckerReindex_apply
  kroneckerReindex_apply_finProdFinEquiv kroneckerReindex_mul kroneckerReindex_add_left
  kroneckerReindex_add_right smul_kroneckerReindex kroneckerReindex_smul
  reversal reversal_apply reversal_transpose reversal_mul_self)
end Matrix

namespace Papers.arxiv_2509_25425

open scoped Matrix Kronecker

/-! ### 1. Dimension-cast reindexing -/

section CastSize

/-- Reindex a `Fin`-indexed matrix along dimension equalities `hm : m₁ = m₂` and
`hn : n₁ = n₂`. -/
def castSize {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) {R : Type*}
    (M : Matrix (Fin m₁) (Fin n₁) R) : Matrix (Fin m₂) (Fin n₂) R :=
  M.reindex (finCongr hm) (finCongr hn)

/-- Definitional unfolding of `castSize`. -/
theorem castSize_def {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) {R : Type*}
    (M : Matrix (Fin m₁) (Fin n₁) R) :
    castSize hm hn M = M.reindex (finCongr hm) (finCongr hn) :=
  rfl

/-- Entrywise evaluation of `castSize hm hn M`. -/
@[simp]
theorem castSize_apply {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) {R : Type*}
    (M : Matrix (Fin m₁) (Fin n₁) R) (i : Fin m₂) (j : Fin n₂) :
    castSize hm hn M i j = M ⟨i.val, hm ▸ i.isLt⟩ ⟨j.val, hn ▸ j.isLt⟩ :=
  rfl

/-- Reflexive dimension cast `castSize rfl rfl M` is the identity. -/
@[simp]
theorem castSize_rfl {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R) :
    castSize rfl rfl M = M :=
  rfl

/-- Sequential dimension casts compose transitively. -/
@[simp]
theorem castSize_trans {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ} (hm₁ : m₁ = m₂) (hn₁ : n₁ = n₂)
    (hm₂ : m₂ = m₃) (hn₂ : n₂ = n₃) {R : Type*} (M : Matrix (Fin m₁) (Fin n₁) R) :
    castSize hm₂ hn₂ (castSize hm₁ hn₁ M) = castSize (hm₁.trans hm₂) (hn₁.trans hn₂) M :=
  rfl

/-- `castSize` maps zero matrices to zero matrices. -/
theorem castSize_zero {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (R : Type*) [Zero R] :
    castSize hm hn (0 : Matrix (Fin m₁) (Fin n₁) R) = 0 :=
  rfl

/-- `castSize` distributes over matrix addition. -/
theorem castSize_add {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) {R : Type*} [Add R]
    (M N : Matrix (Fin m₁) (Fin n₁) R) :
    castSize hm hn (M + N) = castSize hm hn M + castSize hm hn N :=
  rfl

/-- `castSize` distributes over matrix subtraction. -/
theorem castSize_sub {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) {R : Type*} [Sub R]
    (M N : Matrix (Fin m₁) (Fin n₁) R) :
    castSize hm hn (M - N) = castSize hm hn M - castSize hm hn N :=
  rfl

/-- `castSize` commutes with scalar multiplication. -/
theorem castSize_smul {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) {S R : Type*} [SMul S R]
    (c : S) (M : Matrix (Fin m₁) (Fin n₁) R) :
    castSize hm hn (c • M) = c • castSize hm hn M :=
  rfl

/-- `castSize` commutes with matrix transposition, swapping the row and column casts. -/
theorem castSize_transpose {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) {R : Type*}
    (M : Matrix (Fin m₁) (Fin n₁) R) :
    (castSize hm hn M)ᵀ = castSize hn hm Mᵀ :=
  rfl

/-- `castSize` commutes with matrix multiplication across matching inner dimension casts. -/
theorem castSize_mul {m₁ n₁ p₁ m₂ n₂ p₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (hp : p₁ = p₂)
    {R : Type*} [Mul R] [AddCommMonoid R]
    (M : Matrix (Fin m₁) (Fin n₁) R) (N : Matrix (Fin n₁) (Fin p₁) R) :
    castSize hm hn M * castSize hn hp N = castSize hm hp (M * N) := by
  subst hm hn hp
  rfl

/-- `castSize` preserves rectangular all-ones matrices. -/
theorem castSize_rectAllOnes {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (R : Type*) [One R] :
    castSize hm hn (Matrix.rectAllOnes (Fin m₁) (Fin n₁) R) =
      Matrix.rectAllOnes (Fin m₂) (Fin n₂) R := by
  ext i j
  simp [Matrix.rectAllOnes_apply]

/-- `castSize` along equal square dimensions preserves the identity matrix. -/
theorem castSize_one {m₁ m₂ : ℕ} (hm : m₁ = m₂) (R : Type*) [Zero R] [One R] :
    castSize hm hm (1 : Matrix (Fin m₁) (Fin m₁) R) = 1 := by
  subst hm
  rfl

/-- `castSize` along equal square dimensions preserves the exchange matrix `Matrix.reversal`. -/
theorem castSize_reversal {m₁ m₂ : ℕ} (hm : m₁ = m₂) (R : Type*) [Zero R] [One R] :
    castSize hm hm (Matrix.reversal m₁ R) = Matrix.reversal m₂ R := by
  subst hm
  rfl

/-- `castSize` preserves the $\{0, 1\}$-matrix property. -/
theorem isZeroOneMatrix_castSize {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {R : Type*} [Zero R] [One R] {M : Matrix (Fin m₁) (Fin n₁) R}
    (hM : AssociationScheme.IsZeroOneMatrix M) :
    AssociationScheme.IsZeroOneMatrix (castSize hm hn M) :=
  fun i j ↦ hM ⟨i.val, hm ▸ i.isLt⟩ ⟨j.val, hn ▸ j.isLt⟩

end CastSize

/-! ### 2. Constant row-sum and column-sum helpers on `Matrix.HasConstRowSum` -/

section RowColSum

/-- If $p > 0$ and $M J_{n, p} = r J_{m, p}$, then `M` has constant row sum `r`. -/
theorem hasConstRowSum_of_mul_rectAllOnes {m n p : ℕ} (hp : 0 < p) {R : Type*} [Semiring R]
    {M : Matrix (Fin m) (Fin n) R} {r : R}
    (h : M * Matrix.rectAllOnes (Fin n) (Fin p) R = r • Matrix.rectAllOnes (Fin m) (Fin p) R) :
    M.HasConstRowSum r := by
  rw [Matrix.hasConstRowSum_iff]
  intro i
  have hij := congr_fun (congr_fun h i) ⟨0, hp⟩
  simpa [Matrix.mul_apply, Matrix.rectAllOnes_apply] using hij

/-- If $p > 0$ and $J_{p, m} M = c J_{p, n}$, then `Mᵀ` has constant row sum `c` (i.e., `M` has
constant column sum `c`). -/
theorem hasConstRowSum_transpose_of_rectAllOnes_mul {p m n : ℕ} (hp : 0 < p) {R : Type*}
    [Semiring R] {M : Matrix (Fin m) (Fin n) R} {c : R}
    (h : Matrix.rectAllOnes (Fin p) (Fin m) R * M = c • Matrix.rectAllOnes (Fin p) (Fin n) R) :
    Mᵀ.HasConstRowSum c := by
  rw [Matrix.hasConstRowSum_iff]
  intro j
  have hij := congr_fun (congr_fun h ⟨0, hp⟩) j
  simpa [Matrix.mul_apply, Matrix.rectAllOnes_apply] using hij

/-- Every row of `Matrix.rectAllOnes (Fin m) (Fin n) R` sums to `(n : R)`. -/
theorem hasConstRowSum_rectAllOnes (m n : ℕ) (R : Type*) [AddCommMonoidWithOne R] :
    (Matrix.rectAllOnes (Fin m) (Fin n) R).HasConstRowSum (n : R) := by
  rw [Matrix.hasConstRowSum_iff]
  intro i
  simp [Matrix.rectAllOnes_apply]

/-- Every row of the $n \times n$ exchange matrix `Matrix.reversal n R` sums to `1`. -/
theorem hasConstRowSum_reversal (n : ℕ) (R : Type*) [NonAssocSemiring R] :
    (Matrix.reversal n R).HasConstRowSum 1 := by
  rw [Matrix.hasConstRowSum_iff]
  intro i
  simp [Matrix.reversal_apply]

/-- `castSize` preserves constant row sums. -/
theorem hasConstRowSum_castSize {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {R : Type*} [AddCommMonoid R] {M : Matrix (Fin m₁) (Fin n₁) R} {r : R}
    (hM : M.HasConstRowSum r) : (castSize hm hn M).HasConstRowSum r :=
  hM.submatrix_equiv (finCongr hm).symm (finCongr hn).symm

end RowColSum

/-! ### 3. Additional `Fin`-indexed Kronecker product lemmas -/

section KroneckerReindex

/-- Entrywise evaluation of `Matrix.kroneckerReindex` via Euclidean division and remainder when
`0 < p` and `0 < q`. -/
theorem kroneckerReindex_apply_div_mod {m n p q : ℕ} (hp : 0 < p) (hq : 0 < q) {R : Type*}
    [Mul R] (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
    (i : Fin (m * p)) (j : Fin (n * q)) :
    Matrix.kroneckerReindex A B i j =
      A ⟨i.val / p, Nat.div_lt_of_lt_mul (Nat.mul_comm m p ▸ i.isLt)⟩
          ⟨j.val / q, Nat.div_lt_of_lt_mul (Nat.mul_comm n q ▸ j.isLt)⟩ *
        B ⟨i.val % p, Nat.mod_lt i.val hp⟩ ⟨j.val % q, Nat.mod_lt j.val hq⟩ := by
  rw [Matrix.kroneckerReindex_apply]
  rfl

/-- Compatibility of `Matrix.kroneckerReindex` with `castSize` in the left factor. -/
theorem kroneckerReindex_castSize_left {m₁ n₁ m₂ n₂ p q : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {R : Type*} [Mul R] (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin p) (Fin q) R) :
    Matrix.kroneckerReindex (castSize hm hn A) B =
      castSize (congrArg (· * p) hm) (congrArg (· * q) hn) (Matrix.kroneckerReindex A B) := by
  subst hm hn
  rfl

/-- Compatibility of `Matrix.kroneckerReindex` with `castSize` in the right factor. -/
theorem kroneckerReindex_castSize_right {m n p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    {R : Type*} [Mul R] (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p₁) (Fin q₁) R) :
    Matrix.kroneckerReindex A (castSize hp hq B) =
      castSize (congrArg (m * ·) hp) (congrArg (n * ·) hq) (Matrix.kroneckerReindex A B) := by
  subst hp hq
  rfl

private theorem finProdFinEquiv_assoc_symm (m₁ m₂ m₃ : ℕ)
    (i₁ : Fin m₁) (i₂ : Fin m₂) (i₃ : Fin m₃)
    (h : (finProdFinEquiv (i₁, finProdFinEquiv (i₂, i₃))).val < (m₁ * m₂) * m₃) :
    (⟨(finProdFinEquiv (i₁, finProdFinEquiv (i₂, i₃))).val, h⟩ : Fin ((m₁ * m₂) * m₃)) =
      finProdFinEquiv (finProdFinEquiv (i₁, i₂), i₃) := by
  ext
  change (i₃.val + m₃ * i₂.val) + (m₂ * m₃) * i₁.val = i₃.val + m₃ * (i₂.val + m₂ * i₁.val)
  ring

/-- Associativity of `Matrix.kroneckerReindex` up to `castSize` along `Nat.mul_assoc`. -/
theorem kroneckerReindex_assoc {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ} {R : Type*} [Semigroup R]
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (C : Matrix (Fin m₃) (Fin n₃) R) :
    castSize (Nat.mul_assoc m₁ m₂ m₃) (Nat.mul_assoc n₁ n₂ n₃)
        (Matrix.kroneckerReindex (Matrix.kroneckerReindex A B) C) =
      Matrix.kroneckerReindex A (Matrix.kroneckerReindex B C) := by
  ext i j
  obtain ⟨⟨i₁, i₂₃⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨i₂, i₃⟩, rfl⟩ := finProdFinEquiv.surjective i₂₃
  obtain ⟨⟨j₁, j₂₃⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨j₂, j₃⟩, rfl⟩ := finProdFinEquiv.surjective j₂₃
  rw [castSize_apply, finProdFinEquiv_assoc_symm m₁ m₂ m₃ i₁ i₂ i₃,
    finProdFinEquiv_assoc_symm n₁ n₂ n₃ j₁ j₂ j₃]
  simp only [Matrix.kroneckerReindex_apply_finProdFinEquiv, mul_assoc]

/-- Kronecker product of rectangular all-ones matrices:
$J_{m_1, n_1} \otimes J_{m_2, n_2} = J_{m_1 m_2, n_1 n_2}$. -/
theorem kroneckerReindex_rectAllOnes (m₁ n₁ m₂ n₂ : ℕ) (R : Type*) [MulOneClass R] :
    Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin m₁) (Fin n₁) R)
        (Matrix.rectAllOnes (Fin m₂) (Fin n₂) R) =
      Matrix.rectAllOnes (Fin (m₁ * m₂)) (Fin (n₁ * n₂)) R := by
  ext i j
  simp [Matrix.kroneckerReindex_apply, Matrix.rectAllOnes_apply]

private theorem finProdFinEquiv_rev {m n : ℕ} (i₁ : Fin m) (i₂ : Fin n) :
    finProdFinEquiv (i₁.rev, i₂.rev) = (finProdFinEquiv (i₁, i₂)).rev := by
  ext
  have hi₁ : i₁.val + 1 ≤ m := i₁.isLt
  have hi₂ : i₂.val + 1 ≤ n := i₂.isLt
  have hmn : i₂.val + n * i₁.val + 1 ≤ m * n := (finProdFinEquiv (i₁, i₂)).isLt
  have hmul : n * (m - (i₁.val + 1)) = m * n - (n * i₁.val + n) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm n m, Nat.mul_succ]
  have hBn : n * i₁.val + n ≤ m * n := by
    simpa [Nat.mul_succ, Nat.mul_comm] using Nat.mul_le_mul_left n hi₁
  change (n - (i₂.val + 1)) + n * (m - (i₁.val + 1)) = m * n - (i₂.val + n * i₁.val + 1)
  omega

/-- Kronecker product of exchange matrices: $K_m \otimes K_n = K_{m n}$. -/
theorem kroneckerReindex_reversal_reversal (m n : ℕ) (R : Type*) [MulZeroOneClass R] :
    Matrix.kroneckerReindex (Matrix.reversal m R) (Matrix.reversal n R) =
      Matrix.reversal (m * n) R := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hiff : (finProdFinEquiv (i₁, i₂)).rev = finProdFinEquiv (j₁, j₂) ↔
      i₁.rev = j₁ ∧ i₂.rev = j₂ := by
    rw [← finProdFinEquiv_rev, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
  rw [Matrix.kroneckerReindex_apply_finProdFinEquiv, Matrix.reversal_apply, Matrix.reversal_apply,
    Matrix.reversal_apply]
  by_cases h₁ : i₁.rev = j₁ <;> by_cases h₂ : i₂.rev = j₂ <;> simp [hiff, h₁, h₂]

/-- The Kronecker product of two $\{0, 1\}$-matrices is a $\{0, 1\}$-matrix. -/
theorem isZeroOneMatrix_kroneckerReindex {m n p q : ℕ} {R : Type*} [MulZeroOneClass R]
    {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin p) (Fin q) R}
    (hA : AssociationScheme.IsZeroOneMatrix A) (hB : AssociationScheme.IsZeroOneMatrix B) :
    AssociationScheme.IsZeroOneMatrix (Matrix.kroneckerReindex A B) := by
  intro i j
  rw [Matrix.kroneckerReindex_apply]
  rcases hA i.divNat j.divNat with h0 | h1 <;> rcases hB i.modNat j.modNat with h0' | h1'
  · exact Or.inl (by simp [h0])
  · exact Or.inl (by simp [h0])
  · exact Or.inl (by simp [h0'])
  · exact Or.inr (by simp [h1, h1'])

/-- Transposition commutes with `Matrix.kroneckerReindex`. -/
@[simp]
theorem transpose_kroneckerReindex {m n p q : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    (Matrix.kroneckerReindex A B)ᵀ = Matrix.kroneckerReindex Aᵀ Bᵀ := by
  ext i j
  simp [Matrix.kroneckerReindex_apply]

/-- Constant row sums multiply under `Matrix.kroneckerReindex`. -/
theorem hasConstRowSum_kroneckerReindex {m n p q : ℕ} {R : Type*} [Semiring R]
    {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin p) (Fin q) R} {r₁ r₂ : R}
    (hA : A.HasConstRowSum r₁) (hB : B.HasConstRowSum r₂) :
    (Matrix.kroneckerReindex A B).HasConstRowSum (r₁ * r₂) := by
  rw [Matrix.kroneckerReindex_def, Matrix.reindex_apply]
  exact (hA.kronecker hB).submatrix_equiv finProdFinEquiv.symm finProdFinEquiv.symm

private theorem fin_eq_finProdFinEquiv_zero {a : ℕ} (i : Fin a) (h : i.val < a * 1) :
    (⟨i.val, h⟩ : Fin (a * 1)) = finProdFinEquiv (i, (0 : Fin 1)) := by
  ext
  change i.val = 0 + 1 * i.val
  omega

/-- Right-factoring $J_{1, 2}$ across matrix multiplication:
$M (N \otimes J_{1, 2}) = (M N) \otimes J_{1, 2}$ up to unit-factor dimension casts. -/
theorem mul_kroneckerReindex_rectAllOnes_one_two {a b c : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin a) (Fin b) R) (N : Matrix (Fin b) (Fin c) R) :
    M * castSize (Nat.mul_one b) rfl
        (Matrix.kroneckerReindex N (Matrix.rectAllOnes (Fin 1) (Fin 2) R)) =
      castSize (Nat.mul_one a) rfl
        (Matrix.kroneckerReindex (M * N) (Matrix.rectAllOnes (Fin 1) (Fin 2) R)) := by
  have hM : M = castSize (Nat.mul_one a) (Nat.mul_one b)
      (Matrix.kroneckerReindex M (Matrix.rectAllOnes (Fin 1) (Fin 1) R)) := by
    ext i j
    rw [castSize_apply, fin_eq_finProdFinEquiv_zero i _, fin_eq_finProdFinEquiv_zero j _,
      Matrix.kroneckerReindex_apply_finProdFinEquiv, Matrix.rectAllOnes_apply, mul_one]
  conv_lhs => rw [hM]
  rw [castSize_mul, ← Matrix.kroneckerReindex_mul, Matrix.rectAllOnes_mul_rectAllOnes,
    Fintype.card_fin, Nat.cast_one, one_smul]

end KroneckerReindex

/-! ### 4. Vertical, horizontal, `2 × 2`, and `4 × 4` block matrices -/

section BlockMatrices

/-- Vertical stacking of an $m_1 \times n$ matrix `A` above an $m_2 \times n$ matrix `B`. -/
def vStack {m₁ m₂ n : ℕ} {R : Type*}
    (A : Matrix (Fin m₁) (Fin n) R) (B : Matrix (Fin m₂) (Fin n) R) :
    Matrix (Fin (m₁ + m₂)) (Fin n) R :=
  Matrix.of fun i j ↦
    if h : i.val < m₁ then A ⟨i.val, h⟩ j else B ⟨i.val - m₁, by omega⟩ j

/-- Horizontal concatenation of an $m \times n_1$ matrix `A` to the left of an $m \times n_2$
matrix `B`. -/
def hStack {m n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin m) (Fin n₁) R) (B : Matrix (Fin m) (Fin n₂) R) :
    Matrix (Fin m) (Fin (n₁ + n₂)) R :=
  Matrix.of fun i j ↦
    if h : j.val < n₁ then A i ⟨j.val, h⟩ else B i ⟨j.val - n₁, by omega⟩

/-- Definitional unfolding of `vStack`. -/
theorem vStack_def {m₁ m₂ n : ℕ} {R : Type*}
    (A : Matrix (Fin m₁) (Fin n) R) (B : Matrix (Fin m₂) (Fin n) R) :
    vStack A B = Matrix.of fun i j ↦
      if h : i.val < m₁ then A ⟨i.val, h⟩ j else B ⟨i.val - m₁, by omega⟩ j :=
  rfl

/-- Definitional unfolding of `hStack`. -/
theorem hStack_def {m n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin m) (Fin n₁) R) (B : Matrix (Fin m) (Fin n₂) R) :
    hStack A B = Matrix.of fun i j ↦
      if h : j.val < n₁ then A i ⟨j.val, h⟩ else B i ⟨j.val - n₁, by omega⟩ :=
  rfl

/-- Top-block entry evaluation for `vStack` when `i.val < m₁`. -/
@[simp]
theorem vStack_apply_lt {m₁ m₂ n : ℕ} {R : Type*}
    (A : Matrix (Fin m₁) (Fin n) R) (B : Matrix (Fin m₂) (Fin n) R)
    (i : Fin (m₁ + m₂)) (j : Fin n) (h : i.val < m₁) :
    vStack A B i j = A ⟨i.val, h⟩ j :=
  dite_eq_left h

/-- Bottom-block entry evaluation for `vStack` when `m₁ ≤ i.val`. -/
@[simp]
theorem vStack_apply_ge {m₁ m₂ n : ℕ} {R : Type*}
    (A : Matrix (Fin m₁) (Fin n) R) (B : Matrix (Fin m₂) (Fin n) R)
    (i : Fin (m₁ + m₂)) (j : Fin n) (h : m₁ ≤ i.val) :
    vStack A B i j = B ⟨i.val - m₁, by omega⟩ j :=
  dite_eq_right (Nat.not_lt_of_ge h)

/-- Left-block entry evaluation for `hStack` when `j.val < n₁`. -/
@[simp]
theorem hStack_apply_lt {m n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin m) (Fin n₁) R) (B : Matrix (Fin m) (Fin n₂) R)
    (i : Fin m) (j : Fin (n₁ + n₂)) (h : j.val < n₁) :
    hStack A B i j = A i ⟨j.val, h⟩ :=
  dite_eq_left h

/-- Right-block entry evaluation for `hStack` when `n₁ ≤ j.val`. -/
@[simp]
theorem hStack_apply_ge {m n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin m) (Fin n₁) R) (B : Matrix (Fin m) (Fin n₂) R)
    (i : Fin m) (j : Fin (n₁ + n₂)) (h : n₁ ≤ j.val) :
    hStack A B i j = B i ⟨j.val - n₁, by omega⟩ :=
  dite_eq_right (Nat.not_lt_of_ge h)

/-- Addition distributes blockwise over `vStack`. -/
theorem vStack_add {m₁ m₂ n : ℕ} {R : Type*} [Add R]
    (A₁ A₂ : Matrix (Fin m₁) (Fin n) R) (B₁ B₂ : Matrix (Fin m₂) (Fin n) R) :
    vStack A₁ B₁ + vStack A₂ B₂ = vStack (A₁ + A₂) (B₁ + B₂) := by
  ext i j
  by_cases hi : i.val < m₁ <;> simp [hi, Nat.not_lt.mp]

/-- Scalar multiplication distributes blockwise over `vStack`. -/
theorem smul_vStack {m₁ m₂ n : ℕ} {S R : Type*} [SMul S R]
    (c : S) (A : Matrix (Fin m₁) (Fin n) R) (B : Matrix (Fin m₂) (Fin n) R) :
    c • vStack A B = vStack (c • A) (c • B) := by
  ext i j
  by_cases hi : i.val < m₁ <;> simp [hi, Nat.not_lt.mp]

/-- Addition distributes blockwise over `hStack`. -/
theorem hStack_add {m n₁ n₂ : ℕ} {R : Type*} [Add R]
    (A₁ A₂ : Matrix (Fin m) (Fin n₁) R) (B₁ B₂ : Matrix (Fin m) (Fin n₂) R) :
    hStack A₁ B₁ + hStack A₂ B₂ = hStack (A₁ + A₂) (B₁ + B₂) := by
  ext i j
  by_cases hj : j.val < n₁ <;> simp [hj, Nat.not_lt.mp]

/-- Scalar multiplication distributes blockwise over `hStack`. -/
theorem smul_hStack {m n₁ n₂ : ℕ} {S R : Type*} [SMul S R]
    (c : S) (A : Matrix (Fin m) (Fin n₁) R) (B : Matrix (Fin m) (Fin n₂) R) :
    c • hStack A B = hStack (c • A) (c • B) := by
  ext i j
  by_cases hj : j.val < n₁ <;> simp [hj, Nat.not_lt.mp]

/-- Right multiplication distributes over `vStack`: `(vStack A B) * C = vStack (A * C) (B * C)`. -/
theorem vStack_mul {m₁ m₂ n p : ℕ} {R : Type*} [Mul R] [AddCommMonoid R]
    (A : Matrix (Fin m₁) (Fin n) R) (B : Matrix (Fin m₂) (Fin n) R)
    (C : Matrix (Fin n) (Fin p) R) :
    vStack A B * C = vStack (A * C) (B * C) := by
  ext i j
  by_cases hi : i.val < m₁ <;> simp [Matrix.mul_apply, hi, Nat.not_lt.mp]

/-- Left multiplication distributes over `hStack`: `A * (hStack B C) = hStack (A * B) (A * C)`. -/
theorem mul_hStack {m n p₁ p₂ : ℕ} {R : Type*} [Mul R] [AddCommMonoid R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p₁) R)
    (C : Matrix (Fin n) (Fin p₂) R) :
    A * hStack B C = hStack (A * B) (A * C) := by
  ext i j
  by_cases hj : j.val < p₁ <;> simp [Matrix.mul_apply, hj, Nat.not_lt.mp]

/-- Inner block product: `hStack A B * vStack C D = A * C + B * D`. -/
theorem hStack_mul_vStack {m n₁ n₂ p : ℕ} {R : Type*} [Mul R] [AddCommMonoid R]
    (A : Matrix (Fin m) (Fin n₁) R) (B : Matrix (Fin m) (Fin n₂) R)
    (C : Matrix (Fin n₁) (Fin p) R) (D : Matrix (Fin n₂) (Fin p) R) :
    hStack A B * vStack C D = A * C + B * D := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
  · simp
  · have hk : n₁ ≤ (Fin.natAdd n₁ k).val := Nat.le_add_right n₁ k.val
    rw [hStack_apply_ge A B i (Fin.natAdd n₁ k) hk, vStack_apply_ge C D (Fin.natAdd n₁ k) j hk]
    simp

/-- `vStack A B` preserves constant row sum `r` when both `A` and `B` have row sum `r`. -/
theorem hasConstRowSum_vStack {m₁ m₂ n : ℕ} {R : Type*} [AddCommMonoid R]
    {A : Matrix (Fin m₁) (Fin n) R} {B : Matrix (Fin m₂) (Fin n) R} {r : R}
    (hA : A.HasConstRowSum r) (hB : B.HasConstRowSum r) : (vStack A B).HasConstRowSum r := by
  rw [Matrix.hasConstRowSum_iff] at hA hB ⊢
  intro i
  by_cases hi : i.val < m₁
  · simpa [hi] using hA ⟨i.val, hi⟩
  · have hi' : m₁ ≤ i.val := Nat.not_lt.mp hi
    simpa [hi'] using hB ⟨i.val - m₁, by omega⟩

/-- Column sums add across `vStack`:
`Aᵀ.HasConstRowSum c₁ → Bᵀ.HasConstRowSum c₂ → (vStack A B)ᵀ.HasConstRowSum (c₁ + c₂)`. -/
theorem hasConstRowSum_transpose_vStack {m₁ m₂ n : ℕ} {R : Type*} [AddCommMonoid R]
    {A : Matrix (Fin m₁) (Fin n) R} {B : Matrix (Fin m₂) (Fin n) R} {c₁ c₂ : R}
    (hA : Aᵀ.HasConstRowSum c₁) (hB : Bᵀ.HasConstRowSum c₂) :
    (vStack A B)ᵀ.HasConstRowSum (c₁ + c₂) := by
  rw [Matrix.hasConstRowSum_iff] at hA hB ⊢
  intro j
  simp only [Matrix.transpose_apply] at hA hB ⊢
  rw [Fin.sum_univ_add]
  have h1 : (∑ i : Fin m₁, vStack A B (Fin.castAdd m₂ i) j) = c₁ := by
    simpa using hA j
  have h2 : (∑ i : Fin m₂, vStack A B (Fin.natAdd m₁ i) j) = c₂ := by
    rw [← hB j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : m₁ ≤ (Fin.natAdd m₁ i).val := Nat.le_add_right m₁ i.val
    rw [vStack_apply_ge A B (Fin.natAdd m₁ i) j hi]
    simp
  rw [h1, h2]

/-- Row sums add across `hStack`:
`A.HasConstRowSum r₁ → B.HasConstRowSum r₂ → (hStack A B).HasConstRowSum (r₁ + r₂)`. -/
theorem hasConstRowSum_hStack {m n₁ n₂ : ℕ} {R : Type*} [AddCommMonoid R]
    {A : Matrix (Fin m) (Fin n₁) R} {B : Matrix (Fin m) (Fin n₂) R} {r₁ r₂ : R}
    (hA : A.HasConstRowSum r₁) (hB : B.HasConstRowSum r₂) :
    (hStack A B).HasConstRowSum (r₁ + r₂) := by
  rw [Matrix.hasConstRowSum_iff] at hA hB ⊢
  intro i
  rw [Fin.sum_univ_add]
  have h1 : (∑ j : Fin n₁, hStack A B i (Fin.castAdd n₂ j)) = r₁ := by
    simpa using hA i
  have h2 : (∑ j : Fin n₂, hStack A B i (Fin.natAdd n₁ j)) = r₂ := by
    rw [← hB i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : n₁ ≤ (Fin.natAdd n₁ j).val := Nat.le_add_right n₁ j.val
    rw [hStack_apply_ge A B i (Fin.natAdd n₁ j) hj]
    simp
  rw [h1, h2]

/-- `hStack A B` preserves constant column sum `c` when both `A` and `B` have column sum `c`. -/
theorem hasConstRowSum_transpose_hStack {m n₁ n₂ : ℕ} {R : Type*} [AddCommMonoid R]
    {A : Matrix (Fin m) (Fin n₁) R} {B : Matrix (Fin m) (Fin n₂) R} {c : R}
    (hA : Aᵀ.HasConstRowSum c) (hB : Bᵀ.HasConstRowSum c) :
    (hStack A B)ᵀ.HasConstRowSum c := by
  rw [Matrix.hasConstRowSum_iff] at hA hB ⊢
  intro j
  simp only [Matrix.transpose_apply] at hA hB ⊢
  by_cases hj : j.val < n₁
  · simpa [hj] using hA ⟨j.val, hj⟩
  · have hj' : n₁ ≤ j.val := Nat.not_lt.mp hj
    simpa [hj'] using hB ⟨j.val - n₁, by omega⟩

/-- `vStack A B` is a $\{0, 1\}$-matrix whenever `A` and `B` are $\{0, 1\}$-matrices. -/
theorem isZeroOneMatrix_vStack {m₁ m₂ n : ℕ} {R : Type*} [Zero R] [One R]
    {A : Matrix (Fin m₁) (Fin n) R} {B : Matrix (Fin m₂) (Fin n) R}
    (hA : AssociationScheme.IsZeroOneMatrix A) (hB : AssociationScheme.IsZeroOneMatrix B) :
    AssociationScheme.IsZeroOneMatrix (vStack A B) := by
  intro i j
  by_cases hi : i.val < m₁
  · simpa [hi] using hA ⟨i.val, hi⟩ j
  · have hi' : m₁ ≤ i.val := Nat.not_lt.mp hi
    simpa [hi'] using hB ⟨i.val - m₁, by omega⟩ j

/-- `hStack A B` is a $\{0, 1\}$-matrix whenever `A` and `B` are $\{0, 1\}$-matrices. -/
theorem isZeroOneMatrix_hStack {m n₁ n₂ : ℕ} {R : Type*} [Zero R] [One R]
    {A : Matrix (Fin m) (Fin n₁) R} {B : Matrix (Fin m) (Fin n₂) R}
    (hA : AssociationScheme.IsZeroOneMatrix A) (hB : AssociationScheme.IsZeroOneMatrix B) :
    AssociationScheme.IsZeroOneMatrix (hStack A B) := by
  intro i j
  by_cases hj : j.val < n₁
  · simpa [hj] using hA i ⟨j.val, hj⟩
  · have hj' : n₁ ≤ j.val := Nat.not_lt.mp hj
    simpa [hj'] using hB i ⟨j.val - n₁, by omega⟩

/-- Diagonal vanishing criterion for square `vStack A B`. -/
theorem vStack_diag_zero {m₁ m₂ : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin m₁) (Fin (m₁ + m₂)) R} {B : Matrix (Fin m₂) (Fin (m₁ + m₂)) R}
    (hA : ∀ i : Fin m₁, A i (Fin.castAdd m₂ i) = 0)
    (hB : ∀ j : Fin m₂, B j (Fin.natAdd m₁ j) = 0) :
    ∀ i : Fin (m₁ + m₂), vStack A B i i = 0 := by
  intro i
  by_cases hi : i.val < m₁
  · rw [vStack_apply_lt A B i i hi]
    have h := hA ⟨i.val, hi⟩
    rwa [show (Fin.castAdd m₂ ⟨i.val, hi⟩ : Fin (m₁ + m₂)) = i from Fin.ext rfl] at h
  · have hi' : m₁ ≤ i.val := Nat.not_lt.mp hi
    rw [vStack_apply_ge A B i i hi']
    have h := hB ⟨i.val - m₁, by omega⟩
    have hnat : (Fin.natAdd m₁ ⟨i.val - m₁, by omega⟩ : Fin (m₁ + m₂)) = i := by
      ext
      simp
      omega
    rwa [hnat] at h

/-- $2 \times 2$ block matrix `block2x2 A B C D` built from four compatible submatrices. -/
def block2x2 {m₁ m₂ n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₁) (Fin n₂) R)
    (C : Matrix (Fin m₂) (Fin n₁) R) (D : Matrix (Fin m₂) (Fin n₂) R) :
    Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) R :=
  vStack (hStack A B) (hStack C D)

/-- Definitional unfolding of `block2x2`. -/
theorem block2x2_def {m₁ m₂ n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₁) (Fin n₂) R)
    (C : Matrix (Fin m₂) (Fin n₁) R) (D : Matrix (Fin m₂) (Fin n₂) R) :
    block2x2 A B C D = vStack (hStack A B) (hStack C D) :=
  rfl

/-- Addition distributes blockwise over `block2x2`. -/
theorem block2x2_add {m₁ m₂ n₁ n₂ : ℕ} {R : Type*} [Add R]
    (A₁ A₂ : Matrix (Fin m₁) (Fin n₁) R) (B₁ B₂ : Matrix (Fin m₁) (Fin n₂) R)
    (C₁ C₂ : Matrix (Fin m₂) (Fin n₁) R) (D₁ D₂ : Matrix (Fin m₂) (Fin n₂) R) :
    block2x2 A₁ B₁ C₁ D₁ + block2x2 A₂ B₂ C₂ D₂ =
      block2x2 (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  rw [block2x2, block2x2, block2x2, vStack_add, hStack_add, hStack_add]

/-- Scalar multiplication distributes blockwise over `block2x2`. -/
theorem smul_block2x2 {m₁ m₂ n₁ n₂ : ℕ} {S R : Type*} [SMul S R]
    (c : S) (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₁) (Fin n₂) R)
    (C : Matrix (Fin m₂) (Fin n₁) R) (D : Matrix (Fin m₂) (Fin n₂) R) :
    c • block2x2 A B C D = block2x2 (c • A) (c • B) (c • C) (c • D) := by
  rw [block2x2, block2x2, smul_vStack, smul_hStack, smul_hStack]

/-- Block multiplication for compatible $2 \times 2$ block matrices. -/
theorem block2x2_mul {m₁ m₂ k₁ k₂ n₁ n₂ : ℕ} {R : Type*} [Mul R] [AddCommMonoid R]
    (A₁ : Matrix (Fin m₁) (Fin k₁) R) (B₁ : Matrix (Fin m₁) (Fin k₂) R)
    (C₁ : Matrix (Fin m₂) (Fin k₁) R) (D₁ : Matrix (Fin m₂) (Fin k₂) R)
    (A₂ : Matrix (Fin k₁) (Fin n₁) R) (B₂ : Matrix (Fin k₁) (Fin n₂) R)
    (C₂ : Matrix (Fin k₂) (Fin n₁) R) (D₂ : Matrix (Fin k₂) (Fin n₂) R) :
    block2x2 A₁ B₁ C₁ D₁ * block2x2 A₂ B₂ C₂ D₂ =
      block2x2 (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  rw [block2x2, block2x2, block2x2, vStack_mul, hStack_mul_vStack, hStack_mul_vStack,
    mul_hStack, mul_hStack, mul_hStack, mul_hStack, hStack_add, hStack_add]

/-- $2 \times 2$ block assembly of compatible rectangular all-ones matrices. -/
theorem block2x2_rectAllOnes (m₁ m₂ n₁ n₂ : ℕ) (R : Type*) [One R] :
    block2x2 (Matrix.rectAllOnes (Fin m₁) (Fin n₁) R) (Matrix.rectAllOnes (Fin m₁) (Fin n₂) R)
        (Matrix.rectAllOnes (Fin m₂) (Fin n₁) R) (Matrix.rectAllOnes (Fin m₂) (Fin n₂) R) =
      Matrix.rectAllOnes (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) R := by
  ext i j
  by_cases hi : i.val < m₁ <;> by_cases hj : j.val < n₁ <;>
    simp [block2x2, hi, hj, Nat.not_lt.mp, Matrix.rectAllOnes_apply]

/-- $2 \times 2$ block assembly of identity matrices: `block2x2 1 0 0 1 = 1`. -/
theorem block2x2_one (m₁ m₂ : ℕ) (R : Type*) [Zero R] [One R] :
    block2x2 (1 : Matrix (Fin m₁) (Fin m₁) R) 0 0 (1 : Matrix (Fin m₂) (Fin m₂) R) = 1 := by
  ext i j
  by_cases hi : i.val < m₁ <;> by_cases hj : j.val < m₁
  · simp [block2x2, hi, hj, Matrix.one_apply, Fin.ext_iff]
  · have hj' : m₁ ≤ j.val := Nat.not_lt.mp hj
    have hij : i ≠ j := fun h ↦ by omega
    simp [block2x2, hi, hj', hij]
  · have hi' : m₁ ≤ i.val := Nat.not_lt.mp hi
    have hij : i ≠ j := fun h ↦ by omega
    simp [block2x2, hi', hj, hij]
  · have hi' : m₁ ≤ i.val := Nat.not_lt.mp hi
    have hj' : m₁ ≤ j.val := Nat.not_lt.mp hj
    have hiff : i.val - m₁ = j.val - m₁ ↔ i.val = j.val := by omega
    simp [block2x2, hi', hj', Matrix.one_apply, Fin.ext_iff, hiff]

private theorem hStack_vStack_eq_vStack_hStack {m₁ m₂ n₁ n₂ : ℕ} {R : Type*}
    (P : Matrix (Fin m₁) (Fin n₁) R) (Q : Matrix (Fin m₂) (Fin n₁) R)
    (S : Matrix (Fin m₁) (Fin n₂) R) (T : Matrix (Fin m₂) (Fin n₂) R) :
    hStack (vStack P Q) (vStack S T) = vStack (hStack P S) (hStack Q T) := by
  ext i j
  by_cases hi : i.val < m₁ <;> by_cases hj : j.val < n₁ <;>
    simp [hi, hj, Nat.not_lt.mp]

/-- Constant row sum criterion for `block2x2`. -/
theorem hasConstRowSum_block2x2 {m₁ m₂ n₁ n₂ : ℕ} {R : Type*} [AddCommMonoid R]
    {A : Matrix (Fin m₁) (Fin n₁) R} {B : Matrix (Fin m₁) (Fin n₂) R}
    {C : Matrix (Fin m₂) (Fin n₁) R} {D : Matrix (Fin m₂) (Fin n₂) R}
    {rA rB rC rD r : R}
    (hA : A.HasConstRowSum rA) (hB : B.HasConstRowSum rB)
    (hC : C.HasConstRowSum rC) (hD : D.HasConstRowSum rD)
    (hr₁ : rA + rB = r) (hr₂ : rC + rD = r) :
    (block2x2 A B C D).HasConstRowSum r := by
  have htop : (hStack A B).HasConstRowSum r := hr₁ ▸ hasConstRowSum_hStack hA hB
  have hbot : (hStack C D).HasConstRowSum r := hr₂ ▸ hasConstRowSum_hStack hC hD
  rw [block2x2]
  exact hasConstRowSum_vStack htop hbot

/-- Constant column sum criterion for `block2x2` (expressed via transpose). -/
theorem hasConstRowSum_transpose_block2x2 {m₁ m₂ n₁ n₂ : ℕ} {R : Type*} [AddCommMonoid R]
    {A : Matrix (Fin m₁) (Fin n₁) R} {B : Matrix (Fin m₁) (Fin n₂) R}
    {C : Matrix (Fin m₂) (Fin n₁) R} {D : Matrix (Fin m₂) (Fin n₂) R}
    {cA cB cC cD c : R}
    (hA : Aᵀ.HasConstRowSum cA) (hB : Bᵀ.HasConstRowSum cB)
    (hC : Cᵀ.HasConstRowSum cC) (hD : Dᵀ.HasConstRowSum cD)
    (hc₁ : cA + cC = c) (hc₂ : cB + cD = c) :
    (block2x2 A B C D)ᵀ.HasConstRowSum c := by
  have hleft : (vStack A C)ᵀ.HasConstRowSum c := hc₁ ▸ hasConstRowSum_transpose_vStack hA hC
  have hright : (vStack B D)ᵀ.HasConstRowSum c := hc₂ ▸ hasConstRowSum_transpose_vStack hB hD
  rw [block2x2, ← hStack_vStack_eq_vStack_hStack]
  exact hasConstRowSum_transpose_hStack hleft hright

/-- `block2x2 A B C D` is a $\{0, 1\}$-matrix whenever all four blocks are $\{0, 1\}$-matrices. -/
theorem isZeroOneMatrix_block2x2 {m₁ m₂ n₁ n₂ : ℕ} {R : Type*} [Zero R] [One R]
    {A : Matrix (Fin m₁) (Fin n₁) R} {B : Matrix (Fin m₁) (Fin n₂) R}
    {C : Matrix (Fin m₂) (Fin n₁) R} {D : Matrix (Fin m₂) (Fin n₂) R}
    (hA : AssociationScheme.IsZeroOneMatrix A) (hB : AssociationScheme.IsZeroOneMatrix B)
    (hC : AssociationScheme.IsZeroOneMatrix C) (hD : AssociationScheme.IsZeroOneMatrix D) :
    AssociationScheme.IsZeroOneMatrix (block2x2 A B C D) :=
  isZeroOneMatrix_vStack (isZeroOneMatrix_hStack hA hB) (isZeroOneMatrix_hStack hC hD)

/-- Diagonal vanishing criterion for `block2x2 A B C D` when diagonal blocks `A` and `D` have
zero diagonal. -/
theorem block2x2_diag_zero {m₁ m₂ : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin m₁) (Fin m₁) R} (B : Matrix (Fin m₁) (Fin m₂) R)
    (C : Matrix (Fin m₂) (Fin m₁) R) {D : Matrix (Fin m₂) (Fin m₂) R}
    (hA : ∀ i : Fin m₁, A i i = 0) (hD : ∀ j : Fin m₂, D j j = 0) :
    ∀ i : Fin (m₁ + m₂), block2x2 A B C D i i = 0 := by
  rw [block2x2]
  refine vStack_diag_zero (fun i ↦ ?_) (fun j ↦ ?_)
  · simp [hA i]
  · have hj : m₁ ≤ (Fin.natAdd m₁ j).val := Nat.le_add_right m₁ j.val
    rw [hStack_apply_ge C D j (Fin.natAdd m₁ j) hj]
    simpa using hD j

/-- Explicit $4 \times 4$ block matrix with block rows `(A, 0, B, 0)`, `(0, A, 0, B)`,
`(0, C, 0, P)`, and `(C, 0, P, 0)`. -/
def block4x4 {v m : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin v) (Fin v) R) (B : Matrix (Fin v) (Fin m) R)
    (C : Matrix (Fin m) (Fin v) R) (P : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin ((v + v) + (m + m))) (Fin ((v + v) + (m + m))) R :=
  vStack
    (vStack (hStack (hStack A 0) (hStack B 0)) (hStack (hStack 0 A) (hStack 0 B)))
    (vStack (hStack (hStack 0 C) (hStack 0 P)) (hStack (hStack C 0) (hStack P 0)))

/-- Definitional unfolding of `block4x4`. -/
theorem block4x4_def {v m : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin v) (Fin v) R) (B : Matrix (Fin v) (Fin m) R)
    (C : Matrix (Fin m) (Fin v) R) (P : Matrix (Fin m) (Fin m) R) :
    block4x4 A B C P =
      vStack
        (vStack (hStack (hStack A 0) (hStack B 0)) (hStack (hStack 0 A) (hStack 0 B)))
        (vStack (hStack (hStack 0 C) (hStack 0 P)) (hStack (hStack C 0) (hStack P 0))) :=
  rfl

/-- Regrouping `block4x4 A B C P` as a nested $2 \times 2$ block matrix. -/
theorem block4x4_eq_block2x2 {v m : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin v) (Fin v) R) (B : Matrix (Fin v) (Fin m) R)
    (C : Matrix (Fin m) (Fin v) R) (P : Matrix (Fin m) (Fin m) R) :
    block4x4 A B C P =
      block2x2 (block2x2 A 0 0 A) (block2x2 B 0 0 B) (block2x2 0 C C 0) (block2x2 0 P P 0) := by
  rw [block4x4, block2x2, block2x2, block2x2, block2x2, block2x2,
    hStack_vStack_eq_vStack_hStack, hStack_vStack_eq_vStack_hStack]

/-- Explicit $2 \times 2$ block decomposition of a left Kronecker product by a $2 \times 2$
matrix. -/
theorem kroneckerReindex_finTwo_left {m n : ℕ} {R : Type*} [Mul R]
    (M : Matrix (Fin 2) (Fin 2) R) (X : Matrix (Fin m) (Fin n) R) :
    Matrix.kroneckerReindex M X =
      castSize (Nat.two_mul m).symm (Nat.two_mul n).symm
        (block2x2 (M 0 0 • X) (M 0 1 • X) (M 1 0 • X) (M 1 1 • X)) := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [Matrix.kroneckerReindex_apply_finProdFinEquiv, castSize_apply]
  fin_cases i₁ <;> fin_cases j₁
  · have hi : (finProdFinEquiv ((0 : Fin 2), i₂)).val < m := by
      change i₂.val + m * 0 < m
      omega
    have hj : (finProdFinEquiv ((0 : Fin 2), j₂)).val < n := by
      change j₂.val + n * 0 < n
      omega
    rw [block2x2, vStack_apply_lt _ _ _ _ hi, hStack_apply_lt _ _ _ _ hj,
      Matrix.smul_apply, smul_eq_mul]
    congr 2
  · have hi : (finProdFinEquiv ((0 : Fin 2), i₂)).val < m := by
      change i₂.val + m * 0 < m
      omega
    have hj : n ≤ (finProdFinEquiv ((1 : Fin 2), j₂)).val := by
      change n ≤ j₂.val + n * 1
      omega
    rw [block2x2, vStack_apply_lt _ _ _ _ hi, hStack_apply_ge _ _ _ _ hj,
      Matrix.smul_apply, smul_eq_mul]
    congr 2
    ext
    change j₂.val = (j₂.val + n * 1) - n
    omega
  · have hi : m ≤ (finProdFinEquiv ((1 : Fin 2), i₂)).val := by
      change m ≤ i₂.val + m * 1
      omega
    have hj : (finProdFinEquiv ((0 : Fin 2), j₂)).val < n := by
      change j₂.val + n * 0 < n
      omega
    rw [block2x2, vStack_apply_ge _ _ _ _ hi, hStack_apply_lt _ _ _ _ hj,
      Matrix.smul_apply, smul_eq_mul]
    congr 2
    ext
    change i₂.val = (i₂.val + m * 1) - m
    omega
  · have hi : m ≤ (finProdFinEquiv ((1 : Fin 2), i₂)).val := by
      change m ≤ i₂.val + m * 1
      omega
    have hj : n ≤ (finProdFinEquiv ((1 : Fin 2), j₂)).val := by
      change n ≤ j₂.val + n * 1
      omega
    rw [block2x2, vStack_apply_ge _ _ _ _ hi, hStack_apply_ge _ _ _ _ hj,
      Matrix.smul_apply, smul_eq_mul]
    congr 2 <;> ext
    · change i₂.val = (i₂.val + m * 1) - m
      omega
    · change j₂.val = (j₂.val + n * 1) - n
      omega

private theorem one_smul_matrix {m n : ℕ} {R : Type*} [MulOneClass R]
    (X : Matrix (Fin m) (Fin n) R) : (1 : R) • X = X := by
  ext i j
  simp

private theorem zero_smul_matrix {m n : ℕ} {R : Type*} [MulZeroClass R]
    (X : Matrix (Fin m) (Fin n) R) : (0 : R) • X = 0 := by
  ext i j
  simp

/-- Block decomposition of $I_2 \otimes X$. -/
theorem kroneckerReindex_one_two_left {m n : ℕ} {R : Type*} [MulZeroOneClass R]
    (X : Matrix (Fin m) (Fin n) R) :
    Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) R) X =
      castSize (Nat.two_mul m).symm (Nat.two_mul n).symm (block2x2 X 0 0 X) := by
  rw [kroneckerReindex_finTwo_left]
  simp [one_smul_matrix, zero_smul_matrix]

/-- Block decomposition of $K_2 \otimes X$. -/
theorem kroneckerReindex_reversal_two_left {m n : ℕ} {R : Type*} [MulZeroOneClass R]
    (X : Matrix (Fin m) (Fin n) R) :
    Matrix.kroneckerReindex (Matrix.reversal 2 R) X =
      castSize (Nat.two_mul m).symm (Nat.two_mul n).symm (block2x2 0 X X 0) := by
  rw [kroneckerReindex_finTwo_left]
  simp [Matrix.reversal_apply, one_smul_matrix, zero_smul_matrix]

/-- Block decomposition of $J_2 \otimes X$. -/
theorem kroneckerReindex_rectAllOnes_two_two_left {m n : ℕ} {R : Type*} [MulOneClass R]
    (X : Matrix (Fin m) (Fin n) R) :
    Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin 2) (Fin 2) R) X =
      castSize (Nat.two_mul m).symm (Nat.two_mul n).symm (block2x2 X X X X) := by
  rw [kroneckerReindex_finTwo_left]
  simp [Matrix.rectAllOnes_apply, one_smul_matrix]

/-- Vertical stacking decomposition of $J_{2, 1} \otimes X$. -/
theorem kroneckerReindex_rectAllOnes_two_one {m n : ℕ} {R : Type*} [MulOneClass R]
    (X : Matrix (Fin m) (Fin n) R) :
    Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin 2) (Fin 1) R) X =
      castSize (Nat.two_mul m).symm (Nat.one_mul n).symm (vStack X X) := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  fin_cases j₁
  rw [Matrix.kroneckerReindex_apply_finProdFinEquiv, castSize_apply, Matrix.rectAllOnes_apply,
    one_mul]
  fin_cases i₁
  · have hi : (finProdFinEquiv ((0 : Fin 2), i₂)).val < m := by
      change i₂.val + m * 0 < m
      omega
    rw [vStack_apply_lt X X _ _ hi]
    congr 2
  · have hi : m ≤ (finProdFinEquiv ((1 : Fin 2), i₂)).val := by
      change m ≤ i₂.val + m * 1
      omega
    rw [vStack_apply_ge X X _ _ hi]
    congr 1
    ext
    change i₂.val = (i₂.val + m * 1) - m
    omega

/-- Horizontal concatenation decomposition of $J_{1, 2} \otimes X$. -/
theorem kroneckerReindex_rectAllOnes_one_two {m n : ℕ} {R : Type*} [MulOneClass R]
    (X : Matrix (Fin m) (Fin n) R) :
    Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin 1) (Fin 2) R) X =
      castSize (Nat.one_mul m).symm (Nat.two_mul n).symm (hStack X X) := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  fin_cases i₁
  rw [Matrix.kroneckerReindex_apply_finProdFinEquiv, castSize_apply, Matrix.rectAllOnes_apply,
    one_mul]
  fin_cases j₁
  · have hj : (finProdFinEquiv ((0 : Fin 2), j₂)).val < n := by
      change j₂.val + n * 0 < n
      omega
    rw [hStack_apply_lt X X _ _ hj]
    congr 2
  · have hj : n ≤ (finProdFinEquiv ((1 : Fin 2), j₂)).val := by
      change n ≤ j₂.val + n * 1
      omega
    rw [hStack_apply_ge X X _ _ hj]
    congr 1
    ext
    change j₂.val = (j₂.val + n * 1) - n
    omega

/-- Sum of the $2 \times 2$ identity and exchange matrices: $I_2 + K_2 = J_2$. -/
theorem one_add_reversal_finTwo (R : Type*) [AddZeroClass R] [One R] :
    (1 : Matrix (Fin 2) (Fin 2) R) + Matrix.reversal 2 R =
      Matrix.rectAllOnes (Fin 2) (Fin 2) R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.reversal_apply, Matrix.rectAllOnes_apply]

end BlockMatrices

/-! ### 5. Row-truncation operator `alpha` -/

section Alpha

/-- Row-truncation operator $\alpha_s(X)$ extracting the first $\lfloor m / s \rfloor$ rows of an
$m \times l$ matrix `X`. -/
def alpha (s : ℕ) {m l : ℕ} {R : Type*} (X : Matrix (Fin m) (Fin l) R) :
    Matrix (Fin (m / s)) (Fin l) R :=
  X.submatrix (Fin.castLE (Nat.div_le_self m s)) id

/-- Definitional unfolding of `alpha`. -/
theorem alpha_def (s : ℕ) {m l : ℕ} {R : Type*} (X : Matrix (Fin m) (Fin l) R) :
    alpha s X = X.submatrix (Fin.castLE (Nat.div_le_self m s)) id :=
  rfl

/-- Entrywise evaluation of `alpha s X`. -/
@[simp, grind =]
theorem alpha_apply (s : ℕ) {m l : ℕ} {R : Type*} (X : Matrix (Fin m) (Fin l) R)
    (i : Fin (m / s)) (j : Fin l) :
    alpha s X i j = X ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self m s)⟩ j :=
  rfl

/-- `alpha s` distributes over matrix addition. -/
theorem alpha_add (s : ℕ) {m l : ℕ} {R : Type*} [Add R] (X Y : Matrix (Fin m) (Fin l) R) :
    alpha s (X + Y) = alpha s X + alpha s Y :=
  rfl

/-- `alpha s` commutes with scalar multiplication. -/
theorem alpha_smul (s : ℕ) {m l : ℕ} {S R : Type*} [SMul S R]
    (c : S) (X : Matrix (Fin m) (Fin l) R) :
    alpha s (c • X) = c • alpha s X :=
  rfl

/-- `alpha s` associates with right matrix multiplication: $\alpha_s(X Y) = \alpha_s(X) Y$. -/
theorem alpha_mul (s : ℕ) {m l p : ℕ} {R : Type*} [Mul R] [AddCommMonoid R]
    (X : Matrix (Fin m) (Fin l) R) (Y : Matrix (Fin l) (Fin p) R) :
    alpha s (X * Y) = alpha s X * Y := by
  ext i j
  simp [alpha_apply, Matrix.mul_apply]

/-- Row truncation of a rectangular all-ones matrix:
$\alpha_s(J_{m, l}) = J_{\lfloor m/s \rfloor, l}$. -/
theorem alpha_rectAllOnes (s m l : ℕ) (R : Type*) [One R] :
    alpha s (Matrix.rectAllOnes (Fin m) (Fin l) R) =
      Matrix.rectAllOnes (Fin (m / s)) (Fin l) R := by
  ext i j
  simp [Matrix.rectAllOnes_apply]

/-- Compatibility of `alpha s` with `castSize`. -/
theorem alpha_castSize (s : ℕ) {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {R : Type*} (X : Matrix (Fin m₁) (Fin n₁) R) :
    alpha s (castSize hm hn X) = castSize (congrArg (· / s) hm) hn (alpha s X) := by
  subst hm hn
  rfl

/-- Left cancellation of $J_{s, 1} \otimes Z$ under $\alpha_s$ for $s > 0$. -/
theorem alpha_kroneckerReindex_rectAllOnes_left {s q l : ℕ} (hs : 0 < s) {R : Type*}
    [MulOneClass R] (Z : Matrix (Fin q) (Fin l) R) :
    castSize (Nat.mul_div_right q hs) (Nat.one_mul l)
      (alpha s (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin s) (Fin 1) R) Z)) = Z := by
  ext i j
  have hi_lt : i.val < (s * q) / s := Nat.lt_of_lt_of_eq i.isLt (Nat.mul_div_right q hs).symm
  have hj_lt : j.val < 1 * l := Nat.lt_of_lt_of_eq j.isLt (Nat.one_mul l).symm
  have hi : (⟨i.val, Nat.lt_of_lt_of_le hi_lt (Nat.div_le_self (s * q) s)⟩ : Fin (s * q)) =
      finProdFinEquiv (⟨0, hs⟩, i) := by
    ext
    change i.val = i.val + q * 0
    omega
  have hj : (⟨j.val, hj_lt⟩ : Fin (1 * l)) = finProdFinEquiv ((0 : Fin 1), j) := by
    ext
    change j.val = j.val + l * 0
    omega
  rw [castSize_apply, alpha_apply, hi, hj, Matrix.kroneckerReindex_apply_finProdFinEquiv,
    Matrix.rectAllOnes_apply, one_mul]

/-- Compatibility of $\alpha_s$ with a right Kronecker factor $J_{1, 2}$:
$\alpha_s(X \otimes J_{1, 2}) = \alpha_s(X) \otimes J_{1, 2}$. -/
theorem alpha_kroneckerReindex_rectAllOnes_right_two (s : ℕ) {m l : ℕ} {R : Type*}
    [MulOneClass R] (X : Matrix (Fin m) (Fin l) R) :
    alpha s (Matrix.kroneckerReindex X (Matrix.rectAllOnes (Fin 1) (Fin 2) R)) =
      castSize ((Nat.mul_one (m / s)).trans (congrArg (· / s) (Nat.mul_one m).symm)) rfl
        (Matrix.kroneckerReindex (alpha s X) (Matrix.rectAllOnes (Fin 1) (Fin 2) R)) := by
  ext i j
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hi_lt : i.val < m / s := Nat.lt_of_lt_of_eq i.isLt (congrArg (· / s) (Nat.mul_one m))
  let i' : Fin m := ⟨i.val, Nat.lt_of_lt_of_le hi_lt (Nat.div_le_self m s)⟩
  let i'' : Fin (m / s) := ⟨i.val, hi_lt⟩
  have hiL : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self (m * 1) s)⟩ : Fin (m * 1)) =
      finProdFinEquiv (i', (0 : Fin 1)) := by
    ext
    change i.val = 0 + 1 * i.val
    omega
  have hiR_lt : i.val < (m / s) * 1 :=
    Nat.lt_of_lt_of_eq hi_lt (Nat.mul_one (m / s)).symm
  have hiR : (⟨i.val, hiR_lt⟩ : Fin ((m / s) * 1)) = finProdFinEquiv (i'', (0 : Fin 1)) := by
    ext
    change i.val = 0 + 1 * i.val
    omega
  rw [alpha_apply, hiL, Matrix.kroneckerReindex_apply_finProdFinEquiv, castSize_apply, hiR,
    Matrix.kroneckerReindex_apply_finProdFinEquiv, alpha_apply]

/-- `alpha s` preserves the $\{0, 1\}$-matrix property. -/
theorem alpha_isZeroOneMatrix (s : ℕ) {m l : ℕ} {R : Type*} [Zero R] [One R]
    {X : Matrix (Fin m) (Fin l) R} (hX : AssociationScheme.IsZeroOneMatrix X) :
    AssociationScheme.IsZeroOneMatrix (alpha s X) :=
  fun _ j ↦ hX _ j

/-- `alpha s` preserves constant row sums. -/
theorem hasConstRowSum_alpha (s : ℕ) {m l : ℕ} {R : Type*} [AddCommMonoid R]
    {X : Matrix (Fin m) (Fin l) R} {r : R} (hX : X.HasConstRowSum r) :
    (alpha s X).HasConstRowSum r :=
  hX.submatrix_equiv (Fin.castLE (Nat.div_le_self m s)) (Equiv.refl (Fin l))

end Alpha

end Papers.arxiv_2509_25425
