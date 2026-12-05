module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angikar Ghosal, Andreas Karrenbauer,
   "Engineering Insights into Biclique Partitions and Fractional Binary Ranks of Matrices",
   arXiv:2502.06730, https://arxiv.org/abs/2502.06730. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.FoolingSet
public import CslibFrontier.Computability.Communication.Nondeterministic.CoverNumber
public import CslibFrontier.Computability.Communication.Nondeterministic.PartitionCover
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Biclique Partitions and Fractional Binary Ranks

Core definitions, canonical carriers, basic API lemmas, and upstream bridges for
Angikar Ghosal and Andreas Karrenbauer, *Engineering Insights into Biclique Partitions and
Fractional Binary Ranks of Matrices* (`arXiv:2502.06730`, Sections 2–3).

## Main definitions

- `Papers.arxiv_2502_06730.IsZeroOne`: `{0, 1}`-valued matrices.
- `Papers.arxiv_2502_06730.MatrixEdge`: a `1`-entry `(row, col)` of a matrix `A`.
- `Papers.arxiv_2502_06730.Biclique`: a nonempty combinatorial rectangle of `1`-entries of `A`.
- `Papers.arxiv_2502_06730.IsMaximalBiclique`: inclusion-wise maximality of a biclique.
- `Papers.arxiv_2502_06730.bipartiteGraph` and `weakBipartiteProduct`: the bipartite graph `G_A`
  and weak bipartite product `G ⊗ H` (Section 2, `main.tex:183, 423`).
- `Papers.arxiv_2502_06730.kroneckerPow`: the `k`-th Kronecker power `A^{\otimes k}`.
- `Papers.arxiv_2502_06730.isolationNum`, `bicliquePartitionNum`, `bicliqueCoverNum`,
  `fracBicliquePartitionNum`, `fracBicliqueCoverNum`, `asympFracBicliquePartitionNum`,
  `asympBinaryRank`: the rank and biclique parameters `i(A)`, `bp(A)`, `bc(A)`, `bp_f(A)`,
  `bc_f(A)`, `bp_f^\infty(A)`, `bp^\infty(A)`.
- `Papers.arxiv_2502_06730.BinaryRankMultiplicativityConjecture`: the binary rank
  multiplicativity conjecture (Section 3, `main.tex:426-431`).
- `Papers.arxiv_2502_06730.dominoMatrix` and `crownMatrix`: the `3 × 3` Domino matrix `D` and
  the `5 × 5` Crown matrix `\overline{I}_5`.
-/

public section

open scoped BigOperators Kronecker Matrix

namespace Papers.arxiv_2502_06730

/-! ### 1. Zero-One Matrices, Edges, Bicliques, and Bipartite Graphs -/

section Bicliques

variable {m n m' n' R K : Type*}

/-- A matrix `A : Matrix m n R` is a `{0, 1}`-matrix (binary matrix) if every entry is `0` or `1`
(`main.tex:163`). -/
def IsZeroOne [Zero R] [One R] (A : Matrix m n R) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

/-- Semantic characterization of `IsZeroOne`. -/
theorem isZeroOne_iff [Zero R] [One R] {A : Matrix m n R} :
    IsZeroOne A ↔ ∀ i j, A i j = 0 ∨ A i j = 1 := Iff.rfl

/-- Every entry of a `{0, 1}`-matrix equals `0` or `1`. -/
theorem IsZeroOne.apply [Zero R] [One R] {A : Matrix m n R} (hA : IsZeroOne A) (i : m) (j : n) :
    A i j = 0 ∨ A i j = 1 := hA i j

theorem isZeroOne_submatrix [Zero R] [One R] {A : Matrix m n R} (hA : IsZeroOne A)
    (f : m' → m) (g : n' → n) : IsZeroOne (A.submatrix f g) :=
  fun i j ↦ hA (f i) (g j)

theorem isZeroOne_reindex [Zero R] [One R] {A : Matrix m n R} (hA : IsZeroOne A)
    (e₁ : m ≃ m') (e₂ : n ≃ n') : IsZeroOne (Matrix.reindex e₁ e₂ A) :=
  isZeroOne_submatrix hA e₁.symm e₂.symm

theorem isZeroOne_transpose [Zero R] [One R] {A : Matrix m n R} (hA : IsZeroOne A) :
    IsZeroOne Aᵀ :=
  fun i j ↦ hA j i

theorem IsZeroOne.nonneg [Zero R] [One R] [Preorder R] [ZeroLEOneClass R]
    {A : Matrix m n R} (hA : IsZeroOne A) (i : m) (j : n) : 0 ≤ A i j := by
  rcases hA i j with h0 | h1
  · rw [h0]
  · rw [h1]; exact zero_le_one

theorem IsZeroOne.le_one [Zero R] [One R] [Preorder R] [ZeroLEOneClass R]
    {A : Matrix m n R} (hA : IsZeroOne A) (i : m) (j : n) : A i j ≤ 1 := by
  rcases hA i j with h0 | h1
  · rw [h0]; exact zero_le_one
  · rw [h1]

/-- A `1`-entry (edge) of a matrix `A : Matrix m n R`. -/
@[ext]
structure MatrixEdge [One R] (A : Matrix m n R) where
  /-- Row index of the `1`-entry. -/
  row : m
  /-- Column index of the `1`-entry. -/
  col : n
  /-- Witness that `A row col = 1`. -/
  eq_one : A row col = 1

/-- A biclique (nonempty all-ones combinatorial rectangle) of a matrix `A : Matrix m n R`. -/
@[ext]
structure Biclique [One R] (A : Matrix m n R) where
  /-- Left vertex set (row indices). -/
  rows : Finset m
  /-- Right vertex set (column indices). -/
  cols : Finset n
  /-- The row set is nonempty. -/
  rows_nonempty : rows.Nonempty
  /-- The column set is nonempty. -/
  cols_nonempty : cols.Nonempty
  /-- Every `(i, j) ∈ rows × cols` is a `1`-entry of `A`. -/
  all_ones : ∀ ⦃i : m⦄, i ∈ rows → ∀ ⦃j : n⦄, j ∈ cols → A i j = 1

namespace MatrixEdge

/-- Equivalence between `MatrixEdge A` and the subtype `{ p : m × n // A p.1 p.2 = 1 }`. -/
def toSubtypeEquiv [One R] (A : Matrix m n R) :
    MatrixEdge A ≃ { p : m × n // A p.1 p.2 = 1 } where
  toFun e := ⟨(e.row, e.col), e.eq_one⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem toSubtypeEquiv_apply [One R] (A : Matrix m n R) (e : MatrixEdge A) :
    toSubtypeEquiv A e = ⟨(e.row, e.col), e.eq_one⟩ := by rfl

instance instFinite [Finite m] [Finite n] [One R] (A : Matrix m n R) :
    Finite (MatrixEdge A) :=
  Finite.of_equiv _ (toSubtypeEquiv A).symm

end MatrixEdge

namespace Biclique

/-- Injection of `Biclique A` into `Finset m × Finset n`. -/
theorem toProd_injective [One R] (A : Matrix m n R) :
    Function.Injective (fun B : Biclique A ↦ (B.rows, B.cols)) := by
  intro B₁ B₂ h
  cases B₁; cases B₂
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

instance instFinite [Finite m] [Finite n] [One R] (A : Matrix m n R) :
    Finite (Biclique A) :=
  Finite.of_injective (fun B : Biclique A ↦ (B.rows, B.cols)) (toProd_injective A)

/-- Membership of a coordinate pair `(i, j)` in a biclique `B`. -/
def Contains [One R] {A : Matrix m n R} (B : Biclique A) (i : m) (j : n) : Prop :=
  i ∈ B.rows ∧ j ∈ B.cols

/-- Semantic characterization of biclique membership. -/
theorem contains_iff [One R] {A : Matrix m n R} (B : Biclique A) (i : m) (j : n) :
    B.Contains i j ↔ i ∈ B.rows ∧ j ∈ B.cols := Iff.rfl

/-- Row membership projection from `B.Contains i j`. -/
theorem Contains.mem_rows [One R] {A : Matrix m n R} {B : Biclique A} {i : m} {j : n}
    (h : B.Contains i j) : i ∈ B.rows := h.1

/-- Column membership projection from `B.Contains i j`. -/
theorem Contains.mem_cols [One R] {A : Matrix m n R} {B : Biclique A} {i : m} {j : n}
    (h : B.Contains i j) : j ∈ B.cols := h.2

/-- Construct `B.Contains i j` from row and column membership. -/
theorem contains_of_mem [One R] {A : Matrix m n R} {B : Biclique A} {i : m} {j : n}
    (hi : i ∈ B.rows) (hj : j ∈ B.cols) : B.Contains i j := ⟨hi, hj⟩

/-- Two bicliques of `A` coincide iff they contain the same coordinate pairs. -/
theorem ext_contains [One R] {A : Matrix m n R} {B₁ B₂ : Biclique A}
    (h : ∀ i j, B₁.Contains i j ↔ B₂.Contains i j) : B₁ = B₂ := by
  refine Biclique.ext ?_ ?_
  · ext i
    obtain ⟨j₁, hj₁⟩ := B₁.cols_nonempty
    obtain ⟨j₂, hj₂⟩ := B₂.cols_nonempty
    exact ⟨fun hi ↦ ((h i j₁).mp ⟨hi, hj₁⟩).1, fun hi ↦ ((h i j₂).mpr ⟨hi, hj₂⟩).1⟩
  · ext j
    obtain ⟨i₁, hi₁⟩ := B₁.rows_nonempty
    obtain ⟨i₂, hi₂⟩ := B₂.rows_nonempty
    exact ⟨fun hj ↦ ((h i₁ j).mp ⟨hi₁, hj⟩).2, fun hj ↦ ((h i₂ j).mpr ⟨hi₂, hj⟩).2⟩

/-- The binary rank-one indicator matrix `u_B v_B^T` of a biclique `B` (`main.tex:183`). -/
noncomputable def toMatrix [One R] [Zero K] [One K] {A : Matrix m n R}
    (B : Biclique A) : Matrix m n K :=
  Matrix.of fun i j ↦ if (Classical.propDecidable (B.Contains i j)).decide then 1 else 0

theorem toMatrix_apply_of_contains [One R] [Zero K] [One K] {A : Matrix m n R}
    {B : Biclique A} {i : m} {j : n} (h : B.Contains i j) :
    B.toMatrix (K := K) i j = 1 := by
  simp [toMatrix, decide_eq_true_eq, h]

theorem toMatrix_apply_of_not_contains [One R] [Zero K] [One K] {A : Matrix m n R}
    {B : Biclique A} {i : m} {j : n} (h : ¬ B.Contains i j) :
    B.toMatrix (K := K) i j = 0 := by
  simp [toMatrix, decide_eq_true_eq, h]

theorem isZeroOne_toMatrix [One R] [Zero K] [One K] {A : Matrix m n R} (B : Biclique A) :
    IsZeroOne (B.toMatrix (K := K)) := by
  intro i j
  by_cases h : B.Contains i j
  · exact Or.inr (B.toMatrix_apply_of_contains h)
  · exact Or.inl (B.toMatrix_apply_of_not_contains h)

/-- Every single `1`-entry `(i, j)` of `A` defines a `1 × 1` singleton biclique. -/
def singleton [One R] {A : Matrix m n R} (i : m) (j : n) (hij : A i j = 1) : Biclique A where
  rows := {i}
  cols := {j}
  rows_nonempty := Finset.singleton_nonempty i
  cols_nonempty := Finset.singleton_nonempty j
  all_ones := by
    intro i' hi' j' hj'
    rw [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj']
    exact hij

@[simp]
theorem rows_singleton [One R] {A : Matrix m n R} (i : m) (j : n) (hij : A i j = 1) :
    (singleton i j hij).rows = {i} := by rfl

@[simp]
theorem cols_singleton [One R] {A : Matrix m n R} (i : m) (j : n) (hij : A i j = 1) :
    (singleton i j hij).cols = {j} := by rfl

theorem contains_singleton_iff [One R] {A : Matrix m n R} {i i' : m} {j j' : n}
    (hij : A i j = 1) :
    (singleton i j hij).Contains i' j' ↔ i' = i ∧ j' = j := by
  simp [Contains]

/-- Transposing a biclique of `A` yields a biclique of `Aᵀ`. -/
def transpose [One R] {A : Matrix m n R} (B : Biclique A) : Biclique Aᵀ where
  rows := B.cols
  cols := B.rows
  rows_nonempty := B.cols_nonempty
  cols_nonempty := B.rows_nonempty
  all_ones := fun _ hj _ hi ↦ B.all_ones hi hj

@[simp]
theorem transpose_transpose [One R] {A : Matrix m n R} (B : Biclique A) :
    B.transpose.transpose = B := by rfl

/-- Transport a biclique along a matrix reindexing `e₁ : m ≃ m'`, `e₂ : n ≃ n'`. -/
def reindex [One R] {A : Matrix m n R} (e₁ : m ≃ m') (e₂ : n ≃ n') (B : Biclique A) :
    Biclique (Matrix.reindex e₁ e₂ A) where
  rows := B.rows.map e₁.toEmbedding
  cols := B.cols.map e₂.toEmbedding
  rows_nonempty := B.rows_nonempty.map
  cols_nonempty := B.cols_nonempty.map
  all_ones := by
    intro i' hi' j' hj'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hi'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hj'
    simpa [Matrix.reindex_apply] using B.all_ones hi hj

/-- Equivalence of bicliques induced by a matrix reindexing. -/
def reindexEquiv [One R] (A : Matrix m n R) (e₁ : m ≃ m') (e₂ : n ≃ n') :
    Biclique A ≃ Biclique (Matrix.reindex e₁ e₂ A) where
  toFun := reindex e₁ e₂
  invFun B :=
    { rows := B.rows.map e₁.symm.toEmbedding
      cols := B.cols.map e₂.symm.toEmbedding
      rows_nonempty := B.rows_nonempty.map
      cols_nonempty := B.cols_nonempty.map
      all_ones := by
        intro i hi j hj
        obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
        obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
        simpa [Matrix.reindex_apply] using B.all_ones hi' hj' }
  left_inv B := by
    ext i
    · simp [reindex]
    · simp [reindex]
  right_inv B := by
    ext i
    · simp [reindex]
    · simp [reindex]

@[simp]
theorem contains_reindex_iff [One R] {A : Matrix m n R} (e₁ : m ≃ m') (e₂ : n ≃ n')
    (B : Biclique A) (i' : m') (j' : n') :
    (B.reindex e₁ e₂).Contains i' j' ↔ B.Contains (e₁.symm i') (e₂.symm j') := by
  simp only [Contains, reindex, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩
    simpa using And.intro hi hj
  · rintro ⟨hi, hj⟩
    exact ⟨⟨e₁.symm i', hi, e₁.apply_symm_apply i'⟩, ⟨e₂.symm j', hj, e₂.apply_symm_apply j'⟩⟩

/-- Subbiclique partial order: `B₁ ≤ B₂` iff `B₁.rows ⊆ B₂.rows` and `B₁.cols ⊆ B₂.cols`. -/
instance instLE [One R] {A : Matrix m n R} : LE (Biclique A) where
  le B₁ B₂ := B₁.rows ⊆ B₂.rows ∧ B₁.cols ⊆ B₂.cols

instance instPartialOrder [One R] {A : Matrix m n R} : PartialOrder (Biclique A) where
  le := (· ≤ ·)
  le_refl B := ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩
  le_antisymm _ _ h₁₂ h₂₁ :=
    Biclique.ext (Finset.Subset.antisymm h₁₂.1 h₂₁.1) (Finset.Subset.antisymm h₁₂.2 h₂₁.2)

theorem le_iff [One R] {A : Matrix m n R} {B₁ B₂ : Biclique A} :
    B₁ ≤ B₂ ↔ B₁.rows ⊆ B₂.rows ∧ B₁.cols ⊆ B₂.cols := Iff.rfl

/-- The Kronecker product of two bicliques `B₁` of `A₁` and `B₂` of `A₂`. -/
def kronecker [Monoid R] {A₁ : Matrix m n R} {A₂ : Matrix m' n' R}
    (B₁ : Biclique A₁) (B₂ : Biclique A₂) : Biclique (A₁ ⊗ₖ A₂) where
  rows := B₁.rows ×ˢ B₂.rows
  cols := B₁.cols ×ˢ B₂.cols
  rows_nonempty := B₁.rows_nonempty.product B₂.rows_nonempty
  cols_nonempty := B₁.cols_nonempty.product B₂.cols_nonempty
  all_ones := by
    rintro ⟨i₁, i₂⟩ hi ⟨j₁, j₂⟩ hj
    rw [Finset.mem_product] at hi hj
    rw [Matrix.kroneckerMap_apply, B₁.all_ones hi.1 hj.1, B₂.all_ones hi.2 hj.2, one_mul]

@[simp]
theorem kronecker_rows [Monoid R] {A₁ : Matrix m n R} {A₂ : Matrix m' n' R}
    (B₁ : Biclique A₁) (B₂ : Biclique A₂) :
    (B₁.kronecker B₂).rows = B₁.rows ×ˢ B₂.rows := by rfl

@[simp]
theorem kronecker_cols [Monoid R] {A₁ : Matrix m n R} {A₂ : Matrix m' n' R}
    (B₁ : Biclique A₁) (B₂ : Biclique A₂) :
    (B₁.kronecker B₂).cols = B₁.cols ×ˢ B₂.cols := by rfl

@[simp]
theorem contains_kronecker_iff [Monoid R] {A₁ : Matrix m n R} {A₂ : Matrix m' n' R}
    (B₁ : Biclique A₁) (B₂ : Biclique A₂) (i : m × m') (j : n × n') :
    (B₁.kronecker B₂).Contains i j ↔ B₁.Contains i.1 j.1 ∧ B₂.Contains i.2 j.2 := by
  simp only [Contains, kronecker, Finset.mem_product]
  tauto

end Biclique

/-- A biclique `B` of `A` is inclusion-wise **maximal** if no strictly larger biclique of `A`
contains it (`main.tex:214`). -/
def IsMaximalBiclique [One R] {A : Matrix m n R} (B : Biclique A) : Prop :=
  ∀ B' : Biclique A, B ≤ B' → B' = B

/-- Semantic characterization of `IsMaximalBiclique`. -/
theorem isMaximalBiclique_iff [One R] {A : Matrix m n R} {B : Biclique A} :
    IsMaximalBiclique B ↔ ∀ B' : Biclique A, B ≤ B' → B' = B := Iff.rfl

/-- Any biclique containing a maximal biclique equals it. -/
theorem IsMaximalBiclique.eq_of_le [One R] {A : Matrix m n R} {B B' : Biclique A}
    (hmax : IsMaximalBiclique B) (hle : B ≤ B') : B' = B := hmax B' hle

/-- Every biclique of a finite matrix `A` is contained in an inclusion-wise maximal biclique. -/
theorem exists_isMaximalBiclique_ge [Finite m] [Finite n] [One R] {A : Matrix m n R}
    (B : Biclique A) : ∃ M : Biclique A, B ≤ M ∧ IsMaximalBiclique M := by
  classical
  let _ := Fintype.ofFinite (Biclique A)
  let S : Finset (Biclique A) := Finset.univ.filter (fun B' ↦ B ≤ B')
  have hS : S.Nonempty := ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  obtain ⟨M, hM, hmax⟩ := S.exists_max_image (fun B' ↦ B'.rows.card + B'.cols.card) hS
  have hBM : B ≤ M := (Finset.mem_filter.mp hM).2
  refine ⟨M, hBM, fun B' hMB' ↦ ?_⟩
  have hB'S : B' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBM.trans hMB'⟩
  have hcard := hmax B' hB'S
  have h1 : M.rows.card ≤ B'.rows.card := Finset.card_le_card hMB'.1
  have h2 : M.cols.card ≤ B'.cols.card := Finset.card_le_card hMB'.2
  have heq1 : M.rows = B'.rows := Finset.eq_of_subset_of_card_le hMB'.1 (by omega)
  have heq2 : M.cols = B'.cols := Finset.eq_of_subset_of_card_le hMB'.2 (by omega)
  exact (Biclique.ext heq1 heq2).symm

/-- The bipartite graph `G_A` on vertex set `m ⊕ n` associated to a matrix `A : Matrix m n R`
(`main.tex:183`). -/
def bipartiteGraph [One R] (A : Matrix m n R) : SimpleGraph (m ⊕ n) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => A i j = 1
    | Sum.inr j, Sum.inl i => A i j = 1
    | _, _ => False
  symm := ⟨by rintro (i | j) (i' | j') h <;> exact h⟩
  loopless := ⟨by rintro (i | j) h <;> exact h⟩

/-- The weak bipartite product `G ⊗ H` of two bipartite graphs with ordered bipartitions `(m, n)`
and `(m', n')` (`main.tex:423`). -/
def weakBipartiteProduct (G : SimpleGraph (m ⊕ n)) (H : SimpleGraph (m' ⊕ n')) :
    SimpleGraph ((m × m') ⊕ (n × n')) where
  Adj u v := match u, v with
    | Sum.inl p, Sum.inr q => G.Adj (Sum.inl p.1) (Sum.inr q.1) ∧ H.Adj (Sum.inl p.2) (Sum.inr q.2)
    | Sum.inr q, Sum.inl p => G.Adj (Sum.inl p.1) (Sum.inr q.1) ∧ H.Adj (Sum.inl p.2) (Sum.inr q.2)
    | _, _ => False
  symm := ⟨by rintro (p | q) (p' | q') h <;> exact h⟩
  loopless := ⟨by rintro (p | q) h <;> exact h⟩

/-- In a `{0, 1}`-matrix over a semiring with `1 ≠ 0`, `a * b = 1 ↔ a = 1 ∧ b = 1`. -/
theorem mul_eq_one_iff_of_isZeroOne [MulZeroOneClass R] [NeZero (1 : R)]
    {a b : R} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [zero_ne_one]

/-- The Kronecker product of two `{0, 1}`-matrices is a `{0, 1}`-matrix. -/
theorem isZeroOne_kronecker [MulZeroOneClass R] {A : Matrix m n R} {B : Matrix m' n' R}
    (hA : IsZeroOne A) (hB : IsZeroOne B) : IsZeroOne (A ⊗ₖ B) := by
  rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [Matrix.kroneckerMap_apply]
  rcases hA i₁ j₁ with h1 | h1 <;> rcases hB i₂ j₂ with h2 | h2
  · left; simp [h1, h2]
  · left; simp [h1, h2]
  · left; simp [h1, h2]
  · right; simp [h1, h2]

/-- The bipartite graph of `A ⊗ₖ B` equals the weak bipartite product of `G_A` and `G_B`
(`main.tex:423`). -/
theorem bipartiteGraph_kronecker [MulZeroOneClass R] [NeZero (1 : R)]
    {A : Matrix m n R} {B : Matrix m' n' R} (hA : IsZeroOne A) (hB : IsZeroOne B) :
    bipartiteGraph (A ⊗ₖ B) = weakBipartiteProduct (bipartiteGraph A) (bipartiteGraph B) := by
  ext (p | q) (p' | q')
  · simp [bipartiteGraph, weakBipartiteProduct]
  · simp only [bipartiteGraph, weakBipartiteProduct, Matrix.kroneckerMap_apply]
    exact mul_eq_one_iff_of_isZeroOne (hA p.1 q'.1) (hB p.2 q'.2)
  · simp only [bipartiteGraph, weakBipartiteProduct, Matrix.kroneckerMap_apply]
    exact mul_eq_one_iff_of_isZeroOne (hA p'.1 q.1) (hB p'.2 q.2)
  · simp [bipartiteGraph, weakBipartiteProduct]

end Bicliques

/-! ### 2. Kronecker Powers -/

section KroneckerPow

variable {m n R : Type*}

/-- The `k`-th Kronecker power `A^{\otimes k}` of a matrix `A : Matrix m n R`, indexed by
`(Fin k → m)` and `(Fin k → n)`. -/
def kroneckerPow [CommMonoid R] (A : Matrix m n R) (k : ℕ) :
    Matrix (Fin k → m) (Fin k → n) R :=
  Matrix.of fun u v ↦ ∏ t : Fin k, A (u t) (v t)

theorem kroneckerPow_apply [CommMonoid R] (A : Matrix m n R) (k : ℕ)
    (u : Fin k → m) (v : Fin k → n) :
    kroneckerPow A k u v = ∏ t : Fin k, A (u t) (v t) := by rfl

theorem isZeroOne_kroneckerPow [CommMonoidWithZero R] {A : Matrix m n R}
    (hA : IsZeroOne A) (k : ℕ) : IsZeroOne (kroneckerPow A k) := by
  intro u v
  rw [kroneckerPow_apply]
  by_cases hall : ∀ t : Fin k, A (u t) (v t) = 1
  · right; exact Finset.prod_eq_one fun t _ ↦ hall t
  · push Not at hall
    obtain ⟨t, ht⟩ := hall
    left
    have h0 : A (u t) (v t) = 0 := (hA (u t) (v t)).resolve_right ht
    exact Finset.prod_eq_zero (Finset.mem_univ t) h0

theorem kroneckerPow_eq_one_iff [CommMonoidWithZero R] [NeZero (1 : R)]
    {A : Matrix m n R} (hA : IsZeroOne A) (k : ℕ) (u : Fin k → m) (v : Fin k → n) :
    kroneckerPow A k u v = 1 ↔ ∀ t : Fin k, A (u t) (v t) = 1 := by
  rw [kroneckerPow_apply]
  constructor
  · intro h t
    by_contra ht
    have h0 : A (u t) (v t) = 0 := (hA (u t) (v t)).resolve_right ht
    have hprod : ∏ s : Fin k, A (u s) (v s) = 0 := Finset.prod_eq_zero (Finset.mem_univ t) h0
    exact zero_ne_one (hprod.symm.trans h)
  · intro h
    exact Finset.prod_eq_one fun t _ ↦ h t

/-- Equivalence `(Fin (k + l) → α) ≃ (Fin k → α) × (Fin l → α)`. -/
def finAddFunEquiv (α : Type*) (k l : ℕ) :
    (Fin (k + l) → α) ≃ (Fin k → α) × (Fin l → α) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

/-- Reindexing `kroneckerPow A (k + l)` along `finAddFunEquiv` yields
`kroneckerPow A k ⊗ₖ kroneckerPow A l`. -/
theorem kroneckerPow_add_reindex [CommMonoid R] (A : Matrix m n R) (k l : ℕ) :
    Matrix.reindex (finAddFunEquiv m k l) (finAddFunEquiv n k l) (kroneckerPow A (k + l)) =
      kroneckerPow A k ⊗ₖ kroneckerPow A l := by
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerPow_apply,
    Matrix.kroneckerMap_apply]
  let f : Fin (k + l) → R :=
    fun t ↦ A ((finAddFunEquiv m k l).symm (u₁, u₂) t) ((finAddFunEquiv n k l).symm (v₁, v₂) t)
  change ∏ t : Fin (k + l), f t = (∏ t : Fin k, A (u₁ t) (v₁ t)) * ∏ t : Fin l, A (u₂ t) (v₂ t)
  rw [← Fintype.prod_equiv finSumFinEquiv (f ∘ finSumFinEquiv) f (fun _ ↦ rfl),
    Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp [f, finAddFunEquiv]
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp [f, finAddFunEquiv]

/-- Reindexing `kroneckerPow A 1` along `Equiv.funUnique (Fin 1)` yields `A`. -/
theorem kroneckerPow_one_reindex [CommMonoid R] (A : Matrix m n R) :
    Matrix.reindex (Equiv.funUnique (Fin 1) m) (Equiv.funUnique (Fin 1) n) (kroneckerPow A 1) =
      A := by
  ext i j
  simp [Matrix.reindex_apply, kroneckerPow_apply]

/-- Equivalence `(Fin 2 → α) ≃ α × α`. -/
def finTwoFunEquiv (α : Type*) : (Fin 2 → α) ≃ α × α :=
  (finAddFunEquiv α 1 1).trans
    (Equiv.prodCongr (Equiv.funUnique (Fin 1) α) (Equiv.funUnique (Fin 1) α))

/-- Reindexing `kroneckerPow A 2` along `finTwoFunEquiv` yields `A ⊗ₖ A`. -/
theorem kroneckerPow_two_reindex [CommMonoid R] (A : Matrix m n R) :
    Matrix.reindex (finTwoFunEquiv m) (finTwoFunEquiv n) (kroneckerPow A 2) = A ⊗ₖ A := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have h0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
  have h1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by decide
  simp [finTwoFunEquiv, finAddFunEquiv, Matrix.reindex_apply, kroneckerPow_apply,
    Fin.prod_univ_two, h0, h1]

end KroneckerPow

/-! ### 3. Isolation Number, Binary/Boolean Ranks, and Fractional Biclique Numbers -/

section Parameters

variable {m n m' n' R K : Type*}

/-- An isolation set (fooling set) of `1`-entries of `A : Matrix m n R`: every pair in `S` is a
`1`-entry, and for any two distinct pairs `p₁, p₂ ∈ S`, at least one of the off-diagonal entries
`A p₁.1 p₂.2` or `A p₂.1 p₁.2` is `0` (`main.tex:368`). -/
def IsIsolationSet [Zero R] [One R] (A : Matrix m n R) (S : Finset (m × n)) : Prop :=
  (∀ p ∈ S, A p.1 p.2 = 1) ∧
    ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → A p₁.1 p₂.2 = 0 ∨ A p₂.1 p₁.2 = 0

/-- Semantic characterization of `IsIsolationSet`. -/
theorem isIsolationSet_iff [Zero R] [One R] {A : Matrix m n R} {S : Finset (m × n)} :
    IsIsolationSet A S ↔
      (∀ p ∈ S, A p.1 p.2 = 1) ∧
        ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → A p₁.1 p₂.2 = 0 ∨ A p₂.1 p₁.2 = 0 := Iff.rfl

/-- Every pair in an isolation set is a `1`-entry. -/
theorem IsIsolationSet.apply_eq_one [Zero R] [One R] {A : Matrix m n R} {S : Finset (m × n)}
    (hS : IsIsolationSet A S) {p : m × n} (hp : p ∈ S) : A p.1 p.2 = 1 := hS.1 p hp

/-- Distinct pairs in an isolation set have at least one `0` off-diagonal entry. -/
theorem IsIsolationSet.off_diag_zero [Zero R] [One R] {A : Matrix m n R} {S : Finset (m × n)}
    (hS : IsIsolationSet A S) {p₁ p₂ : m × n} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hne : p₁ ≠ p₂) :
    A p₁.1 p₂.2 = 0 ∨ A p₂.1 p₁.2 = 0 := hS.2 p₁ hp₁ p₂ hp₂ hne

/-- The isolation number (maximum fooling-set size) `i(A)` of a finite matrix `A`
(`main.tex:368, 607`). -/
noncomputable def isolationNum [Zero R] [One R] (A : Matrix m n R) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (m × n), IsIsolationSet A S ∧ S.card = k}

theorem bddAbove_isolationNum_set [Finite m] [Finite n] [Zero R] [One R] (A : Matrix m n R) :
    BddAbove {k : ℕ | ∃ S : Finset (m × n), IsIsolationSet A S ∧ S.card = k} := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  refine ⟨Fintype.card (m × n), ?_⟩
  rintro k ⟨S, _, rfl⟩
  exact Finset.card_le_univ S

theorem nonempty_isolationNum_set [Zero R] [One R] (A : Matrix m n R) :
    ({k : ℕ | ∃ S : Finset (m × n), IsIsolationSet A S ∧ S.card = k}).Nonempty :=
  ⟨0, ∅, ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h),
    fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩, rfl⟩

theorem IsIsolationSet.card_le_isolationNum [Finite m] [Finite n] [Zero R] [One R]
    {A : Matrix m n R} {S : Finset (m × n)} (hS : IsIsolationSet A S) :
    S.card ≤ isolationNum A :=
  le_csSup (bddAbove_isolationNum_set A) ⟨S, hS, rfl⟩

theorem exists_isIsolationSet_eq_isolationNum [Finite m] [Finite n] [Zero R] [One R]
    (A : Matrix m n R) :
    ∃ S : Finset (m × n), IsIsolationSet A S ∧ S.card = isolationNum A :=
  Nat.sSup_mem (nonempty_isolationNum_set A) (bddAbove_isolationNum_set A)

/-- Bridge between `IsIsolationSet` and `CslibFrontier`'s
`Cslib.Communication.IsFoolingSet`. -/
theorem isIsolationSet_iff_cslib_isFoolingSet [Zero R] [One R] [NeZero (1 : R)]
    [DecidableEq R] {A : Matrix m n R} (hA : IsZeroOne A) (S : Finset (m × n)) :
    IsIsolationSet A S ↔
      Cslib.Communication.IsFoolingSet (fun i j ↦ decide (A i j = 1)) true S := by
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨fun p hp ↦ by simp [h1 p hp], fun p₁ hp₁ p₂ hp₂ h12 h21 ↦ ?_⟩
    by_contra hne
    rcases h2 p₁ hp₁ p₂ hp₂ hne with h0 | h0
    · simp [h0, zero_ne_one] at h12
    · simp [h0, zero_ne_one] at h21
  · intro ⟨h1, h2⟩
    refine ⟨fun p hp ↦ by simpa using h1 p hp, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_⟩
    by_cases h12 : A p₁.1 p₂.2 = 1
    · right
      have h21 : A p₂.1 p₁.2 ≠ 1 := fun h21 ↦
        hne (h2 p₁ hp₁ p₂ hp₂ (by simp [h12]) (by simp [h21]))
      exact (hA p₂.1 p₁.2).resolve_right h21
    · left
      exact (hA p₁.1 p₂.2).resolve_right h12

/-- A `d`-rectangle partition of the `1`-entries of `A : Matrix m n R`: pairwise-disjoint
all-ones rectangles covering every `1`-entry of `A`. -/
def IsOnesRectPartition [One R] (A : Matrix m n R) (d : ℕ)
    (U : Fin d → Set m) (V : Fin d → Set n) : Prop :=
  (∀ l i j, i ∈ U l → j ∈ V l → A i j = 1) ∧
    (∀ l₁ l₂ i j, i ∈ U l₁ → j ∈ V l₁ → i ∈ U l₂ → j ∈ V l₂ → l₁ = l₂) ∧
    (∀ i j, A i j = 1 → ∃ l, i ∈ U l ∧ j ∈ V l)

/-- Semantic characterization of `IsOnesRectPartition`. -/
theorem isOnesRectPartition_iff [One R] {A : Matrix m n R} {d : ℕ}
    {U : Fin d → Set m} {V : Fin d → Set n} :
    IsOnesRectPartition A d U V ↔
      (∀ l i j, i ∈ U l → j ∈ V l → A i j = 1) ∧
        (∀ l₁ l₂ i j, i ∈ U l₁ → j ∈ V l₁ → i ∈ U l₂ → j ∈ V l₂ → l₁ = l₂) ∧
        (∀ i j, A i j = 1 → ∃ l, i ∈ U l ∧ j ∈ V l) := Iff.rfl

/-- Every pair inside a rectangle of a partition is a `1`-entry. -/
theorem IsOnesRectPartition.apply_eq_one [One R] {A : Matrix m n R} {d : ℕ}
    {U : Fin d → Set m} {V : Fin d → Set n} (hP : IsOnesRectPartition A d U V)
    {l : Fin d} {i : m} {j : n} (hi : i ∈ U l) (hj : j ∈ V l) : A i j = 1 :=
  hP.1 l i j hi hj

/-- Rectangles in a partition are pairwise disjoint on `m × n`. -/
theorem IsOnesRectPartition.unique_index [One R] {A : Matrix m n R} {d : ℕ}
    {U : Fin d → Set m} {V : Fin d → Set n} (hP : IsOnesRectPartition A d U V)
    {l₁ l₂ : Fin d} {i : m} {j : n}
    (hi₁ : i ∈ U l₁) (hj₁ : j ∈ V l₁) (hi₂ : i ∈ U l₂) (hj₂ : j ∈ V l₂) : l₁ = l₂ :=
  hP.2.1 l₁ l₂ i j hi₁ hj₁ hi₂ hj₂

/-- Every `1`-entry is covered by some rectangle of a partition. -/
theorem IsOnesRectPartition.exists_cover [One R] {A : Matrix m n R} {d : ℕ}
    {U : Fin d → Set m} {V : Fin d → Set n} (hP : IsOnesRectPartition A d U V)
    {i : m} {j : n} (hij : A i j = 1) : ∃ l, i ∈ U l ∧ j ∈ V l :=
  hP.2.2 i j hij

/-- A `d`-rectangle cover of the `1`-entries of `A : Matrix m n R` (rectangles may overlap). -/
def IsOnesRectCover [One R] (A : Matrix m n R) (d : ℕ)
    (U : Fin d → Set m) (V : Fin d → Set n) : Prop :=
  (∀ l i j, i ∈ U l → j ∈ V l → A i j = 1) ∧
    (∀ i j, A i j = 1 → ∃ l, i ∈ U l ∧ j ∈ V l)

/-- Semantic characterization of `IsOnesRectCover`. -/
theorem isOnesRectCover_iff [One R] {A : Matrix m n R} {d : ℕ}
    {U : Fin d → Set m} {V : Fin d → Set n} :
    IsOnesRectCover A d U V ↔
      (∀ l i j, i ∈ U l → j ∈ V l → A i j = 1) ∧
        (∀ i j, A i j = 1 → ∃ l, i ∈ U l ∧ j ∈ V l) := Iff.rfl

/-- Every pair inside a rectangle of a cover is a `1`-entry. -/
theorem IsOnesRectCover.apply_eq_one [One R] {A : Matrix m n R} {d : ℕ}
    {U : Fin d → Set m} {V : Fin d → Set n} (hC : IsOnesRectCover A d U V)
    {l : Fin d} {i : m} {j : n} (hi : i ∈ U l) (hj : j ∈ V l) : A i j = 1 :=
  hC.1 l i j hi hj

/-- Every `1`-entry is covered by some rectangle of a cover. -/
theorem IsOnesRectCover.exists_cover [One R] {A : Matrix m n R} {d : ℕ}
    {U : Fin d → Set m} {V : Fin d → Set n} (hC : IsOnesRectCover A d U V)
    {i : m} {j : n} (hij : A i j = 1) : ∃ l, i ∈ U l ∧ j ∈ V l :=
  hC.2 i j hij

private lemma exists_isOnesRectPartition_aux [Finite m] [Finite n] [One R] (A : Matrix m n R) :
    ∃ d : ℕ, ∃ (U : Fin d → Set m) (V : Fin d → Set n), IsOnesRectPartition A d U V := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  let S : Finset (m × n) := Finset.univ.filter fun p ↦ A p.1 p.2 = 1
  let e : Fin S.card ≃ S := S.equivFin.symm
  exact ⟨S.card, fun l ↦ {(e l).1.1}, fun l ↦ {(e l).1.2},
    fun l _ _ h₁ h₂ ↦ h₁ ▸ h₂ ▸ (Finset.mem_filter.mp (e l).2).2,
    fun _ _ _ _ h₁ h₂ hi₂ hj₂ ↦ e.injective (Subtype.ext (Prod.ext (h₁ ▸ hi₂) (h₂ ▸ hj₂))),
    fun i j hij ↦ ⟨e.symm ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩,
      by simp, by simp⟩⟩

/-- The **biclique partition number** `bp(A)` (equivalently the binary rank `rank_{01}(A)`):
the least `d : ℕ` admitting a `d`-rectangle partition of the `1`-entries of `A`
(`main.tex:175, 183-186`). -/
noncomputable def bicliquePartitionNum [Finite m] [Finite n] [One R]
    (A : Matrix m n R) : ℕ :=
  @Nat.find (fun d ↦ ∃ (U : Fin d → Set m) (V : Fin d → Set n), IsOnesRectPartition A d U V)
    (Classical.decPred _) (exists_isOnesRectPartition_aux A)

theorem exists_isOnesRectPartition_bicliquePartitionNum [Finite m] [Finite n] [One R]
    (A : Matrix m n R) :
    ∃ (U : Fin (bicliquePartitionNum A) → Set m) (V : Fin (bicliquePartitionNum A) → Set n),
      IsOnesRectPartition A (bicliquePartitionNum A) U V :=
  @Nat.find_spec _ (Classical.decPred _) (exists_isOnesRectPartition_aux A)

theorem IsOnesRectPartition.bicliquePartitionNum_le [Finite m] [Finite n] [One R]
    {A : Matrix m n R} {d : ℕ} {U : Fin d → Set m} {V : Fin d → Set n}
    (hP : IsOnesRectPartition A d U V) : bicliquePartitionNum A ≤ d :=
  @Nat.find_min' _ (Classical.decPred _) (exists_isOnesRectPartition_aux A) d ⟨U, V, hP⟩

theorem bicliquePartitionNum_le_iff [Finite m] [Finite n] [One R] (A : Matrix m n R) (d : ℕ) :
    bicliquePartitionNum A ≤ d ↔
      ∃ (U : Fin d → Set m) (V : Fin d → Set n), IsOnesRectPartition A d U V := by
  constructor
  · intro hd
    obtain ⟨U, V, hP⟩ := exists_isOnesRectPartition_bicliquePartitionNum A
    refine ⟨fun l ↦ if h : l.1 < bicliquePartitionNum A then U ⟨l.1, h⟩ else ∅,
      fun l ↦ if h : l.1 < bicliquePartitionNum A then V ⟨l.1, h⟩ else ∅, ?_, ?_, ?_⟩
    · intro l i j hi hj
      dsimp only at hi hj
      split_ifs at hi hj with h
      · exact hP.1 ⟨l.1, h⟩ i j hi hj
      · exact False.elim hi
    · intro l₁ l₂ i j hi₁ hj₁ hi₂ hj₂
      dsimp only at hi₁ hj₁ hi₂ hj₂
      split_ifs at hi₁ hj₁ with h₁
      · split_ifs at hi₂ hj₂ with h₂
        · have heq := hP.2.1 ⟨l₁.1, h₁⟩ ⟨l₂.1, h₂⟩ i j hi₁ hj₁ hi₂ hj₂
          exact Fin.ext (Fin.mk.inj heq)
        · exact False.elim hi₂
      · exact False.elim hi₁
    · intro i j hij
      obtain ⟨l, hi, hj⟩ := hP.2.2 i j hij
      refine ⟨⟨l.1, lt_of_lt_of_le l.isLt hd⟩, ?_, ?_⟩ <;> simp [l.isLt, hi, hj]
  · rintro ⟨U, V, hP⟩
    exact hP.bicliquePartitionNum_le

private lemma exists_isOnesRectCover_aux [Finite m] [Finite n] [One R] (A : Matrix m n R) :
    ∃ d : ℕ, ∃ (U : Fin d → Set m) (V : Fin d → Set n), IsOnesRectCover A d U V := by
  obtain ⟨U, V, hP⟩ := exists_isOnesRectPartition_bicliquePartitionNum A
  exact ⟨bicliquePartitionNum A, U, V, hP.1, hP.2.2⟩

/-- The **biclique cover number** `bc(A)` (equivalently the Boolean rank `rank_{01↕}(A)`):
the least `d : ℕ` admitting a `d`-rectangle cover of the `1`-entries of `A`
(`main.tex:179, 183, 188-190`). -/
noncomputable def bicliqueCoverNum [Finite m] [Finite n] [One R] (A : Matrix m n R) : ℕ :=
  @Nat.find (fun d ↦ ∃ (U : Fin d → Set m) (V : Fin d → Set n), IsOnesRectCover A d U V)
    (Classical.decPred _) (exists_isOnesRectCover_aux A)

theorem exists_isOnesRectCover_bicliqueCoverNum [Finite m] [Finite n] [One R]
    (A : Matrix m n R) :
    ∃ (U : Fin (bicliqueCoverNum A) → Set m) (V : Fin (bicliqueCoverNum A) → Set n),
      IsOnesRectCover A (bicliqueCoverNum A) U V :=
  @Nat.find_spec _ (Classical.decPred _) (exists_isOnesRectCover_aux A)

theorem IsOnesRectCover.bicliqueCoverNum_le [Finite m] [Finite n] [One R]
    {A : Matrix m n R} {d : ℕ} {U : Fin d → Set m} {V : Fin d → Set n}
    (hC : IsOnesRectCover A d U V) : bicliqueCoverNum A ≤ d :=
  @Nat.find_min' _ (Classical.decPred _) (exists_isOnesRectCover_aux A) d ⟨U, V, hC⟩

theorem bicliqueCoverNum_le_iff [Finite m] [Finite n] [One R] (A : Matrix m n R) (d : ℕ) :
    bicliqueCoverNum A ≤ d ↔
      ∃ (U : Fin d → Set m) (V : Fin d → Set n), IsOnesRectCover A d U V := by
  constructor
  · intro hd
    obtain ⟨U, V, hC⟩ := exists_isOnesRectCover_bicliqueCoverNum A
    refine ⟨fun l ↦ if h : l.1 < bicliqueCoverNum A then U ⟨l.1, h⟩ else ∅,
      fun l ↦ if h : l.1 < bicliqueCoverNum A then V ⟨l.1, h⟩ else ∅, ?_, ?_⟩
    · intro l i j hi hj
      dsimp only at hi hj
      split_ifs at hi hj with h
      · exact hC.1 ⟨l.1, h⟩ i j hi hj
      · exact False.elim hi
    · intro i j hij
      obtain ⟨l, hi, hj⟩ := hC.2 i j hij
      refine ⟨⟨l.1, lt_of_lt_of_le l.isLt hd⟩, ?_, ?_⟩ <;> simp [l.isLt, hi, hj]
  · rintro ⟨U, V, hC⟩
    exact hC.bicliqueCoverNum_le

/-- Bridge between `bicliqueCoverNum` and `CslibFrontier`'s
`Cslib.Communication.Nondeterministic.coverNumberFun`. -/
theorem bicliqueCoverNum_eq_cslib_coverNumberFun [Finite m] [Finite n] [One R] [DecidableEq R]
    (A : Matrix m n R) :
    (bicliqueCoverNum A : ℕ∞) =
      Cslib.Communication.Nondeterministic.coverNumberFun true
        (fun i j ↦ decide (A i j = 1)) Set.univ Set.univ := by
  apply le_antisymm
  · rw [Cslib.Communication.Nondeterministic.le_coverNumberFun_iff]
    intro r C hC
    rw [Nat.cast_le, bicliqueCoverNum_le_iff]
    refine ⟨fun l ↦ (C l).1, fun l ↦ (C l).2, ?_, ?_⟩
    · intro l i j hi hj
      simpa using hC.1 l i trivial hi j trivial hj
    · intro i j hij
      have hne : decide (A i j = 1) ≠ false := by simp [hij]
      exact hC.2 i trivial j trivial hne
  · rw [Cslib.Communication.Nondeterministic.coverNumberFun_le_iff]
    obtain ⟨U, V, hC⟩ := exists_isOnesRectCover_bicliqueCoverNum A
    refine ⟨fun l ↦ (U l, V l), ?_, ?_⟩
    · intro l i _ hi j _ hj
      simp [hC.1 l i j hi hj]
    · intro i _ j _ hne
      have hij : A i j = 1 := by
        by_contra h
        simp [h] at hne
      exact hC.2 i j hij

/-- Bridge between `bicliquePartitionNum` and `CslibFrontier`'s
`Cslib.Communication.Nondeterministic.partitionCoverNumberFun`. -/
theorem bicliquePartitionNum_eq_cslib_partitionCoverNumberFun
    [Finite m] [Finite n] [One R] [DecidableEq R] (A : Matrix m n R) :
    (bicliquePartitionNum A : ℕ∞) =
      Cslib.Communication.Nondeterministic.partitionCoverNumberFun true
        (fun i j ↦ decide (A i j = 1)) Set.univ Set.univ := by
  apply le_antisymm
  · change (bicliquePartitionNum A : ℕ∞) ≤
      Cslib.Communication.Nondeterministic.partitionCoverNumber true
        (fun i j b ↦ decide (A i j = 1) = b) Set.univ Set.univ
    rw [Cslib.Communication.Nondeterministic.le_partitionCoverNumber_iff]
    intro r C hC
    rw [Nat.cast_le, bicliquePartitionNum_le_iff]
    refine ⟨fun l ↦ (C l).1, fun l ↦ (C l).2, ?_, ?_, ?_⟩
    · intro l i j hi hj
      simpa using hC.1 l i trivial hi j trivial hj
    · intro l₁ l₂ i j hi₁ hj₁ hi₂ hj₂
      have hij : A i j = 1 := by simpa using hC.1 l₁ i trivial hi₁ j trivial hj₁
      obtain ⟨l₀, _, huniq⟩ := hC.2 i trivial j trivial (by simp [hij])
      exact (huniq l₁ ⟨hi₁, hj₁⟩).trans (huniq l₂ ⟨hi₂, hj₂⟩).symm
    · intro i j hij
      obtain ⟨l, hl, _⟩ := hC.2 i trivial j trivial (by simp [hij])
      exact ⟨l, hl⟩
  · change Cslib.Communication.Nondeterministic.partitionCoverNumber true
      (fun i j b ↦ decide (A i j = 1) = b) Set.univ Set.univ ≤ (bicliquePartitionNum A : ℕ∞)
    rw [Cslib.Communication.Nondeterministic.partitionCoverNumber_le_iff]
    obtain ⟨U, V, hP⟩ := exists_isOnesRectPartition_bicliquePartitionNum A
    refine ⟨fun l ↦ (U l, V l), ?_, ?_⟩
    · intro l i _ hi j _ hj
      simp [hP.1 l i j hi hj]
    · intro i _ j _ hne
      have hij : A i j = 1 := by
        by_contra h
        simp [h] at hne
      obtain ⟨l, hi, hj⟩ := hP.2.2 i j hij
      exact ⟨l, ⟨hi, hj⟩, fun l' ⟨hi', hj'⟩ ↦ hP.2.1 l' l i j hi' hj' hi hj⟩

/-- Binary factorization characterization of `bicliquePartitionNum` (`main.tex:175`):
over a strict ordered semiring `R`, a `{0, 1}`-matrix `A` satisfies `bp(A) ≤ d` iff
`A = U * V` for `{0, 1}`-matrices `U : Matrix m (Fin d) R` and `V : Matrix (Fin d) n R`. -/
theorem bicliquePartitionNum_le_iff_exists_mul [Finite m] [Finite n]
    [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {A : Matrix m n R} (hA : IsZeroOne A) (d : ℕ) :
    bicliquePartitionNum A ≤ d ↔
      ∃ (U : Matrix m (Fin d) R) (V : Matrix (Fin d) n R),
        IsZeroOne U ∧ IsZeroOne V ∧ U * V = A := by
  classical
  rw [bicliquePartitionNum_le_iff]
  constructor
  · rintro ⟨X, Y, hP⟩
    refine ⟨Matrix.of fun i l ↦ if i ∈ X l then 1 else 0,
      Matrix.of fun l j ↦ if j ∈ Y l then 1 else 0,
      fun i l ↦ by simp only [Matrix.of_apply]; split_ifs <;> simp,
      fun l j ↦ by simp only [Matrix.of_apply]; split_ifs <;> simp, ?_⟩
    ext i j
    rw [Matrix.mul_apply]
    by_cases h1 : A i j = 1
    · obtain ⟨l₀, hi₀, hj₀⟩ := hP.2.2 i j h1
      rw [h1, Finset.sum_eq_single l₀]
      · simp [hi₀, hj₀]
      · intro l _ hne
        by_cases hi : i ∈ X l
        · have hj : j ∉ Y l := fun hj ↦ hne (hP.2.1 l l₀ i j hi hj hi₀ hj₀)
          simp [hi, hj]
        · simp [hi]
      · intro h; exact absurd (Finset.mem_univ l₀) h
    · rw [(hA i j).resolve_right h1]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hi : i ∈ X l
      · have hj : j ∉ Y l := fun hj ↦ h1 (hP.1 l i j hi hj)
        simp [hi, hj]
      · simp [hi]
  · rintro ⟨U, V, hU, hV, rfl⟩
    have hUV_nonneg : ∀ l i j, 0 ≤ U i l * V l j :=
      fun l i j ↦ mul_nonneg (hU.nonneg i l) (hV.nonneg l j)
    refine ⟨fun l ↦ {i | U i l = 1}, fun l ↦ {j | V l j = 1}, ?_, ?_, ?_⟩
    · intro l i j hi hj
      have h1 : (1 : R) ≤ (U * V) i j := by
        rw [Matrix.mul_apply, show (1 : R) = U i l * V l j by rw [hi, hj, mul_one]]
        exact Finset.single_le_sum (fun r _ ↦ hUV_nonneg r i j) (Finset.mem_univ l)
      exact (hA i j).resolve_left (zero_lt_one.trans_le h1).ne'
    · intro l₁ l₂ i j hi₁ hj₁ hi₂ hj₂
      by_contra hne
      have htwo : (1 : R) + 1 ≤ (U * V) i j := by
        rw [Matrix.mul_apply, show (1 : R) + 1 =
          ∑ r ∈ ({l₁, l₂} : Finset (Fin d)), U i r * V r j by
            rw [Finset.sum_pair hne, hi₁, hj₁, hi₂, hj₂, mul_one]]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun r _ _ ↦ hUV_nonneg r i j
      exact not_lt_of_ge (htwo.trans (hA.le_one i j)) (lt_add_of_pos_right 1 zero_lt_one)
    · intro i j hij
      by_contra hnot
      push Not at hnot
      rw [Matrix.mul_apply] at hij
      have h0 : ∑ l : Fin d, U i l * V l j = 0 := Finset.sum_eq_zero fun l _ ↦ by
        rcases hU i l with h10 | h11
        · simp [h10]
        · rcases hV l j with h20 | h21
          · simp [h20]
          · exact absurd h21 (hnot l h11)
      exact one_ne_zero (hij.symm.trans h0)

/-- The nonnegative rank (`CslibFrontier`'s `Matrix.nonnegRank`) is at most the binary rank
(`main.tex:169-176`). -/
theorem nonnegRank_le_bicliquePartitionNum [Finite m] [Finite n]
    [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {A : Matrix m n R} (hA : IsZeroOne A) :
    A.nonnegRank ≤ (bicliquePartitionNum A : ℕ∞) := by
  obtain ⟨U, V, hU, hV, hUV⟩ :=
    (bicliquePartitionNum_le_iff_exists_mul hA (bicliquePartitionNum A)).mp le_rfl
  rw [Matrix.nonnegRank_le_iff]
  exact ⟨U, V, hU.nonneg, hV.nonneg, hUV⟩

/-- Every biclique partition is a biclique cover: `bc(A) ≤ bp(A)` (`main.tex:368`). -/
theorem bicliqueCoverNum_le_bicliquePartitionNum [Finite m] [Finite n] [One R]
    (A : Matrix m n R) : bicliqueCoverNum A ≤ bicliquePartitionNum A := by
  obtain ⟨U, V, hP⟩ := exists_isOnesRectPartition_bicliquePartitionNum A
  exact IsOnesRectCover.bicliqueCoverNum_le ⟨hP.1, hP.2.2⟩

/-- Total weight `∑_B w(B)` of a finitely supported biclique weight assignment `w`. -/
def totalWeight [One R] [AddCommMonoid K] {A : Matrix m n R}
    (w : Biclique A →₀ K) : K :=
  w.sum fun _ c ↦ c

/-- Total weight received by a pair `(i, j)` under a biclique weight assignment `w`. -/
noncomputable def edgeWeight [One R] [Semiring K] {A : Matrix m n R}
    (w : Biclique A →₀ K) (i : m) (j : n) : K :=
  w.sum fun B c ↦ c * B.toMatrix (K := K) i j

theorem totalWeight_eq_sum [One R] [AddCommMonoid K] {A : Matrix m n R}
    (w : Biclique A →₀ K) :
    totalWeight w = ∑ B ∈ w.support, w B := by rfl

theorem edgeWeight_eq_sum [One R] [Semiring K] {A : Matrix m n R}
    (w : Biclique A →₀ K) (i : m) (j : n) :
    edgeWeight w i j = ∑ B ∈ w.support, w B * B.toMatrix (K := K) i j := by rfl

theorem edgeWeight_eq_sum_filter [One R] [Semiring K] {A : Matrix m n R}
    (w : Biclique A →₀ K) (i : m) (j : n) [DecidablePred fun B : Biclique A ↦ B.Contains i j] :
    edgeWeight w i j = ∑ B ∈ w.support.filter (fun B ↦ B.Contains i j), w B := by
  rw [edgeWeight_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  by_cases h : B.Contains i j
  · simp [h, Biclique.toMatrix_apply_of_contains h]
  · simp [h, Biclique.toMatrix_apply_of_not_contains h]

@[simp]
theorem totalWeight_zero [One R] [AddCommMonoid K] {A : Matrix m n R} :
    totalWeight (0 : Biclique A →₀ K) = 0 := by
  simp [totalWeight]

@[simp]
theorem edgeWeight_zero [One R] [Semiring K] {A : Matrix m n R} (i : m) (j : n) :
    edgeWeight (0 : Biclique A →₀ K) i j = 0 := by
  simp [edgeWeight]

theorem totalWeight_nonneg [One R] [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
    {A : Matrix m n R} {w : Biclique A →₀ K} (hw : ∀ B, 0 ≤ w B) :
    0 ≤ totalWeight w :=
  Finset.sum_nonneg fun B _ ↦ hw B

theorem totalWeight_smul [One R] [Semiring K] {A : Matrix m n R}
    (c : K) (w : Biclique A →₀ K) :
    totalWeight (c • w) = c * totalWeight w := by
  rw [totalWeight_eq_sum, totalWeight_eq_sum, Finset.mul_sum]
  refine (Finset.sum_subset Finsupp.support_smul fun B _ hB ↦ ?_).trans
    (Finset.sum_congr rfl fun _ _ ↦ rfl)
  simpa using hB

theorem edgeWeight_smul [One R] [Semiring K] {A : Matrix m n R}
    (c : K) (w : Biclique A →₀ K) (i : m) (j : n) :
    edgeWeight (c • w) i j = c * edgeWeight w i j := by
  rw [edgeWeight_eq_sum, edgeWeight_eq_sum, Finset.mul_sum]
  refine (Finset.sum_subset Finsupp.support_smul fun B _ hB ↦ ?_).trans
    (Finset.sum_congr rfl fun B _ ↦ ?_)
  · have h0 : (c • w) B = 0 := by simpa using hB
    rw [h0, zero_mul]
  · simp [mul_assoc]

theorem totalWeight_single [One R] [AddCommMonoid K] {A : Matrix m n R}
    (B : Biclique A) (c : K) :
    totalWeight (Finsupp.single B c) = c := by
  simp [totalWeight]

/-- Edge weight of a single-biclique assignment `Finsupp.single B c`. -/
theorem edgeWeight_single [One R] [Semiring K] {A : Matrix m n R}
    (B : Biclique A) (c : K) (i : m) (j : n) :
    edgeWeight (Finsupp.single B c) i j = c * B.toMatrix (K := K) i j := by
  rw [edgeWeight, Finsupp.sum_single_index (zero_mul _)]

theorem totalWeight_add [One R] [AddCommMonoid K] {A : Matrix m n R}
    (w₁ w₂ : Biclique A →₀ K) :
    totalWeight (w₁ + w₂) = totalWeight w₁ + totalWeight w₂ :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

theorem edgeWeight_add [One R] [Semiring K] {A : Matrix m n R}
    (w₁ w₂ : Biclique A →₀ K) (i : m) (j : n) :
    edgeWeight (w₁ + w₂) i j = edgeWeight w₁ i j + edgeWeight w₂ i j :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

theorem totalWeight_finset_sum [One R] [AddCommMonoid K] {A : Matrix m n R} {ι : Type*}
    (s : Finset ι) (f : ι → Biclique A →₀ K) :
    totalWeight (∑ t ∈ s, f t) = ∑ t ∈ s, totalWeight (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, totalWeight_add, ih, Finset.sum_insert ha]

theorem edgeWeight_finset_sum [One R] [Semiring K] {A : Matrix m n R} {ι : Type*}
    (s : Finset ι) (f : ι → Biclique A →₀ K) (i : m) (j : n) :
    edgeWeight (∑ t ∈ s, f t) i j = ∑ t ∈ s, edgeWeight (f t) i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, edgeWeight_add, ih, Finset.sum_insert ha]

theorem totalWeight_mapDomain [One R] [AddCommMonoid K] {A : Matrix m n R} {A' : Matrix m' n' R}
    (f : Biclique A → Biclique A') (w : Biclique A →₀ K) :
    totalWeight (w.mapDomain f) = totalWeight w := by
  classical
  simp only [totalWeight]
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]

theorem edgeWeight_mapDomain [One R] [Semiring K] {A : Matrix m n R} {A' : Matrix m' n' R}
    (f : Biclique A → Biclique A') (w : Biclique A →₀ K) (i' : m') (j' : n') :
    edgeWeight (w.mapDomain f) i' j' = ∑ B ∈ w.support, w B * (f B).toMatrix (K := K) i' j' := by
  classical
  simp only [edgeWeight]
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  rfl

/-- `w` is a **fractional biclique partition** of `A` over `K` (`main.tex`, Eq. (3)):
`w B ≥ 0` for all bicliques `B`, and every `1`-entry of `A` receives total weight `1`. -/
def IsFracBicliquePartition [One R] [Semiring K] [Preorder K]
    (A : Matrix m n R) (w : Biclique A →₀ K) : Prop :=
  (∀ B, 0 ≤ w B) ∧ ∀ i j, A i j = 1 → edgeWeight w i j = 1

/-- Semantic characterization of `IsFracBicliquePartition`. -/
theorem isFracBicliquePartition_iff [One R] [Semiring K] [Preorder K]
    {A : Matrix m n R} {w : Biclique A →₀ K} :
    IsFracBicliquePartition A w ↔
      (∀ B, 0 ≤ w B) ∧ ∀ i j, A i j = 1 → edgeWeight w i j = 1 := Iff.rfl

/-- Nonnegativity of weights in a fractional biclique partition. -/
theorem IsFracBicliquePartition.nonneg [One R] [Semiring K] [Preorder K]
    {A : Matrix m n R} {w : Biclique A →₀ K} (h : IsFracBicliquePartition A w) (B : Biclique A) :
    0 ≤ w B := h.1 B

/-- Every `1`-entry receives exact weight `1` in a fractional biclique partition. -/
theorem IsFracBicliquePartition.edgeWeight_eq_one [One R] [Semiring K] [Preorder K]
    {A : Matrix m n R} {w : Biclique A →₀ K} (h : IsFracBicliquePartition A w)
    {i : m} {j : n} (hij : A i j = 1) : edgeWeight w i j = 1 := h.2 i j hij

/-- `w` is a **fractional biclique cover** of `A` over `K` (`main.tex`, Eq. (4)):
`w B ≥ 0` for all bicliques `B`, and every `1`-entry of `A` receives total weight at least `1`. -/
def IsFracBicliqueCover [One R] [Semiring K] [Preorder K]
    (A : Matrix m n R) (w : Biclique A →₀ K) : Prop :=
  (∀ B, 0 ≤ w B) ∧ ∀ i j, A i j = 1 → 1 ≤ edgeWeight w i j

/-- Semantic characterization of `IsFracBicliqueCover`. -/
theorem isFracBicliqueCover_iff [One R] [Semiring K] [Preorder K]
    {A : Matrix m n R} {w : Biclique A →₀ K} :
    IsFracBicliqueCover A w ↔
      (∀ B, 0 ≤ w B) ∧ ∀ i j, A i j = 1 → 1 ≤ edgeWeight w i j := Iff.rfl

/-- Nonnegativity of weights in a fractional biclique cover. -/
theorem IsFracBicliqueCover.nonneg [One R] [Semiring K] [Preorder K]
    {A : Matrix m n R} {w : Biclique A →₀ K} (h : IsFracBicliqueCover A w) (B : Biclique A) :
    0 ≤ w B := h.1 B

/-- Every `1`-entry receives weight at least `1` in a fractional biclique cover. -/
theorem IsFracBicliqueCover.one_le_edgeWeight [One R] [Semiring K] [Preorder K]
    {A : Matrix m n R} {w : Biclique A →₀ K} (h : IsFracBicliqueCover A w)
    {i : m} {j : n} (hij : A i j = 1) : 1 ≤ edgeWeight w i j := h.2 i j hij

/-- The dual LP objective `\sum_{A_{ij} = 1} y_{ij}` (`main.tex`, Eq. (5)). -/
noncomputable def dualObjective [Finite m] [Finite n] [One R] [AddCommMonoid K]
    (A : Matrix m n R) (y : m → n → K) : K := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  exact ∑ i : m, ∑ j : n, if A i j = 1 then y i j else 0

/-- Evaluates `dualObjective` as an explicit double `Finset` sum. -/
theorem dualObjective_eq_sum [Fintype m] [Fintype n] [One R] [AddCommMonoid K]
    (A : Matrix m n R) (y : m → n → K) [∀ i j, Decidable (A i j = 1)] :
    dualObjective A y = ∑ i : m, ∑ j : n, if A i j = 1 then y i j else 0 := by
  classical
  dsimp only [dualObjective]
  have hm : Fintype.ofFinite m = ‹Fintype m› := Subsingleton.elim _ _
  have hn : Fintype.ofFinite n = ‹Fintype n› := Subsingleton.elim _ _
  rw [hm, hn]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : A i j = 1 <;> simp [h]

/-- Evaluates `dualObjective` as a sum over `MatrixEdge A`. -/
theorem dualObjective_eq_sum_edges [Finite m] [Finite n] [One R] [AddCommMonoid K]
    (A : Matrix m n R) [Fintype (MatrixEdge A)] (y : m → n → K) :
    dualObjective A y = ∑ e : MatrixEdge A, y e.row e.col := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  rw [dualObjective_eq_sum, ← Finset.sum_product']
  symm
  calc ∑ e : MatrixEdge A, y e.row e.col
      = ∑ p : {p : m × n // A p.1 p.2 = 1}, y p.1.1 p.1.2 :=
        Fintype.sum_equiv (MatrixEdge.toSubtypeEquiv A) _ _ (fun _ ↦ rfl)
    _ = ∑ p ∈ (Finset.univ : Finset (m × n)).filter (fun p ↦ A p.1 p.2 = 1), y p.1 p.2 := by
        symm
        exact Finset.sum_subtype (p := fun p : m × n ↦ A p.1 p.2 = 1)
          ((Finset.univ : Finset (m × n)).filter (fun p ↦ A p.1 p.2 = 1))
          (fun _ ↦ by simp) (fun p : m × n ↦ y p.1 p.2)
    _ = ∑ p : m × n, if A p.1 p.2 = 1 then y p.1 p.2 else 0 := by
        rw [Finset.sum_filter]
    _ = ∑ x ∈ (Finset.univ : Finset m) ×ˢ (Finset.univ : Finset n),
          if A x.1 x.2 = 1 then y x.1 x.2 else 0 := by
        rw [Finset.univ_product_univ]

/-- Scaling a dual vector divides `dualObjective` by the same scalar. -/
theorem dualObjective_div [Finite m] [Finite n] [One R] (A : Matrix m n R)
    (y : m → n → ℝ) (α : ℝ) :
    dualObjective A (fun i j ↦ y i j / α) = dualObjective A y / α := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  rw [dualObjective_eq_sum, dualObjective_eq_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [div_eq_mul_inv]

/-- Casting a `ℚ`-valued dual objective to `ℝ`. -/
theorem dualObjective_ratCast [Finite m] [Finite n] [One R] (A : Matrix m n R)
    (y : m → n → ℚ) :
    ((dualObjective A y : ℚ) : ℝ) = dualObjective A (fun i j ↦ (y i j : ℝ)) := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  rw [dualObjective_eq_sum, dualObjective_eq_sum]
  simp only [Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Every fractional biclique partition is a fractional biclique cover. -/
theorem IsFracBicliquePartition.isFracBicliqueCover [One R] [Semiring K] [Preorder K]
    {A : Matrix m n R} {w : Biclique A →₀ K} (h : IsFracBicliquePartition A w) :
    IsFracBicliqueCover A w :=
  ⟨h.1, fun i j hij ↦ (h.2 i j hij).ge⟩

/-- The trivial single-edge fractional biclique partition of any finite matrix `A`
(`main.tex:713`). -/
theorem exists_isFracBicliquePartition [Finite m] [Finite n] [One R]
    [Semiring K] [PartialOrder K] [IsOrderedRing K] (A : Matrix m n R) :
    ∃ w : Biclique A →₀ K, IsFracBicliquePartition A w := by
  classical
  let _ := Fintype.ofFinite (MatrixEdge A)
  let w : Biclique A →₀ K :=
    ∑ e : MatrixEdge A, Finsupp.single (Biclique.singleton e.row e.col e.eq_one) (1 : K)
  refine ⟨w, ?_, ?_⟩
  · intro B
    dsimp only [w]
    induction (Finset.univ : Finset (MatrixEdge A)) using Finset.induction_on with
    | empty => simp
    | insert e s he ih =>
      rw [Finset.sum_insert he, Finsupp.add_apply]
      refine add_nonneg ?_ ih
      rw [Finsupp.single_apply]
      split_ifs <;> simp
  · intro i j hij
    let e₀ : MatrixEdge A := ⟨i, j, hij⟩
    rw [edgeWeight_finset_sum]
    rw [Finset.sum_eq_single e₀]
    · simp [edgeWeight, Biclique.toMatrix_apply_of_contains, Biclique.contains_singleton_iff, e₀]
    · intro e _ hne
      have hnot : ¬ (Biclique.singleton e.row e.col e.eq_one).Contains i j := by
        rw [Biclique.contains_singleton_iff]
        rintro ⟨rfl, rfl⟩
        exact hne rfl
      simp [edgeWeight, Biclique.toMatrix_apply_of_not_contains hnot]
    · intro h; exact absurd (Finset.mem_univ e₀) h

/-- The **fractional biclique partition number** `bp_f(A)` (equivalently fractional binary rank
`rank_{f01}(A)`, `main.tex` Eq. (3) and L202–204). -/
noncomputable def fracBicliquePartitionNum [One R] (A : Matrix m n R) : ℝ :=
  sInf {v : ℝ | ∃ w : Biclique A →₀ ℝ, IsFracBicliquePartition A w ∧ totalWeight w = v}

/-- The **fractional biclique cover number** `bc_f(A)` (equivalently fractional Boolean rank
`rank_{f01↕}(A)`, `main.tex` Eq. (4) and L207–209). -/
noncomputable def fracBicliqueCoverNum [One R] (A : Matrix m n R) : ℝ :=
  sInf {v : ℝ | ∃ w : Biclique A →₀ ℝ, IsFracBicliqueCover A w ∧ totalWeight w = v}

theorem bddBelow_fracBicliquePartition_set [One R] (A : Matrix m n R) :
    BddBelow {v : ℝ | ∃ w : Biclique A →₀ ℝ, IsFracBicliquePartition A w ∧ totalWeight w = v} := by
  refine ⟨0, ?_⟩
  rintro v ⟨w, hw, rfl⟩
  exact totalWeight_nonneg hw.1

theorem bddBelow_fracBicliqueCover_set [One R] (A : Matrix m n R) :
    BddBelow {v : ℝ | ∃ w : Biclique A →₀ ℝ, IsFracBicliqueCover A w ∧ totalWeight w = v} := by
  refine ⟨0, ?_⟩
  rintro v ⟨w, hw, rfl⟩
  exact totalWeight_nonneg hw.1

theorem nonempty_fracBicliquePartition_set [Finite m] [Finite n] [One R] (A : Matrix m n R) :
    ({v : ℝ | ∃ w : Biclique A →₀ ℝ, IsFracBicliquePartition A w ∧ totalWeight w = v}).Nonempty :=
  let ⟨w, hw⟩ := exists_isFracBicliquePartition (K := ℝ) A
  ⟨totalWeight w, w, hw, rfl⟩

theorem nonempty_fracBicliqueCover_set [Finite m] [Finite n] [One R] (A : Matrix m n R) :
    ({v : ℝ | ∃ w : Biclique A →₀ ℝ, IsFracBicliqueCover A w ∧ totalWeight w = v}).Nonempty :=
  let ⟨w, hw⟩ := exists_isFracBicliquePartition (K := ℝ) A
  ⟨totalWeight w, w, hw.isFracBicliqueCover, rfl⟩

theorem fracBicliquePartitionNum_nonneg [Finite m] [Finite n] [One R] (A : Matrix m n R) :
    0 ≤ fracBicliquePartitionNum A :=
  le_csInf (nonempty_fracBicliquePartition_set A) fun _ ⟨_, hw, hv⟩ ↦ hv ▸ totalWeight_nonneg hw.1

theorem fracBicliqueCoverNum_nonneg [Finite m] [Finite n] [One R] (A : Matrix m n R) :
    0 ≤ fracBicliqueCoverNum A :=
  le_csInf (nonempty_fracBicliqueCover_set A) fun _ ⟨_, hw, hv⟩ ↦ hv ▸ totalWeight_nonneg hw.1

theorem IsFracBicliquePartition.fracBicliquePartitionNum_le [One R]
    {A : Matrix m n R} {w : Biclique A →₀ ℝ} (hw : IsFracBicliquePartition A w) :
    fracBicliquePartitionNum A ≤ totalWeight w :=
  csInf_le (bddBelow_fracBicliquePartition_set A) ⟨w, hw, rfl⟩

theorem IsFracBicliqueCover.fracBicliqueCoverNum_le [One R]
    {A : Matrix m n R} {w : Biclique A →₀ ℝ} (hw : IsFracBicliqueCover A w) :
    fracBicliqueCoverNum A ≤ totalWeight w :=
  csInf_le (bddBelow_fracBicliqueCover_set A) ⟨w, hw, rfl⟩

theorem le_fracBicliquePartitionNum [Finite m] [Finite n] [One R]
    {A : Matrix m n R} {c : ℝ}
    (h : ∀ w : Biclique A →₀ ℝ, IsFracBicliquePartition A w → c ≤ totalWeight w) :
    c ≤ fracBicliquePartitionNum A :=
  le_csInf (nonempty_fracBicliquePartition_set A) fun _ ⟨w, hw, hv⟩ ↦ hv ▸ h w hw

theorem le_fracBicliqueCoverNum [Finite m] [Finite n] [One R]
    {A : Matrix m n R} {c : ℝ}
    (h : ∀ w : Biclique A →₀ ℝ, IsFracBicliqueCover A w → c ≤ totalWeight w) :
    c ≤ fracBicliqueCoverNum A :=
  le_csInf (nonempty_fracBicliqueCover_set A) fun _ ⟨w, hw, hv⟩ ↦ hv ▸ h w hw

/-- Every fractional biclique partition is a fractional biclique cover, so
`bc_f(A) ≤ bp_f(A)` (`main.tex:368`). -/
theorem fracBicliqueCoverNum_le_fracBicliquePartitionNum [Finite m] [Finite n] [One R]
    (A : Matrix m n R) : fracBicliqueCoverNum A ≤ fracBicliquePartitionNum A :=
  le_fracBicliquePartitionNum fun _ hw ↦ hw.isFracBicliqueCover.fracBicliqueCoverNum_le

/-- The asymptotic fractional biclique partition number (asymptotic fractional binary rank)
`bp_f^\infty(A) := inf_{k ≥ 1} bp_f(A^{\otimes k})^{1/k}` (`main.tex:153, 614`). -/
noncomputable def asympFracBicliquePartitionNum [CommMonoid R] (A : Matrix m n R) : ℝ :=
  sInf ((fun k : ℕ ↦ fracBicliquePartitionNum (kroneckerPow A k) ^ (k : ℝ)⁻¹) '' Set.Ici 1)

theorem asympFracBicliquePartitionNum_eq_sInf [CommMonoid R] (A : Matrix m n R) :
    asympFracBicliquePartitionNum A =
      sInf ((fun k : ℕ ↦ fracBicliquePartitionNum (kroneckerPow A k) ^ (k : ℝ)⁻¹) ''
        Set.Ici 1) := by
  rfl

/-- The asymptotic binary rank (asymptotic biclique partition number)
`bp^\infty(A) := inf_{k ≥ 1} bp(A^{\otimes k})^{1/k}` (`main.tex:153`). -/
noncomputable def asympBinaryRank [Finite m] [Finite n] [CommMonoid R] (A : Matrix m n R) : ℝ :=
  sInf ((fun k : ℕ ↦ (bicliquePartitionNum (kroneckerPow A k) : ℝ) ^ (k : ℝ)⁻¹) '' Set.Ici 1)

theorem asympBinaryRank_eq_sInf [Finite m] [Finite n] [CommMonoid R] (A : Matrix m n R) :
    asympBinaryRank A =
      sInf ((fun k : ℕ ↦ (bicliquePartitionNum (kroneckerPow A k) : ℝ) ^ (k : ℝ)⁻¹) ''
        Set.Ici 1) := by
  rfl

/-- **Binary Rank Multiplicativity Conjecture** (`main.tex:426-431`, Section 3):
for all finite binary matrices `A` and `A'`,
`rank_{01}(A ⊗ A') = rank_{01}(A) · rank_{01}(A')`. -/
def BinaryRankMultiplicativityConjecture : Prop :=
  ∀ (m n m' n' : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (A' : Matrix (Fin m') (Fin n') ℝ),
    IsZeroOne A → IsZeroOne A' →
      bicliquePartitionNum (A ⊗ₖ A') = bicliquePartitionNum A * bicliquePartitionNum A'

end Parameters

/-! ### 4. Reindexing Invariance and Zero/All-Ones Values -/

section ReindexAndElementary

variable {m n m' n' R K : Type*}

/-- Pushing a biclique weight assignment forward along a matrix reindexing preserves total weight
and edge weights. -/
noncomputable def reindexWeight [One R] [AddCommMonoid K] {A : Matrix m n R}
    (e₁ : m ≃ m') (e₂ : n ≃ n') (w : Biclique A →₀ K) :
    Biclique (Matrix.reindex e₁ e₂ A) →₀ K :=
  w.mapDomain (Biclique.reindexEquiv A e₁ e₂)

theorem totalWeight_reindexWeight [One R] [AddCommMonoid K] {A : Matrix m n R}
    (e₁ : m ≃ m') (e₂ : n ≃ n') (w : Biclique A →₀ K) :
    totalWeight (reindexWeight e₁ e₂ w) = totalWeight w :=
  totalWeight_mapDomain (Biclique.reindexEquiv A e₁ e₂) w

theorem edgeWeight_reindexWeight [One R] [Semiring K] {A : Matrix m n R}
    (e₁ : m ≃ m') (e₂ : n ≃ n') (w : Biclique A →₀ K) (i' : m') (j' : n') :
    edgeWeight (reindexWeight e₁ e₂ w) i' j' = edgeWeight w (e₁.symm i') (e₂.symm j') := by
  classical
  simp only [edgeWeight, reindexWeight]
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  refine Finsupp.sum_congr fun B _ ↦ ?_
  congr 1
  by_cases h : B.Contains (e₁.symm i') (e₂.symm j')
  · have h' : (Biclique.reindexEquiv A e₁ e₂ B).Contains i' j' :=
      (Biclique.contains_reindex_iff e₁ e₂ B i' j').mpr h
    rw [Biclique.toMatrix_apply_of_contains h, Biclique.toMatrix_apply_of_contains h']
  · have h' : ¬ (Biclique.reindexEquiv A e₁ e₂ B).Contains i' j' := by
      change ¬ (B.reindex e₁ e₂).Contains i' j'
      rwa [Biclique.contains_reindex_iff]
    rw [Biclique.toMatrix_apply_of_not_contains h, Biclique.toMatrix_apply_of_not_contains h']

theorem isFracBicliquePartition_reindexWeight [One R] [Semiring K] [PartialOrder K]
    {A : Matrix m n R} (e₁ : m ≃ m') (e₂ : n ≃ n')
    {w : Biclique A →₀ K} (hw : IsFracBicliquePartition A w) :
    IsFracBicliquePartition (Matrix.reindex e₁ e₂ A) (reindexWeight e₁ e₂ w) := by
  classical
  refine ⟨fun B' ↦ ?_, fun i' j' hij' ↦ ?_⟩
  · rw [reindexWeight, Finsupp.mapDomain_equiv_apply]
    exact hw.1 _
  · rw [edgeWeight_reindexWeight]
    exact hw.2 (e₁.symm i') (e₂.symm j') (by simpa [Matrix.reindex_apply] using hij')

theorem isFracBicliqueCover_reindexWeight [One R] [Semiring K] [PartialOrder K]
    {A : Matrix m n R} (e₁ : m ≃ m') (e₂ : n ≃ n')
    {w : Biclique A →₀ K} (hw : IsFracBicliqueCover A w) :
    IsFracBicliqueCover (Matrix.reindex e₁ e₂ A) (reindexWeight e₁ e₂ w) := by
  classical
  refine ⟨fun B' ↦ ?_, fun i' j' hij' ↦ ?_⟩
  · rw [reindexWeight, Finsupp.mapDomain_equiv_apply]
    exact hw.1 _
  · rw [edgeWeight_reindexWeight]
    exact hw.2 (e₁.symm i') (e₂.symm j') (by simpa [Matrix.reindex_apply] using hij')

theorem fracBicliquePartitionNum_reindex [Finite m] [Finite n] [Finite m'] [Finite n']
    [One R] (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n R) :
    fracBicliquePartitionNum (Matrix.reindex e₁ e₂ A) = fracBicliquePartitionNum A := by
  apply le_antisymm
  · refine le_fracBicliquePartitionNum fun w hw ↦ ?_
    have h := (isFracBicliquePartition_reindexWeight e₁ e₂ hw).fracBicliquePartitionNum_le
    rwa [totalWeight_reindexWeight] at h
  · refine le_fracBicliquePartitionNum fun w hw ↦ ?_
    have h := (isFracBicliquePartition_reindexWeight e₁.symm e₂.symm hw).fracBicliquePartitionNum_le
    rw [totalWeight_reindexWeight] at h
    simpa using h

theorem fracBicliqueCoverNum_reindex [Finite m] [Finite n] [Finite m'] [Finite n']
    [One R] (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n R) :
    fracBicliqueCoverNum (Matrix.reindex e₁ e₂ A) = fracBicliqueCoverNum A := by
  apply le_antisymm
  · refine le_fracBicliqueCoverNum fun w hw ↦ ?_
    have h := (isFracBicliqueCover_reindexWeight e₁ e₂ hw).fracBicliqueCoverNum_le
    rwa [totalWeight_reindexWeight] at h
  · refine le_fracBicliqueCoverNum fun w hw ↦ ?_
    have h := (isFracBicliqueCover_reindexWeight e₁.symm e₂.symm hw).fracBicliqueCoverNum_le
    rw [totalWeight_reindexWeight] at h
    simpa using h

theorem bicliquePartitionNum_reindex [Finite m] [Finite n] [Finite m'] [Finite n']
    [One R] (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n R) :
    bicliquePartitionNum (Matrix.reindex e₁ e₂ A) = bicliquePartitionNum A := by
  apply le_antisymm
  · rw [bicliquePartitionNum_le_iff]
    obtain ⟨U, V, hP⟩ := exists_isOnesRectPartition_bicliquePartitionNum A
    refine ⟨fun l ↦ e₁.symm ⁻¹' U l, fun l ↦ e₂.symm ⁻¹' V l,
      fun l i j hi hj ↦ hP.1 l _ _ hi hj,
      fun l₁ l₂ i j hi₁ hj₁ hi₂ hj₂ ↦ hP.2.1 l₁ l₂ _ _ hi₁ hj₁ hi₂ hj₂,
      fun i j hij ↦ hP.2.2 _ _ hij⟩
  · rw [bicliquePartitionNum_le_iff]
    obtain ⟨U, V, hP⟩ := exists_isOnesRectPartition_bicliquePartitionNum (Matrix.reindex e₁ e₂ A)
    refine ⟨fun l ↦ e₁ ⁻¹' U l, fun l ↦ e₂ ⁻¹' V l,
      fun l i j hi hj ↦ by simpa [Matrix.reindex_apply] using hP.1 l _ _ hi hj,
      fun l₁ l₂ i j hi₁ hj₁ hi₂ hj₂ ↦ hP.2.1 l₁ l₂ _ _ hi₁ hj₁ hi₂ hj₂,
      fun i j hij ↦ hP.2.2 _ _ (by simpa [Matrix.reindex_apply] using hij)⟩

@[simp]
theorem fracBicliquePartitionNum_zero [Finite m] [Finite n] [Zero R] [One R] [NeZero (1 : R)] :
    fracBicliquePartitionNum (0 : Matrix m n R) = 0 := by
  apply le_antisymm _ (fracBicliquePartitionNum_nonneg _)
  have h0 : IsFracBicliquePartition (0 : Matrix m n R) (0 : Biclique _ →₀ ℝ) :=
    ⟨fun _ ↦ le_rfl, fun _ _ hij ↦ absurd hij zero_ne_one⟩
  simpa using h0.fracBicliquePartitionNum_le

@[simp]
theorem fracBicliqueCoverNum_zero [Finite m] [Finite n] [Zero R] [One R] [NeZero (1 : R)] :
    fracBicliqueCoverNum (0 : Matrix m n R) = 0 := by
  apply le_antisymm _ (fracBicliqueCoverNum_nonneg _)
  have h0 : IsFracBicliqueCover (0 : Matrix m n R) (0 : Biclique _ →₀ ℝ) :=
    ⟨fun _ ↦ le_rfl, fun _ _ hij ↦ absurd hij zero_ne_one⟩
  simpa using h0.fracBicliqueCoverNum_le

theorem fracBicliquePartitionNum_allOnes [Finite m] [Finite n] [Nonempty m] [Nonempty n]
    [One R] :
    fracBicliquePartitionNum (Matrix.of fun (_ : m) (_ : n) ↦ (1 : R)) = 1 := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  let A : Matrix m n R := Matrix.of fun _ _ ↦ 1
  let B₀ : Biclique A :=
    { rows := Finset.univ
      cols := Finset.univ
      rows_nonempty := Finset.univ_nonempty
      cols_nonempty := Finset.univ_nonempty
      all_ones := fun _ _ _ _ ↦ rfl }
  apply le_antisymm
  · have hfeas : IsFracBicliquePartition A (Finsupp.single B₀ (1 : ℝ)) := by
      refine ⟨fun B ↦ ?_, fun i j _ ↦ ?_⟩
      · classical
        rw [Finsupp.single_apply]
        split_ifs <;> simp
      · rw [edgeWeight, Finsupp.sum_single_index (zero_mul _), one_mul]
        exact B₀.toMatrix_apply_of_contains ⟨Finset.mem_univ i, Finset.mem_univ j⟩
    simpa [totalWeight_single] using hfeas.fracBicliquePartitionNum_le
  · obtain ⟨i₀⟩ := ‹Nonempty m›
    obtain ⟨j₀⟩ := ‹Nonempty n›
    refine le_fracBicliquePartitionNum fun w hw ↦ ?_
    have h1 := hw.2 i₀ j₀ rfl
    rw [← h1, edgeWeight_eq_sum, totalWeight_eq_sum]
    refine Finset.sum_le_sum fun B _ ↦ ?_
    by_cases hc : B.Contains i₀ j₀
    · simp [Biclique.toMatrix_apply_of_contains hc]
    · rw [Biclique.toMatrix_apply_of_not_contains hc, mul_zero]
      exact hw.1 B

theorem fracBicliqueCoverNum_allOnes [Finite m] [Finite n] [Nonempty m] [Nonempty n] [One R] :
    fracBicliqueCoverNum (Matrix.of fun (_ : m) (_ : n) ↦ (1 : R)) = 1 := by
  apply le_antisymm
  · exact (fracBicliqueCoverNum_le_fracBicliquePartitionNum _).trans_eq
      fracBicliquePartitionNum_allOnes
  · obtain ⟨i₀⟩ := ‹Nonempty m›
    obtain ⟨j₀⟩ := ‹Nonempty n›
    refine le_fracBicliqueCoverNum fun w hw ↦ ?_
    have h1 := hw.2 i₀ j₀ rfl
    refine h1.trans ?_
    rw [edgeWeight_eq_sum, totalWeight_eq_sum]
    refine Finset.sum_le_sum fun B _ ↦ ?_
    by_cases hc : B.Contains i₀ j₀
    · simp [Biclique.toMatrix_apply_of_contains hc]
    · rw [Biclique.toMatrix_apply_of_not_contains hc, mul_zero]
      exact hw.1 B

theorem one_le_fracBicliqueCoverNum_of_exists_one [Finite m] [Finite n] [One R]
    {A : Matrix m n R} {i₀ : m} {j₀ : n} (h1 : A i₀ j₀ = 1) :
    1 ≤ fracBicliqueCoverNum A := by
  refine le_fracBicliqueCoverNum fun w hw ↦ ?_
  refine (hw.2 i₀ j₀ h1).trans ?_
  rw [edgeWeight_eq_sum, totalWeight_eq_sum]
  refine Finset.sum_le_sum fun B _ ↦ ?_
  by_cases hc : B.Contains i₀ j₀
  · simp [Biclique.toMatrix_apply_of_contains hc]
  · rw [Biclique.toMatrix_apply_of_not_contains hc, mul_zero]
    exact hw.1 B

theorem one_le_fracBicliquePartitionNum_of_exists_one [Finite m] [Finite n] [One R]
    {A : Matrix m n R} {i₀ : m} {j₀ : n} (h1 : A i₀ j₀ = 1) :
    1 ≤ fracBicliquePartitionNum A :=
  (one_le_fracBicliqueCoverNum_of_exists_one h1).trans
    (fracBicliqueCoverNum_le_fracBicliquePartitionNum A)

theorem fracBicliquePartitionNum_kroneckerPow_zero [Finite m] [Finite n] [CommMonoid R]
    (A : Matrix m n R) : fracBicliquePartitionNum (kroneckerPow A 0) = 1 := by
  have h : kroneckerPow A 0 = Matrix.of fun (_ : Fin 0 → m) (_ : Fin 0 → n) ↦ (1 : R) := by
    ext u v
    simp [kroneckerPow_apply]
  rw [h]
  exact fracBicliquePartitionNum_allOnes

theorem fracBicliquePartitionNum_kroneckerPow_one [Finite m] [Finite n] [CommMonoid R]
    (A : Matrix m n R) :
    fracBicliquePartitionNum (kroneckerPow A 1) = fracBicliquePartitionNum A := by
  rw [← fracBicliquePartitionNum_reindex (Equiv.funUnique (Fin 1) m) (Equiv.funUnique (Fin 1) n),
    kroneckerPow_one_reindex]

theorem fracBicliquePartitionNum_kroneckerPow_two [Finite m] [Finite n] [CommMonoid R]
    (A : Matrix m n R) :
    fracBicliquePartitionNum (kroneckerPow A 2) = fracBicliquePartitionNum (A ⊗ₖ A) := by
  rw [← fracBicliquePartitionNum_reindex (finTwoFunEquiv m) (finTwoFunEquiv n),
    kroneckerPow_two_reindex]

end ReindexAndElementary

end Papers.arxiv_2502_06730
