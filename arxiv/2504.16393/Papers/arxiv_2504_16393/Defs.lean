module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Mundhra, "An Explicit and Efficient
   $O(n^2)$-Time Algorithm for Sorting Sumsets", arXiv:2504.16393,
   https://arxiv.org/abs/2504.16393. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Sumset Matrix Definitions and Structural Properties (`arXiv:2504.16393`)

Formalizes the sumset matrix $M_{i,j} = x_i + y_j$ and its structural properties from
Sections 2.1–2.3 and Corollary `cor:no_backtrack` of S. Mundhra,
*An Explicit and Efficient $O(n^2)$-Time Algorithm for Sorting Sumsets* (`arXiv:2504.16393`).

## Main definitions

* `Papers.arxiv_2504_16393.sumsetMatrix`: the $n \times n$ matrix $M_{i,j} = x_i + y_j$.
* `Papers.arxiv_2504_16393.allPairwiseSums`: the list of all $n^2$ pairwise sums $x_i + y_j$.
* `Papers.arxiv_2504_16393.kFoldSumVal`: the $k$-fold sum $\sum_{m} X_m(p_m)$.
* `Papers.arxiv_2504_16393.thresholdSet`: the threshold bipartite subgraph
  $\{(i, j) \mid x_i + y_j \le t\}$.
* `Papers.arxiv_2504_16393.IsMongeMatrix` and
  `Papers.arxiv_2504_16393.IsTotallyMonotoneMatrix`.

## Main results

* `sumsetMatrix_row_monotone` (`lem:rowwise`, `main.tex:389-400`)
* `sumsetMatrix_col_monotone` (`lem:columnwise`, `main.tex:402-413`)
* `sumsetMatrix_monotone` (`clm:monotonicty`, `main.tex:384-387`)
* `sumsetMatrix_eq_outer_sum` and `sumsetMatrix_rank_le_two` (`clm:rank2`, `main.tex:431-442`)
* `thresholdSet_ferrers_downward`, `thresholdSet_row_prefix`, `thresholdSet_col_prefix`, and
  `thresholdSet_row_count_antitone` (`clm:ferrers`, `main.tex:444-455`)
* `sumsetMatrix_isMonge` and `sumsetMatrix_isTotallyMonotone` (`clm:monge`, `main.tex:457-476`)
* `sumsetMatrix_row_translation` and `sumsetMatrix_row_step_le` (`cor:no_backtrack`,
  `main.tex:607-625`, algebraic translation property)
-/

public section

namespace Papers.arxiv_2504_16393

/-- The $n \times n$ sumset matrix $M_{i,j} = x_i + y_j$ (`main.tex:340`). -/
@[expose] def sumsetMatrix {α : Type*} [Add α] {n : ℕ}
    (x y : Fin n → α) : Matrix (Fin n) (Fin n) α :=
  Matrix.of fun i j ↦ x i + y j

@[simp] theorem sumsetMatrix_apply {α : Type*} [Add α] {n : ℕ}
    (x y : Fin n → α) (i j : Fin n) :
    sumsetMatrix x y i j = x i + y j := rfl

/-- The list of all $n^2$ pairwise sums $(x_i + y_j)_{0 \le i, j < n}$ in row-major order. -/
@[expose] def allPairwiseSums {α : Type*} [Add α] {n : ℕ}
    (x y : Fin n → α) : List α :=
  (List.finRange n).flatMap fun i ↦ (List.finRange n).map fun j ↦ x i + y j

@[simp] theorem allPairwiseSums_length {α : Type*} [Add α] {n : ℕ}
    (x y : Fin n → α) :
    (allPairwiseSums x y).length = n * n := by
  simp [allPairwiseSums, List.length_flatMap]

theorem allPairwiseSums_eq_take_flatMap {α : Type*} [Add α] {n : ℕ}
    (x y : Fin n → α) :
    ((List.finRange n).take n).flatMap (fun i ↦ (List.finRange n).map fun j ↦ x i + y j) =
      allPairwiseSums x y := by
  simp only [allPairwiseSums, List.take_of_length_le (by simp : (List.finRange n).length ≤ n)]

/-- The $k$-fold sum $\sum_{m : \mathrm{Fin}\,k} X_m(p_m)$ associated to a tuple of indices
`p : Fin k → Fin n` (`main.tex:232`). -/
@[expose] def kFoldSumVal {α : Type*} [AddCommMonoid α] {k n : ℕ}
    (X : Fin k → Fin n → α) (p : Fin k → Fin n) : α :=
  ∑ m : Fin k, X m (p m)

@[simp] theorem kFoldSumVal_zero {α : Type*} [AddCommMonoid α] {n : ℕ}
    (X : Fin 0 → Fin n → α) (p : Fin 0 → Fin n) :
    kFoldSumVal X p = 0 := by
  simp [kFoldSumVal]

@[simp] theorem kFoldSumVal_one {α : Type*} [AddCommMonoid α] {n : ℕ}
    (X : Fin 1 → Fin n → α) (p : Fin 1 → Fin n) :
    kFoldSumVal X p = X 0 (p 0) := by
  simp [kFoldSumVal]

theorem kFoldSumVal_snoc {α : Type*} [AddCommMonoid α] {k n : ℕ}
    (X : Fin (k + 1) → Fin n → α) (f : Fin k → Fin n) (i : Fin n) :
    kFoldSumVal X (Fin.snoc f i) =
      kFoldSumVal (fun m ↦ X m.castSucc) f + X (Fin.last k) i := by
  simp only [kFoldSumVal, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

theorem kFoldSumVal_intCast {k n : ℕ} (X : Fin k → Fin n → ℤ) (p : Fin k → Fin n) :
    kFoldSumVal (fun m r ↦ (X m r : ℝ)) p = ((∑ m : Fin k, X m (p m) : ℤ) : ℝ) := by
  simp [kFoldSumVal]

/-! ### Monotonicity of the Sumset Matrix (`clm:monotonicty`, `lem:rowwise`, `lem:columnwise`) -/

/-- **Lemma (Row-wise Monotonicity)** (`lem:rowwise`, `main.tex:389-400`):
each row of the sumset matrix $M$ is non-decreasing when $Y$ is non-decreasing. -/
theorem sumsetMatrix_row_monotone {α : Type*} [Add α] [Preorder α] [AddLeftMono α] {n : ℕ}
    {x y : Fin n → α} (hy : Monotone y) (i : Fin n) :
    Monotone fun j ↦ sumsetMatrix x y i j :=
  fun _ _ h ↦ add_le_add_right (hy h) (x i)

/-- **Lemma (Column-wise Monotonicity)** (`lem:columnwise`, `main.tex:402-413`):
each column of the sumset matrix $M$ is non-decreasing when $X$ is non-decreasing. -/
theorem sumsetMatrix_col_monotone {α : Type*} [Add α] [Preorder α] [AddRightMono α] {n : ℕ}
    {x y : Fin n → α} (hx : Monotone x) (j : Fin n) :
    Monotone fun i ↦ sumsetMatrix x y i j :=
  fun _ _ h ↦ add_le_add_left (hx h) (y j)

/-- **Claim (Monotonicity)** (`clm:monotonicty`, `main.tex:384-387`):
every row and every column of the sumset matrix $M$ is non-decreasing. -/
theorem sumsetMatrix_monotone {α : Type*} [Add α] [Preorder α] [AddLeftMono α] [AddRightMono α]
    {n : ℕ} {x y : Fin n → α} (hx : Monotone x) (hy : Monotone y) :
    (∀ i : Fin n, Monotone fun j ↦ sumsetMatrix x y i j) ∧
      (∀ j : Fin n, Monotone fun i ↦ sumsetMatrix x y i j) :=
  ⟨sumsetMatrix_row_monotone hy, sumsetMatrix_col_monotone hx⟩

/-- Joint coordinate-wise monotonicity of the sumset matrix $M$. -/
theorem sumsetMatrix_mono_both {α : Type*} [Add α] [Preorder α] [AddLeftMono α] [AddRightMono α]
    {n : ℕ} {x y : Fin n → α} (hx : Monotone x) (hy : Monotone y)
    {i₁ i₂ j₁ j₂ : Fin n} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    sumsetMatrix x y i₁ j₁ ≤ sumsetMatrix x y i₂ j₂ :=
  (sumsetMatrix_col_monotone hx j₁ hi).trans (sumsetMatrix_row_monotone hy i₂ hj)

/-! ### Rank-2 Outer-Sum Decomposition (`clm:rank2`) -/

/-- **Claim (Rank-2 Structure, decomposition)** (`clm:rank2`, `main.tex:431-442`):
the sumset matrix admits the outer-sum decomposition
$M = \mathbf{x}\mathbf{1}^T + \mathbf{1}\mathbf{y}^T$. -/
theorem sumsetMatrix_eq_outer_sum {R : Type*} [NonAssocSemiring R] {n : ℕ}
    (x y : Fin n → R) :
    sumsetMatrix x y =
      Matrix.vecMulVec x (fun _ : Fin n ↦ (1 : R)) +
      Matrix.vecMulVec (fun _ : Fin n ↦ (1 : R)) y := by
  ext i j
  simp [Matrix.vecMulVec_apply]

/-- **Claim (Rank-2 Structure, rank bound)** (`clm:rank2`, `main.tex:431-442`):
the sumset matrix $M$ over any field $K$ has rank at most $2$. -/
theorem sumsetMatrix_rank_le_two {K : Type*} [Field K] {n : ℕ}
    (x y : Fin n → K) :
    (sumsetMatrix x y).rank ≤ 2 := by
  rw [sumsetMatrix_eq_outer_sum x y]
  have h1 : (Matrix.vecMulVec x (fun _ : Fin n ↦ (1 : K))).rank ≤ 1 :=
    Matrix.rank_vecMulVec_le x (fun _ ↦ 1)
  have h2 : (Matrix.vecMulVec (fun _ : Fin n ↦ (1 : K)) y).rank ≤ 1 :=
    Matrix.rank_vecMulVec_le (fun _ ↦ 1) y
  exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add h1 h2)

/-! ### Threshold Subgraph and Ferrers Shape (`clm:ferrers`) -/

/-- The threshold subgraph $\{(i, j) \mid x_i + y_j \le t\}$ of the complete bipartite graph
$X \times Y$ (`main.tex:446-447`). -/
@[expose] def thresholdSet {α : Type*} [Add α] [LE α] {n : ℕ}
    (x y : Fin n → α) (t : α) : Set (Fin n × Fin n) :=
  {p | x p.1 + y p.2 ≤ t}

/-- **Claim (Ferrers Shape, downward closure)** (`clm:ferrers`, `main.tex:444-455`):
for any threshold $t$, the threshold edge set $\{(i, j) \mid x_i + y_j \le t\}$ is downward-closed
in the product order on $\mathrm{Fin}\,n \times \mathrm{Fin}\,n$, i.e. forms a Ferrers diagram. -/
theorem thresholdSet_ferrers_downward {α : Type*} [Add α] [Preorder α]
    [AddLeftMono α] [AddRightMono α] {n : ℕ} {x y : Fin n → α}
    (hx : Monotone x) (hy : Monotone y) (t : α)
    {i₁ i₂ j₁ j₂ : Fin n} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂)
    (hmem : (i₂, j₂) ∈ thresholdSet x y t) :
    (i₁, j₁) ∈ thresholdSet x y t :=
  (sumsetMatrix_mono_both hx hy hi hj).trans hmem

/-- **Claim (Threshold Neighborhoods, row prefix)** (`clm:ferrers`, `main.tex:444-455`):
for any threshold $t$ and vertex $i \in \mathrm{Fin}\,n$, the neighborhood
$\{j \mid x_i + y_j \le t\}$ is an initial prefix $\{j \mid j < k\}$ for some $k \le n$. -/
theorem thresholdSet_row_prefix {α : Type*} [Add α] [LinearOrder α] [AddLeftMono α] {n : ℕ}
    {x y : Fin n → α} (hy : Monotone y) (t : α) (i : Fin n) :
    ∃ k ≤ n, ∀ j : Fin n, (i, j) ∈ thresholdSet x y t ↔ j.val < k := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun j ↦ x i + y j ≤ t
  refine ⟨s.card, ?_, ?_⟩
  · exact (Finset.card_le_univ s).trans (by simp)
  · intro j
    have hdown : ∀ a b : Fin n, a ≤ b → b ∈ s → a ∈ s := by
      intro a b hab hb
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact (add_le_add_right (hy hab) (x i)).trans hb
    constructor
    · intro hj
      have hsub : (Finset.univ.filter fun a : Fin n ↦ a.val ≤ j.val) ⊆ s := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact hdown a j ha (by simpa [s, thresholdSet] using hj)
      have hcard : (Finset.univ.filter fun a : Fin n ↦ a.val ≤ j.val).card = j.val + 1 := by
        have hbij : (Finset.univ.filter fun a : Fin n ↦ a.val ≤ j.val).card =
            (Finset.range (j.val + 1)).card := by
          refine Finset.card_bij (fun a _ ↦ a.val) ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le ha)
          · intro a₁ _ a₂ _ h
            exact Fin.ext h
          · intro m hm
            have hm' : m ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            exact ⟨⟨m, lt_of_le_of_lt hm' j.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have := Finset.card_le_card hsub
      omega
    · intro hjlt
      by_contra hnot
      have hsub : s ⊆ Finset.univ.filter fun a : Fin n ↦ a.val < j.val := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        have hja : j ≤ a := Nat.le_of_not_lt hge
        have hjmem : j ∈ s := hdown j a hja ha
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hjmem
        exact hnot hjmem
      have hcard : (Finset.univ.filter fun a : Fin n ↦ a.val < j.val).card = j.val := by
        have hbij : (Finset.univ.filter fun a : Fin n ↦ a.val < j.val).card =
            (Finset.range j.val).card := by
          refine Finset.card_bij (fun a _ ↦ a.val) ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact Finset.mem_range.mpr ha
          · intro a₁ _ a₂ _ h
            exact Fin.ext h
          · intro m hm
            have hm' : m < j.val := Finset.mem_range.mp hm
            exact ⟨⟨m, lt_trans hm' j.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have := Finset.card_le_card hsub
      omega

/-- **Claim (Threshold Neighborhoods, column prefix)** (`clm:ferrers`, `main.tex:444-455`):
for any threshold $t$ and vertex $j \in \mathrm{Fin}\,n$, the neighborhood
$\{i \mid x_i + y_j \le t\}$ is an initial prefix $\{i \mid i < k\}$ for some $k \le n$. -/
theorem thresholdSet_col_prefix {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {n : ℕ} {x y : Fin n → α} (hx : Monotone x) (t : α) (j : Fin n) :
    ∃ k ≤ n, ∀ i : Fin n, (i, j) ∈ thresholdSet x y t ↔ i.val < k := by
  obtain ⟨k, hk, hmem⟩ := thresholdSet_row_prefix (x := y) (y := x) hx t j
  refine ⟨k, hk, fun i ↦ ?_⟩
  simpa [thresholdSet, add_comm] using hmem i

/-- The row neighborhood sizes $|\{j \mid x_i + y_j \le t\}|$ are non-increasing in $i$,
confirming the Ferrers partition shape (`clm:ferrers`, `main.tex:444-455`). -/
theorem thresholdSet_row_count_antitone {α : Type*} [Add α] [LinearOrder α] [AddRightMono α]
    {n : ℕ} {x y : Fin n → α} (hx : Monotone x) (t : α) :
    Antitone fun i : Fin n ↦ (Finset.univ.filter fun j : Fin n ↦ x i + y j ≤ t).card := by
  intro i₁ i₂ hi
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact (add_le_add_left (hx hi) (y j)).trans hj

/-! ### Monge Property and Total Monotonicity (`clm:monge`) -/

/-- A matrix $M$ satisfies the Monge (quadrangle) inequality if
$M_{i,j} + M_{i',j'} \le M_{i,j'} + M_{i',j}$ for all $i < i'$ and $j < j'$ (`main.tex:460-462`). -/
@[expose] def IsMongeMatrix {α : Type*} [Add α] [LE α] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) α) : Prop :=
  ∀ ⦃i i' : Fin m⦄ ⦃j j' : Fin n⦄, i < i' → j < j' →
    M i j + M i' j' ≤ M i j' + M i' j

/-- A matrix $M$ is totally monotone (for row minima) if for all $i < i'$ and $j < j'$,
$M_{i,j'} < M_{i,j} \implies M_{i',j'} < M_{i',j}$ and
$M_{i,j'} \le M_{i,j} \implies M_{i',j'} \le M_{i',j}$ (`main.tex:464`). -/
@[expose] def IsTotallyMonotoneMatrix {α : Type*} [LT α] [LE α] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) α) : Prop :=
  ∀ ⦃i i' : Fin m⦄ ⦃j j' : Fin n⦄, i < i' → j < j' →
    (M i j' < M i j → M i' j' < M i' j) ∧ (M i j' ≤ M i j → M i' j' ≤ M i' j)

/-- Exact quadrangle identity for the sumset matrix $M_{i,j} = x_i + y_j$. -/
theorem sumsetMatrix_quadrangle_eq {α : Type*} [AddCommMonoid α] {n : ℕ}
    (x y : Fin n → α) (i i' j j' : Fin n) :
    sumsetMatrix x y i j + sumsetMatrix x y i' j' =
      sumsetMatrix x y i j' + sumsetMatrix x y i' j := by
  simp only [sumsetMatrix_apply]
  abel

/-- **Claim (Monge / Quadrangle Inequality)** (`clm:monge`, `main.tex:457-476`):
the sumset matrix $M$ is a Monge matrix. -/
theorem sumsetMatrix_isMonge {α : Type*} [AddCommMonoid α] [Preorder α] {n : ℕ}
    (x y : Fin n → α) :
    IsMongeMatrix (sumsetMatrix x y) := by
  intro i i' j j' _ _
  exact (sumsetMatrix_quadrangle_eq x y i i' j j').le

/-- **Claim (Total Monotonicity)** (`clm:monge`, `main.tex:464`):
every Monge matrix over a linearly ordered cancellative additive monoid is totally monotone,
and in particular the sumset matrix $M$ is totally monotone. -/
theorem isTotallyMonotone_of_isMonge {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedCancelAddMonoid α] {m n : ℕ} {M : Matrix (Fin m) (Fin n) α}
    (hM : IsMongeMatrix M) :
    IsTotallyMonotoneMatrix M := by
  intro i i' j j' hi hj
  have hq : M i j + M i' j' ≤ M i j' + M i' j := hM hi hj
  constructor
  · intro hlt
    by_contra hge
    have hle : M i' j ≤ M i' j' := le_of_not_gt hge
    have hsum : M i j' + M i' j < M i j + M i' j' := add_lt_add_of_lt_of_le hlt hle
    exact not_lt_of_ge hq hsum
  · intro hle
    by_contra hgt
    have hlt : M i' j < M i' j' := lt_of_not_ge hgt
    have hsum : M i j' + M i' j < M i j + M i' j' := add_lt_add_of_le_of_lt hle hlt
    exact not_lt_of_ge hq hsum

/-- The sumset matrix $M$ is totally monotone (`clm:monge`, `main.tex:464`). -/
theorem sumsetMatrix_isTotallyMonotone {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedCancelAddMonoid α] {n : ℕ} (x y : Fin n → α) :
    IsTotallyMonotoneMatrix (sumsetMatrix x y) :=
  isTotallyMonotone_of_isMonge (sumsetMatrix_isMonge x y)

/-! ### Constant Row Translation (`cor:no_backtrack`, algebraic part) -/

/-- **Corollary (Constant Translation, identity)** (`cor:no_backtrack`, `main.tex:607-625`):
for all $0 \le i < n - 1$ and $0 \le j < n$, row $i + 1$ of $M$ is a constant shift of row $i$
by $x_{i+1} - x_i$. -/
theorem sumsetMatrix_row_translation {α : Type*} [AddCommGroup α] {n : ℕ}
    (x y : Fin n → α) {i : ℕ} (hi : i + 1 < n) (j : Fin n) :
    sumsetMatrix x y ⟨i + 1, hi⟩ j =
      sumsetMatrix x y ⟨i, Nat.lt_of_succ_lt hi⟩ j +
        (x ⟨i + 1, hi⟩ - x ⟨i, Nat.lt_of_succ_lt hi⟩) := by
  simp only [sumsetMatrix_apply]
  abel

/-- Every entry in row $i + 1$ of $M$ is at least the corresponding entry in row $i$ when
$X$ is non-decreasing (`cor:no_backtrack`, `main.tex:619-620`). -/
theorem sumsetMatrix_row_step_le {α : Type*} [Add α] [Preorder α] [AddRightMono α] {n : ℕ}
    {x y : Fin n → α} (hx : Monotone x) {i : ℕ} (hi : i + 1 < n) (j : Fin n) :
    sumsetMatrix x y ⟨i, Nat.lt_of_succ_lt hi⟩ j ≤ sumsetMatrix x y ⟨i + 1, hi⟩ j :=
  sumsetMatrix_col_monotone hx j (Nat.le_succ i)

/-! ### Standing-Hypothesis Non-Vacuity Witness -/

/-- Concrete intended-domain witness (`X = ![2, 4, 6]`, `Y = ![1, 3, 5]`, matching the paper's
walkthrough in Section 2.7, `main.tex:988-989`): strictly increasing real sequences whose sumset
matrix satisfies all structural properties simultaneously. -/
theorem sumsetMatrix_nonvacuity_real :
    ∃ (x y : Fin 3 → ℝ),
      StrictMono x ∧ StrictMono y ∧
      IsMongeMatrix (sumsetMatrix x y) ∧
      IsTotallyMonotoneMatrix (sumsetMatrix x y) ∧
      (sumsetMatrix x y).rank ≤ 2 := by
  let x : Fin 3 → ℝ := ![2, 4, 6]
  let y : Fin 3 → ℝ := ![1, 3, 5]
  refine ⟨x, y, ?_, ?_, sumsetMatrix_isMonge x y, sumsetMatrix_isTotallyMonotone x y,
    sumsetMatrix_rank_le_two x y⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [x] <;> norm_num
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [y]; norm_num

end Papers.arxiv_2504_16393
