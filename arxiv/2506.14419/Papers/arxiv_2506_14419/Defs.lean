module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization and documentation) from: Cheng Yeaw Ku, Leyou Xu,
   "Proof of a conjecture on eigenvalues of transposition graph", arXiv:2506.14419v1
   (https://arxiv.org/abs/2506.14419). Copyright (c) 2025 Cheng Yeaw Ku, Leyou Xu. Licensed under
   CC BY 4.0 (CC-BY-4.0, https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: mathematical statements and proofs translated and formalized in Lean
   4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.TranspositionQuadraticSegment

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Eigenvalues of the Transposition Graph

Definitions, structural bridges, and multiplicity-block partition formulas for Section 1 and
Section 2 of Ku and Xu (`arXiv:2506.14419`):

1. **Transposition graph and adjacency eigenvalues**: `transpositionGraph n` wraps
   `SimpleGraph.transpositionGraph n` on `Equiv.Perm (Fin n)` with adjacency $f \sim g \iff
   f g^{-1} \in T_n$, $\binom{n}{2}$-regularity, bipartiteness (`Colorable 2`), and spectral
   membership `isEigenvalue n k`.
2. **Normal Cayley character formula and Young-tableau box-content characterization**:
   `isEigenvalue_normalCayley_iff` (Theorem 2.1) and `isEigenvalue_iff_exists_partition`
   (Theorem 2.2), identifying the eigenvalues of $\mathrm{Cay}(S_n, T_n)$ with the
   total cell contents $\rho_\lambda = \sum_{(i, j) \in \lambda} (j - i)$ of partitions
   $\lambda \vdash n$.
3. **Multiplicity-block partitions $(\mu_1 \times t_1, \dots, \mu_r \times t_r)$**: `PartBlock`,
   `ValidBlocks`, `partitionOfBlocks`, and the closed block-sum formula
   `two_mul_totalContent_partitionOfBlocks` evaluating $2\rho_\lambda$ together with first-row and
   column-height bounds needed for row-prepending in Section 4.

## Main declarations

- `Papers.arxiv_2506_14419.transpositionGraph`, `Papers.arxiv_2506_14419.isEigenvalue`,
  `Papers.arxiv_2506_14419.isEigenvalue_def`,
  `Papers.arxiv_2506_14419.isEigenvalue_iff_exists_eigenvector`,
  `Papers.arxiv_2506_14419.isEigenvalue_neg_iff`,
  `Papers.arxiv_2506_14419.isEigenvalue_of_nonneg_of_forall_nonneg`,
  `Papers.arxiv_2506_14419.isEigenvalue_normalCayley_iff`,
  `Papers.arxiv_2506_14419.isEigenvalue_iff_exists_partition`,
  `Papers.arxiv_2506_14419.two_mul_totalContent_eq_sum_rowLen`.
- `Papers.arxiv_2506_14419.PartBlock`, `Papers.arxiv_2506_14419.blocksToList`,
  `Papers.arxiv_2506_14419.blocksSum`, `Papers.arxiv_2506_14419.blocksLen`,
  `Papers.arxiv_2506_14419.blockContentTwoSum`, `Papers.arxiv_2506_14419.ValidBlocks`,
  `Papers.arxiv_2506_14419.partitionOfBlocks`,
  `Papers.arxiv_2506_14419.two_mul_totalContent_partitionOfBlocks`,
  `Papers.arxiv_2506_14419.isEigenvalue_of_blocks`,
  `Papers.arxiv_2506_14419.exists_partition_bounded_of_blocks`.

## Source correspondence

Corresponds to `transposition_eigenvalue_V3.tex`
(`arXiv:2506.14419v1`, Sections 1–2):
- Section 1 (lines 102–107): `transpositionGraph`, `transpositionGraph_adj_iff`,
  `transpositionGraph_isRegular`, `transpositionGraph_bipartite`, `isEigenvalue_neg_iff`.
- Theorem 2.1 (lines 147–153): `isEigenvalue_normalCayley_iff`.
- Equation (5.6) & Theorem 2.2 (lines 160–172):
  `isEigenvalue_iff_exists_partition`, `two_mul_totalContent_eq_sum_rowLen`.
- Section 3 partition notation $(\mu_1 \times t_1, \dots, \mu_r \times t_r) \vdash n$
  (lines 155–156, 220): `PartBlock`, `ValidBlocks`, `partitionOfBlocks`,
  `two_mul_totalContent_partitionOfBlocks`.
-/

public section

open scoped BigOperators Matrix Polynomial Pointwise

namespace Papers.arxiv_2506_14419

/-! ### 1. Transposition Graph and Spectral Preliminaries -/

/-- The transposition graph $\mathrm{Cay}(S_n, T_n)$ on `Equiv.Perm (Fin n)`. -/
@[expose, nolint defsWithUnderscore]
def transpositionGraph (n : ℕ) : SimpleGraph (Equiv.Perm (Fin n)) :=
  SimpleGraph.transpositionGraph n

/-- Definitional expansion of `transpositionGraph`. -/
theorem transpositionGraph_def (n : ℕ) :
    transpositionGraph n = SimpleGraph.transpositionGraph n := (rfl)

/-- Adjacency in `transpositionGraph n`: two permutations $f, g \in S_n$ are adjacent if and only
if $f g^{-1} \in T_n$ is a transposition. -/
@[simp, grind =]
theorem transpositionGraph_adj_iff (n : ℕ) (f g : Equiv.Perm (Fin n)) :
    (transpositionGraph n).Adj f g ↔ (f * g⁻¹).IsSwap := by
  rw [transpositionGraph_def, SimpleGraph.adj_comm, SimpleGraph.transpositionGraph_adj_iff_isSwap]

/-- `transpositionGraph n` is regular of degree $\binom{n}{2}$. -/
theorem transpositionGraph_isRegular (n : ℕ) :
    (SimpleGraph.transpositionGraph n).IsRegularOfDegree (n.choose 2) :=
  SimpleGraph.isRegularOfDegree_transpositionGraph n

/-- `transpositionGraph n` is bipartite ($2$-colorable). -/
theorem transpositionGraph_bipartite (n : ℕ) :
    (transpositionGraph n).Colorable 2 :=
  SimpleGraph.colorable_two_transpositionGraph n

/-- An integer $k \in \mathbb{Z}$ is an adjacency eigenvalue of $\mathrm{Cay}(S_n, T_n)$. -/
@[expose, nolint defsWithUnderscore]
def isEigenvalue (n : ℕ) (k : ℤ) : Prop :=
  (k : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset

/-- Definitional expansion of `isEigenvalue`. -/
theorem isEigenvalue_def (n : ℕ) (k : ℤ) :
    isEigenvalue n k = ((k : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset) := (rfl)

/-- Eigenvector characterization of `isEigenvalue n k`: $(k : \mathbb{R})$ is an eigenvalue of the
real adjacency matrix of $\mathrm{Cay}(S_n, T_n)$ if and only if there exists a nonzero vector
$v : S_n \to \mathbb{R}$ with $A v = k v$. -/
theorem isEigenvalue_iff_exists_eigenvector (n : ℕ) (k : ℤ) :
    isEigenvalue n k ↔
      ∃ v : Equiv.Perm (Fin n) → ℝ,
        v ≠ 0 ∧ (SimpleGraph.transpositionGraph n).adjMatrix ℝ *ᵥ v = (k : ℝ) • v := by
  rw [isEigenvalue_def, SimpleGraph.mem_spectrumMultiset_iff_exists_eigenvector]
  simp only [SimpleGraph.mem_eigenspace_iff]

/-- Characteristic-polynomial root characterization of `isEigenvalue n k`. -/
theorem isEigenvalue_iff_isRoot_charpoly (n : ℕ) (k : ℤ) :
    isEigenvalue n k ↔
      (((SimpleGraph.transpositionGraph n).adjMatrix ℝ).charpoly).IsRoot (k : ℝ) :=
  SimpleGraph.mem_spectrumMultiset_iff_eval_charpoly_eq_zero
    (SimpleGraph.transpositionGraph n) (k : ℝ)

/-- Bipartite spectral symmetry of $\mathrm{Cay}(S_n, T_n)$: $-k$ is an eigenvalue if and only if
$k$ is an eigenvalue. -/
@[simp, grind =]
theorem isEigenvalue_neg_iff (n : ℕ) (k : ℤ) :
    isEigenvalue n (-k) ↔ isEigenvalue n k := by
  simp only [isEigenvalue_def, Int.cast_neg]
  exact SimpleGraph.neg_mem_spectrumMultiset_transpositionGraph_iff n (k : ℝ)

/-- By bipartite spectral symmetry, if every integer $k \in [0, B]$ is an eigenvalue of
$\mathrm{Cay}(S_n, T_n)$, then every integer $k \in [-B, B]$ is an eigenvalue. -/
theorem isEigenvalue_of_nonneg_of_forall_nonneg (n : ℕ) (B : ℤ)
    (h : ∀ k : ℤ, 0 ≤ k → k ≤ B → isEigenvalue n k) {k : ℤ} (hk1 : -B ≤ k) (hk2 : k ≤ B) :
    isEigenvalue n k := by
  rcases le_total 0 k with hk | hk
  · exact h k hk hk2
  · rw [← isEigenvalue_neg_iff]
    exact h (-k) (by linarith) (by linarith)

/-- **Eigenvalues of a normal Cayley graph** (Theorem 2.1): for a finite group $G$, a
symmetric, loopless, conjugation-invariant subset $S \subseteq G$, and a complete family of
pairwise inequivalent finite-dimensional irreducible complex representations
$\{\rho_i : G \to \mathrm{GL}(V_i)\}_{i \in \iota}$, a real number $\theta$ belongs to the
adjacency spectrum of $\mathrm{Cay}(G, S)$ if and only if
$\theta = \mathrm{Re}\,\bigl(\chi_{\rho_i}(1)^{-1} \sum_{g \in S} \chi_{\rho_i}(g)\bigr)$ for
some $i \in \iota$. -/
theorem isEigenvalue_normalCayley_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (SimpleGraph.mulCayley S).Adj]
    {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (θ : ℝ) :
    θ ∈ (SimpleGraph.mulCayley S).spectrumMultiset ↔
      ∃ i : ι, (SimpleGraph.normalCayleyCharVal S (ρ i)).re = θ :=
  SimpleGraph.mem_spectrumMultiset_mulCayley_iff h1 hSymm hConj ρ hind hcard θ

/-- **Tableau box-content characterization of eigenvalues of $\mathrm{Cay}(S_n, T_n)$**
(Theorem 2.2): an integer $k \in \mathbb{Z}$ is an eigenvalue of $\mathrm{Cay}(S_n, T_n)$
if and only if $k = \rho_\lambda$ equals the total cell content of some partition
$\lambda \vdash n$. -/
theorem isEigenvalue_iff_exists_partition (n : ℕ) (k : ℤ) :
    isEigenvalue n k ↔ ∃ lam : n.Partition, lam.totalContent = k := by
  rw [isEigenvalue_def, SimpleGraph.mem_spectrumMultiset_transpositionGraph_iff]
  exact exists_congr fun lam ↦ Int.cast_inj

/-- For every partition $\lambda \vdash n$, its total content $\rho_\lambda$ is an eigenvalue of
$\mathrm{Cay}(S_n, T_n)$. -/
theorem isEigenvalue_of_partition {n : ℕ} (lam : n.Partition) :
    isEigenvalue n lam.totalContent :=
  (isEigenvalue_iff_exists_partition n lam.totalContent).mpr ⟨lam, rfl⟩

/-- If $\lambda \vdash n$ has $\rho_\lambda = k$, then $k$ is an eigenvalue of
$\mathrm{Cay}(S_n, T_n)$. -/
theorem isEigenvalue_of_partition_eq {n : ℕ} (lam : n.Partition) {k : ℤ}
    (hk : lam.totalContent = k) : isEigenvalue n k :=
  hk ▸ isEigenvalue_of_partition lam

/-- **Row-length formula for $\rho_\lambda$** (Equation (5.6)): for every partition
$\lambda \vdash n$, $2\rho_\lambda = \sum_{i=0}^{k-1} \lambda_{i+1}(\lambda_{i+1} - 2i - 1)$,
where $k$ is the number of rows of $Y(\lambda)$ and $\lambda_{i+1}$ is the length of the $i$-th
$0$-indexed row. -/
theorem two_mul_totalContent_eq_sum_rowLen {n : ℕ} (lam : n.Partition) :
    2 * lam.totalContent =
      ∑ i ∈ Finset.range ((YoungDiagram.ofPartition lam).colLen 0),
        ((YoungDiagram.ofPartition lam).rowLen i : ℤ) *
          (((YoungDiagram.ofPartition lam).rowLen i : ℤ) - 2 * (i : ℤ) - 1) := by
  rw [Nat.Partition.totalContent_def,
    YoungDiagram.two_mul_contentSum_eq_sum_range (le_refl _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ### 2. Multiplicity-Block Partitions $(\mu_1 \times t_1, \dots, \mu_r \times t_r)$ -/

/-- A part-multiplicity pair $(\mu \times t)$ representing $t$ consecutive rows of length $\mu$. -/
@[ext]
structure PartBlock where
  /-- Row length $\mu$. -/
  part : ℕ
  /-- Multiplicity $t$ (number of copies of $\mu$). -/
  mult : ℕ
  deriving DecidableEq

attribute [nolint defsWithUnderscore]
  PartBlock.part PartBlock.mult instDecidableEqPartBlock instDecidableEqPartBlock.decEq

/-- Expand a list of part-multiplicity blocks $(\mu_1 \times t_1, \dots, \mu_r \times t_r)$ into
the flat list of row lengths. -/
@[expose, nolint defsWithUnderscore]
def blocksToList (bs : List PartBlock) : List ℕ :=
  bs.flatMap fun b ↦ List.replicate b.mult b.part

/-- Total number of boxes $\sum_m \mu_m t_m$ in a list of blocks. -/
@[expose, nolint defsWithUnderscore]
def blocksSum (bs : List PartBlock) : ℕ :=
  (bs.map fun b ↦ b.part * b.mult).sum

/-- Total number of rows $\sum_m t_m$ in a list of blocks. -/
@[expose, nolint defsWithUnderscore]
def blocksLen (bs : List PartBlock) : ℕ :=
  (bs.map fun b ↦ b.mult).sum

/-- Recursive polynomial formula for twice the total content $2\rho_\lambda$ starting at
$0$-indexed row offset $s$: each block $(\mu \times t)$ contributes
$t \cdot \mu \cdot (\mu - 2s - t)$. -/
@[expose, nolint defsWithUnderscore]
def blockContentTwoSum : List PartBlock → ℕ → ℤ
  | [], _ => 0
  | b :: bs, s =>
    (b.mult : ℤ) * (b.part : ℤ) * ((b.part : ℤ) - 2 * (s : ℤ) - (b.mult : ℤ)) +
      blockContentTwoSum bs (s + b.mult)

@[simp]
theorem blocksToList_nil : blocksToList [] = [] := rfl

@[simp]
theorem blocksToList_cons (b : PartBlock) (bs : List PartBlock) :
    blocksToList (b :: bs) = List.replicate b.mult b.part ++ blocksToList bs := rfl

@[simp]
theorem blocksSum_nil : blocksSum [] = 0 := rfl

@[simp]
theorem blocksSum_cons (b : PartBlock) (bs : List PartBlock) :
    blocksSum (b :: bs) = b.part * b.mult + blocksSum bs := rfl

@[simp]
theorem blocksLen_nil : blocksLen [] = 0 := rfl

@[simp]
theorem blocksLen_cons (b : PartBlock) (bs : List PartBlock) :
    blocksLen (b :: bs) = b.mult + blocksLen bs := rfl

@[simp]
theorem blockContentTwoSum_nil (s : ℕ) : blockContentTwoSum [] s = 0 := rfl

@[simp]
theorem blockContentTwoSum_cons (b : PartBlock) (bs : List PartBlock) (s : ℕ) :
    blockContentTwoSum (b :: bs) s =
      (b.mult : ℤ) * (b.part : ℤ) * ((b.part : ℤ) - 2 * (s : ℤ) - (b.mult : ℤ)) +
        blockContentTwoSum bs (s + b.mult) := rfl

private theorem length_blocksToList (bs : List PartBlock) :
    (blocksToList bs).length = blocksLen bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

private theorem sum_blocksToList (bs : List PartBlock) :
    (blocksToList bs).sum = blocksSum bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [Nat.mul_comm b.mult b.part, ih]

private theorem mem_blocksToList_iff {bs : List PartBlock} {x : ℕ} :
    x ∈ blocksToList bs ↔ ∃ b ∈ bs, 0 < b.mult ∧ x = b.part := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [blocksToList_cons, List.mem_append, List.mem_replicate, List.mem_cons, ih]
    constructor
    · rintro (⟨hne, rfl⟩ | ⟨b', hb', hm, rfl⟩)
      · exact ⟨b, Or.inl rfl, Nat.pos_of_ne_zero hne, rfl⟩
      · exact ⟨b', Or.inr hb', hm, rfl⟩
    · rintro ⟨b', rfl | hb', hm, rfl⟩
      · exact Or.inl ⟨hm.ne', rfl⟩
      · exact Or.inr ⟨b', hb', hm, rfl⟩

private theorem pairwise_ge_blocksToList_of_forall {bs : List PartBlock}
    (hstep : ∀ i (hi : i + 1 < bs.length), bs[i + 1].part ≤ bs[i].part) :
    (blocksToList bs).Pairwise (· ≥ ·) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [blocksToList_cons, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr (le_refl _)), ih fun i hi ↦ ?_, ?_⟩
    · simpa using hstep (i + 1) (Nat.succ_lt_succ hi)
    · intro x hx y hy
      rw [List.mem_replicate] at hx
      obtain ⟨b', hb', hm, rfl⟩ := mem_blocksToList_iff.mp hy
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb'
      rw [hx.2]
      clear hb' hm hy
      induction j with
      | zero => simpa using hstep 0 (Nat.succ_lt_succ hj)
      | succ j ihj =>
        exact le_trans (by simpa using hstep (j + 1) (Nat.succ_lt_succ hj))
          (ihj (Nat.lt_of_succ_lt hj))

/-- Validity predicate for a block list representing an integer partition of $n$: all active parts
are positive, the flattened row-length list is weakly decreasing, and the parts sum to $n$. -/
structure ValidBlocks (n : ℕ) (bs : List PartBlock) : Prop where
  /-- Every block with positive multiplicity has positive part size. -/
  pos : ∀ b ∈ bs, 0 < b.mult → 0 < b.part
  /-- The flattened sequence of parts is weakly decreasing. -/
  sorted : (blocksToList bs).Pairwise (· ≥ ·)
  /-- The sum of all parts equals $n$. -/
  sum_eq : blocksSum bs = n

/-- Convenient constructor for `ValidBlocks` from adjacent part inequalities. -/
theorem validBlocks_of_adjacent {n : ℕ} (bs : List PartBlock)
    (hpos : ∀ b ∈ bs, 0 < b.mult → 0 < b.part)
    (hstep : ∀ i (hi : i + 1 < bs.length), bs[i + 1].part ≤ bs[i].part)
    (hsum : blocksSum bs = n) : ValidBlocks n bs :=
  ⟨hpos, pairwise_ge_blocksToList_of_forall hstep, hsum⟩

/-- Construct the `n.Partition` associated to a valid block list `bs`. -/
@[expose, nolint defsWithUnderscore]
def partitionOfBlocks {n : ℕ} (bs : List PartBlock) (h : ValidBlocks n bs) : n.Partition :=
  Nat.Partition.ofSums n ((blocksToList bs : Multiset ℕ))
    (by rw [Multiset.sum_coe, sum_blocksToList, h.sum_eq])

private theorem parts_partitionOfBlocks {n : ℕ} (bs : List PartBlock) (h : ValidBlocks n bs) :
    (partitionOfBlocks bs h).parts = (blocksToList bs : Multiset ℕ) := by
  simp only [partitionOfBlocks, Nat.Partition.ofSums_parts]
  refine Multiset.filter_eq_self.mpr fun x hx ↦ ?_
  rw [Multiset.mem_coe, mem_blocksToList_iff] at hx
  obtain ⟨b, hb, hm, rfl⟩ := hx
  exact (h.pos b hb hm).ne'

private theorem rowLens_partitionOfBlocks {n : ℕ} (bs : List PartBlock) (h : ValidBlocks n bs) :
    (YoungDiagram.ofPartition (partitionOfBlocks bs h)).rowLens = blocksToList bs := by
  rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, parts_partitionOfBlocks,
    Multiset.coe_sort]
  exact List.mergeSort_eq_self (· ≥ ·) h.sorted

private theorem single_block_content_sum (μ t s : ℕ) :
    (∑ j ∈ Finset.range t, (μ : ℤ) * ((μ : ℤ) - 2 * ((s + j : ℕ) : ℤ) - 1)) =
      (t : ℤ) * (μ : ℤ) * ((μ : ℤ) - 2 * (s : ℤ) - (t : ℤ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_range_getElem_eq_blockContentTwoSum (bs : List PartBlock) (s : ℕ) :
    (∑ i ∈ Finset.range (blocksToList bs).length,
      ((blocksToList bs)[i]! : ℤ) *
        (((blocksToList bs)[i]! : ℤ) - 2 * ((s + i : ℕ) : ℤ) - 1)) =
      blockContentTwoSum bs s := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih =>
    rw [blocksToList_cons, List.length_append, List.length_replicate,
      Finset.sum_range_add, blockContentTwoSum_cons]
    congr 1
    · have h1 : ∀ j ∈ Finset.range b.mult,
          ((List.replicate b.mult b.part ++ blocksToList bs)[j]! : ℤ) *
            (((List.replicate b.mult b.part ++ blocksToList bs)[j]! : ℤ) -
              2 * ((s + j : ℕ) : ℤ) - 1) =
          (b.part : ℤ) * ((b.part : ℤ) - 2 * ((s + j : ℕ) : ℤ) - 1) := by
        intro j hj
        have hlt : j < (List.replicate b.mult b.part).length := by
          simpa using Finset.mem_range.mp hj
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hlt,
          List.getElem?_replicate]
        simp [Finset.mem_range.mp hj]
      rw [Finset.sum_congr rfl h1, single_block_content_sum]
    · have h2 : ∀ j ∈ Finset.range (blocksToList bs).length,
          ((List.replicate b.mult b.part ++ blocksToList bs)[b.mult + j]! : ℤ) *
            (((List.replicate b.mult b.part ++ blocksToList bs)[b.mult + j]! : ℤ) -
              2 * ((s + (b.mult + j) : ℕ) : ℤ) - 1) =
          ((blocksToList bs)[j]! : ℤ) *
            (((blocksToList bs)[j]! : ℤ) - 2 * (((s + b.mult) + j : ℕ) : ℤ) - 1) := by
        intro j _
        have hle : (List.replicate b.mult b.part).length ≤ b.mult + j := by simp
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right hle]
        simp [Nat.add_assoc]
      rw [Finset.sum_congr rfl h2, ih (s + b.mult)]

/-- **Closed block-sum formula for $2\rho_\lambda$**: for any valid block list `bs`, twice the
total content of `partitionOfBlocks bs h` equals `blockContentTwoSum bs 0`. -/
theorem two_mul_totalContent_partitionOfBlocks {n : ℕ} (bs : List PartBlock)
    (h : ValidBlocks n bs) :
    2 * (partitionOfBlocks bs h).totalContent = blockContentTwoSum bs 0 := by
  rw [two_mul_totalContent_eq_sum_rowLen]
  have hrl := rowLens_partitionOfBlocks bs h
  have hcol : (YoungDiagram.ofPartition (partitionOfBlocks bs h)).colLen 0 =
      (blocksToList bs).length := by
    rw [← YoungDiagram.length_rowLens, hrl]
  rw [hcol, ← sum_range_getElem_eq_blockContentTwoSum bs 0]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hil : i < (YoungDiagram.ofPartition (partitionOfBlocks bs h)).rowLens.length := by
    rw [hrl]; exact Finset.mem_range.mp hi
  have hrow : (YoungDiagram.ofPartition (partitionOfBlocks bs h)).rowLen i =
      (blocksToList bs)[i]! := by
    rw [← YoungDiagram.get_rowLens (h := hil)]
    have hi' : i < (blocksToList bs).length := by rwa [hrl] at hil
    simp [hrl, hi']
  rw [hrow]
  simp

/-- If `bs` is a valid block list for $n$ with `blockContentTwoSum bs 0 = 2 * k`, then $k$ is an
eigenvalue of $\mathrm{Cay}(S_n, T_n)$. -/
theorem isEigenvalue_of_blocks {n : ℕ} (bs : List PartBlock) (h : ValidBlocks n bs) {k : ℤ}
    (hk : blockContentTwoSum bs 0 = 2 * k) : isEigenvalue n k := by
  refine isEigenvalue_of_partition_eq (partitionOfBlocks bs h) ?_
  have h2 := two_mul_totalContent_partitionOfBlocks bs h
  linarith

/-- First-row bound for `partitionOfBlocks`: if every active block has `b.part ≤ M`, then the
first row of `YoungDiagram.ofPartition (partitionOfBlocks bs h)` has length at most `M`. -/
theorem rowLen_zero_partitionOfBlocks_le {n : ℕ} (bs : List PartBlock) (h : ValidBlocks n bs)
    {M : ℕ} (hM : ∀ b ∈ bs, 0 < b.mult → b.part ≤ M) :
    (YoungDiagram.ofPartition (partitionOfBlocks bs h)).rowLen 0 ≤ M := by
  have hrl := rowLens_partitionOfBlocks bs h
  set D := YoungDiagram.ofPartition (partitionOfBlocks bs h)
  rcases Nat.eq_zero_or_pos (D.colLen 0) with hc | hc
  · have hr0 : D.rowLen 0 = 0 := by
      by_contra hne
      have hmem : (0, 0) ∈ D := D.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      exact absurd (D.mem_iff_lt_colLen.mp hmem) (by omega)
    rw [hr0]
    exact Nat.zero_le M
  · have hil : 0 < D.rowLens.length := by simpa using hc
    have hmem : D.rowLen 0 ∈ blocksToList bs := by
      rw [← hrl, ← YoungDiagram.get_rowLens (h := hil)]
      exact List.getElem_mem hil
    obtain ⟨b, hb, hm, heq⟩ := mem_blocksToList_iff.mp hmem
    rw [heq]
    exact hM b hb hm

/-- Column-height bound for `partitionOfBlocks`: the number of rows `colLen 0` equals
`blocksLen bs`. -/
theorem colLen_zero_partitionOfBlocks_eq {n : ℕ} (bs : List PartBlock) (h : ValidBlocks n bs) :
    (YoungDiagram.ofPartition (partitionOfBlocks bs h)).colLen 0 = blocksLen bs := by
  rw [← YoungDiagram.length_rowLens, rowLens_partitionOfBlocks bs h, length_blocksToList]

/-- Combined bounded-partition existence from a valid block list: produces `lam : n.Partition`
with `lam.totalContent = k`, first row `≤ M`, and column height `≤ M`. -/
theorem exists_partition_bounded_of_blocks {n : ℕ} (bs : List PartBlock) (h : ValidBlocks n bs)
    {k : ℤ} (hk : blockContentTwoSum bs 0 = 2 * k) {M : ℕ}
    (hpart : ∀ b ∈ bs, 0 < b.mult → b.part ≤ M) (hlen : blocksLen bs ≤ M) :
    ∃ lam : n.Partition,
      lam.totalContent = k ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ M ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ M := by
  refine ⟨partitionOfBlocks bs h, ?_, rowLen_zero_partitionOfBlocks_le bs h hpart, ?_⟩
  · have h2 := two_mul_totalContent_partitionOfBlocks bs h
    linarith
  · rw [colLen_zero_partitionOfBlocks_eq]
    exact hlen

/-! ### 3. Spectral Integrality, Extreme Bounds, and Figure 1 Tableau Example -/

/-- $\binom{n}{2}$ is an eigenvalue of $\mathrm{Cay}(S_n, T_n)$ (realized by the trivial
one-row partition $(n) \vdash n$). -/
theorem isEigenvalue_choose_two (n : ℕ) : isEigenvalue n (n.choose 2 : ℤ) :=
  isEigenvalue_of_partition_eq (Nat.Partition.indiscrete n)
    (Nat.Partition.totalContent_indiscrete n)

private theorem totalContent_le_choose_two {n : ℕ} (lam : n.Partition) :
    lam.totalContent ≤ (n.choose 2 : ℤ) := by
  have htwo_c : 2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    have hmul : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hz := congrArg (Nat.cast : ℕ → ℤ) hmul
      push_cast [Nat.cast_sub hn1] at hz
      exact hz
  set D := YoungDiagram.ofPartition lam
  have hcard : ∑ i ∈ Finset.range (D.colLen 0), D.rowLen i = n :=
    (D.card_eq_sum_range_rowLen (le_refl _)).symm.trans (YoungDiagram.card_ofPartition lam)
  have h2 := two_mul_totalContent_eq_sum_rowLen lam
  have hle :
      (∑ i ∈ Finset.range (D.colLen 0),
        (D.rowLen i : ℤ) * ((D.rowLen i : ℤ) - 2 * (i : ℤ) - 1)) ≤
      (∑ i ∈ Finset.range (D.colLen 0), (D.rowLen i : ℤ) * ((n : ℤ) - 1)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hri_le : D.rowLen i ≤ n := by
      rw [← hcard]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    exact mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _)
  rw [← Finset.sum_mul] at hle
  have hcardZ : (∑ i ∈ Finset.range (D.colLen 0), (D.rowLen i : ℤ)) = (n : ℤ) := by
    exact_mod_cast hcard
  rw [hcardZ] at hle
  linarith

/-- Every integer eigenvalue $k$ of $\mathrm{Cay}(S_n, T_n)$ lies in
$\bigl[-\binom{n}{2}, \binom{n}{2}\bigr]$. -/
theorem abs_le_choose_two_of_isEigenvalue {n : ℕ} {k : ℤ} (h : isEigenvalue n k) :
    -(n.choose 2 : ℤ) ≤ k ∧ k ≤ (n.choose 2 : ℤ) := by
  obtain ⟨lam, rfl⟩ := (isEigenvalue_iff_exists_partition n k).mp h
  refine ⟨?_, totalContent_le_choose_two lam⟩
  have hc := totalContent_le_choose_two lam.conjugate
  rw [Nat.Partition.totalContent_conjugate] at hc
  linarith

/-- **Integrality and interval bound for all real eigenvalues of $\mathrm{Cay}(S_n, T_n)$**
(Section 1, lines 105–107): every $\theta \in \mathrm{Spec}(\mathrm{Cay}(S_n, T_n))$ is an integer
$k \in \bigl[-\binom{n}{2}, \binom{n}{2}\bigr]$. -/
theorem exists_int_eq_of_mem_spectrumMultiset (n : ℕ) {θ : ℝ}
    (h : θ ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset) :
    ∃ k : ℤ, (k : ℝ) = θ ∧ -(n.choose 2 : ℤ) ≤ k ∧ k ≤ (n.choose 2 : ℤ) := by
  obtain ⟨k, rfl⟩ := SimpleGraph.exists_int_eq_of_mem_spectrumMultiset_transpositionGraph n h
  exact ⟨k, rfl, abs_le_choose_two_of_isEigenvalue h⟩

/-- **Figure 1 generalized-tableau example** (lines 176–189): for the
partition $\lambda = (4, 3, 1) \vdash 8$, summing the arms and legs gives
$(1 + 2 + 3) + (-1 - 2) + 1 = 4 = \rho_\lambda$, which is an eigenvalue of
$\mathrm{Cay}(S_8, T_8)$. -/
theorem figure1_tableau_example :
    ((1 + 2 + 3 : ℤ) + (-1 - 2) + 1 = 4) ∧
    (∃ hv : ValidBlocks 8 [⟨4, 1⟩, ⟨3, 1⟩, ⟨1, 1⟩],
      (partitionOfBlocks [⟨4, 1⟩, ⟨3, 1⟩, ⟨1, 1⟩] hv).totalContent = 4) ∧
    isEigenvalue 8 4 := by
  have hv : ValidBlocks 8 [⟨4, 1⟩, ⟨3, 1⟩, ⟨1, 1⟩] := by
    refine validBlocks_of_adjacent _ ?_ ?_ (by simp)
    · rintro b hb _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> decide
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      rcases i with _ | _ | i
      · simp
      · simp
      · omega
  have h2 := two_mul_totalContent_partitionOfBlocks _ hv
  have hc : blockContentTwoSum [⟨4, 1⟩, ⟨3, 1⟩, ⟨1, 1⟩] 0 = 8 := by simp
  have htot : (partitionOfBlocks [⟨4, 1⟩, ⟨3, 1⟩, ⟨1, 1⟩] hv).totalContent = 4 := by linarith
  exact ⟨by decide, ⟨hv, htot⟩, isEigenvalue_of_partition_eq _ htot⟩

end Papers.arxiv_2506_14419
