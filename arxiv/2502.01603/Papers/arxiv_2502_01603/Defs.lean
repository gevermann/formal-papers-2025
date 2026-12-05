module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. C. Papadopoulos, "Southwest
   Tree: A Low-Memory Data Structure for Partial Accumulations by Non-Commutative Invertible
   Operations", arXiv:2502.01603, https://arxiv.org/abs/2502.01603. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.PrefixSums.Spec
public import CslibFrontier.DataStructure.StateTransition
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Data.List.GetD

/-!
# Southwest Tree: Definitions, Geometry, and Operations

This module formalizes the mathematical definitions, tree geometry, representation invariant, and
core operations of the Southwest Tree from Nicholas J. C. Papadopoulos,
*Southwest Tree: A Low-Memory Data Structure for Partial Accumulations by Non-Commutative
Invertible Operations* (`arXiv:2502.01603`, Sections 1, 3, and 4).

## Main definitions

* `Papers.arxiv_2502_01603.partialSumsStep` and `partialSumsSpec`: the Partial Sums problem
  (Definition 1, `main.tex:96-102`) generalized to any non-commutative `[AddMonoid α]`, reusing
  `Cslib.DataStructure.PrefixSums.addAt`, `Op`, `Op.Result`, and `StateTransitionSpec.ofFn`.
* `Papers.arxiv_2502_01603.treeHeight`, `rootLeft`, `rootIndex1`, `rootIndex0`, `nodeHeight`,
  `leftChild1`, `rightChild1`, `isPhantom1`, `phantomCount`: Southwest Tree indexing and
  tree-size-independent parent/child geometry (Section 3, Eqs. (1)–(2), `main.tex:181-229`).
* `Papers.arxiv_2502_01603.SouthwestTree`: in-place array-backed Southwest Tree carrier of exact
  length `N` (zero auxiliary array elements).
* `Papers.arxiv_2502_01603.sliceSum` and `SouthwestTree.Valid`: the node-value invariant
  `A[i] = ∑_{j = i - 2^{h_i} + 2}^i I[j]` preserving non-commutative operand order
  (Lemma 2 / `lem:arr-val`, `main.tex:259-261`).
* `Papers.arxiv_2502_01603.combineChildren`, `buildRec`, `build`, `getChild`, `accRec`,
  `accumulate0`, `accumulate`, `invertChildren`, `updateRec`, `update0`, `update`: faithful
  formalisations of Listings 1–4 (`main.tex:237-252`, `319-321`, `337-344`, `420-433`).

## Main results

* `Papers.arxiv_2502_01603.nodeHeight_mersenne`, `nodeHeight_shift`, `nodeHeight_leftChild1`,
  `nodeHeight_rightChild1`, `leftChild1_lt_rightChild1`, `rightChild1_lt_self`: exact properties
  of the tree-size-independent node height and Southwest ordering (Section 3.1, `main.tex:183-200`).
* `Papers.arxiv_2502_01603.ValidSubtree`: invariant characterizing every subtree `(base, h)`
  reachable from the root, establishing tree-size-independent heights and children.
* `Papers.arxiv_2502_01603.SouthwestTree.Valid.unique` and `Valid.node_equation`: uniqueness of
  the Southwest Tree array representation and Eq. (3) (`eq:node-values`, `main.tex:207`).
* `Papers.arxiv_2502_01603.build_size`, `update0_size`, `update_size`: exact in-place array size
  preservation (Section 5.2, `main.tex:488-491`).
-/

public section

namespace Papers.arxiv_2502_01603

open Cslib.DataStructure
open Cslib.DataStructure.PrefixSums

/-! ## Section 1: Non-Commutative Partial Sums Specification -/

/-- Pure transition function for the Partial Sums problem (Definition 1, `main.tex:96-102`) over
any (possibly non-commutative) additive monoid `α`:
* `.add pos δ` increments the `0`-based entry `pos` on the right (`I[pos] := I[pos] + δ`) via
  `Cslib.DataStructure.PrefixSums.addAt`;
* `.sum len` returns the ordered prefix sum `(s.take len).sum` of the first `len` entries. -/
@[expose] def partialSumsStep {α : Type} [AddMonoid α] (s : List α) :
    (o : Op α) → List α × o.Result α
  | .add pos δ => (addAt s pos δ, ())
  | .sum len => (s, (s.take len).sum)

/-- State-transition specification of the non-commutative Partial Sums problem
(Definition 1, `main.tex:96-102`), built directly on `Cslib.DataStructure.StateTransitionSpec.ofFn`
and `Cslib.DataStructure.PrefixSums.Op`. -/
abbrev partialSumsSpec (α : Type) [AddMonoid α] : StateTransitionSpec :=
  StateTransitionSpec.ofFn (State := List α) (Op := Op α) (Result := Op.Result α) partialSumsStep

/-- Every operation in `partialSumsSpec` preserves the length of the underlying list. -/
@[simp]
theorem length_partialSumsStep {α : Type} [AddMonoid α] (s : List α) (o : Op α) :
    ((partialSumsSpec α).stepFn s o).1.length = s.length := by
  cases o with
  | add pos δ => exact length_addAt s pos δ
  | sum len => rfl

/-! ## Section 3: Southwest Tree Geometry and Indexing -/

/-- Height of the Southwest Tree for an array of `n` elements: `⌊log₂ n⌋ + 1` for `n ≥ 1`, and
`0` for `n = 0` (Sections 3.3 and 5.1.1, `main.tex:222, 476`). -/
@[expose] def treeHeight (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.log 2 n + 1

/-- Difference `root_left = 2 ^ ⌊log₂ n⌋` between the root index and its left child index
(Listing 1, `main.tex:238`). -/
@[expose] def rootLeft (n : ℕ) : ℕ :=
  if n = 0 then 0 else 2 ^ Nat.log 2 n

/-- `1`-based root index `2 ^ (⌊log₂ n⌋ + 1) - 1` of the Southwest Tree for `n` elements
(Section 3.3, `main.tex:222`). -/
@[expose] def rootIndex1 (n : ℕ) : ℕ :=
  2 ^ treeHeight n - 1

/-- `0`-based root index `2 ^ (⌊log₂ n⌋ + 1) - 2` used in code implementations
(Listing 1, `main.tex:239`). -/
@[expose] def rootIndex0 (n : ℕ) : ℕ :=
  2 ^ treeHeight n - 2

/-- Number of phantom nodes traversed by a Southwest Tree of `n` elements
(Section 5.1.2, `main.tex:482-484`). -/
@[expose] def phantomCount (n : ℕ) : ℕ :=
  rootIndex1 n - n

/-- Predicate asserting that `1`-based index `i` is a phantom node of a Southwest Tree of `n`
elements (`n < i ≤ rootIndex1 n`, Section 3.3, `main.tex:228`). -/
def isPhantom1 (n i : ℕ) : Prop :=
  n < i ∧ i ≤ rootIndex1 n

/-- Characterization of `isPhantom1`. -/
theorem isPhantom1_iff (n i : ℕ) : isPhantom1 n i ↔ n < i ∧ i ≤ rootIndex1 n :=
  Iff.rfl

@[simp]
theorem treeHeight_zero : treeHeight 0 = 0 := rfl

@[simp]
theorem rootIndex1_zero : rootIndex1 0 = 0 := rfl

/-- Explicit power-of-two formula for `rootIndex1 n`. -/
theorem rootIndex1_eq_two_pow_sub_one (n : ℕ) : rootIndex1 n = 2 ^ treeHeight n - 1 := rfl

/-- Explicit power-of-two formula for `rootIndex0 n`. -/
theorem rootIndex0_eq_two_pow_sub_two (n : ℕ) : rootIndex0 n = 2 ^ treeHeight n - 2 := rfl

/-- Explicit difference formula for `phantomCount n`. -/
theorem phantomCount_eq_sub (n : ℕ) : phantomCount n = rootIndex1 n - n := rfl

theorem treeHeight_of_pos {n : ℕ} (hn : 0 < n) : treeHeight n = Nat.log 2 n + 1 := by
  simp [treeHeight, Nat.ne_of_gt hn]

theorem treeHeight_pos {n : ℕ} (hn : 0 < n) : 1 ≤ treeHeight n := by
  rw [treeHeight_of_pos hn]
  omega

theorem rootLeft_of_pos {n : ℕ} (hn : 0 < n) : rootLeft n = 2 ^ Nat.log 2 n := by
  simp [rootLeft, Nat.ne_of_gt hn]

theorem two_pow_treeHeight_sub_one_eq_rootLeft {n : ℕ} (hn : 0 < n) :
    2 ^ (treeHeight n - 1) = rootLeft n := by
  rw [treeHeight_of_pos hn, rootLeft_of_pos hn, Nat.add_sub_cancel]

/-- Relationship `(root_left << 1) - 1 = rootIndex1 n` (`main.tex:232`). -/
theorem rootIndex1_eq_two_mul_rootLeft_sub_one {n : ℕ} (hn : 0 < n) :
    rootIndex1 n = 2 * rootLeft n - 1 := by
  rw [rootIndex1, treeHeight_of_pos hn, rootLeft_of_pos hn, pow_succ']

/-- Relationship `(root_left << 1) - 2 = rootIndex0 n` (`main.tex:239`). -/
theorem rootIndex0_eq_two_mul_rootLeft_sub_two {n : ℕ} (hn : 0 < n) :
    rootIndex0 n = 2 * rootLeft n - 2 := by
  rw [rootIndex0, treeHeight_of_pos hn, rootLeft_of_pos hn, pow_succ']

/-- Every array length `n` fits within the `1`-based root index `rootIndex1 n`. -/
theorem le_rootIndex1 (n : ℕ) : n ≤ rootIndex1 n := by
  by_cases hn : n = 0
  · subst hn; simp [rootIndex1]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    rw [rootIndex1, treeHeight_of_pos hpos]
    omega

/-- `rootIndex0 n + 1 = rootIndex1 n` for every nonempty array (`n > 0`). -/
theorem rootIndex0_add_one {n : ℕ} (hn : 0 < n) : rootIndex0 n + 1 = rootIndex1 n := by
  have h1 : 1 ≤ treeHeight n := treeHeight_pos hn
  have h2 : 2 ≤ 2 ^ treeHeight n := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) h1
  rw [rootIndex0, rootIndex1]
  omega

/-- Canonical tree-size-independent height `h_i` of the node at `1`-based index `i`
(`0` for the sentinel `i = 0`, and `≥ 1` for all `i ≥ 1`).

Because the perfect Southwest Tree of height `h` embeds as the left subtree of the tree of height
`h + 1`, every positive node index `i` has a unique height determined by greedy subtraction of
Mersenne numbers `2 ^ k - 1` (Section 3.1, `main.tex:186-200`). -/
@[expose] def nodeHeight (i : ℕ) : ℕ :=
  if h : i = 0 then 0
  else
    let k := Nat.log 2 (i + 1)
    if i = 2 ^ k - 1 then k
    else nodeHeight (i - (2 ^ k - 1))
termination_by i
decreasing_by
  have hk : 1 ≤ Nat.log 2 (i + 1) :=
    Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ i + 1)
  have hpow : 2 ≤ 2 ^ Nat.log 2 (i + 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  omega

@[simp]
theorem nodeHeight_zero : nodeHeight 0 = 0 := by
  rw [nodeHeight]
  simp

/-- The Mersenne index `2 ^ k - 1` (`k ≥ 1`) is the root of the subtree of height `k`. -/
theorem nodeHeight_mersenne {k : ℕ} (hk : 1 ≤ k) : nodeHeight (2 ^ k - 1) = k := by
  have hpow : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hne : 2 ^ k - 1 ≠ 0 := by omega
  have hlog : Nat.log 2 (2 ^ k - 1 + 1) = k := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ k), Nat.log_pow (by decide : 1 < 2)]
  rw [nodeHeight]
  simp [hne, hlog]

@[simp]
theorem nodeHeight_one : nodeHeight 1 = 1 := by
  simpa using nodeHeight_mersenne (k := 1) le_rfl

/-- Right-subtree shift invariance of `nodeHeight`: adding `2 ^ k - 1` to any `1 ≤ j ≤ 2 ^ k - 1`
preserves the node height. -/
theorem nodeHeight_shift {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 ^ k - 1) :
    nodeHeight ((2 ^ k - 1) + j) = nodeHeight j := by
  have hpow : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hne : (2 ^ k - 1) + j ≠ 0 := by omega
  have hge : 2 ^ k ≤ (2 ^ k - 1) + j + 1 := by omega
  have hlt : (2 ^ k - 1) + j + 1 < 2 ^ (k + 1) := by
    rw [pow_succ']
    omega
  have hlog : Nat.log 2 ((2 ^ k - 1) + j + 1) = k := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt)
    · exact Nat.le_log_of_pow_le (by decide) hge
  rw [nodeHeight]
  simp only [hne, ↓reduceDIte, hlog]
  have hj0 : j ≠ 0 := by omega
  simp [hj0]

/-- Every index with positive `nodeHeight` is positive (`1 ≤ i`). -/
theorem pos_of_nodeHeight_pos {i : ℕ} (hh : 1 ≤ nodeHeight i) : 1 ≤ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp at hh
  · exact hpos

/-- Every positive index `i ≥ 1` has `nodeHeight i ≥ 1`. -/
theorem nodeHeight_pos : ∀ {i : ℕ}, 1 ≤ i → 1 ≤ nodeHeight i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hne : i ≠ 0 := by omega
    have hk : 1 ≤ Nat.log 2 (i + 1) :=
      Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ i + 1)
    have hpow : 2 ≤ 2 ^ Nat.log 2 (i + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have hpow_le : 2 ^ Nat.log 2 (i + 1) ≤ i + 1 := Nat.pow_log_le_self 2 (by omega)
    rw [nodeHeight]
    simp only [hne, ↓reduceDIte]
    split_ifs with heq
    · exact hk
    · have hsub_pos : 1 ≤ i - (2 ^ Nat.log 2 (i + 1) - 1) := by omega
      have hsub_lt : i - (2 ^ Nat.log 2 (i + 1) - 1) < i := by omega
      exact ih _ hsub_lt hsub_pos

/-- For every positive index `i`, the subtree size `2 ^ nodeHeight i - 1` is at most `i`,
guaranteeing that the leftmost leaf `i - 2 ^ h_i + 2` is at least `1` (zero underflow). -/
theorem two_pow_nodeHeight_sub_one_le : ∀ {i : ℕ}, 1 ≤ i → 2 ^ nodeHeight i - 1 ≤ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hne : i ≠ 0 := by omega
    have hk : 1 ≤ Nat.log 2 (i + 1) :=
      Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ i + 1)
    have hpow : 2 ≤ 2 ^ Nat.log 2 (i + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have hpow_le : 2 ^ Nat.log 2 (i + 1) ≤ i + 1 := Nat.pow_log_le_self 2 (by omega)
    rw [nodeHeight]
    simp only [hne, ↓reduceDIte]
    split_ifs with heq
    · omega
    · have hsub_pos : 1 ≤ i - (2 ^ Nat.log 2 (i + 1) - 1) := by omega
      have hsub_lt : i - (2 ^ Nat.log 2 (i + 1) - 1) < i := by omega
      have hrec := ih _ hsub_lt hsub_pos
      omega

/-- Left child of `1`-based node `i`: `left_child(i) = i - 2 ^ (h_i - 1)`
(Eq. (1) / `eq:left-child`, `main.tex:188`). -/
@[expose] def leftChild1 (i : ℕ) : ℕ :=
  i - 2 ^ (nodeHeight i - 1)

/-- Explicit index formula for `leftChild1 i` (Eq. (1), `main.tex:188`). -/
theorem leftChild1_eq_sub (i : ℕ) : leftChild1 i = i - 2 ^ (nodeHeight i - 1) := rfl

/-- Right child of `1`-based node `i`: `right_child(i) = i - 1`
(Eq. (2) / `eq:right-child`, `main.tex:189`). -/
@[expose] def rightChild1 (i : ℕ) : ℕ :=
  i - 1

/-- Explicit index formula for `rightChild1 i` (Eq. (2), `main.tex:189`). -/
theorem rightChild1_eq_sub (i : ℕ) : rightChild1 i = i - 1 := rfl

/-- Leftmost `1`-based leaf index `i - 2 ^ h_i + 2` of the subtree rooted at `1`-based index `i`
(Lemma 2 / `lem:arr-val`, `main.tex:260`). -/
@[expose] def leftmostLeaf1 (i : ℕ) : ℕ :=
  i + 2 - 2 ^ nodeHeight i

/-- Southwest ordering: for any internal node (`nodeHeight i ≥ 2`), its left child index is
strictly less than its right child index (Section 3.1, `main.tex:184-189`). -/
theorem leftChild1_lt_rightChild1 {i : ℕ} (hi : 2 ≤ nodeHeight i) :
    leftChild1 i < rightChild1 i := by
  have hi_pos : 1 ≤ i := by
    by_contra h
    have hi0 : i = 0 := by omega
    subst hi0
    simp at hi
  have hle := two_pow_nodeHeight_sub_one_le hi_pos
  have h1 : 2 ≤ 2 ^ (nodeHeight i - 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ nodeHeight i - 1)
  have h2 : 2 ^ nodeHeight i = 2 * 2 ^ (nodeHeight i - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ nodeHeight i), pow_succ']
  rw [leftChild1, rightChild1]
  omega

/-- Southwest ordering: for any positive node `i`, its right child index is strictly less than `i`
(Section 3.1, `main.tex:184-189`). -/
theorem rightChild1_lt_self {i : ℕ} (hi : 1 ≤ i) : rightChild1 i < i := by
  rw [rightChild1]
  omega

/-- Height of the left child of an internal node (`nodeHeight i ≥ 2`) is `nodeHeight i - 1`. -/
theorem nodeHeight_leftChild1 : ∀ {i : ℕ}, 2 ≤ nodeHeight i →
    nodeHeight (leftChild1 i) = nodeHeight i - 1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hh
    have hne : i ≠ 0 := by
      intro h0; subst h0; simp at hh
    set k := Nat.log 2 (i + 1)
    have hk : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ i + 1)
    have hpow : 2 ≤ 2 ^ k := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have hpow_le : 2 ^ k ≤ i + 1 := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : i + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (i + 1)
    by_cases heq : i = 2 ^ k - 1
    · have hhi : nodeHeight i = k := by rw [heq]; exact nodeHeight_mersenne hk
      have hlc : leftChild1 i = 2 ^ (k - 1) - 1 := by
        rw [leftChild1, hhi, heq]
        have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
        omega
      rw [hlc, hhi, nodeHeight_mersenne (by omega : 1 ≤ k - 1)]
    · set j := i - (2 ^ k - 1)
      have hj1 : 1 ≤ j := by omega
      have hj2 : j ≤ 2 ^ k - 1 := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
        omega
      have hi_eq : i = (2 ^ k - 1) + j := by omega
      have hhi : nodeHeight i = nodeHeight j := by
        rw [hi_eq]; exact nodeHeight_shift hk hj1 hj2
      have hhj : 2 ≤ nodeHeight j := by omega
      have hj_lt : j < i := by omega
      have hj_le := two_pow_nodeHeight_sub_one_le hj1
      have hpow_j : 2 ≤ 2 ^ (nodeHeight j - 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ nodeHeight j - 1)
      have h2_j : 2 ^ nodeHeight j = 2 * 2 ^ (nodeHeight j - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ nodeHeight j), pow_succ']
      have hlc_j_pos : 1 ≤ leftChild1 j := by
        rw [leftChild1]; omega
      have hlc_j_le : leftChild1 j ≤ 2 ^ k - 1 := by
        rw [leftChild1]; omega
      have hlc_eq : leftChild1 i = (2 ^ k - 1) + leftChild1 j := by
        rw [leftChild1, leftChild1, hhi, hi_eq]; omega
      rw [hlc_eq, nodeHeight_shift hk hlc_j_pos hlc_j_le, ih j hj_lt hhj, hhi]

/-- Height of the right child of an internal node (`nodeHeight i ≥ 2`) is `nodeHeight i - 1`. -/
theorem nodeHeight_rightChild1 : ∀ {i : ℕ}, 2 ≤ nodeHeight i →
    nodeHeight (rightChild1 i) = nodeHeight i - 1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hh
    have hne : i ≠ 0 := by
      intro h0; subst h0; simp at hh
    set k := Nat.log 2 (i + 1)
    have hk : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ i + 1)
    have hpow : 2 ≤ 2 ^ k := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have hpow_le : 2 ^ k ≤ i + 1 := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : i + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (i + 1)
    by_cases heq : i = 2 ^ k - 1
    · have hhi : nodeHeight i = k := by rw [heq]; exact nodeHeight_mersenne hk
      have hrc : rightChild1 i = (2 ^ (k - 1) - 1) + (2 ^ (k - 1) - 1) := by
        rw [rightChild1, heq]
        have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
        have h3 : 2 ≤ 2 ^ (k - 1) := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k - 1)
        omega
      have hpos : 1 ≤ 2 ^ (k - 1) - 1 := by
        have h3 : 2 ≤ 2 ^ (k - 1) := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k - 1)
        omega
      rw [hrc, hhi, nodeHeight_shift (by omega : 1 ≤ k - 1) hpos le_rfl,
        nodeHeight_mersenne (by omega : 1 ≤ k - 1)]
    · set j := i - (2 ^ k - 1)
      have hj1 : 1 ≤ j := by omega
      have hj2 : j ≤ 2 ^ k - 1 := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
        omega
      have hi_eq : i = (2 ^ k - 1) + j := by omega
      have hhi : nodeHeight i = nodeHeight j := by
        rw [hi_eq]; exact nodeHeight_shift hk hj1 hj2
      have hhj : 2 ≤ nodeHeight j := by omega
      have hj_lt : j < i := by omega
      have hj_le := two_pow_nodeHeight_sub_one_le hj1
      have h2pow : 4 ≤ 2 ^ nodeHeight j := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hhj
      have hrc_j_pos : 1 ≤ rightChild1 j := by rw [rightChild1]; omega
      have hrc_j_le : rightChild1 j ≤ 2 ^ k - 1 := by rw [rightChild1]; omega
      have hrc_eq : rightChild1 i = (2 ^ k - 1) + rightChild1 j := by
        rw [rightChild1, rightChild1, hi_eq]
        omega
      rw [hrc_eq, nodeHeight_shift hk hrc_j_pos hrc_j_le, ih j hj_lt hhj, hhi]

/-! ## Subtree Height-Shift Invariant -/

/-- Structural invariant of a subtree of height `h` covering the `0`-based index block
`[base, base + 2 ^ h - 1)` (equivalently `1`-based indices `[base + 1, base + 2 ^ h - 1]`):
every offset `1 ≤ j ≤ 2 ^ h - 1` has the same `nodeHeight` at `base + j` as at `j`. -/
def ValidSubtree (base h : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 2 ^ h - 1 → nodeHeight (base + j) = nodeHeight j

/-- Characterization of `ValidSubtree`. -/
theorem validSubtree_iff (base h : ℕ) :
    ValidSubtree base h ↔ ∀ j : ℕ, 1 ≤ j → j ≤ 2 ^ h - 1 → nodeHeight (base + j) = nodeHeight j :=
  Iff.rfl

/-- The full root tree `(base = 0, h)` satisfies `ValidSubtree 0 h` for every height `h`. -/
theorem validSubtree_zero (h : ℕ) : ValidSubtree 0 h := by
  intro j _ _
  simp

/-- The root `1`-based index `base + (2 ^ h - 1)` of a valid subtree of height `h ≥ 1` has
`nodeHeight` equal to `h`. -/
theorem ValidSubtree.root_height {base h : ℕ} (hv : ValidSubtree base h) (hh : 1 ≤ h) :
    nodeHeight (base + (2 ^ h - 1)) = h := by
  have hpow : 2 ≤ 2 ^ h := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hh
  rw [hv (2 ^ h - 1) (by omega) le_rfl, nodeHeight_mersenne hh]

/-- The left child subtree `(base, h)` of a valid subtree `(base, h + 1)` is valid. -/
theorem ValidSubtree.left {base h : ℕ} (hv : ValidSubtree base (h + 1)) :
    ValidSubtree base h := by
  intro j hj1 hj2
  have hle : 2 ^ h ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ h)
  exact hv j hj1 (by omega)

/-- The right child subtree `(base + (2 ^ h - 1), h)` of a valid subtree `(base, h + 1)` (`h ≥ 1`)
is valid. -/
theorem ValidSubtree.right {base h : ℕ} (hv : ValidSubtree base (h + 1)) (hh : 1 ≤ h) :
    ValidSubtree (base + (2 ^ h - 1)) h := by
  intro j hj1 hj2
  have hpow : 2 ≤ 2 ^ h := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hh
  rw [Nat.add_assoc, hv ((2 ^ h - 1) + j) (by omega) (by omega), nodeHeight_shift hh hj1 hj2]

/-- Every node inside a valid subtree `(base, h)` has its entire `0`-based slice
`[i + 1 - 2 ^ nodeHeight i, i)` contained in `[base, base + 2 ^ h - 1)`. -/
theorem ValidSubtree.slice_lower_ge {base h i : ℕ} (hv : ValidSubtree base h)
    (hlo : base + 1 ≤ i) (hhi : i ≤ base + (2 ^ h - 1)) :
    base ≤ i + 1 - 2 ^ nodeHeight i := by
  set j := i - base
  have hj1 : 1 ≤ j := by omega
  have hj2 : j ≤ 2 ^ h - 1 := by omega
  have hi_eq : i = base + j := by omega
  have hh : nodeHeight i = nodeHeight j := by rw [hi_eq]; exact hv j hj1 hj2
  have hle := two_pow_nodeHeight_sub_one_le hj1
  rw [hh]
  omega

/-! ## Southwest Tree Carrier and Invariant -/

/-- Array-backed Southwest Tree storing `N` elements in place with zero auxiliary array storage
(Section 3 and Section 5.2, `main.tex:150-152, 490`). -/
@[ext]
structure SouthwestTree (α : Type*) where
  /-- In-place `0`-indexed storage array `A` representing the Southwest Tree of length `N`. -/
  data : Array α
  deriving DecidableEq, Repr

namespace SouthwestTree

/-- Number of stored elements `N = t.data.size` (no phantom nodes are stored in memory). -/
@[expose] def size {α : Type*} (t : SouthwestTree α) : ℕ :=
  t.data.size

@[simp]
theorem size_mk {α : Type*} (a : Array α) : (SouthwestTree.mk a).size = a.size := rfl

/-- Relationship between `t.size` and the underlying array size `t.data.size`. -/
theorem size_eq_data_size {α : Type*} (t : SouthwestTree α) : t.size = t.data.size := rfl

end SouthwestTree

/-- Ordered non-commutative slice sum `∑_{j = i - 2^{h_i} + 2}^i I[j]` for `1`-based node `i`,
represented as the `List.sum` of the `0`-based slice `[i + 1 - 2 ^ nodeHeight i, i)` of `I`
(Lemma 2 / `lem:arr-val`, `main.tex:260`). -/
@[expose] def sliceSum {α : Type*} [AddMonoid α] (I : List α) (i : ℕ) : α :=
  ((I.take i).drop (i + 1 - 2 ^ nodeHeight i)).sum

/-- Explicit slice-sum formula for `sliceSum I i`. -/
theorem sliceSum_eq_drop_take {α : Type*} [AddMonoid α] (I : List α) (i : ℕ) :
    sliceSum I i = ((I.take i).drop (i + 1 - 2 ^ nodeHeight i)).sum := rfl

/-- Representation invariant coupling a `SouthwestTree α` to its logical input list `I`:
`t.data` has the exact length `I.length`, and every `1`-based index `1 ≤ i ≤ t.data.size` stores
`sliceSum I i = ∑_{j = i - 2^{h_i} + 2}^i I[j]` in exact operand order
(Lemma 2 / `lem:arr-val`, `main.tex:259-261`). -/
def SouthwestTree.Valid {α : Type*} [AddMonoid α] (t : SouthwestTree α) (I : List α) : Prop :=
  t.data.size = I.length ∧
    ∀ (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ t.data.size),
      t.data[i - 1]'(by omega) = sliceSum I i

/-- Characterization of `SouthwestTree.Valid`. -/
theorem SouthwestTree.valid_iff {α : Type*} [AddMonoid α] (t : SouthwestTree α) (I : List α) :
    t.Valid I ↔ t.data.size = I.length ∧
      ∀ (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ t.data.size),
        t.data[i - 1]'(by omega) = sliceSum I i :=
  Iff.rfl

/-- Constructor for `SouthwestTree.Valid`. -/
theorem SouthwestTree.Valid.mk {α : Type*} [AddMonoid α] {t : SouthwestTree α} {I : List α}
    (hsz : t.data.size = I.length)
    (hval : ∀ (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ t.data.size),
      t.data[i - 1]'(by omega) = sliceSum I i) :
    t.Valid I :=
  ⟨hsz, hval⟩

/-- A valid Southwest Tree has the exact same array size as the initial sequence `I`. -/
theorem SouthwestTree.Valid.size_eq {α : Type*} [AddMonoid α] {t : SouthwestTree α} {I : List α}
    (hv : t.Valid I) : t.size = I.length :=
  hv.1

/-- Underlying array length equality for a valid Southwest Tree. -/
theorem SouthwestTree.Valid.data_size_eq {α : Type*} [AddMonoid α] {t : SouthwestTree α}
    {I : List α} (hv : t.Valid I) : t.data.size = I.length :=
  hv.1

/-- Entry characterization for a valid Southwest Tree at any `1`-based index
`1 ≤ i ≤ t.data.size`. -/
theorem SouthwestTree.Valid.getElem_eq {α : Type*} [AddMonoid α] {t : SouthwestTree α}
    {I : List α} (hv : t.Valid I) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ t.data.size) :
    t.data[i - 1]'(by omega) = sliceSum I i :=
  hv.2 i hi1 hi2

/-- Canonical representation uniqueness: `t.Valid I` uniquely determines the array `t`. -/
theorem SouthwestTree.Valid.unique {α : Type*} [AddMonoid α] {t₁ t₂ : SouthwestTree α}
    {I : List α} (h₁ : t₁.Valid I) (h₂ : t₂.Valid I) : t₁ = t₂ := by
  ext
  · exact h₁.1.trans h₂.1.symm
  · rename_i k hk₁ hk₂
    have e₁ := h₁.2 (k + 1) (by omega) (by omega)
    have e₂ := h₂.2 (k + 1) (by omega) (by omega)
    simpa only [Nat.add_sub_cancel] using e₁.trans e₂.symm

/-- Decomposition of a contiguous list slice into two adjacent slices plus the final element,
preserving non-commutative operand order. -/
theorem sliceSum_internal {α : Type*} [AddMonoid α] (I : List α) {i : ℕ}
    (hh : 2 ≤ nodeHeight i) (hi : i ≤ I.length) :
    sliceSum I i =
      sliceSum I (leftChild1 i) + sliceSum I (rightChild1 i) +
        I[i - 1]'(by have := pos_of_nodeHeight_pos (by omega : 1 ≤ nodeHeight i); omega) := by
  have hi1 : 1 ≤ i := pos_of_nodeHeight_pos (by omega : 1 ≤ nodeHeight i)
  set h := nodeHeight i
  have h2 : 2 ^ h = 2 * 2 ^ (h - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ h), pow_succ']
  have hpow_ge : 2 ≤ 2 ^ (h - 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ h - 1)
  have hlc_h : nodeHeight (leftChild1 i) = h - 1 := nodeHeight_leftChild1 hh
  have hrc_h : nodeHeight (rightChild1 i) = h - 1 := nodeHeight_rightChild1 hh
  set a := i + 1 - 2 ^ h
  set m := leftChild1 i
  have hm_eq : m = i - 2 ^ (h - 1) := rfl
  have hrc_eq : rightChild1 i = i - 1 := rfl
  have ha_le_m : a ≤ m := by omega
  have hm_le_r : m ≤ i - 1 := by omega
  have hlc_lo : m + 1 - 2 ^ nodeHeight m = a := by rw [hlc_h]; omega
  have hrc_lo : rightChild1 i + 1 - 2 ^ nodeHeight (rightChild1 i) = m := by rw [hrc_h]; omega
  have htake_i : I.take i = I.take (i - 1) ++ [I[i - 1]'(by omega)] := by
    have hidx : i - 1 < I.length := by omega
    conv_lhs => rw [← Nat.sub_add_cancel hi1, List.take_add_one]
    rw [getElem?_pos I (i - 1) hidx, Option.toList_some]
  have hlen_r : (I.take (i - 1)).length = i - 1 := List.length_take_of_le (by omega)
  have hsplit : (I.take (i - 1)).drop a =
      ((I.take m).drop a) ++ ((I.take (i - 1)).drop m) := by
    have h1 := (List.take_append_drop (m - a) ((I.take (i - 1)).drop a)).symm
    rw [List.take_drop, List.drop_drop, Nat.add_sub_cancel' ha_le_m, List.take_take,
      Nat.min_eq_left hm_le_r] at h1
    exact h1
  rw [sliceSum, sliceSum, sliceSum, hlc_lo, hrc_lo, hrc_eq, htake_i,
    List.drop_append_of_le_length (by rw [hlen_r]; exact ha_le_m.trans hm_le_r), hsplit,
    List.sum_append, List.sum_append, List.sum_singleton]

/-- Node value equation (Eq. (3) / `eq:node-values`, `main.tex:207`): for any valid Southwest Tree
and any non-phantom internal node `i` (`nodeHeight i ≥ 2`, `i ≤ I.length`),
`A[i] = A[i - 2^{h_i - 1}] + A[i - 1] + I[i]`. -/
theorem SouthwestTree.Valid.node_equation {α : Type*} [AddMonoid α] {t : SouthwestTree α}
    {I : List α} (hv : t.Valid I) {i : ℕ} (hh : 2 ≤ nodeHeight i) (hi : i ≤ I.length) :
    t.data[i - 1]'(by
        have hsz := hv.1
        have hi1 := pos_of_nodeHeight_pos (by omega : 1 ≤ nodeHeight i)
        omega) =
      t.data[leftChild1 i - 1]'(by
        have hsz := hv.1
        have hi1 := pos_of_nodeHeight_pos (by omega : 1 ≤ nodeHeight i)
        have hlt1 := leftChild1_lt_rightChild1 hh
        have hlt2 := rightChild1_lt_self hi1
        omega) +
      t.data[rightChild1 i - 1]'(by
        have hsz := hv.1
        have hi1 := pos_of_nodeHeight_pos (by omega : 1 ≤ nodeHeight i)
        have hlt2 := rightChild1_lt_self hi1
        omega) +
      I[i - 1]'(by
        have hi1 := pos_of_nodeHeight_pos (by omega : 1 ≤ nodeHeight i)
        omega) := by
  have hsz := hv.1
  have hi1 : 1 ≤ i := pos_of_nodeHeight_pos (by omega : 1 ≤ nodeHeight i)
  have hlc_h : nodeHeight (leftChild1 i) = nodeHeight i - 1 := nodeHeight_leftChild1 hh
  have hlc_pos : 1 ≤ leftChild1 i := pos_of_nodeHeight_pos (by omega)
  have hrc_pos : 1 ≤ rightChild1 i := by
    have hlt := leftChild1_lt_rightChild1 hh
    omega
  have hlc_le : leftChild1 i ≤ t.data.size := by
    have hlt1 := leftChild1_lt_rightChild1 hh
    have hlt2 := rightChild1_lt_self hi1
    omega
  have hrc_le : rightChild1 i ≤ t.data.size := by
    have hlt2 := rightChild1_lt_self hi1
    omega
  rw [hv.2 i hi1 (by omega), hv.2 (leftChild1 i) hlc_pos hlc_le,
    hv.2 (rightChild1 i) hrc_pos hrc_le]
  exact sliceSum_internal I hh hi

/-! ## Sections 3.3 and 4: Southwest Tree Algorithms (Listings 1–4) -/

/-- `combine_children(i, left)` (Listing 1, `main.tex:248-250`): if `i < a.size`, replaces
`a[i]` with `a[i - left] + a[i - 1] + a[i]`, leaving phantom indices (`i ≥ a.size`) untouched. -/
@[expose] def combineChildren {α : Type*} [AddMonoid α] (a : Array α) (i left : ℕ) : Array α :=
  if h : i < a.size then
    a.set i (a.getD (i - left) 0 + a.getD (i - 1) 0 + a[i]) h
  else a

/-- Recursive depth-first post-order builder `build(curr, 2 ^ (h - 1))`
(Listing 1, `main.tex:241-246`). Parameterizing by height `h` mirrors `left = 2 ^ (h - 1)` and
`left >> 1 = 2 ^ (h - 2)` with `left == 1 ↔ h ≤ 1`. -/
@[expose] def buildRec {α : Type*} [AddMonoid α] (a : Array α) (curr : ℕ) : ℕ → Array α
  | 0 => a
  | 1 => a
  | h + 2 =>
    let left := 2 ^ (h + 1)
    let a₁ := buildRec a (curr - left) (h + 1)
    let a₂ := buildRec a₁ (curr - 1) (h + 1)
    combineChildren a₂ curr left

/-- Build a Southwest Tree in place from an initial array `a` (Listing 1, `main.tex:237-252`). -/
@[expose] def build {α : Type*} [AddMonoid α] (a : Array α) : SouthwestTree α :=
  if a.size = 0 then ⟨a⟩
  else ⟨buildRec a (rootIndex0 a.size) (treeHeight a.size)⟩

/-- Helper `get_child(i, curr, left)` (Listing 2 / `lst:getchild`, `main.tex:319-321`): returns
`curr - left` when `i ≤ curr - left`, and `curr - 1` otherwise. -/
@[expose] def getChild (i curr left : ℕ) : ℕ :=
  curr - if i ≤ curr - left then left else 1

/-- Recursive accumulation `acc_rec(i, curr, 2 ^ (h - 1))`
(Listing 3 / `lst:accumulate`, `main.tex:340-344`). -/
@[expose] def accRec {α : Type*} [AddMonoid α] (a : Array α) (i curr : ℕ) : ℕ → α
  | 0 => a.getD curr 0
  | 1 => a.getD curr 0
  | h + 2 =>
    if curr = i then a.getD curr 0
    else
      let left := 2 ^ (h + 1)
      let val := accRec a i (getChild i curr left) (h + 1)
      if curr - left < i then a.getD (curr - left) 0 + val else val

/-- `0`-based `accumulate(i)` (Listing 3, `main.tex:337-338`) returning `I[0] + ... + I[i]` for
`0 ≤ i < t.size`. -/
@[expose] def accumulate0 {α : Type*} [AddMonoid α] (t : SouthwestTree α) (i : ℕ) : α :=
  if t.size = 0 then 0
  else accRec t.data i (rootIndex0 t.size) (treeHeight t.size)

/-- `1`-based `accumulate(i)` (Section 1 & Section 4.1, `main.tex:100, 326-350`) returning
`∑_{j = 1}^i I[j] = (I.take i).sum` (returning `0` when `i = 0` or `t.size = 0`, and clamping
`i > t.size` to `t.size` so it matches `(I.take i).sum` for all `i : ℕ`). -/
@[expose] def accumulate {α : Type*} [AddMonoid α] (t : SouthwestTree α) (i : ℕ) : α :=
  if i = 0 ∨ t.size = 0 then 0
  else accumulate0 t (min i t.size - 1)

/-- `invert_children(i, left)` (Listing 4 / `lst:update`, `main.tex:431-433`): if `i < a.size`,
sets `a[i] := -(a[i - 1]) + -(a[i - left]) + a[i]`, recovering the original `I[i]` in any
(possibly non-commutative) additive group `α`. -/
@[expose] def invertChildren {α : Type*} [AddGroup α] (a : Array α) (i left : ℕ) : Array α :=
  if h : i < a.size then
    a.set i (-(a.getD (i - 1) 0) + -(a.getD (i - left) 0) + a[i]) h
  else a

/-- Recursive update `update_rec(i, d, curr, 2 ^ (h - 1))`
(Listing 4 / `lst:update`, `main.tex:423-429`). -/
@[expose] def updateRec {α : Type*} [AddGroup α] (a : Array α) (i : ℕ) (d : α) (curr : ℕ) :
    ℕ → Array α
  | 0 => if h : i < a.size then a.set i (a[i] + d) h else a
  | 1 => if h : i < a.size then a.set i (a[i] + d) h else a
  | h + 2 =>
    if curr = i then
      if hlt : i < a.size then a.set i (a[i] + d) hlt else a
    else
      let left := 2 ^ (h + 1)
      let a₁ := invertChildren a curr left
      let a₂ := updateRec a₁ i d (getChild i curr left) (h + 1)
      combineChildren a₂ curr left

/-- `0`-based `update(i, d)` (Listing 4, `main.tex:420-421`), leaving `t` unchanged if `i ≥ t.size`
to match `Cslib.DataStructure.PrefixSums.addAt`. -/
@[expose] def update0 {α : Type*} [AddGroup α] (t : SouthwestTree α) (i : ℕ) (d : α) :
    SouthwestTree α :=
  if i < t.size then ⟨updateRec t.data i d (rootIndex0 t.size) (treeHeight t.size)⟩
  else t

/-- `1`-based `update(i, d)` (Section 1 & Section 4.2, `main.tex:99, 410-439`) setting
`I[i] := I[i] + d` for `1 ≤ i ≤ t.size` (no-op when `i = 0` or `i > t.size`). -/
@[expose] def update {α : Type*} [AddGroup α] (t : SouthwestTree α) (i : ℕ) (d : α) :
    SouthwestTree α :=
  if i = 0 then t else update0 t (i - 1) d

/-! ## Array Size Preservation (In-Place Storage) -/

@[simp]
theorem combineChildren_size {α : Type*} [AddMonoid α] (a : Array α) (i left : ℕ) :
    (combineChildren a i left).size = a.size := by
  unfold combineChildren
  split_ifs <;> simp

@[simp]
theorem invertChildren_size {α : Type*} [AddGroup α] (a : Array α) (i left : ℕ) :
    (invertChildren a i left).size = a.size := by
  unfold invertChildren
  split_ifs <;> simp

@[simp]
theorem buildRec_size {α : Type*} [AddMonoid α] (a : Array α) (curr h : ℕ) :
    (buildRec a curr h).size = a.size := by
  induction h generalizing a curr with
  | zero => rfl
  | succ h ih =>
    cases h with
    | zero => rfl
    | succ h =>
      simp only [buildRec, combineChildren_size, ih]

/-- `build` preserves the exact array length `a.size` (Section 5.2, `main.tex:490`). -/
@[simp]
theorem build_size {α : Type*} [AddMonoid α] (a : Array α) : (build a).size = a.size := by
  unfold build
  split_ifs <;> simp

@[simp]
theorem updateRec_size {α : Type*} [AddGroup α] (a : Array α) (i : ℕ) (d : α) (curr h : ℕ) :
    (updateRec a i d curr h).size = a.size := by
  induction h generalizing a curr with
  | zero =>
    unfold updateRec; split_ifs <;> simp
  | succ h ih =>
    cases h with
    | zero =>
      unfold updateRec; split_ifs <;> simp
    | succ h =>
      unfold updateRec
      split_ifs
      · simp
      · rfl
      · simp only [combineChildren_size, ih, invertChildren_size]

/-- `update0` preserves the exact array length `t.size` (Section 5.2, `main.tex:490`). -/
@[simp]
theorem update0_size {α : Type*} [AddGroup α] (t : SouthwestTree α) (i : ℕ) (d : α) :
    (update0 t i d).size = t.size := by
  unfold update0
  split_ifs <;> simp [SouthwestTree.size]

/-- `update` preserves the exact array length `t.size` (Section 5.2, `main.tex:490`). -/
@[simp]
theorem update_size {α : Type*} [AddGroup α] (t : SouthwestTree α) (i : ℕ) (d : α) :
    (update t i d).size = t.size := by
  unfold update
  split_ifs <;> simp

/-! ## Semantic API and Equation Lemmas for Core Operations -/

/-- `combineChildren` updates slot `i` when `i < a.size`. -/
theorem combineChildren_getElem_self {α : Type*} [AddMonoid α] (a : Array α) {i left : ℕ}
    (hi : i < a.size) :
    (combineChildren a i left)[i]'(by simp [hi]) =
      a.getD (i - left) 0 + a.getD (i - 1) 0 + a[i] := by
  simp [combineChildren, hi]

/-- `combineChildren` leaves every slot `k ≠ i` unchanged. -/
theorem combineChildren_getElem_ne {α : Type*} [AddMonoid α] (a : Array α) {i left k : ℕ}
    (hk : k < a.size) (hne : i ≠ k) :
    (combineChildren a i left)[k]'(by simp [hk]) = a[k] := by
  unfold combineChildren
  split_ifs with hlt
  · exact Array.getElem_set_ne hlt hk hne
  · rfl

@[simp]
theorem buildRec_zero {α : Type*} [AddMonoid α] (a : Array α) (curr : ℕ) :
    buildRec a curr 0 = a := rfl

@[simp]
theorem buildRec_one {α : Type*} [AddMonoid α] (a : Array α) (curr : ℕ) :
    buildRec a curr 1 = a := rfl

/-- Recursive step equation of `buildRec` at height `h + 2`. -/
theorem buildRec_succ_succ {α : Type*} [AddMonoid α] (a : Array α) (curr h : ℕ) :
    buildRec a curr (h + 2) =
      combineChildren
        (buildRec (buildRec a (curr - 2 ^ (h + 1)) (h + 1)) (curr - 1) (h + 1))
        curr (2 ^ (h + 1)) := rfl

/-- `build` on an empty array returns `⟨a⟩`. -/
theorem build_of_size_zero {α : Type*} [AddMonoid α] {a : Array α} (h : a.size = 0) :
    build a = ⟨a⟩ := by
  simp [build, h]

/-- `build` on a nonempty array executes `buildRec` from
`(rootIndex0 a.size, treeHeight a.size)`. -/
theorem build_of_size_ne_zero {α : Type*} [AddMonoid α] {a : Array α} (h : a.size ≠ 0) :
    build a = ⟨buildRec a (rootIndex0 a.size) (treeHeight a.size)⟩ := by
  simp [build, h]

/-- `getChild` selects the left child `curr - left` when `i ≤ curr - left`. -/
theorem getChild_of_le {i curr left : ℕ} (h : i ≤ curr - left) :
    getChild i curr left = curr - left := by
  simp [getChild, h]

/-- `getChild` selects the right child `curr - 1` when `curr - left < i`. -/
theorem getChild_of_gt {i curr left : ℕ} (h : curr - left < i) :
    getChild i curr left = curr - 1 := by
  have hnot : ¬i ≤ curr - left := by omega
  simp [getChild, hnot]

@[simp]
theorem accRec_zero {α : Type*} [AddMonoid α] (a : Array α) (i curr : ℕ) :
    accRec a i curr 0 = a.getD curr 0 := rfl

@[simp]
theorem accRec_one {α : Type*} [AddMonoid α] (a : Array α) (i curr : ℕ) :
    accRec a i curr 1 = a.getD curr 0 := rfl

/-- Base step of `accRec` when `curr = i`. -/
theorem accRec_succ_succ_of_eq {α : Type*} [AddMonoid α] (a : Array α) {i curr : ℕ} (h : ℕ)
    (heq : curr = i) :
    accRec a i curr (h + 2) = a.getD curr 0 := by
  simp [accRec, heq]

/-- Recursive step of `accRec` when `curr ≠ i`. -/
theorem accRec_succ_succ_of_ne {α : Type*} [AddMonoid α] (a : Array α) {i curr : ℕ} (h : ℕ)
    (hne : curr ≠ i) :
    accRec a i curr (h + 2) =
      let left := 2 ^ (h + 1)
      let val := accRec a i (getChild i curr left) (h + 1)
      if curr - left < i then a.getD (curr - left) 0 + val else val := by
  simp [accRec, hne]

/-- `accumulate0` returns `0` on an empty Southwest Tree. -/
theorem accumulate0_of_size_zero {α : Type*} [AddMonoid α] {t : SouthwestTree α} (h : t.size = 0)
    (i : ℕ) :
    accumulate0 t i = 0 := by
  simp [accumulate0, h]

/-- `accumulate0` on a nonempty Southwest Tree invokes `accRec` from the root. -/
theorem accumulate0_of_size_ne_zero {α : Type*} [AddMonoid α] {t : SouthwestTree α}
    (h : t.size ≠ 0) (i : ℕ) :
    accumulate0 t i = accRec t.data i (rootIndex0 t.size) (treeHeight t.size) := by
  simp [accumulate0, h]

/-- `accumulate` returns `0` when `i = 0 ∨ t.size = 0`. -/
theorem accumulate_of_zero_or_empty {α : Type*} [AddMonoid α] {t : SouthwestTree α} {i : ℕ}
    (h : i = 0 ∨ t.size = 0) :
    accumulate t i = 0 := by
  simp [accumulate, h]

/-- `accumulate` on positive `i` and nonempty `t` delegates to `accumulate0`. -/
theorem accumulate_of_pos {α : Type*} [AddMonoid α] {t : SouthwestTree α} {i : ℕ}
    (hi : i ≠ 0) (ht : t.size ≠ 0) :
    accumulate t i = accumulate0 t (min i t.size - 1) := by
  have hnot : ¬(i = 0 ∨ t.size = 0) := by tauto
  simp [accumulate, hnot]

/-- `invertChildren` updates slot `i` when `i < a.size`. -/
theorem invertChildren_getElem_self {α : Type*} [AddGroup α] (a : Array α) {i left : ℕ}
    (hi : i < a.size) :
    (invertChildren a i left)[i]'(by simp [hi]) =
      -(a.getD (i - 1) 0) + -(a.getD (i - left) 0) + a[i] := by
  simp [invertChildren, hi]

/-- `invertChildren` leaves every slot `k ≠ i` unchanged. -/
theorem invertChildren_getElem_ne {α : Type*} [AddGroup α] (a : Array α) {i left k : ℕ}
    (hk : k < a.size) (hne : i ≠ k) :
    (invertChildren a i left)[k]'(by simp [hk]) = a[k] := by
  unfold invertChildren
  split_ifs with hlt
  · exact Array.getElem_set_ne hlt hk hne
  · rfl

/-- Base case `h = 0` of `updateRec`. -/
theorem updateRec_zero {α : Type*} [AddGroup α] (a : Array α) (i : ℕ) (d : α) (curr : ℕ) :
    updateRec a i d curr 0 = if h : i < a.size then a.set i (a[i] + d) h else a := rfl

/-- Base case `h = 1` of `updateRec`. -/
theorem updateRec_one {α : Type*} [AddGroup α] (a : Array α) (i : ℕ) (d : α) (curr : ℕ) :
    updateRec a i d curr 1 = if h : i < a.size then a.set i (a[i] + d) h else a := rfl

/-- Target-reached step of `updateRec` at height `h + 2` when `curr = i`. -/
theorem updateRec_succ_succ_of_eq {α : Type*} [AddGroup α] (a : Array α) {i curr : ℕ} (d : α)
    (h : ℕ) (heq : curr = i) :
    updateRec a i d curr (h + 2) = if hlt : i < a.size then a.set i (a[i] + d) hlt else a := by
  simp [updateRec, heq]

/-- Recursive step of `updateRec` at height `h + 2` when `curr ≠ i`. -/
theorem updateRec_succ_succ_of_ne {α : Type*} [AddGroup α] (a : Array α) {i curr : ℕ} (d : α)
    (h : ℕ) (hne : curr ≠ i) :
    updateRec a i d curr (h + 2) =
      let left := 2 ^ (h + 1)
      combineChildren
        (updateRec (invertChildren a curr left) i d (getChild i curr left) (h + 1))
        curr left := by
  simp [updateRec, hne]

/-- `update0` updates the tree via `updateRec` when `i < t.size`. -/
theorem update0_of_lt {α : Type*} [AddGroup α] {t : SouthwestTree α} {i : ℕ} (hi : i < t.size)
    (d : α) :
    update0 t i d = ⟨updateRec t.data i d (rootIndex0 t.size) (treeHeight t.size)⟩ := by
  simp [update0, hi]

/-- `update0` leaves `t` unchanged when `t.size ≤ i`. -/
theorem update0_of_le {α : Type*} [AddGroup α] {t : SouthwestTree α} {i : ℕ} (hi : t.size ≤ i)
    (d : α) :
    update0 t i d = t := by
  have hnot : ¬i < t.size := by omega
  simp [update0, hnot]

@[simp]
theorem update_zero {α : Type*} [AddGroup α] (t : SouthwestTree α) (d : α) :
    update t 0 d = t := rfl

/-- `update` on positive `1`-based index `i` delegates to `update0 t (i - 1) d`. -/
theorem update_of_ne_zero {α : Type*} [AddGroup α] (t : SouthwestTree α) {i : ℕ} (hi : i ≠ 0)
    (d : α) :
    update t i d = update0 t (i - 1) d := by
  simp [update, hi]

end Papers.arxiv_2502_01603
