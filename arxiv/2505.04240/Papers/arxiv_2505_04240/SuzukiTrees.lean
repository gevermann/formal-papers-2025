module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew A Lane, Dan E Browne, "Ordering
   Matters: Structure, Accuracy and Gate Cost in Second-Order Suzuki Product Formulas",
   arXiv:2505.04240, https://arxiv.org/abs/2505.04240. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04240.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.Perm.Basic

import Papers.arxiv_2505_04240.HigherOrderSuzuki
import Papers.arxiv_2505_04240.ProductFormulas
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Structure and Universal Accuracy of Recursive Suzuki Decompositions

Formalization of Section 2.1 (`main.tex:112-153`) of Matthew A Lane and Dan E Browne,
*Ordering Matters: Structure, Accuracy and Gate Cost in Second-Order Suzuki Product Formulas*
(`arXiv:2505.04240`), establishing sequence-length bounds, weight conservation, explicit 3-term
constructions, combinatorial search-space counts, and universal second-order / higher-order
error guarantees for every recursive decomposition tree.

## Main results

* `Papers.arxiv_2505_04240.SuzukiTree.toSequence_length`, `eval_eq_prod_toSequence`,
  `weightSum_eq_of_validFor`: flattened factor sequence, product evaluation equivalence, and
  exact unit weight conservation for every term.
* `Papers.arxiv_2505_04240.SuzukiTree.threeTermMin_eval`, `threeTermMax_eval`: explicit 3-term
  minimal (`eq:3term_min`, length 5) and maximal (`eq:3term_max`, length 7) decompositions
  (`main.tex:124-128`).
* `Papers.arxiv_2505_04240.SuzukiTree.suzukiS2_eq_allShallow_eval`: equivalence between
  standard `m`-term Strang splitting (`eq:suzuki_step`) and the all-shallow recursive tree
  (`main.tex:68-71`, `138`).
* `Papers.arxiv_2505_04240.SuzukiTree.seqLength_allShallow`, `seqLength_allWide_succ`,
  `seqLength_allWide`, `seqLength_bounds`, `seqLength_fractionalPattern`: extremal lengths
  `2m - 1 ≤ seqLength ≤ 2^m - 1`, recurrence `N_m = 2 N_{m-1} + 1`, and fractional formula
  `2^{w+1}(m - w) - 1` (`main.tex:135-138`, `200-206`).
* `Papers.arxiv_2505_04240.card_uniform_decomposition_space`: combinatorial count `m! * 2^{m-1}`
  of uniform ordered decompositions (`main.tex:151`).
* `Papers.arxiv_2505_04240.FullBinaryTree.nodeCount_eq`, `perfectBinaryTree_nodeCount`:
  exact binary-tree node counts clarifying `main.tex:138`.
* `Papers.arxiv_2505_04240.SuzukiTree.eval_mem_unitary`, `eval_mul_eval_neg`,
  `norm_timeEvol_sum_sub_eval_le`, `norm_eval_pow_sub_timeEvol_sum_le`,
  `suzukiHigherOrder_eval_isBigO`: unitarity, time-reversal symmetry, universal `O(δt^3)` local
  and `O(T^3 / r^2)` global commutator bounds for every valid `SuzukiTree`, and arbitrary
  even-order `O(t^{2k+1})` accuracy when lifted via `eq:suzuki_recursion` (`main.tex:75-91`,
  `105`, `346`).
-/

public section

namespace Papers.arxiv_2505_04240

open NormedSpace Filter Asymptotics
open scoped Topology

/-- `Fintype` instance for `StepKind` via `stepKindEquivBool`. -/
noncomputable instance instFintypeStepKind : Fintype StepKind :=
  Fintype.ofEquiv Bool stepKindEquivBool.symm

/-- Cardinality of `StepKind` is `2` (`shallow` and `wide`). -/
@[simp]
theorem card_stepKind : Fintype.card StepKind = 2 := by
  rw [Fintype.card_congr stepKindEquivBool, Fintype.card_bool]

/-- Combinatorial size of the uniform decomposition space for `m` Hamiltonian terms
(`main.tex:151`): `m!` term orderings paired with `2^{m-1}` shallow/wide step patterns. -/
theorem card_uniform_decomposition_space (m : ℕ) :
    Fintype.card (Equiv.Perm (Fin m) × (Fin (m - 1) → StepKind)) =
      m.factorial * 2 ^ (m - 1) := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, card_stepKind]

/-! ### Full vs. Perfect Binary Tree Node Counts (Clarifying `main.tex:138`) -/

/-- A full (proper) binary tree in which every internal node has exactly two children. -/
inductive FullBinaryTree where
  | leaf : FullBinaryTree
  | node (left right : FullBinaryTree) : FullBinaryTree
  deriving DecidableEq, Repr

namespace FullBinaryTree

/-- Number of leaves of a full binary tree. -/
def leafCount : FullBinaryTree → ℕ
  | leaf => 1
  | node l r => l.leafCount + r.leafCount

/-- Total number of nodes (internal nodes plus leaves) of a full binary tree. -/
def nodeCount : FullBinaryTree → ℕ
  | leaf => 1
  | node l r => l.nodeCount + r.nodeCount + 1

/-- Every full binary tree has at least one leaf. -/
theorem leafCount_pos (t : FullBinaryTree) : 1 ≤ t.leafCount := by
  induction t with
  | leaf => exact le_rfl
  | node l r ihl _ =>
    change 1 ≤ l.leafCount + r.leafCount
    omega

/-- A full binary tree with `m` leaves always has `2m - 1` total nodes (matching the minimal
all-shallow sequence length rather than the maximal `2^m - 1` length for `m ≥ 3`). -/
theorem nodeCount_eq (t : FullBinaryTree) : t.nodeCount = 2 * t.leafCount - 1 := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
    change l.nodeCount + r.nodeCount + 1 = 2 * (l.leafCount + r.leafCount) - 1
    have hl := l.leafCount_pos
    have hr := r.leafCount_pos
    omega

/-- Perfect binary tree of height `h` (having `2^h` leaves and `2^{h+1} - 1` nodes). -/
def perfect : ℕ → FullBinaryTree
  | 0 => leaf
  | h + 1 => node (perfect h) (perfect h)

/-- A perfect binary tree of height `h` has `2^h` leaves. -/
theorem perfect_leafCount (h : ℕ) : (perfect h).leafCount = 2 ^ h := by
  induction h with
  | zero => rfl
  | succ n ih =>
    change (perfect n).leafCount + (perfect n).leafCount = 2 ^ (n + 1)
    rw [ih, pow_succ]
    ring

/-- A perfect binary tree of height `m - 1` (i.e., `m ≥ 1` levels and `2^{m-1}` leaves) has
`2^m - 1` total nodes, matching the maximal all-wide Suzuki sequence length (`main.tex:138`). -/
theorem perfect_nodeCount {m : ℕ} (hm : 1 ≤ m) :
    (perfect (m - 1)).nodeCount = 2 ^ m - 1 := by
  rw [nodeCount_eq, perfect_leafCount]
  have hpow : 2 * 2 ^ (m - 1) = 2 ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  rw [hpow]

/-- Concrete witness for `m = 3` clarifying `main.tex:138`: every full binary tree with `3` leaves
has `5` nodes (`≠ 2^3 - 1 = 7`), whereas a perfect binary tree of `3` levels has `7` nodes. -/
theorem fullBinaryTree_three_leaves_ne_seven :
    (∀ t : FullBinaryTree, t.leafCount = 3 → t.nodeCount = 5) ∧
      (perfect 2).nodeCount = 7 ∧ (5 : ℕ) ≠ 2 ^ 3 - 1 := by
  refine ⟨fun t ht ↦ ?_, ?_, by decide⟩
  · rw [t.nodeCount_eq, ht]
  · simpa using perfect_nodeCount (m := 3) (by omega)

end FullBinaryTree

namespace SuzukiTree

section Combinatorics

variable {α : Type*}

/-- The flattened sequence length equals `seqLength`. -/
theorem toSequence_length (t : SuzukiTree α) (c : ℚ) :
    (t.toSequence c).length = t.seqLength := by
  induction t generalizing c with
  | leaf a =>
    rw [toSequence_leaf, seqLength_leaf, List.length_singleton]
  | shallow a m ih =>
    rw [toSequence_shallow, seqLength_shallow, List.length_cons, List.length_append,
      List.length_singleton, ih]
  | wide l a r ihl ihr =>
    rw [toSequence_wide, seqLength_wide, List.length_append, List.length_append,
      List.length_singleton, ihl, ihr]
    omega

/-- A symmetric decomposition tree produces a palindromic factor sequence. -/
theorem toSequence_reverse_of_isSymmetric {t : SuzukiTree α} (ht : t.IsSymmetric) (c : ℚ) :
    (t.toSequence c).reverse = t.toSequence c := by
  induction t generalizing c with
  | leaf a =>
    rw [toSequence_leaf, List.reverse_singleton]
  | shallow a m ih =>
    rw [isSymmetric_shallow_iff] at ht
    rw [toSequence_shallow, List.reverse_cons, List.reverse_append, List.reverse_singleton,
      ih ht]
    simp only [List.cons_append, List.nil_append]
  | wide l a r ihl _ =>
    rw [isSymmetric_wide_iff] at ht
    rcases ht with ⟨rfl, hl⟩
    rw [toSequence_wide, List.reverse_append, List.reverse_append, List.reverse_singleton,
      ihl hl]
    simp only [List.append_assoc]

/-- Every valid decomposition tree acts on a nonempty finite set of terms. -/
theorem validFor_nonempty [DecidableEq α] {s : Finset α} {t : SuzukiTree α}
    (ht : t.ValidFor s) : s.Nonempty := by
  cases t with
  | leaf a =>
    rw [validFor_leaf_iff] at ht
    rw [ht]
    exact Finset.singleton_nonempty a
  | shallow a m =>
    rw [validFor_shallow_iff] at ht
    exact ⟨a, ht.1⟩
  | wide l a r =>
    rw [validFor_wide_iff] at ht
    exact ⟨a, ht.1⟩

/-- The set of terms referenced by a valid tree on `s` is exactly `s`. -/
theorem validFor_termSet [DecidableEq α] {s : Finset α} {t : SuzukiTree α}
    (ht : t.ValidFor s) : t.termSet = s := by
  induction t generalizing s with
  | leaf a =>
    rw [validFor_leaf_iff] at ht
    rw [termSet_leaf, ht]
  | shallow a m ih =>
    rw [validFor_shallow_iff] at ht
    rw [termSet_shallow, ih ht.2, Finset.insert_erase ht.1]
  | wide l a r ihl ihr =>
    rw [validFor_wide_iff] at ht
    rw [termSet_wide, ihl ht.2.1, ihr ht.2.2, Finset.union_idempotent, Finset.insert_erase ht.1]

/-- Exact weight conservation: in any valid decomposition tree for `s` at scale `c`, the weights
of each term `x ∈ s` sum to `c`, and terms outside `s` have total weight `0`. -/
theorem weightSum_eq_of_validFor [DecidableEq α] {s : Finset α} {t : SuzukiTree α}
    (ht : t.ValidFor s) (x : α) (c : ℚ) :
    t.weightSum x c = if x ∈ s then c else 0 := by
  induction t generalizing s c with
  | leaf a =>
    rw [validFor_leaf_iff] at ht
    rw [weightSum_leaf, ht]
    simp only [Finset.mem_singleton]
    by_cases h : a = x
    · subst h; simp
    · have h' : x ≠ a := Ne.symm h
      simp [h, h']
  | shallow a m ih =>
    rw [validFor_shallow_iff] at ht
    rw [weightSum_shallow, ih ht.2]
    by_cases h : a = x
    · subst h
      simp only [ite_true, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ite_false,
        ht.1]
      ring
    · have hmem : x ∈ s.erase a ↔ x ∈ s := by
        simp only [Finset.mem_erase, ne_eq, Ne.symm h, not_false_eq_true, true_and]
      simp only [h, ite_false, zero_add, add_zero, hmem]
  | wide l a r ihl ihr =>
    rw [validFor_wide_iff] at ht
    rw [weightSum_wide, ihl ht.2.1, ihr ht.2.2]
    by_cases h : a = x
    · subst h
      simp only [ite_true, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ite_false,
        zero_add, add_zero, ht.1]
    · have hmem : x ∈ s.erase a ↔ x ∈ s := by
        simp only [Finset.mem_erase, ne_eq, Ne.symm h, not_false_eq_true, true_and]
      simp only [h, ite_false, add_zero, hmem]
      split_ifs <;> ring

/-- Every uniform pattern tree is symmetric. -/
theorem ofPattern_isSymmetric (a : α) (rest : List α) (steps : List StepKind) :
    (ofPattern a rest steps).IsSymmetric := by
  induction rest generalizing a steps with
  | nil =>
    rw [ofPattern_nil]
    exact isSymmetric_leaf a
  | cons b tl ih =>
    cases steps with
    | nil =>
      rw [ofPattern_cons_nil, isSymmetric_shallow_iff]
      exact ih b []
    | cons k ks =>
      cases k with
      | shallow =>
        rw [ofPattern_cons_shallow, isSymmetric_shallow_iff]
        exact ih b ks
      | wide =>
        rw [ofPattern_cons_wide, isSymmetric_wide_iff]
        exact ⟨rfl, ih b ks⟩

/-- Every uniform pattern tree over a duplicate-free list `a :: rest` is valid on its term set. -/
theorem ofPattern_validFor [DecidableEq α] (a : α) (rest : List α) (steps : List StepKind)
    (hnd : (a :: rest).Nodup) :
    (ofPattern a rest steps).ValidFor (a :: rest).toFinset := by
  induction rest generalizing a steps with
  | nil =>
    rw [ofPattern_nil, validFor_leaf_iff]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  | cons b tl ih =>
    rw [List.nodup_cons] at hnd
    have ha_mem : a ∈ (a :: b :: tl).toFinset := by simp
    have herase : (a :: b :: tl).toFinset.erase a = (b :: tl).toFinset := by
      ext x
      simp only [Finset.mem_erase, List.mem_toFinset, List.mem_cons]
      constructor
      · rintro ⟨hne, rfl | h⟩
        · exact absurd rfl hne
        · exact h
      · intro hx
        refine ⟨?_, Or.inr hx⟩
        rintro rfl
        exact hnd.1 (List.mem_cons.mpr hx)
    have hsub := ih b
    cases steps with
    | nil =>
      rw [ofPattern_cons_nil, validFor_shallow_iff, herase]
      exact ⟨ha_mem, hsub [] hnd.2⟩
    | cons k ks =>
      cases k with
      | shallow =>
        rw [ofPattern_cons_shallow, validFor_shallow_iff, herase]
        exact ⟨ha_mem, hsub ks hnd.2⟩
      | wide =>
        rw [ofPattern_cons_wide, validFor_wide_iff, herase]
        exact ⟨ha_mem, hsub ks hnd.2, hsub ks hnd.2⟩

/-- All-shallow (Strang splitting) sequence length is `2m - 1` for `m = rest.length + 1` terms
(`main.tex:138`). -/
theorem seqLength_allShallow (a : α) (rest : List α) :
    (allShallow a rest).seqLength = 2 * (rest.length + 1) - 1 := by
  induction rest generalizing a with
  | nil =>
    rw [allShallow_eq, List.length_nil, List.replicate_zero, ofPattern_nil, seqLength_leaf]
  | cons b tl ih =>
    rw [allShallow_eq, List.length_cons, List.replicate_succ, ofPattern_cons_shallow,
      seqLength_shallow, ← allShallow_eq, ih]
    omega

/-- All-wide recurrence `N_m = 2 N_{m-1} + 1` (`main.tex:138`). -/
theorem seqLength_allWide_succ (a b : α) (rest : List α) :
    (allWide a (b :: rest)).seqLength = 2 * (allWide b rest).seqLength + 1 := by
  rw [allWide_eq, List.length_cons, List.replicate_succ, ofPattern_cons_wide, seqLength_wide,
    ← allWide_eq]
  ring

/-- All-wide maximal sequence length is `2^m - 1` for `m = rest.length + 1` terms
(`main.tex:138`). -/
theorem seqLength_allWide (a : α) (rest : List α) :
    (allWide a rest).seqLength = 2 ^ (rest.length + 1) - 1 := by
  induction rest generalizing a with
  | nil =>
    rw [allWide_eq, List.length_nil, List.replicate_zero, ofPattern_nil, seqLength_leaf]
    norm_num
  | cons b tl ih =>
    rw [seqLength_allWide_succ, ih, List.length_cons]
    have hpos : 1 ≤ 2 ^ (tl.length + 1) := Nat.one_le_two_pow
    have hpow : 2 ^ (tl.length + 1 + 1) = 2 * 2 ^ (tl.length + 1) := by
      rw [pow_succ']
    omega

/-- Exact sequence length of the fractional decomposition with `w` leading wide steps followed by
shallow steps on `m = rest.length + 1` terms (`w ≤ m - 1`): `L(m, w) = 2^{w+1} (m - w) - 1`
(`main.tex:200-206`). -/
theorem seqLength_fractionalPattern (w : ℕ) (a : α) (rest : List α) (hw : w ≤ rest.length) :
    (fractionalPattern w a rest).seqLength = 2 ^ (w + 1) * (rest.length + 1 - w) - 1 := by
  induction w generalizing a rest with
  | zero =>
    have hpat : fractionalPattern 0 a rest = allShallow a rest := by
      rw [fractionalPattern_eq, allShallow_eq, List.replicate_zero]
      clear hw
      induction rest generalizing a with
      | nil => rw [ofPattern_nil, ofPattern_nil]
      | cons b tl ih =>
        rw [ofPattern_cons_nil, List.length_cons, List.replicate_succ, ofPattern_cons_shallow,
          ih b]
    rw [hpat, seqLength_allShallow]
    simp only [Nat.zero_add, pow_one, Nat.sub_zero]
  | succ k ih =>
    cases rest with
    | nil =>
      simp only [List.length_nil] at hw
      omega
    | cons b tl =>
      simp only [List.length_cons] at hw ⊢
      rw [fractionalPattern_eq, List.replicate_succ, ofPattern_cons_wide, seqLength_wide,
        ← fractionalPattern_eq, ih b tl (by omega)]
      have hpos : 1 ≤ 2 ^ (k + 1) * (tl.length + 1 - k) := by
        have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        have h2 : 1 ≤ tl.length + 1 - k := by omega
        exact Nat.mul_pos h1 h2
      have hsub : tl.length + 1 + 1 - (k + 1) = tl.length + 1 - k := by omega
      have hpow : 2 ^ (k + 1 + 1) * (tl.length + 1 - k) =
          2 * (2 ^ (k + 1) * (tl.length + 1 - k)) := by
        rw [pow_succ']
        ring
      rw [hsub, hpow]
      omega

/-- Fractional sequence length is monotone in the number `w` of wide steps for
`0 ≤ w₁ ≤ w₂ ≤ m - 1`, interpolating between shallow (`2m - 1`) and wide (`2^m - 1`). -/
theorem seqLength_fractionalPattern_mono (a : α) (rest : List α) {w₁ w₂ : ℕ}
    (h12 : w₁ ≤ w₂) (hw₂ : w₂ ≤ rest.length) :
    (fractionalPattern w₁ a rest).seqLength ≤ (fractionalPattern w₂ a rest).seqLength := by
  have hstep : ∀ k : ℕ, k + 1 ≤ rest.length →
      (fractionalPattern k a rest).seqLength ≤ (fractionalPattern (k + 1) a rest).seqLength := by
    intro k hk
    rw [seqLength_fractionalPattern k a rest (by omega),
      seqLength_fractionalPattern (k + 1) a rest hk]
    have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
    have hpos1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hsub : rest.length + 1 - k = (rest.length + 1 - (k + 1)) + 1 := by omega
    have hrem : 1 ≤ rest.length + 1 - (k + 1) := by omega
    have hmul : 2 ^ (k + 1) * (rest.length + 1 - k) ≤
        2 ^ (k + 1 + 1) * (rest.length + 1 - (k + 1)) := by
      rw [hpow, hsub]
      nlinarith
    omega
  induction h12 with
  | refl => exact le_rfl
  | step _ ih => exact (ih (by omega)).trans (hstep _ hw₂)

/-- Fractional sequence length is strictly increasing in the number `w` of wide steps for
`0 ≤ w₁ < w₂ ≤ m - 2` (on the final 2-term split `w = m - 2` vs `w = m - 1`, shallow and wide
both produce length `3`, yielding the same total length `2^m - 1`). -/
theorem seqLength_fractionalPattern_strictMono (a : α) (rest : List α) {w₁ w₂ : ℕ}
    (h12 : w₁ < w₂) (hw₂ : w₂ ≤ rest.length - 1) :
    (fractionalPattern w₁ a rest).seqLength < (fractionalPattern w₂ a rest).seqLength := by
  have hstep : ∀ k : ℕ, k + 1 ≤ rest.length - 1 →
      (fractionalPattern k a rest).seqLength < (fractionalPattern (k + 1) a rest).seqLength := by
    intro k hk
    rw [seqLength_fractionalPattern k a rest (by omega),
      seqLength_fractionalPattern (k + 1) a rest (by omega)]
    have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
    have hpos1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hsub : rest.length + 1 - k = (rest.length + 1 - (k + 1)) + 1 := by omega
    have hrem : 2 ≤ rest.length + 1 - (k + 1) := by omega
    have hmul : 2 ^ (k + 1) * (rest.length + 1 - k) <
        2 ^ (k + 1 + 1) * (rest.length + 1 - (k + 1)) := by
      rw [hpow, hsub]
      nlinarith
    have hge1 : 1 ≤ 2 ^ (k + 1) * (rest.length + 1 - k) := Nat.mul_pos hpos1 (by omega)
    omega
  induction h12 with
  | refl => exact hstep w₁ hw₂
  | step _ ih => exact lt_trans (ih (by omega)) (hstep _ hw₂)

/-- Universal extremal sequence-length bounds (`main.tex:135-138`): for EVERY valid recursive
second-order Suzuki decomposition tree `t` on `m = s.card ≥ 1` terms (including asymmetric trees),
`2m - 1 ≤ t.seqLength ≤ 2^m - 1`. -/
theorem seqLength_bounds [DecidableEq α] {s : Finset α} {t : SuzukiTree α}
    (ht : t.ValidFor s) :
    2 * s.card - 1 ≤ t.seqLength ∧ t.seqLength ≤ 2 ^ s.card - 1 := by
  induction t generalizing s with
  | leaf a =>
    rw [validFor_leaf_iff] at ht
    rw [ht, Finset.card_singleton, seqLength_leaf]
    omega
  | shallow a m ih =>
    rw [validFor_shallow_iff] at ht
    have hcard : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ht.1
    have hne : (s.erase a).Nonempty := validFor_nonempty ht.2
    have hge2 : 2 ≤ s.card := by
      have hpos : 1 ≤ (s.erase a).card := Finset.card_pos.mpr hne
      omega
    obtain ⟨hlo, hhi⟩ := ih ht.2
    rw [hcard] at hlo hhi
    rw [seqLength_shallow]
    have h2pow : 2 ≤ 2 ^ (s.card - 1) := by
      have h1 : 1 ≤ s.card - 1 := by omega
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (s.card - 1) := Nat.pow_le_pow_right (by norm_num) h1
    have hpow_eq : 2 ^ s.card = 2 * 2 ^ (s.card - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  | wide l a r ihl ihr =>
    rw [validFor_wide_iff] at ht
    have hcard : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ht.1
    have hne : (s.erase a).Nonempty := validFor_nonempty ht.2.1
    have hge2 : 2 ≤ s.card := by
      have hpos : 1 ≤ (s.erase a).card := Finset.card_pos.mpr hne
      omega
    obtain ⟨hloL, hhiL⟩ := ihl ht.2.1
    obtain ⟨hloR, hhiR⟩ := ihr ht.2.2
    rw [hcard] at hloL hhiL hloR hhiR
    rw [seqLength_wide]
    have h2pow : 1 ≤ 2 ^ (s.card - 1) := Nat.one_le_two_pow
    have hpow_eq : 2 ^ s.card = 2 * 2 ^ (s.card - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega

/-- Concrete extremal lengths reported in the paper (`main.tex:124-127`, `259-260`, `268`):
`(m = 3 → 5, 7)`, `(m = 10 → 19, 1023)`, `(m = 14 → 27, 16383)`, `(m = 15 → 29, 32767)`. -/
theorem paper_extremal_lengths_examples :
    ((allShallow (0 : ℕ) (List.range' 1 2)).seqLength = 5 ∧
      (allWide (0 : ℕ) (List.range' 1 2)).seqLength = 7) ∧
    ((allShallow (0 : ℕ) (List.range' 1 9)).seqLength = 19 ∧
      (allWide (0 : ℕ) (List.range' 1 9)).seqLength = 1023) ∧
    ((allShallow (0 : ℕ) (List.range' 1 13)).seqLength = 27 ∧
      (allWide (0 : ℕ) (List.range' 1 13)).seqLength = 16383) ∧
    ((allShallow (0 : ℕ) (List.range' 1 14)).seqLength = 29 ∧
      (allWide (0 : ℕ) (List.range' 1 14)).seqLength = 32767) := by
  simp only [seqLength_allShallow, seqLength_allWide, List.length_range']
  decide

end Combinatorics

/-! ### Explicit Examples, Standard `S₂` Equivalence, and Universal Analytic Bounds -/

section EvaluationAndBounds

variable {α 𝔸 : Type*}

/-- Flattened-sequence evaluation matches recursive tree evaluation. -/
theorem eval_eq_prod_toSequence [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    (H : α → 𝔸) (t : SuzukiTree α) (lam : ℂ) :
    t.eval H lam = ((t.toSequence 1).map fun p ↦ exp (((p.2 : ℂ) * lam) • H p.1)).prod := by
  suffices hgen : ∀ (c : ℚ),
      t.eval H ((c : ℂ) * lam) =
        ((t.toSequence c).map fun p ↦ exp (((p.2 : ℂ) * lam) • H p.1)).prod by
    simpa only [Rat.cast_one, one_mul] using hgen 1
  induction t with
  | leaf a =>
    intro c
    simp only [eval_leaf, toSequence_leaf, List.map_singleton, List.prod_singleton]
  | shallow a m ih =>
    intro c
    rw [eval_shallow, toSequence_shallow, List.map_cons, List.prod_cons, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton, ← ih c]
    have hhalf : ((c : ℂ) * lam) / 2 = ((c / 2 : ℚ) : ℂ) * lam := by push_cast; ring
    rw [hhalf, mul_assoc]
  | wide l a r ihl ihr =>
    intro c
    rw [eval_wide, toSequence_wide, List.map_append, List.map_append, List.map_singleton,
      List.prod_append, List.prod_append, List.prod_singleton]
    have hhalf : ((c : ℂ) * lam) / 2 = ((c / 2 : ℚ) : ℂ) * lam := by push_cast; ring
    rw [hhalf, ← ihl (c / 2), ← ihr (c / 2)]

/-- Minimal three-term Suzuki decomposition (`eq:3term_min`, `main.tex:124-125`). -/
def threeTermMinTree (a b c : α) : SuzukiTree α :=
  allShallow a [b, c]

/-- Maximal three-term Suzuki decomposition (`eq:3term_max`, `main.tex:126-127`). -/
def threeTermMaxTree (a b c : α) : SuzukiTree α :=
  ofPattern a [b, c] [.wide, .shallow]

/-- Explicit expansion of `eq:3term_min` (`main.tex:124-125`) and its minimal length `5`. -/
theorem threeTermMin_eval [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    (H : α → 𝔸) (a b c : α) (lam : ℂ) :
    (threeTermMinTree a b c).eval H lam =
      exp ((lam / 2) • H a) * exp ((lam / 2) • H b) * exp (lam • H c) *
        exp ((lam / 2) • H b) * exp ((lam / 2) • H a) ∧
    (threeTermMinTree a b c).seqLength = 5 := by
  constructor
  · simp only [threeTermMinTree, allShallow_eq, List.length_cons, List.length_nil,
      List.replicate_succ, List.replicate_zero, ofPattern_cons_shallow, ofPattern_nil,
      eval_shallow, eval_leaf, mul_assoc]
  · simp only [threeTermMinTree, seqLength_allShallow, List.length_cons, List.length_nil]

/-- Explicit expansion of `eq:3term_max` (`main.tex:126-127`) and its maximal length `7`. -/
theorem threeTermMax_eval [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    (H : α → 𝔸) (a b c : α) (lam : ℂ) :
    (threeTermMaxTree a b c).eval H lam =
      exp ((lam / 4) • H b) * exp ((lam / 2) • H c) * exp ((lam / 4) • H b) *
        exp (lam • H a) *
      exp ((lam / 4) • H b) * exp ((lam / 2) • H c) * exp ((lam / 4) • H b) ∧
    (threeTermMaxTree a b c).seqLength = 7 := by
  have h4 : (lam / 2) / 2 = lam / 4 := by ring
  constructor
  · simp only [threeTermMaxTree, ofPattern_cons_wide, ofPattern_cons_shallow, ofPattern_nil,
      eval_wide, eval_shallow, eval_leaf, h4, mul_assoc]
  · simp only [threeTermMaxTree, ofPattern_cons_wide, ofPattern_cons_shallow, ofPattern_nil,
      seqLength_wide, seqLength_shallow, seqLength_leaf]

/-- Standard `m`-term Suzuki formula `S₂` (`eq:suzuki_step`, `main.tex:68-71`) equals the
all-shallow recursive Suzuki decomposition (`main.tex:138`). -/
theorem suzukiS2_eq_allShallow_eval [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (H : α → 𝔸) (a : α) (rest : List α) (lam : ℂ) :
    suzukiS2 ((a :: rest).map H) lam = (allShallow a rest).eval H lam := by
  induction rest generalizing a with
  | nil =>
    rw [List.map_singleton, suzukiS2_singleton, allShallow_eq, List.length_nil,
      List.replicate_zero, ofPattern_nil, eval_leaf]
  | cons b tl ih =>
    rw [List.map_cons, suzukiS2_cons, ih b, allShallow_eq a (b :: tl), List.length_cons,
      List.replicate_succ, ofPattern_cons_shallow, eval_shallow, ← allShallow_eq]

/-- Every recursive Suzuki decomposition preserves unitarity when each Hamiltonian term is
self-adjoint (`main.tex:42`). -/
theorem eval_mem_unitary [DecidableEq α] [CStarAlgebra 𝔸]
    {H : α → 𝔸} {t : SuzukiTree α}
    (hH : ∀ x ∈ t.termSet, IsSelfAdjoint (H x)) (δt : ℝ) :
    t.eval H (-Complex.I * (δt : ℂ)) ∈ unitary 𝔸 := by
  induction t generalizing δt with
  | leaf a =>
    rw [eval_leaf, ← timeEvol_eq]
    exact timeEvol_mem_unitary (hH a (by simp)) δt
  | shallow a m ih =>
    rw [eval_shallow]
    have ha : IsSelfAdjoint (H a) := hH a (by simp)
    have hm : ∀ x ∈ m.termSet, IsSelfAdjoint (H x) := fun x hx ↦ hH x (by simp [hx])
    have hdiv : (-Complex.I * (δt : ℂ)) / 2 = -Complex.I * ((δt / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hdiv, ← timeEvol_eq]
    exact Submonoid.mul_mem (unitary 𝔸)
      (Submonoid.mul_mem (unitary 𝔸) (timeEvol_mem_unitary ha (δt / 2)) (ih hm δt))
      (timeEvol_mem_unitary ha (δt / 2))
  | wide l a r ihl ihr =>
    rw [eval_wide]
    have ha : IsSelfAdjoint (H a) := hH a (by simp)
    have hl : ∀ x ∈ l.termSet, IsSelfAdjoint (H x) := fun x hx ↦ hH x (by simp [hx])
    have hr : ∀ x ∈ r.termSet, IsSelfAdjoint (H x) := fun x hx ↦ hH x (by simp [hx])
    have hdiv : (-Complex.I * (δt : ℂ)) / 2 = -Complex.I * ((δt / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hdiv, ← timeEvol_eq]
    exact Submonoid.mul_mem (unitary 𝔸)
      (Submonoid.mul_mem (unitary 𝔸) (ihl hl (δt / 2)) (timeEvol_mem_unitary ha δt))
      (ihr hr (δt / 2))

/-- Every symmetric `SuzukiTree` is time-reversal symmetric: `S(λ) * S(-λ) = 1`. -/
theorem eval_mul_eval_neg [CStarAlgebra 𝔸]
    (H : α → 𝔸) {t : SuzukiTree α} (ht : t.IsSymmetric) (lam : ℂ) :
    t.eval H lam * t.eval H (-lam) = 1 := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  induction t generalizing lam with
  | leaf a =>
    rw [eval_leaf, eval_leaf,
      ← exp_add_of_commute ((Commute.refl (H a)).smul_left _ |>.smul_right _),
      ← add_smul, add_neg_cancel, zero_smul, exp_zero]
  | shallow a m ih =>
    rw [isSymmetric_shallow_iff] at ht
    rw [eval_shallow, eval_shallow, neg_div]
    have hA : exp ((lam / 2) • H a) * exp (-(lam / 2) • H a) = 1 := by
      rw [← exp_add_of_commute ((Commute.refl (H a)).smul_left _ |>.smul_right _),
        ← add_smul, add_neg_cancel, zero_smul, exp_zero]
    have hM := ih ht lam
    calc
      exp ((lam / 2) • H a) * m.eval H lam * exp ((lam / 2) • H a) *
          (exp (-(lam / 2) • H a) * m.eval H (-lam) * exp (-(lam / 2) • H a))
        = exp ((lam / 2) • H a) * m.eval H lam *
            (exp ((lam / 2) • H a) * exp (-(lam / 2) • H a)) *
            (m.eval H (-lam) * exp (-(lam / 2) • H a)) := by simp only [mul_assoc]
      _ = exp ((lam / 2) • H a) * (m.eval H lam * m.eval H (-lam)) *
            exp (-(lam / 2) • H a) := by
          rw [hA, mul_one]
          simp only [mul_assoc]
      _ = exp ((lam / 2) • H a) * exp (-(lam / 2) • H a) := by rw [hM, mul_one]
      _ = 1 := hA
  | wide l a r ihl _ =>
    rw [isSymmetric_wide_iff] at ht
    rcases ht with ⟨rfl, hl⟩
    rw [eval_wide, eval_wide, neg_div]
    have hL := ihl hl (lam / 2)
    have hA : exp (lam • H a) * exp ((-lam) • H a) = 1 := by
      rw [← exp_add_of_commute ((Commute.refl (H a)).smul_left _ |>.smul_right _),
        ← add_smul, add_neg_cancel, zero_smul, exp_zero]
    calc
      l.eval H (lam / 2) * exp (lam • H a) * l.eval H (lam / 2) *
          (l.eval H (-(lam / 2)) * exp ((-lam) • H a) * l.eval H (-(lam / 2)))
        = l.eval H (lam / 2) * exp (lam • H a) *
            (l.eval H (lam / 2) * l.eval H (-(lam / 2))) *
            (exp ((-lam) • H a) * l.eval H (-(lam / 2))) := by simp only [mul_assoc]
      _ = l.eval H (lam / 2) * (exp (lam • H a) * exp ((-lam) • H a)) *
            l.eval H (-(lam / 2)) := by
          rw [hL, mul_one]
          simp only [mul_assoc]
      _ = l.eval H (lam / 2) * l.eval H (-(lam / 2)) := by rw [hA, mul_one]
      _ = 1 := hL

/-- Every `SuzukiTree.eval` is complex-analytic at `0`. -/
theorem analyticAt_eval [CStarAlgebra 𝔸] (H : α → 𝔸) (t : SuzukiTree α) :
    AnalyticAt ℂ (t.eval H) 0 := by
  have hexp_lin : ∀ (c : ℂ) (X : 𝔸), AnalyticAt ℂ (fun z : ℂ ↦ exp ((c * z) • X)) 0 := by
    intro c X
    have hexp : AnalyticAt ℂ (exp : 𝔸 → 𝔸) 0 := exp_analytic 0
    have hlin : AnalyticAt ℂ (fun z : ℂ ↦ (c * z) • X) 0 :=
      (analyticAt_const.mul analyticAt_id).smul analyticAt_const
    exact hexp.comp_of_eq hlin (by simp)
  induction t with
  | leaf a =>
    have heq : (leaf a).eval H = fun z : ℂ ↦ exp ((1 * z) • H a) := by
      ext z; rw [eval_leaf, one_mul]
    rw [heq]
    exact hexp_lin 1 (H a)
  | shallow a m ih =>
    have heq : (shallow a m).eval H =
        fun z : ℂ ↦ exp (((2⁻¹ : ℂ) * z) • H a) * m.eval H z * exp (((2⁻¹ : ℂ) * z) • H a) := by
      ext z
      rw [eval_shallow]
      have hdiv : z / 2 = (2⁻¹ : ℂ) * z := by ring
      rw [hdiv]
    rw [heq]
    exact ((hexp_lin 2⁻¹ (H a)).mul ih).mul (hexp_lin 2⁻¹ (H a))
  | wide l a r ihl ihr =>
    have hhalf_l : AnalyticAt ℂ (fun z : ℂ ↦ l.eval H (z / 2)) 0 := by
      have hlin : AnalyticAt ℂ (fun z : ℂ ↦ (2⁻¹ : ℂ) * z) 0 :=
        analyticAt_const.mul analyticAt_id
      have hc := ihl.comp_of_eq hlin (mul_zero _)
      refine hc.congr (Filter.Eventually.of_forall fun z ↦ ?_)
      simp only [Function.comp_def, div_eq_inv_mul]
    have hhalf_r : AnalyticAt ℂ (fun z : ℂ ↦ r.eval H (z / 2)) 0 := by
      have hlin : AnalyticAt ℂ (fun z : ℂ ↦ (2⁻¹ : ℂ) * z) 0 :=
        analyticAt_const.mul analyticAt_id
      have hc := ihr.comp_of_eq hlin (mul_zero _)
      refine hc.congr (Filter.Eventually.of_forall fun z ↦ ?_)
      simp only [Function.comp_def, div_eq_inv_mul]
    have hmid : AnalyticAt ℂ (fun z : ℂ ↦ exp (z • H a)) 0 := by
      simpa only [one_mul] using hexp_lin 1 (H a)
    have heq : (wide l a r).eval H =
        fun z : ℂ ↦ l.eval H (z / 2) * exp (z • H a) * r.eval H (z / 2) := by
      ext z; rw [eval_wide]
    rw [heq]
    exact (hhalf_l.mul hmid).mul hhalf_r

private lemma isSelfAdjoint_sum [CStarAlgebra 𝔸]
    {H : α → 𝔸} {s : Finset α} (hH : ∀ x ∈ s, IsSelfAdjoint (H x)) :
    IsSelfAdjoint (∑ x ∈ s, H x) := by
  rw [isSelfAdjoint_iff, star_sum]
  exact Finset.sum_congr rfl fun x hx ↦ (hH x hx).star_eq

/-- Universal `O(δt^3)` local commutator error bound for EVERY valid recursive second-order Suzuki
decomposition tree `t` (including shallow, wide, hybrid, fractional, and asymmetric trees) on
self-adjoint Hamiltonian terms `H : α → 𝔸` (`main.tex:75-77`, `130`, `346`):
`‖exp (-i δt ∑_{x ∈ s} H x) - t.eval H (-i δt)‖ ≤ δt^3 * t.errorConstant H s`. -/
theorem norm_timeEvol_sum_sub_eval_le [DecidableEq α] [CStarAlgebra 𝔸]
    {H : α → 𝔸} {s : Finset α} {t : SuzukiTree α}
    (ht : t.ValidFor s) (hH : ∀ x ∈ s, IsSelfAdjoint (H x)) {δt : ℝ} (hδt : 0 ≤ δt) :
    ‖timeEvol (∑ x ∈ s, H x) δt - t.eval H (-Complex.I * (δt : ℂ))‖ ≤
      δt ^ 3 * t.errorConstant H s := by
  induction t generalizing s δt with
  | leaf a =>
    rw [validFor_leaf_iff] at ht
    rw [ht, Finset.sum_singleton, eval_leaf, timeEvol_eq, sub_self, norm_zero,
      errorConstant_leaf, mul_zero]
  | shallow a m ih =>
    rw [validFor_shallow_iff] at ht
    set B : 𝔸 := ∑ b ∈ s.erase a, H b
    have hsum : ∑ x ∈ s, H x = H a + B := (Finset.add_sum_erase s H ht.1).symm
    have hHa : IsSelfAdjoint (H a) := hH a ht.1
    have hHB : IsSelfAdjoint B := isSelfAdjoint_sum fun x hx ↦ hH x (Finset.mem_of_mem_erase hx)
    have hstrang := norm_timeEvol_add_sub_strangStep_le_sharp hHa hHB hδt
    have hsub := ih ht.2 (fun x hx ↦ hH x (Finset.mem_of_mem_erase hx)) hδt
    have hdiv : (-Complex.I * (δt : ℂ)) / 2 = -Complex.I * ((δt / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hUa : exp (((-Complex.I * (δt : ℂ)) / 2) • H a) ∈ unitary 𝔸 := by
      rw [hdiv, ← timeEvol_eq]
      exact timeEvol_mem_unitary hHa (δt / 2)
    have hsplit : timeEvol (H a + B) δt - (shallow a m).eval H (-Complex.I * (δt : ℂ)) =
        (timeEvol (H a + B) δt - strangStep (H a) B (-Complex.I * (δt : ℂ))) +
          exp (((-Complex.I * (δt : ℂ)) / 2) • H a) *
            (timeEvol B δt - m.eval H (-Complex.I * (δt : ℂ))) *
            exp (((-Complex.I * (δt : ℂ)) / 2) • H a) := by
      rw [strangStep_eq, eval_shallow, timeEvol_eq B]
      noncomm_ring
    rw [hsum, hsplit, errorConstant_shallow, shallowLocalBound_eq]
    calc
      ‖(timeEvol (H a + B) δt - strangStep (H a) B (-Complex.I * (δt : ℂ))) +
          exp (((-Complex.I * (δt : ℂ)) / 2) • H a) *
            (timeEvol B δt - m.eval H (-Complex.I * (δt : ℂ))) *
            exp (((-Complex.I * (δt : ℂ)) / 2) • H a)‖
        ≤ ‖timeEvol (H a + B) δt - strangStep (H a) B (-Complex.I * (δt : ℂ))‖ +
          ‖exp (((-Complex.I * (δt : ℂ)) / 2) • H a) *
            (timeEvol B δt - m.eval H (-Complex.I * (δt : ℂ))) *
            exp (((-Complex.I * (δt : ℂ)) / 2) • H a)‖ := norm_add_le _ _
      _ = ‖timeEvol (H a + B) δt - strangStep (H a) B (-Complex.I * (δt : ℂ))‖ +
          ‖timeEvol B δt - m.eval H (-Complex.I * (δt : ℂ))‖ := by
        rw [CStarRing.norm_mul_mem_unitary _ hUa, CStarRing.norm_mem_unitary_mul _ hUa]
      _ ≤ (δt ^ 3 / 24) * localCommutatorBound (H a) B +
          δt ^ 3 * m.errorConstant H (s.erase a) := add_le_add hstrang hsub
      _ = δt ^ 3 * ((1 / 24 : ℝ) * localCommutatorBound (H a) B +
          m.errorConstant H (s.erase a)) := by ring
  | wide l a r ihl ihr =>
    rw [validFor_wide_iff] at ht
    set A : 𝔸 := ∑ b ∈ s.erase a, H b
    have hsum : ∑ x ∈ s, H x = A + H a := by
      rw [add_comm]
      exact (Finset.add_sum_erase s H ht.1).symm
    have hHa : IsSelfAdjoint (H a) := hH a ht.1
    have hHA : IsSelfAdjoint A := isSelfAdjoint_sum fun x hx ↦ hH x (Finset.mem_of_mem_erase hx)
    have hstrang := norm_timeEvol_add_sub_strangStep_le_sharp hHA hHa hδt
    have hδt2 : 0 ≤ δt / 2 := by linarith
    have hL := ihl ht.2.1 (fun x hx ↦ hH x (Finset.mem_of_mem_erase hx)) hδt2
    have hR := ihr ht.2.2 (fun x hx ↦ hH x (Finset.mem_of_mem_erase hx)) hδt2
    have hdiv : (-Complex.I * (δt : ℂ)) / 2 = -Complex.I * ((δt / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hE : timeEvol A (δt / 2) ∈ unitary 𝔸 := timeEvol_mem_unitary hHA (δt / 2)
    have hM : timeEvol (H a) δt ∈ unitary 𝔸 := timeEvol_mem_unitary hHa δt
    have hUL : l.eval H (-Complex.I * ((δt / 2 : ℝ) : ℂ)) ∈ unitary 𝔸 := by
      refine eval_mem_unitary ?_ (δt / 2)
      rw [validFor_termSet ht.2.1]
      exact fun x hx ↦ hH x (Finset.mem_of_mem_erase hx)
    have hsplit : timeEvol (A + H a) δt - (wide l a r).eval H (-Complex.I * (δt : ℂ)) =
        (timeEvol (A + H a) δt - strangStep A (H a) (-Complex.I * (δt : ℂ))) +
        ((timeEvol A (δt / 2) - l.eval H (-Complex.I * ((δt / 2 : ℝ) : ℂ))) *
          timeEvol (H a) δt * timeEvol A (δt / 2) +
        l.eval H (-Complex.I * ((δt / 2 : ℝ) : ℂ)) * timeEvol (H a) δt *
          (timeEvol A (δt / 2) - r.eval H (-Complex.I * ((δt / 2 : ℝ) : ℂ)))) := by
      rw [strangStep_eq, eval_wide, hdiv, timeEvol_eq A (δt / 2), timeEvol_eq (H a) δt]
      noncomm_ring
    rw [hsum, hsplit, errorConstant_wide, wideLocalBound_eq]
    calc
      ‖(timeEvol (A + H a) δt - strangStep A (H a) (-Complex.I * (δt : ℂ))) +
          ((timeEvol A (δt / 2) - l.eval H (-Complex.I * ((δt / 2 : ℝ) : ℂ))) *
            timeEvol (H a) δt * timeEvol A (δt / 2) +
          l.eval H (-Complex.I * ((δt / 2 : ℝ) : ℂ)) * timeEvol (H a) δt *
            (timeEvol A (δt / 2) - r.eval H (-Complex.I * ((δt / 2 : ℝ) : ℂ))))‖
        ≤ ‖timeEvol (A + H a) δt - strangStep A (H a) (-Complex.I * (δt : ℂ))‖ +
          (‖(timeEvol A (δt / 2) - l.eval H (-Complex.I * ((δt / 2 : ℝ) : ℂ))) *
              timeEvol (H a) δt * timeEvol A (δt / 2)‖ +
            ‖l.eval H (-Complex.I * ((δt / 2 : ℝ) : ℂ)) * timeEvol (H a) δt *
              (timeEvol A (δt / 2) - r.eval H (-Complex.I * ((δt / 2 : ℝ) : ℂ)))‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ = ‖timeEvol (A + H a) δt - strangStep A (H a) (-Complex.I * (δt : ℂ))‖ +
          (‖timeEvol A (δt / 2) - l.eval H (-Complex.I * ((δt / 2 : ℝ) : ℂ))‖ +
            ‖timeEvol A (δt / 2) - r.eval H (-Complex.I * ((δt / 2 : ℝ) : ℂ))‖) := by
          rw [CStarRing.norm_mul_mem_unitary _ hE, CStarRing.norm_mul_mem_unitary _ hM,
            mul_assoc, CStarRing.norm_mem_unitary_mul _ hUL,
            CStarRing.norm_mem_unitary_mul _ hM]
      _ ≤ (δt ^ 3 / 24) * localCommutatorBound A (H a) +
          ((δt / 2) ^ 3 * l.errorConstant H (s.erase a) +
            (δt / 2) ^ 3 * r.errorConstant H (s.erase a)) :=
          add_le_add hstrang (add_le_add hL hR)
      _ = δt ^ 3 * ((1 / 24 : ℝ) * localCommutatorBound A (H a) +
          (1 / 8 : ℝ) * (l.errorConstant H (s.erase a) + r.errorConstant H (s.erase a))) := by
          ring

/-- Universal `O(T^3 / r^2)` global error bound over `r ≥ 1` timesteps for EVERY valid recursive
second-order Suzuki decomposition tree (`main.tex:75-77`, `346`). -/
theorem norm_eval_pow_sub_timeEvol_sum_le [DecidableEq α] [CStarAlgebra 𝔸]
    {H : α → 𝔸} {s : Finset α} {t : SuzukiTree α}
    (ht : t.ValidFor s) (hH : ∀ x ∈ s, IsSelfAdjoint (H x))
    {T : ℝ} (hT : 0 ≤ T) {r : ℕ} (hr : 0 < r) :
    ‖t.eval H (-Complex.I * ((T / (r : ℝ) : ℝ) : ℂ)) ^ r -
        timeEvol (∑ x ∈ s, H x) T‖ ≤
      (T ^ 3 / (r : ℝ) ^ 2) * t.errorConstant H s := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hδt : 0 ≤ T / (r : ℝ) := div_nonneg hT hr_pos.le
  have hU : t.eval H (-Complex.I * ((T / (r : ℝ) : ℝ) : ℂ)) ∈ unitary 𝔸 := by
    refine eval_mem_unitary ?_ (T / r)
    rw [validFor_termSet ht]
    exact hH
  have hV : timeEvol (∑ x ∈ s, H x) (T / r) ∈ unitary 𝔸 :=
    timeEvol_mem_unitary (isSelfAdjoint_sum hH) (T / r)
  have hpow : timeEvol (∑ x ∈ s, H x) (T / r) ^ r = timeEvol (∑ x ∈ s, H x) T := by
    rw [timeEvol_pow, mul_div_cancel₀ T hr_pos.ne']
  rw [← hpow]
  calc
    ‖t.eval H (-Complex.I * ((T / (r : ℝ) : ℝ) : ℂ)) ^ r -
        timeEvol (∑ x ∈ s, H x) (T / r) ^ r‖
      ≤ (r : ℝ) * ‖t.eval H (-Complex.I * ((T / (r : ℝ) : ℝ) : ℂ)) -
          timeEvol (∑ x ∈ s, H x) (T / r)‖ :=
        norm_pow_sub_pow_le_of_mem_unitary hU hV r
    _ = (r : ℝ) * ‖timeEvol (∑ x ∈ s, H x) (T / r) -
          t.eval H (-Complex.I * ((T / (r : ℝ) : ℝ) : ℂ))‖ := by rw [norm_sub_rev]
    _ ≤ (r : ℝ) * ((T / (r : ℝ)) ^ 3 * t.errorConstant H s) :=
        mul_le_mul_of_nonneg_left (norm_timeEvol_sum_sub_eval_le ht hH hδt) hr_pos.le
    _ = (T ^ 3 / (r : ℝ) ^ 2) * t.errorConstant H s := by
        field_simp [hr_pos.ne']

/-- Any symmetric recursive second-order Suzuki decomposition serves as a valid building block
for the higher-order Suzuki recursion `eq:suzuki_recursion`, yielding `O(t^{2k + 1})` local
error at every order `k ≥ 1` (`main.tex:87-91`, `105`). -/
theorem suzukiHigherOrder_eval_isBigO [DecidableEq α] [CStarAlgebra 𝔸]
    {H : α → 𝔸} {s : Finset α} {t : SuzukiTree α}
    (ht : t.ValidFor s) (hsym : t.IsSymmetric) (hH : ∀ x ∈ s, IsSelfAdjoint (H x)) :
    ∀ {k : ℕ}, 1 ≤ k →
      (fun δt : ℝ ↦
        suzukiHigherOrder (fun z ↦ t.eval H (-Complex.I * z)) k (δt : ℂ) -
          timeEvol (∑ x ∈ s, H x) δt) =O[𝓝 0] (fun δt : ℝ ↦ δt ^ (2 * k + 1)) := by
  let S₂ : ℂ → 𝔸 := fun z ↦ t.eval H (-Complex.I * z)
  let G : 𝔸 := (-Complex.I) • (∑ x ∈ s, H x)
  have hAnal : AnalyticAt ℂ S₂ 0 := by
    have hlin : AnalyticAt ℂ (fun z : ℂ ↦ (-Complex.I) * z) 0 :=
      analyticAt_const.mul analyticAt_id
    exact (analyticAt_eval H t).comp_of_eq hlin (mul_zero _)
  have hrev : ∀ lam : ℂ, S₂ lam * S₂ (-lam) = 1 := by
    intro lam
    simp only [S₂, mul_neg]
    exact eval_mul_eval_neg H hsym (-Complex.I * lam)
  have hbase : (fun δt : ℝ ↦ S₂ (δt : ℂ) - exp ((δt : ℂ) • G)) =O[𝓝 0] (fun δt : ℝ ↦ δt ^ 3) := by
    refine IsBigO.of_bound (t.errorConstant H s) (Filter.Eventually.of_forall fun δt ↦ ?_)
    have hG_eq : ∀ u : ℝ, exp ((u : ℂ) • G) = timeEvol (∑ x ∈ s, H x) u := by
      intro u
      simp only [G, timeEvol_eq, smul_smul, mul_comm (u : ℂ) (-Complex.I)]
    rw [hG_eq δt]
    rcases le_or_gt 0 δt with hnonneg | hneg
    · rw [norm_sub_rev, Real.norm_eq_abs, abs_pow, abs_of_nonneg hnonneg, mul_comm]
      exact norm_timeEvol_sum_sub_eval_le ht hH hnonneg
    · have hpos : 0 ≤ -δt := by linarith
      have hbound := norm_timeEvol_sum_sub_eval_le ht hH hpos
      have hU : S₂ (δt : ℂ) ∈ unitary 𝔸 := by
        simpa only [S₂] using eval_mem_unitary (by rwa [validFor_termSet ht]) δt
      have hV : timeEvol (∑ x ∈ s, H x) (-δt) ∈ unitary 𝔸 :=
        timeEvol_mem_unitary (isSelfAdjoint_sum hH) (-δt)
      have hneg_eq : S₂ (δt : ℂ) - timeEvol (∑ x ∈ s, H x) δt =
          S₂ (δt : ℂ) * (timeEvol (∑ x ∈ s, H x) (-δt) - S₂ ((-δt : ℝ) : ℂ)) *
            timeEvol (∑ x ∈ s, H x) δt := by
        have h1 : S₂ (δt : ℂ) * S₂ ((-δt : ℝ) : ℂ) = 1 := by
          simpa only [Complex.ofReal_neg] using hrev (δt : ℂ)
        have h2 : timeEvol (∑ x ∈ s, H x) (-δt) * timeEvol (∑ x ∈ s, H x) δt = 1 :=
          timeEvol_neg_mul _ δt
        calc
          S₂ (δt : ℂ) - timeEvol (∑ x ∈ s, H x) δt
            = S₂ (δt : ℂ) * (timeEvol (∑ x ∈ s, H x) (-δt) * timeEvol (∑ x ∈ s, H x) δt) -
                (S₂ (δt : ℂ) * S₂ ((-δt : ℝ) : ℂ)) * timeEvol (∑ x ∈ s, H x) δt := by
              rw [h2, h1, mul_one, one_mul]
          _ = S₂ (δt : ℂ) * (timeEvol (∑ x ∈ s, H x) (-δt) - S₂ ((-δt : ℝ) : ℂ)) *
                timeEvol (∑ x ∈ s, H x) δt := by noncomm_ring
      have hVpos : timeEvol (∑ x ∈ s, H x) δt ∈ unitary 𝔸 :=
        timeEvol_mem_unitary (isSelfAdjoint_sum hH) δt
      rw [hneg_eq, CStarRing.norm_mul_mem_unitary _ hVpos, CStarRing.norm_mem_unitary_mul _ hU,
        Real.norm_eq_abs, abs_pow, abs_of_neg hneg, mul_comm]
      exact hbound
  intro k hk
  have hres := suzukiHigherOrder_isBigO hAnal hrev hbase hk
  refine hres.congr' (Filter.Eventually.of_forall fun δt ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  congr 1
  simp only [G, timeEvol_eq, smul_smul, mul_comm (δt : ℂ) (-Complex.I)]

end EvaluationAndBounds

end SuzukiTree

end Papers.arxiv_2505_04240
