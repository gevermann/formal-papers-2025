module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zunchen Huang, Chenglu Jin, "Approximate
   Optimal Active Learning of Decision Trees", arXiv:2512.03971,
   https://arxiv.org/abs/2512.03971. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Leaves
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log

/-!
# Full Binary Decision Tree Hypothesis Space

This module formalizes the hypothesis space `ℋ_{d,n}` of full (complete) binary decision trees of
depth `d` over `n` Boolean features from Section 2.1, Section 4 (Lemma 1), and the
Appendix of Zunchen Huang and Chenglu Jin, *Approximate Optimal Active Learning of Decision Trees*
(`arXiv:2512.03971`).

We build directly on the canonical `Cslib.DecisionTree` carrier and equip full trees of depth `d`
with 1-based heap indexing of their `2 ^ d - 1` internal nodes and `2 ^ d` leaves, matching the
branching convention of Section 4.3 (`x_i = true` goes left, `x_i = false` goes right) and the
node numbering of Section 5.

## Main definitions

* `Papers.arxiv_2512_03971.IsFullOfDepth`: predicate asserting that a `Cslib.DecisionTree` is a
  full binary tree of exact depth `d`.
* `Papers.arxiv_2512_03971.FullDecisionTree`: bundled full binary decision tree of depth `d`.
* `Papers.arxiv_2512_03971.InternalNode`, `Leaf`, `TreeNode`: 1-based heap-indexed internal
  nodes (`2 ^ d - 1`), leaves (`2 ^ d`), and all nodes (`2 ^ (d + 1) - 1`).
* `Papers.arxiv_2512_03971.FullDecisionTree.equivAssignments`: bijection between full binary
  decision trees and pairs of internal-node feature assignments and leaf-label assignments.
* `Papers.arxiv_2512_03971.FullDecisionTree.reaches`, `evalLeaf`: node reachability and reached
  leaf along the evaluation path of an input.

## Main results

* `Papers.arxiv_2512_03971.IsFullOfDepth.nodeCount_eq` and `leafCount_eq`: a full binary tree of
  depth `d` has `2 ^ d - 1` internal nodes (via `∑ k < d, 2 ^ k = 2 ^ d - 1`) and `2 ^ d` leaves.
* `card_fullDecisionTree_general` and `card_fullDecisionTree` (Lemma 1): `|ℋ_{d,n}| = n ^ (2 ^ d
  - 1) * 2 ^ (2 ^ d)`.
* `Papers.arxiv_2512_03971.FullDecisionTree.reaches_leftChild`, `reaches_rightChild`, and
  `eval_eq_leafAt_evalLeaf`: exact characterization of node reachability and tree evaluation.
-/

public section

namespace Papers.arxiv_2512_03971

open Cslib

/-- Internal node index of a full binary tree of depth `d` (`N_int = 2 ^ d - 1`).
Index `u : InternalNode d` corresponds to 1-based heap node `u.val + 1 ∈ {1, ..., 2 ^ d - 1}`. -/
abbrev InternalNode (d : ℕ) : Type := Fin (2 ^ d - 1)

/-- Leaf index of a full binary tree of depth `d` (`N_leaf = 2 ^ d`).
Index `v : Leaf d` corresponds to 1-based heap node `2 ^ d + v.val ∈ {2 ^ d, ..., 2 ^ (d + 1) - 1}`.
-/
abbrev Leaf (d : ℕ) : Type := Fin (2 ^ d)

/-- Node index (internal or leaf) of a full binary tree of depth `d` (`2 ^ (d + 1) - 1` nodes).
Index `w : TreeNode d` corresponds to 1-based heap node `w.val + 1`. -/
abbrev TreeNode (d : ℕ) : Type := Fin (2 ^ (d + 1) - 1)

private theorem two_pow_pos (k : ℕ) : 0 < 2 ^ k := Nat.two_pow_pos k

private theorem two_pow_succ_eq (d : ℕ) : 2 ^ (d + 1) = 2 * 2 ^ d := by
  rw [Nat.pow_succ, Nat.mul_comm]

/-- The root node (1-based heap index `1`, 0-based index `0`) of a full binary tree of depth `d`.
-/
@[expose] def rootNode (d : ℕ) : TreeNode d :=
  ⟨0, by
    have h : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
    omega⟩

/-- Embed an internal node `u` (1-based `u.val + 1`) into `TreeNode d`. -/
@[expose] def internalToNode {d : ℕ} (u : InternalNode d) : TreeNode d :=
  ⟨u.val, by
    have h := u.isLt
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
    omega⟩

/-- Embed a leaf `v` (1-based `2 ^ d + v.val`) into `TreeNode d`. -/
@[expose] def leafToNode {d : ℕ} (v : Leaf d) : TreeNode d :=
  ⟨2 ^ d - 1 + v.val, by
    have h := v.isLt
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
    omega⟩

/-- The left child (1-based index `2 * (u.val + 1)`) of an internal node `u`.
Under Section 4.3, the left child is taken when the tested feature evaluates to `true` (`1`). -/
@[expose] def leftChild {d : ℕ} (u : InternalNode d) : TreeNode d :=
  ⟨2 * u.val + 1, by
    have h := u.isLt
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
    omega⟩

/-- The right child (1-based index `2 * (u.val + 1) + 1`) of an internal node `u`.
Under Section 4.3, the right child is taken when the tested feature evaluates to `false` (`0`). -/
@[expose] def rightChild {d : ℕ} (u : InternalNode d) : TreeNode d :=
  ⟨2 * u.val + 2, by
    have h := u.isLt
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
    omega⟩

@[simp] theorem rootNode_val (d : ℕ) : (rootNode d).val = 0 := rfl

@[simp] theorem internalToNode_val {d : ℕ} (u : InternalNode d) :
    (internalToNode u).val = u.val := rfl

@[simp] theorem leafToNode_val {d : ℕ} (v : Leaf d) :
    (leafToNode v).val = 2 ^ d - 1 + v.val := rfl

@[simp] theorem leftChild_val {d : ℕ} (u : InternalNode d) :
    (leftChild u).val = 2 * u.val + 1 := rfl

@[simp] theorem rightChild_val {d : ℕ} (u : InternalNode d) :
    (rightChild u).val = 2 * u.val + 2 := rfl

theorem internalToNode_injective {d : ℕ} : Function.Injective (@internalToNode d) := by
  intro u₁ u₂ h
  exact Fin.ext (by simpa only [internalToNode_val] using congrArg Fin.val h)

theorem leafToNode_injective {d : ℕ} : Function.Injective (@leafToNode d) := by
  intro v₁ v₂ h
  have hv : 2 ^ d - 1 + v₁.val = 2 ^ d - 1 + v₂.val := congrArg Fin.val h
  exact Fin.ext (by omega)

theorem internalToNode_ne_leafToNode {d : ℕ} (u : InternalNode d) (v : Leaf d) :
    internalToNode u ≠ leafToNode v := by
  intro h
  have hv : u.val = 2 ^ d - 1 + v.val := congrArg Fin.val h
  have hu := u.isLt
  omega

/-- Every non-root node has a unique parent internal node of strictly smaller index, and is
either its left child or its right child. -/
theorem eq_leftChild_or_rightChild_of_ne_root {d : ℕ} {w : TreeNode d} (hw : w ≠ rootNode d) :
    ∃ u : InternalNode d,
      u.val < w.val ∧ (w = leftChild u ∨ w = rightChild u) := by
  have hw0 : 0 < w.val := by
    by_contra h0
    apply hw
    exact Fin.ext (by dsimp [rootNode]; omega)
  have hlt := w.isLt
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
  refine ⟨⟨(w.val - 1) / 2, by omega⟩, by dsimp; omega, ?_⟩
  by_cases hmod : (w.val - 1) % 2 = 0
  · left
    exact Fin.ext (by dsimp [leftChild]; omega)
  · right
    exact Fin.ext (by dsimp [rightChild]; omega)

/-- Partition of `TreeNode d` into internal nodes and leaves. -/
def treeNodeEquivSum (d : ℕ) : TreeNode d ≃ InternalNode d ⊕ Leaf d where
  toFun w :=
    if h : w.val < 2 ^ d - 1 then
      Sum.inl ⟨w.val, h⟩
    else
      Sum.inr ⟨w.val - (2 ^ d - 1), by
        have hw := w.isLt
        have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
        omega⟩
  invFun s :=
    match s with
    | Sum.inl u => internalToNode u
    | Sum.inr v => leafToNode v
  left_inv w := by
    by_cases h : w.val < 2 ^ d - 1
    · simp only [dite_eq_left h]
      exact Fin.ext rfl
    · simp only [dite_eq_right h]
      exact Fin.ext (by dsimp [leafToNode]; omega)
  right_inv s := by
    cases s with
    | inl u =>
      have hu : (internalToNode u).val < 2 ^ d - 1 := u.isLt
      simp only [dite_eq_left hu]
      rfl
    | inr v =>
      have hv : ¬ (leafToNode v).val < 2 ^ d - 1 := by
        simp only [leafToNode_val]
        omega
      simp only [dite_eq_right hv]
      exact congrArg Sum.inr (Fin.ext (by simp only [leafToNode_val]; omega))

/-- Sum of powers of 2 up to `d - 1`, matching the Appendix proof of Lemma 1:
`∑_{k=0}^{d-1} 2^k = 2^d - 1`. -/
theorem sum_two_pow_eq (d : ℕ) : ∑ k ∈ Finset.range d, 2 ^ k = 2 ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
    omega

/-- A `Cslib.DecisionTree` is a full (complete) binary decision tree of exact depth `d` when every
root-to-leaf path has length `d`. -/
@[expose] def IsFullOfDepth {ι β : Type*} : ℕ → DecisionTree ι β → Prop
  | 0, .leaf _ => True
  | 0, .node _ _ _ => False
  | _ + 1, .leaf _ => False
  | d + 1, .node _ ifFalse ifTrue => IsFullOfDepth d ifFalse ∧ IsFullOfDepth d ifTrue

@[simp] theorem isFullOfDepth_zero_leaf {ι β : Type*} (b : β) :
    IsFullOfDepth 0 (DecisionTree.leaf b : DecisionTree ι β) := trivial

@[simp] theorem isFullOfDepth_zero_node {ι β : Type*} (i : ι) (t₀ t₁ : DecisionTree ι β) :
    ¬ IsFullOfDepth 0 (DecisionTree.node i t₀ t₁) := id

@[simp] theorem isFullOfDepth_succ_leaf {ι β : Type*} (d : ℕ) (b : β) :
    ¬ IsFullOfDepth (d + 1) (DecisionTree.leaf b : DecisionTree ι β) := id

theorem isFullOfDepth_succ_node_iff {ι β : Type*} {d : ℕ} {i : ι} {t₀ t₁ : DecisionTree ι β} :
    IsFullOfDepth (d + 1) (DecisionTree.node i t₀ t₁) ↔
      IsFullOfDepth d t₀ ∧ IsFullOfDepth d t₁ := Iff.rfl

/-- Every full binary decision tree of depth `d` has `Cslib.DecisionTree.depth` equal to `d`. -/
theorem IsFullOfDepth.depth_eq {ι β : Type*} {d : ℕ} {t : DecisionTree ι β}
    (h : IsFullOfDepth d t) : t.depth = d := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf b => rfl
    | node i t₀ t₁ => exact False.elim h
  | succ d ih =>
    cases t with
    | leaf b => exact False.elim h
    | node i t₀ t₁ =>
      simp only [DecisionTree.depth_node, ih h.1, ih h.2, max_self]

/-- Every full binary decision tree of depth `d` has exactly `N_leaf = 2 ^ d` leaves
(Section 4, Appendix proof of Lemma 1). -/
theorem IsFullOfDepth.leafCount_eq {ι β : Type*} {d : ℕ} {t : DecisionTree ι β}
    (h : IsFullOfDepth d t) : t.leafCount = 2 ^ d := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf b => simp [DecisionTree.leafCount]
    | node i t₀ t₁ => exact False.elim h
  | succ d ih =>
    cases t with
    | leaf b => exact False.elim h
    | node i t₀ t₁ =>
      have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
      have hl : (DecisionTree.node i t₀ t₁).leafCount = t₀.leafCount + t₁.leafCount := rfl
      rw [hl, ih h.1, ih h.2]
      omega

/-- Every full binary decision tree of depth `d` has exactly `N_int = 2 ^ d - 1` internal nodes
(Section 4, Appendix proof of Lemma 1). -/
theorem IsFullOfDepth.nodeCount_eq {ι β : Type*} {d : ℕ} {t : DecisionTree ι β}
    (h : IsFullOfDepth d t) : t.nodeCount = 2 ^ d - 1 := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf b => simp [DecisionTree.nodeCount]
    | node i t₀ t₁ => exact False.elim h
  | succ d ih =>
    cases t with
    | leaf b => exact False.elim h
    | node i t₀ t₁ =>
      rw [DecisionTree.nodeCount_node, ih h.1, ih h.2]
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
      omega

/-- Bundled full (complete) binary decision tree of depth `d` over feature index type `ι` and
output label type `β`, wrapping `Cslib.DecisionTree ι β`. -/
@[ext]
structure FullDecisionTree (d : ℕ) (ι β : Type*) where
  /-- Underlying `Cslib.DecisionTree`. -/
  tree : DecisionTree ι β
  /-- Proof that `tree` is full of exact depth `d`. -/
  isFull : IsFullOfDepth d tree

namespace FullDecisionTree

variable {d : ℕ} {ι β : Type*}

/-- Evaluate a full binary decision tree on a Boolean feature vector `x : ι → Bool`. -/
@[expose] def eval (t : FullDecisionTree d ι β) (x : ι → Bool) : β :=
  t.tree.eval x

/-- A full decision tree computes `f` if its evaluation agrees with `f` on every input. -/
@[expose] def Computes (t : FullDecisionTree d ι β) (f : (ι → Bool) → β) : Prop :=
  t.tree.Computes f

theorem computes_iff {t : FullDecisionTree d ι β} {f : (ι → Bool) → β} :
    t.Computes f ↔ ∀ x, t.eval x = f x := Iff.rfl

/-- Construct a depth-`0` full decision tree (a single leaf with label `b`). -/
@[expose] def mkLeaf (b : β) : FullDecisionTree 0 ι β :=
  ⟨.leaf b, trivial⟩

/-- Construct a depth-`(d + 1)` full decision tree testing feature `i`, branching to `left` when
`x i = true` and `right` when `x i = false` (matching Section 4.3). -/
@[expose] def mkNode (i : ι) (left right : FullDecisionTree d ι β) :
    FullDecisionTree (d + 1) ι β :=
  ⟨.node i right.tree left.tree, ⟨right.isFull, left.isFull⟩⟩

@[simp] theorem eval_mkLeaf (b : β) (x : ι → Bool) :
    (mkLeaf (ι := ι) b).eval x = b := rfl

@[simp] theorem eval_mkNode (i : ι) (left right : FullDecisionTree d ι β) (x : ι → Bool) :
    (mkNode i left right).eval x = if x i then left.eval x else right.eval x := by
  cases hx : x i <;> simp [mkNode, eval, DecisionTree.eval_node, hx]

theorem depth_eq (t : FullDecisionTree d ι β) : t.tree.depth = d :=
  t.isFull.depth_eq

theorem leafCount_eq (t : FullDecisionTree d ι β) : t.tree.leafCount = 2 ^ d :=
  t.isFull.leafCount_eq

theorem nodeCount_eq (t : FullDecisionTree d ι β) : t.tree.nodeCount = 2 ^ d - 1 :=
  t.isFull.nodeCount_eq

/-! ### Heap-indexed path bijection and assignment coordinates -/

private def heapPath : ℕ → List Bool
  | 0 => []
  | 1 => []
  | m + 2 =>
    have : (m + 2) / 2 < m + 2 := by omega
    heapPath ((m + 2) / 2) ++ [((m + 2) % 2 == 0)]

private theorem heapPath_one : heapPath 1 = [] := by
  rw [heapPath]

private theorem heapPath_two_mul {m : ℕ} (hm : 1 ≤ m) :
    heapPath (2 * m) = heapPath m ++ [true] := by
  have hk : 2 * m = (2 * m - 2) + 2 := by omega
  rw [hk, heapPath]
  have hdiv : (2 * m - 2 + 2) / 2 = m := by omega
  have hmod : (2 * m - 2 + 2) % 2 = 0 := by omega
  simp only [hdiv, hmod, beq_self_eq_true]

private theorem heapPath_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) :
    heapPath (2 * m + 1) = heapPath m ++ [false] := by
  have hk : 2 * m + 1 = (2 * m - 1) + 2 := by omega
  rw [hk, heapPath]
  have hdiv : (2 * m - 1 + 2) / 2 = m := by omega
  have hmod : (2 * m - 1 + 2) % 2 = 1 := by omega
  rw [hdiv, hmod]
  rfl

private theorem length_heapPath {k m : ℕ} (hlo : 2 ^ k ≤ m) (hhi : m < 2 ^ (k + 1)) :
    (heapPath m).length = k := by
  induction k generalizing m with
  | zero =>
    have hm : m = 1 := by
      have : 2 ^ 0 = 1 := rfl
      have : 2 ^ 1 = 2 := rfl
      omega
    subst hm
    rw [heapPath_one]
    rfl
  | succ k ih =>
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := two_pow_succ_eq k
    have h3 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := two_pow_succ_eq (k + 1)
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hdiv_lo : 2 ^ k ≤ m / 2 := by omega
    have hdiv_hi : m / 2 < 2 ^ (k + 1) := by omega
    have hm_ge : 1 ≤ m / 2 := by omega
    rcases Nat.even_or_odd' m with ⟨q, hq | hq⟩
    · have hqm : q = m / 2 := by omega
      rw [hq, hqm, heapPath_two_mul hm_ge, List.length_append, List.length_singleton,
        ih hdiv_lo hdiv_hi]
    · have hqm : q = m / 2 := by omega
      rw [hq, hqm, heapPath_two_mul_add_one hm_ge, List.length_append, List.length_singleton,
        ih hdiv_lo hdiv_hi]

private theorem exists_level_of_pos {m : ℕ} (hm : 1 ≤ m) :
    ∃ k, 2 ^ k ≤ m ∧ m < 2 ^ (k + 1) := by
  refine ⟨Nat.log 2 m, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) m⟩

private theorem length_heapPath_lt_of_lt_two_pow {d m : ℕ} (h1 : 1 ≤ m) (h2 : m < 2 ^ d) :
    (heapPath m).length < d := by
  obtain ⟨k, hlo, hhi⟩ := exists_level_of_pos h1
  rw [length_heapPath hlo hhi]
  by_contra hk
  have hle : d ≤ k := Nat.le_of_not_lt hk
  have hpow : 2 ^ d ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hle
  omega

private def descend : DecisionTree ι β → List Bool → DecisionTree ι β
  | t, [] => t
  | .node _ ifFalse ifTrue, b :: bs => descend (if b then ifTrue else ifFalse) bs
  | .leaf b, _ :: _ => .leaf b

private theorem descend_append {d : ℕ} (t : DecisionTree ι β) (ht : IsFullOfDepth d t)
    (p q : List Bool) (hp : p.length ≤ d) :
    descend t (p ++ q) = descend (descend t p) q := by
  induction p generalizing d t with
  | nil => rfl
  | cons b bs ih =>
    cases d with
    | zero => simp at hp
    | succ d =>
      cases t with
      | leaf a => exact False.elim ht
      | node i t₀ t₁ =>
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hp
        cases b with
        | true => exact ih t₁ ht.2 hp
        | false => exact ih t₀ ht.1 hp

private theorem isFullOfDepth_descend {k d : ℕ} {t : DecisionTree ι β} {p : List Bool}
    (ht : IsFullOfDepth d t) (hp : p.length = k) (hk : k ≤ d) :
    IsFullOfDepth (d - k) (descend t p) := by
  induction p generalizing d k t with
  | nil =>
    cases hp
    simpa [descend] using ht
  | cons b bs ih =>
    cases k with
    | zero => simp at hp
    | succ k =>
      cases d with
      | zero => omega
      | succ d =>
        cases t with
        | leaf a => exact False.elim ht
        | node i t₀ t₁ =>
          simp only [List.length_cons, Nat.succ.injEq] at hp
          have hsub : d + 1 - (k + 1) = d - k := by omega
          rw [hsub]
          cases b with
          | true => exact ih ht.2 hp (by omega)
          | false => exact ih ht.1 hp (by omega)

private def extractFeature : (d : ℕ) → (t : DecisionTree ι β) → IsFullOfDepth d t →
    (p : List Bool) → p.length < d → ι
  | 0, _, _, _, hp => absurd hp (Nat.not_lt_zero _)
  | _ + 1, .leaf _, ht, _, _ => False.elim ht
  | _ + 1, .node i _ _, _, [], _ => i
  | d + 1, .node _ t₀ t₁, ht, b :: bs, hp =>
    if b then
      extractFeature d t₁ ht.2 bs (by simp at hp; omega)
    else
      extractFeature d t₀ ht.1 bs (by simp at hp; omega)

private def extractLeaf : (d : ℕ) → (t : DecisionTree ι β) → IsFullOfDepth d t →
    (p : List Bool) → p.length = d → β
  | 0, .leaf b, _, _, _ => b
  | 0, .node _ _ _, ht, _, _ => False.elim ht
  | _ + 1, .leaf _, ht, _, _ => False.elim ht
  | _ + 1, .node _ _ _, _, [], hp => by simp at hp
  | d + 1, .node _ t₀ t₁, ht, b :: bs, hp =>
    if b then
      extractLeaf d t₁ ht.2 bs (by simp at hp; omega)
    else
      extractLeaf d t₀ ht.1 bs (by simp at hp; omega)

/-- The feature tested at internal node `u` of a full binary decision tree `t`. -/
def featureAt (t : FullDecisionTree d ι β) (u : InternalNode d) : ι :=
  extractFeature d t.tree t.isFull (heapPath (u.val + 1))
    (length_heapPath_lt_of_lt_two_pow (by omega) (by
      have hu := u.isLt
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      omega))

/-- The output label stored at leaf `v` of a full binary decision tree `t`. -/
def leafAt (t : FullDecisionTree d ι β) (v : Leaf d) : β :=
  extractLeaf d t.tree t.isFull (heapPath (2 ^ d + v.val))
    (length_heapPath (by omega) (by
      have hv := v.isLt
      have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
      omega))

private theorem descend_eq_node_featureAt {d : ℕ} {t : DecisionTree ι β} (ht : IsFullOfDepth d t)
    {p : List Bool} (hp : p.length < d) :
    ∃ t₀ t₁, descend t p = .node (extractFeature d t ht p hp) t₀ t₁ := by
  induction p generalizing d t with
  | nil =>
    cases d with
    | zero => omega
    | succ d =>
      cases t with
      | leaf b => exact False.elim ht
      | node i t₀ t₁ => exact ⟨t₀, t₁, rfl⟩
  | cons b bs ih =>
    cases d with
    | zero => omega
    | succ d =>
      cases t with
      | leaf a => exact False.elim ht
      | node i t₀ t₁ =>
        cases b with
        | true =>
          simpa [descend, extractFeature] using ih ht.2 (by simp at hp; omega)
        | false =>
          simpa [descend, extractFeature] using ih ht.1 (by simp at hp; omega)

private theorem descend_eq_leaf_extractLeaf {d : ℕ} {t : DecisionTree ι β} (ht : IsFullOfDepth d t)
    {p : List Bool} (hp : p.length = d) :
    descend t p = .leaf (extractLeaf d t ht p hp) := by
  induction p generalizing d t with
  | nil =>
    cases d with
    | zero =>
      cases t with
      | leaf b => rfl
      | node i t₀ t₁ => exact False.elim ht
    | succ d => simp at hp
  | cons b bs ih =>
    cases d with
    | zero => simp at hp
    | succ d =>
      cases t with
      | leaf a => exact False.elim ht
      | node i t₀ t₁ =>
        cases b with
        | true =>
          simpa [descend, extractLeaf] using ih ht.2 (by simp at hp; omega)
        | false =>
          simpa [descend, extractLeaf] using ih ht.1 (by simp at hp; omega)

private def buildAux (d : ℕ) (f : InternalNode d → ι) (l : Leaf d → β) :
    (rem : ℕ) → (m : ℕ) → rem ≤ d → 2 ^ (d - rem) ≤ m → m < 2 ^ (d - rem + 1) →
    DecisionTree ι β
  | 0, m, _, hlo, hhi =>
    .leaf (l ⟨m - 2 ^ d, by
      simp only [Nat.sub_zero] at hlo hhi
      have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
      omega⟩)
  | r + 1, m, hrem, hlo, hhi =>
    have hpow : 2 ^ (d - (r + 1) + 1) ≤ 2 ^ d :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1 ≤ m := by
      have : 1 ≤ 2 ^ (d - (r + 1)) := Nat.one_le_two_pow
      omega
    have hu : m - 1 < 2 ^ d - 1 := by
      have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      omega
    have hsub : d - r = d - (r + 1) + 1 := by omega
    have h2lo : 2 ^ (d - r) ≤ 2 * m := by
      rw [hsub, two_pow_succ_eq]
      omega
    have h2hi_l : 2 * m < 2 ^ (d - r + 1) := by
      rw [hsub, two_pow_succ_eq (d - (r + 1) + 1)]
      omega
    have h2hi_r : 2 * m + 1 < 2 ^ (d - r + 1) := by
      rw [hsub, two_pow_succ_eq (d - (r + 1) + 1)]
      omega
    .node (f ⟨m - 1, hu⟩)
      (buildAux d f l r (2 * m + 1) (by omega) (by omega) h2hi_r)
      (buildAux d f l r (2 * m) (by omega) h2lo h2hi_l)

private theorem isFullOfDepth_buildAux (d : ℕ) (f : InternalNode d → ι) (l : Leaf d → β)
    (rem m : ℕ) (hrem : rem ≤ d) (hlo : 2 ^ (d - rem) ≤ m) (hhi : m < 2 ^ (d - rem + 1)) :
    IsFullOfDepth rem (buildAux d f l rem m hrem hlo hhi) := by
  induction rem generalizing m with
  | zero => trivial
  | succ r ih =>
    exact ⟨ih _ _ _ _, ih _ _ _ _⟩

/-- Construct a full binary decision tree of depth `d` from internal-node feature assignments `f`
and leaf output labels `l`. -/
def ofAssignments (f : InternalNode d → ι) (l : Leaf d → β) : FullDecisionTree d ι β :=
  ⟨buildAux d f l d 1 (le_refl d) (by simp) (by simp),
    isFullOfDepth_buildAux d f l d 1 (le_refl d) (by simp) (by simp)⟩

private def stepHeap (m : ℕ) (b : Bool) : ℕ :=
  if b then 2 * m else 2 * m + 1

private theorem foldl_stepHeap_heapPath {m : ℕ} (hm : 1 ≤ m) :
    (heapPath m).foldl stepHeap 1 = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      rw [heapPath_one]
      rfl
    · have hdiv_pos : 1 ≤ m / 2 := by omega
      have hdiv_lt : m / 2 < m := by omega
      rcases Nat.even_or_odd' m with ⟨q, hq | hq⟩
      · have hqm : q = m / 2 := by omega
        rw [hq, hqm, heapPath_two_mul hdiv_pos, List.foldl_append, ih (m / 2) hdiv_lt hdiv_pos]
        rfl
      · have hqm : q = m / 2 := by omega
        rw [hq, hqm, heapPath_two_mul_add_one hdiv_pos, List.foldl_append,
          ih (m / 2) hdiv_lt hdiv_pos]
        rfl

private theorem foldl_stepHeap_bounds {k m : ℕ} (p : List Bool)
    (hlo : 2 ^ k ≤ m) (hhi : m < 2 ^ (k + 1)) :
    2 ^ (k + p.length) ≤ p.foldl stepHeap m ∧
      p.foldl stepHeap m < 2 ^ (k + p.length + 1) := by
  induction p generalizing k m with
  | nil => simpa using ⟨hlo, hhi⟩
  | cons b bs ih =>
    have hstep_lo : 2 ^ (k + 1) ≤ stepHeap m b := by
      rw [two_pow_succ_eq]
      cases b <;> dsimp [stepHeap] <;> omega
    have hstep_hi : stepHeap m b < 2 ^ (k + 2) := by
      rw [two_pow_succ_eq (k + 1)]
      cases b <;> dsimp [stepHeap] <;> omega
    have hres := ih (k := k + 1) (m := stepHeap m b) hstep_lo hstep_hi
    have heq : k + 1 + bs.length = k + (b :: bs).length := by
      simp only [List.length_cons]
      omega
    simpa only [List.foldl_cons, heq] using hres

private theorem extractFeature_buildAux (d : ℕ) (f : InternalNode d → ι) (l : Leaf d → β)
    (rem m : ℕ) (hrem : rem ≤ d) (hlo : 2 ^ (d - rem) ≤ m) (hhi : m < 2 ^ (d - rem + 1))
    (p : List Bool) (hp : p.length < rem) :
    extractFeature rem (buildAux d f l rem m hrem hlo hhi)
      (isFullOfDepth_buildAux d f l rem m hrem hlo hhi) p hp =
      f ⟨p.foldl stepHeap m - 1, by
        have hb := foldl_stepHeap_bounds p hlo hhi
        have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have hpow : 2 ^ (d - rem + p.length + 1) ≤ 2 ^ d :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h1' : 1 ≤ 2 ^ (d - rem + p.length) := Nat.one_le_two_pow
        omega⟩ := by
  induction p generalizing rem m with
  | nil =>
    cases rem with
    | zero => omega
    | succ r => rfl
  | cons b bs ih =>
    cases rem with
    | zero => omega
    | succ r =>
      cases b with
      | true =>
        simpa [buildAux, extractFeature, stepHeap] using
          ih r (2 * m) (by omega) _ _ (by simp at hp; omega)
      | false =>
        simpa [buildAux, extractFeature, stepHeap] using
          ih r (2 * m + 1) (by omega) _ _ (by simp at hp; omega)

private theorem extractLeaf_buildAux (d : ℕ) (f : InternalNode d → ι) (l : Leaf d → β)
    (rem m : ℕ) (hrem : rem ≤ d) (hlo : 2 ^ (d - rem) ≤ m) (hhi : m < 2 ^ (d - rem + 1))
    (p : List Bool) (hp : p.length = rem) :
    extractLeaf rem (buildAux d f l rem m hrem hlo hhi)
      (isFullOfDepth_buildAux d f l rem m hrem hlo hhi) p hp =
      l ⟨p.foldl stepHeap m - 2 ^ d, by
        have hb := foldl_stepHeap_bounds p hlo hhi
        have heq : d - rem + p.length = d := by omega
        rw [heq] at hb
        have : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
        omega⟩ := by
  induction p generalizing rem m with
  | nil =>
    cases rem with
    | zero => rfl
    | succ r => simp at hp
  | cons b bs ih =>
    cases rem with
    | zero => simp at hp
    | succ r =>
      cases b with
      | true =>
        simpa [buildAux, extractLeaf, stepHeap] using
          ih r (2 * m) (by omega) _ _ (by simp at hp; omega)
      | false =>
        simpa [buildAux, extractLeaf, stepHeap] using
          ih r (2 * m + 1) (by omega) _ _ (by simp at hp; omega)

@[simp] theorem featureAt_ofAssignments (f : InternalNode d → ι) (l : Leaf d → β)
    (u : InternalNode d) :
    (ofAssignments f l).featureAt u = f u := by
  unfold featureAt ofAssignments
  rw [extractFeature_buildAux]
  congr 1
  apply Fin.ext
  have hfold := foldl_stepHeap_heapPath (m := u.val + 1) (by omega)
  dsimp only
  omega

@[simp] theorem leafAt_ofAssignments (f : InternalNode d → ι) (l : Leaf d → β) (v : Leaf d) :
    (ofAssignments f l).leafAt v = l v := by
  unfold leafAt ofAssignments
  rw [extractLeaf_buildAux]
  congr 1
  apply Fin.ext
  have hfold := foldl_stepHeap_heapPath (m := 2 ^ d + v.val) (by
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega)
  dsimp only
  omega

private theorem buildAux_eq_descend (t : FullDecisionTree d ι β) :
    ∀ (rem m : ℕ) (hrem : rem ≤ d) (hlo : 2 ^ (d - rem) ≤ m) (hhi : m < 2 ^ (d - rem + 1)),
      buildAux d t.featureAt t.leafAt rem m hrem hlo hhi = descend t.tree (heapPath m) := by
  intro rem
  induction rem with
  | zero =>
    intro m hrem hlo hhi
    simp only [Nat.sub_zero] at hlo hhi
    have hlen : (heapPath m).length = d := length_heapPath hlo hhi
    have hdesc := descend_eq_leaf_extractLeaf t.isFull hlen
    rw [hdesc]
    dsimp [buildAux, leafAt]
    congr 1
    have hm : 2 ^ d + (m - 2 ^ d) = m := by omega
    simp only [hm]
  | succ r ih =>
    intro m hrem hlo hhi
    have h1 : 1 ≤ m := by
      have : 1 ≤ 2 ^ (d - (r + 1)) := Nat.one_le_two_pow
      omega
    have hlen : (heapPath m).length = d - (r + 1) := length_heapPath hlo hhi
    have hlt : (heapPath m).length < d := by omega
    obtain ⟨t₀, t₁, hdesc⟩ := descend_eq_node_featureAt t.isFull hlt
    have hfull_sub : IsFullOfDepth (d - (d - (r + 1))) (descend t.tree (heapPath m)) :=
      isFullOfDepth_descend t.isFull hlen (by omega)
    have hfull_eq : d - (d - (r + 1)) = r + 1 := by omega
    rw [hfull_eq, hdesc] at hfull_sub
    have hleft_desc : descend t.tree (heapPath (2 * m)) = t₁ := by
      rw [heapPath_two_mul h1, descend_append t.tree t.isFull (heapPath m) [true] (by omega), hdesc]
      rfl
    have hright_desc : descend t.tree (heapPath (2 * m + 1)) = t₀ := by
      rw [heapPath_two_mul_add_one h1,
        descend_append t.tree t.isFull (heapPath m) [false] (by omega), hdesc]
      rfl
    rw [hdesc]
    dsimp [buildAux]
    congr 1
    · dsimp [featureAt]
      have hm_eq : m - 1 + 1 = m := by omega
      simp only [hm_eq]
    · rw [ih (2 * m + 1) _ _ _, hright_desc]
    · rw [ih (2 * m) _ _ _, hleft_desc]

@[simp] theorem ofAssignments_featureAt_leafAt (t : FullDecisionTree d ι β) :
    ofAssignments t.featureAt t.leafAt = t := by
  ext
  change buildAux d t.featureAt t.leafAt d 1 (le_refl d) (by simp) (by simp) = t.tree
  rw [buildAux_eq_descend t d 1 (le_refl d) (by simp) (by simp), heapPath_one]
  rfl

/-- Two full binary decision trees of depth `d` are equal iff they agree on all internal-node
feature assignments and all leaf labels. -/
theorem ext_assignments {t₁ t₂ : FullDecisionTree d ι β}
    (hf : ∀ u : InternalNode d, t₁.featureAt u = t₂.featureAt u)
    (hl : ∀ v : Leaf d, t₁.leafAt v = t₂.leafAt v) : t₁ = t₂ := by
  rw [← ofAssignments_featureAt_leafAt t₁, ← ofAssignments_featureAt_leafAt t₂]
  congr 1
  · exact funext hf
  · exact funext hl

/-- Bijection between full binary decision trees of depth `d` and pairs `(feature, leaf)` of
internal-node feature selections and leaf output assignments (Section 2.1, Appendix Lemma 1). -/
def equivAssignments (d : ℕ) (ι β : Type*) :
    FullDecisionTree d ι β ≃ (InternalNode d → ι) × (Leaf d → β) where
  toFun t := (t.featureAt, t.leafAt)
  invFun p := ofAssignments p.1 p.2
  left_inv := ofAssignments_featureAt_leafAt
  right_inv p := by
    ext u
    · exact featureAt_ofAssignments p.1 p.2 u
    · exact leafAt_ofAssignments p.1 p.2 u

instance instDecidableEq [DecidableEq ι] [DecidableEq β] :
    DecidableEq (FullDecisionTree d ι β) :=
  (equivAssignments d ι β).decidableEq

instance instFintype [Fintype ι] [Fintype β] :
    Fintype (FullDecisionTree d ι β) :=
  Fintype.ofEquiv _ (equivAssignments d ι β).symm

/-! ### Reachability and evaluation along the unique root-to-leaf path -/

private def evalPathAux (t : FullDecisionTree d ι β) (x : ι → Bool) :
    (k : ℕ) → k ≤ d → { m : ℕ // 2 ^ k ≤ m ∧ m < 2 ^ (k + 1) }
  | 0, _ => ⟨1, by simp, by simp⟩
  | k + 1, hk =>
    let prev := evalPathAux t x k (by omega)
    have hpow : 2 ^ (k + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hk
    have h1 : 1 ≤ prev.1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    have hu : prev.1 - 1 < 2 ^ d - 1 := by
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      omega
    let u : InternalNode d := ⟨prev.1 - 1, hu⟩
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := two_pow_succ_eq k
    have h3 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := two_pow_succ_eq (k + 1)
    if x (t.featureAt u) then
      ⟨2 * prev.1, by omega, by omega⟩
    else
      ⟨2 * prev.1 + 1, by omega, by omega⟩

private theorem eval_eq_descend_evalPathAux (t : FullDecisionTree d ι β) (x : ι → Bool)
    (k : ℕ) (hk : k ≤ d) :
    t.eval x = (descend t.tree (heapPath (evalPathAux t x k hk).1)).eval x := by
  induction k with
  | zero =>
    dsimp [evalPathAux]
    rw [heapPath_one]
    rfl
  | succ k ih =>
    rw [ih (by omega)]
    set prev := evalPathAux t x k (by omega)
    have h1 : 1 ≤ prev.1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    have hlen : (heapPath prev.1).length = k := length_heapPath prev.2.1 prev.2.2
    have hlt : (heapPath prev.1).length < d := by omega
    obtain ⟨t₀, t₁, hdesc⟩ := descend_eq_node_featureAt t.isFull hlt
    have hfeat : extractFeature d t.tree t.isFull (heapPath prev.1) hlt =
        t.featureAt ⟨prev.1 - 1, by
          have hpow : 2 ^ (k + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hk
          have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
          omega⟩ := by
      dsimp [featureAt]
      have hm : prev.1 - 1 + 1 = prev.1 := by omega
      simp only [hm]
    have hleft_desc : descend t.tree (heapPath (2 * prev.1)) = t₁ := by
      rw [heapPath_two_mul h1, descend_append t.tree t.isFull (heapPath prev.1) [true] (by omega),
        hdesc]
      rfl
    have hright_desc : descend t.tree (heapPath (2 * prev.1 + 1)) = t₀ := by
      rw [heapPath_two_mul_add_one h1,
        descend_append t.tree t.isFull (heapPath prev.1) [false] (by omega), hdesc]
      rfl
    rw [hdesc, DecisionTree.eval_node, hfeat]
    dsimp only [evalPathAux]
    cases hx : x (t.featureAt ⟨prev.1 - 1, _⟩)
    · rw [Bool.cond_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (congrArg (fun tr => tr.eval x) hright_desc).symm
    · rw [Bool.cond_true]
      simp only [↓reduceIte]
      exact (congrArg (fun tr => tr.eval x) hleft_desc).symm

/-- The unique leaf of `t` reached when evaluating input `x : ι → Bool`. -/
def evalLeaf (t : FullDecisionTree d ι β) (x : ι → Bool) : Leaf d :=
  ⟨(evalPathAux t x d (le_refl d)).1 - 2 ^ d, by
    have hb := (evalPathAux t x d (le_refl d)).2
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
    omega⟩

private theorem extractLeaf_congr {d : ℕ} {t : DecisionTree ι β} (ht : IsFullOfDepth d t)
    {p₁ p₂ : List Bool} (hp₁ : p₁.length = d) (hp₂ : p₂.length = d) (h : p₁ = p₂) :
    extractLeaf d t ht p₁ hp₁ = extractLeaf d t ht p₂ hp₂ := by
  subst h
  rfl

/-- Evaluating `t` on `x` returns the label stored at the unique leaf `t.evalLeaf x`. -/
theorem eval_eq_leafAt_evalLeaf (t : FullDecisionTree d ι β) (x : ι → Bool) :
    t.eval x = t.leafAt (t.evalLeaf x) := by
  rw [eval_eq_descend_evalPathAux t x d (le_refl d)]
  have hlo : 2 ^ d ≤ (evalPathAux t x d (le_refl d)).1 := (evalPathAux t x d (le_refl d)).2.1
  have hhi : (evalPathAux t x d (le_refl d)).1 < 2 ^ (d + 1) := (evalPathAux t x d (le_refl d)).2.2
  have hlen : (heapPath (evalPathAux t x d (le_refl d)).1).length = d := length_heapPath hlo hhi
  rw [descend_eq_leaf_extractLeaf t.isFull hlen, DecisionTree.eval_leaf]
  dsimp only [leafAt, evalLeaf]
  apply extractLeaf_congr
  congr 1
  omega

private theorem log_two_lt_of_treeNode {d : ℕ} (w : TreeNode d) :
    Nat.log 2 (w.val + 1) ≤ d := by
  have hw := w.isLt
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
  have hlt : w.val + 1 < 2 ^ (d + 1) := by omega
  by_contra hgt
  have hle : d + 1 ≤ Nat.log 2 (w.val + 1) := by omega
  have hpow : 2 ^ (d + 1) ≤ 2 ^ Nat.log 2 (w.val + 1) := Nat.pow_le_pow_right (by decide) hle
  have hlog : 2 ^ Nat.log 2 (w.val + 1) ≤ w.val + 1 := Nat.pow_log_le_self 2 (by omega)
  omega

private theorem evalPathAux_proof_irrel (t : FullDecisionTree d ι β) (x : ι → Bool)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ d) (hk₂ : k₂ ≤ d) (h : k₁ = k₂) :
    (evalPathAux t x k₁ hk₁).1 = (evalPathAux t x k₂ hk₂).1 := by
  subst h
  rfl

private theorem evalPathAux_succ_val (t : FullDecisionTree d ι β) (x : ι → Bool)
    (k : ℕ) (hk : k + 1 ≤ d)
    (hprev : (evalPathAux t x k (by omega)).1 - 1 < 2 ^ d - 1) :
    (evalPathAux t x (k + 1) hk).1 =
      if x (t.featureAt ⟨(evalPathAux t x k (by omega)).1 - 1, hprev⟩) then
        2 * (evalPathAux t x k (by omega)).1
      else
        2 * (evalPathAux t x k (by omega)).1 + 1 := by
  dsimp only [evalPathAux]
  split_ifs <;> rfl

/-- Indicator `R_w(x)` (Section 4.3): `true` iff evaluating `t` on `x` visits node `w`. -/
def reaches (t : FullDecisionTree d ι β) (x : ι → Bool) (w : TreeNode d) : Bool :=
  decide (w.val + 1 = (evalPathAux t x (Nat.log 2 (w.val + 1)) (log_two_lt_of_treeNode w)).1)

@[simp] theorem reaches_root (t : FullDecisionTree d ι β) (x : ι → Bool) :
    t.reaches x (rootNode d) = true := by
  have hlog : Nat.log 2 ((rootNode d).val + 1) = 0 := Nat.log_one_right 2
  simp only [reaches, decide_eq_true_eq]
  rw [evalPathAux_proof_irrel t x _ (Nat.zero_le d) hlog]
  rfl

private theorem log_two_two_mul {m : ℕ} (hm : 1 ≤ m) :
    Nat.log 2 (2 * m) = Nat.log 2 m + 1 := by
  rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)]

private theorem log_two_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) :
    Nat.log 2 (2 * m + 1) = Nat.log 2 m + 1 := by
  have hlo : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m + 1 := by
    rw [two_pow_succ_eq]
    have := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
    omega
  have hhi : 2 * m + 1 < 2 ^ (Nat.log 2 m + 2) := by
    rw [two_pow_succ_eq (Nat.log 2 m + 1)]
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    omega
  exact le_antisymm
    (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hhi))
    (Nat.le_log_of_pow_le (by decide) hlo)

/-- Exact left-child reachability equivalence (Section 4.3):
`R_{left(u)}(x) ↔ R_u(x) ∧ x_{T_u}`. -/
@[simp] theorem reaches_leftChild (t : FullDecisionTree d ι β) (x : ι → Bool)
    (u : InternalNode d) :
    t.reaches x (leftChild u) = (t.reaches x (internalToNode u) && x (t.featureAt u)) := by
  have hm1 : 1 ≤ u.val + 1 := by omega
  have hval : (leftChild u).val + 1 = 2 * (u.val + 1) := by dsimp [leftChild]; omega
  have hlog : Nat.log 2 ((leftChild u).val + 1) = Nat.log 2 (u.val + 1) + 1 := by
    rw [hval, log_two_two_mul hm1]
  have hk_lt : Nat.log 2 (u.val + 1) + 1 ≤ d := by
    rw [← hlog]
    exact log_two_lt_of_treeNode (leftChild u)
  have hk_le : Nat.log 2 (u.val + 1) ≤ d := by omega
  have hlog_u : Nat.log 2 ((internalToNode u).val + 1) = Nat.log 2 (u.val + 1) := rfl
  have hprev_lt : (evalPathAux t x (Nat.log 2 (u.val + 1)) hk_le).1 - 1 < 2 ^ d - 1 := by
    have hhi := (evalPathAux t x (Nat.log 2 (u.val + 1)) hk_le).2.2
    have hlo := (evalPathAux t x (Nat.log 2 (u.val + 1)) hk_le).2.1
    have hpow : 2 ^ (Nat.log 2 (u.val + 1) + 1) ≤ 2 ^ d :=
      Nat.pow_le_pow_right (by decide) hk_lt
    have h1 : 1 ≤ 2 ^ (Nat.log 2 (u.val + 1)) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  rw [Bool.eq_iff_iff]
  simp only [reaches, Bool.and_eq_true, decide_eq_true_eq]
  rw [evalPathAux_proof_irrel t x _ hk_lt hlog,
    evalPathAux_proof_irrel t x _ hk_le hlog_u,
    evalPathAux_succ_val t x (Nat.log 2 (u.val + 1)) hk_lt hprev_lt,
    hval, internalToNode_val]
  set p := (evalPathAux t x (Nat.log 2 (u.val + 1)) hk_le).1
  constructor
  · intro h
    by_cases hx : x (t.featureAt ⟨p - 1, hprev_lt⟩) = true
    · rw [ite_eq_left hx] at h
      have hpeq : u.val + 1 = p := by omega
      refine ⟨hpeq, ?_⟩
      have hu_eq : (⟨p - 1, hprev_lt⟩ : InternalNode d) = u := Fin.ext (by dsimp only; omega)
      rwa [← hu_eq]
    · rw [ite_eq_right hx] at h
      omega
  · rintro ⟨hpeq, hx⟩
    have hu_eq : (⟨p - 1, hprev_lt⟩ : InternalNode d) = u := Fin.ext (by dsimp only; omega)
    rw [hu_eq, ite_eq_left hx]
    omega

/-- Exact right-child reachability equivalence (Section 4.3):
`R_{right(u)}(x) ↔ R_u(x) ∧ ¬x_{T_u}`. -/
@[simp] theorem reaches_rightChild (t : FullDecisionTree d ι β) (x : ι → Bool)
    (u : InternalNode d) :
    t.reaches x (rightChild u) = (t.reaches x (internalToNode u) && !x (t.featureAt u)) := by
  have hm1 : 1 ≤ u.val + 1 := by omega
  have hval : (rightChild u).val + 1 = 2 * (u.val + 1) + 1 := by dsimp [rightChild]; omega
  have hlog : Nat.log 2 ((rightChild u).val + 1) = Nat.log 2 (u.val + 1) + 1 := by
    rw [hval, log_two_two_mul_add_one hm1]
  have hk_lt : Nat.log 2 (u.val + 1) + 1 ≤ d := by
    rw [← hlog]
    exact log_two_lt_of_treeNode (rightChild u)
  have hk_le : Nat.log 2 (u.val + 1) ≤ d := by omega
  have hlog_u : Nat.log 2 ((internalToNode u).val + 1) = Nat.log 2 (u.val + 1) := rfl
  have hprev_lt : (evalPathAux t x (Nat.log 2 (u.val + 1)) hk_le).1 - 1 < 2 ^ d - 1 := by
    have hhi := (evalPathAux t x (Nat.log 2 (u.val + 1)) hk_le).2.2
    have hlo := (evalPathAux t x (Nat.log 2 (u.val + 1)) hk_le).2.1
    have hpow : 2 ^ (Nat.log 2 (u.val + 1) + 1) ≤ 2 ^ d :=
      Nat.pow_le_pow_right (by decide) hk_lt
    have h1 : 1 ≤ 2 ^ (Nat.log 2 (u.val + 1)) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  rw [Bool.eq_iff_iff]
  simp only [reaches, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  rw [evalPathAux_proof_irrel t x _ hk_lt hlog,
    evalPathAux_proof_irrel t x _ hk_le hlog_u,
    evalPathAux_succ_val t x (Nat.log 2 (u.val + 1)) hk_lt hprev_lt,
    hval, internalToNode_val]
  set p := (evalPathAux t x (Nat.log 2 (u.val + 1)) hk_le).1
  constructor
  · intro h
    by_cases hx : x (t.featureAt ⟨p - 1, hprev_lt⟩) = true
    · rw [ite_eq_left hx] at h
      omega
    · rw [ite_eq_right hx] at h
      have hpeq : u.val + 1 = p := by omega
      refine ⟨hpeq, ?_⟩
      have hu_eq : (⟨p - 1, hprev_lt⟩ : InternalNode d) = u := Fin.ext (by dsimp only; omega)
      rw [← hu_eq]
      exact Bool.eq_false_iff.mpr hx
  · rintro ⟨hpeq, hx⟩
    have hu_eq : (⟨p - 1, hprev_lt⟩ : InternalNode d) = u := Fin.ext (by dsimp only; omega)
    rw [hu_eq, ite_eq_right (by simp [hx])]
    omega

/-- A leaf `v` is reached by `x` in `t` if and only if `v = t.evalLeaf x`. -/
theorem reaches_leafToNode_iff (t : FullDecisionTree d ι β) (x : ι → Bool) (v : Leaf d) :
    t.reaches x (leafToNode v) = true ↔ v = t.evalLeaf x := by
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
  have hval : (leafToNode v).val + 1 = 2 ^ d + v.val := by
    dsimp [leafToNode]
    omega
  have hlog : Nat.log 2 ((leafToNode v).val + 1) = d := by
    rw [hval]
    have hv := v.isLt
    exact le_antisymm
      (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by omega)))
      (Nat.le_log_of_pow_le (by decide) (by omega))
  simp only [reaches, decide_eq_true_eq]
  rw [evalPathAux_proof_irrel t x _ (le_refl d) hlog, hval]
  have hres := (evalPathAux t x d (le_refl d)).2
  constructor
  · intro h
    exact Fin.ext (by dsimp [evalLeaf]; omega)
  · intro h
    have hv : v.val = (evalPathAux t x d (le_refl d)).1 - 2 ^ d := congrArg Fin.val h
    omega

/-- Every input `x` reaches a unique leaf of `t`, whose label is `t.eval x`. -/
theorem existsUnique_reaches_leaf (t : FullDecisionTree d ι β) (x : ι → Bool) :
    ∃! v : Leaf d, t.reaches x (leafToNode v) = true :=
  ⟨t.evalLeaf x, (t.reaches_leafToNode_iff x _).mpr rfl,
    fun _ hv => (t.reaches_leafToNode_iff x _).mp hv⟩

end FullDecisionTree

/-- General cardinality formula for full binary decision trees of depth `d` over arbitrary finite
feature type `ι` and finite label type `β`. -/
theorem card_fullDecisionTree_general (d : ℕ) (ι β : Type*) [Fintype ι] [Fintype β] :
    Fintype.card (FullDecisionTree d ι β) =
      (Fintype.card ι) ^ (2 ^ d - 1) * (Fintype.card β) ^ (2 ^ d) := by
  rw [Fintype.card_congr (FullDecisionTree.equivAssignments d ι β), Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- **Lemma 1 (`\label{lem}`, Section 4 & Appendix of `arXiv:2512.03971`)**:
The number of distinct full (complete) binary decision trees of depth `d` over `n` Boolean
features with Boolean leaf outputs is `|ℋ_{d,n}| = n ^ (2 ^ d - 1) * 2 ^ (2 ^ d)`. -/
theorem card_fullDecisionTree (d n : ℕ) :
    Fintype.card (FullDecisionTree d (Fin n) Bool) = n ^ (2 ^ d - 1) * 2 ^ (2 ^ d) := by
  rw [card_fullDecisionTree_general, Fintype.card_fin, Fintype.card_bool]

end Papers.arxiv_2512_03971

