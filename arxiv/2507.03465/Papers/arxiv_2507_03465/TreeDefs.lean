module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kord Eickmeyer, Georg Schindling, "Deciding
   Sparseness of Regular Languages of Finite Trees and Infinite Words", arXiv:2507.03465,
   https://arxiv.org/abs/2507.03465. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Tree.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.OrderClosed

/-!
# Binary Tree Languages, Tree Automata, and Uniform Tree Density

This module formalizes the foundational definitions and basic lemmas for finite `Σ`-labelled binary
trees, tree languages, bottom-up tree automata, and asymptotic uniform tree density from
Section 2.2 and Section 2.3 of Eickmeyer and Schindling, *Deciding Sparseness of Regular Languages
of Finite Trees and Infinite Words* (`arXiv:2507.03465`).

## Main definitions

* `Papers.arxiv_2507_03465.IsSubtree`: the subtree relation `S ⪯ T` on `BinaryTree α`.
* `Papers.arxiv_2507_03465.conc`, `rightMul`, `leftMul`, `rightQuot`, `leftQuot`, `iterQuot`:
  tree concatenation and quotient operations `L T`, `T L`, `L T⁻¹`, `T⁻¹ L`, and
  `L [Tₖ, ..., T₁]⁻¹`.
* `Papers.arxiv_2507_03465.labelledTreesOfSize`: the finite set `ℬ_n^Σ` of `n`-node
  `Σ`-labelled binary trees.
* `Papers.arxiv_2507_03465.probTree`, `probLimSup`, `HasAsymptoticDensity`, `IsSparseTreeLang`:
  uniform distribution `ℙ_n`, upper asymptotic density `ℙ̄_lim`, asymptotic density `ℙ_lim`,
  and sparseness of tree languages.
* `Papers.arxiv_2507_03465.TreeAutomaton`, `DetTreeAutomaton`: nondeterministic and complete
  deterministic bottom-up finite tree automata, runs, reachability, reducedness, and sinks.

## Main results

* `Papers.arxiv_2507_03465.card_labelledTreesOfSize`: `|ℬ_n^Σ| = C_n · |Σ|^n`.
* `Papers.arxiv_2507_03465.lem_trees_uniform`: Lemma 2.2 (`lem:trees:uniform`) of the paper.
* `Papers.arxiv_2507_03465.isRegularTreeLang_iff_exists_reduced_det`: every regular tree
  language is recognized by a finite reduced complete deterministic tree automaton.
-/

public section

namespace Papers.arxiv_2507_03465

open Filter Finset Set
open scoped Topology

/-! ### Binary Trees, Paths, and Subtrees -/

/-- Directions for navigating nodes of a binary tree (`l` and `r` in Section 2.2). -/
inductive Dir : Type
  | left : Dir
  | right : Dir
  deriving DecidableEq, Repr

/-- The subtree of `t` rooted at path `u : List Dir` (`T(u)` in Section 2.2), returning `nil` if
`u` leaves the domain of `t`. -/
def subtreeAt {α : Type*} : BinaryTree α → List Dir → BinaryTree α
  | t, [] => t
  | .nil, _ :: _ => .nil
  | .node _ l _, .left :: u => subtreeAt l u
  | .node _ _ r, .right :: u => subtreeAt r u

@[simp]
theorem subtreeAt_nil_path {α : Type*} (t : BinaryTree α) : subtreeAt t [] = t := by
  cases t <;> rfl

@[simp]
theorem subtreeAt_nil_tree {α : Type*} (u : List Dir) :
    subtreeAt (.nil : BinaryTree α) u = .nil := by
  cases u <;> rfl

@[simp]
theorem subtreeAt_node_left {α : Type*} (a : α) (l r : BinaryTree α) (u : List Dir) :
    subtreeAt (.node a l r) (.left :: u) = subtreeAt l u := by
  rw [subtreeAt]

@[simp]
theorem subtreeAt_node_right {α : Type*} (a : α) (l r : BinaryTree α) (u : List Dir) :
    subtreeAt (.node a l r) (.right :: u) = subtreeAt r u := by
  rw [subtreeAt]

theorem subtreeAt_append {α : Type*} (t : BinaryTree α) (u v : List Dir) :
    subtreeAt t (u ++ v) = subtreeAt (subtreeAt t u) v := by
  induction u generalizing t with
  | nil => simp
  | cons d u ih =>
    cases t with
    | nil => simp
    | node a l r =>
      cases d <;> simp [ih]

/-- The root label of `t`, if `t` is nonempty. -/
def rootLabel {α : Type*} : BinaryTree α → Option α
  | .nil => none
  | .node a _ _ => some a

@[simp]
theorem rootLabel_nil {α : Type*} : rootLabel (.nil : BinaryTree α) = none := by
  rw [rootLabel]

@[simp]
theorem rootLabel_node {α : Type*} (a : α) (l r : BinaryTree α) :
    rootLabel (.node a l r) = some a := by
  rw [rootLabel]

/-- The label of node `u` in `t`, or `none` if `u` is not a node of `t`. -/
def nodeLabel {α : Type*} (t : BinaryTree α) (u : List Dir) : Option α :=
  rootLabel (subtreeAt t u)

@[simp]
theorem nodeLabel_nil_tree {α : Type*} (u : List Dir) :
    nodeLabel (.nil : BinaryTree α) u = none := by
  simp [nodeLabel]

@[simp]
theorem nodeLabel_nil_path {α : Type*} (t : BinaryTree α) :
    nodeLabel t [] = rootLabel t := by
  simp [nodeLabel]

/-- The subtree relation `S ⪯ T` on `Σ`-labelled binary trees (Section 2.2). -/
inductive IsSubtree {α : Type*} : BinaryTree α → BinaryTree α → Prop
  | refl (t : BinaryTree α) : IsSubtree t t
  | left {s a l r} : IsSubtree s l → IsSubtree s (.node a l r)
  | right {s a l r} : IsSubtree s r → IsSubtree s (.node a l r)

@[simp]
theorem isSubtree_refl {α : Type*} (t : BinaryTree α) : IsSubtree t t :=
  IsSubtree.refl t

theorem isSubtree_trans {α : Type*} {r s t : BinaryTree α}
    (hrs : IsSubtree r s) (hst : IsSubtree s t) : IsSubtree r t := by
  induction hst with
  | refl => exact hrs
  | left _ ih => exact IsSubtree.left ih
  | right _ ih => exact IsSubtree.right ih

@[simp]
theorem nil_isSubtree {α : Type*} (t : BinaryTree α) : IsSubtree .nil t := by
  induction t with
  | nil => exact IsSubtree.refl .nil
  | node _ _ _ ihl _ => exact IsSubtree.left ihl

theorem isSubtree_nil_iff {α : Type*} {s : BinaryTree α} : IsSubtree s .nil ↔ s = .nil := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact IsSubtree.refl .nil

theorem isSubtree_node_iff {α : Type*} {s : BinaryTree α} {a : α} {l r : BinaryTree α} :
    IsSubtree s (.node a l r) ↔ s = .node a l r ∨ IsSubtree s l ∨ IsSubtree s r := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | left hl => exact Or.inr (Or.inl hl)
    | right hr => exact Or.inr (Or.inr hr)
  · rintro (rfl | hl | hr)
    · exact IsSubtree.refl _
    · exact IsSubtree.left hl
    · exact IsSubtree.right hr

theorem isSubtree_numNodes_le {α : Type*} {s t : BinaryTree α} (h : IsSubtree s t) :
    s.numNodes ≤ t.numNodes := by
  induction h with
  | refl => exact le_rfl
  | left _ ih => simp only [BinaryTree.numNodes]; omega
  | right _ ih => simp only [BinaryTree.numNodes]; omega

theorem isSubtree_antisymm {α : Type*} {s t : BinaryTree α}
    (hst : IsSubtree s t) (hts : IsSubtree t s) : s = t := by
  cases hst with
  | refl => rfl
  | left hl =>
    have h1 := isSubtree_numNodes_le hl
    have h2 := isSubtree_numNodes_le hts
    simp only [BinaryTree.numNodes] at h2
    omega
  | right hr =>
    have h1 := isSubtree_numNodes_le hr
    have h2 := isSubtree_numNodes_le hts
    simp only [BinaryTree.numNodes] at h2
    omega

/-- Path-based characterization of `IsSubtree`: `S ⪯ T` iff `S = T(u)` for some `u ∈ {l, r}*`,
matching Section 2.2 of the paper. -/
theorem isSubtree_iff_exists_subtreeAt {α : Type*} {s t : BinaryTree α} :
    IsSubtree s t ↔ ∃ u : List Dir, subtreeAt t u = s := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], subtreeAt_nil_path _⟩
    | left _ ih =>
      obtain ⟨u, hu⟩ := ih
      exact ⟨.left :: u, by simpa using hu⟩
    | right _ ih =>
      obtain ⟨u, hu⟩ := ih
      exact ⟨.right :: u, by simpa using hu⟩
  · rintro ⟨u, rfl⟩
    induction u generalizing t with
    | nil =>
      rw [subtreeAt_nil_path]
      exact IsSubtree.refl t
    | cons d u ih =>
      cases t with
      | nil =>
        rw [subtreeAt_nil_tree]
        exact nil_isSubtree .nil
      | node a l r =>
        cases d with
        | left => exact IsSubtree.left (ih (t := l))
        | right => exact IsSubtree.right (ih (t := r))

theorem numNodes_eq_zero_iff {α : Type*} {t : BinaryTree α} :
    t.numNodes = 0 ↔ t = .nil := by
  cases t <;> simp

theorem numNodes_pos_iff {α : Type*} {t : BinaryTree α} :
    0 < t.numNodes ↔ t ≠ .nil := by
  cases t <;> simp

theorem numNodes_le_two_pow_height_sub_one {α : Type*} (t : BinaryTree α) :
    t.numNodes ≤ 2 ^ t.height - 1 := by
  induction t with
  | nil => simp
  | node a l r ihl ihr =>
    simp only [BinaryTree.numNodes, BinaryTree.height]
    have h1 : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h2 : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hpos : 1 ≤ 2 ^ max l.height r.height := Nat.one_le_two_pow
    have hpow : 2 ^ (max l.height r.height + 1) = 2 * 2 ^ max l.height r.height := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-! ### Tree Concatenation and Language Quotients -/

/-- Rooted tree concatenation `conc_a(S, T)` (Section 2.2). -/
@[expose]
def conc {α : Type*} (a : α) (s t : BinaryTree α) : BinaryTree α :=
  .node a s t

theorem conc_eq_node {α : Type*} (a : α) (s t : BinaryTree α) :
    conc a s t = BinaryTree.node a s t := rfl

/-- Right tree multiplication `L T = ⋃_{a ∈ Σ} {conc_a(S, T) | S ∈ L}` (Section 2.2). -/
def rightMul {α : Type*} (L : Set (BinaryTree α)) (T : BinaryTree α) : Set (BinaryTree α) :=
  { t | ∃ a : α, ∃ S ∈ L, t = conc a S T }

/-- Left tree multiplication `T L = ⋃_{a ∈ Σ} {conc_a(T, S) | S ∈ L}` (Section 2.2). -/
def leftMul {α : Type*} (T : BinaryTree α) (L : Set (BinaryTree α)) : Set (BinaryTree α) :=
  { t | ∃ a : α, ∃ S ∈ L, t = conc a T S }

/-- Right tree quotient `L T⁻¹ = {S | ∃ a ∈ Σ, conc_a(S, T) ∈ L}` (Section 2.2). -/
def rightQuot {α : Type*} (L : Set (BinaryTree α)) (T : BinaryTree α) : Set (BinaryTree α) :=
  { S | ∃ a : α, conc a S T ∈ L }

/-- Left tree quotient `T⁻¹ L = {S | ∃ a ∈ Σ, conc_a(T, S) ∈ L}` (Section 2.2). -/
def leftQuot {α : Type*} (T : BinaryTree α) (L : Set (BinaryTree α)) : Set (BinaryTree α) :=
  { S | ∃ a : α, conc a T S ∈ L }

/-- Iterated tree quotient `L [T_k, ..., T_1]⁻¹` (Section 2.2), with base `L []⁻¹ = L`. -/
def iterQuot {α : Type*} (L : Set (BinaryTree α)) : List (BinaryTree α) → Set (BinaryTree α)
  | [] => L
  | T :: ts => rightQuot (iterQuot L ts) T ∪ leftQuot T (iterQuot L ts)

@[simp]
theorem mem_rightMul {α : Type*} {L : Set (BinaryTree α)} {T t : BinaryTree α} :
    t ∈ rightMul L T ↔ ∃ a : α, ∃ S ∈ L, t = conc a S T := Iff.rfl

@[simp]
theorem mem_leftMul {α : Type*} {L : Set (BinaryTree α)} {T t : BinaryTree α} :
    t ∈ leftMul T L ↔ ∃ a : α, ∃ S ∈ L, t = conc a T S := Iff.rfl

@[simp]
theorem mem_rightQuot {α : Type*} {L : Set (BinaryTree α)} {T S : BinaryTree α} :
    S ∈ rightQuot L T ↔ ∃ a : α, conc a S T ∈ L := Iff.rfl

@[simp]
theorem mem_leftQuot {α : Type*} {L : Set (BinaryTree α)} {T S : BinaryTree α} :
    S ∈ leftQuot T L ↔ ∃ a : α, conc a T S ∈ L := Iff.rfl

@[simp]
theorem iterQuot_nil {α : Type*} (L : Set (BinaryTree α)) : iterQuot L [] = L := by
  rw [iterQuot]

@[simp]
theorem iterQuot_cons {α : Type*} (L : Set (BinaryTree α)) (T : BinaryTree α)
    (ts : List (BinaryTree α)) :
    iterQuot L (T :: ts) = rightQuot (iterQuot L ts) T ∪ leftQuot T (iterQuot L ts) := by
  rw [iterQuot]

/-! ### Counting `Σ`-Labelled Binary Trees and Catalan Numbers -/

theorem catalan_pos (n : ℕ) : 0 < catalan n := by
  induction n using Nat.case_strong_induction_on with
  | zero => simp
  | succ n ih =>
    rw [catalan_succ]
    refine Finset.sum_pos (fun i _ => Nat.mul_pos (ih i.val (Nat.le_of_lt_succ i.isLt))
      (ih (n - i.val) (Nat.sub_le n i.val))) Finset.univ_nonempty

/-- Embedding `(a, l, r) ↦ BinaryTree.node a l r`. -/
private def nodeEmb (α : Type*) : α × BinaryTree α × BinaryTree α ↪ BinaryTree α where
  toFun x := BinaryTree.node x.1 x.2.1 x.2.2
  inj' := by
    rintro ⟨a₁, l₁, r₁⟩ ⟨a₂, l₂, r₂⟩ h
    simp only [BinaryTree.node.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl

/-- Combine a finset of left trees and a finset of right trees with every root label in `α`. -/
def labelledNodeFinset {α : Type*} [Fintype α]
    (ls rs : Finset (BinaryTree α)) : Finset (BinaryTree α) :=
  ((Finset.univ : Finset α) ×ˢ (ls ×ˢ rs)).map (nodeEmb α)

@[simp]
theorem mem_labelledNodeFinset {α : Type*} [Fintype α]
    {ls rs : Finset (BinaryTree α)} {t : BinaryTree α} :
    t ∈ labelledNodeFinset ls rs ↔
      ∃ (a : α) (l : BinaryTree α) (r : BinaryTree α),
        l ∈ ls ∧ r ∈ rs ∧ BinaryTree.node a l r = t := by
  simp only [labelledNodeFinset, Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and,
    Prod.exists, nodeEmb]
  tauto

theorem card_labelledNodeFinset {α : Type*} [Fintype α]
    (ls rs : Finset (BinaryTree α)) :
    (labelledNodeFinset ls rs).card = Fintype.card α * (ls.card * rs.card) := by
  simp [labelledNodeFinset]

theorem sum_labelledNodeFinset {α β : Type*} [Fintype α] [AddCommMonoid β]
    (ls rs : Finset (BinaryTree α)) (f : BinaryTree α → β) :
    ∑ t ∈ labelledNodeFinset ls rs, f t =
      ∑ a : α, ∑ l ∈ ls, ∑ r ∈ rs, f (BinaryTree.node a l r) := by
  simp only [labelledNodeFinset, Finset.sum_map, Finset.sum_product]
  rfl

/-- The finite set `ℬ_n^Σ` of all `Σ`-labelled binary trees with exactly `n` nodes. -/
noncomputable def labelledTreesOfSize (α : Type*) [Fintype α] : ℕ → Finset (BinaryTree α)
  | 0 => {BinaryTree.nil}
  | n + 1 =>
    let _ := Classical.decEq α
    (Finset.antidiagonal n).attach.biUnion fun ijh =>
      labelledNodeFinset (labelledTreesOfSize α ijh.1.1) (labelledTreesOfSize α ijh.1.2)
  decreasing_by
    · simp_wf; have := Finset.mem_antidiagonal.mp ijh.2; omega
    · simp_wf; have := Finset.mem_antidiagonal.mp ijh.2; omega

@[simp]
theorem labelledTreesOfSize_zero (α : Type*) [Fintype α] :
    labelledTreesOfSize α 0 = {BinaryTree.nil} := by
  rw [labelledTreesOfSize]

theorem labelledTreesOfSize_succ (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    labelledTreesOfSize α (n + 1) =
      (Finset.antidiagonal n).biUnion fun ij =>
        labelledNodeFinset (labelledTreesOfSize α ij.1) (labelledTreesOfSize α ij.2) := by
  rw [labelledTreesOfSize]
  ext t
  simp

@[simp]
theorem mem_labelledTreesOfSize {α : Type*} [Fintype α] {t : BinaryTree α} {n : ℕ} :
    t ∈ labelledTreesOfSize α n ↔ t.numNodes = n := by
  let _ : DecidableEq α := Classical.decEq α
  induction t generalizing n with
  | nil =>
    cases n with
    | zero => simp
    | succ n => simp [labelledTreesOfSize_succ]
  | node a l r ihl ihr =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [labelledTreesOfSize_succ, Finset.mem_biUnion, Finset.mem_antidiagonal,
        mem_labelledNodeFinset, BinaryTree.numNodes, BinaryTree.node.injEq]
      constructor
      · rintro ⟨⟨i, j⟩, hij, a', l', r', hl', hr', rfl, rfl, rfl⟩
        have hl'' := (ihl (n := i)).mp hl'
        have hr'' := (ihr (n := j)).mp hr'
        omega
      · intro h
        exact ⟨(l.numNodes, r.numNodes), by omega, a, l, r, (ihl (n := l.numNodes)).mpr rfl,
          (ihr (n := r.numNodes)).mpr rfl, rfl, rfl, rfl⟩

/-- `|ℬ_n^Σ| = C_n · |Σ|^n` (Section 2.3). -/
theorem card_labelledTreesOfSize (α : Type*) [Fintype α] (n : ℕ) :
    (labelledTreesOfSize α n).card = catalan n * (Fintype.card α) ^ n := by
  let _ : DecidableEq α := Classical.decEq α
  induction n using Nat.case_strong_induction_on with
  | zero => simp
  | succ n ih =>
    rw [labelledTreesOfSize_succ, Finset.card_biUnion]
    · calc
        ∑ ij ∈ Finset.antidiagonal n,
            (labelledNodeFinset (labelledTreesOfSize α ij.1) (labelledTreesOfSize α ij.2)).card
          = ∑ ij ∈ Finset.antidiagonal n,
              Fintype.card α *
                ((labelledTreesOfSize α ij.1).card * (labelledTreesOfSize α ij.2).card) := by
            refine Finset.sum_congr rfl fun ij _ => card_labelledNodeFinset _ _
        _ = ∑ ij ∈ Finset.antidiagonal n,
              (catalan ij.1 * catalan ij.2) * (Fintype.card α) ^ (n + 1) := by
            refine Finset.sum_congr rfl fun ij hij => ?_
            have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
            rw [ih ij.1 (by omega), ih ij.2 (by omega)]
            calc
              Fintype.card α *
                  (catalan ij.1 * Fintype.card α ^ ij.1 *
                    (catalan ij.2 * Fintype.card α ^ ij.2))
                = (catalan ij.1 * catalan ij.2) *
                    (Fintype.card α ^ ij.1 * Fintype.card α ^ ij.2 * Fintype.card α) := by ring
              _ = (catalan ij.1 * catalan ij.2) * Fintype.card α ^ (n + 1) := by
                    rw [← pow_add, hsum, ← pow_succ]
        _ = catalan (n + 1) * (Fintype.card α) ^ (n + 1) := by
            rw [← Finset.sum_mul, catalan_succ']
    · intro ij₁ _ ij₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      rw [mem_labelledNodeFinset] at ht₁ ht₂
      rcases ht₁ with ⟨a₁, l₁, r₁, hl₁, hr₁, rfl⟩
      rcases ht₂ with ⟨a₂, l₂, r₂, hl₂, hr₂, hEq⟩
      simp only [BinaryTree.node.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      rw [mem_labelledTreesOfSize] at hl₁ hr₁ hl₂ hr₂
      exact hne (Prod.ext (hl₁.symm.trans hl₂) (hr₁.symm.trans hr₂))

theorem card_labelledTreesOfSize_pos (α : Type*) [Fintype α] [Nonempty α] (n : ℕ) :
    0 < (labelledTreesOfSize α n).card := by
  rw [card_labelledTreesOfSize]
  exact Nat.mul_pos (catalan_pos n) (pow_pos Fintype.card_pos n)

/-- The finite set `ℬ_{< n}^Σ` of all `Σ`-labelled binary trees of size strictly less than `n`. -/
noncomputable def labelledTreesOfSizeLt (α : Type*) [Fintype α] (n : ℕ) : Finset (BinaryTree α) :=
  let _ := Classical.decEq α
  (Finset.range n).biUnion (labelledTreesOfSize α)

@[simp]
theorem mem_labelledTreesOfSizeLt {α : Type*} [Fintype α] {t : BinaryTree α} {n : ℕ} :
    t ∈ labelledTreesOfSizeLt α n ↔ t.numNodes < n := by
  let _ : DecidableEq α := Classical.decEq α
  simp [labelledTreesOfSizeLt]

/-! ### Uniform Tree Probability and Asymptotic Density -/

/-- The uniform probability `ℙ_n(L) = |L ∩ ℬ_n^Σ| / |ℬ_n^Σ|` (Section 2.3). -/
noncomputable def probTree {α : Type*} [Fintype α] (n : ℕ) (L : Set (BinaryTree α)) : ℝ :=
  let _ := Classical.propDecidable
  (((labelledTreesOfSize α n).filter (· ∈ L)).card : ℝ) / ((labelledTreesOfSize α n).card : ℝ)

theorem probTree_eq_card_div {α : Type*} [Fintype α] (n : ℕ) (L : Set (BinaryTree α))
    [DecidablePred (· ∈ L)] :
    probTree n L =
      (((labelledTreesOfSize α n).filter (· ∈ L)).card : ℝ) /
        ((catalan n : ℝ) * (Fintype.card α : ℝ) ^ n) := by
  unfold probTree
  rw [card_labelledTreesOfSize]
  push_cast
  congr 3
  apply Finset.filter_congr_decidable

theorem probTree_nonneg {α : Type*} [Fintype α] (n : ℕ) (L : Set (BinaryTree α)) :
    0 ≤ probTree n L := by
  classical
  unfold probTree
  positivity

theorem probTree_le_one {α : Type*} [Fintype α] (n : ℕ) (L : Set (BinaryTree α)) :
    probTree n L ≤ 1 := by
  classical
  unfold probTree
  by_cases h0 : (labelledTreesOfSize α n).card = 0
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h0)]
    exact_mod_cast Finset.card_filter_le _ _

theorem probTree_mono {α : Type*} [Fintype α] {n : ℕ} {L₁ L₂ : Set (BinaryTree α)}
    (h : L₁ ⊆ L₂) : probTree n L₁ ≤ probTree n L₂ := by
  classical
  unfold probTree
  dsimp only
  gcongr

theorem probTree_union_le {α : Type*} [Fintype α] (n : ℕ) (L₁ L₂ : Set (BinaryTree α)) :
    probTree n (L₁ ∪ L₂) ≤ probTree n L₁ + probTree n L₂ := by
  classical
  unfold probTree
  dsimp only
  rw [← add_div]
  gcongr
  norm_cast
  have hsub : (labelledTreesOfSize α n).filter (fun x => x ∈ L₁ ∪ L₂) ⊆
      (labelledTreesOfSize α n).filter (fun x => x ∈ L₁) ∪
        (labelledTreesOfSize α n).filter (fun x => x ∈ L₂) := by
    intro t ht
    simp only [Finset.mem_filter, Set.mem_union, Finset.mem_union] at ht ⊢
    rcases ht with ⟨ht, h1 | h2⟩
    · exact Or.inl ⟨ht, h1⟩
    · exact Or.inr ⟨ht, h2⟩
  convert (Finset.card_le_card hsub).trans (Finset.card_union_le _ _) using 2
  apply Finset.filter_congr_decidable

@[simp]
theorem probTree_univ {α : Type*} [Fintype α] [Nonempty α] (n : ℕ) :
    probTree n (Set.univ : Set (BinaryTree α)) = 1 := by
  classical
  unfold probTree
  have hpos : ((labelledTreesOfSize α n).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_labelledTreesOfSize_pos α n).ne'
  simp [hpos]

theorem probTree_compl {α : Type*} [Fintype α] [Nonempty α] (n : ℕ) (L : Set (BinaryTree α)) :
    probTree n Lᶜ = 1 - probTree n L := by
  classical
  unfold probTree
  have hpos : ((labelledTreesOfSize α n).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_labelledTreesOfSize_pos α n).ne'
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, div_eq_one_iff_eq hpos]
  norm_cast
  simpa [Set.mem_compl_iff] using
    Finset.card_filter_add_card_filter_not (s := labelledTreesOfSize α n) (p := fun x => x ∈ L)

/-- Upper asymptotic density `ℙ̄_lim(L) = limsup_{n → ∞} ℙ_n(L)` (Section 2.3). -/
noncomputable def probLimSup {α : Type*} [Fintype α] (L : Set (BinaryTree α)) : ℝ :=
  Filter.limsup (fun n => probTree n L) atTop

theorem probLimSup_eq_limsup {α : Type*} [Fintype α] (L : Set (BinaryTree α)) :
    probLimSup L = Filter.limsup (fun n => probTree n L) atTop := by
  rw [probLimSup]

/-- `HasAsymptoticDensity L p` asserts `ℙ_lim(L) = p`, i.e. `ℙ_n(L) → p` as `n → ∞`. -/
def HasAsymptoticDensity {α : Type*} [Fintype α] (L : Set (BinaryTree α)) (p : ℝ) : Prop :=
  Tendsto (fun n => probTree n L) atTop (nhds p)

theorem hasAsymptoticDensity_iff {α : Type*} [Fintype α] (L : Set (BinaryTree α)) (p : ℝ) :
    HasAsymptoticDensity L p ↔ Tendsto (fun n => probTree n L) atTop (nhds p) := by
  rw [HasAsymptoticDensity]

/-- A tree language `L` is *sparse* if `ℙ_lim(L) = 0`. -/
def IsSparseTreeLang {α : Type*} [Fintype α] (L : Set (BinaryTree α)) : Prop :=
  HasAsymptoticDensity L 0

theorem isSparseTreeLang_iff {α : Type*} [Fintype α] (L : Set (BinaryTree α)) :
    IsSparseTreeLang L ↔ HasAsymptoticDensity L 0 := by
  rw [IsSparseTreeLang]

theorem isBoundedUnder_le_probTree {α : Type*} [Fintype α] (L : Set (BinaryTree α)) :
    IsBoundedUnder (· ≤ ·) atTop (fun n => probTree n L) :=
  ⟨1, eventually_map.mpr (Eventually.of_forall fun n => probTree_le_one n L)⟩

theorem isBoundedUnder_ge_probTree {α : Type*} [Fintype α] (L : Set (BinaryTree α)) :
    IsBoundedUnder (· ≥ ·) atTop (fun n => probTree n L) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall fun n => probTree_nonneg n L)⟩

theorem isCoboundedUnder_probTree {α : Type*} [Fintype α] (L : Set (BinaryTree α)) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n => probTree n L) :=
  isCoboundedUnder_le_of_le atTop (fun n => probTree_nonneg n L)

theorem probLimSup_nonneg {α : Type*} [Fintype α] (L : Set (BinaryTree α)) :
    0 ≤ probLimSup L :=
  le_limsup_of_le (isBoundedUnder_le_probTree L) fun _ hb =>
    hb.exists.elim fun n hn => (probTree_nonneg n L).trans hn

theorem probLimSup_le_one {α : Type*} [Fintype α] (L : Set (BinaryTree α)) :
    probLimSup L ≤ 1 :=
  limsup_le_of_le (isCoboundedUnder_probTree L) (Eventually.of_forall fun n => probTree_le_one n L)

theorem hasAsymptoticDensity_eq_probLimSup {α : Type*} [Fintype α] {L : Set (BinaryTree α)}
    {p : ℝ} (h : HasAsymptoticDensity L p) : probLimSup L = p :=
  Tendsto.limsup_eq h

theorem probLimSup_eq_zero_iff {α : Type*} [Fintype α] (L : Set (BinaryTree α)) :
    probLimSup L = 0 ↔ HasAsymptoticDensity L 0 := by
  constructor
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_order.2 ⟨fun _ ha => ?_, fun b hb => ?_⟩)
      (fun n => probTree_nonneg n L) (fun _ => le_rfl)
    · exact Eventually.of_forall fun n => ha.trans_le (probTree_nonneg n L)
    · rw [← h] at hb
      exact eventually_lt_of_limsup_lt hb (isBoundedUnder_le_probTree L)
  · exact hasAsymptoticDensity_eq_probLimSup

theorem probLimSup_eq_zero_iff_isSparse {α : Type*} [Fintype α] (L : Set (BinaryTree α)) :
    probLimSup L = 0 ↔ IsSparseTreeLang L := by
  rw [isSparseTreeLang_iff, probLimSup_eq_zero_iff]

theorem probLimSup_mono {α : Type*} [Fintype α] {L₁ L₂ : Set (BinaryTree α)} (h : L₁ ⊆ L₂) :
    probLimSup L₁ ≤ probLimSup L₂ :=
  limsup_le_limsup (Eventually.of_forall fun _ => probTree_mono h)
    (isCoboundedUnder_probTree L₁) (isBoundedUnder_le_probTree L₂)

theorem probLimSup_union_le {α : Type*} [Fintype α] (L₁ L₂ : Set (BinaryTree α)) :
    probLimSup (L₁ ∪ L₂) ≤ probLimSup L₁ + probLimSup L₂ := by
  have h1 : probLimSup (L₁ ∪ L₂) ≤
      Filter.limsup (fun n => probTree n L₁ + probTree n L₂) atTop :=
    limsup_le_limsup (Eventually.of_forall fun n => probTree_union_le n L₁ L₂)
      (isCoboundedUnder_probTree (L₁ ∪ L₂))
      ⟨2, eventually_map.mpr (Eventually.of_forall fun n => by
        linarith [probTree_le_one n L₁, probTree_le_one n L₂])⟩
  exact h1.trans (limsup_add_le (isBoundedUnder_ge_probTree L₁) (isBoundedUnder_le_probTree L₁)
    (isCoboundedUnder_probTree L₂) (isBoundedUnder_le_probTree L₂))

theorem probLimSup_biUnion_le {α ι : Type*} [Fintype α] (s : Finset ι)
    (L : ι → Set (BinaryTree α)) :
    probLimSup (⋃ i ∈ s, L i) ≤ ∑ i ∈ s, probLimSup (L i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
    have h0 : (fun n => probTree n (∅ : Set (BinaryTree α))) = fun _ => 0 := by
      ext n; simp [probTree]
    simp [probLimSup, h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hunion : (⋃ i ∈ insert a s, L i) = L a ∪ ⋃ i ∈ s, L i := by
      ext t; simp
    rw [hunion]
    exact (probLimSup_union_le _ _).trans (add_le_add le_rfl ih)

theorem probLimSup_univ {α : Type*} [Fintype α] [Nonempty α] :
    probLimSup (Set.univ : Set (BinaryTree α)) = 1 := by
  unfold probLimSup
  simp only [probTree_univ]
  exact limsup_const 1

/-- **Lemma 2.2** (`lem:trees:uniform`, `main.tex:425-434`): basic properties of `ℙ̄_lim` on
`Σ`-labelled binary trees. -/
theorem lem_trees_uniform {α : Type*} [Fintype α] [Nonempty α] (L L₁ L₂ : Set (BinaryTree α)) :
    (probLimSup L = 0 ↔ HasAsymptoticDensity L 0) ∧
    (L₁ ⊆ L₂ → probLimSup L₁ ≤ probLimSup L₂) ∧
    probLimSup (L₁ ∪ L₂) ≤ probLimSup L₁ + probLimSup L₂ ∧
    probLimSup (Set.univ : Set (BinaryTree α)) = 1 :=
  ⟨probLimSup_eq_zero_iff L, probLimSup_mono, probLimSup_union_le L₁ L₂, probLimSup_univ⟩

theorem hasAsymptoticDensity_compl_iff {α : Type*} [Fintype α] [Nonempty α]
    (L : Set (BinaryTree α)) (p : ℝ) :
    HasAsymptoticDensity Lᶜ (1 - p) ↔ HasAsymptoticDensity L p := by
  unfold HasAsymptoticDensity
  simp_rw [probTree_compl]
  constructor
  · intro h
    have h' := tendsto_const_nhds (x := (1 : ℝ)) |>.sub h
    simpa using h'
  · intro h
    exact tendsto_const_nhds.sub h

theorem hasAsymptoticDensity_one_iff_compl_sparse {α : Type*} [Fintype α] [Nonempty α]
    (L : Set (BinaryTree α)) :
    HasAsymptoticDensity L 1 ↔ IsSparseTreeLang Lᶜ := by
  simpa [IsSparseTreeLang] using (hasAsymptoticDensity_compl_iff L 1).symm

/-! ### Bottom-Up Finite Tree Automata -/

/-- A (nondeterministic) bottom-up tree automaton `𝒜 = (Σ, Q, Δ, A)` (Section 2.2), where
`none` represents the bottom symbol `⊥`. -/
@[ext]
structure TreeAutomaton (α Q : Type*) where
  /-- Transition relation `Δ ⊆ (Q ∪ {⊥}) × (Q ∪ {⊥}) × Σ × Q`. -/
  trans : Option Q → Option Q → α → Q → Prop
  /-- Set `A ⊆ Q` of accepting states. -/
  accept : Set Q

namespace TreeAutomaton

variable {α Q : Type*}

/-- A path-indexed run `d : {l, r}* → Q ∪ {⊥}` of `A` on a tree `t` (Section 2.2). -/
def IsRun (A : TreeAutomaton α Q) (d : List Dir → Option Q) (t : BinaryTree α) : Prop :=
  ∀ u : List Dir,
    (nodeLabel t u = none → d u = none) ∧
    ∀ a : α, nodeLabel t u = some a →
      ∃ q : Q, d u = some q ∧ A.trans (d (u ++ [.left])) (d (u ++ [.right])) a q

/-- Recursive characterization of states reachable at the root of `t` by a run of `A`. -/
inductive HasRun (A : TreeAutomaton α Q) : BinaryTree α → Option Q → Prop
  | nil : A.HasRun .nil none
  | node {a l r ql qr q} :
      A.HasRun l ql → A.HasRun r qr → A.trans ql qr a q →
      A.HasRun (.node a l r) (some q)

theorem hasRun_nil_iff (A : TreeAutomaton α Q) {q : Option Q} :
    A.HasRun .nil q ↔ q = none := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact HasRun.nil

theorem hasRun_node_iff (A : TreeAutomaton α Q) {a : α} {l r : BinaryTree α} {q : Option Q} :
    A.HasRun (.node a l r) q ↔
      ∃ ql qr q', q = some q' ∧ A.HasRun l ql ∧ A.HasRun r qr ∧ A.trans ql qr a q' := by
  constructor
  · intro h
    cases h with
    | node hl hr htr => exact ⟨_, _, _, rfl, hl, hr, htr⟩
  · rintro ⟨ql, qr, q', rfl, hl, hr, htr⟩
    exact HasRun.node hl hr htr

theorem hasRun_eq_none_iff (A : TreeAutomaton α Q) {t : BinaryTree α} :
    A.HasRun t none ↔ t = .nil := by
  cases t with
  | nil => simp [hasRun_nil_iff]
  | node a l r => simp [hasRun_node_iff]

/-- Equivalence between recursive runs (`HasRun`) and path-indexed runs (`IsRun`). -/
theorem hasRun_iff_exists_isRun (A : TreeAutomaton α Q) (t : BinaryTree α) (q : Option Q) :
    A.HasRun t q ↔ ∃ d : List Dir → Option Q, A.IsRun d t ∧ d [] = q := by
  constructor
  · intro h
    induction h with
    | nil =>
      refine ⟨fun _ => none, fun u => ⟨fun _ => rfl, fun a ha => by simp at ha⟩, rfl⟩
    | @node a l r ql qr q hl hr htr ihl ihr =>
      obtain ⟨dl, hdl, hdl0⟩ := ihl
      obtain ⟨dr, hdr, hdr0⟩ := ihr
      let d : List Dir → Option Q
        | [] => some q
        | .left :: u => dl u
        | .right :: u => dr u
      refine ⟨d, fun u => ?_, rfl⟩
      cases u with
      | nil =>
        refine ⟨fun h => by simp [nodeLabel] at h, fun a' ha' => ?_⟩
        simp only [nodeLabel, subtreeAt_nil_path, rootLabel_node, Option.some.injEq] at ha'
        subst ha'
        exact ⟨q, rfl, by simpa [d, hdl0, hdr0] using htr⟩
      | cons dir u =>
        cases dir with
        | left => simpa [d, nodeLabel] using hdl u
        | right => simpa [d, nodeLabel] using hdr u
  · rintro ⟨d, hd, rfl⟩
    induction t generalizing d with
    | nil =>
      have h0 : d [] = none := (hd []).1 (by simp [nodeLabel])
      rw [h0]
      exact HasRun.nil
    | node a l r ihl ihr =>
      obtain ⟨q, hq, htr⟩ := (hd []).2 a (by simp [nodeLabel])
      have hl : A.IsRun (fun u => d (.left :: u)) l := fun u => by
        simpa [nodeLabel] using hd (.left :: u)
      have hr : A.IsRun (fun u => d (.right :: u)) r := fun u => by
        simpa [nodeLabel] using hd (.right :: u)
      rw [hq]
      exact HasRun.node (ihl _ hl) (ihr _ hr) htr

/-- A tree automaton `A` accepts `t` if some run of `A` on `t` ends in an accepting state. -/
def Accepts (A : TreeAutomaton α Q) (t : BinaryTree α) : Prop :=
  ∃ q ∈ A.accept, A.HasRun t (some q)

/-- The language `L(A)` of trees accepted by `A`. -/
def language (A : TreeAutomaton α Q) : Set (BinaryTree α) :=
  { t | A.Accepts t }

@[simp]
theorem mem_language (A : TreeAutomaton α Q) {t : BinaryTree α} :
    t ∈ A.language ↔ ∃ q ∈ A.accept, A.HasRun t (some q) := Iff.rfl

theorem nil_notMem_language (A : TreeAutomaton α Q) : BinaryTree.nil ∉ A.language := by
  rintro ⟨q, _, h⟩
  cases h

/-- One-step state transition relation `q ⇝₁ q'` on `Q ∪ {⊥}` (Section 2.2). -/
def StepReach (A : TreeAutomaton α Q) (q q' : Option Q) : Prop :=
  ∃ (q'' : Option Q) (a : α) (r : Q), q' = some r ∧ (A.trans q q'' a r ∨ A.trans q'' q a r)

/-- A state `q ∈ Q` is *reachable* if some tree admits a run of `A` ending at `q`
(Section 2.2). -/
def IsReachable (A : TreeAutomaton α Q) (q : Q) : Prop :=
  ∃ t : BinaryTree α, A.HasRun t (some q)

theorem isReachable_iff (A : TreeAutomaton α Q) (q : Q) :
    A.IsReachable q ↔ ∃ t : BinaryTree α, A.HasRun t (some q) := by
  rw [IsReachable]

/-- A tree automaton `A` is *reduced* if every state in `Q` is reachable (Section 2.2). -/
def IsReduced (A : TreeAutomaton α Q) : Prop :=
  ∀ q : Q, A.IsReachable q

theorem isReduced_iff (A : TreeAutomaton α Q) :
    A.IsReduced ↔ ∀ q : Q, A.IsReachable q := by
  rw [IsReduced]

/-- A set of states `V ⊆ Q` is a *sink* (Definition in Section 3, `main.tex:799-806`) if every
transition having at least one child in `V` stays in `V`. -/
def IsSink (A : TreeAutomaton α Q) (V : Set Q) : Prop :=
  ∀ q ∈ V, ∀ (q' : Option Q) (a : α) (r : Q),
    (A.trans q' (some q) a r → r ∈ V) ∧ (A.trans (some q) q' a r → r ∈ V)

theorem isSink_iff (A : TreeAutomaton α Q) (V : Set Q) :
    A.IsSink V ↔ ∀ q ∈ V, ∀ (q' : Option Q) (a : α) (r : Q),
      (A.trans q' (some q) a r → r ∈ V) ∧ (A.trans (some q) q' a r → r ∈ V) := by
  rw [IsSink]

/-- Reindex a tree automaton along an equivalence of state types. -/
def reindex {Q' : Type*} (A : TreeAutomaton α Q) (e : Q ≃ Q') : TreeAutomaton α Q' where
  trans ql qr a q := A.trans (ql.map e.symm) (qr.map e.symm) a (e.symm q)
  accept := e.symm ⁻¹' A.accept

theorem hasRun_reindex_iff {Q' : Type*} (A : TreeAutomaton α Q) (e : Q ≃ Q')
    (t : BinaryTree α) (q' : Option Q') :
    (A.reindex e).HasRun t q' ↔ A.HasRun t (q'.map e.symm) := by
  induction t generalizing q' with
  | nil =>
    rw [hasRun_nil_iff, hasRun_nil_iff]
    cases q' <;> simp
  | node a l r ihl ihr =>
    rw [hasRun_node_iff, hasRun_node_iff]
    constructor
    · rintro ⟨ql, qr, q₀, rfl, hl, hr, htr⟩
      exact ⟨ql.map e.symm, qr.map e.symm, e.symm q₀, rfl, (ihl _).mp hl, (ihr _).mp hr, htr⟩
    · rintro ⟨ql, qr, q₀, hq, hl, hr, htr⟩
      cases q' with
      | none => simp at hq
      | some r₀ =>
        simp only [Option.map_some, Option.some.injEq] at hq
        subst hq
        refine ⟨ql.map e, qr.map e, r₀, rfl, (ihl _).mpr (by simpa using hl),
          (ihr _).mpr (by simpa using hr), ?_⟩
        simpa [reindex] using htr

theorem language_reindex {Q' : Type*} (A : TreeAutomaton α Q) (e : Q ≃ Q') :
    (A.reindex e).language = A.language := by
  ext t
  simp only [mem_language]
  simp_rw [hasRun_reindex_iff, Option.map_some]
  constructor
  · rintro ⟨q', hq', hr⟩
    exact ⟨e.symm q', hq', hr⟩
  · rintro ⟨q, hq, hr⟩
    exact ⟨e q, by simpa [reindex] using hq, by simpa using hr⟩

end TreeAutomaton

/-- A tree language `L ⊆ ℬ^Σ` is *regular* if it is recognized by a finite-state tree automaton. -/
def IsRegularTreeLang {α : Type*} (L : Set (BinaryTree α)) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : TreeAutomaton α Q), A.language = L

theorem isRegularTreeLang_iff {α : Type*} {L : Set (BinaryTree α)} :
    IsRegularTreeLang L ↔ ∃ (Q : Type) (_ : Finite Q) (A : TreeAutomaton α Q), A.language = L := by
  rw [IsRegularTreeLang]

theorem isRegularTreeLang_of_finite {α Q : Type*} [Finite Q] (A : TreeAutomaton α Q) :
    IsRegularTreeLang A.language := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨Fin n, inferInstance, A.reindex e, A.language_reindex e⟩

/-- A *complete deterministic* bottom-up tree automaton `𝒜 = (Σ, Q, δ, A)` with total transition
function `δ : (Q ∪ {⊥}) × (Q ∪ {⊥}) × Σ → Q`. -/
@[ext]
structure DetTreeAutomaton (α Q : Type*) where
  /-- Total transition function `δ : (Q ∪ {⊥}) × (Q ∪ {⊥}) × Σ → Q`. -/
  delta : Option Q → Option Q → α → Q
  /-- Set `A ⊆ Q` of accepting states. -/
  accept : Set Q

namespace DetTreeAutomaton

variable {α Q : Type*}

/-- View a complete deterministic tree automaton as a nondeterministic `TreeAutomaton`. -/
def toTreeAutomaton (A : DetTreeAutomaton α Q) : TreeAutomaton α Q where
  trans ql qr a q := A.delta ql qr a = q
  accept := A.accept

@[simp]
theorem toTreeAutomaton_trans (A : DetTreeAutomaton α Q) (ql qr : Option Q) (a : α) (q : Q) :
    A.toTreeAutomaton.trans ql qr a q ↔ A.delta ql qr a = q := Iff.rfl

@[simp]
theorem toTreeAutomaton_accept (A : DetTreeAutomaton α Q) :
    A.toTreeAutomaton.accept = A.accept := by
  rw [toTreeAutomaton]

/-- The unique bottom-up evaluation `t ↦ d(ε) ∈ Q ∪ {⊥}` of a complete deterministic tree
automaton on `t`. -/
def eval (A : DetTreeAutomaton α Q) : BinaryTree α → Option Q
  | .nil => none
  | .node a l r => some (A.delta (A.eval l) (A.eval r) a)

@[simp]
theorem eval_nil (A : DetTreeAutomaton α Q) : A.eval .nil = none := by
  rw [eval]

@[simp]
theorem eval_node (A : DetTreeAutomaton α Q) (a : α) (l r : BinaryTree α) :
    A.eval (.node a l r) = some (A.delta (A.eval l) (A.eval r) a) := by
  rw [eval]

theorem eval_eq_none_iff (A : DetTreeAutomaton α Q) {t : BinaryTree α} :
    A.eval t = none ↔ t = .nil := by
  cases t <;> simp

theorem hasRun_iff_eval_eq (A : DetTreeAutomaton α Q) (t : BinaryTree α) (q : Option Q) :
    A.toTreeAutomaton.HasRun t q ↔ A.eval t = q := by
  induction t generalizing q with
  | nil =>
    rw [TreeAutomaton.hasRun_nil_iff, eval_nil, eq_comm]
  | node a l r ihl ihr =>
    rw [TreeAutomaton.hasRun_node_iff, eval_node]
    constructor
    · rintro ⟨ql, qr, q', rfl, hl, hr, htr⟩
      have hql := (ihl ql).mp hl
      have hqr := (ihr qr).mp hr
      rw [toTreeAutomaton_trans] at htr
      rw [hql, hqr, htr]
    · intro h
      refine ⟨A.eval l, A.eval r, A.delta (A.eval l) (A.eval r) a, h.symm,
        (ihl _).mpr rfl, (ihr _).mpr rfl, rfl⟩

/-- The tree language accepted by a complete deterministic tree automaton. -/
def language (A : DetTreeAutomaton α Q) : Set (BinaryTree α) :=
  A.toTreeAutomaton.language

theorem mem_language_iff (A : DetTreeAutomaton α Q) {t : BinaryTree α} :
    t ∈ A.language ↔ ∃ q ∈ A.accept, A.eval t = some q := by
  simp [language, TreeAutomaton.mem_language, hasRun_iff_eval_eq]

/-- A deterministic tree automaton is *reduced* if every state is reachable. -/
def IsReduced (A : DetTreeAutomaton α Q) : Prop :=
  A.toTreeAutomaton.IsReduced

theorem isReduced_iff (A : DetTreeAutomaton α Q) :
    A.IsReduced ↔ ∀ q : Q, ∃ t : BinaryTree α, A.eval t = some q := by
  simp [IsReduced, TreeAutomaton.IsReduced, TreeAutomaton.IsReachable, hasRun_iff_eval_eq]

/-- A set of states `V ⊆ Q` is a *sink* of `A` if every transition from a state in `V` remains
in `V`. -/
def IsSink (A : DetTreeAutomaton α Q) (V : Set Q) : Prop :=
  A.toTreeAutomaton.IsSink V

theorem isSink_iff (A : DetTreeAutomaton α Q) (V : Set Q) :
    A.IsSink V ↔ ∀ q ∈ V, ∀ (q' : Option Q) (a : α),
      A.delta q' (some q) a ∈ V ∧ A.delta (some q) q' a ∈ V := by
  constructor
  · intro h q hq q' a
    exact ⟨(h q hq q' a _).1 rfl, (h q hq q' a _).2 rfl⟩
  · intro h q hq q' a r
    exact ⟨fun hr => hr ▸ (h q hq q' a).1, fun hr => hr ▸ (h q hq q' a).2⟩

/-- Determinization (subset construction) of a nondeterministic tree automaton. -/
def determinize (A : TreeAutomaton α Q) : DetTreeAutomaton α (Set Q) where
  delta sl sr a :=
    { q | ∃ (ql qr : Option Q),
      (match sl with | none => ql = none | some s => ∃ x ∈ s, ql = some x) ∧
      (match sr with | none => qr = none | some s => ∃ y ∈ s, qr = some y) ∧
      A.trans ql qr a q }
  accept := { s | ∃ q ∈ A.accept, q ∈ s }

theorem eval_determinize (A : TreeAutomaton α Q) (t : BinaryTree α) :
    (determinize A).eval t =
      match t with
      | .nil => none
      | .node _ _ _ => some { q | A.HasRun t (some q) } := by
  induction t with
  | nil => simp
  | node a l r ihl ihr =>
    rw [eval_node]
    apply congrArg some
    ext q
    change (∃ (ql qr : Option Q),
      (match (determinize A).eval l with | none => ql = none | some s => ∃ x ∈ s, ql = some x) ∧
      (match (determinize A).eval r with | none => qr = none | some s => ∃ y ∈ s, qr = some y) ∧
      A.trans ql qr a q) ↔ A.HasRun (.node a l r) (some q)
    rw [ihl, ihr, TreeAutomaton.hasRun_node_iff]
    constructor
    · rintro ⟨ql, qr, hql, hqr, htr⟩
      refine ⟨ql, qr, q, rfl, ?_, ?_, htr⟩
      · cases l with
        | nil => subst hql; exact TreeAutomaton.HasRun.nil
        | node _ _ _ =>
          obtain ⟨x, hx, rfl⟩ := hql
          exact hx
      · cases r with
        | nil => subst hqr; exact TreeAutomaton.HasRun.nil
        | node _ _ _ =>
          obtain ⟨y, hy, rfl⟩ := hqr
          exact hy
    · rintro ⟨ql, qr, q', hEq, hl, hr, htr⟩
      injection hEq with hEq
      subst hEq
      refine ⟨ql, qr, ?_, ?_, htr⟩
      · cases l with
        | nil => exact (TreeAutomaton.hasRun_nil_iff A).mp hl
        | node _ _ _ =>
          cases ql with
          | none => cases hl
          | some x => exact ⟨x, hl, rfl⟩
      · cases r with
        | nil => exact (TreeAutomaton.hasRun_nil_iff A).mp hr
        | node _ _ _ =>
          cases qr with
          | none => cases hr
          | some y => exact ⟨y, hr, rfl⟩

theorem language_determinize (A : TreeAutomaton α Q) :
    (determinize A).language = A.language := by
  ext t
  rw [mem_language_iff, TreeAutomaton.mem_language, eval_determinize]
  cases t with
  | nil =>
    constructor
    · rintro ⟨_, _, h⟩; cases h
    · rintro ⟨_, _, h⟩; cases h
  | node a l r =>
    simp [determinize]

/-- Restrict a complete deterministic tree automaton to its reachable states. -/
def reduce (A : DetTreeAutomaton α Q) :
    DetTreeAutomaton α { q : Q // A.toTreeAutomaton.IsReachable q } where
  delta ql qr a :=
    ⟨A.delta (ql.map Subtype.val) (qr.map Subtype.val) a, by
      have htl : ∃ tl : BinaryTree α, A.eval tl = ql.map Subtype.val := by
        cases ql with
        | none => exact ⟨.nil, rfl⟩
        | some q =>
          obtain ⟨t, ht⟩ := q.2
          exact ⟨t, (A.hasRun_iff_eval_eq t (some q.1)).mp ht⟩
      have htr : ∃ tr : BinaryTree α, A.eval tr = qr.map Subtype.val := by
        cases qr with
        | none => exact ⟨.nil, rfl⟩
        | some q =>
          obtain ⟨t, ht⟩ := q.2
          exact ⟨t, (A.hasRun_iff_eval_eq t (some q.1)).mp ht⟩
      obtain ⟨tl, htl⟩ := htl
      obtain ⟨tr, htr⟩ := htr
      refine ⟨.node a tl tr, (A.hasRun_iff_eval_eq _ _).mpr ?_⟩
      simp [htl, htr]⟩
  accept := { q | q.1 ∈ A.accept }

@[simp]
theorem mem_reduce_accept (A : DetTreeAutomaton α Q)
    (q : { q : Q // A.toTreeAutomaton.IsReachable q }) :
    q ∈ A.reduce.accept ↔ q.1 ∈ A.accept := by
  rw [reduce]
  rfl

theorem eval_reduce (A : DetTreeAutomaton α Q) (t : BinaryTree α) :
    (A.reduce.eval t).map Subtype.val = A.eval t := by
  induction t with
  | nil => simp
  | node a l r ihl ihr =>
    rw [eval_node, eval_node, Option.map_some]
    exact congrArg some (by
      change A.delta ((A.reduce.eval l).map Subtype.val) ((A.reduce.eval r).map Subtype.val) a = _
      rw [ihl, ihr])

theorem language_reduce (A : DetTreeAutomaton α Q) :
    A.reduce.language = A.language := by
  ext t
  rw [mem_language_iff, mem_language_iff]
  constructor
  · rintro ⟨q, hq, hev⟩
    refine ⟨q.1, hq, ?_⟩
    rw [← eval_reduce, hev]
    rfl
  · rintro ⟨q, hq, hev⟩
    have hreach : A.toTreeAutomaton.IsReachable q :=
      ⟨t, (A.hasRun_iff_eval_eq t (some q)).mpr hev⟩
    refine ⟨⟨q, hreach⟩, hq, ?_⟩
    have hm := eval_reduce A t
    cases h : A.reduce.eval t with
    | none =>
      rw [h] at hm
      simp [hev] at hm
    | some r =>
      rw [h] at hm
      simp only [Option.map_some, hev, Option.some.injEq] at hm
      exact congrArg some (Subtype.ext hm)

theorem isReduced_reduce (A : DetTreeAutomaton α Q) : A.reduce.IsReduced := by
  rw [isReduced_iff]
  rintro ⟨q, t, ht⟩
  have hev : A.eval t = some q := (A.hasRun_iff_eval_eq t (some q)).mp ht
  refine ⟨t, ?_⟩
  have hm := eval_reduce A t
  cases h : A.reduce.eval t with
  | none =>
    rw [h] at hm
    simp [hev] at hm
  | some r =>
    rw [h] at hm
    simp only [Option.map_some, hev, Option.some.injEq] at hm
    exact congrArg some (Subtype.ext hm)

/-- Complement of a complete deterministic tree automaton (flips accepting states, leaving `nil`
rejected). -/
def compl (A : DetTreeAutomaton α Q) : DetTreeAutomaton α Q where
  delta := A.delta
  accept := A.acceptᶜ

@[simp]
theorem compl_delta (A : DetTreeAutomaton α Q) (ql qr : Option Q) (a : α) :
    A.compl.delta ql qr a = A.delta ql qr a := by
  rw [compl]

@[simp]
theorem compl_accept (A : DetTreeAutomaton α Q) : A.compl.accept = A.acceptᶜ := by
  rw [compl]

theorem isRegularTreeLang_of_det {α Q : Type*} [Finite Q] (A : DetTreeAutomaton α Q) :
    IsRegularTreeLang A.language :=
  isRegularTreeLang_of_finite A.toTreeAutomaton

@[simp]
theorem eval_compl (A : DetTreeAutomaton α Q) (t : BinaryTree α) :
    A.compl.eval t = A.eval t := by
  induction t with
  | nil => simp
  | node a l r ihl ihr =>
    rw [eval_node, eval_node]
    exact congrArg some (by
      change A.delta (A.compl.eval l) (A.compl.eval r) a = _
      rw [ihl, ihr])

theorem language_compl (A : DetTreeAutomaton α Q) :
    A.compl.language = A.languageᶜ \ {BinaryTree.nil} := by
  ext t
  simp only [mem_language_iff, eval_compl, Set.mem_sdiff, Set.mem_compl_iff,
    Set.mem_singleton_iff]
  cases t with
  | nil => simp
  | node a l r =>
    simp [compl]

theorem isReduced_compl_iff (A : DetTreeAutomaton α Q) :
    A.compl.IsReduced ↔ A.IsReduced := by
  simp [isReduced_iff]

end DetTreeAutomaton

/-- Every regular tree language is recognized by a finite reduced complete deterministic tree
automaton (and conversely). -/
theorem isRegularTreeLang_iff_exists_reduced_det {α : Type*} {L : Set (BinaryTree α)} :
    IsRegularTreeLang L ↔
      ∃ (Q : Type) (_ : Finite Q) (A : DetTreeAutomaton α Q), A.IsReduced ∧ A.language = L := by
  constructor
  · rintro ⟨Q, hfin, A, rfl⟩
    let D := DetTreeAutomaton.determinize A
    refine ⟨{ s : Set Q // D.toTreeAutomaton.IsReachable s }, inferInstance, D.reduce,
      D.isReduced_reduce, ?_⟩
    rw [D.language_reduce, DetTreeAutomaton.language_determinize]
  · rintro ⟨Q, hfin, A, _, rfl⟩
    exact ⟨Q, hfin, A.toTreeAutomaton, rfl⟩

end Papers.arxiv_2507_03465
