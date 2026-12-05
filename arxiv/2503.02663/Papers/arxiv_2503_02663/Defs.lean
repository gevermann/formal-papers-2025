module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Serena and William J Buchanan,
   "Equivalence Classes Induced by Binary Tree Isomorphism -- Generating Functions",
   arXiv:2503.02663 (2025-03-04), https://arxiv.org/abs/2503.02663.
   Original paper copyright (c) 2025 David Serena and William J Buchanan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Data.Sym.Sym2

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Positivity

/-!
# Flip-Isomorphism, Equivalence Class Cardinality, and Two-Colored Binary Trees

This module defines flip-isomorphism (`FlipIso`) on rooted binary trees `BinaryTree α`, the
node-label count `countLabel`, the non-isomorphic sibling count `numNonIsoSiblings`, the finite
flip-isomorphism class `flipIsoClass` with exact cardinality `2 ^ t.numNonIsoSiblings`, finite
sets of two-colored (`Bool`-labeled) binary trees `treesOfNumNodesBool` and
`treesOfNumNodesAndBlack`, and the induced quotient API on `Quotient (flipSetoid α)`.

## Main declarations

* Flip-isomorphism and basic invariants:
  `Papers.arxiv_2503_02663.FlipIso`, `Papers.arxiv_2503_02663.flipIso_refl`,
  `Papers.arxiv_2503_02663.flipIso_symm`, `Papers.arxiv_2503_02663.flipIso_trans`,
  `Papers.arxiv_2503_02663.equivalence_flipIso`, `Papers.arxiv_2503_02663.flipSetoid`,
  `Papers.arxiv_2503_02663.instDecidableRelFlipIso`,
  `Papers.arxiv_2503_02663.FlipIso.numNodes_eq`, `Papers.arxiv_2503_02663.countLabel`,
  `Papers.arxiv_2503_02663.FlipIso.countLabel_eq`,
  `Papers.arxiv_2503_02663.countLabel_le_numNodes`,
  `Papers.arxiv_2503_02663.countLabel_true_add_false`,
  `Papers.arxiv_2503_02663.numNonIsoSiblings`,
  `Papers.arxiv_2503_02663.FlipIso.numNonIsoSiblings_eq`,
  `Papers.arxiv_2503_02663.numNonIsoSiblings_le_numNodes`,
  `Papers.arxiv_2503_02663.numNonIsoSiblings_lt_numNodes`.
* Flip-isomorphism equivalence classes and `2 ^ ℓ` cardinality:
  `Papers.arxiv_2503_02663.pairwiseNodeWith`, `Papers.arxiv_2503_02663.flipIsoClass`,
  `Papers.arxiv_2503_02663.mem_flipIsoClass_iff`,
  `Papers.arxiv_2503_02663.flipIsoClass_eq_iff`,
  `Papers.arxiv_2503_02663.card_flipIsoClass_eq_two_pow`.
* Two-colored binary trees, uncolored embedding, and color inversion:
  `Papers.arxiv_2503_02663.treesOfNumNodesBool`,
  `Papers.arxiv_2503_02663.treesOfNumNodesAndBlack`,
  `Papers.arxiv_2503_02663.card_treesOfNumNodesBool`,
  `Papers.arxiv_2503_02663.card_treesOfNumNodesAndBlack`,
  `Papers.arxiv_2503_02663.ofUnit`,
  `Papers.arxiv_2503_02663.treesOfNumNodesEqEquivZeroBlack`,
  `Papers.arxiv_2503_02663.invertColors`,
  `Papers.arxiv_2503_02663.invertColorsEquivAndBlack`.
* Quotient API on `Quotient (flipSetoid α)`:
  `Papers.arxiv_2503_02663.instDecidableEqQuotientFlipSetoid`,
  `Papers.arxiv_2503_02663.qNumNodes`, `Papers.arxiv_2503_02663.qCountLabel`,
  `Papers.arxiv_2503_02663.qNumNonIsoSiblings`, `Papers.arxiv_2503_02663.nodeClass`,
  `Papers.arxiv_2503_02663.nodeClass_ne_nil`, `Papers.arxiv_2503_02663.nodeClass_injective`,
  `Papers.arxiv_2503_02663.exists_nodeClass_of_ne_nil`,
  `Papers.arxiv_2503_02663.nodeClass_surjective`, `Papers.arxiv_2503_02663.nodeClassEquiv`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.02663`):
* Section 3 (lines 174–217) and Section 4 (lines 342–378):
  `FlipIso`, `equivalence_flipIso`, `flipSetoid`, `numNonIsoSiblings`, `flipIsoClass`,
  `card_flipIsoClass_eq_two_pow`, `qNumNodes`, `qNumNonIsoSiblings`, `nodeClass`.
* Section 5 (`two_color_iso`, lines 680–718):
  `instDecidableRelFlipIso`, `countLabel`, `treesOfNumNodesBool`, `treesOfNumNodesAndBlack`,
  `card_treesOfNumNodesAndBlack`, `ofUnit`, `treesOfNumNodesEqEquivZeroBlack`, `invertColors`,
  `qCountLabel`.
-/

@[expose] public section

open Finset

open Finset.HasAntidiagonal.antidiagonal (fst_le snd_le)

namespace Papers.arxiv_2503_02663

/-! ### Flip-Isomorphism and Basic Invariants -/

section FlipIsoCore

variable {α : Type*}

/-- Flip-isomorphism (labeled-root tree isomorphism) on `BinaryTree α`: two binary trees are
flip-isomorphic if both are `nil`, or both are `node` with equal root labels and either directly
flip-isomorphic children (`node_direct`) or swapped flip-isomorphic children (`node_swap`). -/
inductive FlipIso : BinaryTree α → BinaryTree α → Prop
  | nil : FlipIso .nil .nil
  | node_direct {a : α} {l₁ r₁ l₂ r₂ : BinaryTree α} :
      FlipIso l₁ l₂ → FlipIso r₁ r₂ → FlipIso (.node a l₁ r₁) (.node a l₂ r₂)
  | node_swap {a : α} {l₁ r₁ l₂ r₂ : BinaryTree α} :
      FlipIso l₁ r₂ → FlipIso r₁ l₂ → FlipIso (.node a l₁ r₁) (.node a l₂ r₂)

/-- Flip-isomorphism is reflexive. -/
@[refl]
theorem flipIso_refl (t : BinaryTree α) : FlipIso t t := by
  induction t with
  | nil => exact .nil
  | node a l r ihl ihr => exact .node_direct ihl ihr

/-- Flip-isomorphism is symmetric. -/
@[symm]
theorem flipIso_symm {s t : BinaryTree α} (h : FlipIso s t) : FlipIso t s := by
  induction h with
  | nil => exact .nil
  | node_direct _ _ ihl ihr => exact .node_direct ihl ihr
  | node_swap _ _ ihl ihr => exact .node_swap ihr ihl

/-- Flip-isomorphism is transitive. -/
@[trans]
theorem flipIso_trans {s t u : BinaryTree α} (hst : FlipIso s t) (htu : FlipIso t u) :
    FlipIso s u := by
  induction hst generalizing u with
  | nil =>
    cases htu
    exact .nil
  | node_direct _ _ ihl ihr =>
    cases htu with
    | node_direct hl hr => exact .node_direct (ihl hl) (ihr hr)
    | node_swap hl hr => exact .node_swap (ihl hl) (ihr hr)
  | node_swap _ _ ihl ihr =>
    cases htu with
    | node_direct hl hr => exact .node_swap (ihl hr) (ihr hl)
    | node_swap hl hr => exact .node_direct (ihl hr) (ihr hl)

/-- `FlipIso` is an equivalence relation on `BinaryTree α`. -/
theorem equivalence_flipIso (α : Type*) : Equivalence (FlipIso (α := α)) where
  refl := flipIso_refl
  symm := flipIso_symm
  trans := flipIso_trans

/-- The `Setoid` on `BinaryTree α` induced by flip-isomorphism. -/
def flipSetoid (α : Type*) : Setoid (BinaryTree α) :=
  ⟨FlipIso, equivalence_flipIso α⟩

/-- Definitional unfolding of `flipSetoid`. -/
theorem flipSetoid_def (α : Type*) : flipSetoid α = ⟨FlipIso, equivalence_flipIso α⟩ :=
  rfl

@[simp, grind =]
theorem flipSetoid_r {s t : BinaryTree α} : (flipSetoid α).r s t ↔ FlipIso s t :=
  Iff.rfl

@[simp, grind =]
theorem flipIso_nil_left {t : BinaryTree α} : FlipIso .nil t ↔ t = .nil :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .nil⟩

@[simp, grind =]
theorem flipIso_nil_right {t : BinaryTree α} : FlipIso t .nil ↔ t = .nil :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .nil⟩

/-- Characterization of flip-isomorphism between two `node` trees. -/
theorem flipIso_node_iff {a b : α} {l₁ r₁ l₂ r₂ : BinaryTree α} :
    FlipIso (.node a l₁ r₁) (.node b l₂ r₂) ↔
      a = b ∧ (FlipIso l₁ l₂ ∧ FlipIso r₁ r₂ ∨ FlipIso l₁ r₂ ∧ FlipIso r₁ l₂) := by
  constructor
  · intro h
    cases h with
    | node_direct hl hr => exact ⟨rfl, Or.inl ⟨hl, hr⟩⟩
    | node_swap hl hr => exact ⟨rfl, Or.inr ⟨hl, hr⟩⟩
  · rintro ⟨rfl, ⟨hl, hr⟩ | ⟨hl, hr⟩⟩
    · exact .node_direct hl hr
    · exact .node_swap hl hr

/-- Characterization of flip-isomorphism with a `node` on the left. -/
theorem flipIso_node_left_iff {a : α} {l₁ r₁ t : BinaryTree α} :
    FlipIso (.node a l₁ r₁) t ↔
      ∃ l₂ r₂, t = .node a l₂ r₂ ∧
        (FlipIso l₁ l₂ ∧ FlipIso r₁ r₂ ∨ FlipIso l₁ r₂ ∧ FlipIso r₁ l₂) := by
  cases t with
  | nil => simp
  | node b l₂ r₂ =>
    rw [flipIso_node_iff]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨l₂, r₂, rfl, h⟩
    · rintro ⟨l₂', r₂', h, h'⟩
      cases h
      exact ⟨rfl, h'⟩

/-- Characterization of flip-isomorphism with a `node` on the right. -/
theorem flipIso_node_right_iff {s : BinaryTree α} {a : α} {l₂ r₂ : BinaryTree α} :
    FlipIso s (.node a l₂ r₂) ↔
      ∃ l₁ r₁, s = .node a l₁ r₁ ∧
        (FlipIso l₁ l₂ ∧ FlipIso r₁ r₂ ∨ FlipIso l₁ r₂ ∧ FlipIso r₁ l₂) := by
  constructor
  · intro h
    obtain ⟨l₁, r₁, hs, h'⟩ := flipIso_node_left_iff.mp (flipIso_symm h)
    refine ⟨l₁, r₁, hs, ?_⟩
    rcases h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨flipIso_symm h₁, flipIso_symm h₂⟩
    · exact Or.inr ⟨flipIso_symm h₂, flipIso_symm h₁⟩
  · rintro ⟨l₁, r₁, rfl, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    · exact .node_direct h₁ h₂
    · exact .node_swap h₁ h₂

/-- Boolean decision procedure for `FlipIso`, matching `two_color_iso`. -/
def flipIsoDecide [DecidableEq α] : BinaryTree α → BinaryTree α → Bool
  | .nil, .nil => true
  | .nil, .node _ _ _ => false
  | .node _ _ _, .nil => false
  | .node a l₁ r₁, .node b l₂ r₂ =>
    decide (a = b) &&
      ((flipIsoDecide l₁ l₂ && flipIsoDecide r₁ r₂) ||
        (flipIsoDecide l₁ r₂ && flipIsoDecide r₁ l₂))

/-- `flipIsoDecide` returns `true` if and only if the two trees are flip-isomorphic. -/
theorem flipIsoDecide_eq_true_iff [DecidableEq α] (s t : BinaryTree α) :
    flipIsoDecide s t = true ↔ FlipIso s t := by
  induction s generalizing t with
  | nil =>
    cases t <;> simp [flipIsoDecide]
  | node a l₁ r₁ ihl ihr =>
    cases t with
    | nil => simp [flipIsoDecide]
    | node b l₂ r₂ =>
      simp only [flipIsoDecide, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        ihl, ihr, flipIso_node_iff]

/-- Computable decidability of flip-isomorphism whenever node labels have decidable equality. -/
instance instDecidableRelFlipIso [DecidableEq α] : DecidableRel (FlipIso (α := α)) :=
  fun s t ↦ decidable_of_iff (flipIsoDecide s t = true) (flipIsoDecide_eq_true_iff s t)

/-- Flip-isomorphic binary trees have the same number of internal nodes. -/
theorem FlipIso.numNodes_eq {s t : BinaryTree α} (h : FlipIso s t) : s.numNodes = t.numNodes := by
  induction h with
  | nil => rfl
  | node_direct _ _ ihl ihr => simp [ihl, ihr]
  | node_swap _ _ ihl ihr => simp [ihl, ihr, Nat.add_comm]

end FlipIsoCore

section CountLabelAndSiblings

variable {α : Type*} [DecidableEq α]

/-- Number of internal nodes in a binary tree whose label equals `a`. -/
def countLabel (a : α) : BinaryTree α → ℕ
  | .nil => 0
  | .node b l r => countLabel a l + countLabel a r + if b = a then 1 else 0

@[simp, grind =]
theorem countLabel_nil (a : α) : countLabel a .nil = 0 :=
  rfl

@[simp, grind =]
theorem countLabel_node (a b : α) (l r : BinaryTree α) :
    countLabel a (.node b l r) = countLabel a l + countLabel a r + if b = a then 1 else 0 :=
  rfl

/-- Flip-isomorphic trees have the same count of every node label `a`. -/
theorem FlipIso.countLabel_eq {s t : BinaryTree α} (h : FlipIso s t) (a : α) :
    countLabel a s = countLabel a t := by
  induction h with
  | nil => rfl
  | node_direct _ _ ihl ihr => simp [ihl, ihr]
  | node_swap _ _ ihl ihr => simp [ihl, ihr, Nat.add_comm]

/-- The count of nodes labeled `a` never exceeds `numNodes`. -/
theorem countLabel_le_numNodes (a : α) (t : BinaryTree α) : countLabel a t ≤ t.numNodes := by
  induction t with
  | nil => simp
  | node b l r ihl ihr =>
    simp only [countLabel_node, BinaryTree.numNodes]
    split_ifs <;> omega

/-- Every internal node of a `Bool`-labeled tree is labeled either `true` or `false`. -/
theorem countLabel_true_add_false (t : BinaryTree Bool) :
    countLabel true t + countLabel false t = t.numNodes := by
  induction t with
  | nil => simp
  | node b l r ihl ihr =>
    cases b <;> simp <;> omega

/-- Number of internal nodes whose left and right child subtrees are not flip-isomorphic. -/
def numNonIsoSiblings : BinaryTree α → ℕ
  | .nil => 0
  | .node _ l r => numNonIsoSiblings l + numNonIsoSiblings r + if FlipIso l r then 0 else 1

@[simp, grind =]
theorem numNonIsoSiblings_nil : numNonIsoSiblings (.nil : BinaryTree α) = 0 :=
  rfl

@[simp, grind =]
theorem numNonIsoSiblings_node (a : α) (l r : BinaryTree α) :
    numNonIsoSiblings (.node a l r) =
      numNonIsoSiblings l + numNonIsoSiblings r + if FlipIso l r then 0 else 1 :=
  rfl

/-- Flip-isomorphic trees have the same number of non-isomorphic sibling pairs. -/
theorem FlipIso.numNonIsoSiblings_eq {s t : BinaryTree α} (h : FlipIso s t) :
    numNonIsoSiblings s = numNonIsoSiblings t := by
  induction h with
  | nil => rfl
  | node_direct hl hr ihl ihr =>
    have hiff : FlipIso _ _ ↔ FlipIso _ _ :=
      ⟨fun h ↦ flipIso_trans (flipIso_symm hl) (flipIso_trans h hr),
       fun h ↦ flipIso_trans hl (flipIso_trans h (flipIso_symm hr))⟩
    simp only [numNonIsoSiblings_node, ihl, ihr, hiff]
  | node_swap hl hr ihl ihr =>
    have hiff : FlipIso _ _ ↔ FlipIso _ _ :=
      ⟨fun h ↦ flipIso_trans (flipIso_symm hr) (flipIso_trans (flipIso_symm h) hl),
       fun h ↦ flipIso_trans hl (flipIso_trans (flipIso_symm h) (flipIso_symm hr))⟩
    simp only [numNonIsoSiblings_node, ihl, ihr, hiff, Nat.add_comm]

/-- The number of non-isomorphic sibling pairs is at most `numNodes`. -/
theorem numNonIsoSiblings_le_numNodes (t : BinaryTree α) :
    numNonIsoSiblings t ≤ t.numNodes := by
  induction t with
  | nil => simp
  | node _ l r ihl ihr =>
    simp only [numNonIsoSiblings_node, BinaryTree.numNodes]
    split_ifs <;> omega

/-- Any non-empty tree (`0 < t.numNodes`) has strictly fewer non-isomorphic sibling pairs than
internal nodes. -/
theorem numNonIsoSiblings_lt_numNodes {t : BinaryTree α} (ht : 0 < t.numNodes) :
    numNonIsoSiblings t < t.numNodes := by
  induction t with
  | nil => simp at ht
  | node _ l r ihl ihr =>
    simp only [numNonIsoSiblings_node, BinaryTree.numNodes]
    split_ifs with h
    · have hl := numNonIsoSiblings_le_numNodes l
      have hr := numNonIsoSiblings_le_numNodes r
      omega
    · have hpos : 0 < l.numNodes ∨ 0 < r.numNodes := by
        by_contra hcon
        push Not at hcon
        have hl0 : l = .nil := by cases l <;> simp_all
        have hr0 : r = .nil := by cases r <;> simp_all
        exact h (by simp [hl0, hr0])
      rcases hpos with hlpos | hrpos
      · have hlt := ihl hlpos
        have hr := numNonIsoSiblings_le_numNodes r
        omega
      · have hl := numNonIsoSiblings_le_numNodes l
        have hlt := ihr hrpos
        omega

end CountLabelAndSiblings

/-! ### Flip-Isomorphism Equivalence Classes and `2 ^ ℓ` Cardinality -/

section FlipIsoClass

/-- All binary trees `.node a l r` with `l ∈ L` and `r ∈ R`. -/
def pairwiseNodeWith {α : Type*} (a : α) (L R : Finset (BinaryTree α)) :
    Finset (BinaryTree α) :=
  (L ×ˢ R).map
    ⟨fun x ↦ .node a x.1 x.2, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h⟩

/-- Definitional unfolding of `pairwiseNodeWith`. -/
theorem pairwiseNodeWith_def {α : Type*} (a : α) (L R : Finset (BinaryTree α)) :
    pairwiseNodeWith a L R =
      (L ×ˢ R).map ⟨fun x ↦ .node a x.1 x.2, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h⟩ :=
  rfl

@[simp, grind =]
theorem mem_pairwiseNodeWith {α : Type*} {a : α} {L R : Finset (BinaryTree α)}
    {t : BinaryTree α} :
    t ∈ pairwiseNodeWith a L R ↔ ∃ l ∈ L, ∃ r ∈ R, t = .node a l r := by
  simp only [pairwiseNodeWith_def, Finset.mem_map, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨l, r, ⟨hl, hr⟩, rfl⟩
    exact ⟨l, hl, r, hr, rfl⟩
  · rintro ⟨l, hl, r, hr, rfl⟩
    exact ⟨l, r, ⟨hl, hr⟩, rfl⟩

@[simp, grind =]
theorem card_pairwiseNodeWith {α : Type*} (a : α) (L R : Finset (BinaryTree α)) :
    #(pairwiseNodeWith a L R) = #L * #R := by
  rw [pairwiseNodeWith_def, Finset.card_map, Finset.card_product]

/-- Specialization of `pairwiseNodeWith` to `Unit` labels recovers Mathlib's `pairwiseNode`. -/
theorem pairwiseNodeWith_unit (L R : Finset (BinaryTree Unit)) :
    pairwiseNodeWith () L R = BinaryTree.pairwiseNode L R :=
  rfl

variable {α : Type*} [DecidableEq α]

/-- The finite set of all binary trees flip-isomorphic to `t`. -/
def flipIsoClass : BinaryTree α → Finset (BinaryTree α)
  | .nil => {.nil}
  | .node a l r =>
    let S₁ := pairwiseNodeWith a (flipIsoClass l) (flipIsoClass r)
    let S₂ := pairwiseNodeWith a (flipIsoClass r) (flipIsoClass l)
    if FlipIso l r then S₁ else S₁ ∪ S₂

@[simp, grind =]
theorem flipIsoClass_nil : flipIsoClass (.nil : BinaryTree α) = {.nil} :=
  rfl

@[simp, grind =]
theorem flipIsoClass_node (a : α) (l r : BinaryTree α) :
    flipIsoClass (.node a l r) =
      let S₁ := pairwiseNodeWith a (flipIsoClass l) (flipIsoClass r)
      let S₂ := pairwiseNodeWith a (flipIsoClass r) (flipIsoClass l)
      if FlipIso l r then S₁ else S₁ ∪ S₂ :=
  rfl

/-- Membership in `flipIsoClass t` is equivalent to being flip-isomorphic to `t`. -/
@[simp, grind =]
theorem mem_flipIsoClass_iff {s t : BinaryTree α} : s ∈ flipIsoClass t ↔ FlipIso s t := by
  induction t generalizing s with
  | nil => simp
  | node a l r ihl ihr =>
    simp only [flipIsoClass_node]
    split_ifs with hlr
    · simp only [mem_pairwiseNodeWith, ihl, ihr, flipIso_node_right_iff]
      constructor
      · rintro ⟨l', hl', r', hr', rfl⟩
        exact ⟨l', r', rfl, Or.inl ⟨hl', hr'⟩⟩
      · rintro ⟨l', r', rfl, ⟨hl', hr'⟩ | ⟨hl', hr'⟩⟩
        · exact ⟨l', hl', r', hr', rfl⟩
        · exact ⟨l', flipIso_trans hl' (flipIso_symm hlr), r', flipIso_trans hr' hlr, rfl⟩
    · simp only [Finset.mem_union, mem_pairwiseNodeWith, ihl, ihr, flipIso_node_right_iff]
      constructor
      · rintro (⟨l', hl', r', hr', rfl⟩ | ⟨l', hl', r', hr', rfl⟩)
        · exact ⟨l', r', rfl, Or.inl ⟨hl', hr'⟩⟩
        · exact ⟨l', r', rfl, Or.inr ⟨hl', hr'⟩⟩
      · rintro ⟨l', r', rfl, ⟨hl', hr'⟩ | ⟨hl', hr'⟩⟩
        · exact Or.inl ⟨l', hl', r', hr', rfl⟩
        · exact Or.inr ⟨l', hl', r', hr', rfl⟩

/-- Two trees have equal `flipIsoClass` finsets if and only if they are flip-isomorphic. -/
theorem flipIsoClass_eq_iff {s t : BinaryTree α} :
    flipIsoClass s = flipIsoClass t ↔ FlipIso s t := by
  constructor
  · intro h
    have hs : s ∈ flipIsoClass s := mem_flipIsoClass_iff.mpr (flipIso_refl s)
    rw [h, mem_flipIsoClass_iff] at hs
    exact hs
  · intro h
    ext u
    simp only [mem_flipIsoClass_iff]
    exact ⟨fun hu ↦ flipIso_trans hu h, fun hu ↦ flipIso_trans hu (flipIso_symm h)⟩

/-- Exact equivalence-class cardinality: `#(flipIsoClass t) = 2 ^ numNonIsoSiblings t`. -/
theorem card_flipIsoClass_eq_two_pow (t : BinaryTree α) :
    #(flipIsoClass t) = 2 ^ numNonIsoSiblings t := by
  induction t with
  | nil => simp
  | node a l r ihl ihr =>
    simp only [flipIsoClass_node, numNonIsoSiblings_node]
    split_ifs with hlr
    · rw [card_pairwiseNodeWith, ihl, ihr, pow_add, pow_add]
      simp
    · have hdisj : Disjoint
          (pairwiseNodeWith a (flipIsoClass l) (flipIsoClass r))
          (pairwiseNodeWith a (flipIsoClass r) (flipIsoClass l)) := by
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        rw [mem_pairwiseNodeWith] at hu₁ hu₂
        rcases hu₁ with ⟨l₁, hl₁, r₁, hr₁, rfl⟩
        rcases hu₂ with ⟨l₂, hl₂, r₂, hr₂, heq⟩
        cases heq
        rw [mem_flipIsoClass_iff] at hl₁ hl₂
        exact hlr (flipIso_trans (flipIso_symm hl₁) hl₂)
      rw [Finset.card_union_of_disjoint hdisj, card_pairwiseNodeWith, card_pairwiseNodeWith,
        ihl, ihr, pow_add, pow_succ]
      ring

end FlipIsoClass

/-! ### Two-Colored Trees, Uncolored Embedding, and Color Inversion -/

section TwoColoredTrees

/-- The finite set of all `Bool`-labeled binary trees with `n` internal nodes. -/
def treesOfNumNodesBool : ℕ → Finset (BinaryTree Bool)
  | 0 => {.nil}
  | n + 1 =>
    (Finset.antidiagonal n).attach.biUnion fun ijh ↦
      pairwiseNodeWith false (treesOfNumNodesBool ijh.1.1) (treesOfNumNodesBool ijh.1.2) ∪
        pairwiseNodeWith true (treesOfNumNodesBool ijh.1.1) (treesOfNumNodesBool ijh.1.2)
decreasing_by
  · simp_wf; have := fst_le ijh.2; omega
  · simp_wf; have := snd_le ijh.2; omega

@[simp, grind =]
theorem treesOfNumNodesBool_zero : treesOfNumNodesBool 0 = {.nil} := by
  rw [treesOfNumNodesBool]

/-- Recursive formula for `treesOfNumNodesBool (n + 1)`. -/
theorem treesOfNumNodesBool_succ (n : ℕ) :
    treesOfNumNodesBool (n + 1) =
      (Finset.antidiagonal n).biUnion fun ij ↦
        pairwiseNodeWith false (treesOfNumNodesBool ij.1) (treesOfNumNodesBool ij.2) ∪
          pairwiseNodeWith true (treesOfNumNodesBool ij.1) (treesOfNumNodesBool ij.2) := by
  rw [treesOfNumNodesBool]
  ext t
  simp

/-- Membership in `treesOfNumNodesBool n` characterizes `Bool`-labeled trees with `n` nodes. -/
@[simp, grind =]
theorem mem_treesOfNumNodesBool_iff {t : BinaryTree Bool} {n : ℕ} :
    t ∈ treesOfNumNodesBool n ↔ t.numNodes = n := by
  induction t generalizing n with
  | nil => cases n <;> simp [treesOfNumNodesBool_succ]
  | node b l r ihl ihr =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [treesOfNumNodesBool_succ, Finset.mem_biUnion, Finset.mem_antidiagonal,
        Finset.mem_union, mem_pairwiseNodeWith, BinaryTree.numNodes]
      constructor
      · rintro ⟨⟨n₁, n₂⟩, hsum, ⟨l', hl', r', hr', heq⟩ | ⟨l', hl', r', hr', heq⟩⟩ <;>
          · cases heq
            rw [ihl] at hl'
            rw [ihr] at hr'
            dsimp only at hsum
            omega
      · intro h
        refine ⟨(l.numNodes, r.numNodes), ?_, ?_⟩
        · dsimp only; omega
        · cases b
          · exact Or.inl ⟨l, ihl.mpr rfl, r, ihr.mpr rfl, rfl⟩
          · exact Or.inr ⟨l, ihl.mpr rfl, r, ihr.mpr rfl, rfl⟩

/-- Number of `Bool`-labeled binary trees on `n` nodes is `2 ^ n * catalan n`. -/
theorem card_treesOfNumNodesBool (n : ℕ) : #(treesOfNumNodesBool n) = 2 ^ n * catalan n := by
  induction n using Nat.case_strong_induction_on with
  | zero => simp
  | succ n ih =>
    rw [treesOfNumNodesBool_succ, Finset.card_biUnion]
    · have hsum :
          ∑ ij ∈ Finset.antidiagonal n,
            #(pairwiseNodeWith false (treesOfNumNodesBool ij.1) (treesOfNumNodesBool ij.2) ∪
              pairwiseNodeWith true (treesOfNumNodesBool ij.1) (treesOfNumNodesBool ij.2)) =
            ∑ ij ∈ Finset.antidiagonal n,
              2 ^ (n + 1) * (catalan ij.1 * catalan ij.2) := by
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        have hdisj : Disjoint
            (pairwiseNodeWith false (treesOfNumNodesBool ij.1) (treesOfNumNodesBool ij.2))
            (pairwiseNodeWith true (treesOfNumNodesBool ij.1) (treesOfNumNodesBool ij.2)) := by
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          rw [mem_pairwiseNodeWith] at hu₁ hu₂
          rcases hu₁ with ⟨_, _, _, _, rfl⟩
          rcases hu₂ with ⟨_, _, _, _, heq⟩
          cases heq
        rw [Finset.card_union_of_disjoint hdisj, card_pairwiseNodeWith, card_pairwiseNodeWith,
          ih _ (fst_le hij), ih _ (snd_le hij)]
        have hpow : 2 ^ ij.1 * 2 ^ ij.2 = 2 ^ n := by
          rw [← pow_add, Finset.mem_antidiagonal.mp hij]
        calc
          2 ^ ij.1 * catalan ij.1 * (2 ^ ij.2 * catalan ij.2) +
              2 ^ ij.1 * catalan ij.1 * (2 ^ ij.2 * catalan ij.2)
              = 2 * (2 ^ ij.1 * 2 ^ ij.2) * (catalan ij.1 * catalan ij.2) := by ring
          _ = 2 ^ (n + 1) * (catalan ij.1 * catalan ij.2) := by
              rw [hpow, ← pow_succ']
      rw [hsum, ← Finset.mul_sum, ← catalan_succ']
    · intro ij₁ _ ij₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      simp only [Finset.mem_union, mem_pairwiseNodeWith, mem_treesOfNumNodesBool_iff] at hu₁ hu₂
      rcases hu₁ with ⟨l₁, hl₁, r₁, hr₁, rfl⟩ | ⟨l₁, hl₁, r₁, hr₁, rfl⟩ <;>
        rcases hu₂ with ⟨l₂, hl₂, r₂, hr₂, heq⟩ | ⟨l₂, hl₂, r₂, hr₂, heq⟩ <;>
        cases heq <;> exact hne (Prod.ext (hl₁.symm.trans hl₂) (hr₁.symm.trans hr₂))

/-- The finite set of `Bool`-labeled binary trees with `n` internal nodes and `c` `true` nodes. -/
def treesOfNumNodesAndBlack (n c : ℕ) : Finset (BinaryTree Bool) :=
  (treesOfNumNodesBool n).filter (fun t ↦ countLabel true t = c)

/-- Definitional unfolding of `treesOfNumNodesAndBlack`. -/
theorem treesOfNumNodesAndBlack_def (n c : ℕ) :
    treesOfNumNodesAndBlack n c = (treesOfNumNodesBool n).filter (fun t ↦ countLabel true t = c) :=
  rfl

/-- Membership in `treesOfNumNodesAndBlack n c` characterizes `n`-node trees with `c` `true`
(black) nodes. -/
@[simp, grind =]
theorem mem_treesOfNumNodesAndBlack_iff {t : BinaryTree Bool} {n c : ℕ} :
    t ∈ treesOfNumNodesAndBlack n c ↔ t.numNodes = n ∧ countLabel true t = c := by
  simp [treesOfNumNodesAndBlack_def]

private lemma card_biUnion_pairwiseNodeWith_andBlack (b : Bool) (n k : ℕ)
    (ih : ∀ m ≤ n, ∀ c, #(treesOfNumNodesAndBlack m c) = m.choose c * catalan m) :
    #((Finset.antidiagonal n ×ˢ Finset.antidiagonal k).biUnion fun p ↦
        pairwiseNodeWith b
          (treesOfNumNodesAndBlack p.1.1 p.2.1)
          (treesOfNumNodesAndBlack p.1.2 p.2.2)) =
      n.choose k * catalan (n + 1) := by
  rw [Finset.card_biUnion]
  · have hprod :
        ∑ p ∈ Finset.antidiagonal n ×ˢ Finset.antidiagonal k,
          #(pairwiseNodeWith b
            (treesOfNumNodesAndBlack p.1.1 p.2.1)
            (treesOfNumNodesAndBlack p.1.2 p.2.2)) =
          ∑ ij ∈ Finset.antidiagonal n,
            (catalan ij.1 * catalan ij.2) *
              ∑ ab ∈ Finset.antidiagonal k, ij.1.choose ab.1 * ij.2.choose ab.2 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [card_pairwiseNodeWith, ih ij.1 (fst_le hij), ih ij.2 (snd_le hij)]
      ring
    rw [hprod]
    have hvan :
        ∑ ij ∈ Finset.antidiagonal n,
          (catalan ij.1 * catalan ij.2) *
            ∑ ab ∈ Finset.antidiagonal k, ij.1.choose ab.1 * ij.2.choose ab.2 =
          ∑ ij ∈ Finset.antidiagonal n, (catalan ij.1 * catalan ij.2) * n.choose k := by
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [← Nat.add_choose_eq, Finset.mem_antidiagonal.mp hij]
    rw [hvan, ← Finset.sum_mul, ← catalan_succ', mul_comm]
  · intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [mem_pairwiseNodeWith, mem_treesOfNumNodesAndBlack_iff] at hu₁ hu₂
    rcases hu₁ with ⟨l₁, ⟨hl₁n, hl₁c⟩, r₁, ⟨hr₁n, hr₁c⟩, rfl⟩
    rcases hu₂ with ⟨l₂, ⟨hl₂n, hl₂c⟩, r₂, ⟨hr₂n, hr₂c⟩, heq⟩
    cases heq
    exact hne (Prod.ext
      (Prod.ext (hl₁n.symm.trans hl₂n) (hr₁n.symm.trans hr₂n))
      (Prod.ext (hl₁c.symm.trans hl₂c) (hr₁c.symm.trans hr₂c)))

private theorem treesOfNumNodesAndBlack_succ_zero (n : ℕ) :
    treesOfNumNodesAndBlack (n + 1) 0 =
      (Finset.antidiagonal n ×ˢ Finset.antidiagonal 0).biUnion fun p ↦
        pairwiseNodeWith false
          (treesOfNumNodesAndBlack p.1.1 p.2.1)
          (treesOfNumNodesAndBlack p.1.2 p.2.2) := by
  ext t
  simp only [mem_treesOfNumNodesAndBlack_iff, Finset.mem_biUnion, Finset.mem_product,
    Finset.mem_antidiagonal, mem_pairwiseNodeWith]
  constructor
  · rintro ⟨htn, htc⟩
    cases t with
    | nil => simp at htn
    | node b l r =>
      cases b
      · simp only [BinaryTree.numNodes, countLabel_node, Bool.false_eq_true, ↓reduceIte,
          add_zero, Nat.add_eq_zero_iff] at htn htc
        refine ⟨((l.numNodes, r.numNodes), (0, 0)), ⟨?_, rfl⟩,
          l, ⟨rfl, htc.1⟩, r, ⟨rfl, htc.2⟩, rfl⟩
        dsimp only; omega
      · simp at htc
  · rintro ⟨p, ⟨hn, hc⟩, l, ⟨hl₁, hl₂⟩, r, ⟨hr₁, hr₂⟩, rfl⟩
    simp only [BinaryTree.numNodes, countLabel_node, Bool.false_eq_true, ↓reduceIte, add_zero]
    omega

private theorem treesOfNumNodesAndBlack_succ_succ (n c : ℕ) :
    treesOfNumNodesAndBlack (n + 1) (c + 1) =
      ((Finset.antidiagonal n ×ˢ Finset.antidiagonal (c + 1)).biUnion fun p ↦
        pairwiseNodeWith false
          (treesOfNumNodesAndBlack p.1.1 p.2.1)
          (treesOfNumNodesAndBlack p.1.2 p.2.2)) ∪
      ((Finset.antidiagonal n ×ˢ Finset.antidiagonal c).biUnion fun p ↦
        pairwiseNodeWith true
          (treesOfNumNodesAndBlack p.1.1 p.2.1)
          (treesOfNumNodesAndBlack p.1.2 p.2.2)) := by
  ext t
  simp only [mem_treesOfNumNodesAndBlack_iff, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_product, Finset.mem_antidiagonal, mem_pairwiseNodeWith]
  constructor
  · rintro ⟨htn, htc⟩
    cases t with
    | nil => simp at htn
    | node b l r =>
      cases b
      · simp only [BinaryTree.numNodes, countLabel_node, Bool.false_eq_true, ↓reduceIte,
          add_zero] at htn htc
        refine Or.inl ⟨((l.numNodes, r.numNodes), (countLabel true l, countLabel true r)),
          ⟨?_, htc⟩, l, ⟨rfl, rfl⟩, r, ⟨rfl, rfl⟩, rfl⟩
        dsimp only; omega
      · simp only [BinaryTree.numNodes, countLabel_node, ↓reduceIte] at htn htc
        refine Or.inr ⟨((l.numNodes, r.numNodes), (countLabel true l, countLabel true r)),
          ⟨?_, ?_⟩, l, ⟨rfl, rfl⟩, r, ⟨rfl, rfl⟩, rfl⟩ <;> dsimp only <;> omega
  · rintro (⟨⟨⟨n₁, n₂⟩, ⟨c₁, c₂⟩⟩, ⟨hn, hc⟩, l, ⟨hl₁, hl₂⟩, r, ⟨hr₁, hr₂⟩, rfl⟩ |
      ⟨⟨⟨n₁, n₂⟩, ⟨c₁, c₂⟩⟩, ⟨hn, hc⟩, l, ⟨hl₁, hl₂⟩, r, ⟨hr₁, hr₂⟩, rfl⟩)
    · dsimp only at hn hc hl₁ hl₂ hr₁ hr₂
      simp only [BinaryTree.numNodes, countLabel_node, Bool.false_eq_true, ↓reduceIte, add_zero]
      omega
    · dsimp only at hn hc hl₁ hl₂ hr₁ hr₂
      simp only [BinaryTree.numNodes, countLabel_node, ↓reduceIte]
      omega

/-- Number of `Bool`-labeled binary trees with `n` internal nodes and `c` `true` nodes is
`n.choose c * catalan n`. -/
theorem card_treesOfNumNodesAndBlack (n c : ℕ) :
    #(treesOfNumNodesAndBlack n c) = n.choose c * catalan n := by
  induction n using Nat.case_strong_induction_on generalizing c with
  | zero =>
    cases c with
    | zero =>
      have h0 : treesOfNumNodesAndBlack 0 0 = {.nil} := by
        ext t
        simp only [mem_treesOfNumNodesAndBlack_iff, Finset.mem_singleton]
        exact ⟨fun ⟨ht, _⟩ ↦ by cases t <;> simp_all, fun ht ↦ by subst ht; simp⟩
      simp [h0]
    | succ c =>
      have hc : treesOfNumNodesAndBlack 0 (c + 1) = ∅ := by
        ext t
        simp only [mem_treesOfNumNodesAndBlack_iff, Finset.notMem_empty, iff_false, not_and]
        intro ht
        have := countLabel_le_numNodes true t
        omega
      simp [hc]
  | succ n ih =>
    cases c with
    | zero =>
      rw [treesOfNumNodesAndBlack_succ_zero,
        card_biUnion_pairwiseNodeWith_andBlack false n 0 ih,
        Nat.choose_zero_right, Nat.choose_zero_right]
    | succ c =>
      have hdisj : Disjoint
          ((Finset.antidiagonal n ×ˢ Finset.antidiagonal (c + 1)).biUnion fun p ↦
            pairwiseNodeWith false
              (treesOfNumNodesAndBlack p.1.1 p.2.1)
              (treesOfNumNodesAndBlack p.1.2 p.2.2))
          ((Finset.antidiagonal n ×ˢ Finset.antidiagonal c).biUnion fun p ↦
            pairwiseNodeWith true
              (treesOfNumNodesAndBlack p.1.1 p.2.1)
              (treesOfNumNodesAndBlack p.1.2 p.2.2)) := by
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        simp only [Finset.mem_biUnion, mem_pairwiseNodeWith] at hu₁ hu₂
        rcases hu₁ with ⟨_, _, _, _, _, _, rfl⟩
        rcases hu₂ with ⟨_, _, _, _, _, _, heq⟩
        cases heq
      rw [treesOfNumNodesAndBlack_succ_succ, Finset.card_union_of_disjoint hdisj,
        card_biUnion_pairwiseNodeWith_andBlack false n (c + 1) ih,
        card_biUnion_pairwiseNodeWith_andBlack true n c ih,
        ← add_mul, Nat.add_comm (n.choose (c + 1)) (n.choose c), Nat.choose_succ_succ]

/-- Canonical embedding of uncolored binary trees into `Bool`-labeled trees with all nodes
colored `false` (white). -/
def ofUnit : BinaryTree Unit → BinaryTree Bool
  | .nil => .nil
  | .node () l r => .node false (ofUnit l) (ofUnit r)

@[simp, grind =]
theorem ofUnit_nil : ofUnit .nil = .nil :=
  rfl

@[simp, grind =]
theorem ofUnit_node (u : Unit) (l r : BinaryTree Unit) :
    ofUnit (.node u l r) = .node false (ofUnit l) (ofUnit r) := by
  cases u; rfl

/-- `ofUnit` is injective. -/
theorem ofUnit_injective : Function.Injective ofUnit := by
  intro u v h
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | node _ _ _ => simp at h
  | node u₀ l₁ r₁ ihl ihr =>
    cases v with
    | nil => simp at h
    | node v₀ l₂ r₂ =>
      cases u₀
      cases v₀
      simp only [ofUnit_node, BinaryTree.node.injEq, true_and] at h
      rw [ihl h.1, ihr h.2]

/-- `ofUnit` reflects and preserves flip-isomorphism. -/
@[simp, grind =]
theorem flipIso_ofUnit_iff {u v : BinaryTree Unit} :
    FlipIso (ofUnit u) (ofUnit v) ↔ FlipIso u v := by
  induction u generalizing v with
  | nil => cases v <;> simp
  | node u₀ l₁ r₁ ihl ihr =>
    cases u₀
    cases v with
    | nil => simp
    | node v₀ l₂ r₂ =>
      cases v₀
      simp [flipIso_node_iff, ihl, ihr]

@[simp, grind =]
theorem numNodes_ofUnit (u : BinaryTree Unit) : (ofUnit u).numNodes = u.numNodes := by
  induction u with
  | nil => rfl
  | node u₀ l r ihl ihr =>
    cases u₀
    simp [ihl, ihr]

@[simp, grind =]
theorem numNonIsoSiblings_ofUnit (u : BinaryTree Unit) :
    numNonIsoSiblings (ofUnit u) = numNonIsoSiblings u := by
  induction u with
  | nil => rfl
  | node u₀ l r ihl ihr =>
    cases u₀
    simp [ihl, ihr]

@[simp, grind =]
theorem countLabel_true_ofUnit (u : BinaryTree Unit) : countLabel true (ofUnit u) = 0 := by
  induction u with
  | nil => rfl
  | node u₀ l r ihl ihr =>
    cases u₀
    simp [ihl, ihr]

/-- Mapping an `ofUnit` tree back to `Unit` labels recovers the original uncolored tree. -/
theorem ofUnit_map_unit (u : BinaryTree Unit) :
    (ofUnit u).map (fun _ ↦ ()) = u := by
  induction u with
  | nil => rfl
  | node u₀ l r ihl ihr =>
    cases u₀
    simp [BinaryTree.map, ihl, ihr]

/-- A `Bool`-labeled tree with zero `true` nodes equals `ofUnit` of its underlying shape. -/
theorem ofUnit_map_of_countLabel_zero {t : BinaryTree Bool} (ht : countLabel true t = 0) :
    ofUnit (t.map (fun _ ↦ ())) = t := by
  induction t with
  | nil => rfl
  | node b l r ihl ihr =>
    cases b
    · simp only [countLabel_node, Bool.false_eq_true, ↓reduceIte, add_zero,
        Nat.add_eq_zero_iff] at ht
      simp [BinaryTree.map, ihl ht.1, ihr ht.2]
    · simp at ht

/-- Forgetting `Bool` labels to `Unit` preserves `numNodes`. -/
theorem numNodes_map_unit (t : BinaryTree Bool) :
    (t.map (fun _ ↦ ())).numNodes = t.numNodes := by
  induction t with
  | nil => rfl
  | node _ l r ihl ihr => simp [BinaryTree.map, ihl, ihr]

/-- Canonical bijection induced by `ofUnit` between uncolored binary trees on `n` nodes and
`Bool`-labeled binary trees on `n` nodes with `0` `true` nodes. -/
def treesOfNumNodesEqEquivZeroBlack (n : ℕ) :
    BinaryTree.treesOfNumNodesEq n ≃ treesOfNumNodesAndBlack n 0 where
  toFun u :=
    ⟨ofUnit u.1, mem_treesOfNumNodesAndBlack_iff.mpr
      ⟨by rw [numNodes_ofUnit, BinaryTree.mem_treesOfNumNodesEq.mp u.2],
        countLabel_true_ofUnit u.1⟩⟩
  invFun t :=
    ⟨t.1.map (fun _ ↦ ()), BinaryTree.mem_treesOfNumNodesEq.mpr
      (by rw [numNodes_map_unit, (mem_treesOfNumNodesAndBlack_iff.mp t.2).1])⟩
  left_inv u := Subtype.ext (ofUnit_map_unit u.1)
  right_inv t :=
    Subtype.ext (ofUnit_map_of_countLabel_zero (mem_treesOfNumNodesAndBlack_iff.mp t.2).2)

@[simp]
theorem treesOfNumNodesEqEquivZeroBlack_apply (n : ℕ) (u : BinaryTree.treesOfNumNodesEq n) :
    (treesOfNumNodesEqEquivZeroBlack n u).1 = ofUnit u.1 :=
  rfl

@[simp]
theorem treesOfNumNodesEqEquivZeroBlack_symm_apply (n : ℕ) (t : treesOfNumNodesAndBlack n 0) :
    ((treesOfNumNodesEqEquivZeroBlack n).symm t).1 = t.1.map (fun _ ↦ ()) :=
  rfl

/-- Color-flip involution on `Bool`-labeled binary trees (`BinaryTree.map Bool.not`). -/
def invertColors : BinaryTree Bool → BinaryTree Bool :=
  BinaryTree.map Bool.not

/-- Definitional unfolding of `invertColors`. -/
theorem invertColors_def : invertColors = BinaryTree.map Bool.not :=
  rfl

@[simp, grind =]
theorem invertColors_nil : invertColors .nil = .nil :=
  rfl

@[simp, grind =]
theorem invertColors_node (b : Bool) (l r : BinaryTree Bool) :
    invertColors (.node b l r) = .node (!b) (invertColors l) (invertColors r) :=
  rfl

@[simp, grind =]
theorem invertColors_invertColors (t : BinaryTree Bool) : invertColors (invertColors t) = t := by
  induction t with
  | nil => rfl
  | node b l r ihl ihr => simp [ihl, ihr]

/-- `invertColors` is an involution. -/
theorem invertColors_involutive : Function.Involutive invertColors :=
  invertColors_invertColors

/-- Color inversion preserves and reflects flip-isomorphism. -/
@[simp, grind =]
theorem flipIso_invertColors_iff {s t : BinaryTree Bool} :
    FlipIso (invertColors s) (invertColors t) ↔ FlipIso s t := by
  induction s generalizing t with
  | nil => cases t <;> simp
  | node a l₁ r₁ ihl ihr =>
    cases t with
    | nil => simp
    | node b l₂ r₂ =>
      simp [flipIso_node_iff, ihl, ihr]

@[simp, grind =]
theorem numNodes_invertColors (t : BinaryTree Bool) : (invertColors t).numNodes = t.numNodes := by
  induction t with
  | nil => rfl
  | node _ l r ihl ihr => simp [ihl, ihr]

@[simp, grind =]
theorem numNonIsoSiblings_invertColors (t : BinaryTree Bool) :
    numNonIsoSiblings (invertColors t) = numNonIsoSiblings t := by
  induction t with
  | nil => rfl
  | node _ l r ihl ihr => simp [ihl, ihr]

@[simp, grind =]
theorem countLabel_false_invertColors (t : BinaryTree Bool) :
    countLabel false (invertColors t) = countLabel true t := by
  induction t with
  | nil => rfl
  | node b l r ihl ihr =>
    cases b <;> simp [ihl, ihr]

@[simp, grind =]
theorem countLabel_true_invertColors (t : BinaryTree Bool) :
    countLabel true (invertColors t) = t.numNodes - countLabel true t := by
  have hsum := countLabel_true_add_false (invertColors t)
  rw [countLabel_false_invertColors, numNodes_invertColors] at hsum
  omega

/-- Color inversion maps `n`-node trees with `c` `true` nodes bijectively to `n`-node trees with
`n - c` `true` nodes whenever `c ≤ n`. -/
def invertColorsEquivAndBlack {n c : ℕ} (hc : c ≤ n) :
    treesOfNumNodesAndBlack n c ≃ treesOfNumNodesAndBlack n (n - c) where
  toFun t :=
    ⟨invertColors t.1, mem_treesOfNumNodesAndBlack_iff.mpr
      ⟨by rw [numNodes_invertColors, (mem_treesOfNumNodesAndBlack_iff.mp t.2).1],
       by rw [countLabel_true_invertColors, (mem_treesOfNumNodesAndBlack_iff.mp t.2).1,
         (mem_treesOfNumNodesAndBlack_iff.mp t.2).2]⟩⟩
  invFun t :=
    ⟨invertColors t.1, mem_treesOfNumNodesAndBlack_iff.mpr
      ⟨by rw [numNodes_invertColors, (mem_treesOfNumNodesAndBlack_iff.mp t.2).1],
       by rw [countLabel_true_invertColors, (mem_treesOfNumNodesAndBlack_iff.mp t.2).1,
         (mem_treesOfNumNodesAndBlack_iff.mp t.2).2, Nat.sub_sub_self hc]⟩⟩
  left_inv t := Subtype.ext (invertColors_invertColors t.1)
  right_inv t := Subtype.ext (invertColors_invertColors t.1)

@[simp]
theorem invertColorsEquivAndBlack_apply {n c : ℕ} (hc : c ≤ n) (t : treesOfNumNodesAndBlack n c) :
    (invertColorsEquivAndBlack hc t).1 = invertColors t.1 :=
  rfl

@[simp]
theorem invertColorsEquivAndBlack_symm_apply {n c : ℕ} (hc : c ≤ n)
    (t : treesOfNumNodesAndBlack n (n - c)) :
    ((invertColorsEquivAndBlack hc).symm t).1 = invertColors t.1 :=
  rfl

end TwoColoredTrees

/-! ### Quotient-Level API on `Quotient (flipSetoid α)` -/

section QuotientAPI

section GeneralQuotient

variable {α : Type*}

/-- Computable decidability of the `flipSetoid` relation when labels have decidable equality. -/
instance instDecidableRelFlipSetoid [DecidableEq α] : DecidableRel (flipSetoid α).r :=
  instDecidableRelFlipIso

/-- Computable `DecidableEq` on `Quotient (flipSetoid α)` when labels have decidable equality. -/
instance instDecidableEqQuotientFlipSetoid [DecidableEq α] :
    DecidableEq (Quotient (flipSetoid α)) :=
  Quotient.decidableEq (d := instDecidableRelFlipSetoid)

/-- Equality in `Quotient (flipSetoid α)` characterizes flip-isomorphism. -/
@[simp, grind =]
theorem quotient_mk_eq_iff {s t : BinaryTree α} :
    (⟦s⟧ : Quotient (flipSetoid α)) = ⟦t⟧ ↔ FlipIso s t :=
  Quotient.eq

/-- Number of internal nodes descended to flip-isomorphism equivalence classes. -/
def qNumNodes : Quotient (flipSetoid α) → ℕ :=
  Quotient.lift BinaryTree.numNodes (fun _ _ h ↦ h.numNodes_eq)

@[simp, grind =]
theorem qNumNodes_mk (t : BinaryTree α) :
    qNumNodes (⟦t⟧ : Quotient (flipSetoid α)) = t.numNodes :=
  rfl

@[simp, grind =]
theorem qNumNodes_nil : qNumNodes (⟦.nil⟧ : Quotient (flipSetoid α)) = 0 :=
  rfl

@[simp, grind =]
theorem qNumNodes_eq_zero_iff {q : Quotient (flipSetoid α)} :
    qNumNodes q = 0 ↔ q = (⟦.nil⟧ : Quotient (flipSetoid α)) := by
  induction q using Quotient.ind with
  | _ t =>
    cases t <;> simp

/-- Root-grafting constructor on `Quotient (flipSetoid α)`, descending from
`(l, r) ↦ ⟦.node a l r⟧` via `Sym2`. -/
def nodeClass (a : α) : Sym2 (Quotient (flipSetoid α)) → Quotient (flipSetoid α) :=
  Sym2.lift
    ⟨Quotient.lift₂ (fun l r : BinaryTree α ↦ (⟦.node a l r⟧ : Quotient (flipSetoid α)))
      (fun _ _ _ _ hl hr ↦ Quotient.sound (.node_direct hl hr)),
     fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun l r ↦
       Quotient.sound (.node_swap (flipIso_refl l) (flipIso_refl r))⟩

@[simp, grind =]
theorem nodeClass_mk (a : α) (l r : BinaryTree α) :
    nodeClass a s(⟦l⟧, ⟦r⟧) = (⟦.node a l r⟧ : Quotient (flipSetoid α)) :=
  rfl

/-- Every `nodeClass a s` is distinct from the empty-tree class `⟦.nil⟧`. -/
@[simp]
theorem nodeClass_ne_nil (a : α) (s : Sym2 (Quotient (flipSetoid α))) :
    nodeClass a s ≠ (⟦.nil⟧ : Quotient (flipSetoid α)) := by
  induction s using Sym2.ind with
  | _ q₁ q₂ =>
    induction q₁, q₂ using Quotient.inductionOn₂ with
    | _ l r => simp

/-- Injectivity of `nodeClass` in both the root label and the unordered child pair. -/
theorem nodeClass_injective {a₁ a₂ : α} {s₁ s₂ : Sym2 (Quotient (flipSetoid α))}
    (h : nodeClass a₁ s₁ = nodeClass a₂ s₂) : a₁ = a₂ ∧ s₁ = s₂ := by
  induction s₁ using Sym2.ind with
  | _ q₁ q₂ =>
    induction s₂ using Sym2.ind with
    | _ p₁ p₂ =>
      induction q₁, q₂ using Quotient.inductionOn₂ with
      | _ l₁ r₁ =>
        induction p₁, p₂ using Quotient.inductionOn₂ with
        | _ l₂ r₂ =>
          rw [nodeClass_mk, nodeClass_mk, quotient_mk_eq_iff, flipIso_node_iff] at h
          rcases h with ⟨rfl, ⟨hl, hr⟩ | ⟨hl, hr⟩⟩
          · refine ⟨rfl, ?_⟩
            rw [quotient_mk_eq_iff.mpr hl, quotient_mk_eq_iff.mpr hr]
          · refine ⟨rfl, ?_⟩
            rw [quotient_mk_eq_iff.mpr hl, quotient_mk_eq_iff.mpr hr, Sym2.eq_swap]

/-- Every non-empty flip-isomorphism class arises as `nodeClass a s`. -/
theorem exists_nodeClass_of_ne_nil {q : Quotient (flipSetoid α)}
    (hq : q ≠ (⟦.nil⟧ : Quotient (flipSetoid α))) :
    ∃ a s, nodeClass a s = q := by
  induction q using Quotient.ind with
  | _ t =>
    cases t with
    | nil => exact False.elim (hq rfl)
    | node a l r => exact ⟨a, s(⟦l⟧, ⟦r⟧), rfl⟩

/-- Surjectivity of `nodeClass` onto `{q : Quotient (flipSetoid α) // q ≠ ⟦.nil⟧}`. -/
theorem nodeClass_surjective (α : Type*) :
    Function.Surjective (fun p : α × Sym2 (Quotient (flipSetoid α)) ↦
      (⟨nodeClass p.1 p.2, nodeClass_ne_nil p.1 p.2⟩ :
        {q : Quotient (flipSetoid α) // q ≠ ⟦.nil⟧})) := by
  rintro ⟨q, hq⟩
  obtain ⟨a, s, rfl⟩ := exists_nodeClass_of_ne_nil hq
  exact ⟨(a, s), rfl⟩

/-- Root-decomposition map on `Quotient (flipSetoid α)` returning `none` on `⟦.nil⟧` and
`some (a, s(⟦l⟧, ⟦r⟧))` on `⟦.node a l r⟧`. -/
def unnodeClass :
    Quotient (flipSetoid α) → Option (α × Sym2 (Quotient (flipSetoid α))) :=
  Quotient.lift
    (fun t ↦ match t with
      | .nil => none
      | .node a l r => some (a, s(⟦l⟧, ⟦r⟧)))
    (by
      intro s t h
      cases h with
      | nil => rfl
      | node_direct hl hr =>
        simp [quotient_mk_eq_iff.mpr hl, quotient_mk_eq_iff.mpr hr]
      | node_swap hl hr =>
        simp [quotient_mk_eq_iff.mpr hl, quotient_mk_eq_iff.mpr hr, Sym2.eq_swap])

@[simp, grind =]
theorem unnodeClass_nil : unnodeClass (⟦.nil⟧ : Quotient (flipSetoid α)) = none :=
  rfl

@[simp, grind =]
theorem unnodeClass_nodeClass (a : α) (s : Sym2 (Quotient (flipSetoid α))) :
    unnodeClass (nodeClass a s) = some (a, s) := by
  induction s using Sym2.ind with
  | _ q₁ q₂ =>
    induction q₁, q₂ using Quotient.inductionOn₂ with
    | _ l r => rfl

/-- Equivalence between `α × Sym2 (Quotient (flipSetoid α))` and non-empty flip-isomorphism
classes. -/
def nodeClassEquiv (α : Type*) :
    α × Sym2 (Quotient (flipSetoid α)) ≃ {q : Quotient (flipSetoid α) // q ≠ ⟦.nil⟧} where
  toFun p := ⟨nodeClass p.1 p.2, nodeClass_ne_nil p.1 p.2⟩
  invFun q := (unnodeClass q.1).get (by
    rcases q with ⟨q, hq⟩
    obtain ⟨a, s, rfl⟩ := exists_nodeClass_of_ne_nil hq
    simp)
  left_inv p := by simp [unnodeClass_nodeClass]
  right_inv q := by
    rcases q with ⟨q, hq⟩
    obtain ⟨a, s, rfl⟩ := exists_nodeClass_of_ne_nil hq
    ext
    simp

@[simp]
theorem nodeClassEquiv_apply (p : α × Sym2 (Quotient (flipSetoid α))) :
    (nodeClassEquiv α p).1 = nodeClass p.1 p.2 :=
  rfl

/-- Evaluation of `qNumNodes` on `nodeClass a s(q₁, q₂)`. -/
@[simp, grind =]
theorem qNumNodes_nodeClass (a : α) (q₁ q₂ : Quotient (flipSetoid α)) :
    qNumNodes (nodeClass a s(q₁, q₂)) = qNumNodes q₁ + qNumNodes q₂ + 1 := by
  induction q₁, q₂ using Quotient.inductionOn₂ with
  | _ l r => simp

end GeneralQuotient

section DecidableQuotient

variable {α : Type*} [DecidableEq α]

/-- Number of internal nodes labeled `a` descended to flip-isomorphism equivalence classes. -/
def qCountLabel (a : α) : Quotient (flipSetoid α) → ℕ :=
  Quotient.lift (countLabel a) (fun _ _ h ↦ h.countLabel_eq a)

@[simp, grind =]
theorem qCountLabel_mk (a : α) (t : BinaryTree α) :
    qCountLabel a (⟦t⟧ : Quotient (flipSetoid α)) = countLabel a t :=
  rfl

@[simp, grind =]
theorem qCountLabel_nil (a : α) : qCountLabel a (⟦.nil⟧ : Quotient (flipSetoid α)) = 0 :=
  rfl

/-- Evaluation of `qCountLabel` on `nodeClass b s(q₁, q₂)`. -/
@[simp, grind =]
theorem qCountLabel_nodeClass (a b : α) (q₁ q₂ : Quotient (flipSetoid α)) :
    qCountLabel a (nodeClass b s(q₁, q₂)) =
      qCountLabel a q₁ + qCountLabel a q₂ + if b = a then 1 else 0 := by
  induction q₁, q₂ using Quotient.inductionOn₂ with
  | _ l r => simp

/-- The count of nodes labeled `a` in a flip-isomorphism class never exceeds `qNumNodes`. -/
theorem qCountLabel_le_qNumNodes (a : α) (q : Quotient (flipSetoid α)) :
    qCountLabel a q ≤ qNumNodes q := by
  induction q using Quotient.ind with
  | _ t => exact countLabel_le_numNodes a t

/-- In a `Bool`-labeled flip-isomorphism class, the `true` and `false` counts sum to `qNumNodes`. -/
theorem qCountLabel_true_add_false (q : Quotient (flipSetoid Bool)) :
    qCountLabel true q + qCountLabel false q = qNumNodes q := by
  induction q using Quotient.ind with
  | _ t => exact countLabel_true_add_false t

/-- Number of non-isomorphic sibling pairs descended to flip-isomorphism equivalence classes. -/
def qNumNonIsoSiblings : Quotient (flipSetoid α) → ℕ :=
  Quotient.lift numNonIsoSiblings (fun _ _ h ↦ h.numNonIsoSiblings_eq)

@[simp, grind =]
theorem qNumNonIsoSiblings_mk (t : BinaryTree α) :
    qNumNonIsoSiblings (⟦t⟧ : Quotient (flipSetoid α)) = numNonIsoSiblings t :=
  rfl

@[simp, grind =]
theorem qNumNonIsoSiblings_nil :
    qNumNonIsoSiblings (⟦.nil⟧ : Quotient (flipSetoid α)) = 0 :=
  rfl

/-- Evaluation of `qNumNonIsoSiblings` on `nodeClass a s(q₁, q₂)`. -/
@[simp, grind =]
theorem qNumNonIsoSiblings_nodeClass (a : α) (q₁ q₂ : Quotient (flipSetoid α)) :
    qNumNonIsoSiblings (nodeClass a s(q₁, q₂)) =
      qNumNonIsoSiblings q₁ + qNumNonIsoSiblings q₂ + if q₁ = q₂ then 0 else 1 := by
  induction q₁, q₂ using Quotient.inductionOn₂ with
  | _ l r =>
    simp only [nodeClass_mk, qNumNonIsoSiblings_mk, numNonIsoSiblings_node, quotient_mk_eq_iff]

/-- The number of non-isomorphic sibling pairs in a class never exceeds `qNumNodes`. -/
theorem qNumNonIsoSiblings_le_qNumNodes (q : Quotient (flipSetoid α)) :
    qNumNonIsoSiblings q ≤ qNumNodes q := by
  induction q using Quotient.ind with
  | _ t => exact numNonIsoSiblings_le_numNodes t

/-- Any non-empty flip-isomorphism class has strictly fewer non-isomorphic sibling pairs than
internal nodes. -/
theorem qNumNonIsoSiblings_lt_qNumNodes {q : Quotient (flipSetoid α)} (hq : 0 < qNumNodes q) :
    qNumNonIsoSiblings q < qNumNodes q := by
  induction q using Quotient.ind with
  | _ t => exact numNonIsoSiblings_lt_numNodes hq

end DecidableQuotient

end QuotientAPI

end Papers.arxiv_2503_02663
