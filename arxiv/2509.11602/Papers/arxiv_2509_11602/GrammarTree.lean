module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Migita, Kyotaro Uehata, Tomohiro
   I, "On the Smallest Size of Internal Collage Systems", arXiv:2509.11602,
   https://arxiv.org/abs/2509.11602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11602.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Binary Parse Trees, Grammar Trees, and Proposition 1 (`prop:ics`)

This module formalizes the binary parse tree and grammar tree of a collage system (Section 2.2 of
`arXiv:2509.11602`), proves Proposition 1 (`prop:ics`), defines the ICS-factorization extracted
from the leaves of a grammar tree, develops the subtree-span laminarity API used in Section 4,
and instantiates the concrete 9-rule internal collage system example for `T = babbbabbaab` from
Example 1 (`main.tex:380-382`, Figure `fig:grammar_tree`).

## Main definitions

* `Papers.arxiv_2509_11602.ParseLabel`: leaf labels (`nt`, `term`, `repSuffix`, `truncLeaf`).
* `Papers.arxiv_2509_11602.ParseTree`: ordered unary/binary tree with nonterminal-labeled
  internal nodes.
* `Papers.arxiv_2509_11602.CollageSystem.binaryParseTree`: top-down binary parse tree of a
  collage system.
* `Papers.arxiv_2509_11602.CollageSystem.grammarTree`: grammar tree obtained by pruning all
  descendants of non-leftmost occurrences of each nonterminal.
* `Papers.arxiv_2509_11602.CollageSystem.icsFactorization`: sequence of strings derived by the
  leaves of the grammar tree from left to right.
* `Papers.arxiv_2509_11602.exampleICS`: 9-rule internal collage system deriving `babbbabbaab`.

## Main results

* `Papers.arxiv_2509_11602.CollageSystem.isInternal_iff_mem_binaryParseTree`: a collage system
  is internal iff every nonterminal appears as an internal node label in its binary parse tree.
* `Papers.arxiv_2509_11602.CollageSystem.prop_ics_internal_nodes`: Proposition 1, part 1
  (`internalCount = m`, each nonterminal appears exactly once as an internal node).
* `Papers.arxiv_2509_11602.CollageSystem.prop_ics_leaves`: Proposition 1, part 2
  (`leafCount = m - m_tr - σ + 1`).
* `Papers.arxiv_2509_11602.exampleICS_icsFactorization`: Example 1 (`main.tex:380-382`),
  verifying the 7 factors `ba, b, bb, a, b, ba, ab`.
-/

public section

namespace Papers.arxiv_2509_11602

section ParseTrees

variable {α : Type*}

/-- Leaf labels of a binary parse tree or grammar tree of a collage system. -/
inductive ParseLabel (α : Type*) : Type _
  /-- A pruned non-leftmost nonterminal leaf labeled `X`. -/
  | nt (x : ℕ)
  /-- A terminal leaf labeled `a ∈ α`, child of an atomic rule `X → a`. -/
  | term (a : α)
  /-- A repetition-suffix leaf labeled `Y^{k}` (`k = r - 1 ≥ 2`), right child of `X → Y^r`. -/
  | repSuffix (y k : ℕ)
  /-- A truncation leaf labeled `Y[b..e)`, unique child of `X → Y[b..e)`. -/
  | truncLeaf (y b e : ℕ)
  deriving DecidableEq

/-- Ordered tree whose internal nodes carry nonterminal indices `x : ℕ` (with 1 or 2 children)
and whose leaves carry `ParseLabel α`. -/
inductive ParseTree (α : Type*) : Type _
  /-- A leaf node. -/
  | leaf (lbl : ParseLabel α)
  /-- A unary internal node (atomic or truncation rule). -/
  | unary (x : ℕ) (child : ParseTree α)
  /-- A binary internal node (concatenation or repetition rule). -/
  | binary (x : ℕ) (left right : ParseTree α)
  deriving DecidableEq

namespace ParseTree

/-- Number of internal nodes in `t`. -/
@[expose] def internalCount : ParseTree α → ℕ
  | .leaf _ => 0
  | .unary _ c => 1 + c.internalCount
  | .binary _ l r => 1 + l.internalCount + r.internalCount

/-- Number of leaves in `t`. -/
@[expose] def leafCount : ParseTree α → ℕ
  | .leaf _ => 1
  | .unary _ c => c.leafCount
  | .binary _ l r => l.leafCount + r.leafCount

@[simp] theorem leafCount_leaf (lbl : ParseLabel α) : (ParseTree.leaf lbl).leafCount = 1 := rfl
@[simp] theorem leafCount_unary (x : ℕ) (c : ParseTree α) :
    (ParseTree.unary x c).leafCount = c.leafCount := rfl
@[simp] theorem leafCount_binary (x : ℕ) (l r : ParseTree α) :
    (ParseTree.binary x l r).leafCount = l.leafCount + r.leafCount := rfl

/-- Number of unary internal nodes (1 child) in `t`. -/
@[expose] def unaryCount : ParseTree α → ℕ
  | .leaf _ => 0
  | .unary _ c => 1 + c.unaryCount
  | .binary _ l r => l.unaryCount + r.unaryCount

/-- Preorder list of internal node nonterminal labels in `t`. -/
@[expose] def internalLabels : ParseTree α → List ℕ
  | .leaf _ => []
  | .unary x c => x :: c.internalLabels
  | .binary x l r => x :: (l.internalLabels ++ r.internalLabels)

@[simp] theorem internalLabels_leaf (lbl : ParseLabel α) :
    (ParseTree.leaf lbl).internalLabels = [] := rfl
@[simp] theorem internalLabels_unary (x : ℕ) (c : ParseTree α) :
    (ParseTree.unary x c).internalLabels = x :: c.internalLabels := rfl
@[simp] theorem internalLabels_binary (x : ℕ) (l r : ParseTree α) :
    (ParseTree.binary x l r).internalLabels = x :: (l.internalLabels ++ r.internalLabels) := rfl

/-- Left-to-right list of leaf labels in `t`. -/
@[expose] def leaves : ParseTree α → List (ParseLabel α)
  | .leaf lbl => [lbl]
  | .unary _ c => c.leaves
  | .binary _ l r => l.leaves ++ r.leaves

theorem leafCount_pos (t : ParseTree α) : 0 < t.leafCount := by
  induction t with
  | leaf _ => simp
  | unary _ c ih => simpa using ih
  | binary _ l r ihl ihr => simp only [leafCount]; omega

theorem length_internalLabels (t : ParseTree α) : t.internalLabels.length = t.internalCount := by
  induction t with
  | leaf _ => rfl
  | unary _ c ih => simp [internalCount, ih, Nat.add_comm]
  | binary _ l r ihl ihr =>
    simp [internalCount, ihl, ihr]
    omega

theorem length_leaves (t : ParseTree α) : t.leaves.length = t.leafCount := by
  induction t with
  | leaf _ => rfl
  | unary _ c ih => simpa [leaves] using ih
  | binary _ l r ihl ihr => simp [leaves, ihl, ihr]

/-- Fundamental tree identity relating leaves, unary internal nodes, and total internal nodes:
`leafCount + unaryCount = internalCount + 1`. -/
theorem leafCount_add_unaryCount (t : ParseTree α) :
    t.leafCount + t.unaryCount = t.internalCount + 1 := by
  induction t with
  | leaf _ => simp [unaryCount, internalCount]
  | unary _ c ih => simp only [leafCount, unaryCount, internalCount]; omega
  | binary _ l r ihl ihr => simp only [leafCount, unaryCount, internalCount]; omega

/-- A predicate on `ParseTree α` stating that every unary internal node satisfies `P x` and every
binary internal node satisfies `¬ P x`. -/
def UnaryMatches (P : ℕ → Prop) : ParseTree α → Prop
  | .leaf _ => True
  | .unary x c => P x ∧ c.UnaryMatches P
  | .binary x l r => ¬ P x ∧ l.UnaryMatches P ∧ r.UnaryMatches P

theorem unaryCount_eq_countP {P : ℕ → Bool} {t : ParseTree α}
    (h : t.UnaryMatches (fun x => P x = true)) :
    t.unaryCount = t.internalLabels.countP P := by
  induction t with
  | leaf _ => rfl
  | unary x c ih =>
    rcases h with ⟨hx, hc⟩
    simp only [unaryCount, internalLabels, List.countP_cons, hx, ↓reduceIte, ih hc]
    omega
  | binary x l r ihl ihr =>
    rcases h with ⟨hx, hl, hr⟩
    have hxf : P x = false := Bool.eq_false_iff.mpr hx
    simp only [unaryCount, internalLabels, List.countP_cons, hxf, Bool.false_eq_true,
      ↓reduceIte, List.countP_append, ihl hl, ihr hr, Nat.add_zero]

/-- The string derived by a leaf label in collage system `G`. -/
def leafExpand (G : CollageSystem α) : ParseLabel α → List α
  | .nt x => if hx : x < G.size then G.expand ⟨x, hx⟩ else []
  | .term a => [a]
  | .repSuffix y k =>
      if hy : y < G.size then repeatStr (G.expand ⟨y, hy⟩) k else []
  | .truncLeaf y b e =>
      if hy : y < G.size then slice (G.expand ⟨y, hy⟩) b e else []

theorem leafExpand_nt {G : CollageSystem α} {x : ℕ} (hx : x < G.size) :
    leafExpand G (.nt x) = G.expand ⟨x, hx⟩ := by
  simp [leafExpand, hx]

theorem leafExpand_term (G : CollageSystem α) (a : α) :
    leafExpand G (.term a) = [a] := by rfl

theorem leafExpand_repSuffix {G : CollageSystem α} {y k : ℕ} (hy : y < G.size) :
    leafExpand G (.repSuffix y k) = repeatStr (G.expand ⟨y, hy⟩) k := by
  simp [leafExpand, hy]

theorem leafExpand_truncLeaf {G : CollageSystem α} {y b e : ℕ} (hy : y < G.size) :
    leafExpand G (.truncLeaf y b e) = slice (G.expand ⟨y, hy⟩) b e := by
  simp [leafExpand, hy]

/-- Left-to-right list of strings derived by the leaves of `t` in `G`. -/
def leafStrings (G : CollageSystem α) (t : ParseTree α) : List (List α) :=
  t.leaves.map (leafExpand G)

@[simp]
theorem length_leafStrings (G : CollageSystem α) (t : ParseTree α) :
    (t.leafStrings G).length = t.leafCount := by
  simp [leafStrings, length_leaves]

theorem leafStrings_leaf (G : CollageSystem α) (lbl : ParseLabel α) :
    (ParseTree.leaf lbl).leafStrings G = [leafExpand G lbl] := by
  simp [leafStrings, leaves]

theorem leafStrings_unary (G : CollageSystem α) (x : ℕ) (c : ParseTree α) :
    (ParseTree.unary x c).leafStrings G = c.leafStrings G := by
  simp [leafStrings, leaves]

theorem leafStrings_binary (G : CollageSystem α) (x : ℕ) (l r : ParseTree α) :
    (ParseTree.binary x l r).leafStrings G = l.leafStrings G ++ r.leafStrings G := by
  simp [leafStrings, leaves]

/-- Left-to-right pruning of non-leftmost internal occurrences of each nonterminal, tracking the
set `seen` of nonterminals already expanded as internal nodes to the left. -/
def pruneAux : ParseTree α → Finset ℕ → ParseTree α × Finset ℕ
  | .leaf lbl, seen => (.leaf lbl, seen)
  | .unary x c, seen =>
      if x ∈ seen then
        (.leaf (.nt x), seen)
      else
        let p := pruneAux c (insert x seen)
        (.unary x p.1, p.2)
  | .binary x l r, seen =>
      if x ∈ seen then
        (.leaf (.nt x), seen)
      else
        let p₁ := pruneAux l (insert x seen)
        let p₂ := pruneAux r p₁.2
        (.binary x p₁.1 p₂.1, p₂.2)

theorem pruneAux_leaf (lbl : ParseLabel α) (seen : Finset ℕ) :
    pruneAux (.leaf lbl) seen = (.leaf lbl, seen) := by rfl

theorem pruneAux_unary (x : ℕ) (c : ParseTree α) (seen : Finset ℕ) :
    pruneAux (.unary x c) seen =
      if x ∈ seen then (.leaf (.nt x), seen)
      else let p := pruneAux c (insert x seen); (.unary x p.1, p.2) := by rfl

theorem pruneAux_binary (x : ℕ) (l r : ParseTree α) (seen : Finset ℕ) :
    pruneAux (.binary x l r) seen =
      if x ∈ seen then (.leaf (.nt x), seen)
      else let p₁ := pruneAux l (insert x seen); let p₂ := pruneAux r p₁.2
           (.binary x p₁.1 p₂.1, p₂.2) := by rfl

theorem pruneAux_insert_of_not_mem (t : ParseTree α) (s : Finset ℕ) (n : ℕ)
    (hne : ∀ w ∈ t.internalLabels, w ≠ n) :
    (pruneAux t (insert n s)).1 = (pruneAux t s).1 ∧
    (pruneAux t (insert n s)).2 = insert n (pruneAux t s).2 := by
  induction t generalizing s with
  | leaf lbl => simp [pruneAux]
  | unary u c ihc =>
    have hun : u ≠ n := hne u (by simp)
    have hmem : u ∈ insert n s ↔ u ∈ s := by simp [hun]
    by_cases hus : u ∈ s
    · simp [pruneAux, hus, hmem.mpr hus]
    · have hus' : u ∉ insert n s := fun h => hus (hmem.mp h)
      have hc_ne : ∀ w ∈ c.internalLabels, w ≠ n := fun w hw =>
        hne w (by simp [hw])
      have hswap : insert u (insert n s) = insert n (insert u s) := Finset.insert_comm _ _ _
      obtain ⟨h1, h2⟩ := ihc (insert u s) hc_ne
      simp only [pruneAux, hus, hus', ↓reduceIte, hswap, h1, h2, and_self]
  | binary u l r' ihl ihr =>
    have hun : u ≠ n := hne u (by simp)
    have hmem : u ∈ insert n s ↔ u ∈ s := by simp [hun]
    by_cases hus : u ∈ s
    · simp [pruneAux, hus, hmem.mpr hus]
    · have hus' : u ∉ insert n s := fun h => hus (hmem.mp h)
      have hl_ne : ∀ w ∈ l.internalLabels, w ≠ n := fun w hw =>
        hne w (by simp [hw])
      have hr_ne : ∀ w ∈ r'.internalLabels, w ≠ n := fun w hw =>
        hne w (by simp [hw])
      have hswap : insert u (insert n s) = insert n (insert u s) := Finset.insert_comm _ _ _
      obtain ⟨hl1, hl2⟩ := ihl (insert u s) hl_ne
      obtain ⟨hr1, hr2⟩ := ihr (pruneAux l (insert u s)).2 hr_ne
      simp only [pruneAux, hus, hus', ↓reduceIte, hswap, hl1, hl2, hr1, hr2, and_self]

/-- Tree-subtree intervals: all pairs `(a, b)` that occur as the leaf-index half-open span
`[a, b)` of some subtree of `t` placed at starting leaf index `off`. -/
def subtreeSpans (off : ℕ) : ParseTree α → List (ℕ × ℕ)
  | .leaf _ => [(off, off + 1)]
  | .unary _ c => (off, off + c.leafCount) :: c.subtreeSpans off
  | .binary _ l r =>
      (off, off + l.leafCount + r.leafCount) ::
        (l.subtreeSpans off ++ r.subtreeSpans (off + l.leafCount))

/-- Internal-node spans: pairs `(x, a, b)` for every internal node labeled `x` with leaf-index
half-open span `[a, b)`. -/
def internalSpans (off : ℕ) : ParseTree α → List (ℕ × ℕ × ℕ)
  | .leaf _ => []
  | .unary x c => (x, off, off + c.leafCount) :: c.internalSpans off
  | .binary x l r =>
      (x, off, off + l.leafCount + r.leafCount) ::
        (l.internalSpans off ++ r.internalSpans (off + l.leafCount))

@[simp]
theorem subtreeSpans_leaf (off : ℕ) (lbl : ParseLabel α) :
    (ParseTree.leaf lbl).subtreeSpans off = [(off, off + 1)] := by rfl

@[simp]
theorem subtreeSpans_unary (off x : ℕ) (c : ParseTree α) :
    (ParseTree.unary x c).subtreeSpans off = (off, off + c.leafCount) :: c.subtreeSpans off := by
  rfl

@[simp]
theorem subtreeSpans_binary (off x : ℕ) (l r : ParseTree α) :
    (ParseTree.binary x l r).subtreeSpans off =
      (off, off + l.leafCount + r.leafCount) ::
        (l.subtreeSpans off ++ r.subtreeSpans (off + l.leafCount)) := by rfl

theorem self_mem_subtreeSpans (off : ℕ) (t : ParseTree α) :
    (off, off + t.leafCount) ∈ t.subtreeSpans off := by
  cases t <;> simp [Nat.add_assoc]

@[simp]
theorem internalSpans_leaf (off : ℕ) (lbl : ParseLabel α) :
    (ParseTree.leaf lbl).internalSpans off = [] := by rfl

@[simp]
theorem internalSpans_unary (off x : ℕ) (c : ParseTree α) :
    (ParseTree.unary x c).internalSpans off =
      (x, off, off + c.leafCount) :: c.internalSpans off := by rfl

@[simp]
theorem internalSpans_binary (off x : ℕ) (l r : ParseTree α) :
    (ParseTree.binary x l r).internalSpans off =
      (x, off, off + l.leafCount + r.leafCount) ::
        (l.internalSpans off ++ r.internalSpans (off + l.leafCount)) := by rfl

theorem subtreeSpans_bounds {t : ParseTree α} {off a b : ℕ} (h : (a, b) ∈ t.subtreeSpans off) :
    off ≤ a ∧ a < b ∧ b ≤ off + t.leafCount := by
  induction t generalizing off with
  | leaf _ =>
    simp only [subtreeSpans, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [leafCount]; omega
  | unary _ c ih =>
    simp only [subtreeSpans, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hc
    · have hpos := c.leafCount_pos
      simp only [leafCount]; omega
    · simpa only [leafCount] using ih hc
  | binary _ l r ihl ihr =>
    simp only [subtreeSpans, List.mem_cons, List.mem_append, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hl | hr
    · have hpl := l.leafCount_pos
      have hpr := r.leafCount_pos
      simp only [leafCount]; omega
    · have := ihl hl
      simp only [leafCount]; omega
    · have := ihr hr
      simp only [leafCount]; omega

/-- Two half-open intervals `[a₁, b₁)` and `[a₂, b₂)` are non-crossing (laminar). -/
def NonCrossing (a₁ b₁ a₂ b₂ : ℕ) : Prop :=
  ¬ (a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂) ∧ ¬ (a₂ < a₁ ∧ a₁ < b₂ ∧ b₂ < b₁)

theorem nonCrossing_iff (a₁ b₁ a₂ b₂ : ℕ) :
    NonCrossing a₁ b₁ a₂ b₂ ↔
      ¬ (a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂) ∧ ¬ (a₂ < a₁ ∧ a₁ < b₂ ∧ b₂ < b₁) := by rfl

/-- Any two subtree spans of a `ParseTree` are non-crossing (laminar). -/
theorem subtreeSpans_nonCrossing {t : ParseTree α} {off a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : (a₁, b₁) ∈ t.subtreeSpans off) (h₂ : (a₂, b₂) ∈ t.subtreeSpans off) :
    NonCrossing a₁ b₁ a₂ b₂ := by
  induction t generalizing off with
  | leaf _ =>
    simp only [subtreeSpans, List.mem_singleton, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl⟩
    unfold NonCrossing; omega
  | unary _ c ih =>
    simp only [subtreeSpans, List.mem_cons, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | hc₁ <;> rcases h₂ with ⟨rfl, rfl⟩ | hc₂
    · unfold NonCrossing; omega
    · have := subtreeSpans_bounds hc₂; unfold NonCrossing; omega
    · have := subtreeSpans_bounds hc₁; unfold NonCrossing; omega
    · exact ih hc₁ hc₂
  | binary _ l r ihl ihr =>
    simp only [subtreeSpans, List.mem_cons, List.mem_append, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | hl₁ | hr₁
    · rcases h₂ with ⟨rfl, rfl⟩ | hl₂ | hr₂
      · unfold NonCrossing; omega
      · have := subtreeSpans_bounds hl₂; unfold NonCrossing; omega
      · have := subtreeSpans_bounds hr₂; unfold NonCrossing; omega
    · rcases h₂ with ⟨rfl, rfl⟩ | hl₂ | hr₂
      · have := subtreeSpans_bounds hl₁; unfold NonCrossing; omega
      · exact ihl hl₁ hl₂
      · have := subtreeSpans_bounds hl₁; have := subtreeSpans_bounds hr₂
        unfold NonCrossing; omega
    · rcases h₂ with ⟨rfl, rfl⟩ | hl₂ | hr₂
      · have := subtreeSpans_bounds hr₁; unfold NonCrossing; omega
      · have := subtreeSpans_bounds hr₁; have := subtreeSpans_bounds hl₂
        unfold NonCrossing; omega
      · exact ihr hr₁ hr₂

theorem mem_subtreeSpans_of_mem_internalSpans {t : ParseTree α} {off x a b : ℕ}
    (h : (x, a, b) ∈ t.internalSpans off) : (a, b) ∈ t.subtreeSpans off := by
  induction t generalizing off with
  | leaf _ => simp [internalSpans] at h
  | unary y c ih =>
    simp only [internalSpans, List.mem_cons, Prod.mk.injEq] at h
    simp only [subtreeSpans, List.mem_cons]
    rcases h with ⟨_, rfl, rfl⟩ | hc
    · exact Or.inl rfl
    · exact Or.inr (ih hc)
  | binary y l r ihl ihr =>
    simp only [internalSpans, List.mem_cons, List.mem_append, Prod.mk.injEq] at h
    simp only [subtreeSpans, List.mem_cons, List.mem_append]
    rcases h with ⟨_, rfl, rfl⟩ | hl | hr
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (ihl hl))
    · exact Or.inr (Or.inr (ihr hr))

theorem mem_internalLabels_iff_exists_internalSpans {t : ParseTree α} {off x : ℕ} :
    x ∈ t.internalLabels ↔ ∃ a b, (x, a, b) ∈ t.internalSpans off := by
  induction t generalizing off with
  | leaf _ => simp [internalSpans]
  | unary y c ih =>
    simp only [internalLabels, internalSpans, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (rfl | hc)
      · exact ⟨off, off + c.leafCount, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · obtain ⟨a, b, hab⟩ := (ih (off := off)).mp hc
        exact ⟨a, b, Or.inr hab⟩
    · rintro ⟨a, b, ⟨rfl, _, _⟩ | hc⟩
      · exact Or.inl rfl
      · exact Or.inr ((ih (off := off)).mpr ⟨a, b, hc⟩)
  | binary y l r ihl ihr =>
    simp only [internalLabels, internalSpans, List.mem_cons, List.mem_append, Prod.mk.injEq]
    constructor
    · rintro (rfl | hl | hr)
      · exact ⟨off, off + l.leafCount + r.leafCount, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · obtain ⟨a, b, hab⟩ := (ihl (off := off)).mp hl
        exact ⟨a, b, Or.inr (Or.inl hab)⟩
      · obtain ⟨a, b, hab⟩ := (ihr (off := off + l.leafCount)).mp hr
        exact ⟨a, b, Or.inr (Or.inr hab)⟩
    · rintro ⟨a, b, ⟨rfl, _, _⟩ | hl | hr⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ((ihl (off := off)).mpr ⟨a, b, hl⟩))
      · exact Or.inr (Or.inr ((ihr (off := off + l.leafCount)).mpr ⟨a, b, hr⟩))

end ParseTree

namespace CollageSystem

variable {α : Type*}

/-- Binary parse tree rooted at nonterminal `x`, defined by strong recursion on `x`. -/
def bptFrom (G : CollageSystem α) : ℕ → ParseTree α
  | x =>
    if hx : x < G.size then
      match G.rule ⟨x, hx⟩ with
      | .atomic a => .unary x (.leaf (.term a))
      | .concat y z =>
          .binary x (if y < x then G.bptFrom y else .leaf (.nt y))
                    (if z < x then G.bptFrom z else .leaf (.nt z))
      | .rep y r =>
          .binary x (if y < x then G.bptFrom y else .leaf (.nt y))
                    (.leaf (.repSuffix y (r - 1)))
      | .trunc y b e => .unary x (.leaf (.truncLeaf y b e))
    else .leaf (.nt x)

/-- The binary parse tree of a collage system `G` (rooted at `G.start`). -/
def binaryParseTree (G : CollageSystem α) : ParseTree α :=
  G.bptFrom G.start.1

theorem bptFrom_atomic (G : CollageSystem α) {x : Fin G.size} {a : α}
    (hr : G.rule x = .atomic a) :
    G.bptFrom x.1 = .unary x.1 (.leaf (.term a)) := by
  rw [bptFrom]; simp only [x.2, ↓reduceDIte, hr]

theorem bptFrom_concat (G : CollageSystem α) {x : Fin G.size} {y z : ℕ}
    (hr : G.rule x = .concat y z) :
    G.bptFrom x.1 = .binary x.1 (G.bptFrom y) (G.bptFrom z) := by
  have hac := G.acyclic x; rw [hr] at hac
  rw [bptFrom]; simp only [x.2, ↓reduceDIte, hr, hac.1, hac.2, ↓reduceIte]

theorem bptFrom_rep (G : CollageSystem α) {x : Fin G.size} {y r : ℕ}
    (hr : G.rule x = .rep y r) :
    G.bptFrom x.1 = .binary x.1 (G.bptFrom y) (.leaf (.repSuffix y (r - 1))) := by
  have hac := G.acyclic x; rw [hr] at hac
  rw [bptFrom]; simp only [x.2, ↓reduceDIte, hr, hac.1, ↓reduceIte]

theorem bptFrom_trunc (G : CollageSystem α) {x : Fin G.size} {y b e : ℕ}
    (hr : G.rule x = .trunc y b e) :
    G.bptFrom x.1 = .unary x.1 (.leaf (.truncLeaf y b e)) := by
  rw [bptFrom]; simp only [x.2, ↓reduceDIte, hr]

theorem mem_internalLabels_bptFrom_iff (G : CollageSystem α) (x : Fin G.size) (w : ℕ) :
    w ∈ (G.bptFrom x.1).internalLabels ↔
      ∃ hw : w < G.size, Relation.ReflTransGen G.NonTruncChild x ⟨w, hw⟩ := by
  rcases x with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hac := G.acyclic ⟨n, hn⟩
    cases hr : G.rule ⟨n, hn⟩ with
    | atomic a =>
      rw [G.bptFrom_atomic hr]
      simp only [ParseTree.internalLabels, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨hn, .refl⟩
      · rintro ⟨hw, hreach⟩
        rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨u, hstep, _⟩
        · exact (congrArg Fin.val heq).symm
        · exact False.elim ((G.nonTruncChild_atomic_iff hr) hstep)
    | concat y z =>
      rw [hr] at hac
      have hy_lt : y < G.size := lt_trans hac.1 hn
      have hz_lt : z < G.size := lt_trans hac.2 hn
      rw [G.bptFrom_concat hr]
      simp only [ParseTree.internalLabels, List.mem_cons, List.mem_append,
        ih y hac.1 hy_lt, ih z hac.2 hz_lt]
      constructor
      · rintro (rfl | ⟨hw, hwy⟩ | ⟨hw, hwz⟩)
        · exact ⟨hn, .refl⟩
        · exact ⟨hw, .head ((G.nonTruncChild_concat_iff hr).mpr (Or.inl rfl)) hwy⟩
        · exact ⟨hw, .head ((G.nonTruncChild_concat_iff hr).mpr (Or.inr rfl)) hwz⟩
      · rintro ⟨hw, hreach⟩
        rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨u, hstep, hrest⟩
        · exact Or.inl (congrArg Fin.val heq).symm
        · rcases (G.nonTruncChild_concat_iff hr).mp hstep with hy_eq | hz_eq
          · right; left
            have heq : u = ⟨y, hy_lt⟩ := Fin.ext hy_eq
            exact ⟨hw, heq ▸ hrest⟩
          · right; right
            have heq : u = ⟨z, hz_lt⟩ := Fin.ext hz_eq
            exact ⟨hw, heq ▸ hrest⟩
    | rep y r =>
      rw [hr] at hac
      have hy_lt : y < G.size := lt_trans hac.1 hn
      rw [G.bptFrom_rep hr]
      simp only [ParseTree.internalLabels, List.mem_cons, List.append_nil, ih y hac.1 hy_lt]
      constructor
      · rintro (rfl | ⟨hw, hwy⟩)
        · exact ⟨hn, .refl⟩
        · exact ⟨hw, .head ((G.nonTruncChild_rep_iff hr).mpr rfl) hwy⟩
      · rintro ⟨hw, hreach⟩
        rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨u, hstep, hrest⟩
        · exact Or.inl (congrArg Fin.val heq).symm
        · have hy_eq := (G.nonTruncChild_rep_iff hr).mp hstep
          right
          have heq : u = ⟨y, hy_lt⟩ := Fin.ext hy_eq
          exact ⟨hw, heq ▸ hrest⟩
    | trunc y b e =>
      rw [G.bptFrom_trunc hr]
      simp only [ParseTree.internalLabels, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨hn, .refl⟩
      · rintro ⟨hw, hreach⟩
        rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨u, hstep, _⟩
        · exact (congrArg Fin.val heq).symm
        · exact False.elim ((G.nonTruncChild_trunc_iff hr) hstep)

/-- A collage system is internal if and only if every nonterminal appears as an internal node
label in its binary parse tree (`main.tex:203`). -/
theorem isInternal_iff_mem_binaryParseTree (G : CollageSystem α) :
    G.IsInternal ↔ ∀ x : Fin G.size, x.1 ∈ G.binaryParseTree.internalLabels := by
  rw [G.isInternal_iff]
  unfold binaryParseTree
  constructor
  · intro hint x
    exact (G.mem_internalLabels_bptFrom_iff G.start x.1).mpr ⟨x.2, hint x⟩
  · intro hmem x
    obtain ⟨_, hreach⟩ := (G.mem_internalLabels_bptFrom_iff G.start x.1).mp (hmem x)
    exact hreach

theorem bptFrom_flatten_leafStrings (G : CollageSystem α) (x : Fin G.size) :
    ((G.bptFrom x.1).leafStrings G).flatten = G.expand x := by
  rcases x with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hac := G.acyclic ⟨n, hn⟩
    cases hr : G.rule ⟨n, hn⟩ with
    | atomic a =>
      rw [G.bptFrom_atomic hr, G.expand_atomic hr]
      simp [ParseTree.leafStrings, ParseTree.leaves, ParseTree.leafExpand]
    | concat y z =>
      rw [hr] at hac
      have hy_lt : y < G.size := lt_trans hac.1 hn
      have hz_lt : z < G.size := lt_trans hac.2 hn
      rw [G.bptFrom_concat hr, G.expand_concat hr, ParseTree.leafStrings_binary,
        List.flatten_append, ih y hac.1 hy_lt, ih z hac.2 hz_lt]
    | rep y r =>
      rw [hr] at hac
      have hy_lt : y < G.size := lt_trans hac.1 hn
      rw [G.bptFrom_rep hr, G.expand_rep hr, ParseTree.leafStrings_binary,
        List.flatten_append, ih y hac.1 hy_lt, ParseTree.leafStrings_leaf,
        ParseTree.leafExpand_repSuffix hy_lt]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      have hrep : G.expand ⟨y, hy_lt⟩ ++ repeatStr (G.expand ⟨y, hy_lt⟩) (r - 1) =
          repeatStr (G.expand ⟨y, hy_lt⟩) r := by
        have hr1 : 1 + (r - 1) = r := by omega
        calc G.expand ⟨y, hy_lt⟩ ++ repeatStr (G.expand ⟨y, hy_lt⟩) (r - 1)
            = repeatStr (G.expand ⟨y, hy_lt⟩) 1 ++ repeatStr (G.expand ⟨y, hy_lt⟩) (r - 1) := by
                rw [repeatStr_one]
          _ = repeatStr (G.expand ⟨y, hy_lt⟩) (1 + (r - 1)) := (repeatStr_add _ _ _).symm
          _ = repeatStr (G.expand ⟨y, hy_lt⟩) r := by rw [hr1]
      exact hrep
    | trunc y b e =>
      rw [hr] at hac
      have hy_lt : y < G.size := lt_trans hac hn
      rw [G.bptFrom_trunc hr, G.expand_trunc hr]
      simp [ParseTree.leafStrings, ParseTree.leaves, ParseTree.leafExpand, hy_lt]

/-- A set `seen` of nonterminals is downward-closed under `NonTruncChild` in `G`. -/
def IsNonTruncClosed (G : CollageSystem α) (seen : Finset ℕ) : Prop :=
  ∀ x : Fin G.size, x.1 ∈ seen → ∀ y : Fin G.size, G.NonTruncChild x y → y.1 ∈ seen

theorem isNonTruncClosed_empty (G : CollageSystem α) : G.IsNonTruncClosed ∅ :=
  fun _ h => by simp at h

theorem isNonTruncClosed_of_reflTransGen {G : CollageSystem α} {seen : Finset ℕ}
    (hcl : G.IsNonTruncClosed seen) {x y : Fin G.size}
    (hx : x.1 ∈ seen) (hxy : Relation.ReflTransGen G.NonTruncChild x y) : y.1 ∈ seen := by
  induction hxy with
  | refl => exact hx
  | tail _ hstep ih => exact hcl _ ih _ hstep

theorem bptFrom_desc_lt (G : CollageSystem α) {x : Fin G.size} {w : ℕ}
    (hw : w ∈ (G.bptFrom x.1).internalLabels) : w ≤ x.1 := by
  obtain ⟨_, hreach⟩ := (G.mem_internalLabels_bptFrom_iff x w).mp hw
  exact G.reflTransGen_nonTruncChild_le hreach

/-- Joint invariant for left-to-right pruning of `G.bptFrom x` starting from a downward-closed
set `seen` of previously expanded nonterminals. -/
theorem pruneAux_bptFrom_spec (G : CollageSystem α) (x : Fin G.size) (seen : Finset ℕ)
    (hcl : G.IsNonTruncClosed seen) :
    let p := ParseTree.pruneAux (G.bptFrom x.1) seen
    p.2 = seen ∪ (G.bptFrom x.1).internalLabels.toFinset ∧
    G.IsNonTruncClosed p.2 ∧
    p.1.internalLabels.Nodup ∧
    p.1.internalLabels.toFinset = (G.bptFrom x.1).internalLabels.toFinset \ seen ∧
    (p.1.leafStrings G).flatten = G.expand x ∧
    p.1.UnaryMatches (fun u => ∃ hu : u < G.size,
      (G.rule ⟨u, hu⟩).isAtomic = true ∨ (G.rule ⟨u, hu⟩).isTrunc = true) := by
  rcases x with ⟨n, hn⟩
  induction n using Nat.strong_induction_on generalizing seen with
  | _ n ih =>
    have hac := G.acyclic ⟨n, hn⟩
    have hmem_self : ∀ w ∈ (G.bptFrom n).internalLabels, n ∈ seen → w ∈ seen := by
      intro w hw hn_seen
      obtain ⟨_, hreach⟩ := (G.mem_internalLabels_bptFrom_iff ⟨n, hn⟩ w).mp hw
      exact isNonTruncClosed_of_reflTransGen hcl hn_seen hreach
    have hclosed_union : G.IsNonTruncClosed (seen ∪ (G.bptFrom n).internalLabels.toFinset) := by
      intro u hu v huv
      rw [Finset.mem_union] at hu ⊢
      rcases hu with hu_s | hu_t
      · exact Or.inl (hcl u hu_s v huv)
      · right
        rw [List.mem_toFinset] at hu_t ⊢
        obtain ⟨_, hreach⟩ := (G.mem_internalLabels_bptFrom_iff ⟨n, hn⟩ u.1).mp hu_t
        exact (G.mem_internalLabels_bptFrom_iff ⟨n, hn⟩ v.1).mpr ⟨v.2, .tail hreach huv⟩
    by_cases hseen : n ∈ seen
    · have hp : ParseTree.pruneAux (G.bptFrom n) seen = (.leaf (.nt n), seen) := by
        cases hr : G.rule ⟨n, hn⟩ with
        | atomic a => rw [G.bptFrom_atomic hr]; simp [ParseTree.pruneAux, hseen]
        | concat y z => rw [G.bptFrom_concat hr]; simp [ParseTree.pruneAux, hseen]
        | rep y r => rw [G.bptFrom_rep hr]; simp [ParseTree.pruneAux, hseen]
        | trunc y b e => rw [G.bptFrom_trunc hr]; simp [ParseTree.pruneAux, hseen]
      dsimp only
      rw [hp]
      refine ⟨?_, hcl, List.nodup_nil, ?_, ?_, trivial⟩
      · ext w
        simp only [Finset.mem_union, List.mem_toFinset]
        exact ⟨fun h => Or.inl h, fun h => h.elim id (fun hw => hmem_self w hw hseen)⟩
      · ext w
        simp only [ParseTree.internalLabels, List.toFinset_nil, Finset.notMem_empty,
          Finset.mem_sdiff, List.mem_toFinset, false_iff, not_and, not_not]
        exact fun hw => hmem_self w hw hseen
      · simp [ParseTree.leafStrings_leaf, ParseTree.leafExpand, hn]
    · cases hr : G.rule ⟨n, hn⟩ with
      | atomic a =>
        have hbpt : G.bptFrom n = .unary n (.leaf (.term a)) := G.bptFrom_atomic hr
        dsimp only
        rw [hbpt]
        simp only [ParseTree.pruneAux, hseen, ↓reduceIte, ParseTree.internalLabels,
          List.toFinset_cons, List.toFinset_nil]
        refine ⟨by ext w; simp, ?_, List.nodup_singleton n, ?_, ?_, ?_⟩
        · intro u hu v huv
          rw [Finset.mem_insert] at hu
          rcases hu with hu_eq | hu_s
          · have hru : G.rule u = .atomic a := by
              have : u = ⟨n, hn⟩ := Fin.ext hu_eq
              rw [this, hr]
            exact False.elim ((G.nonTruncChild_atomic_iff hru) huv)
          · exact Finset.mem_insert_of_mem (hcl u hu_s v huv)
        · ext w
          simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_sdiff]
          exact ⟨fun h => ⟨h, h ▸ hseen⟩, fun h => h.1⟩
        · rw [G.expand_atomic hr]
          simp [ParseTree.leafStrings, ParseTree.leaves, ParseTree.leafExpand]
        · exact ⟨⟨hn, Or.inl (by simp [hr])⟩, trivial⟩
      | trunc y b e =>
        have hbpt : G.bptFrom n = .unary n (.leaf (.truncLeaf y b e)) := G.bptFrom_trunc hr
        rw [hr] at hac
        have hy_lt : y < G.size := lt_trans hac hn
        dsimp only
        rw [hbpt]
        simp only [ParseTree.pruneAux, hseen, ↓reduceIte, ParseTree.internalLabels,
          List.toFinset_cons, List.toFinset_nil]
        refine ⟨by ext w; simp, ?_, List.nodup_singleton n, ?_, ?_, ?_⟩
        · intro u hu v huv
          rw [Finset.mem_insert] at hu
          rcases hu with hu_eq | hu_s
          · have hru : G.rule u = .trunc y b e := by
              have : u = ⟨n, hn⟩ := Fin.ext hu_eq
              rw [this, hr]
            exact False.elim ((G.nonTruncChild_trunc_iff hru) huv)
          · exact Finset.mem_insert_of_mem (hcl u hu_s v huv)
        · ext w
          simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_sdiff]
          exact ⟨fun h => ⟨h, h ▸ hseen⟩, fun h => h.1⟩
        · rw [G.expand_trunc hr]
          simp [ParseTree.leafStrings, ParseTree.leaves, ParseTree.leafExpand, hy_lt]
        · exact ⟨⟨hn, Or.inr (by simp [hr])⟩, trivial⟩
      | rep y r =>
        rw [hr] at hac
        have hy_lt : y < G.size := lt_trans hac.1 hn
        have hbpt : G.bptFrom n = .binary n (G.bptFrom y) (.leaf (.repSuffix y (r - 1))) :=
          G.bptFrom_rep hr
        have hy_ne : ∀ w ∈ (G.bptFrom y).internalLabels, w ≠ n := by
          intro w hw
          have hle : w ≤ y := G.bptFrom_desc_lt (x := ⟨y, hy_lt⟩) hw
          have hy_n : y < n := hac.1
          omega
        obtain ⟨heq1, heq2⟩ := ParseTree.pruneAux_insert_of_not_mem (G.bptFrom y) seen n hy_ne
        obtain ⟨hs2, hcl_y, hnod_y, hset_y, hflat_y, hun_y⟩ := ih y hac.1 seen hcl hy_lt
        dsimp only
        rw [hbpt]
        simp only [ParseTree.pruneAux, hseen, ↓reduceIte, heq1, heq2]
        have hn_notin : n ∉ (ParseTree.pruneAux (G.bptFrom y) seen).1.internalLabels := by
          intro hm
          have hm' : n ∈ (ParseTree.pruneAux (G.bptFrom y) seen).1.internalLabels.toFinset :=
            List.mem_toFinset.mpr hm
          rw [hset_y, Finset.mem_sdiff, List.mem_toFinset] at hm'
          exact hy_ne n hm'.1 rfl
        have hseen_eq : insert n (ParseTree.pruneAux (G.bptFrom y) seen).2 =
            seen ∪ (ParseTree.binary n (G.bptFrom y)
              (.leaf (.repSuffix y (r - 1)))).internalLabels.toFinset := by
          rw [hs2]
          ext w
          simp only [Finset.mem_insert, Finset.mem_union, ParseTree.internalLabels,
            List.append_nil, List.toFinset_cons]
          tauto
        refine ⟨hseen_eq, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hseen_eq, ← hbpt]; exact hclosed_union
        · simp only [ParseTree.internalLabels, List.append_nil, List.nodup_cons]
          exact ⟨hn_notin, hnod_y⟩
        · simp only [ParseTree.internalLabels, List.append_nil, List.toFinset_cons]
          rw [hset_y]
          ext w
          simp only [Finset.mem_insert, Finset.mem_sdiff, List.mem_toFinset]
          constructor
          · rintro (rfl | ⟨hw, hws⟩)
            · exact ⟨Or.inl rfl, hseen⟩
            · exact ⟨Or.inr hw, hws⟩
          · rintro ⟨rfl | hw, hws⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hw, hws⟩
        · rw [ParseTree.leafStrings_binary, List.flatten_append, hflat_y, G.expand_rep hr,
            ParseTree.leafStrings_leaf, ParseTree.leafExpand_repSuffix hy_lt]
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
          have hr1 : 1 + (r - 1) = r := by omega
          calc G.expand ⟨y, hy_lt⟩ ++ repeatStr (G.expand ⟨y, hy_lt⟩) (r - 1)
              = repeatStr (G.expand ⟨y, hy_lt⟩) 1 ++
                  repeatStr (G.expand ⟨y, hy_lt⟩) (r - 1) := by rw [repeatStr_one]
            _ = repeatStr (G.expand ⟨y, hy_lt⟩) (1 + (r - 1)) := (repeatStr_add _ _ _).symm
            _ = repeatStr (G.expand ⟨y, hy_lt⟩) r := by rw [hr1]
        · refine ⟨?_, hun_y, trivial⟩
          rintro ⟨_, hat | htr⟩
          · simp [hr] at hat
          · simp [hr] at htr
      | concat y z =>
        rw [hr] at hac
        have hy_lt : y < G.size := lt_trans hac.1 hn
        have hz_lt : z < G.size := lt_trans hac.2 hn
        have hbpt : G.bptFrom n = .binary n (G.bptFrom y) (G.bptFrom z) := G.bptFrom_concat hr
        have hy_ne : ∀ w ∈ (G.bptFrom y).internalLabels, w ≠ n := by
          intro w hw
          have hle : w ≤ y := G.bptFrom_desc_lt (x := ⟨y, hy_lt⟩) hw
          have hy_n : y < n := hac.1
          omega
        have hz_ne : ∀ w ∈ (G.bptFrom z).internalLabels, w ≠ n := by
          intro w hw
          have hle : w ≤ z := G.bptFrom_desc_lt (x := ⟨z, hz_lt⟩) hw
          have hz_n : z < n := hac.2
          omega
        obtain ⟨hy_eq1, hy_eq2⟩ := ParseTree.pruneAux_insert_of_not_mem (G.bptFrom y) seen n hy_ne
        obtain ⟨hs_y, hcl_y, hnod_y, hset_y, hflat_y, hun_y⟩ := ih y hac.1 seen hcl hy_lt
        obtain ⟨hz_eq1, hz_eq2⟩ :=
          ParseTree.pruneAux_insert_of_not_mem (G.bptFrom z)
            (ParseTree.pruneAux (G.bptFrom y) seen).2 n hz_ne
        obtain ⟨hs_z, hcl_z, hnod_z, hset_z, hflat_z, hun_z⟩ :=
          ih z hac.2 (ParseTree.pruneAux (G.bptFrom y) seen).2 hcl_y hz_lt
        dsimp only
        rw [hbpt]
        simp only [ParseTree.pruneAux, hseen, ↓reduceIte, hy_eq1, hy_eq2, hz_eq1, hz_eq2]
        have hseen_eq : insert n (ParseTree.pruneAux (G.bptFrom z)
              (ParseTree.pruneAux (G.bptFrom y) seen).2).2 =
            seen ∪ (ParseTree.binary n (G.bptFrom y) (G.bptFrom z)).internalLabels.toFinset := by
          rw [hs_z, hs_y]
          ext w
          simp only [Finset.mem_insert, Finset.mem_union, ParseTree.internalLabels,
            List.toFinset_cons, List.toFinset_append]
          tauto
        refine ⟨hseen_eq, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hseen_eq, ← hbpt]; exact hclosed_union
        · simp only [ParseTree.internalLabels, List.nodup_cons, List.nodup_append, List.mem_append]
          refine ⟨?_, hnod_y, hnod_z, ?_⟩
          · rintro (hmy | hmz)
            · have hm := List.mem_toFinset.mpr hmy
              rw [hset_y, Finset.mem_sdiff, List.mem_toFinset] at hm
              exact hy_ne n hm.1 rfl
            · have hm := List.mem_toFinset.mpr hmz
              rw [hset_z, Finset.mem_sdiff, List.mem_toFinset] at hm
              exact hz_ne n hm.1 rfl
          · intro a ha b hb hab
            subst hab
            have ha' := List.mem_toFinset.mpr ha
            have hb' := List.mem_toFinset.mpr hb
            rw [hset_y, Finset.mem_sdiff] at ha'
            rw [hset_z, Finset.mem_sdiff, hs_y, Finset.mem_union] at hb'
            exact hb'.2 (Or.inr ha'.1)
        · simp only [ParseTree.internalLabels, List.toFinset_cons, List.toFinset_append]
          rw [hset_y, hset_z, hs_y]
          ext w
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]
          constructor
          · rintro (rfl | ⟨hw, hws⟩ | ⟨hw, hws⟩)
            · exact ⟨Or.inl rfl, hseen⟩
            · exact ⟨Or.inr (Or.inl hw), hws⟩
            · exact ⟨Or.inr (Or.inr hw), fun h => hws (Or.inl h)⟩
          · rintro ⟨rfl | hwy | hwz, hws⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨hwy, hws⟩)
            · by_cases hwy : w ∈ (G.bptFrom y).internalLabels
              · exact Or.inr (Or.inl ⟨hwy, hws⟩)
              · exact Or.inr (Or.inr ⟨hwz, by tauto⟩)
        · rw [ParseTree.leafStrings_binary, List.flatten_append, hflat_y, hflat_z,
            G.expand_concat hr]
        · refine ⟨?_, hun_y, hun_z⟩
          rintro ⟨_, hat | htr⟩
          · simp [hr] at hat
          · simp [hr] at htr

/-- The grammar tree of a collage system `G` (`main.tex:226`), obtained by pruning all descendants
of non-leftmost occurrences of every nonterminal in `G.binaryParseTree`. -/
def grammarTree (G : CollageSystem α) : ParseTree α :=
  (ParseTree.pruneAux G.binaryParseTree ∅).1

theorem grammarTree_eq_pruneAux (G : CollageSystem α) :
    G.grammarTree = (ParseTree.pruneAux (G.bptFrom G.start.1) ∅).1 := by rfl

/-- The ICS-factorization of `T = ⟨start⟩` induced by `G`: the left-to-right list of strings
derived by the leaves of `G.grammarTree` (`main.tex:376`). -/
def icsFactorization (G : CollageSystem α) : List (List α) :=
  G.grammarTree.leafStrings G

theorem icsFactorization_eq_leafStrings (G : CollageSystem α) :
    G.icsFactorization = G.grammarTree.leafStrings G := by rfl

theorem grammarTree_flatten_icsFactorization (G : CollageSystem α) :
    G.icsFactorization.flatten = G.expand G.start := by
  have hcl : G.IsNonTruncClosed ∅ := fun _ h => by simp at h
  exact (G.pruneAux_bptFrom_spec G.start ∅ hcl).2.2.2.2.1

theorem grammarTree_internalLabels_nodup (G : CollageSystem α) :
    G.grammarTree.internalLabels.Nodup := by
  have hcl : G.IsNonTruncClosed ∅ := fun _ h => by simp at h
  exact (G.pruneAux_bptFrom_spec G.start ∅ hcl).2.2.1

theorem grammarTree_internalLabels_toFinset_of_isInternal {G : CollageSystem α}
    (hint : G.IsInternal) :
    G.grammarTree.internalLabels.toFinset = Finset.range G.size := by
  have hcl : G.IsNonTruncClosed ∅ := fun _ h => by simp at h
  have hset : G.grammarTree.internalLabels.toFinset =
      (G.bptFrom G.start.1).internalLabels.toFinset \ ∅ :=
    (G.pruneAux_bptFrom_spec G.start ∅ hcl).2.2.2.1
  rw [hset, Finset.sdiff_empty]
  ext w
  simp only [List.mem_toFinset, Finset.mem_range]
  constructor
  · intro hw
    exact ((G.mem_internalLabels_bptFrom_iff G.start w).mp hw).1
  · intro hw
    exact (G.isInternal_iff_mem_binaryParseTree.mp hint) ⟨w, hw⟩

/-- **Proposition 1 (`prop:ics`), Part 1** (`main.tex:228-231`):
In the grammar tree of an internal collage system of size `m`, the number of internal nodes is `m`
(and every nonterminal appears exactly once as an internal node label). -/
theorem prop_ics_internal_nodes {G : CollageSystem α} (hint : G.IsInternal) :
    G.grammarTree.internalCount = G.size := by
  rw [← ParseTree.length_internalLabels,
    ← List.toFinset_card_of_nodup G.grammarTree_internalLabels_nodup,
    G.grammarTree_internalLabels_toFinset_of_isInternal hint, Finset.card_range]

/-- Helper: every internal node of `G.grammarTree` is unary iff it has an atomic or truncation
rule, so the number of unary internal nodes equals `σ + m_tr`. -/
theorem grammarTree_unaryCount_of_isInternal {G : CollageSystem α} (hint : G.IsInternal) :
    G.grammarTree.unaryCount = G.numAtomic + G.numTrunc := by
  have hcl : G.IsNonTruncClosed ∅ := fun _ h => by simp at h
  have hun := (G.pruneAux_bptFrom_spec G.start ∅ hcl).2.2.2.2.2
  let P : ℕ → Bool := fun u =>
    if hu : u < G.size then (G.rule ⟨u, hu⟩).isAtomic || (G.rule ⟨u, hu⟩).isTrunc else false
  have hmatch : G.grammarTree.UnaryMatches (fun u => P u = true) := by
    have hmono : ∀ t : ParseTree α,
        t.UnaryMatches (fun u => ∃ hu : u < G.size,
          (G.rule ⟨u, hu⟩).isAtomic = true ∨ (G.rule ⟨u, hu⟩).isTrunc = true) →
        (∀ u ∈ t.internalLabels, u < G.size) →
        t.UnaryMatches (fun u => P u = true) := by
      intro t ht hlt
      induction t with
      | leaf _ => trivial
      | unary u c ih =>
        rcases ht with ⟨⟨hu, h⟩, hc⟩
        refine ⟨?_, ih hc (fun w hw => hlt w (by simp [hw]))⟩
        simp only [P, hu, ↓reduceDIte, Bool.or_eq_true]
        exact h
      | binary u l r ihl ihr =>
        rcases ht with ⟨hu_not, hl, hr⟩
        have hu : u < G.size := hlt u (by simp)
        refine ⟨?_,
          ihl hl (fun w hw => hlt w (by simp [hw])),
          ihr hr (fun w hw => hlt w (by simp [hw]))⟩
        simp only [P, hu, ↓reduceDIte, Bool.or_eq_true]
        exact fun h => hu_not ⟨hu, h⟩
    refine hmono G.grammarTree hun (fun u hu => ?_)
    have hmem : u ∈ Finset.range G.size := by
      rw [← G.grammarTree_internalLabels_toFinset_of_isInternal hint]
      exact List.mem_toFinset.mpr hu
    exact Finset.mem_range.mp hmem
  rw [ParseTree.unaryCount_eq_countP hmatch]
  have hcard : G.grammarTree.internalLabels.countP P =
      (G.grammarTree.internalLabels.toFinset.filter (fun u => P u = true)).card := by
    rw [List.countP_eq_length_filter]
    have hnod : (G.grammarTree.internalLabels.filter P).Nodup :=
      G.grammarTree_internalLabels_nodup.filter P
    rw [← List.toFinset_card_of_nodup hnod]
    congr 1
    ext u
    simp
  rw [hcard, G.grammarTree_internalLabels_toFinset_of_isInternal hint,
    G.numAtomic_eq_card, G.numTrunc_eq_card]
  have hdisj : Disjoint
      (Finset.univ.filter fun x : Fin G.size => (G.rule x).isAtomic)
      (Finset.univ.filter fun x : Fin G.size => (G.rule x).isTrunc) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    cases hr : G.rule x <;> simp [hr] at hx₁ hx₂
  rw [← Finset.card_union_of_disjoint hdisj]
  refine Finset.card_bij
    (fun (u : ℕ) (hu : u ∈ (Finset.range G.size).filter (fun u => P u = true)) =>
      (⟨u, Finset.mem_range.mp (Finset.mem_filter.mp hu).1⟩ : Fin G.size)) ?_ ?_ ?_
  · intro u hu
    have h1 := (Finset.mem_filter.mp hu).1
    have h2 := (Finset.mem_filter.mp hu).2
    have hlt := Finset.mem_range.mp h1
    simp only [P, hlt, ↓reduceDIte, Bool.or_eq_true] at h2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h2
  · intro u₁ _ u₂ _ heq
    exact congrArg Fin.val heq
  · intro x hx
    refine ⟨x.1, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_range, x.2, true_and, P, ↓reduceDIte, Bool.or_eq_true]
    exact hx

/-- **Proposition 1 (`prop:ics`), Part 2 (additive form)** (`main.tex:228-233`):
For the grammar tree of an internal collage system of size `m` with `σ` atomic rules and `m_tr`
truncation rules, `leafCount + m_tr + σ = m + 1`. -/
theorem prop_ics_leaves_add {G : CollageSystem α} (hint : G.IsInternal) :
    G.grammarTree.leafCount + G.numTrunc + G.numAtomic = G.size + 1 := by
  have h1 := G.grammarTree.leafCount_add_unaryCount
  rw [G.prop_ics_internal_nodes hint, G.grammarTree_unaryCount_of_isInternal hint] at h1
  omega

/-- **Proposition 1 (`prop:ics`), Part 2** (`main.tex:228-233`):
In the grammar tree of an internal collage system of size `m` with `σ` atomic rules and `m_tr`
truncation rules, the number of leaves is `m - m_tr - σ + 1`. -/
theorem prop_ics_leaves {G : CollageSystem α} (hint : G.IsInternal) :
    G.grammarTree.leafCount = G.size - G.numTrunc - G.numAtomic + 1 := by
  have hadd := G.prop_ics_leaves_add hint
  have hle := G.numAtomic_add_numTrunc_le
  omega

/-- Combined statement of **Proposition 1 (`prop:ics`)** (`main.tex:228-234`). -/
theorem prop_ics {G : CollageSystem α} (hint : G.IsInternal) :
    G.grammarTree.internalCount = G.size ∧
      G.grammarTree.leafCount = G.size - G.numTrunc - G.numAtomic + 1 :=
  ⟨G.prop_ics_internal_nodes hint, G.prop_ics_leaves hint⟩

/-- Every factor in the ICS-factorization of a collage system is nonempty. -/
theorem icsFactorization_ne_nil (G : CollageSystem α) {F : List α}
    (hF : F ∈ G.icsFactorization) : F ≠ [] := by
  have hvalid : ∀ (x : Fin G.size) (seen : Finset ℕ),
      ∀ lbl ∈ (ParseTree.pruneAux (G.bptFrom x.1) seen).1.leaves,
        ParseTree.leafExpand G lbl ≠ [] := by
    intro x
    rcases x with ⟨n, hn⟩
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro seen lbl hlbl
      have hac := G.acyclic ⟨n, hn⟩
      by_cases hseen : n ∈ seen
      · have hp : ParseTree.pruneAux (G.bptFrom n) seen = (.leaf (.nt n), seen) := by
          cases hr : G.rule ⟨n, hn⟩ with
          | atomic a => rw [G.bptFrom_atomic hr]; simp [ParseTree.pruneAux, hseen]
          | concat y z => rw [G.bptFrom_concat hr]; simp [ParseTree.pruneAux, hseen]
          | rep y r => rw [G.bptFrom_rep hr]; simp [ParseTree.pruneAux, hseen]
          | trunc y b e => rw [G.bptFrom_trunc hr]; simp [ParseTree.pruneAux, hseen]
        rw [hp] at hlbl
        simp only [ParseTree.leaves, List.mem_singleton] at hlbl
        subst hlbl
        simp [ParseTree.leafExpand, hn, G.expand_ne_nil]
      · cases hr : G.rule ⟨n, hn⟩ with
        | atomic a =>
          rw [G.bptFrom_atomic hr] at hlbl
          simp only [ParseTree.pruneAux, hseen, ↓reduceIte, ParseTree.leaves,
            List.mem_singleton] at hlbl
          subst hlbl
          simp [ParseTree.leafExpand]
        | trunc y b e =>
          rw [hr] at hac
          have htb := G.trunc_bound hr
          have hy_lt : y < G.size := lt_trans hac hn
          rw [G.bptFrom_trunc hr] at hlbl
          simp only [ParseTree.pruneAux, hseen, ↓reduceIte, ParseTree.leaves,
            List.mem_singleton] at hlbl
          subst hlbl
          simp only [ParseTree.leafExpand, hy_lt, ↓reduceDIte]
          apply List.ne_nil_of_length_pos
          rw [length_slice (by rw [G.length_expand]; exact htb.2)]
          omega
        | rep y r =>
          rw [hr] at hac
          have hy_lt : y < G.size := lt_trans hac.1 hn
          rw [G.bptFrom_rep hr] at hlbl
          simp only [ParseTree.pruneAux, hseen, ↓reduceIte, ParseTree.leaves,
            List.mem_append, List.mem_singleton] at hlbl
          rcases hlbl with hl | rfl
          · exact ih y hac.1 hy_lt (insert n seen) lbl hl
          · simp only [ParseTree.leafExpand, hy_lt, ↓reduceDIte]
            apply List.ne_nil_of_length_pos
            rw [length_repeatStr]
            exact Nat.mul_pos (by omega) (G.length_expand_pos ⟨y, hy_lt⟩)
        | concat y z =>
          rw [hr] at hac
          have hy_lt : y < G.size := lt_trans hac.1 hn
          have hz_lt : z < G.size := lt_trans hac.2 hn
          rw [G.bptFrom_concat hr] at hlbl
          simp only [ParseTree.pruneAux, hseen, ↓reduceIte, ParseTree.leaves,
            List.mem_append] at hlbl
          rcases hlbl with hl | hr'
          · exact ih y hac.1 hy_lt (insert n seen) lbl hl
          · exact ih z hac.2 hz_lt _ lbl hr'
  unfold icsFactorization grammarTree binaryParseTree ParseTree.leafStrings at hF
  obtain ⟨lbl, hlbl, rfl⟩ := List.mem_map.mp hF
  exact hvalid G.start ∅ lbl hlbl

end CollageSystem

section ConcreteExample

private def exampleRuleFn : Fin 9 → CollageRule Char
  | ⟨0, _⟩ => .atomic 'a'
  | ⟨1, _⟩ => .atomic 'b'
  | ⟨2, _⟩ => .rep 1 3
  | ⟨3, _⟩ => .concat 0 1
  | ⟨4, _⟩ => .concat 2 3
  | ⟨5, _⟩ => .trunc 4 2 4
  | ⟨6, _⟩ => .concat 5 4
  | ⟨7, _⟩ => .concat 5 3
  | ⟨8, _⟩ => .concat 6 7

/-- The 9-rule internal collage system from Figure `fig:grammar_tree` and Example 1
(`main.tex:240-243`, `main.tex:380-382`) deriving `T = babbbabbaab` with `m = 9`, `σ = 2`,
`m_tr = 1`, and 7-factor ICS-factorization `ba, b, bb, a, b, ba, ab`. -/
def exampleICS : CollageSystem Char :=
  { size := 9
    start := ⟨8, by omega⟩
    rule := exampleRuleFn
    acyclic := by
      intro x
      fin_cases x <;> simp [exampleRuleFn]
    trunc_valid := by
      have h0 : ruleLenAux exampleRuleFn 0 = 1 :=
        ruleLenAux_atomic (by omega) (by rfl : exampleRuleFn ⟨0, by omega⟩ = .atomic 'a')
      have h1 : ruleLenAux exampleRuleFn 1 = 1 :=
        ruleLenAux_atomic (by omega) (by rfl : exampleRuleFn ⟨1, by omega⟩ = .atomic 'b')
      have h2 : ruleLenAux exampleRuleFn 2 = 3 := by
        rw [ruleLenAux_rep (by omega) (by rfl : exampleRuleFn ⟨2, by omega⟩ = .rep 1 3) (by omega),
          h1]
      have h3 : ruleLenAux exampleRuleFn 3 = 2 := by
        rw [ruleLenAux_concat (by omega)
          (by rfl : exampleRuleFn ⟨3, by omega⟩ = .concat 0 1) (by omega) (by omega), h0, h1]
      have h4 : ruleLenAux exampleRuleFn 4 = 5 := by
        rw [ruleLenAux_concat (by omega)
          (by rfl : exampleRuleFn ⟨4, by omega⟩ = .concat 2 3) (by omega) (by omega), h2, h3]
      intro x
      fin_cases x <;> simp [exampleRuleFn, h4] }

private theorem exampleICS_expands :
    exampleICS.expand ⟨0, by decide⟩ = ['a'] ∧
    exampleICS.expand ⟨1, by decide⟩ = ['b'] ∧
    exampleICS.expand ⟨2, by decide⟩ = ['b', 'b', 'b'] ∧
    exampleICS.expand ⟨3, by decide⟩ = ['a', 'b'] ∧
    exampleICS.expand ⟨4, by decide⟩ = ['b', 'b', 'b', 'a', 'b'] ∧
    exampleICS.expand ⟨5, by decide⟩ = ['b', 'a'] ∧
    exampleICS.expand ⟨6, by decide⟩ = ['b', 'a', 'b', 'b', 'b', 'a', 'b'] ∧
    exampleICS.expand ⟨7, by decide⟩ = ['b', 'a', 'a', 'b'] ∧
    exampleICS.expand ⟨8, by decide⟩ =
      ['b', 'a', 'b', 'b', 'b', 'a', 'b', 'b', 'a', 'a', 'b'] := by
  have h0 : exampleICS.expand ⟨0, by decide⟩ = ['a'] :=
    exampleICS.expand_atomic (by rfl : exampleICS.rule ⟨0, by decide⟩ = .atomic 'a')
  have h1 : exampleICS.expand ⟨1, by decide⟩ = ['b'] :=
    exampleICS.expand_atomic (by rfl : exampleICS.rule ⟨1, by decide⟩ = .atomic 'b')
  have h2 : exampleICS.expand ⟨2, by decide⟩ = ['b', 'b', 'b'] := by
    rw [exampleICS.expand_rep (by rfl : exampleICS.rule ⟨2, by decide⟩ = .rep 1 3), h1]; rfl
  have h3 : exampleICS.expand ⟨3, by decide⟩ = ['a', 'b'] := by
    rw [exampleICS.expand_concat (by rfl : exampleICS.rule ⟨3, by decide⟩ = .concat 0 1), h0, h1]
    rfl
  have h4 : exampleICS.expand ⟨4, by decide⟩ = ['b', 'b', 'b', 'a', 'b'] := by
    rw [exampleICS.expand_concat (by rfl : exampleICS.rule ⟨4, by decide⟩ = .concat 2 3), h2, h3]
    rfl
  have h5 : exampleICS.expand ⟨5, by decide⟩ = ['b', 'a'] := by
    rw [exampleICS.expand_trunc (by rfl : exampleICS.rule ⟨5, by decide⟩ = .trunc 4 2 4), h4]; rfl
  have h6 : exampleICS.expand ⟨6, by decide⟩ = ['b', 'a', 'b', 'b', 'b', 'a', 'b'] := by
    rw [exampleICS.expand_concat (by rfl : exampleICS.rule ⟨6, by decide⟩ = .concat 5 4), h5, h4]
    rfl
  have h7 : exampleICS.expand ⟨7, by decide⟩ = ['b', 'a', 'a', 'b'] := by
    rw [exampleICS.expand_concat (by rfl : exampleICS.rule ⟨7, by decide⟩ = .concat 5 3), h5, h3]
    rfl
  have h8 : exampleICS.expand ⟨8, by decide⟩ =
      ['b', 'a', 'b', 'b', 'b', 'a', 'b', 'b', 'a', 'a', 'b'] := by
    rw [exampleICS.expand_concat (by rfl : exampleICS.rule ⟨8, by decide⟩ = .concat 6 7), h6, h7]
    rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem exampleICS_derives :
    exampleICS.Derives ['b', 'a', 'b', 'b', 'b', 'a', 'b', 'b', 'a', 'a', 'b'] := by
  rw [exampleICS.derives_iff]
  exact exampleICS_expands.2.2.2.2.2.2.2.2

theorem exampleICS_isInternal : exampleICS.IsInternal := by
  rw [exampleICS.isInternal_iff]
  have h8 : Relation.ReflTransGen exampleICS.NonTruncChild exampleICS.start ⟨8, by decide⟩ := .refl
  have h6 : Relation.ReflTransGen exampleICS.NonTruncChild exampleICS.start ⟨6, by decide⟩ :=
    .tail h8 ((exampleICS.nonTruncChild_concat_iff
      (by rfl : exampleICS.rule ⟨8, by decide⟩ = .concat 6 7)).mpr (Or.inl rfl))
  have h7 : Relation.ReflTransGen exampleICS.NonTruncChild exampleICS.start ⟨7, by decide⟩ :=
    .tail h8 ((exampleICS.nonTruncChild_concat_iff
      (by rfl : exampleICS.rule ⟨8, by decide⟩ = .concat 6 7)).mpr (Or.inr rfl))
  have h5 : Relation.ReflTransGen exampleICS.NonTruncChild exampleICS.start ⟨5, by decide⟩ :=
    .tail h6 ((exampleICS.nonTruncChild_concat_iff
      (by rfl : exampleICS.rule ⟨6, by decide⟩ = .concat 5 4)).mpr (Or.inl rfl))
  have h4 : Relation.ReflTransGen exampleICS.NonTruncChild exampleICS.start ⟨4, by decide⟩ :=
    .tail h6 ((exampleICS.nonTruncChild_concat_iff
      (by rfl : exampleICS.rule ⟨6, by decide⟩ = .concat 5 4)).mpr (Or.inr rfl))
  have h2 : Relation.ReflTransGen exampleICS.NonTruncChild exampleICS.start ⟨2, by decide⟩ :=
    .tail h4 ((exampleICS.nonTruncChild_concat_iff
      (by rfl : exampleICS.rule ⟨4, by decide⟩ = .concat 2 3)).mpr (Or.inl rfl))
  have h3 : Relation.ReflTransGen exampleICS.NonTruncChild exampleICS.start ⟨3, by decide⟩ :=
    .tail h4 ((exampleICS.nonTruncChild_concat_iff
      (by rfl : exampleICS.rule ⟨4, by decide⟩ = .concat 2 3)).mpr (Or.inr rfl))
  have h0 : Relation.ReflTransGen exampleICS.NonTruncChild exampleICS.start ⟨0, by decide⟩ :=
    .tail h3 ((exampleICS.nonTruncChild_concat_iff
      (by rfl : exampleICS.rule ⟨3, by decide⟩ = .concat 0 1)).mpr (Or.inl rfl))
  have h1 : Relation.ReflTransGen exampleICS.NonTruncChild exampleICS.start ⟨1, by decide⟩ :=
    .tail h2 ((exampleICS.nonTruncChild_rep_iff
      (by rfl : exampleICS.rule ⟨2, by decide⟩ = .rep 1 3)).mpr rfl)
  intro x
  fin_cases x <;> assumption

/-- Verification of Example 1 (`main.tex:380-382`) and Figure `fig:grammar_tree` (`main.tex:242`):
the ICS-factorization of `babbbabbaab` is `[ba, b, bb, a, b, ba, ab]` with 9 internal nodes and
7 leaves (`m - m_tr - σ + 1 = 9 - 1 - 2 + 1 = 7`). -/
theorem exampleICS_icsFactorization :
    exampleICS.icsFactorization =
      [['b', 'a'], ['b'], ['b', 'b'], ['a'], ['b'], ['b', 'a'], ['a', 'b']] ∧
    exampleICS.grammarTree.internalCount = 9 ∧
    exampleICS.grammarTree.leafCount = 7 ∧
    exampleICS.numAtomic = 2 ∧
    exampleICS.numTrunc = 1 := by
  have hb0 : exampleICS.bptFrom 0 = .unary 0 (.leaf (.term 'a')) :=
    exampleICS.bptFrom_atomic (x := ⟨0, by decide⟩) (by rfl)
  have hb1 : exampleICS.bptFrom 1 = .unary 1 (.leaf (.term 'b')) :=
    exampleICS.bptFrom_atomic (x := ⟨1, by decide⟩) (by rfl)
  have hb2 : exampleICS.bptFrom 2 =
      .binary 2 (exampleICS.bptFrom 1) (.leaf (.repSuffix 1 2)) :=
    exampleICS.bptFrom_rep (x := ⟨2, by decide⟩) (by rfl)
  have hb3 : exampleICS.bptFrom 3 =
      .binary 3 (exampleICS.bptFrom 0) (exampleICS.bptFrom 1) :=
    exampleICS.bptFrom_concat (x := ⟨3, by decide⟩) (by rfl)
  have hb4 : exampleICS.bptFrom 4 =
      .binary 4 (exampleICS.bptFrom 2) (exampleICS.bptFrom 3) :=
    exampleICS.bptFrom_concat (x := ⟨4, by decide⟩) (by rfl)
  have hb5 : exampleICS.bptFrom 5 = .unary 5 (.leaf (.truncLeaf 4 2 4)) :=
    exampleICS.bptFrom_trunc (x := ⟨5, by decide⟩) (by rfl)
  have hb6 : exampleICS.bptFrom 6 =
      .binary 6 (exampleICS.bptFrom 5) (exampleICS.bptFrom 4) :=
    exampleICS.bptFrom_concat (x := ⟨6, by decide⟩) (by rfl)
  have hb7 : exampleICS.bptFrom 7 =
      .binary 7 (exampleICS.bptFrom 5) (exampleICS.bptFrom 3) :=
    exampleICS.bptFrom_concat (x := ⟨7, by decide⟩) (by rfl)
  have hb8 : exampleICS.binaryParseTree =
      .binary 8 (exampleICS.bptFrom 6) (exampleICS.bptFrom 7) :=
    exampleICS.bptFrom_concat (x := ⟨8, by decide⟩) (by rfl)
  have hgt : exampleICS.grammarTree =
      .binary 8
        (.binary 6
          (.unary 5 (.leaf (.truncLeaf 4 2 4)))
          (.binary 4
            (.binary 2 (.unary 1 (.leaf (.term 'b'))) (.leaf (.repSuffix 1 2)))
            (.binary 3 (.unary 0 (.leaf (.term 'a'))) (.leaf (.nt 1)))))
        (.binary 7 (.leaf (.nt 5)) (.leaf (.nt 3))) := by
    unfold CollageSystem.grammarTree
    rw [hb8, hb6, hb7, hb5, hb4, hb2, hb3, hb0, hb1]
    decide
  have hfac : exampleICS.icsFactorization =
      [['b', 'a'], ['b'], ['b', 'b'], ['a'], ['b'], ['b', 'a'], ['a', 'b']] := by
    unfold CollageSystem.icsFactorization ParseTree.leafStrings
    rw [hgt]
    simp only [ParseTree.leaves, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil]
    rw [ParseTree.leafExpand_truncLeaf (by decide : 4 < exampleICS.size),
      ParseTree.leafExpand_term, ParseTree.leafExpand_repSuffix (by decide : 1 < exampleICS.size),
      ParseTree.leafExpand_term, ParseTree.leafExpand_nt (by decide : 1 < exampleICS.size),
      ParseTree.leafExpand_nt (by decide : 5 < exampleICS.size),
      ParseTree.leafExpand_nt (by decide : 3 < exampleICS.size)]
    rcases exampleICS_expands with ⟨_, h1, _, h3, h4, h5, _, _, _⟩
    rw [h4, h1, h5, h3]
    decide
  have hat : exampleICS.numAtomic = 2 := by
    rw [exampleICS.numAtomic_eq_card]; decide
  have htr : exampleICS.numTrunc = 1 := by
    rw [exampleICS.numTrunc_eq_card]; decide
  refine ⟨hfac, ?_, ?_, hat, htr⟩
  · rw [hgt]; decide
  · rw [hgt]; decide

end ConcreteExample

end ParseTrees

end Papers.arxiv_2509_11602
