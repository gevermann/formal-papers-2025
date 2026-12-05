module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Alejandro-Soto, Joel Antonio
   Trejo-Sanchez, Carlos Segura, "A Practical Linear Time Algorithm for Optimal Tree
   Decomposition of Halin Graphs", arXiv:2506.02346, https://arxiv.org/abs/2506.02346. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted
import Mathlib.Data.Finset.Card

/-!
# Inductive Bag Trees and Rooted Tree Decomposition Bridge

This module provides an inductive representation `BagTree V` matching the three tree-construction
shapes produced by `Ah-Td` (single node `R`, unary gadget `R — S — child`, and binary gadget
`R — S — (left, right)`), preorder numbering onto `Fin (bt.size + 1)`, a local coherence
predicate `BagTree.IsCoherent`, and a verified conversion into `CslibFrontier`'s
`SimpleGraph.RootedTreeDecomposition` and `SimpleGraph.TreeDecomposition`.

## Main definitions

- `Papers.arxiv_2506_02346.BagTree`: Inductive bag tree matching `Ah-Td` outputs.
- `Papers.arxiv_2506_02346.BagTree.size`, `BagTree.numNodes`, `BagTree.rootBag`,
  `BagTree.allVerts`, `BagTree.bagAt`, `BagTree.parentAt`: Preorder-indexed tree operations.
- `Papers.arxiv_2506_02346.BagTree.IsCoherent`: Inductive local separator invariant ensuring
  the unique topmost-node condition (`RootedTreeDecomposition.top_unique`).
- `Papers.arxiv_2506_02346.BagTree.toRootedTreeDecomposition` and
  `Papers.arxiv_2506_02346.BagTree.toSubgraphRootedTreeDecomposition`: Conversions to
  `SimpleGraph.RootedTreeDecomposition`.

## Main results

- `Papers.arxiv_2506_02346.BagTree.IsCoherent.top_unique`: Structural induction proving unique
  topmost nodes for every coherent `BagTree`.
- `Papers.arxiv_2506_02346.BagTree.toRootedTreeDecomposition_width_le_iff` and
  `Papers.arxiv_2506_02346.BagTree.toSubgraphRootedTreeDecomposition_width_eq`: Exact width
  characterizations.
-/

public section

namespace Papers.arxiv_2506_02346

open SimpleGraph

/-- Inductive bag tree matching the three node-construction shapes of `Ah-Td` (`main.tex:397-423`):
- `leaf rBag`: single node `R` (base case, Appendix B);
- `unary rBag sBag child`: root `R` joined to `S`, with `child` attached under `S` (1-dep case);
- `binary rBag sBag left right`: root `R` joined to `S`, with `left` and `right` attached under `S`
  (2-dep case). -/
inductive BagTree (V : Type*) where
  /-- Single-node bag tree `R`. -/
  | leaf (rBag : Finset V)
  /-- Unary gadget `R — S — child`. -/
  | unary (rBag sBag : Finset V) (child : BagTree V)
  /-- Binary gadget `R — S — (left, right)`. -/
  | binary (rBag sBag : Finset V) (left right : BagTree V)

namespace BagTree

variable {V : Type*}

/-- Number of non-root nodes (`numNodes = size + 1`), matching `RootedTreeDecomposition G size`. -/
def size : BagTree V → ℕ
  | .leaf _ => 0
  | .unary _ _ c => c.size + 2
  | .binary _ _ l r => l.size + r.size + 3

/-- Total number of nodes in the bag tree (`bt.size + 1`). -/
def numNodes (bt : BagTree V) : ℕ := bt.size + 1

theorem numNodes_leaf (r : Finset V) : (BagTree.leaf r).numNodes = 1 := by rfl

theorem numNodes_unary (r s : Finset V) (c : BagTree V) :
    (BagTree.unary r s c).numNodes = c.numNodes + 2 := by rfl

theorem numNodes_binary (r s : Finset V) (l r' : BagTree V) :
    (BagTree.binary r s l r').numNodes = l.numNodes + r'.numNodes + 2 := by
  simp only [numNodes, size]; omega

/-- Bag at the root node `R` (index `0`). -/
def rootBag : BagTree V → Finset V
  | .leaf r => r
  | .unary r _ _ => r
  | .binary r _ _ _ => r

theorem rootBag_leaf (r : Finset V) : (BagTree.leaf r).rootBag = r := by rfl

theorem rootBag_unary (r s : Finset V) (c : BagTree V) :
    (BagTree.unary r s c).rootBag = r := by rfl

theorem rootBag_binary (r s : Finset V) (l r' : BagTree V) :
    (BagTree.binary r s l r').rootBag = r := by rfl

/-- Union of all bags occurring in the bag tree. -/
def allVerts [DecidableEq V] : BagTree V → Finset V
  | .leaf r => r
  | .unary r s c => r ∪ s ∪ c.allVerts
  | .binary r s l r' => r ∪ s ∪ l.allVerts ∪ r'.allVerts

theorem allVerts_leaf [DecidableEq V] (r : Finset V) : (BagTree.leaf r).allVerts = r := by rfl

theorem allVerts_unary [DecidableEq V] (r s : Finset V) (c : BagTree V) :
    (BagTree.unary r s c).allVerts = r ∪ s ∪ c.allVerts := by rfl

theorem allVerts_binary [DecidableEq V] (r s : Finset V) (l r' : BagTree V) :
    (BagTree.binary r s l r').allVerts = r ∪ s ∪ l.allVerts ∪ r'.allVerts := by rfl

/-- Preorder-indexed bag lookup `Fin (bt.size + 1) → Finset V`. -/
def bagAt : (bt : BagTree V) → Fin (bt.size + 1) → Finset V
  | .leaf r, _ => r
  | .unary r s c, i =>
    if i.1 = 0 then r
    else if i.1 = 1 then s
    else c.bagAt ⟨i.1 - 2, by have := i.2; simp only [size] at this; omega⟩
  | .binary r s l r', i =>
    if i.1 = 0 then r
    else if i.1 = 1 then s
    else if h : i.1 < l.size + 3 then
      l.bagAt ⟨i.1 - 2, by omega⟩
    else
      r'.bagAt ⟨i.1 - (l.size + 3), by have := i.2; simp only [size] at this; omega⟩

/-- Preorder-indexed parent array `Fin (bt.size + 1) → Fin (bt.size + 1)` with root `0`. -/
def parentAt : (bt : BagTree V) → Fin (bt.size + 1) → Fin (bt.size + 1)
  | .leaf _, _ => 0
  | .unary _ _ c, i =>
    if i.1 = 0 then 0
    else if i.1 = 1 then ⟨0, by simp [size]⟩
    else if i.1 = 2 then ⟨1, by simp [size]⟩
    else
      let p := c.parentAt ⟨i.1 - 2, by have := i.2; simp only [size] at this; omega⟩
      ⟨p.1 + 2, by have := p.2; simp only [size]; omega⟩
  | .binary _ _ l r', i =>
    if i.1 = 0 then 0
    else if i.1 = 1 then ⟨0, by simp [size]⟩
    else if i.1 = 2 then ⟨1, by simp [size]⟩
    else if h : i.1 < l.size + 3 then
      let p := l.parentAt ⟨i.1 - 2, by omega⟩
      ⟨p.1 + 2, by have := p.2; simp only [size]; omega⟩
    else if i.1 = l.size + 3 then ⟨1, by simp [size]⟩
    else
      let p := r'.parentAt ⟨i.1 - (l.size + 3), by have := i.2; simp only [size] at this; omega⟩
      ⟨p.1 + (l.size + 3), by have := p.2; simp only [size]; omega⟩

theorem bagAt_zero (bt : BagTree V) : bt.bagAt 0 = bt.rootBag := by
  cases bt <;> rfl

theorem bagAt_leaf (r : Finset V) (i : Fin ((BagTree.leaf r).size + 1)) :
    (BagTree.leaf r).bagAt i = r := by rfl

theorem parentAt_zero (bt : BagTree V) : bt.parentAt 0 = 0 := by
  cases bt <;> rfl

theorem parentAt_lt (bt : BagTree V) (i : Fin (bt.size + 1)) (hi : i ≠ 0) :
    bt.parentAt i < i := by
  induction bt with
  | leaf _ =>
    exfalso
    exact hi (Fin.ext (by have := i.2; simp only [size, Fin.val_zero] at *; omega))
  | unary r s c ih =>
    have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    unfold parentAt
    simp only [hi0, ↓reduceIte]
    by_cases h1 : i.1 = 1
    · simp only [h1, ↓reduceIte]; exact Fin.mk_lt_mk.mpr (by omega)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.1 = 2
      · simp only [h2, ↓reduceIte]; exact Fin.mk_lt_mk.mpr (by omega)
      · simp only [h2, ↓reduceIte]
        have hk : (⟨i.1 - 2, by have := i.2; simp only [size] at this; omega⟩ :
            Fin (c.size + 1)) ≠ 0 :=
          fun h ↦ h2 (by have := congrArg Fin.val h; dsimp at this; omega)
        have hlt := ih _ hk
        exact Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hlt; dsimp at this; omega)
  | binary r s l r' ihl ihr =>
    have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    unfold parentAt
    simp only [hi0, ↓reduceIte]
    by_cases h1 : i.1 = 1
    · simp only [h1, ↓reduceIte]; exact Fin.mk_lt_mk.mpr (by omega)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.1 = 2
      · simp only [h2, ↓reduceIte]; exact Fin.mk_lt_mk.mpr (by omega)
      · simp only [h2, ↓reduceIte]
        by_cases hltL : i.1 < l.size + 3
        · simp only [hltL, ↓reduceDIte]
          have hk : (⟨i.1 - 2, by omega⟩ : Fin (l.size + 1)) ≠ 0 :=
            fun h ↦ h2 (by have := congrArg Fin.val h; dsimp at this; omega)
          have hlt := ihl _ hk
          exact Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hlt; dsimp at this; omega)
        · simp only [hltL, ↓reduceDIte]
          by_cases h3 : i.1 = l.size + 3
          · simp only [h3, ↓reduceIte]; exact Fin.mk_lt_mk.mpr (by omega)
          · simp only [h3, ↓reduceIte]
            have hk : (⟨i.1 - (l.size + 3), by have := i.2; simp only [size] at this; omega⟩ :
                Fin (r'.size + 1)) ≠ 0 :=
              fun h ↦ h3 (by have := congrArg Fin.val h; dsimp at this; omega)
            have hlt := ihr _ hk
            exact Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hlt; dsimp at this; omega)

/-! ### Helper Membership, Edge-Covering, and Bag-Size Lemmas -/

theorem mem_allVerts_iff [DecidableEq V] (bt : BagTree V) {v : V} :
    v ∈ bt.allVerts ↔ ∃ i : Fin (bt.size + 1), v ∈ bt.bagAt i := by
  induction bt with
  | leaf r =>
    constructor
    · intro hv; exact ⟨0, hv⟩
    · rintro ⟨_, hv⟩; exact hv
  | unary r s c ih =>
    simp only [allVerts, Finset.mem_union]
    constructor
    · rintro ((hv | hv) | hv)
      · exact ⟨0, hv⟩
      · exact ⟨⟨1, by simp [size]⟩, hv⟩
      · obtain ⟨k, hk⟩ := ih.mp hv
        refine ⟨⟨k.1 + 2, by have := k.2; simp only [size]; omega⟩, ?_⟩
        simpa [bagAt] using hk
    · rintro ⟨i, hi⟩
      unfold bagAt at hi
      by_cases h0 : i.1 = 0
      · simp only [h0, ↓reduceIte] at hi; exact Or.inl (Or.inl hi)
      · simp only [h0, ↓reduceIte] at hi
        by_cases h1 : i.1 = 1
        · simp only [h1, ↓reduceIte] at hi; exact Or.inl (Or.inr hi)
        · simp only [h1, ↓reduceIte] at hi
          exact Or.inr (ih.mpr ⟨_, hi⟩)
  | binary r s l r' ihl ihr =>
    simp only [allVerts, Finset.mem_union]
    constructor
    · rintro (((hv | hv) | hv) | hv)
      · exact ⟨0, hv⟩
      · exact ⟨⟨1, by simp [size]⟩, hv⟩
      · obtain ⟨k, hk⟩ := ihl.mp hv
        refine ⟨⟨k.1 + 2, by have := k.2; simp only [size]; omega⟩, ?_⟩
        have hlt : k.1 + 2 < l.size + 3 := by have := k.2; omega
        simpa [bagAt, hlt] using hk
      · obtain ⟨k, hk⟩ := ihr.mp hv
        refine ⟨⟨k.1 + (l.size + 3), by have := k.2; simp only [size]; omega⟩, ?_⟩
        have hge : ¬ k.1 + (l.size + 3) < l.size + 3 := by omega
        have h0 : k.1 + (l.size + 3) ≠ 0 := by omega
        have h1 : k.1 + (l.size + 3) ≠ 1 := by omega
        simpa [bagAt, h0, h1, hge] using hk
    · rintro ⟨i, hi⟩
      unfold bagAt at hi
      by_cases h0 : i.1 = 0
      · simp only [h0, ↓reduceIte] at hi; exact Or.inl (Or.inl (Or.inl hi))
      · simp only [h0, ↓reduceIte] at hi
        by_cases h1 : i.1 = 1
        · simp only [h1, ↓reduceIte] at hi; exact Or.inl (Or.inl (Or.inr hi))
        · simp only [h1, ↓reduceIte] at hi
          by_cases hlt : i.1 < l.size + 3
          · simp only [hlt, ↓reduceDIte] at hi
            exact Or.inl (Or.inr (ihl.mpr ⟨_, hi⟩))
          · simp only [hlt, ↓reduceDIte] at hi
            exact Or.inr (ihr.mpr ⟨_, hi⟩)

/-- Every bag in `bt` has cardinality at most `k` — helper for `unary`. -/
theorem card_bagAt_unary_le {r s : Finset V} {c : BagTree V} {k : ℕ}
    (hr : r.card ≤ k) (hs : s.card ≤ k) (hc : ∀ j, (c.bagAt j).card ≤ k)
    (i : Fin ((BagTree.unary r s c).size + 1)) :
    ((BagTree.unary r s c).bagAt i).card ≤ k := by
  unfold bagAt
  split_ifs
  · exact hr
  · exact hs
  · exact hc _

/-- Every bag in `bt` has cardinality at most `k` — helper for `binary`. -/
theorem card_bagAt_binary_le {r s : Finset V} {l r' : BagTree V} {k : ℕ}
    (hr : r.card ≤ k) (hs : s.card ≤ k)
    (hl : ∀ j, (l.bagAt j).card ≤ k) (hr' : ∀ j, (r'.bagAt j).card ≤ k)
    (i : Fin ((BagTree.binary r s l r').size + 1)) :
    ((BagTree.binary r s l r').bagAt i).card ≤ k := by
  unfold bagAt
  split_ifs
  · exact hr
  · exact hs
  · exact hl _
  · exact hr' _

/-- Lifting an edge witness from `c` into `unary r s c`. -/
theorem exists_bagAt_unary_of_child {r s : Finset V} {c : BagTree V} {u w : V}
    (h : ∃ j, u ∈ c.bagAt j ∧ w ∈ c.bagAt j) :
    ∃ i, u ∈ (BagTree.unary r s c).bagAt i ∧ w ∈ (BagTree.unary r s c).bagAt i := by
  obtain ⟨j, hu, hw⟩ := h
  refine ⟨⟨j.1 + 2, by have := j.2; simp only [size]; omega⟩, ?_, ?_⟩
  · simpa [bagAt] using hu
  · simpa [bagAt] using hw

/-- Lifting an edge witness from `s` into `unary r s c`. -/
theorem exists_bagAt_unary_of_sBag {r s : Finset V} {c : BagTree V} {u w : V}
    (hu : u ∈ s) (hw : w ∈ s) :
    ∃ i, u ∈ (BagTree.unary r s c).bagAt i ∧ w ∈ (BagTree.unary r s c).bagAt i :=
  ⟨⟨1, by simp [size]⟩, hu, hw⟩

/-- Lifting an edge witness from `l` into `binary r s l r'`. -/
theorem exists_bagAt_binary_of_left {r s : Finset V} {l r' : BagTree V} {u w : V}
    (h : ∃ j, u ∈ l.bagAt j ∧ w ∈ l.bagAt j) :
    ∃ i, u ∈ (BagTree.binary r s l r').bagAt i ∧ w ∈ (BagTree.binary r s l r').bagAt i := by
  obtain ⟨j, hu, hw⟩ := h
  have hlt : j.1 + 2 < l.size + 3 := by have := j.2; omega
  refine ⟨⟨j.1 + 2, by have := j.2; simp only [size]; omega⟩, ?_, ?_⟩
  · simpa [bagAt, hlt] using hu
  · simpa [bagAt, hlt] using hw

/-- Lifting an edge witness from `r'` into `binary r s l r'`. -/
theorem exists_bagAt_binary_of_right {r s : Finset V} {l r' : BagTree V} {u w : V}
    (h : ∃ j, u ∈ r'.bagAt j ∧ w ∈ r'.bagAt j) :
    ∃ i, u ∈ (BagTree.binary r s l r').bagAt i ∧ w ∈ (BagTree.binary r s l r').bagAt i := by
  obtain ⟨j, hu, hw⟩ := h
  have hge : ¬ j.1 + (l.size + 3) < l.size + 3 := by omega
  have h0 : j.1 + (l.size + 3) ≠ 0 := by omega
  have h1 : j.1 + (l.size + 3) ≠ 1 := by omega
  refine ⟨⟨j.1 + (l.size + 3), by have := j.2; simp only [size]; omega⟩, ?_, ?_⟩
  · simpa [bagAt, h0, h1, hge] using hu
  · simpa [bagAt, h0, h1, hge] using hw

/-! ### Local Coherence Invariant and `top_unique` -/

/-- Local separator invariant on a `BagTree V` guaranteeing that every vertex has a unique topmost
node (`RootedTreeDecomposition.top_unique`). -/
inductive IsCoherent [DecidableEq V] : BagTree V → Prop
  | leaf (rBag : Finset V) : IsCoherent (.leaf rBag)
  | unary {rBag sBag : Finset V} {c : BagTree V}
      (hc : IsCoherent c)
      (hrs : rBag ⊆ sBag)
      (hsc : ∀ v, v ∈ sBag → v ∈ c.allVerts → v ∈ c.rootBag) :
      IsCoherent (.unary rBag sBag c)
  | binary {rBag sBag : Finset V} {l r : BagTree V}
      (hl : IsCoherent l)
      (hr : IsCoherent r)
      (hrs : rBag ⊆ sBag)
      (hlr : ∀ v, v ∈ l.allVerts → v ∈ r.allVerts → v ∈ sBag)
      (hsl : ∀ v, v ∈ sBag → v ∈ l.allVerts → v ∈ l.rootBag)
      (hsr : ∀ v, v ∈ sBag → v ∈ r.allVerts → v ∈ r.rootBag) :
      IsCoherent (.binary rBag sBag l r)

/-- A topmost-node witness in a sub-tree `c` cannot coexist with `v ∈ c.rootBag` at a non-root
index, and cannot occur at `0` when the parent bag `s` contains `v`. -/
private theorem not_top_in_child_of_mem_sBag [DecidableEq V] {c : BagTree V} {v : V}
    (htop_c : ∀ (a b : Fin (c.size + 1)),
      v ∈ c.bagAt a → (a = 0 ∨ v ∉ c.bagAt (c.parentAt a)) →
      v ∈ c.bagAt b → (b = 0 ∨ v ∉ c.bagAt (c.parentAt b)) → a = b)
    {s : Finset V} (hsc : ∀ u, u ∈ s → u ∈ c.allVerts → u ∈ c.rootBag)
    (hvs : v ∈ s) (k : Fin (c.size + 1)) (hk_mem : v ∈ c.bagAt k)
    (hk_top : (k = 0 ∧ v ∉ s) ∨ (k ≠ 0 ∧ v ∉ c.bagAt (c.parentAt k))) : False := by
  have hv_all : v ∈ c.allVerts := c.mem_allVerts_iff.mpr ⟨k, hk_mem⟩
  have hv_root : v ∈ c.bagAt 0 := by rw [c.bagAt_zero]; exact hsc v hvs hv_all
  rcases hk_top with ⟨_, hns⟩ | ⟨hk0, hnp⟩
  · exact hns hvs
  · exact hk0 (htop_c k 0 hk_mem (Or.inr hnp) hv_root (Or.inl rfl))

/-- Uniqueness of topmost nodes for every coherent `BagTree`. -/
theorem IsCoherent.top_unique [DecidableEq V] {bt : BagTree V} (hcoh : bt.IsCoherent)
    (v : V) (i j : Fin (bt.size + 1))
    (hi : v ∈ bt.bagAt i) (htopi : i = 0 ∨ v ∉ bt.bagAt (bt.parentAt i))
    (hj : v ∈ bt.bagAt j) (htopj : j = 0 ∨ v ∉ bt.bagAt (bt.parentAt j)) : i = j := by
  induction hcoh with
  | leaf _ => exact Fin.ext (by have := i.2; have := j.2; simp only [size] at *; omega)
  | @unary r s c hc hrs hsc ih =>
    have hchild_top : ∀ (idx : Fin ((BagTree.unary r s c).size + 1)),
        2 ≤ idx.1 →
        v ∈ (BagTree.unary r s c).bagAt idx →
        (idx = 0 ∨ v ∉ (BagTree.unary r s c).bagAt ((BagTree.unary r s c).parentAt idx)) →
        let k : Fin (c.size + 1) := ⟨idx.1 - 2, by have := idx.2; simp only [size] at this; omega⟩
        v ∈ c.bagAt k ∧ ((k = 0 ∧ v ∉ s) ∨ (k ≠ 0 ∧ v ∉ c.bagAt (c.parentAt k))) := by
      intro idx h2 hmem htop
      have h0 : idx.1 ≠ 0 := by omega
      have h1 : idx.1 ≠ 1 := by omega
      have hne0 : idx ≠ 0 := fun h ↦ h0 (congrArg Fin.val h)
      have hnp : v ∉ (BagTree.unary r s c).bagAt ((BagTree.unary r s c).parentAt idx) :=
        htop.resolve_left hne0
      have hmem' : v ∈ c.bagAt ⟨idx.1 - 2, by have := idx.2; simp only [size] at this; omega⟩ := by
        simpa [bagAt, h0, h1] using hmem
      refine ⟨hmem', ?_⟩
      by_cases heq2 : idx.1 = 2
      · left
        refine ⟨Fin.ext (by simp [heq2]), ?_⟩
        simpa [parentAt, bagAt, h0, h1, heq2] using hnp
      · right
        refine ⟨fun h ↦ heq2 (by have := congrArg Fin.val h; dsimp at this; omega), ?_⟩
        simpa [parentAt, bagAt, h0, h1, heq2] using hnp
    have h01 : ∀ (idx : Fin ((BagTree.unary r s c).size + 1)),
        v ∈ (BagTree.unary r s c).bagAt idx →
        (idx = 0 ∨ v ∉ (BagTree.unary r s c).bagAt ((BagTree.unary r s c).parentAt idx)) →
        (v ∈ r → idx = 0) ∧ (v ∉ r → v ∈ s → idx = ⟨1, by simp [size]⟩) ∧
        (v ∉ s → 2 ≤ idx.1) := by
      intro idx hmem htop
      refine ⟨?_, ?_, ?_⟩
      · intro hvr
        have hvs : v ∈ s := hrs hvr
        by_cases h0 : idx.1 = 0
        · exact Fin.ext h0
        · by_cases h1 : idx.1 = 1
          · exfalso
            have hne0 : idx ≠ 0 := fun h ↦ h0 (congrArg Fin.val h)
            have hnp := htop.resolve_left hne0
            have hpar_eq :
                (BagTree.unary r s c).bagAt ((BagTree.unary r s c).parentAt idx) = r := by
              simp [parentAt, bagAt, h1]
            rw [hpar_eq] at hnp
            exact hnp hvr
          · exfalso
            have ⟨hk_mem, hk_top⟩ := hchild_top idx (by omega) hmem htop
            exact not_top_in_child_of_mem_sBag ih hsc hvs _ hk_mem hk_top
      · intro hnr hvs
        by_cases h0 : idx.1 = 0
        · exfalso; exact hnr (by simpa [bagAt, h0] using hmem)
        · by_cases h1 : idx.1 = 1
          · exact Fin.ext h1
          · exfalso
            have ⟨hk_mem, hk_top⟩ := hchild_top idx (by omega) hmem htop
            exact not_top_in_child_of_mem_sBag ih hsc hvs _ hk_mem hk_top
      · intro hns
        by_contra hlt2
        have hnr : v ∉ r := fun h ↦ hns (hrs h)
        by_cases h0 : idx.1 = 0
        · exact hnr (by simpa [bagAt, h0] using hmem)
        · have h1 : idx.1 = 1 := by omega
          exact hns (by simpa [bagAt, h0, h1] using hmem)
    by_cases hvr : v ∈ r
    · exact ((h01 i hi htopi).1 hvr).trans ((h01 j hj htopj).1 hvr).symm
    · by_cases hvs : v ∈ s
      · exact ((h01 i hi htopi).2.1 hvr hvs).trans ((h01 j hj htopj).2.1 hvr hvs).symm
      · have hi2 := (h01 i hi htopi).2.2 hvs
        have hj2 := (h01 j hj htopj).2.2 hvs
        obtain ⟨hi_mem, hi_top⟩ := hchild_top i hi2 hi htopi
        obtain ⟨hj_mem, hj_top⟩ := hchild_top j hj2 hj htopj
        have heq := ih _ _ hi_mem (hi_top.imp And.left And.right) hj_mem
          (hj_top.imp And.left And.right)
        exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
  | @binary r s l r' hl hr hrs hlr hsl hsr ihl ihr =>
    have hleft_top : ∀ (idx : Fin ((BagTree.binary r s l r').size + 1)),
        2 ≤ idx.1 → (hlt : idx.1 < l.size + 3) →
        v ∈ (BagTree.binary r s l r').bagAt idx →
        (idx = 0 ∨ v ∉ (BagTree.binary r s l r').bagAt ((BagTree.binary r s l r').parentAt idx)) →
        let k : Fin (l.size + 1) := ⟨idx.1 - 2, by omega⟩
        v ∈ l.bagAt k ∧ ((k = 0 ∧ v ∉ s) ∨ (k ≠ 0 ∧ v ∉ l.bagAt (l.parentAt k))) := by
      intro idx h2 hlt hmem htop
      have h0 : idx.1 ≠ 0 := by omega
      have h1 : idx.1 ≠ 1 := by omega
      have hne0 : idx ≠ 0 := fun h ↦ h0 (congrArg Fin.val h)
      have hnp := htop.resolve_left hne0
      have hmem' : v ∈ l.bagAt ⟨idx.1 - 2, by omega⟩ := by
        simpa [bagAt, h0, h1, hlt] using hmem
      refine ⟨hmem', ?_⟩
      by_cases heq2 : idx.1 = 2
      · left
        refine ⟨Fin.ext (by simp [heq2]), ?_⟩
        simpa [parentAt, bagAt, h0, h1, heq2] using hnp
      · right
        refine ⟨fun h ↦ heq2 (by have := congrArg Fin.val h; dsimp at this; omega), ?_⟩
        have hp_lt : (l.parentAt ⟨idx.1 - 2, by omega⟩).1 + 2 < l.size + 3 := by
          have := (l.parentAt ⟨idx.1 - 2, by omega⟩).2; omega
        simpa [parentAt, bagAt, h0, h1, heq2, hlt, hp_lt] using hnp
    have hright_top : ∀ (idx : Fin ((BagTree.binary r s l r').size + 1)),
        l.size + 3 ≤ idx.1 →
        v ∈ (BagTree.binary r s l r').bagAt idx →
        (idx = 0 ∨ v ∉ (BagTree.binary r s l r').bagAt ((BagTree.binary r s l r').parentAt idx)) →
        let k : Fin (r'.size + 1) :=
          ⟨idx.1 - (l.size + 3), by have := idx.2; simp only [size] at this; omega⟩
        v ∈ r'.bagAt k ∧ ((k = 0 ∧ v ∉ s) ∨ (k ≠ 0 ∧ v ∉ r'.bagAt (r'.parentAt k))) := by
      intro idx hge hmem htop
      have h0 : idx.1 ≠ 0 := by omega
      have h1 : idx.1 ≠ 1 := by omega
      have h2 : idx.1 ≠ 2 := by omega
      have hlt : ¬ idx.1 < l.size + 3 := by omega
      have hne0 : idx ≠ 0 := fun h ↦ h0 (congrArg Fin.val h)
      have hnp := htop.resolve_left hne0
      have hmem' : v ∈ r'.bagAt ⟨idx.1 - (l.size + 3), by
          have := idx.2; simp only [size] at this; omega⟩ := by
        simpa [bagAt, h0, h1, hlt] using hmem
      refine ⟨hmem', ?_⟩
      by_cases heq3 : idx.1 = l.size + 3
      · left
        refine ⟨Fin.ext (by simp [heq3]), ?_⟩
        simpa [parentAt, bagAt, h0, h1, h2, hlt, heq3] using hnp
      · right
        refine ⟨fun h ↦ heq3 (by have := congrArg Fin.val h; dsimp at this; omega), ?_⟩
        have hp0 : (r'.parentAt ⟨idx.1 - (l.size + 3), by
            have := idx.2; simp only [size] at this; omega⟩).1 + (l.size + 3) ≠ 0 := by omega
        have hp1 : (r'.parentAt ⟨idx.1 - (l.size + 3), by
            have := idx.2; simp only [size] at this; omega⟩).1 + (l.size + 3) ≠ 1 := by omega
        have hplt : ¬ (r'.parentAt ⟨idx.1 - (l.size + 3), by
            have := idx.2; simp only [size] at this; omega⟩).1 + (l.size + 3) < l.size + 3 := by
          omega
        simpa [parentAt, bagAt, h0, h1, h2, hlt, heq3, hp0, hp1, hplt] using hnp
    have h01 : ∀ (idx : Fin ((BagTree.binary r s l r').size + 1)),
        v ∈ (BagTree.binary r s l r').bagAt idx →
        (idx = 0 ∨ v ∉ (BagTree.binary r s l r').bagAt ((BagTree.binary r s l r').parentAt idx)) →
        (v ∈ r → idx = 0) ∧ (v ∉ r → v ∈ s → idx = ⟨1, by simp [size]⟩) ∧
        (v ∉ s → 2 ≤ idx.1) := by
      intro idx hmem htop
      refine ⟨?_, ?_, ?_⟩
      · intro hvr
        have hvs : v ∈ s := hrs hvr
        by_cases h0 : idx.1 = 0
        · exact Fin.ext h0
        · by_cases h1 : idx.1 = 1
          · exfalso
            have hne0 : idx ≠ 0 := fun h ↦ h0 (congrArg Fin.val h)
            have hnp := htop.resolve_left hne0
            have hpar_eq : (BagTree.binary r s l r').bagAt
                ((BagTree.binary r s l r').parentAt idx) = r := by
              simp [parentAt, bagAt, h1]
            rw [hpar_eq] at hnp
            exact hnp hvr
          · exfalso
            by_cases hlt : idx.1 < l.size + 3
            · obtain ⟨hk_mem, hk_top⟩ := hleft_top idx (by omega) hlt hmem htop
              exact not_top_in_child_of_mem_sBag ihl hsl hvs _ hk_mem hk_top
            · obtain ⟨hk_mem, hk_top⟩ := hright_top idx (by omega) hmem htop
              exact not_top_in_child_of_mem_sBag ihr hsr hvs _ hk_mem hk_top
      · intro hnr hvs
        by_cases h0 : idx.1 = 0
        · exfalso; exact hnr (by simpa [bagAt, h0] using hmem)
        · by_cases h1 : idx.1 = 1
          · exact Fin.ext h1
          · exfalso
            by_cases hlt : idx.1 < l.size + 3
            · obtain ⟨hk_mem, hk_top⟩ := hleft_top idx (by omega) hlt hmem htop
              exact not_top_in_child_of_mem_sBag ihl hsl hvs _ hk_mem hk_top
            · obtain ⟨hk_mem, hk_top⟩ := hright_top idx (by omega) hmem htop
              exact not_top_in_child_of_mem_sBag ihr hsr hvs _ hk_mem hk_top
      · intro hns
        by_contra hlt2
        have hnr : v ∉ r := fun h ↦ hns (hrs h)
        by_cases h0 : idx.1 = 0
        · exact hnr (by simpa [bagAt, h0] using hmem)
        · have h1 : idx.1 = 1 := by omega
          exact hns (by simpa [bagAt, h0, h1] using hmem)
    by_cases hvr : v ∈ r
    · exact ((h01 i hi htopi).1 hvr).trans ((h01 j hj htopj).1 hvr).symm
    · by_cases hvs : v ∈ s
      · exact ((h01 i hi htopi).2.1 hvr hvs).trans ((h01 j hj htopj).2.1 hvr hvs).symm
      · have hi2 := (h01 i hi htopi).2.2 hvs
        have hj2 := (h01 j hj htopj).2.2 hvs
        by_cases hiL : i.1 < l.size + 3 <;> by_cases hjL : j.1 < l.size + 3
        · obtain ⟨hi_mem, hi_top⟩ := hleft_top i hi2 hiL hi htopi
          obtain ⟨hj_mem, hj_top⟩ := hleft_top j hj2 hjL hj htopj
          have heq := ihl _ _ hi_mem (hi_top.imp And.left And.right) hj_mem
            (hj_top.imp And.left And.right)
          exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        · exfalso
          obtain ⟨hi_mem, _⟩ := hleft_top i hi2 hiL hi htopi
          obtain ⟨hj_mem, _⟩ := hright_top j (by omega) hj htopj
          exact hvs (hlr v (l.mem_allVerts_iff.mpr ⟨_, hi_mem⟩)
            (r'.mem_allVerts_iff.mpr ⟨_, hj_mem⟩))
        · exfalso
          obtain ⟨hi_mem, _⟩ := hright_top i (by omega) hi htopi
          obtain ⟨hj_mem, _⟩ := hleft_top j hj2 hjL hj htopj
          exact hvs (hlr v (l.mem_allVerts_iff.mpr ⟨_, hj_mem⟩)
            (r'.mem_allVerts_iff.mpr ⟨_, hi_mem⟩))
        · obtain ⟨hi_mem, hi_top⟩ := hright_top i (by omega) hi htopi
          obtain ⟨hj_mem, hj_top⟩ := hright_top j (by omega) hj htopj
          have heq := ihr _ _ hi_mem (hi_top.imp And.left And.right) hj_mem
            (hj_top.imp And.left And.right)
          exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)

/-! ### Conversion to `SimpleGraph.RootedTreeDecomposition` -/

/-- Restrict a finite bag `B : Finset V` whose elements lie in `S : Set V` to `Finset S`,
preserving cardinality and membership. -/
def restrictBag {S : Set V} (B : Finset V) (hB : ∀ v ∈ B, v ∈ S) : Finset S :=
  B.attach.map
    ⟨fun x ↦ ⟨x.1, hB x.1 x.2⟩,
     fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩

theorem mem_restrictBag_iff {S : Set V} {B : Finset V} {hB : ∀ v ∈ B, v ∈ S} {x : S} :
    x ∈ restrictBag B hB ↔ x.1 ∈ B := by
  simp only [restrictBag, Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨a, ha⟩, hax⟩
    have : a = x.1 := congrArg Subtype.val hax
    exact this ▸ ha
  · intro hx
    exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩

theorem card_restrictBag {S : Set V} (B : Finset V) (hB : ∀ v ∈ B, v ∈ S) :
    (restrictBag B hB).card = B.card := by
  simp [restrictBag]

/-- Convert a coherent `BagTree V` covering all vertices and edges of `G : SimpleGraph V` into a
`G.RootedTreeDecomposition bt.size`. -/
def toRootedTreeDecomposition [DecidableEq V] (bt : BagTree V) (G : SimpleGraph V)
    (hcoh : bt.IsCoherent)
    (hverts : ∀ v : V, v ∈ bt.allVerts)
    (hedges : ∀ ⦃u w : V⦄, G.Adj u w → ∃ i, u ∈ bt.bagAt i ∧ w ∈ bt.bagAt i) :
    G.RootedTreeDecomposition bt.size where
  parent := bt.parentAt
  parent_zero := bt.parentAt_zero
  parent_lt := bt.parentAt_lt
  bag := bt.bagAt
  exists_mem_bag v := bt.mem_allVerts_iff.mp (hverts v)
  exists_adj_mem_bag _ _ hadj := hedges hadj
  top_unique := hcoh.top_unique

theorem toRootedTreeDecomposition_bag [DecidableEq V] (bt : BagTree V) (G : SimpleGraph V)
    (hcoh : bt.IsCoherent) (hverts : ∀ v : V, v ∈ bt.allVerts)
    (hedges : ∀ ⦃u w : V⦄, G.Adj u w → ∃ i, u ∈ bt.bagAt i ∧ w ∈ bt.bagAt i)
    (i : Fin (bt.size + 1)) :
    (bt.toRootedTreeDecomposition G hcoh hverts hedges).bag i = bt.bagAt i := by
  rfl

theorem toRootedTreeDecomposition_width_le_iff [DecidableEq V] (bt : BagTree V) (G : SimpleGraph V)
    (hcoh : bt.IsCoherent) (hverts : ∀ v : V, v ∈ bt.allVerts)
    (hedges : ∀ ⦃u w : V⦄, G.Adj u w → ∃ i, u ∈ bt.bagAt i ∧ w ∈ bt.bagAt i) {k : ℕ} :
    (bt.toRootedTreeDecomposition G hcoh hverts hedges).toTreeDecomposition.width ≤ k ↔
      ∀ i, (bt.bagAt i).card ≤ k + 1 := by
  rw [TreeDecomposition.width_le_iff]
  simp only [RootedTreeDecomposition.toTreeDecomposition_bag, toRootedTreeDecomposition_bag]

/-- Convert a coherent `BagTree V` whose vertices coincide with a subgraph `S : G.Subgraph` and
whose bags cover every edge of `S` into an `S.coe.RootedTreeDecomposition bt.size`. -/
def toSubgraphRootedTreeDecomposition [DecidableEq V] (bt : BagTree V) {G : SimpleGraph V}
    (S : G.Subgraph) (hcoh : bt.IsCoherent)
    (hverts : ∀ v : V, v ∈ bt.allVerts ↔ v ∈ S.verts)
    (hedges : ∀ ⦃u w : V⦄, S.Adj u w → ∃ i, u ∈ bt.bagAt i ∧ w ∈ bt.bagAt i) :
    S.coe.RootedTreeDecomposition bt.size where
  parent := bt.parentAt
  parent_zero := bt.parentAt_zero
  parent_lt := bt.parentAt_lt
  bag i := restrictBag (bt.bagAt i) (fun v hv ↦ (hverts v).mp (bt.mem_allVerts_iff.mpr ⟨i, hv⟩))
  exists_mem_bag v := by
    obtain ⟨i, hi⟩ := bt.mem_allVerts_iff.mp ((hverts v.1).mpr v.2)
    exact ⟨i, mem_restrictBag_iff.mpr hi⟩
  exists_adj_mem_bag u w hadj := by
    obtain ⟨i, hu, hw⟩ := hedges hadj
    exact ⟨i, mem_restrictBag_iff.mpr hu, mem_restrictBag_iff.mpr hw⟩
  top_unique v i j hi htopi hj htopj := by
    rw [mem_restrictBag_iff] at hi hj
    have htopi' : i = 0 ∨ v.1 ∉ bt.bagAt (bt.parentAt i) :=
      htopi.imp id (fun h hmem ↦ h (mem_restrictBag_iff.mpr hmem))
    have htopj' : j = 0 ∨ v.1 ∉ bt.bagAt (bt.parentAt j) :=
      htopj.imp id (fun h hmem ↦ h (mem_restrictBag_iff.mpr hmem))
    exact hcoh.top_unique v.1 i j hi htopi' hj htopj'

theorem card_bag_toSubgraphRootedTreeDecomposition [DecidableEq V] (bt : BagTree V)
    {G : SimpleGraph V} (S : G.Subgraph) (hcoh : bt.IsCoherent)
    (hverts : ∀ v : V, v ∈ bt.allVerts ↔ v ∈ S.verts)
    (hedges : ∀ ⦃u w : V⦄, S.Adj u w → ∃ i, u ∈ bt.bagAt i ∧ w ∈ bt.bagAt i)
    (i : Fin (bt.size + 1)) :
    ((bt.toSubgraphRootedTreeDecomposition S hcoh hverts hedges).bag i).card = (bt.bagAt i).card :=
  by
    dsimp only [toSubgraphRootedTreeDecomposition]
    exact card_restrictBag _ _

theorem toSubgraphRootedTreeDecomposition_width_le_iff [DecidableEq V] (bt : BagTree V)
    {G : SimpleGraph V} (S : G.Subgraph) (hcoh : bt.IsCoherent)
    (hverts : ∀ v : V, v ∈ bt.allVerts ↔ v ∈ S.verts)
    (hedges : ∀ ⦃u w : V⦄, S.Adj u w → ∃ i, u ∈ bt.bagAt i ∧ w ∈ bt.bagAt i) {k : ℕ} :
    (bt.toSubgraphRootedTreeDecomposition S hcoh hverts hedges).toTreeDecomposition.width ≤ k ↔
      ∀ i, (bt.bagAt i).card ≤ k + 1 := by
  rw [TreeDecomposition.width_le_iff]
  simp only [RootedTreeDecomposition.toTreeDecomposition_bag,
    card_bag_toSubgraphRootedTreeDecomposition]

theorem toSubgraphRootedTreeDecomposition_width_leaf [DecidableEq V] (B : Finset V)
    {G : SimpleGraph V} (S : G.Subgraph) (hcoh : (BagTree.leaf B).IsCoherent)
    (hverts : ∀ v : V, v ∈ (BagTree.leaf B).allVerts ↔ v ∈ S.verts)
    (hedges : ∀ ⦃u w : V⦄, S.Adj u w → ∃ i, u ∈ (BagTree.leaf B).bagAt i ∧
      w ∈ (BagTree.leaf B).bagAt i) :
    ((BagTree.leaf B).toSubgraphRootedTreeDecomposition
      S hcoh hverts hedges).toTreeDecomposition.width = B.card - 1 := by
  apply le_antisymm
  · rw [toSubgraphRootedTreeDecomposition_width_le_iff]
    intro _
    change B.card ≤ B.card - 1 + 1
    omega
  · rcases Nat.eq_zero_or_pos B.card with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · apply TreeDecomposition.le_width_of_le_card (t := 0)
      rw [RootedTreeDecomposition.toTreeDecomposition_bag,
        card_bag_toSubgraphRootedTreeDecomposition]
      change B.card - 1 + 1 ≤ B.card
      omega

end BagTree

end Papers.arxiv_2506_02346
