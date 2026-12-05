module

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.Graphing.BalancedOrientation
public import PaperLib.Combinatorics.Graphing.Schreier
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2512_17071.BoundarySurgery

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Cross-Surgery Edge Swapping and Connectivity Invariance

Formalizes the 2-edge cross-swap primitives and iterated connectivity-merging surgeries of
Kun–Tóth (`arXiv:2512.17071`, Section 4, `Graphings_with_few_circulations.tex:442-451`):
1. Single 2-edge cross-swap `edgeSwapGraph H a b a' b'` replacing `{a, b}` and `{a', b'}` by
   `{a, b'}` and `{a', b}`: invariance of vertex degrees, finite circulations (`edgeSwapFlow`),
   balanced orientations, `d`-label Schreier decorations, proper edge colorings
   (`edgeSwapColoring`), bipartiteness (`IsBipartiteWith`), graph homomorphisms (`edgeSwapHom`),
   edge-preimage cardinalities (`edgePreimage`), and potential gradient bounds.
2. Iterated vertex-disjoint cross-swaps `iterEdgeSwapGraph H swaps`: inductive lifting of all
   combinatorial, flow, homomorphism, and potential bounds, together with the component-merging
   connectivity lemma (`iterEdgeSwapGraph_componentGraph_reachable`, `iterEdgeSwapGraph_connected`).

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

section SingleEdgeSwap

/-- Adjacency relation obtained from `H` by removing `s(a, b)`, `s(a', b')` and inserting
`s(a, b')`, `s(a', b)`. -/
@[expose] def edgeSwapAdj {V : Type*} (H : SimpleGraph V) (a b a' b' x y : V) : Prop :=
  (H.Adj x y ∧ s(x, y) ≠ s(a, b) ∧ s(x, y) ≠ s(a', b')) ∨
    (a ≠ b' ∧ s(x, y) = s(a, b')) ∨ (a' ≠ b ∧ s(x, y) = s(a', b))

/-- Simple graph obtained from `H` by performing a 2-edge cross-swap on `(a, b)` and `(a', b')`. -/
@[expose] def edgeSwapGraph {V : Type*} (H : SimpleGraph V) (a b a' b' : V) : SimpleGraph V where
  Adj := edgeSwapAdj H a b a' b'
  symm := ⟨fun x y h ↦ by
    rcases h with ⟨hadj, h1, h2⟩ | ⟨hne, h1⟩ | ⟨hne, h1⟩
    · exact Or.inl ⟨hadj.symm, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩
    · exact Or.inr (Or.inl ⟨hne, by rwa [Sym2.eq_swap]⟩)
    · exact Or.inr (Or.inr ⟨hne, by rwa [Sym2.eq_swap]⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hadj, _, _⟩ | ⟨hne, h1⟩ | ⟨hne, h1⟩
    · exact H.loopless.irrefl x hadj
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl⟩

@[simp, grind =] lemma edgeSwapGraph_adj {V : Type*} (H : SimpleGraph V) (a b a' b' x y : V) :
    (edgeSwapGraph H a b a' b').Adj x y ↔
      (H.Adj x y ∧ s(x, y) ≠ s(a, b) ∧ s(x, y) ≠ s(a', b')) ∨
        (a ≠ b' ∧ s(x, y) = s(a, b')) ∨ (a' ≠ b ∧ s(x, y) = s(a', b)) := Iff.rfl

instance instDecidableRelEdgeSwapGraph {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (a b a' b' : V) : DecidableRel (edgeSwapGraph H a b a' b').Adj :=
  fun x y ↦ inferInstanceAs (Decidable
    ((H.Adj x y ∧ s(x, y) ≠ s(a, b) ∧ s(x, y) ≠ s(a', b')) ∨
      (a ≠ b' ∧ s(x, y) = s(a, b')) ∨ (a' ≠ b ∧ s(x, y) = s(a', b))))

/-- Validity predicate for a 2-edge cross-swap of `(a, b)` and `(a', b')` in `H`. -/
@[expose] def IsValidEdgeSwap {V : Type*} (H : SimpleGraph V) (a b a' b' : V) : Prop :=
  a ≠ b ∧ a' ≠ b' ∧ a ≠ a' ∧ b ≠ b' ∧ a ≠ b' ∧ a' ≠ b ∧
    H.Adj a b ∧ H.Adj a' b' ∧ ¬ H.Adj a b' ∧ ¬ H.Adj a' b

lemma isValidEdgeSwap_def {V : Type*} (H : SimpleGraph V) (a b a' b' : V) :
    IsValidEdgeSwap H a b a' b' =
      (a ≠ b ∧ a' ≠ b' ∧ a ≠ a' ∧ b ≠ b' ∧ a ≠ b' ∧ a' ≠ b ∧
        H.Adj a b ∧ H.Adj a' b' ∧ ¬ H.Adj a b' ∧ ¬ H.Adj a' b) := rfl

@[simp, grind =] lemma isValidEdgeSwap_iff {V : Type*} {H : SimpleGraph V} {a b a' b' : V} :
    IsValidEdgeSwap H a b a' b' ↔
      a ≠ b ∧ a' ≠ b' ∧ a ≠ a' ∧ b ≠ b' ∧ a ≠ b' ∧ a' ≠ b ∧
        H.Adj a b ∧ H.Adj a' b' ∧ ¬ H.Adj a b' ∧ ¬ H.Adj a' b := Iff.rfl

lemma IsValidEdgeSwap.a_ne_b {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (h : IsValidEdgeSwap H a b a' b') : a ≠ b := h.1
lemma IsValidEdgeSwap.a'_ne_b' {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (h : IsValidEdgeSwap H a b a' b') : a' ≠ b' := h.2.1
lemma IsValidEdgeSwap.a_ne_a' {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (h : IsValidEdgeSwap H a b a' b') : a ≠ a' := h.2.2.1
lemma IsValidEdgeSwap.b_ne_b' {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (h : IsValidEdgeSwap H a b a' b') : b ≠ b' := h.2.2.2.1
lemma IsValidEdgeSwap.a_ne_b' {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (h : IsValidEdgeSwap H a b a' b') : a ≠ b' := h.2.2.2.2.1
lemma IsValidEdgeSwap.a'_ne_b {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (h : IsValidEdgeSwap H a b a' b') : a' ≠ b := h.2.2.2.2.2.1
lemma IsValidEdgeSwap.adj_ab {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (h : IsValidEdgeSwap H a b a' b') : H.Adj a b := h.2.2.2.2.2.2.1
lemma IsValidEdgeSwap.adj_a'b' {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (h : IsValidEdgeSwap H a b a' b') : H.Adj a' b' := h.2.2.2.2.2.2.2.1
lemma IsValidEdgeSwap.not_adj_ab' {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (h : IsValidEdgeSwap H a b a' b') : ¬ H.Adj a b' := h.2.2.2.2.2.2.2.2.1
lemma IsValidEdgeSwap.not_adj_a'b {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (h : IsValidEdgeSwap H a b a' b') : ¬ H.Adj a' b := h.2.2.2.2.2.2.2.2.2

lemma edgeSwapGraph_adj_iff {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') (x y : V) :
    (edgeSwapGraph H a b a' b').Adj x y ↔
      (H.Adj x y ∧ s(x, y) ≠ s(a, b) ∧ s(x, y) ≠ s(a', b')) ∨
        s(x, y) = s(a, b') ∨ s(x, y) = s(a', b) := by
  simp [edgeSwapGraph_adj, hval.a_ne_b', hval.a'_ne_b]

lemma edgeSwapGraph_adj_of_not_mem {V : Type*} {H : SimpleGraph V} {a b a' b' x : V}
    (hx : x ∉ ({a, b, a', b'} : Set V)) (y : V) :
    (edgeSwapGraph H a b a' b').Adj x y ↔ H.Adj x y := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  rw [edgeSwapGraph_adj]
  refine ⟨?_, fun hadj ↦ Or.inl ⟨hadj, fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rintro (⟨hadj, _, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · exact hadj
    · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl,
      _⟩ <;> [exact absurd rfl hx.1; exact absurd rfl hx.2.2.2]
    · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl,
      _⟩ <;> [exact absurd rfl hx.2.2.1; exact absurd rfl hx.2.1]
  · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hx.1 rfl; exact hx.2.1 rfl]
  · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hx.2.2.1 rfl; exact hx.2.2.2 rfl]

private lemma sym2_eq_left_ne {V : Type*} {x u v z : V} (hx : x ≠ u) (hy : x ≠ v) :
    s(x, z) ≠ s(u, v) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  exacts [hx h1, hy h1]

private lemma sym2_eq_left_false {V : Type*} {x u v z : V} (hx : x ≠ u) (hy : x ≠ v) :
    (s(x, z) = s(u, v)) ↔ False := iff_false_intro (sym2_eq_left_ne hx hy)

private lemma sym2_eq_self_iff {V : Type*} {u v z : V} (h : u ≠ v) :
    s(u, z) = s(u, v) ↔ z = v := by
  rw [Sym2.eq_iff]
  exact ⟨fun h1 ↦ h1.elim (·.2) (fun h2 ↦ absurd h2.1 h), fun hz ↦ Or.inl ⟨rfl, hz⟩⟩

private lemma sym2_eq_self_right_iff {V : Type*} {u v z : V} (h : u ≠ v) :
    s(v, z) = s(u, v) ↔ z = u := by
  rw [Sym2.eq_swap (a := u) (b := v)]; exact sym2_eq_self_iff h.symm

lemma edgeSwapGraph_adj_a {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') (y : V) :
    (edgeSwapGraph H a b a' b').Adj a y ↔ (H.Adj a y ∧ y ≠ b) ∨ y = b' := by
  rw [edgeSwapGraph_adj_iff hval]
  simp [sym2_eq_self_iff hval.a_ne_b, sym2_eq_self_iff hval.a_ne_b',
    sym2_eq_left_false hval.a_ne_a' hval.a_ne_b', sym2_eq_left_false hval.a_ne_a' hval.a_ne_b]

lemma edgeSwapGraph_adj_b {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') (y : V) :
    (edgeSwapGraph H a b a' b').Adj b y ↔ (H.Adj b y ∧ y ≠ a) ∨ y = a' := by
  rw [edgeSwapGraph_adj_iff hval]
  simp [sym2_eq_self_right_iff hval.a_ne_b, sym2_eq_self_right_iff hval.a'_ne_b,
    sym2_eq_left_false hval.a'_ne_b.symm hval.b_ne_b',
    sym2_eq_left_false hval.a_ne_b.symm hval.b_ne_b']

lemma edgeSwapGraph_adj_a' {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') (y : V) :
    (edgeSwapGraph H a b a' b').Adj a' y ↔ (H.Adj a' y ∧ y ≠ b') ∨ y = b := by
  rw [edgeSwapGraph_adj_iff hval]
  simp [sym2_eq_self_iff hval.a'_ne_b', sym2_eq_self_iff hval.a'_ne_b,
    sym2_eq_left_false hval.a_ne_a'.symm hval.a'_ne_b,
    sym2_eq_left_false hval.a_ne_a'.symm hval.a'_ne_b']

lemma edgeSwapGraph_adj_b' {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') (y : V) :
    (edgeSwapGraph H a b a' b').Adj b' y ↔ (H.Adj b' y ∧ y ≠ a') ∨ y = a := by
  rw [edgeSwapGraph_adj_iff hval]
  simp [sym2_eq_self_right_iff hval.a'_ne_b', sym2_eq_self_right_iff hval.a_ne_b',
    sym2_eq_left_false hval.a_ne_b'.symm hval.b_ne_b'.symm,
    sym2_eq_left_false hval.a'_ne_b'.symm hval.b_ne_b'.symm]

/-- Neighbor-swapping involution at vertex `x` for the cross-swap of `(a, b)` and `(a', b')`. -/
def edgeSwapNbrMap {V : Type*} [DecidableEq V] (a b a' b' x y : V) : V :=
  if x = a then (if y = b then b' else if y = b' then b else y)
  else if x = b then (if y = a then a' else if y = a' then a else y)
  else if x = a' then (if y = b' then b else if y = b then b' else y)
  else if x = b' then (if y = a' then a else if y = a then a' else y)
  else y

lemma edgeSwapNbrMap_involutive {V : Type*} [DecidableEq V] {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') (x y : V) :
    edgeSwapNbrMap a b a' b' x (edgeSwapNbrMap a b a' b' x y) = y := by
  have := hval.a_ne_b; have := hval.a'_ne_b'; have := hval.a_ne_a'
  have := hval.b_ne_b'; have := hval.a_ne_b'; have := hval.a'_ne_b
  dsimp only [edgeSwapNbrMap]; split_ifs <;> simp_all

private lemma edgeSwapNbrMap_ab {V : Type*} [DecidableEq V] (a b a' b' : V) :
    edgeSwapNbrMap a b a' b' a b = b' := by simp [edgeSwapNbrMap]

private lemma edgeSwapNbrMap_ba {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a b a' b' : V} (hval : IsValidEdgeSwap H a b a' b') :
    edgeSwapNbrMap a b a' b' b a = a' := by
  simp [edgeSwapNbrMap, hval.a_ne_b.symm]

private lemma edgeSwapNbrMap_a'b' {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a b a' b' : V} (hval : IsValidEdgeSwap H a b a' b') :
    edgeSwapNbrMap a b a' b' a' b' = b := by
  simp [edgeSwapNbrMap, hval.a_ne_a'.symm, hval.a'_ne_b]

private lemma edgeSwapNbrMap_b'a' {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a b a' b' : V} (hval : IsValidEdgeSwap H a b a' b') :
    edgeSwapNbrMap a b a' b' b' a' = a := by
  simp [edgeSwapNbrMap, hval.a_ne_b'.symm, hval.b_ne_b'.symm, hval.a'_ne_b'.symm]

private lemma edgeSwapNbrMap_eq_self {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a b a' b' x y : V} (hval : IsValidEdgeSwap H a b a' b') (hadj : H.Adj x y)
    (h1 : ¬(x = a ∧ y = b)) (h2 : ¬(x = b ∧ y = a))
    (h3 : ¬(x = a' ∧ y = b')) (h4 : ¬(x = b' ∧ y = a')) :
    edgeSwapNbrMap a b a' b' x y = y := by
  have hnot_ba' : ¬H.Adj b a' := fun h' ↦ hval.not_adj_a'b h'.symm
  have hnot_b'a : ¬H.Adj b' a := fun h' ↦ hval.not_adj_ab' h'.symm
  dsimp only [edgeSwapNbrMap]
  split_ifs <;> subst_vars <;>
    first | exact absurd hadj hval.not_adj_ab' | exact absurd hadj hval.not_adj_a'b |
      exact absurd hadj hnot_ba' | exact absurd hadj hnot_b'a |
      exact absurd ⟨rfl, rfl⟩ h1 | exact absurd ⟨rfl, rfl⟩ h2 |
      exact absurd ⟨rfl, rfl⟩ h3 | exact absurd ⟨rfl, rfl⟩ h4 | rfl

lemma edgeSwapGraph_adj_edgeSwapNbrMap_iff {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a b a' b' : V} (hval : IsValidEdgeSwap H a b a' b') (x y : V) :
    (edgeSwapGraph H a b a' b').Adj x (edgeSwapNbrMap a b a' b' x y) ↔ H.Adj x y := by
  dsimp only [edgeSwapNbrMap]
  by_cases hxa : x = a
  · subst hxa; rw [ite_eq_left rfl, edgeSwapGraph_adj_a hval]; split_ifs with hyb hyb'
    · subst hyb; exact iff_of_true (Or.inr rfl) hval.adj_ab
    · subst hyb'
      exact iff_of_false (by rintro (⟨_, h⟩ | h); exacts [h rfl, hval.b_ne_b' h]) hval.not_adj_ab'
    · simp [hyb, hyb']
  · rw [ite_eq_right hxa]; by_cases hxb : x = b
    · subst hxb; rw [ite_eq_left rfl, edgeSwapGraph_adj_b hval]; split_ifs with hya hya'
      · subst hya; exact iff_of_true (Or.inr rfl) hval.adj_ab.symm
      · subst hya'
        exact iff_of_false (by rintro (⟨_, h⟩ | h); exacts [h rfl, hval.a_ne_a' h])
          (fun h ↦ hval.not_adj_a'b h.symm)
      · simp [hya, hya']
    · rw [ite_eq_right hxb]; by_cases hxa' : x = a'
      · subst hxa'; rw [ite_eq_left rfl, edgeSwapGraph_adj_a' hval]; split_ifs with hyb' hyb
        · subst hyb'; exact iff_of_true (Or.inr rfl) hval.adj_a'b'
        · subst hyb
          exact iff_of_false (by rintro (⟨_, h⟩ | h); exacts [h rfl, hval.b_ne_b' h.symm])
            hval.not_adj_a'b
        · simp [hyb', hyb]
      · rw [ite_eq_right hxa']; by_cases hxb' : x = b'
        · subst hxb'; rw [ite_eq_left rfl, edgeSwapGraph_adj_b' hval]; split_ifs with hya' hya
          · subst hya'; exact iff_of_true (Or.inr rfl) hval.adj_a'b'.symm
          · subst hya
            exact iff_of_false (by rintro (⟨_, h⟩ | h); exacts [h rfl, hval.a_ne_a' h.symm])
              (fun h ↦ hval.not_adj_ab' h.symm)
          · simp [hya', hya]
        · rw [ite_eq_right hxb', edgeSwapGraph_adj_of_not_mem (by simp [hxa, hxb, hxa', hxb'])]

/-- Explicit bijection between `H.neighborSet x` and `(edgeSwapGraph H a b a' b').neighborSet x`. -/
def edgeSwapNeighborEquiv {V : Type*} [DecidableEq V] {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') (x : V) :
    H.neighborSet x ≃ (edgeSwapGraph H a b a' b').neighborSet x where
  toFun y := ⟨edgeSwapNbrMap a b a' b' x y.1,
    (edgeSwapGraph_adj_edgeSwapNbrMap_iff hval x y.1).mpr y.2⟩
  invFun y := ⟨edgeSwapNbrMap a b a' b' x y.1,
    (edgeSwapGraph_adj_edgeSwapNbrMap_iff hval x (edgeSwapNbrMap a b a' b' x y.1)).mp (by
      rw [edgeSwapNbrMap_involutive hval]; exact y.2)⟩
  left_inv y := Subtype.ext (edgeSwapNbrMap_involutive hval x y.1)
  right_inv y := Subtype.ext (edgeSwapNbrMap_involutive hval x y.1)

/-- A valid 2-edge cross-swap preserves `Set.ncard` of every vertex neighborhood. -/
theorem edgeSwapGraph_ncard_neighborSet {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') (x : V) :
    ((edgeSwapGraph H a b a' b').neighborSet x).ncard = (H.neighborSet x).ncard := by
  classical exact (Set.ncard_congr' (edgeSwapNeighborEquiv hval x)).symm

/-- A valid 2-edge cross-swap preserves the degree of every vertex `x : V`. -/
theorem edgeSwapGraph_degree {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') [H.LocallyFinite]
    [(edgeSwapGraph H a b a' b').LocallyFinite] (x : V) :
    (edgeSwapGraph H a b a' b').degree x = H.degree x := by
  rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet]
  exact edgeSwapGraph_ncard_neighborSet hval x

end SingleEdgeSwap

section SingleSwapFlowsAndColorings

/-- Edge-flow update under a 2-edge cross-swap of `(a, b)` and `(a', b')`. -/
@[expose] def edgeSwapFlow {V : Type*} [DecidableEq V] (f : V × V → ℝ) (a b a' b' : V) :
    V × V → ℝ
  | (x, y) =>
      if (x = a ∧ y = b') ∨ (x = a' ∧ y = b) then f (a, b)
      else if (x = b' ∧ y = a) ∨ (x = b ∧ y = a') then -f (a, b)
      else if (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = a' ∧ y = b') ∨ (x = b' ∧ y = a') then 0
      else f (x, y)

lemma edgeSwapFlow_def {V : Type*} [DecidableEq V] (f : V × V → ℝ) (a b a' b' x y : V) :
    edgeSwapFlow f a b a' b' (x, y) =
      if (x = a ∧ y = b') ∨ (x = a' ∧ y = b) then f (a, b)
      else if (x = b' ∧ y = a) ∨ (x = b ∧ y = a') then -f (a, b)
      else if (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = a' ∧ y = b') ∨ (x = b' ∧ y = a') then 0
      else f (x, y) := rfl

lemma edgeSwapFlow_antisymm_of_antisymm {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a b a' b' : V} (hval : IsValidEdgeSwap H a b a' b') (f : V × V → ℝ)
    (hf : ∀ u v, f (v, u) = -f (u, v)) (x y : V) :
    edgeSwapFlow f a b a' b' (y, x) = -edgeSwapFlow f a b a' b' (x, y) := by
  dsimp only [edgeSwapFlow]
  by_cases h1 : (x = a ∧ y = b') ∨ (x = a' ∧ y = b)
  · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ite_eq_right
          (by rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [hval.a_ne_b' h.symm, hval.a'_ne_b' h.symm]),
        ite_eq_left (Or.inl ⟨rfl, rfl⟩), ite_eq_left (Or.inl ⟨rfl, rfl⟩)]
    · rw [ite_eq_right
          (by rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [hval.a_ne_b h.symm, hval.a'_ne_b h.symm]),
        ite_eq_left (Or.inr ⟨rfl, rfl⟩), ite_eq_left (Or.inr ⟨rfl, rfl⟩)]
  · by_cases h2 : (x = b' ∧ y = a) ∨ (x = b ∧ y = a')
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [ite_eq_left (Or.inl ⟨rfl, rfl⟩), ite_eq_right h1, ite_eq_left (Or.inl ⟨rfl, rfl⟩),
          neg_neg]
      · rw [ite_eq_left (Or.inr ⟨rfl, rfl⟩), ite_eq_right h1, ite_eq_left (Or.inr ⟨rfl, rfl⟩),
          neg_neg]
    · by_cases h3 : (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = a' ∧ y = b') ∨ (x = b' ∧ y = a')
      · have hzero : ∀ u v,
            (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ (u = a' ∧ v = b') ∨ (u = b' ∧ v = a') →
            edgeSwapFlow f a b a' b' (u, v) = 0 := by
          intro u v huv; dsimp only [edgeSwapFlow]
          rw [ite_eq_right (by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
                rcases huv with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩
              exacts [hval.b_ne_b' h5.symm, hval.a_ne_b h4, hval.a_ne_a' h4, hval.a_ne_b' h4,
                hval.a_ne_a' h4.symm, hval.a'_ne_b h4, hval.b_ne_b' h5, hval.a'_ne_b' h4]),
            ite_eq_right (by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
                rcases huv with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩
              exacts [hval.a_ne_b' h4.symm, hval.b_ne_b' h4.symm, hval.a'_ne_b' h4.symm,
                hval.a_ne_a' h5, hval.a_ne_b h4.symm, hval.a_ne_a' h5.symm, hval.a'_ne_b h4.symm,
                hval.b_ne_b' h4]),
            ite_eq_left huv]
        have h3' : (y = a ∧ x = b) ∨ (y = b ∧ x = a) ∨
            (y = a' ∧ x = b') ∨ (y = b' ∧ x = a') := by
          rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩,
            Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))]
        exact (hzero y x h3').trans (neg_eq_zero.mpr (hzero x y h3)).symm
      · have h1' : ¬((y = a ∧ x = b') ∨ (y = a' ∧ x = b)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact h2 (by simp)
        have h2' : ¬((y = b' ∧ x = a) ∨ (y = b ∧ x = a')) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact h1 (by simp)
        have h3' : ¬((y = a ∧ x = b) ∨ (y = b ∧ x = a) ∨
            (y = a' ∧ x = b') ∨ (y = b' ∧ x = a')) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact h3 (by simp)
        rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h3',
          ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, hf x y]

lemma edgeSwapFlow_antisymm {V : Type*} [DecidableEq V] {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') (f : V × V → ℝ)
    (hf : ∀ u v, H.Adj u v → f (v, u) = -f (u, v))
    (hf0 : ∀ u v, ¬ H.Adj u v → f (u, v) = 0) (x y : V) :
    edgeSwapFlow f a b a' b' (y, x) = -edgeSwapFlow f a b a' b' (x, y) :=
  edgeSwapFlow_antisymm_of_antisymm hval f (fun u v ↦ by
    by_cases hadj : H.Adj u v
    · exact hf u v hadj
    · rw [hf0 v u (fun h ↦ hadj h.symm), hf0 u v hadj, neg_zero]) x y

lemma edgeSwapFlow_eq_zero_of_not_adj {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a b a' b' : V} (hval : IsValidEdgeSwap H a b a' b') (f : V × V → ℝ)
    (hf0 : ∀ u v, ¬ H.Adj u v → f (u, v) = 0)
    {x y : V} (hnot : ¬ (edgeSwapGraph H a b a' b').Adj x y) :
    edgeSwapFlow f a b a' b' (x, y) = 0 := by
  rw [edgeSwapGraph_adj] at hnot
  dsimp only [edgeSwapFlow]
  split_ifs with h1 h2 h3
  · exfalso; apply hnot
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨hval.a_ne_b', rfl⟩)
    · exact Or.inr (Or.inr ⟨hval.a'_ne_b, rfl⟩)
  · exfalso; apply hnot
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨hval.a_ne_b', Sym2.eq_swap⟩)
    · exact Or.inr (Or.inr ⟨hval.a'_ne_b, Sym2.eq_swap⟩)
  · rfl
  · refine hf0 x y fun hadj ↦ hnot (Or.inl ⟨hadj, fun h ↦ h3 ?_, fun h ↦ h3 ?_⟩)
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)]
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))]

lemma edgeSwapFlow_edgeSwapNbrMap {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a b a' b' : V} (hval : IsValidEdgeSwap H a b a' b') (f : V × V → ℝ)
    (hf : ∀ u v, H.Adj u v → f (v, u) = -f (u, v))
    (heq : f (a, b) = f (a', b')) {x y : V} (hadj : H.Adj x y) :
    edgeSwapFlow f a b a' b' (x, edgeSwapNbrMap a b a' b' x y) = f (x, y) := by
  have hba : f (b, a) = -f (a, b) := hf a b hval.adj_ab
  have hb'a' : f (b', a') = -f (a', b') := hf a' b' hval.adj_a'b'
  by_cases h1 : x = a ∧ y = b
  · rw [h1.1, h1.2, edgeSwapNbrMap_ab]; dsimp only [edgeSwapFlow]
    rw [ite_eq_left (Or.inl ⟨rfl, rfl⟩)]
  · by_cases h2 : x = b ∧ y = a
    · rw [h2.1, h2.2, edgeSwapNbrMap_ba hval]; dsimp only [edgeSwapFlow]
      rw [ite_eq_right
          (by rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [hval.a_ne_b h.symm, hval.a'_ne_b h.symm]),
        ite_eq_left (Or.inr ⟨rfl, rfl⟩), hba]
    · by_cases h3 : x = a' ∧ y = b'
      · rw [h3.1, h3.2, edgeSwapNbrMap_a'b' hval]; dsimp only [edgeSwapFlow]
        rw [ite_eq_left (Or.inr ⟨rfl, rfl⟩), heq]
      · by_cases h4 : x = b' ∧ y = a'
        · rw [h4.1, h4.2, edgeSwapNbrMap_b'a' hval]; dsimp only [edgeSwapFlow]
          rw [ite_eq_right
              (by rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [hval.a_ne_b' h.symm, hval.a'_ne_b' h.symm]),
            ite_eq_left (Or.inl ⟨rfl, rfl⟩), hb'a', heq]
        · rw [edgeSwapNbrMap_eq_self hval hadj h1 h2 h3 h4]; dsimp only [edgeSwapFlow]
          rw [ite_eq_right (by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              exacts [hval.not_adj_ab' hadj, hval.not_adj_a'b hadj]),
            ite_eq_right (by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              exacts [hval.not_adj_ab' hadj.symm, hval.not_adj_a'b hadj.symm]),
            ite_eq_right (by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              exacts [h1 ⟨rfl, rfl⟩, h2 ⟨rfl, rfl⟩, h3 ⟨rfl, rfl⟩, h4 ⟨rfl, rfl⟩])]

theorem abs_edgeSwapFlow_le {V : Type*} [DecidableEq V] {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') {f : V × V → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ u v, H.Adj u v → |f (u, v)| ≤ M)
    (hf0 : ∀ u v, ¬ H.Adj u v → f (u, v) = 0) (e : V × V) :
    |edgeSwapFlow f a b a' b' e| ≤ M := by
  rcases e with ⟨x, y⟩; dsimp only [edgeSwapFlow]; split_ifs
  · exact hf a b hval.adj_ab
  · rw [abs_neg]; exact hf a b hval.adj_ab
  · simpa using hM
  · by_cases hadj : H.Adj x y
    · exact hf x y hadj
    · rw [hf0 x y hadj, abs_zero]; exact hM

theorem edgeSwapFlow_denom {V : Type*} [DecidableEq V] {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') {f : V × V → ℝ} {D : ℝ}
    (hD : ∀ u v, H.Adj u v → ∃ z : ℤ, f (u, v) = (z : ℝ) / D)
    (hf0 : ∀ u v, ¬ H.Adj u v → f (u, v) = 0) (e : V × V) :
    ∃ z : ℤ, edgeSwapFlow f a b a' b' e = (z : ℝ) / D := by
  rcases e with ⟨x, y⟩; dsimp only [edgeSwapFlow]; split_ifs
  · exact hD a b hval.adj_ab
  · obtain ⟨z, hz⟩ := hD a b hval.adj_ab; exact ⟨-z, by rw [hz, Int.cast_neg, neg_div]⟩
  · exact ⟨0, by simp⟩
  · by_cases hadj : H.Adj x y
    · exact hD x y hadj
    · exact ⟨0, by rw [hf0 x y hadj]; simp⟩

theorem finiteVertexSum_edgeSwapFlow {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {a b a' b' : V} (hval : IsValidEdgeSwap H a b a' b')
    (f : V × V → ℝ) (hf : ∀ u v, H.Adj u v → f (v, u) = -f (u, v))
    (heq : f (a, b) = f (a', b')) (x : V) :
    finiteVertexSum (edgeSwapGraph H a b a' b') (edgeSwapFlow f a b a' b') x =
      finiteVertexSum H f x := by
  classical
  rw [finiteVertexSum_eq_sum_neighborFinset, finiteVertexSum_eq_sum_neighborFinset,
    ← Finset.sum_coe_sort (H.neighborFinset x),
    ← Finset.sum_coe_sort ((edgeSwapGraph H a b a' b').neighborFinset x)]
  let e1 : H.neighborSet x ≃ {y // y ∈ H.neighborFinset x} :=
    Equiv.subtypeEquivRight fun y ↦ (H.mem_neighborFinset x y).symm
  let e2 : (edgeSwapGraph H a b a' b').neighborSet x ≃
      {y // y ∈ (edgeSwapGraph H a b a' b').neighborFinset x} :=
    Equiv.subtypeEquivRight fun y ↦
      ((edgeSwapGraph H a b a' b').mem_neighborFinset x y).symm
  rw [← Equiv.sum_comp e1, ← Equiv.sum_comp e2, ← Equiv.sum_comp (edgeSwapNeighborEquiv hval x)]
  exact Finset.sum_congr rfl fun y _ ↦ edgeSwapFlow_edgeSwapNbrMap hval f hf heq y.2

/-- A valid 2-edge cross-swap preserves `IsFiniteCirculation`. -/
theorem isFiniteCirculation_edgeSwapFlow {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {a b a' b' : V} (hval : IsValidEdgeSwap H a b a' b')
    {f : V × V → ℝ} (hf : IsFiniteCirculation H f)
    (hf0 : ∀ u v, ¬ H.Adj u v → f (u, v) = 0) (heq : f (a, b) = f (a', b')) :
    IsFiniteCirculation (edgeSwapGraph H a b a' b') (edgeSwapFlow f a b a' b') := by
  rw [isFiniteCirculation_iff] at hf ⊢
  refine ⟨fun u v _ ↦ edgeSwapFlow_antisymm hval f hf.1 hf0 u v, fun x ↦ ?_⟩
  rw [finiteVertexSum_edgeSwapFlow hval f hf.1 heq x, hf.2 x]

private lemma edgeSwapFlow_eq_of_adj {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a b a' b' u v : V} (hval : IsValidEdgeSwap H a b a' b') (f : V × V → ℝ)
    (hadj : H.Adj u v) (h1 : s(u, v) ≠ s(a, b)) (h2 : s(u, v) ≠ s(a', b')) :
    edgeSwapFlow f a b a' b' (u, v) = f (u, v) := by
  dsimp only [edgeSwapFlow]
  rw [ite_eq_right (by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [hval.not_adj_ab' hadj, hval.not_adj_a'b hadj]),
    ite_eq_right (by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [hval.not_adj_ab' hadj.symm, hval.not_adj_a'b hadj.symm]),
    ite_eq_right (by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [h1 rfl, h1 Sym2.eq_swap, h2 rfl, h2 Sym2.eq_swap])]

/-- A valid 2-edge cross-swap preserves `SimpleGraph.IsBalancedOrientation`. -/
theorem isBalancedOrientation_edgeSwapFlow {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {a b a' b' : V} (hval : IsValidEdgeSwap H a b a' b')
    {o : V × V → ℝ} (ho : H.IsBalancedOrientation o) (heq : o (a, b) = o (a', b')) :
    (edgeSwapGraph H a b a' b').IsBalancedOrientation (edgeSwapFlow o a b a' b') := by
  refine ⟨edgeSwapFlow_antisymm_of_antisymm hval o ho.1, fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · rcases (edgeSwapGraph_adj_iff hval x y).mp hxy with ⟨hadj, h1, h2⟩ | h1 | h1
    · rw [edgeSwapFlow_eq_of_adj hval o hadj h1 h2]; exact ho.2.1 x y hadj
    · rcases Sym2.eq_iff.mp h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> (rw [hx, hy]; dsimp only [edgeSwapFlow])
      · rw [ite_eq_left (Or.inl ⟨rfl, rfl⟩)]; exact ho.2.1 a b hval.adj_ab
      · rw [ite_eq_right (by simp [hval.a_ne_b', hval.a_ne_b]), ite_eq_left (Or.inl ⟨rfl, rfl⟩)]
        rcases ho.2.1 a b hval.adj_ab with h2 | h2 <;> [right; left] <;> linarith
    · rcases Sym2.eq_iff.mp h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> (rw [hx, hy]; dsimp only [edgeSwapFlow])
      · rw [ite_eq_left (Or.inr ⟨rfl, rfl⟩)]; exact ho.2.1 a b hval.adj_ab
      · rw [ite_eq_right (by simp [hval.a'_ne_b, hval.a'_ne_b']), ite_eq_left (Or.inr ⟨rfl, rfl⟩)]
        rcases ho.2.1 a b hval.adj_ab with h2 | h2 <;> [right; left] <;> linarith
  · obtain ⟨hfin, hsum⟩ := ho.2.2 x
    have : Fintype (H.neighborSet x) := hfin.fintype
    have : Fintype ((edgeSwapGraph H a b a' b').neighborSet x) :=
      Fintype.ofEquiv (H.neighborSet x) (edgeSwapNeighborEquiv hval x)
    have hfin' : ((edgeSwapGraph H a b a' b').neighborSet x).Finite := Set.toFinite _
    refine ⟨hfin', ?_⟩
    rw [show hfin'.toFinset =
        (Finset.univ.image fun y : H.neighborSet x ↦ (edgeSwapNeighborEquiv hval x y).1) by
      ext z; rw [hfin'.mem_toFinset, Finset.mem_image]
      refine ⟨fun hz ↦ ⟨(edgeSwapNeighborEquiv hval x).symm ⟨z, hz⟩, Finset.mem_univ _,
        congrArg Subtype.val ((edgeSwapNeighborEquiv hval x).apply_symm_apply ⟨z, hz⟩)⟩, ?_⟩
      rintro ⟨y, _, rfl⟩; exact (edgeSwapNeighborEquiv hval x y).2]
    rw [Finset.sum_image (fun y₁ _ y₂ _ h ↦
      (edgeSwapNeighborEquiv hval x).injective (Subtype.ext h))]
    have hsum' : ∑ y : H.neighborSet x, o (x, y.1) = 0 := by
      rw [← hsum]
      refine Finset.sum_bij (fun y _ ↦ y.1) (fun y _ ↦ hfin.mem_toFinset.mpr y.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ⟨⟨y, hfin.mem_toFinset.mp hy⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [← hsum']
    exact Finset.sum_congr rfl fun y _ ↦
      edgeSwapFlow_edgeSwapNbrMap hval o (fun u v _ ↦ ho.1 u v) heq y.2

/-- Finite-graph `d`-label Schreier decoration. -/
@[expose] def IsFiniteSchreierDecoration {V : Type*} (H : SimpleGraph V) (d : ℕ)
    (f : Fin d → V × V → ℝ) : Prop :=
  (∀ i u v, f i (v, u) = -f i (u, v)) ∧
  (∀ i u v, ¬ H.Adj u v → f i (u, v) = 0) ∧
  (∀ i u v, f i (u, v) ∈ ({-1, 0, 1} : Set ℝ)) ∧
  (∀ u v, H.Adj u v → ∃! i : Fin d, f i (u, v) ≠ 0) ∧
  (∀ i u, ∃! v, H.Adj u v ∧ f i (u, v) = 1) ∧
  (∀ i u, ∃! v, H.Adj u v ∧ f i (u, v) = -1)

lemma isFiniteSchreierDecoration_def {V : Type*} (H : SimpleGraph V) (d : ℕ)
    (f : Fin d → V × V → ℝ) :
    IsFiniteSchreierDecoration H d f =
      ((∀ i u v, f i (v, u) = -f i (u, v)) ∧
      (∀ i u v, ¬ H.Adj u v → f i (u, v) = 0) ∧
      (∀ i u v, f i (u, v) ∈ ({-1, 0, 1} : Set ℝ)) ∧
      (∀ u v, H.Adj u v → ∃! i : Fin d, f i (u, v) ≠ 0) ∧
      (∀ i u, ∃! v, H.Adj u v ∧ f i (u, v) = 1) ∧
      (∀ i u, ∃! v, H.Adj u v ∧ f i (u, v) = -1)) := rfl

@[simp, grind =] lemma isFiniteSchreierDecoration_iff {V : Type*} {H : SimpleGraph V} {d : ℕ}
    {f : Fin d → V × V → ℝ} :
    IsFiniteSchreierDecoration H d f ↔
      (∀ i u v, f i (v, u) = -f i (u, v)) ∧
      (∀ i u v, ¬ H.Adj u v → f i (u, v) = 0) ∧
      (∀ i u v, f i (u, v) ∈ ({-1, 0, 1} : Set ℝ)) ∧
      (∀ u v, H.Adj u v → ∃! i : Fin d, f i (u, v) ≠ 0) ∧
      (∀ i u, ∃! v, H.Adj u v ∧ f i (u, v) = 1) ∧
      (∀ i u, ∃! v, H.Adj u v ∧ f i (u, v) = -1) := Iff.rfl

/-- Bridge from `IsFiniteSchreierDecoration` to `SimpleGraph.Graphing.IsSchreierDecoration` on
`ofFiniteGraph H`. -/
theorem IsFiniteSchreierDecoration.toGraphing {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    {H : SimpleGraph V} {d : ℕ} {f : Fin d → V × V → ℝ}
    (hf : IsFiniteSchreierDecoration H d f) :
    (SimpleGraph.Graphing.ofFiniteGraph H).IsSchreierDecoration d f := by
  refine SimpleGraph.Graphing.IsSchreierDecoration.of_aestronglyMeasurable
    (SimpleGraph.Graphing.ofFiniteGraph H)
    (fun i ↦ (measurable_of_countable _).aestronglyMeasurable)
    (fun i ↦ Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ hf.1 i x y)
    (fun i ↦ Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ by
      have hmem := hf.2.2.1 i x y
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h | h <;> simp [h])
    (fun i j hij ↦ Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ by
      by_cases hadj : H.Adj x y
      · obtain ⟨_, _, huniq⟩ := hf.2.2.2.1 x y hadj
        by_cases hi : f i (x, y) = 0
        · exact Or.inl hi
        · right; by_contra hj; exact hij ((huniq i hi).trans (huniq j hj).symm)
      · exact Or.inl (hf.2.1 i x y hadj))
    (SimpleGraph.Graphing.ae_edgeMeasure_of_ae_forall_neighbor _
      (Filter.Eventually.of_forall fun x y hadj ↦ by
        rw [SimpleGraph.Graphing.ofFiniteGraph_graph] at hadj
        obtain ⟨c₀, hc₀, huniq⟩ := hf.2.2.2.1 x y hadj
        have hsum : ∑ c : Fin d, f c (x, y) = f c₀ (x, y) :=
          Finset.sum_eq_single c₀ (fun c _ hc ↦ by by_contra hn; exact hc (huniq c hn))
            (fun h ↦ absurd (Finset.mem_univ c₀) h)
        rw [hsum]
        rcases hf.2.2.1 c₀ x y with h | h | h
        · exact Or.inr h
        · exact absurd h hc₀
        · exact Or.inl h))
    (Filter.Eventually.of_forall fun x i ↦ ⟨hf.2.2.2.2.1 i x, hf.2.2.2.2.2 i x⟩)

/-- A valid 2-edge cross-swap preserves `IsFiniteSchreierDecoration`. -/
theorem isFiniteSchreierDecoration_edgeSwapFlow {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {a b a' b' : V} (hval : IsValidEdgeSwap H a b a' b')
    {d : ℕ} {f : Fin d → V × V → ℝ} (hf : IsFiniteSchreierDecoration H d f)
    (heq : ∀ i : Fin d, f i (a, b) = f i (a', b')) :
    IsFiniteSchreierDecoration (edgeSwapGraph H a b a' b') d
      (fun i ↦ edgeSwapFlow (f i) a b a' b') := by
  have huniq : ∀ (i : Fin d) (u : V) (c : ℝ), (∃! v, H.Adj u v ∧ f i (u, v) = c) →
      ∃! v, (edgeSwapGraph H a b a' b').Adj u v ∧
        edgeSwapFlow (f i) a b a' b' (u, v) = c := by
    intro i u c ⟨v₀, ⟨hv₀_adj, hv₀_val⟩, hv₀_uniq⟩
    refine ⟨edgeSwapNbrMap a b a' b' u v₀,
      ⟨(edgeSwapGraph_adj_edgeSwapNbrMap_iff hval u v₀).mpr hv₀_adj,
        (edgeSwapFlow_edgeSwapNbrMap hval (f i) (fun x y _ ↦ hf.1 i x y) (heq i) hv₀_adj).trans
          hv₀_val⟩,
      fun w ⟨_, hw_val⟩ ↦ ?_⟩
    let v' := edgeSwapNbrMap a b a' b' u w
    have hv'_adj : H.Adj u v' :=
      (edgeSwapGraph_adj_edgeSwapNbrMap_iff hval u v').mp (by rwa [edgeSwapNbrMap_involutive hval])
    have hv'_val : f i (u, v') = c := by
      have hmap := edgeSwapFlow_edgeSwapNbrMap hval (f i) (fun x y _ ↦ hf.1 i x y) (heq i) hv'_adj
      rw [edgeSwapNbrMap_involutive hval] at hmap; exact hmap.symm.trans hw_val
    calc w = edgeSwapNbrMap a b a' b' u v' := (edgeSwapNbrMap_involutive hval u w).symm
      _ = edgeSwapNbrMap a b a' b' u v₀ := congrArg _ (hv₀_uniq v' ⟨hv'_adj, hv'_val⟩)
  refine ⟨fun i u v ↦ edgeSwapFlow_antisymm hval (f i) (fun x y _ ↦ hf.1 i x y) (hf.2.1 i) u v,
    fun i u v hnot ↦ edgeSwapFlow_eq_zero_of_not_adj hval (f i) (hf.2.1 i) hnot,
    fun i u v ↦ ?_, fun u v huv ↦ ?_,
    fun i u ↦ huniq i u 1 (hf.2.2.2.2.1 i u), fun i u ↦ huniq i u (-1) (hf.2.2.2.2.2 i u)⟩
  · dsimp only [edgeSwapFlow]; split_ifs
    · exact hf.2.2.1 i a b
    · have hmem := hf.2.2.1 i a b
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h | h <;> simp [h]
    · simp
    · exact hf.2.2.1 i u v
  · rw [edgeSwapGraph_adj_iff hval] at huv
    have hedge : ∀ (p q : V),
        ((p = a ∧ q = b') ∨ (p = a' ∧ q = b)) ∨ ((p = b' ∧ q = a) ∨ (p = b ∧ q = a')) →
        ∃! i : Fin d, edgeSwapFlow (f i) a b a' b' (p, q) ≠ 0 := by
      obtain ⟨i₀, hi₀, huniq0⟩ := hf.2.2.2.1 a b hval.adj_ab
      rintro p q (hpq | hpq)
      · refine ⟨i₀, ?_, fun i hi ↦ huniq0 i ?_⟩
        · dsimp only [edgeSwapFlow]; rw [ite_eq_left hpq]; exact hi₀
        · dsimp only [edgeSwapFlow] at hi; rw [ite_eq_left hpq] at hi; exact hi
      · have hnot : ¬((p = a ∧ q = b') ∨ (p = a' ∧ q = b)) := by
          rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact by rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [hval.a_ne_b' h.symm, hval.a'_ne_b' h.symm]
          · exact by rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [hval.a_ne_b h.symm, hval.a'_ne_b h.symm]
        refine ⟨i₀, ?_, fun i hi ↦ huniq0 i ?_⟩
        · dsimp only [edgeSwapFlow]; rw [ite_eq_right hnot, ite_eq_left hpq]
          exact neg_ne_zero.mpr hi₀
        · dsimp only [edgeSwapFlow] at hi; rw [ite_eq_right hnot, ite_eq_left hpq] at hi
          exact neg_ne_zero.mp hi
    rcases huv with ⟨hadj, h1, h2⟩ | h1 | h1
    · simp_rw [edgeSwapFlow_eq_of_adj hval _ hadj h1 h2]; exact hf.2.2.2.1 u v hadj
    · rcases Sym2.eq_iff.mp h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]; exact hedge a b' (Or.inl (Or.inl ⟨rfl, rfl⟩))
      · rw [hu, hv]; exact hedge b' a (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rcases Sym2.eq_iff.mp h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]; exact hedge a' b (Or.inl (Or.inr ⟨rfl, rfl⟩))
      · rw [hu, hv]; exact hedge b a' (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- Edge-coloring update under a valid 2-edge cross-swap. -/
noncomputable def edgeSwapColoring {V α : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') (col : H.EdgeLabeling α) :
    (edgeSwapGraph H a b a' b').EdgeLabeling α := by
  classical
  refine SimpleGraph.EdgeLabeling.mk
    (fun x y h ↦
      if hcond : s(x, y) = s(a, b') ∨ s(x, y) = s(a', b) then col.get a b hval.adj_ab
      else col.get x y (by
        rcases (edgeSwapGraph_adj_iff hval x y).mp h with ⟨hadj, _, _⟩ | h1 | h1
        · exact hadj
        · exact absurd (Or.inl h1) hcond
        · exact absurd (Or.inr h1) hcond))
    (fun x y _ ↦ by
      have hswap : (s(y, x) = s(a, b') ∨ s(y, x) = s(a', b)) ↔
          (s(x, y) = s(a, b') ∨ s(x, y) = s(a', b)) := by simp [Sym2.eq_swap]
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd (hswap.mp h1) h2
      · exact absurd (hswap.mpr h3) h1
      · exact congrArg col (Subtype.ext Sym2.eq_swap))

/-- Untouched edges retain their original color under `edgeSwapColoring`. -/
lemma edgeSwapColoring_get_of_not_mem {V α : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') (col : H.EdgeLabeling α)
    {x y : V} (hx : x ∉ ({a, b, a', b'} : Set V))
    (h' : (edgeSwapGraph H a b a' b').Adj x y) (h : H.Adj x y) :
    (edgeSwapColoring hval col).get x y h' = col.get x y h := by
  classical
  have hcond : ¬(s(x, y) = s(a, b') ∨ s(x, y) = s(a', b)) := by
    rintro (he | he) <;> rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hx
  dsimp only [edgeSwapColoring]
  rw [SimpleGraph.EdgeLabeling.get_mk, dite_eq_right hcond]

/-- A valid 2-edge cross-swap preserves `SimpleGraph.IsProperEdgeColoring`. -/
theorem isProperEdgeColoring_edgeSwapColoring {V α : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') {col : H.EdgeLabeling α}
    (hcol : H.IsProperEdgeColoring col)
    (heq : col.get a b hval.adj_ab = col.get a' b' hval.adj_a'b') :
    (edgeSwapGraph H a b a' b').IsProperEdgeColoring (edgeSwapColoring hval col) := by
  classical
  rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj] at hcol ⊢
  have hval_map : ∀ x y (h : H.Adj x y)
      (h' : (edgeSwapGraph H a b a' b').Adj x (edgeSwapNbrMap a b a' b' x y)),
      (edgeSwapColoring hval col).get x (edgeSwapNbrMap a b a' b' x y) h' = col.get x y h := by
    intro x y h _
    dsimp only [edgeSwapColoring]
    rw [SimpleGraph.EdgeLabeling.get_mk]
    dsimp only [SimpleGraph.EdgeLabeling.get]
    by_cases h1 : x = a ∧ y = b
    · have hn : edgeSwapNbrMap a b a' b' x y = b' := by rw [h1.1, h1.2, edgeSwapNbrMap_ab]
      rw [dite_eq_left (by rw [hn, h1.1]; exact Or.inl rfl)]
      exact congrArg col (Subtype.ext (show s(a, b) = s(x, y) by rw [h1.1, h1.2]))
    · by_cases h2 : x = b ∧ y = a
      · have hn : edgeSwapNbrMap a b a' b' x y = a' := by rw [h2.1, h2.2, edgeSwapNbrMap_ba hval]
        rw [dite_eq_left (by rw [hn, h2.1]; exact Or.inr Sym2.eq_swap)]
        exact congrArg col (Subtype.ext (show s(a, b) = s(x, y) by rw [h2.1, h2.2, Sym2.eq_swap]))
      · by_cases h3 : x = a' ∧ y = b'
        · have hn : edgeSwapNbrMap a b a' b' x y = b := by
            rw [h3.1, h3.2, edgeSwapNbrMap_a'b' hval]
          rw [dite_eq_left (by rw [hn, h3.1]; exact Or.inr rfl)]
          exact heq.trans (congrArg col (Subtype.ext (show s(a', b') = s(x, y) by rw [h3.1, h3.2])))
        · by_cases h4 : x = b' ∧ y = a'
          · have hn : edgeSwapNbrMap a b a' b' x y = a := by
              rw [h4.1, h4.2, edgeSwapNbrMap_b'a' hval]
            rw [dite_eq_left (by rw [hn, h4.1]; exact Or.inl Sym2.eq_swap)]
            exact heq.trans (congrArg col (Subtype.ext
              (show s(a', b') = s(x, y) by rw [h4.1, h4.2, Sym2.eq_swap])))
          · have hn := edgeSwapNbrMap_eq_self hval h h1 h2 h3 h4
            have hneg : ¬(s(x, y) = s(a, b') ∨ s(x, y) = s(a', b)) := by
              rintro (hs | hs) <;> rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [hval.not_adj_ab' h, hval.not_adj_ab' h.symm,
                hval.not_adj_a'b h, hval.not_adj_a'b h.symm]
            rw [dite_eq_right (by rw [hn]; exact hneg)]
            exact congrArg col (Subtype.ext (congrArg (Sym2.mk x) hn))
  intro x w₁ w₂ h₁ h₂ hcol_eq
  let v₁ := edgeSwapNbrMap a b a' b' x w₁
  let v₂ := edgeSwapNbrMap a b a' b' x w₂
  have hv₁_adj : H.Adj x v₁ :=
    (edgeSwapGraph_adj_edgeSwapNbrMap_iff hval x v₁).mp (by rwa [edgeSwapNbrMap_involutive hval])
  have hv₂_adj : H.Adj x v₂ :=
    (edgeSwapGraph_adj_edgeSwapNbrMap_iff hval x v₂).mp (by rwa [edgeSwapNbrMap_involutive hval])
  have hw₁_eq : edgeSwapNbrMap a b a' b' x v₁ = w₁ := edgeSwapNbrMap_involutive hval x w₁
  have hw₂_eq : edgeSwapNbrMap a b a' b' x v₂ = w₂ := edgeSwapNbrMap_involutive hval x w₂
  have hcol_v : col.get x v₁ hv₁_adj = col.get x v₂ hv₂_adj := by
    rw [← hval_map x v₁ hv₁_adj (by rwa [edgeSwapNbrMap_involutive hval]),
      ← hval_map x v₂ hv₂_adj (by rwa [edgeSwapNbrMap_involutive hval])]
    have hcongr : ∀ {y₁ y₂ : V} (hy : y₁ = y₂)
        (e₁ : (edgeSwapGraph H a b a' b').Adj x y₁) (e₂ : (edgeSwapGraph H a b a' b').Adj x y₂),
        edgeSwapColoring hval col ⟨s(x, y₁), e₁⟩ = edgeSwapColoring hval col ⟨s(x, y₂), e₂⟩ := by
      intro y₁ y₂ hy _ _; subst hy; rfl
    exact (hcongr hw₁_eq _ h₁).trans (hcol_eq.trans (hcongr hw₂_eq _ h₂).symm)
  rw [← hw₁_eq, ← hw₂_eq, hcol x v₁ v₂ hv₁_adj hv₂_adj hcol_v]

/-- A valid 2-edge cross-swap preserves proper `Bool` 2-colorings. -/
theorem edgeSwapGraph_bicol_proper {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') {bicol : V → Bool}
    (hbicol : ∀ u v, H.Adj u v → bicol u ≠ bicol v)
    (ha : bicol a = bicol a') (hb : bicol b = bicol b') (x y : V)
    (hxy : (edgeSwapGraph H a b a' b').Adj x y) : bicol x ≠ bicol y := by
  rcases (edgeSwapGraph_adj_iff hval x y).mp hxy with ⟨hadj, _, _⟩ | h1 | h1
  · exact hbicol x y hadj
  · rcases Sym2.eq_iff.mp h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy, ← hb]; exact hbicol a b hval.adj_ab
    · rw [hx, hy, ← hb]; exact (hbicol a b hval.adj_ab).symm
  · rcases Sym2.eq_iff.mp h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy, ← ha]; exact hbicol a b hval.adj_ab
    · rw [hx, hy, ← ha]; exact (hbicol a b hval.adj_ab).symm

/-- A valid 2-edge cross-swap preserves `SimpleGraph.IsBipartiteWith s t`. -/
theorem isBipartiteWith_edgeSwapGraph {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') {s t : Set V} (hbip : H.IsBipartiteWith s t)
    (has : a ∈ s ↔ a' ∈ s) (hat : a ∈ t ↔ a' ∈ t)
    (hbs : b ∈ s ↔ b' ∈ s) (hbt : b ∈ t ↔ b' ∈ t) :
    (edgeSwapGraph H a b a' b').IsBipartiteWith s t := by
  refine ⟨hbip.disjoint, fun {x y} hxy ↦ ?_⟩
  rcases (edgeSwapGraph_adj_iff hval x y).mp hxy with ⟨hadj, _, _⟩ | h1 | h1
  · exact hbip.mem_of_adj hadj
  · rcases Sym2.eq_iff.mp h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy]; rcases hbip.mem_of_adj hval.adj_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [Or.inl ⟨h1, hbt.mp h2⟩, Or.inr ⟨h1, hbs.mp h2⟩]
    · rw [hx, hy]; rcases hbip.mem_of_adj hval.adj_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [Or.inr ⟨hbt.mp h2, h1⟩, Or.inl ⟨hbs.mp h2, h1⟩]
  · rcases Sym2.eq_iff.mp h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy]; rcases hbip.mem_of_adj hval.adj_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [Or.inl ⟨has.mp h1, h2⟩, Or.inr ⟨hat.mp h1, h2⟩]
    · rw [hx, hy]; rcases hbip.mem_of_adj hval.adj_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [Or.inr ⟨h2, has.mp h1⟩, Or.inl ⟨h2, hat.mp h1⟩]

/-- Specialization of `isBipartiteWith_edgeSwapGraph` to the `Bool` fiber bipartition. -/
theorem isBipartiteWith_edgeSwapGraph_of_bicol {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') {bicol : V → Bool}
    (hbicol : ∀ u v, H.Adj u v → bicol u ≠ bicol v)
    (ha : bicol a = bicol a') (hb : bicol b = bicol b') :
    (edgeSwapGraph H a b a' b').IsBipartiteWith
      {v : V | bicol v = false} {v : V | bicol v = true} := by
  refine ⟨Set.disjoint_left.mpr fun v h1 h2 ↦ by simp_all, fun {x y} hxy ↦ ?_⟩
  have hne := edgeSwapGraph_bicol_proper hval hbicol ha hb x y hxy
  cases hx : bicol x <;> cases hy : bicol y <;> simp_all

end SingleSwapFlowsAndColorings

section SingleSwapHomAndPotential

/-- Undirected edge preimage of `e : G.edgeSet` under a graph homomorphism `φ : H →g G`. -/
@[expose] def edgePreimageSet {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (φ : H →g G) (e : G.edgeSet) : Set H.edgeSet :=
  {e' : H.edgeSet | Sym2.map φ e'.1 = e.1}

lemma edgePreimageSet_def {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (φ : H →g G) (e : G.edgeSet) :
    edgePreimageSet φ e = {e' : H.edgeSet | Sym2.map φ e'.1 = e.1} := rfl

@[simp, grind =] lemma mem_edgePreimageSet_iff {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    {φ : H →g G} {e : G.edgeSet} {e' : H.edgeSet} :
    e' ∈ edgePreimageSet φ e ↔ Sym2.map φ e'.1 = e.1 := Iff.rfl

/-- Graph homomorphism induced by `φ : H →g G` on `edgeSwapGraph H a b a' b'`. -/
@[expose] def edgeSwapHom {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') (φ : H →g G)
    (ha : φ a = φ a') (hb : φ b = φ b') : edgeSwapGraph H a b a' b' →g G where
  toFun := φ
  map_rel' {x y} hxy := by
    rcases (edgeSwapGraph_adj_iff hval x y).mp hxy with ⟨hadj, _, _⟩ | h1 | h1
    · exact φ.map_rel hadj
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← hb]; exact φ.map_rel hval.adj_ab
      · rw [← hb]; exact (φ.map_rel hval.adj_ab).symm
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← ha]; exact φ.map_rel hval.adj_ab
      · rw [← ha]; exact (φ.map_rel hval.adj_ab).symm

@[simp] lemma edgeSwapHom_apply {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
  {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') (φ : H →g G)
    (ha : φ a = φ a') (hb : φ b = φ b') (x : V) :
    edgeSwapHom hval φ ha hb x = φ x := rfl

private def edgeSwapSym2 {V : Type*} [DecidableEq V] (a b a' b' : V) (z : Sym2 V) : Sym2 V :=
  if z = s(a, b) then s(a, b')
  else if z = s(a, b') then s(a, b)
  else if z = s(a', b') then s(a', b)
  else if z = s(a', b) then s(a', b')
  else z

private lemma edgeSwapSym2_ne_six {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') :
    s(a, b) ≠ s(a, b') ∧ s(a, b) ≠ s(a', b') ∧ s(a, b) ≠ s(a', b) ∧
    s(a, b') ≠ s(a', b') ∧ s(a, b') ≠ s(a', b) ∧ s(a', b') ≠ s(a', b) :=
  ⟨mt (sym2_eq_self_iff hval.a_ne_b').mp hval.b_ne_b',
    sym2_eq_left_ne hval.a_ne_a' hval.a_ne_b',
    sym2_eq_left_ne hval.a_ne_a' hval.a_ne_b,
    sym2_eq_left_ne hval.a_ne_a' hval.a_ne_b',
    sym2_eq_left_ne hval.a_ne_a' hval.a_ne_b,
    mt (sym2_eq_self_iff hval.a'_ne_b).mp hval.b_ne_b'.symm⟩

private lemma edgeSwapSym2_involutive {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a b a' b' : V} (hval : IsValidEdgeSwap H a b a' b') (z : Sym2 V) :
    edgeSwapSym2 a b a' b' (edgeSwapSym2 a b a' b' z) = z := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := edgeSwapSym2_ne_six hval
  dsimp only [edgeSwapSym2]; split_ifs <;> simp_all

private lemma edgeSwapSym2_mem_edgeSet_iff {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a b a' b' : V} (hval : IsValidEdgeSwap H a b a' b') (z : Sym2 V) :
    edgeSwapSym2 a b a' b' z ∈ (edgeSwapGraph H a b a' b').edgeSet ↔ z ∈ H.edgeSet := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := edgeSwapSym2_ne_six hval
  have hadj1 := hval.adj_ab; have hadj2 := hval.adj_a'b'
  have hnot1 := hval.not_adj_ab'; have hnot2 := hval.not_adj_a'b
  dsimp only [edgeSwapSym2]
  split_ifs with h1 h2 h3 h4
  · subst h1
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet, edgeSwapGraph_adj_iff hval]; simp [hadj1]
  · subst h2
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet, edgeSwapGraph_adj_iff hval]
    simp [h12, h14, hnot1]
  · subst h3
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet, edgeSwapGraph_adj_iff hval]; simp [hadj2]
  · subst h4
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet, edgeSwapGraph_adj_iff hval]
    simp [h23.symm, h34, hnot2]
  · induction z using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet, edgeSwapGraph_adj_iff hval]
      simp [h1, h2, h3, h4]

private lemma sym2_map_edgeSwapSym2 {V W : Type*} [DecidableEq V] {a b a' b' : V} (φ : V → W)
    (hb : φ b = φ b') (z : Sym2 V) :
    Sym2.map φ (edgeSwapSym2 a b a' b' z) = Sym2.map φ z := by
  dsimp only [edgeSwapSym2]; split_ifs <;> simp_all

/-- Explicit bijection between edge preimages before and after a valid 2-edge cross-swap. -/
def edgeSwapEdgePreimageEquiv {V W : Type*} [DecidableEq V] {H : SimpleGraph V}
    {G : SimpleGraph W} {a b a' b' : V} (hval : IsValidEdgeSwap H a b a' b') (φ : H →g G)
    (ha : φ a = φ a') (hb : φ b = φ b') (e : G.edgeSet) :
    edgePreimageSet φ e ≃ edgePreimageSet (edgeSwapHom hval φ ha hb) e where
  toFun e' := ⟨⟨edgeSwapSym2 a b a' b' e'.1.1,
    (edgeSwapSym2_mem_edgeSet_iff hval e'.1.1).mpr e'.1.2⟩,
    (sym2_map_edgeSwapSym2 φ hb e'.1.1).trans e'.2⟩
  invFun e' := ⟨⟨edgeSwapSym2 a b a' b' e'.1.1,
    (edgeSwapSym2_mem_edgeSet_iff hval (edgeSwapSym2 a b a' b' e'.1.1)).mp
      (by rw [edgeSwapSym2_involutive hval]; exact e'.1.2)⟩,
    (sym2_map_edgeSwapSym2 φ hb e'.1.1).trans e'.2⟩
  left_inv e' := Subtype.ext (Subtype.ext (edgeSwapSym2_involutive hval e'.1.1))
  right_inv e' := Subtype.ext (Subtype.ext (edgeSwapSym2_involutive hval e'.1.1))

/-- A valid 2-edge cross-swap preserves `Set.ncard` of every edge preimage. -/
theorem edgeSwapHom_edgePreimage_ncard {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    {a b a' b' : V} (hval : IsValidEdgeSwap H a b a' b') (φ : H →g G)
    (ha : φ a = φ a') (hb : φ b = φ b') (e : G.edgeSet) :
    (edgePreimageSet (edgeSwapHom hval φ ha hb) e).ncard = (edgePreimageSet φ e).ncard := by
  classical exact (Set.ncard_congr' (edgeSwapEdgePreimageEquiv hval φ ha hb e)).symm

/-- Finset-cardinality form of `edgeSwapHom_edgePreimage_ncard`. -/
theorem edgeSwapHom_edgePreimage_card {V W : Type*} {H : SimpleGraph V}
    {G : SimpleGraph W} {a b a' b' : V} (hval : IsValidEdgeSwap H a b a' b') (φ : H →g G)
    (ha : φ a = φ a') (hb : φ b = φ b') (e : G.edgeSet)
    [Fintype (edgePreimageSet (edgeSwapHom hval φ ha hb) e)] [Fintype (edgePreimageSet φ e)] :
    (edgePreimageSet (edgeSwapHom hval φ ha hb) e).toFinset.card =
      (edgePreimageSet φ e).toFinset.card := by
  rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']
  exact edgeSwapHom_edgePreimage_ncard hval φ ha hb e

/-- Potential gradient bound across the first swapped edge `(a, b')`. -/
theorem abs_sub_swap_ab'_le {V : Type*} (h : V → ℝ) {a b b' : V} {δ : ℝ}
    (hb : |h b - h b'| ≤ δ) : |h b' - h a| ≤ |h b - h a| + δ := by
  calc |h b' - h a| = |(h b - h a) + (h b' - h b)| := by ring_nf
    _ ≤ |h b - h a| + |h b' - h b| := abs_add_le _ _
    _ = |h b - h a| + |h b - h b'| := by rw [abs_sub_comm (h b') (h b)]
    _ ≤ |h b - h a| + δ := by linarith

/-- Potential gradient bound across the second swapped edge `(a', b)`. -/
theorem abs_sub_swap_a'b_le {V : Type*} (h : V → ℝ) {b a' b' : V} {δ : ℝ}
    (hb : |h b - h b'| ≤ δ) : |h b - h a'| ≤ |h b' - h a'| + δ := by
  calc |h b - h a'| = |(h b' - h a') + (h b - h b')| := by ring_nf
    _ ≤ |h b' - h a'| + |h b - h b'| := abs_add_le _ _
    _ ≤ |h b' - h a'| + δ := by linarith

/-- Potential gradient bound across all edges of `edgeSwapGraph H a b a' b'`. -/
theorem abs_sub_edgeSwapGraph_le {V : Type*} {H : SimpleGraph V} {a b a' b' : V}
    (hval : IsValidEdgeSwap H a b a' b') (h : V → ℝ) {C δ : ℝ} (hδ : 0 ≤ δ)
    (hH : ∀ u v, H.Adj u v → |h v - h u| ≤ C)
    (hb : |h b - h b'| ≤ δ) {x y : V}
    (hxy : (edgeSwapGraph H a b a' b').Adj x y) : |h y - h x| ≤ C + δ := by
  rcases (edgeSwapGraph_adj_iff hval x y).mp hxy with ⟨hadj, _, _⟩ | h1 | h1
  · linarith [hH x y hadj]
  · rcases Sym2.eq_iff.mp h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy]; linarith [abs_sub_swap_ab'_le (a := a) h hb, hH a b hval.adj_ab]
    · rw [hx, hy, abs_sub_comm]; linarith [abs_sub_swap_ab'_le (a := a) h hb, hH a b hval.adj_ab]
  · rcases Sym2.eq_iff.mp h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy]; linarith [abs_sub_swap_a'b_le (a' := a') h hb, hH a' b' hval.adj_a'b']
    · rw [hx, hy, abs_sub_comm]
      linarith [abs_sub_swap_a'b_le (a' := a') h hb, hH a' b' hval.adj_a'b']

end SingleSwapHomAndPotential

section IteratedEdgeSwaps

/-- Iterated 2-edge cross-swap along a list of 4-tuples `(a, b, a', b')`. -/
@[expose] def iterEdgeSwapGraph {V : Type*} (H : SimpleGraph V)
    (swaps : List (V × V × V × V)) : SimpleGraph V :=
  swaps.foldl (fun G ⟨a, b, a', b'⟩ ↦ edgeSwapGraph G a b a' b') H

@[simp] lemma iterEdgeSwapGraph_nil {V : Type*} (H : SimpleGraph V) :
    iterEdgeSwapGraph H [] = H := rfl

@[simp] lemma iterEdgeSwapGraph_cons {V : Type*} (H : SimpleGraph V)
    (s : V × V × V × V) (rest : List (V × V × V × V)) :
    iterEdgeSwapGraph H (s :: rest) =
      iterEdgeSwapGraph (edgeSwapGraph H s.1 s.2.1 s.2.2.1 s.2.2.2) rest := rfl

/-- The 4-element vertex support `{a, b, a', b'}` of a swap tuple `(a, b, a', b')`. -/
@[expose] def swapVerts {V : Type*} (s : V × V × V × V) : Set V :=
  {s.1, s.2.1, s.2.2.1, s.2.2.2}

/-- A swap list is valid on `H` if each tuple is a valid 2-edge cross-swap on `H` and the 4-tuples
have pairwise disjoint vertex sets. -/
@[expose] def IsValidEdgeSwapList {V : Type*} (H : SimpleGraph V)
    (swaps : List (V × V × V × V)) : Prop :=
  (∀ s ∈ swaps, IsValidEdgeSwap H s.1 s.2.1 s.2.2.1 s.2.2.2) ∧
    swaps.Pairwise (fun s₁ s₂ ↦ Disjoint (swapVerts s₁) (swapVerts s₂))

private lemma mem_swapVerts {V : Type*} (s : V × V × V × V) :
    s.1 ∈ swapVerts s ∧ s.2.1 ∈ swapVerts s ∧
      s.2.2.1 ∈ swapVerts s ∧ s.2.2.2 ∈ swapVerts s := by
  simp [swapVerts]

lemma isValidEdgeSwapList_tail {V : Type*} {H : SimpleGraph V}
    {s : V × V × V × V} {rest : List (V × V × V × V)}
    (hlist : IsValidEdgeSwapList H (s :: rest)) :
    IsValidEdgeSwapList (edgeSwapGraph H s.1 s.2.1 s.2.2.1 s.2.2.2) rest := by
  have hp := List.pairwise_cons.mp hlist.2
  refine ⟨fun t ht ↦ ?_, hp.2⟩
  have hdisj := hp.1 t ht
  have hnot_mem : ∀ v ∈ swapVerts t, v ∉ ({s.1, s.2.1, s.2.2.1, s.2.2.2} : Set V) :=
    fun v hv hmem ↦ Set.disjoint_right.mp hdisj hv hmem
  have hadj_iff : ∀ u ∈ swapVerts t, ∀ v ∈ swapVerts t,
      (edgeSwapGraph H s.1 s.2.1 s.2.2.1 s.2.2.2).Adj u v ↔ H.Adj u v :=
    fun u hu _ _ ↦ edgeSwapGraph_adj_of_not_mem (hnot_mem u hu) _
  have ht0 := hlist.1 t (List.mem_cons_of_mem s ht)
  obtain ⟨ht1, ht2, ht3, ht4⟩ := mem_swapVerts t
  exact ⟨ht0.1, ht0.2.1, ht0.2.2.1, ht0.2.2.2.1, ht0.2.2.2.2.1, ht0.2.2.2.2.2.1,
    (hadj_iff t.1 ht1 t.2.1 ht2).mpr ht0.adj_ab,
    (hadj_iff t.2.2.1 ht3 t.2.2.2 ht4).mpr ht0.adj_a'b',
    fun h ↦ ht0.not_adj_ab' ((hadj_iff t.1 ht1 t.2.2.2 ht4).mp h),
    fun h ↦ ht0.not_adj_a'b ((hadj_iff t.2.2.1 ht3 t.2.1 ht2).mp h)⟩

private lemma not_mem_swapVerts_of_sym2_eq {V : Type*} {s t : V × V × V × V}
    (hdisj : Disjoint (swapVerts s) (swapVerts t)) {x y u v : V}
    (hu : u ∈ swapVerts s) (hv : v ∈ swapVerts s)
    (hx : x ∈ swapVerts t) (_hy : y ∈ swapVerts t) :
    s(x, y) ≠ s(u, v) := by
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
  exacts [Set.disjoint_left.mp hdisj hu hx, Set.disjoint_left.mp hdisj hv hx]

/-- Exact adjacency characterization for `iterEdgeSwapGraph` on a valid vertex-disjoint list. -/
theorem iterEdgeSwapGraph_adj_iff {V : Type*} {H : SimpleGraph V}
    {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps) (x y : V) :
    (iterEdgeSwapGraph H swaps).Adj x y ↔
      (H.Adj x y ∧ ∀ s ∈ swaps, s(x, y) ≠ s(s.1, s.2.1) ∧ s(x, y) ≠ s(s.2.2.1, s.2.2.2)) ∨
        ∃ s ∈ swaps, s(x, y) = s(s.1, s.2.2.2) ∨ s(x, y) = s(s.2.2.1, s.2.1) := by
  induction swaps generalizing H with
  | nil => simp
  | cons s rest ih =>
    have hs := hlist.1 s (List.mem_cons_self ..)
    have hrest := isValidEdgeSwapList_tail hlist
    have hp := (List.pairwise_cons.mp hlist.2).1
    rw [iterEdgeSwapGraph_cons, ih hrest, edgeSwapGraph_adj_iff hs]
    obtain ⟨hs1, hs2, hs3, hs4⟩ := mem_swapVerts s
    have hdisj_old : ∀ t ∈ rest,
        (s(x, y) = s(s.1, s.2.2.2) ∨ s(x, y) = s(s.2.2.1, s.2.1)) →
        s(x, y) ≠ s(t.1, t.2.1) ∧ s(x, y) ≠ s(t.2.2.1, t.2.2.2) := by
      intro t ht hnew
      obtain ⟨ht1, ht2, ht3, ht4⟩ := mem_swapVerts t
      have hd := (hp t ht).symm
      rcases hnew with hnew | hnew <;> rw [hnew]
      · exact ⟨not_mem_swapVerts_of_sym2_eq hd ht1 ht2 hs1 hs4,
          not_mem_swapVerts_of_sym2_eq hd ht3 ht4 hs1 hs4⟩
      · exact ⟨not_mem_swapVerts_of_sym2_eq hd ht1 ht2 hs3 hs2,
          not_mem_swapVerts_of_sym2_eq hd ht3 ht4 hs3 hs2⟩
    constructor
    · rintro (⟨⟨hadj, h1, h2⟩ | hnew, hall⟩ | ⟨t, ht, hnew⟩)
      · exact Or.inl ⟨hadj, fun t ht' ↦ by
          rcases List.mem_cons.mp ht' with rfl | ht'
          exacts [⟨h1, h2⟩, hall t ht']⟩
      · exact Or.inr ⟨s, List.mem_cons_self .., hnew⟩
      · exact Or.inr ⟨t, List.mem_cons_of_mem s ht, hnew⟩
    · rintro (⟨hadj, hall⟩ | ⟨t, ht, hnew⟩)
      · exact Or.inl ⟨Or.inl ⟨hadj, (hall s (List.mem_cons_self ..)).1,
          (hall s (List.mem_cons_self ..)).2⟩,
          fun t ht' ↦ hall t (List.mem_cons_of_mem s ht')⟩
      · rcases List.mem_cons.mp ht with rfl | ht'
        · exact Or.inl ⟨Or.inr hnew, fun t ht' ↦ hdisj_old t ht' hnew⟩
        · exact Or.inr ⟨t, ht', hnew⟩

/-- Iterated valid 2-edge cross-swaps preserve `Set.ncard` of every vertex neighborhood. -/
theorem iterEdgeSwapGraph_ncard_neighborSet {V : Type*} {H : SimpleGraph V}
    {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps) (x : V) :
    ((iterEdgeSwapGraph H swaps).neighborSet x).ncard = (H.neighborSet x).ncard := by
  induction swaps generalizing H with
  | nil => rfl
  | cons s rest ih =>
    rw [iterEdgeSwapGraph_cons, ih (isValidEdgeSwapList_tail hlist)]
    exact edgeSwapGraph_ncard_neighborSet (hlist.1 s (List.mem_cons_self ..)) x

/-- Iterated valid 2-edge cross-swaps preserve the degree of every vertex. -/
theorem iterEdgeSwapGraph_degree {V : Type*} {H : SimpleGraph V}
    {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps)
    [H.LocallyFinite] [(iterEdgeSwapGraph H swaps).LocallyFinite] (x : V) :
    (iterEdgeSwapGraph H swaps).degree x = H.degree x := by
  rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet]
  exact iterEdgeSwapGraph_ncard_neighborSet hlist x

/-- Iterated edge-flow update along a list of 4-tuples `(a, b, a', b')`. -/
@[expose] def iterEdgeSwapFlow {V : Type*} [DecidableEq V] (f : V × V → ℝ)
    (swaps : List (V × V × V × V)) : V × V → ℝ :=
  swaps.foldl (fun g ⟨a, b, a', b'⟩ ↦ edgeSwapFlow g a b a' b') f

@[simp] lemma iterEdgeSwapFlow_nil {V : Type*} [DecidableEq V] (f : V × V → ℝ) :
    iterEdgeSwapFlow f [] = f := rfl

@[simp] lemma iterEdgeSwapFlow_cons {V : Type*} [DecidableEq V] (f : V × V → ℝ)
    (s : V × V × V × V) (rest : List (V × V × V × V)) :
    iterEdgeSwapFlow f (s :: rest) =
      iterEdgeSwapFlow (edgeSwapFlow f s.1 s.2.1 s.2.2.1 s.2.2.2) rest := rfl

private lemma edgeSwapFlow_eq_of_disjoint {V : Type*} [DecidableEq V] (f : V × V → ℝ)
    {s t : V × V × V × V} (hdisj : Disjoint (swapVerts s) (swapVerts t)) :
    edgeSwapFlow f s.1 s.2.1 s.2.2.1 s.2.2.2 (t.1, t.2.1) = f (t.1, t.2.1) ∧
    edgeSwapFlow f s.1 s.2.1 s.2.2.1 s.2.2.2 (t.2.2.1, t.2.2.2) = f (t.2.2.1, t.2.2.2) := by
  have hd := Set.disjoint_right.mp hdisj
  have ht1 : t.1 ∉ ({s.1, s.2.1, s.2.2.1, s.2.2.2} : Set V) :=
    fun hm ↦ hd (by simp [swapVerts]) hm
  have ht3 : t.2.2.1 ∉ ({s.1, s.2.1, s.2.2.1, s.2.2.2} : Set V) :=
    fun hm ↦ hd (by simp [swapVerts]) hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht1 ht3
  exact ⟨by dsimp only [edgeSwapFlow]; simp [ht1], by dsimp only [edgeSwapFlow]; simp [ht3]⟩

/-- Inductive lifting of `IsFiniteCirculation`, supremum bound, and denominator divisibility
across `iterEdgeSwapGraph`. -/
theorem iterEdgeSwapFlow_spec {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps)
    {f : V × V → ℝ} (hf : IsFiniteCirculation H f)
    (hf0 : ∀ u v, ¬ H.Adj u v → f (u, v) = 0)
    (heq : ∀ s ∈ swaps, f (s.1, s.2.1) = f (s.2.2.1, s.2.2.2)) :
    IsFiniteCirculation (iterEdgeSwapGraph H swaps) (iterEdgeSwapFlow f swaps) ∧
      (∀ u v, ¬ (iterEdgeSwapGraph H swaps).Adj u v → iterEdgeSwapFlow f swaps (u, v) = 0) ∧
      (∀ {M : ℝ}, 0 ≤ M → (∀ u v, H.Adj u v → |f (u, v)| ≤ M) →
        ∀ e, |iterEdgeSwapFlow f swaps e| ≤ M) ∧
      (∀ {D : ℝ}, (∀ u v, H.Adj u v → ∃ z : ℤ, f (u, v) = (z : ℝ) / D) →
        ∀ e, ∃ z : ℤ, iterEdgeSwapFlow f swaps e = (z : ℝ) / D) := by
  induction swaps generalizing H f with
  | nil =>
    refine ⟨hf, hf0, fun hM hb e ↦ ?_, fun hD e ↦ ?_⟩
    · simp only [iterEdgeSwapFlow_nil]
      by_cases hadj : H.Adj e.1 e.2
      · exact hb e.1 e.2 hadj
      · rw [hf0 e.1 e.2 hadj, abs_zero]; exact hM
    · simp only [iterEdgeSwapFlow_nil]
      by_cases hadj : H.Adj e.1 e.2
      · exact hD e.1 e.2 hadj
      · exact ⟨0, by rw [hf0 e.1 e.2 hadj]; simp⟩
  | cons s rest ih =>
    have hs := hlist.1 s (List.mem_cons_self ..)
    have hrest := isValidEdgeSwapList_tail hlist
    have hp := (List.pairwise_cons.mp hlist.2).1
    have hcirc1 := isFiniteCirculation_edgeSwapFlow hs hf hf0 (heq s (List.mem_cons_self ..))
    have h0_1 : ∀ u v, ¬ (edgeSwapGraph H s.1 s.2.1 s.2.2.1 s.2.2.2).Adj u v →
        edgeSwapFlow f s.1 s.2.1 s.2.2.1 s.2.2.2 (u, v) = 0 :=
      fun _ _ hnot ↦ edgeSwapFlow_eq_zero_of_not_adj hs f hf0 hnot
    have heq1 : ∀ t ∈ rest,
        edgeSwapFlow f s.1 s.2.1 s.2.2.1 s.2.2.2 (t.1, t.2.1) =
          edgeSwapFlow f s.1 s.2.1 s.2.2.1 s.2.2.2 (t.2.2.1, t.2.2.2) := by
      intro t ht
      have hdisj := edgeSwapFlow_eq_of_disjoint f (hp t ht)
      rw [hdisj.1, hdisj.2]
      exact heq t (List.mem_cons_of_mem s ht)
    obtain ⟨hcirc2, h0_2, hb2, hD2⟩ := ih hrest hcirc1 h0_1 heq1
    refine ⟨hcirc2, h0_2, fun hM hb e ↦ hb2 hM (fun u v _ ↦ abs_edgeSwapFlow_le hs hM hb hf0 (u,
      v)) e,
      fun hD e ↦ hD2 (fun u v _ ↦ edgeSwapFlow_denom hs hD hf0 (u, v)) e⟩

/-- Iterated valid 2-edge cross-swaps preserve `SimpleGraph.IsBalancedOrientation`. -/
theorem isBalancedOrientation_iterEdgeSwapFlow {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps)
    {o : V × V → ℝ} (ho : H.IsBalancedOrientation o)
    (heq : ∀ s ∈ swaps, o (s.1, s.2.1) = o (s.2.2.1, s.2.2.2)) :
    (iterEdgeSwapGraph H swaps).IsBalancedOrientation (iterEdgeSwapFlow o swaps) := by
  induction swaps generalizing H o with
  | nil => exact ho
  | cons s rest ih =>
    have hs := hlist.1 s (List.mem_cons_self ..)
    have hrest := isValidEdgeSwapList_tail hlist
    have hp := (List.pairwise_cons.mp hlist.2).1
    have ho1 := isBalancedOrientation_edgeSwapFlow hs ho (heq s (List.mem_cons_self ..))
    rw [iterEdgeSwapGraph_cons, iterEdgeSwapFlow_cons]
    refine ih hrest ho1 fun t ht ↦ ?_
    have hdisj := edgeSwapFlow_eq_of_disjoint o (hp t ht)
    rw [hdisj.1, hdisj.2]
    exact heq t (List.mem_cons_of_mem s ht)

/-- Iterated valid 2-edge cross-swaps preserve `IsFiniteSchreierDecoration`. -/
theorem isFiniteSchreierDecoration_iterEdgeSwapFlow {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps)
    {d : ℕ} {f : Fin d → V × V → ℝ} (hf : IsFiniteSchreierDecoration H d f)
    (heq : ∀ s ∈ swaps, ∀ i : Fin d, f i (s.1, s.2.1) = f i (s.2.2.1, s.2.2.2)) :
    IsFiniteSchreierDecoration (iterEdgeSwapGraph H swaps) d
      (fun i ↦ iterEdgeSwapFlow (f i) swaps) := by
  induction swaps generalizing H f with
  | nil => exact hf
  | cons s rest ih =>
    have hs := hlist.1 s (List.mem_cons_self ..)
    have hrest := isValidEdgeSwapList_tail hlist
    have hp := (List.pairwise_cons.mp hlist.2).1
    have hf1 := isFiniteSchreierDecoration_edgeSwapFlow hs hf (heq s (List.mem_cons_self ..))
    simp_rw [iterEdgeSwapGraph_cons, iterEdgeSwapFlow_cons]
    refine ih hrest hf1 fun t ht i ↦ ?_
    have hdisj := edgeSwapFlow_eq_of_disjoint (f i) (hp t ht)
    rw [hdisj.1, hdisj.2]
    exact heq t (List.mem_cons_of_mem s ht) i

/-- Iterated edge coloring across a valid vertex-disjoint swap list. -/
@[expose] noncomputable def iterEdgeSwapColoring {V α : Type*} {H : SimpleGraph V}
    (col : H.EdgeLabeling α) :
    {swaps : List (V × V × V × V)} → IsValidEdgeSwapList H swaps →
      (iterEdgeSwapGraph H swaps).EdgeLabeling α
  | [], _ => col
  | s :: _, hlist =>
      iterEdgeSwapColoring (edgeSwapColoring (hlist.1 s (List.mem_cons_self ..)) col)
        (isValidEdgeSwapList_tail hlist)

/-- Iterated valid 2-edge cross-swaps preserve `SimpleGraph.IsProperEdgeColoring`. -/
theorem isProperEdgeColoring_iterEdgeSwapColoring {V α : Type*} {H : SimpleGraph V}
    (col : H.EdgeLabeling α) :
    ∀ {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps),
      H.IsProperEdgeColoring col →
      (∀ (s : V × V × V × V) (hs : s ∈ swaps),
        col.get s.1 s.2.1 (hlist.1 s hs).adj_ab =
          col.get s.2.2.1 s.2.2.2 (hlist.1 s hs).adj_a'b') →
      (iterEdgeSwapGraph H swaps).IsProperEdgeColoring (iterEdgeSwapColoring col hlist)
  | [], _, hcol, _ => hcol
  | s :: rest, hlist, hcol, heq => by
    classical
    have hs := hlist.1 s (List.mem_cons_self ..)
    have hrest := isValidEdgeSwapList_tail hlist
    have hp := (List.pairwise_cons.mp hlist.2).1
    have hcol1 := isProperEdgeColoring_edgeSwapColoring hs hcol (heq s (List.mem_cons_self ..))
    obtain ⟨hs1, hs2, hs3, hs4⟩ := mem_swapVerts s
    refine isProperEdgeColoring_iterEdgeSwapColoring _ hrest hcol1 fun t ht ↦ ?_
    obtain ⟨ht1, ht2, ht3, ht4⟩ := mem_swapVerts t
    have hd := hp t ht
    have hnot_ab : ¬(s(t.1, t.2.1) = s(s.1, s.2.2.2) ∨ s(t.1, t.2.1) = s(s.2.2.1, s.2.1)) := by
      rintro (h1 | h1)
      exacts [not_mem_swapVerts_of_sym2_eq hd hs1 hs4 ht1 ht2 h1,
        not_mem_swapVerts_of_sym2_eq hd hs3 hs2 ht1 ht2 h1]
    have hnot_a'b' :
        ¬(s(t.2.2.1, t.2.2.2) = s(s.1, s.2.2.2) ∨ s(t.2.2.1, t.2.2.2) = s(s.2.2.1, s.2.1)) := by
      rintro (h1 | h1)
      exacts [not_mem_swapVerts_of_sym2_eq hd hs1 hs4 ht3 ht4 h1,
        not_mem_swapVerts_of_sym2_eq hd hs3 hs2 ht3 ht4 h1]
    have hc1 : (edgeSwapColoring hs col).get t.1 t.2.1 (hrest.1 t ht).adj_ab =
        col.get t.1 t.2.1 (hlist.1 t (List.mem_cons_of_mem s ht)).adj_ab := by
      dsimp only [edgeSwapColoring]
      rw [SimpleGraph.EdgeLabeling.get_mk, dite_eq_right hnot_ab]
    have hc2 : (edgeSwapColoring hs col).get t.2.2.1 t.2.2.2 (hrest.1 t ht).adj_a'b' =
        col.get t.2.2.1 t.2.2.2 (hlist.1 t (List.mem_cons_of_mem s ht)).adj_a'b' := by
      dsimp only [edgeSwapColoring]
      rw [SimpleGraph.EdgeLabeling.get_mk, dite_eq_right hnot_a'b']
    rw [hc1, hc2]; exact heq t (List.mem_cons_of_mem s ht)

/-- Iterated valid 2-edge cross-swaps preserve `SimpleGraph.IsBipartiteWith s t`. -/
theorem isBipartiteWith_iterEdgeSwapGraph {V : Type*} {H : SimpleGraph V}
    {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps)
    {s t : Set V} (hbip : H.IsBipartiteWith s t)
    (heq : ∀ sw ∈ swaps,
      (sw.1 ∈ s ↔ sw.2.2.1 ∈ s) ∧ (sw.1 ∈ t ↔ sw.2.2.1 ∈ t) ∧
      (sw.2.1 ∈ s ↔ sw.2.2.2 ∈ s) ∧ (sw.2.1 ∈ t ↔ sw.2.2.2 ∈ t)) :
    (iterEdgeSwapGraph H swaps).IsBipartiteWith s t := by
  induction swaps generalizing H with
  | nil => exact hbip
  | cons sw rest ih =>
    have hsw := heq sw (List.mem_cons_self ..)
    exact ih (isValidEdgeSwapList_tail hlist)
      (isBipartiteWith_edgeSwapGraph (hlist.1 sw (List.mem_cons_self ..)) hbip
        hsw.1 hsw.2.1 hsw.2.2.1 hsw.2.2.2)
      fun sw' hmem ↦ heq sw' (List.mem_cons_of_mem sw hmem)

/-- Iterated valid 2-edge cross-swaps preserve proper `Bool` 2-colorings. -/
theorem iterEdgeSwapGraph_bicol_proper {V : Type*} {H : SimpleGraph V}
    {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps)
    {bicol : V → Bool} (hbicol : ∀ u v, H.Adj u v → bicol u ≠ bicol v)
    (heq : ∀ sw ∈ swaps, bicol sw.1 = bicol sw.2.2.1 ∧ bicol sw.2.1 = bicol sw.2.2.2)
    (x y : V) (hxy : (iterEdgeSwapGraph H swaps).Adj x y) : bicol x ≠ bicol y := by
  induction swaps generalizing H with
  | nil => exact hbicol x y hxy
  | cons sw rest ih =>
    have hsw := heq sw (List.mem_cons_self ..)
    exact ih (isValidEdgeSwapList_tail hlist)
      (edgeSwapGraph_bicol_proper (hlist.1 sw (List.mem_cons_self ..)) hbicol hsw.1 hsw.2)
      (fun sw' hmem ↦ heq sw' (List.mem_cons_of_mem sw hmem)) hxy

/-- Graph homomorphism induced by `φ : H →g G` on `iterEdgeSwapGraph H swaps`. -/
@[expose] def iterEdgeSwapHom {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (φ : H →g G) :
    {swaps : List (V × V × V × V)} → IsValidEdgeSwapList H swaps →
      (∀ sw ∈ swaps, φ sw.1 = φ sw.2.2.1 ∧ φ sw.2.1 = φ sw.2.2.2) →
      iterEdgeSwapGraph H swaps →g G
  | [], _, _ => φ
  | sw :: _, hlist, heq =>
      iterEdgeSwapHom
        (edgeSwapHom (hlist.1 sw (List.mem_cons_self ..)) φ
          (heq sw (List.mem_cons_self ..)).1 (heq sw (List.mem_cons_self ..)).2)
        (isValidEdgeSwapList_tail hlist)
        (fun sw' hmem ↦ heq sw' (List.mem_cons_of_mem sw hmem))

@[simp] lemma iterEdgeSwapHom_apply {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (φ : H →g G) :
    ∀ {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps)
      (heq : ∀ sw ∈ swaps, φ sw.1 = φ sw.2.2.1 ∧ φ sw.2.1 = φ sw.2.2.2) (x : V),
      iterEdgeSwapHom φ hlist heq x = φ x
  | [], _, _, _ => rfl
  | sw :: _, hlist, heq, x =>
      iterEdgeSwapHom_apply
        (edgeSwapHom (hlist.1 sw (List.mem_cons_self ..)) φ
          (heq sw (List.mem_cons_self ..)).1 (heq sw (List.mem_cons_self ..)).2)
        (isValidEdgeSwapList_tail hlist)
        (fun sw' hmem ↦ heq sw' (List.mem_cons_of_mem sw hmem)) x

/-- Iterated valid 2-edge cross-swaps preserve `Set.ncard` of every edge preimage. -/
theorem iterEdgeSwapHom_edgePreimage_ncard {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (φ : H →g G) :
    ∀ {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps)
      (heq : ∀ sw ∈ swaps, φ sw.1 = φ sw.2.2.1 ∧ φ sw.2.1 = φ sw.2.2.2) (e : G.edgeSet),
      (edgePreimageSet (iterEdgeSwapHom φ hlist heq) e).ncard = (edgePreimageSet φ e).ncard
  | [], _, _, _ => rfl
  | sw :: _, hlist, heq, e =>
      (iterEdgeSwapHom_edgePreimage_ncard
        (edgeSwapHom (hlist.1 sw (List.mem_cons_self ..)) φ
          (heq sw (List.mem_cons_self ..)).1 (heq sw (List.mem_cons_self ..)).2)
        (isValidEdgeSwapList_tail hlist)
        (fun sw' hmem ↦ heq sw' (List.mem_cons_of_mem sw hmem)) e).trans
        (edgeSwapHom_edgePreimage_ncard (hlist.1 sw (List.mem_cons_self ..)) φ
          (heq sw (List.mem_cons_self ..)).1 (heq sw (List.mem_cons_self ..)).2 e)

/-- Finset-cardinality form of `iterEdgeSwapHom_edgePreimage_ncard`. -/
theorem iterEdgeSwapHom_edgePreimage_card {V W : Type*} {H : SimpleGraph V}
    {G : SimpleGraph W} {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps)
    (φ : H →g G) (heq : ∀ sw ∈ swaps, φ sw.1 = φ sw.2.2.1 ∧ φ sw.2.1 = φ sw.2.2.2)
    (e : G.edgeSet) [Fintype (edgePreimageSet (iterEdgeSwapHom φ hlist heq) e)]
    [Fintype (edgePreimageSet φ e)] :
    (edgePreimageSet (iterEdgeSwapHom φ hlist heq) e).toFinset.card =
      (edgePreimageSet φ e).toFinset.card := by
  rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']
  exact iterEdgeSwapHom_edgePreimage_ncard φ hlist heq e

/-- Sharp potential gradient bound `|h y - h x| ≤ C + δ` across `iterEdgeSwapGraph H swaps`. -/
theorem abs_sub_iterEdgeSwapGraph_le {V : Type*} {H : SimpleGraph V}
    {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps) (h : V → ℝ)
    {C δ : ℝ} (hδ : 0 ≤ δ) (hH : ∀ u v, H.Adj u v → |h v - h u| ≤ C)
    (hb : ∀ sw ∈ swaps, |h sw.2.1 - h sw.2.2.2| ≤ δ) {x y : V}
    (hxy : (iterEdgeSwapGraph H swaps).Adj x y) : |h y - h x| ≤ C + δ := by
  rcases (iterEdgeSwapGraph_adj_iff hlist x y).mp hxy with ⟨hadj, _⟩ | ⟨sw, hsw, h1 | h1⟩
  · linarith [hH x y hadj]
  · have hval := hlist.1 sw hsw
    rcases Sym2.eq_iff.mp h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy]
      linarith [abs_sub_swap_ab'_le (a := sw.1) h (hb sw hsw), hH sw.1 sw.2.1 hval.adj_ab]
    · rw [hx, hy, abs_sub_comm]
      linarith [abs_sub_swap_ab'_le (a := sw.1) h (hb sw hsw), hH sw.1 sw.2.1 hval.adj_ab]
  · have hval := hlist.1 sw hsw
    rcases Sym2.eq_iff.mp h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy]
      linarith [abs_sub_swap_a'b_le (a' := sw.2.2.1) h (hb sw hsw),
        hH sw.2.2.1 sw.2.2.2 hval.adj_a'b']
    · rw [hx, hy, abs_sub_comm]
      linarith [abs_sub_swap_a'b_le (a' := sw.2.2.1) h (hb sw hsw),
        hH sw.2.2.1 sw.2.2.2 hval.adj_a'b']

end IteratedEdgeSwaps

section ConnectivityMerge

/-- Set of undirected edges removed by a swap list `swaps`. -/
@[expose] def swappedEdges {V : Type*} (swaps : List (V × V × V × V)) : Set (Sym2 V) :=
  ⋃ s ∈ swaps, ({s(s.1, s.2.1), s(s.2.2.1, s.2.2.2)} : Set (Sym2 V))

lemma mem_swappedEdges_iff {V : Type*} {swaps : List (V × V × V × V)} {z : Sym2 V} :
    z ∈ swappedEdges swaps ↔ ∃ s ∈ swaps, z = s(s.1, s.2.1) ∨ z = s(s.2.2.1, s.2.2.2) := by
  simp [swappedEdges]

/-- Surviving edges of `H.deleteEdges (swappedEdges swaps)` remain in
`iterEdgeSwapGraph H swaps`. -/
theorem deleteEdges_le_iterEdgeSwapGraph {V : Type*} {H : SimpleGraph V}
    {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps) :
    H.deleteEdges (swappedEdges swaps) ≤ iterEdgeSwapGraph H swaps := by
  intro x y hxy
  rw [SimpleGraph.deleteEdges_adj, mem_swappedEdges_iff] at hxy
  push Not at hxy
  rw [iterEdgeSwapGraph_adj_iff hlist]
  exact Or.inl ⟨hxy.1, fun s hs ↦ hxy.2 s hs⟩

/-- Every swap `(a, b, a', b') ∈ swaps` inserts `(a, b')` and `(a', b)` into
`iterEdgeSwapGraph H swaps`. -/
theorem iterEdgeSwapGraph_adj_swap_edges {V : Type*} {H : SimpleGraph V}
    {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps)
    {s : V × V × V × V} (hs : s ∈ swaps) :
    (iterEdgeSwapGraph H swaps).Adj s.1 s.2.2.2 ∧
      (iterEdgeSwapGraph H swaps).Adj s.2.2.1 s.2.1 := by
  rw [iterEdgeSwapGraph_adj_iff hlist, iterEdgeSwapGraph_adj_iff hlist]
  exact ⟨Or.inr ⟨s, hs, Or.inl rfl⟩, Or.inr ⟨s, hs, Or.inr rfl⟩⟩

private lemma reachable_of_walk_adj_reachable {V : Type*} {H H' : SimpleGraph V}
    (hreach_edge : ∀ u v, H.Adj u v → H'.Reachable u v) {u v : V} (w : H.Walk u v) :
    H'.Reachable u v := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (hreach_edge _ _ hadj).trans ih

/-- Reachability preservation and endpoint merging across `iterEdgeSwapGraph H swaps`. -/
theorem iterEdgeSwapGraph_reachable_of_reachable {V : Type*} {H : SimpleGraph V}
    {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps)
    (hstay : ∀ s ∈ swaps,
      (H.deleteEdges (swappedEdges swaps)).Reachable s.1 s.2.1 ∧
        (H.deleteEdges (swappedEdges swaps)).Reachable s.2.2.1 s.2.2.2) :
    (∀ u v, H.Reachable u v → (iterEdgeSwapGraph H swaps).Reachable u v) ∧
      (∀ s ∈ swaps, (iterEdgeSwapGraph H swaps).Reachable s.1 s.2.2.1) := by
  have hle := deleteEdges_le_iterEdgeSwapGraph hlist
  have hreach_edge : ∀ u v, H.Adj u v → (iterEdgeSwapGraph H swaps).Reachable u v := by
    intro u v huv
    by_cases hmem : s(u, v) ∈ swappedEdges swaps
    · obtain ⟨s, hs, h1 | h1⟩ := mem_swappedEdges_iff.mp hmem
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hstay s hs).1.mono hle
        · exact (hstay s hs).1.symm.mono hle
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hstay s hs).2.mono hle
        · exact (hstay s hs).2.symm.mono hle
    · exact (SimpleGraph.deleteEdges_adj.mpr ⟨huv, hmem⟩).reachable.mono hle
  refine ⟨fun _ _ ⟨w⟩ ↦ reachable_of_walk_adj_reachable hreach_edge w, fun s hs ↦ ?_⟩
  obtain ⟨hab', _⟩ := iterEdgeSwapGraph_adj_swap_edges hlist hs
  exact hab'.reachable.trans ((hstay s hs).2.symm.mono hle)

/-- Induced quotient graph on component labels `α` along `comp : V → α`. -/
@[expose] def componentGraph {V α : Type*} (H' : SimpleGraph V) (comp : V → α) :
    SimpleGraph α where
  Adj c₁ c₂ := c₁ ≠ c₂ ∧ ∃ u v : V, comp u = c₁ ∧ comp v = c₂ ∧ H'.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ ↦ ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma componentGraph_reachable_of_reachable {V α : Type*} {H' : SimpleGraph V}
    (comp : V → α) {u v : V} (hr : H'.Reachable u v) :
    (componentGraph H' comp).Reachable (comp u) (comp v) := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _p ih =>
    rename_i u₀ v₀ w₀
    by_cases hcomp : comp u₀ = comp v₀
    · exact hcomp ▸ ih
    · exact (SimpleGraph.Adj.reachable (G := componentGraph H' comp)
        ⟨hcomp, u₀, v₀, rfl, rfl, hadj⟩).trans ih

/-- Component-label connectivity merge lemma: when `H \ {swapped edges}` keeps `a` connected to
`b` and `a'` connected to `b'` for every `(a, b, a', b') ∈ swaps`, the component labels `comp a`
and `comp a'` become `Reachable` in `componentGraph (iterEdgeSwapGraph H swaps) comp`. -/
theorem iterEdgeSwapGraph_componentGraph_reachable {V α : Type*} {H : SimpleGraph V}
    {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps)
    (hstay : ∀ s ∈ swaps,
      (H.deleteEdges (swappedEdges swaps)).Reachable s.1 s.2.1 ∧
        (H.deleteEdges (swappedEdges swaps)).Reachable s.2.2.1 s.2.2.2)
    (comp : V → α) {s : V × V × V × V} (hs : s ∈ swaps) :
    (componentGraph (iterEdgeSwapGraph H swaps) comp).Reachable (comp s.1) (comp s.2.2.1) :=
  componentGraph_reachable_of_reachable comp
    ((iterEdgeSwapGraph_reachable_of_reachable hlist hstay).2 s hs)

/-- Edge set on `α` induced by the swapped component pairs `(comp a, comp a')`. -/
@[expose] def swapCompEdgeSet {V α : Type*} (comp : V → α)
    (swaps : List (V × V × V × V)) : Set (Sym2 α) :=
  ⋃ s ∈ swaps, ({s(comp s.1, comp s.2.2.1)} : Set (Sym2 α))

/-- Full connectivity of `iterEdgeSwapGraph H swaps` when each swap preserves connectivity of its
endpoints in `H \ {swapped edges}` and the component labels of `H` are connected by the swap
pairs `(comp a, comp a')`. -/
theorem iterEdgeSwapGraph_connected {V α : Type*} [Nonempty V] {H : SimpleGraph V}
    {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps)
    (hstay : ∀ s ∈ swaps,
      (H.deleteEdges (swappedEdges swaps)).Reachable s.1 s.2.1 ∧
        (H.deleteEdges (swappedEdges swaps)).Reachable s.2.2.1 s.2.2.2)
    (comp : V → α) (hcomp_inj : ∀ u v, comp u = comp v → H.Reachable u v)
    (hmerge : ∀ u v : V,
      (SimpleGraph.fromEdgeSet (swapCompEdgeSet comp swaps)).Reachable (comp u) (comp v)) :
    (iterEdgeSwapGraph H swaps).Connected := by
  have ⟨hH_reach, hswap_reach⟩ := iterEdgeSwapGraph_reachable_of_reachable hlist hstay
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨w⟩ := hmerge u v
  have hwalk : ∀ {c₁ c₂ : α},
      (SimpleGraph.fromEdgeSet (swapCompEdgeSet comp swaps)).Walk c₁ c₂ →
      ∀ x y : V, comp x = c₁ → comp y = c₂ → (iterEdgeSwapGraph H swaps).Reachable x y := by
    intro c₁ c₂ p
    induction p with
    | nil =>
      intro x y hx hy
      exact hH_reach x y (hcomp_inj x y (hx.trans hy.symm))
    | cons hadj _ ih =>
      intro x y hx hy
      obtain ⟨hpair, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hadj
      simp only [swapCompEdgeSet, Set.mem_iUnion, Set.mem_singleton_iff] at hpair
      obtain ⟨s, hs, hsym⟩ := hpair
      rcases Sym2.eq_iff.mp hsym with ⟨hc₀, hc₁⟩ | ⟨hc₀, hc₁⟩
      · exact (hH_reach x s.1 (hcomp_inj x s.1 (hx.trans hc₀))).trans
          ((hswap_reach s hs).trans (ih s.2.2.1 y hc₁.symm hy))
      · exact (hH_reach x s.2.2.1 (hcomp_inj x s.2.2.1 (hx.trans hc₀))).trans
          ((hswap_reach s hs).symm.trans (ih s.1 y hc₁.symm hy))
  exact hwalk w u v rfl rfl

end ConnectivityMerge

end Papers.arxiv_2512_17071
