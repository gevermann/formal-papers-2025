module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarosław Grytczuk, Bartłomiej Pawlik,
   Andrzej Ruciński, "Shuffle squares and ordered nest-free graphs", arXiv:2503.22043,
   https://arxiv.org/abs/2503.22043. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.Graph.Bipartite

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Prod.Lex.Basic

/-!
# Ordered Nest-Free Multigraphs and the Path--Cycle Parity Theorem

This module develops the theory of linearly ordered multigraphs (`Graph α β` with `[LinearOrder α]`,
allowing loops and parallel edges) under standard Lean axioms, including nests, nest-free
multigraphs, canonical ordered edge endpoints, right and left vertex degrees, a finite weighted
ordered multigraph constructor on `Fin m`, and the path--cycle evenness theorem for nest-free
ordered multigraphs.

## Main declarations

* `Papers.arxiv_2503_22043.IsNest`, `Papers.arxiv_2503_22043.IsNestFree`: nest relation on pairs
  of edges and the nest-free property of an ordered multigraph `G : Graph α β`.
* `Papers.arxiv_2503_22043.edgeMin`, `Papers.arxiv_2503_22043.edgeMax`: canonical left and right
  endpoints of an actual edge `e : E(G)` satisfying `edgeMin G e ≤ edgeMax G e` and
  `G.IsLink e.1 (edgeMin G e) (edgeMax G e)`.
* `Papers.arxiv_2503_22043.isNestFree_iff_forall_edge_comparable`,
  `Papers.arxiv_2503_22043.isNestFree_of_edge_rank`,
  `Papers.arxiv_2503_22043.IsNestFree.map_of_monotone`: product-chain characterization,
  rank-order sufficient criterion, and preservation of nest-freeness under monotone vertex maps
  (run contractions).
* `Papers.arxiv_2503_22043.rightIncidenceSet`, `Papers.arxiv_2503_22043.leftIncidenceSet`,
  `Papers.arxiv_2503_22043.rightDegree`, `Papers.arxiv_2503_22043.leftDegree`: right-going and
  left-going incident edge sets and degrees, together with the degree-splitting identity
  `rightDegree_add_leftDegree_eq_degree` and global edge-counting sums
  `sum_rightDegree_eq_ncard_edgeSet` and `sum_leftDegree_eq_ncard_edgeSet`.
* `Papers.arxiv_2503_22043.multigraphOfWeight`: explicit finite ordered multigraph on `Fin m`
  with prescribed upper-triangular multiplicity table `μ : Fin m → Fin m → ℕ`, together with exact
  right-degree, left-degree, total-degree, edge-count, and nest-freeness formulas.
* `Papers.arxiv_2503_22043.isBipartite_induce_of_isNestFree_of_path`,
  `Papers.arxiv_2503_22043.even_length_of_isNestFree_of_path_of_isCycle`,
  `Papers.arxiv_2503_22043.even_cycle_of_isNestFree_path_union_cycle`: in a nest-free ordered
  multigraph, the subgraph induced on vertices strictly between `a` and `b` outside an `a`--`b` path
  is bipartite, and every cycle vertex-disjoint from the path with vertices between `a` and `b` has
  even length.

## Source correspondence

Source file: `Shuffle_Squares_final.tex`:

* Section 2.1 (lines 321--344, ordered graphs, nests, nest-free graphs, monotone contractions,
  right degree $\deg_G^{(\rightarrow)}(u)$, left degree $\deg_G^{(\leftarrow)}(u)$, and degree
  splitting): `IsNest`, `edgeMin`, `edgeMax`, `IsNestFree`, `IsNestFree.map_of_monotone`,
  `rightIncidenceSet`, `leftIncidenceSet`, `rightDegree`, `leftDegree`,
  `rightDegree_add_leftDegree_eq_degree`, `sum_rightDegree_eq_ncard_edgeSet`,
  `sum_leftDegree_eq_ncard_edgeSet`, `multigraphOfWeight`.
* Section 4, Lemma 1 (`\label{Lemma Path-Cycle}`, lines 1565--1576):
  `isBipartite_induce_of_isNestFree_of_path`,
  `even_length_of_isNestFree_of_path_of_isCycle`,
  `even_cycle_of_isNestFree_path_union_cycle`.
-/

public section

open Set
open scoped Graph Sym2

namespace Papers.arxiv_2503_22043

/-! ### Section 2.1: Ordered Edge Endpoints, Nests, and Nest-Free Multigraphs -/

section OrderedGraph

variable {α β : Type*} [LinearOrder α] {G H : Graph α β}

/-- Two edges `e` and `f` form a nest in an ordered multigraph `G` (with `e` nesting over `f`) if
`e` strictly surrounds `f` in the linear order on vertices: `min e < min f` and `max f < max e`.
Loops are included, and strict inequalities force the endpoint sets of `e` and `f` to be
disjoint. -/
def IsNest (G : Graph α β) (e f : β) : Prop :=
  ∃ u₁ v₁ u₂ v₂ : α, G.IsLink e u₁ v₁ ∧ G.IsLink f u₂ v₂ ∧
    min u₁ v₁ < min u₂ v₂ ∧ max u₂ v₂ < max u₁ v₁

/-- Unfolding characterization of `IsNest`. -/
theorem isNest_def (G : Graph α β) (e f : β) :
    IsNest G e f ↔
      ∃ u₁ v₁ u₂ v₂ : α, G.IsLink e u₁ v₁ ∧ G.IsLink f u₂ v₂ ∧
        min u₁ v₁ < min u₂ v₂ ∧ max u₂ v₂ < max u₁ v₁ := by
  rfl

/-- Characterization of `IsNest G e f` with ordered endpoint witnesses `u₁ ≤ v₁` and `u₂ ≤ v₂`. -/
theorem isNest_iff_exists_le {e f : β} :
    IsNest G e f ↔
      ∃ u₁ v₁ u₂ v₂ : α, u₁ ≤ v₁ ∧ u₂ ≤ v₂ ∧
        G.IsLink e u₁ v₁ ∧ G.IsLink f u₂ v₂ ∧ u₁ < u₂ ∧ v₂ < v₁ := by
  constructor
  · rintro ⟨u₁, v₁, u₂, v₂, he, hf, hmin, hmax⟩
    have he' : G.IsLink e (min u₁ v₁) (max u₁ v₁) := by
      rcases le_total u₁ v₁ with h₁ | h₁
      · rwa [min_eq_left h₁, max_eq_right h₁]
      · rw [min_eq_right h₁, max_eq_left h₁]
        exact he.symm
    have hf' : G.IsLink f (min u₂ v₂) (max u₂ v₂) := by
      rcases le_total u₂ v₂ with h₂ | h₂
      · rwa [min_eq_left h₂, max_eq_right h₂]
      · rw [min_eq_right h₂, max_eq_left h₂]
        exact hf.symm
    exact ⟨min u₁ v₁, max u₁ v₁, min u₂ v₂, max u₂ v₂,
      min_le_max, min_le_max, he', hf', hmin, hmax⟩
  · rintro ⟨u₁, v₁, u₂, v₂, h₁, h₂, he, hf, hu, hv⟩
    refine ⟨u₁, v₁, u₂, v₂, he, hf, ?_, ?_⟩
    · rwa [min_eq_left h₁, min_eq_left h₂]
    · rwa [max_eq_right h₂, max_eq_right h₁]

/-- If `IsNest G e f`, then `e` is an actual edge of `G`. -/
theorem IsNest.left_edge_mem {e f : β} (h : IsNest G e f) : e ∈ E(G) :=
  let ⟨_, _, _, _, he, _, _, _⟩ := h
  he.edge_mem

/-- If `IsNest G e f`, then `f` is an actual edge of `G`. -/
theorem IsNest.right_edge_mem {e f : β} (h : IsNest G e f) : f ∈ E(G) :=
  let ⟨_, _, _, _, _, hf, _, _⟩ := h
  hf.edge_mem

/-- Two edges forming a nest have disjoint endpoint sets (matching the paper's requirement that
nests consist of vertex-disjoint edges, including loops). -/
theorem IsNest.disjoint_ends {e f : β} {u₁ v₁ u₂ v₂ : α}
    (h : IsNest G e f) (he : G.IsLink e u₁ v₁) (hf : G.IsLink f u₂ v₂) :
    ({u₁, v₁} : Set α) ∩ {u₂, v₂} = ∅ := by
  obtain ⟨a₁, b₁, a₂, b₂, he', hf', hmin, hmax⟩ := h
  have hmin₁ : min u₁ v₁ = min a₁ b₁ := by
    rcases he.eq_and_eq_or_eq_and_eq he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact min_comm _ _
  have hmax₁ : max u₁ v₁ = max a₁ b₁ := by
    rcases he.eq_and_eq_or_eq_and_eq he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact max_comm _ _
  have hmin₂ : min u₂ v₂ = min a₂ b₂ := by
    rcases hf.eq_and_eq_or_eq_and_eq hf' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact min_comm _ _
  have hmax₂ : max u₂ v₂ = max a₂ b₂ := by
    rcases hf.eq_and_eq_or_eq_and_eq hf' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact max_comm _ _
  rw [← hmin₁, ← hmin₂] at hmin
  rw [← hmax₂, ← hmax₁] at hmax
  ext x
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false,
    not_and]
  rintro (rfl | rfl) (hxu | hxv)
  · subst hxu
    rcases le_total x v₁ with hx | hx
    · rw [min_eq_left hx] at hmin
      exact lt_irrefl x (lt_of_lt_of_le hmin (min_le_left x v₂))
    · rw [max_eq_left hx] at hmax
      exact lt_irrefl x (lt_of_le_of_lt (le_max_left x v₂) hmax)
  · subst hxv
    rcases le_total x v₁ with hx | hx
    · rw [min_eq_left hx] at hmin
      exact lt_irrefl x (lt_of_lt_of_le hmin (min_le_right u₂ x))
    · rw [max_eq_left hx] at hmax
      exact lt_irrefl x (lt_of_le_of_lt (le_max_right u₂ x) hmax)
  · subst hxu
    rcases le_total u₁ x with hx | hx
    · rw [max_eq_right hx] at hmax
      exact lt_irrefl x (lt_of_le_of_lt (le_max_left x v₂) hmax)
    · rw [min_eq_right hx] at hmin
      exact lt_irrefl x (lt_of_lt_of_le hmin (min_le_left x v₂))
  · subst hxv
    rcases le_total u₁ x with hx | hx
    · rw [max_eq_right hx] at hmax
      exact lt_irrefl x (lt_of_le_of_lt (le_max_right u₂ x) hmax)
    · rw [min_eq_right hx] at hmin
      exact lt_irrefl x (lt_of_lt_of_le hmin (min_le_right u₂ x))

/-- Two edges forming a nest are distinct edge identities. -/
theorem IsNest.ne {e f : β} (h : IsNest G e f) : e ≠ f := by
  rintro rfl
  rcases h with ⟨u₁, v₁, u₂, v₂, he, hf, hmin, hmax⟩
  have hnest : IsNest G e e := ⟨u₁, v₁, u₂, v₂, he, hf, hmin, hmax⟩
  have hdisj := hnest.disjoint_ends he hf
  obtain rfl | rfl := he.left_eq_or_eq hf
  · have hmem : u₁ ∈ ({u₁, v₁} : Set α) ∩ {u₁, v₂} := ⟨by simp, by simp⟩
    rw [hdisj] at hmem
    exact hmem
  · have hmem : u₁ ∈ ({u₁, v₁} : Set α) ∩ {u₂, u₁} := ⟨by simp, by simp⟩
    rw [hdisj] at hmem
    exact hmem

/-- The nest relation is irreflexive. -/
@[simp]
theorem not_isNest_self (G : Graph α β) (e : β) : ¬ IsNest G e e :=
  fun h ↦ h.ne rfl

/-- No pair of edges forms a nest in `⊥`. -/
@[simp]
theorem not_isNest_bot (e f : β) : ¬ IsNest (⊥ : Graph α β) e f :=
  fun h ↦ Set.notMem_empty e (Graph.edgeSet_bot ▸ h.left_edge_mem)

/-- No pair of edges forms a nest in `Graph.noEdge V β`. -/
@[simp]
theorem not_isNest_noEdge (V : Set α) (e f : β) : ¬ IsNest (Graph.noEdge V β) e f :=
  fun h ↦ Set.notMem_empty e (Graph.edgeSet_noEdge V β ▸ h.left_edge_mem)

/-- A loop cannot be the outer edge of a nest. -/
theorem not_isNest_of_isLoopAt_left {e f : β} {x : α} (hl : G.IsLoopAt e x) :
    ¬ IsNest G e f := by
  rw [isNest_iff_exists_le]
  rintro ⟨u₁, v₁, u₂, v₂, _, h₂, he, _, hu, hv⟩
  have hx₁ : x = u₁ := hl.eq_of_inc he.inc_left
  have hx₂ : x = v₁ := hl.eq_of_inc he.inc_right
  subst hx₁
  exact lt_irrefl x (lt_of_lt_of_le (lt_of_lt_of_le hu h₂) (hx₂ ▸ hv.le))

/-- A nonloop edge strictly surrounding a loop forms a nest with that loop. -/
theorem isNest_of_isLink_of_isLoopAt {e f : β} {u x v : α}
    (hux : u < x) (hxv : x < v) (he : G.IsLink e u v) (hf : G.IsLoopAt f x) :
    IsNest G e f :=
  isNest_iff_exists_le.mpr ⟨u, v, x, x, (hux.trans hxv).le, le_rfl, he, hf, hux, hxv⟩

/-- Subgraphs preserve nests downward: any nest in `H ≤ G` is a nest in `G`. -/
theorem IsNest.mono {e f : β} (hHG : H ≤ G) (h : IsNest H e f) : IsNest G e f := by
  obtain ⟨u₁, v₁, u₂, v₂, he, hf, hmin, hmax⟩ := h
  exact ⟨u₁, v₁, u₂, v₂, he.mono hHG, hf.mono hHG, hmin, hmax⟩

private theorem exists_ordered_ends (G : Graph α β) (e : E(G)) :
    ∃ p : α × α, p.1 ≤ p.2 ∧ G.IsLink e.1 p.1 p.2 := by
  obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet e.2
  rcases le_total u v with h | h
  · exact ⟨(u, v), h, huv⟩
  · exact ⟨(v, u), h, huv.symm⟩

/-- The smaller (left) endpoint of an actual edge `e : E(G)` in a linearly ordered multigraph. -/
noncomputable def edgeMin (G : Graph α β) (e : E(G)) : α :=
  (Classical.choose (exists_ordered_ends G e)).1

/-- The larger (right) endpoint of an actual edge `e : E(G)` in a linearly ordered multigraph. -/
noncomputable def edgeMax (G : Graph α β) (e : E(G)) : α :=
  (Classical.choose (exists_ordered_ends G e)).2

/-- The left endpoint of an edge is at most its right endpoint. -/
theorem edgeMin_le_edgeMax (G : Graph α β) (e : E(G)) :
    edgeMin G e ≤ edgeMax G e :=
  (Classical.choose_spec (exists_ordered_ends G e)).1

/-- Every actual edge links its canonical left and right endpoints. -/
@[simp]
theorem isLink_edgeMin_edgeMax (G : Graph α β) (e : E(G)) :
    G.IsLink e.1 (edgeMin G e) (edgeMax G e) :=
  (Classical.choose_spec (exists_ordered_ends G e)).2

/-- The canonical left endpoint of `e : E(G)` is an actual vertex of `G`. -/
theorem edgeMin_mem_vertexSet (G : Graph α β) (e : E(G)) :
    edgeMin G e ∈ V(G) :=
  (isLink_edgeMin_edgeMax G e).left_mem

/-- The canonical right endpoint of `e : E(G)` is an actual vertex of `G`. -/
theorem edgeMax_mem_vertexSet (G : Graph α β) (e : E(G)) :
    edgeMax G e ∈ V(G) :=
  (isLink_edgeMin_edgeMax G e).right_mem

/-- Uniqueness of `edgeMin`: if `G.IsLink e.1 u v` with `u ≤ v`, then `edgeMin G e = u`. -/
theorem edgeMin_eq_of_isLink {e : E(G)} {u v : α} (huv : u ≤ v) (h : G.IsLink e.1 u v) :
    edgeMin G e = u := by
  have hcanon := isLink_edgeMin_edgeMax G e
  have hle := edgeMin_le_edgeMax G e
  rcases hcanon.eq_and_eq_or_eq_and_eq h with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
  · exact h₁
  · exact le_antisymm (h₂ ▸ hle) (h₁ ▸ huv)

/-- Uniqueness of `edgeMax`: if `G.IsLink e.1 u v` with `u ≤ v`, then `edgeMax G e = v`. -/
theorem edgeMax_eq_of_isLink {e : E(G)} {u v : α} (huv : u ≤ v) (h : G.IsLink e.1 u v) :
    edgeMax G e = v := by
  have hcanon := isLink_edgeMin_edgeMax G e
  have hle := edgeMin_le_edgeMax G e
  rcases hcanon.eq_and_eq_or_eq_and_eq h with ⟨_, h₂⟩ | ⟨h₁, h₂⟩
  · exact h₂
  · exact le_antisymm (h₂.le.trans huv) (h₁ ▸ hle)

/-- Defining characterization of `edgeMin`: `edgeMin G e = u` if and only if there exists `v ≥ u`
with `G.IsLink e.1 u v`. -/
theorem edgeMin_def (G : Graph α β) (e : E(G)) (u : α) :
    edgeMin G e = u ↔ ∃ v, u ≤ v ∧ G.IsLink e.1 u v :=
  ⟨fun h ↦ h ▸ ⟨edgeMax G e, edgeMin_le_edgeMax G e, isLink_edgeMin_edgeMax G e⟩,
    fun ⟨_, huv, hl⟩ ↦ edgeMin_eq_of_isLink huv hl⟩

/-- Defining characterization of `edgeMax`: `edgeMax G e = v` if and only if there exists `u ≤ v`
with `G.IsLink e.1 u v`. -/
theorem edgeMax_def (G : Graph α β) (e : E(G)) (v : α) :
    edgeMax G e = v ↔ ∃ u, u ≤ v ∧ G.IsLink e.1 u v :=
  ⟨fun h ↦ h ▸ ⟨edgeMin G e, edgeMin_le_edgeMax G e, isLink_edgeMin_edgeMax G e⟩,
    fun ⟨_, huv, hl⟩ ↦ edgeMax_eq_of_isLink huv hl⟩

/-- General endpoint identification for any link `G.IsLink e.1 u v` (without assuming `u ≤ v`):
`edgeMin G e = min u v`. -/
theorem edgeMin_eq_min_of_isLink {e : E(G)} {u v : α} (h : G.IsLink e.1 u v) :
    edgeMin G e = min u v := by
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv, edgeMin_eq_of_isLink huv h]
  · rw [min_eq_right hvu, edgeMin_eq_of_isLink hvu h.symm]

/-- General endpoint identification for any link `G.IsLink e.1 u v` (without assuming `u ≤ v`):
`edgeMax G e = max u v`. -/
theorem edgeMax_eq_max_of_isLink {e : E(G)} {u v : α} (h : G.IsLink e.1 u v) :
    edgeMax G e = max u v := by
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv, edgeMax_eq_of_isLink huv h]
  · rw [max_eq_left hvu, edgeMax_eq_of_isLink hvu h.symm]

/-- Subgraphs preserve `edgeMin` on shared edges. -/
@[simp, grind =]
theorem edgeMin_mono (hHG : H ≤ G) (e : E(H)) :
    edgeMin G ⟨e.1, hHG.edgeSet_mono e.2⟩ = edgeMin H e :=
  edgeMin_eq_of_isLink (edgeMin_le_edgeMax H e) ((isLink_edgeMin_edgeMax H e).mono hHG)

/-- Subgraphs preserve `edgeMax` on shared edges. -/
@[simp, grind =]
theorem edgeMax_mono (hHG : H ≤ G) (e : E(H)) :
    edgeMax G ⟨e.1, hHG.edgeSet_mono e.2⟩ = edgeMax H e :=
  edgeMax_eq_of_isLink (edgeMin_le_edgeMax H e) ((isLink_edgeMin_edgeMax H e).mono hHG)

/-- An actual edge `e : E(G)` has equal left and right endpoints if and only if it is a loop at
some vertex. -/
@[simp, grind =]
theorem edgeMin_eq_edgeMax_iff_isLoopAt {e : E(G)} :
    edgeMin G e = edgeMax G e ↔ ∃ x, G.IsLoopAt e.1 x := by
  constructor
  · intro heq
    refine ⟨edgeMin G e, ?_⟩
    rw [← Graph.isLink_self_iff]
    have hl := isLink_edgeMin_edgeMax G e
    rwa [← heq] at hl
  · rintro ⟨x, hx⟩
    have h1 : edgeMin G e = x := edgeMin_eq_of_isLink le_rfl hx
    have h2 : edgeMax G e = x := edgeMax_eq_of_isLink le_rfl hx
    exact h1.trans h2.symm

/-- An actual edge `e : E(G)` has `edgeMin G e < edgeMax G e` if and only if it is not a loop at
any vertex. -/
theorem edgeMin_lt_edgeMax_iff_forall_not_isLoopAt {e : E(G)} :
    edgeMin G e < edgeMax G e ↔ ∀ x, ¬ G.IsLoopAt e.1 x := by
  rw [lt_iff_le_and_ne, and_iff_right (edgeMin_le_edgeMax G e), ne_eq,
    edgeMin_eq_edgeMax_iff_isLoopAt, not_exists]

/-- Characterization of `IsNest` for actual edges `e, f : E(G)` via `edgeMin` and `edgeMax`. -/
@[simp, grind =]
theorem isNest_coe_iff {e f : E(G)} :
    IsNest G e.1 f.1 ↔ edgeMin G e < edgeMin G f ∧ edgeMax G f < edgeMax G e := by
  rw [isNest_iff_exists_le]
  constructor
  · rintro ⟨u₁, v₁, u₂, v₂, h₁, h₂, he, hf, hu, hv⟩
    rw [edgeMin_eq_of_isLink h₁ he, edgeMax_eq_of_isLink h₁ he,
      edgeMin_eq_of_isLink h₂ hf, edgeMax_eq_of_isLink h₂ hf]
    exact ⟨hu, hv⟩
  · rintro ⟨hmin, hmax⟩
    exact ⟨edgeMin G e, edgeMax G e, edgeMin G f, edgeMax G f,
      edgeMin_le_edgeMax G e, edgeMin_le_edgeMax G f,
      isLink_edgeMin_edgeMax G e, isLink_edgeMin_edgeMax G f, hmin, hmax⟩

/-- An ordered multigraph `G` is nest-free if no pair of edges forms a nest in `G`. -/
def IsNestFree (G : Graph α β) : Prop :=
  ∀ e f : β, ¬ IsNest G e f

/-- Unfolding characterization of `IsNestFree`. -/
theorem isNestFree_def (G : Graph α β) :
    IsNestFree G ↔ ∀ e f : β, ¬ IsNest G e f := by
  rfl

/-- Subtype characterization of `IsNestFree` on actual edges `E(G)`. -/
theorem isNestFree_iff_forall_coe :
    IsNestFree G ↔ ∀ e f : E(G), ¬ (edgeMin G e < edgeMin G f ∧ edgeMax G f < edgeMax G e) := by
  rw [isNestFree_def]
  constructor
  · intro h e f
    rw [← isNest_coe_iff]
    exact h e.1 f.1
  · intro h e f hnest
    exact h ⟨e, hnest.left_edge_mem⟩ ⟨f, hnest.right_edge_mem⟩ (isNest_coe_iff.mp hnest)

/-- The empty multigraph `⊥` is nest-free. -/
@[simp]
theorem isNestFree_bot : IsNestFree (⊥ : Graph α β) := by
  simp [isNestFree_def]

/-- Every edgeless multigraph `Graph.noEdge V β` is nest-free. -/
@[simp]
theorem isNestFree_noEdge (V : Set α) : IsNestFree (Graph.noEdge V β) := by
  simp [isNestFree_def]

/-- Nest-freeness is hereditary under subgraphs: if `H ≤ G` and `G` is nest-free, then `H` is
nest-free. -/
theorem IsNestFree.mono (hHG : H ≤ G) (hG : IsNestFree G) : IsNestFree H :=
  fun e f h ↦ hG e f (h.mono hHG)

/-- Product-chain characterization of nest-free ordered multigraphs: `G` is nest-free if and only
if for every pair of actual edges `e, f : E(G)`, the endpoint pairs `(edgeMin G e, edgeMax G e)`
and `(edgeMin G f, edgeMax G f)` are comparable in the componentwise product order on `α × α`. -/
theorem isNestFree_iff_forall_edge_comparable :
    IsNestFree G ↔
      ∀ e f : E(G),
        (edgeMin G e ≤ edgeMin G f ∧ edgeMax G e ≤ edgeMax G f) ∨
          (edgeMin G f ≤ edgeMin G e ∧ edgeMax G f ≤ edgeMax G e) := by
  rw [isNestFree_iff_forall_coe]
  constructor
  · intro h e f
    have hef := h e f
    have hfe := h f e
    rcases lt_trichotomy (edgeMin G e) (edgeMin G f) with hlt | heq | hgt
    · exact Or.inl ⟨hlt.le, not_lt.mp fun hmax ↦ hef ⟨hlt, hmax⟩⟩
    · rcases le_total (edgeMax G e) (edgeMax G f) with hm | hm
      · exact Or.inl ⟨heq.le, hm⟩
      · exact Or.inr ⟨heq.symm.le, hm⟩
    · exact Or.inr ⟨hgt.le, not_lt.mp fun hmax ↦ hfe ⟨hgt, hmax⟩⟩
  · intro h e f ⟨hmin, hmax⟩
    rcases h e f with ⟨_, hm⟩ | ⟨hm, _⟩
    · exact not_le_of_gt hmax hm
    · exact not_le_of_gt hmin hm

/-- Rank-order criterion for nest-freeness: if actual edges carry a rank `r : β → γ` into a linear
order `γ` such that `r e ≤ r f` implies componentwise ordering of ordered endpoints, then `G` is
nest-free. -/
theorem isNestFree_of_edge_rank {γ : Type*} [LinearOrder γ] (r : β → γ)
    (hr : ∀ ⦃e f : β⦄ ⦃u₁ v₁ u₂ v₂ : α⦄,
      u₁ ≤ v₁ → u₂ ≤ v₂ → G.IsLink e u₁ v₁ → G.IsLink f u₂ v₂ → r e ≤ r f →
        u₁ ≤ u₂ ∧ v₁ ≤ v₂) :
    IsNestFree G := by
  rw [isNestFree_iff_forall_edge_comparable]
  intro e f
  rcases le_total (r e.1) (r f.1) with hef | hfe
  · exact Or.inl (hr (edgeMin_le_edgeMax G e) (edgeMin_le_edgeMax G f)
      (isLink_edgeMin_edgeMax G e) (isLink_edgeMin_edgeMax G f) hef)
  · exact Or.inr (hr (edgeMin_le_edgeMax G f) (edgeMin_le_edgeMax G e)
      (isLink_edgeMin_edgeMax G f) (isLink_edgeMin_edgeMax G e) hfe)

/-- Monotone vertex maps (such as contracting consecutive runs into ordered vertices) preserve the
`edgeMin` of every edge. -/
theorem edgeMin_map_of_monotone {α' : Type*} [LinearOrder α'] {f : α → α'}
    (hf : Monotone f) (e : E(G)) :
    edgeMin (G.map f) ⟨e.1, by simp [e.2]⟩ = f (edgeMin G e) :=
  edgeMin_eq_of_isLink (hf (edgeMin_le_edgeMax G e)) ((isLink_edgeMin_edgeMax G e).map f)

/-- Monotone vertex maps preserve the `edgeMax` of every edge. -/
theorem edgeMax_map_of_monotone {α' : Type*} [LinearOrder α'] {f : α → α'}
    (hf : Monotone f) (e : E(G)) :
    edgeMax (G.map f) ⟨e.1, by simp [e.2]⟩ = f (edgeMax G e) :=
  edgeMax_eq_of_isLink (hf (edgeMin_le_edgeMax G e)) ((isLink_edgeMin_edgeMax G e).map f)

/-- Monotone contraction preservation: applying any monotone vertex map `f : α → α'` to a
nest-free ordered multigraph preserves nest-freeness. -/
theorem IsNestFree.map_of_monotone {α' : Type*} [LinearOrder α'] {f : α → α'}
    (hf : Monotone f) (hG : IsNestFree G) : IsNestFree (G.map f) := by
  rw [isNestFree_iff_forall_edge_comparable] at hG ⊢
  intro e₁ e₂
  let e₁' : E(G) := ⟨e₁.1, by simpa using e₁.2⟩
  let e₂' : E(G) := ⟨e₂.1, by simpa using e₂.2⟩
  have hmin₁ : edgeMin (G.map f) e₁ = f (edgeMin G e₁') := edgeMin_map_of_monotone hf e₁'
  have hmax₁ : edgeMax (G.map f) e₁ = f (edgeMax G e₁') := edgeMax_map_of_monotone hf e₁'
  have hmin₂ : edgeMin (G.map f) e₂ = f (edgeMin G e₂') := edgeMin_map_of_monotone hf e₂'
  have hmax₂ : edgeMax (G.map f) e₂ = f (edgeMax G e₂') := edgeMax_map_of_monotone hf e₂'
  rw [hmin₁, hmax₁, hmin₂, hmax₂]
  rcases hG e₁' e₂' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨hf h₁, hf h₂⟩
  · exact Or.inr ⟨hf h₁, hf h₂⟩

end OrderedGraph

/-! ### Section 2.1: Right Degree, Left Degree, Degree Splitting, and Global Edge Sums -/

section DirectedDegrees

variable {α β : Type*} [LinearOrder α]

/-- The set of edges going from `u` to the right in an ordered multigraph `G` (including loops at
`u`). -/
def rightIncidenceSet (G : Graph α β) (u : α) : Set β :=
  {e | ∃ v, u ≤ v ∧ G.IsLink e u v}

/-- The set of edges going into `u` from the left in an ordered multigraph `G` (including loops at
`u`). -/
def leftIncidenceSet (G : Graph α β) (u : α) : Set β :=
  {e | ∃ v, v ≤ u ∧ G.IsLink e v u}

/-- The right degree $\deg_G^{(\rightarrow)}(u)$ of a vertex `u` in an ordered multigraph `G`. -/
noncomputable def rightDegree (G : Graph α β) (u : α) : ℕ :=
  (rightIncidenceSet G u).ncard

/-- The left degree $\deg_G^{(\leftarrow)}(u)$ of a vertex `u` in an ordered multigraph `G`. -/
noncomputable def leftDegree (G : Graph α β) (u : α) : ℕ :=
  (leftIncidenceSet G u).ncard

/-- Unfolding characterization of `rightIncidenceSet`. -/
theorem rightIncidenceSet_def (G : Graph α β) (u : α) :
    rightIncidenceSet G u = {e | ∃ v, u ≤ v ∧ G.IsLink e u v} := by
  rfl

/-- Unfolding characterization of `leftIncidenceSet`. -/
theorem leftIncidenceSet_def (G : Graph α β) (u : α) :
    leftIncidenceSet G u = {e | ∃ v, v ≤ u ∧ G.IsLink e v u} := by
  rfl

/-- Unfolding characterization of `rightDegree`. -/
theorem rightDegree_def (G : Graph α β) (u : α) :
    rightDegree G u = (rightIncidenceSet G u).ncard := by
  rfl

/-- Unfolding characterization of `leftDegree`. -/
theorem leftDegree_def (G : Graph α β) (u : α) :
    leftDegree G u = (leftIncidenceSet G u).ncard := by
  rfl

/-- Membership characterization for `rightIncidenceSet`. -/
@[simp, grind =]
theorem mem_rightIncidenceSet {G : Graph α β} {u : α} {e : β} :
    e ∈ rightIncidenceSet G u ↔ ∃ v, u ≤ v ∧ G.IsLink e u v := by
  rfl

/-- Membership characterization for `leftIncidenceSet`. -/
@[simp, grind =]
theorem mem_leftIncidenceSet {G : Graph α β} {u : α} {e : β} :
    e ∈ leftIncidenceSet G u ↔ ∃ v, v ≤ u ∧ G.IsLink e v u := by
  rfl

/-- Right incidence set on `Graph.noEdge V β` is empty. -/
@[simp, grind =]
theorem rightIncidenceSet_noEdge (V : Set α) (u : α) :
    rightIncidenceSet (Graph.noEdge V β) u = ∅ := by
  ext e
  simp

/-- Left incidence set on `Graph.noEdge V β` is empty. -/
@[simp, grind =]
theorem leftIncidenceSet_noEdge (V : Set α) (u : α) :
    leftIncidenceSet (Graph.noEdge V β) u = ∅ := by
  ext e
  simp

/-- Right incidence set on `⊥` is empty. -/
@[simp, grind =]
theorem rightIncidenceSet_bot (u : α) : rightIncidenceSet (⊥ : Graph α β) u = ∅ := by
  rw [← Graph.noEdge_empty, rightIncidenceSet_noEdge]

/-- Left incidence set on `⊥` is empty. -/
@[simp, grind =]
theorem leftIncidenceSet_bot (u : α) : leftIncidenceSet (⊥ : Graph α β) u = ∅ := by
  rw [← Graph.noEdge_empty, leftIncidenceSet_noEdge]

/-- Right degree on `Graph.noEdge V β` is `0`. -/
@[simp, grind =]
theorem rightDegree_noEdge (V : Set α) (u : α) : rightDegree (Graph.noEdge V β) u = 0 := by
  rw [rightDegree_def, rightIncidenceSet_noEdge, ncard_empty]

/-- Left degree on `Graph.noEdge V β` is `0`. -/
@[simp, grind =]
theorem leftDegree_noEdge (V : Set α) (u : α) : leftDegree (Graph.noEdge V β) u = 0 := by
  rw [leftDegree_def, leftIncidenceSet_noEdge, ncard_empty]

/-- Right degree on `⊥` is `0`. -/
@[simp, grind =]
theorem rightDegree_bot (u : α) : rightDegree (⊥ : Graph α β) u = 0 := by
  rw [← Graph.noEdge_empty, rightDegree_noEdge]

/-- Left degree on `⊥` is `0`. -/
@[simp, grind =]
theorem leftDegree_bot (u : α) : leftDegree (⊥ : Graph α β) u = 0 := by
  rw [← Graph.noEdge_empty, leftDegree_noEdge]

/-- An edge lies in `rightIncidenceSet G u` if and only if it is an actual edge with
`edgeMin G ⟨e, he⟩ = u`. -/
theorem mem_rightIncidenceSet_iff_edgeMin {G : Graph α β} {u : α} {e : β} :
    e ∈ rightIncidenceSet G u ↔ ∃ he : e ∈ E(G), edgeMin G ⟨e, he⟩ = u := by
  rw [mem_rightIncidenceSet]
  constructor
  · rintro ⟨v, huv, h⟩
    exact ⟨h.edge_mem, edgeMin_eq_of_isLink huv h⟩
  · rintro ⟨he, rfl⟩
    exact ⟨edgeMax G ⟨e, he⟩, edgeMin_le_edgeMax G ⟨e, he⟩, isLink_edgeMin_edgeMax G ⟨e, he⟩⟩

/-- An edge lies in `leftIncidenceSet G u` if and only if it is an actual edge with
`edgeMax G ⟨e, he⟩ = u`. -/
theorem mem_leftIncidenceSet_iff_edgeMax {G : Graph α β} {u : α} {e : β} :
    e ∈ leftIncidenceSet G u ↔ ∃ he : e ∈ E(G), edgeMax G ⟨e, he⟩ = u := by
  rw [mem_leftIncidenceSet]
  constructor
  · rintro ⟨v, hvu, h⟩
    exact ⟨h.edge_mem, edgeMax_eq_of_isLink hvu h⟩
  · rintro ⟨he, rfl⟩
    exact ⟨edgeMin G ⟨e, he⟩, edgeMin_le_edgeMax G ⟨e, he⟩, isLink_edgeMin_edgeMax G ⟨e, he⟩⟩

/-- Every right-incident edge at `u` is incident to `u`. -/
theorem rightIncidenceSet_subset_incidenceSet (G : Graph α β) (u : α) :
    rightIncidenceSet G u ⊆ G.incidenceSet u :=
  fun _ ⟨_, _, h⟩ ↦ h.inc_left

/-- Every left-incident edge at `u` is incident to `u`. -/
theorem leftIncidenceSet_subset_incidenceSet (G : Graph α β) (u : α) :
    leftIncidenceSet G u ⊆ G.incidenceSet u :=
  fun _ ⟨_, _, h⟩ ↦ h.inc_right

/-- Every right-incident edge at `u` is an actual edge of `G`. -/
theorem rightIncidenceSet_subset_edgeSet (G : Graph α β) (u : α) :
    rightIncidenceSet G u ⊆ E(G) :=
  (rightIncidenceSet_subset_incidenceSet G u).trans (G.incidenceSet_subset_edgeSet u)

/-- Every left-incident edge at `u` is an actual edge of `G`. -/
theorem leftIncidenceSet_subset_edgeSet (G : Graph α β) (u : α) :
    leftIncidenceSet G u ⊆ E(G) :=
  (leftIncidenceSet_subset_incidenceSet G u).trans (G.incidenceSet_subset_edgeSet u)

/-- The union of the right and left incidence sets at `u` is the full incidence set at `u`. -/
theorem rightIncidenceSet_union_leftIncidenceSet (G : Graph α β) (u : α) :
    rightIncidenceSet G u ∪ leftIncidenceSet G u = G.incidenceSet u := by
  refine Subset.antisymm
    (union_subset (rightIncidenceSet_subset_incidenceSet G u)
      (leftIncidenceSet_subset_incidenceSet G u)) ?_
  rintro e ⟨v, huv⟩
  rcases le_total u v with h | h
  · exact Or.inl ⟨v, h, huv⟩
  · exact Or.inr ⟨v, h, huv.symm⟩

/-- The intersection of the right and left incidence sets at `u` is precisely `G.loopSet u`. -/
theorem rightIncidenceSet_inter_leftIncidenceSet (G : Graph α β) (u : α) :
    rightIncidenceSet G u ∩ leftIncidenceSet G u = G.loopSet u := by
  ext e
  simp only [mem_inter_iff, mem_rightIncidenceSet_iff_edgeMin, mem_leftIncidenceSet_iff_edgeMax,
    Graph.mem_loopSet]
  constructor
  · rintro ⟨⟨he, hmin⟩, ⟨_, hmax⟩⟩
    have hl := isLink_edgeMin_edgeMax G ⟨e, he⟩
    rwa [hmin, hmax, Graph.isLink_self_iff] at hl
  · intro hl
    exact ⟨⟨hl.edge_mem, edgeMin_eq_of_isLink le_rfl hl⟩,
      ⟨hl.edge_mem, edgeMax_eq_of_isLink le_rfl hl⟩⟩

/-- A point outside `V(G)` has right degree `0`. -/
theorem rightDegree_eq_zero_of_notMem {G : Graph α β} {u : α} (hu : u ∉ V(G)) :
    rightDegree G u = 0 := by
  have hemp : rightIncidenceSet G u = ∅ := by
    ext e
    simp only [mem_rightIncidenceSet, mem_empty_iff_false, iff_false]
    rintro ⟨_, _, h⟩
    exact hu h.left_mem
  rw [rightDegree_def, hemp, ncard_empty]

/-- A point outside `V(G)` has left degree `0`. -/
theorem leftDegree_eq_zero_of_notMem {G : Graph α β} {u : α} (hu : u ∉ V(G)) :
    leftDegree G u = 0 := by
  have hemp : leftIncidenceSet G u = ∅ := by
    ext e
    simp only [mem_leftIncidenceSet, mem_empty_iff_false, iff_false]
    rintro ⟨_, _, h⟩
    exact hu h.right_mem
  rw [leftDegree_def, hemp, ncard_empty]

/-- **Degree splitting formula**: for any vertex `u` with finite incidence set,
$\deg_G^{(\rightarrow)}(u) + \deg_G^{(\leftarrow)}(u) = \deg_G(u)$ (each loop at `u` contributes `1`
to `rightDegree`, `1` to `leftDegree`, and `2` to `G.degree`). -/
theorem rightDegree_add_leftDegree_eq_degree {G : Graph α β} {u : α}
    (hfin : (G.incidenceSet u).Finite) :
    rightDegree G u + leftDegree G u = G.degree u := by
  have hR : (rightIncidenceSet G u).Finite :=
    hfin.subset (rightIncidenceSet_subset_incidenceSet G u)
  have hL : (leftIncidenceSet G u).Finite :=
    hfin.subset (leftIncidenceSet_subset_incidenceSet G u)
  rw [rightDegree_def, leftDegree_def,
    ← Set.ncard_union_add_ncard_inter (rightIncidenceSet G u) (leftIncidenceSet G u) hR hL,
    rightIncidenceSet_union_leftIncidenceSet, rightIncidenceSet_inter_leftIncidenceSet,
    G.degree_eq_ncard_add_ncard hfin]

/-- Degree splitting formula on any multigraph with finitely many edges. -/
theorem rightDegree_add_leftDegree_eq_degree_of_finite {G : Graph α β} {u : α}
    (hE : E(G).Finite) :
    rightDegree G u + leftDegree G u = G.degree u :=
  rightDegree_add_leftDegree_eq_degree (hE.subset (G.incidenceSet_subset_edgeSet u))

private theorem sum_ncard_fiber_eq_ncard_edgeSet {G : Graph α β} {s : Finset α}
    (hs : V(G) ⊆ ↑s) (hE : E(G).Finite) (endOf : E(G) → α) (hend : ∀ e, endOf e ∈ V(G)) :
    ∑ u ∈ s, {e : β | ∃ he : e ∈ E(G), endOf ⟨e, he⟩ = u}.ncard = E(G).ncard := by
  classical
  let _ : Fintype E(G) := Set.Finite.fintype hE
  have hEcard : E(G).ncard = (Finset.univ : Finset E(G)).card := by
    rw [← Set.fintypeCard_eq_ncard, Finset.card_univ]
  have hfiber : ∀ u ∈ s,
      {e : β | ∃ he : e ∈ E(G), endOf ⟨e, he⟩ = u}.ncard =
        (Finset.univ.filter (fun e : E(G) ↦ endOf e = u)).card := by
    intro u _
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun e he ↦ (⟨e, he.1⟩ : E(G))) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, he.2⟩
    · intro _ _ _ _ h
      exact congrArg Subtype.val h
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter] at he
      exact ⟨e.1, ⟨e.2, he.2⟩, Subtype.ext rfl⟩
  rw [hEcard, Finset.sum_congr rfl hfiber, ← Finset.card_biUnion]
  · refine congrArg Finset.card (Finset.ext fun e ↦ ?_)
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨endOf e, hs (hend e), rfl⟩⟩
  · intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    simp only [Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)

/-- Summing `rightDegree G u` over a `Finset` `s` containing `V(G)` counts the total number of edges
of `G`. -/
theorem sum_rightDegree_eq_ncard_edgeSet_of_subset {G : Graph α β} {s : Finset α}
    (hs : V(G) ⊆ ↑s) (hE : E(G).Finite) :
    ∑ u ∈ s, rightDegree G u = E(G).ncard := by
  have hset : ∀ u, rightIncidenceSet G u = {e : β | ∃ he : e ∈ E(G), edgeMin G ⟨e, he⟩ = u} :=
    fun u ↦ Set.ext fun _ ↦ mem_rightIncidenceSet_iff_edgeMin
  simp_rw [rightDegree_def, hset]
  exact sum_ncard_fiber_eq_ncard_edgeSet hs hE (edgeMin G) (edgeMin_mem_vertexSet G)

/-- Summing `leftDegree G u` over a `Finset` `s` containing `V(G)` counts the total number of edges
of `G`. -/
theorem sum_leftDegree_eq_ncard_edgeSet_of_subset {G : Graph α β} {s : Finset α}
    (hs : V(G) ⊆ ↑s) (hE : E(G).Finite) :
    ∑ u ∈ s, leftDegree G u = E(G).ncard := by
  have hset : ∀ u, leftIncidenceSet G u = {e : β | ∃ he : e ∈ E(G), edgeMax G ⟨e, he⟩ = u} :=
    fun u ↦ Set.ext fun _ ↦ mem_leftIncidenceSet_iff_edgeMax
  simp_rw [leftDegree_def, hset]
  exact sum_ncard_fiber_eq_ncard_edgeSet hs hE (edgeMax G) (edgeMax_mem_vertexSet G)

/-- Global right-degree edge-counting identity on a finite vertex type. -/
theorem sum_rightDegree_eq_ncard_edgeSet [Fintype α] {G : Graph α β} (hE : E(G).Finite) :
    ∑ u : α, rightDegree G u = E(G).ncard :=
  sum_rightDegree_eq_ncard_edgeSet_of_subset (by simp) hE

/-- Global left-degree edge-counting identity on a finite vertex type. -/
theorem sum_leftDegree_eq_ncard_edgeSet [Fintype α] {G : Graph α β} (hE : E(G).Finite) :
    ∑ u : α, leftDegree G u = E(G).ncard :=
  sum_leftDegree_eq_ncard_edgeSet_of_subset (by simp) hE

end DirectedDegrees

/-! ### Explicit Finite Weighted Ordered Multigraph Builder -/

section MultigraphOfWeight

/-- Explicit finite ordered multigraph on `Fin m` built from an upper-triangular multiplicity
table `μ : Fin m → Fin m → ℕ`: for `a ≤ b`, `μ a b` parallel edges `(a, b, k)` (`k < μ a b`)
connect `a` and `b` (creating `μ a a` loops at `a` when `a = b`). -/
def multigraphOfWeight (m : ℕ) (μ : Fin m → Fin m → ℕ) :
    Graph (Fin m) (Fin m × Fin m × ℕ) where
  vertexSet := Set.univ
  edgeSet := {e | e.1 ≤ e.2.1 ∧ e.2.2 < μ e.1 e.2.1}
  IsLink := fun ⟨a, b, k⟩ x y ↦ a ≤ b ∧ k < μ a b ∧ s(a, b) = s(x, y)
  isLink_symm := by
    rintro ⟨a, b, k⟩ _
    refine ⟨fun x y ⟨hab, hk, hsym⟩ ↦ ⟨hab, hk, ?_⟩⟩
    exact hsym.trans (Sym2.eq_swap (a := x) (b := y))
  eq_or_eq_of_isLink_of_isLink := by
    rintro ⟨a, b, k⟩ x y v w ⟨_, _, h₁⟩ ⟨_, _, h₂⟩
    have hxyvw : s(x, y) = s(v, w) := h₁.symm.trans h₂
    rw [Sym2.eq_iff] at hxyvw
    rcases hxyvw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  edge_mem_iff_exists_isLink := by
    rintro ⟨a, b, k⟩
    simp only [mem_ofPred_eq]
    exact ⟨fun ⟨hab, hk⟩ ↦ ⟨a, b, hab, hk, rfl⟩, fun ⟨_, _, hab, hk, _⟩ ↦ ⟨hab, hk⟩⟩
  left_mem_of_isLink _ _ _ _ := mem_univ _

/-- Unfolding characterization of `multigraphOfWeight` on links. -/
theorem multigraphOfWeight_def (m : ℕ) (μ : Fin m → Fin m → ℕ)
    (e : Fin m × Fin m × ℕ) (x y : Fin m) :
    (multigraphOfWeight m μ).IsLink e x y ↔
      e.1 ≤ e.2.1 ∧ e.2.2 < μ e.1 e.2.1 ∧ s(e.1, e.2.1) = s(x, y) := by
  rcases e with ⟨a, b, k⟩
  rfl

/-- Link characterization for `multigraphOfWeight`. -/
@[simp, grind =]
theorem multigraphOfWeight_isLink {m : ℕ} {μ : Fin m → Fin m → ℕ}
    {a b : Fin m} {k : ℕ} {x y : Fin m} :
    (multigraphOfWeight m μ).IsLink (a, b, k) x y ↔
      a ≤ b ∧ k < μ a b ∧ s(a, b) = s(x, y) := by
  rfl

/-- Ordered link characterization for `multigraphOfWeight`: when `x ≤ y`, `(a, b, k)` links `x`
and `y` if and only if `a = x`, `b = y`, and `k < μ x y`. -/
theorem multigraphOfWeight_isLink_of_le {m : ℕ} {μ : Fin m → Fin m → ℕ}
    {a b : Fin m} {k : ℕ} {x y : Fin m} (hxy : x ≤ y) :
    (multigraphOfWeight m μ).IsLink (a, b, k) x y ↔ a = x ∧ b = y ∧ k < μ x y := by
  rw [multigraphOfWeight_isLink, Sym2.eq_iff]
  constructor
  · rintro ⟨hab, hk, ⟨rfl, rfl⟩ | ⟨hay, hbx⟩⟩
    · exact ⟨rfl, rfl, hk⟩
    · have hxy_eq : x = y := le_antisymm hxy (hbx ▸ hay ▸ hab)
      have hax : a = x := hay.trans hxy_eq.symm
      have hby : b = y := hbx.trans hxy_eq
      exact ⟨hax, hby, hax ▸ hby ▸ hk⟩
  · rintro ⟨rfl, rfl, hk⟩
    exact ⟨hxy, hk, Or.inl ⟨rfl, rfl⟩⟩

/-- The vertex set of `multigraphOfWeight m μ` is `Set.univ`. -/
@[simp, grind =]
theorem vertexSet_multigraphOfWeight (m : ℕ) (μ : Fin m → Fin m → ℕ) :
    V(multigraphOfWeight m μ) = Set.univ := by
  rfl

/-- Edge-set membership characterization for `multigraphOfWeight m μ`. -/
@[simp, grind =]
theorem mem_edgeSet_multigraphOfWeight {m : ℕ} {μ : Fin m → Fin m → ℕ}
    {e : Fin m × Fin m × ℕ} :
    e ∈ E(multigraphOfWeight m μ) ↔ e.1 ≤ e.2.1 ∧ e.2.2 < μ e.1 e.2.1 := by
  rfl

/-- Canonical left endpoint of an edge in `multigraphOfWeight m μ`. -/
@[simp, grind =]
theorem edgeMin_multigraphOfWeight {m : ℕ} {μ : Fin m → Fin m → ℕ}
    (e : E(multigraphOfWeight m μ)) :
    edgeMin (multigraphOfWeight m μ) e = e.1.1 := by
  rcases e with ⟨⟨a, b, k⟩, he⟩
  obtain ⟨hab, hk⟩ := mem_edgeSet_multigraphOfWeight.mp he
  exact edgeMin_eq_of_isLink hab (multigraphOfWeight_isLink.mpr ⟨hab, hk, rfl⟩)

/-- Canonical right endpoint of an edge in `multigraphOfWeight m μ`. -/
@[simp, grind =]
theorem edgeMax_multigraphOfWeight {m : ℕ} {μ : Fin m → Fin m → ℕ}
    (e : E(multigraphOfWeight m μ)) :
    edgeMax (multigraphOfWeight m μ) e = e.1.2.1 := by
  rcases e with ⟨⟨a, b, k⟩, he⟩
  obtain ⟨hab, hk⟩ := mem_edgeSet_multigraphOfWeight.mp he
  exact edgeMax_eq_of_isLink hab (multigraphOfWeight_isLink.mpr ⟨hab, hk, rfl⟩)

private def edgeTripleEmb {m : ℕ} (a b : Fin m) : ℕ ↪ Fin m × Fin m × ℕ where
  toFun k := (a, b, k)
  inj' _ _ h := (Prod.mk.inj (Prod.mk.inj h).2).2

private theorem disjoint_map_edgeTripleEmb {m : ℕ} {a₁ b₁ a₂ b₂ : Fin m} {n₁ n₂ : ℕ}
    (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    Disjoint ((Finset.range n₁).map (edgeTripleEmb a₁ b₁))
      ((Finset.range n₂).map (edgeTripleEmb a₂ b₂)) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [Finset.mem_map] at hx₁ hx₂
  obtain ⟨k₁, _, h₁⟩ := hx₁
  obtain ⟨k₂, _, h₂⟩ := hx₂
  have heq : (a₁, b₁, k₁) = (a₂, b₂, k₂) := h₁.trans h₂.symm
  exact hne (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).1)

/-- Explicit `Finset` of edges of `multigraphOfWeight m μ`. -/
private def multigraphOfWeightEdgeFinset (m : ℕ) (μ : Fin m → Fin m → ℕ) :
    Finset (Fin m × Fin m × ℕ) :=
  (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≤ p.2).biUnion fun p ↦
    (Finset.range (μ p.1 p.2)).map (edgeTripleEmb p.1 p.2)

private theorem coe_multigraphOfWeightEdgeFinset (m : ℕ) (μ : Fin m → Fin m → ℕ) :
    (↑(multigraphOfWeightEdgeFinset m μ) : Set (Fin m × Fin m × ℕ)) =
      E(multigraphOfWeight m μ) := by
  ext ⟨a, b, k⟩
  rw [Finset.mem_coe, multigraphOfWeightEdgeFinset, Finset.mem_biUnion,
    mem_edgeSet_multigraphOfWeight]
  constructor
  · rintro ⟨⟨a', b'⟩, hp, hmem⟩
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_map] at hmem
    obtain ⟨k', hk', hmk⟩ := hmem
    rw [Finset.mem_range] at hk'
    change (a', b', k') = (a, b, k) at hmk
    obtain ⟨ha, hbk⟩ := Prod.mk.inj hmk
    obtain ⟨hb, hk⟩ := Prod.mk.inj hbk
    exact ⟨ha ▸ hb ▸ hp.2, ha ▸ hb ▸ hk ▸ hk'⟩
  · rintro ⟨hab, hk⟩
    refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, ?_⟩
    exact Finset.mem_map.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩

/-- The edge set of `multigraphOfWeight m μ` is finite. -/
theorem finite_edgeSet_multigraphOfWeight (m : ℕ) (μ : Fin m → Fin m → ℕ) :
    E(multigraphOfWeight m μ).Finite := by
  rw [← coe_multigraphOfWeightEdgeFinset m μ]
  exact Finset.finite_toSet _

/-- Right degree formula for `multigraphOfWeight m μ`. -/
@[simp, grind =]
theorem rightDegree_multigraphOfWeight (m : ℕ) (μ : Fin m → Fin m → ℕ) (i : Fin m) :
    rightDegree (multigraphOfWeight m μ) i =
      ∑ j : Fin m, if i ≤ j then μ i j else 0 := by
  let S : Finset (Fin m × Fin m × ℕ) :=
    (Finset.univ.filter fun j : Fin m ↦ i ≤ j).biUnion fun j ↦
      (Finset.range (μ i j)).map (edgeTripleEmb i j)
  have hS : (↑S : Set (Fin m × Fin m × ℕ)) =
      rightIncidenceSet (multigraphOfWeight m μ) i := by
    ext ⟨a, b, k⟩
    rw [Finset.mem_coe, Finset.mem_biUnion, mem_rightIncidenceSet]
    constructor
    · rintro ⟨j, hj, hmem⟩
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_map] at hmem
      obtain ⟨k', hk', hmk⟩ := hmem
      rw [Finset.mem_range] at hk'
      change (i, j, k') = (a, b, k) at hmk
      obtain ⟨ha, hbk⟩ := Prod.mk.inj hmk
      obtain ⟨hb, hk⟩ := Prod.mk.inj hbk
      exact ⟨j, hj.2, (multigraphOfWeight_isLink_of_le hj.2).mpr
        ⟨ha.symm, hb.symm, hk ▸ hk'⟩⟩
    · rintro ⟨v, hiv, hlink⟩
      obtain ⟨ha, hb, hk⟩ := (multigraphOfWeight_isLink_of_le hiv).mp hlink
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiv⟩, ?_⟩
      exact Finset.mem_map.mpr ⟨k, Finset.mem_range.mpr hk, Prod.ext ha.symm (Prod.ext hb.symm rfl)⟩
  rw [rightDegree_def, ← hS, Set.ncard_coe_finset]
  dsimp only [S]
  rw [Finset.card_biUnion]
  · simp only [Finset.card_map, Finset.card_range, Finset.sum_filter]
  · intro j₁ _ j₂ _ hne
    exact disjoint_map_edgeTripleEmb fun h ↦ hne (Prod.mk.inj h).2

/-- Left degree formula for `multigraphOfWeight m μ`. -/
@[simp, grind =]
theorem leftDegree_multigraphOfWeight (m : ℕ) (μ : Fin m → Fin m → ℕ) (j : Fin m) :
    leftDegree (multigraphOfWeight m μ) j =
      ∑ i : Fin m, if i ≤ j then μ i j else 0 := by
  let S : Finset (Fin m × Fin m × ℕ) :=
    (Finset.univ.filter fun i : Fin m ↦ i ≤ j).biUnion fun i ↦
      (Finset.range (μ i j)).map (edgeTripleEmb i j)
  have hS : (↑S : Set (Fin m × Fin m × ℕ)) =
      leftIncidenceSet (multigraphOfWeight m μ) j := by
    ext ⟨a, b, k⟩
    rw [Finset.mem_coe, Finset.mem_biUnion, mem_leftIncidenceSet]
    constructor
    · rintro ⟨i, hi, hmem⟩
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_map] at hmem
      obtain ⟨k', hk', hmk⟩ := hmem
      rw [Finset.mem_range] at hk'
      change (i, j, k') = (a, b, k) at hmk
      obtain ⟨ha, hbk⟩ := Prod.mk.inj hmk
      obtain ⟨hb, hk⟩ := Prod.mk.inj hbk
      exact ⟨i, hi.2, (multigraphOfWeight_isLink_of_le hi.2).mpr
        ⟨ha.symm, hb.symm, hk ▸ hk'⟩⟩
    · rintro ⟨v, hvj, hlink⟩
      obtain ⟨ha, hb, hk⟩ := (multigraphOfWeight_isLink_of_le hvj).mp hlink
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩, ?_⟩
      exact Finset.mem_map.mpr ⟨k, Finset.mem_range.mpr hk, Prod.ext ha.symm (Prod.ext hb.symm rfl)⟩
  rw [leftDegree_def, ← hS, Set.ncard_coe_finset]
  dsimp only [S]
  rw [Finset.card_biUnion]
  · simp only [Finset.card_map, Finset.card_range, Finset.sum_filter]
  · intro i₁ _ i₂ _ hne
    exact disjoint_map_edgeTripleEmb fun h ↦ hne (Prod.mk.inj h).1

/-- Total number of edges in `multigraphOfWeight m μ`. -/
theorem ncard_edgeSet_multigraphOfWeight (m : ℕ) (μ : Fin m → Fin m → ℕ) :
    E(multigraphOfWeight m μ).ncard =
      ∑ i : Fin m, ∑ j : Fin m, if i ≤ j then μ i j else 0 := by
  rw [← sum_rightDegree_eq_ncard_edgeSet (finite_edgeSet_multigraphOfWeight m μ)]
  simp only [rightDegree_multigraphOfWeight]

/-- Total valency formula for `multigraphOfWeight m μ`: loops at `i` contribute `2 * μ i i` (once
in each sum), and off-diagonal pairs contribute once. -/
theorem degree_multigraphOfWeight (m : ℕ) (μ : Fin m → Fin m → ℕ) (i : Fin m) :
    (multigraphOfWeight m μ).degree i =
      (∑ j : Fin m, if i ≤ j then μ i j else 0) +
        (∑ j : Fin m, if j ≤ i then μ j i else 0) := by
  rw [← rightDegree_add_leftDegree_eq_degree_of_finite (finite_edgeSet_multigraphOfWeight m μ),
    rightDegree_multigraphOfWeight, leftDegree_multigraphOfWeight]

/-- Nest-freeness characterization for `multigraphOfWeight m μ` in terms of the support of the
multiplicity table `μ`. -/
theorem isNestFree_multigraphOfWeight_iff (m : ℕ) (μ : Fin m → Fin m → ℕ) :
    IsNestFree (multigraphOfWeight m μ) ↔
      ∀ i₁ j₁ i₂ j₂ : Fin m, i₁ ≤ j₁ → i₂ ≤ j₂ → 0 < μ i₁ j₁ → 0 < μ i₂ j₂ →
        ¬ (i₁ < i₂ ∧ j₂ < j₁) := by
  rw [isNestFree_iff_forall_coe]
  constructor
  · intro hG i₁ j₁ i₂ j₂ h₁ h₂ hμ₁ hμ₂
    let e₁ : E(multigraphOfWeight m μ) := ⟨(i₁, j₁, 0), ⟨h₁, hμ₁⟩⟩
    let e₂ : E(multigraphOfWeight m μ) := ⟨(i₂, j₂, 0), ⟨h₂, hμ₂⟩⟩
    simpa [e₁, e₂] using hG e₁ e₂
  · intro hμ e₁ e₂
    rcases e₁ with ⟨⟨i₁, j₁, k₁⟩, he₁⟩
    rcases e₂ with ⟨⟨i₂, j₂, k₂⟩, he₂⟩
    obtain ⟨h₁, hk₁⟩ := mem_edgeSet_multigraphOfWeight.mp he₁
    obtain ⟨h₂, hk₂⟩ := mem_edgeSet_multigraphOfWeight.mp he₂
    simpa using hμ i₁ j₁ i₂ j₂ h₁ h₂ (Nat.zero_lt_of_lt hk₁) (Nat.zero_lt_of_lt hk₂)

end MultigraphOfWeight

/-! ### Section 4: Path--Cycle Parity in Ordered Nest-Free Multigraphs -/

section PathCycleLemma

/-- Every element of `q.edgesAttach` belongs as a raw edge to `q.edges`. -/
private theorem val_mem_edges_of_mem_edgesAttach {α β : Type*} {H : Graph α β} {u v : α}
    (q : H.Walk u v) {e : E(H)} (he : e ∈ q.edgesAttach) : e.1 ∈ q.edges := by
  rw [← q.edgesAttach_unattach]
  exact List.mem_map_of_mem he

variable {α β : Type*} [LinearOrder α]

/-- An actual edge `e : E(H)` hugs a vertex `z` if `edgeMin H e < z < edgeMax H e`. -/
private def edgeHugs (H : Graph α β) (e : E(H)) (z : α) : Prop :=
  edgeMin H e < z ∧ z < edgeMax H e

/-- Along any walk `q : H.Walk u v` avoiding `z`, the number of traversed steps whose edge hugs `z`
is even if and only if `u` and `v` lie on the same side of `z`. -/
private theorem even_countP_edgeHugs_iff {H : Graph α β} {u v z : α}
    (q : H.Walk u v) (hz : z ∉ q.support) [DecidablePred (edgeHugs H · z)] :
    Even (q.edgesAttach.countP (fun e ↦ decide (edgeHugs H e z))) ↔ (u < z ↔ v < z) := by
  induction q with
  | nil => simp
  | @cons u w v e he p ih =>
    rw [Graph.Walk.support_cons, List.mem_cons, not_or] at hz
    obtain ⟨hzu, hzp⟩ := hz
    have hzw : z ≠ w := fun h ↦ hzp (h ▸ p.start_mem_support)
    let e' : E(H) := ⟨e, he.edge_mem⟩
    have hmin : edgeMin H e' = min u w := edgeMin_eq_min_of_isLink he
    have hmax : edgeMax H e' = max u w := edgeMax_eq_max_of_isLink he
    have hhug : edgeHugs H e' z ↔ ¬ (u < z ↔ w < z) := by
      unfold edgeHugs
      rw [hmin, hmax, min_lt_iff, lt_max_iff]
      have hu : u < z ∨ z < u := lt_or_gt_of_ne (Ne.symm hzu)
      have hw : w < z ∨ z < w := lt_or_gt_of_ne (Ne.symm hzw)
      rcases hu with hu | hu <;> rcases hw with hw | hw
      · have nzu : ¬ z < u := lt_asymm hu
        have nzw : ¬ z < w := lt_asymm hw
        tauto
      · have nwz : ¬ w < z := lt_asymm hw
        tauto
      · have nuz : ¬ u < z := lt_asymm hu
        tauto
      · have nuz : ¬ u < z := lt_asymm hu
        have nzw : ¬ w < z := lt_asymm hw
        tauto
    rw [Graph.Walk.edgesAttach_cons, List.countP_cons]
    split_ifs with hh
    · have hh' : edgeHugs H e' z := of_decide_eq_true hh
      rw [Nat.even_add_one, ih hzp]
      have hstep := hhug.mp hh'
      tauto
    · have hh' : ¬ edgeHugs H e' z := fun h ↦ hh (decide_eq_true h)
      rw [add_zero, ih hzp]
      have hstep : u < z ↔ w < z := not_not.mp (mt hhug.mpr hh')
      tauto

/-- A nonempty order-convex subset of `Fin k` is a closed interval `Finset.Icc (S.min' hne)
(S.max' hne)`. -/
private theorem eq_Icc_min'_max'_of_ordConnected {k : ℕ} {S : Finset (Fin k)}
    (hne : S.Nonempty)
    (hconv : ∀ ⦃i₁ i₂ i₃ : Fin k⦄, i₁ ≤ i₂ → i₂ ≤ i₃ → i₁ ∈ S → i₃ ∈ S → i₂ ∈ S) :
    S = Finset.Icc (S.min' hne) (S.max' hne) := by
  ext i
  rw [Finset.mem_Icc]
  exact ⟨fun hi ↦ ⟨S.min'_le i hi, S.le_max' i hi⟩,
    fun ⟨h₁, h₂⟩ ↦ hconv h₁ h₂ (S.min'_mem hne) (S.max'_mem hne)⟩

/-- Parity of endpoints of an odd-sized interval in `Fin k`. -/
private theorem min'_mod_two_eq_max'_mod_two_of_odd {k : ℕ} {S : Finset (Fin k)}
    (hne : S.Nonempty)
    (hconv : ∀ ⦃i₁ i₂ i₃ : Fin k⦄, i₁ ≤ i₂ → i₂ ≤ i₃ → i₁ ∈ S → i₃ ∈ S → i₂ ∈ S)
    (hodd : Odd S.card) :
    (S.min' hne).val % 2 = (S.max' hne).val % 2 := by
  have hIcc := eq_Icc_min'_max'_of_ordConnected hne hconv
  have hle : (S.min' hne).val ≤ (S.max' hne).val := S.min'_le _ (S.max'_mem hne)
  have hcard : S.card = (S.max' hne).val + 1 - (S.min' hne).val :=
    (congrArg Finset.card hIcc).trans (Fin.card_Icc (S.min' hne) (S.max' hne))
  rw [hcard] at hodd
  obtain ⟨m, hm⟩ := hodd
  omega

/-- **Path--Induced Bipartition Theorem**: in a nest-free ordered multigraph `H : Graph α β`, for
any path `p : H.Walk a b`, the induced subgraph on `{z ∈ V(H) | a ≤ z ∧ z ≤ b ∧ z ∉ p.support}` is
bipartite (2-colored by the parity of the first edge of `p` in product order hugging `z`). -/
theorem isBipartite_induce_of_isNestFree_of_path {H : Graph α β} (hH : IsNestFree H)
    {a b : α} {p : H.Walk a b} (hp : p.IsPath) :
    (H.induce {z ∈ V(H) | a ≤ z ∧ z ≤ b ∧ z ∉ p.support}).IsBipartite := by
  classical
  let S : Set α := {z ∈ V(H) | a ≤ z ∧ z ≤ b ∧ z ∉ p.support}
  have hstrict_bnd : ∀ z ∈ S, a < z ∧ z < b := by
    rintro z ⟨_, haz, hzb, hzp⟩
    have hne_a : a ≠ z := fun h ↦ hzp (h ▸ p.start_mem_support)
    have hne_b : z ≠ b := fun h ↦ hzp (h ▸ p.end_mem_support)
    exact ⟨lt_of_le_of_ne haz hne_a, lt_of_le_of_ne hzb hne_b⟩
  have hnodup_edges : p.edges.Nodup := (Graph.Walk.isTrail_def p).mp hp.isTrail
  have hnodup_attach : p.edgesAttach.Nodup := by
    rw [← p.edgesAttach_unattach] at hnodup_edges
    exact List.Nodup.of_map Subtype.val hnodup_edges
  let Ep := {e : E(H) // e ∈ p.edgesAttach}
  let key : Ep → α ×ₗ α ×ₗ ℕ := fun e ↦
    toLex (edgeMin H e.1, toLex (edgeMax H e.1, p.edgesAttach.idxOf e.1))
  have hkey_inj : Function.Injective key := by
    intro e₁ e₂ h
    have h' : (edgeMin H e₁.1, toLex (edgeMax H e₁.1, p.edgesAttach.idxOf e₁.1)) =
        (edgeMin H e₂.1, toLex (edgeMax H e₂.1, p.edgesAttach.idxOf e₂.1)) :=
      congrArg ofLex h
    have hidx : p.edgesAttach.idxOf e₁.1 = p.edgesAttach.idxOf e₂.1 := by
      have h'' := (Prod.mk.inj h').2
      exact (Prod.mk.inj (congrArg ofLex h'')).2
    have hlt₁ : p.edgesAttach.idxOf e₁.1 < p.edgesAttach.length :=
      List.idxOf_lt_length_of_mem e₁.2
    have hlt₂ : p.edgesAttach.idxOf e₂.1 < p.edgesAttach.length :=
      List.idxOf_lt_length_of_mem e₂.2
    have hval : e₁.1 = e₂.1 := by
      have hg₁ := List.getElem_idxOf hlt₁
      have hg₂ := List.getElem_idxOf hlt₂
      rw [← hg₁, ← hg₂]
      simp [hidx]
    exact Subtype.ext hval
  let S_keys : Finset (α ×ₗ α ×ₗ ℕ) :=
    p.edgesAttach.attach.toFinset.map ⟨key, hkey_inj⟩
  let k : ℕ := S_keys.card
  let iso : Fin k ≃o S_keys := S_keys.orderIsoOfFin rfl
  have hmem_im : ∀ i : Fin k, ∃ e : Ep, key e = (iso i).1 := by
    intro i
    have hi := (iso i).2
    rw [Finset.mem_map] at hi
    obtain ⟨e, _, he⟩ := hi
    exact ⟨e, he⟩
  let edgeAt : Fin k → Ep := fun i ↦ Classical.choose (hmem_im i)
  have hedgeAt_key : ∀ i : Fin k, key (edgeAt i) = (iso i).1 :=
    fun i ↦ Classical.choose_spec (hmem_im i)
  have hedgeAt_bij : Function.Bijective edgeAt := by
    refine ⟨fun i₁ i₂ h ↦ ?_, fun e ↦ ?_⟩
    · have hk : (iso i₁).1 = (iso i₂).1 := by rw [← hedgeAt_key i₁, ← hedgeAt_key i₂, h]
      exact iso.injective (Subtype.ext hk)
    · have he_mem : key e ∈ S_keys :=
        Finset.mem_map.mpr ⟨e, List.mem_toFinset.mpr (List.mem_attach _ e), rfl⟩
      let i : Fin k := iso.symm ⟨key e, he_mem⟩
      refine ⟨i, hkey_inj ?_⟩
      rw [hedgeAt_key i, show (iso i).1 = key e from congrArg Subtype.val (iso.apply_symm_apply _)]
  let edgeEquiv : Fin k ≃ Ep := Equiv.ofBijective edgeAt hedgeAt_bij
  have hmono_ends : ∀ ⦃i j : Fin k⦄, i ≤ j →
      edgeMin H (edgeAt i).1 ≤ edgeMin H (edgeAt j).1 ∧
        edgeMax H (edgeAt i).1 ≤ edgeMax H (edgeAt j).1 := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact ⟨le_rfl, le_rfl⟩
    have hkey_lt : key (edgeAt i) < key (edgeAt j) := by
      rw [hedgeAt_key i, hedgeAt_key j]
      exact iso.strictMono hlt
    have hcomp := (isNestFree_iff_forall_edge_comparable.mp hH) (edgeAt i).1 (edgeAt j).1
    rw [Prod.Lex.lt_iff] at hkey_lt
    rcases hkey_lt with hmin_lt | ⟨hmin_eq, hrest⟩
    · rcases hcomp with h₁ | ⟨h₂, _⟩
      · exact h₁
      · exact absurd h₂ (not_le_of_gt hmin_lt)
    · rw [Prod.Lex.lt_iff] at hrest
      rcases hrest with hmax_lt | ⟨hmax_eq, _⟩
      · exact ⟨hmin_eq.le, hmax_lt.le⟩
      · exact ⟨hmin_eq.le, hmax_eq.le⟩
  have hedge_ends_in_p : ∀ i : Fin k,
      edgeMin H (edgeAt i).1 ∈ p.support ∧ edgeMax H (edgeAt i).1 ∈ p.support := by
    intro i
    have he_mem : (edgeAt i).1.1 ∈ p.edges := val_mem_edges_of_mem_edgesAttach p (edgeAt i).2
    have hl := isLink_edgeMin_edgeMax H (edgeAt i).1
    exact ⟨p.mem_support_of_isLink_of_mem_edges hl he_mem,
      p.mem_support_of_isLink_of_mem_edges hl.symm he_mem⟩
  let I : α → Finset (Fin k) := fun z ↦ Finset.univ.filter fun i ↦ edgeHugs H (edgeAt i).1 z
  have hmem_I : ∀ {z : α} {i : Fin k},
      i ∈ I z ↔ edgeMin H (edgeAt i).1 < z ∧ z < edgeMax H (edgeAt i).1 := by
    intro z i
    change i ∈ Finset.univ.filter (fun i ↦ edgeHugs H (edgeAt i).1 z) ↔ _
    rw [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ i, h⟩⟩
  have hI_odd : ∀ z ∈ S, Odd (I z).card := by
    intro z hz
    obtain ⟨haz, hzb⟩ := hstrict_bnd z hz
    have hzp : z ∉ p.support := hz.2.2.2
    have heven_iff := even_countP_edgeHugs_iff p hzp
    have hnot_even : ¬ Even (p.edgesAttach.countP (fun e ↦ decide (edgeHugs H e z))) := by
      rw [heven_iff]
      intro hiff
      exact not_lt_of_ge hzb.le (hiff.mp haz)
    have hodd_cnt : Odd (p.edgesAttach.countP (fun e ↦ decide (edgeHugs H e z))) :=
      Nat.not_even_iff_odd.mp hnot_even
    have hcard_eq : (I z).card = p.edgesAttach.countP (fun e ↦ decide (edgeHugs H e z)) := by
      rw [List.countP_eq_length_filter]
      have hnodup_filt : (p.edgesAttach.filter (fun e ↦ decide (edgeHugs H e z))).Nodup :=
        hnodup_attach.filter _
      rw [← List.toFinset_card_of_nodup hnodup_filt]
      refine Finset.card_bij (fun i _ ↦ (edgeAt i).1) ?_ ?_ ?_
      · intro i hi
        have hhug : edgeHugs H (edgeAt i).1 z := hmem_I.mp hi
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨(edgeAt i).2, hhug⟩
      · intro i₁ _ i₂ _ h
        exact hedgeAt_bij.1 (Subtype.ext h)
      · intro e he
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
        let ep : Ep := ⟨e, he.1⟩
        refine ⟨edgeEquiv.symm ep, ?_, ?_⟩
        · rw [hmem_I]
          have heq : edgeAt (edgeEquiv.symm ep) = ep := edgeEquiv.apply_symm_apply ep
          rw [heq]
          exact he.2
        · have heq : edgeAt (edgeEquiv.symm ep) = ep := edgeEquiv.apply_symm_apply ep
          exact congrArg Subtype.val heq
    rwa [hcard_eq]
  have hI_nonempty : ∀ z ∈ S, (I z).Nonempty :=
    fun z hz ↦ Finset.card_pos.mp (Odd.pos (hI_odd z hz))
  have hI_conv : ∀ z, ∀ ⦃i₁ i₂ i₃ : Fin k⦄,
      i₁ ≤ i₂ → i₂ ≤ i₃ → i₁ ∈ I z → i₃ ∈ I z → i₂ ∈ I z := by
    intro z i₁ i₂ i₃ h₁₂ h₂₃ hi₁ hi₃
    rw [hmem_I] at hi₁ hi₃ ⊢
    exact ⟨lt_of_le_of_lt (hmono_ends h₂₃).1 hi₃.1, lt_of_lt_of_le hi₁.2 (hmono_ends h₁₂).2⟩
  let L : α → ℕ := fun z ↦
    if h : (I z).Nonempty then ((I z).min' h).val else 0
  let R : α → ℕ := fun z ↦
    if h : (I z).Nonempty then ((I z).max' h).val else 0
  have hL_eq_of_nonempty : ∀ {z : α} (hne : (I z).Nonempty), L z = ((I z).min' hne).val := by
    intro z hne
    change (if h : (I z).Nonempty then ((I z).min' h).val else 0) = _
    simp [hne]
  have hR_eq_of_nonempty : ∀ {z : α} (hne : (I z).Nonempty), R z = ((I z).max' hne).val := by
    intro z hne
    change (if h : (I z).Nonempty then ((I z).max' h).val else 0) = _
    simp [hne]
  have hLR_mod : ∀ z ∈ S, L z % 2 = R z % 2 := by
    intro z hz
    have hne := hI_nonempty z hz
    rw [hL_eq_of_nonempty hne, hR_eq_of_nonempty hne]
    exact min'_mod_two_eq_max'_mod_two_of_odd hne (hI_conv z) (hI_odd z hz)
  have hstep_lt : ∀ ⦃f : β⦄ ⦃u v : α⦄,
      H.IsLink f u v → u ∈ S → v ∈ S → u < v → L v = R u + 1 := by
    intro f u v hf hu hv huv
    let f' : E(H) := ⟨f, hf.edge_mem⟩
    have hfmin : edgeMin H f' = u := edgeMin_eq_of_isLink huv.le hf
    have hfmax : edgeMax H f' = v := edgeMax_eq_of_isLink huv.le hf
    have hne_u := hI_nonempty u hu
    have hne_v := hI_nonempty v hv
    let ru : Fin k := (I u).max' hne_u
    let lv : Fin k := (I v).min' hne_v
    rw [hL_eq_of_nonempty hne_v, hR_eq_of_nonempty hne_u]
    change lv.val = ru.val + 1
    have hru_mem : edgeMin H (edgeAt ru).1 < u ∧ u < edgeMax H (edgeAt ru).1 :=
      hmem_I.mp ((I u).max'_mem hne_u)
    have hlv_mem : edgeMin H (edgeAt lv).1 < v ∧ v < edgeMax H (edgeAt lv).1 :=
      hmem_I.mp ((I v).min'_mem hne_v)
    have hru_not_Iv : ¬ (edgeMin H (edgeAt ru).1 < v ∧ v < edgeMax H (edgeAt ru).1) := by
      intro hh
      have hnest : IsNest H (edgeAt ru).1.1 f'.1 := by
        rw [isNest_coe_iff, hfmin, hfmax]
        exact ⟨hru_mem.1, hh.2⟩
      exact hH _ _ hnest
    have hru_max_le_v : edgeMax H (edgeAt ru).1 ≤ v := by
      by_contra hgt
      exact hru_not_Iv ⟨hru_mem.1.trans huv, lt_of_not_ge hgt⟩
    have hru_lt_lv : ru < lv := by
      by_contra hge
      have hle : lv ≤ ru := le_of_not_gt hge
      have hmax_le : edgeMax H (edgeAt lv).1 ≤ edgeMax H (edgeAt ru).1 := (hmono_ends hle).2
      exact not_lt_of_ge (hmax_le.trans hru_max_le_v) hlv_mem.2
    have hno_between : ∀ m : Fin k, ¬ (ru < m ∧ m < lv) := by
      intro m ⟨hrm, hml⟩
      have hm_not_u : ¬ (edgeMin H (edgeAt m).1 < u ∧ u < edgeMax H (edgeAt m).1) :=
        fun hm ↦ not_le_of_gt hrm ((I u).le_max' m (hmem_I.mpr hm))
      have hm_not_v : ¬ (edgeMin H (edgeAt m).1 < v ∧ v < edgeMax H (edgeAt m).1) :=
        fun hm ↦ not_le_of_gt hml ((I v).min'_le m (hmem_I.mpr hm))
      have hm_max_gt_u : u < edgeMax H (edgeAt m).1 :=
        lt_of_lt_of_le hru_mem.2 (hmono_ends hrm.le).2
      have hm_min_ge_u : u ≤ edgeMin H (edgeAt m).1 :=
        not_lt.mp fun hlt ↦ hm_not_u ⟨hlt, hm_max_gt_u⟩
      have hm_min_ne_u : u ≠ edgeMin H (edgeAt m).1 :=
        fun heq ↦ hu.2.2.2 (heq ▸ (hedge_ends_in_p m).1)
      have hm_min_gt_u : u < edgeMin H (edgeAt m).1 :=
        lt_of_le_of_ne hm_min_ge_u hm_min_ne_u
      have hm_min_lt_v : edgeMin H (edgeAt m).1 < v :=
        lt_of_le_of_lt (hmono_ends hml.le).1 hlv_mem.1
      have hm_max_le_v : edgeMax H (edgeAt m).1 ≤ v :=
        not_lt.mp fun hgt ↦ hm_not_v ⟨hm_min_lt_v, hgt⟩
      have hm_max_ne_v : edgeMax H (edgeAt m).1 ≠ v :=
        fun heq ↦ hv.2.2.2 (heq ▸ (hedge_ends_in_p m).2)
      have hm_max_lt_v : edgeMax H (edgeAt m).1 < v :=
        lt_of_le_of_ne hm_max_le_v hm_max_ne_v
      have hnest : IsNest H f'.1 (edgeAt m).1.1 := by
        rw [isNest_coe_iff, hfmin, hfmax]
        exact ⟨hm_min_gt_u, hm_max_lt_v⟩
      exact hH _ _ hnest
    have hlt_val : ru.val < lv.val := hru_lt_lv
    by_contra hne_succ
    have hgt_succ : ru.val + 1 < lv.val := by omega
    let m : Fin k := ⟨ru.val + 1, lt_trans hgt_succ lv.isLt⟩
    exact hno_between m ⟨Nat.lt_succ_self ru.val, hgt_succ⟩
  have hno_loop_on_S : ∀ ⦃f : β⦄ ⦃u : α⦄, u ∈ S → ¬ H.IsLoopAt f u := by
    intro f u hu hloop
    obtain ⟨i, hi⟩ := hI_nonempty u hu
    obtain ⟨h₁, h₂⟩ := hmem_I.mp hi
    exact hH _ _ (isNest_of_isLink_of_isLoopAt h₁ h₂
      (isLink_edgeMin_edgeMax H (edgeAt i).1) hloop)
  -- Construct the explicit 2-coloring bipartition (A, B) of H.induce S
  let A : Set α := {z ∈ S | L z % 2 = 0}
  let B : Set α := {z ∈ S | L z % 2 = 1}
  rw [Graph.isBipartite_def]
  refine ⟨A, B, (Graph.isBipartiteWith_def _ A B).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [Set.disjoint_left]
    intro z hzA hzB
    have h0 : L z % 2 = 0 := hzA.2
    have h1 : L z % 2 = 1 := hzB.2
    omega
  · intro z hz
    rw [Graph.vertexSet_induce] at hz
    rcases Nat.mod_two_eq_zero_or_one (L z) with h0 | h1
    · exact Or.inl ⟨hz, h0⟩
    · exact Or.inr ⟨hz, h1⟩
  · intro f u v hlink
    rw [Graph.induce_isLink] at hlink
    obtain ⟨hf, hu, hv⟩ := hlink
    rcases lt_trichotomy u v with huv | rfl | hvu
    · have hstep := hstep_lt hf hu hv huv
      have hmod := hLR_mod u hu
      have hpar : L v % 2 = (L u + 1) % 2 := by
        rw [hstep, Nat.add_mod, ← hmod, ← Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one (L u) with h0 | h1
      · exact Or.inl ⟨⟨hu, h0⟩, ⟨hv, by omega⟩⟩
      · exact Or.inr ⟨⟨hu, h1⟩, ⟨hv, by omega⟩⟩
    · exact absurd hf (hno_loop_on_S hu)
    · have hstep := hstep_lt hf.symm hv hu hvu
      have hmod := hLR_mod v hv
      have hpar : L u % 2 = (L v + 1) % 2 := by
        rw [hstep, Nat.add_mod, ← hmod, ← Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one (L v) with h0 | h1
      · exact Or.inr ⟨⟨hu, by omega⟩, ⟨hv, h0⟩⟩
      · exact Or.inl ⟨⟨hu, by omega⟩, ⟨hv, h1⟩⟩

/-- **Ordered Path--Cycle Parity Theorem**: let `H : Graph α β` be a nest-free ordered multigraph
containing a path `p : H.Walk a b` and a vertex-disjoint cycle `c : H.Walk x x` whose vertices all
lie between `a` and `b` (`a ≤ v ≤ b`). Then `c` has even length. -/
theorem even_length_of_isNestFree_of_path_of_isCycle {H : Graph α β} (hH : IsNestFree H)
    {a b x : α} {p : H.Walk a b} (hp : p.IsPath) {c : H.Walk x x} (hc : c.IsCycle)
    (hdisj : Disjoint {v | v ∈ p.support} {v | v ∈ c.support})
    (hbnd : ∀ v ∈ c.support, a ≤ v ∧ v ≤ b) :
    Even c.length := by
  let S : Set α := {z ∈ V(H) | a ≤ z ∧ z ≤ b ∧ z ∉ p.support}
  have hpos : 0 < c.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp h0)
  have hsupp_S : ∀ v ∈ c.support, v ∈ S := by
    intro v hv
    refine ⟨c.support_subset_vertexSet_of_pos hpos v hv, (hbnd v hv).1, (hbnd v hv).2, ?_⟩
    exact fun hvp ↦ Set.disjoint_left.mp hdisj hvp hv
  have hle : H.induce S ≤ H := H.induce_le fun _ hz ↦ hz.1
  have hcedges : ∀ e, e ∈ c.edges → e ∈ E(H.induce S) := by
    intro e he
    obtain ⟨u, v, huv⟩ := H.exists_isLink_of_mem_edgeSet (c.edges_subset_edgeSet he)
    rw [Graph.edgeSet_induce]
    exact ⟨u, v, huv, hsupp_S u (c.mem_support_of_isLink_of_mem_edges huv he),
      hsupp_S v (c.mem_support_of_isLink_of_mem_edges huv.symm he)⟩
  let cS : (H.induce S).Walk x x := c.transfer hle hcedges
  have hcS : cS.IsCycle := (Graph.Walk.isCycle_transfer hle c hcedges).mpr hc
  have hBip : (H.induce S).IsBipartite := isBipartite_induce_of_isNestFree_of_path hH hp
  have heven : Even cS.length := Graph.isBipartite_iff_forall_isCycle_even.mp hBip cS hcS
  rwa [Graph.Walk.length_transfer] at heven

/-- **Path--Cycle Lemma on `Fin (n + 1)`**: let `P, C : Graph (Fin (n + 1)) β` be compatible,
vertex-disjoint subgraphs such that `P` contains a path from `0` to `Fin.last n`, `C` contains a
cycle `c`, and the union `P ∪ C` is nest-free. Then `c` is an even cycle. -/
theorem even_cycle_of_isNestFree_path_union_cycle {n : ℕ} {β : Type*}
    {P C : Graph (Fin (n + 1)) β} (hCompat : P.Compatible C) (hDisj : Disjoint V(P) V(C))
    {p : P.Walk 0 (Fin.last n)} (hp : p.IsPath) (h0 : (0 : Fin (n + 1)) ∈ V(P))
    {x : Fin (n + 1)} {c : C.Walk x x} (hc : c.IsCycle)
    (hNF : IsNestFree hCompat.union) :
    Even c.length := by
  let p' : hCompat.union.Walk 0 (Fin.last n) := p.mapLe hCompat.left_le_union
  let c' : hCompat.union.Walk x x := c.mapLe hCompat.right_le_union
  have hp' : p'.IsPath := (Graph.Walk.isPath_mapLe hCompat.left_le_union p).mpr hp
  have hc' : c'.IsCycle := (Graph.Walk.isCycle_mapLe hCompat.right_le_union c).mpr hc
  have hc_pos : 0 < c.length :=
    Nat.pos_of_ne_zero fun hlen ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp hlen)
  have hdisj_supp : Disjoint {v | v ∈ p'.support} {v | v ∈ c'.support} := by
    refine hDisj.mono ?_ ?_
    · intro v hv
      rw [Set.mem_ofPred_eq, Graph.Walk.support_mapLe_eq_support] at hv
      exact p.support_subset_vertexSet h0 v hv
    · intro v hv
      rw [Set.mem_ofPred_eq, Graph.Walk.support_mapLe_eq_support] at hv
      exact c.support_subset_vertexSet_of_pos hc_pos v hv
  have hbnd : ∀ v ∈ c'.support, (0 : Fin (n + 1)) ≤ v ∧ v ≤ Fin.last n :=
    fun v _ ↦ ⟨Fin.zero_le v, Fin.le_last v⟩
  simpa [c'] using even_length_of_isNestFree_of_path_of_isCycle hNF hp' hc' hdisj_supp hbnd

/-- Non-degenerate intended-domain witness on `Fin 8`: the 3-edge path `0 -- 2 -- 5 -- 7` and the
vertex-disjoint 4-cycle `1 -- 3 -- 6 -- 4 -- 1` have nest-free union with ordered edge chain
`(0, 2) ≤ (1, 3) ≤ (1, 4) ≤ (2, 5) ≤ (3, 6) ≤ (4, 6) ≤ (5, 7)`, jointly inhabiting every
hypothesis of `even_cycle_of_isNestFree_path_union_cycle`. -/
theorem exists_isNestFree_path_union_four_cycle :
    ∃ (P C : Graph (Fin 8) (Fin 8 × Fin 8 × ℕ)) (hCompat : P.Compatible C)
      (p : P.Walk 0 (Fin.last 7)) (c : C.Walk 1 1),
      Disjoint V(P) V(C) ∧ p.IsPath ∧ (0 : Fin 8) ∈ V(P) ∧
        c.IsCycle ∧ c.length = 4 ∧ IsNestFree hCompat.union := by
  let μ : Fin 8 → Fin 8 → ℕ := fun i j ↦
    if (i, j) ∈ ({(0, 2), (1, 3), (1, 4), (2, 5), (3, 6), (4, 6), (5, 7)} : Finset (Fin 8 × Fin 8))
    then 1 else 0
  let H := multigraphOfWeight 8 μ
  let VP : Set (Fin 8) := {0, 2, 5, 7}
  let VC : Set (Fin 8) := {1, 3, 4, 6}
  let P := H.induce VP
  let C := H.induce VC
  have hP_le : P ≤ H := H.induce_le (subset_univ VP)
  have hC_le : C ≤ H := H.induce_le (subset_univ VC)
  let hCompat : P.Compatible C := Graph.Compatible.of_le_le hP_le hC_le
  have hNF_H : IsNestFree H := (isNestFree_multigraphOfWeight_iff 8 μ).mpr (by decide)
  have hNF_U : IsNestFree hCompat.union :=
    hNF_H.mono (hCompat.union_le_iff.mpr ⟨hP_le, hC_le⟩)
  have hl02 : P.IsLink (0, 2, 0) 0 2 := by simp [P, H, μ, VP]
  have hl25 : P.IsLink (2, 5, 0) 2 5 := by simp [P, H, μ, VP]
  have hl57 : P.IsLink (5, 7, 0) 5 (Fin.last 7) := by
    change (H.induce VP).IsLink (5, 7, 0) 5 7
    simp [H, μ, VP]
  let p : P.Walk 0 (Fin.last 7) := .cons _ hl02 (.cons _ hl25 (.cons _ hl57 .nil))
  have hl13 : C.IsLink (1, 3, 0) 1 3 := by simp [C, H, μ, VC]
  have hl36 : C.IsLink (3, 6, 0) 3 6 := by simp [C, H, μ, VC]
  have hl64 : C.IsLink (4, 6, 0) 6 4 := by
    refine ⟨?_, by simp [VC], by simp [VC]⟩
    exact (multigraphOfWeight_isLink.mpr ⟨by decide, by simp [μ], by decide⟩)
  have hl41 : C.IsLink (1, 4, 0) 4 1 := by
    refine ⟨?_, by simp [VC], by simp [VC]⟩
    exact (multigraphOfWeight_isLink.mpr ⟨by decide, by simp [μ], by decide⟩)
  let c : C.Walk 1 1 := .cons _ hl13 (.cons _ hl36 (.cons _ hl64 (.cons _ hl41 .nil)))
  refine ⟨P, C, hCompat, p, c, ?_, ?_, by simp [P, VP], ?_, by simp [c], hNF_U⟩
  · rw [Graph.vertexSet_induce, Graph.vertexSet_induce, Set.disjoint_left]
    intro v hvP hvC
    simp only [VP, VC, mem_insert_iff, mem_singleton_iff] at hvP hvC
    omega
  · simp [p, Graph.Walk.isPath_def]
  · simp [c, Graph.Walk.cons_isCycle_iff, Graph.Walk.isPath_def]

end PathCycleLemma

end Papers.arxiv_2503_22043
