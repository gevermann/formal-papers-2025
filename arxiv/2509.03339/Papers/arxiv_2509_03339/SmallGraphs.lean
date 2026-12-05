module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khyodeno Mozhui, Tithi Dwary, K. V.
   Krishna, "Line Graphs of Non-Word-Representable Graphs are Not Always
   Non-Word-Representable", arXiv:2509.03339, https://arxiv.org/abs/2509.03339. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WordRepresentable.Basic
public import PaperLib.Combinatorics.WordRepresentable.Characterization
public import PaperLib.Combinatorics.WordRepresentable.CyclicOrder
public import PaperLib.Combinatorics.WordRepresentable.Orientation
public import PaperLib.Combinatorics.WordRepresentable.Uniformization
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.List.Rotate
import Mathlib.Tactic.FinCases

/-!
# Iterated Line Graphs and Non-Word-Representable Small Line Graphs

Formalization of the iterated line graph definitions and Section 2 of Mozhui, Dwary, and Krishna
(`arXiv:2509.03339v1`), verified strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `IteratedLineGraphVert`, `iteratedLineGraph`: iterated line graph $L^k(G)$ with $L^0(G) = G$,
  $L^1(G) = L(G)$, and $L^{k+1}(G) = L(L^k(G))$.
* `graphK4Prime`: the 5-vertex, 7-edge graph $K_4'$ obtained by attaching a pendant vertex to
  $K_4$.
* `isWordRepresentable_lineGraph_top_four`: word-representability of $L(K_4)$.
* `not_isWordRepresentable_lineGraph_graphK4Prime`: non-word-representability of $L(K_4')$.
* `not_isWordRepresentable_lineGraph_of_isContained_graphK4Prime`,
  `not_isWordRepresentable_lineGraph_top_of_card_ge_five`,
  `not_isWordRepresentable_lineGraph_top_fin`:
  subgraph obstruction and non-word-representability of $L(K_n)$ for $n \ge 5$.
* `not_isWordRepresentable_lineGraph_of_connected_of_isIndContained_top_four`: every connected graph
  on at least five vertices containing $K_4$ as an induced subgraph has a non-word-representable
  line graph.
* `not_isWordRepresentable_iteratedLineGraph_of_connected_card_six_degree_ge_four`: for every
  connected 6-vertex graph containing a vertex of degree at least 4, $L^k(G)$ is
  non-word-representable for all $k \ge 2$.
* `graphW5Prime`, `graphA`: the 6-vertex, 9-edge wheel-minus-spoke graph $W_5'$ and the 7-vertex,
  12-edge graph $A$.
* `counterexample_prop_1_not_adj`, `counterexample_prop_1_not_adj_self`,
  `counterexample_prop_1_triangle`, `cyclicExistsOrder_and_symm_of_not_adj_repaired`,
  `xor_cyclicForallOrder_of_triangle_repaired`, `semiTransitive_four_cycle_orientation`:
  counterexamples to literal `Proposition \ref{prop_1}` without $k$-uniformity (and for $b = c$),
  repaired $k$-uniform cyclic word-order trichotomy, and 4-cycle orientation forcing.
* `lineGraph_graphW5Prime_claim_rim_arcs`, `not_isWordRepresentable_lineGraph_graphW5Prime`:
  non-word-representability of $L(W_5')$ via $k$-uniform clique block analysis and first-occurrence
  semi-transitive orientation forcing.
* `graphW5Prime_isContained_graphA`, `not_isWordRepresentable_lineGraph_graphA`,
  `graphA_not_isWordRepresentable`: non-word-representability of both $A$ and $L(A)$.

## Source correspondence

* Section 1, p. 2 (`L^1(G) = L(G)`, `L^{k+1}(G) = L(L^k(G))`):
  `IteratedLineGraphVert`, `iteratedLineGraph`, `iteratedLineGraph_one`, `iteratedLineGraph_succ`.
* Section 2, p. 2 (`L(K_4)` word-representable; Fig. 1 `K_4'`; Lemma 1; `L(K_n)` for `n ≥ 5`):
  `isWordRepresentable_lineGraph_top_four`, `graphK4Prime`,
  `not_isWordRepresentable_lineGraph_graphK4Prime`,
  `not_isWordRepresentable_lineGraph_of_isContained_graphK4Prime`,
  `not_isWordRepresentable_lineGraph_top_of_card_ge_five`,
  `not_isWordRepresentable_lineGraph_top_fin`.
* Section 2, Remark 1 & p. 3 (`L^k(G)` for `k ≥ 2` on connected 6-vertex graphs with max degree
  `≥ 4`): `not_isWordRepresentable_lineGraph_of_connected_of_isIndContained_top_four`,
  `not_isWordRepresentable_iteratedLineGraph_of_connected_card_six_degree_ge_four`.
* Section 2, Figs. 3–5 (`A`, `W_5'`, `L(W_5')`), Notation 1, Proposition 1, Lemma 2, Theorem 1,
  and Claim: `graphA`, `graphW5Prime`, `counterexample_prop_1_not_adj`,
  `counterexample_prop_1_not_adj_self`, `counterexample_prop_1_triangle`,
  `cyclicExistsOrder_and_symm_of_not_adj_repaired`, `xor_cyclicForallOrder_of_triangle_repaired`,
  `semiTransitive_four_cycle_orientation`, `lineGraph_graphW5Prime_claim_rim_arcs`,
  `not_isWordRepresentable_lineGraph_graphW5Prime`, `graphW5Prime_isContained_graphA`,
  `not_isWordRepresentable_lineGraph_graphA`, `graphA_not_isWordRepresentable`.

## Formalization Notes

* `Proposition \ref{prop_1}` (`Line_Graphs_arxiv.tex`, lines 260–266): omits the hypotheses that
  $w$ is $k$-uniform and (in the first bullet) that $b \ne c$. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2509_03339

open SimpleGraph

/-! ### 1. Iterated Line Graphs -/

universe u

/-- Bundled vertex type and simple graph for the `k`-th iterated line graph of `G`. -/
@[expose] def iteratedLineGraphPair {V : Type u} (G : SimpleGraph V) :
    ℕ → Σ W : Type u, SimpleGraph W
  | 0 => ⟨V, G⟩
  | k + 1 => ⟨(iteratedLineGraphPair G k).2.edgeSet, (iteratedLineGraphPair G k).2.lineGraph⟩

/-- Vertex type of the `k`-th iterated line graph of `G`, with `0 ↦ V` and
`k + 1 ↦ (iteratedLineGraph G k).edgeSet`. -/
@[expose] def IteratedLineGraphVert {V : Type u} (G : SimpleGraph V) (k : ℕ) : Type u :=
  (iteratedLineGraphPair G k).1

/-- The `k`-th iterated line graph of `G`, satisfying `iteratedLineGraph G 0 = G`,
`iteratedLineGraph G 1 = G.lineGraph`, and
`iteratedLineGraph G (k + 1) = (iteratedLineGraph G k).lineGraph`. -/
@[expose] def iteratedLineGraph {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph (IteratedLineGraphVert G k) :=
  (iteratedLineGraphPair G k).2

/-- The `0`-th iterated line graph of `G` is `G` itself. -/
@[simp] theorem iteratedLineGraph_zero {V : Type u} (G : SimpleGraph V) :
    iteratedLineGraph G 0 = G := rfl

/-- The `1`-st iterated line graph of `G` is `G.lineGraph`. -/
@[simp] theorem iteratedLineGraph_one {V : Type u} (G : SimpleGraph V) :
    iteratedLineGraph G 1 = G.lineGraph := rfl

/-- The `(k + 1)`-st iterated line graph is the line graph of the `k`-th iterated line graph. -/
@[simp] theorem iteratedLineGraph_succ {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    iteratedLineGraph G (k + 1) = (iteratedLineGraph G k).lineGraph := rfl

/-! ### 2. Word-Representability of $L(K_4)$ and Non-Word-Representability of $L(K_4')$ -/

/-- The line graph of the 4-vertex complete graph is word-representable. -/
theorem isWordRepresentable_lineGraph_top_four :
    (⊤ : SimpleGraph (Fin 4)).lineGraph.IsWordRepresentable := by
  let e01 : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(0, 1), by decide⟩
  let e23 : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(2, 3), by decide⟩
  let e02 : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(0, 2), by decide⟩
  let e13 : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(1, 3), by decide⟩
  let e03 : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(0, 3), by decide⟩
  let e12 : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(1, 2), by decide⟩
  let w : List (⊤ : SimpleGraph (Fin 4)).edgeSet :=
    [e01, e23, e02, e13, e03, e12, e23, e01, e13, e02, e12, e03]
  refine ⟨2, by omega, w, List.isKUniform_iff_count.2 fun x ↦ ?_, fun x ↦ ?_, fun a b _ ↦ ?_⟩
  · fin_cases x <;> decide
  · fin_cases x <;> decide
  · rw [lineGraph_adj_iff_exists, List.alternatesIn_iff_filter]
    fin_cases a <;> fin_cases b <;> decide

/-- The 5-vertex graph $K_4'$ consisting of a 4-clique on `{0, 1, 2, 3}` and a pendant vertex `4`
adjacent solely to `0`. -/
def graphK4Prime : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ((u ≠ 4 ∧ v ≠ 4) ∨ (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equation for `graphK4Prime`. -/
lemma graphK4Prime_def :
    graphK4Prime =
      { Adj := fun u v : Fin 5 ↦ u ≠ v ∧ ((u ≠ 4 ∧ v ≠ 4) ∨ (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `graphK4Prime`. -/
@[simp, grind =]
theorem graphK4Prime_adj (u v : Fin 5) :
    graphK4Prime.Adj u v ↔ u ≠ v ∧ ((u ≠ 4 ∧ v ≠ 4) ∨ (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0)) := by
  rfl

/-- Decidability of adjacency in `graphK4Prime`. -/
instance instDecidableRelGraphK4PrimeAdj : DecidableRel graphK4Prime.Adj :=
  fun u v ↦ decidable_of_iff' _ (graphK4Prime_adj u v)

/-- Decidability of adjacency in `graphK4Prime.lineGraph`. -/
instance instDecidableRelLineGraphGraphK4PrimeAdj :
    DecidableRel graphK4Prime.lineGraph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ lineGraph_adj_iff_exists

/-- `graphK4Prime` has exactly 7 edges. -/
theorem card_edgeSet_graphK4Prime :
    Fintype.card graphK4Prime.edgeSet = 7 := by decide

private lemma beq_inst_eq {α : Type*} {b₁ b₂ : BEq α}
    (h₁ : @LawfulBEq α b₁) (h₂ : @LawfulBEq α b₂) : b₁ = b₂ := by
  cases b₁ with | mk f₁ => cases b₂ with | mk f₂ =>
    congr; funext x y
    exact Bool.eq_iff_iff.2 ((@beq_iff_eq α ⟨f₁⟩ h₁ x y).trans (@beq_iff_eq α ⟨f₂⟩ h₂ x y).symm)

private lemma mem_of_isKUniform_pos {α : Type*} {w : List α} {k : ℕ}
    (hunif : w.IsKUniform k) (hk : 1 ≤ k) (x : α) : x ∈ w :=
  hunif.mem hk x

private lemma order_three_lt {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (a < b ∧ b < c) ∨ (a < c ∧ c < b) ∨ (b < a ∧ a < c) ∨
      (b < c ∧ c < a) ∨ (c < a ∧ a < b) ∨ (c < b ∧ b < a) := by
  omega

private lemma firstOccurrenceOrientation_adj_of_head {V : Type*}
    {G : SimpleGraph V} {w : List V} {s v : V}
    (hhead : w.head? = some s) (hadj : G.Adj s v) :
    (Digraph.firstOccurrenceOrientation G w).Adj s v := by
  classical
  rw [Digraph.firstOccurrenceOrientation_adj]
  obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.1 hhead
  exact ⟨hadj, by simp [hadj.ne]⟩

private lemma head_rotate_idxOf {α : Type*} [BEq α] [LawfulBEq α]
    {w : List α} {a : α} (ha : a ∈ w) :
    (w.rotate (w.idxOf a)).head? = some a := by
  have hlt : w.idxOf a < w.length := List.idxOf_lt_length_of_mem ha
  have hne : w.rotate (w.idxOf a) ≠ [] :=
    fun h ↦ List.not_mem_nil (List.rotate_eq_nil_iff.1 h ▸ ha)
  rw [List.head?_eq_some_head hne, List.head_eq_getElem]
  simp [Nat.mod_eq_of_lt hlt]

private lemma firstOccurrenceOrientation_adj_of_idxOf_lt {V : Type*}
    {b : BEq V} [hb : @LawfulBEq V b] {G : SimpleGraph V} {w : List V} {u v : V}
    (hadj : G.Adj u v) (hlt : @List.idxOf V b u w < @List.idxOf V b v w) :
    (Digraph.firstOccurrenceOrientation G w).Adj u v := by
  classical
  rw [Digraph.firstOccurrenceOrientation_adj]
  refine ⟨hadj, ?_⟩
  rwa [beq_inst_eq (inferInstance : @LawfulBEq V instBEqOfDecidableEq) hb]

private lemma lineGraph_graphK4Prime_step_contra
    {D : Digraph graphK4Prime.edgeSet}
    (hD : D.IsSemiTransitiveOrientationOf graphK4Prime.lineGraph)
    (e04 a01 a02 a03 a13 : graphK4Prime.edgeSet)
    (h04_01 : D.Adj e04 a01) (h01_02 : D.Adj a01 a02) (h02_03 : D.Adj a02 a03)
    (hadj_03_13 : graphK4Prime.lineGraph.Adj a03 a13)
    (hadj_13_01 : graphK4Prime.lineGraph.Adj a13 a01)
    (hnot_02_13 : ¬ graphK4Prime.lineGraph.Adj a02 a13)
    (hadj_03_04 : graphK4Prime.lineGraph.Adj a03 e04)
    (hadj_04_01 : graphK4Prime.lineGraph.Adj e04 a01)
    (hnot_13_04 : ¬ graphK4Prime.lineGraph.Adj a13 e04) : False := by
  obtain ⟨h01_13, h13_03⟩ :=
    hD.eq_of_four_cycle h01_02 h02_03 hadj_03_13 hadj_13_01 (.inr hnot_02_13)
  obtain ⟨h01_04, -⟩ :=
    hD.eq_of_four_cycle h01_13 h13_03 hadj_03_04 hadj_04_01 (.inr hnot_13_04)
  exact hD.isOrientationOf.isOriented.not_adj_symm h04_01 h01_04

/-- The line graph of `graphK4Prime` ($L(K_4')$) is non-word-representable. -/
theorem not_isWordRepresentable_lineGraph_graphK4Prime :
    ¬ graphK4Prime.lineGraph.IsWordRepresentable := by
  intro hwr
  obtain ⟨k, hk, w₀, hunif₀, hw₀⟩ := hwr
  let e01 : graphK4Prime.edgeSet := ⟨s(0, 1), by decide⟩
  let e02 : graphK4Prime.edgeSet := ⟨s(0, 2), by decide⟩
  let e03 : graphK4Prime.edgeSet := ⟨s(0, 3), by decide⟩
  let e04 : graphK4Prime.edgeSet := ⟨s(0, 4), by decide⟩
  let e12 : graphK4Prime.edgeSet := ⟨s(1, 2), by decide⟩
  let e13 : graphK4Prime.edgeSet := ⟨s(1, 3), by decide⟩
  let e23 : graphK4Prime.edgeSet := ⟨s(2, 3), by decide⟩
  let w := w₀.rotate (w₀.idxOf e04)
  have hunif : w.IsKUniform k := (List.isKUniform_rotate_iff k _ w₀).2 hunif₀
  have hw : graphK4Prime.lineGraph.WordRepresents w :=
    (wordRepresents_rotate_iff_of_isKUniform _ hunif₀ _).2 hw₀
  have hmem : ∀ x : graphK4Prime.edgeSet, x ∈ w := mem_of_isKUniform_pos hunif hk
  have hhead : w.head? = some e04 := head_rotate_idxOf (mem_of_isKUniform_pos hunif₀ hk e04)
  let D := Digraph.firstOccurrenceOrientation graphK4Prime.lineGraph w
  have hD : D.IsSemiTransitiveOrientationOf graphK4Prime.lineGraph :=
    hw.isSemiTransitiveOrientationOf_firstOccurrenceOrientation hunif hk
  have h04_01 : D.Adj e04 e01 := firstOccurrenceOrientation_adj_of_head hhead (by decide)
  have h04_02 : D.Adj e04 e02 := firstOccurrenceOrientation_adj_of_head hhead (by decide)
  have h04_03 : D.Adj e04 e03 := firstOccurrenceOrientation_adj_of_head hhead (by decide)
  have hne12 : w.idxOf e01 ≠ w.idxOf e02 :=
    fun h ↦ (by decide : e01 ≠ e02) ((List.idxOf_inj (hmem e01)).1 h)
  have hne13 : w.idxOf e01 ≠ w.idxOf e03 :=
    fun h ↦ (by decide : e01 ≠ e03) ((List.idxOf_inj (hmem e01)).1 h)
  have hne23 : w.idxOf e02 ≠ w.idxOf e03 :=
    fun h ↦ (by decide : e02 ≠ e03) ((List.idxOf_inj (hmem e02)).1 h)
  rcases order_three_lt hne12 hne13 hne23 with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact lineGraph_graphK4Prime_step_contra hD e04 e01 e02 e03 e13 h04_01
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h1)
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact lineGraph_graphK4Prime_step_contra hD e04 e01 e03 e02 e12 h04_01
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h1)
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact lineGraph_graphK4Prime_step_contra hD e04 e02 e01 e03 e23 h04_02
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h1)
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact lineGraph_graphK4Prime_step_contra hD e04 e02 e03 e01 e12 h04_02
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h1)
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact lineGraph_graphK4Prime_step_contra hD e04 e03 e01 e02 e23 h04_03
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h1)
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact lineGraph_graphK4Prime_step_contra hD e04 e03 e02 e01 e13 h04_03
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h1)
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### 3. Subgraph, Complete-Graph, and Connected-Graph Obstructions -/

/-- Any graph containing `graphK4Prime` as a subgraph has a non-word-representable line graph. -/
theorem not_isWordRepresentable_lineGraph_of_isContained_graphK4Prime {V : Type*}
    {G : SimpleGraph V} (h : graphK4Prime ⊑ G) :
    ¬ G.lineGraph.IsWordRepresentable :=
  fun hG ↦ not_isWordRepresentable_lineGraph_graphK4Prime
    (hG.of_isIndContained h.isIndContained_lineGraph)

/-- Every complete graph on a type admitting an injection from `Fin 5` contains `graphK4Prime`
as a subgraph. -/
theorem graphK4Prime_isContained_top_of_embedding {V : Type*} (f : Fin 5 ↪ V) :
    graphK4Prime ⊑ (⊤ : SimpleGraph V) :=
  ⟨⟨⟨f, fun {u v} hadj ↦ (top_adj (v := f u) (w := f v)).2 (f.injective.ne hadj.ne)⟩, f.injective⟩⟩

/-- The line graph of a finite complete graph on at least 5 vertices is non-word-representable. -/
theorem not_isWordRepresentable_lineGraph_top_of_card_ge_five {V : Type*} [Finite V]
    (hcard : 5 ≤ Nat.card V) :
    ¬ (⊤ : SimpleGraph V).lineGraph.IsWordRepresentable := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card] at hcard
  let f : Fin 5 ↪ V :=
    (Fin.castLEOrderEmb hcard).toEmbedding.trans (Fintype.equivFin V).symm.toEmbedding
  exact not_isWordRepresentable_lineGraph_of_isContained_graphK4Prime
    (graphK4Prime_isContained_top_of_embedding f)

/-- For `n ≥ 5`, the line graph of `⊤ : SimpleGraph (Fin n)` ($L(K_n)$) is
non-word-representable. -/
theorem not_isWordRepresentable_lineGraph_top_fin {n : ℕ} (hn : 5 ≤ n) :
    ¬ (⊤ : SimpleGraph (Fin n)).lineGraph.IsWordRepresentable :=
  not_isWordRepresentable_lineGraph_top_of_card_ge_five (by simpa using hn)

private lemma exists_boundary_edge_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u w : V} (p : G.Walk u w) (hu : u ∉ S) (hw : w ∈ S) :
    ∃ x y : V, x ∉ S ∧ y ∈ S ∧ G.Adj x y := by
  induction p with
  | nil => exact absurd hw hu
  | @cons a b _ hab _ ih =>
    by_cases hb : b ∈ S
    · exact ⟨a, b, hu, hb, hab⟩
    · exact ih hb hw

/-- If a connected finite graph on at least 5 vertices contains $K_4$ as an induced subgraph,
then it contains $K_4'$ as a subgraph. -/
theorem graphK4Prime_isContained_of_connected_of_isIndContained_top_four {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 5 ≤ Nat.card V)
    (hk4 : (⊤ : SimpleGraph (Fin 4)) ⊴ G) :
    graphK4Prime ⊑ G := by
  classical
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨emb⟩ := hk4
  let S : Finset V := Finset.univ.image emb
  have hS_card : S.card < (Finset.univ : Finset V).card := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ emb.injective, Finset.card_fin, Finset.card_univ]
    omega
  obtain ⟨z, -, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hS_card
  have hemb0_mem : emb 0 ∈ (S : Set V) :=
    Finset.mem_coe.2 (Finset.mem_image.2 ⟨0, Finset.mem_univ 0, rfl⟩)
  obtain ⟨p⟩ := hconn.preconnected z (emb 0)
  obtain ⟨x, y, hx_not, hy_mem, hxy⟩ :=
    exists_boundary_edge_of_walk p (S := (S : Set V)) hz_not hemb0_mem
  obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy_mem)
  let σ : Fin 4 ≃ Fin 4 := Equiv.swap 0 i₀
  let g : Fin 5 → V := fun i ↦ if h : i.1 < 4 then emb (σ ⟨i.1, h⟩) else x
  have hg_lt : ∀ (i : Fin 5) (h : i.1 < 4), g i = emb (σ ⟨i.1, h⟩) := fun i h ↦ by simp [g, h]
  have hg4 : g 4 = x := by simp [g]
  have hg0 : g 0 = emb i₀ := by
    rw [hg_lt 0 (by omega)]; exact congrArg emb (Equiv.swap_apply_left 0 i₀)
  have hinj : Function.Injective g := by
    intro i j hij
    by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4
    · rw [hg_lt i hi, hg_lt j hj] at hij
      have hsub : (⟨i.1, hi⟩ : Fin 4) = ⟨j.1, hj⟩ := σ.injective (emb.injective hij)
      exact Fin.ext (Fin.mk.inj hsub)
    · have hj4 : j = 4 := by omega
      subst hj4; rw [hg_lt i hi, hg4] at hij
      exact absurd (hij ▸ Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩)) hx_not
    · have hi4 : i = 4 := by omega
      subst hi4; rw [hg4, hg_lt j hj] at hij
      exact absurd (hij.symm ▸ Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩))
        hx_not
    · omega
  refine ⟨⟨⟨g, fun {i j} hadj ↦ ?_⟩, hinj⟩⟩
  rw [graphK4Prime_adj] at hadj
  rcases hadj with ⟨hne, ⟨_, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hi : i.1 < 4 := by omega
    have hj : j.1 < 4 := by omega
    rw [hg_lt i hi, hg_lt j hj]
    refine emb.map_rel_iff.2 ((top_adj (v := σ ⟨i.1, hi⟩) (w := σ ⟨j.1, hj⟩)).2
      (σ.injective.ne fun heq ↦ hne (Fin.ext (Fin.mk.inj heq))))
  · rw [hg0, hg4]; exact hxy.symm
  · rw [hg4, hg0]; exact hxy

/-- If a connected finite graph on at least 5 vertices contains $K_4$ as an induced subgraph,
then its line graph is non-word-representable. -/
theorem not_isWordRepresentable_lineGraph_of_connected_of_isIndContained_top_four
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 5 ≤ Nat.card V) (hk4 : (⊤ : SimpleGraph (Fin 4)) ⊴ G) :
    ¬ G.lineGraph.IsWordRepresentable :=
  not_isWordRepresentable_lineGraph_of_isContained_graphK4Prime
    (graphK4Prime_isContained_of_connected_of_isIndContained_top_four hconn hcard hk4)

/-- `graphK4Prime` is contained as a subgraph in its own line graph. -/
theorem graphK4Prime_isContained_lineGraph :
    graphK4Prime ⊑ graphK4Prime.lineGraph := by
  let f : Fin 5 → graphK4Prime.edgeSet
    | ⟨0, _⟩ => ⟨s(0, 1), by decide⟩
    | ⟨1, _⟩ => ⟨s(0, 2), by decide⟩
    | ⟨2, _⟩ => ⟨s(0, 3), by decide⟩
    | ⟨3, _⟩ => ⟨s(0, 4), by decide⟩
    | ⟨4, _⟩ => ⟨s(1, 2), by decide⟩
  have hinj : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro i j hadj
  fin_cases i <;> fin_cases j <;> revert hadj <;> decide

private lemma graphK4Prime_isContained_iteratedLineGraph_add {V : Type*} {G : SimpleGraph V}
    (h : graphK4Prime ⊑ G.lineGraph) :
    ∀ m : ℕ, graphK4Prime ⊑ iteratedLineGraph G (m + 1)
  | 0 => h
  | m + 1 =>
    graphK4Prime_isContained_lineGraph.trans
      (graphK4Prime_isContained_iteratedLineGraph_add h m).lineGraph

/-- Every connected 6-vertex graph containing a vertex of degree at least 4 contains `graphK4Prime`
as a subgraph of its line graph. -/
theorem graphK4Prime_isContained_lineGraph_of_connected_card_six_degree_ge_four
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : Fintype.card V = 6) {v : V} (hdeg : 4 ≤ G.degree v) :
    graphK4Prime ⊑ G.lineGraph := by
  classical
  rw [← G.card_neighborFinset_eq_degree v] at hdeg
  obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hdeg
  have hv_not_U : v ∉ U := fun hvU ↦ G.notMem_neighborFinset_self v (hU_sub hvU)
  let S : Finset V := insert v U
  have hS_card : S.card < (Finset.univ : Finset V).card := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem hv_not_U, hU_card, Finset.card_univ, hcard]; omega
  obtain ⟨w, -, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hS_card
  have hv_S : v ∈ (S : Set V) := Finset.mem_coe.2 (Finset.mem_insert_self v U)
  obtain ⟨p⟩ := hconn.preconnected w v
  obtain ⟨x, y, hx_not, hy_S, hxy⟩ :=
    exists_boundary_edge_of_walk p (S := (S : Set V)) hw_not hv_S
  have hy_cases : y = v ∨ y ∈ U := Finset.mem_insert.1 (Finset.mem_coe.1 hy_S)
  have henum : ∃ u : Fin 4 ↪ V, (∀ i, u i ∈ U) ∧ (y ∈ U → u 0 = y) := by
    let e0 : Fin 4 ≃ U := (Fintype.equivFinOfCardEq (by simp [hU_card])).symm
    by_cases hyU : y ∈ U
    · let j₀ : Fin 4 := e0.symm ⟨y, hyU⟩
      let σ : Fin 4 ≃ Fin 4 := Equiv.swap 0 j₀
      refine ⟨(σ.trans e0).toEmbedding.trans (Function.Embedding.subtype _),
        fun i ↦ (e0 (σ i)).2, fun _ ↦ ?_⟩
      change (e0 (Equiv.swap 0 j₀ 0)).1 = y
      rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]
    · exact ⟨e0.toEmbedding.trans (Function.Embedding.subtype _),
        fun i ↦ (e0 i).2, fun h ↦ absurd h hyU⟩
  obtain ⟨u, hu_mem, hu0⟩ := henum
  have hv_adj : ∀ i : Fin 4, G.Adj v (u i) :=
    fun i ↦ (G.mem_neighborFinset v (u i)).1 (hU_sub (hu_mem i))
  let eStar : Fin 4 → G.edgeSet := fun i ↦ ⟨s(v, u i), G.mem_edgeSet.2 (hv_adj i)⟩
  let eExtra : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.2 hxy⟩
  have heStar_inj : Function.Injective eStar := by
    intro i j hij
    have hval : (s(v, u i) : Sym2 V) = s(v, u j) := Subtype.ext_iff.1 hij
    rcases Sym2.eq_iff.1 hval with ⟨-, hij'⟩ | ⟨hvi, -⟩
    · exact u.injective hij'
    · exact absurd (hvi ▸ hu_mem j) hv_not_U
  have heExtra_ne : ∀ i : Fin 4, eExtra ≠ eStar i := by
    intro i heq
    have hval : (s(x, y) : Sym2 V) = s(v, u i) := Subtype.ext_iff.1 heq
    have hx_mem : x ∈ (s(v, u i) : Sym2 V) := hval ▸ Sym2.mem_mk_left x y
    rcases Sym2.mem_iff.1 hx_mem with rfl | rfl
    · exact hx_not hv_S
    · exact hx_not (Finset.mem_coe.2 (Finset.mem_insert_of_mem (hu_mem i)))
  let g : Fin 5 → G.edgeSet := fun i ↦ if h : i.1 < 4 then eStar ⟨i.1, h⟩ else eExtra
  have hg_lt : ∀ (i : Fin 5) (h : i.1 < 4), g i = eStar ⟨i.1, h⟩ := fun i h ↦ by
    simp [g, h]
  have hg4 : g 4 = eExtra := by simp [g]
  have hinj : Function.Injective g := by
    intro i j hij
    by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4
    · rw [hg_lt i hi, hg_lt j hj] at hij
      have hsub : (⟨i.1, hi⟩ : Fin 4) = ⟨j.1, hj⟩ := heStar_inj hij
      exact Fin.ext (Fin.mk.inj hsub)
    · have hj4 : j = 4 := by omega
      subst hj4; rw [hg_lt i hi, hg4] at hij
      exact absurd hij.symm (heExtra_ne ⟨i.1, hi⟩)
    · have hi4 : i = 4 := by omega
      subst hi4; rw [hg4, hg_lt j hj] at hij
      exact absurd hij (heExtra_ne ⟨j.1, hj⟩)
    · omega
  have hadj04 : G.lineGraph.Adj (eStar 0) eExtra := by
    rw [lineGraph_adj_iff_exists]
    refine ⟨(heExtra_ne 0).symm, ?_⟩
    rcases hy_cases with rfl | hyU
    · exact ⟨y, Sym2.mem_mk_left y (u 0), Sym2.mem_mk_right x y⟩
    · exact ⟨y, hu0 hyU ▸ Sym2.mem_mk_right v (u 0), Sym2.mem_mk_right x y⟩
  refine ⟨⟨⟨g, fun {i j} hadj ↦ ?_⟩, hinj⟩⟩
  rw [graphK4Prime_adj] at hadj
  rcases hadj with ⟨hne, ⟨_, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hi : i.1 < 4 := by omega
    have hj : j.1 < 4 := by omega
    rw [hg_lt i hi, hg_lt j hj, lineGraph_adj_iff_exists]
    refine ⟨fun heq ↦ hne (Fin.ext (Fin.mk.inj (heStar_inj heq))),
      v, Sym2.mem_mk_left v _, Sym2.mem_mk_left v _⟩
  · rw [hg_lt 0 (by omega), hg4]; exact hadj04
  · rw [hg4, hg_lt 0 (by omega)]; exact hadj04.symm

/-- For every connected 6-vertex graph `G` containing a vertex of degree at least 4 and every
`k ≥ 2`, the iterated line graph $L^k(G)$ is non-word-representable. -/
theorem not_isWordRepresentable_iteratedLineGraph_of_connected_card_six_degree_ge_four
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : Fintype.card V = 6) {v : V} (hdeg : 4 ≤ G.degree v)
    {k : ℕ} (hk : 2 ≤ k) :
    ¬ (iteratedLineGraph G k).IsWordRepresentable := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  rw [iteratedLineGraph_succ]
  exact not_isWordRepresentable_lineGraph_of_isContained_graphK4Prime
    (graphK4Prime_isContained_iteratedLineGraph_add
      (graphK4Prime_isContained_lineGraph_of_connected_card_six_degree_ge_four hconn hcard hdeg)
      m)

/-! ### 4. Graphs $W_5'$ and $A$, Cyclic Word Orderings, and $L(W_5')$ -/

/-- The 6-vertex, 9-edge graph $W_5'$ consisting of a 5-cycle on `{0, 1, 2, 3, 4}` and a degree-4
hub vertex `5` adjacent to `{0, 1, 2, 3}`. -/
def graphW5Prime : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.1 < 5 ∧ v.1 < 5 ∧ ((u.1 + 1) % 5 = v.1 ∨ (v.1 + 1) % 5 = u.1)) ∨
      (u = 5 ∧ v.1 < 4) ∨ (v = 5 ∧ u.1 < 4)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, h1 | h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega⟩

/-- Definitional equation for `graphW5Prime`. -/
lemma graphW5Prime_def :
    graphW5Prime =
      { Adj := fun u v : Fin 6 ↦
          (u.1 < 5 ∧ v.1 < 5 ∧ ((u.1 + 1) % 5 = v.1 ∨ (v.1 + 1) % 5 = u.1)) ∨
            (u = 5 ∧ v.1 < 4) ∨ (v = 5 ∧ u.1 < 4)
        symm := ⟨fun _ _ h ↦ by tauto⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨_, _, h1 | h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega⟩ } := by rfl

/-- Adjacency characterization for `graphW5Prime`. -/
@[simp, grind =]
theorem graphW5Prime_adj (u v : Fin 6) :
    graphW5Prime.Adj u v ↔
      (u.1 < 5 ∧ v.1 < 5 ∧ ((u.1 + 1) % 5 = v.1 ∨ (v.1 + 1) % 5 = u.1)) ∨
        (u = 5 ∧ v.1 < 4) ∨ (v = 5 ∧ u.1 < 4) := by rfl

/-- Decidability of adjacency in `graphW5Prime`. -/
instance instDecidableRelGraphW5PrimeAdj : DecidableRel graphW5Prime.Adj :=
  fun u v ↦ decidable_of_iff' _ (graphW5Prime_adj u v)

/-- Decidability of adjacency in `graphW5Prime.lineGraph`. -/
instance instDecidableRelLineGraphGraphW5PrimeAdj :
    DecidableRel graphW5Prime.lineGraph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ lineGraph_adj_iff_exists

/-- `graphW5Prime` has exactly 9 edges. -/
theorem card_edgeSet_graphW5Prime :
    Fintype.card graphW5Prime.edgeSet = 9 := by decide

/-- Spoke edge $b_1 = \{0, 5\}$ of `graphW5Prime`. -/
def w5EdgeB1 : graphW5Prime.edgeSet := ⟨s(0, 5), by decide⟩
/-- Definitional equation for `w5EdgeB1`. -/
lemma w5EdgeB1_def : w5EdgeB1 = ⟨s(0, 5), by decide⟩ := by rfl

/-- Spoke edge $b_2 = \{1, 5\}$ of `graphW5Prime`. -/
def w5EdgeB2 : graphW5Prime.edgeSet := ⟨s(1, 5), by decide⟩
/-- Definitional equation for `w5EdgeB2`. -/
lemma w5EdgeB2_def : w5EdgeB2 = ⟨s(1, 5), by decide⟩ := by rfl

/-- Spoke edge $b_3 = \{2, 5\}$ of `graphW5Prime`. -/
def w5EdgeB3 : graphW5Prime.edgeSet := ⟨s(2, 5), by decide⟩
/-- Definitional equation for `w5EdgeB3`. -/
lemma w5EdgeB3_def : w5EdgeB3 = ⟨s(2, 5), by decide⟩ := by rfl

/-- Spoke edge $b_4 = \{3, 5\}$ of `graphW5Prime`. -/
def w5EdgeB4 : graphW5Prime.edgeSet := ⟨s(3, 5), by decide⟩
/-- Definitional equation for `w5EdgeB4`. -/
lemma w5EdgeB4_def : w5EdgeB4 = ⟨s(3, 5), by decide⟩ := by rfl

/-- Rim edge $e_1 = \{0, 4\}$ of `graphW5Prime`. -/
def w5EdgeE1 : graphW5Prime.edgeSet := ⟨s(0, 4), by decide⟩
/-- Definitional equation for `w5EdgeE1`. -/
lemma w5EdgeE1_def : w5EdgeE1 = ⟨s(0, 4), by decide⟩ := by rfl

/-- Rim edge $e_2 = \{0, 1\}$ of `graphW5Prime`. -/
def w5EdgeE2 : graphW5Prime.edgeSet := ⟨s(0, 1), by decide⟩
/-- Definitional equation for `w5EdgeE2`. -/
lemma w5EdgeE2_def : w5EdgeE2 = ⟨s(0, 1), by decide⟩ := by rfl

/-- Rim edge $e_3 = \{1, 2\}$ of `graphW5Prime`. -/
def w5EdgeE3 : graphW5Prime.edgeSet := ⟨s(1, 2), by decide⟩
/-- Definitional equation for `w5EdgeE3`. -/
lemma w5EdgeE3_def : w5EdgeE3 = ⟨s(1, 2), by decide⟩ := by rfl

/-- Rim edge $e_4 = \{2, 3\}$ of `graphW5Prime`. -/
def w5EdgeE4 : graphW5Prime.edgeSet := ⟨s(2, 3), by decide⟩
/-- Definitional equation for `w5EdgeE4`. -/
lemma w5EdgeE4_def : w5EdgeE4 = ⟨s(2, 3), by decide⟩ := by rfl

/-- Rim edge $e_5 = \{3, 4\}$ of `graphW5Prime`. -/
def w5EdgeE5 : graphW5Prime.edgeSet := ⟨s(3, 4), by decide⟩
/-- Definitional equation for `w5EdgeE5`. -/
lemma w5EdgeE5_def : w5EdgeE5 = ⟨s(3, 4), by decide⟩ := by rfl

private lemma rotate_mod_eq {α : Type*} (w : List α) (r : ℕ) :
    w.rotate r = w.rotate (r % w.length) := by
  by_cases h0 : w.length = 0
  · rw [List.length_eq_zero_iff.mp h0]; simp
  · have step : ∀ q : ℕ, w.rotate (w.length * q + r % w.length) = w.rotate (r % w.length) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, Nat.add_right_comm, ← List.rotate_rotate, ih, List.rotate_rotate,
          Nat.add_comm, ← List.rotate_rotate, List.rotate_length]
    conv_lhs => rw [← Nat.div_add_mod r w.length]
    exact step (r / w.length)

/-- Counterexample to the literal first bullet of `Proposition \ref{prop_1}`
(`Line_Graphs_arxiv.tex:260-266`) when `w` is not assumed `k`-uniform: on the 3-vertex path
`1 - 0 - 2`, the non-uniform word `[1, 0, 1, 2, 0]` represents `G` and `0` is adjacent to distinct
non-adjacent vertices `1` and `2`, yet `w.CyclicExistsOrder 0 2 1` fails. -/
theorem counterexample_prop_1_not_adj :
    ∃ (G : SimpleGraph (Fin 3)) (w : List (Fin 3)) (a b c : Fin 3),
      G.WordRepresents w ∧ G.Adj a b ∧ G.Adj a c ∧ b ≠ c ∧ ¬ G.Adj b c ∧
        ¬ (w.CyclicExistsOrder a b c ∧ w.CyclicExistsOrder a c b) := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun u v ↦ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩ }
  let w : List (Fin 3) := [1, 0, 1, 2, 0]
  have hw : G.WordRepresents w := by
    rw [wordRepresents_iff]
    refine ⟨by decide, fun a b hab ↦ ?_⟩
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab |
        (simp only [G, List.alternatesIn_iff_filter, w]; decide)
  have hnot : ¬ w.CyclicExistsOrder 0 2 1 := by
    rw [List.cyclicExistsOrder_iff]
    rintro ⟨mid, hbc, hoc⟩
    rw [List.betweenConsecutive_iff] at hbc
    have hcnt : w.count (0 : Fin 3) = 2 := rfl
    rw [hcnt] at hbc
    rcases hbc with ⟨h1, -⟩ | ⟨-, r, rest, hrot, hnotmem⟩
    · simp at h1
    · have hlen_w : w.length = 5 := rfl
      rw [rotate_mod_eq w r, hlen_w] at hrot
      have hrm : r % 5 < 5 := Nat.mod_lt r (by decide)
      rcases hr : r % 5 with _ | _ | _ | _ | _ | k <;> rw [hr] at hrot
      · cases hrot
      · rw [show w.rotate (0 + 1) = [0, 1, 2, 0, 1] from rfl] at hrot
        simp only [List.append_assoc, List.cons_append, List.nil_append] at hrot
        injection hrot with _ htail
        rcases mid with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
        · cases htail
        · injection htail with _ htail2; cases htail2
        · injection htail with hx htail2
          injection htail2 with hy _
          subst hx; subst hy
          rw [List.occursBefore_iff] at hoc
          rcases hoc with ⟨l₁, l₂, l₃, hlist⟩
          have hlen := congrArg List.length hlist
          simp only [List.length_cons, List.length_nil, List.length_append] at hlen
          have hl₁ : l₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hl₂ : l₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hl₃ : l₃ = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hl₁; subst hl₂; subst hl₃
          simp at hlist
        · injection htail with _ htail2
          injection htail2 with _ htail3
          injection htail3 with hz _
          exact hnotmem (hz ▸ by simp)
      · cases hrot
      · cases hrot
      · rw [show w.rotate (0 + 1 + 1 + 1 + 1) = [0, 1, 0, 1, 2] from rfl] at hrot
        simp only [List.append_assoc, List.cons_append, List.nil_append] at hrot
        injection hrot with _ htail
        rcases mid with _ | ⟨x, _ | ⟨y, t⟩⟩
        · cases htail
        · rw [List.occursBefore_iff] at hoc
          rcases hoc with ⟨l₁, l₂, l₃, hlist⟩
          have hlen := congrArg List.length hlist
          simp only [List.length_cons, List.length_nil, List.length_append] at hlen
          omega
        · injection htail with _ htail2
          injection htail2 with hy _
          exact hnotmem (hy ▸ by simp)
      · omega
  exact ⟨G, w, 0, 1, 2, hw, Or.inl ⟨rfl, by decide⟩, Or.inl ⟨rfl, by decide⟩,
    by decide, by simp [G], fun h ↦ hnot h.2⟩

/-- Counterexample to the literal first bullet of `Proposition \ref{prop_1}`
(`Line_Graphs_arxiv.tex:260-266`) when `b = c` is not excluded, even for a `1`-uniform word:
on `K_2` represented by `[0, 1]`, `0` is adjacent to `1` and `1` is non-adjacent to `1`, yet
`([0, 1]).CyclicExistsOrder 0 1 1` is false. -/
theorem counterexample_prop_1_not_adj_self :
    ∃ (G : SimpleGraph (Fin 2)) (w : List (Fin 2)) (k : ℕ) (a b : Fin 2),
      G.WordRepresents w ∧ w.IsKUniform k ∧ G.Adj a b ∧ ¬ G.Adj b b ∧
        ¬ w.CyclicExistsOrder a b b := by
  let G : SimpleGraph (Fin 2) := ⊤
  let w : List (Fin 2) := [0, 1]
  have hw : G.WordRepresents w := by
    rw [wordRepresents_iff]
    refine ⟨by decide, fun a b hab ↦ ?_⟩
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab |
        (simp only [G, List.alternatesIn_iff_filter, w]; decide)
  have hunif : w.IsKUniform 1 := by
    rw [List.isKUniform_iff_count]
    intro v; fin_cases v <;> decide
  have hadj : G.Adj 0 1 := by decide
  exact ⟨G, w, 1, 0, 1, hw, hunif, hadj, G.loopless.irrefl 1,
    not_cyclicExistsOrder_self hw hunif hadj⟩

/-- Counterexample to the literal second bullet of `Proposition \ref{prop_1}`
(`Line_Graphs_arxiv.tex:260-266`) when `w` is not assumed `k`-uniform: on `K_3`, the
non-uniform word `[0, 1, 2, 0, 1]` represents `K_3`, yet neither `w.CyclicForallOrder 0 1 2` nor
`w.CyclicForallOrder 0 2 1` holds. -/
theorem counterexample_prop_1_triangle :
    ∃ (w : List (Fin 3)) (a b c : Fin 3),
      (⊤ : SimpleGraph (Fin 3)).WordRepresents w ∧
        (⊤ : SimpleGraph (Fin 3)).Adj a b ∧
        (⊤ : SimpleGraph (Fin 3)).Adj a c ∧
        (⊤ : SimpleGraph (Fin 3)).Adj b c ∧
        ¬ w.CyclicForallOrder a b c ∧
        ¬ w.CyclicForallOrder a c b ∧
        ¬ Xor (w.CyclicForallOrder a b c) (w.CyclicForallOrder a c b) := by
  let w : List (Fin 3) := [0, 1, 2, 0, 1]
  have hw : (⊤ : SimpleGraph (Fin 3)).WordRepresents w := by
    rw [wordRepresents_iff]
    refine ⟨by decide, fun a b hab ↦ ?_⟩
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab |
        (simp only [List.alternatesIn_iff_filter, w]; decide)
  have hbc : w.BetweenConsecutive 0 [1] := by
    rw [List.betweenConsecutive_iff]
    refine Or.inr ⟨by decide, 3, [1, 2], rfl, by decide⟩
  have hn12 : ¬ w.CyclicForallOrder 0 1 2 := by
    rw [List.cyclicForallOrder_iff]
    rintro ⟨-, h⟩
    have hoc := h [1] hbc
    rw [List.occursBefore_iff] at hoc
    rcases hoc with ⟨l₁, l₂, l₃, hlist⟩
    have hlen := congrArg List.length hlist
    simp only [List.length_cons, List.length_nil, List.length_append] at hlen
    omega
  have hn21 : ¬ w.CyclicForallOrder 0 2 1 := by
    rw [List.cyclicForallOrder_iff]
    rintro ⟨-, h⟩
    have hoc := h [1] hbc
    rw [List.occursBefore_iff] at hoc
    rcases hoc with ⟨l₁, l₂, l₃, hlist⟩
    have hlen := congrArg List.length hlist
    simp only [List.length_cons, List.length_nil, List.length_append] at hlen
    omega
  refine ⟨w, 0, 1, 2, hw, by decide, by decide, by decide, hn12, hn21, ?_⟩
  rintro (⟨h, -⟩ | ⟨h, -⟩)
  · exact hn12 h
  · exact hn21 h

private lemma one_le_of_wordRepresents_of_adj {V : Type*} {G : SimpleGraph V} {w : List V} {k : ℕ}
    (hw : G.WordRepresents w) (hunif : w.IsKUniform k) {a : V} :
    1 ≤ k := by
  classical
  have hpos : 0 < w.count a := List.count_pos_iff.2 (hw.1 a)
  rw [List.isKUniform_iff_count.1 hunif a] at hpos
  omega

/-- Repaired first bullet of `Proposition \ref{prop_1}`: if `w` is a `k`-uniform word
representing `G` and `a` is adjacent to distinct non-adjacent vertices `b` and `c`, then both
`w.CyclicExistsOrder a b c` and `w.CyclicExistsOrder a c b` hold. -/
theorem cyclicExistsOrder_and_symm_of_not_adj_repaired {V : Type*} {G : SimpleGraph V}
    {w : List V} {k : ℕ} (hw : G.WordRepresents w) (hunif : w.IsKUniform k) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc_ne : b ≠ c) (hbc : ¬ G.Adj b c) :
    w.CyclicExistsOrder a b c ∧ w.CyclicExistsOrder a c b :=
  cyclicExistsOrder_of_not_adj hw hunif (one_le_of_wordRepresents_of_adj hw hunif (a := a))
    hab hac hbc_ne hbc

/-- Repaired second bullet of `Proposition \ref{prop_1}`: if `w` is a `k`-uniform word
representing `G` and `{a, b, c}` is a triangle in `G`, then exactly one of
`w.CyclicForallOrder a b c` and `w.CyclicForallOrder a c b` holds. -/
theorem xor_cyclicForallOrder_of_triangle_repaired {V : Type*} {G : SimpleGraph V}
    {w : List V} {k : ℕ} (hw : G.WordRepresents w) (hunif : w.IsKUniform k) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    Xor (w.CyclicForallOrder a b c) (w.CyclicForallOrder a c b) :=
  xor_cyclicForallOrder_of_adj hw hunif (one_le_of_wordRepresents_of_adj hw hunif (a := a))
    hab hac hbc

/-- On four pairwise distinct vertices `a, b, c, d` whose induced subgraph in `G` is not
isomorphic to $K_4$, any semi-transitive orientation `D` of `G` containing the arcs `a → b` and
`b → c` along a 4-cycle `a - b - c - d - a` must orient the remaining two edges as `a → d` and
`d → c`. -/
theorem semiTransitive_four_cycle_orientation {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) {a b c d : V}
    (hpw : [a, b, c, d].Pairwise (· ≠ ·))
    (hab : D.Adj a b) (hbc : D.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hnotK4 : IsEmpty (G.induce ({a, b, c, d} : Set V) ≃g (⊤ : SimpleGraph (Fin 4)))) :
    D.Adj a d ∧ D.Adj d c :=
  hD.eq_of_four_cycle_of_not_iso_top hpw hab hbc hcd hda hnotK4

private lemma not_cyclicForallOrder_sandwich {V : Type*} {G : SimpleGraph V}
    {w : List V} {k : ℕ} (hw : G.WordRepresents w) (hunif : w.IsKUniform k)
    {a x m z p : V}
    (hax : G.Adj a x) (ham : G.Adj a m) (haz : G.Adj a z) (hap : G.Adj a p) (hmp : G.Adj m p)
    (hpx_ne : p ≠ x) (hpx : ¬ G.Adj p x) (hpz_ne : p ≠ z) (hpz : ¬ G.Adj p z)
    (hxm : w.CyclicForallOrder a x m) (hmz : w.CyclicForallOrder a m z) : False := by
  have hpx_ex : w.CyclicExistsOrder a p x :=
    (cyclicExistsOrder_and_symm_of_not_adj_repaired hw hunif hap hax hpx_ne hpx).1
  have hpm_ex : w.CyclicExistsOrder a p m :=
    hpx_ex.trans_of_cyclicForallOrder hw hunif hax hxm
  have hzp_ex : w.CyclicExistsOrder a z p :=
    (cyclicExistsOrder_and_symm_of_not_adj_repaired hw hunif haz hap hpz_ne.symm
      (fun h ↦ hpz h.symm)).1
  have hmp_ex : w.CyclicExistsOrder a m p :=
    hmz.trans_cyclicExistsOrder hw hunif haz hzp_ex
  rcases xor_cyclicForallOrder_of_triangle_repaired hw hunif ham hap hmp with
    ⟨hf, -⟩ | ⟨hf, -⟩
  · exact not_cyclicExistsOrder_of_cyclicForallOrder hw hunif ham hap hf hpm_ex
  · exact not_cyclicExistsOrder_of_cyclicForallOrder hw hunif hap ham hf hmp_ex

private lemma perm_three_cases {α : Type*} {l : List α} {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hnodup : l.Nodup)
    (hmem : ∀ v, v ∈ l ↔ v = x ∨ v = y ∨ v = z) :
    l = [x, y, z] ∨ l = [x, z, y] ∨ l = [y, x, z] ∨
      l = [y, z, x] ∨ l = [z, x, y] ∨ l = [z, y, x] := by
  classical
  have hfin : l.toFinset = ({x, y, z} : Finset α) := by ext v; simp [hmem v]
  have hlen : l.length = 3 := by
    have hc := congrArg Finset.card hfin
    rw [List.toFinset_card_of_nodup hnodup,
      Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton] at hc
    exact hc
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have ha := (hmem a).1 List.mem_cons_self
    have hb := (hmem b).1 (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc := (hmem c).1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    rcases ha with rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;>
      simp_all
  · simp at hlen

private lemma orient_resolve {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) {u v : V} (huv : G.Adj u v) (hnot : ¬ D.Adj v u) :
    D.Adj u v :=
  (hD.isOrientationOf.adj_or_adj_of_adj huv).resolve_right hnot

private lemma not_cycle3 {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) {u v w : V}
    (huv : D.Adj u v) (hvw : D.Adj v w) (hwu : D.Adj w u) : False :=
  hD.isAcyclic.not_transGen_self u (((Relation.TransGen.single huv).tail hvw).tail hwu)

private lemma not_cycle4 {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) {v₀ v₁ v₂ v₃ : V}
    (h01 : D.Adj v₀ v₁) (h12 : D.Adj v₁ v₂) (h23 : D.Adj v₂ v₃) (h30 : D.Adj v₃ v₀) : False :=
  hD.isAcyclic.not_transGen_self v₀
    ((((Relation.TransGen.single h01).tail h12).tail h23).tail h30)

private lemma not_cycle5 {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : D.Adj v₀ v₁) (h12 : D.Adj v₁ v₂) (h23 : D.Adj v₂ v₃)
    (h34 : D.Adj v₃ v₄) (h40 : D.Adj v₄ v₀) : False :=
  hD.isAcyclic.not_transGen_self v₀
    (((((Relation.TransGen.single h01).tail h12).tail h23).tail h34).tail h40)

private lemma not_shortcut4 {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) {v₀ v₁ v₂ v₃ : V}
    (h01 : D.Adj v₀ v₁) (h12 : D.Adj v₁ v₂) (h23 : D.Adj v₂ v₃) (h03 : D.Adj v₀ v₃)
    (hmiss : ¬ G.Adj v₀ v₂ ∨ ¬ G.Adj v₁ v₃) : False := by
  let a : Fin 4 → V
    | ⟨0, _⟩ => v₀
    | ⟨1, _⟩ => v₁
    | ⟨2, _⟩ => v₂
    | ⟨3, _⟩ => v₃
  have htg : ∀ {i j : Fin 4}, i < j → Relation.TransGen D.Adj (a i) (a j) := by
    intro i j hij
    rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | _ | j, hj⟩ <;>
      simp only [Fin.mk_lt_mk] at hij <;> try omega
    · exact .single h01
    · exact (Relation.TransGen.single h01).tail h12
    · exact ((Relation.TransGen.single h01).tail h12).tail h23
    · exact .single h12
    · exact (Relation.TransGen.single h12).tail h23
    · exact .single h23
  have hinj : Function.Injective a := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hD.isAcyclic.ne_of_transGen (htg hlt))
    · rfl
    · exact absurd hij.symm (hD.isAcyclic.ne_of_transGen (htg hgt))
  have hstep : ∀ (i : ℕ) (hi : i + 1 < 4), D.Adj (a ⟨i, by omega⟩) (a ⟨i + 1, hi⟩)
    | 0, _ => h01
    | 1, _ => h12
    | 2, _ => h23
  have hall := hD.isShortcutFree 4 (by omega) a hinj hstep h03
  rcases hmiss with h02 | h13
  · exact h02 (hD.isOrientationOf.adj_of_adj (hall ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide)))
  · exact h13 (hD.isOrientationOf.adj_of_adj (hall ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide)))

private lemma not_shortcut5 {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : D.Adj v₀ v₁) (h12 : D.Adj v₁ v₂) (h23 : D.Adj v₂ v₃) (h34 : D.Adj v₃ v₄)
    (h04 : D.Adj v₀ v₄)
    (hmiss : ¬ G.Adj v₀ v₂ ∨ ¬ G.Adj v₀ v₃ ∨ ¬ G.Adj v₁ v₃ ∨ ¬ G.Adj v₁ v₄ ∨ ¬ G.Adj v₂ v₄) :
    False := by
  let a : Fin 5 → V
    | ⟨0, _⟩ => v₀
    | ⟨1, _⟩ => v₁
    | ⟨2, _⟩ => v₂
    | ⟨3, _⟩ => v₃
    | ⟨4, _⟩ => v₄
  have htg : ∀ {i j : Fin 5}, i < j → Relation.TransGen D.Adj (a i) (a j) := by
    intro i j hij
    rcases i with ⟨_ | _ | _ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | _ | _ | j, hj⟩ <;>
      simp only [Fin.mk_lt_mk] at hij <;> try omega
    · exact .single h01
    · exact (Relation.TransGen.single h01).tail h12
    · exact ((Relation.TransGen.single h01).tail h12).tail h23
    · exact (((Relation.TransGen.single h01).tail h12).tail h23).tail h34
    · exact .single h12
    · exact (Relation.TransGen.single h12).tail h23
    · exact ((Relation.TransGen.single h12).tail h23).tail h34
    · exact .single h23
    · exact (Relation.TransGen.single h23).tail h34
    · exact .single h34
  have hinj : Function.Injective a := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hD.isAcyclic.ne_of_transGen (htg hlt))
    · rfl
    · exact absurd hij.symm (hD.isAcyclic.ne_of_transGen (htg hgt))
  have hstep : ∀ (i : ℕ) (hi : i + 1 < 5), D.Adj (a ⟨i, by omega⟩) (a ⟨i + 1, hi⟩)
    | 0, _ => h01
    | 1, _ => h12
    | 2, _ => h23
    | 3, _ => h34
  have hall := hD.isShortcutFree 5 (by omega) a hinj hstep h04
  rcases hmiss with h02 | h03 | h13 | h14 | h24
  · exact h02 (hD.isOrientationOf.adj_of_adj (hall ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide)))
  · exact h03 (hD.isOrientationOf.adj_of_adj (hall ⟨0, by omega⟩ ⟨3, by omega⟩ (by decide)))
  · exact h13 (hD.isOrientationOf.adj_of_adj (hall ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide)))
  · exact h14 (hD.isOrientationOf.adj_of_adj (hall ⟨1, by omega⟩ ⟨4, by omega⟩ (by decide)))
  · exact h24 (hD.isOrientationOf.adj_of_adj (hall ⟨2, by omega⟩ ⟨4, by omega⟩ (by decide)))

/-- In any semi-transitive orientation `D₀` of `graphW5Prime.lineGraph` in which `w5EdgeB1`
is oriented toward all of its neighbors and the remaining spoke clique is oriented as
`w5EdgeB2 → w5EdgeB3 → w5EdgeB4` with `w5EdgeB2 → w5EdgeB4`, the rim edges must be oriented as
`w5EdgeE1 → w5EdgeE2`, `w5EdgeE2 → w5EdgeE3`, `w5EdgeE3 → w5EdgeE4`, and `w5EdgeE4 → w5EdgeE5`. -/
theorem lineGraph_graphW5Prime_claim_rim_arcs
    {D₀ : Digraph graphW5Prime.edgeSet}
    (hD₀ : D₀.IsSemiTransitiveOrientationOf graphW5Prime.lineGraph)
    (hb1e1 : D₀.Adj w5EdgeB1 w5EdgeE1) (hb1e2 : D₀.Adj w5EdgeB1 w5EdgeE2)
    (hb1b2 : D₀.Adj w5EdgeB1 w5EdgeB2) (hb1b3 : D₀.Adj w5EdgeB1 w5EdgeB3)
    (hb1b4 : D₀.Adj w5EdgeB1 w5EdgeB4)
    (hb2b3 : D₀.Adj w5EdgeB2 w5EdgeB3) (hb2b4 : D₀.Adj w5EdgeB2 w5EdgeB4)
    (hb3b4 : D₀.Adj w5EdgeB3 w5EdgeB4) :
    D₀.Adj w5EdgeB2 w5EdgeE2 ∧ D₀.Adj w5EdgeE1 w5EdgeE2 ∧
      D₀.Adj w5EdgeE2 w5EdgeE3 ∧ D₀.Adj w5EdgeE3 w5EdgeE4 ∧ D₀.Adj w5EdgeE4 w5EdgeE5 := by
  have hb2e2 : D₀.Adj w5EdgeB2 w5EdgeE2 :=
    orient_resolve hD₀ (by decide) fun he2b2 ↦
      not_shortcut4 hD₀ hb1e2 he2b2 hb2b3 hb1b3 (.inr (by decide))
  have he1e2 : D₀.Adj w5EdgeE1 w5EdgeE2 :=
    orient_resolve hD₀ (by decide) fun he2e1 ↦
      not_shortcut4 hD₀ hb1b2 hb2e2 he2e1 hb1e1 (.inr (by decide))
  have he2e3 : D₀.Adj w5EdgeE2 w5EdgeE3 := by
    refine orient_resolve hD₀ (by decide) fun he3e2 ↦ ?_
    have he3b2 : D₀.Adj w5EdgeE3 w5EdgeB2 :=
      orient_resolve hD₀ (by decide) fun hb2e3 ↦
        not_shortcut4 hD₀ hb1b2 hb2e3 he3e2 hb1e2 (.inl (by decide))
    have he3b3 : D₀.Adj w5EdgeE3 w5EdgeB3 :=
      orient_resolve hD₀ (by decide) fun hb3e3 ↦
        not_cycle3 hD₀ he3b2 hb2b3 hb3e3
    obtain ⟨he3e4, he4b4⟩ :=
      hD₀.eq_of_four_cycle he3b3 hb3b4 (by decide : graphW5Prime.lineGraph.Adj w5EdgeB4 w5EdgeE4)
        (by decide : graphW5Prime.lineGraph.Adj w5EdgeE4 w5EdgeE3) (.inl (by decide))
    have he4b3 : D₀.Adj w5EdgeE4 w5EdgeB3 :=
      orient_resolve hD₀ (by decide) fun hb3e4 ↦
        not_shortcut4 hD₀ hb1b3 hb3e4 he4b4 hb1b4 (.inl (by decide))
    obtain ⟨he4e5, he5b4⟩ :=
      hD₀.eq_of_four_cycle he4b3 hb3b4 (by decide : graphW5Prime.lineGraph.Adj w5EdgeB4 w5EdgeE5)
        (by decide : graphW5Prime.lineGraph.Adj w5EdgeE5 w5EdgeE4) (.inr (by decide))
    have he5e1 : D₀.Adj w5EdgeE5 w5EdgeE1 :=
      orient_resolve hD₀ (by decide) fun he1e5 ↦
        not_shortcut4 hD₀ hb1e1 he1e5 he5b4 hb1b4 (.inl (by decide))
    exact not_shortcut5 hD₀ he3e4 he4e5 he5e1 he1e2 he3e2 (.inl (by decide))
  have he3e4 : D₀.Adj w5EdgeE3 w5EdgeE4 := by
    refine orient_resolve hD₀ (by decide) fun he4e3 ↦ ?_
    have hb3e3 : D₀.Adj w5EdgeB3 w5EdgeE3 :=
      orient_resolve hD₀ (by decide) fun he3b3 ↦
        not_shortcut4 hD₀ hb2e2 he2e3 he3b3 hb2b3 (.inr (by decide))
    have he4b4 : D₀.Adj w5EdgeE4 w5EdgeB4 :=
      orient_resolve hD₀ (by decide) fun hb4e4 ↦
        not_shortcut4 hD₀ hb3b4 hb4e4 he4e3 hb3e3 (.inr (by decide))
    have he4b3 : D₀.Adj w5EdgeE4 w5EdgeB3 :=
      orient_resolve hD₀ (by decide) fun hb3e4 ↦
        not_shortcut4 hD₀ hb2b3 hb3e4 he4b4 hb2b4 (.inl (by decide))
    obtain ⟨he4e5, he5b4⟩ :=
      hD₀.eq_of_four_cycle he4b3 hb3b4 (by decide : graphW5Prime.lineGraph.Adj w5EdgeB4 w5EdgeE5)
        (by decide : graphW5Prime.lineGraph.Adj w5EdgeE5 w5EdgeE4) (.inr (by decide))
    rcases hD₀.isOrientationOf.adj_or_adj_of_adj
        (by decide : graphW5Prime.lineGraph.Adj w5EdgeE1 w5EdgeE5) with he1e5 | he5e1
    · exact not_shortcut4 hD₀ hb1e1 he1e5 he5b4 hb1b4 (.inl (by decide))
    · exact not_shortcut5 hD₀ he4e5 he5e1 he1e2 he2e3 he4e3 (.inr (.inl (by decide)))
  have he4e5 : D₀.Adj w5EdgeE4 w5EdgeE5 := by
    refine orient_resolve hD₀ (by decide) fun he5e4 ↦ ?_
    have he1e5 : D₀.Adj w5EdgeE1 w5EdgeE5 :=
      orient_resolve hD₀ (by decide) fun he5e1 ↦
        not_shortcut5 hD₀ he5e1 he1e2 he2e3 he3e4 he5e4 (.inl (by decide))
    have hb4e5 : D₀.Adj w5EdgeB4 w5EdgeE5 :=
      orient_resolve hD₀ (by decide) fun he5b4 ↦
        not_shortcut4 hD₀ hb1e1 he1e5 he5b4 hb1b4 (.inl (by decide))
    rcases hD₀.isOrientationOf.adj_or_adj_of_adj
        (by decide : graphW5Prime.lineGraph.Adj w5EdgeB3 w5EdgeE4) with hb3e4 | he4b3
    · exact not_shortcut4 hD₀ hb3b4 hb4e5 he5e4 hb3e4 (.inl (by decide))
    · exact not_cycle4 hD₀ hb3b4 hb4e5 he5e4 he4b3
  exact ⟨hb2e2, he1e2, he2e3, he3e4, he4e5⟩

private lemma lineGraph_graphW5Prime_case1_contra {k : ℕ} (hk : 1 ≤ k)
    {w : List graphW5Prime.edgeSet} {b : BEq graphW5Prime.edgeSet}
    [hb : @LawfulBEq _ b]
    (hunif : w.IsKUniform k) (hw : graphW5Prime.lineGraph.WordRepresents w)
    (hhead : w.head? = some w5EdgeB1)
    (h23 : @List.idxOf _ b w5EdgeB2 w < @List.idxOf _ b w5EdgeB3 w)
    (h34 : @List.idxOf _ b w5EdgeB3 w < @List.idxOf _ b w5EdgeB4 w) : False := by
  let D₀ := Digraph.firstOccurrenceOrientation graphW5Prime.lineGraph w
  have hD₀ : D₀.IsSemiTransitiveOrientationOf graphW5Prime.lineGraph :=
    hw.isSemiTransitiveOrientationOf_firstOccurrenceOrientation hunif hk
  have hb1e1 : D₀.Adj w5EdgeB1 w5EdgeE1 :=
    firstOccurrenceOrientation_adj_of_head hhead (by decide)
  have hb1e2 : D₀.Adj w5EdgeB1 w5EdgeE2 :=
    firstOccurrenceOrientation_adj_of_head hhead (by decide)
  have hb1b2 : D₀.Adj w5EdgeB1 w5EdgeB2 :=
    firstOccurrenceOrientation_adj_of_head hhead (by decide)
  have hb1b3 : D₀.Adj w5EdgeB1 w5EdgeB3 :=
    firstOccurrenceOrientation_adj_of_head hhead (by decide)
  have hb1b4 : D₀.Adj w5EdgeB1 w5EdgeB4 :=
    firstOccurrenceOrientation_adj_of_head hhead (by decide)
  have hb2b3 : D₀.Adj w5EdgeB2 w5EdgeB3 :=
    firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h23
  have hb3b4 : D₀.Adj w5EdgeB3 w5EdgeB4 :=
    firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h34
  have hb2b4 : D₀.Adj w5EdgeB2 w5EdgeB4 :=
    firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) (lt_trans h23 h34)
  obtain ⟨-, he1e2, he2e3, he3e4, he4e5⟩ :=
    lineGraph_graphW5Prime_claim_rim_arcs hD₀ hb1e1 hb1e2 hb1b2 hb1b3 hb1b4 hb2b3 hb2b4 hb3b4
  rcases hD₀.isOrientationOf.adj_or_adj_of_adj
      (by decide : graphW5Prime.lineGraph.Adj w5EdgeE1 w5EdgeE5) with he1e5 | he5e1
  · exact not_shortcut5 hD₀ he1e2 he2e3 he3e4 he4e5 he1e5 (.inl (by decide))
  · exact not_cycle5 hD₀ he1e2 he2e3 he3e4 he4e5 he5e1

/-- The line graph of `graphW5Prime` ($L(W_5')$) is non-word-representable. -/
theorem not_isWordRepresentable_lineGraph_graphW5Prime :
    ¬ graphW5Prime.lineGraph.IsWordRepresentable := by
  intro hwr
  obtain ⟨k, hk, w₀, hunif₀, hw₀⟩ := hwr
  let w := w₀.rotate (w₀.idxOf w5EdgeB1)
  have hunif : w.IsKUniform k := (List.isKUniform_rotate_iff k _ w₀).2 hunif₀
  have hw : graphW5Prime.lineGraph.WordRepresents w :=
    (wordRepresents_rotate_iff_of_isKUniform _ hunif₀ _).2 hw₀
  have hhead : w.head? = some w5EdgeB1 :=
    head_rotate_idxOf (mem_of_isKUniform_pos hunif₀ hk w5EdgeB1)
  let s : Finset graphW5Prime.edgeSet := {w5EdgeB1, w5EdgeB2, w5EdgeB3, w5EdgeB4}
  have hs_clique : graphW5Prime.lineGraph.IsClique (s : Set graphW5Prime.edgeSet) := by
    intro x hx y hy hne
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  obtain ⟨u, hu_nodup, hu_mem, hu_head, hu_tail_pair, hu_idx⟩ :=
    exists_cyclicForallOrder_chain_of_clique hs_clique (Finset.mem_insert_self _ _) hw hunif hk
  have hu_idx_pair := hu_idx hhead
  obtain ⟨u_tail, rfl⟩ := List.head?_eq_some_iff.1 hu_head
  rw [List.nodup_cons] at hu_nodup
  have htail_mem : ∀ v, v ∈ u_tail ↔ v = w5EdgeB2 ∨ v = w5EdgeB3 ∨ v = w5EdgeB4 := by
    intro v
    have hm := hu_mem v
    simp only [s, List.mem_cons, Finset.mem_insert, Finset.mem_singleton] at hm
    constructor
    · intro hv
      rcases hm.1 (.inr hv) with rfl | h234
      · exact absurd hv hu_nodup.1
      · exact h234
    · intro h234
      rcases hm.2 (.inr h234) with rfl | hv
      · rcases h234 with h | h | h <;> exact absurd h (by decide)
      · exact hv
  rcases perm_three_cases (by decide) (by decide) (by decide) hu_nodup.2 htail_mem with
    ht | ht | ht | ht | ht | ht
  · -- Case `u = [b₁, b₂, b₃, b₄]`
    rw [ht] at hu_idx_pair
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hu_idx_pair
    exact lineGraph_graphW5Prime_case1_contra hk hunif hw hhead
      hu_idx_pair.2.1.1 hu_idx_pair.2.2.1
  · -- Case `u = [b₁, b₂, b₄, b₃]` (eliminated via probe `e₃` around `b₂`)
    rw [ht] at hu_tail_pair
    simp only [List.tail_cons, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hu_tail_pair
    obtain ⟨⟨hb124, hb123⟩, hb143, -⟩ := hu_tail_pair
    have hb243 : w.CyclicForallOrder w5EdgeB2 w5EdgeB4 w5EdgeB3 :=
      cyclicForallOrder_of_clique_four hw hunif (by decide) (by decide)
        (by decide) (by decide) (by decide) hb124 hb143
    have hb231 : w.CyclicForallOrder w5EdgeB2 w5EdgeB3 w5EdgeB1 :=
      cyclicForallOrder_rotate_triangle hw hunif (by decide) (by decide) (by decide) hb123
    exact not_cyclicForallOrder_sandwich hw hunif (p := w5EdgeE3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hb243 hb231
  · -- Case `u = [b₁, b₃, b₂, b₄]` (eliminated via probe `e₂` around `b₁`)
    rw [ht] at hu_tail_pair
    simp only [List.tail_cons, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hu_tail_pair
    obtain ⟨⟨hb132, -⟩, hb124, -⟩ := hu_tail_pair
    exact not_cyclicForallOrder_sandwich hw hunif (p := w5EdgeE2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hb132 hb124
  · -- Case `u = [b₁, b₃, b₄, b₂]` (eliminated via probe `e₃` around `b₂`)
    rw [ht] at hu_tail_pair
    simp only [List.tail_cons, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hu_tail_pair
    obtain ⟨⟨hb134, hb132⟩, hb142, -⟩ := hu_tail_pair
    have hb321 : w.CyclicForallOrder w5EdgeB3 w5EdgeB2 w5EdgeB1 :=
      cyclicForallOrder_rotate_triangle hw hunif (by decide) (by decide) (by decide) hb132
    have hb213 : w.CyclicForallOrder w5EdgeB2 w5EdgeB1 w5EdgeB3 :=
      cyclicForallOrder_rotate_triangle hw hunif (by decide) (by decide) (by decide) hb321
    have hb342 : w.CyclicForallOrder w5EdgeB3 w5EdgeB4 w5EdgeB2 :=
      cyclicForallOrder_of_clique_four hw hunif (by decide) (by decide)
        (by decide) (by decide) (by decide) hb134 hb142
    have hb423 : w.CyclicForallOrder w5EdgeB4 w5EdgeB2 w5EdgeB3 :=
      cyclicForallOrder_rotate_triangle hw hunif (by decide) (by decide) (by decide) hb342
    have hb234 : w.CyclicForallOrder w5EdgeB2 w5EdgeB3 w5EdgeB4 :=
      cyclicForallOrder_rotate_triangle hw hunif (by decide) (by decide) (by decide) hb423
    exact not_cyclicForallOrder_sandwich hw hunif (p := w5EdgeE3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hb213 hb234
  · -- Case `u = [b₁, b₄, b₂, b₃]` (eliminated via probe `e₂` around `b₁`)
    rw [ht] at hu_tail_pair
    simp only [List.tail_cons, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hu_tail_pair
    obtain ⟨⟨hb142, -⟩, hb123, -⟩ := hu_tail_pair
    exact not_cyclicForallOrder_sandwich hw hunif (p := w5EdgeE2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hb142 hb123
  · -- Case `u = [b₁, b₄, b₃, b₂]` reduced to Case 1 by word reversal + cyclic rotation
    rw [ht] at hu_tail_pair
    simp only [List.tail_cons, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hu_tail_pair
    obtain ⟨⟨hb143, -⟩, hb132, -⟩ := hu_tail_pair
    have hb1_rev : w5EdgeB1 ∈ w.reverse :=
      List.mem_reverse.2 (mem_of_isKUniform_pos hunif hk w5EdgeB1)
    let w' := w.reverse.rotate (w.reverse.idxOf w5EdgeB1)
    have hunif' : w'.IsKUniform k :=
      (List.isKUniform_rotate_iff k _ _).2 ((List.isKUniform_reverse_iff k w).2 hunif)
    have hw' : graphW5Prime.lineGraph.WordRepresents w' :=
      (wordRepresents_rotate_iff_of_isKUniform _
        ((List.isKUniform_reverse_iff k w).2 hunif) _).2
        ((wordRepresents_reverse_iff _ w).2 hw)
    have hhead' : w'.head? = some w5EdgeB1 := head_rotate_idxOf hb1_rev
    have hw'23 : w'.CyclicForallOrder w5EdgeB1 w5EdgeB2 w5EdgeB3 :=
      (List.cyclicForallOrder_rotate_iff _ _ _ _ _).2
        ((List.cyclicForallOrder_reverse_iff w _ _ _).2 hb132)
    have hw'34 : w'.CyclicForallOrder w5EdgeB1 w5EdgeB3 w5EdgeB4 :=
      (List.cyclicForallOrder_rotate_iff _ _ _ _ _).2
        ((List.cyclicForallOrder_reverse_iff w _ _ _).2 hb143)
    obtain ⟨u', hu'_nodup, hu'_mem, hu'_head, hu'_tail_pair, hu'_idx⟩ :=
      exists_cyclicForallOrder_chain_of_clique hs_clique (Finset.mem_insert_self _ _) hw' hunif' hk
    have hu'_idx_pair := hu'_idx hhead'
    obtain ⟨u'_tail, rfl⟩ := List.head?_eq_some_iff.1 hu'_head
    rw [List.nodup_cons] at hu'_nodup
    have htail'_mem : ∀ v, v ∈ u'_tail ↔ v = w5EdgeB2 ∨ v = w5EdgeB3 ∨ v = w5EdgeB4 := by
      intro v
      have hm := hu'_mem v
      simp only [s, List.mem_cons, Finset.mem_insert, Finset.mem_singleton] at hm
      constructor
      · intro hv
        rcases hm.1 (.inr hv) with rfl | h234
        · exact absurd hv hu'_nodup.1
        · exact h234
      · intro h234
        rcases hm.2 (.inr h234) with rfl | hv
        · rcases h234 with h | h | h <;> exact absurd h (by decide)
        · exact hv
    have hut' : u'_tail = [w5EdgeB2, w5EdgeB3, w5EdgeB4] := by
      rcases perm_three_cases (by decide) (by decide) (by decide) hu'_nodup.2 htail'_mem with
        h | h | h | h | h | h
      · exact h
      · rw [h] at hu'_tail_pair
        simp only [List.tail_cons, List.pairwise_cons, List.mem_cons] at hu'_tail_pair
        exact (not_cyclicExistsOrder_of_cyclicForallOrder hw' hunif' (by decide) (by decide)
          hw'34 (hu'_tail_pair.2.1 w5EdgeB3 (.inl rfl)).cyclicExistsOrder).elim
      · rw [h] at hu'_tail_pair
        simp only [List.tail_cons, List.pairwise_cons, List.mem_cons] at hu'_tail_pair
        exact (not_cyclicExistsOrder_of_cyclicForallOrder hw' hunif' (by decide) (by decide)
          hw'23 (hu'_tail_pair.1 w5EdgeB2 (.inl rfl)).cyclicExistsOrder).elim
      · rw [h] at hu'_tail_pair
        simp only [List.tail_cons, List.pairwise_cons, List.mem_cons] at hu'_tail_pair
        exact (not_cyclicExistsOrder_of_cyclicForallOrder hw' hunif' (by decide) (by decide)
          hw'23 (hu'_tail_pair.1 w5EdgeB2 (.inr (.inl rfl))).cyclicExistsOrder).elim
      · rw [h] at hu'_tail_pair
        simp only [List.tail_cons, List.pairwise_cons, List.mem_cons] at hu'_tail_pair
        exact (not_cyclicExistsOrder_of_cyclicForallOrder hw' hunif' (by decide) (by decide)
          hw'34 (hu'_tail_pair.1 w5EdgeB3 (.inr (.inl rfl))).cyclicExistsOrder).elim
      · rw [h] at hu'_tail_pair
        simp only [List.tail_cons, List.pairwise_cons, List.mem_cons] at hu'_tail_pair
        exact (not_cyclicExistsOrder_of_cyclicForallOrder hw' hunif' (by decide) (by decide)
          hw'34 (hu'_tail_pair.1 w5EdgeB3 (.inl rfl)).cyclicExistsOrder).elim
    rw [hut'] at hu'_idx_pair
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hu'_idx_pair
    exact lineGraph_graphW5Prime_case1_contra hk hunif' hw' hhead'
      hu'_idx_pair.2.1.1 hu'_idx_pair.2.2.1

/-! ### 5. Graph $A$ and Non-Word-Representability of $A$ and $L(A)$ -/

/-- The 7-vertex, 12-edge graph $A$ consisting of a 5-cycle on `{0, 1, 2, 3, 4}`, vertex `5`
adjacent to `{0, 2, 3}`, and vertex `6` adjacent to `{1, 2, 3, 4}`. -/
def graphA : SimpleGraph (Fin 7) where
  Adj u v :=
    (u.1 < 5 ∧ v.1 < 5 ∧ ((u.1 + 1) % 5 = v.1 ∨ (v.1 + 1) % 5 = u.1)) ∨
      (u = 5 ∧ (v = 0 ∨ v = 2 ∨ v = 3)) ∨ (v = 5 ∧ (u = 0 ∨ u = 2 ∨ u = 3)) ∨
      (u = 6 ∧ 1 ≤ v.1 ∧ v.1 ≤ 4) ∨ (v = 6 ∧ 1 ≤ u.1 ∧ u.1 ≤ 4)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, h1 | h2⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    · omega
    · omega
    · rcases h with h | h | h <;> exact absurd h (by decide)
    · rcases h with h | h | h <;> exact absurd h (by decide)
    · omega
    · omega⟩

/-- Definitional equation for `graphA`. -/
lemma graphA_def :
    graphA =
      { Adj := fun u v : Fin 7 ↦
          (u.1 < 5 ∧ v.1 < 5 ∧ ((u.1 + 1) % 5 = v.1 ∨ (v.1 + 1) % 5 = u.1)) ∨
            (u = 5 ∧ (v = 0 ∨ v = 2 ∨ v = 3)) ∨ (v = 5 ∧ (u = 0 ∨ u = 2 ∨ u = 3)) ∨
            (u = 6 ∧ 1 ≤ v.1 ∧ v.1 ≤ 4) ∨ (v = 6 ∧ 1 ≤ u.1 ∧ u.1 ≤ 4)
        symm := ⟨fun _ _ h ↦ by tauto⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨_, _, h1 | h2⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
          · omega
          · omega
          · rcases h with h | h | h <;> exact absurd h (by decide)
          · rcases h with h | h | h <;> exact absurd h (by decide)
          · omega
          · omega⟩ } := by rfl

/-- Adjacency characterization for `graphA`. -/
@[simp, grind =]
theorem graphA_adj (u v : Fin 7) :
    graphA.Adj u v ↔
      (u.1 < 5 ∧ v.1 < 5 ∧ ((u.1 + 1) % 5 = v.1 ∨ (v.1 + 1) % 5 = u.1)) ∨
        (u = 5 ∧ (v = 0 ∨ v = 2 ∨ v = 3)) ∨ (v = 5 ∧ (u = 0 ∨ u = 2 ∨ u = 3)) ∨
        (u = 6 ∧ 1 ≤ v.1 ∧ v.1 ≤ 4) ∨ (v = 6 ∧ 1 ≤ u.1 ∧ u.1 ≤ 4) := by rfl

/-- Decidability of adjacency in `graphA`. -/
instance instDecidableRelGraphAAdj : DecidableRel graphA.Adj :=
  fun u v ↦ decidable_of_iff' _ (graphA_adj u v)

/-- Decidability of adjacency in `graphA.lineGraph`. -/
instance instDecidableRelLineGraphGraphAAdj : DecidableRel graphA.lineGraph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ lineGraph_adj_iff_exists

/-- `graphA` has exactly 12 edges. -/
theorem card_edgeSet_graphA :
    Fintype.card graphA.edgeSet = 12 := by decide

/-- `graphW5Prime` is contained as a subgraph in `graphA` (sending rim `(0, 1, 2, 3, 4)` to
`(1, 2, 3, 4, 0)` and hub `5` to `6`). -/
theorem graphW5Prime_isContained_graphA :
    graphW5Prime ⊑ graphA := by
  let f : Fin 6 → Fin 7
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 3
    | ⟨3, _⟩ => 4
    | ⟨4, _⟩ => 0
    | ⟨5, _⟩ => 6
  have hinj : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro i j hadj
  fin_cases i <;> fin_cases j <;> revert hadj <;> decide

/-- The line graph of `graphA` ($L(A)$) is non-word-representable. -/
theorem not_isWordRepresentable_lineGraph_graphA :
    ¬ graphA.lineGraph.IsWordRepresentable :=
  fun hA ↦ not_isWordRepresentable_lineGraph_graphW5Prime
    (hA.of_isIndContained graphW5Prime_isContained_graphA.isIndContained_lineGraph)

private lemma graphA_step_contra {D : Digraph (Fin 7)}
    (hD : D.IsSemiTransitiveOrientationOf graphA)
    (u₁ u₂ u₃ s₁ s₂ s₃ : Fin 7)
    (h0s1 : D.Adj 0 s₁) (h0s2 : D.Adj 0 s₂) (h0s3 : D.Adj 0 s₃)
    (h12 : D.Adj u₁ u₂) (h23 : D.Adj u₂ u₃)
    (hu1u3 : graphA.Adj u₁ u₃) (hu2u3 : graphA.Adj u₂ u₃)
    (hs10 : graphA.Adj s₁ 0) (hs20 : graphA.Adj s₂ 0) (hs30 : graphA.Adj s₃ 0)
    (hu3s2 : graphA.Adj u₃ s₂) (hs2u1 : graphA.Adj s₂ u₁) (hu3s1 : graphA.Adj u₃ s₁)
    (hu1s3 : graphA.Adj u₁ s₃) (hu2s1 : graphA.Adj u₂ s₁) (hu2s3 : graphA.Adj u₂ s₃)
    (hnot_0u1 : ¬ graphA.Adj 0 u₁) (hnot_0u2 : ¬ graphA.Adj 0 u₂) (hnot_0u3 : ¬ graphA.Adj 0 u₃)
    (hnot_u1s1 : ¬ graphA.Adj u₁ s₁) (hnot_u2s2 : ¬ graphA.Adj u₂ s₂)
    (hnot_u3s3 : ¬ graphA.Adj u₃ s₃) : False := by
  obtain ⟨hu1_s2, hs2_u3⟩ := hD.eq_of_four_cycle h12 h23 hu3s2 hs2u1 (.inr hnot_u2s2)
  obtain ⟨-, hs1_u3⟩ := hD.eq_of_four_cycle h0s2 hs2_u3 hu3s1 hs10 (.inl hnot_0u3)
  rcases hD.isOrientationOf.adj_or_adj_of_adj hu1s3 with h_u1s3 | h_s3u1
  · rcases hD.isOrientationOf.adj_or_adj_of_adj hu2s1 with h_u2s1 | h_s1u2
    · obtain ⟨-, hu3_s1⟩ :=
        hD.eq_of_four_cycle h12 h_u2s1 hu3s1.symm hu1u3.symm (.inl hnot_u1s1)
      exact hD.isOrientationOf.isOriented.not_adj_symm hs1_u3 hu3_s1
    · obtain ⟨-, hs3_u2⟩ := hD.eq_of_four_cycle h0s1 h_s1u2 hu2s3 hs30 (.inl hnot_0u2)
      obtain ⟨-, hu3_u2⟩ :=
        hD.eq_of_four_cycle h_u1s3 hs3_u2 hu2u3 hu1u3.symm (.inr fun h ↦ hnot_u3s3 h.symm)
      exact hD.isOrientationOf.isOriented.not_adj_symm h23 hu3_u2
  · obtain ⟨-, hs2_u1⟩ := hD.eq_of_four_cycle h0s3 h_s3u1 hs2u1.symm hs20 (.inl hnot_0u1)
    exact hD.isOrientationOf.isOriented.not_adj_symm hu1_s2 hs2_u1

/-- The graph `graphA` itself is non-word-representable. -/
theorem graphA_not_isWordRepresentable :
    ¬ graphA.IsWordRepresentable := by
  intro hwr
  obtain ⟨k, hk, w₀, hunif₀, hw₀⟩ := hwr
  let w := w₀.rotate (w₀.idxOf (0 : Fin 7))
  have hunif : w.IsKUniform k := (List.isKUniform_rotate_iff k _ w₀).2 hunif₀
  have hw : graphA.WordRepresents w := (wordRepresents_rotate_iff_of_isKUniform _ hunif₀ _).2 hw₀
  have hmem : ∀ x : Fin 7, x ∈ w := mem_of_isKUniform_pos hunif hk
  have hhead : w.head? = some (0 : Fin 7) :=
    head_rotate_idxOf (mem_of_isKUniform_pos hunif₀ hk 0)
  let D := Digraph.firstOccurrenceOrientation graphA w
  have hD : D.IsSemiTransitiveOrientationOf graphA :=
    hw.isSemiTransitiveOrientationOf_firstOccurrenceOrientation hunif hk
  have h04 : D.Adj 0 4 := firstOccurrenceOrientation_adj_of_head hhead (by decide)
  have h01 : D.Adj 0 1 := firstOccurrenceOrientation_adj_of_head hhead (by decide)
  have h05 : D.Adj 0 5 := firstOccurrenceOrientation_adj_of_head hhead (by decide)
  have hne23 : w.idxOf (2 : Fin 7) ≠ w.idxOf 3 :=
    fun h ↦ (by decide : (2 : Fin 7) ≠ 3) ((List.idxOf_inj (hmem 2)).1 h)
  have hne26 : w.idxOf (2 : Fin 7) ≠ w.idxOf 6 :=
    fun h ↦ (by decide : (2 : Fin 7) ≠ 6) ((List.idxOf_inj (hmem 2)).1 h)
  have hne36 : w.idxOf (3 : Fin 7) ≠ w.idxOf 6 :=
    fun h ↦ (by decide : (3 : Fin 7) ≠ 6) ((List.idxOf_inj (hmem 3)).1 h)
  rcases order_three_lt hne23 hne26 hne36 with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact graphA_step_contra hD 2 3 6 4 1 5 h04 h01 h05
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h1)
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact graphA_step_contra hD 2 6 3 4 5 1 h04 h05 h01
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h1)
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact graphA_step_contra hD 3 2 6 1 4 5 h01 h04 h05
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h1)
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact graphA_step_contra hD 3 6 2 1 5 4 h01 h05 h04
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h1)
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact graphA_step_contra hD 6 2 3 5 4 1 h05 h04 h01
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h1)
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact graphA_step_contra hD 6 3 2 5 1 4 h05 h01 h04
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h1)
      (firstOccurrenceOrientation_adj_of_idxOf_lt (by decide) h2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Papers.arxiv_2509_03339
