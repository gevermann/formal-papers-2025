module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, "Marcello's completion of
   graphs", arXiv:2507.02015, https://arxiv.org/abs/2507.02015. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02015.Sequences
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Tactic.FinCases

/-!
# Active-Degree Bounds, `P_6` Examples, Termination Note, and `P_3 ∪ K_1`

This module formalizes the active-degree edge-counting bounds and foundational examples in
Section 2 of Johan Kok, *Marcello's completion of graphs* (`arXiv:2507.02015`,
`Rev5-Marcello_s_completion_of_Graph_Revised.tex`): Figures 1--3 (`P_6`), Note on
termination and non-uniqueness (`L166--168`), Theorem 1, Corollary 1, the `3|E(G)|` observation
(`L188`), and Figures 4--6 (`P_3 ∪ K_1`). It also
provides finite-step verification helpers (`stepGraph`, `marcelloGlobalFrom_stepGraph`,
`marcelloGlobalStep_top_of_finsetMap`).

## Main declarations

* `stepGraph`, `marcelloGlobalFrom_stepGraph`, `marcelloGlobalStep_top_of_finsetMap`: finite
  execution and completion helpers.
* `edgeFinset_card_le_add_deg`: single-step edge-count bound via active vertex degrees.
* `theorem1_active_degree_sum`: Theorem 1 (`\label{thm1}`, L169--181).
* `corollary1_two_le_of_lt`: Corollary 1 (`\label{cor1}`, L182--187).
* `obs_three_times_edges`: `3 * |E(G)|` simplification when `deg_G(v) < n - 1` (`L188`).
* `fig1_pathGraph_six_marcelloNumber`, `fig2_pathGraph_six_step_top`,
  `fig3_pathGraph_six_step_ne_top`: `P_6` examples (`L82--163`).
* `note_termination`, `note_nonunique_step`: Note (`L166--168`).
* `fig4_pathThree_sum_bot_one`: `P_3 ∪ K_1` converse counterexample (`L189--246`).
-/

public section

namespace Papers.arxiv_2507_02015

open SimpleGraph

section FiniteHelpers

/-- Computable star-edge addition using a `Finset V` of target non-neighbors. -/
@[expose] def stepGraph {V : Type*} (H : SimpleGraph V) (v : V) (S : Finset V) :
    SimpleGraph V where
  Adj x y := H.Adj x y ∨ x ≠ y ∧ ((x = v ∧ y ∈ S) ∨ (y = v ∧ x ∈ S))
  symm.symm _ _ h := by
    rcases h with h | ⟨hne, ⟨rfl, hy⟩ | ⟨rfl, hx⟩⟩
    · exact Or.inl (H.adj_symm h)
    · exact Or.inr ⟨hne.symm, Or.inr ⟨rfl, hy⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨rfl, hx⟩⟩
  loopless.irrefl _ h := by
    rcases h with h | ⟨hne, _⟩
    · exact H.loopless.irrefl _ h
    · exact hne rfl

/-- Decidable adjacency instance for `stepGraph H v S`. -/
scoped instance instDecidableRelStepGraph {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) (S : Finset V) :
    DecidableRel (stepGraph H v S).Adj :=
  fun x y ↦ inferInstanceAs <|
    Decidable (H.Adj x y ∨ x ≠ y ∧ ((x = v ∧ y ∈ S) ∨ (y = v ∧ x ∈ S)))

/-- Decidable adjacency instance for disjoint union `G ⊕g H`. -/
scoped instance instDecidableRelSumAdj {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G ⊕g H).Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u v
  | .inr u, .inr v => ‹DecidableRel H.Adj› u v
  | .inl _, .inr _ => isFalse (SimpleGraph.not_adj_sum_inl_inr _ _)
  | .inr _, .inl _ => isFalse (fun h ↦ SimpleGraph.not_adj_sum_inl_inr _ _ h.symm)

open scoped Papers.arxiv_2507_02015

/-- Degree expressed via `Finset.univ.filter (G.Adj v)` using the supplied `[DecidableRel]`
instance so concrete `Fin` evaluations reduce without `LocallyFinite` diamonds. -/
theorem degree_eq_card_filter_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) [Fintype (G.neighborSet v)] :
    G.degree v = (Finset.univ.filter (fun w ↦ G.Adj v w)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_def,
    Set.toFinset_card]
  convert Fintype.card_subtype (fun w ↦ G.Adj v w)
  simp

/-- `stepGraph H v S` agrees with `addStarEdges H v ↑S`. -/
theorem stepGraph_eq_addStarEdges {V : Type*} (H : SimpleGraph V) (v : V) (S : Finset V) :
    stepGraph H v S = addStarEdges H v ↑S := by
  ext x y
  simp [stepGraph]

private lemma nonNeighbors_ncard_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    (nonNeighbors H v).ncard = (Finset.univ.filter (fun w ↦ w ≠ v ∧ ¬H.Adj v w)).card := by
  have heq : nonNeighbors H v = ↑(Finset.univ.filter (fun w ↦ w ≠ v ∧ ¬H.Adj v w)) := by
    ext w; simp
  rw [heq, Set.ncard_coe_finset]

/-- Finite-step execution helper for `MarcelloGlobalFrom` using `Finset V` sets and `stepGraph`. -/
theorem marcelloGlobalFrom_stepGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G H H' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {X : Finset V} (v : V) (hv : v ∈ X) (w u : V) (hwX : w ∈ X) (hu_ne : u ≠ w)
    (hu_na : ¬H.Adj w u) (S : Finset V) (hS_sub : ∀ z ∈ S, z ≠ v ∧ ¬H.Adj v z)
    (hS_card : S.card = min (G.degree v)
      (Finset.univ.filter (fun z ↦ z ≠ v ∧ ¬H.Adj v z)).card)
    (hrest : MarcelloGlobalFrom G ↑(X.erase v) (stepGraph H v S) H') :
    MarcelloGlobalFrom G ↑X H H' := by
  have hnot : ∃ q ∈ (↑X : Set V), ¬H.IsUniversal q :=
    ⟨w, Finset.mem_coe.mpr hwX, fun huniv ↦ hu_na (huniv hu_ne.symm)⟩
  refine MarcelloGlobalFrom.step v (Finset.mem_coe.mpr hv) hnot ↑S
    (fun z hz ↦ hS_sub z (Finset.mem_coe.mp hz)) ?_ ?_
  · rw [Set.ncard_coe_finset, SimpleGraph.ncard_neighborSet, nonNeighbors_ncard_eq_filter]
    exact hS_card
  · simpa [Finset.coe_erase, stepGraph_eq_addStarEdges] using hrest

/-- Finset-map criterion proving `MarcelloGlobalStep G ⊤` in one global iteration. -/
theorem marcelloGlobalStep_top_of_finsetMap {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : V → Finset V)
    (hmem : ∀ v, (S v).Nonempty → 0 < G.degree v ∧ G.degree v < Fintype.card V - 1)
    (hcard : ∀ v, (S v).card ≤ G.degree v)
    (hcov : ∀ x y, x ≠ y → G.Adj x y ∨ y ∈ S x ∨ x ∈ S y) :
    MarcelloGlobalStep G ⊤ := by
  refine marcelloGlobalStep_top_of_edgeMap G (fun v ↦ ↑(S v)) ?_ ?_ ?_
  · intro v ⟨w, hw⟩
    rw [Finset.mem_coe] at hw
    rw [mem_activeVertices_iff_degree]
    exact hmem v ⟨w, hw⟩
  · intro v
    rw [Set.ncard_coe_finset, SimpleGraph.ncard_neighborSet]
    exact hcard v
  · ext x y
    simp only [SimpleGraph.sup_adj, symmEdgesGraph_adj, Finset.mem_coe, SimpleGraph.top_adj]
    refine ⟨?_, fun hne ↦ ?_⟩
    · rintro (h | ⟨hne, _⟩)
      · exact G.ne_of_adj h
      · exact hne
    · rcases hcov x y hne with h | h | h
      · exact Or.inl h
      · exact Or.inr ⟨hne, Or.inl h⟩
      · exact Or.inr ⟨hne, Or.inr h⟩

end FiniteHelpers

section ActiveDegreeBounds

/-- Edge-count upper bound after one global iteration: `|E(G₁)| ≤ ∑_{active} deg_G(v) + |E(G)|`. -/
theorem edgeFinset_card_le_add_deg {V : Type*} [Fintype V]
    {G G₁ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₁.Adj]
    (hstep : MarcelloGlobalStep G G₁) :
    G₁.edgeFinset.card ≤
      ∑ v ∈ Finset.univ.filter (fun v ↦ 0 < G.degree v ∧ G.degree v < Fintype.card V - 1),
        G.degree v + G.edgeFinset.card := by
  classical
  obtain ⟨f, hf_mem, hf_card, _, hG₁⟩ := hstep.exists_edgeMap
  let act : Finset V :=
    Finset.univ.filter (fun v ↦ 0 < G.degree v ∧ G.degree v < Fintype.card V - 1)
  let addedEdges : Finset (Sym2 V) :=
    act.biUnion (fun v ↦ (Finset.univ.filter (fun w ↦ w ∈ f v)).image (s(v, ·)))
  have hsub : G₁.edgeFinset ⊆ addedEdges ∪ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet, hG₁, SimpleGraph.sup_adj, symmEdgesGraph_adj] at he
      rw [Finset.mem_union, SimpleGraph.mem_edgeFinset]
      rcases he with h | ⟨hne, hy | hx⟩
      · exact Or.inr h
      · refine Or.inl (Finset.mem_biUnion.mpr ⟨x, ?_, ?_⟩)
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (mem_activeVertices_iff_degree G x).mp (hf_mem x ⟨y, hy⟩)⟩
        · exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
      · refine Or.inl (Finset.mem_biUnion.mpr ⟨y, ?_, ?_⟩)
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (mem_activeVertices_iff_degree G y).mp (hf_mem y ⟨x, hx⟩)⟩
        · exact Finset.mem_image.mpr
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Sym2.eq_swap⟩
  have hcard_added : addedEdges.card ≤ ∑ v ∈ act, G.degree v := by
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun v _ ↦ ?_)
    refine (Finset.card_image_le).trans ?_
    have hfv : (↑(Finset.univ.filter (fun w ↦ w ∈ f v)) : Set V) = f v := by
      ext w; simp
    rw [← Set.ncard_coe_finset, hfv, ← SimpleGraph.ncard_neighborSet]
    exact hf_card v
  have hc := Finset.card_le_card hsub
  have hu := Finset.card_union_le addedEdges G.edgeFinset
  dsimp only [act] at hcard_added
  omega

private lemma card_edgeFinset_of_eq_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G = ⊤) :
    G.edgeFinset.card = Fintype.card V * (Fintype.card V - 1) / 2 := by
  classical
  have heq : G.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e; simp [SimpleGraph.mem_edgeFinset, h]
  rw [heq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right]

/-- Theorem 1 (`\label{thm1}`, L169--181): if `G` has `\varpi(G) = 1` (which automatically forces
`G` to be non-complete, non-null, and of order `n ≥ 3`), then
`∑_{0 < deg(v) < n-1} deg(v) + |E(G)| ≥ n(n - 1) / 2`. -/
theorem theorem1_active_degree_sum {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hvarpi : marcelloNumber G = 1) :
    Fintype.card V * (Fintype.card V - 1) / 2 ≤
      (∑ v ∈ Finset.univ.filter (fun v ↦ 0 < G.degree v ∧ G.degree v < Fintype.card V - 1),
        G.degree v) + G.edgeFinset.card := by
  have hreach : MarcelloReachable G 1 ⊤ := marcelloNumber_le_natCast_iff.mp (hvarpi ▸ le_rfl)
  cases hreach with
  | succ hstep hrest =>
    rw [marcelloReachable_zero_iff] at hrest
    subst hrest
    classical
    have hle := edgeFinset_card_le_add_deg (G₁ := (⊤ : SimpleGraph V)) hstep
    rw [card_edgeFinset_of_eq_top (G := (⊤ : SimpleGraph V)) rfl] at hle
    exact hle

/-- Corollary 1 (`\label{cor1}`, L182--187): if `∑_{0 < deg(v) < n-1} deg(v) + |E(G)| <
n(n - 1) / 2`, then `\varpi(G) ≥ 2`. -/
theorem corollary1_two_le_of_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hlt : (∑ v ∈ Finset.univ.filter
      (fun v ↦ 0 < G.degree v ∧ G.degree v < Fintype.card V - 1),
      G.degree v) + G.edgeFinset.card < Fintype.card V * (Fintype.card V - 1) / 2) :
    2 ≤ marcelloNumber G := by
  rw [← Nat.cast_two, natCast_le_marcelloNumber_iff]
  intro j hj hr
  have hj_cases : j = 0 ∨ j = 1 := by omega
  rcases hj_cases with rfl | rfl
  · rw [marcelloReachable_zero_iff] at hr
    have hcard := card_edgeFinset_of_eq_top hr.symm
    omega
  · cases hr with
    | succ hstep hrest =>
      rw [marcelloReachable_zero_iff] at hrest
      subst hrest
      classical
      have hle := edgeFinset_card_le_add_deg (G₁ := (⊤ : SimpleGraph V)) hstep
      rw [card_edgeFinset_of_eq_top (G := (⊤ : SimpleGraph V)) rfl] at hle
      omega

/-- Observation (L188): when `deg_G(v) < n - 1` for every vertex `v`, the active degree sum plus
`|E(G)|` simplifies to `3 * |E(G)|`. -/
theorem obs_three_times_edges {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hnonuniv : ∀ v, G.degree v < Fintype.card V - 1) :
    (∑ v ∈ Finset.univ.filter (fun v ↦ 0 < G.degree v ∧ G.degree v < Fintype.card V - 1),
      G.degree v) + G.edgeFinset.card = 3 * G.edgeFinset.card := by
  have hsum : ∑ v ∈ Finset.univ.filter
      (fun v ↦ 0 < G.degree v ∧ G.degree v < Fintype.card V - 1), G.degree v =
      ∑ v : V, G.degree v := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v ↦ 0 < G.degree v ∧ G.degree v < Fintype.card V - 1) (fun v ↦ G.degree v)]
    have hzero : ∑ v ∈ Finset.univ.filter
        (fun v ↦ ¬(0 < G.degree v ∧ G.degree v < Fintype.card V - 1)), G.degree v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        rw [Finset.mem_filter] at hv
        have := hnonuniv v
        omega
    omega
  rw [hsum, SimpleGraph.sum_degrees_eq_twice_card_edges]
  omega

end ActiveDegreeBounds

section FiguresAndNote

open scoped Papers.arxiv_2507_02015

private def p6Fig2Map (v : Fin 6) : Finset (Fin 6) :=
  match v with
  | 0 => {2}
  | 1 => {3, 5}
  | 2 => {4, 5}
  | 3 => {0, 5}
  | 4 => {0, 1}
  | 5 => {0}

/-- Figure 2 (`L82--134`): `pathGraph 6` can be completed in one global iteration (`G_1 = K_6`). -/
theorem fig2_pathGraph_six_step_top : MarcelloGlobalStep (pathGraph 6) ⊤ := by
  refine marcelloGlobalStep_top_of_finsetMap p6Fig2Map ?_ ?_ ?_
  · intro v _; fin_cases v <;> decide
  · intro v; fin_cases v <;> decide
  · intro x y hne; fin_cases x <;> fin_cases y <;> simp_all [p6Fig2Map, pathGraph_adj]

/-- Figure 1 (`L82--103`): `\varpi(P_6) = 1`. -/
theorem fig1_pathGraph_six_marcelloNumber : marcelloNumber (pathGraph 6) = 1 := by
  refine le_antisymm ?_ (one_le_marcelloNumber_of_ne_top fun h ↦ ?_)
  · exact marcelloNumber_le_natCast (MarcelloReachable.succ fig2_pathGraph_six_step_top
      MarcelloReachable.zero)
  · have hadj : (pathGraph 6).Adj 0 2 := h ▸ (by decide : (0 : Fin 6) ≠ 2)
    exact absurd hadj (by decide)

private def fig3H : SimpleGraph (Fin 6) :=
  stepGraph (stepGraph (stepGraph (stepGraph (stepGraph (stepGraph
    (pathGraph 6) 0 {3}) 1 {3, 4}) 2 {4, 5}) 3 {5}) 4 {0}) 5 {1}

/-- Figure 3 (`L82, L136--163`): `P_6` also admits a global iteration not reaching `K_6`. -/
theorem fig3_pathGraph_six_step_ne_top :
    ∃ H : SimpleGraph (Fin 6), MarcelloGlobalStep (pathGraph 6) H ∧ H ≠ ⊤ := by
  refine ⟨fig3H, ?_, ?_⟩
  · have hX0 : activeVertices (pathGraph 6) = ↑(Finset.univ : Finset (Fin 6)) := by
      ext v; simp only [Finset.coe_univ, Set.mem_univ, iff_true, mem_activeVertices_iff_degree]
      fin_cases v <;> decide
    rw [marcelloGlobalStep_def, hX0]
    refine marcelloGlobalFrom_stepGraph 0 (by decide) 0 2 (by decide) (by decide) (by decide)
      {3} (by decide) (by decide) ?_
    refine marcelloGlobalFrom_stepGraph 1 (by decide) 1 4 (by decide) (by decide) (by decide)
      {3, 4} (by decide) (by decide) ?_
    refine marcelloGlobalFrom_stepGraph 2 (by decide) 2 5 (by decide) (by decide) (by decide)
      {4, 5} (by decide) (by decide) ?_
    refine marcelloGlobalFrom_stepGraph 3 (by decide) 3 5 (by decide) (by decide) (by decide)
      {5} (by decide) (by decide) ?_
    refine marcelloGlobalFrom_stepGraph 4 (by decide) 4 0 (by decide) (by decide) (by decide)
      {0} (by decide) (by decide) ?_
    refine marcelloGlobalFrom_stepGraph 5 (by decide) 5 0 (by decide) (by decide) (by decide)
      {1} (by decide) (by decide) ?_
    exact MarcelloGlobalFrom.done (Or.inr (Or.inl (by ext x; fin_cases x <;> simp)))
  · intro htop
    have hadj : fig3H.Adj 0 5 := htop ▸ (by decide : (0 : Fin 6) ≠ 5)
    unfold fig3H at hadj
    exact absurd hadj (by decide)

/-- Note (L166--168, termination): every finite non-null graph completes in finitely many steps. -/
theorem note_termination {V : Type*} [Finite V] {G : SimpleGraph V} (hbot : G ≠ ⊥) :
    marcelloNumber G ≠ ⊤ :=
  marcelloNumber_ne_top_of_ne_bot hbot

/-- Note (L166--168, non-uniqueness): a single global iteration can yield non-isomorphic
resultant graphs (witnessed on `P_6` by Figures 2 and 3). -/
theorem note_nonunique_step :
    ∃ (G H₁ H₂ : SimpleGraph (Fin 6)),
      MarcelloGlobalStep G H₁ ∧ MarcelloGlobalStep G H₂ ∧ ¬Nonempty (H₁ ≃g H₂) := by
  obtain ⟨H, hstep, hne⟩ := fig3_pathGraph_six_step_ne_top
  refine ⟨pathGraph 6, ⊤, H, fig2_pathGraph_six_step_top, hstep, ?_⟩
  rintro ⟨e⟩
  have htop : H = ⊤ := by
    ext x y
    rw [SimpleGraph.top_adj]
    refine ⟨H.ne_of_adj, fun hxy ↦ ?_⟩
    exact (e.symm.map_adj_iff).mp (by simp [e.symm.injective.ne hxy])
  exact hne htop

/-- Figures 4--6 (`L189--246`): `P_3 ∪ K_1` satisfies `∑_{active} deg(G) + |E(G)| = 6 =
n(n - 1) / 2`, yet no single global iteration yields `K_4` and `\varpi(P_3 ∪ K_1) = 2`. -/
theorem fig4_pathThree_sum_bot_one :
    let G : SimpleGraph (Fin 3 ⊕ Fin 1) := pathGraph 3 ⊕g ⊥
    (∑ v ∈ Finset.univ.filter
      (fun v ↦ 0 < G.degree v ∧ G.degree v < Fintype.card (Fin 3 ⊕ Fin 1) - 1),
      G.degree v) + G.edgeFinset.card =
        Fintype.card (Fin 3 ⊕ Fin 1) * (Fintype.card (Fin 3 ⊕ Fin 1) - 1) / 2 ∧
      (∀ G₁, MarcelloGlobalStep G G₁ → G₁ ≠ ⊤) ∧ marcelloNumber G = 2 := by
  intro G
  have hG_edges : G.edgeFinset.card = 2 := by
    have hs := G.sum_degrees_eq_twice_card_edges
    simp only [degree_eq_card_filter_adj] at hs
    have h4 : (∑ v : Fin 3 ⊕ Fin 1, (Finset.univ.filter (fun w ↦ G.Adj v w)).card) = 4 := by
      decide
    omega
  have hact_sum : ∑ v ∈ Finset.univ.filter
      (fun v ↦ 0 < G.degree v ∧ G.degree v < Fintype.card (Fin 3 ⊕ Fin 1) - 1),
      G.degree v = 4 := by
    simp only [degree_eq_card_filter_adj]; decide
  have hsum : (∑ v ∈ Finset.univ.filter
      (fun v ↦ 0 < G.degree v ∧ G.degree v < Fintype.card (Fin 3 ⊕ Fin 1) - 1),
      G.degree v) + G.edgeFinset.card =
        Fintype.card (Fin 3 ⊕ Fin 1) * (Fintype.card (Fin 3 ⊕ Fin 1) - 1) / 2 := by
    have h6 : Fintype.card (Fin 3 ⊕ Fin 1) * (Fintype.card (Fin 3 ⊕ Fin 1) - 1) / 2 = 6 := by decide
    omega
  have hno1 : ∀ G₁, MarcelloGlobalStep G G₁ → G₁ ≠ ⊤ := by
    intro G₁ hstep htop
    subst htop
    classical
    obtain ⟨f, hf_mem, hf_card, hf_nonadj, heq⟩ := hstep.exists_edgeMap
    have hcard_1 : (f (.inl 1)).ncard ≤ 1 := by
      have hsub : f (.inl 1) ⊆ {.inr 0} := by
        intro w hw
        obtain ⟨hne, hna⟩ := hf_nonadj (.inl 1) w hw
        rcases w with i | j
        · fin_cases i
          · exact absurd (SimpleGraph.sum_adj_inl.mpr (by decide : (pathGraph 3).Adj 1 0)) hna
          · exact absurd rfl hne
          · exact absurd (SimpleGraph.sum_adj_inl.mpr (by decide : (pathGraph 3).Adj 1 2)) hna
        · fin_cases j; simp
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
    have hdeg0 : G.degree (.inl 0) = 1 := by simp only [degree_eq_card_filter_adj]; decide
    have hdeg2 : G.degree (.inl 2) = 1 := by simp only [degree_eq_card_filter_adj]; decide
    have hcard_0 : (f (.inl 0)).ncard ≤ 1 := by
      simpa [SimpleGraph.ncard_neighborSet, hdeg0] using hf_card (.inl 0)
    have hcard_2 : (f (.inl 2)).ncard ≤ 1 := by
      simpa [SimpleGraph.ncard_neighborSet, hdeg2] using hf_card (.inl 2)
    have hcard_3 : f (.inr 0) = ∅ := by
      by_contra hne
      have hne' : (f (.inr 0)).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
      have hact := hf_mem (.inr 0) hne'
      rw [mem_activeVertices_iff_degree, degree_eq_card_filter_adj] at hact
      exact absurd hact.1 (by decide)
    let addedEdges : Finset (Sym2 (Fin 3 ⊕ Fin 1)) :=
      ({Sum.inl 0, Sum.inl 1, Sum.inl 2} : Finset _).biUnion
        (fun v ↦ (Finset.univ.filter (fun w ↦ w ∈ f v)).image (s(v, ·)))
    have hsub : (⊤ : SimpleGraph (Fin 3 ⊕ Fin 1)).edgeFinset ⊆ addedEdges ∪ G.edgeFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset, heq] at he
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj, symmEdgesGraph_adj] at he
        rw [Finset.mem_union, SimpleGraph.mem_edgeFinset]
        rcases he with h | ⟨_, hy | hx⟩
        · exact Or.inr h
        · have hx_ne : x ≠ .inr 0 := fun hx0 ↦ by simp [hx0, hcard_3] at hy
          refine Or.inl (Finset.mem_biUnion.mpr ⟨x, ?_, ?_⟩)
          · rcases x with i | j <;> [fin_cases i; fin_cases j] <;> simp_all
          · exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
        · have hy_ne : y ≠ .inr 0 := fun hy0 ↦ by simp [hy0, hcard_3] at hx
          refine Or.inl (Finset.mem_biUnion.mpr ⟨y, ?_, ?_⟩)
          · rcases y with i | j <;> [fin_cases i; fin_cases j] <;> simp_all
          · exact Finset.mem_image.mpr
              ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Sym2.eq_swap⟩
    have hcard_tot : addedEdges.card ≤ 3 := by
      refine (Finset.card_biUnion_le).trans ?_
      have hfilt : ∀ v, ((Finset.univ.filter (fun w ↦ w ∈ f v)).image (s(v, ·))).card ≤
          (f v).ncard := fun v ↦ (Finset.card_image_le).trans (by
        have heq : (↑(Finset.univ.filter (fun w ↦ w ∈ f v)) : Set _) = f v := by ext; simp
        rw [← Set.ncard_coe_finset, heq])
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have := hfilt (.inl 0); have := hfilt (.inl 1); have := hfilt (.inl 2)
      omega
    have h6 : (⊤ : SimpleGraph (Fin 3 ⊕ Fin 1)).edgeFinset.card = 6 := by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
      decide
    have hc := Finset.card_le_card hsub
    have hu := Finset.card_union_le addedEdges G.edgeFinset
    omega
  refine ⟨hsum, hno1, le_antisymm ?_ ?_⟩
  · let G₁ := stepGraph (stepGraph (stepGraph G (.inl 0) {.inl 2})
      (.inl 1) {.inr 0}) (.inl 2) {.inr 0}
    have hs1 : MarcelloGlobalStep G G₁ := by
      have hX : activeVertices G =
          ↑({Sum.inl 0, Sum.inl 1, Sum.inl 2} : Finset (Fin 3 ⊕ Fin 1)) := by
        ext v; rw [Finset.mem_coe, mem_activeVertices_iff_degree, degree_eq_card_filter_adj]
        rcases v with i | j <;> [fin_cases i; fin_cases j] <;> decide
      rw [marcelloGlobalStep_def, hX]
      refine marcelloGlobalFrom_stepGraph (.inl 0) (by decide) (.inl 0) (.inr 0) (by decide)
        (by decide) (by decide) {.inl 2} (by decide)
        (by simp only [degree_eq_card_filter_adj]; decide) ?_
      refine marcelloGlobalFrom_stepGraph (.inl 1) (by decide) (.inl 1) (.inr 0) (by decide)
        (by decide) (by decide) {.inr 0} (by decide)
        (by simp only [degree_eq_card_filter_adj]; decide) ?_
      refine marcelloGlobalFrom_stepGraph (.inl 2) (by decide) (.inl 2) (.inr 0) (by decide)
        (by decide) (by decide) {.inr 0} (by decide)
        (by simp only [degree_eq_card_filter_adj]; decide) ?_
      exact MarcelloGlobalFrom.done (Or.inr (Or.inl (by ext x; simp)))
    have hs2 : MarcelloGlobalStep G₁ ⊤ := by
      refine marcelloGlobalStep_top_of_finsetMap
        (fun v ↦ match v with | .inl 0 => {.inr 0} | _ => ∅) ?_ ?_ ?_
      · rintro v ⟨w, hw⟩
        rcases v with i | j <;> [fin_cases i; fin_cases j] <;> simp at hw
        simp only [degree_eq_card_filter_adj]; decide
      · intro v
        simp only [degree_eq_card_filter_adj]
        rcases v with i | j <;> [fin_cases i; fin_cases j] <;> decide
      · intro x y hne
        (rcases x with i | j <;> [fin_cases i; fin_cases j]) <;>
          (rcases y with i' | j' <;> [fin_cases i'; fin_cases j']) <;>
          first | exact absurd rfl hne | decide
    exact marcelloNumber_le_natCast (MarcelloReachable.succ hs1
      (MarcelloReachable.succ hs2 MarcelloReachable.zero))
  · rw [← Nat.cast_two, natCast_le_marcelloNumber_iff]
    intro j hj hr
    have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl
    · rw [marcelloReachable_zero_iff] at hr
      have hadj : (⊤ : SimpleGraph (Fin 3 ⊕ Fin 1)).Adj (.inl 0) (.inr 0) := by decide
      rw [hr] at hadj
      exact SimpleGraph.not_adj_sum_inl_inr _ _ hadj
    · cases hr with
      | succ hstep hrest =>
        rw [marcelloReachable_zero_iff] at hrest
        exact hno1 _ hstep hrest.symm

end FiguresAndNote

end Papers.arxiv_2507_02015
