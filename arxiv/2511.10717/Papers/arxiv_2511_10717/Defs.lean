module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Samuel Schneider, Torsten Ueckerdt,
"Number of Edges in 3-Connected Graphs with Cyclic Neighborhoods", arXiv:2511.10717 (v1),
https://arxiv.org/abs/2511.10717. Original paper copyright (c) 2025 Samuel Schneider,
Torsten Ueckerdt, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import PaperLib.Combinatorics.SimpleGraph.Fragment
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Cut Predicates, Triangle-Book Tightness, and Connectivity Preliminaries

This module establishes the foundational graph-theoretic definitions, tightness properties, and
neighborhood and vertex-connectivity lemmas for the formalization under standard Lean axioms of
*Number of Edges in 3-Connected Graphs with Cyclic Neighborhoods* by Samuel Schneider and Torsten
Ueckerdt (`arXiv:2511.10717v1`).

We work directly on `SimpleGraph V`, reusing `SimpleGraph.IsVertexConnected` and
`SimpleGraph.IsVertexReachable` for vertex connectivity, `SimpleGraph.IsAcyclic`,
`SimpleGraph.Walk.IsCycle`, and `SimpleGraph.not_isAcyclic_iff_exists_isCycle` for neighborhood
cycles and forests, `SimpleGraph.IsVertexSep` and `SimpleGraph.IsVertexCut` for vertex
separation and vertex cutsets, and `SimpleGraph.bookGraph` for the triangle-book graph of
$n - 2$ triangles sharing one spine edge.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2511_10717`:

- **Independent cuts and forest cuts**:
  - `IsIndependentCut`, `isIndependentCut_def`, `isIndependentCut_iff`,
    `isIndependentCut_iff_exists_isVertexSep`, `isIndependentCut_iff_isIndepSet_and_isVertexCut`,
    `isIndependentCut_image_iff`, `IsIndependentCut.ssubset_univ`,
    `IsIndependentCut.isVertexCut`
  - `IsForestCut`, `isForestCut_def`, `isForestCut_iff`, `isForestCut_iff_exists_isVertexSep`,
    `isForestCut_iff_isAcyclic_and_isVertexCut`, `isForestCut_image_iff`,
    `IsIndependentCut.isForestCut`, `IsForestCut.ssubset_univ`, `IsForestCut.isVertexCut`
  - `isIndependentCut_pathGraph_three`, `isForestCut_pathGraph_three`
- **Triangle-book tightness on `SimpleGraph.bookGraph` ($n - 2$ triangles sharing one edge)**:
  - `ncard_edgeSet_bookGraph`, `ncard_edgeSet_bookGraph_add_three`,
    `ncard_edgeSet_bookGraph_eq_two_mul_natCard_sub_three`,
    `not_isIndependentCut_bookGraph`
- **Neighborhood cycles, minimum degree, degree-`3` clique neighborhoods, and vertex deletion**:
  - `three_le_ncard_neighborSet_of_not_isAcyclic`
  - `le_encard_neighborSet_of_isVertexConnected`,
    `three_le_ncard_neighborSet_of_isVertexConnected_three`
  - `isClique_neighborSet_of_ncard_eq_three`,
    `isVertexConnected_induce_compl_singleton_of_isClique_neighborSet`

## Source correspondence

- Introductory definitions and tightness remarks (`main.tex`,
  lines 69–79): `IsIndependentCut`, `IsForestCut`,
  `IsIndependentCut.isForestCut`, `IsIndependentCut.ssubset_univ`,
  `IsForestCut.ssubset_univ`, `IsIndependentCut.isVertexCut`, `IsForestCut.isVertexCut`,
  `isIndependentCut_iff_isIndepSet_and_isVertexCut`,
  `isForestCut_iff_isAcyclic_and_isVertexCut`, `ncard_edgeSet_bookGraph`,
  `ncard_edgeSet_bookGraph_add_three`,
  `ncard_edgeSet_bookGraph_eq_two_mul_natCard_sub_three`,
  `not_isIndependentCut_bookGraph`.
- Structural preliminaries in the proof of `\label{thm:upper_bound}`
  (`main.tex`, lines 86, 91–93, 119):
  `three_le_ncard_neighborSet_of_not_isAcyclic`,
  `le_encard_neighborSet_of_isVertexConnected`,
  `three_le_ncard_neighborSet_of_isVertexConnected_three`,
  `isClique_neighborSet_of_ncard_eq_three`,
  `isVertexConnected_induce_compl_singleton_of_isClique_neighborSet`.
-/

public section

namespace Papers.arxiv_2511_10717

open SimpleGraph

/-! ### 1. Independent cuts, forest cuts, and triangle-book tightness -/

section Cuts

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma not_preconnected_induce_compl_iff_exists_isVertexSep {S : Set V} :
    ¬ (G.induce Sᶜ).Preconnected ↔ ∃ u v : V, G.IsVertexSep u v S := by
  simp only [Preconnected, not_forall, isVertexSep_iff_not_reachable_induce_compl]
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, hnreach⟩
    exact ⟨u, v, hu, hv, hnreach⟩
  · rintro ⟨u, v, hu, hv, hnreach⟩
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, hnreach⟩

private lemma iso_isVertexSep_iff (e : G ≃g H) {u v : V} {S : Set V} :
    H.IsVertexSep (e u) (e v) (e '' S) ↔ G.IsVertexSep u v S := by
  simp only [isVertexSep_iff, Set.mem_image, e.injective.eq_iff, exists_eq_right]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
  · obtain ⟨w, hw, x, hxS, hwx⟩ := h (p.map e.toHom)
    rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    exact ⟨y, hy, e.injective hwx ▸ hxS⟩
  · obtain ⟨w, hw, hwS⟩ := h ((p.map e.symm.toHom).copy (e.symm_apply_apply u)
      (e.symm_apply_apply v))
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    exact ⟨y, hy, e.symm y, hwS, e.apply_symm_apply y⟩

private lemma iso_exists_isVertexSep_iff (e : G ≃g H) {S : Set V} :
    (∃ u' v' : W, H.IsVertexSep u' v' (e '' S)) ↔ ∃ u v : V, G.IsVertexSep u v S := by
  refine ⟨fun ⟨u', v', h⟩ ↦ ⟨e.symm u', e.symm v', ?_⟩, fun ⟨u, v, h⟩ ↦ ⟨e u, e v, ?_⟩⟩
  · exact (iso_isVertexSep_iff e).mp (by simpa only [e.apply_symm_apply] using h)
  · exact (iso_isVertexSep_iff e).mpr h

private lemma preconnected_induce_of_universal {T : Set V} {c : V} (hc : c ∈ T)
    (hdom : ∀ x ∈ T, c ≠ x → G.Adj c x) : (G.induce T).Preconnected := by
  have hreach : ∀ x : T, (G.induce T).Reachable ⟨c, hc⟩ x := by
    intro x
    obtain rfl | hne := eq_or_ne (⟨c, hc⟩ : T) x
    · exact .rfl
    · exact Adj.reachable (hdom x.1 x.2 (Subtype.ext_iff.ne.mp hne))
  exact fun x y ↦ (hreach x).symm.trans (hreach y)

/-- An independent cut of a simple graph `G` is a vertex subset `S ⊆ V` that forms an independent
set in `G` and whose deletion leaves `G.induce Sᶜ` not preconnected. -/
def IsIndependentCut (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsIndepSet S ∧ ¬ (G.induce Sᶜ).Preconnected

/-- Definitional expansion of `IsIndependentCut`. -/
lemma isIndependentCut_def (G : SimpleGraph V) (S : Set V) :
    IsIndependentCut G S = (G.IsIndepSet S ∧ ¬ (G.induce Sᶜ).Preconnected) := by rfl

/-- Logical characterization of `IsIndependentCut`. -/
@[simp]
theorem isIndependentCut_iff {S : Set V} :
    IsIndependentCut G S ↔ G.IsIndepSet S ∧ ¬ (G.induce Sᶜ).Preconnected :=
  Iff.rfl

/-- Characterization of an independent cut in terms of `SimpleGraph.IsVertexSep`. -/
theorem isIndependentCut_iff_exists_isVertexSep {S : Set V} :
    IsIndependentCut G S ↔ G.IsIndepSet S ∧ ∃ u v : V, G.IsVertexSep u v S := by
  rw [isIndependentCut_iff, not_preconnected_induce_compl_iff_exists_isVertexSep]

/-- Independent cuts are preserved and reflected along graph isomorphisms. -/
theorem isIndependentCut_image_iff (e : G ≃g H) {S : Set V} :
    IsIndependentCut H (e '' S) ↔ IsIndependentCut G S := by
  rw [isIndependentCut_iff_exists_isVertexSep, isIndependentCut_iff_exists_isVertexSep,
    iso_exists_isVertexSep_iff e]
  refine and_congr_left fun _ ↦ ?_
  simp only [SimpleGraph.isIndepSet_iff, Set.Pairwise, Set.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, e.injective.ne_iff, e.map_adj_iff]

/-- A forest cut of a simple graph `G` is a vertex subset `S ⊆ V` whose induced subgraph
`G.induce S` is acyclic (a forest) and whose deletion leaves `G.induce Sᶜ` not preconnected. -/
def IsForestCut (G : SimpleGraph V) (S : Set V) : Prop :=
  (G.induce S).IsAcyclic ∧ ¬ (G.induce Sᶜ).Preconnected

/-- Definitional expansion of `IsForestCut`. -/
lemma isForestCut_def (G : SimpleGraph V) (S : Set V) :
    IsForestCut G S = ((G.induce S).IsAcyclic ∧ ¬ (G.induce Sᶜ).Preconnected) := by rfl

/-- Logical characterization of `IsForestCut`. -/
@[simp]
theorem isForestCut_iff {S : Set V} :
    IsForestCut G S ↔ (G.induce S).IsAcyclic ∧ ¬ (G.induce Sᶜ).Preconnected :=
  Iff.rfl

/-- Characterization of a forest cut in terms of `SimpleGraph.IsVertexSep`. -/
theorem isForestCut_iff_exists_isVertexSep {S : Set V} :
    IsForestCut G S ↔ (G.induce S).IsAcyclic ∧ ∃ u v : V, G.IsVertexSep u v S := by
  rw [isForestCut_iff, not_preconnected_induce_compl_iff_exists_isVertexSep]

/-- Forest cuts are preserved and reflected along graph isomorphisms. -/
theorem isForestCut_image_iff (e : G ≃g H) {S : Set V} :
    IsForestCut H (e '' S) ↔ IsForestCut G S := by
  rw [isForestCut_iff_exists_isVertexSep, isForestCut_iff_exists_isVertexSep,
    iso_exists_isVertexSep_iff e]
  refine and_congr_left fun _ ↦ ?_
  let isoInd : G.induce S ≃g H.induce (e '' S) :=
    { toEquiv := Equiv.Set.image e S e.injective
      map_rel_iff' := e.map_adj_iff }
  exact isoInd.isAcyclic_iff.symm

/-- Every independent cut induces an edgeless subgraph and is therefore a forest cut. -/
theorem IsIndependentCut.isForestCut {S : Set V} (h : IsIndependentCut G S) :
    IsForestCut G S := by
  rw [isIndependentCut_iff] at h
  rw [isForestCut_iff]
  refine ⟨?_, h.2⟩
  have hbot : G.induce S = ⊥ := by
    ext x y
    simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
    exact fun hadj ↦ h.1 x.2 y.2 hadj.ne hadj
  rw [hbot]
  exact isAcyclic_bot

end Cuts

private lemma ssubset_univ_of_not_preconnected_induce_compl {V : Type*} {G : SimpleGraph V}
    {S : Set V} (h : ¬ (G.induce Sᶜ).Preconnected) : S ⊂ Set.univ :=
  Set.ssubset_univ_iff.mpr fun hS ↦ h fun x _ ↦ (x.2 (hS ▸ Set.mem_univ x.1)).elim

private lemma not_preconnected_induce_compl_iff_isVertexCut_and_nontrivial {V : Type*}
    {G : SimpleGraph V} {S : Set V} :
    ¬ (G.induce Sᶜ).Preconnected ↔ G.IsVertexCut S ∧ Nontrivial ↑(Sᶜ : Set V) := by
  rw [isVertexCut_iff_not_preconnected_or_subsingleton, ← not_subsingleton_iff_nontrivial]
  refine ⟨fun h ↦ ⟨Or.inl h, fun hsub ↦ h fun x y ↦ hsub.elim x y ▸ .rfl⟩, ?_⟩
  rintro ⟨h | hsub, hn⟩
  · exact h
  · exact (hn hsub).elim

/-- Every independent cut of a simple graph is a proper subset of the vertex set. -/
theorem IsIndependentCut.ssubset_univ {V : Type*} {G : SimpleGraph V} {S : Set V}
    (h : IsIndependentCut G S) : S ⊂ Set.univ :=
  ssubset_univ_of_not_preconnected_induce_compl h.2

/-- Every forest cut of a simple graph is a proper subset of the vertex set. -/
theorem IsForestCut.ssubset_univ {V : Type*} {G : SimpleGraph V} {S : Set V}
    (h : IsForestCut G S) : S ⊂ Set.univ :=
  ssubset_univ_of_not_preconnected_induce_compl h.2

/-- Characterization of an independent cut in terms of `SimpleGraph.IsIndepSet`,
`SimpleGraph.IsVertexCut`, and nontriviality of the complement `Sᶜ`. -/
theorem isIndependentCut_iff_isIndepSet_and_isVertexCut {V : Type*} {G : SimpleGraph V}
    {S : Set V} :
    IsIndependentCut G S ↔ G.IsIndepSet S ∧ G.IsVertexCut S ∧ Nontrivial ↑(Sᶜ : Set V) := by
  rw [isIndependentCut_iff, not_preconnected_induce_compl_iff_isVertexCut_and_nontrivial]

/-- Characterization of a forest cut in terms of `SimpleGraph.IsAcyclic`,
`SimpleGraph.IsVertexCut`, and nontriviality of the complement `Sᶜ`. -/
theorem isForestCut_iff_isAcyclic_and_isVertexCut {V : Type*} {G : SimpleGraph V} {S : Set V} :
    IsForestCut G S ↔ (G.induce S).IsAcyclic ∧ G.IsVertexCut S ∧ Nontrivial ↑(Sᶜ : Set V) := by
  rw [isForestCut_iff, not_preconnected_induce_compl_iff_isVertexCut_and_nontrivial]

/-- Every independent cut of a simple graph is a vertex cutset (`SimpleGraph.IsVertexCut`). -/
theorem IsIndependentCut.isVertexCut {V : Type*} {G : SimpleGraph V} {S : Set V}
    (h : IsIndependentCut G S) : G.IsVertexCut S :=
  (isIndependentCut_iff_isIndepSet_and_isVertexCut.mp h).2.1

/-- Every forest cut of a simple graph is a vertex cutset (`SimpleGraph.IsVertexCut`). -/
theorem IsForestCut.isVertexCut {V : Type*} {G : SimpleGraph V} {S : Set V}
    (h : IsForestCut G S) : G.IsVertexCut S :=
  (isForestCut_iff_isAcyclic_and_isVertexCut.mp h).2.1

/-- In the `3`-vertex path graph `pathGraph 3`, the middle singleton `{1}` is an independent cut. -/
theorem isIndependentCut_pathGraph_three :
    IsIndependentCut (pathGraph 3) ({(1 : Fin 3)} : Set (Fin 3)) := by
  rw [isIndependentCut_iff_exists_isVertexSep]
  refine ⟨Set.subsingleton_singleton.pairwise _, 0, 2, by decide, by decide, fun p ↦ ?_⟩
  cases p with
  | @cons _ w _ hadj _ =>
    refine ⟨w, by simp, ?_⟩
    fin_cases w
    · exact ((pathGraph 3).loopless.irrefl 0 hadj).elim
    · exact Set.mem_singleton 1
    · exact ((by decide : ¬ (pathGraph 3).Adj 0 2) hadj).elim

/-- In the `3`-vertex path graph `pathGraph 3`, the middle singleton `{1}` is a forest cut. -/
theorem isForestCut_pathGraph_three :
    IsForestCut (pathGraph 3) ({(1 : Fin 3)} : Set (Fin 3)) :=
  isIndependentCut_pathGraph_three.isForestCut

private lemma natCard_fin_two_sum (m : ℕ) : Nat.card (Fin 2 ⊕ Fin m) = m + 2 := by
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin, add_comm]

/-- The book graph `SimpleGraph.bookGraph m` consisting of `m` triangles sharing a single spine
edge has `2 * m + 1` edges. -/
theorem ncard_edgeSet_bookGraph (m : ℕ) :
    (bookGraph m).edgeSet.ncard = 2 * m + 1 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_bookGraph]
  omega

/-- On `n = Nat.card (Fin 2 ⊕ Fin m) = m + 2` vertices, `SimpleGraph.bookGraph m` satisfies
`|E| + 3 = 2 * n`. -/
theorem ncard_edgeSet_bookGraph_add_three (m : ℕ) :
    (bookGraph m).edgeSet.ncard + 3 = 2 * Nat.card (Fin 2 ⊕ Fin m) := by
  rw [ncard_edgeSet_bookGraph, natCard_fin_two_sum]
  omega

/-- On `n = Nat.card (Fin 2 ⊕ Fin m) = m + 2 ≥ 2` vertices, `SimpleGraph.bookGraph m`
($n - 2$ triangles sharing one edge) has `2 * n - 3` edges (`3 ≤ 2 * n` unconditionally). -/
theorem ncard_edgeSet_bookGraph_eq_two_mul_natCard_sub_three (m : ℕ) :
    (bookGraph m).edgeSet.ncard = 2 * Nat.card (Fin 2 ⊕ Fin m) - 3 := by
  have h := ncard_edgeSet_bookGraph_add_three m
  omega

/-- The book graph `SimpleGraph.bookGraph m` ($n - 2$ triangles sharing one edge on $n = m + 2$
vertices) has no independent cut. -/
theorem not_isIndependentCut_bookGraph (m : ℕ) (S : Set (Fin 2 ⊕ Fin m)) :
    ¬ IsIndependentCut (bookGraph m) S := by
  rw [isIndependentCut_iff]
  rintro ⟨hindep, hnpre⟩
  have hnot_both : ¬ ((.inl 0 : Fin 2 ⊕ Fin m) ∈ S ∧ (.inl 1 : Fin 2 ⊕ Fin m) ∈ S) :=
    fun ⟨h0, h1⟩ ↦ hindep h0 h1 (by simp) (bookGraph_adj_inl.mpr (by decide))
  have hex : ∃ a : Fin 2, (.inl a : Fin 2 ⊕ Fin m) ∈ Sᶜ := by
    by_cases h0 : (.inl 0 : Fin 2 ⊕ Fin m) ∈ S
    · exact ⟨1, fun h1 ↦ hnot_both ⟨h0, h1⟩⟩
    · exact ⟨0, h0⟩
  obtain ⟨a, ha⟩ := hex
  refine hnpre (preconnected_induce_of_universal ha ?_)
  rintro (b | i) _ hne
  · exact bookGraph_adj_inl.mpr (fun hab ↦ hne (congrArg Sum.inl hab))
  · exact bookGraph_adj_inl_inr a i

/-! ### 2. Neighborhood cycles, minimum degree, degree-`3` cliques, and simplicial removal -/

/-- If the subgraph induced by the open neighborhood `G.neighborSet v` is not acyclic, then `v` has
at least `3` neighbors. -/
theorem three_le_ncard_neighborSet_of_not_isAcyclic {V : Type*} [Finite V] {G : SimpleGraph V}
    {v : V} (h : ¬ (G.induce (G.neighborSet v)).IsAcyclic) :
    3 ≤ (G.neighborSet v).ncard := by
  obtain ⟨u, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp h
  have h1 : 3 ≤ Nat.card c.toSubgraph.verts :=
    hc.isVertexConnected_two_toSubgraph.add_one_le_natCard
  have h2 : Nat.card c.toSubgraph.verts ≤ Nat.card (G.neighborSet v) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  simpa only [Nat.card_coe_set_eq] using h1.trans h2

/-- Every vertex of a `k`-vertex-connected simple graph (`1 ≤ k`) has extended neighborhood
cardinality at least `k`. -/
theorem le_encard_neighborSet_of_isVertexConnected {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (hG : G.IsVertexConnected k) (v : V) :
    (k : ℕ∞) ≤ (G.neighborSet v).encard := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  by_contra! hlt
  have hle : (G.neighborSet v).encard ≤ m := Order.le_of_lt_add_one (by simpa using hlt)
  have hlt_card : (insert v (G.neighborSet v)).encard < ENat.card V := by
    have h1 : (insert v (G.neighborSet v)).encard ≤ (m : ℕ∞) + 1 :=
      (Set.encard_insert_le _ _).trans (add_le_add hle le_rfl)
    have h2 : (m : ℕ∞) + 1 < ((m + 1 : ℕ) : ℕ∞) + 1 := by exact_mod_cast Nat.lt_succ_self (m + 1)
    exact (h1.trans_lt h2).trans_le hG.add_one_le_card
  have hne_univ : insert v (G.neighborSet v) ≠ Set.univ := fun heq ↦ by
    rw [heq, Set.encard_univ] at hlt_card
    exact lt_irrefl _ hlt_card
  obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne_univ
  simp only [Set.mem_insert_iff, not_or] at hw
  obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp (hG.isVertexReachable v w) hlt
    (by simp) hw.2
  cases p with
  | nil => exact hw.1 rfl
  | @cons _ y _ hadj _ => exact hp y (by simp) hadj

/-- Every vertex of a `3`-vertex-connected finite simple graph has at least `3` neighbors. -/
theorem three_le_ncard_neighborSet_of_isVertexConnected_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsVertexConnected 3) (v : V) :
    3 ≤ (G.neighborSet v).ncard := by
  have h := le_encard_neighborSet_of_isVertexConnected (by decide) hG v
  rw [(Set.toFinite _).encard_eq_coe] at h
  exact_mod_cast h

/-- If a vertex `v` in a finite simple graph `G` has exactly `3` neighbors and `G[N(v)]` is not
acyclic, then `G.neighborSet v` is a clique (induces a triangle). -/
theorem isClique_neighborSet_of_ncard_eq_three {V : Type*} [Finite V] {G : SimpleGraph V}
    {v : V} (hdeg : (G.neighborSet v).ncard = 3)
    (hcyc : ¬ (G.induce (G.neighborSet v)).IsAcyclic) :
    G.IsClique (G.neighborSet v) := by
  obtain ⟨u, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hcyc
  have hinj : Function.Injective (fun i : Fin c.length ↦ (c.getVert i.val).1) := by
    intro i j hij
    exact Fin.ext (hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) (Subtype.ext hij))
  have hsub : Set.range (fun i : Fin c.length ↦ (c.getVert i.val).1) ⊆ G.neighborSet v := by
    rintro _ ⟨i, rfl⟩
    exact (c.getVert i.val).2
  have hlen_le : c.length ≤ 3 := by
    have hcard := Set.ncard_le_ncard hsub
    rw [Set.ncard_range_of_injective hinj, Nat.card_fin, hdeg] at hcard
    exact hcard
  have hlen_eq : c.length = 3 := le_antisymm hlen_le hc.three_le_length
  cases c with
  | nil => simp at hlen_eq
  | @cons _ y _ huy rest1 =>
    cases rest1 with
    | nil => simp at hlen_eq
    | @cons _ z _ hyz rest2 =>
      cases rest2 with
      | nil => simp at hlen_eq
      | @cons _ w _ hzw rest3 =>
        cases rest3 with
        | cons _ _ => simp at hlen_eq
        | nil =>
          have huyG : G.Adj u.1 y.1 := huy
          have hyzG : G.Adj y.1 z.1 := hyz
          have hzuG : G.Adj z.1 u.1 := hzw
          have hpair : ({y.1, z.1} : Set V).ncard = 2 := Set.ncard_pair hyzG.ne
          have hu_notMem : u.1 ∉ ({y.1, z.1} : Set V) := by
            simp [huyG.ne, hzuG.ne.symm]
          have hncard3 : ({u.1, y.1, z.1} : Set V).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem hu_notMem, hpair]
          have hsub3 : ({u.1, y.1, z.1} : Set V) ⊆ G.neighborSet v := by
            rintro x (rfl | rfl | rfl)
            exacts [u.2, y.2, z.2]
          have heq : ({u.1, y.1, z.1} : Set V) = G.neighborSet v :=
            Set.eq_of_subset_of_ncard_le hsub3 (by omega)
          rw [← heq, isClique_iff]
          rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hne
          · exact (hne rfl).elim
          · exact huyG
          · exact hzuG.symm
          · exact huyG.symm
          · exact (hne rfl).elim
          · exact hyzG
          · exact hzuG
          · exact hyzG.symm
          · exact (hne rfl).elim

private lemma exists_walk_avoiding_simplicial {V : Type*} {G : SimpleGraph V} {u a b : V}
    {S : Set V} (hclq : G.IsClique (G.neighborSet u)) (hau : a ≠ u) (hbu : b ≠ u)
    {p : G.Walk a b} (hp : p.IsPath) (hpS : ∀ z ∈ p.support, z ∉ S) :
    ∃ w : G.Walk a b, (∀ z ∈ w.support, z ≠ u) ∧ (∀ z ∈ w.support, z ∉ S) := by
  by_cases hu : u ∈ p.support
  · obtain ⟨q, r, hq, hr, hqr⟩ := hp.mem_support_iff_exists_append.mp hu
    have hq_sub : ∀ z ∈ q.support, z ∈ p.support := fun z hz ↦ by
      rw [hqr]
      exact (q.mem_support_append_iff r).mpr (.inl hz)
    have hr_sub : ∀ z ∈ r.support, z ∈ p.support := fun z hz ↦ by
      rw [hqr]
      exact (q.mem_support_append_iff r).mpr (.inr hz)
    cases hqrev : q.reverse with
    | nil => exact (hau rfl).elim
    | @cons _ x _ hux q₁ =>
      have hq₁_path : (Walk.cons hux q₁).IsPath := hqrev ▸ hq.reverse
      have hu_not_q₁ : u ∉ q₁.support := ((Walk.cons_isPath_iff hux q₁).mp hq₁_path).2
      have hq₁_sub : ∀ z ∈ q₁.reverse.support, z ∈ p.support := by
        intro z hz
        apply hq_sub
        have hz' : z ∈ (Walk.cons hux q₁).support := by
          rw [Walk.support_cons, List.mem_cons]
          right
          rwa [Walk.support_reverse, List.mem_reverse] at hz
        rw [← hqrev, Walk.support_reverse, List.mem_reverse] at hz'
        exact hz'
      cases r with
      | nil => exact (hbu rfl).elim
      | @cons _ y _ huy r₁ =>
        have hu_not_r₁ : u ∉ r₁.support := ((Walk.cons_isPath_iff huy r₁).mp hr).2
        have hr₁_sub : ∀ z ∈ r₁.support, z ∈ p.support :=
          fun z hz ↦ hr_sub z (List.mem_cons_of_mem u hz)
        obtain rfl | hxy := eq_or_ne x y
        · refine ⟨q₁.reverse.append r₁, ?_, ?_⟩
          · intro z hz
            rcases (q₁.reverse.mem_support_append_iff r₁).mp hz with hzq | hzr
            · rw [Walk.support_reverse, List.mem_reverse] at hzq
              exact fun hzu ↦ hu_not_q₁ (hzu ▸ hzq)
            · exact fun hzu ↦ hu_not_r₁ (hzu ▸ hzr)
          · intro z hz
            rcases (q₁.reverse.mem_support_append_iff r₁).mp hz with hzq | hzr
            · exact hpS z (hq₁_sub z hzq)
            · exact hpS z (hr₁_sub z hzr)
        · have hadj_xy : G.Adj x y := hclq hux huy hxy
          refine ⟨q₁.reverse.append (Walk.cons hadj_xy r₁), ?_, ?_⟩
          · intro z hz
            rcases (q₁.reverse.mem_support_append_iff (Walk.cons hadj_xy r₁)).mp hz with hzq | hzr
            · rw [Walk.support_reverse, List.mem_reverse] at hzq
              exact fun hzu ↦ hu_not_q₁ (hzu ▸ hzq)
            · rw [Walk.support_cons, List.mem_cons] at hzr
              rcases hzr with rfl | hzr'
              · exact hux.ne.symm
              · exact fun hzu ↦ hu_not_r₁ (hzu ▸ hzr')
          · intro z hz
            rcases (q₁.reverse.mem_support_append_iff (Walk.cons hadj_xy r₁)).mp hz with hzq | hzr
            · exact hpS z (hq₁_sub z hzq)
            · rw [Walk.support_cons, List.mem_cons] at hzr
              rcases hzr with rfl | hzr'
              · exact hpS z (hq₁_sub z q₁.reverse.end_mem_support)
              · exact hpS z (hr₁_sub z hzr')
  · exact ⟨p, fun z hz hzu ↦ hu (hzu ▸ hz), hpS⟩

/-- Deleting a simplicial vertex `u` (`G.IsClique (G.neighborSet u)`) from a `k`-vertex-connected
simple graph with at least `k + 2` vertices preserves `k`-vertex-connectivity. -/
theorem isVertexConnected_induce_compl_singleton_of_isClique_neighborSet {V : Type*}
    {G : SimpleGraph V} {k : ℕ} {u : V} (hG : G.IsVertexConnected k)
    (hcard : (k : ℕ∞) + 2 ≤ ENat.card V) (hclq : G.IsClique (G.neighborSet u)) :
    (G.induce ({u}ᶜ : Set V)).IsVertexConnected k := by
  classical
  refine isVertexConnected_def.mpr ⟨?_, fun a b ↦ isVertexReachable_iff_exists_walk.mpr ?_⟩
  · rw [ENat.card_coe_set_eq]
    have huniv : insert u ({u}ᶜ : Set V) = Set.univ := by
      ext x
      by_cases hxu : x = u <;> simp [hxu]
    have hu_notMem : u ∉ ({u}ᶜ : Set V) := by simp
    have henc : ({u}ᶜ : Set V).encard + 1 = ENat.card V := by
      rw [← Set.encard_insert_of_notMem hu_notMem, huniv, Set.encard_univ]
    have hle : ((k : ℕ∞) + 1) + 1 ≤ ({u}ᶜ : Set V).encard + 1 := by
      rw [henc, add_assoc]
      exact hcard
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp hle
  · intro s hs ha hb
    let S : Set V := Subtype.val '' s
    have hS : S.encard < k := by
      rwa [Subtype.val_injective.encard_image s]
    have haS : a.1 ∉ S := by
      rintro ⟨x, hx, hxa⟩
      exact ha (Subtype.ext hxa ▸ hx)
    have hbS : b.1 ∉ S := by
      rintro ⟨x, hx, hxb⟩
      exact hb (Subtype.ext hxb ▸ hx)
    obtain ⟨p₀, hp₀⟩ := isVertexReachable_iff_exists_walk.mp (hG.isVertexReachable a.1 b.1)
      hS haS hbS
    have hp_avoids : ∀ z ∈ p₀.bypass.support, z ∉ S :=
      fun z hz ↦ hp₀ z (p₀.support_bypass_subset_support hz)
    obtain ⟨w, hwu, hwS⟩ := exists_walk_avoiding_simplicial hclq
      (Set.mem_compl_singleton_iff.mp a.2) (Set.mem_compl_singleton_iff.mp b.2)
      p₀.bypass_isPath hp_avoids
    refine ⟨w.induce ({u}ᶜ) (fun z hz ↦ Set.mem_compl_singleton_iff.mpr (hwu z hz)), ?_⟩
    intro x hx hxs
    rw [Walk.support_induce, List.mem_attachWith] at hx
    exact hwS x.1 hx ⟨x, hxs, rfl⟩

end Papers.arxiv_2511_10717
