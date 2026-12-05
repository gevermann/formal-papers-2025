module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjie Shi and Chengjie Yu,
   "Extension and rigidity of Perrin's lower bound estimate for Steklov eigenvalues on graphs",
   arXiv:2504.07361 (v1), https://arxiv.org/abs/2504.07361v1.
   Original paper copyright (c) 2025 Yongjie Shi and Chengjie Yu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Comb Graphs over Connected Subgraphs and Spine Paths

This module formalizes comb graphs over connected subgraphs and simple spine paths, together with
their tooth-partition structure, spine projection map, separating-function criterion, and path
uniqueness and distance properties.

Given a connected simple graph $G$ and a connected subgraph $S$ of $G$, let $G_x$ denote the
connected component of $G - E(S)$ containing $x$. The graph $G$ is a *comb* over $S$ if
$G_x \cap G_y = \emptyset$ for every pair of distinct vertices $x, y$ of $S$. When $G$ is a comb
over $S$, the vertex sets of the teeth $G_x$ ($x \in V(S)$) partition $V(G)$, inducing a canonical
retraction (`IsComb.spineProjection`) from $V(G)$ onto $V(S)$ that is constant on every edge outside
$E(S)$. When the spine $S$ is the subgraph of a simple path $P$ from $u$ to $v$, $P$ is the unique
simple path in $G$ from $u$ to $v$, so the graph distance $d_G(u, v)$ equals the length of $P$.

## Main declarations

- `combTooth`: the connected component $G_x$ of `G.deleteEdges S.edgeSet` containing `x`.
- `IsComb`: predicate asserting that `G` is a comb over a subgraph `S`, together with
  `isComb_iff_not_reachable`.
- `IsComb.existsUnique_mem_combTooth`, `IsComb.spineProjection`: existence and uniqueness of the
  spine vertex whose tooth contains a given vertex, and the resulting retraction `V → V` onto
  `S.verts`.
- `IsComb.spineProjection_eq_of_adj_not_mem_edgeSet`,
  `IsComb.mem_edgeSet_of_adj_of_spineProjection_ne`,
  `IsComb.not_mem_edgeSet_and_spineProjection_eq_of_not_mem_verts`: behavior of `spineProjection`
  across edges of `G`.
- `isComb_of_injOn_of_adj_not_mem_edgeSet`: criterion showing `G` is a comb over `S` whenever a
  function on `V` is injective on `S.verts` and constant across all edges outside `S.edgeSet`.
- `IsComb.isComb_tail`, `IsComb.eq_of_isPath`, `IsComb.eq_toSubgraph_of_isPath`,
  `IsComb.length_eq_of_isPath`, `IsComb.dist_eq_length`: tail-heredity, uniqueness of the simple
  path between spine endpoints, uniqueness of the spine path subgraph, and equality between graph
  distance and spine path length.
- `isComb_of_isTree_of_connected`, `isComb_toSubgraph_of_isTree`: every tree is a comb over any
  connected subgraph, and in particular over any simple path.
- `isComb_pathGraph_of_isPath`, `isComb_pathGraph_four_midEdge`, `not_isComb_top_fin_three`:
  concrete positive and negative comb witnesses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.07361v1`):
- `\label{def-comb}`: `combTooth`, `combTooth_def`, `mem_combTooth_supp_iff`,
  `self_mem_combTooth_supp`, `combTooth_eq_iff`, `IsComb`, `isComb_def`, `isComb_iff`,
  `isComb_iff_not_reachable`, `IsComb.existsUnique_mem_combTooth`, `IsComb.spineProjection`
- `\label{thm-Pe-r}`: `eq_of_reachable_deleteEdges`, `isComb_of_injOn_of_adj_not_mem_edgeSet`,
  `IsComb.eq_of_mem_combTooth_start_of_adj`, `IsComb.isComb_tail`, `IsComb.eq_of_isPath`,
  `IsComb.eq_toSubgraph_of_isPath`, `IsComb.length_eq_of_isPath`, `IsComb.dist_eq_length`,
  `isComb_of_isTree_of_connected`, `isComb_toSubgraph_of_isTree`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_07361

open SimpleGraph

section General

variable {V : Type*}

/-! ### Comb teeth and comb predicate -/

/-- For a simple graph `G`, a subgraph `S`, and a vertex `x`, `combTooth G S x` is the connected
component of `G.deleteEdges S.edgeSet` containing `x`. -/
def combTooth (G : SimpleGraph V) (S : G.Subgraph) (x : V) :
    (G.deleteEdges S.edgeSet).ConnectedComponent :=
  (G.deleteEdges S.edgeSet).connectedComponentMk x

theorem combTooth_def (G : SimpleGraph V) (S : G.Subgraph) (x : V) :
    combTooth G S x = (G.deleteEdges S.edgeSet).connectedComponentMk x :=
  rfl

@[simp, grind =]
theorem connectedComponentMk_eq_combTooth_iff {G : SimpleGraph V} {S : G.Subgraph} {x z : V} :
    (G.deleteEdges S.edgeSet).connectedComponentMk z = combTooth G S x ↔
      (G.deleteEdges S.edgeSet).Reachable x z := by
  rw [combTooth_def, ConnectedComponent.eq, reachable_comm]

@[grind =]
theorem mem_combTooth_supp_iff {G : SimpleGraph V} {S : G.Subgraph} {x z : V} :
    z ∈ (combTooth G S x).supp ↔ (G.deleteEdges S.edgeSet).Reachable x z := by
  rw [ConnectedComponent.mem_supp_iff, connectedComponentMk_eq_combTooth_iff]

/-- Every vertex belongs to the support of its own comb tooth. -/
@[grind .]
theorem self_mem_combTooth_supp {G : SimpleGraph V} {S : G.Subgraph} {x : V} :
    x ∈ (combTooth G S x).supp :=
  mem_combTooth_supp_iff.mpr Reachable.rfl

/-- Two vertices determine the same comb tooth relative to `S` if and only if they are mutually
reachable in `G.deleteEdges S.edgeSet`. -/
theorem combTooth_eq_iff {G : SimpleGraph V} {S : G.Subgraph} {x y : V} :
    combTooth G S x = combTooth G S y ↔ (G.deleteEdges S.edgeSet).Reachable x y := by
  rw [combTooth_def, combTooth_def, ConnectedComponent.eq]

/-- A simple graph `G` is a *comb* over a subgraph `S` if `G` and `S` are connected and, for any
two distinct vertices `x` and `y` of `S`, their comb teeth in `G.deleteEdges S.edgeSet` have
disjoint vertex sets. -/
def IsComb (G : SimpleGraph V) (S : G.Subgraph) : Prop :=
  G.Connected ∧ S.Connected ∧
    ∀ ⦃x : V⦄, x ∈ S.verts → ∀ ⦃y : V⦄, y ∈ S.verts → x ≠ y →
      Disjoint (combTooth G S x).supp (combTooth G S y).supp

theorem isComb_def (G : SimpleGraph V) (S : G.Subgraph) :
    IsComb G S =
      (G.Connected ∧ S.Connected ∧
        ∀ ⦃x : V⦄, x ∈ S.verts → ∀ ⦃y : V⦄, y ∈ S.verts → x ≠ y →
          Disjoint (combTooth G S x).supp (combTooth G S y).supp) :=
  rfl

@[simp, grind =]
theorem isComb_iff {G : SimpleGraph V} {S : G.Subgraph} :
    IsComb G S ↔
      G.Connected ∧ S.Connected ∧
        ∀ ⦃x : V⦄, x ∈ S.verts → ∀ ⦃y : V⦄, y ∈ S.verts → x ≠ y →
          Disjoint (combTooth G S x).supp (combTooth G S y).supp :=
  Iff.rfl

/-- If `G` is a comb over `S`, then the ambient graph `G` is connected. -/
theorem IsComb.connected {G : SimpleGraph V} {S : G.Subgraph} (h : IsComb G S) : G.Connected :=
  h.1

/-- If `G` is a comb over `S`, then the spine subgraph `S` is connected. -/
theorem IsComb.subgraph_connected {G : SimpleGraph V} {S : G.Subgraph} (h : IsComb G S) :
    S.Connected :=
  h.2.1

/-- Distinct spine vertices of a comb have disjoint tooth supports. -/
theorem IsComb.disjoint_combTooth {G : SimpleGraph V} {S : G.Subgraph} (h : IsComb G S)
    {x y : V} (hx : x ∈ S.verts) (hy : y ∈ S.verts) (hne : x ≠ y) :
    Disjoint (combTooth G S x).supp (combTooth G S y).supp :=
  h.2.2 hx hy hne

/-- Distinct spine vertices of a comb are not reachable from one another after deleting the edges
of `S`. -/
theorem IsComb.not_reachable_deleteEdges {G : SimpleGraph V} {S : G.Subgraph} (h : IsComb G S)
    {x y : V} (hx : x ∈ S.verts) (hy : y ∈ S.verts) (hne : x ≠ y) :
    ¬ (G.deleteEdges S.edgeSet).Reachable x y := fun hr ↦
  Set.disjoint_left.mp (h.disjoint_combTooth hx hy hne)
    (mem_combTooth_supp_iff.mpr hr) self_mem_combTooth_supp

/-- Characterization of `IsComb G S` in terms of non-reachability between distinct vertices of `S`
in `G.deleteEdges S.edgeSet`. -/
theorem isComb_iff_not_reachable {G : SimpleGraph V} {S : G.Subgraph} :
    IsComb G S ↔
      G.Connected ∧ S.Connected ∧
        ∀ ⦃x : V⦄, x ∈ S.verts → ∀ ⦃y : V⦄, y ∈ S.verts → x ≠ y →
          ¬ (G.deleteEdges S.edgeSet).Reachable x y := by
  refine ⟨fun h ↦ ⟨h.connected, h.subgraph_connected, fun _ hx _ hy hne ↦
    h.not_reachable_deleteEdges hx hy hne⟩, fun ⟨hG, hS, hnr⟩ ↦ ⟨hG, hS, ?_⟩⟩
  intro x hx y hy hne
  refine Set.disjoint_left.mpr fun z hzx hzy ↦ hnr hx hy hne ?_
  exact (mem_combTooth_supp_iff.mp hzx).trans (mem_combTooth_supp_iff.mp hzy).symm

/-! ### Tooth partition and spine projection -/

private lemma exists_mem_combTooth_of_walk {G : SimpleGraph V} {S : G.Subgraph} {z x₀ : V}
    (p : G.Walk z x₀) (hx₀ : x₀ ∈ S.verts) :
    ∃ x ∈ S.verts, z ∈ (combTooth G S x).supp := by
  induction p with
  | nil => exact ⟨_, hx₀, self_mem_combTooth_supp⟩
  | @cons a b c hadj p' ih =>
    by_cases ha : a ∈ S.verts
    · exact ⟨a, ha, self_mem_combTooth_supp⟩
    · obtain ⟨x, hxS, hb⟩ := ih hx₀
      have hne : s(a, b) ∉ S.edgeSet := fun he ↦ ha (S.edge_vert (Subgraph.mem_edgeSet.mp he))
      have hadj_del : (G.deleteEdges S.edgeSet).Adj b a :=
        (deleteEdges_adj.mpr ⟨hadj, hne⟩).symm
      exact ⟨x, hxS, mem_combTooth_supp_iff.mpr
        ((mem_combTooth_supp_iff.mp hb).trans hadj_del.reachable)⟩

/-- In a comb `G` over `S`, every vertex `z` of `G` belongs to the comb tooth of a unique vertex of
`S`. -/
theorem IsComb.existsUnique_mem_combTooth {G : SimpleGraph V} {S : G.Subgraph} (h : IsComb G S)
    (z : V) : ∃! x : V, x ∈ S.verts ∧ z ∈ (combTooth G S x).supp := by
  obtain ⟨x₀, hx₀⟩ := h.subgraph_connected.nonempty
  obtain ⟨p⟩ := h.connected z x₀
  obtain ⟨x, hxS, hzx⟩ := exists_mem_combTooth_of_walk p hx₀
  refine ⟨x, ⟨hxS, hzx⟩, fun y ⟨hyS, hzy⟩ ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (h.disjoint_combTooth hyS hxS hne) hzy hzx

/-- For a comb `G` over `S`, `h.spineProjection z` is the unique vertex `x ∈ S.verts` whose comb
tooth contains `z`. -/
noncomputable def IsComb.spineProjection {G : SimpleGraph V} {S : G.Subgraph} (h : IsComb G S)
    (z : V) : V :=
  (h.existsUnique_mem_combTooth z).choose

theorem IsComb.spineProjection_def {G : SimpleGraph V} {S : G.Subgraph} (h : IsComb G S) (z : V) :
    h.spineProjection z = (h.existsUnique_mem_combTooth z).choose :=
  rfl

/-- The spine projection of any vertex lies in `S.verts`. -/
theorem IsComb.spineProjection_mem_verts {G : SimpleGraph V} {S : G.Subgraph} (h : IsComb G S)
    (z : V) : h.spineProjection z ∈ S.verts :=
  (h.existsUnique_mem_combTooth z).choose_spec.1.1

/-- Every vertex belongs to the comb tooth of its spine projection. -/
theorem IsComb.mem_combTooth_spineProjection {G : SimpleGraph V} {S : G.Subgraph} (h : IsComb G S)
    (z : V) : z ∈ (combTooth G S (h.spineProjection z)).supp :=
  (h.existsUnique_mem_combTooth z).choose_spec.1.2

/-- Every vertex is reachable from its spine projection in `G.deleteEdges S.edgeSet`. -/
theorem IsComb.reachable_spineProjection {G : SimpleGraph V} {S : G.Subgraph} (h : IsComb G S)
    (z : V) : (G.deleteEdges S.edgeSet).Reachable (h.spineProjection z) z :=
  mem_combTooth_supp_iff.mp (h.mem_combTooth_spineProjection z)

/-- The comb tooth of `h.spineProjection z` coincides with the comb tooth of `z`. -/
theorem IsComb.combTooth_spineProjection_eq {G : SimpleGraph V} {S : G.Subgraph} (h : IsComb G S)
    (z : V) : combTooth G S (h.spineProjection z) = combTooth G S z :=
  combTooth_eq_iff.mpr (h.reachable_spineProjection z)

/-- Characterization of `h.spineProjection z = x` by membership of `x` in `S.verts` and of `z` in
`(combTooth G S x).supp`. -/
theorem IsComb.spineProjection_eq_iff {G : SimpleGraph V} {S : G.Subgraph} (h : IsComb G S)
    {z x : V} :
    h.spineProjection z = x ↔ x ∈ S.verts ∧ z ∈ (combTooth G S x).supp := by
  refine ⟨?_, fun hx ↦ ((h.existsUnique_mem_combTooth z).choose_spec.2 x hx).symm⟩
  rintro rfl
  exact ⟨h.spineProjection_mem_verts z, h.mem_combTooth_spineProjection z⟩

@[simp, grind =]
theorem IsComb.spineProjection_of_mem_verts {G : SimpleGraph V} {S : G.Subgraph} (h : IsComb G S)
    {x : V} (hx : x ∈ S.verts) : h.spineProjection x = x :=
  h.spineProjection_eq_iff.mpr ⟨hx, self_mem_combTooth_supp⟩

@[simp, grind =]
theorem IsComb.spineProjection_idem {G : SimpleGraph V} {S : G.Subgraph} (h : IsComb G S)
    (z : V) : h.spineProjection (h.spineProjection z) = h.spineProjection z :=
  h.spineProjection_of_mem_verts (h.spineProjection_mem_verts z)

/-- Two vertices have the same spine projection if and only if they are reachable from one another
in `G.deleteEdges S.edgeSet`. -/
theorem IsComb.spineProjection_eq_spineProjection_iff {G : SimpleGraph V} {S : G.Subgraph}
    (h : IsComb G S) {a b : V} :
    h.spineProjection a = h.spineProjection b ↔
      (G.deleteEdges S.edgeSet).Reachable a b := by
  refine ⟨fun heq ↦ ?_, fun hr ↦ ?_⟩
  · have ha := h.reachable_spineProjection a
    have hb := heq ▸ h.reachable_spineProjection b
    exact ha.symm.trans hb
  · refine h.spineProjection_eq_iff.mpr ⟨h.spineProjection_mem_verts b, ?_⟩
    exact mem_combTooth_supp_iff.mpr ((h.reachable_spineProjection b).trans hr.symm)

/-- The spine projection is constant along walks in `G.deleteEdges S.edgeSet`. -/
theorem IsComb.spineProjection_eq_of_reachable_deleteEdges {G : SimpleGraph V} {S : G.Subgraph}
    (h : IsComb G S) {a b : V} (hr : (G.deleteEdges S.edgeSet).Reachable a b) :
    h.spineProjection a = h.spineProjection b :=
  h.spineProjection_eq_spineProjection_iff.mpr hr

/-- Any edge of `G` not belonging to `S.edgeSet` connects vertices with the same spine projection.
-/
theorem IsComb.spineProjection_eq_of_adj_not_mem_edgeSet {G : SimpleGraph V} {S : G.Subgraph}
    (h : IsComb G S) {a b : V} (hadj : G.Adj a b) (hne : s(a, b) ∉ S.edgeSet) :
    h.spineProjection a = h.spineProjection b :=
  h.spineProjection_eq_of_reachable_deleteEdges (deleteEdges_adj.mpr ⟨hadj, hne⟩).reachable

/-- Any edge of `G` whose endpoints have distinct spine projections must lie in `S.edgeSet`. -/
theorem IsComb.mem_edgeSet_of_adj_of_spineProjection_ne {G : SimpleGraph V} {S : G.Subgraph}
    (h : IsComb G S) {a b : V} (hadj : G.Adj a b)
    (hne : h.spineProjection a ≠ h.spineProjection b) :
    s(a, b) ∈ S.edgeSet := by
  by_contra hnot
  exact hne (h.spineProjection_eq_of_adj_not_mem_edgeSet hadj hnot)

/-- Any edge of `G` whose endpoints have distinct spine projections is an edge of `S` between two
vertices of `S`. -/
theorem IsComb.adj_subgraph_of_adj_of_spineProjection_ne {G : SimpleGraph V} {S : G.Subgraph}
    (h : IsComb G S) {a b : V} (hadj : G.Adj a b)
    (hne : h.spineProjection a ≠ h.spineProjection b) :
    a ∈ S.verts ∧ b ∈ S.verts ∧ S.Adj a b := by
  have hS : S.Adj a b := Subgraph.mem_edgeSet.mp
    (h.mem_edgeSet_of_adj_of_spineProjection_ne hadj hne)
  exact ⟨S.edge_vert hS, S.edge_vert hS.symm, hS⟩

/-- Every edge incident to a non-spine vertex `z ∉ S.verts` lies outside `S.edgeSet` and preserves
`spineProjection`. -/
theorem IsComb.not_mem_edgeSet_and_spineProjection_eq_of_not_mem_verts {G : SimpleGraph V}
    {S : G.Subgraph} (h : IsComb G S) {z y : V} (hz : z ∉ S.verts) (hadj : G.Adj z y) :
    s(z, y) ∉ S.edgeSet ∧ h.spineProjection y = h.spineProjection z := by
  have hne : s(z, y) ∉ S.edgeSet := fun he ↦ hz (S.edge_vert (Subgraph.mem_edgeSet.mp he))
  exact ⟨hne, (h.spineProjection_eq_of_adj_not_mem_edgeSet hadj hne).symm⟩

/-! ### Separating-function criterion for combs -/

/-- A function `u : V → α` that is constant across every edge outside `S.edgeSet` is constant on
each connected component of `G.deleteEdges S.edgeSet`. -/
theorem eq_of_reachable_deleteEdges {α : Type*} {G : SimpleGraph V} {S : G.Subgraph} (u : V → α)
    (hconst : ∀ ⦃x y : V⦄, G.Adj x y → s(x, y) ∉ S.edgeSet → u x = u y) {x y : V}
    (hr : (G.deleteEdges S.edgeSet).Reachable x y) :
    u x = u y := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih =>
    obtain ⟨hadjG, hnot⟩ := deleteEdges_adj.mp hadj
    exact (hconst hadjG hnot).trans ih

/-- If `G` and `S` are connected and `u : V → α` is injective on `S.verts` while constant across
every edge of `G` outside `S.edgeSet`, then `G` is a comb over `S`. -/
theorem isComb_of_injOn_of_adj_not_mem_edgeSet {α : Type*} {G : SimpleGraph V} {S : G.Subgraph}
    (hconn : G.Connected) (hS : S.Connected) (u : V → α) (hinj : Set.InjOn u S.verts)
    (hconst : ∀ ⦃x y : V⦄, G.Adj x y → s(x, y) ∉ S.edgeSet → u x = u y) :
    IsComb G S :=
  isComb_iff_not_reachable.mpr ⟨hconn, hS, fun _ hx _ hy hne hr ↦
    hne (hinj hx hy (eq_of_reachable_deleteEdges u hconst hr))⟩

/-! ### Combs over simple paths and trees -/

private lemma exists_mem_support_adj_notMem_of_walk {G : SimpleGraph V} {A : Set V} {a b : V}
    (r : G.Walk a b) (ha : a ∈ A) (hb : b ∉ A) :
    ∃ x ∈ r.support, ∃ y ∉ A, x ∈ A ∧ G.Adj x y := by
  induction r with
  | nil => exact (hb ha).elim
  | @cons x y _ hxy r' ih =>
    by_cases hy : y ∈ A
    · obtain ⟨x', hx', y', hy'not, hx'A, hadj⟩ := ih hy hb
      exact ⟨x', by simp [hx'], y', hy'not, hx'A, hadj⟩
    · exact ⟨x, Walk.start_mem_support _, y, hy, ha, hxy⟩

/-- When `G` is a comb over the subgraph of a simple path `Walk.cons hadj p'`, the only oriented
edge of `G` leaving the starting tooth `(combTooth G (Walk.cons hadj p').toSubgraph u).supp` goes
from `u` to `w`. -/
theorem IsComb.eq_of_mem_combTooth_start_of_adj {G : SimpleGraph V} {u w v a b : V}
    {hadj : G.Adj u w} {p' : G.Walk w v} (hp : (Walk.cons hadj p').IsPath)
    (hcomb : IsComb G (Walk.cons hadj p').toSubgraph)
    (ha : a ∈ (combTooth G (Walk.cons hadj p').toSubgraph u).supp)
    (hb : b ∉ (combTooth G (Walk.cons hadj p').toSubgraph u).supp)
    (hab : G.Adj a b) :
    a = u ∧ b = w := by
  let S := (Walk.cons hadj p').toSubgraph
  have huS : u ∈ S.verts := Walk.start_mem_verts_toSubgraph _
  have hpa : hcomb.spineProjection a = u := hcomb.spineProjection_eq_iff.mpr ⟨huS, ha⟩
  have hpb : hcomb.spineProjection b ≠ u := by
    intro heq
    have hbmem := hcomb.mem_combTooth_spineProjection b
    rw [heq] at hbmem
    exact hb hbmem
  have hne : hcomb.spineProjection a ≠ hcomb.spineProjection b := by
    rw [hpa]
    exact hpb.symm
  obtain ⟨haS, -, hSadj⟩ := hcomb.adj_subgraph_of_adj_of_spineProjection_ne hab hne
  have hau : a = u := by
    rw [← hcomb.spineProjection_of_mem_verts haS, hpa]
  subst hau
  exact ⟨rfl, by simpa using (hp.snd_of_toSubgraph_adj hSadj).symm⟩

/-- Unoriented form of `IsComb.eq_of_mem_combTooth_start_of_adj`: any edge of `G` with one endpoint
in the starting tooth of `Walk.cons hadj p'` and one endpoint outside it equals `s(u, w)`. -/
theorem IsComb.edge_eq_of_mem_combTooth_start {G : SimpleGraph V} {u w v a b : V}
    {hadj : G.Adj u w} {p' : G.Walk w v} (hp : (Walk.cons hadj p').IsPath)
    (hcomb : IsComb G (Walk.cons hadj p').toSubgraph)
    (ha : a ∈ (combTooth G (Walk.cons hadj p').toSubgraph u).supp)
    (hb : b ∉ (combTooth G (Walk.cons hadj p').toSubgraph u).supp)
    (hab : G.Adj a b) :
    s(a, b) = s(u, w) := by
  obtain ⟨rfl, rfl⟩ := hcomb.eq_of_mem_combTooth_start_of_adj hp ha hb hab
  rfl

/-- If `G` is a comb over the subgraph of a simple path `Walk.cons hadj p'`, then `G` is also a
comb over the tail path subgraph `p'.toSubgraph` (with the tooth of `u` absorbed into the tooth of
`w`). -/
theorem IsComb.isComb_tail {G : SimpleGraph V} {u w v : V} {hadj : G.Adj u w} {p' : G.Walk w v}
    (hp : (Walk.cons hadj p').IsPath) (hcomb : IsComb G (Walk.cons hadj p').toSubgraph) :
    IsComb G p'.toSubgraph := by
  classical
  obtain ⟨-, hu_not⟩ := (Walk.cons_isPath_iff hadj p').mp hp
  let S := (Walk.cons hadj p').toSubgraph
  let g : V → V := fun z ↦ if hcomb.spineProjection z = u then w else hcomb.spineProjection z
  have hg_verts : ∀ x ∈ p'.toSubgraph.verts, g x = x := by
    intro x hx
    have hx_supp : x ∈ p'.support := (Walk.mem_verts_toSubgraph p').mp hx
    have hxS : x ∈ S.verts := (Walk.mem_verts_toSubgraph _).mpr (by simp [hx_supp])
    have hxu : x ≠ u := fun h ↦ hu_not (h ▸ hx_supp)
    simp only [g, hcomb.spineProjection_of_mem_verts hxS, hxu, ↓reduceIte]
  refine isComb_of_injOn_of_adj_not_mem_edgeSet hcomb.connected p'.toSubgraph_connected g
    (fun x hx y hy hxy ↦ ?_) (fun a b hab hnot ↦ ?_)
  · rw [← hg_verts x hx, ← hg_verts y hy, hxy]
  · by_cases heS : s(a, b) ∈ S.edgeSet
    · rw [Walk.edgeSet_toSubgraph, Walk.edgeSet_cons, Set.mem_insert_iff,
        ← Walk.edgeSet_toSubgraph] at heS
      have heab : s(a, b) = s(u, w) := heS.resolve_right hnot
      have hwS' : w ∈ p'.toSubgraph.verts := Walk.start_mem_verts_toSubgraph p'
      have hgu : g u = w := by simp [g]
      have hgw : g w = w := hg_verts w hwS'
      rcases Sym2.eq_iff.mp heab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hgu, hgw]
    · have hsp := hcomb.spineProjection_eq_of_adj_not_mem_edgeSet hab heS
      simp only [g, hsp]

/-- If `G` is a comb over the subgraph of a simple path `p` from `u` to `v`, then `p` is the
unique simple path in `G` from `u` to `v`. -/
theorem IsComb.eq_of_isPath {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hcomb : IsComb G p.toSubgraph) {q : G.Walk u v} (hq : q.IsPath) :
    q = p := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons hadj q' =>
      obtain ⟨-, hu_not⟩ := (Walk.cons_isPath_iff hadj q').mp hq
      exact (hu_not q'.end_mem_support).elim
  | @cons u w v hadj p' ih =>
    obtain ⟨hp', hu_not_p'⟩ := (Walk.cons_isPath_iff hadj p').mp hp
    have huv : u ≠ v := fun h ↦ hu_not_p' (h ▸ p'.end_mem_support)
    let S := (Walk.cons hadj p').toSubgraph
    have hv_not_Tu : v ∉ (combTooth G S u).supp := fun hvTu ↦
      Set.disjoint_left.mp
        (hcomb.disjoint_combTooth (Walk.start_mem_verts_toSubgraph _)
          (Walk.end_mem_verts_toSubgraph _) huv)
        hvTu self_mem_combTooth_supp
    cases q with
    | nil => exact (huv rfl).elim
    | @cons _ x _ hadj_ux q' =>
      obtain ⟨hq', hu_not_q'⟩ := (Walk.cons_isPath_iff hadj_ux q').mp hq
      have hx_not_Tu : x ∉ (combTooth G S u).supp := by
        intro hxTu
        obtain ⟨a, ha_supp, b, hb_not, haTu, hab⟩ :=
          exists_mem_support_adj_notMem_of_walk q' hxTu hv_not_Tu
        obtain ⟨rfl, -⟩ := hcomb.eq_of_mem_combTooth_start_of_adj hp haTu hb_not hab
        exact hu_not_q' ha_supp
      obtain ⟨-, rfl⟩ :=
        hcomb.eq_of_mem_combTooth_start_of_adj hp self_mem_combTooth_supp hx_not_Tu hadj_ux
      congr 1
      exact ih hp' (hcomb.isComb_tail hp) hq'

/-- If `G` is a comb over the subgraph of a simple path `p` from `u` to `v`, then any simple path
`q` connecting `{u, v}` in either orientation has the same path subgraph as `p`. -/
theorem IsComb.eq_toSubgraph_of_isPath {G : SimpleGraph V} {u v a b : V} {p : G.Walk u v}
    (hp : p.IsPath) (hcomb : IsComb G p.toSubgraph) {q : G.Walk a b} (hq : q.IsPath)
    (hend : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    q.toSubgraph = p.toSubgraph := by
  rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hcomb.eq_of_isPath hp hq]
  · rw [← Walk.toSubgraph_reverse q, hcomb.eq_of_isPath hp hq.reverse]

/-- If `G` is a comb over the subgraph of a simple path `p` from `u` to `v`, then any simple path
`q` connecting `{u, v}` in either orientation has length equal to `p.length`. -/
theorem IsComb.length_eq_of_isPath {G : SimpleGraph V} {u v a b : V} {p : G.Walk u v}
    (hp : p.IsPath) (hcomb : IsComb G p.toSubgraph) {q : G.Walk a b} (hq : q.IsPath)
    (hend : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    q.length = p.length := by
  rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hcomb.eq_of_isPath hp hq]
  · rw [← Walk.length_reverse q, hcomb.eq_of_isPath hp hq.reverse]

/-- In a comb over the subgraph of a simple path `p` from `u` to `v`, the graph distance
`G.dist u v` equals `p.length`. -/
theorem IsComb.dist_eq_length {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hcomb : IsComb G p.toSubgraph) :
    G.dist u v = p.length := by
  obtain ⟨q, hq, hlen⟩ := hcomb.connected.exists_path_of_dist u v
  rw [← hlen, hcomb.eq_of_isPath hp hq]

/-- Every tree is a comb over any of its connected subgraphs. -/
theorem isComb_of_isTree_of_connected {G : SimpleGraph V} (htree : G.IsTree) {S : G.Subgraph}
    (hS : S.Connected) : IsComb G S := by
  refine isComb_iff_not_reachable.mpr ⟨htree.connected, hS, fun x hx y hy hne hr ↦ ?_⟩
  obtain ⟨p₀, hp₀⟩ := (hS ⟨x, hx⟩ ⟨y, hy⟩).exists_isPath
  obtain ⟨q₀, hq₀⟩ := hr.exists_isPath
  let p₁ : G.Walk x y := p₀.map S.hom
  let q₁ : G.Walk x y := q₀.mapLe (G.deleteEdges_le S.edgeSet)
  have hp₁ : p₁.IsPath := hp₀.map S.hom_injective
  have hq₁ : q₁.IsPath := hq₀.map Function.injective_id
  have hpq : p₁ = q₁ :=
    Subtype.mk.inj ((htree.isAcyclic.subsingleton_path x y).elim ⟨p₁, hp₁⟩ ⟨q₁, hq₁⟩)
  cases p₀ with
  | nil => exact hne rfl
  | @cons _ z _ hadj₀ p₀' =>
    have heS : s(x, z.val) ∈ S.edgeSet := Subgraph.mem_edgeSet.mpr hadj₀
    have h1 : s(x, z.val) ∈ p₁.edges := List.mem_cons_self
    rw [hpq] at h1
    have he_mem : s(x, z.val) ∈ q₀.edges := by simpa [q₁] using h1
    have hq_edge : s(x, z.val) ∈ (G.deleteEdges S.edgeSet).edgeSet :=
      q₀.edges_subset_edgeSet he_mem
    rw [edgeSet_deleteEdges] at hq_edge
    exact hq_edge.2 heS

/-- Every tree is a comb over the subgraph of any simple path in the tree. -/
theorem isComb_toSubgraph_of_isTree {G : SimpleGraph V} (htree : G.IsTree) {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : IsComb G p.toSubgraph := by
  induction p with
  | nil =>
    refine isComb_iff_not_reachable.mpr
      ⟨htree.connected, Subgraph.singletonSubgraph_connected, fun x hx y hy hne _ ↦ ?_⟩
    simp only [Walk.toSubgraph, singletonSubgraph_verts, Set.mem_singleton_iff] at hx hy
    exact hne (hx.trans hy.symm)
  | @cons u w v hadj p' ih =>
    obtain ⟨hp', hu_not⟩ := (Walk.cons_isPath_iff hadj p').mp hp
    have htail : IsComb G p'.toSubgraph := ih hp'
    have hbridge : G.IsBridge s(u, w) :=
      isAcyclic_iff_forall_adj_isBridge.mp htree.isAcyclic hadj
    let S := (Walk.cons hadj p').toSubgraph
    have hle_tail : G.deleteEdges S.edgeSet ≤ G.deleteEdges p'.toSubgraph.edgeSet :=
      deleteEdges_anti (Subgraph.edgeSet_mono le_sup_right)
    have hle_bridge : G.deleteEdges S.edgeSet ≤ G.deleteEdges {s(u, w)} := by
      refine deleteEdges_anti (Set.singleton_subset_iff.mpr ?_)
      rw [Walk.edgeSet_toSubgraph, Walk.edgeSet_cons]
      exact Set.mem_insert _ _
    have hreach_tail : ∀ {y : V}, y ∈ p'.toSubgraph.verts →
        (G.deleteEdges {s(u, w)}).Reachable y w := by
      intro y hy
      obtain ⟨r, hrle⟩ := (Subgraph.connected_iff_forall_exists_walk_subgraph _).mp
        p'.toSubgraph_connected |>.2 hy (Walk.start_mem_verts_toSubgraph p')
      refine (r.toDeleteEdge (s(u, w)) fun he ↦ ?_).reachable
      have heS' : s(u, w) ∈ p'.toSubgraph.edgeSet :=
        Subgraph.edgeSet_mono hrle (r.mem_edges_toSubgraph.mpr he)
      exact hu_not ((Walk.mem_verts_toSubgraph p').mp
        (p'.toSubgraph.edge_vert (Subgraph.mem_edgeSet.mp heS')))
    refine isComb_iff_not_reachable.mpr ⟨htree.connected, (Walk.cons hadj p').toSubgraph_connected,
      fun x hx y hy hne hr ↦ ?_⟩
    have hx' : x = u ∨ x ∈ p'.toSubgraph.verts := by
      rcases List.mem_cons.mp ((Walk.mem_verts_toSubgraph _).mp hx) with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr ((Walk.mem_verts_toSubgraph p').mpr hmem)
    have hy' : y = u ∨ y ∈ p'.toSubgraph.verts := by
      rcases List.mem_cons.mp ((Walk.mem_verts_toSubgraph _).mp hy) with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr ((Walk.mem_verts_toSubgraph p').mpr hmem)
    rcases hx' with rfl | hxS' <;> rcases hy' with rfl | hyS'
    · exact hne rfl
    · exact isBridge_iff.mp hbridge ((hr.mono hle_bridge).trans (hreach_tail hyS'))
    · exact isBridge_iff.mp hbridge ((hr.symm.mono hle_bridge).trans (hreach_tail hxS'))
    · exact htail.not_reachable_deleteEdges hxS' hyS' hne (hr.mono hle_tail)

end General

/-! ### Concrete benchmark witnesses -/

section Witnesses

/-- Every path graph `pathGraph (n + 1)` is a comb over the subgraph of any simple path in it. -/
theorem isComb_pathGraph_of_isPath (n : ℕ) {u v : Fin (n + 1)} {p : (pathGraph (n + 1)).Walk u v}
    (hp : p.IsPath) : IsComb (pathGraph (n + 1)) p.toSubgraph :=
  isComb_toSubgraph_of_isTree (isTree_pathGraph_add_one n) hp

/-- Concrete comb witness with non-singleton teeth: `pathGraph 4` is a comb over its middle edge
`(1 : Fin 4) ~ (2 : Fin 4)`, with vertex `0` projecting to `1` and vertex `3` projecting to `2`. -/
theorem isComb_pathGraph_four_midEdge :
    ∃ (hadj : (pathGraph 4).Adj 1 2) (hcomb : IsComb (pathGraph 4) hadj.toWalk.toSubgraph),
      hcomb.spineProjection 0 = 1 ∧ hcomb.spineProjection 3 = 2 := by
  have hadj : (pathGraph 4).Adj 1 2 := by decide
  have hcomb : IsComb (pathGraph 4) hadj.toWalk.toSubgraph :=
    isComb_pathGraph_of_isPath 3 hadj.isPath_toWalk
  refine ⟨hadj, hcomb, ?_, ?_⟩
  · have hadj01 : (pathGraph 4).Adj 0 1 := by decide
    have hnot01 : s((0 : Fin 4), 1) ∉ hadj.toWalk.toSubgraph.edgeSet := by simp
    rw [hcomb.spineProjection_eq_of_adj_not_mem_edgeSet hadj01 hnot01]
    exact hcomb.spineProjection_of_mem_verts (Walk.start_mem_verts_toSubgraph _)
  · have hadj32 : (pathGraph 4).Adj 3 2 := by decide
    have hnot32 : s((3 : Fin 4), 2) ∉ hadj.toWalk.toSubgraph.edgeSet := by simp
    rw [hcomb.spineProjection_eq_of_adj_not_mem_edgeSet hadj32 hnot32]
    exact hcomb.spineProjection_of_mem_verts (Walk.end_mem_verts_toSubgraph _)

/-- Negative witness: the complete graph `⊤ : SimpleGraph (Fin 3)` ($K_3$) is not a comb over its
single-edge path `(0 : Fin 3) ~ (1 : Fin 3)`, because vertex `2` connects `0` and `1` outside the
path edge. -/
theorem not_isComb_top_fin_three :
    ¬ IsComb (⊤ : SimpleGraph (Fin 3))
      (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide).toWalk.toSubgraph := by
  set hadj01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  intro hcomb
  have hadj02 :
      ((⊤ : SimpleGraph (Fin 3)).deleteEdges hadj01.toWalk.toSubgraph.edgeSet).Adj 0 2 := by
    simp
  have hadj21 :
      ((⊤ : SimpleGraph (Fin 3)).deleteEdges hadj01.toWalk.toSubgraph.edgeSet).Adj 2 1 := by
    simp
  exact hcomb.not_reachable_deleteEdges
    (Walk.start_mem_verts_toSubgraph _)
    (Walk.end_mem_verts_toSubgraph _)
    (by decide)
    (hadj02.reachable.trans hadj21.reachable)

end Witnesses

end Papers.arxiv_2504_07361
