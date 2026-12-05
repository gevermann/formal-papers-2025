module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans U. Simon, "RTD-Conjecture and Concept
   Classes Induced by Graphs", arXiv:2502.09453, https://arxiv.org/abs/2502.09453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09453.ConnectedComponents
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-!
# Trees, Spanning-Tree Extensions, and Open-Neighborhood Bounds

Formalizes Remark `rem:con`, Lemma `lem:tree2spanning-tree`, and Corollary `cor:tree2spanning-tree`
of Section 3.2 of `arXiv:2502.09453`:
- Remark `rem:con` (1, 2, 3): subgraph monotonicity of $\mathcal{C}_{\mathrm{con}}$,
  $\ell(T) = |\mathrm{leaves}(T)|$ on trees, connected subgraphs of trees are trees with at most
  as many leaves, and any connected subset of a tree containing the leaves of a subtree contains
  the entire subtree,
- Lemma `lem:tree2spanning-tree`:
  - (1) spanning tree of $\langle N_G(X) \rangle_G$ with $N_G^o(X)$ among its leaves,
  - (2) existence of $X \in \mathcal{C}_{\mathrm{con}}(G)$ with $|N_G^o(X)| = \ell(G)$ for
    connected graphs with $|V| \ge 3$, plus public counterexample at $K_2$,
  - (3) and (3)(a): extending any tree $T \le G$ to a spanning tree $T^*$ with at least as many
    leaves, preserving all incident edges of interior vertices when $T$ has $\ell(G)$ leaves,
  - (3)(b): public disproof on $K_{2,3}$,
- Corollary `cor:tree2spanning-tree`: $\ell(G)$ as maximum subtree leaf count and maximum open
  neighborhood size (upper bound for all connected $G$, equality for $|V| \ge 3$).
-/

public section

namespace Papers.arxiv_2502_09453

section SpanningTreeExtension

variable {V : Type*} [Fintype V]

/-- Remark `rem:con`(1) (`main.tex:822-823`): if $G' \le G$, then
$\mathcal{C}_{\mathrm{con}}(G') \subseteq \mathcal{C}_{\mathrm{con}}(G)$. -/
theorem conConcepts_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    conConcepts G₁ ⊆ conConcepts G₂ := by
  intro X hX
  rw [mem_conConcepts] at hX ⊢
  intro u w
  obtain ⟨p⟩ := hX u w
  let f : G₁.induce (X : Set V) →g G₂.induce (X : Set V) :=
    SimpleGraph.Hom.ofLE fun {a b} hab ↦ h hab
  exact ⟨p.map f⟩

/-- Remark `rem:con`(2) (`main.tex:824`): for any finite tree `T`, `maxLeafConnected T` equals
`numTreeLeaves T`. -/
theorem maxLeafConnected_of_isTree {T : SimpleGraph V} (hT : T.IsTree) :
    maxLeafConnected T = numTreeLeaves T := by
  apply le_antisymm
  · rw [maxLeafConnected_le_iff]
    intro T' hT'T hT'
    have hEq : T' = T := by
      have hmin := (SimpleGraph.isTree_iff_minimal_connected).1 hT
      exact le_antisymm hT'T (hmin.2 hT'.connected hT'T)
    rw [hEq]
  · exact numTreeLeaves_le_maxLeafConnected le_rfl hT

/-- Remark `rem:con`(2) via `maxLeafParam`: for any finite tree `T`, `maxLeafParam T =
numTreeLeaves T`. -/
theorem maxLeafParam_of_isTree {T : SimpleGraph V} (hT : T.IsTree) :
    maxLeafParam T = numTreeLeaves T := by
  rw [maxLeafParam_eq_maxLeafConnected_of_connected hT.connected, maxLeafConnected_of_isTree hT]

/-- First part of Remark `rem:con`(3) (`main.tex:825-826`): every connected subgraph of a tree `T`
is itself a tree. -/
theorem isTree_of_connected_subgraph_of_isTree {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (T' : T.Subgraph) (hconn : T'.coe.Connected) : T'.coe.IsTree := by
  refine ⟨hconn, ?_⟩
  intro u p hp
  have hp' : (p.map T'.hom).IsCycle := hp.map T'.hom_injective
  exact hT.isAcyclic (p.map T'.hom) hp'

/-- Helper: adding a single vertex `v' ∉ T.verts` attached to `v ∈ T.verts` along an edge
`G.Adj v v'` produces a tree subgraph `T' ≤ G`. -/
def addLeafSubgraph {W : Type*} {G : SimpleGraph W} (T : G.Subgraph) {v v' : W}
    (hv : v ∈ T.verts) (hadj : G.Adj v v') : G.Subgraph where
  verts := insert v' T.verts
  Adj x y := T.Adj x y ∨ (x = v ∧ y = v') ∨ (x = v' ∧ y = v)
  adj_sub h := by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact T.adj_sub h
    · exact hadj
    · exact hadj.symm
  edge_vert h := by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Set.mem_insert_of_mem _ (T.edge_vert h)
    · exact Set.mem_insert_of_mem _ hv
    · exact Set.mem_insert _ _
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (T.adj_symm h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

theorem addLeafSubgraph_verts {W : Type*} {G : SimpleGraph W} (T : G.Subgraph) {v v' : W}
    (hv : v ∈ T.verts) (hadj : G.Adj v v') :
    (addLeafSubgraph T hv hadj).verts = insert v' T.verts := by rfl

theorem addLeafSubgraph_adj {W : Type*} {G : SimpleGraph W} (T : G.Subgraph) {v v' : W}
    (hv : v ∈ T.verts) (hadj : G.Adj v v') {x y : W} :
    (addLeafSubgraph T hv hadj).Adj x y ↔
      T.Adj x y ∨ (x = v ∧ y = v') ∨ (x = v' ∧ y = v) := by exact Iff.rfl

theorem isTree_addLeafSubgraph {W : Type*} [Finite W] {G : SimpleGraph W}
    {T : G.Subgraph} (hT : T.coe.IsTree) {v v' : W} (hv : v ∈ T.verts) (hv' : v' ∉ T.verts)
    (hadj : G.Adj v v') : (addLeafSubgraph T hv hadj).coe.IsTree := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let T' := addLeafSubgraph T hv hadj
  let _ : Fintype T'.verts := Fintype.ofFinite _
  have hv_mem : v ∈ T'.verts := Set.mem_insert_of_mem _ hv
  have hv'_mem : v' ∈ T'.verts := Set.mem_insert _ _
  have hvv' : T'.coe.Adj ⟨v, hv_mem⟩ ⟨v', hv'_mem⟩ := Or.inr (Or.inl ⟨rfl, rfl⟩)
  let f : T.coe →g T'.coe :=
    { toFun := fun z ↦ ⟨z.1, Set.mem_insert_of_mem _ z.2⟩
      map_rel' := fun h ↦ Or.inl h }
  have hfinj : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hconn : T'.coe.Connected := by
    let _ : Nonempty T'.verts := ⟨⟨v, hv_mem⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    have hto_v : ∀ z : T'.verts, T'.coe.Reachable z ⟨v, hv_mem⟩ := by
      intro ⟨z, hz⟩
      rcases Set.mem_insert_iff.1 hz with rfl | hzT
      · exact SimpleGraph.Adj.reachable hvv'.symm
      · obtain ⟨p⟩ := hT.connected ⟨z, hzT⟩ ⟨v, hv⟩
        exact ⟨p.map f⟩
    exact (hto_v x).trans (hto_v y).symm
  have hNv' : openNeighborhood T'.coe ⟨v', hv'_mem⟩ = {⟨v, hv_mem⟩} := by
    ext w
    rcases w with ⟨w, hw⟩
    rw [mem_openNeighborhood, Finset.mem_singleton]
    constructor
    · intro h
      rcases h with hTadj | ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (hv' (T.edge_vert hTadj)).elim
      · change v' = v at h1
        exact (hv' (h1 ▸ hv)).elim
      · exact Subtype.ext h2
    · intro hEq
      cases hEq
      exact hvv'.symm
  have hcard_v' : (openNeighborhood T'.coe ⟨v', hv'_mem⟩).card ≤ 1 := by
    rw [hNv']; simp
  refine ⟨hconn, ?_⟩
  intro x p hp
  have hv'_not : (⟨v', hv'_mem⟩ : T'.verts) ∉ p.support :=
    notMem_support_cycle_of_card_openNeighborhood_le_one hp hcard_v'
  have hall_T : ∀ z ∈ p.support, z.1 ∈ T.verts := by
    intro z hz
    rcases Set.mem_insert_iff.1 z.2 with hz' | hzT
    · have hzEq : z = ⟨v', hv'_mem⟩ := Subtype.ext hz'
      exact (hv'_not (hzEq ▸ hz)).elim
    · exact hzT
  have hdown : ∀ {a b : T'.verts} (q : T'.coe.Walk a b),
      (∀ z ∈ q.support, z.1 ∈ T.verts) →
      ∃ (ha : a.1 ∈ T.verts) (hb : b.1 ∈ T.verts) (q₀ : T.coe.Walk ⟨a.1, ha⟩ ⟨b.1, hb⟩),
        q = q₀.map f := by
    intro a b q
    induction q with
    | @nil a =>
      intro hmem
      have ha : a.1 ∈ T.verts := hmem a (SimpleGraph.Walk.start_mem_support _)
      exact ⟨ha, ha, SimpleGraph.Walk.nil, rfl⟩
    | @cons a b c hab q' ih =>
      intro hmem
      have ha : a.1 ∈ T.verts := hmem a (SimpleGraph.Walk.start_mem_support _)
      have hb : b.1 ∈ T.verts :=
        hmem b (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
      have habT : T.Adj a.1 b.1 := by
        rcases hab with h | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h
        · exact (hv' (h2 ▸ hb)).elim
        · exact (hv' (h1 ▸ ha)).elim
      obtain ⟨hb', hc, q₀, hq'⟩ := ih fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz)
      refine ⟨ha, hc, SimpleGraph.Walk.cons (show T.coe.Adj ⟨a.1, ha⟩ ⟨b.1, hb'⟩ from habT) q₀, ?_⟩
      simp [hq']
  obtain ⟨hx, _, p₀, hp₀⟩ := hdown p hall_T
  rw [hp₀] at hp
  exact hT.isAcyclic p₀ ((SimpleGraph.Walk.isCycle_map_iff_of_injective hfinj).1 hp)

/-- Leaf-count comparison when attaching a new leaf `v'` to `v` in a tree `T`. -/
private theorem subgraphLeaves_addLeafSubgraph {G : SimpleGraph V} {T : G.Subgraph}
    {v v' : V} (hv : v ∈ T.verts) (hv' : v' ∉ T.verts) (hadj : G.Adj v v') :
    subgraphLeaves T ≤ subgraphLeaves (addLeafSubgraph T hv hadj) ∧
    (subgraphLeaves (addLeafSubgraph T hv hadj) = subgraphLeaves T →
      let _ : Fintype T.verts := Fintype.ofFinite _
      (openNeighborhood T.coe ⟨v, hv⟩).card = 1) := by
  classical
  let T' := addLeafSubgraph T hv hadj
  let _ : Fintype T.verts := Fintype.ofFinite _
  let _ : Fintype T'.verts := Fintype.ofFinite _
  have hv_mem : v ∈ T'.verts := Set.mem_insert_of_mem _ hv
  have hv'_mem : v' ∈ T'.verts := Set.mem_insert _ _
  have hvv' : T'.coe.Adj ⟨v, hv_mem⟩ ⟨v', hv'_mem⟩ := Or.inr (Or.inl ⟨rfl, rfl⟩)
  let emb : T.verts ↪ T'.verts :=
    ⟨fun z ↦ ⟨z.1, Set.mem_insert_of_mem _ z.2⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hN_other : ∀ z : T.verts, z.1 ≠ v →
      openNeighborhood T'.coe (emb z) = (openNeighborhood T.coe z).map emb := by
    intro z hzv
    ext w
    rcases w with ⟨w, hw⟩
    rw [mem_openNeighborhood, Finset.mem_map]
    constructor
    · intro h
      rcases h with hTadj | ⟨h1, _⟩ | ⟨h1, _⟩
      · have hwT : w ∈ T.verts := T.edge_vert (T.adj_symm hTadj)
        exact ⟨⟨w, hwT⟩, mem_openNeighborhood.2 hTadj, rfl⟩
      · exact (hzv h1).elim
      · exact (hv' (h1 ▸ z.2)).elim
    · rintro ⟨⟨w₀, hw₀⟩, hmem, hEq⟩
      cases hEq
      exact Or.inl (mem_openNeighborhood.1 hmem)
  have hN_v : openNeighborhood T'.coe ⟨v, hv_mem⟩ =
      insert ⟨v', hv'_mem⟩ ((openNeighborhood T.coe ⟨v, hv⟩).map emb) := by
    ext w
    rcases w with ⟨w, hw⟩
    rw [mem_openNeighborhood, Finset.mem_insert, Finset.mem_map]
    constructor
    · intro h
      rcases h with hTadj | ⟨_, h2⟩ | ⟨h1, _⟩
      · have hwT : w ∈ T.verts := T.edge_vert (T.adj_symm hTadj)
        exact Or.inr ⟨⟨w, hwT⟩, mem_openNeighborhood.2 hTadj, rfl⟩
      · exact Or.inl (Subtype.ext h2)
      · exact (hv' (h1 ▸ hv)).elim
    · rintro (hEq | ⟨⟨w₀, hw₀⟩, hmem, hEq⟩)
      · cases hEq; exact hvv'
      · cases hEq; exact Or.inl (mem_openNeighborhood.1 hmem)
  have hcard_v : (openNeighborhood T'.coe ⟨v, hv_mem⟩).card =
      (openNeighborhood T.coe ⟨v, hv⟩).card + 1 := by
    rw [hN_v, Finset.card_insert_of_notMem, Finset.card_map]
    intro hmem
    rcases Finset.mem_map.1 hmem with ⟨z, _, hEq⟩
    have hzEq : z.1 = v' := Subtype.mk.inj hEq
    exact hv' (hzEq ▸ z.2)
  have hNv' : openNeighborhood T'.coe ⟨v', hv'_mem⟩ = {⟨v, hv_mem⟩} := by
    ext w
    rcases w with ⟨w, hw⟩
    rw [mem_openNeighborhood, Finset.mem_singleton]
    constructor
    · intro h
      rcases h with hTadj | ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (hv' (T.edge_vert hTadj)).elim
      · change v' = v at h1
        exact (hv' (h1 ▸ hv)).elim
      · exact Subtype.ext h2
    · intro hEq
      cases hEq
      exact hvv'.symm
  have hv'_leaf : (⟨v', hv'_mem⟩ : T'.verts) ∈ treeLeaves T'.coe := by
    rw [mem_treeLeaves_iff_card, hNv']; simp
  have hv'_not_emb : ∀ z : T.verts, emb z ≠ ⟨v', hv'_mem⟩ := fun z h ↦ by
    have hzEq : z.1 = v' := Subtype.mk.inj h
    exact hv' (hzEq ▸ z.2)
  have hrest_sub : ((treeLeaves T.coe).erase ⟨v, hv⟩).map emb ⊆
      (treeLeaves T'.coe).erase ⟨v', hv'_mem⟩ := by
    intro y hy
    rcases Finset.mem_map.1 hy with ⟨z, hz, rfl⟩
    rcases Finset.mem_erase.1 hz with ⟨hzv, hzleaf⟩
    refine Finset.mem_erase.2 ⟨hv'_not_emb z, mem_treeLeaves_iff_card.2 ?_⟩
    rw [hN_other z (fun h ↦ hzv (Subtype.ext h)), Finset.card_map]
    exact mem_treeLeaves_iff_card.1 hzleaf
  rw [subgraphLeaves_eq T, subgraphLeaves_eq T', numTreeLeaves_eq_card, numTreeLeaves_eq_card]
  have hcard_rest : ((treeLeaves T.coe).erase ⟨v, hv⟩).card ≤
      ((treeLeaves T'.coe).erase ⟨v', hv'_mem⟩).card := by
    rw [← Finset.card_map emb]
    exact Finset.card_le_card hrest_sub
  have hv'_card :
      ((treeLeaves T'.coe).erase ⟨v', hv'_mem⟩).card + 1 = (treeLeaves T'.coe).card := by
    rw [Finset.card_erase_of_mem hv'_leaf]
    have := Finset.card_pos.2 ⟨_, hv'_leaf⟩
    omega
  by_cases hv_deg1 : (openNeighborhood T.coe ⟨v, hv⟩).card = 1
  · have hv_leaf : (⟨v, hv⟩ : T.verts) ∈ treeLeaves T.coe := by
      rw [mem_treeLeaves_iff_card]; omega
    have hv_card : ((treeLeaves T.coe).erase ⟨v, hv⟩).card + 1 = (treeLeaves T.coe).card := by
      rw [Finset.card_erase_of_mem hv_leaf]
      have := Finset.card_pos.2 ⟨_, hv_leaf⟩
      omega
    exact ⟨by omega, fun _ ↦ hv_deg1⟩
  · have hstrict : (treeLeaves T.coe).card < (treeLeaves T'.coe).card := by
      by_cases hv_deg0 : (openNeighborhood T.coe ⟨v, hv⟩).card = 0
      · have hsub_all : (treeLeaves T.coe).map emb ⊆ (treeLeaves T'.coe).erase ⟨v', hv'_mem⟩ := by
          intro y hy
          rcases Finset.mem_map.1 hy with ⟨z, hz, rfl⟩
          refine Finset.mem_erase.2 ⟨hv'_not_emb z, mem_treeLeaves_iff_card.2 ?_⟩
          by_cases hzv : z.1 = v
          · have hzeq : z = ⟨v, hv⟩ := Subtype.ext hzv
            subst hzeq
            change (openNeighborhood T'.coe ⟨v, hv_mem⟩).card ≤ 1
            omega
          · rw [hN_other z hzv, Finset.card_map]
            exact mem_treeLeaves_iff_card.1 hz
        have hle := Finset.card_le_card hsub_all
        rw [Finset.card_map] at hle
        omega
      · have hv_not_leaf : (⟨v, hv⟩ : T.verts) ∉ treeLeaves T.coe := by
          rw [mem_treeLeaves_iff_card]; omega
        rw [Finset.erase_eq_of_notMem hv_not_leaf] at hcard_rest
        omega
    exact ⟨hstrict.le, fun heq ↦ (hstrict.ne heq.symm).elim⟩

/-- Lemma `lem:tree2spanning-tree`(1) (`main.tex:836-838`): for any nonempty connected set `X`
in `G`, there exists a spanning tree `T` of $\langle N_G(X) \rangle_G$ having every vertex of
$N_G^o(X)$ among its leaves. -/
theorem exists_spanningTree_induce_closedNeighborhood {G : SimpleGraph V} {X : Finset V}
    (hX : X ∈ conConcepts G) (hne : X.Nonempty) :
    let _ : Fintype (setClosedNeighborhood G X : Set V) := Fintype.ofFinite _
    ∃ T : SimpleGraph (setClosedNeighborhood G X : Set V),
      T ≤ G.induce (setClosedNeighborhood G X : Set V) ∧
      T.IsTree ∧
      ∀ y : (setClosedNeighborhood G X : Set V),
        y.1 ∈ setOpenNeighborhood G X → y ∈ treeLeaves T := by
  classical
  let _ : Fintype (setClosedNeighborhood G X : Set V) := Fintype.ofFinite _
  let _ : Fintype (X : Set V) := Fintype.ofFinite _
  let _ : Nonempty (X : Set V) := let ⟨x, hx⟩ := hne; ⟨⟨x, hx⟩⟩
  have hXconn : (G.induce (X : Set V)).Connected := ⟨mem_conConcepts.1 hX⟩
  obtain ⟨TX, hTXle, hTXtree⟩ := hXconn.exists_isTree_le
  have hparent_ex : ∀ y : (setClosedNeighborhood G X : Set V), y.1 ∉ X →
      ∃ x ∈ X, G.Adj x y.1 := fun y hy ↦ by
    rcases mem_setClosedNeighborhood.1 (Finset.mem_coe.1 y.2) with hyX | ⟨x, hxX, hxy⟩
    · exact (hy hyX).elim
    · exact ⟨x, hxX, hxy⟩
  choose parent hparentX hparentAdj using hparent_ex
  let T : SimpleGraph (setClosedNeighborhood G X : Set V) :=
    { Adj := fun u v ↦
        (∃ (hu : u.1 ∈ X) (hv : v.1 ∈ X), TX.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
        (∃ hv : v.1 ∉ X, parent v hv = u.1) ∨
        (∃ hu : u.1 ∉ X, parent u hu = v.1)
      symm := ⟨fun u v h ↦ by
        rcases h with ⟨hu, hv, hadj⟩ | ⟨hv, hEq⟩ | ⟨hu, hEq⟩
        · exact Or.inl ⟨hv, hu, hadj.symm⟩
        · exact Or.inr (Or.inr ⟨hv, hEq⟩)
        · exact Or.inr (Or.inl ⟨hu, hEq⟩)⟩
      loopless := ⟨fun u h ↦ by
        rcases h with ⟨hu, _, hadj⟩ | ⟨hu, hEq⟩ | ⟨hu, hEq⟩
        · exact TX.loopless.irrefl ⟨u.1, hu⟩ hadj
        · exact hu (hEq ▸ hparentX u hu)
        · exact hu (hEq ▸ hparentX u hu)⟩ }
  have hTle : T ≤ G.induce (setClosedNeighborhood G X : Set V) := by
    intro u v h
    rcases h with ⟨hu, hv, hadj⟩ | ⟨hv, hEq⟩ | ⟨hu, hEq⟩
    · exact hTXle hadj
    · change G.Adj u.1 v.1
      rw [← hEq]
      exact hparentAdj v hv
    · change G.Adj u.1 v.1
      rw [← hEq]
      exact (hparentAdj u hu).symm
  have hsubX : ∀ x ∈ X, x ∈ (setClosedNeighborhood G X : Set V) := fun x hx ↦
    Finset.mem_coe.2 (subset_setClosedNeighborhood G X hx)
  let f : TX →g T :=
    { toFun := fun z ↦ ⟨z.1, hsubX z.1 z.2⟩
      map_rel' := fun {a b} h ↦ Or.inl ⟨a.2, b.2, h⟩ }
  have hfinj : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hconn : T.Connected := by
    obtain ⟨x₀, hx₀⟩ := hne
    let root : (setClosedNeighborhood G X : Set V) := ⟨x₀, hsubX x₀ hx₀⟩
    let _ : Nonempty (setClosedNeighborhood G X : Set V) := ⟨root⟩
    refine ⟨fun u v ↦ ?_⟩
    have hto : ∀ z : (setClosedNeighborhood G X : Set V), T.Reachable z root := by
      intro z
      by_cases hz : z.1 ∈ X
      · obtain ⟨p⟩ := hTXtree.connected ⟨z.1, hz⟩ ⟨x₀, hx₀⟩
        exact ⟨p.map f⟩
      · have hpx : parent z hz ∈ X := hparentX z hz
        have hadj : T.Adj z ⟨parent z hz, hsubX _ hpx⟩ := Or.inr (Or.inr ⟨hz, rfl⟩)
        obtain ⟨p⟩ := hTXtree.connected ⟨parent z hz, hpx⟩ ⟨x₀, hx₀⟩
        exact (SimpleGraph.Adj.reachable hadj).trans ⟨p.map f⟩
    exact (hto u).trans (hto v).symm
  have hleaf_open : ∀ y : (setClosedNeighborhood G X : Set V),
      y.1 ∉ X → (openNeighborhood T y).card ≤ 1 := by
    intro y hy
    have hEq : openNeighborhood T y = {⟨parent y hy, hsubX _ (hparentX y hy)⟩} := by
      ext z
      rw [mem_openNeighborhood, Finset.mem_singleton]
      constructor
      · intro h
        rcases h with ⟨hyX, _, _⟩ | ⟨hzX, hEq⟩ | ⟨_, hEq⟩
        · exact (hy hyX).elim
        · exact (hy (hEq ▸ hparentX z hzX)).elim
        · exact Subtype.ext hEq.symm
      · rintro rfl
        exact Or.inr (Or.inr ⟨hy, rfl⟩)
    rw [hEq]; simp
  have hacyc : T.IsAcyclic := by
    intro u p hp
    have hallX : ∀ z ∈ p.support, z.1 ∈ X := by
      intro z hz
      by_contra hzX
      exact notMem_support_cycle_of_card_openNeighborhood_le_one hp (hleaf_open z hzX) hz
    have hdown : ∀ {a b : (setClosedNeighborhood G X : Set V)} (q : T.Walk a b),
        (∀ z ∈ q.support, z.1 ∈ X) →
        ∃ (ha : a.1 ∈ X) (hb : b.1 ∈ X) (q₀ : TX.Walk ⟨a.1, ha⟩ ⟨b.1, hb⟩),
          q = q₀.map f := by
      intro a b q
      induction q with
      | @nil a =>
        intro hmem
        have ha : a.1 ∈ X := hmem a (SimpleGraph.Walk.start_mem_support _)
        exact ⟨ha, ha, SimpleGraph.Walk.nil, rfl⟩
      | @cons a b c hab q' ih =>
        intro hmem
        have ha : a.1 ∈ X := hmem a (SimpleGraph.Walk.start_mem_support _)
        have hb : b.1 ∈ X :=
          hmem b (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
        have habX : TX.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
          rcases hab with ⟨_, _, h⟩ | ⟨hb', _⟩ | ⟨ha', _⟩
          · exact h
          · exact (hb' hb).elim
          · exact (ha' ha).elim
        obtain ⟨_, hc, q₀, hq'⟩ := ih fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz)
        refine ⟨ha, hc, SimpleGraph.Walk.cons habX q₀, ?_⟩
        simp [hq']
    obtain ⟨hu, _, p₀, hp₀⟩ := hdown p hallX
    rw [hp₀] at hp
    exact hTXtree.isAcyclic p₀ ((SimpleGraph.Walk.isCycle_map_iff_of_injective hfinj).1 hp)
  refine ⟨T, hTle, ⟨hconn, hacyc⟩, fun y hyopen ↦ ?_⟩
  exact mem_treeLeaves_iff_card.2 (hleaf_open y (mem_setOpenNeighborhood.1 hyopen).1)

/-- Lemma `lem:tree2spanning-tree`(2) (`main.tex:840`, sharp repaired scope `3 ≤ Fintype.card V`):
for any connected graph `G` on at least `3` vertices, there exists `X ∈ conConcepts G` with
$|N_G^o(X)| = \ell(G)$. -/
theorem exists_conConcept_card_setOpenNeighborhood_eq_maxLeafConnected {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    ∃ X ∈ conConcepts G, (setOpenNeighborhood G X).card = maxLeafConnected G := by
  classical
  obtain ⟨T, hTG, hT, hTleaves⟩ := exists_spanningTree_numTreeLeaves_eq hG
  let X : Finset V := Finset.univ \ treeLeaves T
  have hXT_conn : IsConnectedSet T X := by
    intro u w
    obtain ⟨p, hp⟩ := (SimpleGraph.isTree_iff_existsUnique_path.1 hT).2 u.1 w.1
    have hsupp : ∀ z ∈ p.support, z ∈ X := by
      intro z hz
      by_cases hzu : z = u.1
      · exact hzu ▸ Finset.mem_coe.1 u.2
      · by_cases hzw : z = w.1
        · exact hzw ▸ Finset.mem_coe.1 w.2
        · refine Finset.mem_sdiff.2 ⟨Finset.mem_univ z, ?_⟩
          rw [mem_treeLeaves_iff_card]
          let p₁ := p.takeUntil z hz
          let p₂ := p.dropUntil z hz
          have hp₁_ne : ¬ p₁.Nil := fun hnil ↦ hzu (SimpleGraph.Walk.Nil.eq hnil).symm
          have hp₂_ne : ¬ p₂.Nil := fun hnil ↦ hzw (SimpleGraph.Walk.Nil.eq hnil)
          cases hr1 : p₁.reverse with
          | nil =>
            exfalso
            have : p₁.length = 0 := by
              have := SimpleGraph.Walk.length_reverse p₁; rw [hr1] at this; simpa using this.symm
            exact hp₁_ne (SimpleGraph.Walk.length_eq_zero_iff.1 this)
          | @cons _ a _ hza r₁ =>
            cases hp2 : p₂ with
            | nil => exact (hp₂_ne (hp2 ▸ SimpleGraph.Walk.Nil.nil)).elim
            | @cons _ b _ hzb r₂ =>
              have hab : a ≠ b := by
                intro hEq
                subst hEq
                have ha_in_p1 : a ∈ p₁.support := by
                  have hmem : a ∈ p₁.reverse.support := by
                    rw [hr1]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
                  simpa [SimpleGraph.Walk.support_reverse] using hmem
                have ha_in_p2 : a ∈ p₂.support.tail := by
                  rw [hp2]; exact SimpleGraph.Walk.start_mem_support _
                have hcat : p₁.append p₂ = p := SimpleGraph.Walk.take_spec p hz
                have hnodup : p.support.Nodup := hp.1.support_nodup
                rw [← hcat, SimpleGraph.Walk.support_append, List.nodup_append] at hnodup
                exact hnodup.2.2 a ha_in_p1 a ha_in_p2 rfl
              have hpair : ({a, b} : Finset V) ⊆ openNeighborhood T z := by
                intro x hx
                rw [mem_openNeighborhood]
                rcases Finset.mem_insert.1 hx with rfl | hx'
                · exact hza
                · rw [Finset.mem_singleton.1 hx']; exact hzb
              have hge2 : 2 ≤ (openNeighborhood T z).card := by
                simpa [Finset.card_pair hab] using Finset.card_le_card hpair
              omega
    have hlift : ∀ {a b : V} (q : T.Walk a b), (∀ z ∈ q.support, z ∈ X) →
        ∃ (ha : a ∈ (X : Set V)) (hb : b ∈ (X : Set V)),
          (T.induce (X : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q
      induction q with
      | @nil a =>
        intro hmem
        have ha : a ∈ X := hmem a (SimpleGraph.Walk.start_mem_support _)
        exact ⟨ha, ha, SimpleGraph.Reachable.refl _⟩
      | @cons a b c hab q' ih =>
        intro hmem
        have ha : a ∈ X := hmem a (SimpleGraph.Walk.start_mem_support _)
        obtain ⟨hb, hc, hreach⟩ := ih fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz)
        exact ⟨ha, hc, (SimpleGraph.Adj.reachable (show (T.induce (X : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩
          from hab)).trans hreach⟩
    obtain ⟨_, _, hreach⟩ := hlift p hsupp
    exact hreach
  have hXG : X ∈ conConcepts G := conConcepts_mono hTG (mem_conConcepts.2 hXT_conn)
  have hopen_eq : setOpenNeighborhood G X = treeLeaves T := by
    ext y
    rw [mem_setOpenNeighborhood]
    constructor
    · rintro ⟨hyX, _, _, _⟩
      by_contra hnl
      exact hyX (Finset.mem_sdiff.2 ⟨Finset.mem_univ y, hnl⟩)
    · intro hyleaf
      refine ⟨fun hyX ↦ (Finset.mem_sdiff.1 hyX).2 hyleaf, ?_⟩
      obtain ⟨x₀, hx₀_int⟩ := exists_interior_of_isTree hT hcard
      obtain ⟨p, _⟩ := (SimpleGraph.isTree_iff_existsUnique_path.1 hT).2 y x₀
      cases p with
      | nil => exact (hx₀_int hyleaf).elim
      | @cons _ w _ hyw _ =>
        have hw_int : w ∉ treeLeaves T := by
          intro hwleaf
          have hwy : openNeighborhood T w = {y} := by
            ext z
            rw [mem_openNeighborhood, Finset.mem_singleton]
            constructor
            · intro hwz
              exact Finset.card_le_one.1 (mem_treeLeaves_iff_card.1 hwleaf)
                z (mem_openNeighborhood.2 hwz) y (mem_openNeighborhood.2 hyw.symm)
            · rintro rfl; exact hyw.symm
          have hy_only : openNeighborhood T y = {w} := by
            ext t
            rw [mem_openNeighborhood, Finset.mem_singleton]
            constructor
            · intro hyt
              exact Finset.card_le_one.1 (mem_treeLeaves_iff_card.1 hyleaf)
                t (mem_openNeighborhood.2 hyt) w (mem_openNeighborhood.2 hyw)
            · rintro rfl; exact hyw
          have h2 : ∀ z : V, z = y ∨ z = w := by
            intro z
            obtain ⟨q⟩ := hT.connected y z
            have hwalk_pair : ∀ {a b : V} (q₀ : T.Walk a b),
                (a = y ∨ a = w) → (b = y ∨ b = w) := by
              intro a b q₀
              induction q₀ with
              | nil => exact id
              | @cons a b c hab _ ih =>
                intro ha
                apply ih
                rcases ha with ha | ha
                · right
                  have : b ∈ openNeighborhood T y := mem_openNeighborhood.2 (ha ▸ hab)
                  rw [hy_only, Finset.mem_singleton] at this
                  exact this
                · left
                  have : b ∈ openNeighborhood T w := mem_openNeighborhood.2 (ha ▸ hab)
                  rw [hwy, Finset.mem_singleton] at this
                  exact this
            exact hwalk_pair q (Or.inl rfl)
          have hsub : (Finset.univ : Finset V) ⊆ {y, w} := fun z _ ↦ by
            rcases h2 z with rfl | rfl <;> simp
          have : Fintype.card V ≤ 2 :=
            (Finset.card_le_card hsub).trans Finset.card_le_two
          omega
        exact ⟨w, Finset.mem_sdiff.2 ⟨Finset.mem_univ w, hw_int⟩, hTG hyw.symm⟩
  refine ⟨X, hXG, ?_⟩
  rw [hopen_eq, ← numTreeLeaves_eq_card, hTleaves]

/-- Public disproof of the $|V| = 2$ boundary case of Lemma `lem:tree2spanning-tree`(2) and
Corollary `cor:tree2spanning-tree` (`main.tex:840, 901-902`): on $K_2$ (`⊤ : SimpleGraph (Fin 2)`),
$\ell(K_2) = 2$ whereas every connected set $X \in \mathcal{C}_{\mathrm{con}}(K_2)$ has
$|N_{K_2}^o(X)| \le 1 < 2$. -/
theorem not_exists_setOpenNeighborhood_eq_maxLeafConnected_k2 :
    maxLeafConnected (⊤ : SimpleGraph (Fin 2)) = 2 ∧
    ∀ X ∈ conConcepts (⊤ : SimpleGraph (Fin 2)),
      (setOpenNeighborhood (⊤ : SimpleGraph (Fin 2)) X).card <
        maxLeafConnected (⊤ : SimpleGraph (Fin 2)) := by
  have htree : (⊤ : SimpleGraph (Fin 2)).IsTree := by
    have hEq : SimpleGraph.pathGraph 2 = (⊤ : SimpleGraph (Fin 2)) :=
      SimpleGraph.pathGraph_two_eq_top
    rw [← hEq]
    exact SimpleGraph.isTree_pathGraph.2 (by decide)
  have hell : maxLeafConnected (⊤ : SimpleGraph (Fin 2)) = 2 := by
    rw [maxLeafConnected_of_isTree htree, numTreeLeaves_eq_card]
    have hL : treeLeaves (⊤ : SimpleGraph (Fin 2)) = Finset.univ := by
      ext v
      rw [mem_treeLeaves_iff_card]
      simp only [Finset.mem_univ, iff_true]
      have hcard : (openNeighborhood (⊤ : SimpleGraph (Fin 2)) v).card = 1 := by
        rw [card_openNeighborhood]
        simp
      omega
    rw [hL]; decide
  refine ⟨hell, fun X _ ↦ ?_⟩
  rw [hell]
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · have : setOpenNeighborhood (⊤ : SimpleGraph (Fin 2)) ∅ = ∅ := by
      ext y; rw [mem_setOpenNeighborhood]; simp
    rw [this]; simp
  · have hssub : setOpenNeighborhood (⊤ : SimpleGraph (Fin 2)) X ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun heq ↦
        (mem_setOpenNeighborhood.1 (heq.symm ▸ Finset.mem_univ x)).1 hx⟩
    have hlt := Finset.card_lt_card hssub
    simpa using hlt

/-- Helper: strong induction extending a tree subgraph `T` of a connected graph `G` by one vertex at
a time until it spans `G`, preserving all incident edges of interior vertices of `T` when
`subgraphLeaves T = maxLeafConnected G`. -/
private theorem exists_spanningSubgraph_extending_tree {G : SimpleGraph V} (hG : G.Connected)
    (T : G.Subgraph) (hT : T.coe.IsTree) :
    ∃ Tstar : G.Subgraph,
      T ≤ Tstar ∧
      Tstar.verts = Set.univ ∧
      Tstar.coe.IsTree ∧
      subgraphLeaves T ≤ subgraphLeaves Tstar ∧
      (subgraphLeaves T = maxLeafConnected G →
        ∀ v : V, ∀ hv : v ∈ T.verts,
          (let _ : Fintype T.verts := Fintype.ofFinite _;
            2 ≤ (openNeighborhood T.coe ⟨v, hv⟩).card) →
          ∀ w : V, Tstar.Adj v w → T.Adj v w) := by
  classical
  let vcard : G.Subgraph → ℕ := fun H ↦ (Finset.univ.filter fun x : V ↦ x ∈ H.verts).card
  suffices h : ∀ k : ℕ, ∀ (T₀ : G.Subgraph),
      T₀.coe.IsTree → Fintype.card V - vcard T₀ = k →
      ∃ Tstar : G.Subgraph,
        T₀ ≤ Tstar ∧ Tstar.verts = Set.univ ∧ Tstar.coe.IsTree ∧
        subgraphLeaves T₀ ≤ subgraphLeaves Tstar ∧
        (subgraphLeaves T₀ = maxLeafConnected G →
          ∀ v : V, ∀ hv : v ∈ T₀.verts,
            (let _ : Fintype T₀.verts := Fintype.ofFinite _;
              2 ≤ (openNeighborhood T₀.coe ⟨v, hv⟩).card) →
            ∀ w : V, Tstar.Adj v w → T₀.Adj v w) by
    exact h (Fintype.card V - vcard T) T hT rfl
  intro k
  induction k with
  | zero =>
    intro T₀ hT₀ hk
    have hle_card : vcard T₀ ≤ Fintype.card V := Finset.card_le_univ _
    have hcard_eq : vcard T₀ = Fintype.card V := by omega
    have huniv : T₀.verts = Set.univ := by
      have hEq : Finset.univ.filter (fun x : V ↦ x ∈ T₀.verts) = Finset.univ :=
        Finset.eq_univ_of_card _ hcard_eq
      ext x
      have hx : x ∈ Finset.univ.filter (fun x : V ↦ x ∈ T₀.verts) := by
        rw [hEq]; exact Finset.mem_univ x
      simpa using hx
    exact ⟨T₀, le_rfl, huniv, hT₀, le_rfl, fun _ _ _ _ _ h ↦ h⟩
  | succ k ih =>
    intro T₀ hT₀ hk
    have hne_univ : ∃ w : V, w ∉ T₀.verts := by
      by_contra hall
      push Not at hall
      have hEq : Finset.univ.filter (fun x : V ↦ x ∈ T₀.verts) = Finset.univ := by
        ext x; simp [hall x]
      have hcard : vcard T₀ = Fintype.card V := by
        dsimp [vcard]; rw [hEq, Finset.card_univ]
      omega
    obtain ⟨w, hw⟩ := hne_univ
    obtain ⟨v₀⟩ := hT₀.connected.nonempty
    obtain ⟨p⟩ := hG v₀.1 w
    have hex_edge : ∃ v ∈ T₀.verts, ∃ v' ∉ T₀.verts, G.Adj v v' := by
      have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ T₀.verts → b ∉ T₀.verts →
          ∃ v ∈ T₀.verts, ∃ v' ∉ T₀.verts, G.Adj v v' := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact (hb ha).elim
        | @cons a b c hab _ ihq =>
          intro ha hc
          by_cases hb : b ∈ T₀.verts
          · exact ihq hb hc
          · exact ⟨a, ha, b, hb, hab⟩
      exact hwalk p v₀.2 hw
    obtain ⟨v, hv, v', hv', hadj⟩ := hex_edge
    let T₁ := addLeafSubgraph T₀ hv hadj
    have hT₁_tree : T₁.coe.IsTree := isTree_addLeafSubgraph hT₀ hv hv' hadj
    have hT₀_le_T₁ : T₀ ≤ T₁ :=
      ⟨fun x hx ↦ Set.mem_insert_of_mem _ hx, fun _ _ h ↦ Or.inl h⟩
    have hcard_T₁ : vcard T₁ = vcard T₀ + 1 := by
      dsimp [vcard]
      have hEq : Finset.univ.filter (fun x : V ↦ x ∈ T₁.verts) =
          insert v' (Finset.univ.filter (fun x : V ↦ x ∈ T₀.verts)) := by
        ext x; simp [T₁, addLeafSubgraph]
      rw [hEq, Finset.card_insert_of_notMem]
      simp [hv']
    have hk₁ : Fintype.card V - vcard T₁ = k := by
      have hle_card : vcard T₁ ≤ Fintype.card V := Finset.card_le_univ _
      omega
    obtain ⟨Tstar, hT₁le, huniv, htree, hleaves₁, hint₁⟩ := ih T₁ hT₁_tree hk₁
    obtain ⟨hleaves₀, hdeg1_if_eq⟩ := subgraphLeaves_addLeafSubgraph (T := T₀) hv hv' hadj
    change subgraphLeaves T₀ ≤ subgraphLeaves T₁ at hleaves₀
    change subgraphLeaves T₁ = subgraphLeaves T₀ → _ at hdeg1_if_eq
    have hstar_le_ell : subgraphLeaves Tstar ≤ maxLeafConnected G := by
      let e : Tstar.coe ≃g Tstar.spanningCoe :=
        { toFun := Subtype.val
          invFun := fun x ↦ ⟨x, huniv ▸ Set.mem_univ x⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := by
            intro a b
            simp [SimpleGraph.Subgraph.spanningCoe_adj] }
      have hsp_tree : Tstar.spanningCoe.IsTree := (e.isTree_iff).1 htree
      have hsp_le : Tstar.spanningCoe ≤ G := Tstar.spanningCoe_le
      rw [subgraphLeaves_eq Tstar, numTreeLeaves_congr e]
      exact numTreeLeaves_le_maxLeafConnected hsp_le hsp_tree
    refine ⟨Tstar, hT₀_le_T₁.trans hT₁le, huniv, htree, hleaves₀.trans hleaves₁, ?_⟩
    intro hmax u hu hdeg z huz
    have hT₁_eq : subgraphLeaves T₁ = maxLeafConnected G := by omega
    have hv_deg1 : (let _ : Fintype T₀.verts := Fintype.ofFinite _;
        (openNeighborhood T₀.coe ⟨v, hv⟩).card = 1) := hdeg1_if_eq (by omega)
    have huv : u ≠ v := by
      intro hEq
      subst hEq
      dsimp only at hdeg hv_deg1
      omega
    have hu_deg1 : (let _ : Fintype T₁.verts := Fintype.ofFinite _;
        2 ≤ (openNeighborhood T₁.coe ⟨u, Set.mem_insert_of_mem _ hu⟩).card) := by
      let _ : Fintype T₀.verts := Fintype.ofFinite _
      let _ : Fintype T₁.verts := Fintype.ofFinite _
      let emb : T₀.verts ↪ T₁.verts :=
        ⟨fun y ↦ ⟨y.1, Set.mem_insert_of_mem _ y.2⟩,
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      have hsub : (openNeighborhood T₀.coe ⟨u, hu⟩).map emb ⊆
          openNeighborhood T₁.coe ⟨u, Set.mem_insert_of_mem _ hu⟩ := by
        intro y hy
        rcases Finset.mem_map.1 hy with ⟨y₀, hy₀, rfl⟩
        exact mem_openNeighborhood.2 (Or.inl (mem_openNeighborhood.1 hy₀))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map] at hle
      dsimp only at hdeg
      exact hdeg.trans hle
    have hT₁_adj : T₁.Adj u z := hint₁ hT₁_eq u (Set.mem_insert_of_mem _ hu) hu_deg1 z huz
    rcases hT₁_adj with hT₀_adj | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hT₀_adj
    · exact (huv h1).elim
    · exact (hv' (h1 ▸ hu)).elim

/-- Lemma `lem:tree2spanning-tree`(3) (`main.tex:842-847`): any tree subgraph `T ≤ G` of a
connected graph `G` extends to a spanning tree `T*` of `G` with at least as many leaves;
moreover, if `subgraphLeaves T = maxLeafConnected G`, then every edge of `T*` incident to an
interior vertex of `T` already lies in `T` (so `T*` consists of `T` plus paths attached at the
leaves of `T`, Lemma `lem:tree2spanning-tree`(3)(a)). -/
theorem exists_spanningTree_extending_tree_leaves_ge {G : SimpleGraph V} (hG : G.Connected)
    (T : G.Subgraph) (hT : T.coe.IsTree) :
    ∃ Tstar : SimpleGraph V,
      Tstar ≤ G ∧
      Tstar.IsTree ∧
      T.spanningCoe ≤ Tstar ∧
      subgraphLeaves T ≤ numTreeLeaves Tstar ∧
      (subgraphLeaves T = maxLeafConnected G →
        ∀ v : V, ∀ hv : v ∈ T.verts,
          (let _ : Fintype T.verts := Fintype.ofFinite _;
            2 ≤ (openNeighborhood T.coe ⟨v, hv⟩).card) →
          ∀ w : V, Tstar.Adj v w → T.Adj v w) := by
  classical
  obtain ⟨TstarSub, hle, huniv, htree, hleaves, hint⟩ :=
    exists_spanningSubgraph_extending_tree hG T hT
  let e : TstarSub.coe ≃g TstarSub.spanningCoe :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, huniv ▸ Set.mem_univ x⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro a b
        simp [SimpleGraph.Subgraph.spanningCoe_adj] }
  refine ⟨TstarSub.spanningCoe, TstarSub.spanningCoe_le, (e.isTree_iff).1 htree,
    fun _ _ h ↦ hle.2 h, ?_, ?_⟩
  · rw [← numTreeLeaves_congr e, ← subgraphLeaves_eq TstarSub]
    exact hleaves
  · intro hmax v hv hdeg w hvw
    exact hint hmax v hv hdeg w hvw

/-- Second part of Remark `rem:con`(3) (`main.tex:826`): for any connected subgraph `T'` of a
tree `T`, `subgraphLeaves T' ≤ numTreeLeaves T`. -/
theorem subgraphLeaves_le_of_isTree {T : SimpleGraph V} (hT : T.IsTree)
    (T' : T.Subgraph) (hconn : T'.coe.Connected) :
    subgraphLeaves T' ≤ numTreeLeaves T := by
  have hT' : T'.coe.IsTree := isTree_of_connected_subgraph_of_isTree hT T' hconn
  obtain ⟨Tstar, hle, hstar, _, hleaves, _⟩ :=
    exists_spanningTree_extending_tree_leaves_ge hT.connected T' hT'
  have hEq : Tstar = T := by
    have hmin := SimpleGraph.isTree_iff_minimal_connected.1 hT
    exact le_antisymm hle (hmin.2 hstar.connected hle)
  exact hEq ▸ hleaves

/-- Third part of Remark `rem:con`(3) (`main.tex:827-828`): any connected subset `X` of a tree `T`
that contains all leaves of a connected subgraph `T'` of `T` must contain all vertices of `T'`. -/
theorem verts_subset_of_leaves_subset_of_isTree {T : SimpleGraph V} (hT : T.IsTree)
    (T' : T.Subgraph) (hconn : T'.coe.Connected) {X : Finset V} (hX : X ∈ conConcepts T)
    (hleaves : ∀ u : T'.verts,
      let _ : Fintype T'.verts := Fintype.ofFinite _
      u ∈ treeLeaves T'.coe → u.1 ∈ X) :
    ∀ u : T'.verts, u.1 ∈ X := by
  classical
  let _ : Fintype T'.verts := Fintype.ofFinite _
  have hT' : T'.coe.IsTree := isTree_of_connected_subgraph_of_isTree hT T' hconn
  have hex_leaf : ∀ {a b : T'.verts}, T'.coe.Adj a b →
      ∃ (l : T'.verts) (p : T'.coe.Walk b l),
        l ∈ treeLeaves T'.coe ∧ p.IsPath ∧ a ∉ p.support := by
    intro a b hab
    suffices h : ∀ k : ℕ, ∀ (a b : T'.verts) (q : T'.coe.Walk a b),
        q.IsPath → 1 ≤ q.length → Fintype.card T'.verts - q.length = k →
        ∃ (l : T'.verts) (r : T'.coe.Walk b l),
          l ∈ treeLeaves T'.coe ∧ (q.append r).IsPath by
      let q₀ : T'.coe.Walk a b := SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil
      have hq₀_path : q₀.IsPath := by
        rw [SimpleGraph.Walk.cons_isPath_iff]
        exact ⟨SimpleGraph.Walk.IsPath.nil, by simp [hab.ne]⟩
      obtain ⟨l, r, hl, hqr⟩ :=
        h (Fintype.card T'.verts - q₀.length) a b q₀ hq₀_path (by simp [q₀]) rfl
      refine ⟨l, r, hl, hqr.of_append_right, ?_⟩
      intro ha_in
      have hnodup : (q₀.append r).support.Nodup := hqr.support_nodup
      simp only [q₀, SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append,
        SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
      exact hnodup.1 ha_in
    intro k
    induction k with
    | zero =>
      intro a b q hq hlen hk
      have hlen_le : q.support.length ≤ Fintype.card T'.verts := hq.support_nodup.length_le_card
      have : q.length + 1 = q.support.length := by simp
      omega
    | succ k ih =>
      intro a b q hq hlen hk
      by_cases hbl : b ∈ treeLeaves T'.coe
      · exact ⟨b, SimpleGraph.Walk.nil, hbl, by simpa using hq⟩
      · rw [mem_treeLeaves_iff_card] at hbl
        cases hqrev : q.reverse with
        | nil =>
          have : q.length = 0 := by
            have := SimpleGraph.Walk.length_reverse q; rw [hqrev] at this; simpa using this.symm
          omega
        | @cons _ prev _ hbprev _ =>
          have hex_c : ∃ c ∈ openNeighborhood T'.coe b, c ≠ prev := by
            have hlt : ({prev} : Finset T'.verts).card < (openNeighborhood T'.coe b).card := by
              simp; omega
            obtain ⟨c, hcN, hcn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
            exact ⟨c, hcN, by simpa using hcn⟩
          obtain ⟨c, hcN, hcne⟩ := hex_c
          have hbc : T'.coe.Adj b c := mem_openNeighborhood.1 hcN
          have hc_not_q : c ∉ q.support := by
            intro hcq
            let q_tail := q.dropUntil c hcq
            have hqtail_path : q_tail.IsPath := hq.dropUntil hcq
            have hcb_ne : c ≠ b := hbc.ne.symm
            have hnot_edge : s(b, c) ∉ q_tail.edges := by
              cases hqt : q_tail with
              | nil =>
                exact (hcb_ne (SimpleGraph.Walk.Nil.eq (hqt ▸ SimpleGraph.Walk.Nil.nil))).elim
              | @cons _ d _ hcd r =>
                rw [hqt] at hqtail_path
                have hcd_nodup := hqtail_path.support_nodup
                rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hcd_nodup
                rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
                refine ⟨?_, ?_⟩
                · intro hsym
                  rcases Sym2.eq_iff.1 hsym with ⟨rfl, rfl⟩ | ⟨hbd, _⟩
                  · exact hcb_ne rfl
                  · cases r with
                    | nil =>
                      have hspec := SimpleGraph.Walk.take_spec q hcq
                      have hrev_eq : q.reverse =
                          (SimpleGraph.Walk.cons hcd SimpleGraph.Walk.nil).reverse.append
                            (q.takeUntil c hcq).reverse := by
                        rw [← SimpleGraph.Walk.reverse_append, ← hqt, hspec]
                      rw [hqrev] at hrev_eq
                      simp only [SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.reverse_nil,
                        SimpleGraph.Walk.nil_append, SimpleGraph.Walk.cons_append] at hrev_eq
                      have hcprev : prev = c := by injection hrev_eq
                      exact hcne hcprev.symm
                    | @cons _ e _ hde r' =>
                      -- `b = d` appears at start of `r` AND at end of `r` (`r` is a walk `d → b`)!
                      have hr_nodup : (SimpleGraph.Walk.cons hde r').support.Nodup :=
                        hcd_nodup.2
                      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hr_nodup
                      exact hr_nodup.1 (hbd ▸ SimpleGraph.Walk.end_mem_support r')
                · intro hmem_r
                  have hc_in_r : c ∈ r.support :=
                    SimpleGraph.Walk.fst_mem_support_of_mem_edges r
                      (Sym2.eq_swap (a := b) (b := c) ▸ hmem_r)
                  exact hcd_nodup.1 hc_in_r
            have hcyc : (SimpleGraph.Walk.cons hbc q_tail).IsCycle :=
              (SimpleGraph.Walk.cons_isCycle_iff q_tail hbc).2 ⟨hqtail_path, hnot_edge⟩
            exact hT'.isAcyclic _ hcyc
          let q' : T'.coe.Walk a c := q.append (SimpleGraph.Walk.cons hbc SimpleGraph.Walk.nil)
          have hq'_path : q'.IsPath := by
            rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
            rw [List.nodup_append]
            refine ⟨hq.support_nodup, List.nodup_singleton c, fun x hx y hy hxy ↦ ?_⟩
            rw [List.mem_singleton.1 hy] at hxy
            exact hc_not_q (hxy ▸ hx)
          have hq'_len : q'.length = q.length + 1 := by simp [q']
          have hlen_le' : q'.support.length ≤ Fintype.card T'.verts :=
            hq'_path.support_nodup.length_le_card
          have hsup_len' : q'.support.length = q'.length + 1 := SimpleGraph.Walk.length_support q'
          have hk' : Fintype.card T'.verts - q'.length = k := by omega
          obtain ⟨l, r, hl, hqr⟩ := ih a c q' hq'_path (by omega) hk'
          refine ⟨l, SimpleGraph.Walk.cons hbc r, hl, ?_⟩
          have heq : q.append (SimpleGraph.Walk.cons hbc r) = q'.append r := by
            dsimp [q']
            rw [← SimpleGraph.Walk.append_assoc]
            rfl
          rwa [heq]
  intro u
  by_cases hul : u ∈ treeLeaves T'.coe
  · exact hleaves u hul
  · rw [mem_treeLeaves_iff_card] at hul
    obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ :=
      Finset.one_lt_card.1 (by omega : 1 < (openNeighborhood T'.coe u).card)
    obtain ⟨l₁, p₁, hl₁, hp₁, hu₁⟩ := hex_leaf (mem_openNeighborhood.1 hw₁)
    obtain ⟨l₂, p₂, hl₂, hp₂, hu₂⟩ := hex_leaf (mem_openNeighborhood.1 hw₂)
    have hdisj : ∀ z ∈ p₁.support, z ∉ p₂.support := by
      intro z hz₁ hz₂
      let q₁ : T'.coe.Walk u z :=
        SimpleGraph.Walk.cons (mem_openNeighborhood.1 hw₁) (p₁.takeUntil z hz₁)
      let q₂ : T'.coe.Walk u z :=
        SimpleGraph.Walk.cons (mem_openNeighborhood.1 hw₂) (p₂.takeUntil z hz₂)
      have hq₁ : q₁.IsPath := by
        rw [SimpleGraph.Walk.cons_isPath_iff]
        exact ⟨hp₁.takeUntil hz₁,
          fun h ↦ hu₁ (SimpleGraph.Walk.support_takeUntil_subset_support p₁ hz₁ h)⟩
      have hq₂ : q₂.IsPath := by
        rw [SimpleGraph.Walk.cons_isPath_iff]
        exact ⟨hp₂.takeUntil hz₂,
          fun h ↦ hu₂ (SimpleGraph.Walk.support_takeUntil_subset_support p₂ hz₂ h)⟩
      have huniq := (SimpleGraph.isTree_iff_existsUnique_path.1 hT').2 u z
      have hEq : q₁ = q₂ := huniq.unique hq₁ hq₂
      have hsnd := congrArg SimpleGraph.Walk.snd hEq
      simp only [q₁, q₂, SimpleGraph.Walk.snd_cons] at hsnd
      exact hwne hsnd
    let full : T'.coe.Walk l₁ l₂ :=
      p₁.reverse.append (SimpleGraph.Walk.cons (mem_openNeighborhood.1 hw₁).symm
        (SimpleGraph.Walk.cons (mem_openNeighborhood.1 hw₂) p₂))
    have hfull_path : full.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
      rw [List.nodup_append]
      refine ⟨hp₁.reverse.support_nodup, ?_, ?_⟩
      · rw [List.nodup_cons]
        exact ⟨hu₂, hp₂.support_nodup⟩
      · intro x hx y hy hxy
        subst hxy
        have hx₁ : x ∈ p₁.support := by simpa [SimpleGraph.Walk.support_reverse] using hx
        rcases List.mem_cons.1 hy with rfl | hx₂
        · exact hu₁ hx₁
        · exact hdisj x hx₁ hx₂
    have hl₁X : l₁.1 ∈ X := hleaves l₁ hl₁
    have hl₂X : l₂.1 ∈ X := hleaves l₂ hl₂
    obtain ⟨qX⟩ := (mem_conConcepts.1 hX) ⟨l₁.1, hl₁X⟩ ⟨l₂.1, hl₂X⟩
    let qXpath := qX.toPath
    have hqT_path :
        (qXpath.1.map (SimpleGraph.Embedding.induce (G := T) (X : Set V)).toHom).IsPath :=
      qXpath.2.map (SimpleGraph.Embedding.induce (G := T) (X : Set V)).injective
    have hfullT_path : (full.map T'.hom).IsPath := hfull_path.map T'.hom_injective
    have hEq := ((SimpleGraph.isTree_iff_existsUnique_path.1 hT).2 l₁.1 l₂.1).unique
      hfullT_path hqT_path
    have hu_in_full : u.1 ∈ (full.map T'.hom).support := by
      rw [SimpleGraph.Walk.support_map]
      refine List.mem_map.2 ⟨u, ?_, rfl⟩
      rw [SimpleGraph.Walk.support_append]
      exact List.mem_append_right _ (by simp)
    have hu_in_q :
        u.1 ∈ (qXpath.1.map (SimpleGraph.Embedding.induce (G := T) (X : Set V)).toHom).support := by
      have hsup_eq := congrArg SimpleGraph.Walk.support hEq
      exact hsup_eq ▸ hu_in_full
    rw [SimpleGraph.Walk.support_map] at hu_in_q
    rcases List.mem_map.1 hu_in_q with ⟨z, _, hzEq⟩
    exact hzEq ▸ Finset.mem_coe.1 z.2

/-- Corollary `cor:tree2spanning-tree` (first part, `main.tex:898-901`): for any connected graph
`G`, $\ell(G)$ equals the maximum of `subgraphLeaves T` over all tree subgraphs `T` of `G`. -/
theorem maxLeafConnected_eq_sSup_subtree_leaves {G : SimpleGraph V} (hG : G.Connected) :
    maxLeafConnected G = sSup {k : ℕ | ∃ T : G.Subgraph, T.coe.IsTree ∧ subgraphLeaves T = k} := by
  apply le_antisymm
  · obtain ⟨T, hTG, hT, hleaves⟩ := exists_spanningTree_numTreeLeaves_eq hG
    let Tsub : G.Subgraph :=
      { verts := Set.univ
        Adj := T.Adj
        adj_sub := fun h ↦ hTG h
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := ⟨fun _ _ h ↦ h.symm⟩ }
    let e : Tsub.coe ≃g T :=
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, Set.mem_univ v⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hTsub : Tsub.coe.IsTree := (e.isTree_iff).2 hT
    have hsub_leaves : subgraphLeaves Tsub = maxLeafConnected G := by
      rw [subgraphLeaves_eq Tsub, numTreeLeaves_congr e, hleaves]
    refine le_csSup ?_ ⟨Tsub, hTsub, hsub_leaves⟩
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨T', hT', rfl⟩
    obtain ⟨Tstar, _, _, _, hge, _⟩ := exists_spanningTree_extending_tree_leaves_ge hG T' hT'
    rw [numTreeLeaves_eq_card] at hge
    exact hge.trans (Finset.card_le_univ _)
  · refine csSup_le' ?_
    rintro k ⟨T, hT, rfl⟩
    obtain ⟨Tstar, hle, hstar, _, hge, _⟩ := exists_spanningTree_extending_tree_leaves_ge hG T hT
    exact hge.trans (numTreeLeaves_le_maxLeafConnected hle hstar)

/-- Corollary `cor:tree2spanning-tree` (upper bound, `main.tex:901-902`): for any connected graph
`G` and any $X \in \mathcal{C}_{\mathrm{con}}(G)$, $|N_G^o(X)| \le \ell(G)$. -/
theorem card_setOpenNeighborhood_le_maxLeafConnected {G : SimpleGraph V} (hG : G.Connected)
    {X : Finset V} (hX : X ∈ conConcepts G) :
    (setOpenNeighborhood G X).card ≤ maxLeafConnected G := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hne
  · have : setOpenNeighborhood G ∅ = ∅ := by ext y; rw [mem_setOpenNeighborhood]; simp
    rw [this]; simp
  · obtain ⟨T, hTle, hT, hleaves⟩ := exists_spanningTree_induce_closedNeighborhood hX hne
    let _ : Fintype (setClosedNeighborhood G X : Set V) := Fintype.ofFinite _
    let Tsub : G.Subgraph :=
      { verts := (setClosedNeighborhood G X : Set V)
        Adj := fun u v ↦
          ∃ (hu : u ∈ setClosedNeighborhood G X) (hv : v ∈ setClosedNeighborhood G X),
            T.Adj ⟨u, hu⟩ ⟨v, hv⟩
        adj_sub := fun ⟨_, _, h⟩ ↦ hTle h
        edge_vert := fun ⟨hu, _, _⟩ ↦ hu
        symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩ }
    let e : Tsub.coe ≃g T :=
      { toFun := id
        invFun := id
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          intro a b
          exact ⟨fun h ↦ ⟨a.2, b.2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩ }
    have hTsub_tree : Tsub.coe.IsTree := (e.isTree_iff).2 hT
    have hopen_sub : (setOpenNeighborhood G X).card ≤ numTreeLeaves T := by
      rw [numTreeLeaves_eq_card]
      have hmap_sub : setOpenNeighborhood G X ⊆ (treeLeaves T).image Subtype.val := by
        intro y hy
        obtain ⟨_, x, hxX, hxy⟩ := mem_setOpenNeighborhood.1 hy
        have hyN : y ∈ setClosedNeighborhood G X :=
          mem_setClosedNeighborhood.2 (Or.inr ⟨x, hxX, hxy⟩)
        exact Finset.mem_image.2 ⟨⟨y, hyN⟩, hleaves ⟨y, hyN⟩ hy, rfl⟩
      exact (Finset.card_le_card hmap_sub).trans Finset.card_image_le
    obtain ⟨Tstar, hle, hstar, _, hge, _⟩ :=
      exists_spanningTree_extending_tree_leaves_ge hG Tsub hTsub_tree
    have hsub_eq : subgraphLeaves Tsub = numTreeLeaves T := by
      rw [subgraphLeaves_eq Tsub, numTreeLeaves_congr e]
    exact hopen_sub.trans (hsub_eq ▸ hge.trans (numTreeLeaves_le_maxLeafConnected hle hstar))

/-- Corollary `cor:tree2spanning-tree` (sharp repaired equality, `main.tex:901-902`): for any
connected graph `G` with at least `3` vertices,
$\ell(G) = \max_{X \in \mathcal{C}_{\mathrm{con}}(G)} |N_G^o(X)|$. -/
theorem maxLeafConnected_eq_sup_card_setOpenNeighborhood {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 3 ≤ Fintype.card V) :
    maxLeafConnected G = (conConcepts G).sup (fun X ↦ (setOpenNeighborhood G X).card) := by
  apply le_antisymm
  · obtain ⟨X, hX, hEq⟩ := exists_conConcept_card_setOpenNeighborhood_eq_maxLeafConnected hG hcard
    rw [← hEq]
    exact Finset.le_sup (f := fun X ↦ (setOpenNeighborhood G X).card) hX
  · exact Finset.sup_le fun X hX ↦ card_setOpenNeighborhood_le_maxLeafConnected hG hX

/-- The complete bipartite graph $K_{2,3}$ on `Fin 5` (left part `{0, 1}`, right part `{2, 3, 4}`),
used to refute Lemma `lem:tree2spanning-tree`(3)(b) (`main.tex:848-854`). -/
@[expose]
def graphK23 : SimpleGraph (Fin 5) where
  Adj u v :=
    ((u = 0 ∨ u = 1) ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨
    ((u = 2 ∨ u = 3 ∨ u = 4) ∧ (v = 0 ∨ v = 1))
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

/-- Public disproof of Lemma `lem:tree2spanning-tree`(3)(b) (`main.tex:848-854`) on $K_{2,3}$:
taking the 3-leaf star `T` centered at `0` with leaves `{2, 3, 4}` (so `subgraphLeaves T = 3 =
maxLeafConnected graphK23`), every pair of leaves of `T` connects via `1` avoiding `0` and the
third leaf; yet in EVERY spanning tree `T*` of $K_{2,3}$ extending `T`, there exists a pair of
distinct leaves of `T*` with no path in $K_{2,3}$ avoiding `0` and all other leaves of `T*`. -/
theorem not_tree2spanningTree_3b_k23 :
    graphK23.Connected ∧
    maxLeafConnected graphK23 = 3 ∧
    ∃ (T : graphK23.Subgraph) (u : Fin 5),
      T.coe.IsTree ∧
      subgraphLeaves T = maxLeafConnected graphK23 ∧
      ∃ (_hu : u ∈ T.verts),
        (let _ : Fintype T.verts := Fintype.ofFinite _;
          u ∉ (treeLeaves T.coe).image Subtype.val) ∧
        (∀ v w : T.verts,
          let _ : Fintype T.verts := Fintype.ofFinite _
          v ∈ treeLeaves T.coe → w ∈ treeLeaves T.coe → v ≠ w →
          ∃ p : graphK23.Walk v.1 w.1,
            u ∉ p.support ∧ ∀ z : T.verts, z ∈ treeLeaves T.coe → z ≠ v → z ≠ w →
              z.1 ∉ p.support) ∧
        (∀ Tstar : SimpleGraph (Fin 5), Tstar ≤ graphK23 → Tstar.IsTree → T.spanningCoe ≤ Tstar →
          ∃ v' w' : Fin 5,
            v' ∈ treeLeaves Tstar ∧ w' ∈ treeLeaves Tstar ∧ v' ≠ w' ∧
            ∀ p : graphK23.Walk v' w',
              u ∈ p.support ∨ ∃ z ∈ treeLeaves Tstar, z ≠ v' ∧ z ≠ w' ∧ z ∈ p.support) := by
  classical
  have hconn : graphK23.Connected := by
    refine ⟨fun x y ↦ ?_⟩
    have h0 : ∀ z : Fin 5, graphK23.Reachable 0 z := by
      intro z
      fin_cases z
      · exact SimpleGraph.Reachable.refl _
      · exact (SimpleGraph.Adj.reachable (v := (2 : Fin 5)) (by simp [graphK23])).trans
          (SimpleGraph.Adj.reachable (by simp [graphK23]))
      · exact SimpleGraph.Adj.reachable (by simp [graphK23])
      · exact SimpleGraph.Adj.reachable (by simp [graphK23])
      · exact SimpleGraph.Adj.reachable (by simp [graphK23])
    exact (h0 x).symm.trans (h0 y)
  let T : graphK23.Subgraph :=
    { verts := {0, 2, 3, 4}
      Adj := fun x y ↦
        (x = 0 ∧ (y = 2 ∨ y = 3 ∨ y = 4)) ∨ ((x = 2 ∨ x = 3 ∨ x = 4) ∧ y = 0)
      adj_sub := by
        intro x y h
        rcases h with ⟨rfl, hy⟩ | ⟨hx, rfl⟩
        · simp [graphK23, hy]
        · simp [graphK23, hx]
      edge_vert := by
        intro x y h
        rcases h with ⟨rfl, _⟩ | ⟨hx, rfl⟩
        · simp
        · rcases hx with rfl | rfl | rfl <;> simp
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨rfl, hy⟩ | ⟨hx, rfl⟩
        · exact Or.inr ⟨hy, rfl⟩
        · exact Or.inl ⟨rfl, hx⟩⟩ }
  let _ : Fintype T.verts := Fintype.ofFinite _
  have h0mem : (0 : Fin 5) ∈ T.verts := by simp [T]
  have h2mem : (2 : Fin 5) ∈ T.verts := by simp [T]
  have h3mem : (3 : Fin 5) ∈ T.verts := by simp [T]
  have h4mem : (4 : Fin 5) ∈ T.verts := by simp [T]
  have hT_tree : T.coe.IsTree := by
    let _ : Nonempty T.verts := ⟨⟨0, h0mem⟩⟩
    have hconnT : T.coe.Connected := by
      refine ⟨fun a b ↦ ?_⟩
      have hto : ∀ z : T.verts, T.coe.Reachable z ⟨0, h0mem⟩ := by
        rintro ⟨z, hz⟩
        fin_cases z
        · exact SimpleGraph.Reachable.refl _
        · simp [T] at hz
        · exact SimpleGraph.Adj.reachable (Or.inr ⟨Or.inl rfl, rfl⟩)
        · exact SimpleGraph.Adj.reachable (Or.inr ⟨Or.inr (Or.inl rfl), rfl⟩)
        · exact SimpleGraph.Adj.reachable (Or.inr ⟨Or.inr (Or.inr rfl), rfl⟩)
      exact (hto a).trans (hto b).symm
    have hacycT : T.coe.IsAcyclic := by
      intro a p hp
      have hdeg1 : ∀ z : T.verts, z.1 ≠ 0 → (openNeighborhood T.coe z).card ≤ 1 := by
        intro z hz0
        have hEq : openNeighborhood T.coe z = {⟨0, h0mem⟩} := by
          ext w
          rw [mem_openNeighborhood, Finset.mem_singleton]
          constructor
          · intro h
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact (hz0 h1).elim
            · exact Subtype.ext h2
          · rintro rfl
            rcases z with ⟨z, hz⟩
            simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact (hz0 rfl).elim
            · exact Or.inr ⟨Or.inl rfl, rfl⟩
            · exact Or.inr ⟨Or.inr (Or.inl rfl), rfl⟩
            · exact Or.inr ⟨Or.inr (Or.inr rfl), rfl⟩
        rw [hEq]; simp
      have hall0 : ∀ z ∈ p.support, z.1 = 0 := by
        intro z hz
        by_contra hz0
        exact notMem_support_cycle_of_card_openNeighborhood_le_one hp (hdeg1 z hz0) hz
      have hlen : 3 ≤ p.length := hp.three_le_length
      cases p with
      | nil => simp at hlen
      | @cons _ b _ hab _ =>
        have ha0 := hall0 a (SimpleGraph.Walk.start_mem_support _)
        have hb0 := hall0 b (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
        exact T.coe.loopless.irrefl a (Subtype.ext (hb0.trans ha0.symm) ▸ hab)
    exact ⟨hconnT, hacycT⟩
  have hT_leaves_mem : ∀ z : T.verts, z ∈ treeLeaves T.coe ↔ z.1 ≠ 0 := by
    rintro ⟨z, hz⟩
    rw [mem_treeLeaves_iff_card]
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · simp only [ne_eq, not_true_eq_false, iff_false, not_le]
      have hsub : ({⟨2, h2mem⟩, ⟨3, h3mem⟩} : Finset T.verts) ⊆
          openNeighborhood T.coe ⟨0, h0mem⟩ := by
        intro w hw
        rw [mem_openNeighborhood]
        rcases Finset.mem_insert.1 hw with rfl | hw'
        · exact Or.inl ⟨rfl, Or.inl rfl⟩
        · rw [Finset.mem_singleton.1 hw']; exact Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩
      have hcard2 : ({⟨2, h2mem⟩, ⟨3, h3mem⟩} : Finset T.verts).card = 2 :=
        Finset.card_pair (by intro h; have := Subtype.mk.inj h; simp at this)
      have := Finset.card_le_card hsub
      omega
    · simp only [ne_eq, Fin.reduceEq, not_false_eq_true, iff_true]
      have hEq : openNeighborhood T.coe ⟨2, h2mem⟩ = {⟨0, h0mem⟩} := by
        ext w; rcases w with ⟨w, hw⟩; rw [mem_openNeighborhood, Finset.mem_singleton]
        simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> simp [T]
      rw [hEq]; simp
    · simp only [ne_eq, Fin.reduceEq, not_false_eq_true, iff_true]
      have hEq : openNeighborhood T.coe ⟨3, h3mem⟩ = {⟨0, h0mem⟩} := by
        ext w; rcases w with ⟨w, hw⟩; rw [mem_openNeighborhood, Finset.mem_singleton]
        simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> simp [T]
      rw [hEq]; simp
    · simp only [ne_eq, Fin.reduceEq, not_false_eq_true, iff_true]
      have hEq : openNeighborhood T.coe ⟨4, h4mem⟩ = {⟨0, h0mem⟩} := by
        ext w; rcases w with ⟨w, hw⟩; rw [mem_openNeighborhood, Finset.mem_singleton]
        simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> simp [T]
      rw [hEq]; simp
  have hT_leaves_card : subgraphLeaves T = 3 := by
    rw [subgraphLeaves_eq T, numTreeLeaves_eq_card]
    have hEq : treeLeaves T.coe = {⟨2, h2mem⟩, ⟨3, h3mem⟩, ⟨4, h4mem⟩} := by
      ext z; rcases z with ⟨z, hz⟩
      rw [hT_leaves_mem]
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp
    rw [hEq, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; have := Subtype.mk.inj h; simp at this
    · simp
  have hell : maxLeafConnected graphK23 = 3 := by
    apply le_antisymm
    · rw [maxLeafConnected_le_iff]
      intro Tstar hle hstar
      have hmaxdeg : ∀ v : Fin 5, (openNeighborhood Tstar v).card ≤ 3 := by
        intro v
        have hsub : openNeighborhood Tstar v ⊆ openNeighborhood graphK23 v := fun w hw ↦
          mem_openNeighborhood.2 (hle (mem_openNeighborhood.1 hw))
        have hcard : (openNeighborhood graphK23 v).card ≤ 3 := by
          fin_cases v
          · have h : openNeighborhood graphK23 0 = {2, 3, 4} := by
              ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [graphK23]
            change (openNeighborhood graphK23 0).card ≤ 3; rw [h]; decide
          · have h : openNeighborhood graphK23 1 = {2, 3, 4} := by
              ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [graphK23]
            change (openNeighborhood graphK23 1).card ≤ 3; rw [h]; decide
          · have h : openNeighborhood graphK23 2 = {0, 1} := by
              ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [graphK23]
            change (openNeighborhood graphK23 2).card ≤ 3; rw [h]; decide
          · have h : openNeighborhood graphK23 3 = {0, 1} := by
              ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [graphK23]
            change (openNeighborhood graphK23 3).card ≤ 3; rw [h]; decide
          · have h : openNeighborhood graphK23 4 = {0, 1} := by
              ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [graphK23]
            change (openNeighborhood graphK23 4).card ≤ 3; rw [h]; decide
        exact (Finset.card_le_card hsub).trans hcard
      have hsum : ∑ v : Fin 5, Tstar.degree v = 8 := by
        rw [Tstar.sum_degrees_eq_twice_card_edges]
        have hcardE : Tstar.edgeFinset.card + 1 = Fintype.card (Fin 5) := hstar.card_edgeFinset
        have h5 : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
        omega
      have hsplit : ∑ v : Fin 5, Tstar.degree v =
          (∑ v ∈ treeLeaves Tstar, Tstar.degree v) +
          (∑ v ∈ Finset.univ \ treeLeaves Tstar, Tstar.degree v) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1; ext v; simp
      have h1 : ∑ v ∈ treeLeaves Tstar, Tstar.degree v ≤ (treeLeaves Tstar).card := by
        calc ∑ v ∈ treeLeaves Tstar, Tstar.degree v
            ≤ ∑ _ ∈ treeLeaves Tstar, (1 : ℕ) := Finset.sum_le_sum fun v hv ↦ by
              rw [← card_openNeighborhood]; exact mem_treeLeaves_iff_card.1 hv
          _ = (treeLeaves Tstar).card := by simp
      have h2 : ∑ v ∈ Finset.univ \ treeLeaves Tstar, Tstar.degree v ≤
          3 * (Finset.univ \ treeLeaves Tstar).card := by
        calc ∑ v ∈ Finset.univ \ treeLeaves Tstar, Tstar.degree v
            ≤ ∑ _ ∈ Finset.univ \ treeLeaves Tstar, (3 : ℕ) := Finset.sum_le_sum fun v _ ↦ by
              rw [← card_openNeighborhood]; exact hmaxdeg v
          _ = 3 * (Finset.univ \ treeLeaves Tstar).card := by simp [mul_comm]
      have hpart : (treeLeaves Tstar).card + (Finset.univ \ treeLeaves Tstar).card = 5 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
        have : (treeLeaves Tstar).card ≤ 5 := by simpa using Finset.card_le_univ (treeLeaves Tstar)
        have hU : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
        omega
      rw [numTreeLeaves_eq_card]
      omega
    · obtain ⟨Tstar, hle, hstar, _, hge, _⟩ :=
        exists_spanningTree_extending_tree_leaves_ge hconn T hT_tree
      exact hT_leaves_card ▸ hge.trans (numTreeLeaves_le_maxLeafConnected hle hstar)
  refine ⟨hconn, hell, T, 0, hT_tree, hT_leaves_card.trans hell.symm, h0mem, ?_, ?_, ?_⟩
  · dsimp only
    intro hmem
    rcases Finset.mem_image.1 hmem with ⟨z, hz, hz0⟩
    exact (hT_leaves_mem z).1 hz hz0
  · intro v w
    dsimp only
    intro hv hw hne
    have hv0 : v.1 ≠ 0 := (hT_leaves_mem v).1 hv
    have hw0 : w.1 ≠ 0 := (hT_leaves_mem w).1 hw
    have hv1 : graphK23.Adj v.1 1 := by
      rcases v with ⟨v, hvT⟩
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hvT
      rcases hvT with rfl | rfl | rfl | rfl
      · exact (hv0 rfl).elim
      · simp [graphK23]
      · simp [graphK23]
      · simp [graphK23]
    have hw1 : graphK23.Adj 1 w.1 := by
      rcases w with ⟨w, hwT⟩
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hwT
      rcases hwT with rfl | rfl | rfl | rfl
      · exact (hw0 rfl).elim
      · simp [graphK23]
      · simp [graphK23]
      · simp [graphK23]
    refine ⟨SimpleGraph.Walk.cons hv1 (SimpleGraph.Walk.cons hw1 SimpleGraph.Walk.nil), ?_, ?_⟩
    · simp [Ne.symm hv0, Ne.symm hw0]
    · intro z _ hzv hzw hmem
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2 | h3
      · exact hzv (Subtype.ext h1)
      · have hzT := z.2
        rw [h2] at hzT
        simp [T] at hzT
      · exact hzw (Subtype.ext h3)
  · intro Tstar hle hstar hTle
    have h02 : Tstar.Adj 0 2 := hTle (Or.inl ⟨rfl, Or.inl rfl⟩)
    have h03 : Tstar.Adj 0 3 := hTle (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
    have h04 : Tstar.Adj 0 4 := hTle (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
    have h1_ex : ∃ z : Fin 5, Tstar.Adj 1 z := by
      obtain ⟨p⟩ := hstar.connected 1 0
      cases p with
      | @cons _ z _ h1z _ => exact ⟨z, h1z⟩
    obtain ⟨z₀, h1z₀⟩ := h1_ex
    have h1_uniq : ∀ z : Fin 5, Tstar.Adj 1 z → z = z₀ := by
      intro z h1z
      by_contra hne
      have hz₀_0 : Tstar.Adj z₀ 0 := by
        have h := hle h1z₀
        fin_cases z₀ <;> simp [graphK23] at h
        · exact h02.symm
        · exact h03.symm
        · exact h04.symm
      have hz_0 : Tstar.Adj z 0 := by
        have h := hle h1z
        fin_cases z <;> simp [graphK23] at h
        · exact h02.symm
        · exact h03.symm
        · exact h04.symm
      have h1_ne_0 : (1 : Fin 5) ≠ 0 := by decide
      have hz₀_ne_1 : z₀ ≠ 1 := h1z₀.ne.symm
      have hz_ne_1 : z ≠ 1 := h1z.ne.symm
      have hz₀_ne_0 : z₀ ≠ 0 := hz₀_0.ne
      have hz_ne_0 : z ≠ 0 := hz_0.ne
      let p3 : Tstar.Walk z₀ 1 :=
        SimpleGraph.Walk.cons hz₀_0 (SimpleGraph.Walk.cons hz_0.symm
          (SimpleGraph.Walk.cons h1z.symm SimpleGraph.Walk.nil))
      have hne' : z₀ ≠ z := fun h ↦ hne h.symm
      have hp3_path : p3.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        simp [p3, hz₀_ne_1, hz_ne_1, hz₀_ne_0, hz_ne_0.symm, hne']
      have hnot_edge : s((1 : Fin 5), z₀) ∉ p3.edges := by
        simp [p3, h1_ne_0, hz₀_ne_1, hz₀_ne_0, hne']
      exact hstar.isAcyclic _ ((SimpleGraph.Walk.cons_isCycle_iff p3 h1z₀).2 ⟨hp3_path, hnot_edge⟩)
    have h1_leaf : (1 : Fin 5) ∈ treeLeaves Tstar := by
      rw [mem_treeLeaves_iff_card]
      have hEq : openNeighborhood Tstar 1 = {z₀} := by
        ext w; rw [mem_openNeighborhood, Finset.mem_singleton]
        exact ⟨h1_uniq w, fun h ↦ h ▸ h1z₀⟩
      rw [hEq]; simp
    have hother_leaf : ∀ x : Fin 5, (x = 2 ∨ x = 3 ∨ x = 4) → x ≠ z₀ → x ∈ treeLeaves Tstar := by
      intro x hx hxz
      rw [mem_treeLeaves_iff_card]
      have hEq : openNeighborhood Tstar x = {0} := by
        ext w; rw [mem_openNeighborhood, Finset.mem_singleton]
        constructor
        · intro hxw
          have h := hle hxw
          have hw01 : w = 0 ∨ w = 1 := by
            fin_cases w
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exfalso; rcases hx with rfl | rfl | rfl <;> simp [graphK23] at h
            · exfalso; rcases hx with rfl | rfl | rfl <;> simp [graphK23] at h
            · exfalso; rcases hx with rfl | rfl | rfl <;> simp [graphK23] at h
          rcases hw01 with rfl | rfl
          · rfl
          · exact (hxz (h1_uniq x hxw.symm)).elim
        · rintro rfl
          rcases hx with rfl | rfl | rfl
          · exact h02.symm
          · exact h03.symm
          · exact h04.symm
      rw [hEq]; simp
    have hz₀_234 : z₀ = 2 ∨ z₀ = 3 ∨ z₀ = 4 := by
      have h := hle h1z₀
      fin_cases z₀ <;> simp [graphK23] at h ⊢
    obtain ⟨v', w', hv'234, hw'234, hv'z, hw'z, hvwne⟩ :
        ∃ v' w' : Fin 5, (v' = 2 ∨ v' = 3 ∨ v' = 4) ∧ (w' = 2 ∨ w' = 3 ∨ w' = 4) ∧
          v' ≠ z₀ ∧ w' ≠ z₀ ∧ v' ≠ w' := by
      rcases hz₀_234 with rfl | rfl | rfl
      · exact ⟨3, 4, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by decide, by decide, by decide⟩
      · exact ⟨2, 4, Or.inl rfl, Or.inr (Or.inr rfl), by decide, by decide, by decide⟩
      · exact ⟨2, 3, Or.inl rfl, Or.inr (Or.inl rfl), by decide, by decide, by decide⟩
    refine ⟨v', w', hother_leaf v' hv'234 hv'z, hother_leaf w' hw'234 hw'z, hvwne, fun p ↦ ?_⟩
    cases p with
    | nil => exact (hvwne rfl).elim
    | @cons _ b _ hv'b _ =>
      have hb01 : b = 0 ∨ b = 1 := by
        fin_cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso; rcases hv'234 with rfl | rfl | rfl <;> simp [graphK23] at hv'b
        · exfalso; rcases hv'234 with rfl | rfl | rfl <;> simp [graphK23] at hv'b
        · exfalso; rcases hv'234 with rfl | rfl | rfl <;> simp [graphK23] at hv'b
      rcases hb01 with rfl | rfl
      · left; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
      · right
        exact ⟨1, h1_leaf, by rcases hv'234 with rfl | rfl | rfl <;> decide,
          by rcases hw'234 with rfl | rfl | rfl <;> decide,
          List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)⟩

end SpanningTreeExtension

end Papers.arxiv_2502_09453
