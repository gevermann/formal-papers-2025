module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, Peter F. Stadler,
   "Forbidden configurations and dominating bicliques in undirected 2-quasi best match graphs",
   arXiv:2502.11791, https://arxiv.org/abs/2502.11791. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11791.ForbiddenSubgraphs
public import Papers.arxiv_2502_11791.SmallGraphs

/-!
# Structural Decomposition, Dominating Bicliques, and Consistent Orientations

Formalizes Section 4 (`\label{thm:connected-typeA}`–`\label{cor:consistent_orientation}`) together
with the connected-component reduction and topological-ordering equivalence of Korchmaros and
Stadler, *Forbidden configurations and dominating bicliques in undirected 2-quasi best match graphs*
(`arXiv:2502.11791`), under standard Lean axioms:

1. **Connected-component reduction (`isUnTwoQBMG_iff_connectedComponents`)**:
   a finite nonempty simple graph `G` is an `un2qBMG` iff every connected component of `G` is an
   `un2qBMG`.
2. **`K ⊕ S` decompositions and dominating bicliques in `(P_6, C_6)`-free bipartite graphs**:
   establishes Takaoka's Lemma 7 (`hasBicliqueStablePartition_of_connected_nontrivial_isBipartite`)
   directly: every finite, connected, nontrivial `(P_6, C_6)`-free bipartite graph `G` admits a
   partition `K ⊕ S` into a dominating biclique `K` and a stable set `S`. Specializes to the
   repaired Theorem 4.1, component-wise `K ⊕ S` structure, and
   both undirected and oriented `un2qBMG` realizations of `K`.
3. **Induced oriented biclique subdigraphs**:
   `IsTwoQBMG.induce_of_isBicliqueSet_of_isOriented` proves that every oriented induced biclique
   subdigraph of a `2qBMG` is an acyclic `2qBMG`.
4. **Consistent orientations and acyclic dominating bicliques**:
   proves that every consistent orientation `Γ` of any bi-transitive bipartite digraph `D` is
   acyclic (`isAcyclic_of_isConsistentOrientation_of_isBiTransitive_of_isBipartite`), proves the
   repaired Theorem 4.3 (`exists_isAcyclic_dominatingBiclique_of_isConsistentOrientation`) and
   topological ordering equivalence (`isAcyclic_iff_exists_topologicalOrdering`), proves the
   repaired Lemma 4.4 (`sameNeighbor_imp_of_hasDisjointSymmetricPairs`,
   `exists_isConsistentOrientation_of_hasDisjointSymmetricPairs`, and
   `exists_isConsistentOrientation_of_isOriented`) and Corollary 4.5, and verifies joint
   non-vacuity on concrete intended-domain `2qBMG`s (`p4QBMG 3`, `p5QBMG 5`, `c4QBMG 7`).

## Main declarations

- `isUnTwoQBMG_sum`, `isUnTwoQBMG_sigma`, `isUnTwoQBMG_iff_connectedComponents`
- `hasBicliqueStablePartition_of_connected_nontrivial_isBipartite`,
  `IsDominatingBiclique.of_hasBicliqueStablePartition_of_connected_nontrivial`,
  `IsBicliqueSet.isUnTwoQBMG_induce`
- `isUnTwoQBMG_hasBicliqueStablePartition_of_connected_nontrivial`,
  `IsTwoQBMG.hasBicliqueStablePartition_of_connected_nontrivial`,
  `IsUnTwoQBMG.forall_component_isKPlusSGraph`
- `IsTwoQBMG.induce_of_isBicliqueSet_of_isOriented`, `IsTwoQBMG.isAcyclic_induce_of_isOriented`
- `isAcyclic_of_isConsistentOrientation_of_isBiTransitive_of_isBipartite`,
  `exists_isAcyclic_dominatingBiclique_of_isConsistentOrientation`,
  `isAcyclic_iff_exists_topologicalOrdering`
- `sameNeighbor_imp_of_hasDisjointSymmetricPairs`,
  `isConsistentOrientation_iff_of_hasDisjointSymmetricPairs`,
  `exists_isConsistentOrientation_of_hasDisjointSymmetricPairs`,
  `exists_isConsistentOrientation_of_isOriented`,
  `exists_consistent_acyclic_dominatingBiclique_of_hasDisjointSymmetricPairs`
- `p5QBMG_five_intended_domain_witness`, `p4QBMG_three_intended_domain_witness`,
  `c4QBMG_seven_consistent_witness`

## Source correspondence

- `\label{sec:background}` (topological ordering equivalence):
  `isAcyclic_iff_exists_topologicalOrdering`.
- `\label{thm:connected-typeA}` (Section 4, L695–700): repaired with connectedness and
  nontriviality in `IsTwoQBMG.hasBicliqueStablePartition_of_connected_nontrivial`,
  `isUnTwoQBMG_hasBicliqueStablePartition_of_connected_nontrivial`, and
  `IsUnTwoQBMG.forall_component_isKPlusSGraph`, plus `IsBicliqueSet.isUnTwoQBMG_induce`.
- `\label{prop:delta_bmg}` (Section 4, L706–709):
  `IsTwoQBMG.induce_of_isBicliqueSet_of_isOriented` and `IsTwoQBMG.isAcyclic_induce_of_isOriented`.
- `\label{thm:odd-even}` (Section 4, L714–720): repaired proof via
  `isAcyclic_of_isConsistentOrientation_of_isBiTransitive_of_isBipartite` and repaired
  statement `exists_isAcyclic_dominatingBiclique_of_isConsistentOrientation`.
- `\label{lem:consistent_orientation}` (Section 4, L723–733): repaired in
  `sameNeighbor_imp_of_hasDisjointSymmetricPairs`,
  `isConsistentOrientation_iff_of_hasDisjointSymmetricPairs`,
  `exists_isConsistentOrientation_of_hasDisjointSymmetricPairs`, and
  `exists_isConsistentOrientation_of_isOriented`.
- `\label{cor:consistent_orientation}` (Section 4, L735–740): repaired in
  `exists_consistent_acyclic_dominatingBiclique_of_hasDisjointSymmetricPairs`.

## Formalization Notes

- Theorem 4.1, Theorem 4.3, and
  Corollary 4.5 require connectedness and at least one
  edge (`Nontrivial V` when connected): `K_2 ⊔ K_2` is a disconnected `2qBMG` with no isolated
  vertices that is not a `K ⊕ S` graph and has no dominating biclique, while the `1`-vertex graph
  `K_1` has no biclique `K`.
- The proof of Theorem 4.3 (L720) asserts that every orientation of a bi-transitive bipartite
  digraph is acyclic (`c4QBMG 9` has cyclic orientation `0 → 1 → 2 → 3 → 0`); acyclicity holds
  for every *consistent* orientation.
- Lemma 4.4 and Corollary 4.5 fail as stated without a
  non-collision hypothesis separating undirected twins from digraph non-twins (`D_4` on `Fin 4`
  and a `7`-vertex `2-BMG` satisfy `(*)` yet admit zero consistent orientations).
  Counterexamples and repairs are proved in `Papers.arxiv_2502_11791.Errata`.
-/

@[expose] public section

namespace Papers.arxiv_2502_11791

universe u

/-! ### 1. Disjoint Union and Connected-Component Reduction for `un2qBMG`s -/

section ConnectedComponentReduction

/-- Disjoint union of an indexed family of simple graphs `G i` on `Σ i, V i`. -/
def sigmaGraph {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Σ i, V i) where
  Adj x y := ∃ h : x.1 = y.1, (G x.1).Adj x.2 (h ▸ y.2)
  symm := ⟨by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨h, hab⟩
    dsimp only at h hab
    cases h
    exact ⟨rfl, (G i).adj_symm hab⟩⟩
  loopless := ⟨by
    rintro ⟨i, a⟩ ⟨_, haa⟩
    exact (G i).loopless.irrefl a haa⟩

/-- Adjacency characterization for `sigmaGraph`. -/
@[simp]
theorem sigmaGraph_adj {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {x y : Σ i, V i} :
    (sigmaGraph G).Adj x y ↔ ∃ h : x.1 = y.1, (G x.1).Adj x.2 (h ▸ y.2) := Iff.rfl

/-- Every connected component of an `un2qBMG` is an `un2qBMG`. -/
theorem IsUnTwoQBMG.component {V : Type u} {G : SimpleGraph V}
    (hG : IsUnTwoQBMG G) (c : G.ConnectedComponent) :
    IsUnTwoQBMG (G.induce c.supp) :=
  hG.induce c.nonempty_supp

/-- Disjoint union of two `un2qBMG`s is an `un2qBMG`. -/
theorem isUnTwoQBMG_sum {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : IsUnTwoQBMG G₁) (h₂ : IsUnTwoQBMG G₂) :
    IsUnTwoQBMG (G₁ ⊕g G₂) := by
  classical
  have : Finite V₁ := h₁.finite
  have : Nonempty V₁ := h₁.nonempty
  have : Finite V₂ := h₂.finite
  have : Nonempty V₂ := h₂.nonempty
  rcases h₁ with ⟨D₁, hD₁, rfl⟩
  rcases h₂ with ⟨D₂, hD₂, rfl⟩
  obtain ⟨hloop₁, hbip₁, hN1₁, hN2₁, hN3₁⟩ := isTwoQBMG_iff_loopless_bipartite.mp hD₁
  obtain ⟨hloop₂, hbip₂, hN1₂, hN2₂, hN3₂⟩ := isTwoQBMG_iff_loopless_bipartite.mp hD₂
  let D : Digraph (V₁ ⊕ V₂) :=
    ⟨fun x y ↦ match x, y with
      | .inl a, .inl b => D₁.Adj a b
      | .inr a, .inr b => D₂.Adj a b
      | _, _ => False⟩
  have hloop : D.IsLoopless := by
    rintro (a | a) h
    · exact hloop₁ a h
    · exact hloop₂ a h
  have htop :
      D.toSimpleGraphInclusive = D₁.toSimpleGraphInclusive ⊕g D₂.toSimpleGraphInclusive := by
    ext (a | a) (b | b) <;>
      simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D, SimpleGraph.sum_adj]
  have hbip : D.toSimpleGraphInclusive.IsBipartite := by
    rw [htop]
    obtain ⟨c₁⟩ := hbip₁
    obtain ⟨c₂⟩ := hbip₂
    refine ⟨SimpleGraph.Coloring.mk
      (fun x ↦ match x with | .inl a => c₁ a | .inr b => c₂ b) fun {x y} h ↦ ?_⟩
    rcases x with a | a <;> rcases y with b | b
    · exact c₁.valid h
    · simp at h
    · simp at h
    · exact c₂.valid h
  have hN1 : IsN1Free D := by
    have half : ∀ ⦃u v : V₁ ⊕ V₂⦄, u ≠ v → ¬ D.Adj u v → ¬ D.Adj v u →
        Disjoint (D.outNeighborSet v) (⋃ t ∈ D.outNeighborSet u, D.outNeighborSet t) := by
      intro u v huv_ne huv hvu
      rw [Set.disjoint_left]
      intro w hbw hw2
      simp only [Set.mem_iUnion, Digraph.mem_outNeighborSet_iff] at hw2
      obtain ⟨t, hut, htw⟩ := hw2
      rcases u with u₁ | u₂ <;> rcases v with v₁ | v₂ <;> rcases w with w₁ | w₂ <;>
        rcases t with t₁ | t₂
      · exact Set.disjoint_left.mp
          (hN1₁ (fun h ↦ huv_ne (congrArg Sum.inl h)) huv hvu).2
          hbw (Set.mem_iUnion₂.mpr ⟨t₁, hut, htw⟩)
      all_goals
        try exact hut.elim
        try exact htw.elim
        try exact hbw.elim
      exact Set.disjoint_left.mp
        (hN1₂ (fun h ↦ huv_ne (congrArg Sum.inr h)) huv hvu).2
        hbw (Set.mem_iUnion₂.mpr ⟨t₂, hut, htw⟩)
    intro u v huv_ne huv hvu
    exact ⟨half huv_ne.symm hvu huv, half huv_ne huv hvu⟩
  have hN2 : IsBiTransitive D := by
    rw [isBiTransitive_iff]
    rintro (u | u) (v | v) (w | w) (t | t) huv hvw hwt
    · exact hN2₁.adj_of_path3 huv hvw hwt
    all_goals
      try exact huv.elim
      try exact hvw.elim
      try exact hwt.elim
    exact hN2₂.adj_of_path3 huv hvw hwt
  have hN3 : HasNestedOutNeighbors D := by
    rintro (u | u) (v | v) huv_ne ⟨w | w, huw, hvw⟩
    · rcases hN3₁ (fun h ↦ huv_ne (congrArg Sum.inl h)) ⟨w, huw, hvw⟩ with hsub | hsub
      · exact .inl fun z hz ↦ match z with
          | .inl _ => hsub hz
          | .inr _ => hz.elim
      · exact .inr fun z hz ↦ match z with
          | .inl _ => hsub hz
          | .inr _ => hz.elim
    · exact huw.elim
    · exact hvw.elim
    · exact huw.elim
    · exact huw.elim
    · exact hvw.elim
    · exact huw.elim
    · rcases hN3₂ (fun h ↦ huv_ne (congrArg Sum.inr h)) ⟨w, huw, hvw⟩ with hsub | hsub
      · exact .inl fun z hz ↦ match z with
          | .inr _ => hsub hz
          | .inl _ => hz.elim
      · exact .inr fun z hz ↦ match z with
          | .inr _ => hsub hz
          | .inl _ => hz.elim
  refine ⟨D, isTwoQBMG_iff_loopless_bipartite.mpr ⟨hloop, hbip, hN1, hN2, hN3⟩, htop⟩

/-- Arbitrary finite nonempty disjoint union of `un2qBMG`s is an `un2qBMG`. -/
theorem isUnTwoQBMG_sigma {ι : Type*} [Finite ι] [Nonempty ι] {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, IsUnTwoQBMG (G i)) :
    IsUnTwoQBMG (sigmaGraph G) := by
  classical
  have : ∀ i, Finite (V i) := fun i ↦ (hG i).finite
  have : ∀ i, Nonempty (V i) := fun i ↦ (hG i).nonempty
  have : Finite (Σ i, V i) := inferInstance
  have : Nonempty (Σ i, V i) := ⟨⟨Classical.arbitrary ι, Classical.arbitrary _⟩⟩
  have hchoose : ∀ i, ∃ D : Digraph (V i), D.IsLoopless ∧ D.toSimpleGraphInclusive = G i ∧
      IsN1Free D ∧ IsBiTransitive D ∧ HasNestedOutNeighbors D := by
    intro i
    obtain ⟨_, D, hD⟩ := isUnTwoQBMG_iff_exists_digraph.mp (hG i)
    exact ⟨D, hD⟩
  let D_i : ∀ i, Digraph (V i) := fun i ↦ (hchoose i).choose
  have hD_i : ∀ i, (D_i i).IsLoopless ∧ (D_i i).toSimpleGraphInclusive = G i ∧
      IsN1Free (D_i i) ∧ IsBiTransitive (D_i i) ∧ HasNestedOutNeighbors (D_i i) :=
    fun i ↦ (hchoose i).choose_spec
  let D : Digraph (Σ i, V i) :=
    ⟨fun x y ↦ ∃ h : x.1 = y.1, (D_i x.1).Adj x.2 (h ▸ y.2)⟩
  have hloop : D.IsLoopless := by
    rintro ⟨i, x⟩ ⟨_, hxx⟩
    exact (hD_i i).1 x hxx
  have htop : D.toSimpleGraphInclusive = sigmaGraph G := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, sigmaGraph_adj, D]
    constructor
    · rintro ⟨hne, ⟨h, hxy⟩ | ⟨h, hyx⟩⟩
      · cases h
        refine ⟨rfl, ?_⟩
        rw [← (hD_i i).2.1]
        exact ⟨fun heq ↦ hne (congrArg (Sigma.mk i) heq), .inl hxy⟩
      · cases h
        refine ⟨rfl, ?_⟩
        rw [← (hD_i i).2.1]
        exact ⟨fun heq ↦ hne (congrArg (Sigma.mk i) heq), .inr hyx⟩
    · rintro ⟨h, hxy⟩
      cases h
      rw [← (hD_i i).2.1] at hxy
      rcases hxy with ⟨hne, h1 | h2⟩
      · exact ⟨fun heq ↦ hne (Sigma.mk.inj heq |>.2 |> eq_of_heq), .inl ⟨rfl, h1⟩⟩
      · exact ⟨fun heq ↦ hne (Sigma.mk.inj heq |>.2 |> eq_of_heq), .inr ⟨rfl, h2⟩⟩
  have hbip_i : ∀ i, (D_i i).toSimpleGraphInclusive.IsBipartite := fun i ↦ by
    rw [(hD_i i).2.1]
    exact (hG i).isBipartite
  let col_i : ∀ i, (D_i i).toSimpleGraphInclusive.Coloring (Fin 2) :=
    fun i ↦ (hbip_i i).some
  have hbip : D.toSimpleGraphInclusive.IsBipartite := by
    rw [htop]
    refine ⟨SimpleGraph.Coloring.mk (fun x ↦ col_i x.1 x.2) ?_⟩
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, hxy⟩
    dsimp only at h hxy ⊢
    cases h
    rw [← (hD_i i).2.1] at hxy
    exact (col_i i).valid hxy
  have hN1 : IsN1Free D := by
    have half : ∀ ⦃u v : Σ i, V i⦄, u ≠ v → ¬ D.Adj u v → ¬ D.Adj v u →
        Disjoint (D.outNeighborSet v) (⋃ t ∈ D.outNeighborSet u, D.outNeighborSet t) := by
      rintro ⟨i, u⟩ ⟨j, v⟩ huv_ne huv hvu
      rw [Set.disjoint_left]
      rintro ⟨k, w⟩ hbw hw2
      simp only [Set.mem_iUnion, Digraph.mem_outNeighborSet_iff] at hw2
      rcases hw2 with ⟨⟨l, t⟩, ⟨h1, hut⟩, ⟨h2, htw⟩⟩
      rcases hbw with ⟨h3, hvw⟩
      dsimp only [D] at h1 h2 h3 hut htw hvw
      cases h1; cases h2; cases h3
      have huv' : u ≠ v := fun h ↦ huv_ne (congrArg (Sigma.mk i) h)
      have hn1 : ¬ (D_i i).Adj u v := fun h ↦ huv ⟨rfl, h⟩
      have hn2 : ¬ (D_i i).Adj v u := fun h ↦ hvu ⟨rfl, h⟩
      exact Set.disjoint_left.mp ((hD_i i).2.2.1 huv' hn1 hn2).2 hvw
        (Set.mem_iUnion₂.mpr ⟨t, hut, htw⟩)
    intro u v huv_ne huv hvu
    exact ⟨half huv_ne.symm hvu huv, half huv_ne huv hvu⟩
  have hN2 : IsBiTransitive D := by
    rw [isBiTransitive_iff]
    rintro ⟨i, u⟩ ⟨j, v⟩ ⟨k, w⟩ ⟨l, t⟩ ⟨h1, huv⟩ ⟨h2, hvw⟩ ⟨h3, hwt⟩
    dsimp only [D] at h1 h2 h3 huv hvw hwt
    cases h1; cases h2; cases h3
    exact ⟨rfl, (hD_i i).2.2.2.1.adj_of_path3 huv hvw hwt⟩
  have hN3 : HasNestedOutNeighbors D := by
    rintro ⟨i, u⟩ ⟨j, v⟩ huv_ne ⟨⟨k, w⟩, ⟨h1, huw⟩, ⟨h2, hvw⟩⟩
    dsimp only [D] at h1 h2 huw hvw
    cases h1; cases h2
    have huv' : u ≠ v := fun h ↦ huv_ne (congrArg (Sigma.mk i) h)
    rcases (hD_i i).2.2.2.2 huv' ⟨w, huw, hvw⟩ with hsub | hsub
    · exact .inl fun ⟨l, z⟩ ⟨h3, huz⟩ ↦ by
        dsimp only [D] at h3 huz
        cases h3
        exact ⟨rfl, hsub huz⟩
    · exact .inr fun ⟨l, z⟩ ⟨h3, hvz⟩ ↦ by
        dsimp only [D] at h3 hvz
        cases h3
        exact ⟨rfl, hsub hvz⟩
  exact ⟨D, isTwoQBMG_iff_loopless_bipartite.mpr ⟨hloop, hbip, hN1, hN2, hN3⟩, htop⟩

/-- A finite nonempty graph `G` is an `un2qBMG` iff each of its connected components is an
`un2qBMG`. -/
theorem isUnTwoQBMG_iff_connectedComponents {V : Type u} [Finite V] [Nonempty V]
    {G : SimpleGraph V} :
    IsUnTwoQBMG G ↔ ∀ c : G.ConnectedComponent, IsUnTwoQBMG (G.induce c.supp) := by
  refine ⟨fun hG c ↦ hG.component c, fun hc ↦ ?_⟩
  have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk (Classical.arbitrary V)⟩
  have : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk fun c ↦ ⟨c.out, c.out_eq⟩
  have hsig : IsUnTwoQBMG (sigmaGraph fun c : G.ConnectedComponent ↦ G.induce c.supp) :=
    isUnTwoQBMG_sigma hc
  let e : (Σ c : G.ConnectedComponent, c.supp) ≃ V :=
    { toFun := fun x ↦ x.2.1
      invFun := fun v ↦ ⟨G.connectedComponentMk v, v, rfl⟩
      left_inv := by
        rintro ⟨c, v, hv⟩
        change (⟨G.connectedComponentMk v, v, rfl⟩ : Σ c : G.ConnectedComponent, c.supp) =
          ⟨c, v, hv⟩
        have hce : G.connectedComponentMk v = c := hv
        subst hce
        rfl
      right_inv := fun _ ↦ rfl }
  let iso : sigmaGraph (fun c : G.ConnectedComponent ↦ G.induce c.supp) ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        rintro ⟨c₁, x, hx⟩ ⟨c₂, y, hy⟩
        constructor
        · intro hxy
          have hc : c₁ = c₂ := by
            have hx' : G.connectedComponentMk x = c₁ := hx
            have hy' : G.connectedComponentMk y = c₂ := hy
            rw [← hx', ← hy']
            exact SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable
          subst hc
          exact ⟨rfl, hxy⟩
        · rintro ⟨h, hxy⟩
          dsimp only at h hxy
          cases h
          exact hxy }
  exact hsig.of_iso iso

end ConnectedComponentReduction

/-! ### 2. `K ⊕ S` Decompositions and Dominating Bicliques (Takaoka Lemma 7 & Theorem 4.1) -/

section TakaokaAndTheorem41

private def IsBipBiclique {V : Type*} (G : SimpleGraph V) (c : V → Bool)
    (A B : Finset V) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ (∀ a ∈ A, c a = false) ∧ (∀ b ∈ B, c b = true) ∧
    ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

private noncomputable def uncovCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) : ℕ := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
    G.Adj p.1 p.2 ∧ p.1 ∉ A ∪ B ∧ p.2 ∉ A ∪ B).card

private lemma uncovCount_lt_of_covers {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B A' B' : Finset V} {x y : V}
    (hsub : ∀ u v : V, G.Adj u v → u ∉ A' ∪ B' → v ∉ A' ∪ B' → u ∉ A ∪ B ∧ v ∉ A ∪ B)
    (hxy : G.Adj x y) (hx : x ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (hxy' : ¬ (x ∉ A' ∪ B' ∧ y ∉ A' ∪ B')) :
    uncovCount G A' B' < uncovCount G A B := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, hsub p.1 p.2 hp.1 hp.2.1 hp.2.2⟩
  · refine ⟨(x, y), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hxy, hx, hy⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, not_and]
      intro _; exact fun hx' hy' ↦ hxy' ⟨hx', hy'⟩

private lemma exists_uncovered_edge_near {V : Type*} {G : SimpleGraph V} {K : Set V}
    {k u : V} (hk : k ∈ K) (hu : u ∉ K) (hu_edge : ∃ v ∉ K, G.Adj u v) (p : G.Walk k u) :
    ∃ k' ∈ K, ∃ s₁ ∉ K, ∃ s₂ ∉ K, G.Adj k' s₁ ∧ G.Adj s₁ s₂ := by
  have aux : ∀ n : ℕ, ∀ k : V, k ∈ K → ∀ p : G.Walk k u, p.length = n →
      ∃ k' ∈ K, ∃ s₁ ∉ K, ∃ s₂ ∉ K, G.Adj k' s₁ ∧ G.Adj s₁ s₂ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro k hk p hp
      cases p with
      | nil => exact absurd hk hu
      | @cons _ w _ hadj q =>
        by_cases hw : w ∈ K
        · exact ih q.length (by rw [← hp]; exact Nat.lt_succ_self _) w hw q rfl
        · cases q with
          | nil =>
            obtain ⟨v, hv, hwv⟩ := hu_edge
            exact ⟨k, hk, u, hw, v, hv, hadj, hwv⟩
          | @cons _ z _ hadj₂ q' =>
            by_cases hz : z ∈ K
            · exact ih q'.length (by rw [← hp]; simp only [SimpleGraph.Walk.length_cons]; omega)
                z hz q' rfl
            · exact ⟨k, hk, w, hw, z, hz, hadj, hadj₂⟩
  exact aux p.length k hk p rfl

private lemma not_adj_of_eq_color {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) {u v : V} (h : c u = c v) : ¬ G.Adj u v :=
  fun huv ↦ hc huv h

private def vec6 {α : Type*} (a b c d e f : α) : Fin 6 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f

private lemma vec6_injective {V : Type*} {c : V → Bool} {x' a₀ x b₀ b₁ y : V}
    (hx'c : c x' = false) (ha₀c : c a₀ = false) (hxc : c x = false)
    (hb₀c : c b₀ = true) (hb₁c : c b₁ = true) (hyc : c y = true)
    (hx'a : x' ≠ a₀) (hx'x : x' ≠ x) (hax : a₀ ≠ x)
    (hb₀₁ : b₀ ≠ b₁) (hb₀y : b₀ ≠ y) (hb₁y : b₁ ≠ y) :
    Function.Injective (vec6 x' b₀ a₀ b₁ x y) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp [vec6] at hij
  all_goals first
    | rfl
    | exact absurd hij hx'a
    | exact absurd hij hx'x
    | exact absurd hij hax
    | exact absurd hij hb₀₁
    | exact absurd hij hb₀y
    | exact absurd hij hb₁y
    | exact absurd hij.symm hx'a
    | exact absurd hij.symm hx'x
    | exact absurd hij.symm hax
    | exact absurd hij.symm hb₀₁
    | exact absurd hij.symm hb₀y
    | exact absurd hij.symm hb₁y
    | exact absurd (congrArg c hij) (by simp [hx'c, ha₀c, hxc, hb₀c, hb₁c, hyc])

private lemma false_of_six_cycle_or_path {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v)
    (hP6 : IsPathFree G 6) (hC6 : IsCycleFree G 6)
    {x' b₀ a₀ b₁ x y : V}
    (hx'c : c x' = false) (ha₀c : c a₀ = false) (hxc : c x = false)
    (hb₀c : c b₀ = true) (hb₁c : c b₁ = true) (hyc : c y = true)
    (hx'a : x' ≠ a₀) (hx'x : x' ≠ x) (hax : a₀ ≠ x)
    (hb₀₁ : b₀ ≠ b₁) (hb₀y : b₀ ≠ y) (hb₁y : b₁ ≠ y)
    (hx'b₀ : G.Adj x' b₀) (ha₀b₀ : G.Adj a₀ b₀) (ha₀b₁ : G.Adj a₀ b₁)
    (hxb₁ : G.Adj x b₁) (hxy : G.Adj x y)
    (hnxb₀ : ¬ G.Adj x b₀) (hna₀y : ¬ G.Adj a₀ y) (hnx'b₁ : ¬ G.Adj x' b₁) :
    False := by
  have hinj := vec6_injective hx'c ha₀c hxc hb₀c hb₁c hyc hx'a hx'x hax hb₀₁ hb₀y hb₁y
  have noX : ∀ u v : V, c u = false → c v = false → ¬ G.Adj u v :=
    fun u v hu hv hadj ↦ hc hadj (hu.trans hv.symm)
  have noY : ∀ u v : V, c u = true → c v = true → ¬ G.Adj u v :=
    fun u v hu hv hadj ↦ hc hadj (hu.trans hv.symm)
  by_cases hx'y : G.Adj x' y
  · refine hC6.false ⟨⟨vec6 x' b₀ a₀ b₁ x y, hinj⟩, fun {i j} ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> dsimp [vec6]
    all_goals first
      | exact iff_of_true hx'b₀ (by decide)
      | exact iff_of_true hx'b₀.symm (by decide)
      | exact iff_of_true ha₀b₀ (by decide)
      | exact iff_of_true ha₀b₀.symm (by decide)
      | exact iff_of_true ha₀b₁ (by decide)
      | exact iff_of_true ha₀b₁.symm (by decide)
      | exact iff_of_true hxb₁ (by decide)
      | exact iff_of_true hxb₁.symm (by decide)
      | exact iff_of_true hxy (by decide)
      | exact iff_of_true hxy.symm (by decide)
      | exact iff_of_true hx'y (by decide)
      | exact iff_of_true hx'y.symm (by decide)
      | exact iff_of_false hnxb₀ (by decide)
      | exact iff_of_false (fun h ↦ hnxb₀ h.symm) (by decide)
      | exact iff_of_false hna₀y (by decide)
      | exact iff_of_false (fun h ↦ hna₀y h.symm) (by decide)
      | exact iff_of_false hnx'b₁ (by decide)
      | exact iff_of_false (fun h ↦ hnx'b₁ h.symm) (by decide)
      | exact iff_of_false (noX _ _ (by assumption) (by assumption)) (by decide)
      | exact iff_of_false (noY _ _ (by assumption) (by assumption)) (by decide)
  · refine hP6.false ⟨⟨vec6 x' b₀ a₀ b₁ x y, hinj⟩, fun {i j} ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> dsimp [vec6]
    all_goals first
      | exact iff_of_true hx'b₀ (by decide)
      | exact iff_of_true hx'b₀.symm (by decide)
      | exact iff_of_true ha₀b₀ (by decide)
      | exact iff_of_true ha₀b₀.symm (by decide)
      | exact iff_of_true ha₀b₁ (by decide)
      | exact iff_of_true ha₀b₁.symm (by decide)
      | exact iff_of_true hxb₁ (by decide)
      | exact iff_of_true hxb₁.symm (by decide)
      | exact iff_of_true hxy (by decide)
      | exact iff_of_true hxy.symm (by decide)
      | exact iff_of_false hx'y (by decide)
      | exact iff_of_false (fun h ↦ hx'y h.symm) (by decide)
      | exact iff_of_false hnxb₀ (by decide)
      | exact iff_of_false (fun h ↦ hnxb₀ h.symm) (by decide)
      | exact iff_of_false hna₀y (by decide)
      | exact iff_of_false (fun h ↦ hna₀y h.symm) (by decide)
      | exact iff_of_false hnx'b₁ (by decide)
      | exact iff_of_false (fun h ↦ hnx'b₁ h.symm) (by decide)
      | exact iff_of_false (noX _ _ (by assumption) (by assumption)) (by decide)
      | exact iff_of_false (noY _ _ (by assumption) (by assumption)) (by decide)

private lemma not_min_uncov_step {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : V → Bool} (hc : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v)
    (hP6 : IsPathFree G 6) (hC6 : IsCycleFree G 6)
    {A B : Finset V} (hAB : IsBipBiclique G c A B)
    (hmin : ∀ A' B' : Finset V, IsBipBiclique G c A' B' → uncovCount G A B ≤ uncovCount G A' B')
    {x y b₁ : V} (hx : x ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (hxc : c x = false) (hyc : c y = true) (hxy : G.Adj x y)
    (hb₁ : b₁ ∈ B) (hxb₁ : G.Adj x b₁) : False := by
  classical
  rcases hAB with ⟨hAne, hBne, hAc, hBc, hABadj⟩
  have hnot_all_A : ¬ ∀ a ∈ A, G.Adj a y := by
    intro hall
    have hAB' : IsBipBiclique G c A (insert y B) := by
      refine ⟨hAne, Finset.insert_nonempty y B, hAc, fun b hb ↦ ?_, fun a ha b hb ↦ ?_⟩
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact hyc
        · exact hBc b hb'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact hall a ha
        · exact hABadj a ha b hb'
    have hlt := uncovCount_lt_of_covers (A := A) (B := B) (A' := A) (B' := insert y B)
      (fun u v _ hu hv ↦ ⟨fun h ↦ hu (by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h2)),
        fun h ↦ hv (by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h2))⟩)
      hxy hx hy (fun h ↦ h.2 (Finset.mem_union_right _ (Finset.mem_insert_self y B)))
    exact (Nat.not_lt_of_ge (hmin A (insert y B) hAB')) hlt
  push Not at hnot_all_A
  obtain ⟨a₀, ha₀, hna₀y⟩ := hnot_all_A
  have hnot_all_B : ¬ ∀ b ∈ B, G.Adj x b := by
    intro hall
    have hAB' : IsBipBiclique G c (insert x A) B := by
      refine ⟨Finset.insert_nonempty x A, hBne, fun a ha ↦ ?_, hBc, fun a ha b hb ↦ ?_⟩
      · rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hxc
        · exact hAc a ha'
      · rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hall b hb
        · exact hABadj a ha' b hb
    have hlt := uncovCount_lt_of_covers (A := A) (B := B) (A' := insert x A) (B' := B)
      (fun u v _ hu hv ↦ ⟨fun h ↦ hu (by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h1)
        · exact Finset.mem_union_right _ h2),
        fun h ↦ hv (by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h1)
        · exact Finset.mem_union_right _ h2)⟩)
      hxy hx hy (fun h ↦ h.1 (Finset.mem_union_left _ (Finset.mem_insert_self x A)))
    exact (Nat.not_lt_of_ge (hmin (insert x A) B hAB')) hlt
  push Not at hnot_all_B
  obtain ⟨b₀, hb₀, hnxb₀⟩ := hnot_all_B
  let extraX : Finset V :=
    Finset.univ.filter fun x' ↦ c x' = false ∧ x' ∉ A ∧ ∃ b ∈ B, ¬ G.Adj x b ∧ G.Adj x' b
  have hextra_adj : ∀ x' ∈ extraX, ∀ b ∈ B, G.Adj x b → G.Adj x' b := by
    intro x' hx' b hb hxb
    simp only [extraX, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    rcases hx' with ⟨hx'c, hx'nA, b₀', hb₀', hnxb₀', hx'b₀'⟩
    by_contra hnx'b
    have hx'a : x' ≠ a₀ := fun h ↦ hx'nA (h ▸ ha₀)
    have hx'x : x' ≠ x := fun h ↦ hnxb₀' (h ▸ hx'b₀')
    have hax : a₀ ≠ x := fun h ↦ hx (Finset.mem_union_left _ (h ▸ ha₀))
    have hb₀b : b₀' ≠ b := fun h ↦ hnxb₀' (h ▸ hxb)
    have hb₀y : b₀' ≠ y := fun h ↦ hy (Finset.mem_union_right _ (h ▸ hb₀'))
    have hby : b ≠ y := fun h ↦ hy (Finset.mem_union_right _ (h ▸ hb))
    exact false_of_six_cycle_or_path hc hP6 hC6 hx'c (hAc a₀ ha₀) hxc (hBc b₀' hb₀')
      (hBc b hb) hyc hx'a hx'x hax hb₀b hb₀y hby hx'b₀' (hABadj a₀ ha₀ b₀' hb₀')
      (hABadj a₀ ha₀ b hb) hxb hxy hnxb₀' hna₀y hnx'b
  let A' : Finset V := insert x (A ∪ extraX)
  let B' : Finset V := B.filter fun b ↦ G.Adj x b
  have hAB' : IsBipBiclique G c A' B' := by
    refine ⟨Finset.insert_nonempty x _, ⟨b₁, Finset.mem_filter.mpr ⟨hb₁, hxb₁⟩⟩,
      fun a ha ↦ ?_, fun b hb ↦ hBc b (Finset.mem_filter.mp hb).1, fun a ha b hb ↦ ?_⟩
    · rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hxc
      · rcases Finset.mem_union.mp ha' with haA | haE
        · exact hAc a haA
        · exact (Finset.mem_filter.mp haE).2.1
    · obtain ⟨hbB, hxb⟩ := Finset.mem_filter.mp hb
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hxb
      · rcases Finset.mem_union.mp ha' with haA | haE
        · exact hABadj a haA b hbB
        · exact hextra_adj a haE b hbB hxb
  have hsub : ∀ u v : V, G.Adj u v → u ∉ A' ∪ B' → v ∉ A' ∪ B' → u ∉ A ∪ B ∧ v ∉ A ∪ B := by
    intro u v huv hu' hv'
    have aux : ∀ w z : V, G.Adj w z → w ∉ A' ∪ B' → z ∉ A' ∪ B' → w ∉ A ∪ B := by
      intro w z hwz hw' hz' hwK
      rcases Finset.mem_union.mp hwK with hwA | hwB
      · exact hw' (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hwA)))
      · by_cases hxw : G.Adj x w
        · exact hw' (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwB, hxw⟩))
        · have hwc : c w = true := hBc w hwB
          have hzc : c z = false :=
            Bool.eq_false_of_not_eq_true fun h ↦ hc hwz (hwc.trans h.symm)
          by_cases hzA : z ∈ A
          · exact hz' (Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_union_left _ hzA)))
          · exact hz' (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzc, hzA, w, hwB, hxw, hwz.symm⟩))))
    exact ⟨aux u v huv hu' hv', aux v u huv.symm hv' hu'⟩
  have hlt := uncovCount_lt_of_covers hsub hxy hx hy
    (fun h ↦ h.1 (Finset.mem_union_left _ (Finset.mem_insert_self x _)))
  exact (Nat.not_lt_of_ge (hmin A' B' hAB')) hlt

/-- Every finite, connected, nontrivial `(P_6, C_6)`-free bipartite graph `G` admits a partition
`K ⊕ S` (`HasBicliqueStablePartition G K S`) into a biclique `K` and a stable set `S`. -/
theorem hasBicliqueStablePartition_of_connected_nontrivial_isBipartite
    {V : Type u} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite)
    (hP6 : IsPathFree G 6) (hC6 : IsCycleFree G 6) :
    ∃ K S : Set V, HasBicliqueStablePartition G K S := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨col⟩ := hbip
  let c : V → Bool := fun v ↦ decide (col v = 0)
  have hc : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
    intro u v huv heq
    have hval := col.valid huv
    have hu : col u = 0 ∨ col u = 1 := by omega
    have hv : col v = 0 ∨ col v = 1 := by omega
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp_all [c]
  obtain ⟨u₀, v₀, hne₀⟩ := exists_pair_ne V
  obtain ⟨p₀⟩ := hconn u₀ v₀
  have hex_edge : ∃ a b : V, G.Adj a b := by
    cases p₀ with
    | nil => exact absurd rfl hne₀
    | @cons _ w _ hadj _ => exact ⟨u₀, w, hadj⟩
  obtain ⟨a₀, b₀, hab₀⟩ := hex_edge
  have hex_bip : ∃ p : Finset V × Finset V, IsBipBiclique G c p.1 p.2 := by
    rcases Bool.eq_false_or_eq_true (c a₀) with ha | ha
    · have hb : c b₀ = false := Bool.eq_false_of_not_eq_true fun h ↦ hc hab₀ (ha.trans h.symm)
      exact ⟨({b₀}, {a₀}), Finset.singleton_nonempty b₀, Finset.singleton_nonempty a₀,
        fun a ha' ↦ (Finset.mem_singleton.mp ha') ▸ hb,
        fun b hb' ↦ (Finset.mem_singleton.mp hb') ▸ ha,
        fun a ha' b hb' ↦
          (Finset.mem_singleton.mp ha') ▸ (Finset.mem_singleton.mp hb') ▸ hab₀.symm⟩
    · have hb : c b₀ = true := Bool.eq_true_of_not_eq_false fun h ↦ hc hab₀ (ha.trans h.symm)
      exact ⟨({a₀}, {b₀}), Finset.singleton_nonempty a₀, Finset.singleton_nonempty b₀,
        fun a ha' ↦ (Finset.mem_singleton.mp ha') ▸ ha,
        fun b hb' ↦ (Finset.mem_singleton.mp hb') ▸ hb,
        fun a ha' b hb' ↦ (Finset.mem_singleton.mp ha') ▸ (Finset.mem_singleton.mp hb') ▸ hab₀⟩
  let validPairs : Finset (Finset V × Finset V) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ IsBipBiclique G c p.1 p.2
  have hvalid_ne : validPairs.Nonempty := by
    obtain ⟨⟨A₀, B₀⟩, hAB₀⟩ := hex_bip
    exact ⟨(A₀, B₀), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_univ A₀, Finset.mem_univ B₀⟩, hAB₀⟩⟩
  obtain ⟨⟨A, B⟩, hmem, hmin⟩ :=
    validPairs.exists_min_image (fun p ↦ uncovCount G p.1 p.2) hvalid_ne
  have hAB : IsBipBiclique G c A B := (Finset.mem_filter.mp hmem).2
  have hmin' : ∀ A' B' : Finset V, IsBipBiclique G c A' B' →
      uncovCount G A B ≤ uncovCount G A' B' := fun A' B' hAB' ↦
    hmin (A', B') (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_univ A', Finset.mem_univ B'⟩, hAB'⟩)
  have hzero : uncovCount G A B = 0 := by
    by_contra hpos
    have hne : ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
        G.Adj p.1 p.2 ∧ p.1 ∉ A ∪ B ∧ p.2 ∉ A ∪ B).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
    obtain ⟨⟨u, v⟩, huv_mem⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at huv_mem
    obtain ⟨huv, hu, hv⟩ := huv_mem
    obtain ⟨k₀, hk₀⟩ := hAB.1
    obtain ⟨pk⟩ := hconn k₀ u
    obtain ⟨k, hkK, s₁, hs₁, s₂, hs₂, hks₁, hs₁₂⟩ :=
      exists_uncovered_edge_near (K := (A ∪ B : Finset V))
        (Finset.mem_coe.mpr (Finset.mem_union_left _ hk₀))
        (fun h ↦ hu (Finset.mem_coe.mp h)) ⟨v, fun h ↦ hv (Finset.mem_coe.mp h), huv⟩ pk
    have hkK' : k ∈ A ∪ B := Finset.mem_coe.mp hkK
    have hs₁' : s₁ ∉ A ∪ B := fun h ↦ hs₁ (Finset.mem_coe.mpr h)
    have hs₂' : s₂ ∉ A ∪ B := fun h ↦ hs₂ (Finset.mem_coe.mpr h)
    rcases Finset.mem_union.mp hkK' with hkA | hkB
    · let c' : V → Bool := fun z ↦ !(c z)
      have hc' : ∀ ⦃u v : V⦄, G.Adj u v → c' u ≠ c' v :=
        fun u v hadj heq ↦ hc hadj (by cases cu : c u <;> cases cv : c v <;> simp_all [c'])
      have hBA : IsBipBiclique G c' B A :=
        ⟨hAB.2.1, hAB.1, fun b hb ↦ by simp [c', hAB.2.2.2.1 b hb],
          fun a ha ↦ by simp [c', hAB.2.2.1 a ha], fun b hb a ha ↦ (hAB.2.2.2.2 a ha b hb).symm⟩
      have hmin_flip : ∀ B' A' : Finset V, IsBipBiclique G c' B' A' →
          uncovCount G B A ≤ uncovCount G B' A' := by
        intro B' A' hBA'
        have hAB' : IsBipBiclique G c A' B' :=
          ⟨hBA'.2.1, hBA'.1, fun a ha ↦ by
            have ha' := hBA'.2.2.2.1 a ha; cases ca : c a <;> simp_all [c'],
            fun b hb ↦ by
            have hb' := hBA'.2.2.1 b hb; cases cb : c b <;> simp_all [c'],
            fun a ha b hb ↦ (hBA'.2.2.2.2 b hb a ha).symm⟩
        have h1 := hmin' A' B' hAB'
        have heq1 : uncovCount G B A = uncovCount G A B := by
          simp only [uncovCount, Finset.union_comm]
        have heq2 : uncovCount G B' A' = uncovCount G A' B' := by
          simp only [uncovCount, Finset.union_comm]
        omega
      have hs₁c : c' s₁ = false := by
        have hne := hc hks₁
        have hkc := hAB.2.2.1 k hkA
        cases hcs : c s₁ <;> simp_all [c']
      have hs₂c : c' s₂ = true := by
        have hne := hc hs₁₂
        simp only [c', Bool.not_eq_false'] at hs₁c
        cases hcs : c s₂ <;> simp_all [c']
      exact not_min_uncov_step hc' hP6 hC6 hBA hmin_flip
        (by simpa [Finset.union_comm] using hs₁')
        (by simpa [Finset.union_comm] using hs₂') hs₁c hs₂c hs₁₂ hkA hks₁.symm
    · have hs₁c : c s₁ = false := by
        have hne := hc hks₁
        have hkc := hAB.2.2.2.1 k hkB
        cases hcs : c s₁ <;> simp_all
      have hs₂c : c s₂ = true := by
        have hne := hc hs₁₂
        cases hcs : c s₂ <;> simp_all
      exact not_min_uncov_step hc hP6 hC6 hAB hmin' hs₁' hs₂' hs₁c hs₂c hs₁₂ hkB hks₁.symm
  refine ⟨((A ∪ B : Finset V) : Set V), (((A ∪ B : Finset V)ᶜ : Finset V) : Set V), ?_⟩
  rw [hasBicliqueStablePartition_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_coe]; exact disjoint_compl_right
  · rw [← Finset.coe_union, Finset.union_compl, Finset.coe_univ]
  · rw [isBicliqueSet_iff]
    refine ⟨(A : Set V), (B : Set V), hAB.1, hAB.2.1, ?_, ?_, fun x hx y hy ↦ ?_⟩
    · rw [Set.disjoint_left]
      intro v hvA hvB
      have h1 := hAB.2.2.1 v hvA
      have h2 := hAB.2.2.2.1 v hvB
      simp [h1] at h2
    · norm_cast
    · rw [Finset.coe_union, Set.mem_union] at hx hy
      constructor
      · intro hxy
        rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
        · exact absurd (hc hxy) (by simp [hAB.2.2.1 x hxA, hAB.2.2.1 y hyA])
        · exact .inl ⟨hxA, hyB⟩
        · exact .inr ⟨hxB, hyA⟩
        · exact absurd (hc hxy) (by simp [hAB.2.2.2.1 x hxB, hAB.2.2.2.1 y hyB])
      · rintro (⟨hxA, hyB⟩ | ⟨hxB, hyA⟩)
        · exact hAB.2.2.2.2 x hxA y hyB
        · exact (hAB.2.2.2.2 y hyA x hxB).symm
  · intro u hu v hv _ huv
    have hu' : u ∉ A ∪ B := Finset.mem_compl.mp hu
    have hv' : v ∉ A ∪ B := Finset.mem_compl.mp hv
    have hcard : 0 < uncovCount G A B := Finset.card_pos.mpr ⟨(u, v), by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨huv, hu', hv'⟩⟩
    omega

/-- In any connected nontrivial graph `G`, any `K ⊕ S` partition automatically makes `K` a
dominating biclique (`IsDominatingBiclique G K`). -/
theorem IsDominatingBiclique.of_hasBicliqueStablePartition_of_connected_nontrivial
    {V : Type*} [Nontrivial V] {G : SimpleGraph V} {K S : Set V}
    (hconn : G.Connected) (hKS : HasBicliqueStablePartition G K S) :
    IsDominatingBiclique G K := by
  rw [hasBicliqueStablePartition_iff] at hKS
  rcases hKS with ⟨hdisj, huniv, hK, hS⟩
  refine ⟨hK, fun u hu ↦ ?_⟩
  have huS : u ∈ S := (huniv ▸ Set.mem_univ u).resolve_left hu
  obtain ⟨v, hv_ne⟩ := exists_ne u
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact absurd rfl hv_ne
  | @cons _ w _ hadj _ =>
    have hw_not_S : w ∉ S := fun hwS ↦ hS huS hwS (hconn.nonempty.elim fun _ ↦ hadj.ne) hadj
    have hwK : w ∈ K := (huniv ▸ Set.mem_univ w).resolve_right hw_not_S
    exact ⟨w, hwK, hadj⟩

/-- Every finite, connected, nontrivial `(P_6, C_6)`-free bipartite graph has a partition into a
dominating biclique `K` and a stable set `S`. -/
theorem hasBicliqueStablePartition_dominating_of_isPathFree_six_of_isCycleFree_six
    {V : Type u} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite)
    (hP6 : IsPathFree G 6) (hC6 : IsCycleFree G 6) :
    ∃ K S : Set V, HasBicliqueStablePartition G K S ∧ IsDominatingBiclique G K := by
  obtain ⟨K, S, hKS⟩ :=
    hasBicliqueStablePartition_of_connected_nontrivial_isBipartite hconn hbip hP6 hC6
  exact ⟨K, S, hKS,
    IsDominatingBiclique.of_hasBicliqueStablePartition_of_connected_nontrivial hconn hKS⟩

/-- Every biclique set `K` in a finite graph `G` induces an `un2qBMG`. -/
theorem IsBicliqueSet.isUnTwoQBMG_induce {V : Type u} [Finite V] {G : SimpleGraph V}
    {K : Set V} (hK : IsBicliqueSet G K) : IsUnTwoQBMG (G.induce K) := by
  classical
  have : Finite K := Subtype.finite
  have : Nonempty K := hK.nonempty.to_subtype
  rcases hK with ⟨A, B, -, -, hdisj, hunion, hadj⟩
  let σ : K → Bool := fun x ↦ decide (x.1 ∈ A)
  let D : Digraph K := ⟨fun x y ↦ x.1 ∈ A ∧ y.1 ∈ B⟩
  have hσ : IsProperTwoColoring D σ := by
    intro x y ⟨hxA, hyB⟩ heq
    have hyA : y.1 ∉ A := Set.disjoint_right.mp hdisj hyB
    simp [σ, hxA, hyA] at heq
  have hN1 : IsN1Free D := by
    intro x y _ hxy hyx
    have hdisj1 : Disjoint (D.outNeighborSet x) (⋃ t ∈ D.outNeighborSet y, D.outNeighborSet t) := by
      rw [Set.disjoint_left]
      intro w _ hw2
      simp only [Set.mem_iUnion, Digraph.mem_outNeighborSet_iff] at hw2
      obtain ⟨t, hyt, htw⟩ := hw2
      exact Set.disjoint_left.mp hdisj htw.1 hyt.2
    have hdisj2 : Disjoint (D.outNeighborSet y) (⋃ t ∈ D.outNeighborSet x, D.outNeighborSet t) := by
      rw [Set.disjoint_left]
      intro w _ hw2
      simp only [Set.mem_iUnion, Digraph.mem_outNeighborSet_iff] at hw2
      obtain ⟨t, hxt, htw⟩ := hw2
      exact Set.disjoint_left.mp hdisj htw.1 hxt.2
    exact ⟨hdisj1, hdisj2⟩
  have hN2 : IsBiTransitive D := by
    rw [isBiTransitive_iff]
    intro x y z w hxy hyz _
    exact (Set.disjoint_left.mp hdisj hyz.1 hxy.2).elim
  have hN3 : HasNestedOutNeighbors D := by
    intro x y _ ⟨w, hxw, hyw⟩
    exact .inl fun z hxz ↦ ⟨hyw.1, hxz.2⟩
  have htop : D.toSimpleGraphInclusive = G.induce K := by
    ext x y
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.induce_adj, D]
    rw [hadj x.1 x.2 y.1 y.2]
    constructor
    · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h2, h1⟩
    · intro h
      refine ⟨fun heq ↦ ?_, ?_⟩
      · subst heq
        rcases h with ⟨hyA, hyB⟩ | ⟨hyB, hyA⟩ <;> exact Set.disjoint_left.mp hdisj hyA hyB
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨h1, h2⟩
        · exact .inr ⟨h2, h1⟩
  exact ⟨D, isTwoQBMG_iff.mpr ⟨⟨σ, hσ⟩, hN1, hN2, hN3⟩, htop⟩

end TakaokaAndTheorem41

/-! ### 3. Section 4 Theorems, Repairs, and Topological Ordering -/

section SectionFour

/-- Topological ordering characterization: a finite digraph `D` is acyclic iff its vertices admit
a bijection `σ : V ≃ Fin (Fintype.card V)` along which every arc is strictly increasing. -/
theorem isAcyclic_iff_exists_topologicalOrdering {V : Type*} [Fintype V] {D : Digraph V} :
    D.IsAcyclic ↔ ∃ σ : V ≃ Fin (Fintype.card V), ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v :=
  Digraph.isAcyclic_iff_exists_equiv_fin

/-- Every connected `2qBMG` on a nontrivial vertex set has an inclusive underlying simple graph
admitting a `K ⊕ S` partition where `K` is a dominating biclique (and itself an `un2qBMG`) and
`S` is a stable set. -/
theorem IsTwoQBMG.hasBicliqueStablePartition_of_connected_nontrivial
    {V : Type u} [Nontrivial V] {D : Digraph V} (hD : IsTwoQBMG D)
    (hconn : D.toSimpleGraphInclusive.Connected) :
    ∃ K S : Set V,
      HasBicliqueStablePartition D.toSimpleGraphInclusive K S ∧
        IsDominatingBiclique D.toSimpleGraphInclusive K ∧
        IsKPlusSGraph D.toSimpleGraphInclusive ∧
        IsUnTwoQBMG (D.toSimpleGraphInclusive.induce K) := by
  have : Finite V := hD.finite
  have hG : IsUnTwoQBMG D.toSimpleGraphInclusive := ⟨D, hD, rfl⟩
  obtain ⟨K, S, hKS, hdom⟩ :=
    hasBicliqueStablePartition_dominating_of_isPathFree_six_of_isCycleFree_six hconn
      hG.isBipartite (isPathFree_six_of_isUnTwoQBMG hG) (isCycleFree_six_of_isUnTwoQBMG hG)
  exact ⟨K, S, hKS, hdom, ⟨hG.isBipartite, .inr ⟨K, S, hKS⟩⟩, hdom.1.isUnTwoQBMG_induce⟩

/-- Every connected nontrivial `un2qBMG` admits a `K ⊕ S` partition into a dominating biclique `K`
(whose induced subgraph is an `un2qBMG`) and a stable set `S`. -/
theorem isUnTwoQBMG_hasBicliqueStablePartition_of_connected_nontrivial
    {V : Type u} [Nontrivial V] {G : SimpleGraph V}
    (hG : IsUnTwoQBMG G) (hconn : G.Connected) :
    ∃ K S : Set V,
      HasBicliqueStablePartition G K S ∧
        IsDominatingBiclique G K ∧
        IsKPlusSGraph G ∧
        IsUnTwoQBMG (G.induce K) := by
  rcases hG with ⟨D, hD, rfl⟩
  exact hD.hasBicliqueStablePartition_of_connected_nontrivial hconn

/-- Component-wise structural decomposition of arbitrary finite `un2qBMG`s: every connected
component is a `K ⊕ S` graph (degenerate if a singleton, or partitioned into a dominating biclique
and a stable set if nontrivial). -/
theorem IsUnTwoQBMG.forall_component_isKPlusSGraph {V : Type u} {G : SimpleGraph V}
    (hG : IsUnTwoQBMG G) (c : G.ConnectedComponent) :
    IsKPlusSGraph (G.induce c.supp) ∧
      (Nontrivial c.supp →
        ∃ K S : Set c.supp,
          HasBicliqueStablePartition (G.induce c.supp) K S ∧
            IsDominatingBiclique (G.induce c.supp) K) := by
  have hGc : IsUnTwoQBMG (G.induce c.supp) := hG.component c
  have hconn : (G.induce c.supp).Connected := c.maximal_connected_induce_supp.1
  refine ⟨?_, fun _ ↦ ?_⟩
  · by_cases hnt : Nontrivial c.supp
    · obtain ⟨_, _, _, _, hKS, _⟩ :=
        isUnTwoQBMG_hasBicliqueStablePartition_of_connected_nontrivial hGc hconn
      exact hKS
    · rw [not_nontrivial_iff_subsingleton] at hnt
      obtain ⟨v⟩ := c.nonempty_supp.to_subtype
      refine ⟨hGc.isBipartite, .inl ⟨v, ?_⟩⟩
      ext w
      simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj
      exact hadj.ne (Subsingleton.elim v w)
  · obtain ⟨K, S, hKS, hdom, _, _⟩ :=
      isUnTwoQBMG_hasBicliqueStablePartition_of_connected_nontrivial hGc hconn
    exact ⟨K, S, hKS, hdom⟩

/-- If `D` is a `2qBMG` and `K ⊆ V` induces a biclique of `D.toSimpleGraphInclusive` whose induced
subdigraph `D.induce K` is oriented (no pair of symmetric edges), then `D.induce K` is itself a
`2qBMG`. -/
theorem IsTwoQBMG.induce_of_isBicliqueSet_of_isOriented {V : Type u} {D : Digraph V}
    (hD : IsTwoQBMG D) {K : Set V}
    (hK : IsBicliqueSet D.toSimpleGraphInclusive K) (hor : (D.induce K).IsOriented) :
    IsTwoQBMG (D.induce K) := by
  have : Finite V := hD.finite
  have : Nonempty V := hD.nonempty
  have : Finite K := Subtype.finite
  have : Nonempty K := hK.nonempty.to_subtype
  obtain ⟨-, -, hN1, hN2, hN3⟩ := isTwoQBMG_iff_loopless_bipartite.mp hD
  have htop : (D.induce K).toSimpleGraphInclusive = D.toSimpleGraphInclusive.induce K := by
    ext x y
    simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Subtype.coe_ne_coe]
  have hbip : (D.toSimpleGraphInclusive.induce K).IsBipartite := hK.isBipartite_induce
  rw [← htop] at hbip
  exact isTwoQBMG_iff_loopless_bipartite.mpr
    ⟨hor.isLoopless, hbip, hN1.induce K, hN2.induce K, hN3.induce K⟩

/-- Any oriented induced biclique subdigraph of a `2qBMG` is acyclic. -/
theorem IsTwoQBMG.isAcyclic_induce_of_isOriented {V : Type u} {D : Digraph V}
    (hD : IsTwoQBMG D) {K : Set V}
    (hK : IsBicliqueSet D.toSimpleGraphInclusive K) (hor : (D.induce K).IsOriented) :
    (D.induce K).IsAcyclic := by
  have hDK := hD.induce_of_isBicliqueSet_of_isOriented hK hor
  have : Finite K := hDK.finite
  have : Nonempty K := hDK.nonempty
  have hbiK := (isTwoQBMG_iff_loopless_bipartite.mp hDK).2.2.2.1
  exact hbiK.isAcyclic_of_isOriented_isBipartite hor hDK.isBipartite

private lemma sameNeighbor_of_four_cycle_in_orientation {V : Type*} {D Γ : Digraph V}
    (hbi : IsBiTransitive D) (hor : Γ ≤ D) (v₀ v₁ v₂ v₃ : V)
    (h01 : Γ.Adj v₀ v₁) (h12 : Γ.Adj v₁ v₂) (h23 : Γ.Adj v₂ v₃) (h30 : Γ.Adj v₃ v₀) :
    D.SameNeighbor v₀ v₂ := by
  have d01 : D.Adj v₀ v₁ := hor h01
  have d12 : D.Adj v₁ v₂ := hor h12
  have d23 : D.Adj v₂ v₃ := hor h23
  have d30 : D.Adj v₃ v₀ := hor h30
  rw [Digraph.sameNeighbor_iff, Digraph.sameOutNeighbor_iff, Digraph.sameInNeighbor_iff]
  refine ⟨fun w ↦ ⟨fun h0w ↦ hbi.adj_of_path3 d23 d30 h0w,
      fun h2w ↦ hbi.adj_of_path3 d01 d12 h2w⟩,
    fun u ↦ ⟨fun hu0 ↦ hbi.adj_of_path3 hu0 d01 d12,
      fun hu2 ↦ hbi.adj_of_path3 hu2 d23 d30⟩⟩

/-- Every consistent orientation `Γ` of a bi-transitive bipartite digraph `D` is acyclic. -/
theorem isAcyclic_of_isConsistentOrientation_of_isBiTransitive_of_isBipartite
    {V : Type*} {D Γ : Digraph V} (hbi : IsBiTransitive D)
    (hbip : D.toSimpleGraphInclusive.IsBipartite)
    (hcons : IsConsistentOrientation Γ D) : Γ.IsAcyclic := by
  rw [isConsistentOrientation_iff, isDigraphOrientation_iff] at hcons
  rcases hcons with ⟨⟨hle, hor, htop⟩, hsame⟩
  have hbipΓ : Γ.toSimpleGraphInclusive.IsBipartite := htop ▸ hbip
  rw [Digraph.isAcyclic_iff_not_exists_isCycle]
  rintro ⟨v₀, c, hc⟩
  have hpos : 0 < c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
  let _ : Quiver V := ⟨Γ.AdjHom⟩
  have four_cycle_false : ∀ a b d f : V,
      Γ.Adj a b → Γ.Adj b d → Γ.Adj d f → Γ.Adj f a → False := by
    intro a b d f hab hbd hdf hfa
    have hD_same : D.SameNeighbor a d :=
      sameNeighbor_of_four_cycle_in_orientation hbi hle a b d f hab hbd hdf hfa
    have hΓ_same : Γ.SameNeighbor a d := (hsame a d).mpr hD_same
    have hdb : Γ.Adj d b := ((Digraph.sameOutNeighbor_iff.mp hΓ_same.1) b).mp hab
    exact hor hbd hdb
  have hall : ∀ n : ℕ, ∀ v : V, ∀ w : TauCeti.ArrowWalk Γ.AdjHom v v,
      w.length = n → n ≠ 0 → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v w hlen hn
      cases w with
      | nil => exact hn hlen.symm
      | @cons v1 _ q1 e1 =>
        cases q1 with
        | nil => exact hor.isLoopless v e1.down
        | @cons v2 _ q2 e2 =>
          cases q2 with
          | nil => exact hor e2.down e1.down
          | @cons v3 _ q3 e3 =>
            cases q3 with
            | nil =>
              obtain ⟨col⟩ := hbipΓ
              have h1 : col v ≠ col v2 := col.valid ⟨hor.isLoopless.ne_of_adj e3.down, .inl e3.down⟩
              have h2 : col v2 ≠ col v1 :=
                col.valid ⟨hor.isLoopless.ne_of_adj e2.down, .inl e2.down⟩
              have h3 : col v1 ≠ col v :=
                col.valid ⟨hor.isLoopless.ne_of_adj e1.down, .inl e1.down⟩
              omega
            | @cons v4 _ q4 e4 =>
              cases q4 with
              | nil => exact four_cycle_false v v3 v2 v1 e4.down e3.down e2.down e1.down
              | @cons v5 _ q5 e5 =>
                have hshortD : D.Adj v3 v :=
                  hbi.adj_of_path3 (hle e3.down) (hle e2.down) (hle e1.down)
                have hne : v3 ≠ v := by
                  intro heq
                  subst heq
                  obtain ⟨col⟩ := hbip
                  have h1 : col v3 ≠ col v2 :=
                    col.valid ⟨hor.isLoopless.ne_of_adj e3.down, .inl (hle e3.down)⟩
                  have h2 : col v2 ≠ col v1 :=
                    col.valid ⟨hor.isLoopless.ne_of_adj e2.down, .inl (hle e2.down)⟩
                  have h3 : col v1 ≠ col v3 :=
                    col.valid ⟨hor.isLoopless.ne_of_adj e1.down, .inl (hle e1.down)⟩
                  omega
                have hadjG : D.toSimpleGraphInclusive.Adj v3 v := ⟨hne, .inl hshortD⟩
                rw [← htop] at hadjG
                rcases hadjG.2 with h3v | hv3
                · let w' : TauCeti.ArrowWalk Γ.AdjHom v v :=
                    Quiver.Path.cons (q5.cons e5 |>.cons e4) ⟨h3v⟩
                  have hlen' : w'.length = q5.length + 3 := rfl
                  have hlen_orig : n = q5.length + 5 := by rw [← hlen]; rfl
                  exact ih (q5.length + 3) (by omega) v w' hlen' (by omega)
                · exact four_cycle_false v v3 v2 v1 hv3 e3.down e2.down e1.down
  exact hall c.length v₀ c rfl hpos.ne'

/-- If a connected `2qBMG` `D` on a nontrivial vertex set admits a consistent orientation `Γ`, then
`Γ` is acyclic and possesses an induced acyclic-oriented subdigraph `Γ.induce K` whose underlying
undirected graph is a dominating biclique of `D.toSimpleGraphInclusive` with independent complement
`Kᶜ`. -/
theorem exists_isAcyclic_dominatingBiclique_of_isConsistentOrientation
    {V : Type u} [Nontrivial V] {D Γ : Digraph V} (hD : IsTwoQBMG D)
    (hconn : D.toSimpleGraphInclusive.Connected) (hcons : IsConsistentOrientation Γ D) :
    Γ.IsAcyclic ∧
      ∃ K : Set V,
        IsDominatingBiclique D.toSimpleGraphInclusive K ∧
          D.toSimpleGraphInclusive.IsIndepSet Kᶜ ∧
          (Γ.induce K).IsOriented ∧
          (Γ.induce K).IsAcyclic ∧
          (Γ.induce K).toSimpleGraphInclusive = D.toSimpleGraphInclusive.induce K := by
  have : Finite V := hD.finite
  obtain ⟨-, hbip, -, hN2, -⟩ := isTwoQBMG_iff_loopless_bipartite.mp hD
  have hacyc : Γ.IsAcyclic :=
    isAcyclic_of_isConsistentOrientation_of_isBiTransitive_of_isBipartite hN2 hbip hcons
  obtain ⟨K, S, hKS, hdom, -, -⟩ := hD.hasBicliqueStablePartition_of_connected_nontrivial hconn
  have hSK : S = Kᶜ := by
    ext v
    rw [Set.mem_compl_iff]
    exact ⟨fun hvS hvK ↦ Set.disjoint_left.mp hKS.1 hvK hvS,
      fun hvK ↦ (hKS.2.1 ▸ Set.mem_univ v).resolve_left hvK⟩
  have hindep : D.toSimpleGraphInclusive.IsIndepSet Kᶜ := hSK ▸ hKS.2.2.2
  have horΓ : Γ.IsOriented := hcons.1.2.1
  have htopΓ : Γ.toSimpleGraphInclusive = D.toSimpleGraphInclusive := hcons.1.2.2
  have htop_ind : (Γ.induce K).toSimpleGraphInclusive = D.toSimpleGraphInclusive.induce K := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    have hxy : Γ.toSimpleGraphInclusive.Adj x y ↔ D.toSimpleGraphInclusive.Adj x y :=
      htopΓ ▸ Iff.rfl
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Digraph.induce_adj,
      SimpleGraph.induce_adj] at hxy ⊢
    rw [show ((⟨x, hx⟩ : K) ≠ ⟨y, hy⟩) ↔ x ≠ y from Subtype.coe_ne_coe.symm]
    exact hxy
  exact ⟨hacyc, K, hdom, hindep, horΓ.induce K, hacyc.induce K, htop_ind⟩

/-- Under `HasDisjointSymmetricPairs`, every orientation `Γ` of a loopless digraph `D` preserves
twin equivalence (`D.SameNeighbor u v → Γ.SameNeighbor u v`). -/
theorem sameNeighbor_imp_of_hasDisjointSymmetricPairs {V : Type*} {D Γ : Digraph V}
    (hloop : D.IsLoopless) (hstar : HasDisjointSymmetricPairs D)
    (hor : IsDigraphOrientation Γ D) {u v : V} (hsame : D.SameNeighbor u v) :
    Γ.SameNeighbor u v := by
  obtain ⟨hle, horΓ, htop⟩ := hor
  have half_out : ∀ a b : V, D.SameNeighbor a b → ∀ w, Γ.Adj a w → Γ.Adj b w := by
    intro a b hab w haw
    by_cases heq : a = b
    · exact heq ▸ haw
    · have daw : D.Adj a w := hle haw
      have dbw : D.Adj b w := ((Digraph.sameOutNeighbor_iff.mp hab.1) w).mp daw
      by_contra hnbw
      have hadjG : D.toSimpleGraphInclusive.Adj b w := ⟨hloop.ne_of_adj dbw, .inl dbw⟩
      rw [← htop] at hadjG
      have hwbΓ : Γ.Adj w b := hadjG.2.resolve_left hnbw
      have hwbD : D.Adj w b := hle hwbΓ
      have hwaD : D.Adj w a := ((Digraph.sameInNeighbor_iff.mp hab.2) w).mpr hwbD
      have hsym_wa : D.toSimpleGraphStrict.Adj w a := ⟨(hloop.ne_of_adj daw).symm, hwaD, daw⟩
      have hsym_wb : D.toSimpleGraphStrict.Adj w b := ⟨(hloop.ne_of_adj dbw).symm, hwbD, dbw⟩
      exact heq (hstar hsym_wa hsym_wb)
  have half_in : ∀ a b : V, D.SameNeighbor a b → ∀ w, Γ.Adj w a → Γ.Adj w b := by
    intro a b hab w hwa
    by_cases heq : a = b
    · exact heq ▸ hwa
    · have dwa : D.Adj w a := hle hwa
      have dwb : D.Adj w b := ((Digraph.sameInNeighbor_iff.mp hab.2) w).mp dwa
      by_contra hnwb
      have hadjG : D.toSimpleGraphInclusive.Adj w b := ⟨hloop.ne_of_adj dwb, .inl dwb⟩
      rw [← htop] at hadjG
      have hbwΓ : Γ.Adj b w := hadjG.2.resolve_left hnwb
      have hbwD : D.Adj b w := hle hbwΓ
      have hawD : D.Adj a w := ((Digraph.sameOutNeighbor_iff.mp hab.1) w).mpr hbwD
      have hsym_wa : D.toSimpleGraphStrict.Adj w a := ⟨hloop.ne_of_adj dwa, dwa, hawD⟩
      have hsym_wb : D.toSimpleGraphStrict.Adj w b := ⟨hloop.ne_of_adj dwb, dwb, hbwD⟩
      exact heq (hstar hsym_wa hsym_wb)
  rw [Digraph.sameNeighbor_iff, Digraph.sameOutNeighbor_iff, Digraph.sameInNeighbor_iff]
  exact ⟨fun w ↦ ⟨half_out u v hsame w, half_out v u hsame.symm w⟩,
    fun w ↦ ⟨half_in u v hsame w, half_in v u hsame.symm w⟩⟩

/-- Sharp characterization of consistency under `(*)`: an orientation `Γ` of a loopless digraph
`D` satisfying `(*)` is consistent iff `Γ` reflects twin equivalence (`Γ.SameNeighbor u v →
D.SameNeighbor u v`). -/
theorem isConsistentOrientation_iff_of_hasDisjointSymmetricPairs {V : Type*} {D Γ : Digraph V}
    (hloop : D.IsLoopless) (hstar : HasDisjointSymmetricPairs D) :
    IsConsistentOrientation Γ D ↔
      IsDigraphOrientation Γ D ∧ ∀ u v : V, Γ.SameNeighbor u v → D.SameNeighbor u v := by
  rw [isConsistentOrientation_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun u v h ↦ (h2 u v).mp h⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun u v ↦ ?_⟩⟩
  exact ⟨h2 u v, sameNeighbor_imp_of_hasDisjointSymmetricPairs hloop hstar h1⟩

/-- If a loopless digraph `D` satisfies `HasDisjointSymmetricPairs` and every pair of undirected
twins of `D.toSimpleGraphInclusive` is already a pair of digraph twins of `D`, then every
orientation `Γ` of `D` is consistent (and in particular a consistent orientation exists). -/
theorem exists_isConsistentOrientation_of_hasDisjointSymmetricPairs {V : Type*} {D : Digraph V}
    (hloop : D.IsLoopless) (hstar : HasDisjointSymmetricPairs D)
    (htwin : ∀ ⦃u v : V⦄,
      D.toSimpleGraphInclusive.neighborSet u = D.toSimpleGraphInclusive.neighborSet v →
      D.SameNeighbor u v) :
    (∀ Γ : Digraph V, IsDigraphOrientation Γ D → IsConsistentOrientation Γ D) ∧
      ∃ Γ : Digraph V, IsConsistentOrientation Γ D := by
  have hall : ∀ Γ : Digraph V, IsDigraphOrientation Γ D → IsConsistentOrientation Γ D := by
    intro Γ hor
    rw [isConsistentOrientation_iff_of_hasDisjointSymmetricPairs hloop hstar]
    refine ⟨hor, fun u v hΓ ↦ htwin ?_⟩
    ext w
    simp only [SimpleGraph.mem_neighborSet, ← hor.2.2]
    rw [Digraph.sameNeighbor_iff, Digraph.sameOutNeighbor_iff, Digraph.sameInNeighbor_iff] at hΓ
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨huw, h1 | h2⟩
      · have hvw : Γ.Adj v w := (hΓ.1 w).mp h1
        exact ⟨hor.2.1.isLoopless.ne_of_adj hvw, .inl hvw⟩
      · have hwv : Γ.Adj w v := (hΓ.2 w).mp h2
        exact ⟨(hor.2.1.isLoopless.ne_of_adj hwv).symm, .inr hwv⟩
    · rintro ⟨hvw, h1 | h2⟩
      · have huw : Γ.Adj u w := (hΓ.1 w).mpr h1
        exact ⟨hor.2.1.isLoopless.ne_of_adj huw, .inl huw⟩
      · have hwu : Γ.Adj w u := (hΓ.2 w).mpr h2
        exact ⟨(hor.2.1.isLoopless.ne_of_adj hwu).symm, .inr hwu⟩
  obtain ⟨Γ, hΓ⟩ := exists_isDigraphOrientation hloop
  exact ⟨hall, Γ, hall Γ hΓ⟩

/-- Every oriented digraph admits a unique consistent orientation, namely itself. -/
theorem exists_isConsistentOrientation_of_isOriented {V : Type*} {D : Digraph V}
    (hor : D.IsOriented) : IsConsistentOrientation D D :=
  ⟨(isDigraphOrientation_eq_iff_isOriented hor).mpr rfl, fun _ _ ↦ Iff.rfl⟩

/-- If `D` is a connected `2qBMG` on a nontrivial vertex set satisfying `HasDisjointSymmetricPairs`
and undirected-twin compatibility (every pair of undirected twins of `D.toSimpleGraphInclusive` is
already a pair of digraph twins of `D`), then `D` admits a consistent acyclic orientation `Γ`
having an induced acyclic-oriented subdigraph `Γ.induce K` whose underlying undirected graph is a
dominating biclique of `D.toSimpleGraphInclusive` with stable complement `Kᶜ`. -/
theorem exists_consistent_acyclic_dominatingBiclique_of_hasDisjointSymmetricPairs
    {V : Type u} [Nontrivial V] {D : Digraph V} (hD : IsTwoQBMG D)
    (hconn : D.toSimpleGraphInclusive.Connected) (hstar : HasDisjointSymmetricPairs D)
    (htwin : ∀ ⦃u v : V⦄,
      D.toSimpleGraphInclusive.neighborSet u = D.toSimpleGraphInclusive.neighborSet v →
      D.SameNeighbor u v) :
    ∃ Γ : Digraph V, IsConsistentOrientation Γ D ∧ Γ.IsAcyclic ∧
      ∃ K : Set V,
        IsDominatingBiclique D.toSimpleGraphInclusive K ∧
          D.toSimpleGraphInclusive.IsIndepSet Kᶜ ∧
          (Γ.induce K).IsOriented ∧
          (Γ.induce K).IsAcyclic ∧
          (Γ.induce K).toSimpleGraphInclusive = D.toSimpleGraphInclusive.induce K := by
  obtain ⟨_, Γ, hcons⟩ :=
    exists_isConsistentOrientation_of_hasDisjointSymmetricPairs hD.isLoopless hstar htwin
  obtain ⟨hacyc, K, hdom, hindep, horK, hacycK, htopK⟩ :=
    exists_isAcyclic_dominatingBiclique_of_isConsistentOrientation hD hconn hcons
  exact ⟨Γ, hcons, hacyc, K, hdom, hindep, horK, hacycK, htopK⟩

end SectionFour

/-! ### 4. Intended-Domain Joint Satisfiability Witnesses -/

section Witnesses

private lemma connected_pathGraph {n : ℕ} (hn : 0 < n) : (SimpleGraph.pathGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have h0 : ∀ k : ℕ, ∀ hk : k < n, (SimpleGraph.pathGraph n).Reachable ⟨0, hn⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hkm : k < n := Nat.lt_of_succ_lt hk
      refine (ih hkm).trans (SimpleGraph.Adj.reachable ?_)
      simp [SimpleGraph.pathGraph_adj]
  exact (h0 u.1 u.2).symm.trans (h0 v.1 v.2)

private lemma isDigraphOrientation_fin4 {Γ D : Digraph (Fin 4)}
    (hloop : D.IsLoopless)
    (hle : ∀ u v : Fin 4, Γ.Adj u v → D.Adj u v)
    (hor : ∀ u v : Fin 4, ¬ (Γ.Adj u v ∧ Γ.Adj v u))
    (hasym : ∀ u v : Fin 4, D.Adj u v → ¬ D.Adj v u → Γ.Adj u v)
    (hsym : ∀ u v : Fin 4, D.Adj u v → D.Adj v u → Γ.Adj u v ∨ Γ.Adj v u) :
    IsDigraphOrientation Γ D :=
  (isDigraphOrientation_iff_arcs hloop).mpr
    ⟨fun _ _ h ↦ hle _ _ h, Digraph.isOriented_iff.mpr fun _ _ h1 h2 ↦ hor _ _ ⟨h1, h2⟩,
      hasym, hsym⟩

/-- Intended-domain joint satisfiability witness on `p5QBMG 5` (containing two disjoint symmetric
pairs `0 ↔ 1` and `3 ↔ 4`): `p5QBMG 5` satisfies `IsTwoQBMG`, connectedness,
`HasDisjointSymmetricPairs`, and undirected-twin compatibility, admitting a consistent acyclic
orientation `Γ` and dominating biclique `K` whose induced subdigraph admits a topological
ordering. -/
theorem p5QBMG_five_intended_domain_witness :
    IsTwoQBMG (p5QBMG 5) ∧
      (p5QBMG 5).toSimpleGraphInclusive.Connected ∧
      HasDisjointSymmetricPairs (p5QBMG 5) ∧
      (∀ ⦃u v : Fin 5⦄,
        (p5QBMG 5).toSimpleGraphInclusive.neighborSet u =
          (p5QBMG 5).toSimpleGraphInclusive.neighborSet v →
        (p5QBMG 5).SameNeighbor u v) ∧
      (∃ Γ : Digraph (Fin 5), IsConsistentOrientation Γ (p5QBMG 5) ∧ Γ.IsAcyclic ∧
        ∃ K : Set (Fin 5),
          IsDominatingBiclique (p5QBMG 5).toSimpleGraphInclusive K ∧
            (Γ.induce K).IsAcyclic ∧
            ∃ m : ℕ, ∃ σ : K ≃ Fin m, ∀ ⦃a b : K⦄, (Γ.induce K).Adj a b → σ a < σ b) := by
  classical
  have hD : IsTwoQBMG (p5QBMG 5) := isTwoQBMG_p5QBMG 5
  have hconn : (p5QBMG 5).toSimpleGraphInclusive.Connected := by
    rw [p5QBMG_toSimpleGraph 5]
    exact connected_pathGraph (by decide)
  have hstar : HasDisjointSymmetricPairs (p5QBMG 5) := by
    rw [hasDisjointSymmetricPairs_iff]
    let decP5 : DecidableRel (p5QBMG 5).Adj :=
      fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ p5Arcs 5))
    decide
  have htwin : ∀ ⦃u v : Fin 5⦄,
      (p5QBMG 5).toSimpleGraphInclusive.neighborSet u =
        (p5QBMG 5).toSimpleGraphInclusive.neighborSet v →
      (p5QBMG 5).SameNeighbor u v := by
    intro u v heq
    rw [p5QBMG_toSimpleGraph 5] at heq
    have huniq : ∀ a b : Fin 5,
        (∀ w : Fin 5, (SimpleGraph.pathGraph 5).Adj a w ↔ (SimpleGraph.pathGraph 5).Adj b w) →
        a = b := by decide
    have heq' : ∀ w : Fin 5,
        (SimpleGraph.pathGraph 5).Adj u w ↔ (SimpleGraph.pathGraph 5).Adj v w := fun w ↦ by
      have := Set.ext_iff.mp heq w
      simpa [SimpleGraph.mem_neighborSet] using this
    exact huniq u v heq' ▸ Digraph.SameNeighbor.refl _ _
  obtain ⟨Γ, hcons, hacyc, K, hdom, -, _, hacycK, _⟩ :=
    exists_consistent_acyclic_dominatingBiclique_of_hasDisjointSymmetricPairs hD hconn hstar htwin
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨σ, hσ⟩ := isAcyclic_iff_exists_topologicalOrdering (D := Γ.induce K) |>.mp hacycK
  exact ⟨hD, hconn, hstar, htwin, Γ, hcons, hacyc, K, hdom, hacycK, Fintype.card K, σ, hσ⟩

/-- Intended-domain joint satisfiability witness on `p4QBMG 3` (which has a central symmetric edge
`1 ↔ 2` and dominating biclique `{1, 2}` with stable complement `{0, 3}`). -/
theorem p4QBMG_three_intended_domain_witness :
    IsTwoQBMG (p4QBMG 3) ∧
      (p4QBMG 3).toSimpleGraphInclusive.Connected ∧
      HasDisjointSymmetricPairs (p4QBMG 3) ∧
      IsDominatingBiclique (p4QBMG 3).toSimpleGraphInclusive ({1, 2} : Set (Fin 4)) ∧
      (∃ Γ : Digraph (Fin 4), IsConsistentOrientation Γ (p4QBMG 3) ∧ Γ.IsAcyclic) := by
  have hD : IsTwoQBMG (p4QBMG 3) := isTwoQBMG_p4QBMG 3
  have hconn : (p4QBMG 3).toSimpleGraphInclusive.Connected := by
    rw [p4QBMG_toSimpleGraph 3]
    exact connected_pathGraph (by decide)
  have hstar : HasDisjointSymmetricPairs (p4QBMG 3) := by
    rw [hasDisjointSymmetricPairs_iff]
    let decP4 : DecidableRel (p4QBMG 3).Adj :=
      fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ p4Arcs 3))
    decide
  have hdom : IsDominatingBiclique (p4QBMG 3).toSimpleGraphInclusive ({1, 2} : Set (Fin 4)) := by
    rw [p4QBMG_toSimpleGraph 3, isDominatingBiclique_iff]
    refine ⟨?_, ?_⟩
    · rw [isBicliqueSet_iff]
      refine ⟨{1}, {2}, Set.singleton_nonempty _, Set.singleton_nonempty _, by simp,
        by ext x; simp [or_comm], fun x hx y hy ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [SimpleGraph.pathGraph_adj]
    · intro u hu
      fin_cases u
      · exact ⟨1, by simp, by decide⟩
      · exact (hu (by simp)).elim
      · exact (hu (by simp)).elim
      · exact ⟨2, by simp, by decide⟩
  have htwin : ∀ ⦃u v : Fin 4⦄,
      (p4QBMG 3).toSimpleGraphInclusive.neighborSet u =
        (p4QBMG 3).toSimpleGraphInclusive.neighborSet v →
      (p4QBMG 3).SameNeighbor u v := by
    intro u v heq
    rw [p4QBMG_toSimpleGraph 3] at heq
    have huniq : ∀ a b : Fin 4,
        (∀ w : Fin 4, (SimpleGraph.pathGraph 4).Adj a w ↔ (SimpleGraph.pathGraph 4).Adj b w) →
        a = b := by decide
    have heq' : ∀ w : Fin 4,
        (SimpleGraph.pathGraph 4).Adj u w ↔ (SimpleGraph.pathGraph 4).Adj v w := fun w ↦ by
      have := Set.ext_iff.mp heq w
      simpa [SimpleGraph.mem_neighborSet] using this
    exact huniq u v heq' ▸ Digraph.SameNeighbor.refl _ _
  obtain ⟨Γ, hcons, hacyc, _⟩ :=
    exists_consistent_acyclic_dominatingBiclique_of_hasDisjointSymmetricPairs hD hconn hstar htwin
  exact ⟨hD, hconn, hstar, hdom, Γ, hcons, hacyc⟩

/-- Witness on `c4QBMG 7` (`0↔3, 1↔2, 1→0, 2→3`, satisfying `(*)` with undirected twins `{0, 2}`
and `{1, 3}`): the orientation keeping `3→0, 1→2` is consistent (and acyclic), whereas keeping
`0→3, 1→2` collapses non-twins `0` and `2` inconsistently. -/
theorem c4QBMG_seven_consistent_witness :
    IsTwoQBMG (c4QBMG 7) ∧ HasDisjointSymmetricPairs (c4QBMG 7) ∧
      (∃ Γ₁ : Digraph (Fin 4), IsConsistentOrientation Γ₁ (c4QBMG 7) ∧ Γ₁.IsAcyclic) ∧
      (∃ Γ₂ : Digraph (Fin 4), IsDigraphOrientation Γ₂ (c4QBMG 7) ∧
        ¬ IsConsistentOrientation Γ₂ (c4QBMG 7)) := by
  have hD : IsTwoQBMG (c4QBMG 7) := isTwoQBMG_c4QBMG 7
  let decC4 : DecidableRel (c4QBMG 7).Adj :=
    fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ c4Arcs 7))
  have hstar : HasDisjointSymmetricPairs (c4QBMG 7) := by
    rw [hasDisjointSymmetricPairs_iff]
    decide
  let Γ₁ : Digraph (Fin 4) := ⟨fun u v ↦ (u, v) ∈ [(3, 0), (1, 0), (1, 2), (2, 3)]⟩
  let Γ₂ : Digraph (Fin 4) := ⟨fun u v ↦ (u, v) ∈ [(0, 3), (1, 0), (1, 2), (2, 3)]⟩
  let dec₁ : DecidableRel Γ₁.Adj := fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ _))
  let dec₂ : DecidableRel Γ₂.Adj := fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ _))
  have hor₁ : IsDigraphOrientation Γ₁ (c4QBMG 7) :=
    isDigraphOrientation_fin4 hD.isLoopless (by decide) (by decide) (by decide) (by decide)
  have hcons₁ : IsConsistentOrientation Γ₁ (c4QBMG 7) := by
    rw [isConsistentOrientation_iff_of_hasDisjointSymmetricPairs hD.isLoopless hstar]
    refine ⟨hor₁, fun u v hΓ ↦ ?_⟩
    rw [Digraph.sameNeighbor_iff, Digraph.sameOutNeighbor_iff, Digraph.sameInNeighbor_iff] at hΓ
    have huniq : ∀ a b : Fin 4,
        ((∀ w : Fin 4, (a, w) ∈ [(3, 0), (1, 0), (1, 2), (2, 3)] ↔
            (b, w) ∈ [(3, 0), (1, 0), (1, 2), (2, 3)]) ∧
          (∀ w : Fin 4, (w, a) ∈ [(3, 0), (1, 0), (1, 2), (2, 3)] ↔
            (w, b) ∈ [(3, 0), (1, 0), (1, 2), (2, 3)])) → a = b := by decide
    exact huniq u v hΓ ▸ Digraph.SameNeighbor.refl _ _
  have hacyc₁ : Γ₁.IsAcyclic :=
    isAcyclic_of_isConsistentOrientation_of_isBiTransitive_of_isBipartite
      (isTwoQBMG_iff_loopless_bipartite.mp hD).2.2.2.1 hD.isBipartite hcons₁
  have hor₂ : IsDigraphOrientation Γ₂ (c4QBMG 7) :=
    isDigraphOrientation_fin4 hD.isLoopless (by decide) (by decide) (by decide) (by decide)
  have hnot_cons₂ : ¬ IsConsistentOrientation Γ₂ (c4QBMG 7) := by
    intro hcons
    have hΓ02 : Γ₂.SameNeighbor 0 2 := by
      rw [Digraph.sameNeighbor_iff, Digraph.sameOutNeighbor_iff, Digraph.sameInNeighbor_iff]
      exact ⟨fun w ↦ by fin_cases w <;> simp [Γ₂], fun u ↦ by fin_cases u <;> simp [Γ₂]⟩
    have hD02 : (c4QBMG 7).SameNeighbor 0 2 := (hcons.2 0 2).mp hΓ02
    have h21 : (c4QBMG 7).Adj 2 1 := by decide
    have h01 : (c4QBMG 7).Adj 0 1 := ((Digraph.sameOutNeighbor_iff.mp hD02.1) 1).mpr h21
    exact absurd h01 (by decide)
  exact ⟨hD, hstar, ⟨Γ₁, hcons₁, hacyc₁⟩, ⟨Γ₂, hor₂, hnot_cons₂⟩⟩

end Witnesses

end Papers.arxiv_2502_11791
