module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Pakanun Dokyeesun, Sandi
   Klavžar, Miloš Stojaković, "Criticality for Maker-Breaker domination games with
   predomination", arXiv:2503.11907v1, https://arxiv.org/abs/2503.11907. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11907.CriticalHypergraphs
public import Papers.arxiv_2503_11907.TreeColoring
public import Papers.arxiv_2503_11907.TreeWinningCriterion

/-!
# Characterization of MBD Critical Predominated Trees and Forests

Formalization of Theorem 4.7 (`\label{thm:critical-trees}`) and Remark 4.8 (finite forests) from
Section 4.2 of `arXiv:2503.11907v1` (*Criticality for Maker-Breaker domination games with
predomination* by Csilla Bujtás, Pakanun Dokyeesun, Sandi Klavžar, and Miloš Stojaković),
together with concrete tree criticality witnesses, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.11907».isMBDCritical_tree_iff`,
  `Papers.«arxiv-2503.11907».isAtomicMBDCritical_tree_iff`: characterization of MBD critical and
  atomic MBD critical predominated trees (`\label{thm:critical-trees}`).
- `Papers.«arxiv-2503.11907».stallerWins_forest_iff`,
  `Papers.«arxiv-2503.11907».isMBDCritical_forest_iff`,
  `Papers.«arxiv-2503.11907».isAtomicMBDCritical_forest_iff`: extensions of Theorems 4.6 and 4.7
  to finite predominated forests (Remark 4.8).
- `Papers.«arxiv-2503.11907».isAtomicMBDCritical_pathGraph_three`,
  `Papers.«arxiv-2503.11907».not_isMBDCritical_pathGraph_two_empty`: concrete tree witnesses.

## Source correspondence

- `main.tex` (`arXiv:2503.11907v1`):
  - `\label{thm:critical-trees}` (`main.tex:518-533`): `isMBDCritical_tree_iff`,
    `isAtomicMBDCritical_tree_iff`.
  - Remark 4.8 (`main.tex:687-689`): `stallerWins_forest_iff`, `isMBDCritical_forest_iff`,
    `isAtomicMBDCritical_forest_iff`.
-/

public section

namespace Papers.arxiv_2503_11907

open SimpleGraph Hypergraph

/-! ### 1. Connected-Component Substructure Transfer and No Proper Substructures -/

section CriticalTrees
variable {V : Type*}

private def connectedComponentEmb {G : SimpleGraph V} (c : G.ConnectedComponent) :
    c.toSimpleGraph ↪g G where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl

private lemma isTreeSubstructure_map_connectedComponent {G : SimpleGraph V}
    (c : G.ConnectedComponent) {F' : c.toSimpleGraph.Subgraph} {X' : Set c.supp}
    (hSub : IsTreeSubstructure c.toSimpleGraph F' X') :
    IsTreeSubstructure G (F'.map (connectedComponentEmb c).toHom)
      (connectedComponentEmb c '' X') := by
  refine isTreeSubstructure_of_map_embedding (connectedComponentEmb c) hSub ?_
  intro u _
  ext w
  simp only [SimpleGraph.mem_neighborSet, Set.mem_image, Subtype.exists]
  constructor
  · intro hadj
    have huC : G.connectedComponentMk u.1 = c := (ConnectedComponent.mem_supp_iff c u.1).mp u.2
    have hwC : w ∈ c.supp :=
      (ConnectedComponent.mem_supp_iff c w).mpr
        ((ConnectedComponent.eq.mpr hadj.symm.reachable).trans huC)
    exact ⟨w, hwC, hadj, rfl⟩
  · rintro ⟨w, _, hadj, rfl⟩
    exact hadj

private lemma isTreeSubstructure_comap_connectedComponent {G : SimpleGraph V}
    (c : G.ConnectedComponent) {F : G.Subgraph} {X : Set V} (hSub : IsTreeSubstructure G F X)
    {x₀ : V} (hx₀F : x₀ ∈ F.verts) (hx₀C : x₀ ∈ c.supp) :
    IsTreeSubstructure c.toSimpleGraph (F.comap (connectedComponentEmb c).toHom)
      {u : c.supp | u.1 ∈ X} := by
  have hVertsSub : F.verts ⊆ c.supp := by
    intro v hv
    obtain ⟨p⟩ := hSub.isTree.connected ⟨x₀, hx₀F⟩ ⟨v, hv⟩
    have hReach : G.Reachable x₀ v := ⟨p.map F.hom⟩
    exact (ConnectedComponent.mem_supp_iff c v).mpr
      ((ConnectedComponent.eq.mpr hReach.symm).trans
        ((ConnectedComponent.mem_supp_iff c x₀).mp hx₀C))
  let F' : c.toSimpleGraph.Subgraph := F.comap (connectedComponentEmb c).toHom
  obtain ⟨hXF, hInS, hDeg⟩ := isTreeSubstructure_iff.mp hSub
  rw [isTreeSubstructure_iff]
  refine ⟨fun u hu ↦ hXF hu, ?_, fun u huX ↦ ?_⟩
  · let φ : F.verts ≃ F'.verts :=
      { toFun := fun v ↦ ⟨⟨v.1, hVertsSub v.2⟩, v.2⟩
        invFun := fun u ↦ ⟨u.1.1, u.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eF : F.coe ≃g F'.coe :=
      { toEquiv := φ
        map_rel_iff' := by
          intro a b
          simp only [Subgraph.coe_adj, F', φ]
          rw [Subgraph.comap_adj]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.adj_sub, h⟩⟩ }
    have hImg :
        eF '' {v : F.verts | v.1 ∈ X} = {u : F'.verts | u.1 ∈ {w : c.supp | w.1 ∈ X}} := by
      ext ⟨⟨w, hwC⟩, hwF⟩
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.ext_iff]
      constructor
      · rintro ⟨⟨v, hvF⟩, hvX, hEq⟩
        exact hEq ▸ hvX
      · intro hwX
        exact ⟨⟨w, hwF⟩, hwX, rfl⟩
    rw [← hImg]
    exact (inClassS_iso_iff eF _).mpr hInS
  · have hN1 : Subtype.val '' c.toSimpleGraph.neighborSet u = G.neighborSet u.1 := by
      ext w
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Subtype.exists]
      constructor
      · rintro ⟨w, _, hadj, rfl⟩; exact hadj
      · intro hadj
        have huC : G.connectedComponentMk u.1 = c :=
          (ConnectedComponent.mem_supp_iff c u.1).mp u.2
        have hwC : w ∈ c.supp :=
          (ConnectedComponent.mem_supp_iff c w).mpr
            ((ConnectedComponent.eq.mpr hadj.symm.reachable).trans huC)
        exact ⟨w, hwC, hadj, rfl⟩
    have hN2 : Subtype.val '' F'.neighborSet u = F.neighborSet u.1 := by
      ext w
      simp only [Set.mem_image, SimpleGraph.Subgraph.mem_neighborSet, Subtype.exists]
      constructor
      · rintro ⟨w, _, hadj, rfl⟩
        dsimp [F'] at hadj
        rw [Subgraph.comap_adj] at hadj
        exact hadj.2
      · intro hadj
        refine ⟨w, hVertsSub (F.edge_vert hadj.symm), ?_, rfl⟩
        dsimp [F']
        rw [Subgraph.comap_adj]
        exact ⟨hadj.adj_sub, hadj⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, hN1,
      ← Set.ncard_image_of_injective _ Subtype.val_injective, hN2]
    exact hDeg u.1 huX

private lemma mem_black_iff_of_isTreeSubstructure_of_isAcyclic [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {F₁ F₂ : G.Subgraph} {X₁ X₂ : Set V}
    (h₁ : IsTreeSubstructure G F₁ X₁) (h₂ : IsTreeSubstructure G F₂ X₂)
    {v : V} (hv₁ : v ∈ F₁.verts) (hv₂ : v ∈ F₂.verts) : v ∈ X₁ ↔ v ∈ X₂ := by
  let c := G.connectedComponentMk v
  have hvC : v ∈ c.supp := (ConnectedComponent.mem_supp_iff c v).mpr rfl
  have h₁' := isTreeSubstructure_comap_connectedComponent c h₁ hv₁ hvC
  have h₂' := isTreeSubstructure_comap_connectedComponent c h₂ hv₂ hvC
  have hv₁' : (⟨v, hvC⟩ : c.supp) ∈ (F₁.comap (connectedComponentEmb c).toHom).verts := hv₁
  have hv₂' : (⟨v, hvC⟩ : c.supp) ∈ (F₂.comap (connectedComponentEmb c).toHom).verts := hv₂
  exact mem_black_iff_of_isTreeSubstructure (hG.isTree_connectedComponent c) h₁' h₂' hv₁' hv₂'

private lemma eq_of_subset_of_isTreeSubstructure [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {F F' : G.Subgraph} {X X' : Set V}
    (hF : IsTreeSubstructure G F X) (hF' : IsTreeSubstructure G F' X')
    (hSub : X' ⊆ X) : X' = X := by
  by_contra hNe
  have hSSub : X' ⊂ X := ssubset_iff_subset_ne.mpr ⟨hSub, hNe⟩
  obtain ⟨v, hvX, hvNotX'⟩ := Set.exists_of_ssubset hSSub
  have hXF := (isTreeSubstructure_iff.mp hF).1
  have hXF' := (isTreeSubstructure_iff.mp hF').1
  have hS := (isTreeSubstructure_iff.mp hF).2.1
  have hS' := (isTreeSubstructure_iff.mp hF').2.1
  obtain ⟨hNeX', hBip', hDeg2'⟩ := hS'.nonempty_and_bipartite_and_deg_two
  obtain ⟨_, _, hDeg2⟩ := hS.nonempty_and_bipartite_and_deg_two
  obtain ⟨⟨u₀, hu₀F'⟩, hu₀X'⟩ := hNeX'
  have hvNotF' : v ∉ F'.verts := fun hvF' ↦
    hvNotX' ((mem_black_iff_of_isTreeSubstructure_of_isAcyclic hG hF hF' (hXF hvX) hvF').mp hvX)
  have hu₀F : u₀ ∈ F.verts := hXF (hSub hu₀X')
  obtain ⟨p⟩ := hF.isTree.connected ⟨u₀, hu₀F⟩ ⟨v, hXF hvX⟩
  have hStepOut : ∀ {a b : F.verts}, F.coe.Walk a b → a.1 ∈ F'.verts → b.1 ∉ F'.verts →
      ∃ w x : F.verts, F.coe.Adj w x ∧ w.1 ∈ F'.verts ∧ x.1 ∉ F'.verts := by
    intro a b r ha hb
    induction r with
    | nil => exact False.elim (hb ha)
    | @cons a c b hac _ ih =>
      by_cases hc : c.1 ∈ F'.verts
      · exact ih hc hb
      · exact ⟨a, c, hac, ha, hc⟩
  obtain ⟨w, x, hwx, hwF', hxNotF'⟩ := hStepOut p hu₀F' hvNotF'
  by_cases hwX' : w.1 ∈ X'
  · have hxMem : x.1 ∈ F'.neighborSet w.1 := by
      rw [hF'.neighborSet_eq hwX']
      exact hwx.adj_sub
    exact hxNotF' (F'.edge_vert hxMem.symm)
  · have hwNotX : w.1 ∉ X := fun hwX ↦
      hwX' ((mem_black_iff_of_isTreeSubstructure_of_isAcyclic hG hF hF' w.2 hwF').mp hwX)
    have hSubN : F'.neighborSet w.1 ⊆ F.neighborSet w.1 := by
      intro y hy
      have hyF' : F'.coe.Adj ⟨w.1, hwF'⟩ ⟨y, F'.edge_vert hy.symm⟩ := hy
      have hyX' : y ∈ X' := by
        rcases hBip'.2 hyF' with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact False.elim (hwX' h1)
        · exact h2
      have hyF : y ∈ F.verts := hXF (hSub hyX')
      exact subgraph_adj_of_connected_of_isAcyclic hG ⟨hF.isTree.connected⟩ w.2 hyF hy.adj_sub
    have hDegCoe : ∀ (H : G.Subgraph) (z : H.verts),
        (H.coe.neighborSet z).ncard = (H.neighborSet z.1).ncard := by
      intro H z
      have hEq : Subtype.val '' H.coe.neighborSet z = H.neighborSet z.1 := by
        ext y
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Subgraph.coe_adj,
          SimpleGraph.Subgraph.mem_neighborSet]
        exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun hy ↦ ⟨⟨y, H.edge_vert hy.symm⟩, hy, rfl⟩⟩
      rw [← hEq, Set.ncard_image_of_injective _ Subtype.val_injective]
    have hCard' : (F'.neighborSet w.1).ncard = 2 := by
      rw [← hDegCoe F' ⟨w.1, hwF'⟩]; exact hDeg2' ⟨w.1, hwF'⟩ hwX'
    have hCard : (F.neighborSet w.1).ncard = 2 := by
      rw [← hDegCoe F w]; exact hDeg2 w hwNotX
    have hEqN : F'.neighborSet w.1 = F.neighborSet w.1 :=
      Set.eq_of_subset_of_ncard_le hSubN (by rw [hCard, hCard']) (Set.toFinite _)
    have hxMem : x.1 ∈ F'.neighborSet w.1 := hEqN ▸ (hwx : x.1 ∈ F.neighborSet w.1)
    exact hxNotF' (F'.edge_vert hxMem.symm)

/-! ### 2. Remark 4.8 (`stallerWins_forest_iff`) and Criticality on Forests and Trees -/

/-- **Remark 4.8 (Staller win on finite forests)**: On a finite predominated forest `(G, D)`,
Staller wins if and only if `G` contains a substructure `(F, X) ∈ 𝒮` with `Disjoint X D`. -/
theorem stallerWins_forest_iff [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic) {D : Set V} :
    StallerWins G D ↔ ∃ F X, IsTreeSubstructure G F X ∧ Disjoint X D := by
  constructor
  · contrapose!
    intro hNone
    rw [stallerWins_iff_not_dominatorWins, not_not,
      dominatorWins_iff_breakerWins_closedNeighborHypergraph]
    let Hc (c : G.ConnectedComponent) : Hypergraph V :=
      (closedNeighborHypergraph c.toSimpleGraph {u : c.supp | u.1 ∈ D}).image Subtype.val
    refine BreakerWins.of_pairwiseDisjoint_family (Set.toFinite _) Hc ?_ ?_ ?_ ?_
    · intro c₁ c₂ hne
      rw [Set.disjoint_left]
      intro w hw₁ hw₂
      simp only [Hc, Hypergraph.image_vertexSet, closedNeighborHypergraph_vertexSet,
        Set.image_univ, Set.mem_range] at hw₁ hw₂
      obtain ⟨u₁, rfl⟩ := hw₁
      obtain ⟨u₂, hEq⟩ := hw₂
      have h1 : G.connectedComponentMk u₁.1 = c₁ :=
        (ConnectedComponent.mem_supp_iff c₁ u₁.1).mp u₁.2
      have h2 : G.connectedComponentMk u₁.1 = c₂ :=
        (ConnectedComponent.mem_supp_iff c₂ u₁.1).mp (hEq ▸ u₂.2)
      exact hne (h1.symm.trans h2)
    · intro c
      rw [closedNeighborHypergraph_vertexSet]
      exact Set.subset_univ _
    · intro e he
      rw [mem_closedNeighborHypergraph_edgeSet_iff] at he
      obtain ⟨v, hvD, rfl⟩ := he
      let c := G.connectedComponentMk v
      let vC : c.supp := ⟨v, (ConnectedComponent.mem_supp_iff c v).mpr rfl⟩
      refine ⟨c, Subtype.val '' c.toSimpleGraph.closedNeighborSet vC, ?_, ?_⟩
      · rw [mem_edgeSet_image]
        exact ⟨c.toSimpleGraph.closedNeighborSet vC,
          closedNeighborSet_mem_closedNeighborHypergraph (fun h ↦ hvD h), rfl⟩
      · rintro _ ⟨u, hu, rfl⟩
        rcases hu with rfl | hadj
        · exact SimpleGraph.self_mem_closedNeighborSet G v
        · exact Or.inr (hadj : G.Adj v u.1)
    · intro c
      rw [breakerWins_image_iff_of_injOn Subtype.val_injective.injOn,
        ← dominatorWins_iff_breakerWins_closedNeighborHypergraph,
        dominatorWins_iff_not_stallerWins,
        stallerWins_tree_iff (hG.isTree_connectedComponent c)]
      rintro ⟨F', X', hSub', hDisj'⟩
      refine hNone (F'.map (connectedComponentEmb c).toHom)
        (connectedComponentEmb c '' X')
        (isTreeSubstructure_map_connectedComponent c hSub') ?_
      rw [Set.disjoint_left]
      rintro _ ⟨u, huX', rfl⟩ huD
      exact Set.disjoint_left.mp hDisj' huX' huD
  · rintro ⟨F, X, hSub, hDisj⟩
    have hS := (isTreeSubstructure_iff.mp hSub).2.1
    obtain ⟨⟨⟨u₀, hu₀F⟩, _⟩, _⟩ := hS.nonempty_and_bipartite_and_deg_two
    let c := G.connectedComponentMk u₀
    have hu₀C : u₀ ∈ c.supp := (ConnectedComponent.mem_supp_iff c u₀).mpr rfl
    have hSub' := isTreeSubstructure_comap_connectedComponent c hSub hu₀F hu₀C
    have hDisj' : Disjoint {u : c.supp | u.1 ∈ X} {u : c.supp | u.1 ∈ D} := by
      rw [Set.disjoint_left]
      intro u huX huD
      exact Set.disjoint_left.mp hDisj huX huD
    have hMakerC :
        (closedNeighborHypergraph c.toSimpleGraph {u : c.supp | u.1 ∈ D}).MakerWins :=
      stallerWins_iff_makerWins_closedNeighborHypergraph.mp
        ((stallerWins_tree_iff (hG.isTree_connectedComponent c)).mpr
          ⟨_, _, hSub', hDisj'⟩)
    have hMakerImg :
        ((closedNeighborHypergraph c.toSimpleGraph
          {u : c.supp | u.1 ∈ D}).image Subtype.val).MakerWins :=
      (makerWins_image_iff_of_injOn Subtype.val_injective.injOn).mpr hMakerC
    rw [stallerWins_iff_makerWins_closedNeighborHypergraph]
    refine hMakerImg.mono_isSubhypergraph
      ⟨(by rw [closedNeighborHypergraph_vertexSet]; exact Set.subset_univ _), ?_⟩
    intro e he
    rw [mem_edgeSet_image] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    rw [mem_closedNeighborHypergraph_edgeSet_iff] at he₀
    obtain ⟨u, huD, rfl⟩ := he₀
    rw [mem_closedNeighborHypergraph_edgeSet_iff]
    refine ⟨u.1, fun h ↦ huD h, ?_⟩
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_closedNeighborSet, Subtype.exists]
    constructor
    · rintro (rfl | hadj)
      · exact ⟨u.1, u.2, Or.inl rfl, rfl⟩
      · have huC : G.connectedComponentMk u.1 = c :=
          (ConnectedComponent.mem_supp_iff c u.1).mp u.2
        have hwC : w ∈ c.supp :=
          (ConnectedComponent.mem_supp_iff c w).mpr
            ((ConnectedComponent.eq.mpr hadj.symm.reachable).trans huC)
        exact ⟨w, hwC, Or.inr hadj, rfl⟩
    · rintro ⟨w, _, hEq | hadj, rfl⟩
      · exact Or.inl (congrArg Subtype.val hEq)
      · exact Or.inr hadj

/-- **Remark 4.8 (MBD criticality on finite forests)**: A finite predominated forest `(G, D)` is
MBD critical if and only if `G` contains a substructure `(F, X) ∈ 𝒮` with `D = Xᶜ`. -/
theorem isMBDCritical_forest_iff [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic) {D : Set V} :
    IsMBDCritical G D ↔ ∃ F X, IsTreeSubstructure G F X ∧ D = Xᶜ := by
  constructor
  · intro hCrit
    obtain ⟨hSt, hDom⟩ := isMBDCritical_iff.mp hCrit
    obtain ⟨F, X, hF, hDisj⟩ := (stallerWins_forest_iff hG).mp hSt
    refine ⟨F, X, hF, ?_⟩
    ext v
    simp only [Set.mem_compl_iff]
    constructor
    · intro hvD hvX
      exact Set.disjoint_left.mp hDisj hvX hvD
    · intro hvNotX
      by_contra hvNotD
      have hStIns : StallerWins G (insert v D) := by
        rw [stallerWins_forest_iff hG]
        refine ⟨F, X, hF, ?_⟩
        rw [Set.disjoint_insert_right]
        exact ⟨hvNotX, hDisj⟩
      exact hStIns.not_dominatorWins (hDom v hvNotD)
  · rintro ⟨F, X, hF, rfl⟩
    refine isMBDCritical_iff.mpr ⟨?_, fun v hv ↦ ?_⟩
    · rw [stallerWins_forest_iff hG]
      exact ⟨F, X, hF, disjoint_compl_right⟩
    · have hvX : v ∈ X := not_not.mp hv
      rw [dominatorWins_iff_not_stallerWins, stallerWins_forest_iff hG]
      rintro ⟨F', X', hF', hDisj'⟩
      rw [Set.disjoint_insert_right] at hDisj'
      have hSub : X' ⊆ X := fun u hu ↦ not_not.mp (Set.disjoint_left.mp hDisj'.2 hu)
      have hEq : X' = X := eq_of_subset_of_isTreeSubstructure hG hF hF' hSub
      exact hDisj'.1 (hEq ▸ hvX)

/-- **Remark 4.8 (Atomic MBD criticality on finite forests)**: A finite predominated forest
`(G, D)` is atomic MBD critical if and only if `(G, X) ∈ 𝒮` and `D = Xᶜ`. -/
theorem isAtomicMBDCritical_forest_iff [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Set V} : IsAtomicMBDCritical G D ↔ ∃ X, InClassS G X ∧ D = Xᶜ := by
  constructor
  · intro hAtom
    obtain ⟨hCrit, hIndep, hNoIso⟩ := isAtomicMBDCritical_iff.mp hAtom
    obtain ⟨F, X, hF, rfl⟩ := (isMBDCritical_forest_iff hG).mp hCrit
    obtain ⟨hXF, hInS, _⟩ := isTreeSubstructure_iff.mp hF
    have hVerts : F.verts = Set.univ := by
      ext u
      simp only [Set.mem_univ, iff_true]
      by_cases huX : u ∈ X
      · exact hXF huX
      · have huD : u ∈ Xᶜ := huX
        obtain ⟨w, hadj⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr (hNoIso u huD)
        have hwX : w ∈ X := by
          by_contra hwD
          exact hIndep huD hwD hadj.ne hadj
        have huMem : u ∈ F.neighborSet w := (hF.neighborSet_eq hwX).symm ▸ hadj.symm
        exact F.edge_vert huMem.symm
    let φ : F.verts ≃ V :=
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, hVerts ▸ Set.mem_univ v⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eF : F.coe ≃g G :=
      { toEquiv := φ
        map_rel_iff' := by
          intro a b
          refine ⟨fun (hadj : G.Adj a.1 b.1) ↦
            subgraph_adj_of_connected_of_isAcyclic hG ⟨hF.isTree.connected⟩ a.2 b.2 hadj,
            fun hadj ↦ hadj.adj_sub⟩ }
    have hImg : eF '' {u : F.verts | u.1 ∈ X} = X := by
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      constructor
      · rintro ⟨u, _, huX, rfl⟩
        exact huX
      · intro hvX
        exact ⟨v, hXF hvX, hvX, rfl⟩
    exact ⟨X, hImg ▸ (inClassS_iso_iff eF _).mpr hInS, rfl⟩
  · rintro ⟨X, hInS, rfl⟩
    let φ : V ≃ (⊤ : G.Subgraph).verts :=
      { toFun := fun v ↦ ⟨v, trivial⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eTop : G ≃g (⊤ : G.Subgraph).coe :=
      { toEquiv := φ
        map_rel_iff' := Iff.rfl }
    have hImg : eTop '' X = {u : (⊤ : G.Subgraph).verts | u.1 ∈ X} := by
      ext ⟨v, _⟩
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.ext_iff]
      exact ⟨fun ⟨w, hwX, hEq⟩ ↦ hEq ▸ hwX, fun hvX ↦ ⟨v, hvX, rfl⟩⟩
    have hFTop : IsTreeSubstructure G ⊤ X := by
      rw [isTreeSubstructure_iff]
      refine ⟨Set.subset_univ _, hImg ▸ (inClassS_iso_iff eTop X).mpr hInS, fun v _ ↦ ?_⟩
      have hEq : (⊤ : G.Subgraph).neighborSet v = G.neighborSet v := by ext w; simp
      rw [hEq]
    refine isAtomicMBDCritical_iff.mpr ⟨(isMBDCritical_forest_iff hG).mpr ⟨⊤, X, hFTop, rfl⟩,
      ?_, ?_⟩
    · obtain ⟨_, hBip, _⟩ := hInS.nonempty_and_bipartite_and_deg_two
      intro u hu v hv _ hadj
      rcases hBip.2 hadj with ⟨huX, _⟩ | ⟨_, hvX⟩
      · exact hu huX
      · exact hv hvX
    · obtain ⟨_, _, hDeg2⟩ := hInS.nonempty_and_bipartite_and_deg_two
      intro u hu hIso
      have hEmp : G.neighborSet u = ∅ := G.neighborSet_eq_empty.mpr hIso
      have hCard := hDeg2 u hu
      rw [hEmp, Set.ncard_empty] at hCard
      omega

/-- **Theorem 4.7 (`thm:critical-trees`) (i)**: A finite predominated tree `(T, D)` is MBD
critical if and only if `T` contains a substructure `(F, X) ∈ 𝒮` with `D = Xᶜ`. -/
theorem isMBDCritical_tree_iff [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {D : Set V} :
    IsMBDCritical T D ↔ ∃ F X, IsTreeSubstructure T F X ∧ D = Xᶜ :=
  isMBDCritical_forest_iff hT.isAcyclic

/-- **Theorem 4.7 (`thm:critical-trees`) (ii)**: A finite predominated tree `(T, D)` is atomic
MBD critical if and only if `(T, X) ∈ 𝒮` and `D = Xᶜ`. -/
theorem isAtomicMBDCritical_tree_iff [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {D : Set V} :
    IsAtomicMBDCritical T D ↔ ∃ X, InClassS T X ∧ D = Xᶜ :=
  isAtomicMBDCritical_forest_iff hT.isAcyclic

/-! ### 3. Concrete Tree Witnesses -/

/-- Concrete atomic MBD critical tree witness: `(P_3, {1})` where `P_3 = pathGraph 3 ≅ S(K_2)`
with black set `{0, 2}` and predominated white center `{1}`. -/
theorem isAtomicMBDCritical_pathGraph_three :
    IsAtomicMBDCritical (pathGraph 3) ({(1 : Fin 3)} : Set (Fin 3)) := by
  rw [isAtomicMBDCritical_tree_iff (isTree_pathGraph.mpr (by simp))]
  let e₀ : (pathGraph 2).edgeSet := ⟨s(0, 1), by simp [pathGraph_adj]⟩
  have heEdge : ∀ e : (pathGraph 2).edgeSet, e = e₀ := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
      fin_cases a <;> fin_cases b
      · exact False.elim ((pathGraph 2).loopless.irrefl 0 ((pathGraph 2).mem_edgeSet.mp hs))
      · rfl
      · exact Subtype.ext Sym2.eq_swap
      · exact False.elim ((pathGraph 2).loopless.irrefl 1 ((pathGraph 2).mem_edgeSet.mp hs))
  let toF : Fin 2 ⊕ (pathGraph 2).edgeSet → Fin 3
    | .inl i => if i.1 = 0 then 0 else 2
    | .inr _ => 1
  let ofF : Fin 3 → Fin 2 ⊕ (pathGraph 2).edgeSet
    | 0 => .inl 0
    | 1 => .inr e₀
    | 2 => .inl 1
  let eqv : Fin 2 ⊕ (pathGraph 2).edgeSet ≃ Fin 3 :=
    { toFun := toF
      invFun := ofF
      left_inv := by
        rintro (i | e)
        · fin_cases i <;> rfl
        · rw [heEdge e]
      right_inv := by intro i; fin_cases i <;> rfl }
  let eIso : subdivideGraph (pathGraph 2) ≃g pathGraph 3 :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro a b
        rcases a with i | e <;> rcases b with j | e'
        · fin_cases i <;> fin_cases j <;> simp [eqv, toF, pathGraph_adj]
        · rw [heEdge e']
          fin_cases i <;> simp [eqv, toF, e₀, pathGraph_adj]
        · rw [heEdge e]
          fin_cases j <;> simp [eqv, toF, e₀, pathGraph_adj]
        · rw [heEdge e, heEdge e']
          simp [eqv, toF] }
  refine ⟨({0, 2} : Set (Fin 3)), inClassS_iff_exists_tree.mpr ⟨Fin 2, pathGraph 2, eIso,
    isTree_pathGraph.mpr (by simp), ?_⟩, ?_⟩
  · ext i
    simp only [Set.mem_image, subdivideBlackSet_def, Set.mem_range, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      fin_cases j <;> simp [eIso, eqv, toF]
    · intro hi
      rcases hi with rfl | rfl
      · exact ⟨.inl 0, ⟨0, rfl⟩, rfl⟩
      · exact ⟨.inl 1, ⟨1, rfl⟩, rfl⟩
  · ext i
    fin_cases i <;> simp

/-- Non-critical witness: the unpredominated `1`-edge tree `(P_2, ∅)` is not MBD critical since
Dominator wins immediately. -/
theorem not_isMBDCritical_pathGraph_two_empty :
    ¬ IsMBDCritical (pathGraph 2) (∅ : Set (Fin 2)) := by
  intro hCrit
  have hSt : StallerWins (pathGraph 2) ∅ := (isMBDCritical_iff.mp hCrit).1
  have h01 : (pathGraph 2).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
  have hDom : DominatorWins (pathGraph 2) ∅ := by
    rw [dominatorWins_iff]
    refine DominatorWinsFrom.step
      (fun v _ hsub ↦ Set.notMem_empty v (hsub (SimpleGraph.self_mem_closedNeighborSet _ v)))
      (fun u _ v _ hsub ↦ by
        have h0 : (0 : Fin 2) ∈ insert u ∅ := hsub (by
          fin_cases v
          · exact SimpleGraph.self_mem_closedNeighborSet _ 0
          · exact Or.inr h01.symm)
        have h1 : (1 : Fin 2) ∈ insert u ∅ := hsub (by
          fin_cases v
          · exact Or.inr h01
          · exact SimpleGraph.self_mem_closedNeighborSet _ 1)
        simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at h0 h1
        exact absurd (h0.trans h1.symm) (by decide))
      (fun u _ _ ↦ 1 - u)
      (fun u _ _ ↦ by fin_cases u <;> simp)
      (fun u _ _ ↦ by
        refine DominatorWinsFrom.done (dominatesOutside_iff.mpr fun v _ ↦ ?_)
        refine ⟨1 - u, ?_, by fin_cases u <;> simp⟩
        fin_cases u <;> fin_cases v
        · exact Or.inr h01
        · exact SimpleGraph.self_mem_closedNeighborSet _ 1
        · exact SimpleGraph.self_mem_closedNeighborSet _ 0
        · exact Or.inr h01.symm)
  exact hSt.not_dominatorWins hDom

end CriticalTrees

end Papers.arxiv_2503_11907
