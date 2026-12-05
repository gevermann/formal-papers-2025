module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takatora Suzuki and Momoko Hayamizu, "Which Phylogenetic Networks are Level-k Networks with
Additional Arcs? Structure and Algorithms", arXiv:2505.11947 (v1),
https://arxiv.org/abs/2505.11947v1. Original paper copyright (c) 2025 Takatora Suzuki and Momoko
Hayamizu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_11947/README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.RootedForest

/-!
# Subdigraph Decompositions and Rooted Binary Phylogenetic Networks

Subdigraphs (spanning, vertex-induced, and edge-induced), arc-partition decompositions, leaves,
reticulations, tier invariants, and rooted binary, almost-binary, and tree phylogenetic networks
for `arXiv:2505.11947v1` ("Which Phylogenetic Networks are Level-k Networks with Additional Arcs?
Structure and Algorithms").

## Main declarations

- `Papers.arxiv_2505_11947.arcFinset`, `Papers.arxiv_2505_11947.Subdigraph`,
  `Papers.arxiv_2505_11947.Subdigraph.induce`, `Papers.arxiv_2505_11947.ofSpanning`,
  `Papers.arxiv_2505_11947.edgeInduce`, `Papers.arxiv_2505_11947.IsDecomposition`
- `Papers.arxiv_2505_11947.IsPhylogeneticLeaf`, `Papers.arxiv_2505_11947.leafSet`,
  `Papers.arxiv_2505_11947.IsReticulation`, `Papers.arxiv_2505_11947.reticulationFinset`,
  `Papers.arxiv_2505_11947.reticulationCount`, `Papers.arxiv_2505_11947.tier`,
  `Papers.arxiv_2505_11947.tierInt`
- `Papers.arxiv_2505_11947.IsRootedBinaryPhylogeneticNetworkOn`,
  `Papers.arxiv_2505_11947.IsRootedBinaryPhylogeneticNetwork`,
  `Papers.arxiv_2505_11947.IsRootedBinaryPhylogeneticNetwork.root`,
  `Papers.arxiv_2505_11947.IsAlmostBinaryPhylogeneticNetworkOn`,
  `Papers.arxiv_2505_11947.IsAlmostBinaryPhylogeneticNetwork`,
  `Papers.arxiv_2505_11947.IsRootedBinaryPhylogeneticTreeOn`,
  `Papers.arxiv_2505_11947.IsRootedBinaryPhylogeneticTree`

## Source correspondence

- `takatora-counting.tex`:
  - Section 2 (lines 155–164): `Subdigraph`, `Subdigraph.induce`, `ofSpanning`, `edgeInduce`,
    `IsDecomposition`
  - Section 2.1 (lines 172–183): `IsPhylogeneticLeaf`, `leafSet`, `IsReticulation`,
    `IsRootedBinaryPhylogeneticNetworkOn`, `IsRootedBinaryPhylogeneticNetwork`,
    `IsRootedBinaryPhylogeneticTreeOn`, `IsRootedBinaryPhylogeneticTree`
  - Section 3 (line 419): `reticulationCount`, `tier`, `tierInt`,
    `IsRootedBinaryPhylogeneticNetwork.reticulationCount_eq_tier`,
    `IsRootedBinaryPhylogeneticNetwork.coe_reticulationCount_eq_tierInt`
  - Section 7 (line 938) & Section 2.1 `(P3)`: `IsAlmostBinaryPhylogeneticNetworkOn`,
    `IsAlmostBinaryPhylogeneticNetwork`

## Formalization notes

- Literal `(P2)`/`(P3)` in Section 2.1 omit `indeg_N(x) = 1` on leaves `x ∈ X` and permit internal
  vertices of degree `(1, 1)` or `(2, 2)` ("almost-binary" networks, Section 7 line 938), under
  which the identity `r(N) = |E(N)| - |V(N)| + 1` (Section 3 line 419) does not hold in general;
  `IsRootedBinaryPhylogeneticNetworkOn` formalizes standard binary phylogenetic degrees (`indeg = 1`
  on `X` and `{(1, 2), (2, 1)}` internally), while `IsAlmostBinaryPhylogeneticNetworkOn` records the
  relaxed internal degree condition `indeg ∈ {1, 2}` and `outdeg ∈ {1, 2}`.
-/

public section

namespace Papers.arxiv_2505_11947

open Digraph Finset Function Relation

/-! ### 1. Subdigraphs, Induced Subdigraphs, and Decompositions -/

section Subdigraph
variable {V : Type*}

/-- The finite set of directed arcs of a finite digraph `D`. -/
noncomputable def arcFinset [Fintype V] (D : Digraph V) : Finset (V × V) :=
  @Finset.filter (V × V) (fun e ↦ D.Adj e.1 e.2) (Classical.decPred _) Finset.univ
lemma arcFinset_def [Fintype V] (D : Digraph V) :
    arcFinset D =
      @Finset.filter (V × V) (fun e ↦ D.Adj e.1 e.2) (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] theorem mem_arcFinset_iff [Fintype V] {D : Digraph V} {e : V × V} :
    e ∈ arcFinset D ↔ D.Adj e.1 e.2 := by simp [arcFinset_def]
@[simp] theorem coe_arcFinset [Fintype V] (D : Digraph V) :
    (arcFinset D : Set (V × V)) = D.arcSet := by ext e; simp
@[simp] theorem card_arcFinset [Fintype V] (D : Digraph V) :
    (arcFinset D).card = D.arcCount := by
  rw [arcCount_def, ← Set.ncard_coe_finset, coe_arcFinset]
@[simp] theorem arcFinset_ofArcSet [Fintype V] (S : Finset (V × V)) :
    arcFinset (ofArcSet (S : Set (V × V))) = S := by ext e; simp
theorem ofArcSet_coe_arcFinset [Fintype V] (D : Digraph V) :
    ofArcSet (arcFinset D : Set (V × V)) = D := by simp

/-- A subdigraph `Z` of a digraph `N` with vertex set `verts` and arc relation `adj`. -/
@[ext] structure Subdigraph (N : Digraph V) where
  /-- The vertex set of the subdigraph. -/
  verts : Set V
  /-- The directed adjacency relation of the subdigraph. -/
  adj : V → V → Prop
  /-- Every arc of `Z` is an arc of `N`. -/
  adj_sub : ∀ {u v : V}, adj u v → N.Adj u v
  /-- The tail of every arc of `Z` belongs to `Z.verts`. -/
  edge_vert : ∀ {u v : V}, adj u v → u ∈ verts
  /-- The head of every arc of `Z` belongs to `Z.verts`. -/
  edge_vert_right : ∀ {u v : V}, adj u v → v ∈ verts

namespace Subdigraph
variable {N : Digraph V}

/-- Subdigraph inclusion ordered by vertex-set inclusion and arc inclusion. -/
instance instPartialOrder : PartialOrder (Subdigraph N) where
  le Z₁ Z₂ := Z₁.verts ⊆ Z₂.verts ∧ ∀ u v : V, Z₁.adj u v → Z₂.adj u v
  le_refl _ := ⟨Set.Subset.rfl, fun _ _ h ↦ h⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, fun u v h ↦ h₂₃.2 u v (h₁₂.2 u v h)⟩
  le_antisymm _ _ h₁₂ h₂₁ := Subdigraph.ext (Set.Subset.antisymm h₁₂.1 h₂₁.1)
    (funext₂ fun u v ↦ propext ⟨h₁₂.2 u v, h₂₁.2 u v⟩)

lemma le_def {Z₁ Z₂ : Subdigraph N} :
    Z₁ ≤ Z₂ ↔ Z₁.verts ⊆ Z₂.verts ∧ ∀ u v : V, Z₁.adj u v → Z₂.adj u v := .rfl

/-- A subdigraph `Z` of `N` is spanning if `Z.verts = Set.univ`. -/
def IsSpanning (Z : Subdigraph N) : Prop := Z.verts = Set.univ
lemma isSpanning_def (Z : Subdigraph N) : Z.IsSpanning = (Z.verts = Set.univ) := by rfl
@[simp, grind =] theorem isSpanning_iff {Z : Subdigraph N} :
    Z.IsSpanning ↔ Z.verts = Set.univ := .rfl

/-- The spanning `Digraph V` retaining all vertices of `V` and the directed arcs of `Z`. -/
def spanningCoe (Z : Subdigraph N) : Digraph V where Adj := Z.adj
lemma spanningCoe_def (Z : Subdigraph N) : Z.spanningCoe = ⟨Z.adj⟩ := by rfl
@[simp, grind =] theorem spanningCoe_adj (Z : Subdigraph N) (u v : V) :
    Z.spanningCoe.Adj u v ↔ Z.adj u v := .rfl
/-- `Z.spanningCoe` is a spanning subdigraph of `N`. -/
theorem spanningCoe_le (Z : Subdigraph N) : Z.spanningCoe ≤ N := fun _ _ h ↦ Z.adj_sub h

/-- The directed arc set `{(u, v) | Z.adj u v}` of a subdigraph `Z`. -/
def edgeSet (Z : Subdigraph N) : Set (V × V) := {e | Z.adj e.1 e.2}
lemma edgeSet_def (Z : Subdigraph N) : Z.edgeSet = {e | Z.adj e.1 e.2} := by rfl
@[simp, grind =] theorem mem_edgeSet_iff {Z : Subdigraph N} {e : V × V} :
    e ∈ Z.edgeSet ↔ Z.adj e.1 e.2 := .rfl
/-- Every arc of `Z` lies in `N.arcSet`. -/
theorem edgeSet_subset_arcSet (Z : Subdigraph N) : Z.edgeSet ⊆ N.arcSet := fun _ he ↦ Z.adj_sub he
@[simp] theorem arcSet_spanningCoe (Z : Subdigraph N) : Z.spanningCoe.arcSet = Z.edgeSet := by
  ext e; simp

/-- The finite set of directed arcs of `Z` on a finite vertex type `V`. -/
noncomputable def edgeFinset [Fintype V] (Z : Subdigraph N) : Finset (V × V) :=
  @Finset.filter (V × V) (fun e ↦ Z.adj e.1 e.2) (Classical.decPred _) Finset.univ
lemma edgeFinset_def [Fintype V] (Z : Subdigraph N) :
    Z.edgeFinset =
      @Finset.filter (V × V) (fun e ↦ Z.adj e.1 e.2) (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] theorem mem_edgeFinset_iff [Fintype V] {Z : Subdigraph N} {e : V × V} :
    e ∈ Z.edgeFinset ↔ Z.adj e.1 e.2 := by simp [edgeFinset_def]
@[simp] theorem coe_edgeFinset [Fintype V] (Z : Subdigraph N) :
    (Z.edgeFinset : Set (V × V)) = Z.edgeSet := by ext e; simp

/-- The number of directed arcs in `Z`. -/
noncomputable def edgeCount [Fintype V] (Z : Subdigraph N) : ℕ := Z.edgeFinset.card
lemma edgeCount_def [Fintype V] (Z : Subdigraph N) : Z.edgeCount = Z.edgeFinset.card := by rfl
/-- `Z.edgeCount` equals `Z.edgeSet.ncard`. -/
theorem edgeCount_eq_ncard [Fintype V] (Z : Subdigraph N) : Z.edgeCount = Z.edgeSet.ncard := by
  rw [edgeCount_def, ← Set.ncard_coe_finset, coe_edgeFinset]
@[simp] theorem arcCount_spanningCoe [Fintype V] (Z : Subdigraph N) :
    Z.spanningCoe.arcCount = Z.edgeCount := by
  rw [arcCount_def, arcSet_spanningCoe, edgeCount_eq_ncard]

/-- The underlying undirected simple graph of a subdigraph `Z` on `Z.verts`. -/
def toSimpleGraph (Z : Subdigraph N) : SimpleGraph Z.verts where
  Adj x y := x ≠ y ∧ (Z.adj x.1 y.1 ∨ Z.adj y.1 x.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
lemma toSimpleGraph_def (Z : Subdigraph N) :
    Z.toSimpleGraph =
      { Adj := fun x y ↦ x ≠ y ∧ (Z.adj x.1 y.1 ∨ Z.adj y.1 x.1)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl
@[simp, grind =] theorem toSimpleGraph_adj (Z : Subdigraph N) (x y : Z.verts) :
    Z.toSimpleGraph.Adj x y ↔ x ≠ y ∧ (Z.adj x.1 y.1 ∨ Z.adj y.1 x.1) := .rfl

/-- A subdigraph `Z` is weakly connected if `Z.toSimpleGraph.Connected`. -/
def Connected (Z : Subdigraph N) : Prop := Z.toSimpleGraph.Connected
lemma connected_def (Z : Subdigraph N) : Z.Connected = Z.toSimpleGraph.Connected := by rfl
@[simp, grind =] theorem connected_iff {Z : Subdigraph N} :
    Z.Connected ↔ Z.toSimpleGraph.Connected := .rfl

/-- The subdigraph of `N` vertex-induced on `U : Set V`. -/
def induce (N : Digraph V) (U : Set V) : Subdigraph N where
  verts := U
  adj u v := u ∈ U ∧ v ∈ U ∧ N.Adj u v
  adj_sub h := h.2.2
  edge_vert h := h.1
  edge_vert_right h := h.2.1
lemma induce_def (N : Digraph V) (U : Set V) :
    induce N U =
      { verts := U
        adj := fun u v ↦ u ∈ U ∧ v ∈ U ∧ N.Adj u v
        adj_sub := fun h ↦ h.2.2
        edge_vert := fun h ↦ h.1
        edge_vert_right := fun h ↦ h.2.1 } := by rfl
@[simp] theorem verts_induce (N : Digraph V) (U : Set V) : (induce N U).verts = U := by rfl
@[simp, grind =] theorem adj_induce (N : Digraph V) (U : Set V) (u v : V) :
    (induce N U).adj u v ↔ u ∈ U ∧ v ∈ U ∧ N.Adj u v := .rfl
/-- Monotonicity of vertex-induced subdigraphs with respect to vertex-set inclusion. -/
theorem induce_mono {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) : induce N U₁ ≤ induce N U₂ :=
  ⟨h, fun _ _ hadj ↦ ⟨h hadj.1, h hadj.2.1, hadj.2.2⟩⟩
/-- Every subdigraph `Z` is contained in the subdigraph vertex-induced by `Z.verts`. -/
theorem le_induce_verts (Z : Subdigraph N) : Z ≤ induce N Z.verts :=
  ⟨Set.Subset.rfl, fun _ _ hadj ↦ ⟨Z.edge_vert hadj, Z.edge_vert_right hadj, Z.adj_sub hadj⟩⟩
/-- Undirected adjacency in `(induce N U).toSimpleGraph` agrees with `N.toSimpleGraphInclusive`. -/
theorem toSimpleGraph_induce_adj (N : Digraph V) (U : Set V) (x y : (induce N U).verts) :
    (induce N U).toSimpleGraph.Adj x y ↔ N.toSimpleGraphInclusive.Adj x.1 y.1 := by
  have hx : x.1 ∈ U := x.2
  have hy : y.1 ∈ U := y.2
  simp [toSimpleGraph_adj, SimpleGraph.fromRel_adj, Digraph.toSimpleGraphInclusive, Subtype.ext_iff,
    hx, hy]

end Subdigraph

/-- View a spanning subdigraph `G ≤ N` as an element of `Subdigraph N` with `verts = Set.univ`. -/
def ofSpanning (N G : Digraph V) (h : G ≤ N) : Subdigraph N where
  verts := Set.univ; adj := G.Adj; adj_sub huv := h huv
  edge_vert _ := Set.mem_univ _; edge_vert_right _ := Set.mem_univ _
lemma ofSpanning_def (N G : Digraph V) (h : G ≤ N) :
    ofSpanning N G h =
      ⟨Set.univ, G.Adj, fun huv ↦ h huv, fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩ := by rfl
@[simp] theorem verts_ofSpanning (N G : Digraph V) (h : G ≤ N) :
    (ofSpanning N G h).verts = Set.univ := by rfl
@[simp, grind =] theorem adj_ofSpanning (N G : Digraph V) (h : G ≤ N) (u v : V) :
    (ofSpanning N G h).adj u v ↔ G.Adj u v := .rfl
/-- Every `ofSpanning N G h` is spanning on `N`. -/
theorem isSpanning_ofSpanning (N G : Digraph V) (h : G ≤ N) :
    (ofSpanning N G h).IsSpanning := by simp
@[simp] theorem spanningCoe_ofSpanning (N G : Digraph V) (h : G ≤ N) :
    (ofSpanning N G h).spanningCoe = G := by ext u v; simp
@[simp] theorem edgeSet_ofSpanning (N G : Digraph V) (h : G ≤ N) :
    (ofSpanning N G h).edgeSet = G.arcSet := by ext e; simp
@[simp] theorem edgeFinset_ofSpanning [Fintype V] (N G : Digraph V) (h : G ≤ N) :
    (ofSpanning N G h).edgeFinset = arcFinset G := by ext e; simp
@[simp] theorem edgeCount_ofSpanning [Fintype V] (N G : Digraph V) (h : G ≤ N) :
    (ofSpanning N G h).edgeCount = G.arcCount := by
  rw [Subdigraph.edgeCount_def, edgeFinset_ofSpanning, card_arcFinset]

/-- The subdigraph `N[S]` edge-induced by `S : Set (V × V)`. -/
def edgeInduce (N : Digraph V) (S : Set (V × V)) : Subdigraph N where
  verts := {v | ∃ u, (N.Adj v u ∧ (v, u) ∈ S) ∨ (N.Adj u v ∧ (u, v) ∈ S)}
  adj u v := N.Adj u v ∧ (u, v) ∈ S
  adj_sub h := h.1; edge_vert {_ v} h := ⟨v, .inl h⟩; edge_vert_right {u _} h := ⟨u, .inr h⟩
lemma edgeInduce_def (N : Digraph V) (S : Set (V × V)) :
    edgeInduce N S =
      { verts := {v | ∃ u, (N.Adj v u ∧ (v, u) ∈ S) ∨ (N.Adj u v ∧ (u, v) ∈ S)}
        adj := fun u v ↦ N.Adj u v ∧ (u, v) ∈ S
        adj_sub := fun h ↦ h.1, edge_vert := fun {_ v} h ↦ ⟨v, .inl h⟩
        edge_vert_right := fun {u _} h ↦ ⟨u, .inr h⟩ } := by rfl
@[simp] theorem verts_edgeInduce (N : Digraph V) (S : Set (V × V)) :
    (edgeInduce N S).verts =
      {v | ∃ u, (N.Adj v u ∧ (v, u) ∈ S) ∨ (N.Adj u v ∧ (u, v) ∈ S)} := by rfl
@[simp, grind =] theorem adj_edgeInduce (N : Digraph V) (S : Set (V × V)) (u v : V) :
    (edgeInduce N S).adj u v ↔ N.Adj u v ∧ (u, v) ∈ S := .rfl
/-- The edge set of `edgeInduce N S` is `N.arcSet ∩ S`. -/
theorem edgeSet_edgeInduce (N : Digraph V) (S : Set (V × V)) :
    (edgeInduce N S).edgeSet = N.arcSet ∩ S := by ext e; simp [mem_arcSet_iff]
@[simp] theorem edgeSet_edgeInduce_of_subset {N : Digraph V} {S : Set (V × V)} (hS : S ⊆ N.arcSet) :
    (edgeInduce N S).edgeSet = S := by
  rw [edgeSet_edgeInduce, Set.inter_eq_self_of_subset_right hS]
/-- Characterization of when `edgeInduce N S` spans all vertices of `V`. -/
theorem isSpanning_edgeInduce_iff {N : Digraph V} {S : Set (V × V)} :
    (edgeInduce N S).IsSpanning ↔
      ∀ v : V, ∃ u : V, (N.Adj v u ∧ (v, u) ∈ S) ∨ (N.Adj u v ∧ (u, v) ∈ S) := by
  rw [Subdigraph.isSpanning_iff, verts_edgeInduce, Set.eq_univ_iff_forall]; rfl
@[simp] theorem spanningCoe_edgeInduce_of_subset {N : Digraph V} {S : Set (V × V)}
    (hS : S ⊆ N.arcSet) : (edgeInduce N S).spanningCoe = ofArcSet S := by
  ext u v
  simp only [Subdigraph.spanningCoe_adj, adj_edgeInduce, ofArcSet_adj, and_iff_right_iff_imp]
  exact fun h ↦ hS h
/-- For `G ≤ N`, `(edgeInduce N G.arcSet).spanningCoe` equals `G`. -/
theorem spanningCoe_edgeInduce_arcSet_of_le {N G : Digraph V} (h : G ≤ N) :
    (edgeInduce N G.arcSet).spanningCoe = G := by
  rw [spanningCoe_edgeInduce_of_subset (fun _ he ↦ h he), ofArcSet_arcSet]
/-- Monotonicity of edge-induced subdigraphs with respect to arc-set inclusion. -/
theorem edgeInduce_mono {N : Digraph V} {S₁ S₂ : Set (V × V)} (h : S₁ ⊆ S₂) :
    edgeInduce N S₁ ≤ edgeInduce N S₂ :=
  ⟨fun _ ⟨u, hu⟩ ↦ ⟨u, hu.imp (fun h₁ ↦ ⟨h₁.1, h h₁.2⟩) (fun h₂ ↦ ⟨h₂.1, h h₂.2⟩)⟩,
    fun _ _ hadj ↦ ⟨hadj.1, h hadj.2⟩⟩

/-- A decomposition of `N` is a partition of `N.arcSet` into edge sets of nonempty edge-induced
subdigraphs. -/
def IsDecomposition (N : Digraph V) (𝒟 : Set (Subdigraph N)) : Prop :=
  N.arcSet.Nonempty ∧ (∀ H ∈ 𝒟, ∃ S ⊆ N.arcSet, S.Nonempty ∧ H = edgeInduce N S) ∧
    𝒟.PairwiseDisjoint Subdigraph.edgeSet ∧ ⋃ H ∈ 𝒟, H.edgeSet = N.arcSet
lemma isDecomposition_def (N : Digraph V) (𝒟 : Set (Subdigraph N)) :
    IsDecomposition N 𝒟 = (N.arcSet.Nonempty ∧
      (∀ H ∈ 𝒟, ∃ S ⊆ N.arcSet, S.Nonempty ∧ H = edgeInduce N S) ∧
      𝒟.PairwiseDisjoint Subdigraph.edgeSet ∧ ⋃ H ∈ 𝒟, H.edgeSet = N.arcSet) := by rfl
theorem isDecomposition_iff {N : Digraph V} {𝒟 : Set (Subdigraph N)} :
    IsDecomposition N 𝒟 ↔ N.arcSet.Nonempty ∧
      (∀ H ∈ 𝒟, ∃ S ⊆ N.arcSet, S.Nonempty ∧ H = edgeInduce N S) ∧
      𝒟.PairwiseDisjoint Subdigraph.edgeSet ∧ ⋃ H ∈ 𝒟, H.edgeSet = N.arcSet := .rfl

namespace IsDecomposition
variable {N : Digraph V} {𝒟 : Set (Subdigraph N)}

/-- A decomposed digraph has at least one directed arc. -/
theorem arcSet_nonempty (h : IsDecomposition N 𝒟) : N.arcSet.Nonempty := h.1
/-- Every member of a decomposition is edge-induced by a nonempty subset of `N.arcSet`. -/
theorem exists_edgeInduce (h : IsDecomposition N 𝒟) {H : Subdigraph N} (hH : H ∈ 𝒟) :
    ∃ S ⊆ N.arcSet, S.Nonempty ∧ H = edgeInduce N S := h.2.1 H hH
/-- Distinct members of a decomposition have disjoint edge sets. -/
theorem pairwiseDisjoint_edgeSet (h : IsDecomposition N 𝒟) :
    𝒟.PairwiseDisjoint Subdigraph.edgeSet := h.2.2.1
/-- The edge sets of a decomposition cover `N.arcSet`. -/
theorem biUnion_edgeSet (h : IsDecomposition N 𝒟) : ⋃ H ∈ 𝒟, H.edgeSet = N.arcSet := h.2.2.2
/-- Every subdigraph in a decomposition has a nonempty edge set. -/
theorem edgeSet_nonempty (h : IsDecomposition N 𝒟) {H : Subdigraph N} (hH : H ∈ 𝒟) :
    H.edgeSet.Nonempty := by
  obtain ⟨S, hS, hne, rfl⟩ := h.exists_edgeInduce hH; rwa [edgeSet_edgeInduce_of_subset hS]
/-- Every subdigraph in a decomposition is edge-induced by its own edge set. -/
theorem edgeInduce_edgeSet (h : IsDecomposition N 𝒟) {H : Subdigraph N} (hH : H ∈ 𝒟) :
    edgeInduce N H.edgeSet = H := by
  obtain ⟨S, hS, -, rfl⟩ := h.exists_edgeInduce hH; rw [edgeSet_edgeInduce_of_subset hS]
/-- Each arc of `N` belongs to the edge set of a unique member of a decomposition `𝒟`. -/
theorem existsUnique_mem_edgeSet (h : IsDecomposition N 𝒟) {e : V × V} (he : e ∈ N.arcSet) :
    ∃! H : Subdigraph N, H ∈ 𝒟 ∧ e ∈ H.edgeSet := by
  obtain ⟨H, hH, heH⟩ := Set.mem_iUnion₂.mp (h.biUnion_edgeSet.symm ▸ he)
  exact ⟨H, ⟨hH, heH⟩, fun H' ⟨hH', heH'⟩ ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (h.pairwiseDisjoint_edgeSet hH' hH hne) heH' heH⟩

end IsDecomposition

end Subdigraph

/-! ### 2. Rooted Binary Phylogenetic Networks, Reticulations, and Tier -/

section PhylogeneticNetworks
variable {V : Type*} [Fintype V]

/-- A vertex `v` is a leaf of a finite digraph `N` if `N.outDegree v = 0`. -/
def IsPhylogeneticLeaf (N : Digraph V) (v : V) : Prop := N.outDegree v = 0
lemma isPhylogeneticLeaf_def (N : Digraph V) (v : V) :
    IsPhylogeneticLeaf N v = (N.outDegree v = 0) := by rfl
@[simp, grind =] theorem isPhylogeneticLeaf_iff {N : Digraph V} {v : V} :
    IsPhylogeneticLeaf N v ↔ N.outDegree v = 0 := .rfl
/-- A vertex is a phylogenetic leaf if and only if it is a sink. -/
theorem isPhylogeneticLeaf_iff_isSink {N : Digraph V} {v : V} :
    IsPhylogeneticLeaf N v ↔ N.IsSink v := isSink_iff_outDegree_eq_zero.symm

/-- The leaf set `{v | N.outDegree v = 0}` of a finite digraph `N`. -/
def leafSet (N : Digraph V) : Set V := {v | N.outDegree v = 0}
lemma leafSet_def (N : Digraph V) : leafSet N = {v | N.outDegree v = 0} := by rfl
@[simp, grind =] theorem mem_leafSet_iff {N : Digraph V} {v : V} :
    v ∈ leafSet N ↔ N.outDegree v = 0 := .rfl

/-- A vertex `v` is a reticulation of `N` if `N.inDegree v = 2` and `N.outDegree v = 1`. -/
def IsReticulation (N : Digraph V) (v : V) : Prop := N.inDegree v = 2 ∧ N.outDegree v = 1
lemma isReticulation_def (N : Digraph V) (v : V) :
    IsReticulation N v = (N.inDegree v = 2 ∧ N.outDegree v = 1) := by rfl
@[simp, grind =] theorem isReticulation_iff {N : Digraph V} {v : V} :
    IsReticulation N v ↔ N.inDegree v = 2 ∧ N.outDegree v = 1 := .rfl

/-- The `Finset` of reticulation vertices of `N`. -/
noncomputable def reticulationFinset (N : Digraph V) : Finset V :=
  @Finset.filter V (fun v ↦ IsReticulation N v) (Classical.decPred _) Finset.univ
lemma reticulationFinset_def (N : Digraph V) :
    reticulationFinset N =
      @Finset.filter V (fun v ↦ IsReticulation N v) (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] theorem mem_reticulationFinset_iff {N : Digraph V} {v : V} :
    v ∈ reticulationFinset N ↔ IsReticulation N v := by simp [reticulationFinset_def]

/-- The reticulation number `r(N)` of a finite digraph `N`. -/
noncomputable def reticulationCount (N : Digraph V) : ℕ := (reticulationFinset N).card
lemma reticulationCount_def (N : Digraph V) :
    reticulationCount N = (reticulationFinset N).card := by rfl

/-- The natural-number tier `|E(N)| + 1 - |V(N)|` of a finite digraph `N`. -/
noncomputable def tier (N : Digraph V) : ℕ := N.arcCount + 1 - Fintype.card V
lemma tier_def (N : Digraph V) : tier N = N.arcCount + 1 - Fintype.card V := by rfl

/-- The integer-valued tier `|E(N)| - |V(N)| + 1` of a finite digraph `N`. -/
noncomputable def tierInt (N : Digraph V) : ℤ := (N.arcCount : ℤ) - Fintype.card V + 1
lemma tierInt_def (N : Digraph V) : tierInt N = (N.arcCount : ℤ) - Fintype.card V + 1 := by rfl

/-- When `|V| ≤ |E(N)| + 1`, `tier N` casts to `tierInt N`. -/
theorem coe_tier_eq_tierInt {N : Digraph V} (h : Fintype.card V ≤ N.arcCount + 1) :
    (tier N : ℤ) = tierInt N := by rw [tier_def, tierInt_def]; omega

/-- In any finite digraph with at most one vertex of in-degree zero, `r(N) ≤ |E(N)| - |V(N)| + 1`.
-/
theorem reticulationCount_le_tierInt_of_subsingleton_inDegree_zero {N : Digraph V}
    (hsrc : ∀ u v : V, N.inDegree u = 0 → N.inDegree v = 0 → u = v) :
    (reticulationCount N : ℤ) ≤ tierInt N := by
  classical
  let Src : Finset V := Finset.univ.filter (fun v ↦ N.inDegree v = 0)
  have hSrc_le : Src.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦
    hsrc u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hRet_eq : reticulationCount N = (Finset.univ.filter fun v ↦ IsReticulation N v).card := by
    rw [reticulationCount_def, reticulationFinset_def]
  have hsum : Fintype.card V + reticulationCount N ≤ N.arcCount + Src.card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones, hRet_eq, ← sum_inDegree_eq_arcCount,
      Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases h0 : N.inDegree v = 0
    · have hnr : ¬ IsReticulation N v := fun h ↦ by have := h.1; omega
      rw [ite_eq_left h0, ite_eq_right hnr, h0]
    · rw [ite_eq_right h0]
      by_cases hr : IsReticulation N v
      · rw [ite_eq_left hr, hr.1]
      · rw [ite_eq_right hr]; omega
  rw [tierInt_def]; omega

lemma reflTransGen_of_unique_inDegree_zero {D : Digraph V} (hacyc : D.IsAcyclic) {r : V}
    (huniq : ∀ v : V, D.inDegree v = 0 → v = r) (v : V) : ReflTransGen D.Adj r v := by
  have hwf : WellFounded (TransGen D.Adj) := by
    have : IsTrans V (TransGen D.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
    have : Std.Irrefl (TransGen D.Adj) := ⟨hacyc⟩
    exact Finite.wellFounded_of_trans_of_irrefl (TransGen D.Adj)
  induction v using hwf.induction with
  | h x ih =>
    by_cases hx : D.inDegree x = 0
    · rw [huniq x hx]
    · obtain ⟨u, hux⟩ := inDegree_pos_iff.mp (Nat.pos_of_ne_zero hx)
      exact (ih u (.single hux)).tail hux

/-- Handshaking identity `r(D) + |V| = |E(D)| + 1` when `r` has in-degree `0`, all other vertices
have in-degree `1` or `2`, and reticulations coincide with in-degree-`2` vertices. -/
theorem count_inDegree_two_add_card_eq_arcCount_add_one {D : Digraph V} {r : V}
    (hr : D.inDegree r = 0) (hrest : ∀ v : V, v ≠ r → D.inDegree v = 1 ∨ D.inDegree v = 2)
    (hret : ∀ v : V, IsReticulation D v ↔ D.inDegree v = 2) :
    reticulationCount D + Fintype.card V = D.arcCount + 1 := by
  classical
  have hRet_eq : reticulationCount D = ∑ v : V, if D.inDegree v = 2 then 1 else 0 := by
    rw [reticulationCount_def, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    have hfilt : reticulationFinset D = Finset.univ.filter (fun v ↦ D.inDegree v = 2) := by
      ext v; rw [mem_reticulationFinset_iff, Finset.mem_filter, hret]; simp
    rw [hfilt, Finset.sum_filter]
  have hsum : ∑ v : V, (D.inDegree v + if v = r then 1 else 0) =
      ∑ v : V, (1 + if D.inDegree v = 2 then 1 else 0) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hvr : v = r
    · subst hvr; simp [hr]
    · rcases hrest v hvr with h1 | h2
      · simp [hvr, h1]
      · simp [hvr, h2]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_inDegree_eq_arcCount] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one] at hsum
  rw [hRet_eq]; omega

/-- A nonempty finite digraph is a rooted tree if and only if it is acyclic with a unique vertex of
in-degree `0` and all vertices of in-degree at most `1`. -/
theorem isRootedTree_iff_isAcyclic_and_existsUnique_inDegree_zero {D : Digraph V} :
    (Nonempty V ∧ D.IsRootedTree) ↔
      D.IsAcyclic ∧ (∃! r : V, D.inDegree r = 0) ∧ ∀ v : V, D.inDegree v ≤ 1 := by
  constructor
  · rintro ⟨_, hT⟩
    refine ⟨hT.isAcyclic, ?_, hT.isRootedForest.inDegree_le_one⟩
    obtain ⟨r, ⟨hr_src, -⟩, -⟩ := hT.existsUnique_root
    refine ⟨r, isSource_iff_inDegree_eq_zero.mp hr_src, ?_⟩
    classical
    have harc := hT.isRootedForest.arcCount_eq_card_nonSources
    have htree := hT.arcCount_add_one_eq_card
    have hpart := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (p := fun v : V ↦ D.IsSource v)
    have hconv : (@Finset.filter V (fun v ↦ ¬ D.IsSource v) (Classical.decPred _) Finset.univ) =
        Finset.univ.filter (fun v ↦ ¬ D.IsSource v) := by ext v; simp
    have hconv_src : (Finset.univ.filter fun v : V ↦ D.IsSource v).card = 1 := by
      rw [hconv] at harc; rw [Finset.card_univ] at hpart; omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hconv_src
    have hru : r = u :=
      Finset.mem_singleton.mp (hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_src⟩)
    exact fun s hs0 ↦ (Finset.mem_singleton.mp
      (hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ s, isSource_iff_inDegree_eq_zero.mpr hs0⟩)).trans
      hru.symm
  · rintro ⟨hacyc, ⟨r, hr0, huniq⟩, hle1⟩
    have hne : Nonempty V := ⟨r⟩
    have hqsc : D.IsQuasiStronglyConnected :=
      isQuasiStronglyConnected_iff.mpr ⟨r, reflTransGen_of_unique_inDegree_zero hacyc huniq⟩
    have hconn : D.toSimpleGraphInclusive.Connected :=
      { preconnected := hqsc.preconnected, nonempty := hne }
    have hrest : ∀ v : V, v ≠ r → D.inDegree v = 1 ∨ D.inDegree v = 2 := fun v hvr ↦ by
      have := mt (huniq v) hvr; have := hle1 v; left; omega
    have hret_false : ∀ v : V, IsReticulation D v ↔ D.inDegree v = 2 := fun v ↦ by
      have := hle1 v; simp only [isReticulation_iff]; omega
    have harc_card : D.arcCount + 1 = Fintype.card V := by
      have h0 : reticulationCount D = 0 := by
        rw [reticulationCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v; rw [mem_reticulationFinset_iff, hret_false]; have := hle1 v; omega
      have := count_inDegree_two_add_card_eq_arcCount_add_one hr0 hrest hret_false; omega
    have horient : D.IsOrientationOf D.toSimpleGraphInclusive :=
      isOrientationOf_iff.mpr ⟨hacyc.isOriented, rfl⟩
    have hedge_card : Nat.card D.toSimpleGraphInclusive.edgeSet + 1 = Nat.card V := by
      classical
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
        ← horient.arcCount_eq_card_edgeFinset, Nat.card_eq_fintype_card]
      exact harc_card
    have hsub : ∀ v : V, (D.inNeighborSet v).Subsingleton := fun v u₁ hu₁ u₂ hu₂ ↦ by
      by_contra hne_u
      have hpair : ({u₁, u₂} : Set V) ⊆ D.inNeighborSet v := fun z hz ↦ by
        rcases hz with rfl | rfl <;> assumption
      have h2 : 2 ≤ D.inDegree v := by
        rw [inDegree_def, ← Set.ncard_pair hne_u]; exact Set.ncard_le_ncard hpair (Set.toFinite _)
      have := hle1 v; omega
    exact ⟨hne, isRootedTree_iff.mpr ⟨isOrientedTree_iff.mpr
      ⟨hacyc.isOriented, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hedge_card⟩⟩, hsub⟩⟩

/-- Rooted binary phylogenetic network on leaf set `X`. -/
def IsRootedBinaryPhylogeneticNetworkOn (N : Digraph V) (X : Set V) : Prop :=
  X.Nonempty ∧ N.IsAcyclic ∧
    (∃! ρ : V, N.inDegree ρ = 0 ∧ (N.outDegree ρ = 1 ∨ N.outDegree ρ = 2)) ∧
    (leafSet N = X ∧ ∀ x ∈ X, N.inDegree x = 1) ∧
    ∀ v : V, v ∉ X → ¬ (N.inDegree v = 0 ∧ (N.outDegree v = 1 ∨ N.outDegree v = 2)) →
      (N.inDegree v = 1 ∧ N.outDegree v = 2) ∨ (N.inDegree v = 2 ∧ N.outDegree v = 1)
lemma isRootedBinaryPhylogeneticNetworkOn_def (N : Digraph V) (X : Set V) :
    IsRootedBinaryPhylogeneticNetworkOn N X = (X.Nonempty ∧ N.IsAcyclic ∧
      (∃! ρ : V, N.inDegree ρ = 0 ∧ (N.outDegree ρ = 1 ∨ N.outDegree ρ = 2)) ∧
      (leafSet N = X ∧ ∀ x ∈ X, N.inDegree x = 1) ∧
      ∀ v : V, v ∉ X → ¬ (N.inDegree v = 0 ∧ (N.outDegree v = 1 ∨ N.outDegree v = 2)) →
        (N.inDegree v = 1 ∧ N.outDegree v = 2) ∨
          (N.inDegree v = 2 ∧ N.outDegree v = 1)) := by rfl

/-- Rooted binary phylogenetic network on its own leaf set `leafSet N`. -/
def IsRootedBinaryPhylogeneticNetwork (N : Digraph V) : Prop :=
  IsRootedBinaryPhylogeneticNetworkOn N (leafSet N)
lemma isRootedBinaryPhylogeneticNetwork_def (N : Digraph V) :
    IsRootedBinaryPhylogeneticNetwork N =
      IsRootedBinaryPhylogeneticNetworkOn N (leafSet N) := by rfl
theorem isRootedBinaryPhylogeneticNetworkOn_iff {N : Digraph V} {X : Set V} :
    IsRootedBinaryPhylogeneticNetworkOn N X ↔
      IsRootedBinaryPhylogeneticNetwork N ∧ leafSet N = X := by
  rw [isRootedBinaryPhylogeneticNetwork_def]
  exact ⟨fun h ↦ ⟨h.2.2.2.1.1.symm ▸ h, h.2.2.2.1.1⟩, fun ⟨h, hX⟩ ↦ hX ▸ h⟩

namespace IsRootedBinaryPhylogeneticNetwork
variable {N : Digraph V}

/-- The leaf set of a rooted binary phylogenetic network is nonempty. -/
theorem leafSet_nonempty (hN : IsRootedBinaryPhylogeneticNetwork N) : (leafSet N).Nonempty := hN.1
/-- Every rooted binary phylogenetic network is directed acyclic. -/
theorem isAcyclic (hN : IsRootedBinaryPhylogeneticNetwork N) : N.IsAcyclic := hN.2.1
/-- Existence and uniqueness of the root vertex of `N`. -/
theorem existsUnique_root (hN : IsRootedBinaryPhylogeneticNetwork N) :
    ∃! ρ : V, N.inDegree ρ = 0 ∧ (N.outDegree ρ = 1 ∨ N.outDegree ρ = 2) := hN.2.2.1
/-- Every leaf of `N` has in-degree `1`. -/
theorem inDegree_of_mem_leafSet (hN : IsRootedBinaryPhylogeneticNetwork N) {x : V}
    (hx : x ∈ leafSet N) : N.inDegree x = 1 := hN.2.2.2.1.2 x hx

/-- The unique root vertex `ρ` of a rooted binary phylogenetic network `N`. -/
noncomputable def root (hN : IsRootedBinaryPhylogeneticNetwork N) : V :=
  hN.existsUnique_root.choose
/-- Degree specification of `hN.root`. -/
theorem root_spec (hN : IsRootedBinaryPhylogeneticNetwork N) :
    N.inDegree hN.root = 0 ∧ (N.outDegree hN.root = 1 ∨ N.outDegree hN.root = 2) :=
  hN.existsUnique_root.choose_spec.1
@[simp] theorem inDegree_root (hN : IsRootedBinaryPhylogeneticNetwork N) :
    N.inDegree hN.root = 0 := hN.root_spec.1
theorem outDegree_root (hN : IsRootedBinaryPhylogeneticNetwork N) :
    N.outDegree hN.root = 1 ∨ N.outDegree hN.root = 2 := hN.root_spec.2
/-- A vertex of `N` has in-degree `0` if and only if it equals `hN.root`. -/
theorem inDegree_eq_zero_iff (hN : IsRootedBinaryPhylogeneticNetwork N) {v : V} :
    N.inDegree v = 0 ↔ v = hN.root := by
  refine ⟨fun hv0 ↦ ?_, fun h ↦ h ▸ hN.inDegree_root⟩
  have hvX : v ∉ leafSet N := fun hx ↦ by have := hN.inDegree_of_mem_leafSet hx; omega
  refine hN.existsUnique_root.choose_spec.2 v ?_
  by_contra hnot; rcases hN.2.2.2.2 v hvX hnot with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
theorem root_notMem_leafSet (hN : IsRootedBinaryPhylogeneticNetwork N) :
    hN.root ∉ leafSet N := by
  rw [mem_leafSet_iff]; rcases hN.outDegree_root with h1 | h2 <;> omega
/-- Every internal non-root vertex of `N` has degree `(1, 2)` or `(2, 1)`. -/
theorem internal_degrees (hN : IsRootedBinaryPhylogeneticNetwork N) {v : V}
    (hvX : v ∉ leafSet N) (hvρ : v ≠ hN.root) :
    (N.inDegree v = 1 ∧ N.outDegree v = 2) ∨ (N.inDegree v = 2 ∧ N.outDegree v = 1) :=
  hN.2.2.2.2 v hvX fun ⟨h0, _⟩ ↦ hvρ (hN.inDegree_eq_zero_iff.mp h0)
/-- Every vertex of `N` has in-degree at most `2`. -/
theorem inDegree_le_two (hN : IsRootedBinaryPhylogeneticNetwork N) (v : V) :
    N.inDegree v ≤ 2 := by
  by_cases hvρ : v = hN.root
  · subst hvρ; simp [hN.inDegree_root]
  · by_cases hvX : v ∈ leafSet N
    · have := hN.inDegree_of_mem_leafSet hvX; omega
    · rcases hN.internal_degrees hvX hvρ with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
/-- Every vertex of `N` has out-degree at most `2`. -/
theorem outDegree_le_two (hN : IsRootedBinaryPhylogeneticNetwork N) (v : V) :
    N.outDegree v ≤ 2 := by
  by_cases hvρ : v = hN.root
  · subst hvρ; rcases hN.outDegree_root with h1 | h2 <;> omega
  · by_cases hvX : v ∈ leafSet N
    · rw [mem_leafSet_iff.mp hvX]; omega
    · rcases hN.internal_degrees hvX hvρ with ⟨_, h2⟩ | ⟨_, h1⟩ <;> omega
/-- In a rooted binary phylogenetic network, reticulations are the vertices of in-degree `2`. -/
theorem isReticulation_iff_inDegree_eq_two (hN : IsRootedBinaryPhylogeneticNetwork N) {v : V} :
    IsReticulation N v ↔ N.inDegree v = 2 := by
  refine ⟨fun h ↦ h.1, fun h2 ↦ ⟨h2, ?_⟩⟩
  have hvρ : v ≠ hN.root := fun heq ↦ by rw [heq, hN.inDegree_root] at h2; omega
  have hvX : v ∉ leafSet N := fun hx ↦ by rw [hN.inDegree_of_mem_leafSet hx] at h2; omega
  rcases hN.internal_degrees hvX hvρ with ⟨h1, _⟩ | ⟨_, h1⟩ <;> omega
/-- `hN.root` reaches every vertex along directed arcs. -/
theorem reflTransGen_root (hN : IsRootedBinaryPhylogeneticNetwork N) (v : V) :
    ReflTransGen N.Adj hN.root v :=
  reflTransGen_of_unique_inDegree_zero hN.isAcyclic (fun _ ↦ hN.inDegree_eq_zero_iff.mp) v
/-- `N.toSimpleGraphInclusive` is connected. -/
theorem connected (hN : IsRootedBinaryPhylogeneticNetwork N) :
    N.toSimpleGraphInclusive.Connected :=
  { preconnected := (isQuasiStronglyConnected_iff.mpr ⟨hN.root, hN.reflTransGen_root⟩).preconnected
    nonempty := ⟨hN.root⟩ }
/-- Every rooted binary phylogenetic network has at least two vertices. -/
theorem two_le_card (hN : IsRootedBinaryPhylogeneticNetwork N) : 2 ≤ Fintype.card V := by
  obtain ⟨x, hx⟩ := hN.leafSet_nonempty
  exact Fintype.one_lt_card_iff.mpr ⟨x, hN.root, fun heq ↦ hN.root_notMem_leafSet (heq ▸ hx)⟩
/-- Every rooted binary phylogenetic network has at least one arc. -/
theorem one_le_arcCount (hN : IsRootedBinaryPhylogeneticNetwork N) : 1 ≤ N.arcCount := by
  have hpos : 0 < N.outDegree hN.root := by rcases hN.outDegree_root with h1 | h2 <;> omega
  obtain ⟨w, hw⟩ := outDegree_pos_iff.mp hpos; exact arcCount_pos_iff.mpr ⟨hN.root, w, hw⟩
/-- Handshaking identity `r(N) + |V(N)| = |E(N)| + 1`. -/
theorem reticulationCount_add_card_eq_arcCount_add_one
    (hN : IsRootedBinaryPhylogeneticNetwork N) :
    reticulationCount N + Fintype.card V = N.arcCount + 1 := by
  refine count_inDegree_two_add_card_eq_arcCount_add_one hN.inDegree_root (fun v hvr ↦ ?_)
    (fun _ ↦ hN.isReticulation_iff_inDegree_eq_two)
  have := mt hN.inDegree_eq_zero_iff.mp hvr; have := hN.inDegree_le_two v; omega
/-- In any rooted binary phylogenetic network, `|V(N)| ≤ |E(N)| + 1`. -/
theorem card_le_arcCount_add_one (hN : IsRootedBinaryPhylogeneticNetwork N) :
    Fintype.card V ≤ N.arcCount + 1 := by
  have := hN.reticulationCount_add_card_eq_arcCount_add_one; omega
/-- In any rooted binary phylogenetic network, `|V(N)| ≤ 2 * |E(N)|`. -/
theorem card_le_two_mul_arcCount (hN : IsRootedBinaryPhylogeneticNetwork N) :
    Fintype.card V ≤ 2 * N.arcCount := by
  have := hN.card_le_arcCount_add_one; have := hN.one_le_arcCount; omega
/-- `reticulationCount N = tier N`. -/
theorem reticulationCount_eq_tier (hN : IsRootedBinaryPhylogeneticNetwork N) :
    reticulationCount N = tier N := by
  rw [tier_def]; have := hN.reticulationCount_add_card_eq_arcCount_add_one; omega
/-- `(reticulationCount N : ℤ) = tierInt N`. -/
theorem coe_reticulationCount_eq_tierInt (hN : IsRootedBinaryPhylogeneticNetwork N) :
    (reticulationCount N : ℤ) = tierInt N := by
  rw [hN.reticulationCount_eq_tier, coe_tier_eq_tierInt hN.card_le_arcCount_add_one]

end IsRootedBinaryPhylogeneticNetwork

/-- Rooted almost-binary phylogenetic network on leaf set `X`, relaxing internal vertex degrees to
`N.inDegree v ∈ {1, 2}` and `N.outDegree v ∈ {1, 2}` while keeping `N.inDegree x = 1` on `X`. -/
def IsAlmostBinaryPhylogeneticNetworkOn (N : Digraph V) (X : Set V) : Prop :=
  X.Nonempty ∧ N.IsAcyclic ∧
    (∃! ρ : V, N.inDegree ρ = 0 ∧ (N.outDegree ρ = 1 ∨ N.outDegree ρ = 2)) ∧
    (leafSet N = X ∧ ∀ x ∈ X, N.inDegree x = 1) ∧
    ∀ v : V, v ∉ X → ¬ (N.inDegree v = 0 ∧ (N.outDegree v = 1 ∨ N.outDegree v = 2)) →
      N.inDegree v ∈ ({1, 2} : Set ℕ) ∧ N.outDegree v ∈ ({1, 2} : Set ℕ)
lemma isAlmostBinaryPhylogeneticNetworkOn_def (N : Digraph V) (X : Set V) :
    IsAlmostBinaryPhylogeneticNetworkOn N X = (X.Nonempty ∧ N.IsAcyclic ∧
      (∃! ρ : V, N.inDegree ρ = 0 ∧ (N.outDegree ρ = 1 ∨ N.outDegree ρ = 2)) ∧
      (leafSet N = X ∧ ∀ x ∈ X, N.inDegree x = 1) ∧
      ∀ v : V, v ∉ X → ¬ (N.inDegree v = 0 ∧ (N.outDegree v = 1 ∨ N.outDegree v = 2)) →
        N.inDegree v ∈ ({1, 2} : Set ℕ) ∧ N.outDegree v ∈ ({1, 2} : Set ℕ)) := by rfl

/-- Rooted almost-binary phylogenetic network on its own leaf set `leafSet N`. -/
def IsAlmostBinaryPhylogeneticNetwork (N : Digraph V) : Prop :=
  IsAlmostBinaryPhylogeneticNetworkOn N (leafSet N)
lemma isAlmostBinaryPhylogeneticNetwork_def (N : Digraph V) :
    IsAlmostBinaryPhylogeneticNetwork N =
      IsAlmostBinaryPhylogeneticNetworkOn N (leafSet N) := by rfl
theorem isAlmostBinaryPhylogeneticNetworkOn_iff {N : Digraph V} {X : Set V} :
    IsAlmostBinaryPhylogeneticNetworkOn N X ↔
      IsAlmostBinaryPhylogeneticNetwork N ∧ leafSet N = X := by
  rw [isAlmostBinaryPhylogeneticNetwork_def]
  exact ⟨fun h ↦ ⟨h.2.2.2.1.1.symm ▸ h, h.2.2.2.1.1⟩, fun ⟨h, hX⟩ ↦ hX ▸ h⟩

/-- Every rooted binary phylogenetic network on `X` is an almost-binary phylogenetic network on `X`.
-/
theorem IsRootedBinaryPhylogeneticNetworkOn.isAlmostBinaryPhylogeneticNetworkOn
    {N : Digraph V} {X : Set V} (hN : IsRootedBinaryPhylogeneticNetworkOn N X) :
    IsAlmostBinaryPhylogeneticNetworkOn N X := by
  refine ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1, fun v hvX hnot ↦ ?_⟩
  rcases hN.2.2.2.2 v hvX hnot with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> simp [h1, h2]

/-- Every rooted binary phylogenetic network is an almost-binary phylogenetic network. -/
theorem IsRootedBinaryPhylogeneticNetwork.isAlmostBinaryPhylogeneticNetwork
    {N : Digraph V} (hN : IsRootedBinaryPhylogeneticNetwork N) :
    IsAlmostBinaryPhylogeneticNetwork N :=
  IsRootedBinaryPhylogeneticNetworkOn.isAlmostBinaryPhylogeneticNetworkOn hN

/-- Rooted binary phylogenetic tree on leaf set `X`. -/
def IsRootedBinaryPhylogeneticTreeOn (N : Digraph V) (X : Set V) : Prop :=
  IsRootedBinaryPhylogeneticNetworkOn N X ∧ reticulationCount N = 0
lemma isRootedBinaryPhylogeneticTreeOn_def (N : Digraph V) (X : Set V) :
    IsRootedBinaryPhylogeneticTreeOn N X =
      (IsRootedBinaryPhylogeneticNetworkOn N X ∧ reticulationCount N = 0) := by rfl

/-- Rooted binary phylogenetic tree on its own leaf set. -/
def IsRootedBinaryPhylogeneticTree (N : Digraph V) : Prop :=
  IsRootedBinaryPhylogeneticNetwork N ∧ reticulationCount N = 0
lemma isRootedBinaryPhylogeneticTree_def (N : Digraph V) :
    IsRootedBinaryPhylogeneticTree N =
      (IsRootedBinaryPhylogeneticNetwork N ∧ reticulationCount N = 0) := by rfl

theorem isRootedBinaryPhylogeneticTreeOn_iff {N : Digraph V} {X : Set V} :
    IsRootedBinaryPhylogeneticTreeOn N X ↔
      IsRootedBinaryPhylogeneticTree N ∧ leafSet N = X := by
  rw [isRootedBinaryPhylogeneticTreeOn_def, isRootedBinaryPhylogeneticTree_def,
    isRootedBinaryPhylogeneticNetworkOn_iff]; tauto

/-- Equivalence between `IsRootedBinaryPhylogeneticTreeOn N X` and `N.IsRootedTree` with binary
phylogenetic out-degrees. -/
theorem isRootedBinaryPhylogeneticTreeOn_iff_isRootedTree {N : Digraph V} {X : Set V} :
    IsRootedBinaryPhylogeneticTreeOn N X ↔
      X.Nonempty ∧ N.IsRootedTree ∧ leafSet N = X ∧
        (∃ ρ : V, N.inDegree ρ = 0 ∧ (N.outDegree ρ = 1 ∨ N.outDegree ρ = 2)) ∧
        ∀ v : V, v ∉ X → N.inDegree v ≠ 0 → N.outDegree v = 2 := by
  constructor
  · rintro ⟨hNX, hret0⟩
    obtain ⟨hN, rfl⟩ := isRootedBinaryPhylogeneticNetworkOn_iff.mp hNX
    have hle1 : ∀ v : V, N.inDegree v ≤ 1 := fun v ↦ by
      have hne2 : N.inDegree v ≠ 2 := fun h2 ↦ by
        have hmem : v ∈ reticulationFinset N :=
          mem_reticulationFinset_iff.mpr (hN.isReticulation_iff_inDegree_eq_two.mpr h2)
        have hfin_empty : reticulationFinset N = ∅ :=
          Finset.card_eq_zero.mp (reticulationCount_def N ▸ hret0)
        rw [hfin_empty] at hmem; simp at hmem
      have := hN.inDegree_le_two v; omega
    have hRT : N.IsRootedTree := (isRootedTree_iff_isAcyclic_and_existsUnique_inDegree_zero.mpr
      ⟨hN.isAcyclic, ⟨hN.root, hN.inDegree_root, fun _ ↦ hN.inDegree_eq_zero_iff.mp⟩, hle1⟩).2
    refine ⟨hN.leafSet_nonempty, hRT, rfl, ⟨hN.root, hN.root_spec⟩, fun v hvX hv0 ↦ ?_⟩
    rcases hN.internal_degrees hvX (mt (fun h ↦ h ▸ hN.inDegree_root) hv0) with ⟨_, h2⟩ | ⟨h2, _⟩
    · exact h2
    · have := hle1 v; omega
  · rintro ⟨hXne, hRT, hleaf, ⟨ρ, hρ0, hρout⟩, hint⟩
    have ⟨hacyc, ⟨_, _, huniq0⟩, hle1⟩ :=
      isRootedTree_iff_isAcyclic_and_existsUnique_inDegree_zero.mp ⟨⟨hXne.some⟩, hRT⟩
    have huniq_ρ : ∀ v : V, N.inDegree v = 0 → v = ρ :=
      fun v hv ↦ (huniq0 v hv).trans (huniq0 ρ hρ0).symm
    refine ⟨⟨hXne, hacyc, ⟨ρ, ⟨hρ0, hρout⟩, fun v hv ↦ huniq_ρ v hv.1⟩, ⟨hleaf, ?_⟩, ?_⟩, ?_⟩
    · intro x hx
      have hout0 : N.outDegree x = 0 := mem_leafSet_iff.mp (hleaf.symm ▸ hx)
      have hneρ : x ≠ ρ := fun heq ↦ by subst heq; rcases hρout with h1 | h2 <;> omega
      have := mt (huniq_ρ x) hneρ; have := hle1 x; omega
    · intro v hvX hnot
      have hne0 : N.inDegree v ≠ 0 := fun hv0 ↦ hnot ⟨hv0, huniq_ρ v hv0 ▸ hρout⟩
      have := hle1 v; exact .inl ⟨by omega, hint v hvX hne0⟩
    · rw [reticulationCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v; rw [mem_reticulationFinset_iff, isReticulation_iff]; have := hle1 v; omega

/-- Equivalence between `IsRootedBinaryPhylogeneticTree N` and `N.IsRootedTree` with binary
phylogenetic out-degrees. -/
theorem isRootedBinaryPhylogeneticTree_iff_isRootedTree {N : Digraph V} :
    IsRootedBinaryPhylogeneticTree N ↔
      (leafSet N).Nonempty ∧ N.IsRootedTree ∧
        (∃ ρ : V, N.inDegree ρ = 0 ∧ (N.outDegree ρ = 1 ∨ N.outDegree ρ = 2)) ∧
        ∀ v : V, v ∉ leafSet N → N.inDegree v ≠ 0 → N.outDegree v = 2 := by
  have h := isRootedBinaryPhylogeneticTreeOn_iff_isRootedTree (N := N) (X := leafSet N)
  rw [isRootedBinaryPhylogeneticTreeOn_def, ← isRootedBinaryPhylogeneticNetwork_def,
    ← isRootedBinaryPhylogeneticTree_def] at h
  simpa using h

end PhylogeneticNetworks

end Papers.arxiv_2505_11947
