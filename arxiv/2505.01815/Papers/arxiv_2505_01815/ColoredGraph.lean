module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Michael A. Henning, "Paired
   domination in graphs with minimum degree four", arXiv:2505.01815,
   https://arxiv.org/abs/2505.01815, DOI: https://doi.org/10.1016/j.disc.2025.114923. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Paired
public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import PaperLib.Combinatorics.SimpleGraph.InfiniteGraph.TGraph
public import PaperLib.Combinatorics.SimpleGraph.SeparationProfile.Defs

/-!
# Colored Graphs, Amber–Beige–Cyan Partitions, and Beige Strata

Foundational structural machinery for the paired-domination upper bound on minimum-degree-$4$
graphs: vertex boundaries $\partial_G(S) = N_G[S] \setminus S$ (on `SimpleGraph.setVertexBoundary`
and `SimpleGraph.vertexBoundary`), set-degrees $\deg_T(x)$ (`setDegree`, bridged to
`SimpleGraph.degreeIn`), the colored graph $G_S$ and its amber–beige–cyan vertex partition
$(A, B, C)$, the amber graph $G[A]$, amber and beige neighborhoods and degrees ($\deg_A$, $\deg_B$,
$\Delta_A(A)$, $\Delta_A(B)$), amber boundaries $X = \partial_{G[A]}(N_A[v])$ and
$Y = \partial_{G[A]}(N_A[w])$, and degree-stratified beige classes $(B_1, B_2, B_3, B_{\ge 4})$.

## Main declarations

- **Vertex boundary characterizations and set-degree**:
  `setVertexBoundary_eq_setClosedNeighborSet_diff`,
  `vertexBoundary_eq_finsetClosedNeighborFinset_diff`, `coe_vertexBoundary`, `setDegree`,
  `setDegree_eq_degreeIn`, `sum_setDegree_comm`.
- **Colored graph and $(A, B, C)$ partition**: `amberSet`, `beigeSet`, `cyanSet`, `subset_cyanSet`,
  `coloredGraph`, `amberGraph`, `amberFinset`, `beigeFinset`, `cyanFinset`,
  `mem_beigeSet_iff_of_isPerfectMatching`, `mem_cyanSet_iff_of_isPerfectMatching`,
  `card_amberFinset_add_card_beigeFinset_add_card_cyanFinset`,
  `not_adj_of_mem_amberSet_of_mem_cyanSet`, `coloredGraph_edge_cases`.
- **Neighborhoods, degrees, boundaries, and beige strata**: `amberNeighborFinset`,
  `amberClosedNeighborFinset`, `beigeNeighborFinset`, `amberDegree`, `beigeDegree`,
  `amberDegree_add_beigeDegree_eq_degree`, `maxAmberDegreeAmber`, `maxAmberDegreeBeige`,
  `exists_mem_amberNeighborFinset_max_setDegree`, `amberBoundary`, `beigeAmberBoundary`,
  `amberDegree_union_le_setDegree_amberBoundary`, `beigeOfDeg`, `beigeGeFour`,
  `beigeFinset_eq_union`, `sum_beigeFinset_eq`.

## Source correspondence

Corresponds to `main.tex` (Section 4):
- Vertex boundary $\partial_G(S) = N_G[S] \setminus S$ and set-degree $\deg_X(x)$:
  `SimpleGraph.setVertexBoundary`, `SimpleGraph.vertexBoundary`,
  `setVertexBoundary_eq_setClosedNeighborSet_diff`,
  `vertexBoundary_eq_finsetClosedNeighborFinset_diff`, `setDegree`, `setDegree_eq_degreeIn`,
  `sum_setDegree_comm`.
- `\label{residual-graph}` (colored graph $G_S$, color classes $A, B, C$, amber graph $G[A]$,
  amber-degree and beige-degree): `amberSet`, `beigeSet`, `cyanSet`, `subset_cyanSet`,
  `coloredGraph`, `amberGraph`, `amberFinset`, `beigeFinset`, `cyanFinset`,
  `mem_beigeSet_iff_of_isPerfectMatching`, `mem_cyanSet_iff_of_isPerfectMatching`,
  `card_amberFinset_add_card_beigeFinset_add_card_cyanFinset`,
  `not_adj_of_mem_amberSet_of_mem_cyanSet`, `coloredGraph_edge_cases`, `amberNeighborFinset`,
  `amberClosedNeighborFinset`, `beigeNeighborFinset`, `amberDegree`, `beigeDegree`,
  `amberDegree_add_beigeDegree_eq_degree`, `one_le_amberDegree_of_mem_beigeSet`,
  `maxAmberDegreeAmber`, `maxAmberDegreeBeige`.
- `\label{S:proof}` and `\label{f:fact1}` preamble (beige strata $B_{\ge 4}, B_3, B_2, B_1$ and
  amber boundaries $X = \partial(N_A[v])$ and $Y = \partial(N_A[w])$): `beigeOfDeg`, `beigeGeFour`,
  `beigeFinset_eq_union`, `sum_beigeFinset_eq`, `amberBoundary`, `beigeAmberBoundary`,
  `coe_amberBoundary_eq_image_setVertexBoundary`,
  `coe_beigeAmberBoundary_eq_image_setVertexBoundary`,
  `exists_mem_amberNeighborFinset_max_setDegree`, `amberDegree_union_le_setDegree_amberBoundary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01815

open SimpleGraph

/-! ### 1. Vertex Boundary $\partial_G(S) = N_G[S] \setminus S$ and Set-Degree -/

section BoundaryAndSetDegree

variable {V : Type*}

/-- Closed-neighborhood difference formula $\partial_G(S) = N_G[S] \setminus S$ for
`SimpleGraph.setVertexBoundary`. -/
theorem setVertexBoundary_eq_setClosedNeighborSet_diff (G : SimpleGraph V) (S : Set V) :
    PaperLib.SimpleGraph.setVertexBoundary G S = G.setClosedNeighborSet S \ S := by
  ext u
  simp only [PaperLib.SimpleGraph.setVertexBoundary_eq_setOf, Set.mem_ofPred_eq, Set.mem_sdiff,
    mem_setClosedNeighborSet]
  refine ⟨fun ⟨huS, v, hvS, huv⟩ ↦ ⟨Or.inr ⟨v, hvS, huv.symm⟩, huS⟩, ?_⟩
  rintro ⟨hu | ⟨v, hvS, hvu⟩, huS⟩
  · exact (huS hu).elim
  · exact ⟨huS, v, hvS, hvu.symm⟩

/-- Open-neighborhood difference formula $\partial_G(S) = N_G(S) \setminus S$ for
`SimpleGraph.setVertexBoundary`. -/
theorem setVertexBoundary_eq_setNeighborSet_diff (G : SimpleGraph V) (S : Set V) :
    PaperLib.SimpleGraph.setVertexBoundary G S = G.setNeighborSet S \ S := by
  rw [setVertexBoundary_eq_setClosedNeighborSet_diff, setClosedNeighborSet_def,
    Set.union_sdiff_right]

/-- Coercion of `SimpleGraph.vertexBoundary` to `Set V` agrees with
`SimpleGraph.setVertexBoundary`. -/
@[simp, norm_cast]
theorem coe_vertexBoundary [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    (PaperLib.SimpleGraph.vertexBoundary G S : Set V) =
      PaperLib.SimpleGraph.setVertexBoundary G S := by
  ext u
  simp [PaperLib.SimpleGraph.mem_vertexBoundary_iff,
    PaperLib.SimpleGraph.setVertexBoundary_eq_setOf, adj_comm]

/-- Closed-neighborhood difference formula $\partial_G(S) = N_G[S] \setminus S$ for
`SimpleGraph.vertexBoundary`. -/
theorem vertexBoundary_eq_finsetClosedNeighborFinset_diff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    PaperLib.SimpleGraph.vertexBoundary G S = G.finsetClosedNeighborFinset S \ S := by
  rw [← Finset.coe_inj, coe_vertexBoundary, Finset.coe_sdiff, coe_finsetClosedNeighborFinset,
    setVertexBoundary_eq_setClosedNeighborSet_diff]

/-- The number $\deg_T(x)$ of `G`-neighbors of `x` belonging to a finset `T`. -/
noncomputable def setDegree (G : SimpleGraph V) (T : Finset V) (x : V) : ℕ := by
  classical exact (T.filter (G.Adj x)).card

lemma setDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) :
    setDegree G T x = (T.filter (G.Adj x)).card := by
  simp only [setDegree]; congr 1; ext y; simp

/-- When `G.Adj` is decidable, `setDegree G T x` agrees with `SimpleGraph.degreeIn`. -/
@[simp]
theorem setDegree_eq_degreeIn (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) :
    setDegree G T x = G.degreeIn T x := by
  rw [setDegree_def, G.degreeIn_def, G.neighborFinsetIn_def]

lemma setDegree_eq_card_neighborFinset_inter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) (x : V) :
    setDegree G T x = (G.neighborFinset x ∩ T).card := by
  rw [setDegree_def]; congr 1; ext y; simp [and_comm]

@[simp] lemma setDegree_empty (G : SimpleGraph V) (x : V) : setDegree G ∅ x = 0 := by
  classical simp [setDegree]

lemma setDegree_mono {G : SimpleGraph V} {T₁ T₂ : Finset V} (h : T₁ ⊆ T₂) (x : V) :
    setDegree G T₁ x ≤ setDegree G T₂ x := by
  classical exact Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma setDegree_union [DecidableEq V] {G : SimpleGraph V} {T₁ T₂ : Finset V}
    (h : Disjoint T₁ T₂) (x : V) :
    setDegree G (T₁ ∪ T₂) x = setDegree G T₁ x + setDegree G T₂ x := by
  classical
  simp only [setDegree_def, Finset.filter_union]
  exact Finset.card_union_of_disjoint (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

lemma setDegree_eq_zero_iff {G : SimpleGraph V} {T : Finset V} {x : V} :
    setDegree G T x = 0 ↔ ∀ y ∈ T, ¬ G.Adj x y := by classical simp [setDegree]

lemma one_le_setDegree_iff {G : SimpleGraph V} {T : Finset V} {x : V} :
    1 ≤ setDegree G T x ↔ ∃ y ∈ T, G.Adj x y := by
  classical rw [setDegree, Finset.one_le_card]; exact exists_congr fun y ↦ by rw [Finset.mem_filter]

/-- Double-counting identity for edges between two finsets `U` and `B₀`. -/
theorem sum_setDegree_comm (G : SimpleGraph V) (U B₀ : Finset V) :
    ∑ u ∈ U, setDegree G B₀ u = ∑ y ∈ B₀, setDegree G U y := by
  classical
  simp only [setDegree_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun u _ ↦ by simp [adj_comm]

end BoundaryAndSetDegree

/-! ### 2. Colored Graph $G_S$, Color Classes $(A, B, C)$, and Amber Graph $G[A]$ -/

section ColoredGraphSets

variable {V : Type*}

/-- The set $A$ of **amber** vertices in $G_S$: vertices having no neighbor in `S`. -/
def amberSet (G : SimpleGraph V) (S : Set V) : Set V := {v | ∀ u ∈ S, ¬ G.Adj u v}

lemma amberSet_def (G : SimpleGraph V) (S : Set V) :
    amberSet G S = {v | ∀ u ∈ S, ¬ G.Adj u v} := by rfl

@[grind =]
lemma mem_amberSet_iff {G : SimpleGraph V} {S : Set V} {v : V} :
    v ∈ amberSet G S ↔ ∀ u ∈ S, ¬ G.Adj u v := by rfl

/-- The amber set equals the complement of `G.setNeighborSet S`. -/
theorem amberSet_eq_compl_setNeighborSet (G : SimpleGraph V) (S : Set V) :
    amberSet G S = (G.setNeighborSet S)ᶜ := by ext v; simp [amberSet_def]

lemma mem_amberSet_iff_notMem_setNeighborSet {G : SimpleGraph V} {S : Set V} {v : V} :
    v ∈ amberSet G S ↔ v ∉ G.setNeighborSet S := by
  rw [amberSet_eq_compl_setNeighborSet, Set.mem_compl_iff]

lemma amberSet_anti {G : SimpleGraph V} {S T : Set V} (h : S ⊆ T) :
    amberSet G T ⊆ amberSet G S := fun _ hv u hu ↦ hv u (h hu)

lemma amberSet_union (G : SimpleGraph V) (D S : Set V) :
    amberSet G (D ∪ S) = amberSet G D ∩ amberSet G S := by
  ext v; simp only [mem_amberSet_iff, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun u hu ↦ h u (Or.inl hu), fun u hu ↦ h u (Or.inr hu)⟩,
    fun ⟨h₁, h₂⟩ u hu ↦ hu.elim (h₁ u) (h₂ u)⟩

/-- The set $B$ of **beige** vertices in $G_S$: vertices having a neighbor in `S` and a neighbor
not dominated by `S`. -/
def beigeSet (G : SimpleGraph V) (S : Set V) : Set V :=
  {v | (∃ u ∈ S, G.Adj u v) ∧ ∃ w, G.Adj v w ∧ w ∉ G.setClosedNeighborSet S}

lemma beigeSet_def (G : SimpleGraph V) (S : Set V) :
    beigeSet G S =
      {v | (∃ u ∈ S, G.Adj u v) ∧ ∃ w, G.Adj v w ∧ w ∉ G.setClosedNeighborSet S} := by rfl

@[grind =]
lemma mem_beigeSet_iff {G : SimpleGraph V} {S : Set V} {v : V} :
    v ∈ beigeSet G S ↔
      (∃ u ∈ S, G.Adj u v) ∧ ∃ w, G.Adj v w ∧ w ∉ G.setClosedNeighborSet S := by rfl

/-- The set $C$ of **cyan** vertices in $G_S$: vertices `v` such that `v` and all its neighbors
are dominated by `S`. -/
def cyanSet (G : SimpleGraph V) (S : Set V) : Set V :=
  {v | G.closedNeighborSet v ⊆ G.setClosedNeighborSet S}

lemma cyanSet_def (G : SimpleGraph V) (S : Set V) :
    cyanSet G S = {v | G.closedNeighborSet v ⊆ G.setClosedNeighborSet S} := by rfl

@[grind =]
lemma mem_cyanSet_iff {G : SimpleGraph V} {S : Set V} {v : V} :
    v ∈ cyanSet G S ↔ G.closedNeighborSet v ⊆ G.setClosedNeighborSet S := by rfl

/-- Every vertex of `S` is colored cyan in $G_S$. -/
theorem subset_cyanSet (G : SimpleGraph V) (S : Set V) : S ⊆ cyanSet G S := fun _ hv _ hu ↦ by
  rw [setClosedNeighborSet_eq_biUnion_closedNeighborSet]; exact Set.mem_biUnion hv hu

lemma cyanSet_mono {G : SimpleGraph V} {S T : Set V} (h : S ⊆ T) : cyanSet G S ⊆ cyanSet G T := by
  intro v hv u hu
  have hmem := (G.mem_setClosedNeighborSet S u).mp (hv hu)
  exact (G.mem_setClosedNeighborSet T u).mpr
    (hmem.imp (fun huS ↦ h huS) fun ⟨w, hwS, hadj⟩ ↦ ⟨w, h hwS, hadj⟩)

lemma mem_cyanSet_union_of_mem_right {G : SimpleGraph V} {D S : Set V} {u : V} (hu : u ∈ S) :
    u ∈ cyanSet G (D ∪ S) := subset_cyanSet G (D ∪ S) (Or.inr hu)

/-- The **colored graph** $G_S$ obtained from `G` by deleting all edges not incident to amber
vertices of $G_S$. -/
def coloredGraph (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (u ∈ amberSet G S ∨ v ∈ amberSet G S)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

lemma coloredGraph_def (G : SimpleGraph V) (S : Set V) (u v : V) :
    (coloredGraph G S).Adj u v = (G.Adj u v ∧ (u ∈ amberSet G S ∨ v ∈ amberSet G S)) := by rfl

@[simp, grind =] lemma coloredGraph_adj {G : SimpleGraph V} {S : Set V} {u v : V} :
    (coloredGraph G S).Adj u v ↔ G.Adj u v ∧ (u ∈ amberSet G S ∨ v ∈ amberSet G S) := by rfl

/-- The colored graph $G_S$ is a spanning subgraph of `G`. -/
theorem coloredGraph_le (G : SimpleGraph V) (S : Set V) : coloredGraph G S ≤ G := fun _ _ h ↦ h.1

lemma coloredGraph_anti {G : SimpleGraph V} {S T : Set V} (h : S ⊆ T) :
    coloredGraph G T ≤ coloredGraph G S :=
  fun _ _ ⟨hadj, hor⟩ ↦
    ⟨hadj, hor.imp (fun hu ↦ amberSet_anti h hu) fun hv ↦ amberSet_anti h hv⟩

/-- The **amber graph** $G[A]$ induced by `G` on `amberSet G S`. -/
@[expose]
def amberGraph (G : SimpleGraph V) (S : Set V) : SimpleGraph (amberSet G S) :=
  G.induce (amberSet G S)

lemma amberGraph_def (G : SimpleGraph V) (S : Set V) :
    amberGraph G S = G.induce (amberSet G S) := by rfl

@[simp, grind =] lemma amberGraph_adj {G : SimpleGraph V} {S : Set V} {u v : amberSet G S} :
    (amberGraph G S).Adj u v ↔ G.Adj u.1 v.1 := by rfl

@[simp] lemma amberSet_empty (G : SimpleGraph V) : amberSet G ∅ = Set.univ := by
  ext v; simp [amberSet_def]

@[simp] lemma beigeSet_empty (G : SimpleGraph V) : beigeSet G ∅ = ∅ := by ext v; simp [beigeSet_def]

@[simp] lemma cyanSet_empty (G : SimpleGraph V) : cyanSet G ∅ = ∅ := by
  ext v
  simp only [cyanSet_def, setClosedNeighborSet_empty, Set.subset_empty_iff, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false]
  exact Set.nonempty_iff_ne_empty.mp ⟨v, G.self_mem_closedNeighborSet v⟩

@[simp] lemma coloredGraph_empty (G : SimpleGraph V) : coloredGraph G ∅ = G := by ext u v; simp

/-- Amber and beige sets are disjoint. -/
theorem disjoint_amberSet_beigeSet (G : SimpleGraph V) (S : Set V) :
    Disjoint (amberSet G S) (beigeSet G S) :=
  Set.disjoint_left.mpr fun _ ha hb ↦ let ⟨u, hu, hadj⟩ := hb.1; ha u hu hadj

/-- Beige and cyan sets are disjoint. -/
theorem disjoint_beigeSet_cyanSet (G : SimpleGraph V) (S : Set V) :
    Disjoint (beigeSet G S) (cyanSet G S) :=
  Set.disjoint_left.mpr fun v hb hc ↦
    let ⟨w, hadj, hwnot⟩ := hb.2
    hwnot (hc ((G.mem_closedNeighborSet v w).mpr (Or.inr hadj)))

lemma notMem_amberSet_of_mem_beigeSet {G : SimpleGraph V} {S : Set V} {v : V}
    (hv : v ∈ beigeSet G S) : v ∉ amberSet G S :=
  Set.disjoint_right.mp (disjoint_amberSet_beigeSet G S) hv

lemma notMem_of_mem_beigeSet {G : SimpleGraph V} {S : Set V} {v : V} (hv : v ∈ beigeSet G S) :
    v ∉ S :=
  fun hvS ↦ Set.disjoint_left.mp (disjoint_beigeSet_cyanSet G S) hv (subset_cyanSet G S hvS)

lemma exists_mem_cyanSet_adj_of_mem_beigeSet {G : SimpleGraph V} {S : Set V} {v : V}
    (hv : v ∈ beigeSet G S) : ∃ u ∈ cyanSet G S, G.Adj v u :=
  let ⟨u, hu, hadj⟩ := hv.1; ⟨u, subset_cyanSet G S hu, hadj.symm⟩

/-- Every vertex of `G` belongs to `amberSet S`, `beigeSet S`, or `cyanSet S`. -/
theorem amberSet_union_beigeSet_union_cyanSet (G : SimpleGraph V) (S : Set V) :
    amberSet G S ∪ beigeSet G S ∪ cyanSet G S = Set.univ := by
  ext v; simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_cases hS : ∃ u ∈ S, G.Adj u v
  · by_cases hw : ∃ w, G.Adj v w ∧ w ∉ G.setClosedNeighborSet S
    · exact Or.inl (Or.inr ⟨hS, hw⟩)
    · push Not at hw
      refine Or.inr fun x hx ↦ ?_
      rcases (G.mem_closedNeighborSet v x).mp hx with rfl | hadj
      · exact (G.mem_setClosedNeighborSet S x).mpr (Or.inr hS)
      · exact hw x hadj
  · push Not at hS; exact Or.inl (Or.inl hS)

lemma isDominatingSet_iff_cyanSet_eq_univ {G : SimpleGraph V} {D : Set V} :
    G.IsDominatingSet D ↔ cyanSet G D = Set.univ := by
  rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ]
  refine ⟨fun h ↦ Set.eq_univ_of_forall fun v ↦ ?_, fun h ↦ Set.eq_univ_of_forall fun v ↦ ?_⟩
  · rw [mem_cyanSet_iff, h]; exact Set.subset_univ _
  · exact (h ▸ Set.mem_univ v : v ∈ cyanSet G D) (G.self_mem_closedNeighborSet v)

lemma mem_amberSet_iff_notMem_setClosedNeighborSet_of_isPerfectMatching {G : SimpleGraph V}
    {S : Set V} (hM : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) {v : V} :
    v ∈ amberSet G S ↔ v ∉ G.setClosedNeighborSet S := by
  rw [setClosedNeighborSet_eq_setNeighborSet_of_isPerfectMatching hM,
    mem_amberSet_iff_notMem_setNeighborSet]

/-- Characterization of beige vertices when `G[S]` admits a perfect matching. -/
theorem mem_beigeSet_iff_of_isPerfectMatching {G : SimpleGraph V} {S : Set V}
    (hM : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) {v : V} :
    v ∈ beigeSet G S ↔ v ∈ G.setNeighborSet S ∧ ∃ w ∈ amberSet G S, G.Adj v w := by
  rw [mem_beigeSet_iff, mem_setNeighborSet]
  refine and_congr_right fun _ ↦ exists_congr fun w ↦ ?_
  rw [← mem_amberSet_iff_notMem_setClosedNeighborSet_of_isPerfectMatching hM, and_comm]

/-- Characterization of cyan vertices when `G[S]` admits a perfect matching. -/
theorem mem_cyanSet_iff_of_isPerfectMatching {G : SimpleGraph V} {S : Set V}
    (hM : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) {v : V} :
    v ∈ cyanSet G S ↔ v ∈ G.setNeighborSet S ∧ ∀ w, G.Adj v w → w ∉ amberSet G S := by
  rw [mem_cyanSet_iff, setClosedNeighborSet_eq_setNeighborSet_of_isPerfectMatching hM]
  refine ⟨fun h ↦ ⟨h (G.self_mem_closedNeighborSet v), fun w hadj hw ↦ ?_⟩, fun ⟨hv, hw⟩ x hx ↦ ?_⟩
  · exact mem_amberSet_iff_notMem_setNeighborSet.mp hw
      (h ((G.mem_closedNeighborSet v w).mpr (Or.inr hadj)))
  · rcases (G.mem_closedNeighborSet v x).mp hx with rfl | hadj
    · exact hv
    · exact not_not.mp (mem_amberSet_iff_notMem_setNeighborSet.not.mp (hw x hadj))

/-- When `G[S]` admits a perfect matching, amber and cyan sets are disjoint. -/
theorem disjoint_amberSet_cyanSet_of_isPerfectMatching {G : SimpleGraph V} {S : Set V}
    (hM : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) :
    Disjoint (amberSet G S) (cyanSet G S) :=
  Set.disjoint_left.mpr fun _ ha hc ↦
    (mem_amberSet_iff_notMem_setClosedNeighborSet_of_isPerfectMatching hM).mp ha
      (hc (G.self_mem_closedNeighborSet _))

lemma notMem_of_mem_amberSet {G : SimpleGraph V} {S : Set V}
    (hM : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) {v : V} (hv : v ∈ amberSet G S) :
    v ∉ S :=
  fun hvS ↦ Set.disjoint_left.mp (disjoint_amberSet_cyanSet_of_isPerfectMatching hM) hv
    (subset_cyanSet G S hvS)

/-- When `G[S]` admits a perfect matching, no edge of `G` joins an amber vertex to a cyan vertex. -/
theorem not_adj_of_mem_amberSet_of_mem_cyanSet {G : SimpleGraph V} {S : Set V}
    (hM : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) {u v : V}
    (hu : u ∈ amberSet G S) (hv : v ∈ cyanSet G S) : ¬ G.Adj u v :=
  fun hadj ↦ ((mem_cyanSet_iff_of_isPerfectMatching hM).mp hv).2 u hadj.symm hu

lemma not_coloredGraph_adj_of_mem_cyanSet {G : SimpleGraph V} {S : Set V}
    (hM : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) {u v : V}
    (hu : u ∈ cyanSet G S) : ¬ (coloredGraph G S).Adj u v := by
  rintro ⟨hadj, huA | hvA⟩
  · exact Set.disjoint_left.mp (disjoint_amberSet_cyanSet_of_isPerfectMatching hM) huA hu
  · exact not_adj_of_mem_amberSet_of_mem_cyanSet hM hvA hu hadj.symm

/-- Every edge of `coloredGraph G S` joins two amber vertices or an amber and a beige vertex
whenever `G[S]` admits a perfect matching. -/
theorem coloredGraph_edge_cases {G : SimpleGraph V} {S : Set V}
    (hM : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) {u v : V}
    (h : (coloredGraph G S).Adj u v) :
    (u ∈ amberSet G S ∧ v ∈ amberSet G S) ∨
      (u ∈ amberSet G S ∧ v ∈ beigeSet G S) ∨
      (u ∈ beigeSet G S ∧ v ∈ amberSet G S) := by
  obtain ⟨hadj, huA | hvA⟩ := h
  · rcases (amberSet_union_beigeSet_union_cyanSet G S ▸ Set.mem_univ v :
        v ∈ amberSet G S ∪ beigeSet G S ∪ cyanSet G S) with (hvA | hvB) | hvC
    · exact Or.inl ⟨huA, hvA⟩
    · exact Or.inr (Or.inl ⟨huA, hvB⟩)
    · exact (not_adj_of_mem_amberSet_of_mem_cyanSet hM huA hvC hadj).elim
  · rcases (amberSet_union_beigeSet_union_cyanSet G S ▸ Set.mem_univ u :
        u ∈ amberSet G S ∪ beigeSet G S ∪ cyanSet G S) with (huA | huB) | huC
    · exact Or.inl ⟨huA, hvA⟩
    · exact Or.inr (Or.inr ⟨huB, hvA⟩)
    · exact (not_adj_of_mem_amberSet_of_mem_cyanSet hM hvA huC hadj.symm).elim


end ColoredGraphSets

/-! ### 3. Finite Color Classes, Degrees, Boundaries, and Beige Strata -/

section FiniteColoredGraph

variable {V : Type*} [Fintype V]

/-- The finset $A$ of amber vertices in $G_S$. -/
noncomputable def amberFinset (G : SimpleGraph V) (S : Set V) : Finset V := by
  classical exact Finset.univ.filter (· ∈ amberSet G S)

/-- The finset $B$ of beige vertices in $G_S$. -/
noncomputable def beigeFinset (G : SimpleGraph V) (S : Set V) : Finset V := by
  classical exact Finset.univ.filter (· ∈ beigeSet G S)

/-- The finset $C$ of cyan vertices in $G_S$. -/
noncomputable def cyanFinset (G : SimpleGraph V) (S : Set V) : Finset V := by
  classical exact Finset.univ.filter (· ∈ cyanSet G S)

@[simp, norm_cast] lemma coe_amberFinset (G : SimpleGraph V) (S : Set V) :
    (amberFinset G S : Set V) = amberSet G S := by ext v; simp [amberFinset]

@[simp, norm_cast] lemma coe_beigeFinset (G : SimpleGraph V) (S : Set V) :
    (beigeFinset G S : Set V) = beigeSet G S := by ext v; simp [beigeFinset]

@[simp, norm_cast] lemma coe_cyanFinset (G : SimpleGraph V) (S : Set V) :
    (cyanFinset G S : Set V) = cyanSet G S := by ext v; simp [cyanFinset]

@[simp, grind =] lemma mem_amberFinset {G : SimpleGraph V} {S : Set V} {v : V} :
    v ∈ amberFinset G S ↔ v ∈ amberSet G S := by simp [amberFinset]

@[simp, grind =] lemma mem_beigeFinset {G : SimpleGraph V} {S : Set V} {v : V} :
    v ∈ beigeFinset G S ↔ v ∈ beigeSet G S := by simp [beigeFinset]

@[simp, grind =] lemma mem_cyanFinset {G : SimpleGraph V} {S : Set V} {v : V} :
    v ∈ cyanFinset G S ↔ v ∈ cyanSet G S := by simp [cyanFinset]

@[simp] lemma amberFinset_empty (G : SimpleGraph V) : amberFinset G ∅ = Finset.univ := by ext; simp
@[simp] lemma beigeFinset_empty (G : SimpleGraph V) : beigeFinset G ∅ = ∅ := by ext; simp
@[simp] lemma cyanFinset_empty (G : SimpleGraph V) : cyanFinset G ∅ = ∅ := by ext; simp

lemma subset_cyanFinset (G : SimpleGraph V) (S : Finset V) : S ⊆ cyanFinset G (S : Set V) := by
  rw [← Finset.coe_subset, coe_cyanFinset]; exact subset_cyanSet G S

lemma mem_cyanFinset_union_of_mem_right {G : SimpleGraph V} {D S : Set V} {u : V} (hu : u ∈ S) :
    u ∈ cyanFinset G (D ∪ S) := mem_cyanFinset.mpr (mem_cyanSet_union_of_mem_right hu)

lemma disjoint_amberFinset_beigeFinset (G : SimpleGraph V) (S : Set V) :
    Disjoint (amberFinset G S) (beigeFinset G S) := by
  rw [← Finset.disjoint_coe, coe_amberFinset, coe_beigeFinset]; exact disjoint_amberSet_beigeSet G S

lemma disjoint_beigeFinset_cyanFinset (G : SimpleGraph V) (S : Set V) :
    Disjoint (beigeFinset G S) (cyanFinset G S) := by
  rw [← Finset.disjoint_coe, coe_beigeFinset, coe_cyanFinset]; exact disjoint_beigeSet_cyanSet G S

lemma disjoint_amberFinset_cyanFinset_of_isPerfectMatching {G : SimpleGraph V} {S : Set V}
    (hM : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) :
    Disjoint (amberFinset G S) (cyanFinset G S) := by
  rw [← Finset.disjoint_coe, coe_amberFinset, coe_cyanFinset]
  exact disjoint_amberSet_cyanSet_of_isPerfectMatching hM

lemma amberFinset_union_beigeFinset_union_cyanFinset [DecidableEq V] (G : SimpleGraph V)
    (S : Set V) : amberFinset G S ∪ beigeFinset G S ∪ cyanFinset G S = Finset.univ := by
  rw [← Finset.coe_inj]; push_cast; exact amberSet_union_beigeSet_union_cyanSet G S

/-- When `G[S]` admits a perfect matching, $|A| + |B| + |C| = |V|$. -/
theorem card_amberFinset_add_card_beigeFinset_add_card_cyanFinset {G : SimpleGraph V} {S : Set V}
    (hM : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) :
    (amberFinset G S).card + (beigeFinset G S).card + (cyanFinset G S).card = Fintype.card V := by
  classical
  have h1 := disjoint_amberFinset_beigeFinset G S
  have h2 := Finset.disjoint_union_left.mpr
    ⟨disjoint_amberFinset_cyanFinset_of_isPerfectMatching hM, disjoint_beigeFinset_cyanFinset G S⟩
  rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2,
    amberFinset_union_beigeFinset_union_cyanFinset G S, Finset.card_univ]

/-- The finset $N_A(v)$ of amber vertices adjacent to `v` in $G_S$ (equivalently in `G`). -/
noncomputable def amberNeighborFinset (G : SimpleGraph V) (S : Set V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u ↦ (coloredGraph G S).Adj v u ∧ u ∈ amberSet G S

@[simp, grind =]
lemma mem_amberNeighborFinset {G : SimpleGraph V} {S : Set V} {v u : V} :
    u ∈ amberNeighborFinset G S v ↔ G.Adj v u ∧ u ∈ amberSet G S := by
  simp only [amberNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, coloredGraph_adj]
  exact ⟨fun ⟨h, hu⟩ ↦ ⟨h.1, hu⟩, fun ⟨hadj, hu⟩ ↦ ⟨⟨hadj, Or.inr hu⟩, hu⟩⟩

lemma mem_amberNeighborFinset_iff_coloredGraph_adj {G : SimpleGraph V} {S : Set V} {v u : V} :
    u ∈ amberNeighborFinset G S v ↔ (coloredGraph G S).Adj v u ∧ u ∈ amberSet G S := by
  simp only [mem_amberNeighborFinset, coloredGraph_adj]
  exact ⟨fun ⟨hadj, hu⟩ ↦ ⟨⟨hadj, Or.inr hu⟩, hu⟩, fun ⟨h, hu⟩ ↦ ⟨h.1, hu⟩⟩

lemma amberNeighborFinset_eq_inter [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) (v : V) : amberNeighborFinset G S v = G.neighborFinset v ∩ amberFinset G S := by
  ext u; simp

lemma amberNeighborFinset_subset_amberFinset (G : SimpleGraph V) (S : Set V) (v : V) :
    amberNeighborFinset G S v ⊆ amberFinset G S :=
  fun _ hu ↦ mem_amberFinset.mpr (mem_amberNeighborFinset.mp hu).2

lemma notMem_amberNeighborFinset_self (G : SimpleGraph V) (S : Set V) (v : V) :
    v ∉ amberNeighborFinset G S v := by simp

lemma amberNeighborFinset_anti {G : SimpleGraph V} {S T : Set V} (h : S ⊆ T) (v : V) :
    amberNeighborFinset G T v ⊆ amberNeighborFinset G S v :=
  fun _ hu ↦ let ⟨hadj, hA⟩ := mem_amberNeighborFinset.mp hu
    mem_amberNeighborFinset.mpr ⟨hadj, amberSet_anti h hA⟩

/-- In $G_{D \cup S}$, `amberNeighborFinset` filters $G_D$-amber neighbors having no neighbor in
`S`. -/
theorem amberNeighborFinset_union (G : SimpleGraph V) (D S : Set V) (u : V) :
    amberNeighborFinset G (D ∪ S) u =
      (by classical exact (amberNeighborFinset G D u).filter fun w ↦ ∀ s ∈ S, ¬ G.Adj s w) := by
  ext w; classical simp [amberSet_union, mem_amberSet_iff, and_assoc]

/-- The closed amber neighborhood $N_A[v] = N_A(v) \cup \{v\}$. -/
noncomputable def amberClosedNeighborFinset (G : SimpleGraph V) (S : Set V) (v : V) : Finset V := by
  classical exact insert v (amberNeighborFinset G S v)

lemma amberClosedNeighborFinset_eq_insert [DecidableEq V] (G : SimpleGraph V) (S : Set V) (v : V) :
    amberClosedNeighborFinset G S v = insert v (amberNeighborFinset G S v) := by
  ext u; simp [amberClosedNeighborFinset]

lemma amberClosedNeighborFinset_eq_union_singleton [DecidableEq V] (G : SimpleGraph V)
    (S : Set V) (v : V) : amberClosedNeighborFinset G S v = amberNeighborFinset G S v ∪ {v} := by
  ext u; simp [amberClosedNeighborFinset]

@[simp, grind =] lemma mem_amberClosedNeighborFinset {G : SimpleGraph V} {S : Set V} {v u : V} :
    u ∈ amberClosedNeighborFinset G S v ↔ u = v ∨ (G.Adj v u ∧ u ∈ amberSet G S) := by
  simp [amberClosedNeighborFinset]

lemma self_mem_amberClosedNeighborFinset (G : SimpleGraph V) (S : Set V) (v : V) :
    v ∈ amberClosedNeighborFinset G S v := by simp

lemma amberNeighborFinset_subset_amberClosedNeighborFinset (G : SimpleGraph V) (S : Set V) (v : V) :
    amberNeighborFinset G S v ⊆ amberClosedNeighborFinset G S v :=
  fun _ hu ↦ mem_amberClosedNeighborFinset.mpr (Or.inr (mem_amberNeighborFinset.mp hu))

lemma amberClosedNeighborFinset_subset_amberFinset {G : SimpleGraph V} {S : Set V} {v : V}
    (hv : v ∈ amberSet G S) : amberClosedNeighborFinset G S v ⊆ amberFinset G S := by
  intro u hu; rcases mem_amberClosedNeighborFinset.mp hu with rfl | ⟨_, huA⟩ <;>
    exact mem_amberFinset.mpr ‹_›

/-- The finset $N_B(v)$ of beige vertices adjacent to `v` in the colored graph $G_S$. -/
noncomputable def beigeNeighborFinset (G : SimpleGraph V) (S : Set V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u ↦ (coloredGraph G S).Adj v u ∧ u ∈ beigeSet G S

@[simp, grind =] lemma mem_beigeNeighborFinset {G : SimpleGraph V} {S : Set V} {v u : V} :
    u ∈ beigeNeighborFinset G S v ↔ (coloredGraph G S).Adj v u ∧ u ∈ beigeSet G S := by
  simp [beigeNeighborFinset]

lemma mem_beigeNeighborFinset_of_mem_amberSet {G : SimpleGraph V} {S : Set V} {v u : V}
    (hv : v ∈ amberSet G S) :
    u ∈ beigeNeighborFinset G S v ↔ G.Adj v u ∧ u ∈ beigeSet G S := by simp [hv]

lemma beigeNeighborFinset_eq_inter_of_mem_amberSet [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} {v : V} (hv : v ∈ amberSet G S) :
    beigeNeighborFinset G S v = G.neighborFinset v ∩ beigeFinset G S := by ext u; simp [hv]

lemma beigeNeighborFinset_eq_empty_of_notMem_amberSet {G : SimpleGraph V} {S : Set V} {v : V}
    (hv : v ∉ amberSet G S) : beigeNeighborFinset G S v = ∅ := by
  ext u; simp only [mem_beigeNeighborFinset, coloredGraph_adj, Finset.notMem_empty, iff_false,
    not_and]
  rintro ⟨_, hvA | huA⟩ huB
  · exact hv hvA
  · exact Set.disjoint_left.mp (disjoint_amberSet_beigeSet G S) huA huB

lemma beigeNeighborFinset_subset_beigeFinset (G : SimpleGraph V) (S : Set V) (v : V) :
    beigeNeighborFinset G S v ⊆ beigeFinset G S :=
  fun _ hu ↦ mem_beigeFinset.mpr (mem_beigeNeighborFinset.mp hu).2

lemma disjoint_amberNeighborFinset_beigeNeighborFinset (G : SimpleGraph V) (S : Set V) (v : V) :
    Disjoint (amberNeighborFinset G S v) (beigeNeighborFinset G S v) :=
  (disjoint_amberFinset_beigeFinset G S).mono
    (amberNeighborFinset_subset_amberFinset G S v) (beigeNeighborFinset_subset_beigeFinset G S v)

/-- The **amber-degree** $\deg_A(v) = |N_A(v)|$ of `v` in $G_S$. -/
noncomputable def amberDegree (G : SimpleGraph V) (S : Set V) (v : V) : ℕ :=
  (amberNeighborFinset G S v).card

lemma amberDegree_def (G : SimpleGraph V) (S : Set V) (v : V) :
    amberDegree G S v = (amberNeighborFinset G S v).card := by rfl

/-- The **beige-degree** $\deg_B(v) = |N_B(v)|$ of `v` in $G_S$. -/
noncomputable def beigeDegree (G : SimpleGraph V) (S : Set V) (v : V) : ℕ :=
  (beigeNeighborFinset G S v).card

lemma beigeDegree_def (G : SimpleGraph V) (S : Set V) (v : V) :
    beigeDegree G S v = (beigeNeighborFinset G S v).card := by rfl

lemma setDegree_amberFinset (G : SimpleGraph V) (S : Set V) (v : V) :
    setDegree G (amberFinset G S) v = amberDegree G S v := by
  classical rw [setDegree_def, amberDegree_def]; congr 1; ext u; simp [and_comm]

lemma setDegree_beigeFinset_of_mem_amberSet {G : SimpleGraph V} {S : Set V} {v : V}
    (hv : v ∈ amberSet G S) : setDegree G (beigeFinset G S) v = beigeDegree G S v := by
  classical rw [setDegree_def, beigeDegree_def]; congr 1; ext u; simp [hv, and_comm]

lemma card_amberClosedNeighborFinset (G : SimpleGraph V) (S : Set V) (v : V) :
    (amberClosedNeighborFinset G S v).card = amberDegree G S v + 1 := by
  classical
  rw [amberClosedNeighborFinset_eq_insert,
    Finset.card_insert_of_notMem (notMem_amberNeighborFinset_self G S v), amberDegree_def]

lemma amberDegree_anti {G : SimpleGraph V} {S T : Set V} (h : S ⊆ T) (v : V) :
    amberDegree G T v ≤ amberDegree G S v :=
  Finset.card_le_card (amberNeighborFinset_anti h v)

lemma amberDegree_eq_zero_iff {G : SimpleGraph V} {S : Set V} {v : V} :
    amberDegree G S v = 0 ↔ ∀ u ∈ amberSet G S, ¬ G.Adj v u := by
  rw [amberDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_amberNeighborFinset, not_and]
  exact ⟨fun h u hu hadj ↦ h u hadj hu, fun h u hadj hu ↦ h u hu hadj⟩

lemma neighborFinset_eq_amberNeighborFinset_union_beigeNeighborFinset [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V}
    (hM : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) {v : V} (hv : v ∈ amberSet G S) :
    G.neighborFinset v = amberNeighborFinset G S v ∪ beigeNeighborFinset G S v := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_union, mem_amberNeighborFinset,
    mem_beigeNeighborFinset_of_mem_amberSet hv]
  refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim And.left And.left⟩
  rcases (amberSet_union_beigeSet_union_cyanSet G S ▸ Set.mem_univ u :
      u ∈ amberSet G S ∪ beigeSet G S ∪ cyanSet G S) with (huA | huB) | huC
  · exact Or.inl ⟨hadj, huA⟩
  · exact Or.inr ⟨hadj, huB⟩
  · exact (not_adj_of_mem_amberSet_of_mem_cyanSet hM hv huC hadj).elim

/-- For an amber vertex `v` when `G[S]` admits a perfect matching,
$\deg_A(v) + \deg_B(v) = \deg_G(v)$. -/
theorem amberDegree_add_beigeDegree_eq_degree {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V}
    (hM : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) {v : V} (hv : v ∈ amberSet G S) :
    amberDegree G S v + beigeDegree G S v = G.degree v := by
  classical
  rw [amberDegree_def, beigeDegree_def,
    ← Finset.card_union_of_disjoint (disjoint_amberNeighborFinset_beigeNeighborFinset G S v),
    ← neighborFinset_eq_amberNeighborFinset_union_beigeNeighborFinset hM hv,
    card_neighborFinset_eq_degree]

private lemma coloredGraph_neighborFinset_of_notMem_amberSet {G : SimpleGraph V} {S : Set V}
    [DecidableRel (coloredGraph G S).Adj] {v : V} (hv : v ∉ amberSet G S) :
    (coloredGraph G S).neighborFinset v = amberNeighborFinset G S v := by ext u; simp [hv]

private lemma coloredGraph_degree_of_notMem_amberSet {G : SimpleGraph V} {S : Set V}
    [DecidableRel (coloredGraph G S).Adj] {v : V} (hv : v ∉ amberSet G S) :
    (coloredGraph G S).degree v = amberDegree G S v := by
  rw [← card_neighborFinset_eq_degree, coloredGraph_neighborFinset_of_notMem_amberSet hv,
    amberDegree_def]

private lemma coloredGraph_neighborFinset_of_mem_beigeSet {G : SimpleGraph V} {S : Set V}
    [DecidableRel (coloredGraph G S).Adj] {v : V} (hv : v ∈ beigeSet G S) :
    (coloredGraph G S).neighborFinset v = amberNeighborFinset G S v :=
  coloredGraph_neighborFinset_of_notMem_amberSet
    (Set.disjoint_right.mp (disjoint_amberSet_beigeSet G S) hv)

private lemma coloredGraph_degree_of_mem_beigeSet {G : SimpleGraph V} {S : Set V}
    [DecidableRel (coloredGraph G S).Adj] {v : V} (hv : v ∈ beigeSet G S) :
    (coloredGraph G S).degree v = amberDegree G S v :=
  coloredGraph_degree_of_notMem_amberSet
    (Set.disjoint_right.mp (disjoint_amberSet_beigeSet G S) hv)

/-- When `G[S]` admits a perfect matching, every beige vertex has amber-degree at least `1`. -/
theorem one_le_amberDegree_of_mem_beigeSet {G : SimpleGraph V} {S : Set V}
    (hM : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) {v : V} (hv : v ∈ beigeSet G S) :
    1 ≤ amberDegree G S v := by
  obtain ⟨_, w, hwA, hadj⟩ := (mem_beigeSet_iff_of_isPerfectMatching hM).mp hv
  exact Finset.one_le_card.mpr ⟨w, mem_amberNeighborFinset.mpr ⟨hadj, hwA⟩⟩

lemma beigeFinset_eq_empty_of_amberFinset_eq_empty {G : SimpleGraph V} {S : Set V}
    (hM : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) (hA : amberFinset G S = ∅) :
    beigeFinset G S = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
  obtain ⟨_, w, hwA, -⟩ := (mem_beigeSet_iff_of_isPerfectMatching hM).mp (mem_beigeFinset.mp hv)
  exact Finset.notMem_empty w (hA ▸ mem_amberFinset.mpr hwA)

/-- Maximum amber-degree $\Delta_A(A) = \sup_{v \in A} \deg_A(v)$ over amber vertices (`0` if $A$
is empty). -/
noncomputable def maxAmberDegreeAmber (G : SimpleGraph V) (S : Set V) : ℕ :=
  (amberFinset G S).sup (amberDegree G S)

lemma maxAmberDegreeAmber_def (G : SimpleGraph V) (S : Set V) :
    maxAmberDegreeAmber G S = (amberFinset G S).sup (amberDegree G S) := by rfl

@[simp]
lemma maxAmberDegreeAmber_le_iff {G : SimpleGraph V} {S : Set V} {k : ℕ} :
    maxAmberDegreeAmber G S ≤ k ↔ ∀ v ∈ amberFinset G S, amberDegree G S v ≤ k :=
  Finset.sup_le_iff

lemma amberDegree_le_maxAmberDegreeAmber {G : SimpleGraph V} {S : Set V} {v : V}
    (hv : v ∈ amberSet G S) : amberDegree G S v ≤ maxAmberDegreeAmber G S :=
  Finset.le_sup (f := amberDegree G S) (mem_amberFinset.mpr hv)

lemma exists_mem_amberFinset_amberDegree_eq {G : SimpleGraph V} {S : Set V}
    (hne : (amberFinset G S).Nonempty) :
    ∃ v ∈ amberFinset G S, amberDegree G S v = maxAmberDegreeAmber G S := by
  obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_sup _ hne (amberDegree G S); exact ⟨v, hv, heq.symm⟩

lemma exists_mem_amberFinset_amberDegree_eq_of_one_le {G : SimpleGraph V} {S : Set V}
    (h : 1 ≤ maxAmberDegreeAmber G S) :
    ∃ v ∈ amberFinset G S, amberDegree G S v = maxAmberDegreeAmber G S := by
  refine exists_mem_amberFinset_amberDegree_eq (Finset.nonempty_iff_ne_empty.mpr fun hE ↦ ?_)
  rw [maxAmberDegreeAmber_def, hE, Finset.sup_empty] at h; exact Nat.not_succ_le_zero 0 h

/-- Maximum amber-degree $\Delta_A(B) = \sup_{w \in B} \deg_A(w)$ over beige vertices (`0` if $B$
is empty). -/
noncomputable def maxAmberDegreeBeige (G : SimpleGraph V) (S : Set V) : ℕ :=
  (beigeFinset G S).sup (amberDegree G S)

lemma maxAmberDegreeBeige_def (G : SimpleGraph V) (S : Set V) :
    maxAmberDegreeBeige G S = (beigeFinset G S).sup (amberDegree G S) := by rfl

@[simp]
lemma maxAmberDegreeBeige_le_iff {G : SimpleGraph V} {S : Set V} {k : ℕ} :
    maxAmberDegreeBeige G S ≤ k ↔ ∀ w ∈ beigeFinset G S, amberDegree G S w ≤ k :=
  Finset.sup_le_iff

lemma amberDegree_le_maxAmberDegreeBeige {G : SimpleGraph V} {S : Set V} {w : V}
    (hw : w ∈ beigeSet G S) : amberDegree G S w ≤ maxAmberDegreeBeige G S :=
  Finset.le_sup (f := amberDegree G S) (mem_beigeFinset.mpr hw)

lemma exists_mem_beigeFinset_amberDegree_eq {G : SimpleGraph V} {S : Set V}
    (hne : (beigeFinset G S).Nonempty) :
    ∃ w ∈ beigeFinset G S, amberDegree G S w = maxAmberDegreeBeige G S := by
  obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_sup _ hne (amberDegree G S); exact ⟨w, hw, heq.symm⟩

lemma exists_mem_beigeFinset_amberDegree_eq_of_one_le {G : SimpleGraph V} {S : Set V}
    (h : 1 ≤ maxAmberDegreeBeige G S) :
    ∃ w ∈ beigeFinset G S, amberDegree G S w = maxAmberDegreeBeige G S := by
  refine exists_mem_beigeFinset_amberDegree_eq (Finset.nonempty_iff_ne_empty.mpr fun hE ↦ ?_)
  rw [maxAmberDegreeBeige_def, hE, Finset.sup_empty] at h; exact Nat.not_succ_le_zero 0 h

lemma one_le_maxAmberDegreeBeige_iff_nonempty {G : SimpleGraph V} {S : Set V}
    (hM : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) :
    1 ≤ maxAmberDegreeBeige G S ↔ (beigeFinset G S).Nonempty := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦ (one_le_amberDegree_of_mem_beigeSet hM
    (mem_beigeFinset.mp hw)).trans (amberDegree_le_maxAmberDegreeBeige (mem_beigeFinset.mp hw))⟩
  obtain ⟨w, hw, -⟩ := exists_mem_beigeFinset_amberDegree_eq_of_one_le h; exact ⟨w, hw⟩

/-- Existence of an amber neighbor of `u` maximizing `setDegree G T` whenever `1 ≤ deg_A(u)`. -/
theorem exists_mem_amberNeighborFinset_max_setDegree {G : SimpleGraph V} {S : Set V} {u : V}
    (T : Finset V) (h : 1 ≤ amberDegree G S u) :
    ∃ u' ∈ amberNeighborFinset G S u,
      ∀ z ∈ amberNeighborFinset G S u, setDegree G T z ≤ setDegree G T u' :=
  Finset.exists_max_image (amberNeighborFinset G S u) (setDegree G T) (Finset.one_le_card.mp h)

/-- The boundary $X = \partial_{G[A]}(N_A[v])$ of $N_A[v]$ in the amber graph $G[A]$. -/
noncomputable def amberBoundary (G : SimpleGraph V) (S : Set V) (v : V) : Finset V := by
  classical
  exact (amberFinset G S \ amberClosedNeighborFinset G S v).filter
    fun u ↦ ∃ z ∈ amberNeighborFinset G S v, G.Adj z u

@[simp, grind =]
lemma mem_amberBoundary {G : SimpleGraph V} {S : Set V} {v u : V} :
    u ∈ amberBoundary G S v ↔
      u ∈ amberSet G S ∧ u ∉ amberClosedNeighborFinset G S v ∧
        ∃ z ∈ amberNeighborFinset G S v, G.Adj z u := by
  classical simp [amberBoundary, and_assoc]

lemma amberBoundary_subset_amberFinset (G : SimpleGraph V) (S : Set V) (v : V) :
    amberBoundary G S v ⊆ amberFinset G S :=
  fun _ hu ↦ mem_amberFinset.mpr (mem_amberBoundary.mp hu).1

lemma disjoint_amberClosedNeighborFinset_amberBoundary (G : SimpleGraph V) (S : Set V) (v : V) :
    Disjoint (amberClosedNeighborFinset G S v) (amberBoundary G S v) :=
  Finset.disjoint_right.mpr fun _ hu ↦ (mem_amberBoundary.mp hu).2.1

/-- For `v ∈ amberSet G S`, `amberBoundary S v` corresponds to the boundary of $N_{G[A]}[v]$ in
`amberGraph G S`. -/
theorem coe_amberBoundary_eq_image_setVertexBoundary {G : SimpleGraph V} {S : Set V} {v : V}
    (hv : v ∈ amberSet G S) :
    (amberBoundary G S v : Set V) =
      Subtype.val '' PaperLib.SimpleGraph.setVertexBoundary (amberGraph G S)
        ((amberGraph G S).closedNeighborSet ⟨v, hv⟩) := by
  ext u
  simp only [Finset.mem_coe, mem_amberBoundary, Set.mem_image, Subtype.exists,
    PaperLib.SimpleGraph.setVertexBoundary_eq_setOf, Set.mem_ofPred_eq, mem_closedNeighborSet,
    Subtype.mk.injEq, amberGraph_adj, mem_amberClosedNeighborFinset, mem_amberNeighborFinset]
  refine ⟨fun ⟨huA, hunot, z, ⟨hvz, hzA⟩, hzu⟩ ↦
    ⟨u, huA, ⟨?_, z, hzA, Or.inr hvz, hzu.symm⟩, rfl⟩, ?_⟩
  · rintro (rfl | hvu)
    · exact hunot (Or.inl rfl)
    · exact hunot (Or.inr ⟨hvu, huA⟩)
  · rintro ⟨_, huA, ⟨hunot, z, hzA, rfl | hvz, huz⟩, rfl⟩
    · exact (hunot (Or.inr huz.symm)).elim
    · exact ⟨huA, fun h ↦ h.elim (fun h ↦ hunot (Or.inl h)) (fun h ↦ hunot (Or.inr h.1)),
        z, ⟨hvz, hzA⟩, huz.symm⟩

/-- The boundary $Y = \partial_{G[A]}(N_A[w])$ for a beige vertex `w` in the amber graph $G[A]$. -/
@[expose]
noncomputable def beigeAmberBoundary (G : SimpleGraph V) (S : Set V) (w : V) : Finset V :=
  amberBoundary G S w

lemma beigeAmberBoundary_eq_amberBoundary (G : SimpleGraph V) (S : Set V) (w : V) :
    beigeAmberBoundary G S w = amberBoundary G S w := by rfl

@[simp, grind =] lemma mem_beigeAmberBoundary {G : SimpleGraph V} {S : Set V} {w u : V} :
    u ∈ beigeAmberBoundary G S w ↔
      u ∈ amberSet G S ∧ u ∉ amberClosedNeighborFinset G S w ∧
        ∃ z ∈ amberNeighborFinset G S w, G.Adj z u := mem_amberBoundary

lemma beigeAmberBoundary_subset_amberFinset (G : SimpleGraph V) (S : Set V) (w : V) :
    beigeAmberBoundary G S w ⊆ amberFinset G S := amberBoundary_subset_amberFinset G S w

lemma disjoint_amberClosedNeighborFinset_beigeAmberBoundary (G : SimpleGraph V) (S : Set V)
    (w : V) : Disjoint (amberClosedNeighborFinset G S w) (beigeAmberBoundary G S w) :=
  disjoint_amberClosedNeighborFinset_amberBoundary G S w

/-- For `w ∉ amberSet G S`, `beigeAmberBoundary S w` corresponds to the boundary of $N_A(w)$ in
`amberGraph G S`. -/
theorem coe_beigeAmberBoundary_eq_image_setVertexBoundary {G : SimpleGraph V} {S : Set V} {w : V}
    (hw : w ∉ amberSet G S) :
    (beigeAmberBoundary G S w : Set V) =
      Subtype.val '' PaperLib.SimpleGraph.setVertexBoundary (amberGraph G S)
        {u : amberSet G S | G.Adj w u.1} := by
  ext u
  simp only [Finset.mem_coe, mem_beigeAmberBoundary, Set.mem_image, Subtype.exists,
    PaperLib.SimpleGraph.setVertexBoundary_eq_setOf, Set.mem_ofPred_eq, amberGraph_adj,
    mem_amberClosedNeighborFinset, mem_amberNeighborFinset]
  refine ⟨fun ⟨huA, hunot, z, ⟨hwz, hzA⟩, hzu⟩ ↦
    ⟨u, huA, ⟨fun hwu ↦ hunot (Or.inr ⟨hwu, huA⟩), z, hzA, hwz, hzu.symm⟩, rfl⟩, ?_⟩
  rintro ⟨_, huA, ⟨hunot, z, hzA, hwz, huz⟩, rfl⟩
  exact ⟨huA, fun h ↦ h.elim (fun h ↦ hw (h ▸ huA)) (fun h ↦ hunot h.1),
    z, ⟨hwz, hzA⟩, huz.symm⟩

lemma mem_amberClosedNeighborFinset_or_mem_amberBoundary {G : SimpleGraph V} {S : Set V}
    {u z x : V} (hz : z ∈ amberNeighborFinset G S u) (hx : x ∈ amberNeighborFinset G S z) :
    x ∈ amberClosedNeighborFinset G S u ∨ x ∈ amberBoundary G S u := by
  by_cases hcl : x ∈ amberClosedNeighborFinset G S u
  · exact Or.inl hcl
  · obtain ⟨hzu, hxA⟩ := mem_amberNeighborFinset.mp hx
    exact Or.inr (mem_amberBoundary.mpr ⟨hxA, hcl, z, hz, hzu⟩)

/-- If `u ∈ S` and `G[S]` has a perfect matching, then for any `z ∈ N_A(u)`, the new amber-degree
`deg_{A'}(z)` in `G_{D ∪ S}` is at most `deg_X(z)` where `X = amberBoundary G D u`. -/
theorem amberDegree_union_le_setDegree_amberBoundary {G : SimpleGraph V} {D S : Set V}
    (hS : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) {u z : V} (huS : u ∈ S)
    (hz : z ∈ amberNeighborFinset G D u) :
    amberDegree G (D ∪ S) z ≤ setDegree G (amberBoundary G D u) z := by
  classical
  rw [amberDegree_def, setDegree]
  refine Finset.card_le_card fun x hx ↦ ?_
  have hxD : x ∈ amberNeighborFinset G D z := amberNeighborFinset_anti Set.subset_union_left z hx
  have hxS : ∀ s ∈ S, ¬ G.Adj s x := (amberSet_union G D S ▸ (mem_amberNeighborFinset.mp hx).2).2
  rcases mem_amberClosedNeighborFinset_or_mem_amberBoundary hz hxD with hcl | hbnd
  · rcases mem_amberClosedNeighborFinset.mp hcl with rfl | ⟨hux, -⟩
    · obtain ⟨M, hM⟩ := hS
      obtain ⟨w, hw, -⟩ := Subgraph.isPerfectMatching_iff.mp hM ⟨x, huS⟩
      exact (hxS w.1 w.2 (M.adj_sub hw).symm).elim
    · exact (hxS u huS hux).elim
  · exact Finset.mem_filter.mpr ⟨hbnd, (mem_amberNeighborFinset.mp hxD).1⟩

/-- The finset $B_i$ of beige vertices in $G_D$ having amber-degree equal to `i`. -/
noncomputable def beigeOfDeg (G : SimpleGraph V) (D : Set V) (i : ℕ) : Finset V := by
  classical exact (beigeFinset G D).filter fun y ↦ amberDegree G D y = i

/-- The finset $B_{\ge 4}$ of beige vertices in $G_D$ having amber-degree at least `4`. -/
noncomputable def beigeGeFour (G : SimpleGraph V) (D : Set V) : Finset V := by
  classical exact (beigeFinset G D).filter fun y ↦ 4 ≤ amberDegree G D y

@[simp, grind =] lemma mem_beigeOfDeg {G : SimpleGraph V} {D : Set V} {i : ℕ} {y : V} :
    y ∈ beigeOfDeg G D i ↔ y ∈ beigeSet G D ∧ amberDegree G D y = i := by simp [beigeOfDeg]

@[simp, grind =] lemma mem_beigeGeFour {G : SimpleGraph V} {D : Set V} {y : V} :
    y ∈ beigeGeFour G D ↔ y ∈ beigeSet G D ∧ 4 ≤ amberDegree G D y := by simp [beigeGeFour]

lemma mem_beigeOfDeg_iff_coloredGraph_degree (G : SimpleGraph V) (D : Set V)
    [DecidableRel (coloredGraph G D).Adj] {i : ℕ} {y : V} :
    y ∈ beigeOfDeg G D i ↔ y ∈ beigeSet G D ∧ (coloredGraph G D).degree y = i := by
  rw [mem_beigeOfDeg]; exact and_congr_right fun hy ↦ by rw [coloredGraph_degree_of_mem_beigeSet hy]

lemma mem_beigeGeFour_iff_coloredGraph_degree (G : SimpleGraph V) (D : Set V)
    [DecidableRel (coloredGraph G D).Adj] {y : V} :
    y ∈ beigeGeFour G D ↔ y ∈ beigeSet G D ∧ 4 ≤ (coloredGraph G D).degree y := by
  rw [mem_beigeGeFour]
  exact and_congr_right fun hy ↦ by rw [coloredGraph_degree_of_mem_beigeSet hy]

lemma beigeOfDeg_subset_beigeFinset (G : SimpleGraph V) (D : Set V) (i : ℕ) :
    beigeOfDeg G D i ⊆ beigeFinset G D := fun _ hy ↦ mem_beigeFinset.mpr (mem_beigeOfDeg.mp hy).1

lemma beigeGeFour_subset_beigeFinset (G : SimpleGraph V) (D : Set V) :
    beigeGeFour G D ⊆ beigeFinset G D := fun _ hy ↦ mem_beigeFinset.mpr (mem_beigeGeFour.mp hy).1

lemma disjoint_beigeOfDeg (G : SimpleGraph V) (D : Set V) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (beigeOfDeg G D i) (beigeOfDeg G D j) :=
  Finset.disjoint_left.mpr fun _ hi hj ↦
    hij ((mem_beigeOfDeg.mp hi).2.symm.trans (mem_beigeOfDeg.mp hj).2)

lemma disjoint_beigeGeFour_beigeOfDeg (G : SimpleGraph V) (D : Set V) {i : ℕ} (hi : i < 4) :
    Disjoint (beigeGeFour G D) (beigeOfDeg G D i) :=
  Finset.disjoint_left.mpr fun _ hge heq ↦ by
    have h4 := (mem_beigeGeFour.mp hge).2; have hdeg := (mem_beigeOfDeg.mp heq).2; omega

/-- When `G[D]` admits a perfect matching, $B = B_{\ge 4} \cup B_3 \cup B_2 \cup B_1$. -/
theorem beigeFinset_eq_union [DecidableEq V] {G : SimpleGraph V} {D : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) :
    beigeFinset G D =
      beigeGeFour G D ∪ beigeOfDeg G D 3 ∪ beigeOfDeg G D 2 ∪ beigeOfDeg G D 1 := by
  ext y; simp only [mem_beigeFinset, Finset.mem_union, mem_beigeGeFour, mem_beigeOfDeg]
  refine ⟨fun hy ↦ ?_, fun h ↦ ?_⟩
  · have h1 := one_le_amberDegree_of_mem_beigeSet hD hy
    obtain hge | h3 | h2 | h1' :
        4 ≤ amberDegree G D y ∨ amberDegree G D y = 3 ∨ amberDegree G D y = 2 ∨
          amberDegree G D y = 1 := by omega
    · exact Or.inl (Or.inl (Or.inl ⟨hy, hge⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hy, h3⟩))
    · exact Or.inl (Or.inr ⟨hy, h2⟩)
    · exact Or.inr ⟨hy, h1'⟩
  · rcases h with ((⟨hy, -⟩ | ⟨hy, -⟩) | ⟨hy, -⟩) | ⟨hy, -⟩ <;> exact hy

/-- Decomposition of any sum over `beigeFinset G D` along $(B_{\ge 4}, B_3, B_2, B_1)$ when `G[D]`
admits a perfect matching. -/
theorem sum_beigeFinset_eq {M : Type*} [AddCommMonoid M] {G : SimpleGraph V} {D : Set V}
    (hD : ∃ P : (G.induce D).Subgraph, P.IsPerfectMatching) (f : V → M) :
    ∑ v ∈ beigeFinset G D, f v =
      (∑ v ∈ beigeGeFour G D, f v) + (∑ v ∈ beigeOfDeg G D 3, f v) +
        (∑ v ∈ beigeOfDeg G D 2, f v) + (∑ v ∈ beigeOfDeg G D 1, f v) := by
  classical
  have hd3 := disjoint_beigeGeFour_beigeOfDeg G D (i := 3) (by omega)
  have hd2 := Finset.disjoint_union_left.mpr
    ⟨disjoint_beigeGeFour_beigeOfDeg G D (i := 2) (by omega),
      disjoint_beigeOfDeg G D (i := 3) (j := 2) (by omega)⟩
  have hd1 := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr
      ⟨disjoint_beigeGeFour_beigeOfDeg G D (i := 1) (by omega),
        disjoint_beigeOfDeg G D (i := 3) (j := 1) (by omega)⟩,
      disjoint_beigeOfDeg G D (i := 2) (j := 1) (by omega)⟩
  rw [beigeFinset_eq_union hD, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3]

lemma card_beigeFinset_eq {G : SimpleGraph V} {D : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) :
    (beigeFinset G D).card =
      (beigeGeFour G D).card + (beigeOfDeg G D 3).card + (beigeOfDeg G D 2).card +
        (beigeOfDeg G D 1).card := by
  simpa only [Finset.card_eq_sum_ones] using sum_beigeFinset_eq hD fun _ ↦ (1 : ℕ)

lemma beigeOfDeg_eq_empty_of_maxAmberDegreeBeige_lt {G : SimpleGraph V} {D : Set V} {i : ℕ}
    (h : maxAmberDegreeBeige G D < i) : beigeOfDeg G D i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
  obtain ⟨hyB, hdeg⟩ := mem_beigeOfDeg.mp hy
  have hle := amberDegree_le_maxAmberDegreeBeige hyB; omega

lemma beigeGeFour_eq_beigeOfDeg_four {G : SimpleGraph V} {D : Set V}
    (h : maxAmberDegreeBeige G D ≤ 4) : beigeGeFour G D = beigeOfDeg G D 4 := by
  ext y; simp only [mem_beigeGeFour, mem_beigeOfDeg]
  refine ⟨fun ⟨hy, h4⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, h4⟩ ↦ ⟨hy, by omega⟩⟩
  have hle := (amberDegree_le_maxAmberDegreeBeige hy).trans h; omega

lemma beigeGeFour_eq_empty {G : SimpleGraph V} {D : Set V} (h : maxAmberDegreeBeige G D ≤ 3) :
    beigeGeFour G D = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
  obtain ⟨hyB, h4⟩ := mem_beigeGeFour.mp hy
  have hle := (amberDegree_le_maxAmberDegreeBeige hyB).trans h; omega

lemma beigeFinset_eq_of_maxAmberDegreeBeige_le_four [DecidableEq V] {G : SimpleGraph V}
    {D : Set V} (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (h : maxAmberDegreeBeige G D ≤ 4) :
    beigeFinset G D =
      beigeOfDeg G D 4 ∪ beigeOfDeg G D 3 ∪ beigeOfDeg G D 2 ∪ beigeOfDeg G D 1 := by
  rw [beigeFinset_eq_union hD, beigeGeFour_eq_beigeOfDeg_four h]

lemma beigeFinset_eq_of_maxAmberDegreeBeige_le_three [DecidableEq V] {G : SimpleGraph V}
    {D : Set V} (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (h : maxAmberDegreeBeige G D ≤ 3) :
    beigeFinset G D = beigeOfDeg G D 3 ∪ beigeOfDeg G D 2 ∪ beigeOfDeg G D 1 := by
  rw [beigeFinset_eq_union hD, beigeGeFour_eq_empty h, Finset.empty_union]

lemma beigeFinset_eq_of_maxAmberDegreeBeige_le_two [DecidableEq V] {G : SimpleGraph V}
    {D : Set V} (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (h : maxAmberDegreeBeige G D ≤ 2) : beigeFinset G D = beigeOfDeg G D 2 ∪ beigeOfDeg G D 1 := by
  rw [beigeFinset_eq_of_maxAmberDegreeBeige_le_three hD (by omega),
    beigeOfDeg_eq_empty_of_maxAmberDegreeBeige_lt (by omega : maxAmberDegreeBeige G D < 3),
    Finset.empty_union]

end FiniteColoredGraph

end Papers.arxiv_2505_01815
