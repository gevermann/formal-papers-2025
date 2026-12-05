module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Zhou, Changjiang Bu, "Spectral
   characterizations of local structures of graphs and hypergraphs", arXiv:2512.00896 (v1),
   https://arxiv.org/abs/2512.00896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.SchrijverGram
public import PaperLib.Combinatorics.AssociationScheme.VectorChromatic
public import PaperLib.Combinatorics.Hypergraph.HypergraphLagrangian
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2512_00896.HypergraphDefs

/-!
# Clique Hypergraph and Local Chromatic Definitions (`arXiv:2512.00896v1`)

Clique-hypergraph, local induced graph, local chromatic, and $2$-distance representation
definitions for Jiang Zhou and Changjiang Bu, *Spectral characterizations of local structures
of graphs and hypergraphs* (`arXiv:2512.00896v1`):

- **Clique hypergraphs and $r$-clique spectral parameters**: `cliqueHypergraph` ($H_r$),
  `cliqueSpectralRadius` ($\rho_r(G)$), `cliqueEdgeSubgraph` ($\widetilde{G}$ / $H$),
  `cliqueSpectralRatio` ($\gamma_r(G)$), and `localInducedGraph` ($G_u$).
- **Local chromatic parameters and $2$-distance tensors**: `localColorMax`, `localChromaticNumber`
  ($\psi(G)$), `localVectorChromaticNumber` ($\phi(G)$), `IsTwoDistanceRep`,
  `weightedThreeCliqueTensor` ($\mathcal{A}_f(G)$), and `muF` ($\mu_f(G)$).

## Main declarations

- `Papers.arxiv_2512_00896.cliqueHypergraph`, `cliqueSpectralRadius`, `cliqueEdgeSubgraph`,
  `cliqueSpectralRatio`, `localInducedGraph`
- `Papers.arxiv_2512_00896.localColorMax`, `localChromaticNumber`,
  `localVectorChromaticNumber`, `IsTwoDistanceRep`, `weightedThreeCliqueTensor`, `muF`
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2512_00896

/-! ### Clique hypergraphs, $r$-clique spectral ratio, and local induced graphs -/

section CliqueDefs

/-- The **$r$-clique hypergraph** $H_r$ of a finite simple graph `G`: its edges are the
`r`-cliques of `G`. -/
noncomputable def cliqueHypergraph (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : TauCeti.UniformHypergraph r V where
  edges := by classical exact G.cliqueFinset r
  edge_card e he := by
    classical
    exact (SimpleGraph.mem_cliqueFinset_iff.mp he).card_eq

@[simp]
theorem mem_cliqueHypergraph_edges_iff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {e : Finset V} :
    e ∈ (cliqueHypergraph r G).edges ↔ G.IsNClique r e := by
  classical
  change e ∈ @SimpleGraph.cliqueFinset V G _ _ (Classical.decRel G.Adj) r ↔ G.IsNClique r e
  exact @SimpleGraph.mem_cliqueFinset_iff V G _ _ (Classical.decRel G.Adj) r e

theorem card_edges_cliqueHypergraph (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(cliqueHypergraph r G).edges = #(G.cliqueFinset r) := by
  congr 1
  ext e
  rw [mem_cliqueHypergraph_edges_iff, SimpleGraph.mem_cliqueFinset_iff]

/-- The **$r$-clique spectral radius** $\rho_r(G)$ of a finite simple graph `G`. -/
noncomputable def cliqueSpectralRadius (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℝ :=
  (cliqueHypergraph r G).toHypergraph.spectralRadius r

lemma cliqueSpectralRadius_def (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    cliqueSpectralRadius r G = (cliqueHypergraph r G).toHypergraph.spectralRadius r := by
  rfl

theorem cliqueSpectralRadius_nonneg (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : 0 ≤ cliqueSpectralRadius r G := by
  rw [cliqueSpectralRadius_def]
  exact (cliqueHypergraph r G).toHypergraph.spectralRadius_nonneg r

/-- The **$r$-clique edge subgraph** $\widetilde{G}$ of `G`: the spanning subgraph obtained by
retaining only those edges contained in at least one `r`-clique of `G`. -/
noncomputable def cliqueEdgeSubgraph (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : SimpleGraph V :=
  (cliqueHypergraph r G).primalGraph

lemma cliqueEdgeSubgraph_eq_primalGraph (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    cliqueEdgeSubgraph r G = (cliqueHypergraph r G).primalGraph := by
  rfl

theorem cliqueEdgeSubgraph_adj_iff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} :
    (cliqueEdgeSubgraph r G).Adj u v ↔
      u ≠ v ∧ ∃ C : Finset V, G.IsNClique r C ∧ u ∈ C ∧ v ∈ C := by
  rw [cliqueEdgeSubgraph_eq_primalGraph, TauCeti.UniformHypergraph.primalGraph_adj]
  simp only [mem_cliqueHypergraph_edges_iff]

theorem cliqueEdgeSubgraph_le (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : cliqueEdgeSubgraph r G ≤ G := by
  intro u v huv
  rcases cliqueEdgeSubgraph_adj_iff.mp huv with ⟨hne, C, hC, hu, hv⟩
  exact hC.isClique hu hv hne

private lemma isNClique_three_of_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V} {i j k : V}
    (hij : G.Adj i j) (hik : G.Adj i k) (hjk : G.Adj j k) :
    G.IsNClique 3 ({i, j, k} : Finset V) := by
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact hij
    · exact hik
    · exact hij.symm
    · exact absurd rfl hab
    · exact hjk
    · exact hik.symm
    · exact hjk.symm
    · exact absurd rfl hab
  · rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hij, G.ne_of_adj hik]),
      Finset.card_pair (G.ne_of_adj hjk)]

private lemma toHypergraph_primalGraph_adj {r : ℕ} {V : Type*}
    (H : TauCeti.UniformHypergraph r V) (u v : V) :
    H.toHypergraph.primalGraph.Adj u v ↔ H.primalGraph.Adj u v := by
  rw [Hypergraph.primalGraph_adj, TauCeti.UniformHypergraph.primalGraph_adj]
  dsimp [Hypergraph.Adj]
  constructor
  · rintro ⟨hne, e, he, hu, hv⟩
    rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he
    rcases he with ⟨s, hs, rfl⟩
    exact ⟨hne, s, hs, hu, hv⟩
  · rintro ⟨hne, s, hs, hu, hv⟩
    exact ⟨hne, (s : Set V),
      TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr hs, hu, hv⟩

theorem cliqueEdgeSubgraph_two_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : cliqueEdgeSubgraph 2 G = G := by
  ext u v
  constructor
  · exact fun huv ↦ cliqueEdgeSubgraph_le 2 G huv
  · intro huv
    rw [cliqueEdgeSubgraph_adj_iff]
    refine ⟨G.ne_of_adj huv, {u, v}, ⟨?_, Finset.card_pair (G.ne_of_adj huv)⟩,
      Finset.mem_insert_self u {v}, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact huv
    · exact huv.symm
    · exact absurd rfl hab

theorem cliqueSpectralRadius_two_eq_adjSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    cliqueSpectralRadius 2 G = G.adjSpectralRadius := by
  let H := cliqueHypergraph 2 G
  let _ : DecidableRel H.toHypergraph.primalGraph.Adj :=
    Classical.decRel H.toHypergraph.primalGraph.Adj
  rw [cliqueSpectralRadius_def,
    Hypergraph.spectralRadius_two_eq_primalGraph H.isUniform_toHypergraph]
  have hiso : H.toHypergraph.primalGraph ≃g G :=
    { toEquiv := Equiv.refl V
      map_rel_iff' := by
        intro a b
        simp only [Equiv.refl_apply]
        rw [toHypergraph_primalGraph_adj, ← cliqueEdgeSubgraph_eq_primalGraph,
          cliqueEdgeSubgraph_two_eq] }
  exact SimpleGraph.Iso.adjSpectralRadius_eq hiso

/-- The **$r$-clique spectral ratio** $\gamma_r(G) = \rho_r(G) / \rho_2(\widetilde{G})$ of a
finite simple graph `G` (totalized to `0` when $\rho_2(\widetilde{G}) = 0$). -/
noncomputable def cliqueSpectralRatio (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℝ :=
  spectralRadiusRatio (cliqueHypergraph r G)

lemma cliqueSpectralRatio_def (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    cliqueSpectralRatio r G = spectralRadiusRatio (cliqueHypergraph r G) := by
  rfl

theorem cliqueSpectralRatio_eq_div (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (cliqueEdgeSubgraph r G).Adj] :
    cliqueSpectralRatio r G =
      cliqueSpectralRadius r G / (cliqueEdgeSubgraph r G).adjSpectralRadius := by
  rw [cliqueSpectralRatio_def, spectralRadiusRatio_def, cliqueSpectralRadius_def]
  congr 1
  exact @SimpleGraph.adjSpectralRadius_congr V _ (cliqueEdgeSubgraph r G)
    (Classical.decRel (cliqueEdgeSubgraph r G).Adj) _

theorem cliqueSpectralRatio_nonneg (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : 0 ≤ cliqueSpectralRatio r G :=
  spectralRadiusRatio_nonneg (cliqueHypergraph r G)

/-- The **local induced subgraph** $G_u$ induced by the open neighborhood `G.neighborSet u`. -/
def localInducedGraph {V : Type*} (G : SimpleGraph V) (u : V) :
    SimpleGraph (G.neighborSet u) :=
  G.induce (G.neighborSet u)

/-- Decidability of adjacency in the local induced subgraph `localInducedGraph G u`. -/
scoped instance instDecidableRelLocalInducedGraphAdj {V : Type*} (G : SimpleGraph V) (u : V)
    [DecidableRel G.Adj] : DecidableRel (localInducedGraph G u).Adj :=
  inferInstanceAs (DecidableRel (G.induce (G.neighborSet u)).Adj)

@[simp]
theorem localInducedGraph_adj {V : Type*} {G : SimpleGraph V} {u : V}
    (x y : G.neighborSet u) :
    (localInducedGraph G u).Adj x y ↔ G.Adj x.1 y.1 := by
  rfl

theorem linkHypergraph_cliqueHypergraph_embeds {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (linkHypergraph (cliqueHypergraph r G) u).Embeds
      (cliqueHypergraph (r - 1) (localInducedGraph G u)) := by
  let H := cliqueHypergraph r G
  let f : ↥(H.primalGraph.neighborFinset u) → ↥(G.neighborSet u) := fun v ↦
    ⟨v.1, cliqueEdgeSubgraph_le r G ((SimpleGraph.mem_neighborFinset H.primalGraph u v.1).mp v.2)⟩
  have hfinj : Function.Injective f := fun v₁ v₂ h ↦
    Subtype.ext (congrArg (Subtype.val : ↥(G.neighborSet u) → V) h)
  refine TauCeti.UniformHypergraph.embeds_iff.mpr
    ⟨f, TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨hfinj, ?_⟩⟩
  rw [TauCeti.UniformHypergraph.isHom_iff]
  intro s hs
  have hscard : #s = r - 1 := (linkHypergraph H u).edge_card s hs
  rw [mem_linkHypergraph_edges_iff] at hs
  rcases hs with ⟨e, he, _, hmap⟩
  rw [mem_cliqueHypergraph_edges_iff] at he ⊢
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    rw [localInducedGraph_adj]
    rcases Finset.mem_image.mp ha with ⟨a₀, ha₀, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b₀, hb₀, rfl⟩
    have hae : a₀.1 ∈ e := by
      have hm : a₀.1 ∈ e.erase u := by
        rw [← hmap]; exact Finset.mem_map.mpr ⟨a₀, ha₀, rfl⟩
      exact Finset.mem_of_mem_erase hm
    have hbe : b₀.1 ∈ e := by
      have hm : b₀.1 ∈ e.erase u := by
        rw [← hmap]; exact Finset.mem_map.mpr ⟨b₀, hb₀, rfl⟩
      exact Finset.mem_of_mem_erase hm
    exact he.isClique hae hbe (fun heq ↦ hab (Subtype.ext heq))
  · rw [Finset.card_image_of_injective s hfinj, hscard]

theorem linkHypergraph_cliqueHypergraph_spectralRadius_le {r : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (hr : 3 ≤ r) (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (linkHypergraph (cliqueHypergraph r G) u).toHypergraph.spectralRadius (r - 1) ≤
      cliqueSpectralRadius (r - 1) (localInducedGraph G u) := by
  rw [cliqueSpectralRadius_def]
  exact TauCeti.UniformHypergraph.spectralRadius_le_of_embeds _ (by omega)
    (linkHypergraph_cliqueHypergraph_embeds G u)

theorem linkHypergraph_cliqueHypergraph_three_primalGraph_iso {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (u : V) :
    Nonempty ((linkHypergraph (cliqueHypergraph 3 G) u).primalGraph ≃g
      localInducedGraph (cliqueEdgeSubgraph 3 G) u) := by
  let H := cliqueHypergraph 3 G
  let K := cliqueEdgeSubgraph 3 G
  let φ : ↥(H.primalGraph.neighborFinset u) ≃ ↥(K.neighborSet u) :=
    { toFun := fun v ↦
        ⟨v.1, (SimpleGraph.mem_neighborFinset H.primalGraph u v.1).mp v.2⟩
      invFun := fun v ↦
        ⟨v.1, (SimpleGraph.mem_neighborFinset H.primalGraph u v.1).mpr v.2⟩
      left_inv := fun v ↦ by ext; rfl
      right_inv := fun v ↦ by ext; rfl }
  refine ⟨⟨φ, ?_⟩⟩
  intro x y
  change K.Adj x.1 y.1 ↔ (linkHypergraph H u).primalGraph.Adj x y
  rw [TauCeti.UniformHypergraph.primalGraph_adj]
  constructor
  · intro hKxy
    have hne : x ≠ y := fun h ↦ K.ne_of_adj hKxy (congrArg Subtype.val h)
    have hKux : K.Adj u x.1 := (SimpleGraph.mem_neighborFinset H.primalGraph u x.1).mp x.2
    have hKuy : K.Adj u y.1 := (SimpleGraph.mem_neighborFinset H.primalGraph u y.1).mp y.2
    have hGux : G.Adj u x.1 := cliqueEdgeSubgraph_le 3 G hKux
    have hGuy : G.Adj u y.1 := cliqueEdgeSubgraph_le 3 G hKuy
    have hGxy : G.Adj x.1 y.1 := cliqueEdgeSubgraph_le 3 G hKxy
    have hu_ne_x : u ≠ x.1 := G.ne_of_adj hGux
    have hu_ne_y : u ≠ y.1 := G.ne_of_adj hGuy
    have hclq : G.IsNClique 3 ({u, x.1, y.1} : Finset V) := isNClique_three_of_adj hGux hGuy hGxy
    have hex : ({x, y} : Finset ↥(H.primalGraph.neighborFinset u)) ∈
        (linkHypergraph H u).edges := by
      rw [mem_linkHypergraph_edges_iff]
      refine ⟨{u, x.1, y.1}, mem_cliqueHypergraph_edges_iff.mpr hclq,
        Finset.mem_insert_self u _, ?_⟩
      ext v
      simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
        Function.Embedding.coeFn_mk, Finset.mem_erase]
      constructor
      · rintro ⟨w, rfl | rfl, rfl⟩
        · exact ⟨hu_ne_x.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hu_ne_y.symm, Or.inr (Or.inr rfl)⟩
      · rintro ⟨hvu, rfl | rfl | rfl⟩
        · exact absurd rfl hvu
        · exact ⟨x, Or.inl rfl, rfl⟩
        · exact ⟨y, Or.inr rfl, rfl⟩
    exact ⟨hne, {x, y}, hex, Finset.mem_insert_self x _,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
  · rintro ⟨hxy, f, hf, hxf, hyf⟩
    rw [mem_linkHypergraph_edges_iff] at hf
    rcases hf with ⟨e, he, _, hmap⟩
    rw [mem_cliqueHypergraph_edges_iff] at he
    have hxe : x.1 ∈ e := by
      have hm : x.1 ∈ e.erase u := by rw [← hmap]; exact Finset.mem_map.mpr ⟨x, hxf, rfl⟩
      exact Finset.mem_of_mem_erase hm
    have hye : y.1 ∈ e := by
      have hm : y.1 ∈ e.erase u := by rw [← hmap]; exact Finset.mem_map.mpr ⟨y, hyf, rfl⟩
      exact Finset.mem_of_mem_erase hm
    exact cliqueEdgeSubgraph_adj_iff.mpr ⟨fun h ↦ hxy (Subtype.ext h), e, he, hxe, hye⟩

theorem linkHypergraph_cliqueHypergraph_three_spectralRadius_eq {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (u : V)
    [DecidableRel (cliqueEdgeSubgraph 3 G).Adj] :
    (linkHypergraph (cliqueHypergraph 3 G) u).toHypergraph.spectralRadius 2 =
      (localInducedGraph (cliqueEdgeSubgraph 3 G) u).adjSpectralRadius := by
  let L := linkHypergraph (cliqueHypergraph 3 G) u
  let _ : DecidableRel L.toHypergraph.primalGraph.Adj :=
    Classical.decRel L.toHypergraph.primalGraph.Adj
  let _ : DecidableRel L.primalGraph.Adj := Classical.decRel L.primalGraph.Adj
  rw [Hypergraph.spectralRadius_two_eq_primalGraph L.isUniform_toHypergraph]
  have hiso0 : L.toHypergraph.primalGraph ≃g L.primalGraph :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro a b
        simp only [Equiv.refl_apply]
        exact (toHypergraph_primalGraph_adj L a b).symm }
  obtain ⟨hiso⟩ := linkHypergraph_cliqueHypergraph_three_primalGraph_iso G u
  exact SimpleGraph.Iso.adjSpectralRadius_eq (hiso0.trans hiso)

end CliqueDefs

/-! ### Local chromatic number, local vector chromatic number, and $2$-distance tensors -/

section LocalChromaticDefs

/-- For a proper vertex coloring `c`, the maximum number of distinct colors appearing in the open
neighborhood of a vertex. -/
noncomputable def localColorMax {V α : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring α) : ℕ := by
  classical
  exact Finset.univ.sup fun v : V ↦
    #((Finset.univ.filter fun u : V ↦ G.Adj v u).image c)

theorem localColorMax_def {V α : Type*} [Fintype V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] (c : G.Coloring α) :
    localColorMax c =
      Finset.univ.sup fun v : V ↦ #((G.neighborFinset v).image c) := by
  refine Finset.sup_congr rfl fun v _ ↦ ?_
  refine Finset.card_bij (fun a _ ↦ a) ?_ (fun _ _ _ _ h ↦ h) ?_
  · intro a ha
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨u, hu, rfl⟩
    exact Finset.mem_image_of_mem c ((SimpleGraph.mem_neighborFinset G v u).mpr hu)
  · intro a ha
    rw [Finset.mem_image] at ha
    rcases ha with ⟨u, hu, rfl⟩
    rw [SimpleGraph.mem_neighborFinset] at hu
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨c u, ⟨u, hu, rfl⟩, rfl⟩

theorem card_image_neighbor_le_localColorMax {V α : Type*} [Fintype V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] (c : G.Coloring α) (v : V) :
    #((G.neighborFinset v).image c) ≤ localColorMax c := by
  rw [localColorMax_def c]
  exact Finset.le_sup (f := fun w : V ↦ #((G.neighborFinset w).image c)) (Finset.mem_univ v)

/-- The **local chromatic number**
$\psi(G) = 1 + \min_c \max_{v \in V(G)} |\{c(u) : u \in N_G(v)\}|$ of a finite simple graph `G`. -/
noncomputable def localChromaticNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact 1 + sInf {k : ℕ | ∃ c : G.Coloring (Fin (Fintype.card V)), k = localColorMax c}

theorem localChromaticNumber_pos {V : Type*} [Fintype V] (G : SimpleGraph V) :
    1 ≤ localChromaticNumber G := by
  rw [localChromaticNumber]
  omega

theorem exists_coloring_localChromaticNumber {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ c : G.Coloring (Fin (Fintype.card V)), localChromaticNumber G = 1 + localColorMax c := by
  classical
  let S : Set ℕ := {k : ℕ | ∃ c : G.Coloring (Fin (Fintype.card V)), k = localColorMax c}
  let c0 : G.Coloring (Fin (Fintype.card V)) :=
    SimpleGraph.Coloring.mk (Fintype.equivFin V) fun {u v} huv h ↦
      G.ne_of_adj huv ((Fintype.equivFin V).injective h)
  have hne : S.Nonempty := ⟨localColorMax c0, c0, rfl⟩
  obtain ⟨c, hc⟩ := Nat.sInf_mem hne
  exact ⟨c, by rw [localChromaticNumber, ← hc]⟩

theorem localChromaticNumber_le_add_localColorMax {V α : Type*} [Fintype V]
    {G : SimpleGraph V} (c : G.Coloring α) :
    localChromaticNumber G ≤ 1 + localColorMax c := by
  let _ : DecidableEq α := Classical.decEq α
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let img : Finset α := Finset.univ.image c
  have hcard : #img ≤ Fintype.card V := Finset.card_image_le.trans_eq Finset.card_univ
  let e : ↥img ≃ Fin #img := Fintype.equivFinOfCardEq (Fintype.card_coe img)
  let gFun : V → Fin (Fintype.card V) := fun v ↦
    Fin.castLE hcard (e ⟨c v, Finset.mem_image_of_mem c (Finset.mem_univ v)⟩)
  have hgFun_injOn : ∀ u v : V, gFun u = gFun v → c u = c v := fun u v h ↦ by
    have h1 := e.injective (Fin.castLE_injective hcard h)
    exact congrArg Subtype.val h1
  let g : G.Coloring (Fin (Fintype.card V)) :=
    SimpleGraph.Coloring.mk gFun fun {u v} huv h ↦ c.valid huv (hgFun_injOn u v h)
  have hmax : localColorMax g = localColorMax c := by
    rw [localColorMax_def g, localColorMax_def c]
    refine Finset.sup_congr rfl fun v _ ↦ ?_
    have ha_img : ∀ a ∈ (G.neighborFinset v).image c, a ∈ img := fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨u, _, rfl⟩
      exact Finset.mem_image_of_mem c (Finset.mem_univ u)
    refine (Finset.card_bij
      (fun a ha ↦ Fin.castLE hcard (e ⟨a, ha_img a ha⟩))
      ?_ ?_ ?_).symm
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      exact Finset.mem_image_of_mem g hu
    · intro a₁ _ a₂ _ heq
      have h1 := e.injective (Fin.castLE_injective hcard heq)
      exact congrArg Subtype.val h1
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      exact ⟨c u, Finset.mem_image_of_mem c hu, rfl⟩
  rw [localChromaticNumber, ← hmax]
  have hmem : localColorMax g ∈
      {k : ℕ | ∃ c : G.Coloring (Fin (Fintype.card V)), k = localColorMax c} := ⟨g, rfl⟩
  exact Nat.add_le_add_left (Nat.sInf_le hmem) 1

/-- The **local vector chromatic number** $\phi(G) = 1 + \max_{u \in V(G)} \chi_v(G_u)$ of a
finite simple graph `G` (returning `1` on an empty vertex type). -/
noncomputable def localVectorChromaticNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℝ := by
  classical
  exact if h : (Finset.univ : Finset V).Nonempty then
    1 + Finset.univ.sup' h fun u : V ↦ (localInducedGraph G u).vectorChromaticNumber
  else 1

theorem localVectorChromaticNumber_eq_one_add_sup' {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    localVectorChromaticNumber G =
      1 + Finset.univ.sup' Finset.univ_nonempty
        fun u : V ↦ (localInducedGraph G u).vectorChromaticNumber := by
  classical
  simp [localVectorChromaticNumber, Finset.univ_nonempty]

theorem add_vectorChromaticNumber_le_localVectorChromaticNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u : V) :
    1 + (localInducedGraph G u).vectorChromaticNumber ≤ localVectorChromaticNumber G := by
  have _ : Nonempty V := ⟨u⟩
  rw [localVectorChromaticNumber_eq_one_add_sup']
  have hle := Finset.le_sup'
    (fun v : V ↦ (localInducedGraph G v).vectorChromaticNumber)
    (Finset.mem_univ u)
  linarith

theorem three_le_localVectorChromaticNumber {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : 3 ≤ localVectorChromaticNumber G := by
  classical
  obtain ⟨u⟩ := ‹Nonempty V›
  have h2 : (2 : ℝ) ≤ (localInducedGraph G u).vectorChromaticNumber :=
    (localInducedGraph G u).two_le_vectorChromaticNumber
  linarith [add_vectorChromaticNumber_le_localVectorChromaticNumber G u]

/-- A **$2$-distance representation** of a simple graph `G`: unit real vectors `f v` whose
pairwise inner products are nonnegative and vanish at graph distance `2`. -/
def IsTwoDistanceRep {V : Type*} (G : SimpleGraph V) {d : ℕ}
    (f : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i : V, ‖f i‖ = 1) ∧
  (∀ i j : V, G.edist i j = 2 → inner ℝ (f i) (f j) = 0) ∧
  (∀ i j : V, 0 ≤ inner ℝ (f i) (f j))

theorem isTwoDistanceRep_iff {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {f : V → EuclideanSpace ℝ (Fin d)} :
    IsTwoDistanceRep G f ↔
      (∀ i : V, ‖f i‖ = 1) ∧
      (∀ i j : V, G.edist i j = 2 → inner ℝ (f i) (f j) = 0) ∧
      (∀ i j : V, 0 ≤ inner ℝ (f i) (f j)) := by
  rfl

theorem isTwoDistanceRep_iff_dist {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {f : V → EuclideanSpace ℝ (Fin d)} :
    IsTwoDistanceRep G f ↔
      (∀ i : V, ‖f i‖ = 1) ∧
      (∀ i j : V, G.dist i j = 2 → inner ℝ (f i) (f j) = 0) ∧
      (∀ i j : V, 0 ≤ inner ℝ (f i) (f j)) := by
  simp only [isTwoDistanceRep_iff]
  have heq : ∀ i j : V, G.edist i j = 2 ↔ G.dist i j = 2 := fun i j ↦ by
    constructor
    · intro h
      rw [SimpleGraph.dist, h]
      rfl
    · intro h
      rw [SimpleGraph.dist] at h
      exact (ENat.toNat_eq_iff (by norm_num)).mp h
  simp_rw [heq]

theorem isOrthonormalRep_localInducedGraph_cliqueEdgeSubgraph_three {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ}
    {f : V → EuclideanSpace ℝ (Fin d)} (hf : IsTwoDistanceRep G f) (i : V) :
    (localInducedGraph (cliqueEdgeSubgraph 3 G) i).IsOrthonormalRep
        (fun v : (cliqueEdgeSubgraph 3 G).neighborSet i ↦ f v.1) ∧
      ∀ u v : (cliqueEdgeSubgraph 3 G).neighborSet i, 0 ≤ inner ℝ (f u.1) (f v.1) := by
  let H := cliqueEdgeSubgraph 3 G
  refine ⟨⟨fun v ↦ hf.1 v.1, fun u v huv hadj ↦ ?_⟩, fun u v ↦ hf.2.2 u.1 v.1⟩
  have hne : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
  have hGiu : G.Adj i u.1 := cliqueEdgeSubgraph_le 3 G u.2
  have hGiv : G.Adj i v.1 := cliqueEdgeSubgraph_le 3 G v.2
  have hnotG : ¬ G.Adj u.1 v.1 := by
    intro hGuv
    apply hadj
    rw [localInducedGraph_adj]
    exact cliqueEdgeSubgraph_adj_iff.mpr ⟨hne, {i, u.1, v.1},
      isNClique_three_of_adj hGiu hGiv hGuv,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hed : G.edist u.1 v.1 = 2 :=
    SimpleGraph.edist_eq_two_iff.mpr ⟨hne, hnotG, ⟨i, hGiu.symm, hGiv.symm⟩⟩
  exact hf.2.1 u.1 v.1 hed

/-- The **weighted $3$-clique tensor** $\mathcal{A}_f(G)$ associated with a graph `G` and a
$2$-distance representation `f`: $(\mathcal{A}_f(G))_{ijk} = \langle f(j), f(k) \rangle$
when $\{i, j, k\}$ is a triangle of `G`, and `0` otherwise. -/
noncomputable def weightedThreeCliqueTensor {V : Type*} (G : SimpleGraph V) {d : ℕ}
    (f : V → EuclideanSpace ℝ (Fin d)) : Hypermatrix 3 V ℝ := fun m ↦ by
  classical
  exact if G.IsNClique 3 ({m 0, m 1, m 2} : Finset V) then inner ℝ (f (m 1)) (f (m 2)) else 0

theorem weightedThreeCliqueTensor_apply {V : Type*} (G : SimpleGraph V) {d : ℕ}
    (f : V → EuclideanSpace ℝ (Fin d)) (m : Fin 3 → V) :
    weightedThreeCliqueTensor G f m = by
      classical
      exact if G.IsNClique 3 ({m 0, m 1, m 2} : Finset V) then
        inner ℝ (f (m 1)) (f (m 2)) else 0 := by
  rfl

theorem isNonneg_weightedThreeCliqueTensor {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {f : V → EuclideanSpace ℝ (Fin d)} (hf : IsTwoDistanceRep G f) :
    (weightedThreeCliqueTensor G f).IsNonneg := fun m ↦ by
  classical
  rw [weightedThreeCliqueTensor_apply]
  split_ifs
  · exact hf.2.2 (m 1) (m 2)
  · exact le_rfl

theorem contract_weightedThreeCliqueTensor_eq_dotProduct_repGramMatrix {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ}
    {f : V → EuclideanSpace ℝ (Fin d)} (hf : IsTwoDistanceRep G f) (x : V → ℝ) (i : V)
    [DecidableRel (cliqueEdgeSubgraph 3 G).Adj] :
    let H := cliqueEdgeSubgraph 3 G
    let u : ↥(H.neighborSet i) → EuclideanSpace ℝ (Fin d) := fun v ↦ f v.1
    let y : ↥(H.neighborSet i) → ℝ := fun v ↦ x v.1
    Hypermatrix.contract (weightedThreeCliqueTensor G f) x i =
      y ⬝ᵥ ((SimpleGraph.repGramMatrix u - 1) *ᵥ y) := by
  classical
  intro H u y
  have horth := (isOrthonormalRep_localInducedGraph_cliqueEdgeSubgraph_three hf i).1
  let eProd : (Fin 2 → V) ≃ V × V :=
    { toFun := fun g ↦ (g 0, g 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun g ↦ by
        ext k
        fin_cases k <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  have hcontract :
      Hypermatrix.contract (weightedThreeCliqueTensor G f) x i =
        ∑ j : V, ∑ k : V,
          if G.IsNClique 3 ({i, j, k} : Finset V) then
            inner ℝ (f j) (f k) * (x j * x k)
          else 0 := by
    rw [Hypermatrix.contract_def]
    calc ∑ g : Fin 2 → V,
          weightedThreeCliqueTensor G f (Fin.cons i g) * ∏ a : Fin 2, x (g a)
        = ∑ g : Fin 2 → V,
            if G.IsNClique 3 ({i, g 0, g 1} : Finset V) then
              inner ℝ (f (g 0)) (f (g 1)) * (x (g 0) * x (g 1))
            else 0 := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [weightedThreeCliqueTensor_apply]
          have h0 : (Fin.cons i g : Fin 3 → V) 0 = i := rfl
          have h1 : (Fin.cons i g : Fin 3 → V) 1 = g 0 := rfl
          have h2 : (Fin.cons i g : Fin 3 → V) 2 = g 1 := rfl
          rw [h0, h1, h2, Fin.prod_univ_two]
          have heq : (if G.IsNClique 3 ({i, g 0, g 1} : Finset V) then
              inner ℝ (f (g 0)) (f (g 1)) else 0) * (x (g 0) * x (g 1)) =
            if G.IsNClique 3 ({i, g 0, g 1} : Finset V) then
              inner ℝ (f (g 0)) (f (g 1)) * (x (g 0) * x (g 1)) else 0 := by
            split_ifs <;> ring
          convert heq
      _ = ∑ p : V × V,
            if G.IsNClique 3 ({i, p.1, p.2} : Finset V) then
              inner ℝ (f p.1) (f p.2) * (x p.1 * x p.2)
            else 0 := by
          refine Fintype.sum_equiv eProd _ _ fun g ↦ rfl
      _ = ∑ j : V, ∑ k : V,
            if G.IsNClique 3 ({i, j, k} : Finset V) then
              inner ℝ (f j) (f k) * (x j * x k)
            else 0 := Fintype.sum_prod_type _
  have hclq_iff : ∀ j k : V,
      G.IsNClique 3 ({i, j, k} : Finset V) ↔
        ∃ (hj : j ∈ H.neighborSet i) (hk : k ∈ H.neighborSet i),
          (localInducedGraph H i).Adj ⟨j, hj⟩ ⟨k, hk⟩ := by
    intro j k
    constructor
    · intro hclq
      have hcard : #({i, j, k} : Finset V) = 3 := hclq.card_eq
      have hij : i ≠ j := by
        intro h; subst h; simp only [Finset.insert_idem] at hcard
        have := Finset.card_insert_le i {k}
        rw [Finset.card_singleton] at this
        omega
      have hik : i ≠ k := by
        intro h; subst h
        have hsub : ({i, j, i} : Finset V) = {i, j} := by ext v; simp [or_comm]
        rw [hsub] at hcard
        have := Finset.card_insert_le i {j}
        rw [Finset.card_singleton] at this
        omega
      have hjk : j ≠ k := by
        intro h; subst h
        have hsub : ({i, j, j} : Finset V) = {i, j} := by ext v; simp
        rw [hsub] at hcard
        have := Finset.card_insert_le i {j}
        rw [Finset.card_singleton] at this
        omega
      have hHij : H.Adj i j := cliqueEdgeSubgraph_adj_iff.mpr ⟨hij, {i, j, k}, hclq,
        Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      have hHik : H.Adj i k := cliqueEdgeSubgraph_adj_iff.mpr ⟨hik, {i, j, k}, hclq,
        Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      have hHjk : H.Adj j k := cliqueEdgeSubgraph_adj_iff.mpr ⟨hjk, {i, j, k}, hclq,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      exact ⟨hHij, hHik, hHjk⟩
    · rintro ⟨hj, hk, hjk⟩
      exact isNClique_three_of_adj (cliqueEdgeSubgraph_le 3 G hj) (cliqueEdgeSubgraph_le 3 G hk)
        (cliqueEdgeSubgraph_le 3 G hjk)
  rw [hcontract, ← Fintype.sum_subtype_add_sum_subtype (p := fun j ↦ j ∈ H.neighborSet i)
    (fun j ↦ ∑ k : V, if G.IsNClique 3 ({i, j, k} : Finset V) then
      inner ℝ (f j) (f k) * (x j * x k) else 0)]
  have hzero1 : (∑ j : {j : V // ¬ j ∈ H.neighborSet i},
      ∑ k : V, if G.IsNClique 3 ({i, j.1, k} : Finset V) then
        inner ℝ (f j.1) (f k) * (x j.1 * x k) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    refine ite_eq_right_iff.mpr fun hc ↦ False.elim ?_
    obtain ⟨hj, _⟩ := (hclq_iff j.1 k).mp hc
    exact j.2 hj
  rw [hzero1, add_zero]
  have hsub : ∀ a : ↥(H.neighborSet i),
      (∑ k : V, if G.IsNClique 3 ({i, a.1, k} : Finset V) then
        inner ℝ (f a.1) (f k) * (x a.1 * x k) else 0) =
      ∑ b : ↥(H.neighborSet i),
        if (localInducedGraph H i).Adj a b then
          inner ℝ (f a.1) (f b.1) * (x a.1 * x b.1) else 0 := fun a ↦ by
    rw [← Fintype.sum_subtype_add_sum_subtype (p := fun k ↦ k ∈ H.neighborSet i)]
    have hzero2 : (∑ k : {k : V // ¬ k ∈ H.neighborSet i},
        if G.IsNClique 3 ({i, a.1, k.1} : Finset V) then
          inner ℝ (f a.1) (f k.1) * (x a.1 * x k.1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      refine ite_eq_right_iff.mpr fun hc ↦ False.elim ?_
      obtain ⟨_, hk, _⟩ := (hclq_iff a.1 k.1).mp hc
      exact k.2 hk
    rw [hzero2, add_zero]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have heqv : G.IsNClique 3 ({i, a.1, b.1} : Finset V) ↔ (localInducedGraph H i).Adj a b := by
      rw [hclq_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨a.2, b.2, h⟩⟩
    simp_rw [heqv]
  simp_rw [hsub]
  have hrhs : y ⬝ᵥ ((SimpleGraph.repGramMatrix u - 1) *ᵥ y) =
      ∑ a : ↥(H.neighborSet i), ∑ b : ↥(H.neighborSet i),
        (if a = b then 0 else inner ℝ (f a.1) (f b.1)) * (x a.1 * x b.1) := by
    rw [dotProduct]
    have hmul : ∀ a : ↥(H.neighborSet i),
        ((SimpleGraph.repGramMatrix u - 1) *ᵥ y) a =
          (∑ b : ↥(H.neighborSet i), inner ℝ (u a) (u b) * y b) - y a := fun a ↦ by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec]
      simp [dotProduct, SimpleGraph.repGramMatrix_apply]
    simp_rw [hmul]
    have h1 : ∀ a : ↥(H.neighborSet i),
        y a * ((∑ b : ↥(H.neighborSet i), inner ℝ (u a) (u b) * y b) - y a) =
          ∑ b : ↥(H.neighborSet i),
            (if a = b then 0 else inner ℝ (f a.1) (f b.1)) * (x a.1 * x b.1) := fun a ↦ by
      have hself : inner ℝ (u a) (u a) * y a = y a := by
        rw [real_inner_self_eq_norm_sq]
        have hn : ‖u a‖ = 1 := horth.1 a
        rw [hn, one_pow, one_mul]
      have hsplit : (∑ b : ↥(H.neighborSet i), inner ℝ (u a) (u b) * y b) - y a =
          ∑ b : ↥(H.neighborSet i), (if a = b then 0 else inner ℝ (f a.1) (f b.1) * x b.1) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), hself, add_sub_cancel_left]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
        simp only [ite_true, zero_add]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm (Finset.ne_of_mem_erase hb)]
      rw [hsplit, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs
      · simp
      · change x a.1 * (inner ℝ (f a.1) (f b.1) * x b.1) = _
        ring
    simp_rw [h1]
  rw [hrhs]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : a = b
  · subst hab
    simp
  · by_cases hadj : (localInducedGraph H i).Adj a b
    · split_ifs
      rfl
    · split_ifs
      rw [horth.2 a b hab hadj, zero_mul]

/-- The spectral radius $\mu_f(G) = \rho(\mathcal{A}_f(G))$ of the weighted $3$-clique tensor
associated with a graph `G` and $2$-distance representation `f`. -/
noncomputable def muF {V : Type*} [Fintype V] (G : SimpleGraph V) {d : ℕ}
    (f : V → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (weightedThreeCliqueTensor G f).spectralRadius

lemma muF_def {V : Type*} [Fintype V] (G : SimpleGraph V) {d : ℕ}
    (f : V → EuclideanSpace ℝ (Fin d)) :
    muF G f = (weightedThreeCliqueTensor G f).spectralRadius := by
  rfl

theorem muF_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) {d : ℕ}
    (f : V → EuclideanSpace ℝ (Fin d)) : 0 ≤ muF G f :=
  (weightedThreeCliqueTensor G f).spectralRadius_nonneg

end LocalChromaticDefs

end Papers.arxiv_2512_00896
