module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bixuan Liu, "Identifiability of VAR(1) model in a stationary setting", arXiv:2504.03466,
https://arxiv.org/abs/2504.03466. Original paper copyright (c) 2026 Bixuan Liu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.RootedForest

import PaperLib.Combinatorics.Digraph.OutForest

/-!
# Maximal Classes of Directed Graphs (`arXiv:2504.03466`, Sections 4–6)

This module formalizes the graph-theoretic theory of maximal classes for directed graphs
(`Digraph V`, permitting self-loops) from Bixuan Liu, *"Identifiability of VAR(1) model in a
stationary setting"* (`arXiv:2504.03466`), built over `Mathlib` and
`PaperLib.Combinatorics.Digraph`:

1. **Standing digraph predicates and edge counts**: `HasSelfLoops`, `NoMultiEdges`
   (`noMultiEdges_iff_isOriented_loopless`), `edgeFinset`, `edgeCount`, `nonLoopEdgeFinset`,
   `nonLoopEdgeCount`, and `edgeCount_eq_card_add_nonLoopEdgeCount`.
2. **SCC in-degree, source SCCs, and source nodes**: `sccInDegree`, `IsSourceSCC`
   (`isSourceSCC_iff_sccInDegree_eq_zero`, `isSourceSCC_iff_isMinimal`), `IsSourceNode`
   (`isSourceNode_iff_forall_reflTransGen`), and `exists_sourceNode_reaches`.
3. **Maximal classes**: `reachableSet`, `maximalClasses`,
   `existsUnique_sourceSCC_of_mem_maximalClasses`, `exists_mem_maximalClasses_of_vertex`,
   `SameMaximalClass`, `sameMaximalClass_iff_exists_common_ancestor`, and
   `sameMaximalClass_iff_path`.
4. **Rooted spanning tree of a maximal class**: `exists_rootedSpanningTree_induce_reachableSet`
   and `exists_rootedSpanningTree_induce_maximalClass`.
5. **Combinatorial reconstruction from support**: `sameMCNeighborhood`, `supportNeighborhood`,
   `supportNeighborhoodFamily`, `nonCliqueSupportNeighborhoods`,
   `maximalClasses_eq_supportNeighborhoodFamily_sdiff`, and
   `maximalClasses_eq_iff_sameMaximalClass_iff`.
6. **Non-adjacent same-class pairs and triplets**: `unorderedPairsSameMC`, `ncPrime`, `nrCount`,
   `nonAdjacentSameMCPairs`, `ncPrime_eq_edgeCount_add_card_nonAdjacentSameMCPairs`,
   `nrCount_le_ncPrime_iff_nonempty_nonAdjacentSameMCPairs`,
   `nrCount_le_ncPrime_iff_exists_nonAdjacentSameMC`, `ncPrime_eq_edgeCount_of_ncPrime_lt_nrCount`,
   and `exists_triplet_of_nrCount_le_ncPrime`.
7. **Ecological network properties and concrete witnesses**:
   `no_directed_path_of_disjoint_maximalClasses`, `not_sameMaximalClass_of_pairwise_disjoint`,
   `IsDirectedBipartite` (`IsDirectedBipartite.noMultiEdges`,
   `IsDirectedBipartite.eq_of_maximalClasses_eq`, `maximalClasses_injOn_isDirectedBipartite`),
   and concrete witnesses on `Fin 3`, `Fin 5`, and `Fin 6`.

## Main declarations

- `Papers.arxiv_2504_03466.HasSelfLoops`, `Papers.arxiv_2504_03466.NoMultiEdges`,
  `Papers.arxiv_2504_03466.noMultiEdges_iff_isOriented_loopless`,
  `Papers.arxiv_2504_03466.edgeFinset`,
  `Papers.arxiv_2504_03466.edgeCount`, `Papers.arxiv_2504_03466.nonLoopEdgeFinset`,
  `Papers.arxiv_2504_03466.nonLoopEdgeCount`,
  `Papers.arxiv_2504_03466.edgeCount_eq_card_add_nonLoopEdgeCount`
- `Papers.arxiv_2504_03466.sccInDegree`, `Papers.arxiv_2504_03466.IsSourceSCC`,
  `Papers.arxiv_2504_03466.isSourceSCC_iff_sccInDegree_eq_zero`,
  `Papers.arxiv_2504_03466.isSourceSCC_iff_isMinimal`, `Papers.arxiv_2504_03466.IsSourceNode`,
  `Papers.arxiv_2504_03466.isSourceNode_iff_forall_reflTransGen`,
  `Papers.arxiv_2504_03466.exists_sourceNode_reaches`
- `Papers.arxiv_2504_03466.reachableSet`, `Papers.arxiv_2504_03466.maximalClasses`,
  `Papers.arxiv_2504_03466.existsUnique_sourceSCC_of_mem_maximalClasses`,
  `Papers.arxiv_2504_03466.exists_mem_maximalClasses_of_vertex`,
  `Papers.arxiv_2504_03466.SameMaximalClass`,
  `Papers.arxiv_2504_03466.sameMaximalClass_iff_exists_common_ancestor`,
  `Papers.arxiv_2504_03466.sameMaximalClass_iff_path`
- `Papers.arxiv_2504_03466.exists_rootedSpanningTree_induce_reachableSet`,
  `Papers.arxiv_2504_03466.exists_rootedSpanningTree_induce_maximalClass`
- `Papers.arxiv_2504_03466.sameMCNeighborhood`, `Papers.arxiv_2504_03466.supportNeighborhood`,
  `Papers.arxiv_2504_03466.supportNeighborhoodFamily`,
  `Papers.arxiv_2504_03466.nonCliqueSupportNeighborhoods`,
  `Papers.arxiv_2504_03466.maximalClasses_eq_supportNeighborhoodFamily_sdiff`,
  `Papers.arxiv_2504_03466.maximalClasses_eq_iff_sameMaximalClass_iff`
- `Papers.arxiv_2504_03466.unorderedPairsSameMC`, `Papers.arxiv_2504_03466.ncPrime`,
  `Papers.arxiv_2504_03466.nrCount`,
  `Papers.arxiv_2504_03466.nonAdjacentSameMCPairs`,
  `Papers.arxiv_2504_03466.ncPrime_eq_edgeCount_add_card_nonAdjacentSameMCPairs`,
  `Papers.arxiv_2504_03466.nrCount_le_ncPrime_iff_nonempty_nonAdjacentSameMCPairs`,
  `Papers.arxiv_2504_03466.nrCount_le_ncPrime_iff_exists_nonAdjacentSameMC`,
  `Papers.arxiv_2504_03466.ncPrime_eq_edgeCount_of_ncPrime_lt_nrCount`,
  `Papers.arxiv_2504_03466.exists_triplet_of_nrCount_le_ncPrime`
- `Papers.arxiv_2504_03466.no_directed_path_of_disjoint_maximalClasses`,
  `Papers.arxiv_2504_03466.not_sameMaximalClass_of_pairwise_disjoint`,
  `Papers.arxiv_2504_03466.exists_fin_five_disjoint_maximalClasses_sameMaximalClass`,
  `Papers.arxiv_2504_03466.IsDirectedBipartite`,
  `Papers.arxiv_2504_03466.IsDirectedBipartite.noMultiEdges`,
  `Papers.arxiv_2504_03466.IsDirectedBipartite.eq_of_maximalClasses_eq`,
  `Papers.arxiv_2504_03466.maximalClasses_injOn_isDirectedBipartite`,
  `Papers.arxiv_2504_03466.exampleVeeFinThree`, `Papers.arxiv_2504_03466.exampleFinSix`

## Source correspondence

- `main.tex` (`arXiv:2504.03466`):
  - Section 4.1, SCC in-degree and `\label{def:maxc}`: `sccInDegree`, `IsSourceSCC`,
    `isSourceSCC_iff_sccInDegree_eq_zero`, `isSourceSCC_iff_isMinimal`, `IsSourceNode`,
    `isSourceNode_iff_forall_reflTransGen`, `exists_sourceNode_reaches`, `reachableSet`,
    `maximalClasses`.
  - `\label{lem:mc_path}` & Appendix F:
    `exists_mem_maximalClasses_of_vertex`, `SameMaximalClass`,
    `sameMaximalClass_iff_exists_common_ancestor`, `sameMaximalClass_iff_path`.
  - `\label{prop:maxc_uniq}`: `existsUnique_sourceSCC_of_mem_maximalClasses`.
  - `\label{eg:mc}`: `exampleFinSix`.
  - Section 4.1 Proposition (rooted spanning tree of a maximal class):
    `exists_rootedSpanningTree_induce_reachableSet`,
    `exists_rootedSpanningTree_induce_maximalClass`.
  - Section 4.2, `\label{thm:set_maxc}` (combinatorial core) & Section 4.2 Example:
    `sameMCNeighborhood`, `supportNeighborhood`, `supportNeighborhoodFamily`,
    `nonCliqueSupportNeighborhoods`, `maximalClasses_eq_supportNeighborhoodFamily_sdiff`,
    `maximalClasses_eq_iff_sameMaximalClass_iff`, `exampleVeeFinThree`.
  - `\label{asmp:no_multi_edges}`, `\label{lem:triplets}`:
    `HasSelfLoops`, `NoMultiEdges`, `noMultiEdges_iff_isOriented_loopless`,
    `unorderedPairsSameMC`, `ncPrime`, `nrCount`, `nonAdjacentSameMCPairs`,
    `ncPrime_eq_edgeCount_add_card_nonAdjacentSameMCPairs`,
    `nrCount_le_ncPrime_iff_nonempty_nonAdjacentSameMCPairs`,
    `nrCount_le_ncPrime_iff_exists_nonAdjacentSameMC`, `ncPrime_eq_edgeCount_of_ncPrime_lt_nrCount`,
    `exists_triplet_of_nrCount_le_ncPrime`.
  - Section 6.1 Proposition (prior-classified bipartite networks): `IsDirectedBipartite`,
    `IsDirectedBipartite.noMultiEdges`, `IsDirectedBipartite.eq_of_maximalClasses_eq`,
    `maximalClasses_injOn_isDirectedBipartite`.
  - Section 6.3 Proposition (network resilience): `no_directed_path_of_disjoint_maximalClasses`,
    `not_sameMaximalClass_of_pairwise_disjoint`,
    `exists_fin_five_disjoint_maximalClasses_sameMaximalClass`.

## Formalization Notes

- Section 6.3 Proposition (`main.tex`, lines 1658–1660) states
  that if two maximal classes are disjoint, nodes from one are completely unrelated to nodes from
  the other. Directed paths between two disjoint maximal classes indeed cannot exist
  (`no_directed_path_of_disjoint_maximalClasses`), and if a maximal class is disjoint from every
  other maximal class then no pair across it shares a maximal class
  (`not_sameMaximalClass_of_pairwise_disjoint`). However, when three or more maximal classes exist,
  nodes in two disjoint maximal classes may still lie together in a third overlapping maximal
  class (`exists_fin_five_disjoint_maximalClasses_sameMaximalClass`).
- In the proof of `\label{thm:set_maxc}` (`main.tex`, line 973),
  the inclusion `\mathfrak{C} \setminus \mathfrak{C}' \subseteq \mathfrak{MC}` invokes weak
  connectedness and `|\mathcal{MC}_i| > 1`; the combinatorial statement holds unconditionally for
  all finite digraphs (`maximalClasses_eq_supportNeighborhoodFamily_sdiff`).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2504_03466

section StandingPredicatesAndCounts
variable {V : Type*}

/-- A digraph `G` has all self-loops if every vertex `v` is adjacent to itself. -/
def HasSelfLoops (G : Digraph V) : Prop := ∀ v : V, G.Adj v v

lemma hasSelfLoops_def (G : Digraph V) : HasSelfLoops G = ∀ v : V, G.Adj v v := rfl

/-- Characterization of `HasSelfLoops G`. -/
@[simp, grind =] theorem hasSelfLoops_iff {G : Digraph V} :
    HasSelfLoops G ↔ ∀ v : V, G.Adj v v := .rfl

/-- Every vertex is adjacent to itself in a digraph with all self-loops. -/
theorem HasSelfLoops.adj {G : Digraph V} (h : HasSelfLoops G) (v : V) : G.Adj v v := h v

/-- A digraph `G` has no multi-edges (no antiparallel pairs of distinct vertices) if whenever
`i ≠ j` and `G.Adj i j`, we have `¬ G.Adj j i`. -/
def NoMultiEdges (G : Digraph V) : Prop := ∀ i j : V, i ≠ j → G.Adj i j → ¬ G.Adj j i

lemma noMultiEdges_def (G : Digraph V) :
    NoMultiEdges G = ∀ i j : V, i ≠ j → G.Adj i j → ¬ G.Adj j i := rfl

/-- Characterization of `NoMultiEdges G`. -/
@[grind =] theorem noMultiEdges_iff {G : Digraph V} :
    NoMultiEdges G ↔ ∀ i j : V, i ≠ j → G.Adj i j → ¬ G.Adj j i := .rfl

/-- Excluding antiparallel pairs of distinct vertices in `G` is equivalent to `G.loopless` being
oriented (asymmetric). -/
theorem noMultiEdges_iff_isOriented_loopless {G : Digraph V} :
    NoMultiEdges G ↔ G.loopless.IsOriented := by
  rw [noMultiEdges_iff, Digraph.isOriented_iff]
  constructor
  · intro h u v huv hvu
    rw [Digraph.loopless_adj] at huv hvu
    exact h u v huv.2 huv.1 hvu.1
  · intro h i j hne hij hji
    exact h ((Digraph.loopless_adj G i j).mpr ⟨hij, hne⟩)
      ((Digraph.loopless_adj G j i).mpr ⟨hji, hne.symm⟩)

/-- Every oriented digraph has no multi-edges. -/
theorem noMultiEdges_of_isOriented {G : Digraph V} (h : G.IsOriented) : NoMultiEdges G :=
  fun _ _ _ hij ↦ h.not_adj_symm hij

/-- The finite set of all directed edges `(u, v)` of `G` (including self-loops). -/
noncomputable def edgeFinset [Fintype V] (G : Digraph V) : Finset (V × V) :=
  @Finset.filter (V × V) (fun e ↦ G.Adj e.1 e.2) (Classical.decPred _) Finset.univ

lemma edgeFinset_def [Fintype V] (G : Digraph V) :
    edgeFinset G =
      @Finset.filter (V × V) (fun e ↦ G.Adj e.1 e.2) (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `edgeFinset G`. -/
@[simp, grind =] theorem mem_edgeFinset_iff [Fintype V] {G : Digraph V} {e : V × V} :
    e ∈ edgeFinset G ↔ G.Adj e.1 e.2 := by
  classical simp [edgeFinset_def]

/-- The total number of directed edges of `G` (including self-loops). -/
noncomputable def edgeCount [Fintype V] (G : Digraph V) : ℕ := (edgeFinset G).card

lemma edgeCount_def [Fintype V] (G : Digraph V) : edgeCount G = (edgeFinset G).card := rfl

/-- `edgeCount G` coincides with `Digraph.arcCount G`. -/
theorem edgeCount_eq_arcCount [Fintype V] (G : Digraph V) : edgeCount G = G.arcCount := by
  classical
  rw [edgeCount_def, G.arcCount_eq_card_filter, edgeFinset_def]

/-- The finite set of non-loop directed edges `(u, v)` of `G` with `u ≠ v`. -/
noncomputable def nonLoopEdgeFinset [Fintype V] (G : Digraph V) : Finset (V × V) :=
  @Finset.filter (V × V) (fun e ↦ e.1 ≠ e.2 ∧ G.Adj e.1 e.2) (Classical.decPred _) Finset.univ

lemma nonLoopEdgeFinset_def [Fintype V] (G : Digraph V) :
    nonLoopEdgeFinset G =
      @Finset.filter (V × V) (fun e ↦ e.1 ≠ e.2 ∧ G.Adj e.1 e.2) (Classical.decPred _)
        Finset.univ := rfl

/-- Membership characterization for `nonLoopEdgeFinset G`. -/
@[simp, grind =] theorem mem_nonLoopEdgeFinset_iff [Fintype V] {G : Digraph V} {e : V × V} :
    e ∈ nonLoopEdgeFinset G ↔ e.1 ≠ e.2 ∧ G.Adj e.1 e.2 := by
  classical simp [nonLoopEdgeFinset_def]

/-- The number of non-loop directed edges of `G`. -/
noncomputable def nonLoopEdgeCount [Fintype V] (G : Digraph V) : ℕ :=
  (nonLoopEdgeFinset G).card

lemma nonLoopEdgeCount_def [Fintype V] (G : Digraph V) :
    nonLoopEdgeCount G = (nonLoopEdgeFinset G).card := rfl

/-- Under `HasSelfLoops G`, the total edge count decomposes as the vertex count plus the non-loop
edge count. -/
theorem edgeCount_eq_card_add_nonLoopEdgeCount [Fintype V] {G : Digraph V}
    (hloop : HasSelfLoops G) :
    edgeCount G = Fintype.card V + nonLoopEdgeCount G := by
  classical
  let diag : Finset (V × V) := Finset.univ.image fun v ↦ (v, v)
  have hdiag_card : diag.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_univ]
  have hdisj : Disjoint diag (nonLoopEdgeFinset G) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_image] at he₁
    rcases he₁ with ⟨v, _, rfl⟩
    exact (mem_nonLoopEdgeFinset_iff.mp he₂).1 rfl
  have hunion : edgeFinset G = diag ∪ nonLoopEdgeFinset G := by
    ext ⟨u, v⟩
    simp only [mem_edgeFinset_iff, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, mem_nonLoopEdgeFinset_iff, diag]
    constructor
    · intro huv
      by_cases heq : u = v
      · subst heq; exact .inl ⟨u, rfl⟩
      · exact .inr ⟨heq, huv⟩
    · rintro (⟨w, hw⟩ | ⟨_, huv⟩)
      · rcases Prod.mk.inj hw with ⟨rfl, rfl⟩; exact hloop w
      · exact huv
  rw [edgeCount_def, nonLoopEdgeCount_def, hunion, Finset.card_union_of_disjoint hdisj,
    hdiag_card]

end StandingPredicatesAndCounts

section SourceSCCAndSourceNodes
variable {V : Type*}

/-- The number of directed edges entering strongly connected component `C` from outside `C`. -/
noncomputable def sccInDegree [Fintype V] (G : Digraph V) (C : G.SCC) : ℕ :=
  (@Finset.filter (V × V)
    (fun e ↦ e.2 ∈ C.carrier ∧ e.1 ∉ C.carrier ∧ G.Adj e.1 e.2)
    (Classical.decPred _) Finset.univ).card

lemma sccInDegree_def [Fintype V] (G : Digraph V) (C : G.SCC) :
    sccInDegree G C =
      (@Finset.filter (V × V)
        (fun e ↦ e.2 ∈ C.carrier ∧ e.1 ∉ C.carrier ∧ G.Adj e.1 e.2)
        (Classical.decPred _) Finset.univ).card := rfl

/-- A strongly connected component `C : G.SCC` is a source SCC if no directed edge enters `C` from
outside `C`. -/
def IsSourceSCC (G : Digraph V) (C : G.SCC) : Prop :=
  ∀ u v : V, v ∈ C.carrier → u ∉ C.carrier → ¬ G.Adj u v

lemma isSourceSCC_def (G : Digraph V) (C : G.SCC) :
    IsSourceSCC G C = ∀ u v : V, v ∈ C.carrier → u ∉ C.carrier → ¬ G.Adj u v := rfl

/-- Characterization of `IsSourceSCC G C`. -/
@[grind =] theorem isSourceSCC_iff {G : Digraph V} {C : G.SCC} :
    IsSourceSCC G C ↔ ∀ u v : V, v ∈ C.carrier → u ∉ C.carrier → ¬ G.Adj u v := .rfl

/-- On a finite vertex type, `C : G.SCC` is a source SCC if and only if its SCC in-degree is zero.
-/
theorem isSourceSCC_iff_sccInDegree_eq_zero [Fintype V] {G : Digraph V} {C : G.SCC} :
    IsSourceSCC G C ↔ sccInDegree G C = 0 := by
  rw [sccInDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, isSourceSCC_iff]
  constructor
  · intro h ⟨u, v⟩ hmem
    rw [@Finset.mem_filter] at hmem
    exact h u v hmem.2.1 hmem.2.2.1 hmem.2.2.2
  · intro h u v hv hu huv
    exact h (u, v) ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ _, hv, hu, huv⟩)

/-- A strongly connected component `C` is a source SCC if and only if it is minimal in the
component reachability partial order on `G.SCC`. -/
theorem isSourceSCC_iff_isMinimal {G : Digraph V} {C : G.SCC} :
    IsSourceSCC G C ↔ ∀ C' : G.SCC, C' ≤ C → C' = C := by
  rw [isSourceSCC_iff]
  constructor
  · intro h C' hle
    obtain ⟨u, hu⟩ := C'.carrier_nonempty
    obtain ⟨v, hv⟩ := C.carrier_nonempty
    have huv : ReflTransGen G.Adj u v := by
      rw [← Digraph.toSCC_le_iff]
      have hu' : G.toSCC u = C' := hu
      have hv' : G.toSCC v = C := hv
      rwa [hu', hv']
    have hback : ∀ {a b : V}, ReflTransGen G.Adj a b → b ∈ C.carrier → a ∈ C.carrier := by
      intro a b hab
      induction hab with
      | refl => exact id
      | @tail x y _ hxy ih =>
        intro hy
        by_cases hx : x ∈ C.carrier
        · exact ih hx
        · exact (h x y hy hx hxy).elim
    have huC : u ∈ C.carrier := hback huv hv
    exact (Digraph.SCC.mem_carrier.mp hu).symm.trans (Digraph.SCC.mem_carrier.mp huC)
  · intro h u v hv hu huv
    have hle : G.toSCC u ≤ C :=
      (Digraph.toSCC_le_of_adj huv).trans (Digraph.SCC.mem_carrier.mp hv).le
    exact hu (Digraph.SCC.mem_carrier.mpr (h (G.toSCC u) hle))

/-- A vertex `v` is a source node of `G` if its strongly connected component `G.toSCC v` is a
source SCC. -/
def IsSourceNode (G : Digraph V) (v : V) : Prop := IsSourceSCC G (G.toSCC v)

lemma isSourceNode_def (G : Digraph V) (v : V) :
    IsSourceNode G v = IsSourceSCC G (G.toSCC v) := rfl

/-- Characterization of `IsSourceNode G v`. -/
@[grind =] theorem isSourceNode_iff {G : Digraph V} {v : V} :
    IsSourceNode G v ↔ IsSourceSCC G (G.toSCC v) := .rfl

/-- A vertex `v` is a source node if and only if every vertex reaching `v` is also reachable from
`v`. -/
theorem isSourceNode_iff_forall_reflTransGen {G : Digraph V} {v : V} :
    IsSourceNode G v ↔ ∀ u : V, ReflTransGen G.Adj u v → ReflTransGen G.Adj v u := by
  rw [isSourceNode_iff, isSourceSCC_iff_isMinimal]
  constructor
  · intro h u huv
    have heq : G.toSCC u = G.toSCC v := h (G.toSCC u) (Digraph.toSCC_le_iff.mpr huv)
    exact (Digraph.toSCC_eq_iff.mp heq).2
  · intro h C' hle
    obtain ⟨u, rfl⟩ := G.toSCC_surjective C'
    have huv : ReflTransGen G.Adj u v := Digraph.toSCC_le_iff.mp hle
    exact Digraph.toSCC_eq_iff.mpr ⟨huv, h u huv⟩

/-- If `v` has no incoming non-loop edges in `G`, then `v` is a source node of `G`. -/
theorem isSourceNode_of_forall_ne_not_adj {G : Digraph V} {v : V}
    (h : ∀ u : V, u ≠ v → ¬ G.Adj u v) : IsSourceNode G v := by
  have haux : ∀ {u y : V}, ReflTransGen G.Adj u y → (∀ w : V, w ≠ y → ¬ G.Adj w y) → u = y := by
    intro u y huy hy
    induction huy with
    | refl => rfl
    | @tail x y _ hxy ih =>
      by_cases hne : x = y
      · subst hne; exact ih hy
      · exact (hy x hne hxy).elim
  rw [isSourceNode_iff_forall_reflTransGen]
  intro u huv
  rw [haux huv h]

/-- On a finite vertex type, every vertex is reachable from at least one source node. -/
theorem exists_sourceNode_reaches [Finite V] (G : Digraph V) (v : V) :
    ∃ s : V, IsSourceNode G s ∧ ReflTransGen G.Adj s v := by
  have hfinSCC : Finite G.SCC := Finite.of_surjective G.toSCC G.toSCC_surjective
  let U : Set G.SCC := {C' | C' ≤ G.toSCC v}
  have : Nonempty U := ⟨⟨G.toSCC v, show G.toSCC v ≤ G.toSCC v from le_rfl⟩⟩
  have hacyc : (G.condensation.induce U).IsAcyclic := (G.isAcyclic_condensation).induce U
  obtain ⟨⟨S, hSv⟩, hSsrc⟩ := hacyc.exists_isSource
  have hSmin : IsSourceSCC G S := by
    rw [isSourceSCC_iff_isMinimal]
    intro C' hC'S
    by_contra hne
    have hlt : C' < S := lt_of_le_of_ne hC'S hne
    obtain ⟨C'', _, hC''S⟩ := TransGen.tail'_iff.mp (Digraph.transGen_condensation_iff_lt.mpr hlt)
    have hC''U : C'' ∈ U :=
      (Digraph.reflTransGen_condensation_iff_le.mp (.single hC''S)).trans hSv
    exact hSsrc ⟨C'', hC''U⟩ (Digraph.induce_adj.mpr hC''S)
  obtain ⟨s, hs⟩ := G.toSCC_surjective S
  refine ⟨s, ?_, Digraph.toSCC_le_iff.mp (hs.symm ▸ hSv)⟩
  rw [isSourceNode_iff, hs]
  exact hSmin

end SourceSCCAndSourceNodes

section MaximalClasses
variable {V : Type*}

/-- The set of vertices reachable from `i` along zero or more directed arcs of `G`. -/
def reachableSet (G : Digraph V) (i : V) : Set V := {j | ReflTransGen G.Adj i j}

lemma reachableSet_def (G : Digraph V) (i : V) :
    reachableSet G i = {j | ReflTransGen G.Adj i j} := rfl

/-- Membership characterization for `reachableSet G i`. -/
@[simp, grind =] theorem mem_reachableSet_iff {G : Digraph V} {i j : V} :
    j ∈ reachableSet G i ↔ ReflTransGen G.Adj i j := .rfl

/-- Every vertex belongs to its own reachable set. -/
theorem mem_reachableSet_self (G : Digraph V) (i : V) : i ∈ reachableSet G i := .refl

/-- The family of maximal classes of `G`: sets of vertices reachable from a source node. -/
def maximalClasses (G : Digraph V) : Set (Set V) :=
  {M | ∃ s : V, IsSourceNode G s ∧ M = reachableSet G s}

lemma maximalClasses_def (G : Digraph V) :
    maximalClasses G = {M | ∃ s : V, IsSourceNode G s ∧ M = reachableSet G s} := rfl

/-- Membership characterization for `maximalClasses G`. -/
theorem mem_maximalClasses_iff {G : Digraph V} {M : Set V} :
    M ∈ maximalClasses G ↔ ∃ s : V, IsSourceNode G s ∧ M = reachableSet G s := .rfl

/-- Vertices in the same strongly connected component have identical reachable sets. -/
theorem reachableSet_eq_of_toSCC_eq {G : Digraph V} {u v : V} (h : G.toSCC u = G.toSCC v) :
    reachableSet G u = reachableSet G v := by
  obtain ⟨huv, hvu⟩ := Digraph.toSCC_eq_iff.mp h
  ext x
  exact ⟨fun hux ↦ hvu.trans hux, fun hvx ↦ huv.trans hvx⟩

/-- If a source node `s` is reachable from `u`, then `s` and `u` lie in the same strongly
connected component. -/
theorem toSCC_eq_of_isSourceNode_of_mem_reachableSet {G : Digraph V} {s u : V}
    (hs : IsSourceNode G s) (hmem : s ∈ reachableSet G u) : G.toSCC s = G.toSCC u := by
  have hus : ReflTransGen G.Adj u s := hmem
  have hsu : ReflTransGen G.Adj s u := (isSourceNode_iff_forall_reflTransGen.mp hs) u hus
  exact Digraph.toSCC_eq_iff.mpr ⟨hsu, hus⟩

/-- Every maximal class of `G` has a unique source SCC generating it via `reachableSet`. -/
theorem existsUnique_sourceSCC_of_mem_maximalClasses {G : Digraph V} {M : Set V}
    (hM : M ∈ maximalClasses G) :
    ∃! C : G.SCC, IsSourceSCC G C ∧ ∀ s ∈ C.carrier, reachableSet G s = M := by
  obtain ⟨s₀, hs₀, rfl⟩ := mem_maximalClasses_iff.mp hM
  refine ⟨G.toSCC s₀, ⟨hs₀, fun s hs ↦ reachableSet_eq_of_toSCC_eq hs⟩, ?_⟩
  rintro C' ⟨_, hreach⟩
  obtain ⟨s', hs'⟩ := C'.carrier_nonempty
  have hs'_eq : G.toSCC s' = C' := hs'
  have hs₀_mem : s₀ ∈ reachableSet G s' := by
    rw [hreach s' hs']
    exact mem_reachableSet_self G s₀
  exact hs'_eq.symm.trans (toSCC_eq_of_isSourceNode_of_mem_reachableSet hs₀ hs₀_mem).symm

/-- On a finite vertex type, every vertex belongs to at least one maximal class of `G`. -/
theorem exists_mem_maximalClasses_of_vertex [Finite V] (G : Digraph V) (v : V) :
    ∃ M ∈ maximalClasses G, v ∈ M := by
  obtain ⟨s, hs, hsv⟩ := exists_sourceNode_reaches G v
  exact ⟨reachableSet G s, ⟨s, hs, rfl⟩, hsv⟩

/-- Two vertices `i` and `j` belong to the same maximal class of `G`. -/
def SameMaximalClass (G : Digraph V) (i j : V) : Prop :=
  ∃ M ∈ maximalClasses G, i ∈ M ∧ j ∈ M

lemma sameMaximalClass_def (G : Digraph V) (i j : V) :
    SameMaximalClass G i j = ∃ M ∈ maximalClasses G, i ∈ M ∧ j ∈ M := rfl

/-- Characterization of `SameMaximalClass G i j`. -/
@[grind =] theorem sameMaximalClass_iff {G : Digraph V} {i j : V} :
    SameMaximalClass G i j ↔ ∃ M ∈ maximalClasses G, i ∈ M ∧ j ∈ M := .rfl

/-- `SameMaximalClass G` is symmetric. -/
theorem SameMaximalClass.symm {G : Digraph V} {i j : V} (h : SameMaximalClass G i j) :
    SameMaximalClass G j i :=
  let ⟨M, hM, hi, hj⟩ := h; ⟨M, hM, hj, hi⟩

/-- On a finite vertex type, `SameMaximalClass G` is reflexive. -/
theorem SameMaximalClass.refl [Finite V] (G : Digraph V) (i : V) :
    SameMaximalClass G i i :=
  let ⟨M, hM, hi⟩ := exists_mem_maximalClasses_of_vertex G i; ⟨M, hM, hi, hi⟩

/-- On a finite vertex type, `i` and `j` belong to the same maximal class if and only if they have
a common ancestor under `Relation.ReflTransGen G.Adj`. -/
theorem sameMaximalClass_iff_exists_common_ancestor [Finite V] {G : Digraph V} {i j : V} :
    SameMaximalClass G i j ↔ ∃ l : V, ReflTransGen G.Adj l i ∧ ReflTransGen G.Adj l j := by
  constructor
  · rintro ⟨M, hM, hi, hj⟩
    obtain ⟨s, _, rfl⟩ := mem_maximalClasses_iff.mp hM
    exact ⟨s, hi, hj⟩
  · rintro ⟨l, hli, hlj⟩
    obtain ⟨s, hs, hsl⟩ := exists_sourceNode_reaches G l
    exact ⟨reachableSet G s, ⟨s, hs, rfl⟩, hsl.trans hli, hsl.trans hlj⟩

/-- On a finite vertex type, `i` and `j` belong to the same maximal class if and only if there is a
directed path between `i` and `j`, or a third vertex `l ≠ i, j` reaching both `i` and `j`. -/
theorem sameMaximalClass_iff_path [Finite V] {G : Digraph V} {i j : V} :
    SameMaximalClass G i j ↔
      (ReflTransGen G.Adj i j ∨ ReflTransGen G.Adj j i) ∨
        ∃ l : V, l ≠ i ∧ l ≠ j ∧ ReflTransGen G.Adj l i ∧ ReflTransGen G.Adj l j := by
  rw [sameMaximalClass_iff_exists_common_ancestor]
  constructor
  · rintro ⟨l, hli, hlj⟩
    by_cases h1 : l = i
    · subst h1; exact .inl (.inl hlj)
    · by_cases h2 : l = j
      · subst h2; exact .inl (.inr hli)
      · exact .inr ⟨l, h1, h2, hli, hlj⟩
  · rintro ((hij | hji) | ⟨l, _, _, hli, hlj⟩)
    · exact ⟨i, .refl, hij⟩
    · exact ⟨j, hji, .refl⟩
    · exact ⟨l, hli, hlj⟩

end MaximalClasses

section RootedSpanningTree
variable {V : Type*}

private theorem reflTransGen_loopless_induce_reachableSet {G : Digraph V} (s : V) :
    ∀ {y : V} (hy : ReflTransGen G.Adj s y),
      ReflTransGen (G.induce (reachableSet G s)).loopless.Adj
        ⟨s, mem_reachableSet_self G s⟩ ⟨y, hy⟩ := by
  intro y hy
  induction hy with
  | refl => exact .refl
  | @tail z w hsz hzw ih =>
    by_cases heq : z = w
    · subst heq; exact ih
    · refine ih.tail ?_
      rw [Digraph.loopless_adj, Digraph.induce_adj]
      exact ⟨hzw, fun hsub ↦ heq (congrArg Subtype.val hsub)⟩

/-- Every reachable set `reachableSet G s` induces a loopless subdigraph containing a rooted
spanning tree `T` with source root `⟨s, _⟩`. -/
theorem exists_rootedSpanningTree_induce_reachableSet (G : Digraph V) (s : V) :
    ∃ T : Digraph (reachableSet G s),
      T ≤ (G.induce (reachableSet G s)).loopless ∧ T.IsRootedTree ∧
        T.IsSource ⟨s, mem_reachableSet_self G s⟩ := by
  classical
  let M := reachableSet G s
  let H : Digraph M := (G.induce M).loopless
  let s' : M := ⟨s, mem_reachableSet_self G s⟩
  have hreachH : ∀ x : M, ReflTransGen H.Adj s' x := fun x ↦
    reflTransGen_loopless_induce_reachableSet s x.2
  let P (x : M) (n : ℕ) : Prop := ∃ p : TauCeti.ArrowWalk H.AdjHom s' x, p.length = n
  have hex : ∀ x : M, ∃ n : ℕ, P x n := fun x ↦
    (Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hreachH x)).elim fun p ↦ ⟨p.length, p, rfl⟩
  let d (x : M) : ℕ := Nat.find (hex x)
  have hd_zero_iff : ∀ x : M, d x = 0 ↔ x = s' := by
    intro x
    constructor
    · intro hd0
      obtain ⟨p, hp⟩ := Nat.find_spec (hex x)
      change p.length = d x at hp
      rw [hd0] at hp
      exact (@Quiver.Path.eq_of_length_zero M ⟨H.AdjHom⟩ s' x p hp).symm
    · rintro rfl
      exact Nat.eq_zero_of_le_zero (Nat.find_min' (hex s') ⟨.nil s', rfl⟩)
  have hparent_ex : ∀ x : M, x ≠ s' → ∃ y : M, H.Adj y x ∧ d y + 1 = d x := by
    intro x hne
    obtain ⟨p, hp⟩ := Nat.find_spec (hex x)
    cases p with
    | nil => exact (hne rfl).elim
    | @cons y _ q e =>
      have hlen_q : @Quiver.Path.length M ⟨H.AdjHom⟩ s' y q + 1 = d x := hp
      have hdy_le : d y ≤ @Quiver.Path.length M ⟨H.AdjHom⟩ s' y q :=
        Nat.find_min' (hex y) ⟨q, rfl⟩
      have hdy_ge : @Quiver.Path.length M ⟨H.AdjHom⟩ s' y q ≤ d y := by
        by_contra hlt
        push Not at hlt
        obtain ⟨q', hq'⟩ := Nat.find_spec (hex y)
        change @Quiver.Path.length M ⟨H.AdjHom⟩ s' y q' = d y at hq'
        have hlt_dx : @Quiver.Path.length M ⟨H.AdjHom⟩ s' x (q'.cons e) < d x := by
          change @Quiver.Path.length M ⟨H.AdjHom⟩ s' y q' + 1 < d x
          omega
        exact Nat.find_min (hex x) hlt_dx ⟨q'.cons e, rfl⟩
      exact ⟨y, e.down, by omega⟩
  let parent (x : M) : M := if h : x ≠ s' then Classical.choose (hparent_ex x h) else s'
  have hparent_spec : ∀ {x : M} (hx : x ≠ s'), H.Adj (parent x) x ∧ d (parent x) + 1 = d x := by
    intro x hx
    dsimp only [parent]
    split_ifs
    exact Classical.choose_spec (hparent_ex x hx)
  let T : Digraph M := ⟨fun u v ↦ ∃ _ : v ≠ s', u = parent v⟩
  have hT_le : T ≤ H := fun _ _ ⟨hv, h⟩ ↦ h ▸ (hparent_spec hv).1
  have hT_src : T.IsSource s' := fun _ h ↦ h.1 rfl
  have hT_in_sub : ∀ v : M, (T.inNeighborSet v).Subsingleton := by
    rintro v u₁ ⟨_, rfl⟩ u₂ ⟨_, rfl⟩; rfl
  have hT_lt : ∀ {u v : M}, T.Adj u v → d u < d v := by
    rintro u v ⟨hv, rfl⟩
    have hspec := (hparent_spec hv).2
    omega
  have hT_acyc : T.IsAcyclic := by
    have hlt_tr : ∀ {u v : M}, TransGen T.Adj u v → d u < d v := by
      intro u v huv
      induction huv with
      | single h => exact hT_lt h
      | tail _ h ih => exact ih.trans (hT_lt h)
    exact fun v hvv ↦ Nat.lt_irrefl (d v) (hlt_tr hvv)
  have hT_outForest : T.IsOutForest := ⟨hT_acyc, fun _ _ _ h₁ h₂ ↦ hT_in_sub _ h₁ h₂⟩
  have hT_reach : ∀ x : M, ReflTransGen T.Adj s' x := by
    have haux : ∀ n : ℕ, ∀ x : M, d x = n → ReflTransGen T.Adj s' x := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro x hdx
        by_cases hx : x = s'
        · subst hx; exact .refl
        · have hpos : 0 < d x := Nat.pos_of_ne_zero (mt (hd_zero_iff x).mp hx)
          have hspec := (hparent_spec hx).2
          have hpar_lt : d (parent x) < n := by omega
          exact (ih (d (parent x)) hpar_lt (parent x) rfl).tail ⟨hx, rfl⟩
    exact fun x ↦ haux (d x) x rfl
  have hT_quasi : T.IsQuasiStronglyConnected := ⟨s', hT_reach⟩
  have : Nonempty M := ⟨s'⟩
  have hT_conn : T.toSimpleGraphInclusive.Connected := ⟨hT_quasi.preconnected⟩
  have hT_tree : T.toSimpleGraphInclusive.IsTree :=
    ⟨hT_conn, hT_outForest.isAcyclic_toSimpleGraphInclusive⟩
  exact ⟨T, hT_le, ⟨⟨hT_acyc.isOriented, hT_tree⟩, hT_in_sub⟩, hT_src⟩

/-- The induced subgraph of every maximal class of `G` has a rooted spanning tree whose root is a
source node of that maximal class. -/
theorem exists_rootedSpanningTree_induce_maximalClass (G : Digraph V) {M : Set V}
    (hM : M ∈ maximalClasses G) :
    ∃ s : V, IsSourceNode G s ∧ ∃ hmem : s ∈ M,
      ∃ T : Digraph M, T ≤ (G.induce M).loopless ∧ T.IsRootedTree ∧ T.IsSource ⟨s, hmem⟩ := by
  obtain ⟨s, hs, rfl⟩ := mem_maximalClasses_iff.mp hM
  exact ⟨s, hs, mem_reachableSet_self G s, exists_rootedSpanningTree_induce_reachableSet G s⟩

end RootedSpanningTree

section SupportReconstruction
variable {V : Type*}

/-- The set of vertices lying in the same maximal class as `i` in `G`. -/
def sameMCNeighborhood (G : Digraph V) (i : V) : Set V := {j | SameMaximalClass G i j}

lemma sameMCNeighborhood_def (G : Digraph V) (i : V) :
    sameMCNeighborhood G i = {j | SameMaximalClass G i j} := rfl

/-- Membership characterization for `sameMCNeighborhood G i`. -/
@[simp, grind =] theorem mem_sameMCNeighborhood_iff {G : Digraph V} {i j : V} :
    j ∈ sameMCNeighborhood G i ↔ SameMaximalClass G i j := .rfl

/-- The neighborhood `{j | R i j}` induced by a binary support relation `R`. -/
def supportNeighborhood (R : V → V → Prop) (i : V) : Set V := {j | R i j}

lemma supportNeighborhood_def (R : V → V → Prop) (i : V) :
    supportNeighborhood R i = {j | R i j} := rfl

/-- Membership characterization for `supportNeighborhood R i`. -/
@[simp, grind =] theorem mem_supportNeighborhood_iff {R : V → V → Prop} {i j : V} :
    j ∈ supportNeighborhood R i ↔ R i j := .rfl

/-- The family of all support neighborhoods `{supportNeighborhood R i | i : V}`. -/
def supportNeighborhoodFamily (R : V → V → Prop) : Set (Set V) :=
  Set.range (supportNeighborhood R)

lemma supportNeighborhoodFamily_def (R : V → V → Prop) :
    supportNeighborhoodFamily R = Set.range (supportNeighborhood R) := rfl

/-- Membership characterization for `supportNeighborhoodFamily R`. -/
theorem mem_supportNeighborhoodFamily_iff {R : V → V → Prop} {C : Set V} :
    C ∈ supportNeighborhoodFamily R ↔ ∃ i : V, supportNeighborhood R i = C := .rfl

/-- The subfamily of `supportNeighborhoodFamily R` consisting of neighborhoods that fail to be
cliques under `R`. -/
def nonCliqueSupportNeighborhoods (R : V → V → Prop) : Set (Set V) :=
  {C ∈ supportNeighborhoodFamily R | ∃ k ∈ C, ∃ l ∈ C, ¬ R k l}

lemma nonCliqueSupportNeighborhoods_def (R : V → V → Prop) :
    nonCliqueSupportNeighborhoods R =
      {C ∈ supportNeighborhoodFamily R | ∃ k ∈ C, ∃ l ∈ C, ¬ R k l} := rfl

/-- Membership characterization for `nonCliqueSupportNeighborhoods R`. -/
theorem mem_nonCliqueSupportNeighborhoods_iff {R : V → V → Prop} {C : Set V} :
    C ∈ nonCliqueSupportNeighborhoods R ↔
      C ∈ supportNeighborhoodFamily R ∧ ∃ k ∈ C, ∃ l ∈ C, ¬ R k l := .rfl

private theorem mem_reachableSet_iff_sameMaximalClass_of_isSourceNode {G : Digraph V} {s j : V}
    (hs : IsSourceNode G s) : j ∈ reachableSet G s ↔ SameMaximalClass G s j := by
  constructor
  · intro hj
    exact ⟨reachableSet G s, ⟨s, hs, rfl⟩, mem_reachableSet_self G s, hj⟩
  · rintro ⟨M', hM', hs_mem, hj_mem⟩
    obtain ⟨s', _, rfl⟩ := mem_maximalClasses_iff.mp hM'
    have hss' : reachableSet G s = reachableSet G s' :=
      reachableSet_eq_of_toSCC_eq (toSCC_eq_of_isSourceNode_of_mem_reachableSet hs hs_mem)
    rwa [hss']

/-- Combinatorial core of support reconstruction: whenever `R` agrees with `SameMaximalClass G`,
`maximalClasses G` equals the clique neighborhoods of `R`. -/
theorem maximalClasses_eq_supportNeighborhoodFamily_sdiff [Finite V] (G : Digraph V)
    {R : V → V → Prop} (hR : ∀ i j : V, R i j ↔ SameMaximalClass G i j) :
    maximalClasses G = supportNeighborhoodFamily R \ nonCliqueSupportNeighborhoods R := by
  ext C
  simp only [Set.mem_sdiff, mem_nonCliqueSupportNeighborhoods_iff, not_and, not_exists, not_not]
  constructor
  · intro hC
    obtain ⟨s, hs, rfl⟩ := mem_maximalClasses_iff.mp hC
    have hCeq : supportNeighborhood R s = reachableSet G s := by
      ext j
      rw [mem_supportNeighborhood_iff, hR, mem_reachableSet_iff_sameMaximalClass_of_isSourceNode hs]
    refine ⟨⟨s, hCeq⟩, fun _ k hk l hl ↦ ?_⟩
    exact (hR k l).mpr ⟨reachableSet G s, ⟨s, hs, rfl⟩, hk, hl⟩
  · rintro ⟨⟨i, rfl⟩, hclique⟩
    have hcl := hclique ⟨i, rfl⟩
    obtain ⟨M, hM, hiM⟩ := exists_mem_maximalClasses_of_vertex G i
    obtain ⟨s, hs, rfl⟩ := mem_maximalClasses_iff.mp hM
    have hsub : reachableSet G s ⊆ supportNeighborhood R i := fun j hj ↦
      (hR i j).mpr ⟨reachableSet G s, ⟨s, hs, rfl⟩, hiM, hj⟩
    have hs_mem : s ∈ supportNeighborhood R i := hsub (mem_reachableSet_self G s)
    have heq : supportNeighborhood R i = reachableSet G s := by
      refine Set.Subset.antisymm (fun k hk ↦ ?_) hsub
      have hsk : SameMaximalClass G s k := (hR s k).mp (hcl s hs_mem k hk)
      exact (mem_reachableSet_iff_sameMaximalClass_of_isSourceNode hs).mpr hsk
    rw [heq]
    exact ⟨s, hs, rfl⟩

/-- Two finite digraphs have the same set of maximal classes if and only if they induce the same
`SameMaximalClass` relation on vertex pairs. -/
theorem maximalClasses_eq_iff_sameMaximalClass_iff [Finite V] {G₁ G₂ : Digraph V} :
    maximalClasses G₁ = maximalClasses G₂ ↔
      ∀ i j : V, SameMaximalClass G₁ i j ↔ SameMaximalClass G₂ i j := by
  constructor
  · intro h i j
    simp only [sameMaximalClass_iff, h]
  · intro h
    rw [maximalClasses_eq_supportNeighborhoodFamily_sdiff G₁ (R := SameMaximalClass G₁)
        (fun _ _ ↦ .rfl),
      maximalClasses_eq_supportNeighborhoodFamily_sdiff G₂ (R := SameMaximalClass G₁) h]

end SupportReconstruction

section CountingAndTriplets
variable {V : Type*}

/-- The finite set of unordered vertex pairs `s(a, b)` that belong to a common maximal class of
`G`. -/
noncomputable def unorderedPairsSameMC [Fintype V] (G : Digraph V) : Finset (Sym2 V) :=
  @Finset.image (V × V) (Sym2 V) (Classical.decEq _)
    (fun e ↦ s(e.1, e.2))
    (@Finset.filter (V × V) (fun e ↦ SameMaximalClass G e.1 e.2) (Classical.decPred _)
      Finset.univ)

lemma unorderedPairsSameMC_def [Fintype V] (G : Digraph V) :
    unorderedPairsSameMC G =
      @Finset.image (V × V) (Sym2 V) (Classical.decEq _)
        (fun e ↦ s(e.1, e.2))
        (@Finset.filter (V × V) (fun e ↦ SameMaximalClass G e.1 e.2) (Classical.decPred _)
          Finset.univ) := rfl

/-- Membership characterization for `unorderedPairsSameMC G`. -/
@[simp, grind =] theorem mem_unorderedPairsSameMC_mk [Fintype V] {G : Digraph V} {a b : V} :
    s(a, b) ∈ unorderedPairsSameMC G ↔ SameMaximalClass G a b := by
  rw [unorderedPairsSameMC_def, @Finset.mem_image]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, heq⟩
    rw [@Finset.mem_filter] at hxy
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy.2
    · exact hxy.2.symm
  · intro hab
    exact ⟨(a, b), (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ _, hab⟩, rfl⟩

/-- The number `n_c'` of unordered vertex pairs belonging to a common maximal class of `G`. -/
noncomputable def ncPrime [Fintype V] (G : Digraph V) : ℕ :=
  (unorderedPairsSameMC G).card

lemma ncPrime_def [Fintype V] (G : Digraph V) :
    ncPrime G = (unorderedPairsSameMC G).card := rfl

/-- The Jacobian row-count parameter `n_r = |E_G| + 1`. -/
noncomputable def nrCount [Fintype V] (G : Digraph V) : ℕ :=
  edgeCount G + 1

lemma nrCount_def [Fintype V] (G : Digraph V) :
    nrCount G = edgeCount G + 1 := rfl

/-- The finite set of unordered distinct vertex pairs `s(k, l)` that have no directed edge between
them in either direction yet belong to a common maximal class of `G`. -/
noncomputable def nonAdjacentSameMCPairs [Fintype V] (G : Digraph V) : Finset (Sym2 V) :=
  @Finset.image (V × V) (Sym2 V) (Classical.decEq _)
    (fun e ↦ s(e.1, e.2))
    (@Finset.filter (V × V)
      (fun e ↦ e.1 ≠ e.2 ∧ ¬ G.Adj e.1 e.2 ∧ ¬ G.Adj e.2 e.1 ∧ SameMaximalClass G e.1 e.2)
      (Classical.decPred _) Finset.univ)

lemma nonAdjacentSameMCPairs_def [Fintype V] (G : Digraph V) :
    nonAdjacentSameMCPairs G =
      @Finset.image (V × V) (Sym2 V) (Classical.decEq _)
        (fun e ↦ s(e.1, e.2))
        (@Finset.filter (V × V)
          (fun e ↦ e.1 ≠ e.2 ∧ ¬ G.Adj e.1 e.2 ∧ ¬ G.Adj e.2 e.1 ∧ SameMaximalClass G e.1 e.2)
          (Classical.decPred _) Finset.univ) := rfl

/-- Membership characterization for `nonAdjacentSameMCPairs G`. -/
@[simp, grind =] theorem mem_nonAdjacentSameMCPairs_mk [Fintype V] {G : Digraph V} {k l : V} :
    s(k, l) ∈ nonAdjacentSameMCPairs G ↔
      k ≠ l ∧ ¬ G.Adj k l ∧ ¬ G.Adj l k ∧ SameMaximalClass G k l := by
  rw [nonAdjacentSameMCPairs_def, @Finset.mem_image]
  constructor
  · rintro ⟨⟨x, y⟩, hmem, heq⟩
    rw [@Finset.mem_filter] at hmem
    obtain ⟨hne, hxy, hyx, hmc⟩ := hmem.2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne, hxy, hyx, hmc⟩
    · exact ⟨hne.symm, hyx, hxy, hmc.symm⟩
  · rintro ⟨hne, hkl, hlk, hmc⟩
    exact ⟨(k, l), (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ _, hne, hkl, hlk, hmc⟩, rfl⟩

/-- Under `HasSelfLoops G` and `NoMultiEdges G`, `ncPrime G` equals `edgeCount G` plus the number
of non-adjacent unordered pairs in the same maximal class. -/
theorem ncPrime_eq_edgeCount_add_card_nonAdjacentSameMCPairs [Fintype V] {G : Digraph V}
    (hloop : HasSelfLoops G) (hnme : NoMultiEdges G) :
    ncPrime G = edgeCount G + (nonAdjacentSameMCPairs G).card := by
  classical
  let edgePairs : Finset (Sym2 V) := (edgeFinset G).image fun e ↦ s(e.1, e.2)
  have hedge_inj : Set.InjOn (fun e : V × V ↦ s(e.1, e.2)) (edgeFinset G : Set (V × V)) := by
    intro e₁ he₁ e₂ he₂ heq
    have h₁ : G.Adj e₁.1 e₁.2 := mem_edgeFinset_iff.mp (Finset.mem_coe.mp he₁)
    have h₂ : G.Adj e₂.1 e₂.2 := mem_edgeFinset_iff.mp (Finset.mem_coe.mp he₂)
    rcases Sym2.eq_iff.mp heq with ⟨h11, h22⟩ | ⟨h12, h21⟩
    · exact Prod.ext h11 h22
    · by_cases hne : e₁.1 = e₁.2
      · exact Prod.ext (hne.trans h21) (hne.symm.trans h12)
      · exfalso
        have hback : G.Adj e₁.2 e₁.1 := by rwa [← h12, ← h21] at h₂
        exact hnme e₁.1 e₁.2 hne h₁ hback
  have hedgePairs_card : edgePairs.card = edgeCount G := by
    rw [edgeCount_def]
    exact Finset.card_image_of_injOn hedge_inj
  have hdisj : Disjoint edgePairs (nonAdjacentSameMCPairs G) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    induction p using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_image] at hp₁
      rcases hp₁ with ⟨⟨u, v⟩, huv, heq⟩
      have hadj : G.Adj u v := mem_edgeFinset_iff.mp huv
      have hna := mem_nonAdjacentSameMCPairs_mk.mp hp₂
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hna.2.1 hadj
      · exact hna.2.2.1 hadj
  have hunion : unorderedPairsSameMC G = edgePairs ∪ nonAdjacentSameMCPairs G := by
    ext p
    induction p using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_union, mem_unorderedPairsSameMC_mk, mem_nonAdjacentSameMCPairs_mk,
        edgePairs, Finset.mem_image, mem_edgeFinset_iff]
      constructor
      · intro hmc
        by_cases heq : a = b
        · subst heq; exact .inl ⟨(a, a), hloop a, rfl⟩
        · by_cases hab : G.Adj a b
          · exact .inl ⟨(a, b), hab, rfl⟩
          · by_cases hba : G.Adj b a
            · exact .inl ⟨(b, a), hba, Sym2.eq_swap⟩
            · exact .inr ⟨heq, hab, hba, hmc⟩
      · rintro (⟨⟨u, v⟩, huv, heq⟩ | ⟨_, _, _, hmc⟩)
        · have hmc_uv : SameMaximalClass G u v :=
            sameMaximalClass_iff_exists_common_ancestor.mpr ⟨u, .refl, .single huv⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hmc_uv
          · exact hmc_uv.symm
        · exact hmc
  rw [ncPrime_def, hunion, Finset.card_union_of_disjoint hdisj, hedgePairs_card]

/-- Under `HasSelfLoops G` and `NoMultiEdges G`, `nrCount G ≤ ncPrime G` holds if and only if
`nonAdjacentSameMCPairs G` is nonempty. -/
theorem nrCount_le_ncPrime_iff_nonempty_nonAdjacentSameMCPairs [Fintype V] {G : Digraph V}
    (hloop : HasSelfLoops G) (hnme : NoMultiEdges G) :
    nrCount G ≤ ncPrime G ↔ (nonAdjacentSameMCPairs G).Nonempty := by
  rw [nrCount_def, ncPrime_eq_edgeCount_add_card_nonAdjacentSameMCPairs hloop hnme,
    Nat.add_le_add_iff_left, Finset.one_le_card]

/-- Equivalent explicit vertex-pair form of `nrCount G ≤ ncPrime G`. -/
theorem nrCount_le_ncPrime_iff_exists_nonAdjacentSameMC [Fintype V] {G : Digraph V}
    (hloop : HasSelfLoops G) (hnme : NoMultiEdges G) :
    nrCount G ≤ ncPrime G ↔
      ∃ k l : V, k ≠ l ∧ ¬ G.Adj k l ∧ ¬ G.Adj l k ∧ SameMaximalClass G k l := by
  rw [nrCount_le_ncPrime_iff_nonempty_nonAdjacentSameMCPairs hloop hnme]
  constructor
  · rintro ⟨p, hp⟩
    induction p using Sym2.ind with
    | _ k l => exact ⟨k, l, mem_nonAdjacentSameMCPairs_mk.mp hp⟩
  · rintro ⟨k, l, hkl⟩
    exact ⟨s(k, l), mem_nonAdjacentSameMCPairs_mk.mpr hkl⟩

/-- When `ncPrime G < nrCount G`, `ncPrime G = edgeCount G` and `nonAdjacentSameMCPairs G` is empty.
-/
theorem ncPrime_eq_edgeCount_of_ncPrime_lt_nrCount [Fintype V] {G : Digraph V}
    (hloop : HasSelfLoops G) (hnme : NoMultiEdges G) (hlt : ncPrime G < nrCount G) :
    ncPrime G = edgeCount G ∧ nonAdjacentSameMCPairs G = ∅ := by
  have hnot : ¬ nrCount G ≤ ncPrime G := Nat.not_le_of_lt hlt
  have hemp : ¬ (nonAdjacentSameMCPairs G).Nonempty :=
    mt (nrCount_le_ncPrime_iff_nonempty_nonAdjacentSameMCPairs hloop hnme).mpr hnot
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  refine ⟨?_, hemp⟩
  rw [ncPrime_eq_edgeCount_add_card_nonAdjacentSameMCPairs hloop hnme, hemp, Finset.card_empty,
    Nat.add_zero]

private lemma arrowWalk_length_comp {G : Digraph V} {a b c : V}
    (p : TauCeti.ArrowWalk G.AdjHom a b) (q : TauCeti.ArrowWalk G.AdjHom b c) :
    TauCeti.ArrowWalk.length (Q := G.AdjHom) (TauCeti.ArrowWalk.comp p q) =
      TauCeti.ArrowWalk.length (Q := G.AdjHom) p +
        TauCeti.ArrowWalk.length (Q := G.AdjHom) q :=
  @Quiver.Path.length_comp V ⟨G.AdjHom⟩ a b p c q

private lemma arrowWalk_head_split {G : Digraph V} {a b : V}
    (p : TauCeti.ArrowWalk G.AdjHom a b)
    (hpos : 0 < TauCeti.ArrowWalk.length (Q := G.AdjHom) p) :
    ∃ c : V, G.Adj a c ∧
      ∃ p' : TauCeti.ArrowWalk G.AdjHom c b,
        TauCeti.ArrowWalk.length (Q := G.AdjHom) p' + 1 =
          TauCeti.ArrowWalk.length (Q := G.AdjHom) p := by
  induction p with
  | nil => exact (Nat.lt_irrefl 0 hpos).elim
  | @cons x y q e ih =>
    cases q with
    | nil => exact ⟨y, e.down, TauCeti.ArrowWalk.nil y, rfl⟩
    | @cons w z r f =>
      have hq_pos : 0 < TauCeti.ArrowWalk.length (Q := G.AdjHom)
          (TauCeti.ArrowWalk.cons r f) := Nat.succ_pos _
      obtain ⟨c, hac, q', hlen⟩ := ih hq_pos
      exact ⟨c, hac, TauCeti.ArrowWalk.cons q' e, congrArg (· + 1) hlen⟩

private lemma min_triplet_branch_len_eq_one {G : Digraph V} {n : ℕ}
    (hmin : ∀ (s' k' l' : V), k' ≠ l' → ¬ G.Adj k' l' → ¬ G.Adj l' k' →
      ∀ (p' : TauCeti.ArrowWalk G.AdjHom s' k') (q' : TauCeti.ArrowWalk G.AdjHom s' l'),
      n ≤ TauCeti.ArrowWalk.length (Q := G.AdjHom) p' +
        TauCeti.ArrowWalk.length (Q := G.AdjHom) q')
    {s k l : V} (hkl : k ≠ l) (hnkl : ¬ G.Adj k l) (hnlk : ¬ G.Adj l k)
    (hsk : s ≠ k) (hsl : s ≠ l) (p : TauCeti.ArrowWalk G.AdjHom s k)
    (q : TauCeti.ArrowWalk G.AdjHom s l)
    (hpq : TauCeti.ArrowWalk.length (Q := G.AdjHom) p +
      TauCeti.ArrowWalk.length (Q := G.AdjHom) q = n) :
    TauCeti.ArrowWalk.length (Q := G.AdjHom) p = 1 := by
  have hp_pos : 0 < TauCeti.ArrowWalk.length (Q := G.AdjHom) p := by
    cases p with
    | nil => exact (hsk rfl).elim
    | cons _ _ => exact Nat.succ_pos _
  have hq_pos : 0 < TauCeti.ArrowWalk.length (Q := G.AdjHom) q := by
    cases q with
    | nil => exact (hsl rfl).elim
    | cons _ _ => exact Nat.succ_pos _
  by_contra hp_ne1
  have hp_ge2 : 2 ≤ TauCeti.ArrowWalk.length (Q := G.AdjHom) p := by omega
  obtain ⟨y₁, hy₁_adj, p₁, hp₁⟩ := arrowWalk_head_split p hp_pos
  have hy₁_ne_l : y₁ ≠ l := by
    intro h
    cases h
    have := hmin l l k hkl.symm hnlk hnkl (TauCeti.ArrowWalk.nil l) p₁
    change n ≤ 0 + TauCeti.ArrowWalk.length (Q := G.AdjHom) p₁ at this
    omega
  have hadj_y₁l : G.Adj y₁ l ∨ G.Adj l y₁ := by
    by_contra hna
    push Not at hna
    let sy₁ : TauCeti.ArrowWalk G.AdjHom s y₁ :=
      TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil s) ⟨hy₁_adj⟩
    have hsy₁ : TauCeti.ArrowWalk.length (Q := G.AdjHom) sy₁ = 1 := rfl
    have := hmin s y₁ l hy₁_ne_l hna.1 hna.2 sy₁ q
    omega
  rcases hadj_y₁l with hy₁l | hly₁
  · let y₁l : TauCeti.ArrowWalk G.AdjHom y₁ l :=
      TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil y₁) ⟨hy₁l⟩
    have hy₁l_len : TauCeti.ArrowWalk.length (Q := G.AdjHom) y₁l = 1 := rfl
    have := hmin y₁ k l hkl hnkl hnlk p₁ y₁l
    omega
  · let lp₁ : TauCeti.ArrowWalk G.AdjHom l k :=
      TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil l) ⟨hly₁⟩) p₁
    have hlen_lp₁ : TauCeti.ArrowWalk.length (Q := G.AdjHom) lp₁ =
        1 + TauCeti.ArrowWalk.length (Q := G.AdjHom) p₁ :=
      arrowWalk_length_comp _ _
    have := hmin l l k hkl.symm hnlk hnkl (TauCeti.ArrowWalk.nil l) lp₁
    change n ≤ 0 + TauCeti.ArrowWalk.length (Q := G.AdjHom) lp₁ at this
    omega

private lemma min_triplet_from_start {G : Digraph V} {n : ℕ}
    (hmin : ∀ (s' k' l' : V), k' ≠ l' → ¬ G.Adj k' l' → ¬ G.Adj l' k' →
      ∀ (p' : TauCeti.ArrowWalk G.AdjHom s' k') (q' : TauCeti.ArrowWalk G.AdjHom s' l'),
      n ≤ TauCeti.ArrowWalk.length (Q := G.AdjHom) p' +
        TauCeti.ArrowWalk.length (Q := G.AdjHom) q')
    {k' l' : V} (hk'l' : k' ≠ l') (hn1 : ¬ G.Adj k' l') (hn2 : ¬ G.Adj l' k')
    (q' : TauCeti.ArrowWalk G.AdjHom k' l')
    (hq' : TauCeti.ArrowWalk.length (Q := G.AdjHom) q' = n) :
    ∃ a : V, k' ≠ a ∧ a ≠ l' ∧ G.Adj k' a ∧ G.Adj a l' := by
  have hq'_pos : 0 < TauCeti.ArrowWalk.length (Q := G.AdjHom) q' := by
    cases q' with
    | nil => exact (hk'l' rfl).elim
    | cons _ _ => exact Nat.succ_pos _
  obtain ⟨x₁, hx₁_adj, q₁, hq₁⟩ := arrowWalk_head_split q' hq'_pos
  have hq₁_pos : 0 < TauCeti.ArrowWalk.length (Q := G.AdjHom) q₁ := by
    cases q₁ with
    | nil => exact (hn1 hx₁_adj).elim
    | cons _ _ => exact Nat.succ_pos _
  obtain ⟨x₂, hx₂_adj, q₂, hq₂⟩ := arrowWalk_head_split q₁ hq₁_pos
  cases hlen₂ : TauCeti.ArrowWalk.length (Q := G.AdjHom) q₂ with
  | zero =>
    have hx₂l' : x₂ = l' := @Quiver.Path.eq_of_length_zero V ⟨G.AdjHom⟩ x₂ l' q₂ hlen₂
    have hx₂_adj' : G.Adj x₁ l' := hx₂l' ▸ hx₂_adj
    have hx₁_ne_k' : k' ≠ x₁ := by rintro rfl; exact hn1 hx₂_adj'
    have hx₁_ne_l' : x₁ ≠ l' := by rintro rfl; exact hn1 hx₁_adj
    exact ⟨x₁, hx₁_ne_k', hx₁_ne_l', hx₁_adj, hx₂_adj'⟩
  | succ m =>
    have h2lt : 2 < n := by omega
    have hx₂_ne : k' ≠ x₂ := by
      rintro rfl
      have := hmin k' k' l' hk'l' hn1 hn2 (TauCeti.ArrowWalk.nil k') q₂
      change n ≤ 0 + TauCeti.ArrowWalk.length (Q := G.AdjHom) q₂ at this
      omega
    have hnkx₂ : ¬ G.Adj k' x₂ := by
      intro hadj
      let q'' : TauCeti.ArrowWalk G.AdjHom k' l' :=
        TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil k') ⟨hadj⟩) q₂
      have hlen'' : TauCeti.ArrowWalk.length (Q := G.AdjHom) q'' =
          1 + TauCeti.ArrowWalk.length (Q := G.AdjHom) q₂ :=
        arrowWalk_length_comp _ _
      have := hmin k' k' l' hk'l' hn1 hn2 (TauCeti.ArrowWalk.nil k') q''
      change n ≤ 0 + TauCeti.ArrowWalk.length (Q := G.AdjHom) q'' at this
      omega
    have hx₂k'_adj : G.Adj x₂ k' := by
      by_contra hnx₂k'
      let w : TauCeti.ArrowWalk G.AdjHom k' x₂ :=
        TauCeti.ArrowWalk.cons
          (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil k') ⟨hx₁_adj⟩) ⟨hx₂_adj⟩
      have hw : TauCeti.ArrowWalk.length (Q := G.AdjHom) w = 2 := rfl
      have := hmin k' k' x₂ hx₂_ne hnkx₂ hnx₂k' (TauCeti.ArrowWalk.nil k') w
      change n ≤ 0 + TauCeti.ArrowWalk.length (Q := G.AdjHom) w at this
      omega
    have := hmin x₂ k' l' hk'l' hn1 hn2
      (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil x₂) ⟨hx₂k'_adj⟩) q₂
    have hlen₁ : TauCeti.ArrowWalk.length (Q := G.AdjHom)
        (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil x₂) ⟨hx₂k'_adj⟩) = 1 := rfl
    omega

/-- Under `HasSelfLoops G`, `NoMultiEdges G`, and `nrCount G ≤ ncPrime G`, there exist three
pairwise distinct vertices `k, a, l` with `¬ G.Adj k l`, `¬ G.Adj l k`, and either `k → a → l` or
`k ← a → l`. -/
theorem exists_triplet_of_nrCount_le_ncPrime [Fintype V] {G : Digraph V}
    (hloop : HasSelfLoops G) (hnme : NoMultiEdges G) (hle : nrCount G ≤ ncPrime G) :
    ∃ k a l : V, k ≠ a ∧ a ≠ l ∧ k ≠ l ∧ ¬ G.Adj k l ∧ ¬ G.Adj l k ∧
      ((G.Adj k a ∧ G.Adj a l) ∨ (G.Adj a k ∧ G.Adj a l)) := by
  classical
  obtain ⟨k₀, l₀, hne₀, hnkl₀, hnlk₀, hmc₀⟩ :=
    (nrCount_le_ncPrime_iff_exists_nonAdjacentSameMC hloop hnme).mp hle
  let Valid (n : ℕ) : Prop :=
    ∃ s k l : V, k ≠ l ∧ ¬ G.Adj k l ∧ ¬ G.Adj l k ∧
      ∃ (p : TauCeti.ArrowWalk G.AdjHom s k) (q : TauCeti.ArrowWalk G.AdjHom s l),
        TauCeti.ArrowWalk.length (Q := G.AdjHom) p +
          TauCeti.ArrowWalk.length (Q := G.AdjHom) q = n
  have hex : ∃ n : ℕ, Valid n := by
    obtain ⟨s₀, hsk₀, hsl₀⟩ := sameMaximalClass_iff_exists_common_ancestor.mp hmc₀
    obtain ⟨p₀⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hsk₀
    obtain ⟨q₀⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hsl₀
    exact ⟨_, s₀, k₀, l₀, hne₀, hnkl₀, hnlk₀, p₀, q₀, rfl⟩
  let n : ℕ := Nat.find hex
  obtain ⟨s, k, l, hkl_ne, hnkl, hnlk, p, q, hpq⟩ := Nat.find_spec hex
  have hmin : ∀ (s' k' l' : V), k' ≠ l' → ¬ G.Adj k' l' → ¬ G.Adj l' k' →
      ∀ (p' : TauCeti.ArrowWalk G.AdjHom s' k') (q' : TauCeti.ArrowWalk G.AdjHom s' l'),
      n ≤ TauCeti.ArrowWalk.length (Q := G.AdjHom) p' +
        TauCeti.ArrowWalk.length (Q := G.AdjHom) q' :=
    fun s' k' l' hk'l' hn1 hn2 p' q' ↦
      Nat.find_min' hex ⟨s', k', l', hk'l', hn1, hn2, p', q', rfl⟩
  by_cases hsk : s = k
  · subst hsk
    have hp0 : TauCeti.ArrowWalk.length (Q := G.AdjHom) p = 0 := by
      by_contra hpos
      have := hmin s s l hkl_ne hnkl hnlk (TauCeti.ArrowWalk.nil s) q
      change n ≤ 0 + TauCeti.ArrowWalk.length (Q := G.AdjHom) q at this
      omega
    rw [hp0, zero_add] at hpq
    obtain ⟨a, hka, hal, hadj₁, hadj₂⟩ := min_triplet_from_start hmin hkl_ne hnkl hnlk q hpq
    exact ⟨s, a, l, hka, hal, hkl_ne, hnkl, hnlk, .inl ⟨hadj₁, hadj₂⟩⟩
  · by_cases hsl : s = l
    · subst hsl
      have hq0 : TauCeti.ArrowWalk.length (Q := G.AdjHom) q = 0 := by
        by_contra hpos
        have := hmin s s k hkl_ne.symm hnlk hnkl (TauCeti.ArrowWalk.nil s) p
        change n ≤ 0 + TauCeti.ArrowWalk.length (Q := G.AdjHom) p at this
        omega
      rw [hq0, add_zero] at hpq
      obtain ⟨a, hla, hak, hadj₁, hadj₂⟩ :=
        min_triplet_from_start hmin hkl_ne.symm hnlk hnkl p hpq
      exact ⟨s, a, k, hla, hak, hkl_ne.symm, hnlk, hnkl, .inl ⟨hadj₁, hadj₂⟩⟩
    · have hp_eq1 := min_triplet_branch_len_eq_one hmin hkl_ne hnkl hnlk hsk hsl p q hpq
      have hq_eq1 := min_triplet_branch_len_eq_one hmin hkl_ne.symm hnlk hnkl hsl hsk q p
        (by omega)
      obtain ⟨_, hsk_adj, p₁, hp₁⟩ := arrowWalk_head_split p (by omega)
      have hp₁0 : TauCeti.ArrowWalk.length (Q := G.AdjHom) p₁ = 0 := by omega
      have hk_eq := @Quiver.Path.eq_of_length_zero V ⟨G.AdjHom⟩ _ k p₁ hp₁0
      obtain ⟨_, hsl_adj, q₁, hq₁⟩ := arrowWalk_head_split q (by omega)
      have hq₁0 : TauCeti.ArrowWalk.length (Q := G.AdjHom) q₁ = 0 := by omega
      have hl_eq := @Quiver.Path.eq_of_length_zero V ⟨G.AdjHom⟩ _ l q₁ hq₁0
      exact ⟨k, s, l, Ne.symm hsk, hsl, hkl_ne, hnkl, hnlk,
        .inr ⟨hk_eq ▸ hsk_adj, hl_eq ▸ hsl_adj⟩⟩

end CountingAndTriplets

section EcologicalNetworksAndBipartite
variable {V : Type*}

/-- No directed path can connect vertices lying in two disjoint maximal classes of `G`. -/
theorem no_directed_path_of_disjoint_maximalClasses {G : Digraph V} {M₁ M₂ : Set V}
    (hM₁ : M₁ ∈ maximalClasses G) (hM₂ : M₂ ∈ maximalClasses G) (hdisj : Disjoint M₁ M₂)
    {u v : V} (hu : u ∈ M₁) (hv : v ∈ M₂) :
    ¬ ReflTransGen G.Adj u v ∧ ¬ ReflTransGen G.Adj v u := by
  obtain ⟨s₁, _, rfl⟩ := mem_maximalClasses_iff.mp hM₁
  obtain ⟨s₂, _, rfl⟩ := mem_maximalClasses_iff.mp hM₂
  refine ⟨fun huv ↦ ?_, fun hvu ↦ ?_⟩
  · exact Set.disjoint_left.mp hdisj (hu.trans huv) hv
  · exact Set.disjoint_left.mp hdisj hu (hv.trans hvu)

/-- If a maximal class `M₁` is disjoint from every other maximal class of `G`, then no vertex in
`M₁` shares a maximal class with any vertex outside `M₁`. -/
theorem not_sameMaximalClass_of_pairwise_disjoint {G : Digraph V} {M₁ : Set V}
    (hdisj : ∀ M' ∈ maximalClasses G, M' ≠ M₁ → Disjoint M₁ M')
    {u v : V} (hu : u ∈ M₁) (hv : v ∉ M₁) : ¬ SameMaximalClass G u v := by
  rintro ⟨M', hM', hu', hv'⟩
  by_cases heq : M' = M₁
  · exact hv (heq ▸ hv')
  · exact Set.disjoint_left.mp (hdisj M' hM' heq) hu hu'

/-- A digraph `G` is directed bipartite with respect to a source-part classification `R : Set V`
if `G` has all self-loops and every non-loop edge goes strictly from `R` to `Rᶜ`. -/
def IsDirectedBipartite (R : Set V) (G : Digraph V) : Prop :=
  HasSelfLoops G ∧ ∀ u v : V, u ≠ v → G.Adj u v → u ∈ R ∧ v ∉ R

lemma isDirectedBipartite_def (R : Set V) (G : Digraph V) :
    IsDirectedBipartite R G =
      (HasSelfLoops G ∧ ∀ u v : V, u ≠ v → G.Adj u v → u ∈ R ∧ v ∉ R) := rfl

/-- Characterization of `IsDirectedBipartite R G`. -/
@[grind =] theorem isDirectedBipartite_iff {R : Set V} {G : Digraph V} :
    IsDirectedBipartite R G ↔ HasSelfLoops G ∧ ∀ u v : V, u ≠ v → G.Adj u v → u ∈ R ∧ v ∉ R :=
  .rfl

/-- Every directed bipartite digraph has no multi-edges. -/
theorem IsDirectedBipartite.noMultiEdges {R : Set V} {G : Digraph V}
    (h : IsDirectedBipartite R G) : NoMultiEdges G := by
  intro i j hne hij hji
  exact (h.2 j i hne.symm hji).2 (h.2 i j hne hij).1

private theorem IsDirectedBipartite.reflTransGen_iff_adj {R : Set V} {G : Digraph V}
    (h : IsDirectedBipartite R G) {u v : V} : ReflTransGen G.Adj u v ↔ G.Adj u v := by
  refine ⟨fun huv ↦ ?_, fun huv ↦ .single huv⟩
  induction huv with
  | refl => exact h.1 u
  | @tail x y _ hxy ih =>
    by_cases heq : x = y
    · exact heq ▸ ih
    · by_cases hux : u = x
      · exact hux ▸ hxy
      · exact ((h.2 u x hux ih).2 (h.2 x y heq hxy).1).elim

/-- Any directed bipartite digraph with a known prior part `R` is uniquely determined by its set
of maximal classes. -/
theorem IsDirectedBipartite.eq_of_maximalClasses_eq {R : Set V} {G₁ G₂ : Digraph V}
    (h₁ : IsDirectedBipartite R G₁) (h₂ : IsDirectedBipartite R G₂)
    (hmc : maximalClasses G₁ = maximalClasses G₂) : G₁ = G₂ := by
  have hle : ∀ {A B : Digraph V}, IsDirectedBipartite R A → IsDirectedBipartite R B →
      maximalClasses A = maximalClasses B → A ≤ B := by
    intro A B hA hB hAB u v huv
    by_cases hne : u = v
    · subst hne; exact hB.1 u
    · obtain ⟨huR, _⟩ := hA.2 u v hne huv
      have hsrc : IsSourceNode A u := by
        rw [isSourceNode_iff_forall_reflTransGen]
        intro w hwu
        rw [hA.reflTransGen_iff_adj] at hwu
        by_cases hweq : w = u
        · subst hweq; exact .refl
        · exact ((hA.2 w u hweq hwu).2 huR).elim
      have hsameA : SameMaximalClass A u v :=
        ⟨reachableSet A u, ⟨u, hsrc, rfl⟩, mem_reachableSet_self A u, .single huv⟩
      have hsameB : SameMaximalClass B u v := by
        simpa only [sameMaximalClass_iff, hAB] using hsameA
      obtain ⟨M, hMB, huM, hvM⟩ := hsameB
      obtain ⟨s, _, rfl⟩ := mem_maximalClasses_iff.mp hMB
      have hsu : B.Adj s u := hB.reflTransGen_iff_adj.mp huM
      have hsv : B.Adj s v := hB.reflTransGen_iff_adj.mp hvM
      by_cases hseq : s = u
      · exact hseq ▸ hsv
      · exact ((hB.2 s u hseq hsu).2 huR).elim
  exact le_antisymm (hle h₁ h₂ hmc) (hle h₂ h₁ hmc.symm)

/-- On the set of directed bipartite digraphs with fixed source part `R`, `maximalClasses` is
injective. -/
theorem maximalClasses_injOn_isDirectedBipartite (R : Set V) :
    Set.InjOn (maximalClasses (V := V)) {G : Digraph V | IsDirectedBipartite R G} :=
  fun _ h₁ _ h₂ hmc ↦ IsDirectedBipartite.eq_of_maximalClasses_eq h₁ h₂ hmc

end EcologicalNetworksAndBipartite

section Witnesses

private lemma reflTransGen_subset_of_closed {V : Type*} {G : Digraph V} {S : Set V}
    (hclosed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) {a : V} (ha : a ∈ S) {z : V}
    (hz : ReflTransGen G.Adj a z) : z ∈ S := by
  induction hz with
  | refl => exact ha
  | tail _ hxy ih => exact hclosed _ ih _ hxy

/-- Concrete 3-vertex witness (`1 → 2, 3 → 2` with self-loops, encoded on `Fin 3` as `0 → 1`,
`2 → 1`): has self-loops, no multi-edges, is directed bipartite on `{0, 2}`, has maximal classes
`{{0, 1}, {1, 2}}`, and satisfies `ncPrime < nrCount`. -/
def exampleVeeFinThree : Digraph (Fin 3) :=
  Digraph.ofArcSet {(0, 0), (1, 1), (2, 2), (0, 1), (2, 1)}

lemma exampleVeeFinThree_def :
    exampleVeeFinThree = Digraph.ofArcSet {(0, 0), (1, 1), (2, 2), (0, 1), (2, 1)} := rfl

@[simp, grind =] theorem exampleVeeFinThree_adj (u v : Fin 3) :
    exampleVeeFinThree.Adj u v ↔ u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) := by
  rw [exampleVeeFinThree_def, Digraph.ofArcSet_adj]
  fin_cases u <;> fin_cases v <;> decide

theorem hasSelfLoops_exampleVeeFinThree : HasSelfLoops exampleVeeFinThree :=
  fun v ↦ (exampleVeeFinThree_adj v v).mpr (.inl rfl)

theorem noMultiEdges_exampleVeeFinThree : NoMultiEdges exampleVeeFinThree := by
  intro i j _ hij hji; fin_cases i <;> fin_cases j <;> simp_all

theorem isDirectedBipartite_exampleVeeFinThree :
    IsDirectedBipartite ({0, 2} : Set (Fin 3)) exampleVeeFinThree := by
  refine ⟨hasSelfLoops_exampleVeeFinThree, fun u v _ huv ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all

theorem maximalClasses_exampleVeeFinThree :
    maximalClasses exampleVeeFinThree = {{0, 1}, {1, 2}} := by
  have hsrc0 : IsSourceNode exampleVeeFinThree 0 :=
    isSourceNode_of_forall_ne_not_adj fun u _ ↦ by fin_cases u <;> simp_all
  have hsrc2 : IsSourceNode exampleVeeFinThree 2 :=
    isSourceNode_of_forall_ne_not_adj fun u _ ↦ by fin_cases u <;> simp_all
  have hnsrc1 : ¬ IsSourceNode exampleVeeFinThree 1 := by
    intro h1
    have h10 := (isSourceNode_iff_forall_reflTransGen.mp h1) 0 (.single (by simp))
    have hsub := reflTransGen_subset_of_closed (G := exampleVeeFinThree) (S := {1})
      (by intro x hx y hxy; subst hx; fin_cases y <;> simp_all) rfl h10
    exact absurd hsub (by decide)
  have hR0 : reachableSet exampleVeeFinThree 0 = {0, 1} := by
    ext x; rw [mem_reachableSet_iff]; refine ⟨reflTransGen_subset_of_closed (S := {0, 1})
      (by intro a ha b hab; rcases ha with rfl | rfl <;> fin_cases b <;> simp_all) (by simp), ?_⟩
    rintro (rfl | rfl); exacts [.refl, .single (by simp)]
  have hR2 : reachableSet exampleVeeFinThree 2 = {1, 2} := by
    ext x; rw [mem_reachableSet_iff]; refine ⟨reflTransGen_subset_of_closed (S := {1, 2})
      (by intro a ha b hab; rcases ha with rfl | rfl <;> fin_cases b <;> simp_all) (by simp), ?_⟩
    rintro (rfl | rfl); exacts [.single (by simp), .refl]
  ext M; rw [mem_maximalClasses_iff]; constructor
  · rintro ⟨s, hs, rfl⟩; fin_cases s
    exacts [.inl hR0, (hnsrc1 hs).elim, .inr hR2]
  · rintro (rfl | rfl); exacts [⟨0, hsrc0, hR0.symm⟩, ⟨2, hsrc2, hR2.symm⟩]

theorem ncPrime_lt_nrCount_exampleVeeFinThree :
    ncPrime exampleVeeFinThree = 5 ∧ nrCount exampleVeeFinThree = 6 ∧
      ncPrime exampleVeeFinThree < nrCount exampleVeeFinThree := by
  have hedge : edgeFinset exampleVeeFinThree = {(0, 0), (1, 1), (2, 2), (0, 1), (2, 1)} := by
    ext ⟨u, v⟩; rw [mem_edgeFinset_iff, exampleVeeFinThree_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hec : edgeCount exampleVeeFinThree = 5 := by rw [edgeCount_def, hedge]; decide
  have hna : nonAdjacentSameMCPairs exampleVeeFinThree = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
    induction p using Sym2.ind with
    | _ k l =>
      obtain ⟨_, _, _, M, hM, hk, hl⟩ := mem_nonAdjacentSameMCPairs_mk.mp hp
      rw [maximalClasses_exampleVeeFinThree] at hM
      rcases hM with rfl | rfl <;>
        (rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp_all)
  have hnc : ncPrime exampleVeeFinThree = 5 := by
    rw [ncPrime_eq_edgeCount_add_card_nonAdjacentSameMCPairs hasSelfLoops_exampleVeeFinThree
      noMultiEdges_exampleVeeFinThree, hec, hna, Finset.card_empty, Nat.add_zero]
  have hnr : nrCount exampleVeeFinThree = 6 := by rw [nrCount_def, hec]
  exact ⟨hnc, hnr, by omega⟩

/-- Concrete 5-vertex witness on `Fin 5` (`0 → 1, 2 → 1, 2 → 3, 4 → 3` with self-loops) showing
that two disjoint maximal classes `{0, 1}` and `{3, 4}` can still contain vertices `1` and `3`
sharing a third maximal class `{1, 2, 3}`. -/
def exampleResilienceFinFive : Digraph (Fin 5) :=
  Digraph.ofArcSet {(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (0, 1), (2, 1), (2, 3), (4, 3)}

lemma exampleResilienceFinFive_def :
    exampleResilienceFinFive = Digraph.ofArcSet
      {(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (0, 1), (2, 1), (2, 3), (4, 3)} := rfl

@[simp, grind =] theorem exampleResilienceFinFive_adj (u v : Fin 5) :
    exampleResilienceFinFive.Adj u v ↔
      u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 3) := by
  rw [exampleResilienceFinFive_def, Digraph.ofArcSet_adj]
  fin_cases u <;> fin_cases v <;> decide

theorem exists_fin_five_disjoint_maximalClasses_sameMaximalClass :
    ∃ (G : Digraph (Fin 5)) (M₁ M₂ : Set (Fin 5)),
      HasSelfLoops G ∧ NoMultiEdges G ∧
      M₁ ∈ maximalClasses G ∧ M₂ ∈ maximalClasses G ∧ Disjoint M₁ M₂ ∧
      ∃ u ∈ M₁, ∃ v ∈ M₂, SameMaximalClass G u v := by
  have hloop : HasSelfLoops exampleResilienceFinFive :=
    fun v ↦ (exampleResilienceFinFive_adj v v).mpr (.inl rfl)
  have hnme : NoMultiEdges exampleResilienceFinFive := by
    intro i j _ hij hji; fin_cases i <;> fin_cases j <;> simp_all
  have hsrc0 : IsSourceNode exampleResilienceFinFive 0 :=
    isSourceNode_of_forall_ne_not_adj fun u _ ↦ by fin_cases u <;> simp_all
  have hsrc2 : IsSourceNode exampleResilienceFinFive 2 :=
    isSourceNode_of_forall_ne_not_adj fun u _ ↦ by fin_cases u <;> simp_all
  have hsrc4 : IsSourceNode exampleResilienceFinFive 4 :=
    isSourceNode_of_forall_ne_not_adj fun u _ ↦ by fin_cases u <;> simp_all
  have hM0 : reachableSet exampleResilienceFinFive 0 = {0, 1} := by
    ext x; rw [mem_reachableSet_iff]; refine ⟨reflTransGen_subset_of_closed (S := {0, 1})
      (by intro a ha b hab; rcases ha with rfl | rfl <;> fin_cases b <;> simp_all) (by simp), ?_⟩
    rintro (rfl | rfl); exacts [.refl, .single (by simp)]
  have hM4 : reachableSet exampleResilienceFinFive 4 = {3, 4} := by
    ext x; rw [mem_reachableSet_iff]; refine ⟨reflTransGen_subset_of_closed (S := {3, 4})
      (by intro a ha b hab; rcases ha with rfl | rfl <;> fin_cases b <;> simp_all) (by simp), ?_⟩
    rintro (rfl | rfl); exacts [.single (by simp), .refl]
  have hdisj : Disjoint ({0, 1} : Set (Fin 5)) {3, 4} := by
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> exact absurd h (by decide)
  exact ⟨exampleResilienceFinFive, {0, 1}, {3, 4}, hloop, hnme,
    ⟨0, hsrc0, hM0.symm⟩, ⟨4, hsrc4, hM4.symm⟩, hdisj, 1, .inr rfl, 3, .inl rfl,
    ⟨reachableSet exampleResilienceFinFive 2, ⟨2, hsrc2, rfl⟩,
      .single (by simp), .single (by simp)⟩⟩

/-- Concrete 6-vertex witness on `Fin 6` realizing Example `eg:mc` (with 1-indexed vertices
`1..6` shifted to `0..5`): SCCs `{0, 1, 2}`, `{3}`, `{4}`, `{5}`, source SCCs `{0, 1, 2}` and
`{4}`, and maximal classes `{{0, 1, 2, 3, 5}, {3, 4, 5}}`, with `nrCount ≤ ncPrime`. -/
def exampleFinSix : Digraph (Fin 6) :=
  Digraph.ofArcSet
    {(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5),
     (0, 1), (1, 2), (2, 0), (2, 3), (4, 3), (3, 5)}

lemma exampleFinSix_def :
    exampleFinSix = Digraph.ofArcSet
      {(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5),
       (0, 1), (1, 2), (2, 0), (2, 3), (4, 3), (3, 5)} := rfl

@[simp, grind =] theorem exampleFinSix_adj (u v : Fin 6) :
    exampleFinSix.Adj u v ↔
      u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 5) := by
  rw [exampleFinSix_def, Digraph.ofArcSet_adj]
  fin_cases u <;> fin_cases v <;> decide

theorem hasSelfLoops_exampleFinSix : HasSelfLoops exampleFinSix :=
  fun v ↦ (exampleFinSix_adj v v).mpr (.inl rfl)

theorem noMultiEdges_exampleFinSix : NoMultiEdges exampleFinSix := by
  intro i j _ hij hji; fin_cases i <;> fin_cases j <;> simp_all

private lemma scc_exampleFinSix_0 : (exampleFinSix.toSCC 0).carrier = {0, 1, 2} := by
  have h01 : ReflTransGen exampleFinSix.Adj 0 1 := .single (by simp)
  have h12 : ReflTransGen exampleFinSix.Adj 1 2 := .single (by simp)
  have h20 : ReflTransGen exampleFinSix.Adj 2 0 := .single (by simp)
  have hnot30 : ¬ ReflTransGen exampleFinSix.Adj 3 0 := fun h ↦ by
    have hs := reflTransGen_subset_of_closed (G := exampleFinSix) (S := {3, 5})
      (by intro a ha b hab; rcases ha with rfl | rfl <;> fin_cases b <;> simp_all) (.inl rfl) h
    rcases hs with h1 | h1 <;> exact absurd h1 (by decide)
  have hnot40 : ¬ ReflTransGen exampleFinSix.Adj 4 0 := fun h ↦ by
    have hs := reflTransGen_subset_of_closed (G := exampleFinSix) (S := {3, 4, 5})
      (by intro a ha b hab; rcases ha with rfl | rfl | rfl <;> fin_cases b <;> simp_all)
      (.inr (.inl rfl)) h
    rcases hs with h1 | h1 | h1 <;> exact absurd h1 (by decide)
  have hnot50 : ¬ ReflTransGen exampleFinSix.Adj 5 0 := fun h ↦ by
    have hs := reflTransGen_subset_of_closed (G := exampleFinSix) (S := {5})
      (by intro a ha b hab; subst ha; fin_cases b <;> simp_all) rfl h
    exact absurd hs (by decide)
  ext x; rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff]; fin_cases x
  · refine ⟨fun _ ↦ .inl rfl, fun _ ↦ ⟨.refl, .refl⟩⟩
  · refine ⟨fun _ ↦ .inr (.inl rfl), fun _ ↦ ⟨h12.trans h20, h01⟩⟩
  · refine ⟨fun _ ↦ .inr (.inr rfl), fun _ ↦ ⟨h20, h01.trans h12⟩⟩
  · exact ⟨fun h ↦ (hnot30 h.1).elim, by rintro (h | h | h) <;> exact absurd h (by decide)⟩
  · exact ⟨fun h ↦ (hnot40 h.1).elim, by rintro (h | h | h) <;> exact absurd h (by decide)⟩
  · exact ⟨fun h ↦ (hnot50 h.1).elim, by rintro (h | h | h) <;> exact absurd h (by decide)⟩

theorem maximalClasses_exampleFinSix :
    IsSourceSCC exampleFinSix (exampleFinSix.toSCC 0) ∧
      IsSourceNode exampleFinSix 4 ∧
      maximalClasses exampleFinSix = {{0, 1, 2, 3, 5}, {3, 4, 5}} := by
  have hscc0 : IsSourceSCC exampleFinSix (exampleFinSix.toSCC 0) := by
    rw [isSourceSCC_iff, scc_exampleFinSix_0]
    intro u v hv _ huv; rcases hv with rfl | rfl | rfl <;> fin_cases u <;> simp_all
  have hsrc4 : IsSourceNode exampleFinSix 4 :=
    isSourceNode_of_forall_ne_not_adj fun u _ ↦ by fin_cases u <;> simp_all
  have hnsrc3 : ¬ IsSourceNode exampleFinSix 3 := fun h3 ↦ by
    have h34 := (isSourceNode_iff_forall_reflTransGen.mp h3) 4 (.single (by simp))
    have hs := reflTransGen_subset_of_closed (G := exampleFinSix) (S := {3, 5})
      (by intro a ha b hab; rcases ha with rfl | rfl <;> fin_cases b <;> simp_all) (.inl rfl) h34
    rcases hs with h | h <;> exact absurd h (by decide)
  have hnsrc5 : ¬ IsSourceNode exampleFinSix 5 := fun h5 ↦ by
    have h53 := (isSourceNode_iff_forall_reflTransGen.mp h5) 3 (.single (by simp))
    have hs := reflTransGen_subset_of_closed (G := exampleFinSix) (S := {5})
      (by intro a ha b hab; subst ha; fin_cases b <;> simp_all) rfl h53
    exact absurd hs (by decide)
  have hR0 : reachableSet exampleFinSix 0 = {0, 1, 2, 3, 5} := by
    have h01 : ReflTransGen exampleFinSix.Adj 0 1 := .single (by simp)
    have h12 : ReflTransGen exampleFinSix.Adj 1 2 := .single (by simp)
    have h23 : ReflTransGen exampleFinSix.Adj 2 3 := .single (by simp)
    have h35 : ReflTransGen exampleFinSix.Adj 3 5 := .single (by simp)
    ext x; rw [mem_reachableSet_iff]; refine ⟨reflTransGen_subset_of_closed (S := {0, 1, 2, 3, 5})
      (by intro a ha b hab; rcases ha with rfl | rfl | rfl | rfl | rfl <;> fin_cases b <;> simp_all)
      (by simp), ?_⟩
    rintro (rfl | rfl | rfl | rfl | rfl)
    exacts [.refl, h01, h01.trans h12, (h01.trans h12).trans h23,
      ((h01.trans h12).trans h23).trans h35]
  have hR4 : reachableSet exampleFinSix 4 = {3, 4, 5} := by
    have h43 : ReflTransGen exampleFinSix.Adj 4 3 := .single (by simp)
    have h35 : ReflTransGen exampleFinSix.Adj 3 5 := .single (by simp)
    ext x; rw [mem_reachableSet_iff]; refine ⟨reflTransGen_subset_of_closed (S := {3, 4, 5})
      (by intro a ha b hab; rcases ha with rfl | rfl | rfl <;> fin_cases b <;> simp_all)
      (by simp), ?_⟩
    rintro (rfl | rfl | rfl); exacts [h43, .refl, h43.trans h35]
  have h10 : exampleFinSix.toSCC 1 = exampleFinSix.toSCC 0 :=
    Digraph.SCC.mem_carrier.mp (scc_exampleFinSix_0.symm ▸ .inr (.inl rfl))
  have h20 : exampleFinSix.toSCC 2 = exampleFinSix.toSCC 0 :=
    Digraph.SCC.mem_carrier.mp (scc_exampleFinSix_0.symm ▸ .inr (.inr rfl))
  refine ⟨hscc0, hsrc4, ?_⟩
  ext M; rw [mem_maximalClasses_iff]; constructor
  · rintro ⟨s, hs, rfl⟩; fin_cases s <;> dsimp
    · exact .inl hR0
    · rw [reachableSet_eq_of_toSCC_eq h10]; exact .inl hR0
    · rw [reachableSet_eq_of_toSCC_eq h20]; exact .inl hR0
    · exact (hnsrc3 hs).elim
    · exact .inr hR4
    · exact (hnsrc5 hs).elim
  · rintro (rfl | rfl); exacts [⟨0, hscc0, hR0.symm⟩, ⟨4, hsrc4, hR4.symm⟩]

theorem nrCount_le_ncPrime_exampleFinSix :
    nrCount exampleFinSix ≤ ncPrime exampleFinSix ∧
      s((1 : Fin 6), (3 : Fin 6)) ∈ nonAdjacentSameMCPairs exampleFinSix := by
  have hmc := maximalClasses_exampleFinSix.2.2
  have hsame13 : SameMaximalClass exampleFinSix 1 3 := by
    refine ⟨{0, 1, 2, 3, 5}, ?_, .inr (.inl rfl), .inr (.inr (.inr (.inl rfl)))⟩
    rw [hmc]; exact .inl rfl
  have hmem13 : s((1 : Fin 6), (3 : Fin 6)) ∈ nonAdjacentSameMCPairs exampleFinSix := by
    rw [mem_nonAdjacentSameMCPairs_mk]; exact ⟨by decide, by simp, by simp, hsame13⟩
  exact ⟨(nrCount_le_ncPrime_iff_nonempty_nonAdjacentSameMCPairs
    hasSelfLoops_exampleFinSix noMultiEdges_exampleFinSix).mpr ⟨_, hmem13⟩, hmem13⟩

end Witnesses

end Papers.arxiv_2504_03466
