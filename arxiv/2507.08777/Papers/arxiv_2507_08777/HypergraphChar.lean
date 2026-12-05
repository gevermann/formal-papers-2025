module

/- Source paper attribution (adapted work):
   Adapted from: Ha Thi Thu Hien and Thanh Vu,
   "Associated primes of the second power of closed neighborhood ideals of graphs",
   arXiv:2507.08777 (v1), https://arxiv.org/abs/2507.08777v1
   (DOI: 10.1142/S0219498827501878, J. Algebra Appl.).
   Copyright (c) 2025 Ha Thi Thu Hien and Thanh Vu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source paper; no endorsement by the original authors or licensors is implied. -/

public import PaperLib.Combinatorics.Hypergraph.Transversal
public import PaperLib.Combinatorics.SimpleGraph.VertexDiamCritical
public import PaperLib.RingTheory.StanleyReisner.ClosedNeighborhood

import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes

/-!
# Distance-At-Least-Three Closed-Neighborhood Hypergraph and Associated Primes

For a simple graph `G : SimpleGraph V`, we construct the associated hypergraph
`Papers.arxiv_2507_08777.distThreeHypergraph` on vertex set `Set.univ` whose hyperedges are the
unions `G.closedNeighborSet i ∪ G.closedNeighborSet j` over all vertex pairs `i, j : V` at extended
distance at least `3` in `G` (equivalently, with disjoint closed neighborhoods). We then define the
three-clause vertex-cover witness predicate `Papers.arxiv_2507_08777.IsDistThreeCoverWitness` and
characterize when the maximal homogeneous ideal `MvPolynomial.idealOfVars V k` is an associated
prime of the second power quotient `MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2`.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2507_08777`:

- **Distance-at-least-`3` closed-neighborhood hypergraph**:
  `distThreeHypergraph`, `distThreeHypergraph_def`,
  `distThreeHypergraph_vertexSet`, `distThreeHypergraph_edgeSet`,
  `mem_distThreeHypergraph_edgeSet_iff`, `mem_distThreeHypergraph_edgeSet_iff_disjoint`,
  `closedNeighborSet_union_mem_distThreeHypergraph_edgeSet_of_three_le_edist`,
  `closedNeighborSet_union_mem_distThreeHypergraph_edgeSet_of_disjoint`,
  `hasNonemptyEdges_distThreeHypergraph`,
  `distThreeHypergraph_edgeSet_nonempty_iff`, `distThreeHypergraph_edgeSet_eq_empty_iff`.
- **Hypergraph cover witness predicate and closed-neighborhood equivalence**:
  `IsDistThreeCoverWitness`, `isDistThreeCoverWitness_def`,
  `IsDistThreeCoverWitness.isVertexCover`,
  `IsDistThreeCoverWitness.exists_edge_inter_eq_singleton`,
  `IsDistThreeCoverWitness.exists_neighbors_of_mem_compl`,
  `IsDistThreeCoverWitness.nonempty`, `IsDistThreeCoverWitness.exists_adj_mem_compl`,
  `IsDistThreeCoverWitness.exists_inter_closedNeighborSet_eq_singleton`,
  `ne_of_inter_closedNeighborSet_eq_singleton`,
  `exists_neighborSet_edist_iff_inter_closedNeighborSet_eq_singleton`,
  `isDistThreeCoverWitness_iff_inter_closedNeighborSet`.
- **Squarefree monomial colon and associated-prime characterizations**:
  `colon_singleton_squarefreeMonomial_eq_idealOfVars_of_isDistThreeCoverWitness`,
  `colon_singleton_squarefreeMonomial_eq_idealOfVars_iff_isDistThreeCoverWitness`,
  `isAssociatedPrime_closedNeighborhoodIdeal_sq_of_isDistThreeCoverWitness`,
  `isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_isDistThreeCoverWitness`,
  `isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_of_neighborSet_nonempty`,
  `isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_witness_of_three_le_ediam`,
  `isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_of_three_le_ediam`,
  `isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_witness_of_three_le_diam`,
  `isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_of_three_le_diam`,
  `mem_associatedPrimes_closedNeighborhoodIdeal_sq_iff_of_three_le_ediam`,
  `mem_associatedPrimes_closedNeighborhoodIdeal_sq_iff_of_three_le_diam`.
- **Benchmark and hypothesis-sharpness witnesses**:
  `connected_and_three_le_diam_cycleGraph_six`,
  `not_exists_isDistThreeCoverWitness_bot_fin_two`.

## Source correspondence

Corresponds to `associatedPrimes_closedNeighborhood.tex`
(`arXiv:2507.08777v1`), with all declarations in `namespace Papers.arxiv_2507_08777`:
- Lines 303–304 (hypergraph $H$ associated to $G$):
  `Papers.arxiv_2507_08777.distThreeHypergraph`,
  `Papers.arxiv_2507_08777.mem_distThreeHypergraph_edgeSet_iff`,
  `Papers.arxiv_2507_08777.mem_distThreeHypergraph_edgeSet_iff_disjoint`,
  `Papers.arxiv_2507_08777.distThreeHypergraph_edgeSet_nonempty_iff`.
- Theorem 1.4 (`\label{thm_diam_3}`, lines 305–315) and its proof (lines 372–405), together with
  Definition 2.4 (lines 355–357): `Papers.arxiv_2507_08777.IsDistThreeCoverWitness`,
  `Papers.arxiv_2507_08777.IsDistThreeCoverWitness.nonempty` (line 396),
  `colon_singleton_squarefreeMonomial_eq_idealOfVars_iff_isDistThreeCoverWitness`,
  `isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_of_neighborSet_nonempty`,
  `isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_witness_of_three_le_ediam`,
  `isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_of_three_le_ediam`,
  `isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_witness_of_three_le_diam`,
  `isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_of_three_le_diam`.

## Formalization Notes

None for `\label{thm_diam_3}` under Definition 2.4 (line 356), which defines $\mathrm{diam}(G)$
for connected simple graphs (so $\mathrm{diam}(G) \ge 3$ excludes isolated vertices):
`\label{thm_diam_3}` holds as stated for all finite connected simple graphs with
$\mathrm{diam}(G) \ge 3$ (and $\mathrm{ediam}(G) \ge 3$). More generally, the characterization
extends to all finite simple graphs without isolated vertices
(`isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_of_neighborSet_nonempty`), while its
sufficiency direction
(`isAssociatedPrime_closedNeighborhoodIdeal_sq_of_isDistThreeCoverWitness`) holds without any
isolate-free or connectedness assumption; on disconnected graphs with isolated vertices such as
$\overline{K_2}$ (`⊥ : SimpleGraph (Fin 2)`), $\mathrm{ediam}(\overline{K_2}) = \infty \ge 3$ and
$\mathfrak{m} \in \mathrm{Ass}(S / NI(\overline{K_2})^2)$, whereas condition (iii) requires
neighbors $j_1, j_2 \in N_G(j)$
(`Papers.arxiv_2507_08777.not_exists_isDistThreeCoverWitness_bot_fin_two`).
-/

public section

namespace Papers.arxiv_2507_08777

open SimpleGraph
open scoped Hypergraph

/-! ### 1. Distance-At-Least-`3` Closed-Neighborhood Hypergraph -/

section DistThreeHypergraph

variable {V : Type*}

/-- The distance-at-least-`3` closed-neighborhood hypergraph associated to a simple graph `G`:
its vertex set is `Set.univ`, and its hyperedges are the unions
`G.closedNeighborSet i ∪ G.closedNeighborSet j` over all pairs `i, j : V` satisfying
`(3 : ℕ∞) ≤ G.edist i j`. -/
def distThreeHypergraph (G : SimpleGraph V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {e : Set V | ∃ i j : V, (3 : ℕ∞) ≤ G.edist i j ∧
    e = G.closedNeighborSet i ∪ G.closedNeighborSet j}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Definitional formula for `Papers.arxiv_2507_08777.distThreeHypergraph`. -/
lemma distThreeHypergraph_def (G : SimpleGraph V) :
    distThreeHypergraph G =
      { vertexSet := Set.univ
        edgeSet := {e : Set V | ∃ i j : V, (3 : ℕ∞) ≤ G.edist i j ∧
          e = G.closedNeighborSet i ∪ G.closedNeighborSet j}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by
  unfold distThreeHypergraph
  rfl

/-- The vertex set of `distThreeHypergraph G` is `Set.univ`. -/
@[scoped simp]
theorem distThreeHypergraph_vertexSet (G : SimpleGraph V) :
    V(distThreeHypergraph G) = Set.univ := by
  rw [distThreeHypergraph_def]

/-- Explicit description of the hyperedge set `E(distThreeHypergraph G)`. -/
theorem distThreeHypergraph_edgeSet (G : SimpleGraph V) :
    E(distThreeHypergraph G) =
      {e : Set V | ∃ i j : V, (3 : ℕ∞) ≤ G.edist i j ∧
        e = G.closedNeighborSet i ∪ G.closedNeighborSet j} := by
  rw [distThreeHypergraph_def]

/-- Membership characterization for `E(distThreeHypergraph G)` in terms of `3 ≤ G.edist i j`. -/
@[scoped simp]
theorem mem_distThreeHypergraph_edgeSet_iff {G : SimpleGraph V} {e : Set V} :
    e ∈ E(distThreeHypergraph G) ↔
      ∃ i j : V, (3 : ℕ∞) ≤ G.edist i j ∧
        e = G.closedNeighborSet i ∪ G.closedNeighborSet j := Iff.rfl

/-- Membership characterization for `E(distThreeHypergraph G)` via disjointness of closed
neighborhoods `Disjoint (G.closedNeighborSet i) (G.closedNeighborSet j)`. -/
theorem mem_distThreeHypergraph_edgeSet_iff_disjoint {G : SimpleGraph V} {e : Set V} :
    e ∈ E(distThreeHypergraph G) ↔
      ∃ i j : V, Disjoint (G.closedNeighborSet i) (G.closedNeighborSet j) ∧
        e = G.closedNeighborSet i ∪ G.closedNeighborSet j := by
  rw [mem_distThreeHypergraph_edgeSet_iff]
  exact exists_congr fun i ↦ exists_congr fun j ↦
    and_congr_left' three_le_edist_iff_disjoint_closedNeighborSet

/-- For any vertices `i, j : V` with `(3 : ℕ∞) ≤ G.edist i j`, the union of their closed
neighborhoods is a hyperedge of `distThreeHypergraph G`. -/
theorem closedNeighborSet_union_mem_distThreeHypergraph_edgeSet_of_three_le_edist
    {G : SimpleGraph V} {i j : V} (h : (3 : ℕ∞) ≤ G.edist i j) :
    G.closedNeighborSet i ∪ G.closedNeighborSet j ∈ E(distThreeHypergraph G) :=
  mem_distThreeHypergraph_edgeSet_iff.mpr ⟨i, j, h, rfl⟩

/-- For any vertices `i, j : V` with disjoint closed neighborhoods, the union of their closed
neighborhoods is a hyperedge of `distThreeHypergraph G`. -/
theorem closedNeighborSet_union_mem_distThreeHypergraph_edgeSet_of_disjoint
    {G : SimpleGraph V} {i j : V}
    (h : Disjoint (G.closedNeighborSet i) (G.closedNeighborSet j)) :
    G.closedNeighborSet i ∪ G.closedNeighborSet j ∈ E(distThreeHypergraph G) :=
  mem_distThreeHypergraph_edgeSet_iff_disjoint.mpr ⟨i, j, h, rfl⟩

/-- Every hyperedge of `distThreeHypergraph G` is nonempty. -/
theorem hasNonemptyEdges_distThreeHypergraph (G : SimpleGraph V) :
    (distThreeHypergraph G).HasNonemptyEdges := by
  rw [Hypergraph.hasNonemptyEdges_def]
  rintro _ ⟨i, _, -, rfl⟩
  exact ⟨i, Or.inl (G.self_mem_closedNeighborSet i)⟩

/-- The hyperedge set `E(distThreeHypergraph G)` is nonempty if and only if `(3 : ℕ∞) ≤ G.ediam`. -/
theorem distThreeHypergraph_edgeSet_nonempty_iff {G : SimpleGraph V} :
    E(distThreeHypergraph G).Nonempty ↔ (3 : ℕ∞) ≤ G.ediam := by
  constructor
  · rintro ⟨_, i, j, hij, rfl⟩
    exact hij.trans edist_le_ediam
  · intro hd
    by_contra hemp
    have hle : G.ediam ≤ 2 := by
      rw [ediam_le_two_iff_not_disjoint_closedNeighborSet]
      intro i j
      rw [← Set.not_disjoint_iff_nonempty_inter]
      intro hdisj
      exact hemp ⟨_, closedNeighborSet_union_mem_distThreeHypergraph_edgeSet_of_disjoint hdisj⟩
    exact not_le_of_gt (lt_of_lt_of_le (by norm_num : (2 : ℕ∞) < 3) hd) hle

/-- The hyperedge set `E(distThreeHypergraph G)` is empty if and only if `G.ediam ≤ 2`. -/
theorem distThreeHypergraph_edgeSet_eq_empty_iff {G : SimpleGraph V} :
    E(distThreeHypergraph G) = ∅ ↔ G.ediam ≤ 2 := by
  rw [← Set.not_nonempty_iff_eq_empty, distThreeHypergraph_edgeSet_nonempty_iff, not_le]
  have h3 : (3 : ℕ∞) = (2 : ℕ) + 1 := rfl
  rw [h3, ENat.lt_natCast_add_one_iff, Nat.cast_ofNat]

end DistThreeHypergraph

/-! ### 2. Hypergraph Vertex-Cover Witness Predicate and Closed-Neighborhood Equivalence -/

section CoverWitness

variable {V : Type*}

/-- A subset `C : Set V` is a **distance-at-least-`3` hypergraph cover witness** for `G` if:
1. `C` is a vertex cover of `distThreeHypergraph G`;
2. for every `i ∈ C`, some hyperedge `e ∈ E(distThreeHypergraph G)` satisfies `C ∩ e = {i}`;
3. for every `j ∈ Cᶜ`, there exist neighbors `j₁, j₂ ∈ G.neighborSet j` whose closed neighborhoods
   lie in `Cᶜ`, at distance `2` in `G` and extended distance at least `3` in `G.deleteVertex j`. -/
def IsDistThreeCoverWitness (G : SimpleGraph V) (C : Set V) : Prop :=
  (distThreeHypergraph G).IsVertexCover C ∧
    (∀ i ∈ C, ∃ e ∈ E(distThreeHypergraph G), C ∩ e = {i}) ∧
    (∀ j ∈ Cᶜ, ∃ (j₁ j₂ : V) (hj₁ : j₁ ∈ G.neighborSet j) (hj₂ : j₂ ∈ G.neighborSet j),
      G.closedNeighborSet j₁ ⊆ Cᶜ ∧ G.closedNeighborSet j₂ ⊆ Cᶜ ∧
      G.edist j₁ j₂ = 2 ∧
      (3 : ℕ∞) ≤ (G.deleteVertex j).edist
        ⟨j₁, (G.ne_of_adj hj₁).symm⟩ ⟨j₂, (G.ne_of_adj hj₂).symm⟩)

/-- Definitional unfolding of `Papers.arxiv_2507_08777.IsDistThreeCoverWitness`. -/
lemma isDistThreeCoverWitness_def (G : SimpleGraph V) (C : Set V) :
    IsDistThreeCoverWitness G C ↔
      (distThreeHypergraph G).IsVertexCover C ∧
        (∀ i ∈ C, ∃ e ∈ E(distThreeHypergraph G), C ∩ e = {i}) ∧
        (∀ j ∈ Cᶜ, ∃ (j₁ j₂ : V) (hj₁ : j₁ ∈ G.neighborSet j) (hj₂ : j₂ ∈ G.neighborSet j),
          G.closedNeighborSet j₁ ⊆ Cᶜ ∧ G.closedNeighborSet j₂ ⊆ Cᶜ ∧
          G.edist j₁ j₂ = 2 ∧
          (3 : ℕ∞) ≤ (G.deleteVertex j).edist
            ⟨j₁, (G.ne_of_adj hj₁).symm⟩ ⟨j₂, (G.ne_of_adj hj₂).symm⟩) :=
  Iff.rfl

/-- Every distance-at-least-`3` cover witness `C` is a vertex cover of `distThreeHypergraph G`. -/
theorem IsDistThreeCoverWitness.isVertexCover {G : SimpleGraph V} {C : Set V}
    (h : IsDistThreeCoverWitness G C) : (distThreeHypergraph G).IsVertexCover C :=
  h.1

/-- For every `i ∈ C` in a cover witness `C`, some hyperedge `e ∈ E(distThreeHypergraph G)` meets
`C` in `{i}`. -/
theorem IsDistThreeCoverWitness.exists_edge_inter_eq_singleton {G : SimpleGraph V} {C : Set V}
    (h : IsDistThreeCoverWitness G C) {i : V} (hi : i ∈ C) :
    ∃ e ∈ E(distThreeHypergraph G), C ∩ e = {i} :=
  h.2.1 i hi

/-- For every `j ∈ Cᶜ` outside a cover witness `C`, there exist neighbors `j₁, j₂ ∈ G.neighborSet j`
with `N_G[j₁], N_G[j₂] ⊆ Cᶜ`, `G.edist j₁ j₂ = 2`, and extended distance at least `3` in
`G.deleteVertex j`. -/
theorem IsDistThreeCoverWitness.exists_neighbors_of_mem_compl {G : SimpleGraph V} {C : Set V}
    (h : IsDistThreeCoverWitness G C) {j : V} (hj : j ∈ Cᶜ) :
    ∃ (j₁ j₂ : V) (hj₁ : j₁ ∈ G.neighborSet j) (hj₂ : j₂ ∈ G.neighborSet j),
      G.closedNeighborSet j₁ ⊆ Cᶜ ∧ G.closedNeighborSet j₂ ⊆ Cᶜ ∧
      G.edist j₁ j₂ = 2 ∧
      (3 : ℕ∞) ≤ (G.deleteVertex j).edist
        ⟨j₁, (G.ne_of_adj hj₁).symm⟩ ⟨j₂, (G.ne_of_adj hj₂).symm⟩ :=
  h.2.2 j hj

/-- When `(3 : ℕ∞) ≤ G.ediam`, every cover witness `C` satisfying `IsDistThreeCoverWitness G C` is
nonempty. -/
theorem IsDistThreeCoverWitness.nonempty {G : SimpleGraph V} {C : Set V}
    (h : IsDistThreeCoverWitness G C) (hd : (3 : ℕ∞) ≤ G.ediam) : C.Nonempty := by
  obtain ⟨e, he⟩ := distThreeHypergraph_edgeSet_nonempty_iff.mpr hd
  exact (Hypergraph.isVertexCover_iff.mp h.isVertexCover e he).mono Set.inter_subset_right

/-- Every non-isolated vertex `v ∈ C` of a cover witness `C` has at least one neighbor in `Cᶜ`. -/
theorem IsDistThreeCoverWitness.exists_adj_mem_compl {G : SimpleGraph V} {C : Set V}
    (h : IsDistThreeCoverWitness G C) {v : V} (hv : v ∈ C)
    (hnbhd : (G.neighborSet v).Nonempty) : ∃ u ∈ Cᶜ, G.Adj v u := by
  obtain ⟨e, he, hCe⟩ := h.exists_edge_inter_eq_singleton hv
  obtain ⟨i, j, -, rfl⟩ := mem_distThreeHypergraph_edgeSet_iff.mp he
  have hve : v ∈ G.closedNeighborSet i ∪ G.closedNeighborSet j :=
    (hCe ▸ Set.mem_singleton v).2
  have hnotC : ∀ {u : V}, u ∈ G.closedNeighborSet i ∪ G.closedNeighborSet j → u ≠ v → u ∈ Cᶜ :=
    fun {u} hue huv huC ↦ huv (Set.mem_singleton_iff.mp (hCe ▸ ⟨huC, hue⟩))
  rcases hve with hvi | hvj
  · rcases (G.mem_closedNeighborSet i v).mp hvi with rfl | hadj
    · obtain ⟨u, hu⟩ := hnbhd
      exact ⟨u, hnotC (Or.inl (G.neighborSet_subset_closedNeighborSet v hu)) (G.ne_of_adj hu).symm,
        hu⟩
    · exact ⟨i, hnotC (Or.inl (G.self_mem_closedNeighborSet i)) (G.ne_of_adj hadj), hadj.symm⟩
  · rcases (G.mem_closedNeighborSet j v).mp hvj with rfl | hadj
    · obtain ⟨u, hu⟩ := hnbhd
      exact ⟨u, hnotC (Or.inr (G.neighborSet_subset_closedNeighborSet v hu)) (G.ne_of_adj hu).symm,
        hu⟩
    · exact ⟨j, hnotC (Or.inr (G.self_mem_closedNeighborSet j)) (G.ne_of_adj hadj), hadj.symm⟩

/-- For every `j ∈ Cᶜ` outside a cover witness `C`, there exist `j₁, j₂ ≠ j` with
`G.closedNeighborSet j₁ ∩ G.closedNeighborSet j₂ = {j}` and both closed neighborhoods contained in
`Cᶜ`. -/
theorem IsDistThreeCoverWitness.exists_inter_closedNeighborSet_eq_singleton {G : SimpleGraph V}
    {C : Set V} (h : IsDistThreeCoverWitness G C) {j : V} (hj : j ∈ Cᶜ) :
    ∃ j₁ j₂ : V, j₁ ≠ j ∧ j₂ ≠ j ∧
      G.closedNeighborSet j₁ ∩ G.closedNeighborSet j₂ = {j} ∧
      G.closedNeighborSet j₁ ⊆ Cᶜ ∧ G.closedNeighborSet j₂ ⊆ Cᶜ := by
  obtain ⟨j₁, j₂, hj₁, hj₂, hsub₁, hsub₂, hedist, hdel⟩ := h.exists_neighbors_of_mem_compl hj
  exact ⟨j₁, j₂, (G.ne_of_adj hj₁).symm, (G.ne_of_adj hj₂).symm,
    (inter_closedNeighborSet_eq_singleton_iff
      (G.ne_of_adj hj₁).symm (G.ne_of_adj hj₂).symm).mpr ⟨hj₁, hj₂, hedist, hdel⟩,
    hsub₁, hsub₂⟩

/-- If `G.closedNeighborSet j₁ ∩ G.closedNeighborSet j₂ = {j}` and `j` has at least one neighbor in
`G`, then `j₁ ≠ j` and `j₂ ≠ j`. -/
theorem ne_of_inter_closedNeighborSet_eq_singleton {G : SimpleGraph V} {j₁ j₂ j : V}
    (heq : G.closedNeighborSet j₁ ∩ G.closedNeighborSet j₂ = {j})
    (hnbhd : (G.neighborSet j).Nonempty) : j₁ ≠ j ∧ j₂ ≠ j := by
  have haux : ∀ {a b : V}, G.closedNeighborSet a ∩ G.closedNeighborSet b = {j} → a ≠ j := by
    rintro a b hab rfl
    have hja : a ∈ G.closedNeighborSet a ∩ G.closedNeighborSet b := hab ▸ Set.mem_singleton a
    have hba : b = a := by
      rcases (G.mem_closedNeighborSet b a).mp hja.2 with rfl | hadj
      · rfl
      · have hb_mem : b ∈ G.closedNeighborSet a ∩ G.closedNeighborSet b :=
          ⟨(G.mem_closedNeighborSet a b).mpr (Or.inr hadj.symm), G.self_mem_closedNeighborSet b⟩
        exact Set.mem_singleton_iff.mp (hab ▸ hb_mem)
    rw [hba] at hab
    obtain ⟨w, hw⟩ := hnbhd
    have hw_mem : w ∈ G.closedNeighborSet a ∩ G.closedNeighborSet a :=
      ⟨G.neighborSet_subset_closedNeighborSet a hw, G.neighborSet_subset_closedNeighborSet a hw⟩
    exact (G.ne_of_adj hw).symm (Set.mem_singleton_iff.mp (hab ▸ hw_mem))
  exact ⟨haux heq, haux (Set.inter_comm _ _ ▸ heq)⟩

/-- When `(G.neighborSet j).Nonempty`, the deleted-vertex distance condition at `j` relative to a
subset `S : Set V` is equivalent to the closed-neighborhood intersection identity
`G.closedNeighborSet j₁ ∩ G.closedNeighborSet j₂ = {j}` with `N_G[j₁], N_G[j₂] ⊆ S`. -/
theorem exists_neighborSet_edist_iff_inter_closedNeighborSet_eq_singleton {G : SimpleGraph V}
    {S : Set V} {j : V} (hnbhd : (G.neighborSet j).Nonempty) :
    (∃ (j₁ j₂ : V) (hj₁ : j₁ ∈ G.neighborSet j) (hj₂ : j₂ ∈ G.neighborSet j),
      G.closedNeighborSet j₁ ⊆ S ∧ G.closedNeighborSet j₂ ⊆ S ∧
      G.edist j₁ j₂ = 2 ∧
      (3 : ℕ∞) ≤ (G.deleteVertex j).edist
        ⟨j₁, (G.ne_of_adj hj₁).symm⟩ ⟨j₂, (G.ne_of_adj hj₂).symm⟩) ↔
      ∃ j₁ j₂ : V, G.closedNeighborSet j₁ ∩ G.closedNeighborSet j₂ = {j} ∧
        G.closedNeighborSet j₁ ⊆ S ∧ G.closedNeighborSet j₂ ⊆ S := by
  constructor
  · rintro ⟨j₁, j₂, hj₁, hj₂, hsub₁, hsub₂, hedist, hdel⟩
    exact ⟨j₁, j₂, (inter_closedNeighborSet_eq_singleton_iff
      (G.ne_of_adj hj₁).symm (G.ne_of_adj hj₂).symm).mpr ⟨hj₁, hj₂, hedist, hdel⟩, hsub₁, hsub₂⟩
  · rintro ⟨j₁, j₂, heq, hsub₁, hsub₂⟩
    obtain ⟨hne₁, hne₂⟩ := ne_of_inter_closedNeighborSet_eq_singleton heq hnbhd
    obtain ⟨hadj₁, hadj₂, hedist, hdel⟩ :=
      (inter_closedNeighborSet_eq_singleton_iff hne₁ hne₂).mp heq
    exact ⟨j₁, j₂, hadj₁, hadj₂, hsub₁, hsub₂, hedist, hdel⟩

/-- When every vertex `j ∈ Cᶜ` is non-isolated in `G`, `IsDistThreeCoverWitness G C` is equivalent
to `C` covering `distThreeHypergraph G`, every `i ∈ C` having a critical hyperedge `C ∩ e = {i}`,
and every `j ∈ Cᶜ` being realized as `N_G[j₁] ∩ N_G[j₂] = {j}` with `N_G[j₁], N_G[j₂] ⊆ Cᶜ`. -/
theorem isDistThreeCoverWitness_iff_inter_closedNeighborSet {G : SimpleGraph V} {C : Set V}
    (hnbhd : ∀ j ∈ Cᶜ, (G.neighborSet j).Nonempty) :
    IsDistThreeCoverWitness G C ↔
      (distThreeHypergraph G).IsVertexCover C ∧
        (∀ i ∈ C, ∃ e ∈ E(distThreeHypergraph G), C ∩ e = {i}) ∧
        (∀ j ∈ Cᶜ, ∃ j₁ j₂ : V,
          G.closedNeighborSet j₁ ∩ G.closedNeighborSet j₂ = {j} ∧
          G.closedNeighborSet j₁ ⊆ Cᶜ ∧ G.closedNeighborSet j₂ ⊆ Cᶜ) := by
  rw [isDistThreeCoverWitness_def]
  exact and_congr_right' (and_congr_right' (forall₂_congr fun j hj ↦
    exists_neighborSet_edist_iff_inter_closedNeighborSet_eq_singleton (hnbhd j hj)))

end CoverWitness

/-! ### 3. Squarefree Monomial Colon Equivalence -/

section ColonEquivalence

variable {V R : Type*} [CommSemiring R] [Nontrivial R] [Finite V]

/-- **Sufficiency of a hypergraph cover witness for the squarefree monomial colon identity.**
Over any nontrivial commutative semiring `R` and finite vertex type `V` (without any isolate-free
hypothesis), if `(U : Set V)ᶜ` satisfies `IsDistThreeCoverWitness G (U : Set V)ᶜ`, then
`(G.closedNeighborhoodIdeal R ^ 2).colon {squarefreeMonomial R U} = MvPolynomial.idealOfVars V R`.
-/
theorem colon_singleton_squarefreeMonomial_eq_idealOfVars_of_isDistThreeCoverWitness
    {G : SimpleGraph V} {U : Finset V} (hC : IsDistThreeCoverWitness G (U : Set V)ᶜ) :
    (G.closedNeighborhoodIdeal R ^ 2).colon
        ({MvPolynomial.squarefreeMonomial R U} : Set (MvPolynomial V R)) =
      MvPolynomial.idealOfVars V R := by
  rw [colon_singleton_squarefreeMonomial_eq_idealOfVars_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro u v hdisj hsub
    have he : G.closedNeighborSet u ∪ G.closedNeighborSet v ∈ E(distThreeHypergraph G) :=
      closedNeighborSet_union_mem_distThreeHypergraph_edgeSet_of_disjoint hdisj
    obtain ⟨w, hwe, hwC⟩ := Hypergraph.isVertexCover_iff.mp hC.isVertexCover _ he
    exact hwC (hsub hwe)
  · intro j hj
    have hjC : j ∈ ((U : Set V)ᶜ)ᶜ := by simp [hj]
    obtain ⟨j₁, j₂, -, -, heq, hsub₁, hsub₂⟩ :=
      hC.exists_inter_closedNeighborSet_eq_singleton hjC
    rw [compl_compl] at hsub₁ hsub₂
    exact ⟨j₁, j₂, heq, Set.union_subset hsub₁ hsub₂⟩
  · intro i hi
    have hiC : i ∈ (U : Set V)ᶜ := by simpa using hi
    obtain ⟨e, he, hCe⟩ := hC.exists_edge_inter_eq_singleton hiC
    obtain ⟨u, v, hdisj, rfl⟩ := mem_distThreeHypergraph_edgeSet_iff_disjoint.mp he
    refine ⟨u, v, hdisj, fun w hw ↦ ?_⟩
    by_cases hwU : w ∈ (U : Set V)
    · exact Set.mem_insert_of_mem i hwU
    · have hwi : w = i := Set.mem_singleton_iff.mp (hCe ▸ ⟨hwU, hw⟩)
      exact hwi ▸ Set.mem_insert i (U : Set V)

/-- **Squarefree monomial colon equivalence with `IsDistThreeCoverWitness`.**
Over any nontrivial commutative semiring `R` and finite isolate-free simple graph `G`, for every
`U : Finset V`,
`(G.closedNeighborhoodIdeal R ^ 2).colon {squarefreeMonomial R U} = MvPolynomial.idealOfVars V R`
holds if and only if `IsDistThreeCoverWitness G (U : Set V)ᶜ`. -/
theorem colon_singleton_squarefreeMonomial_eq_idealOfVars_iff_isDistThreeCoverWitness
    {G : SimpleGraph V} {U : Finset V} (hiso : ∀ v : V, (G.neighborSet v).Nonempty) :
    (G.closedNeighborhoodIdeal R ^ 2).colon
        ({MvPolynomial.squarefreeMonomial R U} : Set (MvPolynomial V R)) =
      MvPolynomial.idealOfVars V R ↔
      IsDistThreeCoverWitness G (U : Set V)ᶜ := by
  refine ⟨fun hcol ↦ ?_,
    colon_singleton_squarefreeMonomial_eq_idealOfVars_of_isDistThreeCoverWitness⟩
  obtain ⟨h1, h2, h3⟩ := colon_singleton_squarefreeMonomial_eq_idealOfVars_iff.mp hcol
  rw [isDistThreeCoverWitness_iff_inter_closedNeighborSet fun j _ ↦ hiso j]
  have hcov : (distThreeHypergraph G).IsVertexCover (U : Set V)ᶜ := by
    rw [Hypergraph.isVertexCover_iff]
    intro e he
    obtain ⟨u, v, hdisj, rfl⟩ := mem_distThreeHypergraph_edgeSet_iff_disjoint.mp he
    obtain ⟨w, hwe, hwU⟩ := Set.not_subset.mp (h1 u v hdisj)
    exact ⟨w, hwe, hwU⟩
  refine ⟨hcov, fun i hiC ↦ ?_, fun j hjC ↦ ?_⟩
  · have hiU : i ∉ U := by simpa using hiC
    obtain ⟨u, v, hdisj, hsub⟩ := h3 i hiU
    let e : Set V := G.closedNeighborSet u ∪ G.closedNeighborSet v
    have he : e ∈ E(distThreeHypergraph G) :=
      closedNeighborSet_union_mem_distThreeHypergraph_edgeSet_of_disjoint hdisj
    refine ⟨e, he, Set.Subset.antisymm ?_ ?_⟩
    · rintro w ⟨hwC, hwe⟩
      rcases Set.mem_insert_iff.mp (hsub hwe) with rfl | hwU
      · exact Set.mem_singleton w
      · exact (hwC hwU).elim
    · obtain ⟨w, hwe, hwC⟩ := Hypergraph.isVertexCover_iff.mp hcov e he
      rcases Set.mem_insert_iff.mp (hsub hwe) with rfl | hwU
      · exact Set.singleton_subset_iff.mpr ⟨hwC, hwe⟩
      · exact (hwC hwU).elim
  · have hjU : j ∈ U := by simpa using hjC
    obtain ⟨j₁, j₂, heq, hsub⟩ := h2 j hjU
    rw [compl_compl]
    exact ⟨j₁, j₂, heq, (Set.union_subset_iff.mp hsub).1, (Set.union_subset_iff.mp hsub).2⟩

end ColonEquivalence

/-! ### 4. Associated-Prime Hypergraph Characterizations -/

section AssociatedPrimesCharacterization

private lemma three_le_ediam_of_three_le_diam {V : Type*} {G : SimpleGraph V}
    (hd : 3 ≤ G.diam) : (3 : ℕ∞) ≤ G.ediam := by
  have hne : G.diam ≠ 0 := by omega
  have htop : G.ediam ≠ ⊤ := G.ediam_ne_top_of_diam_ne_zero hne
  rw [← G.natCast_diam_eq_ediam_iff.mpr htop]
  exact Nat.cast_le.mpr hd

private lemma neighborSet_nonempty_of_connected_of_three_le_ediam {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hd : (3 : ℕ∞) ≤ G.ediam) (v : V) :
    (G.neighborSet v).Nonempty := by
  have hne0 : G.ediam ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℕ∞) < 3) hd)
  have : Nontrivial V := G.nontrivial_of_ediam_ne_zero hne0
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact (hw rfl).elim
  | cons hadj _ => exact ⟨_, hadj⟩

variable {V k : Type*} [Field k] [Finite V]

/-- **Sufficiency of a hypergraph cover witness for `idealOfVars` to be an associated prime.**
Over any field `k` and finite vertex type `V`, if `G` admits a subset `C : Set V` satisfying
`IsDistThreeCoverWitness G C`, then `MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2`. -/
theorem isAssociatedPrime_closedNeighborhoodIdeal_sq_of_isDistThreeCoverWitness
    {G : SimpleGraph V} {C : Set V} (hC : IsDistThreeCoverWitness G C) :
    MvPolynomial.idealOfVars V k ∈
      associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2) := by
  rw [(G.isSquarefreeMonomialIdeal_closedNeighborhoodIdeal k).isAssociatedPrime_idealOfVars_sq_iff]
  refine ⟨(Cᶜ).toFinite.toFinset, ?_⟩
  apply colon_singleton_squarefreeMonomial_eq_idealOfVars_of_isDistThreeCoverWitness
  simpa using hC

/-- **Isolate-free hypergraph characterization (`IsDistThreeCoverWitness` form).**
Over any field `k` and finite simple graph `G` without isolated vertices,
`MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2` if and only if there exists `C : Set V`
satisfying `IsDistThreeCoverWitness G C`. -/
theorem isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_isDistThreeCoverWitness
    {G : SimpleGraph V} (hiso : ∀ v : V, (G.neighborSet v).Nonempty) :
    MvPolynomial.idealOfVars V k ∈
        associatedPrimes (MvPolynomial V k)
          (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2) ↔
      ∃ C : Set V, IsDistThreeCoverWitness G C := by
  refine ⟨fun hass ↦ ?_,
    fun ⟨_, hC⟩ ↦ isAssociatedPrime_closedNeighborhoodIdeal_sq_of_isDistThreeCoverWitness hC⟩
  obtain ⟨U, hcol⟩ :=
    (G.isSquarefreeMonomialIdeal_closedNeighborhoodIdeal k).isAssociatedPrime_idealOfVars_sq_iff.mp
      hass
  exact ⟨(U : Set V)ᶜ,
    (colon_singleton_squarefreeMonomial_eq_idealOfVars_iff_isDistThreeCoverWitness hiso).mp hcol⟩

/-- **Isolate-free hypergraph characterization (explicit three-clause form).**
Over any field `k` and finite simple graph `G` without isolated vertices,
`MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2` if and only if there exists a subset
`C : Set V` covering `distThreeHypergraph G` whose vertices in `C` admit critical hyperedges and
whose complement vertices `j ∈ Cᶜ` admit neighbors `j₁, j₂ ∈ G.neighborSet j` with
`N_G[j₁], N_G[j₂] ⊆ Cᶜ`, `G.edist j₁ j₂ = 2`, and extended distance at least `3` in
`G.deleteVertex j`. -/
theorem isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_of_neighborSet_nonempty
    {G : SimpleGraph V} (hiso : ∀ v : V, (G.neighborSet v).Nonempty) :
    MvPolynomial.idealOfVars V k ∈
        associatedPrimes (MvPolynomial V k)
          (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2) ↔
      ∃ C : Set V,
        (distThreeHypergraph G).IsVertexCover C ∧
        (∀ i ∈ C, ∃ e ∈ E(distThreeHypergraph G), C ∩ e = {i}) ∧
        (∀ j ∈ Cᶜ, ∃ (j₁ j₂ : V) (hj₁ : j₁ ∈ G.neighborSet j) (hj₂ : j₂ ∈ G.neighborSet j),
          G.closedNeighborSet j₁ ⊆ Cᶜ ∧ G.closedNeighborSet j₂ ⊆ Cᶜ ∧
          G.edist j₁ j₂ = 2 ∧
          (3 : ℕ∞) ≤ (G.deleteVertex j).edist
            ⟨j₁, (G.ne_of_adj hj₁).symm⟩ ⟨j₂, (G.ne_of_adj hj₂).symm⟩) := by
  rw [isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_isDistThreeCoverWitness hiso]
  exact exists_congr fun C ↦ isDistThreeCoverWitness_def G C

/-- **Hypergraph characterization for connected graphs of extended diameter `≥ 3` (`Witness`
form).** Over any field `k` and finite connected simple graph `G` with `(3 : ℕ∞) ≤ G.ediam`,
`MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2` if and only if there exists `C : Set V`
satisfying `IsDistThreeCoverWitness G C`. -/
theorem isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_witness_of_three_le_ediam
    {G : SimpleGraph V} (hconn : G.Connected) (hd : (3 : ℕ∞) ≤ G.ediam) :
    MvPolynomial.idealOfVars V k ∈
        associatedPrimes (MvPolynomial V k)
          (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2) ↔
      ∃ C : Set V, IsDistThreeCoverWitness G C :=
  isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_isDistThreeCoverWitness
    (neighborSet_nonempty_of_connected_of_three_le_ediam hconn hd)

/-- **Hypergraph characterization for connected graphs of extended diameter `≥ 3`.**
Over any field `k` and finite connected simple graph `G` with `(3 : ℕ∞) ≤ G.ediam`,
`MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2` if and only if there exists `C : Set V`
satisfying the three conditions on `distThreeHypergraph G` and `G.deleteVertex`. -/
theorem isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_of_three_le_ediam
    {G : SimpleGraph V} (hconn : G.Connected) (hd : (3 : ℕ∞) ≤ G.ediam) :
    MvPolynomial.idealOfVars V k ∈
        associatedPrimes (MvPolynomial V k)
          (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2) ↔
      ∃ C : Set V,
        (distThreeHypergraph G).IsVertexCover C ∧
        (∀ i ∈ C, ∃ e ∈ E(distThreeHypergraph G), C ∩ e = {i}) ∧
        (∀ j ∈ Cᶜ, ∃ (j₁ j₂ : V) (hj₁ : j₁ ∈ G.neighborSet j) (hj₂ : j₂ ∈ G.neighborSet j),
          G.closedNeighborSet j₁ ⊆ Cᶜ ∧ G.closedNeighborSet j₂ ⊆ Cᶜ ∧
          G.edist j₁ j₂ = 2 ∧
          (3 : ℕ∞) ≤ (G.deleteVertex j).edist
            ⟨j₁, (G.ne_of_adj hj₁).symm⟩ ⟨j₂, (G.ne_of_adj hj₂).symm⟩) :=
  isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_of_neighborSet_nonempty
    (neighborSet_nonempty_of_connected_of_three_le_ediam hconn hd)

/-- **Hypergraph characterization for connected graphs of diameter `≥ 3` (`Witness` form).**
Over any field `k` and finite connected simple graph `G` with `3 ≤ G.diam`,
`MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2` if and only if there exists `C : Set V`
satisfying `IsDistThreeCoverWitness G C`. -/
theorem isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_witness_of_three_le_diam
    {G : SimpleGraph V} (hconn : G.Connected) (hd : 3 ≤ G.diam) :
    MvPolynomial.idealOfVars V k ∈
        associatedPrimes (MvPolynomial V k)
          (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2) ↔
      ∃ C : Set V, IsDistThreeCoverWitness G C :=
  isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_witness_of_three_le_ediam hconn
    (three_le_ediam_of_three_le_diam hd)

/-- **Hypergraph characterization for connected graphs of diameter `≥ 3`.**
Over any field `k` and finite connected simple graph `G` with `3 ≤ G.diam`,
`MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2` if and only if there exists `C : Set V`
satisfying:
1. `C` is a vertex cover of `distThreeHypergraph G`;
2. for every `i ∈ C`, some `e ∈ E(distThreeHypergraph G)` satisfies `C ∩ e = {i}`;
3. for every `j ∈ Cᶜ`, there exist `j₁, j₂ ∈ G.neighborSet j` with `N_G[j₁], N_G[j₂] ⊆ Cᶜ`,
   `G.edist j₁ j₂ = 2`, and extended distance at least `3` in `G.deleteVertex j`. -/
theorem isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_of_three_le_diam
    {G : SimpleGraph V} (hconn : G.Connected) (hd : 3 ≤ G.diam) :
    MvPolynomial.idealOfVars V k ∈
        associatedPrimes (MvPolynomial V k)
          (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2) ↔
      ∃ C : Set V,
        (distThreeHypergraph G).IsVertexCover C ∧
        (∀ i ∈ C, ∃ e ∈ E(distThreeHypergraph G), C ∩ e = {i}) ∧
        (∀ j ∈ Cᶜ, ∃ (j₁ j₂ : V) (hj₁ : j₁ ∈ G.neighborSet j) (hj₂ : j₂ ∈ G.neighborSet j),
          G.closedNeighborSet j₁ ⊆ Cᶜ ∧ G.closedNeighborSet j₂ ⊆ Cᶜ ∧
          G.edist j₁ j₂ = 2 ∧
          (3 : ℕ∞) ≤ (G.deleteVertex j).edist
            ⟨j₁, (G.ne_of_adj hj₁).symm⟩ ⟨j₂, (G.ne_of_adj hj₂).symm⟩) :=
  isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_of_three_le_ediam hconn
    (three_le_ediam_of_three_le_diam hd)

/-- Ideal-level `Ideal.associatedPrimes` bridge for connected graphs with `(3 : ℕ∞) ≤ G.ediam`. -/
theorem mem_associatedPrimes_closedNeighborhoodIdeal_sq_iff_of_three_le_ediam
    {G : SimpleGraph V} (hconn : G.Connected) (hd : (3 : ℕ∞) ≤ G.ediam) :
    MvPolynomial.idealOfVars V k ∈ (G.closedNeighborhoodIdeal k ^ 2).associatedPrimes ↔
      ∃ C : Set V, IsDistThreeCoverWitness G C := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient]
  exact isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_witness_of_three_le_ediam hconn hd

/-- Ideal-level `Ideal.associatedPrimes` bridge for connected graphs with `3 ≤ G.diam`. -/
theorem mem_associatedPrimes_closedNeighborhoodIdeal_sq_iff_of_three_le_diam
    {G : SimpleGraph V} (hconn : G.Connected) (hd : 3 ≤ G.diam) :
    MvPolynomial.idealOfVars V k ∈ (G.closedNeighborhoodIdeal k ^ 2).associatedPrimes ↔
      ∃ C : Set V, IsDistThreeCoverWitness G C := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient]
  exact isAssociatedPrime_closedNeighborhoodIdeal_sq_iff_witness_of_three_le_diam hconn hd

end AssociatedPrimesCharacterization

/-! ### 5. Intended-Domain Benchmark and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Intended-domain inhabitation witness: the `6`-cycle `cycleGraph 6` is connected, has diameter at
least `3`, and has a nonempty distance-at-least-`3` hypergraph edge set. -/
theorem connected_and_three_le_diam_cycleGraph_six :
    (cycleGraph 6).Connected ∧ 3 ≤ (cycleGraph 6).diam ∧
      E(distThreeHypergraph (cycleGraph 6)).Nonempty := by
  have hconn : (cycleGraph 6).Connected := connected_cycleGraph_add_one
  have hdisj : Disjoint ((cycleGraph 6).closedNeighborSet 0)
      ((cycleGraph 6).closedNeighborSet 3) := by
    rw [Set.disjoint_left]
    intro x hx0 hx3
    rw [mem_closedNeighborSet] at hx0 hx3
    revert x hx0 hx3
    decide
  have h3_edist : (3 : ℕ∞) ≤ (cycleGraph 6).edist 0 3 :=
    three_le_edist_iff_disjoint_closedNeighborSet.mpr hdisj
  have h3_ediam : (3 : ℕ∞) ≤ (cycleGraph 6).ediam := h3_edist.trans edist_le_ediam
  have htop : (cycleGraph 6).ediam ≠ ⊤ := (cycleGraph 6).connected_iff_ediam_ne_top.mp hconn
  have h3_diam : 3 ≤ (cycleGraph 6).diam := by
    rw [← Nat.cast_le (α := ℕ∞), (cycleGraph 6).natCast_diam_eq_ediam_iff.mpr htop]
    exact h3_ediam
  exact ⟨hconn, h3_diam, distThreeHypergraph_edgeSet_nonempty_iff.mpr h3_ediam⟩

/-- Hypothesis-sharpness witness on `Fin 2`: the disconnected edgeless graph
`⊥ : SimpleGraph (Fin 2)` ($\overline{K_2}$) admits no `IsDistThreeCoverWitness`, even though its
extended diameter is `⊤ ≥ 3` and `MvPolynomial.idealOfVars (Fin 2) ℚ` is an associated prime of
`MvPolynomial (Fin 2) ℚ ⧸ (⊥ : SimpleGraph (Fin 2)).closedNeighborhoodIdeal ℚ ^ 2`. -/
theorem not_exists_isDistThreeCoverWitness_bot_fin_two :
    ¬ ∃ C : Set (Fin 2), IsDistThreeCoverWitness (⊥ : SimpleGraph (Fin 2)) C := by
  rintro ⟨C, hC⟩
  by_cases hC_univ : C = Set.univ
  · subst hC_univ
    obtain ⟨e, he, hCe⟩ := hC.exists_edge_inter_eq_singleton (Set.mem_univ (0 : Fin 2))
    obtain ⟨u, v, hdisj, rfl⟩ := mem_distThreeHypergraph_edgeSet_iff_disjoint.mp he
    have hne : u ≠ v := fun huv ↦ by
      subst huv
      exact Set.disjoint_left.mp hdisj ((⊥ : SimpleGraph (Fin 2)).self_mem_closedNeighborSet u)
        ((⊥ : SimpleGraph (Fin 2)).self_mem_closedNeighborSet u)
    have he_univ : (⊥ : SimpleGraph (Fin 2)).closedNeighborSet u ∪
        (⊥ : SimpleGraph (Fin 2)).closedNeighborSet v = Set.univ := by
      rw [closedNeighborSet_bot, closedNeighborSet_bot]
      ext x
      fin_cases u <;> fin_cases v
      · exact (hne rfl).elim
      · fin_cases x <;> simp
      · fin_cases x <;> simp
      · exact (hne rfl).elim
    rw [he_univ, Set.univ_inter] at hCe
    have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hCe ▸ Set.mem_univ 1
    simp at h1
  · obtain ⟨j, hjC⟩ := Set.nonempty_compl.mpr hC_univ
    obtain ⟨j₁, _, hj₁, -⟩ := hC.exists_neighbors_of_mem_compl hjC
    exact hj₁

end Witnesses

end Papers.arxiv_2507_08777
