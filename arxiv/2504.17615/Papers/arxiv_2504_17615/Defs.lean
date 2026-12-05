module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Gottesbüren, Nikolai Maas, Dominik
   Rosch, Peter Sanders, Daniel Seemaier, "Linear-Time Multilevel Graph Partitioning via Edge
   Sparsification", arXiv:2504.17615, https://arxiv.org/abs/2504.17615. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Partition.Finpartition
public import PaperLib.Combinatorics.GraphMinor.Contraction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Preliminaries for Linear-Time Multilevel Graph Partitioning

This module formalizes the foundational definitions and contraction invariants from Section 2
(`sec:preliminaries`, `main.tex:236-256`) and Section 4.1 (`sec:coarsening-nodes`,
`main.tex:319-335`) of *Linear-Time Multilevel Graph Partitioning via Edge Sparsification*
(`arXiv:2504.17615`):

## Main definitions

* `WeightedGraph`: an undirected simple graph `G = (V, E)` equipped with strictly positive node
  weights `c : V → ℕ` and edge weights `ω : Sym2 V → ℕ` supported on `G.edgeSet`.
* `nodeWeightSum`, `edgeWeightSum`, `edgeSetFinset`, `edgesBetween`: set-level weight extensions
  and inter-set edge sets.
* `IsKWayPartition`, `maxBlockWeight`, `IsBalanced`, `cutWeight`: balanced `k`-way graph
  partitioning and cut objective.
* `clusterOf`, `clusteringSetoid`, `contractSimpleGraph`, `contractWeightedGraph`,
  `interClusterEdges`, `intraClusterEdges`, `coarseEdgePreimage`, `parallelEdgeCount`: contraction
  of a clustering `𝒞 : Finpartition (Finset.univ : Finset V)` into a coarse graph.
* `NoIsolatedNodes`, `ClustersAdj`, `IsLabelPropagationClustering`, `IsTwoHopClustering`:
  structural properties of size-constrained label propagation and 2-hop clustering.

## Main results

* `contractSimpleGraphIsoQuotient`: canonical graph isomorphism between `contractSimpleGraph G 𝒞`
  and `G.quotientGraph (clusteringSetoid 𝒞)`.
* `totalNodeWeight_contractWeightedGraph`, `totalEdgeWeight_contractWeightedGraph`: exact node
  and inter-cluster edge weight preservation under contraction.
* `card_edgeSetFinset_eq_intra_add_inter`, `card_interClusterEdges_eq_contract_add_parallel`:
  exact edge-count decompositions into intra-cluster, coarse, and merged parallel edges.
* `projectPartition_isKWayPartition`, `projectPartition_isBalanced`, `cutWeight_projectPartition`:
  projecting a coarse `k`-way partition preserves balance and exact cut weight.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2504_17615

universe u

/-! ### Weighted Undirected Graphs and Set Extensions -/

/-- A simple undirected graph `G = (V, E, c, ω)` with strictly positive node weights
`c : V → ℕ_{>0}` and edge weights `ω : E → ℕ_{>0}` (`main.tex:239`), extended by `0` outside
`G.edgeSet`. -/
@[ext]
structure WeightedGraph (V : Type u) where
  /-- Underlying simple undirected graph. -/
  graph : SimpleGraph V
  /-- Positive vertex weights `c : V → ℕ_{>0}`. -/
  nodeWeight : V → ℕ
  /-- Edge weights `ω : Sym2 V → ℕ`, positive on edges and `0` on non-edges. -/
  edgeWeight : Sym2 V → ℕ
  /-- Every vertex has strictly positive weight. -/
  nodeWeight_pos : ∀ v : V, 0 < nodeWeight v
  /-- Every edge has strictly positive weight. -/
  edgeWeight_pos : ∀ e ∈ graph.edgeSet, 0 < edgeWeight e
  /-- Non-edges carry weight `0`. -/
  edgeWeight_eq_zero_of_notMem : ∀ e ∉ graph.edgeSet, edgeWeight e = 0

section WeightSums

variable {V : Type u}

/-- Set extension of node weights: `c(V') := ∑_{v ∈ V'} c(v)` (`main.tex:240`). -/
def nodeWeightSum (c : V → ℕ) (S : Finset V) : ℕ :=
  ∑ v ∈ S, c v

/-- Evaluation of `nodeWeightSum` as a finite sum. -/
theorem nodeWeightSum_eq_sum (c : V → ℕ) (S : Finset V) :
    nodeWeightSum c S = ∑ v ∈ S, c v := by rw [nodeWeightSum]

/-- Set extension of edge weights: `ω(E') := ∑_{e ∈ E'} ω(e)` (`main.tex:240`). -/
def edgeWeightSum (ω : Sym2 V → ℕ) (E' : Finset (Sym2 V)) : ℕ :=
  ∑ e ∈ E', ω e

/-- Evaluation of `edgeWeightSum` as a finite sum. -/
theorem edgeWeightSum_eq_sum (ω : Sym2 V → ℕ) (E' : Finset (Sym2 V)) :
    edgeWeightSum ω E' = ∑ e ∈ E', ω e := by rw [edgeWeightSum]

/-- The node weight sum of the empty set is `0`. -/
@[simp]
theorem nodeWeightSum_empty (c : V → ℕ) : nodeWeightSum c ∅ = 0 := by
  simp [nodeWeightSum]

/-- The node weight sum of a singleton `{v}` is `c v`. -/
@[simp]
theorem nodeWeightSum_singleton (c : V → ℕ) (v : V) : nodeWeightSum c {v} = c v := by
  simp [nodeWeightSum]

/-- Additivity of `nodeWeightSum` over disjoint sets. -/
theorem nodeWeightSum_union_disjoint [DecidableEq V] (c : V → ℕ) {A B : Finset V}
    (h : Disjoint A B) :
    nodeWeightSum c (A ∪ B) = nodeWeightSum c A + nodeWeightSum c B := by
  simp [nodeWeightSum, Finset.sum_union h]

/-- Monotonicity of `nodeWeightSum` with respect to set inclusion. -/
@[gcongr]
theorem nodeWeightSum_mono (c : V → ℕ) {A B : Finset V} (h : A ⊆ B) :
    nodeWeightSum c A ≤ nodeWeightSum c B :=
  Finset.sum_le_sum_of_subset h

/-- The node weight sum of a nonempty subset is positive when all vertex weights are positive. -/
theorem nodeWeightSum_pos {c : V → ℕ} (hc : ∀ v, 0 < c v) {S : Finset V} (hS : S.Nonempty) :
    0 < nodeWeightSum c S := by
  obtain ⟨v, hv⟩ := hS
  exact lt_of_lt_of_le (hc v) (Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) hv)

/-- The edge weight sum of the empty set is `0`. -/
@[simp]
theorem edgeWeightSum_empty (ω : Sym2 V → ℕ) : edgeWeightSum ω ∅ = 0 := by
  simp [edgeWeightSum]

/-- Additivity of `edgeWeightSum` over disjoint edge sets. -/
theorem edgeWeightSum_union_disjoint [DecidableEq V] (ω : Sym2 V → ℕ) {A B : Finset (Sym2 V)}
    (h : Disjoint A B) :
    edgeWeightSum ω (A ∪ B) = edgeWeightSum ω A + edgeWeightSum ω B := by
  simp [edgeWeightSum, Finset.sum_union h]

/-- A simple graph has no isolated nodes if every vertex has at least one neighbor
(`main.tex:349, 377`). -/
def NoIsolatedNodes (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ u : V, G.Adj v u

/-- Characterization of `NoIsolatedNodes`. -/
theorem noIsolatedNodes_iff {G : SimpleGraph V} :
    NoIsolatedNodes G ↔ ∀ v : V, ∃ u : V, G.Adj v u := by rfl

/-- Two clusters `C₁` and `C₂` are adjacent in `G` if they are distinct and share an edge
(`main.tex:325, 332`). -/
def ClustersAdj (G : SimpleGraph V) (C₁ C₂ : Finset V) : Prop :=
  C₁ ≠ C₂ ∧ ∃ u ∈ C₁, ∃ v ∈ C₂, G.Adj u v

/-- Characterization of `ClustersAdj`. -/
theorem clustersAdj_iff {G : SimpleGraph V} {C₁ C₂ : Finset V} :
    ClustersAdj G C₁ C₂ ↔ C₁ ≠ C₂ ∧ ∃ u ∈ C₁, ∃ v ∈ C₂, G.Adj u v := by rfl

/-- Symmetry of cluster adjacency. -/
theorem ClustersAdj.symm {G : SimpleGraph V} {C₁ C₂ : Finset V} (h : ClustersAdj G C₁ C₂) :
    ClustersAdj G C₂ C₁ :=
  ⟨h.1.symm, let ⟨u, hu, v, hv, hadj⟩ := h.2; ⟨v, hv, u, hu, hadj.symm⟩⟩

end WeightSums

section EdgeFinsets

variable {V : Type u} [Fintype V]

/-- Finite set of edges of a simple graph `G` on a finite vertex type, constructed classically to
avoid carrying `[DecidableRel G.Adj]` in signatures. -/
noncomputable def edgeSetFinset (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset

/-- Membership in `edgeSetFinset G` agrees with membership in `G.edgeSet`. -/
@[simp]
theorem mem_edgeSetFinset {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ edgeSetFinset G ↔ e ∈ G.edgeSet := by
  classical
  simp [edgeSetFinset]

/-- When `[Fintype G.edgeSet]` is available, `edgeSetFinset G` coincides with `G.edgeFinset`. -/
theorem edgeSetFinset_eq_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    edgeSetFinset G = G.edgeFinset := by
  ext e
  simp

/-- The cardinality of `edgeSetFinset G` equals `G.edgeSet.ncard`. -/
theorem card_edgeSetFinset_eq_ncard (G : SimpleGraph V) :
    (edgeSetFinset G).card = G.edgeSet.ncard := by
  have hcoe : ((edgeSetFinset G : Finset (Sym2 V)) : Set (Sym2 V)) = G.edgeSet := by
    ext e
    simp
  rw [← hcoe, Set.ncard_coe_finset]

/-- Set of edges `E_{A, B} := { {u, v} ∈ E | u ∈ A, v ∈ B }` connecting `A` and `B`
(`main.tex:244, 252`). -/
noncomputable def edgesBetween (G : SimpleGraph V) (A B : Finset V) : Finset (Sym2 V) := by
  classical
  exact (edgeSetFinset G).filter fun e ↦ ∃ u ∈ A, ∃ v ∈ B, e = s(u, v)

/-- Membership characterization for `edgesBetween`. -/
theorem mem_edgesBetween_iff {G : SimpleGraph V} {A B : Finset V} {e : Sym2 V} :
    e ∈ edgesBetween G A B ↔ e ∈ G.edgeSet ∧ ∃ u ∈ A, ∃ v ∈ B, e = s(u, v) := by
  classical
  simp [edgesBetween]

/-- Symmetry of `edgesBetween`: `E(A, B) = E(B, A)`. -/
theorem edgesBetween_comm (G : SimpleGraph V) (A B : Finset V) :
    edgesBetween G A B = edgesBetween G B A := by
  ext e
  simp only [mem_edgesBetween_iff]
  constructor <;> rintro ⟨he, u, hu, v, hv, rfl⟩
  · exact ⟨he, v, hv, u, hu, Sym2.eq_swap⟩
  · exact ⟨he, v, hv, u, hu, Sym2.eq_swap⟩

/-- `edgesBetween G A B` is a subset of `edgeSetFinset G`. -/
theorem edgesBetween_subset_edgeSetFinset (G : SimpleGraph V) (A B : Finset V) :
    edgesBetween G A B ⊆ edgeSetFinset G := by
  intro e he
  exact mem_edgeSetFinset.mpr (mem_edgesBetween_iff.mp he).1

/-- `edgesBetween G A B` is nonempty iff some vertex in `A` is adjacent to some vertex in `B`. -/
theorem edgesBetween_nonempty_iff {G : SimpleGraph V} {A B : Finset V} :
    (edgesBetween G A B).Nonempty ↔ ∃ u ∈ A, ∃ v ∈ B, G.Adj u v := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨heG, u, hu, v, hv, rfl⟩ := mem_edgesBetween_iff.mp he
    exact ⟨u, hu, v, hv, G.mem_edgeSet.mp heG⟩
  · rintro ⟨u, hu, v, hv, hadj⟩
    exact ⟨s(u, v), mem_edgesBetween_iff.mpr ⟨G.mem_edgeSet.mpr hadj, u, hu, v, hv, rfl⟩⟩

/-! ### Balanced `k`-Way Graph Partitioning -/

/-- A `k`-way partition `P = (V₁, …, V_k)` of `V`: pairwise disjoint blocks whose union is `V`
(`main.tex:242`). -/
def IsKWayPartition [DecidableEq V] (k : ℕ) (P : Fin k → Finset V) : Prop :=
  (∀ i j : Fin k, i ≠ j → Disjoint (P i) (P j)) ∧
    Finset.univ.biUnion P = Finset.univ

/-- Balance threshold `L_max := (1 + ε) * ⌈c(V) / k⌉` (`main.tex:243`). -/
noncomputable def maxBlockWeight (c : V → ℕ) (k : ℕ) (ε : ℝ) : ℝ :=
  (1 + ε) * (Nat.ceil ((nodeWeightSum c Finset.univ : ℝ) / (k : ℝ)) : ℝ)

/-- The balance constraint: every block `V_i` has weight at most `L_max` (`main.tex:243`). -/
def IsBalanced (c : V → ℕ) (k : ℕ) (ε : ℝ) (P : Fin k → Finset V) : Prop :=
  ∀ i : Fin k, (nodeWeightSum c (P i) : ℝ) ≤ maxBlockWeight c k ε

/-- Cut weight `cut(P) := ∑_{i < j} ω(E_{ij})` of a `k`-way partition `P` (`main.tex:244`). -/
noncomputable def cutWeight (G : SimpleGraph V) (ω : Sym2 V → ℕ) {k : ℕ}
    (P : Fin k → Finset V) : ℕ :=
  ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
    edgeWeightSum ω (edgesBetween G (P i) (P j))

/-- Set of cut edges of a `k`-way partition `P`: edges with endpoints in distinct blocks. -/
noncomputable def cutEdges (G : SimpleGraph V) {k : ℕ} (P : Fin k → Finset V) :
    Finset (Sym2 V) := by
  classical
  exact (edgeSetFinset G).filter fun e ↦
    ∃ i j : Fin k, i < j ∧ e ∈ edgesBetween G (P i) (P j)

/-- Membership characterization for `cutEdges`. -/
theorem mem_cutEdges_iff {G : SimpleGraph V} {k : ℕ} {P : Fin k → Finset V} {e : Sym2 V} :
    e ∈ cutEdges G P ↔
      e ∈ G.edgeSet ∧ ∃ i j : Fin k, i < j ∧ e ∈ edgesBetween G (P i) (P j) := by
  classical
  simp [cutEdges]

/-- For any `k`-way partition `P`, `cutWeight G ω P` equals the sum of edge weights over all
cut edges. -/
theorem cutWeight_eq_sum_cutEdges [DecidableEq V] (G : SimpleGraph V) (ω : Sym2 V → ℕ) {k : ℕ}
    {P : Fin k → Finset V} (hP : IsKWayPartition k P) :
    cutWeight G ω P = edgeWeightSum ω (cutEdges G P) := by
  classical
  unfold cutWeight edgeWeightSum
  let pairs : Finset (Fin k × Fin k) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k ↦ p.1 < p.2
  have hsum_pairs :
      (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
          ∑ e ∈ edgesBetween G (P i) (P j), ω e) =
        ∑ p ∈ pairs, ∑ e ∈ edgesBetween G (P p.1) (P p.2), ω e := by
    simp only [pairs, Finset.sum_filter, Finset.sum_product]
  have hdisj : Set.PairwiseDisjoint (pairs : Set (Fin k × Fin k))
      (fun p ↦ edgesBetween G (P p.1) (P p.2)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint _ _
    simp only [Finset.mem_coe, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at hp₁ hp₂
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨_, u₁, hu₁, v₁, hv₁, rfl⟩ := mem_edgesBetween_iff.mp he₁
    obtain ⟨_, u₂, hu₂, v₂, hv₂, hEq⟩ := mem_edgesBetween_iff.mp he₂
    have hdisj_part : ∀ {a b : Fin k} {x : V}, x ∈ P a → x ∈ P b → a = b := by
      intro a b x hxa hxb
      by_contra hab
      exact Finset.disjoint_left.mp (hP.1 a b hab) hxa hxb
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (Prod.ext (hdisj_part hu₁ hu₂) (hdisj_part hv₁ hv₂))
    · have hi : p₁.1 = p₂.2 := hdisj_part hu₁ hv₂
      have hj : p₁.2 = p₂.1 := hdisj_part hv₁ hu₂
      rw [hi, hj] at hp₁
      exact lt_asymm hp₁ hp₂
  have hbi : pairs.biUnion (fun p ↦ edgesBetween G (P p.1) (P p.2)) = cutEdges G P := by
    ext e
    simp only [Finset.mem_biUnion, mem_cutEdges_iff, pairs, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, j⟩, hij, he⟩
      exact ⟨(mem_edgesBetween_iff.mp he).1, i, j, hij, he⟩
    · rintro ⟨_, i, j, hij, he⟩
      exact ⟨(i, j), hij, he⟩
  rw [hsum_pairs, ← Finset.sum_biUnion hdisj, hbi]

end EdgeFinsets

/-! ### Clustering Contraction and Projection Invariants -/

section Contraction

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Summing `nodeWeightSum c K` over all parts `K` of a clustering recovers `c(V)`. -/
theorem sum_nodeWeightSum_parts (c : V → ℕ) (𝒞 : Finpartition (Finset.univ : Finset V)) :
    ∑ K ∈ 𝒞.parts, nodeWeightSum c K = nodeWeightSum c Finset.univ := by
  have h := Finset.sum_biUnion (s := 𝒞.parts) (t := id) (f := c)
    (fun A hA B hB hne ↦ 𝒞.supIndep.pairwiseDisjoint hA hB hne)
  rw [𝒞.biUnion_parts] at h
  simpa [nodeWeightSum] using h.symm

/-- The cluster of a vertex `v` in a clustering `𝒞 : Finpartition (Finset.univ : Finset V)`. -/
def clusterOf (𝒞 : Finpartition (Finset.univ : Finset V)) (v : V) : 𝒞.parts :=
  ⟨𝒞.part v, 𝒞.part_mem.mpr (Finset.mem_univ v)⟩

/-- `clusterOf 𝒞 v` is the unique cluster containing `v`. -/
@[simp]
theorem mem_clusterOf_self (𝒞 : Finpartition (Finset.univ : Finset V)) (v : V) :
    v ∈ (clusterOf 𝒞 v).1 :=
  𝒞.mem_part_self.mpr (Finset.mem_univ v)

/-- Equality characterization for `clusterOf`. -/
theorem clusterOf_eq_iff (𝒞 : Finpartition (Finset.univ : Finset V)) {v : V} {C : 𝒞.parts} :
    clusterOf 𝒞 v = C ↔ v ∈ C.1 := by
  rw [Subtype.ext_iff]
  exact 𝒞.part_eq_iff_mem C.2

/-- Surjectivity of `clusterOf 𝒞`. -/
theorem clusterOf_surjective (𝒞 : Finpartition (Finset.univ : Finset V)) :
    Function.Surjective (clusterOf 𝒞) := by
  intro C
  obtain ⟨v, hv⟩ := 𝒞.nonempty_of_mem_parts C.2
  exact ⟨v, (clusterOf_eq_iff 𝒞).mpr hv⟩

/-- The equivalence relation on `V` induced by a clustering `𝒞`. -/
def clusteringSetoid (𝒞 : Finpartition (Finset.univ : Finset V)) : Setoid V where
  r u v := 𝒞.part u = 𝒞.part v
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Canonical bijection between `Quotient (clusteringSetoid 𝒞)` and `𝒞.parts`. -/
noncomputable def quotientClusteringEquiv (𝒞 : Finpartition (Finset.univ : Finset V)) :
    Quotient (clusteringSetoid 𝒞) ≃ 𝒞.parts :=
  Equiv.ofBijective
    (Quotient.lift (clusterOf 𝒞) fun _ _ h ↦ Subtype.ext h)
    ⟨by
      intro q₁ q₂ h
      refine Quotient.inductionOn₂ q₁ q₂ (fun u v huv ↦ ?_) h
      exact Quotient.sound (congrArg Subtype.val huv),
     by
      intro C
      obtain ⟨v, hv⟩ := clusterOf_surjective 𝒞 C
      exact ⟨Quotient.mk (clusteringSetoid 𝒞) v, hv⟩⟩

/-- Contraction of a simple graph `G` along a clustering `𝒞` (`main.tex:251-252`): vertices are
clusters `C ∈ 𝒞.parts`, and two distinct clusters are adjacent iff an edge of `G` connects them. -/
def contractSimpleGraph (G : SimpleGraph V) (𝒞 : Finpartition (Finset.univ : Finset V)) :
    SimpleGraph 𝒞.parts :=
  G.map (clusterOf 𝒞)

/-- Adjacency characterization for `contractSimpleGraph`. -/
theorem contractSimpleGraph_adj_iff (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) (C₁ C₂ : 𝒞.parts) :
    (contractSimpleGraph G 𝒞).Adj C₁ C₂ ↔
      C₁ ≠ C₂ ∧ ∃ u ∈ C₁.1, ∃ v ∈ C₂.1, G.Adj u v := by
  rw [contractSimpleGraph, SimpleGraph.map_adj']
  constructor
  · rintro ⟨hne, u, v, hadj, rfl, rfl⟩
    exact ⟨hne, u, mem_clusterOf_self 𝒞 u, v, mem_clusterOf_self 𝒞 v, hadj⟩
  · rintro ⟨hne, u, hu, v, hv, hadj⟩
    exact ⟨hne, u, v, hadj, (clusterOf_eq_iff 𝒞).mpr hu, (clusterOf_eq_iff 𝒞).mpr hv⟩

/-- Canonical isomorphism between `contractSimpleGraph G 𝒞` and the quotient graph
`G.quotientGraph (clusteringSetoid 𝒞)` from `PaperLib.Combinatorics.GraphMinor.Contraction`. -/
noncomputable def contractSimpleGraphIsoQuotient (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    G.quotientGraph (clusteringSetoid 𝒞) ≃g contractSimpleGraph G 𝒞 where
  toEquiv := quotientClusteringEquiv 𝒞
  map_rel_iff' := by
    intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ fun u v ↦ ?_
    rw [SimpleGraph.quotientGraph_adj_iff, contractSimpleGraph_adj_iff]
    change (clusterOf 𝒞 u ≠ clusterOf 𝒞 v ∧
        ∃ a ∈ (clusterOf 𝒞 u).1, ∃ b ∈ (clusterOf 𝒞 v).1, G.Adj a b) ↔
      Quotient.mk (clusteringSetoid 𝒞) u ≠ Quotient.mk (clusteringSetoid 𝒞) v ∧
        ∃ a b : V, G.Adj a b ∧
          Quotient.mk (clusteringSetoid 𝒞) a = Quotient.mk (clusteringSetoid 𝒞) u ∧
          Quotient.mk (clusteringSetoid 𝒞) b = Quotient.mk (clusteringSetoid 𝒞) v
    have hne_iff :
        clusterOf 𝒞 u ≠ clusterOf 𝒞 v ↔
          Quotient.mk (clusteringSetoid 𝒞) u ≠ Quotient.mk (clusteringSetoid 𝒞) v := by
      simp [clusterOf, Quotient.eq, clusteringSetoid]
    rw [hne_iff]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨a, ha, b, hb, hadj⟩
      refine ⟨a, b, hadj, Quotient.sound ?_, Quotient.sound ?_⟩
      · exact 𝒞.part_eq_of_mem (𝒞.part_mem.mpr (Finset.mem_univ u)) ha
      · exact 𝒞.part_eq_of_mem (𝒞.part_mem.mpr (Finset.mem_univ v)) hb
    · rintro ⟨a, b, hadj, ha, hb⟩
      have ha' : 𝒞.part a = 𝒞.part u := Quotient.exact ha
      have hb' : 𝒞.part b = 𝒞.part v := Quotient.exact hb
      refine ⟨a, ?_, b, ?_, hadj⟩
      · change a ∈ 𝒞.part u
        rw [← ha']
        exact 𝒞.mem_part_self.mpr (Finset.mem_univ a)
      · change b ∈ 𝒞.part v
        rw [← hb']
        exact 𝒞.mem_part_self.mpr (Finset.mem_univ b)

/-- Preimage of a coarse edge `e' : Sym2 𝒞.parts` in `G`: all edges of `G` whose endpoints map to
the endpoints of `e'`. -/
noncomputable def coarseEdgePreimage (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) (e' : Sym2 𝒞.parts) : Finset (Sym2 V) := by
  classical
  exact (edgeSetFinset G).filter fun e ↦ e.map (clusterOf 𝒞) = e'

/-- Membership in `coarseEdgePreimage`. -/
theorem mem_coarseEdgePreimage_iff {G : SimpleGraph V}
    {𝒞 : Finpartition (Finset.univ : Finset V)} {e' : Sym2 𝒞.parts} {e : Sym2 V} :
    e ∈ coarseEdgePreimage G 𝒞 e' ↔ e ∈ G.edgeSet ∧ e.map (clusterOf 𝒞) = e' := by
  classical
  simp [coarseEdgePreimage]

/-- On two distinct clusters `C₁ ≠ C₂`, `coarseEdgePreimage G 𝒞 s(C₁, C₂)` equals
`edgesBetween G C₁.1 C₂.1`. -/
theorem coarseEdgePreimage_eq_edgesBetween (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) {C₁ C₂ : 𝒞.parts} :
    coarseEdgePreimage G 𝒞 s(C₁, C₂) = edgesBetween G C₁.1 C₂.1 := by
  ext e
  rw [mem_coarseEdgePreimage_iff, mem_edgesBetween_iff]
  refine and_congr_right fun _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    change s(clusterOf 𝒞 u, clusterOf 𝒞 v) = s(C₁, C₂) ↔ _
    rw [Sym2.eq_iff]
    constructor
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact ⟨u, (clusterOf_eq_iff 𝒞).mp hu, v, (clusterOf_eq_iff 𝒞).mp hv, rfl⟩
      · exact ⟨v, (clusterOf_eq_iff 𝒞).mp hv, u, (clusterOf_eq_iff 𝒞).mp hu, Sym2.eq_swap⟩
    · rintro ⟨a, ha, b, hb, hEq⟩
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨(clusterOf_eq_iff 𝒞).mpr ha, (clusterOf_eq_iff 𝒞).mpr hb⟩
      · exact Or.inr ⟨(clusterOf_eq_iff 𝒞).mpr hb, (clusterOf_eq_iff 𝒞).mpr ha⟩

/-- The preimage of any coarse edge in `contractSimpleGraph G 𝒞` is nonempty. -/
theorem coarseEdgePreimage_nonempty {G : SimpleGraph V}
    {𝒞 : Finpartition (Finset.univ : Finset V)} {e' : Sym2 𝒞.parts}
    (he' : e' ∈ (contractSimpleGraph G 𝒞).edgeSet) :
    (coarseEdgePreimage G 𝒞 e').Nonempty := by
  induction e' using Sym2.ind with
  | _ C₁ C₂ =>
    have hadj : (contractSimpleGraph G 𝒞).Adj C₁ C₂ := he'
    obtain ⟨_, u, hu, v, hv, huv⟩ := (contractSimpleGraph_adj_iff G 𝒞 C₁ C₂).mp hadj
    rw [coarseEdgePreimage_eq_edgesBetween G 𝒞]
    exact edgesBetween_nonempty_iff.mpr ⟨u, hu, v, hv, huv⟩

/-- Coarse edge weight function: for a coarse edge `e'`, the sum of weights of all fine edges
mapping to `e'`, and `0` on non-edges (`main.tex:252`). -/
noncomputable def contractEdgeWeight (G : SimpleGraph V) (ω : Sym2 V → ℕ)
    (𝒞 : Finpartition (Finset.univ : Finset V)) (e' : Sym2 𝒞.parts) : ℕ := by
  classical
  exact if e' ∈ (contractSimpleGraph G 𝒞).edgeSet then
    edgeWeightSum ω (coarseEdgePreimage G 𝒞 e')
  else 0

/-- Contraction of a weighted graph `W` along a clustering `𝒞` (`main.tex:251-252`). -/
noncomputable def contractWeightedGraph (W : WeightedGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) : WeightedGraph 𝒞.parts where
  graph := contractSimpleGraph W.graph 𝒞
  nodeWeight C := nodeWeightSum W.nodeWeight C.1
  edgeWeight := contractEdgeWeight W.graph W.edgeWeight 𝒞
  nodeWeight_pos C := nodeWeightSum_pos W.nodeWeight_pos (𝒞.nonempty_of_mem_parts C.2)
  edgeWeight_pos e' he' := by
    classical
    simp only [contractEdgeWeight, he', ↓reduceIte]
    obtain ⟨e, he⟩ := coarseEdgePreimage_nonempty he'
    have heG : e ∈ W.graph.edgeSet := (mem_coarseEdgePreimage_iff.mp he).1
    exact lt_of_lt_of_le (W.edgeWeight_pos e heG)
      (Finset.single_le_sum (f := W.edgeWeight) (fun _ _ ↦ Nat.zero_le _) he)
  edgeWeight_eq_zero_of_notMem e' he' := by
    classical
    simp [contractEdgeWeight, he']

/-- Total node weight is preserved by cluster contraction (`main.tex:251`). -/
theorem totalNodeWeight_contractWeightedGraph (W : WeightedGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    nodeWeightSum (contractWeightedGraph W 𝒞).nodeWeight Finset.univ =
      nodeWeightSum W.nodeWeight Finset.univ := by
  change ∑ C : 𝒞.parts, nodeWeightSum W.nodeWeight C.1 = nodeWeightSum W.nodeWeight Finset.univ
  rw [Finset.sum_coe_sort 𝒞.parts (fun C ↦ nodeWeightSum W.nodeWeight C)]
  exact sum_nodeWeightSum_parts W.nodeWeight 𝒞

/-- Edges of `G` with both endpoints inside cluster `C`. -/
noncomputable def intraClusterEdges (G : SimpleGraph V) (C : Finset V) : Finset (Sym2 V) := by
  classical
  exact (edgeSetFinset G).filter fun e ↦ ∀ v ∈ e, v ∈ C

/-- Membership characterization for `intraClusterEdges`. -/
theorem mem_intraClusterEdges_iff {G : SimpleGraph V} {C : Finset V} {e : Sym2 V} :
    e ∈ intraClusterEdges G C ↔ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ C := by
  classical
  simp [intraClusterEdges]

/-- Edges of `G` connecting two distinct clusters of `𝒞`. -/
noncomputable def interClusterEdges (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) : Finset (Sym2 V) := by
  classical
  exact (edgeSetFinset G).filter fun e ↦ ¬ (e.map (clusterOf 𝒞)).IsDiag

/-- Membership characterization for `interClusterEdges`. -/
theorem mem_interClusterEdges_iff {G : SimpleGraph V}
    {𝒞 : Finpartition (Finset.univ : Finset V)} {e : Sym2 V} :
    e ∈ interClusterEdges G 𝒞 ↔ e ∈ G.edgeSet ∧ ¬ (e.map (clusterOf 𝒞)).IsDiag := by
  classical
  simp [interClusterEdges]

/-- Every edge of `G` is either an intra-cluster edge (in a unique cluster `C ∈ 𝒞.parts`) or an
inter-cluster edge. -/
theorem edgeSetFinset_eq_intra_union_inter (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    edgeSetFinset G =
      (𝒞.parts.biUnion (intraClusterEdges G)) ∪ interClusterEdges G 𝒞 := by
  ext e
  simp only [Finset.mem_union, Finset.mem_biUnion, mem_edgeSetFinset, mem_intraClusterEdges_iff,
    mem_interClusterEdges_iff]
  constructor
  · intro he
    induction e using Sym2.ind with
    | _ u v =>
      by_cases h : clusterOf 𝒞 u = clusterOf 𝒞 v
      · left
        refine ⟨(clusterOf 𝒞 u).1, (clusterOf 𝒞 u).2, he, ?_⟩
        intro w hw
        rcases Sym2.mem_iff.mp hw with hwu | hwv
        · rw [hwu]; exact mem_clusterOf_self 𝒞 u
        · rw [hwv, h]; exact mem_clusterOf_self 𝒞 v
      · right
        refine ⟨he, ?_⟩
        change ¬ s(clusterOf 𝒞 u, clusterOf 𝒞 v).IsDiag
        rw [Sym2.mk_isDiag_iff]
        exact h
  · rintro (⟨_, _, he, _⟩ | ⟨he, _⟩) <;> exact he

/-- Intra-cluster edge sets of distinct clusters are pairwise disjoint. -/
theorem pairwiseDisjoint_intraClusterEdges (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    Set.PairwiseDisjoint (𝒞.parts : Set (Finset V)) (intraClusterEdges G) := by
  intro A hA B hB hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro e heA heB
  obtain ⟨_, hA'⟩ := mem_intraClusterEdges_iff.mp heA
  obtain ⟨_, hB'⟩ := mem_intraClusterEdges_iff.mp heB
  induction e using Sym2.ind with
  | _ u v =>
    have huA : u ∈ A := hA' u (Sym2.mem_mk_left u v)
    have huB : u ∈ B := hB' u (Sym2.mem_mk_left u v)
    exact Finset.disjoint_left.mp (𝒞.supIndep.pairwiseDisjoint hA hB hne) huA huB

/-- Intra-cluster edges and inter-cluster edges are disjoint. -/
theorem disjoint_intra_interClusterEdges (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    Disjoint (𝒞.parts.biUnion (intraClusterEdges G)) (interClusterEdges G 𝒞) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  simp only [Finset.mem_biUnion, mem_intraClusterEdges_iff] at he₁
  obtain ⟨C, hC, _, hsub⟩ := he₁
  obtain ⟨_, hnd⟩ := mem_interClusterEdges_iff.mp he₂
  induction e using Sym2.ind with
  | _ u v =>
    apply hnd
    change s(clusterOf 𝒞 u, clusterOf 𝒞 v).IsDiag
    rw [Sym2.mk_isDiag_iff]
    have hu : clusterOf 𝒞 u = ⟨C, hC⟩ :=
      (clusterOf_eq_iff 𝒞).mpr (hsub u (Sym2.mem_mk_left u v))
    have hv : clusterOf 𝒞 v = ⟨C, hC⟩ :=
      (clusterOf_eq_iff 𝒞).mpr (hsub v (Sym2.mem_mk_right u v))
    exact hu.trans hv.symm

/-- Exact edge-count split into intra-cluster and inter-cluster edges. -/
theorem card_edgeSetFinset_eq_intra_add_inter (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    (edgeSetFinset G).card =
      (∑ C ∈ 𝒞.parts, (intraClusterEdges G C).card) + (interClusterEdges G 𝒞).card := by
  rw [edgeSetFinset_eq_intra_union_inter G 𝒞,
    Finset.card_union_of_disjoint (disjoint_intra_interClusterEdges G 𝒞),
    Finset.card_biUnion (pairwiseDisjoint_intraClusterEdges G 𝒞)]

/-- Inter-cluster edges partition disjointly into preimages of coarse edges. -/
theorem interClusterEdges_eq_biUnion_coarseEdgePreimage (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    interClusterEdges G 𝒞 =
      (edgeSetFinset (contractSimpleGraph G 𝒞)).biUnion (coarseEdgePreimage G 𝒞) := by
  ext e
  simp only [mem_interClusterEdges_iff, Finset.mem_biUnion, mem_edgeSetFinset,
    mem_coarseEdgePreimage_iff]
  constructor
  · intro ⟨he, hnd⟩
    refine ⟨e.map (clusterOf 𝒞), ?_, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      change s(clusterOf 𝒞 u, clusterOf 𝒞 v) ∈ (contractSimpleGraph G 𝒞).edgeSet
      have hne : clusterOf 𝒞 u ≠ clusterOf 𝒞 v := by
        intro hEq
        apply hnd
        change s(clusterOf 𝒞 u, clusterOf 𝒞 v).IsDiag
        rw [Sym2.mk_isDiag_iff]
        exact hEq
      exact (contractSimpleGraph_adj_iff G 𝒞 _ _).mpr
        ⟨hne, u, mem_clusterOf_self 𝒞 u, v, mem_clusterOf_self 𝒞 v, G.mem_edgeSet.mp he⟩
  · rintro ⟨e', he', he, hmap⟩
    refine ⟨he, ?_⟩
    rw [hmap]
    exact (contractSimpleGraph G 𝒞).not_isDiag_of_mem_edgeSet he'

/-- Preimages of distinct coarse edges are pairwise disjoint. -/
theorem pairwiseDisjoint_coarseEdgePreimage (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    Set.PairwiseDisjoint (edgeSetFinset (contractSimpleGraph G 𝒞) : Set (Sym2 𝒞.parts))
      (coarseEdgePreimage G 𝒞) := by
  intro e₁ _ e₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro e h₁ h₂
  exact hne ((mem_coarseEdgePreimage_iff.mp h₁).2.symm.trans (mem_coarseEdgePreimage_iff.mp h₂).2)

/-- Total edge weight of the contracted graph equals the total weight of all inter-cluster edges
(`main.tex:252, 562`). -/
theorem totalEdgeWeight_contractWeightedGraph (W : WeightedGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    edgeWeightSum (contractWeightedGraph W 𝒞).edgeWeight
        (edgeSetFinset (contractWeightedGraph W 𝒞).graph) =
      edgeWeightSum W.edgeWeight (interClusterEdges W.graph 𝒞) := by
  classical
  unfold edgeWeightSum
  simp only [contractWeightedGraph]
  rw [interClusterEdges_eq_biUnion_coarseEdgePreimage W.graph 𝒞,
    Finset.sum_biUnion (pairwiseDisjoint_coarseEdgePreimage W.graph 𝒞)]
  refine Finset.sum_congr rfl fun e' he' ↦ ?_
  have he's : e' ∈ (contractSimpleGraph W.graph 𝒞).edgeSet := mem_edgeSetFinset.mp he'
  simp [contractEdgeWeight, he's, edgeWeightSum]

/-- Number of redundant parallel inter-cluster edges merged during contraction (`main.tex:535-536`):
each coarse edge `e'` with `k ≥ 1` fine preimage edges accounts for `k - 1` merged parallel
edges. -/
noncomputable def parallelEdgeCount (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) : ℕ :=
  ∑ e' ∈ edgeSetFinset (contractSimpleGraph G 𝒞), ((coarseEdgePreimage G 𝒞 e').card - 1)

/-- Exact contraction edge-count identity:
`|E_inter(G, 𝒞)| = |E(G')| + parallelEdgeCount G 𝒞` (`main.tex:535-536`). -/
theorem card_interClusterEdges_eq_contract_add_parallel (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    (interClusterEdges G 𝒞).card =
      (edgeSetFinset (contractSimpleGraph G 𝒞)).card + parallelEdgeCount G 𝒞 := by
  rw [interClusterEdges_eq_biUnion_coarseEdgePreimage G 𝒞,
    Finset.card_biUnion (pairwiseDisjoint_coarseEdgePreimage G 𝒞),
    parallelEdgeCount, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e' he' ↦ ?_
  have hpos : 1 ≤ (coarseEdgePreimage G 𝒞 e').card :=
    Finset.Nonempty.card_pos (coarseEdgePreimage_nonempty (mem_edgeSetFinset.mp he'))
  omega

/-- Contracting a clustering never increases the number of edges (`|E(G')| ≤ |E(G)|`). -/
theorem card_edgeSetFinset_contract_le (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    (edgeSetFinset (contractSimpleGraph G 𝒞)).card ≤ (edgeSetFinset G).card := by
  have h1 := card_edgeSetFinset_eq_intra_add_inter G 𝒞
  have h2 := card_interClusterEdges_eq_contract_add_parallel G 𝒞
  omega

/-- Projecting a coarse `k`-way partition `P'` of `𝒞.parts` back to a fine `k`-way partition of `V`
(`main.tex:254`). -/
def projectPartition (𝒞 : Finpartition (Finset.univ : Finset V)) {k : ℕ}
    (P' : Fin k → Finset 𝒞.parts) (i : Fin k) : Finset V :=
  (P' i).biUnion Subtype.val

/-- Projection maps a coarse `k`-way partition to a valid fine `k`-way partition. -/
theorem projectPartition_isKWayPartition (𝒞 : Finpartition (Finset.univ : Finset V)) {k : ℕ}
    {P' : Fin k → Finset 𝒞.parts} (hP' : IsKWayPartition k P') :
    IsKWayPartition k (projectPartition 𝒞 P') := by
  constructor
  · intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [projectPartition, Finset.mem_biUnion] at hvi hvj
    obtain ⟨C₁, hC₁, hvC₁⟩ := hvi
    obtain ⟨C₂, hC₂, hvC₂⟩ := hvj
    have hEq : C₁ = C₂ :=
      ((clusterOf_eq_iff 𝒞).mpr hvC₁).symm.trans ((clusterOf_eq_iff 𝒞).mpr hvC₂)
    exact Finset.disjoint_left.mp (hP'.1 i j hij) hC₁ (hEq ▸ hC₂)
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, projectPartition, iff_true]
    have hmem : clusterOf 𝒞 v ∈ Finset.univ.biUnion P' := by
      rw [hP'.2]
      exact Finset.mem_univ _
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hmem
    obtain ⟨i, hi⟩ := hmem
    exact ⟨i, clusterOf 𝒞 v, hi, mem_clusterOf_self 𝒞 v⟩

/-- Projection preserves every block's total vertex weight (`main.tex:251, 254`). -/
theorem nodeWeightSum_projectPartition (W : WeightedGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) {k : ℕ} (P' : Fin k → Finset 𝒞.parts)
    (i : Fin k) :
    nodeWeightSum W.nodeWeight (projectPartition 𝒞 P' i) =
      nodeWeightSum (contractWeightedGraph W 𝒞).nodeWeight (P' i) := by
  unfold nodeWeightSum projectPartition
  rw [Finset.sum_biUnion]
  · rfl
  · intro C₁ _ C₂ _ hne
    exact 𝒞.supIndep.pairwiseDisjoint C₁.2 C₂.2 (fun h ↦ hne (Subtype.ext h))

/-- Projection preserves the balance constraint (`main.tex:243, 254`). -/
theorem projectPartition_isBalanced (W : WeightedGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) {k : ℕ} {ε : ℝ}
    {P' : Fin k → Finset 𝒞.parts}
    (hbal : IsBalanced (contractWeightedGraph W 𝒞).nodeWeight k ε P') :
    IsBalanced W.nodeWeight k ε (projectPartition 𝒞 P') := by
  intro i
  rw [nodeWeightSum_projectPartition W 𝒞 P' i]
  have htot := totalNodeWeight_contractWeightedGraph W 𝒞
  have hi := hbal i
  unfold maxBlockWeight at hi ⊢
  rw [← htot]
  exact hi

/-- Projection preserves the exact cut weight (`main.tex:252, 254`). -/
theorem cutWeight_projectPartition (W : WeightedGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) {k : ℕ}
    {P' : Fin k → Finset 𝒞.parts} (hP' : IsKWayPartition k P') :
    cutWeight W.graph W.edgeWeight (projectPartition 𝒞 P') =
      cutWeight (contractWeightedGraph W 𝒞).graph (contractWeightedGraph W 𝒞).edgeWeight P' := by
  classical
  rw [cutWeight_eq_sum_cutEdges W.graph W.edgeWeight (projectPartition_isKWayPartition 𝒞 hP'),
    cutWeight_eq_sum_cutEdges (contractWeightedGraph W 𝒞).graph
      (contractWeightedGraph W 𝒞).edgeWeight hP']
  unfold edgeWeightSum
  have hsub : cutEdges (contractWeightedGraph W 𝒞).graph P' ⊆
      edgeSetFinset (contractSimpleGraph W.graph 𝒞) := by
    intro e' he'
    exact mem_edgeSetFinset.mpr (mem_cutEdges_iff.mp he').1
  have hcut_bi : cutEdges W.graph (projectPartition 𝒞 P') =
      (cutEdges (contractWeightedGraph W 𝒞).graph P').biUnion
        (coarseEdgePreimage W.graph 𝒞) := by
    ext e
    simp only [mem_cutEdges_iff, Finset.mem_biUnion, mem_coarseEdgePreimage_iff,
      mem_edgesBetween_iff, projectPartition, contractWeightedGraph]
    constructor
    · rintro ⟨he, i, j, hij, _, u, ⟨C₁, hC₁, huC₁⟩, v, ⟨C₂, hC₂, hvC₂⟩, rfl⟩
      have hu : clusterOf 𝒞 u = C₁ := (clusterOf_eq_iff 𝒞).mpr huC₁
      have hv : clusterOf 𝒞 v = C₂ := (clusterOf_eq_iff 𝒞).mpr hvC₂
      have hne : C₁ ≠ C₂ := by
        intro hEq
        exact Finset.disjoint_left.mp (hP'.1 i j (ne_of_lt hij)) hC₁ (hEq ▸ hC₂)
      have hadj' : (contractSimpleGraph W.graph 𝒞).Adj C₁ C₂ :=
        (contractSimpleGraph_adj_iff W.graph 𝒞 C₁ C₂).mpr
          ⟨hne, u, huC₁, v, hvC₂, W.graph.mem_edgeSet.mp he⟩
      refine ⟨s(C₁, C₂), ⟨hadj', i, j, hij, hadj', C₁, hC₁, C₂, hC₂, rfl⟩, he, ?_⟩
      change s(clusterOf 𝒞 u, clusterOf 𝒞 v) = s(C₁, C₂)
      rw [hu, hv]
    · rintro ⟨e', ⟨_, i, j, hij, _, C₁, hC₁, C₂, hC₂, rfl⟩, he, hmap⟩
      refine ⟨he, i, j, hij, he, ?_⟩
      induction e using Sym2.ind with
      | _ u v =>
        change s(clusterOf 𝒞 u, clusterOf 𝒞 v) = s(C₁, C₂) at hmap
        rw [Sym2.eq_iff] at hmap
        rcases hmap with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact ⟨u, ⟨C₁, hC₁, (clusterOf_eq_iff 𝒞).mp hu⟩,
            v, ⟨C₂, hC₂, (clusterOf_eq_iff 𝒞).mp hv⟩, rfl⟩
        · exact ⟨v, ⟨C₁, hC₁, (clusterOf_eq_iff 𝒞).mp hv⟩,
            u, ⟨C₂, hC₂, (clusterOf_eq_iff 𝒞).mp hu⟩, Sym2.eq_swap⟩
  rw [hcut_bi, Finset.sum_biUnion
    ((pairwiseDisjoint_coarseEdgePreimage W.graph 𝒞).subset hsub)]
  refine Finset.sum_congr rfl fun e' he' ↦ ?_
  have he's : e' ∈ (contractSimpleGraph W.graph 𝒞).edgeSet := mem_edgeSetFinset.mp (hsub he')
  simp [contractWeightedGraph, contractEdgeWeight, he's, edgeWeightSum]

/-! ### Size-Constrained Label Propagation and 2-Hop Clustering -/

/-- Size-constrained label propagation property (`main.tex:324-325`): no vertex `v` remains in a
singleton cluster `{v} ∈ 𝒞.parts` if there is an adjacent cluster `K ∈ 𝒞.parts` with
`c(K) + c(v) ≤ U`. -/
def IsLabelPropagationClustering (G : SimpleGraph V) (c : V → ℕ) (U : ℝ)
    (𝒞 : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∀ v : V, ({v} : Finset V) ∈ 𝒞.parts →
    ∀ K ∈ 𝒞.parts, ClustersAdj G {v} K → U < (nodeWeightSum c K : ℝ) + (c v : ℝ)

/-- Characterization of `IsLabelPropagationClustering`. -/
theorem isLabelPropagationClustering_iff {G : SimpleGraph V} {c : V → ℕ} {U : ℝ}
    {𝒞 : Finpartition (Finset.univ : Finset V)} :
    IsLabelPropagationClustering G c U 𝒞 ↔
      ∀ v : V, ({v} : Finset V) ∈ 𝒞.parts →
        ∀ K ∈ 𝒞.parts, ClustersAdj G {v} K → U < (nodeWeightSum c K : ℝ) + (c v : ℝ) := by rfl

/-- 2-hop clustering property (`main.tex:331-334`): every non-isolated vertex `v` in a singleton
cluster `{v} ∈ 𝒞.parts` is assigned an adjacent favorite cluster `fav v ∈ 𝒞.parts`, and no two
distinct non-isolated singletons with the same favorite cluster can be merged without exceeding
the weight constraint `U`. -/
def IsTwoHopClustering (G : SimpleGraph V) (c : V → ℕ) (U : ℝ)
    (𝒞 : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∃ fav : V → Finset V,
    (∀ v : V, ({v} : Finset V) ∈ 𝒞.parts → (∃ u : V, G.Adj v u) →
      fav v ∈ 𝒞.parts ∧ ClustersAdj G {v} (fav v)) ∧
    (∀ v₁ v₂ : V, ({v₁} : Finset V) ∈ 𝒞.parts → ({v₂} : Finset V) ∈ 𝒞.parts →
      (∃ u : V, G.Adj v₁ u) → (∃ u : V, G.Adj v₂ u) →
      v₁ ≠ v₂ → fav v₁ = fav v₂ → U < (c v₁ : ℝ) + (c v₂ : ℝ))

/-- Characterization of `IsTwoHopClustering`. -/
theorem isTwoHopClustering_iff {G : SimpleGraph V} {c : V → ℕ} {U : ℝ}
    {𝒞 : Finpartition (Finset.univ : Finset V)} :
    IsTwoHopClustering G c U 𝒞 ↔
      ∃ fav : V → Finset V,
        (∀ v : V, ({v} : Finset V) ∈ 𝒞.parts → (∃ u : V, G.Adj v u) →
          fav v ∈ 𝒞.parts ∧ ClustersAdj G {v} (fav v)) ∧
        (∀ v₁ v₂ : V, ({v₁} : Finset V) ∈ 𝒞.parts → ({v₂} : Finset V) ∈ 𝒞.parts →
          (∃ u : V, G.Adj v₁ u) → (∃ u : V, G.Adj v₂ u) →
          v₁ ≠ v₂ → fav v₁ = fav v₂ → U < (c v₁ : ℝ) + (c v₂ : ℝ)) := by rfl

end Contraction

end Papers.arxiv_2504_17615
