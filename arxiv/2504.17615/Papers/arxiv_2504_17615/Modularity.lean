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

public import Mathlib.Combinatorics.Graph.Simple
public import PaperLib.Combinatorics.Graph.Modularity
public import Papers.arxiv_2504_17615.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Simple

/-!
# Modularity and Worst-Case Edge-Reduction Bounds

This module formalizes Section 5 ("Quantifying Worst-Case Instances", `main.tex:492-567`) of
*Linear-Time Multilevel Graph Partitioning via Edge Sparsification* (`arXiv:2504.17615`), building
directly on `PaperLib.Combinatorics.Graph.Modularity` (`Graph.modularityScore`, `Graph.modularity`,
`Graph.IsVertexPartition`, `Graph.volume`, `Graph.innerEdges`, `Graph.edgeCount`).

## Main definitions

* `graphMaxEndpointFrac`: maximum cluster endpoint fraction `α_𝒜 := max_{S ∈ 𝒜} vol_G(S) / vol(G)`
  for a vertex partition `𝒜` of a multigraph `G : Graph α β`.
* `coeFinpartition`: lifts a `Finpartition (Finset.univ : Finset V)` to `Set (Set V)` for
  `Graph.ofSimpleGraph G`.
* `clusterDirectedEdges`, `clusterEdgeFrac`: directed half-edge fraction
  `e_{ij} = |{(u, v) ∈ V_i × V_j | G.Adj u v}| / (2 |E|)` (`main.tex:513`).
* `clusterEndpointFrac`, `maxClusterEndpointFrac`: `a_i = ∑_j e_{ij}` and `α_𝒞 = max_i a_i`
  (`main.tex:514, 525`).
* `clusteringModularity`, `graphModularity`: clustering modularity `Q_𝒞 = ∑_i (e_{ii} - a_i^2)` and
  graph modularity `Q = (Graph.ofSimpleGraph G).modularity` (`main.tex:515-516`).

## Main results

* `graph_modularityScore_intra_bounds`: general multigraph form of **Lemma 2** on `Graph α β`.
* `neg_half_le_graph_modularityScore`: universal lower bound `-1 / 2 ≤ G.modularityScore 𝒜` on
  any finite multigraph (`main.tex:515`).
* `clusterEdgeFrac_diag_eq`, `clusterEdgeFrac_offdiag_eq`, `sum_clusterEndpointFrac_eq_one`,
  `clusteringModularity_eq_graph_modularityScore`: exact bridge between Section 5's `e_{ij}, a_i,
  Q_𝒞` notation and `PaperLib.Combinatorics.Graph.Modularity`.
* `neg_half_le_clusteringModularity`, `clusteringModularity_lt_one`,
  `clusteringModularity_le_graphModularity`, `graphModularity_nonneg`, `graphModularity_lt_one`:
  modularity range bounds `Q_𝒞 ∈ [-1/2, 1)` and `Q ∈ [0, 1)` (`main.tex:515-516`).
* `modularity_intra_edge_bounds`: **Lemma 2** (`\label{lemma:modularity}`, `main.tex:519-526`),
  proving `Q_𝒞 ≤ ∑_i e_{ii} ≤ Q_𝒞 + α_𝒞`.
* `interCluster_edge_fraction_bounds`, `coarse_edge_fraction_bounds`,
  `coarse_edge_fraction_ge_one_sub_graphModularity`, `coarse_edge_count_ge_unnormalized`:
  inter-cluster and contracted coarse-graph edge lower bounds accounting for parallel edges
  (`main.tex:534-542`).
* `modularity_lemma_nonvacuity`, `modularity_lower_bound_sharpness`: concrete `C_4` non-vacuity
  witness (with nonzero intra-cluster, inter-cluster, and merged parallel edges) and `K_2`
  sharpness witness attaining `Q_𝒞 = -1 / 2`.
-/

public section

open Finset Set SimpleGraph
open scoped Graph

namespace Papers.arxiv_2504_17615

universe u v

private theorem sum_div_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ x ∈ s, f x / c) = (∑ x ∈ s, f x) / c := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]

/-! ### General Multigraph Modularity Bounds (`PaperLib.Combinatorics.Graph.Modularity`) -/

section MultigraphModularity

variable {α : Type u} {β : Type v}

/-- Maximum cluster endpoint fraction `α_𝒜 := max_{S ∈ 𝒜} vol_G(S) / vol(G)` for a vertex
partition `𝒜` of a finite multigraph `G : Graph α β` (and `0` when `𝒜 = ∅`). -/
noncomputable def graphMaxEndpointFrac (G : Graph α β) (𝒜 : Set (Set α)) : ℝ := by
  classical
  exact if 𝒜.Nonempty then
    sSup ((fun S : Set α ↦ (G.volume S : ℝ) / (G.graphVolume : ℝ)) '' 𝒜)
  else 0

/-- Evaluation of `graphMaxEndpointFrac` when `𝒜` is nonempty. -/
theorem graphMaxEndpointFrac_of_nonempty (G : Graph α β) {𝒜 : Set (Set α)} (h𝒜 : 𝒜.Nonempty) :
    graphMaxEndpointFrac G 𝒜 =
      sSup ((fun S : Set α ↦ (G.volume S : ℝ) / (G.graphVolume : ℝ)) '' 𝒜) := by
  classical
  simp [graphMaxEndpointFrac, h𝒜]

/-- General multigraph version of **Lemma 2** (`\label{lemma:modularity}`, `main.tex:519-526`):
for any finite multigraph `G : Graph α β` and vertex partition `𝒜`,
`G.modularityScore 𝒜 ≤ ∑ᶠ S ∈ 𝒜, innerEdges S / edgeCount ≤ G.modularityScore 𝒜 + α_𝒜`. -/
theorem graph_modularityScore_intra_bounds (G : Graph α β) [Finite V(G)] [Finite E(G)]
    {𝒜 : Set (Set α)} (h𝒜 : G.IsVertexPartition 𝒜) :
    G.modularityScore 𝒜 ≤
        (∑ᶠ S ∈ 𝒜, (G.innerEdges S : ℝ) / (G.edgeCount : ℝ)) ∧
      (∑ᶠ S ∈ 𝒜, (G.innerEdges S : ℝ) / (G.edgeCount : ℝ)) ≤
        G.modularityScore 𝒜 + graphMaxEndpointFrac G 𝒜 := by
  classical
  have hfin : 𝒜.Finite := h𝒜.finite
  rcases E(G).eq_empty_or_nonempty with hE | hE
  · have hM : G.edgeCount = 0 := Graph.edgeCount_of_edgeSet_eq_empty hE
    have hsum0 : (∑ᶠ S ∈ 𝒜, (G.innerEdges S : ℝ) / (G.edgeCount : ℝ)) = 0 := by
      simp [hM]
    have hα_nonneg : 0 ≤ graphMaxEndpointFrac G 𝒜 := by
      rcases 𝒜.eq_empty_or_nonempty with rfl | hne
      · simp [graphMaxEndpointFrac]
      · rw [graphMaxEndpointFrac_of_nonempty G hne]
        obtain ⟨S₀, hS₀⟩ := hne
        exact le_trans (by positivity)
          (le_csSup ((hfin.image _).bddAbove) (mem_image_of_mem _ hS₀))
    rw [Graph.modularityScore_of_edgeSet_eq_empty hE, hsum0]
    exact ⟨le_rfl, by linarith⟩
  · have hVne : V(G).Nonempty := by
      obtain ⟨e, he⟩ := hE
      obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
      exact ⟨x, hxy.left_mem⟩
    have h𝒜ne : 𝒜.Nonempty := by
      obtain ⟨x, hx⟩ := hVne
      rw [← h𝒜.sUnion_eq] at hx
      obtain ⟨S, hS, _⟩ := mem_sUnion.mp hx
      exact ⟨S, hS⟩
    have hvol_pos : (0 : ℝ) < (G.graphVolume : ℝ) := Nat.cast_pos.mpr (Graph.graphVolume_pos hE)
    have hsum_a : ∑ S ∈ hfin.toFinset, (G.volume S : ℝ) / (G.graphVolume : ℝ) = 1 := by
      rw [sum_div_eq]
      have hnat : ∑ S ∈ hfin.toFinset, G.volume S = G.graphVolume := by
        rw [← finsum_mem_eq_finite_toFinset_sum _ hfin, Graph.finsum_volume_of_isVertexPartition h𝒜]
      have hreal : (∑ S ∈ hfin.toFinset, (G.volume S : ℝ)) = (G.graphVolume : ℝ) := by
        rw [← Nat.cast_sum, hnat]
      rw [hreal, div_self hvol_pos.ne']
    have hQ : G.modularityScore 𝒜 =
        (∑ S ∈ hfin.toFinset, (G.innerEdges S : ℝ) / (G.edgeCount : ℝ)) -
          ∑ S ∈ hfin.toFinset, ((G.volume S : ℝ) / (G.graphVolume : ℝ)) ^ 2 := by
      rw [Graph.modularityScore_of_edgeSet_nonempty hE,
        finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_sub_distrib]
    have hinner : (∑ᶠ S ∈ 𝒜, (G.innerEdges S : ℝ) / (G.edgeCount : ℝ)) =
        ∑ S ∈ hfin.toFinset, (G.innerEdges S : ℝ) / (G.edgeCount : ℝ) :=
      finsum_mem_eq_finite_toFinset_sum _ hfin
    rw [hinner, hQ]
    constructor
    · have hsq_nonneg : 0 ≤ ∑ S ∈ hfin.toFinset, ((G.volume S : ℝ) / (G.graphVolume : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    · have hsq_le : ∑ S ∈ hfin.toFinset, ((G.volume S : ℝ) / (G.graphVolume : ℝ)) ^ 2 ≤
          graphMaxEndpointFrac G 𝒜 := by
        calc
          ∑ S ∈ hfin.toFinset, ((G.volume S : ℝ) / (G.graphVolume : ℝ)) ^ 2
            ≤ ∑ S ∈ hfin.toFinset,
                graphMaxEndpointFrac G 𝒜 * ((G.volume S : ℝ) / (G.graphVolume : ℝ)) := by
              refine Finset.sum_le_sum fun S hS ↦ ?_
              have hS_mem : S ∈ 𝒜 := hfin.mem_toFinset.mp hS
              have hle_α : (G.volume S : ℝ) / (G.graphVolume : ℝ) ≤
                  graphMaxEndpointFrac G 𝒜 := by
                rw [graphMaxEndpointFrac_of_nonempty G h𝒜ne]
                exact le_csSup ((hfin.image _).bddAbove) (mem_image_of_mem _ hS_mem)
              rw [sq]
              exact mul_le_mul_of_nonneg_right hle_α (by positivity)
          _ = graphMaxEndpointFrac G 𝒜 *
                ∑ S ∈ hfin.toFinset, (G.volume S : ℝ) / (G.graphVolume : ℝ) := by
              rw [← Finset.mul_sum]
          _ = graphMaxEndpointFrac G 𝒜 := by rw [hsum_a, mul_one]
      linarith

/-- Universal lower bound `-1 / 2 ≤ G.modularityScore 𝒜` for every vertex partition `𝒜` of a finite
multigraph `G : Graph α β` (`main.tex:515`, Brandes et al. 2008). -/
theorem neg_half_le_graph_modularityScore (G : Graph α β) [Finite V(G)] [Finite E(G)]
    {𝒜 : Set (Set α)} (h𝒜 : G.IsVertexPartition 𝒜) :
    -(1 / 2 : ℝ) ≤ G.modularityScore 𝒜 := by
  classical
  have hfin : 𝒜.Finite := h𝒜.finite
  rcases E(G).eq_empty_or_nonempty with hE | hE
  · rw [Graph.modularityScore_of_edgeSet_eq_empty hE]; norm_num
  · have hM_pos : (0 : ℝ) < (G.edgeCount : ℝ) := Nat.cast_pos.mpr (Graph.edgeCount_pos hE)
    have hvol_pos : (0 : ℝ) < (G.graphVolume : ℝ) := Nat.cast_pos.mpr (Graph.graphVolume_pos hE)
    have hvol_eq : (G.graphVolume : ℝ) = 2 * (G.edgeCount : ℝ) := by
      exact_mod_cast Graph.graphVolume_eq_two_mul_edgeCount G
    let a : Set α → ℝ := fun S ↦ (G.volume S : ℝ) / (G.graphVolume : ℝ)
    let e : Set α → ℝ := fun S ↦ (G.innerEdges S : ℝ) / (G.edgeCount : ℝ)
    have ha_nonneg : ∀ S, 0 ≤ a S := fun _ ↦ by positivity
    have he_nonneg : ∀ S, 0 ≤ e S := fun _ ↦ by positivity
    have hsum_a : ∑ S ∈ hfin.toFinset, a S = 1 := by
      dsimp only [a]
      rw [sum_div_eq]
      have hnat : ∑ S ∈ hfin.toFinset, G.volume S = G.graphVolume := by
        rw [← finsum_mem_eq_finite_toFinset_sum _ hfin, Graph.finsum_volume_of_isVertexPartition h𝒜]
      have hreal : (∑ S ∈ hfin.toFinset, (G.volume S : ℝ)) = (G.graphVolume : ℝ) := by
        rw [← Nat.cast_sum, hnat]
      rw [hreal, div_self hvol_pos.ne']
    have hQ : G.modularityScore 𝒜 =
        (∑ S ∈ hfin.toFinset, e S) - ∑ S ∈ hfin.toFinset, (a S) ^ 2 := by
      rw [Graph.modularityScore_of_edgeSet_nonempty hE,
        finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_sub_distrib]
    rw [hQ]
    by_cases hhalf : ∀ S ∈ hfin.toFinset, a S ≤ 1 / 2
    · have hsq_le : ∑ S ∈ hfin.toFinset, (a S) ^ 2 ≤ 1 / 2 := by
        calc
          ∑ S ∈ hfin.toFinset, (a S) ^ 2
            ≤ ∑ S ∈ hfin.toFinset, (1 / 2 : ℝ) * a S := by
              refine Finset.sum_le_sum fun S hS ↦ ?_
              rw [sq]
              exact mul_le_mul_of_nonneg_right (hhalf S hS) (ha_nonneg S)
          _ = (1 / 2 : ℝ) * ∑ S ∈ hfin.toFinset, a S := by rw [← Finset.mul_sum]
          _ = 1 / 2 := by rw [hsum_a, mul_one]
      have he_sum : 0 ≤ ∑ S ∈ hfin.toFinset, e S := Finset.sum_nonneg fun S _ ↦ he_nonneg S
      linarith
    · push Not at hhalf
      obtain ⟨S₀, hS₀, ha_gt⟩ := hhalf
      have heS₀ : 2 * a S₀ - 1 ≤ e S₀ := by
        have hv : G.volume S₀ = 2 * G.innerEdges S₀ + G.edgesBetween S₀ (V(G) \ S₀) :=
          Graph.volume_eq_two_mul_innerEdges_add_edgesBetween G S₀
        have hc : G.innerEdges S₀ + G.edgesBetween S₀ (V(G) \ S₀) +
            G.innerEdges (V(G) \ S₀) = G.edgeCount :=
          Graph.innerEdges_add_edgesBetween_add_innerEdges_compl G S₀
        have hnat : G.volume S₀ ≤ G.innerEdges S₀ + G.edgeCount := by omega
        have hreal : (G.volume S₀ : ℝ) ≤ (G.innerEdges S₀ : ℝ) + (G.edgeCount : ℝ) := by
          exact_mod_cast hnat
        dsimp only [a, e]
        rw [hvol_eq]
        have hdiv : 2 * ((G.volume S₀ : ℝ) / (2 * (G.edgeCount : ℝ))) - 1 =
            ((G.volume S₀ : ℝ) - (G.edgeCount : ℝ)) / (G.edgeCount : ℝ) := by
          field_simp
        rw [hdiv]
        exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
      have he_sum_ge : e S₀ ≤ ∑ S ∈ hfin.toFinset, e S :=
        Finset.single_le_sum (fun S _ ↦ he_nonneg S) hS₀
      have hrest_sum : ∑ S ∈ hfin.toFinset.erase S₀, a S = 1 - a S₀ := by
        have h := Finset.add_sum_erase hfin.toFinset a hS₀
        linarith
      have hrest_sq : ∑ S ∈ hfin.toFinset.erase S₀, (a S) ^ 2 ≤ (1 - a S₀) ^ 2 := by
        rw [← hrest_sum]
        calc
          ∑ S ∈ hfin.toFinset.erase S₀, (a S) ^ 2
            ≤ ∑ S ∈ hfin.toFinset.erase S₀, (∑ T ∈ hfin.toFinset.erase S₀, a T) * a S := by
              refine Finset.sum_le_sum fun S hS ↦ ?_
              rw [sq]
              exact mul_le_mul_of_nonneg_right
                (Finset.single_le_sum (fun T _ ↦ ha_nonneg T) hS) (ha_nonneg S)
          _ = (∑ T ∈ hfin.toFinset.erase S₀, a T) * ∑ S ∈ hfin.toFinset.erase S₀, a S := by
              rw [← Finset.mul_sum]
          _ = (∑ S ∈ hfin.toFinset.erase S₀, a S) ^ 2 := by rw [sq]
      have hsq_split : ∑ S ∈ hfin.toFinset, (a S) ^ 2 =
          (a S₀) ^ 2 + ∑ S ∈ hfin.toFinset.erase S₀, (a S) ^ 2 :=
        (Finset.add_sum_erase hfin.toFinset (fun S ↦ (a S) ^ 2) hS₀).symm
      have ha_le1 : a S₀ ≤ 1 := by
        have : a S₀ ≤ ∑ S ∈ hfin.toFinset, a S :=
          Finset.single_le_sum (fun S _ ↦ ha_nonneg S) hS₀
        linarith
      have hquad : -(1 / 2 : ℝ) ≤ (2 * a S₀ - 1) - (a S₀) ^ 2 - (1 - a S₀) ^ 2 := by
        have hident : (2 * a S₀ - 1) - (a S₀) ^ 2 - (1 - a S₀) ^ 2 = -2 * (1 - a S₀) ^ 2 := by ring
        rw [hident]
        have h1 : 0 ≤ 1 - a S₀ := by linarith
        have h2 : 1 - a S₀ ≤ 1 / 2 := by linarith
        nlinarith [h1, h2]
      linarith

end MultigraphModularity

/-! ### SimpleGraph Modularity and Bridge to `PaperLib.Combinatorics.Graph.Modularity` -/

section SimpleGraphDirectedEdges

variable {V : Type u}

/-- Ordered adjacent vertex pairs `(u, v) ∈ A × B` with `G.Adj u v`. -/
noncomputable def clusterDirectedEdges (G : SimpleGraph V) (A B : Finset V) :
    Finset (V × V) := by
  classical
  exact (A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2

/-- Membership characterization for `clusterDirectedEdges`. -/
theorem mem_clusterDirectedEdges_iff {G : SimpleGraph V} {A B : Finset V} {p : V × V} :
    p ∈ clusterDirectedEdges G A B ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2 := by
  classical
  simp [clusterDirectedEdges, and_assoc]

private lemma finite_vertexSet_ofSimpleGraph {V : Type u} [Finite V] (G : SimpleGraph V) :
    Finite V(Graph.ofSimpleGraph G) := by
  change Finite (Set.univ : Set V)
  exact Set.finite_univ

private lemma finite_edgeSet_ofSimpleGraph {V : Type u} [Finite V] (G : SimpleGraph V) :
    Finite E(Graph.ofSimpleGraph G) := by
  have : E(Graph.ofSimpleGraph G) = G.edgeSet := by ext e; simp
  rw [this]
  exact Set.toFinite _

/-- Graph modularity `Q := (Graph.ofSimpleGraph G).modularity` (`main.tex:516`), referencing
`PaperLib.Combinatorics.Graph.Modularity`. -/
noncomputable def graphModularity (G : SimpleGraph V) : ℝ :=
  (Graph.ofSimpleGraph G).modularity

/-- Graph modularity is nonnegative (`0 ≤ Q`, `main.tex:516`), directly from
`PaperLib.Combinatorics.Graph.Modularity`. -/
theorem graphModularity_nonneg [Finite V] (G : SimpleGraph V) : 0 ≤ graphModularity G := by
  have _ := finite_vertexSet_ofSimpleGraph G
  have _ := finite_edgeSet_ofSimpleGraph G
  exact Graph.modularity_nonneg (Graph.ofSimpleGraph G)

end SimpleGraphDirectedEdges

section SimpleGraphFintype

variable {V : Type u} [Fintype V]

/-- Fraction `e_{ij} := |{(u, v) ∈ C_i × C_j | G.Adj u v}| / (2 |E(G)|)` of half-edges directed
from cluster `A` to cluster `B` (`main.tex:513`). -/
noncomputable def clusterEdgeFrac (G : SimpleGraph V) (A B : Finset V) : ℝ :=
  ((clusterDirectedEdges G A B).card : ℝ) / (2 * ((edgeSetFinset G).card : ℝ))

/-- Off-diagonal count identity: for disjoint clusters `A` and `B`,
`|{(u, v) ∈ A × B | G.Adj u v}| = |E(A, B)|` (`main.tex:513`). -/
theorem card_clusterDirectedEdges_offdiag (G : SimpleGraph V) {A B : Finset V}
    (hdisj : Disjoint A B) :
    (clusterDirectedEdges G A B).card = (edgesBetween G A B).card := by
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2, hadj⟩ := mem_clusterDirectedEdges_iff.mp hp
    exact mem_edgesBetween_iff.mpr ⟨G.mem_edgeSet.mpr hadj, p.1, h1, p.2, h2, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    obtain ⟨h1A, _, _⟩ := mem_clusterDirectedEdges_iff.mp hp₁
    obtain ⟨_, h2B, _⟩ := mem_clusterDirectedEdges_iff.mp hp₂
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact (Finset.disjoint_left.mp hdisj h1A (h1 ▸ h2B)).elim
  · intro e he
    obtain ⟨heG, u, hu, v, hv, rfl⟩ := mem_edgesBetween_iff.mp he
    exact ⟨(u, v), mem_clusterDirectedEdges_iff.mpr ⟨hu, hv, G.mem_edgeSet.mp heG⟩, rfl⟩

/-- Off-diagonal half-edge fraction for disjoint clusters `A, B`:
`e_{A, B} = |E(A, B)| / (2 |E(G)|)` (`main.tex:513`). -/
theorem clusterEdgeFrac_offdiag_eq (G : SimpleGraph V) {A B : Finset V} (hdisj : Disjoint A B) :
    clusterEdgeFrac G A B =
      ((edgesBetween G A B).card : ℝ) / (2 * ((edgeSetFinset G).card : ℝ)) := by
  unfold clusterEdgeFrac
  rw [card_clusterDirectedEdges_offdiag G hdisj]

/-- Bridge: `(Graph.ofSimpleGraph G).edgeCount = (edgeSetFinset G).card`. -/
theorem ofSimpleGraph_edgeCount_eq (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).edgeCount = (edgeSetFinset G).card := by
  rw [Graph.edgeCount_def, card_edgeSetFinset_eq_ncard]
  have hEq : E(Graph.ofSimpleGraph G) = G.edgeSet := by ext e; simp
  rw [hEq]

/-- Bridge: `(Graph.ofSimpleGraph G).volume (C : Set V) = ∑ v ∈ C, G.degree v`. -/
theorem ofSimpleGraph_volume_eq (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    (Graph.ofSimpleGraph G).volume (C : Set V) = ∑ v ∈ C, G.degree v := by
  rw [Graph.volume_eq_finsum_of_subset (by simp),
    finsum_mem_eq_finite_toFinset_sum _ C.finite_toSet]
  have htoFin : C.finite_toSet.toFinset = C := by ext x; simp
  rw [htoFin]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact Graph.degree_ofSimpleGraph G v

/-- Graph modularity is strictly less than `1` whenever `E(G)` is nonempty (`Q < 1`,
`main.tex:516`), directly from `PaperLib.Combinatorics.Graph.Modularity`. -/
theorem graphModularity_lt_one (G : SimpleGraph V) (hE : (edgeSetFinset G).Nonempty) :
    graphModularity G < 1 := by
  have _ := finite_vertexSet_ofSimpleGraph G
  have _ := finite_edgeSet_ofSimpleGraph G
  have hE' : E(Graph.ofSimpleGraph G).Nonempty := by
    obtain ⟨e, he⟩ := hE
    exact ⟨e, by simpa using mem_edgeSetFinset.mp he⟩
  exact Graph.modularity_lt_one hE'

end SimpleGraphFintype

section SimpleGraphModularity

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Lift a `Finpartition (Finset.univ : Finset V)` to a `Set (Set V)` vertex partition of
`Graph.ofSimpleGraph G`. -/
def coeFinpartition (𝒞 : Finpartition (Finset.univ : Finset V)) : Set (Set V) :=
  ((↑) : Finset V → Set V) '' (𝒞.parts : Set (Finset V))

/-- `coeFinpartition 𝒞` is a valid `Graph.IsVertexPartition` of `Graph.ofSimpleGraph G`. -/
theorem isVertexPartition_ofSimpleGraph_coeFinpartition (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    (Graph.ofSimpleGraph G).IsVertexPartition (coeFinpartition 𝒞) := by
  have hdisj : (𝒞.parts : Set (Finset V)).PairwiseDisjoint (fun s : Finset V ↦ (s : Set V)) := by
    intro A hA B hB hne
    change Disjoint (A : Set V) (B : Set V)
    rw [Finset.disjoint_coe]
    exact 𝒞.supIndep.pairwiseDisjoint hA hB hne
  have hne : ∀ s ∈ 𝒞.parts, s.Nonempty := fun s hs ↦ 𝒞.nonempty_of_mem_parts hs
  have hcov : (⋃ s ∈ 𝒞.parts, (s : Set V)) = V(Graph.ofSimpleGraph G) := by
    ext v
    change (v ∈ ⋃ s ∈ 𝒞.parts, (s : Set V)) ↔ v ∈ (Set.univ : Set V)
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    obtain ⟨t, ht, hvt⟩ := 𝒞.exists_mem (Finset.mem_univ v)
    exact ⟨t, ht, hvt⟩
  exact (Graph.isVertexPartition_coe_finset hdisj hne hcov).1

/-- Fraction `a_i := ∑_{C' ∈ 𝒞} e_{i, C'}` of edge endpoints incident to cluster `C`
(`main.tex:514`). -/
noncomputable def clusterEndpointFrac (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) (C : Finset V) : ℝ :=
  ∑ C' ∈ 𝒞.parts, clusterEdgeFrac G C C'

/-- Clustering modularity `Q_𝒞 := ∑_{C ∈ 𝒞} (e_{C, C} - a_C^2)` (`main.tex:515`). -/
noncomputable def clusteringModularity (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) : ℝ :=
  ∑ C ∈ 𝒞.parts, (clusterEdgeFrac G C C - (clusterEndpointFrac G 𝒞 C) ^ 2)

/-- Maximum cluster endpoint fraction `α_𝒞 := max_{C ∈ 𝒞} a_C` (`main.tex:525`). -/
noncomputable def maxClusterEndpointFrac (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) : ℝ :=
  if h : 𝒞.parts.Nonempty then 𝒞.parts.sup' h (clusterEndpointFrac G 𝒞) else 0

/-- Diagonal count identity: `|{(u, v) ∈ C × C | G.Adj u v}| = 2 |E(G[C])|`. -/
theorem card_clusterDirectedEdges_diag (G : SimpleGraph V) (C : Finset V) :
    (clusterDirectedEdges G C C).card = 2 * (intraClusterEdges G C).card := by
  classical
  have hmaps : ∀ p ∈ clusterDirectedEdges G C C, s(p.1, p.2) ∈ intraClusterEdges G C := by
    intro p hp
    obtain ⟨h1, h2, hadj⟩ := mem_clusterDirectedEdges_iff.mp hp
    rw [mem_intraClusterEdges_iff]
    refine ⟨G.mem_edgeSet.mpr hadj, fun w hw ↦ ?_⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ e ∈ intraClusterEdges G C,
      ({p ∈ clusterDirectedEdges G C C | s(p.1, p.2) = e}).card = 2 := by
    intro e he
    obtain ⟨heG, hsub⟩ := mem_intraClusterEdges_iff.mp he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp heG
      have hu : u ∈ C := hsub u (Sym2.mem_mk_left u v)
      have hv : v ∈ C := hsub v (Sym2.mem_mk_right u v)
      have hEq : ({p ∈ clusterDirectedEdges G C C | s(p.1, p.2) = s(u, v)}) =
          {(u, v), (v, u)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, mem_clusterDirectedEdges_iff, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, hxy⟩; exact hxy
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hu, hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hv, hu, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hEq, Finset.card_pair]
      intro hpair
      exact huv.ne (Prod.mk.inj hpair).1
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Diagonal half-edge fraction equals the intra-cluster edge fraction:
`e_{C, C} = |E(G[C])| / |E(G)|` (`main.tex:521`). -/
theorem clusterEdgeFrac_diag_eq (G : SimpleGraph V) (C : Finset V) :
    clusterEdgeFrac G C C =
      ((intraClusterEdges G C).card : ℝ) / ((edgeSetFinset G).card : ℝ) := by
  unfold clusterEdgeFrac
  rw [card_clusterDirectedEdges_diag, Nat.cast_mul, Nat.cast_ofNat,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Summing directed edges from `C` over all clusters `C' ∈ 𝒞.parts` equals the total degree
volume `∑_{v ∈ C} deg_G(v)`. -/
theorem sum_card_clusterDirectedEdges_eq_volume (G : SimpleGraph V) [DecidableRel G.Adj]
    (𝒞 : Finpartition (Finset.univ : Finset V)) (C : Finset V) :
    ∑ C' ∈ 𝒞.parts, (clusterDirectedEdges G C C').card = ∑ v ∈ C, G.degree v := by
  have hdisj : Set.PairwiseDisjoint (𝒞.parts : Set (Finset V)) (clusterDirectedEdges G C) := by
    intro A hA B hB hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hpA hpB
    exact Finset.disjoint_left.mp (𝒞.supIndep.pairwiseDisjoint hA hB hne)
      (mem_clusterDirectedEdges_iff.mp hpA).2.1 (mem_clusterDirectedEdges_iff.mp hpB).2.1
  rw [← Finset.card_biUnion hdisj]
  have hbi : 𝒞.parts.biUnion (clusterDirectedEdges G C) = clusterDirectedEdges G C Finset.univ := by
    ext p
    simp only [Finset.mem_biUnion, mem_clusterDirectedEdges_iff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, hpC, _, hadj⟩; exact ⟨hpC, hadj⟩
    · rintro ⟨hpC, hadj⟩
      obtain ⟨C', hC', hp2⟩ := 𝒞.exists_mem (Finset.mem_univ p.2)
      exact ⟨C', hC', hpC, hp2, hadj⟩
  rw [hbi]
  have hbij : clusterDirectedEdges G C Finset.univ =
      C.biUnion fun v ↦ (G.neighborFinset v).map
        ⟨fun u ↦ (v, u), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨v, u⟩
    simp only [mem_clusterDirectedEdges_iff, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_map, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hvC, huv⟩; exact ⟨v, hvC, u, huv, rfl⟩
    · rintro ⟨v', hv'C, u', hv'u', hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨hv'C, hv'u'⟩
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
  · intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

/-- Bridge: `(Graph.ofSimpleGraph G).innerEdges (C : Set V) = (intraClusterEdges G C).card`. -/
theorem ofSimpleGraph_innerEdges_eq (G : SimpleGraph V) (C : Finset V) :
    (Graph.ofSimpleGraph G).innerEdges (C : Set V) = (intraClusterEdges G C).card := by
  rw [Graph.innerEdges_def, ← Set.ncard_coe_finset]
  congr 1
  ext e
  simp only [Graph.edgeSet_induce, Set.mem_ofPred_eq, Finset.mem_coe, mem_intraClusterEdges_iff]
  constructor
  · rintro ⟨x, y, hxy, hxC, hyC⟩
    have hlink : e = s(x, y) ∧ e ∈ G.edgeSet := by
      simpa [Graph.ofSimpleGraph] using hxy
    refine ⟨hlink.2, fun w hw ↦ ?_⟩
    rw [hlink.1] at hw
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
  · rintro ⟨he, hsub⟩
    induction e using Sym2.ind with
    | _ x y =>
      refine ⟨x, y, ?_, hsub x (Sym2.mem_mk_left x y), hsub y (Sym2.mem_mk_right x y)⟩
      simpa [Graph.ofSimpleGraph] using he

/-- Bridge: `clusterEndpointFrac G 𝒞 C` equals `vol_G(C) / vol(G)` in
`PaperLib.Combinatorics.Graph.Modularity`. -/
theorem clusterEndpointFrac_eq_graph_volume_div (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) (C : Finset V) :
    clusterEndpointFrac G 𝒞 C =
      ((Graph.ofSimpleGraph G).volume (C : Set V) : ℝ) /
        ((Graph.ofSimpleGraph G).graphVolume : ℝ) := by
  classical
  have _ := finite_vertexSet_ofSimpleGraph G
  have _ := finite_edgeSet_ofSimpleGraph G
  unfold clusterEndpointFrac clusterEdgeFrac
  rw [sum_div_eq, ← Nat.cast_sum, sum_card_clusterDirectedEdges_eq_volume G 𝒞 C,
    ← ofSimpleGraph_volume_eq G C, Graph.graphVolume_eq_two_mul_edgeCount,
    ofSimpleGraph_edgeCount_eq, Nat.cast_mul, Nat.cast_ofNat]

/-- Sum of cluster endpoint fractions equals `1` whenever `G` has at least one edge
(`main.tex:531`). -/
theorem sum_clusterEndpointFrac_eq_one (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) (hE : (edgeSetFinset G).Nonempty) :
    ∑ C ∈ 𝒞.parts, clusterEndpointFrac G 𝒞 C = 1 := by
  classical
  have _ := finite_vertexSet_ofSimpleGraph G
  have _ := finite_edgeSet_ofSimpleGraph G
  have hE_ne : E(Graph.ofSimpleGraph G).Nonempty := by
    obtain ⟨e, he⟩ := hE
    exact ⟨e, by simpa using mem_edgeSetFinset.mp he⟩
  have hvol_pos : (0 : ℝ) < ((Graph.ofSimpleGraph G).graphVolume : ℝ) :=
    Nat.cast_pos.mpr (Graph.graphVolume_pos hE_ne)
  have hpart := isVertexPartition_ofSimpleGraph_coeFinpartition G 𝒞
  have hsum_vol : ∑ C ∈ 𝒞.parts, (Graph.ofSimpleGraph G).volume (C : Set V) =
      (Graph.ofSimpleGraph G).graphVolume := by
    have hfin := hpart.finite
    have h1 := Graph.finsum_volume_of_isVertexPartition hpart
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h1
    have htoFin : hfin.toFinset = 𝒞.parts.image (fun s : Finset V ↦ (s : Set V)) := by
      ext S
      simp [coeFinpartition]
    rw [htoFin, Finset.sum_image] at h1
    · exact h1
    · intro A _ B _ hAB; exact Finset.coe_injective hAB
  calc
    ∑ C ∈ 𝒞.parts, clusterEndpointFrac G 𝒞 C
      = ∑ C ∈ 𝒞.parts,
          ((Graph.ofSimpleGraph G).volume (C : Set V) : ℝ) /
            ((Graph.ofSimpleGraph G).graphVolume : ℝ) :=
        Finset.sum_congr rfl fun C _ ↦ clusterEndpointFrac_eq_graph_volume_div G 𝒞 C
    _ = (∑ C ∈ 𝒞.parts, ((Graph.ofSimpleGraph G).volume (C : Set V) : ℝ)) /
          ((Graph.ofSimpleGraph G).graphVolume : ℝ) := sum_div_eq _ _ _
    _ = ((Graph.ofSimpleGraph G).graphVolume : ℝ) /
          ((Graph.ofSimpleGraph G).graphVolume : ℝ) := by rw [← Nat.cast_sum, hsum_vol]
    _ = 1 := div_self hvol_pos.ne'

/-- Exact bridge theorem: Section 5's `clusteringModularity G 𝒞` equals
`(Graph.ofSimpleGraph G).modularityScore (coeFinpartition 𝒞)` in
`PaperLib.Combinatorics.Graph.Modularity`. -/
theorem clusteringModularity_eq_graph_modularityScore (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    clusteringModularity G 𝒞 =
      (Graph.ofSimpleGraph G).modularityScore (coeFinpartition 𝒞) := by
  classical
  have hpart := isVertexPartition_ofSimpleGraph_coeFinpartition G 𝒞
  rcases (edgeSetFinset G).eq_empty_or_nonempty with hE | hE
  · have hE' : E(Graph.ofSimpleGraph G) = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      intro he
      have heG : e ∈ G.edgeSet := by simpa using he
      have : e ∈ edgeSetFinset G := mem_edgeSetFinset.mpr heG
      rw [hE] at this
      exact Finset.notMem_empty e this
    rw [Graph.modularityScore_of_edgeSet_eq_empty hE']
    unfold clusteringModularity clusterEndpointFrac clusterEdgeFrac
    simp [hE]
  · have hE' : E(Graph.ofSimpleGraph G).Nonempty := by
      obtain ⟨e, he⟩ := hE
      exact ⟨e, by simpa using mem_edgeSetFinset.mp he⟩
    have hfin := hpart.finite
    rw [Graph.modularityScore_of_edgeSet_nonempty hE',
      finsum_mem_eq_finite_toFinset_sum _ hfin]
    have htoFin : hfin.toFinset = 𝒞.parts.image (fun s : Finset V ↦ (s : Set V)) := by
      ext S
      simp [coeFinpartition]
    rw [htoFin, Finset.sum_image (fun A _ B _ hAB ↦ Finset.coe_injective hAB)]
    unfold clusteringModularity
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [clusterEdgeFrac_diag_eq, ofSimpleGraph_innerEdges_eq, ofSimpleGraph_edgeCount_eq,
      clusterEndpointFrac_eq_graph_volume_div G 𝒞 C]

/-- Clustering modularity lower bound `-1 / 2 ≤ Q_𝒞` (`main.tex:515`). -/
theorem neg_half_le_clusteringModularity (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    -(1 / 2 : ℝ) ≤ clusteringModularity G 𝒞 := by
  have _ := finite_vertexSet_ofSimpleGraph G
  have _ := finite_edgeSet_ofSimpleGraph G
  rw [clusteringModularity_eq_graph_modularityScore]
  exact neg_half_le_graph_modularityScore (Graph.ofSimpleGraph G)
    (isVertexPartition_ofSimpleGraph_coeFinpartition G 𝒞)

/-- Clustering modularity strict upper bound `Q_𝒞 < 1` when `E(G)` is nonempty (`main.tex:515`). -/
theorem clusteringModularity_lt_one (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) (hE : (edgeSetFinset G).Nonempty) :
    clusteringModularity G 𝒞 < 1 := by
  have _ := finite_vertexSet_ofSimpleGraph G
  have _ := finite_edgeSet_ofSimpleGraph G
  have hE' : E(Graph.ofSimpleGraph G).Nonempty := by
    obtain ⟨e, he⟩ := hE
    exact ⟨e, by simpa using mem_edgeSetFinset.mp he⟩
  rw [clusteringModularity_eq_graph_modularityScore]
  exact Graph.modularityScore_lt_one hE' (isVertexPartition_ofSimpleGraph_coeFinpartition G 𝒞)

/-- Every clustering modularity is bounded above by the graph modularity: `Q_𝒞 ≤ Q`
(`main.tex:516`). -/
theorem clusteringModularity_le_graphModularity (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    clusteringModularity G 𝒞 ≤ graphModularity G := by
  have _ := finite_vertexSet_ofSimpleGraph G
  rw [clusteringModularity_eq_graph_modularityScore, graphModularity]
  exact Graph.modularityScore_le_modularity (isVertexPartition_ofSimpleGraph_coeFinpartition G 𝒞)

/-! ### Lemma 2 (`lemma:modularity`) and Coarse-Graph Edge Fraction Bounds -/

/-- **Lemma 2** (`\label{lemma:modularity}`, `main.tex:519-526`):
for any finite simple graph `G` with at least one edge and any clustering `𝒞`, the total fraction
of edges connecting nodes within the same cluster satisfies
`Q_𝒞 ≤ ∑_{C ∈ 𝒞} e_{C, C} ≤ Q_𝒞 + α_𝒞`, where `α_𝒞 = max_{C ∈ 𝒞} a_C`. -/
theorem modularity_intra_edge_bounds (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) (hE : (edgeSetFinset G).Nonempty) :
    clusteringModularity G 𝒞 ≤ ∑ C ∈ 𝒞.parts, clusterEdgeFrac G C C ∧
      ∑ C ∈ 𝒞.parts, clusterEdgeFrac G C C ≤
        clusteringModularity G 𝒞 + maxClusterEndpointFrac G 𝒞 := by
  have hne : 𝒞.parts.Nonempty := by
    obtain ⟨e, he⟩ := hE
    induction e using Sym2.ind with
    | _ u _ => exact ⟨𝒞.part u, 𝒞.part_mem.mpr (Finset.mem_univ u)⟩
  have hQ : clusteringModularity G 𝒞 =
      (∑ C ∈ 𝒞.parts, clusterEdgeFrac G C C) -
        ∑ C ∈ 𝒞.parts, (clusterEndpointFrac G 𝒞 C) ^ 2 := by
    unfold clusteringModularity
    rw [Finset.sum_sub_distrib]
  have ha_nonneg : ∀ C ∈ 𝒞.parts, 0 ≤ clusterEndpointFrac G 𝒞 C := fun C _ ↦
    Finset.sum_nonneg fun _ _ ↦ by unfold clusterEdgeFrac; positivity
  have hsum_a : ∑ C ∈ 𝒞.parts, clusterEndpointFrac G 𝒞 C = 1 :=
    sum_clusterEndpointFrac_eq_one G 𝒞 hE
  rw [hQ]
  constructor
  · have hsq : 0 ≤ ∑ C ∈ 𝒞.parts, (clusterEndpointFrac G 𝒞 C) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  · have hsq_le : ∑ C ∈ 𝒞.parts, (clusterEndpointFrac G 𝒞 C) ^ 2 ≤
        maxClusterEndpointFrac G 𝒞 := by
      calc
        ∑ C ∈ 𝒞.parts, (clusterEndpointFrac G 𝒞 C) ^ 2
          ≤ ∑ C ∈ 𝒞.parts, maxClusterEndpointFrac G 𝒞 * clusterEndpointFrac G 𝒞 C := by
            refine Finset.sum_le_sum fun C hC ↦ ?_
            have hle : clusterEndpointFrac G 𝒞 C ≤ maxClusterEndpointFrac G 𝒞 := by
              unfold maxClusterEndpointFrac
              simp only [hne, ↓reduceDIte]
              exact Finset.le_sup' (clusterEndpointFrac G 𝒞) hC
            rw [sq]
            exact mul_le_mul_of_nonneg_right hle (ha_nonneg C hC)
        _ = maxClusterEndpointFrac G 𝒞 * ∑ C ∈ 𝒞.parts, clusterEndpointFrac G 𝒞 C := by
            rw [← Finset.mul_sum]
        _ = maxClusterEndpointFrac G 𝒞 := by rw [hsum_a, mul_one]
    linarith

/-- Inter-cluster edge fraction bounds (`main.tex:534`):
`1 - Q_𝒞 - α_𝒞 ≤ |E_inter(G, 𝒞)| / |E(G)| ≤ 1 - Q_𝒞`. -/
theorem interCluster_edge_fraction_bounds (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) (hE : (edgeSetFinset G).Nonempty) :
    1 - clusteringModularity G 𝒞 - maxClusterEndpointFrac G 𝒞 ≤
        ((interClusterEdges G 𝒞).card : ℝ) / ((edgeSetFinset G).card : ℝ) ∧
      ((interClusterEdges G 𝒞).card : ℝ) / ((edgeSetFinset G).card : ℝ) ≤
        1 - clusteringModularity G 𝒞 := by
  have hEpos : (0 : ℝ) < ((edgeSetFinset G).card : ℝ) := Nat.cast_pos.mpr hE.card_pos
  have hsplit : (∑ C ∈ 𝒞.parts, clusterEdgeFrac G C C) +
      ((interClusterEdges G 𝒞).card : ℝ) / ((edgeSetFinset G).card : ℝ) = 1 := by
    have hdiag : ∑ C ∈ 𝒞.parts, clusterEdgeFrac G C C =
        (∑ C ∈ 𝒞.parts, ((intraClusterEdges G C).card : ℝ)) / ((edgeSetFinset G).card : ℝ) := by
      rw [← sum_div_eq]
      exact Finset.sum_congr rfl fun C _ ↦ clusterEdgeFrac_diag_eq G C
    rw [hdiag, ← add_div, ← Nat.cast_sum, ← Nat.cast_add,
      ← card_edgeSetFinset_eq_intra_add_inter G 𝒞, div_self hEpos.ne']
  obtain ⟨hlo, hhi⟩ := modularity_intra_edge_bounds G 𝒞 hE
  constructor <;> linarith

/-- Contracted coarse-graph edge fraction bounds accounting for merged parallel edges
(`main.tex:535-536`): letting `p_𝒞 = parallelEdgeCount G 𝒞 / |E(G)|`,
`1 - Q_𝒞 - α_𝒞 - p_𝒞 ≤ |E(G')| / |E(G)| ≤ 1 - Q_𝒞 - p_𝒞`. -/
theorem coarse_edge_fraction_bounds (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) (hE : (edgeSetFinset G).Nonempty) :
    1 - clusteringModularity G 𝒞 - maxClusterEndpointFrac G 𝒞 -
          ((parallelEdgeCount G 𝒞 : ℝ) / ((edgeSetFinset G).card : ℝ)) ≤
        ((edgeSetFinset (contractSimpleGraph G 𝒞)).card : ℝ) / ((edgeSetFinset G).card : ℝ) ∧
      ((edgeSetFinset (contractSimpleGraph G 𝒞)).card : ℝ) / ((edgeSetFinset G).card : ℝ) ≤
        1 - clusteringModularity G 𝒞 -
          ((parallelEdgeCount G 𝒞 : ℝ) / ((edgeSetFinset G).card : ℝ)) := by
  have hpar : ((interClusterEdges G 𝒞).card : ℝ) / ((edgeSetFinset G).card : ℝ) =
      ((edgeSetFinset (contractSimpleGraph G 𝒞)).card : ℝ) / ((edgeSetFinset G).card : ℝ) +
        (parallelEdgeCount G 𝒞 : ℝ) / ((edgeSetFinset G).card : ℝ) := by
    rw [← add_div, ← Nat.cast_add, ← card_interClusterEdges_eq_contract_add_parallel G 𝒞]
  obtain ⟨hlo, hhi⟩ := interCluster_edge_fraction_bounds G 𝒞 hE
  constructor <;> linarith

/-- Coarse-graph edge fraction lower bound in terms of the graph modularity `Q` (`main.tex:542`):
`1 - Q - α_𝒞 - p_𝒞 ≤ |E(G')| / |E(G)|`. -/
theorem coarse_edge_fraction_ge_one_sub_graphModularity (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) (hE : (edgeSetFinset G).Nonempty) :
    1 - graphModularity G - maxClusterEndpointFrac G 𝒞 -
        ((parallelEdgeCount G 𝒞 : ℝ) / ((edgeSetFinset G).card : ℝ)) ≤
      ((edgeSetFinset (contractSimpleGraph G 𝒞)).card : ℝ) / ((edgeSetFinset G).card : ℝ) := by
  have hQ := clusteringModularity_le_graphModularity G 𝒞
  have hlo := (coarse_edge_fraction_bounds G 𝒞 hE).1
  linarith

/-- Unnormalized form matching the literal prose expression on `main.tex:536`:
`1 - Q_𝒞 - α_𝒞 - parallelEdgeCount G 𝒞 ≤ |E(G')|`. -/
theorem coarse_edge_count_ge_unnormalized (G : SimpleGraph V)
    (𝒞 : Finpartition (Finset.univ : Finset V)) (hE : (edgeSetFinset G).Nonempty) :
    1 - clusteringModularity G 𝒞 - maxClusterEndpointFrac G 𝒞 - (parallelEdgeCount G 𝒞 : ℝ) ≤
      ((edgeSetFinset (contractSimpleGraph G 𝒞)).card : ℝ) := by
  have hE1 : (1 : ℝ) ≤ ((edgeSetFinset G).card : ℝ) := by
    exact_mod_cast hE.card_pos
  have h1 := (coarse_edge_fraction_bounds G 𝒞 hE).1
  have hpar_le : (parallelEdgeCount G 𝒞 : ℝ) / ((edgeSetFinset G).card : ℝ) ≤
      (parallelEdgeCount G 𝒞 : ℝ) :=
    div_le_self (Nat.cast_nonneg _) hE1
  have hcoarse_le :
      ((edgeSetFinset (contractSimpleGraph G 𝒞)).card : ℝ) / ((edgeSetFinset G).card : ℝ) ≤
        ((edgeSetFinset (contractSimpleGraph G 𝒞)).card : ℝ) :=
    div_le_self (Nat.cast_nonneg _) hE1
  linarith

end SimpleGraphModularity

/-! ### Non-Vacuity and Modularity Sharpness Witnesses -/

section ModularityWitnesses

/-- The 4-cycle `C_4` on `Fin 4` with edges `{0,1}, {1,2}, {2,3}, {3,0}`. -/
private def cycle4Graph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}

/-- Two-cluster partition `{{0, 1}, {2, 3}}` of `C_4`: 2 intra-cluster edges and 2 parallel
inter-cluster edges merging into 1 coarse edge. -/
private def cycle4Clustering : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {{0, 1}, {2, 3}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hXY
    change Disjoint X Y
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
      first | exact (hXY rfl).elim | decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Concrete non-vacuity witness for **Lemma 2** (`modularity_intra_edge_bounds`) and
`coarse_edge_fraction_bounds` on the 4-cycle `C_4` clustered as `{{0, 1}, {2, 3}}`:
`|E| = 4`, `Q_𝒞 = 0`, `∑ e_{ii} = 1 / 2`, `α_𝒞 = 1 / 2`, `parallelEdgeCount = 1`, and
`|E(G')| = 1`, so `0 ≤ 1 / 2 ≤ 0 + 1 / 2` and `1 - 0 - 1/2 - 1/4 = 1/4 ≤ 1/4`. -/
theorem modularity_lemma_nonvacuity :
    ∃ (G : SimpleGraph (Fin 4)) (𝒞 : Finpartition (Finset.univ : Finset (Fin 4))),
      (edgeSetFinset G).Nonempty ∧
      clusteringModularity G 𝒞 = 0 ∧
      (∑ C ∈ 𝒞.parts, clusterEdgeFrac G C C) = 1 / 2 ∧
      maxClusterEndpointFrac G 𝒞 = 1 / 2 ∧
      parallelEdgeCount G 𝒞 = 1 ∧
      (edgeSetFinset (contractSimpleGraph G 𝒞)).card = 1 := by
  refine ⟨cycle4Graph, cycle4Clustering, ?_⟩
  have hE_eq : edgeSetFinset cycle4Graph = {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSetFinset, SimpleGraph.mem_edgeSet]
      fin_cases u <;> fin_cases v <;> simp [cycle4Graph]
  have hE_card : (edgeSetFinset cycle4Graph).card = 4 := by rw [hE_eq]; decide
  have hE_ne : (edgeSetFinset cycle4Graph).Nonempty := Finset.card_pos.mp (by omega)
  have hintra01 : intraClusterEdges cycle4Graph {0, 1} = {s(0, 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_intraClusterEdges_iff, SimpleGraph.mem_edgeSet]
      fin_cases u <;> fin_cases v <;> simp [cycle4Graph]
  have hintra23 : intraClusterEdges cycle4Graph {2, 3} = {s(2, 3)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_intraClusterEdges_iff, SimpleGraph.mem_edgeSet]
      fin_cases u <;> fin_cases v <;> simp [cycle4Graph]
  have hbet01 : edgesBetween cycle4Graph {0, 1} {2, 3} = {s(1, 2), s(3, 0)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgesBetween_iff, SimpleGraph.mem_edgeSet]
      fin_cases u <;> fin_cases v <;> simp [cycle4Graph]
  have hdisj0123 : Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} := by decide
  have he01_01 : clusterEdgeFrac cycle4Graph {0, 1} {0, 1} = 1 / 4 := by
    rw [clusterEdgeFrac_diag_eq, hintra01, hE_card]; norm_num
  have he23_23 : clusterEdgeFrac cycle4Graph {2, 3} {2, 3} = 1 / 4 := by
    rw [clusterEdgeFrac_diag_eq, hintra23, hE_card]; norm_num
  have he01_23 : clusterEdgeFrac cycle4Graph {0, 1} {2, 3} = 1 / 4 := by
    rw [clusterEdgeFrac_offdiag_eq cycle4Graph hdisj0123, hbet01, hE_card]
    have hc : ({s((1 : Fin 4), (2 : Fin 4)), s(3, 0)} : Finset (Sym2 (Fin 4))).card = 2 := by
      decide
    rw [hc]; norm_num
  have he23_01 : clusterEdgeFrac cycle4Graph {2, 3} {0, 1} = 1 / 4 := by
    rw [clusterEdgeFrac_offdiag_eq cycle4Graph hdisj0123.symm, edgesBetween_comm, hbet01, hE_card]
    have hc : ({s((1 : Fin 4), (2 : Fin 4)), s(3, 0)} : Finset (Sym2 (Fin 4))).card = 2 := by
      decide
    rw [hc]; norm_num
  have hparts_eq : cycle4Clustering.parts = {{0, 1}, {2, 3}} := rfl
  have hne_pair : ({0, 1} : Finset (Fin 4)) ≠ {2, 3} := by decide
  have ha01 : clusterEndpointFrac cycle4Graph cycle4Clustering {0, 1} = 1 / 2 := by
    unfold clusterEndpointFrac
    rw [hparts_eq, Finset.sum_pair hne_pair, he01_01, he01_23]
    norm_num
  have ha23 : clusterEndpointFrac cycle4Graph cycle4Clustering {2, 3} = 1 / 2 := by
    unfold clusterEndpointFrac
    rw [hparts_eq, Finset.sum_pair hne_pair, he23_01, he23_23]
    norm_num
  have hQ : clusteringModularity cycle4Graph cycle4Clustering = 0 := by
    unfold clusteringModularity
    rw [hparts_eq, Finset.sum_pair hne_pair, he01_01, he23_23, ha01, ha23]
    norm_num
  have hsum_e : (∑ C ∈ cycle4Clustering.parts, clusterEdgeFrac cycle4Graph C C) = 1 / 2 := by
    rw [hparts_eq, Finset.sum_pair hne_pair, he01_01, he23_23]
    norm_num
  have hα : maxClusterEndpointFrac cycle4Graph cycle4Clustering = 1 / 2 := by
    unfold maxClusterEndpointFrac
    have hne' : cycle4Clustering.parts.Nonempty := ⟨{0, 1}, by decide⟩
    simp only [hne', ↓reduceDIte]
    have h1 : cycle4Clustering.parts.sup' hne' (clusterEndpointFrac cycle4Graph cycle4Clustering) =
        max (clusterEndpointFrac cycle4Graph cycle4Clustering {0, 1})
            (clusterEndpointFrac cycle4Graph cycle4Clustering {2, 3}) := by
      simp [hparts_eq]
    rw [h1, ha01, ha23, max_self]
  have hinter_card : (interClusterEdges cycle4Graph cycle4Clustering).card = 2 := by
    have h := card_edgeSetFinset_eq_intra_add_inter cycle4Graph cycle4Clustering
    rw [hE_card, hparts_eq, Finset.sum_pair hne_pair, hintra01, hintra23] at h
    simp only [Finset.card_singleton] at h
    omega
  have hcoarse_card :
      (edgeSetFinset (contractSimpleGraph cycle4Graph cycle4Clustering)).card = 1 := by
    let c01 : cycle4Clustering.parts := ⟨{0, 1}, by decide⟩
    let c23 : cycle4Clustering.parts := ⟨{2, 3}, by decide⟩
    have hne_c : c01 ≠ c23 := by intro h; exact hne_pair (congrArg Subtype.val h)
    have hEq_coarse :
        edgeSetFinset (contractSimpleGraph cycle4Graph cycle4Clustering) = {s(c01, c23)} := by
      ext e'
      induction e' using Sym2.ind with
      | _ A B =>
        rw [mem_edgeSetFinset, SimpleGraph.mem_edgeSet, contractSimpleGraph_adj_iff,
          Finset.mem_singleton, Sym2.eq_iff]
        have hA : A = c01 ∨ A = c23 := by
          rcases A with ⟨S, hS⟩
          have hS' : S ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := hS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hS'
          rcases hS' with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hB : B = c01 ∨ B = c23 := by
          rcases B with ⟨S, hS⟩
          have hS' : S ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := hS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hS'
          rcases hS' with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
        · constructor
          · rintro ⟨h, _⟩; exact (h rfl).elim
          · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact (hne_c h).elim
        · constructor
          · intro _; exact Or.inl ⟨rfl, rfl⟩
          · intro _; exact ⟨hne_c, 1, by simp [c01], 2, by simp [c23], by simp [cycle4Graph]⟩
        · constructor
          · intro _; exact Or.inr ⟨rfl, rfl⟩
          · intro _
            exact ⟨hne_c.symm, 2, by simp [c23], 1, by simp [c01], by simp [cycle4Graph]⟩
        · constructor
          · rintro ⟨h, _⟩; exact (h rfl).elim
          · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact (hne_c h.symm).elim
    rw [hEq_coarse, Finset.card_singleton]
  have hpar_card : parallelEdgeCount cycle4Graph cycle4Clustering = 1 := by
    have h := card_interClusterEdges_eq_contract_add_parallel cycle4Graph cycle4Clustering
    omega
  exact ⟨hE_ne, hQ, hsum_e, hα, hpar_card, hcoarse_card⟩

/-- Sharpness of the modularity lower bound `Q_𝒞 ≥ -1 / 2` (`main.tex:515`): on `K_2` with
discrete clustering `{{0}, {1}}`, `clusteringModularity (⊤ : SimpleGraph (Fin 2)) ⊥ = -1 / 2`. -/
theorem modularity_lower_bound_sharpness :
    clusteringModularity (⊤ : SimpleGraph (Fin 2)) (⊥ : Finpartition (Finset.univ : Finset (Fin 2)))
      = -(1 / 2 : ℝ) := by
  have hE : (edgeSetFinset (⊤ : SimpleGraph (Fin 2))).card = 1 := by
    rw [edgeSetFinset_eq_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  have hparts : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts = {{0}, {1}} := by
    ext S
    rw [Finpartition.mem_bot_iff]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl⟩; fin_cases a <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hne : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have hdisj : Disjoint ({0} : Finset (Fin 2)) {1} := by decide
  have hintra0 : intraClusterEdges (⊤ : SimpleGraph (Fin 2)) {0} = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_intraClusterEdges_iff, SimpleGraph.mem_edgeSet]
      fin_cases u <;> fin_cases v <;> simp
  have hintra1 : intraClusterEdges (⊤ : SimpleGraph (Fin 2)) {1} = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_intraClusterEdges_iff, SimpleGraph.mem_edgeSet]
      fin_cases u <;> fin_cases v <;> simp
  have hbet : edgesBetween (⊤ : SimpleGraph (Fin 2)) {0} {1} = {s(0, 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgesBetween_iff, SimpleGraph.mem_edgeSet]
      fin_cases u <;> fin_cases v <;> simp
  have he00 : clusterEdgeFrac (⊤ : SimpleGraph (Fin 2)) {0} {0} = 0 := by
    rw [clusterEdgeFrac_diag_eq, hintra0]; simp
  have he11 : clusterEdgeFrac (⊤ : SimpleGraph (Fin 2)) {1} {1} = 0 := by
    rw [clusterEdgeFrac_diag_eq, hintra1]; simp
  have he01 : clusterEdgeFrac (⊤ : SimpleGraph (Fin 2)) {0} {1} = 1 / 2 := by
    rw [clusterEdgeFrac_offdiag_eq _ hdisj, hbet, hE]; norm_num
  have he10 : clusterEdgeFrac (⊤ : SimpleGraph (Fin 2)) {1} {0} = 1 / 2 := by
    rw [clusterEdgeFrac_offdiag_eq _ hdisj.symm, edgesBetween_comm, hbet, hE]; norm_num
  have ha0 : clusterEndpointFrac (⊤ : SimpleGraph (Fin 2)) ⊥ {0} = 1 / 2 := by
    unfold clusterEndpointFrac
    rw [hparts, Finset.sum_pair hne, he00, he01]; norm_num
  have ha1 : clusterEndpointFrac (⊤ : SimpleGraph (Fin 2)) ⊥ {1} = 1 / 2 := by
    unfold clusterEndpointFrac
    rw [hparts, Finset.sum_pair hne, he10, he11]; norm_num
  unfold clusteringModularity
  rw [hparts, Finset.sum_pair hne, he00, he11, ha0, ha1]
  norm_num

end ModularityWitnesses

end Papers.arxiv_2504_17615
