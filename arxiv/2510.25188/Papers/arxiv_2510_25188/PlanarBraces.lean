module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav De, "A Tight Lower Bound on Cubic
   Vertices and Upper Bounds on Thin and Non-thin edges in Planar Braces", arXiv:2510.25188,
   https://arxiv.org/abs/2510.25188. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
public import Papers.arxiv_2510_25188.BoxGridBraces
public import Papers.arxiv_2510_25188.HeLuThinEdges

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card

/-!
# Cubic Vertices, Thin Edges, and Nonthin Edges in Planar Braces

This module formalizes the main theorems of Koustav De (`arXiv:2510.25188`, Sections 1.2–6.1)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Planar bipartite edge bound**:
  `planar_bipartite_edgeSet_ncard_le` (`|E(G)| + 4 ≤ 2 |V(G)|` for `3 ≤ |V(G)|`).
* **Non-existence of planar braces without cubic vertices**:
  `not_exists_planar_brace_min_degree_four` and `not_exists_planar_brace_without_cubic_of_six_le`
  (with `6 ≤ |V(G)|`, since $C_4$ and $K_2$ are smaller planar braces with zero cubic vertices).
* **Tight lower bound on cubic vertices**:
  `eight_le_ncard_cubicVertices_of_planar_brace` (`8 ≤ n_3` for planar braces on `6 ≤ |V(G)|`
  vertices), together with sharpness on the 3-cube `hypercubeGraph 3`
  (`hypercubeThree_planar_brace_eight_cubic`) and the infinite prism-grid family `boxGridGraph r`
  (`ncard_cubicVertices_boxGridGraph`, `boxGridCycleEdges_subset_thinEdges`,
  `four_mul_le_ncard_thinEdges_boxGridGraph`).
* **Upper bound on nonthin non-cubic edges**:
  `nonthinNoncubicGraph_isAcyclic_and_ncard_le` (`|E(G_NT)| + 9 ≤ |V(G)|` whenever
  `6 ≤ |V(G)|` and `S₁ = {v | 4 ≤ d(v)}` is nonempty, or whenever `9 ≤ |V(G)|`).
* **Thin-edge analysis**:
  `planar_brace_thinEdges_analysis` proves the He–Lu lower bound
  `|E_T| ≥ |V| - (5/2) n_3 + 1`, shows that `8 ≤ n_3` bounds this lower-bound formula above by
  `|V| - 19`, and proves the true Euler upper bound `|E_T| ≤ 2 |V| - 4`, while
  `isAcyclic_nonthinNoncubicGraph` (from `HeLuThinEdges`) confirms the forest theorem remains
  valid for all planar braces (Section 6.1).
-/

public section

namespace Papers.arxiv_2510_25188

open SimpleGraph Set Function

section PlanarBipartiteBounds

variable {V : Type*}

/-- Every bipartite simple graph is triangle-free (`G.CliqueFree 3`). -/
theorem planar_bipartite_cliqueFree_three {G : SimpleGraph V} (hbip : G.IsBipartite) :
    G.CliqueFree 3 := by
  obtain ⟨c⟩ := hbip
  exact c.colorable.cliqueFree (by decide)

/-- **Planar Bipartite Edge Bound**: any finite topologically planar bipartite simple graph `G`
on `3 ≤ |V(G)|` vertices satisfies `|E(G)| + 4 ≤ 2 * |V(G)|`. -/
theorem planar_bipartite_edgeSet_ncard_le [Finite V] {G : SimpleGraph V}
    (hplan : G.IsTopologicallyPlanar) (hbip : G.IsBipartite) (h3 : 3 ≤ Nat.card V) :
    G.edgeSet.ncard + 4 ≤ 2 * Nat.card V :=
  hplan.euler_edge_bounds.2 h3 (planar_bipartite_cliqueFree_three hbip)

/-- Real-valued form of `planar_bipartite_edgeSet_ncard_le`: `|E(G)| ≤ 2 * |V(G)| - 4`. -/
theorem planar_bipartite_edgeSet_real_le [Finite V] {G : SimpleGraph V}
    (hplan : G.IsTopologicallyPlanar) (hbip : G.IsBipartite) (h3 : 3 ≤ Nat.card V) :
    (G.edgeSet.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) - 4 := by
  have hnat : (G.edgeSet.ncard : ℝ) + 4 ≤ 2 * (Nat.card V : ℝ) := by
    exact_mod_cast planar_bipartite_edgeSet_ncard_le hplan hbip h3
  linarith

/-- Average-degree bound for finite planar bipartite graphs on `3 ≤ |V(G)|` vertices:
`2 * |E(G)| / |V(G)| ≤ 4 - 8 / |V(G)|` and `2 * |E(G)| / |V(G)| < 4`. -/
theorem planar_bipartite_avg_degree_lt_four [Finite V] {G : SimpleGraph V}
    (hplan : G.IsTopologicallyPlanar) (hbip : G.IsBipartite) (h3 : 3 ≤ Nat.card V) :
    2 * (G.edgeSet.ncard : ℝ) / (Nat.card V : ℝ) ≤ 4 - 8 / (Nat.card V : ℝ) ∧
      2 * (G.edgeSet.ncard : ℝ) / (Nat.card V : ℝ) < 4 := by
  have hV_pos : (0 : ℝ) < (Nat.card V : ℝ) := by positivity
  have hE := planar_bipartite_edgeSet_real_le hplan hbip h3
  have hle : 2 * (G.edgeSet.ncard : ℝ) / (Nat.card V : ℝ) ≤ 4 - 8 / (Nat.card V : ℝ) := by
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hV_pos]
    linarith
  have hpos8 : (0 : ℝ) < 8 / (Nat.card V : ℝ) := by positivity
  exact ⟨hle, by linarith⟩

end PlanarBipartiteBounds

section PlanarBraceDegreeAndCubic

variable {V : Type*}

private lemma two_mul_edgeSet_ge_four_mul_of_min_deg_four [Finite V] {G : SimpleGraph V}
    (h4 : ∀ v : V, 4 ≤ (G.neighborSet v).ncard) :
    4 * Nat.card V ≤ 2 * G.edgeSet.ncard := by
  classical
  let _ := Fintype.ofFinite V
  have h2m : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hE_eq : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, G.coe_edgeFinset]
  have hsum : 4 * Nat.card V ≤ ∑ v : V, G.degree v := by
    calc 4 * Nat.card V
        = ∑ _ : V, 4 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
            ← Nat.card_eq_fintype_card]
      _ ≤ ∑ v : V, G.degree v := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [← G.ncard_neighborSet v]
          exact h4 v
  omega

/-- No finite planar brace can have every vertex of degree at least `4`. -/
theorem not_exists_planar_brace_min_degree_four [Finite V] :
    ¬ ∃ G : SimpleGraph V, G.IsBrace ∧ G.IsTopologicallyPlanar ∧
      ∀ v : V, 4 ≤ (G.neighborSet v).ncard := by
  rintro ⟨G, hG, hplan, h4⟩
  obtain ⟨v₀⟩ := hG.isMatchingCovered.connected.nonempty
  have hsub : G.neighborSet v₀ ⊆ ({v₀}ᶜ : Set V) := fun w hw heq ↦
    (G.ne_of_adj hw).symm heq
  have h5 : 5 ≤ Nat.card V := by
    have h4v : 4 ≤ (G.neighborSet v₀).ncard := h4 v₀
    have hle : (G.neighborSet v₀).ncard ≤ ({v₀}ᶜ : Set V).ncard :=
      Set.ncard_le_ncard hsub
    have hsum : ({v₀} : Set V).ncard + ({v₀}ᶜ : Set V).ncard = Nat.card V := by
      simpa using Set.ncard_add_ncard_compl ({v₀} : Set V)
    rw [Set.ncard_singleton] at hsum
    omega
  have hdeg := two_mul_edgeSet_ge_four_mul_of_min_deg_four h4
  have heul := planar_bipartite_edgeSet_ncard_le hplan hG.isBipartite (by omega)
  omega

/-- **Non-existence of Planar Braces Without Cubic Vertices (`6 ≤ |V|`)**: any finite planar brace
on at least six vertices contains at least one cubic vertex (`G.cubicVertices.Nonempty`). -/
theorem not_exists_planar_brace_without_cubic_of_six_le [Finite V] {G : SimpleGraph V}
    (h6 : 6 ≤ Nat.card V) (hG : G.IsBrace) (hplan : G.IsTopologicallyPlanar) :
    G.cubicVertices.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  refine not_exists_planar_brace_min_degree_four (V := V) ⟨G, hG, hplan, fun v ↦ ?_⟩
  have h3 := hG.three_le_ncard_neighborSet h6 v
  have hne3 : (G.neighborSet v).ncard ≠ 3 := fun h ↦ by
    have hv : v ∈ G.cubicVertices := mem_cubicVertices_iff.mpr h
    rw [hempty] at hv
    exact hv
  omega

/-- Set-emptiness formulation of `not_exists_planar_brace_without_cubic_of_six_le`. -/
theorem planar_brace_six_le_no_cubic_empty [Finite V] :
    {G : SimpleGraph V | 6 ≤ Nat.card V ∧ G.IsBrace ∧ G.IsTopologicallyPlanar ∧
      G.cubicVertices = ∅} = ∅ := by
  ext G
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h6, hG, hplan, h0⟩
  obtain ⟨v, hv⟩ := not_exists_planar_brace_without_cubic_of_six_le h6 hG hplan
  rw [h0] at hv
  exact hv

private lemma degree_sum_planar_brace_ge [Finite V] {G : SimpleGraph V} (hG : G.IsBrace)
    (h6 : 6 ≤ Nat.card V) :
    4 * Nat.card V ≤ 2 * G.edgeSet.ncard + G.cubicVertices.ncard := by
  classical
  let _ := Fintype.ofFinite V
  have h2m : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hE_eq : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, G.coe_edgeFinset]
  have hdisj : Disjoint G.cubicVertices.toFinset G.nonCubicVertices.toFinset := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Set.disjoint_left.mp G.disjoint_cubicVertices_nonCubicVertices)
      (Set.mem_toFinset.mp hv1) (Set.mem_toFinset.mp hv2)
  have huniv : G.cubicVertices.toFinset ∪ G.nonCubicVertices.toFinset = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]
    have hmem : v ∈ G.cubicVertices ∪ G.nonCubicVertices := by
      rw [G.cubicVertices_union_nonCubicVertices]; trivial
    exact hmem
  have hsplit : ∑ v : V, G.degree v =
      (∑ v ∈ G.cubicVertices.toFinset, G.degree v) +
        (∑ v ∈ G.nonCubicVertices.toFinset, G.degree v) := by
    rw [← Finset.sum_union hdisj, huniv]
  have h3_sum : ∑ v ∈ G.cubicVertices.toFinset, G.degree v = 3 * G.cubicVertices.ncard := by
    have hcon : ∑ v ∈ G.cubicVertices.toFinset, G.degree v =
        ∑ _ ∈ G.cubicVertices.toFinset, 3 :=
      Finset.sum_congr rfl fun v hv ↦ mem_cubicVertices_iff_degree.mp (Set.mem_toFinset.mp hv)
    rw [hcon, Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']
  have h4_sum : 4 * G.nonCubicVertices.ncard ≤ ∑ v ∈ G.nonCubicVertices.toFinset, G.degree v := by
    calc 4 * G.nonCubicVertices.ncard
        = ∑ _ ∈ G.nonCubicVertices.toFinset, 4 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']
      _ ≤ ∑ v ∈ G.nonCubicVertices.toFinset, G.degree v :=
          Finset.sum_le_sum fun v hv ↦
            (hG.mem_nonCubicVertices_iff_four_le_degree h6).mp (Set.mem_toFinset.mp hv)
  have hV_part := G.ncard_cubicVertices_add_ncard_nonCubicVertices
  omega

/-- **Tight Lower Bound on Cubic Vertices in Planar Braces**: every finite planar brace `G` on at
least six vertices has at least `8` cubic vertices. -/
theorem eight_le_ncard_cubicVertices_of_planar_brace [Finite V] {G : SimpleGraph V}
    (hG : G.IsBrace) (hplan : G.IsTopologicallyPlanar) (h6 : 6 ≤ Nat.card V) :
    8 ≤ G.cubicVertices.ncard := by
  have hdeg := degree_sum_planar_brace_ge hG h6
  have heul := planar_bipartite_edgeSet_ncard_le hplan hG.isBipartite (by omega)
  omega

/-- **Tightness Witness (`Q_3`)**: the 3-cube `SimpleGraph.hypercubeGraph 3` is a planar
bipartite brace on `8` vertices with `12` edges (`12 = 2 * 8 - 4`) and `8` cubic vertices. -/
theorem hypercubeThree_planar_brace_eight_cubic :
    let Q := SimpleGraph.hypercubeGraph 3
    Nat.card (Fin 3 → Bool) = 8 ∧ Q.edgeSet.ncard = 12 ∧ Q.IsBipartite ∧
      Q.IsTopologicallyPlanar ∧ Q.IsBrace ∧ Q.cubicVertices.ncard = 8 := by
  intro Q
  have hV8 : Nat.card (Fin 3 → Bool) = 8 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    norm_num
  have hcub : Q.cubicVertices = Set.univ := by
    ext x
    simp only [mem_cubicVertices_iff, Set.mem_univ, iff_true]
    exact ncard_neighborSet_hypercubeGraph_three x
  refine ⟨hV8, ncard_edgeSet_hypercubeGraph_three, isBipartite_hypercubeGraph_three,
    isTopologicallyPlanar_hypercubeGraph_three, isBrace_hypercubeGraph_three, ?_⟩
  rw [hcub, Set.ncard_univ, hV8]

/-- For every `r ≥ 2`, `boxGridGraph r` has exactly `8` cubic vertices (`4r` vertices total). -/
theorem ncard_cubicVertices_boxGridGraph {r : ℕ} (hr : 2 ≤ r) :
    (boxGridGraph r).cubicVertices.ncard = 8 := by
  rw [cubicVertices_def]
  exact ncard_cubic_boxGridGraph hr

/-- Every cycle-layer edge of `boxGridGraph r` (`2 ≤ r`) is thin. -/
theorem boxGridCycleEdges_subset_thinEdges {r : ℕ} (hr : 2 ≤ r) :
    boxGridCycleEdges r ⊆ (boxGridGraph r).thinEdges := by
  intro e he
  rw [mem_thinEdges_iff, isThinEdge_iff]
  refine ⟨boxGridCycleEdges_subset_edgeSet r he, fun X hX ↦ ?_⟩
  obtain ⟨i₁, i₂, j, hadj, rfl⟩ := mem_boxGridCycleEdges_iff.mp he
  exact cycleEdge_tightCut_le_three_boxGridGraph hr hadj j hX

/-- For every `r ≥ 2`, `boxGridGraph r` has at least `4 * r` thin edges. -/
theorem four_mul_le_ncard_thinEdges_boxGridGraph {r : ℕ} (hr : 2 ≤ r) :
    4 * r ≤ (boxGridGraph r).thinEdges.ncard := by
  rw [← ncard_boxGridCycleEdges r]
  exact Set.ncard_le_ncard (boxGridCycleEdges_subset_thinEdges hr)

end PlanarBraceDegreeAndCubic

section NonthinAndThinEdgeBounds

variable {V : Type*}

/-- **Upper Bound on Nonthin Non-Cubic Edges**: for any finite planar brace `G` on `6 ≤ |V(G)|`
vertices with at least one non-cubic vertex (`G.nonCubicVertices.Nonempty`), the subgraph spanned
by nonthin edges with both endpoints of degree `≥ 4` is acyclic and has at most `|V(G)| - 9` edges.
-/
theorem nonthinNoncubicGraph_isAcyclic_and_ncard_le [Finite V] {G : SimpleGraph V}
    (hG : G.IsBrace) (hplan : G.IsTopologicallyPlanar) (h6 : 6 ≤ Nat.card V)
    (hS1 : G.nonCubicVertices.Nonempty) :
    (nonthinNoncubicGraph G).IsAcyclic ∧
      ((nonthinNoncubicEdgeSet G).ncard : ℤ) ≤ (Nat.card V : ℤ) - 9 := by
  have hacyc := isAcyclic_nonthinNoncubicGraph hG
  have hS1_sub : {v : V | 4 ≤ (G.neighborSet v).ncard} = G.nonCubicVertices := by
    ext v
    exact (hG.mem_nonCubicVertices_iff_four_le h6).symm
  have hne_sub : Nonempty {v : V // 4 ≤ (G.neighborSet v).ncard} := by
    obtain ⟨v, hv⟩ := hS1
    exact ⟨⟨v, (hG.mem_nonCubicVertices_iff_four_le h6).mp hv⟩⟩
  have hcard_sub : Nat.card {v : V // 4 ≤ (G.neighborSet v).ncard} = G.nonCubicVertices.ncard := by
    change Nat.card ↥{v : V | 4 ≤ (G.neighborSet v).ncard} = G.nonCubicVertices.ncard
    rw [Nat.card_coe_set_eq, hS1_sub]
  have hforest := (isAcyclic_nonthinNoncubicInducedGraph hG).ncard_edgeSet_add_one_le_card
  rw [ncard_edgeSet_nonthinNoncubicInducedGraph, hcard_sub] at hforest
  have h8 := eight_le_ncard_cubicVertices_of_planar_brace hG hplan h6
  have hV := G.ncard_cubicVertices_add_ncard_nonCubicVertices
  refine ⟨hacyc, ?_⟩
  omega

/-- Unconditional version of `nonthinNoncubicGraph_isAcyclic_and_ncard_le` whenever `9 ≤ |V(G)|`
(equivalently `10 ≤ |V(G)|` since braces have even order). -/
theorem nonthinNoncubicGraph_isAcyclic_and_ncard_le_of_nine_le [Finite V] {G : SimpleGraph V}
    (hG : G.IsBrace) (hplan : G.IsTopologicallyPlanar) (h9 : 9 ≤ Nat.card V) :
    (nonthinNoncubicGraph G).IsAcyclic ∧
      ((nonthinNoncubicEdgeSet G).ncard : ℤ) ≤ (Nat.card V : ℤ) - 9 := by
  by_cases hS1 : G.nonCubicVertices.Nonempty
  · exact nonthinNoncubicGraph_isAcyclic_and_ncard_le hG hplan (by omega) hS1
  · rw [Set.not_nonempty_iff_eq_empty] at hS1
    have hempty : nonthinNoncubicEdgeSet G = ∅ := by
      ext e
      simp only [mem_nonthinNoncubicEdgeSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro he h4
      have heG : e ∈ G.edgeSet := G.nonthinEdges_subset_edgeSet he
      induction e using Sym2.ind with | _ u v =>
      have hu : u ∈ G.nonCubicVertices :=
        (hG.mem_nonCubicVertices_iff_four_le (by omega)).mpr (h4 u (Sym2.mem_mk_left u v))
      rw [hS1] at hu
      exact hu
    refine ⟨isAcyclic_nonthinNoncubicGraph hG, ?_⟩
    rw [hempty, Set.ncard_empty]
    omega

/-- **Planar Thin-Edge Lower Bound and Ceiling Analysis**: let `G` be a finite planar brace on at
least six vertices with `n_3` cubic vertices satisfying `n_3 < 0.4 * |V(G)|`. Then:
1. the He–Lu thin-edge lower bound `|V(G)| - (5/2) n_3 + 1 ≤ |E_T(G)|` holds;
2. the planarity constraint `8 ≤ n_3` caps the He–Lu lower-bound expression at `|V(G)| - 19`; and
3. Euler's planar bipartite bound yields the valid upper bound `|E_T(G)| ≤ 2 |V(G)| - 4`. -/
theorem planar_brace_thinEdges_analysis [Finite V] {G : SimpleGraph V}
    (hG : G.IsBrace) (hplan : G.IsTopologicallyPlanar) (h6 : 6 ≤ Nat.card V)
    (hk : (G.cubicVertices.ncard : ℝ) < 0.4 * (Nat.card V : ℝ)) :
    ((Nat.card V : ℝ) - (5 / 2 : ℝ) * (G.cubicVertices.ncard : ℝ) + 1 ≤
        (G.thinEdges.ncard : ℝ)) ∧
      ((Nat.card V : ℝ) - (5 / 2 : ℝ) * (G.cubicVertices.ncard : ℝ) + 1 ≤
        (Nat.card V : ℝ) - 19) ∧
      ((G.thinEdges.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) - 4) := by
  have hV_pos : (0 : ℝ) < (Nat.card V : ℝ) := by positivity
  let k : ℝ := (G.cubicVertices.ncard : ℝ) / (Nat.card V : ℝ)
  have hk_eq : (G.cubicVertices.ncard : ℝ) = k * (Nat.card V : ℝ) := by
    dsimp [k]; field_simp [hV_pos.ne']
  have hk_lt : k < 0.4 := (div_lt_iff₀ hV_pos).mpr hk
  have hHL := ncard_thinEdges_ge_of_cubic_lt hG h6 hk_eq hk_lt
  have hk_simpl : (2 - 5 * k) / 2 * (Nat.card V : ℝ) + 1 =
      (Nat.card V : ℝ) - (5 / 2 : ℝ) * (G.cubicVertices.ncard : ℝ) + 1 := by
    rw [hk_eq]; ring
  rw [hk_simpl] at hHL
  have h8 : (8 : ℝ) ≤ (G.cubicVertices.ncard : ℝ) := by
    exact_mod_cast eight_le_ncard_cubicVertices_of_planar_brace hG hplan h6
  have hT_le_E : (G.thinEdges.ncard : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard G.thinEdges_subset_edgeSet
  have hE_le := planar_bipartite_edgeSet_real_le hplan hG.isBipartite (by omega)
  exact ⟨hHL, by linarith, hT_le_E.trans hE_le⟩

/-- **Planar Cubic-Proportion Lower Bound**: for any finite planar brace `G` on `6 ≤ |V(G)|`
vertices, `8 / |V(G)| ≤ n_3 / |V(G)|`. -/
theorem eight_div_card_le_cubic_ratio [Finite V] {G : SimpleGraph V}
    (hG : G.IsBrace) (hplan : G.IsTopologicallyPlanar) (h6 : 6 ≤ Nat.card V) :
    (8 : ℝ) / (Nat.card V : ℝ) ≤ (G.cubicVertices.ncard : ℝ) / (Nat.card V : ℝ) := by
  have hV_pos : (0 : ℝ) < (Nat.card V : ℝ) := by positivity
  have h8 : (8 : ℝ) ≤ (G.cubicVertices.ncard : ℝ) := by
    exact_mod_cast eight_le_ncard_cubicVertices_of_planar_brace hG hplan h6
  exact div_le_div_of_nonneg_right h8 hV_pos.le

end NonthinAndThinEdgeBounds

end Papers.arxiv_2510_25188
