module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Munch, Elena Xinyi Wang, Carola
   Wenk, "The Kinetic Hourglass Data Structure for Computing the Bottleneck Distance of Dynamic
   Data", arXiv:2505.04048, https://arxiv.org/abs/2505.04048. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04048.Hourglass
public import Papers.arxiv_2505_04048.VineBipartiteGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Non-Degenerate Non-Vacuity Witnesses

This module proves unconditional, non-degenerate joint-hypothesis non-vacuity witnesses (with
genuine multi-vertex graphs, multi-point persistence diagrams, and multi-vertex planar simplicial
complexes—never `0`, `∅`, `Fin 0`, `Fin 1`, or `Subsingleton` toys) for all headline theorems of
Munch–Wang–Wenk (`arXiv:2505.04048`):

- `witness_hall_and_berge`: 4-vertex bipartite `C₄` witnessing Hall's Marriage Theorem
  (`hall_marriage_theorem`, Theorem 2.1) and Berge's Theorem (`berge_theorem`, Theorem 2.4).
- `witness_reduction_lemma`: two 2-point off-diagonal persistence diagrams witnessing the Reduction
  Lemma (`reduction_lemma_diagram`, Lemma 2.6) with strictly positive bottleneck distance.
- `witness_hourglass_events`: 4-vertex distinct-weight `C₄` with simultaneously nonempty `L`,
  `M \ {r}`, and `U` witnessing `HourglassState.Valid`, `DistinctWeights`, and all four kinetic
  hourglass event lemmas (`internal_event_preserves_bottleneck`, `l_event_update`, `m_event_update`,
  `u_event_update`, Lemmas 3.1–3.4).
- `witness_pht_stability_and_ellipse`: 5-vertex and 9-vertex connected `SameAbstractComplex`
  complexes witnessing all four repaired PHT stability theorems (`pht_stability_l2`,
  `pht_full_stability_l2`, `pht_stability_linf_sharp`, `pht_full_stability_linf_sharp`,
  Proposition 4.3) and non-degenerate ellipse trajectories (`vertexPairCurve_ellipse_eq`).
- `witness_starShaped_monodromy_vines_bipartite`: 4-vertex 3-leaf star-shaped planar complex in
  general position (`|ext(V)| = 3`) jointly witnessing Theorem 4.4
  (`starShaped_hasTrivialGeometricMonodromy`), Wang 2024 Lemma 2.5
  (`isExtremalVertex_iff_exists_localMin`), Lemma 4.5 (`extremal_vertex_diag_endpoints`), the
  finite vine count bound (`card_starShapedFiniteVines_le_extremal`), and the vine bipartite graph
  `4 n²` size bound (`exists_starShaped_vineBipartiteGraph_le_four_sq`).
-/

public section

namespace Papers.arxiv_2505_04048

open SimpleGraph

/-! ## Section 2 Witnesses: Hall's Theorem, Berge's Theorem, and Reduction Lemma -/

/-- Non-degenerate 4-vertex bipartite `C₄` witnessing Hall's Marriage Theorem (Theorem 2.1) and
Berge's Theorem (Theorem 2.4) simultaneously. -/
theorem witness_hall_and_berge :
    ∃ (G : SimpleGraph (Fin 4)) (X Y : Set (Fin 4)) (M : G.Subgraph),
      G.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ ∧ X.ncard = Y.ncard ∧
      M.IsPerfectMatching ∧ IsMaximumMatching M ∧
      (∀ W ⊆ X, W.ncard ≤ (⋃ x ∈ W, G.neighborSet x).ncard) ∧
      (∀ (u v : Fin 4) (p : G.Walk u v), ¬IsAugmentingPath M p) := by
  let G : SimpleGraph (Fin 4) :=
    SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}
  let X : Set (Fin 4) := {0, 2}
  let Y : Set (Fin 4) := {1, 3}
  let M : G.Subgraph :=
    { verts := Set.univ
      Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)
      adj_sub := by
        intro x y h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [G, SimpleGraph.fromEdgeSet]
      edge_vert := fun _ => trivial
      symm := ⟨by rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩ }
  have hbip : G.IsBipartiteWith X Y := by
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      intro a ha hb
      simp only [X, Y, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with h | h <;> exact absurd h (by decide)
    · intro a b hab
      simp only [G, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_iff] at hab
      rcases hab.1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp [X, Y]
  have hcov : X ∪ Y = Set.univ := by
    ext x; fin_cases x <;> simp [X, Y]
  have hcard : X.ncard = Y.ncard := by
    rw [Set.ncard_pair (by decide : (0 : Fin 4) ≠ 2),
      Set.ncard_pair (by decide : (1 : Fin 4) ≠ 3)]
  have hM : M.IsPerfectMatching := by
    refine ⟨fun x _ => ?_, fun _ => trivial⟩
    fin_cases x
    · exact ⟨1, by simp [M], fun y hy => by fin_cases y <;> simp_all [M]⟩
    · exact ⟨0, by simp [M], fun y hy => by fin_cases y <;> simp_all [M]⟩
    · exact ⟨3, by simp [M], fun y hy => by fin_cases y <;> simp_all [M]⟩
    · exact ⟨2, by simp [M], fun y hy => by fin_cases y <;> simp_all [M]⟩
  have hhall := (hall_marriage_theorem hbip hcov hcard).mp ⟨M, hM⟩
  have hmax : IsMaximumMatching M := by
    change M.IsMaximumMatching
    rw [hM.1.isMaximumMatching_iff_ncard_verts]
    intro N _
    have hsub : N.verts ⊆ M.verts := fun _ _ => trivial
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hno_aug := (berge_theorem hM.1).mp hmax
  exact ⟨G, X, Y, M, hbip, hcov, hcard, hM, hmax, hhall, hno_aug⟩

/-- Non-degenerate 2-point persistence diagrams witnessing the Reduction Lemma (Lemma 2.6) with
strictly positive bottleneck distance. -/
theorem witness_reduction_lemma :
    ∃ (X Y : PersistenceDiagram),
      X.points.length = 2 ∧ Y.points.length = 2 ∧
      0 < bottleneckDist X Y ∧
      optimalBottleneckCost
        (reductionGraph (fun i : Fin X.points.length => X.points[i])
          (fun j : Fin Y.points.length => Y.points[j])) =
        bottleneckDist X Y := by
  let X : PersistenceDiagram := ⟨[(0, 4), (1, 3)], by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num⟩
  let Y : PersistenceDiagram := ⟨[(0, 5), (2, 3)], by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num⟩
  have hpos : 0 < bottleneckDist X Y := by
    by_contra hle
    push Not at hle
    rw [bottleneckDist_eq_listBottleneckDist, listBottleneckDist_le_iff] at hle
    obtain ⟨η, hη⟩ := hle
    cases h0 : η.toFun ⟨0, by decide⟩ with
    | none =>
      have hd := PartialMatching.hasCostLe_unmatched_left hη h0
      change diagDist (0, 4) ≤ 0 at hd
      rw [diagDist_of_le (by norm_num)] at hd
      norm_num at hd
    | some j =>
      have hm := PartialMatching.hasCostLe_matched hη h0
      have h02 := (linfDist_le_iff.mp hm).2
      fin_cases j <;> norm_num [X, Y] at h02
  exact ⟨X, Y, rfl, rfl, hpos, reduction_lemma_diagram X Y⟩

/-! ## Section 3 Witnesses: Valid Hourglass and All Four Event Lemmas (Lemmas 3.1–3.4) -/

/-- Underlying 4-vertex `C₄` graph for the hourglass witnesses. -/
private def c4Graph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}

/-- Construct a `WeightedGraph (Fin 4)` on `c4Graph` with explicit positive weights `w01, w12,
w23, w03` on the four edges `s(0,1), s(1,2), s(2,3), s(0,3)`. -/
private noncomputable def mkC4Weighted (w01 w12 w23 w03 : ℝ)
    (h01 : 0 ≤ w01) (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h03 : 0 ≤ w03) :
    WeightedGraph (Fin 4) where
  graph := c4Graph
  weight e :=
    let _ := Classical.propDecidable
    if e = s(0, 1) then w01
    else if e = s(1, 2) then w12
    else if e = s(2, 3) then w23
    else if e = s(3, 0) then w03
    else 0
  weight_nonneg e _ := by
    dsimp only
    split_ifs <;> first | exact h01 | exact h12 | exact h23 | exact h03 | exact le_rfl

private theorem mkC4Weighted_w01 {w01 w12 w23 w03 : ℝ}
    {h01 : 0 ≤ w01} {h12 : 0 ≤ w12} {h23 : 0 ≤ w23} {h03 : 0 ≤ w03} :
    (mkC4Weighted w01 w12 w23 w03 h01 h12 h23 h03).weight s(0, 1) = w01 := by
  simp [mkC4Weighted]

private theorem mkC4Weighted_w12 {w01 w12 w23 w03 : ℝ}
    {h01 : 0 ≤ w01} {h12 : 0 ≤ w12} {h23 : 0 ≤ w23} {h03 : 0 ≤ w03} :
    (mkC4Weighted w01 w12 w23 w03 h01 h12 h23 h03).weight s(1, 2) = w12 := by
  simp [mkC4Weighted]

private theorem mkC4Weighted_w23 {w01 w12 w23 w03 : ℝ}
    {h01 : 0 ≤ w01} {h12 : 0 ≤ w12} {h23 : 0 ≤ w23} {h03 : 0 ≤ w03} :
    (mkC4Weighted w01 w12 w23 w03 h01 h12 h23 h03).weight s(2, 3) = w23 := by
  simp [mkC4Weighted]

private theorem mkC4Weighted_w30 {w01 w12 w23 w03 : ℝ}
    {h01 : 0 ≤ w01} {h12 : 0 ≤ w12} {h23 : 0 ≤ w23} {h03 : 0 ≤ w03} :
    (mkC4Weighted w01 w12 w23 w03 h01 h12 h23 h03).weight s(3, 0) = w03 := by
  simp [mkC4Weighted]

private theorem mkC4Weighted_distinct {w01 w12 w23 w03 : ℝ}
    {h01 : 0 ≤ w01} {h12 : 0 ≤ w12} {h23 : 0 ≤ w23} {h03 : 0 ≤ w03}
    (h1 : w01 ≠ w12) (h2 : w01 ≠ w23) (h3 : w01 ≠ w03)
    (h4 : w12 ≠ w23) (h5 : w12 ≠ w03) (h6 : w23 ≠ w03) :
    DistinctWeights (mkC4Weighted w01 w12 w23 w03 h01 h12 h23 h03) := by
  rw [distinctWeights_iff]
  intro e₁ he₁ e₂ he₂ hw
  have hmem : ∀ e ∈ c4Graph.edgeSet, e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) ∨ e = s(3, 0) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, c4Graph, SimpleGraph.fromEdgeSet_adj,
        Set.mem_insert_iff, Set.mem_singleton_iff] at he
      exact he.1
  rcases hmem e₁ he₁ with rfl | rfl | rfl | rfl <;>
    rcases hmem e₂ he₂ with rfl | rfl | rfl | rfl <;>
    try rfl
  all_goals
    simp only [mkC4Weighted_w01, mkC4Weighted_w12, mkC4Weighted_w23, mkC4Weighted_w30] at hw
    first | exact absurd hw h1 | exact absurd hw.symm h1 |
            exact absurd hw h2 | exact absurd hw.symm h2 |
            exact absurd hw h3 | exact absurd hw.symm h3 |
            exact absurd hw h4 | exact absurd hw.symm h4 |
            exact absurd hw h5 | exact absurd hw.symm h5 |
            exact absurd hw h6 | exact absurd hw.symm h6

/-- Joint non-degenerate witness for `HourglassState.Valid`, `DistinctWeights`, simultaneously
nonempty `L`, `M \ {r}`, and `U`, and all four kinetic hourglass event lemmas (Lemmas 3.1–3.4). -/
theorem witness_hourglass_events :
    ∃ (𝒢₀ 𝒢_int 𝒢_L 𝒢_M 𝒢_U : WeightedGraph (Fin 4)) (H : HourglassState 𝒢₀),
      H.Valid ∧ DistinctWeights 𝒢₀ ∧
      H.lowerNonMatching.Nonempty ∧ H.upperStrict.Nonempty ∧
      (∃ e ∈ H.matching.edgeSet, e ≠ H.rootLower) ∧
      (𝒢₀.graph = 𝒢_int.graph ∧ DistinctWeights 𝒢_int ∧
        (∀ e ∈ H.lowerEdges, 𝒢_int.weight e ≤ 𝒢_int.weight H.rootLower) ∧
        (∀ e ∈ H.upperEdges, 𝒢_int.weight H.rootLower ≤ 𝒢_int.weight e)) ∧
      (∃ e ∈ H.lowerNonMatching, 𝒢₀.graph = 𝒢_L.graph ∧ DistinctWeights 𝒢_L ∧
        𝒢_L.weight H.rootLower < 𝒢_L.weight e ∧
        (∀ e' ∈ H.lowerEdges \ {e}, 𝒢_L.weight e' ≤ 𝒢_L.weight H.rootLower) ∧
        (∀ e' ∈ H.upperStrict, 𝒢_L.weight H.rootLower < 𝒢_L.weight e')) ∧
      (∃ (u v : Fin 4), H.matching.Adj u v ∧ s(u, v) ≠ H.rootLower ∧
        𝒢₀.graph = 𝒢_M.graph ∧ DistinctWeights 𝒢_M ∧
        𝒢_M.weight H.rootLower < 𝒢_M.weight s(u, v) ∧
        (∀ e' ∈ H.lowerEdges \ {s(u, v)}, 𝒢_M.weight e' ≤ 𝒢_M.weight H.rootLower) ∧
        (∀ e' ∈ H.upperStrict, 𝒢_M.weight s(u, v) < 𝒢_M.weight e')) ∧
      (∃ (u v : Fin 4) (e : Sym2 (Fin 4)), H.rootLower = s(u, v) ∧ e ∈ H.upperStrict ∧
        𝒢₀.graph = 𝒢_U.graph ∧ DistinctWeights 𝒢_U ∧
        𝒢_U.weight e < 𝒢_U.weight H.rootLower ∧
        (∀ e' ∈ H.lowerEdges \ {H.rootLower}, 𝒢_U.weight e' < 𝒢_U.weight e) ∧
        (∀ e' ∈ H.upperStrict \ {e}, 𝒢_U.weight H.rootLower < 𝒢_U.weight e')) := by
  let 𝒢₀ := mkC4Weighted 1 2 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let 𝒢_int := mkC4Weighted (3 / 2) (6 / 5) 3 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let 𝒢_L := mkC4Weighted 1 (7 / 2) 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let 𝒢_M := mkC4Weighted (7 / 2) 2 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let 𝒢_U := mkC4Weighted 1 2 3 (5 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let M : 𝒢₀.graph.Subgraph :=
    { verts := Set.univ
      Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)
      adj_sub := by
        intro x y h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [𝒢₀, mkC4Weighted, c4Graph, SimpleGraph.fromEdgeSet]
      edge_vert := fun _ => trivial
      symm := ⟨by rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩ }
  let H : HourglassState 𝒢₀ :=
    { matching := M
      lowerEdges := {s(0, 1), s(1, 2), s(2, 3)}
      upperEdges := {s(2, 3), s(3, 0)}
      rootLower := s(2, 3)
      rootUpper := s(2, 3) }
  have hM_pm : M.IsPerfectMatching := by
    refine ⟨fun x _ => ?_, fun _ => trivial⟩
    fin_cases x
    · exact ⟨1, by simp [M], fun y hy => by fin_cases y <;> simp_all [M]⟩
    · exact ⟨0, by simp [M], fun y hy => by fin_cases y <;> simp_all [M]⟩
    · exact ⟨3, by simp [M], fun y hy => by fin_cases y <;> simp_all [M]⟩
    · exact ⟨2, by simp [M], fun y hy => by fin_cases y <;> simp_all [M]⟩
  have hM_edges : M.edgeSet = {s(0, 1), s(2, 3)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Subgraph.mem_edgeSet, M, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
      tauto
  have hG_edges : 𝒢₀.graph.edgeSet = {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, 𝒢₀, mkC4Weighted, c4Graph, SimpleGraph.fromEdgeSet_adj,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, ?_⟩
        rcases h with h | h | h | h <;> intro heq <;> subst heq <;>
          fin_cases a <;> simp at h
  have hw0 : 𝒢₀.weight s(0, 1) = 1 ∧ 𝒢₀.weight s(1, 2) = 2 ∧
      𝒢₀.weight s(2, 3) = 3 ∧ 𝒢₀.weight s(3, 0) = 4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [𝒢₀, mkC4Weighted]
  have hthr0 : H.lowerEdges = (thresholdGraph 𝒢₀ (𝒢₀.weight H.rootLower)).edgeSet := by
    ext e
    rw [mem_edgeSet_thresholdGraph_iff, hG_edges]
    simp only [H, hw0.2.2.1, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, by rw [hw0.1]; norm_num⟩
      · exact ⟨Or.inr (Or.inl rfl), by rw [hw0.2.1]; norm_num⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by rw [hw0.2.2.1]⟩
    · rintro ⟨rfl | rfl | rfl | rfl, hw⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rw [hw0.2.2.2] at hw; norm_num at hw
  have hopt0 : 𝒢₀.weight H.rootLower = optimalBottleneckCost 𝒢₀ := by
    have hex : ∃ N : 𝒢₀.graph.Subgraph, N.IsPerfectMatching := ⟨M, hM_pm⟩
    refine le_antisymm ?_ ?_
    · by_contra hlt
      push Not at hlt
      have hle : optimalBottleneckCost 𝒢₀ ≤ optimalBottleneckCost 𝒢₀ := le_rfl
      rw [optimalBottleneckCost_le_iff hex] at hle
      obtain ⟨N, hN⟩ := hle.2
      obtain ⟨v, hv, _⟩ := (Subgraph.isPerfectMatching_iff.mp hN) 3
      have hadj := thresholdGraph_adj.mp (N.adj_sub hv)
      have hmem : s(3, v) ∈ 𝒢₀.graph.edgeSet := hadj.1
      rw [hG_edges] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hmem
      have hv_cases : v = 2 ∨ v = 0 := by
        rcases hmem with (⟨h, _⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨_, h⟩) |
            (⟨h, _⟩ | ⟨_, h⟩)
        all_goals first | (exfalso; revert h; decide) | exact Or.inl (by omega) |
          exact Or.inr (by omega)
      rcases hv_cases with rfl | rfl
      · have hw : 𝒢₀.weight s(2, 3) ≤ optimalBottleneckCost 𝒢₀ := by
          simpa [Sym2.eq_swap] using hadj.2
        linarith [hw0.2.2.1]
      · have hw : 𝒢₀.weight s(3, 0) ≤ optimalBottleneckCost 𝒢₀ := hadj.2
        linarith [hw0.2.2.1, hw0.2.2.2]
    · rw [optimalBottleneckCost_le_iff hex]
      refine ⟨by simp [H, hw0.2.2.1], (exists_perfectMatching_thresholdGraph_iff
        (by simp [H, hw0.2.2.1])).mpr ⟨M, hM_pm, bottleneckCost_le_iff.mpr
          ⟨by simp [H, hw0.2.2.1], fun e he => ?_⟩⟩⟩
      rw [hM_edges] at he
      rcases he with rfl | rfl <;> simp [H, hw0.1, hw0.2.2.1]
  have hV : H.Valid :=
    { lower_sub := by
        intro e he; rw [hG_edges]
        rcases he with rfl | rfl | rfl <;> simp
      upper_sub := by
        intro e he; rw [hG_edges]
        rcases he with rfl | rfl <;> simp
      rootLower_mem := by simp [H]
      rootUpper_mem := by simp [H]
      max_heap := by
        rintro e (rfl | rfl | rfl) <;>
          (simp only [H, hw0.1, hw0.2.1, hw0.2.2.1]; norm_num)
      min_heap := by
        rintro e (rfl | rfl) <;>
          (simp only [H, hw0.2.2.1, hw0.2.2.2]; norm_num)
      lower_eq_threshold := hthr0
      upper_eq_compl := by
        rw [hG_edges]; ext e
        simp only [H, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | rfl)
          · exact Or.inr rfl
          · refine Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), ?_⟩
            rintro (h | h | h) <;> exact absurd h (by decide)
        · rintro (⟨rfl | rfl | rfl | rfl, hnot⟩ | rfl)
          · exact absurd (Or.inl rfl) hnot
          · exact absurd (Or.inr (Or.inl rfl)) hnot
          · exact absurd (Or.inr (Or.inr rfl)) hnot
          · exact Or.inr rfl
          · exact Or.inl rfl
      same_root := rfl
      matching_perfect := hM_pm
      matching_sub_lower := by
        intro e he; rw [hM_edges] at he
        rcases he with rfl | rfl <;> simp [H]
      root_mem_matching := by rw [hM_edges]; simp [H]
      root_weight_eq_opt := hopt0 }
  have hdist0 : DistinctWeights 𝒢₀ :=
    mkC4Weighted_distinct (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hdist_int : DistinctWeights 𝒢_int :=
    mkC4Weighted_distinct (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hdist_L : DistinctWeights 𝒢_L :=
    mkC4Weighted_distinct (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hdist_M : DistinctWeights 𝒢_M :=
    mkC4Weighted_distinct (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hdist_U : DistinctWeights 𝒢_U :=
    mkC4Weighted_distinct (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hU_eq : H.upperStrict = {s(3, 0)} := by
    ext e
    rw [HourglassState.mem_upperStrict_iff]
    simp only [H, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, hne⟩
      · exact absurd rfl hne
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, by decide⟩
  have h12_L : s((1 : Fin 4), 2) ∈ H.lowerNonMatching := by
    rw [HourglassState.mem_lowerNonMatching_iff]
    refine ⟨by simp [H], ?_⟩
    rw [hM_edges]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h) <;> exact absurd h (by decide)
  have h30_U : s((3 : Fin 4), 0) ∈ H.upperStrict := by rw [hU_eq]; rfl
  refine ⟨𝒢₀, 𝒢_int, 𝒢_L, 𝒢_M, 𝒢_U, H, hV, hdist0, ⟨s(1, 2), h12_L⟩, ⟨s(3, 0), h30_U⟩,
    ⟨s(0, 1), by rw [hM_edges]; simp, by simp [H]⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, hdist_int, ?_, ?_⟩
    · rintro e (rfl | rfl | rfl) <;>
        (simp only [𝒢_int, H, mkC4Weighted_w01, mkC4Weighted_w12, mkC4Weighted_w23]; norm_num)
    · rintro e (rfl | rfl) <;>
        (simp only [𝒢_int, H, mkC4Weighted_w23, mkC4Weighted_w30]; norm_num)
  · refine ⟨s(1, 2), h12_L, rfl, hdist_L, by simp [𝒢_L, mkC4Weighted, H]; norm_num, ?_, ?_⟩
    · rintro e ⟨rfl | rfl | rfl, hne⟩
      · simp [𝒢_L, mkC4Weighted, H]
      · exact absurd rfl hne
      · simp [𝒢_L, mkC4Weighted, H]
    · intro e he; rw [hU_eq] at he; subst he
      simp [𝒢_L, mkC4Weighted, H]; norm_num
  · refine ⟨0, 1, by simp [H, M], by simp [H], rfl, hdist_M,
      by simp [𝒢_M, mkC4Weighted, H]; norm_num, ?_, ?_⟩
    · rintro e ⟨rfl | rfl | rfl, hne⟩
      · exact absurd rfl hne
      · simp [𝒢_M, mkC4Weighted, H]; norm_num
      · simp [𝒢_M, mkC4Weighted, H]
    · intro e he; rw [hU_eq] at he; subst he
      simp [𝒢_M, mkC4Weighted]; norm_num
  · refine ⟨2, 3, s(3, 0), rfl, h30_U, rfl, hdist_U,
      by simp [𝒢_U, mkC4Weighted, H]; norm_num, ?_, ?_⟩
    · rintro e ⟨rfl | rfl | rfl, hne⟩
      · simp [𝒢_U, mkC4Weighted]; norm_num
      · simp [𝒢_U, mkC4Weighted]; norm_num
      · exact absurd rfl hne
    · intro e he; rw [hU_eq] at he
      exact absurd he.1 he.2

/-! ## Section 4.1 Witnesses: Repaired PHT Stability (Prop 4.3) and Ellipses -/

private theorem norm_le_sqrt_two_mul_planeLinfNorm (x : Plane) :
    ‖x‖ ≤ Real.sqrt 2 * planeLinfNorm x := by
  have hx : x = mkPlane (x 0) (x 1) := by
    ext i; fin_cases i <;> simp [mkPlane_apply_zero, mkPlane_apply_one]
  have hlinf : planeLinfNorm x = max |x 0| |x 1| := by
    conv_lhs => rw [hx]
    exact planeLinfNorm_mkPlane (x 0) (x 1)
  have h0 : |x 0| ≤ planeLinfNorm x := by rw [hlinf]; exact le_max_left _ _
  have h1 : |x 1| ≤ planeLinfNorm x := by rw [hlinf]; exact le_max_right _ _
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs]
  have hnn : 0 ≤ planeLinfNorm x := planeLinfNorm_nonneg x
  have hsq : |x 0| ^ 2 + |x 1| ^ 2 ≤ 2 * (planeLinfNorm x) ^ 2 := by
    have h0sq : |x 0| ^ 2 ≤ (planeLinfNorm x) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (x 0)]) h0
    have h1sq : |x 1| ^ 2 ≤ (planeLinfNorm x) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (x 1)]) h1
    linarith
  calc
    Real.sqrt (|x 0| ^ 2 + |x 1| ^ 2) ≤ Real.sqrt (2 * (planeLinfNorm x) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * Real.sqrt ((planeLinfNorm x) ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = Real.sqrt 2 * planeLinfNorm x := by rw [Real.sqrt_sq hnn]

/-- Non-degenerate multi-vertex witnesses for all four repaired Proposition 4.3 stability bounds
(`pht_stability_l2`, `pht_full_stability_l2`, `pht_stability_linf_sharp`,
`pht_full_stability_linf_sharp`) and the non-degenerate ellipse equation
(`vertexPairCurve_ellipse_eq`). -/
theorem witness_pht_stability_and_ellipse :
    (∃ (K₁ K₂ : Geometry.SimplicialComplex ℝ Plane)
      (h₁ : K₁.faces.Finite) (hne₁ : K₁.vertices.Nonempty)
      (h₂ : K₂.faces.Finite) (hne₂ : K₂.vertices.Nonempty)
      (_e : SameAbstractComplex K₁ K₂),
      (oneSkeleton K₁).Connected ∧ (oneSkeleton K₂).Connected ∧
      2 * Real.pi < integratedFullBottleneckDist K₁ h₁ hne₁ K₂ h₂ hne₂ ∧
      integratedFullBottleneckDist K₁ h₁ hne₁ K₂ h₂ hne₂ ≤ 8 ∧
      integratedFullBottleneckDist K₁ h₁ hne₁ K₂ h₂ hne₂ ≤ 2 * Real.pi * Real.sqrt 2) ∧
    (∃ (K₁ K₂ : Geometry.SimplicialComplex ℝ Plane)
      (h₁ : K₁.faces.Finite) (h₂ : K₂.faces.Finite)
      (_e : SameAbstractComplex K₁ K₂),
      (oneSkeleton K₁).Connected ∧ (oneSkeleton K₂).Connected ∧
      2 * Real.pi < integratedBottleneckDist K₁ h₁ K₂ h₂ ∧
      integratedBottleneckDist K₁ h₁ K₂ h₂ ≤ 8 ∧
      integratedBottleneckDist K₁ h₁ K₂ h₂ ≤ 2 * Real.pi * Real.sqrt 2) ∧
    (∀ θ : ℝ,
      let v_a := mkPlane 1 0
      let v_b := mkPlane 0 2
      let p := vertexPairCurve v_a v_b θ
      (2 * p.1) ^ 2 + p.2 ^ 2 = 4) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨K₁, K₂, h₁, hne₁, h₂, hne₂, e, hc₁, hc₂, hlinf, hgt⟩ :=
      prop_pht_stability_full_linf_counterexample
    have hl2 : ∀ v : K₁.vertices, ‖v.1 - (e.toEquiv v).1‖ ≤ Real.sqrt 2 := fun v =>
      (norm_le_sqrt_two_mul_planeLinfNorm _).trans
        (by simpa using mul_le_mul_of_nonneg_left (hlinf v) (Real.sqrt_nonneg 2))
    refine ⟨K₁, K₂, h₁, hne₁, h₂, hne₂, e, hc₁, hc₂, by linarith, ?_, ?_⟩
    · simpa using pht_full_stability_linf_sharp h₁ hne₁ h₂ hne₂ e (by norm_num) hlinf
    · exact pht_full_stability_l2 h₁ hne₁ h₂ hne₂ e (Real.sqrt_nonneg 2) hl2
  · obtain ⟨K₁, K₂, h₁, h₂, e, hc₁, hc₂, hlinf, hgt⟩ :=
      prop_pht_stability_finite_linf_counterexample
    have hl2 : ∀ v : K₁.vertices, ‖v.1 - (e.toEquiv v).1‖ ≤ Real.sqrt 2 := fun v =>
      (norm_le_sqrt_two_mul_planeLinfNorm _).trans
        (by simpa using mul_le_mul_of_nonneg_left (hlinf v) (Real.sqrt_nonneg 2))
    refine ⟨K₁, K₂, h₁, h₂, e, hc₁, hc₂, by linarith, ?_, ?_⟩
    · simpa using pht_stability_linf_sharp h₁ h₂ e (by norm_num) hlinf
    · exact pht_stability_l2 h₁ h₂ e (Real.sqrt_nonneg 2) hl2
  · intro θ
    have h := vertexPairCurve_ellipse_eq (mkPlane 1 0) (mkPlane 0 2) θ
    simp only [mkPlane_apply_zero, mkPlane_apply_one] at h
    linarith

/-! ## Section 4.2 Witnesses: Theorem 4.4, Lemma 4.5, Vine Bound, and Vine Bipartite Graph -/

/-- Non-degenerate 4-vertex 3-leaf star-shaped planar complex in general position (`|ext(V)| = 3`)
jointly witnessing Theorem 4.4 (`starShaped_hasTrivialGeometricMonodromy`), Wang 2024 Lemma 2.5
(`isExtremalVertex_iff_exists_localMin`), Lemma 4.5 (`extremal_vertex_diag_endpoints`), the finite
vine count bound (`card_starShapedFiniteVines_le_extremal`), and the vine bipartite graph `4 n²`
size bound (`exists_starShaped_vineBipartiteGraph_le_four_sq`). -/
theorem witness_starShaped_monodromy_vines_bipartite :
    ∃ (K : Geometry.SimplicialComplex ℝ Plane) (hfin : K.faces.Finite),
      IsStarShaped K ∧ InGeneralPosition K ∧
      (extremalVertices K hfin).card = 3 ∧
      HasTrivialGeometricMonodromy K hfin ∧
      (∃ (v : K.vertices), IsExtremalVertex K v ∧
        (∃ θ : ℝ, IsLocalMinAt K θ v) ∧
        (∃ (u₁ u₂ : K.vertices) (ω₁ ω₂ : Plane),
          ∀ (v' : K.vertices) (θ : ℝ),
            (oneSkeleton K).Adj v' v →
            (∀ w : K.vertices, (oneSkeleton K).Adj w v → w ≠ v' →
              heightFn (unitVec θ) v.1 < heightFn (unitVec θ) w.1) →
            heightFn (unitVec θ) v.1 = heightFn (unitVec θ) v'.1 →
            IsExternalEdge K v v' ∧
              ((v' = u₁ ∧ unitVec θ = ω₁) ∨ (v' = u₂ ∧ unitVec θ = ω₂)))) ∧
      (∃ (Γ : List (ℝ → ℝ × ℝ)),
        IsFiniteVineDecomposition K hfin Γ ∧
        (∀ γ ∈ Γ, HasSingleExcursion γ) ∧
        Γ.length = 3 ∧
        (∀ θ : ℝ,
          optimalBottleneckCost (vineBipartiteGraph Γ Γ θ) =
            phtPointwiseDist K hfin K hfin θ) ∧
        (∀ θ : ℝ, (vineBipartiteGraph Γ Γ θ).graph.edgeSet.ncard ≤ 4 * 3 ^ 2)) := by
  obtain ⟨K, hfin, hstar, hgp, hcard3, hge3⟩ := three_leaf_star_total_vines_gt_extremal
  have hmono : HasTrivialGeometricMonodromy K hfin :=
    starShaped_hasTrivialGeometricMonodromy hfin hstar hgp
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (extremalVertices K hfin).card)
  have hv_ext : IsExtremalVertex K v := (mem_extremalVertices_iff hfin v).mp hv
  have hv_min : ∃ θ : ℝ, IsLocalMinAt K θ v :=
    (isExtremalVertex_iff_exists_localMin hfin v).mp hv_ext
  have hv_diag := extremal_vertex_diag_endpoints hfin hgp hv_ext
  obtain ⟨Γ, hdec, hexc, hle⟩ := card_starShapedFiniteVines_le_extremal hfin hstar hgp
  have hge := (hge3 Γ hdec hexc).1
  have hlen : Γ.length = 3 := by omega
  refine ⟨K, hfin, hstar, hgp, hcard3, hmono, ⟨v, hv_ext, hv_min, hv_diag⟩,
    Γ, hdec, hexc, hlen,
    fun θ => vineBipartiteGraph_phtPointwiseDist_eq hfin hfin hdec hdec θ, fun θ => ?_⟩
  rw [vineBipartiteGraph_edge_card_eq, hlen]
  norm_num

end Papers.arxiv_2505_04048

end
