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

public import Papers.arxiv_2505_04048.Matching

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Kinetic Hourglass Data Structure, Certificates, and Event Updates

This module formalizes Section 3 of Munch, Wang, and Wenk,
*The Kinetic Hourglass Data Structure for Computing the Bottleneck Distance of Dynamic Data*
(`arXiv:2505.04048`):

- Time-varying weighted graphs (`KineticWeightedGraph`), distinct-weight non-degeneracy
  (`DistinctWeights`), the kinetic hourglass state (`HourglassState`), edge partitions `L`, `M`,
  `U`, and the three hourglass certificates (`HourglassState.Valid`, Section 3.1),
- Internal event preservation (`internal_event_preserves_bottleneck`, Lemma 3.1 / `lem:Hall`),
- `L`-Event update (`l_event_update`, Lemma 3.2),
- `M`-Event update (`m_event_update`, Lemma 3.3), using Berge's Theorem on
  `M' = M^{t⁻} \ {e}` in `G' = Ĝ^{t⁻} \ {e}`,
- `U`-Event update (`u_event_update`, Lemma 3.4), using Berge's Theorem on
  `M' = M^{t⁻} \ {r}` in `G' = (Ĝ^{t⁻} ∪ {e}) \ {r}`,
- Compiling witnesses (`augment_without_deleting_edge_not_isMatching`,
  `m_event_augment_full_not_matching`) documenting that the literal `Aug(M^{t⁻}, P)` shorthand
  in L593 and L632 requires first removing the swapped matching edge (as done at L602 and L640).
-/

public section

namespace Papers.arxiv_2505_04048

open SimpleGraph

/-! ## Kinetic Weighted Graphs and Hourglass Certificates -/

/-- A kinetic weighted graph `𝒢^t = (G, c^t)` whose edge weights vary with time `t ∈ ℝ`
(Section 3, L420–L423). -/
@[ext]
structure KineticWeightedGraph (V : Type*) where
  /-- The fixed underlying graph `G`. -/
  graph : SimpleGraph V
  /-- The time-varying edge weight function `c^t`. -/
  weight : ℝ → Sym2 V → ℝ
  /-- Edge weights are nonnegative on `graph` at all times. -/
  weight_nonneg : ∀ t, ∀ e ∈ graph.edgeSet, 0 ≤ weight t e

/-- Snapshot of a kinetic weighted graph at time `t`. -/
def KineticWeightedGraph.atTime {V : Type*} (𝒦 : KineticWeightedGraph V) (t : ℝ) :
    WeightedGraph V where
  graph := 𝒦.graph
  weight := 𝒦.weight t
  weight_nonneg := 𝒦.weight_nonneg t

/-- Standing distinct-weight hypothesis (Section 3, L429): all edges of `𝒢.graph` have pairwise
distinct weights. -/
def DistinctWeights {V : Type*} (𝒢 : WeightedGraph V) : Prop :=
  Set.InjOn 𝒢.weight 𝒢.graph.edgeSet

/-- Characterization of `DistinctWeights` across module boundaries. -/
theorem distinctWeights_iff {V : Type*} {𝒢 : WeightedGraph V} :
    DistinctWeights 𝒢 ↔ Set.InjOn 𝒢.weight 𝒢.graph.edgeSet := by
  exact Iff.rfl

/-- The state of a kinetic hourglass on a weighted graph `𝒢` (Section 3, L430–L446):
a maintained matching `M`, the edge set `lowerEdges` of the lower max-heap `ℋ_L`, the edge set
`upperEdges` of the upper min-heap `ℋ_U`, and their roots `rootLower` and `rootUpper`. -/
@[ext]
structure HourglassState {V : Type*} (𝒢 : WeightedGraph V) where
  /-- The maintained perfect matching `M^t`. -/
  matching : 𝒢.graph.Subgraph
  /-- The edge set stored in the lower max-heap `ℋ_L` (`L^t ⊔ M^t`). -/
  lowerEdges : Set (Sym2 V)
  /-- The edge set stored in the upper min-heap `ℋ_U` (`U^t ∪ {r^t}`). -/
  upperEdges : Set (Sym2 V)
  /-- Root edge stored in the lower max-heap `ℋ_L`. -/
  rootLower : Sym2 V
  /-- Root edge stored in the upper min-heap `ℋ_U`. -/
  rootUpper : Sym2 V

/-- Non-matching lower edges `L = E(Ĝ) \ E(M)` (Section 3, L432). -/
def HourglassState.lowerNonMatching {V : Type*} {𝒢 : WeightedGraph V}
    (H : HourglassState 𝒢) : Set (Sym2 V) :=
  H.lowerEdges \ H.matching.edgeSet

/-- Membership characterization for `HourglassState.lowerNonMatching`. -/
theorem HourglassState.mem_lowerNonMatching_iff {V : Type*} {𝒢 : WeightedGraph V}
    {H : HourglassState 𝒢} {e : Sym2 V} :
    e ∈ H.lowerNonMatching ↔ e ∈ H.lowerEdges ∧ e ∉ H.matching.edgeSet := by
  exact Iff.rfl

/-- Strict upper edges `U = ℋ_U \ {r}` (Section 3, L433, L442). -/
def HourglassState.upperStrict {V : Type*} {𝒢 : WeightedGraph V}
    (H : HourglassState 𝒢) : Set (Sym2 V) :=
  H.upperEdges \ {H.rootUpper}

/-- Membership characterization for `HourglassState.upperStrict`. -/
theorem HourglassState.mem_upperStrict_iff {V : Type*} {𝒢 : WeightedGraph V}
    {H : HourglassState 𝒢} {e : Sym2 V} :
    e ∈ H.upperStrict ↔ e ∈ H.upperEdges ∧ e ≠ H.rootUpper := by
  exact Iff.rfl

/-- The three kinetic hourglass certificates at a snapshot `𝒢` (Section 3.1, L459–L470):
1. Max-heap property on `ℋ_L = E(Ĝ)` and min-heap property on `ℋ_U = (E \ E(Ĝ)) ∪ {r}`,
2. Both heaps share the same root `r = rootLower = rootUpper`,
3. `r` is the bottleneck edge of the optimal perfect matching `M ⊆ Ĝ`. -/
structure HourglassState.Valid {V : Type*} {𝒢 : WeightedGraph V}
    (H : HourglassState 𝒢) : Prop where
  /-- Lower heap edges belong to `G`. -/
  lower_sub : H.lowerEdges ⊆ 𝒢.graph.edgeSet
  /-- Upper heap edges belong to `G`. -/
  upper_sub : H.upperEdges ⊆ 𝒢.graph.edgeSet
  /-- `rootLower` belongs to the lower heap `ℋ_L`. -/
  rootLower_mem : H.rootLower ∈ H.lowerEdges
  /-- `rootUpper` belongs to the upper heap `ℋ_U`. -/
  rootUpper_mem : H.rootUpper ∈ H.upperEdges
  /-- Certificate 1a: max-heap property for `ℋ_L`. -/
  max_heap : ∀ e ∈ H.lowerEdges, 𝒢.weight e ≤ 𝒢.weight H.rootLower
  /-- Certificate 1b: min-heap property for `ℋ_U`. -/
  min_heap : ∀ e ∈ H.upperEdges, 𝒢.weight H.rootUpper ≤ 𝒢.weight e
  /-- `ℋ_L` equals the edge set of `Ĝ = G_{c(r)}`. -/
  lower_eq_threshold : H.lowerEdges = (thresholdGraph 𝒢 (𝒢.weight H.rootLower)).edgeSet
  /-- `ℋ_U` equals `(E \ ℋ_L) ∪ {r}`. -/
  upper_eq_compl : H.upperEdges = (𝒢.graph.edgeSet \ H.lowerEdges) ∪ {H.rootUpper}
  /-- Certificate 2: both heaps share the same root. -/
  same_root : H.rootLower = H.rootUpper
  /-- `M` is a perfect matching of `G`. -/
  matching_perfect : H.matching.IsPerfectMatching
  /-- All edges of `M` lie in `ℋ_L = E(Ĝ)`. -/
  matching_sub_lower : H.matching.edgeSet ⊆ H.lowerEdges
  /-- Certificate 3a: `r ∈ M`. -/
  root_mem_matching : H.rootLower ∈ H.matching.edgeSet
  /-- Certificate 3b: `c(r) = d_B(𝒢)`. -/
  root_weight_eq_opt : 𝒢.weight H.rootLower = optimalBottleneckCost 𝒢

/-- Under valid hourglass certificates and distinct edge weights, every edge in `ℋ_L \ {r}` has
strictly smaller weight than `r`. -/
theorem HourglassState.Valid.weight_lt_root_of_lower {V : Type*} {𝒢 : WeightedGraph V}
    {H : HourglassState 𝒢} (hV : H.Valid) (hdist : DistinctWeights 𝒢)
    {e : Sym2 V} (he : e ∈ H.lowerEdges) (hne : e ≠ H.rootLower) :
    𝒢.weight e < 𝒢.weight H.rootLower := by
  refine lt_of_le_of_ne (hV.max_heap e he) ?_
  intro heq
  exact hne (hdist (hV.lower_sub he) (hV.lower_sub hV.rootLower_mem) heq)

/-- Under valid hourglass certificates and distinct edge weights, every edge in `U = ℋ_U \ {r}`
has strictly greater weight than `r`. -/
theorem HourglassState.Valid.root_lt_weight_of_upperStrict {V : Type*} {𝒢 : WeightedGraph V}
    {H : HourglassState 𝒢} (hV : H.Valid) (hdist : DistinctWeights 𝒢)
    {e : Sym2 V} (he : e ∈ H.upperStrict) :
    𝒢.weight H.rootLower < 𝒢.weight e := by
  have heU : e ∈ H.upperEdges := he.1
  have hne : e ≠ H.rootUpper := he.2
  rw [hV.same_root]
  refine lt_of_le_of_ne (hV.min_heap e heU) ?_
  intro heq
  exact hne (hdist (hV.upper_sub hV.rootUpper_mem) (hV.upper_sub heU) heq).symm

/-- `H.upperStrict = E(G) \ H.lowerEdges` whenever `H` is valid. -/
theorem HourglassState.Valid.upperStrict_eq_diff {V : Type*} {𝒢 : WeightedGraph V}
    {H : HourglassState 𝒢} (hV : H.Valid) :
    H.upperStrict = 𝒢.graph.edgeSet \ H.lowerEdges := by
  ext e
  constructor
  · rintro ⟨heU, hne⟩
    rw [hV.upper_eq_compl] at heU
    rcases heU with hdiff | hEq
    · exact hdiff
    · exact absurd hEq hne
  · rintro ⟨heG, heL⟩
    refine ⟨?_, ?_⟩
    · rw [hV.upper_eq_compl]; exact Or.inl ⟨heG, heL⟩
    · intro hEq
      rw [← hV.same_root] at hEq
      exact heL (hEq ▸ hV.rootLower_mem)

/-- The sets `L`, `M`, `U` partition `E(G)` pairwise disjointly (Section 3, L436). -/
theorem HourglassState.Valid.edgeSet_partition {V : Type*} {𝒢 : WeightedGraph V}
    {H : HourglassState 𝒢} (hV : H.Valid) :
    H.lowerNonMatching ∪ H.matching.edgeSet ∪ H.upperStrict = 𝒢.graph.edgeSet ∧
    Disjoint H.lowerNonMatching H.matching.edgeSet ∧
    Disjoint H.lowerNonMatching H.upperStrict ∧
    Disjoint H.matching.edgeSet H.upperStrict := by
  have hLU : H.lowerNonMatching ∪ H.matching.edgeSet = H.lowerEdges :=
    Set.sdiff_union_of_subset hV.matching_sub_lower
  refine ⟨?_, disjoint_sdiff_self_left, ?_, ?_⟩
  · rw [hLU, hV.upperStrict_eq_diff, Set.union_sdiff_cancel hV.lower_sub]
  · rw [hV.upperStrict_eq_diff]
    exact Set.disjoint_left.mpr fun _ he1 he2 => he2.2 he1.1
  · rw [hV.upperStrict_eq_diff]
    exact Set.disjoint_left.mpr fun _ he1 he2 => he2.2 (hV.matching_sub_lower he1)

/-- Under valid certificates and distinct edge weights, `r` is the unique bottleneck edge of
every optimal perfect matching of `𝒢`. -/
theorem HourglassState.Valid.root_mem_of_isOptimalMatching {V : Type*} [Finite V]
    {𝒢 : WeightedGraph V} {H : HourglassState 𝒢} (hV : H.Valid) (hdist : DistinctWeights 𝒢)
    {M' : 𝒢.graph.Subgraph} (hM' : IsOptimalMatching 𝒢 M') :
    IsBottleneckEdge 𝒢 M' H.rootLower := by
  have hcost : bottleneckCost 𝒢 M' = 𝒢.weight H.rootLower := by
    rw [← optimalBottleneckCost_eq_of_isOptimalMatching hM', hV.root_weight_eq_opt]
  have hpm : M'.IsPerfectMatching := (isOptimalMatching_iff.mp hM').1
  have hne : M'.edgeSet.Nonempty := by
    have hVne : Nonempty V := by
      have hrm := hV.root_mem_matching
      induction H.rootLower using Sym2.ind with
      | _ u _ => exact ⟨u⟩
    obtain ⟨u⟩ := hVne
    obtain ⟨v, huv, _⟩ := (Subgraph.isPerfectMatching_iff.mp hpm) u
    exact ⟨s(u, v), huv⟩
  obtain ⟨e, heM', hew⟩ := exists_edge_weight_eq_bottleneckCost hne
  rw [hcost] at hew
  have heq : e = H.rootLower :=
    hdist (M'.edgeSet_subset heM') (hV.lower_sub hV.rootLower_mem) hew
  subst heq
  exact isBottleneckEdge_iff.mpr ⟨heM', hcost.symm⟩

/-- Under valid certificates and distinct edge weights, removing the root `r` from
`Ĝ = G_{c(r)}` destroys all perfect matchings (Section 3.2, L526). -/
theorem HourglassState.Valid.no_perfectMatching_delete_root {V : Type*} [Finite V]
    {𝒢 : WeightedGraph V} {H : HourglassState 𝒢} (hV : H.Valid) (hdist : DistinctWeights 𝒢) :
    ¬∃ M' : ((thresholdGraph 𝒢 (𝒢.weight H.rootLower)).deleteEdges {H.rootLower}).Subgraph,
      M'.IsPerfectMatching := by
  rintro ⟨M', hM'⟩
  let Mlift : 𝒢.graph.Subgraph :=
    { verts := M'.verts
      Adj := M'.Adj
      adj_sub := fun h => (thresholdGraph_adj.mp (M'.adj_sub h).1).1
      edge_vert := fun h => M'.edge_vert h
      symm := M'.symm }
  have hlift_pm : Mlift.IsPerfectMatching := hM'
  have hne : Mlift.edgeSet.Nonempty := by
    have hrm := hV.root_mem_matching
    induction H.rootLower using Sym2.ind with
    | _ u _ =>
      obtain ⟨v, huv, _⟩ := (Subgraph.isPerfectMatching_iff.mp hlift_pm) u
      exact ⟨s(u, v), huv⟩
  obtain ⟨e, heM, hew⟩ := exists_edge_weight_eq_bottleneckCost hne
  have he_lt : 𝒢.weight e < 𝒢.weight H.rootLower := by
    have he' : e ∈ ((thresholdGraph 𝒢 (𝒢.weight H.rootLower)).deleteEdges {H.rootLower}).edgeSet :=
      M'.edgeSet_subset heM
    rw [SimpleGraph.edgeSet_deleteEdges] at he'
    have heL : e ∈ H.lowerEdges := by
      rw [hV.lower_eq_threshold]
      exact he'.1
    have hne_r : e ≠ H.rootLower := by
      simpa using he'.2
    exact hV.weight_lt_root_of_lower hdist heL hne_r
  have hopt_le : optimalBottleneckCost 𝒢 ≤ bottleneckCost 𝒢 Mlift := by
    have hex : ∃ N : 𝒢.graph.Subgraph, N.IsPerfectMatching := ⟨H.matching, hV.matching_perfect⟩
    rw [optimalBottleneckCost_le_iff hex]
    refine ⟨bottleneckCost_nonneg 𝒢 Mlift,
      (exists_perfectMatching_thresholdGraph_iff (bottleneckCost_nonneg 𝒢 Mlift)).mpr
        ⟨Mlift, hlift_pm, le_rfl⟩⟩
  linarith [hV.root_weight_eq_opt]

/-! ## Private Infrastructure for Event Updates -/

/-- Helper: given a perfect matching `M` inside `G_{c(r)}` containing `r`, explicit edge sets
matching `G_{c(r)}` and `(E \ G_{c(r)}) ∪ {r}`, and knowing `G_{c(r)} \ {r}` has no perfect
matching, `r` gives the optimal bottleneck cost and the hourglass state is valid. -/
private theorem valid_of_threshold_barrier {V : Type*} [Finite V] {𝒢 : WeightedGraph V}
    {M : 𝒢.graph.Subgraph} {lower upper : Set (Sym2 V)} {r : Sym2 V}
    (hrG : r ∈ 𝒢.graph.edgeSet)
    (hM_pm : M.IsPerfectMatching)
    (hrM : r ∈ M.edgeSet)
    (hM_le : ∀ e ∈ M.edgeSet, 𝒢.weight e ≤ 𝒢.weight r)
    (hlower_eq : lower = (thresholdGraph 𝒢 (𝒢.weight r)).edgeSet)
    (hupper_eq : upper = (𝒢.graph.edgeSet \ lower) ∪ {r})
    (hno_pm : ¬∃ N : ((thresholdGraph 𝒢 (𝒢.weight r)).deleteEdges {r}).Subgraph,
      N.IsPerfectMatching) :
    let H' : HourglassState 𝒢 :=
      { matching := M
        lowerEdges := lower
        upperEdges := upper
        rootLower := r
        rootUpper := r }
    H'.Valid ∧ optimalBottleneckCost 𝒢 = 𝒢.weight r := by
  intro H'
  have hr_nonneg : 0 ≤ 𝒢.weight r := 𝒢.weight_nonneg r hrG
  have hr_lower : r ∈ lower := by
    rw [hlower_eq]; exact mem_edgeSet_thresholdGraph_iff.mpr ⟨hrG, le_rfl⟩
  have hex : ∃ N : 𝒢.graph.Subgraph, N.IsPerfectMatching := ⟨M, hM_pm⟩
  have hcost_M : bottleneckCost 𝒢 M ≤ 𝒢.weight r := bottleneckCost_le_iff.mpr ⟨hr_nonneg, hM_le⟩
  have hopt_le : optimalBottleneckCost 𝒢 ≤ 𝒢.weight r := by
    rw [optimalBottleneckCost_le_iff hex]
    exact ⟨hr_nonneg, (exists_perfectMatching_thresholdGraph_iff hr_nonneg).mpr ⟨M, hM_pm, hcost_M⟩⟩
  have hopt_ge : 𝒢.weight r ≤ optimalBottleneckCost 𝒢 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨N, hN⟩ := exists_perfectMatching_thresholdGraph_optimal hex
    refine hno_pm ⟨{
      verts := N.verts
      Adj := N.Adj
      adj_sub := by
        intro u v huv
        have hadj := thresholdGraph_adj.mp (N.adj_sub huv)
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨thresholdGraph_adj.mpr ⟨hadj.1, hadj.2.trans (le_of_lt hlt)⟩, ?_⟩
        intro heq
        have heq' : s(u, v) = r := by simpa using heq
        have hwr : 𝒢.weight r ≤ optimalBottleneckCost 𝒢 := by
          rw [← heq']; exact hadj.2
        linarith
      edge_vert := fun h => N.edge_vert h
      symm := N.symm }, hN⟩
  have hopt_eq : optimalBottleneckCost 𝒢 = 𝒢.weight r := le_antisymm hopt_le hopt_ge
  refine ⟨?_, hopt_eq⟩
  exact
    { lower_sub := fun _ he => by
        dsimp only [H'] at he; rw [hlower_eq] at he; exact (mem_edgeSet_thresholdGraph_iff.mp he).1
      upper_sub := by
        intro _ he
        dsimp only [H'] at he; rw [hupper_eq] at he
        rcases he with ⟨heG, _⟩ | rfl
        · exact heG
        · exact hrG
      rootLower_mem := hr_lower
      rootUpper_mem := by dsimp only [H']; rw [hupper_eq]; exact Or.inr rfl
      max_heap := fun _ he => by
        dsimp only [H'] at he ⊢
        rw [hlower_eq] at he
        exact (mem_edgeSet_thresholdGraph_iff.mp he).2
      min_heap := by
        intro _ he
        dsimp only [H'] at he ⊢; rw [hupper_eq] at he
        rcases he with ⟨heG, heNotL⟩ | rfl
        · by_contra hlt
          push Not at hlt
          rw [hlower_eq] at heNotL
          exact heNotL (mem_edgeSet_thresholdGraph_iff.mpr ⟨heG, le_of_lt hlt⟩)
        · exact le_rfl
      lower_eq_threshold := hlower_eq
      upper_eq_compl := hupper_eq
      same_root := rfl
      matching_perfect := hM_pm
      matching_sub_lower := fun _ he => by
        dsimp only [H'] at he ⊢; rw [hlower_eq]
        exact mem_edgeSet_thresholdGraph_iff.mpr ⟨M.edgeSet_subset he, hM_le _ he⟩
      root_mem_matching := hrM
      root_weight_eq_opt := hopt_eq.symm }

/-- Deleting a single edge `e = s(u, v)` from a perfect matching `M` and removing `{u, v}` from
its vertex set produces a matching `M'` in `G'` whose only unmatched vertices are `u` and `v`. -/
def removeMatchingEdge {V : Type*} {G G' : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) {u v : V} (huv : M.Adj u v)
    (hsub : ∀ x y, M.Adj x y → s(x, y) ≠ s(u, v) → G'.Adj x y) : G'.Subgraph where
  verts := Set.univ \ {u, v}
  Adj x y := M.Adj x y ∧ s(x, y) ≠ s(u, v)
  adj_sub := fun h => hsub _ _ h.1 h.2
  edge_vert := by
    intro x y h
    refine ⟨trivial, ?_⟩
    rintro (hxu | hxv)
    · have hxu' : x = u := hxu
      subst hxu'
      have hy : y = v := (Subgraph.isPerfectMatching_iff.mp hM x).unique h.1 huv
      exact h.2 (by rw [hy])
    · have hxv' : x = v := hxv
      subst hxv'
      have hy : y = u := (Subgraph.isPerfectMatching_iff.mp hM x).unique h.1 huv.symm
      exact h.2 (by rw [hy, Sym2.eq_swap])
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩

theorem removeMatchingEdge_isMatching {V : Type*} {G G' : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) {u v : V} (huv : M.Adj u v)
    (hsub : ∀ x y, M.Adj x y → s(x, y) ≠ s(u, v) → G'.Adj x y) :
    (removeMatchingEdge hM huv hsub).IsMatching := by
  intro x hx
  have hxne : x ≠ u ∧ x ≠ v := by
    have := hx.2
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using this
  obtain ⟨y, hxy, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM x
  have hne_e : s(x, y) ≠ s(u, v) := by
    intro heq
    have hmem : x ∈ s(u, v) := heq ▸ Sym2.mem_mk_left x y
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact hxne.1 rfl
    · exact hxne.2 rfl
  refine ⟨y, ⟨hxy, hne_e⟩, fun z hz => huniq z hz.1⟩

/-- Reversing an augmenting path yields an augmenting path with swapped endpoints. -/
private theorem isAugmentingPath_reverse {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    {u v : V} {p : G.Walk u v} (hp : IsAugmentingPath M p) :
    IsAugmentingPath M p.reverse where
  isPath := hp.isPath.reverse
  ne := hp.ne.symm
  start_notMem := hp.end_notMem
  end_notMem := hp.start_notMem
  isAlternating := by
    have heq : p.reverse.toSubgraph = p.toSubgraph := SimpleGraph.Walk.toSubgraph_reverse p
    rw [heq]
    exact hp.isAlternating

/-- If `M' = removeMatchingEdge hM huv hsub` has no augmenting path from `u` to `v` in `G'`,
then `G'` has no perfect matching at all (via Berge's Theorem). -/
private theorem no_perfectMatching_of_no_augmentingPath {V : Type*} [Finite V]
    {G G' : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) {u v : V} (huv : M.Adj u v)
    (hsub : ∀ x y, M.Adj x y → s(x, y) ≠ s(u, v) → G'.Adj x y)
    (hno : ∀ p : G'.Walk u v, ¬IsAugmentingPath (removeMatchingEdge hM huv hsub) p) :
    ¬∃ N : G'.Subgraph, N.IsPerfectMatching := by
  let M' := removeMatchingEdge hM huv hsub
  have hM'_match : M'.IsMatching := removeMatchingEdge_isMatching hM huv hsub
  have hno_any : ∀ (a b : V) (p : G'.Walk a b), ¬IsAugmentingPath M' p := by
    intro a b p hp
    have ha : a = u ∨ a = v := by
      by_contra h
      push Not at h
      exact hp.start_notMem ⟨trivial, by simp [h.1, h.2]⟩
    have hb : b = u ∨ b = v := by
      by_contra h
      push Not at h
      exact hp.end_notMem ⟨trivial, by simp [h.1, h.2]⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hp.ne rfl
    · exact hno p hp
    · exact hno p.reverse (isAugmentingPath_reverse hp)
    · exact hp.ne rfl
  have hmax : IsMaximumMatching M' := (berge_theorem hM'_match).mpr hno_any
  rintro ⟨N, hN⟩
  have hle : N.verts.ncard ≤ M'.verts.ncard :=
    (hM'_match.isMaximumMatching_iff_ncard_verts.mp hmax) N hN.1
  have hN_univ : N.verts = Set.univ := hN.2.verts_eq_univ
  have hu_notMem : u ∉ M'.verts := by simp [M', removeMatchingEdge]
  have hlt : M'.verts.ncard < (Set.univ : Set V).ncard :=
    Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
      ⟨Set.subset_univ _, fun h => hu_notMem (h ▸ Set.mem_univ u)⟩) (Set.toFinite _)
  rw [hN_univ] at hle
  omega

/-- Augmenting `M' = removeMatchingEdge hM huv hsub` along an augmenting path `p : G'.Walk u v`
produces a perfect matching of `G'`. -/
private theorem augment_removeMatchingEdge_isPerfect {V : Type*}
    {G G' : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) {u v : V} (huv : M.Adj u v)
    (hsub : ∀ x y, M.Adj x y → s(x, y) ≠ s(u, v) → G'.Adj x y)
    {p : G'.Walk u v} (hp : IsAugmentingPath (removeMatchingEdge hM huv hsub) p) :
    (augmentMatching (removeMatchingEdge hM huv hsub) p).IsPerfectMatching := by
  have hM'_match := removeMatchingEdge_isMatching hM huv hsub
  refine ⟨hp.isMatching_augment hM'_match, fun x => ?_⟩
  rw [hp.verts_augment_eq]
  by_cases hxu : x = u
  · subst hxu; exact Set.mem_insert _ _
  · by_cases hxv : x = v
    · subst hxv; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨trivial, by simp [hxu, hxv]⟩)

/-- Lifting a subgraph of a smaller graph `G' ≤ G` into `G.Subgraph`. -/
def liftSubgraph {V : Type*} {G' G : SimpleGraph V} (hle : G' ≤ G) (N : G'.Subgraph) :
    G.Subgraph where
  verts := N.verts
  Adj := N.Adj
  adj_sub := fun h => hle (N.adj_sub h)
  edge_vert := fun h => N.edge_vert h
  symm := N.symm

@[simp]
theorem liftSubgraph_edgeSet {V : Type*} {G' G : SimpleGraph V} (hle : G' ≤ G)
    (N : G'.Subgraph) : (liftSubgraph hle N).edgeSet = N.edgeSet := by
  ext e
  induction e using Sym2.ind with
  | _ x y => rfl

theorem liftSubgraph_isPerfectMatching {V : Type*} {G' G : SimpleGraph V} (hle : G' ≤ G)
    {N : G'.Subgraph} (hN : N.IsPerfectMatching) : (liftSubgraph hle N).IsPerfectMatching :=
  hN

/-- Transferring a subgraph of `G` across an equality of underlying graphs `G₁ = G₂`. -/
def castSubgraph {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂) (M : G₁.Subgraph) :
    G₂.Subgraph :=
  liftSubgraph (le_of_eq h) M

@[simp]
theorem castSubgraph_edgeSet {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂) (M : G₁.Subgraph) :
    (castSubgraph h M).edgeSet = M.edgeSet :=
  liftSubgraph_edgeSet _ M

private theorem no_perfectMatching_of_le {V : Type*} {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (hno : ¬∃ N : G₂.Subgraph, N.IsPerfectMatching) :
    ¬∃ N : G₁.Subgraph, N.IsPerfectMatching :=
  fun ⟨N, hN⟩ => hno ⟨liftSubgraph hle N, liftSubgraph_isPerfectMatching hle hN⟩

private theorem no_perfectMatching_delete_root_of_sub {V : Type*} [Finite V]
    {𝒢_bef 𝒢_aft : WeightedGraph V} {H : HourglassState 𝒢_bef}
    (hV : H.Valid) (hdist_bef : DistinctWeights 𝒢_bef)
    (hsub : (thresholdGraph 𝒢_aft (𝒢_aft.weight H.rootLower)).edgeSet ⊆ H.lowerEdges) :
    ¬∃ N : ((thresholdGraph 𝒢_aft (𝒢_aft.weight H.rootLower)).deleteEdges {H.rootLower}).Subgraph,
      N.IsPerfectMatching :=
  no_perfectMatching_of_le
    (fun x y hxy => by
      have h1 := SimpleGraph.deleteEdges_adj.mp hxy
      have he_in : s(x, y) ∈ (thresholdGraph 𝒢_bef (𝒢_bef.weight H.rootLower)).edgeSet := by
        rw [← hV.lower_eq_threshold]; exact hsub h1.1
      exact SimpleGraph.deleteEdges_adj.mpr ⟨he_in, h1.2⟩)
    (hV.no_perfectMatching_delete_root hdist_bef)

/-! ## Event Lemmas (Section 3.2) -/

/-- **Lemma 3.1 (Internal Event)** (`\label{lem:Hall}`, L501–L532):
if the hourglass `H` satisfies all certificates at time `t⁻` (with distinct edge weights at
`t⁻` and `t⁺`) and the event at time `t` is an internal event of `ℋ_U` or `ℋ_L` (so no edge
crosses the root `r = r^{t⁻}`), then `r` remains the shared root and unique bottleneck edge
at time `t⁺` (`ê^{t⁻} = ê^{t⁺}`), `d_B(𝒢^{t⁺}) = c^{t⁺}(r)`, and keeping the same edge sets
and matching satisfies all hourglass certificates at `t⁺`. -/
theorem internal_event_preserves_bottleneck {V : Type*} [Finite V]
    {𝒢_bef 𝒢_aft : WeightedGraph V} (hG : 𝒢_bef.graph = 𝒢_aft.graph)
    {H : HourglassState 𝒢_bef}
    (hV : H.Valid) (hdist_bef : DistinctWeights 𝒢_bef) (hdist_aft : DistinctWeights 𝒢_aft)
    (h_lower : ∀ e ∈ H.lowerEdges, 𝒢_aft.weight e ≤ 𝒢_aft.weight H.rootLower)
    (h_upper : ∀ e ∈ H.upperEdges, 𝒢_aft.weight H.rootLower ≤ 𝒢_aft.weight e) :
    let r := H.rootLower
    let H' : HourglassState 𝒢_aft :=
      { matching := castSubgraph hG H.matching
        lowerEdges := H.lowerEdges
        upperEdges := H.upperEdges
        rootLower := r
        rootUpper := r }
    H'.Valid ∧
      optimalBottleneckCost 𝒢_aft = 𝒢_aft.weight r ∧
      (∀ M' : 𝒢_aft.graph.Subgraph, IsOptimalMatching 𝒢_aft M' → IsBottleneckEdge 𝒢_aft M' r) := by
  intro r H'
  have hrG_aft : r ∈ 𝒢_aft.graph.edgeSet := by rw [← hG]; exact hV.lower_sub hV.rootLower_mem
  have hGamma_eq : H.lowerEdges = (thresholdGraph 𝒢_aft (𝒢_aft.weight r)).edgeSet := by
    ext e
    rw [mem_edgeSet_thresholdGraph_iff, ← hG]
    constructor
    · intro heL
      exact ⟨hV.lower_sub heL, h_lower e heL⟩
    · rintro ⟨heG, hw⟩
      by_contra heNotL
      have heU : e ∈ H.upperStrict := by rw [hV.upperStrict_eq_diff]; exact ⟨heG, heNotL⟩
      have hge := h_upper e heU.1
      have heq : 𝒢_aft.weight e = 𝒢_aft.weight r := le_antisymm hw hge
      have hsame : e = r := hdist_aft (by rwa [← hG]) hrG_aft heq
      exact heNotL (hsame ▸ hV.rootLower_mem)
  have hupper_eq : H.upperEdges = (𝒢_aft.graph.edgeSet \ H.lowerEdges) ∪ {r} := by
    rw [← hG, hV.upper_eq_compl, ← hV.same_root]
  have hno_pm_aft := no_perfectMatching_delete_root_of_sub (𝒢_aft := 𝒢_aft) hV hdist_bef
    (by rw [← hGamma_eq])
  have hbar := valid_of_threshold_barrier
    (𝒢 := 𝒢_aft) (M := castSubgraph hG H.matching) (r := r)
    hrG_aft (liftSubgraph_isPerfectMatching _ hV.matching_perfect)
    (by rw [castSubgraph_edgeSet]; exact hV.root_mem_matching)
    (fun e he => h_lower e (hV.matching_sub_lower (by rwa [castSubgraph_edgeSet] at he)))
    hGamma_eq hupper_eq hno_pm_aft
  exact ⟨hbar.1, hbar.2, fun M' hM' => hbar.1.root_mem_of_isOptimalMatching hdist_aft hM'⟩

/-- **Lemma 3.2 (`L`-Event)** (Section 3.2, L548–L569):
when the root `r = r^{t⁻}` and a non-matching lower edge `e ∈ L^{t⁻}` swap priority at time `t`
(`c^{t⁻}(e) ≤ c^{t⁻}(r)` and `c^{t⁺}(r) < c^{t⁺}(e)`, with no other edge crossing `r`), moving
`e` from `ℋ_L` to `ℋ_U` preserves the matching `M^{t⁺} = M^{t⁻}` and leaves `r` as the shared
root and unique bottleneck edge at `t⁺`, satisfying all hourglass certificates. -/
theorem l_event_update {V : Type*} [Finite V]
    {𝒢_bef 𝒢_aft : WeightedGraph V} (hG : 𝒢_bef.graph = 𝒢_aft.graph)
    {H : HourglassState 𝒢_bef}
    (hV : H.Valid) (hdist_bef : DistinctWeights 𝒢_bef) (hdist_aft : DistinctWeights 𝒢_aft)
    {e : Sym2 V} (heL : e ∈ H.lowerNonMatching)
    (h_swap_aft : 𝒢_aft.weight H.rootLower < 𝒢_aft.weight e)
    (h_other_lower : ∀ e' ∈ H.lowerEdges \ {e}, 𝒢_aft.weight e' ≤ 𝒢_aft.weight H.rootLower)
    (h_upper : ∀ e' ∈ H.upperStrict, 𝒢_aft.weight H.rootLower < 𝒢_aft.weight e') :
    let r := H.rootLower
    let H' : HourglassState 𝒢_aft :=
      { matching := castSubgraph hG H.matching
        lowerEdges := H.lowerEdges \ {e}
        upperEdges := insert e H.upperEdges
        rootLower := r
        rootUpper := r }
    H'.Valid ∧
      optimalBottleneckCost 𝒢_aft = 𝒢_aft.weight r ∧
      (∀ M' : 𝒢_aft.graph.Subgraph, IsOptimalMatching 𝒢_aft M' → IsBottleneckEdge 𝒢_aft M' r) := by
  intro r H'
  have hrG_aft : r ∈ 𝒢_aft.graph.edgeSet := by rw [← hG]; exact hV.lower_sub hV.rootLower_mem
  have hthr_eq : H.lowerEdges \ {e} = (thresholdGraph 𝒢_aft (𝒢_aft.weight r)).edgeSet := by
    ext x
    rw [mem_edgeSet_thresholdGraph_iff, ← hG]
    constructor
    · rintro ⟨hxL, hne⟩
      exact ⟨hV.lower_sub hxL, h_other_lower x ⟨hxL, hne⟩⟩
    · rintro ⟨hxG, hxw⟩
      have hne : x ≠ e := fun h => by subst h; linarith
      refine ⟨?_, hne⟩
      by_contra hxNotL
      have hxU : x ∈ H.upperStrict := by rw [hV.upperStrict_eq_diff]; exact ⟨hxG, hxNotL⟩
      linarith [h_upper x hxU]
  have hupper_eq : insert e H.upperEdges = (𝒢_aft.graph.edgeSet \ (H.lowerEdges \ {e})) ∪ {r} := by
    rw [← hG, hV.upper_eq_compl, ← hV.same_root]
    ext x
    constructor
    · rintro (rfl | (⟨hxG, hxNotL⟩ | rfl))
      · exact Or.inl ⟨hV.lower_sub heL.1, fun h => h.2 rfl⟩
      · exact Or.inl ⟨hxG, fun h => hxNotL h.1⟩
      · exact Or.inr rfl
    · rintro (⟨hxG, hxNot⟩ | rfl)
      · by_cases hxe : x = e
        · exact Or.inl hxe
        · exact Or.inr (Or.inl ⟨hxG, fun hxL => hxNot ⟨hxL, hxe⟩⟩)
      · exact Or.inr (Or.inr rfl)
  have hno_pm_aft := no_perfectMatching_delete_root_of_sub (𝒢_aft := 𝒢_aft) hV hdist_bef
    (by rw [← hthr_eq]; exact Set.sdiff_subset)
  have hM_le : ∀ x ∈ (castSubgraph hG H.matching).edgeSet, 𝒢_aft.weight x ≤ 𝒢_aft.weight r := by
    intro x hx
    rw [castSubgraph_edgeSet] at hx
    have hxne : x ≠ e := fun h => heL.2 (h ▸ hx)
    exact h_other_lower x ⟨hV.matching_sub_lower hx, hxne⟩
  have hbar := valid_of_threshold_barrier
    (𝒢 := 𝒢_aft) (M := castSubgraph hG H.matching) (r := r)
    hrG_aft (liftSubgraph_isPerfectMatching _ hV.matching_perfect)
    (by rw [castSubgraph_edgeSet]; exact hV.root_mem_matching)
    hM_le hthr_eq hupper_eq hno_pm_aft
  exact ⟨hbar.1, hbar.2, fun M' hM' => hbar.1.root_mem_of_isOptimalMatching hdist_aft hM'⟩

/-- **Lemma 3.3 (`M`-Event)** (`\label{lem:M}`, Section 3.2, L581–L618):
assume `r = r^{t⁻}` and `e = s(u, v) ∈ M^{t⁻} \ {r}` swap priority at time `t`
(`c^{t⁻}(e) < c^{t⁻}(r)` and `c^{t⁺}(r) < c^{t⁺}(e)`, matching L540 and the proof at L613–L616,
with no other edge crossing `{r, e}`). Let `G' = Ĝ^{t⁻} \ {e}` and `M' = M^{t⁻} \ {e}`.
Exactly one of the following mutually exclusive scenarios holds:
1. There exists an `M'`-augmenting path `P` in `G'` from `u` to `v`. Then for any such `P`,
   `M^{t⁺} = Aug(M', P)` is a perfect matching in `G'` containing `r`, `e` moves to `U^{t⁺}`,
   `r` remains the shared root and unique bottleneck edge at `t⁺`, and all hourglass certificates
   hold.
2. There is no `M'`-augmenting path in `G'` from `u` to `v`. Then `G'` has no perfect matching,
   `M^{t⁺} = M^{t⁻}`, `e` becomes the new shared root and unique bottleneck edge at `t⁺`
   (switching places with `r` in `ℋ_L`), and all hourglass certificates hold. -/
theorem m_event_update {V : Type*} [Finite V]
    {𝒢_bef 𝒢_aft : WeightedGraph V} (hG : 𝒢_bef.graph = 𝒢_aft.graph)
    {H : HourglassState 𝒢_bef}
    (hV : H.Valid) (hdist_bef : DistinctWeights 𝒢_bef) (hdist_aft : DistinctWeights 𝒢_aft)
    {u v : V} (heM : H.matching.Adj u v) (hne : s(u, v) ≠ H.rootLower)
    (h_swap_aft : 𝒢_aft.weight H.rootLower < 𝒢_aft.weight s(u, v))
    (h_other_lower : ∀ e' ∈ H.lowerEdges \ {s(u, v)}, 𝒢_aft.weight e' ≤ 𝒢_aft.weight H.rootLower)
    (h_upper : ∀ e' ∈ H.upperStrict, 𝒢_aft.weight s(u, v) < 𝒢_aft.weight e') :
    let r := H.rootLower
    let e := s(u, v)
    let G' := (thresholdGraph 𝒢_bef (𝒢_bef.weight r)).deleteEdges {e}
    let hsub : ∀ x y, H.matching.Adj x y → s(x, y) ≠ e → G'.Adj x y := fun x y hxy hne' => by
      have h1 : s(x, y) ∈ (thresholdGraph 𝒢_bef (𝒢_bef.weight r)).edgeSet := by
        rw [← hV.lower_eq_threshold]; exact hV.matching_sub_lower hxy
      exact SimpleGraph.deleteEdges_adj.mpr ⟨h1, by simpa using hne'⟩
    let M' := removeMatchingEdge hV.matching_perfect heM hsub
    have hG'_le : G' ≤ 𝒢_aft.graph := fun _ _ h => by
      rw [← hG]; exact (thresholdGraph_adj.mp (SimpleGraph.deleteEdges_adj.mp h).1).1
    (∃ p : G'.Walk u v, IsAugmentingPath M' p) ∧
      (∀ (p : G'.Walk u v), IsAugmentingPath M' p →
        let M_aft := liftSubgraph hG'_le (augmentMatching M' p)
        let H' : HourglassState 𝒢_aft :=
          { matching := M_aft
            lowerEdges := H.lowerEdges \ {e}
            upperEdges := insert e H.upperEdges
            rootLower := r
            rootUpper := r }
        H'.Valid ∧ r ∈ M_aft.edgeSet ∧ e ∈ H'.upperStrict ∧
          optimalBottleneckCost 𝒢_aft = 𝒢_aft.weight r ∧
          (∀ N : 𝒢_aft.graph.Subgraph, IsOptimalMatching 𝒢_aft N → IsBottleneckEdge 𝒢_aft N r))
    ∨
    (¬∃ p : G'.Walk u v, IsAugmentingPath M' p) ∧
      ((¬∃ N : G'.Subgraph, N.IsPerfectMatching) ∧
        let H' : HourglassState 𝒢_aft :=
          { matching := castSubgraph hG H.matching
            lowerEdges := H.lowerEdges
            upperEdges := (H.upperEdges \ {r}) ∪ {e}
            rootLower := e
            rootUpper := e }
        H'.Valid ∧ optimalBottleneckCost 𝒢_aft = 𝒢_aft.weight e ∧
          (∀ N : 𝒢_aft.graph.Subgraph,
            IsOptimalMatching 𝒢_aft N → IsBottleneckEdge 𝒢_aft N e)) := by
  intro r e G' hsub M' hG'_le
  have hrG_aft : r ∈ 𝒢_aft.graph.edgeSet := by rw [← hG]; exact hV.lower_sub hV.rootLower_mem
  have heL : e ∈ H.lowerEdges := hV.matching_sub_lower heM
  have heG_aft : e ∈ 𝒢_aft.graph.edgeSet := by rw [← hG]; exact hV.lower_sub heL
  have hthr_r : H.lowerEdges \ {e} = (thresholdGraph 𝒢_aft (𝒢_aft.weight r)).edgeSet := by
    ext x
    rw [mem_edgeSet_thresholdGraph_iff, ← hG]
    constructor
    · rintro ⟨hxL, hxne⟩
      exact ⟨hV.lower_sub hxL, h_other_lower x ⟨hxL, hxne⟩⟩
    · rintro ⟨hxG, hxw⟩
      have hxne : x ≠ e := fun h => by subst h; linarith
      refine ⟨?_, hxne⟩
      by_contra hxNotL
      have hxU : x ∈ H.upperStrict := by rw [hV.upperStrict_eq_diff]; exact ⟨hxG, hxNotL⟩
      linarith [h_upper x hxU]
  have hthr_e : H.lowerEdges = (thresholdGraph 𝒢_aft (𝒢_aft.weight e)).edgeSet := by
    ext x
    rw [mem_edgeSet_thresholdGraph_iff, ← hG]
    constructor
    · intro hxL
      refine ⟨hV.lower_sub hxL, ?_⟩
      by_cases hxe : x = e
      · rw [hxe]
      · exact (h_other_lower x ⟨hxL, hxe⟩).trans (le_of_lt h_swap_aft)
    · rintro ⟨hxG, hxw⟩
      by_contra hxNotL
      have hxU : x ∈ H.upperStrict := by rw [hV.upperStrict_eq_diff]; exact ⟨hxG, hxNotL⟩
      linarith [h_upper x hxU]
  by_cases hex : ∃ p : G'.Walk u v, IsAugmentingPath M' p
  · left
    refine ⟨hex, fun p hp => ?_⟩
    intro M_aft H'
    have hM_aft_pm : M_aft.IsPerfectMatching :=
      liftSubgraph_isPerfectMatching hG'_le (augment_removeMatchingEdge_isPerfect _ _ _ hp)
    have hr_in_M_aft : r ∈ M_aft.edgeSet := by
      by_contra hr_not
      refine hV.no_perfectMatching_delete_root hdist_bef ⟨{
        verts := M_aft.verts
        Adj := M_aft.Adj
        adj_sub := by
          intro x y hxy
          have h1 := SimpleGraph.deleteEdges_adj.mp ((augmentMatching M' p).adj_sub hxy)
          exact SimpleGraph.deleteEdges_adj.mpr ⟨h1.1, by
            intro hmem
            have heq : s(x, y) = r := by simpa using hmem
            exact hr_not (heq ▸ hxy)⟩
        edge_vert := fun h => M_aft.edge_vert h
        symm := M_aft.symm }, hM_aft_pm⟩
    have hno_pm_aft := no_perfectMatching_delete_root_of_sub (𝒢_aft := 𝒢_aft) hV hdist_bef
      (by rw [← hthr_r]; exact Set.sdiff_subset)
    have hM_le : ∀ x ∈ M_aft.edgeSet, 𝒢_aft.weight x ≤ 𝒢_aft.weight r := by
      intro x hx
      rw [liftSubgraph_edgeSet] at hx
      have hxG' : x ∈ G'.edgeSet := (augmentMatching M' p).edgeSet_subset hx
      rw [SimpleGraph.edgeSet_deleteEdges] at hxG'
      have hxL : x ∈ H.lowerEdges \ {e} := by
        rw [hV.lower_eq_threshold]
        exact ⟨hxG'.1, by simpa using hxG'.2⟩
      exact h_other_lower x hxL
    have hupper_eq :
        insert e H.upperEdges = (𝒢_aft.graph.edgeSet \ (H.lowerEdges \ {e})) ∪ {r} := by
      rw [← hG, hV.upper_eq_compl, ← hV.same_root]
      ext x
      constructor
      · rintro (rfl | (⟨hxG, hxNotL⟩ | rfl))
        · exact Or.inl ⟨hV.lower_sub heL, fun h => h.2 rfl⟩
        · exact Or.inl ⟨hxG, fun h => hxNotL h.1⟩
        · exact Or.inr rfl
      · rintro (⟨hxG, hxNot⟩ | rfl)
        · by_cases hxe : x = e
          · exact Or.inl hxe
          · exact Or.inr (Or.inl ⟨hxG, fun hxL => hxNot ⟨hxL, hxe⟩⟩)
        · exact Or.inr (Or.inr rfl)
    have hbar := valid_of_threshold_barrier
      (𝒢 := 𝒢_aft) (M := M_aft) (r := r) hrG_aft hM_aft_pm hr_in_M_aft hM_le
      hthr_r hupper_eq hno_pm_aft
    refine ⟨hbar.1, hr_in_M_aft, ⟨Set.mem_insert _ _, hne⟩, hbar.2,
      fun N hN => hbar.1.root_mem_of_isOptimalMatching hdist_aft hN⟩
  · right
    have hno_G' : ¬∃ N : G'.Subgraph, N.IsPerfectMatching :=
      no_perfectMatching_of_no_augmentingPath hV.matching_perfect heM hsub
        (fun p hp => hex ⟨p, hp⟩)
    refine ⟨hex, hno_G', ?_⟩
    intro H'
    have hno_pm_e : ¬∃ N : ((thresholdGraph 𝒢_aft (𝒢_aft.weight e)).deleteEdges {e}).Subgraph,
        N.IsPerfectMatching :=
      no_perfectMatching_of_le
        (fun x y hxy => by
          have h1 := SimpleGraph.deleteEdges_adj.mp hxy
          have hxL : s(x, y) ∈ H.lowerEdges := by rw [hthr_e]; exact h1.1
          rw [hV.lower_eq_threshold] at hxL
          exact SimpleGraph.deleteEdges_adj.mpr ⟨hxL, h1.2⟩)
        hno_G'
    have hM_le : ∀ x ∈ (castSubgraph hG H.matching).edgeSet, 𝒢_aft.weight x ≤ 𝒢_aft.weight e := by
      intro x hx
      rw [castSubgraph_edgeSet] at hx
      have hx_in : x ∈ (thresholdGraph 𝒢_aft (𝒢_aft.weight e)).edgeSet := by
        rw [← hthr_e]; exact hV.matching_sub_lower hx
      exact (mem_edgeSet_thresholdGraph_iff.mp hx_in).2
    have hupper_eq : (H.upperEdges \ {r}) ∪ {e} = (𝒢_aft.graph.edgeSet \ H.lowerEdges) ∪ {e} := by
      rw [← hG, ← hV.upperStrict_eq_diff, HourglassState.upperStrict, ← hV.same_root]
    have hbar := valid_of_threshold_barrier
      (𝒢 := 𝒢_aft) (M := castSubgraph hG H.matching) (r := e)
      heG_aft (liftSubgraph_isPerfectMatching _ hV.matching_perfect)
      (by rw [castSubgraph_edgeSet]; exact heM) hM_le hthr_e hupper_eq hno_pm_e
    exact ⟨hbar.1, hbar.2, fun N hN => hbar.1.root_mem_of_isOptimalMatching hdist_aft hN⟩

/-- **Lemma 3.4 (`U`-Event)** (`\label{lem:U}`, Section 3.2, L621–L653):
assume `r = r^{t⁻} = s(u, v)` and `e ∈ U^{t⁻}` swap priority at time `t`
(`c^{t⁻}(r) < c^{t⁻}(e)` and `c^{t⁺}(e) < c^{t⁺}(r)`, with no other edge crossing `{r, e}`).
Let `G' = (Ĝ^{t⁻} ∪ {e}) \ {r}` and `M' = M^{t⁻} \ {r}`.
Exactly one of the following mutually exclusive scenarios holds:
1. There exists an `M'`-augmenting path `P` in `G'` from `u` to `v`. Then for any such `P`,
   `M^{t⁺} = Aug(M', P)` is a perfect matching in `G'` containing `e`, `r` moves to `U^{t⁺}`,
   `e` becomes the new shared root and unique bottleneck edge at `t⁺`, and all hourglass
   certificates hold.
2. There is no `M'`-augmenting path in `G'` from `u` to `v`. Then `G'` has no perfect matching,
   `M^{t⁺} = M^{t⁻}`, `e` moves into `L^{t⁺}`, `r` remains the shared root and unique
   bottleneck edge at `t⁺`, and all hourglass certificates hold. -/
theorem u_event_update {V : Type*} [Finite V]
    {𝒢_bef 𝒢_aft : WeightedGraph V} (hG : 𝒢_bef.graph = 𝒢_aft.graph)
    {H : HourglassState 𝒢_bef}
    (hV : H.Valid) (hdist_bef : DistinctWeights 𝒢_bef) (hdist_aft : DistinctWeights 𝒢_aft)
    {u v : V} (hr_eq : H.rootLower = s(u, v))
    {e : Sym2 V} (heU : e ∈ H.upperStrict)
    (h_swap_aft : 𝒢_aft.weight e < 𝒢_aft.weight H.rootLower)
    (h_lower_other : ∀ e' ∈ H.lowerEdges \ {H.rootLower}, 𝒢_aft.weight e' < 𝒢_aft.weight e)
    (h_upper_other : ∀ e' ∈ H.upperStrict \ {e}, 𝒢_aft.weight H.rootLower < 𝒢_aft.weight e') :
    let r := H.rootLower
    let G' :=
      ((thresholdGraph 𝒢_bef (𝒢_bef.weight r)) ⊔ SimpleGraph.fromEdgeSet {e}).deleteEdges {r}
    have hrM : H.matching.Adj u v := by
      have := hV.root_mem_matching
      rwa [hr_eq] at this
    let hsub : ∀ x y, H.matching.Adj x y → s(x, y) ≠ s(u, v) → G'.Adj x y := fun x y hxy hne' => by
      have h1 : s(x, y) ∈ (thresholdGraph 𝒢_bef (𝒢_bef.weight r)).edgeSet := by
        rw [← hV.lower_eq_threshold]; exact hV.matching_sub_lower hxy
      exact SimpleGraph.deleteEdges_adj.mpr ⟨Or.inl h1, by
        rw [Set.mem_singleton_iff]; dsimp only [r]; rwa [hr_eq]⟩
    let M' := removeMatchingEdge hV.matching_perfect hrM hsub
    have hG'_le : G' ≤ 𝒢_aft.graph := by
      intro x y hxy
      rw [← hG]
      rcases (SimpleGraph.deleteEdges_adj.mp hxy).1 with h1 | h2
      · exact (thresholdGraph_adj.mp h1).1
      · have hmem : s(x, y) = e := by simpa using h2.1
        have heG : e ∈ 𝒢_bef.graph.edgeSet := hV.upper_sub heU.1
        rwa [← hmem] at heG
    (∃ p : G'.Walk u v, IsAugmentingPath M' p) ∧
      (∀ (p : G'.Walk u v), IsAugmentingPath M' p →
        let M_aft := liftSubgraph hG'_le (augmentMatching M' p)
        let H' : HourglassState 𝒢_aft :=
          { matching := M_aft
            lowerEdges := insert e (H.lowerEdges \ {r})
            upperEdges := insert r H.upperEdges
            rootLower := e
            rootUpper := e }
        H'.Valid ∧ e ∈ M_aft.edgeSet ∧ r ∈ H'.upperStrict ∧
          optimalBottleneckCost 𝒢_aft = 𝒢_aft.weight e ∧
          (∀ N : 𝒢_aft.graph.Subgraph, IsOptimalMatching 𝒢_aft N → IsBottleneckEdge 𝒢_aft N e))
    ∨
    (¬∃ p : G'.Walk u v, IsAugmentingPath M' p) ∧
      ((¬∃ N : G'.Subgraph, N.IsPerfectMatching) ∧
        let H' : HourglassState 𝒢_aft :=
          { matching := castSubgraph hG H.matching
            lowerEdges := insert e H.lowerEdges
            upperEdges := H.upperEdges \ {e}
            rootLower := r
            rootUpper := r }
        H'.Valid ∧ e ∈ H'.lowerNonMatching ∧ optimalBottleneckCost 𝒢_aft = 𝒢_aft.weight r ∧
          (∀ N : 𝒢_aft.graph.Subgraph,
            IsOptimalMatching 𝒢_aft N → IsBottleneckEdge 𝒢_aft N r)) := by
  intro r G' hrM hsub M' hG'_le
  have hrG_aft : r ∈ 𝒢_aft.graph.edgeSet := by rw [← hG]; exact hV.lower_sub hV.rootLower_mem
  have heG_bef : e ∈ 𝒢_bef.graph.edgeSet := hV.upper_sub heU.1
  have heG_aft : e ∈ 𝒢_aft.graph.edgeSet := by rwa [← hG]
  have he_ne_r : e ≠ r := by
    have := heU.2
    rwa [← hV.same_root] at this
  have he_not_L : e ∉ H.lowerEdges := (hV.upperStrict_eq_diff ▸ heU).2
  have hG'_edges : G'.edgeSet = insert e (H.lowerEdges \ {r}) := by
    ext x
    rw [SimpleGraph.edgeSet_deleteEdges, SimpleGraph.edgeSet_sup, ← hV.lower_eq_threshold]
    constructor
    · rintro ⟨hxL | hxE, hxne⟩
      · exact Or.inr ⟨hxL, by simpa using hxne⟩
      · have hxe : x = e := by
          rw [SimpleGraph.edgeSet_fromEdgeSet] at hxE
          exact hxE.1
        exact Or.inl hxe
    · rintro (rfl | ⟨hxL, hxne⟩)
      · refine ⟨Or.inr ?_, by simpa using he_ne_r⟩
        rw [SimpleGraph.edgeSet_fromEdgeSet]
        exact ⟨rfl, 𝒢_bef.graph.not_isDiag_of_mem_edgeSet heG_bef⟩
      · exact ⟨Or.inl hxL, by simpa using hxne⟩
  have hthr_e :
      insert e (H.lowerEdges \ {r}) = (thresholdGraph 𝒢_aft (𝒢_aft.weight e)).edgeSet := by
    ext x
    rw [mem_edgeSet_thresholdGraph_iff, ← hG]
    constructor
    · rintro (rfl | ⟨hxL, hxne⟩)
      · exact ⟨heG_bef, le_rfl⟩
      · exact ⟨hV.lower_sub hxL, le_of_lt (h_lower_other x ⟨hxL, hxne⟩)⟩
    · rintro ⟨hxG, hxw⟩
      by_cases hxe : x = e
      · exact Or.inl hxe
      · refine Or.inr ⟨?_, fun hxr => by subst hxr; linarith⟩
        by_contra hxNotL
        have hxU : x ∈ H.upperStrict \ {e} :=
          ⟨by rw [hV.upperStrict_eq_diff]; exact ⟨hxG, hxNotL⟩, hxe⟩
        linarith [h_upper_other x hxU]
  have hthr_r : insert e H.lowerEdges = (thresholdGraph 𝒢_aft (𝒢_aft.weight r)).edgeSet := by
    ext x
    rw [mem_edgeSet_thresholdGraph_iff, ← hG]
    constructor
    · rintro (rfl | hxL)
      · exact ⟨heG_bef, le_of_lt h_swap_aft⟩
      · refine ⟨hV.lower_sub hxL, ?_⟩
        by_cases hxr : x = r
        · rw [hxr]
        · exact (le_of_lt (h_lower_other x ⟨hxL, hxr⟩)).trans (le_of_lt h_swap_aft)
    · rintro ⟨hxG, hxw⟩
      by_cases hxe : x = e
      · exact Or.inl hxe
      · refine Or.inr ?_
        by_contra hxNotL
        have hxU : x ∈ H.upperStrict \ {e} :=
          ⟨by rw [hV.upperStrict_eq_diff]; exact ⟨hxG, hxNotL⟩, hxe⟩
        linarith [h_upper_other x hxU]
  by_cases hex : ∃ p : G'.Walk u v, IsAugmentingPath M' p
  · left
    refine ⟨hex, fun p hp => ?_⟩
    intro M_aft H'
    have hM_aft_pm : M_aft.IsPerfectMatching :=
      liftSubgraph_isPerfectMatching hG'_le (augment_removeMatchingEdge_isPerfect _ _ _ hp)
    have he_in_M_aft : e ∈ M_aft.edgeSet := by
      by_contra he_not
      refine hV.no_perfectMatching_delete_root hdist_bef ⟨{
        verts := M_aft.verts
        Adj := M_aft.Adj
        adj_sub := by
          intro x y hxy
          have hxG' : s(x, y) ∈ G'.edgeSet := (augmentMatching M' p).edgeSet_subset hxy
          rw [hG'_edges] at hxG'
          rcases hxG' with hxe | ⟨hxL, hxne⟩
          · exact absurd (hxe ▸ hxy) he_not
          · rw [hV.lower_eq_threshold] at hxL
            exact SimpleGraph.deleteEdges_adj.mpr ⟨hxL, by simpa using hxne⟩
        edge_vert := fun h => M_aft.edge_vert h
        symm := M_aft.symm }, hM_aft_pm⟩
    have hno_pm_e : ¬∃ N : ((thresholdGraph 𝒢_aft (𝒢_aft.weight e)).deleteEdges {e}).Subgraph,
        N.IsPerfectMatching :=
      no_perfectMatching_of_le
        (fun x y hxy => by
          have h1 := SimpleGraph.deleteEdges_adj.mp hxy
          have hx_in : s(x, y) ∈ insert e (H.lowerEdges \ {r}) := by rw [hthr_e]; exact h1.1
          rcases hx_in with hxe | ⟨hxL, hxne⟩
          · exact absurd (by simpa using hxe) h1.2
          · rw [hV.lower_eq_threshold] at hxL
            exact SimpleGraph.deleteEdges_adj.mpr ⟨hxL, by simpa using hxne⟩)
        (hV.no_perfectMatching_delete_root hdist_bef)
    have hM_le : ∀ x ∈ M_aft.edgeSet, 𝒢_aft.weight x ≤ 𝒢_aft.weight e := by
      intro x hx
      rw [liftSubgraph_edgeSet] at hx
      have hxG' : x ∈ G'.edgeSet := (augmentMatching M' p).edgeSet_subset hx
      rw [hG'_edges, hthr_e] at hxG'
      exact (mem_edgeSet_thresholdGraph_iff.mp hxG').2
    have hupper_eq :
        insert r H.upperEdges = (𝒢_aft.graph.edgeSet \ insert e (H.lowerEdges \ {r})) ∪ {e} := by
      rw [← hG, hV.upper_eq_compl, ← hV.same_root]
      ext x
      constructor
      · rintro (rfl | (⟨hxG, hxNotL⟩ | rfl))
        · exact Or.inl ⟨hV.lower_sub hV.rootLower_mem, fun h => by
            rcases h with hre | ⟨_, hne⟩
            · exact he_ne_r hre.symm
            · exact hne rfl⟩
        · by_cases hxe : x = e
          · exact Or.inr hxe
          · exact Or.inl ⟨hxG, fun h => by
              rcases h with hxe' | ⟨hxL, _⟩
              · exact hxe hxe'
              · exact hxNotL hxL⟩
        · exact Or.inl ⟨hV.lower_sub hV.rootLower_mem, fun h => by
            rcases h with hre | ⟨_, hne⟩
            · exact he_ne_r hre.symm
            · exact hne rfl⟩
      · rintro (⟨hxG, hxNot⟩ | rfl)
        · by_cases hxr : x = r
          · exact Or.inl hxr
          · exact Or.inr (Or.inl ⟨hxG, fun hxL => hxNot (Or.inr ⟨hxL, hxr⟩)⟩)
        · exact Or.inr (Or.inl ⟨heG_bef, he_not_L⟩)
    have hbar := valid_of_threshold_barrier
      (𝒢 := 𝒢_aft) (M := M_aft) (r := e) heG_aft hM_aft_pm he_in_M_aft hM_le
      hthr_e hupper_eq hno_pm_e
    refine ⟨hbar.1, he_in_M_aft, ⟨Set.mem_insert _ _, he_ne_r.symm⟩, hbar.2,
      fun N hN => hbar.1.root_mem_of_isOptimalMatching hdist_aft hN⟩
  · right
    have hno_G' : ¬∃ N : G'.Subgraph, N.IsPerfectMatching :=
      no_perfectMatching_of_no_augmentingPath hV.matching_perfect hrM hsub
        (fun p hp => hex ⟨p, hp⟩)
    refine ⟨hex, hno_G', ?_⟩
    intro H'
    have hno_pm_r : ¬∃ N : ((thresholdGraph 𝒢_aft (𝒢_aft.weight r)).deleteEdges {r}).Subgraph,
        N.IsPerfectMatching :=
      no_perfectMatching_of_le
        (fun x y hxy => by
          have h1 := SimpleGraph.deleteEdges_adj.mp hxy
          have hx_in : s(x, y) ∈ insert e H.lowerEdges := by rw [hthr_r]; exact h1.1
          change s(x, y) ∈ G'.edgeSet
          rw [hG'_edges]
          rcases hx_in with hxe | hxL
          · exact Or.inl hxe
          · exact Or.inr ⟨hxL, by simpa using h1.2⟩)
        hno_G'
    have hM_le : ∀ x ∈ (castSubgraph hG H.matching).edgeSet, 𝒢_aft.weight x ≤ 𝒢_aft.weight r := by
      intro x hx
      rw [castSubgraph_edgeSet] at hx
      have hx_in : x ∈ (thresholdGraph 𝒢_aft (𝒢_aft.weight r)).edgeSet := by
        rw [← hthr_r]; exact Or.inr (hV.matching_sub_lower hx)
      exact (mem_edgeSet_thresholdGraph_iff.mp hx_in).2
    have hupper_eq :
        H.upperEdges \ {e} = (𝒢_aft.graph.edgeSet \ insert e H.lowerEdges) ∪ {r} := by
      rw [← hG, hV.upper_eq_compl, ← hV.same_root]
      ext x
      constructor
      · rintro ⟨⟨hxG, hxNotL⟩ | rfl, hxne⟩
        · exact Or.inl ⟨hxG, fun h => by
            rcases h with rfl | hxL
            · exact hxne rfl
            · exact hxNotL hxL⟩
        · exact Or.inr rfl
      · rintro (⟨hxG, hxNot⟩ | rfl)
        · exact ⟨Or.inl ⟨hxG, fun hxL => hxNot (Or.inr hxL)⟩, fun hxe => hxNot (Or.inl hxe)⟩
        · exact ⟨Or.inr rfl, he_ne_r.symm⟩
    have hbar := valid_of_threshold_barrier
      (𝒢 := 𝒢_aft) (M := castSubgraph hG H.matching) (r := r)
      hrG_aft (liftSubgraph_isPerfectMatching _ hV.matching_perfect)
      (by rw [castSubgraph_edgeSet]; exact hV.root_mem_matching)
      hM_le hthr_r hupper_eq hno_pm_r
    have he_in_L' : e ∈ H'.lowerNonMatching :=
      ⟨Set.mem_insert _ _, fun h => by
        rw [castSubgraph_edgeSet] at h
        exact he_not_L (hV.matching_sub_lower h)⟩
    exact ⟨hbar.1, he_in_L', hbar.2, fun N hN => hbar.1.root_mem_of_isOptimalMatching hdist_aft hN⟩

/-! ## Formalization Note Witnesses for L593 and L632 Shorthand -/

/-- Witness for `## Formalization Notes` (Lemmas 3.3 and 3.4, L593 and L632):
if `M` is a perfect matching containing edge `e = s(u, v)` and `p` is an augmenting path
from `u` to `v` for `M' = M \ {e}` inside `G' = G \ {e}`, then literally augmenting the
unmodified matching `M` along `p` (forming `M ∆ p` without first deleting `e`) is **not** a
matching, because `u` becomes incident to both `e` and the first edge of `p`. -/
theorem augment_without_deleting_edge_not_isMatching {V : Type*}
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsPerfectMatching)
    {u v : V} (huv : M.Adj u v)
    {G' : SimpleGraph V} (hG' : G' ≤ G) (he_not : ¬G'.Adj u v)
    (hsub : ∀ x y, M.Adj x y → s(x, y) ≠ s(u, v) → G'.Adj x y)
    {p : G'.Walk u v} (hp : IsAugmentingPath (removeMatchingEdge hM huv hsub) p) :
    ¬(augmentMatching M (p.map (SimpleGraph.Hom.ofLE hG'))).IsMatching := by
  intro hmatch
  let pG : G.Walk u v := p.map (SimpleGraph.Hom.ofLE hG')
  have hp_not_nil : ¬p.Nil := hp.not_nil
  cases p with
  | nil => exact hp_not_nil SimpleGraph.Walk.Nil.nil
  | @cons _ w _ hadj rest =>
    have hw_ne_v : w ≠ v := fun h => he_not (h ▸ hadj)
    have hpG_adj_uw : pG.toSubgraph.Adj u w := by
      rw [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]
      simp [pG]
    have hM_not_uw : ¬M.Adj u w := fun h =>
      hw_ne_v ((Subgraph.isPerfectMatching_iff.mp hM u).unique h huv)
    have haug_uw : (augmentMatching M pG).Adj u w :=
      Subgraph.augment_adj.mpr (Or.inr ⟨hpG_adj_uw, hM_not_uw⟩)
    have hpG_not_uv : ¬pG.toSubgraph.Adj u v := by
      intro h
      rw [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges] at h
      have : s(u, v) ∈ (Walk.cons hadj rest).edges := by
        simpa [pG, SimpleGraph.Walk.edges_map] using h
      exact he_not ((Walk.cons hadj rest).adj_of_mem_edges this)
    have haug_uv : (augmentMatching M pG).Adj u v :=
      Subgraph.augment_adj.mpr (Or.inl ⟨huv, hpG_not_uv⟩)
    have hu_in : u ∈ (augmentMatching M pG).verts := (augmentMatching M pG).edge_vert haug_uv
    exact hw_ne_v ((hmatch hu_in).unique haug_uw haug_uv)

/-- Concrete 4-vertex bipartite graph (`K_{2,2}`) instantiating `M`-Event Scenario 1 and showing
both that `Aug(M \ {e}, P)` is a valid perfect matching and that `Aug(M, P)` is not a matching. -/
theorem m_event_augment_full_not_matching :
    ∃ (G : SimpleGraph (Fin 4)) (M : G.Subgraph) (hM : M.IsPerfectMatching)
      (u v : Fin 4) (huv : M.Adj u v)
      (G' : SimpleGraph (Fin 4)) (hG' : G' ≤ G) (_ : ¬G'.Adj u v)
      (hsub : ∀ x y, M.Adj x y → s(x, y) ≠ s(u, v) → G'.Adj x y)
      (p : G'.Walk u v),
      IsAugmentingPath (removeMatchingEdge hM huv hsub) p ∧
      ¬(augmentMatching M (p.map (SimpleGraph.Hom.ofLE hG'))).IsMatching := by
  let G : SimpleGraph (Fin 4) :=
    SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}
  let M : G.Subgraph :=
    { verts := Set.univ
      Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)
      adj_sub := by
        intro x y h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [G, SimpleGraph.fromEdgeSet]
      edge_vert := fun _ => trivial
      symm := ⟨by rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩ }
  have hM : M.IsPerfectMatching := by
    refine ⟨fun x _ => ?_, fun _ => trivial⟩
    fin_cases x
    · exact ⟨1, by simp [M], fun y hy => by fin_cases y <;> simp_all [M]⟩
    · exact ⟨0, by simp [M], fun y hy => by fin_cases y <;> simp_all [M]⟩
    · exact ⟨3, by simp [M], fun y hy => by fin_cases y <;> simp_all [M]⟩
    · exact ⟨2, by simp [M], fun y hy => by fin_cases y <;> simp_all [M]⟩
  have huv : M.Adj 0 1 := by simp [M]
  let G' : SimpleGraph (Fin 4) := G.deleteEdges {s(0, 1)}
  have hG' : G' ≤ G := SimpleGraph.deleteEdges_le _
  have he_not : ¬G'.Adj 0 1 := by simp [G']
  have hsub : ∀ x y, M.Adj x y → s(x, y) ≠ s((0 : Fin 4), 1) → G'.Adj x y := fun x y hxy hne =>
    SimpleGraph.deleteEdges_adj.mpr ⟨M.adj_sub hxy, by simpa using hne⟩
  have h03 : G'.Adj 0 3 := by simp [G', G, SimpleGraph.fromEdgeSet, Sym2.eq_swap]
  have h32 : G'.Adj 3 2 := by simp [G', G, SimpleGraph.fromEdgeSet, Sym2.eq_swap]
  have h21 : G'.Adj 2 1 := by simp [G', G, SimpleGraph.fromEdgeSet, Sym2.eq_swap]
  let p : G'.Walk 0 1 := Walk.cons h03 (Walk.cons h32 (Walk.cons h21 Walk.nil))
  have hp : IsAugmentingPath (removeMatchingEdge hM huv hsub) p := by
    refine
      { isPath := by
          rw [Walk.isPath_def]
          simp [p]
        ne := by decide
        start_notMem := by simp [removeMatchingEdge]
        end_notMem := by simp [removeMatchingEdge]
        isAlternating := ?_ }
    intro x y z hyz hxy hxz
    have hx_p : s(x, y) ∈ p.edges := Walk.adj_toSubgraph_iff_mem_edges.mp hxy
    have hx_p' : s(x, z) ∈ p.edges := Walk.adj_toSubgraph_iff_mem_edges.mp hxz
    simp only [p, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
      at hx_p hx_p'
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [removeMatchingEdge, M]
  exact ⟨G, M, hM, 0, 1, huv, G', hG', he_not, hsub, p, hp,
    augment_without_deleting_edge_not_isMatching hM huv hG' he_not hsub hp⟩

end Papers.arxiv_2505_04048
