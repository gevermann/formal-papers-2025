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

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Hall
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Background: Matchings, Bottleneck Cost, and Persistence Diagram Reduction

This module formalizes Section 2 of Munch, Wang, and Wenk,
*The Kinetic Hourglass Data Structure for Computing the Bottleneck Distance of Dynamic Data*
(`arXiv:2505.04048`):

- Hall's Marriage Theorem (`\label{thm:Hall}`, Theorem 2.1),
- Weighted graphs, bottleneck cost, bottleneck edges, and optimal matchings (Definition 2.2),
- Augmenting paths and Berge's Theorem (`\label{thm:Berge}`, Definition 2.3 and Theorem 2.4),
  recalled directly from `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge`,
- Threshold subgraphs `G_λ` and optimal bottleneck cost `d_B(G)` (Definition 2.5),
- Persistence diagrams, partial matchings, bottleneck distance `d_B(X, Y)`, metric properties
  (symmetry, triangle inequality, permutation and diagonal invariance), and the Edelsbrunner–Harer
  Reduction Lemma (`d_B(G) = d_B(X, Y)`, Lemma 2.6).
-/

public section

namespace Papers.arxiv_2505_04048

open SimpleGraph

/-! ## Hall's Marriage Theorem and Berge's Theorem -/

/-- **Hall's Marriage Theorem** (`\label{thm:Hall}`, Theorem 2.1): a finite bipartite graph
`G = (X ⊔ Y, E)` with `|X| = |Y|` admits a perfect matching if and only if every subset
`W ⊆ X` has neighborhood `N(W)` in `Y` of cardinality at least `|W|`. -/
theorem hall_marriage_theorem {V : Type*} [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hbip : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) (hcard : X.ncard = Y.ncard) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      ∀ W ⊆ X, W.ncard ≤ (⋃ x ∈ W, G.neighborSet x).ncard := by
  classical
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨M, hM⟩ W hWX
    have huniq : ∀ x : V, ∃! w, M.Adj x w := Subgraph.isPerfectMatching_iff.mp hM
    choose f hf using huniq
    have hf_inj : Set.InjOn f W := by
      intro x _ y _ hxy
      have hx : M.Adj (f x) x := (hf x).1.symm
      have hy : M.Adj (f y) y := (hf y).1.symm
      rw [hxy] at hx
      exact ((hf (f y)).2 x hx).trans ((hf (f y)).2 y hy).symm
    have hf_maps : Set.MapsTo f W (⋃ x ∈ W, G.neighborSet x) := by
      intro x hx
      exact Set.mem_biUnion hx (M.adj_sub (hf x).1)
    have hcard_le : W.toFinset.card ≤ (⋃ x ∈ W, G.neighborSet x).toFinset.card :=
      Finset.card_le_card_of_injOn f
        (fun x hx => Set.mem_toFinset.mpr (hf_maps (Set.mem_toFinset.mp hx)))
        (fun x hx y hy hxy => hf_inj (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy) hxy)
    simpa only [Set.ncard_eq_toFinset_card'] using hcard_le
  · intro hhall
    obtain ⟨M, hXsub, hM⟩ := G.exists_isMatching_of_forall_ncard_le hbip hhall
    refine ⟨M, hM, fun v => ?_⟩
    have hv_mem : v ∈ X ∪ Y := by rw [hcov]; trivial
    rcases hv_mem with hvX | hvY
    · exact hXsub hvX
    · have hMY_sub : M.verts ∩ Y ⊆ Y := Set.inter_subset_right
      have hcard_eq : (M.verts ∩ Y).ncard = Y.ncard := by
        choose f hf using fun x : X => hM (hXsub x.2)
        have hf_memY : ∀ x : X, f x ∈ M.verts ∩ Y := fun x =>
          ⟨M.edge_vert (hf x).1.symm, hbip.mem_of_mem_adj x.2 (M.adj_sub (hf x).1)⟩
        have hf_inj : Function.Injective f := by
          intro x y hxy
          apply Subtype.ext
          have hx : M.Adj (f x) x := (hf x).1.symm
          have hy : M.Adj (f y) y := (hf y).1.symm
          rw [hxy] at hx
          exact (hM (M.edge_vert hy)).unique hx hy
        have hle : X.ncard ≤ (M.verts ∩ Y).ncard := by
          have h1 : (Set.range f).ncard ≤ (M.verts ∩ Y).ncard :=
            Set.ncard_le_ncard (Set.range_subset_iff.mpr hf_memY) (Set.toFinite _)
          rw [Set.ncard_range_of_injective hf_inj, Nat.card_coe_set_eq] at h1
          exact h1
        have hge : (M.verts ∩ Y).ncard ≤ Y.ncard := Set.ncard_le_ncard hMY_sub (Set.toFinite _)
        omega
      have hMY_eq : M.verts ∩ Y = Y :=
        Set.eq_of_subset_of_ncard_le hMY_sub hcard_eq.ge (Set.toFinite Y)
      have hv_in : v ∈ M.verts ∩ Y := by rwa [hMY_eq]
      exact hv_in.1

/-- An `M`-augmenting path in `G` (Definition 2.3), recalled from
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge`. -/
abbrev IsAugmentingPath {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) {u v : V}
    (p : G.Walk u v) : Prop :=
  M.IsAugmentingPath p

/-- Augmentation `Aug(M, P) = M ∆ P` of a matching `M` along a walk `P` (Section 2, L233),
recalled from `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge`. -/
abbrev augmentMatching {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) {u v : V}
    (p : G.Walk u v) : G.Subgraph :=
  M.augment p

/-- A maximum matching of `G` (Section 2, L175), recalled from
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge`. -/
abbrev IsMaximumMatching {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) : Prop :=
  M.IsMaximumMatching

/-- **Berge's Theorem** (`\label{thm:Berge}`, Theorem 2.4): a matching `M` in a finite graph `G`
is a maximum matching if and only if `G` contains no `M`-augmenting path. -/
theorem berge_theorem {V : Type*} [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) :
    IsMaximumMatching M ↔ ∀ (u v : V) (p : G.Walk u v), ¬IsAugmentingPath M p :=
  hM.isMaximumMatching_iff_forall_not_isAugmentingPath

/-- Augmenting a matching `M` along an `M`-augmenting path `P` increases its edge cardinality
by `1` (Section 2, L234). -/
theorem card_augment_eq_add_one {V : Type*} [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    {u v : V} {p : G.Walk u v} (hM : M.IsMatching) (hp : IsAugmentingPath M p) :
    (augmentMatching M p).edgeSet.ncard = M.edgeSet.ncard + 1 := by
  have h1 := (hp.isMatching_augment hM).ncard_verts_eq_two_mul
  have h2 := hM.ncard_verts_eq_two_mul
  have h3 := hp.ncard_verts_augment
  change (M.augment p).edgeSet.ncard = M.edgeSet.ncard + 1
  omega

/-! ## Weighted Graphs, Bottleneck Cost, and Threshold Subgraphs -/

/-- A weighted graph `𝒢 = (G, c)` with nonnegative real edge weights `c : Sym2 V → ℝ`
(Definition 2.2). -/
@[ext]
structure WeightedGraph (V : Type*) where
  /-- The underlying undirected simple graph. -/
  graph : SimpleGraph V
  /-- The edge weight function. -/
  weight : Sym2 V → ℝ
  /-- Edge weights are nonnegative on edges of `graph`. -/
  weight_nonneg : ∀ e ∈ graph.edgeSet, 0 ≤ weight e

/-- The bottleneck cost of a subgraph/matching `M` in a weighted graph `𝒢` (Definition 2.2):
`max ({0} ∪ {c(e) | e ∈ M})`. On a finite graph with nonempty edge set this equals
`max {c(e) | e ∈ M}` since edge weights are nonnegative. -/
noncomputable def bottleneckCost {V : Type*} (𝒢 : WeightedGraph V)
    (M : 𝒢.graph.Subgraph) : ℝ :=
  sSup (insert 0 (𝒢.weight '' M.edgeSet))

/-- The bottleneck cost of any subgraph of a finite weighted graph is nonnegative. -/
theorem bottleneckCost_nonneg {V : Type*} [Finite V] (𝒢 : WeightedGraph V)
    (M : 𝒢.graph.Subgraph) : 0 ≤ bottleneckCost 𝒢 M := by
  have hfin : (insert (0 : ℝ) (𝒢.weight '' M.edgeSet)).Finite :=
    Set.Finite.insert 0 ((Set.toFinite M.edgeSet).image _)
  exact le_csSup hfin.bddAbove (Set.mem_insert 0 _)

/-- For a finite weighted graph, `bottleneckCost 𝒢 M ≤ λ` iff `0 ≤ λ` and every edge of `M`
has weight at most `λ`. -/
theorem bottleneckCost_le_iff {V : Type*} [Finite V] {𝒢 : WeightedGraph V}
    {M : 𝒢.graph.Subgraph} {lam : ℝ} :
    bottleneckCost 𝒢 M ≤ lam ↔ 0 ≤ lam ∧ ∀ e ∈ M.edgeSet, 𝒢.weight e ≤ lam := by
  have hne : (insert (0 : ℝ) (𝒢.weight '' M.edgeSet)).Nonempty := ⟨0, Set.mem_insert 0 _⟩
  rw [bottleneckCost, csSup_le_iff
    ((Set.Finite.insert 0 ((Set.toFinite M.edgeSet).image _)).bddAbove) hne]
  constructor
  · intro h
    refine ⟨h 0 (Set.mem_insert 0 _), fun e he => ?_⟩
    exact h (𝒢.weight e) (Set.mem_insert_of_mem 0 ⟨e, he, rfl⟩)
  · rintro ⟨h0, he⟩ x (rfl | ⟨e, hmem, rfl⟩)
    · exact h0
    · exact he e hmem

/-- Every edge of `M` has weight at most `bottleneckCost 𝒢 M`. -/
theorem weight_le_bottleneckCost {V : Type*} [Finite V] {𝒢 : WeightedGraph V}
    {M : 𝒢.graph.Subgraph} {e : Sym2 V} (he : e ∈ M.edgeSet) :
    𝒢.weight e ≤ bottleneckCost 𝒢 M :=
  (bottleneckCost_le_iff.mp le_rfl).2 e he

/-- If `M` has at least one edge in a finite weighted graph `𝒢`, then `bottleneckCost 𝒢 M` is
attained by some edge `e ∈ M.edgeSet`. -/
theorem exists_edge_weight_eq_bottleneckCost {V : Type*} [Finite V] {𝒢 : WeightedGraph V}
    {M : 𝒢.graph.Subgraph} (hne : M.edgeSet.Nonempty) :
    ∃ e ∈ M.edgeSet, 𝒢.weight e = bottleneckCost 𝒢 M := by
  have hfin : (𝒢.weight '' M.edgeSet).Finite := (Set.toFinite M.edgeSet).image _
  obtain ⟨w, ⟨e, he, rfl⟩, hmax⟩ := Set.Finite.exists_maximalFor id _ hfin (hne.image _)
  refine ⟨e, he, le_antisymm (weight_le_bottleneckCost he) ?_⟩
  rw [bottleneckCost_le_iff]
  refine ⟨𝒢.weight_nonneg e (M.edgeSet_subset he), fun e' he' => ?_⟩
  by_contra hlt
  push Not at hlt
  have := hmax ⟨e', he', rfl⟩ (le_of_lt hlt)
  dsimp only [id_eq] at this
  linarith

/-- An edge `e` is a bottleneck edge of a matching `M` in `𝒢` if `e ∈ M.edgeSet` and its weight
equals `bottleneckCost 𝒢 M` (Definition 2.2). -/
def IsBottleneckEdge {V : Type*} (𝒢 : WeightedGraph V) (M : 𝒢.graph.Subgraph)
    (e : Sym2 V) : Prop :=
  e ∈ M.edgeSet ∧ 𝒢.weight e = bottleneckCost 𝒢 M

theorem isBottleneckEdge_iff {V : Type*} {𝒢 : WeightedGraph V} {M : 𝒢.graph.Subgraph}
    {e : Sym2 V} :
    IsBottleneckEdge 𝒢 M e ↔ e ∈ M.edgeSet ∧ 𝒢.weight e = bottleneckCost 𝒢 M :=
  Iff.rfl

/-- A perfect matching `M` of `𝒢` is optimal (min-cost) if its bottleneck cost is minimal among
all perfect matchings of `𝒢` (Definition 2.2). -/
def IsOptimalMatching {V : Type*} (𝒢 : WeightedGraph V) (M : 𝒢.graph.Subgraph) : Prop :=
  M.IsPerfectMatching ∧
    ∀ M' : 𝒢.graph.Subgraph, M'.IsPerfectMatching → bottleneckCost 𝒢 M ≤ bottleneckCost 𝒢 M'

theorem isOptimalMatching_iff {V : Type*} {𝒢 : WeightedGraph V} {M : 𝒢.graph.Subgraph} :
    IsOptimalMatching 𝒢 M ↔
      M.IsPerfectMatching ∧
        ∀ M' : 𝒢.graph.Subgraph, M'.IsPerfectMatching →
          bottleneckCost 𝒢 M ≤ bottleneckCost 𝒢 M' :=
  Iff.rfl

/-- The threshold subgraph `G_λ = (V, {e ∈ E | c(e) ≤ λ})` of a weighted graph `𝒢`
(Section 2.1, L245). -/
def thresholdGraph {V : Type*} (𝒢 : WeightedGraph V) (lam : ℝ) : SimpleGraph V where
  Adj u v := 𝒢.graph.Adj u v ∧ 𝒢.weight s(u, v) ≤ lam
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => 𝒢.graph.loopless.irrefl _ h.1⟩

@[simp]
theorem thresholdGraph_adj {V : Type*} {𝒢 : WeightedGraph V} {lam : ℝ} {u v : V} :
    (thresholdGraph 𝒢 lam).Adj u v ↔ 𝒢.graph.Adj u v ∧ 𝒢.weight s(u, v) ≤ lam :=
  Iff.rfl

theorem thresholdGraph_le {V : Type*} (𝒢 : WeightedGraph V) (lam : ℝ) :
    thresholdGraph 𝒢 lam ≤ 𝒢.graph :=
  fun _ _ h => h.1

theorem thresholdGraph_mono {V : Type*} (𝒢 : WeightedGraph V) {lam₁ lam₂ : ℝ}
    (h : lam₁ ≤ lam₂) : thresholdGraph 𝒢 lam₁ ≤ thresholdGraph 𝒢 lam₂ :=
  fun _ _ huv => ⟨huv.1, huv.2.trans h⟩

theorem mem_edgeSet_thresholdGraph_iff {V : Type*} {𝒢 : WeightedGraph V} {lam : ℝ}
    {e : Sym2 V} :
    e ∈ (thresholdGraph 𝒢 lam).edgeSet ↔ e ∈ 𝒢.graph.edgeSet ∧ 𝒢.weight e ≤ lam := by
  induction e using Sym2.ind with
  | _ u v => rfl

/-- A subgraph `M` of `G` with `bottleneckCost 𝒢 M ≤ λ` restricts to a perfect matching of
`G_λ`, and conversely every perfect matching of `G_λ` yields a perfect matching of `G` with
bottleneck cost at most `λ` (when `0 ≤ λ`). -/
theorem exists_perfectMatching_thresholdGraph_iff {V : Type*} [Finite V] {𝒢 : WeightedGraph V}
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (∃ M : (thresholdGraph 𝒢 lam).Subgraph, M.IsPerfectMatching) ↔
      ∃ M : 𝒢.graph.Subgraph, M.IsPerfectMatching ∧ bottleneckCost 𝒢 M ≤ lam := by
  constructor
  · rintro ⟨M, hM⟩
    let M' : 𝒢.graph.Subgraph :=
      { verts := M.verts
        Adj := M.Adj
        adj_sub := fun h => (M.adj_sub h).1
        edge_vert := fun h => M.edge_vert h
        symm := M.symm }
    refine ⟨M', hM, bottleneckCost_le_iff.mpr ⟨hlam, fun e he => ?_⟩⟩
    induction e using Sym2.ind with
    | _ u v => exact (M.adj_sub he).2
  · rintro ⟨M, hM, hcost⟩
    have hedge := (bottleneckCost_le_iff.mp hcost).2
    let M' : (thresholdGraph 𝒢 lam).Subgraph :=
      { verts := M.verts
        Adj := M.Adj
        adj_sub := fun h => ⟨M.adj_sub h, hedge _ h⟩
        edge_vert := fun h => M.edge_vert h
        symm := M.symm }
    exact ⟨M', hM⟩

/-- The **optimal bottleneck cost** `d_B(G)` (Definition 2.5): the infimum (minimum for finite
graphs admitting a perfect matching) of all `λ ≥ 0` such that `G_λ` has a perfect matching. -/
noncomputable def optimalBottleneckCost {V : Type*} (𝒢 : WeightedGraph V) : ℝ :=
  sInf {lam : ℝ | 0 ≤ lam ∧ ∃ M : (thresholdGraph 𝒢 lam).Subgraph, M.IsPerfectMatching}

/-- Every finite weighted graph admitting a perfect matching has an optimal perfect matching,
whose bottleneck cost equals `optimalBottleneckCost 𝒢`. -/
theorem exists_isOptimalMatching {V : Type*} [Finite V] {𝒢 : WeightedGraph V}
    (hex : ∃ M : 𝒢.graph.Subgraph, M.IsPerfectMatching) :
    ∃ M : 𝒢.graph.Subgraph, IsOptimalMatching 𝒢 M := by
  classical
  have : Fintype 𝒢.graph.Subgraph := Fintype.ofFinite _
  let S : Set 𝒢.graph.Subgraph := {M | M.IsPerfectMatching}
  have hS_fin : S.Finite := Set.toFinite S
  obtain ⟨M, hM, hmin⟩ := Set.Finite.exists_minimalFor (bottleneckCost 𝒢) S hS_fin hex
  refine ⟨M, hM, fun M' hM' => ?_⟩
  by_contra hlt
  push Not at hlt
  have := hmin hM' (le_of_lt hlt)
  linarith

/-- For a finite weighted graph admitting a perfect matching, `optimalBottleneckCost 𝒢` equals
the bottleneck cost of any optimal perfect matching `M`. -/
theorem optimalBottleneckCost_eq_of_isOptimalMatching {V : Type*} [Finite V]
    {𝒢 : WeightedGraph V} {M : 𝒢.graph.Subgraph} (hM : IsOptimalMatching 𝒢 M) :
    optimalBottleneckCost 𝒢 = bottleneckCost 𝒢 M := by
  let S : Set ℝ := {lam : ℝ | 0 ≤ lam ∧ ∃ N : (thresholdGraph 𝒢 lam).Subgraph, N.IsPerfectMatching}
  have hmem : bottleneckCost 𝒢 M ∈ S := by
    refine ⟨bottleneckCost_nonneg 𝒢 M, ?_⟩
    exact (exists_perfectMatching_thresholdGraph_iff (bottleneckCost_nonneg 𝒢 M)).mpr
      ⟨M, hM.1, le_rfl⟩
  have hlb : ∀ lam ∈ S, bottleneckCost 𝒢 M ≤ lam := by
    rintro lam ⟨hlam, hN⟩
    obtain ⟨M', hM', hcost⟩ := (exists_perfectMatching_thresholdGraph_iff hlam).mp hN
    exact (hM.2 M' hM').trans hcost
  exact le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

/-- For a finite weighted graph admitting a perfect matching, `optimalBottleneckCost 𝒢 ≤ λ` iff
`0 ≤ λ` and `G_λ` has a perfect matching. -/
theorem optimalBottleneckCost_le_iff {V : Type*} [Finite V] {𝒢 : WeightedGraph V} {lam : ℝ}
    (hex : ∃ M : 𝒢.graph.Subgraph, M.IsPerfectMatching) :
    optimalBottleneckCost 𝒢 ≤ lam ↔
      0 ≤ lam ∧ ∃ M : (thresholdGraph 𝒢 lam).Subgraph, M.IsPerfectMatching := by
  obtain ⟨M₀, hM₀⟩ := exists_isOptimalMatching hex
  rw [optimalBottleneckCost_eq_of_isOptimalMatching hM₀]
  constructor
  · intro hle
    have h0 : 0 ≤ lam := (bottleneckCost_nonneg 𝒢 M₀).trans hle
    exact ⟨h0, (exists_perfectMatching_thresholdGraph_iff h0).mpr ⟨M₀, hM₀.1, hle⟩⟩
  · rintro ⟨h0, hM⟩
    obtain ⟨M', hM', hcost⟩ := (exists_perfectMatching_thresholdGraph_iff h0).mp hM
    exact (hM₀.2 M' hM').trans hcost

/-- On a finite weighted graph with a perfect matching, `G_{d_B(G)}` admits a perfect matching. -/
theorem exists_perfectMatching_thresholdGraph_optimal {V : Type*} [Finite V]
    {𝒢 : WeightedGraph V} (hex : ∃ M : 𝒢.graph.Subgraph, M.IsPerfectMatching) :
    ∃ M : (thresholdGraph 𝒢 (optimalBottleneckCost 𝒢)).Subgraph, M.IsPerfectMatching :=
  ((optimalBottleneckCost_le_iff hex).mp le_rfl).2

/-- On a finite weighted graph with a perfect matching, `0 ≤ optimalBottleneckCost 𝒢`. -/
theorem optimalBottleneckCost_nonneg {V : Type*} [Finite V] {𝒢 : WeightedGraph V}
    (hex : ∃ M : 𝒢.graph.Subgraph, M.IsPerfectMatching) :
    0 ≤ optimalBottleneckCost 𝒢 :=
  ((optimalBottleneckCost_le_iff hex).mp le_rfl).1

/-- For any `λ < optimalBottleneckCost 𝒢`, the threshold graph `G_λ` has no perfect matching. -/
theorem not_exists_perfectMatching_of_lt_optimalBottleneckCost {V : Type*} [Finite V]
    {𝒢 : WeightedGraph V} {lam : ℝ} (hex : ∃ M : 𝒢.graph.Subgraph, M.IsPerfectMatching)
    (hlam : 0 ≤ lam) (hlt : lam < optimalBottleneckCost 𝒢) :
    ¬∃ M : (thresholdGraph 𝒢 lam).Subgraph, M.IsPerfectMatching := by
  intro h
  have := (optimalBottleneckCost_le_iff hex).mpr ⟨hlam, h⟩
  linarith

/-! ## Persistence Diagrams, Bottleneck Distance, and Reduction Lemma -/

/-- The `L_∞` distance between two points in `ℝ × ℝ`. -/
def linfDist (p q : ℝ × ℝ) : ℝ :=
  max |p.1 - q.1| |p.2 - q.2|

theorem linfDist_nonneg (p q : ℝ × ℝ) : 0 ≤ linfDist p q :=
  le_max_of_le_left (abs_nonneg _)

theorem linfDist_self (p : ℝ × ℝ) : linfDist p p = 0 := by
  simp [linfDist]

theorem linfDist_comm (p q : ℝ × ℝ) : linfDist p q = linfDist q p := by
  simp [linfDist, abs_sub_comm]

theorem linfDist_le_iff {p q : ℝ × ℝ} {r : ℝ} :
    linfDist p q ≤ r ↔ |p.1 - q.1| ≤ r ∧ |p.2 - q.2| ≤ r :=
  max_le_iff

theorem linfDist_lt_iff {p q : ℝ × ℝ} {r : ℝ} :
    linfDist p q < r ↔ |p.1 - q.1| < r ∧ |p.2 - q.2| < r :=
  max_lt_iff

theorem linfDist_eq_zero_iff {p q : ℝ × ℝ} : linfDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hle := linfDist_le_iff.mp (le_of_eq h)
    have h1 : |p.1 - q.1| = 0 := le_antisymm hle.1 (abs_nonneg _)
    have h2 : |p.2 - q.2| = 0 := le_antisymm hle.2 (abs_nonneg _)
    exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp h1)) (sub_eq_zero.mp (abs_eq_zero.mp h2))
  · rintro rfl; exact linfDist_self p

theorem linfDist_triangle (p q r : ℝ × ℝ) :
    linfDist p r ≤ linfDist p q + linfDist q r := by
  unfold linfDist
  refine max_le ?_ ?_
  · calc
      |p.1 - r.1| ≤ |p.1 - q.1| + |q.1 - r.1| := abs_sub_le p.1 q.1 r.1
      _ ≤ max |p.1 - q.1| |p.2 - q.2| + max |q.1 - r.1| |q.2 - r.2| :=
        add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc
      |p.2 - r.2| ≤ |p.2 - q.2| + |q.2 - r.2| := abs_sub_le p.2 q.2 r.2
      _ ≤ max |p.1 - q.1| |p.2 - q.2| + max |q.1 - r.1| |q.2 - r.2| :=
        add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Orthogonal projection of a point `z = (z₁, z₂) ∈ ℝ²` onto the diagonal `Δ = {(t, t)}`
(Section 2.1, L281). -/
noncomputable def diagProj (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.1 + z.2) / 2, (z.1 + z.2) / 2)

/-- The `L_∞` distance from `z = (z₁, z₂)` to the diagonal `Δ`, equal to `|z₂ - z₁| / 2`. -/
noncomputable def diagDist (z : ℝ × ℝ) : ℝ :=
  |z.2 - z.1| / 2

theorem diagDist_nonneg (z : ℝ × ℝ) : 0 ≤ diagDist z :=
  div_nonneg (abs_nonneg _) (by norm_num)

theorem diagDist_eq_zero_iff (z : ℝ × ℝ) : diagDist z = 0 ↔ z.1 = z.2 := by
  unfold diagDist
  constructor
  · intro h
    have habs : |z.2 - z.1| = 0 := by linarith
    exact (sub_eq_zero.mp (abs_eq_zero.mp habs)).symm
  · intro h
    rw [h, sub_self, abs_zero, zero_div]

/-- The `L_∞` distance from `z` to its diagonal projection `diagProj z` equals `diagDist z`. -/
theorem linfDist_diagProj (z : ℝ × ℝ) : linfDist z (diagProj z) = diagDist z := by
  unfold linfDist diagProj diagDist
  have h1 : z.1 - (z.1 + z.2) / 2 = -(z.2 - z.1) / 2 := by ring
  have h2 : z.2 - (z.1 + z.2) / 2 = (z.2 - z.1) / 2 := by ring
  rw [h1, h2, neg_div, abs_neg, max_self, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The orthogonal projection `diagProj z` minimizes `L_∞` distance from `z` to any point
`(t, t)` on the diagonal `Δ`. -/
theorem diagDist_le_linfDist_diag (z : ℝ × ℝ) (t : ℝ) :
    diagDist z ≤ linfDist z (t, t) := by
  unfold diagDist linfDist
  have htri : |z.2 - z.1| ≤ |z.1 - t| + |z.2 - t| := by
    have heq : z.2 - z.1 = (z.2 - t) - (z.1 - t) := by ring
    rw [heq]
    calc
      |(z.2 - t) - (z.1 - t)| ≤ |z.2 - t| + |z.1 - t| := abs_sub _ _
      _ = |z.1 - t| + |z.2 - t| := add_comm _ _
  have h1 : |z.1 - t| ≤ max |z.1 - t| |z.2 - t| := le_max_left _ _
  have h2 : |z.2 - t| ≤ max |z.1 - t| |z.2 - t| := le_max_right _ _
  linarith

theorem diagDist_le_linfDist_add_diagDist (p q : ℝ × ℝ) :
    diagDist p ≤ linfDist p q + diagDist q := by
  calc
    diagDist p ≤ linfDist p (diagProj q) := diagDist_le_linfDist_diag p ((q.1 + q.2) / 2)
    _ ≤ linfDist p q + linfDist q (diagProj q) := linfDist_triangle p q (diagProj q)
    _ = linfDist p q + diagDist q := by rw [linfDist_diagProj]

/-- A finite persistence diagram (Section 2.1, L258): a finite list of points `(b, d) ∈ ℝ × ℝ`
with `b ≤ d`. Storing points as a list preserves multiplicities and indexes them via `Fin`. -/
@[ext]
structure PersistenceDiagram where
  /-- The finite list of points `(b_i, d_i)` in the persistence diagram. -/
  points : List (ℝ × ℝ)
  /-- Every point satisfies `b_i ≤ d_i`. -/
  birth_le_death : ∀ p ∈ points, p.1 ≤ p.2

/-- A partial matching `η : X ⇌ Y` between finite index sets `ιX` and `ιY` (Section 2.1, L262),
represented as a partial bijection `toFun : ιX → Option ιY` that is injective on matched points. -/
@[ext]
structure PartialMatching (ιX ιY : Type*) where
  /-- Maps each matched `i ∈ ιX` to `some j` and each unmatched `i` to `none`. -/
  toFun : ιX → Option ιY
  /-- Distinct matched points of `ιX` map to distinct points of `ιY`. -/
  inj : ∀ {i₁ i₂ j}, toFun i₁ = some j → toFun i₂ = some j → i₁ = i₂

/-- The empty partial matching (leaving all points unmatched). -/
def PartialMatching.empty (ιX ιY : Type*) : PartialMatching ιX ιY where
  toFun := fun _ => none
  inj := by intro _ _ _ h; cases h

/-- A partial matching `η` has cost at most `ε` (`0 ≤ ε`) if every matched pair `(i, j)` has
`‖X i - Y j‖_∞ ≤ ε` and every unmatched point `i` or `j` has `diagDist ≤ ε` (Section 2.1, L264). -/
def PartialMatching.HasCostLe {ιX ιY : Type*} (X : ιX → ℝ × ℝ) (Y : ιY → ℝ × ℝ)
    (η : PartialMatching ιX ιY) (ε : ℝ) : Prop :=
  0 ≤ ε ∧
  (∀ i j, η.toFun i = some j → linfDist (X i) (Y j) ≤ ε) ∧
  (∀ i, η.toFun i = none → diagDist (X i) ≤ ε) ∧
  (∀ j, (∀ i, η.toFun i ≠ some j) → diagDist (Y j) ≤ ε)

/-- Constructor lemma for `PartialMatching.HasCostLe`. -/
theorem PartialMatching.hasCostLe_of {ιX ιY : Type*} {X : ιX → ℝ × ℝ} {Y : ιY → ℝ × ℝ}
    {η : PartialMatching ιX ιY} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hmatch : ∀ i j, η.toFun i = some j → linfDist (X i) (Y j) ≤ ε)
    (hleft : ∀ i, η.toFun i = none → diagDist (X i) ≤ ε)
    (hright : ∀ j, (∀ i, η.toFun i ≠ some j) → diagDist (Y j) ≤ ε) :
    η.HasCostLe X Y ε :=
  ⟨hε, hmatch, hleft, hright⟩

theorem PartialMatching.hasCostLe_nonneg {ιX ιY : Type*} {X : ιX → ℝ × ℝ} {Y : ιY → ℝ × ℝ}
    {η : PartialMatching ιX ιY} {ε : ℝ} (h : η.HasCostLe X Y ε) : 0 ≤ ε :=
  h.1

theorem PartialMatching.hasCostLe_matched {ιX ιY : Type*} {X : ιX → ℝ × ℝ} {Y : ιY → ℝ × ℝ}
    {η : PartialMatching ιX ιY} {ε : ℝ} (h : η.HasCostLe X Y ε) {i j}
    (hij : η.toFun i = some j) : linfDist (X i) (Y j) ≤ ε :=
  h.2.1 i j hij

theorem PartialMatching.hasCostLe_unmatched_left {ιX ιY : Type*} {X : ιX → ℝ × ℝ}
    {Y : ιY → ℝ × ℝ} {η : PartialMatching ιX ιY} {ε : ℝ} (h : η.HasCostLe X Y ε) {i}
    (hi : η.toFun i = none) : diagDist (X i) ≤ ε :=
  h.2.2.1 i hi

theorem PartialMatching.hasCostLe_unmatched_right {ιX ιY : Type*} {X : ιX → ℝ × ℝ}
    {Y : ιY → ℝ × ℝ} {η : PartialMatching ιX ιY} {ε : ℝ} (h : η.HasCostLe X Y ε) {j}
    (hj : ∀ i, η.toFun i ≠ some j) : diagDist (Y j) ≤ ε :=
  h.2.2.2 j hj

/-- The exact bottleneck cost `c(η)` of a partial matching `η : X ⇌ Y` (Section 2.1, L264). -/
noncomputable def PartialMatching.cost {ιX ιY : Type*} (X : ιX → ℝ × ℝ) (Y : ιY → ℝ × ℝ)
    (η : PartialMatching ιX ιY) : ℝ :=
  sInf {ε : ℝ | η.HasCostLe X Y ε}

/-- On finite index types, `η.HasCostLe X Y ε` holds for sufficiently large `ε`, and `η.cost`
attains the minimum cost. -/
theorem PartialMatching.hasCostLe_cost {ιX ιY : Type*} [Finite ιX] [Finite ιY]
    (X : ιX → ℝ × ℝ) (Y : ιY → ℝ × ℝ) (η : PartialMatching ιX ιY) :
    η.HasCostLe X Y (η.cost X Y) := by
  classical
  have := Fintype.ofFinite ιX
  have := Fintype.ofFinite ιY
  let S : Set ℝ :=
    insert 0
      (({w | ∃ i j, η.toFun i = some j ∧ w = linfDist (X i) (Y j)}) ∪
       ({w | ∃ i, η.toFun i = none ∧ w = diagDist (X i)}) ∪
       ({w | ∃ j, (∀ i, η.toFun i ≠ some j) ∧ w = diagDist (Y j)}))
  have hS_fin : S.Finite := by
    refine Set.Finite.insert 0 (Set.Finite.union (Set.Finite.union ?_ ?_) ?_)
    · exact ((Set.toFinite (Set.univ : Set (ιX × ιY))).image
        (fun p : ιX × ιY => linfDist (X p.1) (Y p.2))).subset
        (by rintro w ⟨i, j, _, rfl⟩; exact ⟨(i, j), trivial, rfl⟩)
    · exact ((Set.toFinite (Set.univ : Set ιX)).image (fun i => diagDist (X i))).subset
        (by rintro w ⟨i, _, rfl⟩; exact ⟨i, trivial, rfl⟩)
    · exact ((Set.toFinite (Set.univ : Set ιY)).image (fun j => diagDist (Y j))).subset
        (by rintro w ⟨j, _, rfl⟩; exact ⟨j, trivial, rfl⟩)
  have hS_ne : S.Nonempty := ⟨0, Set.mem_insert 0 _⟩
  let M : ℝ := sSup S
  have hcost_eq : η.cost X Y = M := by
    have hM_mem : M ∈ {ε : ℝ | η.HasCostLe X Y ε} := by
      refine ⟨le_csSup hS_fin.bddAbove (Set.mem_insert 0 _), ?_, ?_, ?_⟩
      · intro i j hij
        exact le_csSup hS_fin.bddAbove (Set.mem_insert_of_mem 0
          (Or.inl (Or.inl ⟨i, j, hij, rfl⟩)))
      · intro i hi
        exact le_csSup hS_fin.bddAbove (Set.mem_insert_of_mem 0
          (Or.inl (Or.inr ⟨i, hi, rfl⟩)))
      · intro j hj
        exact le_csSup hS_fin.bddAbove (Set.mem_insert_of_mem 0
          (Or.inr ⟨j, hj, rfl⟩))
    have hM_lb : ∀ ε, η.HasCostLe X Y ε → M ≤ ε := by
      intro ε hε
      refine csSup_le hS_ne ?_
      rintro w (rfl | ((⟨i, j, hij, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩))
      · exact hε.1
      · exact hε.2.1 i j hij
      · exact hε.2.2.1 i hi
      · exact hε.2.2.2 j hj
    exact le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ hM_mem) (le_csInf ⟨M, hM_mem⟩ hM_lb)
  rw [hcost_eq]
  refine ⟨le_csSup hS_fin.bddAbove (Set.mem_insert 0 _), ?_, ?_, ?_⟩
  · intro i j hij
    exact le_csSup hS_fin.bddAbove (Set.mem_insert_of_mem 0 (Or.inl (Or.inl ⟨i, j, hij, rfl⟩)))
  · intro i hi
    exact le_csSup hS_fin.bddAbove (Set.mem_insert_of_mem 0 (Or.inl (Or.inr ⟨i, hi, rfl⟩)))
  · intro j hj
    exact le_csSup hS_fin.bddAbove (Set.mem_insert_of_mem 0 (Or.inr ⟨j, hj, rfl⟩))

theorem PartialMatching.cost_le_iff {ιX ιY : Type*} [Finite ιX] [Finite ιY]
    {X : ιX → ℝ × ℝ} {Y : ιY → ℝ × ℝ} {η : PartialMatching ιX ιY} {ε : ℝ} :
    η.cost X Y ≤ ε ↔ η.HasCostLe X Y ε := by
  constructor
  · intro hle
    have hc := η.hasCostLe_cost X Y
    exact ⟨hc.1.trans hle,
      fun i j hij => (hc.2.1 i j hij).trans hle,
      fun i hi => (hc.2.2.1 i hi).trans hle,
      fun j hj => (hc.2.2.2 j hj).trans hle⟩
  · intro h
    exact csInf_le ⟨0, fun _ hε => hε.1⟩ h

/-- The **bottleneck distance** `d_B(X, Y)` between two finite indexed point families in `ℝ²`
(Section 2.1, L275): `inf_{η : X ⇌ Y} c(η)`. -/
noncomputable def indexedBottleneckDist {ιX ιY : Type*} (X : ιX → ℝ × ℝ) (Y : ιY → ℝ × ℝ) : ℝ :=
  sInf {ε : ℝ | ∃ η : PartialMatching ιX ιY, η.HasCostLe X Y ε}

/-- The bottleneck distance between two finite lists of points in `ℝ²`. -/
noncomputable def listBottleneckDist (X Y : List (ℝ × ℝ)) : ℝ :=
  indexedBottleneckDist (fun i : Fin X.length => X[i]) (fun j : Fin Y.length => Y[j])

/-- The bottleneck distance `d_B(X, Y)` between two persistence diagrams (Section 2.1, L275). -/
noncomputable def bottleneckDist (X Y : PersistenceDiagram) : ℝ :=
  listBottleneckDist X.points Y.points

/-- On finite index sets, the bottleneck distance is attained by an optimal partial matching. -/
theorem exists_optimal_partialMatching {ιX ιY : Type*} [Finite ιX] [Finite ιY]
    (X : ιX → ℝ × ℝ) (Y : ιY → ℝ × ℝ) :
    ∃ η : PartialMatching ιX ιY, η.HasCostLe X Y (indexedBottleneckDist X Y) := by
  classical
  have := Fintype.ofFinite ιX
  have := Fintype.ofFinite ιY
  have hfin_pm : Finite (PartialMatching ιX ιY) :=
    Finite.of_injective (fun η : PartialMatching ιX ιY => η.toFun)
      (fun _ _ h => PartialMatching.ext h)
  have hfin : (Set.univ : Set (PartialMatching ιX ιY)).Finite := Set.toFinite _
  obtain ⟨η₀, _, hmin⟩ := Set.Finite.exists_minimalFor (fun η => PartialMatching.cost X Y η)
    Set.univ hfin ⟨PartialMatching.empty ιX ιY, trivial⟩
  have hle : indexedBottleneckDist X Y = η₀.cost X Y := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, fun _ ⟨_, h⟩ => h.1⟩ ⟨η₀, η₀.hasCostLe_cost X Y⟩
    · refine le_csInf ⟨η₀.cost X Y, η₀, η₀.hasCostLe_cost X Y⟩ ?_
      rintro ε ⟨η, hη⟩
      have h1 : η.cost X Y ≤ ε := (PartialMatching.cost_le_iff).mpr hη
      have h2 : η₀.cost X Y ≤ η.cost X Y := by
        by_contra hlt
        push Not at hlt
        have := hmin (j := η) trivial (le_of_lt hlt)
        linarith
      exact h2.trans h1
  rw [hle]
  exact ⟨η₀, η₀.hasCostLe_cost X Y⟩

theorem indexedBottleneckDist_le_iff {ιX ιY : Type*} [Finite ιX] [Finite ιY]
    {X : ιX → ℝ × ℝ} {Y : ιY → ℝ × ℝ} {ε : ℝ} :
    indexedBottleneckDist X Y ≤ ε ↔ ∃ η : PartialMatching ιX ιY, η.HasCostLe X Y ε := by
  constructor
  · intro hle
    obtain ⟨η, hη⟩ := exists_optimal_partialMatching X Y
    exact ⟨η, hη.1.trans hle,
      fun i j hij => (hη.2.1 i j hij).trans hle,
      fun i hi => (hη.2.2.1 i hi).trans hle,
      fun j hj => (hη.2.2.2 j hj).trans hle⟩
  · rintro ⟨η, hη⟩
    exact csInf_le ⟨0, fun _ ⟨_, h⟩ => h.1⟩ ⟨η, hη⟩

theorem indexedBottleneckDist_nonneg {ιX ιY : Type*} [Finite ιX] [Finite ιY]
    (X : ιX → ℝ × ℝ) (Y : ιY → ℝ × ℝ) : 0 ≤ indexedBottleneckDist X Y :=
  let ⟨_, h⟩ := exists_optimal_partialMatching X Y; h.1

private theorem indexedBottleneckDist_le_swap {ιX ιY : Type*} [Finite ιX] [Finite ιY]
    (X : ιX → ℝ × ℝ) (Y : ιY → ℝ × ℝ) :
    indexedBottleneckDist X Y ≤ indexedBottleneckDist Y X := by
  classical
  obtain ⟨η, hη⟩ := exists_optimal_partialMatching Y X
  rw [indexedBottleneckDist_le_iff]
  let f : ιX → Option ιY := fun a =>
    if h : ∃ b, η.toFun b = some a then some h.choose else none
  have hf_inj : ∀ {a₁ a₂ b}, f a₁ = some b → f a₂ = some b → a₁ = a₂ := by
    intro a₁ a₂ b h1 h2
    dsimp [f] at h1 h2
    by_cases ex1 : ∃ b', η.toFun b' = some a₁
    · simp only [ex1, ↓reduceDIte] at h1
      by_cases ex2 : ∃ b', η.toFun b' = some a₂
      · simp only [ex2, ↓reduceDIte] at h2
        have hb1 : ex1.choose = b := Option.some.inj h1
        have hb2 : ex2.choose = b := Option.some.inj h2
        have h1' : η.toFun b = some a₁ := hb1 ▸ ex1.choose_spec
        have h2' : η.toFun b = some a₂ := hb2 ▸ ex2.choose_spec
        rw [h1'] at h2'
        exact Option.some.inj h2'
      · simp only [ex2, ↓reduceDIte] at h2; cases h2
    · simp only [ex1, ↓reduceDIte] at h1; cases h1
  refine ⟨⟨f, hf_inj⟩, hη.1, ?_, ?_, ?_⟩
  · intro a b hab
    dsimp [f] at hab
    by_cases ex : ∃ b', η.toFun b' = some a
    · simp only [ex, ↓reduceDIte] at hab
      have hb : ex.choose = b := Option.some.inj hab
      have hba : η.toFun b = some a := hb ▸ ex.choose_spec
      rw [linfDist_comm]
      exact hη.2.1 b a hba
    · simp only [ex, ↓reduceDIte] at hab; cases hab
  · intro a ha
    dsimp [f] at ha
    by_cases ex : ∃ b', η.toFun b' = some a
    · simp only [ex, ↓reduceDIte] at ha; cases ha
    · exact hη.2.2.2 a (fun b hb => ex ⟨b, hb⟩)
  · intro b hb
    cases h : η.toFun b with
    | none => exact hη.2.2.1 b h
    | some a =>
      exfalso
      have hex : ∃ b', η.toFun b' = some a := ⟨b, h⟩
      have heq : hex.choose = b := η.inj hex.choose_spec h
      have hfa : f a = some b := by
        dsimp [f]
        simp only [hex, ↓reduceDIte, heq]
      exact hb a hfa

/-- Symmetry of the bottleneck distance: `d_B(X, Y) = d_B(Y, X)`. -/
theorem indexedBottleneckDist_symm {ιX ιY : Type*} [Finite ιX] [Finite ιY]
    (X : ιX → ℝ × ℝ) (Y : ιY → ℝ × ℝ) :
    indexedBottleneckDist X Y = indexedBottleneckDist Y X :=
  le_antisymm (indexedBottleneckDist_le_swap X Y) (indexedBottleneckDist_le_swap Y X)

/-- Reflexivity of the bottleneck distance: `d_B(X, X) = 0`. -/
theorem indexedBottleneckDist_self {ι : Type*} [Finite ι] (X : ι → ℝ × ℝ) :
    indexedBottleneckDist X X = 0 := by
  refine le_antisymm ?_ (indexedBottleneckDist_nonneg X X)
  rw [indexedBottleneckDist_le_iff]
  refine ⟨⟨fun i => some i, fun h1 h2 => Option.some.inj (h1.trans h2.symm)⟩, le_rfl, ?_, ?_, ?_⟩
  · intro i j hij
    cases Option.some.inj hij
    simp [linfDist_self]
  · intro i hi; cases hi
  · intro j hj; exact absurd rfl (hj j)

/-- Triangle inequality for the bottleneck distance: `d_B(X, Z) ≤ d_B(X, Y) + d_B(Y, Z)`. -/
theorem indexedBottleneckDist_triangle {ιX ιY ιZ : Type*} [Finite ιX] [Finite ιY] [Finite ιZ]
    (X : ιX → ℝ × ℝ) (Y : ιY → ℝ × ℝ) (Z : ιZ → ℝ × ℝ) :
    indexedBottleneckDist X Z ≤ indexedBottleneckDist X Y + indexedBottleneckDist Y Z := by
  obtain ⟨η₁, h₁⟩ := exists_optimal_partialMatching X Y
  obtain ⟨η₂, h₂⟩ := exists_optimal_partialMatching Y Z
  rw [indexedBottleneckDist_le_iff]
  let f : ιX → Option ιZ := fun i => (η₁.toFun i).bind η₂.toFun
  have hf_inj : ∀ {i₁ i₂ k}, f i₁ = some k → f i₂ = some k → i₁ = i₂ := by
    intro i₁ i₂ k h1 h2
    cases hx1 : η₁.toFun i₁ with
    | none => simp [f, hx1] at h1
    | some j₁ =>
      cases hx2 : η₁.toFun i₂ with
      | none => simp [f, hx2] at h2
      | some j₂ =>
        have h1' : η₂.toFun j₁ = some k := by simpa [f, hx1] using h1
        have h2' : η₂.toFun j₂ = some k := by simpa [f, hx2] using h2
        have hj : j₁ = j₂ := η₂.inj h1' h2'
        exact η₁.inj hx1 (hj ▸ hx2)
  refine ⟨⟨f, hf_inj⟩, add_nonneg h₁.1 h₂.1, ?_, ?_, ?_⟩
  · intro i k hik
    cases hx : η₁.toFun i with
    | none => simp [f, hx] at hik
    | some j =>
      have hik' : η₂.toFun j = some k := by simpa [f, hx] using hik
      exact (linfDist_triangle (X i) (Y j) (Z k)).trans
        (add_le_add (h₁.2.1 i j hx) (h₂.2.1 j k hik'))
  · intro i hi
    cases hx : η₁.toFun i with
    | none => linarith [h₁.2.2.1 i hx, h₂.1]
    | some j =>
      have hi' : η₂.toFun j = none := by simpa [f, hx] using hi
      exact (diagDist_le_linfDist_add_diagDist (X i) (Y j)).trans
        (add_le_add (h₁.2.1 i j hx) (h₂.2.2.1 j hi'))
  · intro k hk
    by_cases ex : ∃ j, η₂.toFun j = some k
    · obtain ⟨j, hj⟩ := ex
      have hju : ∀ i, η₁.toFun i ≠ some j := by
        intro i hi
        have hfi : f i = some k := by simp [f, hi, hj]
        exact hk i hfi
      calc
        diagDist (Z k) ≤ linfDist (Z k) (Y j) + diagDist (Y j) :=
          diagDist_le_linfDist_add_diagDist (Z k) (Y j)
        _ = linfDist (Y j) (Z k) + diagDist (Y j) := by rw [linfDist_comm]
        _ ≤ indexedBottleneckDist Y Z + indexedBottleneckDist X Y :=
          add_le_add (h₂.2.1 j k hj) (h₁.2.2.2 j hju)
        _ = indexedBottleneckDist X Y + indexedBottleneckDist Y Z := add_comm _ _
    · push Not at ex
      linarith [h₂.2.2.2 k ex, h₁.1]

private theorem indexedBottleneckDist_congr_le {α α' β β' : Type*} [Finite α] [Finite α']
    [Finite β] [Finite β'] (eA : α ≃ α') (eB : β ≃ β')
    (A : α' → ℝ × ℝ) (B : β' → ℝ × ℝ) :
    indexedBottleneckDist (A ∘ eA) (B ∘ eB) ≤ indexedBottleneckDist A B := by
  obtain ⟨η, hη⟩ := exists_optimal_partialMatching A B
  rw [indexedBottleneckDist_le_iff]
  let f : α → Option β := fun a => (η.toFun (eA a)).map eB.symm
  have hf_inj : ∀ {a₁ a₂ b}, f a₁ = some b → f a₂ = some b → a₁ = a₂ := by
    intro a₁ a₂ b h1 h2
    cases hx1 : η.toFun (eA a₁) with
    | none => simp [f, hx1] at h1
    | some b₁ =>
      cases hx2 : η.toFun (eA a₂) with
      | none => simp [f, hx2] at h2
      | some b₂ =>
        have h1' : eB.symm b₁ = b := by simpa [f, hx1] using h1
        have h2' : eB.symm b₂ = b := by simpa [f, hx2] using h2
        have hb : b₁ = b₂ := eB.symm.injective (h1'.trans h2'.symm)
        exact eA.injective (η.inj hx1 (hb ▸ hx2))
  refine ⟨⟨f, hf_inj⟩, hη.1, ?_, ?_, ?_⟩
  · intro a b hab
    cases hx : η.toFun (eA a) with
    | none => simp [f, hx] at hab
    | some b' =>
      have hab' : eB.symm b' = b := by simpa [f, hx] using hab
      have hbb : eB b = b' := by rw [← hab', eB.apply_symm_apply]
      simpa [hbb] using hη.2.1 (eA a) b' hx
  · intro a ha
    cases hx : η.toFun (eA a) with
    | none => exact hη.2.2.1 (eA a) hx
    | some b' => simp [f, hx] at ha
  · intro b hb
    refine hη.2.2.2 (eB b) ?_
    intro a' ha'
    have : f (eA.symm a') = some b := by
      simp [f, eA.apply_symm_apply, ha']
    exact hb (eA.symm a') this

/-- Reindexing either family by an equivalence preserves `indexedBottleneckDist`. -/
theorem indexedBottleneckDist_congr {ιX ιX' ιY ιY' : Type*} [Finite ιX] [Finite ιX']
    [Finite ιY] [Finite ιY'] (eX : ιX ≃ ιX') (eY : ιY ≃ ιY')
    (X : ιX' → ℝ × ℝ) (Y : ιY' → ℝ × ℝ) :
    indexedBottleneckDist (X ∘ eX) (Y ∘ eY) = indexedBottleneckDist X Y := by
  refine le_antisymm (indexedBottleneckDist_congr_le eX eY X Y) ?_
  have h := indexedBottleneckDist_congr_le eX.symm eY.symm (X ∘ eX) (Y ∘ eY)
  have h1 : (X ∘ eX) ∘ eX.symm = X := by ext a <;> simp
  have h2 : (Y ∘ eY) ∘ eY.symm = Y := by ext b <;> simp
  rwa [h1, h2] at h

/-- Adding a diagonal point `(t, t)` to a family does not change `indexedBottleneckDist`. -/
theorem indexedBottleneckDist_option_diag {ιX ιY : Type*} [Finite ιX] [Finite ιY]
    (X : ιX → ℝ × ℝ) (Y : ιY → ℝ × ℝ) (t : ℝ) :
    indexedBottleneckDist (fun o : Option ιX => Option.elim o (t, t) X) Y =
      indexedBottleneckDist X Y := by
  refine le_antisymm ?_ ?_
  · obtain ⟨η, hη⟩ := exists_optimal_partialMatching X Y
    rw [indexedBottleneckDist_le_iff]
    let f : Option ιX → Option ιY := fun o => o.bind η.toFun
    have hf_inj : ∀ {o₁ o₂ j}, f o₁ = some j → f o₂ = some j → o₁ = o₂ := by
      intro o₁ o₂ j h1 h2
      cases o₁ with
      | none => simp [f] at h1
      | some i₁ =>
        cases o₂ with
        | none => simp [f] at h2
        | some i₂ =>
          have h1' : η.toFun i₁ = some j := h1
          have h2' : η.toFun i₂ = some j := h2
          exact congrArg some (η.inj h1' h2')
    refine ⟨⟨f, hf_inj⟩, hη.1, ?_, ?_, ?_⟩
    · intro o j hoj
      cases o with
      | none => simp [f] at hoj
      | some i => exact hη.2.1 i j hoj
    · intro o ho
      cases o with
      | none => simp [diagDist, hη.1]
      | some i => exact hη.2.2.1 i ho
    · intro j hj
      exact hη.2.2.2 j (fun i hi => hj (some i) hi)
  · obtain ⟨η, hη⟩ := exists_optimal_partialMatching
      (fun o : Option ιX => Option.elim o (t, t) X) Y
    rw [indexedBottleneckDist_le_iff]
    let f : ιX → Option ιY := fun i => η.toFun (some i)
    have hf_inj : ∀ {i₁ i₂ j}, f i₁ = some j → f i₂ = some j → i₁ = i₂ :=
      fun h1 h2 => Option.some.inj (η.inj h1 h2)
    refine ⟨⟨f, hf_inj⟩, hη.1, ?_, ?_, ?_⟩
    · intro i j hij
      exact hη.2.1 (some i) j hij
    · intro i hi
      exact hη.2.2.1 (some i) hi
    · intro j hj
      by_cases h0 : η.toFun none = some j
      · have hd := hη.2.1 none j h0
        have hle := diagDist_le_linfDist_diag (Y j) t
        rw [linfDist_comm] at hle
        exact hle.trans hd
      · refine hη.2.2.2 j ?_
        intro o ho
        cases o with
        | none => exact h0 ho
        | some i => exact hj i ho

/-- `listBottleneckDist` is invariant under permutations of either list. -/
theorem listBottleneckDist_perm {X₁ X₂ Y₁ Y₂ : List (ℝ × ℝ)}
    (hX : X₁.Perm X₂) (hY : Y₁.Perm Y₂) :
    listBottleneckDist X₁ Y₁ = listBottleneckDist X₂ Y₂ := by
  have hex : ∀ {A B : List (ℝ × ℝ)}, A.Perm B →
      ∃ e : Fin A.length ≃ Fin B.length, ∀ i, B[e i] = A[i] := by
    intro A B h
    induction h with
    | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
    | cons x _ ih =>
      obtain ⟨e, he⟩ := ih
      let e' : Fin (_ + 1) ≃ Fin (_ + 1) :=
        finSuccEquiv _ |>.trans ((Equiv.optionCongr e).trans (finSuccEquiv _).symm)
      refine ⟨e', ?_⟩
      intro i
      cases i using Fin.cases with
      | zero => simp [e']
      | succ j => simpa [e'] using he j
    | swap x y l =>
      let e : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
        Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩
      refine ⟨e, ?_⟩
      intro i
      rcases i with ⟨k, hk⟩
      match k with
      | 0 => simp [e]
      | 1 => simp [e]
      | k + 2 =>
        have hne0 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ ⟨0, by simp⟩ := by
          intro h; cases h
        have hne1 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ ⟨1, by simp⟩ := by
          intro h; cases h
        have hsw : e ⟨k + 2, hk⟩ = ⟨k + 2, hk⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hne1
        simp only [hsw]
        rfl
    | trans _ _ ih₁ ih₂ =>
      obtain ⟨e₁, h₁⟩ := ih₁
      obtain ⟨e₂, h₂⟩ := ih₂
      exact ⟨e₁.trans e₂, fun i => (h₂ (e₁ i)).trans (h₁ i)⟩
  obtain ⟨eX, heX⟩ := hex hX
  obtain ⟨eY, heY⟩ := hex hY
  unfold listBottleneckDist
  have h1 : (fun i : Fin X₁.length => X₁[i]) = (fun j : Fin X₂.length => X₂[j]) ∘ eX :=
    funext fun i => (heX i).symm
  have h2 : (fun i : Fin Y₁.length => Y₁[i]) = (fun j : Fin Y₂.length => Y₂[j]) ∘ eY :=
    funext fun i => (heY i).symm
  rw [h1, h2]
  exact indexedBottleneckDist_congr eX eY _ _

/-- Adding a diagonal point `(t, t)` to the left list preserves `listBottleneckDist`. -/
theorem listBottleneckDist_cons_diag_left (X Y : List (ℝ × ℝ)) (t : ℝ) :
    listBottleneckDist ((t, t) :: X) Y = listBottleneckDist X Y := by
  unfold listBottleneckDist
  let e : Option (Fin X.length) ≃ Fin ((t, t) :: X).length :=
    (finSuccEquiv X.length).symm
  have he : (fun i : Fin ((t, t) :: X).length => ((t, t) :: X)[i]) ∘ e =
      (fun o : Option (Fin X.length) => Option.elim o (t, t) (fun i : Fin X.length => X[i])) := by
    funext o
    cases o <;> simp [e]
  rw [← indexedBottleneckDist_congr e (Equiv.refl _)
    (fun i : Fin ((t, t) :: X).length => ((t, t) :: X)[i])
    (fun j : Fin Y.length => Y[j]), he]
  exact indexedBottleneckDist_option_diag _ _ t

/-- Prepending a list of diagonal points preserves `listBottleneckDist`. -/
theorem listBottleneckDist_append_diag_left {D : List (ℝ × ℝ)} (hD : ∀ p ∈ D, p.1 = p.2)
    (X Y : List (ℝ × ℝ)) :
    listBottleneckDist (D ++ X) Y = listBottleneckDist X Y := by
  induction D with
  | nil => rfl
  | cons p l ih =>
    have hp : p = (p.1, p.1) := Prod.ext rfl (hD p (List.mem_cons_self ..)).symm
    rw [List.cons_append, hp, listBottleneckDist_cons_diag_left]
    exact ih (fun q hq => hD q (List.mem_cons_of_mem p hq))

/-- Filtering out diagonal points does not change `listBottleneckDist`. -/
theorem listBottleneckDist_filter_offDiag (X Y : List (ℝ × ℝ)) :
    listBottleneckDist (X.filter fun p => decide (p.1 ≠ p.2)) Y = listBottleneckDist X Y := by
  classical
  have hperm : X.Perm ((X.filter fun p => decide (p.1 = p.2)) ++
      (X.filter fun p => decide (p.1 ≠ p.2))) := by
    induction X with
    | nil => exact List.Perm.nil
    | cons p l ih =>
      by_cases hp : p.1 = p.2
      · rw [List.filter_cons_of_pos (by simp [hp]),
          List.filter_cons_of_neg (by simp [hp]), List.cons_append]
        exact ih.cons p
      · rw [List.filter_cons_of_neg (by simp [hp]),
          List.filter_cons_of_pos (by simp [hp])]
        exact (ih.cons p).trans List.perm_middle.symm
  rw [listBottleneckDist_perm hperm (List.Perm.refl Y)]
  exact (listBottleneckDist_append_diag_left
    (fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2) _ Y).symm

/-- Symmetry of `listBottleneckDist`. -/
theorem listBottleneckDist_symm (X Y : List (ℝ × ℝ)) :
    listBottleneckDist X Y = listBottleneckDist Y X :=
  indexedBottleneckDist_symm _ _

/-- Triangle inequality for `listBottleneckDist`. -/
theorem listBottleneckDist_triangle (X Y Z : List (ℝ × ℝ)) :
    listBottleneckDist X Z ≤ listBottleneckDist X Y + listBottleneckDist Y Z :=
  indexedBottleneckDist_triangle _ _ _

/-- Nonnegativity of `listBottleneckDist`. -/
theorem listBottleneckDist_nonneg (X Y : List (ℝ × ℝ)) :
    0 ≤ listBottleneckDist X Y :=
  indexedBottleneckDist_nonneg _ _

/-- Coordinate formula for the diagonal projection `diagProj p`. -/
theorem diagProj_eq (p : ℝ × ℝ) :
    diagProj p = ((p.1 + p.2) / 2, (p.1 + p.2) / 2) := by rfl

/-- For a point `(b, d)` above the diagonal (`b ≤ d`), `diagDist (b, d) = (d - b) / 2`. -/
theorem diagDist_of_le {p : ℝ × ℝ} (h : p.1 ≤ p.2) : diagDist p = (p.2 - p.1) / 2 := by
  unfold diagDist
  rw [abs_of_nonneg (sub_nonneg.mpr h)]

/-- `listBottleneckDist X Y ≤ ε` iff there exists a partial matching of cost `≤ ε`. -/
theorem listBottleneckDist_le_iff {X Y : List (ℝ × ℝ)} {ε : ℝ} :
    listBottleneckDist X Y ≤ ε ↔
      ∃ η : PartialMatching (Fin X.length) (Fin Y.length),
        η.HasCostLe (fun i => X[i]) (fun j => Y[j]) ε :=
  indexedBottleneckDist_le_iff

/-- `bottleneckDist X Y` equals `listBottleneckDist X.points Y.points`. -/
theorem bottleneckDist_eq_listBottleneckDist (X Y : PersistenceDiagram) :
    bottleneckDist X Y = listBottleneckDist X.points Y.points := by rfl

/-- Reflexivity of `listBottleneckDist`. -/
theorem listBottleneckDist_self (X : List (ℝ × ℝ)) :
    listBottleneckDist X X = 0 :=
  indexedBottleneckDist_self _

/-! ### Reduction Lemma (Edelsbrunner–Harer 2010, Lemma 2.6) -/

/-- Vertex type of the left part `U = X ⊔ Ȳ` in the bipartite bottleneck reduction graph
(Section 2.1, L283). -/
abbrev ReductionLeft (ιX ιY : Type*) := ιX ⊕ ιY

/-- Vertex type of the right part `V = Y ⊔ X̄` in the bipartite bottleneck reduction graph
(Section 2.1, L283). -/
abbrev ReductionRight (ιX ιY : Type*) := ιY ⊕ ιX

/-- The edge weight between `u ∈ U = X ⊔ Ȳ` and `v ∈ V = Y ⊔ X̄` in the reduced complete
bipartite graph (Section 2.1, L286–L290, resolving the `X̄`/`Ȳ` swap typo in L289):
- `‖u - v‖_∞` whenever `u ∈ X` or `v ∈ Y` (using `diagProj` for projected copies),
- `0` when `u ∈ Ȳ` and `v ∈ X̄`. -/
noncomputable def reductionPairWeight {ιX ιY : Type*} (X : ιX → ℝ × ℝ) (Y : ιY → ℝ × ℝ) :
    ReductionLeft ιX ιY → ReductionRight ιX ιY → ℝ
  | Sum.inl i, Sum.inl j => linfDist (X i) (Y j)
  | Sum.inl i, Sum.inr i' => linfDist (X i) (diagProj (X i'))
  | Sum.inr j', Sum.inl j => linfDist (diagProj (Y j')) (Y j)
  | Sum.inr _, Sum.inr _ => 0

theorem reductionPairWeight_nonneg {ιX ιY : Type*} (X : ιX → ℝ × ℝ) (Y : ιY → ℝ × ℝ)
    (u : ReductionLeft ιX ιY) (v : ReductionRight ιX ιY) :
    0 ≤ reductionPairWeight X Y u v := by
  cases u <;> cases v <;> simp [reductionPairWeight, linfDist_nonneg]

/-- The complete bipartite weighted graph `G = (U ⊔ V, U × V, c)` associated to two finite
persistence diagrams `X` and `Y` (Section 2.1, L284). -/
noncomputable def reductionGraph {ιX ιY : Type*} (X : ιX → ℝ × ℝ) (Y : ιY → ℝ × ℝ) :
    WeightedGraph (ReductionLeft ιX ιY ⊕ ReductionRight ιX ιY) where
  graph := completeBipartiteGraph (ReductionLeft ιX ιY) (ReductionRight ιX ιY)
  weight := Sym2.lift
    ⟨fun a b =>
      match a, b with
      | Sum.inl u, Sum.inr v => reductionPairWeight X Y u v
      | Sum.inr v, Sum.inl u => reductionPairWeight X Y u v
      | _, _ => 0,
     fun a b => by cases a <;> cases b <;> rfl⟩
  weight_nonneg := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      cases a <;> cases b
      · exact absurd he (by simp [completeBipartiteGraph])
      · exact reductionPairWeight_nonneg X Y _ _
      · exact reductionPairWeight_nonneg X Y _ _
      · exact absurd he (by simp [completeBipartiteGraph])

/-- **Reduction Lemma** (Edelsbrunner–Harer 2010; Lemma 2.6, L295–L297):
for the complete bipartite weighted graph `G = (U ⊔ V, U × V, c)` constructed from `X` and `Y`,
the optimal bottleneck cost `d_B(G)` equals the bottleneck distance `d_B(X, Y)`. -/
theorem reduction_lemma {ιX ιY : Type*} [Finite ιX] [Finite ιY]
    (X : ιX → ℝ × ℝ) (Y : ιY → ℝ × ℝ) :
    optimalBottleneckCost (reductionGraph X Y) = indexedBottleneckDist X Y := by
  classical
  have hbij_to_pm : ∀ (f : ReductionLeft ιX ιY ≃ ReductionRight ιX ιY),
      ∃ M : (reductionGraph X Y).graph.Subgraph, M.IsPerfectMatching ∧
        ∀ e ∈ M.edgeSet, ∃ u : ReductionLeft ιX ιY, e = s(Sum.inl u, Sum.inr (f u)) := by
    intro f
    let M : (reductionGraph X Y).graph.Subgraph :=
      { verts := Set.univ
        Adj := fun a b =>
          match a, b with
          | Sum.inl u, Sum.inr v => f u = v
          | Sum.inr v, Sum.inl u => f u = v
          | _, _ => False
        adj_sub := by
          intro a b hab
          cases a <;> cases b <;> simp [reductionGraph, completeBipartiteGraph] at hab ⊢
        edge_vert := fun _ => trivial
        symm := ⟨fun a b hab => by cases a <;> cases b <;> exact hab⟩ }
    refine ⟨M, ⟨?_, fun _ => trivial⟩, ?_⟩
    · intro a _
      cases a with
      | inl u =>
        refine ⟨Sum.inr (f u), rfl, ?_⟩
        intro b hb
        cases b with
        | inl _ => cases hb
        | inr v =>
          have hv : f u = v := hb
          exact congrArg Sum.inr hv.symm
      | inr v =>
        refine ⟨Sum.inl (f.symm v), f.apply_symm_apply v, ?_⟩
        intro b hb
        cases b with
        | inr _ => cases hb
        | inl u =>
          have hv : f u = v := hb
          exact congrArg Sum.inl (f.injective (hv.trans (f.apply_symm_apply v).symm))
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        cases a with
        | inl u =>
          cases b with
          | inl _ => cases he
          | inr v =>
            have hv : f u = v := he
            exact ⟨u, by rw [hv]⟩
        | inr v =>
          cases b with
          | inr _ => cases he
          | inl u =>
            have hv : f u = v := he
            exact ⟨u, by rw [hv, Sym2.eq_swap]⟩
  have hex_pm : ∃ M : (reductionGraph X Y).graph.Subgraph, M.IsPerfectMatching :=
    let ⟨M, hM, _⟩ := hbij_to_pm (Equiv.sumComm ιX ιY)
    ⟨M, hM⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨η, hη⟩ := exists_optimal_partialMatching X Y
    rw [optimalBottleneckCost_le_iff hex_pm]
    refine ⟨hη.1, (exists_perfectMatching_thresholdGraph_iff hη.1).mpr ?_⟩
    let toV : ReductionLeft ιX ιY → ReductionRight ιX ιY := fun u =>
      match u with
      | Sum.inl i =>
        match η.toFun i with
        | some j => Sum.inl j
        | none => Sum.inr i
      | Sum.inr j =>
        if h : ∃ i, η.toFun i = some j then Sum.inr h.choose else Sum.inl j
    have htoV_inj : Function.Injective toV := by
      intro u₁ u₂ hu
      cases u₁ with
      | inl i₁ =>
        cases u₂ with
        | inl i₂ =>
          dsimp [toV] at hu
          cases h1 : η.toFun i₁ <;> cases h2 : η.toFun i₂ <;>
            simp only [h1, h2, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at hu
          · exact congrArg Sum.inl hu
          · exact congrArg Sum.inl (η.inj h1 (hu ▸ h2))
        | inr j₂ =>
          dsimp [toV] at hu
          cases h1 : η.toFun i₁ with
          | none =>
            by_cases ex : ∃ i, η.toFun i = some j₂
            · simp only [h1, ex, ↓reduceDIte] at hu
              have hi : i₁ = ex.choose := Sum.inr.inj hu
              have hch := ex.choose_spec
              rw [← hi, h1] at hch
              cases hch
            · simp only [h1, ex, ↓reduceDIte] at hu; cases hu
          | some j₁ =>
            by_cases ex : ∃ i, η.toFun i = some j₂
            · simp only [h1, ex, ↓reduceDIte] at hu; cases hu
            · simp only [h1, ex, ↓reduceDIte] at hu
              have hj : j₁ = j₂ := Sum.inl.inj hu
              exact absurd (hj ▸ h1) (fun h => ex ⟨i₁, h⟩)
      | inr j₁ =>
        cases u₂ with
        | inl i₂ =>
          dsimp [toV] at hu
          cases h2 : η.toFun i₂ with
          | none =>
            by_cases ex : ∃ i, η.toFun i = some j₁
            · simp only [h2, ex, ↓reduceDIte] at hu
              have hi : ex.choose = i₂ := Sum.inr.inj hu
              have hch := ex.choose_spec
              rw [hi, h2] at hch
              cases hch
            · simp only [h2, ex, ↓reduceDIte] at hu; cases hu
          | some j₂ =>
            by_cases ex : ∃ i, η.toFun i = some j₁
            · simp only [h2, ex, ↓reduceDIte] at hu; cases hu
            · simp only [h2, ex, ↓reduceDIte] at hu
              have hj : j₁ = j₂ := Sum.inl.inj hu
              exact absurd (hj.symm ▸ h2) (fun h => ex ⟨i₂, h⟩)
        | inr j₂ =>
          dsimp [toV] at hu
          by_cases ex1 : ∃ i, η.toFun i = some j₁
          · simp only [ex1, ↓reduceDIte] at hu
            by_cases ex2 : ∃ i, η.toFun i = some j₂
            · simp only [ex2, ↓reduceDIte] at hu
              have hi : ex1.choose = ex2.choose := Sum.inr.inj hu
              have h1 := ex1.choose_spec
              have h2 := ex2.choose_spec
              rw [hi] at h1
              rw [h1] at h2
              exact congrArg Sum.inr (Option.some.inj h2)
            · simp only [ex2, ↓reduceDIte] at hu; cases hu
          · simp only [ex1, ↓reduceDIte] at hu
            by_cases ex2 : ∃ i, η.toFun i = some j₂
            · simp only [ex2, ↓reduceDIte] at hu; cases hu
            · simp only [ex2, ↓reduceDIte] at hu
              exact congrArg Sum.inr (Sum.inl.inj hu)
    have := Fintype.ofFinite ιX
    have := Fintype.ofFinite ιY
    have hcard : Fintype.card (ReductionLeft ιX ιY) = Fintype.card (ReductionRight ιX ιY) := by
      simp [add_comm]
    have hbij : Function.Bijective toV :=
      (Fintype.bijective_iff_injective_and_card toV).mpr ⟨htoV_inj, hcard⟩
    let f : ReductionLeft ιX ιY ≃ ReductionRight ιX ιY := Equiv.ofBijective toV hbij
    obtain ⟨M, hM, hMedges⟩ := hbij_to_pm f
    refine ⟨M, hM, bottleneckCost_le_iff.mpr ⟨hη.1, fun e he => ?_⟩⟩
    obtain ⟨u, rfl⟩ := hMedges e he
    change reductionPairWeight X Y u (toV u) ≤ indexedBottleneckDist X Y
    cases u with
    | inl i =>
      dsimp [toV]
      cases h1 : η.toFun i with
      | none =>
        simpa [reductionPairWeight, linfDist_diagProj] using hη.2.2.1 i h1
      | some j =>
        exact hη.2.1 i j h1
    | inr j =>
      dsimp [toV]
      split_ifs with ex
      · simpa [reductionPairWeight] using hη.1
      · have hju : ∀ i, η.toFun i ≠ some j := fun i hi => ex ⟨i, hi⟩
        simpa [reductionPairWeight, linfDist_comm, linfDist_diagProj] using hη.2.2.2 j hju
  · obtain ⟨M, hM⟩ := exists_isOptimalMatching hex_pm
    rw [optimalBottleneckCost_eq_of_isOptimalMatching hM, indexedBottleneckDist_le_iff]
    have huniq : ∀ a, ∃! b, M.Adj a b := Subgraph.isPerfectMatching_iff.mp hM.1
    choose mate hmate using huniq
    have hmate_right : ∀ u : ReductionLeft ιX ιY, ∃ v : ReductionRight ιX ιY,
        mate (Sum.inl u) = Sum.inr v := by
      intro u
      have hadj := M.adj_sub (hmate (Sum.inl u)).1
      cases hm : mate (Sum.inl u) with
      | inl _ => rw [hm] at hadj; simp [reductionGraph, completeBipartiteGraph] at hadj
      | inr v => exact ⟨v, rfl⟩
    choose g hg using hmate_right
    have hg_adj : ∀ u, M.Adj (Sum.inl u) (Sum.inr (g u)) := fun u => by
      rw [← hg u]; exact (hmate (Sum.inl u)).1
    have hg_inj : Function.Injective g := by
      intro u₁ u₂ hu
      have h1 : M.Adj (Sum.inr (g u₁)) (Sum.inl u₁) := (hg_adj u₁).symm
      have h2 : M.Adj (Sum.inr (g u₂)) (Sum.inl u₂) := (hg_adj u₂).symm
      rw [hu] at h1
      exact Sum.inl.inj (((hmate (Sum.inr (g u₂))).2 _ h1).trans
        ((hmate (Sum.inr (g u₂))).2 _ h2).symm)
    have := Fintype.ofFinite ιX
    have := Fintype.ofFinite ιY
    have hg_surj : Function.Surjective g :=
      ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [add_comm]⟩).2
    let f : ιX → Option ιY := fun i =>
      match g (Sum.inl i) with
      | Sum.inl j => some j
      | Sum.inr _ => none
    have hf_inj : ∀ {i₁ i₂ j}, f i₁ = some j → f i₂ = some j → i₁ = i₂ := by
      intro i₁ i₂ j h1 h2
      dsimp [f] at h1 h2
      cases hg1 : g (Sum.inl i₁) with
      | inr _ => simp [hg1] at h1
      | inl j₁ =>
        cases hg2 : g (Sum.inl i₂) with
        | inr _ => simp [hg2] at h2
        | inl j₂ =>
          have hj1 : j₁ = j := by simpa [hg1] using h1
          have hj2 : j₂ = j := by simpa [hg2] using h2
          have hgeq : g (Sum.inl i₁) = g (Sum.inl i₂) := by rw [hg1, hg2, hj1, hj2]
          exact Sum.inl.inj (hg_inj hgeq)
    refine ⟨⟨f, hf_inj⟩, bottleneckCost_nonneg _ M, ?_, ?_, ?_⟩
    · intro i j hij
      dsimp [f] at hij
      cases hg1 : g (Sum.inl i) with
      | inr _ => simp [hg1] at hij
      | inl j' =>
        have hjj : j' = j := by simpa [hg1] using hij
        subst hjj
        have he : s(Sum.inl (Sum.inl i), Sum.inr (Sum.inl j')) ∈ M.edgeSet := by
          rw [← hg1]; exact hg_adj (Sum.inl i)
        simpa [reductionGraph, reductionPairWeight] using weight_le_bottleneckCost he
    · intro i hi
      dsimp [f] at hi
      cases hg1 : g (Sum.inl i) with
      | inl _ => simp [hg1] at hi
      | inr i' =>
        have he : s(Sum.inl (Sum.inl i), Sum.inr (Sum.inr i')) ∈ M.edgeSet := by
          rw [← hg1]; exact hg_adj (Sum.inl i)
        have hw : linfDist (X i) (diagProj (X i')) ≤ bottleneckCost (reductionGraph X Y) M := by
          simpa [reductionGraph, reductionPairWeight] using weight_le_bottleneckCost he
        exact (diagDist_le_linfDist_diag (X i) _).trans hw
    · intro j hj
      obtain ⟨u, hu⟩ := hg_surj (Sum.inl j)
      cases u with
      | inl i =>
        exfalso
        have hfi : f i = some j := by simp [f, hu]
        exact hj i hfi
      | inr j' =>
        have he : s(Sum.inl (Sum.inr j'), Sum.inr (Sum.inl j)) ∈ M.edgeSet := by
          rw [← hu]; exact hg_adj (Sum.inr j')
        have hw : linfDist (diagProj (Y j')) (Y j) ≤ bottleneckCost (reductionGraph X Y) M := by
          simpa [reductionGraph, reductionPairWeight] using weight_le_bottleneckCost he
        rw [linfDist_comm] at hw
        exact (diagDist_le_linfDist_diag (Y j) _).trans hw

/-- **Reduction Lemma** for persistence diagrams `X` and `Y` (Lemma 2.6). -/
theorem reduction_lemma_diagram (X Y : PersistenceDiagram) :
    optimalBottleneckCost
      (reductionGraph (fun i : Fin X.points.length => X.points[i])
        (fun j : Fin Y.points.length => Y.points[j])) =
    bottleneckDist X Y :=
  reduction_lemma _ _

end Papers.arxiv_2505_04048
