module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, George B. Mertzios, Paul G.
   Spirakis, "Maintaining Bipartite Colourings on Temporal Graphs on a Budget",
   arXiv:2511.20338, https://arxiv.org/abs/2511.20338. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for Temporal Graph Recolouring

Core mathematical definitions and encoded complexity/optimization carriers for
*Maintaining Bipartite Colourings on Temporal Graphs on a Budget* (`arXiv:2511.20338`, Section 2).

## Main definitions

* `Papers.arxiv_2511_20338.TemporalGraph`: a temporal graph `𝒢 = (G₁, …, G_T)` on a common
  vertex set `V` with lifetime `T`.
* `Papers.arxiv_2511_20338.TemporalGraph.underlyingGraph`: the static union graph `U(𝒢)`.
* `Papers.arxiv_2511_20338.TemporalGraph.IsAlwaysBipartite`,
  `Papers.arxiv_2511_20338.TemporalGraph.MaxComponents`,
  `Papers.arxiv_2511_20338.TemporalGraph.MaxSnapshotDegree`,
  `Papers.arxiv_2511_20338.IsDisjointUnionOfPaths`: structural snapshot properties.
* `Papers.arxiv_2511_20338.TemporalColoring`, `Papers.arxiv_2511_20338.seqCost`,
  `Papers.arxiv_2511_20338.TemporalColoring.cost`,
  `Papers.arxiv_2511_20338.TemporalGraph.minCost`: temporal sequence colourings and
  recolouring cost.
* `Papers.arxiv_2511_20338.monoEdgeCount`, `Papers.arxiv_2511_20338.minUnCutCost`:
  monochromatic edge counts and the `MinUnCut` objective on static simple graphs.
* `Papers.arxiv_2511_20338.EncodedTemporalGraph`, `Papers.arxiv_2511_20338.encTemporalGraph`,
  `Papers.arxiv_2511_20338.TRec`, `Papers.arxiv_2511_20338.CTRec`,
  `Papers.arxiv_2511_20338.ZeroCostDegOneTRec`,
  `Papers.arxiv_2511_20338.TwoTRecPathsLifetimeTwo`,
  `Papers.arxiv_2511_20338.MinUnCut`, `Papers.arxiv_2511_20338.minUnCutProblem`,
  `Papers.arxiv_2511_20338.minTwoTRecProblem`,
  `Papers.arxiv_2511_20338.minTwoTRecPathsProblem`: complexity-theoretic decision and
  minimization problem formulations over `Cslib.Complexity`.
-/

public section

namespace Papers.arxiv_2511_20338

open Turing.MultiTapeTM ComputableInPolyTime

universe u v

/-! ### Temporal Graphs and Structural Predicates -/

/-- A temporal graph `𝒢 = (G₁, …, G_T)` with common vertex set `V` and lifetime `T`,
given by an ordered sequence of `T` static simple-graph snapshots (`main.tex:150`). -/
@[ext]
structure TemporalGraph (V : Type u) (T : ℕ) where
  /-- The `t`-th snapshot graph `G_t = (V, E_t)`. -/
  snapshot : Fin T → SimpleGraph V

namespace TemporalGraph

variable {V : Type u} {T : ℕ}

/-- The underlying static graph `U(𝒢) = (V, ⋃_t E_t)` (`main.tex:152`). -/
def underlyingGraph (𝒢 : TemporalGraph V T) : SimpleGraph V :=
  ⨆ t : Fin T, 𝒢.snapshot t

/-- Adjacency in the underlying graph is adjacency in at least one snapshot. -/
theorem underlyingGraph_adj {𝒢 : TemporalGraph V T} {x y : V} :
    𝒢.underlyingGraph.Adj x y ↔ ∃ t : Fin T, (𝒢.snapshot t).Adj x y := by
  simp [underlyingGraph]

/-- Every snapshot of `𝒢` is a bipartite graph (admits a proper `2`-colouring). -/
def IsAlwaysBipartite (𝒢 : TemporalGraph V T) : Prop :=
  ∀ t : Fin T, (𝒢.snapshot t).IsBipartite

/-- Unfolding lemma for `IsAlwaysBipartite`. -/
theorem isAlwaysBipartite_iff {𝒢 : TemporalGraph V T} :
    𝒢.IsAlwaysBipartite ↔ ∀ t : Fin T, (𝒢.snapshot t).IsBipartite :=
  Iff.rfl

/-- Every snapshot of `𝒢` has at most `k` connected components. -/
def MaxComponents (𝒢 : TemporalGraph V T) (k : ℕ) : Prop :=
  ∀ t : Fin T, Nat.card (𝒢.snapshot t).ConnectedComponent ≤ k

/-- Every vertex has degree at most `Δ` in every snapshot of `𝒢`. -/
def MaxSnapshotDegree (𝒢 : TemporalGraph V T) (Δ : ℕ) : Prop :=
  ∀ t : Fin T, ∀ w : V, ((𝒢.snapshot t).neighborSet w).encard ≤ Δ

/-- Unfolding lemma for `MaxSnapshotDegree`. -/
theorem maxSnapshotDegree_iff {𝒢 : TemporalGraph V T} {Δ : ℕ} :
    𝒢.MaxSnapshotDegree Δ ↔ ∀ t : Fin T, ∀ w : V, ((𝒢.snapshot t).neighborSet w).encard ≤ Δ :=
  Iff.rfl

/-- On finite connected-component types, `MaxComponents` is `Fintype.card ≤ k`. -/
theorem maxComponents_iff_fintype_card {𝒢 : TemporalGraph V T} {k : ℕ}
    [∀ t, Fintype (𝒢.snapshot t).ConnectedComponent] :
    𝒢.MaxComponents k ↔ ∀ t : Fin T, Fintype.card (𝒢.snapshot t).ConnectedComponent ≤ k := by
  simp [MaxComponents, Nat.card_eq_fintype_card]

/-- On a finite vertex type, `MaxSnapshotDegree` is equivalent to `SimpleGraph.degree ≤ Δ`. -/
theorem maxSnapshotDegree_iff_degree [Fintype V] {𝒢 : TemporalGraph V T} {Δ : ℕ}
    [∀ t, DecidableRel (𝒢.snapshot t).Adj] :
    𝒢.MaxSnapshotDegree Δ ↔ ∀ t : Fin T, ∀ w : V, (𝒢.snapshot t).degree w ≤ Δ := by
  refine forall_congr' fun t => forall_congr' fun w => ?_
  have hcard : ((𝒢.snapshot t).neighborSet w).encard = ((𝒢.snapshot t).degree w : ENat) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.encard_coe_eq_coe_finsetCard,
      SimpleGraph.coe_neighborFinset]
  rw [hcard, Nat.cast_le]

end TemporalGraph

/-- A static graph is a disjoint union of paths if it is acyclic (a forest) and every vertex has
degree at most `2` (so each connected component is a path). -/
def IsDisjointUnionOfPaths {V : Type u} (G : SimpleGraph V) : Prop :=
  G.IsAcyclic ∧ ∀ w : V, (G.neighborSet w).encard ≤ 2

/-- Characterization of `IsDisjointUnionOfPaths`. -/
theorem isDisjointUnionOfPaths_iff {V : Type u} {G : SimpleGraph V} :
    IsDisjointUnionOfPaths G ↔ G.IsAcyclic ∧ ∀ w : V, (G.neighborSet w).encard ≤ 2 :=
  Iff.rfl

/-- Every disjoint union of paths is bipartite. -/
theorem IsDisjointUnionOfPaths.isBipartite {V : Type u} {G : SimpleGraph V}
    (hG : IsDisjointUnionOfPaths G) : G.IsBipartite :=
  ⟨hG.1.coloringTwo⟩

/-- The final edge of any non-nil walk belongs to its edge list. -/
theorem penultimate_edge_mem_edges {V : Type u} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (hp : ¬ p.Nil) : s(p.penultimate, y) ∈ p.edges := by
  induction p with
  | nil => exact (hp SimpleGraph.Walk.Nil.nil).elim
  | cons h q ih =>
    cases q with
    | nil => simp [SimpleGraph.Walk.penultimate]
    | cons h' r =>
      simp only [SimpleGraph.Walk.penultimate, SimpleGraph.Walk.edges_cons]
      exact List.mem_cons_of_mem _ (ih (by simp))

/-- Any graph in which every vertex has degree at most `1` (a matching) is a disjoint union of
paths (components of length `0` or `1`). -/
theorem isDisjointUnionOfPaths_of_maxDegree_le_one {V : Type u} {G : SimpleGraph V}
    (hdeg : ∀ w : V, (G.neighborSet w).encard ≤ 1) : IsDisjointUnionOfPaths G := by
  refine ⟨fun w c hc => ?_, fun w => (hdeg w).trans (by norm_num)⟩
  cases c with
  | nil => exact hc.ne_nil rfl
  | cons h₁ p =>
    rename_i u
    have hge : 3 ≤ (SimpleGraph.Walk.cons h₁ p).length := hc.three_le_length
    cases p with
    | nil => simp at hge
    | cons h₂ q =>
      set p' : G.Walk u w := SimpleGraph.Walk.cons h₂ q
      have hp_ne : ¬ p'.Nil := by simp [p']
      have hpen : G.Adj p'.penultimate w := p'.adj_penultimate hp_ne
      have hpen_mem : p'.penultimate ∈ G.neighborSet w := hpen.symm
      have hu_mem : u ∈ G.neighborSet w := h₁
      have hne : u ≠ p'.penultimate := by
        intro heq
        have hnd : (SimpleGraph.Walk.cons h₁ p').edges.Nodup := hc.edges_nodup
        have hpen_edge : s(p'.penultimate, w) ∈ p'.edges :=
          penultimate_edge_mem_edges p' hp_ne
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1 (by
          rw [Sym2.eq_swap]
          exact (congrArg (fun x => s(x, w)) heq).symm ▸ hpen_edge)
      have htwo : ({u, p'.penultimate} : Set V).encard ≤ (G.neighborSet w).encard :=
        Set.encard_le_encard (Set.pair_subset hu_mem hpen_mem)
      rw [Set.encard_pair hne] at htwo
      exact absurd (htwo.trans (hdeg w)) (by norm_num)

/-- Every snapshot of `𝒢` is a disjoint union of paths. -/
def TemporalGraph.IsAlwaysDisjointUnionOfPaths {V : Type u} {T : ℕ}
    (𝒢 : TemporalGraph V T) : Prop :=
  ∀ t : Fin T, IsDisjointUnionOfPaths (𝒢.snapshot t)

/-- Characterization of `TemporalGraph.IsAlwaysDisjointUnionOfPaths`. -/
theorem TemporalGraph.isAlwaysDisjointUnionOfPaths_iff {V : Type u} {T : ℕ}
    {𝒢 : TemporalGraph V T} :
    𝒢.IsAlwaysDisjointUnionOfPaths ↔ ∀ t : Fin T, IsDisjointUnionOfPaths (𝒢.snapshot t) :=
  Iff.rfl

/-- A temporal graph whose snapshots are disjoint unions of paths is always bipartite. -/
theorem TemporalGraph.IsAlwaysDisjointUnionOfPaths.isAlwaysBipartite {V : Type u} {T : ℕ}
    {𝒢 : TemporalGraph V T} (h : 𝒢.IsAlwaysDisjointUnionOfPaths) : 𝒢.IsAlwaysBipartite :=
  fun t => (h t).isBipartite

/-! ### Temporal Sequence Colourings and Recolouring Cost -/

/-- A temporal sequence `α`-colouring `Ψ = (ψ₁, …, ψ_T)` of a temporal graph `𝒢`: a proper
`α`-colouring for each snapshot `G_t` (`main.tex:158`). -/
@[ext]
structure TemporalColoring {V : Type u} {T : ℕ} (𝒢 : TemporalGraph V T) (α : Type v) where
  /-- The proper colouring `ψ_t` of the `t`-th snapshot `G_t`. -/
  color : ∀ t : Fin T, (𝒢.snapshot t).Coloring α

/-- Recolouring cost of a sequence of vertex colourings `c : Fin T → V → α`, equal to the total
number of colour changes between consecutive snapshots (`main.tex:160–163`). -/
def seqCost {V : Type u} {α : Type v} [Fintype V] [DecidableEq α] {T : ℕ}
    (c : Fin T → V → α) : ℕ :=
  ∑ t : Fin (T - 1), hammingDist (c ⟨t.1, by omega⟩) (c ⟨t.1 + 1, by omega⟩)

/-- Expansion of `seqCost` as a sum of consecutive Hamming distances. -/
theorem seqCost_eq_sum {V : Type u} {α : Type v} [Fintype V] [DecidableEq α] {T : ℕ}
    (c : Fin T → V → α) :
    seqCost c = ∑ t : Fin (T - 1), hammingDist (c ⟨t.1, by omega⟩) (c ⟨t.1 + 1, by omega⟩) := by
  rfl

/-- Double-sum characterization of `seqCost` matching `main.tex:160–163`. -/
theorem seqCost_eq_double_sum {V : Type u} {α : Type v} [Fintype V] [DecidableEq α] {T : ℕ}
    (c : Fin T → V → α) :
    seqCost c = ∑ w : V, ∑ t : Fin (T - 1),
      if c ⟨t.1, by omega⟩ w = c ⟨t.1 + 1, by omega⟩ w then 0 else 1 := by
  rw [seqCost, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hammingDist, Finset.card_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : c ⟨t.1, by omega⟩ w = c ⟨t.1 + 1, by omega⟩ w <;> simp [h]

/-- `seqCost` vanishes iff the colouring is constant across all snapshots. -/
theorem seqCost_eq_zero_iff {V : Type u} {α : Type v} [Fintype V] [DecidableEq α] {T : ℕ}
    (c : Fin T → V → α) :
    seqCost c = 0 ↔ ∀ t₁ t₂ : Fin T, ∀ w : V, c t₁ w = c t₂ w := by
  constructor
  · intro h t₁ t₂ w
    have hstep : ∀ t : Fin (T - 1), c ⟨t.1, by omega⟩ w = c ⟨t.1 + 1, by omega⟩ w := by
      intro t
      have ht : hammingDist (c ⟨t.1, by omega⟩) (c ⟨t.1 + 1, by omega⟩) = 0 :=
        (Finset.sum_eq_zero_iff.mp h) t (Finset.mem_univ t)
      exact congrFun (hammingDist_eq_zero.mp ht) w
    have hconst : ∀ (k : ℕ) (hk : k < T), c ⟨k, hk⟩ w = c ⟨0, by omega⟩ w := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        exact (hstep ⟨k, by omega⟩).symm.trans (ih (by omega))
    exact (hconst t₁.1 t₁.2).trans (hconst t₂.1 t₂.2).symm
  · intro h
    rw [seqCost]
    exact Finset.sum_eq_zero fun t _ =>
      hammingDist_eq_zero.mpr (funext fun w => h ⟨t.1, by omega⟩ ⟨t.1 + 1, by omega⟩ w)

/-- For lifetime `T = 2`, `seqCost` is simply the Hamming distance between snapshots `0` and `1`. -/
theorem seqCost_two {V : Type u} {α : Type v} [Fintype V] [DecidableEq α]
    (c : Fin 2 → V → α) : seqCost c = hammingDist (c 0) (c 1) := by
  simp [seqCost]

/-- For lifetime `T = 1`, every colouring sequence has cost `0`. -/
theorem seqCost_one {V : Type u} {α : Type v} [Fintype V] [DecidableEq α]
    (c : Fin 1 → V → α) : seqCost c = 0 := by
  simp [seqCost]

/-- The recolouring cost `Cost(Ψ)` of a temporal sequence colouring `Ψ` (`main.tex:160–163`). -/
def TemporalColoring.cost {V : Type u} {α : Type v} [Fintype V] [DecidableEq α] {T : ℕ}
    {𝒢 : TemporalGraph V T} (Ψ : TemporalColoring 𝒢 α) : ℕ :=
  seqCost (fun t w => Ψ.color t w)

/-- Unfolding `TemporalColoring.cost` to `seqCost`. -/
theorem TemporalColoring.cost_eq_seqCost {V : Type u} {α : Type v} [Fintype V] [DecidableEq α]
    {T : ℕ} {𝒢 : TemporalGraph V T} (Ψ : TemporalColoring 𝒢 α) :
    Ψ.cost = seqCost (fun t w => Ψ.color t w) := by
  rfl

/-- For lifetime `T = 2`, `TemporalColoring.cost` is the Hamming distance between snapshots `0`
and `1`. -/
theorem TemporalColoring.cost_two {V : Type u} {α : Type v} [Fintype V] [DecidableEq α]
    {𝒢 : TemporalGraph V 2} (Ψ : TemporalColoring 𝒢 α) :
    Ψ.cost = hammingDist (fun w => Ψ.color 0 w) (fun w => Ψ.color 1 w) :=
  seqCost_two _

/-- Double-sum formula for `TemporalColoring.cost`. -/
theorem TemporalColoring.cost_eq_double_sum {V : Type u} {α : Type v} [Fintype V] [DecidableEq α]
    {T : ℕ} {𝒢 : TemporalGraph V T} (Ψ : TemporalColoring 𝒢 α) :
    Ψ.cost = ∑ w : V, ∑ t : Fin (T - 1),
      if Ψ.color ⟨t.1, by omega⟩ w = Ψ.color ⟨t.1 + 1, by omega⟩ w then 0 else 1 :=
  seqCost_eq_double_sum _

/-- A temporal sequence colouring has cost `0` iff all snapshot colourings coincide. -/
theorem TemporalColoring.cost_eq_zero_iff {V : Type u} {α : Type v} [Fintype V] [DecidableEq α]
    {T : ℕ} {𝒢 : TemporalGraph V T} (Ψ : TemporalColoring 𝒢 α) :
    Ψ.cost = 0 ↔ ∀ t₁ t₂ : Fin T, ∀ w : V, Ψ.color t₁ w = Ψ.color t₂ w :=
  seqCost_eq_zero_iff _

/-- A temporal sequence colouring is minimum-cost if no proper temporal sequence colouring has
strictly smaller cost (`main.tex:165`). -/
def TemporalColoring.IsMinCost {V : Type u} {α : Type v} [Fintype V] [DecidableEq α] {T : ℕ}
    {𝒢 : TemporalGraph V T} (Ψ : TemporalColoring 𝒢 α) : Prop :=
  ∀ Ψ' : TemporalColoring 𝒢 α, Ψ.cost ≤ Ψ'.cost

/-- Characterization of `TemporalColoring.IsMinCost`. -/
theorem TemporalColoring.isMinCost_iff {V : Type u} {α : Type v} [Fintype V] [DecidableEq α]
    {T : ℕ} {𝒢 : TemporalGraph V T} {Ψ : TemporalColoring 𝒢 α} :
    Ψ.IsMinCost ↔ ∀ Ψ' : TemporalColoring 𝒢 α, Ψ.cost ≤ Ψ'.cost :=
  Iff.rfl

/-- The minimum recolouring cost over all proper temporal sequence `α`-colourings of `𝒢`. -/
noncomputable def TemporalGraph.minCost {V : Type u} [Fintype V] {T : ℕ}
    (𝒢 : TemporalGraph V T) (α : Type v) [DecidableEq α] : ℕ :=
  sInf (Set.range fun Ψ : TemporalColoring 𝒢 α => Ψ.cost)

/-- Every proper temporal sequence colouring has cost at least `𝒢.minCost α`. -/
theorem TemporalGraph.minCost_le {V : Type u} {α : Type v} [Fintype V] [DecidableEq α] {T : ℕ}
    {𝒢 : TemporalGraph V T} (Ψ : TemporalColoring 𝒢 α) :
    𝒢.minCost α ≤ Ψ.cost :=
  Nat.sInf_le ⟨Ψ, rfl⟩

/-- Whenever `𝒢` admits at least one proper temporal sequence `α`-colouring, the minimum cost
`𝒢.minCost α` is attained by some proper temporal sequence colouring. -/
theorem TemporalGraph.exists_temporalColoring_cost_eq_minCost {V : Type u} {α : Type v}
    [Fintype V] [DecidableEq α] {T : ℕ} {𝒢 : TemporalGraph V T}
    (h : Nonempty (TemporalColoring 𝒢 α)) :
    ∃ Ψ : TemporalColoring 𝒢 α, Ψ.cost = 𝒢.minCost α ∧ Ψ.IsMinCost := by
  have hne : (Set.range fun Ψ : TemporalColoring 𝒢 α => Ψ.cost).Nonempty := by
    obtain ⟨Ψ₀⟩ := h
    exact ⟨Ψ₀.cost, Ψ₀, rfl⟩
  obtain ⟨Ψ, hΨ⟩ := Nat.sInf_mem hne
  change Ψ.cost = 𝒢.minCost α at hΨ
  exact ⟨Ψ, hΨ, fun Ψ' => by rw [hΨ]; exact 𝒢.minCost_le Ψ'⟩

/-- Convert a `Fin 2`-colouring to a `Bool`-colouring. -/
def coloringFin2ToBool {V : Type u} {G : SimpleGraph V} (c : G.Coloring (Fin 2)) :
    G.Coloring Bool :=
  SimpleGraph.Coloring.mk (fun w => decide (c w = 1)) fun {x y} hxy => by
    have hne : c x ≠ c y := c.valid hxy
    have hx := (c x).isLt
    have hy := (c y).isLt
    intro heq
    apply hne
    ext
    simp only [decide_eq_decide] at heq
    by_cases h1 : c x = 1
    · rw [h1, heq.mp h1]
    · have hx0 : (c x).1 = 0 := by omega
      have hy0 : (c y).1 = 0 := by
        have h2 : c y ≠ 1 := fun hy1 => h1 (heq.mpr hy1)
        have : (c y).1 ≠ 1 := fun hv => h2 (Fin.ext hv)
        omega
      omega

/-- Convert a `Bool`-colouring to a `Fin 2`-colouring. -/
def coloringBoolToFin2 {V : Type u} {G : SimpleGraph V} (c : G.Coloring Bool) :
    G.Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun w => if c w then (1 : Fin 2) else 0) fun {x y} hxy => by
    have hne : c x ≠ c y := c.valid hxy
    cases hx : c x <;> cases hy : c y <;> simp_all

/-- A graph is bipartite iff it admits a `Bool`-valued proper colouring. -/
theorem isBipartite_iff_nonempty_coloring_bool {V : Type u} {G : SimpleGraph V} :
    G.IsBipartite ↔ Nonempty (G.Coloring Bool) :=
  ⟨fun ⟨c⟩ => ⟨coloringFin2ToBool c⟩, fun ⟨c⟩ => ⟨coloringBoolToFin2 c⟩⟩

/-- Every always-bipartite temporal graph admits a proper temporal sequence `2`-colouring. -/
theorem TemporalGraph.nonempty_temporalColoring_bool {V : Type u} {T : ℕ}
    {𝒢 : TemporalGraph V T} (h : 𝒢.IsAlwaysBipartite) :
    Nonempty (TemporalColoring 𝒢 Bool) :=
  ⟨⟨fun t => Classical.choice (isBipartite_iff_nonempty_coloring_bool.mp (h t))⟩⟩

/-- Existence of a zero-cost temporal sequence `α`-colouring is equivalent to `α`-colourability of
the underlying graph `U(𝒢)` whenever `T > 0` (`main.tex:202, 207`). -/
theorem TemporalGraph.exists_temporalColoring_cost_zero_iff {V : Type u} {α : Type v}
    [Fintype V] [DecidableEq α] {T : ℕ} (hT : 0 < T) (𝒢 : TemporalGraph V T) :
    (∃ Ψ : TemporalColoring 𝒢 α, Ψ.cost = 0) ↔ Nonempty (𝒢.underlyingGraph.Coloring α) := by
  constructor
  · rintro ⟨Ψ, hcost⟩
    have hconst := (TemporalColoring.cost_eq_zero_iff Ψ).mp hcost
    refine ⟨SimpleGraph.Coloring.mk (fun w => Ψ.color ⟨0, hT⟩ w) fun {x y} hxy => ?_⟩
    obtain ⟨t, ht⟩ := underlyingGraph_adj.mp hxy
    rw [hconst ⟨0, hT⟩ t x, hconst ⟨0, hT⟩ t y]
    exact (Ψ.color t).valid ht
  · rintro ⟨c⟩
    refine ⟨⟨fun t => SimpleGraph.Coloring.mk (fun w => c w) fun {x y} hxy =>
      c.valid (underlyingGraph_adj.mpr ⟨t, hxy⟩)⟩, ?_⟩
    rw [TemporalColoring.cost_eq_zero_iff]
    intro _ _ _
    rfl

/-- Existence of a zero-cost temporal sequence `2`-colouring is equivalent to bipartiteness of the
underlying graph `U(𝒢)` whenever `T > 0` (`main.tex:207, 369`). -/
theorem TemporalGraph.exists_bipartite_cost_zero_iff {V : Type u} [Fintype V] {T : ℕ}
    (hT : 0 < T) (𝒢 : TemporalGraph V T) :
    (∃ Ψ : TemporalColoring 𝒢 Bool, Ψ.cost = 0) ↔ 𝒢.underlyingGraph.IsBipartite := by
  rw [𝒢.exists_temporalColoring_cost_zero_iff hT, isBipartite_iff_nonempty_coloring_bool]

/-! ### Monochromatic Edges and `MinUnCut` on Static Graphs -/

/-- The number of monochromatic undirected edges of a static graph `G` under a `2`-colouring
`c : V → Bool` (`main.tex:156, 217`). -/
noncomputable def monoEdgeCount {V : Type u} [Fintype V] (G : SimpleGraph V) (c : V → Bool) : ℕ :=
  by
    classical
    exact (G.edgeFinset.filter fun e =>
      Sym2.lift ⟨fun x y => c x = c y, fun _ _ => propext eq_comm⟩ e).card

/-- Card-of-filter characterization of `monoEdgeCount` for any decidable adjacency relation. -/
theorem monoEdgeCount_eq_card_filter {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool) :
    monoEdgeCount G c = (G.edgeFinset.filter fun e =>
      Sym2.lift ⟨fun x y => decide (c x = c y), fun _ _ => by simp [eq_comm]⟩ e = true).card := by
  classical
  unfold monoEdgeCount
  congr 1
  ext e
  refine e.inductionOn fun x y => ?_
  simp

/-- Congruence for `monoEdgeCount` when two colourings agree on monochromaticity of every edge. -/
theorem monoEdgeCount_congr_adj {V : Type u} [Fintype V] (G : SimpleGraph V)
    {c₁ c₂ : V → Bool} (h : ∀ x y : V, G.Adj x y → (c₁ x = c₁ y ↔ c₂ x = c₂ y)) :
    monoEdgeCount G c₁ = monoEdgeCount G c₂ := by
  classical
  unfold monoEdgeCount
  congr 1
  ext e
  refine e.inductionOn fun x y => ?_
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk]
  exact and_congr_right fun hxy => h x y hxy

/-- Negating all colours preserves the number of monochromatic edges. -/
theorem monoEdgeCount_not {V : Type u} [Fintype V] (G : SimpleGraph V) (c : V → Bool) :
    monoEdgeCount G (fun w => !c w) = monoEdgeCount G c := by
  classical
  unfold monoEdgeCount
  congr 1
  ext e
  refine e.inductionOn fun x y => ?_
  simp

/-- Monochromatic edges cannot exceed the total number of edges. -/
theorem monoEdgeCount_le_card_edgeFinset {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool) :
    monoEdgeCount G c ≤ G.edgeFinset.card := by
  classical
  unfold monoEdgeCount
  convert Finset.card_filter_le _ _

/-- **Duality between `MinUnCut` and `MaxCut`**: the monochromatic edges of a bipartition
`(S, Sᶜ)` plus the crossing edges `interedges S Sᶜ` equal the total number of edges of `G`. -/
theorem monoEdgeCount_add_card_interedges {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    monoEdgeCount G (fun w => decide (w ∈ S)) + (G.interedges S Sᶜ).card = G.edgeFinset.card := by
  classical
  unfold monoEdgeCount
  set p : Sym2 V → Prop := Sym2.lift ⟨fun x y => decide (x ∈ S) = decide (y ∈ S),
    fun _ _ => propext eq_comm⟩
  have hpart : (G.edgeFinset.filter p).card + (G.edgeFinset.filter (fun e => ¬p e)).card =
      G.edgeFinset.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
      Finset.filter_union_filter_not_eq]
  have hbij : (G.interedges S Sᶜ).card = (G.edgeFinset.filter (fun e => ¬p e)).card := by
    refine Finset.card_bij (fun (q : V × V) _ => s(q.1, q.2)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hq
      rw [SimpleGraph.mem_interedges_iff] at hq
      rcases hq with ⟨hx, hy, hxy⟩
      rw [Finset.mem_compl] at hy
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨hxy, by simp [p, hx, hy]⟩
    · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
      rw [SimpleGraph.mem_interedges_iff] at h₁ h₂
      rcases h₁ with ⟨hx₁, hy₁, _⟩
      rcases h₂ with ⟨hx₂, hy₂, _⟩
      rw [Finset.mem_compl] at hy₁ hy₂
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (hy₁ hx₂).elim
    · intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      rcases he with ⟨heG, hne⟩
      refine e.inductionOn (fun x y heG hne => ?_) heG hne
      simp only [p, Sym2.lift_mk, decide_eq_decide] at hne
      by_cases hx : x ∈ S
      · have hy : y ∉ S := fun hy => hne (iff_of_true hx hy)
        refine ⟨(x, y), ?_, rfl⟩
        rw [SimpleGraph.mem_interedges_iff]
        exact ⟨hx, Finset.mem_compl.mpr hy, heG⟩
      · have hy : y ∈ S := by
          by_contra hy
          exact hne (iff_of_false hx hy)
        refine ⟨(y, x), ?_, Sym2.eq_swap⟩
        rw [SimpleGraph.mem_interedges_iff]
        exact ⟨hy, Finset.mem_compl.mpr hx, heG.symm⟩
  rw [hbij]
  convert hpart

/-- A static graph `G` has `0` monochromatic edges under `c` iff `c` is a proper `2`-colouring. -/
theorem monoEdgeCount_eq_zero_iff {V : Type u} [Fintype V] (G : SimpleGraph V) (c : V → Bool) :
    monoEdgeCount G c = 0 ↔ ∀ x y : V, G.Adj x y → c x ≠ c y := by
  classical
  unfold monoEdgeCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h x y hxy heq
    have hmem : s(x, y) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
    exact h hmem (by simpa using heq)
  · intro h e he
    refine e.inductionOn (fun x y he => ?_) he
    exact h x y (SimpleGraph.mem_edgeFinset.mp he)

/-- Transporting `monoEdgeCount` along a graph isomorphism. -/
theorem monoEdgeCount_comp_iso {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (c : W → Bool) :
    monoEdgeCount G (c ∘ e) = monoEdgeCount H c := by
  classical
  unfold monoEdgeCount
  refine Finset.card_bij (fun x _ => Sym2.map e x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hx ⊢
    refine x.inductionOn (fun a b hab => ?_) hx
    rcases hab with ⟨hadj, hc⟩
    exact ⟨e.map_rel_iff.mpr hadj, hc⟩
  · intro x _ y _ hxy
    exact Sym2.map.injective e.injective hxy
  · intro y hy
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hy
    refine y.inductionOn (fun a b hab => ?_) hy
    rcases hab with ⟨hadj, hc⟩
    refine ⟨s(e.symm a, e.symm b), ?_, by simp⟩
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨e.symm.map_rel_iff.mpr hadj, by simpa using hc⟩

/-- Minimum number of monochromatic edges over all `2`-colourings of `G` (`MinUnCut` optimum). -/
noncomputable def minUnCutCost {V : Type u} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf (Set.range fun c : V → Bool => monoEdgeCount G c)

/-- Every `2`-colouring induces at least `minUnCutCost G` monochromatic edges. -/
theorem minUnCutCost_le {V : Type u} [Fintype V] (G : SimpleGraph V) (c : V → Bool) :
    minUnCutCost G ≤ monoEdgeCount G c :=
  Nat.sInf_le ⟨c, rfl⟩

/-- Every finite graph attains `minUnCutCost G`. -/
theorem exists_coloring_monoEdgeCount_eq_minUnCutCost {V : Type u} [Fintype V]
    (G : SimpleGraph V) :
    ∃ c : V → Bool, monoEdgeCount G c = minUnCutCost G := by
  have hne : (Set.range fun c : V → Bool => monoEdgeCount G c).Nonempty :=
    ⟨monoEdgeCount G (fun _ => false), fun _ => false, rfl⟩
  exact Nat.sInf_mem hne

/-- `minUnCutCost G = 0` iff `G` is bipartite. -/
theorem minUnCutCost_eq_zero_iff_isBipartite {V : Type u} [Fintype V] (G : SimpleGraph V) :
    minUnCutCost G = 0 ↔ G.IsBipartite := by
  rw [isBipartite_iff_nonempty_coloring_bool]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := exists_coloring_monoEdgeCount_eq_minUnCutCost G
    rw [h, monoEdgeCount_eq_zero_iff] at hc
    exact ⟨SimpleGraph.Coloring.mk c fun {x y} hxy => hc x y hxy⟩
  · rintro ⟨c⟩
    have h0 : monoEdgeCount G c = 0 := by
      rw [monoEdgeCount_eq_zero_iff]
      intro x y hxy
      exact c.valid hxy
    exact Nat.eq_zero_of_le_zero (h0 ▸ minUnCutCost_le G c)

/-! ### Encoded Complexity and Optimization Problem Formulations -/

/-- An encoded temporal graph over natural-number vertex identifiers: a list of declared vertices
and a list of snapshot edge lists, matching `Cslib.Complexity.Graph`. -/
@[ext]
structure EncodedTemporalGraph where
  /-- The declared vertices, possibly with repetitions. -/
  vertices : List ℕ
  /-- The sequence of snapshot edge lists `E₁, …, E_T`. -/
  snapshots : List (List (ℕ × ℕ))
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `EncodedTemporalGraph` as a framed pair of vertex list and snapshot list. -/
def encTemporalGraph : EncodedTemporalGraph ↪ List Bool :=
  (⟨fun 𝒢 => (𝒢.vertices, 𝒢.snapshots), fun 𝒢₁ 𝒢₂ h => by
    cases 𝒢₁; cases 𝒢₂; simp_all⟩ : EncodedTemporalGraph ↪ _).trans
    (encPair (encList encNat) (encList (encList (encPair encNat encNat))))

private theorem computableInPolyTime_unpackTemporalGraph :
    ComputableInPolyTime (fun 𝒢 : EncodedTemporalGraph => (𝒢.vertices, 𝒢.snapshots))
      encTemporalGraph
      (encPair (encList encNat) (encList (encList (encPair encNat encNat)))) :=
  .of_eq fun _ => rfl

/-- Polynomial-time projection of `EncodedTemporalGraph.vertices`. -/
@[fun_prop]
theorem computableInPolyTime_encodedTemporalGraph_vertices :
    ComputableInPolyTime EncodedTemporalGraph.vertices encTemporalGraph (encList encNat) :=
  computableInPolyTime_unpackTemporalGraph.fst'

/-- Polynomial-time projection of `EncodedTemporalGraph.snapshots`. -/
@[fun_prop]
theorem computableInPolyTime_encodedTemporalGraph_snapshots :
    ComputableInPolyTime EncodedTemporalGraph.snapshots encTemporalGraph
      (encList (encList (encPair encNat encNat))) :=
  computableInPolyTime_unpackTemporalGraph.snd'

/-- Polynomial-time constructor `EncodedTemporalGraph.mk`. -/
@[fun_prop]
theorem computableInPolyTime_encodedTemporalGraph_mk {γ : Type} {encIn : γ ↪ List Bool}
    {vs : γ → List ℕ} {snaps : γ → List (List (ℕ × ℕ))}
    (hvs : ComputableInPolyTime vs encIn (encList encNat))
    (hsnaps : ComputableInPolyTime snaps encIn (encList (encList (encPair encNat encNat)))) :
    ComputableInPolyTime (fun x => EncodedTemporalGraph.mk (vs x) (snaps x)) encIn
      encTemporalGraph :=
  (hvs.prod hsnaps).of_enc_eq fun _ => rfl

/-- The static `Cslib.Complexity.Graph` of the `t`-th snapshot of `𝒢`. -/
@[expose] def EncodedTemporalGraph.snapshotGraph (𝒢 : EncodedTemporalGraph)
    (t : Fin 𝒢.snapshots.length) : Cslib.Complexity.Graph :=
  ⟨𝒢.vertices, 𝒢.snapshots[t]⟩

/-- Mathematical temporal graph induced by an `EncodedTemporalGraph` on its declared vertices. -/
@[expose] def EncodedTemporalGraph.toTemporalGraph (𝒢 : EncodedTemporalGraph) :
    TemporalGraph {w // w ∈ 𝒢.vertices} 𝒢.snapshots.length where
  snapshot t := (𝒢.snapshotGraph t).induced

/-- Adjacency in the `t`-th snapshot of `𝒢.toTemporalGraph`. -/
theorem EncodedTemporalGraph.toTemporalGraph_snapshot_adj (𝒢 : EncodedTemporalGraph)
    (t : Fin 𝒢.snapshots.length) (x y : {w // w ∈ 𝒢.vertices}) :
    (𝒢.toTemporalGraph.snapshot t).Adj x y ↔
      x.1 ≠ y.1 ∧ ((x.1, y.1) ∈ 𝒢.snapshots[t] ∨ (y.1, x.1) ∈ 𝒢.snapshots[t]) :=
  Cslib.Complexity.Graph.toSimpleGraph_adj

/-- Instance of `Temporal Recolouring` (`TRec`): `(𝒢, C, B)` (`main.tex:174–176`). -/
abbrev TRecInstance : Type := EncodedTemporalGraph × ℕ × ℕ

/-- Binary encoding of `TRecInstance`. -/
abbrev encTRec : TRecInstance ↪ List Bool :=
  encPair encTemporalGraph (encPair encNat encNat)

/-- Decision problem `Temporal Recolouring` (`TRec`, `main.tex:174–176`): does `𝒢` admit a proper
temporal sequence `C`-colouring of cost at most `B`? -/
def TRec : Set TRecInstance :=
  {x | ∃ Ψ : TemporalColoring x.1.toTemporalGraph (Fin x.2.1), Ψ.cost ≤ x.2.2}

/-- Membership characterization for `TRec`. -/
theorem mem_TRec_iff {x : TRecInstance} :
    x ∈ TRec ↔ ∃ Ψ : TemporalColoring x.1.toTemporalGraph (Fin x.2.1), Ψ.cost ≤ x.2.2 :=
  Iff.rfl

/-- Instance of `C-TRec` for fixed palette size `C`: `(𝒢, B)` (`main.tex:179`). -/
abbrev CTRecInstance : Type := EncodedTemporalGraph × ℕ

/-- Binary encoding of `CTRecInstance`. -/
abbrev encCTRec : CTRecInstance ↪ List Bool :=
  encPair encTemporalGraph encNat

/-- Decision problem `C-TRec` (`main.tex:179`): for fixed `C`, does `𝒢` admit a proper temporal
sequence `C`-colouring of cost at most `B`? -/
def CTRec (C : ℕ) : Set CTRecInstance :=
  {x | ∃ Ψ : TemporalColoring x.1.toTemporalGraph (Fin C), Ψ.cost ≤ x.2}

/-- Membership characterization for `CTRec`. -/
theorem mem_CTRec_iff {C : ℕ} {x : CTRecInstance} :
    x ∈ CTRec C ↔ ∃ Ψ : TemporalColoring x.1.toTemporalGraph (Fin C), Ψ.cost ≤ x.2 :=
  Iff.rfl

/-- Restricted zero-cost decision problem of Proposition 1 (`prop:deg_plus_one`,
`main.tex:192–195`): temporal graphs of lifetime `≥ 1` with maximum snapshot degree `≤ 1`
admitting a zero-cost proper temporal sequence `C`-colouring. -/
def ZeroCostDegOneTRec (C : ℕ) : Set EncodedTemporalGraph :=
  {𝒢 | 0 < 𝒢.snapshots.length ∧ 𝒢.toTemporalGraph.MaxSnapshotDegree 1 ∧
    ∃ Ψ : TemporalColoring 𝒢.toTemporalGraph (Fin C), Ψ.cost = 0}

/-- Membership characterization for `ZeroCostDegOneTRec`. -/
theorem mem_zeroCostDegOneTRec_iff {C : ℕ} {𝒢 : EncodedTemporalGraph} :
    𝒢 ∈ ZeroCostDegOneTRec C ↔
      0 < 𝒢.snapshots.length ∧ 𝒢.toTemporalGraph.MaxSnapshotDegree 1 ∧
        ∃ Ψ : TemporalColoring 𝒢.toTemporalGraph (Fin C), Ψ.cost = 0 :=
  Iff.rfl

/-- Restricted bipartite decision problem of Theorem 1 (`thm:alw-bip_hardness`,
`main.tex:227–231`): lifetime-`2` temporal graphs whose snapshots are disjoint unions of paths,
admitting a proper temporal sequence `2`-colouring of cost at most `B`. -/
def TwoTRecPathsLifetimeTwo : Set CTRecInstance :=
  {x | x.1.snapshots.length = 2 ∧ x.1.toTemporalGraph.IsAlwaysDisjointUnionOfPaths ∧
    ∃ Ψ : TemporalColoring x.1.toTemporalGraph Bool, Ψ.cost ≤ x.2}

/-- Membership characterization for `TwoTRecPathsLifetimeTwo`. -/
theorem mem_twoTRecPathsLifetimeTwo_iff {x : CTRecInstance} :
    x ∈ TwoTRecPathsLifetimeTwo ↔
      x.1.snapshots.length = 2 ∧ x.1.toTemporalGraph.IsAlwaysDisjointUnionOfPaths ∧
        ∃ Ψ : TemporalColoring x.1.toTemporalGraph Bool, Ψ.cost ≤ x.2 :=
  Iff.rfl

/-- Membership in `CTRec 2` is equivalent to existence of a `Bool`-valued temporal colouring of cost
at most `B`. -/
theorem mem_CTRec_two_iff {x : CTRecInstance} :
    x ∈ CTRec 2 ↔ ∃ Ψ : TemporalColoring x.1.toTemporalGraph Bool, Ψ.cost ≤ x.2 := by
  constructor
  · rintro ⟨Ψ, hcost⟩
    refine ⟨⟨fun t => coloringFin2ToBool (Ψ.color t)⟩, ?_⟩
    refine le_trans ?_ hcost
    rw [TemporalColoring.cost, TemporalColoring.cost, seqCost, seqCost]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [hammingDist, hammingDist]
    refine Finset.card_le_card fun w hw => ?_
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨Finset.mem_univ _, fun heq => hw.2 ?_⟩
    change decide ((Ψ.color ⟨t.1, _⟩) w = 1) = decide ((Ψ.color ⟨t.1 + 1, _⟩) w = 1)
    rw [heq]
  · rintro ⟨Ψ, hcost⟩
    refine ⟨⟨fun t => coloringBoolToFin2 (Ψ.color t)⟩, ?_⟩
    refine le_trans ?_ hcost
    rw [TemporalColoring.cost, TemporalColoring.cost, seqCost, seqCost]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [hammingDist, hammingDist]
    refine Finset.card_le_card fun w hw => ?_
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨Finset.mem_univ _, fun heq => hw.2 ?_⟩
    change (if (Ψ.color ⟨t.1, _⟩) w then (1 : Fin 2) else 0) =
      (if (Ψ.color ⟨t.1 + 1, _⟩) w then (1 : Fin 2) else 0)
    rw [heq]

/-- Instance of decision `MinUnCut`: `(G, k)` (`main.tex:215–217`). -/
abbrev MinUnCutInstance : Type := Cslib.Complexity.Graph × ℕ

/-- Binary encoding of `MinUnCutInstance`. -/
abbrev encMinUnCut : MinUnCutInstance ↪ List Bool :=
  encPair Cslib.Complexity.encGraph encNat

/-- Decision version of `MinUnCut`: does `G.induced` admit a `2`-colouring with at most `k`
monochromatic edges? -/
def MinUnCut : Set MinUnCutInstance :=
  {x | ∃ c : {w // w ∈ x.1.vertices} → Bool, monoEdgeCount x.1.induced c ≤ x.2}

/-- Membership characterization for `MinUnCut`. -/
theorem mem_MinUnCut_iff {x : MinUnCutInstance} :
    x ∈ MinUnCut ↔ ∃ c : {w // w ∈ x.1.vertices} → Bool, monoEdgeCount x.1.induced c ≤ x.2 :=
  Iff.rfl

/-- Minimization-problem view of `MinUnCut` over `Cslib.Complexity.Graph` with vertex-list
bipartition witnesses. -/
@[expose] noncomputable def minUnCutProblem :
    Cslib.Complexity.MinOptProblem Cslib.Complexity.Graph (List ℕ) where
  IsValid _ := True
  Feasible _ _ := True
  cost G S := (monoEdgeCount G.induced (fun w => decide (w.1 ∈ S)) : ℝ)
  opt G := (minUnCutCost G.induced : ℝ)
  opt_le G S _ _ := by exact_mod_cast minUnCutCost_le G.induced _
  exists_opt G _ := by
    obtain ⟨c, hc⟩ := exists_coloring_monoEdgeCount_eq_minUnCutCost G.induced
    let S : List ℕ := G.distinctVertices.filter fun w =>
      if hw : w ∈ G.vertices then c ⟨w, hw⟩ else false
    refine ⟨S, trivial, ?_⟩
    have hfun : (fun w : {w // w ∈ G.vertices} => decide (w.1 ∈ S)) = c := by
      funext ⟨w, hw⟩
      simp only [S, List.mem_filter, Cslib.Complexity.Graph.mem_distinctVertices, hw, dite_true,
        true_and]
      cases c ⟨w, hw⟩ <;> rfl
    exact_mod_cast (congrArg (monoEdgeCount G.induced) hfun).trans hc

/-- Cost projection of `minUnCutProblem`. -/
theorem minUnCutProblem_cost (G : Cslib.Complexity.Graph) (S : List ℕ) :
    minUnCutProblem.cost G S = (monoEdgeCount G.induced (fun w => decide (w.1 ∈ S)) : ℝ) := rfl

/-- Optimum projection of `minUnCutProblem`. -/
theorem minUnCutProblem_opt (G : Cslib.Complexity.Graph) :
    minUnCutProblem.opt G = (minUnCutCost G.induced : ℝ) := rfl

/-- Whether a list of vertex-colour-class lists `S : List (List ℕ)` encodes a proper temporal
sequence `2`-colouring of `𝒢 : EncodedTemporalGraph`. -/
def EncodedTemporalGraph.IsFeasibleTwoColoring (𝒢 : EncodedTemporalGraph)
    (S : List (List ℕ)) : Prop :=
  S.length = 𝒢.snapshots.length ∧
    ∀ t : Fin 𝒢.snapshots.length, ∀ u v : {w // w ∈ 𝒢.vertices},
      (𝒢.toTemporalGraph.snapshot t).Adj u v →
        decide (u.1 ∈ S.getD t.1 []) ≠ decide (v.1 ∈ S.getD t.1 [])

/-- Characterization of `EncodedTemporalGraph.IsFeasibleTwoColoring`. -/
theorem EncodedTemporalGraph.isFeasibleTwoColoring_iff (𝒢 : EncodedTemporalGraph)
    (S : List (List ℕ)) :
    𝒢.IsFeasibleTwoColoring S ↔
      S.length = 𝒢.snapshots.length ∧
        ∀ t : Fin 𝒢.snapshots.length, ∀ u v : {w // w ∈ 𝒢.vertices},
          (𝒢.toTemporalGraph.snapshot t).Adj u v →
            decide (u.1 ∈ S.getD t.1 []) ≠ decide (v.1 ∈ S.getD t.1 []) :=
  Iff.rfl

/-- The recolouring cost of a vertex-list encoded temporal `2`-colouring `S`. -/
def EncodedTemporalGraph.twoColoringListCost (𝒢 : EncodedTemporalGraph)
    (S : List (List ℕ)) : ℕ :=
  seqCost (fun (t : Fin 𝒢.snapshots.length) (w : {w // w ∈ 𝒢.vertices}) =>
    decide (w.1 ∈ S.getD t.1 []))

/-- Expansion of `EncodedTemporalGraph.twoColoringListCost` in terms of `seqCost`. -/
theorem EncodedTemporalGraph.twoColoringListCost_eq_seqCost (𝒢 : EncodedTemporalGraph)
    (S : List (List ℕ)) :
    𝒢.twoColoringListCost S =
      seqCost (fun (t : Fin 𝒢.snapshots.length) (w : {w // w ∈ 𝒢.vertices}) =>
        decide (w.1 ∈ S.getD t.1 [])) := by
  rfl

/-- Convert a feasible `List (List ℕ)` witness into a `TemporalColoring 𝒢.toTemporalGraph Bool`. -/
def EncodedTemporalGraph.IsFeasibleTwoColoring.toTemporalColoring {𝒢 : EncodedTemporalGraph}
    {S : List (List ℕ)} (hS : 𝒢.IsFeasibleTwoColoring S) :
    TemporalColoring 𝒢.toTemporalGraph Bool where
  color t := SimpleGraph.Coloring.mk (fun w => decide (w.1 ∈ S.getD t.1 []))
    (fun {u v} huv => hS.2 t u v huv)

/-- Evaluation of `IsFeasibleTwoColoring.toTemporalColoring` at snapshot `t` and vertex `w`. -/
theorem EncodedTemporalGraph.IsFeasibleTwoColoring.toTemporalColoring_color
    {𝒢 : EncodedTemporalGraph} {S : List (List ℕ)} (hS : 𝒢.IsFeasibleTwoColoring S)
    (t : Fin 𝒢.snapshots.length) (w : {v // v ∈ 𝒢.vertices}) :
    hS.toTemporalColoring.color t w = decide (w.1 ∈ S.getD t.1 []) := by
  rfl

/-- The list-encoded cost coincides with `TemporalColoring.cost`. -/
theorem EncodedTemporalGraph.IsFeasibleTwoColoring.cost_toTemporalColoring
    {𝒢 : EncodedTemporalGraph} {S : List (List ℕ)} (hS : 𝒢.IsFeasibleTwoColoring S) :
    hS.toTemporalColoring.cost = 𝒢.twoColoringListCost S := by
  rfl

/-- Encode a `TemporalColoring 𝒢.toTemporalGraph Bool` as a `List (List ℕ)`. -/
def EncodedTemporalGraph.encodeTwoColoring (𝒢 : EncodedTemporalGraph)
    (Ψ : TemporalColoring 𝒢.toTemporalGraph Bool) : List (List ℕ) :=
  List.ofFn fun t : Fin 𝒢.snapshots.length =>
    𝒢.vertices.filter fun w => if hw : w ∈ 𝒢.vertices then Ψ.color t ⟨w, hw⟩ else false

/-- `encodeTwoColoring` produces a feasible list witness with identical cost. -/
theorem EncodedTemporalGraph.isFeasibleTwoColoring_encodeTwoColoring (𝒢 : EncodedTemporalGraph)
    (Ψ : TemporalColoring 𝒢.toTemporalGraph Bool) :
    𝒢.IsFeasibleTwoColoring (𝒢.encodeTwoColoring Ψ) ∧
      𝒢.twoColoringListCost (𝒢.encodeTwoColoring Ψ) = Ψ.cost := by
  have hmem : ∀ (t : Fin 𝒢.snapshots.length) (w : {w // w ∈ 𝒢.vertices}),
      decide (w.1 ∈ (𝒢.encodeTwoColoring Ψ).getD t.1 []) = Ψ.color t w := by
    intro t ⟨w, hw⟩
    have hlt : t.1 < (𝒢.encodeTwoColoring Ψ).length := by simp [encodeTwoColoring]
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [encodeTwoColoring, List.getElem_ofFn, List.mem_filter, hw, dite_true, true_and]
    cases Ψ.color t ⟨w, hw⟩ <;> rfl
  refine ⟨⟨by simp [encodeTwoColoring], fun t u v huv => ?_⟩, ?_⟩
  · rw [hmem t u, hmem t v]
    exact (Ψ.color t).valid huv
  · rw [twoColoringListCost, TemporalColoring.cost]
    congr 1
    funext t w
    exact hmem t w

/-- Minimization-problem view of `2-TRec` on always-bipartite temporal graphs. -/
@[expose] noncomputable def minTwoTRecProblem :
    Cslib.Complexity.MinOptProblem EncodedTemporalGraph (List (List ℕ)) where
  IsValid 𝒢 := 𝒢.toTemporalGraph.IsAlwaysBipartite
  Feasible := EncodedTemporalGraph.IsFeasibleTwoColoring
  cost 𝒢 S := (𝒢.twoColoringListCost S : ℝ)
  opt 𝒢 := (𝒢.toTemporalGraph.minCost Bool : ℝ)
  opt_le 𝒢 S _ hS := by
    exact_mod_cast (𝒢.toTemporalGraph.minCost_le hS.toTemporalColoring)
  exists_opt 𝒢 h𝒢 := by
    obtain ⟨Ψ, hΨ, -⟩ :=
      𝒢.toTemporalGraph.exists_temporalColoring_cost_eq_minCost
        (TemporalGraph.nonempty_temporalColoring_bool h𝒢)
    obtain ⟨hfeas, hcost⟩ := 𝒢.isFeasibleTwoColoring_encodeTwoColoring Ψ
    exact ⟨𝒢.encodeTwoColoring Ψ, hfeas, by exact_mod_cast hcost.trans hΨ⟩

/-- Cost projection of `minTwoTRecProblem`. -/
theorem minTwoTRecProblem_cost (𝒢 : EncodedTemporalGraph) (S : List (List ℕ)) :
    minTwoTRecProblem.cost 𝒢 S = (𝒢.twoColoringListCost S : ℝ) := rfl

/-- Optimum projection of `minTwoTRecProblem`. -/
theorem minTwoTRecProblem_opt (𝒢 : EncodedTemporalGraph) :
    minTwoTRecProblem.opt 𝒢 = (𝒢.toTemporalGraph.minCost Bool : ℝ) := rfl

/-- Minimization-problem view of `2-TRec` restricted to lifetime-`2` disjoint unions of paths
(Theorem 1, `thm:alw-bip_hardness`). -/
@[expose] noncomputable def minTwoTRecPathsProblem :
    Cslib.Complexity.MinOptProblem EncodedTemporalGraph (List (List ℕ)) where
  IsValid 𝒢 := 𝒢.snapshots.length = 2 ∧ 𝒢.toTemporalGraph.IsAlwaysDisjointUnionOfPaths
  Feasible := EncodedTemporalGraph.IsFeasibleTwoColoring
  cost 𝒢 S := (𝒢.twoColoringListCost S : ℝ)
  opt 𝒢 := (𝒢.toTemporalGraph.minCost Bool : ℝ)
  opt_le 𝒢 S _ hS := by
    exact_mod_cast (𝒢.toTemporalGraph.minCost_le hS.toTemporalColoring)
  exists_opt 𝒢 h𝒢 := by
    obtain ⟨Ψ, hΨ, -⟩ :=
      𝒢.toTemporalGraph.exists_temporalColoring_cost_eq_minCost
        (TemporalGraph.nonempty_temporalColoring_bool h𝒢.2.isAlwaysBipartite)
    obtain ⟨hfeas, hcost⟩ := 𝒢.isFeasibleTwoColoring_encodeTwoColoring Ψ
    exact ⟨𝒢.encodeTwoColoring Ψ, hfeas, by exact_mod_cast hcost.trans hΨ⟩

/-- Cost projection of `minTwoTRecPathsProblem`. -/
theorem minTwoTRecPathsProblem_cost (𝒢 : EncodedTemporalGraph) (S : List (List ℕ)) :
    minTwoTRecPathsProblem.cost 𝒢 S = (𝒢.twoColoringListCost S : ℝ) := rfl

/-- Optimum projection of `minTwoTRecPathsProblem`. -/
theorem minTwoTRecPathsProblem_opt (𝒢 : EncodedTemporalGraph) :
    minTwoTRecPathsProblem.opt 𝒢 = (𝒢.toTemporalGraph.minCost Bool : ℝ) := rfl

end Papers.arxiv_2511_20338
