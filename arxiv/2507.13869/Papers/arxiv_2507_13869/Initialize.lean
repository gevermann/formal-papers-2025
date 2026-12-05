module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avi Kadria, Liam Roditty, Aaron Sidford,
   Virginia Vassilevska Williams, Uri Zwick, "Improved girth approximation in weighted
   undirected graphs", arXiv:2507.13869, https://arxiv.org/abs/2507.13869. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2507_13869.Defs
public import Papers.arxiv_2507_13869.RangeTree

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Multi-Source Dijkstra and Graph Initialization (`arXiv:2507.13869`)

Implements multi-source Dijkstra, adjacency-list preprocessing, Algorithm 1 (`Initialize(G, k)`,
`main.tex:334-374`), and the `Next(u, v)` cluster-edge iterator (`main.tex:459-487`) inside
`Cslib.Algorithms.Lean.TimeM ℕ`. Proves exactness of distances, pivots, shortest-path trees,
sorted cluster-edge enumeration, and Lemma `L-Init` (`main.tex:367-373`).

## Main definitions

- `edgeCount`: number of edges `m = |E|` of a finite simple graph.
- `DijkstraResult`, `multiSourceDijkstra`: `O(m + n log n)` multi-source shortest paths.
- `shiftedLength`: shifted edge weight `ℓ_i(v, w) = ℓ(v, w) - δ(w, A_{i+1}) ∈ WithBot ℝ`.
- `InitializedGraph`, `initializeAlgo`: Algorithm 1 (`Initialize(G, k)`).
- `nextClusterEdge`: `Next(u, v)` querying `rangeTrees` in `O(log n)` time.

## Main results

- `multiSourceDijkstra_correct`, `multiSourceDijkstra_time_le`.
- `initializeAlgo_correct`: exactness of all preprocessed tables and trees.
- `nextClusterEdge_spec`, `nextClusterEdge_time_le`: exactness and `O(log n)` time of `Next`.
- `initializeAlgo_time_le`, `initializeAlgo_time_le_of_k_le_log`: Lemma `L-Init`
  (`main.tex:367-373`).
-/

public section

namespace Papers.arxiv_2507_13869

open SimpleGraph Cslib.Algorithms.Lean

universe u

/-- Number of edges `m = |E|` of a finite simple graph without requiring a computable `DecidableRel`
instance at call sites. -/
noncomputable def edgeCount {V : Type u} [Fintype V] (G : SimpleGraph V) : ℕ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  G.edgeFinset.card

theorem edgeCount_eq_card_edgeFinset {V : Type u} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] : edgeCount G = G.edgeFinset.card := by
  simp only [edgeCount, SimpleGraph.edgeFinset, Set.toFinset_card, Fintype.card_eq_nat_card]

section MultiSourceDijkstra

/-- Internal state of multi-source Dijkstra from a source set `S ⊆ V`. -/
private structure DijkstraState (V : Type u) where
  settled : Finset V
  dist : V → WithTop ℝ
  pivot : V → Option V
  parent : V → Option V

/-- Output of multi-source Dijkstra from a source set `S ⊆ V`. -/
structure DijkstraResult (V : Type u) where
  /-- Exact distance `δ(v, S)` for each `v : V`. -/
  dist : V → WithTop ℝ
  /-- Closest source `p ∈ S` (`none` iff `S = ∅`). -/
  pivot : V → Option V
  /-- Predecessor on a shortest path from `pivot v` to `v` (`none` at sources or when `S = ∅`). -/
  parent : V → Option V

section RelaxHelpers

variable {V : Type u} [DecidableEq V]

/-- Relax all outgoing edges of `u` along `nbrs`, charging `1` tick per neighbor. -/
private noncomputable def relaxNeighbors (W : WeightedGraph V) (u : V)
    (st : DijkstraState V) (nbrs : List V) : TimeM ℕ (DijkstraState V) :=
  match nbrs with
  | [] => pure st
  | w :: ws =>
    do
      TimeM.tick 1
      let st' :=
        let _ := Classical.dec (st.dist u + (W.weight s(u, w) : WithTop ℝ) < st.dist w)
        if st.dist u + (W.weight s(u, w) : WithTop ℝ) < st.dist w then
          { st with
            dist := fun x ↦
              if x = w then st.dist u + (W.weight s(u, w) : WithTop ℝ) else st.dist x
            pivot := fun x ↦ if x = w then st.pivot u else st.pivot x
            parent := fun x ↦ if x = w then some u else st.parent x }
        else st
      relaxNeighbors W u st' ws

private lemma relaxNeighbors_time (W : WeightedGraph V) (u : V)
    (st : DijkstraState V) (nbrs : List V) :
    (relaxNeighbors W u st nbrs).time = nbrs.length := by
  induction nbrs generalizing st with
  | nil => simp [relaxNeighbors]
  | cons w ws ih =>
    simp only [relaxNeighbors, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    rw [ih]
    omega

private lemma relaxNeighbors_settled (W : WeightedGraph V) (u : V)
    (st : DijkstraState V) (nbrs : List V) :
    (relaxNeighbors W u st nbrs).ret.settled = st.settled := by
  induction nbrs generalizing st with
  | nil => rfl
  | cons w ws ih =>
    unfold relaxNeighbors
    simp only [TimeM.ret_bind]
    rw [ih]
    split_ifs <;> rfl

/-- Invariant holding during relaxation of the newly settled vertex `u`. -/
private structure DijkstraPreInv (W : WeightedGraph V) (S prevSettled : Finset V)
    (st : DijkstraState V) : Prop where
  prev_sub : prevSettled ⊆ st.settled
  dist_ge : ∀ v : V, distToSet W S v ≤ st.dist v
  dist_le_source : ∀ v ∈ S, st.dist v = (0 : ℝ)
  settled_exact : ∀ v ∈ st.settled, st.dist v = distToSet W S v
  prev_relaxed : ∀ x ∈ prevSettled, ∀ y : V, W.graph.Adj x y →
    st.dist y ≤ st.dist x + (W.weight s(x, y) : WithTop ℝ)
  parent_tree : ∀ v : V, st.dist v < ⊤ →
    (v ∈ S ∧ st.dist v = (0 : ℝ) ∧ st.pivot v = some v ∧ st.parent v = none) ∨
    (∃ w : V, w ∈ st.settled ∧ W.graph.Adj w v ∧ st.parent v = some w ∧
      st.pivot v = st.pivot w ∧ st.dist v = st.dist w + (W.weight s(w, v) : WithTop ℝ) ∧
      st.dist w < st.dist v)

private lemma relaxNeighbors_preInv {W : WeightedGraph V} {S prevSettled : Finset V} {u : V}
    {st : DijkstraState V} (hinv : DijkstraPreInv W S prevSettled st) (hu_settled : u ∈ st.settled)
    (nbrs : List V) (hnbrs : ∀ w ∈ nbrs, W.graph.Adj u w) :
    let st' := (relaxNeighbors W u st nbrs).ret
    DijkstraPreInv W S prevSettled st' ∧
    (∀ v : V, st'.dist v ≤ st.dist v) ∧
    (∀ v ∈ st.settled, st'.dist v = st.dist v ∧ st'.pivot v = st.pivot v ∧
      st'.parent v = st.parent v) ∧
    (∀ w ∈ nbrs, st'.dist w ≤ st.dist u + (W.weight s(u, w) : WithTop ℝ)) := by
  induction nbrs generalizing st with
  | nil =>
    refine ⟨hinv, fun _ ↦ le_rfl, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ h ↦ by cases h⟩
  | cons w ws ih =>
    have hadj_uw : W.graph.Adj u w := hnbrs w List.mem_cons_self
    have hws_adj : ∀ z ∈ ws, W.graph.Adj u z := fun z hz ↦ hnbrs z (List.mem_cons_of_mem w hz)
    let st1 : DijkstraState V :=
      let _ := Classical.dec (st.dist u + (W.weight s(u, w) : WithTop ℝ) < st.dist w)
      if st.dist u + (W.weight s(u, w) : WithTop ℝ) < st.dist w then
        { st with
          dist := fun x ↦
            if x = w then st.dist u + (W.weight s(u, w) : WithTop ℝ) else st.dist x
          pivot := fun x ↦ if x = w then st.pivot u else st.pivot x
          parent := fun x ↦ if x = w then some u else st.parent x }
      else st
    have hst1_settled : st1.settled = st.settled := by
      dsimp only [st1]; split_ifs <;> rfl
    have hst1_le : ∀ v : V, st1.dist v ≤ st.dist v := by
      intro v; dsimp only [st1]
      by_cases hlt : st.dist u + (W.weight s(u, w) : WithTop ℝ) < st.dist w
      · simp only [hlt, ite_true]
        by_cases hvw : v = w
        · subst hvw; simp [hlt.le]
        · simp [hvw]
      · simp [hlt]
    have hst1_w_le : st1.dist w ≤ st.dist u + (W.weight s(u, w) : WithTop ℝ) := by
      dsimp only [st1]
      by_cases hlt : st.dist u + (W.weight s(u, w) : WithTop ℝ) < st.dist w
      · simp [hlt]
      · simp only [hlt, ite_false]; exact le_of_not_gt hlt
    have hw_not_settled : st.dist u + (W.weight s(u, w) : WithTop ℝ) < st.dist w →
        w ∉ st.settled := by
      intro hlt hw_in
      have hv_ex := hinv.settled_exact w hw_in
      have hu_ex := hinv.settled_exact u hu_settled
      have htri := distToSet_triangle (W := W) S w u
      have hvu := vertexDist_adj_le W.weight_nonneg hadj_uw.symm
      rw [Sym2.eq_swap] at hvu
      have hle1 : distToSet W S w ≤ distToSet W S u + (W.weight s(u, w) : WithTop ℝ) :=
        htri.trans (add_le_add le_rfl (WithTop.coe_le_coe.mpr hvu))
      rw [hv_ex, hu_ex] at hlt
      exact not_lt_of_ge hle1 hlt
    have hst1_settled_eq : ∀ v ∈ st.settled,
        st1.dist v = st.dist v ∧ st1.pivot v = st.pivot v ∧ st1.parent v = st.parent v := by
      intro v hv
      dsimp only [st1]
      by_cases hlt : st.dist u + (W.weight s(u, w) : WithTop ℝ) < st.dist w
      · have hvw : v ≠ w := fun heq ↦ hw_not_settled hlt (heq ▸ hv)
        simp [hlt, hvw]
      · simp [hlt]
    have hst1_u_eq : st1.dist u = st.dist u := (hst1_settled_eq u hu_settled).1
    have hst1_dist_ge : ∀ v : V, distToSet W S v ≤ st1.dist v := by
      intro v; dsimp only [st1]
      by_cases hlt : st.dist u + (W.weight s(u, w) : WithTop ℝ) < st.dist w
      · simp only [hlt, ite_true]
        by_cases hvw : v = w
        · subst hvw
          simp only [ite_true]
          have htri := distToSet_triangle (W := W) S v u
          have hvu := vertexDist_adj_le W.weight_nonneg hadj_uw.symm
          rw [Sym2.eq_swap] at hvu
          exact htri.trans (add_le_add (hinv.dist_ge u) (WithTop.coe_le_coe.mpr hvu))
        · simp only [hvw, ite_false]; exact hinv.dist_ge v
      · simp only [hlt, ite_false]; exact hinv.dist_ge v
    have hst1_inv : DijkstraPreInv W S prevSettled st1 := by
      refine ⟨hst1_settled.symm ▸ hinv.prev_sub, hst1_dist_ge, ?_, ?_, ?_, ?_⟩
      · intro v hv
        refine le_antisymm ((hst1_le v).trans_eq (hinv.dist_le_source v hv)) ?_
        have hge := hst1_dist_ge v
        rwa [distToSet_self_eq_zero hv] at hge
      · intro v hv
        rw [hst1_settled] at hv
        rw [(hst1_settled_eq v hv).1]
        exact hinv.settled_exact v hv
      · intro x hx y hxy
        have hx' : x ∈ st.settled := hinv.prev_sub hx
        rw [(hst1_settled_eq x hx').1]
        exact (hst1_le y).trans (hinv.prev_relaxed x hx y hxy)
      · intro v hv_lt
        by_cases hlt : st.dist u + (W.weight s(u, w) : WithTop ℝ) < st.dist w
        · by_cases hvw : v = w
          · subst hvw
            right
            have hu_ne_v : u ≠ v := hadj_uw.ne
            have hu_ne_top : st.dist u ≠ ⊤ := by
              intro htop; rw [htop] at hlt; simp at hlt
            obtain ⟨du, hdu⟩ := WithTop.ne_top_iff_exists.mp hu_ne_top
            refine ⟨u, hst1_settled.symm ▸ hu_settled, hadj_uw, ?_, ?_, ?_, ?_⟩
            · simp [st1, hlt]
            · simp [st1, hlt, hu_ne_v]
            · simp [st1, hlt, hu_ne_v]
            · simp only [st1, hlt, ite_true, hu_ne_v, ite_false]
              rw [← hdu, ← WithTop.coe_add, WithTop.coe_lt_coe]
              linarith [W.weight_pos hadj_uw]
          · have hv_lt' : st.dist v < ⊤ := by simpa [st1, hlt, hvw] using hv_lt
            rcases hinv.parent_tree v hv_lt' with hsrc | ⟨x, hx_set, hxv, hpar, hpiv, hdeq, hlt_x⟩
            · left
              simpa [st1, hlt, hvw] using hsrc
            · right
              have hxw : x ≠ w := fun heq ↦ hw_not_settled hlt (heq ▸ hx_set)
              refine ⟨x, hst1_settled.symm ▸ hx_set, hxv, ?_, ?_, ?_, ?_⟩
              · simp [st1, hlt, hvw, hpar]
              · simp [st1, hlt, hvw, hxw, hpiv]
              · simp [st1, hlt, hvw, hxw, hdeq]
              · simp [st1, hlt, hvw, hxw, hlt_x]
        · have hv_lt' : st.dist v < ⊤ := by simpa [st1, hlt] using hv_lt
          have hst1_eq : st1 = st := by dsimp only [st1]; simp [hlt]
          rw [hst1_eq]
          exact hinv.parent_tree v hv_lt'
    have hrec := ih hst1_inv (hst1_settled.symm ▸ hu_settled) hws_adj
    rcases hrec with ⟨hinv_f, hle_f, hset_f, hws_f⟩
    refine ⟨hinv_f, fun v ↦ (hle_f v).trans (hst1_le v), fun v hv ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hset_f v (hst1_settled.symm ▸ hv)
      obtain ⟨h1', h2', h3'⟩ := hst1_settled_eq v hv
      exact ⟨h1.trans h1', h2.trans h2', h3.trans h3'⟩
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact (hle_f z).trans hst1_w_le
      · exact (hws_f z hz').trans_eq (by rw [hst1_u_eq])

end RelaxHelpers

variable {V : Type u} [Fintype V] [LinearOrder V]

/-- Pick an unsettled vertex minimizing tentative distance `st.dist` (lexicographically). -/
private noncomputable def pickMinUnsettled (st : DijkstraState V)
    (h : (Finset.univ \ st.settled).Nonempty) : V :=
  let rem := Finset.univ \ st.settled
  let m := rem.inf st.dist
  let mins := rem.filter fun v ↦ st.dist v = m
  have hmins : mins.Nonempty := by
    obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_inf rem h st.dist
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, heq.symm⟩⟩
  mins.min' hmins

private lemma pickMinUnsettled_mem (st : DijkstraState V)
    (h : (Finset.univ \ st.settled).Nonempty) :
    pickMinUnsettled st h ∈ Finset.univ \ st.settled := by
  unfold pickMinUnsettled
  set rem := Finset.univ \ st.settled
  set m := rem.inf st.dist
  have hmem := Finset.min'_mem (rem.filter fun v ↦ st.dist v = m) (by
    obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_inf rem h st.dist
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, heq.symm⟩⟩)
  exact (Finset.mem_filter.mp hmem).1

private lemma pickMinUnsettled_le (st : DijkstraState V)
    (h : (Finset.univ \ st.settled).Nonempty) {v : V} (hv : v ∉ st.settled) :
    st.dist (pickMinUnsettled st h) ≤ st.dist v := by
  unfold pickMinUnsettled
  set rem := Finset.univ \ st.settled
  set m := rem.inf st.dist
  have hmem := Finset.min'_mem (rem.filter fun x ↦ st.dist x = m) (by
    obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_inf rem h st.dist
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, heq.symm⟩⟩)
  have heq : st.dist _ = m := (Finset.mem_filter.mp hmem).2
  rw [heq]
  exact Finset.inf_le (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)

/-- One main loop iteration of multi-source Dijkstra: extract-min (`logBound n` ticks) and relax
all outgoing edges (`deg u` ticks). -/
private noncomputable def dijkstraStep (W : WeightedGraph V) (adjList : V → List V)
    (st : DijkstraState V) : TimeM ℕ (DijkstraState V) :=
  if h : (Finset.univ \ st.settled).Nonempty then
    do
      TimeM.tick (logBound (Fintype.card V))
      let u := pickMinUnsettled st h
      let st1 := { st with settled := insert u st.settled }
      relaxNeighbors W u st1 (adjList u)
  else
    pure st

private lemma dijkstraStep_exact {W : WeightedGraph V} {S : Finset V} {st : DijkstraState V}
    (hinv : DijkstraPreInv W S st.settled st) (h : (Finset.univ \ st.settled).Nonempty) :
    st.dist (pickMinUnsettled st h) = distToSet W S (pickMinUnsettled st h) := by
  classical
  set u := pickMinUnsettled st h
  have hu_not : u ∉ st.settled := (Finset.mem_sdiff.mp (pickMinUnsettled_mem st h)).2
  refine le_antisymm ?_ (hinv.dist_ge u)
  by_cases hS : S.Nonempty
  · obtain ⟨s, hs, hdist_s⟩ := exists_mem_distToSet_eq (W := W) hS u
    obtain ⟨p, -, hp_len⟩ := exists_isPath_walkLength_eq_vertexDist
      (G := W.graph) (w := W.weight) W.weight_nonneg (W.connected s u)
    have hkey : ∀ {a b : V} (q : W.graph.Walk a b), b ∉ st.settled →
        st.dist u ≤ st.dist a + (walkLength W.weight q : WithTop ℝ) := by
      intro a b q hb
      induction q with
      | nil =>
        rw [walkLength_nil, WithTop.coe_zero, add_zero]
        exact pickMinUnsettled_le st h hb
      | @cons x y z hadj q' ih =>
        by_cases hx : x ∈ st.settled
        · have hy_le := hinv.prev_relaxed x hx y hadj
          have hih := ih hb
          rw [walkLength_cons, WithTop.coe_add]
          calc st.dist u
              ≤ st.dist y + (walkLength W.weight q' : WithTop ℝ) := hih
            _ ≤ (st.dist x + (W.weight s(x, y) : WithTop ℝ)) +
                  (walkLength W.weight q' : WithTop ℝ) := add_le_add hy_le le_rfl
            _ = st.dist x + ((W.weight s(x, y) : WithTop ℝ) +
                  (walkLength W.weight q' : WithTop ℝ)) := add_assoc _ _ _
        · have hux := pickMinUnsettled_le st h hx
          have hnn : (0 : WithTop ℝ) ≤ (walkLength W.weight (Walk.cons hadj q') : WithTop ℝ) :=
            WithTop.coe_le_coe.mpr (walkLength_nonneg W.weight W.weight_nonneg _)
          calc st.dist u ≤ st.dist x := hux
            _ = st.dist x + (0 : WithTop ℝ) := (add_zero _).symm
            _ ≤ st.dist x + (walkLength W.weight (Walk.cons hadj q') : WithTop ℝ) :=
                add_le_add le_rfl hnn
    have hfinal := hkey p hu_not
    rw [hinv.dist_le_source s hs, ← WithTop.coe_add, zero_add, hp_len,
      vertexDist_comm s u, hdist_s] at hfinal
    exact hfinal
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, distToSet_empty]
    exact le_top

/-- Multi-source Dijkstra loop running for `steps` iterations. -/
private noncomputable def dijkstraLoop (W : WeightedGraph V) (adjList : V → List V) :
    ℕ → DijkstraState V → TimeM ℕ (DijkstraState V)
  | 0, st => pure st
  | n + 1, st => dijkstraStep W adjList st >>= dijkstraLoop W adjList n

private lemma dijkstraLoop_settled_subset (W : WeightedGraph V) (adjList : V → List V) :
    ∀ (t : ℕ) (st : DijkstraState V), st.settled ⊆ (dijkstraLoop W adjList t st).ret.settled
  | 0, _ => Finset.Subset.rfl
  | t + 1, st => by
    simp only [dijkstraLoop, TimeM.ret_bind]
    have h1 : st.settled ⊆ (dijkstraStep W adjList st).ret.settled := by
      unfold dijkstraStep
      split_ifs with h1'
      · simp only [TimeM.ret_bind]
        rw [relaxNeighbors_settled]
        exact Finset.subset_insert _ _
      · exact Finset.Subset.rfl
    exact h1.trans (dijkstraLoop_settled_subset W adjList t _)

/-- Multi-source Dijkstra from source set `S ⊆ V` using adjacency lists `adjList`. -/
noncomputable def multiSourceDijkstra (W : WeightedGraph V) (adjList : V → List V)
    (S : Finset V) : TimeM ℕ (DijkstraResult V) :=
  do
    TimeM.tick (Fintype.card V)
    let initSt : DijkstraState V :=
      { settled := ∅
        dist := fun v ↦ if v ∈ S then (0 : ℝ) else ⊤
        pivot := fun v ↦ if v ∈ S then some v else none
        parent := fun _ ↦ none }
    let finalSt ← dijkstraLoop W adjList (Fintype.card V) initSt
    pure ⟨finalSt.dist, finalSt.pivot, finalSt.parent⟩

/-- Reconstruct a concrete shortest walk from `p` to `v` using strictly-decreasing shortest-path
parent pointers (`parent v`). -/
theorem exists_shortest_walk_of_parent_tree {V' : Type u} [Finite V'] {W : WeightedGraph V'}
    {S : Finset V'} {dist : V' → WithTop ℝ} {pivot parent : V' → Option V'}
    (htree : ∀ v : V', dist v < ⊤ →
      (v ∈ S ∧ dist v = (0 : ℝ) ∧ pivot v = some v ∧ parent v = none) ∨
      (∃ w : V', W.graph.Adj w v ∧ parent v = some w ∧ pivot v = pivot w ∧
        dist v = dist w + (W.weight s(w, v) : WithTop ℝ) ∧ dist w < dist v)) :
    ∀ v : V', dist v < ⊤ →
      ∃ (p : V') (q : W.graph.Walk p v),
        p ∈ S ∧ pivot v = some p ∧ (walkLength W.weight q : WithTop ℝ) = dist v ∧
        (parent v = none → p = v ∧ q.Nil) ∧
        (∀ w : V', parent v = some w →
          ∃ (hw : W.graph.Adj w v) (q' : W.graph.Walk p w), q = q'.concat hw) := by
  classical
  let _ := Fintype.ofFinite V'
  have hgen : ∀ (k : ℕ) (v : V'), dist v < ⊤ →
      (Finset.univ.filter fun x : V' ↦ dist x < dist v).card ≤ k →
      ∃ (p : V') (q : W.graph.Walk p v),
        p ∈ S ∧ pivot v = some p ∧ (walkLength W.weight q : WithTop ℝ) = dist v ∧
        (parent v = none → p = v ∧ q.Nil) ∧
        (∀ w : V', parent v = some w →
          ∃ (hw : W.graph.Adj w v) (q' : W.graph.Walk p w), q = q'.concat hw) := by
    intro k
    induction k with
    | zero =>
      intro v hv_lt hcard
      rcases htree v hv_lt with ⟨hvS, h0, hpiv, hpar⟩ | ⟨w, _, _, _, _, hlt_w⟩
      · refine ⟨v, .nil, hvS, hpiv, by simp [h0], fun _ ↦ ⟨rfl, .nil⟩,
          fun w hw ↦ by rw [hpar] at hw; cases hw⟩
      · exfalso
        have hmem : w ∈ Finset.univ.filter fun x : V' ↦ dist x < dist v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, hlt_w⟩
        have hpos : 0 < (Finset.univ.filter fun x : V' ↦ dist x < dist v).card :=
          Finset.card_pos.mpr ⟨w, hmem⟩
        omega
    | succ k ih =>
      intro v hv_lt hcard
      rcases htree v hv_lt with ⟨hvS, h0, hpiv, hpar⟩ | ⟨w, hwv, hpar, hpiv, hdeq, hlt_w⟩
      · refine ⟨v, .nil, hvS, hpiv, by simp [h0], fun _ ↦ ⟨rfl, .nil⟩,
          fun w hw ↦ by rw [hpar] at hw; cases hw⟩
      · have hw_lt_top : dist w < ⊤ := lt_trans hlt_w hv_lt
        have hssub : (Finset.univ.filter fun x : V' ↦ dist x < dist w) ⊂
            (Finset.univ.filter fun x : V' ↦ dist x < dist v) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact lt_trans hx hlt_w
          · have hmem : w ∈ Finset.univ.filter fun x : V' ↦ dist x < dist v :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ w, hlt_w⟩
            rw [← heq, Finset.mem_filter] at hmem
            exact lt_irrefl _ hmem.2
        have hcard_w : (Finset.univ.filter fun x : V' ↦ dist x < dist w).card ≤ k := by
          have := Finset.card_lt_card hssub; omega
        obtain ⟨p, q', hpS, hpiv_w, hq'_len, -, -⟩ := ih w hw_lt_top hcard_w
        refine ⟨p, q'.concat hwv, hpS, hpiv.trans hpiv_w, ?_, ?_, ?_⟩
        · rw [Walk.concat_eq_append, walkLength_append, walkLength_toWalk, WithTop.coe_add,
            hq'_len, hdeq]
        · intro hnone; rw [hpar] at hnone; cases hnone
        · intro w' hw'
          rw [hpar, Option.some.injEq] at hw'
          subst hw'
          exact ⟨hwv, q', rfl⟩
  intro v hv_lt
  exact hgen (Fintype.card V') v hv_lt (Finset.card_filter_le _ _)

/-- Correctness of `multiSourceDijkstra`: exact `δ(v, S)`, valid pivots `p ∈ S`, and strictly
decreasing shortest-path parent pointers. -/
theorem multiSourceDijkstra_correct (W : WeightedGraph V) (adjList : V → List V)
    (hadj : ∀ u w : V, w ∈ adjList u ↔ W.graph.Adj u w) (S : Finset V) :
    let res := (multiSourceDijkstra W adjList S).ret
    (∀ v : V, res.dist v = distToSet W S v) ∧
    (∀ v : V, res.dist v < ⊤ →
      (v ∈ S ∧ res.dist v = (0 : ℝ) ∧ res.pivot v = some v ∧ res.parent v = none) ∨
      (∃ w : V, W.graph.Adj w v ∧ res.parent v = some w ∧ res.pivot v = res.pivot w ∧
        res.dist v = res.dist w + (W.weight s(w, v) : WithTop ℝ) ∧ res.dist w < res.dist v)) ∧
    (∀ v p : V, res.pivot v = some p → p ∈ S ∧
      (vertexDist W.graph W.weight p v : WithTop ℝ) = res.dist v) ∧
    (S.Nonempty → ∀ v : V, (res.pivot v).isSome) := by
  let initSt : DijkstraState V :=
    { settled := ∅
      dist := fun v ↦ if v ∈ S then (0 : ℝ) else ⊤
      pivot := fun v ↦ if v ∈ S then some v else none
      parent := fun _ ↦ none }
  have hinit_inv : DijkstraPreInv W S initSt.settled initSt := by
    refine ⟨Finset.Subset.rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro v; dsimp only [initSt]; split_ifs with hv
      · rw [distToSet_self_eq_zero hv]
      · exact le_top
    · intro v hv; simp [initSt, hv]
    · intro v hv; simp [initSt] at hv
    · intro u hu; simp [initSt] at hu
    · intro v hv_lt; dsimp only [initSt] at hv_lt ⊢
      split_ifs at hv_lt with hv
      · exact Or.inl ⟨hv, by simp [hv], by simp [hv], rfl⟩
      · exact absurd hv_lt (lt_irrefl _)
  have hstep_inv : ∀ st : DijkstraState V, DijkstraPreInv W S st.settled st →
      let st' := (dijkstraStep W adjList st).ret
      DijkstraPreInv W S st'.settled st' ∧
      (st.settled.card < Fintype.card V → st'.settled.card = st.settled.card + 1) ∧
      (st.settled.card = Fintype.card V → st'.settled = st.settled) := by
    intro st hinv
    unfold dijkstraStep
    by_cases hrem : (Finset.univ \ st.settled).Nonempty
    · simp only [hrem, dite_true, TimeM.ret_bind]
      set u := pickMinUnsettled st hrem
      have hu_not : u ∉ st.settled := (Finset.mem_sdiff.mp (pickMinUnsettled_mem st hrem)).2
      have hu_ex : st.dist u = distToSet W S u := dijkstraStep_exact hinv hrem
      let st1 : DijkstraState V := { st with settled := insert u st.settled }
      have hst1_pre : DijkstraPreInv W S st.settled st1 := by
        refine ⟨Finset.subset_insert u st.settled, hinv.dist_ge, hinv.dist_le_source, ?_,
          hinv.prev_relaxed, ?_⟩
        · intro v hv
          simp only [st1, Finset.mem_insert] at hv
          rcases hv with rfl | hv'
          · exact hu_ex
          · exact hinv.settled_exact v hv'
        · intro v hv_lt
          rcases hinv.parent_tree v hv_lt with h1 | ⟨w, hw, h2, h3, h4, h5, h6⟩
          · exact Or.inl h1
          · exact Or.inr ⟨w, Finset.mem_insert_of_mem hw, h2, h3, h4, h5, h6⟩
      have hrel := relaxNeighbors_preInv hst1_pre (Finset.mem_insert_self u st.settled)
        (adjList u) (fun w hw ↦ (hadj u w).mp hw)
      rcases hrel with ⟨hinv_f, -, hset_f, hu_rel⟩
      have hset_eq : (relaxNeighbors W u st1 (adjList u)).ret.settled = insert u st.settled :=
        relaxNeighbors_settled W u st1 (adjList u)
      have hu_eq : (relaxNeighbors W u st1 (adjList u)).ret.dist u = st.dist u :=
        (hset_f u (Finset.mem_insert_self u st.settled)).1
      have hfull : DijkstraPreInv W S (relaxNeighbors W u st1 (adjList u)).ret.settled
          (relaxNeighbors W u st1 (adjList u)).ret := by
        refine ⟨Finset.Subset.rfl, hinv_f.dist_ge, hinv_f.dist_le_source, hinv_f.settled_exact,
          ?_, hinv_f.parent_tree⟩
        intro x hx y hxy
        rw [hset_eq, Finset.mem_insert] at hx
        rcases hx with rfl | hx'
        · rw [hu_eq]; exact hu_rel y ((hadj u y).mpr hxy)
        · exact hinv_f.prev_relaxed x hx' y hxy
      refine ⟨hfull, fun _ ↦ ?_, fun hfull_card ↦ ?_⟩
      · rw [hset_eq, Finset.card_insert_of_notMem hu_not]
      · exfalso
        have huniv : st.settled = Finset.univ := Finset.eq_univ_of_card st.settled hfull_card
        rw [huniv, Finset.sdiff_self] at hrem
        exact Finset.not_nonempty_empty hrem
    · simp only [hrem, dite_false, TimeM.ret_pure]
      refine ⟨hinv, fun hlt ↦ ?_, fun _ ↦ trivial⟩
      exfalso
      have hne : st.settled ≠ Finset.univ := fun heq ↦ by
        rw [heq, Finset.card_univ] at hlt; exact lt_irrefl _ hlt
      obtain ⟨v, _, hv_not⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr hne)
      exact hrem ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not⟩⟩
  have hloop : ∀ (t : ℕ) (st : DijkstraState V), DijkstraPreInv W S st.settled st →
      DijkstraPreInv W S (dijkstraLoop W adjList t st).ret.settled
        (dijkstraLoop W adjList t st).ret ∧
      (dijkstraLoop W adjList t st).ret.settled.card =
        min (Fintype.card V) (st.settled.card + t) := by
    intro t
    induction t with
    | zero =>
      intro st hinv
      refine ⟨hinv, ?_⟩
      simp only [dijkstraLoop, TimeM.ret_pure, add_zero]
      exact (Nat.min_eq_right (Finset.card_le_univ st.settled)).symm
    | succ t ih =>
      intro st hinv
      obtain ⟨hinv1, hinc, hstay⟩ := hstep_inv st hinv
      obtain ⟨hinv2, hcard2⟩ := ih _ hinv1
      simp only [dijkstraLoop, TimeM.ret_bind]
      refine ⟨hinv2, ?_⟩
      rw [hcard2]
      by_cases hlt : st.settled.card < Fintype.card V
      · rw [hinc hlt]; omega
      · have heq : st.settled.card = Fintype.card V :=
          le_antisymm (Finset.card_le_univ st.settled) (not_lt.mp hlt)
        rw [hstay heq, heq]; omega
  obtain ⟨hfin_inv, hfin_card⟩ := hloop (Fintype.card V) initSt hinit_inv
  have hfin_univ : (dijkstraLoop W adjList (Fintype.card V) initSt).ret.settled = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa [initSt] using hfin_card
  set res := (multiSourceDijkstra W adjList S).ret
  have hdist_eq : ∀ v : V, res.dist v = distToSet W S v := fun v ↦
    hfin_inv.settled_exact v (hfin_univ.symm ▸ Finset.mem_univ v)
  have htree : ∀ v : V, res.dist v < ⊤ →
      (v ∈ S ∧ res.dist v = (0 : ℝ) ∧ res.pivot v = some v ∧ res.parent v = none) ∨
      (∃ w : V, W.graph.Adj w v ∧ res.parent v = some w ∧ res.pivot v = res.pivot w ∧
        res.dist v = res.dist w + (W.weight s(w, v) : WithTop ℝ) ∧ res.dist w < res.dist v) := by
    intro v hv_lt
    rcases hfin_inv.parent_tree v hv_lt with h1 | ⟨w, _, h2, h3, h4, h5, h6⟩
    · exact Or.inl h1
    · exact Or.inr ⟨w, h2, h3, h4, h5, h6⟩
  refine ⟨hdist_eq, htree, ?_, ?_⟩
  · intro v p hpiv
    by_cases hS : S.Nonempty
    · have hv_lt : res.dist v < ⊤ := by
        rw [hdist_eq v]
        obtain ⟨s, hs, hds⟩ := exists_mem_distToSet_eq (W := W) hS v
        rw [← hds]
        exact WithTop.coe_lt_top _
      obtain ⟨p', q, hp'S, hpiv', hq_len, -, -⟩ := exists_shortest_walk_of_parent_tree htree v hv_lt
      rw [hpiv, Option.some.injEq] at hpiv'
      subst hpiv'
      refine ⟨hp'S, le_antisymm ?_ ?_⟩
      · rw [← hq_len]
        exact WithTop.coe_le_coe.mpr (vertexDist_le W.weight_nonneg q)
      · rw [hdist_eq v, vertexDist_comm]
        exact distToSet_le_of_mem hp'S
    · exfalso
      have hS_empty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      have hnone_inv : ∀ (t : ℕ) (st : DijkstraState V), (∀ x, st.pivot x = none) →
          ∀ x, (dijkstraLoop W adjList t st).ret.pivot x = none := by
        intro t
        induction t with
        | zero => intro st h x; exact h x
        | succ t ih =>
          intro st h
          apply ih
          unfold dijkstraStep
          split_ifs with hrem
          · simp only [TimeM.ret_bind]
            have hrel_none : ∀ (nbrs : List V) (s : DijkstraState V),
                (∀ x, s.pivot x = none) →
                ∀ x, (relaxNeighbors W (pickMinUnsettled st hrem) s nbrs).ret.pivot x = none := by
              intro nbrs
              induction nbrs with
              | nil => intro s hs x; exact hs x
              | cons w ws ihw =>
                intro s hs
                unfold relaxNeighbors
                simp only [TimeM.ret_bind]
                apply ihw
                intro x
                split_ifs <;> simp [hs]
            exact hrel_none _ _ h
          · exact h
      have hnone := hnone_inv (Fintype.card V) initSt (by simp [initSt, hS_empty]) v
      change res.pivot v = none at hnone
      rw [hnone] at hpiv
      cases hpiv
  · intro hS v
    have hv_lt : res.dist v < ⊤ := by
      rw [hdist_eq v]
      obtain ⟨s, hs, hds⟩ := exists_mem_distToSet_eq (W := W) hS v
      rw [← hds]
      exact WithTop.coe_lt_top _
    obtain ⟨p, _, _, hpiv, -, -, -⟩ := exists_shortest_walk_of_parent_tree htree v hv_lt
    simp [hpiv]

/-- Running time of `multiSourceDijkstra`: `O(m + n log n)` (`≤ 2m + n * logBound n + n`). -/
theorem multiSourceDijkstra_time_le (W : WeightedGraph V) (adjList : V → List V)
    (hdeg : ∀ u : V, (adjList u).length =
      (let _ := Classical.decRel W.graph.Adj; W.graph.degree u))
    (S : Finset V) :
    (multiSourceDijkstra W adjList S).time ≤
      2 * edgeCount W.graph + Fintype.card V * logBound (Fintype.card V) +
        Fintype.card V := by
  classical
  have hloop_time : ∀ (t : ℕ) (st : DijkstraState V),
      (dijkstraLoop W adjList t st).time ≤
        t * logBound (Fintype.card V) +
          ∑ u ∈ (dijkstraLoop W adjList t st).ret.settled \ st.settled, (adjList u).length := by
    intro t
    induction t with
    | zero => intro st; simp [dijkstraLoop]
    | succ t ih =>
      intro st
      simp only [dijkstraLoop, TimeM.time_bind, TimeM.ret_bind]
      have hih := ih (dijkstraStep W adjList st).ret
      by_cases hrem : (Finset.univ \ st.settled).Nonempty
      · have hstep_time : (dijkstraStep W adjList st).time =
            logBound (Fintype.card V) + (adjList (pickMinUnsettled st hrem)).length := by
          unfold dijkstraStep
          simp [hrem, relaxNeighbors_time]
        set u := pickMinUnsettled st hrem
        have hu_not : u ∉ st.settled := (Finset.mem_sdiff.mp (pickMinUnsettled_mem st hrem)).2
        have hst1_set : (dijkstraStep W adjList st).ret.settled = insert u st.settled := by
          unfold dijkstraStep
          simp only [hrem, dite_true, TimeM.ret_bind]
          exact relaxNeighbors_settled W u { st with settled := insert u st.settled } (adjList u)
        have hsub : (dijkstraStep W adjList st).ret.settled ⊆
            (dijkstraLoop W adjList t (dijkstraStep W adjList st).ret).ret.settled :=
          dijkstraLoop_settled_subset W adjList t _
        have hdisj : Disjoint
            ((dijkstraLoop W adjList t (dijkstraStep W adjList st).ret).ret.settled \
              (dijkstraStep W adjList st).ret.settled) {u} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_sdiff]
          intro h; exact h.2 (hst1_set.symm ▸ Finset.mem_insert_self u st.settled)
        have hunion :
            ((dijkstraLoop W adjList t (dijkstraStep W adjList st).ret).ret.settled \
              (dijkstraStep W adjList st).ret.settled) ∪ {u} =
            (dijkstraLoop W adjList t (dijkstraStep W adjList st).ret).ret.settled \
              st.settled := by
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, hst1_set,
            Finset.mem_insert, not_or]
          constructor
          · rintro (⟨hx1, _, hx3⟩ | rfl)
            · exact ⟨hx1, hx3⟩
            · exact ⟨hsub (hst1_set.symm ▸ Finset.mem_insert_self u st.settled), hu_not⟩
          · rintro ⟨hx1, hx2⟩
            by_cases hxu : x = u
            · exact Or.inr hxu
            · exact Or.inl ⟨hx1, hxu, hx2⟩
        have hsum_eq :
            (∑ x ∈ (dijkstraLoop W adjList t (dijkstraStep W adjList st).ret).ret.settled \
                st.settled, (adjList x).length) =
            (∑ x ∈ (dijkstraLoop W adjList t (dijkstraStep W adjList st).ret).ret.settled \
                (dijkstraStep W adjList st).ret.settled, (adjList x).length) +
              (adjList u).length := by
          rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
        rw [hstep_time, hsum_eq]
        have hmul : (t + 1) * logBound (Fintype.card V) =
            t * logBound (Fintype.card V) + logBound (Fintype.card V) := by ring
        omega
      · have hstep_time : (dijkstraStep W adjList st).time = 0 := by
          unfold dijkstraStep; simp [hrem]
        have hstep_ret : (dijkstraStep W adjList st).ret = st := by
          unfold dijkstraStep; simp [hrem]
        rw [hstep_time, hstep_ret, zero_add]
        rw [hstep_ret] at hih
        have hmul : t * logBound (Fintype.card V) ≤ (t + 1) * logBound (Fintype.card V) :=
          Nat.mul_le_mul_right _ (Nat.le_succ t)
        omega
  unfold multiSourceDijkstra
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  set initSt : DijkstraState V :=
    { settled := ∅
      dist := fun v ↦ if v ∈ S then (0 : ℝ) else ⊤
      pivot := fun v ↦ if v ∈ S then some v else none
      parent := fun _ ↦ none }
  have h1 := hloop_time (Fintype.card V) initSt
  let _ := Classical.decRel W.graph.Adj
  have hsum_le : (∑ u ∈ (dijkstraLoop W adjList (Fintype.card V) initSt).ret.settled \
      initSt.settled, (adjList u).length) ≤ 2 * edgeCount W.graph := by
    calc (∑ u ∈ (dijkstraLoop W adjList (Fintype.card V) initSt).ret.settled \
            initSt.settled, (adjList u).length)
        ≤ ∑ u : V, (adjList u).length :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      _ = ∑ u : V, W.graph.degree u := Finset.sum_congr rfl fun u _ ↦ hdeg u
      _ = 2 * W.graph.edgeFinset.card := W.graph.sum_degrees_eq_twice_card_edges
      _ = 2 * edgeCount W.graph := by rw [edgeCount_eq_card_edgeFinset]
  omega

end MultiSourceDijkstra

section InitializeAlgorithm

/-- Shifted edge length `ℓ_i(v, w) = ℓ(v, w) - δ(w, A_{i+1}) ∈ WithBot ℝ` (`main.tex:466`).
When `δ(w, A_{i+1}) = ⊤` (e.g. `i = k - 1`, `A_k = ∅`), this is `⊥`, which lies strictly below
every finite real threshold `-δ(u, v)`. -/
def shiftedLength (edgeLen : ℝ) (distNext : WithTop ℝ) : WithBot ℝ :=
  match distNext with
  | ⊤ => ⊥
  | (d : ℝ) => ((edgeLen - d : ℝ) : WithBot ℝ)

theorem shiftedLength_lt_neg_iff (edgeLen d_uv : ℝ) (distNext : WithTop ℝ) :
    shiftedLength edgeLen distNext < ((-d_uv : ℝ) : WithBot ℝ) ↔
      ((d_uv + edgeLen : ℝ) : WithTop ℝ) < distNext := by
  cases distNext with
  | top =>
    simp [shiftedLength, WithBot.bot_lt_coe, WithTop.coe_lt_top]
  | coe d =>
    simp only [shiftedLength, WithBot.coe_lt_coe, WithTop.coe_lt_coe]
    constructor <;> intro h <;> linarith

/-- Preprocessed data structures built by `Initialize(G, k)` (Algorithm 1, `main.tex:334-374`). -/
structure InitializedGraph {V : Type u} {k : ℕ} (W : WeightedGraph V)
    (H : VertexHierarchy V k) where
  /-- Adjacency list of each vertex, sorted in non-decreasing order of edge length. -/
  sortedAdj : V → List V
  /-- Exact distances `δ(v, A_i)` for every `0 ≤ i ≤ k` and `v ∈ V`. -/
  distLevel : Fin (k + 1) → V → WithTop ℝ
  /-- Closest vertex `p_i(v) ∈ A_i` for every `0 ≤ i ≤ k` and `v ∈ V`. -/
  pivot : Fin (k + 1) → V → Option V
  /-- Shortest-path parent pointer `π(p_i(v), v)`. -/
  pivotParent : Fin (k + 1) → V → Option V
  /-- Priority-search min-segment tree for level `i ∈ Fin k` and vertex `v ∈ V`. -/
  rangeTrees : Fin k → V → MinSegTree V

/-- Correctness invariant satisfied by the output of `initializeAlgo W H`. -/
structure ValidInit {V : Type u} [Fintype V] {k : ℕ} (W : WeightedGraph V)
    (H : VertexHierarchy V k) (init : InitializedGraph W H) : Prop where
  /-- `sortedAdj v` is a nodup permutation of `v`'s neighbors, sorted by edge length. -/
  adj_nodup : ∀ v : V, (init.sortedAdj v).Nodup
  /-- Membership in `sortedAdj v` matches adjacency in `W.graph`. -/
  adj_mem_iff : ∀ v w : V, w ∈ init.sortedAdj v ↔ W.graph.Adj v w
  /-- `sortedAdj v` is sorted in non-decreasing order of `W.weight s(v, ·)`. -/
  adj_sorted : ∀ v : V, (init.sortedAdj v).Pairwise fun w₁ w₂ ↦
    W.weight s(v, w₁) ≤ W.weight s(v, w₂)
  /-- `distLevel i v = δ(v, A_i)` for all `i, v`. -/
  dist_eq : ∀ (i : Fin (k + 1)) (v : V), init.distLevel i v = distToSet W (H.sets i) v
  /-- Shortest-path parent-tree property at every level `i`. -/
  parent_tree : ∀ (i : Fin (k + 1)) (v : V), init.distLevel i v < ⊤ →
    (v ∈ H.sets i ∧ init.distLevel i v = (0 : ℝ) ∧ init.pivot i v = some v ∧
      init.pivotParent i v = none) ∨
    (∃ w : V, W.graph.Adj w v ∧ init.pivotParent i v = some w ∧
      init.pivot i v = init.pivot i w ∧
      init.distLevel i v = init.distLevel i w + (W.weight s(w, v) : WithTop ℝ) ∧
      init.distLevel i w < init.distLevel i v)
  /-- Valid pivots `p_i(v) ∈ A_i` attaining `δ(v, A_i)`. -/
  pivot_spec : ∀ (i : Fin (k + 1)) (v p : V), init.pivot i v = some p →
    p ∈ H.sets i ∧ (vertexDist W.graph W.weight p v : WithTop ℝ) = init.distLevel i v
  /-- Every non-empty level `A_i` assigns a pivot to every vertex. -/
  pivot_isSome : ∀ (i : Fin (k + 1)), (H.sets i).Nonempty → ∀ v : V, (init.pivot i v).isSome
  /-- Every min-segment tree is valid. -/
  tree_valid : ∀ (i : Fin k) (v : V), (init.rangeTrees i v).Valid
  /-- Leaves of `rangeTrees i v` match `sortedAdj v` paired with shifted lengths. -/
  tree_toList : ∀ (i : Fin k) (v : V),
    (init.rangeTrees i v).toList = (init.sortedAdj v).map fun w ↦
      (w, shiftedLength (W.weight s(v, w)) (distToSet W (H.sets i.succ) w))
  /-- Height of every `rangeTrees i v` is at most `logBound n`. -/
  tree_height_le : ∀ (i : Fin k) (v : V),
    (init.rangeTrees i v).height ≤ logBound (Fintype.card V)

/-- Build a function `α → β` across all `a : α` while accumulating exact total time in `TimeM ℕ`. -/
private noncomputable def tabulateTimeM {α : Type*} [Fintype α] {β : Type*}
    (f : α → TimeM ℕ β) : TimeM ℕ (α → β) :=
  ⟨fun a ↦ (f a).ret, ∑ a : α, (f a).time⟩

private lemma tabulateTimeM_ret {α : Type*} [Fintype α] {β : Type*}
    (f : α → TimeM ℕ β) : (tabulateTimeM f).ret = fun a ↦ (f a).ret := rfl

private lemma tabulateTimeM_time {α : Type*} [Fintype α] {β : Type*}
    (f : α → TimeM ℕ β) : (tabulateTimeM f).time = ∑ a : α, (f a).time := rfl

section BuildInit

variable {V : Type u} [Fintype V] [LinearOrder V]

/-- Algorithm 1 (`Initialize(G, k)`, `main.tex:334-374`): sorts adjacency lists, computes
multi-source Dijkstra from each `A_i` (`1 ≤ i < k`), and builds all `k` min-segment trees per
vertex over shifted lengths `ℓ_i(v, w) = ℓ(v, w) - δ(w, A_{i+1})`. -/
noncomputable def initializeAlgo {k : ℕ} (W : WeightedGraph V) (H : VertexHierarchy V k) :
    TimeM ℕ (InitializedGraph W H) :=
  let _ := Classical.decRel W.graph.Adj
  do
    let sortedAdj ← tabulateTimeM fun v : V ↦
      mergeSortTimed (fun w ↦ W.weight s(v, w)) (W.graph.neighborFinset v).toList
    let dijkstraAll ← tabulateTimeM fun i : Fin (k + 1) ↦
      if i.val = 0 then
        TimeM.tick (Fintype.card V) >>= fun _ ↦
          pure ⟨fun _ ↦ (0 : ℝ), fun v ↦ some v, fun _ ↦ none⟩
      else if i = Fin.last k then
        TimeM.tick 1 >>= fun _ ↦
          pure ⟨fun _ ↦ ⊤, fun _ ↦ none, fun _ ↦ none⟩
      else
        multiSourceDijkstra W sortedAdj (H.sets i)
    let rangeTrees ← tabulateTimeM fun i : Fin k ↦
      tabulateTimeM fun v : V ↦
        buildMinSegTree ((sortedAdj v).map fun w ↦
          (w, shiftedLength (W.weight s(v, w)) ((dijkstraAll i.succ).dist w)))
    pure
      { sortedAdj := sortedAdj
        distLevel := fun i ↦ (dijkstraAll i).dist
        pivot := fun i ↦ (dijkstraAll i).pivot
        pivotParent := fun i ↦ (dijkstraAll i).parent
        rangeTrees := rangeTrees }

/-- Correctness of `initializeAlgo` (Algorithm 1, `main.tex:334-374`). -/
theorem initializeAlgo_correct {k : ℕ} (W : WeightedGraph V) (H : VertexHierarchy V k) :
    ValidInit W H (initializeAlgo W H).ret := by
  classical
  let _ := Classical.decRel W.graph.Adj
  unfold initializeAlgo
  simp only [TimeM.ret_bind, TimeM.ret_pure, tabulateTimeM_ret]
  set sortedAdj : V → List V := fun v ↦
    (mergeSortTimed (fun w ↦ W.weight s(v, w)) (W.graph.neighborFinset v).toList).ret
  have hadj_perm : ∀ v : V, (sortedAdj v).Perm (W.graph.neighborFinset v).toList := fun v ↦
    (mergeSortTimed_correct _ _).1
  have hadj_nodup : ∀ v : V, (sortedAdj v).Nodup := fun v ↦
    (hadj_perm v).nodup_iff.mpr (Finset.nodup_toList _)
  have hadj_mem : ∀ v w : V, w ∈ sortedAdj v ↔ W.graph.Adj v w := fun v w ↦ by
    rw [(hadj_perm v).mem_iff, Finset.mem_toList, mem_neighborFinset]
  have hadj_sorted : ∀ v : V, (sortedAdj v).Pairwise fun w₁ w₂ ↦
      W.weight s(v, w₁) ≤ W.weight s(v, w₂) := fun v ↦
    (mergeSortTimed_correct _ _).2
  have hdijk_spec : ∀ i : Fin (k + 1),
      let res := (if i.val = 0 then
        TimeM.tick (Fintype.card V) >>= fun _ ↦
          pure ⟨fun _ ↦ (0 : ℝ), fun v ↦ some v, fun _ ↦ none⟩
      else if i = Fin.last k then
        TimeM.tick 1 >>= fun _ ↦
          pure ⟨fun _ ↦ ⊤, fun _ ↦ none, fun _ ↦ none⟩
      else
        multiSourceDijkstra W sortedAdj (H.sets i)).ret
      (∀ v : V, res.dist v = distToSet W (H.sets i) v) ∧
      (∀ v : V, res.dist v < ⊤ →
        (v ∈ H.sets i ∧ res.dist v = (0 : ℝ) ∧ res.pivot v = some v ∧ res.parent v = none) ∨
        (∃ w : V, W.graph.Adj w v ∧ res.parent v = some w ∧ res.pivot v = res.pivot w ∧
          res.dist v = res.dist w + (W.weight s(w, v) : WithTop ℝ) ∧ res.dist w < res.dist v)) ∧
      (∀ v p : V, res.pivot v = some p → p ∈ H.sets i ∧
        (vertexDist W.graph W.weight p v : WithTop ℝ) = res.dist v) ∧
      ((H.sets i).Nonempty → ∀ v : V, (res.pivot v).isSome) := by
    intro i
    split_ifs with h0 hlast
    · have hi0 : i = 0 := Fin.ext h0
      subst hi0
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      refine ⟨fun v ↦ (distToSet_self_eq_zero (H.mem_sets_zero v)).symm,
        fun v _ ↦ Or.inl ⟨H.mem_sets_zero v, trivial, trivial, trivial⟩,
        fun v p hp ↦ ?_, fun _ _ ↦ rfl⟩
      simp only [Option.some.injEq] at hp
      subst hp
      exact ⟨H.mem_sets_zero v, by rw [vertexDist_self W.weight_nonneg]⟩
    · subst hlast
      simp only [TimeM.ret_bind, TimeM.ret_pure, H.sets_last, distToSet_empty]
      exact ⟨fun _ ↦ trivial, fun _ h ↦ absurd h (lt_irrefl _), (fun _ _ h ↦ by cases h),
        fun h ↦ absurd h Finset.not_nonempty_empty⟩
    · exact multiSourceDijkstra_correct W sortedAdj hadj_mem (H.sets i)
  refine ⟨hadj_nodup, hadj_mem, hadj_sorted,
    fun i v ↦ (hdijk_spec i).1 v,
    fun i v hv ↦ (hdijk_spec i).2.1 v hv,
    fun i v p hp ↦ (hdijk_spec i).2.2.1 v p hp,
    fun i hne v ↦ (hdijk_spec i).2.2.2 hne v,
    fun i v ↦ (buildMinSegTree_valid _).1,
    fun i v ↦ ?_,
    fun i v ↦ ?_⟩
  · rw [(buildMinSegTree_valid _).2]
    refine List.map_congr_left fun w _ ↦ ?_
    congr 2
    exact (hdijk_spec i.succ).1 w
  · calc (buildMinSegTree _).ret.height
        ≤ Nat.clog 2 ((sortedAdj v).map _).length := buildMinSegTree_height_le _
      _ = Nat.clog 2 (W.graph.degree v) := by
          rw [List.length_map, (hadj_perm v).length_eq, Finset.length_toList,
            card_neighborFinset_eq_degree]
      _ ≤ logBound (Fintype.card V) :=
          clog_le_logBound (le_trans (W.graph.degree_lt_card_verts v).le (by omega))

/-- **Lemma `L-Init`** (`main.tex:367-373`, general `k ≥ 1`):
`Initialize(G, k)` runs in `O((m + kn) log n + km)` time. -/
theorem initializeAlgo_time_le {k : ℕ} (W : WeightedGraph V) (H : VertexHierarchy V k) :
    (initializeAlgo W H).time ≤
      10 * ((edgeCount W.graph + k * Fintype.card V) * logBound (Fintype.card V) +
        k * edgeCount W.graph) := by
  classical
  let _ := Classical.decRel W.graph.Adj
  set n := Fintype.card V
  set m := edgeCount W.graph
  set L := logBound n
  have hL1 : 1 ≤ L := one_le_logBound n
  have hk1 : 1 ≤ k := H.hk
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr W.connected.nonempty
  unfold initializeAlgo
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero, tabulateTimeM_time, tabulateTimeM_ret]
  set sortedAdj : V → List V := fun v ↦
    (mergeSortTimed (fun w ↦ W.weight s(v, w)) (W.graph.neighborFinset v).toList).ret
  have hdeg_sorted : ∀ v : V, (sortedAdj v).length = W.graph.degree v := fun v ↦ by
    rw [((mergeSortTimed_correct _ _).1).length_eq, Finset.length_toList,
      card_neighborFinset_eq_degree]
  have hsum_deg : ∑ v : V, W.graph.degree v = 2 * m := by
    rw [W.graph.sum_degrees_eq_twice_card_edges]
    exact congrArg (2 * ·) (edgeCount_eq_card_edgeFinset W.graph).symm
  have hstep1 : (∑ v : V, (mergeSortTimed (fun w ↦ W.weight s(v, w))
      (W.graph.neighborFinset v).toList).time) ≤ 4 * m * L + 4 * m + n := by
    calc (∑ v : V, (mergeSortTimed (fun w ↦ W.weight s(v, w))
            (W.graph.neighborFinset v).toList).time)
        ≤ ∑ v : V, (2 * W.graph.degree v * L + 2 * W.graph.degree v + 1) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have h1 := mergeSortTimed_time_le (fun w ↦ W.weight s(v, w))
            (W.graph.neighborFinset v).toList
          rw [Finset.length_toList, card_neighborFinset_eq_degree] at h1
          have hclog : Nat.clog 2 (W.graph.degree v) ≤ L :=
            clog_le_logBound (le_trans (W.graph.degree_lt_card_verts v).le (by omega))
          have hmul : 2 * W.graph.degree v * Nat.clog 2 (W.graph.degree v) ≤
              2 * W.graph.degree v * L := Nat.mul_le_mul_left _ hclog
          omega
      _ = 2 * (∑ v : V, W.graph.degree v) * L + 2 * (∑ v : V, W.graph.degree v) + n := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, n]
      _ = 4 * m * L + 4 * m + n := by rw [hsum_deg]; ring
  let dijkFn : Fin (k + 1) → TimeM ℕ (DijkstraResult V) := fun i ↦
    if i.val = 0 then
      TimeM.tick n >>= fun _ ↦
        pure ⟨fun _ ↦ (0 : ℝ), fun v ↦ some v, fun _ ↦ none⟩
    else if i = Fin.last k then
      TimeM.tick 1 >>= fun _ ↦
        pure ⟨fun _ ↦ ⊤, fun _ ↦ none, fun _ ↦ none⟩
    else
      multiSourceDijkstra W sortedAdj (H.sets i)
  have hstep2 : (∑ i : Fin (k + 1), (dijkFn i).time) ≤ 2 * k * m + k * n * L + k * n + 1 := by
    rw [Fin.sum_univ_castSucc]
    have hlast_term : (dijkFn (Fin.last k)).time = 1 := by
      have hne0 : k ≠ 0 := by omega
      simp [dijkFn, hne0]
    rw [hlast_term]
    have hcast_le : (∑ i : Fin k, (dijkFn i.castSucc).time) ≤ k * (2 * m + n * L + n) := by
      calc (∑ i : Fin k, (dijkFn i.castSucc).time)
          ≤ ∑ _i : Fin k, (2 * m + n * L + n) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            dsimp only [dijkFn]
            split_ifs with h0 hl
            · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
              omega
            · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
              omega
            · exact multiSourceDijkstra_time_le W sortedAdj hdeg_sorted (H.sets i.castSucc)
        _ = k * (2 * m + n * L + n) := by simp
    have hexp : k * (2 * m + n * L + n) = 2 * k * m + k * n * L + k * n := by ring
    omega
  have hstep3 : (∑ i : Fin k, ∑ v : V,
      (buildMinSegTree ((sortedAdj v).map fun w ↦
        (w, shiftedLength (W.weight s(v, w)) ((dijkFn i.succ).ret.dist w)))).time) ≤
      4 * k * m + k * n := by
    have hinner : ∀ (f : V → WithTop ℝ),
        (∑ v : V, (buildMinSegTree ((sortedAdj v).map fun w ↦
          (w, shiftedLength (W.weight s(v, w)) (f w)))).time) ≤ 4 * m + n := by
      intro f
      calc (∑ v : V, (buildMinSegTree ((sortedAdj v).map fun w ↦
              (w, shiftedLength (W.weight s(v, w)) (f w)))).time)
          ≤ ∑ v : V, (2 * W.graph.degree v + 1) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            have hb := buildMinSegTree_time_le ((sortedAdj v).map fun w ↦
              (w, shiftedLength (W.weight s(v, w)) (f w)))
            rw [List.length_map, hdeg_sorted v] at hb
            exact hb
        _ = 2 * (∑ v : V, W.graph.degree v) + n := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, smul_eq_mul, mul_one, n]
        _ = 4 * m + n := by rw [hsum_deg]; ring
    calc (∑ i : Fin k, ∑ v : V,
            (buildMinSegTree ((sortedAdj v).map fun w ↦
              (w, shiftedLength (W.weight s(v, w)) ((dijkFn i.succ).ret.dist w)))).time)
        ≤ ∑ _i : Fin k, (4 * m + n) := Finset.sum_le_sum fun i _ ↦ hinner _
      _ = k * (4 * m + n) := by simp
      _ = 4 * k * m + k * n := by ring
  have h4m_le : 4 * m ≤ 4 * m * L := Nat.le_mul_of_pos_right _ hL1
  have hkn_le : k * n ≤ k * n * L := Nat.le_mul_of_pos_right _ hL1
  have hn_le : n ≤ k * n * L := le_trans (Nat.le_mul_of_pos_left _ hk1) hkn_le
  have h1_le : 1 ≤ k * n * L := le_trans hn_pos hn_le
  have hdist : (m + k * n) * L = m * L + k * n * L := by ring
  have hm1 : 4 * m * L = 4 * (m * L) := by ring
  have hm2 : 2 * k * m = 2 * (k * m) := by ring
  have hm3 : 4 * k * m = 4 * (k * m) := by ring
  change (∑ v : V, (mergeSortTimed (fun w ↦ W.weight s(v, w))
      (W.graph.neighborFinset v).toList).time) +
    ((∑ i : Fin (k + 1), (dijkFn i).time) +
      (∑ i : Fin k, ∑ v : V, (buildMinSegTree ((sortedAdj v).map fun w ↦
        (w, shiftedLength (W.weight s(v, w)) ((dijkFn i.succ).ret.dist w)))).time)) ≤ _
  omega

/-- **Lemma `L-Init`** (`main.tex:367-373`) under the paper's standing parameter regime
`k ≤ logBound n` (footnote 2, `main.tex:217`):
`Initialize(G, k)` takes `O((m + kn) log n)` time (`≤ 20 * (m + kn) * logBound n`). -/
theorem initializeAlgo_time_le_of_k_le_log {k : ℕ} (W : WeightedGraph V)
    (H : VertexHierarchy V k) (hk_log : k ≤ logBound (Fintype.card V)) :
    (initializeAlgo W H).time ≤
      20 * ((edgeCount W.graph + k * Fintype.card V) * logBound (Fintype.card V)) := by
  have h := initializeAlgo_time_le W H
  have hkm : k * edgeCount W.graph ≤ edgeCount W.graph * logBound (Fintype.card V) := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ hk_log
  have hdist : (edgeCount W.graph + k * Fintype.card V) * logBound (Fintype.card V) =
      edgeCount W.graph * logBound (Fintype.card V) +
        k * Fintype.card V * logBound (Fintype.card V) := by ring
  omega

end BuildInit

section NextEdge

variable {V : Type u} [Fintype V]

/-- `Next(u, v)` (`main.tex:403, 459-480`): given `u`, `v`, known distance `d_uv = δ(u, v)`, and
cursor `idx`, returns the next neighbor `(j, w)` at index `j ≥ idx` in `init.sortedAdj v` whose
edge `(v, w)` belongs to `CL_E(u)` in non-decreasing order of length. -/
noncomputable def nextClusterEdge {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    (init : InitializedGraph W H) (u v : V) (d_uv : ℝ) (idx : ℕ) :
    TimeM ℕ (Option (ℕ × V)) :=
  findNextBelow (init.rangeTrees (H.level u) v) (-d_uv) 0 idx

/-- Exact specification of `nextClusterEdge` (`Next(u, v)`): when `d_uv = δ(u, v)`, it returns
the smallest index `j ≥ idx` in `init.sortedAdj v` satisfying `IsClusterDart W H u v w`, or
`none` if no remaining neighbor of `v` is a cluster dart of `u`. -/
theorem nextClusterEdge_spec {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {init : InitializedGraph W H} (hinit : ValidInit W H init)
    (u v : V) (idx : ℕ) :
    let d_uv := vertexDist W.graph W.weight u v
    match (nextClusterEdge init u v d_uv idx).ret with
    | none =>
        ∀ j (hj : j < (init.sortedAdj v).length), idx ≤ j →
          ¬ IsClusterDart W H u v ((init.sortedAdj v)[j]'hj)
    | some (j, w) =>
        idx ≤ j ∧
        ∃ hj : j < (init.sortedAdj v).length,
          (init.sortedAdj v)[j]'hj = w ∧
          IsClusterDart W H u v w ∧
          ∀ j' (hj' : j' < j), idx ≤ j' →
            ¬ IsClusterDart W H u v ((init.sortedAdj v)[j']'(lt_trans hj' hj)) := by
  dsimp only
  set d_uv := vertexDist W.graph W.weight u v
  have hsp := findNextBelow_spec (hinit.tree_valid (H.level u) v) (-d_uv) idx
  have htoList := hinit.tree_toList (H.level u) v
  unfold nextClusterEdge
  cases hres : (findNextBelow (init.rangeTrees (H.level u) v) (-d_uv) 0 idx).ret with
  | none =>
    rw [hres] at hsp
    intro j hj hidx hdart
    have hj' : j < (init.rangeTrees (H.level u) v).toList.length := by
      rw [htoList, List.length_map]; exact hj
    have hcontra := hsp j hj' hidx
    have hget : ((init.rangeTrees (H.level u) v).toList[j]'hj').2 =
        shiftedLength (W.weight s(v, (init.sortedAdj v)[j]'hj))
          (distToSet W (H.sets (H.level u).succ) ((init.sortedAdj v)[j]'hj)) := by
      simp [htoList]
    rw [hget, shiftedLength_lt_neg_iff] at hcontra
    exact hcontra (isClusterDart_iff.mp hdart).2
  | some ans =>
    rcases ans with ⟨j, w⟩
    rw [hres] at hsp
    rcases hsp with ⟨hidx, hj', hw_eq, hlt_y, hmin⟩
    have hj : j < (init.sortedAdj v).length := by
      rw [htoList, List.length_map] at hj'; exact hj'
    have hw : (init.sortedAdj v)[j]'hj = w := by
      simpa [htoList] using hw_eq
    have hlt_dart : ((d_uv + W.weight s(v, w) : ℝ) : WithTop ℝ) <
        distToSet W (H.sets (H.level u).succ) w := by
      have hget : ((init.rangeTrees (H.level u) v).toList[j]'hj').2 =
          shiftedLength (W.weight s(v, w)) (distToSet W (H.sets (H.level u).succ) w) := by
        simp [htoList, hw]
      rw [hget, shiftedLength_lt_neg_iff] at hlt_y
      exact hlt_y
    have hadj_vw : W.graph.Adj v w :=
      (hinit.adj_mem_iff v w).mp (hw ▸ List.getElem_mem hj)
    refine ⟨hidx, hj, hw, isClusterDart_iff.mpr ⟨hadj_vw, hlt_dart⟩, ?_⟩
    intro j' hj'lt hidx' hdart'
    have hcontra := hmin j' hj'lt hidx'
    have hget : ((init.rangeTrees (H.level u) v).toList[j']'(lt_trans hj'lt hj')).2 =
        shiftedLength (W.weight s(v, (init.sortedAdj v)[j']'(lt_trans hj'lt hj)))
          (distToSet W (H.sets (H.level u).succ) ((init.sortedAdj v)[j']'(lt_trans hj'lt hj))) := by
      simp [htoList]
    rw [hget, shiftedLength_lt_neg_iff] at hcontra
    exact hcontra (isClusterDart_iff.mp hdart').2

/-- `nextClusterEdge` (`Next(u, v)`) runs in `O(log n)` time (`≤ 4 * logBound n + 1`). -/
theorem nextClusterEdge_time_le {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {init : InitializedGraph W H} (hinit : ValidInit W H init)
    (u v : V) (d_uv : ℝ) (idx : ℕ) :
    (nextClusterEdge init u v d_uv idx).time ≤ 4 * logBound (Fintype.card V) + 1 := by
  unfold nextClusterEdge
  have h1 := findNextBelow_time_le (hinit.tree_valid (H.level u) v) (-d_uv) idx
  have h2 := hinit.tree_height_le (H.level u) v
  omega

end NextEdge

end InitializeAlgorithm

end Papers.arxiv_2507_13869
