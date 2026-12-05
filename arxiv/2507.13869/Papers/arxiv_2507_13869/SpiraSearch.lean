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
public import Papers.arxiv_2507_13869.CyclePaths
public import Papers.arxiv_2507_13869.Initialize

import Mathlib.Tactic.Linarith

/-!
# Spira Lazy Dijkstra State Machine and Step Invariant (`arXiv:2507.13869`)

Implements Algorithm 3 (`RelaxNext(u, v)`, `main.tex:436-444`) and Algorithm 2
(`ClusterOrCycle(u)`, `main.tex:408-433`, Spira's lazy Dijkstra on `CL(u)` with the §2.5
parent-edge guard) inside `Cslib.Algorithms.Lean.TimeM ℕ`, together with the complete single-step
loop invariant (`SpiraInv`, `relaxNext_preserves_inv`, `clusterStep_spec`).

## Main definitions

- `ClusterState`: internal state of Algorithm 2 (`ClusterOrCycle(u)`).
- `ClusterSearchResult`: public output of `clusterOrCycle`.
- `relaxNext`, `clusterStep`, `clusterLoop`, `clusterOrCycle`: Algorithm 3 and Algorithm 2.
- `SpiraInv`: loop invariant maintained across iterations of `clusterStep`.

## Main results

- `exists_heap_le_of_not_discovered`: frontier key bound for undiscovered cluster vertices.
- `relaxNext_preserves_inv`: invariant preservation and `O(log n)` time for `RelaxNext`.
- `clusterStep_spec`: invariant preservation, progress, and `O(log n)` time per active iteration.
-/

public section

namespace Papers.arxiv_2507_13869

open SimpleGraph Cslib.Algorithms.Lean

universe u

variable {V : Type u} [Fintype V] [LinearOrder V]

/-- Internal state of Algorithm 2 (`ClusterOrCycle(u)`, `main.tex:408-433`). -/
structure ClusterState (V : Type u) where
  /-- Discovered cluster vertices so far. -/
  discovered : Finset V
  /-- Exact distances `d(u, v)` for discovered vertices (`none` otherwise). -/
  dist : V → Option ℝ
  /-- Shortest-path parent pointer `π(u, v)` (`none` for `u` and undiscovered vertices). -/
  parent : V → Option V
  /-- Next adjacency-list cursor index in `init.sortedAdj v`. -/
  cursor : V → ℕ
  /-- Current queued outgoing cluster edge `(w, key)` in the heap `Q` for vertex `v`. -/
  heap : V → Option (V × ℝ)
  /-- Discovered vertices whose reverse parent edge has already been skipped once. -/
  backSkipped : Finset V
  /-- Maximum key popped from the heap so far. -/
  lastKey : ℝ
  /-- First detected cycle witness `(u, v, w)` and upper bound, if any. -/
  cycleFound : Option (CycleTriplet V)

/-- Output of `clusterOrCycle init u`: discovered cluster vertices, exact distances, shortest-path
parent pointers, and optional cycle witness `(u, v, w)` with upper bound `α'`. -/
structure ClusterSearchResult (V : Type u) where
  /-- Discovered vertices `cl(u)`. -/
  discovered : Finset V
  /-- Exact distances `d(u, v) = δ(u, v)` for `v ∈ discovered` (`none` otherwise). -/
  dist : V → Option ℝ
  /-- Shortest-path parent pointer `π(u, v)` (`none` for `u` and undiscovered vertices). -/
  parent : V → Option V
  /-- Compact cycle witness `(u, v, w)` and upper bound `α'` when a cycle is detected. -/
  cycleFound : Option (CycleTriplet V)

omit [Fintype V] [LinearOrder V] in
/-- Initial state before calling `relaxNext init u u` in `ClusterOrCycle(u)`. -/
noncomputable def clusterInitialState [DecidableEq V] (u : V) : ClusterState V :=
  { discovered := {u}
    dist := fun x ↦ if x = u then some 0 else none
    parent := fun _ ↦ none
    cursor := fun _ ↦ 0
    heap := fun _ ↦ none
    backSkipped := ∅
    lastKey := 0
    cycleFound := none }

/-- Algorithm 3 (`RelaxNext(u, v)`, `main.tex:436-444`): fetches the next cluster edge of `v` via
`nextClusterEdge` (`O(log n)` time) and inserts it into the heap `Q` (`O(log n)` time). -/
noncomputable def relaxNext {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    (init : InitializedGraph W H) (u v : V) (st : ClusterState V) :
    TimeM ℕ (ClusterState V) :=
  match st.dist v with
  | none => pure st
  | some d_uv =>
    do
      let nextOpt ← nextClusterEdge init u v d_uv (st.cursor v)
      match nextOpt with
      | none =>
        pure
          { st with
            cursor := fun x ↦ if x = v then (init.sortedAdj v).length else st.cursor x
            heap := fun x ↦ if x = v then none else st.heap x }
      | some (j, w) =>
        TimeM.tick (logBound (Fintype.card V))
        pure
          { st with
            cursor := fun x ↦ if x = v then j + 1 else st.cursor x
            heap := fun x ↦
              if x = v then some (w, d_uv + W.weight s(v, w)) else st.heap x }

/-- Pick the vertex `v ∈ active` whose queued edge in `st.heap` has minimum key (breaking ties
lexicographically). -/
private noncomputable def pickMinHeap (st : ClusterState V)
    (active : Finset V) (hact : active.Nonempty) : V :=
  let keyOf : V → WithTop ℝ := fun v ↦
    match st.heap v with
    | none => ⊤
    | some (_, key) => (key : WithTop ℝ)
  let m := active.inf keyOf
  let mins := active.filter fun v ↦ keyOf v = m
  have hmins : mins.Nonempty := by
    obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_inf active hact keyOf
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, heq.symm⟩⟩
  mins.min' hmins

omit [Fintype V] in
private lemma pickMinHeap_spec (st : ClusterState V) {active : Finset V} (hact : active.Nonempty) :
    let v := pickMinHeap st active hact
    v ∈ active ∧
    ∀ v' ∈ active, ∀ w key w' key',
      st.heap v = some (w, key) → st.heap v' = some (w', key') → key ≤ key' := by
  let keyOf : V → WithTop ℝ := fun v ↦
    match st.heap v with
    | none => ⊤
    | some (_, key) => (key : WithTop ℝ)
  let m := active.inf keyOf
  let mins := active.filter fun v ↦ keyOf v = m
  have hmins : mins.Nonempty := by
    obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_inf active hact keyOf
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, heq.symm⟩⟩
  have hmem : mins.min' hmins ∈ mins := Finset.min'_mem mins hmins
  obtain ⟨hv_act, hv_eq⟩ := Finset.mem_filter.mp hmem
  have hv_def : pickMinHeap st active hact = mins.min' hmins := rfl
  refine ⟨hv_def ▸ hv_act, fun v' hv' w key w' key' hv_heap hv'_heap ↦ ?_⟩
  rw [hv_def] at hv_heap
  have hle : keyOf (mins.min' hmins) ≤ keyOf v' := by
    rw [hv_eq]
    exact Finset.inf_le hv'
  simp only [keyOf, hv_heap, hv'_heap, WithTop.coe_le_coe] at hle
  exact hle

/-- One iteration of Algorithm 2 (`ClusterOrCycle(u)`, `main.tex:418-430`) with the §2.5 parent-edge
guard (`st.parent v = some w`). -/
noncomputable def clusterStep {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    (init : InitializedGraph W H) (u : V) (st : ClusterState V) :
    TimeM ℕ (ClusterState V) :=
  if st.cycleFound.isSome then
    pure st
  else
    let active := st.discovered.filter fun v ↦ (st.heap v).isSome
    if hact : active.Nonempty then
      do
        TimeM.tick (logBound (Fintype.card V))
        let v := pickMinHeap st active hact
        match st.heap v with
        | none => pure st
        | some (w, key) =>
          let st0 : ClusterState V :=
            { st with
              heap := fun x ↦ if x = v then none else st.heap x
              lastKey := max st.lastKey key }
          if w ∈ st.discovered then
            if st.parent v = some w then
              let st1 : ClusterState V := { st0 with backSkipped := insert v st0.backSkipped }
              relaxNext init u v st1
            else
              let d_uw := (st.dist w).getD 0
              pure { st0 with cycleFound := some ⟨u, v, w, key + d_uw⟩ }
          else
            let st1 : ClusterState V :=
              { st0 with
                discovered := insert w st0.discovered
                dist := fun x ↦ if x = w then some key else st0.dist x
                parent := fun x ↦ if x = w then some v else st0.parent x
                cursor := fun x ↦ if x = w then 0 else st0.cursor x }
            let st2 ← relaxNext init u v st1
            relaxNext init u w st2
    else
      pure st

/-- Bounded-fuel loop for `ClusterOrCycle(u)`. -/
noncomputable def clusterLoop {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    (init : InitializedGraph W H) (u : V) :
    ℕ → ClusterState V → TimeM ℕ (ClusterState V)
  | 0, st => pure st
  | n + 1, st => clusterStep init u st >>= clusterLoop init u n

/-- Algorithm 2 (`ClusterOrCycle(u)`, `main.tex:408-433`): runs Spira's lazy Dijkstra on `CL(u)`
using `nextClusterEdge` (`Next(u, v)`) and stops as soon as a cycle in `CL(u)` is encountered or
`CL(u)` is exhausted. -/
noncomputable def clusterOrCycle {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    (init : InitializedGraph W H) (u : V) : TimeM ℕ (ClusterSearchResult V) :=
  do
    let st1 ← relaxNext init u u (clusterInitialState u)
    let stFinal ← clusterLoop init u (2 * Fintype.card V + 1) st1
    pure ⟨stFinal.discovered, stFinal.dist, stFinal.parent, stFinal.cycleFound⟩

/-- Final internal state produced by `clusterOrCycle init u`. -/
noncomputable def clusterFinalState {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    (init : InitializedGraph W H) (u : V) : ClusterState V :=
  (clusterLoop init u (2 * Fintype.card V + 1) (relaxNext init u u (clusterInitialState u)).ret).ret

theorem clusterLoop_zero {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    (init : InitializedGraph W H) (u : V) (st : ClusterState V) :
    clusterLoop init u 0 st = pure st := by rfl

theorem clusterLoop_succ {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    (init : InitializedGraph W H) (u : V) (n : ℕ) (st : ClusterState V) :
    clusterLoop init u (n + 1) st = (clusterStep init u st >>= clusterLoop init u n) := by rfl

theorem clusterStep_eq_pure_of_cycleFound {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    (init : InitializedGraph W H) (u : V) {st : ClusterState V} (h : st.cycleFound.isSome) :
    clusterStep init u st = pure st := by
  unfold clusterStep
  simp [h]

theorem clusterStep_eq_pure_of_active_empty {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    (init : InitializedGraph W H) (u : V) {st : ClusterState V}
    (h1 : ¬ st.cycleFound.isSome)
    (h2 : (st.discovered.filter fun v ↦ (st.heap v).isSome) = ∅) :
    clusterStep init u st = pure st := by
  unfold clusterStep
  simp [h1, h2]

theorem clusterOrCycle_ret_eq {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    (init : InitializedGraph W H) (u : V) :
    (clusterOrCycle init u).ret =
      ⟨(clusterFinalState init u).discovered, (clusterFinalState init u).dist,
        (clusterFinalState init u).parent, (clusterFinalState init u).cycleFound⟩ := by
  simp [clusterOrCycle, clusterFinalState]

theorem clusterFinalState_eq {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    (init : InitializedGraph W H) (u : V) :
    clusterFinalState init u =
      (clusterLoop init u (2 * Fintype.card V + 1)
        (relaxNext init u u (clusterInitialState u)).ret).ret := by rfl

theorem clusterOrCycle_time_eq {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    (init : InitializedGraph W H) (u : V) :
    (clusterOrCycle init u).time =
      (relaxNext init u u (clusterInitialState u)).time +
        (clusterLoop init u (2 * Fintype.card V + 1)
          (relaxNext init u u (clusterInitialState u)).ret).time := by
  simp [clusterOrCycle]

omit [Fintype V] [LinearOrder V] in
theorem clusterInitialState_fields [DecidableEq V] (u : V) :
    (clusterInitialState u).discovered = {u} ∧
    (clusterInitialState u).dist = (fun x ↦ if x = u then some 0 else none) ∧
    (clusterInitialState u).parent = (fun _ ↦ none) ∧
    (clusterInitialState u).cursor = (fun _ ↦ 0) ∧
    (clusterInitialState u).heap = (fun _ ↦ none) ∧
    (clusterInitialState u).backSkipped = ∅ ∧
    (clusterInitialState u).lastKey = 0 ∧
    (clusterInitialState u).cycleFound = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Complete loop invariant for Algorithm 2 (`ClusterOrCycle(u)`). -/
structure SpiraInv {k : ℕ} (W : WeightedGraph V) (H : VertexHierarchy V k)
    (init : InitializedGraph W H) (u : V) (st : ClusterState V) : Prop where
  /-- Source `u` is discovered. -/
  u_mem : u ∈ st.discovered
  /-- Every discovered vertex belongs to `CL_V(u)`. -/
  sub_cl : st.discovered ⊆ clusterVertices W H u
  /-- Every back-edge-skipped vertex is discovered. -/
  back_sub : st.backSkipped ⊆ st.discovered
  /-- Exact distances on discovered vertices and `none` elsewhere. -/
  dist_spec : ∀ v : V,
    st.dist v = if v ∈ st.discovered then some (vertexDist W.graph W.weight u v) else none
  /-- Root `u` has no parent. -/
  parent_root : st.parent u = none
  /-- Undiscovered vertices have no parent. -/
  parent_not_mem : ∀ v : V, v ∉ st.discovered → st.parent v = none
  /-- Every non-root discovered vertex has a discovered parent along a tight cluster dart. -/
  parent_tree : ∀ v ∈ st.discovered, v ≠ u →
    ∃ p ∈ st.discovered, st.parent v = some p ∧ IsClusterDart W H u p v ∧
      vertexDist W.graph W.weight u p + W.weight s(p, v) = vertexDist W.graph W.weight u v
  /-- Every parent edge has heap key at most `st.lastKey`. -/
  parent_key_le : ∀ v ∈ st.discovered, ∀ p : V, st.parent v = some p →
    vertexDist W.graph W.weight u p + W.weight s(p, v) ≤ st.lastKey
  /-- Every discovered vertex has distance at most `st.lastKey`. -/
  dist_le_lastKey : ∀ v ∈ st.discovered, vertexDist W.graph W.weight u v ≤ st.lastKey
  /-- Maximum popped key is nonnegative. -/
  lastKey_nonneg : 0 ≤ st.lastKey
  /-- Undiscovered vertices have no heap entry. -/
  heap_not_mem : ∀ v : V, v ∉ st.discovered → st.heap v = none
  /-- Every queued heap entry has key at least `st.lastKey`. -/
  heap_ge_lastKey : ∀ v w : V, ∀ key : ℝ, st.heap v = some (w, key) → st.lastKey ≤ key
  /-- Cursor and heap specification while no cycle has been found. -/
  heap_cursor_spec : st.cycleFound = none → ∀ v ∈ st.discovered,
    (match st.heap v with
    | none =>
        ∀ w : V, IsClusterDart W H u v w →
          w ∈ st.discovered ∧ (st.parent w = some v ∨ st.parent v = some w)
    | some (wh, keyh) =>
        IsClusterDart W H u v wh ∧
        keyh = vertexDist W.graph W.weight u v + W.weight s(v, wh) ∧
        1 ≤ st.cursor v ∧
        (∃ hlt : st.cursor v - 1 < (init.sortedAdj v).length,
          (init.sortedAdj v)[st.cursor v - 1]'hlt = wh) ∧
        (∀ j (hj : j < (init.sortedAdj v).length),
          IsClusterDart W H u v ((init.sortedAdj v)[j]'hj) →
          (j < st.cursor v - 1 →
            let w := (init.sortedAdj v)[j]'hj
            w ∈ st.discovered ∧ (st.parent w = some v ∨ st.parent v = some w)) ∧
          (st.cursor v - 1 ≤ j →
            keyh ≤ vertexDist W.graph W.weight u v +
              W.weight s(v, (init.sortedAdj v)[j]'hj))))
  /-- Forward parent edges have already passed the parent's cursor. -/
  parent_past_cursor : st.cycleFound = none → ∀ x ∈ st.discovered, ∀ p : V, st.parent x = some p →
    ∀ j (hj : j < (init.sortedAdj p).length), (init.sortedAdj p)[j]'hj = x →
      j + 1 < st.cursor p ∨ (st.heap p = none ∧ j < st.cursor p)
  /-- Reverse parent edges already skipped have passed the vertex's cursor. -/
  back_skipped_spec : st.cycleFound = none → ∀ v ∈ st.backSkipped,
    ∃ p : V, st.parent v = some p ∧
      ∀ j (hj : j < (init.sortedAdj v).length), (init.sortedAdj v)[j]'hj = p →
        j + 1 < st.cursor v ∨ (st.heap v = none ∧ j < st.cursor v)
  /-- Every cluster dart with key `< st.lastKey` lies in the parent tree. -/
  dart_below_lastKey_in_tree : ∀ a b : V, IsClusterDart W H u a b →
    vertexDist W.graph W.weight u a + W.weight s(a, b) < st.lastKey →
    a ∈ st.discovered ∧ b ∈ st.discovered ∧ (st.parent b = some a ∨ st.parent a = some b)
  /-- Every cluster vertex at distance `< st.lastKey` has been discovered. -/
  dist_below_lastKey_mem : ∀ x ∈ clusterVertices W H u,
    vertexDist W.graph W.weight u x < st.lastKey → x ∈ st.discovered
  /-- Specification of a detected cycle witness. -/
  cycle_spec : ∀ tr : CycleTriplet V, st.cycleFound = some tr →
    tr.root = u ∧
    tr.fst ∈ st.discovered ∧ tr.snd ∈ st.discovered ∧
    IsClusterDart W H u tr.fst tr.snd ∧
    st.parent tr.fst ≠ some tr.snd ∧ st.parent tr.snd ≠ some tr.fst ∧
    vertexDist W.graph W.weight u tr.fst + W.weight s(tr.fst, tr.snd) ≤ st.lastKey ∧
    tr.bound = vertexDist W.graph W.weight u tr.fst + W.weight s(tr.fst, tr.snd) +
      vertexDist W.graph W.weight u tr.snd

/-- Shortest-path frontier lemma: if `st.cycleFound = none` and `x ∈ CL_V(u) \ st.discovered`,
then some discovered vertex `a` has a queued edge in `st.heap a` of key `≤ δ(u, x)`. -/
theorem exists_heap_le_of_not_discovered {k : ℕ} {W : WeightedGraph V}
    {H : VertexHierarchy V k} {init : InitializedGraph W H} (hinit : ValidInit W H init)
    {u x : V} {st : ClusterState V} (hinv : SpiraInv W H init u st) (hnone : st.cycleFound = none)
    (hx_cl : x ∈ clusterVertices W H u) (hx_not : x ∉ st.discovered) :
    ∃ (a w' : V) (key' : ℝ),
      st.heap a = some (w', key') ∧ key' ≤ vertexDist W.graph W.weight u x := by
  obtain ⟨p, -, hp_len⟩ := exists_isPath_walkLength_eq_vertexDist
    (G := W.graph) (w := W.weight) W.weight_nonneg (W.connected u x)
  have hx_lt : (vertexDist W.graph W.weight u x : WithTop ℝ) <
      distToSet W (H.sets (H.level u).succ) x := mem_clusterVertices_iff.mp hx_cl
  have hcross : ∀ {s t : V} (q : W.graph.Walk s t),
      s ∈ st.discovered → t ∉ st.discovered →
      vertexDist W.graph W.weight u s + walkLength W.weight q = vertexDist W.graph W.weight u t →
      (∀ z ∈ q.support, vertexDist W.graph W.weight u z +
          vertexDist W.graph W.weight z x = vertexDist W.graph W.weight u x) →
      ∃ a b : V, a ∈ st.discovered ∧ b ∉ st.discovered ∧ IsClusterDart W H u a b ∧
        vertexDist W.graph W.weight u a + W.weight s(a, b) ≤ vertexDist W.graph W.weight u x := by
    intro s t q hs ht hq_len hq_sub
    induction q with
    | nil => exact absurd hs ht
    | @cons a b c hadj q' ih =>
      have ha_eq := hq_sub a (by simp)
      have hb_eq := hq_sub b (by simp)
      have hlen_ab : vertexDist W.graph W.weight u b =
          vertexDist W.graph W.weight u a + W.weight s(a, b) := by
        have h1 := vertexDist_triangle W.weight_nonneg (W.connected u a) (W.connected a b)
        have h2 := vertexDist_adj_le W.weight_nonneg hadj
        have h3 := vertexDist_le W.weight_nonneg q'
        have h4 := vertexDist_triangle W.weight_nonneg (W.connected u b) (W.connected b c)
        rw [walkLength_cons] at hq_len
        linarith
      by_cases hb : b ∈ st.discovered
      · refine ih hb ht (by rw [walkLength_cons] at hq_len; linarith)
          fun z hz ↦ hq_sub z (by simp [hz])
      · refine ⟨a, b, hs, hb, isClusterDart_iff.mpr ⟨hadj, ?_⟩, ?_⟩
        · rw [← hlen_ab, lt_distToSet_iff]
          intro z hz
          rw [lt_distToSet_iff] at hx_lt
          have hxz := hx_lt z hz
          have htri := vertexDist_triangle W.weight_nonneg (W.connected x b) (W.connected b z)
          rw [vertexDist_comm x b] at htri
          linarith
        · have hbx_nn : 0 ≤ vertexDist W.graph W.weight b x := vertexDist_nonneg W.weight_nonneg b x
          linarith
  have hp_sub : ∀ z ∈ p.support,
      vertexDist W.graph W.weight u z + vertexDist W.graph W.weight z x =
        vertexDist W.graph W.weight u x := by
    classical
    intro z hz
    have hsplit : walkLength W.weight (p.takeUntil z hz) +
        walkLength W.weight (p.dropUntil z hz) = walkLength W.weight p := by
      rw [← walkLength_append, Walk.take_spec]
    have h1 := vertexDist_le W.weight_nonneg (p.takeUntil z hz)
    have h2 := vertexDist_le W.weight_nonneg (p.dropUntil z hz)
    have h3 := vertexDist_triangle W.weight_nonneg (W.connected u z) (W.connected z x)
    linarith
  obtain ⟨a, b, ha_disc, hb_not, hdart_ab, hkey_ab⟩ :=
    hcross p hinv.u_mem hx_not (by rw [vertexDist_self W.weight_nonneg, zero_add, hp_len]) hp_sub
  have ha_sp := hinv.heap_cursor_spec hnone a ha_disc
  cases ha_h : st.heap a with
  | none =>
    rw [ha_h] at ha_sp
    exact absurd (ha_sp b hdart_ab).1 hb_not
  | some p' =>
    rcases p' with ⟨wb, keyb⟩
    rw [ha_h] at ha_sp
    rcases ha_sp with ⟨_, _, _, _, hall_j⟩
    have hb_mem : b ∈ init.sortedAdj a :=
      (hinit.adj_mem_iff a b).mpr (isClusterDart_iff.mp hdart_ab).1
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hb_mem
    have hj_ge : st.cursor a - 1 ≤ j := by
      by_contra hlt
      have hb_in := ((hall_j j hj (by rwa [hget])).1 (not_le.mp hlt)).1
      rw [hget] at hb_in
      exact hb_not hb_in
    have hkeyb_le : keyb ≤ vertexDist W.graph W.weight u a + W.weight s(a, b) := by
      have h1 := (hall_j j hj (by rwa [hget])).2 hj_ge
      rwa [hget] at h1
    exact ⟨a, wb, keyb, ha_h, hkeyb_le.trans hkey_ab⟩

/-- Helper: `relaxNext` preserves `SpiraInv` when called on `v ∈ st.discovered` with valid prefix
and suffix bounds on `sortedAdj v`. -/
theorem relaxNext_preserves_inv {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {init : InitializedGraph W H} (hinit : ValidInit W H init) {u v : V} {st : ClusterState V}
    (hnone : st.cycleFound = none)
    (hinv_base :
      u ∈ st.discovered ∧
      st.discovered ⊆ clusterVertices W H u ∧
      st.backSkipped ⊆ st.discovered ∧
      (∀ x : V, st.dist x =
        if x ∈ st.discovered then some (vertexDist W.graph W.weight u x) else none) ∧
      st.parent u = none ∧
      (∀ x : V, x ∉ st.discovered → st.parent x = none) ∧
      (∀ x ∈ st.discovered, x ≠ u →
        ∃ p ∈ st.discovered, st.parent x = some p ∧ IsClusterDart W H u p x ∧
          vertexDist W.graph W.weight u p + W.weight s(p, x) =
            vertexDist W.graph W.weight u x) ∧
      (∀ x ∈ st.discovered, ∀ p : V, st.parent x = some p →
        vertexDist W.graph W.weight u p + W.weight s(p, x) ≤ st.lastKey) ∧
      (∀ x ∈ st.discovered, vertexDist W.graph W.weight u x ≤ st.lastKey) ∧
      0 ≤ st.lastKey ∧
      (∀ x : V, x ∉ st.discovered → st.heap x = none) ∧
      (∀ x w : V, ∀ key : ℝ, x ≠ v → st.heap x = some (w, key) → st.lastKey ≤ key) ∧
      (∀ x ∈ st.discovered, x ≠ v →
        match st.heap x with
        | none =>
            ∀ w : V, IsClusterDart W H u x w →
              w ∈ st.discovered ∧ (st.parent w = some x ∨ st.parent x = some w)
        | some (wh, keyh) =>
            IsClusterDart W H u x wh ∧
            keyh = vertexDist W.graph W.weight u x + W.weight s(x, wh) ∧
            1 ≤ st.cursor x ∧
            (∃ hlt : st.cursor x - 1 < (init.sortedAdj x).length,
              (init.sortedAdj x)[st.cursor x - 1]'hlt = wh) ∧
            (∀ j (hj : j < (init.sortedAdj x).length),
              IsClusterDart W H u x ((init.sortedAdj x)[j]'hj) →
              (j < st.cursor x - 1 →
                let w := (init.sortedAdj x)[j]'hj
                w ∈ st.discovered ∧ (st.parent w = some x ∨ st.parent x = some w)) ∧
              (st.cursor x - 1 ≤ j →
                keyh ≤ vertexDist W.graph W.weight u x +
                  W.weight s(x, (init.sortedAdj x)[j]'hj)))) ∧
      (∀ x ∈ st.discovered, ∀ p : V, st.parent x = some p →
        ∀ j (hj : j < (init.sortedAdj p).length), (init.sortedAdj p)[j]'hj = x →
          j + 1 < st.cursor p ∨ (p ≠ v ∧ st.heap p = none ∧ j < st.cursor p) ∨
            (p = v ∧ j < st.cursor v)) ∧
      (∀ x ∈ st.backSkipped,
        ∃ p : V, st.parent x = some p ∧
          ∀ j (hj : j < (init.sortedAdj x).length), (init.sortedAdj x)[j]'hj = p →
            j + 1 < st.cursor x ∨ (x ≠ v ∧ st.heap x = none ∧ j < st.cursor x) ∨
              (x = v ∧ j < st.cursor v)) ∧
      (∀ a b : V, IsClusterDart W H u a b →
        vertexDist W.graph W.weight u a + W.weight s(a, b) < st.lastKey →
        a ∈ st.discovered ∧ b ∈ st.discovered ∧ (st.parent b = some a ∨ st.parent a = some b)) ∧
      (∀ x ∈ clusterVertices W H u,
        vertexDist W.graph W.weight u x < st.lastKey → x ∈ st.discovered))
    (hv_disc : v ∈ st.discovered)
    (hv_prefix : ∀ j (hj : j < (init.sortedAdj v).length), j < st.cursor v →
      IsClusterDart W H u v ((init.sortedAdj v)[j]'hj) →
      let w := (init.sortedAdj v)[j]'hj
      w ∈ st.discovered ∧ (st.parent w = some v ∨ st.parent v = some w))
    (hv_ge : ∀ j (hj : j < (init.sortedAdj v).length), st.cursor v ≤ j →
      IsClusterDart W H u v ((init.sortedAdj v)[j]'hj) →
      st.lastKey ≤ vertexDist W.graph W.weight u v + W.weight s(v, (init.sortedAdj v)[j]'hj)) :
    SpiraInv W H init u (relaxNext init u v st).ret ∧
    (relaxNext init u v st).ret.discovered = st.discovered ∧
    (relaxNext init u v st).ret.backSkipped = st.backSkipped ∧
    (relaxNext init u v st).ret.cycleFound = none ∧
    (relaxNext init u v st).ret.lastKey = st.lastKey ∧
    (relaxNext init u v st).time ≤ 5 * logBound (Fintype.card V) + 1 := by
  rcases hinv_base with ⟨hu_m, hsub, hback, hdist, hproot, hpnm, hptree, hpkey, hdlk, hlk0,
    hhnm, hhge, hhcur, hppast, hbspec, hbelow, hdist_below⟩
  have hv_dist : st.dist v = some (vertexDist W.graph W.weight u v) := by
    rw [hdist v]; simp [hv_disc]
  have hnext_sp := nextClusterEdge_spec hinit u v (st.cursor v)
  dsimp only at hnext_sp
  have hnext_tm := nextClusterEdge_time_le hinit u v (vertexDist W.graph W.weight u v) (st.cursor v)
  unfold relaxNext
  rw [hv_dist]
  cases hres : (nextClusterEdge init u v (vertexDist W.graph W.weight u v) (st.cursor v)).ret with
  | none =>
    rw [hres] at hnext_sp
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure, add_zero, hres]
    refine ⟨⟨hu_m, hsub, hback, hdist, hproot, hpnm, hptree, hpkey, hdlk, hlk0, ?_, ?_, ?_, ?_,
      ?_, hbelow, hdist_below, fun tr htr ↦ by rw [hnone] at htr; cases htr⟩,
      trivial, trivial, hnone, trivial, by omega⟩
    · intro x hx
      have hxv : x ≠ v := fun h ↦ hx (h ▸ hv_disc)
      simp [hxv, hhnm x hx]
    · intro x w key hx_h
      by_cases hxv : x = v
      · simp [hxv] at hx_h
      · simp only [hxv, ite_false] at hx_h
        exact hhge x w key hxv hx_h
    · intro _ x hx
      by_cases hxv : x = v
      · subst hxv
        simp only [ite_true]
        intro w hdart
        have hw_mem : w ∈ init.sortedAdj x :=
          (hinit.adj_mem_iff x w).mpr (isClusterDart_iff.mp hdart).1
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hw_mem
        by_cases hjc : j < st.cursor x
        · simpa [hget] using hv_prefix j hj hjc (by rwa [hget])
        · exact absurd (by rwa [hget]) (hnext_sp j hj (not_lt.mp hjc))
      · simp only [hxv, ite_false]
        exact hhcur x hx hxv
    · intro _ x hx p hp j hj hget
      by_cases hpv : p = v
      · subst hpv
        right
        exact ⟨by simp, by simpa using hj⟩
      · simp only [hpv, ite_false]
        rcases hppast x hx p hp j hj hget with h1 | ⟨_, h2, h3⟩ | ⟨hcontra, _⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h2, h3⟩
        · exact absurd hcontra hpv
    · intro _ x hx
      obtain ⟨p, hp, hj_spec⟩ := hbspec x hx
      refine ⟨p, hp, fun j hj hget ↦ ?_⟩
      by_cases hxv : x = v
      · subst hxv
        right
        exact ⟨by simp, by simpa using hj⟩
      · simp only [hxv, ite_false]
        rcases hj_spec j hj hget with h1 | ⟨_, h2, h3⟩ | ⟨hcontra, _⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h2, h3⟩
        · exact absurd hcontra hxv
  | some ans =>
    rcases ans with ⟨j0, w0⟩
    rw [hres] at hnext_sp
    rcases hnext_sp with ⟨hcur_le, hj0, hw0_get, hdart0, hnone_between⟩
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      add_zero, hres]
    refine ⟨⟨hu_m, hsub, hback, hdist, hproot, hpnm, hptree, hpkey, hdlk, hlk0, ?_, ?_, ?_, ?_,
      ?_, hbelow, hdist_below, fun tr htr ↦ by rw [hnone] at htr; cases htr⟩,
      trivial, trivial, hnone, trivial, by omega⟩
    · intro x hx
      have hxv : x ≠ v := fun h ↦ hx (h ▸ hv_disc)
      simp [hxv, hhnm x hx]
    · intro x w key hx_h
      by_cases hxv : x = v
      · subst hxv
        simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hx_h
        rcases hx_h with ⟨rfl, rfl⟩
        have h1 := hv_ge j0 hj0 hcur_le (by rwa [hw0_get])
        rwa [hw0_get] at h1
      · simp only [hxv, ite_false] at hx_h
        exact hhge x w key hxv hx_h
    · intro _ x hx
      by_cases hxv : x = v
      · subst hxv
        simp only [ite_true, Nat.add_sub_cancel]
        refine ⟨hdart0, trivial, by omega, ⟨hj0, hw0_get⟩, fun j hj hdart_j ↦ ⟨?_, ?_⟩⟩
        · intro hlt_j0
          by_cases hjc : j < st.cursor x
          · exact hv_prefix j hj hjc hdart_j
          · exact absurd hdart_j (hnone_between j hlt_j0 (not_lt.mp hjc))
        · intro hge_j0
          rcases lt_or_eq_of_le hge_j0 with hlt | rfl
          · have hpw := List.pairwise_iff_getElem.mp (hinit.adj_sorted x) j0 j hj0 hj hlt
            rw [hw0_get] at hpw
            linarith
          · rw [hw0_get]
      · simp only [hxv, ite_false]
        exact hhcur x hx hxv
    · intro _ x hx p hp j hj hget
      by_cases hpv : p = v
      · subst hpv
        left
        simp only [ite_true]
        rcases hppast x hx p hp j hj hget with h1 | ⟨hcontra, _, _⟩ | ⟨_, h2⟩
        · omega
        · exact absurd rfl hcontra
        · omega
      · simp only [hpv, ite_false]
        rcases hppast x hx p hp j hj hget with h1 | ⟨_, h2, h3⟩ | ⟨hcontra, _⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h2, h3⟩
        · exact absurd hcontra hpv
    · intro _ x hx
      obtain ⟨p, hp, hj_spec⟩ := hbspec x hx
      refine ⟨p, hp, fun j hj hget ↦ ?_⟩
      by_cases hxv : x = v
      · subst hxv
        left
        simp only [ite_true]
        rcases hj_spec j hj hget with h1 | ⟨hcontra, _, _⟩ | ⟨_, h2⟩
        · omega
        · exact absurd rfl hcontra
        · omega
      · simp only [hxv, ite_false]
        rcases hj_spec j hj hget with h1 | ⟨_, h2, h3⟩ | ⟨hcontra, _⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h2, h3⟩
        · exact absurd hcontra hxv

/-- Main preservation, progress, and step-time lemma for a single `clusterStep`. -/
theorem clusterStep_spec {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {init : InitializedGraph W H} (hinit : ValidInit W H init) {u : V} {st : ClusterState V}
    (hinv : SpiraInv W H init u st) :
    let st' := (clusterStep init u st).ret
    SpiraInv W H init u st' ∧
    st.discovered ⊆ st'.discovered ∧
    st.backSkipped ⊆ st'.backSkipped ∧
    st.lastKey ≤ st'.lastKey ∧
    (st.cycleFound.isSome → st' = st ∧ (clusterStep init u st).time = 0) ∧
    ((st.discovered.filter fun v ↦ (st.heap v).isSome) = ∅ →
      st' = st ∧ (clusterStep init u st).time = 0) ∧
    (¬ st.cycleFound.isSome → (st.discovered.filter fun v ↦ (st.heap v).isSome).Nonempty →
      (clusterStep init u st).time ≤ 11 * logBound (Fintype.card V) + 2 ∧
      (st'.cycleFound.isSome ∨
        st'.discovered.card + st'.backSkipped.card =
          st.discovered.card + st.backSkipped.card + 1)) := by
  classical
  by_cases hcyc : st.cycleFound.isSome
  · have hstep : clusterStep init u st = pure st := clusterStep_eq_pure_of_cycleFound init u hcyc
    rw [hstep, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hinv, Finset.Subset.rfl, Finset.Subset.rfl, le_rfl,
      fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩, fun h _ ↦ absurd hcyc h⟩
  · have hnone : st.cycleFound = none := Option.not_isSome_iff_eq_none.mp hcyc
    have hcyc_f : st.cycleFound.isSome = false := Bool.eq_false_iff.mpr hcyc
    set active := st.discovered.filter fun v ↦ (st.heap v).isSome
    by_cases hact : active.Nonempty
    · unfold clusterStep
      dsimp only
      rw [dite_eq_left hact]
      simp only [hcyc_f, Bool.false_eq_true, ite_false]
      set v := pickMinHeap st active hact
      obtain ⟨hv_act, hv_min⟩ := pickMinHeap_spec st hact
      have hv_disc : v ∈ st.discovered := (Finset.mem_filter.mp hv_act).1
      have hv_some : (st.heap v).isSome := (Finset.mem_filter.mp hv_act).2
      rcases Option.isSome_iff_exists.mp hv_some with ⟨⟨w, key⟩, hv_heap⟩
      simp only [hv_heap, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      have hv_cur_sp := hinv.heap_cursor_spec hnone v hv_disc
      rw [hv_heap] at hv_cur_sp
      rcases hv_cur_sp with ⟨hdart_vw, hkey_eq, hcur_ge1, ⟨hj_v, hw_get⟩, hv_all_j⟩
      have hkey_ge_lk : st.lastKey ≤ key := hinv.heap_ge_lastKey v w key hv_heap
      have hmax_eq : max st.lastKey key = key := max_eq_right hkey_ge_lk
      have hall_heap_ge : ∀ x w' key', st.heap x = some (w', key') → key ≤ key' := by
        intro x w' key' hx_h
        have hx_disc : x ∈ st.discovered := by
          by_contra hnot; rw [hinv.heap_not_mem x hnot] at hx_h; cases hx_h
        have hx_act : x ∈ active := Finset.mem_filter.mpr ⟨hx_disc, by simp [hx_h]⟩
        exact hv_min x hx_act w key w' key' hv_heap hx_h
      have hdist_lt_key : ∀ x ∈ clusterVertices W H u,
          vertexDist W.graph W.weight u x < key → x ∈ st.discovered := by
        intro x hx_cl hx_lt
        by_contra hx_not
        obtain ⟨a, w', key', ha_h, hkey'_le⟩ :=
          exists_heap_le_of_not_discovered hinit hinv hnone hx_cl hx_not
        have := hall_heap_ge a w' key' ha_h
        linarith
      have hdart_lt_key : ∀ a b : V, IsClusterDart W H u a b →
          vertexDist W.graph W.weight u a + W.weight s(a, b) < key →
          a ∈ st.discovered ∧ b ∈ st.discovered ∧
            (st.parent b = some a ∨ st.parent a = some b) := by
        intro a b hdart hlt
        have ha_cl : a ∈ clusterVertices W H u := (isClusterDart_endpoints_mem hdart).1
        have ha_lt : vertexDist W.graph W.weight u a < key := by
          linarith [W.weight_pos (isClusterDart_iff.mp hdart).1]
        have ha_disc : a ∈ st.discovered := hdist_lt_key a ha_cl ha_lt
        have ha_sp := hinv.heap_cursor_spec hnone a ha_disc
        cases ha_h : st.heap a with
        | none =>
          rw [ha_h] at ha_sp
          exact ⟨ha_disc, ha_sp b hdart⟩
        | some p' =>
          rcases p' with ⟨wb, keyb⟩
          rw [ha_h] at ha_sp
          rcases ha_sp with ⟨_, _, _, _, hall_j⟩
          have hkeyb_ge : key ≤ keyb := hall_heap_ge a wb keyb ha_h
          have hb_mem : b ∈ init.sortedAdj a :=
            (hinit.adj_mem_iff a b).mpr (isClusterDart_iff.mp hdart).1
          obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hb_mem
          have hj_lt : j < st.cursor a - 1 := by
            by_contra hge
            have hle := (hall_j j hj (by rwa [hget])).2 (not_lt.mp hge)
            rw [hget] at hle
            linarith
          have hres := (hall_j j hj (by rwa [hget])).1 hj_lt
          rw [hget] at hres
          exact ⟨ha_disc, hres⟩
      have hv_rem_ge : ∀ j (hj : j < (init.sortedAdj v).length), st.cursor v ≤ j →
          IsClusterDart W H u v ((init.sortedAdj v)[j]'hj) →
          key ≤ vertexDist W.graph W.weight u v + W.weight s(v, (init.sortedAdj v)[j]'hj) := by
        intro j hj hge hdart_j
        exact (hv_all_j j hj hdart_j).2 (by omega)
      by_cases hw_disc : w ∈ st.discovered
      · simp only [hw_disc, ite_true]
        by_cases hpar_v : st.parent v = some w
        · -- Case A1: parent back-edge `(v, w)` where `st.parent v = some w`.
          simp only [hpar_v, ite_true]
          have hv_not_back : v ∉ st.backSkipped := by
            intro hv_in
            obtain ⟨p, hp, hjs⟩ := hinv.back_skipped_spec hnone v hv_in
            rw [hpar_v, Option.some.injEq] at hp
            subst hp
            rcases hjs (st.cursor v - 1) hj_v hw_get with h1 | ⟨hnone_v, _⟩
            · omega
            · rw [hv_heap] at hnone_v; cases hnone_v
          let st0 : ClusterState V :=
            { st with
              heap := fun x ↦ if x = v then none else st.heap x
              lastKey := max st.lastKey key }
          let st1 : ClusterState V := { st0 with backSkipped := insert v st0.backSkipped }
          have hrel := relaxNext_preserves_inv hinit (u := u) (v := v) (st := st1) hnone ?_
            hv_disc ?_ ?_
          · rcases hrel with ⟨hinv', hdisc', hback', _, hlk', htm'⟩
            change SpiraInv W H init u (relaxNext init u v st1).ret ∧
              st.discovered ⊆ (relaxNext init u v st1).ret.discovered ∧
              st.backSkipped ⊆ (relaxNext init u v st1).ret.backSkipped ∧
              st.lastKey ≤ (relaxNext init u v st1).ret.lastKey ∧
              (False → _) ∧
              (active = ∅ → _) ∧
              (¬ False → active.Nonempty →
                logBound (Fintype.card V) + (relaxNext init u v st1).time ≤
                  11 * logBound (Fintype.card V) + 2 ∧ _)
            refine ⟨hinv', hdisc'.symm ▸ Finset.Subset.rfl, ?_, ?_,
              fun h ↦ False.elim h,
              fun hemp ↦ by rw [hemp] at hact; exact absurd hact (by simp),
              fun _ _ ↦ ⟨by omega, Or.inr ?_⟩⟩
            · rw [hback']; exact Finset.subset_insert _ _
            · rw [hlk']; exact le_max_left _ _
            · rw [hdisc', hback']
              dsimp only [st1, st0]
              rw [Finset.card_insert_of_notMem hv_not_back]
              omega
          · refine ⟨hinv.u_mem, hinv.sub_cl, Finset.insert_subset hv_disc hinv.back_sub,
              hinv.dist_spec, hinv.parent_root, hinv.parent_not_mem, hinv.parent_tree,
              fun x hx p hp ↦ (hinv.parent_key_le x hx p hp).trans (le_max_left _ _),
              fun x hx ↦ (hinv.dist_le_lastKey x hx).trans (le_max_left _ _),
              hinv.lastKey_nonneg.trans (le_max_left _ _),
              fun x hx ↦ by
                dsimp only [st1, st0]
                simp [show x ≠ v from fun h ↦ hx (h ▸ hv_disc), hinv.heap_not_mem x hx],
              fun x w' key' hxv hx_h ↦ ?_,
              fun x hx hxv ↦ ?_,
              fun x hx p hp j hj hget ↦ ?_,
              fun x hx ↦ ?_,
              fun a b hdart hlt ↦ hdart_lt_key a b hdart (by
                dsimp only [st1, st0] at hlt; rwa [hmax_eq] at hlt),
              fun x hx hlt ↦ hdist_lt_key x hx (by
                dsimp only [st1, st0] at hlt; rwa [hmax_eq] at hlt)⟩
            · simp only [st1, st0, hxv, ite_false] at hx_h
              dsimp only [st1, st0]
              rw [hmax_eq]
              exact hall_heap_ge x w' key' hx_h
            · simp only [st1, st0, hxv, ite_false]
              exact hinv.heap_cursor_spec hnone x hx
            · rcases hinv.parent_past_cursor hnone x hx p hp j hj hget with h1 | ⟨h2, h3⟩
              · exact Or.inl h1
              · by_cases hpv : p = v
                · exact Or.inr (Or.inr ⟨hpv, hpv ▸ h3⟩)
                · exact Or.inr (Or.inl ⟨hpv, by simp [st1, st0, hpv, h2], h3⟩)
            · simp only [st1, st0, Finset.mem_insert] at hx
              rcases hx with rfl | hx'
              · refine ⟨w, hpar_v, fun j hj hget ↦ Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
                have heq_idx : j = st.cursor v - 1 :=
                  (List.Nodup.getElem_inj_iff (hinit.adj_nodup v)).mp (hget.trans hw_get.symm)
                dsimp only [st1, st0]
                omega
              · obtain ⟨p, hp, hjs⟩ := hinv.back_skipped_spec hnone x hx'
                refine ⟨p, hp, fun j hj hget ↦ ?_⟩
                rcases hjs j hj hget with h1 | ⟨h2, h3⟩
                · exact Or.inl h1
                · by_cases hxv : x = v
                  · exact Or.inr (Or.inr ⟨hxv, hxv ▸ h3⟩)
                  · exact Or.inr (Or.inl ⟨hxv, by simp [st1, st0, hxv, h2], h3⟩)
          · intro j hj hlt_cur hdart_j
            dsimp only [st1, st0] at hlt_cur
            by_cases hj_eq : j = st.cursor v - 1
            · subst hj_eq
              simpa [hw_get] using ⟨hw_disc, Or.inr hpar_v⟩
            · exact (hv_all_j j hj hdart_j).1 (by omega)
          · intro j hj hge hdart_j
            dsimp only [st1, st0]
            rw [hmax_eq]
            exact hv_rem_ge j hj hge hdart_j
        · -- Case A2: CYCLE DETECTED (`w ∈ st.discovered` and `st.parent v ≠ some w`).
          simp only [hpar_v, ite_false, TimeM.ret_pure, TimeM.time_pure, add_zero]
          have hpar_w : st.parent w ≠ some v := by
            intro hpw
            rcases hinv.parent_past_cursor hnone w hw_disc v hpw (st.cursor v - 1) hj_v hw_get
              with h1 | ⟨hnone_v, _⟩
            · omega
            · rw [hv_heap] at hnone_v; cases hnone_v
          have hdw_eq : (st.dist w).getD 0 = vertexDist W.graph W.weight u w := by
            rw [hinv.dist_spec w]; simp [hw_disc]
          refine ⟨⟨hinv.u_mem, hinv.sub_cl, hinv.back_sub, hinv.dist_spec, hinv.parent_root,
            hinv.parent_not_mem, hinv.parent_tree,
            fun x hx p hp ↦ (hinv.parent_key_le x hx p hp).trans (le_max_left _ _),
            fun x hx ↦ (hinv.dist_le_lastKey x hx).trans (le_max_left _ _),
            hinv.lastKey_nonneg.trans (le_max_left _ _),
            fun x hx ↦ by simp [show x ≠ v from fun h ↦ hx (h ▸ hv_disc), hinv.heap_not_mem x hx],
            fun x w' key' hx_h ↦ ?_,
            fun hcontra ↦ by simp at hcontra,
            fun hcontra ↦ by simp at hcontra,
            fun hcontra ↦ by simp at hcontra,
            fun a b hdart hlt ↦ hdart_lt_key a b hdart (by rwa [hmax_eq] at hlt),
            fun x hx hlt ↦ hdist_lt_key x hx (by rwa [hmax_eq] at hlt),
            fun tr htr ↦ ?_⟩,
            Finset.Subset.rfl, Finset.Subset.rfl, le_max_left _ _,
            fun h ↦ False.elim h,
            fun hemp ↦ by rw [hemp] at hact; exact absurd hact (by simp),
            fun _ _ ↦ ⟨by omega, Or.inl rfl⟩⟩
          · by_cases hxv : x = v
            · simp [hxv] at hx_h
            · simp only [hxv, ite_false] at hx_h
              rw [hmax_eq]; exact hall_heap_ge x w' key' hx_h
          · simp only [Option.some.injEq] at htr
            subst htr
            refine ⟨rfl, hv_disc, hw_disc, hdart_vw, hpar_v, hpar_w, ?_, ?_⟩
            · rw [← hkey_eq, hmax_eq]
            · simp [hkey_eq, hdw_eq]
      · -- Case B: `w ∉ st.discovered`: discover `w`, relax `v`, then relax `w`.
        simp only [hw_disc, ite_false]
        have hw_cl : w ∈ clusterVertices W H u := (isClusterDart_endpoints_mem hdart_vw).2
        have hkey_eq_dist : key = vertexDist W.graph W.weight u w := by
          refine le_antisymm ?_ ?_
          · obtain ⟨a, w', key', ha_h, hkey'_le⟩ :=
              exists_heap_le_of_not_discovered hinit hinv hnone hw_cl hw_disc
            exact (hall_heap_ge a w' key' ha_h).trans hkey'_le
          · rw [hkey_eq]
            have h1 := vertexDist_triangle W.weight_nonneg (W.connected u v) (W.connected v w)
            have h2 := vertexDist_adj_le W.weight_nonneg (isClusterDart_iff.mp hdart_vw).1
            linarith
        have hvw_ne : v ≠ w := (isClusterDart_iff.mp hdart_vw).1.ne
        have hw_ne_u : w ≠ u := fun h ↦ hw_disc (h ▸ hinv.u_mem)
        let st0 : ClusterState V :=
          { st with
            heap := fun x ↦ if x = v then none else st.heap x
            lastKey := max st.lastKey key }
        let st1 : ClusterState V :=
          { st0 with
            discovered := insert w st0.discovered
            dist := fun x ↦ if x = w then some key else st0.dist x
            parent := fun x ↦ if x = w then some v else st0.parent x
            cursor := fun x ↦ if x = w then 0 else st0.cursor x }
        let st2T := relaxNext init u v st1
        set st2 := st2T.ret
        have hst1_dist_v : st1.dist v = some (vertexDist W.graph W.weight u v) := by
          simp [st1, st0, hvw_ne, hinv.dist_spec v, hv_disc]
        have hst1_cur_v : st1.cursor v = st.cursor v := by simp [st1, st0, hvw_ne]
        have hnext_v_sp := nextClusterEdge_spec hinit u v (st.cursor v)
        dsimp only at hnext_v_sp
        have hnext_v_tm := nextClusterEdge_time_le hinit u v (vertexDist W.graph W.weight u v)
          (st.cursor v)
        have hst2_time : st2T.time ≤ 5 * logBound (Fintype.card V) + 1 := by
          dsimp only [st2T, relaxNext]
          rw [hst1_dist_v, hst1_cur_v]
          cases hrv : (nextClusterEdge init u v (vertexDist W.graph W.weight u v) (st.cursor v)).ret
            with
          | none =>
            simp only [TimeM.time_bind, TimeM.time_pure, add_zero, hrv]; omega
          | some p =>
            simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, hrv]; omega
        have hst2_fields :
            st2.discovered = insert w st.discovered ∧
            st2.backSkipped = st.backSkipped ∧
            st2.cycleFound = none ∧
            st2.lastKey = key ∧
            st2.dist = (fun x ↦ if x = w then some key else st.dist x) ∧
            st2.parent = (fun x ↦ if x = w then some v else st.parent x) ∧
            (∀ x, x ≠ v → st2.heap x = st1.heap x) ∧
            (∀ x, x ≠ v → st2.cursor x = st1.cursor x) := by
          dsimp only [st2, st2T, relaxNext]
          rw [hst1_dist_v, hst1_cur_v]
          cases hrv : (nextClusterEdge init u v (vertexDist W.graph W.weight u v) (st.cursor v)).ret
            with
          | none =>
            simp only [TimeM.ret_bind, TimeM.ret_pure, hrv, st1, st0, hmax_eq, hnone]
            exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
              fun x hx ↦ by simp [hx], fun x hx ↦ by simp [hx]⟩
          | some p =>
            simp only [TimeM.ret_bind, TimeM.ret_pure, hrv, st1, st0, hmax_eq, hnone]
            exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
              fun x hx ↦ by simp [hx], fun x hx ↦ by simp [hx]⟩
        rcases hst2_fields with ⟨h2_disc, h2_back, h2_cyc, h2_lk, h2_dist, h2_par, h2_heap_ne,
          h2_cur_ne⟩
        have hst2_v_heap_ge : ∀ w' key', st2.heap v = some (w', key') → key ≤ key' := by
          dsimp only [st2, st2T, relaxNext]
          rw [hst1_dist_v, hst1_cur_v]
          cases hrv : (nextClusterEdge init u v (vertexDist W.graph W.weight u v) (st.cursor v)).ret
            with
          | none => simp [hrv]
          | some ans =>
            rcases ans with ⟨j0, w0⟩
            rw [hrv] at hnext_v_sp
            rcases hnext_v_sp with ⟨hcur_le, hj0, hw0_get, hdart0, _⟩
            simp only [TimeM.ret_bind, TimeM.ret_pure, ite_true, Option.some.injEq, Prod.mk.injEq,
              hrv]
            rintro w' key' ⟨rfl, rfl⟩
            have := hv_rem_ge j0 hj0 hcur_le (by rwa [hw0_get])
            rwa [hw0_get] at this
        have hst2_v_cur_sp :
            match st2.heap v with
            | none =>
                ∀ w' : V, IsClusterDart W H u v w' →
                  w' ∈ st2.discovered ∧ (st2.parent w' = some v ∨ st2.parent v = some w')
            | some (wh, keyh) =>
                IsClusterDart W H u v wh ∧
                keyh = vertexDist W.graph W.weight u v + W.weight s(v, wh) ∧
                1 ≤ st2.cursor v ∧
                (∃ hlt : st2.cursor v - 1 < (init.sortedAdj v).length,
                  (init.sortedAdj v)[st2.cursor v - 1]'hlt = wh) ∧
                (∀ j (hj : j < (init.sortedAdj v).length),
                  IsClusterDart W H u v ((init.sortedAdj v)[j]'hj) →
                  (j < st2.cursor v - 1 →
                    let z := (init.sortedAdj v)[j]'hj
                    z ∈ st2.discovered ∧ (st2.parent z = some v ∨ st2.parent v = some z)) ∧
                  (st2.cursor v - 1 ≤ j →
                    keyh ≤ vertexDist W.graph W.weight u v +
                      W.weight s(v, (init.sortedAdj v)[j]'hj))) := by
          have hv_prefix_st2 : ∀ j (hj : j < (init.sortedAdj v).length), j < st.cursor v →
              IsClusterDart W H u v ((init.sortedAdj v)[j]'hj) →
              let z := (init.sortedAdj v)[j]'hj
              z ∈ st2.discovered ∧ (st2.parent z = some v ∨ st2.parent v = some z) := by
            intro j hj hlt_cur hdart_j
            by_cases hj_eq : j = st.cursor v - 1
            · subst hj_eq
              rw [hw_get, h2_disc, h2_par]
              exact ⟨Finset.mem_insert_self w st.discovered, Or.inl (by simp)⟩
            · obtain ⟨hz_d, hz_p⟩ := (hv_all_j j hj hdart_j).1 (by omega)
              have hzw : (init.sortedAdj v)[j]'hj ≠ w := fun h ↦ hw_disc (h ▸ hz_d)
              rw [h2_disc, h2_par]
              refine ⟨Finset.mem_insert_of_mem hz_d, ?_⟩
              simp [hzw, hvw_ne, hz_p]
          dsimp only [st2, st2T, relaxNext]
          rw [hst1_dist_v, hst1_cur_v]
          cases hrv : (nextClusterEdge init u v (vertexDist W.graph W.weight u v) (st.cursor v)).ret
            with
          | none =>
            rw [hrv] at hnext_v_sp
            simp only [TimeM.ret_bind, TimeM.ret_pure, ite_true, hrv]
            intro w' hdart'
            have hw'_mem : w' ∈ init.sortedAdj v :=
              (hinit.adj_mem_iff v w').mpr (isClusterDart_iff.mp hdart').1
            obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hw'_mem
            by_cases hjc : j < st.cursor v
            · simpa [h2_disc, h2_par, st1, st0, hget] using hv_prefix_st2 j hj hjc (by rwa [hget])
            · exact absurd (by rwa [hget]) (hnext_v_sp j hj (not_lt.mp hjc))
          | some ans =>
            rcases ans with ⟨j0, w0⟩
            rw [hrv] at hnext_v_sp
            rcases hnext_v_sp with ⟨hcur_le, hj0, hw0_get, hdart0, hnone_between⟩
            simp only [TimeM.ret_bind, TimeM.ret_pure, ite_true, Nat.add_sub_cancel, hrv]
            refine ⟨hdart0, trivial, by omega, ⟨hj0, hw0_get⟩, fun j hj hdart_j ↦ ⟨?_, ?_⟩⟩
            · intro hlt_j0
              by_cases hjc : j < st.cursor v
              · simpa [h2_disc, h2_par, st1, st0] using hv_prefix_st2 j hj hjc hdart_j
              · exact absurd hdart_j (hnone_between j hlt_j0 (not_lt.mp hjc))
            · intro hge_j0
              rcases lt_or_eq_of_le hge_j0 with hlt | rfl
              · have hpw := List.pairwise_iff_getElem.mp (hinit.adj_sorted v) j0 j hj0 hj hlt
                rw [hw0_get] at hpw
                linarith
              · rw [hw0_get]
        have hst2_v_cur_adv : ∀ j (hj : j < (init.sortedAdj v).length), j < st.cursor v →
            j + 1 < st2.cursor v ∨ (st2.heap v = none ∧ j < st2.cursor v) := by
          intro j hj hlt
          dsimp only [st2, st2T, relaxNext]
          rw [hst1_dist_v, hst1_cur_v]
          cases hrv : (nextClusterEdge init u v (vertexDist W.graph W.weight u v) (st.cursor v)).ret
            with
          | none =>
            simp only [TimeM.ret_bind, TimeM.ret_pure, ite_true, hrv]
            exact Or.inr ⟨trivial, hj⟩
          | some ans =>
            rcases ans with ⟨j0, w0⟩
            rw [hrv] at hnext_v_sp
            rcases hnext_v_sp with ⟨hcur_le, _, _, _, _⟩
            simp only [TimeM.ret_bind, TimeM.ret_pure, ite_true, hrv]
            exact Or.inl (by omega)
        have hw_in_st2 : w ∈ st2.discovered := h2_disc.symm ▸ Finset.mem_insert_self w st.discovered
        have hst2_cur_w : st2.cursor w = 0 := by rw [h2_cur_ne w hvw_ne.symm]; simp [st1]
        have hrel_w := relaxNext_preserves_inv hinit (u := u) (v := w) (st := st2) h2_cyc ?_
          hw_in_st2 (fun j _ hlt _ ↦ by omega) ?_
        · rcases hrel_w with ⟨hinv', hdisc', hback', _, hlk', htm_w⟩
          simp only [TimeM.ret_bind, TimeM.time_bind]
          change SpiraInv W H init u (relaxNext init u w st2).ret ∧
            st.discovered ⊆ (relaxNext init u w st2).ret.discovered ∧
            st.backSkipped ⊆ (relaxNext init u w st2).ret.backSkipped ∧
            st.lastKey ≤ (relaxNext init u w st2).ret.lastKey ∧
            (False → _) ∧
            (active = ∅ → _) ∧
            (¬ False → active.Nonempty →
              logBound (Fintype.card V) + (st2T.time + (relaxNext init u w st2).time) ≤
                11 * logBound (Fintype.card V) + 2 ∧ _)
          refine ⟨hinv', ?_, ?_, ?_,
            fun h ↦ False.elim h,
            fun hemp ↦ by rw [hemp] at hact; exact absurd hact (by simp),
            fun _ _ ↦ ⟨by omega, Or.inr ?_⟩⟩
          · rw [hdisc', h2_disc]; exact Finset.subset_insert _ _
          · rw [hback', h2_back]
          · rw [hlk', h2_lk]; exact hkey_ge_lk
          · rw [hdisc', h2_disc, hback', h2_back, Finset.card_insert_of_notMem hw_disc]
            omega
        · refine ⟨h2_disc.symm ▸ Finset.mem_insert_of_mem hinv.u_mem,
            h2_disc.symm ▸ Finset.insert_subset hw_cl hinv.sub_cl,
            h2_back.symm ▸ hinv.back_sub.trans (h2_disc.symm ▸ Finset.subset_insert _ _),
            fun x ↦ ?_,
            by rw [h2_par]; simp [hw_ne_u.symm, hinv.parent_root],
            fun x hx ↦ ?_,
            fun x hx hxu ↦ ?_,
            fun x hx p hp ↦ ?_,
            fun x hx ↦ ?_,
            h2_lk.symm ▸ (hinv.lastKey_nonneg.trans hkey_ge_lk),
            fun x hx ↦ ?_,
            fun x w' key' hxw hx_h ↦ ?_,
            fun x hx hxw ↦ ?_,
            fun x hx p hp j hj hget ↦ ?_,
            fun x hx ↦ ?_,
            fun a b hdart hlt ↦ ?_,
            fun x hx hlt ↦ h2_disc.symm ▸ Finset.mem_insert_of_mem
              (hdist_lt_key x hx (h2_lk ▸ hlt))⟩
          · rw [h2_dist, h2_disc]
            by_cases hxw : x = w
            · subst hxw; simp [hkey_eq_dist]
            · simp [hxw, hinv.dist_spec x]
          · rw [h2_disc, Finset.mem_insert, not_or] at hx
            rw [h2_par]; simp [hx.1, hinv.parent_not_mem x hx.2]
          · rw [h2_disc, Finset.mem_insert] at hx
            rcases hx with rfl | hx'
            · refine ⟨v, h2_disc.symm ▸ Finset.mem_insert_of_mem hv_disc, by rw [h2_par]; simp,
                hdart_vw, by rw [← hkey_eq_dist, hkey_eq]⟩
            · have hxw : x ≠ w := fun h ↦ hw_disc (h ▸ hx')
              obtain ⟨p, hp_d, hp_eq, hdart_px, hdist_px⟩ := hinv.parent_tree x hx' hxu
              refine ⟨p, h2_disc.symm ▸ Finset.mem_insert_of_mem hp_d,
                by rw [h2_par]; simp [hxw, hp_eq], hdart_px, hdist_px⟩
          · rw [h2_disc, Finset.mem_insert] at hx
            rw [h2_lk]
            rcases hx with rfl | hx'
            · rw [h2_par] at hp; simp only [ite_true, Option.some.injEq] at hp
              subst hp; rw [← hkey_eq]
            · have hxw : x ≠ w := fun h ↦ hw_disc (h ▸ hx')
              rw [h2_par] at hp; simp only [hxw, ite_false] at hp
              exact (hinv.parent_key_le x hx' p hp).trans hkey_ge_lk
          · rw [h2_disc, Finset.mem_insert] at hx
            rw [h2_lk]
            rcases hx with rfl | hx'
            · exact hkey_eq_dist.symm.le
            · exact (hinv.dist_le_lastKey x hx').trans hkey_ge_lk
          · rw [h2_disc, Finset.mem_insert, not_or] at hx
            have hxv : x ≠ v := fun h ↦ hx.2 (h ▸ hv_disc)
            rw [h2_heap_ne x hxv]
            simp [st1, st0, hxv, hinv.heap_not_mem x hx.2]
          · rw [h2_lk]
            by_cases hxv : x = v
            · subst hxv; exact hst2_v_heap_ge w' key' hx_h
            · rw [h2_heap_ne x hxv] at hx_h
              simp only [st1, st0, hxv, ite_false] at hx_h
              exact hall_heap_ge x w' key' hx_h
          · rw [h2_disc, Finset.mem_insert] at hx
            have hx' : x ∈ st.discovered := hx.resolve_left hxw
            by_cases hxv : x = v
            · subst hxv; exact hst2_v_cur_sp
            · rw [h2_heap_ne x hxv, h2_cur_ne x hxv]
              simp only [st1, st0, hxv, hxw, ite_false]
              have hsp_x := hinv.heap_cursor_spec hnone x hx'
              cases hxh : st.heap x with
              | none =>
                rw [hxh] at hsp_x
                intro z hdart_z
                obtain ⟨hz_d, hz_p⟩ := hsp_x z hdart_z
                have hzw : z ≠ w := fun h ↦ hw_disc (h ▸ hz_d)
                rw [h2_disc, h2_par]
                exact ⟨Finset.mem_insert_of_mem hz_d, by simp [hzw, hxw, hz_p]⟩
              | some ans =>
                rcases ans with ⟨wh, keyh⟩
                rw [hxh] at hsp_x
                rcases hsp_x with ⟨h1, h2, h3, h4, h5⟩
                refine ⟨h1, h2, h3, h4, fun j hj hdart_j ↦ ⟨fun hlt ↦ ?_, (h5 j hj hdart_j).2⟩⟩
                obtain ⟨hz_d, hz_p⟩ := (h5 j hj hdart_j).1 hlt
                have hzw : (init.sortedAdj x)[j]'hj ≠ w := fun h ↦ hw_disc (h ▸ hz_d)
                rw [h2_disc, h2_par]
                exact ⟨Finset.mem_insert_of_mem hz_d, by simp [hzw, hxw, hz_p]⟩
          · rw [h2_disc, Finset.mem_insert] at hx
            rcases hx with rfl | hx'
            · rw [h2_par] at hp; simp only [ite_true, Option.some.injEq] at hp
              subst hp
              have heq_idx : j = st.cursor v - 1 :=
                (List.Nodup.getElem_inj_iff (hinit.adj_nodup v)).mp (hget.trans hw_get.symm)
              rcases hst2_v_cur_adv j hj (by omega) with h1 | ⟨h2, h3⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl ⟨hvw_ne, h2, h3⟩)
            · have hxw : x ≠ w := fun h ↦ hw_disc (h ▸ hx')
              rw [h2_par] at hp; simp only [hxw, ite_false] at hp
              have hp_ne_w : p ≠ w := by
                intro hpw; subst hpw
                have hxu : x ≠ u := fun h ↦ by subst h; rw [hinv.parent_root] at hp; cases hp
                obtain ⟨p', hp'_d, hp'_eq, _, _⟩ := hinv.parent_tree x hx' hxu
                rw [hp, Option.some.injEq] at hp'_eq
                exact hw_disc (hp'_eq ▸ hp'_d)
              rcases hinv.parent_past_cursor hnone x hx' p hp j hj hget with h1 | ⟨h2, h3⟩
              · by_cases hpv : p = v
                · subst hpv
                  rcases hst2_v_cur_adv j hj (by omega) with h1' | ⟨h2', h3'⟩
                  · exact Or.inl h1'
                  · exact Or.inr (Or.inl ⟨hp_ne_w, h2', h3'⟩)
                · rw [h2_cur_ne p hpv]; simp [st1, st0, hp_ne_w, h1]
              · by_cases hpv : p = v
                · subst hpv; rw [hv_heap] at h2; cases h2
                · rw [h2_heap_ne p hpv, h2_cur_ne p hpv]
                  exact Or.inr (Or.inl ⟨hp_ne_w, by simp [st1, st0, hpv, h2],
                    by simp [st1, st0, hp_ne_w, h3]⟩)
          · rw [h2_back] at hx
            obtain ⟨p, hp, hjs⟩ := hinv.back_skipped_spec hnone x hx
            have hxw : x ≠ w := fun h ↦ hw_disc (h ▸ hinv.back_sub hx)
            refine ⟨p, by rw [h2_par]; simp [hxw, hp], fun j hj hget ↦ ?_⟩
            rcases hjs j hj hget with h1 | ⟨h2, h3⟩
            · by_cases hxv : x = v
              · subst hxv
                rcases hst2_v_cur_adv j hj (by omega) with h1' | ⟨h2', h3'⟩
                · exact Or.inl h1'
                · exact Or.inr (Or.inl ⟨hxw, h2', h3'⟩)
              · rw [h2_cur_ne x hxv]; simp [st1, st0, hxw, h1]
            · by_cases hxv : x = v
              · subst hxv; rw [hv_heap] at h2; cases h2
              · rw [h2_heap_ne x hxv, h2_cur_ne x hxv]
                exact Or.inr (Or.inl ⟨hxw, by simp [st1, st0, hxv, h2],
                  by simp [st1, st0, hxw, h3]⟩)
          · rw [h2_lk] at hlt
            obtain ⟨ha_d, hb_d, hab_p⟩ := hdart_lt_key a b hdart hlt
            have haw : a ≠ w := fun h ↦ hw_disc (h ▸ ha_d)
            have hbw : b ≠ w := fun h ↦ hw_disc (h ▸ hb_d)
            rw [h2_disc, h2_par]
            exact ⟨Finset.mem_insert_of_mem ha_d, Finset.mem_insert_of_mem hb_d,
              by simp [haw, hbw, hab_p]⟩
        · intro j hj _ hdart_j
          rw [h2_lk, hkey_eq_dist]
          linarith [W.weight_pos (isClusterDart_iff.mp hdart_j).1]
    · have hemp : active = ∅ := Finset.not_nonempty_iff_eq_empty.mp hact
      have hstep : clusterStep init u st = pure st :=
        clusterStep_eq_pure_of_active_empty init u hcyc hemp
      rw [hstep, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨hinv, Finset.Subset.rfl, Finset.Subset.rfl, le_rfl,
        fun h ↦ absurd h hcyc, fun _ ↦ ⟨rfl, rfl⟩, fun _ h ↦ absurd h hact⟩

end Papers.arxiv_2507_13869
