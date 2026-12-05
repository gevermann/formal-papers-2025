module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "Simpler Universally Optimal Dijkstra", arXiv:2504.17327,
   https://arxiv.org/abs/2504.17327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17327.Graph
public import Papers.arxiv_2504_17327.TimestampHeap
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-!
# Dijkstra's Algorithm with `BucketHeap`, Exploration Tree `T`, and Corollary `\ref{cor:runtime}`

Formalizes Algorithm 1 (`\label{algo:dijkstra}`, `main.tex:205-228`) instantiated with the
timestamp-optimal `BucketHeap` of Section 3, together with:

* Full correctness: exact shortest-path distances `spDist G w s v`, non-decreasing output order
  (unique `distOrder` under `HasDistinctDists`), push/pop timestamps `a_i < b_i`, and exact
  exploration tree `T` (`main.tex:494-496`) satisfying `b_u ≤ a_v` for every tree edge `(u, v) ∈ T`.
* Corollary `\ref{cor:runtime}` (`main.tex:393-396`): total runtime is bounded by
  `22 * m + 41 * |V| + 10 * ∑_{v ≠ s} Nat.log 2 (b_v - a_v)`.
* Observation (`main.tex:526-529`): every consecutive pair `(u_{i-1}, u_i)` on a bottleneck path
  belongs to the exploration tree `T` and satisfies `spDist G w s u_i = spDist G w s u_{i-1} + w`.
* Forward edges `IsForwardEdge` (`spDist s v > spDist s u ∧ (u, v) ∉ T`, repaired) and
  `IsLiteralForwardEdge` (`(v, u) ∉ T`, literal `main.tex:499-502`).

## Main definitions

* `Papers.arxiv_2504_17327.edgeCount`
* `Papers.arxiv_2504_17327.DijkstraState`
* `Papers.arxiv_2504_17327.dijkstraRun`
* `Papers.arxiv_2504_17327.IsForwardEdge`, `forwardEdgeCount`, `IsLiteralForwardEdge`

## Main results

* `Papers.arxiv_2504_17327.dijkstraRun_correct`
* `Papers.arxiv_2504_17327.dijkstraRun_runtime_bound`: Corollary `\ref{cor:runtime}`.
* `Papers.arxiv_2504_17327.dijkstraRun_bottleneck_parent`: Observation (`main.tex:526-529`).
-/

public section

namespace Papers.arxiv_2504_17327

universe u

section Dijkstra

variable {V : Type u} [Fintype V]

/-- Number of directed edges `m = |E|` of a finite digraph `G`. -/
noncomputable def edgeCount (G : Digraph V) : ℕ := by
  classical
  exact ∑ u : V, (Finset.univ.filter fun v ↦ G.Adj u v).card

/-- Canonical duplicate-free out-neighbor list for each vertex `u`. -/
noncomputable def defaultAdjList (G : Digraph V) (u : V) : List V := by
  classical
  exact (Finset.univ.filter fun v ↦ G.Adj u v).toList

theorem mem_defaultAdjList_iff (G : Digraph V) (u v : V) :
    v ∈ defaultAdjList G u ↔ G.Adj u v := by
  classical
  simp [defaultAdjList]

theorem nodup_defaultAdjList (G : Digraph V) (u : V) :
    (defaultAdjList G u).Nodup := by
  classical
  exact Finset.nodup_toList _

theorem sum_length_defaultAdjList (G : Digraph V) :
    ∑ u : V, (defaultAdjList G u).length = edgeCount G := by
  classical
  simp [defaultAdjList, edgeCount]

variable [DecidableEq V]

/-- Execution state of Algorithm 1 (`\label{algo:dijkstra}`, `main.tex:205-228`) with
`BucketHeap`. -/
structure DijkstraState (V : Type u) : Type u where
  /-- Timestamp-optimal priority queue storing active frontier vertices. -/
  heap : BucketHeap V ℝ
  /-- Current tentative distance `dist[v]` (`⊤` if undiscovered). -/
  dist : V → WithTop ℝ
  /-- Exploration-tree parent `parent[v] = some u` for the unique edge `(u, v)` pushing `v`. -/
  parent : V → Option V
  /-- Heap push timestamp `a_v` (`none` if not yet pushed). -/
  pushTime : V → Option ℕ
  /-- Heap pop timestamp `b_v` (`none` if not yet popped). -/
  popTime : V → Option ℕ
  /-- Sequence of popped vertices in extraction order (`Output`). -/
  popped : List V
  /-- Total number of edges scanned so far (for runtime accounting). -/
  edgesScanned : ℕ
  /-- Total runtime cost accumulated across heap and graph operations. -/
  timeCost : ℕ
  /-- Total edge-weight comparison cost accumulated across heap and relaxation operations. -/
  compCost : ℕ

namespace DijkstraState

/-- Extract numeric push time `a_v` (defaulting to `0` if unpushed). -/
def pushTimeVal (st : DijkstraState V) (v : V) : ℕ :=
  (st.pushTime v).getD 0

omit [Fintype V] [DecidableEq V] in
theorem pushTimeVal_eq (st : DijkstraState V) (v : V) :
    st.pushTimeVal v = (st.pushTime v).getD 0 := by rfl

/-- Extract numeric pop time `b_v` (defaulting to `0` if unpopped). -/
def popTimeVal (st : DijkstraState V) (v : V) : ℕ :=
  (st.popTime v).getD 0

omit [Fintype V] [DecidableEq V] in
theorem popTimeVal_eq (st : DijkstraState V) (v : V) :
    st.popTimeVal v = (st.popTime v).getD 0 := by rfl

end DijkstraState

/-- Initial state after lines 208–211 of Algorithm 1: `dist[s] = 0`, `H.Push(s, 0)`. -/
noncomputable def dijkstraInit (s : V) : DijkstraState V :=
  let (h₁, tP, cP) := (BucketHeap.empty : BucketHeap V ℝ).push s 0
  { heap := h₁
    dist := fun v ↦ if v = s then (0 : ℝ) else ⊤
    parent := fun _ ↦ none
    pushTime := fun v ↦ if v = s then some 0 else none
    popTime := fun _ ↦ none
    popped := []
    edgesScanned := 0
    timeCost := tP
    compCost := cP }

/-- Single edge relaxation (lines 215–223 of Algorithm 1) for edge `(u, v)`. -/
noncomputable def relaxEdge (w : V → V → ℝ) (u : V) (du : ℝ) (st : DijkstraState V) (v : V) :
    DijkstraState V := by
  classical
  let cand : ℝ := du + w u v
  exact
    match st.dist v with
    | ⊤ =>
      let a_v := st.heap.time
      let (h', tP, cP) := st.heap.push v cand
      { heap := h'
        dist := fun x ↦ if x = v then (cand : WithTop ℝ) else st.dist x
        parent := fun x ↦ if x = v then some u else st.parent x
        pushTime := fun x ↦ if x = v then some a_v else st.pushTime x
        popTime := st.popTime
        popped := st.popped
        edgesScanned := st.edgesScanned + 1
        timeCost := st.timeCost + 1 + tP
        compCost := st.compCost + cP }
    | (dv : ℝ) =>
      match st.popTime v, st.pushTime v with
      | none, some a_v =>
        if cand < dv then
          let (h', tD, cD) := st.heap.decreaseKey v a_v cand
          { st with
            heap := h'
            dist := fun x ↦ if x = v then (cand : WithTop ℝ) else st.dist x
            edgesScanned := st.edgesScanned + 1
            timeCost := st.timeCost + 2 + tD
            compCost := st.compCost + 1 + cD }
        else
          { st with
            edgesScanned := st.edgesScanned + 1
            timeCost := st.timeCost + 2
            compCost := st.compCost + 1 }
      | _, _ =>
        { st with
          edgesScanned := st.edgesScanned + 1
          timeCost := st.timeCost + 1 }

/-- Relax a list of outgoing neighbors of `u`. -/
noncomputable def relaxNeighbors (w : V → V → ℝ) (u : V) (du : ℝ) :
    List V → DijkstraState V → DijkstraState V
  | [], st => st
  | v :: vs, st => relaxNeighbors w u du vs (relaxEdge w u du st v)

/-- One iteration of the `while` loop (lines 212–224 of Algorithm 1). -/
noncomputable def dijkstraStep (adj : V → List V) (w : V → V → ℝ) (st : DijkstraState V) :
    DijkstraState V :=
  let (p?, h₁, tPop, cPop) := st.heap.pop
  match p? with
  | none => st
  | some ((u, _a_u), du) =>
    let b_u := h₁.time
    let st₁ : DijkstraState V :=
      { st with
        heap := h₁
        popTime := fun x ↦ if x = u then some b_u else st.popTime x
        popped := st.popped ++ [u]
        timeCost := st.timeCost + tPop
        compCost := st.compCost + cPop }
    relaxNeighbors w u du (adj u) st₁

/-- Execute `k` iterations of Algorithm 1. -/
noncomputable def dijkstraLoop (adj : V → List V) (w : V → V → ℝ) :
    ℕ → DijkstraState V → DijkstraState V
  | 0, st => st
  | k + 1, st => dijkstraLoop adj w k (dijkstraStep adj w st)

/-- Full execution of Algorithm 1 (`\label{algo:dijkstra}`, `main.tex:205-228`) with `BucketHeap`
on `(G, w, s)`. -/
noncomputable def dijkstraRun (G : Digraph V) (w : V → V → ℝ) (s : V) : DijkstraState V :=
  dijkstraLoop (defaultAdjList G) w (Fintype.card V) (dijkstraInit s)

/-! ## Loop invariant and correctness proof -/

/-- Structural and amortized invariant maintained between outer iterations of Algorithm 1. -/
structure DijkstraInv (G : Digraph V) (adj : V → List V) (w : V → V → ℝ) (s : V)
    (k : ℕ) (st : DijkstraState V) : Prop where
  /-- Underlying `BucketHeap` satisfies Invariant 1 + `SuffixMinInv`. -/
  heap_inv : st.heap.BucketInv
  /-- Exactly `k` distinct vertices have been popped. -/
  popped_len : st.popped.length = k
  /-- Popped vertices are pairwise distinct. -/
  popped_nodup : st.popped.Nodup
  /-- Popped vertices appear in non-decreasing order of `spDist G w s`. -/
  popped_sorted : ∀ i j (hi : i < st.popped.length) (hj : j < st.popped.length),
    i < j → spDist G w s st.popped[i] ≤ spDist G w s st.popped[j]
  /-- Every popped vertex has `spDist` at most every unpopped vertex. -/
  popped_le_unpopped : ∀ u ∈ st.popped, ∀ v ∉ st.popped, spDist G w s u ≤ spDist G w s v
  /-- `popTime` is defined iff the vertex has been popped, and is at most `st.heap.time`. -/
  popTime_some_iff : ∀ v, (st.popTime v).isSome ↔ v ∈ st.popped
  /-- Recorded pop times never exceed the current heap clock. -/
  popTime_le_time : ∀ v b, st.popTime v = some b → b ≤ st.heap.time
  /-- Source `s` was pushed at time `0`, and `s` is popped whenever `k > 0`. -/
  source_push : st.pushTime s = some 0
  /-- Source `s` has `popTime s = some 1` once popped (`k > 0`). -/
  source_pop : 0 < k → st.popTime s = some 1
  /-- Source `s` has tentative distance `0`. -/
  source_dist : st.dist s = (0 : ℝ)
  /-- Source `s` has no parent. -/
  source_parent : st.parent s = none
  /-- `pushTime v = none` iff `dist v = ⊤`. -/
  pushTime_none_iff : ∀ v, st.pushTime v = none ↔ st.dist v = ⊤
  /-- Every recorded push time is strictly below `st.heap.time`. -/
  pushTime_lt_time : ∀ v a, st.pushTime v = some a → a < st.heap.time
  /-- Distinct pushed vertices received distinct push times. -/
  pushTime_inj : ∀ u v a, st.pushTime u = some a → st.pushTime v = some a → u = v
  /-- Heap clock equals the number of discovered vertices. -/
  time_eq_pushed : st.heap.time = (Finset.univ.filter fun v ↦ (st.pushTime v).isSome).card
  /-- Every popped vertex has exact shortest-path distance and `a_v < b_v`. -/
  popped_dist_and_ts : ∀ v ∈ st.popped,
    st.dist v = (spDist G w s v : WithTop ℝ) ∧
    ∃ a b, st.pushTime v = some a ∧ st.popTime v = some b ∧ a < b
  /-- Every tentative distance is an upper bound on the true shortest-path distance. -/
  dist_ge_spDist : ∀ v (d : ℝ), st.dist v = (d : WithTop ℝ) → spDist G w s v ≤ d
  /-- Every outgoing edge from a popped vertex has been relaxed. -/
  popped_edges_relaxed : ∀ u ∈ st.popped, ∀ v, G.Adj u v →
    st.dist v ≤ ((spDist G w s u + w u v : ℝ) : WithTop ℝ)
  /-- Heap entries match active frontier vertices `{v ∉ popped | dist v ≠ ⊤}` exactly. -/
  heap_entries_iff : ∀ v a d,
    ((v, a), d) ∈ st.heap.entries ↔
      v ∉ st.popped ∧ st.pushTime v = some a ∧ st.dist v = (d : WithTop ℝ)
  /-- Exploration tree edges `(u, v)` come from already-popped vertices with `b_u ≤ a_v` and
  `spDist G w s u ≤ spDist G w s v`. -/
  parent_spec : ∀ v, v ≠ s → ∀ a, st.pushTime v = some a →
    ∃ u ∈ st.popped, st.parent v = some u ∧ G.Adj u v ∧
      spDist G w s u ≤ spDist G w s v ∧
      ∃ b, st.popTime u = some b ∧ b ≤ a
  /-- Number of scanned edges equals the sum of out-degrees of popped vertices. -/
  edgesScanned_eq : st.edgesScanned = ∑ u ∈ st.popped.toFinset, (adj u).length
  /-- Amortized runtime potential invariant (`Corollary \ref{cor:runtime}`). -/
  time_pot_bound : st.timeCost + st.heap.potential ≤
    29 * st.heap.time + 22 * st.edgesScanned +
    ∑ v ∈ st.popped.toFinset, (10 * Nat.log 2 (st.popTimeVal v - st.pushTimeVal v) + 12)

omit [Fintype V] [DecidableEq V] in
private theorem exists_crossing_edge' [Finite V] {G : Digraph V} {w : V → V → ℝ}
    (hw : IsPosWeight G w) {S : Finset V} {a c : V} (ha : a ∈ S) (hc : c ∉ S)
    (p : DirWalk G a c) :
    ∃ x y, x ∈ S ∧ y ∉ S ∧ G.Adj x y ∧ Reachable G a x ∧ spDist G w a x + w x y ≤ p.weight w := by
  induction p with
  | nil => exact (hc ha).elim
  | @cons u v z huv rest ih =>
    by_cases hv : v ∈ S
    · obtain ⟨x, y, hxS, hyS, hxy, hrx, hle⟩ := ih hv hc
      obtain ⟨q, _, hqw⟩ := exists_shortest_walk G hw hrx
      have hrux : Reachable G u x := Reachable.of_walk G (.cons huv q)
      have htri : spDist G w u x ≤ w u v + spDist G w v x := by
        have h1 := spDist_le_weight G hw (.cons huv q)
        rw [DirWalk.weight_cons, hqw] at h1
        exact h1
      refine ⟨x, y, hxS, hyS, hxy, hrux, ?_⟩
      rw [DirWalk.weight_cons]
      linarith
    · refine ⟨u, v, ha, hv, huv, Reachable.of_walk G .nil, ?_⟩
      rw [spDist_self G hw, zero_add, DirWalk.weight_cons]
      have hnn := rest.weight_nonneg (fun a b h ↦ (IsPosWeight.pos G hw h).le)
      linarith

/-- Base case (`k = 0`): `dijkstraInit s` satisfies `DijkstraInv G adj w s 0`. -/
private theorem dijkstraInit_inv (G : Digraph V) (adj : V → List V) {w : V → V → ℝ}
    (hw : IsPosWeight G w) (s : V) :
    DijkstraInv G adj w s 0 (dijkstraInit s) := by
  have hpush := BucketHeap.push_spec (H := (BucketHeap.empty : BucketHeap V ℝ))
    BucketHeap.empty_inv (x := s) (k := (0 : ℝ)) (by simp)
  rcases hp : (BucketHeap.empty : BucketHeap V ℝ).push s 0 with ⟨h₁, tP, cP⟩
  simp only [hp, BucketHeap.time_empty, BucketHeap.size_empty, BucketHeap.entries_empty,
    BucketHeap.potential_empty] at hpush
  obtain ⟨hinv1, htime1, _hsz1, hent1, ht1, _hc1⟩ := hpush
  have hent_eq : h₁.entries = [((s, 0), 0)] := List.Perm.eq_singleton hent1
  unfold dijkstraInit
  dsimp only
  rw [hp]
  dsimp only
  refine
    { heap_inv := hinv1
      popped_len := rfl
      popped_nodup := List.nodup_nil
      popped_sorted := fun i _ hi _ _ ↦ by simp at hi
      popped_le_unpopped := fun _ hu _ _ ↦ by cases hu
      popTime_some_iff := fun _ ↦ by simp
      popTime_le_time := fun _ _ h ↦ by cases h
      source_push := by simp
      source_pop := fun h ↦ by omega
      source_dist := by simp
      source_parent := rfl
      pushTime_none_iff := fun v ↦ by by_cases h : v = s <;> simp [h]
      pushTime_lt_time := fun v a h ↦ by
        by_cases hvs : v = s
        · simp only [hvs, ↓reduceIte, Option.some.injEq] at h; dsimp only; omega
        · simp [hvs] at h
      pushTime_inj := fun u v a hu hv ↦ by
        by_cases hus : u = s <;> by_cases hvs : v = s <;> simp_all
      time_eq_pushed := by
        have hfilt : (Finset.univ.filter fun v : V ↦
            (if v = s then some 0 else (none : Option ℕ)).isSome) = {s} := by
          ext v; by_cases h : v = s <;> simp [h]
        rw [hfilt, Finset.card_singleton, htime1]
      popped_dist_and_ts := fun _ hv ↦ by cases hv
      dist_ge_spDist := fun v d hd ↦ by
        by_cases hvs : v = s
        · subst hvs
          simp only [↓reduceIte, WithTop.coe_inj] at hd
          subst hd
          rw [spDist_self G hw]
        · simp [hvs] at hd
      popped_edges_relaxed := fun _ hu _ _ ↦ by cases hu
      heap_entries_iff := fun v a d ↦ by
        rw [hent_eq, List.mem_singleton]
        constructor
        · intro h
          injection h with h1 h2
          injection h1 with hv ha
          subst hv ha h2
          simp
        · rintro ⟨_, hpv, hdv⟩
          by_cases hvs : v = s
          · subst hvs
            simp only [↓reduceIte, Option.some.injEq, WithTop.coe_inj] at hpv hdv
            subst hpv hdv; rfl
          · simp [hvs] at hpv
      parent_spec := fun v hvs a ha ↦ by simp [hvs] at ha
      edgesScanned_eq := by simp
      time_pot_bound := by
        dsimp only
        simp only [List.toFinset_nil, Finset.sum_empty, mul_zero, add_zero]
        omega }

/-- Relaxing a list of neighbors `vs` of a freshly popped vertex `u` with `du = spDist G w s u`
preserves all structural invariants and relaxes every `v ∈ vs`! -/
private theorem relaxNeighbors_inv {G : Digraph V} {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s u : V} {k : ℕ} {st₀ : DijkstraState V}
    (hu_mem : u ∈ st₀.popped) (hu_dist : st₀.dist u = (spDist G w s u : WithTop ℝ))
    (hu_pop : ∃ b_u, st₀.popTime u = some b_u ∧ b_u ≤ st₀.heap.time)
    (hu_reach : Reachable G s u)
    (vs : List V) (hvs_adj : ∀ v ∈ vs, G.Adj u v)
    (done : List V)
    (hinv_pre :
      st₀.heap.BucketInv ∧
      st₀.popped.length = k + 1 ∧
      st₀.popped.Nodup ∧
      (∀ i j (hi : i < st₀.popped.length) (hj : j < st₀.popped.length),
        i < j → spDist G w s st₀.popped[i] ≤ spDist G w s st₀.popped[j]) ∧
      (∀ x ∈ st₀.popped, ∀ y ∉ st₀.popped, spDist G w s x ≤ spDist G w s y) ∧
      (∀ v, (st₀.popTime v).isSome ↔ v ∈ st₀.popped) ∧
      (∀ v b, st₀.popTime v = some b → b ≤ st₀.heap.time) ∧
      st₀.pushTime s = some 0 ∧
      st₀.popTime s = some 1 ∧
      st₀.parent s = none ∧
      (∀ v, st₀.pushTime v = none ↔ st₀.dist v = ⊤) ∧
      (∀ v a, st₀.pushTime v = some a → a < st₀.heap.time) ∧
      (∀ x y a, st₀.pushTime x = some a → st₀.pushTime y = some a → x = y) ∧
      st₀.heap.time = (Finset.univ.filter fun v ↦ (st₀.pushTime v).isSome).card ∧
      (∀ v ∈ st₀.popped,
        st₀.dist v = (spDist G w s v : WithTop ℝ) ∧
        ∃ a b, st₀.pushTime v = some a ∧ st₀.popTime v = some b ∧ a < b) ∧
      (∀ v (d : ℝ), st₀.dist v = (d : WithTop ℝ) → spDist G w s v ≤ d) ∧
      (∀ x ∈ st₀.popped, x ≠ u → ∀ v, G.Adj x v →
        st₀.dist v ≤ ((spDist G w s x + w x v : ℝ) : WithTop ℝ)) ∧
      (∀ v ∈ done, st₀.dist v ≤ ((spDist G w s u + w u v : ℝ) : WithTop ℝ)) ∧
      (∀ v a d, ((v, a), d) ∈ st₀.heap.entries ↔
        v ∉ st₀.popped ∧ st₀.pushTime v = some a ∧ st₀.dist v = (d : WithTop ℝ)) ∧
      (∀ v, v ≠ s → ∀ a, st₀.pushTime v = some a →
        ∃ p ∈ st₀.popped, st₀.parent v = some p ∧ G.Adj p v ∧
          spDist G w s p ≤ spDist G w s v ∧
          ∃ b, st₀.popTime p = some b ∧ b ≤ a) ∧
      st₀.timeCost + st₀.heap.potential ≤
        29 * st₀.heap.time + 22 * st₀.edgesScanned +
        ∑ v ∈ st₀.popped.toFinset,
          (10 * Nat.log 2 (st₀.popTimeVal v - st₀.pushTimeVal v) + 12)) :
    let st₁ := relaxNeighbors w u (spDist G w s u) vs st₀
    st₁.popped = st₀.popped ∧
    st₁.popTime = st₀.popTime ∧
    st₁.edgesScanned = st₀.edgesScanned + vs.length ∧
    st₁.heap.BucketInv ∧
    (∀ v b, st₁.popTime v = some b → b ≤ st₁.heap.time) ∧
    st₁.pushTime s = some 0 ∧
    st₁.parent s = none ∧
    (∀ v, st₁.pushTime v = none ↔ st₁.dist v = ⊤) ∧
    (∀ v a, st₁.pushTime v = some a → a < st₁.heap.time) ∧
    (∀ x y a, st₁.pushTime x = some a → st₁.pushTime y = some a → x = y) ∧
    st₁.heap.time = (Finset.univ.filter fun v ↦ (st₁.pushTime v).isSome).card ∧
    (∀ v ∈ st₁.popped,
      st₁.dist v = (spDist G w s v : WithTop ℝ) ∧
      ∃ a b, st₁.pushTime v = some a ∧ st₁.popTime v = some b ∧ a < b) ∧
    (∀ v (d : ℝ), st₁.dist v = (d : WithTop ℝ) → spDist G w s v ≤ d) ∧
    (∀ x ∈ st₁.popped, x ≠ u → ∀ v, G.Adj x v →
      st₁.dist v ≤ ((spDist G w s x + w x v : ℝ) : WithTop ℝ)) ∧
    (∀ v ∈ done ++ vs, st₁.dist v ≤ ((spDist G w s u + w u v : ℝ) : WithTop ℝ)) ∧
    (∀ v a d, ((v, a), d) ∈ st₁.heap.entries ↔
      v ∉ st₁.popped ∧ st₁.pushTime v = some a ∧ st₁.dist v = (d : WithTop ℝ)) ∧
    (∀ v, v ≠ s → ∀ a, st₁.pushTime v = some a →
      ∃ p ∈ st₁.popped, st₁.parent v = some p ∧ G.Adj p v ∧
        spDist G w s p ≤ spDist G w s v ∧
        ∃ b, st₁.popTime p = some b ∧ b ≤ a) ∧
    st₁.timeCost + st₁.heap.potential ≤
      29 * st₁.heap.time + 22 * st₁.edgesScanned +
      ∑ v ∈ st₁.popped.toFinset,
        (10 * Nat.log 2 (st₁.popTimeVal v - st₁.pushTimeVal v) + 12) := by
  induction vs generalizing st₀ done with
  | nil =>
    dsimp only [relaxNeighbors]
    obtain ⟨h1, _, _, _, _, _, h7, h8, _, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
      h21⟩ := hinv_pre
    exact ⟨rfl, rfl, by simp, h1, h7, h8, h10, h11, h12, h13, h14, h15, h16, h17,
      by simpa using h18, h19, h20, h21⟩
  | cons v rest ih =>
    obtain ⟨hhinv, hplen, hpnd, hpsort, hpleu, hpt_iff, hpt_le, hs_push, hs_pop, hs_par,
      hpush_none, hpush_lt, hpush_inj, htime_eq, hpop_dt, hdist_ge, hrel_other, hrel_done,
      hheap_iff, hpar_spec, hpot_bd⟩ := hinv_pre
    have huv : G.Adj u v := hvs_adj v List.mem_cons_self
    have hrest_adj : ∀ x ∈ rest, G.Adj u x := fun x hx ↦ hvs_adj x (List.mem_cons_of_mem v hx)
    have hcand_ge : spDist G w s v ≤ spDist G w s u + w u v :=
      spDist_triangle G hw hu_reach huv
    -- Show one `relaxEdge` step preserves all invariants and adds `v` to `done`!
    set st' := relaxEdge w u (spDist G w s u) st₀ v
    have hstep :
        st'.popped = st₀.popped ∧
        st'.popTime = st₀.popTime ∧
        st'.edgesScanned = st₀.edgesScanned + 1 ∧
        st'.heap.time ≥ st₀.heap.time ∧
        st'.dist u = (spDist G w s u : WithTop ℝ) ∧
        (∀ x, st'.dist x ≤ st₀.dist x) ∧
        (∀ x, x ∈ st₀.popped → st'.pushTime x = st₀.pushTime x) ∧
        st'.heap.BucketInv ∧
        (∀ x b, st'.popTime x = some b → b ≤ st'.heap.time) ∧
        st'.pushTime s = some 0 ∧
        st'.parent s = none ∧
        (∀ x, st'.pushTime x = none ↔ st'.dist x = ⊤) ∧
        (∀ x a, st'.pushTime x = some a → a < st'.heap.time) ∧
        (∀ x y a, st'.pushTime x = some a → st'.pushTime y = some a → x = y) ∧
        st'.heap.time = (Finset.univ.filter fun x ↦ (st'.pushTime x).isSome).card ∧
        (∀ x ∈ st'.popped,
          st'.dist x = (spDist G w s x : WithTop ℝ) ∧
          ∃ a b, st'.pushTime x = some a ∧ st'.popTime x = some b ∧ a < b) ∧
        (∀ x (d : ℝ), st'.dist x = (d : WithTop ℝ) → spDist G w s x ≤ d) ∧
        (∀ x ∈ st'.popped, x ≠ u → ∀ y, G.Adj x y →
          st'.dist y ≤ ((spDist G w s x + w x y : ℝ) : WithTop ℝ)) ∧
        (∀ x ∈ v :: done, st'.dist x ≤ ((spDist G w s u + w u x : ℝ) : WithTop ℝ)) ∧
        (∀ x a d, ((x, a), d) ∈ st'.heap.entries ↔
          x ∉ st'.popped ∧ st'.pushTime x = some a ∧ st'.dist x = (d : WithTop ℝ)) ∧
        (∀ x, x ≠ s → ∀ a, st'.pushTime x = some a →
          ∃ p ∈ st'.popped, st'.parent x = some p ∧ G.Adj p x ∧
            spDist G w s p ≤ spDist G w s x ∧
            ∃ b, st'.popTime p = some b ∧ b ≤ a) ∧
        st'.timeCost + st'.heap.potential ≤
          29 * st'.heap.time + 22 * st'.edgesScanned +
          ∑ x ∈ st'.popped.toFinset,
            (10 * Nat.log 2 (st'.popTimeVal x - st'.pushTimeVal x) + 12) := by
      -- Split on `st₀.dist v`!
      cases hdv : st₀.dist v with
      | top =>
        -- Branch 1: `v` newly discovered (`Push(v, cand)`)!
        have hv_unpushed : st₀.pushTime v = none := (hpush_none v).mpr hdv
        have hv_not_pop : v ∉ st₀.popped := fun hvpop ↦ by
          obtain ⟨hvd, _⟩ := hpop_dt v hvpop
          rw [hdv] at hvd; cases hvd
        have hv_ne_s : v ≠ s := fun hvs ↦ by
          rw [hvs, hs_push] at hv_unpushed; cases hv_unpushed
        have hv_fresh : v ∉ st₀.heap.entries.map fun p ↦ p.1.1 := by
          intro hmem
          obtain ⟨⟨⟨v', a'⟩, d'⟩, hp, hveq⟩ := List.mem_map.mp hmem
          dsimp only at hveq; subst hveq
          have hp' := (hheap_iff v' a' d').mp hp
          rw [hv_unpushed] at hp'; cases hp'.2.1
        have hpush := BucketHeap.push_spec hhinv (x := v) (k := spDist G w s u + w u v) hv_fresh
        rcases hp : st₀.heap.push v (spDist G w s u + w u v) with ⟨h', tP, cP⟩
        simp only [hp] at hpush
        obtain ⟨hinv', htime', _hsz', hent', htP, _hcP⟩ := hpush
        have hst'_eq : st' =
            { heap := h'
              dist := fun x ↦ if x = v then ((spDist G w s u + w u v : ℝ) : WithTop ℝ)
                else st₀.dist x
              parent := fun x ↦ if x = v then some u else st₀.parent x
              pushTime := fun x ↦ if x = v then some st₀.heap.time else st₀.pushTime x
              popTime := st₀.popTime
              popped := st₀.popped
              edgesScanned := st₀.edgesScanned + 1
              timeCost := st₀.timeCost + 1 + tP
              compCost := st₀.compCost + cP } := by
          simp only [st', relaxEdge, hdv, hp]
        rw [hst'_eq]
        have hdist_le : ∀ x,
            (if x = v then ((spDist G w s u + w u v : ℝ) : WithTop ℝ) else st₀.dist x) ≤
              st₀.dist x := by
          intro x
          by_cases hxv : x = v
          · subst hxv; simp [hdv]
          · simp [hxv]
        have hpush_pop_eq : ∀ x ∈ st₀.popped,
            (if x = v then some st₀.heap.time else st₀.pushTime x) = st₀.pushTime x := by
          intro x hx
          have hxv : x ≠ v := fun h ↦ hv_not_pop (h ▸ hx)
          simp [hxv]
        have hsum_eq :
            ∑ x ∈ st₀.popped.toFinset,
              (10 * Nat.log 2 ((st₀.popTime x).getD 0 -
                (if x = v then some st₀.heap.time else st₀.pushTime x).getD 0) + 12) =
            ∑ x ∈ st₀.popped.toFinset,
              (10 * Nat.log 2 (st₀.popTimeVal x - st₀.pushTimeVal x) + 12) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [hpush_pop_eq x (List.mem_toFinset.mp hx)]
          rfl
        refine ⟨rfl, rfl, rfl, by dsimp only; omega, ?_, hdist_le, hpush_pop_eq, hinv', ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have huv_ne : u ≠ v := fun h ↦ hv_not_pop (h ▸ hu_mem)
          simp [huv_ne, hu_dist]
        · intro x b hx; have := hpt_le x b hx; dsimp only; omega
        · simp [hv_ne_s.symm, hs_push]
        · simp [hv_ne_s.symm, hs_par]
        · intro x
          by_cases hxv : x = v
          · subst x; simp
          · simp [hxv, hpush_none x]
        · intro x a ha
          by_cases hxv : x = v
          · subst x; simp only [↓reduceIte, Option.some.injEq] at ha; dsimp only; omega
          · simp only [hxv, ↓reduceIte] at ha
            have := hpush_lt x a ha; dsimp only; omega
        · intro x y a hx hy
          by_cases hxv : x = v <;> by_cases hyv : y = v
          · exact hxv.trans hyv.symm
          · simp only [hxv, ↓reduceIte, Option.some.injEq] at hx
            simp only [hyv, ↓reduceIte] at hy
            have := hpush_lt y a hy; omega
          · simp only [hxv, ↓reduceIte] at hx
            simp only [hyv, ↓reduceIte, Option.some.injEq] at hy
            have := hpush_lt x a hx; omega
          · simp only [hxv, hyv, ↓reduceIte] at hx hy
            exact hpush_inj x y a hx hy
        · have hfilt : (Finset.univ.filter fun x ↦
              (if x = v then some st₀.heap.time else st₀.pushTime x).isSome) =
              insert v (Finset.univ.filter fun x ↦ (st₀.pushTime x).isSome) := by
            ext x; by_cases hxv : x = v <;> simp [hxv]
          have hnotmem : v ∉ Finset.univ.filter fun x ↦ (st₀.pushTime x).isSome := by
            simp [hv_unpushed]
          rw [hfilt, Finset.card_insert_of_notMem hnotmem, ← htime_eq, htime']
        · intro x hx
          have hxv : x ≠ v := fun h ↦ hv_not_pop (h ▸ hx)
          simpa [hxv] using hpop_dt x hx
        · intro x d hd
          by_cases hxv : x = v
          · subst hxv
            simp only [↓reduceIte, WithTop.coe_inj] at hd
            exact hd ▸ hcand_ge
          · simp only [hxv, ↓reduceIte] at hd
            exact hdist_ge x d hd
        · intro x hx hxu y hxy
          exact (hdist_le y).trans (hrel_other x hx hxu y hxy)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · exact (hdist_le x).trans (hrel_done x hx)
        · intro x a d
          rw [hent'.mem_iff, List.mem_cons, hheap_iff]
          by_cases hxv : x = v
          · subst x
            simp only [↓reduceIte, Prod.mk.injEq, true_and, hv_unpushed, reduceCtorEq, false_and,
              and_false, or_false, Option.some.injEq, WithTop.coe_inj, hv_not_pop,
              not_false_eq_true]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
          · simp [hxv]
        · intro x hxs a ha
          by_cases hxv : x = v
          · subst x
            simp only [↓reduceIte, Option.some.injEq] at ha
            obtain ⟨b_u, hbu, hbu_le⟩ := hu_pop
            exact ⟨u, hu_mem, by simp, huv, hpleu u hu_mem v hv_not_pop, b_u, hbu, ha ▸ hbu_le⟩
          · simp only [hxv, ↓reduceIte] at ha
            obtain ⟨p, hp, hpar, hadj, hsp_le, b, hbp, hba⟩ := hpar_spec x hxs a ha
            exact ⟨p, hp, by simp [hxv, hpar], hadj, hsp_le, b, hbp, hba⟩
        · dsimp only [DijkstraState.popTimeVal, DijkstraState.pushTimeVal]
          rw [hsum_eq]
          omega
      | coe dv =>
        -- Branch 2: `v` already discovered! Check whether `v` is still in `H` (`popTime v = none`).
        cases hpopv : st₀.popTime v with
        | some bv =>
          -- Already popped: `v` already has optimal `spDist G w s v ≤ spDist G w s u + w u v`!
          have hv_pop : v ∈ st₀.popped := (hpt_iff v).mp (by simp [hpopv])
          have hst'_eq : st' =
              { st₀ with edgesScanned := st₀.edgesScanned + 1, timeCost := st₀.timeCost + 1 } := by
            simp only [st', relaxEdge, hdv, hpopv]
          rw [hst'_eq]
          refine ⟨rfl, rfl, rfl, le_rfl, hu_dist, fun _ ↦ le_rfl, fun _ _ ↦ rfl, hhinv, hpt_le,
            hs_push, hs_par, hpush_none, hpush_lt, hpush_inj, htime_eq, hpop_dt, hdist_ge,
            hrel_other, ?_, hheap_iff, hpar_spec, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · rw [(hpop_dt x hv_pop).1]
              exact WithTop.coe_le_coe.mpr hcand_ge
            · exact hrel_done x hx
          · dsimp only [DijkstraState.popTimeVal, DijkstraState.pushTimeVal] at hpot_bd ⊢
            omega
        | none =>
          -- `v` is currently in `H`!
          have hv_not_pop : v ∉ st₀.popped := fun hvpop ↦ by
            have := (hpt_iff v).mpr hvpop
            rw [hpopv] at this; simp at this
          cases hpushv : st₀.pushTime v with
          | none =>
            have := (hpush_none v).mp hpushv
            rw [hdv] at this; cases this
          | some a_v =>
            by_cases hlt : spDist G w s u + w u v < dv
            · -- Subbranch 2a: `cand < dv` -> `H.decreaseKey v a_v cand`!
              have hmem_heap : ((v, a_v), dv) ∈ st₀.heap.entries :=
                (hheap_iff v a_v dv).mpr ⟨hv_not_pop, hpushv, hdv⟩
              have hdec := BucketHeap.decreaseKey_spec hhinv hmem_heap hlt.le
              rcases hd : st₀.heap.decreaseKey v a_v (spDist G w s u + w u v) with ⟨h', tD, cD⟩
              simp only [hd] at hdec
              obtain ⟨hinv', htime', _hsz', hent', htD, _hcD⟩ := hdec
              have hst'_eq : st' =
                  { st₀ with
                    heap := h'
                    dist := fun x ↦ if x = v then ((spDist G w s u + w u v : ℝ) : WithTop ℝ)
                      else st₀.dist x
                    edgesScanned := st₀.edgesScanned + 1
                    timeCost := st₀.timeCost + 2 + tD
                    compCost := st₀.compCost + 1 + cD } := by
                simp only [st', relaxEdge, hdv, hpopv, hpushv, hlt, ↓reduceIte, hd]
              rw [hst'_eq]
              have hdist_le : ∀ x,
                  (if x = v then ((spDist G w s u + w u v : ℝ) : WithTop ℝ) else st₀.dist x) ≤
                    st₀.dist x := by
                intro x
                by_cases hxv : x = v
                · subst x; rw [hdv]; simp only [↓reduceIte]; exact WithTop.coe_le_coe.mpr hlt.le
                · simp [hxv]
              refine ⟨rfl, rfl, rfl, by dsimp only; omega, ?_, hdist_le, fun _ _ ↦ rfl, hinv', ?_,
                hs_push, hs_par, ?_, ?_, hpush_inj, by dsimp only; rw [htime', htime_eq], ?_, ?_,
                ?_, ?_, ?_, hpar_spec, ?_⟩
              · have huv_ne : u ≠ v := fun h ↦ hv_not_pop (h ▸ hu_mem)
                simp [huv_ne, hu_dist]
              · intro x b hx; rw [htime']; exact hpt_le x b hx
              · intro x
                by_cases hxv : x = v
                · subst hxv; simp [hpushv]
                · simp [hxv, hpush_none x]
              · intro x a ha; rw [htime']; exact hpush_lt x a ha
              · intro x hx
                have hxv : x ≠ v := fun h ↦ hv_not_pop (h ▸ hx)
                simpa [hxv] using hpop_dt x hx
              · intro x d hx
                by_cases hxv : x = v
                · subst hxv
                  simp only [↓reduceIte, WithTop.coe_inj] at hx
                  exact hx ▸ hcand_ge
                · simp only [hxv, ↓reduceIte] at hx
                  exact hdist_ge x d hx
              · intro x hx hxu y hxy
                exact (hdist_le y).trans (hrel_other x hx hxu y hxy)
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · simp
                · exact (hdist_le x).trans (hrel_done x hx)
              · intro x a d
                rw [hent'.mem_iff]
                constructor
                · intro hmem
                  obtain ⟨q, hq, ⟨_, hq2⟩ | ⟨hqne, hq2⟩⟩ := mem_updateEntries_elim hmem
                  · injection hq2 with hxa hd_eq
                    injection hxa with hxv ha_eq
                    subst x a d
                    exact ⟨hv_not_pop, hpushv, by simp⟩
                  · rcases q with ⟨⟨qx, qa⟩, qd⟩
                    injection hq2 with hxa hqd
                    injection hxa with hqx hqa
                    subst qx qa qd
                    have hq' := (hheap_iff x a d).mp hq
                    have hqxv : x ≠ v := by
                      intro heq
                      apply hqne
                      have haeq : a = a_v := by
                        rw [heq, hpushv] at hq'; exact (Option.some.inj hq'.2.1).symm
                      exact Prod.ext heq haeq
                    exact ⟨hq'.1, hq'.2.1, by simp [hqxv, hq'.2.2]⟩
                · rintro ⟨hxnp, hxpush, hxdist⟩
                  by_cases hxv : x = v
                  · subst x
                    simp only [↓reduceIte, WithTop.coe_inj] at hxdist
                    rw [hpushv] at hxpush
                    injection hxpush with haeq
                    subst a d
                    have h1 : (v, a_v) ∈
                        (updateEntries (v, a_v) (spDist G w s u + w u v) st₀.heap.entries).map
                          Prod.fst := by
                      rw [map_fst_updateEntries]
                      exact List.mem_map.mpr ⟨((v, a_v), dv), hmem_heap, rfl⟩
                    obtain ⟨r, hr, hr1⟩ := List.mem_map.mp h1
                    obtain ⟨_, _, ⟨_, rfl⟩ | ⟨hne, rfl⟩⟩ := mem_updateEntries_elim hr
                    · exact hr
                    · exact (hne hr1).elim
                  · simp only [hxv, ↓reduceIte] at hxdist
                    have hq0 : ((x, a), d) ∈ st₀.heap.entries :=
                      (hheap_iff x a d).mpr ⟨hxnp, hxpush, hxdist⟩
                    have hne : (x, a) ≠ (v, a_v) := fun h ↦ hxv (congrArg Prod.fst h)
                    have h1 : (x, a) ∈
                        (updateEntries (v, a_v) (spDist G w s u + w u v) st₀.heap.entries).map
                          Prod.fst := by
                      rw [map_fst_updateEntries]
                      exact List.mem_map.mpr ⟨((x, a), d), hq0, rfl⟩
                    obtain ⟨r, hr, hr1⟩ := List.mem_map.mp h1
                    obtain ⟨q, hq, ⟨_, hrq⟩ | ⟨_, hrq⟩⟩ := mem_updateEntries_elim hr
                    · rw [hrq] at hr1; exact (hne hr1.symm).elim
                    · rw [hrq] at hr1 hr
                      rcases q with ⟨⟨qx, qa⟩, qd⟩
                      dsimp only at hr1
                      injection hr1 with hqx hqa
                      subst qx qa
                      have hq' := (hheap_iff x a qd).mp hq
                      rw [hxdist] at hq'
                      have hqd : qd = d := WithTop.coe_injective hq'.2.2.symm
                      exact hqd ▸ hr
              · dsimp only [DijkstraState.popTimeVal, DijkstraState.pushTimeVal] at hpot_bd ⊢
                omega
            · -- Subbranch 2b: `dv ≤ cand`: no heap update!
              have hle : dv ≤ spDist G w s u + w u v := le_of_not_gt hlt
              have hst'_eq : st' =
                  { st₀ with
                    edgesScanned := st₀.edgesScanned + 1
                    timeCost := st₀.timeCost + 2
                    compCost := st₀.compCost + 1 } := by
                simp only [st', relaxEdge, hdv, hpopv, hpushv, hlt, ↓reduceIte]
              rw [hst'_eq]
              refine ⟨rfl, rfl, rfl, le_rfl, hu_dist, fun _ ↦ le_rfl, fun _ _ ↦ rfl, hhinv, hpt_le,
                hs_push, hs_par, hpush_none, hpush_lt, hpush_inj, htime_eq, hpop_dt, hdist_ge,
                hrel_other, ?_, hheap_iff, hpar_spec, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · rw [hdv]; exact WithTop.coe_le_coe.mpr hle
                · exact hrel_done x hx
              · dsimp only [DijkstraState.popTimeVal, DijkstraState.pushTimeVal] at hpot_bd ⊢
                omega
    obtain ⟨hpop', hpt', hedg', htime_ge, hudist', _, _, hhinv', hpt_le', hs_push', hs_par',
      hpush_none', hpush_lt', hpush_inj', htime_eq', hpop_dt', hdist_ge', hrel_other',
      hrel_done', hheap_iff', hpar_spec', hpot_bd'⟩ := hstep
    obtain ⟨b_u, hbu, hbu_le⟩ := hu_pop
    have hu_pop' : ∃ b_u, st'.popTime u = some b_u ∧ b_u ≤ st'.heap.time :=
      ⟨b_u, hpt' ▸ hbu, le_trans hbu_le htime_ge⟩
    have hpre' := ih (st₀ := st') (hpop' ▸ hu_mem) hudist' hu_pop' hrest_adj (v :: done)
      ⟨hhinv', hpop' ▸ hplen, hpop' ▸ hpnd, hpop' ▸ hpsort, hpop' ▸ hpleu,
        by rw [hpt', hpop']; exact hpt_iff, hpt_le', hs_push', hpt' ▸ hs_pop, hs_par',
        hpush_none', hpush_lt', hpush_inj', htime_eq', hpop_dt', hdist_ge', hrel_other',
        hrel_done', hheap_iff', hpar_spec', hpot_bd'⟩
    dsimp only [relaxNeighbors]
    refine ⟨hpre'.1.trans hpop', hpre'.2.1.trans hpt', by
        have h1 := hpre'.2.2.1; dsimp only [st'] at h1 hedg'; simp only [List.length_cons]; omega,
      hpre'.2.2.2.1, hpre'.2.2.2.2.1,
      hpre'.2.2.2.2.2.1, hpre'.2.2.2.2.2.2.1, hpre'.2.2.2.2.2.2.2.1, hpre'.2.2.2.2.2.2.2.2.1,
      hpre'.2.2.2.2.2.2.2.2.2.1, hpre'.2.2.2.2.2.2.2.2.2.2.1, hpre'.2.2.2.2.2.2.2.2.2.2.2.1,
      hpre'.2.2.2.2.2.2.2.2.2.2.2.2.1, hpre'.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_,
      hpre'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpre'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpre'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    intro x hx
    have hx' : x ∈ (v :: done) ++ rest := by
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      tauto
    exact hpre'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx'

/-- One outer iteration `k → k + 1` of Algorithm 1 preserves `DijkstraInv`. -/
private theorem dijkstraStep_inv {G : Digraph V} {adj : V → List V}
    (hadj : ∀ u v, v ∈ adj u ↔ G.Adj u v)
    {w : V → V → ℝ} (hw : IsPosWeight G w) {s : V} (hreach : AllReachable G s)
    {k : ℕ} (hk : k < Fintype.card V) {st : DijkstraState V}
    (hinv : DijkstraInv G adj w s k st) :
    DijkstraInv G adj w s (k + 1) (dijkstraStep adj w st) := by
  -- Find an unpopped vertex `v*` minimizing `spDist G w s`.
  let unpopped : Finset V := Finset.univ.filter fun v ↦ v ∉ st.popped
  have hunpop_ne : unpopped.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall : Finset.univ ⊆ st.popped.toFinset := by
      intro v _
      by_contra hnot
      have hmem : v ∈ unpopped := Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        fun hv ↦ hnot (List.mem_toFinset.mpr hv)⟩
      rw [hempty] at hmem; cases hmem
    have hcard : Fintype.card V ≤ st.popped.length := by
      calc Fintype.card V = Finset.univ.card := rfl
        _ ≤ st.popped.toFinset.card := Finset.card_le_card hall
        _ = st.popped.length := List.toFinset_card_of_nodup hinv.popped_nodup
    have hplen := hinv.popped_len
    omega
  obtain ⟨v_star, hv_star_mem, hv_star_min⟩ :=
    Finset.exists_min_image unpopped (spDist G w s) hunpop_ne
  have hv_star_not_pop : v_star ∉ st.popped := (Finset.mem_filter.mp hv_star_mem).2
  -- Show there exists some vertex `y` currently in `st.heap` with `dist y ≤ spDist s v_star`!
  have hex_in_heap :
      ∃ y a_y d_y, ((y, a_y), d_y) ∈ st.heap.entries ∧ d_y ≤ spDist G w s v_star := by
    by_cases hs_pop : s ∈ st.popped
    · obtain ⟨p_star, _, hp_star⟩ :=
        exists_shortest_walk G hw (AllReachable.to_reachable G hreach v_star)
      have hs_fin : s ∈ st.popped.toFinset := List.mem_toFinset.mpr hs_pop
      have hv_fin : v_star ∉ st.popped.toFinset := fun h ↦ hv_star_not_pop (List.mem_toFinset.mp h)
      obtain ⟨x, y, hx_fin, hy_fin, hxy, _, hle⟩ :=
        exists_crossing_edge' hw hs_fin hv_fin p_star
      have hx_pop : x ∈ st.popped := List.mem_toFinset.mp hx_fin
      have hy_not_pop : y ∉ st.popped := fun h ↦ hy_fin (List.mem_toFinset.mpr h)
      have hrel := hinv.popped_edges_relaxed x hx_pop y hxy
      cases hdy : st.dist y with
      | top =>
        rw [hdy] at hrel
        exact absurd hrel (not_le_of_gt (WithTop.coe_lt_top _))
      | coe dy =>
        rw [hdy] at hrel
        have hdy_le : dy ≤ spDist G w s x + w x y := WithTop.coe_le_coe.mp hrel
        cases hpy : st.pushTime y with
        | none =>
          have := (hinv.pushTime_none_iff y).mp hpy
          rw [hdy] at this; cases this
        | some a_y =>
          refine ⟨y, a_y, dy, (hinv.heap_entries_iff y a_y dy).mpr ⟨hy_not_pop, hpy, hdy⟩, ?_⟩
          linarith
    · -- `s ∉ st.popped`, so `s` itself is in `st.heap` with key `0 ≤ spDist s v_star`!
      exact ⟨s, 0, 0,
        (hinv.heap_entries_iff s 0 0).mpr ⟨hs_pop, hinv.source_push, hinv.source_dist⟩,
        spDist_nonneg G hw (AllReachable.to_reachable G hreach v_star)⟩
  obtain ⟨y₀, ay₀, dy₀, hy₀_mem, hdy₀_le⟩ := hex_in_heap
  have hheap_pos : 0 < st.heap.size := by
    by_contra h0
    have hz : st.heap.size = 0 := by omega
    have h1 := (BucketHeap.entries_perm_flatten_buckets st.heap).subset hy₀_mem
    obtain ⟨l, hl, hyl⟩ := List.mem_flatten.mp h1
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    rw [BucketHeap.bucketEntries_eq] at hyl
    obtain ⟨l₂, hl₂, hyl₂⟩ := List.mem_flatten.mp hyl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl₂
    have hve := hinv.heap_inv.heaps_valid i hi e he
    have he_pos : 0 < e.heap.size := by
      rw [← hve.heap_valid.length_entries]
      exact List.length_pos_iff_exists_mem.mpr ⟨_, hyl₂⟩
    have hge1 : e.heap.size ≤ (st.heap.buckets[i].map fun u ↦ u.heap.size).sum :=
      FibTree.nat_mem_le_sum (List.mem_map.mpr ⟨e, he, rfl⟩)
    have hge2 : (st.heap.buckets[i].map fun u ↦ u.heap.size).sum ≤ st.heap.size := by
      rw [BucketHeap.size_eq]
      exact FibTree.nat_mem_le_sum (List.mem_map.mpr ⟨st.heap.buckets[i], hb, rfl⟩)
    omega
  obtain ⟨u, a_u, d_u, hpop_eq, hu_mem_h, hu_min_h, ha_lt_t, hhinv₁, htime₁, _hsz₁, hperm₁,
    htPop, _hcPop⟩ := BucketHeap.pop_spec hinv.heap_inv hheap_pos
  rcases hpop : st.heap.pop with ⟨p?, h₁, tPop, cPop⟩
  simp only [hpop] at hpop_eq hhinv₁ htime₁ hperm₁ htPop
  subst hpop_eq
  obtain ⟨hu_not_pop, hu_push, hu_dist⟩ := (hinv.heap_entries_iff u a_u d_u).mp hu_mem_h
  have hdu_eq : d_u = spDist G w s u := by
    have h1 : spDist G w s u ≤ d_u := hinv.dist_ge_spDist u d_u hu_dist
    have h2 : d_u ≤ dy₀ := hu_min_h _ hy₀_mem
    have h3 : spDist G w s v_star ≤ spDist G w s u :=
      hv_star_min u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_not_pop⟩)
    linarith
  have hu_le_unpop : ∀ v ∉ st.popped, spDist G w s u ≤ spDist G w s v := fun v hv ↦ by
    have h1 : spDist G w s v_star ≤ spDist G w s v :=
      hv_star_min v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
    have h2 : d_u ≤ dy₀ := hu_min_h _ hy₀_mem
    linarith
  -- Construct intermediate state `st₁` right after popping `u` (before relaxing `adj u`).
  let b_u := h₁.time
  let st₁ : DijkstraState V :=
    { st with
      heap := h₁
      popTime := fun x ↦ if x = u then some b_u else st.popTime x
      popped := st.popped ++ [u]
      timeCost := st.timeCost + tPop
      compCost := st.compCost + cPop }
  have hst₁_popTime_s : st₁.popTime s = some 1 := by
    cases k with
    | zero =>
      -- `st.popped = []` so `h₁.time = st.heap.time = 1` and `u = s`!
      have hpop_nil : st.popped = [] := List.eq_nil_of_length_eq_zero hinv.popped_len
      have hu_eq_s : u = s := by
        by_contra hne
        have hpos : 0 < spDist G w s u :=
          spDist_pos_of_ne G hw (AllReachable.to_reachable G hreach u) (Ne.symm hne)
        have hle := hu_le_unpop s (by simp [hpop_nil])
        rw [spDist_self G hw] at hle
        linarith
      have htime_1 : st.heap.time = 1 := by
        rw [hinv.time_eq_pushed]
        have hfilt : (Finset.univ.filter fun v : V ↦ (st.pushTime v).isSome) = {s} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hv
            cases hvp : st.pushTime v with
            | none => simp [hvp] at hv
            | some av =>
              by_contra hvs
              obtain ⟨p, hp, _, _, _⟩ := hinv.parent_spec v hvs av hvp
              rw [hpop_nil] at hp; cases hp
          · rintro rfl; simp [hinv.source_push]
        rw [hfilt, Finset.card_singleton]
      simp [st₁, hu_eq_s, b_u, htime₁, htime_1]
    | succ k' =>
      have hs_pop := hinv.source_pop (Nat.succ_pos k')
      have hu_ne_s : u ≠ s := fun h ↦ by
        subst h
        exact hu_not_pop ((hinv.popTime_some_iff u).mp (by simp [hs_pop]))
      simp [st₁, hu_ne_s.symm, hs_pop]
  have hst₁_heap_iff : ∀ v a d, ((v, a), d) ∈ st₁.heap.entries ↔
      v ∉ st₁.popped ∧ st₁.pushTime v = some a ∧ st₁.dist v = (d : WithTop ℝ) := by
    intro v a d
    have hnd_h : (st.heap.entries.map fun p ↦ p.1.1).Nodup := hinv.heap_inv.elem_nodup
    have hperm_fst : (st.heap.entries.map fun p ↦ p.1.1).Perm
        (u :: (h₁.entries.map fun p ↦ p.1.1)) := by
      simpa using hperm₁.map (fun p ↦ p.1.1)
    have hu_not_h1 : u ∉ h₁.entries.map fun p ↦ p.1.1 :=
      (List.nodup_cons.mp (hperm_fst.nodup_iff.mp hnd_h)).1
    constructor
    · intro hmem
      have hvu : v ≠ u := fun h ↦
        hu_not_h1 (List.mem_map.mpr ⟨((v, a), d), hmem, h⟩)
      have hmem0 : ((v, a), d) ∈ st.heap.entries :=
        hperm₁.symm.subset (List.mem_cons_of_mem _ hmem)
      obtain ⟨h1, h2, h3⟩ := (hinv.heap_entries_iff v a d).mp hmem0
      exact ⟨by simp [st₁, h1, hvu], h2, h3⟩
    · rintro ⟨hvnp, hvpush, hvdist⟩
      simp only [st₁, List.mem_append, List.mem_singleton, not_or] at hvnp
      have hmem0 : ((v, a), d) ∈ st.heap.entries :=
        (hinv.heap_entries_iff v a d).mpr ⟨hvnp.1, hvpush, hvdist⟩
      rcases List.mem_cons.mp (hperm₁.subset hmem0) with heq | hmem1
      · injection heq with h1 _
        injection h1 with hvu _
        exact (hvnp.2 hvu).elim
      · exact hmem1
  have hst₁_pot : st₁.timeCost + st₁.heap.potential ≤
      29 * st₁.heap.time + 22 * st₁.edgesScanned +
      ∑ v ∈ st₁.popped.toFinset,
        (10 * Nat.log 2 (st₁.popTimeVal v - st₁.pushTimeVal v) + 12) := by
    have htofin : st₁.popped.toFinset = insert u st.popped.toFinset := by
      simp [st₁]
    have hunotfin : u ∉ st.popped.toFinset := fun h ↦ hu_not_pop (List.mem_toFinset.mp h)
    rw [htofin, Finset.sum_insert hunotfin]
    have hsum_rest :
        ∑ v ∈ st.popped.toFinset, (10 * Nat.log 2 (st₁.popTimeVal v - st₁.pushTimeVal v) + 12) =
        ∑ v ∈ st.popped.toFinset, (10 * Nat.log 2 (st.popTimeVal v - st.pushTimeVal v) + 12) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvu : v ≠ u := fun h ↦ hu_not_pop (h ▸ List.mem_toFinset.mp hv)
      simp [st₁, DijkstraState.popTimeVal, DijkstraState.pushTimeVal, hvu]
    rw [hsum_rest]
    have hu_vals : st₁.popTimeVal u = st.heap.time ∧ st₁.pushTimeVal u = a_u := by
      simp [st₁, DijkstraState.popTimeVal, DijkstraState.pushTimeVal, b_u, htime₁, hu_push]
    rw [hu_vals.1, hu_vals.2]
    have hbase := hinv.time_pot_bound
    dsimp only [st₁] at htime₁ ⊢
    omega
  -- Apply `relaxNeighbors_inv` to `adj u`!
  have hpre_st₁ :
      st₁.heap.BucketInv ∧
      st₁.popped.length = k + 1 ∧
      st₁.popped.Nodup ∧
      (∀ i j (hi : i < st₁.popped.length) (hj : j < st₁.popped.length),
        i < j → spDist G w s st₁.popped[i] ≤ spDist G w s st₁.popped[j]) ∧
      (∀ x ∈ st₁.popped, ∀ y ∉ st₁.popped, spDist G w s x ≤ spDist G w s y) ∧
      (∀ v, (st₁.popTime v).isSome ↔ v ∈ st₁.popped) ∧
      (∀ v b, st₁.popTime v = some b → b ≤ st₁.heap.time) ∧
      st₁.pushTime s = some 0 ∧
      st₁.popTime s = some 1 ∧
      st₁.parent s = none ∧
      (∀ v, st₁.pushTime v = none ↔ st₁.dist v = ⊤) ∧
      (∀ v a, st₁.pushTime v = some a → a < st₁.heap.time) ∧
      (∀ x y a, st₁.pushTime x = some a → st₁.pushTime y = some a → x = y) ∧
      st₁.heap.time = (Finset.univ.filter fun v ↦ (st₁.pushTime v).isSome).card ∧
      (∀ v ∈ st₁.popped,
        st₁.dist v = (spDist G w s v : WithTop ℝ) ∧
        ∃ a b, st₁.pushTime v = some a ∧ st₁.popTime v = some b ∧ a < b) ∧
      (∀ v (d : ℝ), st₁.dist v = (d : WithTop ℝ) → spDist G w s v ≤ d) ∧
      (∀ x ∈ st₁.popped, x ≠ u → ∀ v, G.Adj x v →
        st₁.dist v ≤ ((spDist G w s x + w x v : ℝ) : WithTop ℝ)) ∧
      (∀ v ∈ ([] : List V), st₁.dist v ≤ ((spDist G w s u + w u v : ℝ) : WithTop ℝ)) ∧
      (∀ v a d, ((v, a), d) ∈ st₁.heap.entries ↔
        v ∉ st₁.popped ∧ st₁.pushTime v = some a ∧ st₁.dist v = (d : WithTop ℝ)) ∧
      (∀ v, v ≠ s → ∀ a, st₁.pushTime v = some a →
        ∃ p ∈ st₁.popped, st₁.parent v = some p ∧ G.Adj p v ∧
          spDist G w s p ≤ spDist G w s v ∧
          ∃ b, st₁.popTime p = some b ∧ b ≤ a) ∧
      st₁.timeCost + st₁.heap.potential ≤
        29 * st₁.heap.time + 22 * st₁.edgesScanned +
        ∑ v ∈ st₁.popped.toFinset,
          (10 * Nat.log 2 (st₁.popTimeVal v - st₁.pushTimeVal v) + 12) := by
    refine ⟨hhinv₁, by simp [st₁, hinv.popped_len],
      List.nodup_append.mpr ⟨hinv.popped_nodup, List.nodup_singleton u, fun a ha b hb hab ↦ by
        simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hu_not_pop ha⟩,
      ?_, ?_, ?_, ?_, hinv.source_push, hst₁_popTime_s, hinv.source_parent,
      hinv.pushTime_none_iff, fun v a ha ↦ by rw [htime₁]; exact hinv.pushTime_lt_time v a ha,
      hinv.pushTime_inj, by rw [htime₁]; exact hinv.time_eq_pushed, ?_, hinv.dist_ge_spDist,
      ?_, (fun _ h ↦ by cases h), hst₁_heap_iff, ?_, hst₁_pot⟩
    · intro i j hi hj hij
      simp only [st₁, List.length_append, List.length_singleton] at hi hj
      by_cases hj_last : j = st.popped.length
      · have hilt : i < st.popped.length := by omega
        simp only [st₁, List.getElem_append_left hilt, hj_last, List.getElem_append_right le_rfl,
          Nat.sub_self, List.getElem_cons_zero]
        exact hinv.popped_le_unpopped _ (List.getElem_mem hilt) u hu_not_pop
      · have hjlt : j < st.popped.length := by omega
        have hilt : i < st.popped.length := by omega
        simp only [st₁, List.getElem_append_left hilt, List.getElem_append_left hjlt]
        exact hinv.popped_sorted i j hilt hjlt hij
    · intro x hx y hy
      simp only [st₁, List.mem_append, List.mem_singleton, not_or] at hx hy
      rcases hx with hx | rfl
      · exact hinv.popped_le_unpopped x hx y hy.1
      · exact hu_le_unpop y hy.1
    · intro v
      by_cases hvu : v = u
      · subst hvu; simp [st₁]
      · simp [st₁, hvu, hinv.popTime_some_iff v]
    · intro v b hv
      by_cases hvu : v = u
      · subst hvu
        simp only [st₁, ↓reduceIte, Option.some.injEq] at hv
        dsimp only [st₁, b_u] at hv ⊢
        omega
      · simp only [st₁, hvu, ↓reduceIte] at hv
        rw [htime₁]; exact hinv.popTime_le_time v b hv
    · intro v hv
      simp only [st₁, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · have hvu : v ≠ u := fun h ↦ hu_not_pop (h ▸ hv)
        simpa [st₁, hvu] using hinv.popped_dist_and_ts v hv
      · refine ⟨hdu_eq ▸ hu_dist, a_u, b_u, hu_push, by simp [st₁], ?_⟩
        dsimp only [b_u]
        omega
    · intro x hx hxu v hxv
      simp only [st₁, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hinv.popped_edges_relaxed x hx v hxv
      · exact (hxu rfl).elim
    · intro v hvs a ha
      obtain ⟨p, hp, hpar, hgp, hsp_le, b, hbp, hba⟩ := hinv.parent_spec v hvs a ha
      have hpu : p ≠ u := fun h ↦ hu_not_pop (h ▸ hp)
      exact ⟨p, by simp [st₁, hp], hpar, hgp, hsp_le, b, by simp [st₁, hpu, hbp], hba⟩
  have hrel := relaxNeighbors_inv (st₀ := st₁) hw (by simp [st₁]) (hdu_eq ▸ hu_dist)
    ⟨b_u, by simp [st₁], le_rfl⟩ (AllReachable.to_reachable G hreach u) (adj u)
    (fun v hv ↦ (hadj u v).mp hv) [] hpre_st₁
  unfold dijkstraStep
  dsimp only
  rw [hpop]
  dsimp only
  rw [hdu_eq]
  refine
    { heap_inv := hrel.2.2.2.1
      popped_len := by rw [hrel.1]; simp [st₁, hinv.popped_len]
      popped_nodup := hrel.1 ▸ hpre_st₁.2.2.1
      popped_sorted := hrel.1 ▸ hpre_st₁.2.2.2.1
      popped_le_unpopped := hrel.1 ▸ hpre_st₁.2.2.2.2.1
      popTime_some_iff := by rw [hrel.2.1, hrel.1]; exact hpre_st₁.2.2.2.2.2.1
      popTime_le_time := hrel.2.2.2.2.1
      source_push := hrel.2.2.2.2.2.1
      source_pop := fun _ ↦ hrel.2.1 ▸ hst₁_popTime_s
      source_dist := by
        have hs_mem : s ∈ (relaxNeighbors w u (spDist G w s u) (adj u) st₁).popped := by
          rw [hrel.1]
          exact (hpre_st₁.2.2.2.2.2.1 s).mp (by simp [hst₁_popTime_s])
        have hs_eq := (hrel.2.2.2.2.2.2.2.2.2.2.2.1 s hs_mem).1
        rwa [spDist_self G hw] at hs_eq
      source_parent := hrel.2.2.2.2.2.2.1
      pushTime_none_iff := hrel.2.2.2.2.2.2.2.1
      pushTime_lt_time := hrel.2.2.2.2.2.2.2.2.1
      pushTime_inj := hrel.2.2.2.2.2.2.2.2.2.1
      time_eq_pushed := hrel.2.2.2.2.2.2.2.2.2.2.1
      popped_dist_and_ts := hrel.2.2.2.2.2.2.2.2.2.2.2.1
      dist_ge_spDist := hrel.2.2.2.2.2.2.2.2.2.2.2.2.1
      popped_edges_relaxed := fun x hx v hxv ↦ by
        by_cases hxu : x = u
        · subst hxu
          exact hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v (by simp [(hadj x v).mpr hxv])
        · exact hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx hxu v hxv
      heap_entries_iff := hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      parent_spec := hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      edgesScanned_eq := by
        rw [hrel.2.2.1, hrel.1]
        have htofin : st₁.popped.toFinset = insert u st.popped.toFinset := by
          simp [st₁]
        have hunotfin : u ∉ st.popped.toFinset := fun h ↦ hu_not_pop (List.mem_toFinset.mp h)
        rw [htofin, Finset.sum_insert hunotfin, ← hinv.edgesScanned_eq]
        dsimp only [st₁]
        omega
      time_pot_bound := hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }

/-- Full loop invariant for `dijkstraLoop` after `k ≤ Fintype.card V` iterations. -/
theorem dijkstraLoop_inv {G : Digraph V} {adj : V → List V}
    (hadj : ∀ u v, v ∈ adj u ↔ G.Adj u v)
    {w : V → V → ℝ} (hw : IsPosWeight G w) {s : V} (hreach : AllReachable G s)
    {k : ℕ} (hk : k ≤ Fintype.card V) :
    DijkstraInv G adj w s k (dijkstraLoop adj w k (dijkstraInit s)) := by
  -- Prove by induction on `k`, noticing `dijkstraLoop` applies `dijkstraStep` from the inside out:
  -- wait: `dijkstraLoop (k+1) st = dijkstraLoop k (dijkstraStep st)`!
  -- Generalize over `j` so `dijkstraInv j st → dijkstraInv (j + k) (dijkstraLoop k st)`!
  suffices hgen : ∀ (m j : ℕ) (st : DijkstraState V), j + m ≤ Fintype.card V →
      DijkstraInv G adj w s j st →
      DijkstraInv G adj w s (j + m) (dijkstraLoop adj w m st) by
    simpa using hgen k 0 (dijkstraInit s) (by omega) (dijkstraInit_inv G adj hw s)
  intro m
  induction m with
  | zero => intro j st _ hinv; simpa [dijkstraLoop] using hinv
  | succ m ih =>
    intro j st hjm hinv
    have hstep := dijkstraStep_inv hadj hw hreach (by omega) hinv
    have hrec := ih (j + 1) (dijkstraStep adj w st) (by omega) hstep
    have heq : j + 1 + m = j + (m + 1) := by omega
    simpa [dijkstraLoop, heq] using hrec

/-! ## Main correctness, Corollary `\ref{cor:runtime}`, and Observation (`main.tex:526-529`) -/

/-- Full correctness of Algorithm 1 (`dijkstraRun G w s`): exact shortest-path distances,
non-decreasing extraction order (matching `distOrder` under `HasDistinctDists`), valid timestamps
`1 ≤ a_v < b_v ≤ |V|` on `V \ {s}`, and valid exploration tree `T` with `b_u ≤ a_v` on every tree
edge `(u, v) ∈ T`. -/
theorem dijkstraRun_correct (G : Digraph V) {w : V → V → ℝ} (hw : IsPosWeight G w)
    {s : V} (hreach : AllReachable G s) :
    let res := dijkstraRun G w s
    res.popped.length = Fintype.card V ∧
    res.popped.Nodup ∧
    (∀ v, v ∈ res.popped) ∧
    (∀ v, res.dist v = (spDist G w s v : WithTop ℝ)) ∧
    (∀ i j (hi : i < res.popped.length) (hj : j < res.popped.length),
      i < j → spDist G w s res.popped[i] ≤ spDist G w s res.popped[j]) ∧
    res.pushTime s = some 0 ∧
    res.popTime s = some 1 ∧
    res.parent s = none ∧
    (∀ v, v ≠ s → ∃ a b, res.pushTime v = some a ∧ res.popTime v = some b ∧
      1 ≤ a ∧ a < b ∧ b ≤ Fintype.card V) ∧
    (∀ u v a, res.pushTime u = some a → res.pushTime v = some a → u = v) ∧
    (∀ v, v ≠ s → ∃ u, res.parent v = some u ∧ G.Adj u v ∧
      spDist G w s u ≤ spDist G w s v ∧ res.popTimeVal u ≤ res.pushTimeVal v) := by
  set res := dijkstraRun G w s
  have hinv : DijkstraInv G (defaultAdjList G) w s (Fintype.card V) res :=
    dijkstraLoop_inv (mem_defaultAdjList_iff G) hw hreach (le_refl (Fintype.card V))
  have hall_mem : ∀ v : V, v ∈ res.popped := by
    intro v
    have htofin : res.popped.toFinset = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [List.toFinset_card_of_nodup hinv.popped_nodup, hinv.popped_len]
    have hv : v ∈ res.popped.toFinset := by rw [htofin]; exact Finset.mem_univ v
    exact List.mem_toFinset.mp hv
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  have htime_eq : res.heap.time = Fintype.card V := by
    rw [hinv.time_eq_pushed]
    have hfilt : (Finset.univ.filter fun v : V ↦ (res.pushTime v).isSome) = Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨_, a, _, hap, _, _⟩ := hinv.popped_dist_and_ts v (hall_mem v)
      simp [hap]
    rw [hfilt]; rfl
  refine ⟨hinv.popped_len, hinv.popped_nodup, hall_mem,
    fun v ↦ (hinv.popped_dist_and_ts v (hall_mem v)).1, hinv.popped_sorted,
    hinv.source_push, hinv.source_pop hcard_pos, hinv.source_parent, ?_, hinv.pushTime_inj, ?_⟩
  · intro v hvs
    obtain ⟨_, a, b, hap, hbp, hab⟩ := hinv.popped_dist_and_ts v (hall_mem v)
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      exact hvs (hinv.pushTime_inj v s 0 (ha0 ▸ hap) hinv.source_push)
    have hb_le : b ≤ Fintype.card V := htime_eq ▸ hinv.popTime_le_time v b hbp
    exact ⟨a, b, hap, hbp, ha_pos, hab, hb_le⟩
  · intro v hvs
    obtain ⟨_, a, _, hap, _, _⟩ := hinv.popped_dist_and_ts v (hall_mem v)
    obtain ⟨u, _, hpar, hadj, hsp_le, b, hbp, hba⟩ := hinv.parent_spec v hvs a hap
    refine ⟨u, hpar, hadj, hsp_le, ?_⟩
    simp only [DijkstraState.popTimeVal, DijkstraState.pushTimeVal, hbp, hap, Option.getD_some]
    exact hba

/-- Under `HasDistinctDists G w s`, `dijkstraRun G w s` pops `s` first and the remaining vertices
in the exact unique `distOrder G hdist` (`IsDistOrder`). -/
theorem dijkstraRun_isDistOrder (G : Digraph V) {w : V → V → ℝ} (hw : IsPosWeight G w)
    {s : V} (hreach : AllReachable G s) (hdist : HasDistinctDists G w s) :
    let res := dijkstraRun G w s
    (∀ h0 : 0 < res.popped.length, res.popped[0]'h0 = s) ∧
    ∀ i : Fin (Fintype.card {v : V // v ≠ s}),
      (distOrder G hdist i).1 = res.popped[i.1 + 1]'(by
        have hlen := (dijkstraRun_correct G hw hreach).1
        have hcard : Fintype.card {v : V // v ≠ s} = Fintype.card V - 1 := by
          rw [Fintype.card_subtype]
          have hfilt : (Finset.univ.filter fun v : V ↦ v ≠ s) = Finset.univ.erase s := by
            ext x; simp
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
        have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
        dsimp only [res]
        omega) := by
  obtain ⟨hlen, hnd, hall, _, hsort, _⟩ := dijkstraRun_correct G hw hreach
  set res := dijkstraRun G w s
  have hcard : Fintype.card {v : V // v ≠ s} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun v : V ↦ v ≠ s) = Finset.univ.erase s := by
      ext x; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  have h0_eq : ∀ h0 : 0 < res.popped.length, res.popped[0]'h0 = s := by
    intro h0
    by_contra hne
    obtain ⟨idx, hidx, hs_idx⟩ := List.mem_iff_getElem.mp (hall s)
    have hidx_pos : 0 < idx := by
      by_contra h0i
      have hi0 : idx = 0 := by omega
      subst hi0; exact hne hs_idx
    have hle := hsort 0 idx h0 hidx hidx_pos
    rw [hs_idx, spDist_self G hw] at hle
    have hpos_d := spDist_pos_of_ne G hw
      (AllReachable.to_reachable G hreach (res.popped[0]'h0)) (Ne.symm hne)
    linarith
  have hne_succ : ∀ i : Fin (Fintype.card {v : V // v ≠ s}),
      res.popped[i.1 + 1]'(by omega) ≠ s := by
    intro i heq
    have h0 : 0 < res.popped.length := by omega
    have hEq : (fun k : Fin res.popped.length ↦ res.popped[k.1]'k.2) ⟨i.1 + 1, by omega⟩ =
        (fun k : Fin res.popped.length ↦ res.popped[k.1]'k.2) ⟨0, h0⟩ :=
      heq.trans (h0_eq h0).symm
    have hidx_eq := Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp hnd) hEq)
    simp at hidx_eq
  let f : Fin (Fintype.card {v : V // v ≠ s}) → {v : V // v ≠ s} :=
    fun i ↦ ⟨res.popped[i.1 + 1]'(by omega), hne_succ i⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hv : (fun k : Fin res.popped.length ↦ res.popped[k.1]'k.2) ⟨i.1 + 1, by omega⟩ =
          (fun k : Fin res.popped.length ↦ res.popped[k.1]'k.2) ⟨j.1 + 1, by omega⟩ :=
        congrArg Subtype.val hij
      have hidx := Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp hnd) hv)
      exact Fin.ext (by dsimp only at hidx; omega)
    · intro ⟨v, hvs⟩
      obtain ⟨idx, hidx, hv⟩ := List.mem_iff_getElem.mp (hall v)
      have hidx_pos : 0 < idx := by
        by_contra h0i
        have hi0 : idx = 0 := by omega
        subst hi0
        exact hvs (hv.symm.trans (h0_eq hidx))
      refine ⟨⟨idx - 1, by omega⟩, Subtype.ext ?_⟩
      dsimp only [f]
      have hidx' : idx - 1 + 1 = idx := by omega
      simpa [hidx'] using hv
  let L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s} := Equiv.ofBijective f hbij
  have hL : IsDistOrder G w s L := IsDistOrder.mk G fun i j hij ↦ by
    have hle := hsort (i.1 + 1) (j.1 + 1) (by omega) (by omega) (by omega)
    have hne : res.popped[i.1 + 1]'(by omega) ≠ res.popped[j.1 + 1]'(by omega) := fun heq ↦ by
      have hv : (fun k : Fin res.popped.length ↦ res.popped[k.1]'k.2) ⟨i.1 + 1, by omega⟩ =
          (fun k : Fin res.popped.length ↦ res.popped[k.1]'k.2) ⟨j.1 + 1, by omega⟩ := heq
      have hidx := Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp hnd) hv)
      dsimp only at hidx; omega
    exact lt_of_le_of_ne hle (fun heq ↦ hne (HasDistinctDists.injective G hdist heq))
  have hLeq : distOrder G hdist = L := distOrder_eq G hdist hL
  refine ⟨h0_eq, fun i ↦ ?_⟩
  rw [hLeq]
  rfl

/-- Corollary `\ref{cor:runtime}` (`main.tex:393-396`): Dijkstra's algorithm with `BucketHeap`
runs in `O(m + ∑_{v ∈ V \ {s}} (1 + log₂(b_v - a_v)))` time. -/
theorem dijkstraRun_runtime_bound (G : Digraph V) {w : V → V → ℝ} (hw : IsPosWeight G w)
    {s : V} (hreach : AllReachable G s) :
    let res := dijkstraRun G w s
    res.timeCost ≤
      22 * edgeCount G + 41 * Fintype.card V +
      10 * ∑ v ∈ Finset.univ.erase s, Nat.log 2 (res.popTimeVal v - res.pushTimeVal v) := by
  set res := dijkstraRun G w s
  have hinv : DijkstraInv G (defaultAdjList G) w s (Fintype.card V) res :=
    dijkstraLoop_inv (mem_defaultAdjList_iff G) hw hreach (le_refl (Fintype.card V))
  obtain ⟨hlen, hnd, hall, _, _, hspush, hspop, _, _, _, _⟩ := dijkstraRun_correct G hw hreach
  have htofin : res.popped.toFinset = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [List.toFinset_card_of_nodup hnd, hlen]
  have hedg : res.edgesScanned = edgeCount G := by
    rw [hinv.edgesScanned_eq, htofin, sum_length_defaultAdjList]
  have htime : res.heap.time = Fintype.card V := by
    rw [hinv.time_eq_pushed]
    have hfilt : (Finset.univ.filter fun v : V ↦ (res.pushTime v).isSome) = Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨_, a, _, hap, _, _⟩ := hinv.popped_dist_and_ts v (hall v)
      simp [hap]
    rw [hfilt]; rfl
  have hpot := hinv.time_pot_bound
  rw [htofin, hedg, htime] at hpot
  have hsum_split :
      ∑ v : V, (10 * Nat.log 2 (res.popTimeVal v - res.pushTimeVal v) + 12) =
      12 * Fintype.card V +
      10 * ∑ v ∈ Finset.univ.erase s, Nat.log 2 (res.popTimeVal v - res.pushTimeVal v) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    have hs_zero : Nat.log 2 (res.popTimeVal s - res.pushTimeVal s) = 0 := by
      dsimp only [res, DijkstraState.popTimeVal, DijkstraState.pushTimeVal]
      rw [hspop, hspush]
      decide
    rw [hs_zero, zero_add]
    ring
  rw [hsum_split] at hpot
  omega

/-- Observation (`main.tex:526-529`): for any two consecutive bottleneck vertices `u` (at BFS
level `k`) and `v` (at BFS level `k + 1`), the edge `(u, v)` ALWAYS belongs to Dijkstra's
exploration tree `T` (`parent v = some u`), and `spDist G w s v = spDist G w s u + w u v`. -/
theorem dijkstraRun_bottleneck_parent (G : Digraph V) {w : V → V → ℝ} (hw : IsPosWeight G w)
    {s u v : V} (hreach : AllReachable G s)
    (hu : IsBottleneckVertex G s u) (hv : IsBottleneckVertex G s v)
    (hstep : hopDist G s v = hopDist G s u + 1) :
    (dijkstraRun G w s).parent v = some u ∧
    G.Adj u v ∧
    spDist G w s v = spDist G w s u + w u v := by
  have hadj_uv := bottleneck_consecutive_adj G hreach hu hstep
  have hdist_eq := bottleneck_spDist_eq_add G hw hreach hu hv hstep
  refine ⟨?_, hadj_uv, hdist_eq⟩
  have hvs : v ≠ s := by
    intro h; subst h; rw [hopDist_self G] at hstep; omega
  set res := dijkstraRun G w s
  have hinv : DijkstraInv G (defaultAdjList G) w s (Fintype.card V) res :=
    dijkstraLoop_inv (mem_defaultAdjList_iff G) hw hreach (le_refl (Fintype.card V))
  obtain ⟨_, _, hall, _, _, _, _, _, _, _, _⟩ := dijkstraRun_correct G hw hreach
  obtain ⟨_, a_v, b_v, hap_v, hbp_v, hab_v⟩ := hinv.popped_dist_and_ts v (hall v)
  obtain ⟨p, _, hpar_v, hgpv, hsp_p_le, b_p, hbp_p, hbp_le⟩ := hinv.parent_spec v hvs a_v hap_v
  -- Since `G.Adj p v`, `hopDist G s v ≤ hopDist G s p + 1`, so `hopDist G s p ≥ hopDist G s u`.
  have hhop_ge : hopDist G s u ≤ hopDist G s p := by
    have h1 := hopDist_adj_le G (AllReachable.to_reachable G hreach p) hgpv
    omega
  have hne_pv : p ≠ v := by
    intro h; subst h; rw [hbp_v] at hbp_p; injection hbp_p with heq; omega
  have hhop_lt : hopDist G s p < hopDist G s v := by
    by_contra hge
    have hlt := bottleneck_spDist_lt G hw hreach hv (by omega) hne_pv.symm
    linarith
  have hhop_eq : hopDist G s p = hopDist G s u := by omega
  have hp_eq_u : p = u := eq_of_isBottleneckVertex G hu hhop_eq
  exact hp_eq_u ▸ hpar_v

/-! ## Forward edges (`main.tex:499-502`, repaired vs. literal) -/

/-- Repaired definition of a forward edge (`main.tex:499-502`): a directed edge `(u, v) ∈ E` with
`spDist G w s v > spDist G w s u` that is NOT in Dijkstra's exploration tree `T`
(`parent v ≠ some u`). -/
def IsForwardEdge (G : Digraph V) (w : V → V → ℝ) (s : V) (u v : V) : Prop :=
  G.Adj u v ∧ spDist G w s u < spDist G w s v ∧ (dijkstraRun G w s).parent v ≠ some u

theorem isForwardEdge_iff (G : Digraph V) (w : V → V → ℝ) (s u v : V) :
    IsForwardEdge G w s u v ↔
      G.Adj u v ∧ spDist G w s u < spDist G w s v ∧ (dijkstraRun G w s).parent v ≠ some u := by
  rfl

/-- Number of forward edges `m_f(G, s, w)` under the repaired definition `(u, v) ∉ T`. -/
noncomputable def forwardEdgeCount (G : Digraph V) (w : V → V → ℝ) (s : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : V × V ↦ IsForwardEdge G w s e.1 e.2).card

theorem forwardEdgeCount_eq (G : Digraph V) (w : V → V → ℝ) (s : V)
    [DecidablePred fun e : V × V ↦ IsForwardEdge G w s e.1 e.2] :
    forwardEdgeCount G w s =
      (Finset.univ.filter fun e : V × V ↦ IsForwardEdge G w s e.1 e.2).card := by
  unfold forwardEdgeCount; congr 1; exact Finset.filter_congr_decidable _ _ _

/-- Literal definition written in `main.tex:500-501` (`(v, u) ∉ T` instead of `(u, v) ∉ T`), kept
explicitly to state and prove the Case-1 counterexample on directed paths (`Finding 2`). -/
def IsLiteralForwardEdge (G : Digraph V) (w : V → V → ℝ) (s : V) (u v : V) : Prop :=
  G.Adj u v ∧ spDist G w s u < spDist G w s v ∧ (dijkstraRun G w s).parent u ≠ some v

theorem isLiteralForwardEdge_iff (G : Digraph V) (w : V → V → ℝ) (s u v : V) :
    IsLiteralForwardEdge G w s u v ↔
      G.Adj u v ∧ spDist G w s u < spDist G w s v ∧ (dijkstraRun G w s).parent u ≠ some v := by
  rfl

/-- Number of literal forward edges under `main.tex:500-501`. -/
noncomputable def literalForwardEdgeCount (G : Digraph V) (w : V → V → ℝ) (s : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : V × V ↦ IsLiteralForwardEdge G w s e.1 e.2).card

theorem literalForwardEdgeCount_eq (G : Digraph V) (w : V → V → ℝ) (s : V)
    [DecidablePred fun e : V × V ↦ IsLiteralForwardEdge G w s e.1 e.2] :
    literalForwardEdgeCount G w s =
      (Finset.univ.filter fun e : V × V ↦ IsLiteralForwardEdge G w s e.1 e.2).card := by
  unfold literalForwardEdgeCount; congr 1; exact Finset.filter_congr_decidable _ _ _

omit [Fintype V] in
/-- `dijkstraLoop` splits additively across step counts. -/
theorem dijkstraLoop_add (adj : V → List V) (w : V → V → ℝ) (a b : ℕ) (st : DijkstraState V) :
    dijkstraLoop adj w (a + b) st =
      dijkstraLoop adj w b (dijkstraLoop adj w a st) := by
  induction a generalizing st with
  | zero => simp [dijkstraLoop]
  | succ a ih =>
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this, dijkstraLoop, dijkstraLoop]
    exact ih _

/-- `dijkstraRun` equals `Fintype.card V` steps of `dijkstraLoop`. -/
theorem dijkstraRun_eq_loop (G : Digraph V) (w : V → V → ℝ) (s : V) :
    dijkstraRun G w s = dijkstraLoop (defaultAdjList G) w (Fintype.card V) (dijkstraInit s) := by
  rfl

omit [Fintype V] in
/-- Once a vertex `v` is discovered (`st.dist v ≠ ⊤`), its exploration-tree `parent v` is
never modified by subsequent iterations of `dijkstraLoop`. -/
theorem dijkstraLoop_parent_eq_of_ne_top (adj : V → List V) (w : V → V → ℝ)
    (v : V) : ∀ (m : ℕ) (st : DijkstraState V), st.dist v ≠ ⊤ →
      (dijkstraLoop adj w m st).parent v = st.parent v := by
  have hrel : ∀ (u' : V) (du' : ℝ) (vs : List V) (st : DijkstraState V), st.dist v ≠ ⊤ →
      (relaxNeighbors w u' du' vs st).parent v = st.parent v ∧
      (relaxNeighbors w u' du' vs st).dist v ≠ ⊤ := by
    intro u' du' vs
    induction vs with
    | nil => intro st h; exact ⟨rfl, h⟩
    | cons x xs ih =>
      intro st hne
      have h1 : (relaxEdge w u' du' st x).parent v = st.parent v ∧
          (relaxEdge w u' du' st x).dist v ≠ ⊤ := by
        unfold relaxEdge; dsimp only
        cases hdx : st.dist x with
        | top =>
          have hvx : v ≠ x := fun h ↦ hne (h ▸ hdx)
          simp [hvx, hne]
        | coe dx =>
          cases st.popTime x with
          | some _ => exact ⟨rfl, hne⟩
          | none =>
            cases st.pushTime x with
            | none => exact ⟨rfl, hne⟩
            | some ax =>
              by_cases hlt : du' + w u' x < dx
              · simp only [hlt, ↓reduceIte]
                refine ⟨trivial, ?_⟩
                by_cases hvx : v = x
                · subst hvx; simp
                · simp [hvx, hne]
              · simp [hlt, hne]
      have h2 := ih (relaxEdge w u' du' st x) h1.2
      exact ⟨h2.1.trans h1.1, h2.2⟩
  intro m
  induction m with
  | zero => intro st _; rfl
  | succ m ih =>
    intro st hne
    have hstep : (dijkstraStep adj w st).parent v = st.parent v ∧
        (dijkstraStep adj w st).dist v ≠ ⊤ := by
      unfold dijkstraStep; dsimp only
      cases st.heap.pop with
      | mk p? rest =>
        cases p? with
        | none => exact ⟨rfl, hne⟩
        | some pair => exact hrel pair.1.1 pair.2 (adj pair.1.1) _ hne
    exact (ih _ hstep.2).trans hstep.1

end Dijkstra

end Papers.arxiv_2504_17327
