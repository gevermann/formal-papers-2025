module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Chang Yeh, "Binary Weight Allocation
   for Multi-Objective Path Optimization: Efficient Earliest and Latest Path Discovery in
   Network Systems", arXiv:2504.04499, https://arxiv.org/abs/2504.04499. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2504_04499/README.md.
-/

public import CslibFrontier.Algorithms.Lean.Dijkstra.Client
public import CslibFrontier.Algorithms.Lean.Dijkstra.Cost
public import Papers.arxiv_2504_04499.Defs
import Papers.arxiv_2504_04499.BatOrder
import Papers.arxiv_2504_04499.PathOptimality
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

/-!
# Executable Dijkstra Integration, Path Reconstruction, and Complexity Analysis

This module connects `BinaryStateNetwork (Fin n) m` directly to `CslibFrontier`'s verified
Dijkstra algorithm (`Cslib.Algorithms.Lean.Dijkstra.dijkstra`), establishing end-to-end
algorithmic correctness and complexity bounds for Sections 5.3, 5.4, and 5.5 of
`arXiv:2504.04499`:

* **STEP 0 (Weight Allocation & Adjacency List Construction)**: `toDijkstraInstance N w`
  constructs a `Cslib.Algorithms.Dijkstra.ListInstance` with `2 * m` directed edges and
  exact edge weights `w (N.arcIndex h)`.
* **STEP 1 (Dijkstra's Algorithm)**: `toDijkstraInstance_dist_eq_iInf_walkWeight` bridges
  `Cslib.Algorithms.Dijkstra.ListInstance.dist` to `SimpleGraph.Walk` weights, and
  `dijkstra_earliest_correct` / `dijkstra_latest_correct` apply
  `Cslib.Algorithms.Lean.Dijkstra.dijkstra_correct` to prove exact optimal distances.
* **STEP 2 (Path Reconstruction)**: `reconstructPath` backtracks predecessors along
  tight edges `dist[u] + w(u, v) = dist[v]` to construct an actual simple `source`-`sink` path
  achieving the minimum weight (`reconstructPath_isEarliestPath`, `reconstructPath_isLexMinPath`).
* **Section 5.4 Complexity**: `dijkstra_binaryWeight_op_counts`,
  `exists_costHoare_binaryWeight_logLinear`, and `exists_costHoare_binaryWeight_linearithmic`
  directly inherit `CslibFrontier`'s verified `O((|V| + |E|) log |V|)` binary-heap and
  `O(|E| + |V| log |V|)` Fibonacci-heap complexity bounds.

## Main definitions

* `Papers.arxiv_2504_04499.BinaryStateNetwork.adjList`: weighted adjacency lists on `Fin n`.
* `Papers.arxiv_2504_04499.BinaryStateNetwork.toDijkstraInstance`: `CslibFrontier` Dijkstra
  `ListInstance` induced by `N` and `w`.
* `Papers.arxiv_2504_04499.BinaryStateNetwork.reconstructPath`: STEP 2 predecessor-based
  simple path reconstruction from Dijkstra's distance map.

## Main results

* `Papers.arxiv_2504_04499.BinaryStateNetwork.toDijkstraInstance_m`
* `Papers.arxiv_2504_04499.BinaryStateNetwork.toDijkstraInstance_dist_eq_iInf_walkWeight`
* `Papers.arxiv_2504_04499.BinaryStateNetwork.dijkstra_earliest_correct`
* `Papers.arxiv_2504_04499.BinaryStateNetwork.dijkstra_latest_correct`
* `Papers.arxiv_2504_04499.BinaryStateNetwork.reconstructPath_isEarliestPath`
* `Papers.arxiv_2504_04499.BinaryStateNetwork.reconstructPath_isLexMinPath`
* `Papers.arxiv_2504_04499.BinaryStateNetwork.exists_costHoare_binaryWeight_logLinear`
-/

public section

namespace Papers.arxiv_2504_04499

namespace BinaryStateNetwork

open Cslib.Algorithms.Dijkstra
open Cslib.Algorithms.Lean.Dijkstra
open Cslib.DataStructure
open Cslib.DataStructure.PriorityQueue

variable {n m : ℕ}

/-! ### Step 0: Adjacency List Instance and Edge-Count / Weight Bounds -/

/-- Weighted adjacency list of vertex `u` in `N` under arc weights `w : Fin m → ℕ`, listing
`(v, w (N.arcIndex h))` once for each neighbor `v` of `u`. -/
@[expose] def adjList (N : BinaryStateNetwork (Fin n) m) (w : Fin m → ℕ) (u : Fin n) :
    List (Fin n × ℕ) :=
  (List.finRange n).filterMap fun v ↦
    ((List.finRange m).find? fun i ↦ (N.arc i : Sym2 (Fin n)) == s(u, v)).map fun i ↦
      (v, w i)

/-- The `CslibFrontier` Dijkstra `ListInstance` associated with binary-state network `N` and arc
weight allocation `w : Fin m → ℕ` (`main.tex:279, 306`). -/
@[expose] def toDijkstraInstance (N : BinaryStateNetwork (Fin n) m) (w : Fin m → ℕ) :
    ListInstance where
  n := n
  adj := N.adjList w
  source := N.source

/-- Membership in `N.adjList w u` holds iff `u` and `v` are adjacent with weight
`w (N.arcIndex h)`. -/
theorem mem_adjList_iff (N : BinaryStateNetwork (Fin n) m) (w : Fin m → ℕ) {u v : Fin n}
    {c : ℕ} :
    (v, c) ∈ N.adjList w u ↔ ∃ h : N.graph.Adj u v, c = w (N.arcIndex h) := by
  simp only [adjList, List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v', ⟨i, hfind, hpair⟩⟩
    cases hpair
    have hpred := List.find?_some hfind
    have harc : (N.arc i : Sym2 (Fin n)) = s(u, v) := beq_iff_eq.mp hpred
    have hadj : N.graph.Adj u v := by
      have hmem : (N.arc i : Sym2 (Fin n)) ∈ N.graph.edgeSet := (N.arc i).property
      simpa [harc] using hmem
    have hidx : N.arcIndex hadj = i := (N.arcIndex_eq_iff hadj i).mpr harc
    exact ⟨hadj, congrArg w hidx.symm⟩
  · rintro ⟨h, rfl⟩
    refine ⟨v, N.arcIndex h, ?_, rfl⟩
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [N.arc_arcIndex h], (N.arcIndex h).val, by simp, by simp, fun j hj ↦ ?_⟩
    simp only [List.getElem_finRange, Fin.cast_mk, Bool.not_eq_true', beq_eq_false_iff_ne]
    intro heq
    have hidx : N.arcIndex h = ⟨j, lt_trans hj (N.arcIndex h).isLt⟩ :=
      (N.arcIndex_eq_iff h _).mpr heq
    have hval := congrArg Fin.val hidx
    dsimp only at hval
    omega

/-- The lightest edge from `u` to `v` in `N.toDijkstraInstance w` is `some c` iff `u` and `v` are
adjacent in `N.graph` and `c = w (N.arcIndex h)`. -/
theorem toDijkstraInstance_lightest_eq_some_iff (N : BinaryStateNetwork (Fin n) m)
    (w : Fin m → ℕ) {u v : Fin n} {c : ℕ} :
    (N.toDijkstraInstance w).lightest u v = some c ↔
      ∃ h : N.graph.Adj u v, c = w (N.arcIndex h) := by
  have hl := (N.toDijkstraInstance w).lightest_eq_some_iff (u := u) (v := v) (c := c)
  change (N.toDijkstraInstance w).lightest u v = some c ↔
    (v, c) ∈ N.adjList w u ∧ ∀ c', (v, c') ∈ N.adjList w u → c ≤ c' at hl
  rw [hl]
  simp only [N.mem_adjList_iff w]
  constructor
  · exact fun h ↦ h.1
  · rintro ⟨h, rfl⟩
    refine ⟨⟨h, rfl⟩, fun c' ⟨h', hc'⟩ ↦ ?_⟩
    rw [hc']

/-- The lightest edge from `u` to `v` is `none` iff `u` and `v` are not adjacent in `N.graph`. -/
theorem toDijkstraInstance_lightest_eq_none_iff (N : BinaryStateNetwork (Fin n) m)
    (w : Fin m → ℕ) {u v : Fin n} :
    (N.toDijkstraInstance w).lightest u v = none ↔ ¬ N.graph.Adj u v := by
  have hl := (N.toDijkstraInstance w).lightest_eq_none_iff (u := u) (v := v)
  change (N.toDijkstraInstance w).lightest u v = none ↔ ∀ c, (v, c) ∉ N.adjList w u at hl
  rw [hl]
  simp only [N.mem_adjList_iff w, not_exists]
  exact ⟨fun h hadj ↦ h (w (N.arcIndex hadj)) hadj rfl, fun h _ hadj _ ↦ h hadj⟩

private theorem filterMap_ite_some_eq_filter {α : Type*} (p : α → Bool) (l : List α) :
    l.filterMap (fun a ↦ if p a = true then some a else none) = l.filter p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hp : p a <;> simp [hp, ih]

/-- Each undirected arc of `N` contributes `2` directed adjacency entries, so the directed edge
count of `N.toDijkstraInstance w` is exactly `2 * m` (`main.tex:316`). -/
theorem toDijkstraInstance_m (N : BinaryStateNetwork (Fin n) m) (w : Fin m → ℕ) :
    (N.toDijkstraInstance w).m = 2 * m := by
  classical
  have hlen : ∀ u : Fin n, (N.adjList w u).length = N.graph.degree u := by
    intro u
    have hmap :
        (N.adjList w u).map Prod.fst =
          (List.finRange n).filter fun v ↦
            ((List.finRange m).find? fun i ↦ (N.arc i : Sym2 (Fin n)) == s(u, v)).isSome := by
      simp only [adjList, List.map_filterMap]
      have hcomp :
          (fun v : Fin n ↦
              (((List.finRange m).find? fun i ↦ (N.arc i : Sym2 (Fin n)) == s(u, v)).map
                fun i ↦ (v, w i)).map Prod.fst) =
            fun v : Fin n ↦
              if ((List.finRange m).find? fun i ↦
                (N.arc i : Sym2 (Fin n)) == s(u, v)).isSome = true then some v else none := by
        funext v
        cases (List.finRange m).find? fun i ↦ (N.arc i : Sym2 (Fin n)) == s(u, v) <;> rfl
      rw [hcomp, filterMap_ite_some_eq_filter]
    have hlen_eq : (N.adjList w u).length = ((N.adjList w u).map Prod.fst).length := by
      simp
    rw [hlen_eq, hmap]
    have hnd :
        ((List.finRange n).filter fun v ↦
          ((List.finRange m).find? fun i ↦ (N.arc i : Sym2 (Fin n)) == s(u, v)).isSome).Nodup :=
      (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Option.isSome_iff_exists, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨i, hfind⟩
      have hpred := List.find?_some hfind
      have harc : (N.arc i : Sym2 (Fin n)) = s(u, v) := beq_iff_eq.mp hpred
      have hmem : (N.arc i : Sym2 (Fin n)) ∈ N.graph.edgeSet := (N.arc i).property
      simpa [harc] using hmem
    · intro hadj
      refine ⟨N.arcIndex hadj, ?_⟩
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by simp [N.arc_arcIndex hadj], (N.arcIndex hadj).val, by simp, by simp, fun j hj ↦ ?_⟩
      simp only [List.getElem_finRange, Fin.cast_mk, Bool.not_eq_true', beq_eq_false_iff_ne]
      intro heq
      have hidx : N.arcIndex hadj = ⟨j, lt_trans hj (N.arcIndex hadj).isLt⟩ :=
        (N.arcIndex_eq_iff hadj _).mpr heq
      have hval := congrArg Fin.val hidx
      dsimp only at hval
      omega
  have hsum : (N.toDijkstraInstance w).m = ∑ u : Fin n, N.graph.degree u := by
    change ∑ u : Fin n, (N.adjList w u).length = _
    exact Finset.sum_congr rfl fun u _ ↦ hlen u
  have hcard : N.graph.edgeFinset.card = m := by
    have heq : Fintype.card N.graph.edgeSet = m := by
      rw [← Fintype.card_congr N.arc, Fintype.card_fin]
    simpa [SimpleGraph.edgeFinset] using heq
  rw [hsum, SimpleGraph.sum_degrees_eq_twice_card_edges, hcard]

/-- Uniform upper bound on `maxWeight` of `N.toDijkstraInstance w`. -/
theorem toDijkstraInstance_maxWeight_le (N : BinaryStateNetwork (Fin n) m) {w : Fin m → ℕ}
    {B : ℕ} (hB : ∀ i : Fin m, w i ≤ B) :
    (N.toDijkstraInstance w).maxWeight ≤ B := by
  change Finset.univ.sup (fun u : Fin n ↦ ((N.adjList w u).map Prod.snd).foldr max 0) ≤ B
  refine Finset.sup_le fun u _ ↦ ?_
  have hfold : ∀ l : List (Fin n × ℕ), (∀ e ∈ l, e.2 ≤ B) → (l.map Prod.snd).foldr max 0 ≤ B := by
    intro l hl
    induction l with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact max_le (hl e List.mem_cons_self) (ih fun e' he' ↦ hl e' (List.mem_cons_of_mem e he'))
  refine hfold (N.adjList w u) fun e he ↦ ?_
  rcases e with ⟨v, c⟩
  rcases (N.mem_adjList_iff w).mp he with ⟨h, rfl⟩
  exact hB (N.arcIndex h)

/-- Under earliest binary weights `2^(i - 1)`, the maximum arc weight is at most `2^m`. -/
theorem toDijkstraInstance_maxWeight_earliest_le (N : BinaryStateNetwork (Fin n) m) :
    (N.toDijkstraInstance earliestArcWeight).maxWeight ≤ 2 ^ m :=
  N.toDijkstraInstance_maxWeight_le fun i ↦
    Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_of_lt i.isLt)

/-- Under latest binary weights `2^(m - i)`, the maximum arc weight is at most `2^m`. -/
theorem toDijkstraInstance_maxWeight_latest_le (N : BinaryStateNetwork (Fin n) m) :
    (N.toDijkstraInstance latestArcWeight).maxWeight ≤ 2 ^ m :=
  N.toDijkstraInstance_maxWeight_le fun i ↦
    Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)

/-! ### Exact Distance Bridge between `SimpleGraph.Walk` and `CslibFrontier` Dijkstra -/

/-- Translate a `SimpleGraph.Walk` in `N.graph` into a `Quiver.Path` in
`(N.toDijkstraInstance w).toInstance` preserving total weight. -/
private def walkToQuiverPath (N : BinaryStateNetwork (Fin n) m) (w : Fin m → ℕ) :
    ∀ {u v : Fin n}, N.graph.Walk u v →
      Quiver.Path (V := (N.toDijkstraInstance w).toInstance.Vertex) u v
  | _, _, .nil => .nil
  | _, _, .cons h q =>
      let e : Quiver.Hom (V := (N.toDijkstraInstance w).toInstance.Vertex) _ _ :=
        ⟨w (N.arcIndex h), (N.toDijkstraInstance_lightest_eq_some_iff w).mpr ⟨h, rfl⟩⟩
      (Quiver.Path.nil.cons e).comp (walkToQuiverPath N w q)

private theorem walkToQuiverPath_addWeight (N : BinaryStateNetwork (Fin n) m) (w : Fin m → ℕ)
    {u v : Fin n} (p : N.graph.Walk u v) :
    (walkToQuiverPath N w p).addWeight (N.toDijkstraInstance w).toInstance.arrowWeight =
      (N.walkWeight w p : ℕ∞) := by
  let I := (N.toDijkstraInstance w).toInstance
  induction p with
  | nil =>
    rw [walkWeight_nil]
    exact Quiver.Path.addWeight_nil I.arrowWeight _
  | cons h q ih =>
    rename_i a b c
    let e : Quiver.Hom (V := I.Vertex) a b :=
      ⟨w (N.arcIndex h), (N.toDijkstraInstance_lightest_eq_some_iff w).mpr ⟨h, rfl⟩⟩
    have hcomp := Quiver.Path.addWeight_comp I.arrowWeight
      (Quiver.Path.nil.cons e) (walkToQuiverPath N w q)
    have hcons := Quiver.Path.addWeight_cons I.arrowWeight (Quiver.Path.nil : Quiver.Path _ _) e
    have hnil := Quiver.Path.addWeight_nil I.arrowWeight a
    change ((Quiver.Path.nil.cons e).comp (walkToQuiverPath N w q)).addWeight I.arrowWeight = _
    rw [hcomp, hcons, hnil, zero_add, ih, walkWeight_cons, Nat.cast_add]
    rfl

/-- Translate a `Quiver.Path` in `(N.toDijkstraInstance w).toInstance` back into a
`SimpleGraph.Walk` in `N.graph` preserving total weight. -/
private def quiverPathToWalk (N : BinaryStateNetwork (Fin n) m) (w : Fin m → ℕ)
    (u : (N.toDijkstraInstance w).toInstance.Vertex) :
    ∀ {v : (N.toDijkstraInstance w).toInstance.Vertex},
      Quiver.Path (V := (N.toDijkstraInstance w).toInstance.Vertex) u v → N.graph.Walk u v
  | _, .nil => .nil
  | _, .cons p e =>
      let h : N.graph.Adj _ _ :=
        ((N.toDijkstraInstance_lightest_eq_some_iff w).mp e.2).1
      (quiverPathToWalk N w u p).concat h

private theorem quiverPathToWalk_weight (N : BinaryStateNetwork (Fin n) m) (w : Fin m → ℕ)
    {u v : (N.toDijkstraInstance w).toInstance.Vertex}
    (p : Quiver.Path (V := (N.toDijkstraInstance w).toInstance.Vertex) u v) :
    (N.walkWeight w (quiverPathToWalk N w u p) : ℕ∞) =
      p.addWeight (N.toDijkstraInstance w).toInstance.arrowWeight := by
  let I := (N.toDijkstraInstance w).toInstance
  induction p with
  | nil =>
    have hnil := Quiver.Path.addWeight_nil I.arrowWeight u
    have hwnil : N.walkWeight w (.nil : N.graph.Walk u u) = 0 := walkWeight_nil N w u
    change (N.walkWeight w (.nil : N.graph.Walk u u) : ℕ∞) =
      Quiver.Path.addWeight I.arrowWeight (Quiver.Path.nil : Quiver.Path (V := I.Vertex) u u)
    rw [hwnil, hnil]
    rfl
  | cons p e ih =>
    rename_i b c
    let hadj : N.graph.Adj b c := ((N.toDijkstraInstance_lightest_eq_some_iff w).mp e.2).1
    have hconcat :
        (quiverPathToWalk N w u p).concat hadj =
          (quiverPathToWalk N w u p).append (.cons hadj .nil) :=
      SimpleGraph.Walk.concat_eq_append (quiverPathToWalk N w u p) hadj
    have hstep : quiverPathToWalk N w u (p.cons e) = (quiverPathToWalk N w u p).concat hadj := rfl
    have hadd := Quiver.Path.addWeight_cons I.arrowWeight p e
    have happ := walkWeight_append N w (quiverPathToWalk N w u p) (.cons hadj .nil)
    have hcons := walkWeight_cons N w hadj .nil
    have hwnil := walkWeight_nil N w c
    change (N.walkWeight w (quiverPathToWalk N w u (p.cons e)) : ℕ∞) =
      Quiver.Path.addWeight I.arrowWeight (p.cons e)
    rw [hstep, hconcat, happ, hcons, hwnil, Nat.add_zero, Nat.cast_add, ih, hadd]
    congr 1
    have he := ((N.toDijkstraInstance_lightest_eq_some_iff w).mp e.2).2
    change (w (N.arcIndex hadj) : ℕ∞) = (e.1 : ℕ∞)
    rw [← he]

/-- **Exact distance bridge**: shortest-path distance in `CslibFrontier`'s `ListInstance` equals
the infimum of `N.walkWeight w` over all `SimpleGraph.Walk`s in `N.graph`. -/
theorem toDijkstraInstance_dist_eq_iInf_walkWeight (N : BinaryStateNetwork (Fin n) m)
    (w : Fin m → ℕ) (u v : Fin n) :
    (N.toDijkstraInstance w).dist u v = ⨅ p : N.graph.Walk u v, (N.walkWeight w p : ℕ∞) := by
  apply le_antisymm
  · refine le_iInf fun p ↦ ?_
    rw [← walkToQuiverPath_addWeight N w p]
    exact iInf_le _ (walkToQuiverPath N w p)
  · refine le_iInf fun q ↦ ?_
    rw [← quiverPathToWalk_weight N w q]
    exact iInf_le _ (quiverPathToWalk N w u q)

/-- For any minimum-weight simple `source`-`sink` path `p`, the Dijkstra instance distance from
`N.source` to `N.sink` equals `N.walkWeight w p.1`. -/
theorem toDijkstraInstance_dist_eq_of_isMinWeightPath (N : BinaryStateNetwork (Fin n) m)
    (w : Fin m → ℕ) {p : N.graph.Path N.source N.sink} (hp : N.IsMinWeightPath w p) :
    (N.toDijkstraInstance w).dist N.source N.sink = (N.walkWeight w p.1 : ℕ∞) := by
  rw [N.toDijkstraInstance_dist_eq_iInf_walkWeight w]
  apply le_antisymm
  · exact iInf_le _ p.1
  · refine le_iInf fun q ↦ ?_
    exact_mod_cast (N.isMinWeightPath_iff w p).mp hp q

/-! ### Step 1: Executable `CslibFrontier` Dijkstra Correctness (Theorems 1–3) -/

/-- **Executable Dijkstra correctness for the Earliest Path Algorithm** (Section 5.3, Theorems 1
and 2, `main.tex:275-300, 333-358`): running `Cslib.Algorithms.Lean.Dijkstra.dijkstra` on
`N.toDijkstraInstance earliestArcWeight` executes validly and computes the exact distance equal to
the earliest binary weight of the unique BAT-earliest simple path (and first connected vector). -/
theorem dijkstra_earliest_correct (N : BinaryStateNetwork (Fin n) m)
    (hreach : N.graph.Reachable N.source N.sink) {K V : ℕ}
    (hK : n * 2 ^ m ≤ K) (hV : n * 2 ^ m < V) :
    let G := N.toDijkstraInstance earliestArcWeight
    (spec n K V).ValidHistory (init G) ((spec n K V).clientHistory (init G) (dijkstra N.source)) ∧
    HasDistances G ((spec n K V).clientState (init G) (dijkstra N.source)) ∧
    ∃! p : N.graph.Path N.source N.sink,
      N.IsEarliestPath p ∧ N.IsFirstConnectedVec (N.walkVec p.1) ∧
      G.dist N.source N.sink = (N.walkWeight earliestArcWeight p.1 : ℕ∞) := by
  intro G
  have hmax : G.maxWeight ≤ 2 ^ m := N.toDijkstraInstance_maxWeight_earliest_le
  have hKG : G.n * G.maxWeight ≤ K :=
    (Nat.mul_le_mul_left n hmax).trans hK
  have hVG : G.n * G.maxWeight < V :=
    lt_of_le_of_lt (Nat.mul_le_mul_left n hmax) hV
  rcases dijkstra_correct G hKG hVG with ⟨hval, hdist⟩
  obtain ⟨p, hpmin, huniq⟩ := N.theorem1_earliest_path_exists hreach
  have hpearl : N.IsEarliestPath p := N.theorem2_earliest_path_is_bat_earliest hpmin
  refine ⟨hval, hdist, p, ⟨hpearl, N.isFirstConnectedVec_walkVec_of_isEarliestPath hpearl,
    N.toDijkstraInstance_dist_eq_of_isMinWeightPath earliestArcWeight hpmin⟩, ?_⟩
  intro q ⟨hqearl, _, _⟩
  exact huniq q ((N.isMinWeightPath_earliest_iff_isEarliestPath q).mpr hqearl)

/-- **Executable Dijkstra correctness for the Latest Path Algorithm** (Section 5.3, Theorem 3,
`main.tex:302-309, 364`): running `Cslib.Algorithms.Lean.Dijkstra.dijkstra` on
`N.toDijkstraInstance latestArcWeight` executes validly and computes the exact distance equal to
the latest weight of the unique left-to-right lexicographically minimal simple path. -/
theorem dijkstra_latest_correct (N : BinaryStateNetwork (Fin n) m)
    (hreach : N.graph.Reachable N.source N.sink) {K V : ℕ}
    (hK : n * 2 ^ m ≤ K) (hV : n * 2 ^ m < V) :
    let G := N.toDijkstraInstance latestArcWeight
    (spec n K V).ValidHistory (init G) ((spec n K V).clientHistory (init G) (dijkstra N.source)) ∧
    HasDistances G ((spec n K V).clientState (init G) (dijkstra N.source)) ∧
    ∃! p : N.graph.Path N.source N.sink,
      N.IsMinWeightPath latestArcWeight p ∧ N.IsLexMinPath p ∧
      G.dist N.source N.sink = (N.walkWeight latestArcWeight p.1 : ℕ∞) := by
  intro G
  have hmax : G.maxWeight ≤ 2 ^ m := N.toDijkstraInstance_maxWeight_latest_le
  have hKG : G.n * G.maxWeight ≤ K :=
    (Nat.mul_le_mul_left n hmax).trans hK
  have hVG : G.n * G.maxWeight < V :=
    lt_of_le_of_lt (Nat.mul_le_mul_left n hmax) hV
  rcases dijkstra_correct G hKG hVG with ⟨hval, hdist⟩
  obtain ⟨p, hpmin, huniq⟩ := N.theorem3_latest_path_exists hreach
  refine ⟨hval, hdist, p, ⟨hpmin, (N.isMinWeightPath_latest_iff_isLexMinPath p).mp hpmin,
    N.toDijkstraInstance_dist_eq_of_isMinWeightPath latestArcWeight hpmin⟩, ?_⟩
  intro q ⟨hqmin, _, _⟩
  exact huniq q hqmin

/-! ### Step 2: Predecessor-Based Simple Path Reconstruction (`main.tex:292-300`) -/

/-- Existence of a tight predecessor `u` for every reachable non-source vertex `v` in a
positively-weighted network: `dist[u] + w(u, v) = dist[v]` and `dist[u] < dist[v]`. -/
private theorem exists_tight_pred (N : BinaryStateNetwork (Fin n) m) {w : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (dist : Fin n → Option ℕ)
    (hdist : ∀ v d, dist v = some d ↔ (N.toDijkstraInstance w).dist N.source v = (d : ℕ∞))
    {v : Fin n} {d : ℕ} (hv : dist v = some d) (hne : v ≠ N.source) :
    ∃ (u : Fin n) (h : N.graph.Adj u v) (du : ℕ),
      dist u = some du ∧ du + w (N.arcIndex h) = d ∧ du < d := by
  classical
  have hd_eq : (⨅ q : N.graph.Walk N.source v, (N.walkWeight w q : ℕ∞)) = (d : ℕ∞) := by
    rw [← N.toDijkstraInstance_dist_eq_iInf_walkWeight w, ← (hdist v d).mp hv]
  have hnonempty : Nonempty (N.graph.Walk N.source v) := by
    by_contra hneW
    have htop : (⨅ q : N.graph.Walk N.source v, (N.walkWeight w q : ℕ∞)) = ⊤ := by
      have _ : IsEmpty (N.graph.Walk N.source v) := not_nonempty_iff.mp hneW
      exact iInf_of_empty _
    rw [htop] at hd_eq
    exact ENat.top_ne_natCast d hd_eq
  have hex : ∃ k : ℕ, ∃ q : N.graph.Walk N.source v, N.walkWeight w q = k := by
    rcases hnonempty with ⟨q⟩
    exact ⟨N.walkWeight w q, q, rfl⟩
  let k₀ : ℕ := Nat.find hex
  obtain ⟨q₀, hq₀⟩ := Nat.find_spec hex
  have hk₀_eq : k₀ = d := by
    have hinf_eq : (⨅ q : N.graph.Walk N.source v, (N.walkWeight w q : ℕ∞)) = (k₀ : ℕ∞) := by
      apply le_antisymm
      · dsimp only [k₀]
        rw [← hq₀]
        exact iInf_le _ q₀
      · refine le_iInf fun q ↦ ?_
        exact_mod_cast Nat.find_min' hex ⟨q, rfl⟩
    rw [hinf_eq] at hd_eq
    exact Nat.cast_injective hd_eq
  -- Inspect the last step of `q₀` by reversing it.
  have hrev_not_nil : ¬ q₀.reverse.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  rcases SimpleGraph.Walk.not_nil_iff.mp hrev_not_nil with ⟨u, hvu, r, hrev⟩
  have hq_eq : q₀ = r.reverse.concat hvu.symm := by
    have hrev' := congrArg SimpleGraph.Walk.reverse hrev
    rw [SimpleGraph.Walk.concat_eq_append]
    simpa [SimpleGraph.Walk.reverse_cons] using hrev'
  have hq_wt : N.walkWeight w r.reverse + w (N.arcIndex hvu.symm) = d := by
    have := hq₀.trans hk₀_eq
    rw [hq_eq, SimpleGraph.Walk.concat_eq_append, walkWeight_append, walkWeight_cons,
      walkWeight_nil, Nat.add_zero] at this
    exact this
  have hdu_min : ∀ p : N.graph.Walk N.source u, N.walkWeight w r.reverse ≤ N.walkWeight w p := by
    intro p
    have hmin_v : d ≤ N.walkWeight w (p.concat hvu.symm) := by
      rw [← hk₀_eq]
      exact Nat.find_min' hex ⟨p.concat hvu.symm, rfl⟩
    rw [SimpleGraph.Walk.concat_eq_append, walkWeight_append, walkWeight_cons, walkWeight_nil,
      Nat.add_zero] at hmin_v
    omega
  have hdist_u : (N.toDijkstraInstance w).dist N.source u = (N.walkWeight w r.reverse : ℕ∞) := by
    rw [N.toDijkstraInstance_dist_eq_iInf_walkWeight w]
    apply le_antisymm
    · exact iInf_le _ r.reverse
    · refine le_iInf fun p ↦ ?_
      exact_mod_cast hdu_min p
  have hpos : 0 < w (N.arcIndex hvu.symm) := hw (N.arcIndex hvu.symm)
  exact ⟨u, hvu.symm, N.walkWeight w r.reverse, (hdist u _).mpr hdist_u, hq_wt, by omega⟩

/-- Auxiliary STEP 2 backtracking producing a minimum-weight walk from `N.source` to `v` of exact
weight `d`, terminating by strong recursion on `d`. -/
private noncomputable def reconstructWalkAux (N : BinaryStateNetwork (Fin n) m) {w : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (dist : Fin n → Option ℕ)
    (hdist : ∀ v d, dist v = some d ↔ (N.toDijkstraInstance w).dist N.source v = (d : ℕ∞)) :
    (d : ℕ) → (v : Fin n) → dist v = some d →
      { p : N.graph.Walk N.source v // N.walkWeight w p = d }
  | d, v, hv =>
      if hsrc : v = N.source then
        have hd0 : d = 0 := by
          have h0 : (N.toDijkstraInstance w).dist N.source N.source = 0 :=
            (N.toDijkstraInstance w).toInstance.dist_self N.source
          have h1 : (N.toDijkstraInstance w).dist N.source v = (d : ℕ∞) := (hdist v d).mp hv
          rw [hsrc, h0] at h1
          exact (Nat.cast_injective h1).symm
        ⟨hsrc ▸ .nil, by subst hsrc; simpa using hd0.symm⟩
      else
        let hpred := exists_tight_pred N hw dist hdist hv hsrc
        let u : Fin n := Classical.choose hpred
        let hrest := Classical.choose_spec hpred
        let hadj : N.graph.Adj u v := Classical.choose hrest
        let hrest₂ := Classical.choose_spec hrest
        let du : ℕ := Classical.choose hrest₂
        let hspec := Classical.choose_spec hrest₂
        have _hlt : du < d := hspec.2.2
        let prev := reconstructWalkAux N hw dist hdist du u hspec.1
        ⟨prev.1.concat hadj, by
          rw [SimpleGraph.Walk.concat_eq_append, walkWeight_append, walkWeight_cons,
            walkWeight_nil, Nat.add_zero, prev.2, hspec.2.1]⟩
termination_by d _ _ => d

/-- **STEP 2 Path Reconstruction** (`main.tex:292-300`): given Dijkstra's final distance map
`dist` on a positively-weighted binary-state network `N` with `dist N.sink = some d`,
predecessor backtracking constructs an actual simple path `p : N.graph.Path N.source N.sink`
whose walk weight equals `d`. -/
noncomputable def reconstructPath (N : BinaryStateNetwork (Fin n) m) {w : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (dist : Fin n → Option ℕ)
    (hdist : ∀ v d, dist v = some d ↔ (N.toDijkstraInstance w).dist N.source v = (d : ℕ∞))
    {d : ℕ} (hsink : dist N.sink = some d) :
    N.graph.Path N.source N.sink :=
  let res := reconstructWalkAux N hw dist hdist d N.sink hsink
  ⟨res.1, N.isPath_of_isMinWeightWalk hw fun q ↦ by
    have hd : (N.toDijkstraInstance w).dist N.source N.sink = (d : ℕ∞) := (hdist N.sink d).mp hsink
    rw [N.toDijkstraInstance_dist_eq_iInf_walkWeight w] at hd
    have hle : (d : ℕ∞) ≤ (N.walkWeight w q : ℕ∞) := by
      rw [← hd]
      exact iInf_le _ q
    have hle' : d ≤ N.walkWeight w q := by exact_mod_cast hle
    omega⟩

/-- The reconstructed path has exact weight `d` and minimizes `N.walkWeight w` over all
`source`-`sink` walks (`main.tex:333, 364`). -/
theorem reconstructPath_spec (N : BinaryStateNetwork (Fin n) m) {w : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (dist : Fin n → Option ℕ)
    (hdist : ∀ v d, dist v = some d ↔ (N.toDijkstraInstance w).dist N.source v = (d : ℕ∞))
    {d : ℕ} (hsink : dist N.sink = some d) :
    N.walkWeight w (N.reconstructPath hw dist hdist hsink).1 = d ∧
    N.IsMinWeightPath w (N.reconstructPath hw dist hdist hsink) := by
  have hwt : N.walkWeight w (N.reconstructPath hw dist hdist hsink).1 = d :=
    (reconstructWalkAux N hw dist hdist d N.sink hsink).2
  refine ⟨hwt, (N.isMinWeightPath_iff w _).mpr fun q ↦ ?_⟩
  have hd : (N.toDijkstraInstance w).dist N.source N.sink = (d : ℕ∞) := (hdist N.sink d).mp hsink
  rw [N.toDijkstraInstance_dist_eq_iInf_walkWeight w] at hd
  have hle : (d : ℕ∞) ≤ (N.walkWeight w q : ℕ∞) := by
    rw [← hd]
    exact iInf_le _ q
  have hle' : d ≤ N.walkWeight w q := by exact_mod_cast hle
  omega

/-- **End-to-end Earliest Path Algorithm (STEP 0–2, Theorems 1 & 2)** (`main.tex:275-300,
333-358`): reconstructing from Dijkstra's output under `earliestArcWeight` produces the unique
BAT-earliest simple path and first connected vector `X_FC`. -/
theorem reconstructPath_isEarliestPath (N : BinaryStateNetwork (Fin n) m)
    (dist : Fin n → Option ℕ)
    (hdist : ∀ v d, dist v = some d ↔
      (N.toDijkstraInstance earliestArcWeight).dist N.source v = (d : ℕ∞))
    {d : ℕ} (hsink : dist N.sink = some d) :
    let p := N.reconstructPath earliestArcWeight_pos dist hdist hsink
    N.IsMinWeightPath earliestArcWeight p ∧ N.IsEarliestPath p ∧
      N.IsFirstConnectedVec (N.walkVec p.1) := by
  intro p
  have hmin : N.IsMinWeightPath earliestArcWeight p :=
    (N.reconstructPath_spec earliestArcWeight_pos dist hdist hsink).2
  have hearl : N.IsEarliestPath p := N.theorem2_earliest_path_is_bat_earliest hmin
  exact ⟨hmin, hearl, N.isFirstConnectedVec_walkVec_of_isEarliestPath hearl⟩

/-- **End-to-end Latest Path Algorithm (STEP 0–2, Theorem 3 + true optimality)**
(`main.tex:302-309, 364`): reconstructing from Dijkstra's output under `latestArcWeight` produces
the unique `latestArcWeight`-minimal (i.e., forward-lexicographically minimal) simple path. -/
theorem reconstructPath_isLexMinPath (N : BinaryStateNetwork (Fin n) m)
    (dist : Fin n → Option ℕ)
    (hdist : ∀ v d, dist v = some d ↔
      (N.toDijkstraInstance latestArcWeight).dist N.source v = (d : ℕ∞))
    {d : ℕ} (hsink : dist N.sink = some d) :
    let p := N.reconstructPath latestArcWeight_pos dist hdist hsink
    N.IsMinWeightPath latestArcWeight p ∧ N.IsLexMinPath p := by
  intro p
  have hmin : N.IsMinWeightPath latestArcWeight p :=
    (N.reconstructPath_spec latestArcWeight_pos dist hdist hsink).2
  exact ⟨hmin, (N.isMinWeightPath_latest_iff_isLexMinPath p).mp hmin⟩

/-! ### Section 5.4: Operation Counts and `O((|V| + |E|) log |V|)` Complexity Bounds -/

/-- Exact operation-count bounds for running Dijkstra's algorithm on `N.toDijkstraInstance w`
with any binary weight allocation bounded by `2^m` (`main.tex:316-321`): every operation kind `k`
is bounded by `maxCount n (2 * m) k`. -/
theorem dijkstra_binaryWeight_op_counts (N : BinaryStateNetwork (Fin n) m)
    {w : Fin m → ℕ} (hw : ∀ i : Fin m, w i ≤ 2 ^ m) {K V : ℕ}
    (hK : n * 2 ^ m ≤ K) (hV : n * 2 ^ m < V) (k : OpKind) :
    let G := N.toDijkstraInstance w
    ((spec n K V).clientHistory (init G) (dijkstra N.source)).countP (kind · = k) ≤
      maxCount n (2 * m) k := by
  intro G
  have hmax : G.maxWeight ≤ 2 ^ m := N.toDijkstraInstance_maxWeight_le hw
  have hKG : G.n * G.maxWeight ≤ K := (Nat.mul_le_mul_left n hmax).trans hK
  have hVG : G.n * G.maxWeight < V := lt_of_le_of_lt (Nat.mul_le_mul_left n hmax) hV
  have hcnt := countP_kind_dijkstra_le G hKG hVG k
  rw [N.toDijkstraInstance_m w] at hcnt
  exact hcnt

/-- **Section 5.4 Binary-Heap Time Complexity `O((|V| + |E|) log |V|)`** (`main.tex:316-321`):
under binary-heap priority-queue charges `≤ C * (⌊log₂ n⌋ + 1)`, both the earliest-path and
latest-path Dijkstra runs are correct and incur total operation cost `f (n, 2 * m)` where
`f = O((m + 1) log n)` (hence `O((|V| + |E|) log |V|)`). -/
theorem exists_costHoare_binaryWeight_logLinear (C : ℕ) :
    ∃ f : ℕ × ℕ → ℕ, Monotone f ∧
      (fun p ↦ (f p : ℝ)) =O[Filter.comap Prod.fst Filter.atTop]
        (fun ((n, m) : ℕ × ℕ) ↦ ((m + 1) * Nat.log 2 n : ℝ)) ∧
      ∀ {n' m' : ℕ} (N : BinaryStateNetwork (Fin n') m') (w : Fin m' → ℕ),
        (∀ i : Fin m', w i ≤ 2 ^ m') →
        ∀ (K V : ℕ), n' * 2 ^ m' ≤ K → n' * 2 ^ m' < V →
          ∀ pqCharge : IndexedMinPQ.State n' → IndexedMinPQ.Op n' → ℕ,
            (∀ q o, pqCharge q o ≤ C * (Nat.log 2 n' + 1)) →
            let G := N.toDijkstraInstance w
            (spec n' K V).CostHoare (charge pqCharge) (· = init G) (dijkstra N.source)
              (fun _ ↦ HasDistances G) (fun _ ↦ f (n', 2 * m')) := by
  obtain ⟨f, hmono, hO, hcost⟩ := exists_costHoare_logLinear C
  refine ⟨f, hmono, hO, fun {n' m'} N w hw K V hK hV pqCharge hpq ↦ ?_⟩
  let G := N.toDijkstraInstance w
  have hmax : G.maxWeight ≤ 2 ^ m' := N.toDijkstraInstance_maxWeight_le hw
  have hKG : G.n * G.maxWeight ≤ K := (Nat.mul_le_mul_left _ hmax).trans hK
  have hVG : G.n * G.maxWeight < V := lt_of_le_of_lt (Nat.mul_le_mul_left _ hmax) hV
  have hc := hcost G K V hKG hVG pqCharge hpq
  rw [N.toDijkstraInstance_m w] at hc
  exact hc

/-- **Section 3 & 5.4 Fibonacci-Heap Time Complexity `O(|E| + |V| log |V|)`** (`main.tex:137`):
under Fibonacci-heap amortized charges, both binary-weight Dijkstra runs are correct and incur
total operation cost `f (n, 2 * m)` where `f = O(m + min(n, m + 1) log n)`. -/
theorem exists_costHoare_binaryWeight_linearithmic (C : ℕ) :
    ∃ f : ℕ × ℕ → ℕ, Monotone f ∧
      (fun p ↦ (f p : ℝ)) =O[Filter.comap Prod.fst Filter.atTop]
        (fun ((n, m) : ℕ × ℕ) ↦ (m + min (n : ℝ) (m + 1) * Nat.log 2 n : ℝ)) ∧
      ∀ {n' m' : ℕ} (N : BinaryStateNetwork (Fin n') m') (w : Fin m' → ℕ),
        (∀ i : Fin m', w i ≤ 2 ^ m') →
        ∀ (K V : ℕ), n' * 2 ^ m' ≤ K → n' * 2 ^ m' < V →
          ∀ pqCharge : IndexedMinPQ.State n' → IndexedMinPQ.Op n' → ℕ,
            (∀ q v k, pqCharge q (.insert v k) ≤ C) →
            (∀ q, pqCharge q .extractMin ≤ C * (Nat.log 2 n' + 1)) →
            (∀ q v k, pqCharge q (.decreaseKey v k) ≤ C) →
            let G := N.toDijkstraInstance w
            (spec n' K V).CostHoare (charge pqCharge) (· = init G) (dijkstra N.source)
              (fun _ ↦ HasDistances G) (fun _ ↦ f (n', 2 * m')) := by
  obtain ⟨f, hmono, hO, hcost⟩ := exists_costHoare_linearithmic C
  refine ⟨f, hmono, hO, fun {n' m'} N w hw K V hK hV pqCharge hI hE hD ↦ ?_⟩
  let G := N.toDijkstraInstance w
  have hmax : G.maxWeight ≤ 2 ^ m' := N.toDijkstraInstance_maxWeight_le hw
  have hKG : G.n * G.maxWeight ≤ K := (Nat.mul_le_mul_left _ hmax).trans hK
  have hVG : G.n * G.maxWeight < V := lt_of_le_of_lt (Nat.mul_le_mul_left _ hmax) hV
  have hc := hcost G K V hKG hVG pqCharge hI hE hD
  rw [N.toDijkstraInstance_m w] at hc
  exact hc

end BinaryStateNetwork

end Papers.arxiv_2504_04499
