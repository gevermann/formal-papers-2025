module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Jin, Yael Kirkpatrick, Michał Stawarz,
   Virginia Vassilevska Williams, "Improved Additive Approximation Algorithms for APSP",
   arXiv:2511.04775, https://arxiv.org/abs/2511.04775. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04775.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Positivity

/-!
# Graph Decomposition and Deterministic Hitting Sets

Formalizes the graph-algorithmic building blocks of Section 2 of Jin–Kirkpatrick–Stawarz–Williams
(`arXiv:2511.04775`):

* **Lemma 2.3** (`lem:dethittingset`, `main.tex:327-330`): deterministic greedy degree-`d` hitting
  set in $O(n^2)$ time of size $O((n / d) \log n)$.
* **Lemma 2.6** (`lem:decomp`, `main.tex:355-374`): deterministic two-phase diameter-$\le 4$
  cluster decomposition in $O(n + m)$ time, together with cluster-splitting and block-padding
  helpers used in Lemmas 3.1, 3.5, and 4.1.

## Main definitions

* `Papers.arxiv_2511_04775.lowDegEdges`: explicit directed edge list of $E_{\le M}(G)$.
* `Papers.arxiv_2511_04775.detHittingSetOnAdj`, `detHittingSetProg`: deterministic greedy
  hitting-set routines.
* `Papers.arxiv_2511_04775.clusterDecompOnAdj`, `clusterDecompProg`: deterministic
  diameter-$\le 4$ decomposition routines.
* `Papers.arxiv_2511_04775.clusterBlocks`: splits clusters into exact size-`d` blocks.

## Main results

* `Papers.arxiv_2511_04775.lem_dethittingset`: Lemma 2.3 (`lem:dethittingset`).
* `Papers.arxiv_2511_04775.lem_decomp`: Lemma 2.6 (`lem:decomp`).
* `Papers.arxiv_2511_04775.clusterBlocks_spec`: block coverage, diameter, and count bounds.
* `Papers.arxiv_2511_04775.edist_le_one_of_adj`: unit-edge distance bound for Dijkstra proofs.
-/

public section

namespace Papers.arxiv_2511_04775

open Cslib Cslib.Algorithms.Dijkstra Finset

/-! ### Reusable `GraphProg` combinators and Dijkstra edge-list helpers -/

section GraphProgHelpers

/-- Sequentially execute a list of `GraphProg n α` programs and collect their results. -/
@[expose] def runGraphProgList {n : ℕ} {α : Type} : List (GraphProg n α) → GraphProg n (List α)
  | [] => pure []
  | p :: ps => do
    let a ← p
    let as ← runGraphProgList ps
    pure (a :: as)

theorem eval_runGraphProgList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {α : Type} (ps : List (GraphProg n α)) :
    (runGraphProgList ps).eval (graphOracle G) = ps.map (fun p => p.eval (graphOracle G)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [runGraphProgList, FreeM.eval_bind, FreeM.eval_pure, List.map_cons, ih]

theorem cost_runGraphProgList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {α : Type} (ps : List (GraphProg n α)) :
    (runGraphProgList ps).cost (graphOracle G) (graphWeight G) =
      (ps.map (fun p => p.cost (graphOracle G) (graphWeight G))).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [runGraphProgList, FreeM.cost_bind, FreeM.cost_pure, List.map_cons, List.sum_cons,
      ih, add_zero]

/-- Read the degrees of all vertices `0, ..., n - 1`. -/
@[expose] def readAllDegrees (n : ℕ) : GraphProg n (Fin n → ℕ) := do
  let ds ← runGraphProgList ((List.finRange n).map fun u => FreeM.lift (.deg u))
  pure fun u => ds.getD u.val 0

theorem eval_readAllDegrees {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (readAllDegrees n).eval (graphOracle G) = fun u => G.degree u := by
  simp only [readAllDegrees, FreeM.eval_bind, FreeM.eval_pure, eval_runGraphProgList,
    List.map_map]
  funext u
  have hlt : u.val < ((List.finRange n).map
      ((fun p => p.eval (graphOracle G)) ∘ fun u => FreeM.lift (GraphOp.deg u))).length := by
    simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp [FreeM.eval_lift, graphOracle_deg]

theorem cost_readAllDegrees {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (readAllDegrees n).cost (graphOracle G) (graphWeight G) = n := by
  simp only [readAllDegrees, FreeM.cost_bind, FreeM.cost_pure, cost_runGraphProgList,
    List.map_map, add_zero]
  have hmap : (List.finRange n).map ((fun p => p.cost (graphOracle G) (graphWeight G)) ∘
      fun u => FreeM.lift (GraphOp.deg u)) = List.replicate n 1 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp [FreeM.cost_lift, graphWeight_deg]
  rw [hmap]
  simp

/-- Read the adjacency lists of all vertices `0, ..., n - 1`. -/
@[expose] def readAllAdjLists (n : ℕ) : GraphProg n (Fin n → List (Fin n)) := do
  let ls ← runGraphProgList ((List.finRange n).map fun u => FreeM.lift (.adjList u))
  pure fun u => ls.getD u.val []

theorem eval_readAllAdjLists {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (readAllAdjLists n).eval (graphOracle G) = fun u => (G.neighborFinset u).toList := by
  simp only [readAllAdjLists, FreeM.eval_bind, FreeM.eval_pure, eval_runGraphProgList,
    List.map_map]
  funext u
  have hlt : u.val < ((List.finRange n).map
      ((fun p => p.eval (graphOracle G)) ∘ fun u => FreeM.lift (GraphOp.adjList u))).length := by
    simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp [FreeM.eval_lift, graphOracle_adjList]

theorem cost_readAllAdjLists {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (readAllAdjLists n).cost (graphOracle G) (graphWeight G) =
      2 * G.edgeFinset.card + n := by
  simp only [readAllAdjLists, FreeM.cost_bind, FreeM.cost_pure, cost_runGraphProgList,
    List.map_map, add_zero]
  have hsum : ((List.finRange n).map ((fun p => p.cost (graphOracle G) (graphWeight G)) ∘
      fun u => FreeM.lift (GraphOp.adjList u))).sum = ∑ u : Fin n, (G.degree u + 1) := by
    rw [← Fin.sum_univ_def]
    rfl
  rw [hsum, Finset.sum_add_distrib, SimpleGraph.sum_degrees_eq_twice_card_edges,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- Run a `GraphProg n α` for every `u : Fin n` and assemble the function `Fin n → α`. -/
@[expose] def runAllFin {n : ℕ} {α : Type} [Inhabited α] (f : Fin n → GraphProg n α) :
    GraphProg n (Fin n → α) := do
  let res ← runGraphProgList ((List.finRange n).map f)
  pure fun u => res.getD u.val default

theorem eval_runAllFin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {α : Type} [Inhabited α] (f : Fin n → GraphProg n α) :
    (runAllFin f).eval (graphOracle G) = fun u => (f u).eval (graphOracle G) := by
  simp only [runAllFin, FreeM.eval_bind, FreeM.eval_pure, eval_runGraphProgList, List.map_map]
  funext u
  have hlt : u.val < ((List.finRange n).map
      ((fun p => p.eval (graphOracle G)) ∘ f)).length := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp

theorem cost_runAllFin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {α : Type} [Inhabited α] (f : Fin n → GraphProg n α) :
    (runAllFin f).cost (graphOracle G) (graphWeight G) =
      ∑ u : Fin n, (f u).cost (graphOracle G) (graphWeight G) := by
  simp only [runAllFin, FreeM.cost_bind, FreeM.cost_pure, cost_runGraphProgList, List.map_map,
    add_zero]
  rw [← Fin.sum_univ_def]
  rfl

/-- Explicit directed unit-weight edge list of $E_{\le M}(G)$ built from degree and adjacency
lists: for each `u` with `deg u ≤ M` and each `v ∈ adj u`, emits `(u, v, 1)` and `(v, u, 1)`. -/
@[expose] def lowDegEdges (n : ℕ) (deg : Fin n → ℕ) (adj : Fin n → List (Fin n)) (M : ℕ) :
    List (Fin n × Fin n × ℕ) :=
  (List.finRange n).flatMap fun u =>
    if deg u ≤ M then (adj u).flatMap fun v => [(u, v, 1), (v, u, 1)] else []

theorem lowDegEdges_length_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (M : ℕ) :
    (lowDegEdges n (fun u => G.degree u) (fun u => (G.neighborFinset u).toList) M).length ≤
      2 * n * M := by
  simp only [lowDegEdges, List.length_flatMap]
  have hsum : ((List.finRange n).map fun u =>
      (if G.degree u ≤ M then
        ((G.neighborFinset u).toList).flatMap fun v => [(u, v, 1), (v, u, 1)]
      else []).length).sum =
      ∑ u : Fin n, if G.degree u ≤ M then 2 * G.degree u else 0 := by
    rw [← Fin.sum_univ_def]
    congr 1
    funext u
    split_ifs
    · simp only [List.length_flatMap, List.length_cons, List.length_nil]
      have hrep : (((G.neighborFinset u).toList).map fun _ : Fin n => (0 + 1) + 1) =
          List.replicate (G.degree u) 2 := by
        apply List.ext_getElem
        · simp [SimpleGraph.card_neighborFinset_eq_degree]
        · intro i _ _; simp
      rw [hrep]
      simp [Nat.mul_comm]
    · simp
  rw [hsum]
  calc ∑ u : Fin n, (if G.degree u ≤ M then 2 * G.degree u else 0)
      ≤ ∑ _u : Fin n, 2 * M := Finset.sum_le_sum fun u _ => by split_ifs with h <;> omega
    _ = 2 * n * M := by simp [Finset.sum_const, Fintype.card_fin]; ring

theorem mem_lowDegEdges_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (M : ℕ)
    (a b : Fin n) (w : ℕ) :
    (a, b, w) ∈ lowDegEdges n (fun u => G.degree u) (fun u => (G.neighborFinset u).toList) M ↔
      w = 1 ∧ G.Adj a b ∧ (G.degree a ≤ M ∨ G.degree b ≤ M) := by
  simp only [lowDegEdges, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, hu⟩
    split_ifs at hu with hdeg
    · simp only [List.mem_flatMap, Finset.mem_toList, SimpleGraph.mem_neighborFinset,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hu
      rcases hu with ⟨v, huv, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨rfl, huv, Or.inl hdeg⟩
      · exact ⟨rfl, huv.symm, Or.inr hdeg⟩
    · simp at hu
  · rintro ⟨rfl, hab, hdeg | hdeg⟩
    · refine ⟨a, ?_⟩
      rw [ite_eq_left hdeg]
      simp only [List.mem_flatMap, Finset.mem_toList, SimpleGraph.mem_neighborFinset,
        List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨b, hab, Or.inl rfl⟩
    · refine ⟨b, ?_⟩
      rw [ite_eq_left hdeg]
      simp only [List.mem_flatMap, Finset.mem_toList, SimpleGraph.mem_neighborFinset,
        List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨a, hab.symm, Or.inr rfl⟩

/-- Explicit directed unit-weight edge list of the full graph `G` (length `2 * |E(G)|`). -/
@[expose] def fullGraphEdges (n : ℕ) (adj : Fin n → List (Fin n)) :
    List (Fin n × Fin n × ℕ) :=
  (List.finRange n).flatMap fun u => (adj u).map fun v => (u, v, 1)

theorem fullGraphEdges_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (fullGraphEdges n (fun u => (G.neighborFinset u).toList)).length = 2 * G.edgeFinset.card := by
  simp only [fullGraphEdges, List.length_flatMap, List.length_map, Finset.length_toList,
    SimpleGraph.card_neighborFinset_eq_degree]
  rw [← Fin.sum_univ_def, SimpleGraph.sum_degrees_eq_twice_card_edges]

theorem mem_fullGraphEdges_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a b : Fin n) (w : ℕ) :
    (a, b, w) ∈ fullGraphEdges n (fun u => (G.neighborFinset u).toList) ↔ w = 1 ∧ G.Adj a b := by
  simp only [fullGraphEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    Finset.mem_toList, SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
  constructor
  · rintro ⟨u, v, huv, rfl, rfl, rfl⟩; exact ⟨rfl, huv⟩
  · rintro ⟨rfl, hab⟩; exact ⟨a, b, hab, rfl, rfl, rfl⟩

theorem fullGraphEdges_length_of_adj {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (adj : Fin n → List (Fin n)) (hnodup : ∀ u, (adj u).Nodup)
    (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v) :
    (fullGraphEdges n adj).length = 2 * H.edgeFinset.card := by
  have hlen : ∀ u, (adj u).length = H.degree u := fun u => by
    rw [← (adj u).toFinset_card_of_nodup (hnodup u), ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext v; simp [hadj, SimpleGraph.mem_neighborFinset]
  simp only [fullGraphEdges, List.length_flatMap, List.length_map]
  have hsum : ((List.finRange n).map fun u => (adj u).length).sum = ∑ u : Fin n, H.degree u := by
    rw [← Fin.sum_univ_def]; congr 1; funext u; exact hlen u
  rw [hsum, SimpleGraph.sum_degrees_eq_twice_card_edges]

theorem mem_fullGraphEdges_of_adj {n : ℕ} (H : SimpleGraph (Fin n))
    (adj : Fin n → List (Fin n)) (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v)
    (a b : Fin n) (w : ℕ) :
    (a, b, w) ∈ fullGraphEdges n adj ↔ w = 1 ∧ H.Adj a b := by
  simp only [fullGraphEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨u, v, huv, rfl, rfl, rfl⟩; exact ⟨rfl, (hadj u v).mp huv⟩
  · rintro ⟨rfl, hab⟩; exact ⟨a, b, (hadj a b).mpr hab, rfl, rfl, rfl⟩

theorem lowDegEdges_length_le_of_adj {n : ℕ} (H : SimpleGraph (Fin n))
    (adj : Fin n → List (Fin n)) (hnodup : ∀ u, (adj u).Nodup)
    (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v) (M : ℕ) :
    (lowDegEdges n (fun u => (adj u).length) adj M).length ≤ 2 * n * M := by
  classical
  have hlen : ∀ u, (adj u).length = H.degree u := fun u => by
    rw [← (adj u).toFinset_card_of_nodup (hnodup u), ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext v; simp [hadj, SimpleGraph.mem_neighborFinset]
  simp only [lowDegEdges, List.length_flatMap]
  have hsum : ((List.finRange n).map fun u =>
      (if (adj u).length ≤ M then
        (adj u).flatMap fun v => [(u, v, 1), (v, u, 1)]
      else []).length).sum =
      ∑ u : Fin n, if H.degree u ≤ M then 2 * H.degree u else 0 := by
    rw [← Fin.sum_univ_def]
    congr 1; funext u
    rw [hlen u]
    split_ifs
    · simp only [List.length_flatMap, List.length_cons, List.length_nil]
      have hrep : ((adj u).map fun _ : Fin n => (0 + 1) + 1) = List.replicate (H.degree u) 2 := by
        apply List.ext_getElem
        · simp [hlen u]
        · intro i _ _; simp
      rw [hrep]; simp [Nat.mul_comm]
    · simp
  rw [hsum]
  calc ∑ u : Fin n, (if H.degree u ≤ M then 2 * H.degree u else 0)
      ≤ ∑ _u : Fin n, 2 * M := Finset.sum_le_sum fun u _ => by split_ifs with h <;> omega
    _ = 2 * n * M := by simp [Finset.sum_const, Fintype.card_fin]; ring

theorem mem_lowDegEdges_of_adj {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (adj : Fin n → List (Fin n)) (hnodup : ∀ u, (adj u).Nodup)
    (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v) (M : ℕ) (a b : Fin n) (w : ℕ) :
    (a, b, w) ∈ lowDegEdges n (fun u => (adj u).length) adj M ↔
      w = 1 ∧ H.Adj a b ∧ (H.degree a ≤ M ∨ H.degree b ≤ M) := by
  have hlen : ∀ u, (adj u).length = H.degree u := fun u => by
    rw [← (adj u).toFinset_card_of_nodup (hnodup u), ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext v; simp [hadj, SimpleGraph.mem_neighborFinset]
  simp only [lowDegEdges, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, hu⟩
    have hlenu := hlen u
    split_ifs at hu with hdeg
    · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hu
      rcases hu with ⟨v, huv, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨rfl, (hadj a b).mp huv, Or.inl (hlenu ▸ hdeg)⟩
      · exact ⟨rfl, ((hadj b a).mp huv).symm, Or.inr (hlenu ▸ hdeg)⟩
    · simp at hu
  · rintro ⟨rfl, hab, hdeg | hdeg⟩
    · refine ⟨a, ?_⟩
      have hlena : (adj a).length ≤ M := (hlen a).symm ▸ hdeg
      rw [ite_eq_left hlena]
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨b, (hadj a b).mpr hab, Or.inl rfl⟩
    · refine ⟨b, ?_⟩
      have hlenb : (adj b).length ≤ M := (hlen b).symm ▸ hdeg
      rw [ite_eq_left hlenb]
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨a, (hadj b a).mpr hab.symm, Or.inr rfl⟩

/-- Single edge in `edges` bounds `dijkstraInstanceOfEdges.dist`. -/
theorem dijkstraInstanceOfEdges_dist_le_of_mem {n : ℕ} (src : Fin n)
    (edges : List (Fin n × Fin n × ℕ)) {u v : Fin n} {w : ℕ} (h : (u, v, w) ∈ edges) :
    (dijkstraInstanceOfEdges n src edges).dist u v ≤ w := by
  obtain ⟨w', hw', hle⟩ := dijkstraInstanceOfEdges_weight_le src edges h
  exact (dijkstra_dist_le_of_weight _ hw').trans (by exact_mod_cast hle)

/-- Any adjacent pair has graph distance at most `1`. -/
theorem edist_le_one_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} (h : G.Adj u v) :
    G.edist u v ≤ 1 := by
  simpa using G.edist_le (SimpleGraph.Walk.cons h .nil)

/-- Lifting any walk in a graph `H` whose edges appear with weight `1` in `edges` bounds
`dijkstraInstanceOfEdges.dist` by the walk length. -/
theorem dijkstraInstanceOfEdges_dist_le_of_walk {n : ℕ} (src : Fin n)
    (edges : List (Fin n × Fin n × ℕ)) (H : SimpleGraph (Fin n))
    (hH : ∀ a b : Fin n, H.Adj a b → (a, b, 1) ∈ edges) :
    ∀ {u v : Fin n} (p : H.Walk u v),
      (dijkstraInstanceOfEdges n src edges).dist u v ≤ p.length
  | u, _, .nil => by
    let I := dijkstraInstanceOfEdges n src edges
    let u' : I.Vertex := u
    change (⨅ q : Quiver.Path (V := I.Vertex) u' u', q.addWeight I.arrowWeight) ≤ 0
    exact iInf_le_of_le Quiver.Path.nil (by rw [Quiver.Path.addWeight_nil])
  | _, _, .cons hadj q => by
    have hstep : (dijkstraInstanceOfEdges n src edges).dist _ _ ≤ 1 :=
      dijkstraInstanceOfEdges_dist_le_of_mem src edges (hH _ _ hadj)
    have ih := dijkstraInstanceOfEdges_dist_le_of_walk src edges H hH q
    calc (dijkstraInstanceOfEdges n src edges).dist _ _
        ≤ (dijkstraInstanceOfEdges n src edges).dist _ _ +
            (dijkstraInstanceOfEdges n src edges).dist _ _ := dijkstra_dist_trans _ _ _ _
      _ ≤ (1 : ℕ∞) + q.length := add_le_add hstep ih
      _ = ((SimpleGraph.Walk.cons hadj q).length : ℕ∞) := by
          simp [SimpleGraph.Walk.length_cons, add_comm]

/-- Lower bound on `dijkstraInstanceOfEdges.dist` when every edge in `edges` dominates `G.edist`. -/
theorem edist_le_dijkstraInstanceOfEdges_dist {n : ℕ} (G : SimpleGraph (Fin n))
    (src : Fin n) (edges : List (Fin n × Fin n × ℕ))
    (hedge : ∀ e ∈ edges, G.edist e.1 e.2.1 ≤ e.2.2) (u v : Fin n) :
    G.edist u v ≤ (dijkstraInstanceOfEdges n src edges).dist u v :=
  edist_le_dijkstra_dist G (dijkstraInstanceOfEdges n src edges) rfl
    (fun a b w hw => hedge (a, b, w) (dijkstraInstanceOfEdges_mem_of_weight src edges hw)) u v

/-- Exact distance equality when running Dijkstra on `fullGraphEdges`. -/
theorem dijkstra_fullGraphEdges_eq_edist {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (src u : Fin n) :
    (dijkstraInstanceOfEdges n src
      (fullGraphEdges n fun v => (G.neighborFinset v).toList)).dist src u = G.edist src u := by
  apply le_antisymm
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    exact dijkstraInstanceOfEdges_dist_le_of_walk src _ G
      (fun a b hab => (mem_fullGraphEdges_iff G a b 1).mpr ⟨rfl, hab⟩) p
  · refine edist_le_dijkstraInstanceOfEdges_dist G src _ (fun e he => ?_) src u
    rcases e with ⟨a, b, w⟩
    obtain ⟨rfl, hadj⟩ := (mem_fullGraphEdges_iff G a b w).mp he
    exact edist_le_one_of_adj hadj

end GraphProgHelpers

/-! ### Lemma 2.3 (`lem:dethittingset`): Deterministic hitting set in $O(n^2)$ time -/

section DetHittingSet

/-- Pick a vertex maximizing `score` over `l`, initialized at `v0`. -/
private def bestVertex {n : ℕ} (score : Fin n → ℕ) (v0 : Fin n) (l : List (Fin n)) : Fin n :=
  l.foldl (fun acc v => if score acc < score v then v else acc) v0

private theorem score_le_bestVertex {n : ℕ} (score : Fin n → ℕ) :
    ∀ (l : List (Fin n)) (v0 : Fin n),
      score v0 ≤ score (bestVertex score v0 l) ∧
      ∀ v ∈ l, score v ≤ score (bestVertex score v0 l)
  | [], v0 => ⟨le_rfl, fun _ h => by simp at h⟩
  | x :: xs, v0 => by
    simp only [bestVertex, List.foldl_cons]
    set acc := if score v0 < score x then x else v0
    have hstep_v0 : score v0 ≤ score acc := by
      dsimp only [acc]; split_ifs with h <;> omega
    have hstep_x : score x ≤ score acc := by
      dsimp only [acc]; split_ifs with h <;> omega
    have ih := score_le_bestVertex score xs acc
    refine ⟨hstep_v0.trans ih.1, fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact hstep_x.trans ih.1
    · exact ih.2 v hv'

/-- One greedy step: given uncovered set `U` and adjacency function `adj`, pick a vertex `s`
maximizing `|{u ∈ U | s ∈ adj u}|`, add `s` to `S`, and remove all covered `u` from `U`. -/
private noncomputable def greedyHitStep {n : ℕ} (adj : Fin n → List (Fin n))
    (state : Finset (Fin n) × Finset (Fin n)) : Finset (Fin n) × Finset (Fin n) :=
  let S := state.1
  let U := state.2
  if hU : U.Nonempty then
    let score (v : Fin n) : ℕ := (U.filter fun u => v ∈ adj u).card
    let s := bestVertex score hU.choose (List.finRange n)
    (insert s S, U.filter fun u => s ∉ adj u)
  else (S, U)

/-- Iterate `greedyHitStep` for `steps` rounds. -/
private noncomputable def greedyHitLoop {n : ℕ} (adj : Fin n → List (Fin n)) :
    ℕ → Finset (Fin n) × Finset (Fin n) → Finset (Fin n) × Finset (Fin n)
  | 0, st => st
  | k + 1, st => greedyHitLoop adj k (greedyHitStep adj st)

/-- Compute a deterministic degree-`d` hitting set from any explicit adjacency-list representation
`adj` of a graph on `Fin n` (reused by both `detHittingSetProg` and `SparseAPSP`). -/
noncomputable def detHittingSetOnAdj (n d : ℕ) (adj : Fin n → List (Fin n)) : Finset (Fin n) :=
  let U0 : Finset (Fin n) := Finset.univ.filter fun u => d ≤ (adj u).length
  (greedyHitLoop adj n (∅, U0)).1

/-- Deterministic $O(n^2)$-time hitting-set algorithm (`lem:dethittingset`, `main.tex:327-330`). -/
noncomputable def detHittingSetProg (n d : ℕ) : GraphProg n (Finset (Fin n)) := do
  let adj ← readAllAdjLists n
  GraphProg.charge (n * n + 1)
  pure (detHittingSetOnAdj n d adj)

private theorem greedyHitStep_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (adj : Fin n → List (Fin n)) (hadj : ∀ u v, v ∈ adj u ↔ G.Adj u v)
    (S U : Finset (Fin n))
    (hUdeg : ∀ u ∈ U, d ≤ G.degree u)
    (hinv : ∀ u : Fin n, d ≤ G.degree u → u ∉ U → ∃ s ∈ S, G.Adj u s) :
    let st' := greedyHitStep adj (S, U)
    (∀ u ∈ st'.2, d ≤ G.degree u) ∧
    (∀ u : Fin n, d ≤ G.degree u → u ∉ st'.2 → ∃ s ∈ st'.1, G.Adj u s) ∧
    st'.1.card ≤ S.card + (if U.Nonempty then 1 else 0) ∧
    (U.Nonempty → n * st'.2.card ≤ (n - d) * U.card) := by
  classical
  dsimp only [greedyHitStep]
  by_cases hU : U.Nonempty
  · rw [dite_eq_left hU]
    set score : Fin n → ℕ := fun v => (U.filter fun u => v ∈ adj u).card
    set s : Fin n := bestVertex score hU.choose (List.finRange n)
    have hs_max : ∀ v : Fin n, score v ≤ score s := fun v =>
      (score_le_bestVertex score (List.finRange n) hU.choose).2 v (List.mem_finRange v)
    have hUdeg' : ∀ u ∈ U.filter (fun u => s ∉ adj u), d ≤ G.degree u := fun u hu =>
      hUdeg u (Finset.mem_filter.mp hu).1
    have hinv' : ∀ u : Fin n, d ≤ G.degree u → u ∉ U.filter (fun u => s ∉ adj u) →
        ∃ s' ∈ insert s S, G.Adj u s' := by
      intro u hdu hnot
      by_cases huU : u ∈ U
      · have hsadj : s ∈ adj u := by
          by_contra hns
          exact hnot (Finset.mem_filter.mpr ⟨huU, hns⟩)
        exact ⟨s, Finset.mem_insert_self s S, (hadj u s).mp hsadj⟩
      · obtain ⟨s', hs'S, hadj'⟩ := hinv u hdu huU
        exact ⟨s', Finset.mem_insert_of_mem hs'S, hadj'⟩
    have hScard : (insert s S).card ≤ S.card + 1 := Finset.card_insert_le s S
    have hdouble : ∑ v : Fin n, score v = ∑ u ∈ U, G.degree u := by
      simp only [score, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      have heq : (∑ v : Fin n, if v ∈ adj u then 1 else 0) = (G.neighborFinset u).card := by
        rw [← Finset.card_filter]
        congr 1
        ext v
        simp [hadj, SimpleGraph.mem_neighborFinset]
      rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
    have hsum_ge : d * U.card ≤ n * score s := by
      calc d * U.card = ∑ _u ∈ U, d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ U, G.degree u := Finset.sum_le_sum fun u hu => hUdeg u hu
        _ = ∑ v : Fin n, score v := hdouble.symm
        _ ≤ ∑ _v : Fin n, score s := Finset.sum_le_sum fun v _ => hs_max v
        _ = n * score s := by simp [Finset.sum_const, Fintype.card_fin]
    have hpart : (U.filter fun u => s ∉ adj u).card + score s = U.card := by
      rw [add_comm]
      exact Finset.card_filter_add_card_filter_not (s := U) (p := fun u => s ∈ adj u)
    have hdn : d ≤ n := by
      obtain ⟨u0, hu0⟩ := hU
      have hlt : G.degree u0 < n := by
        simpa using G.degree_lt_card_verts u0
      have := hUdeg u0 hu0
      omega
    refine ⟨hUdeg', hinv', by simpa [hU] using hScard, fun _ => ?_⟩
    dsimp only
    have h1 : n * (U.filter fun u => s ∉ adj u).card + n * score s = n * U.card := by
      rw [← Nat.mul_add, hpart]
    have h2 : (n - d) * U.card + d * U.card = n * U.card := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hdn]
    omega
  · rw [dite_eq_right hU]
    exact ⟨hUdeg, hinv, by simp [hU], fun h => absurd h hU⟩

/-- Specification of `detHittingSetOnAdj` for any duplicate-free adjacency representation `adj`
of a graph `G` on `Fin n`. -/
theorem detHittingSetOnAdj_spec {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : Fin n → List (Fin n)) (hnodup : ∀ u, (adj u).Nodup)
    (hadj : ∀ u v, v ∈ adj u ↔ G.Adj u v) (hd : 1 ≤ d) (hdn : d ≤ n) :
    let S := detHittingSetOnAdj n d adj
    IsHittingSet G d S ∧ S.card ≤ ⌊((n : ℝ) / d) * Real.log n⌋₊ + 1 := by
  classical
  have hn1 : 1 ≤ n := hd.trans hdn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hlen : ∀ u : Fin n, (adj u).length = G.degree u := by
    intro u
    rw [← (adj u).toFinset_card_of_nodup (hnodup u), ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp [hadj, SimpleGraph.mem_neighborFinset]
  set U0 : Finset (Fin n) := Finset.univ.filter fun u => d ≤ (adj u).length
  have hU0_eq : U0 = Finset.univ.filter fun u => d ≤ G.degree u := by
    ext u
    simp [U0, hlen]
  have hloop : ∀ k : ℕ,
      let st := greedyHitLoop adj k (∅, U0)
      (∀ u ∈ st.2, d ≤ G.degree u) ∧
      (∀ u : Fin n, d ≤ G.degree u → u ∉ st.2 → ∃ s ∈ st.1, G.Adj u s) ∧
      st.1.card ≤ min k (⌊((n : ℝ) / d) * Real.log n⌋₊ + 1) ∧
      ((st.2.card : ℝ) ≤ (n : ℝ) * (1 - (d : ℝ) / n) ^ k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun u hu => by
          dsimp only [greedyHitLoop] at hu
          rw [hU0_eq, Finset.mem_filter] at hu
          exact hu.2,
        fun u hdu hnot => absurd (by
          dsimp only [greedyHitLoop]
          rw [hU0_eq, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hdu⟩) hnot,
        by simp [greedyHitLoop], ?_⟩
      simp only [greedyHitLoop, pow_zero, mul_one]
      have hle : U0.card ≤ n := by
        simpa using Finset.card_le_univ U0
      exact_mod_cast hle
    | succ k ih =>
      have hcomm : ∀ (m : ℕ) (st : Finset (Fin n) × Finset (Fin n)),
          greedyHitLoop adj (m + 1) st = greedyHitStep adj (greedyHitLoop adj m st) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ihm => intro st; exact ihm (greedyHitStep adj st)
      rw [hcomm k (∅, U0)]
      set st := greedyHitLoop adj k (∅, U0)
      rcases ih with ⟨hdeg, hinv, hScard, hUcard⟩
      have hst := greedyHitStep_spec G adj hadj st.1 st.2 hdeg hinv
      refine ⟨hst.1, hst.2.1, ?_, ?_⟩
      · by_cases hne : st.2.Nonempty
        · have hklt : k < ⌊((n : ℝ) / d) * Real.log n⌋₊ + 1 := by
            by_contra hge
            push Not at hge
            have hk_gt : ((n : ℝ) / d) * Real.log n < k := by
              have h1 := Nat.lt_floor_add_one (((n : ℝ) / d) * Real.log n)
              have h2 : ((⌊((n : ℝ) / d) * Real.log n⌋₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hge
              push_cast at h2
              linarith
            have hexp : (1 - (d : ℝ) / n) ^ k ≤ Real.exp (-((k : ℝ) * (d : ℝ) / n)) :=
              Real.one_sub_pow_le_exp (div_le_one_of_le₀ (by exact_mod_cast hdn) hn0.le)
                (by ring_nf; rfl)
            have hlt1 : (n : ℝ) * Real.exp (-((k : ℝ) * (d : ℝ) / n)) < 1 := by
              have harg : Real.log (n : ℝ) < (k : ℝ) * (d : ℝ) / n := by
                have hmul := (mul_lt_mul_iff_left₀ (div_pos hd0 hn0)).mpr hk_gt
                have heq : ((n : ℝ) / d * Real.log n) * ((d : ℝ) / n) = Real.log n := by
                  field_simp
                have heq2 : (k : ℝ) * ((d : ℝ) / n) = (k : ℝ) * (d : ℝ) / n := by ring
                linarith
              have h2 : Real.exp (-((k : ℝ) * (d : ℝ) / n)) < (n : ℝ)⁻¹ := by
                rw [Real.exp_neg]
                calc (Real.exp ((k : ℝ) * (d : ℝ) / n))⁻¹
                    < (Real.exp (Real.log (n : ℝ)))⁻¹ :=
                      inv_strictAnti₀ (Real.exp_pos _) (Real.exp_lt_exp.mpr harg)
                  _ = (n : ℝ)⁻¹ := by rw [Real.exp_log hn0]
              calc (n : ℝ) * Real.exp (-((k : ℝ) * (d : ℝ) / n))
                  < (n : ℝ) * (n : ℝ)⁻¹ := mul_lt_mul_of_pos_left h2 hn0
                _ = 1 := mul_inv_cancel₀ hn0.ne'
            have hcard_lt : (st.2.card : ℝ) < 1 :=
              (hUcard.trans (mul_le_mul_of_nonneg_left hexp hn0.le)).trans_lt hlt1
            have hcard_pos : (1 : ℝ) ≤ st.2.card := by
              exact_mod_cast Finset.card_pos.mpr hne
            linarith
          have h1 : (greedyHitStep adj st).1.card ≤ st.1.card + 1 := by
            simpa [hne] using hst.2.2.1
          have h2 : st.1.card ≤ k := hScard.trans (min_le_left _ _)
          exact le_min (by omega) (by omega)
        · have h1 : (greedyHitStep adj st).1.card ≤ st.1.card := by
            simpa [hne] using hst.2.2.1
          exact h1.trans (le_min (hScard.trans ((min_le_left _ _).trans (Nat.le_succ k)))
            (hScard.trans (min_le_right _ _)))
      · by_cases hne : st.2.Nonempty
        · have hstep_nat := hst.2.2.2 hne
          have hstepR : (n : ℝ) * ((greedyHitStep adj st).2.card : ℝ) ≤
              ((n : ℝ) - d) * (st.2.card : ℝ) := by
            have : ((n * (greedyHitStep adj st).2.card : ℕ) : ℝ) ≤
                (((n - d) * st.2.card : ℕ) : ℝ) := by exact_mod_cast hstep_nat
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hdn] at this
            exact this
          have hstep_div : ((greedyHitStep adj st).2.card : ℝ) ≤
              (1 - (d : ℝ) / n) * (st.2.card : ℝ) := by
            rw [show 1 - (d : ℝ) / n = ((n : ℝ) - d) / n by field_simp, div_mul_eq_mul_div,
              le_div_iff₀ hn0, mul_comm]
            exact hstepR
          have hnn : 0 ≤ 1 - (d : ℝ) / n :=
            sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hdn) hn0.le)
          calc ((greedyHitStep adj st).2.card : ℝ)
              ≤ (1 - (d : ℝ) / n) * ((n : ℝ) * (1 - (d : ℝ) / n) ^ k) :=
                hstep_div.trans (mul_le_mul_of_nonneg_left hUcard hnn)
            _ = (n : ℝ) * (1 - (d : ℝ) / n) ^ (k + 1) := by rw [pow_succ]; ring
        · have hemp : (greedyHitStep adj st).2 = ∅ := by
            dsimp only [greedyHitStep]; rw [dite_eq_right hne]
            exact Finset.not_nonempty_iff_eq_empty.mp hne
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          have hnn : 0 ≤ 1 - (d : ℝ) / n :=
            sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hdn) hn0.le)
          positivity
  have hU_empty : (greedyHitLoop adj n (∅, U0)).2 = ∅ := by
    have hdecr : ∀ k : ℕ, (greedyHitLoop adj k (∅, U0)).2.card ≤ n - k := by
      intro k
      induction k with
      | zero => simpa [greedyHitLoop] using Finset.card_le_univ U0
      | succ k ih =>
        have hcomm : ∀ (m : ℕ) (st : Finset (Fin n) × Finset (Fin n)),
            greedyHitLoop adj (m + 1) st = greedyHitStep adj (greedyHitLoop adj m st) := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ihm => intro st; exact ihm (greedyHitStep adj st)
        rw [hcomm k (∅, U0)]
        set st := greedyHitLoop adj k (∅, U0)
        by_cases hne : st.2.Nonempty
        · have hst := greedyHitStep_spec G adj hadj st.1 st.2 (hloop k).1 (hloop k).2.1
          have hmul := hst.2.2.2 hne
          have hlt : (greedyHitStep adj st).2.card < st.2.card := by
            have hpos : 0 < st.2.card := Finset.card_pos.mpr hne
            have hstrict : (n - d) * st.2.card < n * st.2.card :=
              Nat.mul_lt_mul_of_pos_right (by omega) hpos
            have : n * (greedyHitStep adj st).2.card < n * st.2.card :=
              lt_of_le_of_lt hmul hstrict
            exact Nat.lt_of_mul_lt_mul_left this
          omega
        · have hemp : st.2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          have : (greedyHitStep adj st).2 = ∅ := by
            dsimp only [greedyHitStep]; rw [dite_eq_right hne]; exact hemp
          rw [this, Finset.card_empty]; omega
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using hdecr n))
  refine ⟨?_, (hloop n).2.2.1.trans (min_le_right _ _)⟩
  intro u hdu
  exact (hloop n).2.1 u hdu (by rw [hU_empty]; simp)

/-- **Lemma 2.3** (`lem:dethittingset`, `main.tex:327-330`):
for any unweighted undirected graph `G` on `Fin n` and `1 ≤ d ≤ n`, `detHittingSetProg n d` runs
in $O(n^2)$ time (`≤ 3 * n ^ 2 + n + 1`) and returns a degree-`d` hitting set `S` of size at most
`⌊(n / d) * Real.log n⌋₊ + 1` (hence $O((n / d) \log n)$). -/
theorem lem_dethittingset {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : 1 ≤ d) (hdn : d ≤ n) :
    let S := (detHittingSetProg n d).eval (graphOracle G)
    IsHittingSet G d S ∧
    S.card ≤ ⌊((n : ℝ) / d) * Real.log n⌋₊ + 1 ∧
    (detHittingSetProg n d).cost (graphOracle G) (graphWeight G) ≤ 3 * n * n + n + 1 := by
  have heval : (detHittingSetProg n d).eval (graphOracle G) =
      detHittingSetOnAdj n d (fun u => (G.neighborFinset u).toList) := by
    simp only [detHittingSetProg, FreeM.eval_bind, FreeM.eval_pure, eval_readAllAdjLists]
  have hspec := detHittingSetOnAdj_spec G (fun u => (G.neighborFinset u).toList)
    (fun u => Finset.nodup_toList _)
    (fun u v => by simp [SimpleGraph.mem_neighborFinset]) hd hdn
  refine ⟨heval ▸ hspec.1, heval ▸ hspec.2, ?_⟩
  simp only [detHittingSetProg, FreeM.cost_bind, FreeM.cost_pure, cost_readAllAdjLists,
    cost_graphCharge, add_zero]
  have hedge : 2 * G.edgeFinset.card ≤ n * n := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    calc ∑ u : Fin n, G.degree u ≤ ∑ _u : Fin n, n :=
          Finset.sum_le_sum fun u _ => (G.degree_lt_card_verts u).le.trans (by simp)
      _ = n * n := by simp [Finset.sum_const, Fintype.card_fin]
  have h3 : 3 * n * n = 3 * (n * n) := by ring
  omega

end DetHittingSet

/-! ### Lemma 2.6 (`lem:decomp`): Deterministic diameter-$\le 4$ cluster decomposition -/

section ClusterDecomp

/-- Phase 1 step: if `v ∈ rem` and `|(adj v ∩ rem)| ≥ d`, form a new cluster
`(v, {v} ∪ (adj v ∩ rem))` and remove it from `rem`. -/
private def phase1Step {n : ℕ} (d : ℕ) (adj : Fin n → List (Fin n))
    (state : Finset (Fin n) × List (Fin n × Finset (Fin n))) (v : Fin n) :
    Finset (Fin n) × List (Fin n × Finset (Fin n)) :=
  let rem := state.1
  let clusters := state.2
  if v ∈ rem then
    let nbrs := rem.filter fun w => w ∈ adj v
    if d ≤ nbrs.card then
      let C := insert v nbrs
      (rem \ C, (v, C) :: clusters)
    else (rem, clusters)
  else (rem, clusters)

/-- Phase 2 step: for a remaining vertex `v`, if `v` has a neighbor in some Phase-1 core `core`
(which has radius `≤ 1` around `c`), attach `v` to the first such cluster's full set `cur`.
Checking membership in the immutable `core` (rather than the growing `cur`) guarantees every
attached vertex has distance `≤ 2` to `c`, so the final cluster has weak diameter `≤ 4`. -/
private def attachToClusters {n : ℕ} (adj : Fin n → List (Fin n)) (v : Fin n) :
    List (Fin n × Finset (Fin n) × Finset (Fin n)) →
      Bool × List (Fin n × Finset (Fin n) × Finset (Fin n))
  | [] => (false, [])
  | (c, core, cur) :: cs =>
    if (adj v).any (fun w => w ∈ core) then
      (true, (c, core, insert v cur) :: cs)
    else
      let res := attachToClusters adj v cs
      (res.1, (c, core, cur) :: res.2)

private def phase2Step {n : ℕ} (adj : Fin n → List (Fin n))
    (state : Finset (Fin n) × List (Fin n × Finset (Fin n) × Finset (Fin n))) (v : Fin n) :
    Finset (Fin n) × List (Fin n × Finset (Fin n) × Finset (Fin n)) :=
  let R := state.1
  let clusters := state.2
  let res := attachToClusters adj v clusters
  if res.1 then (R, res.2) else (insert v R, clusters)

/-- Compute the two-phase diameter-$\le 4$ cluster decomposition directly from any explicit
adjacency-list representation `adj` of a graph on `Fin n`. -/
noncomputable def clusterDecompOnAdj (n d : ℕ) (adj : Fin n → List (Fin n)) :
    Finset (Fin n) × List (Finset (Fin n)) :=
  let st1 := (List.finRange n).foldl (phase1Step d adj) (Finset.univ, [])
  let init2 := st1.2.map fun cC => (cC.1, cC.2, cC.2)
  let st2 := (st1.1.toList).foldl (phase2Step adj) (∅, init2)
  (st2.1, st2.2.map fun x => x.2.2)

/-- Deterministic $O(n + m)$-time diameter-$\le 4$ cluster decomposition (`lem:decomp`,
`main.tex:355-374`). Returns `(R, [H₁, ..., H_h])`. -/
noncomputable def clusterDecompProg (n d : ℕ) :
    GraphProg n (Finset (Fin n) × List (Finset (Fin n))) := do
  let adj ← readAllAdjLists n
  let m2 := ((List.finRange n).map fun u => (adj u).length).sum
  GraphProg.charge (n + m2 + 1)
  pure (clusterDecompOnAdj n d adj)

private theorem phase1_invariants {n d : ℕ} (G : SimpleGraph (Fin n))
    (adj : Fin n → List (Fin n)) (hadj : ∀ u v, v ∈ adj u ↔ G.Adj u v) :
    ∀ (l : List (Fin n)) (st0 : Finset (Fin n) × List (Fin n × Finset (Fin n))),
      (∀ cC ∈ st0.2, d < cC.2.card ∧ cC.1 ∈ cC.2 ∧ (∀ x ∈ cC.2, G.edist x cC.1 ≤ 1)) →
      (∀ cC ∈ st0.2, Disjoint st0.1 cC.2) →
      (st0.2.map Prod.snd).Pairwise Disjoint →
      (st0.1 ∪ st0.2.foldr (fun cC acc => cC.2 ∪ acc) ∅ = Finset.univ) →
      let st := l.foldl (phase1Step d adj) st0
      (∀ cC ∈ st.2, d < cC.2.card ∧ cC.1 ∈ cC.2 ∧ (∀ x ∈ cC.2, G.edist x cC.1 ≤ 1)) ∧
      (∀ cC ∈ st.2, Disjoint st.1 cC.2) ∧
      (st.2.map Prod.snd).Pairwise Disjoint ∧
      (st.1 ∪ st.2.foldr (fun cC acc => cC.2 ∪ acc) ∅ = Finset.univ) ∧
      (st.1 ⊆ st0.1) ∧
      (∀ v ∈ l, v ∈ st.1 → (st.1.filter fun w => w ∈ adj v).card < d) := by
  classical
  intro l
  induction l with
  | nil =>
    intro st0 h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4, Subset.rfl, fun _ h => by simp at h⟩
  | cons v vs ih =>
    intro st0 h1 h2 h3 h4
    simp only [List.foldl_cons]
    set st1 := phase1Step d adj st0 v
    have hst1 :
        (∀ cC ∈ st1.2, d < cC.2.card ∧ cC.1 ∈ cC.2 ∧ (∀ x ∈ cC.2, G.edist x cC.1 ≤ 1)) ∧
        (∀ cC ∈ st1.2, Disjoint st1.1 cC.2) ∧
        (st1.2.map Prod.snd).Pairwise Disjoint ∧
        (st1.1 ∪ st1.2.foldr (fun cC acc => cC.2 ∪ acc) ∅ = Finset.univ) ∧
        st1.1 ⊆ st0.1 ∧
        (v ∈ st1.1 → (st1.1.filter fun w => w ∈ adj v).card < d) := by
      dsimp only [st1, phase1Step]
      by_cases hv : v ∈ st0.1
      · rw [ite_eq_left hv]
        set nbrs := st0.1.filter fun w => w ∈ adj v
        by_cases hd : d ≤ nbrs.card
        · rw [ite_eq_left hd]
          set C := insert v nbrs
          have hv_not : v ∉ nbrs := by
            simp only [nbrs, Finset.mem_filter]
            intro h; exact G.loopless.irrefl v ((hadj v v).mp h.2)
          have hC_card : d < C.card := by
            rw [Finset.card_insert_of_notMem hv_not]; omega
          have hC_sub : C ⊆ st0.1 := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxn
            · exact hv
            · exact (Finset.mem_filter.mp hxn).1
          have hC_rad : ∀ x ∈ C, G.edist x v ≤ 1 := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxn
            · simp
            · exact edist_le_one_of_adj ((hadj v x).mp (Finset.mem_filter.mp hxn).2).symm
          refine ⟨?_, ?_, ?_, ?_, Finset.sdiff_subset, ?_⟩
          · intro cC hcC
            rcases List.mem_cons.mp hcC with rfl | hcC'
            · exact ⟨hC_card, Finset.mem_insert_self v nbrs, hC_rad⟩
            · exact h1 cC hcC'
          · intro cC hcC
            rcases List.mem_cons.mp hcC with rfl | hcC'
            · exact Finset.sdiff_disjoint
            · exact Disjoint.mono_left Finset.sdiff_subset (h2 cC hcC')
          · simp only [List.map_cons, List.pairwise_cons]
            refine ⟨fun H hH => ?_, h3⟩
            obtain ⟨cC, hcC, rfl⟩ := List.mem_map.mp hH
            exact Disjoint.mono_left hC_sub (h2 cC hcC)
          · simp only [List.foldr_cons]
            rw [← Finset.union_assoc, Finset.sdiff_union_of_subset hC_sub, h4]
          · intro hvin
            exact absurd (Finset.mem_insert_self v nbrs) (Finset.mem_sdiff.mp hvin).2
        · rw [ite_eq_right hd]
          exact ⟨h1, h2, h3, h4, Subset.rfl, fun _ => Nat.lt_of_not_le hd⟩
      · rw [ite_eq_right hv]
        exact ⟨h1, h2, h3, h4, Subset.rfl, fun h => absurd h hv⟩
    have hrec := ih st1 hst1.1 hst1.2.1 hst1.2.2.1 hst1.2.2.2.1
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1.trans hst1.2.2.2.2.1, ?_⟩
    intro u hu hu_rem
    rcases List.mem_cons.mp hu with rfl | hu'
    · have hu_st1 : u ∈ st1.1 := hrec.2.2.2.2.1 hu_rem
      have hsub : (vs.foldl (phase1Step d adj) st1).1.filter (fun w => w ∈ adj u) ⊆
          st1.1.filter (fun w => w ∈ adj u) :=
        Finset.filter_subset_filter _ hrec.2.2.2.2.1
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (hst1.2.2.2.2.2 hu_st1)
    · exact hrec.2.2.2.2.2 u hu' hu_rem

private theorem attachToClusters_spec {n d : ℕ} (G : SimpleGraph (Fin n))
    (adj : Fin n → List (Fin n)) (hadj : ∀ u v, v ∈ adj u ↔ G.Adj u v)
    (v : Fin n) :
    ∀ (cs : List (Fin n × Finset (Fin n) × Finset (Fin n))),
      (∀ t ∈ cs, v ∉ t.2.2) →
      (cs.map fun t => t.2.2).Pairwise Disjoint →
      (∀ t ∈ cs, d < t.2.1.card ∧ t.2.1 ⊆ t.2.2 ∧
        (∀ x ∈ t.2.1, G.edist x t.1 ≤ 1) ∧ (∀ x ∈ t.2.2, G.edist x t.1 ≤ 2)) →
      let res := attachToClusters adj v cs
      (res.2.map fun t => t.2.1) = (cs.map fun t => t.2.1) ∧
      (∀ t ∈ res.2, d < t.2.1.card ∧ t.2.1 ⊆ t.2.2 ∧
        (∀ x ∈ t.2.1, G.edist x t.1 ≤ 1) ∧ (∀ x ∈ t.2.2, G.edist x t.1 ≤ 2)) ∧
      (res.1 = false → res.2 = cs ∧ ∀ t ∈ cs, ∀ w ∈ t.2.1, ¬ G.Adj v w) ∧
      (res.1 = true →
        (res.2.map fun t => t.2.2).Pairwise Disjoint ∧
        (res.2.foldr (fun t acc => t.2.2 ∪ acc) ∅ =
          insert v (cs.foldr (fun t acc => t.2.2 ∪ acc) ∅)) ∧
        (∀ S : Finset (Fin n), v ∉ S → (∀ t ∈ cs, Disjoint S t.2.2) →
          ∀ t ∈ res.2, Disjoint S t.2.2)) := by
  classical
  intro cs
  induction cs with
  | nil =>
    intro _ _ _
    refine ⟨rfl, fun _ h => absurd h (List.not_mem_nil),
      fun _ => ⟨rfl, fun _ h => absurd h (List.not_mem_nil)⟩,
      fun h => by dsimp only [attachToClusters] at h; exact Bool.noConfusion h⟩
  | cons t cs ih =>
    rcases t with ⟨c, core, cur⟩
    intro hnot hpw hinv
    have hnot_head : v ∉ cur := hnot _ List.mem_cons_self
    have hnot_tail : ∀ t' ∈ cs, v ∉ t'.2.2 := fun t' ht' => hnot t' (List.mem_cons_of_mem _ ht')
    rw [List.map_cons] at hpw
    have hpw_cons := List.pairwise_cons.mp hpw
    have hinv_head := hinv _ List.mem_cons_self
    have hinv_tail : ∀ t' ∈ cs, d < t'.2.1.card ∧ t'.2.1 ⊆ t'.2.2 ∧
        (∀ x ∈ t'.2.1, G.edist x t'.1 ≤ 1) ∧ (∀ x ∈ t'.2.2, G.edist x t'.1 ≤ 2) :=
      fun t' ht' => hinv t' (List.mem_cons_of_mem _ ht')
    dsimp only [attachToClusters]
    by_cases hany : (adj v).any (fun w => decide (w ∈ core)) = true
    · rw [ite_eq_left hany]
      obtain ⟨w, hw_adj, hw_core⟩ := List.any_eq_true.mp hany
      have hw_core' : w ∈ core := of_decide_eq_true hw_core
      have hvw : G.Adj v w := (hadj v w).mp hw_adj
      have hv_edist : G.edist v c ≤ 2 := by
        calc G.edist v c ≤ G.edist v w + G.edist w c := G.edist_triangle
          _ ≤ 1 + 1 := add_le_add (edist_le_one_of_adj hvw) (hinv_head.2.2.1 w hw_core')
          _ = 2 := by norm_num
      refine ⟨rfl, ?_, fun h => by simp at h, fun _ => ?_⟩
      · intro t' ht'
        rcases List.mem_cons.mp ht' with rfl | ht''
        · refine ⟨hinv_head.1, hinv_head.2.1.trans (Finset.subset_insert v cur),
            hinv_head.2.2.1, fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hv_edist
          · exact hinv_head.2.2.2 x hx'
        · exact hinv_tail t' ht''
      · refine ⟨?_, ?_, ?_⟩
        · simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun H hH => ?_, hpw_cons.2⟩
          obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hH
          exact Finset.disjoint_insert_left.mpr
            ⟨hnot_tail t' ht', hpw_cons.1 t'.2.2 (List.mem_map.mpr ⟨t', ht', rfl⟩)⟩
        · simp only [List.foldr_cons, Finset.insert_union]
        · intro S hvS hdisj t' ht'
          rcases List.mem_cons.mp ht' with rfl | ht''
          · exact Finset.disjoint_insert_right.mpr ⟨hvS, hdisj _ List.mem_cons_self⟩
          · exact hdisj t' (List.mem_cons_of_mem _ ht'')
    · rw [ite_eq_right hany]
      have hno_head : ∀ w ∈ core, ¬ G.Adj v w := by
        intro w hw hadj'
        apply hany
        exact List.any_eq_true.mpr ⟨w, (hadj v w).mpr hadj', decide_eq_true hw⟩
      have hrec := ih hnot_tail hpw_cons.2 hinv_tail
      refine ⟨by simpa using hrec.1, ?_, ?_, ?_⟩
      · intro t' ht'
        rcases List.mem_cons.mp ht' with rfl | ht''
        · exact hinv_head
        · exact hrec.2.1 t' ht''
      · intro hfalse
        have hf := hrec.2.2.1 hfalse
        refine ⟨by simp [hf.1], fun t' ht' w hw => ?_⟩
        rcases List.mem_cons.mp ht' with rfl | ht''
        · exact hno_head w hw
        · exact hf.2 t' ht'' w hw
      · intro htrue
        have ht := hrec.2.2.2 htrue
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun H hH => ?_, ht.1⟩
          obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hH
          exact ht.2.2 cur hnot_head
            (fun u hu => hpw_cons.1 u.2.2 (List.mem_map.mpr ⟨u, hu, rfl⟩)) t' ht'
        · simp only [List.foldr_cons, ht.2.1, Finset.union_insert]
        · intro S hvS hdisj t' ht'
          rcases List.mem_cons.mp ht' with rfl | ht''
          · exact hdisj _ List.mem_cons_self
          · exact ht.2.2 S hvS (fun u hu => hdisj u (List.mem_cons_of_mem _ hu)) t' ht''

private theorem phase2_invariants {n d : ℕ} (G : SimpleGraph (Fin n))
    (adj : Fin n → List (Fin n)) (hadj : ∀ u v, v ∈ adj u ↔ G.Adj u v)
    (U : Finset (Fin n)) :
    ∀ (l : List (Fin n))
      (st0 : Finset (Fin n) × List (Fin n × Finset (Fin n) × Finset (Fin n))),
      l.Nodup →
      (∀ v ∈ l, v ∉ st0.1 ∧ ∀ t ∈ st0.2, v ∉ t.2.2) →
      (∀ t ∈ st0.2, Disjoint st0.1 t.2.2) →
      (st0.2.map fun t => t.2.2).Pairwise Disjoint →
      (∀ t ∈ st0.2, d < t.2.1.card ∧ t.2.1 ⊆ t.2.2 ∧
        (∀ x ∈ t.2.1, G.edist x t.1 ≤ 1) ∧ (∀ x ∈ t.2.2, G.edist x t.1 ≤ 2)) →
      (st0.1 ∪ l.toFinset ∪ st0.2.foldr (fun t acc => t.2.2 ∪ acc) ∅ = Finset.univ) →
      (∀ u ∈ st0.1, u ∈ U ∧ ∀ t ∈ st0.2, ∀ w ∈ t.2.1, ¬ G.Adj u w) →
      (∀ v ∈ l, v ∈ U) →
      let st := l.foldl (phase2Step adj) st0
      (st.2.map fun t => t.2.1) = (st0.2.map fun t => t.2.1) ∧
      (∀ t ∈ st.2, Disjoint st.1 t.2.2) ∧
      (st.2.map fun t => t.2.2).Pairwise Disjoint ∧
      (∀ t ∈ st.2, d < t.2.1.card ∧ t.2.1 ⊆ t.2.2 ∧
        (∀ x ∈ t.2.1, G.edist x t.1 ≤ 1) ∧ (∀ x ∈ t.2.2, G.edist x t.1 ≤ 2)) ∧
      (st.1 ∪ st.2.foldr (fun t acc => t.2.2 ∪ acc) ∅ = Finset.univ) ∧
      (∀ u ∈ st.1, u ∈ U ∧ ∀ t ∈ st.2, ∀ w ∈ t.2.1, ¬ G.Adj u w) := by
  classical
  intro l
  induction l with
  | nil =>
    intro st0 _ _ hdisj hpw hinv hunion hR _
    exact ⟨rfl, hdisj, hpw, hinv, by simpa using hunion, hR⟩
  | cons v vs ih =>
    intro st0 hnodup hfresh hdisj hpw hinv hunion hR hlU
    simp only [List.foldl_cons]
    obtain ⟨hv_not_vs, hnodup_vs⟩ := List.nodup_cons.mp hnodup
    have hv_fresh := hfresh v List.mem_cons_self
    have hattach := attachToClusters_spec (d := d) G adj hadj v st0.2 hv_fresh.2 hpw hinv
    set res := attachToClusters adj v st0.2
    have hcore_mem : ∀ core, (∃ t ∈ res.2, t.2.1 = core) ↔ (∃ t ∈ st0.2, t.2.1 = core) := by
      intro core
      have heq := hattach.1
      constructor
      · intro ⟨t, ht, htc⟩
        have : core ∈ st0.2.map fun t => t.2.1 := heq ▸ List.mem_map.mpr ⟨t, ht, htc⟩
        exact List.mem_map.mp this
      · intro ⟨t, ht, htc⟩
        have : core ∈ res.2.map fun t => t.2.1 := heq.symm ▸ List.mem_map.mpr ⟨t, ht, htc⟩
        exact List.mem_map.mp this
    dsimp only [phase2Step]
    cases hres1 : res.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hfalse := hattach.2.2.1 hres1
      have hstep := ih (insert v st0.1, st0.2) hnodup_vs
        (fun x hx => ⟨fun hxins => by
            rcases Finset.mem_insert.mp hxins with rfl | hx'
            · exact hv_not_vs hx
            · exact (hfresh x (List.mem_cons_of_mem _ hx)).1 hx',
          (hfresh x (List.mem_cons_of_mem _ hx)).2⟩)
        (fun t ht => Finset.disjoint_insert_left.mpr ⟨hv_fresh.2 t ht, hdisj t ht⟩)
        hpw hinv
        (by
          simpa [List.toFinset_cons, Finset.insert_union, Finset.union_insert] using hunion)
        (fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact ⟨hlU u List.mem_cons_self, hfalse.2⟩
          · exact hR u hu')
        (fun x hx => hlU x (List.mem_cons_of_mem _ hx))
      exact hstep
    · simp only [↓reduceIte]
      have htrue := hattach.2.2.2 hres1
      have hstep := ih (st0.1, res.2) hnodup_vs
        (fun x hx => by
          refine ⟨(hfresh x (List.mem_cons_of_mem _ hx)).1, fun t ht hxt => ?_⟩
          have hx_in : x ∈ res.2.foldr (fun t acc => t.2.2 ∪ acc) ∅ := by
            have hmem : ∀ (l' : List (Fin n × Finset (Fin n) × Finset (Fin n))),
                t ∈ l' → x ∈ t.2.2 → x ∈ l'.foldr (fun t acc => t.2.2 ∪ acc) ∅ := by
              intro l'
              induction l' with
              | nil => intro h; simp at h
              | cons a as iha =>
                intro hl hxa
                simp only [List.foldr_cons, Finset.mem_union]
                rcases List.mem_cons.mp hl with rfl | hl'
                · exact Or.inl hxa
                · exact Or.inr (iha hl' hxa)
            exact hmem res.2 ht hxt
          rw [htrue.2.1, Finset.mem_insert] at hx_in
          rcases hx_in with rfl | hx_old
          · exact hv_not_vs hx
          · have : ∃ t0 ∈ st0.2, x ∈ t0.2.2 := by
              have hmem2 : ∀ (l' : List (Fin n × Finset (Fin n) × Finset (Fin n))),
                  x ∈ l'.foldr (fun t acc => t.2.2 ∪ acc) ∅ → ∃ t0 ∈ l', x ∈ t0.2.2 := by
                intro l'
                induction l' with
                | nil => intro h; simp at h
                | cons a as iha =>
                  intro h
                  simp only [List.foldr_cons, Finset.mem_union] at h
                  rcases h with ha | has
                  · exact ⟨a, List.mem_cons_self, ha⟩
                  · obtain ⟨t0, ht0, hx0⟩ := iha has
                    exact ⟨t0, List.mem_cons_of_mem _ ht0, hx0⟩
              exact hmem2 st0.2 hx_old
            obtain ⟨t0, ht0, hx0⟩ := this
            exact (hfresh x (List.mem_cons_of_mem _ hx)).2 t0 ht0 hx0)
        (htrue.2.2 st0.1 hv_fresh.1 hdisj)
        htrue.1
        hattach.2.1
        (by
          rw [htrue.2.1]
          simpa [List.toFinset_cons, Finset.union_insert, Finset.insert_union] using hunion)
        (fun u hu => ⟨(hR u hu).1, fun t ht w hw => by
          obtain ⟨t0, ht0, htc⟩ := (hcore_mem t.2.1).mp ⟨t, ht, rfl⟩
          exact (hR u hu).2 t0 ht0 w (htc.symm ▸ hw)⟩)
        (fun x hx => hlU x (List.mem_cons_of_mem _ hx))
      refine ⟨hstep.1.trans hattach.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1,
        hstep.2.2.2.2.2⟩

/-- Helper: membership in a `List.foldr (· ∪ ·) ∅` of finsets. -/
private theorem mem_foldr_union_iff {α : Type*} [DecidableEq α] (l : List (Finset α)) (x : α) :
    x ∈ l.foldr (fun s (acc : Finset α) => s ∪ acc) ∅ ↔ ∃ s ∈ l, x ∈ s := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

/-- Sum of cardinalities of pairwise-disjoint finsets in a list equals the cardinality of their
union. -/
theorem sum_card_of_pairwise_disjoint {α : Type*} [DecidableEq α] :
    ∀ (l : List (Finset α)), l.Pairwise Disjoint →
      (l.map Finset.card).sum = (l.foldr (fun s (acc : Finset α) => s ∪ acc) ∅).card
  | [], _ => by simp
  | a :: as, hpw => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    have hdisj : Disjoint a (as.foldr (fun s (acc : Finset α) => s ∪ acc) ∅) := by
      refine Finset.disjoint_left.mpr fun x hxa hxas => ?_
      obtain ⟨s, hs, hxs⟩ := (mem_foldr_union_iff as x).mp hxas
      exact Finset.disjoint_left.mp (hhead s hs) hxa hxs
    simp only [List.map_cons, List.sum_cons, List.foldr_cons,
      Finset.card_union_of_disjoint hdisj, sum_card_of_pairwise_disjoint as htail]

/-- Specification of `clusterDecompOnAdj` for any adjacency-list representation `adj` of a graph
`G` on `Fin n` (used both for `lem_decomp` and for subgraphs $E_{\le 2D}$ in Sections 3–4). -/
theorem clusterDecompOnAdj_spec {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : Fin n → List (Fin n)) (hadj : ∀ u v, v ∈ adj u ↔ G.Adj u v) :
    let res := clusterDecompOnAdj n d adj
    let R := res.1
    let clusters := res.2
    (∀ H ∈ clusters, d < H.card ∧ weakDiam G H ≤ 4) ∧
    (∀ u ∈ R, G.degree u < d) ∧
    (∀ H ∈ clusters, Disjoint R H) ∧
    clusters.Pairwise Disjoint ∧
    (R ∪ clusters.foldr (fun H acc => H ∪ acc) ∅ = Finset.univ) ∧
    clusters.length * (d + 1) ≤ n := by
  classical
  set st1 := (List.finRange n).foldl (phase1Step d adj) (Finset.univ, [])
  set init2 := st1.2.map fun cC => (cC.1, cC.2, cC.2)
  set st2 := (st1.1.toList).foldl (phase2Step adj) (∅, init2)
  have hp1 := phase1_invariants (d := d) G adj hadj (List.finRange n) (Finset.univ, [])
    (fun _ h => by simp at h) (fun _ h => by simp at h) List.Pairwise.nil (by simp)
  have hinit2_map : (init2.map fun t => t.2.2) = st1.2.map Prod.snd := by
    simp [init2, List.map_map, Function.comp_def]
  have hinit2_foldr : init2.foldr (fun t acc => t.2.2 ∪ acc) ∅ =
      st1.2.foldr (fun cC acc => cC.2 ∪ acc) ∅ := by
    dsimp only [init2]
    induction st1.2 with
    | nil => rfl
    | cons a as ih => simp [ih]
  have hp2 := phase2_invariants (d := d) G adj hadj st1.1 st1.1.toList (∅, init2)
    (Finset.nodup_toList _)
    (fun v hv => ⟨Finset.notMem_empty v, fun t ht => by
      obtain ⟨cC, hcC, rfl⟩ := List.mem_map.mp ht
      exact Finset.disjoint_left.mp (hp1.2.1 cC hcC) (Finset.mem_toList.mp hv)⟩)
    (fun _ _ => Finset.disjoint_empty_left _)
    (hinit2_map ▸ hp1.2.2.1)
    (fun t ht => by
      obtain ⟨cC, hcC, rfl⟩ := List.mem_map.mp ht
      have h := hp1.1 cC hcC
      exact ⟨h.1, Subset.rfl, h.2.2, fun x hx => (h.2.2 x hx).trans (by norm_num)⟩)
    (by
      rw [Finset.empty_union, Finset.toList_toFinset, hinit2_foldr]
      exact hp1.2.2.2.1)
    (fun _ h => by simp at h)
    (fun v hv => Finset.mem_toList.mp hv)
  have hfold_eq : (st2.2.map fun x => x.2.2).foldr (fun H acc => H ∪ acc) ∅ =
      st2.2.foldr (fun t acc => t.2.2 ∪ acc) ∅ := by
    induction st2.2 with
    | nil => rfl
    | cons a as ih => simp [ih]
  dsimp only [clusterDecompOnAdj]
  refine ⟨?_, ?_, ?_, hp2.2.2.1, ?_, ?_⟩
  · intro H hH
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hH
    have hinv := hp2.2.2.2.1 t ht
    refine ⟨lt_of_lt_of_le hinv.1 (Finset.card_le_card hinv.2.1), ?_⟩
    rw [weakDiam_le_iff]
    intro u hu v hv
    calc G.edist u v ≤ G.edist u t.1 + G.edist t.1 v := G.edist_triangle
      _ = G.edist u t.1 + G.edist v t.1 := by rw [SimpleGraph.edist_comm (u := t.1) (v := v)]
      _ ≤ 2 + 2 := add_le_add (hinv.2.2.2 u hu) (hinv.2.2.2 v hv)
      _ = 4 := by norm_num
  · intro u hu
    have hRu := hp2.2.2.2.2.2 u hu
    have hsub : G.neighborFinset u ⊆ st1.1.filter (fun w => w ∈ adj u) := by
      intro w hw
      have hadj' : G.Adj u w := (G.mem_neighborFinset u w).mp hw
      refine Finset.mem_filter.mpr ⟨?_, (hadj u w).mpr hadj'⟩
      have hw_univ : w ∈ st1.1 ∪ st1.2.foldr (fun cC acc => cC.2 ∪ acc) ∅ := by
        rw [hp1.2.2.2.1]; exact Finset.mem_univ w
      rcases Finset.mem_union.mp hw_univ with hw1 | hw2
      · exact hw1
      · exfalso
        have hex : ∃ cC ∈ st1.2, w ∈ cC.2 := by
          have hmem : ∀ (l' : List (Fin n × Finset (Fin n))),
              w ∈ l'.foldr (fun cC acc => cC.2 ∪ acc) ∅ → ∃ cC ∈ l', w ∈ cC.2 := by
            intro l'
            induction l' with
            | nil => intro h; simp at h
            | cons a as ih =>
              intro h
              simp only [List.foldr_cons, Finset.mem_union] at h
              rcases h with ha | has
              · exact ⟨a, List.mem_cons_self, ha⟩
              · obtain ⟨cC, hcC, hwC⟩ := ih has
                exact ⟨cC, List.mem_cons_of_mem _ hcC, hwC⟩
          exact hmem st1.2 hw2
        obtain ⟨cC, hcC, hwcC⟩ := hex
        have hcore_in : cC.2 ∈ st2.2.map fun t => t.2.1 := by
          rw [hp2.1]
          exact List.mem_map.mpr ⟨(cC.1, cC.2, cC.2),
            List.mem_map.mpr ⟨cC, hcC, rfl⟩, rfl⟩
        obtain ⟨t, ht, htc⟩ := List.mem_map.mp hcore_in
        exact hRu.2 t ht w (htc.symm ▸ hwcC) hadj'
    have hdeg_lt := hp1.2.2.2.2.2 u (List.mem_finRange u) hRu.1
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact lt_of_le_of_lt (Finset.card_le_card hsub) hdeg_lt
  · intro H hH
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hH
    exact hp2.2.1 t ht
  · rw [hfold_eq]
    exact hp2.2.2.2.2.1
  · have hsum := sum_card_of_pairwise_disjoint (st2.2.map fun x => x.2.2) hp2.2.2.1
    have hge : (st2.2.map fun x => x.2.2).length * (d + 1) ≤
        ((st2.2.map fun x => x.2.2).map Finset.card).sum := by
      have hball : ∀ H ∈ st2.2.map fun x => x.2.2, d + 1 ≤ H.card := by
        intro H hH
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hH
        have hinv := hp2.2.2.2.1 t ht
        exact Nat.succ_le_of_lt (lt_of_lt_of_le hinv.1 (Finset.card_le_card hinv.2.1))
      have hlen_le : ∀ (cs : List (Finset (Fin n))),
          (∀ H ∈ cs, d + 1 ≤ H.card) → cs.length * (d + 1) ≤ (cs.map Finset.card).sum := by
        intro cs
        induction cs with
        | nil => intro _; simp
        | cons a as ih =>
          intro hcs
          simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, one_mul]
          have ha := hcs a List.mem_cons_self
          have has := ih fun H hH => hcs H (List.mem_cons_of_mem _ hH)
          omega
      exact hlen_le _ hball
    have hle_n : ((st2.2.map fun (x : Fin n × Finset (Fin n) × Finset (Fin n)) => x.2.2).foldr
        (fun (H acc : Finset (Fin n)) => H ∪ acc) ∅).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    change (st2.2.map fun x => x.2.2).length * (d + 1) ≤ n
    omega

/-- **Lemma 2.6** (`lem:decomp`, `main.tex:355-374`):
for any threshold `d : ℕ` (in particular `1 ≤ d ≤ n`) and unweighted undirected graph `G` on
`Fin n`, `clusterDecompProg n d` runs in $O(n + m)$ time (`≤ 2 * n + 4 * |E| + 1`) and returns a
vertex partition `(R, clusters)` of `Fin n` such that:
1. every cluster `H ∈ clusters` satisfies `d < H.card` and `weakDiam G H ≤ 4`,
2. every remainder vertex `u ∈ R` satisfies `G.degree u < d`,
3. `clusters` are pairwise disjoint and disjoint from `R`, and `R ∪ ⋃ H ∈ clusters = Finset.univ`,
4. `clusters.length * (d + 1) ≤ n` (so `clusters.length ≤ n / (d + 1)`). -/
theorem lem_decomp {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    let res := (clusterDecompProg n d).eval (graphOracle G)
    let R := res.1
    let clusters := res.2
    (∀ H ∈ clusters, d < H.card ∧ weakDiam G H ≤ 4) ∧
    (∀ u ∈ R, G.degree u < d) ∧
    (∀ H ∈ clusters, Disjoint R H) ∧
    clusters.Pairwise Disjoint ∧
    (R ∪ clusters.foldr (fun H acc => H ∪ acc) ∅ = Finset.univ) ∧
    clusters.length * (d + 1) ≤ n ∧
    (clusterDecompProg n d).cost (graphOracle G) (graphWeight G) ≤
      2 * n + 4 * G.edgeFinset.card + 1 := by
  have heval : (clusterDecompProg n d).eval (graphOracle G) =
      clusterDecompOnAdj n d (fun u => (G.neighborFinset u).toList) := by
    simp only [clusterDecompProg, FreeM.eval_bind, FreeM.eval_pure, eval_readAllAdjLists]
  have hspec := clusterDecompOnAdj_spec (d := d) G (fun u => (G.neighborFinset u).toList)
    (fun u v => by simp [SimpleGraph.mem_neighborFinset])
  refine ⟨heval ▸ hspec.1, heval ▸ hspec.2.1, heval ▸ hspec.2.2.1, heval ▸ hspec.2.2.2.1,
    heval ▸ hspec.2.2.2.2.1, heval ▸ hspec.2.2.2.2.2, ?_⟩
  simp only [clusterDecompProg, FreeM.cost_bind, FreeM.cost_pure, cost_readAllAdjLists,
    eval_readAllAdjLists, cost_graphCharge, add_zero]
  have hm2 : ((List.finRange n).map fun u =>
      ((G.neighborFinset u).toList).length).sum = 2 * G.edgeFinset.card := by
    have h1 : ∀ u : Fin n, ((G.neighborFinset u).toList).length = G.degree u := fun u => by
      rw [Finset.length_toList, SimpleGraph.card_neighborFinset_eq_degree]
    simp_rw [h1]
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, ← Fin.sum_univ_def]
  rw [hm2]
  omega

/-! #### Splitting clusters into exact size-`d` blocks -/

/-- Split a nonempty list `xs` (with fallback element `x0`) into chunks of exact length `d`,
padding the last chunk (if short) with `x0`. -/
private def splitIntoBlocksAux {α : Type*} (d : ℕ) (x0 : α) : List α → List (Fin d → α)
  | [] => []
  | xs =>
    let chunk := xs.take d
    let blk : Fin d → α := fun j => chunk.getD j.val x0
    if d = 0 ∨ xs.length ≤ d then [blk]
    else blk :: splitIntoBlocksAux d x0 (xs.drop d)
termination_by xs => xs.length
decreasing_by
  simp_wf
  have : 0 < d ∧ d < xs.length := by omega
  omega

/-- Split a list of clusters (each nonempty) into blocks of exact size `d`, each mapping
`Fin d` into a single cluster. -/
noncomputable def clusterBlocks {n : ℕ} (d : ℕ) (clusters : List (Finset (Fin n))) :
    List (Fin d → Fin n) :=
  clusters.flatMap fun H =>
    match H.toList with
    | [] => []
    | x0 :: rest => splitIntoBlocksAux d x0 (x0 :: rest)

private theorem splitIntoBlocksAux_spec {α : Type*} {d : ℕ} (hd : 1 ≤ d) (x0 : α) :
    ∀ (m : ℕ) (xs : List α), xs.length ≤ m →
      (∀ f ∈ splitIntoBlocksAux d x0 xs, ∀ j : Fin d, f j ∈ xs ∨ f j = x0) ∧
      (∀ x ∈ xs, ∃ f ∈ splitIntoBlocksAux d x0 xs, ∃ j : Fin d, f j = x) ∧
      (splitIntoBlocksAux d x0 xs).length * d ≤ xs.length + (d - 1)
  | 0, xs, hm => by
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [splitIntoBlocksAux]
  | m + 1, xs, hm => by
    cases xs with
    | nil => simp [splitIntoBlocksAux]
    | cons y ys =>
      by_cases hle : (y :: ys).length ≤ d
      · have hcond : d = 0 ∨ (y :: ys).length ≤ d := Or.inr hle
        have heq : splitIntoBlocksAux d x0 (y :: ys) =
            [fun j : Fin d => ((y :: ys).take d).getD j.val x0] := by
          conv_lhs => unfold splitIntoBlocksAux
          simp only [ite_eq_left hcond]
        rw [heq]
        refine ⟨?_, ?_, ?_⟩
        · intro f hf j
          simp only [List.mem_singleton] at hf; subst hf
          dsimp only
          by_cases hj : j.val < ((y :: ys).take d).length
          · left
            have hmem : ((y :: ys).take d)[j.val] ∈ (y :: ys).take d := List.getElem_mem hj
            have hget : ((y :: ys).take d).getD j.val x0 = ((y :: ys).take d)[j.val] := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
            rw [hget]
            exact List.mem_of_mem_take hmem
          · right
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
        · intro x hx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          have hid : i < d := lt_of_lt_of_le hi hle
          refine ⟨_, List.mem_singleton_self _, ⟨i, hid⟩, ?_⟩
          have htake : (y :: ys).take d = y :: ys := List.take_of_length_le hle
          simp [htake, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        · simp only [List.length_cons, List.length_nil, zero_add, one_mul]
          omega
      · have hgt : d < (y :: ys).length := Nat.lt_of_not_le hle
        have hnot : ¬ (d = 0 ∨ (y :: ys).length ≤ d) := by omega
        have heq : splitIntoBlocksAux d x0 (y :: ys) =
            (fun j : Fin d => ((y :: ys).take d).getD j.val x0) ::
              splitIntoBlocksAux d x0 ((y :: ys).drop d) := by
          conv_lhs => unfold splitIntoBlocksAux
          simp only [ite_eq_right hnot]
        rw [heq]
        have hdrop_le : ((y :: ys).drop d).length ≤ m := by
          rw [List.length_drop]; omega
        have ih := splitIntoBlocksAux_spec hd x0 m ((y :: ys).drop d) hdrop_le
        refine ⟨?_, ?_, ?_⟩
        · intro f hf j
          rcases List.mem_cons.mp hf with rfl | hf'
          · dsimp only
            have hlen : ((y :: ys).take d).length = d := List.length_take_of_le hgt.le
            have hj : j.val < ((y :: ys).take d).length := by omega
            left
            have hget : ((y :: ys).take d).getD j.val x0 = ((y :: ys).take d)[j.val] := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
            rw [hget]
            exact List.mem_of_mem_take (List.getElem_mem hj)
          · rcases ih.1 f hf' j with hmem | he
            · exact Or.inl (List.mem_of_mem_drop hmem)
            · exact Or.inr he
        · intro x hx
          have happ : x ∈ (y :: ys).take d ++ (y :: ys).drop d := by
            simpa [List.take_append_drop] using hx
          rcases List.mem_append.mp happ with htk | hdr
          · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem htk
            have hlen : ((y :: ys).take d).length = d := List.length_take_of_le hgt.le
            refine ⟨_, List.mem_cons_self, ⟨i, by omega⟩, ?_⟩
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          · obtain ⟨f, hf, j, hfj⟩ := ih.2.1 x hdr
            exact ⟨f, List.mem_cons_of_mem _ hf, j, hfj⟩
        · rw [List.length_cons, Nat.add_mul, one_mul]
          have hdrop_len : ((y :: ys).drop d).length = (y :: ys).length - d := List.length_drop
          have hrec := ih.2.2
          omega

/-- Specification of `clusterBlocks`: given pairwise-disjoint clusters `H` each with `d < H.card`
and `weakDiam G H ≤ 4`, `clusterBlocks d clusters` produces at most `2 * n / d` blocks of exact
size `d`, each contained in some cluster (hence pairwise distance `≤ 4`), covering every vertex of
every cluster. -/
theorem clusterBlocks_spec {n d : ℕ} (G : SimpleGraph (Fin n)) (hd : 1 ≤ d)
    (clusters : List (Finset (Fin n)))
    (hclusters : ∀ H ∈ clusters, d < H.card ∧ weakDiam G H ≤ 4)
    (hpw : clusters.Pairwise Disjoint) :
    let blocks := clusterBlocks d clusters
    (∀ f ∈ blocks, ∃ H ∈ clusters, ∀ j : Fin d, f j ∈ H) ∧
    (∀ f ∈ blocks, ∀ a b : Fin d, G.edist (f a) (f b) ≤ 4) ∧
    (∀ H ∈ clusters, ∀ x ∈ H, ∃ f ∈ blocks, ∃ j : Fin d, f j = x) ∧
    blocks.length * d ≤ 2 * n := by
  classical
  have h1 : ∀ f ∈ clusterBlocks d clusters, ∃ H ∈ clusters, ∀ j : Fin d, f j ∈ H := by
    intro f hf
    obtain ⟨H, hH, hfH⟩ := List.mem_flatMap.mp hf
    refine ⟨H, hH, fun j => ?_⟩
    cases hlist : H.toList with
    | nil => rw [hlist] at hfH; simp at hfH
    | cons x0 rest =>
      rw [hlist] at hfH
      rcases (splitIntoBlocksAux_spec hd x0 (x0 :: rest).length (x0 :: rest) le_rfl).1 f hfH j
        with hm | rfl
      · exact Finset.mem_toList.mp (hlist ▸ hm)
      · exact Finset.mem_toList.mp (hlist ▸ List.mem_cons_self)
  have h2 : ∀ f ∈ clusterBlocks d clusters, ∀ a b : Fin d, G.edist (f a) (f b) ≤ 4 := by
    intro f hf a b
    obtain ⟨H, hH, hfH⟩ := h1 f hf
    exact weakDiam_le_iff.mp (hclusters H hH).2 (f a) (hfH a) (f b) (hfH b)
  have h3 : ∀ H ∈ clusters, ∀ x ∈ H, ∃ f ∈ clusterBlocks d clusters, ∃ j : Fin d, f j = x := by
    intro H hH x hx
    have hx_list : x ∈ H.toList := Finset.mem_toList.mpr hx
    cases hlist : H.toList with
    | nil => rw [hlist] at hx_list; simp at hx_list
    | cons x0 rest =>
      rw [hlist] at hx_list
      obtain ⟨f, hf, j, hfj⟩ :=
        (splitIntoBlocksAux_spec hd x0 (x0 :: rest).length (x0 :: rest) le_rfl).2.1 x hx_list
      exact ⟨f, List.mem_flatMap.mpr ⟨H, hH, by rw [hlist]; exact hf⟩, j, hfj⟩
  have h4 : (clusterBlocks d clusters).length * d ≤ 2 * (clusters.map Finset.card).sum := by
    have hbound : ∀ (cs : List (Finset (Fin n))),
        (∀ H ∈ cs, d < H.card) →
        (clusterBlocks d cs).length * d ≤ 2 * (cs.map Finset.card).sum := by
      intro cs
      induction cs with
      | nil => intro _; simp [clusterBlocks]
      | cons H Hs ih =>
        intro hcs
        have hH := hcs H List.mem_cons_self
        have hHs := ih fun H' hH' => hcs H' (List.mem_cons_of_mem _ hH')
        simp only [clusterBlocks, List.flatMap_cons, List.length_append, Nat.add_mul,
          List.map_cons, List.sum_cons, Nat.mul_add]
        have hhead : (match H.toList with
            | [] => []
            | x0 :: rest => splitIntoBlocksAux d x0 (x0 :: rest)).length * d ≤ 2 * H.card := by
          cases hlist : H.toList with
          | nil => simp
          | cons x0 rest =>
            have hspec :=
              (splitIntoBlocksAux_spec hd x0 (x0 :: rest).length (x0 :: rest) le_rfl).2.2
            have hlen : (x0 :: rest).length = H.card := by rw [← hlist, Finset.length_toList]
            dsimp only
            omega
        exact Nat.add_le_add hhead hHs
    exact hbound clusters fun H hH => (hclusters H hH).1
  have hsum : (clusters.map Finset.card).sum ≤ n := by
    rw [sum_card_of_pairwise_disjoint clusters hpw]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  exact ⟨h1, h2, h3, by omega⟩

end ClusterDecomp

end Papers.arxiv_2511_04775
