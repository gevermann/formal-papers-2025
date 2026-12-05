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
public import Papers.arxiv_2511_04775.GraphTools
public import Papers.arxiv_2511_04775.SparseAPSP
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Building Blocks for $+2$ and $+2k$ Approximate APSP (Lemma 3.3 & Dyadic Combination)

Common low-degree subgraph construction, integer-sentinel encoding for disconnected graphs,
remainder-extension (**Lemma 3.3**, `lem:extendtoall`, `main.tex:466-495`), dyadic degree-scale
combination, and polylogarithmic-to-polynomial absorption helpers used by the warm-up $+2$-APSP,
improved randomized $+2$-APSP, and $+2k$-APSP algorithms of `arXiv:2511.04775`.

## Main definitions

* `Papers.arxiv_2511_04775.lowDegGraph`, `lowDegAdjProg`: subgraph $E_{\le M}$ of edges incident
  to at least one vertex of degree at most `M` and its operational adjacency-list builder.
* `Papers.arxiv_2511_04775.edistToInt`, `intToEdist`: `3 * n` sentinel encoding between `ℕ∞`
  distances in an `n`-vertex graph and integers in `[0, 3 * n]`, preserving bounded differences
  across disconnected components.
* `Papers.arxiv_2511_04775.extendToAllOnAdjProg`, `extendToAllProg`: auxiliary-graph Dijkstra
  extension programs for Lemma 3.3 (`lem:extendtoall`).
* `Papers.arxiv_2511_04775.dyadicCombineProg`: combines `corSparseProg n k 2` with scale
  programs at powers of two $D = 2^1, \dots, 2^{\lfloor \log_2 n \rfloor}$.

## Main results

* `Papers.arxiv_2511_04775.lowDegAdjProg_spec`: correctness and $O(n (M + 1))$ cost of
  `lowDegAdjProg`.
* `Papers.arxiv_2511_04775.edistToInt_abs_sub_le`, `hittingSet_min_edistToInt_spec`: bounded
  differences and $+2$-approximation via hitting sets under `edistToInt`/`intToEdist`.
* `Papers.arxiv_2511_04775.lem_extendtoall_on_adj`, `lem_extendtoall`: **Lemma 3.3**
  (`lem:extendtoall`, `main.tex:466-495`).
* `Papers.arxiv_2511_04775.dyadicCombineProg_spec`: correctness and cost of dyadic combination.
* `Papers.arxiv_2511_04775.exists_polylog_le_rpow`: absorbs any polylogarithmic factor into
  $C \cdot n^\varepsilon$.
-/

public section

namespace Papers.arxiv_2511_04775

open Cslib Cslib.Algorithms.Dijkstra Finset

/-! ### Low-degree subgraph, adjacency-list builder, and BFS helpers -/

section LowDegSubgraphAPI

/-- Explicit subgraph $E_{\le M}$ keeping all edges incident to at least one vertex of `G`-degree
at most `M`. -/
@[expose] def lowDegGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (M : ℕ) :
    SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ (G.degree u ≤ M ∨ G.degree v ≤ M)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

instance instDecidableRelLowDegGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (M : ℕ) : DecidableRel (lowDegGraph G M).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ (G.degree u ≤ M ∨ G.degree v ≤ M)))

/-- On `Fin n`, `lowDegGraph G (min M n)` equals `lowDegGraph G M`. -/
theorem lowDegGraph_eq_min {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (M : ℕ) :
    lowDegGraph G (min M n) = lowDegGraph G M := by
  ext u v
  have hu : G.degree u < n := by simpa using G.degree_lt_card_verts u
  have hv : G.degree v < n := by simpa using G.degree_lt_card_verts v
  simp only [lowDegGraph]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- `G.edist` is at most `(lowDegGraph G M).edist`. -/
theorem edist_le_lowDegGraph_edist {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (M : ℕ) (u v : Fin n) : G.edist u v ≤ (lowDegGraph G M).edist u v :=
  SimpleGraph.edist_anti fun _ _ h => h.1

/-- Every vertex of degree `≤ M` retains its exact degree in `lowDegGraph G M`. -/
theorem lowDegGraph_degree_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {M : ℕ} {u : Fin n} (hu : G.degree u ≤ M) :
    (lowDegGraph G M).degree u = G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext v
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  exact ⟨fun h => h.1, fun h => ⟨h, Or.inl hu⟩⟩

/-- `lowDegGraph G M` has at most `n * M` edges. -/
theorem lowDegGraph_edgeCard_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (M : ℕ) :
    (lowDegGraph G M).edgeFinset.card ≤ n * M := by
  classical
  let H := lowDegGraph G M
  let T : Finset (Σ _ : Fin n, Fin n) :=
    Finset.univ.sigma fun u : Fin n => if G.degree u ≤ M then G.neighborFinset u else ∅
  have hcardT : T.card ≤ n * M := by
    rw [Finset.card_sigma]
    calc ∑ u : Fin n, (if G.degree u ≤ M then G.neighborFinset u else ∅).card
        ≤ ∑ _u : Fin n, M := Finset.sum_le_sum fun u _ => by
          split_ifs with h
          · rw [SimpleGraph.card_neighborFinset_eq_degree]; exact h
          · simp
      _ = n * M := by simp [Finset.sum_const, Fintype.card_fin]
  have hsurj : H.edgeFinset ⊆ T.image fun p => s(p.1, p.2) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨huv, hdu | hdv⟩
      · exact Finset.mem_image.mpr ⟨⟨u, v⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, by rw [ite_eq_left hdu]; exact (G.mem_neighborFinset u v).mpr huv⟩,
          rfl⟩
      · exact Finset.mem_image.mpr ⟨⟨v, u⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, by
            rw [ite_eq_left hdv]; exact (G.mem_neighborFinset v u).mpr huv.symm⟩,
          Sym2.eq_swap⟩
  exact (Finset.card_le_card hsurj).trans (Finset.card_image_le.trans hcardT)

/-- In `lowDegGraph G (2 * D)`, `distAtLeastDeg` is at most `distDegRange G D`. -/
theorem lowDegGraph_distAtLeastDeg_le_distDegRange {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (D : ℕ) (u v : Fin n) :
    distAtLeastDeg (lowDegGraph G (2 * D)) D u v ≤ distDegRange G D u v := by
  refine le_iInf fun p => le_iInf fun ⟨hlo, hhi⟩ => ?_
  have hlift : ∀ {a b : Fin n} (q : G.Walk a b), (∀ x ∈ q.support, G.degree x ≤ 2 * D) →
      ∃ r : (lowDegGraph G (2 * D)).Walk a b, r.length = q.length ∧ r.support = q.support := by
    intro a b q hq
    induction q with
    | nil => exact ⟨.nil, rfl, rfl⟩
    | cons hadj q' ih =>
      rename_i u' _ _
      have ha : G.degree u' ≤ 2 * D := hq u' (by simp)
      obtain ⟨r', hrl, hrs⟩ := ih fun x hx => hq x (by simp [hx])
      have hadjH : (lowDegGraph G (2 * D)).Adj u' _ := ⟨hadj, Or.inl ha⟩
      exact ⟨.cons hadjH r',
        by rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, hrl],
        by simp [hrs]⟩
  obtain ⟨r, hrl, hrs⟩ := hlift p ((walkMaxDeg_le_iff p).mp hhi)
  have hrlo : D ≤ walkMaxDeg (lowDegGraph G (2 * D)) r := by
    rw [le_walkMaxDeg_iff] at hlo ⊢
    obtain ⟨x, hx, hdx⟩ := hlo
    refine ⟨x, hrs.symm ▸ hx, ?_⟩
    rw [lowDegGraph_degree_eq G ((walkMaxDeg_le_iff p).mp hhi x hx)]
    exact hdx
  exact (distAtLeastDeg_le_of_walk r hrlo).trans_eq (by rw [hrl])

/-- Build a duplicate-free adjacency representation of `lowDegGraph G M` by querying all degrees
and querying adjacency lists ONLY for vertices of degree `≤ min M n`. -/
noncomputable def lowDegAdjProg (n M : ℕ) : GraphProg n (Fin n → List (Fin n)) := do
  let M' := min M n
  let deg ← readAllDegrees n
  let lowAdj ← runAllFin fun u =>
    if deg u ≤ M' then FreeM.lift (.adjList u) else pure []
  GraphProg.charge (4 * n * (M' + 1) + 1)
  pure fun u =>
    ((lowAdj u) ++ (List.finRange n).filter (fun v => decide (u ∈ lowAdj v))).dedup

/-- Specification of `lowDegAdjProg`: produces a duplicate-free adjacency list for
`lowDegGraph G M` with cost `≤ n + 5 * n * (min M n + 1) + 1`. -/
theorem lowDegAdjProg_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (M : ℕ) :
    let adj := (lowDegAdjProg n M).eval (graphOracle G)
    (∀ u : Fin n, (adj u).Nodup) ∧
    (∀ u v : Fin n, v ∈ adj u ↔ (lowDegGraph G M).Adj u v) ∧
    (lowDegAdjProg n M).cost (graphOracle G) (graphWeight G) ≤
      n + 5 * n * (min M n + 1) + 1 := by
  classical
  set M' := min M n
  set lowAdj : Fin n → List (Fin n) := fun u =>
    if G.degree u ≤ M' then (G.neighborFinset u).toList else []
  have hlow_eval : (runAllFin fun u =>
      if G.degree u ≤ M' then FreeM.lift (GraphOp.adjList u) else pure []).eval
        (graphOracle G) = lowAdj := by
    rw [eval_runAllFin]
    funext u
    dsimp only [lowAdj]
    split_ifs <;> simp [FreeM.eval_lift, graphOracle_adjList]
  have hlow_cost : (runAllFin fun u =>
      if G.degree u ≤ M' then FreeM.lift (GraphOp.adjList u) else pure []).cost
        (graphOracle G) (graphWeight G) ≤ n * (M' + 1) := by
    rw [cost_runAllFin]
    calc ∑ u : Fin n, (if G.degree u ≤ M' then FreeM.lift (GraphOp.adjList u) else pure []).cost
            (graphOracle G) (graphWeight G)
        ≤ ∑ _u : Fin n, (M' + 1) := Finset.sum_le_sum fun u _ => by
          split_ifs with h
          · simp [FreeM.cost_lift, graphWeight_adjList]; omega
          · simp
      _ = n * (M' + 1) := by simp [Finset.sum_const, Fintype.card_fin]
  have hev : (lowDegAdjProg n M).eval (graphOracle G) = fun u =>
      ((lowAdj u) ++ (List.finRange n).filter (fun v => decide (u ∈ lowAdj v))).dedup := by
    simp only [lowDegAdjProg, FreeM.eval_bind, FreeM.eval_pure, eval_readAllDegrees]
    change (fun u => ((runAllFin fun u => if G.degree u ≤ M' then FreeM.lift (GraphOp.adjList u)
        else pure []).eval (graphOracle G) u ++
        (List.finRange n).filter (fun v => decide (u ∈ (runAllFin fun u =>
          if G.degree u ≤ M' then FreeM.lift (GraphOp.adjList u)
          else pure []).eval (graphOracle G) v))).dedup) = _
    rw [hlow_eval]
  refine ⟨?_, ?_, ?_⟩
  · intro u
    rw [hev]
    exact List.nodup_dedup _
  · intro u v
    rw [hev, ← lowDegGraph_eq_min G M]
    simp only [List.mem_dedup, List.mem_append, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, lowAdj, lowDegGraph]
    constructor
    · rintro (h1 | h2)
      · split_ifs at h1 with hdu
        · exact ⟨(G.mem_neighborFinset u v).mp (Finset.mem_toList.mp h1), Or.inl hdu⟩
        · simp at h1
      · split_ifs at h2 with hdv
        · exact ⟨((G.mem_neighborFinset v u).mp (Finset.mem_toList.mp h2)).symm, Or.inr hdv⟩
        · simp at h2
    · rintro ⟨huv, hdu | hdv⟩
      · left
        rw [ite_eq_left hdu]
        exact Finset.mem_toList.mpr ((G.mem_neighborFinset u v).mpr huv)
      · right
        rw [ite_eq_left hdv]
        exact Finset.mem_toList.mpr ((G.mem_neighborFinset v u).mpr huv.symm)
  · simp only [lowDegAdjProg, FreeM.cost_bind, FreeM.cost_pure, cost_readAllDegrees,
      eval_readAllDegrees, cost_graphCharge, add_zero]
    change n + ((runAllFin fun u => if G.degree u ≤ M' then FreeM.lift (GraphOp.adjList u)
        else pure []).cost (graphOracle G) (graphWeight G) + (4 * n * (M' + 1) + 1)) ≤
      n + 5 * n * (M' + 1) + 1
    have hring : n * (M' + 1) + 4 * n * (M' + 1) = 5 * n * (M' + 1) := by ring
    omega

/-- Length of a duplicate-free adjacency list equals the vertex degree in `H`. -/
theorem adj_length_eq_degree {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (adj : Fin n → List (Fin n)) (hnodup : ∀ u, (adj u).Nodup)
    (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v) (u : Fin n) :
    (adj u).length = H.degree u := by
  rw [← (adj u).toFinset_card_of_nodup (hnodup u), ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp [hadj, SimpleGraph.mem_neighborFinset]

/-- Number of directed unit edges in `fullGraphEdges n adj` equals `2 * H.edgeFinset.card`. -/
theorem fullGraphEdges_length_eq {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (adj : Fin n → List (Fin n)) (hnodup : ∀ u, (adj u).Nodup)
    (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v) :
    (fullGraphEdges n adj).length = 2 * H.edgeFinset.card :=
  fullGraphEdges_length_of_adj H adj hnodup hadj

/-- Membership in `fullGraphEdges n adj` characterizes unit edges of `H`. -/
theorem mem_fullGraphEdges_adj_iff {n : ℕ} (H : SimpleGraph (Fin n))
    (adj : Fin n → List (Fin n)) (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v)
    (a b : Fin n) (w : ℕ) :
    (a, b, w) ∈ fullGraphEdges n adj ↔ w = 1 ∧ H.Adj a b :=
  mem_fullGraphEdges_of_adj H adj hadj a b w

/-- Dijkstra on `fullGraphEdges n adj` computes exact unweighted shortest-path distances in `H`. -/
theorem dijkstra_fullGraphEdges_adj_eq_edist {n : ℕ} (H : SimpleGraph (Fin n))
    (adj : Fin n → List (Fin n)) (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v) (src u : Fin n) :
    (dijkstraInstanceOfEdges n src (fullGraphEdges n adj)).dist src u = H.edist src u := by
  apply le_antisymm
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    exact dijkstraInstanceOfEdges_dist_le_of_walk src _ H
      (fun a b hab => (mem_fullGraphEdges_adj_iff H adj hadj a b 1).mpr ⟨rfl, hab⟩) p
  · refine edist_le_dijkstraInstanceOfEdges_dist H src _ (fun e he => ?_) src u
    rcases e with ⟨a, b, w⟩
    obtain ⟨rfl, hab⟩ := (mem_fullGraphEdges_adj_iff H adj hadj a b w).mp he
    exact edist_le_one_of_adj hab

end LowDegSubgraphAPI

/-! ### Walk splitting, finite-distance bound, and `3 * n` sentinel encoding -/

section SentinelEncoding

/-- Split a walk at any vertex `x ∈ p.support`. -/
theorem walk_split_at {V : Type*} (H : SimpleGraph V) :
    ∀ {u v : V} (p : H.Walk u v) {x : V}, x ∈ p.support →
      ∃ (p₁ : H.Walk u x) (p₂ : H.Walk x v), p₁.append p₂ = p
  | u, _, .nil, x, hx => by
    have hxu : x = u := by simpa using hx
    subst hxu; exact ⟨.nil, .nil, rfl⟩
  | _, _, .cons hadj q, x, hx => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · exact ⟨.nil, .cons hadj q, rfl⟩
    · obtain ⟨q₁, q₂, happ⟩ := walk_split_at H q hxq
      exact ⟨.cons hadj q₁, q₂, by simp [happ]⟩

private theorem exists_nodup_suffix {V : Type*} (H : SimpleGraph V) :
    ∀ {u v : V} (p : H.Walk u v), p.support.Nodup → ∀ {x : V}, x ∈ p.support →
      ∃ q : H.Walk x v, q.support.Nodup ∧ q.length ≤ p.length ∧ ∀ y ∈ q.support, y ∈ p.support
  | u, _, .nil, hnd, x, hx => by
    have hxu : x = u := by simpa using hx
    subst hxu; exact ⟨.nil, hnd, le_rfl, fun _ h => h⟩
  | u, _, .cons hadj r, hnd, x, hx => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxr
    · exact ⟨.cons hadj r, hnd, le_rfl, fun _ h => h⟩
    · have hndr : r.support.Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
      obtain ⟨q, hqnd, hql, hqs⟩ := exists_nodup_suffix H r hndr hxr
      exact ⟨q, hqnd, by simp only [SimpleGraph.Walk.length_cons]; omega,
        fun y hy => by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
          exact Or.inr (hqs y hy)⟩

private theorem exists_nodup_walk {V : Type*} (H : SimpleGraph V) :
    ∀ {u v : V} (p : H.Walk u v), ∃ q : H.Walk u v, q.support.Nodup ∧ q.length ≤ p.length
  | _, _, .nil => ⟨.nil, by simp, le_rfl⟩
  | u, _, .cons hadj r => by
    classical
    obtain ⟨q, hnd, hql⟩ := exists_nodup_walk H r
    by_cases hu : u ∈ q.support
    · obtain ⟨q', hnd', hq'l, _⟩ := exists_nodup_suffix H q hnd hu
      exact ⟨q', hnd', by simp only [SimpleGraph.Walk.length_cons]; omega⟩
    · refine ⟨.cons hadj q, ?_, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
      simpa [SimpleGraph.Walk.support_cons, List.nodup_cons] using ⟨hu, hnd⟩

/-- Any finite graph distance on `Fin n` is strictly less than `n` (`(H.edist u v).toNat < n`). -/
theorem edist_toNat_lt_of_ne_top {n : ℕ} (H : SimpleGraph (Fin n)) {u v : Fin n}
    (h : H.edist u v ≠ ⊤) : (H.edist u v).toNat < n := by
  classical
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top H h
  obtain ⟨q, hnd, hql⟩ := exists_nodup_walk H p
  have hle : H.edist u v ≤ q.length := H.edist_le q
  have hsup : q.support.length = q.length + 1 := SimpleGraph.Walk.length_support q
  have hcard : q.support.length ≤ n := by
    rw [← q.support.toFinset_card_of_nodup hnd]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hto : (H.edist u v).toNat ≤ q.length := by
    have : ((H.edist u v).toNat : ℕ∞) ≤ (q.length : ℕ∞) := by
      rwa [ENat.natCast_toNat h]
    exact_mod_cast this
  omega

/-- Encode an `ℕ∞` distance on an `n`-vertex graph into `ℤ`, mapping `⊤` to the sentinel `3 * n`.
Values lie in `[0, 3 * n]`, and finite distances are `< n`. -/
@[expose] def edistToInt (n : ℕ) (x : ℕ∞) : ℤ :=
  if x = ⊤ then 3 * (n : ℤ) else (x.toNat : ℤ)

/-- Decode an integer distance estimate back to `ℕ∞`, mapping values `≥ 3 * n` to `⊤`. -/
@[expose] def intToEdist (n : ℕ) (z : ℤ) : ℕ∞ :=
  if z < 3 * (n : ℤ) then (z.toNat : ℕ∞) else ⊤

theorem edistToInt_nonneg (n : ℕ) (x : ℕ∞) : 0 ≤ edistToInt n x := by
  unfold edistToInt
  split_ifs <;> omega

theorem abs_edistToInt_le {n : ℕ} (H : SimpleGraph (Fin n)) (u v : Fin n) :
    |edistToInt n (H.edist u v)| ≤ 3 * (n : ℤ) := by
  unfold edistToInt
  split_ifs with h
  · rw [abs_of_nonneg (by omega)]
  · have hlt := edist_toNat_lt_of_ne_top H h
    rw [abs_of_nonneg (by omega)]
    omega

/-- Bounded-difference property of `edistToInt` across vertices at distance `≤ L`: holds uniformly
for both connected and disconnected graphs. -/
theorem edistToInt_abs_sub_le {n L : ℕ} (H : SimpleGraph (Fin n)) (s v v' : Fin n)
    (hvv : H.edist v v' ≤ L) :
    |edistToInt n (H.edist s v) - edistToInt n (H.edist s v')| ≤ L := by
  have hiff : H.edist s v = ⊤ ↔ H.edist s v' = ⊤ := by
    constructor
    · intro htop
      by_contra hne
      have htri : H.edist s v ≤ H.edist s v' + H.edist v' v := H.edist_triangle
      rw [SimpleGraph.edist_comm (u := v') (v := v)] at htri
      have hfin : H.edist s v' + H.edist v v' < ⊤ :=
        WithTop.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne,
          lt_of_le_of_lt hvv (WithTop.coe_lt_top L)⟩
      exact (lt_of_le_of_lt htri hfin).ne htop
    · intro htop
      by_contra hne
      have htri : H.edist s v' ≤ H.edist s v + H.edist v v' := H.edist_triangle
      have hfin : H.edist s v + H.edist v v' < ⊤ :=
        WithTop.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne,
          lt_of_le_of_lt hvv (WithTop.coe_lt_top L)⟩
      exact (lt_of_le_of_lt htri hfin).ne htop
  unfold edistToInt
  by_cases hv : H.edist s v = ⊤
  · have hv' : H.edist s v' = ⊤ := hiff.mp hv
    simp [hv, hv']
  · have hv' : H.edist s v' ≠ ⊤ := fun h => hv (hiff.mpr h)
    simp only [ite_eq_right hv, ite_eq_right hv']
    have h1 : (H.edist s v).toNat ≤ (H.edist s v').toNat + L := by
      have htri : H.edist s v ≤ H.edist s v' + L := by
        calc H.edist s v ≤ H.edist s v' + H.edist v' v := H.edist_triangle
          _ = H.edist s v' + H.edist v v' := by rw [SimpleGraph.edist_comm (u := v') (v := v)]
          _ ≤ H.edist s v' + L := add_le_add le_rfl hvv
      have hcast : ((H.edist s v).toNat : ℕ∞) ≤ (((H.edist s v').toNat + L : ℕ) : ℕ∞) := by
        rw [ENat.natCast_toNat hv, Nat.cast_add, ENat.natCast_toNat hv']
        exact htri
      exact_mod_cast hcast
    have h2 : (H.edist s v').toNat ≤ (H.edist s v).toNat + L := by
      have htri : H.edist s v' ≤ H.edist s v + L :=
        H.edist_triangle.trans (add_le_add le_rfl hvv)
      have hcast : ((H.edist s v').toNat : ℕ∞) ≤ (((H.edist s v).toNat + L : ℕ) : ℕ∞) := by
        rw [ENat.natCast_toNat hv', Nat.cast_add, ENat.natCast_toNat hv]
        exact htri
      exact_mod_cast hcast
    rw [abs_le]
    omega

/-- Decoded triangle-inequality lower bound: `H.edist u v ≤ intToEdist n (d(u,s) + d(s,v))`. -/
theorem edist_le_intToEdist_add {n : ℕ} (H : SimpleGraph (Fin n)) (u s v : Fin n) :
    H.edist u v ≤ intToEdist n (edistToInt n (H.edist u s) + edistToInt n (H.edist s v)) := by
  unfold intToEdist edistToInt
  by_cases hus : H.edist u s = ⊤
  · simp only [hus, ite_true]
    have hge : ¬ 3 * (n : ℤ) + (if H.edist s v = ⊤ then 3 * (n : ℤ) else ↑(H.edist s v).toNat) <
        3 * (n : ℤ) := by
      split_ifs <;> omega
    rw [ite_eq_right hge]
    exact le_top
  · by_cases hsv : H.edist s v = ⊤
    · simp only [hsv, ite_true, ite_eq_right hus]
      have hge : ¬ ((H.edist u s).toNat : ℤ) + 3 * (n : ℤ) < 3 * (n : ℤ) := by omega
      rw [ite_eq_right hge]
      exact le_top
    · simp only [ite_eq_right hus, ite_eq_right hsv]
      have h1 := edist_toNat_lt_of_ne_top H hus
      have h2 := edist_toNat_lt_of_ne_top H hsv
      have hlt : ((H.edist u s).toNat : ℤ) + ((H.edist s v).toNat : ℤ) < 3 * (n : ℤ) := by omega
      rw [ite_eq_left hlt]
      have hnat : (((H.edist u s).toNat : ℤ) + ((H.edist s v).toNat : ℤ)).toNat =
          (H.edist u s).toNat + (H.edist s v).toNat := by omega
      rw [hnat, Nat.cast_add, ENat.natCast_toNat hus, ENat.natCast_toNat hsv]
      exact H.edist_triangle

/-- Monotonicity of `intToEdist`. -/
theorem intToEdist_mono {n : ℕ} {a b : ℤ} (h : a ≤ b) : intToEdist n a ≤ intToEdist n b := by
  unfold intToEdist
  split_ifs with ha hb
  · exact Nat.cast_le.mpr (by omega)
  · exact le_top
  · omega
  · exact le_rfl

/-- Hitting-set $+2$-approximation via `edistToInt` / `intToEdist` (`eqn:temp-plustwo`,
`main.tex:445-447`): for any hitting set `S` enumerated by `f : Fin s → Fin n`,
`min_{k} (edistToInt n (H.edist u (f k)) + edistToInt n (H.edist (f k) v))` decodes to an
estimate in `[H.edist u v, distAtLeastDeg H D u v + 2]`. -/
theorem hittingSet_min_edistToInt_spec {n D s : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (S : Finset (Fin n)) (hS : IsHittingSet H D S)
    (hs : 1 ≤ s) (f : Fin s → Fin n) (hf : ∀ x ∈ S, ∃ k : Fin s, f k = x)
    (u v : Fin n) :
    have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
    let c := Finset.univ.inf' Finset.univ_nonempty fun k : Fin s =>
      edistToInt n (H.edist u (f k)) + edistToInt n (H.edist (f k) v)
    H.edist u v ≤ intToEdist n c ∧ intToEdist n c ≤ distAtLeastDeg H D u v + 2 := by
  dsimp only
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  set c := Finset.univ.inf' Finset.univ_nonempty fun k : Fin s =>
    edistToInt n (H.edist u (f k)) + edistToInt n (H.edist (f k) v)
  constructor
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k : Fin s => edistToInt n (H.edist u (f k)) + edistToInt n (H.edist (f k) v))
    have hc : c = edistToInt n (H.edist u (f k)) + edistToInt n (H.edist (f k) v) := hk
    rw [hc]
    exact edist_le_intToEdist_add H u (f k) v
  · by_cases htop : distAtLeastDeg H D u v = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨p, hpD, hplen⟩ := exists_walk_of_distAtLeastDeg_ne_top htop
      obtain ⟨x, hx, hdx⟩ := (le_walkMaxDeg_iff p).mp hpD
      obtain ⟨s0, hs0S, hxs0⟩ := hS x hdx
      obtain ⟨k, hfk⟩ := hf s0 hs0S
      obtain ⟨p₁, p₂, happ⟩ := walk_split_at H p hx
      have hlen_sum : p₁.length + p₂.length = p.length := by
        rw [← SimpleGraph.Walk.length_append, happ]
      have hus : H.edist u s0 ≤ p₁.length + 1 := by
        calc H.edist u s0 ≤ H.edist u x + H.edist x s0 := H.edist_triangle
          _ ≤ p₁.length + 1 := add_le_add (H.edist_le p₁) (edist_le_one_of_adj hxs0)
      have hsv : H.edist s0 v ≤ p₂.length + 1 := by
        calc H.edist s0 v ≤ H.edist s0 x + H.edist x v := H.edist_triangle
          _ ≤ 1 + p₂.length := add_le_add (edist_le_one_of_adj hxs0.symm) (H.edist_le p₂)
          _ = p₂.length + 1 := add_comm _ _
      have hus_ne : H.edist u s0 ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp) hus
      have hsv_ne : H.edist s0 v ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp) hsv
      have h1_lt := edist_toNat_lt_of_ne_top H hus_ne
      have h2_lt := edist_toNat_lt_of_ne_top H hsv_ne
      have hc_le : c ≤ edistToInt n (H.edist u s0) + edistToInt n (H.edist s0 v) := by
        have h := Finset.inf'_le (f := fun k : Fin s =>
          edistToInt n (H.edist u (f k)) + edistToInt n (H.edist (f k) v)) (Finset.mem_univ k)
        rwa [hfk] at h
      have hint_le : intToEdist n c ≤
          intToEdist n (edistToInt n (H.edist u s0) + edistToInt n (H.edist s0 v)) :=
        intToEdist_mono hc_le
      have hdec : intToEdist n (edistToInt n (H.edist u s0) + edistToInt n (H.edist s0 v)) =
          H.edist u s0 + H.edist s0 v := by
        unfold intToEdist edistToInt
        simp only [ite_eq_right hus_ne, ite_eq_right hsv_ne]
        have hlt : ((H.edist u s0).toNat : ℤ) + ((H.edist s0 v).toNat : ℤ) < 3 * (n : ℤ) := by
          omega
        rw [ite_eq_left hlt]
        have hnat : (((H.edist u s0).toNat : ℤ) + ((H.edist s0 v).toNat : ℤ)).toNat =
            (H.edist u s0).toNat + (H.edist s0 v).toNat := by omega
        rw [hnat, Nat.cast_add, ENat.natCast_toNat hus_ne, ENat.natCast_toNat hsv_ne]
      calc intToEdist n c
          ≤ H.edist u s0 + H.edist s0 v := hint_le.trans_eq hdec
        _ ≤ (p₁.length + 1 : ℕ∞) + (p₂.length + 1 : ℕ∞) := add_le_add hus hsv
        _ = ((p₁.length + p₂.length : ℕ) : ℕ∞) + 2 := by push_cast; ring
        _ = (p.length : ℕ∞) + 2 := by rw [hlen_sum]
        _ = distAtLeastDeg H D u v + 2 := by rw [hplen]

end SentinelEncoding

/-! ### Lemma 3.3 (`lem:extendtoall`): Extending distance estimates from `V \ R` to `V` -/

section ExtendToAll

/-- Edge list of the auxiliary weighted graph $G_v$ in Lemma 3.3 (`main.tex:474-480`):
1. unit edges incident to every remainder vertex `r ∈ R` (in both directions), and
2. shortcut edges `(v, h, est h)` for every `h ∉ R` with finite `est h`. -/
def extendEdgesOfAdj (n : ℕ) (adj : Fin n → List (Fin n)) (R : Finset (Fin n))
    (est : Fin n → ℕ∞) (v : Fin n) : List (Fin n × Fin n × ℕ) :=
  let remEdges := ((List.finRange n).filter fun r => decide (r ∈ R)).flatMap fun r =>
    (adj r).flatMap fun u => [(r, u, 1), (u, r, 1)]
  let shortEdges := ((List.finRange n).filter fun h => decide (h ∉ R)).flatMap fun h =>
    match est h with
    | ⊤ => []
    | (w : ℕ) => [(v, h, w)]
  remEdges ++ shortEdges

/-- Auxiliary-graph Dijkstra extension program on a precomputed adjacency representation `adj`. -/
def extendToAllOnAdjProg (n : ℕ) (adj : Fin n → List (Fin n)) (R : Finset (Fin n))
    (est : Fin n → ℕ∞) (v : Fin n) : GraphProg n (Fin n → ℕ∞) := do
  let edges := extendEdgesOfAdj n adj R est v
  GraphProg.charge (edges.length + n + 1)
  FreeM.lift (.dijkstra n v edges)

private theorem extendEdgesOfAdj_length_le {n d : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (adj : Fin n → List (Fin n)) (hnodup : ∀ u, (adj u).Nodup)
    (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v) (R : Finset (Fin n))
    (hR : ∀ r ∈ R, H.degree r < d) (est : Fin n → ℕ∞) (v : Fin n) :
    (extendEdgesOfAdj n adj R est v).length ≤ 2 * n * d + n := by
  classical
  unfold extendEdgesOfAdj
  rw [List.length_append]
  have h1 : (((List.finRange n).filter fun r => decide (r ∈ R)).flatMap fun r =>
      (adj r).flatMap fun u => [(r, u, 1), (u, r, 1)]).length ≤ 2 * n * d := by
    rw [List.length_flatMap]
    have hle_list : ∀ (l : List (Fin n)), (∀ r ∈ l, r ∈ R) →
        (l.map fun r => ((adj r).flatMap fun u => [(r, u, 1), (u, r, 1)]).length).sum ≤
          l.length * (2 * d) := by
      intro l hl
      induction l with
      | nil => simp
      | cons r rs ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons]
        have hr := hR r (hl r List.mem_cons_self)
        have hlen_r : ((adj r).flatMap fun u => [(r, u, 1), (u, r, 1)]).length ≤ 2 * d := by
          rw [List.length_flatMap]
          have hrep : ((adj r).map fun u => ([(r, u, 1), (u, r, 1)]).length) =
              List.replicate (adj r).length 2 := by
            apply List.ext_getElem (by simp)
            intro i _ _; simp
          rw [hrep, List.sum_replicate, smul_eq_mul, adj_length_eq_degree H adj hnodup hadj r]
          omega
        have hrs := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        have hmul : (rs.length + 1) * (2 * d) = rs.length * (2 * d) + 2 * d := by ring
        omega
    have hbound := hle_list ((List.finRange n).filter fun r => decide (r ∈ R))
      (fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2)
    have hflt_le : ((List.finRange n).filter fun r => decide (r ∈ R)).length ≤ n := by
      calc ((List.finRange n).filter fun r => decide (r ∈ R)).length
          ≤ (List.finRange n).length := List.length_filter_le _ _
        _ = n := List.length_finRange
    calc _ ≤ ((List.finRange n).filter fun r => decide (r ∈ R)).length * (2 * d) := hbound
      _ ≤ n * (2 * d) := Nat.mul_le_mul_right _ hflt_le
      _ = 2 * n * d := by ring
  have h2 : (((List.finRange n).filter fun h => decide (h ∉ R)).flatMap fun h =>
      match est h with | ⊤ => [] | (w : ℕ) => [(v, h, w)]).length ≤ n := by
    rw [List.length_flatMap]
    have hle_list : ∀ (l : List (Fin n)),
        (l.map fun h => (match est h with | ⊤ => [] | (w : ℕ) => [(v, h, w)]).length).sum ≤
          l.length := by
      intro l
      induction l with
      | nil => simp
      | cons h hs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hh : (match est h with | ⊤ => [] | (w : ℕ) => [(v, h, w)]).length ≤ 1 := by
          cases est h with
          | top => exact Nat.zero_le 1
          | coe _ => exact le_rfl
        omega
    calc _ ≤ ((List.finRange n).filter fun h => decide (h ∉ R)).length := hle_list _
      _ ≤ (List.finRange n).length := List.length_filter_le _ _
      _ = n := List.length_finRange
  omega

private theorem mem_extendEdgesOfAdj_rem {n : ℕ} (H : SimpleGraph (Fin n))
    (adj : Fin n → List (Fin n)) (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v)
    (R : Finset (Fin n)) (est : Fin n → ℕ∞) (v : Fin n) {a b : Fin n}
    (hab : H.Adj a b) (hb : b ∈ R) :
    (a, b, 1) ∈ extendEdgesOfAdj n adj R est v := by
  unfold extendEdgesOfAdj
  refine List.mem_append_left _ ?_
  rw [List.mem_flatMap]
  refine ⟨b, List.mem_filter.mpr ⟨List.mem_finRange b, decide_eq_true hb⟩, ?_⟩
  rw [List.mem_flatMap]
  exact ⟨a, (hadj b a).mpr hab.symm, by simp⟩

private theorem mem_extendEdgesOfAdj_short {n : ℕ} (adj : Fin n → List (Fin n))
    (R : Finset (Fin n)) (est : Fin n → ℕ∞) (v h : Fin n) (hh : h ∉ R) {w : ℕ}
    (hw : est h = (w : ℕ∞)) :
    (v, h, w) ∈ extendEdgesOfAdj n adj R est v := by
  unfold extendEdgesOfAdj
  refine List.mem_append_right _ ?_
  rw [List.mem_flatMap]
  refine ⟨h, List.mem_filter.mpr ⟨List.mem_finRange h, decide_eq_true hh⟩, ?_⟩
  change (v, h, w) ∈ match est h with | ⊤ => [] | (w' : ℕ) => [(v, h, w')]
  rw [hw]
  simp

private theorem edist_le_of_mem_extendEdgesOfAdj {n : ℕ} (H : SimpleGraph (Fin n))
    (adj : Fin n → List (Fin n)) (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v)
    (R : Finset (Fin n)) (est : Fin n → ℕ∞) (v : Fin n)
    (hest_lb : ∀ w, w ∉ R → H.edist v w ≤ est w)
    (e : Fin n × Fin n × ℕ) (he : e ∈ extendEdgesOfAdj n adj R est v) :
    H.edist e.1 e.2.1 ≤ e.2.2 := by
  unfold extendEdgesOfAdj at he
  rcases List.mem_append.mp he with h1 | h2
  · rw [List.mem_flatMap] at h1
    obtain ⟨r, _, h1⟩ := h1
    rw [List.mem_flatMap] at h1
    obtain ⟨u, hu, he_eq⟩ := h1
    have hru : H.Adj r u := (hadj r u).mp hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_eq
    rcases he_eq with rfl | rfl
    · exact edist_le_one_of_adj hru
    · exact edist_le_one_of_adj hru.symm
  · rw [List.mem_flatMap] at h2
    obtain ⟨h, hh, h2⟩ := h2
    have hhR : h ∉ R := of_decide_eq_true (List.mem_filter.mp hh).2
    cases hval : est h with
    | top => rw [hval] at h2; exact absurd h2 List.not_mem_nil
    | coe w =>
      rw [hval] at h2
      simp only [List.mem_singleton] at h2
      subst h2
      exact (hest_lb h hhR).trans_eq hval

/-- Unconditional worst-case cost bound for `extendToAllOnAdjProg` independent of estimate accuracy:
depends only on the remainder set `R` having `H`-degree `< d`. -/
theorem extendToAllOnAdjProg_cost_le {n d : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : Fin n → List (Fin n)) (hnodup : ∀ u, (adj u).Nodup)
    (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v)
    (R : Finset (Fin n)) (hR : ∀ r ∈ R, H.degree r < d)
    (est : Fin n → ℕ∞) (v : Fin n) :
    (extendToAllOnAdjProg n adj R est v).cost (graphOracle G) (graphWeight G) ≤
      (2 * n * d + 2 * n + 1) * (Nat.log 2 (n + 2) + 1) + 2 * n * d + 2 * n + 1 := by
  simp only [extendToAllOnAdjProg, FreeM.cost_bind, cost_graphCharge, FreeM.cost_lift,
    graphWeight_dijkstra]
  have hlen : (extendEdgesOfAdj n adj R est v).length ≤ 2 * n * d + n :=
    extendEdgesOfAdj_length_le H adj hnodup hadj R hR est v
  have h1 : (n + (extendEdgesOfAdj n adj R est v).length + 1) * (Nat.log 2 (n + 2) + 1) ≤
      (2 * n * d + 2 * n + 1) * (Nat.log 2 (n + 2) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  change ((extendEdgesOfAdj n adj R est v).length + n + 1) +
      (n + (extendEdgesOfAdj n adj R est v).length + 1) * (Nat.log 2 (n + 2) + 1) ≤ _
  omega

/-- **Lemma 3.3 (adjacency-list form)** (`lem:extendtoall`, `main.tex:466-495`):
given any graph `H` represented by `(adj, hnodup, hadj)`, a remainder set `R` whose vertices have
`H`-degree `< d` (`d < D`), and distance estimates `est` for `v` to `V \ R` satisfying
`H.edist v w ≤ est w ≤ distAtLeastDeg H D v w + 2`, `extendToAllOnAdjProg` extends the estimates
to all `w : Fin n` in $\widetilde{O}(n d)$ time. -/
theorem lem_extendtoall_on_adj {n d D : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : Fin n → List (Fin n)) (hnodup : ∀ u, (adj u).Nodup)
    (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v)
    (R : Finset (Fin n)) (hR : ∀ r ∈ R, H.degree r < d) (hdD : d < D)
    (v : Fin n) (est : Fin n → ℕ∞)
    (hest : ∀ w : Fin n, w ∉ R → H.edist v w ≤ est w ∧ est w ≤ distAtLeastDeg H D v w + 2) :
    let out := (extendToAllOnAdjProg n adj R est v).eval (graphOracle G)
    (∀ w : Fin n, H.edist v w ≤ out w ∧ out w ≤ distAtLeastDeg H D v w + 2) ∧
    (extendToAllOnAdjProg n adj R est v).cost (graphOracle G) (graphWeight G) ≤
      (2 * n * d + 2 * n + 1) * (Nat.log 2 (n + 2) + 1) + 2 * n * d + 2 * n + 1 := by
  set edges := extendEdgesOfAdj n adj R est v
  set I := dijkstraInstanceOfEdges n v edges
  have heval : (extendToAllOnAdjProg n adj R est v).eval (graphOracle G) = I.dist v := by
    simp only [extendToAllOnAdjProg, FreeM.eval_bind, FreeM.eval_lift,
      graphOracle_dijkstra, I, edges]
    rfl
  constructor
  · intro w
    rw [heval]
    constructor
    · exact edist_le_dijkstraInstanceOfEdges_dist H v edges
        (edist_le_of_mem_extendEdgesOfAdj H adj hadj R est v fun x hx => (hest x hx).1) v w
    · by_cases htop : distAtLeastDeg H D v w = ⊤
      · rw [htop]; exact le_top
      · obtain ⟨p, hpD, hplen⟩ := exists_walk_of_distAtLeastDeg_ne_top htop
        rcases walk_split_last H (fun x => x ∉ R) p with hall | ⟨h, p₁, p₂, hhR, htail, happ⟩
        · exfalso
          obtain ⟨x, hx, hdx⟩ := (le_walkMaxDeg_iff p).mp hpD
          have hxR : x ∈ R := by_contra fun hxn => hall x hx hxn
          have := hR x hxR
          omega
        · have hp1D : D ≤ walkMaxDeg H p₁ := by
            rw [le_walkMaxDeg_iff] at hpD ⊢
            obtain ⟨x, hx, hdx⟩ := hpD
            have hx_app : x ∈ p₁.support ∨ x ∈ p₂.support := by
              rw [← happ, SimpleGraph.Walk.mem_support_append_iff] at hx; exact hx
            rcases hx_app with hx1 | hx2
            · exact ⟨x, hx1, hdx⟩
            · cases hp2 : p₂ with
              | nil =>
                rw [hp2, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx2
                subst hx2
                exact ⟨x, SimpleGraph.Walk.end_mem_support p₁, hdx⟩
              | cons hadj2 q2 =>
                rw [hp2, SimpleGraph.Walk.support_cons, List.mem_cons] at hx2
                rcases hx2 with rfl | hx_tail
                · exact ⟨x, SimpleGraph.Walk.end_mem_support p₁, hdx⟩
                · have hxR : x ∈ R := by_contra fun hxn =>
                    htail x (by
                      rw [hp2, SimpleGraph.Walk.support_cons, List.tail_cons]
                      exact hx_tail) hxn
                  have := hR x hxR
                  omega
          have hdist1 : distAtLeastDeg H D v h ≤ p₁.length := distAtLeastDeg_le_of_walk p₁ hp1D
          have hest_h : est h ≤ p₁.length + 2 := (hest h hhR).2.trans (add_le_add hdist1 le_rfl)
          have hfin_h : est h ≠ ⊤ := ne_top_of_le_ne_top (by simp) hest_h
          have hvh : I.dist v h ≤ est h := by
            cases hval : est h with
            | top => exact absurd hval hfin_h
            | coe wt =>
              exact dijkstraInstanceOfEdges_dist_le_of_mem v edges
                (mem_extendEdgesOfAdj_short adj R est v h hhR hval)
          have hhw : I.dist h w ≤ p₂.length :=
            dijkstraInstanceOfEdges_dist_le_of_walk_tail v edges H (fun x => x ∈ R)
              (fun a b hab hb => mem_extendEdgesOfAdj_rem H adj hadj R est v hab hb) p₂
              (fun x hx => by_contra fun hxn => htail x hx hxn)
          have hlen_sum : p₁.length + p₂.length = p.length := by
            rw [← SimpleGraph.Walk.length_append, happ]
          calc I.dist v w
              ≤ I.dist v h + I.dist h w := dijkstra_dist_trans I v h w
            _ ≤ (p₁.length + 2 : ℕ∞) + p₂.length := add_le_add (hvh.trans hest_h) hhw
            _ = ((p₁.length + p₂.length : ℕ) : ℕ∞) + 2 := by push_cast; ring
            _ = (p.length : ℕ∞) + 2 := by rw [hlen_sum]
            _ = distAtLeastDeg H D v w + 2 := by rw [hplen]
  · simp only [extendToAllOnAdjProg, FreeM.cost_bind, cost_graphCharge, FreeM.cost_lift,
      graphWeight_dijkstra]
    have hlen : edges.length ≤ 2 * n * d + n :=
      extendEdgesOfAdj_length_le H adj hnodup hadj R hR est v
    have h1 : (n + edges.length + 1) * (Nat.log 2 (n + 2) + 1) ≤
        (2 * n * d + 2 * n + 1) * (Nat.log 2 (n + 2) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    change (edges.length + n + 1) + (n + edges.length + 1) * (Nat.log 2 (n + 2) + 1) ≤ _
    omega

/-- Standalone operational program for **Lemma 3.3** (`lem:extendtoall`, `main.tex:466-495`)
directly on the input graph `G`: reads adjacency lists ONLY for remainder vertices `r ∈ R`,
then invokes `extendToAllOnAdjProg`. -/
def extendToAllProg (n : ℕ) (R : Finset (Fin n)) (est : Fin n → ℕ∞) (v : Fin n) :
    GraphProg n (Fin n → ℕ∞) := do
  let remAdj ← runAllFin fun r =>
    if r ∈ R then FreeM.lift (.adjList r) else pure []
  extendToAllOnAdjProg n remAdj R est v

/-- **Lemma 3.3** (`lem:extendtoall`, `main.tex:466-495`):
for an unweighted undirected graph `G` on `Fin n`, parameters `1 ≤ d < D`, remainder set `R` with
`∀ r ∈ R, G.degree r < d`, vertex `v : Fin n`, and estimates `est` satisfying
`G.edist v w ≤ est w ≤ distDegRange G D v w + 2` for all `w ∉ R`, `extendToAllProg` computes
estimates `out` satisfying `G.edist v w ≤ out w ≤ distDegRange G D v w + 2` for ALL `w : Fin n`
in $\widetilde{O}(n d)$ time. -/
theorem lem_extendtoall {n d D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : Finset (Fin n)) (hR : ∀ r ∈ R, G.degree r < d) (hdD : d < D)
    (v : Fin n) (est : Fin n → ℕ∞)
    (hest : ∀ w : Fin n, w ∉ R → G.edist v w ≤ est w ∧ est w ≤ distDegRange G D v w + 2) :
    let out := (extendToAllProg n R est v).eval (graphOracle G)
    (∀ w : Fin n, G.edist v w ≤ out w ∧ out w ≤ distDegRange G D v w + 2) ∧
    (extendToAllProg n R est v).cost (graphOracle G) (graphWeight G) ≤
      (2 * n * d + 2 * n + 1) * (Nat.log 2 (n + 2) + 1) + 3 * n * d + 2 * n + 1 := by
  classical
  set remAdj : Fin n → List (Fin n) := fun r =>
    if r ∈ R then (G.neighborFinset r).toList else []
  set edges := extendEdgesOfAdj n remAdj R est v
  set I := dijkstraInstanceOfEdges n v edges
  have hrem_eval : (runAllFin fun r =>
      if r ∈ R then FreeM.lift (GraphOp.adjList r) else pure []).eval (graphOracle G) = remAdj := by
    rw [eval_runAllFin]
    funext r
    dsimp only [remAdj]
    split_ifs <;> simp [FreeM.eval_lift, graphOracle_adjList]
  have hrem_cost : (runAllFin fun r =>
      if r ∈ R then FreeM.lift (GraphOp.adjList r) else pure []).cost
        (graphOracle G) (graphWeight G) ≤ n * d := by
    rw [cost_runAllFin]
    calc ∑ r : Fin n, (if r ∈ R then FreeM.lift (GraphOp.adjList r) else pure []).cost
            (graphOracle G) (graphWeight G)
        ≤ ∑ _r : Fin n, d := Finset.sum_le_sum fun r _ => by
          split_ifs with h
          · simp only [FreeM.cost_lift, graphWeight_adjList]; have := hR r h; omega
          · simp
      _ = n * d := by simp [Finset.sum_const, Fintype.card_fin]
  have heval : (extendToAllProg n R est v).eval (graphOracle G) = I.dist v := by
    simp only [extendToAllProg, FreeM.eval_bind, hrem_eval, extendToAllOnAdjProg,
      FreeM.eval_lift, graphOracle_dijkstra, I, edges]
    rfl
  have hadj_rem : ∀ r ∈ R, ∀ u : Fin n, u ∈ remAdj r ↔ G.Adj r u := by
    intro r hr u
    simp [remAdj, hr, SimpleGraph.mem_neighborFinset]
  have hnodup_rem : ∀ r, (remAdj r).Nodup := fun r => by
    dsimp only [remAdj]
    split_ifs
    · exact Finset.nodup_toList _
    · exact List.nodup_nil
  have hlen_edges : edges.length ≤ 2 * n * d + n := by
    unfold edges extendEdgesOfAdj
    rw [List.length_append]
    have h1 : (((List.finRange n).filter fun r => decide (r ∈ R)).flatMap fun r =>
        (remAdj r).flatMap fun u => [(r, u, 1), (u, r, 1)]).length ≤ 2 * n * d := by
      rw [List.length_flatMap]
      have hle_list : ∀ (l : List (Fin n)), (∀ r ∈ l, r ∈ R) →
          (l.map fun r => ((remAdj r).flatMap fun u => [(r, u, 1), (u, r, 1)]).length).sum ≤
            l.length * (2 * d) := by
        intro l hl
        induction l with
        | nil => simp
        | cons r rs ih =>
          rw [List.map_cons, List.sum_cons, List.length_cons]
          have hrR := hl r List.mem_cons_self
          have hr := hR r hrR
          have hlen_r : ((remAdj r).flatMap fun u => [(r, u, 1), (u, r, 1)]).length ≤ 2 * d := by
            rw [List.length_flatMap]
            have hrep : ((remAdj r).map fun u => ([(r, u, 1), (u, r, 1)]).length) =
                List.replicate (remAdj r).length 2 := by
              apply List.ext_getElem (by simp)
              intro i _ _; simp
            rw [hrep, List.sum_replicate, smul_eq_mul]
            have hcard : (remAdj r).length = G.degree r := by
              simp [remAdj, hrR, SimpleGraph.card_neighborFinset_eq_degree]
            omega
          have hrs := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
          have hmul : (rs.length + 1) * (2 * d) = rs.length * (2 * d) + 2 * d := by ring
          omega
      have hbound := hle_list ((List.finRange n).filter fun r => decide (r ∈ R))
        (fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2)
      have hflt_le : ((List.finRange n).filter fun r => decide (r ∈ R)).length ≤ n :=
        (List.length_filter_le _ _).trans_eq List.length_finRange
      calc _ ≤ ((List.finRange n).filter fun r => decide (r ∈ R)).length * (2 * d) := hbound
        _ ≤ n * (2 * d) := Nat.mul_le_mul_right _ hflt_le
        _ = 2 * n * d := by ring
    have h2 : (((List.finRange n).filter fun h => decide (h ∉ R)).flatMap fun h =>
        match est h with | ⊤ => [] | (w : ℕ) => [(v, h, w)]).length ≤ n := by
      rw [List.length_flatMap]
      have hle_list : ∀ (l : List (Fin n)),
          (l.map fun h => (match est h with | ⊤ => [] | (w : ℕ) => [(v, h, w)]).length).sum ≤
            l.length := by
        intro l
        induction l with
        | nil => simp
        | cons h hs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hh : (match est h with | ⊤ => [] | (w : ℕ) => [(v, h, w)]).length ≤ 1 := by
            cases est h with
            | top => exact Nat.zero_le 1
            | coe _ => exact le_rfl
          omega
      exact (hle_list _).trans ((List.length_filter_le _ _).trans_eq List.length_finRange)
    omega
  constructor
  · intro w
    rw [heval]
    constructor
    · refine edist_le_dijkstraInstanceOfEdges_dist G v edges (fun e he => ?_) v w
      unfold edges extendEdgesOfAdj at he
      rcases List.mem_append.mp he with h1 | h2
      · rw [List.mem_flatMap] at h1
        obtain ⟨r, hr, h1⟩ := h1
        have hrR : r ∈ R := of_decide_eq_true (List.mem_filter.mp hr).2
        rw [List.mem_flatMap] at h1
        obtain ⟨u, hu, he_eq⟩ := h1
        have hru : G.Adj r u := (hadj_rem r hrR u).mp hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_eq
        rcases he_eq with rfl | rfl
        · exact edist_le_one_of_adj hru
        · exact edist_le_one_of_adj hru.symm
      · rw [List.mem_flatMap] at h2
        obtain ⟨h, hh, h2⟩ := h2
        have hhR : h ∉ R := of_decide_eq_true (List.mem_filter.mp hh).2
        cases hval : est h with
        | top => rw [hval] at h2; exact absurd h2 List.not_mem_nil
        | coe wt =>
          rw [hval] at h2
          simp only [List.mem_singleton] at h2
          subst h2
          exact (hest h hhR).1.trans_eq hval
    · by_cases htop : distDegRange G D v w = ⊤
      · rw [htop]; exact le_top
      · obtain ⟨p, hpD, hp2D, hplen⟩ := exists_walk_of_distDegRange_ne_top htop
        rcases walk_split_last G (fun x => x ∉ R) p with hall | ⟨h, p₁, p₂, hhR, htail, happ⟩
        · exfalso
          obtain ⟨x, hx, hdx⟩ := (le_walkMaxDeg_iff p).mp hpD
          have hxR : x ∈ R := by_contra fun hxn => hall x hx hxn
          have := hR x hxR
          omega
        · have hp1_lo : D ≤ walkMaxDeg G p₁ := by
            rw [le_walkMaxDeg_iff] at hpD ⊢
            obtain ⟨x, hx, hdx⟩ := hpD
            have hx_app : x ∈ p₁.support ∨ x ∈ p₂.support := by
              rw [← happ, SimpleGraph.Walk.mem_support_append_iff] at hx; exact hx
            rcases hx_app with hx1 | hx2
            · exact ⟨x, hx1, hdx⟩
            · cases hp2 : p₂ with
              | nil =>
                rw [hp2, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx2
                subst hx2
                exact ⟨x, SimpleGraph.Walk.end_mem_support p₁, hdx⟩
              | cons hadj2 q2 =>
                rw [hp2, SimpleGraph.Walk.support_cons, List.mem_cons] at hx2
                rcases hx2 with rfl | hx_tail
                · exact ⟨x, SimpleGraph.Walk.end_mem_support p₁, hdx⟩
                · have hxR : x ∈ R := by_contra fun hxn =>
                    htail x (by
                      rw [hp2, SimpleGraph.Walk.support_cons, List.tail_cons]
                      exact hx_tail) hxn
                  have := hR x hxR
                  omega
          have hp1_hi : walkMaxDeg G p₁ ≤ 2 * D := by
            rw [walkMaxDeg_le_iff] at hp2D ⊢
            intro x hx
            exact hp2D x (by rw [← happ, SimpleGraph.Walk.mem_support_append_iff]; exact Or.inl hx)
          have hdist1 : distDegRange G D v h ≤ p₁.length :=
            distDegRange_le_of_walk p₁ hp1_lo hp1_hi
          have hest_h : est h ≤ p₁.length + 2 := (hest h hhR).2.trans (add_le_add hdist1 le_rfl)
          have hfin_h : est h ≠ ⊤ := ne_top_of_le_ne_top (by simp) hest_h
          have hvh : I.dist v h ≤ est h := by
            cases hval : est h with
            | top => exact absurd hval hfin_h
            | coe wt =>
              exact dijkstraInstanceOfEdges_dist_le_of_mem v edges
                (mem_extendEdgesOfAdj_short remAdj R est v h hhR hval)
          have hhw : I.dist h w ≤ p₂.length :=
            dijkstraInstanceOfEdges_dist_le_of_walk_tail v edges G (fun x => x ∈ R)
              (fun a b hab hb => by
                unfold edges extendEdgesOfAdj
                refine List.mem_append_left _ (List.mem_flatMap.mpr
                  ⟨b, List.mem_filter.mpr ⟨List.mem_finRange b, decide_eq_true hb⟩,
                    List.mem_flatMap.mpr ⟨a, (hadj_rem b hb a).mpr hab.symm, by simp⟩⟩))
              p₂ (fun x hx => by_contra fun hxn => htail x hx hxn)
          have hlen_sum : p₁.length + p₂.length = p.length := by
            rw [← SimpleGraph.Walk.length_append, happ]
          calc I.dist v w
              ≤ I.dist v h + I.dist h w := dijkstra_dist_trans I v h w
            _ ≤ (p₁.length + 2 : ℕ∞) + p₂.length := add_le_add (hvh.trans hest_h) hhw
            _ = ((p₁.length + p₂.length : ℕ) : ℕ∞) + 2 := by push_cast; ring
            _ = (p.length : ℕ∞) + 2 := by rw [hlen_sum]
            _ = distDegRange G D v w + 2 := by rw [hplen]
  · simp only [extendToAllProg, FreeM.cost_bind, hrem_eval, extendToAllOnAdjProg, cost_graphCharge,
      FreeM.cost_lift, graphWeight_dijkstra]
    have h1 : (n + edges.length + 1) * (Nat.log 2 (n + 2) + 1) ≤
        (2 * n * d + 2 * n + 1) * (Nat.log 2 (n + 2) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : n * d + 2 * n * d = 3 * n * d := by ring
    change (runAllFin fun r => if r ∈ R then FreeM.lift (GraphOp.adjList r) else pure []).cost
        (graphOracle G) (graphWeight G) +
        ((edges.length + n + 1) + (n + edges.length + 1) * (Nat.log 2 (n + 2) + 1)) ≤ _
    omega

end ExtendToAll

/-! ### Dyadic degree-scale combination and polylog-to-$n^\varepsilon$ absorption -/

section DyadicAndPolylog

/-- Pointwise minimum over a list of distance tables starting from `d0`. -/
noncomputable def minTables {n : ℕ} (d0 : Fin n → Fin n → ℕ∞) (ds : List (Fin n → Fin n → ℕ∞)) :
    Fin n → Fin n → ℕ∞ :=
  ds.foldl (fun acc d u v => min (acc u v) (d u v)) d0

theorem minTables_le_init {n : ℕ} (d0 : Fin n → Fin n → ℕ∞)
    (ds : List (Fin n → Fin n → ℕ∞)) (u v : Fin n) :
    minTables d0 ds u v ≤ d0 u v := by
  unfold minTables
  induction ds generalizing d0 with
  | nil => exact le_rfl
  | cons d rest ih =>
    exact (ih (fun a b => min (d0 a b) (d a b))).trans (min_le_left _ _)

theorem minTables_le_of_mem {n : ℕ} (d0 : Fin n → Fin n → ℕ∞)
    (ds : List (Fin n → Fin n → ℕ∞)) {d : Fin n → Fin n → ℕ∞} (hd : d ∈ ds) (u v : Fin n) :
    minTables d0 ds u v ≤ d u v := by
  unfold minTables
  induction ds generalizing d0 with
  | nil => simp at hd
  | cons d' rest ih =>
    simp only [List.foldl_cons, List.mem_cons] at hd ⊢
    rcases hd with rfl | hrest
    · exact (minTables_le_init (fun a b => min (d0 a b) (d a b)) rest u v).trans (min_le_right _ _)
    · exact ih (fun a b => min (d0 a b) (d' a b)) hrest

theorem le_minTables {n : ℕ} {lb : ℕ∞} (d0 : Fin n → Fin n → ℕ∞)
    (ds : List (Fin n → Fin n → ℕ∞)) (u v : Fin n)
    (h0 : lb ≤ d0 u v) (hds : ∀ d ∈ ds, lb ≤ d u v) :
    lb ≤ minTables d0 ds u v := by
  unfold minTables
  induction ds generalizing d0 with
  | nil => exact h0
  | cons d rest ih =>
    refine ih (fun a b => min (d0 a b) (d a b)) (le_min h0 (hds d List.mem_cons_self))
      (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd'))

/-- Every pair `(u, v)` with finite distance in `G` has a shortest walk whose maximum degree is
either `≤ 2` or in `[2^(j+1), 2 * 2^(j+1)]` for some `j < Nat.log 2 n`. -/
theorem edist_eq_distMaxDegLe_or_distDegRange {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) :
    distMaxDegLe G 2 u v ≤ G.edist u v ∨
      ∃ j < Nat.log 2 n, distDegRange G (2 ^ (j + 1)) u v ≤ G.edist u v := by
  by_cases htop : G.edist u v = ⊤
  · left; rw [htop]; exact le_top
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top G htop
    set M := walkMaxDeg G p
    by_cases hM : M ≤ 2
    · left
      exact (distMaxDegLe_le_of_walk p hM).trans_eq hp
    · right
      have hM3 : 3 ≤ M := by omega
      obtain ⟨x, _, hdx⟩ := exists_mem_walkMaxDeg p
      have hMn : M < n := by
        dsimp only [M]
        rw [← hdx]
        simpa using G.degree_lt_card_verts x
      set e := Nat.log 2 M
      have he1 : 1 ≤ e := Nat.le_log_of_pow_le (by norm_num) (by omega)
      have he_le : e ≤ Nat.log 2 n := Nat.log_mono_right hMn.le
      have hpow_le : 2 ^ e ≤ M := Nat.pow_log_le_self 2 (by omega)
      have hM_lt : M < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) M
      have hM_le : M ≤ 2 * 2 ^ e := by rw [pow_succ'] at hM_lt; omega
      refine ⟨e - 1, by omega, ?_⟩
      have he_eq : e - 1 + 1 = e := by omega
      rw [he_eq]
      exact (distDegRange_le_of_walk p hpow_le hM_le).trans_eq hp

/-- Deterministic dyadic degree-scale combination program: runs `corSparseProg n k 2` together with
`scaleProg (2 ^ (j + 1))` for all `j < Nat.log 2 n` and returns their pointwise minimum. -/
noncomputable def dyadicCombineProg (n k : ℕ)
    (scaleProg : ℕ → GraphProg n (Fin n → Fin n → ℕ∞)) :
    GraphProg n (Fin n → Fin n → ℕ∞) :=
  if n = 0 then
    pure fun _ _ => ⊤
  else do
    let d0 ← corSparseProg n k 2
    let ds ← runGraphProgList ((List.range (Nat.log 2 n)).map fun j => scaleProg (2 ^ (j + 1)))
    GraphProg.charge (n * n * (Nat.log 2 n + 1) + 1)
    pure (minTables d0 ds)

/-- Specification of `dyadicCombineProg`: if `scaleProg D` achieves `IsBoundedDegApprox G D (2 * k)`
for every power of two `D = 2 ^ (j + 1)` with `j < Nat.log 2 n` (so `2 ≤ D ≤ n`), then
`dyadicCombineProg` achieves `IsAdditiveApprox G (2 * k)` with cost equal to the sum of scale
costs plus `corSparseProg n k 2` and `O(n^2 log n)` merging overhead. -/
theorem dyadicCombineProg_spec {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 1 ≤ n) (scaleProg : ℕ → GraphProg n (Fin n → Fin n → ℕ∞))
    (hscale : ∀ j < Nat.log 2 n,
      IsBoundedDegApprox G (2 ^ (j + 1)) (2 * k)
        ((scaleProg (2 ^ (j + 1))).eval (graphOracle G))) :
    IsAdditiveApprox G (2 * k) ((dyadicCombineProg n k scaleProg).eval (graphOracle G)) ∧
    (dyadicCombineProg n k scaleProg).cost (graphOracle G) (graphWeight G) =
      (corSparseProg n k 2).cost (graphOracle G) (graphWeight G) +
        (((List.range (Nat.log 2 n)).map fun j =>
          (scaleProg (2 ^ (j + 1))).cost (graphOracle G) (graphWeight G)).sum +
        (n * n * (Nat.log 2 n + 1) + 1)) := by
  have hn0 : n ≠ 0 := by omega
  have hcor := (cor_sparse (k := k) G hn (by norm_num : 1 ≤ 2)).1
  constructor
  · intro u v
    simp only [dyadicCombineProg, ite_eq_right hn0, FreeM.eval_bind, FreeM.eval_pure,
      eval_runGraphProgList, List.map_map]
    constructor
    · refine le_minTables _ _ u v (hcor u v).1 ?_
      intro d hd
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
      exact (hscale j (List.mem_range.mp hj) u v).1
    · rcases edist_eq_distMaxDegLe_or_distDegRange G u v with hlow | ⟨j, hj, hhi⟩
      · exact (minTables_le_init _ _ u v).trans
          ((hcor u v).2.trans (add_le_add hlow le_rfl))
      · have hmem : (scaleProg (2 ^ (j + 1))).eval (graphOracle G) ∈
            (List.range (Nat.log 2 n)).map
              ((fun p => p.eval (graphOracle G)) ∘ fun j => scaleProg (2 ^ (j + 1))) :=
          List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
        exact (minTables_le_of_mem _ _ hmem u v).trans
          ((hscale j hj u v).2.trans (add_le_add hhi le_rfl))
  · simp only [dyadicCombineProg, ite_eq_right hn0, FreeM.cost_bind, FreeM.cost_pure,
      cost_runGraphProgList, List.map_map, cost_graphCharge, add_zero, Function.comp_def]

/-- Elementary polylogarithmic-to-polynomial absorption: for any exponent `p : ℕ` and `ε > 0`,
`((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ^ p ≤ C * (n : ℝ) ^ ε` for all `n ≥ 1`. -/
theorem exists_polylog_le_rpow (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ^ p ≤ C * (n : ℝ) ^ ε := by
  set α : ℝ := ε / ((p + 1 : ℕ) : ℝ)
  have hα : 0 < α := by positivity
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hinv : Real.log (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    rw [one_div, Real.log_inv] at hinv
    linarith
  have hbase : ∀ n : ℕ, 1 ≤ n →
      ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ≤ (2 * (3 : ℝ) ^ α / α + 1) * (n : ℝ) ^ α := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hpow : (2 : ℝ) ^ Nat.log 2 (n + 2) ≤ (n + 2 : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
    have hlog_le : (Nat.log 2 (n + 2) : ℝ) * Real.log 2 ≤ Real.log (n + 2 : ℝ) := by
      have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 (n + 2)) hpow
      rwa [Real.log_pow] at this
    have hlog_n2 : Real.log (n + 2 : ℝ) ≤ Real.log (3 * (n : ℝ)) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog_rpow : Real.log (3 * (n : ℝ)) ≤ (3 * (n : ℝ)) ^ α / α := by
      have h1 : Real.log ((3 * (n : ℝ)) ^ α) ≤ (3 * (n : ℝ)) ^ α - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_rpow (by positivity)] at h1
      rw [le_div_iff₀ hα]
      linarith
    have hnat_log : (Nat.log 2 (n + 2) : ℝ) ≤ 2 * (3 * (n : ℝ)) ^ α / α := by
      have h1 : (Nat.log 2 (n + 2) : ℝ) * (1 / 2) ≤ (Nat.log 2 (n + 2) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
      have h2 : (Nat.log 2 (n + 2) : ℝ) * (1 / 2) ≤ (3 * (n : ℝ)) ^ α / α :=
        h1.trans (hlog_le.trans (hlog_n2.trans hlog_rpow))
      have hrew2 : 2 * ((3 * (n : ℝ)) ^ α / α) = 2 * (3 * (n : ℝ)) ^ α / α := by ring
      linarith
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hn0.le] at hnat_log
    have h1n : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα.le
    push_cast
    have hrew : 2 * ((3 : ℝ) ^ α * (n : ℝ) ^ α) / α = (2 * (3 : ℝ) ^ α / α) * (n : ℝ) ^ α := by
      ring
    rw [hrew] at hnat_log
    nlinarith
  set K : ℝ := 2 * (3 : ℝ) ^ α / α + 1
  have hK0 : 0 < K := by positivity
  refine ⟨K ^ p, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := pow_le_pow_left₀ (by positivity) (hbase n hn) p
  rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ α) p, ← Real.rpow_mul (by positivity)] at h1
  have hexp : α * (p : ℝ) ≤ ε := by
    dsimp only [α]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < ((p + 1 : ℕ) : ℝ))]
    have hp : (p : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have hrpow : (n : ℝ) ^ (α * (p : ℝ)) ≤ (n : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hn1 hexp
  exact h1.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))

end DyadicAndPolylog

end Papers.arxiv_2511_04775
