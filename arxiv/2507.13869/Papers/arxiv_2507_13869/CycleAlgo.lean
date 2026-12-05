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
public import Papers.arxiv_2507_13869.ClusterOrCycle
public import Papers.arxiv_2507_13869.ClusterSize

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm `Cycle` and Theorem 1 (`(4k/3)`-Approximation of Weighted Girth, `arXiv:2507.13869`)

Implements Algorithm 4 (`Cycle(G, k)`, `main.tex:509-541`) inside `Cslib.Algorithms.Lean.TimeM ℕ`,
and proves all Section 4 correctness and running-time results together with Theorem 1
(`thm:approx`, `main.tex:215-219`) unconditionally under standard Lean axioms.

## Main definitions

- `cycleAlgo`: Algorithm 4 (`Cycle(G, k)`) returning an optional compact cycle witness
  `CycleTriplet V` with exact `TimeM ℕ` cost accounting.
- `expectedCycleAlgoTime`: expected running time of `cycleAlgo` over the Thorup–Zwick hierarchy
  distribution `levelAssignPMF`.

## Main results

- `cycleAlgo_sound`: every returned `CycleTriplet` reconstructs a genuine simple cycle of length
  at most `tr.bound`.
- `cycleAlgo_correct_small_step` (Lemma `L-Cycle-Correct-Small`, `main.tex:548-570`).
- `cycleAlgo_correct_small_ind` (Lemma `L-Cycle-Correct-Small-2`, `main.tex:574-584`).
- `cycleAlgo_correct_small` (Corollary `cor:cycle_correct_small`, `main.tex:588-595`).
- `cycleAlgo_correct_big_step` (Lemma `L-Cycle-Correct-Big`, `main.tex:601-671`).
- `cycleAlgo_correct_big_ind` (Lemma `L-Cycle-Correct-Big-2`, `main.tex:677-693`).
- `cycleAlgo_correct_big` (Corollary `cor:cycle_correct_big`, `main.tex:697-706`).
- `cycleAlgo_expected_time_le` (Lemma `L-Cycle-Running-Time`, `main.tex:723-732`).
- `improved_girth_approximation` (Theorem `thm:approx`, `main.tex:215-219`), plus the
  `k ≤ logBound n` specialization `improved_girth_approximation_of_k_le_log`.
- `improved_girth_approximation_nonvacuous`: concrete intended-domain witness on a 4-vertex
  weighted graph with distinct weights.
-/

public section

namespace Papers.arxiv_2507_13869

open SimpleGraph Cslib.Algorithms.Lean

universe u

section PickBetterHelpers

variable {V : Type u}

/-- Choose the cycle triplet with smaller `bound` (treating `none` as `+∞`). -/
private noncomputable def pickBetter (a b : Option (CycleTriplet V)) : Option (CycleTriplet V) :=
  match a, b with
  | none, b => b
  | a, none => a
  | some t₁, some t₂ =>
    let _ := Classical.dec (t₁.bound ≤ t₂.bound)
    if t₁.bound ≤ t₂.bound then some t₁ else some t₂

private lemma pickBetter_mem {a b : Option (CycleTriplet V)} {t : CycleTriplet V}
    (h : pickBetter a b = some t) : a = some t ∨ b = some t := by
  cases a with
  | none => exact Or.inr h
  | some t₁ =>
    cases b with
    | none => exact Or.inl h
    | some t₂ =>
      unfold pickBetter at h
      dsimp only at h
      split_ifs at h
      · exact Or.inl h
      · exact Or.inr h

private lemma pickBetter_le_left {a b : Option (CycleTriplet V)} {t₁ : CycleTriplet V}
    (ha : a = some t₁) : ∃ t, pickBetter a b = some t ∧ t.bound ≤ t₁.bound := by
  subst ha
  cases b with
  | none => exact ⟨t₁, rfl, le_rfl⟩
  | some t₂ =>
    unfold pickBetter
    dsimp only
    split_ifs with h
    · exact ⟨t₁, rfl, le_rfl⟩
    · exact ⟨t₂, rfl, le_of_not_ge h⟩

private lemma pickBetter_le_right {a b : Option (CycleTriplet V)} {t₂ : CycleTriplet V}
    (hb : b = some t₂) : ∃ t, pickBetter a b = some t ∧ t.bound ≤ t₂.bound := by
  subst hb
  cases a with
  | none => exact ⟨t₂, rfl, le_rfl⟩
  | some t₁ =>
    unfold pickBetter
    dsimp only
    split_ifs with h
    · exact ⟨t₁, rfl, h⟩
    · exact ⟨t₂, rfl, le_rfl⟩

private lemma foldl_pickBetter_mem {α : Type*} (f : α → Option (CycleTriplet V))
    (l : List α) (acc : Option (CycleTriplet V)) {t : CycleTriplet V}
    (h : l.foldl (fun cur x ↦ pickBetter cur (f x)) acc = some t) :
    acc = some t ∨ ∃ x ∈ l, f x = some t := by
  induction l generalizing acc with
  | nil => exact Or.inl h
  | cons x xs ih =>
    simp only [List.foldl_cons] at h
    rcases ih _ h with hcur | ⟨y, hy, hfy⟩
    · rcases pickBetter_mem hcur with ha | hfx
      · exact Or.inl ha
      · exact Or.inr ⟨x, List.mem_cons_self, hfx⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem x hy, hfy⟩

private lemma foldl_pickBetter_le_acc {α : Type*} (f : α → Option (CycleTriplet V))
    (l : List α) (acc : Option (CycleTriplet V)) {t₀ : CycleTriplet V} (ha : acc = some t₀) :
    ∃ t, l.foldl (fun cur x ↦ pickBetter cur (f x)) acc = some t ∧ t.bound ≤ t₀.bound := by
  induction l generalizing acc t₀ with
  | nil => exact ⟨t₀, ha, le_rfl⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨t₁, ht₁, hle₁⟩ := pickBetter_le_left (b := f x) ha
    obtain ⟨t₂, ht₂, hle₂⟩ := ih (pickBetter acc (f x)) ht₁
    exact ⟨t₂, ht₂, hle₂.trans hle₁⟩

private lemma foldl_pickBetter_le_mem {α : Type*} (f : α → Option (CycleTriplet V))
    (l : List α) (acc : Option (CycleTriplet V)) {x : α} (hx : x ∈ l) {t₀ : CycleTriplet V}
    (hfx : f x = some t₀) :
    ∃ t, l.foldl (fun cur y ↦ pickBetter cur (f y)) acc = some t ∧ t.bound ≤ t₀.bound := by
  induction l generalizing acc with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rw [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · obtain ⟨t₁, ht₁, hle₁⟩ := pickBetter_le_right (a := acc) hfx
      obtain ⟨t₂, ht₂, hle₂⟩ := foldl_pickBetter_le_acc f ys (pickBetter acc (f x)) ht₁
      exact ⟨t₂, ht₂, hle₂.trans hle₁⟩
    · exact ih (pickBetter acc (f y)) hmem

private lemma walkLength_pos_of_isCycle {W : WeightedGraph V} {v₀ : V}
    {c : W.graph.Walk v₀ v₀} (hc : c.IsCycle) : 0 < walkLength W.weight c :=
  lt_trans (maxEdgeWeight_pos hc) (maxEdgeWeight_lt_walkLength hc)

end PickBetterHelpers

section CycleAlgorithm

variable {V : Type u} [Fintype V] [LinearOrder V]

/-- Candidate cycle triplet checked in Loop 2 of Algorithm 4 (`main.tex:528-539`) for directed
edge `(v, w)` and level `i ∈ Fin k` using pivot `u = p_i(v)` and tables `searchRes u`. -/
private noncomputable def loop2Candidate {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    (init : InitializedGraph W H) (searchRes : V → ClusterSearchResult V)
    (v w : V) (i : Fin k) : Option (CycleTriplet V) :=
  match init.pivot i.castSucc v with
  | none => none
  | some u =>
    match (searchRes u).dist v, (searchRes u).dist w with
    | some d_uv, some d_uw =>
      let _ := Classical.dec ((searchRes u).parent v ≠ some w ∧ (searchRes u).parent w ≠ some v)
      if (searchRes u).parent v ≠ some w ∧ (searchRes u).parent w ≠ some v then
        some ⟨u, v, w, d_uv + W.weight s(v, w) + d_uw⟩
      else none
    | _, _ => none

/-- Deterministic list of all vertices in `α` ordered by `LinearOrder α`. -/
private def allVerts (α : Type u) [Fintype α] [LinearOrder α] : List α :=
  (Finset.univ : Finset α).sort (· ≤ ·)

private lemma mem_allVerts (v : V) : v ∈ allVerts V := by
  simp [allVerts]

/-- Deterministic list of all directed edges `(v, w)` from `init.sortedAdj`. -/
private def allDirectedEdges {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    (init : InitializedGraph W H) : List (V × V) :=
  (allVerts V).flatMap fun v ↦ (init.sortedAdj v).map fun w ↦ (v, w)

private lemma mem_allDirectedEdges {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {init : InitializedGraph W H} (hinit : ValidInit W H init) {v w : V} :
    (v, w) ∈ allDirectedEdges init ↔ W.graph.Adj v w := by
  simp only [allDirectedEdges, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, _, b, hb, rfl, rfl⟩
    exact (hinit.adj_mem_iff a b).mp hb
  · intro hadj
    exact ⟨v, mem_allVerts v, w, (hinit.adj_mem_iff v w).mpr hadj, rfl, rfl⟩

private lemma length_allDirectedEdges {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {init : InitializedGraph W H} (hinit : ValidInit W H init) :
    (allDirectedEdges init).length = 2 * edgeCount W.graph := by
  classical
  let _ := Classical.decRel W.graph.Adj
  unfold allDirectedEdges
  rw [List.length_flatMap]
  have hmap : (allVerts V).map (fun v ↦ ((init.sortedAdj v).map fun w ↦ (v, w)).length) =
      (allVerts V).map fun v ↦ W.graph.degree v := by
    refine List.map_congr_left fun v _ ↦ ?_
    rw [List.length_map]
    have htoFin : (init.sortedAdj v).toFinset = W.graph.neighborFinset v := by
      ext w
      simp [hinit.adj_mem_iff v w]
    rw [← List.toFinset_card_of_nodup (hinit.adj_nodup v), htoFin,
      card_neighborFinset_eq_degree]
  rw [hmap]
  have hperm : (allVerts V).Perm (Finset.univ : Finset V).toList := by
    have hnd1 : (allVerts V).Nodup := Finset.sort_nodup _ _
    have hnd2 : (Finset.univ : Finset V).toList.Nodup := Finset.nodup_toList _
    exact (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x ↦ by simp [allVerts]
  rw [(hperm.map (fun v ↦ W.graph.degree v)).sum_eq]
  have hsum_eq : (Finset.univ.toList.map fun v ↦ W.graph.degree v).sum =
      ∑ v : V, W.graph.degree v := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsum_eq, W.graph.sum_degrees_eq_twice_card_edges, edgeCount_eq_card_edgeFinset]

/-- Algorithm 4 (`Cycle(G, k)`, `main.tex:509-541`): runs `Initialize(G, k)`, calls
`ClusterOrCycle(u)` for every `u ∈ V`, and checks every directed edge `(v, w)` at every level
`0 ≤ i < k` against pivot `u = p_i(v)` using the discovered distance and parent tables. -/
noncomputable def cycleAlgo {k : ℕ} (W : WeightedGraph V) (H : VertexHierarchy V k) :
    TimeM ℕ (Option (CycleTriplet V)) :=
  do
    let init ← initializeAlgo W H
    -- Loop 1 (`main.tex:518-526`): run `ClusterOrCycle(u)` for all `u ∈ V`.
    let searchAll : TimeM ℕ (V → ClusterSearchResult V) :=
      ⟨fun u ↦ (clusterOrCycle init u).ret,
        ∑ u : V, ((clusterOrCycle init u).time + 1)⟩
    let searchRes ← searchAll
    let best1 : Option (CycleTriplet V) :=
      (allVerts V).foldl (fun cur u ↦ pickBetter cur (searchRes u).cycleFound) none
    -- Loop 2 (`main.tex:528-539`): check `(v, w) ∈ E` and `0 ≤ i < k` with `u = p_i(v)`.
    let pairs := (allDirectedEdges init).flatMap fun e ↦
      (List.finRange k).map fun i ↦ (e.1, e.2, i)
    TimeM.tick pairs.length
    let best2 : Option (CycleTriplet V) :=
      pairs.foldl (fun cur p ↦ pickBetter cur (loop2Candidate init searchRes p.1 p.2.1 p.2.2))
        best1
    pure best2

/-- Any cycle triplet found in Loop 1 (`ClusterOrCycle(u)`) upper-bounds the output of
`cycleAlgo`. -/
private lemma cycleAlgo_le_of_loop1 {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    (u : V) {tr : CycleTriplet V}
    (htr : (clusterOrCycle (initializeAlgo W H).ret u).ret.cycleFound = some tr) :
    ∃ tr' : CycleTriplet V, (cycleAlgo W H).ret = some tr' ∧ tr'.bound ≤ tr.bound := by
  unfold cycleAlgo
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  obtain ⟨t₁, ht₁, hle₁⟩ := foldl_pickBetter_le_mem
    (fun x ↦ (clusterOrCycle (initializeAlgo W H).ret x).ret.cycleFound)
    (allVerts V) none (mem_allVerts u) htr
  obtain ⟨t₂, ht₂, hle₂⟩ := foldl_pickBetter_le_acc
    (fun p : V × V × Fin k ↦
      loop2Candidate (initializeAlgo W H).ret
        (fun x ↦ (clusterOrCycle (initializeAlgo W H).ret x).ret) p.1 p.2.1 p.2.2)
    ((allDirectedEdges (initializeAlgo W H).ret).flatMap fun e ↦
      (List.finRange k).map fun i ↦ (e.1, e.2, i))
    _ ht₁
  exact ⟨t₂, ht₂, hle₂.trans hle₁⟩

/-- Any valid candidate triplet in Loop 2 upper-bounds the output of `cycleAlgo`. -/
private lemma cycleAlgo_le_of_loop2 {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {v w : V} (hadj : W.graph.Adj v w) (i : Fin k) {tr : CycleTriplet V}
    (htr : loop2Candidate (initializeAlgo W H).ret
      (fun x ↦ (clusterOrCycle (initializeAlgo W H).ret x).ret) v w i = some tr) :
    ∃ tr' : CycleTriplet V, (cycleAlgo W H).ret = some tr' ∧ tr'.bound ≤ tr.bound := by
  have hinit := initializeAlgo_correct W H
  unfold cycleAlgo
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  have hmem : (v, w, i) ∈ (allDirectedEdges (initializeAlgo W H).ret).flatMap fun e ↦
      (List.finRange k).map fun j ↦ (e.1, e.2, j) := by
    rw [List.mem_flatMap]
    refine ⟨(v, w), (mem_allDirectedEdges hinit).mpr hadj, ?_⟩
    rw [List.mem_map]
    exact ⟨i, List.mem_finRange i, rfl⟩
  exact foldl_pickBetter_le_mem
    (fun p : V × V × Fin k ↦
      loop2Candidate (initializeAlgo W H).ret
        (fun x ↦ (clusterOrCycle (initializeAlgo W H).ret x).ret) p.1 p.2.1 p.2.2)
    _ _ hmem htr

/-- **Soundness of `cycleAlgo`** (`main.tex:507, 533-537`): whenever `cycleAlgo W H` returns a
cycle triplet `tr`, there exists a genuine simple cycle in `W.graph` of length at most
`tr.bound`. -/
theorem cycleAlgo_sound {k : ℕ} (W : WeightedGraph V) (H : VertexHierarchy V k)
    {tr : CycleTriplet V} (htr : (cycleAlgo W H).ret = some tr) :
    ∃ (v₀ : V) (c : W.graph.Walk v₀ v₀), c.IsCycle ∧ walkLength W.weight c ≤ tr.bound := by
  have hinit := initializeAlgo_correct W H
  set init := (initializeAlgo W H).ret
  set searchRes : V → ClusterSearchResult V := fun x ↦ (clusterOrCycle init x).ret
  unfold cycleAlgo at htr
  simp only [TimeM.ret_bind, TimeM.ret_pure] at htr
  rcases foldl_pickBetter_mem _ _ _ htr with hbest1 | ⟨⟨v, w, i⟩, hmem, hcand⟩
  · rcases foldl_pickBetter_mem _ _ _ hbest1 with hnone | ⟨u, _, hu_cyc⟩
    · cases hnone
    · obtain ⟨_, c, hc_cyc, hc_len⟩ := clusterOrCycle_cycle_sound hinit hu_cyc
      exact ⟨tr.snd, c, hc_cyc, hc_len⟩
  · rw [List.mem_flatMap] at hmem
    obtain ⟨⟨v', w'⟩, he_mem, hi_mem⟩ := hmem
    rw [List.mem_map] at hi_mem
    obtain ⟨j, _, heq⟩ := hi_mem
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    have hadj : W.graph.Adj v' w' := (mem_allDirectedEdges hinit).mp he_mem
    unfold loop2Candidate at hcand
    cases hpiv : init.pivot j.castSucc v' with
    | none => rw [hpiv] at hcand; cases hcand
    | some u =>
      rw [hpiv] at hcand
      dsimp only at hcand
      change (match (searchRes u).dist v', (searchRes u).dist w' with
        | some d_uv, some d_uw => _
        | _, _ => none) = some tr at hcand
      cases hdv : (searchRes u).dist v' with
      | none => rw [hdv] at hcand; cases hcand
      | some d_uv =>
        rw [hdv] at hcand
        cases hdw : (searchRes u).dist w' with
        | none => rw [hdw] at hcand; cases hcand
        | some d_uw =>
          rw [hdw] at hcand
          dsimp only at hcand
          split_ifs at hcand with hpar
          simp only [Option.some.injEq] at hcand
          subst hcand
          obtain ⟨_, hdist_spec, _, htree_paths⟩ := clusterOrCycle_tree_path hinit u
          have hv_disc : v' ∈ (searchRes u).discovered := by
            by_contra hnot
            have hnone_v : (searchRes u).dist v' = none := by
              have := hdist_spec v'
              simpa [searchRes, hnot] using this
            rw [hnone_v] at hdv; cases hdv
          have hw_disc : w' ∈ (searchRes u).discovered := by
            by_contra hnot
            have hnone_w : (searchRes u).dist w' = none := by
              have := hdist_spec w'
              simpa [searchRes, hnot] using this
            rw [hnone_w] at hdw; cases hdw
          have hd_uv_eq : d_uv = vertexDist W.graph W.weight u v' := by
            have hsome_v : (searchRes u).dist v' = some (vertexDist W.graph W.weight u v') := by
              have := hdist_spec v'
              simpa [searchRes, hv_disc] using this
            exact Option.some.inj (hdv.symm.trans hsome_v)
          have hd_uw_eq : d_uw = vertexDist W.graph W.weight u w' := by
            have hsome_w : (searchRes u).dist w' = some (vertexDist W.graph W.weight u w') := by
              have := hdist_spec w'
              simpa [searchRes, hw_disc] using this
            exact Option.some.inj (hdw.symm.trans hsome_w)
          obtain ⟨p₁, hp₁_path, hp₁_len, hp₁_last⟩ := htree_paths v' hv_disc
          obtain ⟨p₂, hp₂_path, hp₂_len, hp₂_last⟩ := htree_paths w' hw_disc
          have hnot₁ : s(v', w') ∉ p₁.edges :=
            not_mem_edges_of_isPath_last_ne hp₁_path fun a ha q₀ heq hcontra ↦
              hpar.1 (hcontra ▸ hp₁_last a ha q₀ heq)
          have hnot₂ : s(v', w') ∉ p₂.edges := by
            rw [Sym2.eq_swap]
            exact not_mem_edges_of_isPath_last_ne hp₂_path fun a ha q₀ heq hcontra ↦
              hpar.2 (hcontra ▸ hp₂_last a ha q₀ heq)
          obtain ⟨c, hc_cyc, hc_len, _⟩ :=
            exists_cycle_of_two_paths_and_edge hadj p₁ p₂ hnot₁ hnot₂
          exact ⟨w', c, hc_cyc, by linarith⟩

/-- Deterministic running time of `cycleAlgo W H` for any fixed hierarchy `H`:
`O((m + kn + ∑ u |CL_V(u)|) log n + km)`. -/
theorem cycleAlgo_time_le {k : ℕ} (W : WeightedGraph V) (H : VertexHierarchy V k) :
    (cycleAlgo W H).time ≤
      10 * ((edgeCount W.graph + k * Fintype.card V) * logBound (Fintype.card V) +
        k * edgeCount W.graph) +
      32 * (∑ u : V, (clusterVertices W H u).card) * logBound (Fintype.card V) +
      Fintype.card V + 2 * k * edgeCount W.graph := by
  have hinit := initializeAlgo_correct W H
  have hinit_tm := initializeAlgo_time_le W H
  unfold cycleAlgo
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  have hloop1 : (∑ u : V, ((clusterOrCycle (initializeAlgo W H).ret u).time + 1)) ≤
      32 * (∑ u : V, (clusterVertices W H u).card) * logBound (Fintype.card V) +
        Fintype.card V := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    have hsum : (∑ u : V, (clusterOrCycle (initializeAlgo W H).ret u).time) ≤
        ∑ u : V, 32 * (clusterVertices W H u).card * logBound (Fintype.card V) :=
      Finset.sum_le_sum fun u _ ↦ clusterOrCycle_time_le hinit u
    have hfac : (∑ u : V, 32 * (clusterVertices W H u).card * logBound (Fintype.card V)) =
        32 * (∑ u : V, (clusterVertices W H u).card) * logBound (Fintype.card V) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    omega
  have hloop2 : ((allDirectedEdges (initializeAlgo W H).ret).flatMap fun e ↦
      (List.finRange k).map fun i ↦ (e.1, e.2, i)).length = 2 * k * edgeCount W.graph := by
    rw [List.length_flatMap]
    have hconst : (allDirectedEdges (initializeAlgo W H).ret).map
        (fun e ↦ ((List.finRange k).map fun i ↦ (e.1, e.2, i)).length) =
        List.replicate (allDirectedEdges (initializeAlgo W H).ret).length k := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        simp
    rw [hconst, List.sum_replicate, smul_eq_mul, length_allDirectedEdges hinit]
    ring
  rw [hloop2]
  omega

/-- **Lemma `L-Cycle-Correct-Small`** (`main.tex:548-570`):
Let `C` be a cycle of length `g` with `M(C) ≤ g / 3`, and let `0 ≤ i < k`. If there exists
`w ∈ A_i` with `δ(w, C) ≤ (2i / 3) g`, then either `cycleAlgo` finds a cycle of length at most
`(4(i + 1) / 3) g`, or there exists `w' ∈ A_{i+1}` with `δ(w', C) ≤ (2(i + 1) / 3) g`. -/
theorem cycleAlgo_correct_small_step {k : ℕ} (W : WeightedGraph V) (H : VertexHierarchy V k)
    {v₀ : V} {c : W.graph.Walk v₀ v₀} (hc : c.IsCycle)
    (hM : maxEdgeWeight W c ≤ walkLength W.weight c / 3)
    (i : Fin k) {w y : V} (hw : w ∈ H.sets i.castSucc) (hy : y ∈ c.support)
    (hdist : vertexDist W.graph W.weight w y ≤ (2 * (i.val : ℝ) / 3) * walkLength W.weight c) :
    (∃ tr : CycleTriplet V,
      (cycleAlgo W H).ret = some tr ∧
      tr.bound ≤ (4 * ((i.val : ℝ) + 1) / 3) * walkLength W.weight c) ∨
    (∃ w' ∈ H.sets i.succ, ∃ z ∈ c.support,
      vertexDist W.graph W.weight w' z ≤
        (2 * ((i.val : ℝ) + 1) / 3) * walkLength W.weight c) := by
  classical
  set g := walkLength W.weight c
  have hg_pos : 0 < g := walkLength_pos_of_isCycle hc
  by_cases hclose : ∃ x ∈ c.support,
      distToSet W (H.sets i.succ) x ≤ (((2 * ((i.val : ℝ) + 1) / 3) * g : ℝ) : WithTop ℝ)
  · right
    obtain ⟨x, hx, hdx⟩ := hclose
    have hne : (H.sets i.succ).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, distToSet_empty] at hdx
      exact absurd hdx (not_le.mpr (WithTop.coe_lt_top _))
    obtain ⟨w', hw', hweq⟩ := exists_mem_distToSet_eq (W := W) hne x
    rw [← hweq, WithTop.coe_le_coe, vertexDist_comm] at hdx
    exact ⟨w', hw', x, hx, hdx⟩
  · left
    push Not at hclose
    -- Show `w ∉ A_{i+1}`, so `H.level w = i`.
    have hw_not_succ : w ∉ H.sets i.succ := by
      intro hwin
      have h1 : distToSet W (H.sets i.succ) y ≤ (vertexDist W.graph W.weight y w : WithTop ℝ) :=
        distToSet_le_of_mem hwin
      have h2 := hclose y hy
      have h3 := lt_of_lt_of_le h2 h1
      rw [WithTop.coe_lt_coe, vertexDist_comm] at h3
      linarith
    have hlev : H.level w = i :=
      (VertexHierarchy.level_eq_iff H w i).mpr ⟨hw, hw_not_succ⟩
    set r : ℝ := (2 * (i.val : ℝ) / 3) * g
    set R : ℝ := (2 * ((i.val : ℝ) + 1) / 3) * g
    have hy_ball : y ∈ ballVertices W w r := mem_ballVertices_iff.mpr hdist
    have hsub_ball := (cycle_subset_ballGraph hc hy hy_ball).1
    have hrad_le : r + (g + maxEdgeWeight W c) / 2 ≤ R := by
      dsimp only [r, R]
      linarith
    -- Every edge of `c` belongs to `CL_{≤R}(w)`.
    have hc_in_clBall : ∀ e ∈ c.edges, e ∈ (clusterBallGraph W H w R).edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab_ball : (ballGraph W w R).Adj a b :=
          ballGraph_mono w hrad_le (hsub_ball a b he)
        have ha_sup : a ∈ c.support := Walk.fst_mem_support_of_mem_edges c he
        have hb_sup : b ∈ c.support := Walk.snd_mem_support_of_mem_edges c he
        have ha_far : (R : WithTop ℝ) < distToSet W (H.sets (H.level w).succ) a := by
          rw [hlev]; exact hclose a ha_sup
        have hb_far : (R : WithTop ℝ) < distToSet W (H.sets (H.level w).succ) b := by
          rw [hlev]; exact hclose b hb_sup
        obtain ⟨hadj, hde⟩ := ballGraph_adj_iff.mp hab_ball
        rw [distToEdge_mk] at hde
        rw [SimpleGraph.mem_edgeSet, clusterBallGraph_adj_iff]
        rcases le_total (vertexDist W.graph W.weight w a) (vertexDist W.graph W.weight w b)
          with hle | hle
        · rw [min_eq_left hle] at hde
          left
          exact ⟨isClusterDart_iff.mpr
            ⟨hadj, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hde) hb_far⟩, hde⟩
        · rw [min_eq_right hle] at hde
          have hsym : W.weight s(b, a) = W.weight s(a, b) := by rw [Sym2.eq_swap]
          right
          exact ⟨isClusterDart_iff.mpr
            ⟨hadj.symm, lt_of_le_of_lt (WithTop.coe_le_coe.mpr (by linarith)) ha_far⟩,
            by linarith⟩
    have hcl_cyc : ¬ (clusterBallGraph W H w R).IsAcyclic := by
      intro hacyc
      exact hacyc (c.transfer (clusterBallGraph W H w R) hc_in_clBall)
        ((Walk.isCycle_transfer hc_in_clBall).mpr hc)
    have hinit := initializeAlgo_correct W H
    obtain ⟨tr, htr, _, hbound_le, _⟩ := clusterOrCycle_ball_cycle hinit (u := w) hcl_cyc
    obtain ⟨tr', htr', hle'⟩ := cycleAlgo_le_of_loop1 w htr
    exact ⟨tr', htr', by dsimp only [R] at hbound_le; linarith⟩

/-- **Lemma `L-Cycle-Correct-Small-2`** (`main.tex:574-584`):
Induction on `0 ≤ i < k` when `M(C) ≤ g / 3`. -/
theorem cycleAlgo_correct_small_ind {k : ℕ} (W : WeightedGraph V) (H : VertexHierarchy V k)
    {v₀ : V} {c : W.graph.Walk v₀ v₀} (hc : c.IsCycle)
    (hM : maxEdgeWeight W c ≤ walkLength W.weight c / 3)
    (i : Fin k) :
    (∃ tr : CycleTriplet V,
      (cycleAlgo W H).ret = some tr ∧
      tr.bound ≤ (4 * ((i.val : ℝ) + 1) / 3) * walkLength W.weight c) ∨
    (∃ w' ∈ H.sets i.succ, ∃ z ∈ c.support,
      vertexDist W.graph W.weight w' z ≤
        (2 * ((i.val : ℝ) + 1) / 3) * walkLength W.weight c) := by
  have hg_pos : 0 < walkLength W.weight c := walkLength_pos_of_isCycle hc
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero =>
    have h0 : (⟨0, hm⟩ : Fin k).castSucc = 0 := by ext; rfl
    have hv0_mem : v₀ ∈ H.sets (⟨0, hm⟩ : Fin k).castSucc := by
      rw [h0]; exact H.mem_sets_zero v₀
    have hdist0 : vertexDist W.graph W.weight v₀ v₀ ≤
        (2 * ((0 : ℕ) : ℝ) / 3) * walkLength W.weight c := by
      rw [vertexDist_self W.weight_nonneg]; simp
    exact cycleAlgo_correct_small_step W H hc hM ⟨0, hm⟩ hv0_mem (Walk.start_mem_support c) hdist0
  | succ m ih =>
    rcases ih (Nat.lt_of_succ_lt hm) with ⟨tr, htr, hle⟩ | ⟨w, hw, y, hy, hdist⟩
    · left
      refine ⟨tr, htr, hle.trans ?_⟩
      have hcast : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      linarith
    · have hsucc_eq : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin k).succ =
          (⟨m + 1, hm⟩ : Fin k).castSucc := by ext; rfl
      rw [hsucc_eq] at hw
      have hdist' : vertexDist W.graph W.weight w y ≤
          (2 * ((m + 1 : ℕ) : ℝ) / 3) * walkLength W.weight c := by
        simpa [Nat.cast_add, Nat.cast_one] using hdist
      exact cycleAlgo_correct_small_step W H hc hM ⟨m + 1, hm⟩ hw hy hdist'

/-- **Corollary `cor:cycle_correct_small`** (`main.tex:588-595`):
If `C` is a cycle of length `g` with `M(C) ≤ g / 3`, then `cycleAlgo` returns a cycle witness
with `bound ≤ (4k / 3) g` (hence reconstructs a simple cycle of length at most `(4k / 3) g`). -/
theorem cycleAlgo_correct_small {k : ℕ} (W : WeightedGraph V) (H : VertexHierarchy V k)
    {v₀ : V} {c : W.graph.Walk v₀ v₀} (hc : c.IsCycle)
    (hM : maxEdgeWeight W c ≤ walkLength W.weight c / 3) :
    ∃ tr : CycleTriplet V,
      (cycleAlgo W H).ret = some tr ∧
      tr.bound ≤ (4 * (k : ℝ) / 3) * walkLength W.weight c := by
  have hk : 1 ≤ k := H.hk
  let iLast : Fin k := ⟨k - 1, by omega⟩
  rcases cycleAlgo_correct_small_ind W H hc hM iLast with ⟨tr, htr, hle⟩ | ⟨w', hw', _⟩
  · refine ⟨tr, htr, ?_⟩
    have hcast : ((iLast.val : ℝ) + 1) = (k : ℝ) := by
      dsimp only [iLast]
      have : (k - 1 : ℕ) + 1 = k := by omega
      exact_mod_cast this
    rwa [hcast] at hle
  · exfalso
    have hlast_eq : iLast.succ = Fin.last k := by
      ext; dsimp [iLast]; omega
    rw [hlast_eq, H.sets_last] at hw'
    exact Finset.notMem_empty w' hw'

omit [Fintype V] [LinearOrder V] in
/-- Helper for `cycleAlgo_correct_big_step`: given a path `q` from `a` to `u'` with
`δ(p, a) + walkLength q ≤ R` and `(R : WithTop ℝ) < distToSet W (H.sets (H.level p).succ) u'`,
every edge of `q` belongs to `CL_{≤R}(p)`. -/
private lemma path_edges_in_clusterBall {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {p u' : V} {R : ℝ}
    (hu'_far : (R : WithTop ℝ) < distToSet W (H.sets (H.level p).succ) u') :
    ∀ {a : V} (q : W.graph.Walk a u'),
      vertexDist W.graph W.weight p a + walkLength W.weight q ≤ R →
      ∀ e ∈ q.edges, e ∈ (clusterBallGraph W H p R).edgeSet := by
  intro a q hle
  induction q with
  | nil => intro e he; simp at he
  | @cons s t u' hadj q' ih =>
    rw [walkLength_cons] at hle
    have hq'_nn : 0 ≤ walkLength W.weight q' := walkLength_nonneg W.weight W.weight_nonneg q'
    have hkey_le : vertexDist W.graph W.weight p s + W.weight s(s, t) ≤ R := by linarith
    have hdart_st : IsClusterDart W H p s t := by
      refine isClusterDart_iff.mpr ⟨hadj, ?_⟩
      rw [lt_distToSet_iff]
      intro z hz
      rw [lt_distToSet_iff] at hu'_far
      have h1 := hu'_far z hz
      have h2 := vertexDist_triangle W.weight_nonneg (W.connected u' t) (W.connected t z)
      have h3 : vertexDist W.graph W.weight u' t ≤ walkLength W.weight q' := by
        rw [vertexDist_comm]
        exact vertexDist_le W.weight_nonneg q'
      linarith
    intro e he
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hmem
    · rw [SimpleGraph.mem_edgeSet, clusterBallGraph_adj_iff]
      exact Or.inl ⟨hdart_st, hkey_le⟩
    · have ht_le : vertexDist W.graph W.weight p t + walkLength W.weight q' ≤ R := by
        have htri := vertexDist_triangle W.weight_nonneg (W.connected p s) (W.connected s t)
        have hstep := vertexDist_adj_le W.weight_nonneg hadj
        linarith
      exact ih hu'_far ht_le e hmem

/-- **Lemma `L-Cycle-Correct-Big`** (`main.tex:601-671`):
Let `C` be a cycle of length `g` with `M(C) > g / 3` and heaviest edge `(u, u') ∈ C`
(`ℓ(u, u') = M(C)`), and let `0 ≤ i < k`. If
`min(δ(u, A_i), δ(u', A_i)) ≤ i (g - M(C))`, then either `cycleAlgo` finds a cycle of length at
most `(4(i + 1) / 3) g`, or `min(δ(u, A_{i+1}), δ(u', A_{i+1})) ≤ (i + 1)(g - M(C))`. -/
theorem cycleAlgo_correct_big_step {k : ℕ} (W : WeightedGraph V) (H : VertexHierarchy V k)
    {v₀ u u' : V} {c : W.graph.Walk v₀ v₀} (hc : c.IsCycle)
    (hM : walkLength W.weight c / 3 < maxEdgeWeight W c)
    (he : s(u, u') ∈ c.edges) (hw : W.weight s(u, u') = maxEdgeWeight W c)
    (i : Fin k)
    (hmin : min (distToSet W (H.sets i.castSucc) u) (distToSet W (H.sets i.castSucc) u') ≤
      (((i.val : ℝ) * (walkLength W.weight c - maxEdgeWeight W c) : ℝ) : WithTop ℝ)) :
    (∃ tr : CycleTriplet V,
      (cycleAlgo W H).ret = some tr ∧
      tr.bound ≤ (4 * ((i.val : ℝ) + 1) / 3) * walkLength W.weight c) ∨
    min (distToSet W (H.sets i.succ) u) (distToSet W (H.sets i.succ) u') ≤
      ((((i.val : ℝ) + 1) * (walkLength W.weight c - maxEdgeWeight W c) : ℝ) : WithTop ℝ) := by
  classical
  set g := walkLength W.weight c
  set M := maxEdgeWeight W c
  have hg_pos : 0 < g := walkLength_pos_of_isCycle hc
  have hM_lt_g : M < g := maxEdgeWeight_lt_walkLength hc
  have hgM_pos : 0 < g - M := sub_pos.mpr hM_lt_g
  set R : ℝ := ((i.val : ℝ) + 1) * (g - M)
  by_cases hnext : min (distToSet W (H.sets i.succ) u) (distToSet W (H.sets i.succ) u') ≤
      (R : WithTop ℝ)
  · exact Or.inr hnext
  · left
    push Not at hnext
    have hu_far : (R : WithTop ℝ) < distToSet W (H.sets i.succ) u := (lt_min_iff.mp hnext).1
    have hu'_far : (R : WithTop ℝ) < distToSet W (H.sets i.succ) u' := (lt_min_iff.mp hnext).2
    -- WLOG reduce to the endpoint `x ∈ {u, u'}` with `δ(x, A_i) ≤ δ(y, A_i)`.
    suffices hsym : ∀ (x y : V),
        s(x, y) ∈ c.edges → W.weight s(x, y) = M →
        distToSet W (H.sets i.castSucc) x ≤ distToSet W (H.sets i.castSucc) y →
        distToSet W (H.sets i.castSucc) x ≤ (((i.val : ℝ) * (g - M) : ℝ) : WithTop ℝ) →
        (R : WithTop ℝ) < distToSet W (H.sets i.succ) x →
        (R : WithTop ℝ) < distToSet W (H.sets i.succ) y →
        ∃ tr : CycleTriplet V,
          (cycleAlgo W H).ret = some tr ∧
          tr.bound ≤ (4 * ((i.val : ℝ) + 1) / 3) * g by
      rcases le_total (distToSet W (H.sets i.castSucc) u) (distToSet W (H.sets i.castSucc) u')
        with hle | hle
      · rw [min_eq_left hle] at hmin
        exact hsym u u' he hw hle hmin hu_far hu'_far
      · rw [min_eq_right hle] at hmin
        have he' : s(u', u) ∈ c.edges := by rwa [Sym2.eq_swap]
        have hw' : W.weight s(u', u) = M := by rw [Sym2.eq_swap]; exact hw
        exact hsym u' u he' hw' hle hmin hu'_far hu_far
    intro x y hxy_mem hxy_w hdx_le_dy hdx_le hx_far hy_far
    have hxy_adj : W.graph.Adj x y := c.edges_subset_edgeSet hxy_mem
    have hAi_ne : (H.sets i.castSucc).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, distToSet_empty] at hdx_le
      exact absurd hdx_le (not_le.mpr (WithTop.coe_lt_top _))
    have hinit := initializeAlgo_correct W H
    set init := (initializeAlgo W H).ret
    have hpiv_some : (init.pivot i.castSucc x).isSome := hinit.pivot_isSome i.castSucc hAi_ne x
    rcases Option.isSome_iff_exists.mp hpiv_some with ⟨p, hpiv⟩
    obtain ⟨hp_in, hp_dist_top⟩ := hinit.pivot_spec i.castSucc x p hpiv
    rw [hinit.dist_eq] at hp_dist_top
    have hpx_le : vertexDist W.graph W.weight p x ≤ (i.val : ℝ) * (g - M) := by
      rw [← hp_dist_top, WithTop.coe_le_coe] at hdx_le
      exact hdx_le
    -- Prove `p ∉ A_{i+1}`, so `H.level p = i`.
    have hp_not_succ : p ∉ H.sets i.succ := by
      intro hpin
      have h1 : distToSet W (H.sets i.succ) x ≤ (vertexDist W.graph W.weight x p : WithTop ℝ) :=
        distToSet_le_of_mem hpin
      have h2 := lt_of_lt_of_le hx_far h1
      rw [WithTop.coe_lt_coe, vertexDist_comm] at h2
      dsimp only [R] at h2
      linarith
    have hlev_p : H.level p = i :=
      (VertexHierarchy.level_eq_iff H p i).mpr ⟨hp_in, hp_not_succ⟩
    -- Case split on whether `CL_{≤R}(p)` already contains a cycle (`main.tex:617`).
    by_cases hcyc_ball : ¬ (clusterBallGraph W H p R).IsAcyclic
    · obtain ⟨tr, htr, _, hbound_le, _⟩ := clusterOrCycle_ball_cycle hinit (u := p) hcyc_ball
      obtain ⟨tr', htr', hle'⟩ := cycleAlgo_le_of_loop1 p htr
      refine ⟨tr', htr', hle'.trans (hbound_le.trans ?_)⟩
      dsimp only [R]
      have hi_nn : (0 : ℝ) ≤ (i.val : ℝ) + 1 := by positivity
      nlinarith
    · -- `CL_{≤R}(p)` is acyclic!
      push Not at hcyc_ball
      -- Obtain `C'(x, y)` of length `g - M` avoiding `s(x, y)`.
      obtain ⟨q_xy, hq_path, hq_not_xy, _, hq_len_eq⟩ :=
        exists_isPath_of_cycle_remove_edge hc hxy_mem
      have hq_len : walkLength W.weight q_xy = g - M := by linarith
      have hd_xy_le : vertexDist W.graph W.weight x y ≤ g - M := by
        rw [← hq_len]; exact vertexDist_le W.weight_nonneg q_xy
      have hpy_le : vertexDist W.graph W.weight p y ≤ R := by
        have htri := vertexDist_triangle W.weight_nonneg (W.connected p x) (W.connected x y)
        dsimp only [R]; linarith
      have hpx_le_R : vertexDist W.graph W.weight p x ≤ R := by
        dsimp only [R]; linarith
      have hx_cl : x ∈ clusterVertices W H p := by
        rw [mem_clusterVertices_iff, hlev_p]
        exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hpx_le_R) hx_far
      have hy_cl : y ∈ clusterVertices W H p := by
        rw [mem_clusterVertices_iff, hlev_p]
        exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hpy_le) hy_far
      -- Prove `ClusterOrCycle(p)` discovers both `x` and `y` with exact distances.
      have hboth_disc :
          (clusterOrCycle init p).ret.dist x = some (vertexDist W.graph W.weight p x) ∧
          (clusterOrCycle init p).ret.dist y = some (vertexDist W.graph W.weight p y) := by
        by_cases hcl_acyc : (clusterGraph W H p).IsAcyclic
        · have hac := (clusterOrCycle_acyclic hinit hcl_acyc).2.2
          exact ⟨hac x hx_cl, hac y hy_cl⟩
        · obtain ⟨r, hr⟩ := exists_isMinClusterCycleRadius hcl_acyc
          obtain ⟨_, hr_cyc, hr_open⟩ := isMinClusterCycleRadius_iff.mp hr
          have hR_lt_r : R < r := by
            by_contra hle
            exact hr_cyc (hcyc_ball.anti (clusterBallGraph_mono p (not_lt.mp hle)))
          have hcov := clusterOrCycle_openBall_covered hinit hr_open
          exact ⟨(hcov x hx_cl (lt_of_le_of_lt hpx_le_R hR_lt_r)).2,
            (hcov y hy_cl (lt_of_le_of_lt hpy_le hR_lt_r)).2⟩
      -- Prove `π(p, x) ≠ some y` (`main.tex:635-636`).
      have hpar_x : (clusterOrCycle init p).ret.parent x ≠ some y := by
        intro hpar
        obtain ⟨_, _, _, hdist_eq⟩ := clusterOrCycle_parent_spec hinit hpar
        have hpy_lt_px : vertexDist W.graph W.weight p y < vertexDist W.graph W.weight p x := by
          linarith [W.weight_pos hxy_adj.symm]
        have hdy_le_py : distToSet W (H.sets i.castSucc) y ≤
            (vertexDist W.graph W.weight p y : WithTop ℝ) := by
          rw [vertexDist_comm]; exact distToSet_le_of_mem hp_in
        have hcontra := lt_of_le_of_lt (hdx_le_dy.trans hdy_le_py)
          (WithTop.coe_lt_coe.mpr hpy_lt_px)
        rw [hp_dist_top] at hcontra
        exact lt_irrefl _ hcontra
      -- Prove `π(p, y) ≠ some x` (`main.tex:638-666`).
      have hpar_y : (clusterOrCycle init p).ret.parent y ≠ some x := by
        intro hpar
        obtain ⟨_, _, hdart_xy, hdist_eq⟩ := clusterOrCycle_parent_spec hinit hpar
        have hxy_in_ball : (clusterBallGraph W H p R).Adj x y :=
          clusterBallGraph_adj_iff.mpr (Or.inl ⟨hdart_xy, by linarith⟩)
        have hq_in_ball : ∀ e ∈ q_xy.edges, e ∈ (clusterBallGraph W H p R).edgeSet :=
          path_edges_in_clusterBall (hlev_p.symm ▸ hy_far) q_xy (by dsimp only [R]; linarith)
        let q_ball : (clusterBallGraph W H p R).Walk x y :=
          q_xy.transfer (clusterBallGraph W H p R) hq_in_ball
        have hq_ball_path : q_ball.IsPath := Walk.IsPath.transfer hq_in_ball hq_path
        have hq_ball_not : s(y, x) ∉ q_ball.edges := by
          rw [Walk.edges_transfer, Sym2.eq_swap]
          exact hq_not_xy
        exact hcyc_ball (Walk.cons hxy_in_ball.symm q_ball)
          ((Walk.cons_isCycle_iff q_ball hxy_in_ball.symm).mpr ⟨hq_ball_path, hq_ball_not⟩)
      -- Loop 2 considers directed edge `(x, y)` at level `i` with pivot `p = p_i(x)`!
      have hcand : loop2Candidate init (fun z ↦ (clusterOrCycle init z).ret) x y i =
          some ⟨p, x, y, vertexDist W.graph W.weight p x + W.weight s(x, y) +
            vertexDist W.graph W.weight p y⟩ := by
        unfold loop2Candidate
        rw [hpiv]
        dsimp only
        rw [hboth_disc.1, hboth_disc.2]
        simp [hpar_x, hpar_y]
      obtain ⟨tr', htr', hle'⟩ := cycleAlgo_le_of_loop2 hxy_adj i hcand
      refine ⟨tr', htr', hle'.trans ?_⟩
      dsimp only
      have hi_nn : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      have h2i_bound : vertexDist W.graph W.weight p x + W.weight s(x, y) +
          vertexDist W.graph W.weight p y ≤ 2 * (i.val : ℝ) * (g - M) + g := by
        dsimp only [R] at hpy_le
        linarith
      nlinarith

/-- **Lemma `L-Cycle-Correct-Big-2`** (`main.tex:677-693`):
Induction on `0 ≤ i < k` when `M(C) > g / 3`. -/
theorem cycleAlgo_correct_big_ind {k : ℕ} (W : WeightedGraph V) (H : VertexHierarchy V k)
    {v₀ u u' : V} {c : W.graph.Walk v₀ v₀} (hc : c.IsCycle)
    (hM : walkLength W.weight c / 3 < maxEdgeWeight W c)
    (he : s(u, u') ∈ c.edges) (hw : W.weight s(u, u') = maxEdgeWeight W c)
    (i : Fin k) :
    (∃ tr : CycleTriplet V,
      (cycleAlgo W H).ret = some tr ∧
      tr.bound ≤ (4 * ((i.val : ℝ) + 1) / 3) * walkLength W.weight c) ∨
    min (distToSet W (H.sets i.succ) u) (distToSet W (H.sets i.succ) u') ≤
      ((((i.val : ℝ) + 1) * (walkLength W.weight c - maxEdgeWeight W c) : ℝ) : WithTop ℝ) := by
  have hg_pos : 0 < walkLength W.weight c := walkLength_pos_of_isCycle hc
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero =>
    have h0 : (⟨0, hm⟩ : Fin k).castSucc = 0 := by ext; rfl
    have hmin0 : min (distToSet W (H.sets (⟨0, hm⟩ : Fin k).castSucc) u)
        (distToSet W (H.sets (⟨0, hm⟩ : Fin k).castSucc) u') ≤
        ((((0 : ℕ) : ℝ) * (walkLength W.weight c - maxEdgeWeight W c) : ℝ) : WithTop ℝ) := by
      rw [h0, distToSet_self_eq_zero (H.mem_sets_zero u),
        distToSet_self_eq_zero (H.mem_sets_zero u')]
      simp
    exact cycleAlgo_correct_big_step W H hc hM he hw ⟨0, hm⟩ hmin0
  | succ m ih =>
    rcases ih (Nat.lt_of_succ_lt hm) with ⟨tr, htr, hle⟩ | hmin_m
    · left
      refine ⟨tr, htr, hle.trans ?_⟩
      have hcast : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      linarith
    · have hsucc_eq : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin k).succ =
          (⟨m + 1, hm⟩ : Fin k).castSucc := by ext; rfl
      rw [hsucc_eq] at hmin_m
      have hmin' : min (distToSet W (H.sets (⟨m + 1, hm⟩ : Fin k).castSucc) u)
          (distToSet W (H.sets (⟨m + 1, hm⟩ : Fin k).castSucc) u') ≤
          ((((m + 1 : ℕ) : ℝ) * (walkLength W.weight c - maxEdgeWeight W c) : ℝ) : WithTop ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hmin_m
      exact cycleAlgo_correct_big_step W H hc hM he hw ⟨m + 1, hm⟩ hmin'

/-- **Corollary `cor:cycle_correct_big`** (`main.tex:697-706`):
If `C` is a cycle of length `g` with `M(C) > g / 3`, then `cycleAlgo` returns a cycle witness
with `bound ≤ (4k / 3) g`. -/
theorem cycleAlgo_correct_big {k : ℕ} (W : WeightedGraph V) (H : VertexHierarchy V k)
    {v₀ : V} {c : W.graph.Walk v₀ v₀} (hc : c.IsCycle)
    (hM : walkLength W.weight c / 3 < maxEdgeWeight W c) :
    ∃ tr : CycleTriplet V,
      (cycleAlgo W H).ret = some tr ∧
      tr.bound ≤ (4 * (k : ℝ) / 3) * walkLength W.weight c := by
  have hk : 1 ≤ k := H.hk
  obtain ⟨u, u', _, he, hw⟩ := exists_adj_mem_edges_weight_eq_maxEdgeWeight hc
  let iLast : Fin k := ⟨k - 1, by omega⟩
  rcases cycleAlgo_correct_big_ind W H hc hM he hw iLast with ⟨tr, htr, hle⟩ | hmin_last
  · refine ⟨tr, htr, ?_⟩
    have hcast : ((iLast.val : ℝ) + 1) = (k : ℝ) := by
      dsimp only [iLast]
      have : (k - 1 : ℕ) + 1 = k := by omega
      exact_mod_cast this
    rwa [hcast] at hle
  · exfalso
    have hlast_eq : iLast.succ = Fin.last k := by
      ext; dsimp [iLast]; omega
    rw [hlast_eq, H.sets_last, distToSet_empty, distToSet_empty, min_self] at hmin_last
    exact absurd hmin_last (not_le.mpr (WithTop.coe_lt_top _))

/-- Combined worst-case correctness of `cycleAlgo` for ANY vertex hierarchy `H`: on any graph
containing a cycle, `cycleAlgo W H` ALWAYS outputs a cycle witness reconstructing a simple cycle
of length at most `(4k / 3) * weightedGirth W`. -/
theorem cycleAlgo_correct {k : ℕ} (W : WeightedGraph V) (H : VertexHierarchy V k)
    (hcyc : ¬ W.graph.IsAcyclic) :
    ∃ tr : CycleTriplet V,
      (cycleAlgo W H).ret = some tr ∧
      tr.bound ≤ (4 * (k : ℝ) / 3) * weightedGirth W ∧
      ∃ (v₀ : V) (c : W.graph.Walk v₀ v₀),
        c.IsCycle ∧ walkLength W.weight c ≤ (4 * (k : ℝ) / 3) * weightedGirth W := by
  obtain ⟨v₀, c, hsc, hlen⟩ := exists_isShortestCycle_eq_weightedGirth (W := W) hcyc
  have htr_ex : ∃ tr : CycleTriplet V,
      (cycleAlgo W H).ret = some tr ∧
      tr.bound ≤ (4 * (k : ℝ) / 3) * weightedGirth W := by
    rw [← hlen]
    by_cases hM : maxEdgeWeight W c ≤ walkLength W.weight c / 3
    · exact cycleAlgo_correct_small W H hsc.1 hM
    · exact cycleAlgo_correct_big W H hsc.1 (not_le.mp hM)
  obtain ⟨tr, htr, hle⟩ := htr_ex
  obtain ⟨v₁, c₁, hc₁, hc₁_len⟩ := cycleAlgo_sound W H htr
  exact ⟨tr, htr, hle, v₁, c₁, hc₁, hc₁_len.trans hle⟩

/-- Expected running time of `cycleAlgo W H` when `H` is sampled from the Thorup–Zwick hierarchy
distribution `levelAssignPMF`. -/
noncomputable def expectedCycleAlgoTime (W : WeightedGraph V) (k : ℕ) (hk : 1 ≤ k) : ℝ :=
  ∑ f : V → Fin k,
    assignProb (samplingProb (Fintype.card V) k) k f *
      ((cycleAlgo W (hierarchyOfLevels hk f)).time : ℝ)

/-- **Lemma `L-Cycle-Running-Time`** (`main.tex:723-732`):
The expected running time of `Cycle(G, k)` is `O((m + k n^{1+1/k}) log n + k m)`. -/
theorem cycleAlgo_expected_time_le (W : WeightedGraph V) (k : ℕ) (hk : 1 ≤ k) :
    expectedCycleAlgoTime W k hk ≤
      43 * (((edgeCount W.graph : ℝ) +
          (k : ℝ) * (Fintype.card V : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ))) *
            (logBound (Fintype.card V) : ℝ) +
        (k : ℝ) * (edgeCount W.graph : ℝ)) := by
  have : Nonempty V := W.connected.nonempty
  set n : ℕ := Fintype.card V
  set m : ℕ := edgeCount W.graph
  set L : ℕ := logBound n
  set p : ℝ := samplingProb n k
  have hn_pos : 0 < n := Fintype.card_pos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast one_le_logBound n
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp0 : 0 ≤ p := (samplingProb_pos hn_pos).le
  have hp1 : p ≤ 1 := samplingProb_le_one hn_pos
  have hprob_sum : ∑ f : V → Fin k, assignProb p k f = 1 := sum_assignProb p hk
  -- Pointwise bound for every hierarchy `f : V → Fin k`.
  set C0 : ℝ :=
    10 * (((m : ℝ) + (k : ℝ) * (n : ℝ)) * (L : ℝ) + (k : ℝ) * (m : ℝ)) +
      (n : ℝ) + 2 * (k : ℝ) * (m : ℝ)
  have hpt : ∀ f : V → Fin k,
      ((cycleAlgo W (hierarchyOfLevels hk f)).time : ℝ) ≤
        C0 + 32 * (L : ℝ) *
          (∑ u : V, ((clusterVertices W (hierarchyOfLevels hk f) u).card : ℝ)) := by
    intro f
    have hnat := cycleAlgo_time_le W (hierarchyOfLevels hk f)
    have hreal : ((cycleAlgo W (hierarchyOfLevels hk f)).time : ℝ) ≤
        ((10 * ((m + k * n) * L + k * m) +
          32 * (∑ u : V, (clusterVertices W (hierarchyOfLevels hk f) u).card) * L +
          n + 2 * k * m : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hreal
    dsimp only [C0]
    linarith
  have hsum_le : expectedCycleAlgoTime W k hk ≤
      C0 + 32 * (L : ℝ) * expectedClusterSizeSum W k hk := by
    unfold expectedCycleAlgoTime
    calc (∑ f : V → Fin k,
            assignProb p k f * ((cycleAlgo W (hierarchyOfLevels hk f)).time : ℝ))
        ≤ ∑ f : V → Fin k,
            assignProb p k f *
              (C0 + 32 * (L : ℝ) *
                (∑ u : V, ((clusterVertices W (hierarchyOfLevels hk f) u).card : ℝ))) := by
          refine Finset.sum_le_sum fun f _ ↦
            mul_le_mul_of_nonneg_left (hpt f) (assignProb_nonneg hp0 hp1 f)
      _ = (∑ f : V → Fin k, assignProb p k f) * C0 +
          32 * (L : ℝ) *
            (∑ f : V → Fin k, assignProb p k f *
              (∑ u : V, ((clusterVertices W (hierarchyOfLevels hk f) u).card : ℝ))) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ ↦ by ring
      _ = C0 + 32 * (L : ℝ) * expectedClusterSizeSum W k hk := by
          rw [hprob_sum, one_mul, expectedClusterSizeSum_eq]
  have htz := expected_sum_clusterVertices_le W k hk
  have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) := by
    have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      Real.one_le_rpow hn_ge1 (by positivity)
    rw [Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ)), Real.rpow_one]
    nlinarith
  have hkn_le : (k : ℝ) * (n : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) :=
    mul_le_mul_of_nonneg_left hn_le_rpow (by positivity)
  have hknL_le : (k : ℝ) * (n : ℝ) * (L : ℝ) ≤
      (k : ℝ) * (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) * (L : ℝ) :=
    mul_le_mul_of_nonneg_right hkn_le (by positivity)
  have hn_le_knL : (n : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) * (L : ℝ) := by
    have h1 : (n : ℝ) ≤ (k : ℝ) * (n : ℝ) := by nlinarith
    have h2 : (k : ℝ) * (n : ℝ) ≤ (k : ℝ) * (n : ℝ) * (L : ℝ) := by nlinarith
    exact (h1.trans h2).trans hknL_le
  have htz_mul : 32 * (L : ℝ) * expectedClusterSizeSum W k hk ≤
      32 * (L : ℝ) * ((k : ℝ) * (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ))) :=
    mul_le_mul_of_nonneg_left htz (by positivity)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hmL_nn : (0 : ℝ) ≤ (m : ℝ) * (L : ℝ) := by positivity
  have hkm_nn : (0 : ℝ) ≤ (k : ℝ) * (m : ℝ) := by positivity
  dsimp only [C0] at hsum_le
  linarith

/-- **Theorem 1 (`thm:approx`, `main.tex:215-219`)** — *Improved girth approximation in weighted
undirected graphs* (general `k ≥ 1`):
For every connected weighted undirected graph `W` containing a cycle and every integer `k ≥ 1`,
`Cycle(W, k)` (Algorithm 4) deterministically returns a simple cycle of length at most
`(4k / 3) * weightedGirth W` on EVERY hierarchy realization `H`, with expected running time
`O((m + k n^{1+1/k}) log n + k m)`. -/
theorem improved_girth_approximation (W : WeightedGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hcyc : ¬ W.graph.IsAcyclic) :
    (∀ f : V → Fin k,
      ∃ tr : CycleTriplet V,
        (cycleAlgo W (hierarchyOfLevels hk f)).ret = some tr ∧
        tr.bound ≤ (4 * (k : ℝ) / 3) * weightedGirth W ∧
        ∃ (v₀ : V) (c : W.graph.Walk v₀ v₀),
          c.IsCycle ∧ walkLength W.weight c ≤ (4 * (k : ℝ) / 3) * weightedGirth W) ∧
    expectedCycleAlgoTime W k hk ≤
      43 * (((edgeCount W.graph : ℝ) +
          (k : ℝ) * (Fintype.card V : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ))) *
            (logBound (Fintype.card V) : ℝ) +
        (k : ℝ) * (edgeCount W.graph : ℝ)) :=
  ⟨fun f ↦ cycleAlgo_correct W (hierarchyOfLevels hk f) hcyc,
    cycleAlgo_expected_time_le W k hk⟩

/-- **Theorem 1 (`thm:approx`, `main.tex:215-219`, footnote 2 `k ≤ log n` regime)**:
When `k ≤ logBound n`, the `k m` term is absorbed into `m logBound n`, yielding expected running
time `O((m + k n^{1+1/k}) log n)`. -/
theorem improved_girth_approximation_of_k_le_log (W : WeightedGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hk_log : k ≤ logBound (Fintype.card V)) (hcyc : ¬ W.graph.IsAcyclic) :
    (∀ f : V → Fin k,
      ∃ tr : CycleTriplet V,
        (cycleAlgo W (hierarchyOfLevels hk f)).ret = some tr ∧
        tr.bound ≤ (4 * (k : ℝ) / 3) * weightedGirth W ∧
        ∃ (v₀ : V) (c : W.graph.Walk v₀ v₀),
          c.IsCycle ∧ walkLength W.weight c ≤ (4 * (k : ℝ) / 3) * weightedGirth W) ∧
    expectedCycleAlgoTime W k hk ≤
      86 * (((edgeCount W.graph : ℝ) +
          (k : ℝ) * (Fintype.card V : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ))) *
            (logBound (Fintype.card V) : ℝ)) := by
  refine ⟨fun f ↦ cycleAlgo_correct W (hierarchyOfLevels hk f) hcyc, ?_⟩
  have h := cycleAlgo_expected_time_le W k hk
  have hkm : (k : ℝ) * (edgeCount W.graph : ℝ) ≤
      (edgeCount W.graph : ℝ) * (logBound (Fintype.card V) : ℝ) := by
    have hk_r : (k : ℝ) ≤ (logBound (Fintype.card V) : ℝ) := by exact_mod_cast hk_log
    have hm_nn : (0 : ℝ) ≤ (edgeCount W.graph : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hkn_nn : (0 : ℝ) ≤
      (k : ℝ) * (Fintype.card V : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) *
        (logBound (Fintype.card V) : ℝ) := by positivity
  linarith

end CycleAlgorithm

section NonVacuityWitness

/-- Concrete intended-domain non-vacuity witness for Theorem 1 (`improved_girth_approximation`):
a 4-vertex connected weighted graph with distinct positive weights (`K₄` with weights `1, 2, 3`)
and parameter `k = 2 ≤ logBound 4 = 3`, showing the hypotheses are jointly satisfiable on
non-degenerate finite weighted graphs. -/
theorem improved_girth_approximation_nonvacuous :
    ∃ (W : WeightedGraph (Fin 4)) (k : ℕ) (hk : 1 ≤ k),
      k = 2 ∧
      k ≤ logBound (Fintype.card (Fin 4)) ∧
      ¬ W.graph.IsAcyclic ∧
      (∀ f : Fin 4 → Fin k,
        ∃ tr : CycleTriplet (Fin 4),
          (cycleAlgo W (hierarchyOfLevels hk f)).ret = some tr ∧
          tr.bound ≤ (4 * (k : ℝ) / 3) * weightedGirth W) := by
  let W : WeightedGraph (Fin 4) :=
    { graph := ⊤
      connected := SimpleGraph.connected_top
      weight := Sym2.lift ⟨fun a b ↦ ((a.val + b.val + 1 : ℕ) : ℝ),
        fun a b ↦ by push_cast; ring⟩
      weight_pos := by
        intro u v _
        change (0 : ℝ) < ((u.val + v.val + 1 : ℕ) : ℝ)
        positivity }
  have h01 : W.graph.Adj (0 : Fin 4) 1 := by decide
  have h12 : W.graph.Adj (1 : Fin 4) 2 := by decide
  have h20 : W.graph.Adj (2 : Fin 4) 0 := by decide
  have hcyc : ¬ W.graph.IsAcyclic := by
    intro hacyc
    let p : W.graph.Walk (1 : Fin 4) (0 : Fin 4) := Walk.cons h12 (Walk.cons h20 .nil)
    have hp : p.IsPath := by
      refine Walk.IsPath.mk' ?_
      simp [p]
    have hnot : s((0 : Fin 4), (1 : Fin 4)) ∉ p.edges := by
      simp [p]
    exact hacyc (Walk.cons h01 p) ((Walk.cons_isCycle_iff p h01).mpr ⟨hp, hnot⟩)
  have hk_log : 2 ≤ logBound (Fintype.card (Fin 4)) := by
    have h1 : Nat.clog 2 4 ≤ logBound 4 := clog_le_logBound (by omega)
    have h2 : Nat.clog 2 4 = 2 := by decide
    simp only [Fintype.card_fin]
    omega
  refine ⟨W, 2, by omega, rfl, hk_log, hcyc, fun f ↦ ?_⟩
  obtain ⟨tr, htr, hle, _⟩ := (improved_girth_approximation W 2 (by omega) hcyc).1 f
  exact ⟨tr, htr, hle⟩

end NonVacuityWitness

end Papers.arxiv_2507_13869
