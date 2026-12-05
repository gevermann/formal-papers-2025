module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Lienkamp, Mike Hewitt, Axel
   Parmentier, Maximilian Schiffer, "Operational route planning under uncertainty for Demand
   Adaptive Systems", arXiv:2503.07812, https://arxiv.org/abs/2503.07812. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07812.Defs
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Structural Routing Properties of Demand Adaptive Systems

Structural properties of the segmented DAS network graph and MILP routing constraints from
Lienkamp, Hewitt, Parmentier, and Schiffer, *Operational route planning under uncertainty for
Demand Adaptive Systems* (`arXiv:2503.07812`, Section 3.1 and Section 4.1).

## Main declarations

- `Papers.arxiv_2503_07812.compStop_outFlow_eq_one` and
  `Papers.arxiv_2503_07812.compStop_inFlow_eq_one`: Compulsory stop visitation implied by flow
  conservation and the segmented graph structure.
- `Papers.arxiv_2503_07812.routeCost_pos`: Strict positivity of the route travel cost for any
  binary flow-conserving arc assignment when `n > 0` (yielding negative terminal payoff
  `-routeCost N x < 0`).
- `Papers.arxiv_2503_07812.exists_seg_arrowWalk` and
  `Papers.arxiv_2503_07812.exists_tour_arrowWalk`: Extraction of elementary directed walks
  (`TauCeti.ArrowWalk`) within each segment and across the full tour visiting all compulsory stops
  in order without repeated vertices.
- `Papers.arxiv_2503_07812.directPathArcs` and
  `Papers.arxiv_2503_07812.routeFeasible_directPath`: Feasibility of the direct compulsory-stop
  route serving no passenger requests.
-/

namespace Papers.arxiv_2503_07812

open scoped BigOperators

public section

section NeighborhoodStructure

variable {V : Type*} [Fintype V] {n : ℕ}

/-- The initial compulsory stop `f_1` has no incoming arcs in `G`. -/
theorem no_inNeighbors_first (N : DASNetwork V n) :
    N.inNeighbors (N.compStop 0) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  rw [DASNetwork.mem_inNeighbors_iff, DASNetwork.graph_adj_iff] at hj
  rcases hj with ⟨h, hadj⟩
  rcases N.segGraph_adj_dst h j (N.compStop 0) hadj with hopt | heq
  · exact N.optStops_disjoint_comp h 0 hopt
  · exact Fin.succ_ne_zero h (N.compStop.injective heq).symm

/-- The terminal compulsory stop `f_{n+1}` has no outgoing arcs in `G`. -/
theorem no_outNeighbors_last (N : DASNetwork V n) :
    N.outNeighbors (N.compStop (Fin.last n)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  rw [DASNetwork.mem_outNeighbors_iff, DASNetwork.graph_adj_iff] at hj
  rcases hj with ⟨h, hadj⟩
  rcases N.segGraph_adj_src h (N.compStop (Fin.last n)) j hadj with heq | hopt
  · exact (Fin.castSucc_lt_last h).ne (N.compStop.injective heq).symm
  · exact N.optStops_disjoint_comp h (Fin.last n) hopt

private lemma segGraph_adj_of_src_compStop (N : DASNetwork V n) {h : Fin n} {j : V}
    (hadj : N.graph.Adj (N.compStop h.castSucc) j) :
    (N.segGraph h).Adj (N.compStop h.castSucc) j := by
  rw [DASNetwork.graph_adj_iff] at hadj
  rcases hadj with ⟨h', hadj'⟩
  rcases N.segGraph_adj_src h' _ j hadj' with heq | hopt
  · have hh : h' = h := (Fin.castSucc_inj.mp (N.compStop.injective heq)).symm
    exact hh ▸ hadj'
  · exact False.elim (N.optStops_disjoint_comp h' h.castSucc hopt)

private lemma segGraph_adj_of_dst_compStop (N : DASNetwork V n) {h : Fin n} {i : V}
    (hadj : N.graph.Adj i (N.compStop h.succ)) :
    (N.segGraph h).Adj i (N.compStop h.succ) := by
  rw [DASNetwork.graph_adj_iff] at hadj
  rcases hadj with ⟨h', hadj'⟩
  rcases N.segGraph_adj_dst h' i _ hadj' with hopt | heq
  · exact False.elim (N.optStops_disjoint_comp h' h.succ hopt)
  · have hh : h' = h := (Fin.succ_inj.mp (N.compStop.injective heq)).symm
    exact hh ▸ hadj'

private lemma segGraph_adj_of_src_optStop (N : DASNetwork V n) {h : Fin n} {u j : V}
    (hu : u ∈ N.optStops h) (hadj : N.graph.Adj u j) :
    (N.segGraph h).Adj u j := by
  rw [DASNetwork.graph_adj_iff] at hadj
  rcases hadj with ⟨h', hadj'⟩
  rcases N.segGraph_adj_src h' u j hadj' with rfl | hopt
  · exact False.elim (N.optStops_disjoint_comp h h'.castSucc hu)
  · have hh : h' = h := by
      by_contra hne
      exact Finset.disjoint_left.mp (N.optStops_pairwise_disjoint h' h hne) hopt hu
    exact hh ▸ hadj'

private lemma segGraph_adj_of_dst_optStop (N : DASNetwork V n) {h : Fin n} {i v : V}
    (hv : v ∈ N.optStops h) (hadj : N.graph.Adj i v) :
    (N.segGraph h).Adj i v := by
  rw [DASNetwork.graph_adj_iff] at hadj
  rcases hadj with ⟨h', hadj'⟩
  rcases N.segGraph_adj_dst h' i v hadj' with hopt | rfl
  · have hh : h' = h := by
      by_contra hne
      exact Finset.disjoint_left.mp (N.optStops_pairwise_disjoint h' h hne) hopt hv
    exact hh ▸ hadj'
  · exact False.elim (N.optStops_disjoint_comp h h'.succ hv)

/-- Every out-neighbor of compulsory stop `f_h` lies in segment `h`'s node set `N_h`. -/
theorem outNeighbors_compStop_subset_seg (N : DASNetwork V n) (h : Fin n) :
    N.outNeighbors (N.compStop h.castSucc) ⊆ N.segNodes h := by
  intro j hj
  rw [DASNetwork.mem_outNeighbors_iff] at hj
  have hadj := segGraph_adj_of_src_compStop N hj
  rw [DASNetwork.mem_segNodes_iff]
  rcases N.segGraph_adj_dst h _ j hadj with hopt | heq
  · exact Or.inl hopt
  · exact Or.inr (Or.inr heq)

/-- Every in-neighbor of compulsory stop `f_{h+1}` lies in segment `h`'s node set `N_h`. -/
theorem inNeighbors_compStop_subset_seg (N : DASNetwork V n) (h : Fin n) :
    N.inNeighbors (N.compStop h.succ) ⊆ N.segNodes h := by
  intro i hi
  rw [DASNetwork.mem_inNeighbors_iff] at hi
  have hadj := segGraph_adj_of_dst_compStop N hi
  rw [DASNetwork.mem_segNodes_iff]
  rcases N.segGraph_adj_src h i _ hadj with heq | hopt
  · exact Or.inr (Or.inl heq)
  · exact Or.inl hopt

private lemma sum_segArcs_eq_outFlow (N : DASNetwork V n) (x : V → V → ℝ) (h : Fin n) :
    ∑ e ∈ N.segArcs h, x e.1 e.2 =
      (∑ j ∈ N.outNeighbors (N.compStop h.castSucc), x (N.compStop h.castSucc) j) +
      ∑ u ∈ N.optStops h, ∑ j ∈ N.outNeighbors u, x u j := by
  classical
  let S : Finset V := insert (N.compStop h.castSucc) (N.optStops h)
  have hS : ∑ u ∈ S, ∑ j ∈ N.outNeighbors u, x u j =
      (∑ j ∈ N.outNeighbors (N.compStop h.castSucc), x (N.compStop h.castSucc) j) +
      ∑ u ∈ N.optStops h, ∑ j ∈ N.outNeighbors u, x u j :=
    Finset.sum_insert (N.optStops_disjoint_comp h h.castSucc)
  rw [← hS, Finset.sum_sigma']
  refine Finset.sum_bij (fun e _ => ⟨e.1, e.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    rw [DASNetwork.mem_segArcs_iff] at he
    rw [Finset.mem_sigma, Finset.mem_insert, DASNetwork.mem_outNeighbors_iff,
      DASNetwork.graph_adj_iff]
    exact ⟨N.segGraph_adj_src h e.1 e.2 he, ⟨h, he⟩⟩
  · intro ⟨_, _⟩ _ ⟨_, _⟩ _ hEq
    simp only [Sigma.mk.injEq, heq_eq_eq] at hEq
    exact Prod.ext hEq.1 hEq.2
  · rintro ⟨u, j⟩ hp
    rw [Finset.mem_sigma, Finset.mem_insert, DASNetwork.mem_outNeighbors_iff] at hp
    refine ⟨(u, j), ?_, rfl⟩
    rw [DASNetwork.mem_segArcs_iff]
    rcases hp.1 with rfl | hopt
    · exact segGraph_adj_of_src_compStop N hp.2
    · exact segGraph_adj_of_src_optStop N hopt hp.2

private lemma sum_segArcs_eq_inFlow (N : DASNetwork V n) (x : V → V → ℝ) (h : Fin n) :
    ∑ e ∈ N.segArcs h, x e.1 e.2 =
      (∑ i ∈ N.inNeighbors (N.compStop h.succ), x i (N.compStop h.succ)) +
      ∑ v ∈ N.optStops h, ∑ i ∈ N.inNeighbors v, x i v := by
  classical
  let T : Finset V := insert (N.compStop h.succ) (N.optStops h)
  have hT : ∑ v ∈ T, ∑ i ∈ N.inNeighbors v, x i v =
      (∑ i ∈ N.inNeighbors (N.compStop h.succ), x i (N.compStop h.succ)) +
      ∑ v ∈ N.optStops h, ∑ i ∈ N.inNeighbors v, x i v :=
    Finset.sum_insert (N.optStops_disjoint_comp h h.succ)
  rw [← hT, Finset.sum_sigma']
  refine Finset.sum_bij (fun e _ => ⟨e.2, e.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    rw [DASNetwork.mem_segArcs_iff] at he
    rw [Finset.mem_sigma, Finset.mem_insert, DASNetwork.mem_inNeighbors_iff,
      DASNetwork.graph_adj_iff]
    exact ⟨(N.segGraph_adj_dst h e.1 e.2 he).symm, ⟨h, he⟩⟩
  · intro ⟨_, _⟩ _ ⟨_, _⟩ _ hEq
    simp only [Sigma.mk.injEq, heq_eq_eq] at hEq
    exact Prod.ext hEq.2 hEq.1
  · rintro ⟨v, i⟩ hp
    rw [Finset.mem_sigma, Finset.mem_insert, DASNetwork.mem_inNeighbors_iff] at hp
    refine ⟨(i, v), ?_, rfl⟩
    rw [DASNetwork.mem_segArcs_iff]
    rcases hp.1 with rfl | hopt
    · exact segGraph_adj_of_dst_compStop N hp.2
    · exact segGraph_adj_of_dst_optStop N hopt hp.2

private lemma flowDemand_optStop (N : DASNetwork V n) {h : Fin n} {v : V}
    (hv : v ∈ N.optStops h) : N.flowDemand v = 0 :=
  N.flowDemand_other
    (fun heq => N.optStops_disjoint_comp h 0 (heq ▸ hv))
    (fun heq => N.optStops_disjoint_comp h (Fin.last n) (heq ▸ hv))

private lemma seg_outFlow_eq_inFlow {N : DASNetwork V n} {x : V → V → ℝ}
    (hflow : FlowConservation N x) (h : Fin n) :
    (∑ j ∈ N.outNeighbors (N.compStop h.castSucc), x (N.compStop h.castSucc) j) =
      ∑ i ∈ N.inNeighbors (N.compStop h.succ), x i (N.compStop h.succ) := by
  have hout := sum_segArcs_eq_outFlow N x h
  have hin := sum_segArcs_eq_inFlow N x h
  have hopt :
      ∑ v ∈ N.optStops h, ∑ j ∈ N.outNeighbors v, x v j =
        ∑ v ∈ N.optStops h, ∑ i ∈ N.inNeighbors v, x i v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvAll : v ∈ N.allNodes := (N.mem_allNodes_iff v).mpr (Or.inr ⟨h, hv⟩)
    have hfc := (flowConservation_iff N x).mp hflow v hvAll
    rw [flowDemand_optStop N hv] at hfc
    linarith
  linarith

private lemma compStop_outFlow_eq_one_aux {N : DASNetwork V n} {x : V → V → ℝ}
    (hflow : FlowConservation N x) :
    ∀ (m : ℕ) (hm : m < n),
      ∑ j ∈ N.outNeighbors (N.compStop (Fin.castSucc ⟨m, hm⟩)),
        x (N.compStop (Fin.castSucc ⟨m, hm⟩)) j = 1
  | 0, hm => by
    have : NeZero n := ⟨Nat.ne_of_gt hm⟩
    have h0 : Fin.castSucc (⟨0, hm⟩ : Fin n) = (0 : Fin (n + 1)) := by ext; simp
    rw [h0]
    have hfc := (flowConservation_iff N x).mp hflow (N.compStop 0)
      ((N.mem_allNodes_iff _).mpr (Or.inl ⟨0, rfl⟩))
    rw [no_inNeighbors_first N, Finset.sum_empty, N.flowDemand_first] at hfc
    linarith
  | m + 1, hm => by
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have ih := compStop_outFlow_eq_one_aux hflow m hm'
    have hseg := seg_outFlow_eq_inFlow hflow ⟨m, hm'⟩
    have hsucc_eq : (⟨m, hm'⟩ : Fin n).succ = (⟨m + 1, hm⟩ : Fin n).castSucc := by ext; simp
    have hk_ne0 : (⟨m + 1, hm⟩ : Fin n).castSucc ≠ (0 : Fin (n + 1)) := by
      intro heq
      have hv := congrArg Fin.val heq
      simp at hv
    have hk_nelast : (⟨m + 1, hm⟩ : Fin n).castSucc ≠ Fin.last n :=
      (Fin.castSucc_lt_last ⟨m + 1, hm⟩).ne
    have hfc := (flowConservation_iff N x).mp hflow
      (N.compStop (⟨m + 1, hm⟩ : Fin n).castSucc)
      ((N.mem_allNodes_iff _).mpr (Or.inl ⟨(⟨m + 1, hm⟩ : Fin n).castSucc, rfl⟩))
    have hd0 : N.flowDemand (N.compStop (⟨m + 1, hm⟩ : Fin n).castSucc) = 0 :=
      N.flowDemand_other
        (fun h => hk_ne0 (N.compStop.injective h))
        (fun h => hk_nelast (N.compStop.injective h))
    rw [hd0] at hfc
    rw [hsucc_eq] at hseg
    linarith

/-- Compulsory stop visitation (outgoing flow): under flow conservation, every compulsory stop
`f_h` (`h = 1, ..., n`) has total outgoing flow equal to `1`. -/
theorem compStop_outFlow_eq_one {N : DASNetwork V n} {x : V → V → ℝ}
    (hflow : FlowConservation N x) (h : Fin n) :
    ∑ j ∈ N.outNeighbors (N.compStop h.castSucc), x (N.compStop h.castSucc) j = 1 :=
  compStop_outFlow_eq_one_aux hflow h.val h.isLt

/-- Compulsory stop visitation (incoming flow): under flow conservation, every compulsory stop
`f_{h+1}` (`h = 1, ..., n`) has total incoming flow equal to `1`. -/
theorem compStop_inFlow_eq_one {N : DASNetwork V n} {x : V → V → ℝ}
    (hflow : FlowConservation N x) (h : Fin n) :
    ∑ i ∈ N.inNeighbors (N.compStop h.succ), x i (N.compStop h.succ) = 1 := by
  rw [← seg_outFlow_eq_inFlow hflow h]
  exact compStop_outFlow_eq_one hflow h

end NeighborhoodStructure

section RouteCostPositivity

variable {V : Type*} [Fintype V] {n : ℕ}

/-- The total route cost decomposes as the sum of segment arc costs across all segments `h`. -/
theorem routeCost_eq_sum_seg (N : DASNetwork V n) (x : V → V → ℝ) :
    routeCost N x = ∑ h : Fin n, ∑ e ∈ N.segArcs h, N.cost e.1 e.2 * x e.1 e.2 := by
  classical
  rw [routeCost_def, N.arcs_eq_biUnion_segArcs, Finset.sum_biUnion]
  intro h₁ _ h₂ _ hne
  exact N.segArcs_pairwise_disjoint hne

/-- Under binary arc integrality and flow conservation, each compulsory stop `f_h` (`h < n`)
has an active outgoing arc in segment `h`. -/
theorem exists_active_arc_from_compStop {N : DASNetwork V n} {x : V → V → ℝ}
    (hx : IsBinaryArcVar N x) (hflow : FlowConservation N x) (h : Fin n) :
    ∃ j : V, (N.compStop h.castSucc, j) ∈ N.segArcs h ∧ x (N.compStop h.castSucc) j = 1 := by
  have hout := compStop_outFlow_eq_one hflow h
  have hne : ∃ j ∈ N.outNeighbors (N.compStop h.castSucc), x (N.compStop h.castSucc) j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ j ∈ N.outNeighbors (N.compStop h.castSucc), x (N.compStop h.castSucc) j = 0 :=
      Finset.sum_eq_zero hall
    linarith
  rcases hne with ⟨j, hj, hxne⟩
  rw [DASNetwork.mem_outNeighbors_iff] at hj
  have hseg : (N.segGraph h).Adj (N.compStop h.castSucc) j := segGraph_adj_of_src_compStop N hj
  rcases (isBinaryArcVar_iff N x).mp hx (N.compStop h.castSucc, j)
      ((N.mem_arcs_iff _).mpr hj) with h0 | h1
  · exact False.elim (hxne h0)
  · exact ⟨j, (N.mem_segArcs_iff h _).mpr hseg, h1⟩

/-- Under binary arc integrality and flow conservation, every segment `h` contains at least one
active arc `(u, v) ∈ A_h` with `x_{uv} = 1`. -/
theorem exists_active_arc_in_seg {N : DASNetwork V n} {x : V → V → ℝ}
    (hx : IsBinaryArcVar N x) (hflow : FlowConservation N x) (h : Fin n) :
    ∃ u v : V, (u, v) ∈ N.segArcs h ∧ x u v = 1 := by
  rcases exists_active_arc_from_compStop hx hflow h with ⟨j, hj, hxj⟩
  exact ⟨N.compStop h.castSucc, j, hj, hxj⟩

/-- Every binary flow-conserving arc assignment on a network with `n > 0` segments incurs strictly
positive travel cost (`0 < ∑_{(i,j) ∈ A} c_{ij} x_{ij}`). -/
theorem routeCost_pos {N : DASNetwork V n} [NeZero n] {x : V → V → ℝ}
    (hx : IsBinaryArcVar N x) (hflow : FlowConservation N x) :
    0 < routeCost N x := by
  rw [routeCost_def]
  let h0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  rcases exists_active_arc_in_seg hx hflow h0 with ⟨u, v, huv, hxv⟩
  rw [DASNetwork.mem_segArcs_iff] at huv
  have huv_graph : N.graph.Adj u v := (N.graph_adj_iff u v).mpr ⟨h0, huv⟩
  refine Finset.sum_pos' ?_ ⟨(u, v), (N.mem_arcs_iff _).mpr huv_graph, ?_⟩
  · intro e he
    rw [DASNetwork.mem_arcs_iff] at he
    exact mul_nonneg (N.graph_cost_pos he).le (hx.nonneg he)
  · rw [hxv, mul_one]
    exact N.graph_cost_pos huv_graph

/-- The terminal MDP route payoff `-routeCost N x` is strictly negative (`R_T(a) < 0`) for any
binary flow-conserving route when `n > 0`. -/
theorem neg_routeCost_neg {N : DASNetwork V n} [NeZero n] {x : V → V → ℝ}
    (hx : IsBinaryArcVar N x) (hflow : FlowConservation N x) :
    -routeCost N x < 0 :=
  neg_lt_zero.mpr (routeCost_pos hx hflow)

end RouteCostPositivity

section ArrowWalkExtraction

private lemma exists_comp_of_mem_vertices {V : Type*} {Q : V → V → Type*} {s u v : V}
    (p : TauCeti.ArrowWalk Q s u) (hv : v ∈ p.vertices) :
    ∃ (p₁ : TauCeti.ArrowWalk Q s v) (p₂ : TauCeti.ArrowWalk Q v u), p = p₁.comp p₂ := by
  induction p with
  | nil =>
    rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hv
    subst hv
    exact ⟨TauCeti.ArrowWalk.nil _, TauCeti.ArrowWalk.nil _, rfl⟩
  | @cons w z p e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hv
    rcases hv with hv | rfl
    · rcases ih hv with ⟨p₁, p₂, rfl⟩
      exact ⟨p₁, TauCeti.ArrowWalk.cons p₂ e, rfl⟩
    · exact ⟨TauCeti.ArrowWalk.cons p e, TauCeti.ArrowWalk.nil _, rfl⟩

private lemma vertices_eq_cons_tail {V : Type*} {Q : V → V → Type*} {s t : V}
    (p : TauCeti.ArrowWalk Q s t) : p.vertices = s :: p.vertices.tail := by
  calc p.vertices = s :: p.arrows.map (fun a => a.2.1) :=
        TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows p
    _ = s :: p.vertices.tail := by rw [TauCeti.ArrowWalk.map_target_arrows]

private lemma getLast_mem_tail_of_ne_nil {V : Type*} {s t : V} {l : List V}
    (hcons : l = s :: l.tail) (hlast : l.getLast? = some t) (hne : l.tail ≠ []) :
    t ∈ l.tail := by
  cases htail : l.tail with
  | nil => exact (hne htail).elim
  | cons x xs =>
    rw [hcons, htail] at hlast
    simp only [List.getLast?_cons_cons] at hlast
    exact List.mem_of_getLast? hlast

private lemma vertices_comp_eq_append_tail {V : Type*} {Q : V → V → Type*} {s t u : V}
    (p : TauCeti.ArrowWalk Q s t) (q : TauCeti.ArrowWalk Q t u) :
    (p.comp q).vertices = p.vertices ++ q.vertices.tail := by
  rw [TauCeti.ArrowWalk.vertices_comp]
  have hp_last : p.vertices.getLast? = some t := TauCeti.ArrowWalk.vertices_getLast? p
  have hp_ne : p.vertices ≠ [] := by
    intro hnil
    rw [hnil] at hp_last
    simp at hp_last
  have hp_eq : p.vertices.dropLast ++ [t] = p.vertices := by
    have h1 := List.dropLast_append_getLast hp_ne
    have h2 : p.vertices.getLast hp_ne = t := by
      rw [List.getLast?_eq_getLast_of_ne_nil hp_ne] at hp_last
      exact Option.some.inj hp_last
    rwa [h2] at h1
  conv_lhs => rw [vertices_eq_cons_tail q]
  rw [← List.singleton_append, ← List.append_assoc, hp_eq]

variable {V : Type*} [Fintype V] {n : ℕ}

/-- Subtour elimination prevents any active directed cycle inside segment `h`. -/
theorem no_active_seg_cycle {N : DASNetwork V n} {x : V → V → ℝ}
    (hx : IsBinaryArcVar N x) (hsub : SubtourElim N x) (h : Fin n) {v : V}
    (c : TauCeti.ArrowWalk (N.segGraph h).AdjHom v v) (hc : c.IsCycle)
    (hact : ∀ a ∈ c.arrows, x a.1 a.2.1 = 1) : False := by
  classical
  have hc_def := (TauCeti.ArrowWalk.isCycle_def c).mp hc
  have hlen_pos : 0 < c.length := hc_def.1
  have hnodup_tail : c.vertices.tail.Nodup := hc_def.2
  have hmap : c.arrows.map (fun a => a.2.1) = c.vertices.tail :=
    TauCeti.ArrowWalk.map_target_arrows c
  have hlen_tail : c.vertices.tail.length = c.length := by
    rw [← hmap, List.length_map, TauCeti.ArrowWalk.length_arrows]
  let Q : Finset V := c.vertices.tail.toFinset
  have hQ_card : Q.card = c.length := by
    rw [List.toFinset_card_of_nodup hnodup_tail, hlen_tail]
  have htail_ne : c.vertices.tail ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp only [hlen_tail, List.length_nil] at this
    omega
  have hv_mem_tail : v ∈ c.vertices.tail :=
    getLast_mem_tail_of_ne_nil (vertices_eq_cons_tail c)
      (TauCeti.ArrowWalk.vertices_getLast? c) htail_ne
  have hQ_sub : Q ⊆ N.segNodes h := by
    intro w hw
    rw [List.mem_toFinset, ← hmap, List.mem_map] at hw
    rcases hw with ⟨a, _, rfl⟩
    rw [DASNetwork.mem_segNodes_iff]
    rcases N.segGraph_adj_dst h a.1 a.2.1 a.2.2.down with hopt | heq
    · exact Or.inl hopt
    · exact Or.inr (Or.inr heq)
  have hlen_ge2 : 2 ≤ c.length := by
    by_contra hlt
    have h1 : c.length = 1 := by omega
    have harrows_len : c.arrows.length = 1 := by
      rw [TauCeti.ArrowWalk.length_arrows, h1]
    rcases List.length_eq_one_iff.mp harrows_len with ⟨a, ha⟩
    have ha_mem : a ∈ c.arrows := by rw [ha]; simp
    have htarget : a.2.1 = v := by
      have hmt := hmap
      rw [ha, List.map_singleton] at hmt
      have hmem : v ∈ [a.2.1] := hmt ▸ hv_mem_tail
      exact (List.mem_singleton.mp hmem).symm
    have hsrc : a.1 = v := by
      have hsrc_mem : a.1 ∈ c.vertices :=
        TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows c ha_mem
      rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, ha, List.map_singleton,
        htarget] at hsrc_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hsrc_mem
      exact hsrc_mem
    have hadj : (N.segGraph h).Adj v v := by
      rcases a with ⟨u, w, e⟩
      dsimp only at hsrc htarget
      subst hsrc htarget
      exact e.down
    exact (N.segGraph_loopless h).not_adj_self v hadj
  have hQ_ge2 : 2 ≤ Q.card := hQ_card ▸ hlen_ge2
  let arcList : List (V × V) := c.arrows.map (fun a => (a.1, a.2.1))
  have harc_nodup : arcList.Nodup := by
    refine (hc.nodup_arrows).map ?_
    intro ⟨u₁, v₁, e₁⟩ ⟨u₂, v₂, e₂⟩ hEq
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    cases e₁; cases e₂
    rfl
  let A : Finset (V × V) := arcList.toFinset
  have hA_card : A.card = c.length := by
    rw [List.toFinset_card_of_nodup harc_nodup, List.length_map,
      TauCeti.ArrowWalk.length_arrows]
  have hA_sub : A ⊆ N.segArcsIn h Q := by
    intro e he
    rw [List.mem_toFinset, List.mem_map] at he
    rcases he with ⟨a, ha, rfl⟩
    rw [DASNetwork.mem_segArcsIn_iff]
    refine ⟨a.2.2.down, ?_, ?_⟩
    · have hsrc_v : a.1 ∈ c.vertices :=
        TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows c ha
      rw [vertices_eq_cons_tail c, List.mem_cons] at hsrc_v
      rw [List.mem_toFinset]
      rcases hsrc_v with rfl | hmem
      · exact hv_mem_tail
      · exact hmem
    · rw [List.mem_toFinset, ← hmap, List.mem_map]
      exact ⟨a, ha, rfl⟩
  have hsum_A : ∑ e ∈ A, x e.1 e.2 = (c.length : ℝ) := by
    have h1 : ∑ e ∈ A, x e.1 e.2 = ∑ _e ∈ A, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [List.mem_toFinset, List.mem_map] at he
      rcases he with ⟨a, ha, rfl⟩
      exact hact a ha
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, hA_card]
  have hsum_le : ∑ e ∈ A, x e.1 e.2 ≤ ∑ e ∈ N.segArcsIn h Q, x e.1 e.2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hA_sub ?_
    intro e he _
    rw [DASNetwork.mem_segArcsIn_iff] at he
    exact hx.nonneg ((N.graph_adj_iff e.1 e.2).mpr ⟨h, he.1⟩)
  have hse := (subtourElim_iff N x).mp hsub h Q hQ_sub hQ_ge2
  rw [hQ_card] at hse
  linarith

private lemma extend_seg_walk {N : DASNetwork V n} {x : V → V → ℝ}
    (hx : IsBinaryArcVar N x) (hflow : FlowConservation N x) (hsub : SubtourElim N x)
    (h : Fin n) :
    ∀ (k : ℕ) {u : V} (p : TauCeti.ArrowWalk (N.segGraph h).AdjHom (N.compStop h.castSucc) u),
      p.vertices.Nodup →
      (∀ a ∈ p.arrows, x a.1 a.2.1 = 1) →
      (∀ w ∈ p.vertices, w ∈ N.segNodes h) →
      (N.segNodes h).card - p.vertices.length ≤ k →
      ∃ q : TauCeti.ArrowWalk (N.segGraph h).AdjHom (N.compStop h.castSucc) (N.compStop h.succ),
        q.vertices.Nodup ∧ ∀ a ∈ q.arrows, x a.1 a.2.1 = 1
  | k, u, p, hnodup, hact, hsubNodes, hk => by
    classical
    by_cases hut : u = N.compStop h.succ
    · subst hut
      exact ⟨p, hnodup, hact⟩
    · have hex : ∃ v : V, (N.segGraph h).Adj u v ∧ x u v = 1 := by
        cases p with
        | nil =>
          rcases exists_active_arc_from_compStop hx hflow h with ⟨v, hv, hxv⟩
          exact ⟨v, (N.mem_segArcs_iff h _).mp hv, hxv⟩
        | @cons w _ p₀ e =>
          have hu_opt : u ∈ N.optStops h := by
            rcases N.segGraph_adj_dst h w u e.down with hopt | heq
            · exact hopt
            · exact False.elim (hut heq)
          have he_mem :
              (⟨w, u, e⟩ : Σ a b, (N.segGraph h).AdjHom a b) ∈
                (TauCeti.ArrowWalk.cons p₀ e).arrows := by
            rw [TauCeti.ArrowWalk.arrows_cons]
            simp
          have hwu_one : x w u = 1 := hact ⟨w, u, e⟩ he_mem
          have hw_in : w ∈ N.inNeighbors u :=
            (N.mem_inNeighbors_iff u w).mpr ((N.graph_adj_iff w u).mpr ⟨h, e.down⟩)
          have hin_ge : 1 ≤ ∑ i ∈ N.inNeighbors u, x i u := by
            calc (1 : ℝ) = x w u := hwu_one.symm
              _ ≤ ∑ i ∈ N.inNeighbors u, x i u :=
                Finset.single_le_sum
                  (fun i hi => hx.nonneg ((N.mem_inNeighbors_iff u i).mp hi)) hw_in
          have hu_all : u ∈ N.allNodes := (N.mem_allNodes_iff u).mpr (Or.inr ⟨h, hu_opt⟩)
          have hfc := (flowConservation_iff N x).mp hflow u hu_all
          rw [flowDemand_optStop N hu_opt] at hfc
          have hout_ge : 1 ≤ ∑ j ∈ N.outNeighbors u, x u j := by linarith
          have hne : ∃ v ∈ N.outNeighbors u, x u v ≠ 0 := by
            by_contra hall
            push Not at hall
            have hzero : ∑ j ∈ N.outNeighbors u, x u j = 0 := Finset.sum_eq_zero hall
            linarith
          rcases hne with ⟨v, hv, hxvne⟩
          rw [DASNetwork.mem_outNeighbors_iff] at hv
          have hadj : (N.segGraph h).Adj u v := segGraph_adj_of_src_optStop N hu_opt hv
          rcases (isBinaryArcVar_iff N x).mp hx (u, v) ((N.mem_arcs_iff _).mpr hv) with h0 | h1
          · exact False.elim (hxvne h0)
          · exact ⟨v, hadj, h1⟩
      rcases hex with ⟨v, hadj, hxv⟩
      have hv_notMem : v ∉ p.vertices := by
        intro hv_mem
        rcases exists_comp_of_mem_vertices p hv_mem with ⟨p₁, p₂, hp_eq⟩
        have hp_path : (p₁.comp p₂).IsPath :=
          (TauCeti.ArrowWalk.isPath_def _).mpr (hp_eq ▸ hnodup)
        have hp₂_path : p₂.IsPath := TauCeti.ArrowWalk.IsPath.of_comp_right hp_path
        let c : TauCeti.ArrowWalk (N.segGraph h).AdjHom v v :=
          TauCeti.ArrowWalk.cons p₂ ⟨hadj⟩
        have hc : c.IsCycle := hp₂_path.isCycle_cons ⟨hadj⟩
        refine no_active_seg_cycle hx hsub h c hc ?_
        intro a ha
        rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · refine hact a ?_
          rw [hp_eq, TauCeti.ArrowWalk.arrows_comp, List.mem_append]
          exact Or.inr ha
        · exact hxv
      let p' : TauCeti.ArrowWalk (N.segGraph h).AdjHom (N.compStop h.castSucc) v :=
        TauCeti.ArrowWalk.cons p ⟨hadj⟩
      have hp'_nodup : p'.vertices.Nodup := by
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton v, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        intro heq
        exact hv_notMem (heq ▸ ha)
      have hp'_act : ∀ a ∈ p'.arrows, x a.1 a.2.1 = 1 := by
        intro a ha
        rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hact a ha
        · exact hxv
      have hp'_sub : ∀ w ∈ p'.vertices, w ∈ N.segNodes h := by
        intro w hw
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact hsubNodes w hw
        · rw [DASNetwork.mem_segNodes_iff]
          rcases N.segGraph_adj_dst h u w hadj with hopt | heq
          · exact Or.inl hopt
          · exact Or.inr (Or.inr heq)
      have hp'_card_le : p'.vertices.length ≤ (N.segNodes h).card := by
        have hsubFin : p'.vertices.toFinset ⊆ N.segNodes h := fun w hw =>
          hp'_sub w (List.mem_toFinset.mp hw)
        rw [← List.toFinset_card_of_nodup hp'_nodup]
        exact Finset.card_le_card hsubFin
      have hp'_len : p'.vertices.length = p.vertices.length + 1 := by
        rw [TauCeti.ArrowWalk.vertices_cons, List.length_concat]
      cases k with
      | zero => omega
      | succ k' =>
        exact extend_seg_walk hx hflow hsub h k' p' hp'_nodup hp'_act hp'_sub (by omega)

/-- Segment path extraction: under binary arc integrality, flow conservation, and subtour
elimination, each segment `h` admits an active elementary directed walk from `f_h` to `f_{h+1}`
with no repeated vertices. -/
theorem exists_seg_arrowWalk {N : DASNetwork V n} {x : V → V → ℝ}
    (hx : IsBinaryArcVar N x) (hflow : FlowConservation N x) (hsub : SubtourElim N x)
    (h : Fin n) :
    ∃ p : TauCeti.ArrowWalk (N.segGraph h).AdjHom (N.compStop h.castSucc) (N.compStop h.succ),
      p.vertices.Nodup ∧ ∀ a ∈ p.arrows, x a.1 a.2.1 = 1 := by
  let p0 : TauCeti.ArrowWalk (N.segGraph h).AdjHom
      (N.compStop h.castSucc) (N.compStop h.castSucc) :=
    TauCeti.ArrowWalk.nil (N.compStop h.castSucc)
  refine extend_seg_walk hx hflow hsub h (N.segNodes h).card p0 ?_ ?_ ?_ (Nat.sub_le _ _)
  · rw [TauCeti.ArrowWalk.vertices_nil]
    exact List.nodup_singleton _
  · intro a ha
    rw [TauCeti.ArrowWalk.arrows_nil] at ha
    cases ha
  · intro w hw
    rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hw
    subst hw
    rw [DASNetwork.mem_segNodes_iff]
    exact Or.inr (Or.inl rfl)

private def liftSegWalk (N : DASNetwork V n) (h : Fin n) {s t : V}
    (p : TauCeti.ArrowWalk (N.segGraph h).AdjHom s t) :
    TauCeti.ArrowWalk N.graph.AdjHom s t :=
  @Quiver.Path.rec V ⟨(N.segGraph h).AdjHom⟩ s
    (fun t _ => TauCeti.ArrowWalk N.graph.AdjHom s t)
    (TauCeti.ArrowWalk.nil s)
    (fun {_ _} _ e ih => TauCeti.ArrowWalk.cons ih ⟨(N.graph_adj_iff _ _).mpr ⟨h, e.down⟩⟩)
    t p

private lemma liftSegWalk_vertices (N : DASNetwork V n) (h : Fin n) {s t : V}
    (p : TauCeti.ArrowWalk (N.segGraph h).AdjHom s t) :
    (liftSegWalk N h p).vertices = p.vertices := by
  induction p with
  | nil => rfl
  | cons p₀ e ih =>
    change (TauCeti.ArrowWalk.cons (liftSegWalk N h p₀)
      ⟨(N.graph_adj_iff _ _).mpr ⟨h, e.down⟩⟩).vertices = _
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons, ih]

private lemma liftSegWalk_arrows_active (N : DASNetwork V n) (h : Fin n) {x : V → V → ℝ}
    {s t : V} (p : TauCeti.ArrowWalk (N.segGraph h).AdjHom s t)
    (hact : ∀ a ∈ p.arrows, x a.1 a.2.1 = 1) :
    ∀ a ∈ (liftSegWalk N h p).arrows, x a.1 a.2.1 = 1 := by
  induction p with
  | nil =>
    intro a ha
    rw [liftSegWalk, TauCeti.ArrowWalk.arrows_nil] at ha
    cases ha
  | @cons w z p₀ e ih =>
    intro a ha
    rw [liftSegWalk, TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · refine ih (fun b hb => hact b ?_) a ha
      rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append]
      exact Or.inl hb
    · exact hact ⟨w, z, e⟩ (by rw [TauCeti.ArrowWalk.arrows_cons]; simp)

private lemma exists_prefix_tour_aux {N : DASNetwork V n} {x : V → V → ℝ}
    (hx : IsBinaryArcVar N x) (hflow : FlowConservation N x) (hsub : SubtourElim N x) :
    ∀ k : Fin (n + 1),
      ∃ p : TauCeti.ArrowWalk N.graph.AdjHom (N.compStop 0) (N.compStop k),
        p.vertices.Nodup ∧
        (∀ a ∈ p.arrows, x a.1 a.2.1 = 1) ∧
        (∀ v ∈ p.vertices,
          (∃ j : Fin (n + 1), j ≤ k ∧ v = N.compStop j) ∨
          (∃ h : Fin n, h.castSucc < k ∧ v ∈ N.optStops h)) ∧
        ((List.ofFn (fun j : Fin (k.val + 1) =>
          N.compStop ⟨j.val, by omega⟩)).Sublist p.vertices) := by
  intro k
  induction k using Fin.induction with
  | zero =>
    refine ⟨TauCeti.ArrowWalk.nil (N.compStop 0), ?_, ?_, ?_, ?_⟩
    · rw [TauCeti.ArrowWalk.vertices_nil]
      exact List.nodup_singleton _
    · intro a ha
      rw [TauCeti.ArrowWalk.arrows_nil] at ha
      cases ha
    · intro v hv
      rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hv
      exact Or.inl ⟨0, le_rfl, hv⟩
    · rw [TauCeti.ArrowWalk.vertices_nil]
      have hlist :
          List.ofFn (fun j : Fin ((0 : Fin (n + 1)).val + 1) =>
            N.compStop ⟨j.val, by omega⟩) = [N.compStop 0] := by
        simp [List.ofFn_succ]
      rw [hlist]
  | succ h ih =>
    rcases ih with ⟨p, hp_nodup, hp_act, hp_pref, hp_sub⟩
    rcases exists_seg_arrowWalk hx hflow hsub h with ⟨q₀, hq₀_nodup, hq₀_act⟩
    let q : TauCeti.ArrowWalk N.graph.AdjHom (N.compStop h.castSucc) (N.compStop h.succ) :=
      liftSegWalk N h q₀
    have hq_verts : q.vertices = q₀.vertices := liftSegWalk_vertices N h q₀
    have hq_nodup : q.vertices.Nodup := hq_verts ▸ hq₀_nodup
    have hq_act : ∀ a ∈ q.arrows, x a.1 a.2.1 = 1 := liftSegWalk_arrows_active N h q₀ hq₀_act
    have hq_cons : q.vertices = N.compStop h.castSucc :: q.vertices.tail :=
      vertices_eq_cons_tail q
    have hq_tail_mem : ∀ v ∈ q.vertices.tail, v ∈ N.optStops h ∨ v = N.compStop h.succ := by
      intro v hv
      rw [hq_verts, ← TauCeti.ArrowWalk.map_target_arrows, List.mem_map] at hv
      rcases hv with ⟨a, _, rfl⟩
      exact N.segGraph_adj_dst h a.1 a.2.1 a.2.2.down
    have hdisj : p.vertices.Disjoint q.vertices.tail := by
      intro v hvp hvq
      rcases hp_pref v hvp with ⟨j, hj, rfl⟩ | ⟨h', hh', hv_opt'⟩
      · rcases hq_tail_mem _ hvq with hopt | heq
        · exact N.optStops_disjoint_comp h j hopt
        · have hj_eq : j = h.succ := N.compStop.injective heq
          have : h.succ ≤ h.castSucc := hj_eq ▸ hj
          exact Nat.not_succ_le_self h.val this
      · rcases hq_tail_mem v hvq with hopt | rfl
        · have hne : h' ≠ h := fun heq => lt_irrefl _ (heq ▸ hh')
          exact Finset.disjoint_left.mp (N.optStops_pairwise_disjoint h' h hne) hv_opt' hopt
        · exact N.optStops_disjoint_comp h' h.succ hv_opt'
    have hlast_mem : N.compStop h.succ ∈ q.vertices.tail := by
      have hlast : q.vertices.getLast? = some (N.compStop h.succ) :=
        TauCeti.ArrowWalk.vertices_getLast? q
      have hne_st : N.compStop h.castSucc ≠ N.compStop h.succ := by
        intro heq
        have hv := congrArg Fin.val (N.compStop.injective heq)
        simp at hv
      have htail_ne : q.vertices.tail ≠ [] := by
        intro hnil
        rw [hq_cons, hnil] at hlast
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        exact hne_st hlast
      exact getLast_mem_tail_of_ne_nil hq_cons hlast htail_ne
    refine ⟨p.comp q, ?_, ?_, ?_, ?_⟩
    · rw [vertices_comp_eq_append_tail, List.nodup_append]
      exact ⟨hp_nodup, (hq_cons ▸ hq_nodup).of_cons, fun a ha b hb hEq => hdisj ha (hEq ▸ hb)⟩
    · intro a ha
      rw [TauCeti.ArrowWalk.arrows_comp, List.mem_append] at ha
      rcases ha with ha | ha
      · exact hp_act a ha
      · exact hq_act a ha
    · intro v hv
      rw [vertices_comp_eq_append_tail, List.mem_append] at hv
      rcases hv with hvp | hvq
      · rcases hp_pref v hvp with ⟨j, hj, rfl⟩ | ⟨h', hh', hv_opt'⟩
        · exact Or.inl ⟨j, hj.trans Fin.castSucc_lt_succ.le, rfl⟩
        · exact Or.inr ⟨h', hh'.trans Fin.castSucc_lt_succ, hv_opt'⟩
      · rcases hq_tail_mem v hvq with hopt | rfl
        · exact Or.inr ⟨h, Fin.castSucc_lt_succ, hopt⟩
        · exact Or.inl ⟨h.succ, le_rfl, rfl⟩
    · rw [vertices_comp_eq_append_tail]
      have hofFn :
          List.ofFn (fun j : Fin (h.succ.val + 1) => N.compStop ⟨j.val, by omega⟩) =
            List.ofFn (fun j : Fin (h.castSucc.val + 1) => N.compStop ⟨j.val, by omega⟩) ++
              [N.compStop h.succ] := by
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
        simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn,
          List.getElem_singleton]
        split_ifs with hlt
        · rfl
        · simp only [List.length_ofFn, Fin.val_succ] at hi₁
          simp only [Fin.val_castSucc] at hlt
          congr 1
          ext
          simp only [Fin.val_succ]
          omega
      rw [hofFn]
      exact hp_sub.append (List.singleton_sublist.mpr hlast_mem)

/-- Full tour extraction: under binary arc integrality, flow conservation, and subtour
elimination, there exists an active elementary directed walk in `G` from `f_1` to `f_{n+1}` with
no repeated vertices that visits every compulsory stop `f_1, ..., f_{n+1}` in order. -/
theorem exists_tour_arrowWalk {N : DASNetwork V n} {x : V → V → ℝ}
    (hx : IsBinaryArcVar N x) (hflow : FlowConservation N x) (hsub : SubtourElim N x) :
    ∃ p : TauCeti.ArrowWalk N.graph.AdjHom (N.compStop 0) (N.compStop (Fin.last n)),
      p.vertices.Nodup ∧
      (∀ a ∈ p.arrows, x a.1 a.2.1 = 1) ∧
      (List.ofFn N.compStop).Sublist p.vertices := by
  rcases exists_prefix_tour_aux hx hflow hsub (Fin.last n) with
    ⟨p, hnodup, hact, _, hsublist⟩
  refine ⟨p, hnodup, hact, ?_⟩
  have hofFn :
      List.ofFn N.compStop =
        List.ofFn (fun j : Fin ((Fin.last n).val + 1) => N.compStop ⟨j.val, by omega⟩) :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  rwa [hofFn]

end ArrowWalkExtraction

section DirectCompulsoryPath

variable {V : Type*} [Fintype V] {n : ℕ}

/-- Arc indicator vector for the direct compulsory-stop path setting
`x_{f_h, f_{h+1}} = 1` for every segment `h : Fin n` and `0` elsewhere. -/
noncomputable def directPathArcs (N : DASNetwork V n) (u v : V) : ℝ := by
  classical
  exact if ∃ h : Fin n, u = N.compStop h.castSucc ∧ v = N.compStop h.succ then 1 else 0

/-- The direct path activates every consecutive compulsory-stop arc `(f_h, f_{h+1})`. -/
@[simp] lemma directPathArcs_compStop (N : DASNetwork V n) (h : Fin n) :
    directPathArcs N (N.compStop h.castSucc) (N.compStop h.succ) = 1 := by
  classical
  simp only [directPathArcs]
  exact ite_eq_left_iff.mpr fun hnot => (hnot ⟨h, rfl, rfl⟩).elim

/-- `directPathArcs N u v = 1` if and only if `(u, v) = (f_h, f_{h+1})` for some segment `h`. -/
lemma directPathArcs_eq_one_iff (N : DASNetwork V n) (u v : V) :
    directPathArcs N u v = 1 ↔
      ∃ h : Fin n, u = N.compStop h.castSucc ∧ v = N.compStop h.succ := by
  classical
  simp only [directPathArcs]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `directPathArcs N u v = 0` if and only if `(u, v)` is not a consecutive compulsory-stop
pair. -/
lemma directPathArcs_eq_zero_iff (N : DASNetwork V n) (u v : V) :
    directPathArcs N u v = 0 ↔
      ¬ ∃ h : Fin n, u = N.compStop h.castSucc ∧ v = N.compStop h.succ := by
  classical
  simp only [directPathArcs]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Every entry of `directPathArcs N` is `0` or `1`. -/
lemma directPathArcs_binary (N : DASNetwork V n) (u v : V) :
    directPathArcs N u v = 0 ∨ directPathArcs N u v = 1 := by
  classical
  simp only [directPathArcs]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- On segment `h`, the direct path has segment travel duration equal to `τ_{f_h, f_{h+1}}` when
the direct arc `(f_h, f_{h+1})` is present in `G_h`. -/
lemma segDuration_directPathArcs (N : DASNetwork V n) (h : Fin n)
    (hadj : (N.segGraph h).Adj (N.compStop h.castSucc) (N.compStop h.succ)) :
    segDuration N (directPathArcs N) h =
      N.travelTime (N.compStop h.castSucc) (N.compStop h.succ) := by
  classical
  rw [segDuration_def]
  have hmem : (N.compStop h.castSucc, N.compStop h.succ) ∈ N.segArcs h :=
    (N.mem_segArcs_iff h _).mpr hadj
  rw [Finset.sum_eq_single (N.compStop h.castSucc, N.compStop h.succ)]
  · rw [directPathArcs_compStop, mul_one]
  · intro e he hne
    have hzero : directPathArcs N e.1 e.2 = 0 := by
      rw [directPathArcs_eq_zero_iff]
      rintro ⟨h', hu, hv⟩
      rw [DASNetwork.mem_segArcs_iff] at he
      rcases N.segGraph_adj_src h e.1 e.2 he with hsrc | hopt
      · have hh : h' = h := Fin.castSucc_inj.mp (N.compStop.injective (hu.symm.trans hsrc))
        subst hh
        exact hne (Prod.ext hu hv)
      · exact N.optStops_disjoint_comp h h'.castSucc (hu ▸ hopt)
    rw [hzero, mul_zero]
  · intro hnot
    exact False.elim (hnot hmem)

private lemma directPath_outFlow_compStop (N : DASNetwork V n)
    (hadj : ∀ h : Fin n, (N.segGraph h).Adj (N.compStop h.castSucc) (N.compStop h.succ))
    (h : Fin n) :
    ∑ j ∈ N.outNeighbors (N.compStop h.castSucc),
      directPathArcs N (N.compStop h.castSucc) j = 1 := by
  have hmem : N.compStop h.succ ∈ N.outNeighbors (N.compStop h.castSucc) :=
    (N.mem_outNeighbors_iff _ _).mpr ((N.graph_adj_iff _ _).mpr ⟨h, hadj h⟩)
  rw [Finset.sum_eq_single (N.compStop h.succ)]
  · exact directPathArcs_compStop N h
  · intro j _ hne
    rw [directPathArcs_eq_zero_iff]
    rintro ⟨h', hu, hv⟩
    have hh : h' = h := (Fin.castSucc_inj.mp (N.compStop.injective hu)).symm
    exact hne (hv.trans (by rw [hh]))
  · intro hnot
    exact False.elim (hnot hmem)

private lemma directPath_inFlow_compStop (N : DASNetwork V n)
    (hadj : ∀ h : Fin n, (N.segGraph h).Adj (N.compStop h.castSucc) (N.compStop h.succ))
    (h : Fin n) :
    ∑ i ∈ N.inNeighbors (N.compStop h.succ),
      directPathArcs N i (N.compStop h.succ) = 1 := by
  have hmem : N.compStop h.castSucc ∈ N.inNeighbors (N.compStop h.succ) :=
    (N.mem_inNeighbors_iff _ _).mpr ((N.graph_adj_iff _ _).mpr ⟨h, hadj h⟩)
  rw [Finset.sum_eq_single (N.compStop h.castSucc)]
  · exact directPathArcs_compStop N h
  · intro i _ hne
    rw [directPathArcs_eq_zero_iff]
    rintro ⟨h', hu, hv⟩
    have hh : h' = h := (Fin.succ_inj.mp (N.compStop.injective hv)).symm
    exact hne (hu.trans (by rw [hh]))
  · intro hnot
    exact False.elim (hnot hmem)

private lemma flowConservation_directPath (N : DASNetwork V n) [NeZero n]
    (hadj : ∀ h : Fin n, (N.segGraph h).Adj (N.compStop h.castSucc) (N.compStop h.succ)) :
    FlowConservation N (directPathArcs N) := by
  rw [flowConservation_iff]
  intro i hi
  rw [DASNetwork.mem_allNodes_iff] at hi
  rcases hi with ⟨k, rfl⟩ | ⟨h, hopt⟩
  · have hout :
        ∑ j ∈ N.outNeighbors (N.compStop k), directPathArcs N (N.compStop k) j =
          if k = Fin.last n then 0 else 1 := by
      split_ifs with hlast
      · subst hlast
        rw [no_outNeighbors_last N, Finset.sum_empty]
      · have hlt : k.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (fun hv =>
          hlast (Fin.ext hv))
        have hk : k = (⟨k.val, hlt⟩ : Fin n).castSucc := by ext; simp
        rw [hk]
        exact directPath_outFlow_compStop N hadj ⟨k.val, hlt⟩
    have hin :
        ∑ j ∈ N.inNeighbors (N.compStop k), directPathArcs N j (N.compStop k) =
          if k = 0 then 0 else 1 := by
      split_ifs with h0
      · subst h0
        rw [no_inNeighbors_first N, Finset.sum_empty]
      · have hpos : 0 < k.val := Nat.pos_of_ne_zero (fun hv => h0 (Fin.ext hv))
        have hlt : k.val - 1 < n := by omega
        have hk : k = (⟨k.val - 1, hlt⟩ : Fin n).succ := by ext; simp; omega
        rw [hk]
        exact directPath_inFlow_compStop N hadj ⟨k.val - 1, hlt⟩
    rw [hout, hin]
    split_ifs with hlast h0 h0
    · exfalso
      have hv := congrArg Fin.val (h0.symm.trans hlast)
      simp only [Fin.val_zero, Fin.val_last] at hv
      exact NeZero.ne n hv.symm
    · subst hlast
      rw [N.flowDemand_last]
      norm_num
    · subst h0
      rw [N.flowDemand_first]
      norm_num
    · rw [N.flowDemand_other
        (fun h => h0 (N.compStop.injective h))
        (fun h => hlast (N.compStop.injective h))]
      norm_num
  · have hout : ∑ j ∈ N.outNeighbors i, directPathArcs N i j = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [directPathArcs_eq_zero_iff]
      rintro ⟨h', rfl, _⟩
      exact N.optStops_disjoint_comp h h'.castSucc hopt
    have hin : ∑ j ∈ N.inNeighbors i, directPathArcs N j i = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [directPathArcs_eq_zero_iff]
      rintro ⟨h', _, rfl⟩
      exact N.optStops_disjoint_comp h h'.succ hopt
    rw [hout, hin, flowDemand_optStop N hopt, sub_zero]

private lemma subtourElim_directPath (N : DASNetwork V n) :
    SubtourElim N (directPathArcs N) := by
  classical
  rw [subtourElim_iff]
  intro h Q _ hcard
  have hle1 : ∑ e ∈ N.segArcsIn h Q, directPathArcs N e.1 e.2 ≤ 1 := by
    let e₀ : V × V := (N.compStop h.castSucc, N.compStop h.succ)
    have hother : ∀ e ∈ N.segArcsIn h Q, e ≠ e₀ → directPathArcs N e.1 e.2 = 0 := by
      intro e he hne
      rw [directPathArcs_eq_zero_iff]
      rintro ⟨h', hu, hv⟩
      rw [DASNetwork.mem_segArcsIn_iff] at he
      rcases N.segGraph_adj_src h e.1 e.2 he.1 with hsrc | hopt
      · have hh : h' = h := Fin.castSucc_inj.mp (N.compStop.injective (hu.symm.trans hsrc))
        subst hh
        exact hne (Prod.ext hu hv)
      · exact N.optStops_disjoint_comp h h'.castSucc (hu ▸ hopt)
    by_cases hmem : e₀ ∈ N.segArcsIn h Q
    · rw [Finset.sum_eq_single e₀ (fun e he hne => hother e he hne)
        (fun hnot => (hnot hmem).elim)]
      exact (directPathArcs_compStop N h).le
    · have hzero : ∑ e ∈ N.segArcsIn h Q, directPathArcs N e.1 e.2 = 0 :=
        Finset.sum_eq_zero fun e he => hother e he (fun heq => hmem (heq ▸ he))
      linarith
  have hQ_ge : (2 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hcard
  linarith

/-- Direct compulsory path feasibility: if every segment contains the direct arc
`(f_h, f_{h+1})` and `t` satisfies the compulsory time-window recursion for `directPathArcs N`,
then `(directPathArcs N, t)` is a feasible DAS route. -/
theorem routeFeasible_directPath {N : DASNetwork V n} [NeZero n] {t : Fin (n + 1) → ℝ}
    (hadj : ∀ h : Fin n, (N.segGraph h).Adj (N.compStop h.castSucc) (N.compStop h.succ))
    (ht : CompulsoryTimes N (directPathArcs N) t) :
    RouteFeasible N (directPathArcs N) t :=
  (routeFeasible_iff N (directPathArcs N) t).mpr
    ⟨(isBinaryArcVar_iff N _).mpr fun e _ => directPathArcs_binary N e.1 e.2,
      flowConservation_directPath N hadj,
      ht,
      subtourElim_directPath N⟩

/-- Existential form of direct compulsory path feasibility. -/
theorem exists_routeFeasible_directPath {N : DASNetwork V n} [NeZero n]
    (hadj : ∀ h : Fin n, (N.segGraph h).Adj (N.compStop h.castSucc) (N.compStop h.succ))
    (ht : ∃ t : Fin (n + 1) → ℝ, CompulsoryTimes N (directPathArcs N) t) :
    ∃ t : Fin (n + 1) → ℝ, RouteFeasible N (directPathArcs N) t :=
  let ⟨t, ht'⟩ := ht
  ⟨t, routeFeasible_directPath hadj ht'⟩

/-- Serving no passenger requests (`y = 0`) along the direct compulsory path is feasible for the
full-information MILP whenever direct compulsory arcs exist and satisfy time windows. -/
theorem fullInfoFeasible_directPath_zero {R : Type*} {N : DASNetwork V n} [NeZero n]
    (req : R → DASRequest N) (reqs : Finset R) {t : Fin (n + 1) → ℝ}
    (hadj : ∀ h : Fin n, (N.segGraph h).Adj (N.compStop h.castSucc) (N.compStop h.succ))
    (ht : CompulsoryTimes N (directPathArcs N) t) :
    FullInfoFeasible N req reqs (directPathArcs N) (fun _ => 0) t := by
  have hroute := routeFeasible_directPath hadj ht
  have hbin : IsBinaryArcVar N (directPathArcs N) := ((routeFeasible_iff _ _ _).mp hroute).1
  refine (fullInfoFeasible_iff N req reqs (directPathArcs N) (fun _ => 0) t).mpr ?_
  refine ⟨hroute, (isBinaryReqVar_iff reqs _).mpr fun _ _ => Or.inl rfl, ?_⟩
  rw [requestService_iff]
  exact fun r _ => ⟨originFlow_nonneg hbin, destFlow_nonneg hbin⟩

end DirectCompulsoryPath

end

end Papers.arxiv_2503_07812
