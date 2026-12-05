module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiankuo Zhang, Jingze Li, and Benoit
   Montreuil, "Dynamic Less-Than-Truckload Transportation Planning in Hyperconnected Hub
   Networks with Multi-Carrier Operations", arXiv:2506.10290, https://arxiv.org/abs/2506.10290.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10290.Defs
public import PaperLib.Optimization.Combinatorial.MinPlusClosure

/-!
# Multi-Carrier Hyperconnected LTL Model Theorems & Errata Witnesses (Section 3, Equations (1)–(6))

Proves the structural flow-conservation, fleet-balance, hub-inventory, Figure 1 optimality, and
literal-formulation counterexample theorems for the multi-carrier hyperconnected less-than-truckload
(LTL) service network design formulation from Section 3 of Tiankuo Zhang, Jingze Li, and Benoit
Montreuil, *Dynamic Less-Than-Truckload Transportation Planning in Hyperconnected Hub Networks with
Multi-Carrier Operations* (`paper__1_.tex`, lines 59–74,
Equations (1)–(6)).

## Main declarations

- **Flow conservation and fleet balance**: `HyperconnectedLTL.totalCost_nonneg`,
  `HyperconnectedLTL.isCommodityFlowConserved_iff_timedDivergence`,
  `HyperconnectedLTL.not_isCommodityFlowConserved_of_origin_eq_dest`,
  `HyperconnectedLTL.not_isCommodityFlowConserved_of_deadline_lt_releaseTime`,
  `HyperconnectedLTL.cut_flow_commodity_eq_one`,
  `HyperconnectedLTL.timedDivergence_truck_eq`,
  `HyperconnectedLTL.sum_finalTrucks_eq_sum_initTrucks`,
  `HyperconnectedLTL.sum_minFinalTrucks_le_sum_initTrucks`,
  `HyperconnectedLTL.sum_cut_trucks_eq_sum_initTrucks`,
  `HyperconnectedLTL.hubTruckInventory`,
  `HyperconnectedLTL.isInventoryTrajectory_hubTruckInventory`.
- **Source discrepancies verification**:
  `HyperconnectedLTL.isFinalFleetBoundedLiteral_iff_no_holding`,
  `HyperconnectedLTL.erratum1_holding_at_horizon_counterexample`,
  `HyperconnectedLTL.isArcCapacityFeasible_iff_literal_of_unit_volume`,
  `HyperconnectedLTL.erratum2_overloading_counterexample`,
  `HyperconnectedLTL.erratum2_underpacking_counterexample`.
- **Non-vacuity and optimality witnesses**:
  `HyperconnectedLTL.fig1LTLProblem`, `HyperconnectedLTL.fig1OptimalSchedule`,
  `HyperconnectedLTL.exists_isOptimalSchedule_fig1Network`,
  `HyperconnectedLTL.exists_not_isFeasibleSchedule_fin2`.

## Source correspondence

- `paper__1_.tex`, Section 3 (`lines 59–74`), Equations (1)–(6),
  and Figure 1.

## Formalization Notes

Two discrepancies in the printed formulation (`paper__1_.tex`, lines 70 and 72) are verified with
compiling counterexamples on admissible instances:
1. Equation (5) (line 72) prints $\mathcal{H}^+(n, T)$ (which is always empty) instead of
   $\mathcal{H}^-(n, T)$; `erratum1_holding_at_horizon_counterexample` shows a feasible schedule
   holding a truck into $T$ is rejected by the literal constraint (indeed, no literal-feasible
   schedule exists on that instance).
2. Equation (3) (line 70) omits commodity volume $v_k$ on the left-hand side;
   `erratum2_overloading_counterexample` and `erratum2_underpacking_counterexample` demonstrate
   both truck overloading (two strictly less-than-truckload orders $0 < v_k = 2 < 3 = v^{\max}$
   exceeding capacity together, $2 + 2 > 3$) and underpacking ($v_0 = v_1 = 1/2$ with
   $1/2 + 1/2 \le v^{\max}$ yet $1 + 1 > v^{\max}$).
-/

@[expose] public section

namespace HyperconnectedLTL

open Finset

/-! ### Cost nonnegativity and commodity flow conservation theorems -/

section CommodityFlow

variable {H K S : Type*} [DecidableEq H]

/-- Nonnegativity of `totalCost` for any admissible problem and integral schedule. -/
theorem totalCost_nonneg {P : LTLProblem H K S} {w : LTLSchedule H K S}
    (hP : IsAdmissibleLTLProblem P) (hint : IsScheduleIntegrality P w) :
    0 ≤ totalCost P w := by
  rw [totalCost_def, variableCost_def, fixedTruckCost_def]
  rw [isScheduleIntegrality_iff] at hint
  refine add_nonneg (Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun a ha ↦ ?_)
    (Finset.sum_nonneg fun s hs ↦ Finset.sum_nonneg fun a ha ↦ ?_)
  · have hcx : 0 ≤ P.varCost k a := hP.varCost_nonneg hk ha
    have haT : a ∈ timedArcs P.network := (mem_timedArcs_iff P.network a).mpr (Or.inl ha)
    have hx : (0 : ℝ) ≤ (w.x k a : ℝ) := by
      rcases hint.1 k hk a haT with h0 | h1
      · simp [h0]
      · simp [h1]
    exact mul_nonneg hcx hx
  · have hfa : 0 ≤ P.fixedCost a := hP.fixedCost_nonneg ha
    have haT : a ∈ timedArcs P.network := (mem_timedArcs_iff P.network a).mpr (Or.inl ha)
    have hy : (0 : ℝ) ≤ (w.y s a : ℝ) := by exact_mod_cast hint.2 s hs a haT
    exact mul_nonneg hfa hy

/-- Equation (2) is equivalent to `timedDivergence (timedArcs P.network) (w.x k) i =
commodityRhs P k i` for every `k ∈ P.commodities` and `i ∈ timedNodes P.network`. -/
theorem isCommodityFlowConserved_iff_timedDivergence (P : LTLProblem H K S)
    (w : LTLSchedule H K S) :
    IsCommodityFlowConserved P w ↔
      ∀ k ∈ P.commodities, ∀ i ∈ timedNodes P.network,
        timedDivergence (timedArcs P.network) (w.x k) i = commodityRhs P k i := by
  rw [isCommodityFlowConserved_iff]
  refine forall₂_congr fun k _ ↦ forall₂_congr fun i _ ↦ ?_
  rw [timedDivergence_def, timedOutflow_timedArcs_eq_sum_union, timedInflow_timedArcs_eq_sum_union]

/-- Global conservation excludes coinciding timed origin and destination: if
`(P.origin k, P.releaseTime k) = (P.dest k, P.deadline k)` in `timedNodes P.network`, then
`IsCommodityFlowConserved P w` cannot hold. -/
theorem not_isCommodityFlowConserved_of_origin_eq_dest {P : LTLProblem H K S}
    {w : LTLSchedule H K S} {k : K} (hk : k ∈ P.commodities)
    (ho : (P.origin k, P.releaseTime k) ∈ timedNodes P.network)
    (heq : (P.origin k, P.releaseTime k) = (P.dest k, P.deadline k)) :
    ¬ IsCommodityFlowConserved P w := by
  intro hcons
  have hdiv := (isCommodityFlowConserved_iff_timedDivergence P w).mp hcons k hk
  have hsum : ∑ i ∈ timedNodes P.network, timedDivergence (timedArcs P.network) (w.x k) i = 0 :=
    sum_timedDivergence_eq_zero (timedArcs P.network) (timedNodes P.network)
      (fun _ ha ↦ endpoints_mem_timedNodes_of_mem_timedArcs ha) (w.x k)
  have hrhs : ∑ i ∈ timedNodes P.network,
      timedDivergence (timedArcs P.network) (w.x k) i = 1 := by
    calc ∑ i ∈ timedNodes P.network, timedDivergence (timedArcs P.network) (w.x k) i
        = ∑ i ∈ timedNodes P.network, commodityRhs P k i :=
            Finset.sum_congr rfl fun i hi ↦ hdiv i hi
      _ = ∑ i ∈ timedNodes P.network,
            (if i = (P.origin k, P.releaseTime k) then (1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [commodityRhs_def, ← heq]
            split_ifs <;> rfl
      _ = 1 := by simp [ho]
  omega

/-- Time-order infeasibility via `sum_timedDivergence_subset_eq`: if all physical transit times are
at least `1`, `0 ≤ w.x k a` on `timedArcs P.network`, `(P.dest k, P.deadline k) ∈ timedNodes
P.network`, and `P.deadline k < P.releaseTime k`, then `IsCommodityFlowConserved P w` fails. -/
theorem not_isCommodityFlowConserved_of_deadline_lt_releaseTime {P : LTLProblem H K S}
    {w : LTLSchedule H K S} (hpos : ∀ e ∈ P.network.arcs, 1 ≤ P.network.transitTime e)
    {k : K} (hk : k ∈ P.commodities)
    (hd : (P.dest k, P.deadline k) ∈ timedNodes P.network)
    (hlt : P.deadline k < P.releaseTime k)
    (hx_nonneg : ∀ a ∈ timedArcs P.network, 0 ≤ w.x k a) :
    ¬ IsCommodityFlowConserved P w := by
  intro hcons
  have hdiv := (isCommodityFlowConserved_iff_timedDivergence P w).mp hcons k hk
  let C : Finset (H × ℕ) := (timedNodes P.network).filter fun i ↦ i.2 ≤ P.deadline k
  have hC_sub : C ⊆ timedNodes P.network := Finset.filter_subset _ _
  have hbal := sum_timedDivergence_subset_eq (timedArcs P.network) (timedNodes P.network)
    (fun _ ha ↦ endpoints_mem_timedNodes_of_mem_timedArcs ha) (w.x k) C hC_sub
  have ho_not_C : (P.origin k, P.releaseTime k) ∉ C := by
    simp only [C, Finset.mem_filter]
    omega
  have hd_in_C : (P.dest k, P.deadline k) ∈ C :=
    Finset.mem_filter.mpr ⟨hd, le_rfl⟩
  have hlhs : ∑ i ∈ C, timedDivergence (timedArcs P.network) (w.x k) i = -1 := by
    calc ∑ i ∈ C, timedDivergence (timedArcs P.network) (w.x k) i
        = ∑ i ∈ C, commodityRhs P k i :=
            Finset.sum_congr rfl fun i hi ↦ hdiv i (hC_sub hi)
      _ = ∑ i ∈ C, if i = (P.dest k, P.deadline k) then (-1 : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hne : i ≠ (P.origin k, P.releaseTime k) := fun h ↦ ho_not_C (h ▸ hi)
            rw [commodityRhs_def]
            simp only [hne, ↓reduceIte]
      _ = -1 := by simp [hd_in_C]
  have hin_empty : (timedArcs P.network).filter (fun a ↦ a.1 ∉ C ∧ a.2 ∈ C) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rw [Finset.mem_filter] at ha
    rcases ha with ⟨haA, ha1, ha2⟩
    have htime := fst_time_lt_snd_time_of_mem_timedArcs hpos haA
    have ha1_node := (endpoints_mem_timedNodes_of_mem_timedArcs haA).1
    have ha2_le : a.2.2 ≤ P.deadline k := (Finset.mem_filter.mp ha2).2
    exact ha1 (Finset.mem_filter.mpr ⟨ha1_node, by omega⟩)
  have hout_nonneg :
      0 ≤ ∑ a ∈ (timedArcs P.network).filter (fun a ↦ a.1 ∈ C ∧ a.2 ∉ C), w.x k a :=
    Finset.sum_nonneg fun a ha ↦ hx_nonneg a (Finset.mem_filter.mp ha).1
  rw [hlhs, hin_empty, Finset.sum_empty, sub_zero] at hbal
  omega

/-- **Time-cut commodity flow invariant**: for any commodity `k ∈ P.commodities` with
`(P.origin k, P.releaseTime k) ∈ timedNodes P.network` and `P.releaseTime k ≤ t < P.deadline k`,
the net flow of `w.x k` crossing from `{i ∈ timedNodes P.network | i.2 ≤ t}` to
`{i ∈ timedNodes P.network | t < i.2}` equals `1`. -/
theorem cut_flow_commodity_eq_one {P : LTLProblem H K S} {w : LTLSchedule H K S}
    (hcons : IsCommodityFlowConserved P w) {k : K} (hk : k ∈ P.commodities)
    (ho : (P.origin k, P.releaseTime k) ∈ timedNodes P.network)
    {t : ℕ} (hrt : P.releaseTime k ≤ t) (htl : t < P.deadline k) :
    (∑ a ∈ (timedArcs P.network).filter
        (fun a ↦ a.1 ∈ (timedNodes P.network).filter (fun i ↦ i.2 ≤ t) ∧
          a.2 ∉ (timedNodes P.network).filter (fun i ↦ i.2 ≤ t)), w.x k a) -
      (∑ a ∈ (timedArcs P.network).filter
        (fun a ↦ a.1 ∉ (timedNodes P.network).filter (fun i ↦ i.2 ≤ t) ∧
          a.2 ∈ (timedNodes P.network).filter (fun i ↦ i.2 ≤ t)), w.x k a) = 1 := by
  let C : Finset (H × ℕ) := (timedNodes P.network).filter fun i ↦ i.2 ≤ t
  have hC_sub : C ⊆ timedNodes P.network := Finset.filter_subset _ _
  have hbal := sum_timedDivergence_subset_eq (timedArcs P.network) (timedNodes P.network)
    (fun _ ha ↦ endpoints_mem_timedNodes_of_mem_timedArcs ha) (w.x k) C hC_sub
  have ho_in_C : (P.origin k, P.releaseTime k) ∈ C := Finset.mem_filter.mpr ⟨ho, hrt⟩
  have hd_not_C : (P.dest k, P.deadline k) ∉ C := by
    simp only [C, Finset.mem_filter]
    omega
  have hdiv := (isCommodityFlowConserved_iff_timedDivergence P w).mp hcons k hk
  have hlhs : ∑ i ∈ C, timedDivergence (timedArcs P.network) (w.x k) i = 1 := by
    calc ∑ i ∈ C, timedDivergence (timedArcs P.network) (w.x k) i
        = ∑ i ∈ C, commodityRhs P k i :=
            Finset.sum_congr rfl fun i hi ↦ hdiv i (hC_sub hi)
      _ = ∑ i ∈ C, if i = (P.origin k, P.releaseTime k) then (1 : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [commodityRhs_def]
            split_ifs with h1 h2
            · rfl
            · exact False.elim (hd_not_C (h2 ▸ hi))
            · rfl
      _ = 1 := by simp [ho_in_C]
  rw [← hbal, hlhs]

end CommodityFlow

/-! ### Truck flow conservation, total fleet balance, and `Optimization.IsInventoryTrajectory` -/

section TruckFleetBalance

variable {H K S : Type*} [DecidableEq H]

/-- Pointwise `timedDivergence` of a carrier's truck flow `w.y s` at every timed node
`i ∈ timedNodes P.network` under initial fleet matching and intermediate truck conservation. -/
theorem timedDivergence_truck_eq {P : LTLProblem H K S} {w : LTLSchedule H K S}
    (hpos : ∀ e ∈ P.network.arcs, 1 ≤ P.network.transitTime e)
    (hinit : IsInitialFleetMatched P w) (hcons : IsTruckFlowConserved P w)
    {s : S} (hs : s ∈ P.carriers) {i : H × ℕ} (hi : i ∈ timedNodes P.network) :
    timedDivergence (timedArcs P.network) (w.y s) i =
      if i.2 = 0 then (P.initTrucks s i.1 : ℤ)
      else if i.2 = P.network.horizon then
        -∑ a ∈ movingInArcs P.network i ∪ holdingInArcs P.network i, w.y s a
      else 0 := by
  rcases i with ⟨n, t⟩
  rcases (mem_timedNodes_iff P.network (n, t)).mp hi with ⟨hn, htT⟩
  rw [timedDivergence_def, timedOutflow_timedArcs_eq_sum_union, timedInflow_timedArcs_eq_sum_union]
  by_cases ht0 : t = 0
  · subst ht0
    simp only [↓reduceIte, movingInArcs_zero_eq_empty hpos n, holdingInArcs_zero_eq_empty,
      Finset.empty_union, Finset.sum_empty, sub_zero]
    exact (isInitialFleetMatched_iff P w).mp hinit s hs n hn
  · simp only [ht0, ↓reduceIte]
    by_cases hth : t = P.network.horizon
    · subst hth
      simp only [↓reduceIte, movingOutArcs_horizon_eq_empty hpos n,
        holdingOutArcs_horizon_eq_empty P.network n, Finset.empty_union, Finset.sum_empty,
        zero_sub]
    · simp only [hth, ↓reduceIte]
      have htmem : t ∈ timeInstances P.network := (mem_timeInstances_iff P.network t).mpr htT
      exact sub_eq_zero.mpr ((isTruckFlowConserved_iff P w).mp hcons s hs n hn t htmem ht0 hth)

/-- **Global fleet conservation**: at the planning horizon $T > 0$, total arriving trucks of each
carrier $s$ across all hubs equals total initial trucks $\sum_{n \in \mathcal{N}^P} m_{sn}^0$. -/
theorem sum_finalTrucks_eq_sum_initTrucks {P : LTLProblem H K S} {w : LTLSchedule H K S}
    (hpos : ∀ e ∈ P.network.arcs, 1 ≤ P.network.transitTime e)
    (hT : 0 < P.network.horizon)
    (hinit : IsInitialFleetMatched P w) (hcons : IsTruckFlowConserved P w)
    {s : S} (hs : s ∈ P.carriers) :
    ∑ n ∈ P.network.hubs,
      (∑ a ∈ movingInArcs P.network (n, P.network.horizon) ∪
        holdingInArcs P.network (n, P.network.horizon), w.y s a) =
      ∑ n ∈ P.network.hubs, (P.initTrucks s n : ℤ) := by
  have hsum_zero : ∑ i ∈ timedNodes P.network, timedDivergence (timedArcs P.network) (w.y s) i =
      0 :=
    sum_timedDivergence_eq_zero (timedArcs P.network) (timedNodes P.network)
      (fun _ ha ↦ endpoints_mem_timedNodes_of_mem_timedArcs ha) (w.y s)
  have hsum_rewrite :
      ∑ i ∈ timedNodes P.network, timedDivergence (timedArcs P.network) (w.y s) i =
        (∑ n ∈ P.network.hubs, (P.initTrucks s n : ℤ)) -
          ∑ n ∈ P.network.hubs,
            (∑ a ∈ movingInArcs P.network (n, P.network.horizon) ∪
              holdingInArcs P.network (n, P.network.horizon), w.y s a) := by
    rw [timedNodes_def, Finset.sum_product_right]
    have hpt : ∀ t ∈ timeInstances P.network,
        (∑ n ∈ P.network.hubs, timedDivergence (timedArcs P.network) (w.y s) (n, t)) =
          if t = 0 then ∑ n ∈ P.network.hubs, (P.initTrucks s n : ℤ)
          else if t = P.network.horizon then
            -∑ n ∈ P.network.hubs,
              (∑ a ∈ movingInArcs P.network (n, P.network.horizon) ∪
                holdingInArcs P.network (n, P.network.horizon), w.y s a)
          else 0 := by
      intro t ht
      have hsub : ∀ n ∈ P.network.hubs,
          timedDivergence (timedArcs P.network) (w.y s) (n, t) =
            if t = 0 then (P.initTrucks s n : ℤ)
            else if t = P.network.horizon then
              -∑ a ∈ movingInArcs P.network (n, P.network.horizon) ∪
                holdingInArcs P.network (n, P.network.horizon), w.y s a
            else 0 := by
        intro n hn
        have hi : (n, t) ∈ timedNodes P.network :=
          (mem_timedNodes_iff P.network (n, t)).mpr
            ⟨hn, (mem_timeInstances_iff P.network t).mp ht⟩
        rw [timedDivergence_truck_eq hpos hinit hcons hs hi]
        split_ifs with h0 hT'
        · rfl
        · subst hT'; rfl
        · rfl
      rw [Finset.sum_congr rfl hsub]
      split_ifs <;> simp [Finset.sum_neg_distrib]
    rw [Finset.sum_congr rfl hpt]
    have h0mem : 0 ∈ timeInstances P.network := zero_mem_timeInstances P.network
    have hTmem : P.network.horizon ∈ timeInstances P.network := horizon_mem_timeInstances P.network
    have hTne0 : P.network.horizon ≠ 0 := by omega
    let initSum : ℤ := ∑ n ∈ P.network.hubs, (P.initTrucks s n : ℤ)
    let finSum : ℤ := ∑ n ∈ P.network.hubs,
      ∑ a ∈ movingInArcs P.network (n, P.network.horizon) ∪
        holdingInArcs P.network (n, P.network.horizon), w.y s a
    have hsplit : ∀ x ∈ timeInstances P.network,
        (if x = 0 then initSum else if x = P.network.horizon then -finSum else 0) =
          (if x = 0 then initSum else 0) +
            (if x = P.network.horizon then -finSum else 0) := by
      intro x _
      split_ifs with hx0 hxT
      · exact False.elim (hTne0 (hxT ▸ hx0))
      · rw [add_zero]
      · rw [zero_add]
      · rw [add_zero]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hs1 : ∑ x ∈ timeInstances P.network, (if x = 0 then initSum else 0) = initSum := by
      simp [h0mem]
    have hs2 : ∑ x ∈ timeInstances P.network,
        (if x = 0 then initSum else 0) = initSum := hs1
    have hs2' : ∑ x ∈ timeInstances P.network,
        (if x = P.network.horizon then -finSum else 0) = -finSum := by
      simp [hTmem]
    rw [hs1, hs2', sub_eq_add_neg]
  rw [hsum_rewrite] at hsum_zero
  omega

/-- Necessary fleet feasibility condition: under Equation (4)–(6), total required final trucks of
each carrier `s` cannot exceed its total initial trucks (`∑ n, m_{sn}^T ≤ ∑ n, m_{sn}^0`). -/
theorem sum_minFinalTrucks_le_sum_initTrucks {P : LTLProblem H K S} {w : LTLSchedule H K S}
    (hpos : ∀ e ∈ P.network.arcs, 1 ≤ P.network.transitTime e)
    (hT : 0 < P.network.horizon)
    (hinit : IsInitialFleetMatched P w) (hfin : IsFinalFleetBounded P w)
    (hcons : IsTruckFlowConserved P w) {s : S} (hs : s ∈ P.carriers) :
    ∑ n ∈ P.network.hubs, P.minFinalTrucks s n ≤ ∑ n ∈ P.network.hubs, P.initTrucks s n := by
  have hle : ∑ n ∈ P.network.hubs, (P.minFinalTrucks s n : ℤ) ≤
      ∑ n ∈ P.network.hubs,
        ∑ a ∈ movingInArcs P.network (n, P.network.horizon) ∪
          holdingInArcs P.network (n, P.network.horizon), w.y s a :=
    Finset.sum_le_sum fun n hn ↦ (isFinalFleetBounded_iff P w).mp hfin s hs n hn
  rw [sum_finalTrucks_eq_sum_initTrucks hpos hT hinit hcons hs] at hle
  exact_mod_cast hle

/-- **Time-cut fleet conservation**: for any time `t < P.network.horizon`, the net truck flow of
carrier `s` crossing from `{i ∈ timedNodes P.network | i.2 ≤ t}` to
`{i ∈ timedNodes P.network | t < i.2}` equals `∑ n ∈ P.network.hubs, (P.initTrucks s n : ℤ)`. -/
theorem sum_cut_trucks_eq_sum_initTrucks {P : LTLProblem H K S} {w : LTLSchedule H K S}
    (hpos : ∀ e ∈ P.network.arcs, 1 ≤ P.network.transitTime e)
    (hinit : IsInitialFleetMatched P w) (hcons : IsTruckFlowConserved P w)
    {s : S} (hs : s ∈ P.carriers) {t : ℕ} (ht : t < P.network.horizon) :
    (∑ a ∈ (timedArcs P.network).filter
        (fun a ↦ a.1 ∈ (timedNodes P.network).filter (fun i ↦ i.2 ≤ t) ∧
          a.2 ∉ (timedNodes P.network).filter (fun i ↦ i.2 ≤ t)), w.y s a) -
      (∑ a ∈ (timedArcs P.network).filter
        (fun a ↦ a.1 ∉ (timedNodes P.network).filter (fun i ↦ i.2 ≤ t) ∧
          a.2 ∈ (timedNodes P.network).filter (fun i ↦ i.2 ≤ t)), w.y s a) =
      ∑ n ∈ P.network.hubs, (P.initTrucks s n : ℤ) := by
  let C : Finset (H × ℕ) := (timedNodes P.network).filter fun i ↦ i.2 ≤ t
  have hC_sub : C ⊆ timedNodes P.network := Finset.filter_subset _ _
  have hbal := sum_timedDivergence_subset_eq (timedArcs P.network) (timedNodes P.network)
    (fun _ ha ↦ endpoints_mem_timedNodes_of_mem_timedArcs ha) (w.y s) C hC_sub
  have hlhs : ∑ i ∈ C, timedDivergence (timedArcs P.network) (w.y s) i =
      ∑ n ∈ P.network.hubs, (P.initTrucks s n : ℤ) := by
    have hC_eq : C = P.network.hubs ×ˢ Finset.range (t + 1) := by
      ext ⟨n, u⟩
      simp only [C, Finset.mem_filter, mem_timedNodes_iff, Finset.mem_product, Finset.mem_range]
      exact ⟨fun ⟨⟨hn, _⟩, hut⟩ ↦ ⟨hn, Nat.lt_succ_of_le hut⟩,
        fun ⟨hn, hut⟩ ↦ ⟨⟨hn, (Nat.le_of_lt_succ hut).trans ht.le⟩, Nat.le_of_lt_succ hut⟩⟩
    rw [hC_eq, Finset.sum_product_right]
    have h0mem : 0 ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ t)
    have hpt : ∀ u ∈ Finset.range (t + 1),
        (∑ n ∈ P.network.hubs, timedDivergence (timedArcs P.network) (w.y s) (n, u)) =
          if u = 0 then ∑ n ∈ P.network.hubs, (P.initTrucks s n : ℤ) else 0 := by
      intro u hu
      have hu_lt : u < P.network.horizon := lt_of_lt_of_le (Finset.mem_range.mp hu) ht
      have hsub : ∀ n ∈ P.network.hubs,
          timedDivergence (timedArcs P.network) (w.y s) (n, u) =
            if u = 0 then (P.initTrucks s n : ℤ) else 0 := by
        intro n hn
        have hi : (n, u) ∈ timedNodes P.network :=
          (mem_timedNodes_iff P.network (n, u)).mpr ⟨hn, hu_lt.le⟩
        rw [timedDivergence_truck_eq hpos hinit hcons hs hi]
        split_ifs with h0 hT'
        · rfl
        · exact False.elim (hu_lt.ne hT')
        · rfl
      rw [Finset.sum_congr rfl hsub]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hpt]
    simp [h0mem]
  rw [← hbal, hlhs]

end TruckFleetBalance

/-! #### Bridge to `Optimization.IsInventoryTrajectory` under unit transit times -/

section InventoryBridge

namespace Optimization

/-- Total departures from hub `h` at time `t` under departure incidence `A_S` and flow `x`. -/
def hubDepartures {H' E' R : Type*} [Fintype E'] [AddCommMonoid R] [Mul R]
    (A_S : H' → E' → R) (x : E' → ℕ → R) (h : H') (t : ℕ) : R :=
  ∑ e : E', A_S h e * x e t

lemma hubDepartures_apply {H' E' R : Type*} [Fintype E'] [AddCommMonoid R] [Mul R]
    (A_S : H' → E' → R) (x : E' → ℕ → R) (h : H') (t : ℕ) :
    hubDepartures A_S x h t = ∑ e : E', A_S h e * x e t := rfl

/-- Total arrivals at hub `h` at time `t` under arrival incidence `A_E` and flow `x`. -/
def hubArrivals {H' E' R : Type*} [Fintype E'] [AddCommMonoid R] [Mul R]
    (A_E : H' → E' → R) (x : E' → ℕ → R) (h : H') (t : ℕ) : R :=
  ∑ e : E', A_E h e * x e t

lemma hubArrivals_apply {H' E' R : Type*} [Fintype E'] [AddCommMonoid R] [Mul R]
    (A_E : H' → E' → R) (x : E' → ℕ → R) (h : H') (t : ℕ) :
    hubArrivals A_E x h t = ∑ e : E', A_E h e * x e t := rfl

/-- Flow-balance inventory trajectory predicate starting at `t₀`. -/
def IsInventoryTrajectory {H' E' R : Type*} [Fintype E'] [AddCommGroup R] [Mul R]
    (A_S A_E : H' → E' → R) (x : E' → ℕ → R) (init : H' → R)
    (inv : H' → ℕ → R) (t₀ : ℕ) : Prop :=
  (∀ h : H', inv h t₀ = init h) ∧
    (∀ (h : H') (t : ℕ), t₀ ≤ t →
      inv h (t + 1) = inv h t - hubDepartures A_S x h t + hubArrivals A_E x h t)

end Optimization

/-- Unit-time physical-arc truck dispatch flow `x(e, t) = Y_{s, ((e.1, t), (e.2, t + 1))}` for
`t < T` and `0` otherwise. -/
def unitTimeArcTruckFlow {H K S : Type*} (P : LTLProblem H K S) (w : LTLSchedule H K S) (s : S)
    (e : ↥P.network.arcs) (t : ℕ) : ℤ :=
  if t < P.network.horizon then w.y s ((e.1.1, t), (e.1.2, t + 1)) else 0

lemma unitTimeArcTruckFlow_def {H K S : Type*} (P : LTLProblem H K S) (w : LTLSchedule H K S)
    (s : S) (e : ↥P.network.arcs) (t : ℕ) :
    unitTimeArcTruckFlow P w s e t =
      if t < P.network.horizon then w.y s ((e.1.1, t), (e.1.2, t + 1)) else 0 := rfl

@[simp, grind =]
lemma unitTimeArcTruckFlow_apply {H K S : Type*} (P : LTLProblem H K S) (w : LTLSchedule H K S)
    (s : S) (e : ↥P.network.arcs) (t : ℕ) :
    unitTimeArcTruckFlow P w s e t =
      if t < P.network.horizon then w.y s ((e.1.1, t), (e.1.2, t + 1)) else 0 := rfl

variable {H K S : Type*} [DecidableEq H]

/-- Hub truck inventory at physical hub `h : ↥P.network.hubs` and time `t` (tracking trucks
holding at `h` from `t` to `t + 1` or departing `h` at `t` for `t < T`, arriving at `T`, and
constant thereafter). -/
def hubTruckInventory (P : LTLProblem H K S) (w : LTLSchedule H K S) (s : S)
    (h : ↥P.network.hubs) (t : ℕ) : ℤ :=
  if t < P.network.horizon then
    ∑ a ∈ movingOutArcs P.network (h.1, t) ∪ holdingOutArcs P.network (h.1, t), w.y s a
  else
    ∑ a ∈ movingInArcs P.network (h.1, P.network.horizon) ∪
      holdingInArcs P.network (h.1, P.network.horizon), w.y s a

lemma hubTruckInventory_def (P : LTLProblem H K S) (w : LTLSchedule H K S) (s : S)
    (h : ↥P.network.hubs) (t : ℕ) :
    hubTruckInventory P w s h t =
      if t < P.network.horizon then
        ∑ a ∈ movingOutArcs P.network (h.1, t) ∪ holdingOutArcs P.network (h.1, t), w.y s a
      else
        ∑ a ∈ movingInArcs P.network (h.1, P.network.horizon) ∪
          holdingInArcs P.network (h.1, P.network.horizon), w.y s a := rfl

@[simp, grind =]
lemma hubTruckInventory_apply (P : LTLProblem H K S) (w : LTLSchedule H K S) (s : S)
    (h : ↥P.network.hubs) (t : ℕ) :
    hubTruckInventory P w s h t =
      if t < P.network.horizon then
        ∑ a ∈ movingOutArcs P.network (h.1, t) ∪ holdingOutArcs P.network (h.1, t), w.y s a
      else
        ∑ a ∈ movingInArcs P.network (h.1, P.network.horizon) ∪
          holdingInArcs P.network (h.1, P.network.horizon), w.y s a := rfl

/-- Departure incidence matrix $A_S$ for physical arcs `e : ↥P.network.arcs`. -/
def physicalDepartureIncidence (P : LTLProblem H K S)
    (h : ↥P.network.hubs) (e : ↥P.network.arcs) : ℤ :=
  if e.1.1 = h.1 then 1 else 0

lemma physicalDepartureIncidence_def (P : LTLProblem H K S)
    (h : ↥P.network.hubs) (e : ↥P.network.arcs) :
    physicalDepartureIncidence P h e = if e.1.1 = h.1 then 1 else 0 := rfl

@[simp, grind =]
lemma physicalDepartureIncidence_apply (P : LTLProblem H K S)
    (h : ↥P.network.hubs) (e : ↥P.network.arcs) :
    physicalDepartureIncidence P h e = if e.1.1 = h.1 then 1 else 0 := rfl

/-- Arrival incidence matrix $A_E$ for physical arcs `e : ↥P.network.arcs`. -/
def physicalArrivalIncidence (P : LTLProblem H K S)
    (h : ↥P.network.hubs) (e : ↥P.network.arcs) : ℤ :=
  if e.1.2 = h.1 then 1 else 0

lemma physicalArrivalIncidence_def (P : LTLProblem H K S)
    (h : ↥P.network.hubs) (e : ↥P.network.arcs) :
    physicalArrivalIncidence P h e = if e.1.2 = h.1 then 1 else 0 := rfl

@[simp, grind =]
lemma physicalArrivalIncidence_apply (P : LTLProblem H K S)
    (h : ↥P.network.hubs) (e : ↥P.network.arcs) :
    physicalArrivalIncidence P h e = if e.1.2 = h.1 then 1 else 0 := rfl

private lemma sum_movingOutArcs_unitTime (P : LTLProblem H K S)
    (hWF : IsWellFormedPhysicalNetwork P.network)
    (hunit : ∀ e ∈ P.network.arcs, P.network.transitTime e = 1) (w : LTLSchedule H K S) (s : S)
    (h : ↥P.network.hubs) {t : ℕ} (ht : t < P.network.horizon) :
    ∑ a ∈ movingOutArcs P.network (h.1, t), w.y s a =
      Optimization.hubDepartures (physicalDepartureIncidence P)
        (unitTimeArcTruckFlow P w s) h t := by
  classical
  rw [Optimization.hubDepartures_apply]
  have hrhs : (∑ e : ↥P.network.arcs,
      physicalDepartureIncidence P h e * unitTimeArcTruckFlow P w s e t) =
      ∑ e ∈ (Finset.univ : Finset ↥P.network.arcs).filter (fun e ↦ e.1.1 = h.1),
        w.y s ((e.1.1, t), (e.1.2, t + 1)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [ht]
  rw [hrhs]
  symm
  refine Finset.sum_bij (fun e _ ↦ ((e.1.1, t), (e.1.2, t + 1))) ?_ ?_ ?_ ?_
  · intro e he
    have he1 : e.1.1 = h.1 := (Finset.mem_filter.mp he).2
    rw [mem_movingOutArcs_iff, mem_movingArcs_iff, mem_timedNodes_iff, mem_timedNodes_iff]
    refine ⟨⟨⟨hWF.fst_mem_hubs e.2, ht.le⟩, ⟨hWF.snd_mem_hubs e.2, ht⟩, e.2, ?_⟩, ?_⟩
    · dsimp only
      rw [hunit e.1 e.2]
    · dsimp only
      rw [he1]
  · intro e₁ _ e₂ _ heq
    have h1 := congrArg (fun x : (H × ℕ) × (H × ℕ) ↦ x.1.1) heq
    have h2 := congrArg (fun x : (H × ℕ) × (H × ℕ) ↦ x.2.1) heq
    exact Subtype.ext (Prod.ext h1 h2)
  · intro p ha
    rcases p with ⟨⟨u, s₁⟩, ⟨v, s₂⟩⟩
    rw [mem_movingOutArcs_iff, mem_movingArcs_iff] at ha
    rcases ha with ⟨⟨_, _, harc, hs2⟩, h1⟩
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    have htau : s₂ = s₁ + 1 := by
      dsimp only at hs2
      rw [hunit (h.1, v) harc] at hs2
      exact hs2
    subst htau
    exact ⟨⟨(h.1, v), harc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro _ _; rfl

private lemma sum_movingInArcs_unitTime (P : LTLProblem H K S)
    (hWF : IsWellFormedPhysicalNetwork P.network)
    (hunit : ∀ e ∈ P.network.arcs, P.network.transitTime e = 1) (w : LTLSchedule H K S) (s : S)
    (h : ↥P.network.hubs) {t : ℕ} (ht : t < P.network.horizon) :
    ∑ a ∈ movingInArcs P.network (h.1, t + 1), w.y s a =
      Optimization.hubArrivals (physicalArrivalIncidence P) (unitTimeArcTruckFlow P w s) h t := by
  classical
  rw [Optimization.hubArrivals_apply]
  have hrhs : (∑ e : ↥P.network.arcs,
      physicalArrivalIncidence P h e * unitTimeArcTruckFlow P w s e t) =
      ∑ e ∈ (Finset.univ : Finset ↥P.network.arcs).filter (fun e ↦ e.1.2 = h.1),
        w.y s ((e.1.1, t), (e.1.2, t + 1)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [ht]
  rw [hrhs]
  symm
  refine Finset.sum_bij (fun e _ ↦ ((e.1.1, t), (e.1.2, t + 1))) ?_ ?_ ?_ ?_
  · intro e he
    have he2 : e.1.2 = h.1 := (Finset.mem_filter.mp he).2
    rw [mem_movingInArcs_iff, mem_movingArcs_iff, mem_timedNodes_iff, mem_timedNodes_iff]
    refine ⟨⟨⟨hWF.fst_mem_hubs e.2, ht.le⟩, ⟨hWF.snd_mem_hubs e.2, ht⟩, e.2, ?_⟩, ?_⟩
    · dsimp only
      rw [hunit e.1 e.2]
    · dsimp only
      rw [he2]
  · intro e₁ _ e₂ _ heq
    have h1 := congrArg (fun x : (H × ℕ) × (H × ℕ) ↦ x.1.1) heq
    have h2 := congrArg (fun x : (H × ℕ) × (H × ℕ) ↦ x.2.1) heq
    exact Subtype.ext (Prod.ext h1 h2)
  · intro p ha
    rcases p with ⟨⟨u, s₁⟩, ⟨v, s₂⟩⟩
    rw [mem_movingInArcs_iff, mem_movingArcs_iff] at ha
    rcases ha with ⟨⟨_, _, harc, hs2⟩, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, hs2eq⟩
    have htau : s₁ = t := by
      dsimp only at hs2 hs2eq
      rw [hunit (u, h.1) harc] at hs2
      omega
    subst htau
    have hs2_succ : s₂ = s₁ + 1 := hs2eq
    subst hs2_succ
    exact ⟨⟨(u, h.1), harc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro _ _; rfl

/-- **Bridge to `Optimization.IsInventoryTrajectory`**: when all physical arcs have unit transit
time `τ(e) = 1` and $0 < T$, any truck-conserving schedule induces an
`Optimization.IsInventoryTrajectory` on `↥P.network.hubs` from `t = 0`. -/
theorem isInventoryTrajectory_hubTruckInventory {P : LTLProblem H K S}
    {w : LTLSchedule H K S} (hWF : IsWellFormedPhysicalNetwork P.network)
    (hunit : ∀ e ∈ P.network.arcs, P.network.transitTime e = 1)
    (hT : 0 < P.network.horizon)
    (hinit : IsInitialFleetMatched P w) (hcons : IsTruckFlowConserved P w)
    {s : S} (hs : s ∈ P.carriers) :
    Optimization.IsInventoryTrajectory
      (physicalDepartureIncidence P) (physicalArrivalIncidence P)
      (unitTimeArcTruckFlow P w s)
      (fun h ↦ (P.initTrucks s h.1 : ℤ))
      (hubTruckInventory P w s) 0 := by
  refine ⟨fun h ↦ ?_, fun h t _ ↦ ?_⟩
  · simp [hT, (isInitialFleetMatched_iff P w).mp hinit s hs h.1 h.2]
  · by_cases ht : t < P.network.horizon
    · have hout_split :
          ∑ a ∈ movingOutArcs P.network (h.1, t) ∪ holdingOutArcs P.network (h.1, t), w.y s a =
            (∑ a ∈ movingOutArcs P.network (h.1, t), w.y s a) +
              w.y s ((h.1, t), (h.1, t + 1)) := by
        rw [Finset.sum_union
          (disjoint_movingOutArcs_holdingOutArcs P.network (fun _ he ↦ hWF.fst_ne_snd he) _),
          holdingOutArcs_of_lt P.network h.2 ht, Finset.sum_singleton]
      have hin_split :
          ∑ a ∈ movingInArcs P.network (h.1, t + 1) ∪ holdingInArcs P.network (h.1, t + 1),
              w.y s a =
            (∑ a ∈ movingInArcs P.network (h.1, t + 1), w.y s a) +
              w.y s ((h.1, t), (h.1, t + 1)) := by
        rw [Finset.sum_union
          (disjoint_movingInArcs_holdingInArcs P.network (fun _ he ↦ hWF.fst_ne_snd he) _),
          holdingInArcs_of_pos P.network h.2 (Nat.succ_pos t) ht, Finset.sum_singleton]
        rfl
      have hcur : hubTruckInventory P w s h t =
          (∑ a ∈ movingOutArcs P.network (h.1, t), w.y s a) + w.y s ((h.1, t), (h.1, t + 1)) := by
        simp only [hubTruckInventory_apply, ht, ↓reduceIte, hout_split]
      have hnext : hubTruckInventory P w s h (t + 1) =
          (∑ a ∈ movingInArcs P.network (h.1, t + 1), w.y s a) +
            w.y s ((h.1, t), (h.1, t + 1)) := by
        by_cases ht1 : t + 1 < P.network.horizon
        · simp only [hubTruckInventory_apply, ht1, ↓reduceIte]
          have hcon := (isTruckFlowConserved_iff P w).mp hcons s hs h.1 h.2 (t + 1)
            ((mem_timeInstances_iff P.network (t + 1)).mpr ht1.le) (Nat.succ_ne_zero t) ht1.ne
          rw [hcon, hin_split]
        · have ht1eq : t + 1 = P.network.horizon := by omega
          simp only [hubTruckInventory_apply, ht1, ↓reduceIte]
          rw [← ht1eq, hin_split]
      rw [hnext, hcur, sum_movingOutArcs_unitTime P hWF hunit w s h ht,
        sum_movingInArcs_unitTime P hWF hunit w s h ht]
      abel
    · have ht1 : ¬ t + 1 < P.network.horizon := by omega
      have hdep0 : Optimization.hubDepartures (physicalDepartureIncidence P)
          (unitTimeArcTruckFlow P w s) h t = 0 := by
        simp [Optimization.hubDepartures_apply, ht]
      have harr0 : Optimization.hubArrivals (physicalArrivalIncidence P)
          (unitTimeArcTruckFlow P w s) h t = 0 := by
        simp [Optimization.hubArrivals_apply, ht]
      rw [hdep0, harr0, sub_zero, add_zero]
      simp only [hubTruckInventory_apply, ht, ht1, ↓reduceIte]

end InventoryBridge

/-! ### Source discrepancies verification (Equations (3) and (5)) -/

section SourceErrata

variable {H K S : Type*} [DecidableEq H]

/-- Because $\mathcal{H}^+(n, T) = \emptyset$, the literal Equation (5) collapses to bounding only
moving arrivals $\mathcal{A}^-(n, T)$ and ignores all trucks remaining at hub $n$ via holding arcs
$\mathcal{H}^-(n, T)$. -/
theorem isFinalFleetBoundedLiteral_iff_no_holding (P : LTLProblem H K S)
    (w : LTLSchedule H K S) :
    IsFinalFleetBoundedLiteral P w ↔
      ∀ s ∈ P.carriers, ∀ n ∈ P.network.hubs,
        (P.minFinalTrucks s n : ℤ) ≤
          ∑ a ∈ movingInArcs P.network (n, P.network.horizon), w.y s a := by
  rw [isFinalFleetBoundedLiteral_iff]
  refine forall₂_congr fun s _ ↦ forall₂_congr fun n _ ↦ ?_
  rw [holdingOutArcs_horizon_eq_empty, Finset.union_empty]

/-- Minimal 2-hub, 1-arc physical network with unit transit time used in errata and feasibility
witnesses. -/
def twoHubNetwork (horizon : ℕ) : PhysicalNetwork (Fin 2) where
  hubs := Finset.univ
  arcs := {(0, 1)}
  transitTime := fun _ ↦ 1
  horizon := horizon

/-- `twoHubNetwork horizon` is a well-formed physical network. -/
theorem isWellFormed_twoHubNetwork (horizon : ℕ) :
    IsWellFormedPhysicalNetwork (twoHubNetwork horizon) := by
  intro e he
  rw [twoHubNetwork, Finset.mem_singleton] at he
  subst he
  simp [twoHubNetwork]

/-- Admissible 2-hub, 1-commodity, 1-carrier instance with $T = 2$ used in
`erratum1_holding_at_horizon_counterexample`. -/
def erratum1Problem : LTLProblem (Fin 2) (Fin 1) (Fin 1) where
  network := twoHubNetwork 2
  commodities := {0}
  origin := fun _ ↦ 0
  dest := fun _ ↦ 1
  releaseTime := fun _ ↦ 0
  deadline := fun _ ↦ 1
  volume := fun _ ↦ 1
  varCost := fun _ _ ↦ 1
  carriers := {0}
  serviceRegion := fun _ ↦ Finset.univ
  initTrucks := fun _ n ↦ if n = 0 then 1 else 0
  minFinalTrucks := fun _ n ↦ if n = 1 then 1 else 0
  fixedCost := fun _ ↦ 1
  truckMaxVolume := 1

/-- Schedule delivering commodity `0` on `(0, 0) → (1, 1)` and holding the truck along
`(1, 1) → (1, 2)`. -/
def erratum1Schedule : LTLSchedule (Fin 2) (Fin 1) (Fin 1) where
  x := fun _ a ↦ if a = ((0, 0), (1, 1)) then 1 else 0
  y := fun _ a ↦ if a = ((0, 0), (1, 1)) ∨ a = ((1, 1), (1, 2)) then 1 else 0

/-- **Erratum 1 counterexample (terminal holding arc discrepancy)**: on an admissible 2-hub
instance with horizon $T = 2$, 1 initial truck at hub `0`, 1 commodity `(0, 0) → (1, 1)`, and
required final truck `minFinalTrucks 0 1 = 1`:
1. `erratum1Schedule` satisfies the repaired `IsFeasibleSchedule` (delivering the commodity at
   `t = 1` and holding the truck along `(1, 1) → (1, 2)`).
2. `erratum1Schedule` violates the literal printed Equation (5) (`IsFinalFleetBoundedLiteral`).
3. No schedule satisfies `IsFeasibleScheduleLiteral` on `erratum1Problem`. -/
theorem erratum1_holding_at_horizon_counterexample :
    IsAdmissibleLTLProblem erratum1Problem ∧
      IsFeasibleSchedule erratum1Problem erratum1Schedule ∧
      ¬ IsFinalFleetBoundedLiteral erratum1Problem erratum1Schedule ∧
      ¬ ∃ w, IsFeasibleScheduleLiteral erratum1Problem w := by
  have hadm : IsAdmissibleLTLProblem erratum1Problem := by
    rw [isAdmissibleLTLProblem_iff]
    refine ⟨isWellFormed_twoHubNetwork 2, fun k hk ↦ ?_, fun _ _ _ _ ↦ by simp [erratum1Problem],
      fun _ _ ↦ by simp [erratum1Problem], by norm_num [erratum1Problem],
      fun _ _ ↦ by simp [erratum1Problem, twoHubNetwork]⟩
    simp only [erratum1Problem, Finset.mem_singleton] at hk; subst hk
    simp [erratum1Problem, twoHubNetwork, mem_timedNodes_iff]
  have hfeas : IsFeasibleSchedule erratum1Problem erratum1Schedule := by
    rw [isFeasibleSchedule_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isCommodityFlowConserved_iff]
      intro k hk i hi
      simp only [erratum1Problem, Finset.mem_singleton] at hk; subst hk
      rcases i with ⟨n, t⟩
      have ht : t ≤ 2 := (mem_timedNodes_iff _ _).mp hi |>.2
      rw [commodityRhs_def]
      fin_cases n <;> interval_cases t <;> decide
    · rw [isArcCapacityFeasible_iff]
      intro a ha
      have ha_eq : a = ((0, 0), (1, 1)) ∨ a = ((0, 1), (1, 2)) := by
        have hsub : movingArcs erratum1Problem.network =
            {((0, 0), (1, 1)), ((0, 1), (1, 2))} := by decide
        rw [hsub] at ha; simpa using ha
      rcases ha_eq with rfl | rfl <;> simp [erratum1Problem, erratum1Schedule]
    · rw [isInitialFleetMatched_iff]
      intro s hs n _
      simp only [erratum1Problem, Finset.mem_singleton] at hs; subst hs
      fin_cases n <;> decide
    · rw [isFinalFleetBounded_iff]
      intro s hs n _
      simp only [erratum1Problem, Finset.mem_singleton] at hs; subst hs
      fin_cases n <;> decide
    · rw [isTruckFlowConserved_iff]
      intro s hs n _ t ht ht0 ht2
      simp only [erratum1Problem, Finset.mem_singleton] at hs; subst hs
      have ht' : t ≤ 2 := (mem_timeInstances_iff _ _).mp ht
      change t ≠ 2 at ht2
      have ht1 : t = 1 := by omega
      subst ht1; fin_cases n <;> decide
    · rw [isScheduleIntegrality_iff]
      refine ⟨fun _ _ _ _ ↦ by simp only [erratum1Schedule]; split_ifs <;> simp,
        fun _ _ _ _ ↦ by simp only [erratum1Schedule]; split_ifs <;> norm_num⟩
  have hnot_lit : ¬ IsFinalFleetBoundedLiteral erratum1Problem erratum1Schedule := by
    rw [isFinalFleetBoundedLiteral_iff]
    intro hlit
    have h1 := hlit 0 (Finset.mem_singleton_self 0) 1 (Finset.mem_univ 1)
    have hsum : ∑ a ∈ movingInArcs erratum1Problem.network (1, erratum1Problem.network.horizon) ∪
        holdingOutArcs erratum1Problem.network (1, erratum1Problem.network.horizon),
          erratum1Schedule.y 0 a = 0 := by decide
    rw [hsum] at h1; simp [erratum1Problem] at h1
  have hno_lit : ¬ ∃ w, IsFeasibleScheduleLiteral erratum1Problem w := by
    rintro ⟨w, hw⟩
    rw [isFeasibleScheduleLiteral_iff] at hw
    rcases hw with ⟨hcomm, hcap, hinit, hfin_lit, htruck, hint⟩
    rw [isCommodityFlowConserved_iff] at hcomm
    rw [isArcCapacityFeasibleLiteral_iff] at hcap
    rw [isInitialFleetMatched_iff] at hinit
    rw [isFinalFleetBoundedLiteral_iff] at hfin_lit
    rw [isTruckFlowConserved_iff] at htruck
    rw [isScheduleIntegrality_iff] at hint
    have hx_01 : w.x 0 ((0, 0), (1, 1)) = 1 := by
      have hc00 := hcomm 0 (Finset.mem_singleton_self 0) (0, 0) (by decide)
      have hc01 := hcomm 0 (Finset.mem_singleton_self 0) (0, 1) (by decide)
      have hc02 := hcomm 0 (Finset.mem_singleton_self 0) (0, 2) (by decide)
      have hc12 := hcomm 0 (Finset.mem_singleton_self 0) (1, 2) (by decide)
      have hout00 : movingOutArcs erratum1Problem.network (0, 0) ∪
          holdingOutArcs erratum1Problem.network (0, 0) =
          {((0, 0), (1, 1)), ((0, 0), (0, 1))} := by decide
      have hin00 : movingInArcs erratum1Problem.network (0, 0) ∪
          holdingInArcs erratum1Problem.network (0, 0) = ∅ := by decide
      have hout01 : movingOutArcs erratum1Problem.network (0, 1) ∪
          holdingOutArcs erratum1Problem.network (0, 1) =
          {((0, 1), (1, 2)), ((0, 1), (0, 2))} := by decide
      have hin01 : movingInArcs erratum1Problem.network (0, 1) ∪
          holdingInArcs erratum1Problem.network (0, 1) = {((0, 0), (0, 1))} := by decide
      have hout02 : movingOutArcs erratum1Problem.network (0, 2) ∪
          holdingOutArcs erratum1Problem.network (0, 2) = ∅ := by decide
      have hin02 : movingInArcs erratum1Problem.network (0, 2) ∪
          holdingInArcs erratum1Problem.network (0, 2) = {((0, 1), (0, 2))} := by decide
      have hout12 : movingOutArcs erratum1Problem.network (1, 2) ∪
          holdingOutArcs erratum1Problem.network (1, 2) = ∅ := by decide
      have hin12 : movingInArcs erratum1Problem.network (1, 2) ∪
          holdingInArcs erratum1Problem.network (1, 2) =
          {((0, 1), (1, 2)), ((1, 1), (1, 2))} := by decide
      rw [hout00, hin00, Finset.sum_pair (by decide), Finset.sum_empty, sub_zero,
        commodityRhs_def] at hc00
      rw [hout01, hin01, Finset.sum_pair (by decide), Finset.sum_singleton,
        commodityRhs_def] at hc01
      rw [hout02, hin02, Finset.sum_empty, Finset.sum_singleton, zero_sub,
        commodityRhs_def] at hc02
      rw [hout12, hin12, Finset.sum_empty, Finset.sum_pair (by decide), zero_sub,
        commodityRhs_def] at hc12
      simp only [erratum1Problem] at hc00 hc01 hc02 hc12
      change _ = (1 : ℤ) at hc00; change _ = (0 : ℤ) at hc01
      change _ = (0 : ℤ) at hc02; change _ = (0 : ℤ) at hc12
      have hx012 : 0 ≤ w.x 0 ((0, 1), (1, 2)) := by
        rcases hint.1 0 (Finset.mem_singleton_self 0) ((0, 1), (1, 2)) (by decide) with h | h <;>
          omega
      have hx112 : 0 ≤ w.x 0 ((1, 1), (1, 2)) := by
        rcases hint.1 0 (Finset.mem_singleton_self 0) ((1, 1), (1, 2)) (by decide) with h | h <;>
          omega
      omega
    have hy_01 : 1 ≤ w.y 0 ((0, 0), (1, 1)) := by
      have hc := hcap ((0, 0), (1, 1)) (by decide)
      simp only [erratum1Problem, Finset.sum_singleton, hx_01] at hc
      norm_num at hc; exact_mod_cast hc
    have hy_12_lit : 1 ≤ w.y 0 ((0, 1), (1, 2)) := by
      have hf := hfin_lit 0 (Finset.mem_singleton_self 0) 1 (Finset.mem_univ 1)
      have hset : movingInArcs erratum1Problem.network (1, erratum1Problem.network.horizon) ∪
          holdingOutArcs erratum1Problem.network (1, erratum1Problem.network.horizon) =
          {((0, 1), (1, 2))} := by decide
      rw [hset, Finset.sum_singleton] at hf; simpa [erratum1Problem] using hf
    have hi00 := hinit 0 (Finset.mem_singleton_self 0) 0 (Finset.mem_univ 0)
    have hout00 : movingOutArcs erratum1Problem.network (0, 0) ∪
        holdingOutArcs erratum1Problem.network (0, 0) =
        {((0, 0), (1, 1)), ((0, 0), (0, 1))} := by decide
    change ∑ a ∈ movingOutArcs erratum1Problem.network (0, 0) ∪
        holdingOutArcs erratum1Problem.network (0, 0), w.y 0 a = 1 at hi00
    rw [hout00, Finset.sum_pair (by decide)] at hi00
    have ht01 := htruck 0 (Finset.mem_singleton_self 0) 0 (Finset.mem_univ 0) 1 (by decide)
      (by norm_num) (by decide)
    have hout01 : movingOutArcs erratum1Problem.network (0, 1) ∪
        holdingOutArcs erratum1Problem.network (0, 1) =
        {((0, 1), (1, 2)), ((0, 1), (0, 2))} := by decide
    have hin01 : movingInArcs erratum1Problem.network (0, 1) ∪
        holdingInArcs erratum1Problem.network (0, 1) = {((0, 0), (0, 1))} := by decide
    rw [hout01, hin01, Finset.sum_pair (by decide), Finset.sum_singleton] at ht01
    have hy02_nonneg : 0 ≤ w.y 0 ((0, 1), (0, 2)) :=
      hint.2 0 (Finset.mem_singleton_self 0) ((0, 1), (0, 2)) (by decide)
    omega
  exact ⟨hadm, hfeas, hnot_lit, hno_lit⟩

/-- When every commodity has unit volume `P.volume k = 1`, the repaired Equation (3) coincides
with the literal printed Equation (3). -/
theorem isArcCapacityFeasible_iff_literal_of_unit_volume (P : LTLProblem H K S)
    (hunit : ∀ k ∈ P.commodities, P.volume k = 1) (w : LTLSchedule H K S) :
    IsArcCapacityFeasible P w ↔ IsArcCapacityFeasibleLiteral P w := by
  rw [isArcCapacityFeasible_iff, isArcCapacityFeasibleLiteral_iff]
  refine forall₂_congr fun a _ ↦ ?_
  have hsum : ∑ k ∈ P.commodities, P.volume k * (w.x k a : ℝ) =
      ∑ k ∈ P.commodities, (w.x k a : ℝ) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hunit k hk, one_mul]
  rw [hsum]

/-- Admissible 2-hub instance with two strictly less-than-truckload commodities
(`v_0 = v_1 = 2 < 3 = truckMaxVolume`, total `4 > 3`). -/
def erratum2OverloadProblem : LTLProblem (Fin 2) (Fin 2) (Fin 1) where
  network := twoHubNetwork 1
  commodities := Finset.univ
  origin := fun _ ↦ 0
  dest := fun _ ↦ 1
  releaseTime := fun _ ↦ 0
  deadline := fun _ ↦ 1
  volume := fun _ ↦ 2
  varCost := fun _ _ ↦ 1
  carriers := {0}
  serviceRegion := fun _ ↦ Finset.univ
  initTrucks := fun _ n ↦ if n = 0 then 1 else 0
  minFinalTrucks := fun _ n ↦ if n = 1 then 1 else 0
  fixedCost := fun _ ↦ 1
  truckMaxVolume := 3

/-- Single-truck schedule attempting to consolidate both size-2 LTL commodities on one capacity-3
truck in `erratum2OverloadProblem`. -/
def erratum2OverloadSchedule : LTLSchedule (Fin 2) (Fin 2) (Fin 1) where
  x := fun _ a ↦ if a = ((0, 0), (1, 1)) then 1 else 0
  y := fun _ a ↦ if a = ((0, 0), (1, 1)) then 1 else 0

/-- **Erratum 2a (LTL overloading counterexample)**: on an admissible instance with two strictly
less-than-truckload orders (`0 < volume k = 2 < 3 = truckMaxVolume`) and 1 available truck, a
single-truck schedule satisfies `IsFeasibleScheduleLiteral` (`1 + 1 = 2 ≤ 3`) yet overloads the
truck (`2 + 2 = 4 > 3`, violating `IsArcCapacityFeasible`). -/
theorem erratum2_overloading_counterexample :
    IsAdmissibleLTLProblem erratum2OverloadProblem ∧
      (∀ k ∈ erratum2OverloadProblem.commodities,
        erratum2OverloadProblem.volume k < erratum2OverloadProblem.truckMaxVolume) ∧
      IsFeasibleScheduleLiteral erratum2OverloadProblem erratum2OverloadSchedule ∧
      ¬ IsArcCapacityFeasible erratum2OverloadProblem erratum2OverloadSchedule := by
  refine ⟨?_, fun _ _ ↦ by norm_num [erratum2OverloadProblem], ?_, ?_⟩
  · rw [isAdmissibleLTLProblem_iff]
    refine ⟨isWellFormed_twoHubNetwork 1, fun k _ ↦ ?_,
      fun _ _ _ _ ↦ by simp [erratum2OverloadProblem],
      fun _ _ ↦ by simp [erratum2OverloadProblem], by norm_num [erratum2OverloadProblem],
      fun _ _ ↦ by simp [erratum2OverloadProblem, twoHubNetwork]⟩
    simp [erratum2OverloadProblem, twoHubNetwork, mem_timedNodes_iff]
  · rw [isFeasibleScheduleLiteral_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isCommodityFlowConserved_iff]
      intro k _ i hi; rcases i with ⟨n, t⟩
      have ht : t ≤ 1 := (mem_timedNodes_iff _ _).mp hi |>.2
      rw [commodityRhs_def]
      fin_cases k <;> fin_cases n <;> interval_cases t <;> decide
    · rw [isArcCapacityFeasibleLiteral_iff]
      intro a ha
      have haeq : a = ((0, 0), (1, 1)) := by
        have hsub : movingArcs erratum2OverloadProblem.network = {((0, 0), (1, 1))} := by decide
        rw [hsub, Finset.mem_singleton] at ha; exact ha
      subst haeq; simp [erratum2OverloadProblem, erratum2OverloadSchedule]; norm_num
    · rw [isInitialFleetMatched_iff]
      intro s hs n _; simp only [erratum2OverloadProblem, Finset.mem_singleton] at hs; subst hs
      fin_cases n <;> decide
    · rw [isFinalFleetBoundedLiteral_iff]
      intro s hs n _; simp only [erratum2OverloadProblem, Finset.mem_singleton] at hs; subst hs
      fin_cases n <;> decide
    · rw [isTruckFlowConserved_iff]
      intro _ _ _ _ t ht _ ht1
      have ht' : t ≤ 1 := (mem_timeInstances_iff _ _).mp ht
      change t ≠ 1 at ht1; omega
    · rw [isScheduleIntegrality_iff]
      refine ⟨fun _ _ _ _ ↦ by simp only [erratum2OverloadSchedule]; split_ifs <;> simp,
        fun _ _ _ _ ↦ by simp only [erratum2OverloadSchedule]; split_ifs <;> norm_num⟩
  · rw [isArcCapacityFeasible_iff]
    intro hcap
    have hc := hcap ((0, 0), (1, 1)) (by decide)
    simp [erratum2OverloadProblem, erratum2OverloadSchedule] at hc; norm_num at hc

/-- Admissible 2-hub instance with two half-unit commodities (`v_0 = v_1 = 1 / 2`) fitting on one
truck (`v^{max} = 1`). -/
noncomputable def erratum2UnderpackProblem : LTLProblem (Fin 2) (Fin 2) (Fin 1) where
  network := twoHubNetwork 1
  commodities := Finset.univ
  origin := fun _ ↦ 0
  dest := fun _ ↦ 1
  releaseTime := fun _ ↦ 0
  deadline := fun _ ↦ 1
  volume := fun _ ↦ 1 / 2
  varCost := fun _ _ ↦ 1
  carriers := {0}
  serviceRegion := fun _ ↦ Finset.univ
  initTrucks := fun _ n ↦ if n = 0 then 1 else 0
  minFinalTrucks := fun _ n ↦ if n = 1 then 1 else 0
  fixedCost := fun _ ↦ 1
  truckMaxVolume := 1

/-- Single-truck schedule consolidating both half-unit commodities on `erratum2UnderpackProblem`.
-/
def erratum2UnderpackSchedule : LTLSchedule (Fin 2) (Fin 2) (Fin 1) where
  x := fun _ a ↦ if a = ((0, 0), (1, 1)) then 1 else 0
  y := fun _ a ↦ if a = ((0, 0), (1, 1)) then 1 else 0

/-- **Erratum 2b (underpacking counterexample)**: two half-unit commodities (`v_1 = v_2 = 1/2`,
total volume `1`) fit on a single truck of capacity `v^{max} = 1` under the repaired
`IsFeasibleSchedule`, yet `IsArcCapacityFeasibleLiteral` rejects the schedule because
`1 + 1 = 2 > 1`. -/
theorem erratum2_underpacking_counterexample :
    IsAdmissibleLTLProblem erratum2UnderpackProblem ∧
      IsFeasibleSchedule erratum2UnderpackProblem erratum2UnderpackSchedule ∧
      ¬ IsArcCapacityFeasibleLiteral erratum2UnderpackProblem erratum2UnderpackSchedule := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isAdmissibleLTLProblem_iff]
    refine ⟨isWellFormed_twoHubNetwork 1, fun k _ ↦ ?_,
      fun _ _ _ _ ↦ by simp [erratum2UnderpackProblem],
      fun _ _ ↦ by simp [erratum2UnderpackProblem], by norm_num [erratum2UnderpackProblem],
      fun _ _ ↦ by simp [erratum2UnderpackProblem, twoHubNetwork]⟩
    simp [erratum2UnderpackProblem, twoHubNetwork, mem_timedNodes_iff]
  · rw [isFeasibleSchedule_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isCommodityFlowConserved_iff]
      intro k _ i hi; rcases i with ⟨n, t⟩
      have ht : t ≤ 1 := (mem_timedNodes_iff _ _).mp hi |>.2
      rw [commodityRhs_def]
      fin_cases k <;> fin_cases n <;> interval_cases t <;> decide
    · rw [isArcCapacityFeasible_iff]
      intro a ha
      have haeq : a = ((0, 0), (1, 1)) := by
        have hsub : movingArcs erratum2UnderpackProblem.network = {((0, 0), (1, 1))} := by decide
        rw [hsub, Finset.mem_singleton] at ha; exact ha
      subst haeq; simp [erratum2UnderpackProblem, erratum2UnderpackSchedule]
    · rw [isInitialFleetMatched_iff]
      intro s hs n _; simp only [erratum2UnderpackProblem, Finset.mem_singleton] at hs; subst hs
      fin_cases n <;> decide
    · rw [isFinalFleetBounded_iff]
      intro s hs n _; simp only [erratum2UnderpackProblem, Finset.mem_singleton] at hs; subst hs
      fin_cases n <;> decide
    · rw [isTruckFlowConserved_iff]
      intro _ _ _ _ t ht _ ht1
      have ht' : t ≤ 1 := (mem_timeInstances_iff _ _).mp ht
      change t ≠ 1 at ht1; omega
    · rw [isScheduleIntegrality_iff]
      refine ⟨fun _ _ _ _ ↦ by simp only [erratum2UnderpackSchedule]; split_ifs <;> simp,
        fun _ _ _ _ ↦ by simp only [erratum2UnderpackSchedule]; split_ifs <;> norm_num⟩
  · rw [isArcCapacityFeasibleLiteral_iff]
    intro hlit
    have hc := hlit ((0, 0), (1, 1)) (by decide)
    simp [erratum2UnderpackProblem, erratum2UnderpackSchedule] at hc

end SourceErrata

/-! ### Non-vacuity and optimality witnesses on Figure 1 and `Fin 2` -/

section Witnesses

/-- Admissible `LTLProblem` on `fig1Network` (`Fin 3`, $T = 3$) with two half-unit commodities
from `0` to `2` where the relay path `0 → 1 → 2` dominates the direct link `0 → 2`. -/
noncomputable def fig1LTLProblem : LTLProblem (Fin 3) (Fin 2) (Fin 2) where
  network := fig1Network
  commodities := Finset.univ
  origin := fun _ ↦ 0
  dest := fun _ ↦ 2
  releaseTime := fun _ ↦ 0
  deadline := fun k ↦ if k = 0 then 2 else 3
  volume := fun _ ↦ 1 / 2
  varCost := fun _ a ↦ if a.1.1 = 0 ∧ a.2.1 = 2 then 5 else 1
  carriers := Finset.univ
  serviceRegion := fun s ↦ if s = 0 then {0, 1} else {1, 2}
  initTrucks := fun s n ↦ if s = 0 ∧ n = 0 then 1 else 0
  minFinalTrucks := fun s n ↦ if s = 0 ∧ n = 2 then 1 else 0
  fixedCost := fun a ↦ if a.1.1 = 0 ∧ a.2.1 = 2 then 20 else 4
  truckMaxVolume := 1

/-- Optimal consolidated relay schedule on `fig1LTLProblem` (cost `12`). -/
def fig1OptimalSchedule : LTLSchedule (Fin 3) (Fin 2) (Fin 2) where
  x := fun k a ↦
    if k = 0 then
      if a = ((0, 0), (1, 1)) ∨ a = ((1, 1), (2, 2)) then 1 else 0
    else
      if a = ((0, 0), (1, 1)) ∨ a = ((1, 1), (2, 2)) ∨ a = ((2, 2), (2, 3)) then 1 else 0
  y := fun s a ↦
    if s = 0 ∧ (a = ((0, 0), (1, 1)) ∨ a = ((1, 1), (2, 2)) ∨ a = ((2, 2), (2, 3))) then 1 else 0

private lemma fig1_arc_endpoints {a : (Fin 3 × ℕ) × (Fin 3 × ℕ)} (ha : a ∈ movingArcs fig1Network) :
    (a.1.1 = 0 ∧ a.2.1 = 1) ∨ (a.1.1 = 1 ∧ a.2.1 = 2) ∨ (a.1.1 = 0 ∧ a.2.1 = 2) := by
  have harc := ((mem_movingArcs_iff fig1Network a).mp ha).2.2.1
  rw [fig1Network_def] at harc
  simp only [Finset.mem_insert, Finset.mem_singleton] at harc
  rcases harc with h | h | h <;> rcases Prod.mk.inj h with ⟨h1, h2⟩
  · left; exact ⟨h1, h2⟩
  · right; left; exact ⟨h1, h2⟩
  · right; right; exact ⟨h1, h2⟩

private lemma fig1_cut_S0 :
    (timedArcs fig1Network).filter
      (fun a ↦ a.1 ∈ (timedNodes fig1Network).filter (fun i ↦ i.1 = 0) ∧
        a.2 ∉ (timedNodes fig1Network).filter (fun i ↦ i.1 = 0)) =
      (movingArcs fig1Network).filter (fun a ↦ a.1.1 = 0) ∧
    (timedArcs fig1Network).filter
      (fun a ↦ a.1 ∉ (timedNodes fig1Network).filter (fun i ↦ i.1 = 0) ∧
        a.2 ∈ (timedNodes fig1Network).filter (fun i ↦ i.1 = 0)) = ∅ := by
  refine ⟨?_, ?_⟩
  · ext a; simp only [Finset.mem_filter]; constructor
    · rintro ⟨haA, ⟨_, ha1⟩, ha2⟩; refine ⟨?_, ha1⟩
      rcases (mem_timedArcs_iff fig1Network a).mp haA with hm | hh
      · exact hm
      · exact False.elim (ha2 ⟨(endpoints_mem_timedNodes_of_mem_timedArcs haA).2,
          ((mem_holdingArcs_iff fig1Network a).mp hh).2.2.1 ▸ ha1⟩)
    · rintro ⟨hm, ha1⟩
      have haA : a ∈ timedArcs fig1Network := (mem_timedArcs_iff fig1Network a).mpr (Or.inl hm)
      have ha2_ne : a.2.1 ≠ 0 := by
        rcases fig1_arc_endpoints hm with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
      exact ⟨haA, ⟨(endpoints_mem_timedNodes_of_mem_timedArcs haA).1, ha1⟩, fun h2 ↦ ha2_ne h2.2⟩
  · rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
    rw [Finset.mem_filter] at ha; rcases ha with ⟨haA, ha1, ha2⟩
    have ha2_0 : a.2.1 = 0 := (Finset.mem_filter.mp ha2).2
    rcases (mem_timedArcs_iff fig1Network a).mp haA with hm | hh
    · rcases fig1_arc_endpoints hm with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    · exact ha1 (Finset.mem_filter.mpr ⟨(endpoints_mem_timedNodes_of_mem_timedArcs haA).1,
        ((mem_holdingArcs_iff fig1Network a).mp hh).2.2.1.trans ha2_0⟩)

private lemma fig1_cut_S2 :
    (timedArcs fig1Network).filter
      (fun a ↦ a.1 ∈ (timedNodes fig1Network).filter (fun i ↦ i.1 = 2) ∧
        a.2 ∉ (timedNodes fig1Network).filter (fun i ↦ i.1 = 2)) = ∅ ∧
    (timedArcs fig1Network).filter
      (fun a ↦ a.1 ∉ (timedNodes fig1Network).filter (fun i ↦ i.1 = 2) ∧
        a.2 ∈ (timedNodes fig1Network).filter (fun i ↦ i.1 = 2)) =
      (movingArcs fig1Network).filter (fun a ↦ a.2.1 = 2) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
    rw [Finset.mem_filter] at ha; rcases ha with ⟨haA, ha1, ha2⟩
    have ha1_2 : a.1.1 = 2 := (Finset.mem_filter.mp ha1).2
    rcases (mem_timedArcs_iff fig1Network a).mp haA with hm | hh
    · rcases fig1_arc_endpoints hm with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    · exact ha2 (Finset.mem_filter.mpr ⟨(endpoints_mem_timedNodes_of_mem_timedArcs haA).2,
        ((mem_holdingArcs_iff fig1Network a).mp hh).2.2.1.symm.trans ha1_2⟩)
  · ext a; simp only [Finset.mem_filter]; constructor
    · rintro ⟨haA, ha1, _, ha2⟩; refine ⟨?_, ha2⟩
      rcases (mem_timedArcs_iff fig1Network a).mp haA with hm | hh
      · exact hm
      · exact False.elim (ha1 ⟨(endpoints_mem_timedNodes_of_mem_timedArcs haA).1,
          ((mem_holdingArcs_iff fig1Network a).mp hh).2.2.1.trans ha2⟩)
    · rintro ⟨hm, ha2⟩
      have haA : a ∈ timedArcs fig1Network := (mem_timedArcs_iff fig1Network a).mpr (Or.inl hm)
      have ha1_ne : a.1.1 ≠ 2 := by
        rcases fig1_arc_endpoints hm with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      exact ⟨haA, fun h1 ↦ ha1_ne h1.2, (endpoints_mem_timedNodes_of_mem_timedArcs haA).2, ha2⟩

private lemma fig1_variableCost_lower_bound {w' : LTLSchedule (Fin 3) (Fin 2) (Fin 2)}
    (hcomm' : IsCommodityFlowConserved fig1LTLProblem w')
    (hint' : IsScheduleIntegrality fig1LTLProblem w') :
    (4 : ℝ) ≤ variableCost fig1LTLProblem w' := by
  rw [isScheduleIntegrality_iff] at hint'
  have hx_nonneg : ∀ k a, a ∈ movingArcs fig1Network → (0 : ℝ) ≤ (w'.x k a : ℝ) := fun k a ha ↦ by
    rcases hint'.1 k (Finset.mem_univ k) a ((mem_timedArcs_iff _ _).mpr (Or.inl ha)) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hcut_comm : ∀ k : Fin 2,
      (∑ a ∈ (movingArcs fig1Network).filter (fun a ↦ a.1.1 = 0), (w'.x k a : ℝ)) = 1 ∧
      (∑ a ∈ (movingArcs fig1Network).filter (fun a ↦ a.2.1 = 2), (w'.x k a : ℝ)) = 1 := by
    intro k
    have hS0 : (∑ a ∈ (movingArcs fig1Network).filter (fun a ↦ a.1.1 = 0), w'.x k a) = 1 := by
      let S0 : Finset (Fin 3 × ℕ) := (timedNodes fig1Network).filter (fun i ↦ i.1 = 0)
      have hbal := sum_timedDivergence_subset_eq (timedArcs fig1Network) (timedNodes fig1Network)
        (fun _ ha ↦ endpoints_mem_timedNodes_of_mem_timedArcs ha) (w'.x k) S0
        (Finset.filter_subset _ _)
      have hdiv := (isCommodityFlowConserved_iff_timedDivergence fig1LTLProblem w').mp hcomm' k
        (Finset.mem_univ k)
      have hlhs : ∑ i ∈ S0, timedDivergence (timedArcs fig1Network) (w'.x k) i = 1 := by
        calc ∑ i ∈ S0, timedDivergence (timedArcs fig1Network) (w'.x k) i
            = ∑ i ∈ S0, commodityRhs fig1LTLProblem k i :=
                Finset.sum_congr rfl fun i hi ↦ hdiv i (Finset.filter_subset _ _ hi)
          _ = ∑ i ∈ S0, if i = (0, 0) then (1 : ℤ) else 0 := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hi0 : i.1 = 0 := (Finset.mem_filter.mp hi).2
                have hne : i ≠ (2, fig1LTLProblem.deadline k) := fun h ↦ by
                  have h1 := congrArg Prod.fst h; dsimp only at h1; omega
                rw [commodityRhs_def]
                change (if i = (0, 0) then 1
                  else if i = (2, fig1LTLProblem.deadline k) then (-1 : ℤ) else 0) = _
                by_cases h0 : i = (0, 0) <;> simp [h0, hne]
          _ = 1 := by simp [show ((0 : Fin 3), 0) ∈ S0 by decide]
      rw [hlhs, fig1_cut_S0.1, fig1_cut_S0.2, Finset.sum_empty, sub_zero] at hbal; exact hbal.symm
    have hS2 : (∑ a ∈ (movingArcs fig1Network).filter (fun a ↦ a.2.1 = 2), w'.x k a) = 1 := by
      let S2 : Finset (Fin 3 × ℕ) := (timedNodes fig1Network).filter (fun i ↦ i.1 = 2)
      have hbal := sum_timedDivergence_subset_eq (timedArcs fig1Network) (timedNodes fig1Network)
        (fun _ ha ↦ endpoints_mem_timedNodes_of_mem_timedArcs ha) (w'.x k) S2
        (Finset.filter_subset _ _)
      have hdiv := (isCommodityFlowConserved_iff_timedDivergence fig1LTLProblem w').mp hcomm' k
        (Finset.mem_univ k)
      have hlhs : ∑ i ∈ S2, timedDivergence (timedArcs fig1Network) (w'.x k) i = -1 := by
        calc ∑ i ∈ S2, timedDivergence (timedArcs fig1Network) (w'.x k) i
            = ∑ i ∈ S2, commodityRhs fig1LTLProblem k i :=
                Finset.sum_congr rfl fun i hi ↦ hdiv i (Finset.filter_subset _ _ hi)
          _ = ∑ i ∈ S2, if i = (2, fig1LTLProblem.deadline k) then (-1 : ℤ) else 0 := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hi2 : i.1 = 2 := (Finset.mem_filter.mp hi).2
                have hne : i ≠ (0, 0) := fun h ↦ by
                  have h1 := congrArg Prod.fst h; dsimp only at h1; omega
                rw [commodityRhs_def]; simp [fig1LTLProblem, hne]
          _ = -1 := by simp [show ((2 : Fin 3), fig1LTLProblem.deadline k) ∈ S2 by
            fin_cases k <;> decide]
      rw [hlhs, fig1_cut_S2.1, fig1_cut_S2.2, Finset.sum_empty, zero_sub] at hbal; omega
    exact ⟨by exact_mod_cast hS0, by exact_mod_cast hS2⟩
  have hper : ∀ k : Fin 2, (2 : ℝ) ≤
      ∑ a ∈ movingArcs fig1Network, fig1LTLProblem.varCost k a * (w'.x k a : ℝ) := fun k ↦ by
    have ⟨h0, h2⟩ := hcut_comm k
    have hcost_ge : ∑ a ∈ (movingArcs fig1Network).filter (fun a ↦ a.1.1 = 0), (w'.x k a : ℝ) +
        ∑ a ∈ (movingArcs fig1Network).filter (fun a ↦ a.2.1 = 2), (w'.x k a : ℝ) ≤
        ∑ a ∈ movingArcs fig1Network, fig1LTLProblem.varCost k a * (w'.x k a : ℝ) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have hxn := hx_nonneg k a ha; simp only [fig1LTLProblem]
      rcases fig1_arc_endpoints ha with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;>
        simp [h1, h2']; linarith
    linarith
  rw [variableCost_def, show fig1LTLProblem.commodities = Finset.univ from rfl,
    show fig1LTLProblem.network = fig1Network from rfl, Fin.sum_univ_two]
  linarith [hper 0, hper 1]

private lemma fig1_fixedTruckCost_lower_bound {w' : LTLSchedule (Fin 3) (Fin 2) (Fin 2)}
    (hinit' : IsInitialFleetMatched fig1LTLProblem w')
    (hfin' : IsFinalFleetBounded fig1LTLProblem w')
    (htruck' : IsTruckFlowConserved fig1LTLProblem w')
    (hint' : IsScheduleIntegrality fig1LTLProblem w') :
    (8 : ℝ) ≤ fixedTruckCost fig1LTLProblem w' := by
  have hint_iff := (isScheduleIntegrality_iff fig1LTLProblem w').mp hint'
  have hy_nonneg : ∀ s a, a ∈ movingArcs fig1Network → (0 : ℝ) ≤ (w'.y s a : ℝ) := fun s a ha ↦ by
    have h0 : 0 ≤ w'.y s a :=
      hint_iff.2 s (Finset.mem_univ s) a ((mem_timedArcs_iff _ _).mpr (Or.inl ha))
    exact_mod_cast h0
  have hWF := isWellFormedPhysicalNetwork_fig1Network
  have hpos : ∀ e ∈ fig1Network.arcs, 1 ≤ fig1Network.transitTime e :=
    fun _ he ↦ hWF.one_le_transitTime he
  have hT : 0 < fig1LTLProblem.network.horizon := by simp [fig1LTLProblem, fig1Network_def]
  have hsum_fin := sum_finalTrucks_eq_sum_initTrucks hpos hT hinit' htruck' (s := 0)
    (Finset.mem_univ 0)
  have hfin_nonneg : ∀ n : Fin 3,
      (0 : ℤ) ≤ ∑ a ∈ movingInArcs fig1Network (n, 3) ∪ holdingInArcs fig1Network (n, 3),
        w'.y 0 a := fun n ↦
    Finset.sum_nonneg fun a ha ↦ hint_iff.2 0 (Finset.mem_univ 0) a <|
      (mem_timedArcs_iff fig1Network a).mpr ((Finset.mem_union.mp ha).elim
        (fun h ↦ Or.inl (Finset.mem_filter.mp h).1)
        (fun h ↦ Or.inr (Finset.mem_filter.mp h).1))
  have hfin2 : 1 ≤ ∑ a ∈ movingInArcs fig1Network (2, 3) ∪ holdingInArcs fig1Network (2, 3),
      w'.y 0 a :=
    (isFinalFleetBounded_iff fig1LTLProblem w').mp hfin' 0 (Finset.mem_univ 0) 2
      (Finset.mem_univ 2)
  have hsum_init : ∑ n ∈ fig1Network.hubs, (fig1LTLProblem.initTrucks 0 n : ℤ) = 1 := by decide
  rw [show fig1LTLProblem.network = fig1Network from rfl, hsum_init] at hsum_fin
  have hfin0 : ∑ a ∈ movingInArcs fig1Network (0, 3) ∪ holdingInArcs fig1Network (0, 3),
      w'.y 0 a = 0 := by
    have h3 : (∑ a ∈ movingInArcs fig1Network (0, 3) ∪ holdingInArcs fig1Network (0, 3),
          w'.y 0 a) +
        (∑ a ∈ movingInArcs fig1Network (1, 3) ∪ holdingInArcs fig1Network (1, 3), w'.y 0 a) +
        (∑ a ∈ movingInArcs fig1Network (2, 3) ∪ holdingInArcs fig1Network (2, 3),
          w'.y 0 a) = 1 := by
      simpa [fig1Network_def, Fin.sum_univ_three, add_assoc] using hsum_fin
    have h0n := hfin_nonneg 0; have h1n := hfin_nonneg 1; omega
  have hS0 : (∑ a ∈ (movingArcs fig1Network).filter (fun a ↦ a.1.1 = 0), w'.y 0 a) = 1 := by
    let S0 : Finset (Fin 3 × ℕ) := (timedNodes fig1Network).filter (fun i ↦ i.1 = 0)
    have hbal := sum_timedDivergence_subset_eq (timedArcs fig1Network) (timedNodes fig1Network)
      (fun _ ha ↦ endpoints_mem_timedNodes_of_mem_timedArcs ha) (w'.y 0) S0
      (Finset.filter_subset _ _)
    have hS0_eq : S0 = {(0, 0), (0, 1), (0, 2), (0, 3)} := by decide
    have hlhs : ∑ i ∈ S0, timedDivergence (timedArcs fig1Network) (w'.y 0) i = 1 := by
      have ht_eq : ∀ t : ℕ, t ≤ 3 →
          timedDivergence (timedArcs fig1Network) (w'.y 0) (0, t) =
            if t = 0 then 1 else 0 := fun t ht ↦ by
        have hd := timedDivergence_truck_eq hpos hinit' htruck' (Finset.mem_univ 0)
          ((mem_timedNodes_iff fig1Network (0, t)).mpr ⟨Finset.mem_univ 0, ht⟩)
        change timedDivergence (timedArcs fig1Network) (w'.y 0) (0, t) =
          if t = 0 then (fig1LTLProblem.initTrucks 0 0 : ℤ)
          else if t = 3 then
            -∑ a ∈ movingInArcs fig1Network (0, t) ∪ holdingInArcs fig1Network (0, t), w'.y 0 a
          else 0 at hd
        rcases Nat.eq_or_lt_of_le ht with rfl | hlt
        · simp [hd, hfin0]
        · interval_cases t <;> simpa [fig1LTLProblem] using hd
      rw [hS0_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_pair (by decide), ht_eq 0 (by decide), ht_eq 1 (by decide),
        ht_eq 2 (by decide), ht_eq 3 (by decide)]
      decide
    rw [hlhs, fig1_cut_S0.1, fig1_cut_S0.2, Finset.sum_empty, sub_zero] at hbal; exact hbal.symm
  have hS2 : 1 ≤ ∑ a ∈ (movingArcs fig1Network).filter (fun a ↦ a.2.1 = 2), w'.y 0 a := by
    let S2 : Finset (Fin 3 × ℕ) := (timedNodes fig1Network).filter (fun i ↦ i.1 = 2)
    have hbal := sum_timedDivergence_subset_eq (timedArcs fig1Network) (timedNodes fig1Network)
      (fun _ ha ↦ endpoints_mem_timedNodes_of_mem_timedArcs ha) (w'.y 0) S2
      (Finset.filter_subset _ _)
    have hS2_eq : S2 = {(2, 0), (2, 1), (2, 2), (2, 3)} := by decide
    have hlhs : ∑ i ∈ S2, timedDivergence (timedArcs fig1Network) (w'.y 0) i ≤ -1 := by
      have ht_eq : ∀ t : ℕ, t < 3 →
          timedDivergence (timedArcs fig1Network) (w'.y 0) (2, t) = 0 := fun t ht ↦ by
        have hd := timedDivergence_truck_eq hpos hinit' htruck' (Finset.mem_univ 0)
          ((mem_timedNodes_iff fig1Network (2, t)).mpr ⟨Finset.mem_univ 2, ht.le⟩)
        change timedDivergence (timedArcs fig1Network) (w'.y 0) (2, t) =
          if t = 0 then (fig1LTLProblem.initTrucks 0 2 : ℤ)
          else if t = 3 then
            -∑ a ∈ movingInArcs fig1Network (2, t) ∪ holdingInArcs fig1Network (2, t), w'.y 0 a
          else 0 at hd
        interval_cases t <;> simpa [fig1LTLProblem] using hd
      have h23 : timedDivergence (timedArcs fig1Network) (w'.y 0) (2, 3) =
          -∑ a ∈ movingInArcs fig1Network (2, 3) ∪ holdingInArcs fig1Network (2, 3), w'.y 0 a := by
        have hd := timedDivergence_truck_eq hpos hinit' htruck' (Finset.mem_univ 0)
          ((mem_timedNodes_iff fig1Network (2, 3)).mpr ⟨Finset.mem_univ 2, le_rfl⟩)
        simpa [fig1LTLProblem, fig1Network_def] using hd
      rw [hS2_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_pair (by decide), ht_eq 0 (by decide), ht_eq 1 (by decide),
        ht_eq 2 (by decide), h23]
      omega
    rw [fig1_cut_S2.1, fig1_cut_S2.2, Finset.sum_empty, zero_sub] at hbal; omega
  have h0_cast : (1 : ℝ) ≤
      ∑ a ∈ (movingArcs fig1Network).filter (fun a ↦ a.1.1 = 0), (w'.y 0 a : ℝ) := by
    exact_mod_cast hS0.ge
  have h2_cast : (1 : ℝ) ≤
      ∑ a ∈ (movingArcs fig1Network).filter (fun a ↦ a.2.1 = 2), (w'.y 0 a : ℝ) := by
    exact_mod_cast hS2
  have hcost0 : (8 : ℝ) ≤
      ∑ a ∈ movingArcs fig1Network, fig1LTLProblem.fixedCost a * (w'.y 0 a : ℝ) := by
    have hsub : 4 * ∑ a ∈ (movingArcs fig1Network).filter (fun a ↦ a.1.1 = 0), (w'.y 0 a : ℝ) +
        4 * ∑ a ∈ (movingArcs fig1Network).filter (fun a ↦ a.2.1 = 2), (w'.y 0 a : ℝ) ≤
        ∑ a ∈ movingArcs fig1Network, fig1LTLProblem.fixedCost a * (w'.y 0 a : ℝ) := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have hyn := hy_nonneg 0 a ha; simp only [fig1LTLProblem]
      rcases fig1_arc_endpoints ha with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;>
        simp [h1, h2']; linarith
    linarith
  have hcost1 : (0 : ℝ) ≤
      ∑ a ∈ movingArcs fig1Network, fig1LTLProblem.fixedCost a * (w'.y 1 a : ℝ) :=
    Finset.sum_nonneg fun a ha ↦
      mul_nonneg (by simp only [fig1LTLProblem]; split_ifs <;> norm_num) (hy_nonneg 1 a ha)
  rw [fixedTruckCost_def, show fig1LTLProblem.carriers = Finset.univ from rfl,
    show fig1LTLProblem.network = fig1Network from rfl, Fin.sum_univ_two]
  linarith

/-- Positive `Fin 3` witness on `fig1Network`: `fig1LTLProblem` (whose physical network is
`fig1Network`) is admissible and `fig1OptimalSchedule` is strictly optimal (`IsOptimalSchedule`),
consolidating both half-unit commodities along the relay path `0 → 1 → 2` for cost `12`. -/
theorem exists_isOptimalSchedule_fig1Network :
    IsAdmissibleLTLProblem fig1LTLProblem ∧
      IsOptimalSchedule fig1LTLProblem fig1OptimalSchedule ∧
      totalCost fig1LTLProblem fig1OptimalSchedule = 12 := by
  have htot12 : totalCost fig1LTLProblem fig1OptimalSchedule = 12 := by
    rw [totalCost_def, variableCost_def, fixedTruckCost_def]
    have hmarcs : movingArcs fig1Network =
        {((0, 0), (1, 1)), ((0, 1), (1, 2)), ((0, 2), (1, 3)),
         ((1, 0), (2, 1)), ((1, 1), (2, 2)), ((1, 2), (2, 3)),
         ((0, 0), (2, 2)), ((0, 1), (2, 3))} := by decide
    rw [show fig1LTLProblem.commodities = Finset.univ from rfl,
      show fig1LTLProblem.carriers = Finset.univ from rfl,
      show fig1LTLProblem.network = fig1Network from rfl,
      hmarcs, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [fig1LTLProblem, fig1OptimalSchedule]; norm_num
  refine ⟨?_, ?_, htot12⟩
  · rw [isAdmissibleLTLProblem_iff]
    refine ⟨isWellFormedPhysicalNetwork_fig1Network, fun k _ ↦ ?_,
      fun _ _ _ _ ↦ by simp only [fig1LTLProblem]; split_ifs <;> norm_num,
      fun _ _ ↦ by simp only [fig1LTLProblem]; split_ifs <;> norm_num,
      by norm_num [fig1LTLProblem],
      fun s _ ↦ by fin_cases s <;> simp [fig1LTLProblem, fig1Network_def]⟩
    fin_cases k <;> simp [fig1LTLProblem, fig1Network_def, mem_timedNodes_iff]
  · rw [isOptimalSchedule_iff]
    refine ⟨?_, ?_⟩
    · rw [isFeasibleSchedule_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [isCommodityFlowConserved_iff]
        intro k _ i hi; rcases i with ⟨n, t⟩
        have ht : t ≤ 3 := (mem_timedNodes_iff _ _).mp hi |>.2
        rw [commodityRhs_def]
        fin_cases k <;> fin_cases n <;> interval_cases t <;> decide
      · rw [isArcCapacityFeasible_iff]
        intro a ha
        have hmarcs : movingArcs fig1Network =
            {((0, 0), (1, 1)), ((0, 1), (1, 2)), ((0, 2), (1, 3)),
             ((1, 0), (2, 1)), ((1, 1), (2, 2)), ((1, 2), (2, 3)),
             ((0, 0), (2, 2)), ((0, 1), (2, 3))} := by decide
        change a ∈ movingArcs fig1Network at ha; rw [hmarcs] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [fig1LTLProblem, fig1OptimalSchedule]
      · rw [isInitialFleetMatched_iff]
        intro s _ n _; fin_cases s <;> fin_cases n <;> decide
      · rw [isFinalFleetBounded_iff]
        intro s _ n _; fin_cases s <;> fin_cases n <;> decide
      · rw [isTruckFlowConserved_iff]
        intro s _ n _ t ht _ ht3
        have ht' : t ≤ 3 := (mem_timeInstances_iff _ _).mp ht
        change t ≠ 3 at ht3; have ht12 : t = 1 ∨ t = 2 := by omega
        rcases ht12 with rfl | rfl <;> fin_cases s <;> fin_cases n <;> decide
      · rw [isScheduleIntegrality_iff]
        refine ⟨fun _ _ _ _ ↦ by simp only [fig1OptimalSchedule]; split_ifs <;> simp,
          fun _ _ _ _ ↦ by simp only [fig1OptimalSchedule]; split_ifs <;> norm_num⟩
    · intro w' hw'
      have hvar_lb := fig1_variableCost_lower_bound hw'.commodityFlowConserved hw'.integrality
      have hfix_lb := fig1_fixedTruckCost_lower_bound hw'.initialFleetMatched hw'.finalFleetBounded
        hw'.truckFlowConserved hw'.integrality
      rw [htot12, totalCost_def]; linarith

/-- Negative `Fin 2` witness for `IsFeasibleSchedule`: requiring `minFinalTrucks 0 1 = 1` when
total initial fleet is `0` makes every schedule infeasible (and hence no optimal schedule exists).
-/
theorem exists_not_isFeasibleSchedule_fin2 :
    ∃ P : LTLProblem (Fin 2) (Fin 1) (Fin 1),
      IsAdmissibleLTLProblem P ∧ ∀ w : LTLSchedule (Fin 2) (Fin 1) (Fin 1),
        ¬ IsFeasibleSchedule P w := by
  let P : LTLProblem (Fin 2) (Fin 1) (Fin 1) :=
    { network := twoHubNetwork 1
      commodities := {0}
      origin := fun _ ↦ 0
      dest := fun _ ↦ 1
      releaseTime := fun _ ↦ 0
      deadline := fun _ ↦ 1
      volume := fun _ ↦ 1
      varCost := fun _ _ ↦ 1
      carriers := {0}
      serviceRegion := fun _ ↦ Finset.univ
      initTrucks := fun _ _ ↦ 0
      minFinalTrucks := fun _ n ↦ if n = 1 then 1 else 0
      fixedCost := fun _ ↦ 1
      truckMaxVolume := 1 }
  refine ⟨P, ?_, fun w hw ↦ ?_⟩
  · rw [isAdmissibleLTLProblem_iff]
    refine ⟨isWellFormed_twoHubNetwork 1, fun k hk ↦ ?_, fun _ _ _ _ ↦ by simp [P],
      fun _ _ ↦ by simp [P], by norm_num [P], fun _ _ ↦ by simp [P, twoHubNetwork]⟩
    simp only [P, Finset.mem_singleton] at hk; subst hk
    simp [P, twoHubNetwork, mem_timedNodes_iff]
  · have hWF := isWellFormed_twoHubNetwork 1
    have hle := sum_minFinalTrucks_le_sum_initTrucks (P := P) (w := w)
      (fun _ he ↦ hWF.one_le_transitTime he) (by simp [P, twoHubNetwork])
      hw.initialFleetMatched hw.finalFleetBounded hw.truckFlowConserved
      (Finset.mem_singleton_self 0)
    have hsum1 : ∑ n ∈ P.network.hubs, P.minFinalTrucks 0 n = 1 := by decide
    have hsum0 : ∑ n ∈ P.network.hubs, P.initTrucks 0 n = 0 := by decide
    omega

end Witnesses

end HyperconnectedLTL
