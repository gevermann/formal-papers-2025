module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javad-Kalbasi, Shahrokh Valaee,
   "Energy-Efficient UAV Replacement in Software-Defined UAV Networks", arXiv:2504.07500 (v1),
   https://arxiv.org/abs/2504.07500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Foundational Timing, Scheduling, Energy, and Incidence Models for UAV Replacement

This module formalizes the foundational system model for energy-efficient UAV replacement in
software-defined UAV networks from Mohammad Javad-Kalbasi and Shahrokh Valaee,
*"Energy-Efficient UAV Replacement in Software-Defined UAV Networks"*, arXiv:2504.07500v1.
It provides the SDN rule update latency model, flow handover schedules, UAV active-service and
out-of-service times, total hovering energy consumption, and the bipartite flow-UAV incidence
sets $\Delta_i$ and $\Lambda_j$ shared across the ILP formulation, heuristic analysis, and
benchmark examples.

All proofs are carried out under standard Lean axioms.

## Main declarations

* `flowHandoverTime`, `stdTauDel`, `stdTauIns`, `stdTauMod`, `stdTauDelSec`, `stdTauInsSec`,
  `stdTauModSec`, `fig1HandoverTime_eq`:
  SDN controller rule update latency formula
  $T_i = R_i^{\mathrm{del}}\tau^{\mathrm{del}} + R_i^{\mathrm{ins}}\tau^{\mathrm{ins}}
  + R_i^{\mathrm{mod}}\tau^{\mathrm{mod}}$, experimental latencies in milliseconds and seconds,
  and the $20\,\mathrm{ms}$ single-flow rerouting latency.
* `uavActiveAtFlow`, `uavOutOfServiceTime`, `scheduleHoveringEnergy`,
  `scheduleHoveringEnergy_eq_sum_flows`, `scheduleHoveringEnergy_const_power`:
  flow handover schedules modeled as permutations $\sigma \in S_n$, UAV active-service
  indicators, out-of-service times, and total hovering energy consumption.
* `flowUAVs`, `uavFlows`, `mem_flowUAVs_iff_mem_uavFlows`, `sum_flowUAVs_eq_sum_uavFlows`,
  `sum_card_flowUAVs_eq_sum_card_uavFlows`, `card_le_sum_card_flowUAVs`,
  `card_le_sum_card_uavFlows`:
  the flow-to-UAV incidence sets $\Delta_i \subseteq U$ and UAV-to-flow incidence sets
  $\Lambda_j \subseteq F$, together with double-counting identities and cardinality bounds.

## Source correspondence

* Section I & Section II, Fig. 1 (`\label{typehand}`): `flowHandoverTime`, `stdTauDel`,
  `stdTauIns`, `stdTauMod`, `stdTauDelSec`, `stdTauInsSec`, `stdTauModSec`,
  `fig1HandoverTime_eq`.
* Section II (`\label{statsec}`), Fig. 2 (`\label{statement}`), Fig. 3 (`\label{twoschedule}`):
  `uavActiveAtFlow`, `uavOutOfServiceTime`, `scheduleHoveringEnergy`,
  `scheduleHoveringEnergy_eq_sum_flows`, `scheduleHoveringEnergy_const_power`.
* Section IV (`\label{heusec}`), Definition 4 (`\label{score}`): `flowUAVs`, `uavFlows`,
  `mem_flowUAVs_iff_mem_uavFlows`, `sum_flowUAVs_eq_sum_uavFlows`,
  `sum_card_flowUAVs_eq_sum_card_uavFlows`.
-/

public section

namespace Papers.arxiv_2504_07500

/-! ### SDN Controller Handover Rule Timing -/

/-- The handover duration of a data flow requiring `rDel` rule deletions, `rIns` rule insertions,
and `rMod` rule modifications with per-rule latencies `tauDel`, `tauIns`, and `tauMod`:
$T_i = R_i^{\mathrm{del}}\tau^{\mathrm{del}} + R_i^{\mathrm{ins}}\tau^{\mathrm{ins}}
+ R_i^{\mathrm{mod}}\tau^{\mathrm{mod}}$. -/
def flowHandoverTime (rDel rIns rMod : ℕ) (tauDel tauIns tauMod : ℝ) : ℝ :=
  (rDel : ℝ) * tauDel + (rIns : ℝ) * tauIns + (rMod : ℝ) * tauMod

/-- Unfolding lemma for `flowHandoverTime`. -/
theorem flowHandoverTime_def (rDel rIns rMod : ℕ) (tauDel tauIns tauMod : ℝ) :
    flowHandoverTime rDel rIns rMod tauDel tauIns tauMod =
      (rDel : ℝ) * tauDel + (rIns : ℝ) * tauIns + (rMod : ℝ) * tauMod := by
  rfl

/-- A flow requiring zero rule updates has zero handover duration. -/
@[simp, grind =]
theorem flowHandoverTime_zero (tauDel tauIns tauMod : ℝ) :
    flowHandoverTime 0 0 0 tauDel tauIns tauMod = 0 := by
  rw [flowHandoverTime_def]
  simp

/-- Zero per-rule latencies yield zero handover duration. -/
@[simp, grind =]
theorem flowHandoverTime_zero_latencies (rDel rIns rMod : ℕ) :
    flowHandoverTime rDel rIns rMod 0 0 0 = 0 := by
  rw [flowHandoverTime_def]
  simp

/-- Handover duration is additive across rule counts. -/
theorem flowHandoverTime_add_counts (rDel₁ rIns₁ rMod₁ rDel₂ rIns₂ rMod₂ : ℕ)
    (tauDel tauIns tauMod : ℝ) :
    flowHandoverTime (rDel₁ + rDel₂) (rIns₁ + rIns₂) (rMod₁ + rMod₂) tauDel tauIns tauMod =
      flowHandoverTime rDel₁ rIns₁ rMod₁ tauDel tauIns tauMod +
        flowHandoverTime rDel₂ rIns₂ rMod₂ tauDel tauIns tauMod := by
  rw [flowHandoverTime_def, flowHandoverTime_def, flowHandoverTime_def]
  push_cast
  ring

/-- When all per-rule latencies are nonnegative, the flow handover duration is nonnegative. -/
theorem flowHandoverTime_nonneg {rDel rIns rMod : ℕ} {tauDel tauIns tauMod : ℝ}
    (hDel : 0 ≤ tauDel) (hIns : 0 ≤ tauIns) (hMod : 0 ≤ tauMod) :
    0 ≤ flowHandoverTime rDel rIns rMod tauDel tauIns tauMod := by
  rw [flowHandoverTime_def]
  positivity

/-- Standard experimental SDN rule deletion latency $\tau^{\mathrm{del}} = 5\,\mathrm{ms}$. -/
def stdTauDel : ℝ := 5

/-- Unfolding lemma for `stdTauDel`. -/
theorem stdTauDel_def : stdTauDel = 5 := by
  rfl

/-- Nonnegativity of the standard deletion latency in milliseconds. -/
theorem stdTauDel_nonneg : 0 ≤ stdTauDel := by
  rw [stdTauDel_def]
  norm_num

/-- Standard experimental SDN rule insertion latency $\tau^{\mathrm{ins}} = 5\,\mathrm{ms}$. -/
def stdTauIns : ℝ := 5

/-- Unfolding lemma for `stdTauIns`. -/
theorem stdTauIns_def : stdTauIns = 5 := by
  rfl

/-- Nonnegativity of the standard insertion latency in milliseconds. -/
theorem stdTauIns_nonneg : 0 ≤ stdTauIns := by
  rw [stdTauIns_def]
  norm_num

/-- Standard experimental SDN rule modification latency
$\tau^{\mathrm{mod}} = 10\,\mathrm{ms}$. -/
def stdTauMod : ℝ := 10

/-- Unfolding lemma for `stdTauMod`. -/
theorem stdTauMod_def : stdTauMod = 10 := by
  rfl

/-- Nonnegativity of the standard modification latency in milliseconds. -/
theorem stdTauMod_nonneg : 0 ≤ stdTauMod := by
  rw [stdTauMod_def]
  norm_num

/-- Standard experimental SDN rule deletion latency in seconds
($\tau^{\mathrm{del}} = 0.005\,\mathrm{s}$). -/
def stdTauDelSec : ℝ := 0.005

/-- Unfolding lemma for `stdTauDelSec`. -/
theorem stdTauDelSec_def : stdTauDelSec = 0.005 := by
  rfl

/-- Nonnegativity of the standard deletion latency in seconds. -/
theorem stdTauDelSec_nonneg : 0 ≤ stdTauDelSec := by
  rw [stdTauDelSec_def]
  norm_num

/-- Standard experimental SDN rule insertion latency in seconds
($\tau^{\mathrm{ins}} = 0.005\,\mathrm{s}$). -/
def stdTauInsSec : ℝ := 0.005

/-- Unfolding lemma for `stdTauInsSec`. -/
theorem stdTauInsSec_def : stdTauInsSec = 0.005 := by
  rfl

/-- Nonnegativity of the standard insertion latency in seconds. -/
theorem stdTauInsSec_nonneg : 0 ≤ stdTauInsSec := by
  rw [stdTauInsSec_def]
  norm_num

/-- Standard experimental SDN rule modification latency in seconds
($\tau^{\mathrm{mod}} = 0.010\,\mathrm{s}$). -/
def stdTauModSec : ℝ := 0.010

/-- Unfolding lemma for `stdTauModSec`. -/
theorem stdTauModSec_def : stdTauModSec = 0.010 := by
  rfl

/-- Nonnegativity of the standard modification latency in seconds. -/
theorem stdTauModSec_nonneg : 0 ≤ stdTauModSec := by
  rw [stdTauModSec_def]
  norm_num

/-- For a flow handover requiring one deleted rule, one inserted rule, and one modified rule
under standard rule update latencies ($5\,\mathrm{ms}$, $5\,\mathrm{ms}$, $10\,\mathrm{ms}$),
the total handover time is $20\,\mathrm{ms}$. -/
@[simp]
theorem fig1HandoverTime_eq :
    flowHandoverTime 1 1 1 stdTauDel stdTauIns stdTauMod = 20 := by
  rw [flowHandoverTime_def, stdTauDel_def, stdTauIns_def, stdTauMod_def]
  norm_num

/-! ### Flow Handover Schedules and Hovering Energy Consumption -/

/-- Given a flow-UAV incidence relation `passesThrough : Fin n → Fin m → Prop` and a flow handover
schedule `σ : Equiv.Perm (Fin n)` (where `σ k` is the flow handed over at step `k`, so `σ.symm i`
is the step at which flow `i` is handed over), UAV `j` is still in service during the handover of
flow `i` if and only if some flow `i'` passing through UAV `j` is handed over at or after flow `i`
(`σ.symm i ≤ σ.symm i'`). -/
@[expose] def uavActiveAtFlow {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) (j : Fin m) : Prop :=
  ∃ i' : Fin n, passesThrough i' j ∧ σ.symm i ≤ σ.symm i'

/-- Decidability of `uavActiveAtFlow` when `passesThrough` is decidable. -/
instance instDecidableUavActiveAtFlow {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    (σ : Equiv.Perm (Fin n)) (i : Fin n) (j : Fin m) :
    Decidable (uavActiveAtFlow passesThrough σ i j) :=
  inferInstanceAs (Decidable (∃ i' : Fin n, passesThrough i' j ∧ σ.symm i ≤ σ.symm i'))

/-- Unfolding equivalence for `uavActiveAtFlow`. -/
@[simp, grind =]
theorem uavActiveAtFlow_iff {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) (j : Fin m) :
    uavActiveAtFlow passesThrough σ i j ↔
      ∃ i' : Fin n, passesThrough i' j ∧ σ.symm i ≤ σ.symm i' :=
  Iff.rfl

/-- If flow `i` passes through UAV `j`, then UAV `j` is active during the handover of flow `i`
under every schedule `σ`. -/
theorem uavActiveAtFlow_of_passesThrough {n m : ℕ} {passesThrough : Fin n → Fin m → Prop}
    (σ : Equiv.Perm (Fin n)) {i : Fin n} {j : Fin m} (h : passesThrough i j) :
    uavActiveAtFlow passesThrough σ i j :=
  ⟨i, h, le_rfl⟩

/-- The active status of UAV `j` is downward-closed along the schedule `σ`: if UAV `j` is still
active at flow `i₂` and flow `i₁` is scheduled no later than `i₂` (`σ.symm i₁ ≤ σ.symm i₂`), then
UAV `j` is active at flow `i₁`. -/
theorem uavActiveAtFlow_antitone {n m : ℕ} {passesThrough : Fin n → Fin m → Prop}
    (σ : Equiv.Perm (Fin n)) {i₁ i₂ : Fin n} {j : Fin m}
    (hle : σ.symm i₁ ≤ σ.symm i₂) (h : uavActiveAtFlow passesThrough σ i₂ j) :
    uavActiveAtFlow passesThrough σ i₁ j := by
  rcases h with ⟨i', hi', hle'⟩
  exact ⟨i', hi', le_trans hle hle'⟩

/-- The out-of-service time (total hovering duration before decommissioning) of UAV `j` under
schedule `σ`, equal to the sum of handover durations `T i` over all flows `i` during which UAV `j`
remains in service. -/
def uavOutOfServiceTime {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (j : Fin m) : ℝ :=
  ∑ i : Fin n, if uavActiveAtFlow passesThrough σ i j then T i else 0

/-- Unfolding lemma for `uavOutOfServiceTime`. -/
theorem uavOutOfServiceTime_def {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (j : Fin m) :
    uavOutOfServiceTime passesThrough T σ j =
      ∑ i : Fin n, if uavActiveAtFlow passesThrough σ i j then T i else 0 := by
  rfl

/-- If all flow handover durations are nonnegative, every UAV's out-of-service time is
nonnegative. -/
theorem uavOutOfServiceTime_nonneg {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] {T : Fin n → ℝ} (hT : ∀ i : Fin n, 0 ≤ T i)
    (σ : Equiv.Perm (Fin n)) (j : Fin m) :
    0 ≤ uavOutOfServiceTime passesThrough T σ j := by
  rw [uavOutOfServiceTime_def]
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact hT i
  · exact le_rfl

/-- If no flow passes through UAV `j`, then its out-of-service time is zero under every
schedule `σ`. -/
theorem uavOutOfServiceTime_eq_zero_of_not_passesThrough {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    (T : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) {j : Fin m}
    (hj : ∀ i : Fin n, ¬ passesThrough i j) :
    uavOutOfServiceTime passesThrough T σ j = 0 := by
  rw [uavOutOfServiceTime_def]
  apply Finset.sum_eq_zero
  intro i _
  have hNotActive : ¬ uavActiveAtFlow passesThrough σ i j := by
    rintro ⟨i', hi', _⟩
    exact hj i' hi'
  exact ite_eq_right_iff.mpr fun h ↦ (hNotActive h).elim

/-- The total hovering energy consumption of all outgoing UAVs under flow handover schedule `σ`,
defined by $\sum_{j=1}^m (\text{out-of-service time of } U_j) \cdot P_j$. -/
def scheduleHoveringEnergy {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ j : Fin m, uavOutOfServiceTime passesThrough T σ j * P j

/-- Unfolding lemma for `scheduleHoveringEnergy`. -/
theorem scheduleHoveringEnergy_def {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ) (σ : Equiv.Perm (Fin n)) :
    scheduleHoveringEnergy passesThrough T P σ =
      ∑ j : Fin m, uavOutOfServiceTime passesThrough T σ j * P j := by
  rfl

/-- Double-sum rearrangement expressing `scheduleHoveringEnergy` as a sum over flows `i` and
UAVs `j` of `T i * P j` whenever UAV `j` is active during the handover of flow `i`. -/
theorem scheduleHoveringEnergy_eq_sum_flows {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ) (σ : Equiv.Perm (Fin n)) :
    scheduleHoveringEnergy passesThrough T P σ =
      ∑ i : Fin n, ∑ j : Fin m,
        if uavActiveAtFlow passesThrough σ i j then T i * P j else 0 := by
  rw [scheduleHoveringEnergy_def]
  simp_rw [uavOutOfServiceTime_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

/-- When all UAVs have uniform hovering power `p`, the total hovering energy factors as
$\left(\sum_{i=1}^n |\text{active UAVs at } F_i| \cdot T_i\right) p$. -/
theorem scheduleHoveringEnergy_const_power {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (p : ℝ) (σ : Equiv.Perm (Fin n)) :
    scheduleHoveringEnergy passesThrough T (fun _ ↦ p) σ =
      (∑ i : Fin n,
        ((Finset.univ.filter (fun j : Fin m ↦ uavActiveAtFlow passesThrough σ i j)).card : ℝ) *
          T i) * p := by
  rw [scheduleHoveringEnergy_eq_sum_flows, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  simp [mul_assoc, mul_comm]

/-- Nonnegativity of `scheduleHoveringEnergy` when flow handover durations and UAV hovering powers
are nonnegative. -/
theorem scheduleHoveringEnergy_nonneg {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] {T : Fin n → ℝ} {P : Fin m → ℝ}
    (hT : ∀ i : Fin n, 0 ≤ T i) (hP : ∀ j : Fin m, 0 ≤ P j) (σ : Equiv.Perm (Fin n)) :
    0 ≤ scheduleHoveringEnergy passesThrough T P σ := by
  rw [scheduleHoveringEnergy_def]
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (uavOutOfServiceTime_nonneg passesThrough hT σ j) (hP j)

/-! ### Flow-UAV Incidence Sets $\Delta_i$ and $\Lambda_j$ -/

/-- The set $\Delta_i \subseteq U$ of outgoing UAVs traversed by flow $F_i$. -/
@[expose] def flowUAVs {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun j : Fin m ↦ passesThrough i j)

/-- Unfolding lemma for `flowUAVs`. -/
theorem flowUAVs_def {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (i : Fin n) :
    flowUAVs passesThrough i = Finset.univ.filter (fun j : Fin m ↦ passesThrough i j) := by
  rfl

/-- A UAV `j` belongs to `flowUAVs passesThrough i` if and only if flow `i` passes through
UAV `j`. -/
@[simp, grind =]
theorem mem_flowUAVs_iff {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (i : Fin n) (j : Fin m) :
    j ∈ flowUAVs passesThrough i ↔ passesThrough i j := by
  rw [flowUAVs_def]
  simp

/-- The number of outgoing UAVs traversed by any single flow $F_i$ is at most $m$. -/
theorem card_flowUAVs_le {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (i : Fin n) :
    (flowUAVs passesThrough i).card ≤ m := by
  simpa using Finset.card_le_univ (flowUAVs passesThrough i)

/-- Every UAV traversed by flow `i` is active during the handover of flow `i` under any schedule
`σ`. -/
theorem flowUAVs_subset_activeUAVs {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    flowUAVs passesThrough i ⊆
      Finset.univ.filter (fun j : Fin m ↦ uavActiveAtFlow passesThrough σ i j) := by
  intro j hj
  rw [Finset.mem_filter]
  rw [mem_flowUAVs_iff] at hj
  exact ⟨Finset.mem_univ j, uavActiveAtFlow_of_passesThrough σ hj⟩

/-- The set $\Lambda_j \subseteq F$ of data flows passing through the $j$-th outgoing UAV. -/
@[expose] def uavFlows {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (j : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ passesThrough i j)

/-- Unfolding lemma for `uavFlows`. -/
theorem uavFlows_def {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (j : Fin m) :
    uavFlows passesThrough j = Finset.univ.filter (fun i : Fin n ↦ passesThrough i j) := by
  rfl

/-- A flow `i` belongs to `uavFlows passesThrough j` if and only if flow `i` passes through
UAV `j`. -/
@[simp, grind =]
theorem mem_uavFlows_iff {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (i : Fin n) (j : Fin m) :
    i ∈ uavFlows passesThrough j ↔ passesThrough i j := by
  rw [uavFlows_def]
  simp

/-- The number of data flows passing through any single UAV $U_j$ is at most $n$. -/
theorem card_uavFlows_le {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (j : Fin m) :
    (uavFlows passesThrough j).card ≤ n := by
  simpa using Finset.card_le_univ (uavFlows passesThrough j)

/-- Every flow in $\Lambda_j$ (`uavFlows passesThrough j`) is a flow during which UAV `j` is active
under any schedule `σ`. -/
theorem uavFlows_subset_activeFlows {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (σ : Equiv.Perm (Fin n)) (j : Fin m) :
    uavFlows passesThrough j ⊆
      Finset.univ.filter (fun i : Fin n ↦ uavActiveAtFlow passesThrough σ i j) := by
  intro i hi
  rw [Finset.mem_filter]
  rw [mem_uavFlows_iff] at hi
  exact ⟨Finset.mem_univ i, uavActiveAtFlow_of_passesThrough σ hi⟩

/-- Bipartite incidence duality between $\Delta_i$ (`flowUAVs`) and $\Lambda_j$ (`uavFlows`):
$j \in \Delta_i \iff i \in \Lambda_j$. -/
theorem mem_flowUAVs_iff_mem_uavFlows {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (i : Fin n) (j : Fin m) :
    j ∈ flowUAVs passesThrough i ↔ i ∈ uavFlows passesThrough j := by
  simp

/-- Weighted double-counting identity swapping a sum over flows $i$ and UAVs $j \in \Delta_i$ with
a sum over UAVs $j$ and flows $i \in \Lambda_j$. -/
theorem sum_flowUAVs_eq_sum_uavFlows {n m : ℕ} {β : Type*} [AddCommMonoid β]
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    (f : Fin n → Fin m → β) :
    (∑ i : Fin n, ∑ j ∈ flowUAVs passesThrough i, f i j) =
      ∑ j : Fin m, ∑ i ∈ uavFlows passesThrough j, f i j := by
  simp_rw [flowUAVs_def, uavFlows_def, Finset.sum_filter]
  exact Finset.sum_comm

/-- Bipartite incidence cardinality identity: the sum of $|\Delta_i|$ over all flows equals the sum
of $|\Lambda_j|$ over all outgoing UAVs. -/
theorem sum_card_flowUAVs_eq_sum_card_uavFlows {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough] :
    (∑ i : Fin n, (flowUAVs passesThrough i).card) =
      ∑ j : Fin m, (uavFlows passesThrough j).card := by
  simp only [Finset.card_eq_sum_ones]
  exact sum_flowUAVs_eq_sum_uavFlows passesThrough (fun _ _ ↦ (1 : ℕ))

/-- The total number of flow-UAV incidences $\sum_{i=1}^n |\Delta_i|$ is at most $n m$. -/
theorem sum_card_flowUAVs_le_mul {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] :
    (∑ i : Fin n, (flowUAVs passesThrough i).card) ≤ n * m := by
  calc
    (∑ i : Fin n, (flowUAVs passesThrough i).card) ≤ ∑ _i : Fin n, m :=
      Finset.sum_le_sum (fun i _ ↦ card_flowUAVs_le passesThrough i)
    _ = n * m := by simp

/-- The total number of flow-UAV incidences $\sum_{j=1}^m |\Lambda_j|$ is at most $n m$. -/
theorem sum_card_uavFlows_le_mul {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] :
    (∑ j : Fin m, (uavFlows passesThrough j).card) ≤ n * m := by
  rw [← sum_card_flowUAVs_eq_sum_card_uavFlows]
  exact sum_card_flowUAVs_le_mul passesThrough

/-- If every flow traverses at least one outgoing UAV, then the total number of flow-UAV
incidences $\sum_{i=1}^n |\Delta_i|$ is at least $n$. -/
theorem card_le_sum_card_flowUAVs {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough]
    (hNonempty : ∀ i : Fin n, (flowUAVs passesThrough i).Nonempty) :
    n ≤ ∑ i : Fin n, (flowUAVs passesThrough i).card := by
  calc
    n = ∑ _i : Fin n, 1 := by simp
    _ ≤ ∑ i : Fin n, (flowUAVs passesThrough i).card :=
      Finset.sum_le_sum (fun i _ ↦ Finset.card_pos.mpr (hNonempty i))

/-- If every outgoing UAV is traversed by at least one flow, then the total number of flow-UAV
incidences $\sum_{j=1}^m |\Lambda_j|$ is at least $m$. -/
theorem card_le_sum_card_uavFlows {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough]
    (hNonempty : ∀ j : Fin m, (uavFlows passesThrough j).Nonempty) :
    m ≤ ∑ j : Fin m, (uavFlows passesThrough j).card := by
  calc
    m = ∑ _j : Fin m, 1 := by simp
    _ ≤ ∑ j : Fin m, (uavFlows passesThrough j).card :=
      Finset.sum_le_sum (fun j _ ↦ Finset.card_pos.mpr (hNonempty j))

end Papers.arxiv_2504_07500
