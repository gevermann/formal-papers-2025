module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fabian Michel, "Wasserstein error bounds for aggregations of continuous-time Markov chains",
arXiv:2512.16634 (2025-12-18), https://arxiv.org/abs/2512.16634. Original paper copyright (c)
2025 Fabian Michel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2512_16634.PolishAndMixture
public import Papers.arxiv_2512_16634.RicciCurvature

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# RSVP State-Space Metric and Markov Process Preview

This module formalizes Section 3.1.7 (the RSVP mobile-node graph metric and six-component
state-space metric/diameter) and Section 5 (preview of error bounds for continuous-state Markov
processes) of Fabian Michel, *"Wasserstein error bounds for aggregations of continuous-time Markov
chains"* (`arXiv:2512.16634`).

## Main declarations

* **RSVP metric and diameter**: `Papers.«arxiv-2512.16634».rsvpMobileGraph`,
  `Papers.«arxiv-2512.16634».rsvpMobileGraph_connected`,
  `Papers.«arxiv-2512.16634».rsvpMobileHop`,
  `Papers.«arxiv-2512.16634».rsvpMobileGraph_dist_eq`,
  `Papers.«arxiv-2512.16634».rsvpMobileDist`, `Papers.«arxiv-2512.16634».RSVPMobileNode`,
  `Papers.«arxiv-2512.16634».stateDiam_rsvpMobileNode`, `Papers.«arxiv-2512.16634».RSVPState`,
  `Papers.«arxiv-2512.16634».stateDiam_rsvpState`,
  `Papers.«arxiv-2512.16634».stateDiam_rsvpState_seven_five`.
* **Markov process preview (Section 5)**:
  `Papers.«arxiv-2512.16634».diracVec_vecMul_exp_smul_dotProduct`,
  `Papers.«arxiv-2512.16634».finiteCTMC_semigroup_operator_laws`,
  `Papers.«arxiv-2512.16634».hasDerivAt_diracVec_vecMul_exp_smul_dotProduct_zero`,
  `Papers.«arxiv-2512.16634».ctmcDisaggMeasure`, `Papers.«arxiv-2512.16634».dtmcDisaggMeasure`,
  `Papers.«arxiv-2512.16634».isProbabilityMeasure_ctmcDisaggMeasure`,
  `Papers.«arxiv-2512.16634».isProbabilityMeasure_dtmcDisaggMeasure`,
  `Papers.«arxiv-2512.16634».ctmcDisaggMeasure_wassersteinEDist_triangle`,
  `Papers.«arxiv-2512.16634».dtmcDisaggMeasure_wassersteinEDist_succ_le`.

## Source correspondence

`main.tex`, `arXiv:2512.16634` (Sections 3.1.7, 5):
* Sections `\label{sssec:rsvp}`, `\label{fig:rsvp_mobile_metric}`: `rsvpMobileGraph`,
  `rsvpMobileDist`, `RSVPMobileNode`, `stateDiam_rsvpMobileNode`, `RSVPState`,
  `stateDiam_rsvpState`, `stateDiam_rsvpState_seven_five` (ambient box diameter `20`; the
  842-state reachable subset of the RSVP model has diameter `18`).
* Section 5 (`\section{Preview: error bounds for Markov processes}`):
  `diracVec_vecMul_exp_smul_dotProduct`, `finiteCTMC_semigroup_operator_laws`,
  `hasDerivAt_diracVec_vecMul_exp_smul_dotProduct_zero`, `ctmcDisaggMeasure`,
  `dtmcDisaggMeasure`, `isProbabilityMeasure_ctmcDisaggMeasure`,
  `isProbabilityMeasure_dtmcDisaggMeasure`, `ctmcDisaggMeasure_wassersteinEDist_triangle`,
  `dtmcDisaggMeasure_wassersteinEDist_succ_le`.

-/

@[expose] public section

open scoped BigOperators Matrix ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti

namespace Papers.arxiv_2512_16634

/-! ### 1. RSVP State-Space Metric and Diameter (Section 3.1.7) -/

section RSVPMetric

/-- Five-vertex mobile-node transition graph (`1..5`, 0-indexed) consisting of the 4-cycle
`0-1-2-4-0` with pendant edge `2-3`. -/
def rsvpMobileGraph : SimpleGraph (Fin 5) where
  Adj a b :=
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
    (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨ (a = 4 ∧ b = 0) ∨ (a = 0 ∧ b = 4) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
  symm := ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp_all⟩

/-- Decidability of adjacency in `rsvpMobileGraph`. -/
instance instDecidableRelRsvpMobileGraphAdj : DecidableRel rsvpMobileGraph.Adj := fun a b ↦
  inferInstanceAs (Decidable (
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
    (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨ (a = 4 ∧ b = 0) ∨ (a = 0 ∧ b = 4) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)))

/-- `rsvpMobileGraph` is connected. -/
theorem rsvpMobileGraph_connected : rsvpMobileGraph.Connected := by
  have h0 : ∀ v : Fin 5, rsvpMobileGraph.Reachable 0 v := fun v ↦ by
    have h01 : rsvpMobileGraph.Adj 0 1 := by decide
    have h12 : rsvpMobileGraph.Adj 1 2 := by decide
    have h23 : rsvpMobileGraph.Adj 2 3 := by decide
    have h04 : rsvpMobileGraph.Adj 0 4 := by decide
    fin_cases v
    · exact .refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · exact h04.reachable
  exact SimpleGraph.Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)

/-- Explicit shortest-path hop distance table on the five-vertex graph `rsvpMobileGraph`. -/
def rsvpMobileHop : Fin 5 → Fin 5 → ℕ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 1
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 2
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 2
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 1 | 4, 3 => 2 | 4, 4 => 0

private lemma rsvpMobileHop_walk_le :
    ∀ {u v : Fin 5} (p : rsvpMobileGraph.Walk u v), rsvpMobileHop u v ≤ p.length
  | u, _, .nil => by fin_cases u <;> decide
  | u, w, .cons (v := v) hadj q => by
    have htri : ∀ a b c : Fin 5, rsvpMobileHop a c ≤ rsvpMobileHop a b + rsvpMobileHop b c := by
      decide
    have hstep : ∀ a b : Fin 5, rsvpMobileGraph.Adj a b → rsvpMobileHop a b ≤ 1 := by decide
    have hle := (htri u v w).trans (add_le_add (hstep u v hadj) (rsvpMobileHop_walk_le q))
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- Exact shortest-path hop distance table on `rsvpMobileGraph`. -/
theorem rsvpMobileGraph_dist_eq (u v : Fin 5) :
    rsvpMobileGraph.dist u v = rsvpMobileHop u v := by
  refine le_antisymm ?_ ?_
  · have h_adj : ∀ a b : Fin 5, rsvpMobileGraph.Adj a b → rsvpMobileGraph.dist a b ≤ 1 :=
      fun a b h ↦ by simpa using SimpleGraph.dist_le h.toWalk
    have h01 := h_adj 0 1 (by decide); have h12 := h_adj 1 2 (by decide)
    have h24 := h_adj 2 4 (by decide); have h40 := h_adj 4 0 (by decide)
    have h23 := h_adj 2 3 (by decide)
    have htri := fun a b c ↦ rsvpMobileGraph_connected.dist_triangle (u := a) (v := b) (w := c)
    have h02 : rsvpMobileGraph.dist 0 2 ≤ 2 := (htri 0 1 2).trans (by omega)
    have h03 : rsvpMobileGraph.dist 0 3 ≤ 3 := (htri 0 2 3).trans (by omega)
    have h13 : rsvpMobileGraph.dist 1 3 ≤ 2 := (htri 1 2 3).trans (by omega)
    have h14 : rsvpMobileGraph.dist 1 4 ≤ 2 := (htri 1 2 4).trans (by omega)
    have h34 : rsvpMobileGraph.dist 3 4 ≤ 2 := by
      have h32 : rsvpMobileGraph.dist 3 2 = rsvpMobileGraph.dist 2 3 := SimpleGraph.dist_comm
      have h := htri 3 2 4
      omega
    fin_cases u <;> fin_cases v <;>
      simp only [rsvpMobileHop, SimpleGraph.dist_self, Nat.zero_le] <;>
      first
      | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h14
      | exact h23 | exact h24 | exact h34 | exact h40
      | (rw [SimpleGraph.dist_comm];
          first
          | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h14
          | exact h23 | exact h24 | exact h34 | exact h40)
  · obtain ⟨p, hp⟩ := rsvpMobileGraph_connected.exists_walk_length_eq_dist u v
    exact hp ▸ rsvpMobileHop_walk_le p

/-- Weighted shortest-path metric `d_G(u, v) = (1 / 2) * rsvpMobileGraph.realDist u v` on the
five mobile-node states. -/
noncomputable def rsvpMobileDist (u v : Fin 5) : ℝ :=
  (1 / 2 : ℝ) * rsvpMobileGraph.realDist u v

theorem rsvpMobileDist_def (u v : Fin 5) :
    rsvpMobileDist u v = (1 / 2 : ℝ) * rsvpMobileGraph.realDist u v := rfl

/-- Explicit shortest-path evaluation of `rsvpMobileDist`. -/
theorem rsvpMobileDist_eq_half_hop (u v : Fin 5) :
    rsvpMobileDist u v = (rsvpMobileHop u v : ℝ) / 2 := by
  rw [rsvpMobileDist_def, SimpleGraph.realDist_def, rsvpMobileGraph_dist_eq]; ring

/-- Symmetry of `rsvpMobileDist`. -/
theorem rsvpMobileDist_comm (u v : Fin 5) : rsvpMobileDist u v = rsvpMobileDist v u := by
  simp only [rsvpMobileDist_def, SimpleGraph.realDist_comm]

/-- Triangle inequality for `rsvpMobileDist`. -/
theorem rsvpMobileDist_triangle (u v w : Fin 5) :
    rsvpMobileDist u w ≤ rsvpMobileDist u v + rsvpMobileDist v w := by
  simp only [rsvpMobileDist_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (rsvpMobileGraph_connected.realDist_triangle u v w) (by norm_num)

/-- Zero-distance characterization for `rsvpMobileDist`. -/
theorem rsvpMobileDist_eq_zero_iff {u v : Fin 5} : rsvpMobileDist u v = 0 ↔ u = v := by
  rw [rsvpMobileDist_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  exact rsvpMobileGraph_connected.realDist_eq_zero_iff

/-- Mobile-node state space equipped with `rsvpMobileDist`. -/
@[ext]
structure RSVPMobileNode where
  /-- State index in `Fin 5` (`0..4` for states `1..5`). -/
  val : Fin 5
  deriving DecidableEq

instance : Fintype RSVPMobileNode :=
  Fintype.ofEquiv (Fin 5) ⟨RSVPMobileNode.mk, RSVPMobileNode.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance : Nonempty RSVPMobileNode := ⟨⟨0⟩⟩

noncomputable instance : MetricSpace RSVPMobileNode where
  dist r s := rsvpMobileDist r.val s.val
  dist_self r := by simp [rsvpMobileDist_def]
  dist_comm r s := rsvpMobileDist_comm r.val s.val
  dist_triangle r s t := rsvpMobileDist_triangle r.val s.val t.val
  eq_of_dist_eq_zero h := RSVPMobileNode.ext (rsvpMobileDist_eq_zero_iff.mp h)

/-- Diameter of `RSVPMobileNode` equals `3 / 2` (attained between idle `0` and handover `3`). -/
theorem stateDiam_rsvpMobileNode : stateDiam RSVPMobileNode = 3 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [stateDiam_def]; refine Finset.sup'_le _ _ fun ⟨⟨a⟩, ⟨b⟩⟩ _ ↦ ?_
    change rsvpMobileDist a b ≤ 3 / 2; rw [rsvpMobileDist_eq_half_hop]
    fin_cases a <;> fin_cases b <;> norm_num [rsvpMobileHop]
  · have h03 : (3 / 2 : ℝ) = dist (⟨0⟩ : RSVPMobileNode) ⟨3⟩ := by
      change (3 / 2 : ℝ) = rsvpMobileDist 0 3
      rw [rsvpMobileDist_eq_half_hop]; norm_num [rsvpMobileHop]
    exact h03.trans_le (dist_le_stateDiam (⟨0⟩ : RSVPMobileNode) ⟨3⟩)

/-- Six-component ambient state space of the RSVP model with capacities `M` and `N`
(`Fin 5 × Fin 5 × Fin 5 × Fin (M + 1) × Fin (N + 1) × Fin (M + 1)`). -/
@[ext]
structure RSVPState (M N : ℕ) where
  /-- State of mobile node 1 (`0..4`). -/
  node1 : Fin 5
  /-- State of mobile node 2 (`0..4`). -/
  node2 : Fin 5
  /-- State of mobile node 3 (`0..4`). -/
  node3 : Fin 5
  /-- Resources used in the lower network channel (`0..M`). -/
  lowerChannel : Fin (M + 1)
  /-- Resources used in the upper network channel (`0..N`). -/
  upperChannel : Fin (N + 1)
  /-- Handover requests handled by the channel monitor (`0..M`). -/
  channelMonitor : Fin (M + 1)
  deriving DecidableEq

/-- Equivalence between `RSVPState M N` and its six-component Cartesian product. -/
def rsvpStateEquiv (M N : ℕ) :
    RSVPState M N ≃ Fin 5 × Fin 5 × Fin 5 × Fin (M + 1) × Fin (N + 1) × Fin (M + 1) where
  toFun s := (s.node1, s.node2, s.node3, s.lowerChannel, s.upperChannel, s.channelMonitor)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (M N : ℕ) : Fintype (RSVPState M N) :=
  Fintype.ofEquiv _ (rsvpStateEquiv M N).symm

instance (M N : ℕ) : Nonempty (RSVPState M N) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

/-- Product metric on `RSVPState M N` matching the RSVP six-component distance formula. -/
noncomputable instance (M N : ℕ) : MetricSpace (RSVPState M N) where
  dist r s :=
    rsvpMobileDist r.node1 s.node1 + rsvpMobileDist r.node2 s.node2 +
      rsvpMobileDist r.node3 s.node3 +
      |(r.lowerChannel.val : ℝ) - s.lowerChannel.val| +
      |(r.upperChannel.val : ℝ) - s.upperChannel.val| +
      (1 / 2 : ℝ) * |(r.channelMonitor.val : ℝ) - s.channelMonitor.val|
  dist_self r := by simp [rsvpMobileDist_def]
  dist_comm r s := by simp only [rsvpMobileDist_comm, abs_sub_comm]
  dist_triangle r s t := by
    linarith [rsvpMobileDist_triangle r.node1 s.node1 t.node1,
      rsvpMobileDist_triangle r.node2 s.node2 t.node2,
      rsvpMobileDist_triangle r.node3 s.node3 t.node3,
      abs_sub_le (r.lowerChannel.val : ℝ) s.lowerChannel.val t.lowerChannel.val,
      abs_sub_le (r.upperChannel.val : ℝ) s.upperChannel.val t.upperChannel.val,
      abs_sub_le (r.channelMonitor.val : ℝ) s.channelMonitor.val t.channelMonitor.val]
  eq_of_dist_eq_zero {r s} h := by
    have hnn : ∀ u v : Fin 5, 0 ≤ rsvpMobileDist u v := fun u v ↦
      mul_nonneg (by norm_num) (SimpleGraph.realDist_nonneg _ _ _)
    have h1 := hnn r.node1 s.node1; have h2 := hnn r.node2 s.node2; have h3 := hnn r.node3 s.node3
    have h4 : 0 ≤ |(r.lowerChannel.val : ℝ) - s.lowerChannel.val| := abs_nonneg _
    have h5 : 0 ≤ |(r.upperChannel.val : ℝ) - s.upperChannel.val| := abs_nonneg _
    have h6 : 0 ≤ (1 / 2 : ℝ) * |(r.channelMonitor.val : ℝ) - s.channelMonitor.val| := by
      positivity
    have he1 : rsvpMobileDist r.node1 s.node1 = 0 := by linarith
    have he2 : rsvpMobileDist r.node2 s.node2 = 0 := by linarith
    have he3 : rsvpMobileDist r.node3 s.node3 = 0 := by linarith
    have he4 : |(r.lowerChannel.val : ℝ) - s.lowerChannel.val| = 0 := by linarith
    have he5 : |(r.upperChannel.val : ℝ) - s.upperChannel.val| = 0 := by linarith
    have he6 : |(r.channelMonitor.val : ℝ) - s.channelMonitor.val| = 0 := by linarith
    exact RSVPState.ext (rsvpMobileDist_eq_zero_iff.mp he1)
      (rsvpMobileDist_eq_zero_iff.mp he2) (rsvpMobileDist_eq_zero_iff.mp he3)
      (Fin.ext (Nat.cast_injective (sub_eq_zero.mp (abs_eq_zero.mp he4))))
      (Fin.ext (Nat.cast_injective (sub_eq_zero.mp (abs_eq_zero.mp he5))))
      (Fin.ext (Nat.cast_injective (sub_eq_zero.mp (abs_eq_zero.mp he6))))

/-- Distance formula on `RSVPState M N`. -/
theorem dist_rsvpState_eq {M N : ℕ} (r s : RSVPState M N) :
    dist r s =
      rsvpMobileDist r.node1 s.node1 + rsvpMobileDist r.node2 s.node2 +
        rsvpMobileDist r.node3 s.node3 +
        |(r.lowerChannel.val : ℝ) - s.lowerChannel.val| +
        |(r.upperChannel.val : ℝ) - s.upperChannel.val| +
        (1 / 2 : ℝ) * |(r.channelMonitor.val : ℝ) - s.channelMonitor.val| := rfl

private lemma rsvpMobileDist_le_three_halves (u v : Fin 5) : rsvpMobileDist u v ≤ 3 / 2 :=
  (dist_le_stateDiam (⟨u⟩ : RSVPMobileNode) ⟨v⟩).trans_eq stateDiam_rsvpMobileNode

private lemma abs_fin_sub_le {K : ℕ} (a b : Fin (K + 1)) :
    |(a.val : ℝ) - (b.val : ℝ)| ≤ (K : ℝ) := by
  have ha : (a.val : ℝ) ≤ K := Nat.cast_le.mpr (Nat.lt_succ_iff.mp a.isLt)
  have hb : (b.val : ℝ) ≤ K := Nat.cast_le.mpr (Nat.lt_succ_iff.mp b.isLt)
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a.val, Nat.cast_nonneg (α := ℝ) b.val]

/-- Cartesian diameter of `RSVPState M N` equals `9 / 2 + M + N + M / 2`. -/
theorem stateDiam_rsvpState (M N : ℕ) :
    stateDiam (RSVPState M N) = 9 / 2 + (M : ℝ) + (N : ℝ) + (M : ℝ) / 2 := by
  refine le_antisymm ?_ ?_
  · rw [stateDiam_def]; refine Finset.sup'_le _ _ fun ⟨r, s⟩ _ ↦ ?_; rw [dist_rsvpState_eq]
    linarith [rsvpMobileDist_le_three_halves r.node1 s.node1,
      rsvpMobileDist_le_three_halves r.node2 s.node2,
      rsvpMobileDist_le_three_halves r.node3 s.node3,
      abs_fin_sub_le r.lowerChannel s.lowerChannel,
      abs_fin_sub_le r.upperChannel s.upperChannel,
      abs_fin_sub_le r.channelMonitor s.channelMonitor]
  · let r₀ : RSVPState M N := ⟨0, 0, 0, 0, 0, 0⟩
    let s₀ : RSVPState M N :=
      ⟨3, 3, 3, ⟨M, Nat.lt_succ_self M⟩, ⟨N, Nat.lt_succ_self N⟩, ⟨M, Nat.lt_succ_self M⟩⟩
    have hdist : dist r₀ s₀ = 9 / 2 + (M : ℝ) + (N : ℝ) + (M : ℝ) / 2 := by
      rw [dist_rsvpState_eq]
      have hm : rsvpMobileDist 0 3 = 3 / 2 := by
        rw [rsvpMobileDist_eq_half_hop]; norm_num [rsvpMobileHop]
      simp only [r₀, s₀, hm, Fin.val_zero, Nat.cast_zero, zero_sub, abs_neg]
      rw [abs_of_nonneg (Nat.cast_nonneg M), abs_of_nonneg (Nat.cast_nonneg N)]; ring
    exact hdist ▸ dist_le_stateDiam r₀ s₀

/-- For `M = 7, N = 5`, the ambient product space `RSVPState 7 5` has diameter `20` (while the
842-state reachable subset of the RSVP model has diameter `18`). -/
theorem stateDiam_rsvpState_seven_five : stateDiam (RSVPState 7 5) = 20 := by
  rw [stateDiam_rsvpState]; norm_num

end RSVPMetric

/-! ### 2. Preview: Error Bounds for Markov Processes (Section 5) -/

section Section5Preview

private lemma measure_finset_sum_apply {ι S : Type*} [MeasurableSpace S] (s : Finset ι)
    (μ : ι → Measure S) (A : Set S) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_apply, ih, Finset.sum_insert hi]

/-- Operator/expectation identity on a finite state space:
`(δ_xᵀ exp(t Q)) ⬝ᵥ f = (exp(t Q) *ᵥ f) x`. -/
theorem diracVec_vecMul_exp_smul_dotProduct {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (t : ℝ) (x : S) (f : S → ℝ) :
    (diracVec x ᵥ* NormedSpace.exp (t • Q)) ⬝ᵥ f = (NormedSpace.exp (t • Q) *ᵥ f) x := by
  rw [diracVec_vecMul_eq_row]; rfl

/-- Finite-state CTMC semigroup laws in matrix and observable-operator form:
`exp(0 • Q) = 1`, `exp((s + t) • Q) = exp(s • Q) * exp(t • Q)`, `exp(0 • Q) *ᵥ f = f`,
`exp((s + t) • Q) *ᵥ f = exp(s • Q) *ᵥ (exp(t • Q) *ᵥ f)`, and stochasticity for `t ≥ 0`. -/
theorem finiteCTMC_semigroup_operator_laws {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (s t : ℝ) (ht : 0 ≤ t) (f : S → ℝ) :
    NormedSpace.exp ((0 : ℝ) • Q) = 1 ∧
      NormedSpace.exp ((s + t) • Q) = NormedSpace.exp (s • Q) * NormedSpace.exp (t • Q) ∧
      NormedSpace.exp ((0 : ℝ) • Q) *ᵥ f = f ∧
      NormedSpace.exp ((s + t) • Q) *ᵥ f =
        NormedSpace.exp (s • Q) *ᵥ (NormedSpace.exp (t • Q) *ᵥ f) ∧
      IsStochasticMatrix (NormedSpace.exp (t • Q)) :=
  ⟨by simp, Matrix.exp_add_smul Q s t, by simp,
    by rw [Matrix.exp_add_smul, Matrix.mulVec_mulVec], Matrix.isStochasticMatrix_exp_smul hQ ht⟩

/-- Generator derivative identity at `t = 0`:
`(d/dt)|_{t=0} (δ_xᵀ exp(t Q)) ⬝ᵥ f = (Q *ᵥ f) x`. -/
theorem hasDerivAt_diracVec_vecMul_exp_smul_dotProduct_zero {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (x : S) (f : S → ℝ) :
    HasDerivAt (fun t : ℝ ↦ (diracVec x ᵥ* NormedSpace.exp (t • Q)) ⬝ᵥ f) ((Q *ᵥ f) x) 0 := by
  have hpi := hasDerivAt_pi.mp (hasDerivAt_vecMul_exp_smul_zero (diracVec x) Q)
  have hd : HasDerivAt (fun t : ℝ ↦ ∑ y : S, (diracVec x ᵥ* NormedSpace.exp (t • Q)) y * f y)
      (∑ y : S, (diracVec x ᵥ* Q) y * f y) 0 :=
    HasDerivAt.fun_sum fun y _ ↦
      ((hpi y).fun_mul (hasDerivAt_const (0 : ℝ) (f y))).congr_deriv (by ring)
  have heq : ∑ y : S, (diracVec x ᵥ* Q) y * f y = (Q *ᵥ f) x := by
    rw [diracVec_vecMul_eq_row]; rfl
  rwa [heq] at hd

/-- Measure-valued CTMC disaggregation approximation
`p̃_t = ∑ i, π_t(i) • a_i` where `π_t = π₀ᵀ exp(t Θ)`. -/
noncomputable def ctmcDisaggMeasure {SBar S : Type*} [Fintype SBar] [DecidableEq SBar]
    [MeasurableSpace S] (π₀ : SBar → ℝ) (Θ : Matrix SBar SBar ℝ) (a : SBar → Measure S)
    (t : ℝ) : Measure S :=
  ∑ i : SBar, ENNReal.ofReal ((π₀ ᵥ* NormedSpace.exp (t • Θ)) i) • a i

theorem ctmcDisaggMeasure_def {SBar S : Type*} [Fintype SBar] [DecidableEq SBar]
    [MeasurableSpace S] (π₀ : SBar → ℝ) (Θ : Matrix SBar SBar ℝ) (a : SBar → Measure S)
    (t : ℝ) :
    ctmcDisaggMeasure π₀ Θ a t =
      ∑ i : SBar, ENNReal.ofReal ((π₀ ᵥ* NormedSpace.exp (t • Θ)) i) • a i := rfl

/-- Measure-valued DTMC disaggregation approximation
`p̃_k = ∑ i, π_k(i) • a_i` where `π_k = π₀ᵀ PBar^k`. -/
noncomputable def dtmcDisaggMeasure {SBar S : Type*} [Fintype SBar] [DecidableEq SBar]
    [MeasurableSpace S] (π₀ : SBar → ℝ) (PBar : Matrix SBar SBar ℝ) (a : SBar → Measure S)
    (k : ℕ) : Measure S :=
  ∑ i : SBar, ENNReal.ofReal ((π₀ ᵥ* PBar ^ k) i) • a i

theorem dtmcDisaggMeasure_def {SBar S : Type*} [Fintype SBar] [DecidableEq SBar]
    [MeasurableSpace S] (π₀ : SBar → ℝ) (PBar : Matrix SBar SBar ℝ) (a : SBar → Measure S)
    (k : ℕ) :
    dtmcDisaggMeasure π₀ PBar a k =
      ∑ i : SBar, ENNReal.ofReal ((π₀ ᵥ* PBar ^ k) i) • a i := rfl

private lemma isProbabilityMeasure_finsetSum_ofReal_smul {SBar S : Type*} [Fintype SBar]
    [MeasurableSpace S] {w : SBar → ℝ} (hw : IsProbDist w) (a : SBar → Measure S)
    [∀ i, IsProbabilityMeasure (a i)] :
    IsProbabilityMeasure (∑ i : SBar, ENNReal.ofReal (w i) • a i) := by
  refine ⟨?_⟩
  rw [measure_finset_sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw.nonneg i), hw.sum_eq_one, ENNReal.ofReal_one]

/-- Every CTMC disaggregation mixture `ctmcDisaggMeasure π₀ Θ a t` (`0 ≤ t`) is a probability
measure. -/
theorem isProbabilityMeasure_ctmcDisaggMeasure {SBar S : Type*} [Fintype SBar] [DecidableEq SBar]
    [MeasurableSpace S] {π₀ : SBar → ℝ} (hπ₀ : IsProbDist π₀) {Θ : Matrix SBar SBar ℝ}
    (hΘ : Θ.IsMarkovGenerator) (a : SBar → Measure S) [∀ i, IsProbabilityMeasure (a i)]
    {t : ℝ} (ht : 0 ≤ t) : IsProbabilityMeasure (ctmcDisaggMeasure π₀ Θ a t) :=
  ctmcDisaggMeasure_def π₀ Θ a t ▸
    isProbabilityMeasure_finsetSum_ofReal_smul (isProbDist_vecMul_exp_smul hπ₀ hΘ ht) a

/-- Every DTMC disaggregation mixture `dtmcDisaggMeasure π₀ PBar a k` is a probability measure. -/
theorem isProbabilityMeasure_dtmcDisaggMeasure {SBar S : Type*} [Fintype SBar] [DecidableEq SBar]
    [MeasurableSpace S] {π₀ : SBar → ℝ} (hπ₀ : IsProbDist π₀) {PBar : Matrix SBar SBar ℝ}
    (hPBar : IsStochasticMatrix PBar) (a : SBar → Measure S) [∀ i, IsProbabilityMeasure (a i)]
    (k : ℕ) : IsProbabilityMeasure (dtmcDisaggMeasure π₀ PBar a k) :=
  dtmcDisaggMeasure_def π₀ PBar a k ▸
    isProbabilityMeasure_finsetSum_ofReal_smul (isProbDist_vecMul_pow hπ₀ hPBar k) a

/-- Semigroup restart identity for `ctmcDisaggMeasure`:
`p̃_{t + u}` equals the disaggregation started from `π_t` evolved by `u`. -/
theorem ctmcDisaggMeasure_add {SBar S : Type*} [Fintype SBar] [DecidableEq SBar]
    [MeasurableSpace S] (π₀ : SBar → ℝ) (Θ : Matrix SBar SBar ℝ) (a : SBar → Measure S)
    (t u : ℝ) :
    ctmcDisaggMeasure π₀ Θ a (t + u) =
      ctmcDisaggMeasure (π₀ ᵥ* NormedSpace.exp (t • Θ)) Θ a u := by
  simp only [ctmcDisaggMeasure_def, Matrix.exp_add_smul, Matrix.vecMul_vecMul]

/-- Triangle-inequality error decomposition for CTMC disaggregations on a standard Borel space
equipped with a measurable extended pseudometric. -/
theorem ctmcDisaggMeasure_wassersteinEDist_triangle {SBar S : Type*} [Fintype SBar]
    [DecidableEq SBar] [MeasurableSpace S] [TopologicalSpace S] [WeakPseudoEMetricSpace S]
    [StandardBorelSpace S] (hd : Measurable fun z : S × S ↦ edist z.1 z.2)
    {π₀ : SBar → ℝ} (hπ₀ : IsProbDist π₀) {Θ : Matrix SBar SBar ℝ} (hΘ : Θ.IsMarkovGenerator)
    (a : SBar → Measure S) [∀ i, IsProbabilityMeasure (a i)] (P_u : Kernel S S)
    [IsMarkovKernel P_u] (p_t : Measure S) {t u : ℝ} (ht : 0 ≤ t) :
    wassersteinEDist 1 (ctmcDisaggMeasure π₀ Θ a (t + u)) (P_u ∘ₘ p_t) ≤
      wassersteinEDist 1 (ctmcDisaggMeasure π₀ Θ a (t + u))
        (P_u ∘ₘ ctmcDisaggMeasure π₀ Θ a t) +
      wassersteinEDist 1 (P_u ∘ₘ ctmcDisaggMeasure π₀ Θ a t) (P_u ∘ₘ p_t) := by
  have : IsProbabilityMeasure (ctmcDisaggMeasure π₀ Θ a t) :=
    isProbabilityMeasure_ctmcDisaggMeasure hπ₀ hΘ a ht
  exact wassersteinEDist_triangle hd le_rfl _ _ _

/-- One-step mixture regrouping for `dtmcDisaggMeasure`:
`p̃_{k+1} = ∑ i, π_k(i) • (∑ j, PBar(i, j) • a_j)`. -/
theorem dtmcDisaggMeasure_succ_eq {SBar S : Type*} [Fintype SBar] [DecidableEq SBar]
    [MeasurableSpace S] {π₀ : SBar → ℝ} (hπ₀ : IsProbDist π₀) {PBar : Matrix SBar SBar ℝ}
    (hPBar : IsStochasticMatrix PBar) (a : SBar → Measure S) (k : ℕ) :
    dtmcDisaggMeasure π₀ PBar a (k + 1) =
      ∑ i : SBar, ENNReal.ofReal ((π₀ ᵥ* PBar ^ k) i) •
        (∑ j : SBar, ENNReal.ofReal (PBar i j) • a j) := by
  have hπk := isProbDist_vecMul_pow hπ₀ hPBar k
  ext s hs
  rw [dtmcDisaggMeasure_def, pow_succ, ← Matrix.vecMul_vecMul]
  simp only [measure_finset_sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hrow : ∀ j : SBar,
      ENNReal.ofReal (((π₀ ᵥ* PBar ^ k) ᵥ* PBar) j) =
        ∑ i : SBar, ENNReal.ofReal ((π₀ ᵥ* PBar ^ k) i) * ENNReal.ofReal (PBar i j) := fun j ↦ by
    change ENNReal.ofReal (∑ i : SBar, (π₀ ᵥ* PBar ^ k) i * PBar i j) = _
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hπk.nonneg i) (hPBar.nonneg i j))]
    exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (hπk.nonneg i)
  simp_rw [hrow, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm

private lemma kernel_comp_finsetSum_ofReal_smul {ι S : Type*} [MeasurableSpace S]
    (s : Finset ι) (w : ι → ℝ) (a : ι → Measure S) (κ : Kernel S S) :
    κ ∘ₘ (∑ i ∈ s, ENNReal.ofReal (w i) • a i) =
      ∑ i ∈ s, ENNReal.ofReal (w i) • (κ ∘ₘ a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Measure.comp_add, Measure.comp_smul, ih, Finset.sum_insert hi]

private lemma hasFiniteMoment_finsetSum_ofReal_smul {ι S : Type*} [MeasurableSpace S]
    [PseudoMetricSpace S] [OpensMeasurableSpace S] (s : Finset ι) (hs : s.Nonempty)
    (w : ι → ℝ) (a : ι → Measure S) [∀ i, IsFiniteMeasure (a i)]
    (ha : ∀ i, HasFiniteMoment 1 (a i)) :
    HasFiniteMoment 1 (∑ i ∈ s, ENNReal.ofReal (w i) • a i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using (ha i).smul_measure ENNReal.ofReal_ne_top
  | cons i s hi hs' ih =>
    rw [Finset.sum_cons]
    have : IsFiniteMeasure (∑ j ∈ s, ENNReal.ofReal (w j) • a j) := ⟨by
      rw [measure_finset_sum_apply]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact ENNReal.sum_lt_top.mpr fun j _ ↦
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)).lt_top⟩
    exact ((ha i).smul_measure ENNReal.ofReal_ne_top).add_measure ih

/-- One-step Wasserstein error recursion for DTMC disaggregations on a separable standard Borel
metric space: `W₁(p̃_{k+1}, P_Δ ∘ₘ p_k) ≤ ∑ i, π_k(i) b_i + c W₁(p̃_k, p_k)`. -/
theorem dtmcDisaggMeasure_wassersteinEDist_succ_le {SBar S : Type*} [Fintype SBar]
    [DecidableEq SBar] [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [TopologicalSpace.SeparableSpace S] [StandardBorelSpace S] {π₀ : SBar → ℝ}
    (hπ₀ : IsProbDist π₀) {PBar : Matrix SBar SBar ℝ} (hPBar : IsStochasticMatrix PBar)
    (a : SBar → Measure S) [∀ i, IsProbabilityMeasure (a i)]
    (ha_mom : ∀ i, HasFiniteMoment 1 (a i)) (P_Δ : Kernel S S) [IsMarkovKernel P_Δ]
    {c : ℝ≥0} (hPΔ : IsWassersteinContractive 1 c P_Δ)
    (hPΔ_mom : ∀ x : S, HasFiniteMoment 1 (P_Δ x)) (p_k : Measure S)
    [IsProbabilityMeasure p_k] (hp_k_mom : HasFiniteMoment 1 p_k) (b : SBar → ℝ)
    (hb : ∀ i, (wassersteinEDist 1 (∑ j : SBar, ENNReal.ofReal (PBar i j) • a j)
      (P_Δ ∘ₘ a i)).toReal ≤ b i) (k : ℕ) :
    (wassersteinEDist 1 (dtmcDisaggMeasure π₀ PBar a (k + 1)) (P_Δ ∘ₘ p_k)).toReal ≤
      (∑ i : SBar, (π₀ ᵥ* PBar ^ k) i * b i) +
        (c : ℝ) * (wassersteinEDist 1 (dtmcDisaggMeasure π₀ PBar a k) p_k).toReal := by
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  have : Nonempty SBar := hπ₀.nonempty
  have hπk := isProbDist_vecMul_pow hπ₀ hPBar k
  let pTilde_k : Measure S := dtmcDisaggMeasure π₀ PBar a k
  have : IsProbabilityMeasure pTilde_k := isProbabilityMeasure_dtmcDisaggMeasure hπ₀ hPBar a k
  have : IsProbabilityMeasure (dtmcDisaggMeasure π₀ PBar a (k + 1)) :=
    isProbabilityMeasure_dtmcDisaggMeasure hπ₀ hPBar a (k + 1)
  have hagg_prob : ∀ i : SBar, IsProbabilityMeasure (∑ j : SBar, ENNReal.ofReal (PBar i j) • a j) :=
    fun i ↦ isProbabilityMeasure_finsetSum_ofReal_smul ⟨hPBar.nonneg i, hPBar.row_sum i⟩ a
  have hagg_mom : ∀ i : SBar, HasFiniteMoment 1 (∑ j : SBar, ENNReal.ofReal (PBar i j) • a j) :=
    fun i ↦ hasFiniteMoment_finsetSum_ofReal_smul Finset.univ Finset.univ_nonempty (PBar i) a ha_mom
  have hpTilde_k_mom : HasFiniteMoment 1 pTilde_k :=
    hasFiniteMoment_finsetSum_ofReal_smul Finset.univ Finset.univ_nonempty (π₀ ᵥ* PBar ^ k) a ha_mom
  have hpTilde_succ_mom : HasFiniteMoment 1 (dtmcDisaggMeasure π₀ PBar a (k + 1)) :=
    hasFiniteMoment_finsetSum_ofReal_smul Finset.univ Finset.univ_nonempty
      (π₀ ᵥ* PBar ^ (k + 1)) a ha_mom
  have hcomp_mom := hPΔ.hasFiniteMoment_comp le_rfl hPΔ_mom hpTilde_k_mom
  have hpk_comp_mom := hPΔ.hasFiniteMoment_comp le_rfl hPΔ_mom hp_k_mom
  have hfin : ∀ {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      HasFiniteMoment 1 μ → HasFiniteMoment 1 ν → wassersteinEDist 1 μ ν ≠ ∞ :=
    fun hμ hν ↦ (hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hμ).mp hν
  have hfin_i : ∀ i : SBar,
      wassersteinEDist 1 (∑ j : SBar, ENNReal.ofReal (PBar i j) • a j) (P_Δ ∘ₘ a i) ≠ ∞ :=
    fun i ↦ hfin (hagg_mom i) (hPΔ.hasFiniteMoment_comp le_rfl hPΔ_mom (ha_mom i))
  have hfin_1 := hfin hpTilde_succ_mom hcomp_mom
  have hfin_2 := hfin hcomp_mom hpk_comp_mom
  have hfin_k := hfin hpTilde_k_mom hp_k_mom
  have htri := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_1, hfin_2⟩)
    (wassersteinEDist_triangle measurable_edist le_rfl
      (dtmcDisaggMeasure π₀ PBar a (k + 1)) (P_Δ ∘ₘ pTilde_k) (P_Δ ∘ₘ p_k))
  rw [ENNReal.toReal_add hfin_1 hfin_2] at htri
  have hterm1 :
      (wassersteinEDist 1 (dtmcDisaggMeasure π₀ PBar a (k + 1)) (P_Δ ∘ₘ pTilde_k)).toReal ≤
        ∑ i : SBar, (π₀ ᵥ* PBar ^ k) i * b i := by
    have hcomp_eq : P_Δ ∘ₘ pTilde_k =
        ∑ i : SBar, ENNReal.ofReal ((π₀ ᵥ* PBar ^ k) i) • (P_Δ ∘ₘ a i) := by
      dsimp only [pTilde_k]; rw [dtmcDisaggMeasure_def]
      exact kernel_comp_finsetSum_ofReal_smul Finset.univ _ a P_Δ
    rw [dtmcDisaggMeasure_succ_eq hπ₀ hPBar a k, hcomp_eq]
    exact wassersteinEDist_one_disagg_mixture_le measurable_edist hπk.nonneg
      (fun i ↦ ∑ j : SBar, ENNReal.ofReal (PBar i j) • a j) (fun i ↦ P_Δ ∘ₘ a i) b hb hfin_i
  have hterm2 :
      (wassersteinEDist 1 (P_Δ ∘ₘ pTilde_k) (P_Δ ∘ₘ p_k)).toReal ≤
        (c : ℝ) * (wassersteinEDist 1 pTilde_k p_k).toReal := by
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin_k)
      (hPΔ.wassersteinEDist_comp_le le_rfl ENNReal.one_ne_top hPΔ_mom hpTilde_k_mom hp_k_mom)
    simpa [ENNReal.toReal_mul, ENNReal.coe_toReal] using hreal
  exact htri.trans (add_le_add hterm1 hterm2)

end Section5Preview

end Papers.arxiv_2512_16634
