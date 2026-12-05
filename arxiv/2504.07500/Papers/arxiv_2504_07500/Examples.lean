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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2504_07500.Basic
public import Papers.arxiv_2504_07500.StrictOrder
public import Papers.arxiv_2504_07500.ILP
public import Papers.arxiv_2504_07500.Heuristic
import Mathlib.Tactic

/-!
# Sample Network Benchmarks, Physical Channel Models, and MCMC Evaluation

This module formalizes the complete benchmark verification of the $4$-flow, $5$-UAV software-defined
UAV network and the physical channel, UAV hovering power, and Markov Chain Monte Carlo (MCMC)
confidence interval models from Sections II, III, IV, and V of Mohammad Javad-Kalbasi and Shahrokh
Valaee, *"Energy-Efficient UAV Replacement in Software-Defined UAV Networks"*, arXiv:2504.07500v1.

All proofs are carried out under standard Lean axioms.

## Main declarations

* `sampleNu`, `sampleNf`, `sampleM`, `sampleN`, `samplePassesThroughBool`, `samplePassesThrough`,
  `sampleT`, `sampleT_zero_eq_flowHandoverTime`, `sampleT_one_eq_flowHandoverTime`,
  `sampleT_two_eq_flowHandoverTime`, `sampleT_three_eq_flowHandoverTime`, `sampleP`,
  `sample_flowUAVs_nonempty`, `sample_uavFlows_nonempty`:
  parameters, bipartite incidence relation, handover durations derived from SDN rule latencies,
  uniform hovering power, and joint non-vacuity of the standing assumptions on the $4$-flow,
  $5$-UAV sample network.
* `sampleSchedule1`, `sampleSchedule1_uavOutOfServiceTime_0`,
  `sampleSchedule1_uavOutOfServiceTime_1`, `sampleSchedule1_uavOutOfServiceTime_2`,
  `sampleSchedule1_uavOutOfServiceTime_3`, `sampleSchedule1_uavOutOfServiceTime_4`,
  `sampleSchedule1_energy_symbolic`, `sampleSchedule1_energy_eq`, `sampleSchedule2`,
  `sampleSchedule2_energy_symbolic`, `sampleSchedule2_energy_eq`:
  exact per-UAV out-of-service times and hovering energy evaluations ($E_1 = 50\,\mathrm{J}$,
  $E_2 = 57\,\mathrm{J}$) for the two benchmark handover schedules.
* `sampleOptSchedule`, `sampleOptSchedule_energy_symbolic`, `sampleOptSchedule_energy_eq`,
  `fig5HierarchyPerm`, `fig5OptimalILP`, `isFeasibleILP_fig5OptimalILP`,
  `ilpObjective_fig5OptimalILP`, `fig5OptimalILP_longest_path`, `sampleOptSchedule_isOptimal`,
  `fig5OptimalILP_isOptimal`:
  global optimality ($E^{\mathrm{opt}} = 46\,\mathrm{J}$) over all $24$ flow handover permutations
  and all feasible ILP solutions, together with the unique longest directed path inducing the
  $9$-vertex linear hierarchy.
* `sample_uavReplacementTime_0`–`sample_uavReplacementTime_4`,
  `sample_flowScore_0`–`sample_flowScore_3`, `sample_flowScore_order`, `sampleAlg1Schedule`,
  `isAlgorithm1Schedule_sampleAlg1Schedule`, `sample_isAlgorithm1Schedule_first_two`,
  `sampleAlg1Schedule_energy_symbolic`, `sampleAlg1Schedule_energy_eq`,
  `sample_isAlgorithm1Schedule_energy_eq`, `sample_alg1ExecSchedule_energy_eq`,
  `sample_energy_comparison`:
  complete heuristic score evaluation on the sample network ($E^{\mathrm{Alg1}} = 47\,\mathrm{J}$),
  tie-breaking invariance across all valid descending-score schedules, and executable heuristic
  energy verification.
* `losPathLoss`, `uavSNR`, `hasSuccessfulLink`, `uavHoveringPower`, `simParam_uavHoveringPower_pos`,
  `mcmcSampleMean`, `mcmcStandardError`, `mcmcStandardError_sq`, `mcmcStandardError_pos`,
  `mcmcConfidenceInterval95`, `mcmcConfidenceInterval95_fst_lt_snd`:
  line-of-sight air-to-air path loss, SNR threshold link condition, rotorcraft hovering power, and
  MCMC sample mean, standard error, and approximate $95\%$ confidence interval properties.

## Source correspondence

* Section II (`\label{statsec}`), Fig. 2 (`\label{statement}`), Fig. 3 (`\label{twoschedule}`):
  `sampleNu`, `sampleNf`, `sampleM`, `sampleN`, `samplePassesThrough`, `sampleT`,
  `sampleT_zero_eq_flowHandoverTime`–`sampleT_three_eq_flowHandoverTime`, `sampleP`,
  `sampleSchedule1`, `sampleSchedule1_uavOutOfServiceTime_0`–`4`,
  `sampleSchedule1_energy_symbolic`, `sampleSchedule1_energy_eq`, `sampleSchedule2`,
  `sampleSchedule2_energy_symbolic`, `sampleSchedule2_energy_eq`.
* Section III (`\label{formsec}`), Fig. 4 (`\label{Dependencii}`),
  Fig. 5 (`\label{optimalordering}`):
  `sampleOptSchedule`, `sampleOptSchedule_energy_symbolic`, `sampleOptSchedule_energy_eq`,
  `fig5HierarchyPerm`, `fig5OptimalILP`, `dependencyRel_subset_fig5StrictOrder`,
  `isFeasibleILP_fig5OptimalILP`, `ilpObjective_fig5OptimalILP`, `fig5OptimalILP_longest_path`,
  `sampleOptSchedule_isOptimal`, `fig5OptimalILP_isOptimal`.
* Section IV (`\label{heusec}`), sample network evaluation:
  `sample_flowUAVs_0`–`3`, `sample_uavFlows_0`–`4`, `sample_alg1Step1Ops_eq`,
  `sample_alg1Step2Ops_eq`, `sample_uavReplacementTime_0`–`4`, `sample_flowScore_0`–`3`,
  `sample_flowScore_order`, `sampleAlg1Schedule`, `isAlgorithm1Schedule_sampleAlg1Schedule`,
  `sample_isAlgorithm1Schedule_first_two`, `sampleAlg1Schedule_energy_symbolic`,
  `sampleAlg1Schedule_energy_eq`, `sample_isAlgorithm1Schedule_energy_eq`,
  `sample_alg1ExecSchedule_energy_eq`, `sample_energy_comparison`.
* Section V (`\label{numsec}`), Simulation Setup & Performance Evaluation:
  `losPathLoss`, `uavSNR`, `hasSuccessfulLink`, `uavHoveringPower`, `simParam_uavHoveringPower_pos`,
  `mcmcSampleMean`, `mcmcStandardError`, `mcmcStandardError_sq`, `mcmcStandardError_pos`,
  `mcmcConfidenceInterval95`, `mcmcConfidenceInterval95_fst_lt_snd`.
-/

public section

namespace Papers.arxiv_2504_07500

/-! ### Part 1: 4-Flow, 5-UAV Sample Network Parameters and Non-Vacuity -/

/-- Total number of UAVs in the sample network ($N_u = 14$). -/
def sampleNu : ℕ := 14

/-- Total number of data flows in the sample network ($N_f = 6$). -/
def sampleNf : ℕ := 6

/-- Number of outgoing UAVs in the sample network ($m = 5$). -/
def sampleM : ℕ := 5

/-- Number of data flows passing through outgoing UAVs in the sample network ($n = 4$). -/
def sampleN : ℕ := 4

/-- Boolean incidence table for the $4$-flow, $5$-UAV sample network:
* $F_1$ (`i = 0`) passes through $U_1, U_2, U_3$ (`j ∈ {0, 1, 2}`),
* $F_2$ (`i = 1`) passes through $U_1, U_4$ (`j ∈ {0, 3}`),
* $F_3$ (`i = 2`) passes through $U_3, U_4$ (`j ∈ {2, 3}`),
* $F_4$ (`i = 3`) passes through $U_4, U_5$ (`j ∈ {3, 4}`). -/
@[expose] def samplePassesThroughBool (i : Fin 4) (j : Fin 5) : Bool :=
  match i.val with
  | 0 => j.val == 0 || j.val == 1 || j.val == 2
  | 1 => j.val == 0 || j.val == 3
  | 2 => j.val == 2 || j.val == 3
  | _ => j.val == 3 || j.val == 4

/-- Flow-UAV incidence relation for the $4$-flow, $5$-UAV sample network. -/
@[expose] def samplePassesThrough (i : Fin 4) (j : Fin 5) : Prop :=
  samplePassesThroughBool i j = true

/-- Decidability of `samplePassesThrough`. -/
instance instDecidableRelSamplePassesThrough : DecidableRel samplePassesThrough :=
  fun i j ↦ inferInstanceAs (Decidable (samplePassesThroughBool i j = true))

/-- Characterization of `samplePassesThrough` via `samplePassesThroughBool`. -/
@[simp, grind =]
theorem samplePassesThrough_iff (i : Fin 4) (j : Fin 5) :
    samplePassesThrough i j ↔ samplePassesThroughBool i j = true :=
  Iff.rfl

/-- Flow handover durations (in seconds) for the sample network:
$T_1 = 40\,\mathrm{ms} = 0.04\,\mathrm{s}$,
$T_2 = T_3 = T_4 = 30\,\mathrm{ms} = 0.03\,\mathrm{s}$. -/
def sampleT : Fin 4 → ℝ :=
  ![0.04, 0.03, 0.03, 0.03]

/-- Definitional expansion of `sampleT`. -/
theorem sampleT_def : sampleT = ![0.04, 0.03, 0.03, 0.03] := by
  rfl

/-- Handover duration of flow $F_1$ (`i = 0`) in seconds ($0.04\,\mathrm{s}$). -/
@[simp, grind =]
theorem sampleT_zero : sampleT 0 = 0.04 := by
  rfl

/-- Handover duration of flow $F_2$ (`i = 1`) in seconds ($0.03\,\mathrm{s}$). -/
@[simp, grind =]
theorem sampleT_one : sampleT 1 = 0.03 := by
  rfl

/-- Handover duration of flow $F_3$ (`i = 2`) in seconds ($0.03\,\mathrm{s}$). -/
@[simp, grind =]
theorem sampleT_two : sampleT 2 = 0.03 := by
  rfl

/-- Handover duration of flow $F_4$ (`i = 3`) in seconds ($0.03\,\mathrm{s}$). -/
@[simp, grind =]
theorem sampleT_three : sampleT 3 = 0.03 := by
  rfl

/-- Strict positivity of every flow handover duration in the sample network. -/
theorem sampleT_pos (i : Fin 4) : 0 < sampleT i := by
  fin_cases i <;> norm_num

/-- Nonnegativity of every flow handover duration in the sample network. -/
theorem sampleT_nonneg (i : Fin 4) : 0 ≤ sampleT i :=
  le_of_lt (sampleT_pos i)

/-- Flow $F_1$ handover duration ($40\,\mathrm{ms}$) equals `flowHandoverTime` with $3$ deletions,
$3$ insertions, and $1$ modification under standard per-rule latencies in seconds. -/
theorem sampleT_zero_eq_flowHandoverTime :
    sampleT 0 = flowHandoverTime 3 3 1 stdTauDelSec stdTauInsSec stdTauModSec := by
  rw [sampleT_zero, flowHandoverTime_def, stdTauDelSec_def, stdTauInsSec_def, stdTauModSec_def]
  norm_num

/-- Flow $F_2$ handover duration ($30\,\mathrm{ms}$) equals `flowHandoverTime` with $2$ deletions,
$2$ insertions, and $1$ modification under standard per-rule latencies in seconds. -/
theorem sampleT_one_eq_flowHandoverTime :
    sampleT 1 = flowHandoverTime 2 2 1 stdTauDelSec stdTauInsSec stdTauModSec := by
  rw [sampleT_one, flowHandoverTime_def, stdTauDelSec_def, stdTauInsSec_def, stdTauModSec_def]
  norm_num

/-- Flow $F_3$ handover duration ($30\,\mathrm{ms}$) equals `flowHandoverTime` with $2$ deletions,
$2$ insertions, and $1$ modification under standard per-rule latencies in seconds. -/
theorem sampleT_two_eq_flowHandoverTime :
    sampleT 2 = flowHandoverTime 2 2 1 stdTauDelSec stdTauInsSec stdTauModSec := by
  rw [sampleT_two, flowHandoverTime_def, stdTauDelSec_def, stdTauInsSec_def, stdTauModSec_def]
  norm_num

/-- Flow $F_4$ handover duration ($30\,\mathrm{ms}$) equals `flowHandoverTime` with $2$ deletions,
$2$ insertions, and $1$ modification under standard per-rule latencies in seconds. -/
theorem sampleT_three_eq_flowHandoverTime :
    sampleT 3 = flowHandoverTime 2 2 1 stdTauDelSec stdTauInsSec stdTauModSec := by
  rw [sampleT_three, flowHandoverTime_def, stdTauDelSec_def, stdTauInsSec_def, stdTauModSec_def]
  norm_num

/-- Uniform hovering power (in watts) of the $5$ outgoing UAVs in the sample network
($P = 100\,\mathrm{W}$). -/
def sampleP : Fin 5 → ℝ :=
  fun _ ↦ 100

/-- Definitional expansion of `sampleP`. -/
theorem sampleP_def : sampleP = fun _ ↦ 100 := by
  rfl

/-- Evaluation of `sampleP` at any outgoing UAV `j : Fin 5`. -/
@[simp, grind =]
theorem sampleP_apply (j : Fin 5) : sampleP j = 100 := by
  rfl

/-- Strict positivity of every outgoing UAV's hovering power in the sample network. -/
theorem sampleP_pos (j : Fin 5) : 0 < sampleP j := by
  rw [sampleP_apply]
  norm_num

/-- Nonnegativity of every outgoing UAV's hovering power in the sample network. -/
theorem sampleP_nonneg (j : Fin 5) : 0 ≤ sampleP j :=
  le_of_lt (sampleP_pos j)

/-- Joint non-vacuity: every flow in the sample network traverses at least one outgoing UAV. -/
theorem sample_flowUAVs_nonempty : ∀ i : Fin 4, (flowUAVs samplePassesThrough i).Nonempty := by
  decide

/-- Joint non-vacuity: every outgoing UAV in the sample network is traversed by at least one
flow. -/
theorem sample_uavFlows_nonempty : ∀ j : Fin 5, (uavFlows samplePassesThrough j).Nonempty := by
  decide

/-! ### Benchmark Schedules 1 and 2 -/

/-- First benchmark handover schedule $(F_2, F_1, F_3, F_4)$ on `Fin 4`, swapping step $0$ and
step $1$. -/
@[expose] def sampleSchedule1 : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1

/-- Number of outgoing UAVs in the sample network remaining active during the handover of flow `i`
under schedule `σ`. -/
private abbrev sampleActiveCount (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : ℕ :=
  (Finset.univ.filter (fun j : Fin 5 ↦ uavActiveAtFlow samplePassesThrough σ i j)).card

/-- Under `sampleSchedule1` $(F_2, F_1, F_3, F_4)$, UAV $U_1$ (`j = 0`) goes out of service at
time $T_2 + T_1$. -/
theorem sampleSchedule1_uavOutOfServiceTime_0 (T : Fin 4 → ℝ) :
    uavOutOfServiceTime samplePassesThrough T sampleSchedule1 0 = T 1 + T 0 := by
  rw [uavOutOfServiceTime_def, Fin.sum_univ_four]
  have h0 : uavActiveAtFlow samplePassesThrough sampleSchedule1 0 0 := by decide
  have h1 : uavActiveAtFlow samplePassesThrough sampleSchedule1 1 0 := by decide
  have h2 : ¬ uavActiveAtFlow samplePassesThrough sampleSchedule1 2 0 := by decide
  have h3 : ¬ uavActiveAtFlow samplePassesThrough sampleSchedule1 3 0 := by decide
  simp only [h0, h1, h2, h3, ↓reduceIte, add_zero]
  ring

/-- Under `sampleSchedule1` $(F_2, F_1, F_3, F_4)$, UAV $U_2$ (`j = 1`) goes out of service at
time $T_2 + T_1$. -/
theorem sampleSchedule1_uavOutOfServiceTime_1 (T : Fin 4 → ℝ) :
    uavOutOfServiceTime samplePassesThrough T sampleSchedule1 1 = T 1 + T 0 := by
  rw [uavOutOfServiceTime_def, Fin.sum_univ_four]
  have h0 : uavActiveAtFlow samplePassesThrough sampleSchedule1 0 1 := by decide
  have h1 : uavActiveAtFlow samplePassesThrough sampleSchedule1 1 1 := by decide
  have h2 : ¬ uavActiveAtFlow samplePassesThrough sampleSchedule1 2 1 := by decide
  have h3 : ¬ uavActiveAtFlow samplePassesThrough sampleSchedule1 3 1 := by decide
  simp only [h0, h1, h2, h3, ↓reduceIte, add_zero]
  ring

/-- Under `sampleSchedule1` $(F_2, F_1, F_3, F_4)$, UAV $U_3$ (`j = 2`) goes out of service at
time $T_2 + T_1 + T_3$. -/
theorem sampleSchedule1_uavOutOfServiceTime_2 (T : Fin 4 → ℝ) :
    uavOutOfServiceTime samplePassesThrough T sampleSchedule1 2 = T 1 + T 0 + T 2 := by
  rw [uavOutOfServiceTime_def, Fin.sum_univ_four]
  have h0 : uavActiveAtFlow samplePassesThrough sampleSchedule1 0 2 := by decide
  have h1 : uavActiveAtFlow samplePassesThrough sampleSchedule1 1 2 := by decide
  have h2 : uavActiveAtFlow samplePassesThrough sampleSchedule1 2 2 := by decide
  have h3 : ¬ uavActiveAtFlow samplePassesThrough sampleSchedule1 3 2 := by decide
  simp only [h0, h1, h2, h3, ↓reduceIte, add_zero]
  ring

/-- Under `sampleSchedule1` $(F_2, F_1, F_3, F_4)$, UAV $U_4$ (`j = 3`) goes out of service at
time $T_2 + T_1 + T_3 + T_4$. -/
theorem sampleSchedule1_uavOutOfServiceTime_3 (T : Fin 4 → ℝ) :
    uavOutOfServiceTime samplePassesThrough T sampleSchedule1 3 = T 1 + T 0 + T 2 + T 3 := by
  rw [uavOutOfServiceTime_def, Fin.sum_univ_four]
  have h0 : uavActiveAtFlow samplePassesThrough sampleSchedule1 0 3 := by decide
  have h1 : uavActiveAtFlow samplePassesThrough sampleSchedule1 1 3 := by decide
  have h2 : uavActiveAtFlow samplePassesThrough sampleSchedule1 2 3 := by decide
  have h3 : uavActiveAtFlow samplePassesThrough sampleSchedule1 3 3 := by decide
  simp only [h0, h1, h2, h3, ↓reduceIte]
  ring

/-- Under `sampleSchedule1` $(F_2, F_1, F_3, F_4)$, UAV $U_5$ (`j = 4`) goes out of service at
time $T_2 + T_1 + T_3 + T_4$. -/
theorem sampleSchedule1_uavOutOfServiceTime_4 (T : Fin 4 → ℝ) :
    uavOutOfServiceTime samplePassesThrough T sampleSchedule1 4 = T 1 + T 0 + T 2 + T 3 := by
  rw [uavOutOfServiceTime_def, Fin.sum_univ_four]
  have h0 : uavActiveAtFlow samplePassesThrough sampleSchedule1 0 4 := by decide
  have h1 : uavActiveAtFlow samplePassesThrough sampleSchedule1 1 4 := by decide
  have h2 : uavActiveAtFlow samplePassesThrough sampleSchedule1 2 4 := by decide
  have h3 : uavActiveAtFlow samplePassesThrough sampleSchedule1 3 4 := by decide
  simp only [h0, h1, h2, h3, ↓reduceIte]
  ring

/-- Under `sampleSchedule1` $(F_2, F_1, F_3, F_4)$, the symbolic hovering energy consumption for
general handover durations `T` and uniform UAV hovering power `p` is
$E_1 = (5 T_1 + 5 T_2 + 3 T_3 + 2 T_4) P$. -/
theorem sampleSchedule1_energy_symbolic (T : Fin 4 → ℝ) (p : ℝ) :
    scheduleHoveringEnergy samplePassesThrough T (fun _ ↦ p) sampleSchedule1 =
      (5 * T 0 + 5 * T 1 + 3 * T 2 + 2 * T 3) * p := by
  rw [scheduleHoveringEnergy_def, Fin.sum_univ_five,
    sampleSchedule1_uavOutOfServiceTime_0, sampleSchedule1_uavOutOfServiceTime_1,
    sampleSchedule1_uavOutOfServiceTime_2, sampleSchedule1_uavOutOfServiceTime_3,
    sampleSchedule1_uavOutOfServiceTime_4]
  ring

/-- Numerical evaluation of the hovering energy consumption of `sampleSchedule1` on the sample
network parameters: $E_1 = 50\,\mathrm{J}$. -/
@[simp]
theorem sampleSchedule1_energy_eq :
    scheduleHoveringEnergy samplePassesThrough sampleT sampleP sampleSchedule1 = 50 := by
  rw [sampleP_def, sampleSchedule1_energy_symbolic]
  simp only [sampleT_zero, sampleT_one, sampleT_two, sampleT_three]
  norm_num

/-- Second benchmark handover schedule $(F_3, F_2, F_4, F_1)$ on `Fin 4`. -/
@[expose] def sampleSchedule2 : Equiv.Perm (Fin 4) where
  toFun := ![2, 1, 3, 0]
  invFun := ![3, 1, 0, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Under `sampleSchedule2` $(F_3, F_2, F_4, F_1)$, the symbolic hovering energy consumption for
general handover durations `T` and uniform UAV hovering power `p` is
$E_2 = (3 T_1 + 5 T_2 + 5 T_3 + 5 T_4) P$. -/
theorem sampleSchedule2_energy_symbolic (T : Fin 4 → ℝ) (p : ℝ) :
    scheduleHoveringEnergy samplePassesThrough T (fun _ ↦ p) sampleSchedule2 =
      (3 * T 0 + 5 * T 1 + 5 * T 2 + 5 * T 3) * p := by
  rw [scheduleHoveringEnergy_const_power, Fin.sum_univ_four]
  have h0 : sampleActiveCount sampleSchedule2 0 = 3 := by decide
  have h1 : sampleActiveCount sampleSchedule2 1 = 5 := by decide
  have h2 : sampleActiveCount sampleSchedule2 2 = 5 := by decide
  have h3 : sampleActiveCount sampleSchedule2 3 = 5 := by decide
  dsimp only [sampleActiveCount] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]
  push_cast
  ring

/-- Numerical evaluation of the hovering energy consumption of `sampleSchedule2` on the sample
network parameters: $E_2 = 57\,\mathrm{J}$. -/
@[simp]
theorem sampleSchedule2_energy_eq :
    scheduleHoveringEnergy samplePassesThrough sampleT sampleP sampleSchedule2 = 57 := by
  rw [sampleP_def, sampleSchedule2_energy_symbolic]
  simp only [sampleT_zero, sampleT_one, sampleT_two, sampleT_three]
  norm_num

/-! ### Optimal Schedule, ILP Hierarchy, and Unique Longest Directed Path -/

/-- Optimal handover schedule $(F_4, F_1, F_3, F_2)$ on `Fin 4`. -/
@[expose] def sampleOptSchedule : Equiv.Perm (Fin 4) where
  toFun := ![3, 0, 2, 1]
  invFun := ![1, 3, 2, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Under `sampleOptSchedule` $(F_4, F_1, F_3, F_2)$, the symbolic hovering energy consumption for
general handover durations `T` and uniform UAV hovering power `p` is
$E^{\mathrm{opt}} = (4 T_1 + 2 T_2 + 3 T_3 + 5 T_4) P$. -/
theorem sampleOptSchedule_energy_symbolic (T : Fin 4 → ℝ) (p : ℝ) :
    scheduleHoveringEnergy samplePassesThrough T (fun _ ↦ p) sampleOptSchedule =
      (4 * T 0 + 2 * T 1 + 3 * T 2 + 5 * T 3) * p := by
  rw [scheduleHoveringEnergy_const_power, Fin.sum_univ_four]
  have h0 : sampleActiveCount sampleOptSchedule 0 = 4 := by decide
  have h1 : sampleActiveCount sampleOptSchedule 1 = 2 := by decide
  have h2 : sampleActiveCount sampleOptSchedule 2 = 3 := by decide
  have h3 : sampleActiveCount sampleOptSchedule 3 = 5 := by decide
  dsimp only [sampleActiveCount] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]
  push_cast
  ring

/-- Numerical evaluation of the hovering energy consumption of `sampleOptSchedule` on the sample
network parameters: $E^{\mathrm{opt}} = 46\,\mathrm{J}$. -/
@[simp]
theorem sampleOptSchedule_energy_eq :
    scheduleHoveringEnergy samplePassesThrough sampleT sampleP sampleOptSchedule = 46 := by
  rw [sampleP_def, sampleOptSchedule_energy_symbolic]
  simp only [sampleT_zero, sampleT_one, sampleT_two, sampleT_three]
  norm_num

/-- The combined flow-UAV linear hierarchy permutation on $\mathcal{K} = \mathrm{Fin}\,9$:
$F_4 \to U_5 \to F_1 \to U_2 \to F_3 \to U_3 \to F_2 \to U_4 \to U_1$
(indices `[3, 8, 0, 5, 2, 6, 1, 7, 4]`). -/
@[expose] def fig5HierarchyPerm : Equiv.Perm (Fin 9) where
  toFun := ![3, 8, 0, 5, 2, 6, 1, 7, 4]
  invFun := ![2, 6, 4, 0, 8, 3, 5, 7, 1]
  left_inv u := by fin_cases u <;> rfl
  right_inv u := by fin_cases u <;> rfl

/-- The optimal ILP indicator matrix on $\mathcal{K} = \mathrm{Fin}\,9$ induced by
`fig5HierarchyPerm`. -/
def fig5OptimalILP : Fin 9 → Fin 9 → ℝ :=
  ilpOfRel (n := 4) (m := 5) (strictOrderOfPerm fig5HierarchyPerm)

/-- Unfolding lemma for `fig5OptimalILP`. -/
theorem fig5OptimalILP_def :
    fig5OptimalILP = ilpOfRel (n := 4) (m := 5) (strictOrderOfPerm fig5HierarchyPerm) := by
  rfl

/-- The hierarchy relation `strictOrderOfPerm fig5HierarchyPerm` contains the sample network
dependency relation `dependencyRel samplePassesThrough`. -/
theorem dependencyRel_subset_fig5StrictOrder :
    dependencyRel samplePassesThrough ⊆ strictOrderOfPerm fig5HierarchyPerm := by
  have hDec :
      ∀ (i : Fin 4) (j : Fin 5),
        samplePassesThrough i j →
          (flowNode (m := 5) i, uavNode (n := 4) j) ∈ strictOrderOfPerm fig5HierarchyPerm := by
    decide
  rintro ⟨u, v⟩ ⟨i, j, rfl, rfl, hij⟩
  exact hDec i j hij

/-- The optimal hierarchy indicator matrix `fig5OptimalILP` is a feasible solution to the integer
linear program for the sample network. -/
theorem isFeasibleILP_fig5OptimalILP :
    IsFeasibleILP samplePassesThrough fig5OptimalILP :=
  isFeasibleILP_ilpOfRel
    (isStrictTotalOrderRel_strictOrderOfPerm fig5HierarchyPerm)
    dependencyRel_subset_fig5StrictOrder

/-- For every flow `i : Fin 4` and UAV `j : Fin 5`, the indicator `fig5OptimalILP` places
`flowNode i` before `uavNode j` if and only if UAV `j` is active at flow `i` under
`sampleOptSchedule`. -/
theorem fig5OptimalILP_flowNode_uavNode_iff (i : Fin 4) (j : Fin 5) :
    (flowNode (m := 5) i, uavNode (n := 4) j) ∈ strictOrderOfPerm fig5HierarchyPerm ↔
      uavActiveAtFlow samplePassesThrough sampleOptSchedule i j := by
  revert i j
  decide

/-- The ILP objective value of `fig5OptimalILP` on the sample network parameters equals
$46\,\mathrm{J}$. -/
@[simp]
theorem ilpObjective_fig5OptimalILP :
    ilpObjective sampleT sampleP fig5OptimalILP = 46 := by
  have hEq :
      ilpObjective sampleT sampleP fig5OptimalILP =
        scheduleHoveringEnergy samplePassesThrough sampleT sampleP sampleOptSchedule := by
    rw [ilpObjective_def, scheduleHoveringEnergy_eq_sum_flows]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hiff := fig5OptimalILP_flowNode_uavNode_iff i j
    rw [fig5OptimalILP_def, ilpOfRel_apply]
    split_ifs with h₁ h₂ h₂
    · ring
    · exact absurd (hiff.mp h₁) h₂
    · exact absurd (hiff.mpr h₂) h₁
    · ring
  rw [hEq, sampleOptSchedule_energy_eq]

/-- The binary relation induced by `fig5OptimalILP` coincides with
`strictOrderOfPerm fig5HierarchyPerm`, and every directed walk of maximum length $8$ in its
digraph has vertex sequence `List.ofFn fig5HierarchyPerm`, starting at $F_4$ (`flowNode 3`) and
ending at $U_1$ (`uavNode 0`). -/
theorem fig5OptimalILP_longest_path :
    relOfILP (n := 4) (m := 5) fig5OptimalILP = strictOrderOfPerm fig5HierarchyPerm ∧
      ∀ {s t : Fin 9}
        (p : TauCeti.ArrowWalk
          (relDigraph (relOfILP (n := 4) (m := 5) fig5OptimalILP)).AdjHom s t),
        p.length = 8 →
          p.vertices = List.ofFn fig5HierarchyPerm ∧
            s = flowNode (m := 5) 3 ∧ t = uavNode (n := 4) (m := 5) 0 := by
  have hRel : relOfILP (n := 4) (m := 5) fig5OptimalILP = strictOrderOfPerm fig5HierarchyPerm := by
    rw [fig5OptimalILP_def]
    exact relOfILP_ilpOfRel (n := 4) (m := 5) (strictOrderOfPerm fig5HierarchyPerm)
      (isStrictTotalOrderRel_strictOrderOfPerm fig5HierarchyPerm).irrefl
  refine ⟨hRel, fun {s t} p hlen ↦ ?_⟩
  obtain ⟨hverts, hs, ht⟩ :=
    longest_arrowWalk_vertices_eq hRel p (by omega : p.length + 1 = 9)
  refine ⟨hverts, ?_, ?_⟩
  · simpa [fig5HierarchyPerm, flowNode_def] using hs
  · simpa [fig5HierarchyPerm, uavNode_def] using ht

/-- Integer hovering energy lower bound over all $4! = 24$ flow handover permutations on the sample
network. -/
private theorem sampleNetwork_nat_energy_ge_46 (σ : Equiv.Perm (Fin 4)) :
    46 ≤
      4 * sampleActiveCount σ 0 + 3 * sampleActiveCount σ 1 +
        3 * sampleActiveCount σ 2 + 3 * sampleActiveCount σ 3 := by
  revert σ
  decide

/-- Global minimality of `sampleOptSchedule` $(F_4, F_1, F_3, F_2)$ over all $24$ flow handover
schedules on the sample network. -/
theorem sampleOptSchedule_is_minimal (σ : Equiv.Perm (Fin 4)) :
    scheduleHoveringEnergy samplePassesThrough sampleT sampleP sampleOptSchedule ≤
      scheduleHoveringEnergy samplePassesThrough sampleT sampleP σ := by
  rw [sampleOptSchedule_energy_eq, sampleP_def, scheduleHoveringEnergy_const_power,
    Fin.sum_univ_four]
  have hNat : (46 : ℝ) ≤
      ((4 * sampleActiveCount σ 0 + 3 * sampleActiveCount σ 1 +
        3 * sampleActiveCount σ 2 + 3 * sampleActiveCount σ 3 : ℕ) : ℝ) := by
    exact_mod_cast sampleNetwork_nat_energy_ge_46 σ
  dsimp only [sampleActiveCount] at hNat
  push_cast at hNat
  simp only [sampleT_zero, sampleT_one, sampleT_two, sampleT_three]
  linarith

/-- Optimality of `sampleOptSchedule` under `IsOptimalSchedule`. -/
theorem sampleOptSchedule_isOptimal :
    IsOptimalSchedule samplePassesThrough sampleT sampleP sampleOptSchedule :=
  (isOptimalSchedule_iff samplePassesThrough sampleT sampleP sampleOptSchedule).mpr
    sampleOptSchedule_is_minimal

/-- Global minimality of `fig5OptimalILP` ($E^{\mathrm{opt}} = 46\,\mathrm{J}$) over all
feasible ILP solutions on the sample network. -/
theorem fig5OptimalILP_is_minimal {x : Fin 9 → Fin 9 → ℝ}
    (hx : IsFeasibleILP samplePassesThrough x) :
    ilpObjective sampleT sampleP fig5OptimalILP ≤ ilpObjective sampleT sampleP x := by
  obtain ⟨σ, hσ⟩ := exists_schedule_le_ilpObjective samplePassesThrough hx
    sampleT_nonneg sampleP_nonneg
  rw [ilpObjective_fig5OptimalILP, ← sampleOptSchedule_energy_eq]
  exact le_trans (sampleOptSchedule_is_minimal σ) hσ

/-- Optimality of `fig5OptimalILP` under `IsOptimalILP`. -/
theorem fig5OptimalILP_isOptimal :
    IsOptimalILP samplePassesThrough sampleT sampleP fig5OptimalILP :=
  (isOptimalILP_iff samplePassesThrough sampleT sampleP fig5OptimalILP).mpr
    ⟨isFeasibleILP_fig5OptimalILP, fun _ hy ↦ fig5OptimalILP_is_minimal hy⟩

/-! ### Heuristic Score Evaluation, Tie-Breaking Invariance, and Executable Verification -/

/-- Outgoing UAV set $\Delta_1 = \{U_1, U_2, U_3\}$ for flow $F_1$ (`i = 0`). -/
theorem sample_flowUAVs_0 : flowUAVs samplePassesThrough 0 = {0, 1, 2} := by
  decide

/-- Outgoing UAV set $\Delta_2 = \{U_1, U_4\}$ for flow $F_2$ (`i = 1`). -/
theorem sample_flowUAVs_1 : flowUAVs samplePassesThrough 1 = {0, 3} := by
  decide

/-- Outgoing UAV set $\Delta_3 = \{U_3, U_4\}$ for flow $F_3$ (`i = 2`). -/
theorem sample_flowUAVs_2 : flowUAVs samplePassesThrough 2 = {2, 3} := by
  decide

/-- Outgoing UAV set $\Delta_4 = \{U_4, U_5\}$ for flow $F_4$ (`i = 3`). -/
theorem sample_flowUAVs_3 : flowUAVs samplePassesThrough 3 = {3, 4} := by
  decide

/-- Incident flow set $\Lambda_1 = \{F_1, F_2\}$ for UAV $U_1$ (`j = 0`). -/
theorem sample_uavFlows_0 : uavFlows samplePassesThrough 0 = {0, 1} := by
  decide

/-- Incident flow set $\Lambda_2 = \{F_1\}$ for UAV $U_2$ (`j = 1`). -/
theorem sample_uavFlows_1 : uavFlows samplePassesThrough 1 = {0} := by
  decide

/-- Incident flow set $\Lambda_3 = \{F_1, F_3\}$ for UAV $U_3$ (`j = 2`). -/
theorem sample_uavFlows_2 : uavFlows samplePassesThrough 2 = {0, 2} := by
  decide

/-- Incident flow set $\Lambda_4 = \{F_2, F_3, F_4\}$ for UAV $U_4$ (`j = 3`). -/
theorem sample_uavFlows_3 : uavFlows samplePassesThrough 3 = {1, 2, 3} := by
  decide

/-- Incident flow set $\Lambda_5 = \{F_4\}$ for UAV $U_5$ (`j = 4`). -/
theorem sample_uavFlows_4 : uavFlows samplePassesThrough 4 = {3} := by
  decide

/-- Step 1 operation count $\sum_{j=1}^5 |\Lambda_j| = 9$ on the sample network. -/
@[simp]
theorem sample_alg1Step1Ops_eq : alg1Step1Ops samplePassesThrough = 9 := by
  decide

/-- Step 2 operation count $\sum_{i=1}^4 |\Delta_i| = 9$ on the sample network. -/
@[simp]
theorem sample_alg1Step2Ops_eq : alg1Step2Ops samplePassesThrough = 9 := by
  decide

/-- Intrinsic replacement time $H_1 = T_1 + T_2 = 0.07\,\mathrm{s}$ of UAV $U_1$ (`j = 0`). -/
@[simp]
theorem sample_uavReplacementTime_0 :
    uavReplacementTime samplePassesThrough sampleT 0 = 0.07 := by
  rw [uavReplacementTime_def, sample_uavFlows_0]
  simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), sampleT_zero, sampleT_one]
  norm_num

/-- Intrinsic replacement time $H_2 = T_1 = 0.04\,\mathrm{s}$ of UAV $U_2$ (`j = 1`). -/
@[simp]
theorem sample_uavReplacementTime_1 :
    uavReplacementTime samplePassesThrough sampleT 1 = 0.04 := by
  rw [uavReplacementTime_def, sample_uavFlows_1]
  simp only [Finset.sum_singleton, sampleT_zero]

/-- Intrinsic replacement time $H_3 = T_1 + T_3 = 0.07\,\mathrm{s}$ of UAV $U_3$ (`j = 2`). -/
@[simp]
theorem sample_uavReplacementTime_2 :
    uavReplacementTime samplePassesThrough sampleT 2 = 0.07 := by
  rw [uavReplacementTime_def, sample_uavFlows_2]
  simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2), sampleT_zero, sampleT_two]
  norm_num

/-- Intrinsic replacement time $H_4 = T_2 + T_3 + T_4 = 0.09\,\mathrm{s}$ of UAV $U_4$
(`j = 3`). -/
@[simp]
theorem sample_uavReplacementTime_3 :
    uavReplacementTime samplePassesThrough sampleT 3 = 0.09 := by
  rw [uavReplacementTime_def, sample_uavFlows_3]
  have h1 : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
  have h2 : (2 : Fin 4) ≠ 3 := by decide
  rw [Finset.sum_insert h1, Finset.sum_pair h2]
  simp only [sampleT_one, sampleT_two, sampleT_three]
  norm_num

/-- Intrinsic replacement time $H_5 = T_4 = 0.03\,\mathrm{s}$ of UAV $U_5$ (`j = 4`). -/
@[simp]
theorem sample_uavReplacementTime_4 :
    uavReplacementTime samplePassesThrough sampleT 4 = 0.03 := by
  rw [uavReplacementTime_def, sample_uavFlows_4]
  simp only [Finset.sum_singleton, sampleT_three]

/-- Heuristic priority score $S_1 = 37500/7\,\mathrm{J/s^2}$ of flow $F_1$ (`i = 0`). -/
@[simp]
theorem sample_flowScore_0 :
    flowScore samplePassesThrough sampleT sampleP 0 = 37500 / 7 := by
  rw [flowScore_def, sample_flowUAVs_0]
  have h0 : (0 : Fin 5) ∉ ({1, 2} : Finset (Fin 5)) := by decide
  have h1 : (1 : Fin 5) ≠ 2 := by decide
  rw [Finset.sum_insert h0, Finset.sum_pair h1]
  simp only [sampleP_apply, sample_uavReplacementTime_0, sample_uavReplacementTime_1,
    sample_uavReplacementTime_2]
  norm_num

/-- Heuristic priority score $S_2 = 160000/63\,\mathrm{J/s^2}$ of flow $F_2$ (`i = 1`). -/
@[simp]
theorem sample_flowScore_1 :
    flowScore samplePassesThrough sampleT sampleP 1 = 160000 / 63 := by
  rw [flowScore_def, sample_flowUAVs_1]
  rw [Finset.sum_pair (by decide : (0 : Fin 5) ≠ 3)]
  simp only [sampleP_apply, sample_uavReplacementTime_0, sample_uavReplacementTime_3]
  norm_num

/-- Heuristic priority score $S_3 = 160000/63\,\mathrm{J/s^2}$ of flow $F_3$ (`i = 2`). -/
@[simp]
theorem sample_flowScore_2 :
    flowScore samplePassesThrough sampleT sampleP 2 = 160000 / 63 := by
  rw [flowScore_def, sample_flowUAVs_2]
  rw [Finset.sum_pair (by decide : (2 : Fin 5) ≠ 3)]
  simp only [sampleP_apply, sample_uavReplacementTime_2, sample_uavReplacementTime_3]
  norm_num

/-- Heuristic priority score $S_4 = 40000/9\,\mathrm{J/s^2}$ of flow $F_4$ (`i = 3`). -/
@[simp]
theorem sample_flowScore_3 :
    flowScore samplePassesThrough sampleT sampleP 3 = 40000 / 9 := by
  rw [flowScore_def, sample_flowUAVs_3]
  rw [Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4)]
  simp only [sampleP_apply, sample_uavReplacementTime_3, sample_uavReplacementTime_4]
  norm_num

/-- Exact ordering of the four flow priority scores on the sample network:
$S_2 = S_3 < S_4 < S_1$. -/
theorem sample_flowScore_order :
    flowScore samplePassesThrough sampleT sampleP 1 =
        flowScore samplePassesThrough sampleT sampleP 2 ∧
      flowScore samplePassesThrough sampleT sampleP 2 <
        flowScore samplePassesThrough sampleT sampleP 3 ∧
      flowScore samplePassesThrough sampleT sampleP 3 <
        flowScore samplePassesThrough sampleT sampleP 0 := by
  simp only [sample_flowScore_0, sample_flowScore_1, sample_flowScore_2, sample_flowScore_3]
  norm_num

/-- Descending-score heuristic handover schedule $(F_1, F_4, F_3, F_2)$ on `Fin 4`, swapping
positions $1$ and $3$. -/
@[expose] def sampleAlg1Schedule : Equiv.Perm (Fin 4) :=
  Equiv.swap 1 3

/-- The schedule `sampleAlg1Schedule` $(F_1, F_4, F_3, F_2)$ satisfies the descending-score
heuristic condition `IsAlgorithm1Schedule` on the sample network. -/
theorem isAlgorithm1Schedule_sampleAlg1Schedule :
    IsAlgorithm1Schedule samplePassesThrough sampleT sampleP sampleAlg1Schedule := by
  rw [isAlgorithm1Schedule_iff]
  have hs : ∀ k : Fin 4,
      flowScore samplePassesThrough sampleT sampleP (sampleAlg1Schedule k) =
        ![37500 / 7, 40000 / 9, 160000 / 63, 160000 / 63] k := by
    intro k
    fin_cases k
    · change flowScore samplePassesThrough sampleT sampleP (sampleAlg1Schedule 0) = 37500 / 7
      rw [(by decide : sampleAlg1Schedule 0 = 0), sample_flowScore_0]
    · change flowScore samplePassesThrough sampleT sampleP (sampleAlg1Schedule 1) = 40000 / 9
      rw [(by decide : sampleAlg1Schedule 1 = 3), sample_flowScore_3]
    · change flowScore samplePassesThrough sampleT sampleP (sampleAlg1Schedule 2) = 160000 / 63
      rw [(by decide : sampleAlg1Schedule 2 = 2), sample_flowScore_2]
    · change flowScore samplePassesThrough sampleT sampleP (sampleAlg1Schedule 3) = 160000 / 63
      rw [(by decide : sampleAlg1Schedule 3 = 1), sample_flowScore_1]
  intro k₁ k₂ hle
  rw [hs k₁, hs k₂]
  fin_cases k₁ <;> fin_cases k₂ <;> first | (exfalso; revert hle; decide) | norm_num

/-- Every descending-score heuristic schedule on the sample network uniquely places $F_1$ (`0`)
first and $F_4$ (`3`) second. -/
theorem sample_isAlgorithm1Schedule_first_two {σ : Equiv.Perm (Fin 4)}
    (hσ : IsAlgorithm1Schedule samplePassesThrough sampleT sampleP σ) :
    σ 0 = 0 ∧ σ 1 = 3 := by
  have hlt03 : flowScore samplePassesThrough sampleT sampleP 3 <
      flowScore samplePassesThrough sampleT sampleP 0 := sample_flowScore_order.2.2
  have hlt02 : flowScore samplePassesThrough sampleT sampleP 2 <
      flowScore samplePassesThrough sampleT sampleP 0 :=
    lt_trans sample_flowScore_order.2.1 hlt03
  have hlt01 : flowScore samplePassesThrough sampleT sampleP 1 <
      flowScore samplePassesThrough sampleT sampleP 0 := by
    rw [sample_flowScore_order.1]
    exact hlt02
  have hlt32 : flowScore samplePassesThrough sampleT sampleP 2 <
      flowScore samplePassesThrough sampleT sampleP 3 := sample_flowScore_order.2.1
  have hlt31 : flowScore samplePassesThrough sampleT sampleP 1 <
      flowScore samplePassesThrough sampleT sampleP 3 := by
    rw [sample_flowScore_order.1]
    exact hlt32
  have h01 := hσ.step_lt_of_score_lt hlt01
  have h02 := hσ.step_lt_of_score_lt hlt02
  have h03 := hσ.step_lt_of_score_lt hlt03
  have h31 := hσ.step_lt_of_score_lt hlt31
  have h32 := hσ.step_lt_of_score_lt hlt32
  have hsymm0 : σ.symm 0 = 0 := by
    have hval : (σ.symm 0).val = 0 := by
      have hne1 : σ.symm 0 < σ.symm 1 := h01
      have hne2 : σ.symm 0 < σ.symm 2 := h02
      have hne3 : σ.symm 0 < σ.symm 3 := h03
      have hne12 : σ.symm 1 ≠ σ.symm 2 := σ.symm.injective.ne (by decide)
      have hne13 : σ.symm 1 ≠ σ.symm 3 := σ.symm.injective.ne (by decide)
      have hne23 : σ.symm 2 ≠ σ.symm 3 := σ.symm.injective.ne (by decide)
      omega
    exact Fin.ext hval
  have hsymm3 : σ.symm 3 = 1 := by
    have hval : (σ.symm 3).val = 1 := by
      have hne12 : σ.symm 1 ≠ σ.symm 2 := σ.symm.injective.ne (by decide)
      omega
    exact Fin.ext hval
  exact ⟨by simpa using congrArg σ hsymm0.symm, by simpa using congrArg σ hsymm3.symm⟩

/-- Under `sampleAlg1Schedule` $(F_1, F_4, F_3, F_2)$, the symbolic hovering energy consumption for
general handover durations `T` and uniform UAV hovering power `p` is
$E^{\mathrm{Alg1}} = (5 T_1 + 2 T_2 + 3 T_3 + 4 T_4) P$. -/
theorem sampleAlg1Schedule_energy_symbolic (T : Fin 4 → ℝ) (p : ℝ) :
    scheduleHoveringEnergy samplePassesThrough T (fun _ ↦ p) sampleAlg1Schedule =
      (5 * T 0 + 2 * T 1 + 3 * T 2 + 4 * T 3) * p := by
  rw [scheduleHoveringEnergy_const_power, Fin.sum_univ_four]
  have h0 : sampleActiveCount sampleAlg1Schedule 0 = 5 := by decide
  have h1 : sampleActiveCount sampleAlg1Schedule 1 = 2 := by decide
  have h2 : sampleActiveCount sampleAlg1Schedule 2 = 3 := by decide
  have h3 : sampleActiveCount sampleAlg1Schedule 3 = 4 := by decide
  dsimp only [sampleActiveCount] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]
  push_cast
  ring

/-- Numerical evaluation of the hovering energy consumption of `sampleAlg1Schedule` on the sample
network parameters: $E^{\mathrm{Alg1}} = 47\,\mathrm{J}$. -/
@[simp]
theorem sampleAlg1Schedule_energy_eq :
    scheduleHoveringEnergy samplePassesThrough sampleT sampleP sampleAlg1Schedule = 47 := by
  rw [sampleP_def, sampleAlg1Schedule_energy_symbolic]
  simp only [sampleT_zero, sampleT_one, sampleT_two, sampleT_three]
  norm_num

/-- Alternative tie-breaking descending-score schedule $(F_1, F_4, F_2, F_3)$ on `Fin 4`. -/
private def sampleAlg1ScheduleAlt : Equiv.Perm (Fin 4) where
  toFun := ![0, 3, 1, 2]
  invFun := ![0, 2, 3, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Numerical evaluation of the alternative tie-breaking heuristic schedule $(F_1, F_4, F_2, F_3)$
also yields $47\,\mathrm{J}$. -/
private theorem sampleAlg1ScheduleAlt_energy_eq :
    scheduleHoveringEnergy samplePassesThrough sampleT sampleP sampleAlg1ScheduleAlt = 47 := by
  rw [sampleP_def, scheduleHoveringEnergy_const_power, Fin.sum_univ_four]
  have h0 : sampleActiveCount sampleAlg1ScheduleAlt 0 = 5 := by decide
  have h1 : sampleActiveCount sampleAlg1ScheduleAlt 1 = 3 := by decide
  have h2 : sampleActiveCount sampleAlg1ScheduleAlt 2 = 2 := by decide
  have h3 : sampleActiveCount sampleAlg1ScheduleAlt 3 = 4 := by decide
  dsimp only [sampleActiveCount] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]
  simp only [sampleT_zero, sampleT_one, sampleT_two, sampleT_three]
  norm_num

/-- Tie-breaking invariance on the sample network: every flow handover schedule satisfying
`IsAlgorithm1Schedule` achieves the exact same hovering energy consumption of $47\,\mathrm{J}$. -/
theorem sample_isAlgorithm1Schedule_energy_eq {σ : Equiv.Perm (Fin 4)}
    (hσ : IsAlgorithm1Schedule samplePassesThrough sampleT sampleP σ) :
    scheduleHoveringEnergy samplePassesThrough sampleT sampleP σ = 47 := by
  obtain ⟨h0, h1⟩ := sample_isAlgorithm1Schedule_first_two hσ
  have hcases : σ = sampleAlg1Schedule ∨ σ = sampleAlg1ScheduleAlt := by
    have h2_ne_0 : σ 2 ≠ 0 := fun h ↦
      (by decide : (2 : Fin 4) ≠ 0) (σ.injective (h.trans h0.symm))
    have h2_ne_3 : σ 2 ≠ 3 := fun h ↦
      (by decide : (2 : Fin 4) ≠ 1) (σ.injective (h.trans h1.symm))
    have h3_ne_0 : σ 3 ≠ 0 := fun h ↦
      (by decide : (3 : Fin 4) ≠ 0) (σ.injective (h.trans h0.symm))
    have h3_ne_3 : σ 3 ≠ 3 := fun h ↦
      (by decide : (3 : Fin 4) ≠ 1) (σ.injective (h.trans h1.symm))
    have h2_ne_3' : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
    have h2_val : σ 2 = 2 ∨ σ 2 = 1 := by
      have : (σ 2).val < 4 := (σ 2).isLt
      have hne0 : (σ 2).val ≠ 0 := fun h ↦ h2_ne_0 (Fin.ext h)
      have hne3 : (σ 2).val ≠ 3 := fun h ↦ h2_ne_3 (Fin.ext h)
      rcases (by omega : (σ 2).val = 2 ∨ (σ 2).val = 1) with hv | hv
      · exact Or.inl (Fin.ext hv)
      · exact Or.inr (Fin.ext hv)
    rcases h2_val with h2 | h2
    · left
      have h3 : σ 3 = 1 := by
        have : (σ 3).val < 4 := (σ 3).isLt
        have hne0 : (σ 3).val ≠ 0 := fun h ↦ h3_ne_0 (Fin.ext h)
        have hne3 : (σ 3).val ≠ 3 := fun h ↦ h3_ne_3 (Fin.ext h)
        have hne2 : (σ 3).val ≠ 2 := fun h ↦ h2_ne_3' (h2.trans (Fin.ext h).symm)
        exact Fin.ext (by omega)
      apply Equiv.ext
      intro k
      fin_cases k
      · exact h0.trans (by decide)
      · exact h1.trans (by decide)
      · exact h2.trans (by decide)
      · exact h3.trans (by decide)
    · right
      have h3 : σ 3 = 2 := by
        have : (σ 3).val < 4 := (σ 3).isLt
        have hne0 : (σ 3).val ≠ 0 := fun h ↦ h3_ne_0 (Fin.ext h)
        have hne3 : (σ 3).val ≠ 3 := fun h ↦ h3_ne_3 (Fin.ext h)
        have hne1 : (σ 3).val ≠ 1 := fun h ↦ h2_ne_3' (h2.trans (Fin.ext h).symm)
        exact Fin.ext (by omega)
      apply Equiv.ext
      intro k
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  rcases hcases with rfl | rfl
  · exact sampleAlg1Schedule_energy_eq
  · exact sampleAlg1ScheduleAlt_energy_eq

/-- Executable descending-score heuristic verification: running `alg1ExecSchedule` on the sample
network produces a handover schedule with hovering energy consumption $47\,\mathrm{J}$. -/
theorem sample_alg1ExecSchedule_energy_eq :
    scheduleHoveringEnergy samplePassesThrough sampleT sampleP
      (alg1ExecSchedule samplePassesThrough sampleT sampleP) = 47 :=
  sample_isAlgorithm1Schedule_energy_eq
    (isAlgorithm1Schedule_alg1ExecSchedule samplePassesThrough sampleT sampleP)

/-- Complete hovering energy comparison on the sample network:
$E^{\mathrm{opt}} = 46 < E^{\mathrm{Alg1}} = 47 = E^{\mathrm{opt}} + 1 < E_1 = 50 < E_2 = 57$. -/
theorem sample_energy_comparison :
    scheduleHoveringEnergy samplePassesThrough sampleT sampleP sampleOptSchedule <
        scheduleHoveringEnergy samplePassesThrough sampleT sampleP sampleAlg1Schedule ∧
      scheduleHoveringEnergy samplePassesThrough sampleT sampleP sampleAlg1Schedule =
        scheduleHoveringEnergy samplePassesThrough sampleT sampleP sampleOptSchedule + 1 ∧
      scheduleHoveringEnergy samplePassesThrough sampleT sampleP sampleAlg1Schedule <
        scheduleHoveringEnergy samplePassesThrough sampleT sampleP sampleSchedule1 ∧
      scheduleHoveringEnergy samplePassesThrough sampleT sampleP sampleSchedule1 <
        scheduleHoveringEnergy samplePassesThrough sampleT sampleP sampleSchedule2 := by
  simp only [sampleOptSchedule_energy_eq, sampleAlg1Schedule_energy_eq, sampleSchedule1_energy_eq,
    sampleSchedule2_energy_eq]
  norm_num

/-! ### Part 2: Physical Channel, Hovering Power, and MCMC Confidence Interval Models -/

/-- Free-space line-of-sight air-to-air path loss in decibels between two UAVs separated by
distance `d` at carrier frequency `fc` and speed of light `c`:
$\Gamma_{u,v} = 20 \log_{10}\left(\frac{4\pi f_c d_{u,v}}{c}\right)$. -/
noncomputable def losPathLoss (fc c d : ℝ) : ℝ :=
  20 * Real.logb 10 (4 * Real.pi * fc * d / c)

/-- Unfolding lemma for `losPathLoss`. -/
theorem losPathLoss_def (fc c d : ℝ) :
    losPathLoss fc c d = 20 * Real.logb 10 (4 * Real.pi * fc * d / c) := by
  rfl

/-- Line-of-sight path loss is strictly increasing in the inter-UAV distance `d > 0` for positive
carrier frequency `fc` and light speed `c`. -/
theorem losPathLoss_strictMono_dist {fc c d₁ d₂ : ℝ} (hfc : 0 < fc) (hc : 0 < c)
    (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    losPathLoss fc c d₁ < losPathLoss fc c d₂ := by
  rw [losPathLoss_def, losPathLoss_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have harg₁ : 0 < 4 * Real.pi * fc * d₁ / c := by positivity
  have harg_lt : 4 * Real.pi * fc * d₁ / c < 4 * Real.pi * fc * d₂ / c := by
    apply div_lt_div_of_pos_right _ hc
    exact mul_lt_mul_of_pos_left hd (by positivity)
  have hlog : Real.logb 10 (4 * Real.pi * fc * d₁ / c) <
      Real.logb 10 (4 * Real.pi * fc * d₂ / c) :=
    Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) harg₁ harg_lt
  linarith

/-- Line-of-sight path loss is monotonically nondecreasing in the inter-UAV distance `d > 0`. -/
theorem losPathLoss_mono_dist {fc c d₁ d₂ : ℝ} (hfc : 0 < fc) (hc : 0 < c)
    (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) :
    losPathLoss fc c d₁ ≤ losPathLoss fc c d₂ := by
  rcases eq_or_lt_of_le hd with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (losPathLoss_strictMono_dist hfc hc hd₁ hlt)

/-- Air-to-air signal-to-noise ratio (SNR) in decibels between two UAVs with transmit power `p`,
noise variance `N0`, carrier frequency `fc`, light speed `c`, and separation distance `d`:
$\gamma_{u,v} = 10 \log_{10}(p) - \Gamma_{u,v} - 10 \log_{10}(N_0)$. -/
noncomputable def uavSNR (p N0 fc c d : ℝ) : ℝ :=
  10 * Real.logb 10 p - losPathLoss fc c d - 10 * Real.logb 10 N0

/-- Unfolding lemma for `uavSNR`. -/
theorem uavSNR_def (p N0 fc c d : ℝ) :
    uavSNR p N0 fc c d = 10 * Real.logb 10 p - losPathLoss fc c d - 10 * Real.logb 10 N0 := by
  rfl

/-- Two UAVs establish a successful communication link when their SNR meets or exceeds the minimum
threshold `γ0`: $\gamma_{u,v} \ge \gamma_0$. -/
def hasSuccessfulLink (p N0 fc c d γ0 : ℝ) : Prop :=
  γ0 ≤ uavSNR p N0 fc c d

/-- Characterization of `hasSuccessfulLink` via the SNR threshold inequality. -/
@[simp, grind =]
theorem hasSuccessfulLink_iff (p N0 fc c d γ0 : ℝ) :
    hasSuccessfulLink p N0 fc c d γ0 ↔ γ0 ≤ uavSNR p N0 fc c d :=
  Iff.rfl

/-- Air-to-air SNR is strictly decreasing in the inter-UAV distance `d > 0`. -/
theorem uavSNR_strictAnti_dist {p N0 fc c d₁ d₂ : ℝ} (hfc : 0 < fc) (hc : 0 < c)
    (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    uavSNR p N0 fc c d₂ < uavSNR p N0 fc c d₁ := by
  rw [uavSNR_def, uavSNR_def]
  have hpl := losPathLoss_strictMono_dist hfc hc hd₁ hd
  linarith

/-- Air-to-air SNR is monotonically nonincreasing in the inter-UAV distance `d > 0`. -/
theorem uavSNR_anti_dist {p N0 fc c d₁ d₂ : ℝ} (hfc : 0 < fc) (hc : 0 < c)
    (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) :
    uavSNR p N0 fc c d₂ ≤ uavSNR p N0 fc c d₁ := by
  rw [uavSNR_def, uavSNR_def]
  have hpl := losPathLoss_mono_dist hfc hc hd₁ hd
  linarith

/-- Air-to-air SNR is strictly increasing in the transmit power `p > 0`. -/
theorem uavSNR_strictMono_power {p₁ p₂ N0 fc c d : ℝ} (hp₁ : 0 < p₁) (hp : p₁ < p₂) :
    uavSNR p₁ N0 fc c d < uavSNR p₂ N0 fc c d := by
  rw [uavSNR_def, uavSNR_def]
  have hlog : Real.logb 10 p₁ < Real.logb 10 p₂ :=
    Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) hp₁ hp
  linarith

/-- Bringing two UAVs closer together (`0 < d₁ ≤ d₂`) preserves a successful communication link. -/
theorem hasSuccessfulLink_of_dist_le {p N0 fc c d₁ d₂ γ0 : ℝ} (hfc : 0 < fc) (hc : 0 < c)
    (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) (hlink : hasSuccessfulLink p N0 fc c d₂ γ0) :
    hasSuccessfulLink p N0 fc c d₁ γ0 := by
  rw [hasSuccessfulLink_iff] at hlink ⊢
  exact le_trans hlink (uavSNR_anti_dist hfc hc hd₁ hd)

/-- Rotorcraft hovering power (in watts) of a UAV of mass `M`, gravitational acceleration `g`,
propeller radius `rp`, propeller count `np`, and air density `ρ`:
$P_j = \sqrt{\frac{(M_j g)^3}{2\pi r_p^2 n_p \rho}}$. -/
noncomputable def uavHoveringPower (M g rp : ℝ) (np : ℕ) (ρ : ℝ) : ℝ :=
  Real.sqrt ((M * g) ^ 3 / (2 * Real.pi * rp ^ 2 * (np : ℝ) * ρ))

/-- Unfolding lemma for `uavHoveringPower`. -/
theorem uavHoveringPower_def (M g rp : ℝ) (np : ℕ) (ρ : ℝ) :
    uavHoveringPower M g rp np ρ =
      Real.sqrt ((M * g) ^ 3 / (2 * Real.pi * rp ^ 2 * (np : ℝ) * ρ)) := by
  rfl

/-- A zero-mass UAV requires zero hovering power. -/
@[simp, grind =]
theorem uavHoveringPower_zero_mass (g rp : ℝ) (np : ℕ) (ρ : ℝ) :
    uavHoveringPower 0 g rp np ρ = 0 := by
  rw [uavHoveringPower_def]
  simp

/-- Hovering power is always nonnegative. -/
theorem uavHoveringPower_nonneg (M g rp : ℝ) (np : ℕ) (ρ : ℝ) :
    0 ≤ uavHoveringPower M g rp np ρ := by
  rw [uavHoveringPower_def]
  exact Real.sqrt_nonneg _

/-- Hovering power is strictly positive whenever mass, gravity, propeller radius, propeller count,
and air density are all strictly positive. -/
theorem uavHoveringPower_pos {M g rp : ℝ} {np : ℕ} {ρ : ℝ}
    (hM : 0 < M) (hg : 0 < g) (hrp : 0 < rp) (hnp : 0 < np) (hρ : 0 < ρ) :
    0 < uavHoveringPower M g rp np ρ := by
  rw [uavHoveringPower_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnpR : (0 : ℝ) < (np : ℝ) := Nat.cast_pos.mpr hnp
  exact Real.sqrt_pos.mpr (by positivity)

/-- Hovering power is strictly increasing in UAV mass `0 ≤ M₁ < M₂` for positive physical
parameters. -/
theorem uavHoveringPower_strictMono_mass {M₁ M₂ g rp : ℝ} {np : ℕ} {ρ : ℝ}
    (hg : 0 < g) (hrp : 0 < rp) (hnp : 0 < np) (hρ : 0 < ρ)
    (hM₁ : 0 ≤ M₁) (hM : M₁ < M₂) :
    uavHoveringPower M₁ g rp np ρ < uavHoveringPower M₂ g rp np ρ := by
  rw [uavHoveringPower_def, uavHoveringPower_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnpR : (0 : ℝ) < (np : ℝ) := Nat.cast_pos.mpr hnp
  have hden : 0 < 2 * Real.pi * rp ^ 2 * (np : ℝ) * ρ := by positivity
  have hnum_nonneg : 0 ≤ (M₁ * g) ^ 3 := by positivity
  have hnum_lt : (M₁ * g) ^ 3 < (M₂ * g) ^ 3 := by
    have hmul : M₁ * g < M₂ * g := mul_lt_mul_of_pos_right hM hg
    exact pow_lt_pow_left₀ hmul (by positivity) (by decide)
  exact Real.sqrt_lt_sqrt (div_nonneg hnum_nonneg (le_of_lt hden))
    (div_lt_div_of_pos_right hnum_lt hden)

/-- Hovering power is monotonically nondecreasing in UAV mass `0 ≤ M₁ ≤ M₂`. -/
theorem uavHoveringPower_mono_mass {M₁ M₂ g rp : ℝ} {np : ℕ} {ρ : ℝ}
    (hg : 0 < g) (hrp : 0 < rp) (hnp : 0 < np) (hρ : 0 < ρ)
    (hM₁ : 0 ≤ M₁) (hM : M₁ ≤ M₂) :
    uavHoveringPower M₁ g rp np ρ ≤ uavHoveringPower M₂ g rp np ρ := by
  rcases eq_or_lt_of_le hM with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (uavHoveringPower_strictMono_mass hg hrp hnp hρ hM₁ hlt)

/-- Concrete intended-domain check: for $M = 1\,\mathrm{kg}$, $g = 9.8\,\mathrm{m/s^2}$,
$r_p = 0.2\,\mathrm{m}$, $n_p = 4$, and $\rho = 1.225\,\mathrm{kg/m^3}$, the hovering power is
strictly positive. -/
theorem simParam_uavHoveringPower_pos : 0 < uavHoveringPower 1 9.8 0.2 4 1.225 :=
  uavHoveringPower_pos (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)

/-! ### MCMC Sample Mean, Standard Error, and 95% Confidence Interval -/

/-- Sample mean $\overline{E} \triangleq \frac{1}{K} \sum_{k=1}^K E_k$ of $K$ MCMC energy
samples. -/
noncomputable def mcmcSampleMean {K : ℕ} (E : Fin K → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, E k

/-- Unfolding lemma for `mcmcSampleMean`. -/
theorem mcmcSampleMean_def {K : ℕ} (E : Fin K → ℝ) :
    mcmcSampleMean E = (1 / (K : ℝ)) * ∑ k : Fin K, E k := by
  rfl

/-- The sample mean of a constant sequence of $K > 0$ samples equals that constant. -/
@[simp]
theorem mcmcSampleMean_const {K : ℕ} (hK : 0 < K) (c : ℝ) :
    mcmcSampleMean (fun _ : Fin K ↦ c) = c := by
  rw [mcmcSampleMean_def]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  simp [hKne]

/-- The sample mean of nonnegative samples is nonnegative. -/
theorem mcmcSampleMean_nonneg {K : ℕ} {E : Fin K → ℝ} (hE : ∀ k : Fin K, 0 ≤ E k) :
    0 ≤ mcmcSampleMean E := by
  rw [mcmcSampleMean_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hE k)

/-- Shifting every MCMC sample by a constant `c` shifts the sample mean by `c` (for `K > 0`). -/
theorem mcmcSampleMean_add_const {K : ℕ} (hK : 0 < K) (E : Fin K → ℝ) (c : ℝ) :
    mcmcSampleMean (fun k ↦ E k + c) = mcmcSampleMean E + c := by
  rw [mcmcSampleMean_def, mcmcSampleMean_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  field_simp [hKne]

/-- The centered MCMC deviations $E_k - \overline{E}$ sum to zero for every $K > 0$. -/
theorem sum_sub_mcmcSampleMean_eq_zero {K : ℕ} (hK : 0 < K) (E : Fin K → ℝ) :
    (∑ k : Fin K, (E k - mcmcSampleMean E)) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mcmcSampleMean_def]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  field_simp [hKne]
  ring

/-- Standard error of $K$ MCMC energy samples:
$\mathrm{SE} = \frac{1}{\sqrt{K}} \sqrt{\frac{1}{K - 1} \sum_{k=1}^K (E_k - \overline{E})^2}$. -/
noncomputable def mcmcStandardError {K : ℕ} (E : Fin K → ℝ) : ℝ :=
  (1 / Real.sqrt (K : ℝ)) *
    Real.sqrt ((1 / ((K : ℝ) - 1)) * ∑ k : Fin K, (E k - mcmcSampleMean E) ^ 2)

/-- Unfolding lemma for `mcmcStandardError`. -/
theorem mcmcStandardError_def {K : ℕ} (E : Fin K → ℝ) :
    mcmcStandardError E =
      (1 / Real.sqrt (K : ℝ)) *
        Real.sqrt ((1 / ((K : ℝ) - 1)) * ∑ k : Fin K, (E k - mcmcSampleMean E) ^ 2) := by
  rfl

/-- The MCMC standard error is always nonnegative. -/
theorem mcmcStandardError_nonneg {K : ℕ} (E : Fin K → ℝ) : 0 ≤ mcmcStandardError E := by
  rw [mcmcStandardError_def]
  exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

/-- A constant MCMC sample sequence of length `K > 1` has zero standard error. -/
@[simp]
theorem mcmcStandardError_const {K : ℕ} (hK : 1 < K) (c : ℝ) :
    mcmcStandardError (fun _ : Fin K ↦ c) = 0 := by
  rw [mcmcStandardError_def, mcmcSampleMean_const (Nat.zero_lt_of_lt hK) c]
  simp

/-- Shifting every MCMC sample by a constant `c` leaves the standard error unchanged (for
`K > 1`). -/
theorem mcmcStandardError_add_const {K : ℕ} (hK : 1 < K) (E : Fin K → ℝ) (c : ℝ) :
    mcmcStandardError (fun k ↦ E k + c) = mcmcStandardError E := by
  rw [mcmcStandardError_def, mcmcStandardError_def,
    mcmcSampleMean_add_const (Nat.zero_lt_of_lt hK) E c]
  congr 2
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- For `K > 1`, the squared MCMC standard error equals
$\frac{\sum_{k=1}^K (E_k - \overline{E})^2}{K (K - 1)}$. -/
theorem mcmcStandardError_sq {K : ℕ} (hK : 1 < K) (E : Fin K → ℝ) :
    (mcmcStandardError E) ^ 2 =
      (∑ k : Fin K, (E k - mcmcSampleMean E) ^ 2) / ((K : ℝ) * ((K : ℝ) - 1)) := by
  rw [mcmcStandardError_def, mul_pow, div_pow, one_pow]
  have hK0 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hK)
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    linarith
  have hSum : 0 ≤ ∑ k : Fin K, (E k - mcmcSampleMean E) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  rw [Real.sq_sqrt (le_of_lt hK0), Real.sq_sqrt (mul_nonneg (by positivity) hSum)]
  have hK0ne : (K : ℝ) ≠ 0 := ne_of_gt hK0
  have hK1ne : (K : ℝ) - 1 ≠ 0 := ne_of_gt hK1
  field_simp [hK0ne, hK1ne]

/-- For `K > 1`, if the MCMC samples are not all equal, then their standard error is strictly
positive. -/
theorem mcmcStandardError_pos {K : ℕ} (hK : 1 < K) {E : Fin K → ℝ}
    (hNonConst : ∃ k₁ k₂ : Fin K, E k₁ ≠ E k₂) :
    0 < mcmcStandardError E := by
  rw [mcmcStandardError_def]
  have hK0 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hK)
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    linarith
  rcases hNonConst with ⟨k₁, k₂, hne⟩
  have hex : ∃ k : Fin K, E k ≠ mcmcSampleMean E := by
    by_cases h1 : E k₁ = mcmcSampleMean E
    · refine ⟨k₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨k₁, h1⟩
  rcases hex with ⟨k₀, hk₀⟩
  have hterm : 0 < (E k₀ - mcmcSampleMean E) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hk₀)
  have hsum : 0 < ∑ k : Fin K, (E k - mcmcSampleMean E) ^ 2 :=
    lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun k : Fin K ↦ (E k - mcmcSampleMean E) ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ k₀))
  have hsqrt₁ : 0 < 1 / Real.sqrt (K : ℝ) := by positivity
  have hsqrt₂ :
      0 < Real.sqrt ((1 / ((K : ℝ) - 1)) * ∑ k : Fin K, (E k - mcmcSampleMean E) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  exact mul_pos hsqrt₁ hsqrt₂

/-- Approximate $95\%$ confidence interval for the true expected hovering energy consumption:
$\mathrm{CI} = (\overline{E} - 1.96 \cdot \mathrm{SE}, \overline{E} + 1.96 \cdot \mathrm{SE})$. -/
noncomputable def mcmcConfidenceInterval95 {K : ℕ} (E : Fin K → ℝ) : ℝ × ℝ :=
  (mcmcSampleMean E - 1.96 * mcmcStandardError E,
    mcmcSampleMean E + 1.96 * mcmcStandardError E)

/-- Unfolding lemma for `mcmcConfidenceInterval95`. -/
theorem mcmcConfidenceInterval95_def {K : ℕ} (E : Fin K → ℝ) :
    mcmcConfidenceInterval95 E =
      (mcmcSampleMean E - 1.96 * mcmcStandardError E,
        mcmcSampleMean E + 1.96 * mcmcStandardError E) := by
  rfl

/-- Lower endpoint of `mcmcConfidenceInterval95`. -/
@[simp, grind =]
theorem mcmcConfidenceInterval95_fst {K : ℕ} (E : Fin K → ℝ) :
    (mcmcConfidenceInterval95 E).1 = mcmcSampleMean E - 1.96 * mcmcStandardError E := by
  rfl

/-- Upper endpoint of `mcmcConfidenceInterval95`. -/
@[simp, grind =]
theorem mcmcConfidenceInterval95_snd {K : ℕ} (E : Fin K → ℝ) :
    (mcmcConfidenceInterval95 E).2 = mcmcSampleMean E + 1.96 * mcmcStandardError E := by
  rfl

/-- The lower endpoint of the approximate $95\%$ confidence interval is at most its upper
endpoint. -/
theorem mcmcConfidenceInterval95_fst_le_snd {K : ℕ} (E : Fin K → ℝ) :
    (mcmcConfidenceInterval95 E).1 ≤ (mcmcConfidenceInterval95 E).2 := by
  rw [mcmcConfidenceInterval95_fst, mcmcConfidenceInterval95_snd]
  have hse := mcmcStandardError_nonneg E
  linarith

/-- For `K > 1` and non-constant MCMC samples, the approximate $95\%$ confidence interval has
strictly ordered endpoints. -/
theorem mcmcConfidenceInterval95_fst_lt_snd {K : ℕ} (hK : 1 < K) {E : Fin K → ℝ}
    (hNonConst : ∃ k₁ k₂ : Fin K, E k₁ ≠ E k₂) :
    (mcmcConfidenceInterval95 E).1 < (mcmcConfidenceInterval95 E).2 := by
  rw [mcmcConfidenceInterval95_fst, mcmcConfidenceInterval95_snd]
  have hse := mcmcStandardError_pos hK hNonConst
  linarith

/-- The width of the approximate $95\%$ confidence interval equals $3.92 \cdot \mathrm{SE}$. -/
theorem mcmcConfidenceInterval95_width {K : ℕ} (E : Fin K → ℝ) :
    (mcmcConfidenceInterval95 E).2 - (mcmcConfidenceInterval95 E).1 =
      3.92 * mcmcStandardError E := by
  rw [mcmcConfidenceInterval95_fst, mcmcConfidenceInterval95_snd]
  ring

/-- The midpoint of the approximate $95\%$ confidence interval equals the sample mean
$\overline{E}$. -/
theorem mcmcConfidenceInterval95_midpoint {K : ℕ} (E : Fin K → ℝ) :
    ((mcmcConfidenceInterval95 E).1 + (mcmcConfidenceInterval95 E).2) / 2 =
      mcmcSampleMean E := by
  rw [mcmcConfidenceInterval95_fst, mcmcConfidenceInterval95_snd]
  ring

/-- The sample mean $\overline{E}$ lies inside the closed $95\%$ confidence interval
$[\overline{E} - 1.96\,\mathrm{SE}, \overline{E} + 1.96\,\mathrm{SE}]$. -/
theorem mcmcSampleMean_mem_Icc_confidenceInterval95 {K : ℕ} (E : Fin K → ℝ) :
    mcmcSampleMean E ∈
      Set.Icc (mcmcConfidenceInterval95 E).1 (mcmcConfidenceInterval95 E).2 := by
  rw [Set.mem_Icc, mcmcConfidenceInterval95_fst, mcmcConfidenceInterval95_snd]
  have hse := mcmcStandardError_nonneg E
  constructor <;> linarith

end Papers.arxiv_2504_07500
