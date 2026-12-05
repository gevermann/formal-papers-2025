module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nan Qi, Haoxuan Liu, Theodoros A. Tsiftsis, Alexandros-Apostolos A. Boulogeorgos, Fuhui Zhou,
Shi Jin, and Qihui Wu, "Coalition Formation for Heterogeneous Federated Learning Enabled Channel
Estimation in RIS-assisted Cell-free MIMO", arXiv:2502.05538 (v1),
https://arxiv.org/abs/2502.05538. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2502_05538.CoalitionGame

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section IV Benchmark Coalitions, Model Complexity (Table III), and Communication (Table IV)

This module formalizes the quantitative analyses and benchmark configurations in Section IV of
Nan Qi, Haoxuan Liu, Theodoros A. Tsiftsis, Alexandros-Apostolos A. Boulogeorgos, Fuhui Zhou,
Shi Jin, and Qihui Wu, *Coalition Formation for Heterogeneous Federated Learning Enabled Channel
Estimation in RIS-assisted Cell-free MIMO* (`arXiv:2502.05538v1`).

## Main declarations

- **Section IV-A sparse and dense 10-UE coalition benchmarks**:
  `sparseActionVec`, `denseActionVec`, `sparseActionVec_sizes`, `denseActionVec_sizes`,
  `sparseActionVec_grouping_props`, `denseActionVec_grouping_props`.
- **Section IV-G model complexity comparison between FL and HFL (Table III)**:
  `totalFlopsFL`, `totalFlopsHFL`, `relativeImprovement`, `totalFlopsFL_sub_totalFlopsHFL`,
  `totalFlopsHFL_lt_totalFlopsFL`, `relativeImprovement_totalFlops`, `table3ParamsFL`,
  `table3ParamsHFL`, `table3FlopsBig`, `table3FlopsSmall`, `table3FlopsBigExact`,
  `table3TotalFlopsFLPrinted`, `table3TotalFlopsHFLPrinted`, `table3EpochTimeFL`,
  `table3EpochTimeHFL`, `table3_params_improvement_bounds`, `table3_exact_values`,
  `table3_printed_flops_discrepancy`, `table3_exact_flops_repair`,
  `table3_local_flops_improvement_gt_18pct`, `table3_total_flops_improvement_gt_16pct`,
  `table3_printed_total_flops_improvement_gt_16pct`,
  `table3_exact_total_flops_improvement_gt_16pct`, `table3_epoch_time_improvement_gt_15pct`.
- **Section IV-H communication interaction overhead comparison (Table IV)**:
  `commRoundFL`, `commRoundHFL`, `commEpochDqnFL`, `commEpochDqnHFL`, `commEpochQmixFL`,
  `commEpochQmixHFL`, `commTotalDqnFL`, `commTotalDqnHFL`, `commTotalQmixFL`, `commTotalQmixHFL`,
  `commRoundFL_sub_commRoundHFL`, `commEpochDqnFL_sub_commEpochDqnHFL`,
  `commEpochQmixFL_sub_commEpochQmixHFL`, `commEpochDqnFL_sub_commEpochQmixFL_scaling`,
  `commEpochDqnHFL_sub_commEpochQmixHFL_scaling`, `commEpochQmixHFL_lt_commEpochQmixFL`,
  `commEpochQmixHFL_lt_commEpochDqnHFL`, `commEpochQmixHFL_lt_commEpochDqnFL`,
  `commTotalQmixHFL_lt_commTotalQmixFL`, `commTotalQmixHFL_lt_commTotalDqnHFL`,
  `commTotalQmixHFL_lt_commTotalDqnFL`, `table4_benchmark_savings`.
- **Concrete 10-UE RIS-MIMO intended-domain non-vacuity instance (Table II)**:
  `table2BenchmarkGame`, `table2BenchmarkGame_dataVol_pos`,
  `table2BenchmarkGame_nmse_sum_le_A`, `table2BenchmarkGame_coalitionUtility_nonneg`,
  `table2BenchmarkGame_userUtility_nonneg`, `table2BenchmarkGame_exists_optimal_stable_coalition`,
  `table2BenchmarkGame_exists_optimal_stable_with_standalone`.

## Source correspondence

- `single_col.tex` (`arXiv:2502.05538v1`):
  Table II (`\label{NNparameters}`, lines 520–537), Section IV-A ($A_t$ for sparse and dense
  10-UE scenarios, lines 539–563), Section IV-G & Table III (`\label{Model complexity}`,
  lines 628–660), Section IV-H & Table IV (`\label{interactions}`, lines 661–687), and Section V
  (line 689).

## Formalization Notes

- **Table III Rows 2–3 single-digit typographic discrepancy**
  (`single_col.tex`, lines 650–652):
  Row 2 prints the large model FLOPs as `0.84882272G`, whereas Row 3 prints the 11-model FL and
  1+10-model HFL totals as `9.337044992G` and `7.806124032G`, which equal the exact totals for
  `0.848822272G` (`0.84882272` vs. `0.848822272`, differing by one repeated `2` digit);
  `table3_printed_flops_discrepancy` witnesses the mismatch and `table3_exact_flops_repair`
  verifies the exact consistency under `table3FlopsBigExact = 0.848822272`.
-/

public section

namespace Papers.arxiv_2502_05538

/-! ### 1. Section IV-A: 10-UE Sparse and Dense Coalition Action Vectors -/

/-- Resulting 10-UE coalition choice vector $A_t = [1, 0, 3, 3, 2, 0, 2, 0, 1, 1]$ in the sparse
geographical distribution scenario ($K = 10$, $J = 3$, Section IV-A, line 551), where $0$ indicates
standalone training and $1, 2, 3$ indicate the three FL coalitions. -/
@[expose] def sparseActionVec : Fin 10 → Fin 4 :=
  ![1, 0, 3, 3, 2, 0, 2, 0, 1, 1]

/-- Resulting 10-UE coalition choice vector $A_t = [3, 3, 0, 2, 0, 2, 1, 0, 1, 2]$ in the dense
geographical distribution scenario ($K = 10$, $J = 3$, Section IV-A, line 555). -/
@[expose] def denseActionVec : Fin 10 → Fin 4 :=
  ![3, 3, 0, 2, 0, 2, 1, 0, 1, 2]

/-- Coalition sizes and standalone count for the sparse 10-UE action vector $A_t$ in Section IV-A
(line 551): Coalition 1 has 3 UEs ($\{1, 9, 10\}$), Coalition 2 has 2 UEs ($\{5, 7\}$),
Coalition 3 has 2 UEs ($\{3, 4\}$), and 3 UEs ($\{2, 6, 8\}$) train standalone. -/
theorem sparseActionVec_sizes :
    dqnCoalitionSizes sparseActionVec 0 = 3 ∧
      dqnCoalitionSizes sparseActionVec 1 = 2 ∧
      dqnCoalitionSizes sparseActionVec 2 = 2 ∧
      (dqnStandaloneMembers sparseActionVec).card = 3 := by decide

/-- Verification of the sparse-scenario grouping properties stated in Section IV-A (lines 551–553):
neighboring Users 5 and 6 (`4`, `5`) have weak channel correlation and do not join the same
coalition, whereas Users 1, 9, and 10 (`0`, `8`, `9`) group into Coalition 1. -/
theorem sparseActionVec_grouping_props :
    sparseActionVec 4 ≠ sparseActionVec 5 ∧
      sparseActionVec 0 = 1 ∧ sparseActionVec 8 = 1 ∧ sparseActionVec 9 = 1 := by decide

/-- Coalition sizes and standalone count for the dense 10-UE action vector $A_t$ in Section IV-A
(line 555): Coalition 1 has 2 UEs ($\{7, 9\}$), Coalition 2 has 3 UEs ($\{4, 6, 10\}$),
Coalition 3 has 2 UEs ($\{1, 2\}$), and 3 UEs ($\{3, 5, 8\}$) train standalone. -/
theorem denseActionVec_sizes :
    dqnCoalitionSizes denseActionVec 0 = 2 ∧
      dqnCoalitionSizes denseActionVec 1 = 3 ∧
      dqnCoalitionSizes denseActionVec 2 = 2 ∧
      (dqnStandaloneMembers denseActionVec).card = 3 := by decide

/-- Verification of the dense-scenario grouping properties stated in Section IV-A (lines 555–556):
User 2 and User 5 (`1`, `4`) do not share a coalition, and User 2 (`1`) joins Coalition 3 with
User 1 (`0`) rather than User 10 (`9`). -/
theorem denseActionVec_grouping_props :
    denseActionVec 1 ≠ denseActionVec 4 ∧
      denseActionVec 1 = denseActionVec 0 ∧
      denseActionVec 1 ≠ denseActionVec 9 ∧
      denseActionVec 0 = 3 := by decide

/-! ### 2. Section IV-G: Model Complexity Comparison between FL and HFL (Table III) -/

/-- Homogeneous FL parameter count in Table III (5 convolutional layers, 1 FC layer, line 648). -/
def table3ParamsFL : ℕ := 8428416

/-- Definitional expansion of `table3ParamsFL`. -/
lemma table3ParamsFL_def : table3ParamsFL = 8428416 := by rfl

/-- Heterogeneous FL parameter count in Table III (3 convolutional layers, 1 FC layer, line 648). -/
def table3ParamsHFL : ℕ := 8409856

/-- Definitional expansion of `table3ParamsHFL`. -/
lemma table3ParamsHFL_def : table3ParamsHFL = 8409856 := by rfl

noncomputable section

/-- Total FLOPs for homogeneous FL with 1 large global server model and $K$ large local user
models, each requiring $F_{\mathrm{big}}$ FLOPs (Section IV-G, Table III, line 652). -/
def totalFlopsFL (K : ℕ) (F_big : ℝ) : ℝ := ((K : ℝ) + 1) * F_big

/-- Definitional expansion of `totalFlopsFL`. -/
lemma totalFlopsFL_def (K : ℕ) (F_big : ℝ) :
    totalFlopsFL K F_big = ((K : ℝ) + 1) * F_big := by rfl

/-- Total FLOPs for heterogeneous FL (HFL) with 1 large global server model ($F_{\mathrm{big}}$)
and $K$ small distilled local user models ($F_{\mathrm{small}}$) (Table III, line 652). -/
def totalFlopsHFL (K : ℕ) (F_big F_small : ℝ) : ℝ := F_big + (K : ℝ) * F_small

/-- Definitional expansion of `totalFlopsHFL`. -/
lemma totalFlopsHFL_def (K : ℕ) (F_big F_small : ℝ) :
    totalFlopsHFL K F_big F_small = F_big + (K : ℝ) * F_small := by rfl

/-- Relative percentage improvement `(baseline - proposed) / baseline` (Table III, column 4). -/
def relativeImprovement (baseline proposed : ℝ) : ℝ := (baseline - proposed) / baseline

/-- Definitional expansion of `relativeImprovement`. -/
lemma relativeImprovement_def (baseline proposed : ℝ) :
    relativeImprovement baseline proposed = (baseline - proposed) / baseline := by rfl

/-- Exact FLOPs savings of HFL over homogeneous FL across $K$ local users:
$F_{\mathrm{total,FL}} - F_{\mathrm{total,HFL}} = K (F_{\mathrm{big}} - F_{\mathrm{small}})$. -/
theorem totalFlopsFL_sub_totalFlopsHFL (K : ℕ) (F_big F_small : ℝ) :
    totalFlopsFL K F_big - totalFlopsHFL K F_big F_small = (K : ℝ) * (F_big - F_small) := by
  rw [totalFlopsFL_def, totalFlopsHFL_def]
  ring

/-- Whenever $K > 0$ and $F_{\mathrm{small}} < F_{\mathrm{big}}$, HFL strictly reduces total
system FLOPs. -/
theorem totalFlopsHFL_lt_totalFlopsFL {K : ℕ} (hK : 0 < K) {F_big F_small : ℝ}
    (hF : F_small < F_big) :
    totalFlopsHFL K F_big F_small < totalFlopsFL K F_big := by
  rw [← sub_pos, totalFlopsFL_sub_totalFlopsHFL]
  exact mul_pos (Nat.cast_pos.mpr hK) (sub_pos.mpr hF)

/-- The relative total FLOPs reduction achieved by HFL across 1 global server model and $K$ local
user models equals $\frac{K}{K + 1}$ times the per-user local model FLOPs reduction. -/
theorem relativeImprovement_totalFlops (K : ℕ) (F_big F_small : ℝ) :
    relativeImprovement (totalFlopsFL K F_big) (totalFlopsHFL K F_big F_small) =
      ((K : ℝ) / ((K : ℝ) + 1)) * relativeImprovement F_big F_small := by
  rw [relativeImprovement_def, relativeImprovement_def, totalFlopsFL_sub_totalFlopsHFL,
    totalFlopsFL_def, mul_div_mul_comm]

/-- Per-model FLOPs (in GFLOPs) of 1 large model as printed in Table III Row 2 (line 650). -/
def table3FlopsBig : ℝ := 0.84882272

/-- Definitional expansion of `table3FlopsBig`. -/
lemma table3FlopsBig_def : table3FlopsBig = 0.84882272 := by rfl

/-- Per-model FLOPs (in GFLOPs) of 1 distilled local model in Table III Row 2 (line 650). -/
def table3FlopsSmall : ℝ := 0.695730176

/-- Definitional expansion of `table3FlopsSmall`. -/
lemma table3FlopsSmall_def : table3FlopsSmall = 0.695730176 := by rfl

/-- Exact per-model FLOPs (in GFLOPs) of 1 large model consistent with the printed Row 3 totals
(`0.848822272G`, differing by one digit from `0.84882272G` printed in Row 2, line 650). -/
def table3FlopsBigExact : ℝ := 0.848822272

/-- Definitional expansion of `table3FlopsBigExact`. -/
lemma table3FlopsBigExact_def : table3FlopsBigExact = 0.848822272 := by rfl

/-- Printed total FLOPs (in GFLOPs) for homogeneous FL in Table III Row 3 (line 652). -/
def table3TotalFlopsFLPrinted : ℝ := 9.337044992

/-- Definitional expansion of `table3TotalFlopsFLPrinted`. -/
lemma table3TotalFlopsFLPrinted_def : table3TotalFlopsFLPrinted = 9.337044992 := by rfl

/-- Printed total FLOPs (in GFLOPs) for HFL in Table III Row 3 (line 652). -/
def table3TotalFlopsHFLPrinted : ℝ := 7.806124032

/-- Definitional expansion of `table3TotalFlopsHFLPrinted`. -/
lemma table3TotalFlopsHFLPrinted_def : table3TotalFlopsHFLPrinted = 7.806124032 := by rfl

/-- Training time for 1 epoch (in seconds) under homogeneous FL in Table III Row 4 (line 654). -/
def table3EpochTimeFL : ℝ := 1.05349256

/-- Definitional expansion of `table3EpochTimeFL`. -/
lemma table3EpochTimeFL_def : table3EpochTimeFL = 1.05349256 := by rfl

/-- Training time for 1 epoch (in seconds) under HFL in Table III Row 4 (line 654). -/
def table3EpochTimeHFL : ℝ := 0.893589525

/-- Definitional expansion of `table3EpochTimeHFL`. -/
lemma table3EpochTimeHFL_def : table3EpochTimeHFL = 0.893589525 := by rfl

/-- Verification of Table III Row 1 (line 648): reducing local convolutional layers from 5 to 3
yields a relative parameter reduction matching `0.22%`. -/
theorem table3_params_improvement_bounds :
    (22 : ℝ) / 10000 <
      relativeImprovement (table3ParamsFL : ℝ) (table3ParamsHFL : ℝ) ∧
    relativeImprovement (table3ParamsFL : ℝ) (table3ParamsHFL : ℝ) <
      (221 : ℝ) / 100000 := by
  rw [relativeImprovement_def, table3ParamsFL_def, table3ParamsHFL_def]
  norm_num

/-- Verification of the Table III parameter reduction ($8{,}428{,}416 - 8{,}409{,}856 = 18{,}560$)
and total FL/HFL FLOPs computed directly from `table3FlopsBig` and `table3FlopsSmall`
(lines 648–652). -/
theorem table3_exact_values :
    table3ParamsFL - table3ParamsHFL = 18560 ∧
      totalFlopsFL 10 table3FlopsBig = 9.33704992 ∧
      totalFlopsHFL 10 table3FlopsBig table3FlopsSmall = 7.80612448 := by
  rw [table3ParamsFL_def, table3ParamsHFL_def, totalFlopsFL_def, totalFlopsHFL_def,
    table3FlopsBig_def, table3FlopsSmall_def]
  refine ⟨by norm_num, ?_, ?_⟩ <;> norm_num

/-- Witness of the Table III Row 2 / Row 3 single-digit typographic discrepancy (lines 650–652):
using the Row 2 printed value `0.84882272` yields totals different from the Row 3 printed values
`9.337044992` and `7.806124032`. -/
theorem table3_printed_flops_discrepancy :
    totalFlopsFL 10 table3FlopsBig ≠ table3TotalFlopsFLPrinted ∧
      totalFlopsHFL 10 table3FlopsBig table3FlopsSmall ≠ table3TotalFlopsHFLPrinted := by
  rw [totalFlopsFL_def, totalFlopsHFL_def, table3FlopsBig_def, table3FlopsSmall_def,
    table3TotalFlopsFLPrinted_def, table3TotalFlopsHFLPrinted_def]
  constructor <;> norm_num

/-- Repair of the Table III Row 2 / Row 3 discrepancy: with `table3FlopsBigExact = 0.848822272`,
both Row 3 printed totals (`9.337044992` and `7.806124032`) match identically. -/
theorem table3_exact_flops_repair :
    totalFlopsFL 10 table3FlopsBigExact = table3TotalFlopsFLPrinted ∧
      totalFlopsHFL 10 table3FlopsBigExact table3FlopsSmall = table3TotalFlopsHFLPrinted := by
  rw [totalFlopsFL_def, totalFlopsHFL_def, table3FlopsBigExact_def, table3FlopsSmall_def,
    table3TotalFlopsFLPrinted_def, table3TotalFlopsHFLPrinted_def]
  constructor <;> norm_num

/-- Verification of Table III Row 2 (line 650): the distilled local HFL model reduces per-user
local FLOPs by more than $18\%$ (`18.04%` in Table III). -/
theorem table3_local_flops_improvement_gt_18pct :
    (18 : ℝ) / 100 < relativeImprovement table3FlopsBig table3FlopsSmall ∧
      relativeImprovement table3FlopsBig table3FlopsSmall < (1805 : ℝ) / 10000 := by
  rw [relativeImprovement_def, table3FlopsBig_def, table3FlopsSmall_def]
  norm_num

/-- Verification of Table III Row 3 (line 652) and the headline $16\%$ computational cost
reduction claim using `table3FlopsBig` (`16.40%` in Table III). -/
theorem table3_total_flops_improvement_gt_16pct :
    (16 : ℝ) / 100 <
      relativeImprovement (totalFlopsFL 10 table3FlopsBig)
        (totalFlopsHFL 10 table3FlopsBig table3FlopsSmall) ∧
    relativeImprovement (totalFlopsFL 10 table3FlopsBig)
        (totalFlopsHFL 10 table3FlopsBig table3FlopsSmall) < (1641 : ℝ) / 10000 := by
  rw [relativeImprovement_def, totalFlopsFL_def, totalFlopsHFL_def, table3FlopsBig_def,
    table3FlopsSmall_def]
  norm_num

/-- Verification of Table III Row 3 (line 652) directly on the printed Row 3 totals
`table3TotalFlopsFLPrinted` and `table3TotalFlopsHFLPrinted` (`16.40%` in Table III). -/
theorem table3_printed_total_flops_improvement_gt_16pct :
    (16 : ℝ) / 100 <
      relativeImprovement table3TotalFlopsFLPrinted table3TotalFlopsHFLPrinted ∧
    relativeImprovement table3TotalFlopsFLPrinted table3TotalFlopsHFLPrinted <
      (1641 : ℝ) / 10000 := by
  rw [relativeImprovement_def, table3TotalFlopsFLPrinted_def, table3TotalFlopsHFLPrinted_def]
  norm_num

/-- Verification of Table III Row 3 (line 652) directly on the repaired exact `table3FlopsBigExact`
model FLOPs (`16.40%` in Table III). -/
theorem table3_exact_total_flops_improvement_gt_16pct :
    (16 : ℝ) / 100 <
      relativeImprovement (totalFlopsFL 10 table3FlopsBigExact)
        (totalFlopsHFL 10 table3FlopsBigExact table3FlopsSmall) ∧
    relativeImprovement (totalFlopsFL 10 table3FlopsBigExact)
        (totalFlopsHFL 10 table3FlopsBigExact table3FlopsSmall) < (1641 : ℝ) / 10000 := by
  rw [relativeImprovement_def, totalFlopsFL_def, totalFlopsHFL_def, table3FlopsBigExact_def,
    table3FlopsSmall_def]
  norm_num

/-- Verification of Table III Row 4 (line 654) and Section V (line 689): HFL reduces per-epoch
training duration from `1.05349256s` to `0.893589525s` (matching `15.18%` / `~15%`). -/
theorem table3_epoch_time_improvement_gt_15pct :
    (15 : ℝ) / 100 < relativeImprovement table3EpochTimeFL table3EpochTimeHFL ∧
      relativeImprovement table3EpochTimeFL table3EpochTimeHFL < (1519 : ℝ) / 10000 := by
  rw [relativeImprovement_def, table3EpochTimeFL_def, table3EpochTimeHFL_def]
  norm_num

/-! ### 3. Section IV-H: Communication Interaction Overhead Comparison (Table IV) -/

/-- Communication interactions in one round of homogeneous FL: $2 K W_{\mathrm{FL}}$
(Section IV-H, Table IV, `\label{interactions}`, lines 670, 674, 684). -/
def commRoundFL (K W_FL : ℝ) : ℝ := 2 * K * W_FL

/-- Definitional expansion of `commRoundFL`. -/
lemma commRoundFL_def (K W_FL : ℝ) : commRoundFL K W_FL = 2 * K * W_FL := by rfl

/-- Communication interactions in one round of heterogeneous FL (HFL): $2 K W_{\mathrm{HFL}}$
(Section IV-H, Table IV, `\label{interactions}`, lines 672, 676). -/
def commRoundHFL (K W_HFL : ℝ) : ℝ := 2 * K * W_HFL

/-- Definitional expansion of `commRoundHFL`. -/
lemma commRoundHFL_def (K W_HFL : ℝ) : commRoundHFL K W_HFL = 2 * K * W_HFL := by rfl

/-- Difference in transmitted parameters between homogeneous FL and HFL in one round
(Section IV-H, line 685): $2 K W_{\mathrm{FL}} - 2 K W_{\mathrm{HFL}} =
2 K (W_{\mathrm{FL}} - W_{\mathrm{HFL}})$. -/
theorem commRoundFL_sub_commRoundHFL (K W_FL W_HFL : ℝ) :
    commRoundFL K W_FL - commRoundHFL K W_HFL = 2 * K * (W_FL - W_HFL) := by
  rw [commRoundFL_def, commRoundHFL_def]
  ring

/-- Communication interactions in one epoch of CFFL under `DQN + FL` (Table IV, line 670):
$$E (2 K W_{\mathrm{FL}}) + K [(O + A) + P].$$ -/
def commEpochDqnFL (E K W_FL O A P : ℝ) : ℝ :=
  E * (2 * K * W_FL) + K * ((O + A) + P)

/-- Definitional expansion of `commEpochDqnFL`. -/
lemma commEpochDqnFL_def (E K W_FL O A P : ℝ) :
    commEpochDqnFL E K W_FL O A P = E * (2 * K * W_FL) + K * ((O + A) + P) := by rfl

/-- Communication interactions in one epoch of CFFL under `DQN + HFL` (Table IV, line 672):
$$E (2 K W_{\mathrm{HFL}}) + K [(O + A) + P].$$ -/
def commEpochDqnHFL (E K W_HFL O A P : ℝ) : ℝ :=
  E * (2 * K * W_HFL) + K * ((O + A) + P)

/-- Definitional expansion of `commEpochDqnHFL`. -/
lemma commEpochDqnHFL_def (E K W_HFL O A P : ℝ) :
    commEpochDqnHFL E K W_HFL O A P = E * (2 * K * W_HFL) + K * ((O + A) + P) := by rfl

/-- Communication interactions in one epoch of CFFL under `QMIX + FL` (Table IV, line 674):
$$E (2 K W_{\mathrm{FL}}) + K [(O + (C_{\max} + 1)) + (C_{\max} + 1)].$$ -/
def commEpochQmixFL (E K W_FL O C_max : ℝ) : ℝ :=
  E * (2 * K * W_FL) + K * ((O + (C_max + 1)) + (C_max + 1))

/-- Definitional expansion of `commEpochQmixFL`. -/
lemma commEpochQmixFL_def (E K W_FL O C_max : ℝ) :
    commEpochQmixFL E K W_FL O C_max =
      E * (2 * K * W_FL) + K * ((O + (C_max + 1)) + (C_max + 1)) := by rfl

/-- Communication interactions in one epoch of CFFL under `QMIX + HFL` (Table IV, line 676):
$$E (2 K W_{\mathrm{HFL}}) + K [(O + (C_{\max} + 1)) + (C_{\max} + 1)].$$ -/
def commEpochQmixHFL (E K W_HFL O C_max : ℝ) : ℝ :=
  E * (2 * K * W_HFL) + K * ((O + (C_max + 1)) + (C_max + 1))

/-- Definitional expansion of `commEpochQmixHFL`. -/
lemma commEpochQmixHFL_def (E K W_HFL O C_max : ℝ) :
    commEpochQmixHFL E K W_HFL O C_max =
      E * (2 * K * W_HFL) + K * ((O + (C_max + 1)) + (C_max + 1)) := by rfl

/-- Total interaction data until convergence for `DQN + FL` over $T_1$ epochs (Table IV). -/
def commTotalDqnFL (T₁ E K W_FL O A P : ℝ) : ℝ := T₁ * commEpochDqnFL E K W_FL O A P

/-- Definitional expansion of `commTotalDqnFL`. -/
lemma commTotalDqnFL_def (T₁ E K W_FL O A P : ℝ) :
    commTotalDqnFL T₁ E K W_FL O A P = T₁ * commEpochDqnFL E K W_FL O A P := by rfl

/-- Total interaction data until convergence for `DQN + HFL` over $T_2$ epochs (Table IV). -/
def commTotalDqnHFL (T₂ E K W_HFL O A P : ℝ) : ℝ := T₂ * commEpochDqnHFL E K W_HFL O A P

/-- Definitional expansion of `commTotalDqnHFL`. -/
lemma commTotalDqnHFL_def (T₂ E K W_HFL O A P : ℝ) :
    commTotalDqnHFL T₂ E K W_HFL O A P = T₂ * commEpochDqnHFL E K W_HFL O A P := by rfl

/-- Total interaction data until convergence for `QMIX + FL` over $T_3$ epochs (Table IV). -/
def commTotalQmixFL (T₃ E K W_FL O C_max : ℝ) : ℝ := T₃ * commEpochQmixFL E K W_FL O C_max

/-- Definitional expansion of `commTotalQmixFL`. -/
lemma commTotalQmixFL_def (T₃ E K W_FL O C_max : ℝ) :
    commTotalQmixFL T₃ E K W_FL O C_max = T₃ * commEpochQmixFL E K W_FL O C_max := by rfl

/-- Total interaction data until convergence for `QMIX + HFL` over $T_4$ epochs (Table IV). -/
def commTotalQmixHFL (T₄ E K W_HFL O C_max : ℝ) : ℝ := T₄ * commEpochQmixHFL E K W_HFL O C_max

/-- Definitional expansion of `commTotalQmixHFL`. -/
lemma commTotalQmixHFL_def (T₄ E K W_HFL O C_max : ℝ) :
    commTotalQmixHFL T₄ E K W_HFL O C_max = T₄ * commEpochQmixHFL E K W_HFL O C_max := by rfl

/-- Per-epoch communication savings of HFL over homogeneous FL under DQN coalition formation:
$2 E K (W_{\mathrm{FL}} - W_{\mathrm{HFL}})$. -/
theorem commEpochDqnFL_sub_commEpochDqnHFL (E K W_FL W_HFL O A P : ℝ) :
    commEpochDqnFL E K W_FL O A P - commEpochDqnHFL E K W_HFL O A P =
      2 * E * K * (W_FL - W_HFL) := by
  rw [commEpochDqnFL_def, commEpochDqnHFL_def]
  ring

/-- Per-epoch communication savings of HFL over homogeneous FL under Qmix coalition formation:
$2 E K (W_{\mathrm{FL}} - W_{\mathrm{HFL}})$. -/
theorem commEpochQmixFL_sub_commEpochQmixHFL (E K W_FL W_HFL O C_max : ℝ) :
    commEpochQmixFL E K W_FL O C_max - commEpochQmixHFL E K W_HFL O C_max =
      2 * E * K * (W_FL - W_HFL) := by
  rw [commEpochQmixFL_def, commEpochQmixHFL_def]
  ring

/-- Under $A = (C_{\max} + 1) K$ and $P = (C_{\max} + 1) K$ (Section IV-H, line 686), distributed
Qmix reduces per-epoch RL interactions by $2 (C_{\max} + 1) K (K - 1)$ relative to `DQN + FL`. -/
theorem commEpochDqnFL_sub_commEpochQmixFL_scaling (E K W_FL O C_max : ℝ) :
    commEpochDqnFL E K W_FL O ((C_max + 1) * K) ((C_max + 1) * K) -
        commEpochQmixFL E K W_FL O C_max =
      2 * (C_max + 1) * K * (K - 1) := by
  rw [commEpochDqnFL_def, commEpochQmixFL_def]
  ring

/-- Analogous per-epoch RL communication savings $2 (C_{\max} + 1) K (K - 1)$ of `QMIX + HFL` over
`DQN + HFL` under $A = (C_{\max} + 1) K$ and $P = (C_{\max} + 1) K$ (Section IV-H, line 686). -/
theorem commEpochDqnHFL_sub_commEpochQmixHFL_scaling (E K W_HFL O C_max : ℝ) :
    commEpochDqnHFL E K W_HFL O ((C_max + 1) * K) ((C_max + 1) * K) -
        commEpochQmixHFL E K W_HFL O C_max =
      2 * (C_max + 1) * K * (K - 1) := by
  rw [commEpochDqnHFL_def, commEpochQmixHFL_def]
  ring

/-- Strict per-epoch communication reduction from `QMIX + FL` to `QMIX + HFL` whenever $E > 0$,
$K > 0$, and $W_{\mathrm{HFL}} < W_{\mathrm{FL}}$. -/
theorem commEpochQmixHFL_lt_commEpochQmixFL {E K W_FL W_HFL : ℝ}
    (hE : 0 < E) (hK : 0 < K) (hW : W_HFL < W_FL) (O C_max : ℝ) :
    commEpochQmixHFL E K W_HFL O C_max < commEpochQmixFL E K W_FL O C_max := by
  rw [← sub_pos, commEpochQmixFL_sub_commEpochQmixHFL]
  have hsub : 0 < W_FL - W_HFL := sub_pos.mpr hW
  positivity

/-- Strict per-epoch communication reduction from `DQN + HFL` to `QMIX + HFL` under
$A = (C_{\max} + 1) K$ and $P = (C_{\max} + 1) K$ whenever $K > 1$ and $C_{\max} \ge 0$. -/
theorem commEpochQmixHFL_lt_commEpochDqnHFL {K C_max : ℝ}
    (hK : 1 < K) (hC : 0 ≤ C_max) (E W_HFL O : ℝ) :
    commEpochQmixHFL E K W_HFL O C_max <
      commEpochDqnHFL E K W_HFL O ((C_max + 1) * K) ((C_max + 1) * K) := by
  rw [← sub_pos, commEpochDqnHFL_sub_commEpochQmixHFL_scaling]
  have hK1 : 0 < K - 1 := sub_pos.mpr hK
  have hK0 : 0 < K := lt_trans zero_lt_one hK
  have hC1 : 0 < C_max + 1 := by linarith
  positivity

/-- Combined strict per-epoch communication reduction from `DQN + FL` to the proposed `QMIX + HFL`
scheme whenever $E > 0$, $K > 1$, $C_{\max} \ge 0$, and $W_{\mathrm{HFL}} < W_{\mathrm{FL}}$. -/
theorem commEpochQmixHFL_lt_commEpochDqnFL {E K W_FL W_HFL C_max : ℝ}
    (hE : 0 < E) (hK : 1 < K) (hC : 0 ≤ C_max) (hW : W_HFL < W_FL) (O : ℝ) :
    commEpochQmixHFL E K W_HFL O C_max <
      commEpochDqnFL E K W_FL O ((C_max + 1) * K) ((C_max + 1) * K) := by
  refine lt_trans (commEpochQmixHFL_lt_commEpochDqnHFL hK hC E W_HFL O) ?_
  rw [← sub_pos, commEpochDqnFL_sub_commEpochDqnHFL]
  have hsub : 0 < W_FL - W_HFL := sub_pos.mpr hW
  have hK0 : 0 < K := lt_trans zero_lt_one hK
  positivity

private lemma commEpochQmixHFL_pos {E K W_HFL O C_max : ℝ}
    (hE : 0 ≤ E) (hK : 0 < K) (hW : 0 ≤ W_HFL) (hO : 0 ≤ O) (hC : 0 ≤ C_max) :
    0 < commEpochQmixHFL E K W_HFL O C_max := by
  rw [commEpochQmixHFL_def]
  have hC1 : 0 < C_max + 1 := by linarith
  positivity

/-- Strict total communication reduction until convergence from `QMIX + FL` to `QMIX + HFL`
(Table IV, lines 674–676) whenever $0 < T_4 \le T_3$, $E > 0$, $K > 0$, $0 \le W_{\mathrm{HFL}}
< W_{\mathrm{FL}}$, $O \ge 0$, and $C_{\max} \ge 0$. -/
theorem commTotalQmixHFL_lt_commTotalQmixFL {T₃ T₄ E K W_FL W_HFL O C_max : ℝ}
    (hT₄ : 0 < T₄) (hT : T₄ ≤ T₃) (hE : 0 < E) (hK : 0 < K)
    (hW0 : 0 ≤ W_HFL) (hW : W_HFL < W_FL) (hO : 0 ≤ O) (hC : 0 ≤ C_max) :
    commTotalQmixHFL T₄ E K W_HFL O C_max < commTotalQmixFL T₃ E K W_FL O C_max := by
  rw [commTotalQmixHFL_def, commTotalQmixFL_def]
  have hepoch := commEpochQmixHFL_lt_commEpochQmixFL hE hK hW O C_max
  have hpos := commEpochQmixHFL_pos hE.le hK hW0 hO hC
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hepoch hT₄)
    (mul_le_mul_of_nonneg_right hT (le_trans hpos.le hepoch.le))

/-- Strict total communication reduction until convergence from `DQN + HFL` to `QMIX + HFL`
(Table IV, lines 672–676) under $A = (C_{\max} + 1) K$ and $P = (C_{\max} + 1) K$ whenever
$0 < T_4 \le T_2$, $E \ge 0$, $K > 1$, $W_{\mathrm{HFL}} \ge 0$, $O \ge 0$, and
$C_{\max} \ge 0$. -/
theorem commTotalQmixHFL_lt_commTotalDqnHFL {T₂ T₄ E K W_HFL O C_max : ℝ}
    (hT₄ : 0 < T₄) (hT : T₄ ≤ T₂) (hE : 0 ≤ E) (hK : 1 < K)
    (hW0 : 0 ≤ W_HFL) (hO : 0 ≤ O) (hC : 0 ≤ C_max) :
    commTotalQmixHFL T₄ E K W_HFL O C_max <
      commTotalDqnHFL T₂ E K W_HFL O ((C_max + 1) * K) ((C_max + 1) * K) := by
  rw [commTotalQmixHFL_def, commTotalDqnHFL_def]
  have hepoch := commEpochQmixHFL_lt_commEpochDqnHFL hK hC E W_HFL O
  have hK0 : 0 < K := lt_trans zero_lt_one hK
  have hpos := commEpochQmixHFL_pos hE hK0 hW0 hO hC
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hepoch hT₄)
    (mul_le_mul_of_nonneg_right hT (le_trans hpos.le hepoch.le))

/-- Strict total communication reduction until convergence from `DQN + FL` to `QMIX + HFL`
(Table IV, lines 670–676) under $A = (C_{\max} + 1) K$ and $P = (C_{\max} + 1) K$ whenever
$0 < T_4 \le T_1$, $E > 0$, $K > 1$, $0 \le W_{\mathrm{HFL}} < W_{\mathrm{FL}}$, $O \ge 0$, and
$C_{\max} \ge 0$. -/
theorem commTotalQmixHFL_lt_commTotalDqnFL {T₁ T₄ E K W_FL W_HFL O C_max : ℝ}
    (hT₄ : 0 < T₄) (hT : T₄ ≤ T₁) (hE : 0 < E) (hK : 1 < K)
    (hW0 : 0 ≤ W_HFL) (hW : W_HFL < W_FL) (hO : 0 ≤ O) (hC : 0 ≤ C_max) :
    commTotalQmixHFL T₄ E K W_HFL O C_max <
      commTotalDqnFL T₁ E K W_FL O ((C_max + 1) * K) ((C_max + 1) * K) := by
  rw [commTotalQmixHFL_def, commTotalDqnFL_def]
  have hepoch := commEpochQmixHFL_lt_commEpochDqnFL hE hK hC hW O
  have hK0 : 0 < K := lt_trans zero_lt_one hK
  have hpos := commEpochQmixHFL_pos hE.le hK0 hW0 hO hC
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hepoch hT₄)
    (mul_le_mul_of_nonneg_right hT (le_trans hpos.le hepoch.le))

/-- Numerical parameter check for Section IV-H (lines 685–686): with $K = 10$ UEs, $C_{\max} = 3$
coalitions, and Table III model sizes, $(C_{\max} + 1) K = 40$, one FL round saves $371{,}200$
transmitted parameters, and one epoch saves $720$ RL action/policy interactions. -/
theorem table4_benchmark_savings (E W_FL O : ℝ) :
    ((3 : ℝ) + 1) * 10 = 40 ∧
      commRoundFL 10 (table3ParamsFL : ℝ) - commRoundHFL 10 (table3ParamsHFL : ℝ) = 371200 ∧
      commEpochDqnFL E 10 W_FL O 40 40 - commEpochQmixFL E 10 W_FL O 3 = 720 := by
  rw [commRoundFL_def, commRoundHFL_def, table3ParamsFL_def, table3ParamsHFL_def,
    commEpochDqnFL_def, commEpochQmixFL_def]
  refine ⟨by norm_num, by norm_num, ?_⟩
  ring

/-! ### 4. Concrete 10-UE RIS-MIMO Intended-Domain Non-Vacuity Instance (Table II) -/

/-- Concrete 10-UE, 3-coalition (`Fin 10`, `Fin 3`) RIS-MIMO FL coalition formation game
instantiated with the Table II simulation parameters ($K = 10$, $J = 3$, $4000$ samples/user,
offset $A = 10$) (Section IV, Table II, `\label{NNparameters}`, lines 520–537). -/
def table2BenchmarkGame : FlCoalitionGame (Fin 10) where
  A := 10
  dataVol := fun _ ↦ 4000
  nmse := fun S p ↦ (1 / 10 : ℝ) / ((S.card : ℝ) + 1) + (p.val : ℝ) / 1000

/-- Definitional expansion of `table2BenchmarkGame.A`. -/
lemma table2BenchmarkGame_A : table2BenchmarkGame.A = 10 := by rfl

/-- Definitional expansion of `table2BenchmarkGame.dataVol`. -/
lemma table2BenchmarkGame_dataVol (p : Fin 10) : table2BenchmarkGame.dataVol p = 4000 := by rfl

/-- Definitional expansion of `table2BenchmarkGame.nmse`. -/
lemma table2BenchmarkGame_nmse (S : Finset (Fin 10)) (p : Fin 10) :
    table2BenchmarkGame.nmse S p = (1 / 10 : ℝ) / ((S.card : ℝ) + 1) + (p.val : ℝ) / 1000 := by rfl

/-- Every UE in `table2BenchmarkGame` contributes a strictly positive training sample volume
$|a_p| = 4000 > 0$ (Table II, line 530). -/
theorem table2BenchmarkGame_dataVol_pos (p : Fin 10) :
    0 < table2BenchmarkGame.dataVol p := by
  rw [table2BenchmarkGame_dataVol]
  norm_num

/-- In `table2BenchmarkGame`, the aggregate NMSE $\sum_{p \in S} e_{S,p}$ over any coalition
$S \subseteq \mathrm{Fin}\,10$ is upper-bounded by $A = 10$ (Equation (16)). -/
theorem table2BenchmarkGame_nmse_sum_le_A (S : Finset (Fin 10)) :
    ∑ p ∈ S, table2BenchmarkGame.nmse S p ≤ table2BenchmarkGame.A := by
  rw [table2BenchmarkGame_A]
  simp_rw [table2BenchmarkGame_nmse]
  have hpt : ∀ p ∈ S, (1 / 10 : ℝ) / ((S.card : ℝ) + 1) + (p.val : ℝ) / 1000 ≤ 1 := by
    intro p _
    have hp : (p.val : ℝ) ≤ 9 := by exact_mod_cast Nat.lt_succ_iff.mp p.isLt
    have h1 : (1 / 10 : ℝ) / ((S.card : ℝ) + 1) ≤ 1 / 10 :=
      div_le_self (by norm_num) (by linarith [show (0 : ℝ) ≤ S.card from Nat.cast_nonneg _])
    linarith
  have hcard : (S.card : ℝ) ≤ 10 := by
    exact_mod_cast
      (le_trans (Finset.card_le_univ S) (by decide : (Finset.univ : Finset (Fin 10)).card ≤ 10))
  calc
    ∑ p ∈ S, ((1 / 10 : ℝ) / ((S.card : ℝ) + 1) + (p.val : ℝ) / 1000)
        ≤ ∑ _p ∈ S, (1 : ℝ) := Finset.sum_le_sum hpt
    _ = (S.card : ℝ) := by simp
    _ ≤ 10 := hcard

/-- Every coalition subset $S \subseteq \mathrm{Fin}\,10$ in `table2BenchmarkGame` has non-negative
coalition utility $U(S) \ge 0$ (Equation (16)). -/
theorem table2BenchmarkGame_coalitionUtility_nonneg (S : Finset (Fin 10)) :
    0 ≤ table2BenchmarkGame.coalitionUtility S :=
  table2BenchmarkGame.coalitionUtility_nonneg S (table2BenchmarkGame_nmse_sum_le_A S)

/-- Every UE $p$ in any coalition $S \subseteq \mathrm{Fin}\,10$ of `table2BenchmarkGame` receives
non-negative individual utility $u(a_{S,p}) \ge 0$ (Equations (16)–(17)). -/
theorem table2BenchmarkGame_userUtility_nonneg (S : Finset (Fin 10)) (p : Fin 10) :
    0 ≤ table2BenchmarkGame.userUtility S p :=
  table2BenchmarkGame.userUtility_nonneg S p
    (fun q ↦ (table2BenchmarkGame_dataVol_pos q).le)
    (table2BenchmarkGame_nmse_sum_le_A S)

/-- **Intended-Domain Non-Vacuity Theorem**:
On the concrete 10-UE, 3-coalition RIS-MIMO game `table2BenchmarkGame` (`K = Fin 10`, `C = Fin 3`),
all hypotheses of Theorem 1 hold simultaneously, yielding an optimal stable coalition structure
$c^* : \mathrm{Fin}\,10 \to \mathrm{Fin}\,3$. -/
theorem table2BenchmarkGame_exists_optimal_stable_coalition :
    ∃ c_star : Fin 10 → Fin 3,
      (∀ c : Fin 10 → Fin 3,
        table2BenchmarkGame.totalUtility c ≤ table2BenchmarkGame.totalUtility c_star) ∧
      table2BenchmarkGame.IsStableCoalitionStructure c_star :=
  (thm_one_stable_coalition_structure (C := Fin 3) table2BenchmarkGame
    table2BenchmarkGame_dataVol_pos).2

/-- **Intended-Domain Non-Vacuity Theorem (with Standalone Slots)**:
On `table2BenchmarkGame` with 3 active coalition slots plus 10 standalone slots
(`C = Fin 3 ⊕ Fin 10`, matching `dqnActionToCoalition`), there exists an optimal stable coalition
structure $c^* : \mathrm{Fin}\,10 \to \mathrm{Fin}\,3 \oplus \mathrm{Fin}\,10$. -/
theorem table2BenchmarkGame_exists_optimal_stable_with_standalone :
    ∃ c_star : Fin 10 → Fin 3 ⊕ Fin 10,
      (∀ c : Fin 10 → Fin 3 ⊕ Fin 10,
        table2BenchmarkGame.totalUtility c ≤ table2BenchmarkGame.totalUtility c_star) ∧
      table2BenchmarkGame.IsStableCoalitionStructure c_star :=
  (thm_one_stable_coalition_structure (C := Fin 3 ⊕ Fin 10) table2BenchmarkGame
    table2BenchmarkGame_dataVol_pos).2

end

end Papers.arxiv_2502_05538
