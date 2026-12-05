module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipan Wang, Tianxiang Zhu, Tianyu Jia,
   Yibo Lin, Runsheng Wang, and Ru Huang,
   "ATMPlace: Analytical Thermo-Mechanical-Aware Placement Framework for 2.5D-IC",
   arXiv:2511.17319 (v1), https://arxiv.org/abs/2511.17319v1.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# ATMPlace Optimization Algorithm, Overflow Metric, and Benchmark Trade-Offs

This module formalizes the adaptive optimization algorithm, overflow stopping/scaling metric,
Polak–Ribière conjugate gradient descent with decoupled block-normalized step sizes,
weighted-sum multi-objective Pareto optimality, and experimental benchmark tables from the
`ATMPlace` framework (`arXiv:2511.17319v1`).

## Main declarations

- **Overflow metric (`OVFL`)**: `ChipletPlacement.placementOverflow`,
  `ChipletPlacement.placementOverflow_nonneg`,
  `ChipletPlacement.placementOverflow_eq_zero_iff`,
  `ChipletPlacement.placementOverflow_le_one_of_sum_le`,
  `ChipletPlacement.placementOverflow_mono`,
  `ChipletPlacement.placementOverflow_mono_bins`.
- **Adaptive density-weight schedule**: `ChipletPlacement.spatialGradL1Norm`,
  `ChipletPlacement.initDensityWeight`,
  `ChipletPlacement.nextDensityWeight`, `ChipletPlacement.densityWeightSeq`,
  `ChipletPlacement.densityWeightSeq_pos`, `ChipletPlacement.densityWeightSeq_monotone`,
  `ChipletPlacement.densityWeightSeq_strictMono_of_pos_ovfl`,
  `ChipletPlacement.densityWeightSeq_eq_const_of_zero_ovfl`,
  `ChipletPlacement.densityWeightSeq_ge_geometric`.
- **Polak–Ribière conjugate gradient descent**: `ChipletPlacement.polakRibiereBeta`,
  `ChipletPlacement.polakRibiereBeta_eq_zero_of_eq`,
  `ChipletPlacement.polakRibiereBeta_eq_zero_of_zero`,
  `ChipletPlacement.polakRibiereBeta_orth_eq_fletcherReeves`,
  `ChipletPlacement.polakRibiereBeta_zero_prev_ne_zero`,
  `ChipletPlacement.normalizedBlockStep`, `ChipletPlacement.norm_normalizedBlockStep`,
  `ChipletPlacement.inner_grad_normalizedBlockStep_neg`,
  `ChipletPlacement.cgd_first_step_decrease_of_quadratic_upper`,
  `ChipletPlacement.cgd_first_step_optimal_decrease_of_quadratic_upper`,
  `ChipletPlacement.CGState`, `ChipletPlacement.CGState.init`,
  `ChipletPlacement.jointPolakRibiereBeta`, `ChipletPlacement.cgdStep`,
  `ChipletPlacement.cgdIter`, `ChipletPlacement.cgdIter_one_decrease_of_quadratic_upper`.
- **Multi-objective Pareto optimality & benchmark tables**:
  `ChipletPlacement.tmObjectiveVec`,
  `ChipletPlacement.isEfficient_of_isMinOn_weighted_tmObjective`,
  `ChipletPlacement.BumpType`, `ChipletPlacement.BenchmarkCase`,
  `ChipletPlacement.table1Cases`, `ChipletPlacement.table1Cases_dies_range`,
  `ChipletPlacement.table1Cases_whitespace_range`,
  `ChipletPlacement.WLPlacementMethod`, `ChipletPlacement.WLOptRow`,
  `ChipletPlacement.tableWLOpt`, `ChipletPlacement.tableWLOptSPCP`,
  `ChipletPlacement.atmPlace_wl_beats_heuristics_all_cases`,
  `ChipletPlacement.atmPlace_wl_min_eight_of_ten`,
  `ChipletPlacement.atmPlace_wl_within_one_pct_spcp`,
  `ChipletPlacement.atmPlace_wl_beats_spcp_case2_case4`,
  `ChipletPlacement.tableWLOpt_tap25d_avg_twl_ratio`,
  `ChipletPlacement.tableWLOpt_tacPlace_avg_twl_ratio`,
  `ChipletPlacement.tableWLOpt_spcp_avg_twl_ratio`,
  `ChipletPlacement.PlacementMethod`, `ChipletPlacement.table3Metric`,
  `ChipletPlacement.atmPlace_min_all_case6`,
  `ChipletPlacement.atmPlace_stronglyDominates_tap_atPlace25d_case5`,
  `ChipletPlacement.atmPlace_min_tmax_wpg_case5`,
  `ChipletPlacement.case5_tacPlace_twl_lt_atmPlace`,
  `ChipletPlacement.atmPlace_stronglyDominates_tap_tac_case1`,
  `ChipletPlacement.atmPlace_stronglyDominates_tap_tac_case8`,
  `ChipletPlacement.atmPlace_isEfficient_vs_heuristics`,
  `ChipletPlacement.atmPlace_isEfficient_all_except_case4_case10`,
  `ChipletPlacement.UCIeInterfaceSpec`, `ChipletPlacement.uciStandardX16`,
  `ChipletPlacement.uciAdvancedX32`, `ChipletPlacement.uciAdvancedX32_pitch_lt_standardX16`,
  `ChipletPlacement.uciAdvancedX32_bumpCellArea_lt_standardX16`,
  `ChipletPlacement.CompactModelRow`, `ChipletPlacement.table2Compact`,
  `ChipletPlacement.table2Compact_thermal_avg_mae`,
  `ChipletPlacement.table2Compact_mechanical_avg_mae`,
  `ChipletPlacement.table2Compact_thermal_avg_corr`,
  `ChipletPlacement.table2Compact_mechanical_avg_corr`,
  `ChipletPlacement.table2Compact_thermal_speedup_gt_8000`,
  `ChipletPlacement.table2Compact_mechanical_speedup_gt_10000`.

## Source correspondence

Anchored to `Doc/algo.tex` (lines 204–236) and
`Doc/result.tex` (lines 23–280, 344–390, 429–437):

- `Doc/algo.tex` lines 213–217: `placementOverflow` and its
  nonnegativity, zero-overflow characterization, unit bound, and monotonicity lemmas.
- `Doc/algo.tex` lines 208–211 (adaptive density-weight schedule): `spatialGradL1Norm`,
  `initDensityWeight`, `nextDensityWeight`, `densityWeightSeq`, positivity, monotonicity, strict
  growth, constancy at zero overflow, and geometric lower bound.
- `Doc/algo.tex` lines 219–235: `polakRibiereBeta`, `normalizedBlockStep`,
  quadratic-upper-bound first-step descent lemmas, `CGState`, `jointPolakRibiereBeta`, `cgdStep`,
  and `cgdIter` (explicitly enforcing $\beta_1 = 0$ on step 1).
- `Doc/result.tex` lines 23–103 (`\label{tab:cases}`, Tables III–V in compiled IEEE numbering):
  `BumpType`, `BenchmarkCase`,
  `table1Cases`, `UCIeInterfaceSpec`, `uciStandardX16`, `uciAdvancedX32`, `CompactModelRow`,
  `table2Compact`, and accuracy/speedup theorems.
- `Doc/result.tex` lines 123–200, 344–356 (`\label{tab:wlopt}`, Table VI in compiled IEEE
  numbering): `WLPlacementMethod`, `WLOptRow`, `tableWLOpt`, `tableWLOptSPCP`, 8-of-10 minimum-TWL
  optimality, `< 1%` `SP-CP` deviation across all solvable cases, and normalized TWL ratio
  averages.
- `Doc/result.tex` lines 202–280, 376–390, 429–437 (`\label{tab:thermopt}`, Table VII in compiled
  IEEE numbering, and multi-objective trade-offs): `tmObjectiveVec`,
  `isEfficient_of_isMinOn_weighted_tmObjective`, `PlacementMethod`, `table3Metric`, strong
  dominance, and Pareto-efficiency verifications.

## Formalization Notes

Two factual discrepancies between the prose summary in `Doc/result.tex` lines 382–383 / 436 and the
reported values in `\label{tab:thermopt}` (`Doc/result.tex`, lines 220–269) are formalized:

1. `Doc/result.tex` line 383 states that `ATMPlace` simultaneously minimizes all three metrics in
   Cases 5 and 6. In Case 6 (`5 : Fin 10`), `ATMPlace` strictly beats all three other methods in
   every metric (`atmPlace_min_all_case6`). In Case 5 (`4 : Fin 10`), `ATMPlace` strictly minimizes
   `T_max` and `Wpg` across all four methods (`atmPlace_min_tmax_wpg_case5`) and strongly dominates
   `TAP-2.5D` and `ATPlace2.5D` (`atmPlace_stronglyDominates_tap_atPlace25d_case5`), whereas
   `TACPlace` has a slightly smaller total wirelength (`116.413 < 117.776`, verified by
   `case5_tacPlace_twl_lt_atmPlace`), matching the `1.516×` average ratio in `\label{tab:thermopt}`.
2. `Doc/result.tex` line 382 reports lowest `T_max` in 6 cases, shortest `TWL` in 5 cases, and
   smallest `Wpg` in 5 cases; across the four `\label{tab:thermopt}` columns, `ATMPlace` uniquely
   minimizes each of `T_max`, `TWL`, and `Wpg` in 4 cases (`atmPlace_strictly_beats_all_twl_iff`,
   `atmPlace_strictly_beats_all_tmax_iff`, `atmPlace_strictly_beats_all_wpg_iff`). Among the
   heuristic baselines `{TAP-2.5D, TACPlace, ATMPlace}`, `ATMPlace` is Pareto-efficient in all 10
   cases (`atmPlace_isEfficient_vs_heuristics`), while against all four columns it is
   Pareto-efficient in 8 cases (`atmPlace_isEfficient_all_except_case4_case10`), with single-point
   `ATPlace2.5D` strongly dominating single-point `ATMPlace` in Cases 4 and 10
   (`atPlace25d_stronglyDominates_atmPlace_case4`, `atPlace25d_stronglyDominates_atmPlace_case10`).
-/

@[expose] public section

namespace ChipletPlacement

/-! ### Overflow metric `OVFL` -/

section Overflow

/-- Placement overflow metric `OVFL = (1 / S) * ∑ b ∈ bins, max 0 (D b - M b)`, where `S` is
the total chiplet area, `D b` is the bin density/area, and `M b` is the target capacity of bin
`b`. -/
noncomputable def placementOverflow {β : Type*} (bins : Finset β) (S : ℝ) (D M : β → ℝ) : ℝ :=
  (1 / S) * ∑ b ∈ bins, max 0 (D b - M b)

/-- Definitional equality for `ChipletPlacement.placementOverflow`. -/
theorem placementOverflow_def {β : Type*} (bins : Finset β) (S : ℝ) (D M : β → ℝ) :
    placementOverflow bins S D M = (1 / S) * ∑ b ∈ bins, max 0 (D b - M b) := rfl

/-- Evaluating `placementOverflow` on an empty bin set yields `0`. -/
@[simp]
theorem placementOverflow_empty {β : Type*} (S : ℝ) (D M : β → ℝ) :
    placementOverflow (∅ : Finset β) S D M = 0 := by
  simp only [placementOverflow_def, Finset.sum_empty, mul_zero]

/-- For positive total chiplet area `0 < S`, `placementOverflow` is nonnegative. -/
theorem placementOverflow_nonneg {β : Type*} (bins : Finset β) {S : ℝ} (hS : 0 < S)
    (D M : β → ℝ) : 0 ≤ placementOverflow bins S D M := by
  rw [placementOverflow_def]
  refine mul_nonneg (one_div_nonneg.mpr hS.le) (Finset.sum_nonneg fun b _ ↦ le_max_left _ _)

/-- For `0 < S`, placement overflow vanishes if and only if `D b ≤ M b` for every bin `b ∈ bins`. -/
theorem placementOverflow_eq_zero_iff {β : Type*} (bins : Finset β) {S : ℝ} (hS : 0 < S)
    (D M : β → ℝ) : placementOverflow bins S D M = 0 ↔ ∀ b ∈ bins, D b ≤ M b := by
  rw [placementOverflow_def, mul_eq_zero]
  have hinv : 1 / S ≠ 0 := one_div_ne_zero hS.ne'
  simp only [hinv, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ le_max_left 0 (D b - M b)]
  refine forall₂_congr fun b _ ↦ ?_
  simp only [max_eq_left_iff, sub_nonpos]

/-- If `0 < S`, bin densities `D b ≥ 0` sum to at most `S`, and capacities `M b ≥ 0`, then
`placementOverflow bins S D M ≤ 1`. -/
theorem placementOverflow_le_one_of_sum_le {β : Type*} (bins : Finset β) {S : ℝ} (hS : 0 < S)
    {D M : β → ℝ} (hD_nonneg : ∀ b ∈ bins, 0 ≤ D b) (hD_sum : ∑ b ∈ bins, D b ≤ S)
    (hM : ∀ b ∈ bins, 0 ≤ M b) : placementOverflow bins S D M ≤ 1 := by
  rw [placementOverflow_def]
  have hsum : ∑ b ∈ bins, max 0 (D b - M b) ≤ S := by
    refine le_trans (Finset.sum_le_sum fun b hb ↦ ?_) hD_sum
    exact max_le (hD_nonneg b hb) (sub_le_self _ (hM b hb))
  calc
    (1 / S) * ∑ b ∈ bins, max 0 (D b - M b) ≤ (1 / S) * S :=
      mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hS.le)
    _ = 1 := one_div_mul_cancel hS.ne'

/-- `placementOverflow` is monotone in bin densities `D` and antitone in bin capacities `M` when
`0 < S`. -/
theorem placementOverflow_mono {β : Type*} (bins : Finset β) {S : ℝ} (hS : 0 < S)
    {D₁ D₂ M₁ M₂ : β → ℝ} (hD : ∀ b ∈ bins, D₁ b ≤ D₂ b) (hM : ∀ b ∈ bins, M₂ b ≤ M₁ b) :
    placementOverflow bins S D₁ M₁ ≤ placementOverflow bins S D₂ M₂ := by
  rw [placementOverflow_def, placementOverflow_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hb ↦ ?_) (one_div_nonneg.mpr hS.le)
  exact max_le_max_left 0 (sub_le_sub (hD b hb) (hM b hb))

/-- `placementOverflow` is monotone with respect to subset inclusion of the bin set when
`0 < S`. -/
theorem placementOverflow_mono_bins {β : Type*} {bins₁ bins₂ : Finset β} (hsub : bins₁ ⊆ bins₂)
    {S : ℝ} (hS : 0 < S) (D M : β → ℝ) :
    placementOverflow bins₁ S D M ≤ placementOverflow bins₂ S D M := by
  rw [placementOverflow_def, placementOverflow_def]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hS.le)
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ le_max_left 0 (D b - M b)

end Overflow

/-! ### Adaptive density-weight schedule -/

section DensitySchedule

/-- Spatial gradient `ℓ₁`-norm `∑ i ∈ s, (|gx i| + |gy i|)` summed over chiplet horizontal and
vertical partial-derivative vectors `(gx, gy)`. -/
def spatialGradL1Norm {ι : Type*} (s : Finset ι) (gx gy : ι → ℝ) : ℝ :=
  ∑ i ∈ s, (|gx i| + |gy i|)

/-- Definitional equality for `ChipletPlacement.spatialGradL1Norm`. -/
theorem spatialGradL1Norm_def {ι : Type*} (s : Finset ι) (gx gy : ι → ℝ) :
    spatialGradL1Norm s gx gy = ∑ i ∈ s, (|gx i| + |gy i|) := rfl

/-- Evaluating `spatialGradL1Norm` on an empty chiplet set yields `0`. -/
@[simp]
theorem spatialGradL1Norm_empty {ι : Type*} (gx gy : ι → ℝ) :
    spatialGradL1Norm (∅ : Finset ι) gx gy = 0 := by
  simp [spatialGradL1Norm_def]

/-- `spatialGradL1Norm` is always nonnegative. -/
theorem spatialGradL1Norm_nonneg {ι : Type*} (s : Finset ι) (gx gy : ι → ℝ) :
    0 ≤ spatialGradL1Norm s gx gy :=
  Finset.sum_nonneg fun i _ ↦ add_nonneg (abs_nonneg (gx i)) (abs_nonneg (gy i))

/-- `spatialGradL1Norm` is strictly positive if and only if at least one chiplet in `s` has a
nonzero `x`- or `y`-gradient component. -/
theorem spatialGradL1Norm_pos_iff {ι : Type*} (s : Finset ι) (gx gy : ι → ℝ) :
    0 < spatialGradL1Norm s gx gy ↔ ∃ i ∈ s, gx i ≠ 0 ∨ gy i ≠ 0 := by
  rw [spatialGradL1Norm_def]
  constructor
  · intro hpos
    by_contra hzero
    push Not at hzero
    have hsum : ∑ i ∈ s, (|gx i| + |gy i|) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [(hzero i hi).1, (hzero i hi).2, abs_zero, add_zero]
    linarith
  · rintro ⟨i₀, hi₀, hne⟩
    refine Finset.sum_pos' (fun i _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) ⟨i₀, hi₀, ?_⟩
    rcases hne with hx | hy
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr hx) (abs_nonneg _)
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr hy)

/-- Initial density penalty weight
`λ_dens^(0) = (∑ i ∈ s, (|gWLx i| + |gWLy i|)) / (∑ i ∈ s, (|gDx i| + |gDy i|))`, normalizing the
spatial `ℓ₁` gradient norm of wirelength by the spatial `ℓ₁` gradient norm of the density
penalty. -/
noncomputable def initDensityWeight {ι : Type*} (s : Finset ι)
    (gWLx gWLy gDx gDy : ι → ℝ) : ℝ :=
  spatialGradL1Norm s gWLx gWLy / spatialGradL1Norm s gDx gDy

/-- Definitional equality for `ChipletPlacement.initDensityWeight`. -/
theorem initDensityWeight_def {ι : Type*} (s : Finset ι) (gWLx gWLy gDx gDy : ι → ℝ) :
    initDensityWeight s gWLx gWLy gDx gDy =
      spatialGradL1Norm s gWLx gWLy / spatialGradL1Norm s gDx gDy := rfl

/-- `initDensityWeight` is nonnegative for all spatial gradient vectors. -/
theorem initDensityWeight_nonneg {ι : Type*} (s : Finset ι) (gWLx gWLy gDx gDy : ι → ℝ) :
    0 ≤ initDensityWeight s gWLx gWLy gDx gDy :=
  div_nonneg (spatialGradL1Norm_nonneg s gWLx gWLy) (spatialGradL1Norm_nonneg s gDx gDy)

/-- `initDensityWeight` is strictly positive whenever both spatial wirelength and density gradients
are nonzero on `s`. -/
theorem initDensityWeight_pos {ι : Type*} (s : Finset ι) {gWLx gWLy gDx gDy : ι → ℝ}
    (hWL : ∃ i ∈ s, gWLx i ≠ 0 ∨ gWLy i ≠ 0) (hD : ∃ i ∈ s, gDx i ≠ 0 ∨ gDy i ≠ 0) :
    0 < initDensityWeight s gWLx gWLy gDx gDy :=
  div_pos ((spatialGradL1Norm_pos_iff s gWLx gWLy).mpr hWL)
    ((spatialGradL1Norm_pos_iff s gDx gDy).mpr hD)

/-- Scaling the spatial wirelength gradient by `c` scales `initDensityWeight` by `|c|`. -/
theorem initDensityWeight_scale_wl {ι : Type*} (s : Finset ι) (c : ℝ)
    (gWLx gWLy gDx gDy : ι → ℝ) :
    initDensityWeight s (fun i ↦ c * gWLx i) (fun i ↦ c * gWLy i) gDx gDy =
      |c| * initDensityWeight s gWLx gWLy gDx gDy := by
  simp only [initDensityWeight_def, spatialGradL1Norm_def, abs_mul, ← mul_add, ← Finset.mul_sum,
    mul_div_assoc]

/-- Adaptive density-weight update `λ * (1 + ρ * ovfl)`. -/
def nextDensityWeight (ρ lam ovfl : ℝ) : ℝ := lam * (1 + ρ * ovfl)

/-- Definitional equality for `ChipletPlacement.nextDensityWeight`. -/
theorem nextDensityWeight_def (ρ lam ovfl : ℝ) :
    nextDensityWeight ρ lam ovfl = lam * (1 + ρ * ovfl) := rfl

/-- Zero overflow keeps the density weight unchanged. -/
@[simp]
theorem nextDensityWeight_zero_ovfl (ρ lam : ℝ) : nextDensityWeight ρ lam 0 = lam := by
  simp only [nextDensityWeight_def, mul_zero, add_zero, mul_one]

/-- Zero scaling rate `ρ = 0` keeps the density weight unchanged. -/
@[simp]
theorem nextDensityWeight_zero_rho (lam ovfl : ℝ) : nextDensityWeight 0 lam ovfl = lam := by
  simp only [nextDensityWeight_def, zero_mul, add_zero, mul_one]

/-- Recursive sequence of adaptive density weights `λ_dens^(k)` driven by an overflow sequence
`ovfl : ℕ → ℝ`. -/
def densityWeightSeq (ρ lam₀ : ℝ) (ovfl : ℕ → ℝ) : ℕ → ℝ
  | 0 => lam₀
  | k + 1 => nextDensityWeight ρ (densityWeightSeq ρ lam₀ ovfl k) (ovfl k)

/-- Step-zero evaluation for `densityWeightSeq`. -/
@[simp]
theorem densityWeightSeq_zero (ρ lam₀ : ℝ) (ovfl : ℕ → ℝ) :
    densityWeightSeq ρ lam₀ ovfl 0 = lam₀ := rfl

/-- Recursive step evaluation for `densityWeightSeq`. -/
@[simp]
theorem densityWeightSeq_succ (ρ lam₀ : ℝ) (ovfl : ℕ → ℝ) (k : ℕ) :
    densityWeightSeq ρ lam₀ ovfl (k + 1) =
      nextDensityWeight ρ (densityWeightSeq ρ lam₀ ovfl k) (ovfl k) := rfl

/-- Expanded recurrence `λ^(k+1) = λ^(k) * (1 + ρ * ovfl k)`. -/
theorem densityWeightSeq_succ_eq (ρ lam₀ : ℝ) (ovfl : ℕ → ℝ) (k : ℕ) :
    densityWeightSeq ρ lam₀ ovfl (k + 1) =
      densityWeightSeq ρ lam₀ ovfl k * (1 + ρ * ovfl k) := rfl

/-- Positivity of `densityWeightSeq` at step `k` when `0 < lam₀`, `0 ≤ ρ`, and overflow is
nonnegative before step `k`. -/
theorem densityWeightSeq_pos {ρ lam₀ : ℝ} {ovfl : ℕ → ℝ} {k : ℕ}
    (hlam : 0 < lam₀) (hρ : 0 ≤ ρ) (hovfl : ∀ j < k, 0 ≤ ovfl j) :
    0 < densityWeightSeq ρ lam₀ ovfl k := by
  induction k with
  | zero => exact hlam
  | succ k ih =>
    rw [densityWeightSeq_succ_eq]
    have hk : 0 < densityWeightSeq ρ lam₀ ovfl k :=
      ih fun j hj ↦ hovfl j (Nat.lt_succ_of_lt hj)
    have hfac : 0 < 1 + ρ * ovfl k := by
      have hnonneg : 0 ≤ ρ * ovfl k := mul_nonneg hρ (hovfl k (Nat.lt_succ_self k))
      linarith
    exact mul_pos hk hfac

/-- Nonnegativity of `densityWeightSeq` at step `k` when `0 ≤ lam₀`, `0 ≤ ρ`, and overflow is
nonnegative before step `k`. -/
theorem densityWeightSeq_nonneg {ρ lam₀ : ℝ} {ovfl : ℕ → ℝ} {k : ℕ}
    (hlam : 0 ≤ lam₀) (hρ : 0 ≤ ρ) (hovfl : ∀ j < k, 0 ≤ ovfl j) :
    0 ≤ densityWeightSeq ρ lam₀ ovfl k := by
  induction k with
  | zero => exact hlam
  | succ k ih =>
    rw [densityWeightSeq_succ_eq]
    have hk : 0 ≤ densityWeightSeq ρ lam₀ ovfl k :=
      ih fun j hj ↦ hovfl j (Nat.lt_succ_of_lt hj)
    have hfac : 0 ≤ 1 + ρ * ovfl k := by
      have hnonneg : 0 ≤ ρ * ovfl k := mul_nonneg hρ (hovfl k (Nat.lt_succ_self k))
      linarith
    exact mul_nonneg hk hfac

/-- Monotonicity of `densityWeightSeq` when `0 ≤ lam₀`, `0 ≤ ρ`, and all overflows are
nonnegative. -/
theorem densityWeightSeq_monotone {ρ lam₀ : ℝ} {ovfl : ℕ → ℝ}
    (hlam : 0 ≤ lam₀) (hρ : 0 ≤ ρ) (hovfl : ∀ k, 0 ≤ ovfl k) :
    Monotone (densityWeightSeq ρ lam₀ ovfl) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [densityWeightSeq_succ_eq]
  have hk : 0 ≤ densityWeightSeq ρ lam₀ ovfl k :=
    densityWeightSeq_nonneg hlam hρ fun j _ ↦ hovfl j
  have hfac : 1 ≤ 1 + ρ * ovfl k := le_add_of_nonneg_right (mul_nonneg hρ (hovfl k))
  exact le_mul_of_one_le_right hk hfac

/-- Strict monotonicity of `densityWeightSeq` when `0 < lam₀`, `0 < ρ`, and every overflow is
strictly positive. -/
theorem densityWeightSeq_strictMono_of_pos_ovfl {ρ lam₀ : ℝ} {ovfl : ℕ → ℝ}
    (hlam : 0 < lam₀) (hρ : 0 < ρ) (hovfl : ∀ k, 0 < ovfl k) :
    StrictMono (densityWeightSeq ρ lam₀ ovfl) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [densityWeightSeq_succ_eq]
  have hk : 0 < densityWeightSeq ρ lam₀ ovfl k :=
    densityWeightSeq_pos hlam hρ.le fun j _ ↦ (hovfl j).le
  have hfac : 1 < 1 + ρ * ovfl k := lt_add_of_pos_right 1 (mul_pos hρ (hovfl k))
  exact lt_mul_of_one_lt_right hk hfac

/-- If overflow vanishes at every step before `k`, the adaptive density weight remains equal to
`lam₀` at step `k`. -/
theorem densityWeightSeq_eq_const_of_zero_ovfl (ρ lam₀ : ℝ) {ovfl : ℕ → ℝ} {k : ℕ}
    (hovfl : ∀ j < k, ovfl j = 0) : densityWeightSeq ρ lam₀ ovfl k = lam₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [densityWeightSeq_succ, hovfl k (Nat.lt_succ_self k), nextDensityWeight_zero_ovfl]
    exact ih fun j hj ↦ hovfl j (Nat.lt_succ_of_lt hj)

/-- If overflow stays at least `δ ≥ 0` on steps `0 ≤ j < k`, then the density weight grows at
least geometrically: `lam₀ * (1 + ρ * δ) ^ k ≤ densityWeightSeq ρ lam₀ ovfl k`. -/
theorem densityWeightSeq_ge_geometric {ρ lam₀ δ : ℝ} {ovfl : ℕ → ℝ} {k : ℕ}
    (hlam : 0 ≤ lam₀) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (hovfl : ∀ j < k, δ ≤ ovfl j) :
    lam₀ * (1 + ρ * δ) ^ k ≤ densityWeightSeq ρ lam₀ ovfl k := by
  induction k with
  | zero => simp only [pow_zero, mul_one, densityWeightSeq_zero, le_rfl]
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, densityWeightSeq_succ_eq]
    have hbase : 0 ≤ 1 + ρ * δ := add_nonneg zero_le_one (mul_nonneg hρ hδ)
    have hpow : 0 ≤ lam₀ * (1 + ρ * δ) ^ k := mul_nonneg hlam (pow_nonneg hbase k)
    have hstep : 1 + ρ * δ ≤ 1 + ρ * ovfl k :=
      add_le_add_right (mul_le_mul_of_nonneg_left (hovfl k (Nat.lt_succ_self k)) hρ) 1
    exact mul_le_mul (ih fun j hj ↦ hovfl j (Nat.lt_succ_of_lt hj)) hstep hbase
      (le_trans hpow (ih fun j hj ↦ hovfl j (Nat.lt_succ_of_lt hj)))

end DensitySchedule

/-! ### Polak–Ribière conjugate gradient descent -/

section PolakRibiereCGD

/-- Polak–Ribière conjugate-gradient parameter
`β = ⟪gCurr, gCurr - gPrev⟫ / (‖gPrev‖ ^ 2 + ε)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def polakRibiereBeta {n : ℕ} (ε : ℝ)
    (gPrev gCurr : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ gCurr (gCurr - gPrev) / (‖gPrev‖ ^ 2 + ε)

/-- Definitional equality for `ChipletPlacement.polakRibiereBeta`. -/
theorem polakRibiereBeta_def {n : ℕ} (ε : ℝ) (gPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    polakRibiereBeta ε gPrev gCurr = inner ℝ gCurr (gCurr - gPrev) / (‖gPrev‖ ^ 2 + ε) := rfl

/-- When consecutive gradients coincide, the Polak–Ribière parameter vanishes, triggering an
automatic steepest-descent reset. -/
@[simp]
theorem polakRibiereBeta_self {n : ℕ} (ε : ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    polakRibiereBeta ε g g = 0 := by
  simp only [polakRibiereBeta_def, sub_self, inner_zero_right, zero_div]

/-- Automatic steepest-descent reset when `gCurr = gPrev`. -/
theorem polakRibiereBeta_eq_zero_of_eq {n : ℕ} (ε : ℝ) {gPrev gCurr : EuclideanSpace ℝ (Fin n)}
    (h : gCurr = gPrev) : polakRibiereBeta ε gPrev gCurr = 0 := by
  subst h; exact polakRibiereBeta_self ε gCurr

/-- At a stationary point `gCurr = 0`, the Polak–Ribière parameter vanishes. -/
@[simp]
theorem polakRibiereBeta_zero_right {n : ℕ} (ε : ℝ) (gPrev : EuclideanSpace ℝ (Fin n)) :
    polakRibiereBeta ε gPrev 0 = 0 := by
  simp only [polakRibiereBeta_def, inner_zero_left, zero_div]

/-- When `gCurr = 0`, `polakRibiereBeta` equals `0`. -/
theorem polakRibiereBeta_eq_zero_of_zero {n : ℕ} (ε : ℝ) (gPrev : EuclideanSpace ℝ (Fin n))
    {gCurr : EuclideanSpace ℝ (Fin n)} (h : gCurr = 0) : polakRibiereBeta ε gPrev gCurr = 0 := by
  subst h; exact polakRibiereBeta_zero_right ε gPrev

/-- When consecutive gradients are orthogonal (`inner ℝ gCurr gPrev = 0`), Polak–Ribière reduces
to the Fletcher–Reeves form `‖gCurr‖ ^ 2 / (‖gPrev‖ ^ 2 + ε)`. -/
theorem polakRibiereBeta_orth_eq_fletcherReeves {n : ℕ} (ε : ℝ)
    {gPrev gCurr : EuclideanSpace ℝ (Fin n)} (horth : inner ℝ gCurr gPrev = 0) :
    polakRibiereBeta ε gPrev gCurr = ‖gCurr‖ ^ 2 / (‖gPrev‖ ^ 2 + ε) := by
  rw [polakRibiereBeta_def, inner_sub_right, horth, sub_zero, real_inner_self_eq_norm_sq]

/-- When `gPrev = 0`, `gCurr ≠ 0`, and `ε > 0`, the raw Polak–Ribière formula evaluates to
`‖gCurr‖ ^ 2 / ε > 0` rather than `0`, motivating the explicit step-one reset `β₁ = 0`. -/
theorem polakRibiereBeta_zero_prev_ne_zero {n : ℕ} {ε : ℝ}
    {gPrev gCurr : EuclideanSpace ℝ (Fin n)} (hPrev : gPrev = 0) (hCurr : gCurr ≠ 0)
    (hε : 0 < ε) :
    polakRibiereBeta ε gPrev gCurr = ‖gCurr‖ ^ 2 / ε ∧ 0 < polakRibiereBeta ε gPrev gCurr := by
  subst hPrev
  have heq : polakRibiereBeta ε 0 gCurr = ‖gCurr‖ ^ 2 / ε := by
    rw [polakRibiereBeta_def, sub_zero, real_inner_self_eq_norm_sq, norm_zero,
      zero_pow (by decide : 2 ≠ 0), zero_add]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hCurr)) hε

/-- Block-normalized step `if d = 0 then 0 else (η / ‖d‖) • d` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def normalizedBlockStep {n : ℕ} (η : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if d = 0 then 0 else (η / ‖d‖) • d

/-- Definitional equality for `ChipletPlacement.normalizedBlockStep`. -/
theorem normalizedBlockStep_def {n : ℕ} (η : ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    normalizedBlockStep η d = if d = 0 then 0 else (η / ‖d‖) • d := rfl

/-- Zero search direction produces a zero block step. -/
@[simp]
theorem normalizedBlockStep_zero_right {n : ℕ} (η : ℝ) :
    normalizedBlockStep η (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp only [normalizedBlockStep_def, ↓reduceIte]

/-- Zero learning rate produces a zero block step. -/
@[simp]
theorem normalizedBlockStep_zero_left {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) :
    normalizedBlockStep 0 d = 0 := by
  simp only [normalizedBlockStep_def, zero_div, zero_smul, ite_self]

/-- Unfolding `normalizedBlockStep` on a nonzero search direction `d ≠ 0`. -/
theorem normalizedBlockStep_of_ne_zero {n : ℕ} (η : ℝ) {d : EuclideanSpace ℝ (Fin n)}
    (hd : d ≠ 0) : normalizedBlockStep η d = (η / ‖d‖) • d := by
  simp only [normalizedBlockStep_def, hd, ↓reduceIte]

/-- When `d ≠ 0` and `0 ≤ η`, the normalized block step has Euclidean norm `η`. -/
theorem norm_normalizedBlockStep {n : ℕ} {η : ℝ} {d : EuclideanSpace ℝ (Fin n)}
    (hd : d ≠ 0) (hη : 0 ≤ η) : ‖normalizedBlockStep η d‖ = η := by
  have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  rw [normalizedBlockStep_of_ne_zero η hd, norm_smul,
    Real.norm_of_nonneg (div_nonneg hη hnorm_pos.le), div_mul_cancel₀ _ hnorm_pos.ne']

/-- Exact directional derivative `⟪g, normalizedBlockStep η (-g)⟫ = -η * ‖g‖` when `g ≠ 0`. -/
theorem inner_grad_normalizedBlockStep_neg_eq {n : ℕ} (η : ℝ)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    inner ℝ g (normalizedBlockStep η (-g)) = -η * ‖g‖ := by
  have hneg : (-g : EuclideanSpace ℝ (Fin n)) ≠ 0 := neg_ne_zero.mpr hg
  have hnorm_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  rw [normalizedBlockStep_of_ne_zero η hneg, norm_neg, inner_smul_right, inner_neg_right,
    real_inner_self_eq_norm_sq]
  field_simp [hnorm_pos.ne']

/-- For `g ≠ 0` and `η > 0`, the normalized steepest-descent step `normalizedBlockStep η (-g)`
satisfies `⟪g, normalizedBlockStep η (-g)⟫ = -η * ‖g‖ < 0`. -/
theorem inner_grad_normalizedBlockStep_neg {n : ℕ} {η : ℝ} {g : EuclideanSpace ℝ (Fin n)}
    (hg : g ≠ 0) (hη : 0 < η) :
    inner ℝ g (normalizedBlockStep η (-g)) = -η * ‖g‖ ∧
      inner ℝ g (normalizedBlockStep η (-g)) < 0 := by
  have heq := inner_grad_normalizedBlockStep_neg_eq η hg
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnorm_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  nlinarith

/-- Under an $L$-smooth quadratic upper bound `f (x + s) ≤ f x + ⟪g, s⟫ + (L / 2) * ‖s‖ ^ 2`
with `L > 0` and `g ≠ 0`, any normalized steepest-descent step with `0 < η < 2 * ‖g‖ / L`
strictly decreases `f`. -/
theorem cgd_first_step_decrease_of_quadratic_upper {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x g : EuclideanSpace ℝ (Fin n)) {L η : ℝ}
    (hL : 0 < L) (hg : g ≠ 0) (hη_pos : 0 < η) (hη_lt : η < 2 * ‖g‖ / L)
    (hquad : ∀ s, f (x + s) ≤ f x + inner ℝ g s + (L / 2) * ‖s‖ ^ 2) :
    f (x + normalizedBlockStep η (-g)) < f x := by
  let s := normalizedBlockStep η (-g)
  have hneg : (-g : EuclideanSpace ℝ (Fin n)) ≠ 0 := neg_ne_zero.mpr hg
  have hbound := hquad s
  have hinner : inner ℝ g s = -η * ‖g‖ := inner_grad_normalizedBlockStep_neg_eq η hg
  have hnorm : ‖s‖ = η := norm_normalizedBlockStep hneg hη_pos.le
  rw [hinner, hnorm] at hbound
  have hlt : η * L < 2 * ‖g‖ := (lt_div_iff₀ hL).mp hη_lt
  have hdec : -η * ‖g‖ + (L / 2) * η ^ 2 < 0 := by
    have hfactor : η * (η * L - 2 * ‖g‖) < 0 :=
      mul_neg_of_pos_of_neg hη_pos (sub_neg.mpr hlt)
    linarith
  linarith

/-- At the optimal normalized step size `η = ‖g‖ / L`, an $L$-smooth quadratic upper bound yields
`f (x + normalizedBlockStep (‖g‖ / L) (-g)) ≤ f x - ‖g‖ ^ 2 / (2 * L)`. -/
theorem cgd_first_step_optimal_decrease_of_quadratic_upper {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x g : EuclideanSpace ℝ (Fin n)) {L : ℝ} (hL : 0 < L)
    (hquad : ∀ s, f (x + s) ≤ f x + inner ℝ g s + (L / 2) * ‖s‖ ^ 2) :
    f (x + normalizedBlockStep (‖g‖ / L) (-g)) ≤ f x - ‖g‖ ^ 2 / (2 * L) := by
  by_cases hg : g = 0
  · subst hg
    simp only [norm_zero, zero_div, normalizedBlockStep_zero_left, add_zero, zero_pow
      (by decide : 2 ≠ 0), sub_zero, le_rfl]
  · let η := ‖g‖ / L
    let s := normalizedBlockStep η (-g)
    have hη_nonneg : 0 ≤ η := div_nonneg (norm_nonneg g) hL.le
    have hneg : (-g : EuclideanSpace ℝ (Fin n)) ≠ 0 := neg_ne_zero.mpr hg
    have hbound := hquad s
    have hinner : inner ℝ g s = -η * ‖g‖ := inner_grad_normalizedBlockStep_neg_eq η hg
    have hnorm : ‖s‖ = η := norm_normalizedBlockStep hneg hη_nonneg
    rw [hinner, hnorm] at hbound
    have halg : -η * ‖g‖ + (L / 2) * η ^ 2 = -(‖g‖ ^ 2 / (2 * L)) := by
      dsimp [η]
      field_simp [hL.ne']
      ring
    linarith

/-- Conjugate-gradient state storing decoupled `(x, y, θ)` placement vectors, previous gradients,
and previous search directions on `EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure CGState (n : ℕ) where
  /-- Current chiplet `x`-coordinate vector. -/
  posX : EuclideanSpace ℝ (Fin n)
  /-- Current chiplet `y`-coordinate vector. -/
  posY : EuclideanSpace ℝ (Fin n)
  /-- Current chiplet orientation-angle vector. -/
  posTheta : EuclideanSpace ℝ (Fin n)
  /-- Most recent `x`-gradient block. -/
  gradX : EuclideanSpace ℝ (Fin n)
  /-- Most recent `y`-gradient block. -/
  gradY : EuclideanSpace ℝ (Fin n)
  /-- Most recent orientation-gradient block. -/
  gradTheta : EuclideanSpace ℝ (Fin n)
  /-- Most recent `x`-conjugate search direction. -/
  dirX : EuclideanSpace ℝ (Fin n)
  /-- Most recent `y`-conjugate search direction. -/
  dirY : EuclideanSpace ℝ (Fin n)
  /-- Most recent orientation-conjugate search direction. -/
  dirTheta : EuclideanSpace ℝ (Fin n)

/-- Initial CGD state at `(x₀, y₀, θ₀)` with `g₀ = 0` and `d₀ = 0`. -/
def CGState.init {n : ℕ} (x₀ y₀ θ₀ : EuclideanSpace ℝ (Fin n)) : CGState n where
  posX := x₀
  posY := y₀
  posTheta := θ₀
  gradX := 0
  gradY := 0
  gradTheta := 0
  dirX := 0
  dirY := 0
  dirTheta := 0

@[simp]
theorem CGState.init_posX {n : ℕ} (x₀ y₀ θ₀ : EuclideanSpace ℝ (Fin n)) :
    (CGState.init x₀ y₀ θ₀).posX = x₀ := rfl

@[simp]
theorem CGState.init_posY {n : ℕ} (x₀ y₀ θ₀ : EuclideanSpace ℝ (Fin n)) :
    (CGState.init x₀ y₀ θ₀).posY = y₀ := rfl

@[simp]
theorem CGState.init_posTheta {n : ℕ} (x₀ y₀ θ₀ : EuclideanSpace ℝ (Fin n)) :
    (CGState.init x₀ y₀ θ₀).posTheta = θ₀ := rfl

@[simp]
theorem CGState.init_gradX {n : ℕ} (x₀ y₀ θ₀ : EuclideanSpace ℝ (Fin n)) :
    (CGState.init x₀ y₀ θ₀).gradX = 0 := rfl

@[simp]
theorem CGState.init_gradY {n : ℕ} (x₀ y₀ θ₀ : EuclideanSpace ℝ (Fin n)) :
    (CGState.init x₀ y₀ θ₀).gradY = 0 := rfl

@[simp]
theorem CGState.init_gradTheta {n : ℕ} (x₀ y₀ θ₀ : EuclideanSpace ℝ (Fin n)) :
    (CGState.init x₀ y₀ θ₀).gradTheta = 0 := rfl

@[simp]
theorem CGState.init_dirX {n : ℕ} (x₀ y₀ θ₀ : EuclideanSpace ℝ (Fin n)) :
    (CGState.init x₀ y₀ θ₀).dirX = 0 := rfl

@[simp]
theorem CGState.init_dirY {n : ℕ} (x₀ y₀ θ₀ : EuclideanSpace ℝ (Fin n)) :
    (CGState.init x₀ y₀ θ₀).dirY = 0 := rfl

@[simp]
theorem CGState.init_dirTheta {n : ℕ} (x₀ y₀ θ₀ : EuclideanSpace ℝ (Fin n)) :
    (CGState.init x₀ y₀ θ₀).dirTheta = 0 := rfl

/-- Full-vector Polak–Ribière scalar `β` computed across the `(x, y, θ)` blocks:
`(⟪cx, cx - px⟫ + ⟪cy, cy - py⟫ + ⟪cz, cz - pz⟫) / (‖px‖^2 + ‖py‖^2 + ‖pz‖^2 + ε)`. -/
noncomputable def jointPolakRibiereBeta {n : ℕ} (ε : ℝ)
    (px py pz cx cy cz : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (inner ℝ cx (cx - px) + inner ℝ cy (cy - py) + inner ℝ cz (cz - pz)) /
    (‖px‖ ^ 2 + ‖py‖ ^ 2 + ‖pz‖ ^ 2 + ε)

/-- Definitional equality for `ChipletPlacement.jointPolakRibiereBeta`. -/
theorem jointPolakRibiereBeta_def {n : ℕ} (ε : ℝ)
    (px py pz cx cy cz : EuclideanSpace ℝ (Fin n)) :
    jointPolakRibiereBeta ε px py pz cx cy cz =
      (inner ℝ cx (cx - px) + inner ℝ cy (cy - py) + inner ℝ cz (cz - pz)) /
        (‖px‖ ^ 2 + ‖py‖ ^ 2 + ‖pz‖ ^ 2 + ε) := rfl

/-- When the `y` and `θ` blocks vanish, `jointPolakRibiereBeta` reduces to `polakRibiereBeta`. -/
@[simp]
theorem jointPolakRibiereBeta_eq_polakRibiereBeta_of_yz_zero {n : ℕ} (ε : ℝ)
    (px cx : EuclideanSpace ℝ (Fin n)) :
    jointPolakRibiereBeta ε px 0 0 cx 0 0 = polakRibiereBeta ε px cx := by
  simp only [jointPolakRibiereBeta_def, polakRibiereBeta_def, sub_zero, inner_zero_left,
    add_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]

/-- When all three current gradient blocks equal the previous gradient blocks,
`jointPolakRibiereBeta` resets to `0`. -/
@[simp]
theorem jointPolakRibiereBeta_self {n : ℕ} (ε : ℝ) (gx gy gz : EuclideanSpace ℝ (Fin n)) :
    jointPolakRibiereBeta ε gx gy gz gx gy gz = 0 := by
  simp only [jointPolakRibiereBeta_def, sub_self, inner_zero_right, add_zero, zero_div]

/-- One Polak–Ribière conjugate-gradient iteration with decoupled block-normalized step sizes.
When `isFirst = true`, the explicit override `β₁ = 0` is applied; otherwise `β` uses
`jointPolakRibiereBeta`. -/
noncomputable def cgdStep {n : ℕ}
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (ε ηX ηY ηTheta : ℝ) (isFirst : Bool) (st : CGState n) : CGState n :=
  let (gX, gY, gTheta) := grad st.posX st.posY st.posTheta
  let β := if isFirst then 0 else
    jointPolakRibiereBeta ε st.gradX st.gradY st.gradTheta gX gY gTheta
  let dX := -gX + β • st.dirX
  let dY := -gY + β • st.dirY
  let dTheta := -gTheta + β • st.dirTheta
  { posX := st.posX + normalizedBlockStep ηX dX
    posY := st.posY + normalizedBlockStep ηY dY
    posTheta := st.posTheta + normalizedBlockStep ηTheta dTheta
    gradX := gX
    gradY := gY
    gradTheta := gTheta
    dirX := dX
    dirY := dY
    dirTheta := dTheta }

/-- Definitional equality for `ChipletPlacement.cgdStep`. -/
theorem cgdStep_def {n : ℕ}
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (ε ηX ηY ηTheta : ℝ) (isFirst : Bool) (st : CGState n) :
    cgdStep grad ε ηX ηY ηTheta isFirst st =
      let (gX, gY, gTheta) := grad st.posX st.posY st.posTheta
      let β := if isFirst then 0 else
        jointPolakRibiereBeta ε st.gradX st.gradY st.gradTheta gX gY gTheta
      let dX := -gX + β • st.dirX
      let dY := -gY + β • st.dirY
      let dTheta := -gTheta + β • st.dirTheta
      { posX := st.posX + normalizedBlockStep ηX dX
        posY := st.posY + normalizedBlockStep ηY dY
        posTheta := st.posTheta + normalizedBlockStep ηTheta dTheta
        gradX := gX
        gradY := gY
        gradTheta := gTheta
        dirX := dX
        dirY := dY
        dirTheta := dTheta } := rfl

/-- Explicit `k`-iteration Polak–Ribière CGD recursion: iteration 0 returns `st₀`, iteration 1
applies `cgdStep` with `isFirst = true` (`β₁ = 0`), and iterations `k + 2` apply `cgdStep` with
`isFirst = false`. -/
noncomputable def cgdIter {n : ℕ}
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (ε ηX ηY ηTheta : ℝ) (st₀ : CGState n) : ℕ → CGState n
  | 0 => st₀
  | 1 => cgdStep grad ε ηX ηY ηTheta true st₀
  | k + 2 => cgdStep grad ε ηX ηY ηTheta false (cgdIter grad ε ηX ηY ηTheta st₀ (k + 1))

@[simp]
theorem cgdIter_zero {n : ℕ}
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (ε ηX ηY ηTheta : ℝ) (st₀ : CGState n) :
    cgdIter grad ε ηX ηY ηTheta st₀ 0 = st₀ := rfl

@[simp]
theorem cgdIter_one {n : ℕ}
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (ε ηX ηY ηTheta : ℝ) (st₀ : CGState n) :
    cgdIter grad ε ηX ηY ηTheta st₀ 1 = cgdStep grad ε ηX ηY ηTheta true st₀ := rfl

@[simp]
theorem cgdIter_succ_succ {n : ℕ}
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (ε ηX ηY ηTheta : ℝ) (st₀ : CGState n) (k : ℕ) :
    cgdIter grad ε ηX ηY ηTheta st₀ (k + 2) =
      cgdStep grad ε ηX ηY ηTheta false (cgdIter grad ε ηX ηY ηTheta st₀ (k + 1)) := rfl

/-- On step 1 from `CGState.init x₀ y₀ θ₀`, `cgdIter` updates each block by a normalized
steepest-descent step `normalizedBlockStep η_b (-g_b)`. -/
theorem cgdIter_one_init_pos {n : ℕ}
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (ε ηX ηY ηTheta : ℝ) (x₀ y₀ θ₀ : EuclideanSpace ℝ (Fin n)) :
    let st₁ := cgdIter grad ε ηX ηY ηTheta (CGState.init x₀ y₀ θ₀) 1
    let g := grad x₀ y₀ θ₀
    st₁.posX = x₀ + normalizedBlockStep ηX (-g.1) ∧
      st₁.posY = y₀ + normalizedBlockStep ηY (-g.2.1) ∧
      st₁.posTheta = θ₀ + normalizedBlockStep ηTheta (-g.2.2) := by
  simp only [cgdIter_one, cgdStep_def, CGState.init_posX, CGState.init_posY,
    CGState.init_posTheta, ↓reduceIte, zero_smul, add_zero, and_self]

private lemma block_quad_nonpos {n : ℕ} {g : EuclideanSpace ℝ (Fin n)} {L η : ℝ}
    (hL : 0 < L) (hη_nonneg : 0 ≤ η) (hη_le : η ≤ 2 * ‖g‖ / L) :
    inner ℝ g (normalizedBlockStep η (-g)) + (L / 2) * ‖normalizedBlockStep η (-g)‖ ^ 2 ≤ 0 := by
  by_cases hg : g = 0
  · subst hg
    simp only [neg_zero, normalizedBlockStep_zero_right, inner_zero_right, norm_zero,
      zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, le_rfl]
  · have hneg : (-g : EuclideanSpace ℝ (Fin n)) ≠ 0 := neg_ne_zero.mpr hg
    rw [inner_grad_normalizedBlockStep_neg_eq η hg, norm_normalizedBlockStep hneg hη_nonneg]
    have hle : η * L ≤ 2 * ‖g‖ := (le_div_iff₀ hL).mp hη_le
    have hmul : η * (η * L - 2 * ‖g‖) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hη_nonneg (sub_nonpos.mpr hle)
    linarith

private lemma block_quad_neg {n : ℕ} {g : EuclideanSpace ℝ (Fin n)} {L η : ℝ}
    (hL : 0 < L) (hg : g ≠ 0) (hη_pos : 0 < η) (hη_lt : η < 2 * ‖g‖ / L) :
    inner ℝ g (normalizedBlockStep η (-g)) + (L / 2) * ‖normalizedBlockStep η (-g)‖ ^ 2 < 0 := by
  have hneg : (-g : EuclideanSpace ℝ (Fin n)) ≠ 0 := neg_ne_zero.mpr hg
  rw [inner_grad_normalizedBlockStep_neg_eq η hg, norm_normalizedBlockStep hneg hη_pos.le]
  have hlt : η * L < 2 * ‖g‖ := (lt_div_iff₀ hL).mp hη_lt
  have hmul : η * (η * L - 2 * ‖g‖) < 0 := mul_neg_of_pos_of_neg hη_pos (sub_neg.mpr hlt)
  linarith

/-- Under a separable blockwise quadratic upper bound on a 3-block objective `F(x, y, θ)` with
`LX, LY, LTheta > 0`, step 1 of `cgdIter` from `CGState.init x₀ y₀ θ₀` strictly decreases `F`
provided at least one block gradient is nonzero and all step sizes lie in `(0, 2‖g_b‖/L_b)` on
nonzero blocks (and `[0, 2‖g_b‖/L_b]` in general). -/
theorem cgdIter_one_decrease_of_quadratic_upper {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (x₀ y₀ θ₀ : EuclideanSpace ℝ (Fin n)) {ε LX LY LTheta ηX ηY ηTheta : ℝ}
    (hLX : 0 < LX) (hLY : 0 < LY) (hLTheta : 0 < LTheta)
    (hηX_nonneg : 0 ≤ ηX) (hηY_nonneg : 0 ≤ ηY) (hηTheta_nonneg : 0 ≤ ηTheta)
    (hηX_le : ηX ≤ 2 * ‖(grad x₀ y₀ θ₀).1‖ / LX)
    (hηY_le : ηY ≤ 2 * ‖(grad x₀ y₀ θ₀).2.1‖ / LY)
    (hηTheta_le : ηTheta ≤ 2 * ‖(grad x₀ y₀ θ₀).2.2‖ / LTheta)
    (hne : ((grad x₀ y₀ θ₀).1 ≠ 0 ∧ 0 < ηX ∧ ηX < 2 * ‖(grad x₀ y₀ θ₀).1‖ / LX) ∨
      ((grad x₀ y₀ θ₀).2.1 ≠ 0 ∧ 0 < ηY ∧ ηY < 2 * ‖(grad x₀ y₀ θ₀).2.1‖ / LY) ∨
      ((grad x₀ y₀ θ₀).2.2 ≠ 0 ∧ 0 < ηTheta ∧ ηTheta < 2 * ‖(grad x₀ y₀ θ₀).2.2‖ / LTheta))
    (hquad : ∀ sx sy sz,
      F (x₀ + sx) (y₀ + sy) (θ₀ + sz) ≤ F x₀ y₀ θ₀ +
        (inner ℝ (grad x₀ y₀ θ₀).1 sx + (LX / 2) * ‖sx‖ ^ 2) +
        (inner ℝ (grad x₀ y₀ θ₀).2.1 sy + (LY / 2) * ‖sy‖ ^ 2) +
        (inner ℝ (grad x₀ y₀ θ₀).2.2 sz + (LTheta / 2) * ‖sz‖ ^ 2)) :
    let st₁ := cgdIter grad ε ηX ηY ηTheta (CGState.init x₀ y₀ θ₀) 1
    F st₁.posX st₁.posY st₁.posTheta < F x₀ y₀ θ₀ := by
  dsimp only
  obtain ⟨hx, hy, hth⟩ := cgdIter_one_init_pos grad ε ηX ηY ηTheta x₀ y₀ θ₀
  rw [hx, hy, hth]
  have hq := hquad (normalizedBlockStep ηX (-(grad x₀ y₀ θ₀).1))
    (normalizedBlockStep ηY (-(grad x₀ y₀ θ₀).2.1))
    (normalizedBlockStep ηTheta (-(grad x₀ y₀ θ₀).2.2))
  have h1le := block_quad_nonpos hLX hηX_nonneg hηX_le
  have h2le := block_quad_nonpos hLY hηY_nonneg hηY_le
  have h3le := block_quad_nonpos hLTheta hηTheta_nonneg hηTheta_le
  rcases hne with ⟨hg, hpos, hlt⟩ | ⟨hg, hpos, hlt⟩ | ⟨hg, hpos, hlt⟩
  · have h1lt := block_quad_neg hLX hg hpos hlt; linarith
  · have h2lt := block_quad_neg hLY hg hpos hlt; linarith
  · have h3lt := block_quad_neg hLTheta hg hpos hlt; linarith

end PolakRibiereCGD

/-! ### Multi-objective Pareto optimality & benchmark tables -/

section MultiobjectiveTables

/-- Three-dimensional thermo-mechanical placement objective vector `![twl, tmax, wpg] : Fin 3 → ℝ`
recording total wirelength (`TWL`), peak temperature (`T_max`), and mechanical warpage (`Wpg`). -/
def tmObjectiveVec (twl tmax wpg : ℝ) : Fin 3 → ℝ := ![twl, tmax, wpg]

/-- Definitional equality for `ChipletPlacement.tmObjectiveVec`. -/
theorem tmObjectiveVec_def (twl tmax wpg : ℝ) :
    tmObjectiveVec twl tmax wpg = ![twl, tmax, wpg] := rfl

@[simp]
theorem tmObjectiveVec_zero (twl tmax wpg : ℝ) : tmObjectiveVec twl tmax wpg 0 = twl := rfl

@[simp]
theorem tmObjectiveVec_one (twl tmax wpg : ℝ) : tmObjectiveVec twl tmax wpg 1 = tmax := rfl

@[simp]
theorem tmObjectiveVec_two (twl tmax wpg : ℝ) : tmObjectiveVec twl tmax wpg 2 = wpg := rfl

/-- Any feasible minimizer of a strictly positively weighted sum
`w₀ * twl u + w₁ * tmax u + w₂ * wpg u` over `S` is Pareto-efficient
(`Multiobjective.IsEfficient`) for `tmObjectiveVec`. -/
theorem isEfficient_of_isMinOn_weighted_tmObjective {U : Type*} {S : Set U}
    (twl tmax wpg : U → ℝ) {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    {uStar : U} (huStar : uStar ∈ S)
    (hmin : IsMinOn (fun u ↦ w₀ * twl u + w₁ * tmax u + w₂ * wpg u) S uStar) :
    Multiobjective.IsEfficient S (fun u ↦ tmObjectiveVec (twl u) (tmax u) (wpg u)) uStar := by
  let w : Fin 3 → ℝ := ![w₀, w₁, w₂]
  have hw : ∀ i : Fin 3, 0 < w i := fun i ↦ by
    fin_cases i
    · exact hw₀
    · exact hw₁
    · exact hw₂
  refine Multiobjective.isEfficient_of_isMinOn_weightedObj huStar hw fun u hu ↦ ?_
  simp only [Multiobjective.weightedObj_apply, Fin.sum_univ_three, Fin.isValue,
    tmObjectiveVec_zero, tmObjectiveVec_one, tmObjectiveVec_two]
  simpa only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hmin hu

/-- UCIe-compliant die-to-die interface bump package type. -/
inductive BumpType
  /-- Standard UCIe `×16` package (`100 μm` bump pitch). -/
  | standard16
  /-- Advanced UCIe `×32` package (`25 μm` bump pitch). -/
  | advanced32
  deriving DecidableEq, Repr

/-- Benchmark configuration row for the 10-case 2.5D-IC evaluation suite. -/
@[ext]
structure BenchmarkCase where
  /-- UCIe interface bump type (`×16` standard or `×32` advanced). -/
  bumpType : BumpType
  /-- Number of chiplets/dies. -/
  dies : ℕ
  /-- Number of die-to-die signal nets. -/
  nets : ℕ
  /-- Interposer width in millimeters. -/
  width : ℝ
  /-- Interposer height in millimeters. -/
  height : ℝ
  /-- Whitespace percentage (`%`). -/
  whitespacePct : ℕ

/-- The ten 2.5D-IC benchmark configurations indexed `0`-based by `Fin 10`. -/
def table1Cases (i : Fin 10) : BenchmarkCase :=
  match i.1 with
  | 0 => ⟨.advanced32, 6, 3168, 42.0, 42.0, 40⟩
  | 1 => ⟨.advanced32, 6, 3520, 55.0, 52.0, 65⟩
  | 2 => ⟨.advanced32, 8, 8448, 39.0, 39.0, 60⟩
  | 3 => ⟨.advanced32, 11, 7040, 57.0, 59.0, 40⟩
  | 4 => ⟨.advanced32, 12, 7392, 37.0, 37.0, 35⟩
  | 5 => ⟨.standard16, 20, 5632, 49.0, 53.0, 55⟩
  | 6 => ⟨.standard16, 28, 2816, 30.0, 25.0, 55⟩
  | 7 => ⟨.standard16, 36, 2948, 26.0, 23.0, 60⟩
  | 8 => ⟨.standard16, 44, 7656, 59.0, 55.0, 45⟩
  | _ => ⟨.standard16, 61, 5280, 47.0, 47.0, 50⟩

/-- All ten benchmark configurations in `table1Cases` have between 6 and 61 dies. -/
theorem table1Cases_dies_range (i : Fin 10) :
    6 ≤ (table1Cases i).dies ∧ (table1Cases i).dies ≤ 61 := by
  fin_cases i <;> decide

/-- All ten benchmark configurations in `table1Cases` have whitespace percentages between 35% and
65%. -/
theorem table1Cases_whitespace_range (i : Fin 10) :
    35 ≤ (table1Cases i).whitespacePct ∧ (table1Cases i).whitespacePct ≤ 65 := by
  fin_cases i <;> decide

/-- All ten benchmark configurations in `table1Cases` have strictly positive interposer widths. -/
theorem table1Cases_width_pos (i : Fin 10) : 0 < (table1Cases i).width := by
  fin_cases i <;> norm_num [table1Cases]

/-- All ten benchmark configurations in `table1Cases` have strictly positive interposer heights. -/
theorem table1Cases_height_pos (i : Fin 10) : 0 < (table1Cases i).height := by
  fin_cases i <;> norm_num [table1Cases]

/-- All ten benchmark configurations in `table1Cases` have between 2,816 and 8,448 nets. -/
theorem table1Cases_nets_range (i : Fin 10) :
    2816 ≤ (table1Cases i).nets ∧ (table1Cases i).nets ≤ 8448 := by
  fin_cases i <;> decide

/-- The ten benchmark configurations in `table1Cases` are ordered monotonically by die count across
indices `0 ≤ i ≤ j < 10`. -/
theorem table1Cases_dies_monotone : Monotone (fun i : Fin 10 ↦ (table1Cases i).dies) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [table1Cases]

/-- Placement methods completing all 10 benchmark cases under pure wirelength-driven
optimization. -/
inductive WLPlacementMethod
  /-- `TAP-2.5D` simulated-annealing baseline. -/
  | tap25d
  /-- `TACPlace` GA/PSO hybrid evolutionary baseline. -/
  | tacPlace
  /-- `ATMPlace` in wirelength-driven mode. -/
  | atmPlace
  deriving DecidableEq, Repr

/-- Per-benchmark evaluation metrics under wirelength-driven optimization: runtime in minutes,
total wirelength (`TWL`) in meters, peak temperature (`T_max`) in `°C`, and warpage (`Wpg`) in
`μm`. -/
@[ext]
structure WLOptRow where
  /-- Runtime in minutes. -/
  runtimeMin : ℝ
  /-- Total wirelength in meters. -/
  twl : ℝ
  /-- Peak temperature in `°C`. -/
  tmax : ℝ
  /-- Mechanical warpage in `μm`. -/
  wpg : ℝ

/-- Wirelength-driven benchmark results across all ten cases `Fin 10` for `TAP-2.5D`, `TACPlace`,
and `ATMPlace (WL-driven)`. -/
def tableWLOpt (c : Fin 10) (m : WLPlacementMethod) : WLOptRow :=
  match c.1, m with
  | 0, .tap25d   => ⟨3.1, 27.499, 101.5, 84.6⟩
  | 0, .tacPlace => ⟨2.0, 60.537, 100.2, 86.4⟩
  | 0, .atmPlace => ⟨0.3, 11.973, 102.7, 85.1⟩
  | 1, .tap25d   => ⟨3.5, 62.124, 66.4, 97.4⟩
  | 1, .tacPlace => ⟨2.1, 74.656, 66.0, 97.6⟩
  | 1, .atmPlace => ⟨0.3, 15.408, 67.8, 105.3⟩
  | 2, .tap25d   => ⟨7.3, 87.543, 132.8, 63.7⟩
  | 2, .tacPlace => ⟨5.5, 122.972, 126.1, 60.9⟩
  | 2, .atmPlace => ⟨0.7, 32.350, 143.8, 66.7⟩
  | 3, .tap25d   => ⟨6.3, 150.766, 106.4, 131.6⟩
  | 3, .tacPlace => ⟨5.0, 187.040, 113.4, 143.1⟩
  | 3, .atmPlace => ⟨1.5, 46.982, 114.8, 143.9⟩
  | 4, .tap25d   => ⟨6.3, 119.159, 147.1, 71.3⟩
  | 4, .tacPlace => ⟨5.2, 112.249, 161.2, 76.6⟩
  | 4, .atmPlace => ⟨2.4, 48.265, 162.2, 76.6⟩
  | 5, .tap25d   => ⟨5.0, 68.657, 99.7, 92.0⟩
  | 5, .tacPlace => ⟨4.2, 125.205, 105.5, 112.7⟩
  | 5, .atmPlace => ⟨1.1, 29.482, 111.3, 104.6⟩
  | 6, .tap25d   => ⟨2.8, 29.094, 82.5, 29.1⟩
  | 6, .tacPlace => ⟨3.1, 34.213, 83.3, 32.6⟩
  | 6, .atmPlace => ⟨2.7, 12.523, 86.0, 33.1⟩
  | 7, .tap25d   => ⟨3.0, 20.065, 79.3, 22.0⟩
  | 7, .tacPlace => ⟨3.5, 30.611, 81.2, 26.0⟩
  | 7, .atmPlace => ⟨3.2, 9.001, 82.4, 23.0⟩
  | 8, .tap25d   => ⟨7.0, 174.850, 105.5, 130.3⟩
  | 8, .tacPlace => ⟨4.8, 207.050, 114.6, 142.9⟩
  | 8, .atmPlace => ⟨4.1, 43.401, 124.3, 145.2⟩
  | _, .tap25d   => ⟨4.9, 121.066, 104.1, 84.5⟩
  | _, .tacPlace => ⟨6.2, 97.650, 111.3, 94.6⟩
  | _, .atmPlace => ⟨7.5, 26.912, 125.5, 91.5⟩

/-- Enumeration-based `SP-CP` wirelength-driven benchmark results on the four solvable cases
(`Fin 4`, corresponding to Cases 1–4 with `≤ 11` chiplets; `SP-CP` times out on Cases 5–10). -/
def tableWLOptSPCP (c : Fin 4) : WLOptRow :=
  match c.1 with
  | 0 => ⟨0.02, 11.902, 101.1, 84.9⟩
  | 1 => ⟨0.01, 16.107, 67.4, 103.8⟩
  | 2 => ⟨0.5, 32.200, 144.2, 66.7⟩
  | _ => ⟨84.0, 54.306, 114.8, 147.4⟩

/-- Under wirelength-driven optimization, `ATMPlace` strictly achieves a shorter total wirelength
than both `TAP-2.5D` and `TACPlace` in all ten benchmark cases. -/
theorem atmPlace_wl_beats_heuristics_all_cases (c : Fin 10) :
    (tableWLOpt c .atmPlace).twl < (tableWLOpt c .tap25d).twl ∧
      (tableWLOpt c .atmPlace).twl < (tableWLOpt c .tacPlace).twl := by
  fin_cases c <;> constructor <;> norm_num [tableWLOpt]

/-- Across all ten wirelength-driven benchmark cases (including `SP-CP` on its four solvable cases
and its `52.052 m` timeout bound on index `4`), `ATMPlace` achieves the strictly shortest total
wirelength in 8 out of 10 cases (every index `c ∉ {0, 2}`). -/
theorem atmPlace_wl_min_eight_of_ten :
    (∀ c : Fin 10, c ≠ 0 → c ≠ 2 →
      (tableWLOpt c .atmPlace).twl < (tableWLOpt c .tap25d).twl ∧
      (tableWLOpt c .atmPlace).twl < (tableWLOpt c .tacPlace).twl) ∧
    (tableWLOpt 1 .atmPlace).twl < (tableWLOptSPCP 1).twl ∧
    (tableWLOpt 3 .atmPlace).twl < (tableWLOptSPCP 3).twl ∧
    (tableWLOpt 4 .atmPlace).twl < 52.052 := by
  refine ⟨fun c _ _ ↦ atmPlace_wl_beats_heuristics_all_cases c, ?_, ?_, ?_⟩ <;>
    norm_num [tableWLOpt, tableWLOptSPCP]

/-- On all four `SP-CP`-solvable cases (`c : Fin 4`), wirelength-driven `ATMPlace` achieves total
wirelength within `< 1%` of `SP-CP` (`twl_ATMPlace < 1.01 * twl_SPCP`). -/
theorem atmPlace_wl_within_one_pct_spcp (c : Fin 4) :
    (tableWLOpt ⟨c.1, by omega⟩ .atmPlace).twl < 1.01 * (tableWLOptSPCP c).twl := by
  fin_cases c <;> norm_num [tableWLOpt, tableWLOptSPCP]

/-- On the second and fourth `SP-CP`-solvable cases (`1, 3 : Fin 4`), wirelength-driven `ATMPlace`
strictly beats `SP-CP` in total wirelength (`15.408 < 16.107` and `46.982 < 54.306`). -/
theorem atmPlace_wl_beats_spcp_case2_case4 :
    (tableWLOpt 1 .atmPlace).twl < (tableWLOptSPCP 1).twl ∧
      (tableWLOpt 3 .atmPlace).twl < (tableWLOptSPCP 3).twl := by
  constructor <;> norm_num [tableWLOpt, tableWLOptSPCP]

/-- The arithmetic mean of the ten per-case normalized `TAP-2.5D / ATMPlace` wirelength ratios in
`tableWLOpt` lies in `(3.012, 3.013)` (reported as `3.012×`). -/
theorem tableWLOpt_tap25d_avg_twl_ratio :
    let r := (∑ c : Fin 10, (tableWLOpt c .tap25d).twl / (tableWLOpt c .atmPlace).twl) / 10
    3.012 < r ∧ r < 3.013 := by
  dsimp only
  rw [Fin.sum_univ_def]
  constructor <;> norm_num [List.finRange, tableWLOpt]

/-- The arithmetic mean of the ten per-case normalized `TACPlace / ATMPlace` wirelength ratios in
`tableWLOpt` lies in `(3.878, 3.879)` (reported as `3.879×`). -/
theorem tableWLOpt_tacPlace_avg_twl_ratio :
    let r := (∑ c : Fin 10, (tableWLOpt c .tacPlace).twl / (tableWLOpt c .atmPlace).twl) / 10
    3.878 < r ∧ r < 3.879 := by
  dsimp only
  rw [Fin.sum_univ_def]
  constructor <;> norm_num [List.finRange, tableWLOpt]

/-- Across the four `SP-CP`-solvable cases (`Fin 4`), the arithmetic mean of the normalized
`SP-CP / ATMPlace` wirelength ratios lies in `(1.047, 1.048)` (reported as `1.048×`). -/
theorem tableWLOpt_spcp_avg_twl_ratio :
    let r := (∑ c : Fin 4,
      (tableWLOptSPCP c).twl / (tableWLOpt ⟨c.1, by omega⟩ .atmPlace).twl) / 4
    1.047 < r ∧ r < 1.048 := by
  dsimp only
  rw [Fin.sum_univ_four]
  constructor <;> norm_num [tableWLOpt, tableWLOptSPCP]

/-- Placement methods compared under thermo-mechanical-aware optimization. -/
inductive PlacementMethod
  /-- `TAP-2.5D` simulated-annealing baseline. -/
  | tap25d
  /-- `TACPlace` GA/PSO hybrid evolutionary baseline. -/
  | tacPlace
  /-- `ATPlace2.5D` thermal-only analytical predecessor. -/
  | atPlace25d
  /-- `ATMPlace` thermo-mechanical-aware analytical placement framework. -/
  | atmPlace
  deriving DecidableEq, Repr

/-- Thermo-mechanical placement metrics `(TWL/m, T_max/°C, Wpg/µm)` for each benchmark
`c : Fin 10` and method `m : PlacementMethod`. -/
def table3Metric (c : Fin 10) (m : PlacementMethod) : Fin 3 → ℝ :=
  match c.1, m with
  | 0, .tap25d     => tmObjectiveVec 89.887 95.3 77.1
  | 0, .tacPlace   => tmObjectiveVec 62.040 100.6 85.6
  | 0, .atPlace25d => tmObjectiveVec 34.560 92.2 77.2
  | 0, .atmPlace   => tmObjectiveVec 25.900 94.6 76.5
  | 1, .tap25d     => tmObjectiveVec 163.200 65.5 71.8
  | 1, .tacPlace   => tmObjectiveVec 97.773 66.5 95.2
  | 1, .atPlace25d => tmObjectiveVec 86.901 64.1 83.0
  | 1, .atmPlace   => tmObjectiveVec 56.807 64.9 84.3
  | 2, .tap25d     => tmObjectiveVec 254.694 110.0 51.5
  | 2, .tacPlace   => tmObjectiveVec 114.597 139.7 69.3
  | 2, .atPlace25d => tmObjectiveVec 132.964 111.3 55.3
  | 2, .atmPlace   => tmObjectiveVec 219.062 107.3 34.1
  | 3, .tap25d     => tmObjectiveVec 364.663 108.9 125.4
  | 3, .tacPlace   => tmObjectiveVec 180.313 111.4 147.0
  | 3, .atPlace25d => tmObjectiveVec 144.987 99.1 126.2
  | 3, .atmPlace   => tmObjectiveVec 150.416 100.6 128.3
  | 4, .tap25d     => tmObjectiveVec 198.420 142.3 66.0
  | 4, .tacPlace   => tmObjectiveVec 116.413 163.8 73.7
  | 4, .atPlace25d => tmObjectiveVec 159.714 130.7 64.3
  | 4, .atmPlace   => tmObjectiveVec 117.776 123.2 60.0
  | 5, .tap25d     => tmObjectiveVec 196.987 89.8 89.8
  | 5, .tacPlace   => tmObjectiveVec 121.524 102.2 105.3
  | 5, .atPlace25d => tmObjectiveVec 99.739 86.5 83.0
  | 5, .atmPlace   => tmObjectiveVec 82.236 83.3 79.3
  | 6, .tap25d     => tmObjectiveVec 52.370 78.8 27.4
  | 6, .tacPlace   => tmObjectiveVec 33.602 82.7 32.6
  | 6, .atPlace25d => tmObjectiveVec 35.662 71.2 27.6
  | 6, .atmPlace   => tmObjectiveVec 36.119 70.7 27.6
  | 7, .tap25d     => tmObjectiveVec 49.711 77.1 17.8
  | 7, .tacPlace   => tmObjectiveVec 32.767 79.5 24.2
  | 7, .atPlace25d => tmObjectiveVec 29.369 69.7 15.2
  | 7, .atmPlace   => tmObjectiveVec 23.680 69.8 16.4
  | 8, .tap25d     => tmObjectiveVec 328.317 106.0 127.4
  | 8, .tacPlace   => tmObjectiveVec 194.374 118.5 144.0
  | 8, .atPlace25d => tmObjectiveVec 62.277 128.5 141.5
  | 8, .atmPlace   => tmObjectiveVec 70.717 118.6 140.0
  | _, .tap25d     => tmObjectiveVec 144.716 101.9 82.7
  | _, .tacPlace   => tmObjectiveVec 106.826 120.1 97.1
  | _, .atPlace25d => tmObjectiveVec 53.336 119.8 88.7
  | _, .atmPlace   => tmObjectiveVec 59.547 125.2 90.8

/-- At benchmark index `5 : Fin 10`, `ATMPlace` strictly beats every other method in all three
metrics (`TWL`, `T_max`, and `Wpg`), and hence strongly dominates all three baselines. -/
theorem atmPlace_min_all_case6 :
    ∀ m : PlacementMethod, m ≠ .atmPlace →
      Multiobjective.StronglyDominates (table3Metric 5 .atmPlace) (table3Metric 5 m) := by
  intro m hm
  rw [Multiobjective.stronglyDominates_iff]
  intro j
  cases m with
  | atmPlace => exact False.elim (hm rfl)
  | tap25d => fin_cases j <;> norm_num [table3Metric]
  | tacPlace => fin_cases j <;> norm_num [table3Metric]
  | atPlace25d => fin_cases j <;> norm_num [table3Metric]

/-- At benchmark index `4 : Fin 10`, `ATMPlace` strictly beats `TAP-2.5D` and `ATPlace2.5D` in all
three metrics (`Multiobjective.StronglyDominates`). -/
theorem atmPlace_stronglyDominates_tap_atPlace25d_case5 :
    Multiobjective.StronglyDominates (table3Metric 4 .atmPlace) (table3Metric 4 .tap25d) ∧
      Multiobjective.StronglyDominates (table3Metric 4 .atmPlace) (table3Metric 4 .atPlace25d) := by
  simp only [Multiobjective.stronglyDominates_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> norm_num [table3Metric]

/-- At benchmark index `4 : Fin 10`, `ATMPlace` strictly minimizes both peak temperature (`T_max`)
and warpage (`Wpg`) across all four methods. -/
theorem atmPlace_min_tmax_wpg_case5 :
    ∀ m : PlacementMethod, m ≠ .atmPlace →
      table3Metric 4 .atmPlace 1 < table3Metric 4 m 1 ∧
        table3Metric 4 .atmPlace 2 < table3Metric 4 m 2 := by
  intro m hm
  cases m with
  | atmPlace => exact False.elim (hm rfl)
  | tap25d => constructor <;> norm_num [table3Metric]
  | tacPlace => constructor <;> norm_num [table3Metric]
  | atPlace25d => constructor <;> norm_num [table3Metric]

/-- At benchmark index `4 : Fin 10` of `table3Metric`, `TACPlace` achieves a smaller total
wirelength than `ATMPlace` (`116.413 < 117.776`), so `ATMPlace` does not strongly dominate
`TACPlace` there. -/
theorem case5_tacPlace_twl_lt_atmPlace :
    table3Metric 4 .tacPlace 0 < table3Metric 4 .atmPlace 0 ∧
      ¬ Multiobjective.StronglyDominates (table3Metric 4 .atmPlace) (table3Metric 4 .tacPlace) := by
  have hlt : table3Metric 4 .tacPlace 0 < table3Metric 4 .atmPlace 0 := by
    norm_num [table3Metric]
  refine ⟨hlt, fun hdom ↦ ?_⟩
  rw [Multiobjective.stronglyDominates_iff] at hdom
  exact lt_asymm hlt (hdom 0)

/-- At benchmark index `0 : Fin 10`, `ATMPlace` strongly dominates both `TAP-2.5D` and
`TACPlace`. -/
theorem atmPlace_stronglyDominates_tap_tac_case1 :
    Multiobjective.StronglyDominates (table3Metric 0 .atmPlace) (table3Metric 0 .tap25d) ∧
      Multiobjective.StronglyDominates (table3Metric 0 .atmPlace) (table3Metric 0 .tacPlace) := by
  simp only [Multiobjective.stronglyDominates_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> norm_num [table3Metric]

/-- At benchmark index `7 : Fin 10`, `ATMPlace` strongly dominates both `TAP-2.5D` and
`TACPlace`. -/
theorem atmPlace_stronglyDominates_tap_tac_case8 :
    Multiobjective.StronglyDominates (table3Metric 7 .atmPlace) (table3Metric 7 .tap25d) ∧
      Multiobjective.StronglyDominates (table3Metric 7 .atmPlace) (table3Metric 7 .tacPlace) := by
  simp only [Multiobjective.stronglyDominates_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> norm_num [table3Metric]

private lemma atmPlace_beats_one_coord (c : Fin 10) (m : PlacementMethod)
    (hm : m ≠ .atmPlace) (h3 : ¬ (c = 3 ∧ m = .atPlace25d))
    (h9 : ¬ (c = 9 ∧ m = .atPlace25d)) :
    table3Metric c .atmPlace 0 < table3Metric c m 0 ∨
      table3Metric c .atmPlace 1 < table3Metric c m 1 ∨
      table3Metric c .atmPlace 2 < table3Metric c m 2 := by
  fin_cases c <;> cases m <;>
    first
    | exact absurd rfl hm
    | exact absurd ⟨rfl, rfl⟩ h3
    | exact absurd ⟨rfl, rfl⟩ h9
    | (left; norm_num [table3Metric]; done)
    | (right; left; norm_num [table3Metric])

private lemma table3_not_le_of_coord_disj {c : Fin 10} {m : PlacementMethod}
    (h : table3Metric c .atmPlace 0 < table3Metric c m 0 ∨
      table3Metric c .atmPlace 1 < table3Metric c m 1 ∨
      table3Metric c .atmPlace 2 < table3Metric c m 2)
    (hle : ∀ i : Fin 3, table3Metric c m i ≤ table3Metric c .atmPlace i) : False := by
  rcases h with h0 | h1 | h2
  · exact not_lt_of_ge (hle 0) h0
  · exact not_lt_of_ge (hle 1) h1
  · exact not_lt_of_ge (hle 2) h2

/-- Among the heuristic comparison set `{TAP-2.5D, TACPlace, ATMPlace}`, `ATMPlace` is
Pareto-efficient (`Multiobjective.IsEfficient`) in all ten benchmark configurations of
`table3Metric`. -/
theorem atmPlace_isEfficient_vs_heuristics :
    ∀ c : Fin 10, Multiobjective.IsEfficient
      ({.tap25d, .tacPlace, .atmPlace} : Set PlacementMethod) (table3Metric c) .atmPlace := by
  intro c
  rw [Multiobjective.isEfficient_iff_forall_lt]
  refine ⟨by simp, fun m hm hle j hlt ↦ ?_⟩
  rcases hm with rfl | rfl | rfl
  · exact table3_not_le_of_coord_disj
      (atmPlace_beats_one_coord c .tap25d (by decide) (by simp) (by simp)) hle
  · exact table3_not_le_of_coord_disj
      (atmPlace_beats_one_coord c .tacPlace (by decide) (by simp) (by simp)) hle
  · exact lt_irrefl _ hlt

/-- Across all four methods (`Set.univ`) in `table3Metric`, `ATMPlace` is Pareto-efficient at every
benchmark index except `3 : Fin 10` and `9 : Fin 10`. -/
theorem atmPlace_isEfficient_all_except_case4_case10 :
    ∀ c : Fin 10, c ≠ 3 → c ≠ 9 →
      Multiobjective.IsEfficient Set.univ (table3Metric c) .atmPlace := by
  intro c hc3 hc9
  rw [Multiobjective.isEfficient_iff_forall_lt]
  refine ⟨trivial, fun m _ hle j hlt ↦ ?_⟩
  by_cases hm : m = .atmPlace
  · subst hm; exact lt_irrefl _ hlt
  · exact table3_not_le_of_coord_disj
      (atmPlace_beats_one_coord c m hm (fun h ↦ hc3 h.1) (fun h ↦ hc9 h.1)) hle

/-- At benchmark index `3 : Fin 10` of `table3Metric`, `ATPlace2.5D` strongly dominates single-point
`ATMPlace`, so `ATMPlace` is not Pareto-efficient across all four methods there. -/
theorem atPlace25d_stronglyDominates_atmPlace_case4 :
    Multiobjective.StronglyDominates (table3Metric 3 .atPlace25d) (table3Metric 3 .atmPlace) ∧
      ¬ Multiobjective.IsEfficient Set.univ (table3Metric 3) .atmPlace := by
  have hdom : Multiobjective.StronglyDominates (table3Metric 3 .atPlace25d)
      (table3Metric 3 .atmPlace) := by
    rw [Multiobjective.stronglyDominates_iff]
    intro j; fin_cases j <;> norm_num [table3Metric]
  refine ⟨hdom, fun heff ↦ ?_⟩
  exact heff.isWeaklyEfficient.not_stronglyDominates (u := .atPlace25d) trivial hdom

/-- At benchmark index `9 : Fin 10` of `table3Metric`, `ATPlace2.5D` strongly dominates single-point
`ATMPlace`, so `ATMPlace` is not Pareto-efficient across all four methods there. -/
theorem atPlace25d_stronglyDominates_atmPlace_case10 :
    Multiobjective.StronglyDominates (table3Metric 9 .atPlace25d) (table3Metric 9 .atmPlace) ∧
      ¬ Multiobjective.IsEfficient Set.univ (table3Metric 9) .atmPlace := by
  have hdom : Multiobjective.StronglyDominates (table3Metric 9 .atPlace25d)
      (table3Metric 9 .atmPlace) := by
    rw [Multiobjective.stronglyDominates_iff]
    intro j; fin_cases j <;> norm_num [table3Metric]
  refine ⟨hdom, fun heff ↦ ?_⟩
  exact heff.isWeaklyEfficient.not_stronglyDominates (u := .atPlace25d) trivial hdom

private lemma table3_beats_all_coord_of_decidable (j : Fin 3) (c : Fin 10) (P : Prop)
    (ht : P → table3Metric c .atmPlace j < table3Metric c .tap25d j ∧
      table3Metric c .atmPlace j < table3Metric c .tacPlace j ∧
      table3Metric c .atmPlace j < table3Metric c .atPlace25d j)
    (hf : ¬ P → ¬ (table3Metric c .atmPlace j < table3Metric c .tap25d j ∧
      table3Metric c .atmPlace j < table3Metric c .tacPlace j ∧
      table3Metric c .atmPlace j < table3Metric c .atPlace25d j)) :
    (∀ m : PlacementMethod, m ≠ .atmPlace →
      table3Metric c .atmPlace j < table3Metric c m j) ↔ P := by
  classical
  refine ⟨fun h ↦ ?_, fun hP m hm ↦ ?_⟩
  · by_contra hn
    exact hf hn ⟨h .tap25d (by decide), h .tacPlace (by decide), h .atPlace25d (by decide)⟩
  · obtain ⟨h1, h2, h3⟩ := ht hP
    cases m with
    | tap25d => exact h1
    | tacPlace => exact h2
    | atPlace25d => exact h3
    | atmPlace => exact False.elim (hm rfl)

/-- Exact characterization of the cases in `table3Metric` in which `ATMPlace` strictly achieves the
shortest total wirelength across all four methods: Cases 1, 2, 6, and 8 (`{0, 1, 5, 7}`). -/
theorem atmPlace_strictly_beats_all_twl_iff (c : Fin 10) :
    (∀ m : PlacementMethod, m ≠ .atmPlace → table3Metric c .atmPlace 0 < table3Metric c m 0) ↔
      c = 0 ∨ c = 1 ∨ c = 5 ∨ c = 7 := by
  refine table3_beats_all_coord_of_decidable 0 c _ (fun ht ↦ ?_) (fun hf ↦ ?_) <;>
    fin_cases c <;>
    first | (exfalso; revert ht; decide) | (exfalso; revert hf; decide) | norm_num [table3Metric]

/-- Exact characterization of the cases in `table3Metric` in which `ATMPlace` strictly achieves the
lowest peak temperature `T_max` across all four methods: Cases 3, 5, 6, and 7 (`{2, 4, 5, 6}`). -/
theorem atmPlace_strictly_beats_all_tmax_iff (c : Fin 10) :
    (∀ m : PlacementMethod, m ≠ .atmPlace → table3Metric c .atmPlace 1 < table3Metric c m 1) ↔
      c = 2 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by
  refine table3_beats_all_coord_of_decidable 1 c _ (fun ht ↦ ?_) (fun hf ↦ ?_) <;>
    fin_cases c <;>
    first | (exfalso; revert ht; decide) | (exfalso; revert hf; decide) | norm_num [table3Metric]

/-- Exact characterization of the cases in `table3Metric` in which `ATMPlace` strictly achieves the
smallest warpage `Wpg` across all four methods: indices `{0, 2, 4, 5}`. -/
theorem atmPlace_strictly_beats_all_wpg_iff (c : Fin 10) :
    (∀ m : PlacementMethod, m ≠ .atmPlace → table3Metric c .atmPlace 2 < table3Metric c m 2) ↔
      c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 5 := by
  refine table3_beats_all_coord_of_decidable 2 c _ (fun ht ↦ ?_) (fun hf ↦ ?_) <;>
    fin_cases c <;>
    first | (exfalso; revert ht; decide) | (exfalso; revert hf; decide) | norm_num [table3Metric]

/-- Physical bump-array specification of a UCIe-compliant die-to-die interface module. -/
@[ext]
structure UCIeInterfaceSpec where
  /-- Number of microbump columns. -/
  cols : ℕ
  /-- Number of signal lanes (`16` for standard, `32` for advanced). -/
  lanes : ℕ
  /-- Nominal microbump pitch in micrometers. -/
  bumpPitchUm : ℝ
  /-- Horizontal pitch `Pitch_x` in micrometers. -/
  pitchXUm : ℝ
  /-- Vertical pitch `Pitch_y` in micrometers. -/
  pitchYUm : ℝ

/-- Unit bump-cell area `pitchXUm * pitchYUm` (in `μm²`) of a UCIe interface module. -/
def UCIeInterfaceSpec.bumpCellAreaUmSq (spec : UCIeInterfaceSpec) : ℝ :=
  spec.pitchXUm * spec.pitchYUm

/-- Definitional expansion of `UCIeInterfaceSpec.bumpCellAreaUmSq`. -/
theorem UCIeInterfaceSpec.bumpCellAreaUmSq_def (spec : UCIeInterfaceSpec) :
    spec.bumpCellAreaUmSq = spec.pitchXUm * spec.pitchYUm := rfl

/-- Standard (`×16`) UCIe interface specification: 12 columns, 16 lanes, `100 μm` bump pitch,
`Pitch_x = 180 μm`, `Pitch_y = 90 μm`. -/
def uciStandardX16 : UCIeInterfaceSpec := ⟨12, 16, 100, 180, 90⟩

/-- Advanced (`×32`) UCIe interface specification: 16 columns, 32 lanes, `25 μm` bump pitch,
`Pitch_x = 27 μm`, `Pitch_y = 42 μm`. -/
def uciAdvancedX32 : UCIeInterfaceSpec := ⟨16, 32, 25, 27, 42⟩

/-- All geometric pitch parameters of `uciStandardX16` are strictly positive. -/
theorem uciStandardX16_pitch_pos :
    0 < uciStandardX16.bumpPitchUm ∧ 0 < uciStandardX16.pitchXUm ∧
      0 < uciStandardX16.pitchYUm := by norm_num [uciStandardX16]

/-- All geometric pitch parameters of `uciAdvancedX32` are strictly positive. -/
theorem uciAdvancedX32_pitch_pos :
    0 < uciAdvancedX32.bumpPitchUm ∧ 0 < uciAdvancedX32.pitchXUm ∧
      0 < uciAdvancedX32.pitchYUm := by norm_num [uciAdvancedX32]

/-- The advanced `×32` UCIe package has strictly finer bump pitch (`25 < 100`), finer `x`-pitch
(`27 < 180`), finer `y`-pitch (`42 < 90`), and double the lane count (`32 = 2 * 16`) compared to
the standard `×16` package. -/
theorem uciAdvancedX32_pitch_lt_standardX16 :
    uciAdvancedX32.bumpPitchUm < uciStandardX16.bumpPitchUm ∧
      uciAdvancedX32.pitchXUm < uciStandardX16.pitchXUm ∧
      uciAdvancedX32.pitchYUm < uciStandardX16.pitchYUm ∧
      uciAdvancedX32.lanes = 2 * uciStandardX16.lanes := by
  norm_num [uciAdvancedX32, uciStandardX16]

/-- The advanced `×32` UCIe bump cell area (`27 * 42 = 1134 μm²`) is more than `14×` smaller than
the standard `×16` bump cell area (`180 * 90 = 16200 μm²`). -/
theorem uciAdvancedX32_bumpCellArea_lt_standardX16 :
    uciAdvancedX32.bumpCellAreaUmSq = 1134 ∧ uciStandardX16.bumpCellAreaUmSq = 16200 ∧
      14 * uciAdvancedX32.bumpCellAreaUmSq < uciStandardX16.bumpCellAreaUmSq := by
  simp only [UCIeInterfaceSpec.bumpCellAreaUmSq_def, uciAdvancedX32, uciStandardX16]; norm_num

/-- Per-benchmark evaluation row of the compact thermal and mechanical surrogate models. -/
@[ext]
structure CompactModelRow where
  /-- Golden thermal simulator runtime (`ATSim`) in seconds. -/
  thermalGoldenSec : ℝ
  /-- Compact thermal model inference runtime in milliseconds. -/
  thermalCompactMs : ℝ
  /-- Compact thermal model MAE in `°C`. -/
  thermalMaeC : ℝ
  /-- Compact thermal model Pearson correlation coefficient `ρ`. -/
  thermalCorr : ℝ
  /-- Golden mechanical FEA simulator runtime in seconds. -/
  mechGoldenSec : ℝ
  /-- Compact warpage model inference runtime in milliseconds. -/
  mechCompactMs : ℝ
  /-- Compact warpage model MAE in `μm`. -/
  mechMaeUm : ℝ
  /-- Compact warpage model Pearson correlation coefficient `ρ`. -/
  mechCorr : ℝ

/-- The ten compact-model evaluation rows indexed by `Fin 10`. -/
def table2Compact (i : Fin 10) : CompactModelRow :=
  match i.1 with
  | 0 => ⟨70, 4.7, 2.15, 0.984, 5, 0.3, 2.03, 0.989⟩
  | 1 => ⟨67, 4.9, 0.97, 0.991, 7, 0.3, 2.70, 0.979⟩
  | 2 => ⟨82, 6.7, 3.13, 0.984, 5, 1.1, 2.17, 0.973⟩
  | 3 => ⟨78, 5.9, 3.18, 0.977, 8, 0.5, 3.16, 0.989⟩
  | 4 => ⟨87, 6.3, 3.95, 0.982, 5, 0.5, 2.27, 0.980⟩
  | 5 => ⟨53, 10.2, 2.70, 0.965, 8, 0.7, 2.77, 0.979⟩
  | 6 => ⟨58, 11.4, 1.92, 0.955, 6, 0.6, 1.19, 0.969⟩
  | 7 => ⟨56, 19.1, 2.18, 0.960, 6, 1.2, 0.65, 0.986⟩
  | 8 => ⟨49, 16.0, 2.02, 0.992, 13, 0.7, 4.07, 0.985⟩
  | _ => ⟨60, 22.1, 2.13, 0.981, 12, 0.8, 4.14, 0.954⟩

/-- Arithmetic average of the ten compact thermal MAE values in `table2Compact` equals
`2.433 °C`. -/
theorem table2Compact_thermal_avg_mae :
    (∑ i : Fin 10, (table2Compact i).thermalMaeC) / 10 = 2.433 := by
  rw [Fin.sum_univ_def]; norm_num [List.finRange, table2Compact]

/-- Arithmetic average of the ten compact mechanical warpage MAE values in `table2Compact` equals
`2.515 μm`. -/
theorem table2Compact_mechanical_avg_mae :
    (∑ i : Fin 10, (table2Compact i).mechMaeUm) / 10 = 2.515 := by
  rw [Fin.sum_univ_def]; norm_num [List.finRange, table2Compact]

/-- Arithmetic average of the ten compact thermal correlation coefficients in `table2Compact`
equals `0.9771`. -/
theorem table2Compact_thermal_avg_corr :
    (∑ i : Fin 10, (table2Compact i).thermalCorr) / 10 = 0.9771 := by
  rw [Fin.sum_univ_def]; norm_num [List.finRange, table2Compact]

/-- Arithmetic average of the ten compact mechanical correlation coefficients in `table2Compact`
equals `0.9783`. -/
theorem table2Compact_mechanical_avg_corr :
    (∑ i : Fin 10, (table2Compact i).mechCorr) / 10 = 0.9783 := by
  rw [Fin.sum_univ_def]; norm_num [List.finRange, table2Compact]

/-- Average per-case thermal runtime speedup `(1 / 10) * ∑ i, (1000 * golden_s) / compact_ms`
in `table2Compact` exceeds `8000×`. -/
theorem table2Compact_thermal_speedup_gt_8000 :
    8000 < (∑ i : Fin 10,
      (1000 * (table2Compact i).thermalGoldenSec) / (table2Compact i).thermalCompactMs) / 10 := by
  rw [Fin.sum_univ_def]; norm_num [List.finRange, table2Compact]

/-- Average per-case mechanical warpage runtime speedup
`(1 / 10) * ∑ i, (1000 * golden_s) / compact_ms` in `table2Compact` exceeds `10000×`. -/
theorem table2Compact_mechanical_speedup_gt_10000 :
    10000 < (∑ i : Fin 10,
      (1000 * (table2Compact i).mechGoldenSec) / (table2Compact i).mechCompactMs) / 10 := by
  rw [Fin.sum_univ_def]; norm_num [List.finRange, table2Compact]

end MultiobjectiveTables

end ChipletPlacement
