module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Obidike Nnorom, Giray Ogut, Stephen Boyd,
   Philip Levis, "Aging-Aware Battery Control via Convex Optimization", arXiv:2505.09030,
   https://arxiv.org/abs/2505.09030. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import PaperLib.LinearAlgebra.Matrix.StochasticChain.Ergodic
public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2505_09030.CellAging

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FinCases

/-!
# Load Smoothing with Aging-Aware Battery Control

Formalization of the load-smoothing problem, receding-horizon convex MPC formulation, Pareto /
Geoffrion efficiency and smoothness-versus-aging trade-off monotonicity, benchmark battery sizing,
and three-state Markov load forecast convergence from
`manuscript.tex`.

## Main declarations

- **Net load and RMS difference**: `netLoad`, `rmsdLoadSq`, `rmsdLoad`, `rmsdLoad_nonneg`,
  `rmsdLoad_eq_zero_iff`, `rmsdLoad_const_eq_zero`, `rmsdLoad_add_const_eq`,
  `rmsdLoad_sub_const_eq`.
- **Short-term MPC formulation**: `smoothingRollout`, `smoothingHorizonNet`, `SmoothingFeasible`,
  `zero_mem_smoothingFeasible`, `convex_smoothingFeasible`, `isCompact_smoothingFeasible`,
  `smoothingQuadObj`, `smoothingAgingObj`, `smoothingMpcObj`, `convexOn_smoothingQuadObj`,
  `convexOn_smoothingAgingObj`, `convexOn_smoothingMpcObj`, `strictConvexOn_smoothingQuadObj`,
  `strictConvexOn_smoothingMpcObj`, `existsUnique_isMinOn_smoothingMpcObj`.
- **Multiobjective efficiency, trade-offs, and closed-loop feasibility**: `smoothingBiObj`,
  `smoothingMpcMinimizer_isEfficient`, `smoothingMpcMinimizer_isGeoffrionProperlyEfficient`,
  `smoothingMpc_tradeoff_mono`, `smoothingMpc_throughput_tradeoff_mono`,
  `smoothingMpc_rmsd_tradeoff_mono`, `smoothing_mpc_step_feasible`,
  `smoothing_mpc_closed_loop_admissible`.
- **Benchmark battery and Markov load model**: `smoothingBatteryCells`, `smoothingBatteryC`,
  `smoothingStepHours`, `smoothingHorizonSteps`, `smoothingBatteryCapWh_eq`,
  `simSteps25Years_eq`, `loadLevels`, `loadTransMatrix`, `loadTransMatrix_mem_colStochastic`,
  `loadTransMatrix_transpose_mem_rowStochastic`, `loadTransMatrix_isPrimitive`,
  `loadTransMatrix_transpose_isPrimitive`, `isErgodicChain_loadTransMatrix_transpose`,
  `exactStationaryDist`, `loadTransMatrix_mulVec_exactStationaryDist`, `approxStationaryDist`,
  `exactStationaryDist_sub_approx_lt`, `loadLevels_dotProduct_exactStationaryDist_eq`,
  `loadForecast`, `loadForecast_mem_Icc`, `exists_norm_pow_loadTransMatrix_exp_bound`,
  `tendsto_pow_loadTransMatrix`, `tendsto_pow_loadTransMatrix_mulVec`,
  `tendsto_loadForecast_stationary`, `limitVec_loadTransMatrix_transpose_eq`.

## Source correspondence

In `manuscript.tex`:
- Subsection 4.1: `netLoad` through `rmsdLoad_sub_const_eq`.
- Subsection 4.2: `smoothingRollout` through
  `smoothing_mpc_closed_loop_admissible`.
- Subsection 4.3: `smoothingBatteryCells` through
  `loadLevels_dotProduct_approxStationaryDist_eq`.
- Subsection 4.4: `loadForecast` through
  `limitVec_loadTransMatrix_transpose_eq`.

## Formalization Notes

- In Subsection 4.2, the printed MPC constraints list `z_t = w_t + b_t`
  while indexing the box and dynamics constraints over `τ = t + 1, ..., t + H` rather than over
  the `H`-step decision vector `b_t, ..., b_{t + H - 1}`. This formalization uses the consistent
  `H`-step horizon formulation whose first control `b_t` is applied at step `t`.
- In Subsection 4.4, the conditional mean forecast is printed with
  exponent `P^{t - τ}` instead of the forward Markov transition power `P^{τ - t}`.
-/

@[expose] public section

namespace Papers.arxiv_2505_09030

open Filter Topology PaperLib
open scoped Matrix Matrix.Norms.Operator

/-! ### Net load and RMS difference -/

section NetLoadAndRMSD

/-- Net load power `w k + b k` (W) from raw load `w k` and battery discharge power `b k`. -/
def netLoad (w b : ℕ → ℝ) (k : ℕ) : ℝ := w k + b k

/-- Definitional identity for `netLoad`. -/
theorem netLoad_def (w b : ℕ → ℝ) (k : ℕ) : netLoad w b k = w k + b k := rfl

/-- Pointwise evaluation of `netLoad`. -/
@[simp, grind =]
lemma netLoad_apply (w b : ℕ → ℝ) (k : ℕ) : netLoad w b k = w k + b k := rfl

/-- Mean squared difference `((T : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.range (T - 1), (z (k + 1) - z k) ^ 2`
over a trajectory of `T` steps. -/
noncomputable def rmsdLoadSq (z : ℕ → ℝ) (T : ℕ) : ℝ :=
  ((T : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.range (T - 1), (z (k + 1) - z k) ^ 2

/-- Definitional identity for `rmsdLoadSq`. -/
theorem rmsdLoadSq_def (z : ℕ → ℝ) (T : ℕ) :
    rmsdLoadSq z T = ((T : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.range (T - 1), (z (k + 1) - z k) ^ 2 :=
  rfl

/-- Pointwise evaluation of `rmsdLoadSq`. -/
@[simp, grind =]
lemma rmsdLoadSq_apply (z : ℕ → ℝ) (T : ℕ) :
    rmsdLoadSq z T = ((T : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.range (T - 1), (z (k + 1) - z k) ^ 2 :=
  rfl

/-- Root-mean-square difference `Real.sqrt (rmsdLoadSq z T)` of a load trajectory `z` over `T`
steps. -/
noncomputable def rmsdLoad (z : ℕ → ℝ) (T : ℕ) : ℝ := Real.sqrt (rmsdLoadSq z T)

/-- Definitional identity for `rmsdLoad`. -/
theorem rmsdLoad_def (z : ℕ → ℝ) (T : ℕ) : rmsdLoad z T = Real.sqrt (rmsdLoadSq z T) := rfl

/-- Pointwise evaluation of `rmsdLoad`. -/
@[grind =]
lemma rmsdLoad_apply (z : ℕ → ℝ) (T : ℕ) : rmsdLoad z T = Real.sqrt (rmsdLoadSq z T) := rfl

/-- At `T = 0`, `rmsdLoadSq` evaluates to `0`. -/
@[grind =]
lemma rmsdLoadSq_zero (z : ℕ → ℝ) : rmsdLoadSq z 0 = 0 := by simp [rmsdLoadSq_apply]

/-- At `T = 1`, `rmsdLoadSq` evaluates to `0`. -/
@[grind =]
lemma rmsdLoadSq_one (z : ℕ → ℝ) : rmsdLoadSq z 1 = 0 := by simp [rmsdLoadSq_apply]

/-- At `T = 0`, `rmsdLoad` evaluates to `0`. -/
@[simp, grind =]
lemma rmsdLoad_zero (z : ℕ → ℝ) : rmsdLoad z 0 = 0 := by simp [rmsdLoad_apply]

/-- At `T = 1`, `rmsdLoad` evaluates to `0`. -/
@[simp, grind =]
lemma rmsdLoad_one (z : ℕ → ℝ) : rmsdLoad z 1 = 0 := by simp [rmsdLoad_apply]

/-- For `T = H + 1`, `rmsdLoadSq` simplifies to `(H : ℝ)⁻¹ * ∑ k ∈ Finset.range H, ...`. -/
theorem rmsdLoadSq_succ (z : ℕ → ℝ) (H : ℕ) :
    rmsdLoadSq z (H + 1) = (H : ℝ)⁻¹ * ∑ k ∈ Finset.range H, (z (k + 1) - z k) ^ 2 := by
  simp [rmsdLoadSq_apply]

/-- Mean squared load difference is always nonnegative. -/
theorem rmsdLoadSq_nonneg (z : ℕ → ℝ) (T : ℕ) : 0 ≤ rmsdLoadSq z T := by
  cases T with
  | zero => simp
  | succ n =>
    rw [rmsdLoadSq_succ]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)

/-- Root-mean-square load difference is always nonnegative. -/
theorem rmsdLoad_nonneg (z : ℕ → ℝ) (T : ℕ) : 0 ≤ rmsdLoad z T := Real.sqrt_nonneg _

/-- Squaring `rmsdLoad z T` recovers `rmsdLoadSq z T`. -/
theorem sq_rmsdLoad (z : ℕ → ℝ) (T : ℕ) : (rmsdLoad z T) ^ 2 = rmsdLoadSq z T :=
  Real.sq_sqrt (rmsdLoadSq_nonneg z T)

/-- For `2 ≤ T`, `rmsdLoadSq z T = 0` if and only if `z` is constant on `{0, ..., T - 1}`. -/
theorem rmsdLoadSq_eq_zero_iff {z : ℕ → ℝ} {T : ℕ} (hT : 2 ≤ T) :
    rmsdLoadSq z T = 0 ↔ ∀ k < T, z k = z 0 := by
  have hden : 0 < ((T : ℝ) - 1)⁻¹ := by
    have hT' : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    exact inv_pos.mpr (by linarith)
  rw [rmsdLoadSq_apply, mul_eq_zero, or_iff_right hden.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)]
  constructor
  · intro h k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk1 : k < T - 1 := by omega
      have hsq := h k (Finset.mem_range.mpr hk1)
      have hdiff : z (k + 1) - z k = 0 := sq_eq_zero_iff.mp hsq
      linarith [ih (by omega)]
  · intro h k hk
    have hk' := Finset.mem_range.mp hk
    rw [h (k + 1) (by omega), h k (by omega), sub_self, sq, mul_zero]

/-- For `2 ≤ T`, `rmsdLoad z T = 0` if and only if `z` is constant on `{0, ..., T - 1}`. -/
theorem rmsdLoad_eq_zero_iff {z : ℕ → ℝ} {T : ℕ} (hT : 2 ≤ T) :
    rmsdLoad z T = 0 ↔ ∀ k < T, z k = z 0 := by
  rw [rmsdLoad_apply, Real.sqrt_eq_zero (rmsdLoadSq_nonneg z T), rmsdLoadSq_eq_zero_iff hT]

/-- A constant net load profile has zero RMS difference for every horizon `T`. -/
theorem rmsdLoad_const_eq_zero (c : ℝ) (T : ℕ) : rmsdLoad (fun _ ↦ c) T = 0 := by
  rw [rmsdLoad_apply, rmsdLoadSq_apply]
  simp

/-- Shifting a load profile by a constant preserves `rmsdLoadSq`. -/
theorem rmsdLoadSq_add_const_eq (z : ℕ → ℝ) (c : ℝ) (T : ℕ) :
    rmsdLoadSq (fun k ↦ z k + c) T = rmsdLoadSq z T := by
  simp only [rmsdLoadSq_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Shifting a load profile by adding a constant preserves `rmsdLoad`. -/
theorem rmsdLoad_add_const_eq (z : ℕ → ℝ) (c : ℝ) (T : ℕ) :
    rmsdLoad (fun k ↦ z k + c) T = rmsdLoad z T := by
  simp only [rmsdLoad_apply, rmsdLoadSq_add_const_eq]

/-- Shifting a load profile by subtracting a constant preserves `rmsdLoad`. -/
theorem rmsdLoad_sub_const_eq (z : ℕ → ℝ) (c : ℝ) (T : ℕ) :
    rmsdLoad (fun k ↦ z k - c) T = rmsdLoad z T := by
  simpa only [sub_eq_add_neg] using rmsdLoad_add_const_eq z (-c) T

/-- Ordering `rmsdLoad` is equivalent to ordering `rmsdLoadSq`. -/
theorem rmsdLoad_le_iff_rmsdLoadSq_le (z₁ z₂ : ℕ → ℝ) (T : ℕ) :
    rmsdLoad z₁ T ≤ rmsdLoad z₂ T ↔ rmsdLoadSq z₁ T ≤ rmsdLoadSq z₂ T := by
  simp only [rmsdLoad_apply]
  exact Real.sqrt_le_sqrt_iff (rmsdLoadSq_nonneg z₂ T)

end NetLoadAndRMSD

/-! ### Short-term load-smoothing MPC problem -/

section SmoothingMPC

/-- Finite-horizon state rollout of battery storage starting from `q₀` over step duration `δ`
under power control plan `u : Fin H → ℝ`, padded by `0` beyond `H`. -/
def smoothingRollout (δ q₀ : ℝ) {H : ℕ} (u : Fin H → ℝ) (k : ℕ) : ℝ :=
  cellTrajectory δ q₀ (fun j ↦ if hj : j < H then u ⟨j, hj⟩ else 0) k

/-- Definitional identity for `smoothingRollout`. -/
theorem smoothingRollout_def (δ q₀ : ℝ) {H : ℕ} (u : Fin H → ℝ) (k : ℕ) :
    smoothingRollout δ q₀ u k =
      cellTrajectory δ q₀ (fun j ↦ if hj : j < H then u ⟨j, hj⟩ else 0) k := rfl

/-- Pointwise evaluation of `smoothingRollout`. -/
@[simp, grind =]
lemma smoothingRollout_apply (δ q₀ : ℝ) {H : ℕ} (u : Fin H → ℝ) (k : ℕ) :
    smoothingRollout δ q₀ u k =
      cellTrajectory δ q₀ (fun j ↦ if hj : j < H then u ⟨j, hj⟩ else 0) k := rfl

/-- Initial storage at step `0` of `smoothingRollout` equals `q₀`. -/
@[grind =]
lemma smoothingRollout_zero (δ q₀ : ℝ) {H : ℕ} (u : Fin H → ℝ) :
    smoothingRollout δ q₀ u 0 = q₀ := rfl

/-- One-step recurrence for `smoothingRollout` within the horizon `k < H`. -/
lemma smoothingRollout_succ_lt (δ q₀ : ℝ) {H : ℕ} (u : Fin H → ℝ) {k : ℕ} (hk : k < H) :
    smoothingRollout δ q₀ u (k + 1) = smoothingRollout δ q₀ u k - δ * u ⟨k, hk⟩ := by
  simp [smoothingRollout_apply, hk]

/-- Closed-form expression for `smoothingRollout` at any step `k`. -/
theorem smoothingRollout_closed_form (δ q₀ : ℝ) {H : ℕ} (u : Fin H → ℝ) (k : ℕ) :
    smoothingRollout δ q₀ u k =
      q₀ - δ * ∑ j ∈ Finset.range k, (if hj : j < H then u ⟨j, hj⟩ else 0) := by
  rw [smoothingRollout_apply, cellTrajectory_closed_form]

/-- Terminal storage `smoothingRollout δ q₀ u H` equals `q₀ - δ * ∑ j : Fin H, u j`. -/
theorem smoothingRollout_at_horizon (δ q₀ : ℝ) {H : ℕ} (u : Fin H → ℝ) :
    smoothingRollout δ q₀ u H = q₀ - δ * ∑ j : Fin H, u j := by
  rw [smoothingRollout_closed_form δ q₀ u H]
  congr 2
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ if hj : j < H then u ⟨j, hj⟩ else 0) H]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [j.2]

private lemma smoothingRollout_combo (δ q₀ : ℝ) {H : ℕ} (u₁ u₂ : Fin H → ℝ)
    {a b : ℝ} (hab : a + b = 1) (k : ℕ) :
    smoothingRollout δ q₀ (a • u₁ + b • u₂) k =
      a * smoothingRollout δ q₀ u₁ k + b * smoothingRollout δ q₀ u₂ k := by
  induction k with
  | zero =>
    simp only [smoothingRollout_zero]
    calc q₀ = (a + b) * q₀ := by rw [hab, one_mul]
      _ = a * q₀ + b * q₀ := by ring
  | succ k ih =>
    simp only [smoothingRollout_apply, cellTrajectory_succ] at ih ⊢
    rw [ih]
    by_cases hk : k < H
    · simp only [hk, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [hk, ↓reduceDIte, mul_zero, sub_zero]

/-- Continuous dependence of `smoothingRollout δ q₀ u k` on the control plan `u : Fin H → ℝ`. -/
theorem continuous_smoothingRollout (δ q₀ : ℝ) (H k : ℕ) :
    Continuous (fun u : Fin H → ℝ ↦ smoothingRollout δ q₀ u k) := by
  induction k with
  | zero => simp only [smoothingRollout_zero]; exact continuous_const
  | succ k ih =>
    simp only [smoothingRollout_apply, cellTrajectory_succ] at ih ⊢
    by_cases hk : k < H
    · simp only [hk, ↓reduceDIte]
      exact ih.sub (continuous_const.mul (continuous_apply (⟨k, hk⟩ : Fin H)))
    · simp only [hk, ↓reduceDIte, mul_zero, sub_zero]
      exact ih

/-- Predicted net power `wHat k + u k` (W) at horizon step `k : Fin H`. -/
def smoothingHorizonNet {H : ℕ} (wHat u : Fin H → ℝ) (k : Fin H) : ℝ := wHat k + u k

/-- Definitional identity for `smoothingHorizonNet`. -/
theorem smoothingHorizonNet_def {H : ℕ} (wHat u : Fin H → ℝ) (k : Fin H) :
    smoothingHorizonNet wHat u k = wHat k + u k := rfl

/-- Pointwise evaluation of `smoothingHorizonNet`. -/
@[simp, grind =]
lemma smoothingHorizonNet_apply {H : ℕ} (wHat u : Fin H → ℝ) (k : Fin H) :
    smoothingHorizonNet wHat u k = wHat k + u k := rfl

private lemma smoothingHorizonNet_combo {H : ℕ} (wHat u₁ u₂ : Fin H → ℝ)
    {a b : ℝ} (hab : a + b = 1) (k : Fin H) :
    smoothingHorizonNet wHat (a • u₁ + b • u₂) k =
      a * smoothingHorizonNet wHat u₁ k + b * smoothingHorizonNet wHat u₂ k := by
  simp only [smoothingHorizonNet_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc wHat k + (a * u₁ k + b * u₂ k)
      = (a + b) * wHat k + (a * u₁ k + b * u₂ k) := by rw [hab, one_mul]
    _ = a * (wHat k + u₁ k) + b * (wHat k + u₂ k) := by ring

/-- Feasible set of `H`-step battery charge/discharge plans `u : Fin H → ℝ` satisfying C-rate
limits `|u k| ≤ C * Q₀`, nonnegative net load `0 ≤ wHat k + u k`, and storage bounds
`0 ≤ q_{k+1} ≤ Q₀`. -/
def SmoothingFeasible (δ C Q₀ q₀ : ℝ) (H : ℕ) (wHat : Fin H → ℝ) : Set (Fin H → ℝ) :=
  {u | ∀ k : Fin H,
    |u k| ≤ C * Q₀ ∧ 0 ≤ smoothingHorizonNet wHat u k ∧
      0 ≤ smoothingRollout δ q₀ u (k.1 + 1) ∧ smoothingRollout δ q₀ u (k.1 + 1) ≤ Q₀}

/-- Definitional identity for `SmoothingFeasible`. -/
theorem smoothingFeasible_def (δ C Q₀ q₀ : ℝ) (H : ℕ) (wHat : Fin H → ℝ) :
    SmoothingFeasible δ C Q₀ q₀ H wHat =
      {u | ∀ k : Fin H,
        |u k| ≤ C * Q₀ ∧ 0 ≤ smoothingHorizonNet wHat u k ∧
          0 ≤ smoothingRollout δ q₀ u (k.1 + 1) ∧ smoothingRollout δ q₀ u (k.1 + 1) ≤ Q₀} := rfl

/-- Membership characterization for `SmoothingFeasible`. -/
@[grind =]
lemma mem_smoothingFeasible_iff (δ C Q₀ q₀ : ℝ) (H : ℕ) (wHat u : Fin H → ℝ) :
    u ∈ SmoothingFeasible δ C Q₀ q₀ H wHat ↔
      ∀ k : Fin H,
        |u k| ≤ C * Q₀ ∧ 0 ≤ smoothingHorizonNet wHat u k ∧
          0 ≤ smoothingRollout δ q₀ u (k.1 + 1) ∧ smoothingRollout δ q₀ u (k.1 + 1) ≤ Q₀ :=
  Iff.rfl

/-- The idle plan `0 : Fin H → ℝ` is feasible whenever `0 ≤ C`, `0 ≤ Q₀`, `0 ≤ q₀ ≤ Q₀`, and
all load forecasts `wHat k` are nonnegative. -/
theorem zero_mem_smoothingFeasible {δ C Q₀ q₀ : ℝ} {H : ℕ} {wHat : Fin H → ℝ}
    (hC : 0 ≤ C) (hQ₀ : 0 ≤ Q₀) (hq0 : 0 ≤ q₀) (hqQ : q₀ ≤ Q₀) (hw : ∀ k, 0 ≤ wHat k) :
    (0 : Fin H → ℝ) ∈ SmoothingFeasible δ C Q₀ q₀ H wHat := by
  intro k
  have hroll : ∀ m : ℕ, smoothingRollout δ q₀ (0 : Fin H → ℝ) m = q₀ := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [smoothingRollout_apply, cellTrajectory_succ] at ih ⊢
      rw [ih]
      split_ifs <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using mul_nonneg hC hQ₀
  · simpa [smoothingHorizonNet_apply] using hw k
  · rw [hroll (k.1 + 1)]; exact hq0
  · rw [hroll (k.1 + 1)]; exact hqQ

/-- The feasible set `SmoothingFeasible δ C Q₀ q₀ H wHat` is convex. -/
theorem convex_smoothingFeasible (δ C Q₀ q₀ : ℝ) (H : ℕ) (wHat : Fin H → ℝ) :
    Convex ℝ (SmoothingFeasible δ C Q₀ q₀ H wHat) := by
  rintro u₁ hu₁ u₂ hu₂ a b ha hb hab k
  obtain ⟨habs₁, hnet₁, hq0₁, hqQ₁⟩ := hu₁ k
  obtain ⟨habs₂, hnet₂, hq0₂, hqQ₂⟩ := hu₂ k
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * u₁ k + b * u₂ k|
        ≤ |a * u₁ k| + |b * u₂ k| := abs_add_le _ _
      _ = a * |u₁ k| + b * |u₂ k| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (C * Q₀) + b * (C * Q₀) :=
        add_le_add (mul_le_mul_of_nonneg_left habs₁ ha) (mul_le_mul_of_nonneg_left habs₂ hb)
      _ = C * Q₀ := by rw [← add_mul, hab, one_mul]
  · rw [smoothingHorizonNet_combo wHat u₁ u₂ hab k]
    exact add_nonneg (mul_nonneg ha hnet₁) (mul_nonneg hb hnet₂)
  · rw [smoothingRollout_combo δ q₀ u₁ u₂ hab (k.1 + 1)]
    exact add_nonneg (mul_nonneg ha hq0₁) (mul_nonneg hb hq0₂)
  · rw [smoothingRollout_combo δ q₀ u₁ u₂ hab (k.1 + 1)]
    calc a * smoothingRollout δ q₀ u₁ (k.1 + 1) + b * smoothingRollout δ q₀ u₂ (k.1 + 1)
        ≤ a * Q₀ + b * Q₀ :=
          add_le_add (mul_le_mul_of_nonneg_left hqQ₁ ha) (mul_le_mul_of_nonneg_left hqQ₂ hb)
      _ = Q₀ := by rw [← add_mul, hab, one_mul]

/-- The feasible set `SmoothingFeasible δ C Q₀ q₀ H wHat` is compact in `Fin H → ℝ`. -/
theorem isCompact_smoothingFeasible (δ C Q₀ q₀ : ℝ) (H : ℕ) (wHat : Fin H → ℝ) :
    IsCompact (SmoothingFeasible δ C Q₀ q₀ H wHat) := by
  have hclosed : IsClosed (SmoothingFeasible δ C Q₀ q₀ H wHat) := by
    have hset : SmoothingFeasible δ C Q₀ q₀ H wHat =
        ⋂ k : Fin H,
          ({u : Fin H → ℝ | |u k| ≤ C * Q₀} ∩
            {u : Fin H → ℝ | 0 ≤ smoothingHorizonNet wHat u k} ∩
            {u : Fin H → ℝ | 0 ≤ smoothingRollout δ q₀ u (k.1 + 1)} ∩
            {u : Fin H → ℝ | smoothingRollout δ q₀ u (k.1 + 1) ≤ Q₀}) := by
      ext u
      simp only [mem_smoothingFeasible_iff, Set.mem_iInter, Set.mem_inter_iff,
        Set.mem_ofPred_eq, and_assoc]
    rw [hset]
    refine isClosed_iInter fun k ↦ (((isClosed_le (continuous_abs.comp (continuous_apply k))
      continuous_const).inter (isClosed_le continuous_const
        (continuous_const.add (continuous_apply k)))).inter
      (isClosed_le continuous_const (continuous_smoothingRollout δ q₀ H (k.1 + 1)))).inter
      (isClosed_le (continuous_smoothingRollout δ q₀ H (k.1 + 1)) continuous_const)
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin H ↦ Set.Icc (-(C * Q₀)) (C * Q₀)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hbox.of_isClosed_subset hclosed fun u hu k _ ↦ abs_le.mp (hu k).1

private lemma sq_affine_combo_le {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
        = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (x - y) ^ 2 := by ring
  nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]

private lemma sq_affine_combo_lt {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hxy : x ≠ y) :
    (a * x + b * y) ^ 2 < a * x ^ 2 + b * y ^ 2 := by
  have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
        = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (x - y) ^ 2 := by ring
  have hpos : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  linarith

private noncomputable def smoothingQuadDiff {H : ℕ} (zPrev : ℝ) (wHat u : Fin H → ℝ)
    (k : Fin H) : ℝ :=
  smoothingHorizonNet wHat u k -
    if k.1 = 0 then zPrev else smoothingHorizonNet wHat u ⟨k.1 - 1, by omega⟩

private lemma smoothingQuadDiff_combo {H : ℕ} (zPrev : ℝ) (wHat u₁ u₂ : Fin H → ℝ)
    {a b : ℝ} (hab : a + b = 1) (k : Fin H) :
    smoothingQuadDiff zPrev wHat (a • u₁ + b • u₂) k =
      a * smoothingQuadDiff zPrev wHat u₁ k + b * smoothingQuadDiff zPrev wHat u₂ k := by
  simp only [smoothingQuadDiff]
  by_cases hk : k.1 = 0
  · simp only [hk, ↓reduceIte, smoothingHorizonNet_combo wHat u₁ u₂ hab k]
    calc a * smoothingHorizonNet wHat u₁ k + b * smoothingHorizonNet wHat u₂ k - zPrev
        = a * smoothingHorizonNet wHat u₁ k + b * smoothingHorizonNet wHat u₂ k -
            (a + b) * zPrev := by rw [hab, one_mul]
      _ = a * (smoothingHorizonNet wHat u₁ k - zPrev) +
            b * (smoothingHorizonNet wHat u₂ k - zPrev) := by ring
  · simp only [hk, ↓reduceIte, smoothingHorizonNet_combo wHat u₁ u₂ hab]
    ring

private lemma exists_smoothingQuadDiff_ne_of_ne {H : ℕ} (zPrev : ℝ) (wHat u₁ u₂ : Fin H → ℝ)
    (hne : u₁ ≠ u₂) :
    ∃ k : Fin H, smoothingQuadDiff zPrev wHat u₁ k ≠ smoothingQuadDiff zPrev wHat u₂ k := by
  by_contra hall
  push Not at hall
  have hcoord : ∀ n : ℕ, ∀ hn : n < H, u₁ ⟨n, hn⟩ = u₂ ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 := hall ⟨0, hn⟩
      simp only [smoothingQuadDiff, ↓reduceIte, smoothingHorizonNet_apply] at h0
      linarith
    | succ m ih =>
      intro hn
      have ihm := ih (by omega)
      have hs := hall ⟨m + 1, hn⟩
      simp only [smoothingQuadDiff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, smoothingHorizonNet_apply] at hs
      linarith
  exact hne (funext fun k ↦ hcoord k.1 k.2)

/-- Short-term quadratic smoothness and terminal storage penalty objective in the load-smoothing
MPC problem. -/
noncomputable def smoothingQuadObj (H : ℕ) (zPrev η Q₀ δ q₀ : ℝ)
    (wHat u : Fin H → ℝ) : ℝ :=
  (H : ℝ)⁻¹ *
      ∑ k : Fin H,
        (smoothingHorizonNet wHat u k -
          if k.1 = 0 then zPrev else smoothingHorizonNet wHat u ⟨k.1 - 1, by omega⟩) ^ 2 +
    η * (smoothingRollout δ q₀ u H - Q₀ / 2) ^ 2

/-- Definitional identity for `smoothingQuadObj`. -/
theorem smoothingQuadObj_def (H : ℕ) (zPrev η Q₀ δ q₀ : ℝ) (wHat u : Fin H → ℝ) :
    smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u =
      (H : ℝ)⁻¹ *
          ∑ k : Fin H,
            (smoothingHorizonNet wHat u k -
              if k.1 = 0 then zPrev else smoothingHorizonNet wHat u ⟨k.1 - 1, by omega⟩) ^ 2 +
        η * (smoothingRollout δ q₀ u H - Q₀ / 2) ^ 2 :=
  rfl

/-- Pointwise evaluation of `smoothingQuadObj`. -/
@[grind =]
lemma smoothingQuadObj_apply (H : ℕ) (zPrev η Q₀ δ q₀ : ℝ) (wHat u : Fin H → ℝ) :
    smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u =
      (H : ℝ)⁻¹ *
          ∑ k : Fin H,
            (smoothingHorizonNet wHat u k -
              if k.1 = 0 then zPrev else smoothingHorizonNet wHat u ⟨k.1 - 1, by omega⟩) ^ 2 +
        η * (smoothingRollout δ q₀ u H - Q₀ / 2) ^ 2 :=
  rfl

/-- Nonnegativity of `smoothingQuadObj` when `0 ≤ η`. -/
theorem smoothingQuadObj_nonneg (H : ℕ) (zPrev : ℝ) {η : ℝ} (hη : 0 ≤ η) (Q₀ δ q₀ : ℝ)
    (wHat u : Fin H → ℝ) :
    0 ≤ smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u := by
  rw [smoothingQuadObj_apply]
  refine add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg H))
    (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)) (mul_nonneg hη (sq_nonneg _))

private lemma continuous_sum_univ {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

/-- Continuity of `smoothingQuadObj` in the control plan `u : Fin H → ℝ`. -/
theorem continuous_smoothingQuadObj (H : ℕ) (zPrev η Q₀ δ q₀ : ℝ) (wHat : Fin H → ℝ) :
    Continuous (smoothingQuadObj H zPrev η Q₀ δ q₀ wHat) := by
  unfold smoothingQuadObj
  refine Continuous.add ?_ ?_
  · refine continuous_const.mul (continuous_sum_univ _ fun k ↦ ?_)
    by_cases hk : k.1 = 0
    · simp only [hk, ↓reduceIte, smoothingHorizonNet_apply]
      exact ((continuous_const.add (continuous_apply k)).sub continuous_const).pow 2
    · simp only [hk, ↓reduceIte, smoothingHorizonNet_apply]
      exact ((continuous_const.add (continuous_apply k)).sub
        (continuous_const.add (continuous_apply (⟨k.1 - 1, by omega⟩ : Fin H)))).pow 2
  · exact continuous_const.mul
      (((continuous_smoothingRollout δ q₀ H H).sub continuous_const).pow 2)

/-- Short-term average linearized battery aging objective
`(H : ℝ)⁻¹ * ∑ k, approxAgingRate μ ν Q₀ (u k)` over horizon `H`. -/
noncomputable def smoothingAgingObj (H : ℕ) (μ ν Q₀ : ℝ) (u : Fin H → ℝ) : ℝ :=
  (H : ℝ)⁻¹ * ∑ k : Fin H, approxAgingRate μ ν Q₀ (u k)

/-- Definitional identity for `smoothingAgingObj`. -/
theorem smoothingAgingObj_def (H : ℕ) (μ ν Q₀ : ℝ) (u : Fin H → ℝ) :
    smoothingAgingObj H μ ν Q₀ u = (H : ℝ)⁻¹ * ∑ k : Fin H, approxAgingRate μ ν Q₀ (u k) :=
  rfl

/-- Pointwise evaluation of `smoothingAgingObj`. -/
@[grind =]
lemma smoothingAgingObj_apply (H : ℕ) (μ ν Q₀ : ℝ) (u : Fin H → ℝ) :
    smoothingAgingObj H μ ν Q₀ u = (H : ℝ)⁻¹ * ∑ k : Fin H, approxAgingRate μ ν Q₀ (u k) :=
  rfl

/-- Nonnegativity of `smoothingAgingObj` when `0 ≤ μ` and `0 ≤ 1 + ν * (Q₀ / 2)`. -/
theorem smoothingAgingObj_nonneg (H : ℕ) {μ ν Q₀ : ℝ} (hμ : 0 ≤ μ) (hνQ : 0 ≤ 1 + ν * (Q₀ / 2))
    (u : Fin H → ℝ) :
    0 ≤ smoothingAgingObj H μ ν Q₀ u := by
  rw [smoothingAgingObj_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg H))
    (Finset.sum_nonneg fun k _ ↦ approxAgingRate_nonneg hμ hνQ (u k))

/-- Continuity of `smoothingAgingObj` in the control plan `u : Fin H → ℝ`. -/
theorem continuous_smoothingAgingObj (H : ℕ) (μ ν Q₀ : ℝ) :
    Continuous (smoothingAgingObj H μ ν Q₀) := by
  unfold smoothingAgingObj
  refine continuous_const.mul (continuous_sum_univ _ fun k ↦ ?_)
  simp only [approxAgingRate_apply]
  exact continuous_const.mul (continuous_abs.comp (continuous_apply k))

/-- Combined load-smoothing MPC objective `smoothingQuadObj + γ * smoothingAgingObj`. -/
noncomputable def smoothingMpcObj (H : ℕ) (zPrev η Q₀ δ q₀ γ μ ν : ℝ)
    (wHat u : Fin H → ℝ) : ℝ :=
  smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u + γ * smoothingAgingObj H μ ν Q₀ u

/-- Definitional identity for `smoothingMpcObj`. -/
theorem smoothingMpcObj_def (H : ℕ) (zPrev η Q₀ δ q₀ γ μ ν : ℝ) (wHat u : Fin H → ℝ) :
    smoothingMpcObj H zPrev η Q₀ δ q₀ γ μ ν wHat u =
      smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u + γ * smoothingAgingObj H μ ν Q₀ u :=
  rfl

/-- Pointwise evaluation of `smoothingMpcObj`. -/
@[grind =]
lemma smoothingMpcObj_apply (H : ℕ) (zPrev η Q₀ δ q₀ γ μ ν : ℝ) (wHat u : Fin H → ℝ) :
    smoothingMpcObj H zPrev η Q₀ δ q₀ γ μ ν wHat u =
      smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u + γ * smoothingAgingObj H μ ν Q₀ u :=
  rfl

/-- Continuity of `smoothingMpcObj` in the control plan `u : Fin H → ℝ`. -/
theorem continuous_smoothingMpcObj (H : ℕ) (zPrev η Q₀ δ q₀ γ μ ν : ℝ) (wHat : Fin H → ℝ) :
    Continuous (smoothingMpcObj H zPrev η Q₀ δ q₀ γ μ ν wHat) :=
  (continuous_smoothingQuadObj H zPrev η Q₀ δ q₀ wHat).add
    (continuous_const.mul (continuous_smoothingAgingObj H μ ν Q₀))

/-- Global convexity of `smoothingQuadObj` when `0 ≤ η`. -/
theorem convexOn_smoothingQuadObj (H : ℕ) (zPrev : ℝ) {η : ℝ} (hη : 0 ≤ η) (Q₀ δ q₀ : ℝ)
    (wHat : Fin H → ℝ) :
    ConvexOn ℝ Set.univ (smoothingQuadObj H zPrev η Q₀ δ q₀ wHat) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smoothingQuadObj_apply, smul_eq_mul]
  have hdiff : ∀ k : Fin H,
      (smoothingQuadDiff zPrev wHat (a • u₁ + b • u₂) k) ^ 2 ≤
        a * (smoothingQuadDiff zPrev wHat u₁ k) ^ 2 +
          b * (smoothingQuadDiff zPrev wHat u₂ k) ^ 2 := fun k ↦ by
    rw [smoothingQuadDiff_combo zPrev wHat u₁ u₂ hab k]
    exact sq_affine_combo_le ha hb hab
  have hsum : ∑ k : Fin H, (smoothingQuadDiff zPrev wHat (a • u₁ + b • u₂) k) ^ 2 ≤
      a * ∑ k : Fin H, (smoothingQuadDiff zPrev wHat u₁ k) ^ 2 +
        b * ∑ k : Fin H, (smoothingQuadDiff zPrev wHat u₂ k) ^ 2 := by
    calc ∑ k : Fin H, (smoothingQuadDiff zPrev wHat (a • u₁ + b • u₂) k) ^ 2
        ≤ ∑ k : Fin H, (a * (smoothingQuadDiff zPrev wHat u₁ k) ^ 2 +
            b * (smoothingQuadDiff zPrev wHat u₂ k) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hdiff k
      _ = a * ∑ k : Fin H, (smoothingQuadDiff zPrev wHat u₁ k) ^ 2 +
            b * ∑ k : Fin H, (smoothingQuadDiff zPrev wHat u₂ k) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hterm : (smoothingRollout δ q₀ (a • u₁ + b • u₂) H - Q₀ / 2) ^ 2 ≤
      a * (smoothingRollout δ q₀ u₁ H - Q₀ / 2) ^ 2 +
        b * (smoothingRollout δ q₀ u₂ H - Q₀ / 2) ^ 2 := by
    have hcombo : smoothingRollout δ q₀ (a • u₁ + b • u₂) H - Q₀ / 2 =
        a * (smoothingRollout δ q₀ u₁ H - Q₀ / 2) +
          b * (smoothingRollout δ q₀ u₂ H - Q₀ / 2) := by
      rw [smoothingRollout_combo δ q₀ u₁ u₂ hab H]
      calc a * smoothingRollout δ q₀ u₁ H + b * smoothingRollout δ q₀ u₂ H - Q₀ / 2
          = a * smoothingRollout δ q₀ u₁ H + b * smoothingRollout δ q₀ u₂ H -
              (a + b) * (Q₀ / 2) := by rw [hab, one_mul]
        _ = a * (smoothingRollout δ q₀ u₁ H - Q₀ / 2) +
              b * (smoothingRollout δ q₀ u₂ H - Q₀ / 2) := by ring
    rw [hcombo]
    exact sq_affine_combo_le ha hb hab
  have hH_nn : 0 ≤ (H : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg H)
  have hpart1 := mul_le_mul_of_nonneg_left hsum hH_nn
  have hpart2 := mul_le_mul_of_nonneg_left hterm hη
  change (H : ℝ)⁻¹ * ∑ k : Fin H, (smoothingQuadDiff zPrev wHat (a • u₁ + b • u₂) k) ^ 2 +
      η * (smoothingRollout δ q₀ (a • u₁ + b • u₂) H - Q₀ / 2) ^ 2 ≤
    a * ((H : ℝ)⁻¹ * ∑ k : Fin H, (smoothingQuadDiff zPrev wHat u₁ k) ^ 2 +
        η * (smoothingRollout δ q₀ u₁ H - Q₀ / 2) ^ 2) +
      b * ((H : ℝ)⁻¹ * ∑ k : Fin H, (smoothingQuadDiff zPrev wHat u₂ k) ^ 2 +
        η * (smoothingRollout δ q₀ u₂ H - Q₀ / 2) ^ 2)
  linarith

/-- Strict global convexity of `smoothingQuadObj` when `0 < H` and `0 ≤ η`. -/
theorem strictConvexOn_smoothingQuadObj {H : ℕ} (hH : 0 < H) (zPrev : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (Q₀ δ q₀ : ℝ) (wHat : Fin H → ℝ) :
    StrictConvexOn ℝ Set.univ (smoothingQuadObj H zPrev η Q₀ δ q₀ wHat) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ hne a b ha hb hab ↦ ?_⟩
  simp only [smoothingQuadObj_apply, smul_eq_mul]
  obtain ⟨k₀, hk₀⟩ := exists_smoothingQuadDiff_ne_of_ne zPrev wHat u₁ u₂ hne
  have hdiff_le : ∀ k : Fin H,
      (smoothingQuadDiff zPrev wHat (a • u₁ + b • u₂) k) ^ 2 ≤
        a * (smoothingQuadDiff zPrev wHat u₁ k) ^ 2 +
          b * (smoothingQuadDiff zPrev wHat u₂ k) ^ 2 := fun k ↦ by
    rw [smoothingQuadDiff_combo zPrev wHat u₁ u₂ hab k]
    exact sq_affine_combo_le ha.le hb.le hab
  have hdiff_lt :
      (smoothingQuadDiff zPrev wHat (a • u₁ + b • u₂) k₀) ^ 2 <
        a * (smoothingQuadDiff zPrev wHat u₁ k₀) ^ 2 +
          b * (smoothingQuadDiff zPrev wHat u₂ k₀) ^ 2 := by
    rw [smoothingQuadDiff_combo zPrev wHat u₁ u₂ hab k₀]
    exact sq_affine_combo_lt ha hb hab hk₀
  have hsum_lt : ∑ k : Fin H, (smoothingQuadDiff zPrev wHat (a • u₁ + b • u₂) k) ^ 2 <
      a * ∑ k : Fin H, (smoothingQuadDiff zPrev wHat u₁ k) ^ 2 +
        b * ∑ k : Fin H, (smoothingQuadDiff zPrev wHat u₂ k) ^ 2 := by
    have hlt := Finset.sum_lt_sum (fun k _ ↦ hdiff_le k) ⟨k₀, Finset.mem_univ k₀, hdiff_lt⟩
    calc ∑ k : Fin H, (smoothingQuadDiff zPrev wHat (a • u₁ + b • u₂) k) ^ 2
        < ∑ k : Fin H, (a * (smoothingQuadDiff zPrev wHat u₁ k) ^ 2 +
            b * (smoothingQuadDiff zPrev wHat u₂ k) ^ 2) := hlt
      _ = a * ∑ k : Fin H, (smoothingQuadDiff zPrev wHat u₁ k) ^ 2 +
            b * ∑ k : Fin H, (smoothingQuadDiff zPrev wHat u₂ k) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hterm : (smoothingRollout δ q₀ (a • u₁ + b • u₂) H - Q₀ / 2) ^ 2 ≤
      a * (smoothingRollout δ q₀ u₁ H - Q₀ / 2) ^ 2 +
        b * (smoothingRollout δ q₀ u₂ H - Q₀ / 2) ^ 2 := by
    have hcombo : smoothingRollout δ q₀ (a • u₁ + b • u₂) H - Q₀ / 2 =
        a * (smoothingRollout δ q₀ u₁ H - Q₀ / 2) +
          b * (smoothingRollout δ q₀ u₂ H - Q₀ / 2) := by
      rw [smoothingRollout_combo δ q₀ u₁ u₂ hab H]
      calc a * smoothingRollout δ q₀ u₁ H + b * smoothingRollout δ q₀ u₂ H - Q₀ / 2
          = a * smoothingRollout δ q₀ u₁ H + b * smoothingRollout δ q₀ u₂ H -
              (a + b) * (Q₀ / 2) := by rw [hab, one_mul]
        _ = a * (smoothingRollout δ q₀ u₁ H - Q₀ / 2) +
              b * (smoothingRollout δ q₀ u₂ H - Q₀ / 2) := by ring
    rw [hcombo]
    exact sq_affine_combo_le ha.le hb.le hab
  have hH_pos : 0 < (H : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hH)
  have hpart1 := mul_lt_mul_of_pos_left hsum_lt hH_pos
  have hpart2 := mul_le_mul_of_nonneg_left hterm hη
  change (H : ℝ)⁻¹ * ∑ k : Fin H, (smoothingQuadDiff zPrev wHat (a • u₁ + b • u₂) k) ^ 2 +
      η * (smoothingRollout δ q₀ (a • u₁ + b • u₂) H - Q₀ / 2) ^ 2 <
    a * ((H : ℝ)⁻¹ * ∑ k : Fin H, (smoothingQuadDiff zPrev wHat u₁ k) ^ 2 +
        η * (smoothingRollout δ q₀ u₁ H - Q₀ / 2) ^ 2) +
      b * ((H : ℝ)⁻¹ * ∑ k : Fin H, (smoothingQuadDiff zPrev wHat u₂ k) ^ 2 +
        η * (smoothingRollout δ q₀ u₂ H - Q₀ / 2) ^ 2)
  linarith

/-- Global convexity of `smoothingAgingObj` when `0 ≤ μ` and `0 ≤ 1 + ν * (Q₀ / 2)`. -/
theorem convexOn_smoothingAgingObj (H : ℕ) {μ ν Q₀ : ℝ} (hμ : 0 ≤ μ)
    (hνQ : 0 ≤ 1 + ν * (Q₀ / 2)) :
    ConvexOn ℝ Set.univ (smoothingAgingObj H μ ν Q₀) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smoothingAgingObj_apply, smul_eq_mul]
  have hcoord : ∀ k : Fin H,
      approxAgingRate μ ν Q₀ ((a • u₁ + b • u₂) k) ≤
        a * approxAgingRate μ ν Q₀ (u₁ k) + b * approxAgingRate μ ν Q₀ (u₂ k) := fun k ↦
    (convexOn_approxAgingRate hμ hνQ).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hsum : ∑ k : Fin H, approxAgingRate μ ν Q₀ ((a • u₁ + b • u₂) k) ≤
      a * ∑ k : Fin H, approxAgingRate μ ν Q₀ (u₁ k) +
        b * ∑ k : Fin H, approxAgingRate μ ν Q₀ (u₂ k) := by
    calc ∑ k : Fin H, approxAgingRate μ ν Q₀ ((a • u₁ + b • u₂) k)
        ≤ ∑ k : Fin H, (a * approxAgingRate μ ν Q₀ (u₁ k) +
            b * approxAgingRate μ ν Q₀ (u₂ k)) := Finset.sum_le_sum fun k _ ↦ hcoord k
      _ = a * ∑ k : Fin H, approxAgingRate μ ν Q₀ (u₁ k) +
            b * ∑ k : Fin H, approxAgingRate μ ν Q₀ (u₂ k) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hH_nn : 0 ≤ (H : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg H)
  have hmul := mul_le_mul_of_nonneg_left hsum hH_nn
  linarith

/-- Global convexity of `smoothingMpcObj` when `0 ≤ η`, `0 ≤ γ`, `0 ≤ μ`, and
`0 ≤ 1 + ν * (Q₀ / 2)`. -/
theorem convexOn_smoothingMpcObj (H : ℕ) (zPrev : ℝ) {η : ℝ} (hη : 0 ≤ η) (Q₀ δ q₀ : ℝ)
    {γ μ ν : ℝ} (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hνQ : 0 ≤ 1 + ν * (Q₀ / 2)) (wHat : Fin H → ℝ) :
    ConvexOn ℝ Set.univ (smoothingMpcObj H zPrev η Q₀ δ q₀ γ μ ν wHat) :=
  (convexOn_smoothingQuadObj H zPrev hη Q₀ δ q₀ wHat).add
    ((convexOn_smoothingAgingObj H hμ hνQ).smul hγ)

/-- Strict global convexity of `smoothingMpcObj` when `0 < H`, `0 ≤ η`, `0 ≤ γ`, `0 ≤ μ`, and
`0 ≤ 1 + ν * (Q₀ / 2)`. -/
theorem strictConvexOn_smoothingMpcObj {H : ℕ} (hH : 0 < H) (zPrev : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (Q₀ δ q₀ : ℝ) {γ μ ν : ℝ} (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hνQ : 0 ≤ 1 + ν * (Q₀ / 2))
    (wHat : Fin H → ℝ) :
    StrictConvexOn ℝ Set.univ (smoothingMpcObj H zPrev η Q₀ δ q₀ γ μ ν wHat) :=
  (strictConvexOn_smoothingQuadObj hH zPrev hη Q₀ δ q₀ wHat).add_convexOn
    ((convexOn_smoothingAgingObj H hμ hνQ).smul hγ)

/-- Existence and uniqueness of the optimal load-smoothing MPC plan over any nonempty feasible
set `SmoothingFeasible δ C Q₀ q₀ H wHat`. -/
theorem existsUnique_isMinOn_smoothingMpcObj {H : ℕ} (hH : 0 < H) {zPrev η Q₀ δ q₀ γ μ ν C : ℝ}
    (hη : 0 ≤ η) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hνQ : 0 ≤ 1 + ν * (Q₀ / 2))
    {wHat : Fin H → ℝ} (hne : (SmoothingFeasible δ C Q₀ q₀ H wHat).Nonempty) :
    ∃! uStar : Fin H → ℝ,
      uStar ∈ SmoothingFeasible δ C Q₀ q₀ H wHat ∧
        IsMinOn (smoothingMpcObj H zPrev η Q₀ δ q₀ γ μ ν wHat)
          (SmoothingFeasible δ C Q₀ q₀ H wHat) uStar := by
  let S := SmoothingFeasible δ C Q₀ q₀ H wHat
  let f := smoothingMpcObj H zPrev η Q₀ δ q₀ γ μ ν wHat
  obtain ⟨uStar, huStar, hmin⟩ := (isCompact_smoothingFeasible δ C Q₀ q₀ H wHat).exists_isMinOn
    hne (continuous_smoothingMpcObj H zPrev η Q₀ δ q₀ γ μ ν wHat).continuousOn
  refine ⟨uStar, ⟨huStar, hmin⟩, fun u₂ ⟨hu₂, hmin₂⟩ ↦ ?_⟩
  by_contra hne_u
  have hmid_mem : ((1 / 2 : ℝ) • u₂ + (1 / 2 : ℝ) • uStar) ∈ S :=
    convex_smoothingFeasible δ C Q₀ q₀ H wHat hu₂ huStar (by norm_num) (by norm_num) (by norm_num)
  have hsc_fun := (strictConvexOn_smoothingMpcObj hH zPrev hη Q₀ δ q₀ hγ hμ hνQ wHat).2
  have hsc := hsc_fun (Set.mem_univ u₂) (Set.mem_univ uStar) hne_u
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hle₁ : f uStar ≤ f ((1 / 2 : ℝ) • u₂ + (1 / 2 : ℝ) • uStar) := hmin hmid_mem
  have heq : f u₂ = f uStar := le_antisymm (hmin₂ huStar) (hmin hu₂)
  change f ((1 / 2 : ℝ) • u₂ + (1 / 2 : ℝ) • uStar) < (1 / 2 : ℝ) * f u₂ + (1 / 2 : ℝ) * f uStar
    at hsc
  linarith

/-- Existence and uniqueness of the optimal load-smoothing MPC plan under standard nonnegativity
hypotheses `0 ≤ C`, `0 ≤ Q₀`, `0 ≤ q₀ ≤ Q₀`, and `∀ k, 0 ≤ wHat k`. -/
theorem existsUnique_isMinOn_smoothingMpcObj_of_nonneg {H : ℕ} (hH : 0 < H)
    {zPrev η Q₀ δ q₀ γ μ ν C : ℝ} (hη : 0 ≤ η) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ)
    (hνQ : 0 ≤ 1 + ν * (Q₀ / 2)) (hC : 0 ≤ C) (hQ₀ : 0 ≤ Q₀) (hq0 : 0 ≤ q₀) (hqQ : q₀ ≤ Q₀)
    {wHat : Fin H → ℝ} (hw : ∀ k, 0 ≤ wHat k) :
    ∃! uStar : Fin H → ℝ,
      uStar ∈ SmoothingFeasible δ C Q₀ q₀ H wHat ∧
        IsMinOn (smoothingMpcObj H zPrev η Q₀ δ q₀ γ μ ν wHat)
          (SmoothingFeasible δ C Q₀ q₀ H wHat) uStar :=
  existsUnique_isMinOn_smoothingMpcObj hH hη hγ hμ hνQ
    ⟨0, zero_mem_smoothingFeasible hC hQ₀ hq0 hqQ hw⟩

/-- Extended `(H + 1)`-step net load sequence `zPrev, wHat 0 + u 0, ..., wHat (H - 1) + u (H - 1)`
padded by `0` for `k > H`. -/
def smoothingHorizonSeq {H : ℕ} (zPrev : ℝ) (wHat u : Fin H → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then zPrev
  else if hk : k - 1 < H then smoothingHorizonNet wHat u ⟨k - 1, hk⟩
  else 0

/-- Definitional identity for `smoothingHorizonSeq`. -/
theorem smoothingHorizonSeq_def {H : ℕ} (zPrev : ℝ) (wHat u : Fin H → ℝ) (k : ℕ) :
    smoothingHorizonSeq zPrev wHat u k =
      if k = 0 then zPrev
      else if hk : k - 1 < H then smoothingHorizonNet wHat u ⟨k - 1, hk⟩
      else 0 :=
  rfl

/-- Initial value `zPrev` of `smoothingHorizonSeq` at index `0`. -/
@[simp, grind =]
lemma smoothingHorizonSeq_zero {H : ℕ} (zPrev : ℝ) (wHat u : Fin H → ℝ) :
    smoothingHorizonSeq zPrev wHat u 0 = zPrev := rfl

/-- Evaluation of `smoothingHorizonSeq` at successor index `k + 1` with `k < H`. -/
@[simp, grind =]
lemma smoothingHorizonSeq_succ_lt {H : ℕ} (zPrev : ℝ) (wHat u : Fin H → ℝ) {k : ℕ}
    (hk : k < H) :
    smoothingHorizonSeq zPrev wHat u (k + 1) = wHat ⟨k, hk⟩ + u ⟨k, hk⟩ := by
  simp [smoothingHorizonSeq, hk]

/-- When `η = 0`, `smoothingQuadObj` equals `rmsdLoadSq` of `smoothingHorizonSeq` over `H + 1`
steps. -/
theorem smoothingQuadObj_eta_zero_eq_rmsdLoadSq (H : ℕ) (zPrev Q₀ δ q₀ : ℝ)
    (wHat u : Fin H → ℝ) :
    smoothingQuadObj H zPrev 0 Q₀ δ q₀ wHat u =
      rmsdLoadSq (smoothingHorizonSeq zPrev wHat u) (H + 1) := by
  rw [smoothingQuadObj_apply, zero_mul, add_zero, rmsdLoadSq_succ]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (smoothingHorizonSeq zPrev wHat u (j + 1) -
    smoothingHorizonSeq zPrev wHat u j) ^ 2) H]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smoothingHorizonSeq_succ_lt zPrev wHat u k.2, smoothingHorizonNet_apply]
  by_cases hk : k.1 = 0
  · simp only [hk, ↓reduceIte, smoothingHorizonSeq_zero]
    congr 2
    exact congrArg (fun j ↦ wHat j + u j) (Fin.ext hk)
  · simp only [hk, ↓reduceIte]
    have hlt : k.1 - 1 < H := by omega
    have hprev : smoothingHorizonSeq zPrev wHat u k.1 =
        wHat ⟨k.1 - 1, hlt⟩ + u ⟨k.1 - 1, hlt⟩ := by
      simp only [smoothingHorizonSeq, hk, ↓reduceIte, hlt, ↓reduceDIte, smoothingHorizonNet_apply]
    rw [hprev, smoothingHorizonNet_apply]

/-- Bi-objective criterion vector `(smoothingQuadObj, smoothingAgingObj)` on `Fin 2 → ℝ` for the
load-smoothing MPC problem. -/
noncomputable def smoothingBiObj (H : ℕ) (zPrev η Q₀ δ q₀ μ ν : ℝ) (wHat u : Fin H → ℝ) :
    Fin 2 → ℝ :=
  ![smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u, smoothingAgingObj H μ ν Q₀ u]

/-- Definitional identity for `smoothingBiObj`. -/
theorem smoothingBiObj_def (H : ℕ) (zPrev η Q₀ δ q₀ μ ν : ℝ) (wHat u : Fin H → ℝ) :
    smoothingBiObj H zPrev η Q₀ δ q₀ μ ν wHat u =
      ![smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u, smoothingAgingObj H μ ν Q₀ u] :=
  rfl

/-- First component of `smoothingBiObj` is `smoothingQuadObj`. -/
@[simp, grind =]
lemma smoothingBiObj_zero (H : ℕ) (zPrev η Q₀ δ q₀ μ ν : ℝ) (wHat u : Fin H → ℝ) :
    smoothingBiObj H zPrev η Q₀ δ q₀ μ ν wHat u 0 =
      smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u :=
  rfl

/-- Second component of `smoothingBiObj` is `smoothingAgingObj`. -/
@[simp, grind =]
lemma smoothingBiObj_one (H : ℕ) (zPrev η Q₀ δ q₀ μ ν : ℝ) (wHat u : Fin H → ℝ) :
    smoothingBiObj H zPrev η Q₀ δ q₀ μ ν wHat u 1 = smoothingAgingObj H μ ν Q₀ u :=
  rfl

/-- Weighted-sum scalarization of `smoothingBiObj` with weights `![1, γ]` equals
`smoothingMpcObj`. -/
theorem weightedObj_smoothingBiObj_eq (H : ℕ) (zPrev η Q₀ δ q₀ γ μ ν : ℝ)
    (wHat u : Fin H → ℝ) :
    Multiobjective.weightedObj ![1, γ] (smoothingBiObj H zPrev η Q₀ δ q₀ μ ν wHat) u =
      smoothingMpcObj H zPrev η Q₀ δ q₀ γ μ ν wHat u := by
  simp [smoothingMpcObj_apply]

/-- For `γ > 0`, any feasible minimizer of `smoothingMpcObj` is Geoffrion properly efficient for
the bi-objective criterion `(smoothingQuadObj, smoothingAgingObj)`. -/
theorem smoothingMpcMinimizer_isGeoffrionProperlyEfficient {H : ℕ}
    {zPrev η Q₀ δ q₀ γ μ ν C : ℝ} {wHat uStar : Fin H → ℝ} (hγ : 0 < γ)
    (huStar : uStar ∈ SmoothingFeasible δ C Q₀ q₀ H wHat)
    (hmin : IsMinOn (smoothingMpcObj H zPrev η Q₀ δ q₀ γ μ ν wHat)
      (SmoothingFeasible δ C Q₀ q₀ H wHat) uStar) :
    Multiobjective.IsGeoffrionProperlyEfficient (SmoothingFeasible δ C Q₀ q₀ H wHat)
      (smoothingBiObj H zPrev η Q₀ δ q₀ μ ν wHat) uStar := by
  refine Multiobjective.isGeoffrionProperlyEfficient_of_isMinOn_weightedObj (w := ![1, γ])
    huStar (fun i ↦ by fin_cases i <;> [exact zero_lt_one; exact hγ]) ?_
  simp only [isMinOn_iff, weightedObj_smoothingBiObj_eq]
  exact hmin

/-- For `γ > 0`, any feasible minimizer of `smoothingMpcObj` is Pareto efficient for
`(smoothingQuadObj, smoothingAgingObj)`. -/
theorem smoothingMpcMinimizer_isEfficient {H : ℕ} {zPrev η Q₀ δ q₀ γ μ ν C : ℝ}
    {wHat uStar : Fin H → ℝ} (hγ : 0 < γ)
    (huStar : uStar ∈ SmoothingFeasible δ C Q₀ q₀ H wHat)
    (hmin : IsMinOn (smoothingMpcObj H zPrev η Q₀ δ q₀ γ μ ν wHat)
      (SmoothingFeasible δ C Q₀ q₀ H wHat) uStar) :
    Multiobjective.IsEfficient (SmoothingFeasible δ C Q₀ q₀ H wHat)
      (smoothingBiObj H zPrev η Q₀ δ q₀ μ ν wHat) uStar :=
  (smoothingMpcMinimizer_isGeoffrionProperlyEfficient hγ huStar hmin).isEfficient

/-- Even for `γ = 0`, uniqueness of the minimizer under `0 < H`, `0 ≤ η`, `0 ≤ μ`,
`0 ≤ 1 + ν * (Q₀ / 2)` guarantees Pareto efficiency of the feasible minimizer. -/
theorem smoothingMpcMinimizer_isEfficient_of_nonneg {H : ℕ} (hH : 0 < H)
    {zPrev η Q₀ δ q₀ γ μ ν C : ℝ} {wHat uStar : Fin H → ℝ}
    (hη : 0 ≤ η) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hνQ : 0 ≤ 1 + ν * (Q₀ / 2))
    (huStar : uStar ∈ SmoothingFeasible δ C Q₀ q₀ H wHat)
    (hmin : IsMinOn (smoothingMpcObj H zPrev η Q₀ δ q₀ γ μ ν wHat)
      (SmoothingFeasible δ C Q₀ q₀ H wHat) uStar) :
    Multiobjective.IsEfficient (SmoothingFeasible δ C Q₀ q₀ H wHat)
      (smoothingBiObj H zPrev η Q₀ δ q₀ μ ν wHat) uStar := by
  refine Multiobjective.isEfficient_of_unique_isMinOn_weightedObj (w := ![1, γ]) huStar
    (fun i ↦ by fin_cases i <;> [exact zero_le_one; exact hγ])
    (fun u hu ↦ by
      simp only [weightedObj_smoothingBiObj_eq]
      exact hmin hu)
    (fun u hu humin ↦ ?_)
  obtain ⟨u₀, ⟨_, hmin₀⟩, huniq⟩ := existsUnique_isMinOn_smoothingMpcObj (C := C)
    hH hη hγ hμ hνQ ⟨uStar, huStar⟩
  have hu_min : IsMinOn (smoothingMpcObj H zPrev η Q₀ δ q₀ γ μ ν wHat)
      (SmoothingFeasible δ C Q₀ q₀ H wHat) u := fun v hv ↦ by
    simpa only [weightedObj_smoothingBiObj_eq] using humin hv
  exact (huniq u ⟨hu, hu_min⟩).trans (huniq uStar ⟨huStar, hmin⟩).symm

/-- **Monotone trade-off theorem**: increasing the aging penalty `0 ≤ γ₁ < γ₂` between MPC
minimizers `u₁` and `u₂` monotonically decreases the approximate aging rate `smoothingAgingObj`
while monotonically increasing the load-roughness / terminal-storage quadratic cost
`smoothingQuadObj`. -/
theorem smoothingMpc_tradeoff_mono {H : ℕ} {zPrev η Q₀ δ q₀ γ₁ γ₂ μ ν C : ℝ}
    {wHat u₁ u₂ : Fin H → ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂)
    (hu₁ : u₁ ∈ SmoothingFeasible δ C Q₀ q₀ H wHat)
    (hu₂ : u₂ ∈ SmoothingFeasible δ C Q₀ q₀ H wHat)
    (hmin₁ : IsMinOn (smoothingMpcObj H zPrev η Q₀ δ q₀ γ₁ μ ν wHat)
      (SmoothingFeasible δ C Q₀ q₀ H wHat) u₁)
    (hmin₂ : IsMinOn (smoothingMpcObj H zPrev η Q₀ δ q₀ γ₂ μ ν wHat)
      (SmoothingFeasible δ C Q₀ q₀ H wHat) u₂) :
    smoothingAgingObj H μ ν Q₀ u₂ ≤ smoothingAgingObj H μ ν Q₀ u₁ ∧
      smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u₁ ≤
        smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u₂ := by
  have hle₁ : smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u₁ +
      γ₁ * smoothingAgingObj H μ ν Q₀ u₁ ≤
      smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u₂ +
      γ₁ * smoothingAgingObj H μ ν Q₀ u₂ := hmin₁ hu₂
  have hle₂ : smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u₂ +
      γ₂ * smoothingAgingObj H μ ν Q₀ u₂ ≤
      smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u₁ +
      γ₂ * smoothingAgingObj H μ ν Q₀ u₁ := hmin₂ hu₁
  have hdiff_le : (γ₂ - γ₁) *
      (smoothingAgingObj H μ ν Q₀ u₂ - smoothingAgingObj H μ ν Q₀ u₁) ≤ 0 := by
    have hid : (γ₂ - γ₁) *
        (smoothingAgingObj H μ ν Q₀ u₂ - smoothingAgingObj H μ ν Q₀ u₁) =
        (smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u₁ + γ₁ * smoothingAgingObj H μ ν Q₀ u₁ -
          (smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u₂ + γ₁ * smoothingAgingObj H μ ν Q₀ u₂)) +
        (smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u₂ + γ₂ * smoothingAgingObj H μ ν Q₀ u₂ -
          (smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u₁ + γ₂ * smoothingAgingObj H μ ν Q₀ u₁)) := by
      ring
    linarith
  have haging : smoothingAgingObj H μ ν Q₀ u₂ ≤ smoothingAgingObj H μ ν Q₀ u₁ := by
    nlinarith [sub_pos.mpr hγ]
  have hquad : smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u₁ ≤
      smoothingQuadObj H zPrev η Q₀ δ q₀ wHat u₂ := by
    have hmul : γ₁ * smoothingAgingObj H μ ν Q₀ u₂ ≤ γ₁ * smoothingAgingObj H μ ν Q₀ u₁ :=
      mul_le_mul_of_nonneg_left haging hγ₁
    linarith
  exact ⟨haging, hquad⟩

/-- Increasing the aging penalty `0 ≤ γ₁ < γ₂` reduces total absolute power throughput `∑ k, |u k|`
whenever `0 < H` and `0 < μ * (1 + ν * (Q₀ / 2))`. -/
theorem smoothingMpc_throughput_tradeoff_mono {H : ℕ} (hH : 0 < H)
    {zPrev η Q₀ δ q₀ γ₁ γ₂ μ ν C : ℝ} {wHat u₁ u₂ : Fin H → ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂) (hcoeff : 0 < μ * (1 + ν * (Q₀ / 2)))
    (hu₁ : u₁ ∈ SmoothingFeasible δ C Q₀ q₀ H wHat)
    (hu₂ : u₂ ∈ SmoothingFeasible δ C Q₀ q₀ H wHat)
    (hmin₁ : IsMinOn (smoothingMpcObj H zPrev η Q₀ δ q₀ γ₁ μ ν wHat)
      (SmoothingFeasible δ C Q₀ q₀ H wHat) u₁)
    (hmin₂ : IsMinOn (smoothingMpcObj H zPrev η Q₀ δ q₀ γ₂ μ ν wHat)
      (SmoothingFeasible δ C Q₀ q₀ H wHat) u₂) :
    ∑ k : Fin H, |u₂ k| ≤ ∑ k : Fin H, |u₁ k| := by
  have haging := (smoothingMpc_tradeoff_mono hγ₁ hγ hu₁ hu₂ hmin₁ hmin₂).1
  simp only [smoothingAgingObj_apply, approxAgingRate_apply, ← Finset.mul_sum] at haging
  have hfac : 0 < (H : ℝ)⁻¹ * (μ * (1 + ν * (Q₀ / 2))) :=
    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hH)) hcoeff
  have hmul : ((H : ℝ)⁻¹ * (μ * (1 + ν * (Q₀ / 2)))) * ∑ k : Fin H, |u₂ k| ≤
      ((H : ℝ)⁻¹ * (μ * (1 + ν * (Q₀ / 2)))) * ∑ k : Fin H, |u₁ k| := by
    linarith
  exact le_of_mul_le_mul_left hmul hfac

/-- When `η = 0`, increasing `0 ≤ γ₁ < γ₂` increases the horizon RMSD load fluctuation
`rmsdLoad (smoothingHorizonSeq zPrev wHat u) (H + 1)`. -/
theorem smoothingMpc_rmsd_tradeoff_mono {H : ℕ} {zPrev Q₀ δ q₀ γ₁ γ₂ μ ν C : ℝ}
    {wHat u₁ u₂ : Fin H → ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂)
    (hu₁ : u₁ ∈ SmoothingFeasible δ C Q₀ q₀ H wHat)
    (hu₂ : u₂ ∈ SmoothingFeasible δ C Q₀ q₀ H wHat)
    (hmin₁ : IsMinOn (smoothingMpcObj H zPrev 0 Q₀ δ q₀ γ₁ μ ν wHat)
      (SmoothingFeasible δ C Q₀ q₀ H wHat) u₁)
    (hmin₂ : IsMinOn (smoothingMpcObj H zPrev 0 Q₀ δ q₀ γ₂ μ ν wHat)
      (SmoothingFeasible δ C Q₀ q₀ H wHat) u₂) :
    rmsdLoad (smoothingHorizonSeq zPrev wHat u₁) (H + 1) ≤
      rmsdLoad (smoothingHorizonSeq zPrev wHat u₂) (H + 1) := by
  have hquad := (smoothingMpc_tradeoff_mono hγ₁ hγ hu₁ hu₂ hmin₁ hmin₂).2
  rw [smoothingQuadObj_eta_zero_eq_rmsdLoadSq, smoothingQuadObj_eta_zero_eq_rmsdLoadSq,
    ← rmsdLoad_le_iff_rmsdLoadSq_le] at hquad
  exact hquad

/-- Executing the first step `u ⟨0, hH⟩` of any feasible `H`-step MPC plan preserves power limits,
nonnegative net load, and battery storage bounds `[0, Q₀]`. -/
theorem smoothing_mpc_step_feasible {H : ℕ} (hH : 0 < H) {δ C Q₀ q₀ : ℝ} {wHat u : Fin H → ℝ}
    (hu : u ∈ SmoothingFeasible δ C Q₀ q₀ H wHat) :
    |u ⟨0, hH⟩| ≤ C * Q₀ ∧
      0 ≤ wHat ⟨0, hH⟩ + u ⟨0, hH⟩ ∧
      0 ≤ cellChargeStep δ q₀ (u ⟨0, hH⟩) ∧
      cellChargeStep δ q₀ (u ⟨0, hH⟩) ≤ Q₀ := by
  obtain ⟨habs, hnet, hq0, hqQ⟩ := hu ⟨0, hH⟩
  have hstep : smoothingRollout δ q₀ u 1 = cellChargeStep δ q₀ (u ⟨0, hH⟩) := by
    simp [smoothingRollout_apply, hH]
  rw [hstep] at hq0 hqQ
  exact ⟨habs, hnet, hq0, hqQ⟩

/-- Closed-loop storage trajectory generated by receding-horizon application of the first control
`policy t (q t) ⟨0, hH⟩` at each step `t`. -/
def smoothingClosedLoopCharge (δ q₀ : ℝ) {H : ℕ} (hH : 0 < H)
    (policy : ℕ → ℝ → Fin H → ℝ) : ℕ → ℝ
  | 0 => q₀
  | t + 1 =>
    let q := smoothingClosedLoopCharge δ q₀ hH policy t
    cellChargeStep δ q (policy t q ⟨0, hH⟩)

/-- Definitional identity for `smoothingClosedLoopCharge` at step `0`. -/
@[simp, grind =]
lemma smoothingClosedLoopCharge_zero (δ q₀ : ℝ) {H : ℕ} (hH : 0 < H)
    (policy : ℕ → ℝ → Fin H → ℝ) :
    smoothingClosedLoopCharge δ q₀ hH policy 0 = q₀ := rfl

/-- Definitional recurrence for `smoothingClosedLoopCharge` at step `t + 1`. -/
@[simp, grind =]
lemma smoothingClosedLoopCharge_succ (δ q₀ : ℝ) {H : ℕ} (hH : 0 < H)
    (policy : ℕ → ℝ → Fin H → ℝ) (t : ℕ) :
    smoothingClosedLoopCharge δ q₀ hH policy (t + 1) =
      smoothingClosedLoopCharge δ q₀ hH policy t -
        δ * policy t (smoothingClosedLoopCharge δ q₀ hH policy t) ⟨0, hH⟩ :=
  rfl

/-- Closed-loop battery power sequence `t ↦ policy t (q t) ⟨0, hH⟩` applied in receding-horizon
MPC. -/
def smoothingClosedLoopControl (δ q₀ : ℝ) {H : ℕ} (hH : 0 < H)
    (policy : ℕ → ℝ → Fin H → ℝ) (t : ℕ) : ℝ :=
  policy t (smoothingClosedLoopCharge δ q₀ hH policy t) ⟨0, hH⟩

/-- Definitional identity for `smoothingClosedLoopControl`. -/
theorem smoothingClosedLoopControl_def (δ q₀ : ℝ) {H : ℕ} (hH : 0 < H)
    (policy : ℕ → ℝ → Fin H → ℝ) (t : ℕ) :
    smoothingClosedLoopControl δ q₀ hH policy t =
      policy t (smoothingClosedLoopCharge δ q₀ hH policy t) ⟨0, hH⟩ :=
  rfl

/-- Pointwise evaluation of `smoothingClosedLoopControl`. -/
@[simp, grind =]
lemma smoothingClosedLoopControl_apply (δ q₀ : ℝ) {H : ℕ} (hH : 0 < H)
    (policy : ℕ → ℝ → Fin H → ℝ) (t : ℕ) :
    smoothingClosedLoopControl δ q₀ hH policy t =
      policy t (smoothingClosedLoopCharge δ q₀ hH policy t) ⟨0, hH⟩ :=
  rfl

/-- Closed-loop MPC storage equals `cellTrajectory` driven by `smoothingClosedLoopControl`. -/
theorem smoothingClosedLoopCharge_eq_cellTrajectory (δ q₀ : ℝ) {H : ℕ} (hH : 0 < H)
    (policy : ℕ → ℝ → Fin H → ℝ) (k : ℕ) :
    smoothingClosedLoopCharge δ q₀ hH policy k =
      cellTrajectory δ q₀ (smoothingClosedLoopControl δ q₀ hH policy) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [smoothingClosedLoopCharge_succ, ih, cellTrajectory_succ,
      smoothingClosedLoopControl_apply, ih]

/-- Receding-horizon closed-loop feasibility: under constant short-term capacity `Q₀ > 0`, any
MPC policy returning feasible plans `policy t q ∈ SmoothingFeasible δ C Q₀ q H (wHat t)` induces
an admissible battery schedule over `T` steps with nonnegative net load `0 ≤ netLoad w b t`. -/
theorem smoothing_mpc_closed_loop_admissible {H T : ℕ} (hH : 0 < H) {δ C Q₀ q₀ : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hQ₀ : 0 < Q₀) (hq0 : 0 ≤ q₀) (hqQ : q₀ ≤ Q₀)
    (w : ℕ → ℝ) (wHat : ℕ → Fin H → ℝ) (hw : ∀ t < T, wHat t ⟨0, hH⟩ = w t)
    (policy : ℕ → ℝ → Fin H → ℝ)
    (hpol : ∀ t < T, ∀ q : ℝ, 0 ≤ q → q ≤ Q₀ →
      policy t q ∈ SmoothingFeasible δ C Q₀ q H (wHat t)) :
    IsAdmissibleCellSchedule δ C (fun _ ↦ Q₀)
        (smoothingClosedLoopControl δ q₀ hH policy) q₀ T ∧
      ∀ t < T, 0 ≤ netLoad w (smoothingClosedLoopControl δ q₀ hH policy) t := by
  have hcharge : ∀ k ≤ T,
      0 ≤ smoothingClosedLoopCharge δ q₀ hH policy k ∧
        smoothingClosedLoopCharge δ q₀ hH policy k ≤ Q₀ := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hq0, hqQ⟩
    | succ k ih =>
      intro hk
      obtain ⟨hk0, hkQ⟩ := ih (Nat.le_of_succ_le hk)
      have hstep := smoothing_mpc_step_feasible hH
        (hpol k hk (smoothingClosedLoopCharge δ q₀ hH policy k) hk0 hkQ)
      rw [smoothingClosedLoopCharge_succ]
      exact ⟨hstep.2.2.1, hstep.2.2.2⟩
  refine ⟨⟨hδ, hC, fun _ _ ↦ hQ₀, fun k hk ↦ ?_, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · rw [← smoothingClosedLoopCharge_eq_cellTrajectory δ q₀ hH policy k]
    exact hcharge k hk
  · obtain ⟨ht0, htQ⟩ := hcharge t ht.le
    have hstep := smoothing_mpc_step_feasible hH
      (hpol t ht (smoothingClosedLoopCharge δ q₀ hH policy t) ht0 htQ)
    simpa [smoothingClosedLoopControl_apply, mul_comm C Q₀] using hstep.1
  · obtain ⟨ht0, htQ⟩ := hcharge t ht.le
    have hstep := smoothing_mpc_step_feasible hH
      (hpol t ht (smoothingClosedLoopCharge δ q₀ hH policy t) ht0 htQ)
    rw [netLoad_apply, ← hw t ht, smoothingClosedLoopControl_apply]
    exact hstep.2.1

end SmoothingMPC

/-! ### Benchmark battery and Markov load forecast model -/

section BenchmarkAndMarkovLoad

/-- Number of cells `N = 15000` in the load-smoothing benchmark battery. -/
def smoothingBatteryCells : ℕ := 15000

/-- Definitional identity for `smoothingBatteryCells`. -/
theorem smoothingBatteryCells_def : smoothingBatteryCells = 15000 := rfl

/-- Maximum C-rate `0.3` (1/h) for the load-smoothing benchmark battery. -/
def smoothingBatteryC : ℝ := 0.3

/-- Definitional identity for `smoothingBatteryC`. -/
theorem smoothingBatteryC_def : smoothingBatteryC = (0.3 : ℝ) := rfl

/-- Terminal storage deviation weight `η = 0.5` in the load-smoothing benchmark simulations. -/
def smoothingEtaBenchmark : ℝ := 0.5

/-- Definitional identity for `smoothingEtaBenchmark`. -/
theorem smoothingEtaBenchmark_def : smoothingEtaBenchmark = (0.5 : ℝ) := rfl

/-- Time step duration `1 / 3` (h), i.e. 20 minutes, in the load-smoothing simulations. -/
noncomputable def smoothingStepHours : ℝ := 1 / 3

/-- Definitional identity for `smoothingStepHours`. -/
theorem smoothingStepHours_def : smoothingStepHours = (1 / 3 : ℝ) := rfl

/-- Short-term planning horizon `H = 18` steps (6 hours at 20-minute intervals). -/
def smoothingHorizonSteps : ℕ := 18

/-- Definitional identity for `smoothingHorizonSteps`. -/
theorem smoothingHorizonSteps_def : smoothingHorizonSteps = 18 := rfl

/-- Simulation duration `25` years in the load-smoothing study. -/
def simYears : ℕ := 25

/-- Definitional identity for `simYears`. -/
theorem simYears_def : simYears = 25 := rfl

/-- Total number of 20-minute simulation steps over `25` years: `25 * 365 * 24 * 3`. -/
def simSteps25Years : ℕ := simYears * 365 * 24 * 3

/-- Definitional identity for `simSteps25Years`. -/
theorem simSteps25Years_def : simSteps25Years = simYears * 365 * 24 * 3 := rfl

/-- Total 20-minute intervals in 25 non-leap years equals `657000`. -/
theorem simSteps25Years_eq : simSteps25Years = 657000 := rfl

/-- Benchmark battery energy capacity `batteryCap 3.3 15000 2.5 = 123750` Wh (`123.75` kWh). -/
theorem smoothingBatteryCapWh_eq :
    batteryCap nominalCellVoltage smoothingBatteryCells nominalCellCapAh = 123750 := by
  rw [batteryCap_apply, nominalCellVoltage_def, smoothingBatteryCells_def, nominalCellCapAh_def]
  norm_num

/-- Total planning horizon duration `18 * (1 / 3) = 6` hours. -/
theorem smoothingHorizonHours_eq :
    (smoothingHorizonSteps : ℝ) * smoothingStepHours = 6 := by
  rw [smoothingHorizonSteps_def, smoothingStepHours_def]
  norm_num

/-- Full charge/discharge time at maximum C-rate `0.3` (1/h) is `10 / 3` hours. -/
theorem smoothingMinChargeDischargeHours_eq :
    (1 : ℝ) / smoothingBatteryC = 10 / 3 := by
  rw [smoothingBatteryC_def]
  norm_num

/-- Discrete computation load power levels `(5, 20, 35)` (kW) for low, medium, and high states. -/
def loadLevels : Fin 3 → ℝ := ![5, 20, 35]

/-- Definitional identity for `loadLevels`. -/
theorem loadLevels_def : loadLevels = ![5, 20, 35] := rfl

/-- Coordinate evaluation of `loadLevels`. -/
@[simp, grind =]
lemma loadLevels_apply (i : Fin 3) : loadLevels i = (![5, 20, 35] : Fin 3 → ℝ) i := rfl

/-- Column-stochastic Markov transition matrix `P` for the 3-state computation load model, where
`P i j` is the probability of transitioning from state `j` to state `i`. -/
def loadTransMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0.79, 0.22, 0], ![0.05, 0.72, 0.40], ![0.16, 0.06, 0.60]]

/-- Definitional identity for `loadTransMatrix`. -/
theorem loadTransMatrix_def :
    loadTransMatrix =
      Matrix.of ![![0.79, 0.22, 0], ![0.05, 0.72, 0.40], ![0.16, 0.06, 0.60]] :=
  rfl

/-- Entry evaluation of `loadTransMatrix`. -/
@[simp, grind =]
lemma loadTransMatrix_apply (i j : Fin 3) :
    loadTransMatrix i j =
      (![![0.79, 0.22, 0], ![0.05, 0.72, 0.40], ![0.16, 0.06, 0.60]] :
        Fin 3 → Fin 3 → ℝ) i j :=
  rfl

/-- Every entry of `loadTransMatrix` is nonnegative. -/
theorem loadTransMatrix_nonneg (i j : Fin 3) : 0 ≤ loadTransMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num

/-- `loadTransMatrix` is column-stochastic (`loadTransMatrix ∈ Matrix.colStochastic ℝ (Fin 3)`). -/
theorem loadTransMatrix_mem_colStochastic :
    loadTransMatrix ∈ Matrix.colStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨loadTransMatrix_nonneg, fun j ↦ ?_⟩
  fin_cases j <;> norm_num [Fin.sum_univ_three]

/-- `loadTransMatrixᵀ` is row-stochastic (`loadTransMatrixᵀ ∈ Matrix.rowStochastic ℝ (Fin 3)`). -/
theorem loadTransMatrix_transpose_mem_rowStochastic :
    loadTransMatrixᵀ ∈ Matrix.rowStochastic ℝ (Fin 3) :=
  Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr loadTransMatrix_mem_colStochastic

/-- Every entry of `loadTransMatrix ^ 2` is strictly positive. -/
theorem loadTransMatrix_sq_pos (i j : Fin 3) : 0 < (loadTransMatrix ^ 2) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [sq, Matrix.mul_apply, Fin.sum_univ_three]

/-- `loadTransMatrix` is primitive (with primitivity exponent `k = 2`). -/
theorem loadTransMatrix_isPrimitive : loadTransMatrix.IsPrimitive :=
  ⟨loadTransMatrix_nonneg, 2, by omega, loadTransMatrix_sq_pos⟩

/-- `loadTransMatrixᵀ` is primitive. -/
theorem loadTransMatrix_transpose_isPrimitive : loadTransMatrixᵀ.IsPrimitive :=
  loadTransMatrix_isPrimitive.transpose

/-- The constant Markov chain `fun _ ↦ loadTransMatrixᵀ` is ergodic. -/
theorem isErgodicChain_loadTransMatrix_transpose :
    Matrix.IsErgodicChain (fun _ ↦ loadTransMatrixᵀ) :=
  Matrix.isErgodicChain_const_of_isPrimitive
    loadTransMatrix_transpose_mem_rowStochastic loadTransMatrix_transpose_isPrimitive

/-- Exact stationary distribution `![440 / 1099, 420 / 1099, 239 / 1099]` of `loadTransMatrix`. -/
noncomputable def exactStationaryDist : Fin 3 → ℝ := ![440 / 1099, 420 / 1099, 239 / 1099]

/-- Definitional identity for `exactStationaryDist`. -/
theorem exactStationaryDist_def :
    exactStationaryDist = ![440 / 1099, 420 / 1099, 239 / 1099] := rfl

/-- Coordinate evaluation of `exactStationaryDist`. -/
@[simp, grind =]
lemma exactStationaryDist_apply (i : Fin 3) :
    exactStationaryDist i = (![440 / 1099, 420 / 1099, 239 / 1099] : Fin 3 → ℝ) i := rfl

/-- Every coordinate of `exactStationaryDist` is strictly positive. -/
theorem exactStationaryDist_pos (i : Fin 3) : 0 < exactStationaryDist i := by
  fin_cases i <;> norm_num

/-- The coordinates of `exactStationaryDist` sum to `1`. -/
theorem sum_exactStationaryDist_eq_one : ∑ i : Fin 3, exactStationaryDist i = 1 := by
  norm_num [Fin.sum_univ_three]

/-- `exactStationaryDist` is a finite probability distribution on `Fin 3`. -/
theorem isProbDist_exactStationaryDist : ProbabilityTheory.IsProbDist exactStationaryDist :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun i ↦ (exactStationaryDist_pos i).le, sum_exactStationaryDist_eq_one⟩

/-- `exactStationaryDist` is an exact stationary distribution: `P *ᵥ π = π`. -/
theorem loadTransMatrix_mulVec_exactStationaryDist :
    loadTransMatrix *ᵥ exactStationaryDist = exactStationaryDist := by
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Equivalent row-vector stationarity for `loadTransMatrixᵀ`: `π ᵥ* Pᵀ = π`. -/
theorem exactStationaryDist_vecMul_transpose :
    exactStationaryDist ᵥ* loadTransMatrixᵀ = exactStationaryDist := by
  rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  exact loadTransMatrix_mulVec_exactStationaryDist

/-- Two-decimal rounded stationary probabilities `![0.40, 0.38, 0.22]` reported in the benchmark
load setup. -/
def approxStationaryDist : Fin 3 → ℝ := ![0.40, 0.38, 0.22]

/-- Definitional identity for `approxStationaryDist`. -/
theorem approxStationaryDist_def : approxStationaryDist = ![0.40, 0.38, 0.22] := rfl

/-- Coordinate evaluation of `approxStationaryDist`. -/
@[simp, grind =]
lemma approxStationaryDist_apply (i : Fin 3) :
    approxStationaryDist i = (![0.40, 0.38, 0.22] : Fin 3 → ℝ) i := rfl

/-- `approxStationaryDist` is a finite probability distribution on `Fin 3`. -/
theorem isProbDist_approxStationaryDist : ProbabilityTheory.IsProbDist approxStationaryDist := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three]

/-- Every coordinate of `exactStationaryDist` agrees with `approxStationaryDist` within `0.003`. -/
theorem exactStationaryDist_sub_approx_lt (i : Fin 3) :
    |exactStationaryDist i - approxStationaryDist i| < 0.003 := by
  fin_cases i <;> norm_num

/-- Exact asymptotic average load power `loadLevels ⬝ᵥ exactStationaryDist = 18965 / 1099` (kW). -/
theorem loadLevels_dotProduct_exactStationaryDist_eq :
    loadLevels ⬝ᵥ exactStationaryDist = 18965 / 1099 := by
  norm_num [dotProduct, Fin.sum_univ_three]

/-- Numerical enclosure `18965 / 1099 ∈ (17.256, 17.257)` (kW) for the exact asymptotic average
load power. -/
theorem loadLevels_dotProduct_exactStationaryDist_mem_Ioo :
    loadLevels ⬝ᵥ exactStationaryDist ∈ Set.Ioo (17.256 : ℝ) (17.257 : ℝ) := by
  rw [loadLevels_dotProduct_exactStationaryDist_eq]
  constructor <;> norm_num

/-- Average load power under the rounded distribution `approxStationaryDist` equals `17.3` (kW). -/
theorem loadLevels_dotProduct_approxStationaryDist_eq :
    loadLevels ⬝ᵥ approxStationaryDist = 17.3 := by
  norm_num [dotProduct, Fin.sum_univ_three]

/-- Forward `k`-step conditional mean load forecast `(5, 20, 35) ⬝ᵥ ((P ^ k) *ᵥ s₀)` (kW) from
initial state distribution `s₀ : Fin 3 → ℝ`. -/
def loadForecast (s₀ : Fin 3 → ℝ) (k : ℕ) : ℝ :=
  loadLevels ⬝ᵥ ((loadTransMatrix ^ k) *ᵥ s₀)

/-- Definitional identity for `loadForecast`. -/
theorem loadForecast_def (s₀ : Fin 3 → ℝ) (k : ℕ) :
    loadForecast s₀ k = loadLevels ⬝ᵥ ((loadTransMatrix ^ k) *ᵥ s₀) := rfl

/-- Pointwise evaluation of `loadForecast`. -/
@[simp, grind =]
lemma loadForecast_apply (s₀ : Fin 3 → ℝ) (k : ℕ) :
    loadForecast s₀ k = loadLevels ⬝ᵥ ((loadTransMatrix ^ k) *ᵥ s₀) := rfl

/-- Zero-step load forecast equals the current expected load `loadLevels ⬝ᵥ s₀`. -/
@[grind =]
lemma loadForecast_zero (s₀ : Fin 3 → ℝ) :
    loadForecast s₀ 0 = loadLevels ⬝ᵥ s₀ := by
  simp [loadForecast_apply]

/-- Every power `loadTransMatrix ^ k` is column-stochastic. -/
theorem pow_loadTransMatrix_mem_colStochastic (k : ℕ) :
    loadTransMatrix ^ k ∈ Matrix.colStochastic ℝ (Fin 3) :=
  pow_mem loadTransMatrix_mem_colStochastic k

/-- Propagating any probability distribution `s₀` along `loadTransMatrix ^ k` preserves
`IsProbDist`. -/
theorem isProbDist_pow_loadTransMatrix_mulVec {s₀ : Fin 3 → ℝ}
    (hs₀ : ProbabilityTheory.IsProbDist s₀) (k : ℕ) :
    ProbabilityTheory.IsProbDist ((loadTransMatrix ^ k) *ᵥ s₀) := by
  have hcol := pow_loadTransMatrix_mem_colStochastic k
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨Matrix.nonneg_mulVec_of_mem_colStochastic hcol hs₀.nonneg, ?_⟩
  rw [Matrix.sum_mulVec_of_mem_colStochastic hcol, hs₀.sum_eq_one]

/-- Every forward load forecast from a probability distribution `s₀` lies in `[5, 35]` (kW). -/
theorem loadForecast_mem_Icc {s₀ : Fin 3 → ℝ} (hs₀ : ProbabilityTheory.IsProbDist s₀) (k : ℕ) :
    loadForecast s₀ k ∈ Set.Icc (5 : ℝ) 35 := by
  have hprob := isProbDist_pow_loadTransMatrix_mulVec hs₀ k
  have hlevels : ∀ i : Fin 3, loadLevels i ∈ Set.Icc (5 : ℝ) 35 := fun i ↦ by
    fin_cases i <;> norm_num
  rw [loadForecast_apply, dotProduct]
  constructor
  · calc (5 : ℝ) = ∑ i : Fin 3, (5 : ℝ) * ((loadTransMatrix ^ k) *ᵥ s₀) i := by
          rw [← Finset.mul_sum, hprob.sum_eq_one, mul_one]
      _ ≤ ∑ i : Fin 3, loadLevels i * ((loadTransMatrix ^ k) *ᵥ s₀) i :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hlevels i).1 (hprob.nonneg i)
  · calc ∑ i : Fin 3, loadLevels i * ((loadTransMatrix ^ k) *ᵥ s₀) i
        ≤ ∑ i : Fin 3, (35 : ℝ) * ((loadTransMatrix ^ k) *ᵥ s₀) i :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hlevels i).2 (hprob.nonneg i)
      _ = 35 := by rw [← Finset.mul_sum, hprob.sum_eq_one, mul_one]

/-- Every forward load forecast from a probability distribution `s₀` is nonnegative. -/
theorem loadForecast_nonneg {s₀ : Fin 3 → ℝ} (hs₀ : ProbabilityTheory.IsProbDist s₀) (k : ℕ) :
    0 ≤ loadForecast s₀ k :=
  by linarith [(loadForecast_mem_Icc hs₀ k).1]

/-- For each basis state `i : Fin 3` (`s₀ = Pi.single i 1`), `loadForecast s₀ k ∈ [5, 35]`. -/
theorem loadForecast_basis_mem_Icc (i : Fin 3) (k : ℕ) :
    loadForecast (Pi.single i (1 : ℝ)) k ∈ Set.Icc (5 : ℝ) 35 :=
  loadForecast_mem_Icc (ProbabilityTheory.isProbDist_pi_single i) k

/-- The Perron root of `loadTransMatrix` equals `1`. -/
theorem perronRoot_loadTransMatrix_eq_one : loadTransMatrix.perronRoot = 1 :=
  Matrix.perronRoot_eq_of_isIrreducible_mulVec loadTransMatrix_isPrimitive.isIrreducible
    zero_le_one exactStationaryDist_pos (by simpa using loadTransMatrix_mulVec_exactStationaryDist)

private lemma loadTransMatrix_transpose_mulVec_ones :
    loadTransMatrixᵀ *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ ↦ 1) := by
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Quantitative exponential convergence of `loadTransMatrix ^ k` to the rank-one stationary
projector `Matrix.vecMulVec exactStationaryDist (fun _ ↦ 1)`. -/
theorem exists_norm_pow_loadTransMatrix_exp_bound :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ k ≥ 1,
      ‖loadTransMatrix ^ k - Matrix.vecMulVec exactStationaryDist (fun _ ↦ (1 : ℝ))‖ ≤
        C * ρ ^ k := by
  have hdot : (fun _ : Fin 3 ↦ (1 : ℝ)) ⬝ᵥ exactStationaryDist = 1 := by
    simpa [dotProduct] using sum_exactStationaryDist_eq_one
  obtain ⟨ρ, hρ, C, hC, hexp, _⟩ :=
    loadTransMatrix_isPrimitive.exists_norm_pow_sub_vecMulVec_le one_pos exactStationaryDist_pos
      (by simpa using loadTransMatrix_mulVec_exactStationaryDist)
      loadTransMatrix_transpose_mulVec_ones hdot
  refine ⟨ρ, hρ, C, hC, fun k hk ↦ ?_⟩
  simpa using (hexp k hk).1

/-- Matrix powers `loadTransMatrix ^ k` converge to the rank-one stationary projector
`Matrix.vecMulVec exactStationaryDist (fun _ ↦ 1)` as `k → ∞`. -/
theorem tendsto_pow_loadTransMatrix :
    Tendsto (fun k : ℕ ↦ loadTransMatrix ^ k) atTop
      (𝓝 (Matrix.vecMulVec exactStationaryDist (fun _ ↦ (1 : ℝ)))) := by
  have hdot : (fun _ : Fin 3 ↦ (1 : ℝ)) ⬝ᵥ exactStationaryDist = 1 := by
    simpa [dotProduct] using sum_exactStationaryDist_eq_one
  simpa using loadTransMatrix_isPrimitive.tendsto_pow_smul_vecMulVec one_pos
    exactStationaryDist_pos (by simpa using loadTransMatrix_mulVec_exactStationaryDist)
    loadTransMatrix_transpose_mulVec_ones hdot

/-- From any initial probability distribution `s₀ : Fin 3 → ℝ`, the state distribution
`(loadTransMatrix ^ k) *ᵥ s₀` converges to `exactStationaryDist` as `k → ∞`. -/
theorem tendsto_pow_loadTransMatrix_mulVec {s₀ : Fin 3 → ℝ}
    (hs₀ : ProbabilityTheory.IsProbDist s₀) :
    Tendsto (fun k : ℕ ↦ (loadTransMatrix ^ k) *ᵥ s₀) atTop (𝓝 exactStationaryDist) := by
  have hcont : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M *ᵥ s₀) := by
    change Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ fun i ↦ ∑ j, M i j * s₀ j)
    exact continuous_pi fun i ↦ continuous_sum_univ _ fun j ↦
      ((continuous_apply j).comp
        (continuous_apply (A := fun _ : Fin 3 ↦ Fin 3 → ℝ) i)).mul continuous_const
  have hlim : (Matrix.vecMulVec exactStationaryDist (fun _ ↦ (1 : ℝ))) *ᵥ s₀ =
      exactStationaryDist := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, ← Finset.mul_sum, hs₀.sum_eq_one]
  rw [← hlim]
  exact (hcont.tendsto _).comp tendsto_pow_loadTransMatrix

/-- From any initial probability distribution `s₀ : Fin 3 → ℝ`, the forward conditional mean load
forecast `loadForecast s₀ k` converges to the asymptotic average load
`loadLevels ⬝ᵥ exactStationaryDist = 18965 / 1099` as `k → ∞`. -/
theorem tendsto_loadForecast_stationary {s₀ : Fin 3 → ℝ}
    (hs₀ : ProbabilityTheory.IsProbDist s₀) :
    Tendsto (loadForecast s₀) atTop (𝓝 (loadLevels ⬝ᵥ exactStationaryDist)) := by
  have hcont : Continuous (fun x : Fin 3 → ℝ ↦ loadLevels ⬝ᵥ x) := by
    change Continuous (fun x : Fin 3 → ℝ ↦ ∑ i, loadLevels i * x i)
    exact continuous_sum_univ _ fun i ↦ continuous_const.mul (continuous_apply i)
  exact (hcont.tendsto _).comp (tendsto_pow_loadTransMatrix_mulVec hs₀)

/-- The ergodic chain `fun _ ↦ loadTransMatrixᵀ` has limit distribution `exactStationaryDist` at
every starting time `t`. -/
theorem limitVec_loadTransMatrix_transpose_eq (t : ℕ) :
    isErgodicChain_loadTransMatrix_transpose.limitVec t = exactStationaryDist := by
  have habs : Matrix.IsAbsProbSeq (fun _ ↦ loadTransMatrixᵀ) (fun _ ↦ exactStationaryDist) :=
    ⟨fun _ ↦ isProbDist_exactStationaryDist, fun _ ↦ exactStationaryDist_vecMul_transpose⟩
  exact congrFun (isErgodicChain_loadTransMatrix_transpose.eq_limitVec_of_isAbsProbSeq habs).symm t

end BenchmarkAndMarkovLoad

end Papers.arxiv_2505_09030
