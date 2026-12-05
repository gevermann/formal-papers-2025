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

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2505_09030.CellAging

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy Arbitrage via Aging-Aware Model Predictive Control

Formalization of the energy arbitrage problem, revenue and net present value (NPV) functionals,
short-term convex MPC formulation, bi-objective Pareto and Geoffrion proper efficiency bridge,
monotone trade-off theorems between primary arbitrage performance and approximate aging, the
zero-cycling idle threshold, receding-horizon closed-loop admissibility, and benchmark data
constants and two-period cycling/idling witnesses.

## Main declarations

- **Revenue and NPV functionals**: `arbitrageDailyAvgRevenue`, `arbitrageTotalRevenue`,
  `arbitrageNPV`, `arbitrageNPV_zero_eq_totalRevenue`,
  `arbitrageNPV_antitone_of_nonneg_cashflows`, `arbitrageNPV_benchmark_rates_antitone`,
  `arbitrageTotalRevenue_le_greedy_bound`, `arbitrageTotalRevenue_mono_horizon`,
  `arbitrageTotalRevenue_idle_extension`, `arbitrage_idle_vs_twoStep_revenue_witness`.
- **Consistent-horizon MPC problem and raw index variant**: `arbitrageRollout`,
  `ArbitrageFeasible`, `zero_mem_arbitrageFeasible`, `convex_arbitrageFeasible`,
  `isCompact_arbitrageFeasible`, `arbitrageFeasible_iff_isAdmissible`,
  `arbitrageRawRollout`, `ArbitrageMpcRawFeasible`, `arbitrageMpcRawObj`,
  `exists_rawFeasible_violating_firstPowerBound`.
- **Objectives, convexity, and existence**: `arbitrageNegRevenue`, `arbitrageTerminalPenalty`,
  `arbitragePrimaryObj`, `arbitrageAgingObj`, `arbitrageMpcObj`,
  `convexOn_arbitrageNegRevenue`, `convexOn_arbitrageTerminalPenalty`,
  `convexOn_arbitrageAgingObj`, `convexOn_arbitrageMpcObj`, `continuous_arbitrageMpcObj`,
  `exists_isMinOn_arbitrageMpcObj`.
- **Multiobjective efficiency and trade-off theorems**: `arbitrageBiObj`,
  `arbitrageMpcObj_eq_weightedObj`, `arbitrageMpcMinimizer_isEfficient`,
  `arbitrageMpcMinimizer_isGeoffrionProperlyEfficient`,
  `isGeoffrionProperlyEfficient_iff_exists_pos_gamma_isMinOn`,
  `arbitrage_tradeoff_aging_antitone`, `arbitrage_tradeoff_primary_monotone`,
  `singleStepMpcCost`, `singleStepMpcCost_hasStrictDecreasingDifferencesOn_price`,
  `singleStepMpcCost_discharge_monotone_price`.
- **Zero-cycling threshold, closed-loop rollout, and pack scaling**:
  `arbitrage_idle_isMinOn_of_threshold`, `arbitrage_idle_unique_of_strict_threshold`,
  `arbitrage_idle_unique_of_nonneg_prices_terminal_pos`, `arbitrageClosedLoopPower`,
  `arbitrageClosedLoopState`, `arbitrageClosedLoopControls`, `arbitrageClosedLoop_admissible`,
  `arbitrageClosedLoop_admissible_antitone_cap`, `arbitrageMpcObj_battery_eq`.
- **ERCOT 2012 benchmark and two-period witnesses**: `ercot2012DataPoints`,
  `ercot2012DataPoints_eq`, `ercot2012Horizon`, `ercot2012Delta`, `ercot2012Eta`,
  `ercot2012MeanPrice`, `ercot2012StdPrice`, `ercot2012MaxPrice`,
  `arbitrage_twoStep_active_cycling_witness`, `arbitrage_twoStep_idle_witness`.

## Source correspondence

In `manuscript.tex`:
- Subsection 3.1: `arbitrageDailyAvgRevenue` through
  `arbitrage_idle_vs_twoStep_revenue_witness`.
- Subsection 3.2: `arbitrageRollout` through
  `arbitrageMpcObj_battery_eq`.
- Subsection 3.3: `ercot2012DataPoints` through `ercot2012MaxPrice`.
- Subsection 3.4: `arbitrageNPV`,
  `arbitrageNPV_zero_eq_totalRevenue`, `arbitrageNPV_antitone_of_nonneg_cashflows`,
  `arbitrageNPV_benchmark_rates_antitone`, `arbitrage_tradeoff_aging_antitone`,
  `arbitrage_tradeoff_primary_monotone`, and the two-period cycling/idling witnesses.

## Formalization Notes

In `manuscript.tex`:
- In Subsection 3.2, the displayed MPC problem optimizes over $b_\tau, q_\tau$ for
  $\tau = t+1, \ldots, t+H$ with $q_\tau = q_{\tau-1} - \delta b_{\tau-1}$, leaving $b_t$ outside
  the objective sum and outside the power constraint $|b_\tau| \leq C Q_t$, whereas the text
  immediately afterward states that the policy applies $b_t$. Both the raw printed index form
  (`ArbitrageMpcRawFeasible`, `arbitrageMpcRawObj`, with counterexample
  `exists_rawFeasible_violating_firstPowerBound`) and the consistent $H$-step horizon starting at
  the applied power (`ArbitrageFeasible`, `arbitrageMpcObj`) are formalized below.
-/

@[expose] public section

namespace Optimization

/-- Strict decreasing differences of `f` on `S × T`: for `x₁ < x₂` in `S` and `y₁ < y₂` in `T`,
`f x₂ y₂ + f x₁ y₁ < f x₂ y₁ + f x₁ y₂`. -/
def HasStrictDecreasingDifferencesOn {α β γ : Type*} [LT α] [LT β] [Add γ] [LT γ]
    (f : α → β → γ) (S : Set α) (T : Set β) : Prop :=
  ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → x₁ < x₂ →
    ∀ ⦃y₁⦄, y₁ ∈ T → ∀ ⦃y₂⦄, y₂ ∈ T → y₁ < y₂ →
      f x₂ y₂ + f x₁ y₁ < f x₂ y₁ + f x₁ y₂

end Optimization

namespace Papers.arxiv_2505_09030

/-! ### Revenue and net present value functionals -/

section RevenueAndNPV

/-- Daily average net arbitrage payment `(1 / T_day) * ∑ k ∈ range T_day, p k * b k * δ` over
`T_day` intervals of length `δ` (h) with electricity prices `p` and discharge powers `b`. -/
noncomputable def arbitrageDailyAvgRevenue (δ : ℝ) (p b : ℕ → ℝ) (T_day : ℕ) : ℝ :=
  (1 / (T_day : ℝ)) * ∑ k ∈ Finset.range T_day, p k * b k * δ

/-- Definitional identity for `arbitrageDailyAvgRevenue`. -/
theorem arbitrageDailyAvgRevenue_def (δ : ℝ) (p b : ℕ → ℝ) (T_day : ℕ) :
    arbitrageDailyAvgRevenue δ p b T_day =
      (1 / (T_day : ℝ)) * ∑ k ∈ Finset.range T_day, p k * b k * δ := rfl

/-- Pointwise evaluation of `arbitrageDailyAvgRevenue`. -/
@[simp, grind =]
lemma arbitrageDailyAvgRevenue_apply (δ : ℝ) (p b : ℕ → ℝ) (T_day : ℕ) :
    arbitrageDailyAvgRevenue δ p b T_day =
      (1 / (T_day : ℝ)) * ∑ k ∈ Finset.range T_day, p k * b k * δ := rfl

/-- Total arbitrage revenue `∑ k ∈ range T_eol, p k * b k * δ` over lifetime `T_eol`. -/
def arbitrageTotalRevenue (δ : ℝ) (p b : ℕ → ℝ) (T_eol : ℕ) : ℝ :=
  ∑ k ∈ Finset.range T_eol, p k * b k * δ

/-- Definitional identity for `arbitrageTotalRevenue`. -/
theorem arbitrageTotalRevenue_def (δ : ℝ) (p b : ℕ → ℝ) (T_eol : ℕ) :
    arbitrageTotalRevenue δ p b T_eol = ∑ k ∈ Finset.range T_eol, p k * b k * δ := rfl

/-- Pointwise evaluation of `arbitrageTotalRevenue`. -/
@[simp, grind =]
lemma arbitrageTotalRevenue_apply (δ : ℝ) (p b : ℕ → ℝ) (T_eol : ℕ) :
    arbitrageTotalRevenue δ p b T_eol = ∑ k ∈ Finset.range T_eol, p k * b k * δ := rfl

/-- Net present value (NPV) of arbitrage revenue over `T_eol` periods at discount rate `i`
per period: `∑ k ∈ range T_eol, p k * b k * δ / (1 + i) ^ (k + 1)`. -/
noncomputable def arbitrageNPV (i δ : ℝ) (p b : ℕ → ℝ) (T_eol : ℕ) : ℝ :=
  ∑ k ∈ Finset.range T_eol, p k * b k * δ / (1 + i) ^ (k + 1)

/-- Definitional identity for `arbitrageNPV`. -/
theorem arbitrageNPV_def (i δ : ℝ) (p b : ℕ → ℝ) (T_eol : ℕ) :
    arbitrageNPV i δ p b T_eol = ∑ k ∈ Finset.range T_eol, p k * b k * δ / (1 + i) ^ (k + 1) := rfl

/-- Pointwise evaluation of `arbitrageNPV`. -/
@[simp, grind =]
lemma arbitrageNPV_apply (i δ : ℝ) (p b : ℕ → ℝ) (T_eol : ℕ) :
    arbitrageNPV i δ p b T_eol = ∑ k ∈ Finset.range T_eol, p k * b k * δ / (1 + i) ^ (k + 1) := rfl

/-- At zero interest rate (`i = 0`), NPV reduces identically to total revenue. -/
theorem arbitrageNPV_zero_eq_totalRevenue (δ : ℝ) (p b : ℕ → ℝ) (T_eol : ℕ) :
    arbitrageNPV 0 δ p b T_eol = arbitrageTotalRevenue δ p b T_eol := by
  simp [arbitrageNPV_apply, arbitrageTotalRevenue_apply]

/-- Constant idling (`b = 0`) yields zero daily average revenue, total revenue, and NPV. -/
theorem arbitrage_zero_control_revenue_npv (i δ : ℝ) (p : ℕ → ℝ) (T : ℕ) :
    arbitrageDailyAvgRevenue δ p 0 T = 0 ∧
      arbitrageTotalRevenue δ p 0 T = 0 ∧
      arbitrageNPV i δ p 0 T = 0 := by
  simp [arbitrageDailyAvgRevenue_apply, arbitrageTotalRevenue_apply, arbitrageNPV_apply]

/-- If every period's net cash flow `p k * b k * δ` is nonnegative, then NPV is antitone in the
interest rate `i > -1`. -/
theorem arbitrageNPV_antitone_of_nonneg_cashflows {δ i₁ i₂ : ℝ} {p b : ℕ → ℝ} {T_eol : ℕ}
    (hi₁ : -1 < i₁) (hi : i₁ ≤ i₂) (hcf : ∀ k < T_eol, 0 ≤ p k * b k * δ) :
    arbitrageNPV i₂ δ p b T_eol ≤ arbitrageNPV i₁ δ p b T_eol := by
  simp only [arbitrageNPV_apply]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_lt : k < T_eol := Finset.mem_range.mp hk
  have hbase1 : 0 < 1 + i₁ := by linarith
  have hbase_le : 1 + i₁ ≤ 1 + i₂ := by linarith
  have hpow1 : 0 < (1 + i₁) ^ (k + 1) := pow_pos hbase1 (k + 1)
  have hpow_le : (1 + i₁) ^ (k + 1) ≤ (1 + i₂) ^ (k + 1) :=
    pow_le_pow_left₀ hbase1.le hbase_le (k + 1)
  have hpow2 : 0 < (1 + i₂) ^ (k + 1) := lt_of_lt_of_le hpow1 hpow_le
  exact div_le_div_of_nonneg_left (hcf k hk_lt) hpow1 hpow_le

/-- For nonnegative interest rate `0 ≤ i` and nonnegative cash flows `0 ≤ p k * b k * δ`, NPV
never exceeds undiscounted total revenue. -/
theorem arbitrageNPV_le_totalRevenue_of_nonneg_cashflows {δ i : ℝ} {p b : ℕ → ℝ} {T_eol : ℕ}
    (hi : 0 ≤ i) (hcf : ∀ k < T_eol, 0 ≤ p k * b k * δ) :
    arbitrageNPV i δ p b T_eol ≤ arbitrageTotalRevenue δ p b T_eol := by
  rw [← arbitrageNPV_zero_eq_totalRevenue]
  exact arbitrageNPV_antitone_of_nonneg_cashflows (by norm_num) hi hcf

/-- At the benchmark interest rates `0%`, `10%`, and `20%`, nonnegative cash flows satisfy
`NPV(0.2) ≤ NPV(0.1) ≤ NPV(0) = totalRevenue`. -/
theorem arbitrageNPV_benchmark_rates_antitone {δ : ℝ} {p b : ℕ → ℝ} {T_eol : ℕ}
    (hcf : ∀ k < T_eol, 0 ≤ p k * b k * δ) :
    arbitrageNPV 0.2 δ p b T_eol ≤ arbitrageNPV 0.1 δ p b T_eol ∧
      arbitrageNPV 0.1 δ p b T_eol ≤ arbitrageTotalRevenue δ p b T_eol :=
  ⟨arbitrageNPV_antitone_of_nonneg_cashflows (by norm_num) (by norm_num) hcf,
    arbitrageNPV_le_totalRevenue_of_nonneg_cashflows (by norm_num) hcf⟩

/-- Greedy/power-cap revenue upper bound: if `0 ≤ δ` and `|b k| ≤ C * Q` for all `k < T`, then
total revenue is bounded in magnitude by `C * Q * ∑ k ∈ range T, |p k| * δ`. -/
theorem arbitrageTotalRevenue_abs_le_greedy_bound {δ C Q : ℝ} {p b : ℕ → ℝ} {T : ℕ}
    (hδ : 0 ≤ δ) (hb : ∀ k < T, |b k| ≤ C * Q) :
    |arbitrageTotalRevenue δ p b T| ≤ C * Q * ∑ k ∈ Finset.range T, |p k| * δ := by
  rw [arbitrageTotalRevenue_apply, Finset.mul_sum]
  calc |∑ k ∈ Finset.range T, p k * b k * δ|
      ≤ ∑ k ∈ Finset.range T, |p k * b k * δ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range T, C * Q * (|p k| * δ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lt : k < T := Finset.mem_range.mp hk
        rw [abs_mul, abs_mul, abs_of_nonneg hδ]
        have hmul : |p k| * |b k| * δ ≤ |p k| * (C * Q) * δ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hb k hk_lt) (abs_nonneg (p k))) hδ
        linarith

/-- Greedy revenue upper bound: under `0 ≤ δ` and `|b k| ≤ C * Q` for `k < T`, total revenue is
at most `C * Q * ∑ k ∈ range T, |p k| * δ`. -/
theorem arbitrageTotalRevenue_le_greedy_bound {δ C Q : ℝ} {p b : ℕ → ℝ} {T : ℕ}
    (hδ : 0 ≤ δ) (hb : ∀ k < T, |b k| ≤ C * Q) :
    arbitrageTotalRevenue δ p b T ≤ C * Q * ∑ k ∈ Finset.range T, |p k| * δ :=
  (le_abs_self _).trans (arbitrageTotalRevenue_abs_le_greedy_bound hδ hb)

/-- Greedy revenue bound specialized to an admissible schedule `IsAdmissibleCellSchedule` with
nonnegative prices. -/
theorem arbitrageTotalRevenue_le_greedy_bound_of_isAdmissible {δ C : ℝ} {Q p b : ℕ → ℝ} {q₀ : ℝ}
    {T : ℕ} (hadm : IsAdmissibleCellSchedule δ C Q b q₀ T) (hp : ∀ k < T, 0 ≤ p k) :
    arbitrageTotalRevenue δ p b T ≤ C * Q 0 * ∑ k ∈ Finset.range T, p k * δ := by
  have hbound : arbitrageTotalRevenue δ p b T ≤ C * Q 0 * ∑ k ∈ Finset.range T, |p k| * δ :=
    arbitrageTotalRevenue_le_greedy_bound hadm.1.le fun k hk ↦ by
      rw [mul_comm C (Q 0)]
      exact abs_curr_le_maxCurrent hadm hk
  refine hbound.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [abs_of_nonneg (hp k (Finset.mem_range.mp hk))]

/-- Horizon monotonicity of total revenue when all additional periods in `[T₁, T₂)` earn
nonnegative net cash flow `0 ≤ p k * b k * δ`. -/
theorem arbitrageTotalRevenue_mono_horizon {δ : ℝ} {p b : ℕ → ℝ} {T₁ T₂ : ℕ}
    (hT : T₁ ≤ T₂) (hnonneg : ∀ k, T₁ ≤ k → k < T₂ → 0 ≤ p k * b k * δ) :
    arbitrageTotalRevenue δ p b T₁ ≤ arbitrageTotalRevenue δ p b T₂ := by
  simp only [arbitrageTotalRevenue_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hT) fun k hk2 hk1 ↦
    hnonneg k (not_lt.mp (by simpa using hk1)) (Finset.mem_range.mp hk2)

/-- Extending a schedule over a longer horizon `[T₁, T₂)` by idling (`b k = 0`) preserves total
revenue exactly. -/
theorem arbitrageTotalRevenue_idle_extension {δ : ℝ} {p b : ℕ → ℝ} {T₁ T₂ : ℕ}
    (hT : T₁ ≤ T₂) (hidle : ∀ k, T₁ ≤ k → k < T₂ → b k = 0) :
    arbitrageTotalRevenue δ p b T₂ = arbitrageTotalRevenue δ p b T₁ := by
  simp only [arbitrageTotalRevenue_apply]
  rw [← Finset.sum_sdiff (Finset.range_mono hT)]
  have hzero : ∑ k ∈ Finset.range T₂ \ Finset.range T₁, p k * b k * δ = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨hk2, hk1⟩ := Finset.mem_sdiff.mp hk
    rw [hidle k (not_lt.mp (by simpa using hk1)) (Finset.mem_range.mp hk2)]
    ring
  linarith

/-- Non-vacuity witness for arbitrage revenue and NPV: constant idling gives zero revenue and
NPV, whereas buying 1 unit at price `10` in period `0` and selling 1 unit at price `100` in
period `1` (`δ = 1`, `i = 0.2`) yields positive daily average revenue (`45`), total revenue
(`90`), and positive NPV. -/
theorem arbitrage_idle_vs_twoStep_revenue_witness :
    let p : ℕ → ℝ := fun k ↦ if k = 0 then 10 else 100
    let b : ℕ → ℝ := fun k ↦ if k = 0 then -1 else if k = 1 then 1 else 0
    (arbitrageTotalRevenue 1 p 0 2 = 0 ∧ arbitrageNPV 0.2 1 p 0 2 = 0) ∧
      (arbitrageDailyAvgRevenue 1 p b 2 = 45 ∧
        arbitrageTotalRevenue 1 p b 2 = 90 ∧
        0 < arbitrageNPV 0.2 1 p b 2) := by
  intro p b
  refine ⟨⟨by simp, by simp⟩, ?_⟩
  have h1 : arbitrageDailyAvgRevenue 1 p b 2 = 45 := by
    simp [arbitrageDailyAvgRevenue_apply, Finset.sum_range_succ, p, b]; norm_num
  have h2 : arbitrageTotalRevenue 1 p b 2 = 90 := by
    simp [arbitrageTotalRevenue_apply, Finset.sum_range_succ, p, b]; norm_num
  have h3 : 0 < arbitrageNPV 0.2 1 p b 2 := by
    simp [arbitrageNPV_apply, Finset.sum_range_succ, p, b]; norm_num
  exact ⟨h1, h2, h3⟩

end RevenueAndNPV

/-! ### Short-term arbitrage MPC horizon rollout and feasibility -/

section MpcFeasibility

/-- Finite-horizon battery charge rollout starting at `q₀` under interval length `δ` and planned
discharge powers `u : Fin H → ℝ`, obtained by evaluating `cellTrajectory` on the zero-padded
extension of `u`. -/
def arbitrageRollout {H : ℕ} (δ q₀ : ℝ) (u : Fin H → ℝ) (k : ℕ) : ℝ :=
  cellTrajectory δ q₀ (fun j ↦ if hj : j < H then u ⟨j, hj⟩ else 0) k

/-- Definitional identity for `arbitrageRollout`. -/
theorem arbitrageRollout_def {H : ℕ} (δ q₀ : ℝ) (u : Fin H → ℝ) (k : ℕ) :
    arbitrageRollout δ q₀ u k =
      cellTrajectory δ q₀ (fun j ↦ if hj : j < H then u ⟨j, hj⟩ else 0) k := rfl

/-- Initial charge `arbitrageRollout δ q₀ u 0` equals `q₀`. -/
@[simp, grind =]
lemma arbitrageRollout_zero {H : ℕ} (δ q₀ : ℝ) (u : Fin H → ℝ) :
    arbitrageRollout δ q₀ u 0 = q₀ := rfl

/-- One-step charge recurrence for `arbitrageRollout`. -/
@[simp, grind =]
lemma arbitrageRollout_succ {H : ℕ} (δ q₀ : ℝ) (u : Fin H → ℝ) (k : ℕ) :
    arbitrageRollout δ q₀ u (k + 1) =
      arbitrageRollout δ q₀ u k - δ * (if hk : k < H then u ⟨k, hk⟩ else 0) := rfl

/-- One-step charge recurrence at a horizon index `k : Fin H`. -/
theorem arbitrageRollout_succ_fin {H : ℕ} (δ q₀ : ℝ) (u : Fin H → ℝ) (k : Fin H) :
    arbitrageRollout δ q₀ u (k.1 + 1) = arbitrageRollout δ q₀ u k.1 - δ * u k := by simp [k.2]

/-- Agreement of `arbitrageRollout` with `cellTrajectory` along any sequence `b : ℕ → ℝ`
matching `u` on the first `H` steps. -/
theorem arbitrageRollout_eq_cellTrajectory_of_agree {H : ℕ} (δ q₀ : ℝ) (u : Fin H → ℝ)
    (b : ℕ → ℝ) (hagree : ∀ k : Fin H, b k.1 = u k) {m : ℕ} (hm : m ≤ H) :
    arbitrageRollout δ q₀ u m = cellTrajectory δ q₀ b m := by
  rw [arbitrageRollout_def]
  refine Dynamics.stateRollout_congr_control fun j hj ↦ ?_
  have hjH : j < H := lt_of_lt_of_le hj hm
  simp only [hjH, ↓reduceDIte]
  exact (hagree ⟨j, hjH⟩).symm

/-- Closed-form charge at the end of the `H`-step horizon:
`arbitrageRollout δ q₀ u H = q₀ - δ * ∑ k : Fin H, u k`. -/
theorem arbitrageRollout_terminal {H : ℕ} (δ q₀ : ℝ) (u : Fin H → ℝ) :
    arbitrageRollout δ q₀ u H = q₀ - δ * ∑ k : Fin H, u k := by
  rw [arbitrageRollout_def, cellTrajectory_closed_form]
  congr 2
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]

/-- Zero control leaves `arbitrageRollout` constant at `q₀`. -/
theorem arbitrageRollout_zero_control {H : ℕ} (δ q₀ : ℝ) (k : ℕ) :
    arbitrageRollout δ q₀ (0 : Fin H → ℝ) k = q₀ := by
  induction k with | zero => simp | succ k ih => simp [ih]

/-- Affine combination law for `arbitrageRollout`: for `a + b = 1`,
`arbitrageRollout δ q₀ (a • u + b • v) k` equals
`a * arbitrageRollout δ q₀ u k + b * arbitrageRollout δ q₀ v k`. -/
theorem arbitrageRollout_affine_combo {H : ℕ} (δ q₀ : ℝ) {u v : Fin H → ℝ} {a b : ℝ}
    (hab : a + b = 1) (k : ℕ) :
    arbitrageRollout δ q₀ (a • u + b • v) k =
      a * arbitrageRollout δ q₀ u k + b * arbitrageRollout δ q₀ v k := by
  induction k with
  | zero =>
    simp only [arbitrageRollout_zero]
    calc q₀ = (a + b) * q₀ := by rw [hab, one_mul]
      _ = a * q₀ + b * q₀ := by ring
  | succ k ih =>
    simp only [arbitrageRollout_succ, ih]
    by_cases hk : k < H
    · simp only [hk, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [hk, ↓reduceDIte]; ring

/-- Continuity of `u ↦ arbitrageRollout δ q₀ u k` on `Fin H → ℝ` for every step `k`. -/
theorem continuous_arbitrageRollout {H : ℕ} (δ q₀ : ℝ) (k : ℕ) :
    Continuous (fun u : Fin H → ℝ ↦ arbitrageRollout δ q₀ u k) := by
  induction k with
  | zero => simpa only [arbitrageRollout_zero] using continuous_const
  | succ k ih =>
    simp only [arbitrageRollout_succ]
    refine ih.sub (continuous_const.mul ?_)
    by_cases hk : k < H
    · simpa only [hk, ↓reduceDIte] using continuous_apply (⟨k, hk⟩ : Fin H)
    · simpa only [hk, ↓reduceDIte] using continuous_const

/-- Consistent `H`-step feasible set for the short-term arbitrage MPC problem: discharge powers
`u : Fin H → ℝ` satisfying `|u k| ≤ C * Q₀` and charge box bounds
`0 ≤ arbitrageRollout δ q₀ u (k.1 + 1) ≤ Q₀` for every step `k : Fin H`. -/
def ArbitrageFeasible (δ C Q₀ q₀ : ℝ) (H : ℕ) : Set (Fin H → ℝ) :=
  {u | (∀ k : Fin H, |u k| ≤ C * Q₀) ∧
    ∀ k : Fin H, 0 ≤ arbitrageRollout δ q₀ u (k.1 + 1) ∧
      arbitrageRollout δ q₀ u (k.1 + 1) ≤ Q₀}

/-- Definitional characterization of `ArbitrageFeasible`. -/
theorem arbitrageFeasible_def (δ C Q₀ q₀ : ℝ) (H : ℕ) :
    ArbitrageFeasible δ C Q₀ q₀ H =
      {u | (∀ k : Fin H, |u k| ≤ C * Q₀) ∧
        ∀ k : Fin H, 0 ≤ arbitrageRollout δ q₀ u (k.1 + 1) ∧
          arbitrageRollout δ q₀ u (k.1 + 1) ≤ Q₀} := rfl

/-- Membership characterization of `ArbitrageFeasible`. -/
@[simp, grind =]
lemma arbitrageFeasible_iff (δ C Q₀ q₀ : ℝ) (H : ℕ) (u : Fin H → ℝ) :
    u ∈ ArbitrageFeasible δ C Q₀ q₀ H ↔
      (∀ k : Fin H, |u k| ≤ C * Q₀) ∧
        ∀ k : Fin H, 0 ≤ arbitrageRollout δ q₀ u (k.1 + 1) ∧
          arbitrageRollout δ q₀ u (k.1 + 1) ≤ Q₀ := Iff.rfl

/-- Under `0 ≤ C`, `0 ≤ Q₀`, and `0 ≤ q₀ ≤ Q₀`, the idle control `0` belongs to
`ArbitrageFeasible δ C Q₀ q₀ H`. -/
theorem zero_mem_arbitrageFeasible {δ C Q₀ q₀ : ℝ} {H : ℕ}
    (hC : 0 ≤ C) (hQ₀ : 0 ≤ Q₀) (hq₀ : 0 ≤ q₀) (hqQ : q₀ ≤ Q₀) :
    (0 : Fin H → ℝ) ∈ ArbitrageFeasible δ C Q₀ q₀ H := by
  refine ⟨fun _ ↦ by simpa using mul_nonneg hC hQ₀, fun k ↦ ?_⟩
  rw [arbitrageRollout_zero_control]
  exact ⟨hq₀, hqQ⟩

/-- Convexity of `ArbitrageFeasible δ C Q₀ q₀ H` on `Fin H → ℝ`. -/
theorem convex_arbitrageFeasible (δ C Q₀ q₀ : ℝ) (H : ℕ) :
    Convex ℝ (ArbitrageFeasible δ C Q₀ q₀ H) := by
  intro u hu v hv a b ha hb hab
  rw [arbitrageFeasible_iff] at hu hv ⊢
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * u k + b * v k| ≤ |a * u k| + |b * v k| := abs_add_le _ _
      _ = a * |u k| + b * |v k| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (C * Q₀) + b * (C * Q₀) :=
          add_le_add (mul_le_mul_of_nonneg_left (hu.1 k) ha)
            (mul_le_mul_of_nonneg_left (hv.1 k) hb)
      _ = C * Q₀ := by rw [← add_mul, hab, one_mul]
  · rw [arbitrageRollout_affine_combo δ q₀ hab (k.1 + 1)]
    refine ⟨add_nonneg (mul_nonneg ha (hu.2 k).1) (mul_nonneg hb (hv.2 k).1), ?_⟩
    calc a * arbitrageRollout δ q₀ u (k.1 + 1) + b * arbitrageRollout δ q₀ v (k.1 + 1)
        ≤ a * Q₀ + b * Q₀ :=
          add_le_add (mul_le_mul_of_nonneg_left (hu.2 k).2 ha)
            (mul_le_mul_of_nonneg_left (hv.2 k).2 hb)
      _ = Q₀ := by rw [← add_mul, hab, one_mul]

/-- Closedness of `ArbitrageFeasible δ C Q₀ q₀ H` in `Fin H → ℝ`. -/
theorem isClosed_arbitrageFeasible (δ C Q₀ q₀ : ℝ) (H : ℕ) :
    IsClosed (ArbitrageFeasible δ C Q₀ q₀ H) := by
  have hset : ArbitrageFeasible δ C Q₀ q₀ H =
      (⋂ k : Fin H, {u : Fin H → ℝ | |u k| ≤ C * Q₀}) ∩
        ((⋂ k : Fin H, {u : Fin H → ℝ | 0 ≤ arbitrageRollout δ q₀ u (k.1 + 1)}) ∩
          (⋂ k : Fin H, {u : Fin H → ℝ | arbitrageRollout δ q₀ u (k.1 + 1) ≤ Q₀})) := by
    ext u
    simp only [arbitrageFeasible_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun k ↦ (h2 k).1, fun k ↦ (h2 k).2⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun k ↦ ⟨h2 k, h3 k⟩⟩⟩
  rw [hset]
  refine (isClosed_iInter fun k : Fin H ↦ isClosed_le (continuous_abs.comp (continuous_apply k))
    continuous_const).inter ((isClosed_iInter fun k : Fin H ↦ isClosed_le continuous_const
      (continuous_arbitrageRollout δ q₀ (k.1 + 1))).inter (isClosed_iInter fun k : Fin H ↦
        isClosed_le (continuous_arbitrageRollout δ q₀ (k.1 + 1)) continuous_const))

/-- Compactness of `ArbitrageFeasible δ C Q₀ q₀ H` in `Fin H → ℝ`. -/
theorem isCompact_arbitrageFeasible (δ C Q₀ q₀ : ℝ) (H : ℕ) :
    IsCompact (ArbitrageFeasible δ C Q₀ q₀ H) := by
  have hbox : IsCompact
      (Set.Icc (fun _ : Fin H ↦ -(C * Q₀)) (fun _ : Fin H ↦ C * Q₀)) := isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_arbitrageFeasible δ C Q₀ q₀ H) fun u hu ↦ ?_
  rw [arbitrageFeasible_iff] at hu
  exact ⟨fun k ↦ (abs_le.mp (hu.1 k)).1, fun k ↦ (abs_le.mp (hu.1 k)).2⟩

/-- Equivalence between `ArbitrageFeasible δ C Q₀ q₀ H` and `IsAdmissibleCellSchedule` on the
zero-padded extension of `u` with constant capacity `Q₀`. -/
theorem arbitrageFeasible_iff_isAdmissible {δ C Q₀ q₀ : ℝ} {H : ℕ}
    (hδ : 0 < δ) (hC : 0 < C) (hQ₀ : 0 < Q₀) (hq₀ : 0 ≤ q₀) (hqQ : q₀ ≤ Q₀)
    (u : Fin H → ℝ) :
    u ∈ ArbitrageFeasible δ C Q₀ q₀ H ↔
      IsAdmissibleCellSchedule δ C (fun _ ↦ Q₀)
        (fun j ↦ if hj : j < H then u ⟨j, hj⟩ else 0) q₀ H := by
  rw [arbitrageFeasible_iff, isAdmissibleCellSchedule_iff]
  constructor
  · rintro ⟨hpow, hbox⟩
    refine ⟨hδ, hC, fun _ _ ↦ hQ₀, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · cases k with | zero => simpa using ⟨hq₀, hqQ⟩ | succ k => exact hbox ⟨k, hk⟩
    · simp only [hk, ↓reduceDIte, mul_comm Q₀ C]; exact hpow ⟨k, hk⟩
  · rintro ⟨_, _, _, hbox, hpow⟩
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · have hk := hpow k.1 k.2
      simp only [k.2, ↓reduceDIte] at hk
      linarith [mul_comm Q₀ C ▸ hk]
    · exact hbox (k.1 + 1) k.2

/-- Raw rollout corresponding to the shifted index convention: `b_0` (`b_t`) drives
`q_1 = q_0 - δ b_0`, and `u k` (`b_{t + k + 1}`) drives `q_{k+2}`. -/
def arbitrageRawRollout {H : ℕ} (δ q₀ b₀ : ℝ) (u : Fin H → ℝ) (k : ℕ) : ℝ :=
  cellTrajectory δ q₀
    (fun j ↦ if j = 0 then b₀ else if hj : j - 1 < H then u ⟨j - 1, hj⟩ else 0) k

/-- Definitional identity for `arbitrageRawRollout`. -/
theorem arbitrageRawRollout_def {H : ℕ} (δ q₀ b₀ : ℝ) (u : Fin H → ℝ) (k : ℕ) :
    arbitrageRawRollout δ q₀ b₀ u k =
      cellTrajectory δ q₀
        (fun j ↦ if j = 0 then b₀ else if hj : j - 1 < H then u ⟨j - 1, hj⟩ else 0) k := rfl

/-- Initial state of `arbitrageRawRollout`. -/
@[simp, grind =]
lemma arbitrageRawRollout_zero {H : ℕ} (δ q₀ b₀ : ℝ) (u : Fin H → ℝ) :
    arbitrageRawRollout δ q₀ b₀ u 0 = q₀ := rfl

/-- One-step recurrence for `arbitrageRawRollout`. -/
@[simp, grind =]
lemma arbitrageRawRollout_succ {H : ℕ} (δ q₀ b₀ : ℝ) (u : Fin H → ℝ) (k : ℕ) :
    arbitrageRawRollout δ q₀ b₀ u (k + 1) =
      arbitrageRawRollout δ q₀ b₀ u k -
        δ * (if k = 0 then b₀ else if hk : k - 1 < H then u ⟨k - 1, hk⟩ else 0) := rfl

/-- Shifted-index feasible set of the arbitrage MPC problem, constraining
`b_{t+1}, ..., b_{t+H}` (`u : Fin H → ℝ`) and `q_{t+1}, ..., q_{t+H}`, while leaving `b_t`
(`x.1`) unconstrained by `|b_t| ≤ C * Q₀`. -/
def ArbitrageMpcRawFeasible (δ C Q₀ q₀ : ℝ) (H : ℕ) : Set (ℝ × (Fin H → ℝ)) :=
  {x | (∀ k : Fin H, |x.2 k| ≤ C * Q₀) ∧
    ∀ k : Fin H, 0 ≤ arbitrageRawRollout δ q₀ x.1 x.2 (k.1 + 1) ∧
      arbitrageRawRollout δ q₀ x.1 x.2 (k.1 + 1) ≤ Q₀}

/-- Definitional identity for `ArbitrageMpcRawFeasible`. -/
theorem arbitrageMpcRawFeasible_def (δ C Q₀ q₀ : ℝ) (H : ℕ) :
    ArbitrageMpcRawFeasible δ C Q₀ q₀ H =
      {x | (∀ k : Fin H, |x.2 k| ≤ C * Q₀) ∧
        ∀ k : Fin H, 0 ≤ arbitrageRawRollout δ q₀ x.1 x.2 (k.1 + 1) ∧
          arbitrageRawRollout δ q₀ x.1 x.2 (k.1 + 1) ≤ Q₀} := rfl

/-- Membership characterization for `ArbitrageMpcRawFeasible`. -/
@[simp, grind =]
lemma arbitrageMpcRawFeasible_iff (δ C Q₀ q₀ : ℝ) (H : ℕ) (x : ℝ × (Fin H → ℝ)) :
    x ∈ ArbitrageMpcRawFeasible δ C Q₀ q₀ H ↔
      (∀ k : Fin H, |x.2 k| ≤ C * Q₀) ∧
        ∀ k : Fin H, 0 ≤ arbitrageRawRollout δ q₀ x.1 x.2 (k.1 + 1) ∧
          arbitrageRawRollout δ q₀ x.1 x.2 (k.1 + 1) ≤ Q₀ := Iff.rfl

/-- Shifted-index objective of the arbitrage MPC problem over `x = (b_t, u)`. -/
noncomputable def arbitrageMpcRawObj (H : ℕ) (δ γ η μ ν Q₀ q₀ : ℝ) (p : Fin H → ℝ)
    (x : ℝ × (Fin H → ℝ)) : ℝ :=
  (1 / (H : ℝ)) * ∑ k : Fin H, (-(p k * x.2 k * δ) + γ * approxAgingRate μ ν Q₀ (x.2 k)) +
    η * (arbitrageRawRollout δ q₀ x.1 x.2 H - Q₀ / 2) ^ 2

/-- Definitional identity for `arbitrageMpcRawObj`. -/
theorem arbitrageMpcRawObj_def (H : ℕ) (δ γ η μ ν Q₀ q₀ : ℝ) (p : Fin H → ℝ)
    (x : ℝ × (Fin H → ℝ)) :
    arbitrageMpcRawObj H δ γ η μ ν Q₀ q₀ p x =
      (1 / (H : ℝ)) * ∑ k : Fin H, (-(p k * x.2 k * δ) + γ * approxAgingRate μ ν Q₀ (x.2 k)) +
        η * (arbitrageRawRollout δ q₀ x.1 x.2 H - Q₀ / 2) ^ 2 := rfl

/-- Pointwise evaluation of `arbitrageMpcRawObj`. -/
@[simp, grind =]
lemma arbitrageMpcRawObj_apply (H : ℕ) (δ γ η μ ν Q₀ q₀ : ℝ) (p : Fin H → ℝ)
    (x : ℝ × (Fin H → ℝ)) :
    arbitrageMpcRawObj H δ γ η μ ν Q₀ q₀ p x =
      (1 / (H : ℝ)) * ∑ k : Fin H, (-(p k * x.2 k * δ) + γ * approxAgingRate μ ν Q₀ (x.2 k)) +
        η * (arbitrageRawRollout δ q₀ x.1 x.2 H - Q₀ / 2) ^ 2 := rfl

/-- Witness illustrating the shifted-index discrepancy: under `ArbitrageMpcRawFeasible`
(`H = 2`, `δ = 1`, `C = 0.5`, `Q₀ = 4`, `q₀ = 4`), the plan `(4, ![0, 0])` is feasible in the
raw constraints while its executed first power `b_t = 4` exceeds `C * Q₀ = 2`. -/
theorem exists_rawFeasible_violating_firstPowerBound :
    ∃ x : ℝ × (Fin 2 → ℝ),
      x ∈ ArbitrageMpcRawFeasible 1 0.5 4 4 2 ∧ 0.5 * 4 < |x.1| := by
  refine ⟨(4, ![0, 0]), ⟨fun k ↦ by fin_cases k <;> norm_num, fun k ↦ ?_⟩, by norm_num⟩
  fin_cases k <;> simp [arbitrageRawRollout_succ]

end MpcFeasibility

/-! ### MPC objectives, convexity, and existence of minimizers -/

section ObjectivesAndExistence

/-- Short-term negative average arbitrage revenue `(1 / H) * ∑ k, -(p k * u k * δ)`. -/
noncomputable def arbitrageNegRevenue (H : ℕ) (δ : ℝ) (p : Fin H → ℝ) (u : Fin H → ℝ) : ℝ :=
  (1 / (H : ℝ)) * ∑ k : Fin H, (-(p k * u k * δ))

/-- Definitional identity for `arbitrageNegRevenue`. -/
theorem arbitrageNegRevenue_def (H : ℕ) (δ : ℝ) (p : Fin H → ℝ) (u : Fin H → ℝ) :
    arbitrageNegRevenue H δ p u = (1 / (H : ℝ)) * ∑ k : Fin H, (-(p k * u k * δ)) := rfl

/-- Pointwise evaluation of `arbitrageNegRevenue`. -/
@[simp, grind =]
lemma arbitrageNegRevenue_apply (H : ℕ) (δ : ℝ) (p : Fin H → ℝ) (u : Fin H → ℝ) :
    arbitrageNegRevenue H δ p u = (1 / (H : ℝ)) * ∑ k : Fin H, (-(p k * u k * δ)) := rfl

/-- Zero control yields zero negative revenue. -/
theorem arbitrageNegRevenue_zero (H : ℕ) (δ : ℝ) (p : Fin H → ℝ) :
    arbitrageNegRevenue H δ p 0 = 0 := by simp [arbitrageNegRevenue_apply]

/-- Convexity of `arbitrageNegRevenue H δ p` on `Set.univ` (as a linear functional). -/
theorem convexOn_arbitrageNegRevenue (H : ℕ) (δ : ℝ) (p : Fin H → ℝ) :
    ConvexOn ℝ Set.univ (arbitrageNegRevenue H δ p) := by
  refine ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ ?_⟩
  simp only [arbitrageNegRevenue_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hlin : ∑ k : Fin H, (-(p k * (a * u k + b * v k) * δ)) =
      a * ∑ k : Fin H, (-(p k * u k * δ)) + b * ∑ k : Fin H, (-(p k * v k * δ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlin]
  exact le_of_eq (by ring)

/-- Continuity of `arbitrageNegRevenue H δ p` on `Fin H → ℝ`. -/
theorem continuous_arbitrageNegRevenue (H : ℕ) (δ : ℝ) (p : Fin H → ℝ) :
    Continuous (arbitrageNegRevenue H δ p) := by
  unfold arbitrageNegRevenue
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦ ?_)
  exact ((continuous_const.mul (continuous_apply k)).mul continuous_const).neg

/-- Terminal half-capacity deviation penalty `η * (arbitrageRollout δ q₀ u H - Q₀ / 2) ^ 2`. -/
noncomputable def arbitrageTerminalPenalty (Q₀ η δ q₀ : ℝ) (H : ℕ) (u : Fin H → ℝ) : ℝ :=
  η * (arbitrageRollout δ q₀ u H - Q₀ / 2) ^ 2

/-- Definitional identity for `arbitrageTerminalPenalty`. -/
theorem arbitrageTerminalPenalty_def (Q₀ η δ q₀ : ℝ) (H : ℕ) (u : Fin H → ℝ) :
    arbitrageTerminalPenalty Q₀ η δ q₀ H u = η * (arbitrageRollout δ q₀ u H - Q₀ / 2) ^ 2 := rfl

/-- Pointwise evaluation of `arbitrageTerminalPenalty`. -/
@[simp, grind =]
lemma arbitrageTerminalPenalty_apply (Q₀ η δ q₀ : ℝ) (H : ℕ) (u : Fin H → ℝ) :
    arbitrageTerminalPenalty Q₀ η δ q₀ H u = η * (arbitrageRollout δ q₀ u H - Q₀ / 2) ^ 2 := rfl

/-- Nonnegativity of `arbitrageTerminalPenalty` when `0 ≤ η`. -/
theorem arbitrageTerminalPenalty_nonneg {Q₀ η : ℝ} (hη : 0 ≤ η) (δ q₀ : ℝ) (H : ℕ)
    (u : Fin H → ℝ) : 0 ≤ arbitrageTerminalPenalty Q₀ η δ q₀ H u :=
  mul_nonneg hη (sq_nonneg _)

/-- Vanishing of `arbitrageTerminalPenalty` at `u = 0` when starting at half capacity
`q₀ = Q₀ / 2`. -/
theorem arbitrageTerminalPenalty_zero_at_halfCap (Q₀ η δ : ℝ) (H : ℕ) :
    arbitrageTerminalPenalty Q₀ η δ (Q₀ / 2) H 0 = 0 := by
  simp [arbitrageTerminalPenalty_apply, arbitrageRollout_zero_control]

/-- Convexity of `arbitrageTerminalPenalty Q₀ η δ q₀ H` on `Set.univ` when `0 ≤ η`. -/
theorem convexOn_arbitrageTerminalPenalty {Q₀ η : ℝ} (hη : 0 ≤ η) (δ q₀ : ℝ) (H : ℕ) :
    ConvexOn ℝ Set.univ (arbitrageTerminalPenalty Q₀ η δ q₀ H) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [arbitrageTerminalPenalty_apply, smul_eq_mul]
  rw [arbitrageRollout_affine_combo δ q₀ hab H]
  set x : ℝ := arbitrageRollout δ q₀ u H - Q₀ / 2
  set y : ℝ := arbitrageRollout δ q₀ v H - Q₀ / 2
  have hlin : a * arbitrageRollout δ q₀ u H + b * arbitrageRollout δ q₀ v H - Q₀ / 2 =
      a * x + b * y := by
    dsimp only [x, y]
    calc a * arbitrageRollout δ q₀ u H + b * arbitrageRollout δ q₀ v H - Q₀ / 2
        = a * arbitrageRollout δ q₀ u H + b * arbitrageRollout δ q₀ v H - (a + b) * (Q₀ / 2) := by
          rw [hab, one_mul]
      _ = a * (arbitrageRollout δ q₀ u H - Q₀ / 2) +
            b * (arbitrageRollout δ q₀ v H - Q₀ / 2) := by ring
  rw [hlin]
  have hsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
          = a * (a + b) * x ^ 2 + b * (a + b) * y ^ 2 - (a * x + b * y) ^ 2 := by
            rw [hab, mul_one, mul_one]
        _ = a * b * (x - y) ^ 2 := by ring
    have hnonneg : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  calc η * (a * x + b * y) ^ 2
      ≤ η * (a * x ^ 2 + b * y ^ 2) := mul_le_mul_of_nonneg_left hsq hη
    _ = a * (η * x ^ 2) + b * (η * y ^ 2) := by ring

/-- Continuity of `arbitrageTerminalPenalty Q₀ η δ q₀ H` on `Fin H → ℝ`. -/
theorem continuous_arbitrageTerminalPenalty (Q₀ η δ q₀ : ℝ) (H : ℕ) :
    Continuous (arbitrageTerminalPenalty Q₀ η δ q₀ H) := by
  unfold arbitrageTerminalPenalty
  exact continuous_const.mul (((continuous_arbitrageRollout δ q₀ H).sub continuous_const).pow 2)

/-- Primary short-term arbitrage objective combining negative average revenue and terminal
half-capacity penalty. -/
noncomputable def arbitragePrimaryObj (H : ℕ) (δ η Q₀ q₀ : ℝ) (p : Fin H → ℝ)
    (u : Fin H → ℝ) : ℝ :=
  arbitrageNegRevenue H δ p u + arbitrageTerminalPenalty Q₀ η δ q₀ H u

/-- Definitional identity for `arbitragePrimaryObj`. -/
theorem arbitragePrimaryObj_def (H : ℕ) (δ η Q₀ q₀ : ℝ) (p : Fin H → ℝ) (u : Fin H → ℝ) :
    arbitragePrimaryObj H δ η Q₀ q₀ p u =
      arbitrageNegRevenue H δ p u + arbitrageTerminalPenalty Q₀ η δ q₀ H u :=
  rfl

/-- Pointwise evaluation of `arbitragePrimaryObj`. -/
@[simp, grind =]
lemma arbitragePrimaryObj_apply (H : ℕ) (δ η Q₀ q₀ : ℝ) (p : Fin H → ℝ) (u : Fin H → ℝ) :
    arbitragePrimaryObj H δ η Q₀ q₀ p u =
      arbitrageNegRevenue H δ p u + arbitrageTerminalPenalty Q₀ η δ q₀ H u :=
  rfl

/-- Convexity of `arbitragePrimaryObj H δ η Q₀ q₀ p` on `Set.univ` when `0 ≤ η`. -/
theorem convexOn_arbitragePrimaryObj {H : ℕ} {δ η Q₀ q₀ : ℝ} (hη : 0 ≤ η) (p : Fin H → ℝ) :
    ConvexOn ℝ Set.univ (arbitragePrimaryObj H δ η Q₀ q₀ p) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have h1 := (convexOn_arbitrageNegRevenue H δ p).2 (x := u) trivial (y := v) trivial ha hb hab
  have h2 := (convexOn_arbitrageTerminalPenalty (Q₀ := Q₀) hη δ q₀ H).2
    (x := u) trivial (y := v) trivial ha hb hab
  simp only [arbitragePrimaryObj_apply, smul_eq_mul] at h1 h2 ⊢
  linarith

/-- Continuity of `arbitragePrimaryObj H δ η Q₀ q₀ p` on `Fin H → ℝ`. -/
theorem continuous_arbitragePrimaryObj (H : ℕ) (δ η Q₀ q₀ : ℝ) (p : Fin H → ℝ) :
    Continuous (arbitragePrimaryObj H δ η Q₀ q₀ p) :=
  (continuous_arbitrageNegRevenue H δ p).add (continuous_arbitrageTerminalPenalty Q₀ η δ q₀ H)

/-- Short-term average approximate aging objective `(1 / H) * ∑ k, approxAgingRate μ ν Q₀ (u k)`. -/
noncomputable def arbitrageAgingObj (H : ℕ) (μ ν Q₀ : ℝ) (u : Fin H → ℝ) : ℝ :=
  (1 / (H : ℝ)) * ∑ k : Fin H, approxAgingRate μ ν Q₀ (u k)

/-- Definitional identity for `arbitrageAgingObj`. -/
theorem arbitrageAgingObj_def (H : ℕ) (μ ν Q₀ : ℝ) (u : Fin H → ℝ) :
    arbitrageAgingObj H μ ν Q₀ u = (1 / (H : ℝ)) * ∑ k : Fin H, approxAgingRate μ ν Q₀ (u k) := rfl

/-- Pointwise evaluation of `arbitrageAgingObj`. -/
@[simp, grind =]
lemma arbitrageAgingObj_apply (H : ℕ) (μ ν Q₀ : ℝ) (u : Fin H → ℝ) :
    arbitrageAgingObj H μ ν Q₀ u = (1 / (H : ℝ)) * ∑ k : Fin H, approxAgingRate μ ν Q₀ (u k) := rfl

/-- Zero control yields zero approximate aging objective. -/
theorem arbitrageAgingObj_zero (H : ℕ) (μ ν Q₀ : ℝ) :
    arbitrageAgingObj H μ ν Q₀ 0 = 0 := by simp [arbitrageAgingObj_apply, approxAgingRate_apply]

/-- Nonnegativity of `arbitrageAgingObj` when `0 ≤ μ` and `0 ≤ 1 + ν * (Q₀ / 2)`. -/
theorem arbitrageAgingObj_nonneg {H : ℕ} {μ ν Q₀ : ℝ} (hμ : 0 ≤ μ)
    (hνQ : 0 ≤ 1 + ν * (Q₀ / 2)) (u : Fin H → ℝ) :
    0 ≤ arbitrageAgingObj H μ ν Q₀ u := by
  rw [arbitrageAgingObj_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ approxAgingRate_nonneg hμ hνQ (u k))

/-- Convexity of `arbitrageAgingObj H μ ν Q₀` on `Set.univ` when `0 ≤ μ` and
`0 ≤ 1 + ν * (Q₀ / 2)`. -/
theorem convexOn_arbitrageAgingObj {H : ℕ} {μ ν Q₀ : ℝ} (hμ : 0 ≤ μ)
    (hνQ : 0 ≤ 1 + ν * (Q₀ / 2)) :
    ConvexOn ℝ Set.univ (arbitrageAgingObj H μ ν Q₀) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [arbitrageAgingObj_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hH : (0 : ℝ) ≤ 1 / (H : ℝ) := by positivity
  have hsum : ∑ k : Fin H, approxAgingRate μ ν Q₀ (a * u k + b * v k) ≤
      a * ∑ k : Fin H, approxAgingRate μ ν Q₀ (u k) +
        b * ∑ k : Fin H, approxAgingRate μ ν Q₀ (v k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ (convexOn_approxAgingRate hμ hνQ).2 trivial trivial ha hb hab
  calc (1 / (H : ℝ)) * ∑ k : Fin H, approxAgingRate μ ν Q₀ (a * u k + b * v k)
      ≤ (1 / (H : ℝ)) * (a * ∑ k : Fin H, approxAgingRate μ ν Q₀ (u k) +
          b * ∑ k : Fin H, approxAgingRate μ ν Q₀ (v k)) :=
        mul_le_mul_of_nonneg_left hsum hH
    _ = a * ((1 / (H : ℝ)) * ∑ k : Fin H, approxAgingRate μ ν Q₀ (u k)) +
          b * ((1 / (H : ℝ)) * ∑ k : Fin H, approxAgingRate μ ν Q₀ (v k)) := by ring

/-- Continuity of `arbitrageAgingObj H μ ν Q₀` on `Fin H → ℝ`. -/
theorem continuous_arbitrageAgingObj (H : ℕ) (μ ν Q₀ : ℝ) :
    Continuous (arbitrageAgingObj H μ ν Q₀) := by
  unfold arbitrageAgingObj
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦ ?_)
  simp only [approxAgingRate_apply]
  exact continuous_const.mul (continuous_abs.comp (continuous_apply k))

/-- Scalarized short-term arbitrage MPC objective combining primary objective and `γ`-weighted
approximate aging objective. -/
noncomputable def arbitrageMpcObj (H : ℕ) (δ γ η μ ν Q₀ q₀ : ℝ) (p : Fin H → ℝ)
    (u : Fin H → ℝ) : ℝ :=
  arbitragePrimaryObj H δ η Q₀ q₀ p u + γ * arbitrageAgingObj H μ ν Q₀ u

/-- Definitional identity for `arbitrageMpcObj`. -/
theorem arbitrageMpcObj_def (H : ℕ) (δ γ η μ ν Q₀ q₀ : ℝ) (p : Fin H → ℝ) (u : Fin H → ℝ) :
    arbitrageMpcObj H δ γ η μ ν Q₀ q₀ p u =
      arbitragePrimaryObj H δ η Q₀ q₀ p u + γ * arbitrageAgingObj H μ ν Q₀ u := rfl

/-- Pointwise evaluation of `arbitrageMpcObj`. -/
@[simp, grind =]
lemma arbitrageMpcObj_apply (H : ℕ) (δ γ η μ ν Q₀ q₀ : ℝ) (p : Fin H → ℝ) (u : Fin H → ℝ) :
    arbitrageMpcObj H δ γ η μ ν Q₀ q₀ p u =
      arbitragePrimaryObj H δ η Q₀ q₀ p u + γ * arbitrageAgingObj H μ ν Q₀ u := rfl

/-- Convexity of `arbitrageMpcObj H δ γ η μ ν Q₀ q₀ p` on `Set.univ` when `0 ≤ γ`, `0 ≤ η`,
`0 ≤ μ`, and `0 ≤ 1 + ν * (Q₀ / 2)`. -/
theorem convexOn_arbitrageMpcObj {H : ℕ} {δ γ η μ ν Q₀ q₀ : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (hμ : 0 ≤ μ) (hνQ : 0 ≤ 1 + ν * (Q₀ / 2)) (p : Fin H → ℝ) :
    ConvexOn ℝ Set.univ (arbitrageMpcObj H δ γ η μ ν Q₀ q₀ p) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have h1 := (convexOn_arbitragePrimaryObj (δ := δ) (Q₀ := Q₀) (q₀ := q₀) hη p).2
    (x := u) trivial (y := v) trivial ha hb hab
  have h2 := (convexOn_arbitrageAgingObj (H := H) hμ hνQ).2
    (x := u) trivial (y := v) trivial ha hb hab
  simp only [arbitrageMpcObj_apply, smul_eq_mul] at h1 h2 ⊢
  nlinarith

/-- Continuity of `arbitrageMpcObj H δ γ η μ ν Q₀ q₀ p` on `Fin H → ℝ`. -/
theorem continuous_arbitrageMpcObj (H : ℕ) (δ γ η μ ν Q₀ q₀ : ℝ) (p : Fin H → ℝ) :
    Continuous (arbitrageMpcObj H δ γ η μ ν Q₀ q₀ p) :=
  (continuous_arbitragePrimaryObj H δ η Q₀ q₀ p).add
    (continuous_const.mul (continuous_arbitrageAgingObj H μ ν Q₀))

/-- Existence of a global minimizer of `arbitrageMpcObj` on `ArbitrageFeasible δ C Q₀ q₀ H`
whenever `0 ≤ C`, `0 ≤ Q₀`, and `0 ≤ q₀ ≤ Q₀`. -/
theorem exists_isMinOn_arbitrageMpcObj (H : ℕ) {δ γ η μ ν C Q₀ q₀ : ℝ}
    (hC : 0 ≤ C) (hQ₀ : 0 ≤ Q₀) (hq₀ : 0 ≤ q₀) (hqQ : q₀ ≤ Q₀) (p : Fin H → ℝ) :
    ∃ uStar ∈ ArbitrageFeasible δ C Q₀ q₀ H,
      IsMinOn (arbitrageMpcObj H δ γ η μ ν Q₀ q₀ p) (ArbitrageFeasible δ C Q₀ q₀ H) uStar :=
  (isCompact_arbitrageFeasible δ C Q₀ q₀ H).exists_isMinOn
    ⟨0, zero_mem_arbitrageFeasible hC hQ₀ hq₀ hqQ⟩
    (continuous_arbitrageMpcObj H δ γ η μ ν Q₀ q₀ p).continuousOn

end ObjectivesAndExistence

/-! ### Bi-objective Pareto efficiency and monotone trade-off theorems -/

section MultiobjectiveAndTradeoffs

/-- Two-criterion objective map `(arbitragePrimaryObj, arbitrageAgingObj)` on `Fin H → ℝ` indexed
by `Fin 2`. -/
noncomputable def arbitrageBiObj (H : ℕ) (δ η μ ν Q₀ q₀ : ℝ) (p : Fin H → ℝ)
    (u : Fin H → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then arbitragePrimaryObj H δ η Q₀ q₀ p u else arbitrageAgingObj H μ ν Q₀ u

/-- Definitional identity for `arbitrageBiObj`. -/
theorem arbitrageBiObj_def (H : ℕ) (δ η μ ν Q₀ q₀ : ℝ) (p : Fin H → ℝ)
    (u : Fin H → ℝ) (i : Fin 2) :
    arbitrageBiObj H δ η μ ν Q₀ q₀ p u i =
      if i = 0 then arbitragePrimaryObj H δ η Q₀ q₀ p u else arbitrageAgingObj H μ ν Q₀ u := rfl

/-- Pointwise evaluation of `arbitrageBiObj`. -/
@[simp, grind =]
lemma arbitrageBiObj_apply (H : ℕ) (δ η μ ν Q₀ q₀ : ℝ) (p : Fin H → ℝ)
    (u : Fin H → ℝ) (i : Fin 2) :
    arbitrageBiObj H δ η μ ν Q₀ q₀ p u i =
      if i = 0 then arbitragePrimaryObj H δ η Q₀ q₀ p u else arbitrageAgingObj H μ ν Q₀ u := rfl

/-- Coordinate `0` of `arbitrageBiObj` is `arbitragePrimaryObj`. -/
theorem arbitrageBiObj_zero (H : ℕ) (δ η μ ν Q₀ q₀ : ℝ) (p : Fin H → ℝ) (u : Fin H → ℝ) :
    arbitrageBiObj H δ η μ ν Q₀ q₀ p u 0 = arbitragePrimaryObj H δ η Q₀ q₀ p u := rfl

/-- Coordinate `1` of `arbitrageBiObj` is `arbitrageAgingObj`. -/
theorem arbitrageBiObj_one (H : ℕ) (δ η μ ν Q₀ q₀ : ℝ) (p : Fin H → ℝ) (u : Fin H → ℝ) :
    arbitrageBiObj H δ η μ ν Q₀ q₀ p u 1 = arbitrageAgingObj H μ ν Q₀ u := rfl

/-- Exact weighted-sum scalarization bridge expressing `arbitrageMpcObj` as
`Multiobjective.weightedObj ![1, γ] (arbitrageBiObj ...)`. -/
theorem arbitrageMpcObj_eq_weightedObj (H : ℕ) (δ γ η μ ν Q₀ q₀ : ℝ) (p : Fin H → ℝ)
    (u : Fin H → ℝ) :
    arbitrageMpcObj H δ γ η μ ν Q₀ q₀ p u =
      Multiobjective.weightedObj ![1, γ] (arbitrageBiObj H δ η μ ν Q₀ q₀ p) u := by
  simp [arbitrageMpcObj_apply, arbitrageBiObj_apply]

/-- For `γ > 0`, every feasible minimizer of `arbitrageMpcObj` is Pareto efficient for the
bi-objective `(arbitragePrimaryObj, arbitrageAgingObj)` problem. -/
theorem arbitrageMpcMinimizer_isEfficient {H : ℕ} {δ γ η μ ν C Q₀ q₀ : ℝ} (hγ : 0 < γ)
    {p uStar : Fin H → ℝ} (huStar : uStar ∈ ArbitrageFeasible δ C Q₀ q₀ H)
    (hmin : IsMinOn (arbitrageMpcObj H δ γ η μ ν Q₀ q₀ p)
      (ArbitrageFeasible δ C Q₀ q₀ H) uStar) :
    Multiobjective.IsEfficient (ArbitrageFeasible δ C Q₀ q₀ H)
      (arbitrageBiObj H δ η μ ν Q₀ q₀ p) uStar := by
  refine Multiobjective.isEfficient_of_isMinOn_weightedObj (w := ![1, γ]) huStar
    (fun i ↦ by fin_cases i <;> [exact zero_lt_one; exact hγ]) ?_
  intro u hu
  change Multiobjective.weightedObj ![1, γ] (arbitrageBiObj H δ η μ ν Q₀ q₀ p) uStar ≤
    Multiobjective.weightedObj ![1, γ] (arbitrageBiObj H δ η μ ν Q₀ q₀ p) u
  rw [← arbitrageMpcObj_eq_weightedObj, ← arbitrageMpcObj_eq_weightedObj]
  exact hmin hu

/-- For `γ > 0`, every feasible minimizer of `arbitrageMpcObj` is Geoffrion properly efficient for
the bi-objective `(arbitragePrimaryObj, arbitrageAgingObj)` problem. -/
theorem arbitrageMpcMinimizer_isGeoffrionProperlyEfficient {H : ℕ} {δ γ η μ ν C Q₀ q₀ : ℝ}
    (hγ : 0 < γ) {p uStar : Fin H → ℝ} (huStar : uStar ∈ ArbitrageFeasible δ C Q₀ q₀ H)
    (hmin : IsMinOn (arbitrageMpcObj H δ γ η μ ν Q₀ q₀ p)
      (ArbitrageFeasible δ C Q₀ q₀ H) uStar) :
    Multiobjective.IsGeoffrionProperlyEfficient (ArbitrageFeasible δ C Q₀ q₀ H)
      (arbitrageBiObj H δ η μ ν Q₀ q₀ p) uStar := by
  refine Multiobjective.isGeoffrionProperlyEfficient_of_isMinOn_weightedObj (w := ![1, γ]) huStar
    (fun i ↦ by fin_cases i <;> [exact zero_lt_one; exact hγ]) ?_
  intro u hu
  change Multiobjective.weightedObj ![1, γ] (arbitrageBiObj H δ η μ ν Q₀ q₀ p) uStar ≤
    Multiobjective.weightedObj ![1, γ] (arbitrageBiObj H δ η μ ν Q₀ q₀ p) u
  rw [← arbitrageMpcObj_eq_weightedObj, ← arbitrageMpcObj_eq_weightedObj]
  exact hmin hu

/-- **Convex Geoffrion characterization for arbitrage MPC**: when `0 ≤ η`, `0 ≤ μ`, and
`0 ≤ 1 + ν * (Q₀ / 2)`, a feasible plan `uStar` is Geoffrion properly efficient for
`(arbitragePrimaryObj, arbitrageAgingObj)` if and only if it minimizes `arbitrageMpcObj` on
`ArbitrageFeasible δ C Q₀ q₀ H` for some `γ > 0`. -/
theorem isGeoffrionProperlyEfficient_iff_exists_pos_gamma_isMinOn {H : ℕ}
    {δ η μ ν C Q₀ q₀ : ℝ} (hη : 0 ≤ η) (hμ : 0 ≤ μ) (hνQ : 0 ≤ 1 + ν * (Q₀ / 2))
    {p uStar : Fin H → ℝ} :
    Multiobjective.IsGeoffrionProperlyEfficient (ArbitrageFeasible δ C Q₀ q₀ H)
        (arbitrageBiObj H δ η μ ν Q₀ q₀ p) uStar ↔
      uStar ∈ ArbitrageFeasible δ C Q₀ q₀ H ∧
        ∃ γ : ℝ, 0 < γ ∧
          IsMinOn (arbitrageMpcObj H δ γ η μ ν Q₀ q₀ p)
            (ArbitrageFeasible δ C Q₀ q₀ H) uStar := by
  have hS : Convex ℝ (ArbitrageFeasible δ C Q₀ q₀ H) := convex_arbitrageFeasible δ C Q₀ q₀ H
  have hJ : ∀ i : Fin 2, ConvexOn ℝ (ArbitrageFeasible δ C Q₀ q₀ H)
      (fun u ↦ arbitrageBiObj H δ η μ ν Q₀ q₀ p u i) := fun i ↦ by
    fin_cases i
    · exact (convexOn_arbitragePrimaryObj hη p).subset (Set.subset_univ _) hS
    · exact (convexOn_arbitrageAgingObj hμ hνQ).subset (Set.subset_univ _) hS
  rw [Multiobjective.isGeoffrionProperlyEfficient_iff_exists_pos_weights_isMinOn hS hJ]
  refine and_congr_right fun huStar ↦ ?_
  constructor
  · rintro ⟨w, hw, hmin⟩
    have hw0 : 0 < w 0 := hw 0
    have hw1 : 0 < w 1 := hw 1
    refine ⟨w 1 / w 0, div_pos hw1 hw0, fun u hu ↦ ?_⟩
    have hle : Multiobjective.weightedObj w (arbitrageBiObj H δ η μ ν Q₀ q₀ p) uStar ≤
        Multiobjective.weightedObj w (arbitrageBiObj H δ η μ ν Q₀ q₀ p) u := hmin hu
    simp only [Multiobjective.weightedObj_fin_two, arbitrageBiObj_zero, arbitrageBiObj_one] at hle
    change arbitrageMpcObj H δ (w 1 / w 0) η μ ν Q₀ q₀ p uStar ≤
      arbitrageMpcObj H δ (w 1 / w 0) η μ ν Q₀ q₀ p u
    simp only [arbitrageMpcObj_apply]
    have hdiv : (w 0 * arbitragePrimaryObj H δ η Q₀ q₀ p uStar +
        w 1 * arbitrageAgingObj H μ ν Q₀ uStar) / w 0 ≤
        (w 0 * arbitragePrimaryObj H δ η Q₀ q₀ p u +
        w 1 * arbitrageAgingObj H μ ν Q₀ u) / w 0 :=
      div_le_div_of_nonneg_right hle hw0.le
    have heq1 : (w 0 * arbitragePrimaryObj H δ η Q₀ q₀ p uStar +
        w 1 * arbitrageAgingObj H μ ν Q₀ uStar) / w 0 =
        arbitragePrimaryObj H δ η Q₀ q₀ p uStar +
          (w 1 / w 0) * arbitrageAgingObj H μ ν Q₀ uStar := by
      field_simp [hw0.ne']
    have heq2 : (w 0 * arbitragePrimaryObj H δ η Q₀ q₀ p u +
        w 1 * arbitrageAgingObj H μ ν Q₀ u) / w 0 =
        arbitragePrimaryObj H δ η Q₀ q₀ p u +
          (w 1 / w 0) * arbitrageAgingObj H μ ν Q₀ u := by
      field_simp [hw0.ne']
    linarith
  · rintro ⟨γ, hγ, hmin⟩
    refine ⟨![1, γ], fun i ↦ by fin_cases i <;> [exact zero_lt_one; exact hγ], fun u hu ↦ ?_⟩
    change Multiobjective.weightedObj ![1, γ] (arbitrageBiObj H δ η μ ν Q₀ q₀ p) uStar ≤
      Multiobjective.weightedObj ![1, γ] (arbitrageBiObj H δ η μ ν Q₀ q₀ p) u
    rw [← arbitrageMpcObj_eq_weightedObj, ← arbitrageMpcObj_eq_weightedObj]
    exact hmin hu

/-- **Monotone trade-off (aging vs `γ`)**: increasing the aging penalty weight `γ₁ < γ₂` never
increases the optimal approximate aging objective. -/
theorem arbitrage_tradeoff_aging_antitone {H : ℕ} {δ γ₁ γ₂ η μ ν C Q₀ q₀ : ℝ}
    (hγ : γ₁ < γ₂) {p u₁ u₂ : Fin H → ℝ}
    (hu₁ : u₁ ∈ ArbitrageFeasible δ C Q₀ q₀ H) (hu₂ : u₂ ∈ ArbitrageFeasible δ C Q₀ q₀ H)
    (hmin₁ : IsMinOn (arbitrageMpcObj H δ γ₁ η μ ν Q₀ q₀ p)
      (ArbitrageFeasible δ C Q₀ q₀ H) u₁)
    (hmin₂ : IsMinOn (arbitrageMpcObj H δ γ₂ η μ ν Q₀ q₀ p)
      (ArbitrageFeasible δ C Q₀ q₀ H) u₂) :
    arbitrageAgingObj H μ ν Q₀ u₂ ≤ arbitrageAgingObj H μ ν Q₀ u₁ := by
  have h12 : arbitrageMpcObj H δ γ₁ η μ ν Q₀ q₀ p u₁ ≤
      arbitrageMpcObj H δ γ₁ η μ ν Q₀ q₀ p u₂ := hmin₁ hu₂
  have h21 : arbitrageMpcObj H δ γ₂ η μ ν Q₀ q₀ p u₂ ≤
      arbitrageMpcObj H δ γ₂ η μ ν Q₀ q₀ p u₁ := hmin₂ hu₁
  simp only [arbitrageMpcObj_apply] at h12 h21
  have hmul : (γ₂ - γ₁) * arbitrageAgingObj H μ ν Q₀ u₂ ≤
      (γ₂ - γ₁) * arbitrageAgingObj H μ ν Q₀ u₁ := by
    linarith
  exact le_of_mul_le_mul_left hmul (sub_pos.mpr hγ)

/-- **Monotone trade-off (primary objective vs `γ`)**: for `0 ≤ γ₁ < γ₂`, increasing the aging
weight never improves (i.e., never decreases) the optimal primary objective
`arbitragePrimaryObj`. -/
theorem arbitrage_tradeoff_primary_monotone {H : ℕ} {δ γ₁ γ₂ η μ ν C Q₀ q₀ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂) {p u₁ u₂ : Fin H → ℝ}
    (hu₁ : u₁ ∈ ArbitrageFeasible δ C Q₀ q₀ H) (hu₂ : u₂ ∈ ArbitrageFeasible δ C Q₀ q₀ H)
    (hmin₁ : IsMinOn (arbitrageMpcObj H δ γ₁ η μ ν Q₀ q₀ p)
      (ArbitrageFeasible δ C Q₀ q₀ H) u₁)
    (hmin₂ : IsMinOn (arbitrageMpcObj H δ γ₂ η μ ν Q₀ q₀ p)
      (ArbitrageFeasible δ C Q₀ q₀ H) u₂) :
    arbitragePrimaryObj H δ η Q₀ q₀ p u₁ ≤ arbitragePrimaryObj H δ η Q₀ q₀ p u₂ := by
  have hage := arbitrage_tradeoff_aging_antitone hγ hu₁ hu₂ hmin₁ hmin₂
  have h12 : arbitrageMpcObj H δ γ₁ η μ ν Q₀ q₀ p u₁ ≤
      arbitrageMpcObj H δ γ₁ η μ ν Q₀ q₀ p u₂ := hmin₁ hu₂
  simp only [arbitrageMpcObj_apply] at h12
  have hγage : γ₁ * arbitrageAgingObj H μ ν Q₀ u₂ ≤ γ₁ * arbitrageAgingObj H μ ν Q₀ u₁ :=
    mul_le_mul_of_nonneg_left hage hγ₁
  linarith

/-- When `η = 0` and `0 ≤ γ₁ < γ₂`, larger aging weight `γ` yields weakly smaller average
arbitrage revenue `(1 / H) * ∑ k, p k * u k * δ`. -/
theorem arbitrage_tradeoff_avgRevenue_antitone_of_eta_zero {H : ℕ} {δ γ₁ γ₂ μ ν C Q₀ q₀ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂) {p u₁ u₂ : Fin H → ℝ}
    (hu₁ : u₁ ∈ ArbitrageFeasible δ C Q₀ q₀ H) (hu₂ : u₂ ∈ ArbitrageFeasible δ C Q₀ q₀ H)
    (hmin₁ : IsMinOn (arbitrageMpcObj H δ γ₁ 0 μ ν Q₀ q₀ p)
      (ArbitrageFeasible δ C Q₀ q₀ H) u₁)
    (hmin₂ : IsMinOn (arbitrageMpcObj H δ γ₂ 0 μ ν Q₀ q₀ p)
      (ArbitrageFeasible δ C Q₀ q₀ H) u₂) :
    (1 / (H : ℝ)) * ∑ k : Fin H, p k * u₂ k * δ ≤
      (1 / (H : ℝ)) * ∑ k : Fin H, p k * u₁ k * δ := by
  have hprim := arbitrage_tradeoff_primary_monotone hγ₁ hγ hu₁ hu₂ hmin₁ hmin₂
  simp only [arbitragePrimaryObj_apply, arbitrageNegRevenue_apply,
    arbitrageTerminalPenalty_apply, zero_mul, add_zero, Finset.sum_neg_distrib, mul_neg] at hprim
  linarith

/-- Single-step arbitrage MPC objective as a function of discharge power `b` and price `p₀`. -/
noncomputable def singleStepMpcCost (δ γ η μ ν Q₀ q₀ p₀ b : ℝ) : ℝ :=
  -(p₀ * b * δ) + η * (q₀ - δ * b - Q₀ / 2) ^ 2 + γ * approxAgingRate μ ν Q₀ b

/-- Definitional identity for `singleStepMpcCost`. -/
theorem singleStepMpcCost_def (δ γ η μ ν Q₀ q₀ p₀ b : ℝ) :
    singleStepMpcCost δ γ η μ ν Q₀ q₀ p₀ b =
      -(p₀ * b * δ) + η * (q₀ - δ * b - Q₀ / 2) ^ 2 + γ * approxAgingRate μ ν Q₀ b :=
  rfl

/-- Pointwise evaluation of `singleStepMpcCost`. -/
@[simp, grind =]
lemma singleStepMpcCost_apply (δ γ η μ ν Q₀ q₀ p₀ b : ℝ) :
    singleStepMpcCost δ γ η μ ν Q₀ q₀ p₀ b =
      -(p₀ * b * δ) + η * (q₀ - δ * b - Q₀ / 2) ^ 2 + γ * approxAgingRate μ ν Q₀ b :=
  rfl

/-- For `δ > 0`, `singleStepMpcCost` has strict decreasing differences in `(b, p₀)` on
`ℝ × ℝ`. -/
theorem singleStepMpcCost_hasStrictDecreasingDifferencesOn_price {δ : ℝ} (hδ : 0 < δ)
    (γ η μ ν Q₀ q₀ : ℝ) :
    Optimization.HasStrictDecreasingDifferencesOn
      (fun b p₀ ↦ singleStepMpcCost δ γ η μ ν Q₀ q₀ p₀ b) Set.univ Set.univ := by
  intro b₁ _ b₂ _ hb p₁ _ p₂ _ hp
  simp only [singleStepMpcCost_apply]
  have hprod : 0 < δ * (b₂ - b₁) * (p₂ - p₁) :=
    mul_pos (mul_pos hδ (sub_pos.mpr hb)) (sub_pos.mpr hp)
  linarith

/-- By Topkis monotonicity (`Optimization.le_of_lt_of_isMinOn_of_hasStrictDecreasingDifferencesOn`),
higher electricity price `p₁ < p₂` yields weakly higher optimal single-step discharge `b₁ ≤ b₂`
on any box interval `[lo, hi]`. -/
theorem singleStepMpcCost_discharge_monotone_price {δ : ℝ} (hδ : 0 < δ)
    (γ η μ ν Q₀ q₀ lo hi p₁ p₂ b₁ b₂ : ℝ) (hp : p₁ < p₂)
    (hb₁ : b₁ ∈ Set.Icc lo hi) (hb₂ : b₂ ∈ Set.Icc lo hi)
    (hmin₁ : IsMinOn (fun b ↦ singleStepMpcCost δ γ η μ ν Q₀ q₀ p₁ b) (Set.Icc lo hi) b₁)
    (hmin₂ : IsMinOn (fun b ↦ singleStepMpcCost δ γ η μ ν Q₀ q₀ p₂ b) (Set.Icc lo hi) b₂) :
    b₁ ≤ b₂ := by
  by_contra hlt
  push Not at hlt
  have h1 : singleStepMpcCost δ γ η μ ν Q₀ q₀ p₁ b₁ ≤
      singleStepMpcCost δ γ η μ ν Q₀ q₀ p₁ b₂ := hmin₁ hb₂
  have h2 : singleStepMpcCost δ γ η μ ν Q₀ q₀ p₂ b₂ ≤
      singleStepMpcCost δ γ η μ ν Q₀ q₀ p₂ b₁ := hmin₂ hb₁
  have hdiff := singleStepMpcCost_hasStrictDecreasingDifferencesOn_price hδ γ η μ ν Q₀ q₀
    trivial trivial hlt trivial trivial hp
  linarith

end MultiobjectiveAndTradeoffs

/-! ### Zero-cycling idle threshold and receding-horizon closed-loop rollout -/

section IdleThresholdAndClosedLoop

private lemma arbitrageMpcObj_at_halfCap_zero (H : ℕ) (δ γ η μ ν Q₀ : ℝ) (p : Fin H → ℝ) :
    arbitrageMpcObj H δ γ η μ ν Q₀ (Q₀ / 2) p 0 = 0 := by
  simp [arbitrageMpcObj_apply, arbitragePrimaryObj_apply, arbitrageNegRevenue_apply,
    arbitrageTerminalPenalty_apply, arbitrageRollout_zero_control, arbitrageAgingObj_apply,
    approxAgingRate_apply]

private lemma arbitrageMpcObj_at_halfCap_eq (H : ℕ) (δ γ η μ ν Q₀ : ℝ) (p u : Fin H → ℝ) :
    arbitrageMpcObj H δ γ η μ ν Q₀ (Q₀ / 2) p u =
      (1 / (H : ℝ)) *
          ∑ k : Fin H, (-(p k * u k * δ) + γ * (μ * (1 + ν * (Q₀ / 2))) * |u k|) +
        arbitrageTerminalPenalty Q₀ η δ (Q₀ / 2) H u := by
  simp only [arbitrageMpcObj_apply, arbitragePrimaryObj_apply, arbitrageNegRevenue_apply,
    arbitrageAgingObj_apply, approxAgingRate_apply]
  rw [add_right_comm]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Zero-cycling (idle) threshold theorem**: starting at half capacity `q₀ = Q₀ / 2` with
`0 ≤ δ` and `0 ≤ η`, if `δ * |p k| ≤ γ * (μ * (1 + ν * (Q₀ / 2)))` for every period `k : Fin H`,
then the idle schedule `u = 0` minimizes `arbitrageMpcObj` globally (both on `Set.univ` and on
`ArbitrageFeasible`). -/
theorem arbitrage_idle_isMinOn_of_threshold {H : ℕ} {δ γ η μ ν C Q₀ : ℝ}
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hC : 0 ≤ C) (hQ₀ : 0 ≤ Q₀) {p : Fin H → ℝ}
    (hthr : ∀ k : Fin H, δ * |p k| ≤ γ * (μ * (1 + ν * (Q₀ / 2)))) :
    IsMinOn (arbitrageMpcObj H δ γ η μ ν Q₀ (Q₀ / 2) p) Set.univ 0 ∧
      (0 : Fin H → ℝ) ∈ ArbitrageFeasible δ C Q₀ (Q₀ / 2) H ∧
      IsMinOn (arbitrageMpcObj H δ γ η μ ν Q₀ (Q₀ / 2) p)
        (ArbitrageFeasible δ C Q₀ (Q₀ / 2) H) 0 := by
  have h0_univ : IsMinOn (arbitrageMpcObj H δ γ η μ ν Q₀ (Q₀ / 2) p) Set.univ 0 := by
    rw [isMinOn_iff]
    intro u _
    rw [arbitrageMpcObj_at_halfCap_zero, arbitrageMpcObj_at_halfCap_eq]
    have hterm_nonneg : ∀ k : Fin H,
        0 ≤ -(p k * u k * δ) + γ * (μ * (1 + ν * (Q₀ / 2))) * |u k| := fun k ↦ by
      have habs : p k * u k * δ ≤ δ * |p k| * |u k| := by
        calc p k * u k * δ ≤ |p k * u k * δ| := le_abs_self _
          _ = δ * |p k| * |u k| := by rw [abs_mul, abs_mul, abs_of_nonneg hδ]; ring
      have hdom : δ * |p k| * |u k| ≤ γ * (μ * (1 + ν * (Q₀ / 2))) * |u k| :=
        mul_le_mul_of_nonneg_right (hthr k) (abs_nonneg (u k))
      linarith
    have hsum : 0 ≤ (1 / (H : ℝ)) *
        ∑ k : Fin H, (-(p k * u k * δ) + γ * (μ * (1 + ν * (Q₀ / 2))) * |u k|) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hterm_nonneg k)
    exact add_nonneg hsum (arbitrageTerminalPenalty_nonneg hη δ (Q₀ / 2) H u)
  have hmem : (0 : Fin H → ℝ) ∈ ArbitrageFeasible δ C Q₀ (Q₀ / 2) H :=
    zero_mem_arbitrageFeasible hC hQ₀ (by linarith) (by linarith)
  exact ⟨h0_univ, hmem, fun u _ ↦ h0_univ trivial⟩

/-- **Strict zero-cycling uniqueness theorem**: if `0 < H`, `q₀ = Q₀ / 2`, `0 ≤ δ`, `0 ≤ η`, and
strict inequality `δ * |p k| < γ * (μ * (1 + ν * (Q₀ / 2)))` holds for every `k : Fin H`, then
every nonzero schedule `u ≠ 0` has strictly positive MPC cost, so `u = 0` is the unique global
minimizer. -/
theorem arbitrage_idle_unique_of_strict_threshold {H : ℕ} (hH : 0 < H) {δ γ η μ ν Q₀ : ℝ}
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) {p : Fin H → ℝ}
    (hthr : ∀ k : Fin H, δ * |p k| < γ * (μ * (1 + ν * (Q₀ / 2)))) :
    ∀ u : Fin H → ℝ, u ≠ 0 →
      arbitrageMpcObj H δ γ η μ ν Q₀ (Q₀ / 2) p 0 <
        arbitrageMpcObj H δ γ η μ ν Q₀ (Q₀ / 2) p u := by
  intro u hu
  rw [arbitrageMpcObj_at_halfCap_zero, arbitrageMpcObj_at_halfCap_eq]
  have hne : ∃ k₀ : Fin H, u k₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu (funext hall)
  obtain ⟨k₀, hk₀⟩ := hne
  have hterm_nonneg : ∀ k : Fin H,
      0 ≤ -(p k * u k * δ) + γ * (μ * (1 + ν * (Q₀ / 2))) * |u k| := fun k ↦ by
    have habs : p k * u k * δ ≤ δ * |p k| * |u k| := by
      calc p k * u k * δ ≤ |p k * u k * δ| := le_abs_self _
        _ = δ * |p k| * |u k| := by rw [abs_mul, abs_mul, abs_of_nonneg hδ]; ring
    have hdom : δ * |p k| * |u k| ≤ γ * (μ * (1 + ν * (Q₀ / 2))) * |u k| :=
      mul_le_mul_of_nonneg_right (hthr k).le (abs_nonneg (u k))
    linarith
  have hterm_pos : 0 < -(p k₀ * u k₀ * δ) + γ * (μ * (1 + ν * (Q₀ / 2))) * |u k₀| := by
    have habs : p k₀ * u k₀ * δ ≤ δ * |p k₀| * |u k₀| := by
      calc p k₀ * u k₀ * δ ≤ |p k₀ * u k₀ * δ| := le_abs_self _
        _ = δ * |p k₀| * |u k₀| := by rw [abs_mul, abs_mul, abs_of_nonneg hδ]; ring
    have hdom : δ * |p k₀| * |u k₀| < γ * (μ * (1 + ν * (Q₀ / 2))) * |u k₀| :=
      mul_lt_mul_of_pos_right (hthr k₀) (abs_pos.mpr hk₀)
    linarith
  have hsum_pos : 0 < ∑ k : Fin H,
      (-(p k * u k * δ) + γ * (μ * (1 + ν * (Q₀ / 2))) * |u k|) :=
    Finset.sum_pos' (fun k _ ↦ hterm_nonneg k) ⟨k₀, Finset.mem_univ k₀, hterm_pos⟩
  have hH_pos : (0 : ℝ) < 1 / (H : ℝ) := by positivity
  exact add_pos_of_pos_of_nonneg (mul_pos hH_pos hsum_pos)
    (arbitrageTerminalPenalty_nonneg hη δ (Q₀ / 2) H u)

/-- **Unique idling under nonnegative prices and positive terminal penalty**: if `0 < H`, `0 < δ`,
`0 < η`, `0 < γ * (μ * (1 + ν * (Q₀ / 2)))`, prices are nonnegative (`0 ≤ p k`), and
`δ * p k ≤ γ * (μ * (1 + ν * (Q₀ / 2)))` for all `k : Fin H`, then `u = 0` is the unique global
minimizer starting from `q₀ = Q₀ / 2`. -/
theorem arbitrage_idle_unique_of_nonneg_prices_terminal_pos {H : ℕ} (hH : 0 < H)
    {δ γ η μ ν Q₀ : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (haging : 0 < γ * (μ * (1 + ν * (Q₀ / 2)))) {p : Fin H → ℝ}
    (hp : ∀ k : Fin H, 0 ≤ p k)
    (hthr : ∀ k : Fin H, δ * p k ≤ γ * (μ * (1 + ν * (Q₀ / 2)))) :
    ∀ u : Fin H → ℝ, u ≠ 0 →
      arbitrageMpcObj H δ γ η μ ν Q₀ (Q₀ / 2) p 0 <
        arbitrageMpcObj H δ γ η μ ν Q₀ (Q₀ / 2) p u := by
  intro u hu
  rw [arbitrageMpcObj_at_halfCap_zero, arbitrageMpcObj_at_halfCap_eq]
  set c : ℝ := γ * (μ * (1 + ν * (Q₀ / 2)))
  have hterm_nonneg : ∀ k : Fin H, 0 ≤ -(p k * u k * δ) + c * |u k| := fun k ↦ by
    have habs : p k * u k * δ ≤ δ * p k * |u k| := by
      calc p k * u k * δ ≤ |p k * u k * δ| := le_abs_self _
        _ = δ * p k * |u k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hp k), abs_of_nonneg hδ.le]; ring
    have hdom : δ * p k * |u k| ≤ c * |u k| :=
      mul_le_mul_of_nonneg_right (hthr k) (abs_nonneg (u k))
    linarith
  have hsum_nonneg : 0 ≤ (1 / (H : ℝ)) * ∑ k : Fin H, (-(p k * u k * δ) + c * |u k|) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hterm_nonneg k)
  have hpen_nonneg : 0 ≤ arbitrageTerminalPenalty Q₀ η δ (Q₀ / 2) H u :=
    arbitrageTerminalPenalty_nonneg hη.le δ (Q₀ / 2) H u
  refine lt_of_le_of_ne (add_nonneg hsum_nonneg hpen_nonneg) fun heq ↦ ?_
  have hsum0 : (1 / (H : ℝ)) * ∑ k : Fin H, (-(p k * u k * δ) + c * |u k|) = 0 := by linarith
  have hpen0 : arbitrageTerminalPenalty Q₀ η δ (Q₀ / 2) H u = 0 := by linarith
  have hH_ne : (1 / (H : ℝ)) ≠ 0 := by positivity
  have htot0 : ∑ k : Fin H, (-(p k * u k * δ) + c * |u k|) = 0 :=
    (mul_eq_zero.mp hsum0).resolve_left hH_ne
  have hterm0 : ∀ k : Fin H, -(p k * u k * δ) + c * |u k| = 0 := fun k ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nonneg j).mp htot0 k (Finset.mem_univ k)
  have hu_nonneg : ∀ k : Fin H, 0 ≤ u k := fun k ↦ by
    by_contra hneg
    push Not at hneg
    have habs : |u k| = -u k := abs_of_neg hneg
    have h1 : p k * u k * δ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hp k) hneg.le) hδ.le
    have h2 : 0 < c * (-u k) := mul_pos haging (neg_pos.mpr hneg)
    have hk0 := hterm0 k
    rw [habs] at hk0
    linarith
  have hroll_eq : arbitrageRollout δ (Q₀ / 2) u H = Q₀ / 2 := by
    simp only [arbitrageTerminalPenalty_apply] at hpen0
    have hsq : (arbitrageRollout δ (Q₀ / 2) u H - Q₀ / 2) ^ 2 = 0 :=
      (mul_eq_zero.mp hpen0).resolve_left hη.ne'
    linarith [sq_eq_zero_iff.mp hsq]
  rw [arbitrageRollout_terminal] at hroll_eq
  have hsum_u0 : ∑ k : Fin H, u k = 0 := by
    have hmul : δ * ∑ k : Fin H, u k = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hδ.ne'
  have hu0 : ∀ k : Fin H, u k = 0 := fun k ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hu_nonneg j).mp hsum_u0 k (Finset.mem_univ k)
  exact hu (funext hu0)

/-- First planned discharge power `u_t 0` extracted from an `H`-step MPC policy `policy t q`. -/
def arbitrageClosedLoopPower (H : ℕ) (policy : ℕ → ℝ → Fin H → ℝ) (t : ℕ) (q : ℝ) : ℝ :=
  if h : 0 < H then policy t q ⟨0, h⟩ else 0

/-- Definitional identity for `arbitrageClosedLoopPower`. -/
theorem arbitrageClosedLoopPower_def (H : ℕ) (policy : ℕ → ℝ → Fin H → ℝ) (t : ℕ) (q : ℝ) :
    arbitrageClosedLoopPower H policy t q = if h : 0 < H then policy t q ⟨0, h⟩ else 0 := rfl

/-- Pointwise evaluation of `arbitrageClosedLoopPower`. -/
@[simp, grind =]
lemma arbitrageClosedLoopPower_apply (H : ℕ) (policy : ℕ → ℝ → Fin H → ℝ) (t : ℕ) (q : ℝ) :
    arbitrageClosedLoopPower H policy t q = if h : 0 < H then policy t q ⟨0, h⟩ else 0 := rfl

/-- Closed-loop battery charge state generated by receding-horizon execution of `policy`. -/
def arbitrageClosedLoopState (δ q₀ : ℝ) (H : ℕ) (policy : ℕ → ℝ → Fin H → ℝ) : ℕ → ℝ
  | 0 => q₀
  | t + 1 =>
    arbitrageClosedLoopState δ q₀ H policy t -
      δ * arbitrageClosedLoopPower H policy t (arbitrageClosedLoopState δ q₀ H policy t)

/-- Definitional identity for `arbitrageClosedLoopState`. -/
theorem arbitrageClosedLoopState_def (δ q₀ : ℝ) (H : ℕ) (policy : ℕ → ℝ → Fin H → ℝ) :
    arbitrageClosedLoopState δ q₀ H policy =
      Nat.rec q₀ (fun t q ↦ q - δ * arbitrageClosedLoopPower H policy t q) := by
  funext t
  induction t with | zero => rfl | succ t ih => simp only [arbitrageClosedLoopState, ih]

/-- Initial charge of `arbitrageClosedLoopState`. -/
@[simp, grind =]
lemma arbitrageClosedLoopState_zero (δ q₀ : ℝ) (H : ℕ) (policy : ℕ → ℝ → Fin H → ℝ) :
    arbitrageClosedLoopState δ q₀ H policy 0 = q₀ := rfl

/-- One-step charge recurrence for `arbitrageClosedLoopState`. -/
@[simp, grind =]
lemma arbitrageClosedLoopState_succ (δ q₀ : ℝ) (H : ℕ) (policy : ℕ → ℝ → Fin H → ℝ) (t : ℕ) :
    arbitrageClosedLoopState δ q₀ H policy (t + 1) =
      arbitrageClosedLoopState δ q₀ H policy t -
        δ * arbitrageClosedLoopPower H policy t (arbitrageClosedLoopState δ q₀ H policy t) := rfl

/-- Closed-loop discharge power sequence executed by `policy` along `arbitrageClosedLoopState`. -/
def arbitrageClosedLoopControls (δ q₀ : ℝ) (H : ℕ) (policy : ℕ → ℝ → Fin H → ℝ) (t : ℕ) : ℝ :=
  arbitrageClosedLoopPower H policy t (arbitrageClosedLoopState δ q₀ H policy t)

/-- Definitional identity for `arbitrageClosedLoopControls`. -/
theorem arbitrageClosedLoopControls_def (δ q₀ : ℝ) (H : ℕ) (policy : ℕ → ℝ → Fin H → ℝ)
    (t : ℕ) :
    arbitrageClosedLoopControls δ q₀ H policy t =
      arbitrageClosedLoopPower H policy t (arbitrageClosedLoopState δ q₀ H policy t) := rfl

/-- Pointwise evaluation of `arbitrageClosedLoopControls`. -/
@[simp, grind =]
lemma arbitrageClosedLoopControls_apply (δ q₀ : ℝ) (H : ℕ) (policy : ℕ → ℝ → Fin H → ℝ)
    (t : ℕ) :
    arbitrageClosedLoopControls δ q₀ H policy t =
      arbitrageClosedLoopPower H policy t (arbitrageClosedLoopState δ q₀ H policy t) := rfl

/-- Equivalence between `arbitrageClosedLoopState` and `cellTrajectory` driven by
`arbitrageClosedLoopControls`. -/
theorem arbitrageClosedLoopState_eq_cellTrajectory (δ q₀ : ℝ) (H : ℕ)
    (policy : ℕ → ℝ → Fin H → ℝ) (t : ℕ) :
    arbitrageClosedLoopState δ q₀ H policy t =
      cellTrajectory δ q₀ (arbitrageClosedLoopControls δ q₀ H policy) t := by
  induction t with | zero => simp | succ t ih => simp [ih]

/-- **Receding-horizon closed-loop admissibility (constant capacity `Q₀`)**: if `0 < H`,
`0 ≤ q₀ ≤ Q₀`, and at every step `t` the MPC policy returns a feasible plan
`policy t q_t ∈ ArbitrageFeasible δ C Q₀ q_t H`, then the closed-loop trajectory satisfies
`0 ≤ q_t ≤ Q₀` and `|b_t| ≤ C * Q₀` for every `t : ℕ`. -/
theorem arbitrageClosedLoop_admissible {H : ℕ} (hH : 0 < H) {δ C Q₀ q₀ : ℝ}
    (hq₀ : 0 ≤ q₀) (hqQ : q₀ ≤ Q₀) (policy : ℕ → ℝ → Fin H → ℝ)
    (hpol : ∀ t : ℕ,
      let q := arbitrageClosedLoopState δ q₀ H policy t
      0 ≤ q → q ≤ Q₀ → policy t q ∈ ArbitrageFeasible δ C Q₀ q H) :
    ∀ t : ℕ,
      0 ≤ arbitrageClosedLoopState δ q₀ H policy t ∧
        arbitrageClosedLoopState δ q₀ H policy t ≤ Q₀ ∧
        |arbitrageClosedLoopControls δ q₀ H policy t| ≤ C * Q₀ := by
  have hbox : ∀ t : ℕ,
      0 ≤ arbitrageClosedLoopState δ q₀ H policy t ∧
        arbitrageClosedLoopState δ q₀ H policy t ≤ Q₀ := by
    intro t
    induction t with
    | zero => exact ⟨hq₀, hqQ⟩
    | succ t ih =>
      have hfeas := hpol t ih.1 ih.2
      rw [arbitrageFeasible_iff] at hfeas
      simpa [arbitrageClosedLoopState_succ, arbitrageClosedLoopPower_apply, hH,
        arbitrageRollout_succ] using hfeas.2 ⟨0, hH⟩
  intro t
  refine ⟨(hbox t).1, (hbox t).2, ?_⟩
  have hfeas := hpol t (hbox t).1 (hbox t).2
  rw [arbitrageFeasible_iff] at hfeas
  simpa [arbitrageClosedLoopControls_apply, arbitrageClosedLoopPower_apply, hH] using
    hfeas.1 ⟨0, hH⟩

/-- **Finite-horizon admissibility bridge**: under positive `δ, C, Q₀`, the closed-loop MPC
controls form an `IsAdmissibleCellSchedule` over any horizon `T : ℕ`. -/
theorem isAdmissible_arbitrageClosedLoop {H : ℕ} (hH : 0 < H) {δ C Q₀ q₀ : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hQ₀ : 0 < Q₀) (hq₀ : 0 ≤ q₀) (hqQ : q₀ ≤ Q₀)
    (policy : ℕ → ℝ → Fin H → ℝ)
    (hpol : ∀ t : ℕ,
      let q := arbitrageClosedLoopState δ q₀ H policy t
      0 ≤ q → q ≤ Q₀ → policy t q ∈ ArbitrageFeasible δ C Q₀ q H) (T : ℕ) :
    IsAdmissibleCellSchedule δ C (fun _ ↦ Q₀)
      (arbitrageClosedLoopControls δ q₀ H policy) q₀ T := by
  have hadm := arbitrageClosedLoop_admissible hH hq₀ hqQ policy hpol
  rw [isAdmissibleCellSchedule_iff]
  refine ⟨hδ, hC, fun _ _ ↦ hQ₀, fun k _ ↦ ?_, fun k _ ↦ ?_⟩
  · rw [← arbitrageClosedLoopState_eq_cellTrajectory]; exact ⟨(hadm k).1, (hadm k).2.1⟩
  · rw [mul_comm Q₀ C]; exact (hadm k).2.2

/-- **Receding-horizon closed-loop admissibility (antitone capacity `Q`)**: when `Q` is antitone
(capacity fade) and at each step `t` the policy produces a plan feasible for next-step capacity
`Q (t + 1)`, the closed-loop state satisfies `0 ≤ q_t ≤ Q t` and `|b_t| ≤ C * Q t` for all `t`. -/
theorem arbitrageClosedLoop_admissible_antitone_cap {H : ℕ} (hH : 0 < H) {δ C q₀ : ℝ}
    (hC : 0 ≤ C) {Q : ℕ → ℝ} (hQ_anti : Antitone Q) (hq₀ : 0 ≤ q₀) (hqQ : q₀ ≤ Q 0)
    (policy : ℕ → ℝ → Fin H → ℝ)
    (hpol : ∀ t : ℕ,
      let q := arbitrageClosedLoopState δ q₀ H policy t
      0 ≤ q → q ≤ Q t → policy t q ∈ ArbitrageFeasible δ C (Q (t + 1)) q H) :
    ∀ t : ℕ,
      0 ≤ arbitrageClosedLoopState δ q₀ H policy t ∧
        arbitrageClosedLoopState δ q₀ H policy t ≤ Q t ∧
        |arbitrageClosedLoopControls δ q₀ H policy t| ≤ C * Q t := by
  have hbox : ∀ t : ℕ,
      0 ≤ arbitrageClosedLoopState δ q₀ H policy t ∧
        arbitrageClosedLoopState δ q₀ H policy t ≤ Q t := by
    intro t
    induction t with
    | zero => exact ⟨hq₀, hqQ⟩
    | succ t ih =>
      have hfeas := hpol t ih.1 ih.2
      rw [arbitrageFeasible_iff] at hfeas
      simpa [arbitrageClosedLoopState_succ, arbitrageClosedLoopPower_apply, hH,
        arbitrageRollout_succ] using hfeas.2 ⟨0, hH⟩
  intro t
  refine ⟨(hbox t).1, (hbox t).2, ?_⟩
  have hfeas := hpol t (hbox t).1 (hbox t).2
  rw [arbitrageFeasible_iff] at hfeas
  have hpow := hfeas.1 ⟨0, hH⟩
  have hCQ : C * Q (t + 1) ≤ C * Q t := mul_le_mul_of_nonneg_left (hQ_anti (Nat.le_succ t)) hC
  simpa [arbitrageClosedLoopControls_apply, arbitrageClosedLoopPower_apply, hH] using
    hpow.trans hCQ

/-- Rollout equivariance under multi-cell battery pack scaling `(V, N)`. -/
theorem arbitrageRollout_battery_eq {H : ℕ} (V : ℝ) (N : ℕ) (δ q₀ : ℝ) (u : Fin H → ℝ)
    (k : ℕ) :
    arbitrageRollout δ (batteryCharge V N q₀) (fun j ↦ batteryPower V N (u j)) k =
      batteryCharge V N (arbitrageRollout δ q₀ u k) := by
  rw [arbitrageRollout_def, arbitrageRollout_def, ← batteryTrajectory_eq]
  congr 1; funext j; split_ifs <;> simp [batteryPower_apply]

/-- Feasibility equivalence between cell-level and multi-cell battery-pack schedules for
`0 < V` and `0 < N`. -/
theorem arbitrageFeasible_battery_iff {H : ℕ} {V : ℝ} {N : ℕ} (hV : 0 < V) (hN : 0 < N)
    (δ C Q₀ q₀ : ℝ) (u : Fin H → ℝ) :
    (fun k ↦ batteryPower V N (u k)) ∈
        ArbitrageFeasible δ C (batteryCap V N Q₀) (batteryCharge V N q₀) H ↔
      u ∈ ArbitrageFeasible δ C Q₀ q₀ H := by
  have hVN : 0 < V * (N : ℝ) := mul_pos hV (Nat.cast_pos.mpr hN)
  simp only [arbitrageFeasible_iff, arbitrageRollout_battery_eq, batteryBox_iff hV hN]
  refine and_congr_left' (forall_congr' fun k ↦ ?_)
  simp only [batteryPower_apply, batteryCap_apply, abs_mul, abs_of_pos hVN]
  rw [show C * (V * (N : ℝ) * Q₀) = V * (N : ℝ) * (C * Q₀) by ring]
  exact mul_le_mul_iff_right₀ hVN

/-- Scaling law for `arbitrageMpcObj` under multi-cell battery pack rescaling: with pack
capacity `batteryCap V N Q₀`, pack state `batteryCharge V N q₀`, pack powers `batteryPower V N`,
and rescaled `(V * N * γ, η / (V * N), μ / (V * N), ν / (V * N))`, the pack MPC objective
equals `(V * N)` times the single-cell objective. -/
theorem arbitrageMpcObj_battery_eq {H : ℕ} {V : ℝ} {N : ℕ} (hV : 0 < V) (hN : 0 < N)
    (δ γ η μ ν Q₀ q₀ : ℝ) (p u : Fin H → ℝ) :
    arbitrageMpcObj H δ (V * N * γ) (η / (V * N)) (μ / (V * N)) (ν / (V * N))
        (batteryCap V N Q₀) (batteryCharge V N q₀) p (fun k ↦ batteryPower V N (u k)) =
      (V * N) * arbitrageMpcObj H δ γ η μ ν Q₀ q₀ p u := by
  have hVN : (V * (N : ℝ)) ≠ 0 := (mul_pos hV (Nat.cast_pos.mpr hN)).ne'
  simp only [arbitrageMpcObj_apply, arbitragePrimaryObj_apply, arbitrageNegRevenue_apply,
    arbitrageTerminalPenalty_apply, arbitrageAgingObj_apply]
  rw [arbitrageRollout_battery_eq]
  have hage : ∑ k : Fin H, approxAgingRate (μ / (V * N)) (ν / (V * N))
      (batteryCap V N Q₀) (batteryPower V N (u k)) =
      ∑ k : Fin H, approxAgingRate μ ν Q₀ (u k) :=
    Finset.sum_congr rfl fun k _ ↦ approxAgingRate_battery_eq hV hN μ ν Q₀ (u k)
  rw [hage]
  simp only [batteryCharge_apply, batteryCap_apply, batteryPower_apply]
  have hrev : (1 / (H : ℝ)) * ∑ k : Fin H, -(p k * (V * (N : ℝ) * u k) * δ) =
      (V * (N : ℝ)) * ((1 / (H : ℝ)) * ∑ k : Fin H, -(p k * u k * δ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hpen : η / (V * (N : ℝ)) *
      (V * (N : ℝ) * arbitrageRollout δ q₀ u H - V * (N : ℝ) * Q₀ / 2) ^ 2 =
      (V * (N : ℝ)) * (η * (arbitrageRollout δ q₀ u H - Q₀ / 2) ^ 2) := by
    field_simp [hVN]
  rw [hrev, hpen]
  ring

end IdleThresholdAndClosedLoop

/-! ### ERCOT 2012 benchmark constants and two-period witnesses -/

section BenchmarkAndWitnesses

/-- Number of hourly ERCOT 2012 day-ahead LMP data points (`366 * 24 = 8784` in leap year 2012).
-/
def ercot2012DataPoints : ℕ := 8784

/-- Definitional identity for `ercot2012DataPoints`. -/
theorem ercot2012DataPoints_def : ercot2012DataPoints = 8784 := rfl

/-- Verification that `ercot2012DataPoints` equals `366 * 24` hours. -/
theorem ercot2012DataPoints_eq : ercot2012DataPoints = 366 * 24 := rfl

/-- MPC horizon `H = 24` hours used in the arbitrage simulations. -/
def ercot2012Horizon : ℕ := 24

/-- Definitional identity for `ercot2012Horizon`. -/
theorem ercot2012Horizon_def : ercot2012Horizon = 24 := rfl

/-- Simulation step length `δ = 1` hour used in the arbitrage simulations. -/
def ercot2012Delta : ℝ := 1

/-- Definitional identity for `ercot2012Delta`. -/
theorem ercot2012Delta_def : ercot2012Delta = 1 := rfl

/-- Terminal half-capacity penalty parameter `η = 1` used in the arbitrage simulations. -/
def ercot2012Eta : ℝ := 1

/-- Definitional identity for `ercot2012Eta`. -/
theorem ercot2012Eta_def : ercot2012Eta = 1 := rfl

/-- Sample mean (`27.58` USD/MWh) of the 2012 ERCOT North Hub hourly prices. -/
def ercot2012MeanPrice : ℝ := 27.58

/-- Definitional identity for `ercot2012MeanPrice`. -/
theorem ercot2012MeanPrice_def : ercot2012MeanPrice = (27.58 : ℝ) := rfl

/-- Sample standard deviation (`39.36` USD/MWh) of the 2012 ERCOT North Hub hourly prices. -/
def ercot2012StdPrice : ℝ := 39.36

/-- Definitional identity for `ercot2012StdPrice`. -/
theorem ercot2012StdPrice_def : ercot2012StdPrice = (39.36 : ℝ) := rfl

/-- Sample maximum (`1524.42` USD/MWh) of the 2012 ERCOT North Hub hourly prices. -/
def ercot2012MaxPrice : ℝ := 1524.42

/-- Definitional identity for `ercot2012MaxPrice`. -/
theorem ercot2012MaxPrice_def : ercot2012MaxPrice = (1524.42 : ℝ) := rfl

/-- Concrete two-period arbitrage witness (`H = 2`, `δ = 1`, `p = ![10, 100]`, `Q₀ = 4`,
`C = 0.5`, `q₀ = 2`, `η = 1`, `μ = 5`, `ν = 0`): the charge-then-discharge schedule
`u_act = ![-2, 2]` is feasible, recovers half capacity `q₂ = 2`, earns total revenue `180 > 0`
and positive NPV at `i = 0.2`, and strictly beats idling at `γ = 1` (producing a nonzero optimal
cycling minimizer). -/
theorem arbitrage_twoStep_active_cycling_witness :
    let p : Fin 2 → ℝ := ![10, 100]
    let pNat : ℕ → ℝ := fun k ↦ if hk : k < 2 then p ⟨k, hk⟩ else 0
    let uAct : Fin 2 → ℝ := ![-2, 2]
    let uNat : ℕ → ℝ := fun k ↦ if hk : k < 2 then uAct ⟨k, hk⟩ else 0
    uAct ∈ ArbitrageFeasible 1 0.5 4 2 2 ∧
      arbitrageTotalRevenue 1 pNat uNat 2 = 180 ∧
      0 < arbitrageNPV 0.2 1 pNat uNat 2 ∧
      arbitrageMpcObj 2 1 1 1 5 0 4 2 p uAct = -80 ∧
      arbitrageMpcObj 2 1 1 1 5 0 4 2 p uAct <
        arbitrageMpcObj 2 1 1 1 5 0 4 2 p 0 ∧
      ∃ uStar ∈ ArbitrageFeasible 1 0.5 4 2 2,
        IsMinOn (arbitrageMpcObj 2 1 1 1 5 0 4 2 p)
          (ArbitrageFeasible 1 0.5 4 2 2) uStar ∧
        uStar ≠ 0 := by
  intro p pNat uAct uNat
  have hfeas : uAct ∈ ArbitrageFeasible 1 0.5 4 2 2 := by
    rw [arbitrageFeasible_iff]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [uAct], fun k ↦ ?_⟩
    fin_cases k
    · simp [arbitrageRollout_succ, uAct]; norm_num
    · simp [arbitrageRollout_succ, uAct]; norm_num
  have hrev : arbitrageTotalRevenue 1 pNat uNat 2 = 180 := by
    simp [arbitrageTotalRevenue_apply, Finset.sum_range_succ, pNat, uNat, p, uAct]
    norm_num
  have hnpv : 0 < arbitrageNPV 0.2 1 pNat uNat 2 := by
    simp [arbitrageNPV_apply, Finset.sum_range_succ, pNat, uNat, p, uAct]
    norm_num
  have hobj : arbitrageMpcObj 2 1 1 1 5 0 4 2 p uAct = -80 := by
    simp only [arbitrageMpcObj_apply, arbitragePrimaryObj_apply, arbitrageNegRevenue_apply,
      arbitrageTerminalPenalty_apply, arbitrageAgingObj_apply, approxAgingRate_apply,
      Fin.sum_univ_two, arbitrageRollout_terminal]
    norm_num [p, uAct]
  have h0 : arbitrageMpcObj 2 1 1 1 5 0 4 2 p 0 = 0 := by
    simp only [arbitrageMpcObj_apply, arbitragePrimaryObj_apply, arbitrageNegRevenue_apply,
      arbitrageTerminalPenalty_apply, arbitrageAgingObj_apply, approxAgingRate_apply,
      arbitrageRollout_terminal]
    norm_num [p]
  have hlt : arbitrageMpcObj 2 1 1 1 5 0 4 2 p uAct <
      arbitrageMpcObj 2 1 1 1 5 0 4 2 p 0 := by
    linarith
  obtain ⟨uStar, huStar, hmin⟩ :=
    exists_isMinOn_arbitrageMpcObj 2 (δ := 1) (γ := 1) (η := 1) (μ := 5) (ν := 0)
      (by norm_num : (0 : ℝ) ≤ 0.5) (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (2 : ℝ) ≤ 4) p
  have hne : uStar ≠ 0 := by
    intro heq
    subst heq
    exact (not_le_of_gt hlt) (hmin hfeas)
  exact ⟨hfeas, hrev, hnpv, hobj, hlt, uStar, huStar, hmin, hne⟩

/-- Concrete two-period idling witness on the same setup (`H = 2`, `δ = 1`, `p = ![10, 100]`,
`Q₀ = 4`, `C = 0.5`, `q₀ = 2`, `η = 1`, `μ = 5`, `ν = 0`): for large aging weight `γ = 30`, the
idle schedule `u = 0` is the unique global minimizer. -/
theorem arbitrage_twoStep_idle_witness :
    let p : Fin 2 → ℝ := ![10, 100]
    IsMinOn (arbitrageMpcObj 2 1 30 1 5 0 4 2 p) (ArbitrageFeasible 1 0.5 4 2 2) 0 ∧
      ∀ u : Fin 2 → ℝ, u ≠ 0 →
        arbitrageMpcObj 2 1 30 1 5 0 4 2 p 0 <
          arbitrageMpcObj 2 1 30 1 5 0 4 2 p u := by
  intro p
  have hhalf : (2 : ℝ) = 4 / 2 := by norm_num
  rw [hhalf]
  refine ⟨?_, ?_⟩
  · exact (arbitrage_idle_isMinOn_of_threshold (H := 2) (δ := 1) (γ := 30) (η := 1) (μ := 5)
      (ν := 0) (C := 0.5) (Q₀ := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      fun k ↦ by fin_cases k <;> norm_num [p]).2.2
  · exact arbitrage_idle_unique_of_strict_threshold (H := 2) (by norm_num) (δ := 1) (γ := 30)
      (η := 1) (μ := 5) (ν := 0) (Q₀ := 4) (by norm_num) (by norm_num)
      fun k ↦ by fin_cases k <;> norm_num [p]

end BenchmarkAndWitnesses

end Papers.arxiv_2505_09030
