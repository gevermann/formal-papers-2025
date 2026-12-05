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

public import PaperLib.Analysis.Convex.HessianTaylor
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Cell and Battery Aging Model

Formalization of the single-cell and multi-cell battery aging model for lithium iron phosphate
($\mathrm{LiFePO}_4$)-graphite cells, including discrete-time charge dynamics, normalized capacity
loss, aging rate, end-of-life characterization, the Suri et al. semi-empirical aging model, its
short-term first-order convex approximation and error bounds, multi-cell pack scaling invariance,
and the symmetric full-cycle numerical example.

## Main declarations

- **Cell charge and current**: `cellChargeStep`, `cellTrajectory`, `cellTrajectory_closed_form`,
  `IsAdmissibleCellSchedule`, `total_charge_removed_le`, `abs_curr_le_maxCurrent`, `cellSoC`,
  `curr_nonpos_of_empty`, `curr_nonneg_of_full`.
- **Capacity loss, aging rate, and lifetime**: `normalizedCapLoss`, `normalizedCapLoss_mono`,
  `cap_eq_one_sub_loss`, `agingRate`, `normalizedCapLoss_eq_sum_agingRate`, `IsCellLifetimeAt`,
  `isCellLifetimeAt_iff_loss`, `isCellLifetimeAt_unique`, `const_agingRate_lifetime_bounds`,
  `const_agingRate_year_conversion`.
- **Suri et al. semi-empirical model**: `suriZ`, `suriAlpha`, `suriBeta`, `suriEa`, `suriRg`,
  `suriEta`, `nominalCellVoltage`, `nominalCellCapAh`, `accumChargeThroughput`, `suriAgingRate`,
  `suriMu`, `suriNu`, `suriLambda`, `simplifiedAgingRate`, `suriAgingRate_eq_simplified`,
  `suriAgingRate_nonneg`, `simplifiedAgingRate_mono_abs_b`, `simplifiedAgingRate_mono_q`.
- **Short-term convex approximation**: `agingSmoothKernel`,
  `hasFDerivAt_agingSmoothKernel_at_halfCap`, `taylorRemainder_agingSmoothKernel`,
  `approxAgingRate`, `approxAgingRate_nonneg`, `convexOn_approxAgingRate`,
  `approxAgingRate_posHomogeneous`, `approxAgingRate_error_bound`,
  `approxAgingRate_rel_error_bound`, `not_convexOn_rpow_suriZ`.
- **Multi-cell battery scaling**: `batteryPower`, `batteryCharge`, `batteryCap`,
  `batteryTrajectory_eq`, `isAdmissible_battery_iff_cell`, `batteryCRate_eq`, `batterySoC_eq`,
  `batteryNormalizedCapLoss_eq`, `batteryAgingRate_eq`, `isCellLifetimeAt_battery_iff`,
  `simplifiedAgingRate_battery_eq`, `approxAgingRate_battery_eq`.
- **Symmetric full-cycle example**: `exampleBatteryCells`, `exampleBatteryC`,
  `exampleBatteryCapWh_eq`, `dailyThroughput`, `approxDailyLoss`, `fullCycle_throughput_eq`,
  `k_fullCycles_dailyThroughput_eq`, `approxDailyLoss_four_cycles_eq_two_mul_two_cycles`,
  `symmetricCycleSchedule`, `isAdmissible_symmetricCycleSchedule`.

## Source correspondence

In `manuscript.tex`:
- Subsection 2.1 (Cell charge and current): `cellChargeStep` through `curr_nonneg_of_full`.
- Subsection 2.2 (Loss, aging rate, lifetime): `normalizedCapLoss` through
  `const_agingRate_year_conversion`.
- Subsection 2.2 (`\eqref{e-aging-rate}`, `\eqref{e-aging-rate-simplified}`): `suriZ` through
  `simplifiedAgingRate_mono_q`.
- Subsection 2.2 (`\eqref{e-aging-rate-approx}`): `agingSmoothKernel` through
  `not_convexOn_rpow_suriZ`.
- Subsection 2.3 (Battery aging model): `batteryPower` through `approxAgingRate_battery_eq`.
- Subsection 2.4 (Numerical example, Table 1): `exampleBatteryCells` through
  `isAdmissible_symmetricCycleSchedule`.

## Formalization Notes

In `manuscript.tex`:
- In Subsection 2.2, the constant-rate lifetime formula is written $L = 0.2/\delta$ hours, omitting
  the aging rate factor $\rho$ in the denominator (it should be $(1 - \theta)/\rho = 0.2/\rho$
  hours for $\theta = 0.8$).
- In Subsection 2.4, $N = 5{,}000{,}000$ cells of capacity $2.5\,\mathrm{Ah}$ at $3.3\,\mathrm{V}$
  give $Q_1 = 41{,}250{,}000\,\mathrm{Wh} = 41.25\,\mathrm{MWh}$, rather than $4.125\,\mathrm{MWh}$.
-/

@[expose] public section

namespace Papers.arxiv_2505_09030

/-! ### Cell charge and current -/

section CellDynamics

/-- One-step discrete-time cell charge update `q - δ * b` over an interval of length `δ` (h)
with constant discharge current `b` (A). -/
def cellChargeStep (δ q b : ℝ) : ℝ := q - δ * b

/-- Definitional identity for `cellChargeStep`. -/
theorem cellChargeStep_def (δ q b : ℝ) : cellChargeStep δ q b = q - δ * b := rfl

/-- Pointwise evaluation of `cellChargeStep`. -/
@[simp, grind =]
lemma cellChargeStep_apply (δ q b : ℝ) : cellChargeStep δ q b = q - δ * b := rfl

/-- Discrete-time cell charge trajectory starting from initial charge `q₁` under interval length
`δ` and discharge current sequence `b : ℕ → ℝ`, defined via `Dynamics.stateRollout`. -/
def cellTrajectory (δ q₁ : ℝ) (b : ℕ → ℝ) : ℕ → ℝ :=
  Dynamics.stateRollout (fun _ q u ↦ cellChargeStep δ q u) q₁ b

/-- Definitional identity for `cellTrajectory`. -/
theorem cellTrajectory_def (δ q₁ : ℝ) (b : ℕ → ℝ) :
    cellTrajectory δ q₁ b = Dynamics.stateRollout (fun _ q u ↦ cellChargeStep δ q u) q₁ b :=
  rfl

/-- Initial charge of `cellTrajectory` at step `0`. -/
@[simp, grind =]
lemma cellTrajectory_zero (δ q₁ : ℝ) (b : ℕ → ℝ) : cellTrajectory δ q₁ b 0 = q₁ := rfl

/-- One-step recurrence for `cellTrajectory`. -/
@[simp, grind =]
lemma cellTrajectory_succ (δ q₁ : ℝ) (b : ℕ → ℝ) (k : ℕ) :
    cellTrajectory δ q₁ b (k + 1) = cellTrajectory δ q₁ b k - δ * b k := rfl

/-- Closed-form expression for the cell charge after `k` intervals:
`cellTrajectory δ q₁ b k = q₁ - δ * ∑ j ∈ Finset.range k, b j`. -/
theorem cellTrajectory_closed_form (δ q₁ : ℝ) (b : ℕ → ℝ) (k : ℕ) :
    cellTrajectory δ q₁ b k = q₁ - δ * ∑ j ∈ Finset.range k, b j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cellTrajectory_succ, ih, Finset.sum_range_succ]
    ring

/-- Single-interval charge removed from the cell equals `δ * b k`. -/
theorem cellTrajectory_sub_succ (δ q₁ : ℝ) (b : ℕ → ℝ) (k : ℕ) :
    cellTrajectory δ q₁ b k - cellTrajectory δ q₁ b (k + 1) = δ * b k := by
  rw [cellTrajectory_succ]
  ring

/-- Total net charge removed from the cell over intervals `0` through `k - 1`. -/
theorem total_charge_removed_eq (δ q₁ : ℝ) (b : ℕ → ℝ) (k : ℕ) :
    q₁ - cellTrajectory δ q₁ b k = δ * ∑ j ∈ Finset.range k, b j := by
  rw [cellTrajectory_closed_form]
  ring

/-- Admissibility of a finite-horizon cell charge/discharge schedule `(q₁, b)` of `T` steps with
interval length `δ > 0`, maximum C-rate `C > 0`, and positive cell capacities `Q k > 0`. -/
def IsAdmissibleCellSchedule (δ C : ℝ) (Q b : ℕ → ℝ) (q₁ : ℝ) (T : ℕ) : Prop :=
  0 < δ ∧ 0 < C ∧ (∀ k ≤ T, 0 < Q k) ∧
    (∀ k ≤ T, 0 ≤ cellTrajectory δ q₁ b k ∧ cellTrajectory δ q₁ b k ≤ Q k) ∧
    (∀ k < T, |b k| ≤ Q 0 * C)

/-- Definitional equivalence for `IsAdmissibleCellSchedule`. -/
theorem isAdmissibleCellSchedule_def (δ C : ℝ) (Q b : ℕ → ℝ) (q₁ : ℝ) (T : ℕ) :
    IsAdmissibleCellSchedule δ C Q b q₁ T ↔
      0 < δ ∧ 0 < C ∧ (∀ k ≤ T, 0 < Q k) ∧
        (∀ k ≤ T, 0 ≤ cellTrajectory δ q₁ b k ∧ cellTrajectory δ q₁ b k ≤ Q k) ∧
        (∀ k < T, |b k| ≤ Q 0 * C) :=
  Iff.rfl

/-- Unfolding lemma for `IsAdmissibleCellSchedule`. -/
@[simp, grind =]
lemma isAdmissibleCellSchedule_iff (δ C : ℝ) (Q b : ℕ → ℝ) (q₁ : ℝ) (T : ℕ) :
    IsAdmissibleCellSchedule δ C Q b q₁ T ↔
      0 < δ ∧ 0 < C ∧ (∀ k ≤ T, 0 < Q k) ∧
        (∀ k ≤ T, 0 ≤ cellTrajectory δ q₁ b k ∧ cellTrajectory δ q₁ b k ≤ Q k) ∧
        (∀ k < T, |b k| ≤ Q 0 * C) :=
  Iff.rfl

/-- Instantaneous discharge/charge current magnitude is bounded by the maximum current `Q 0 * C`. -/
theorem abs_curr_le_maxCurrent {δ C : ℝ} {Q b : ℕ → ℝ} {q₁ : ℝ} {T k : ℕ}
    (hadm : IsAdmissibleCellSchedule δ C Q b q₁ T) (hk : k < T) :
    |b k| ≤ Q 0 * C :=
  hadm.2.2.2.2 k hk

/-- Box bounds on the net charge removed over `k ≤ T` intervals under an admissible schedule. -/
theorem total_charge_removed_le {δ C : ℝ} {Q b : ℕ → ℝ} {q₁ : ℝ} {T k : ℕ}
    (hadm : IsAdmissibleCellSchedule δ C Q b q₁ T) (hk : k ≤ T) :
    -(Q k - q₁) ≤ δ * ∑ j ∈ Finset.range k, b j ∧
      δ * ∑ j ∈ Finset.range k, b j ≤ q₁ := by
  have hbounds := hadm.2.2.2.1 k hk
  rw [← total_charge_removed_eq δ q₁ b k]
  exact ⟨by linarith [hbounds.2], by linarith [hbounds.1]⟩

/-- Total charge removed from an admissible cell never exceeds its initial capacity `Q 0`. -/
theorem total_charge_removed_le_init_cap {δ C : ℝ} {Q b : ℕ → ℝ} {q₁ : ℝ} {T k : ℕ}
    (hadm : IsAdmissibleCellSchedule δ C Q b q₁ T) (hk : k ≤ T) :
    δ * ∑ j ∈ Finset.range k, b j ≤ Q 0 := by
  have hrem := (total_charge_removed_le hadm hk).2
  have hq0 := (hadm.2.2.2.1 0 (Nat.zero_le T)).2
  rw [cellTrajectory_zero] at hq0
  linarith

/-- Single-step charge removed from an admissible cell is bounded in magnitude by
`δ * (Q 0 * C)`. -/
theorem abs_step_charge_removed_le {δ C : ℝ} {Q b : ℕ → ℝ} {q₁ : ℝ} {T k : ℕ}
    (hadm : IsAdmissibleCellSchedule δ C Q b q₁ T) (hk : k < T) :
    |δ * b k| ≤ δ * (Q 0 * C) := by
  rw [abs_mul, abs_of_pos hadm.1]
  exact mul_le_mul_of_nonneg_left (abs_curr_le_maxCurrent hadm hk) hadm.1.le

/-- Normalized cell state of charge `q / Q` relative to capacity `Q`. -/
noncomputable def cellSoC (q Q : ℝ) : ℝ := q / Q

/-- Definitional identity for `cellSoC`. -/
theorem cellSoC_def (q Q : ℝ) : cellSoC q Q = q / Q := rfl

/-- Pointwise evaluation of `cellSoC`. -/
@[simp, grind =]
lemma cellSoC_apply (q Q : ℝ) : cellSoC q Q = q / Q := rfl

/-- When `Q ≠ 0`, a cell has state of charge `0` if and only if it is empty (`q = 0`). -/
theorem cellSoC_eq_zero_iff {q Q : ℝ} (hQ : Q ≠ 0) : cellSoC q Q = 0 ↔ q = 0 := by
  simp [cellSoC_apply, div_eq_zero_iff, hQ]

/-- When `Q ≠ 0`, a cell has state of charge `1` if and only if it is full (`q = Q`). -/
theorem cellSoC_eq_one_iff {q Q : ℝ} (hQ : Q ≠ 0) : cellSoC q Q = 1 ↔ q = Q := by
  simp [cellSoC_apply, div_eq_one_iff_eq hQ]

/-- When `0 < Q`, charge box constraints `0 ≤ q ≤ Q` are equivalent to `cellSoC q Q ∈ [0, 1]`. -/
theorem cellSoC_mem_Icc_iff {q Q : ℝ} (hQ : 0 < Q) :
    cellSoC q Q ∈ Set.Icc (0 : ℝ) 1 ↔ 0 ≤ q ∧ q ≤ Q := by
  simp [cellSoC_apply, div_nonneg_iff, div_le_one, hQ.le, hQ]

/-- If an admissible cell is empty at step `k < T`, it cannot discharge in interval `k` (`b k ≤ 0`).
-/
theorem curr_nonpos_of_empty {δ C : ℝ} {Q b : ℕ → ℝ} {q₁ : ℝ} {T k : ℕ}
    (hadm : IsAdmissibleCellSchedule δ C Q b q₁ T) (hk : k < T)
    (hempty : cellTrajectory δ q₁ b k = 0) : b k ≤ 0 := by
  have hnext := (hadm.2.2.2.1 (k + 1) hk).1
  rw [cellTrajectory_succ, hempty, zero_sub] at hnext
  have hmul : δ * b k ≤ 0 := by linarith
  exact nonpos_of_mul_nonpos_right hmul hadm.1

/-- If an admissible cell with nonincreasing capacity is full at step `k < T`, it cannot charge in
interval `k` (`0 ≤ b k`). -/
theorem curr_nonneg_of_full {δ C : ℝ} {Q b : ℕ → ℝ} {q₁ : ℝ} {T k : ℕ}
    (hadm : IsAdmissibleCellSchedule δ C Q b q₁ T) (hk : k < T)
    (hQmono : Q (k + 1) ≤ Q k) (hfull : cellTrajectory δ q₁ b k = Q k) : 0 ≤ b k := by
  have hnext := (hadm.2.2.2.1 (k + 1) hk).2
  rw [cellTrajectory_succ, hfull] at hnext
  have hmul : 0 ≤ δ * b k := by linarith
  exact nonneg_of_mul_nonneg_right hmul hadm.1

end CellDynamics

/-! ### Capacity loss, aging rate, and cell lifetime -/

section LossAndLifetime

/-- Normalized capacity loss `(Q 0 - Q k) / Q 0` at step `k`. -/
noncomputable def normalizedCapLoss (Q : ℕ → ℝ) (k : ℕ) : ℝ := (Q 0 - Q k) / Q 0

/-- Definitional identity for `normalizedCapLoss`. -/
theorem normalizedCapLoss_def (Q : ℕ → ℝ) (k : ℕ) :
    normalizedCapLoss Q k = (Q 0 - Q k) / Q 0 := rfl

/-- Pointwise evaluation of `normalizedCapLoss`. -/
@[simp, grind =]
lemma normalizedCapLoss_apply (Q : ℕ → ℝ) (k : ℕ) :
    normalizedCapLoss Q k = (Q 0 - Q k) / Q 0 := rfl

/-- Initial normalized capacity loss at step `0` is `0`. -/
@[grind =]
lemma normalizedCapLoss_zero (Q : ℕ → ℝ) : normalizedCapLoss Q 0 = 0 := by
  simp [normalizedCapLoss_apply]

/-- Normalized capacity loss is monotonically nondecreasing when `Q 0 > 0` and `Q` is antitone. -/
theorem normalizedCapLoss_mono {Q : ℕ → ℝ} (hQ₀ : 0 < Q 0) (hQ : Antitone Q) :
    Monotone (normalizedCapLoss Q) := by
  intro i j hij
  simp only [normalizedCapLoss_apply]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (hQ hij) (Q 0)) hQ₀.le

/-- Normalized capacity loss is nonnegative whenever `0 < Q 0` and `Q k ≤ Q 0`. -/
theorem normalizedCapLoss_nonneg {Q : ℕ → ℝ} {k : ℕ} (hQ₀ : 0 < Q 0) (hk : Q k ≤ Q 0) :
    0 ≤ normalizedCapLoss Q k := by
  simp only [normalizedCapLoss_apply]
  exact div_nonneg (sub_nonneg.mpr hk) hQ₀.le

/-- Capacity recovery identity `Q k = Q 0 * (1 - normalizedCapLoss Q k)` for `Q 0 ≠ 0`. -/
theorem cap_eq_one_sub_loss {Q : ℕ → ℝ} (hQ₀ : Q 0 ≠ 0) (k : ℕ) :
    Q k = Q 0 * (1 - normalizedCapLoss Q k) := by
  simp only [normalizedCapLoss_apply]
  field_simp [hQ₀]
  ring

/-- Cell aging rate `(normalizedCapLoss Q (k + 1) - normalizedCapLoss Q k) / δ` (1/h) during
interval `k`. -/
noncomputable def agingRate (δ : ℝ) (Q : ℕ → ℝ) (k : ℕ) : ℝ :=
  (normalizedCapLoss Q (k + 1) - normalizedCapLoss Q k) / δ

/-- Definitional identity for `agingRate`. -/
theorem agingRate_def (δ : ℝ) (Q : ℕ → ℝ) (k : ℕ) :
    agingRate δ Q k = (normalizedCapLoss Q (k + 1) - normalizedCapLoss Q k) / δ := rfl

/-- Pointwise evaluation of `agingRate`. -/
@[simp, grind =]
lemma agingRate_apply (δ : ℝ) (Q : ℕ → ℝ) (k : ℕ) :
    agingRate δ Q k = (normalizedCapLoss Q (k + 1) - normalizedCapLoss Q k) / δ := rfl

/-- Normalized capacity loss equals `δ` times the cumulative sum of aging rates. -/
theorem normalizedCapLoss_eq_sum_agingRate {δ : ℝ} (hδ : δ ≠ 0) (Q : ℕ → ℝ) (k : ℕ) :
    normalizedCapLoss Q k = δ * ∑ j ∈ Finset.range k, agingRate δ Q j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, agingRate_apply]
    field_simp [hδ]
    ring

/-- For `0 < δ` and `0 < Q 0`, the aging rate at step `k` is nonnegative if and only if capacity
does not increase at step `k` (`Q (k + 1) ≤ Q k`). -/
theorem agingRate_nonneg_iff {δ : ℝ} {Q : ℕ → ℝ} {k : ℕ} (hδ : 0 < δ) (hQ₀ : 0 < Q 0) :
    0 ≤ agingRate δ Q k ↔ Q (k + 1) ≤ Q k := by
  simp only [agingRate_apply, normalizedCapLoss_apply]
  rw [div_nonneg_iff]
  have hdiff : (Q 0 - Q (k + 1)) / Q 0 - (Q 0 - Q k) / Q 0 = (Q k - Q (k + 1)) / Q 0 := by ring
  rw [hdiff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · have h3 : 0 ≤ Q k - Q (k + 1) := by
        by_contra hlt
        push Not at hlt
        have hneg : (Q k - Q (k + 1)) / Q 0 < 0 := div_neg_of_neg_of_pos hlt hQ₀
        linarith
      linarith
    · linarith
  · intro hk
    exact Or.inl ⟨div_nonneg (sub_nonneg.mpr hk) hQ₀.le, hδ.le⟩

/-- Predicate asserting that `L > 0` is the discrete-time lifetime threshold index at retention
fraction `θ` (e.g. `θ = 0.9` or `0.8`): `Q k ≥ θ * Q 0` for all `k < L`, and `Q L < θ * Q 0`. -/
def IsCellLifetimeAt (Q : ℕ → ℝ) (θ : ℝ) (L : ℕ) : Prop :=
  0 < L ∧ (∀ k < L, θ * Q 0 ≤ Q k) ∧ Q L < θ * Q 0

/-- Definitional equivalence for `IsCellLifetimeAt`. -/
theorem isCellLifetimeAt_def (Q : ℕ → ℝ) (θ : ℝ) (L : ℕ) :
    IsCellLifetimeAt Q θ L ↔ 0 < L ∧ (∀ k < L, θ * Q 0 ≤ Q k) ∧ Q L < θ * Q 0 :=
  Iff.rfl

/-- Unfolding lemma for `IsCellLifetimeAt`. -/
@[simp, grind =]
lemma isCellLifetimeAt_iff (Q : ℕ → ℝ) (θ : ℝ) (L : ℕ) :
    IsCellLifetimeAt Q θ L ↔ 0 < L ∧ (∀ k < L, θ * Q 0 ≤ Q k) ∧ Q L < θ * Q 0 :=
  Iff.rfl

/-- Lifetime characterization in terms of normalized capacity loss crossing `1 - θ`. -/
theorem isCellLifetimeAt_iff_loss {Q : ℕ → ℝ} (hQ₀ : 0 < Q 0) (θ : ℝ) (L : ℕ) :
    IsCellLifetimeAt Q θ L ↔
      0 < L ∧ (∀ k < L, normalizedCapLoss Q k ≤ 1 - θ) ∧
        1 - θ < normalizedCapLoss Q L := by
  have hle : ∀ k, θ * Q 0 ≤ Q k ↔ normalizedCapLoss Q k ≤ 1 - θ := fun k ↦ by
    simp only [normalizedCapLoss_apply]
    rw [div_le_iff₀ hQ₀]
    constructor <;> intro h <;> linarith
  have hlt : Q L < θ * Q 0 ↔ 1 - θ < normalizedCapLoss Q L := by
    simp only [normalizedCapLoss_apply]
    rw [lt_div_iff₀ hQ₀]
    constructor <;> intro h <;> linarith
  simp only [isCellLifetimeAt_iff, hlt]
  constructor
  · rintro ⟨hpos, h1, h2⟩
    exact ⟨hpos, fun k hk ↦ (hle k).mp (h1 k hk), h2⟩
  · rintro ⟨hpos, h1, h2⟩
    exact ⟨hpos, fun k hk ↦ (hle k).mpr (h1 k hk), h2⟩

/-- Uniqueness of the lifetime index `L` for a given capacity sequence `Q` and threshold `θ`. -/
theorem isCellLifetimeAt_unique {Q : ℕ → ℝ} {θ : ℝ} {L₁ L₂ : ℕ}
    (h₁ : IsCellLifetimeAt Q θ L₁) (h₂ : IsCellLifetimeAt Q θ L₂) : L₁ = L₂ := by
  rcases lt_trichotomy L₁ L₂ with hlt | rfl | hgt
  · linarith [h₁.2.2, h₂.2.1 L₁ hlt]
  · rfl
  · linarith [h₂.2.2, h₁.2.1 L₂ hgt]

/-- For a constant aging rate `ρ > 0` with `0 < δ`, `0 < Q 0`, and threshold `θ < 1`, there exists
a unique lifetime step `L`, and it satisfies `(1 - θ) / ρ < L * δ` and
`(L - 1) * δ ≤ (1 - θ) / ρ`. -/
theorem const_agingRate_lifetime_bounds {δ ρ θ : ℝ} {Q : ℕ → ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hQ₀ : 0 < Q 0) (hθ : θ < 1)
    (hconst : ∀ k, agingRate δ Q k = ρ) :
    (∃! L : ℕ, IsCellLifetimeAt Q θ L) ∧
      ∀ L : ℕ, IsCellLifetimeAt Q θ L →
        (1 - θ) / ρ < (L : ℝ) * δ ∧ ((L : ℝ) - 1) * δ ≤ (1 - θ) / ρ := by
  have hloss : ∀ k : ℕ, normalizedCapLoss Q k = (k : ℝ) * δ * ρ := fun k ↦ by
    rw [normalizedCapLoss_eq_sum_agingRate hδ.ne']
    simp only [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hδρ : 0 < δ * ρ := mul_pos hδ hρ
  let x : ℝ := (1 - θ) / (δ * ρ)
  have hx_nonneg : 0 ≤ x := div_nonneg h1θ.le hδρ.le
  let L₀ : ℕ := Nat.floor x + 1
  have hL₀_pos : 0 < L₀ := Nat.succ_pos _
  have hfloor_le : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx_nonneg
  have hlt_succ : x < (L₀ : ℝ) := by
    simpa [L₀, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x
  have hL₀_life : IsCellLifetimeAt Q θ L₀ := by
    rw [isCellLifetimeAt_iff_loss hQ₀]
    refine ⟨hL₀_pos, fun k hk ↦ ?_, ?_⟩
    · rw [hloss k]
      have hk_le : (k : ℝ) ≤ x := by
        have hk' : k ≤ Nat.floor x := Nat.lt_succ_iff.mp hk
        exact (Nat.cast_le.mpr hk').trans hfloor_le
      calc (k : ℝ) * δ * ρ = (k : ℝ) * (δ * ρ) := by ring
        _ ≤ x * (δ * ρ) := mul_le_mul_of_nonneg_right hk_le hδρ.le
        _ = 1 - θ := div_mul_cancel₀ (1 - θ) hδρ.ne'
    · rw [hloss L₀]
      calc 1 - θ = x * (δ * ρ) := (div_mul_cancel₀ (1 - θ) hδρ.ne').symm
        _ < (L₀ : ℝ) * (δ * ρ) := mul_lt_mul_of_pos_right hlt_succ hδρ
        _ = (L₀ : ℝ) * δ * ρ := by ring
  refine ⟨⟨L₀, hL₀_life, fun L hL ↦ isCellLifetimeAt_unique hL hL₀_life⟩, fun L hL ↦ ?_⟩
  rw [isCellLifetimeAt_iff_loss hQ₀] at hL
  have hupper : 1 - θ < (L : ℝ) * δ * ρ := by
    rw [← hloss L]
    exact hL.2.2
  have hlower : ((L - 1 : ℕ) : ℝ) * δ * ρ ≤ 1 - θ := by
    rw [← hloss (L - 1)]
    exact hL.2.1 (L - 1) (Nat.sub_lt hL.1 one_pos)
  have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub hL.1, Nat.cast_one]
  constructor
  · rw [div_lt_iff₀ hρ]
    linarith
  · rw [le_div_iff₀ hρ]
    rw [hcast] at hlower
    linarith

/-- Year conversion of `0.2` capacity loss fraction: `0.2 / (24 * 365) ∈ (2.28e-5, 2.29e-5)`. -/
theorem const_agingRate_year_conversion :
    (0.2 : ℝ) / (24 * 365) ∈ Set.Ioo (2.28e-5 : ℝ) (2.29e-5 : ℝ) := by
  norm_num

end LossAndLifetime

/-! ### Suri et al. semi-empirical loss rate model -/

section SuriModel

/-- Power-law exponent `z = 0.60` in the Suri et al. cell aging model. -/
def suriZ : ℝ := 0.60

/-- Definitional identity for `suriZ`. -/
theorem suriZ_def : suriZ = (0.60 : ℝ) := rfl

/-- Charge-dependence slope `α = 28.966` (`1 / Ah^z`) in the Suri et al. cell aging model. -/
def suriAlpha : ℝ := 28.966

/-- Definitional identity for `suriAlpha`. -/
theorem suriAlpha_def : suriAlpha = (28.966 : ℝ) := rfl

/-- Baseline pre-exponential factor `β = 74.112` (`1 / Ah^z`) in the Suri et al. aging model. -/
def suriBeta : ℝ := 74.112

/-- Definitional identity for `suriBeta`. -/
theorem suriBeta_def : suriBeta = (74.112 : ℝ) := rfl

/-- Activation energy `Ea = 31500` (`J / mol`) in the Suri et al. cell aging model. -/
def suriEa : ℝ := 31500

/-- Definitional identity for `suriEa`. -/
theorem suriEa_def : suriEa = (31500 : ℝ) := rfl

/-- Universal gas constant `Rg = 8.314` (`J / (mol * K)`) in the Suri et al. cell aging model. -/
def suriRg : ℝ := 8.314

/-- Definitional identity for `suriRg`. -/
theorem suriRg_def : suriRg = (8.314 : ℝ) := rfl

/-- C-rate Arrhenius sensitivity `η = 152.500` (`J * h / mol`) in the Suri et al. aging model. -/
def suriEta : ℝ := 152.500

/-- Definitional identity for `suriEta`. -/
theorem suriEta_def : suriEta = (152.500 : ℝ) := rfl

/-- Nominal cell terminal voltage `3.3` (V) for the lithium iron phosphate cell. -/
def nominalCellVoltage : ℝ := 3.3

/-- Definitional identity for `nominalCellVoltage`. -/
theorem nominalCellVoltage_def : nominalCellVoltage = (3.3 : ℝ) := rfl

/-- Nominal initial cell capacity `2.5` (Ah) for the lithium iron phosphate cell. -/
def nominalCellCapAh : ℝ := 2.5

/-- Definitional identity for `nominalCellCapAh`. -/
theorem nominalCellCapAh_def : nominalCellCapAh = (2.5 : ℝ) := rfl

/-- Accumulated absolute charge throughput `∑ j ∈ Finset.range (k + 1), |b j| * δ` (Ah) up to
step `k`. -/
def accumChargeThroughput (δ : ℝ) (b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), |b j| * δ

/-- Definitional identity for `accumChargeThroughput`. -/
theorem accumChargeThroughput_def (δ : ℝ) (b : ℕ → ℝ) (k : ℕ) :
    accumChargeThroughput δ b k = ∑ j ∈ Finset.range (k + 1), |b j| * δ := rfl

/-- Pointwise evaluation of `accumChargeThroughput`. -/
@[simp, grind =]
lemma accumChargeThroughput_apply (δ : ℝ) (b : ℕ → ℝ) (k : ℕ) :
    accumChargeThroughput δ b k = ∑ j ∈ Finset.range (k + 1), |b j| * δ := rfl

/-- Accumulated charge throughput is nonnegative for `0 ≤ δ`. -/
theorem accumChargeThroughput_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (b : ℕ → ℝ) (k : ℕ) :
    0 ≤ accumChargeThroughput δ b k := by
  rw [accumChargeThroughput_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg (b j)) hδ

/-- Accumulated charge throughput is monotonically nondecreasing in `k` for `0 ≤ δ`. -/
theorem accumChargeThroughput_mono {δ : ℝ} (hδ : 0 ≤ δ) (b : ℕ → ℝ) :
    Monotone (accumChargeThroughput δ b) := by
  intro i j hij
  rw [accumChargeThroughput_apply, accumChargeThroughput_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hij)) (fun m _ _ ↦ mul_nonneg (abs_nonneg (b m)) hδ)

/-- Semi-empirical cell aging rate model of Suri et al. as a function of model parameters
`(z, α, β, Ea, Rg, η)`, temperature `T`, capacity `Q`, charge `q`, current `b`, and accumulated
charge throughput `cumCharge`. -/
noncomputable def suriAgingRate (z α β Ea Rg η T Q q b cumCharge : ℝ) : ℝ :=
  z * cumCharge ^ (z - 1) * |b| * (α * (q / Q) + β) *
    Real.exp ((-Ea + η * (|b| / Q)) / (Rg * T))

/-- Definitional identity for `suriAgingRate`. -/
theorem suriAgingRate_def (z α β Ea Rg η T Q q b cumCharge : ℝ) :
    suriAgingRate z α β Ea Rg η T Q q b cumCharge =
      z * cumCharge ^ (z - 1) * |b| * (α * (q / Q) + β) *
        Real.exp ((-Ea + η * (|b| / Q)) / (Rg * T)) :=
  rfl

/-- Pointwise evaluation of `suriAgingRate`. -/
@[simp, grind =]
lemma suriAgingRate_apply (z α β Ea Rg η T Q q b cumCharge : ℝ) :
    suriAgingRate z α β Ea Rg η T Q q b cumCharge =
      z * cumCharge ^ (z - 1) * |b| * (α * (q / Q) + β) *
        Real.exp ((-Ea + η * (|b| / Q)) / (Rg * T)) :=
  rfl

/-- Long-term aging prefactor `μ = β * exp (-Ea / (Rg * T)) * z * cumCharge ^ (z - 1)`. -/
noncomputable def suriMu (z β Ea Rg T cumCharge : ℝ) : ℝ :=
  β * Real.exp (-Ea / (Rg * T)) * z * cumCharge ^ (z - 1)

/-- Definitional identity for `suriMu`. -/
theorem suriMu_def (z β Ea Rg T cumCharge : ℝ) :
    suriMu z β Ea Rg T cumCharge =
      β * Real.exp (-Ea / (Rg * T)) * z * cumCharge ^ (z - 1) :=
  rfl

/-- Pointwise evaluation of `suriMu`. -/
@[simp, grind =]
lemma suriMu_apply (z β Ea Rg T cumCharge : ℝ) :
    suriMu z β Ea Rg T cumCharge =
      β * Real.exp (-Ea / (Rg * T)) * z * cumCharge ^ (z - 1) :=
  rfl

/-- Long-term charge-sensitivity coefficient `ν = α / (β * Q)`. -/
noncomputable def suriNu (α β Q : ℝ) : ℝ := α / (β * Q)

/-- Definitional identity for `suriNu`. -/
theorem suriNu_def (α β Q : ℝ) : suriNu α β Q = α / (β * Q) := rfl

/-- Pointwise evaluation of `suriNu`. -/
@[simp, grind =]
lemma suriNu_apply (α β Q : ℝ) : suriNu α β Q = α / (β * Q) := rfl

/-- Long-term current-exponential coefficient `λ = η / (Rg * T * Q)`. -/
noncomputable def suriLambda (η Rg T Q : ℝ) : ℝ := η / (Rg * T * Q)

/-- Definitional identity for `suriLambda`. -/
theorem suriLambda_def (η Rg T Q : ℝ) : suriLambda η Rg T Q = η / (Rg * T * Q) := rfl

/-- Pointwise evaluation of `suriLambda`. -/
@[simp, grind =]
lemma suriLambda_apply (η Rg T Q : ℝ) : suriLambda η Rg T Q = η / (Rg * T * Q) := rfl

/-- Simplified short-term aging rate `μ * |b| * (1 + ν * q) * exp (lam * |b|)` expressed in
terms of the slowly varying parameters `(μ, ν, lam)` and short-term variables `(q, b)`. -/
noncomputable def simplifiedAgingRate (μ ν lam q b : ℝ) : ℝ :=
  μ * |b| * (1 + ν * q) * Real.exp (lam * |b|)

/-- Definitional identity for `simplifiedAgingRate`. -/
theorem simplifiedAgingRate_def (μ ν lam q b : ℝ) :
    simplifiedAgingRate μ ν lam q b = μ * |b| * (1 + ν * q) * Real.exp (lam * |b|) := rfl

/-- Pointwise evaluation of `simplifiedAgingRate`. -/
@[simp, grind =]
lemma simplifiedAgingRate_apply (μ ν lam q b : ℝ) :
    simplifiedAgingRate μ ν lam q b = μ * |b| * (1 + ν * q) * Real.exp (lam * |b|) := rfl

/-- Exact algebraic equivalence between `suriAgingRate` and `simplifiedAgingRate` with
long-term parameters `suriMu`, `suriNu`, and `suriLambda` whenever `β, Q, Rg, T ≠ 0`. -/
theorem suriAgingRate_eq_simplified {z α β Ea Rg η T Q q b cumCharge : ℝ}
    (hβ : β ≠ 0) (hQ : Q ≠ 0) (hRg : Rg ≠ 0) (hT : T ≠ 0) :
    suriAgingRate z α β Ea Rg η T Q q b cumCharge =
      simplifiedAgingRate (suriMu z β Ea Rg T cumCharge) (suriNu α β Q)
        (suriLambda η Rg T Q) q b := by
  simp only [suriAgingRate_apply, simplifiedAgingRate_apply, suriMu_apply, suriNu_apply,
    suriLambda_apply]
  have hexp : (-Ea + η * (|b| / Q)) / (Rg * T) =
      -Ea / (Rg * T) + η / (Rg * T * Q) * |b| := by
    field_simp [hQ, hRg, hT]
  rw [hexp, Real.exp_add]
  field_simp [hβ, hQ]
  ring

/-- Nonnegativity of `suriAgingRate` under nonnegative parameters `z, α, β, q, cumCharge` and
positive capacity `Q > 0`. -/
theorem suriAgingRate_nonneg {z α β Ea Rg η T Q q b cumCharge : ℝ}
    (hz : 0 ≤ z) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hq : 0 ≤ q) (hQ : 0 < Q)
    (hcum : 0 ≤ cumCharge) :
    0 ≤ suriAgingRate z α β Ea Rg η T Q q b cumCharge := by
  rw [suriAgingRate_apply]
  have h1 : 0 ≤ cumCharge ^ (z - 1) := Real.rpow_nonneg hcum (z - 1)
  have h2 : 0 ≤ α * (q / Q) + β := add_nonneg (mul_nonneg hα (div_nonneg hq hQ.le)) hβ
  have h3 : 0 ≤ Real.exp ((-Ea + η * (|b| / Q)) / (Rg * T)) := (Real.exp_pos _).le
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hz h1) (abs_nonneg b)) h2) h3

/-- Monotonicity of `simplifiedAgingRate` in the current magnitude `|b|` when `0 ≤ μ`, `0 ≤ lam`,
and `0 ≤ 1 + ν * q`. -/
theorem simplifiedAgingRate_mono_abs_b {μ ν lam q b₁ b₂ : ℝ}
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (hνq : 0 ≤ 1 + ν * q) (hb : |b₁| ≤ |b₂|) :
    simplifiedAgingRate μ ν lam q b₁ ≤ simplifiedAgingRate μ ν lam q b₂ := by
  simp only [simplifiedAgingRate_apply]
  have hexp : Real.exp (lam * |b₁|) ≤ Real.exp (lam * |b₂|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb hlam)
  have hleft : μ * |b₁| * (1 + ν * q) ≤ μ * |b₂| * (1 + ν * q) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hμ) hνq
  exact mul_le_mul hleft hexp (Real.exp_pos _).le (mul_nonneg (mul_nonneg hμ (abs_nonneg b₂)) hνq)

/-- Monotonicity of `simplifiedAgingRate` in the cell charge `q` when `0 ≤ μ` and `0 ≤ ν`. -/
theorem simplifiedAgingRate_mono_q {μ ν lam q₁ q₂ b : ℝ}
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hq : q₁ ≤ q₂) :
    simplifiedAgingRate μ ν lam q₁ b ≤ simplifiedAgingRate μ ν lam q₂ b := by
  simp only [simplifiedAgingRate_apply]
  have hq' : 1 + ν * q₁ ≤ 1 + ν * q₂ :=
    add_le_add_right (mul_le_mul_of_nonneg_left hq hν) 1
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq' (mul_nonneg hμ (abs_nonneg b)))
    (Real.exp_pos _).le

end SuriModel

/-! ### Short-term convex approximation and Taylor remainder -/

section ConvexApproximation

/-- Smooth two-variable kernel `x ↦ μ * x.1 * (1 + ν * x.2) * exp (lam * x.1)` whose evaluation
at `(|b|, q)` is `simplifiedAgingRate μ ν lam q b`. -/
noncomputable def agingSmoothKernel (μ ν lam : ℝ) (x : ℝ × ℝ) : ℝ :=
  μ * x.1 * (1 + ν * x.2) * Real.exp (lam * x.1)

/-- Definitional identity for `agingSmoothKernel`. -/
theorem agingSmoothKernel_def (μ ν lam : ℝ) (x : ℝ × ℝ) :
    agingSmoothKernel μ ν lam x = μ * x.1 * (1 + ν * x.2) * Real.exp (lam * x.1) := rfl

/-- Pointwise evaluation of `agingSmoothKernel`. -/
@[simp, grind =]
lemma agingSmoothKernel_apply (μ ν lam : ℝ) (x : ℝ × ℝ) :
    agingSmoothKernel μ ν lam x = μ * x.1 * (1 + ν * x.2) * Real.exp (lam * x.1) := rfl

/-- Relation `simplifiedAgingRate μ ν lam q b = agingSmoothKernel μ ν lam (|b|, q)`. -/
theorem simplifiedAgingRate_eq_kernel (μ ν lam q b : ℝ) :
    simplifiedAgingRate μ ν lam q b = agingSmoothKernel μ ν lam (|b|, q) := rfl

/-- At `(0, Q / 2)`, the Fréchet derivative of `agingSmoothKernel μ ν lam` is the continuous
linear map `(du, dq) ↦ μ * (1 + ν * (Q / 2)) * du`. -/
theorem hasFDerivAt_agingSmoothKernel_at_halfCap (μ ν lam Q : ℝ) :
    HasFDerivAt (agingSmoothKernel μ ν lam)
      ((μ * (1 + ν * (Q / 2))) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, Q / 2) := by
  let x₀ : ℝ × ℝ := (0, Q / 2)
  let f₁ : ℝ × ℝ → ℝ := fun x ↦ μ * x.1
  let f₂ : ℝ × ℝ → ℝ := fun x ↦ 1 + ν * x.2
  let f₃ : ℝ × ℝ → ℝ := fun x ↦ Real.exp (lam * x.1)
  have hf₁ : HasFDerivAt f₁ (μ • ContinuousLinearMap.fst ℝ ℝ ℝ) x₀ := by
    simpa [f₁] using (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul μ
  have hf₂ : HasFDerivAt f₂ (ν • ContinuousLinearMap.snd ℝ ℝ ℝ) x₀ := by
    simpa [f₂] using ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul ν).const_add 1
  have hf₃ : HasFDerivAt f₃
      ((Real.exp (lam * x₀.1) * lam) • ContinuousLinearMap.fst ℝ ℝ ℝ) x₀ := by
    have hlin : HasFDerivAt (fun x : ℝ × ℝ ↦ lam * x.1)
        (lam • ContinuousLinearMap.fst ℝ ℝ ℝ) x₀ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul lam
    convert hlin.exp using 1
    ext <;> simp [smul_smul, mul_comm]
  have hf₁₂ : HasFDerivAt (fun x ↦ f₁ x * f₂ x)
      ((μ * (1 + ν * (Q / 2))) • ContinuousLinearMap.fst ℝ ℝ ℝ) x₀ := by
    convert hf₁.mul hf₂ using 1
    ext <;> simp [x₀, f₁, f₂, mul_comm]
  have hf₁₂₃ : HasFDerivAt (fun x ↦ (f₁ x * f₂ x) * f₃ x)
      ((μ * (1 + ν * (Q / 2))) • ContinuousLinearMap.fst ℝ ℝ ℝ) x₀ := by
    convert hf₁₂.mul hf₃ using 1
    ext <;> simp [x₀, f₁, f₂, f₃]
  exact hf₁₂₃

/-- First-order Taylor remainder of `agingSmoothKernel μ ν lam` at `(u, q)` relative to
`(0, Q / 2)`, computed via `Convex.taylorRemainder` and `HasFDerivAt.taylorRemainder_eq`. -/
theorem taylorRemainder_agingSmoothKernel (μ ν lam Q u q : ℝ) :
    Convex.taylorRemainder (agingSmoothKernel μ ν lam) (u, q) (0, Q / 2) =
      agingSmoothKernel μ ν lam (u, q) - μ * (1 + ν * (Q / 2)) * u := by
  rw [(hasFDerivAt_agingSmoothKernel_at_halfCap μ ν lam Q).taylorRemainder_eq (u, q)]
  simp [agingSmoothKernel_apply]

/-- Convex short-term approximation `μ * (1 + ν * (Q / 2)) * |b|` of the cell aging rate. -/
noncomputable def approxAgingRate (μ ν Q b : ℝ) : ℝ := μ * (1 + ν * (Q / 2)) * |b|

/-- Definitional identity for `approxAgingRate`. -/
theorem approxAgingRate_def (μ ν Q b : ℝ) :
    approxAgingRate μ ν Q b = μ * (1 + ν * (Q / 2)) * |b| := rfl

/-- Pointwise evaluation of `approxAgingRate`. -/
@[simp, grind =]
lemma approxAgingRate_apply (μ ν Q b : ℝ) :
    approxAgingRate μ ν Q b = μ * (1 + ν * (Q / 2)) * |b| := rfl

/-- Exact expression for `simplifiedAgingRate - approxAgingRate` as the Fréchet Taylor remainder
at `(|b|, q)` around `(0, Q / 2)`. -/
theorem simplifiedAgingRate_sub_approxAgingRate_eq_taylorRemainder (μ ν lam Q q b : ℝ) :
    simplifiedAgingRate μ ν lam q b - approxAgingRate μ ν Q b =
      Convex.taylorRemainder (agingSmoothKernel μ ν lam) (|b|, q) (0, Q / 2) := by
  rw [taylorRemainder_agingSmoothKernel, simplifiedAgingRate_eq_kernel, approxAgingRate_apply]

/-- Nonnegativity of `approxAgingRate` for `0 ≤ μ` and `0 ≤ 1 + ν * (Q / 2)`. -/
theorem approxAgingRate_nonneg {μ ν Q : ℝ} (hμ : 0 ≤ μ) (hνQ : 0 ≤ 1 + ν * (Q / 2)) (b : ℝ) :
    0 ≤ approxAgingRate μ ν Q b := by
  rw [approxAgingRate_apply]
  exact mul_nonneg (mul_nonneg hμ hνQ) (abs_nonneg b)

/-- Global convexity of `b ↦ approxAgingRate μ ν Q b` on `ℝ` when `0 ≤ μ` and
`0 ≤ 1 + ν * (Q / 2)`. -/
theorem convexOn_approxAgingRate {μ ν Q : ℝ} (hμ : 0 ≤ μ) (hνQ : 0 ≤ 1 + ν * (Q / 2)) :
    ConvexOn ℝ Set.univ (approxAgingRate μ ν Q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [approxAgingRate_apply, smul_eq_mul]
  have hc : 0 ≤ μ * (1 + ν * (Q / 2)) := mul_nonneg hμ hνQ
  calc μ * (1 + ν * (Q / 2)) * |a * x + b * y|
      ≤ μ * (1 + ν * (Q / 2)) * (|a * x| + |b * y|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hc
    _ = a * (μ * (1 + ν * (Q / 2)) * |x|) + b * (μ * (1 + ν * (Q / 2)) * |y|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        ring

/-- Positive homogeneity of `approxAgingRate` in the current `b`. -/
theorem approxAgingRate_posHomogeneous {μ ν Q t : ℝ} (ht : 0 ≤ t) (b : ℝ) :
    approxAgingRate μ ν Q (t * b) = t * approxAgingRate μ ν Q b := by
  simp only [approxAgingRate_apply, abs_mul, abs_of_nonneg ht]
  ring

/-- Absolute approximation error bound between `simplifiedAgingRate` and `approxAgingRate` for
`0 ≤ q ≤ Q` and `|b| ≤ B`. -/
theorem approxAgingRate_error_bound {μ ν lam Q q b B : ℝ}
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hlam : 0 ≤ lam) (hq0 : 0 ≤ q) (hqQ : q ≤ Q) (hbB : |b| ≤ B) :
    |simplifiedAgingRate μ ν lam q b - approxAgingRate μ ν Q b| ≤
      μ * |b| * ((1 + ν * Q) * (Real.exp (lam * B) - 1) + ν * (Q / 2)) := by
  have hQ0 : 0 ≤ Q := hq0.trans hqQ
  have hfact : simplifiedAgingRate μ ν lam q b - approxAgingRate μ ν Q b =
      μ * |b| * ((1 + ν * q) * (Real.exp (lam * |b|) - 1) + ν * (q - Q / 2)) := by
    simp only [simplifiedAgingRate_apply, approxAgingRate_apply]
    ring
  rw [hfact, abs_mul, abs_of_nonneg (mul_nonneg hμ (abs_nonneg b))]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hμ (abs_nonneg b))
  have hexp0 : 0 ≤ Real.exp (lam * |b|) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hlam (abs_nonneg b)))
  have hexp_le : Real.exp (lam * |b|) - 1 ≤ Real.exp (lam * B) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbB hlam)) 1
  have h1νq0 : 0 ≤ 1 + ν * q := add_nonneg zero_le_one (mul_nonneg hν hq0)
  have h1νq_le : 1 + ν * q ≤ 1 + ν * Q :=
    add_le_add_right (mul_le_mul_of_nonneg_left hqQ hν) 1
  have hterm1 : |(1 + ν * q) * (Real.exp (lam * |b|) - 1)| ≤
      (1 + ν * Q) * (Real.exp (lam * B) - 1) := by
    rw [abs_of_nonneg (mul_nonneg h1νq0 hexp0)]
    exact mul_le_mul h1νq_le hexp_le hexp0 (add_nonneg zero_le_one (mul_nonneg hν hQ0))
  have hq_mid : |q - Q / 2| ≤ Q / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hterm2 : |ν * (q - Q / 2)| ≤ ν * (Q / 2) := by
    rw [abs_mul, abs_of_nonneg hν]
    exact mul_le_mul_of_nonneg_left hq_mid hν
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- Relative approximation error bound between `simplifiedAgingRate` and `approxAgingRate` for
`0 < μ`, `b ≠ 0`, `0 ≤ q ≤ Q`, and `|b| ≤ B`. -/
theorem approxAgingRate_rel_error_bound {μ ν lam Q q b B : ℝ}
    (hμ : 0 < μ) (hν : 0 ≤ ν) (hlam : 0 ≤ lam) (hq0 : 0 ≤ q) (hqQ : q ≤ Q)
    (hb0 : b ≠ 0) (hbB : |b| ≤ B) :
    |simplifiedAgingRate μ ν lam q b - approxAgingRate μ ν Q b| / approxAgingRate μ ν Q b ≤
      ((1 + ν * Q) * (Real.exp (lam * B) - 1) + ν * (Q / 2)) / (1 + ν * (Q / 2)) := by
  have hQ0 : 0 ≤ Q := hq0.trans hqQ
  have h1νQ : 0 < 1 + ν * (Q / 2) := by positivity
  have happrox_pos : 0 < approxAgingRate μ ν Q b := by
    rw [approxAgingRate_apply]
    exact mul_pos (mul_pos hμ h1νQ) (abs_pos.mpr hb0)
  have herr := approxAgingRate_error_bound hμ.le hν hlam hq0 hqQ hbB
  have hdiv : |simplifiedAgingRate μ ν lam q b - approxAgingRate μ ν Q b| /
      approxAgingRate μ ν Q b ≤
      (μ * |b| * ((1 + ν * Q) * (Real.exp (lam * B) - 1) + ν * (Q / 2))) /
        approxAgingRate μ ν Q b :=
    div_le_div_of_nonneg_right herr happrox_pos.le
  refine hdiv.trans_eq ?_
  rw [approxAgingRate_apply]
  have habs_ne : |b| ≠ 0 := abs_ne_zero.mpr hb0
  field_simp [hμ.ne', habs_ne, h1νQ.ne']

/-- The accumulated-charge power law `u ↦ u ^ suriZ` (`z = 0.60`) is not convex on `[0, ∞)`,
explaining why holding `μ` constant over short horizons is necessary for convexity. -/
theorem not_convexOn_rpow_suriZ :
    ¬ ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ suriZ) := by
  intro hconv
  have h := hconv.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (zero_le_one : (1 : ℝ) ∈ Set.Ici 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, mul_one, suriZ_def] at h
  rw [Real.zero_rpow (by norm_num), Real.one_rpow, mul_zero, zero_add, mul_one] at h
  have hstrict : (1 / 2 : ℝ) ^ (1 : ℝ) < (1 / 2 : ℝ) ^ (0.60 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)
  rw [Real.rpow_one] at hstrict
  linarith

end ConvexApproximation

/-! ### Multi-cell battery pack scaling -/

section BatteryScaling

/-- Multi-cell battery power `V * N * b_cell` (W) from nominal cell voltage `V` (V), cell count
`N`, and single-cell current `b_cell` (A). -/
def batteryPower (V : ℝ) (N : ℕ) (b_cell : ℝ) : ℝ := V * N * b_cell

/-- Definitional identity for `batteryPower`. -/
theorem batteryPower_def (V : ℝ) (N : ℕ) (b_cell : ℝ) :
    batteryPower V N b_cell = V * N * b_cell := rfl

/-- Pointwise evaluation of `batteryPower`. -/
@[simp, grind =]
lemma batteryPower_apply (V : ℝ) (N : ℕ) (b_cell : ℝ) :
    batteryPower V N b_cell = V * N * b_cell := rfl

/-- Multi-cell battery energy charge `V * N * q_cell` (Wh) from nominal cell voltage `V` (V),
cell count `N`, and single-cell charge `q_cell` (Ah). -/
def batteryCharge (V : ℝ) (N : ℕ) (q_cell : ℝ) : ℝ := V * N * q_cell

/-- Definitional identity for `batteryCharge`. -/
theorem batteryCharge_def (V : ℝ) (N : ℕ) (q_cell : ℝ) :
    batteryCharge V N q_cell = V * N * q_cell := rfl

/-- Pointwise evaluation of `batteryCharge`. -/
@[simp, grind =]
lemma batteryCharge_apply (V : ℝ) (N : ℕ) (q_cell : ℝ) :
    batteryCharge V N q_cell = V * N * q_cell := rfl

/-- Multi-cell battery energy capacity `V * N * Q_cell` (Wh) from nominal cell voltage `V` (V),
cell count `N`, and single-cell capacity `Q_cell` (Ah). -/
def batteryCap (V : ℝ) (N : ℕ) (Q_cell : ℝ) : ℝ := V * N * Q_cell

/-- Definitional identity for `batteryCap`. -/
theorem batteryCap_def (V : ℝ) (N : ℕ) (Q_cell : ℝ) :
    batteryCap V N Q_cell = V * N * Q_cell := rfl

/-- Pointwise evaluation of `batteryCap`. -/
@[simp, grind =]
lemma batteryCap_apply (V : ℝ) (N : ℕ) (Q_cell : ℝ) :
    batteryCap V N Q_cell = V * N * Q_cell := rfl

/-- One-step charge dynamics equivariance under multi-cell pack scaling. -/
theorem batteryStep_eq (V : ℝ) (N : ℕ) (δ q_cell b_cell : ℝ) :
    cellChargeStep δ (batteryCharge V N q_cell) (batteryPower V N b_cell) =
      batteryCharge V N (cellChargeStep δ q_cell b_cell) := by
  simp only [cellChargeStep_apply, batteryCharge_apply, batteryPower_apply]
  ring

/-- Trajectory equivariance under multi-cell pack scaling. -/
theorem batteryTrajectory_eq (V : ℝ) (N : ℕ) (δ q₁ : ℝ) (b : ℕ → ℝ) (k : ℕ) :
    cellTrajectory δ (batteryCharge V N q₁) (fun j ↦ batteryPower V N (b j)) k =
      batteryCharge V N (cellTrajectory δ q₁ b k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cellTrajectory_succ, ih, cellTrajectory_succ]
    simp only [batteryCharge_apply, batteryPower_apply]
    ring

/-- Box constraint equivalence under multi-cell pack scaling for `0 < V` and `0 < N`. -/
theorem batteryBox_iff {V : ℝ} {N : ℕ} (hV : 0 < V) (hN : 0 < N) (q Q : ℝ) :
    (0 ≤ batteryCharge V N q ∧ batteryCharge V N q ≤ batteryCap V N Q) ↔ 0 ≤ q ∧ q ≤ Q := by
  have hVN : 0 < V * (N : ℝ) := mul_pos hV (Nat.cast_pos.mpr hN)
  simp only [batteryCharge_apply, batteryCap_apply]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨nonneg_of_mul_nonneg_right h0 hVN, le_of_mul_le_mul_left h1 hVN⟩
  · rintro ⟨h0, h1⟩
    exact ⟨mul_nonneg hVN.le h0, mul_le_mul_of_nonneg_left h1 hVN.le⟩

/-- Maximum current/power constraint equivalence under multi-cell pack scaling for `0 < V` and
`0 < N`. -/
theorem batteryMaxCurrent_iff {V : ℝ} {N : ℕ} (hV : 0 < V) (hN : 0 < N) (b Q₀ C : ℝ) :
    |batteryPower V N b| ≤ batteryCap V N Q₀ * C ↔ |b| ≤ Q₀ * C := by
  have hVN : 0 < V * (N : ℝ) := mul_pos hV (Nat.cast_pos.mpr hN)
  simp only [batteryPower_apply, batteryCap_apply, abs_mul, abs_of_pos hVN]
  rw [mul_assoc (V * (N : ℝ)) Q₀ C]
  exact mul_le_mul_iff_right₀ hVN

/-- Full admissibility equivalence between cell-level and multi-cell battery-level schedules for
`0 < V` and `0 < N`. -/
theorem isAdmissible_battery_iff_cell {V : ℝ} {N : ℕ} (hV : 0 < V) (hN : 0 < N)
    (δ C : ℝ) (Q b : ℕ → ℝ) (q₁ : ℝ) (T : ℕ) :
    IsAdmissibleCellSchedule δ C (fun k ↦ batteryCap V N (Q k))
        (fun k ↦ batteryPower V N (b k)) (batteryCharge V N q₁) T ↔
      IsAdmissibleCellSchedule δ C Q b q₁ T := by
  have hVN : 0 < V * (N : ℝ) := mul_pos hV (Nat.cast_pos.mpr hN)
  simp only [isAdmissibleCellSchedule_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hQ_iff : (∀ k ≤ T, 0 < batteryCap V N (Q k)) ↔ ∀ k ≤ T, 0 < Q k :=
    forall₂_congr fun k _ ↦ by simpa [batteryCap_apply] using mul_pos_iff_of_pos_left hVN
  have hbox_iff :
      (∀ k ≤ T,
        0 ≤ cellTrajectory δ (batteryCharge V N q₁) (fun j ↦ batteryPower V N (b j)) k ∧
        cellTrajectory δ (batteryCharge V N q₁) (fun j ↦ batteryPower V N (b j)) k ≤
          batteryCap V N (Q k)) ↔
      (∀ k ≤ T, 0 ≤ cellTrajectory δ q₁ b k ∧ cellTrajectory δ q₁ b k ≤ Q k) :=
    forall₂_congr fun k _ ↦ by
      rw [batteryTrajectory_eq]
      exact batteryBox_iff hV hN _ _
  have hcur_iff :
      (∀ k < T, |batteryPower V N (b k)| ≤ batteryCap V N (Q 0) * C) ↔
      (∀ k < T, |b k| ≤ Q 0 * C) :=
    forall₂_congr fun k _ ↦ batteryMaxCurrent_iff hV hN (b k) (Q 0) C
  exact and_congr hQ_iff (and_congr hbox_iff hcur_iff)

/-- C-rate invariance under multi-cell pack scaling for `0 < V` and `0 < N`. -/
theorem batteryCRate_eq {V : ℝ} {N : ℕ} (hV : 0 < V) (hN : 0 < N) (b Q : ℝ) :
    |batteryPower V N b| / batteryCap V N Q = |b| / Q := by
  have hVN : 0 < V * (N : ℝ) := mul_pos hV (Nat.cast_pos.mpr hN)
  simp only [batteryPower_apply, batteryCap_apply, abs_mul, abs_of_pos hVN]
  rw [mul_div_mul_left _ _ hVN.ne']

/-- State-of-charge invariance under multi-cell pack scaling for `0 < V` and `0 < N`. -/
theorem batterySoC_eq {V : ℝ} {N : ℕ} (hV : 0 < V) (hN : 0 < N) (q Q : ℝ) :
    cellSoC (batteryCharge V N q) (batteryCap V N Q) = cellSoC q Q := by
  have hVN : 0 < V * (N : ℝ) := mul_pos hV (Nat.cast_pos.mpr hN)
  simp only [cellSoC_apply, batteryCharge_apply, batteryCap_apply]
  exact mul_div_mul_left q Q hVN.ne'

/-- Normalized capacity loss invariance under multi-cell pack scaling for `0 < V` and `0 < N`. -/
theorem batteryNormalizedCapLoss_eq {V : ℝ} {N : ℕ} (hV : 0 < V) (hN : 0 < N)
    (Q : ℕ → ℝ) (k : ℕ) :
    normalizedCapLoss (fun j ↦ batteryCap V N (Q j)) k = normalizedCapLoss Q k := by
  have hVN : 0 < V * (N : ℝ) := mul_pos hV (Nat.cast_pos.mpr hN)
  simp only [normalizedCapLoss_apply, batteryCap_apply]
  rw [← mul_sub, mul_div_mul_left _ _ hVN.ne']

/-- Aging rate invariance under multi-cell pack scaling for `0 < V` and `0 < N`. -/
theorem batteryAgingRate_eq {V : ℝ} {N : ℕ} (hV : 0 < V) (hN : 0 < N)
    (δ : ℝ) (Q : ℕ → ℝ) (k : ℕ) :
    agingRate δ (fun j ↦ batteryCap V N (Q j)) k = agingRate δ Q k := by
  simp only [agingRate_apply, batteryNormalizedCapLoss_eq hV hN]

/-- Lifetime equivalence under multi-cell pack scaling for `0 < V` and `0 < N`. -/
theorem isCellLifetimeAt_battery_iff {V : ℝ} {N : ℕ} (hV : 0 < V) (hN : 0 < N)
    (Q : ℕ → ℝ) (θ : ℝ) (L : ℕ) :
    IsCellLifetimeAt (fun j ↦ batteryCap V N (Q j)) θ L ↔ IsCellLifetimeAt Q θ L := by
  have hVN : 0 < V * (N : ℝ) := mul_pos hV (Nat.cast_pos.mpr hN)
  simp only [isCellLifetimeAt_iff, batteryCap_apply]
  have hle : ∀ k, θ * (V * (N : ℝ) * Q 0) ≤ V * (N : ℝ) * Q k ↔ θ * Q 0 ≤ Q k := fun k ↦ by
    rw [show θ * (V * (N : ℝ) * Q 0) = V * (N : ℝ) * (θ * Q 0) by ring]
    exact mul_le_mul_iff_right₀ hVN
  have hlt : V * (N : ℝ) * Q L < θ * (V * (N : ℝ) * Q 0) ↔ Q L < θ * Q 0 := by
    rw [show θ * (V * (N : ℝ) * Q 0) = V * (N : ℝ) * (θ * Q 0) by ring]
    exact mul_lt_mul_iff_right₀ hVN
  simp [hle, hlt]

/-- Exact invariance of `simplifiedAgingRate` under battery pack scaling with rescaled
coefficients `μ / (V * N)`, `ν / (V * N)`, and `lam / (V * N)` for `0 < V` and `0 < N`. -/
theorem simplifiedAgingRate_battery_eq {V : ℝ} {N : ℕ} (hV : 0 < V) (hN : 0 < N)
    (μ ν lam q b_cell : ℝ) :
    simplifiedAgingRate (μ / (V * N)) (ν / (V * N)) (lam / (V * N))
        (batteryCharge V N q) (batteryPower V N b_cell) =
      simplifiedAgingRate μ ν lam q b_cell := by
  have hVN : 0 < V * (N : ℝ) := mul_pos hV (Nat.cast_pos.mpr hN)
  simp only [simplifiedAgingRate_apply, batteryCharge_apply, batteryPower_apply, abs_mul,
    abs_of_pos hVN]
  have h1 : μ / (V * (N : ℝ)) * (V * (N : ℝ) * |b_cell|) = μ * |b_cell| := by
    field_simp [hVN.ne']
  have h2 : ν / (V * (N : ℝ)) * (V * (N : ℝ) * q) = ν * q := by
    field_simp [hVN.ne']
  have h3 : lam / (V * (N : ℝ)) * (V * (N : ℝ) * |b_cell|) = lam * |b_cell| := by
    field_simp [hVN.ne']
  rw [h1, h2, h3]

/-- Exact invariance of `approxAgingRate` under battery pack scaling with rescaled
coefficients `μ / (V * N)` and `ν / (V * N)` for `0 < V` and `0 < N`. -/
theorem approxAgingRate_battery_eq {V : ℝ} {N : ℕ} (hV : 0 < V) (hN : 0 < N)
    (μ ν Q b_cell : ℝ) :
    approxAgingRate (μ / (V * N)) (ν / (V * N)) (batteryCap V N Q) (batteryPower V N b_cell) =
      approxAgingRate μ ν Q b_cell := by
  have hVN : 0 < V * (N : ℝ) := mul_pos hV (Nat.cast_pos.mpr hN)
  simp only [approxAgingRate_apply, batteryCap_apply, batteryPower_apply, abs_mul, abs_of_pos hVN]
  field_simp [hVN.ne']

end BatteryScaling

/-! ### Numerical example and symmetric full-cycle throughput -/

section NumericalExample

/-- Number of cells `N = 5000000` in the benchmark multi-cell battery example. -/
def exampleBatteryCells : ℕ := 5000000

/-- Definitional identity for `exampleBatteryCells`. -/
theorem exampleBatteryCells_def : exampleBatteryCells = 5000000 := rfl

/-- Maximum C-rate `0.33` (1/h) in the benchmark multi-cell battery example. -/
def exampleBatteryC : ℝ := 0.33

/-- Definitional identity for `exampleBatteryC`. -/
theorem exampleBatteryC_def : exampleBatteryC = (0.33 : ℝ) := rfl

/-- Total benchmark battery energy capacity in Wh:
`batteryCap 3.3 5000000 2.5 = 41250000` (41.25 MWh). -/
theorem exampleBatteryCapWh_eq :
    batteryCap nominalCellVoltage exampleBatteryCells nominalCellCapAh = 41250000 := by
  rw [batteryCap_apply, nominalCellVoltage_def, exampleBatteryCells_def, nominalCellCapAh_def]
  norm_num

/-- Total daily absolute charge/energy throughput `∑ j ∈ Finset.range T_day, |b j| * δ`. -/
def dailyThroughput (δ : ℝ) (b : ℕ → ℝ) (T_day : ℕ) : ℝ :=
  ∑ j ∈ Finset.range T_day, |b j| * δ

/-- Definitional identity for `dailyThroughput`. -/
theorem dailyThroughput_def (δ : ℝ) (b : ℕ → ℝ) (T_day : ℕ) :
    dailyThroughput δ b T_day = ∑ j ∈ Finset.range T_day, |b j| * δ := rfl

/-- Pointwise evaluation of `dailyThroughput`. -/
@[simp, grind =]
lemma dailyThroughput_apply (δ : ℝ) (b : ℕ → ℝ) (T_day : ℕ) :
    dailyThroughput δ b T_day = ∑ j ∈ Finset.range T_day, |b j| * δ := rfl

/-- Total daily approximate capacity loss over `T_day` intervals of length `δ`:
`∑ j ∈ Finset.range T_day, approxAgingRate μ ν Q (b j) * δ`. -/
noncomputable def approxDailyLoss (μ ν Q δ : ℝ) (b : ℕ → ℝ) (T_day : ℕ) : ℝ :=
  ∑ j ∈ Finset.range T_day, approxAgingRate μ ν Q (b j) * δ

/-- Definitional identity for `approxDailyLoss`. -/
theorem approxDailyLoss_def (μ ν Q δ : ℝ) (b : ℕ → ℝ) (T_day : ℕ) :
    approxDailyLoss μ ν Q δ b T_day =
      ∑ j ∈ Finset.range T_day, approxAgingRate μ ν Q (b j) * δ := rfl

/-- Pointwise evaluation of `approxDailyLoss`. -/
@[simp, grind =]
lemma approxDailyLoss_apply (μ ν Q δ : ℝ) (b : ℕ → ℝ) (T_day : ℕ) :
    approxDailyLoss μ ν Q δ b T_day =
      ∑ j ∈ Finset.range T_day, approxAgingRate μ ν Q (b j) * δ := rfl

/-- Daily approximate loss factors as the linear coefficient `μ * (1 + ν * (Q / 2))` times
`dailyThroughput δ b T_day`. -/
theorem approxDailyLoss_eq_mul_throughput (μ ν Q δ : ℝ) (b : ℕ → ℝ) (T_day : ℕ) :
    approxDailyLoss μ ν Q δ b T_day =
      μ * (1 + ν * (Q / 2)) * dailyThroughput δ b T_day := by
  simp only [approxDailyLoss_apply, approxAgingRate_apply, dailyThroughput_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Single full charge-discharge cycle throughput identity: if a cycle of `P` steps beginning at
`k₀` splits at `m ≤ P` into a discharge phase (`b (k₀ + j) ≥ 0` for `j < m`, removing depth `Q`)
and a charge phase (`b (k₀ + j) ≤ 0` for `m ≤ j < P`, restoring depth `Q`), then the absolute
throughput over the cycle is `2 * Q`. -/
theorem fullCycle_throughput_eq {δ Q : ℝ} {b : ℕ → ℝ} {k₀ m P : ℕ} (hm : m ≤ P)
    (hdis_sign : ∀ j < m, 0 ≤ b (k₀ + j))
    (hchg_sign : ∀ j, m ≤ j → j < P → b (k₀ + j) ≤ 0)
    (hdis_tot : ∑ j ∈ Finset.range m, b (k₀ + j) * δ = Q)
    (hchg_tot : ∑ j ∈ Finset.Ico m P, (-b (k₀ + j)) * δ = Q) :
    ∑ j ∈ Finset.range P, |b (k₀ + j)| * δ = 2 * Q := by
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m P) := by
    rw [Finset.range_eq_Ico]
    exact Finset.Ico_disjoint_Ico_consecutive 0 m P
  have hsplit : Finset.range P = Finset.range m ∪ Finset.Ico m P := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) hm).symm
  rw [hsplit, Finset.sum_union hdisj]
  have hs1 : ∑ j ∈ Finset.range m, |b (k₀ + j)| * δ = Q := by
    rw [← hdis_tot]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [abs_of_nonneg (hdis_sign j (Finset.mem_range.mp hj))]
  have hs2 : ∑ j ∈ Finset.Ico m P, |b (k₀ + j)| * δ = Q := by
    rw [← hchg_tot]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_Ico.mp hj
    rw [abs_of_nonpos (hchg_sign j hj'.1 hj'.2)]
  rw [hs1, hs2]
  ring

/-- Multi-cycle daily throughput identity: `K` consecutive full charge-discharge cycles of depth `Q`
each yield total daily `|b|` throughput `2 * K * Q`. -/
theorem k_fullCycles_dailyThroughput_eq {δ Q : ℝ} {b : ℕ → ℝ} {K P : ℕ}
    (m : ℕ → ℕ) (hm : ∀ c < K, m c ≤ P)
    (hdis_sign : ∀ c < K, ∀ j < m c, 0 ≤ b (c * P + j))
    (hchg_sign : ∀ c < K, ∀ j, m c ≤ j → j < P → b (c * P + j) ≤ 0)
    (hdis_tot : ∀ c < K, ∑ j ∈ Finset.range (m c), b (c * P + j) * δ = Q)
    (hchg_tot : ∀ c < K, ∑ j ∈ Finset.Ico (m c) P, (-b (c * P + j)) * δ = Q) :
    dailyThroughput δ b (K * P) = 2 * (K : ℝ) * Q := by
  rw [dailyThroughput_apply]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih
      (fun c hc ↦ hm c (Nat.lt_succ_of_lt hc))
      (fun c hc ↦ hdis_sign c (Nat.lt_succ_of_lt hc))
      (fun c hc ↦ hchg_sign c (Nat.lt_succ_of_lt hc))
      (fun c hc ↦ hdis_tot c (Nat.lt_succ_of_lt hc))
      (fun c hc ↦ hchg_tot c (Nat.lt_succ_of_lt hc))]
    have hlast : ∑ j ∈ Finset.range P, |b (K * P + j)| * δ = 2 * Q :=
      fullCycle_throughput_eq (hm K (Nat.lt_succ_self K))
        (hdis_sign K (Nat.lt_succ_self K)) (hchg_sign K (Nat.lt_succ_self K))
        (hdis_tot K (Nat.lt_succ_self K)) (hchg_tot K (Nat.lt_succ_self K))
    rw [hlast, Nat.cast_succ]
    ring

/-- Exact 2:1 daily approximate loss ratio between a `4`-cycles/day full-cycle schedule and a
`2`-cycles/day full-cycle schedule of depth `Q` (matching the 2:1 lifetime ratio). -/
theorem approxDailyLoss_four_cycles_eq_two_mul_two_cycles
    {μ ν Q δ₂ δ₄ : ℝ} {b₂ b₄ : ℕ → ℝ} {P₂ P₄ : ℕ}
    (m₂ m₄ : ℕ → ℕ)
    (hm₂ : ∀ c < 2, m₂ c ≤ P₂) (hm₄ : ∀ c < 4, m₄ c ≤ P₄)
    (hdis₂ : ∀ c < 2, ∀ j < m₂ c, 0 ≤ b₂ (c * P₂ + j))
    (hchg₂ : ∀ c < 2, ∀ j, m₂ c ≤ j → j < P₂ → b₂ (c * P₂ + j) ≤ 0)
    (hdtot₂ : ∀ c < 2, ∑ j ∈ Finset.range (m₂ c), b₂ (c * P₂ + j) * δ₂ = Q)
    (hctot₂ : ∀ c < 2, ∑ j ∈ Finset.Ico (m₂ c) P₂, (-b₂ (c * P₂ + j)) * δ₂ = Q)
    (hdis₄ : ∀ c < 4, ∀ j < m₄ c, 0 ≤ b₄ (c * P₄ + j))
    (hchg₄ : ∀ c < 4, ∀ j, m₄ c ≤ j → j < P₄ → b₄ (c * P₄ + j) ≤ 0)
    (hdtot₄ : ∀ c < 4, ∑ j ∈ Finset.range (m₄ c), b₄ (c * P₄ + j) * δ₄ = Q)
    (hctot₄ : ∀ c < 4, ∑ j ∈ Finset.Ico (m₄ c) P₄, (-b₄ (c * P₄ + j)) * δ₄ = Q) :
    approxDailyLoss μ ν Q δ₄ b₄ (4 * P₄) =
      2 * approxDailyLoss μ ν Q δ₂ b₂ (2 * P₂) := by
  rw [approxDailyLoss_eq_mul_throughput, approxDailyLoss_eq_mul_throughput]
  rw [k_fullCycles_dailyThroughput_eq m₂ hm₂ hdis₂ hchg₂ hdtot₂ hctot₂]
  rw [k_fullCycles_dailyThroughput_eq m₄ hm₄ hdis₄ hchg₄ hdtot₄ hctot₄]
  norm_num
  ring

/-- Symmetric constant-current periodic full-cycle schedule: each cycle consists of `m`
discharging intervals of constant current `I` followed by `m` charging intervals of constant
current `-I`. -/
def symmetricCycleSchedule (m : ℕ) (I : ℝ) (k : ℕ) : ℝ :=
  if k % (2 * m) < m then I else -I

/-- Definitional identity for `symmetricCycleSchedule`. -/
theorem symmetricCycleSchedule_def (m : ℕ) (I : ℝ) (k : ℕ) :
    symmetricCycleSchedule m I k = if k % (2 * m) < m then I else -I := rfl

/-- Pointwise evaluation of `symmetricCycleSchedule`. -/
@[simp, grind =]
lemma symmetricCycleSchedule_apply (m : ℕ) (I : ℝ) (k : ℕ) :
    symmetricCycleSchedule m I k = if k % (2 * m) < m then I else -I := rfl

private lemma symmetricCycleSchedule_trajectory {δ Q₀ : ℝ} {m : ℕ} (hm : 0 < m)
    (hδ : 0 < δ) (k : ℕ) :
    cellTrajectory δ Q₀ (symmetricCycleSchedule m (Q₀ / (m * δ))) k =
      if k % (2 * m) ≤ m then
        Q₀ - ((k % (2 * m) : ℕ) : ℝ) * (Q₀ / m)
      else
        (((k % (2 * m) : ℕ) : ℝ) - m) * (Q₀ / m) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h2m_pos : 0 < 2 * m := Nat.mul_pos (by norm_num) hm
  induction k with
  | zero =>
    simp [hm.le]
  | succ k ih =>
    rw [cellTrajectory_succ, ih, symmetricCycleSchedule_apply]
    set r := k % (2 * m)
    have hr_lt : r < 2 * m := Nat.mod_lt k h2m_pos
    have hmul_step : δ * (Q₀ / (m * δ)) = Q₀ / m := by field_simp [hm_ne, hδ.ne']
    have hmod_succ : (k + 1) % (2 * m) = (r + 1) % (2 * m) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
    rw [hmod_succ]
    by_cases hlt : r < m
    · have hmod_eq : (r + 1) % (2 * m) = r + 1 := Nat.mod_eq_of_lt (by omega)
      have hle_k : r ≤ m := hlt.le
      have hle_s : r + 1 ≤ m := hlt
      simp only [hmod_eq, hle_k, hlt, hle_s, ↓reduceIte]
      rw [hmul_step, Nat.cast_add, Nat.cast_one]
      ring
    · by_cases hlast : r + 1 = 2 * m
      · have hmod_eq : (r + 1) % (2 * m) = 0 := by rw [hlast]; simp
        by_cases hm1 : m = 1
        · subst hm1
          have hr1 : r = 1 := by omega
          simp only [hr1, le_rfl, lt_irrefl, ↓reduceIte]
          rw [mul_neg, hmul_step]
          norm_num
        · have hnot_le_r : ¬ (r ≤ m) := by omega
          have hr_cast : (r : ℝ) = 2 * (m : ℝ) - 1 := by
            have h1 : (r + 1 : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hlast
            linarith
          simp only [hmod_eq, hnot_le_r, hlt, Nat.zero_le, ↓reduceIte]
          rw [mul_neg, hmul_step, Nat.cast_zero, zero_mul, sub_zero, hr_cast]
          field_simp [hm_ne]
          ring
      · have hmod_eq : (r + 1) % (2 * m) = r + 1 := Nat.mod_eq_of_lt (by omega)
        have hnot_le_s : ¬ (r + 1 ≤ m) := by omega
        rcases eq_or_lt_of_le (not_lt.mp hlt) with hrm | hm_lt
        · have hle_r : r ≤ m := hrm.symm.le
          simp only [hmod_eq, hle_r, hlt, hnot_le_s, ↓reduceIte]
          rw [mul_neg, hmul_step, ← hrm, Nat.cast_add, Nat.cast_one]
          field_simp [hm_ne]
          ring
        · have hnot_le_r : ¬ (r ≤ m) := not_le.mpr hm_lt
          simp only [hmod_eq, hnot_le_r, hlt, hnot_le_s, ↓reduceIte]
          rw [mul_neg, hmul_step, Nat.cast_add, Nat.cast_one]
          ring

/-- Admissibility and daily throughput `2 * K * Q₀` of the symmetric constant-current `K`-cycle
schedule starting full from `Q₀` with `m` steps per half-cycle (`P = 2 * m`), constant capacity
`Q _ = Q₀`, and current `I = Q₀ / (m * δ) ≤ Q₀ * C`. -/
theorem isAdmissible_symmetricCycleSchedule {δ C Q₀ : ℝ} {K m : ℕ}
    (hδ : 0 < δ) (hC : 0 < C) (hQ₀ : 0 < Q₀) (hm : 0 < m)
    (hI : Q₀ / (m * δ) ≤ Q₀ * C) :
    IsAdmissibleCellSchedule δ C (fun _ ↦ Q₀)
        (symmetricCycleSchedule m (Q₀ / (m * δ))) Q₀ (K * (2 * m)) ∧
      dailyThroughput δ (symmetricCycleSchedule m (Q₀ / (m * δ))) (K * (2 * m)) =
        2 * (K : ℝ) * Q₀ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hI_nonneg : 0 ≤ Q₀ / (m * δ) := div_nonneg hQ₀.le (mul_nonneg hm_pos.le hδ.le)
  refine ⟨?_, ?_⟩
  · simp only [isAdmissibleCellSchedule_iff]
    refine ⟨hδ, hC, fun _ _ ↦ hQ₀, fun k _ ↦ ?_, fun k _ ↦ ?_⟩
    · rw [symmetricCycleSchedule_trajectory hm hδ k]
      set r := k % (2 * m)
      have hr_lt : r < 2 * m := Nat.mod_lt k (Nat.mul_pos (by norm_num) hm)
      split_ifs with hle
      · have hr_le : (r : ℝ) ≤ m := Nat.cast_le.mpr hle
        have hdiv_le : (r : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr hr_le
        have hprod : (r : ℝ) * (Q₀ / m) ≤ Q₀ := by
          rw [show (r : ℝ) * (Q₀ / m) = ((r : ℝ) / m) * Q₀ by ring]
          exact mul_le_of_le_one_left hQ₀.le hdiv_le
        exact ⟨sub_nonneg.mpr hprod, sub_le_self Q₀ (mul_nonneg (Nat.cast_nonneg r)
          (div_nonneg hQ₀.le hm_pos.le))⟩
      · have hgt : m < r := Nat.lt_of_not_le hle
        have hr_sub_le : (r : ℝ) - m ≤ m := by
          have : (r : ℝ) < 2 * m := by exact_mod_cast hr_lt
          linarith
        have hdiv_le : ((r : ℝ) - m) / m ≤ 1 := (div_le_one hm_pos).mpr hr_sub_le
        have hprod : ((r : ℝ) - m) * (Q₀ / m) ≤ Q₀ := by
          rw [show ((r : ℝ) - m) * (Q₀ / m) = (((r : ℝ) - m) / m) * Q₀ by ring]
          exact mul_le_of_le_one_left hQ₀.le hdiv_le
        exact ⟨mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hgt.le))
          (div_nonneg hQ₀.le hm_pos.le), hprod⟩
    · rw [symmetricCycleSchedule_apply]
      split_ifs
      · rwa [abs_of_nonneg hI_nonneg]
      · rwa [abs_neg, abs_of_nonneg hI_nonneg]
  · refine k_fullCycles_dailyThroughput_eq (fun _ ↦ m) (fun _ _ ↦ by omega) ?_ ?_ ?_ ?_
    · intro c _ j hj
      rw [symmetricCycleSchedule_apply, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (by omega : j < 2 * m)]
      simp [hj, hI_nonneg]
    · intro c _ j hmj hjP
      rw [symmetricCycleSchedule_apply, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjP]
      simp [not_lt.mpr hmj, hI_nonneg]
    · intro c _
      have hcongr : ∀ j ∈ Finset.range m,
          symmetricCycleSchedule m (Q₀ / (m * δ)) (c * (2 * m) + j) * δ = Q₀ / m := fun j hj ↦ by
        have hj' : j < m := Finset.mem_range.mp hj
        rw [symmetricCycleSchedule_apply, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt (by omega : j < 2 * m)]
        simp only [hj', ↓reduceIte]
        field_simp [hm_pos.ne', hδ.ne']
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    · intro c _
      have hcongr : ∀ j ∈ Finset.Ico m (2 * m),
          (-symmetricCycleSchedule m (Q₀ / (m * δ)) (c * (2 * m) + j)) * δ = Q₀ / m :=
        fun j hj ↦ by
          have hj' := Finset.mem_Ico.mp hj
          rw [symmetricCycleSchedule_apply, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj'.2]
          simp only [not_lt.mpr hj'.1, ↓reduceIte]
          field_simp [hm_pos.ne', hδ.ne']
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico,
        show 2 * m - m = m by omega, nsmul_eq_mul]
      field_simp [hm_pos.ne']

end NumericalExample

end Papers.arxiv_2505_09030
