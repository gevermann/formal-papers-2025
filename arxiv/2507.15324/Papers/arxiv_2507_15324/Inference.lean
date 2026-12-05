module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Heidema, H. J. van Waarde, B.
   Besselink, "Learning in Memristive Neural Networks", arXiv:2507.15324,
   https://arxiv.org/abs/2507.15324v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15324.Circuit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Invasive Inference in Memristive Neural Networks

This module formalizes Section IV and Appendix A of Heidema, van Waarde, and Besselink
(`arXiv:2507.15324v1`), establishing non-invasive inference on the interconnected memristive
crossbar ANN circuit using block voltage signals.

## Main declarations

- `Papers.arxiv_2507_15324.blockSignal`, `Papers.arxiv_2507_15324.blockSignalMidpointZero`,
  `Papers.arxiv_2507_15324.not_isOddOnIntervalClosed_blockSignal_left`,
  `Papers.arxiv_2507_15324.not_isOddOnIntervalClosed_blockSignal_right`: block signal `Q(t)`,
  midpoint counterexamples to `IsOddOnIntervalClosed`, and the midpoint-zeroed variant.
- `Papers.arxiv_2507_15324.crossbar_even_flux_and_odd_voltage_of_isOddOnInterval`,
  `Papers.arxiv_2507_15324.crossbar_even_flux_and_odd_voltage_of_isOddOnIntervalClosed`,
  `Papers.arxiv_2507_15324.lemma_odd_voltage`,
  `Papers.arxiv_2507_15324.lemma_odd_voltage_openMidpoint`: Lemma 1 propagation of interval
  oddness of voltages and interval evenness (with midpoint/endpoint restoration) of fluxes.
- `Papers.arxiv_2507_15324.inferenceEncode`,
  `Papers.arxiv_2507_15324.inferenceEncodeMidpointZero`,
  `Papers.arxiv_2507_15324.inferenceDecode`,
  `Papers.arxiv_2507_15324.theorem_inference`,
  `Papers.arxiv_2507_15324.theorem_inference_of_odd_continuous`,
  `Papers.arxiv_2507_15324.theorem_inference_midpointZero`: Theorem 1 solving
  `SolvesInferenceProblem` on horizon `T = 4 * τ` via both `lemma_odd_voltage_openMidpoint`
  (`blockSignal`) and `lemma_odd_voltage` (`blockSignalMidpointZero`).

## Source correspondence

- `Inference/BlockSignal.tex` (`\label{eqn: V reading}`,
  lines 2--32) and `Appendix/Proof_of_lemma_1.tex` (lines 1--39): block signal `Q(t)` and Lemma 1.
- `Inference/InputSignal.tex` (`\label{theorem: inference}`, lines 6--56): Theorem 1.

## Formalization notes

In `arXiv:2507.15324v1`, `Introduction/introduction.tex` (line 57) defines oddness on `[a, b]` on
`x ∈ [a, (a + b) / 2]` (`IsOddOnIntervalClosed`), whereas `Inference/BlockSignal.tex` (line 14)
states that `Q` in `\eqref{eqn: V reading}` is odd on `[-2τ, 0]` and `[0, 2τ]`. Since `Q(±τ) = 1`
for `τ > 0`, `IsOddOnIntervalClosed` fails at `±τ` (`not_isOddOnIntervalClosed_blockSignal_left`,
`not_isOddOnIntervalClosed_blockSignal_right`). Both reconciliations hold: `Q` satisfies
`IsOddOnInterval` (`x ∈ [a, (a + b) / 2)`), which suffices for `lemma_odd_voltage_openMidpoint`
and `theorem_inference` on unmodified `Q` since singletons have measure zero; alternatively,
`blockSignalMidpointZero` (`Q(±τ) = 0`) satisfies `IsOddOnIntervalClosed` on both intervals.
-/

public section

namespace Papers.arxiv_2507_15324

open MeasureTheory Set
open scoped Matrix

/-! ### Section IV-A: Block Signal and Interval Reflection Symmetry -/

/-- Piecewise-constant block signal `Q(t)` on `ℝ` (`\eqref{eqn: V reading}`): equals `-1` on
`[-2τ, -τ)` and `(τ, 2τ]`, `1` on `[-τ, τ]`, and `0` outside `[-2τ, 2τ]`. -/
noncomputable def blockSignal (τ t : ℝ) : ℝ :=
  if t < -2 * τ then 0 else if t < -τ then -1 else if t ≤ τ then 1
  else if t ≤ 2 * τ then -1 else 0

theorem blockSignal_def (τ t : ℝ) :
    blockSignal τ t = if t < -2 * τ then 0 else if t < -τ then -1 else if t ≤ τ then 1
      else if t ≤ 2 * τ then -1 else 0 := by rfl

theorem blockSignal_of_lt_neg_two_mul {τ t : ℝ} (ht : t < -2 * τ) : blockSignal τ t = 0 := by
  unfold blockSignal; split_ifs <;> linarith

theorem blockSignal_of_neg_two_mul_le_of_lt_neg {τ t : ℝ} (h₁ : -2 * τ ≤ t) (h₂ : t < -τ) :
    blockSignal τ t = -1 := by unfold blockSignal; split_ifs <;> linarith

theorem blockSignal_of_neg_le_of_le {τ t : ℝ} (h₁ : -τ ≤ t) (h₂ : t ≤ τ) :
    blockSignal τ t = 1 := by unfold blockSignal; split_ifs <;> linarith

@[simp] theorem blockSignal_zero {τ : ℝ} (hτ : 0 ≤ τ) : blockSignal τ 0 = 1 :=
  blockSignal_of_neg_le_of_le (by linarith) hτ

@[simp] theorem blockSignal_self {τ : ℝ} (hτ : 0 ≤ τ) : blockSignal τ τ = 1 :=
  blockSignal_of_neg_le_of_le (by linarith) le_rfl

@[simp] theorem blockSignal_neg_self {τ : ℝ} (hτ : 0 ≤ τ) : blockSignal τ (-τ) = 1 :=
  blockSignal_of_neg_le_of_le le_rfl (by linarith)

theorem blockSignal_of_lt_of_le_two_mul {τ t : ℝ} (h₁ : τ < t) (h₂ : t ≤ 2 * τ) :
    blockSignal τ t = -1 := by unfold blockSignal; split_ifs <;> linarith

theorem blockSignal_of_two_mul_lt {τ t : ℝ} (ht : 2 * τ < t) : blockSignal τ t = 0 := by
  unfold blockSignal; split_ifs <;> linarith

theorem abs_blockSignal_le_one (τ t : ℝ) : |blockSignal τ t| ≤ 1 := by
  unfold blockSignal; split_ifs <;> norm_num

/-- `blockSignal τ` is measurable and uniformly bounded by `1` on `ℝ`. -/
theorem isLocallyBoundedMeasurable_blockSignal (τ : ℝ) :
    IsLocallyBoundedMeasurable (blockSignal τ) := by
  refine isLocallyBoundedMeasurable_iff.mpr
    ⟨?_, fun _ _ ↦ ⟨1, fun t _ ↦ abs_blockSignal_le_one τ t⟩⟩
  unfold blockSignal
  exact Measurable.ite measurableSet_Iio measurable_const (Measurable.ite measurableSet_Iio
    measurable_const (Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)))

/-- Every shifted block signal `t ↦ blockSignal τ (t - c)` is locally bounded and measurable. -/
theorem isLocallyBoundedMeasurable_shifted_blockSignal (τ c : ℝ) :
    IsLocallyBoundedMeasurable (fun t ↦ blockSignal τ (t - c)) :=
  isLocallyBoundedMeasurable_iff.mpr
    ⟨(isLocallyBoundedMeasurable_blockSignal τ).measurable.comp (measurable_id.sub_const c),
      fun _ _ ↦ ⟨1, fun t _ ↦ abs_blockSignal_le_one τ (t - c)⟩⟩

/-- For `τ > 0`, `blockSignal τ` satisfies open-midpoint oddness on `[-2τ, 0]`. -/
theorem isOddOnInterval_blockSignal_left {τ : ℝ} (hτ : 0 < τ) :
    IsOddOnInterval (blockSignal τ) (-2 * τ) 0 :=
  isOddOnInterval_iff.mpr fun x hx ↦ by
    rw [blockSignal_of_neg_two_mul_le_of_lt_neg hx.1 (by linarith [hx.2]),
      blockSignal_of_neg_le_of_le (by linarith [hx.2]) (by linarith [hx.1])]

/-- For `τ > 0`, `blockSignal τ` satisfies open-midpoint oddness on `[0, 2τ]`. -/
theorem isOddOnInterval_blockSignal_right {τ : ℝ} (hτ : 0 < τ) :
    IsOddOnInterval (blockSignal τ) 0 (2 * τ) :=
  isOddOnInterval_iff.mpr fun x hx ↦ by
    rw [blockSignal_of_neg_le_of_le (by linarith [hx.1]) (by linarith [hx.2]),
      blockSignal_of_lt_of_le_two_mul (by linarith [hx.2]) (by linarith [hx.1])]
    norm_num

/-- For `τ > 0`, `t ↦ blockSignal τ (t - 2τ)` is open-midpoint odd on `[0, 2τ]`. -/
theorem isOddOnInterval_shifted_blockSignal_left {τ : ℝ} (hτ : 0 < τ) :
    IsOddOnInterval (fun t ↦ blockSignal τ (t - 2 * τ)) 0 (2 * τ) :=
  isOddOnInterval_iff.mpr fun t ht ↦ by
    have h := isOddOnInterval_iff.mp (isOddOnInterval_blockSignal_left hτ) (t - 2 * τ)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [show -2 * τ + 0 - (t - 2 * τ) = 0 + 2 * τ - t - 2 * τ by ring] at h

/-- For `τ > 0`, `t ↦ blockSignal τ (t - 2τ)` is open-midpoint odd on `[2τ, 4τ]`. -/
theorem isOddOnInterval_shifted_blockSignal_right {τ : ℝ} (hτ : 0 < τ) :
    IsOddOnInterval (fun t ↦ blockSignal τ (t - 2 * τ)) (2 * τ) (4 * τ) :=
  isOddOnInterval_iff.mpr fun t ht ↦ by
    have h := isOddOnInterval_iff.mp (isOddOnInterval_blockSignal_right hτ) (t - 2 * τ)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [show 0 + 2 * τ - (t - 2 * τ) = 2 * τ + 4 * τ - t - 2 * τ by ring] at h

/-- Counterexample at `t = -τ`: `blockSignal τ` fails `IsOddOnIntervalClosed` on `[-2τ, 0]`. -/
theorem not_isOddOnIntervalClosed_blockSignal_left {τ : ℝ} (hτ : 0 < τ) :
    ¬ IsOddOnIntervalClosed (blockSignal τ) (-2 * τ) 0 := fun hodd ↦ by
  have hmid := hodd.midpoint_eq_zero (by linarith)
  rw [show (-2 * τ + 0) / 2 = -τ by ring, blockSignal_neg_self hτ.le] at hmid
  exact one_ne_zero hmid

/-- Counterexample at `t = τ`: `blockSignal τ` fails `IsOddOnIntervalClosed` on `[0, 2τ]`. -/
theorem not_isOddOnIntervalClosed_blockSignal_right {τ : ℝ} (hτ : 0 < τ) :
    ¬ IsOddOnIntervalClosed (blockSignal τ) 0 (2 * τ) := fun hodd ↦ by
  have hmid := hodd.midpoint_eq_zero (by linarith)
  rw [show (0 + 2 * τ) / 2 = τ by ring, blockSignal_self hτ.le] at hmid
  exact one_ne_zero hmid

/-- Midpoint-zeroed block signal (`Q(±τ) = 0`) satisfying `IsOddOnIntervalClosed` verbatim. -/
noncomputable def blockSignalMidpointZero (τ t : ℝ) : ℝ :=
  if t = -τ ∨ t = τ then 0 else blockSignal τ t

theorem blockSignalMidpointZero_def (τ t : ℝ) :
    blockSignalMidpointZero τ t = if t = -τ ∨ t = τ then 0 else blockSignal τ t := by rfl

theorem blockSignalMidpointZero_of_ne {τ t : ℝ} (h₁ : t ≠ -τ) (h₂ : t ≠ τ) :
    blockSignalMidpointZero τ t = blockSignal τ t := by
  unfold blockSignalMidpointZero; split_ifs with h
  · exact False.elim (h.elim h₁ h₂)
  · rfl

@[simp] theorem blockSignalMidpointZero_zero {τ : ℝ} (hτ : 0 < τ) :
    blockSignalMidpointZero τ 0 = 1 := by
  rw [blockSignalMidpointZero_of_ne (by linarith) (by linarith), blockSignal_zero hτ.le]

theorem abs_blockSignalMidpointZero_le_one (τ t : ℝ) : |blockSignalMidpointZero τ t| ≤ 1 := by
  unfold blockSignalMidpointZero
  split_ifs
  · norm_num
  · exact abs_blockSignal_le_one τ t

/-- `blockSignalMidpointZero τ` is measurable and uniformly bounded by `1` on `ℝ`. -/
theorem isLocallyBoundedMeasurable_blockSignalMidpointZero (τ : ℝ) :
    IsLocallyBoundedMeasurable (blockSignalMidpointZero τ) := by
  refine isLocallyBoundedMeasurable_iff.mpr
    ⟨?_, fun _ _ ↦ ⟨1, fun t _ ↦ abs_blockSignalMidpointZero_le_one τ t⟩⟩
  unfold blockSignalMidpointZero
  exact Measurable.ite ((measurableSet_singleton (-τ)).union (measurableSet_singleton τ))
    measurable_const (isLocallyBoundedMeasurable_blockSignal τ).measurable

/-- Every shifted midpoint-zeroed block signal `t ↦ blockSignalMidpointZero τ (t - c)` is locally
bounded and measurable. -/
theorem isLocallyBoundedMeasurable_shifted_blockSignalMidpointZero (τ c : ℝ) :
    IsLocallyBoundedMeasurable (fun t ↦ blockSignalMidpointZero τ (t - c)) :=
  isLocallyBoundedMeasurable_iff.mpr
    ⟨(isLocallyBoundedMeasurable_blockSignalMidpointZero τ).measurable.comp
        (measurable_id.sub_const c),
      fun _ _ ↦ ⟨1, fun t _ ↦ abs_blockSignalMidpointZero_le_one τ (t - c)⟩⟩

/-- For `τ > 0`, `blockSignalMidpointZero τ` satisfies `IsOddOnIntervalClosed` on `[-2τ, 0]`. -/
theorem isOddOnIntervalClosed_blockSignalMidpointZero_left {τ : ℝ} (hτ : 0 < τ) :
    IsOddOnIntervalClosed (blockSignalMidpointZero τ) (-2 * τ) 0 :=
  isOddOnIntervalClosed_iff.mpr fun x hx ↦ by
    rw [show (-2 * τ + 0) / 2 = -τ by ring] at hx
    rcases eq_or_lt_of_le hx.2 with hx_eq | hlt
    · rw [hx_eq, show -2 * τ + 0 - -τ = -τ by ring]; simp [blockSignalMidpointZero]
    · rw [blockSignalMidpointZero_of_ne (by linarith) (by linarith),
        blockSignalMidpointZero_of_ne (by linarith [hx.1]) (by linarith [hx.1])]
      exact isOddOnInterval_iff.mp (isOddOnInterval_blockSignal_left hτ) x ⟨hx.1, by linarith⟩

/-- For `τ > 0`, `blockSignalMidpointZero τ` satisfies `IsOddOnIntervalClosed` on `[0, 2τ]`. -/
theorem isOddOnIntervalClosed_blockSignalMidpointZero_right {τ : ℝ} (hτ : 0 < τ) :
    IsOddOnIntervalClosed (blockSignalMidpointZero τ) 0 (2 * τ) :=
  isOddOnIntervalClosed_iff.mpr fun x hx ↦ by
    rw [show (0 + 2 * τ) / 2 = τ by ring] at hx
    rcases eq_or_lt_of_le hx.2 with hx_eq | hlt
    · rw [hx_eq, show 0 + 2 * τ - τ = τ by ring]; simp [blockSignalMidpointZero]
    · rw [blockSignalMidpointZero_of_ne (by linarith [hx.1]) (by linarith),
        blockSignalMidpointZero_of_ne (by linarith [hx.1]) (by linarith [hx.1])]
      exact isOddOnInterval_iff.mp (isOddOnInterval_blockSignal_right hτ) x ⟨hx.1, by linarith⟩

/-- For `τ > 0`, `t ↦ blockSignalMidpointZero τ (t - 2τ)` satisfies `IsOddOnIntervalClosed` on
`[0, 2τ]`. -/
theorem isOddOnIntervalClosed_shifted_blockSignalMidpointZero_left {τ : ℝ} (hτ : 0 < τ) :
    IsOddOnIntervalClosed (fun t ↦ blockSignalMidpointZero τ (t - 2 * τ)) 0 (2 * τ) :=
  isOddOnIntervalClosed_iff.mpr fun t ht ↦ by
    have h := isOddOnIntervalClosed_iff.mp
      (isOddOnIntervalClosed_blockSignalMidpointZero_left hτ) (t - 2 * τ)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [show -2 * τ + 0 - (t - 2 * τ) = 0 + 2 * τ - t - 2 * τ by ring] at h

/-- For `τ > 0`, `t ↦ blockSignalMidpointZero τ (t - 2τ)` satisfies `IsOddOnIntervalClosed` on
`[2τ, 4τ]`. -/
theorem isOddOnIntervalClosed_shifted_blockSignalMidpointZero_right {τ : ℝ} (hτ : 0 < τ) :
    IsOddOnIntervalClosed (fun t ↦ blockSignalMidpointZero τ (t - 2 * τ)) (2 * τ) (4 * τ) :=
  isOddOnIntervalClosed_iff.mpr fun t ht ↦ by
    have h := isOddOnIntervalClosed_iff.mp
      (isOddOnIntervalClosed_blockSignalMidpointZero_right hτ) (t - 2 * τ)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [show 0 + 2 * τ - (t - 2 * τ) = 2 * τ + 4 * τ - t - 2 * τ by ring] at h

/-! ### Section IV-B & Appendix A: Lemma 1 (Even Fluxes and Odd Voltages) -/

private theorem isEvenOnInterval_primitive_of_isOddOnInterval {g : ℝ → ℝ}
    (hg : IsLocallyBoundedMeasurable g) {a b : ℝ} (hodd : IsOddOnInterval g a b) :
    IsEvenOnInterval (fun t ↦ ∫ r in (0 : ℝ)..t, g r) a b :=
  isEvenOnInterval_iff.mpr fun t ht ↦ by
    set m := (a + b) / 2
    have hsplit_left := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 t) (hg.intervalIntegrable t m)
    have hsplit_right := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 m) (hg.intervalIntegrable m (a + b - t))
    have hcomp := intervalIntegral.integral_comp_sub_left g (a + b) (a := t) (b := m)
    rw [show a + b - m = m by dsimp [m]; ring] at hcomp
    have hrefl : (∫ r in t..m, g (a + b - r)) = -∫ r in t..m, g r := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton m)] with r hr hrmem
      rw [uIoc_of_le ht.2] at hrmem
      linarith [isOddOnInterval_iff.mp hodd r
        ⟨le_trans ht.1 hrmem.1.le, lt_of_le_of_ne hrmem.2 hr⟩]
    linarith [hsplit_left, hsplit_right, hcomp, hrefl]

private theorem applyActivation_crossbarRowCurrent_eq_neg {n_out n_in : ℕ} {σ W : ℝ → ℝ}
    (hσ : Function.Odd σ) (φ₀ S_const : Matrix (Fin n_out) (Fin n_in) ℝ)
    {P_prev : ℝ → Fin n_in → ℝ} {t s : ℝ}
    (hflux : crossbarFluxTrajectory φ₀ (fun _ ↦ S_const) P_prev t =
      crossbarFluxTrajectory φ₀ (fun _ ↦ S_const) P_prev s) (hP : P_prev t = -P_prev s) :
    applyActivation σ (crossbarRowCurrent W φ₀ (fun _ ↦ S_const) P_prev t) =
      -applyActivation σ (crossbarRowCurrent W φ₀ (fun _ ↦ S_const) P_prev s) := by
  ext k; simp only [applyActivation_apply, Pi.neg_apply]
  have hJ : crossbarRowCurrent W φ₀ (fun _ ↦ S_const) P_prev t k =
      -crossbarRowCurrent W φ₀ (fun _ ↦ S_const) P_prev s k := by
    rw [crossbarRowCurrent_apply, crossbarRowCurrent_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [congrArg (fun M ↦ M k j) hflux, congrFun hP j, Pi.neg_apply]; ring
  rw [hJ, hσ]

/-- Single-crossbar reflection symmetry (open-midpoint form of Lemma 1). -/
theorem crossbar_even_flux_and_odd_voltage_of_isOddOnInterval {n_out n_in : ℕ} {σ W : ℝ → ℝ}
    (hσ : Function.Odd σ) (φ₀ S_const : Matrix (Fin n_out) (Fin n_in) ℝ)
    {P_prev : ℝ → Fin n_in → ℝ} (hP : ∀ b, IsLocallyBoundedMeasurable (fun t ↦ P_prev t b))
    {T : ℝ} (hT : 0 < T) (hOdd₁ : IsOddOnInterval P_prev 0 (T / 2))
    (hOdd₂ : IsOddOnInterval P_prev (T / 2) T) :
    let S_fn : ℝ → Matrix (Fin n_out) (Fin n_in) ℝ := fun _ ↦ S_const
    (IsEvenOnInterval (crossbarFluxTrajectory φ₀ S_fn P_prev) 0 (T / 2) ∧
      IsEvenOnInterval (crossbarFluxTrajectory φ₀ S_fn P_prev) (T / 2) T) ∧
    (crossbarFluxTrajectory φ₀ S_fn P_prev (T / 2) = φ₀ ∧
      crossbarFluxTrajectory φ₀ S_fn P_prev T = φ₀) ∧
    (IsOddOnInterval (fun t ↦ applyActivation σ (crossbarRowCurrent W φ₀ S_fn P_prev t)) 0 (T / 2) ∧
      IsOddOnInterval (fun t ↦ applyActivation σ (crossbarRowCurrent W φ₀ S_fn P_prev t))
        (T / 2) T) := by
  intro S_fn
  have hEven_on : ∀ {a b : ℝ}, IsOddOnInterval P_prev a b →
      IsEvenOnInterval (crossbarFluxTrajectory φ₀ S_fn P_prev) a b := fun hOdd ↦
    isEvenOnInterval_iff.mpr fun t ht ↦ by
      ext k j
      have hg := (isLocallyBoundedMeasurable_const (S_const k j)).mul (hP j)
      have hg_odd : IsOddOnInterval (fun r ↦ S_const k j * P_prev r j) _ _ :=
        isOddOnInterval_iff.mpr fun r hr ↦ by
          rw [congrFun (isOddOnInterval_iff.mp hOdd r hr) j, Pi.neg_apply]; ring
      simpa [S_fn, crossbarFluxTrajectory_apply] using congrArg (φ₀ k j + ·)
        (isEvenOnInterval_iff.mp (isEvenOnInterval_primitive_of_isOddOnInterval hg hg_odd) t ht)
  have hEven₁ := hEven_on hOdd₁; have hEven₂ := hEven_on hOdd₂
  have hHalf : crossbarFluxTrajectory φ₀ S_fn P_prev (T / 2) = φ₀ := by
    rw [← hEven₁.left_eq_right (by linarith), crossbarFluxTrajectory_zero]
  have hFull : crossbarFluxTrajectory φ₀ S_fn P_prev T = φ₀ := by
    rw [← hEven₂.left_eq_right (by linarith), hHalf]
  exact ⟨⟨hEven₁, hEven₂⟩, ⟨hHalf, hFull⟩,
    ⟨isOddOnInterval_iff.mpr fun t ht ↦ applyActivation_crossbarRowCurrent_eq_neg hσ φ₀ S_const
        (isEvenOnInterval_iff.mp hEven₁ t ⟨ht.1, ht.2.le⟩) (isOddOnInterval_iff.mp hOdd₁ t ht),
     isOddOnInterval_iff.mpr fun t ht ↦ applyActivation_crossbarRowCurrent_eq_neg hσ φ₀ S_const
        (isEvenOnInterval_iff.mp hEven₂ t ⟨ht.1, ht.2.le⟩) (isOddOnInterval_iff.mp hOdd₂ t ht)⟩⟩

/-- Single-crossbar reflection symmetry (closed-midpoint form of Lemma 1). -/
theorem crossbar_even_flux_and_odd_voltage_of_isOddOnIntervalClosed {n_out n_in : ℕ} {σ W : ℝ → ℝ}
    (hσ : Function.Odd σ) (φ₀ S_const : Matrix (Fin n_out) (Fin n_in) ℝ)
    {P_prev : ℝ → Fin n_in → ℝ} (hP : ∀ b, IsLocallyBoundedMeasurable (fun t ↦ P_prev t b))
    {T : ℝ} (hT : 0 < T) (hOdd₁ : IsOddOnIntervalClosed P_prev 0 (T / 2))
    (hOdd₂ : IsOddOnIntervalClosed P_prev (T / 2) T) :
    let S_fn : ℝ → Matrix (Fin n_out) (Fin n_in) ℝ := fun _ ↦ S_const
    (IsEvenOnInterval (crossbarFluxTrajectory φ₀ S_fn P_prev) 0 (T / 2) ∧
      IsEvenOnInterval (crossbarFluxTrajectory φ₀ S_fn P_prev) (T / 2) T) ∧
    (crossbarFluxTrajectory φ₀ S_fn P_prev (T / 2) = φ₀ ∧
      crossbarFluxTrajectory φ₀ S_fn P_prev T = φ₀) ∧
    (IsOddOnIntervalClosed (fun t ↦ applyActivation σ (crossbarRowCurrent W φ₀ S_fn P_prev t))
        0 (T / 2) ∧
      IsOddOnIntervalClosed (fun t ↦ applyActivation σ (crossbarRowCurrent W φ₀ S_fn P_prev t))
        (T / 2) T) := by
  intro S_fn
  obtain ⟨⟨hEven₁, hEven₂⟩, hRest, _⟩ :=
    crossbar_even_flux_and_odd_voltage_of_isOddOnInterval (W := W) hσ φ₀ S_const hP hT
      hOdd₁.isOddOnInterval hOdd₂.isOddOnInterval
  exact ⟨⟨hEven₁, hEven₂⟩, hRest,
    ⟨isOddOnIntervalClosed_iff.mpr fun t ht ↦ applyActivation_crossbarRowCurrent_eq_neg hσ φ₀
        S_const (isEvenOnInterval_iff.mp hEven₁ t ht) (isOddOnIntervalClosed_iff.mp hOdd₁ t ht),
     isOddOnIntervalClosed_iff.mpr fun t ht ↦ applyActivation_crossbarRowCurrent_eq_neg hσ φ₀
        S_const (isEvenOnInterval_iff.mp hEven₂ t ht) (isOddOnIntervalClosed_iff.mp hOdd₂ t ht)⟩⟩

private theorem isEvenOnInterval_congr_on {α : Type*} {f g : ℝ → α} {a b : ℝ}
    (hfg : ∀ t ∈ Icc a b, f t = g t) (hg : IsEvenOnInterval g a b) : IsEvenOnInterval f a b :=
  isEvenOnInterval_iff.mpr fun t ht ↦ by
    rw [hfg t ⟨ht.1, by linarith [ht.1, ht.2]⟩,
      hfg _ ⟨by linarith [ht.1, ht.2], by linarith [ht.1]⟩]
    exact isEvenOnInterval_iff.mp hg t ht

private theorem isOddOnInterval_congr_on {α : Type*} [Neg α] {f g : ℝ → α} {a b : ℝ}
    (hfg : ∀ t ∈ Icc a b, f t = g t) (hg : IsOddOnInterval g a b) : IsOddOnInterval f a b :=
  isOddOnInterval_iff.mpr fun t ht ↦ by
    rw [hfg t ⟨ht.1, by linarith [ht.1, ht.2]⟩,
      hfg _ ⟨by linarith [ht.1, ht.2], by linarith [ht.1]⟩]
    exact isOddOnInterval_iff.mp hg t ht

private theorem isOddOnIntervalClosed_congr_on {α : Type*} [Neg α] {f g : ℝ → α} {a b : ℝ}
    (hfg : ∀ t ∈ Icc a b, f t = g t) (hg : IsOddOnIntervalClosed g a b) :
    IsOddOnIntervalClosed f a b :=
  isOddOnIntervalClosed_iff.mpr fun t ht ↦ by
    rw [hfg t ⟨ht.1, by linarith [ht.1, ht.2]⟩,
      hfg _ ⟨by linarith [ht.1, ht.2], by linarith [ht.1]⟩]
    exact isOddOnIntervalClosed_iff.mp hg t ht

private theorem hardware_layer_eq_const_switch_on_Icc {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L)
    {S_const : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ} {T : ℝ}
    (hS : ∀ t ∈ Icc 0 T, S ℓ t = S_const) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let P_prev := hardwareVoltage σ W φ₀ S u ℓ.castSucc
    hardwareFlux σ W φ₀ S u ℓ t = crossbarFluxTrajectory (φ₀ ℓ) (fun _ ↦ S_const) P_prev t ∧
    hardwareVoltage σ W φ₀ S u ℓ.succ t =
      applyActivation σ (crossbarRowCurrent W (φ₀ ℓ) (fun _ ↦ S_const) P_prev t) := by
  intro P_prev
  have hfl : hardwareFlux σ W φ₀ S u ℓ t =
      crossbarFluxTrajectory (φ₀ ℓ) (fun _ ↦ S_const) P_prev t := by
    ext a b; simp only [hardwareFlux_apply, crossbarFluxTrajectory_apply]; congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht.1] at hr; rw [hS r ⟨hr.1, le_trans hr.2 ht.2⟩]
  exact ⟨hfl, by rw [hardwareVoltage_succ, hardwareCurrent_def, crossbarRowCurrent_def,
    crossbarRowCurrent_def, ← hardwareFlux_def, hfl, hS t ht]⟩

/-- **Lemma 1** (`\label{lemma: odd voltage}`, open-midpoint form) for layer `ℓ` of the hardware
ANN on `[0, T]` (`T > 0`) with constant switch matrix `S ℓ t = S_const` on `[0, T]`. -/
theorem lemma_odd_voltage_openMidpoint {L : ℕ} {n : Fin (L + 1) → ℕ} {σ W : ℝ → ℝ}
    (hσ : Function.Odd σ) (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    {S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    {u : ℝ → Fin (n 0) → ℝ} (ℓ : Fin L)
    {S_const : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ} {T : ℝ} (hT : 0 < T)
    (hS : ∀ t ∈ Icc 0 T, S ℓ t = S_const)
    (hP : ∀ b, IsLocallyBoundedMeasurable (fun t ↦ hardwareVoltage σ W φ₀ S u ℓ.castSucc t b))
    (hOdd₁ : IsOddOnInterval (hardwareVoltage σ W φ₀ S u ℓ.castSucc) 0 (T / 2))
    (hOdd₂ : IsOddOnInterval (hardwareVoltage σ W φ₀ S u ℓ.castSucc) (T / 2) T) :
    (IsEvenOnInterval (hardwareFlux σ W φ₀ S u ℓ) 0 (T / 2) ∧
      IsEvenOnInterval (hardwareFlux σ W φ₀ S u ℓ) (T / 2) T) ∧
    (hardwareFlux σ W φ₀ S u ℓ (T / 2) = φ₀ ℓ ∧ hardwareFlux σ W φ₀ S u ℓ T = φ₀ ℓ) ∧
    (IsOddOnInterval (hardwareVoltage σ W φ₀ S u ℓ.succ) 0 (T / 2) ∧
      IsOddOnInterval (hardwareVoltage σ W φ₀ S u ℓ.succ) (T / 2) T) := by
  obtain ⟨⟨hE₁, hE₂⟩, ⟨hHalf, hFull⟩, ⟨hV₁, hV₂⟩⟩ :=
    crossbar_even_flux_and_odd_voltage_of_isOddOnInterval (W := W) hσ (φ₀ ℓ) S_const hP hT
      hOdd₁ hOdd₂
  have hag := fun {t : ℝ} (ht : t ∈ Icc 0 T) ↦
    hardware_layer_eq_const_switch_on_Icc σ W φ₀ S u ℓ hS ht
  exact ⟨⟨isEvenOnInterval_congr_on (fun t ht ↦ (hag ⟨ht.1, by linarith [ht.2]⟩).1) hE₁,
          isEvenOnInterval_congr_on (fun t ht ↦ (hag ⟨by linarith [ht.1], ht.2⟩).1) hE₂⟩,
    ⟨(hag ⟨by linarith, by linarith⟩).1.trans hHalf, (hag ⟨hT.le, le_rfl⟩).1.trans hFull⟩,
    ⟨isOddOnInterval_congr_on (fun t ht ↦ (hag ⟨ht.1, by linarith [ht.2]⟩).2) hV₁,
     isOddOnInterval_congr_on (fun t ht ↦ (hag ⟨by linarith [ht.1], ht.2⟩).2) hV₂⟩⟩

/-- **Lemma 1** (`\label{lemma: odd voltage}`, closed-midpoint form) for layer `ℓ` of the hardware
ANN on `[0, T]` (`T > 0`) using `IsOddOnIntervalClosed`. -/
theorem lemma_odd_voltage {L : ℕ} {n : Fin (L + 1) → ℕ} {σ W : ℝ → ℝ}
    (hσ : Function.Odd σ) (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    {S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    {u : ℝ → Fin (n 0) → ℝ} (ℓ : Fin L)
    {S_const : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ} {T : ℝ} (hT : 0 < T)
    (hS : ∀ t ∈ Icc 0 T, S ℓ t = S_const)
    (hP : ∀ b, IsLocallyBoundedMeasurable (fun t ↦ hardwareVoltage σ W φ₀ S u ℓ.castSucc t b))
    (hOdd₁ : IsOddOnIntervalClosed (hardwareVoltage σ W φ₀ S u ℓ.castSucc) 0 (T / 2))
    (hOdd₂ : IsOddOnIntervalClosed (hardwareVoltage σ W φ₀ S u ℓ.castSucc) (T / 2) T) :
    (IsEvenOnInterval (hardwareFlux σ W φ₀ S u ℓ) 0 (T / 2) ∧
      IsEvenOnInterval (hardwareFlux σ W φ₀ S u ℓ) (T / 2) T) ∧
    (hardwareFlux σ W φ₀ S u ℓ (T / 2) = φ₀ ℓ ∧ hardwareFlux σ W φ₀ S u ℓ T = φ₀ ℓ) ∧
    (IsOddOnIntervalClosed (hardwareVoltage σ W φ₀ S u ℓ.succ) 0 (T / 2) ∧
      IsOddOnIntervalClosed (hardwareVoltage σ W φ₀ S u ℓ.succ) (T / 2) T) := by
  obtain ⟨hEven, hRest, _⟩ :=
    lemma_odd_voltage_openMidpoint hσ φ₀ ℓ hT hS hP hOdd₁.isOddOnInterval hOdd₂.isOddOnInterval
  obtain ⟨_, _, ⟨hV₁, hV₂⟩⟩ :=
    crossbar_even_flux_and_odd_voltage_of_isOddOnIntervalClosed (W := W) hσ (φ₀ ℓ) S_const hP hT
      hOdd₁ hOdd₂
  have hag := fun {t : ℝ} (ht : t ∈ Icc 0 T) ↦
    hardware_layer_eq_const_switch_on_Icc σ W φ₀ S u ℓ hS ht
  exact ⟨hEven, hRest,
    ⟨isOddOnIntervalClosed_congr_on (fun t ht ↦ (hag ⟨ht.1, by linarith [ht.2]⟩).2) hV₁,
     isOddOnIntervalClosed_congr_on (fun t ht ↦ (hag ⟨by linarith [ht.1], ht.2⟩).2) hV₂⟩⟩

/-! ### Section IV-C: Encoding, Decoding, and Theorem 1 (Inference Problem Solution) -/

/-- Inference encoding map `Λ_enc(u_hat)(t) = u_hat · Q(t - 2τ)` (`= u_hat · Q(t - T / 2)` for
horizon `T = 4τ`). -/
noncomputable def inferenceEncode (τ : ℝ) {m : ℕ} (u_hat : Fin m → ℝ) (t : ℝ) : Fin m → ℝ :=
  fun j ↦ u_hat j * blockSignal τ (t - 2 * τ)

theorem inferenceEncode_def (τ : ℝ) {m : ℕ} (u_hat : Fin m → ℝ) (t : ℝ) :
    inferenceEncode τ u_hat t = fun j ↦ u_hat j * blockSignal τ (t - 2 * τ) := by rfl

theorem inferenceEncode_eq_half_horizon (τ : ℝ) {m : ℕ} (u_hat : Fin m → ℝ) (t : ℝ) :
    inferenceEncode τ u_hat t = fun j ↦ u_hat j * blockSignal τ (t - (4 * τ) / 2) := by
  ext j; rw [inferenceEncode_def, show t - 2 * τ = t - (4 * τ) / 2 by ring]

@[simp] theorem inferenceEncode_apply (τ : ℝ) {m : ℕ} (u_hat : Fin m → ℝ) (t : ℝ) (j : Fin m) :
    inferenceEncode τ u_hat t j = u_hat j * blockSignal τ (t - 2 * τ) := by rfl

@[simp] theorem inferenceEncode_midpoint {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} (u_hat : Fin m → ℝ) :
    inferenceEncode τ u_hat (2 * τ) = u_hat := by ext j; simp [hτ]

theorem isLocallyBoundedMeasurable_inferenceEncode (τ : ℝ) {m : ℕ}
    (u_hat : Fin m → ℝ) (j : Fin m) :
    IsLocallyBoundedMeasurable (fun t ↦ inferenceEncode τ u_hat t j) :=
  (isLocallyBoundedMeasurable_const (u_hat j)).mul
    (isLocallyBoundedMeasurable_shifted_blockSignal τ (2 * τ))

theorem isOddOnInterval_inferenceEncode_left {τ : ℝ} (hτ : 0 < τ) {m : ℕ} (u_hat : Fin m → ℝ) :
    IsOddOnInterval (inferenceEncode τ u_hat) 0 (2 * τ) :=
  isOddOnInterval_iff.mpr fun t ht ↦ by
    ext j; simp only [inferenceEncode_apply, Pi.neg_apply]
    rw [isOddOnInterval_iff.mp (isOddOnInterval_shifted_blockSignal_left hτ) t ht]; ring

theorem isOddOnInterval_inferenceEncode_right {τ : ℝ} (hτ : 0 < τ) {m : ℕ} (u_hat : Fin m → ℝ) :
    IsOddOnInterval (inferenceEncode τ u_hat) (2 * τ) (4 * τ) :=
  isOddOnInterval_iff.mpr fun t ht ↦ by
    ext j; simp only [inferenceEncode_apply, Pi.neg_apply]
    rw [isOddOnInterval_iff.mp (isOddOnInterval_shifted_blockSignal_right hτ) t ht]; ring

/-- Midpoint-zeroed inference encoding map `Λ_enc^0(u_hat)(t) = u_hat · Q_0(t - 2τ)` (`Q_0(±τ) = 0`)
satisfying `IsOddOnIntervalClosed` on `[0, 2τ]` and `[2τ, 4τ]` while preserving value `u_hat` at
`t = 2τ`. -/
noncomputable def inferenceEncodeMidpointZero (τ : ℝ) {m : ℕ} (u_hat : Fin m → ℝ) (t : ℝ) :
    Fin m → ℝ :=
  fun j ↦ u_hat j * blockSignalMidpointZero τ (t - 2 * τ)

theorem inferenceEncodeMidpointZero_def (τ : ℝ) {m : ℕ} (u_hat : Fin m → ℝ) (t : ℝ) :
    inferenceEncodeMidpointZero τ u_hat t =
      fun j ↦ u_hat j * blockSignalMidpointZero τ (t - 2 * τ) := by rfl

theorem inferenceEncodeMidpointZero_eq_half_horizon (τ : ℝ) {m : ℕ} (u_hat : Fin m → ℝ) (t : ℝ) :
    inferenceEncodeMidpointZero τ u_hat t =
      fun j ↦ u_hat j * blockSignalMidpointZero τ (t - (4 * τ) / 2) := by
  ext j; rw [inferenceEncodeMidpointZero_def, show t - 2 * τ = t - (4 * τ) / 2 by ring]

@[simp] theorem inferenceEncodeMidpointZero_apply (τ : ℝ) {m : ℕ} (u_hat : Fin m → ℝ)
    (t : ℝ) (j : Fin m) :
    inferenceEncodeMidpointZero τ u_hat t j = u_hat j * blockSignalMidpointZero τ (t - 2 * τ) := by
  rfl

@[simp] theorem inferenceEncodeMidpointZero_midpoint {τ : ℝ} (hτ : 0 < τ) {m : ℕ}
    (u_hat : Fin m → ℝ) :
    inferenceEncodeMidpointZero τ u_hat (2 * τ) = u_hat := by ext j; simp [hτ]

theorem isLocallyBoundedMeasurable_inferenceEncodeMidpointZero (τ : ℝ) {m : ℕ}
    (u_hat : Fin m → ℝ) (j : Fin m) :
    IsLocallyBoundedMeasurable (fun t ↦ inferenceEncodeMidpointZero τ u_hat t j) :=
  (isLocallyBoundedMeasurable_const (u_hat j)).mul
    (isLocallyBoundedMeasurable_shifted_blockSignalMidpointZero τ (2 * τ))

theorem isOddOnIntervalClosed_inferenceEncodeMidpointZero_left {τ : ℝ} (hτ : 0 < τ) {m : ℕ}
    (u_hat : Fin m → ℝ) :
    IsOddOnIntervalClosed (inferenceEncodeMidpointZero τ u_hat) 0 (2 * τ) :=
  isOddOnIntervalClosed_iff.mpr fun t ht ↦ by
    ext j; simp only [inferenceEncodeMidpointZero_apply, Pi.neg_apply]
    rw [isOddOnIntervalClosed_iff.mp
      (isOddOnIntervalClosed_shifted_blockSignalMidpointZero_left hτ) t ht]; ring

theorem isOddOnIntervalClosed_inferenceEncodeMidpointZero_right {τ : ℝ} (hτ : 0 < τ) {m : ℕ}
    (u_hat : Fin m → ℝ) :
    IsOddOnIntervalClosed (inferenceEncodeMidpointZero τ u_hat) (2 * τ) (4 * τ) :=
  isOddOnIntervalClosed_iff.mpr fun t ht ↦ by
    ext j; simp only [inferenceEncodeMidpointZero_apply, Pi.neg_apply]
    rw [isOddOnIntervalClosed_iff.mp
      (isOddOnIntervalClosed_shifted_blockSignalMidpointZero_right hτ) t ht]; ring

/-- Inference decoding map `Λ_dec(y) = y(T / 2)` sampling the hardware output at `T / 2`. -/
noncomputable def inferenceDecode (T : ℝ) {m : ℕ} (y : ℝ → Fin m → ℝ) : Fin m → ℝ :=
  y (T / 2)

theorem inferenceDecode_def (T : ℝ) {m : ℕ} (y : ℝ → Fin m → ℝ) :
    inferenceDecode T y = y (T / 2) := by rfl

@[simp] theorem inferenceDecode_apply (T : ℝ) {m : ℕ} (y : ℝ → Fin m → ℝ) (i : Fin m) :
    inferenceDecode T y i = y (T / 2) i := by rfl

/-- General form of **Theorem 1** requiring only continuity and
oddness of `σ` together with continuity of `W`. -/
theorem theorem_inference_of_odd_continuous {L : ℕ} {n : Fin (L + 1) → ℕ}
    {σ W : ℝ → ℝ} (hσ_cont : Continuous σ) (hσ_odd : Function.Odd σ) (hW : Continuous W)
    (M_hat : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) {τ : ℝ} (hτ : 0 < τ) :
    SolvesInferenceProblem σ W M_hat (4 * τ) (inferenceEncode τ) (inferenceDecode (4 * τ)) := by
  have hT : 0 < 4 * τ := by linarith
  have hHalf_eq : (4 * τ) / 2 = 2 * τ := by ring
  rw [solvesInferenceProblem_def]
  refine ⟨hT, ?_, fun u_hat φ₀ hM ↦ ?_⟩
  · intro y₁ y₂ hy
    simp only [inferenceDecode_def]
    exact hy ((4 * τ) / 2) ⟨by linarith, by linarith⟩
  let S := allClosedSwitches (n := n); let u := inferenceEncode τ u_hat
  have hS_const : ∀ (ℓ : Fin L) (t : ℝ), S ℓ t = S ℓ 0 := fun ℓ t ↦ by ext a b; simp [S]
  have hS_meas : ∀ ℓ a b, IsLocallyBoundedMeasurable (fun t ↦ S ℓ t a b) :=
    fun _ _ _ ↦ by simpa [S, allClosedSwitches_apply] using isLocallyBoundedMeasurable_const 1
  have hV_meas := isLocallyBoundedMeasurable_hardwareVoltage hσ_cont hW φ₀ (S := S) (u := u)
    hS_meas (isLocallyBoundedMeasurable_inferenceEncode τ u_hat)
  have hOdd_all : ∀ κ : Fin (L + 1),
      IsOddOnInterval (hardwareVoltage σ W φ₀ S u κ) 0 ((4 * τ) / 2) ∧
      IsOddOnInterval (hardwareVoltage σ W φ₀ S u κ) ((4 * τ) / 2) (4 * τ) :=
    Fin.induction (by rw [hardwareVoltage_zero, hHalf_eq]
                      exact ⟨isOddOnInterval_inferenceEncode_left hτ u_hat,
                        isOddOnInterval_inferenceEncode_right hτ u_hat⟩)
      (fun ℓ ih ↦ (lemma_odd_voltage_openMidpoint hσ_odd φ₀ (S := S) (u := u) ℓ hT
        (fun t _ ↦ hS_const ℓ t) (hV_meas ℓ.castSucc) ih.1 ih.2).2.2)
  have hFlux_rest : ∀ ℓ : Fin L,
      hardwareFlux σ W φ₀ S u ℓ ((4 * τ) / 2) = φ₀ ℓ ∧
      hardwareFlux σ W φ₀ S u ℓ (4 * τ) = φ₀ ℓ := fun ℓ ↦
    (lemma_odd_voltage_openMidpoint hσ_odd φ₀ (S := S) (u := u) ℓ hT
      (fun t _ ↦ hS_const ℓ t) (hV_meas ℓ.castSucc)
      (hOdd_all ℓ.castSucc).1 (hOdd_all ℓ.castSucc).2).2.1
  have hAct : ∀ κ : Fin (L + 1),
      hardwareVoltage σ W φ₀ S u κ ((4 * τ) / 2) = annActivity σ M_hat u_hat κ :=
    Fin.induction (by rw [hardwareVoltage_zero, annActivity_zero, hHalf_eq]
                      exact inferenceEncode_midpoint hτ.le u_hat)
      (fun ℓ ih ↦ by
        rw [hardwareVoltage_succ, annActivity_succ, hardwareCurrent_def, crossbarRowCurrent_def,
          ← hardwareFlux_def, (hFlux_rest ℓ).1, hM ℓ, ih]
        have hhad : M_hat ℓ ⊙ S ℓ ((4 * τ) / 2) = M_hat ℓ := by ext a b; simp [S]
        rw [hhad])
  refine ⟨fun j ↦
      (isLocallyBoundedMeasurable_inferenceEncode τ u_hat j).intervalIntegrable 0 (4 * τ),
    fun ℓ a b ↦ ((hS_meas ℓ a b).mul (hV_meas ℓ.castSucc b)).intervalIntegrable 0 (4 * τ),
    by rw [inferenceDecode_def, hardwareOutput_def, annEval_def]; exact hAct (Fin.last L),
    fun ℓ ↦ (hFlux_rest ℓ).2⟩

/-- **Theorem 1**: under `IsActivationFunction σ η`, `Continuous W`,
and `τ > 0`, `(inferenceEncode τ, inferenceDecode (4 * τ))` solves `SolvesInferenceProblem`. -/
theorem theorem_inference {L : ℕ} {n : Fin (L + 1) → ℕ}
    {σ W : ℝ → ℝ} {η : ℝ} (hσ : IsActivationFunction σ η) (hW : Continuous W)
    (M_hat : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) {τ : ℝ} (hτ : 0 < τ) :
    SolvesInferenceProblem σ W M_hat (4 * τ) (inferenceEncode τ) (inferenceDecode (4 * τ)) :=
  theorem_inference_of_odd_continuous hσ.continuous hσ.odd hW M_hat hτ

/-- Closed-midpoint companion to **Theorem 1**: under
`IsActivationFunction σ η`, `Continuous W`, and `τ > 0`, the midpoint-zeroed encoding
`inferenceEncodeMidpointZero τ` solves `SolvesInferenceProblem` via `lemma_odd_voltage`. -/
theorem theorem_inference_midpointZero {L : ℕ} {n : Fin (L + 1) → ℕ}
    {σ W : ℝ → ℝ} {η : ℝ} (hσ : IsActivationFunction σ η) (hW : Continuous W)
    (M_hat : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) {τ : ℝ} (hτ : 0 < τ) :
    SolvesInferenceProblem σ W M_hat (4 * τ) (inferenceEncodeMidpointZero τ)
      (inferenceDecode (4 * τ)) := by
  have hT : 0 < 4 * τ := by linarith
  have hHalf_eq : (4 * τ) / 2 = 2 * τ := by ring
  rw [solvesInferenceProblem_def]
  refine ⟨hT, ?_, fun u_hat φ₀ hM ↦ ?_⟩
  · intro y₁ y₂ hy
    simp only [inferenceDecode_def]
    exact hy ((4 * τ) / 2) ⟨by linarith, by linarith⟩
  let S := allClosedSwitches (n := n); let u := inferenceEncodeMidpointZero τ u_hat
  have hS_const : ∀ (ℓ : Fin L) (t : ℝ), S ℓ t = S ℓ 0 := fun ℓ t ↦ by ext a b; simp [S]
  have hS_meas : ∀ ℓ a b, IsLocallyBoundedMeasurable (fun t ↦ S ℓ t a b) :=
    fun _ _ _ ↦ by simpa [S, allClosedSwitches_apply] using isLocallyBoundedMeasurable_const 1
  have hV_meas := isLocallyBoundedMeasurable_hardwareVoltage hσ.continuous hW φ₀ (S := S) (u := u)
    hS_meas (isLocallyBoundedMeasurable_inferenceEncodeMidpointZero τ u_hat)
  have hOdd_all : ∀ κ : Fin (L + 1),
      IsOddOnIntervalClosed (hardwareVoltage σ W φ₀ S u κ) 0 ((4 * τ) / 2) ∧
      IsOddOnIntervalClosed (hardwareVoltage σ W φ₀ S u κ) ((4 * τ) / 2) (4 * τ) :=
    Fin.induction (by rw [hardwareVoltage_zero, hHalf_eq]
                      exact ⟨isOddOnIntervalClosed_inferenceEncodeMidpointZero_left hτ u_hat,
                        isOddOnIntervalClosed_inferenceEncodeMidpointZero_right hτ u_hat⟩)
      (fun ℓ ih ↦ (lemma_odd_voltage hσ.odd φ₀ (S := S) (u := u) ℓ hT
        (fun t _ ↦ hS_const ℓ t) (hV_meas ℓ.castSucc) ih.1 ih.2).2.2)
  have hFlux_rest : ∀ ℓ : Fin L,
      hardwareFlux σ W φ₀ S u ℓ ((4 * τ) / 2) = φ₀ ℓ ∧
      hardwareFlux σ W φ₀ S u ℓ (4 * τ) = φ₀ ℓ := fun ℓ ↦
    (lemma_odd_voltage hσ.odd φ₀ (S := S) (u := u) ℓ hT
      (fun t _ ↦ hS_const ℓ t) (hV_meas ℓ.castSucc)
      (hOdd_all ℓ.castSucc).1 (hOdd_all ℓ.castSucc).2).2.1
  have hAct : ∀ κ : Fin (L + 1),
      hardwareVoltage σ W φ₀ S u κ ((4 * τ) / 2) = annActivity σ M_hat u_hat κ :=
    Fin.induction (by rw [hardwareVoltage_zero, annActivity_zero, hHalf_eq]
                      exact inferenceEncodeMidpointZero_midpoint hτ u_hat)
      (fun ℓ ih ↦ by
        rw [hardwareVoltage_succ, annActivity_succ, hardwareCurrent_def, crossbarRowCurrent_def,
          ← hardwareFlux_def, (hFlux_rest ℓ).1, hM ℓ, ih]
        have hhad : M_hat ℓ ⊙ S ℓ ((4 * τ) / 2) = M_hat ℓ := by ext a b; simp [S]
        rw [hhad])
  refine ⟨fun j ↦
      (isLocallyBoundedMeasurable_inferenceEncodeMidpointZero τ u_hat j).intervalIntegrable
        0 (4 * τ),
    fun ℓ a b ↦ ((hS_meas ℓ a b).mul (hV_meas ℓ.castSucc b)).intervalIntegrable 0 (4 * τ),
    by rw [inferenceDecode_def, hardwareOutput_def, annEval_def]; exact hAct (Fin.last L),
    fun ℓ ↦ (hFlux_rest ℓ).2⟩

end Papers.arxiv_2507_15324
