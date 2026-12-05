module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, Peter Richtárik,
   "Ringleader ASGD: The First Asynchronous SGD with Optimal Time Complexity under Data
   Heterogeneity", arXiv:2509.22860, https://arxiv.org/abs/2509.22860. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22860.FixedTimeSchedule

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameter-Free Malenia SGD Complexity Analysis

Formalizes the wall-clock complexity reduction for parameter-free Malenia SGD under the fixed
computation time model (`paper.tex`, Appendix E, `sec:malenia_param_free`), instantiating the
bound both for synchronous worker-reset batch counts `⌊τ_max / τ_i⌋₊` (giving harmonic mean
`≥ τ_max / (2 * τ_avg)`) and for the asynchronous `infHarmonicBatch` lower bound
`≥ τ_max / (3 * τ_avg)` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_22860.maleniaParamFreeTime`,
  `Papers.arxiv_2509_22860.maleniaParamFreeTime_def`,
  `Papers.arxiv_2509_22860.maleniaParamFreeTime_apply`.
- `Papers.arxiv_2509_22860.maleniaParamFreeTime_le_of_mul_le`,
  `Papers.arxiv_2509_22860.maleniaParamFreeTime_le`.
- `Papers.arxiv_2509_22860.maleniaSyncRoundBatch`,
  `Papers.arxiv_2509_22860.maleniaSyncRoundBatch_harmonicMean_ge`,
  `Papers.arxiv_2509_22860.maleniaParamFreeTime_sync_le`,
  `Papers.arxiv_2509_22860.maleniaParamFreeTime_infHarmonicBatch_le`.

## Source correspondence

- `paper.tex` (`arXiv:2509.22860`), Appendix E (`sec:malenia_param_free`), "Improved Malenia SGD".

## Formalization Notes

None directly in Appendix E; substituting Ringleader ASGD's asynchronous `infHarmonicBatch`
lower bound uses the sharp constant `1 / 3` (`B ≥ τ_max / (3 * τ_avg)`) rather than `1 / 2` from
Lemma `lemma:time_for_n_iter`, whereas synchronous per-round worker resets satisfy
`harmonicMean (maleniaSyncRoundBatch hn τ) ≥ τ_max / (2 * τ_avg)`. See
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_22860

/-! ### Parameter-Free Malenia SGD Wall-Clock Complexity (Appendix E) -/

section MaleniaParamFree

/-- Wall-clock time bound `τ_max * (12 * Δ * L_f / ε * (1 + σ^2 / (ε * n * B)))` of
parameter-free Malenia SGD under fixed computation times `τ` and harmonic-batch lower bound `B`.
-/
def maleniaParamFreeTime {n : ℕ} (hn : 0 < n) (τ : Fin n → ℝ)
    (Δ Lf ε σ B : ℝ) : ℝ :=
  maxComputeTime hn τ * (12 * Δ * Lf / ε * (1 + σ ^ 2 / (ε * (n : ℝ) * B)))

theorem maleniaParamFreeTime_def {n : ℕ} (hn : 0 < n) (τ : Fin n → ℝ) :
    maleniaParamFreeTime hn τ =
      fun Δ Lf ε σ B ↦
        maxComputeTime hn τ * (12 * Δ * Lf / ε * (1 + σ ^ 2 / (ε * (n : ℝ) * B))) := by
  rfl

@[simp]
theorem maleniaParamFreeTime_apply {n : ℕ} (hn : 0 < n) (τ : Fin n → ℝ)
    (Δ Lf ε σ B : ℝ) :
    maleniaParamFreeTime hn τ Δ Lf ε σ B =
      maxComputeTime hn τ * (12 * Δ * Lf / ε * (1 + σ ^ 2 / (ε * (n : ℝ) * B))) := by
  rfl

/-- General constant-factor wall-clock complexity bound for parameter-free Malenia SGD:
any harmonic-batch lower bound `B ≥ α * (τ_max / τ_avg)` with `α > 0` yields the optimal
`τ_max + α⁻¹ * τ_avg * σ^2 / (n * ε)` scaling. -/
theorem maleniaParamFreeTime_le_of_mul_le {n : ℕ} (hn : 0 < n) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) {Δ Lf ε σ α B : ℝ}
    (hΔ : 0 ≤ Δ) (hLf : 0 ≤ Lf) (hε : 0 < ε) (hα : 0 < α)
    (hB : α * (maxComputeTime hn τ / avgComputeTime τ) ≤ B) :
    maleniaParamFreeTime hn τ Δ Lf ε σ B ≤
      12 * Lf * Δ / ε *
        (maxComputeTime hn τ + α⁻¹ * avgComputeTime τ * σ ^ 2 / ((n : ℝ) * ε)) := by
  rw [maleniaParamFreeTime_apply]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmax_pos : 0 < maxComputeTime hn τ := maxComputeTime_pos hn hτ
  have havg_pos : 0 < avgComputeTime τ := avgComputeTime_pos hn hτ
  have hB_pos : 0 < B := (mul_pos hα (div_pos hmax_pos havg_pos)).trans_le hB
  have hdiv_le : maxComputeTime hn τ / B ≤ α⁻¹ * avgComputeTime τ := by
    rw [div_le_iff₀ hB_pos]
    have hmul := mul_le_mul_of_nonneg_left hB (mul_nonneg (inv_nonneg.2 hα.le) havg_pos.le)
    refine le_trans ?_ hmul
    field_simp [hα.ne', havg_pos.ne']
    exact le_rfl
  have hcoeff_nonneg : 0 ≤ 12 * Lf * Δ / ε := by positivity
  have hvar_nonneg : 0 ≤ σ ^ 2 / ((n : ℝ) * ε) := by positivity
  have hinner : maxComputeTime hn τ + maxComputeTime hn τ / B * (σ ^ 2 / ((n : ℝ) * ε)) ≤
      maxComputeTime hn τ + α⁻¹ * avgComputeTime τ * σ ^ 2 / ((n : ℝ) * ε) := by
    have hterm := mul_le_mul_of_nonneg_right hdiv_le hvar_nonneg
    have hrew : α⁻¹ * avgComputeTime τ * (σ ^ 2 / ((n : ℝ) * ε)) =
        α⁻¹ * avgComputeTime τ * σ ^ 2 / ((n : ℝ) * ε) := by ring
    linarith
  have hlhs : maxComputeTime hn τ * (12 * Δ * Lf / ε * (1 + σ ^ 2 / (ε * (n : ℝ) * B))) =
      12 * Lf * Δ / ε *
        (maxComputeTime hn τ + maxComputeTime hn τ / B * (σ ^ 2 / ((n : ℝ) * ε))) := by
    field_simp [hε.ne', hn_pos.ne', hB_pos.ne']
  rw [hlhs]
  exact mul_le_mul_of_nonneg_left hinner hcoeff_nonneg

/-- Parameter-free Malenia SGD wall-clock complexity bound under the sharp fixed-time harmonic
batch lower bound `B ≥ τ_max / (3 * τ_avg)`. -/
theorem maleniaParamFreeTime_le {n : ℕ} (hn : 0 < n) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) {Δ Lf ε σ B : ℝ}
    (hΔ : 0 ≤ Δ) (hLf : 0 ≤ Lf) (hε : 0 < ε)
    (hB : maxComputeTime hn τ / (3 * avgComputeTime τ) ≤ B) :
    maleniaParamFreeTime hn τ Δ Lf ε σ B ≤
      12 * Lf * Δ / ε *
        (maxComputeTime hn τ + 3 * avgComputeTime τ * σ ^ 2 / ((n : ℝ) * ε)) := by
  have hB' : (3 : ℝ)⁻¹ * (maxComputeTime hn τ / avgComputeTime τ) ≤ B := by
    convert hB using 1
    ring
  have h := maleniaParamFreeTime_le_of_mul_le hn hτ (σ := σ) hΔ hLf hε
    (by norm_num : (0 : ℝ) < 3⁻¹) hB'
  simpa [inv_inv] using h

/-- Synchronous per-round worker batch counts `⌊τ_max / τ_i⌋₊` collected by parameter-free
Malenia SGD when all workers restart concurrently at each round and the server waits until every
worker returns at least one gradient (duration `τ_max`). -/
def maleniaSyncRoundBatch {n : ℕ} (hn : 0 < n) (τ : Fin n → ℝ) (i : Fin n) : ℕ :=
  ⌊maxComputeTime hn τ / τ i⌋₊

theorem maleniaSyncRoundBatch_def {n : ℕ} (hn : 0 < n) (τ : Fin n → ℝ) :
    maleniaSyncRoundBatch hn τ = fun i ↦ ⌊maxComputeTime hn τ / τ i⌋₊ := by rfl

@[simp]
theorem maleniaSyncRoundBatch_apply {n : ℕ} (hn : 0 < n) (τ : Fin n → ℝ) (i : Fin n) :
    maleniaSyncRoundBatch hn τ i = ⌊maxComputeTime hn τ / τ i⌋₊ := by rfl

/-- Each worker contributes at least one gradient in a synchronous `τ_max`-duration round. -/
theorem one_le_maleniaSyncRoundBatch {n : ℕ} (hn : 0 < n) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) (i : Fin n) :
    1 ≤ maleniaSyncRoundBatch hn τ i := by
  rw [maleniaSyncRoundBatch_apply, Nat.one_le_floor_iff]
  exact (one_le_div (hτ i)).2 (le_maxComputeTime hn τ i)

private theorem half_le_natFloor_of_one_le' {x : ℝ} (hx : 1 ≤ x) :
    x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (Nat.one_le_floor_iff x).2 hx
  have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  linarith

/-- Harmonic-mean batch size lower bound `τ_max / (2 * τ_avg)` for synchronous per-round worker
resets in parameter-free Malenia SGD. -/
theorem maleniaSyncRoundBatch_harmonicMean_ge {n : ℕ} (hn : 0 < n) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) :
    maxComputeTime hn τ / (2 * avgComputeTime τ) ≤
      harmonicMean (maleniaSyncRoundBatch hn τ) := by
  refine le_harmonicMean_of_forall_inv_le hn (one_le_maleniaSyncRoundBatch hn hτ) ?_
  have hmax_pos : 0 < maxComputeTime hn τ := maxComputeTime_pos hn hτ
  have hinv_le : ∀ i : Fin n,
      ((maleniaSyncRoundBatch hn τ i : ℝ))⁻¹ ≤ 2 * τ i / maxComputeTime hn τ := fun i ↦ by
    have hx1 : 1 ≤ maxComputeTime hn τ / τ i := (one_le_div (hτ i)).2 (le_maxComputeTime hn τ i)
    have hhalf := half_le_natFloor_of_one_le' hx1
    have hpos_i : 0 < maxComputeTime hn τ / (2 * τ i) :=
      div_pos hmax_pos (mul_pos zero_lt_two (hτ i))
    have hge : maxComputeTime hn τ / (2 * τ i) ≤ (maleniaSyncRoundBatch hn τ i : ℝ) := by
      rw [maleniaSyncRoundBatch_apply]
      linarith [show maxComputeTime hn τ / (2 * τ i) = (maxComputeTime hn τ / τ i) / 2 by ring]
    simpa [inv_div] using inv_anti₀ hpos_i hge
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n, ((maleniaSyncRoundBatch hn τ i : ℝ))⁻¹
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (2 * τ i / maxComputeTime hn τ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hinv_le i)
          (inv_nonneg.2 (Nat.cast_nonneg n))
    _ = (maxComputeTime hn τ / (2 * avgComputeTime τ))⁻¹ := by
        rw [inv_div, avgComputeTime_apply]
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]; ring

/-- Concrete wall-clock complexity bound of synchronous parameter-free Malenia SGD using
per-round worker resets (`maleniaSyncRoundBatch`). -/
theorem maleniaParamFreeTime_sync_le {n : ℕ} (hn : 0 < n) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) {Δ Lf ε σ : ℝ}
    (hΔ : 0 ≤ Δ) (hLf : 0 ≤ Lf) (hε : 0 < ε) :
    maleniaParamFreeTime hn τ Δ Lf ε σ (harmonicMean (maleniaSyncRoundBatch hn τ)) ≤
      12 * Lf * Δ / ε *
        (maxComputeTime hn τ + 2 * avgComputeTime τ * σ ^ 2 / ((n : ℝ) * ε)) := by
  have hB : (2 : ℝ)⁻¹ * (maxComputeTime hn τ / avgComputeTime τ) ≤
      harmonicMean (maleniaSyncRoundBatch hn τ) := by
    refine le_trans ?_ (maleniaSyncRoundBatch_harmonicMean_ge hn hτ)
    ring_nf; exact le_rfl
  have h := maleniaParamFreeTime_le_of_mul_le hn hτ (σ := σ) hΔ hLf hε
    (by norm_num : (0 : ℝ) < 2⁻¹) hB
  simpa [inv_inv] using h

/-- Concrete wall-clock complexity bound of parameter-free Malenia SGD instantiated directly at
Ringleader ASGD's asynchronous fixed-time harmonic batch `infHarmonicBatch arrival 1`
(Appendix E of `paper.tex`). -/
theorem maleniaParamFreeTime_infHarmonicBatch_le {n : ℕ} (hn : 0 < n) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) {Δ Lf ε σ : ℝ}
    (hΔ : 0 ≤ Δ) (hLf : 0 ≤ Lf) (hε : 0 < ε) :
    let hclock := isWorkerClock_fixedCompTime hτ
    let arrival := clockArrival hn (fixedCompTime τ) hclock
    maleniaParamFreeTime hn τ Δ Lf ε σ (infHarmonicBatch arrival 1) ≤
      12 * Lf * Δ / ε *
        (maxComputeTime hn τ + 3 * avgComputeTime τ * σ ^ 2 / ((n : ℝ) * ε)) :=
  maleniaParamFreeTime_le hn hτ hΔ hLf hε (fixedTime_infHarmonicBatch_ge hn hτ)

end MaleniaParamFree

end Papers.arxiv_2509_22860

end
