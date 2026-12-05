module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankitha E Bangera, "Corrections to Friis
   noise factor formulas for cascade networks", arXiv:2506.09900 (v1),
   https://arxiv.org/abs/2506.09900v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cascade Network Signal, Noise, and Friis Noise Factors

This module formalizes the multistage cascade network signal/noise propagation model
(`Section 2`, `Fig. 1`) and the classical Friis stage-wise and total noise factor formulas
(`Section 2.1`, `Appendix A`) from `arXiv:2506.09900v1`. Stages are indexed by `x : ℕ`
starting at `0` (corresponding to the `1`-st stage `x = 1` in the source manuscript), and
stage boundaries are indexed by `k : ℕ` where `k = 0` is the cascade input and `k = n` is
the output of an `n`-stage cascade.

## Main declarations

- `stageSignal`: Signal power at boundary `k` of a multistage cascade network.
- `stageNoise`: Total noise power at boundary `k`, accounting for both internally generated
  stage noise `Nint` and externally added output noise `Next`.
- `stageSNR`: Signal-to-noise ratio at stage boundary `k`.
- `stageNoise_eq_closed`: Closed-form expansion of stage input noise power (`Eq. (7)`).
- `friisStageNoiseFactor`: Classical Friis stage-wise noise factor (`Eq. (3)`).
- `friisTotalNoiseFactor`: Classical Friis total noise factor in terms of stage-wise factors
  (`Eq. (4)`).
- `friisTotalNoiseFactorClosed`: Classical Friis closed-form total noise factor (`Eq. (2)`).
- `friisTotalNoiseFactor_eq_closed`: Equivalence of `Eq. (4)` and `Eq. (2)` (`Appendix A`).

## Source correspondence

- `Section 2`, `Fig. 1`: `stageSignal`, `stageNoise`,
  `stageSNR`.
- `Eq. (1)`: `friisSingleStage_eq`.
- `Eq. (2)`: `friisTotalNoiseFactorClosed`.
- `Eq. (3)`: `friisStageNoiseFactor`.
- `Eq. (4)`: `friisTotalNoiseFactor`.
- `Eq. (7)`: `stageNoise_eq_closed`, `stageNoise_gt_init_of_gain_gt_one`,
  `stageNoise_gt_init_of_noise_pos`.
- `Appendix A`, `Eq. (A.1)–(A.2)`:
  `friisTotalNoiseFactor_eq_closed`, `friisTotalNoiseFactor_eq_snr_ratio`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for a boundary-condition
discrepancy in `Section 3.1`.
-/

public section

namespace Papers.arxiv_2506_09900

private lemma one_le_prod_range {G : ℕ → ℝ} {k : ℕ} (hG : ∀ j < k, 1 ≤ G j) :
    1 ≤ ∏ j ∈ Finset.range k, G j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    exact one_le_mul_of_one_le_of_one_le (ih fun j hj ↦ hG j (Nat.lt_succ_of_lt hj))
      (hG k (Nat.lt_succ_self k))

private lemma one_lt_prod_range {G : ℕ → ℝ} {k j₀ : ℕ}
    (hG : ∀ j < k, 1 ≤ G j) (hj₀ : j₀ < k) (hG₀ : 1 < G j₀) :
    1 < ∏ j ∈ Finset.range k, G j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Finset.prod_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj₀ with hlt | rfl
    · exact one_lt_mul_of_lt_of_le (ih (fun j hj ↦ hG j (Nat.lt_succ_of_lt hj)) hlt)
        (hG k (Nat.lt_succ_self k))
    · exact one_lt_mul_of_le_of_lt (one_le_prod_range fun j hj ↦ hG j (Nat.lt_succ_of_lt hj)) hG₀

/-- Signal power at stage boundary `k` of a cascade network with input signal power `Sᵢ` and
stage-wise power gains `G : ℕ → ℝ` (where `G x = M x ^ 2` for stage gain `M x`). -/
def stageSignal (Sᵢ : ℝ) (G : ℕ → ℝ) : ℕ → ℝ
  | 0 => Sᵢ
  | k + 1 => G k * stageSignal Sᵢ G k

@[simp]
theorem stageSignal_zero (Sᵢ : ℝ) (G : ℕ → ℝ) : stageSignal Sᵢ G 0 = Sᵢ := by
  simp [stageSignal]

@[simp]
theorem stageSignal_succ (Sᵢ : ℝ) (G : ℕ → ℝ) (k : ℕ) :
    stageSignal Sᵢ G (k + 1) = G k * stageSignal Sᵢ G k := by
  simp [stageSignal]

/-- Closed-form product representation of `stageSignal` after `k` stages. -/
theorem stageSignal_eq_mul_prod (Sᵢ : ℝ) (G : ℕ → ℝ) (k : ℕ) :
    stageSignal Sᵢ G k = Sᵢ * ∏ j ∈ Finset.range k, G j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [stageSignal_succ, ih, Finset.prod_range_succ]
    ring

/-- Positivity of `stageSignal` when input signal power and preceding power gains are positive. -/
theorem stageSignal_pos {Sᵢ : ℝ} {G : ℕ → ℝ} {k : ℕ}
    (hS : 0 < Sᵢ) (hG : ∀ j < k, 0 < G j) : 0 < stageSignal Sᵢ G k := by
  rw [stageSignal_eq_mul_prod]
  refine mul_pos hS (Finset.prod_pos fun j hj ↦ hG j (Finset.mem_range.mp hj))

/-- Total noise power at stage boundary `k` of a cascade network with input noise power `Nᵢ`,
stage power gains `G`, internally generated stage noise powers `Nint`, and externally added
output noise powers `Next`. Here `stageNoise Nᵢ G Nint Next x` is the input noise power
`Nᵢ(x+1)` entering the `(x+1)`-th stage, and `stageNoise Nᵢ G Nint Next (x + 1)` is its
output noise power `Nₒ(x+1)`. -/
def stageNoise (Nᵢ : ℝ) (G Nint Next : ℕ → ℝ) : ℕ → ℝ
  | 0 => Nᵢ
  | k + 1 => G k * stageNoise Nᵢ G Nint Next k + Nint k + Next k

@[simp]
theorem stageNoise_zero (Nᵢ : ℝ) (G Nint Next : ℕ → ℝ) :
    stageNoise Nᵢ G Nint Next 0 = Nᵢ := by
  simp [stageNoise]

@[simp]
theorem stageNoise_succ (Nᵢ : ℝ) (G Nint Next : ℕ → ℝ) (k : ℕ) :
    stageNoise Nᵢ G Nint Next (k + 1) =
      G k * stageNoise Nᵢ G Nint Next k + Nint k + Next k := by
  simp [stageNoise]

/-- Closed-form expansion (`Eq. (7)`) of the noise power entering stage `k + 1` (boundary `k`)
in terms of amplified input noise and cumulative amplified internal and external stage noises. -/
theorem stageNoise_eq_closed (Nᵢ : ℝ) (G Nint Next : ℕ → ℝ) (k : ℕ) :
    stageNoise Nᵢ G Nint Next k =
      Nᵢ * (∏ j ∈ Finset.range k, G j) +
        ∑ m ∈ Finset.range k, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) k, G l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [stageNoise_succ, ih, Finset.prod_range_succ, Finset.sum_range_succ]
    have hsplit :
        G k * ∑ m ∈ Finset.range k, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) k, G l =
          ∑ m ∈ Finset.range k, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) (k + 1), G l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
      rw [Finset.prod_Ico_succ_top hmk]
      ring
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
    calc
      G k * (Nᵢ * (∏ j ∈ Finset.range k, G j) +
          ∑ m ∈ Finset.range k, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) k, G l) +
          Nint k + Next k
        = Nᵢ * ((∏ j ∈ Finset.range k, G j) * G k) +
            G k * ∑ m ∈ Finset.range k, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) k, G l +
            (Nint k + Next k) := by ring
      _ = Nᵢ * ((∏ j ∈ Finset.range k, G j) * G k) +
            (∑ m ∈ Finset.range k, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) (k + 1), G l +
              (Nint k + Next k)) := by rw [hsplit]; ring

/-- Lower bound on `stageNoise` by the amplified input noise `Nᵢ * ∏_{j < k} G_j`. -/
theorem stageNoise_ge_mul_prod {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {k : ℕ}
    (hG : ∀ j < k, 0 ≤ G j) (hInt : ∀ j < k, 0 ≤ Nint j) (hExt : ∀ j < k, 0 ≤ Next j) :
    Nᵢ * ∏ j ∈ Finset.range k, G j ≤ stageNoise Nᵢ G Nint Next k := by
  rw [stageNoise_eq_closed]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun m hm ↦ ?_)
  have hmk : m < k := Finset.mem_range.mp hm
  refine mul_nonneg (add_nonneg (hInt m hmk) (hExt m hmk)) (Finset.prod_nonneg fun l hl ↦ ?_)
  exact hG l (Finset.mem_Ico.mp hl).2

/-- Positivity of `stageNoise` when `0 < Nᵢ`, stage power gains are positive, and noise terms
are nonnegative. -/
theorem stageNoise_pos {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {k : ℕ}
    (hN : 0 < Nᵢ) (hG : ∀ j < k, 0 < G j) (hInt : ∀ j < k, 0 ≤ Nint j)
    (hExt : ∀ j < k, 0 ≤ Next j) : 0 < stageNoise Nᵢ G Nint Next k := by
  refine lt_of_lt_of_le (mul_pos hN ?_) (stageNoise_ge_mul_prod (fun j hj ↦ (hG j hj).le) hInt hExt)
  exact Finset.prod_pos fun j hj ↦ hG j (Finset.mem_range.mp hj)

/-- Monotonicity of `stageNoise` relative to input noise `Nᵢ` when stage gains satisfy `1 ≤ G j`
and noise terms are nonnegative. -/
theorem stageNoise_ge_init {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {k : ℕ}
    (hN : 0 ≤ Nᵢ) (hG : ∀ j < k, 1 ≤ G j) (hInt : ∀ j < k, 0 ≤ Nint j)
    (hExt : ∀ j < k, 0 ≤ Next j) : Nᵢ ≤ stageNoise Nᵢ G Nint Next k := by
  have hG0 : ∀ j < k, 0 ≤ G j := fun j hj ↦ zero_le_one.trans (hG j hj)
  calc
    Nᵢ = Nᵢ * 1 := (mul_one Nᵢ).symm
    _ ≤ Nᵢ * ∏ j ∈ Finset.range k, G j := mul_le_mul_of_nonneg_left (one_le_prod_range hG) hN
    _ ≤ stageNoise Nᵢ G Nint Next k := stageNoise_ge_mul_prod hG0 hInt hExt

/-- Strict inequality `Nᵢ < stageNoise Nᵢ G Nint Next k` (`Eq. (7)`) when some preceding stage
has gain strictly greater than `1` (under `0 < Nᵢ`, `1 ≤ G j`, and nonnegative noises). -/
theorem stageNoise_gt_init_of_gain_gt_one {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {k j₀ : ℕ}
    (hN : 0 < Nᵢ) (hG : ∀ j < k, 1 ≤ G j) (hj₀ : j₀ < k) (hG₀ : 1 < G j₀)
    (hInt : ∀ j < k, 0 ≤ Nint j) (hExt : ∀ j < k, 0 ≤ Next j) :
    Nᵢ < stageNoise Nᵢ G Nint Next k := by
  have hG0 : ∀ j < k, 0 ≤ G j := fun j hj ↦ zero_le_one.trans (hG j hj)
  calc
    Nᵢ = Nᵢ * 1 := (mul_one Nᵢ).symm
    _ < Nᵢ * ∏ j ∈ Finset.range k, G j :=
      mul_lt_mul_of_pos_left (one_lt_prod_range hG hj₀ hG₀) hN
    _ ≤ stageNoise Nᵢ G Nint Next k := stageNoise_ge_mul_prod hG0 hInt hExt

/-- Strict inequality `Nᵢ < stageNoise Nᵢ G Nint Next k` (`Eq. (7)`) when some preceding stage
adds strictly positive internal or external noise (under `0 ≤ Nᵢ`, `1 ≤ G j`). -/
theorem stageNoise_gt_init_of_noise_pos {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {k m₀ : ℕ}
    (hN : 0 ≤ Nᵢ) (hG : ∀ j < k, 1 ≤ G j) (hInt : ∀ j < k, 0 ≤ Nint j)
    (hExt : ∀ j < k, 0 ≤ Next j) (hm₀ : m₀ < k) (hpos : 0 < Nint m₀ + Next m₀) :
    Nᵢ < stageNoise Nᵢ G Nint Next k := by
  rw [stageNoise_eq_closed]
  have hG0 : ∀ j < k, 0 ≤ G j := fun j hj ↦ zero_le_one.trans (hG j hj)
  have hbase : Nᵢ ≤ Nᵢ * ∏ j ∈ Finset.range k, G j := by
    calc
      Nᵢ = Nᵢ * 1 := (mul_one Nᵢ).symm
      _ ≤ Nᵢ * ∏ j ∈ Finset.range k, G j := mul_le_mul_of_nonneg_left (one_le_prod_range hG) hN
  have hsum : 0 < ∑ m ∈ Finset.range k, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) k, G l := by
    refine Finset.sum_pos' (fun m hm ↦ ?_) ⟨m₀, Finset.mem_range.mpr hm₀, ?_⟩
    · refine mul_nonneg (add_nonneg (hInt m (Finset.mem_range.mp hm))
        (hExt m (Finset.mem_range.mp hm))) ?_
      exact Finset.prod_nonneg fun l hl ↦ hG0 l (Finset.mem_Ico.mp hl).2
    · refine mul_pos hpos (Finset.prod_pos fun l hl ↦ ?_)
      exact zero_lt_one.trans_le (hG l (Finset.mem_Ico.mp hl).2)
  linarith

/-- Signal-to-noise ratio `SNR(k) = S(k) / N(k)` at stage boundary `k`. -/
noncomputable def stageSNR (Sᵢ Nᵢ : ℝ) (G Nint Next : ℕ → ℝ) (k : ℕ) : ℝ :=
  stageSignal Sᵢ G k / stageNoise Nᵢ G Nint Next k

theorem stageSNR_def (Sᵢ Nᵢ : ℝ) (G Nint Next : ℕ → ℝ) (k : ℕ) :
    stageSNR Sᵢ Nᵢ G Nint Next k = stageSignal Sᵢ G k / stageNoise Nᵢ G Nint Next k := by
  simp [stageSNR]

@[simp]
theorem stageSNR_zero (Sᵢ Nᵢ : ℝ) (G Nint Next : ℕ → ℝ) :
    stageSNR Sᵢ Nᵢ G Nint Next 0 = Sᵢ / Nᵢ := by
  simp [stageSNR]

/-- Ratio of input SNR to output SNR across stage `x` (`Eq. (5)–(6)`). -/
theorem stageSNR_div_stageSNR_succ {Sᵢ Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} (x : ℕ)
    (hSig : stageSignal Sᵢ G x ≠ 0) (hNoiseIn : stageNoise Nᵢ G Nint Next x ≠ 0)
    (hG : G x ≠ 0) :
    stageSNR Sᵢ Nᵢ G Nint Next x / stageSNR Sᵢ Nᵢ G Nint Next (x + 1) =
      stageNoise Nᵢ G Nint Next (x + 1) / (stageNoise Nᵢ G Nint Next x * G x) := by
  rw [stageSNR_def, stageSNR_def, stageSignal_succ]
  field_simp

/-- Classical Friis stage-wise noise factor `F_x^{Friis} = 1 + N_{ext(x)} / (Nᵢ * G_x)`
(`Eq. (3)`, `Eq. (A.1)`). -/
noncomputable def friisStageNoiseFactor (Nᵢ : ℝ) (G Next : ℕ → ℝ) (x : ℕ) : ℝ :=
  1 + Next x / (Nᵢ * G x)

theorem friisStageNoiseFactor_def (Nᵢ : ℝ) (G Next : ℕ → ℝ) (x : ℕ) :
    friisStageNoiseFactor Nᵢ G Next x = 1 + Next x / (Nᵢ * G x) := by
  simp [friisStageNoiseFactor]

/-- Classical Friis total noise factor for an `n`-stage cascade expressed in terms of the
stage-wise Friis noise factors (`Eq. (4)`, `Eq. (A.2)`). -/
noncomputable def friisTotalNoiseFactor (Nᵢ : ℝ) (G Next : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1
  else
    friisStageNoiseFactor Nᵢ G Next 0 +
      ∑ x ∈ Finset.Ico 1 n, (friisStageNoiseFactor Nᵢ G Next x - 1) / ∏ y ∈ Finset.range x, G y

theorem friisTotalNoiseFactor_def (Nᵢ : ℝ) (G Next : ℕ → ℝ) (n : ℕ) :
    friisTotalNoiseFactor Nᵢ G Next n =
      if n = 0 then 1
      else
        friisStageNoiseFactor Nᵢ G Next 0 +
          ∑ x ∈ Finset.Ico 1 n,
            (friisStageNoiseFactor Nᵢ G Next x - 1) / ∏ y ∈ Finset.range x, G y := by
  simp [friisTotalNoiseFactor]

@[simp]
theorem friisTotalNoiseFactor_zero (Nᵢ : ℝ) (G Next : ℕ → ℝ) :
    friisTotalNoiseFactor Nᵢ G Next 0 = 1 := by
  simp [friisTotalNoiseFactor]

/-- Uniform sum representation of `friisTotalNoiseFactor` over `Finset.range n`. -/
theorem friisTotalNoiseFactor_eq_one_add_sum (Nᵢ : ℝ) (G Next : ℕ → ℝ) (n : ℕ) :
    friisTotalNoiseFactor Nᵢ G Next n =
      1 + ∑ x ∈ Finset.range n,
        (friisStageNoiseFactor Nᵢ G Next x - 1) / ∏ y ∈ Finset.range x, G y := by
  cases n with
  | zero => simp
  | succ m =>
    rw [friisTotalNoiseFactor_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
      Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m)]
    simp only [Finset.range_zero, Finset.prod_empty, div_one]
    ring

/-- Classical Friis closed-form total noise factor (`Eq. (2)`), obtained when internal stage
noises `Nint` are neglected. -/
noncomputable def friisTotalNoiseFactorClosed (Nᵢ : ℝ) (G Next : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 + ∑ x ∈ Finset.range n, Next x / (Nᵢ * ∏ y ∈ Finset.range (x + 1), G y)

theorem friisTotalNoiseFactorClosed_def (Nᵢ : ℝ) (G Next : ℕ → ℝ) (n : ℕ) :
    friisTotalNoiseFactorClosed Nᵢ G Next n =
      1 + ∑ x ∈ Finset.range n, Next x / (Nᵢ * ∏ y ∈ Finset.range (x + 1), G y) := by
  simp [friisTotalNoiseFactorClosed]

/-- Single-stage two-port noise factor (`Eq. (1)`): for `n = 1` and zero internal noise,
`SNRᵢ / SNRₒ = Nₒ / (Nᵢ * G₀) = 1 + N_{ext(0)} / (Nᵢ * G₀)`. -/
theorem friisSingleStage_eq {Sᵢ Nᵢ : ℝ} {G Nint Next : ℕ → ℝ}
    (hS : Sᵢ ≠ 0) (hN : Nᵢ ≠ 0) (hG : G 0 ≠ 0) (hInt : Nint 0 = 0) :
    stageSNR Sᵢ Nᵢ G Nint Next 0 / stageSNR Sᵢ Nᵢ G Nint Next 1 =
      1 + Next 0 / (Nᵢ * G 0) := by
  rw [stageSNR_div_stageSNR_succ 0 (by simpa using hS) (by simpa using hN) hG]
  simp only [stageNoise_succ, stageNoise_zero, hInt, add_zero]
  field_simp

/-- Derivation of Friis' total noise factor formula (`Appendix A`, `Eq. (A.2)`): `Eq. (4)`
coincides with `Eq. (2)`. -/
theorem friisTotalNoiseFactor_eq_closed {Nᵢ : ℝ} {G Next : ℕ → ℝ} (n : ℕ)
    (hN : Nᵢ ≠ 0) (hG : ∀ x < n, G x ≠ 0) :
    friisTotalNoiseFactor Nᵢ G Next n = friisTotalNoiseFactorClosed Nᵢ G Next n := by
  rw [friisTotalNoiseFactor_eq_one_add_sum, friisTotalNoiseFactorClosed_def]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxn : x < n := Finset.mem_range.mp hx
  have hprod : (∏ y ∈ Finset.range x, G y) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun y hy ↦ hG y ((Finset.mem_range.mp hy).trans hxn)
  have hGx : G x ≠ 0 := hG x hxn
  rw [friisStageNoiseFactor_def, Finset.prod_range_succ]
  field_simp
  ring

/-- When internal stage noises vanish (`Nint = 0`), Friis' total noise factor equals the
overall input-to-output SNR ratio `SNRᵢ / SNRₒ` (`Eq. (A.2)`). -/
theorem friisTotalNoiseFactor_eq_snr_ratio {Sᵢ Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} (n : ℕ)
    (hS : Sᵢ ≠ 0) (hN : 0 < Nᵢ) (hG : ∀ x < n, 0 < G x) (hInt : ∀ x < n, Nint x = 0)
    (hExt : ∀ x < n, 0 ≤ Next x) :
    friisTotalNoiseFactor Nᵢ G Next n =
      stageSNR Sᵢ Nᵢ G Nint Next 0 / stageSNR Sᵢ Nᵢ G Nint Next n := by
  rw [friisTotalNoiseFactor_eq_closed n hN.ne' (fun x hx ↦ (hG x hx).ne'),
    friisTotalNoiseFactorClosed_def, stageSNR_zero, stageSNR_def, stageSignal_eq_mul_prod,
    stageNoise_eq_closed]
  have hprod_pos : 0 < ∏ j ∈ Finset.range n, G j :=
    Finset.prod_pos fun j hj ↦ hG j (Finset.mem_range.mp hj)
  have hNoise_pos : 0 < Nᵢ * (∏ j ∈ Finset.range n, G j) +
      ∑ m ∈ Finset.range n, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) n, G l := by
    rw [← stageNoise_eq_closed]
    exact stageNoise_pos hN hG (fun j hj ↦ (hInt j hj).ge) hExt
  have hsum :
      (∑ m ∈ Finset.range n, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) n, G l) /
          (Nᵢ * ∏ j ∈ Finset.range n, G j) =
        ∑ x ∈ Finset.range n, Next x / (Nᵢ * ∏ y ∈ Finset.range (x + 1), G y) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m < n := Finset.mem_range.mp hm
    have hsplit : ∏ j ∈ Finset.range n, G j =
        (∏ y ∈ Finset.range (m + 1), G y) * ∏ l ∈ Finset.Ico (m + 1) n, G l :=
      (Finset.prod_range_mul_prod_Ico G (Nat.succ_le_of_lt hmn)).symm
    have hIco_ne : (∏ l ∈ Finset.Ico (m + 1) n, G l) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l hl ↦ (hG l (Finset.mem_Ico.mp hl).2).ne'
    have hpref_ne : (∏ y ∈ Finset.range (m + 1), G y) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun y hy ↦ (hG y ((Finset.mem_range.mp hy).trans_le
        (Nat.succ_le_of_lt hmn))).ne'
    rw [hInt m hmn, zero_add, hsplit]
    field_simp
  calc
    1 + ∑ x ∈ Finset.range n, Next x / (Nᵢ * ∏ y ∈ Finset.range (x + 1), G y)
      = 1 + (∑ m ∈ Finset.range n, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) n, G l) /
          (Nᵢ * ∏ j ∈ Finset.range n, G j) := by rw [hsum]
    _ = (Nᵢ * (∏ j ∈ Finset.range n, G j) +
          ∑ m ∈ Finset.range n, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) n, G l) /
          (Nᵢ * ∏ j ∈ Finset.range n, G j) := by
        have hden : Nᵢ * ∏ j ∈ Finset.range n, G j ≠ 0 := mul_ne_zero hN.ne' hprod_pos.ne'
        field_simp
    _ = (Sᵢ / Nᵢ) / ((Sᵢ * ∏ j ∈ Finset.range n, G j) /
          (Nᵢ * (∏ j ∈ Finset.range n, G j) +
            ∑ m ∈ Finset.range n, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) n, G l)) := by
        have hden : Nᵢ * (∏ j ∈ Finset.range n, G j) +
            ∑ m ∈ Finset.range n, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) n, G l ≠ 0 :=
          hNoise_pos.ne'
        have hprod_ne : (∏ j ∈ Finset.range n, G j) ≠ 0 := hprod_pos.ne'
        field_simp

end Papers.arxiv_2506_09900
