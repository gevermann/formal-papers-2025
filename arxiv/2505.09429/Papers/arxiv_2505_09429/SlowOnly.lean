module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Oscar Morales-Ponce, "Linear
   Search with Probabilistic Detection and Variable Speeds", arXiv:2505.09429,
   https://arxiv.org/abs/2505.09429. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09429.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Slow-Only Case: Upper Bound (Section 4, Algorithm 2, Theorem 2)

Formalization of Algorithm 2 and Theorem 2 (`main.tex:177-226`) of
arXiv:2505.09429 (*Linear Search with Probabilistic Detection and Variable Speeds*, Jared Coleman
and Oscar Morales-Ponce).

When `p = 0`, the agent cannot detect the target at fast speed `1`, so it must traverse every
unexplored point at slow speed `v ∈ (0, 1]`, while traversing previously explored segments and
returning to the origin at fast speed `1`. Algorithm 2 executes round `i ≥ 0` by moving fast from
`0` to `(-1)^(i+1) * a^(i-2)`, slowly to `(-1)^(i+1) * a^i`, and fast back to `0`, using the
optimal expansion ratio `a = 1 + √(2 * v^2 / (v * (1 + v)))`.

## Main definitions

- `slowExpansionRatio`: optimal expansion ratio `1 + √(2 * v^2 / (v * (1 + v)))`.
- `slowScheduleGen`: Algorithm 2 parameterized by an arbitrary expansion ratio `a`.
- `slowSchedule`: Algorithm 2 with `a = slowExpansionRatio v`.
- `slowGenCR`: asymptotic competitive ratio `1 + (a^2 * (1 + v) + v - 1) / ((a - 1) * v)` for
  expansion ratio `a > 1`.
- `scheduleToTrajectory`: canonical embedding of any unbounded `SearchSchedule` into the
  continuous-time `VariableSpeedTrajectory v` model.

## Main results

- `slowScheduleGen_hasSum_detectProbAt`: deterministic detection probability sums to `1`.
- `slowScheduleGen_expectedCompetitiveRatio_le` and `slowScheduleGen_competitiveRatio_sSup`:
  exact competitive ratio `slowGenCR a v` for general `a > 1`.
- `slowCR_le_slowGenCR` and `slowGenCR_slowExpansionRatio`: optimality of `slowExpansionRatio v`.
- `slowSchedule_expectedCompetitiveRatio_le` and `slowSchedule_competitiveRatio_sSup` (Theorem 2):
  Algorithm 2 has competitive ratio `3 + 2 * √(2 + 2 / v) + 2 / v`.
- `slowAlgorithmTrajectory_hasCompetitiveRatio`: the continuous-time trajectory of Algorithm 2
  achieves `VariableSpeedTrajectory.HasCompetitiveRatio (slowCR v)`.
- `slowCR_one`: specialization `slowCR 1 = 9`.
-/

namespace Papers.arxiv_2505_09429

open MeasureTheory

public section

/-- Optimal expansion ratio `a = 1 + √(2 * v^2 / (v * (1 + v)))` used by Algorithm 2 (Slow
Approach, `main.tex:167`). -/
public noncomputable abbrev slowExpansionRatio (v : ℝ) : ℝ :=
  1 + Real.sqrt (2 * v ^ 2 / (v * (1 + v)))

/-- Asymptotic competitive ratio of Algorithm 2 with a general expansion ratio `a > 1` and slow
speed `v > 0`. -/
public noncomputable abbrev slowGenCR (a v : ℝ) : ℝ :=
  1 + (a ^ 2 * (1 + v) + v - 1) / ((a - 1) * v)

/-- The `k`-th motion leg of Algorithm 2 with expansion ratio `a`: round `i = k / 3` consists of
1. fast transit `0 → (-1)^(i+1) * a^(i-2)` (`k % 3 = 0`),
2. slow exploration `(-1)^(i+1) * a^(i-2) → (-1)^(i+1) * a^i` (`k % 3 = 1`),
3. fast return `(-1)^(i+1) * a^i → 0` (`k % 3 = 2`). -/
public noncomputable def slowLeg (a : ℝ) (k : ℕ) : SearchLeg :=
  let i := k / 3
  let sgn := (-1 : ℝ) ^ (i + 1)
  let prev := sgn * a ^ ((i : ℤ) - 2)
  let curr := sgn * a ^ i
  match k % 3 with
  | 0 => ⟨0, prev, .fast⟩
  | 1 => ⟨prev, curr, .slow⟩
  | _ => ⟨curr, 0, .fast⟩

/-- Algorithm 2 (`\label{alg:slow}`, Slow Approach) parameterized by expansion ratio `a`. -/
public noncomputable def slowScheduleGen (a : ℝ) : SearchSchedule where
  leg := slowLeg a
  start_zero := by simp [slowLeg]
  continuous_leg k := by
    unfold slowLeg
    have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hm with h0 | h1 | h2
    · have h1' : (k + 1) % 3 = 1 := by omega
      have hd : (k + 1) / 3 = k / 3 := by omega
      simp [h0, h1', hd]
    · have h2' : (k + 1) % 3 = 2 := by omega
      have hd : (k + 1) / 3 = k / 3 := by omega
      simp [h1, h2', hd]
    · have h0' : (k + 1) % 3 = 0 := by omega
      simp [h2, h0']

/-- Algorithm 2 (`\label{alg:slow}`, Slow Approach) with optimal expansion ratio
`a = 1 + √(2 * v^2 / (v * (1 + v)))`. -/
public noncomputable def slowSchedule (v : ℝ) : SearchSchedule :=
  slowScheduleGen (slowExpansionRatio v)

/-- `slowSchedule v` equals `slowScheduleGen (slowExpansionRatio v)`. -/
public theorem slowSchedule_eq_gen (v : ℝ) :
    slowSchedule v = slowScheduleGen (slowExpansionRatio v) := by rfl

/-- Fast outbound leg of round `i` in `slowScheduleGen a`. -/
@[simp]
public theorem slowScheduleGen_leg_mod0 (a : ℝ) (i : ℕ) :
    (slowScheduleGen a).leg (3 * i) = ⟨0, (-1 : ℝ) ^ (i + 1) * a ^ ((i : ℤ) - 2), .fast⟩ := by
  have h1 : (3 * i) % 3 = 0 := by omega
  have h2 : (3 * i) / 3 = i := by omega
  simp [slowScheduleGen, slowLeg, h1, h2]

/-- Slow exploration leg of round `i` in `slowScheduleGen a`. -/
@[simp]
public theorem slowScheduleGen_leg_mod1 (a : ℝ) (i : ℕ) :
    (slowScheduleGen a).leg (3 * i + 1) =
      ⟨(-1 : ℝ) ^ (i + 1) * a ^ ((i : ℤ) - 2), (-1 : ℝ) ^ (i + 1) * a ^ i, .slow⟩ := by
  have h1 : (3 * i + 1) % 3 = 1 := by omega
  have h2 : (3 * i + 1) / 3 = i := by omega
  simp [slowScheduleGen, slowLeg, h1, h2]

/-- Fast return leg of round `i` in `slowScheduleGen a`. -/
@[simp]
public theorem slowScheduleGen_leg_mod2 (a : ℝ) (i : ℕ) :
    (slowScheduleGen a).leg (3 * i + 2) = ⟨(-1 : ℝ) ^ (i + 1) * a ^ i, 0, .fast⟩ := by
  have h1 : (3 * i + 2) % 3 = 2 := by omega
  have h2 : (3 * i + 2) / 3 = i := by omega
  simp [slowScheduleGen, slowLeg, h1, h2]

private lemma zpow_sub_two_eq {a : ℝ} (ha : a ≠ 0) (i : ℕ) :
    a ^ ((i : ℤ) - 2) = a ^ i / a ^ 2 := by
  rw [zpow_sub₀ ha, zpow_natCast, zpow_two]
  ring

private lemma slowScheduleGen_round_duration {a v : ℝ} (ha : 1 < a) (hv : 0 < v) (i : ℕ) :
    legDuration v ((slowScheduleGen a).leg (3 * i)) +
      legDuration v ((slowScheduleGen a).leg (3 * i + 1)) +
      legDuration v ((slowScheduleGen a).leg (3 * i + 2)) =
    a ^ i * ((a ^ 2 * (1 + v) + v - 1) / (a ^ 2 * v)) := by
  have ha0 : 0 < a := by linarith
  have hane : a ≠ 0 := ne_of_gt ha0
  have hvne : v ≠ 0 := ne_of_gt hv
  have hpow : 0 < a ^ i := pow_pos ha0 i
  have ha2 : 1 < a ^ 2 := by nlinarith
  have hprev : a ^ ((i : ℤ) - 2) = a ^ i / a ^ 2 := zpow_sub_two_eq hane i
  have hprev_pos : 0 < a ^ ((i : ℤ) - 2) := by rw [hprev]; positivity
  have hprev_lt : a ^ ((i : ℤ) - 2) < a ^ i := by
    rw [hprev, div_lt_iff₀ (by positivity)]
    nlinarith
  rw [slowScheduleGen_leg_mod0, slowScheduleGen_leg_mod1, slowScheduleGen_leg_mod2,
    legDuration_fast, legDuration_slow, legDuration_fast]
  have habs0 : |(-1 : ℝ) ^ (i + 1) * a ^ ((i : ℤ) - 2) - 0| = a ^ ((i : ℤ) - 2) := by
    rw [sub_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hprev_pos]
  have habs1 : |(-1 : ℝ) ^ (i + 1) * a ^ i - (-1 : ℝ) ^ (i + 1) * a ^ ((i : ℤ) - 2)| =
      a ^ i - a ^ ((i : ℤ) - 2) := by
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by linarith)]
  have habs2 : |0 - (-1 : ℝ) ^ (i + 1) * a ^ i| = a ^ i := by
    rw [zero_sub, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hpow]
  rw [habs0, habs1, habs2, hprev]
  field_simp [hane, hvne]
  ring

/-- Cumulative time elapsed before round `m` begins in `slowScheduleGen a`. -/
public theorem slowScheduleGen_legStartTime_mul3 {a v : ℝ} (ha : 1 < a) (hv : 0 < v) (m : ℕ) :
    legStartTime v (slowScheduleGen a) (3 * m) =
      (a ^ m - 1) * (a ^ 2 * (1 + v) + v - 1) / ((a - 1) * a ^ 2 * v) := by
  have ha1 : a - 1 ≠ 0 := by linarith
  have hane : a ≠ 0 := by linarith
  have hvne : v ≠ 0 := ne_of_gt hv
  induction m with
  | zero => simp
  | succ m ih =>
    have h3 : 3 * (m + 1) = 3 * m + 1 + 1 + 1 := by omega
    rw [h3, legStartTime_succ, legStartTime_succ, legStartTime_succ, ih]
    have hd := slowScheduleGen_round_duration ha hv m
    have hassoc : legStartTime v (slowScheduleGen a) (3 * m) +
        legDuration v ((slowScheduleGen a).leg (3 * m)) +
        legDuration v ((slowScheduleGen a).leg (3 * m + 1)) +
        legDuration v ((slowScheduleGen a).leg (3 * m + 2)) =
        legStartTime v (slowScheduleGen a) (3 * m) +
        (legDuration v ((slowScheduleGen a).leg (3 * m)) +
          legDuration v ((slowScheduleGen a).leg (3 * m + 1)) +
          legDuration v ((slowScheduleGen a).leg (3 * m + 2))) := by ring
    rw [add_assoc, add_assoc, ← add_assoc (legDuration _ _), hd]
    field_simp [ha1, hane, hvne]
    ring

private lemma slow_neg_one_pow_succ (i : ℕ) :
    ((-1 : ℝ) ^ (i + 1) = -1 ∧ Even i) ∨ ((-1 : ℝ) ^ (i + 1) = 1 ∧ Odd i) := by
  rcases Nat.even_or_odd i with hi | hi
  · left; exact ⟨by rw [pow_succ, hi.neg_one_pow]; ring, hi⟩
  · right; exact ⟨by rw [pow_succ, hi.neg_one_pow]; ring, hi⟩

private lemma slow_passes_mod1_iff {a y : ℝ} (ha : 1 < a) (hy : y ≠ 0) (i : ℕ) :
    passesLeg ((slowScheduleGen a).leg (3 * i + 1)) y ↔
      ((-1 : ℝ) ^ (i + 1) * |y| = y) ∧ a ^ ((i : ℤ) - 2) < |y| ∧ |y| ≤ a ^ i := by
  have ha0 : 0 < a := by linarith
  have hane : a ≠ 0 := ne_of_gt ha0
  have hprev : a ^ ((i : ℤ) - 2) = a ^ i / a ^ 2 := zpow_sub_two_eq hane i
  have hprev_pos : 0 < a ^ ((i : ℤ) - 2) := by rw [hprev]; positivity
  have hprev_lt : a ^ ((i : ℤ) - 2) < a ^ i := by
    rw [hprev, div_lt_iff₀ (by positivity)]
    have ha2 : 1 < a ^ 2 := by nlinarith
    have hpow : 0 < a ^ i := pow_pos ha0 i
    nlinarith
  rw [slowScheduleGen_leg_mod1]
  rcases slow_neg_one_pow_succ i with ⟨hs, _⟩ | ⟨hs, _⟩
  · rw [hs, neg_one_mul, neg_one_mul, neg_one_mul, passesLeg_of_ge (by linarith)]
    constructor
    · rintro ⟨h1, h2⟩
      have hneg : y < 0 := by linarith
      rw [abs_of_neg hneg]
      exact ⟨by ring, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      have hneg : y < 0 := by
        have : 0 < |y| := abs_pos.mpr hy
        linarith
      rw [abs_of_neg hneg] at h2 h3
      exact ⟨by linarith, by linarith⟩
  · rw [hs, one_mul, one_mul, one_mul, passesLeg_of_le (by linarith)]
    constructor
    · rintro ⟨h1, h2⟩
      have hpos : 0 < y := by linarith
      rw [abs_of_pos hpos]
      exact ⟨rfl, h1, h2⟩
    · rintro ⟨h1, h2, h3⟩
      have hpos : 0 < y := by
        have : 0 < |y| := abs_pos.mpr hy
        linarith
      rw [abs_of_pos hpos] at h2 h3
      exact ⟨h2, h3⟩

/-- Existence and uniqueness of the slow round `r₀` whose slow exploration leg covers `y`
(`1 ≤ |y|`). -/
private lemma slow_exists_unique_round {a y : ℝ} (ha : 1 < a) (hy : 1 ≤ |y|) :
    ∃ r₀ : ℕ, ((-1 : ℝ) ^ (r₀ + 1) * |y| = y) ∧
      a ^ ((r₀ : ℤ) - 2) < |y| ∧ |y| ≤ a ^ r₀ := by
  have hyne : y ≠ 0 := by rintro rfl; norm_num at hy
  have ha0 : 0 < a := by linarith
  have hane : a ≠ 0 := ne_of_gt ha0
  have hgrow : ∃ n : ℕ, |y| ≤ a ^ n :=
    (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt ha) |y|).exists
  rcases lt_or_gt_of_ne hyne with hyneg | hypos
  · have hex : ∃ m : ℕ, |y| ≤ a ^ (2 * m) := by
      obtain ⟨n, hn⟩ := hgrow
      exact ⟨n, le_trans hn (pow_le_pow_right₀ (le_of_lt ha) (by omega))⟩
    classical
    let m₀ := Nat.find hex
    have hm₀ : |y| ≤ a ^ (2 * m₀) := Nat.find_spec hex
    refine ⟨2 * m₀, ?_, ?_, hm₀⟩
    · rw [pow_succ, (even_two_mul m₀).neg_one_pow, abs_of_neg hyneg]; ring
    · by_cases hm : m₀ = 0
      · rw [hm, mul_zero, zpow_sub_two_eq hane 0, pow_zero]
        have : 1 / a ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
        linarith
      · have hlt : ¬ |y| ≤ a ^ (2 * (m₀ - 1)) := Nat.find_min hex (by omega)
        have hgt : a ^ (2 * (m₀ - 1)) < |y| := lt_of_not_ge hlt
        have heq : ((2 * m₀ : ℕ) : ℤ) - 2 = (2 * (m₀ - 1) : ℕ) := by omega
        rw [heq, zpow_natCast]
        exact hgt
  · have hex : ∃ m : ℕ, |y| ≤ a ^ (2 * m + 1) := by
      obtain ⟨n, hn⟩ := hgrow
      exact ⟨n, le_trans hn (pow_le_pow_right₀ (le_of_lt ha) (by omega))⟩
    classical
    let m₀ := Nat.find hex
    have hm₀ : |y| ≤ a ^ (2 * m₀ + 1) := Nat.find_spec hex
    refine ⟨2 * m₀ + 1, ?_, ?_, hm₀⟩
    · rw [pow_succ, (odd_two_mul_add_one m₀).neg_one_pow, abs_of_pos hypos]; ring
    · by_cases hm : m₀ = 0
      · rw [hm, mul_zero, zero_add, zpow_sub_two_eq hane 1, pow_one]
        have : a / a ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
        linarith
      · have hlt : ¬ |y| ≤ a ^ (2 * (m₀ - 1) + 1) := Nat.find_min hex (by omega)
        have hgt : a ^ (2 * (m₀ - 1) + 1) < |y| := lt_of_not_ge hlt
        have heq : ((2 * m₀ + 1 : ℕ) : ℤ) - 2 = (2 * (m₀ - 1) + 1 : ℕ) := by omega
        rw [heq, zpow_natCast]
        exact hgt

private lemma slow_legDetectProb_zero_eq_zero_of_ne {a y : ℝ} {r₀ k : ℕ}
    (ha : 1 < a) (hy : 1 ≤ |y|)
    (hs : (-1 : ℝ) ^ (r₀ + 1) * |y| = y)
    (hlo : a ^ ((r₀ : ℤ) - 2) < |y|) (hhi : |y| ≤ a ^ r₀)
    (hne : k ≠ 3 * r₀ + 1) :
    legDetectProb 0 (slowScheduleGen a) y k = 0 := by
  have hyne : y ≠ 0 := by rintro rfl; norm_num at hy
  have hypos : 0 < |y| := by linarith
  have ha0 : 0 < a := by linarith
  have hane : a ≠ 0 := ne_of_gt ha0
  have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · have hmode : ((slowScheduleGen a).leg k).mode = .fast := by
      have hk : k = 3 * (k / 3) := by omega
      rw [hk, slowScheduleGen_leg_mod0]
    by_cases hp : passesLeg ((slowScheduleGen a).leg k) y
    · exact legDetectProb_fast_of_passes hmode hp
    · exact legDetectProb_of_not_passes hp
  · have hk : k = 3 * (k / 3) + 1 := by omega
    have hne_i : k / 3 ≠ r₀ := by omega
    refine legDetectProb_of_not_passes ?_
    rw [hk, slow_passes_mod1_iff ha hyne]
    rintro ⟨hsi, hloi, hhii⟩
    have hpar : (k / 3) % 2 = r₀ % 2 := by
      have hseq : (-1 : ℝ) ^ (k / 3 + 1) = (-1 : ℝ) ^ (r₀ + 1) :=
        mul_right_cancel₀ (ne_of_gt hypos) (hsi.trans hs.symm)
      rcases slow_neg_one_pow_succ r₀ with ⟨hr, hre⟩ | ⟨hr, hro⟩ <;>
        rcases slow_neg_one_pow_succ (k / 3) with ⟨hj, hje⟩ | ⟨hj, hjo⟩ <;>
        rw [hr, hj] at hseq
      · simp [Nat.even_iff.mp hre, Nat.even_iff.mp hje]
      · norm_num at hseq
      · norm_num at hseq
      · simp [Nat.odd_iff.mp hro, Nat.odd_iff.mp hjo]
    rcases lt_or_gt_of_ne hne_i with hlt | hgt
    · have hle2 : ((k / 3 : ℕ) : ℤ) ≤ (r₀ : ℤ) - 2 := by omega
      have hpow : a ^ (k / 3) ≤ a ^ ((r₀ : ℤ) - 2) := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ (le_of_lt ha) hle2
      linarith
    · have hle2 : (r₀ : ℤ) ≤ ((k / 3 : ℕ) : ℤ) - 2 := by omega
      have hpow : a ^ r₀ ≤ a ^ (((k / 3 : ℕ) : ℤ) - 2) := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ (le_of_lt ha) hle2
      linarith
  · have hmode : ((slowScheduleGen a).leg k).mode = .fast := by
      have hk : k = 3 * (k / 3) + 2 := by omega
      rw [hk, slowScheduleGen_leg_mod2]
    by_cases hp : passesLeg ((slowScheduleGen a).leg k) y
    · exact legDetectProb_fast_of_passes hmode hp
    · exact legDetectProb_of_not_passes hp

/-- Exact detection time of `slowScheduleGen a` at `p = 0` when `y` is covered in round `r₀`. -/
private lemma slow_expectedDetectionTime_eq {a v y : ℝ} {r₀ : ℕ}
    (ha : 1 < a) (hv : 0 < v) (hy : 1 ≤ |y|)
    (hs : (-1 : ℝ) ^ (r₀ + 1) * |y| = y)
    (hlo : a ^ ((r₀ : ℤ) - 2) < |y|) (hhi : |y| ≤ a ^ r₀) :
    expectedDetectionTime v 0 (slowScheduleGen a) y =
      (a ^ r₀ - 1) * (a ^ 2 * (1 + v) + v - 1) / ((a - 1) * a ^ 2 * v) +
        a ^ ((r₀ : ℤ) - 2) + (|y| - a ^ ((r₀ : ℤ) - 2)) / v := by
  have hyne : y ≠ 0 := by rintro rfl; norm_num at hy
  have ha0 : 0 < a := by linarith
  have hane : a ≠ 0 := ne_of_gt ha0
  have hp_r0 : passesLeg ((slowScheduleGen a).leg (3 * r₀ + 1)) y :=
    (slow_passes_mod1_iff ha hyne r₀).mpr ⟨hs, hlo, hhi⟩
  have h1 : legDetectProb 0 (slowScheduleGen a) y (3 * r₀ + 1) = 1 :=
    legDetectProb_slow_of_passes (by simp) hp_r0
  have hsurv : survivalBefore 0 (slowScheduleGen a) y (3 * r₀ + 1) = 1 :=
    survivalBefore_eq_one_of_forall_zero fun j hj ↦
      slow_legDetectProb_zero_eq_zero_of_ne ha hy hs hlo hhi (by omega)
  rw [expectedDetectionTime_eq_sum_of_one h1, Finset.sum_range_succ]
  have hprev_sum : ∑ k ∈ Finset.range (3 * r₀ + 1),
      detectProbAt 0 (slowScheduleGen a) y k * hitTime v (slowScheduleGen a) y k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [detectProbAt_eq_mul, slow_legDetectProb_zero_eq_zero_of_ne ha hy hs hlo hhi (by omega),
      mul_zero, zero_mul]
  rw [hprev_sum, zero_add, detectProbAt_eq_mul, hsurv, h1, one_mul, one_mul]
  rw [hitTime_eq_add_div, legStartTime_succ, slowScheduleGen_legStartTime_mul3 ha hv,
    slowScheduleGen_leg_mod0, slowScheduleGen_leg_mod1, legDuration_fast, legSpeed_slow]
  have hprev_pos : 0 < a ^ ((r₀ : ℤ) - 2) := by
    rw [zpow_sub_two_eq hane]; positivity
  have habs0 : |(-1 : ℝ) ^ (r₀ + 1) * a ^ ((r₀ : ℤ) - 2) - 0| = a ^ ((r₀ : ℤ) - 2) := by
    rw [sub_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hprev_pos]
  have habs1 : |y - (-1 : ℝ) ^ (r₀ + 1) * a ^ ((r₀ : ℤ) - 2)| = |y| - a ^ ((r₀ : ℤ) - 2) := by
    conv_lhs => rw [← hs]
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by linarith)]
  rw [habs0, habs1]

/-- For every `a > 1` and target `y` with `1 ≤ |y|`, the detection probabilities of
`slowScheduleGen a` at `p = 0` sum to `1`. -/
public theorem slowScheduleGen_hasSum_detectProbAt {a y : ℝ} (ha : 1 < a) (hy : 1 ≤ |y|) :
    HasSum (detectProbAt 0 (slowScheduleGen a) y) 1 := by
  have hyne : y ≠ 0 := by rintro rfl; norm_num at hy
  obtain ⟨r₀, hs, hlo, hhi⟩ := slow_exists_unique_round ha hy
  have hp : passesLeg ((slowScheduleGen a).leg (3 * r₀ + 1)) y :=
    (slow_passes_mod1_iff ha hyne r₀).mpr ⟨hs, hlo, hhi⟩
  exact hasSum_detectProbAt_of_one (legDetectProb_slow_of_passes (by simp) hp)

/-- Upper bound on the competitive ratio of `slowScheduleGen a` for every target with `1 ≤ |y|`. -/
public theorem slowScheduleGen_expectedCompetitiveRatio_le {a v y : ℝ}
    (ha : 1 < a) (hv0 : 0 < v) (hy : 1 ≤ |y|) :
    expectedCompetitiveRatio v 0 (slowScheduleGen a) y ≤ slowGenCR a v := by
  obtain ⟨r₀, hs, hlo, hhi⟩ := slow_exists_unique_round ha hy
  have ha0 : 0 < a := by linarith
  have hane : a ≠ 0 := ne_of_gt ha0
  have ha1 : 0 < a - 1 := by linarith
  have hvne : v ≠ 0 := ne_of_gt hv0
  have hypos : 0 < |y| := by linarith
  have hd0_pos : 0 < a ^ ((r₀ : ℤ) - 2) := by rw [zpow_sub_two_eq hane]; positivity
  have hCpos : 0 < a ^ 2 * (1 + v) + v - 1 := by nlinarith
  have h1v_le : 1 / v ≤ slowGenCR a v := by
    unfold slowGenCR
    rw [div_le_iff₀ hv0]
    have ha1ne : a - 1 ≠ 0 := ne_of_gt ha1
    have : (1 + (a ^ 2 * (1 + v) + v - 1) / ((a - 1) * v)) * v =
        v + (a ^ 2 * (1 + v) + v - 1) / (a - 1) := by field_simp [ha1ne, hvne]
    rw [this]
    have hge : 1 - v ≤ (a ^ 2 * (1 + v) + v - 1) / (a - 1) := by
      rw [le_div_iff₀ ha1]
      nlinarith
    linarith
  rw [expectedCompetitiveRatio_eq_div, slow_expectedDetectionTime_eq ha hv0 hy hs hlo hhi]
  let A : ℝ := (a ^ r₀ - 1) * (a ^ 2 * (1 + v) + v - 1) / ((a - 1) * a ^ 2 * v) +
    a ^ ((r₀ : ℤ) - 2) * (1 - 1 / v)
  have hrew : ((a ^ r₀ - 1) * (a ^ 2 * (1 + v) + v - 1) / ((a - 1) * a ^ 2 * v) +
      a ^ ((r₀ : ℤ) - 2) + (|y| - a ^ ((r₀ : ℤ) - 2)) / v) / |y| = A / |y| + 1 / v := by
    have hyne : |y| ≠ 0 := ne_of_gt hypos
    dsimp only [A]
    field_simp [hyne, hvne]
    ring
  rw [hrew]
  rcases le_or_gt A 0 with hA | hA
  · have : A / |y| ≤ 0 := div_nonpos_of_nonpos_of_nonneg hA (le_of_lt hypos)
    linarith
  · have hle_d0 : A / |y| + 1 / v ≤ A / a ^ ((r₀ : ℤ) - 2) + 1 / v := by
      gcongr
    refine le_trans hle_d0 ?_
    have hsimp : A / a ^ ((r₀ : ℤ) - 2) + 1 / v =
        slowGenCR a v - (a ^ 2 * (1 + v) + v - 1) / (a ^ r₀ * (a - 1) * v) := by
      dsimp only [A]
      unfold slowGenCR
      rw [zpow_sub_two_eq hane]
      have hpow_ne : a ^ r₀ ≠ 0 := ne_of_gt (pow_pos ha0 r₀)
      have ha1ne : a - 1 ≠ 0 := ne_of_gt ha1
      field_simp [hpow_ne, ha1ne, hane, hvne]
      ring
    rw [hsimp]
    have hrem : 0 ≤ (a ^ 2 * (1 + v) + v - 1) / (a ^ r₀ * (a - 1) * v) := by
      have : 0 < a ^ r₀ := pow_pos ha0 r₀
      positivity
    linarith

/-- Exact supremum of the competitive ratio of `slowScheduleGen a` over all targets with
`1 ≤ |y|` equals `slowGenCR a v`. -/
public theorem slowScheduleGen_competitiveRatio_sSup {a v : ℝ}
    (ha : 1 < a) (hv0 : 0 < v) :
    sSup { r : ℝ | ∃ y : ℝ, 1 ≤ |y| ∧ r = expectedCompetitiveRatio v 0 (slowScheduleGen a) y } =
      slowGenCR a v := by
  have ha0 : 0 < a := by linarith
  have hane : a ≠ 0 := ne_of_gt ha0
  have ha1 : 0 < a - 1 := by linarith
  have hvne : v ≠ 0 := ne_of_gt hv0
  have hCpos : 0 < a ^ 2 * (1 + v) + v - 1 := by nlinarith
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨1, by simp, rfl⟩⟩ ?_
    rintro r ⟨y, hy, rfl⟩
    exact slowScheduleGen_expectedCompetitiveRatio_le ha hv0 hy
  · have hbdd : BddAbove { r : ℝ | ∃ y : ℝ, 1 ≤ |y| ∧
        r = expectedCompetitiveRatio v 0 (slowScheduleGen a) y } :=
      ⟨slowGenCR a v, fun r ⟨y, hy, hr⟩ ↦ hr ▸
        slowScheduleGen_expectedCompetitiveRatio_le ha hv0 hy⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let C : ℝ := (a ^ 2 * (1 + v) + v - 1) / ((a - 1) * v)
    have hC_pos : 0 < C := by positivity
    have htend : Filter.Tendsto (fun m : ℕ ↦ C / a ^ (2 * m + 2)) Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun m : ℕ ↦ a ^ (2 * m + 2)) Filter.atTop Filter.atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt ha).comp
          (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩)
      exact tendsto_const_nhds.div_atTop hpow
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (by linarith)
    have hm_bound : C / a ^ (2 * m + 2) < ε / 2 := by
      have h1 := hm m le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
      exact h1
    let K : ℝ := slowGenCR a v
    have hKpos : 0 < K := by unfold K slowGenCR; positivity
    let δ : ℝ := min ((a ^ 2 - 1) / 2) (ε / (2 * K))
    have hδpos : 0 < δ := by
      have ha2 : 0 < a ^ 2 - 1 := by nlinarith
      exact lt_min (by positivity) (by positivity)
    have hδlt : 1 + δ < a ^ 2 := by
      have h1 : δ ≤ (a ^ 2 - 1) / 2 := min_le_left _ _
      have ha2 : 0 < a ^ 2 - 1 := by nlinarith
      linarith
    have hδK : K * δ ≤ ε / 2 := by
      have h1 : δ ≤ ε / (2 * K) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hKpos)
      have hKne : K ≠ 0 := ne_of_gt hKpos
      have : K * (ε / (2 * K)) = ε / 2 := by field_simp [hKne]
      linarith
    let r₀ : ℕ := 2 * m + 2
    let d : ℝ := a ^ (2 * m) * (1 + δ)
    let y : ℝ := -d
    have hpow_pos : 0 < a ^ (2 * m) := pow_pos ha0 _
    have hpow_ge1 : 1 ≤ a ^ (2 * m) := one_le_pow₀ (le_of_lt ha)
    have hd_pos : 0 < d := mul_pos hpow_pos (by linarith)
    have hy_abs : |y| = d := by rw [abs_neg, abs_of_pos hd_pos]
    have hy1 : 1 ≤ |y| := by rw [hy_abs]; nlinarith
    have hr0_sign : (-1 : ℝ) ^ (r₀ + 1) * |y| = y := by
      have hev : Even r₀ := ⟨m + 1, by omega⟩
      rw [pow_succ, hev.neg_one_pow, hy_abs]
      change (-1 : ℝ) * 1 * d = -d |> fun _ ↦ _
      · ring
    have hr0_lo : a ^ ((r₀ : ℤ) - 2) < |y| := by
      have heq : ((r₀ : ℤ) - 2) = (2 * m : ℕ) := by omega
      rw [heq, zpow_natCast, hy_abs]
      dsimp only [d]; nlinarith
    have hr0_hi : |y| ≤ a ^ r₀ := by
      rw [hy_abs]
      dsimp only [d, r₀]
      rw [pow_add]
      exact le_of_lt (mul_lt_mul_of_pos_left hδlt hpow_pos)
    have hcr : expectedCompetitiveRatio v 0 (slowScheduleGen a) y =
        (slowGenCR a v - C / a ^ r₀) / (1 + δ) + (δ / (1 + δ)) * (1 / v) := by
      rw [expectedCompetitiveRatio_eq_div,
        slow_expectedDetectionTime_eq ha hv0 hy1 hr0_sign hr0_lo hr0_hi, hy_abs]
      unfold slowGenCR
      have heq : ((r₀ : ℤ) - 2) = (2 * m : ℕ) := by omega
      rw [heq, zpow_natCast]
      have hdne : d ≠ 0 := ne_of_gt hd_pos
      have h1dne : 1 + δ ≠ 0 := by linarith
      have hpowne : a ^ (2 * m) ≠ 0 := ne_of_gt hpow_pos
      have hpowr0 : a ^ r₀ = a ^ (2 * m) * a ^ 2 := by dsimp only [r₀]; rw [pow_add]
      have ha1ne : a - 1 ≠ 0 := ne_of_gt ha1
      dsimp only [C, d]
      rw [hpowr0]
      field_simp [hdne, h1dne, hpowne, ha1ne, hane, hvne]
      ring
    have hmem : expectedCompetitiveRatio v 0 (slowScheduleGen a) y ≤
        sSup { r : ℝ | ∃ y : ℝ, 1 ≤ |y| ∧
          r = expectedCompetitiveRatio v 0 (slowScheduleGen a) y } :=
      le_csSup hbdd ⟨y, hy1, rfl⟩
    have h1d_pos : 0 < 1 + δ := by linarith
    have htail : 0 ≤ (δ / (1 + δ)) * (1 / v) := by positivity
    have hdiff1 : K - K / (1 + δ) < ε / 2 := by
      have heq : K - K / (1 + δ) = K * δ / (1 + δ) := by
        have hne : 1 + δ ≠ 0 := ne_of_gt h1d_pos
        field_simp [hne]; ring
      rw [heq, div_lt_iff₀ h1d_pos]
      nlinarith
    have hdiff2 : (C / a ^ r₀) / (1 + δ) < ε / 2 := by
      have hle' : (C / a ^ r₀) / (1 + δ) ≤ C / a ^ r₀ :=
        div_le_self (by positivity) (by linarith)
      linarith [hm_bound]
    have hsplit : (K - C / a ^ r₀) / (1 + δ) = K / (1 + δ) - (C / a ^ r₀) / (1 + δ) :=
      sub_div _ _ _
    dsimp only [K] at hdiff1 hsplit
    linarith

/-- Positivity of `slowExpansionRatio v - 1` for `v > 0`. -/
public theorem one_lt_slowExpansionRatio {v : ℝ} (hv : 0 < v) :
    1 < slowExpansionRatio v := by
  unfold slowExpansionRatio
  have hpos : 0 < 2 * v ^ 2 / (v * (1 + v)) := by positivity
  linarith [Real.sqrt_pos.mpr hpos]

/-- Optimality of `slowExpansionRatio v` over all expansion ratios `a > 1`. -/
public theorem slowCR_le_slowGenCR {a v : ℝ} (ha : 1 < a) (hv : 0 < v) :
    slowCR v ≤ slowGenCR a v := by
  have ha1 : 0 < a - 1 := by linarith
  have hvne : v ≠ 0 := ne_of_gt hv
  have ha1ne : a - 1 ≠ 0 := ne_of_gt ha1
  have hrad : 0 ≤ 2 + 2 / v := by positivity
  -- Set `u = a - 1 > 0`. We show `slowGenCR a v - slowCR v = (u*√(1+v) - √(2*v))^2 / (u * v) ≥ 0`.
  have hsq : Real.sqrt (2 + 2 / v) * Real.sqrt (2 + 2 / v) = 2 + 2 / v :=
    Real.mul_self_sqrt hrad
  have hkey : 0 ≤ ((a - 1) * Real.sqrt (1 + v) - Real.sqrt (2 * v)) ^ 2 := sq_nonneg _
  have hprod : Real.sqrt (1 + v) * Real.sqrt (2 * v) = v * Real.sqrt (2 + 2 / v) := by
    have hsq1 : (Real.sqrt (1 + v) * Real.sqrt (2 * v)) ^ 2 = (v * Real.sqrt (2 + 2 / v)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
        Real.sq_sqrt hrad]
      field_simp [hvne]
      ring
    have hnn1 : 0 ≤ Real.sqrt (1 + v) * Real.sqrt (2 * v) := by positivity
    have hnn2 : 0 ≤ v * Real.sqrt (2 + 2 / v) := by positivity
    nlinarith
  have hexp : ((a - 1) * Real.sqrt (1 + v) - Real.sqrt (2 * v)) ^ 2 =
      (a - 1) ^ 2 * (1 + v) - 2 * (a - 1) * v * Real.sqrt (2 + 2 / v) + 2 * v := by
    have hs1 : Real.sqrt (1 + v) ^ 2 = 1 + v := Real.sq_sqrt (by linarith)
    have hs2 : Real.sqrt (2 * v) ^ 2 = 2 * v := Real.sq_sqrt (by linarith)
    calc ((a - 1) * Real.sqrt (1 + v) - Real.sqrt (2 * v)) ^ 2
        = (a - 1) ^ 2 * Real.sqrt (1 + v) ^ 2 -
            2 * (a - 1) * (Real.sqrt (1 + v) * Real.sqrt (2 * v)) + Real.sqrt (2 * v) ^ 2 := by
          ring
      _ = (a - 1) ^ 2 * (1 + v) - 2 * (a - 1) * v * Real.sqrt (2 + 2 / v) + 2 * v := by
          rw [hs1, hs2, hprod]; ring
  have hdiff : slowGenCR a v - slowCR v =
      ((a - 1) ^ 2 * (1 + v) - 2 * (a - 1) * v * Real.sqrt (2 + 2 / v) + 2 * v) /
        ((a - 1) * v) := by
    change (1 + (a ^ 2 * (1 + v) + v - 1) / ((a - 1) * v)) -
      (3 + 2 * Real.sqrt (2 + 2 / v) + 2 / v) = _
    field_simp [ha1ne, hvne]
    ring
  have hge0 : 0 ≤ slowGenCR a v - slowCR v := by
    rw [hdiff, ← hexp]
    exact div_nonneg hkey (by positivity)
  linarith

/-- Substitution identity: `slowGenCR (slowExpansionRatio v) v = slowCR v`. -/
public theorem slowGenCR_slowExpansionRatio {v : ℝ} (hv : 0 < v) :
    slowGenCR (slowExpansionRatio v) v = slowCR v := by
  have hvne : v ≠ 0 := ne_of_gt hv
  have h1v : 0 < 1 + v := by linarith
  have h1vne : 1 + v ≠ 0 := ne_of_gt h1v
  let u := Real.sqrt (2 * v ^ 2 / (v * (1 + v)))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have hu_sq : u ^ 2 = 2 * v / (1 + v) := by
    dsimp only [u]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hvne, h1vne]
  have hu_inv : 2 / u = Real.sqrt (2 + 2 / v) := by
    have hsq1 : (2 / u) ^ 2 = 2 + 2 / v := by
      rw [div_pow, hu_sq]
      field_simp [hvne, h1vne]
      ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / u), hsq1]
  have hu_mul : u * (1 + v) / v = Real.sqrt (2 + 2 / v) := by
    have hsq2 : (u * (1 + v) / v) ^ 2 = 2 + 2 / v := by
      rw [div_pow, mul_pow, hu_sq]
      field_simp [hvne, h1vne]
      ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ u * (1 + v) / v), hsq2]
  have halg : 1 + ((1 + u) ^ 2 * (1 + v) + v - 1) / ((1 + u - 1) * v) =
      3 + (2 / u + u * (1 + v) / v) + 2 / v := by
    have hsub : 1 + u - 1 = u := by ring
    rw [hsub]
    field_simp [hu_ne, hvne]
    ring
  change 1 + ((1 + u) ^ 2 * (1 + v) + v - 1) / ((1 + u - 1) * v) =
    3 + 2 * Real.sqrt (2 + 2 / v) + 2 / v
  rw [halg, hu_inv, hu_mul]
  ring

/-- **Theorem 2 (upper bound, `main.tex:177-224`)**: For every `v > 0` and every target `y`
with `1 ≤ |y|`, Algorithm 2 (`slowSchedule v`) achieves competitive ratio at most
`3 + 2 * √(2 + 2 / v) + 2 / v`. -/
public theorem slowSchedule_expectedCompetitiveRatio_le {v y : ℝ}
    (hv0 : 0 < v) (hy : 1 ≤ |y|) :
    expectedCompetitiveRatio v 0 (slowSchedule v) y ≤ 3 + 2 * Real.sqrt (2 + 2 / v) + 2 / v := by
  change expectedCompetitiveRatio v 0 (slowSchedule v) y ≤ slowCR v
  rw [← slowGenCR_slowExpansionRatio hv0]
  exact slowScheduleGen_expectedCompetitiveRatio_le (one_lt_slowExpansionRatio hv0) hv0 hy

/-- **Theorem 2 (`main.tex:177-224`)**: Algorithm 2 (`slowSchedule v`) has competitive ratio
exactly `3 + 2 * √(2 + 2 / v) + 2 / v` over all targets with `1 ≤ |y|`. -/
public theorem slowSchedule_competitiveRatio_sSup {v : ℝ} (hv0 : 0 < v) :
    sSup { r : ℝ | ∃ y : ℝ, 1 ≤ |y| ∧ r = expectedCompetitiveRatio v 0 (slowSchedule v) y } =
      3 + 2 * Real.sqrt (2 + 2 / v) + 2 / v := by
  change sSup { r : ℝ | ∃ y : ℝ, 1 ≤ |y| ∧ r = expectedCompetitiveRatio v 0 (slowSchedule v) y } =
    slowCR v
  rw [← slowGenCR_slowExpansionRatio hv0]
  exact slowScheduleGen_competitiveRatio_sSup (one_lt_slowExpansionRatio hv0) hv0

/-- Boundary check (`main.tex:226`): when `v = 1`, the competitive ratio of Algorithm 2 equals
`9`, recovering classical cow-path linear search. -/
public theorem slowCR_one : slowCR 1 = 9 := by
  change 3 + 2 * Real.sqrt (2 + 2 / 1) + 2 / 1 = 9
  have h4 : (2 : ℝ) + 2 / 1 = 2 ^ 2 := by norm_num
  rw [h4, Real.sqrt_sq (by norm_num)]
  norm_num

/-! ### Continuous-Time Embedding of Piecewise Search Schedules -/

/-- Velocity of a single leg `ℓ` at slow speed `v`: `+speed` when moving right, `-speed` when
moving left, and `0` on degenerate legs. -/
public noncomputable def legVelocity (v : ℝ) (ℓ : SearchLeg) : ℝ := by
  classical
  exact if ℓ.start < ℓ.finish then legSpeed v ℓ.mode
  else if ℓ.finish < ℓ.start then -legSpeed v ℓ.mode
  else 0

private lemma legVelocity_mul_duration {v : ℝ} (hv : 0 < v) (ℓ : SearchLeg) :
    legVelocity v ℓ * legDuration v ℓ = ℓ.finish - ℓ.start := by
  unfold legVelocity
  rw [legDuration_eq_abs_div]
  classical
  have hsp : 0 < legSpeed v ℓ.mode := legSpeed_pos hv ℓ.mode
  have hsp_ne : legSpeed v ℓ.mode ≠ 0 := ne_of_gt hsp
  split_ifs with h1 h2
  · rw [abs_of_pos (sub_pos.mpr h1)]; field_simp [hsp_ne]
  · rw [abs_of_neg (sub_neg.mpr h2)]; field_simp [hsp_ne]
  · have heq : ℓ.start = ℓ.finish := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    simp [heq]

private lemma abs_legVelocity_le {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) (ℓ : SearchLeg) :
    |legVelocity v ℓ| ≤ 1 ∧ (ℓ.mode = .slow → |legVelocity v ℓ| ≤ v) := by
  unfold legVelocity
  classical
  split_ifs
  · cases hm : ℓ.mode <;> simp [abs_of_pos hv0, hv1]
  · cases hm : ℓ.mode <;> simp [abs_of_pos hv0, hv1]
  · simp [le_of_lt hv0]

/-- Active leg index at time `t > 0` for an unbounded schedule `S`: the unique index `k` with
`legStartTime v S k < t ≤ legStartTime v S (k + 1)`. -/
private noncomputable def activeLegIdx (v : ℝ) (S : SearchSchedule)
    (hunb : ∀ t : ℝ, ∃ k : ℕ, t ≤ legStartTime v S k) (t : ℝ) : ℕ := by
  classical
  exact if 0 < t then Nat.find (hunb t) - 1 else 0

private lemma activeLegIdx_spec {v : ℝ} {S : SearchSchedule}
    (hunb : ∀ t : ℝ, ∃ k : ℕ, t ≤ legStartTime v S k) {t : ℝ} (ht : 0 < t) :
    legStartTime v S (activeLegIdx v S hunb t) < t ∧
      t ≤ legStartTime v S (activeLegIdx v S hunb t + 1) := by
  unfold activeLegIdx
  classical
  simp only [ht, ↓reduceIte]
  set m := Nat.find (hunb t)
  have hm : t ≤ legStartTime v S m := Nat.find_spec (hunb t)
  have hm_pos : 0 < m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this, legStartTime_zero] at hm
    linarith
  have hprev : ¬ t ≤ legStartTime v S (m - 1) := Nat.find_min (hunb t) (by omega)
  have hsucc : m - 1 + 1 = m := by omega
  rw [hsucc]
  exact ⟨lt_of_not_ge hprev, hm⟩

private lemma activeLegIdx_eq_of_mem_Ioc {v : ℝ} (hv : 0 < v) {S : SearchSchedule}
    (hunb : ∀ t : ℝ, ∃ k : ℕ, t ≤ legStartTime v S k) {k : ℕ} {t : ℝ}
    (h1 : legStartTime v S k < t) (h2 : t ≤ legStartTime v S (k + 1)) :
    activeLegIdx v S hunb t = k := by
  have ht : 0 < t := lt_of_le_of_lt (legStartTime_nonneg hv S k) h1
  obtain ⟨ha1, ha2⟩ := activeLegIdx_spec hunb ht
  have hmono := legStartTime_mono hv S
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : legStartTime v S (activeLegIdx v S hunb t + 1) ≤ legStartTime v S k :=
      hmono (by omega)
    linarith
  · have : legStartTime v S (k + 1) ≤ legStartTime v S (activeLegIdx v S hunb t) :=
      hmono (by omega)
    linarith

/-- Canonical embedding of any unbounded `SearchSchedule` into the continuous-time
`VariableSpeedTrajectory v` model, using half-open leg intervals `(t_k, t_{k+1}]`. -/
public noncomputable def scheduleToTrajectory {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1)
    (S : SearchSchedule) (hunb : ∀ t : ℝ, ∃ k : ℕ, t ≤ legStartTime v S k) :
    VariableSpeedTrajectory v where
  vel t := if 0 < t then legVelocity v (S.leg (activeLegIdx v S hunb t)) else 0
  slowTimes := ⋃ (k : ℕ) (_ : (S.leg k).mode = .slow),
    Set.Ioc (legStartTime v S k) (legStartTime v S (k + 1))
  measurable_vel := by
    -- Express `vel` as a piecewise function on the countable measurable partition `(t_k, t_{k+1}]`.
    have hmeas_piece : ∀ k : ℕ, Measurable fun t : ℝ ↦
        (Set.Ioc (legStartTime v S k) (legStartTime v S (k + 1))).indicator
          (fun _ ↦ legVelocity v (S.leg k)) t :=
      fun k ↦ measurable_const.indicator measurableSet_Ioc
    have heq : (fun t : ℝ ↦ if 0 < t then legVelocity v (S.leg (activeLegIdx v S hunb t)) else 0) =
        fun t : ℝ ↦ ∑' k : ℕ,
          (Set.Ioc (legStartTime v S k) (legStartTime v S (k + 1))).indicator
            (fun _ ↦ legVelocity v (S.leg k)) t := by
      ext t
      by_cases ht : 0 < t
      · simp only [ht, ↓reduceIte]
        obtain ⟨h1, h2⟩ := activeLegIdx_spec hunb ht
        set k₀ := activeLegIdx v S hunb t
        symm
        rw [tsum_eq_single k₀]
        · exact Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨h1, h2⟩) _
        · intro k hne
          refine Set.indicator_of_notMem ?_ _
          intro hk
          exact hne (activeLegIdx_eq_of_mem_Ioc hv0 hunb hk.1 hk.2).symm
      · simp only [ht, ↓reduceIte]
        symm
        have hzero : ∀ k : ℕ,
            (Set.Ioc (legStartTime v S k) (legStartTime v S (k + 1))).indicator
              (fun _ ↦ legVelocity v (S.leg k)) t = 0 := fun k ↦
          Set.indicator_of_notMem
            (by intro hk; exact ht (lt_of_le_of_lt (legStartTime_nonneg hv0 S k) hk.1)) _
        simp [hzero]
    rw [heq]
    exact measurable_of_tendsto_metrizable
      (f := fun n t ↦ ∑ k ∈ Finset.range n,
        (Set.Ioc (legStartTime v S k) (legStartTime v S (k + 1))).indicator
          (fun _ ↦ legVelocity v (S.leg k)) t)
      (fun n ↦ Finset.measurable_sum _ fun k _ ↦ hmeas_piece k)
      (tendsto_pi_nhds.mpr fun t ↦ by
        by_cases ht : 0 < t
        · obtain ⟨h1, h2⟩ := activeLegIdx_spec hunb ht
          set k₀ := activeLegIdx v S hunb t
          have hsum : HasSum (fun k : ℕ ↦
              (Set.Ioc (legStartTime v S k) (legStartTime v S (k + 1))).indicator
                (fun _ ↦ legVelocity v (S.leg k)) t)
              (legVelocity v (S.leg k₀)) := by
            rw [← Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨h1, h2⟩)
              (fun _ ↦ legVelocity v (S.leg k₀))]
            refine hasSum_single k₀ fun k hne ↦ Set.indicator_of_notMem ?_ _
            intro hk
            exact hne (activeLegIdx_eq_of_mem_Ioc hv0 hunb hk.1 hk.2).symm
          rw [hsum.tsum_eq]
          exact hsum.tendsto_sum_nat
        · have hzero : ∀ k : ℕ,
              (Set.Ioc (legStartTime v S k) (legStartTime v S (k + 1))).indicator
                (fun _ ↦ legVelocity v (S.leg k)) t = 0 := fun k ↦
            Set.indicator_of_notMem
              (by intro hk; exact ht (lt_of_le_of_lt (legStartTime_nonneg hv0 S k) hk.1)) _
          simp [hzero])
  measurableSet_slowTimes :=
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc
  abs_vel_le_one t _ := by
    split_ifs
    · exact (abs_legVelocity_le hv0 hv1 _).1
    · simp
  abs_vel_le_slow t ht _ := by
    simp only [Set.mem_iUnion] at ht
    obtain ⟨k, hmode, h1, h2⟩ := ht
    have hpos : 0 < t := lt_of_le_of_lt (legStartTime_nonneg hv0 S k) h1
    have hidx : activeLegIdx v S hunb t = k := activeLegIdx_eq_of_mem_Ioc hv0 hunb h1 h2
    simp only [hpos, ↓reduceIte, hidx]
    exact (abs_legVelocity_le hv0 hv1 _).2 hmode

private lemma scheduleToTrajectory_pos_legStart {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1)
    {S : SearchSchedule} (hunb : ∀ t : ℝ, ∃ k : ℕ, t ≤ legStartTime v S k) (k : ℕ) :
    (scheduleToTrajectory hv0 hv1 S hunb).pos (legStartTime v S k) = (S.leg k).start := by
  induction k with
  | zero => simp [S.start_zero]
  | succ k ih =>
    rw [S.continuous_leg k, VariableSpeedTrajectory.pos_eq_integral]
    rw [VariableSpeedTrajectory.pos_eq_integral] at ih
    have hle : legStartTime v S k ≤ legStartTime v S (k + 1) :=
      legStartTime_mono hv0 S (Nat.le_succ k)
    have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        IntervalIntegrable (scheduleToTrajectory hv0 hv1 S hunb).vel volume a b := by
      intro a b ha hab
      refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      refine MeasureTheory.Integrable.mono' (g := fun _ : ℝ ↦ (1 : ℝ))
        (MeasureTheory.integrableOn_const (by simp [Real.volume_Icc])) ?_ ?_
      · exact (scheduleToTrajectory hv0 hv1 S hunb).measurable_vel.aestronglyMeasurable
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs]
        exact (scheduleToTrajectory hv0 hv1 S hunb).abs_vel_le_one t (le_trans ha ht.1)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint 0 _ le_rfl (legStartTime_nonneg hv0 S k))
      (hint _ _ (legStartTime_nonneg hv0 S k) hle), ih]
    have hleg_int : ∫ τ in legStartTime v S k..legStartTime v S (k + 1),
        (scheduleToTrajectory hv0 hv1 S hunb).vel τ =
        legVelocity v (S.leg k) * legDuration v (S.leg k) := by
      have hcongr : ∫ τ in legStartTime v S k..legStartTime v S (k + 1),
          (scheduleToTrajectory hv0 hv1 S hunb).vel τ =
          ∫ _ in legStartTime v S k..legStartTime v S (k + 1), legVelocity v (S.leg k) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with τ hτ
        rw [Set.uIoc_of_le hle] at hτ
        have hpos : 0 < τ := lt_of_le_of_lt (legStartTime_nonneg hv0 S k) hτ.1
        have hidx := activeLegIdx_eq_of_mem_Ioc hv0 hunb hτ.1 hτ.2
        simp [scheduleToTrajectory, hpos, hidx]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, legStartTime_succ,
        add_sub_cancel_left, mul_comm]
    rw [hleg_int, legVelocity_mul_duration hv0]
    ring

/-- Whenever slow leg `k` of an unbounded `SearchSchedule` passes target `y`, the embedded
continuous-time trajectory `scheduleToTrajectory` detects `y` at time `hitTime v S y k`. -/
public theorem scheduleToTrajectory_detected_of_slow {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1)
    {S : SearchSchedule} (hunb : ∀ t : ℝ, ∃ k : ℕ, t ≤ legStartTime v S k)
    {k : ℕ} {y : ℝ} (hmode : (S.leg k).mode = .slow) (hp : passesLeg (S.leg k) y) :
    y ∈ (scheduleToTrajectory hv0 hv1 S hunb).explored (hitTime v S y k) := by
  have hhit_gt : legStartTime v S k < hitTime v S y k := by
    rw [hitTime_eq_add_div]
    have hne : y ≠ (S.leg k).start := by
      rcases (passesLeg_iff _ _).mp hp with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    have habs : 0 < |y - (S.leg k).start| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hsp : 0 < legSpeed v (S.leg k).mode := legSpeed_pos hv0 _
    linarith [div_pos habs hsp]
  have hhit_le : hitTime v S y k ≤ legStartTime v S (k + 1) :=
    hitTime_le_legStartTime_succ hv0 hp
  have hhit_pos : 0 ≤ hitTime v S y k := hitTime_nonneg hv0 S y k
  rw [VariableSpeedTrajectory.mem_explored_iff]
  refine ⟨hitTime v S y k, ?_, hhit_pos, le_rfl, ?_⟩
  · simp only [scheduleToTrajectory, Set.mem_iUnion]
    exact ⟨k, hmode, hhit_gt, hhit_le⟩
  · rw [VariableSpeedTrajectory.pos_eq_integral]
    have hle_k : legStartTime v S k ≤ hitTime v S y k := le_of_lt hhit_gt
    have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        IntervalIntegrable (scheduleToTrajectory hv0 hv1 S hunb).vel volume a b := by
      intro a b ha hab
      refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      refine MeasureTheory.Integrable.mono' (g := fun _ : ℝ ↦ (1 : ℝ))
        (MeasureTheory.integrableOn_const (by simp [Real.volume_Icc])) ?_ ?_
      · exact (scheduleToTrajectory hv0 hv1 S hunb).measurable_vel.aestronglyMeasurable
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs]
        exact (scheduleToTrajectory hv0 hv1 S hunb).abs_vel_le_one t (le_trans ha ht.1)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint 0 _ le_rfl (legStartTime_nonneg hv0 S k))
      (hint _ _ (legStartTime_nonneg hv0 S k) hle_k)]
    have hstart := scheduleToTrajectory_pos_legStart hv0 hv1 hunb k
    rw [VariableSpeedTrajectory.pos_eq_integral] at hstart
    rw [hstart]
    have hcongr : ∫ τ in legStartTime v S k..hitTime v S y k,
        (scheduleToTrajectory hv0 hv1 S hunb).vel τ =
        ∫ _ in legStartTime v S k..hitTime v S y k, legVelocity v (S.leg k) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with τ hτ
      rw [Set.uIoc_of_le hle_k] at hτ
      have hpos : 0 < τ := lt_of_le_of_lt (legStartTime_nonneg hv0 S k) hτ.1
      have hidx := activeLegIdx_eq_of_mem_Ioc hv0 hunb hτ.1 (le_trans hτ.2 hhit_le)
      simp [scheduleToTrajectory, hpos, hidx]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, hitTime_eq_add_div,
      add_sub_cancel_left]
    have hsp_ne : legSpeed v (S.leg k).mode ≠ 0 := ne_of_gt (legSpeed_pos hv0 _)
    unfold legVelocity
    classical
    rcases (passesLeg_iff _ _).mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlt : (S.leg k).start < (S.leg k).finish := lt_of_lt_of_le h1 h2
      simp only [hlt, ↓reduceIte]
      rw [abs_of_pos (sub_pos.mpr h1)]
      field_simp [hsp_ne]
      ring
    · have hlt : (S.leg k).finish < (S.leg k).start := lt_of_le_of_lt h1 h2
      have hnot : ¬ (S.leg k).start < (S.leg k).finish := not_lt.mpr (le_of_lt hlt)
      simp only [hnot, hlt, ↓reduceIte]
      rw [abs_of_neg (sub_neg.mpr h2)]
      field_simp [hsp_ne]
      ring

/-- Unboundedness of cumulative elapsed time in `slowScheduleGen a` for `a > 1`, `v > 0`. -/
public theorem slowScheduleGen_unbounded {a v : ℝ} (ha : 1 < a) (hv : 0 < v) (t : ℝ) :
    ∃ k : ℕ, t ≤ legStartTime v (slowScheduleGen a) k := by
  have ha1 : 0 < a - 1 := by linarith
  have hCpos : 0 < a ^ 2 * (1 + v) + v - 1 := by nlinarith
  have hden : 0 < (a - 1) * a ^ 2 * v := by positivity
  have htend : Filter.Tendsto
      (fun m : ℕ ↦ (a ^ m - 1) * (a ^ 2 * (1 + v) + v - 1) / ((a - 1) * a ^ 2 * v))
      Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ a ^ m - 1) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt ha).atTop_add tendsto_const_nhds
    have h2 := Filter.Tendsto.atTop_mul_const hCpos h1
    exact Filter.Tendsto.atTop_div_const hden h2
  obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp htend t).exists
  exact ⟨3 * m, by rw [slowScheduleGen_legStartTime_mul3 ha hv]; exact hm⟩

/-- The continuous-time `VariableSpeedTrajectory v` executing Algorithm 2 (`slowSchedule v`). -/
public noncomputable def slowAlgorithmTrajectory {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    VariableSpeedTrajectory v :=
  scheduleToTrajectory hv0 hv1 (slowSchedule v)
    (slowScheduleGen_unbounded (one_lt_slowExpansionRatio hv0) hv0)

/-- The continuous-time trajectory of Algorithm 2 (`slowAlgorithmTrajectory`) satisfies
`HasCompetitiveRatio (3 + 2 * √(2 + 2 / v) + 2 / v)` (serving both as the continuous-time form of
Theorem 2 and as the optimality witness matching Theorem 3). -/
public theorem slowAlgorithmTrajectory_hasCompetitiveRatio {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    (slowAlgorithmTrajectory hv0 hv1).HasCompetitiveRatio
      (3 + 2 * Real.sqrt (2 + 2 / v) + 2 / v) := by
  rw [VariableSpeedTrajectory.hasCompetitiveRatio_iff]
  intro y hy
  have ha := one_lt_slowExpansionRatio hv0
  have hyne : y ≠ 0 := by rintro rfl; norm_num at hy
  have hypos : 0 < |y| := by linarith
  obtain ⟨r₀, hs, hlo, hhi⟩ := slow_exists_unique_round ha hy
  have hp : passesLeg ((slowSchedule v).leg (3 * r₀ + 1)) y :=
    (slow_passes_mod1_iff ha hyne r₀).mpr ⟨hs, hlo, hhi⟩
  have hdet := scheduleToTrajectory_detected_of_slow hv0 hv1
    (slowScheduleGen_unbounded ha hv0) (k := 3 * r₀ + 1) (by simp) hp
  refine ⟨hitTime v (slowSchedule v) y (3 * r₀ + 1), hitTime_nonneg hv0 _ _ _, hdet, ?_⟩
  have hcr := slowSchedule_expectedCompetitiveRatio_le hv0 hy
  -- Show `hitTime` equals `expectedDetectionTime`.
  have h1 : legDetectProb 0 (slowSchedule v) y (3 * r₀ + 1) = 1 :=
    legDetectProb_slow_of_passes (by simp [slowSchedule]) hp
  have hsurv : survivalBefore 0 (slowSchedule v) y (3 * r₀ + 1) = 1 :=
    survivalBefore_eq_one_of_forall_zero fun j hj ↦
      slow_legDetectProb_zero_eq_zero_of_ne ha hy hs hlo hhi (by omega)
  have hhit_eq : expectedDetectionTime v 0 (slowSchedule v) y =
      hitTime v (slowSchedule v) y (3 * r₀ + 1) := by
    rw [expectedDetectionTime_eq_sum_of_one h1, Finset.sum_range_succ]
    have hprev_sum : ∑ k ∈ Finset.range (3 * r₀ + 1),
        detectProbAt 0 (slowSchedule v) y k * hitTime v (slowSchedule v) y k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hk_zero : legDetectProb 0 (slowSchedule v) y k = 0 :=
        slow_legDetectProb_zero_eq_zero_of_ne ha hy hs hlo hhi (by omega)
      rw [detectProbAt_eq_mul, hk_zero, mul_zero, zero_mul]
    rw [hprev_sum, zero_add, detectProbAt_eq_mul, hsurv, h1, one_mul, one_mul]
  rw [expectedCompetitiveRatio_eq_div, hhit_eq, div_le_iff₀ hypos] at hcr
  exact hcr

/-- Non-vacuity witness for Theorem 2 at `v = 1/2`: `slowCR (1/2) = 7 + 2 * √6`, and the
trajectory detects every target `|y| ≥ 1` within `(7 + 2 * √6) * |y|`. -/
public theorem slowSchedule_nonvacuity_witness :
    (slowAlgorithmTrajectory (v := 1 / 2) (by norm_num) (by norm_num)).HasCompetitiveRatio
      (7 + 2 * Real.sqrt 6) := by
  have h := slowAlgorithmTrajectory_hasCompetitiveRatio (v := 1 / 2) (by norm_num) (by norm_num)
  have heq : 3 + 2 * Real.sqrt (2 + 2 / (1 / 2 : ℝ)) + 2 / (1 / 2 : ℝ) =
      7 + 2 * Real.sqrt 6 := by
    have : (2 : ℝ) + 2 / (1 / 2) = 6 := by norm_num
    rw [this]; ring
  rwa [heq] at h

end

end Papers.arxiv_2505_09429
