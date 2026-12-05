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
public import Papers.arxiv_2505_09429.SlowOnly

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Hybrid Approach (Section 5.2, Algorithm 3, Theorem 4)

Formalization of Section 5.2 (`main.tex:326-436`, Algorithm 3 `\label{alg:hybrid}`, Theorem 4) of
arXiv:2505.09429 (*Linear Search with Probabilistic Detection and Variable Speeds*, Jared Coleman
and Oscar Morales-Ponce).

Algorithm 3 extends Algorithm 2 by adding a fast scout-ahead segment of fraction `b ∈ [0, 1]`
beyond each round's slow-exploration boundary `a^i` toward `a^(i+2)` before returning to the
origin. We prove the exact reduction to Algorithm 2 at `b = 0`, the exact expected competitive
ratio `max (hybridCR1 a b v) (hybridCR2 a b v p)` over the proof's regime `a < |y|` (all targets
in rounds `i + 2` with `i ≥ 0`), and a concrete round-1 boundary witness on the unrestricted
domain `1 ≤ |y|`.

## Main definitions

- `hybridCR1`, `hybridCR2`: the two branch competitive-ratio expressions of Theorem 4
  (`main.tex:356-363`).
- `hybridLeg`, `hybridSchedule`: Algorithm 3 (`\label{alg:hybrid}`, Hybrid Approach).

## Main results

- `hybridCR_at_zero` and `hybridSchedule_zero_eq_slow`: exact reduction of Algorithm 3 to
  Algorithm 2 at `b = 0`.
- `hybridCR1_le_hybridCR2_at_one`: dominance of `hybridCR2` at `b = 1`.
- `hybridSchedule_hasSum_detectProbAt`: total detection probability equals `1`.
- `hybridSchedule_expectedCompetitiveRatio_le` and `hybridSchedule_competitiveRatio_sSup`
  (Theorem 4): exact expected competitive ratio `max (hybridCR1 a b v) (hybridCR2 a b v p)` over
  all targets `y` with `a < |y|` (all rounds `i + 2`, `i ≥ 0`).
- `hybrid_round1_exceeds_asymptotic_cr`: concrete witness at `a = 3, b = 1/2, v = 1/2, p = 4/5,
  y = 1` where the round-1 ratio `113 / 9` exceeds `max CR₁ CR₂ = 58 / 5`.
-/

namespace Papers.arxiv_2505_09429

public section

/-- Branch 1 competitive ratio `CR₁` of Algorithm 3 (`main.tex:356`). -/
public noncomputable def hybridCR1 (a b v : ℝ) : ℝ :=
  (1 / ((a ^ 2 - 1) * b + 1)) *
    ((a ^ 2 - 1) * b / v +
      a ^ 2 * (a ^ 2 * (2 * (a ^ 2 - 1) * b * v + v + 1) + v - 1) / ((a - 1) * a ^ 2 * v) + 1)

/-- Branch 2 competitive ratio `CR₂` of Algorithm 3 (`main.tex:360-363`). -/
public noncomputable def hybridCR2 (a b v p : ℝ) : ℝ :=
  (a + 1) *
    (2 * a ^ 2 * b * (p - 1) ^ 2 +
      a * (1 / (a - 1) - 2 * b * (p - 1) * p) +
      (p - 2) * p * (v - 1) / (a * v) +
      p * (2 * b + p - 2) +
      (p - 1) ^ 2 / v)

/-- The `k`-th motion leg of Algorithm 3 (`\label{alg:hybrid}`, Hybrid Approach) with expansion
ratio `a` and scout-ahead ratio `b`: round `i = k / 4` executes
1. fast transit `0 → (-1)^(i+1) * a^(i-2)` (`k % 4 = 0`),
2. slow exploration `(-1)^(i+1) * a^(i-2) → (-1)^(i+1) * a^i` (`k % 4 = 1`),
3. fast scout-ahead `(-1)^(i+1) * a^i → (-1)^(i+1) * (a^i + b * (a^(i+2) - a^i))` (`k % 4 = 2`),
4. fast return to `0` (`k % 4 = 3`). -/
public noncomputable def hybridLeg (a b : ℝ) (k : ℕ) : SearchLeg :=
  let i := k / 4
  let sgn := (-1 : ℝ) ^ (i + 1)
  let prev := sgn * a ^ ((i : ℤ) - 2)
  let curr := sgn * a ^ i
  let scout := sgn * (a ^ i + b * (a ^ (i + 2) - a ^ i))
  match k % 4 with
  | 0 => ⟨0, prev, .fast⟩
  | 1 => ⟨prev, curr, .slow⟩
  | 2 => ⟨curr, scout, .fast⟩
  | _ => ⟨scout, 0, .fast⟩

/-- Algorithm 3 (`\label{alg:hybrid}`, Hybrid Approach) with expansion ratio `a` and scout-ahead
ratio `b`. -/
public noncomputable def hybridSchedule (a b : ℝ) : SearchSchedule where
  leg := hybridLeg a b
  start_zero := by simp [hybridLeg]
  continuous_leg k := by
    unfold hybridLeg
    have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hm with h0 | h1 | h2 | h3
    · have h1' : (k + 1) % 4 = 1 := by omega
      have hd : (k + 1) / 4 = k / 4 := by omega
      simp [h0, h1', hd]
    · have h2' : (k + 1) % 4 = 2 := by omega
      have hd : (k + 1) / 4 = k / 4 := by omega
      simp [h1, h2', hd]
    · have h3' : (k + 1) % 4 = 3 := by omega
      have hd : (k + 1) / 4 = k / 4 := by omega
      simp [h2, h3', hd]
    · have h0' : (k + 1) % 4 = 0 := by omega
      simp [h3, h0']

/-- Fast transit leg of round `i` in `hybridSchedule a b`. -/
@[simp]
public theorem hybridSchedule_leg_mod0 (a b : ℝ) (i : ℕ) :
    (hybridSchedule a b).leg (4 * i) = ⟨0, (-1 : ℝ) ^ (i + 1) * a ^ ((i : ℤ) - 2), .fast⟩ := by
  have h1 : (4 * i) % 4 = 0 := by omega
  have h2 : (4 * i) / 4 = i := by omega
  simp [hybridSchedule, hybridLeg, h1, h2]

/-- Slow exploration leg of round `i` in `hybridSchedule a b`. -/
@[simp]
public theorem hybridSchedule_leg_mod1 (a b : ℝ) (i : ℕ) :
    (hybridSchedule a b).leg (4 * i + 1) =
      ⟨(-1 : ℝ) ^ (i + 1) * a ^ ((i : ℤ) - 2), (-1 : ℝ) ^ (i + 1) * a ^ i, .slow⟩ := by
  have h1 : (4 * i + 1) % 4 = 1 := by omega
  have h2 : (4 * i + 1) / 4 = i := by omega
  simp [hybridSchedule, hybridLeg, h1, h2]

/-- Fast scout-ahead leg of round `i` in `hybridSchedule a b`. -/
@[simp]
public theorem hybridSchedule_leg_mod2 (a b : ℝ) (i : ℕ) :
    (hybridSchedule a b).leg (4 * i + 2) =
      ⟨(-1 : ℝ) ^ (i + 1) * a ^ i,
        (-1 : ℝ) ^ (i + 1) * (a ^ i + b * (a ^ (i + 2) - a ^ i)), .fast⟩ := by
  have h1 : (4 * i + 2) % 4 = 2 := by omega
  have h2 : (4 * i + 2) / 4 = i := by omega
  simp [hybridSchedule, hybridLeg, h1, h2]

/-- Fast return leg of round `i` in `hybridSchedule a b`. -/
@[simp]
public theorem hybridSchedule_leg_mod3 (a b : ℝ) (i : ℕ) :
    (hybridSchedule a b).leg (4 * i + 3) =
      ⟨(-1 : ℝ) ^ (i + 1) * (a ^ i + b * (a ^ (i + 2) - a ^ i)), 0, .fast⟩ := by
  have h1 : (4 * i + 3) % 4 = 3 := by omega
  have h2 : (4 * i + 3) / 4 = i := by omega
  simp [hybridSchedule, hybridLeg, h1, h2]

/-- Normalized round-time constant `C_hyb` of Algorithm 3 so that round `i` has duration
`a ^ i * C_hyb / a ^ 2`. -/
public noncomputable abbrev hybRoundConst (a b v : ℝ) : ℝ :=
  (a ^ 2 * (2 * (a ^ 2 - 1) * b * v + v + 1) + v - 1) / v

private lemma hybRoundConst_pos {a b v : ℝ} (ha : 1 < a) (hb0 : 0 ≤ b) (hv0 : 0 < v) :
    0 < hybRoundConst a b v := by
  unfold hybRoundConst
  have ha2 : 0 < a ^ 2 - 1 := by nlinarith
  have hterm : 0 ≤ 2 * (a ^ 2 - 1) * b * v := by positivity
  have ha2_pos : 0 < a ^ 2 := by nlinarith
  have hnum : 0 < a ^ 2 * (2 * (a ^ 2 - 1) * b * v + v + 1) + v - 1 := by
    nlinarith [mul_nonneg (le_of_lt ha2_pos) hterm]
  exact div_pos hnum hv0

private lemma abs_neg_one_pow_mul (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(-1 : ℝ) ^ n * x| = x := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hx]

private lemma hybridSchedule_round_duration {a b v : ℝ}
    (ha : 1 < a) (hb0 : 0 ≤ b) (hv0 : 0 < v) (i : ℕ) :
    legDuration v ((hybridSchedule a b).leg (4 * i)) +
      legDuration v ((hybridSchedule a b).leg (4 * i + 1)) +
      legDuration v ((hybridSchedule a b).leg (4 * i + 2)) +
      legDuration v ((hybridSchedule a b).leg (4 * i + 3)) =
    a ^ i * hybRoundConst a b v / a ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hane : a ≠ 0 := ne_of_gt ha0
  have hvne : v ≠ 0 := ne_of_gt hv0
  have hpow : 0 < a ^ i := pow_pos ha0 i
  have ha2 : 1 < a ^ 2 := by nlinarith
  have hprev : a ^ ((i : ℤ) - 2) = a ^ i / a ^ 2 := by
    rw [zpow_sub₀ hane, zpow_natCast, zpow_two]; ring
  have hprev_pos : 0 < a ^ ((i : ℤ) - 2) := by rw [hprev]; positivity
  have hprev_lt : a ^ ((i : ℤ) - 2) < a ^ i := by
    rw [hprev, div_lt_iff₀ (by positivity)]; nlinarith
  have hpow2 : a ^ (i + 2) = a ^ i * a ^ 2 := pow_add a i 2
  have hdiff_nn : 0 ≤ a ^ (i + 2) - a ^ i := by rw [hpow2]; nlinarith
  have hscout_nn : 0 ≤ b * (a ^ (i + 2) - a ^ i) := mul_nonneg hb0 hdiff_nn
  rw [hybridSchedule_leg_mod0, hybridSchedule_leg_mod1, hybridSchedule_leg_mod2,
    hybridSchedule_leg_mod3, legDuration_fast, legDuration_slow, legDuration_fast,
    legDuration_fast, sub_zero, zero_sub, abs_neg, ← mul_sub, ← mul_sub,
    add_sub_cancel_left, abs_neg_one_pow_mul _ (le_of_lt hprev_pos),
    abs_neg_one_pow_mul _ (by linarith : 0 ≤ a ^ i - a ^ ((i : ℤ) - 2)),
    abs_neg_one_pow_mul _ hscout_nn,
    abs_neg_one_pow_mul _ (by linarith : 0 ≤ a ^ i + b * (a ^ (i + 2) - a ^ i)), hprev, hpow2]
  unfold hybRoundConst
  field_simp [hane, hvne]
  ring

/-- Cumulative elapsed time before round `m` begins in `hybridSchedule a b`. -/
public theorem hybridSchedule_legStartTime_mul4 {a b v : ℝ}
    (ha : 1 < a) (hb0 : 0 ≤ b) (hv0 : 0 < v) (m : ℕ) :
    legStartTime v (hybridSchedule a b) (4 * m) =
      (a ^ m - 1) * hybRoundConst a b v / ((a - 1) * a ^ 2) := by
  have ha1 : a - 1 ≠ 0 := by linarith
  have hane : a ≠ 0 := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    have h4 : 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 := by omega
    rw [h4, legStartTime_succ, legStartTime_succ, legStartTime_succ, legStartTime_succ, ih]
    have hd := hybridSchedule_round_duration ha hb0 hv0 m
    have hreassoc : (a ^ m - 1) * hybRoundConst a b v / ((a - 1) * a ^ 2) +
        legDuration v ((hybridSchedule a b).leg (4 * m)) +
        legDuration v ((hybridSchedule a b).leg (4 * m + 1)) +
        legDuration v ((hybridSchedule a b).leg (4 * m + 2)) +
        legDuration v ((hybridSchedule a b).leg (4 * m + 3)) =
        (a ^ m - 1) * hybRoundConst a b v / ((a - 1) * a ^ 2) +
        (legDuration v ((hybridSchedule a b).leg (4 * m)) +
          legDuration v ((hybridSchedule a b).leg (4 * m + 1)) +
          legDuration v ((hybridSchedule a b).leg (4 * m + 2)) +
          legDuration v ((hybridSchedule a b).leg (4 * m + 3))) := by ring
    rw [hreassoc, hd]
    field_simp [ha1, hane]
    ring

/-- Convex-combination decomposition of `hybridCR2`: `hybridCR2 a b v p` equals
`p * tOutLim + p * (1 - p) * tInLim + (1 - p) ^ 2 * tSlowLim`. -/
private lemma hybridCR2_eq_convex {a b v p : ℝ} (ha : 1 < a) (hv0 : 0 < v) :
    let C := hybRoundConst a b v
    let tOut := C / (a ^ 2 * (a - 1)) + 1 / a ^ 2 + (1 - 1 / a ^ 2) / v
    let tIn := C / (a * (a - 1)) - 1
    let tSlow := C / (a - 1) + 1
    hybridCR2 a b v p = p * tOut + p * (1 - p) * tIn + (1 - p) ^ 2 * tSlow := by
  have ha1 : a - 1 ≠ 0 := by linarith
  have hane : a ≠ 0 := by linarith
  have hvne : v ≠ 0 := ne_of_gt hv0
  unfold hybridCR2 hybRoundConst
  dsimp only
  field_simp [ha1, hane, hvne]
  ring

/-- Simplified form of `hybridCR1` in terms of `hybRoundConst`. -/
private lemma hybridCR1_eq {a b v : ℝ} (ha : 1 < a) (hb0 : 0 ≤ b) (hv0 : 0 < v) :
    hybridCR1 a b v =
      ((a ^ 2 - 1) * b / v + hybRoundConst a b v / (a - 1) + 1) / ((a ^ 2 - 1) * b + 1) := by
  have ha1 : a - 1 ≠ 0 := by linarith
  have hane : a ≠ 0 := by linarith
  have hvne : v ≠ 0 := ne_of_gt hv0
  have ha2 : 0 < a ^ 2 - 1 := by nlinarith
  have hden : (a ^ 2 - 1) * b + 1 ≠ 0 := ne_of_gt (by positivity)
  unfold hybridCR1 hybRoundConst
  field_simp [ha1, hane, hvne, hden]

/-- At `b = 0`, `hybridCR1 a 0 v = slowGenCR a v` and `hybridCR2 a 0 v p ≤ hybridCR1 a 0 v`
(`main.tex:348-349`). -/
public theorem hybridCR_at_zero {a v p : ℝ} (ha : 1 < a) (hv0 : 0 < v)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    hybridCR1 a 0 v = slowGenCR a v ∧ hybridCR2 a 0 v p ≤ hybridCR1 a 0 v := by
  have ha1 : 0 < a - 1 := by linarith
  have hane : a ≠ 0 := by linarith
  have hvne : v ≠ 0 := ne_of_gt hv0
  have hcr1 : hybridCR1 a 0 v = slowGenCR a v := by
    rw [hybridCR1_eq ha le_rfl hv0]
    change ((a ^ 2 - 1) * 0 / v + hybRoundConst a 0 v / (a - 1) + 1) / ((a ^ 2 - 1) * 0 + 1) =
      1 + (a ^ 2 * (1 + v) + v - 1) / ((a - 1) * v)
    unfold hybRoundConst
    have ha1ne : a - 1 ≠ 0 := ne_of_gt ha1
    field_simp [ha1ne, hvne]
    ring
  refine ⟨hcr1, ?_⟩
  rw [hybridCR2_eq_convex ha hv0, hybridCR1_eq ha le_rfl hv0]
  set C := hybRoundConst a 0 v
  have hCpos : 0 < C := hybRoundConst_pos ha le_rfl hv0
  have htIn_eq : C / (a * (a - 1)) - 1 =
      C / (a ^ 2 * (a - 1)) + 1 / a ^ 2 + (1 - 1 / a ^ 2) / v := by
    dsimp only [C]; unfold hybRoundConst
    have ha1ne : a - 1 ≠ 0 := ne_of_gt ha1
    field_simp [ha1ne, hane, hvne]
    ring
  have htIn_le : C / (a * (a - 1)) - 1 ≤ C / (a - 1) + 1 := by
    have hle : C / (a * (a - 1)) ≤ C / (a - 1) := by
      rw [div_le_div_iff₀ (mul_pos (by linarith) ha1) ha1]
      have : C * (a - 1) ≤ C * (a * (a - 1)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (le_of_lt hCpos)
      linarith
    linarith
  have hcr1_simp : ((a ^ 2 - 1) * 0 / v + C / (a - 1) + 1) / ((a ^ 2 - 1) * 0 + 1) =
      C / (a - 1) + 1 := by ring
  rw [hcr1_simp, ← htIn_eq]
  have h1p : 0 ≤ 1 - p := by linarith
  have hdiff_nn : 0 ≤ (C / (a - 1) + 1) - (C / (a * (a - 1)) - 1) := by linarith
  have hid : (C / (a - 1) + 1) -
      (p * (C / (a * (a - 1)) - 1) + p * (1 - p) * (C / (a * (a - 1)) - 1) +
        (1 - p) ^ 2 * (C / (a - 1) + 1)) =
      (p + p * (1 - p)) * ((C / (a - 1) + 1) - (C / (a * (a - 1)) - 1)) := by ring
  have hnn : 0 ≤ (p + p * (1 - p)) * ((C / (a - 1) + 1) - (C / (a * (a - 1)) - 1)) := by
    positivity
  linarith

/-- At `b = 1`, `hybridCR1 a 1 v ≤ hybridCR2 a 1 v p` for all `a > 1`, `v > 0`, `p ∈ [0, 1]`. -/
public theorem hybridCR1_le_hybridCR2_at_one {a v p : ℝ} (ha : 1 < a) (hv0 : 0 < v)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    hybridCR1 a 1 v ≤ hybridCR2 a 1 v p := by
  have ha1 : 0 < a - 1 := by linarith
  have ha1ne : a - 1 ≠ 0 := ne_of_gt ha1
  have hane : a ≠ 0 := by linarith
  have hvne : v ≠ 0 := ne_of_gt hv0
  rw [hybridCR1_eq ha zero_le_one hv0, hybridCR2_eq_convex ha hv0]
  set C := hybRoundConst a 1 v
  have hCpos : 0 < C := hybRoundConst_pos ha zero_le_one hv0
  set tOut := C / (a ^ 2 * (a - 1)) + 1 / a ^ 2 + (1 - 1 / a ^ 2) / v
  set tIn := C / (a * (a - 1)) - 1
  set tSlow := C / (a - 1) + 1
  have hcr1_eq : ((a ^ 2 - 1) * 1 / v + C / (a - 1) + 1) / ((a ^ 2 - 1) * 1 + 1) = tOut := by
    dsimp only [tOut]
    have hden : (a ^ 2 - 1) * 1 + 1 = a ^ 2 := by ring
    rw [hden]
    field_simp [ha1ne, hane, hvne]
    ring
  have htOut_le_tIn : tOut ≤ tIn := by
    have hdiff : tIn - tOut = 2 * (a ^ 2 - 1) := by
      dsimp only [tIn, tOut, C]; unfold hybRoundConst
      field_simp [ha1ne, hane, hvne]
      ring
    nlinarith
  have htIn_le_tSlow : tIn ≤ tSlow := by
    dsimp only [tIn, tSlow]
    have : C / (a * (a - 1)) ≤ C / (a - 1) := by
      rw [div_le_div_iff₀ (mul_pos (by linarith) ha1) ha1]
      have : C * (a - 1) ≤ C * (a * (a - 1)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (le_of_lt hCpos)
      linarith
    linarith
  rw [hcr1_eq]
  have h1p : 0 ≤ 1 - p := by linarith
  have hid : (p * tOut + p * (1 - p) * tIn + (1 - p) ^ 2 * tSlow) - tOut =
      p * (1 - p) * (tIn - tOut) + (1 - p) ^ 2 * (tSlow - tOut) := by ring
  have h1 : 0 ≤ tIn - tOut := by linarith
  have h2 : 0 ≤ tSlow - tOut := by linarith
  have hnn : 0 ≤ p * (1 - p) * (tIn - tOut) + (1 - p) ^ 2 * (tSlow - tOut) := by positivity
  linarith

private lemma passesLeg_abs_sign_bounds {L : SearchLeg} {y : ℝ} (hyne : y ≠ 0)
    (hp : passesLeg L y) :
    |y| ≤ max |L.start| |L.finish| ∧
      (0 ≤ L.start → 0 ≤ L.finish → 0 < y) ∧
      (L.start ≤ 0 → L.finish ≤ 0 → y < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases (passesLeg_iff _ _).mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_le]
      exact ⟨by linarith [neg_abs_le L.start, le_max_left (|L.start|) (|L.finish|)],
        by linarith [le_abs_self L.finish, le_max_right (|L.start|) (|L.finish|)]⟩
    · rw [abs_le]
      exact ⟨by linarith [neg_abs_le L.finish, le_max_right (|L.start|) (|L.finish|)],
        by linarith [le_abs_self L.start, le_max_left (|L.start|) (|L.finish|)]⟩
  · intro h1 h2
    rcases (passesLeg_iff _ _).mp hp with ⟨ha', _⟩ | ⟨hb', _⟩
    · linarith
    · exact lt_of_le_of_ne (by linarith) hyne.symm
  · intro h1 h2
    rcases (passesLeg_iff _ _).mp hp with ⟨_, hb'⟩ | ⟨_, ha'⟩
    · exact lt_of_le_of_ne (by linarith) hyne
    · linarith

private lemma hybrid_exists_round_of_ge_one {a y : ℝ} (ha : 1 < a) (hy : 1 ≤ |y|) :
    ∃ r₀ : ℕ, ((-1 : ℝ) ^ (r₀ + 1) * |y| = y) ∧ a ^ ((r₀ : ℤ) - 2) < |y| ∧ |y| ≤ a ^ r₀ := by
  have hyne : y ≠ 0 := by rintro rfl; norm_num at hy
  have hane : a ≠ 0 := by linarith
  have hgrow : ∃ n : ℕ, |y| ≤ a ^ n :=
    (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt ha) |y|).exists
  rcases lt_or_gt_of_ne hyne with hyneg | hypos'
  · have hex : ∃ m : ℕ, |y| ≤ a ^ (2 * m) := by
      obtain ⟨n, hn⟩ := hgrow
      exact ⟨n, le_trans hn (pow_le_pow_right₀ (le_of_lt ha) (by omega))⟩
    classical
    let m₀ := Nat.find hex
    have hm₀ : |y| ≤ a ^ (2 * m₀) := Nat.find_spec hex
    refine ⟨2 * m₀, ?_, ?_, hm₀⟩
    · rw [pow_succ, (even_two_mul m₀).neg_one_pow, abs_of_neg hyneg]; ring
    · by_cases hm : m₀ = 0
      · rw [hm, mul_zero, zpow_sub₀ hane, zpow_natCast, pow_zero, zpow_two]
        have : 1 / (a * a) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
        linarith
      · have hlt : ¬ |y| ≤ a ^ (2 * (m₀ - 1)) := Nat.find_min hex (by omega)
        have heq : ((2 * m₀ : ℕ) : ℤ) - 2 = (2 * (m₀ - 1) : ℕ) := by omega
        rw [heq, zpow_natCast]; exact lt_of_not_ge hlt
  · have hex : ∃ m : ℕ, |y| ≤ a ^ (2 * m + 1) := by
      obtain ⟨n, hn⟩ := hgrow
      exact ⟨n, le_trans hn (pow_le_pow_right₀ (le_of_lt ha) (by omega))⟩
    classical
    let m₀ := Nat.find hex
    have hm₀ : |y| ≤ a ^ (2 * m₀ + 1) := Nat.find_spec hex
    refine ⟨2 * m₀ + 1, ?_, ?_, hm₀⟩
    · rw [pow_succ, (odd_two_mul_add_one m₀).neg_one_pow, abs_of_pos hypos']; ring
    · by_cases hm : m₀ = 0
      · rw [hm, mul_zero, zero_add, zpow_sub₀ hane, zpow_natCast, pow_one, zpow_two]
        have : a / (a * a) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
        linarith
      · have hlt : ¬ |y| ≤ a ^ (2 * (m₀ - 1) + 1) := Nat.find_min hex (by omega)
        have heq : ((2 * m₀ + 1 : ℕ) : ℤ) - 2 = (2 * (m₀ - 1) + 1 : ℕ) := by omega
        rw [heq, zpow_natCast]; exact lt_of_not_ge hlt

private lemma hybrid_leg_sign_parity {a b y : ℝ} {r₀ k : ℕ}
    (ha : 1 < a) (hb0 : 0 ≤ b) (hyne : y ≠ 0)
    (hs : (-1 : ℝ) ^ (r₀ + 1) * |y| = y)
    (hp : passesLeg ((hybridSchedule a b).leg k) y) :
    (k / 4) % 2 = r₀ % 2 := by
  set r := k / 4
  have ha0 : 0 < a := by linarith
  have hane : a ≠ 0 := ne_of_gt ha0
  have hypos : 0 < |y| := abs_pos.mpr hyne
  have hprev_pos : 0 < a ^ ((r : ℤ) - 2) := by
    rw [zpow_sub₀ hane, zpow_natCast, zpow_two]; positivity
  have hcurr_pos : 0 < a ^ r := pow_pos ha0 r
  have hpow2 : a ^ (r + 2) = a ^ r * a ^ 2 := pow_add a r 2
  have hdiff_r : 0 ≤ a ^ (r + 2) - a ^ r := by
    rw [hpow2]; have := le_mul_of_one_le_right (le_of_lt hcurr_pos) (show 1 ≤ a ^ 2 by nlinarith)
    linarith
  have hscout_pos : 0 < a ^ r + b * (a ^ (r + 2) - a ^ r) := by
    linarith [mul_nonneg hb0 hdiff_r]
  have hbd := passesLeg_abs_sign_bounds hyne hp
  have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  have hleg_sign : ((-1 : ℝ) ^ (r + 1) = -1 → y < 0) ∧ ((-1 : ℝ) ^ (r + 1) = 1 → 0 < y) := by
    rcases hm with h0 | h1 | h2 | h3
    · have hk' : k = 4 * r := by omega
      rw [hk', hybridSchedule_leg_mod0] at hbd
      exact ⟨fun h ↦ hbd.2.2 le_rfl (by rw [h]; linarith),
        fun h ↦ hbd.2.1 le_rfl (by rw [h]; linarith)⟩
    · have hk' : k = 4 * r + 1 := by omega
      rw [hk', hybridSchedule_leg_mod1] at hbd
      exact ⟨fun h ↦ hbd.2.2 (by rw [h]; linarith) (by rw [h]; linarith),
        fun h ↦ hbd.2.1 (by rw [h]; linarith) (by rw [h]; linarith)⟩
    · have hk' : k = 4 * r + 2 := by omega
      rw [hk', hybridSchedule_leg_mod2] at hbd
      exact ⟨fun h ↦ hbd.2.2 (by rw [h]; linarith) (by rw [h]; linarith),
        fun h ↦ hbd.2.1 (by rw [h]; linarith) (by rw [h]; linarith)⟩
    · have hk' : k = 4 * r + 3 := by omega
      rw [hk', hybridSchedule_leg_mod3] at hbd
      exact ⟨fun h ↦ hbd.2.2 (by rw [h]; linarith) le_rfl,
        fun h ↦ hbd.2.1 (by rw [h]; linarith) le_rfl⟩
  rcases Nat.even_or_odd r₀ with hr0 | hr0 <;> rcases Nat.even_or_odd r with hr | hr
  · simp [Nat.even_iff.mp hr0, Nat.even_iff.mp hr]
  · have hyneg : y < 0 := by rw [← hs, pow_succ, hr0.neg_one_pow]; linarith
    have hypos' : 0 < y := hleg_sign.2 (by rw [pow_succ, hr.neg_one_pow]; ring)
    linarith
  · have hypos' : 0 < y := by rw [← hs, pow_succ, hr0.neg_one_pow]; linarith
    have hyneg : y < 0 := hleg_sign.1 (by rw [pow_succ, hr.neg_one_pow]; ring)
    linarith
  · simp [Nat.odd_iff.mp hr0, Nat.odd_iff.mp hr]

/-- Exact reduction of Algorithm 3 to Algorithm 2 when `b = 0` (`main.tex:348`): for every target
`y` with `1 ≤ |y|`, `hybridSchedule a 0` has the exact same expected detection time as
`slowScheduleGen a`. -/
public theorem hybridSchedule_zero_eq_slow {a v p y : ℝ}
    (ha : 1 < a) (hv0 : 0 < v) (hy : 1 ≤ |y|) :
    expectedCompetitiveRatio v p (hybridSchedule a 0) y =
      expectedCompetitiveRatio v 0 (slowScheduleGen a) y := by
  have hyne : y ≠ 0 := by rintro rfl; norm_num at hy
  have hypos : 0 < |y| := by linarith
  have ha0 : 0 < a := by linarith
  have hane : a ≠ 0 := ne_of_gt ha0
  have hvne : v ≠ 0 := ne_of_gt hv0
  obtain ⟨r₀, hs, hlo, hhi⟩ := hybrid_exists_round_of_ge_one ha hy
  -- Compare `hybridSchedule a 0` with `slowScheduleGen a` directly via their unique slow leg.
  have hnot_before_h : ∀ k < 4 * r₀ + 1, ¬ passesLeg ((hybridSchedule a 0).leg k) y := by
    intro k hk hp
    have hdiv : k / 4 ≤ r₀ := by omega
    set i := k / 4
    have hprev_pos : 0 < a ^ ((i : ℤ) - 2) := by
      rw [zpow_sub₀ hane, zpow_natCast, zpow_two]; positivity
    have hcurr_pos : 0 < a ^ i := pow_pos ha0 i
    have hprev_lt : a ^ ((i : ℤ) - 2) < a ^ i := by
      rw [zpow_sub₀ hane, zpow_natCast, zpow_two, div_lt_iff₀ (by positivity)]
      have : 1 < a ^ 2 := by nlinarith
      nlinarith
    have hbd := passesLeg_abs_sign_bounds hyne hp
    have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    -- Leg `k % 4 = 2` is zero-length at `b = 0`, so it never passes `y`.
    have hne2 : k % 4 ≠ 2 := by
      intro h2
      have hk' : k = 4 * i + 2 := by omega
      rw [hk', hybridSchedule_leg_mod2, zero_mul, add_zero] at hp
      exact not_passesLeg_self _ _ _ hp
    have hsign_match : i % 2 = r₀ % 2 := hybrid_leg_sign_parity ha le_rfl hyne hs hp
    by_cases hir : i = r₀
    · have hk0 : k = 4 * r₀ := by omega
      rw [hk0, hybridSchedule_leg_mod0] at hbd
      have hmax : max |(0 : ℝ)| |(-1 : ℝ) ^ (r₀ + 1) * a ^ ((r₀ : ℤ) - 2)| =
          a ^ ((r₀ : ℤ) - 2) := by
        rw [abs_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (by rw [zpow_sub₀ hane, zpow_natCast, zpow_two]; positivity),
          max_eq_right (by rw [zpow_sub₀ hane, zpow_natCast, zpow_two]; positivity)]
      linarith [hbd.1]
    · have hi_le : (i : ℤ) ≤ (r₀ : ℤ) - 2 := by omega
      have hpow_le : a ^ i ≤ a ^ ((r₀ : ℤ) - 2) := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ (le_of_lt ha) hi_le
      have hmax_le :
          max |((hybridSchedule a 0).leg k).start| |((hybridSchedule a 0).leg k).finish| ≤
            a ^ i := by
        rcases hm with h0 | h1 | h2 | h3
        · rw [show k = 4 * i by omega, hybridSchedule_leg_mod0, abs_zero,
            abs_neg_one_pow_mul _ (le_of_lt hprev_pos)]
          exact max_le (le_of_lt hcurr_pos) (le_of_lt hprev_lt)
        · rw [show k = 4 * i + 1 by omega, hybridSchedule_leg_mod1,
            abs_neg_one_pow_mul _ (le_of_lt hprev_pos), abs_neg_one_pow_mul _ (le_of_lt hcurr_pos)]
          exact max_le (le_of_lt hprev_lt) le_rfl
        · exact absurd h2 hne2
        · rw [show k = 4 * i + 3 by omega, hybridSchedule_leg_mod3, zero_mul, add_zero, abs_zero,
            abs_neg_one_pow_mul _ (le_of_lt hcurr_pos)]
          exact max_le le_rfl (le_of_lt hcurr_pos)
      linarith [hbd.1]
  have hp_r0_h : passesLeg ((hybridSchedule a 0).leg (4 * r₀ + 1)) y := by
    rw [hybridSchedule_leg_mod1]
    have hprev_lt : a ^ ((r₀ : ℤ) - 2) < a ^ r₀ := by
      rw [zpow_sub₀ hane, zpow_natCast, zpow_two, div_lt_iff₀ (by positivity)]
      have : 1 < a ^ 2 := by nlinarith
      have : 0 < a ^ r₀ := pow_pos ha0 r₀
      nlinarith
    rcases Nat.even_or_odd r₀ with hr | hr
    · have hsgn : (-1 : ℝ) ^ (r₀ + 1) = -1 := by rw [pow_succ, hr.neg_one_pow]; ring
      rw [hsgn] at hs ⊢
      have hyneg : y < 0 := by linarith
      rw [abs_of_neg hyneg] at hlo hhi
      rw [passesLeg_of_ge (by linarith)]
      constructor <;> linarith
    · have hsgn : (-1 : ℝ) ^ (r₀ + 1) = 1 := by rw [pow_succ, hr.neg_one_pow]; ring
      rw [hsgn] at hs ⊢
      have hypos' : 0 < y := by linarith
      rw [abs_of_pos hypos'] at hlo hhi
      rw [passesLeg_of_le (by linarith)]
      constructor <;> linarith
  have h1h : legDetectProb p (hybridSchedule a 0) y (4 * r₀ + 1) = 1 :=
    legDetectProb_slow_of_passes (by simp) hp_r0_h
  have hsurv_h : survivalBefore p (hybridSchedule a 0) y (4 * r₀ + 1) = 1 :=
    survivalBefore_eq_one_of_forall_zero fun j hj ↦ legDetectProb_of_not_passes (hnot_before_h j hj)
  have htime_h : expectedDetectionTime v p (hybridSchedule a 0) y =
      hitTime v (hybridSchedule a 0) y (4 * r₀ + 1) := by
    rw [expectedDetectionTime_eq_sum_of_one h1h, Finset.sum_range_succ]
    have hzero : ∑ k ∈ Finset.range (4 * r₀ + 1),
        detectProbAt p (hybridSchedule a 0) y k * hitTime v (hybridSchedule a 0) y k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_range] at hk
        simp [detectProbAt_of_not_passes (hnot_before_h k hk)]
    rw [hzero, zero_add, detectProbAt_eq_mul, hsurv_h, h1h, one_mul, one_mul]
  -- Same calculation for `slowScheduleGen a`:
  have htime_s : expectedDetectionTime v 0 (slowScheduleGen a) y =
      hitTime v (slowScheduleGen a) y (3 * r₀ + 1) := by
    have hp_r0_s : passesLeg ((slowScheduleGen a).leg (3 * r₀ + 1)) y := by
      simpa only [hybridSchedule_leg_mod1, slowScheduleGen_leg_mod1] using hp_r0_h
    have h1s : legDetectProb 0 (slowScheduleGen a) y (3 * r₀ + 1) = 1 :=
      legDetectProb_slow_of_passes (by simp) hp_r0_s
    have hnot_s : ∀ k < 3 * r₀ + 1, legDetectProb 0 (slowScheduleGen a) y k = 0 := by
      intro k hk
      have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hm with h0 | h1 | h2
      · have hk' : k = 3 * (k / 3) := by omega
        by_cases hp : passesLeg ((slowScheduleGen a).leg k) y
        · exact legDetectProb_fast_of_passes (by rw [hk', slowScheduleGen_leg_mod0]) hp
        · exact legDetectProb_of_not_passes hp
      · have hk' : k = 3 * (k / 3) + 1 := by omega
        have hlt : 4 * (k / 3) + 1 < 4 * r₀ + 1 := by omega
        refine legDetectProb_of_not_passes ?_
        have hnh := hnot_before_h (4 * (k / 3) + 1) hlt
        rw [hybridSchedule_leg_mod1] at hnh
        rw [hk', slowScheduleGen_leg_mod1]
        exact hnh
      · have hk' : k = 3 * (k / 3) + 2 := by omega
        by_cases hp : passesLeg ((slowScheduleGen a).leg k) y
        · exact legDetectProb_fast_of_passes (by rw [hk', slowScheduleGen_leg_mod2]) hp
        · exact legDetectProb_of_not_passes hp
    have hsurv_s : survivalBefore 0 (slowScheduleGen a) y (3 * r₀ + 1) = 1 :=
      survivalBefore_eq_one_of_forall_zero fun j hj ↦ hnot_s j hj
    rw [expectedDetectionTime_eq_sum_of_one h1s, Finset.sum_range_succ]
    have hzero : ∑ k ∈ Finset.range (3 * r₀ + 1),
        detectProbAt 0 (slowScheduleGen a) y k * hitTime v (slowScheduleGen a) y k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_range] at hk; rw [detectProbAt_eq_mul, hnot_s k hk, mul_zero, zero_mul]
    rw [hzero, zero_add, detectProbAt_eq_mul, hsurv_s, h1s, one_mul, one_mul]
  rw [expectedCompetitiveRatio_eq_div, expectedCompetitiveRatio_eq_div, htime_h, htime_s]
  congr 1
  rw [hitTime_eq_add_div, hitTime_eq_add_div, legStartTime_succ, legStartTime_succ,
    hybridSchedule_legStartTime_mul4 ha le_rfl hv0, slowScheduleGen_legStartTime_mul3 ha hv0]
  simp only [hybridSchedule_leg_mod0, hybridSchedule_leg_mod1, slowScheduleGen_leg_mod0,
    slowScheduleGen_leg_mod1]
  unfold hybRoundConst
  have ha1ne : a - 1 ≠ 0 := by linarith
  field_simp [ha1ne, hane, hvne]
  ring

/-! ### Exact Pass Analysis & Theorem 4 for Algorithm 3 (`a < |y|`) -/

/-- Round-index decomposition for every target `y` with `a < |y|`: there exists `i : ℕ` such that
`(-1)^(i+1) * |y| = y` and `a^i < |y| ≤ a^(i+2)`. -/
private lemma hybrid_exists_round_of_gt_a {a y : ℝ} (ha : 1 < a) (hy : a < |y|) :
    ∃ i : ℕ, ((-1 : ℝ) ^ (i + 1) * |y| = y) ∧ a ^ i < |y| ∧ |y| ≤ a ^ (i + 2) := by
  obtain ⟨r₀, hs, hlo, hhi⟩ := hybrid_exists_round_of_ge_one ha (by linarith)
  have hr2 : 2 ≤ r₀ := by
    by_contra hlt
    have hcases : r₀ = 0 ∨ r₀ = 1 := by omega
    rcases hcases with rfl | rfl
    · rw [pow_zero] at hhi; linarith
    · rw [pow_one] at hhi; linarith
  refine ⟨r₀ - 2, ?_, ?_, ?_⟩
  · have h1 : r₀ + 1 = (r₀ - 2 + 1) + 2 := by omega
    rw [h1, pow_add] at hs
    simpa using hs
  · have h1 : ((r₀ : ℤ) - 2) = ((r₀ - 2 : ℕ) : ℤ) := by omega
    rw [h1, zpow_natCast] at hlo
    exact hlo
  · have h1 : r₀ - 2 + 2 = r₀ := by omega
    rwa [h1]

/-- In `hybridSchedule a b` with `a > 1`, `b ∈ [0, 1]`, for a target `y = (-1)^(i+1) * |y|` with
`a^i < |y| ≤ a^(i+2)`, no leg strictly before leg `4 * (i + 2) + 1` passes `y`, EXCEPT possibly
the round-`i` scout legs `4 * i + 2` (iff `|y| ≤ s_i`) and `4 * i + 3` (iff `|y| < s_i`), where
`s_i = a^i + b * (a^(i+2) - a^i)`. -/
private lemma hybrid_not_passes_other_legs {a b y : ℝ} {i k : ℕ}
    (ha : 1 < a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hs : (-1 : ℝ) ^ (i + 1) * |y| = y)
    (hlo : a ^ i < |y|) (hhi : |y| ≤ a ^ (i + 2))
    (hk : k < 4 * (i + 2) + 1) (hne2 : k ≠ 4 * i + 2) (hne3 : k ≠ 4 * i + 3) :
    ¬ passesLeg ((hybridSchedule a b).leg k) y := by
  have ha0 : 0 < a := by linarith
  have hane : a ≠ 0 := ne_of_gt ha0
  have hypos : 0 < |y| := lt_trans (pow_pos ha0 i) hlo
  intro hp
  set r := k / 4
  have hr_le : r ≤ i + 2 := by omega
  have hprev_pos : 0 < a ^ ((r : ℤ) - 2) := by
    rw [zpow_sub₀ hane, zpow_natCast, zpow_two]; positivity
  have hcurr_pos : 0 < a ^ r := pow_pos ha0 r
  have hprev_lt : a ^ ((r : ℤ) - 2) < a ^ r := by
    rw [zpow_sub₀ hane, zpow_natCast, zpow_two, div_lt_iff₀ (by positivity)]
    have : 1 < a ^ 2 := by nlinarith
    nlinarith
  have hpow2 : a ^ (r + 2) = a ^ r * a ^ 2 := pow_add a r 2
  have hdiff_r : 0 ≤ a ^ (r + 2) - a ^ r := by
    rw [hpow2]
    have ha2 : 1 ≤ a ^ 2 := by nlinarith
    have := le_mul_of_one_le_right (le_of_lt hcurr_pos) ha2
    linarith
  have hscout_ge : a ^ r ≤ a ^ r + b * (a ^ (r + 2) - a ^ r) := by
    linarith [mul_nonneg hb0 hdiff_r]
  have hscout_le : a ^ r + b * (a ^ (r + 2) - a ^ r) ≤ a ^ (r + 2) := by
    have : b * (a ^ (r + 2) - a ^ r) ≤ 1 * (a ^ (r + 2) - a ^ r) :=
      mul_le_mul_of_nonneg_right hb1 hdiff_r
    linarith
  have hyne : y ≠ 0 := by rintro rfl; simp at hypos
  have hbd := passesLeg_abs_sign_bounds hyne hp
  have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  have hsign_match : r % 2 = i % 2 := hybrid_leg_sign_parity ha hb0 hyne hs hp
  -- Since `r ≤ i + 2` and `r % 2 = i % 2`, either `r = i + 2`, `r = i`, or `r + 2 ≤ i`.
  have hcases : r = i + 2 ∨ r = i ∨ r + 2 ≤ i := by omega
  rcases hcases with hr_eq | hr_eq | hrle
  · -- `r = i + 2`, so `k = 4 * (i + 2)` (leg 0 goes only to `a ^ i < |y|`).
    have hk0 : k = 4 * (i + 2) := by omega
    rw [hk0, hybridSchedule_leg_mod0] at hbd
    have hexp : ((i + 2 : ℕ) : ℤ) - 2 = (i : ℕ) := by omega
    rw [hexp, zpow_natCast] at hbd
    have hmax : max |(0 : ℝ)| |(-1 : ℝ) ^ (i + 2 + 1) * a ^ i| = a ^ i := by
      rw [abs_zero, abs_neg_one_pow_mul _ (le_of_lt (pow_pos ha0 i)),
        max_eq_right (le_of_lt (pow_pos ha0 i))]
    linarith [hbd.1]
  · -- `r = i`, `k ≠ 4 * i + 2, 4 * i + 3`, so `k = 4 * i` or `4 * i + 1` (reach `≤ a ^ i < |y|`).
    have hmax_le : max |((hybridSchedule a b).leg k).start| |((hybridSchedule a b).leg k).finish| ≤
        a ^ i := by
      rw [← hr_eq]
      rcases hm with h0 | h1 | h2 | h3
      · rw [show k = 4 * r by omega, hybridSchedule_leg_mod0, abs_zero,
          abs_neg_one_pow_mul _ (le_of_lt hprev_pos)]
        exact max_le (le_of_lt hcurr_pos) (le_of_lt hprev_lt)
      · rw [show k = 4 * r + 1 by omega, hybridSchedule_leg_mod1,
          abs_neg_one_pow_mul _ (le_of_lt hprev_pos), abs_neg_one_pow_mul _ (le_of_lt hcurr_pos)]
        exact max_le (le_of_lt hprev_lt) le_rfl
      · omega
      · omega
    linarith [hbd.1]
  · -- `r + 2 ≤ i`, so even the scout leg reaches at most `a ^ (r + 2) ≤ a ^ i < |y|`.
    have hpow_le : a ^ (r + 2) ≤ a ^ i := pow_le_pow_right₀ (le_of_lt ha) hrle
    have hmax_le : max |((hybridSchedule a b).leg k).start| |((hybridSchedule a b).leg k).finish| ≤
        a ^ (r + 2) := by
      have hr_le2 : a ^ r ≤ a ^ (r + 2) := pow_le_pow_right₀ (le_of_lt ha) (by omega)
      have hsc_pos : 0 ≤ a ^ r + b * (a ^ (r + 2) - a ^ r) :=
        le_of_lt (lt_of_lt_of_le hcurr_pos hscout_ge)
      rcases hm with h0 | h1 | h2 | h3
      · rw [show k = 4 * r by omega, hybridSchedule_leg_mod0, abs_zero,
          abs_neg_one_pow_mul _ (le_of_lt hprev_pos)]
        exact max_le (le_trans (le_of_lt hcurr_pos) hr_le2) (le_trans (le_of_lt hprev_lt) hr_le2)
      · rw [show k = 4 * r + 1 by omega, hybridSchedule_leg_mod1,
          abs_neg_one_pow_mul _ (le_of_lt hprev_pos), abs_neg_one_pow_mul _ (le_of_lt hcurr_pos)]
        exact max_le (le_trans (le_of_lt hprev_lt) hr_le2) hr_le2
      · rw [show k = 4 * r + 2 by omega, hybridSchedule_leg_mod2,
          abs_neg_one_pow_mul _ (le_of_lt hcurr_pos), abs_neg_one_pow_mul _ hsc_pos]
        exact max_le hr_le2 hscout_le
      · rw [show k = 4 * r + 3 by omega, hybridSchedule_leg_mod3, abs_zero,
          abs_neg_one_pow_mul _ hsc_pos]
        exact max_le hscout_le (le_trans (le_of_lt hcurr_pos) hr_le2)
    linarith [hbd.1]

/-- Exact pass predicates on the round-`i` scout legs and round-`(i+2)` slow leg. -/
private lemma hybrid_passes_round_legs {a b y : ℝ} {i : ℕ}
    (ha : 1 < a) (hb0 : 0 ≤ b)
    (hs : (-1 : ℝ) ^ (i + 1) * |y| = y)
    (hlo : a ^ i < |y|) (hhi : |y| ≤ a ^ (i + 2)) :
    let s := a ^ i + b * (a ^ (i + 2) - a ^ i)
    (passesLeg ((hybridSchedule a b).leg (4 * i + 2)) y ↔ |y| ≤ s) ∧
    (passesLeg ((hybridSchedule a b).leg (4 * i + 3)) y ↔ |y| < s) ∧
    passesLeg ((hybridSchedule a b).leg (4 * (i + 2) + 1)) y := by
  have ha0 : 0 < a := by linarith
  have hpow : 0 < a ^ i := pow_pos ha0 i
  have ha2 : 1 < a ^ 2 := by nlinarith
  have hpow2 : a ^ (i + 2) = a ^ i * a ^ 2 := pow_add a i 2
  have hdiff_i : 0 ≤ a ^ (i + 2) - a ^ i := by rw [hpow2]; nlinarith
  have hs_ge : a ^ i ≤ a ^ i + b * (a ^ (i + 2) - a ^ i) := by
    linarith [mul_nonneg hb0 hdiff_i]
  have hypos : 0 < |y| := lt_trans hpow hlo
  dsimp only
  rcases Nat.even_or_odd i with hi | hi
  · have hsgn : (-1 : ℝ) ^ (i + 1) = -1 := by rw [pow_succ, hi.neg_one_pow]; ring
    have hsgn2 : (-1 : ℝ) ^ (i + 2 + 1) = -1 := by
      have : Even (i + 2) := hi.add even_two
      rw [pow_succ, this.neg_one_pow]; ring
    rw [hsgn] at hs
    have hyneg : y < 0 := by linarith
    have hy_eq : y = -|y| := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hybridSchedule_leg_mod2, hsgn, passesLeg_of_ge (by linarith)]
      dsimp only
      constructor
      · rintro ⟨h1, _⟩; linarith
      · intro h; exact ⟨by linarith, by linarith⟩
    · rw [hybridSchedule_leg_mod3, hsgn, passesLeg_of_le (by linarith)]
      dsimp only
      constructor
      · rintro ⟨h1, _⟩; linarith
      · intro h; exact ⟨by linarith, by linarith⟩
    · rw [hybridSchedule_leg_mod1, hsgn2]
      have hexp : ((i + 2 : ℕ) : ℤ) - 2 = (i : ℕ) := by omega
      rw [hexp, zpow_natCast, passesLeg_of_ge (by rw [hpow2]; nlinarith)]
      dsimp only
      constructor <;> linarith
  · have hsgn : (-1 : ℝ) ^ (i + 1) = 1 := by rw [pow_succ, hi.neg_one_pow]; ring
    have hsgn2 : (-1 : ℝ) ^ (i + 2 + 1) = 1 := by
      have : Odd (i + 2) := hi.add_even even_two
      rw [pow_succ, this.neg_one_pow]; ring
    rw [hsgn] at hs
    have hypos' : 0 < y := by linarith
    have hy_eq : y = |y| := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hybridSchedule_leg_mod2, hsgn, passesLeg_of_le (by linarith)]
      dsimp only
      constructor
      · rintro ⟨_, h2⟩; linarith
      · intro h; exact ⟨by linarith, by linarith⟩
    · rw [hybridSchedule_leg_mod3, hsgn, passesLeg_of_ge (by linarith)]
      dsimp only
      constructor
      · rintro ⟨_, h2⟩; linarith
      · intro h; exact ⟨by linarith, by linarith⟩
    · rw [hybridSchedule_leg_mod1, hsgn2]
      have hexp : ((i + 2 : ℕ) : ℤ) - 2 = (i : ℕ) := by omega
      rw [hexp, zpow_natCast, passesLeg_of_le (by rw [hpow2]; nlinarith)]
      dsimp only
      constructor <;> linarith

/-- Explicit `hitTime` formulas on the 3 possible detection legs in `hybridSchedule a b`. -/
private lemma hybrid_hitTimes {a b v y : ℝ} {i : ℕ}
    (ha : 1 < a) (hb0 : 0 ≤ b) (hv0 : 0 < v)
    (hs : (-1 : ℝ) ^ (i + 1) * |y| = y)
    (hlo : a ^ i < |y|) :
    let C := hybRoundConst a b v
    let S := fun m : ℕ ↦ (a ^ m - 1) * C / ((a - 1) * a ^ 2)
    hitTime v (hybridSchedule a b) y (4 * i + 2) =
      S i + a ^ ((i : ℤ) - 2) + (a ^ i - a ^ ((i : ℤ) - 2)) / v + (|y| - a ^ i) ∧
    (|y| ≤ a ^ i + b * (a ^ (i + 2) - a ^ i) →
      hitTime v (hybridSchedule a b) y (4 * i + 3) = S (i + 1) - |y|) ∧
    hitTime v (hybridSchedule a b) y (4 * (i + 2) + 1) =
      S (i + 2) + a ^ i + (|y| - a ^ i) / v := by
  have ha0 : 0 < a := by linarith
  have hane : a ≠ 0 := ne_of_gt ha0
  have ha1 : a - 1 ≠ 0 := by linarith
  have hvne : v ≠ 0 := ne_of_gt hv0
  have hpow : 0 < a ^ i := pow_pos ha0 i
  have ha2 : 1 < a ^ 2 := by nlinarith
  have hprev : a ^ ((i : ℤ) - 2) = a ^ i / a ^ 2 := by
    rw [zpow_sub₀ hane, zpow_natCast, zpow_two]; ring
  have hprev_pos : 0 < a ^ ((i : ℤ) - 2) := by rw [hprev]; positivity
  have hprev_lt : a ^ ((i : ℤ) - 2) < a ^ i := by
    rw [hprev, div_lt_iff₀ (by positivity)]; nlinarith
  have hpow2 : a ^ (i + 2) = a ^ i * a ^ 2 := pow_add a i 2
  have hdiff_i : 0 ≤ a ^ (i + 2) - a ^ i := by rw [hpow2]; nlinarith
  have hscout_nn : 0 ≤ b * (a ^ (i + 2) - a ^ i) := mul_nonneg hb0 hdiff_i
  have habs0 : |(-1 : ℝ) ^ (i + 1) * a ^ ((i : ℤ) - 2) - 0| = a ^ ((i : ℤ) - 2) := by
    rw [sub_zero, abs_neg_one_pow_mul _ (le_of_lt hprev_pos)]
  have habs1 : |(-1 : ℝ) ^ (i + 1) * a ^ i - (-1 : ℝ) ^ (i + 1) * a ^ ((i : ℤ) - 2)| =
      a ^ i - a ^ ((i : ℤ) - 2) := by
    rw [← mul_sub, abs_neg_one_pow_mul _ (by linarith)]
  have habs2 : |(-1 : ℝ) ^ (i + 1) * (a ^ i + b * (a ^ (i + 2) - a ^ i)) -
      (-1 : ℝ) ^ (i + 1) * a ^ i| = b * (a ^ (i + 2) - a ^ i) := by
    rw [← mul_sub, add_sub_cancel_left, abs_neg_one_pow_mul _ hscout_nn]
  have hy_ai : |y - (-1 : ℝ) ^ (i + 1) * a ^ i| = |y| - a ^ i := by
    conv_lhs => rw [← hs]
    rw [← mul_sub, abs_neg_one_pow_mul _ (by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hitTime_eq_add_div, legStartTime_succ, legStartTime_succ,
      hybridSchedule_legStartTime_mul4 ha hb0 hv0,
      hybridSchedule_leg_mod0, hybridSchedule_leg_mod1, hybridSchedule_leg_mod2,
      legDuration_fast, legDuration_slow, legSpeed_fast, div_one, habs0, habs1, hy_ai]
  · intro hle_s
    rw [hitTime_eq_add_div, legStartTime_succ, legStartTime_succ, legStartTime_succ,
      hybridSchedule_legStartTime_mul4 ha hb0 hv0,
      hybridSchedule_leg_mod0, hybridSchedule_leg_mod1, hybridSchedule_leg_mod2,
      hybridSchedule_leg_mod3, legDuration_fast, legDuration_slow, legDuration_fast,
      legSpeed_fast, div_one, habs0, habs1, habs2]
    have hy_diff : |y - (-1 : ℝ) ^ (i + 1) * (a ^ i + b * (a ^ (i + 2) - a ^ i))| =
        a ^ i + b * (a ^ (i + 2) - a ^ i) - |y| := by
      conv_lhs => rw [← hs, abs_sub_comm]
      rw [← mul_sub, abs_neg_one_pow_mul _ (by linarith)]
    rw [hy_diff, hprev, hpow2]
    unfold hybRoundConst
    field_simp [ha1, hane, hvne]
    ring
  · rw [hitTime_eq_add_div, legStartTime_succ, hybridSchedule_legStartTime_mul4 ha hb0 hv0,
      hybridSchedule_leg_mod0, hybridSchedule_leg_mod1, legDuration_fast, legSpeed_slow]
    have hexp : ((i + 2 : ℕ) : ℤ) - 2 = (i : ℕ) := by omega
    have hsgn2 : (-1 : ℝ) ^ (i + 2 + 1) = (-1 : ℝ) ^ (i + 1) := by
      rw [show i + 2 + 1 = (i + 1) + 2 by omega, pow_add]; norm_num
    rw [hexp, zpow_natCast, hsgn2, sub_zero, abs_neg_one_pow_mul _ (le_of_lt hpow), hy_ai]

/-- Exact expected detection time formula for `hybridSchedule a b` on targets `y` with
`(-1)^(i+1) * |y| = y` and `a^i < |y| ≤ a^(i+2)` (splitting into 3 cases). -/
private lemma hybrid_expectedDetectionTime_cases {a b v p y : ℝ} {i : ℕ}
    (ha : 1 < a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hs : (-1 : ℝ) ^ (i + 1) * |y| = y) (hlo : a ^ i < |y|) (hhi : |y| ≤ a ^ (i + 2)) :
    let s := a ^ i + b * (a ^ (i + 2) - a ^ i)
    let tOut := hitTime v (hybridSchedule a b) y (4 * i + 2)
    let tIn := hitTime v (hybridSchedule a b) y (4 * i + 3)
    let tSlow := hitTime v (hybridSchedule a b) y (4 * (i + 2) + 1)
    (s < |y| → expectedDetectionTime v p (hybridSchedule a b) y = tSlow) ∧
    (|y| = s → expectedDetectionTime v p (hybridSchedule a b) y = p * tOut + (1 - p) * tSlow) ∧
    (|y| < s → expectedDetectionTime v p (hybridSchedule a b) y =
      p * tOut + p * (1 - p) * tIn + (1 - p) ^ 2 * tSlow) := by
  have hpasses := hybrid_passes_round_legs ha hb0 hs hlo hhi
  have hnot : ∀ k < 4 * (i + 2) + 1, k ≠ 4 * i + 2 → k ≠ 4 * i + 3 →
      ¬ passesLeg ((hybridSchedule a b).leg k) y := fun k hk hne2 hne3 ↦
    hybrid_not_passes_other_legs ha hb0 hb1 hs hlo hhi hk hne2 hne3
  have h1slow : legDetectProb p (hybridSchedule a b) y (4 * (i + 2) + 1) = 1 :=
    legDetectProb_slow_of_passes (by simp) hpasses.2.2
  have hsum_all := expectedDetectionTime_eq_sum_of_one (v := v) h1slow
  -- Every leg `< 4*(i+2)+1` other than `4*i+2` and `4*i+3` has `legDetectProb = 0`.
  have hzero_other : ∀ k < 4 * (i + 2) + 1, k ≠ 4 * i + 2 → k ≠ 4 * i + 3 →
      legDetectProb p (hybridSchedule a b) y k = 0 := fun k hk h2 h3 ↦
    legDetectProb_of_not_passes (hnot k hk h2 h3)
  -- Helper: survival before `4 * i + 2` is `1`.
  have hsurv_4i2 : survivalBefore p (hybridSchedule a b) y (4 * i + 2) = 1 :=
    survivalBefore_eq_one_of_forall_zero fun j hj ↦
      hzero_other j (by omega) (by omega) (by omega)
  -- Helper: survival from `4 * i + 4` to `4 * (i + 2) + 1` is constant.
  have hsurv_tail : survivalBefore p (hybridSchedule a b) y (4 * (i + 2) + 1) =
      survivalBefore p (hybridSchedule a b) y (4 * i + 4) := by
    have hstep : ∀ n : ℕ, 4 * i + 4 ≤ n → n ≤ 4 * (i + 2) + 1 →
        survivalBefore p (hybridSchedule a b) y n =
          survivalBefore p (hybridSchedule a b) y (4 * i + 4) := by
      intro n hlo' hhi'
      induction n with
      | zero => omega
      | succ m ihm =>
        by_cases hle : 4 * i + 4 ≤ m
        · rw [survivalBefore_succ, hzero_other m (by omega) (by omega) (by omega), sub_zero,
            mul_one, ihm hle (by omega)]
        · have : m + 1 = 4 * i + 4 := by omega
          rw [this]
    exact hstep (4 * (i + 2) + 1) (by omega) le_rfl
  -- Collapse the sum over `range (4 * (i + 2) + 2)` to the 3 indices `4*i+2`, `4*i+3`, `4*(i+2)+1`.
  have hcollapse : expectedDetectionTime v p (hybridSchedule a b) y =
      detectProbAt p (hybridSchedule a b) y (4 * i + 2) *
        hitTime v (hybridSchedule a b) y (4 * i + 2) +
      detectProbAt p (hybridSchedule a b) y (4 * i + 3) *
        hitTime v (hybridSchedule a b) y (4 * i + 3) +
      detectProbAt p (hybridSchedule a b) y (4 * (i + 2) + 1) *
        hitTime v (hybridSchedule a b) y (4 * (i + 2) + 1) := by
    rw [hsum_all, Finset.sum_range_succ]
    have hmid : ∑ k ∈ Finset.range (4 * (i + 2) + 1),
        detectProbAt p (hybridSchedule a b) y k * hitTime v (hybridSchedule a b) y k =
        detectProbAt p (hybridSchedule a b) y (4 * i + 2) *
          hitTime v (hybridSchedule a b) y (4 * i + 2) +
        detectProbAt p (hybridSchedule a b) y (4 * i + 3) *
          hitTime v (hybridSchedule a b) y (4 * i + 3) := by
      have hsub : ({4 * i + 2, 4 * i + 3} : Finset ℕ) ⊆ Finset.range (4 * (i + 2) + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]
        rcases hx with rfl | rfl <;> omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by omega)]
      · intro k hk hnotmem
        rw [Finset.mem_range] at hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotmem
        rw [detectProbAt_eq_mul, hzero_other k hk hnotmem.1 hnotmem.2, mul_zero, zero_mul]
    rw [hmid]
  refine ⟨?_, ?_, ?_⟩
  · intro hgt
    have hp2 : ¬ passesLeg ((hybridSchedule a b).leg (4 * i + 2)) y := by
      rw [hpasses.1]; linarith
    have hp3 : ¬ passesLeg ((hybridSchedule a b).leg (4 * i + 3)) y := by
      rw [hpasses.2.1]; linarith
    have hd2 : legDetectProb p (hybridSchedule a b) y (4 * i + 2) = 0 :=
      legDetectProb_of_not_passes hp2
    have hd3 : legDetectProb p (hybridSchedule a b) y (4 * i + 3) = 0 :=
      legDetectProb_of_not_passes hp3
    have hsurv4 : survivalBefore p (hybridSchedule a b) y (4 * i + 4) = 1 := by
      have h4 : 4 * i + 4 = (4 * i + 2) + 1 + 1 := by omega
      rw [h4, survivalBefore_succ, survivalBefore_succ, hsurv_4i2, hd2, hd3]; ring
    rw [hcollapse, detectProbAt_eq_mul, detectProbAt_eq_mul, detectProbAt_eq_mul, hsurv_tail,
      hsurv4, hd2, hd3, h1slow]
    ring
  · intro heq
    have hp2 : passesLeg ((hybridSchedule a b).leg (4 * i + 2)) y :=
      hpasses.1.mpr (le_of_eq heq)
    have hp3 : ¬ passesLeg ((hybridSchedule a b).leg (4 * i + 3)) y := by
      rw [hpasses.2.1]; linarith
    have hd2 : legDetectProb p (hybridSchedule a b) y (4 * i + 2) = p :=
      legDetectProb_fast_of_passes (by simp) hp2
    have hd3 : legDetectProb p (hybridSchedule a b) y (4 * i + 3) = 0 :=
      legDetectProb_of_not_passes hp3
    have hsurv4 : survivalBefore p (hybridSchedule a b) y (4 * i + 4) = 1 - p := by
      have h4 : 4 * i + 4 = (4 * i + 2) + 1 + 1 := by omega
      rw [h4, survivalBefore_succ, survivalBefore_succ, hsurv_4i2, hd2, hd3]; ring
    rw [hcollapse, detectProbAt_eq_mul, detectProbAt_eq_mul, detectProbAt_eq_mul, hsurv_4i2,
      hsurv_tail, hsurv4, hd2, hd3, h1slow]
    ring
  · intro hlt
    have hp2 : passesLeg ((hybridSchedule a b).leg (4 * i + 2)) y :=
      hpasses.1.mpr (le_of_lt hlt)
    have hp3 : passesLeg ((hybridSchedule a b).leg (4 * i + 3)) y :=
      hpasses.2.1.mpr hlt
    have hd2 : legDetectProb p (hybridSchedule a b) y (4 * i + 2) = p :=
      legDetectProb_fast_of_passes (by simp) hp2
    have hd3 : legDetectProb p (hybridSchedule a b) y (4 * i + 3) = p :=
      legDetectProb_fast_of_passes (by simp) hp3
    have hsurv3 : survivalBefore p (hybridSchedule a b) y (4 * i + 3) = 1 - p := by
      have h3 : 4 * i + 3 = (4 * i + 2) + 1 := by omega
      rw [h3, survivalBefore_succ, hsurv_4i2, hd2]; ring
    have hsurv4 : survivalBefore p (hybridSchedule a b) y (4 * i + 4) = (1 - p) ^ 2 := by
      have h4 : 4 * i + 4 = (4 * i + 3) + 1 := by omega
      rw [h4, survivalBefore_succ, hsurv3, hd3]; ring
    rw [hcollapse, detectProbAt_eq_mul, detectProbAt_eq_mul, detectProbAt_eq_mul, hsurv_4i2,
      hsurv3, hsurv_tail, hsurv4, hd2, hd3, h1slow]
    ring

/-- For every `a > 1`, `b ∈ [0, 1]`, `v ∈ (0, 1]`, `p ∈ [0, 1]`, and target `y` with `a < |y|`,
the detection probabilities of `hybridSchedule a b` sum to `1`. -/
public theorem hybridSchedule_hasSum_detectProbAt {a b p y : ℝ}
    (ha : 1 < a) (hb0 : 0 ≤ b) (hy : a < |y|) :
    HasSum (detectProbAt p (hybridSchedule a b) y) 1 := by
  obtain ⟨i, hs, hlo, hhi⟩ := hybrid_exists_round_of_gt_a ha hy
  have hp := (hybrid_passes_round_legs ha hb0 hs hlo hhi).2.2
  exact hasSum_detectProbAt_of_one (legDetectProb_slow_of_passes (by simp) hp)

private lemma hybrid_param_facts {a v : ℝ} (ha : 1 < a) (hv0 : 0 < v) :
    0 < a ∧ a ≠ 0 ∧ 0 < a - 1 ∧ a - 1 ≠ 0 ∧ v ≠ 0 := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  exact ⟨ha0, ne_of_gt ha0, ha1, ne_of_gt ha1, ne_of_gt hv0⟩

private lemma hybridCR2_terms_ordered {a b v : ℝ} (ha : 1 < a) (hb0 : 0 ≤ b)
    (hv0 : 0 < v) (hv1 : v ≤ 1) :
    let C := hybRoundConst a b v
    let tOut := C / (a ^ 2 * (a - 1)) + 1 / a ^ 2 + (1 - 1 / a ^ 2) / v
    let tIn := C / (a * (a - 1)) - 1
    let tSlow := C / (a - 1) + 1
    1 ≤ tOut ∧ tOut ≤ tIn ∧ tIn ≤ tSlow ∧ 1 / v ≤ tSlow := by
  obtain ⟨ha0, hane, ha1, ha1ne, hvne⟩ := hybrid_param_facts ha hv0
  have ha2_sub : 0 < a ^ 2 - 1 := by nlinarith
  have hCpos : 0 < hybRoundConst a b v := hybRoundConst_pos ha hb0 hv0
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : 0 ≤ hybRoundConst a b v / (a ^ 2 * (a - 1)) := by positivity
    have h2 : 1 - 1 / a ^ 2 ≤ (1 - 1 / a ^ 2) / v := by
      have hnn : 0 ≤ 1 - 1 / a ^ 2 := by rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
      rw [le_div_iff₀ hv0]; nlinarith
    linarith
  · have hdiff : (hybRoundConst a b v / (a * (a - 1)) - 1) -
        (hybRoundConst a b v / (a ^ 2 * (a - 1)) + 1 / a ^ 2 + (1 - 1 / a ^ 2) / v) =
        2 * b * (a ^ 2 - 1) := by
      unfold hybRoundConst; field_simp [ha1ne, hane, hvne]; ring
    have hnn : 0 ≤ 2 * b * (a ^ 2 - 1) := by positivity
    linarith
  · have : hybRoundConst a b v / (a * (a - 1)) ≤ hybRoundConst a b v / (a - 1) := by
      rw [div_le_div_iff₀ (mul_pos ha0 ha1) ha1]
      have := mul_le_mul_of_nonneg_left (show a - 1 ≤ a * (a - 1) by nlinarith) (le_of_lt hCpos)
      linarith
    linarith
  · have hC_ge : 1 / v - 1 ≤ hybRoundConst a b v / (a - 1) := by
      unfold hybRoundConst
      rw [le_div_iff₀ ha1, le_div_iff₀ hv0]
      have hmul : (1 / v - 1) * (a - 1) * v = (1 - v) * (a - 1) := by field_simp [hvne]
      rw [hmul]
      have ha2_pos : 0 < a ^ 2 := by nlinarith
      have hterm : 0 ≤ a ^ 2 * (2 * (a ^ 2 - 1) * b * v) := by positivity
      have h1v : 0 ≤ 1 - v := by linarith
      have hdiff_v : (a ^ 2 * (2 * (a ^ 2 - 1) * b * v + v + 1) + v - 1) - (1 - v) * (a - 1) =
          a ^ 2 * (2 * (a ^ 2 - 1) * b * v) + (a ^ 2 + 1) * v + (a ^ 2 - a) + v * (a - 1) := by
        ring
      nlinarith [ha2_pos, hterm, h1v]
    linarith

private lemma exists_even_pow_div_lt {a E ε : ℝ} (ha : 1 < a) (hE : 0 < E) (hε : 0 < ε) :
    ∃ m : ℕ, E / a ^ (2 * m + 4) < ε := by
  have htend : Filter.Tendsto (fun m : ℕ ↦ E / a ^ (2 * m + 4)) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun m : ℕ ↦ a ^ (2 * m + 4)) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt ha).comp
        (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun k ↦ ⟨k, by omega⟩)
    exact tendsto_const_nhds.div_atTop hpow
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨m, ?_⟩
  have h1 := hm m le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
  exact h1

/-- **Theorem 4 (upper bound, `main.tex:352-436`)**: For every `a > 1`, `b ∈ [0, 1]`,
`v ∈ (0, 1]`, `p ∈ [0, 1]`, and every target `y` in the proof's regime `a < |y|` (all rounds
`i + 2` with `i ≥ 0`), Algorithm 3 achieves expected competitive ratio at most
`max (hybridCR1 a b v) (hybridCR2 a b v p)`. -/
public theorem hybridSchedule_expectedCompetitiveRatio_le {a b v p y : ℝ}
    (ha : 1 < a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hv0 : 0 < v) (hv1 : v ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hy : a < |y|) :
    expectedCompetitiveRatio v p (hybridSchedule a b) y ≤
      max (hybridCR1 a b v) (hybridCR2 a b v p) := by
  obtain ⟨i, hs, hlo, hhi⟩ := hybrid_exists_round_of_gt_a ha hy
  obtain ⟨ha0, hane, ha1, ha1ne, hvne⟩ := hybrid_param_facts ha hv0
  have hpow : 0 < a ^ i := pow_pos ha0 i
  have hpow_ne : a ^ i ≠ 0 := ne_of_gt hpow
  have hypos : 0 < |y| := lt_trans hpow hlo
  have hCpos : 0 < hybRoundConst a b v := hybRoundConst_pos ha hb0 hv0
  set C := hybRoundConst a b v
  set s := a ^ i + b * (a ^ (i + 2) - a ^ i)
  have hpow2 : a ^ (i + 2) = a ^ i * a ^ 2 := pow_add a i 2
  have hs_eq : s = a ^ i * ((a ^ 2 - 1) * b + 1) := by dsimp only [s]; rw [hpow2]; ring
  have ha2_sub : 0 < a ^ 2 - 1 := by nlinarith
  have hden_pos : 0 < (a ^ 2 - 1) * b + 1 := by positivity
  have hs_pos : 0 < s := by rw [hs_eq]; exact mul_pos hpow hden_pos
  have hcases := hybrid_expectedDetectionTime_cases (v := v) (p := p) ha hb0 hb1 hs hlo hhi
  have hhits := hybrid_hitTimes ha hb0 hv0 hs hlo
  have hord := hybridCR2_terms_ordered ha hb0 hv0 hv1
  dsimp only at hord
  have hslope1 : 1 / v ≤ hybridCR1 a b v := by
    rw [hybridCR1_eq ha hb0 hv0, le_div_iff₀ hden_pos]
    have hmul : 1 / v * ((a ^ 2 - 1) * b + 1) = (a ^ 2 - 1) * b / v + 1 / v := by ring
    linarith [hord.2.2.2]
  have hslope2 : p ^ 2 + (1 - p) ^ 2 / v ≤ hybridCR2 a b v p := by
    rw [hybridCR2_eq_convex ha hv0]
    have h1p : 0 ≤ 1 - p := by linarith
    have h_p := mul_le_mul_of_nonneg_left hord.1 hp0
    have h_p1p := mul_le_mul_of_nonneg_left (le_trans hord.1 hord.2.1) (mul_nonneg hp0 h1p)
    have h_1p2 := mul_le_mul_of_nonneg_left hord.2.2.2 (sq_nonneg (1 - p))
    have hp_sq : p ^ 2 ≤ p + p * (1 - p) := by nlinarith
    have hdiv_eq : (1 - p) ^ 2 / v = (1 - p) ^ 2 * (1 / v) := by ring
    linarith
  -- Helper: bound for Case 1 (`tSlow / d ≤ hybridCR1` whenever `s ≤ d`).
  have hcase1_le : ∀ d : ℝ, s ≤ d →
      (((a ^ (i + 2) - 1) * C / ((a - 1) * a ^ 2) + a ^ i + (d - a ^ i) / v) / d) ≤
        hybridCR1 a b v := by
    intro d hd
    have hd_pos : 0 < d := lt_of_lt_of_le hs_pos hd
    let A1 : ℝ := (a ^ (i + 2) - 1) * C / ((a - 1) * a ^ 2) + a ^ i * (1 - 1 / v)
    have hrew : ((a ^ (i + 2) - 1) * C / ((a - 1) * a ^ 2) + a ^ i + (d - a ^ i) / v) / d =
        A1 / d + 1 / v := by
      have hdne : d ≠ 0 := ne_of_gt hd_pos
      dsimp only [A1]
      field_simp [hdne, hvne]
      ring
    rw [hrew]
    rcases le_or_gt A1 0 with hA | hA
    · have : A1 / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg hA (le_of_lt hd_pos)
      linarith
    · have hle_s : A1 / d + 1 / v ≤ A1 / s + 1 / v :=
        add_le_add (div_le_div_of_nonneg_left (le_of_lt hA) hs_pos hd) le_rfl
      refine le_trans hle_s ?_
      have hsimp : A1 / s + 1 / v =
          hybridCR1 a b v - C / (a ^ (i + 2) * (a - 1) * ((a ^ 2 - 1) * b + 1)) := by
        rw [hybridCR1_eq ha hb0 hv0, hs_eq]
        dsimp only [A1, C]
        have hden_ne : (a ^ 2 - 1) * b + 1 ≠ 0 := ne_of_gt hden_pos
        rw [hpow2]
        field_simp [hpow_ne, ha1ne, hane, hvne, hden_ne]
        ring
      rw [hsimp]
      have hrem : 0 ≤ C / (a ^ (i + 2) * (a - 1) * ((a ^ 2 - 1) * b + 1)) := by
        have : 0 < a ^ (i + 2) := pow_pos ha0 _
        positivity
      linarith
  rw [expectedCompetitiveRatio_eq_div]
  rcases lt_trichotomy s |y| with hgt | heq | hlt
  · -- Case 1: `s < |y|`
    rw [hcases.1 hgt, hhits.2.2]
    exact le_trans (hcase1_le |y| (le_of_lt hgt)) (le_max_left _ _)
  · -- Scout boundary: `|y| = s`
    rw [hcases.2.1 heq.symm]
    have htOut_le_tSlow : hitTime v (hybridSchedule a b) y (4 * i + 2) ≤
        hitTime v (hybridSchedule a b) y (4 * (i + 2) + 1) := by
      have h1 := hitTime_le_legStartTime_succ hv0 (by
        exact (hybrid_passes_round_legs ha hb0 hs hlo hhi).1.mpr (le_of_eq heq.symm))
      have h2 : legStartTime v (hybridSchedule a b) (4 * i + 2 + 1) ≤
          legStartTime v (hybridSchedule a b) (4 * (i + 2) + 1) :=
        legStartTime_mono hv0 _ (by omega)
      have h3 : legStartTime v (hybridSchedule a b) (4 * (i + 2) + 1) ≤
          hitTime v (hybridSchedule a b) y (4 * (i + 2) + 1) := by
        rw [hitTime_eq_add_div]
        have : 0 ≤ |y - ((hybridSchedule a b).leg (4 * (i + 2) + 1)).start| /
            legSpeed v ((hybridSchedule a b).leg (4 * (i + 2) + 1)).mode :=
          div_nonneg (abs_nonneg _) (le_of_lt (legSpeed_pos hv0 _))
        linarith
      linarith
    have hcomb : p * hitTime v (hybridSchedule a b) y (4 * i + 2) +
        (1 - p) * hitTime v (hybridSchedule a b) y (4 * (i + 2) + 1) ≤
        hitTime v (hybridSchedule a b) y (4 * (i + 2) + 1) := by
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hcomb (le_of_lt hypos)
    have hslow_eq := hhits.2.2
    dsimp only at hslow_eq
    have hdiv_rhs : hitTime v (hybridSchedule a b) y (4 * (i + 2) + 1) / |y| ≤ hybridCR1 a b v := by
      rw [hslow_eq]
      exact hcase1_le |y| (le_of_eq heq)
    exact le_trans hdiv (le_trans hdiv_rhs (le_max_left _ _))
  · -- Case 2: `a^i < |y| < s`
    rw [hcases.2.2 hlt, hhits.1, hhits.2.1 (le_of_lt hlt), hhits.2.2]
    let cOut : ℝ := (a ^ i - 1) * C / ((a - 1) * a ^ 2) + a ^ ((i : ℤ) - 2) +
      (a ^ i - a ^ ((i : ℤ) - 2)) / v - a ^ i
    let cIn : ℝ := (a ^ (i + 1) - 1) * C / ((a - 1) * a ^ 2)
    let cSlow : ℝ := (a ^ (i + 2) - 1) * C / ((a - 1) * a ^ 2) + a ^ i - a ^ i / v
    let A2 : ℝ := p * cOut + p * (1 - p) * cIn + (1 - p) ^ 2 * cSlow
    have hrew : (p * ((a ^ i - 1) * C / ((a - 1) * a ^ 2) + a ^ ((i : ℤ) - 2) +
          (a ^ i - a ^ ((i : ℤ) - 2)) / v + (|y| - a ^ i)) +
        p * (1 - p) * ((a ^ (i + 1) - 1) * C / ((a - 1) * a ^ 2) - |y|) +
        (1 - p) ^ 2 * ((a ^ (i + 2) - 1) * C / ((a - 1) * a ^ 2) + a ^ i + (|y| - a ^ i) / v)) /
        |y| = A2 / |y| + (p ^ 2 + (1 - p) ^ 2 / v) := by
      have hyne : |y| ≠ 0 := ne_of_gt hypos
      dsimp only [A2, cOut, cIn, cSlow]
      field_simp [hyne, hvne]
      ring
    rw [hrew]
    refine le_trans ?_ (le_max_right _ _)
    rcases le_or_gt A2 0 with hA | hA
    · have : A2 / |y| ≤ 0 := div_nonpos_of_nonpos_of_nonneg hA (le_of_lt hypos)
      linarith
    · have hle_ai : A2 / |y| + (p ^ 2 + (1 - p) ^ 2 / v) ≤
          A2 / a ^ i + (p ^ 2 + (1 - p) ^ 2 / v) :=
        add_le_add (div_le_div_of_nonneg_left (le_of_lt hA) hpow (le_of_lt hlo)) le_rfl
      refine le_trans hle_ai ?_
      have hsimp : A2 / a ^ i + (p ^ 2 + (1 - p) ^ 2 / v) =
          hybridCR2 a b v p - C / (a ^ (i + 2) * (a - 1)) := by
        rw [hybridCR2_eq_convex ha hv0]
        dsimp only [A2, cOut, cIn, cSlow, C]
        have hprev : a ^ ((i : ℤ) - 2) = a ^ i / a ^ 2 := by
          rw [zpow_sub₀ hane, zpow_natCast, zpow_two]; ring
        have hpow1 : a ^ (i + 1) = a ^ i * a := pow_succ a i
        rw [hprev, hpow1, hpow2]
        field_simp [hpow_ne, ha1ne, hane, hvne]
        ring
      rw [hsimp]
      have hrem : 0 ≤ C / (a ^ (i + 2) * (a - 1)) := by
        have : 0 < a ^ (i + 2) := pow_pos ha0 _
        positivity
      linarith

/-- **Theorem 4 (`main.tex:352-436`)**: Over the proof's domain `a < |y|` (all targets in rounds
`i + 2` with `i ≥ 0`), the exact supremum of the expected competitive ratio of Algorithm 3
(`hybridSchedule a b`) equals `max (hybridCR1 a b v) (hybridCR2 a b v p)`. -/
public theorem hybridSchedule_competitiveRatio_sSup {a b v p : ℝ}
    (ha : 1 < a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hv0 : 0 < v) (hv1 : v ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    sSup { r : ℝ | ∃ y : ℝ, a < |y| ∧
        r = expectedCompetitiveRatio v p (hybridSchedule a b) y } =
      max (hybridCR1 a b v) (hybridCR2 a b v p) := by
  obtain ⟨ha0, hane, ha1, ha1ne, hvne⟩ := hybrid_param_facts ha hv0
  set C := hybRoundConst a b v
  have hCpos : 0 < C := hybRoundConst_pos ha hb0 hv0
  have hbdd : BddAbove { r : ℝ | ∃ y : ℝ, a < |y| ∧
      r = expectedCompetitiveRatio v p (hybridSchedule a b) y } :=
    ⟨max (hybridCR1 a b v) (hybridCR2 a b v p), fun r ⟨y, hy, hr⟩ ↦
      hr ▸ hybridSchedule_expectedCompetitiveRatio_le ha hb0 hb1 hv0 hv1 hp0 hp1 hy⟩
  have hne : { r : ℝ | ∃ y : ℝ, a < |y| ∧
      r = expectedCompetitiveRatio v p (hybridSchedule a b) y }.Nonempty :=
    ⟨_, ⟨a + 1, by rw [abs_of_pos (by linarith)]; linarith, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro r ⟨y, hy, rfl⟩
    exact hybridSchedule_expectedCompetitiveRatio_le ha hb0 hb1 hv0 hv1 hp0 hp1 hy
  · -- Show both `hybridCR1` (when `b < 1`) and `hybridCR2` (when `0 < b`) are bounded by `sSup`.
    have hcr1_le_sSup : b < 1 → hybridCR1 a b v ≤
        sSup { r : ℝ | ∃ y : ℝ, a < |y| ∧
          r = expectedCompetitiveRatio v p (hybridSchedule a b) y } := by
      intro hb_lt1
      have ha2_sub : 0 < a ^ 2 - 1 := by nlinarith
      have hden_pos : 0 < (a ^ 2 - 1) * b + 1 := by positivity
      have hden_ne : (a ^ 2 - 1) * b + 1 ≠ 0 := ne_of_gt hden_pos
      have hcr1_pos : 0 < hybridCR1 a b v := by
        rw [hybridCR1_eq ha hb0 hv0]; positivity
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let E1 : ℝ := C / ((a - 1) * ((a ^ 2 - 1) * b + 1))
      have hE1_pos : 0 < E1 := by positivity
      obtain ⟨m, hm_bound⟩ := exists_even_pow_div_lt ha hE1_pos (show 0 < ε / 2 by linarith)
      let i : ℕ := 2 * m + 2
      have hgap : 0 < a ^ 2 - ((a ^ 2 - 1) * b + 1) := by
        have : a ^ 2 - ((a ^ 2 - 1) * b + 1) = (a ^ 2 - 1) * (1 - b) := by ring
        rw [this]
        exact mul_pos ha2_sub (by linarith)
      let δ : ℝ := min ((a ^ 2 / ((a ^ 2 - 1) * b + 1) - 1) / 2) (ε / (2 * hybridCR1 a b v))
      have hδpos : 0 < δ := by
        have h1 : 0 < a ^ 2 / ((a ^ 2 - 1) * b + 1) - 1 := by
          rw [sub_pos, one_lt_div hden_pos]; linarith
        exact lt_min (by positivity) (by positivity)
      have hδlt : (1 + δ) * ((a ^ 2 - 1) * b + 1) < a ^ 2 := by
        have h1 : δ ≤ (a ^ 2 / ((a ^ 2 - 1) * b + 1) - 1) / 2 := min_le_left _ _
        have h2 : 1 + δ < a ^ 2 / ((a ^ 2 - 1) * b + 1) := by
          have : 1 < a ^ 2 / ((a ^ 2 - 1) * b + 1) := by rw [one_lt_div hden_pos]; linarith
          linarith
        exact (lt_div_iff₀ hden_pos).mp h2
      have hδK : hybridCR1 a b v * δ ≤ ε / 2 := by
        have h1 : δ ≤ ε / (2 * hybridCR1 a b v) := min_le_right _ _
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hcr1_pos)
        have hne1 : hybridCR1 a b v ≠ 0 := ne_of_gt hcr1_pos
        have : hybridCR1 a b v * (ε / (2 * hybridCR1 a b v)) = ε / 2 := by field_simp [hne1]
        linarith
      let s : ℝ := a ^ i * ((a ^ 2 - 1) * b + 1)
      let d : ℝ := s * (1 + δ)
      let y : ℝ := -d
      have hpow_pos : 0 < a ^ i := pow_pos ha0 i
      have hs_pos : 0 < s := mul_pos hpow_pos hden_pos
      have hd_pos : 0 < d := mul_pos hs_pos (by linarith)
      have hy_abs : |y| = d := by rw [abs_neg, abs_of_pos hd_pos]
      have hpow_gt_a : a < a ^ i := by
        have : a ^ 1 < a ^ i := pow_lt_pow_right₀ ha (by dsimp only [i]; omega)
        simpa using this
      have hs_ge : a ^ i ≤ s := by
        dsimp only [s]
        have hge1 : 1 ≤ (a ^ 2 - 1) * b + 1 := by
          have : 0 ≤ (a ^ 2 - 1) * b := by positivity
          linarith
        exact le_mul_of_one_le_right (le_of_lt hpow_pos) hge1
      have hs_lt_d : s < d := lt_mul_of_one_lt_right hs_pos (by linarith)
      have hy_gt_a : a < |y| := by rw [hy_abs]; linarith
      have hpow2 : a ^ (i + 2) = a ^ i * a ^ 2 := pow_add a i 2
      have hs_alt : a ^ i + b * (a ^ (i + 2) - a ^ i) = s := by dsimp only [s]; rw [hpow2]; ring
      have hsign : (-1 : ℝ) ^ (i + 1) * |y| = y := by
        have hev : Even i := ⟨m + 1, by dsimp only [i]; omega⟩
        rw [pow_succ, hev.neg_one_pow, hy_abs]; ring
      have hlo : a ^ i < |y| := by rw [hy_abs]; linarith
      have hhi : |y| ≤ a ^ (i + 2) := by
        rw [hy_abs, hpow2]
        dsimp only [d, s]
        have : a ^ i * ((a ^ 2 - 1) * b + 1) * (1 + δ) =
            a ^ i * ((1 + δ) * ((a ^ 2 - 1) * b + 1)) := by ring
        rw [this]
        exact le_of_lt (mul_lt_mul_of_pos_left hδlt hpow_pos)
      have hgt_s : a ^ i + b * (a ^ (i + 2) - a ^ i) < |y| := by rw [hs_alt, hy_abs]; exact hs_lt_d
      have hcases := hybrid_expectedDetectionTime_cases (v := v) (p := p)
        ha hb0 hb1 hsign hlo hhi
      have hhits := hybrid_hitTimes ha hb0 hv0 hsign hlo
      have hcr_eq : expectedCompetitiveRatio v p (hybridSchedule a b) y =
          (hybridCR1 a b v - E1 / a ^ (i + 2)) / (1 + δ) + (δ / (1 + δ)) * (1 / v) := by
        rw [expectedCompetitiveRatio_eq_div, hcases.1 hgt_s, hhits.2.2, hy_abs,
          hybridCR1_eq ha hb0 hv0]
        have hpow_ne : a ^ i ≠ 0 := ne_of_gt hpow_pos
        have h1d_ne : 1 + δ ≠ 0 := by linarith
        dsimp only [d, s, E1, C]
        rw [hpow2]
        field_simp [hpow_ne, ha1ne, hane, hvne, hden_ne, h1d_ne]
        ring
      have hmem : expectedCompetitiveRatio v p (hybridSchedule a b) y ≤
          sSup { r : ℝ | ∃ y : ℝ, a < |y| ∧
            r = expectedCompetitiveRatio v p (hybridSchedule a b) y } :=
        le_csSup hbdd ⟨y, hy_gt_a, rfl⟩
      have h1d_pos : 0 < 1 + δ := by linarith
      have htail : 0 ≤ (δ / (1 + δ)) * (1 / v) := by positivity
      have hdiff1 : hybridCR1 a b v - hybridCR1 a b v / (1 + δ) < ε / 2 := by
        have heq : hybridCR1 a b v - hybridCR1 a b v / (1 + δ) =
            hybridCR1 a b v * δ / (1 + δ) := by
          have hne' : 1 + δ ≠ 0 := ne_of_gt h1d_pos
          field_simp [hne']; ring
        rw [heq, div_lt_iff₀ h1d_pos]
        nlinarith [hδK, hδpos, hε]
      have hdiff2 : (E1 / a ^ (i + 2)) / (1 + δ) < ε / 2 := by
        have hle' : (E1 / a ^ (i + 2)) / (1 + δ) ≤ E1 / a ^ (i + 2) :=
          div_le_self (by positivity) (by linarith)
        exact lt_of_le_of_lt hle' hm_bound
      have hsp := sub_div (hybridCR1 a b v) (E1 / a ^ (i + 2)) (1 + δ)
      linarith only [hcr_eq, hmem, htail, hdiff1, hdiff2, hsp]
    have hcr2_le_sSup : 0 < b → hybridCR2 a b v p ≤
        sSup { r : ℝ | ∃ y : ℝ, a < |y| ∧
          r = expectedCompetitiveRatio v p (hybridSchedule a b) y } := by
      intro hb_pos
      have ha2_sub : 0 < a ^ 2 - 1 := by nlinarith
      have hcr2_pos : 0 < hybridCR2 a b v p := by
        rw [hybridCR2_eq_convex ha hv0]
        have hord := hybridCR2_terms_ordered ha hb0 hv0 hv1
        dsimp only at hord
        have h1p : 0 ≤ 1 - p := by linarith
        have h1 := mul_le_mul_of_nonneg_left hord.1 hp0
        have h2 := mul_le_mul_of_nonneg_left (le_trans hord.1 hord.2.1) (mul_nonneg hp0 h1p)
        have h3 := mul_le_mul_of_nonneg_left
          (le_trans (le_trans hord.1 hord.2.1) hord.2.2.1) (sq_nonneg (1 - p))
        have hsum : p * 1 + p * (1 - p) * 1 + (1 - p) ^ 2 * 1 = 1 := by ring
        linarith
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let E2 : ℝ := C / (a - 1)
      have hE2_pos : 0 < E2 := by positivity
      obtain ⟨m, hm_bound⟩ := exists_even_pow_div_lt ha hE2_pos (show 0 < ε / 2 by linarith)
      let i : ℕ := 2 * m + 2
      let δ : ℝ := min (((a ^ 2 - 1) * b) / 2) (ε / (2 * hybridCR2 a b v p))
      have ha2b : 0 < (a ^ 2 - 1) * b := mul_pos ha2_sub hb_pos
      have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
      have hδlt : 1 + δ < (a ^ 2 - 1) * b + 1 := by
        have h1 : δ ≤ ((a ^ 2 - 1) * b) / 2 := min_le_left _ _
        linarith
      have hδK : hybridCR2 a b v p * δ ≤ ε / 2 := by
        have h1 : δ ≤ ε / (2 * hybridCR2 a b v p) := min_le_right _ _
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hcr2_pos)
        have hne2 : hybridCR2 a b v p ≠ 0 := ne_of_gt hcr2_pos
        have : hybridCR2 a b v p * (ε / (2 * hybridCR2 a b v p)) = ε / 2 := by field_simp [hne2]
        linarith
      let d : ℝ := a ^ i * (1 + δ)
      let y : ℝ := -d
      have hpow_pos : 0 < a ^ i := pow_pos ha0 i
      have hd_pos : 0 < d := mul_pos hpow_pos (by linarith)
      have hy_abs : |y| = d := by rw [abs_neg, abs_of_pos hd_pos]
      have hpow_gt_a : a < a ^ i := by
        have : a ^ 1 < a ^ i := pow_lt_pow_right₀ ha (by dsimp only [i]; omega)
        simpa using this
      have hpow_lt_d : a ^ i < d := lt_mul_of_one_lt_right hpow_pos (by linarith)
      have hy_gt_a : a < |y| := by rw [hy_abs]; linarith
      have hpow2 : a ^ (i + 2) = a ^ i * a ^ 2 := pow_add a i 2
      have hsign : (-1 : ℝ) ^ (i + 1) * |y| = y := by
        have hev : Even i := ⟨m + 1, by dsimp only [i]; omega⟩
        rw [pow_succ, hev.neg_one_pow, hy_abs]; ring
      have hlo : a ^ i < |y| := by rw [hy_abs]; exact hpow_lt_d
      have hlt_s : |y| < a ^ i + b * (a ^ (i + 2) - a ^ i) := by
        rw [hy_abs, hpow2]
        have : a ^ i + b * (a ^ i * a ^ 2 - a ^ i) = a ^ i * ((a ^ 2 - 1) * b + 1) := by ring
        rw [this]
        dsimp only [d]
        exact mul_lt_mul_of_pos_left hδlt hpow_pos
      have hhi : |y| ≤ a ^ (i + 2) := by
        have hdiff_i : 0 ≤ a ^ (i + 2) - a ^ i := by rw [hpow2]; nlinarith [ha2_sub, hpow_pos]
        have hbmul : b * (a ^ (i + 2) - a ^ i) ≤ 1 * (a ^ (i + 2) - a ^ i) :=
          mul_le_mul_of_nonneg_right hb1 hdiff_i
        linarith
      have hcases := hybrid_expectedDetectionTime_cases (v := v) (p := p)
        ha hb0 hb1 hsign hlo hhi
      have hhits := hybrid_hitTimes ha hb0 hv0 hsign hlo
      have hcr_eq : expectedCompetitiveRatio v p (hybridSchedule a b) y =
          (hybridCR2 a b v p - E2 / a ^ (i + 2)) / (1 + δ) +
            (δ / (1 + δ)) * (p ^ 2 + (1 - p) ^ 2 / v) := by
        rw [expectedCompetitiveRatio_eq_div, hcases.2.2 hlt_s, hhits.1,
          hhits.2.1 (le_of_lt hlt_s), hhits.2.2, hy_abs, hybridCR2_eq_convex ha hv0]
        have hpow_ne : a ^ i ≠ 0 := ne_of_gt hpow_pos
        have h1d_ne : 1 + δ ≠ 0 := by linarith
        have hprev : a ^ ((i : ℤ) - 2) = a ^ i / a ^ 2 := by
          rw [zpow_sub₀ hane, zpow_natCast, zpow_two]; ring
        have hpow1 : a ^ (i + 1) = a ^ i * a := pow_succ a i
        dsimp only [d, E2, C]
        rw [hprev, hpow1, hpow2]
        field_simp [hpow_ne, ha1ne, hane, hvne, h1d_ne]
        ring
      have hmem : expectedCompetitiveRatio v p (hybridSchedule a b) y ≤
          sSup { r : ℝ | ∃ y : ℝ, a < |y| ∧
            r = expectedCompetitiveRatio v p (hybridSchedule a b) y } :=
        le_csSup hbdd ⟨y, hy_gt_a, rfl⟩
      have h1d_pos : 0 < 1 + δ := by linarith
      have htail : 0 ≤ (δ / (1 + δ)) * (p ^ 2 + (1 - p) ^ 2 / v) := by positivity
      have hdiff1 : hybridCR2 a b v p - hybridCR2 a b v p / (1 + δ) < ε / 2 := by
        have heq : hybridCR2 a b v p - hybridCR2 a b v p / (1 + δ) =
            hybridCR2 a b v p * δ / (1 + δ) := by
          have hne' : 1 + δ ≠ 0 := ne_of_gt h1d_pos
          field_simp [hne']; ring
        rw [heq, div_lt_iff₀ h1d_pos]
        nlinarith [hδK, hδpos, hε]
      have hdiff2 : (E2 / a ^ (i + 2)) / (1 + δ) < ε / 2 := by
        have hle' : (E2 / a ^ (i + 2)) / (1 + δ) ≤ E2 / a ^ (i + 2) :=
          div_le_self (by positivity) (by linarith)
        exact lt_of_le_of_lt hle' hm_bound
      have hsp := sub_div (hybridCR2 a b v p) (E2 / a ^ (i + 2)) (1 + δ)
      linarith only [hcr_eq, hmem, htail, hdiff1, hdiff2, hsp]
    -- Combine cases `b = 0`, `b = 1`, and `0 < b < 1`.
    rcases eq_or_lt_of_le hb0 with rfl | hb_pos
    · have h0 := (hybridCR_at_zero ha hv0 hp0 hp1).2
      rw [max_eq_left h0]
      exact hcr1_le_sSup zero_lt_one
    · rcases eq_or_lt_of_le hb1 with rfl | hb_lt1
      · have h1 := hybridCR1_le_hybridCR2_at_one ha hv0 hp0 hp1
        rw [max_eq_right h1]
        exact hcr2_le_sSup hb_pos
      · exact max_le (hcr1_le_sSup hb_lt1) (hcr2_le_sSup hb_pos)

/-- Concrete round-1 boundary witness for Algorithm 3: on the unrestricted unit-distance domain
`1 ≤ |y|`, at `a = 3, b = 1/2, v = 1/2, p = 4/5`, the positive target `y = 1 ∈ [1, a]` (detected
in round 1 with no prior positive scout) achieves expected competitive ratio `113 / 9`, strictly
exceeding `max (hybridCR1 3 (1/2) (1/2)) (hybridCR2 3 (1/2) (1/2) (4/5)) = 58 / 5`. -/
public theorem hybrid_round1_exceeds_asymptotic_cr :
    expectedCompetitiveRatio (1 / 2) (4 / 5) (hybridSchedule 3 (1 / 2)) 1 = 113 / 9 ∧
      max (hybridCR1 3 (1 / 2) (1 / 2)) (hybridCR2 3 (1 / 2) (1 / 2) (4 / 5)) = 58 / 5 ∧
      max (hybridCR1 3 (1 / 2) (1 / 2)) (hybridCR2 3 (1 / 2) (1 / 2) (4 / 5)) <
        expectedCompetitiveRatio (1 / 2) (4 / 5) (hybridSchedule 3 (1 / 2)) 1 := by
  have hcr1 : hybridCR1 3 (1 / 2) (1 / 2) = 58 / 5 := by unfold hybridCR1; norm_num
  have hcr2 : hybridCR2 3 (1 / 2) (1 / 2) (4 / 5) = 258 / 25 := by unfold hybridCR2; norm_num
  have hmax : max (hybridCR1 3 (1 / 2) (1 / 2)) (hybridCR2 3 (1 / 2) (1 / 2) (4 / 5)) = 58 / 5 := by
    rw [hcr1, hcr2]; norm_num
  -- Legs 0..4 of `hybridSchedule 3 (1/2)` do not pass `1`; leg 5 (slow `1/3 → 3`) passes `1`.
  have hnp : ∀ k < 5, ¬ passesLeg ((hybridSchedule 3 (1 / 2)).leg k) 1 := by
    intro k hk
    interval_cases k
    · change ¬ passesLeg ((hybridSchedule 3 (1 / 2)).leg (4 * 0)) 1
      rw [hybridSchedule_leg_mod0, passesLeg_of_ge (by norm_num)]; norm_num
    · change ¬ passesLeg ((hybridSchedule 3 (1 / 2)).leg (4 * 0 + 1)) 1
      rw [hybridSchedule_leg_mod1, passesLeg_of_ge (by norm_num)]; norm_num
    · change ¬ passesLeg ((hybridSchedule 3 (1 / 2)).leg (4 * 0 + 2)) 1
      rw [hybridSchedule_leg_mod2, passesLeg_of_ge (by norm_num)]; norm_num
    · change ¬ passesLeg ((hybridSchedule 3 (1 / 2)).leg (4 * 0 + 3)) 1
      rw [hybridSchedule_leg_mod3, passesLeg_of_le (by norm_num)]; norm_num
    · change ¬ passesLeg ((hybridSchedule 3 (1 / 2)).leg (4 * 1)) 1
      rw [hybridSchedule_leg_mod0, passesLeg_of_le (by norm_num)]; norm_num
  have hp5 : passesLeg ((hybridSchedule 3 (1 / 2)).leg 5) 1 := by
    change passesLeg ((hybridSchedule 3 (1 / 2)).leg (4 * 1 + 1)) 1
    rw [hybridSchedule_leg_mod1, passesLeg_of_le (by norm_num)]
    norm_num
  have h15 : legDetectProb (4 / 5) (hybridSchedule 3 (1 / 2)) 1 5 = 1 :=
    legDetectProb_slow_of_passes
      (by change ((hybridSchedule 3 (1 / 2)).leg (4 * 1 + 1)).mode = .slow
          rw [hybridSchedule_leg_mod1]) hp5
  have hsurv5 : survivalBefore (4 / 5) (hybridSchedule 3 (1 / 2)) 1 5 = 1 :=
    survivalBefore_eq_one_of_forall_zero fun j hj ↦ legDetectProb_of_not_passes (hnp j hj)
  have hcr_val : expectedCompetitiveRatio (1 / 2) (4 / 5) (hybridSchedule 3 (1 / 2)) 1 =
      113 / 9 := by
    rw [expectedCompetitiveRatio_eq_div, abs_one, div_one, expectedDetectionTime_eq_sum_of_one h15,
      Finset.sum_range_succ]
    have hzero : ∑ k ∈ Finset.range 5,
        detectProbAt (4 / 5) (hybridSchedule 3 (1 / 2)) 1 k *
          hitTime (1 / 2) (hybridSchedule 3 (1 / 2)) 1 k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [detectProbAt_of_not_passes (hnp k hk), zero_mul]
    rw [hzero, zero_add, detectProbAt_eq_mul, hsurv5, h15, one_mul, one_mul, hitTime_eq_add_div]
    change legStartTime (1 / 2) (hybridSchedule 3 (1 / 2)) (4 * 1 + 1) +
      |1 - ((hybridSchedule 3 (1 / 2)).leg (4 * 1 + 1)).start| /
        legSpeed (1 / 2) ((hybridSchedule 3 (1 / 2)).leg (4 * 1 + 1)).mode = 113 / 9
    rw [legStartTime_succ,
      hybridSchedule_legStartTime_mul4 (by norm_num) (by norm_num) (by norm_num),
      hybridSchedule_leg_mod0, hybridSchedule_leg_mod1, legDuration_fast, legSpeed_slow]
    unfold hybRoundConst
    norm_num
  exact ⟨hcr_val, hmax, by rw [hcr_val, hmax]; norm_num⟩

/-- Non-vacuity witness for Theorem 4 at `a = 3/2, b = 1/4, v = 1/2, p = 1/2` and target `y = -2`:
`hybridCR1 = 491/39`, `hybridCR2 = 247/24`, and the expected competitive ratio is strictly positive
and bounded by `max (hybridCR1) (hybridCR2) = 491/39`. -/
public theorem hybridSchedule_nonvacuity_witness :
    0 < expectedCompetitiveRatio (1 / 2) (1 / 2) (hybridSchedule (3 / 2) (1 / 4)) (-2) ∧
      expectedCompetitiveRatio (1 / 2) (1 / 2) (hybridSchedule (3 / 2) (1 / 4)) (-2) ≤
        max (hybridCR1 (3 / 2) (1 / 4) (1 / 2)) (hybridCR2 (3 / 2) (1 / 4) (1 / 2) (1 / 2)) := by
  have ha : (1 : ℝ) < 3 / 2 := by norm_num
  have hb0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hb1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  have hv0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hv1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hy : (3 / 2 : ℝ) < |(-2 : ℝ)| := by norm_num
  refine ⟨?_, hybridSchedule_expectedCompetitiveRatio_le ha hb0 hb1 hv0 hv1 hp0 hp1 hy⟩
  have hsign : (-1 : ℝ) ^ (0 + 1) * |(-2 : ℝ)| = -2 := by norm_num
  have hlo : (3 / 2 : ℝ) ^ 0 < |(-2 : ℝ)| := by norm_num
  have hhi : |(-2 : ℝ)| ≤ (3 / 2 : ℝ) ^ (0 + 2) := by norm_num
  have hgt : (3 / 2 : ℝ) ^ 0 + (1 / 4) * ((3 / 2 : ℝ) ^ (0 + 2) - (3 / 2 : ℝ) ^ 0) <
      |(-2 : ℝ)| := by
    norm_num
  have hcases := hybrid_expectedDetectionTime_cases (v := 1 / 2) (p := 1 / 2) ha hb0 hb1
    hsign hlo hhi
  have hhits := hybrid_hitTimes (v := 1 / 2) ha hb0 hv0 hsign hlo
  rw [expectedCompetitiveRatio_eq_div, hcases.1 hgt, hhits.2.2]
  unfold hybRoundConst
  norm_num

end

end Papers.arxiv_2505_09429
