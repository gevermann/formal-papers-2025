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
public import Papers.arxiv_2505_09429.FastOnly
public import Papers.arxiv_2505_09429.SlowOnly

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The General Case: Fast-or-Slow Selection (Section 5.1, `eq:fast_slow`)

Formalization of Section 5.1 (`main.tex:312-324`) of arXiv:2505.09429
(*Linear Search with Probabilistic Detection and Variable Speeds*, Jared Coleman and Oscar
Morales-Ponce).

In the general model with `v ∈ (0, 1)` and `p ∈ (0, 1)`, both Algorithm 1 (`fastSchedule`) and
Algorithm 2 (`slowSchedule`) remain valid with unchanged expected competitive ratios `fastCR p`
and `slowCR v`. We provide a concrete counterexample to the printed threshold formula
(`main.tex:320`), establish the exact repaired threshold `fastSlowThreshold p`, and prove that
selecting the better of Algorithms 1 and 2 yields competitive ratio `min (fastCR p) (slowCR v)`.

## Main definitions

- `paperFastSlowThreshold`: the printed threshold formula from `main.tex:320`.
- `fastSlowThreshold`: the exact repaired threshold
  `p * (2 - p) / (8 - 5 * p + p^2 - (4 - p) * √(p * (2 - p)))`.
- `fastOrSlowSchedule`: runs Algorithm 1 when `v < fastSlowThreshold p` and Algorithm 2 otherwise.

## Main results

- `fast_slow_paper_threshold_counterexample`: counterexample at `p = 1/2, v = 27/100` to
  `main.tex:320`.
- `fastCR_lt_slowCR_iff`: exact equivalence `fastCR p < slowCR v ↔ v < fastSlowThreshold p` for
  all `p, v ∈ (0, 1)`.
- `fastScheduleGen_expectedCompetitiveRatio_indep_v` and
  `slowScheduleGen_expectedCompetitiveRatio_indep_p`: invariance of Algorithms 1 and 2 in the
  general `(v, p)` model.
- `fastOrSlowSchedule_competitiveRatio_sSup`: exact competitive ratio `min (fastCR p) (slowCR v)`.
-/

namespace Papers.arxiv_2505_09429

public section

/-- The printed threshold formula from `main.tex:320` (`eq:fast_slow`). -/
public noncomputable abbrev paperFastSlowThreshold (p : ℝ) : ℝ :=
  2 * p / (8 - p * (1 - p) ^ 2 - 2 * Real.sqrt (p * (8 + p ^ 2 * (2 - p))))

/-- The exact threshold `v*(p)` solving `fastCR p = slowCR v` for `p, v ∈ (0, 1)`. -/
public noncomputable abbrev fastSlowThreshold (p : ℝ) : ℝ :=
  p * (2 - p) / (8 - 5 * p + p ^ 2 - (4 - p) * Real.sqrt (p * (2 - p)))

/-- Discrepancy counterexample for `eq:fast_slow` (`main.tex:318-321`): at `p = 1/2` and
`v = 27/100`, we have `fastCR p < slowCR v`, yet `¬ (v < paperFastSlowThreshold p)`. -/
public theorem fast_slow_paper_threshold_counterexample :
    fastCR (1 / 2) < slowCR (27 / 100) ∧
      ¬ ((27 / 100 : ℝ) < paperFastSlowThreshold (1 / 2)) := by
  constructor
  · change 8 / (1 / 2 : ℝ) + (1 / 2) / (2 - 1 / 2) <
      3 + 2 * Real.sqrt (2 + 2 / (27 / 100)) + 2 / (27 / 100)
    have hrad : (2 : ℝ) + 2 / (27 / 100 : ℝ) = 254 / 27 := by norm_num
    rw [hrad]
    have hsqrt_gt : (80 / 27 : ℝ) < Real.sqrt (254 / 27) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  · change ¬ ((27 / 100 : ℝ) <
      2 * (1 / 2) / (8 - (1 / 2) * (1 - 1 / 2) ^ 2 -
        2 * Real.sqrt ((1 / 2) * (8 + (1 / 2) ^ 2 * (2 - 1 / 2)))))
    have hrad : (1 / 2 : ℝ) * (8 + (1 / 2 : ℝ) ^ 2 * (2 - 1 / 2)) = 67 / 16 := by norm_num
    rw [hrad]
    have hsq67 : Real.sqrt (67 / 16) = Real.sqrt 67 / 4 := by
      rw [Real.sqrt_div (by norm_num)]
      have h16 : (16 : ℝ) = 4 ^ 2 := by norm_num
      rw [h16, Real.sqrt_sq (by norm_num)]
    rw [hsq67]
    have h67_lt : Real.sqrt 67 < 901 / 108 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h67_gt : (8 : ℝ) < Real.sqrt 67 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hden_pos : 0 < 8 - 1 / 2 * (1 - 1 / 2) ^ 2 - 2 * (Real.sqrt 67 / 4) := by linarith
    push Not
    rw [div_le_iff₀ hden_pos]
    linarith

/-- Exact equivalence (`main.tex:318-321`, repaired): for all `p ∈ (0, 1)` and `v > 0`,
Algorithm 1 has a strictly smaller expected competitive ratio than Algorithm 2 iff
`v < fastSlowThreshold p`. -/
public theorem fastCR_lt_slowCR_iff {p v : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hv0 : 0 < v) :
    fastCR p < slowCR v ↔ v < fastSlowThreshold p := by
  change 8 / p + p / (2 - p) < 3 + 2 * Real.sqrt (2 + 2 / v) + 2 / v ↔
    v < p * (2 - p) / (8 - 5 * p + p ^ 2 - (4 - p) * Real.sqrt (p * (2 - p)))
  have hp2 : 0 < 2 - p := by linarith
  have hprod_pos : 0 < p * (2 - p) := mul_pos hp0 hp2
  have hprod_lt1 : p * (2 - p) < 1 := by nlinarith
  have hsqrt_p_pos : 0 < Real.sqrt (p * (2 - p)) := Real.sqrt_pos.mpr hprod_pos
  have hsqrt_p_lt1 : Real.sqrt (p * (2 - p)) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; simpa using hprod_lt1
  have hsqrt_p_sq : Real.sqrt (p * (2 - p)) ^ 2 = p * (2 - p) := Real.sq_sqrt (le_of_lt hprod_pos)
  have h4p_pos : 0 < 4 - p := by linarith
  let A : ℝ := (4 - p) / Real.sqrt (p * (2 - p))
  have hA_gt3 : 3 < A := by
    dsimp only [A]
    rw [lt_div_iff₀ hsqrt_p_pos]
    linarith
  have hA_sq : A ^ 2 = 8 / p + p / (2 - p) := by
    dsimp only [A]
    rw [div_pow, hsqrt_p_sq]
    have hpne : p ≠ 0 := ne_of_gt hp0
    have hp2ne : 2 - p ≠ 0 := ne_of_gt hp2
    field_simp [hpne, hp2ne]
    ring
  have hslow_sq : (1 + Real.sqrt (2 + 2 / v)) ^ 2 = 3 + 2 * Real.sqrt (2 + 2 / v) + 2 / v := by
    have hrad : 0 ≤ 2 + 2 / v := by positivity
    rw [add_sq, Real.sq_sqrt hrad]
    ring
  have hden_eq : (A - 1) ^ 2 - 2 =
      2 * (8 - 5 * p + p ^ 2 - (4 - p) * Real.sqrt (p * (2 - p))) / (p * (2 - p)) := by
    have hsp_ne : Real.sqrt (p * (2 - p)) ≠ 0 := ne_of_gt hsqrt_p_pos
    have hA_expand : (A - 1) ^ 2 - 2 = A ^ 2 - 2 * A - 1 := by ring
    rw [hA_expand, hA_sq]
    dsimp only [A]
    have hrew : (4 - p) / Real.sqrt (p * (2 - p)) =
        (4 - p) * Real.sqrt (p * (2 - p)) / (p * (2 - p)) := by
      rw [div_eq_div_iff hsp_ne (ne_of_gt hprod_pos)]
      have : (4 - p) * Real.sqrt (p * (2 - p)) * Real.sqrt (p * (2 - p)) =
          (4 - p) * Real.sqrt (p * (2 - p)) ^ 2 := by ring
      rw [this, hsqrt_p_sq]
    rw [hrew]
    have hpne : p ≠ 0 := ne_of_gt hp0
    have hp2ne : 2 - p ≠ 0 := ne_of_gt hp2
    field_simp [hpne, hp2ne]
    ring
  have hA1_sq_gt2 : 2 < (A - 1) ^ 2 := by nlinarith
  have hden_pos : 0 < 8 - 5 * p + p ^ 2 - (4 - p) * Real.sqrt (p * (2 - p)) := by
    have hpos :
        0 < 2 * (8 - 5 * p + p ^ 2 - (4 - p) * Real.sqrt (p * (2 - p))) / (p * (2 - p)) := by
      linarith [hden_eq, hA1_sq_gt2]
    have hmul := (div_pos_iff_of_pos_right hprod_pos).mp hpos
    linarith
  have hv_rad_pos : 0 < 2 + 2 / v := by positivity
  have h1s_pos : 0 < 1 + Real.sqrt (2 + 2 / v) := by positivity
  have hA_pos : 0 < A := by linarith
  calc 8 / p + p / (2 - p) < 3 + 2 * Real.sqrt (2 + 2 / v) + 2 / v
      ↔ A ^ 2 < (1 + Real.sqrt (2 + 2 / v)) ^ 2 := by rw [hA_sq, hslow_sq]
    _ ↔ A < 1 + Real.sqrt (2 + 2 / v) := by
        constructor <;> intro h <;> nlinarith
    _ ↔ A - 1 < Real.sqrt (2 + 2 / v) := by constructor <;> intro h <;> linarith
    _ ↔ (A - 1) ^ 2 < 2 + 2 / v := by rw [Real.lt_sqrt (by linarith)]
    _ ↔ (A - 1) ^ 2 - 2 < 2 / v := by constructor <;> intro h <;> linarith
    _ ↔ 2 * (8 - 5 * p + p ^ 2 - (4 - p) * Real.sqrt (p * (2 - p))) / (p * (2 - p)) < 2 / v := by
        rw [hden_eq]
    _ ↔ v < p * (2 - p) / (8 - 5 * p + p ^ 2 - (4 - p) * Real.sqrt (p * (2 - p))) := by
        rw [div_lt_div_iff₀ hprod_pos hv0, lt_div_iff₀ hden_pos]
        constructor <;> intro h <;> linarith

/-- Invariance of Algorithm 1 under the slow speed `v` (every leg is fast). -/
public theorem fastScheduleGen_expectedCompetitiveRatio_indep_v (a v p y : ℝ) :
    expectedCompetitiveRatio v p (fastScheduleGen a) y =
      expectedCompetitiveRatio 1 p (fastScheduleGen a) y := by
  have hdur : ∀ k, legDuration v ((fastScheduleGen a).leg k) =
      legDuration 1 ((fastScheduleGen a).leg k) := by
    intro k
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · have : k = 2 * j := by omega
      simp [this]
    · have : k = 2 * j + 1 := by omega
      simp [this]
  have hstart : ∀ k, legStartTime v (fastScheduleGen a) k =
      legStartTime 1 (fastScheduleGen a) k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [legStartTime_succ, legStartTime_succ, ih, hdur k]
  have hhit : ∀ k, hitTime v (fastScheduleGen a) y k =
      hitTime 1 (fastScheduleGen a) y k := by
    intro k
    rw [hitTime_eq_add_div, hitTime_eq_add_div, hstart k]
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · have : k = 2 * j := by omega
      simp [this]
    · have : k = 2 * j + 1 := by omega
      simp [this]
  rw [expectedCompetitiveRatio_eq_div, expectedCompetitiveRatio_eq_div,
    expectedDetectionTime_eq_tsum, expectedDetectionTime_eq_tsum]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [hhit k]

/-- Invariance of Algorithm 2 under fast detection probability `p ∈ [0, 1]` (every target `1 ≤ |y|`
is first visited during its unique slow exploration leg, never on any prior fast leg). -/
public theorem slowScheduleGen_expectedCompetitiveRatio_indep_p {a v p y : ℝ}
    (ha : 1 < a) (hy : 1 ≤ |y|) :
    expectedCompetitiveRatio v p (slowScheduleGen a) y =
      expectedCompetitiveRatio v 0 (slowScheduleGen a) y := by
  have hyne : y ≠ 0 := by rintro rfl; norm_num at hy
  have hypos : 0 < |y| := by linarith
  have ha0 : 0 < a := by linarith
  have hane : a ≠ 0 := ne_of_gt ha0
  have hgrow : ∃ n : ℕ, |y| ≤ a ^ n := by
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt ha) |y|).exists
    exact ⟨n, hn⟩
  have hex_r0 : ∃ r₀ : ℕ, ((-1 : ℝ) ^ (r₀ + 1) * |y| = y) ∧
      a ^ ((r₀ : ℤ) - 2) < |y| ∧ |y| ≤ a ^ r₀ := by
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
  obtain ⟨r₀, hs, hlo, hhi⟩ := hex_r0
  have hnot_before : ∀ k < 3 * r₀ + 1, ¬ passesLeg ((slowScheduleGen a).leg k) y := by
    intro k hk hp
    have hdiv : k / 3 ≤ r₀ := by omega
    have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    have hbd : |y| ≤ max |((slowScheduleGen a).leg k).start| |((slowScheduleGen a).leg k).finish| ∧
        (0 ≤ ((slowScheduleGen a).leg k).start →
          0 ≤ ((slowScheduleGen a).leg k).finish → 0 < y) ∧
        (((slowScheduleGen a).leg k).start ≤ 0 →
          ((slowScheduleGen a).leg k).finish ≤ 0 → y < 0) := by
      refine ⟨?_, ?_, ?_⟩
      · set st := ((slowScheduleGen a).leg k).start
        set fi := ((slowScheduleGen a).leg k).finish
        rcases (passesLeg_iff _ _).mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_le]
          exact ⟨by linarith [neg_abs_le st, le_max_left (|st|) (|fi|)],
            by linarith [le_abs_self fi, le_max_right (|st|) (|fi|)]⟩
        · rw [abs_le]
          exact ⟨by linarith [neg_abs_le fi, le_max_right (|st|) (|fi|)],
            by linarith [le_abs_self st, le_max_left (|st|) (|fi|)]⟩
      · intro h1 h2
        rcases (passesLeg_iff _ _).mp hp with ⟨ha', _⟩ | ⟨hb', _⟩
        · linarith
        · exact lt_of_le_of_ne (by linarith) hyne.symm
      · intro h1 h2
        rcases (passesLeg_iff _ _).mp hp with ⟨_, hb'⟩ | ⟨_, ha'⟩
        · exact lt_of_le_of_ne (by linarith) hyne
        · linarith
    set i := k / 3
    have hprev_pos : 0 < a ^ ((i : ℤ) - 2) := by
      rw [zpow_sub₀ hane, zpow_natCast, zpow_two]; positivity
    have hcurr_pos : 0 < a ^ i := pow_pos ha0 i
    have hprev_lt : a ^ ((i : ℤ) - 2) < a ^ i := by
      rw [zpow_sub₀ hane, zpow_natCast, zpow_two, div_lt_iff₀ (by positivity)]
      have : 1 < a ^ 2 := by nlinarith
      nlinarith
    have hsign_match : i % 2 = r₀ % 2 := by
      have hleg_sign : ((-1 : ℝ) ^ (i + 1) = -1 → y < 0) ∧ ((-1 : ℝ) ^ (i + 1) = 1 → 0 < y) := by
        rcases hm with h0 | h1 | h2
        · have hk' : k = 3 * i := by omega
          rw [hk', slowScheduleGen_leg_mod0] at hbd
          exact ⟨fun h ↦ hbd.2.2 le_rfl (by rw [h]; linarith),
            fun h ↦ hbd.2.1 le_rfl (by rw [h]; linarith)⟩
        · have hk' : k = 3 * i + 1 := by omega
          rw [hk', slowScheduleGen_leg_mod1] at hbd
          exact ⟨fun h ↦ hbd.2.2 (by rw [h]; linarith) (by rw [h]; linarith),
            fun h ↦ hbd.2.1 (by rw [h]; linarith) (by rw [h]; linarith)⟩
        · have hk' : k = 3 * i + 2 := by omega
          rw [hk', slowScheduleGen_leg_mod2] at hbd
          exact ⟨fun h ↦ hbd.2.2 (by rw [h]; linarith) le_rfl,
            fun h ↦ hbd.2.1 (by rw [h]; linarith) le_rfl⟩
      rcases Nat.even_or_odd r₀ with hr | hr <;> rcases Nat.even_or_odd i with hi | hi
      · simp [Nat.even_iff.mp hr, Nat.even_iff.mp hi]
      · have hyneg : y < 0 := by rw [← hs, pow_succ, hr.neg_one_pow]; linarith
        have hypos' : 0 < y := hleg_sign.2 (by rw [pow_succ, hi.neg_one_pow]; ring)
        linarith
      · have hypos' : 0 < y := by rw [← hs, pow_succ, hr.neg_one_pow]; linarith
        have hyneg : y < 0 := hleg_sign.1 (by rw [pow_succ, hi.neg_one_pow]; ring)
        linarith
      · simp [Nat.odd_iff.mp hr, Nat.odd_iff.mp hi]
    by_cases hir : i = r₀
    · have hk0 : k = 3 * r₀ := by omega
      rw [hk0, slowScheduleGen_leg_mod0] at hbd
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
      have hmax_le : max |((slowScheduleGen a).leg k).start| |((slowScheduleGen a).leg k).finish| ≤
          a ^ i := by
        rcases hm with h0 | h1 | h2
        · have hk' : k = 3 * i := by omega
          rw [hk', slowScheduleGen_leg_mod0]
          simp only [abs_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos hprev_pos]
          exact max_le (le_of_lt hcurr_pos) (le_of_lt hprev_lt)
        · have hk' : k = 3 * i + 1 := by omega
          rw [hk', slowScheduleGen_leg_mod1]
          simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos hprev_pos, abs_of_pos hcurr_pos]
          exact max_le (le_of_lt hprev_lt) le_rfl
        · have hk' : k = 3 * i + 2 := by omega
          rw [hk', slowScheduleGen_leg_mod2]
          simp only [abs_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos hcurr_pos]
          exact max_le le_rfl (le_of_lt hcurr_pos)
      linarith [hbd.1]
  have hp_r0 : passesLeg ((slowScheduleGen a).leg (3 * r₀ + 1)) y := by
    rw [slowScheduleGen_leg_mod1]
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
  have h1p : legDetectProb p (slowScheduleGen a) y (3 * r₀ + 1) = 1 :=
    legDetectProb_slow_of_passes (by simp) hp_r0
  have h10 : legDetectProb 0 (slowScheduleGen a) y (3 * r₀ + 1) = 1 :=
    legDetectProb_slow_of_passes (by simp) hp_r0
  have hsurv_eq : ∀ q : ℝ, survivalBefore q (slowScheduleGen a) y (3 * r₀ + 1) = 1 := fun q ↦
    survivalBefore_eq_one_of_forall_zero fun j hj ↦
      legDetectProb_of_not_passes (hnot_before j hj)
  rw [expectedCompetitiveRatio_eq_div, expectedCompetitiveRatio_eq_div,
    expectedDetectionTime_eq_sum_of_one h1p, expectedDetectionTime_eq_sum_of_one h10]
  congr 1
  have hsum_eq : ∀ q : ℝ,
      ∑ k ∈ Finset.range (3 * r₀ + 1 + 1),
        detectProbAt q (slowScheduleGen a) y k * hitTime v (slowScheduleGen a) y k =
      hitTime v (slowScheduleGen a) y (3 * r₀ + 1) := by
    intro q
    rw [Finset.sum_range_succ]
    have hzero : ∑ k ∈ Finset.range (3 * r₀ + 1),
        detectProbAt q (slowScheduleGen a) y k * hitTime v (slowScheduleGen a) y k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_range] at hk
        simp [detectProbAt_of_not_passes (hnot_before k hk)]
    rw [hzero, zero_add, detectProbAt_eq_mul, hsurv_eq q,
      legDetectProb_slow_of_passes (by simp) hp_r0, one_mul, one_mul]
  rw [hsum_eq p, hsum_eq 0]

/-- Combined Fast-or-Slow algorithm (`main.tex:323`, repaired to achieve `min` rather than `max`):
runs Algorithm 1 when `v < fastSlowThreshold p` and Algorithm 2 otherwise. -/
public noncomputable def fastOrSlowSchedule (v p : ℝ) : SearchSchedule := by
  classical
  exact if v < fastSlowThreshold p then fastSchedule p else slowSchedule v

/-- Exact expected competitive ratio of `fastOrSlowSchedule v p` in the general `(v, p)` model
(`main.tex:323`, repaired from `max` to `min`). -/
public theorem fastOrSlowSchedule_competitiveRatio_sSup {v p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hv0 : 0 < v) :
    sSup { r : ℝ | ∃ y : ℝ, 1 ≤ |y| ∧
        r = expectedCompetitiveRatio v p (fastOrSlowSchedule v p) y } =
      min (fastCR p) (slowCR v) := by
  unfold fastOrSlowSchedule
  classical
  split_ifs with hlt
  · have hcr_lt : fastCR p < slowCR v := (fastCR_lt_slowCR_iff hp0 hp1 hv0).mpr hlt
    rw [min_eq_left (le_of_lt hcr_lt)]
    have hset : { r : ℝ | ∃ y : ℝ, 1 ≤ |y| ∧ r = expectedCompetitiveRatio v p (fastSchedule p) y } =
        { r : ℝ | ∃ y : ℝ, 1 ≤ |y| ∧ r = expectedCompetitiveRatio 1 p (fastSchedule p) y } := by
      ext r
      simp only [Set.mem_ofPred_eq, fastSchedule_eq_gen,
        fastScheduleGen_expectedCompetitiveRatio_indep_v]
    rw [hset]
    exact fastSchedule_competitiveRatio_sSup hp0 (le_of_lt hp1)
  · have hcr_ge : slowCR v ≤ fastCR p := by
      by_contra hlt'
      exact hlt ((fastCR_lt_slowCR_iff hp0 hp1 hv0).mp (lt_of_not_ge hlt'))
    rw [min_eq_right hcr_ge]
    have hset : { r : ℝ | ∃ y : ℝ, 1 ≤ |y| ∧ r = expectedCompetitiveRatio v p (slowSchedule v) y } =
        { r : ℝ | ∃ y : ℝ, 1 ≤ |y| ∧ r = expectedCompetitiveRatio v 0 (slowSchedule v) y } := by
      ext r
      simp only [Set.mem_ofPred_eq]
      constructor <;> rintro ⟨y, hy, rfl⟩ <;> refine ⟨y, hy, ?_⟩
      · rw [slowSchedule_eq_gen]
        exact slowScheduleGen_expectedCompetitiveRatio_indep_p (one_lt_slowExpansionRatio hv0) hy
      · rw [slowSchedule_eq_gen]
        exact (slowScheduleGen_expectedCompetitiveRatio_indep_p
          (one_lt_slowExpansionRatio hv0) hy).symm
    rw [hset]
    exact slowSchedule_competitiveRatio_sSup hv0

end

end Papers.arxiv_2505_09429
