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
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Fast-Only Case (Section 3, Algorithm 1, Theorem 1)

Formalization of Section 3 of arXiv:2505.09429 (*Linear Search with
Probabilistic Detection and Variable Speeds*, Jared Coleman and Oscar Morales-Ponce).

In the fast-only regime (`v = 0`), the agent always moves at speed `1` and detects the target upon
each pass independently with probability `p ∈ (0, 1]`. Algorithm 1 alternates
between negative and positive excursions to `(-1)^(i+1) * a^i` and back to `0`, with optimal
expansion ratio `a = 2 / (2 - p)`.

## Main definitions

- `fastExpansionRatio`: optimal expansion ratio `2 / (2 - p)` for Algorithm 1.
- `fastScheduleGen`: Algorithm 1 parameterized by an arbitrary expansion ratio `a`.
- `fastSchedule`: Algorithm 1 with `a = 2 / (2 - p)`.
- `fastGenCR`: asymptotic expected competitive ratio `2 * a^2 * p / ((a - 1) * (1 + a * (p - 1)))
  + p / (2 - p)` for a general expansion ratio `a ∈ (1, 1 / (1 - p))`.

## Main results

- `fastScheduleGen_hasSum_detectProbAt`: the detection probabilities sum to `1` for every target
  with `1 ≤ |y|`.
- `fastScheduleGen_not_summable_of_ge`: the expected detection-time series diverges whenever
  `1 ≤ a * (1 - p)`.
- `fastScheduleGen_competitiveRatio_sSup`: exact expected competitive ratio `fastGenCR a p` for
  arbitrary `a ∈ (1, 1 / (1 - p))`.
- `fastGenCR_ge_fastCR` and `fastGenCR_eq_fastCR`: `a = 2 / (2 - p)` uniquely minimizes
  `fastGenCR a p` at `fastCR p = 8 / p + p / (2 - p)`.
- `fastSchedule_expectedCompetitiveRatio_le` and `fastSchedule_competitiveRatio_sSup` (Theorem 1):
  Algorithm 1 has expected competitive ratio `8 / p + p / (2 - p)` over all targets with `1 ≤ |y|`.
- `fastCR_one`: specialization `fastCR 1 = 9` recovering classical cow-path search.
-/

namespace Papers.arxiv_2505_09429

public section

/-- Optimal expansion ratio `a = 2 / (2 - p)` used by Algorithm 1 (Fast Approach). -/
public noncomputable abbrev fastExpansionRatio (p : ℝ) : ℝ :=
  2 / (2 - p)

/-- Expected competitive ratio of Algorithm 1 with a general expansion ratio `a` and fast
detection probability `p`. -/
public noncomputable abbrev fastGenCR (a p : ℝ) : ℝ :=
  2 * a ^ 2 * p / ((a - 1) * (1 + a * (p - 1))) + p / (2 - p)

/-- The `k`-th motion leg of Algorithm 1 with expansion ratio `a`: round `i = k / 2` consists of
the outward leg `0 → (-1)^(i+1) * a^i` (`k = 2i`) and the return leg `(-1)^(i+1) * a^i → 0`
(`k = 2i + 1`), both at speed `1`. -/
public def fastLeg (a : ℝ) (k : ℕ) : SearchLeg :=
  let i := k / 2
  let endpoint := (-1 : ℝ) ^ (i + 1) * a ^ i
  if k % 2 = 0 then ⟨0, endpoint, .fast⟩ else ⟨endpoint, 0, .fast⟩

/-- Algorithm 1 (`\label{alg:fast}`, Fast Approach) parameterized by expansion ratio `a`. -/
public def fastScheduleGen (a : ℝ) : SearchSchedule where
  leg := fastLeg a
  start_zero := by simp [fastLeg]
  continuous_leg k := by
    unfold fastLeg
    by_cases h : k % 2 = 0
    · have h1 : (k + 1) % 2 = 1 := by omega
      have h2 : (k + 1) / 2 = k / 2 := by omega
      simp [h, h1, h2]
    · have h1 : (k + 1) % 2 = 0 := by omega
      simp [h, h1]

/-- Algorithm 1 (`\label{alg:fast}`, Fast Approach) with optimal expansion ratio
`a = 2 / (2 - p)`. -/
public noncomputable def fastSchedule (p : ℝ) : SearchSchedule :=
  fastScheduleGen (fastExpansionRatio p)

/-- Characterization of `fastSchedule` as `fastScheduleGen` at `fastExpansionRatio p`. -/
public theorem fastSchedule_eq_gen (p : ℝ) :
    fastSchedule p = fastScheduleGen (fastExpansionRatio p) := by rfl

/-- Outward leg of round `i` in `fastScheduleGen a`. -/
@[simp]
public theorem fastScheduleGen_leg_even (a : ℝ) (i : ℕ) :
    (fastScheduleGen a).leg (2 * i) = ⟨0, (-1 : ℝ) ^ (i + 1) * a ^ i, .fast⟩ := by
  simp [fastScheduleGen, fastLeg]

/-- Return leg of round `i` in `fastScheduleGen a`. -/
@[simp]
public theorem fastScheduleGen_leg_odd (a : ℝ) (i : ℕ) :
    (fastScheduleGen a).leg (2 * i + 1) = ⟨(-1 : ℝ) ^ (i + 1) * a ^ i, 0, .fast⟩ := by
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  simp [fastScheduleGen, fastLeg, h1, h2]

private lemma fastScheduleGen_legDuration_even {a : ℝ} (ha : 0 ≤ a) (v : ℝ) (i : ℕ) :
    legDuration v ((fastScheduleGen a).leg (2 * i)) = a ^ i := by
  rw [fastScheduleGen_leg_even, legDuration_fast, sub_zero, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg (pow_nonneg ha i)]

private lemma fastScheduleGen_legDuration_odd {a : ℝ} (ha : 0 ≤ a) (v : ℝ) (i : ℕ) :
    legDuration v ((fastScheduleGen a).leg (2 * i + 1)) = a ^ i := by
  rw [fastScheduleGen_leg_odd, legDuration_fast, zero_sub, abs_neg, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul, abs_of_nonneg (pow_nonneg ha i)]

/-- Cumulative time elapsed before round `m` begins in `fastScheduleGen a`. -/
public theorem fastScheduleGen_legStartTime_even {a : ℝ} (ha : 1 < a) (v : ℝ) (m : ℕ) :
    legStartTime v (fastScheduleGen a) (2 * m) = 2 * (a ^ m - 1) / (a - 1) := by
  have ha0 : 0 ≤ a := by linarith
  have hne : a - 1 ≠ 0 := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, legStartTime_succ, legStartTime_succ, ih,
      fastScheduleGen_legDuration_even ha0, fastScheduleGen_legDuration_odd ha0]
    field_simp [hne]
    ring

/-- Cumulative time elapsed before the return leg of round `m` in `fastScheduleGen a`. -/
public theorem fastScheduleGen_legStartTime_odd {a : ℝ} (ha : 1 < a) (v : ℝ) (m : ℕ) :
    legStartTime v (fastScheduleGen a) (2 * m + 1) = 2 * (a ^ m - 1) / (a - 1) + a ^ m := by
  rw [legStartTime_succ, fastScheduleGen_legStartTime_even ha,
    fastScheduleGen_legDuration_even (by linarith)]

private lemma neg_one_pow_succ_eq_sign (i : ℕ) :
    ((-1 : ℝ) ^ (i + 1) = -1 ∧ Even i) ∨ ((-1 : ℝ) ^ (i + 1) = 1 ∧ Odd i) := by
  rcases Nat.even_or_odd i with hi | hi
  · left
    refine ⟨?_, hi⟩
    rw [pow_succ, hi.neg_one_pow]
    ring
  · right
    refine ⟨?_, hi⟩
    rw [pow_succ, hi.neg_one_pow]
    ring

private lemma fast_passes_even_iff {a y : ℝ} (ha : 0 < a) (hy : y ≠ 0) (i : ℕ) :
    passesLeg ((fastScheduleGen a).leg (2 * i)) y ↔
      ((-1 : ℝ) ^ (i + 1) * |y| = y) ∧ |y| ≤ a ^ i := by
  rw [fastScheduleGen_leg_even]
  have hpow : 0 < a ^ i := pow_pos ha i
  rcases neg_one_pow_succ_eq_sign i with ⟨hs, _⟩ | ⟨hs, _⟩
  · rw [hs, neg_one_mul, neg_one_mul, passesLeg_of_ge (by linarith)]
    constructor
    · rintro ⟨h1, h2⟩
      rw [abs_of_neg h2]
      exact ⟨by ring, by linarith⟩
    · rintro ⟨h1, h2⟩
      have hneg : y < 0 := by
        have hpos : 0 < |y| := abs_pos.mpr hy
        linarith
      rw [abs_of_neg hneg] at h2
      exact ⟨by linarith, hneg⟩
  · rw [hs, one_mul, one_mul, passesLeg_of_le (by linarith)]
    constructor
    · rintro ⟨h1, h2⟩
      rw [abs_of_pos h1]
      exact ⟨rfl, h2⟩
    · rintro ⟨h1, h2⟩
      have hpos : 0 < y := by
        have hp : 0 < |y| := abs_pos.mpr hy
        linarith
      rw [abs_of_pos hpos] at h2
      exact ⟨hpos, h2⟩

private lemma fast_passes_odd_iff {a y : ℝ} (ha : 0 < a) (hy : y ≠ 0) (i : ℕ) :
    passesLeg ((fastScheduleGen a).leg (2 * i + 1)) y ↔
      ((-1 : ℝ) ^ (i + 1) * |y| = y) ∧ |y| < a ^ i := by
  rw [fastScheduleGen_leg_odd]
  have hpow : 0 < a ^ i := pow_pos ha i
  rcases neg_one_pow_succ_eq_sign i with ⟨hs, _⟩ | ⟨hs, _⟩
  · rw [hs, neg_one_mul, neg_one_mul, passesLeg_of_le (by linarith)]
    constructor
    · rintro ⟨h1, h2⟩
      have hneg : y < 0 := lt_of_le_of_ne h2 hy
      rw [abs_of_neg hneg]
      exact ⟨by ring, by linarith⟩
    · rintro ⟨h1, h2⟩
      have hneg : y < 0 := by
        have hp : 0 < |y| := abs_pos.mpr hy
        linarith
      rw [abs_of_neg hneg] at h2
      exact ⟨by linarith, le_of_lt hneg⟩
  · rw [hs, one_mul, one_mul, passesLeg_of_ge (by linarith)]
    constructor
    · rintro ⟨h1, h2⟩
      have hpos : 0 < y := lt_of_le_of_ne h1 hy.symm
      rw [abs_of_pos hpos]
      exact ⟨rfl, h2⟩
    · rintro ⟨h1, h2⟩
      have hpos : 0 < y := by
        have hp : 0 < |y| := abs_pos.mpr hy
        linarith
      rw [abs_of_pos hpos] at h2
      exact ⟨le_of_lt hpos, h2⟩

private lemma fast_hitTime_even {a y : ℝ} (ha : 1 < a) (v : ℝ) (i : ℕ) :
    hitTime v (fastScheduleGen a) y (2 * i) = 2 * (a ^ i - 1) / (a - 1) + |y| := by
  rw [hitTime_eq_add_div, fastScheduleGen_legStartTime_even ha, fastScheduleGen_leg_even]
  simp

private lemma fast_hitTime_odd {a y : ℝ} (ha : 1 < a) (v : ℝ) (i : ℕ)
    (hs : (-1 : ℝ) ^ (i + 1) * |y| = y) (hle : |y| ≤ a ^ i) :
    hitTime v (fastScheduleGen a) y (2 * i + 1) =
      2 * (a ^ (i + 1) - 1) / (a - 1) - |y| := by
  have hne : a - 1 ≠ 0 := by linarith
  rw [hitTime_eq_add_div, fastScheduleGen_legStartTime_odd ha, fastScheduleGen_leg_odd,
    legSpeed_fast, div_one]
  have habs : |y - (-1 : ℝ) ^ (i + 1) * a ^ i| = a ^ i - |y| := by
    conv_lhs => rw [← hs]
    have hfac : (-1 : ℝ) ^ (i + 1) * |y| - (-1 : ℝ) ^ (i + 1) * a ^ i =
        (-1 : ℝ) ^ (i + 1) * (|y| - a ^ i) := by ring
    rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonpos (by linarith)]
    ring
  rw [habs]
  field_simp [hne]
  ring

/-- Existence of the unique first round `r₀` reaching target `y` (`1 ≤ |y|`). -/
private lemma exists_first_round {a y : ℝ} (ha : 1 < a) (hy : 1 ≤ |y|) :
    ∃ r₀ : ℕ, ((-1 : ℝ) ^ (r₀ + 1) * |y| = y) ∧ |y| ≤ a ^ r₀ ∧
      (2 ≤ r₀ → a ^ (r₀ - 2) < |y|) := by
  have hne : y ≠ 0 := by rintro rfl; norm_num at hy
  have hgrow : ∃ n : ℕ, |y| ≤ a ^ n := by
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt ha) |y|).exists
    exact ⟨n, hn⟩
  rcases lt_or_gt_of_ne hne with hyneg | hypos
  · have hex : ∃ m : ℕ, |y| ≤ a ^ (2 * m) := by
      obtain ⟨n, hn⟩ := hgrow
      refine ⟨n, le_trans hn (pow_le_pow_right₀ (le_of_lt ha) (by omega))⟩
    classical
    let m₀ := Nat.find hex
    have hm₀ : |y| ≤ a ^ (2 * m₀) := Nat.find_spec hex
    refine ⟨2 * m₀, ?_, hm₀, ?_⟩
    · rw [pow_succ, (even_two_mul m₀).neg_one_pow, abs_of_neg hyneg]
      ring
    · intro hge
      have hmpos : 0 < m₀ := by omega
      have hlt : ¬ |y| ≤ a ^ (2 * (m₀ - 1)) := Nat.find_min hex (by omega)
      have heq : 2 * m₀ - 2 = 2 * (m₀ - 1) := by omega
      rw [heq]
      exact lt_of_not_ge hlt
  · have hex : ∃ m : ℕ, |y| ≤ a ^ (2 * m + 1) := by
      obtain ⟨n, hn⟩ := hgrow
      refine ⟨n, le_trans hn (pow_le_pow_right₀ (le_of_lt ha) (by omega))⟩
    classical
    let m₀ := Nat.find hex
    have hm₀ : |y| ≤ a ^ (2 * m₀ + 1) := Nat.find_spec hex
    refine ⟨2 * m₀ + 1, ?_, hm₀, ?_⟩
    · rw [pow_succ, (odd_two_mul_add_one m₀).neg_one_pow, abs_of_pos hypos]
      ring
    · intro hge
      have hmpos : 0 < m₀ := by omega
      have hlt : ¬ |y| ≤ a ^ (2 * (m₀ - 1) + 1) := Nat.find_min hex (by omega)
      have heq : 2 * m₀ + 1 - 2 = 2 * (m₀ - 1) + 1 := by omega
      rw [heq]
      exact lt_of_not_ge hlt

private lemma sign_parity_eq_iff (r₀ j : ℕ) :
    ((-1 : ℝ) ^ (j + 1) = (-1 : ℝ) ^ (r₀ + 1)) ↔ j % 2 = r₀ % 2 := by
  rcases neg_one_pow_succ_eq_sign r₀ with ⟨hr, hre⟩ | ⟨hr, hro⟩ <;>
    rcases neg_one_pow_succ_eq_sign j with ⟨hj, hje⟩ | ⟨hj, hjo⟩ <;>
    rw [hr, hj]
  · simp [Nat.even_iff.mp hre, Nat.even_iff.mp hje]
  · simp [Nat.even_iff.mp hre, Nat.odd_iff.mp hjo]
    norm_num
  · simp [Nat.odd_iff.mp hro, Nat.even_iff.mp hje]
    norm_num
  · simp [Nat.odd_iff.mp hro, Nat.odd_iff.mp hjo]

private lemma fast_not_passes_before_first {a y : ℝ} {r₀ : ℕ}
    (ha : 1 < a) (hy : 1 ≤ |y|) (hs : (-1 : ℝ) ^ (r₀ + 1) * |y| = y)
    (hprev : 2 ≤ r₀ → a ^ (r₀ - 2) < |y|) {k : ℕ} (hk : k < 2 * r₀) :
    ¬ passesLeg ((fastScheduleGen a).leg k) y := by
  have hyne : y ≠ 0 := by rintro rfl; norm_num at hy
  have ha0 : 0 < a := by linarith
  have hypos : 0 < |y| := by linarith
  have hk_div : k / 2 < r₀ := by omega
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · have h2 : k = 2 * j := by omega
    rw [h2, fast_passes_even_iff ha0 hyne]
    rintro ⟨hsj, hle⟩
    have hpar : j % 2 = r₀ % 2 := by
      rw [← sign_parity_eq_iff r₀ j]
      have : (-1 : ℝ) ^ (j + 1) * |y| = (-1 : ℝ) ^ (r₀ + 1) * |y| := hsj.trans hs.symm
      exact mul_right_cancel₀ (ne_of_gt hypos) this
    have hjlt : j < r₀ := by omega
    have hjle : j + 2 ≤ r₀ := by omega
    have hpow : a ^ j ≤ a ^ (r₀ - 2) := pow_le_pow_right₀ (le_of_lt ha) (by omega)
    linarith [hprev (by omega)]
  · have h2 : k = 2 * j + 1 := by omega
    rw [h2, fast_passes_odd_iff ha0 hyne]
    rintro ⟨hsj, hlt⟩
    have hpar : j % 2 = r₀ % 2 := by
      rw [← sign_parity_eq_iff r₀ j]
      have : (-1 : ℝ) ^ (j + 1) * |y| = (-1 : ℝ) ^ (r₀ + 1) * |y| := hsj.trans hs.symm
      exact mul_right_cancel₀ (ne_of_gt hypos) this
    have hjlt : j < r₀ := by omega
    have hjle : j + 2 ≤ r₀ := by omega
    have hpow : a ^ j ≤ a ^ (r₀ - 2) := pow_le_pow_right₀ (le_of_lt ha) (by omega)
    linarith [hprev (by omega)]

/-- Indexing map sending the `k`-th pass index (starting at `r₀`) to the corresponding leg index
in `fastScheduleGen a` for an interior target (`|y| < a ^ r₀`). -/
private def fastPassLeg (r₀ k : ℕ) : ℕ :=
  2 * (r₀ + 2 * (k / 2)) + k % 2

private lemma fastPassLeg_strictMono (r₀ : ℕ) : StrictMono (fastPassLeg r₀) := by
  intro k₁ k₂ hlt
  unfold fastPassLeg
  omega

private lemma fastPassLeg_even (r₀ m : ℕ) :
    fastPassLeg r₀ (2 * m) = 2 * (r₀ + 2 * m) := by
  unfold fastPassLeg; omega

private lemma fastPassLeg_odd (r₀ m : ℕ) :
    fastPassLeg r₀ (2 * m + 1) = 2 * (r₀ + 2 * m) + 1 := by
  unfold fastPassLeg; omega

private lemma fast_passes_iff_mem_range_interior {a y : ℝ} {r₀ : ℕ}
    (ha : 1 < a) (hy : 1 ≤ |y|) (hs : (-1 : ℝ) ^ (r₀ + 1) * |y| = y)
    (hlt : |y| < a ^ r₀) (hprev : 2 ≤ r₀ → a ^ (r₀ - 2) < |y|) (n : ℕ) :
    passesLeg ((fastScheduleGen a).leg n) y ↔ ∃ k : ℕ, fastPassLeg r₀ k = n := by
  have hyne : y ≠ 0 := by rintro rfl; norm_num at hy
  have ha0 : 0 < a := by linarith
  have hypos : 0 < |y| := by linarith
  constructor
  · intro hp
    have hge : 2 * r₀ ≤ n := by
      by_contra hlt'
      exact fast_not_passes_before_first ha hy hs hprev (lt_of_not_ge hlt') hp
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hn : n = 2 * j := by omega
      rw [hn, fast_passes_even_iff ha0 hyne] at hp
      have hpar : j % 2 = r₀ % 2 := by
        rw [← sign_parity_eq_iff r₀ j]
        exact mul_right_cancel₀ (ne_of_gt hypos) (hp.1.trans hs.symm)
      refine ⟨2 * ((j - r₀) / 2), ?_⟩
      rw [fastPassLeg_even]; omega
    · have hn : n = 2 * j + 1 := by omega
      rw [hn, fast_passes_odd_iff ha0 hyne] at hp
      have hpar : j % 2 = r₀ % 2 := by
        rw [← sign_parity_eq_iff r₀ j]
        exact mul_right_cancel₀ (ne_of_gt hypos) (hp.1.trans hs.symm)
      refine ⟨2 * ((j - r₀) / 2) + 1, ?_⟩
      rw [fastPassLeg_odd]; omega
  · rintro ⟨k, rfl⟩
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hk : k = 2 * m := by omega
      rw [hk, fastPassLeg_even, fast_passes_even_iff ha0 hyne]
      refine ⟨?_, le_trans (le_of_lt hlt) (pow_le_pow_right₀ (le_of_lt ha) (by omega))⟩
      have hpar : (r₀ + 2 * m) % 2 = r₀ % 2 := by omega
      rw [(sign_parity_eq_iff r₀ (r₀ + 2 * m)).mpr hpar]
      exact hs
    · have hk : k = 2 * m + 1 := by omega
      rw [hk, fastPassLeg_odd, fast_passes_odd_iff ha0 hyne]
      refine ⟨?_, lt_of_lt_of_le hlt (pow_le_pow_right₀ (le_of_lt ha) (by omega))⟩
      have hpar : (r₀ + 2 * m) % 2 = r₀ % 2 := by omega
      rw [(sign_parity_eq_iff r₀ (r₀ + 2 * m)).mpr hpar]
      exact hs

private lemma fast_survivalBefore_interior {a p y : ℝ} {r₀ : ℕ}
    (ha : 1 < a) (hy : 1 ≤ |y|) (hs : (-1 : ℝ) ^ (r₀ + 1) * |y| = y)
    (hlt : |y| < a ^ r₀) (hprev : 2 ≤ r₀ → a ^ (r₀ - 2) < |y|) (k : ℕ) :
    survivalBefore p (fastScheduleGen a) y (fastPassLeg r₀ k) = (1 - p) ^ k := by
  have hpass := fast_passes_iff_mem_range_interior ha hy hs hlt hprev
  have hmono := fastPassLeg_strictMono r₀
  have hmode : ∀ n, ((fastScheduleGen a).leg n).mode = .fast := by
    intro n
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
    · have : n = 2 * j := by omega
      simp [this]
    · have : n = 2 * j + 1 := by omega
      simp [this]
  classical
  have hprod_id : ∀ n, survivalBefore p (fastScheduleGen a) y n =
      ∏ j ∈ (Finset.range n).filter (fun j ↦ passesLeg ((fastScheduleGen a).leg j) y),
        (1 - p) := by
    intro n
    rw [survivalBefore_eq_prod_range]
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range n)
      (fun j ↦ passesLeg ((fastScheduleGen a).leg j) y)]
    have h1 : ∏ j ∈ (Finset.range n).filter (fun j ↦ passesLeg ((fastScheduleGen a).leg j) y),
        (1 - legDetectProb p (fastScheduleGen a) y j) =
        ∏ j ∈ (Finset.range n).filter (fun j ↦ passesLeg ((fastScheduleGen a).leg j) y),
        (1 - p) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      rw [legDetectProb_fast_of_passes (hmode j) hj.2]
    have h2 : ∏ j ∈ (Finset.range n).filter (fun j ↦ ¬ passesLeg ((fastScheduleGen a).leg j) y),
        (1 - legDetectProb p (fastScheduleGen a) y j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      rw [legDetectProb_of_not_passes hj.2, sub_zero]
    rw [h1, h2, mul_one]
  rw [hprod_id]
  have hcard : ((Finset.range (fastPassLeg r₀ k)).filter
      (fun j ↦ passesLeg ((fastScheduleGen a).leg j) y)).card = k := by
    have heq : (Finset.range (fastPassLeg r₀ k)).filter
        (fun j ↦ passesLeg ((fastScheduleGen a).leg j) y) =
        (Finset.range k).image (fastPassLeg r₀) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hpass]
      constructor
      · rintro ⟨hjl, ⟨m, rfl⟩⟩
        exact ⟨m, hmono.lt_iff_lt.mp hjl, rfl⟩
      · rintro ⟨m, hmk, rfl⟩
        exact ⟨hmono hmk, ⟨m, rfl⟩⟩
    rw [heq, Finset.card_image_of_injective _ hmono.injective, Finset.card_range]
  rw [Finset.prod_const, hcard]

private lemma fast_detectProbAt_interior {a p y : ℝ} {r₀ : ℕ}
    (ha : 1 < a) (hy : 1 ≤ |y|) (hs : (-1 : ℝ) ^ (r₀ + 1) * |y| = y)
    (hlt : |y| < a ^ r₀) (hprev : 2 ≤ r₀ → a ^ (r₀ - 2) < |y|) (k : ℕ) :
    detectProbAt p (fastScheduleGen a) y (fastPassLeg r₀ k) = p * (1 - p) ^ k := by
  have hp : passesLeg ((fastScheduleGen a).leg (fastPassLeg r₀ k)) y :=
    (fast_passes_iff_mem_range_interior ha hy hs hlt hprev _).mpr ⟨k, rfl⟩
  have hmode : ((fastScheduleGen a).leg (fastPassLeg r₀ k)).mode = .fast := by
    rcases Nat.even_or_odd (fastPassLeg r₀ k) with ⟨j, hj⟩ | ⟨j, hj⟩
    · have : fastPassLeg r₀ k = 2 * j := by omega
      simp [this]
    · have : fastPassLeg r₀ k = 2 * j + 1 := by omega
      simp [this]
  rw [detectProbAt_eq_mul, fast_survivalBefore_interior ha hy hs hlt hprev k,
    legDetectProb_fast_of_passes hmode hp, mul_comm]

private lemma fast_hitTime_interior {a y : ℝ} {r₀ : ℕ}
    (ha : 1 < a) (hs : (-1 : ℝ) ^ (r₀ + 1) * |y| = y)
    (hlt : |y| < a ^ r₀) (k : ℕ) :
    hitTime 1 (fastScheduleGen a) y (fastPassLeg r₀ k) =
      2 * (a ^ (r₀ + k) - 1) / (a - 1) + (-1 : ℝ) ^ k * |y| := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hk : k = 2 * m := by omega
    rw [hk, fastPassLeg_even, fast_hitTime_even ha, (even_two_mul m).neg_one_pow, one_mul]
  · have hk : k = 2 * m + 1 := by omega
    have hpar : (r₀ + 2 * m) % 2 = r₀ % 2 := by omega
    have hsm : (-1 : ℝ) ^ (r₀ + 2 * m + 1) * |y| = y := by
      rw [(sign_parity_eq_iff r₀ (r₀ + 2 * m)).mpr hpar]
      exact hs
    have hle : |y| ≤ a ^ (r₀ + 2 * m) :=
      le_trans (le_of_lt hlt) (pow_le_pow_right₀ (le_of_lt ha) (by omega))
    rw [hk, fastPassLeg_odd, fast_hitTime_odd ha 1 (r₀ + 2 * m) hsm hle,
      (odd_two_mul_add_one m).neg_one_pow, neg_one_mul]
    have hexp : r₀ + 2 * m + 1 = r₀ + (2 * m + 1) := by omega
    rw [hexp]
    ring

private lemma hasSum_fast_geom_series {a p d : ℝ} (ha : 1 < a) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hconv : a * (1 - p) < 1) (r₀ : ℕ) :
    HasSum
      (fun k : ℕ ↦ p * (1 - p) ^ k * (2 * (a ^ (r₀ + k) - 1) / (a - 1) + (-1 : ℝ) ^ k * d))
      (2 * p * a ^ r₀ / ((a - 1) * (1 - a * (1 - p))) - 2 / (a - 1) + p * d / (2 - p)) := by
  have h1 : ‖a * (1 - p)‖ < 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    exact hconv
  have h2 : ‖(1 : ℝ) - p‖ < 1 := by
    rw [Real.norm_of_nonneg (by linarith)]
    linarith
  have h3 : ‖-(1 - p)‖ < 1 := by
    rw [norm_neg, Real.norm_of_nonneg (by linarith)]
    linarith
  have hs1 : HasSum (fun k : ℕ ↦ (2 * p * a ^ r₀ / (a - 1)) * (a * (1 - p)) ^ k)
      ((2 * p * a ^ r₀ / (a - 1)) * (1 - a * (1 - p))⁻¹) :=
    (hasSum_geometric_of_norm_lt_one h1).mul_left _
  have hs2 : HasSum (fun k : ℕ ↦ (2 * p / (a - 1)) * (1 - p) ^ k)
      ((2 * p / (a - 1)) * (1 - (1 - p))⁻¹) :=
    (hasSum_geometric_of_norm_lt_one h2).mul_left _
  have hs3 : HasSum (fun k : ℕ ↦ (p * d) * (-(1 - p)) ^ k)
      ((p * d) * (1 - (-(1 - p)))⁻¹) :=
    (hasSum_geometric_of_norm_lt_one h3).mul_left _
  have hcomb := (hs1.sub hs2).add hs3
  have hfun : (fun k : ℕ ↦
      ((2 * p * a ^ r₀ / (a - 1)) * (a * (1 - p)) ^ k - (2 * p / (a - 1)) * (1 - p) ^ k) +
      (p * d) * (-(1 - p)) ^ k) =
      (fun k : ℕ ↦ p * (1 - p) ^ k *
        (2 * (a ^ (r₀ + k) - 1) / (a - 1) + (-1 : ℝ) ^ k * d)) := by
    ext k
    have hpow1 : a ^ (r₀ + k) = a ^ r₀ * a ^ k := pow_add a r₀ k
    have hpow2 : (a * (1 - p)) ^ k = a ^ k * (1 - p) ^ k := mul_pow a (1 - p) k
    have hpow3 : (-(1 - p)) ^ k = (-1 : ℝ) ^ k * (1 - p) ^ k := by
      rw [show -(1 - p) = (-1 : ℝ) * (1 - p) by ring, mul_pow]
    rw [hpow1, hpow2, hpow3]
    have ha1 : a - 1 ≠ 0 := by linarith
    field_simp [ha1]
  have hval : ((2 * p * a ^ r₀ / (a - 1)) * (1 - a * (1 - p))⁻¹ -
      (2 * p / (a - 1)) * (1 - (1 - p))⁻¹) + (p * d) * (1 - (-(1 - p)))⁻¹ =
      2 * p * a ^ r₀ / ((a - 1) * (1 - a * (1 - p))) - 2 / (a - 1) + p * d / (2 - p) := by
    have ha1 : a - 1 ≠ 0 := by linarith
    have hpne : p ≠ 0 := ne_of_gt hp0
    have h2p : 2 - p ≠ 0 := by linarith
    have hc : 1 - a * (1 - p) ≠ 0 := by linarith
    have h1p : 1 - (1 - p) = p := by ring
    have h1np : 1 - -(1 - p) = 2 - p := by ring
    rw [h1p, h1np]
    field_simp [ha1, hpne, h2p, hc]
  rw [hfun, hval] at hcomb
  exact hcomb

private lemma hasSum_comp_of_support_subset_range {f : ℕ → ℝ} {g : ℕ → ℕ} {a : ℝ}
    (hg : Function.Injective g) (hsupp : Function.support f ⊆ Set.range g) :
    HasSum (fun k ↦ f (g k)) a ↔ HasSum f a :=
  hg.hasSum_iff fun _ hn ↦ by_contra fun hne ↦ hn (hsupp hne)

/-- Exact closed form of the expected detection time of `fastScheduleGen a` for an interior target
(`|y| < a ^ r₀`, where `r₀` is the first round reaching `y`). -/
private lemma fast_expectedDetectionTime_interior {a p y : ℝ} {r₀ : ℕ}
    (ha : 1 < a) (hp0 : 0 < p) (hp1 : p ≤ 1) (hconv : a * (1 - p) < 1)
    (hy : 1 ≤ |y|) (hs : (-1 : ℝ) ^ (r₀ + 1) * |y| = y)
    (hlt : |y| < a ^ r₀) (hprev : 2 ≤ r₀ → a ^ (r₀ - 2) < |y|) :
    expectedDetectionTime 1 p (fastScheduleGen a) y =
      2 * p * a ^ r₀ / ((a - 1) * (1 - a * (1 - p))) - 2 / (a - 1) + p * |y| / (2 - p) := by
  have hpass := fast_passes_iff_mem_range_interior ha hy hs hlt hprev
  have hmono := fastPassLeg_strictMono r₀
  have hsum := hasSum_fast_geom_series (d := |y|) ha hp0 hp1 hconv r₀
  have hsupp : Function.support (fun n ↦ detectProbAt p (fastScheduleGen a) y n *
      hitTime 1 (fastScheduleGen a) y n) ⊆ Set.range (fastPassLeg r₀) := by
    intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    by_contra hnr
    have hnp : ¬ passesLeg ((fastScheduleGen a).leg n) y := by
      rw [hpass]
      exact fun ⟨k, hk⟩ ↦ hnr ⟨k, hk⟩
    exact hn (by simp [detectProbAt_of_not_passes hnp])
  have hcomp : HasSum (fun k ↦ detectProbAt p (fastScheduleGen a) y (fastPassLeg r₀ k) *
      hitTime 1 (fastScheduleGen a) y (fastPassLeg r₀ k))
      (2 * p * a ^ r₀ / ((a - 1) * (1 - a * (1 - p))) - 2 / (a - 1) + p * |y| / (2 - p)) := by
    convert hsum using 1
    ext k
    rw [fast_detectProbAt_interior ha hy hs hlt hprev k, fast_hitTime_interior ha hs hlt k]
  rw [expectedDetectionTime_eq_tsum]
  exact ((hasSum_comp_of_support_subset_range hmono.injective hsupp).mp hcomp).tsum_eq

/-- Indexing map for a turnaround target `|y| = a ^ r₀`: pass `0` is the single outward turnaround
leg `2 * r₀`, and pass `k + 1` is `fastPassLeg (r₀ + 2) k`. -/
private def fastPassLegTurn (r₀ : ℕ) : ℕ → ℕ
  | 0 => 2 * r₀
  | k + 1 => fastPassLeg (r₀ + 2) k

private lemma fastPassLegTurn_strictMono (r₀ : ℕ) : StrictMono (fastPassLegTurn r₀) := by
  intro k₁ k₂ hlt
  cases k₁ with
  | zero =>
    cases k₂ with
    | zero => omega
    | succ m =>
      simp only [fastPassLegTurn, fastPassLeg]
      omega
  | succ m₁ =>
    cases k₂ with
    | zero => omega
    | succ m₂ =>
      simp only [fastPassLegTurn]
      exact fastPassLeg_strictMono (r₀ + 2) (by omega)

private lemma fast_passes_iff_mem_range_turn {a y : ℝ} {r₀ : ℕ}
    (ha : 1 < a) (hy : 1 ≤ |y|) (hs : (-1 : ℝ) ^ (r₀ + 1) * |y| = y)
    (heq : |y| = a ^ r₀) (hprev : 2 ≤ r₀ → a ^ (r₀ - 2) < |y|) (n : ℕ) :
    passesLeg ((fastScheduleGen a).leg n) y ↔ ∃ k : ℕ, fastPassLegTurn r₀ k = n := by
  have hyne : y ≠ 0 := by rintro rfl; norm_num at hy
  have ha0 : 0 < a := by linarith
  have hypos : 0 < |y| := by linarith
  constructor
  · intro hp
    have hge : 2 * r₀ ≤ n := by
      by_contra hlt'
      exact fast_not_passes_before_first ha hy hs hprev (lt_of_not_ge hlt') hp
    by_cases h0 : n = 2 * r₀
    · exact ⟨0, h0.symm⟩
    · have hne1 : n ≠ 2 * r₀ + 1 := by
        intro h1
        rw [h1, fast_passes_odd_iff ha0 hyne] at hp
        linarith [hp.2, heq]
      rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hn : n = 2 * j := by omega
        rw [hn, fast_passes_even_iff ha0 hyne] at hp
        have hpar : j % 2 = r₀ % 2 := by
          rw [← sign_parity_eq_iff r₀ j]
          exact mul_right_cancel₀ (ne_of_gt hypos) (hp.1.trans hs.symm)
        have hjge : r₀ + 2 ≤ j := by omega
        refine ⟨2 * ((j - (r₀ + 2)) / 2) + 1, ?_⟩
        simp only [fastPassLegTurn, fastPassLeg_even]
        omega
      · have hn : n = 2 * j + 1 := by omega
        rw [hn, fast_passes_odd_iff ha0 hyne] at hp
        have hpar : j % 2 = r₀ % 2 := by
          rw [← sign_parity_eq_iff r₀ j]
          exact mul_right_cancel₀ (ne_of_gt hypos) (hp.1.trans hs.symm)
        have hjge : r₀ + 2 ≤ j := by omega
        refine ⟨2 * ((j - (r₀ + 2)) / 2) + 2, ?_⟩
        simp only [fastPassLegTurn, fastPassLeg_odd]
        omega
  · rintro ⟨k, rfl⟩
    cases k with
    | zero =>
      simp only [fastPassLegTurn]
      rw [fast_passes_even_iff ha0 hyne]
      exact ⟨hs, le_of_eq heq⟩
    | succ m =>
      simp only [fastPassLegTurn]
      rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hm : m = 2 * q := by omega
        rw [hm, fastPassLeg_even, fast_passes_even_iff ha0 hyne]
        refine ⟨?_, ?_⟩
        · have hpar : (r₀ + 2 + 2 * q) % 2 = r₀ % 2 := by omega
          rw [(sign_parity_eq_iff r₀ (r₀ + 2 + 2 * q)).mpr hpar]
          exact hs
        · rw [heq]
          exact pow_le_pow_right₀ (le_of_lt ha) (by omega)
      · have hm : m = 2 * q + 1 := by omega
        rw [hm, fastPassLeg_odd, fast_passes_odd_iff ha0 hyne]
        refine ⟨?_, ?_⟩
        · have hpar : (r₀ + 2 + 2 * q) % 2 = r₀ % 2 := by omega
          rw [(sign_parity_eq_iff r₀ (r₀ + 2 + 2 * q)).mpr hpar]
          exact hs
        · rw [heq]
          exact pow_lt_pow_right₀ ha (by omega)

private lemma fast_detectProbAt_turn {a p y : ℝ} {r₀ : ℕ}
    (ha : 1 < a) (hy : 1 ≤ |y|) (hs : (-1 : ℝ) ^ (r₀ + 1) * |y| = y)
    (heq : |y| = a ^ r₀) (hprev : 2 ≤ r₀ → a ^ (r₀ - 2) < |y|) (k : ℕ) :
    detectProbAt p (fastScheduleGen a) y (fastPassLegTurn r₀ k) = p * (1 - p) ^ k := by
  have hpass := fast_passes_iff_mem_range_turn ha hy hs heq hprev
  have hmono := fastPassLegTurn_strictMono r₀
  have hmode : ∀ n, ((fastScheduleGen a).leg n).mode = .fast := by
    intro n
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
    · have : n = 2 * j := by omega
      simp [this]
    · have : n = 2 * j + 1 := by omega
      simp [this]
  have hsurv : survivalBefore p (fastScheduleGen a) y (fastPassLegTurn r₀ k) = (1 - p) ^ k := by
    rw [survivalBefore_eq_prod_range]
    classical
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (fastPassLegTurn r₀ k))
      (fun j ↦ passesLeg ((fastScheduleGen a).leg j) y)]
    have h1 : ∏ j ∈ (Finset.range (fastPassLegTurn r₀ k)).filter
        (fun j ↦ passesLeg ((fastScheduleGen a).leg j) y),
        (1 - legDetectProb p (fastScheduleGen a) y j) =
        ∏ j ∈ (Finset.range (fastPassLegTurn r₀ k)).filter
        (fun j ↦ passesLeg ((fastScheduleGen a).leg j) y), (1 - p) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      rw [legDetectProb_fast_of_passes (hmode j) hj.2]
    have h2 : ∏ j ∈ (Finset.range (fastPassLegTurn r₀ k)).filter
        (fun j ↦ ¬ passesLeg ((fastScheduleGen a).leg j) y),
        (1 - legDetectProb p (fastScheduleGen a) y j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      rw [legDetectProb_of_not_passes hj.2, sub_zero]
    rw [h1, h2, mul_one]
    have hfilt : (Finset.range (fastPassLegTurn r₀ k)).filter
        (fun j ↦ passesLeg ((fastScheduleGen a).leg j) y) =
        (Finset.range k).image (fastPassLegTurn r₀) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hpass]
      constructor
      · rintro ⟨hjl, ⟨m, rfl⟩⟩
        exact ⟨m, hmono.lt_iff_lt.mp hjl, rfl⟩
      · rintro ⟨m, hmk, rfl⟩
        exact ⟨hmono hmk, ⟨m, rfl⟩⟩
    rw [hfilt, Finset.prod_const, Finset.card_image_of_injective _ hmono.injective,
      Finset.card_range]
  have hp : passesLeg ((fastScheduleGen a).leg (fastPassLegTurn r₀ k)) y :=
    (hpass _).mpr ⟨k, rfl⟩
  rw [detectProbAt_eq_mul, hsurv, legDetectProb_fast_of_passes (hmode _) hp, mul_comm]

/-- For every `a > 1`, `p ∈ (0, 1]`, and target `y` with `1 ≤ |y|`, the detection probabilities of
`fastScheduleGen a` sum to `1`. -/
public theorem fastScheduleGen_hasSum_detectProbAt {a p y : ℝ} (ha : 1 < a)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hy : 1 ≤ |y|) :
    HasSum (detectProbAt p (fastScheduleGen a) y) 1 := by
  obtain ⟨r₀, hs, hle, hprev⟩ := exists_first_round ha hy
  have hgeom : HasSum (fun k : ℕ ↦ p * (1 - p) ^ k) 1 := by
    have hnorm : ‖(1 : ℝ) - p‖ < 1 := by
      rw [Real.norm_of_nonneg (by linarith)]
      linarith
    have hg := (hasSum_geometric_of_norm_lt_one hnorm).mul_left p
    have hval : p * (1 - (1 - p))⁻¹ = 1 := by
      have hpne : p ≠ 0 := ne_of_gt hp0
      have : 1 - (1 - p) = p := by ring
      rw [this, mul_inv_cancel₀ hpne]
    rwa [hval] at hg
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hpass := fast_passes_iff_mem_range_interior ha hy hs hlt hprev
    have hsupp : Function.support (detectProbAt p (fastScheduleGen a) y) ⊆
        Set.range (fastPassLeg r₀) := by
      intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      by_contra hnr
      have hnp : ¬ passesLeg ((fastScheduleGen a).leg n) y := by
        rw [hpass]
        exact fun ⟨k, hk⟩ ↦ hnr ⟨k, hk⟩
      exact hn (detectProbAt_of_not_passes hnp)
    refine (hasSum_comp_of_support_subset_range (fastPassLeg_strictMono r₀).injective hsupp).mp ?_
    convert hgeom using 1
    ext k
    exact fast_detectProbAt_interior ha hy hs hlt hprev k
  · have hpass := fast_passes_iff_mem_range_turn ha hy hs heq hprev
    have hsupp : Function.support (detectProbAt p (fastScheduleGen a) y) ⊆
        Set.range (fastPassLegTurn r₀) := by
      intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      by_contra hnr
      have hnp : ¬ passesLeg ((fastScheduleGen a).leg n) y := by
        rw [hpass]
        exact fun ⟨k, hk⟩ ↦ hnr ⟨k, hk⟩
      exact hn (detectProbAt_of_not_passes hnp)
    refine (hasSum_comp_of_support_subset_range
      (fastPassLegTurn_strictMono r₀).injective hsupp).mp ?_
    convert hgeom using 1
    ext k
    exact fast_detectProbAt_turn ha hy hs heq hprev k

/-- Exact expected detection time at a turnaround target `|y| = a ^ r₀`. -/
private lemma fast_expectedDetectionTime_turn {a p y : ℝ} {r₀ : ℕ}
    (ha : 1 < a) (hp0 : 0 < p) (hp1 : p ≤ 1) (hconv : a * (1 - p) < 1)
    (hy : 1 ≤ |y|) (hs : (-1 : ℝ) ^ (r₀ + 1) * |y| = y)
    (heq : |y| = a ^ r₀) (hprev : 2 ≤ r₀ → a ^ (r₀ - 2) < |y|) :
    expectedDetectionTime 1 p (fastScheduleGen a) y =
      p * (2 * (a ^ r₀ - 1) / (a - 1) + a ^ r₀) +
        (1 - p) * (2 * p * a ^ (r₀ + 2) / ((a - 1) * (1 - a * (1 - p))) -
          2 / (a - 1) + p * a ^ r₀ / (2 - p)) := by
  have hpass := fast_passes_iff_mem_range_turn ha hy hs heq hprev
  have hmono := fastPassLegTurn_strictMono r₀
  have hsupp : Function.support (fun n ↦ detectProbAt p (fastScheduleGen a) y n *
      hitTime 1 (fastScheduleGen a) y n) ⊆ Set.range (fastPassLegTurn r₀) := by
    intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    by_contra hnr
    have hnp : ¬ passesLeg ((fastScheduleGen a).leg n) y := by
      rw [hpass]
      exact fun ⟨k, hk⟩ ↦ hnr ⟨k, hk⟩
    exact hn (by simp [detectProbAt_of_not_passes hnp])
  have htail_base := (hasSum_fast_geom_series (d := a ^ r₀) ha hp0 hp1 hconv (r₀ + 2)).mul_left
    (1 - p)
  have h0 : detectProbAt p (fastScheduleGen a) y (fastPassLegTurn r₀ 0) *
      hitTime 1 (fastScheduleGen a) y (fastPassLegTurn r₀ 0) =
      p * (2 * (a ^ r₀ - 1) / (a - 1) + a ^ r₀) := by
    rw [fast_detectProbAt_turn ha hy hs heq hprev 0, pow_zero, mul_one]
    simp only [fastPassLegTurn]
    rw [fast_hitTime_even ha, heq]
  have hsucc : ∀ k : ℕ,
      detectProbAt p (fastScheduleGen a) y (fastPassLegTurn r₀ (k + 1)) *
        hitTime 1 (fastScheduleGen a) y (fastPassLegTurn r₀ (k + 1)) =
      (1 - p) * (p * (1 - p) ^ k *
        (2 * (a ^ (r₀ + 2 + k) - 1) / (a - 1) + (-1 : ℝ) ^ k * a ^ r₀)) := by
    intro k
    rw [fast_detectProbAt_turn ha hy hs heq hprev (k + 1)]
    have hs2 : (-1 : ℝ) ^ (r₀ + 2 + 1) * |y| = y := by
      have hpar : (r₀ + 2) % 2 = r₀ % 2 := by omega
      rw [(sign_parity_eq_iff r₀ (r₀ + 2)).mpr hpar]
      exact hs
    have hlt2 : |y| < a ^ (r₀ + 2) := by
      rw [heq]
      exact pow_lt_pow_right₀ ha (by omega)
    simp only [fastPassLegTurn]
    rw [fast_hitTime_interior ha hs2 hlt2 k, heq, pow_succ]
    ring
  have hcomp : HasSum
      (fun k ↦ detectProbAt p (fastScheduleGen a) y (fastPassLegTurn r₀ k) *
        hitTime 1 (fastScheduleGen a) y (fastPassLegTurn r₀ k))
      (p * (2 * (a ^ r₀ - 1) / (a - 1) + a ^ r₀) +
        (1 - p) * (2 * p * a ^ (r₀ + 2) / ((a - 1) * (1 - a * (1 - p))) -
          2 / (a - 1) + p * a ^ r₀ / (2 - p))) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, h0]
    have hshift : (fun k ↦ detectProbAt p (fastScheduleGen a) y (fastPassLegTurn r₀ (k + 1)) *
        hitTime 1 (fastScheduleGen a) y (fastPassLegTurn r₀ (k + 1))) =
        (fun k ↦ (1 - p) * (p * (1 - p) ^ k *
          (2 * (a ^ (r₀ + 2 + k) - 1) / (a - 1) + (-1 : ℝ) ^ k * a ^ r₀))) :=
      funext hsucc
    rw [hshift]
    convert htail_base using 1
    ring
  rw [expectedDetectionTime_eq_tsum]
  exact ((hasSum_comp_of_support_subset_range hmono.injective hsupp).mp hcomp).tsum_eq

/-- Divergence of the expected detection-time series when `a * (1 - p) ≥ 1` (`main.tex:132-133`):
for every interior target (e.g. `y` with `|y| ∈ (a ^ r₀, a ^ (r₀ + 2))`), the expected time series
is not summable. -/
public theorem fastScheduleGen_not_summable_of_ge {a p y : ℝ} (ha : 1 < a)
    (hp0 : 0 < p) (hp1 : p < 1) (hdiv : 1 ≤ a * (1 - p))
    (hy : 1 ≤ |y|) (hnotturn : ∀ n : ℕ, |y| ≠ a ^ n) :
    ¬ Summable (fun k ↦ detectProbAt p (fastScheduleGen a) y k *
      hitTime 1 (fastScheduleGen a) y k) := by
  obtain ⟨r₀, hs, hle, hprev⟩ := exists_first_round ha hy
  have hlt : |y| < a ^ r₀ := lt_of_le_of_ne hle (hnotturn r₀)
  intro hsum
  have hcomp := hsum.comp_injective (fastPassLeg_strictMono r₀).injective
  have htend := hcomp.tendsto_atTop_zero
  have hpos : 0 < 2 * p * (1 - (1 - p) ^ 2) / (a - 1) := by
    have h1p_lt : (1 - p) ^ 2 < 1 := by nlinarith
    have ha1 : 0 < a - 1 := by linarith
    have hnum : 0 < 2 * p * (1 - (1 - p) ^ 2) := by positivity
    exact div_pos hnum ha1
  have hlb : ∀ m : ℕ, 1 ≤ m →
      2 * p * (1 - (1 - p) ^ 2) / (a - 1) ≤
        detectProbAt p (fastScheduleGen a) y (fastPassLeg r₀ (2 * m)) *
          hitTime 1 (fastScheduleGen a) y (fastPassLeg r₀ (2 * m)) := by
    intro m hm
    rw [fast_detectProbAt_interior ha hy hs hlt hprev (2 * m),
      fast_hitTime_interior ha hs hlt (2 * m), (even_two_mul m).neg_one_pow, one_mul]
    have ha1 : 0 < a - 1 := by linarith
    have hpow_ge : 1 ≤ (a * (1 - p)) ^ (2 * m) := one_le_pow₀ hdiv
    have ha_r0 : 1 ≤ a ^ r₀ := one_le_pow₀ (le_of_lt ha)
    have h1p_le : (1 - p) ^ (2 * m) ≤ (1 - p) ^ 2 :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
    have hprod_ge : 1 ≤ a ^ r₀ * (a * (1 - p)) ^ (2 * m) :=
      one_le_mul_of_one_le_of_one_le ha_r0 hpow_ge
    have hterm1 : 2 * p * (1 - (1 - p) ^ 2) / (a - 1) ≤
        p * (1 - p) ^ (2 * m) * (2 * (a ^ (r₀ + 2 * m) - 1) / (a - 1)) := by
      have hrew : p * (1 - p) ^ (2 * m) * (2 * (a ^ (r₀ + 2 * m) - 1) / (a - 1)) =
          2 * p * (a ^ r₀ * (a * (1 - p)) ^ (2 * m) - (1 - p) ^ (2 * m)) / (a - 1) := by
        rw [pow_add, mul_pow]
        ring
      rw [hrew]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (le_of_lt ha1)
    have hterm2 : 0 ≤ p * (1 - p) ^ (2 * m) * |y| := by positivity
    linarith [mul_add (p * (1 - p) ^ (2 * m)) (2 * (a ^ (r₀ + 2 * m) - 1) / (a - 1)) |y|]
  have htend_even : Filter.Tendsto (fun m : ℕ ↦
      detectProbAt p (fastScheduleGen a) y (fastPassLeg r₀ (2 * m)) *
        hitTime 1 (fastScheduleGen a) y (fastPassLeg r₀ (2 * m))) Filter.atTop (nhds 0) :=
    htend.comp (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega)
      fun b ↦ ⟨b, by omega⟩)
  have hle0 := ge_of_tendsto htend_even (Filter.eventually_atTop.mpr ⟨1, hlb⟩)
  linarith

/-- Upper bound on the expected competitive ratio of `fastScheduleGen a` for every target with
`1 ≤ |y|`. -/
public theorem fastScheduleGen_expectedCompetitiveRatio_le {a p y : ℝ}
    (ha : 1 < a) (hp0 : 0 < p) (hp1 : p ≤ 1) (hconv : a * (1 - p) < 1) (hy : 1 ≤ |y|) :
    expectedCompetitiveRatio 1 p (fastScheduleGen a) y ≤ fastGenCR a p := by
  have ha1 : 0 < a - 1 := by linarith
  have hc : 0 < 1 - a * (1 - p) := by linarith
  have h1eq : 1 + a * (p - 1) = 1 - a * (1 - p) := by ring
  have h2p : 0 < 2 - p := by linarith
  have hypos : 0 < |y| := by linarith
  obtain ⟨r₀, hs, hle, hprev⟩ := exists_first_round ha hy
  rw [expectedCompetitiveRatio_eq_div]
  unfold fastGenCR
  rw [h1eq]
  -- Auxiliary inequality: for `r₀ ≥ 2` and `a ^ (r₀ - 2) < d`, the interior bound holds.
  have hinterior_ge2 : ∀ d : ℝ, 0 < d → (2 ≤ r₀ → a ^ (r₀ - 2) < d) → (r₀ < 2 → 1 ≤ d) →
      (2 * p * a ^ r₀ / ((a - 1) * (1 - a * (1 - p))) - 2 / (a - 1) + p * d / (2 - p)) / d ≤
        2 * a ^ 2 * p / ((a - 1) * (1 - a * (1 - p))) + p / (2 - p) := by
    intro d hd hge2 hlt2
    have hsplit : (2 * p * a ^ r₀ / ((a - 1) * (1 - a * (1 - p))) - 2 / (a - 1) +
        p * d / (2 - p)) / d =
        (2 * p * a ^ r₀ / (1 - a * (1 - p)) - 2) / (d * (a - 1)) + p / (2 - p) := by
      have hdne : d ≠ 0 := ne_of_gt hd
      have ha1ne : a - 1 ≠ 0 := ne_of_gt ha1
      have hcne : 1 - a * (1 - p) ≠ 0 := ne_of_gt hc
      have h2pne : 2 - p ≠ 0 := ne_of_gt h2p
      field_simp [hdne, ha1ne, hcne, h2pne]
    rw [hsplit]
    refine add_le_add ?_ le_rfl
    by_cases hr : 2 ≤ r₀
    · have hd_gt : a ^ (r₀ - 2) < d := hge2 hr
      have hnum_pos : 0 < 2 * p * a ^ r₀ / (1 - a * (1 - p)) - 2 := by
        have hpow_ge : 1 ≤ a ^ r₀ := one_le_pow₀ (le_of_lt ha)
        have hstep : 1 - a * (1 - p) < p * a ^ r₀ := by
          have : 1 < a ^ r₀ := one_lt_pow₀ ha (by omega)
          have hpow2 : a ≤ a ^ r₀ := by
            calc a = a ^ 1 := (pow_one a).symm
            _ ≤ a ^ r₀ := pow_le_pow_right₀ (le_of_lt ha) (by omega)
          nlinarith
        rw [sub_pos, lt_div_iff₀ hc]
        linarith
      have hden_pos : 0 < a ^ (r₀ - 2) * (a - 1) := mul_pos (pow_pos (by linarith) _) ha1
      have hle_d : (2 * p * a ^ r₀ / (1 - a * (1 - p)) - 2) / (d * (a - 1)) ≤
          (2 * p * a ^ r₀ / (1 - a * (1 - p)) - 2) / (a ^ (r₀ - 2) * (a - 1)) :=
        div_le_div_of_nonneg_left (le_of_lt hnum_pos) hden_pos
          (mul_le_mul_of_nonneg_right (le_of_lt hd_gt) (le_of_lt ha1))
      refine le_trans hle_d ?_
      have hr0 : a ^ r₀ = a ^ (r₀ - 2) * a ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hr]
      have hpow_pos : 0 < a ^ (r₀ - 2) := pow_pos (by linarith) _
      rw [div_le_div_iff₀ hden_pos (mul_pos ha1 hc)]
      have hdiv_cancel : (2 * p * a ^ r₀ / (1 - a * (1 - p)) - 2) * ((a - 1) * (1 - a * (1 - p))) =
          (2 * p * a ^ r₀ - 2 * (1 - a * (1 - p))) * (a - 1) := by
        have hcne : 1 - a * (1 - p) ≠ 0 := ne_of_gt hc
        field_simp [hcne]
      rw [hdiv_cancel, hr0]
      nlinarith
    · have hrlt : r₀ = 0 ∨ r₀ = 1 := by omega
      have hd1 : 1 ≤ d := hlt2 (by omega)
      have hpow_le : a ^ r₀ ≤ a := by
        rcases hrlt with rfl | rfl
        · simp; linarith
        · simp
      have hnum_le : 2 * p * a ^ r₀ / (1 - a * (1 - p)) - 2 ≤
          2 * (a - 1) / (1 - a * (1 - p)) := by
        have hstep : 2 * p * a ^ r₀ - 2 * (1 - a * (1 - p)) ≤ 2 * (a - 1) := by
          nlinarith
        rw [sub_eq_add_neg, le_div_iff₀ hc]
        have : (2 * p * a ^ r₀ / (1 - a * (1 - p)) + -2) * (1 - a * (1 - p)) =
            2 * p * a ^ r₀ - 2 * (1 - a * (1 - p)) := by
          have hcne : 1 - a * (1 - p) ≠ 0 := ne_of_gt hc
          field_simp [hcne]
          ring
        linarith
      have hdiv_le : (2 * p * a ^ r₀ / (1 - a * (1 - p)) - 2) / (d * (a - 1)) ≤
          2 / (1 - a * (1 - p)) := by
        rw [div_le_iff₀ (mul_pos hd ha1)]
        have hpos_rhs : 0 ≤ 2 * (a - 1) / (1 - a * (1 - p)) := by positivity
        calc 2 * p * a ^ r₀ / (1 - a * (1 - p)) - 2
            ≤ 2 * (a - 1) / (1 - a * (1 - p)) := hnum_le
          _ ≤ 2 / (1 - a * (1 - p)) * (d * (a - 1)) := by
              rw [show 2 / (1 - a * (1 - p)) * (d * (a - 1)) =
                d * (2 * (a - 1) / (1 - a * (1 - p))) by ring]
              exact le_mul_of_one_le_left hpos_rhs hd1
      refine le_trans hdiv_le ?_
      rw [div_le_div_iff₀ hc (mul_pos ha1 hc)]
      -- Need `a - 1 ≤ a ^ 2 * p`, which follows from `a * (1 - p) < 1`.
      have hap : a - 1 < a ^ 2 * p := by nlinarith
      nlinarith
  rcases lt_or_eq_of_le hle with hlt | heq
  · rw [fast_expectedDetectionTime_interior ha hp0 hp1 hconv hy hs hlt hprev]
    exact hinterior_ge2 |y| hypos hprev (fun _ ↦ hy)
  · rw [fast_expectedDetectionTime_turn ha hp0 hp1 hconv hy hs heq hprev, heq]
    have hpow_pos : 0 < a ^ r₀ := pow_pos (by linarith) r₀
    have hsplit : (p * (2 * (a ^ r₀ - 1) / (a - 1) + a ^ r₀) +
        (1 - p) * (2 * p * a ^ (r₀ + 2) / ((a - 1) * (1 - a * (1 - p))) - 2 / (a - 1) +
          p * a ^ r₀ / (2 - p))) / a ^ r₀ =
        p * ((2 * (a ^ r₀ - 1) / (a - 1) + a ^ r₀) / a ^ r₀) +
          (1 - p) * ((2 * p * a ^ (r₀ + 2) / ((a - 1) * (1 - a * (1 - p))) - 2 / (a - 1) +
            p * a ^ r₀ / (2 - p)) / a ^ r₀) := by
      ring
    rw [hsplit]
    have hpart1 : (2 * (a ^ r₀ - 1) / (a - 1) + a ^ r₀) / a ^ r₀ ≤
        2 * a ^ 2 * p / ((a - 1) * (1 - a * (1 - p))) + p / (2 - p) := by
      have hle_ap1 : (2 * (a ^ r₀ - 1) / (a - 1) + a ^ r₀) / a ^ r₀ ≤ (a + 1) / (a - 1) := by
        rw [div_le_div_iff₀ hpow_pos ha1]
        have ha1ne : a - 1 ≠ 0 := ne_of_gt ha1
        have : (2 * (a ^ r₀ - 1) / (a - 1) + a ^ r₀) * (a - 1) =
            2 * (a ^ r₀ - 1) + a ^ r₀ * (a - 1) := by
          field_simp [ha1ne]
        rw [this]
        linarith
      have hap1_le : (a + 1) / (a - 1) ≤ 2 * a ^ 2 * p / ((a - 1) * (1 - a * (1 - p))) := by
        rw [div_le_div_iff₀ ha1 (mul_pos ha1 hc)]
        -- Identity: `2 * a^2 * p - (a + 1) * (1 - a * (1 - p)) = (a^2 - 1) + p * a * (a - 1) > 0`
        have hid : 2 * a ^ 2 * p - (a + 1) * (1 - a * (1 - p)) =
            (a ^ 2 - 1) + p * a * (a - 1) := by ring
        have hpos_id : 0 < (a ^ 2 - 1) + p * a * (a - 1) := by nlinarith
        nlinarith [hid, hpos_id]
      have hp2p : 0 ≤ p / (2 - p) := by positivity
      linarith
    have hpart2 : (2 * p * a ^ (r₀ + 2) / ((a - 1) * (1 - a * (1 - p))) - 2 / (a - 1) +
        p * a ^ r₀ / (2 - p)) / a ^ r₀ ≤
        2 * a ^ 2 * p / ((a - 1) * (1 - a * (1 - p))) + p / (2 - p) := by
      have hpow_ne : a ^ r₀ ≠ 0 := ne_of_gt hpow_pos
      have ha1ne : a - 1 ≠ 0 := ne_of_gt ha1
      have hcne : 1 - a * (1 - p) ≠ 0 := ne_of_gt hc
      have h2pne : 2 - p ≠ 0 := ne_of_gt h2p
      have hpow_add : a ^ (r₀ + 2) = a ^ r₀ * a ^ 2 := pow_add a r₀ 2
      have hsimp : (2 * p * a ^ (r₀ + 2) / ((a - 1) * (1 - a * (1 - p))) - 2 / (a - 1) +
          p * a ^ r₀ / (2 - p)) / a ^ r₀ =
          2 * a ^ 2 * p / ((a - 1) * (1 - a * (1 - p))) + p / (2 - p) -
            2 / (a ^ r₀ * (a - 1)) := by
        rw [hpow_add]
        field_simp [hpow_ne, ha1ne, hcne, h2pne]
        ring
      rw [hsimp]
      have hrem : 0 ≤ 2 / (a ^ r₀ * (a - 1)) := by positivity
      linarith
    have h1p : 0 ≤ 1 - p := by linarith
    nlinarith

/-- Exact supremum of the expected competitive ratio of `fastScheduleGen a` over all targets with
`1 ≤ |y|` equals `fastGenCR a p`. -/
public theorem fastScheduleGen_competitiveRatio_sSup {a p : ℝ}
    (ha : 1 < a) (hp0 : 0 < p) (hp1 : p ≤ 1) (hconv : a * (1 - p) < 1) :
    sSup { r : ℝ | ∃ y : ℝ, 1 ≤ |y| ∧ r = expectedCompetitiveRatio 1 p (fastScheduleGen a) y } =
      fastGenCR a p := by
  have ha1 : 0 < a - 1 := by linarith
  have hc : 0 < 1 - a * (1 - p) := by linarith
  have h1eq : 1 + a * (p - 1) = 1 - a * (1 - p) := by ring
  have h2p : 0 < 2 - p := by linarith
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨1, by simp, rfl⟩⟩ ?_
    rintro r ⟨y, hy, rfl⟩
    exact fastScheduleGen_expectedCompetitiveRatio_le ha hp0 hp1 hconv hy
  · -- Show every `ε > 0` admits `y` with `1 ≤ |y|` and `fastGenCR a p - ε < CR(y)`.
    have hbdd : BddAbove { r : ℝ | ∃ y : ℝ, 1 ≤ |y| ∧
        r = expectedCompetitiveRatio 1 p (fastScheduleGen a) y } :=
      ⟨fastGenCR a p, fun r ⟨y, hy, hr⟩ ↦ hr ▸
        fastScheduleGen_expectedCompetitiveRatio_le ha hp0 hp1 hconv hy⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    -- Choose even round index `2 * m` large enough so `2 / (a ^ (2 * m) * (a - 1)) < ε / 2`.
    have htend : Filter.Tendsto (fun m : ℕ ↦ 2 / (a ^ (2 * m) * (a - 1)))
        Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun m : ℕ ↦ a ^ (2 * m)) Filter.atTop Filter.atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt ha).comp
          (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩)
      have hmul : Filter.Tendsto (fun m : ℕ ↦ a ^ (2 * m) * (a - 1)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_mul_const ha1 hpow
      exact tendsto_const_nhds.div_atTop hmul
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (by linarith)
    have hm_bound : 2 / (a ^ (2 * m) * (a - 1)) < ε / 2 := by
      have h1 := hm m le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
      exact h1
    -- For fixed `m`, consider `d = a ^ (2 * m) * (1 + δ)` with small `δ > 0`.
    let K : ℝ := 2 * a ^ 2 * p / ((a - 1) * (1 - a * (1 - p)))
    have hKpos : 0 < K := by positivity
    -- Pick `δ > 0` with `1 + δ < a ^ 2` and `K * δ / (1 + δ) < ε / 2`.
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
    let d : ℝ := a ^ (2 * m) * (1 + δ)
    let y : ℝ := -d
    have hpow_pos : 0 < a ^ (2 * m) := pow_pos (by linarith) _
    have hpow_ge1 : 1 ≤ a ^ (2 * m) := one_le_pow₀ (le_of_lt ha)
    have hd_pos : 0 < d := mul_pos hpow_pos (by linarith)
    have hy_abs : |y| = d := by rw [abs_neg, abs_of_pos hd_pos]
    have hy1 : 1 ≤ |y| := by
      rw [hy_abs]
      nlinarith
    have hr0_sign : (-1 : ℝ) ^ (2 * m + 2 + 1) * |y| = y := by
      have hev : Even (2 * m + 2) := ⟨m + 1, by omega⟩
      rw [pow_succ, hev.neg_one_pow, hy_abs]
      change (-1 : ℝ) * -1 * d = -d |> fun _ ↦ _
      · ring
    have hr0_lt : |y| < a ^ (2 * m + 2) := by
      rw [hy_abs, pow_add]
      exact mul_lt_mul_of_pos_left hδlt hpow_pos
    have hr0_prev : 2 ≤ 2 * m + 2 → a ^ (2 * m + 2 - 2) < |y| := by
      intro _
      have heq : 2 * m + 2 - 2 = 2 * m := by omega
      rw [heq, hy_abs]
      nlinarith
    have hcr : expectedCompetitiveRatio 1 p (fastScheduleGen a) y =
        K / (1 + δ) - 2 / (d * (a - 1)) + p / (2 - p) := by
      rw [expectedCompetitiveRatio_eq_div,
        fast_expectedDetectionTime_interior ha hp0 hp1 hconv hy1 hr0_sign hr0_lt hr0_prev,
        hy_abs]
      have hdne : d ≠ 0 := ne_of_gt hd_pos
      have h1dne : 1 + δ ≠ 0 := by linarith
      have hpowne : a ^ (2 * m) ≠ 0 := ne_of_gt hpow_pos
      have ha1ne : a - 1 ≠ 0 := ne_of_gt ha1
      have hcne : 1 - a * (1 - p) ≠ 0 := ne_of_gt hc
      have h2pne : 2 - p ≠ 0 := ne_of_gt h2p
      have hpa : a ^ (2 * m + 2) = a ^ (2 * m) * a ^ 2 := pow_add a (2 * m) 2
      dsimp only [K, d]
      rw [hpa]
      field_simp [hdne, h1dne, hpowne, ha1ne, hcne, h2pne]
    have hmem : expectedCompetitiveRatio 1 p (fastScheduleGen a) y ≤
        sSup { r : ℝ | ∃ y : ℝ, 1 ≤ |y| ∧
          r = expectedCompetitiveRatio 1 p (fastScheduleGen a) y } :=
      le_csSup hbdd ⟨y, hy1, rfl⟩
    have hdiff1 : K - K / (1 + δ) < ε / 2 := by
      have h1d_gt : 1 < 1 + δ := by linarith
      have h1d_pos : 0 < 1 + δ := by linarith
      have heq : K - K / (1 + δ) = K * δ / (1 + δ) := by
        have hne : 1 + δ ≠ 0 := ne_of_gt h1d_pos
        field_simp [hne]
        ring
      rw [heq, div_lt_iff₀ h1d_pos]
      nlinarith
    have hdiff2 : 2 / (d * (a - 1)) < ε / 2 := by
      have hdl : a ^ (2 * m) < d := by dsimp only [d]; nlinarith
      have hle' : 2 / (d * (a - 1)) ≤ 2 / (a ^ (2 * m) * (a - 1)) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos hpow_pos ha1)
          (mul_le_mul_of_nonneg_right (le_of_lt hdl) (le_of_lt ha1))
      linarith
    have hgen : fastGenCR a p = K + p / (2 - p) := by
      unfold fastGenCR
      rw [h1eq]
    linarith

/-- Optimality of the expansion ratio `a = 2 / (2 - p)` for Algorithm 1: every valid expansion
ratio `a > 1` with `a * (1 - p) < 1` (for `p > 0`, in particular `p ∈ (0, 1]`) yields
`fastCR p ≤ fastGenCR a p`. -/
public theorem fastCR_le_fastGenCR {a p : ℝ} (ha : 1 < a) (hp0 : 0 < p)
    (hconv : a * (1 - p) < 1) :
    fastCR p ≤ fastGenCR a p := by
  change 8 / p + p / (2 - p) ≤ 2 * a ^ 2 * p / ((a - 1) * (1 + a * (p - 1))) + p / (2 - p)
  refine add_le_add ?_ le_rfl
  have h1eq : 1 + a * (p - 1) = 1 - a * (1 - p) := by ring
  rw [h1eq]
  have ha1 : 0 < a - 1 := by linarith
  have hc : 0 < 1 - a * (1 - p) := by linarith
  rw [div_le_div_iff₀ hp0 (mul_pos ha1 hc)]
  have hid : 2 * a ^ 2 * p * p - 8 * ((a - 1) * (1 - a * (1 - p))) =
      2 * ((2 - p) * a - 2) ^ 2 := by ring
  have hsq : 0 ≤ 2 * ((2 - p) * a - 2) ^ 2 := by positivity
  linarith

/-- Substitution identity: `fastGenCR (2 / (2 - p)) p = fastCR p = 8 / p + p / (2 - p)`. -/
public theorem fastGenCR_fastExpansionRatio {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    fastGenCR (fastExpansionRatio p) p = fastCR p := by
  change 2 * (2 / (2 - p)) ^ 2 * p / ((2 / (2 - p) - 1) * (1 + 2 / (2 - p) * (p - 1))) +
      p / (2 - p) = 8 / p + p / (2 - p)
  have hpne : p ≠ 0 := ne_of_gt hp0
  have h2p : 2 - p ≠ 0 := by linarith
  have hd1 : 2 / (2 - p) - 1 = p / (2 - p) := by field_simp [h2p]; ring
  have hd2 : 1 + 2 / (2 - p) * (p - 1) = p / (2 - p) := by field_simp [h2p]; ring
  rw [hd1, hd2]
  field_simp [hpne, h2p]
  ring

/-- `fastExpansionRatio p = 2 / (2 - p)` lies strictly in `(1, 1 / (1 - p))` for `p ∈ (0, 1]`. -/
public theorem fastExpansionRatio_mem {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    1 < fastExpansionRatio p ∧ fastExpansionRatio p * (1 - p) < 1 := by
  unfold fastExpansionRatio
  have h2p : 0 < 2 - p := by linarith
  constructor
  · rw [one_lt_div h2p]; linarith
  · rw [div_mul_eq_mul_div, div_lt_one h2p]; linarith

/-- **Theorem 1 (upper bound, `main.tex:102-153`)**: For every `p ∈ (0, 1]` and every target `y` at
unit minimum distance `1 ≤ |y|`, Algorithm 1 (`fastSchedule p`) achieves expected competitive ratio
at most `8 / p + p / (2 - p)`. -/
public theorem fastSchedule_expectedCompetitiveRatio_le {p y : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hy : 1 ≤ |y|) :
    expectedCompetitiveRatio 1 p (fastSchedule p) y ≤ 8 / p + p / (2 - p) := by
  obtain ⟨ha, hconv⟩ := fastExpansionRatio_mem hp0 hp1
  change expectedCompetitiveRatio 1 p (fastSchedule p) y ≤ fastCR p
  rw [← fastGenCR_fastExpansionRatio hp0 hp1]
  exact fastScheduleGen_expectedCompetitiveRatio_le ha hp0 hp1 hconv hy

/-- **Theorem 1 (`main.tex:102-153`)**: Algorithm 1 (`fastSchedule p`) has expected competitive
ratio exactly `8 / p + p / (2 - p)` over all targets with `1 ≤ |y|`. -/
public theorem fastSchedule_competitiveRatio_sSup {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    sSup { r : ℝ | ∃ y : ℝ, 1 ≤ |y| ∧ r = expectedCompetitiveRatio 1 p (fastSchedule p) y } =
      8 / p + p / (2 - p) := by
  obtain ⟨ha, hconv⟩ := fastExpansionRatio_mem hp0 hp1
  change sSup { r : ℝ | ∃ y : ℝ, 1 ≤ |y| ∧ r = expectedCompetitiveRatio 1 p (fastSchedule p) y } =
    fastCR p
  rw [← fastGenCR_fastExpansionRatio hp0 hp1]
  exact fastScheduleGen_competitiveRatio_sSup ha hp0 hp1 hconv

/-- Boundary check (`main.tex:155`): when `p = 1`, the competitive ratio of Algorithm 1 equals `9`,
recovering classical cow-path linear search. -/
public theorem fastCR_one : fastCR 1 = 9 := by
  change (8 : ℝ) / 1 + 1 / (2 - 1) = 9
  norm_num

/-- Non-vacuity witness for Theorem 1: at `p = 1/2` and target `y = -1.2`, the expected
competitive ratio is strictly positive and bounded by `fastCR (1/2) = 49/3`. -/
public theorem fastSchedule_nonvacuity_witness :
    0 < expectedCompetitiveRatio 1 (1 / 2) (fastSchedule (1 / 2)) (-(6 / 5)) ∧
      expectedCompetitiveRatio 1 (1 / 2) (fastSchedule (1 / 2)) (-(6 / 5)) ≤ 49 / 3 := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hy : (1 : ℝ) ≤ |-(6 / 5 : ℝ)| := by norm_num
  have hle : expectedCompetitiveRatio 1 (1 / 2) (fastSchedule (1 / 2)) (-(6 / 5)) ≤ 49 / 3 := by
    have h := fastSchedule_expectedCompetitiveRatio_le hp0 hp1 hy
    linarith [show (8 : ℝ) / (1 / 2) + (1 / 2) / (2 - 1 / 2) = 49 / 3 by norm_num]
  refine ⟨?_, hle⟩
  obtain ⟨ha, hconv⟩ := fastExpansionRatio_mem hp0 hp1
  have ha_val : fastExpansionRatio (1 / 2) = 4 / 3 := by unfold fastExpansionRatio; norm_num
  have hr0_sign : (-1 : ℝ) ^ (2 + 1) * |-(6 / 5 : ℝ)| = -(6 / 5) := by norm_num
  have hr0_lt : |-(6 / 5 : ℝ)| < fastExpansionRatio (1 / 2) ^ 2 := by rw [ha_val]; norm_num
  have hr0_prev : 2 ≤ 2 → fastExpansionRatio (1 / 2) ^ (2 - 2) < |-(6 / 5 : ℝ)| := by
    intro _; norm_num
  rw [expectedCompetitiveRatio_eq_div]
  unfold fastSchedule
  rw [fast_expectedDetectionTime_interior ha hp0 hp1 hconv hy hr0_sign hr0_lt hr0_prev, ha_val]
  norm_num

end

end Papers.arxiv_2505_09429
