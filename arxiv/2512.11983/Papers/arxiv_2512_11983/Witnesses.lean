module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nat Sothanaphan, "Irregular Stanley
   sequences plausibly do not have growth $\Theta(n^2/\log n)$", arXiv:2512.11983 (v1),
   https://arxiv.org/abs/2512.11983v1. Original paper copyright (c) 2025 Nat Sothanaphan, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11983.Algorithm
public import Papers.arxiv_2512_11983.Asymptotics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Concrete `ThreeAPFree` Benchmarks, Regular/Irregular Diagnostics, and Joint Non-Vacuity

This module instantiates and witnesses under standard Lean axioms the asymptotic diagnostics,
regression criteria, and direct-deviation envelope theorems from Nat Sothanaphan's study of
Stanley sequences (`arXiv:2512.11983v1`) across three non-degenerate `ThreeAPFree` intended-domain
benchmarks:

1. **1-based diagnostics on the regular Stanley sequence `S(0, 1)` (`stanleyOneBased 1`)**:
   proves `StanleySequence.IsRegularGrowth (stanleyOneBased 1)`, convergence of normalized
   log-ratios `logRatio (stanleyOneBased 1) → log 3 / log 2` and boxcar averages `boxSmooth L`
   (including `L = 25`), divergence of fixed-width windowed local exponents
   `windowedExponent (stanleyOneBased 1) w (2 ^ m + 1) → +∞` (including `w = 20`) contrasted with
   wide-window convergence to `log 3 / log 2`, and divergence of direct deviation
   `directDeviation (stanleyOneBased 1) k → -∞`.
2. **Standing-assumption-compliant irregular-growth benchmark (`threeAPFreeIrregularSeq`)**:
   constructs an explicit strictly increasing `ThreeAPFree` sequence starting at `0` with exact
   irregular growth `Θ(k ^ 2 / log k)` by thinning `StanleySequence.binaryToTernary`, providing a
   standing-assumption-compliant disproof of the un-normalized logarithmic fit alongside the
   repaired normalized expansion `(A, B) = (2, -1)`, bounded `|directDeviation|`, and
   `StanleySequence.criticalLowerGap threeAPFreeIrregularSeq = 0`.
3. **Joint intended-domain non-vacuity (`oscillatingThreeAPFreeSeq`)**:
   constructs an explicit strictly increasing `ThreeAPFree` sequence starting at `0` with
   exponentially spaced peaks `peakSubseq m = 2 ^ (19 * 4 ^ m)` of order `Θ(k ^ 2 / log k)` and
   troughs `troughSubseq m = 2 ^ (20 * 4 ^ m)` of order `Θ(k ^ (19 / 10) / log k)`, jointly
   inhabiting the peak uniqueness theorem `(A, B) = (2, -1)`, the trough refutation of irregular
   growth (`A = 19 / 10 < 2, B = -1`), and the global two-sided direct-deviation theorem with exact
   critical lower exponent gap `1 / 10`.

## Main declarations

* `Papers.arxiv_2512_11983.isRegularGrowth_stanleyOneBased_one`,
  `Papers.arxiv_2512_11983.tendsto_logRatio_stanleyOneBased_one`,
  `Papers.arxiv_2512_11983.tendsto_boxSmooth_logRatio_stanleyOneBased_one`,
  `Papers.arxiv_2512_11983.tendsto_windowedExponent_stanleyOneBased_one_atTop`,
  `Papers.arxiv_2512_11983.tendsto_directDeviation_stanleyOneBased_one_atBot`.
* `Papers.arxiv_2512_11983.threeAPFreeIrregularSeq`,
  `Papers.arxiv_2512_11983.strictMono_threeAPFreeIrregularSeq`,
  `Papers.arxiv_2512_11983.threeAPFree_range_threeAPFreeIrregularSeq`,
  `Papers.arxiv_2512_11983.isIrregularGrowth_threeAPFreeIrregularSeq`,
  `Papers.arxiv_2512_11983.not_isBigO_log_threeAPFreeIrregularSeq_sub_ansatz`,
  `Papers.arxiv_2512_11983.isBigO_logRatio_threeAPFreeIrregularSeq_sub`,
  `Papers.arxiv_2512_11983.bounded_abs_directDeviation_threeAPFreeIrregularSeq`,
  `Papers.arxiv_2512_11983.criticalLowerGap_threeAPFreeIrregularSeq`.
* `Papers.arxiv_2512_11983.peakSubseq`, `Papers.arxiv_2512_11983.troughSubseq`,
  `Papers.arxiv_2512_11983.oscillatingThreeAPFreeSeq`,
  `Papers.arxiv_2512_11983.strictMono_oscillatingThreeAPFreeSeq`,
  `Papers.arxiv_2512_11983.threeAPFree_range_oscillatingThreeAPFreeSeq`,
  `Papers.arxiv_2512_11983.isTheta_oscillatingThreeAPFreeSeq_peakSubseq`,
  `Papers.arxiv_2512_11983.isBigO_logRatio_oscillatingThreeAPFreeSeq_peakSubseq`,
  `Papers.arxiv_2512_11983.isTheta_oscillatingThreeAPFreeSeq_troughSubseq`,
  `Papers.arxiv_2512_11983.isBigO_logRatio_oscillatingThreeAPFreeSeq_troughSubseq`,
  `Papers.arxiv_2512_11983.directDeviation_oscillatingThreeAPFreeSeq_troughSubseq_le`,
  `Papers.arxiv_2512_11983.two_sided_directDeviation_oscillatingThreeAPFreeSeq`,
  `Papers.arxiv_2512_11983.growth_regime_oscillatingThreeAPFreeSeq`.

## Source correspondence

* N. Sothanaphan, *Irregular Stanley sequences plausibly do not have growth `Θ(n^2/log n)`*,
  `arXiv:2512.11983v1` (2025): Section 3.2 and Appendix (`w = 20`, line 228), Section 3.3 and
  Appendix (`L = 25`, line 263), Section 3.4 (line 106), and Section 4.1 (`η = 0.1`, lines
  136–141).

## Formalization Notes

* Supports the Section 3.4 (line 106) `arXiv:2512.11983v1` discrepancy via the standing-assumption-
  compliant strictly increasing `ThreeAPFree` witness `threeAPFreeIrregularSeq`
  (`not_isBigO_log_threeAPFreeIrregularSeq_sub_ansatz` and
  `isBigO_logRatio_threeAPFreeIrregularSeq_sub`).
-/

public section

open Asymptotics Filter PaperLib
open scoped Topology

namespace Papers.arxiv_2512_11983

/-! ### Helper Logarithmic, Power-Law, and Subsequence Asymptotic Lemmas -/

private lemma one_lt_log_of_three_le {k : ℕ} (hk : 3 ≤ k) : 1 < Real.log (k : ℝ) :=
  (Real.lt_log_iff_exp_lt (by positivity)).mpr
    (Real.exp_one_lt_three.trans_le (by exact_mod_cast hk))

private lemma log_pos_of_three_le {k : ℕ} (hk : 3 ≤ k) : 0 < Real.log (k : ℝ) :=
  zero_lt_one.trans (one_lt_log_of_three_le hk)

private lemma log_three_div_log_two_pos : 0 < Real.log 3 / Real.log 2 :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

private lemma log_two_div_log_three_pos : 0 < Real.log 2 / Real.log 3 :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

private lemma two_rpow_log_three_div_log_two : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num)]
  have hmul : Real.log 2 * (Real.log 3 / Real.log 2) = Real.log 3 := by field_simp [hlog2.ne']
  rw [hmul, Real.exp_log (by norm_num)]

private lemma log_three_div_log_two_lt_two : Real.log 3 / Real.log 2 < 2 := by
  linarith [one_tenth_lt_two_sub_log_three_div_log_two]

private lemma abs_le_max_abs {u x y : ℝ} (hlo : y ≤ u) (hhi : u ≤ x) : |u| ≤ max |x| |y| := by
  refine abs_le.mpr ⟨?_, hhi.trans ((le_abs_self x).trans (le_max_left _ _))⟩
  linarith [neg_abs_le y, le_max_right |x| |y|]

private lemma tendsto_log_natCast_atTop : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_one_div_log_atTop :
    Tendsto (fun k : ℕ ↦ 1 / Real.log (k : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop

private lemma tendsto_log_log_div_log_atTop :
    Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) atTop (nhds 0) := by
  have hdiv : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
    refine (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _ using by rw [Real.rpow_one]
  exact hdiv.comp tendsto_log_natCast_atTop

private lemma sq_div_log_mono_step {k : ℕ} (hk : 3 ≤ k) :
    (k : ℝ) ^ 2 / Real.log (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / Real.log ((k + 1 : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog_gt1 : 1 < Real.log (k : ℝ) := one_lt_log_of_three_le hk
  have hlog_pos : 0 < Real.log (k : ℝ) := zero_lt_one.trans hlog_gt1
  have hlog1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
  have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hlog_step : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) + 1 / (k : ℝ) := by
    have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
      rw [hk1_cast]; field_simp [hk_pos.ne']
    have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < ((k + 1 : ℕ) : ℝ) / (k : ℝ))
    rw [Real.log_div (by positivity) hk_pos.ne', hdiv] at hle
    linarith
  have hcross : (k : ℝ) ^ 2 * Real.log ((k + 1 : ℕ) : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) ^ 2 * Real.log (k : ℝ) := by
    have hmul : (k : ℝ) ^ 2 * Real.log ((k + 1 : ℕ) : ℝ) ≤
        (k : ℝ) ^ 2 * Real.log (k : ℝ) + (k : ℝ) := by
      calc (k : ℝ) ^ 2 * Real.log ((k + 1 : ℕ) : ℝ)
          ≤ (k : ℝ) ^ 2 * (Real.log (k : ℝ) + 1 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_step (sq_nonneg _)
        _ = (k : ℝ) ^ 2 * Real.log (k : ℝ) + (k : ℝ) := by field_simp [hk_pos.ne']
    have hlog_cmp : (k : ℝ) ≤ (2 * (k : ℝ) + 1) * Real.log (k : ℝ) := by nlinarith
    have hsq_eq : ((k + 1 : ℕ) : ℝ) ^ 2 * Real.log (k : ℝ) =
        (k : ℝ) ^ 2 * Real.log (k : ℝ) + (2 * (k : ℝ) + 1) * Real.log (k : ℝ) := by
      rw [hk1_cast]; ring
    linarith
  exact (div_le_div_iff₀ hlog_pos hlog1_pos).mpr hcross

private lemma isBigO_logRatio_rpow_div_log_sub_along {a φ : ℕ → ℕ} {A : ℝ}
    (hφ : Tendsto φ atTop atTop)
    (hΘ : (fun m : ℕ ↦ (a (φ m) : ℝ)) =Θ[atTop]
      (fun m : ℕ ↦ (φ m : ℝ) ^ A / Real.log (φ m : ℝ))) :
    (fun m : ℕ ↦ logRatio a (φ m) -
        (A + (-1 : ℝ) * (Real.log (Real.log (φ m : ℝ)) / Real.log (φ m : ℝ))))
      =O[atTop] (fun m : ℕ ↦ 1 / Real.log (φ m : ℝ)) := by
  obtain ⟨c₁, hc₁, hhi⟩ := hΘ.1.exists_pos
  obtain ⟨c₂, hc₂, hlo⟩ := hΘ.2.exists_pos
  refine IsBigO.of_bound (max |Real.log c₁| |Real.log (1 / c₂)|) ?_
  filter_upwards [hφ.eventually (eventually_ge_atTop 3), hhi.bound, hlo.bound] with
    m hm3 hm_hi hm_lo
  have hpm_pos : (0 : ℝ) < (φ m : ℝ) := by exact_mod_cast (by omega : 0 < φ m)
  have hlog_pos := log_pos_of_three_le hm3
  have hq_pos : 0 < (φ m : ℝ) ^ A / Real.log (φ m : ℝ) := by positivity
  rw [Real.norm_of_nonneg hq_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hm_lo
  have ha_lo : (1 / c₂) * ((φ m : ℝ) ^ A / Real.log (φ m : ℝ)) ≤ (a (φ m) : ℝ) := by
    rw [one_div_mul_eq_div, div_le_iff₀ hc₂]; linarith
  have ha_pos : 0 < (a (φ m) : ℝ) := (mul_pos (one_div_pos.mpr hc₂) hq_pos).trans_le ha_lo
  have hlog_lo : Real.log (1 / c₂) + A * Real.log (φ m : ℝ) - Real.log (Real.log (φ m : ℝ)) ≤
      Real.log (a (φ m) : ℝ) := by
    have hle := Real.log_le_log (mul_pos (one_div_pos.mpr hc₂) hq_pos) ha_lo
    rw [Real.log_mul (one_div_pos.mpr hc₂).ne' hq_pos.ne',
      Real.log_div (Real.rpow_pos_of_pos hpm_pos A).ne' hlog_pos.ne',
      Real.log_rpow hpm_pos] at hle
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hq_pos.le] at hm_hi
  have hlog_hi : Real.log (a (φ m) : ℝ) ≤
      Real.log c₁ + A * Real.log (φ m : ℝ) - Real.log (Real.log (φ m : ℝ)) := by
    have hle := Real.log_le_log ha_pos hm_hi
    rw [Real.log_mul hc₁.ne' hq_pos.ne',
      Real.log_div (Real.rpow_pos_of_pos hpm_pos A).ne' hlog_pos.ne',
      Real.log_rpow hpm_pos] at hle
    linarith
  have herr_abs :
      |Real.log (a (φ m) : ℝ) - A * Real.log (φ m : ℝ) + Real.log (Real.log (φ m : ℝ))| ≤
        max |Real.log c₁| |Real.log (1 / c₂)| := abs_le_max_abs (by linarith) (by linarith)
  have hrewrite :
      logRatio a (φ m) -
          (A + (-1 : ℝ) * (Real.log (Real.log (φ m : ℝ)) / Real.log (φ m : ℝ))) =
        (Real.log (a (φ m) : ℝ) - A * Real.log (φ m : ℝ) + Real.log (Real.log (φ m : ℝ))) *
          (1 / Real.log (φ m : ℝ)) := by
    rw [logRatio_def]; field_simp [hlog_pos.ne']; ring
  rw [hrewrite, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right herr_abs (norm_nonneg _)

private lemma tendsto_logRatio_of_isTheta_rpow_div_log_along {a φ : ℕ → ℕ} {A : ℝ}
    (hφ : Tendsto φ atTop atTop)
    (hΘ : (fun m : ℕ ↦ (a (φ m) : ℝ)) =Θ[atTop]
      (fun m : ℕ ↦ (φ m : ℝ) ^ A / Real.log (φ m : ℝ))) :
    Tendsto (fun m : ℕ ↦ logRatio a (φ m)) atTop (nhds A) := by
  have hrem := (isBigO_logRatio_rpow_div_log_sub_along hφ hΘ).trans_tendsto
    (tendsto_one_div_log_atTop.comp hφ)
  have hbase : Tendsto
      (fun m : ℕ ↦ A + (-1 : ℝ) * (Real.log (Real.log (φ m : ℝ)) / Real.log (φ m : ℝ)))
      atTop (nhds A) := by
    have hll := (tendsto_log_log_div_log_atTop.comp hφ).const_mul (-1 : ℝ)
    simpa [add_zero] using (tendsto_const_nhds (x := A)).add hll
  simpa using hrem.add hbase

/-! ### Section 1: 1-Based Diagnostics on the Regular Stanley Sequence `S(0, 1)` -/

section RegularStanleyOneBased

/-- For all `k : ℕ`, `stanleyOneBased 1 (k + 1)` equals `StanleySequence.binaryToTernary k`. -/
theorem stanleyOneBased_one_succ (k : ℕ) :
    stanleyOneBased 1 (k + 1) = StanleySequence.binaryToTernary k := by
  rw [stanleyOneBased_succ, StanleySequence.twoSeed_one_eq_binaryToTernary]

/-- The 1-based regular Stanley sequence `stanleyOneBased 1` (`S(0, 1)`) has regular growth
`Θ(k ^ (log 3 / log 2))`. -/
theorem isRegularGrowth_stanleyOneBased_one :
    StanleySequence.IsRegularGrowth (stanleyOneBased 1) := by
  rw [isRegularGrowth_stanleyOneBased_iff, StanleySequence.isRegularGrowth_iff]
  exact StanleySequence.isTheta_twoSeed_one

/-- `stanleyOneBased 1` does not have irregular growth `Θ(k ^ 2 / log k)`. -/
theorem not_isIrregularGrowth_stanleyOneBased_one :
    ¬ StanleySequence.IsIrregularGrowth (stanleyOneBased 1) :=
  fun hirr ↦ StanleySequence.not_isRegularGrowth_and_isIrregularGrowth (stanleyOneBased 1)
    ⟨isRegularGrowth_stanleyOneBased_one, hirr⟩

/-- The critical lower exponent gap of `stanleyOneBased 1` equals `2 - log 3 / log 2`. -/
theorem criticalLowerGap_stanleyOneBased_one :
    StanleySequence.criticalLowerGap (stanleyOneBased 1) = 2 - Real.log 3 / Real.log 2 := by
  rw [criticalLowerGap_stanleyOneBased, StanleySequence.criticalLowerGap_twoSeed_one]

/-- The normalized logarithmic ratio `logRatio (stanleyOneBased 1) k` converges to
`log 3 / log 2` as `k → ∞`. -/
theorem tendsto_logRatio_stanleyOneBased_one :
    Tendsto (logRatio (stanleyOneBased 1)) atTop (nhds (Real.log 3 / Real.log 2)) :=
  tendsto_logRatio_of_isRegularGrowth isRegularGrowth_stanleyOneBased_one

/-- For every smoothing window `1 ≤ L`, the boxcar-smoothed log-ratio
`boxSmooth L (logRatio (stanleyOneBased 1)) k` converges to `log 3 / log 2` as `k → ∞`. -/
theorem tendsto_boxSmooth_logRatio_stanleyOneBased_one {L : ℕ} (hL : 1 ≤ L) :
    Tendsto (boxSmooth L (logRatio (stanleyOneBased 1))) atTop
      (nhds (Real.log 3 / Real.log 2)) :=
  tendsto_boxSmooth hL tendsto_logRatio_stanleyOneBased_one

/-- Instantiation at window length `L = 25` matching the paper's Appendix smoothing script:
`boxSmooth 25 (logRatio (stanleyOneBased 1)) k → log 3 / log 2`. -/
theorem tendsto_boxSmooth_twentyFive_logRatio_stanleyOneBased_one :
    Tendsto (boxSmooth 25 (logRatio (stanleyOneBased 1))) atTop
      (nhds (Real.log 3 / Real.log 2)) :=
  tendsto_boxSmooth_logRatio_stanleyOneBased_one (by decide)

/-- For every fixed half-width `1 ≤ w`, the 1-based windowed local exponent
`windowedExponent (stanleyOneBased 1) w (2 ^ m + 1)` diverges to `+∞` as `m → ∞` along the
shifted binary jump scale `k_m = 2 ^ m + 1`. -/
theorem tendsto_windowedExponent_stanleyOneBased_one_atTop {w : ℕ} (hw : 1 ≤ w) :
    Tendsto (fun m : ℕ ↦ windowedExponent (stanleyOneBased 1) w (2 ^ m + 1)) atTop atTop := by
  have hpow : Tendsto (fun m : ℕ ↦ (2 : ℕ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hφ : Tendsto (fun m : ℕ ↦ (2 : ℕ) ^ m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_succ _) hpow
  refine tendsto_windowedExponent_atTop_of_mul_jump hw (c := 2) (by norm_num) hφ ?_ ?_
  · filter_upwards [hpow.eventually (eventually_ge_atTop (w + 1))] with m hm
    have hsub : 2 ^ m + 1 - w - 1 = 2 ^ m - w := by omega
    rw [stanleyOneBased_def, hsub, StanleySequence.twoSeed_one_eq_binaryToTernary]
    simpa using StanleySequence.strictMono_binaryToTernary (by omega : 0 < 2 ^ m - w)
  · filter_upwards [hpow.eventually (eventually_ge_atTop (w + 1))] with m hm
    have hsub : 2 ^ m + 1 - w - 1 = 2 ^ m - w := by omega
    have hadd : 2 ^ m + 1 + w - 1 = 2 ^ m + w := by omega
    rw [stanleyOneBased_def, stanleyOneBased_def, hsub, hadd,
      StanleySequence.twoSeed_one_eq_binaryToTernary]
    have hlo :=
      StanleySequence.strictMono_binaryToTernary.monotone (by omega : 2 ^ m - w ≤ 2 ^ m - 1)
    have hhi : 3 ^ m ≤ StanleySequence.binaryToTernary (2 ^ m + w) :=
      StanleySequence.binaryToTernary_two_pow m ▸
        StanleySequence.strictMono_binaryToTernary.monotone (by omega)
    have hid := two_mul_binaryToTernary_two_pow_sub_one_add_one m
    exact_mod_cast (by omega :
      2 * StanleySequence.binaryToTernary (2 ^ m - w) ≤
        StanleySequence.binaryToTernary (2 ^ m + w))

/-- Instantiation at window half-width `w = 20` matching the paper's Appendix windowed-exponent
script: `windowedExponent (stanleyOneBased 1) 20 (2 ^ m + 1) → +∞`. -/
theorem tendsto_windowedExponent_stanleyOneBased_one_twenty_atTop :
    Tendsto (fun m : ℕ ↦ windowedExponent (stanleyOneBased 1) 20 (2 ^ m + 1)) atTop atTop :=
  tendsto_windowedExponent_stanleyOneBased_one_atTop (by decide)

/-- In contrast to fixed windows `w`, wide logarithmically growing windows `(4 ^ m - 2 ^ m, 4 ^ m)`
stabilize `windowedExponent (stanleyOneBased 1)` to `log 3 / log 2`. -/
theorem tendsto_windowedExponent_stanleyOneBased_one_wide :
    Tendsto (fun m : ℕ ↦ windowedExponent (stanleyOneBased 1) (4 ^ m - 2 ^ m) (4 ^ m))
      atTop (nhds (Real.log 3 / Real.log 2)) := by
  have hreg :
      (fun k : ℕ ↦ (stanleyOneBased 1 k : ℝ)) =Θ[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (Real.log 3 / Real.log 2)) :=
    StanleySequence.isRegularGrowth_iff.mp isRegularGrowth_stanleyOneBased_one
  refine tendsto_windowedExponent_of_isTheta_rpow_of_log_sub_atTop hreg ?_ ?_
  · have hpow2 : Tendsto (fun m : ℕ ↦ (2 : ℕ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by decide)
    refine tendsto_atTop_mono (fun m ↦ ?_) hpow2
    have hle : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by decide) m
    omega
  · have hlin : Tendsto (fun m : ℕ ↦ (m : ℝ) * Real.log 2) atTop atTop :=
      Tendsto.atTop_mul_const (Real.log_pos (by norm_num)) tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop 1] with m _
    have hle : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by decide) m
    have h4eq : 4 ^ m = 2 ^ m * 2 ^ m := by
      calc 4 ^ m = (2 * 2) ^ m := by norm_num
        _ = 2 ^ m * 2 ^ m := Nat.mul_pow 2 2 m
    have hminus_eq : 4 ^ m - (4 ^ m - 2 ^ m) = 2 ^ m := Nat.sub_sub_self hle
    have hplus_ge : 2 ^ m * 2 ^ m ≤ 4 ^ m + (4 ^ m - 2 ^ m) :=
      h4eq ▸ Nat.le_add_right (4 ^ m) (4 ^ m - 2 ^ m)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hmul_log : (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) := (Real.log_pow 2 m).symm
    have hcast2 : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
    rw [hminus_eq]
    calc (m : ℝ) * Real.log 2
        = Real.log (((2 ^ m * 2 ^ m : ℕ) : ℝ)) - Real.log ((2 ^ m : ℕ) : ℝ) := by
          rw [Nat.cast_mul, hcast2, Real.log_mul h2pos.ne' h2pos.ne', hmul_log]; ring
      _ ≤ Real.log ((4 ^ m + (4 ^ m - 2 ^ m) : ℕ) : ℝ) - Real.log ((2 ^ m : ℕ) : ℝ) :=
          sub_le_sub_right (Real.log_le_log (by positivity) (by exact_mod_cast hplus_ge)) _

/-- The direct logarithmic deviation `directDeviation (stanleyOneBased 1) k` diverges to `-∞` as
`k → ∞`, reflecting that `stanleyOneBased 1` grows strictly slower than `k ^ 2 / log k`. -/
theorem tendsto_directDeviation_stanleyOneBased_one_atBot :
    Tendsto (directDeviation (stanleyOneBased 1)) atTop atBot := by
  have hres :
      Tendsto (fun k : ℕ ↦
          logRatio (stanleyOneBased 1) k -
            (2 - Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)))
        atTop (nhds (Real.log 3 / Real.log 2 - 2)) := by
    have h2 : Tendsto (fun k : ℕ ↦ 2 - Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))
        atTop (nhds 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_log_log_div_log_atTop
    exact tendsto_logRatio_stanleyOneBased_one.sub h2
  have hlt : Real.log 3 / Real.log 2 - 2 < -(1 / 10 : ℝ) := by
    linarith [one_tenth_lt_two_sub_log_three_div_log_two]
  have hev_le : ∀ᶠ k in atTop,
      directDeviation (stanleyOneBased 1) k ≤ -(1 / 10 : ℝ) * Real.log (k : ℝ) := by
    filter_upwards [eventually_ge_atTop 3, hres.eventually (eventually_lt_nhds hlt)] with
      k hk3 hk_lt
    have hlog_pos := log_pos_of_three_le hk3
    rw [directDeviation_eq_mul_logRatio hk3]
    nlinarith [mul_le_mul_of_nonneg_left hk_lt.le hlog_pos.le]
  have hbot : Tendsto (fun k : ℕ ↦ -(1 / 10 : ℝ) * Real.log (k : ℝ)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp
      (tendsto_log_natCast_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 10))).congr
      fun k ↦ (neg_mul _ _).symm
  exact tendsto_atBot_mono' atTop hev_le hbot

end RegularStanleyOneBased

/-! ### Section 2: Standing-Assumption-Compliant `ThreeAPFree` Irregular-Growth Benchmark -/

section IrregularBenchmarkWitness

/-- Nondecreasing real envelope `u(k) = (k ^ 2 / log k) ^ (log 2 / log 3)` for `3 ≤ k` (and `0`
for `k < 3`), serving as the inverse binary-to-ternary scaling envelope. -/
noncomputable def irregularEnv (k : ℕ) : ℝ :=
  if k < 3 then 0
  else ((k : ℝ) ^ 2 / Real.log (k : ℝ)) ^ (Real.log 2 / Real.log 3)

/-- Definitional unfolding of `irregularEnv`. -/
theorem irregularEnv_def (k : ℕ) :
    irregularEnv k =
      if k < 3 then 0
      else ((k : ℝ) ^ 2 / Real.log (k : ℝ)) ^ (Real.log 2 / Real.log 3) := by rfl

/-- `irregularEnv k` is everywhere nonnegative. -/
theorem irregularEnv_nonneg (k : ℕ) : 0 ≤ irregularEnv k := by
  rw [irregularEnv_def]
  split_ifs with hk
  · exact le_rfl
  · have hlog_pos := log_pos_of_three_le (by omega : 3 ≤ k)
    exact Real.rpow_nonneg (by positivity) _

/-- `irregularEnv` is monotone on `ℕ`. -/
theorem monotone_irregularEnv : Monotone irregularEnv := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hk : k + 1 < 3
  · have hk' : k < 3 := by omega
    rw [irregularEnv_def, irregularEnv_def]; simp only [hk, hk', ↓reduceIte]; exact le_rfl
  · by_cases hk3 : k < 3
    · rw [irregularEnv_def]; simp only [hk3, ↓reduceIte]; exact irregularEnv_nonneg (k + 1)
    · have hk_ge : 3 ≤ k := by omega
      rw [irregularEnv_def, irregularEnv_def]; simp only [hk3, hk, ↓reduceIte]
      have hlog_pos := log_pos_of_three_le hk_ge
      exact Real.rpow_le_rpow (by positivity) (sq_div_log_mono_step hk_ge)
        log_two_div_log_three_pos.le

/-- Raising `irregularEnv k` to `log 3 / log 2` recovers `k ^ 2 / log k` for `3 ≤ k`. -/
theorem irregularEnv_rpow_log_three_div_log_two {k : ℕ} (hk : 3 ≤ k) :
    (irregularEnv k) ^ (Real.log 3 / Real.log 2) = (k : ℝ) ^ 2 / Real.log (k : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogk_pos := log_pos_of_three_le hk
  have hnk : ¬ k < 3 := by omega
  rw [irregularEnv_def]; simp only [hnk, ↓reduceIte]
  rw [← Real.rpow_mul (by positivity)]
  have hone : (Real.log 2 / Real.log 3) * (Real.log 3 / Real.log 2) = 1 := by
    field_simp [hlog2_pos.ne', hlog3_pos.ne']
  rw [hone, Real.rpow_one]

/-- Eventually `(k : ℝ) ≤ irregularEnv k`, because `2 * (log 2 / log 3) > 1`. -/
theorem eventually_le_irregularEnv : ∀ᶠ (k : ℕ) in atTop, (k : ℝ) ≤ irregularEnv k := by
  have hδ : 0 < 2 - Real.log 3 / Real.log 2 := sub_pos.mpr log_three_div_log_two_lt_two
  have hlo : (fun k : ℕ ↦ Real.log (k : ℝ)) =o[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (2 - Real.log 3 / Real.log 2)) :=
    (isLittleO_log_rpow_atTop hδ).comp_tendsto tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, hlo.def zero_lt_one] with k hk3 hk_bound
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog_pos := log_pos_of_three_le hk3
  rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (by positivity), one_mul] at hk_bound
  have hmul : (k : ℝ) ^ (Real.log 3 / Real.log 2) * Real.log (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    calc (k : ℝ) ^ (Real.log 3 / Real.log 2) * Real.log (k : ℝ)
        ≤ (k : ℝ) ^ (Real.log 3 / Real.log 2) * (k : ℝ) ^ (2 - Real.log 3 / Real.log 2) := by
          gcongr
      _ = (k : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_add hk_pos, add_sub_cancel]
      _ = (k : ℝ) ^ 2 := Real.rpow_two (k : ℝ)
  have hdiv : (k : ℝ) ^ (Real.log 3 / Real.log 2) ≤ (k : ℝ) ^ 2 / Real.log (k : ℝ) :=
    (le_div_iff₀ hlog_pos).mpr hmul
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv log_two_div_log_three_pos.le
  rw [← Real.rpow_mul hk_pos.le] at hrpow
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hone : (Real.log 3 / Real.log 2) * (Real.log 2 / Real.log 3) = 1 := by
    field_simp [hlog2_pos.ne', hlog3_pos.ne']
  rw [hone, Real.rpow_one] at hrpow
  have hnk : ¬ k < 3 := by omega
  rw [irregularEnv_def]; simp only [hnk, ↓reduceIte]; exact hrpow

/-- Strictly increasing index map `k ↦ k + ⌊irregularEnv k⌋₊` thinning
`StanleySequence.binaryToTernary`. -/
noncomputable def irregularIdx (k : ℕ) : ℕ := k + ⌊irregularEnv k⌋₊

/-- Definitional unfolding of `irregularIdx`. -/
theorem irregularIdx_def (k : ℕ) : irregularIdx k = k + ⌊irregularEnv k⌋₊ := by rfl

/-- `irregularIdx 0 = 0`. -/
@[simp]
theorem irregularIdx_zero : irregularIdx 0 = 0 := by
  rw [irregularIdx_def, irregularEnv_def]; simp

/-- `irregularIdx` is strictly increasing. -/
theorem strictMono_irregularIdx : StrictMono irregularIdx := by
  intro i j hij
  rw [irregularIdx_def, irregularIdx_def]
  have hfloor : ⌊irregularEnv i⌋₊ ≤ ⌊irregularEnv j⌋₊ :=
    Nat.floor_mono (monotone_irregularEnv hij.le)
  omega

/-- Explicit strictly increasing `ThreeAPFree` irregular-growth benchmark sequence starting at `0`,
obtained by thinning `StanleySequence.binaryToTernary` along `irregularIdx`. -/
noncomputable def threeAPFreeIrregularSeq (k : ℕ) : ℕ :=
  StanleySequence.binaryToTernary (irregularIdx k)

/-- Definitional unfolding of `threeAPFreeIrregularSeq`. -/
theorem threeAPFreeIrregularSeq_def (k : ℕ) :
    threeAPFreeIrregularSeq k = StanleySequence.binaryToTernary (irregularIdx k) := by rfl

/-- `threeAPFreeIrregularSeq 0 = 0`. -/
@[simp]
theorem threeAPFreeIrregularSeq_zero : threeAPFreeIrregularSeq 0 = 0 := by
  rw [threeAPFreeIrregularSeq_def, irregularIdx_zero, StanleySequence.binaryToTernary_zero]

/-- `threeAPFreeIrregularSeq` is strictly increasing. -/
theorem strictMono_threeAPFreeIrregularSeq : StrictMono threeAPFreeIrregularSeq := by
  intro i j hij
  rw [threeAPFreeIrregularSeq_def, threeAPFreeIrregularSeq_def]
  exact StanleySequence.strictMono_binaryToTernary (strictMono_irregularIdx hij)

/-- Every term `threeAPFreeIrregularSeq k` with `1 ≤ k` is strictly positive. -/
theorem threeAPFreeIrregularSeq_pos {k : ℕ} (hk : 1 ≤ k) : 0 < threeAPFreeIrregularSeq k :=
  threeAPFreeIrregularSeq_zero ▸ strictMono_threeAPFreeIrregularSeq hk

/-- The range of `threeAPFreeIrregularSeq` is unconditionally `ThreeAPFree`. -/
theorem threeAPFree_range_threeAPFreeIrregularSeq :
    ThreeAPFree (Set.range threeAPFreeIrregularSeq) := by
  refine StanleySequence.threeAPFree_range_binaryToTernary.mono ?_
  rintro x ⟨k, rfl⟩
  exact ⟨irregularIdx k, (threeAPFreeIrregularSeq_def k).symm⟩

/-- For every `3 ≤ k`, `(1 / 3) * (k ^ 2 / log k) ≤ threeAPFreeIrregularSeq k`. -/
theorem threeAPFreeIrregularSeq_lower_bound {k : ℕ} (hk : 3 ≤ k) :
    (1 / 3 : ℝ) * ((k : ℝ) ^ 2 / Real.log (k : ℝ)) ≤ (threeAPFreeIrregularSeq k : ℝ) := by
  have hk1 : 1 ≤ irregularIdx k := by rw [irregularIdx_def]; omega
  have henv_le : irregularEnv k ≤ (irregularIdx k : ℝ) := by
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hlt := Nat.lt_floor_add_one (irregularEnv k)
    rw [irregularIdx_def, Nat.cast_add]; linarith
  have hrpow_le : (k : ℝ) ^ 2 / Real.log (k : ℝ) ≤
      (irregularIdx k : ℝ) ^ (Real.log 3 / Real.log 2) := by
    rw [← irregularEnv_rpow_log_three_div_log_two hk]
    exact Real.rpow_le_rpow (irregularEnv_nonneg k) henv_le log_three_div_log_two_pos.le
  have hbt := (StanleySequence.binaryToTernary_bounds hk1).1
  rw [← threeAPFreeIrregularSeq_def] at hbt
  nlinarith

/-- `threeAPFreeIrregularSeq` satisfies `StanleySequence.IsIrregularGrowth`, witnessing an explicit
strictly increasing `ThreeAPFree` sequence starting at `0` with growth `Θ(k ^ 2 / log k)`. -/
theorem isIrregularGrowth_threeAPFreeIrregularSeq :
    StanleySequence.IsIrregularGrowth threeAPFreeIrregularSeq := by
  rw [StanleySequence.isIrregularGrowth_iff]
  refine ⟨IsBigO.of_bound 9 ?_, IsBigO.of_bound 3 ?_⟩
  · filter_upwards [eventually_ge_atTop 3, eventually_le_irregularEnv] with k hk3 hk_env
    have hlog_pos := log_pos_of_three_le hk3
    have hidx_pos : 1 ≤ irregularIdx k := by rw [irregularIdx_def]; omega
    have hbt := (StanleySequence.binaryToTernary_bounds hidx_pos).2
    rw [← threeAPFreeIrregularSeq_def] at hbt
    have hidx_le : (irregularIdx k : ℝ) ≤ 2 * irregularEnv k := by
      rw [irregularIdx_def, Nat.cast_add]
      linarith [Nat.floor_le (irregularEnv_nonneg k)]
    have hrpow_le : (irregularIdx k : ℝ) ^ (Real.log 3 / Real.log 2) ≤
        3 * ((k : ℝ) ^ 2 / Real.log (k : ℝ)) := by
      calc (irregularIdx k : ℝ) ^ (Real.log 3 / Real.log 2)
          ≤ (2 * irregularEnv k) ^ (Real.log 3 / Real.log 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hidx_le log_three_div_log_two_pos.le
        _ = (2 : ℝ) ^ (Real.log 3 / Real.log 2) *
              (irregularEnv k) ^ (Real.log 3 / Real.log 2) :=
            Real.mul_rpow (by norm_num) (irregularEnv_nonneg k)
        _ = 3 * ((k : ℝ) ^ 2 / Real.log (k : ℝ)) := by
            rw [two_rpow_log_three_div_log_two, irregularEnv_rpow_log_three_div_log_two hk3]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    linarith
  · filter_upwards [eventually_ge_atTop 3] with k hk3
    have hlog_pos := log_pos_of_three_le hk3
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith [threeAPFreeIrregularSeq_lower_bound hk3]

/-- **Standing-assumption-compliant disproof of the un-normalized logarithmic regression
display**: even when all standing paper assumptions (`a 0 = 0`, `StrictMono a`,
`ThreeAPFree (Set.range a)`, and `IsIrregularGrowth a`) are enforced via
`threeAPFreeIrregularSeq`, no `(A, B)` satisfies
`log a_k - (A + B * (log (log k) / log k)) = O(1 / log k)`. -/
theorem not_isBigO_log_threeAPFreeIrregularSeq_sub_ansatz (A B : ℝ) :
    ¬ ((fun k : ℕ ↦
        Real.log (threeAPFreeIrregularSeq k : ℝ) -
          (A + B * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))))
      =O[atTop] (fun k : ℕ ↦ 1 / Real.log (k : ℝ))) :=
  not_isBigO_log_sub_ansatz_of_isIrregularGrowth isIrregularGrowth_threeAPFreeIrregularSeq A B

/-- Repaired normalized `logRatio` expansion on `threeAPFreeIrregularSeq` with `(A, B) = (2, -1)`:
`logRatio threeAPFreeIrregularSeq k - (2 - log (log k) / log k) = O(1 / log k)`. -/
theorem isBigO_logRatio_threeAPFreeIrregularSeq_sub :
    (fun k : ℕ ↦
        logRatio threeAPFreeIrregularSeq k -
          (2 - Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)))
      =O[atTop] (fun k : ℕ ↦ 1 / Real.log (k : ℝ)) :=
  isBigO_logRatio_sub_of_isIrregularGrowth isIrregularGrowth_threeAPFreeIrregularSeq

/-- `logRatio threeAPFreeIrregularSeq k → 2` as `k → ∞`. -/
theorem tendsto_logRatio_threeAPFreeIrregularSeq :
    Tendsto (logRatio threeAPFreeIrregularSeq) atTop (nhds 2) :=
  tendsto_logRatio_of_isIrregularGrowth isIrregularGrowth_threeAPFreeIrregularSeq

/-- For every `1 ≤ L`, `boxSmooth L (logRatio threeAPFreeIrregularSeq) k → 2` as `k → ∞`. -/
theorem tendsto_boxSmooth_logRatio_threeAPFreeIrregularSeq {L : ℕ} (hL : 1 ≤ L) :
    Tendsto (boxSmooth L (logRatio threeAPFreeIrregularSeq)) atTop (nhds 2) :=
  tendsto_boxSmooth hL tendsto_logRatio_threeAPFreeIrregularSeq

/-- Direct logarithmic deviation `|directDeviation threeAPFreeIrregularSeq k|` is eventually
bounded. -/
theorem bounded_abs_directDeviation_threeAPFreeIrregularSeq :
    ∃ M : ℝ, ∀ᶠ k in atTop, |directDeviation threeAPFreeIrregularSeq k| ≤ M := by
  refine (isIrregularGrowth_iff_eventually_abs_directDeviation_le ?_).mp
    isIrregularGrowth_threeAPFreeIrregularSeq
  filter_upwards [eventually_ge_atTop 1] with k hk using threeAPFreeIrregularSeq_pos hk

/-- The critical lower exponent gap of `threeAPFreeIrregularSeq` is `0`. -/
theorem criticalLowerGap_threeAPFreeIrregularSeq :
    StanleySequence.criticalLowerGap threeAPFreeIrregularSeq = 0 :=
  StanleySequence.criticalLowerGap_eq_zero_of_isIrregularGrowth
    isIrregularGrowth_threeAPFreeIrregularSeq

/-- `threeAPFreeIrregularSeq` does not have regular growth `Θ(k ^ (log 3 / log 2))`. -/
theorem not_isRegularGrowth_threeAPFreeIrregularSeq :
    ¬ StanleySequence.IsRegularGrowth threeAPFreeIrregularSeq :=
  fun hreg ↦ StanleySequence.not_isRegularGrowth_and_isIrregularGrowth threeAPFreeIrregularSeq
    ⟨hreg, isIrregularGrowth_threeAPFreeIrregularSeq⟩

end IrregularBenchmarkWitness

/-! ### Section 3: Joint Intended-Domain Non-Vacuity (`oscillatingThreeAPFreeSeq`) -/

section OscillatingWitness

/-- Exponentially spaced peak subsequence `peakSubseq m = 2 ^ (19 * 4 ^ m)`. -/
def peakSubseq (m : ℕ) : ℕ := 2 ^ (19 * 4 ^ m)

/-- Definitional unfolding of `peakSubseq`. -/
theorem peakSubseq_def (m : ℕ) : peakSubseq m = 2 ^ (19 * 4 ^ m) := by rfl

/-- Exponentially spaced trough subsequence `troughSubseq m = 2 ^ (20 * 4 ^ m)`. -/
def troughSubseq (m : ℕ) : ℕ := 2 ^ (20 * 4 ^ m)

/-- Definitional unfolding of `troughSubseq`. -/
theorem troughSubseq_def (m : ℕ) : troughSubseq m = 2 ^ (20 * 4 ^ m) := by rfl

/-- `peakSubseq` is strictly increasing. -/
theorem strictMono_peakSubseq : StrictMono peakSubseq := by
  intro m n hmn
  rw [peakSubseq_def, peakSubseq_def]
  exact Nat.pow_lt_pow_right (by decide)
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) hmn) (by decide))

/-- `troughSubseq` is strictly increasing. -/
theorem strictMono_troughSubseq : StrictMono troughSubseq := by
  intro m n hmn
  rw [troughSubseq_def, troughSubseq_def]
  exact Nat.pow_lt_pow_right (by decide)
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) hmn) (by decide))

/-- Every peak satisfies `3 ≤ 2 ^ 19 ≤ peakSubseq m`. -/
theorem three_le_peakSubseq (m : ℕ) : 3 ≤ peakSubseq m := by
  have h19 : 2 ^ 19 ≤ peakSubseq m := by
    simpa [peakSubseq_def] using strictMono_peakSubseq.monotone (Nat.zero_le m)
  omega

/-- Each peak lies strictly below its companion trough: `peakSubseq m < troughSubseq m`. -/
theorem peakSubseq_lt_troughSubseq (m : ℕ) : peakSubseq m < troughSubseq m := by
  rw [peakSubseq_def, troughSubseq_def]
  have hpow : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
  exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- Each trough lies strictly below the next peak: `troughSubseq m < peakSubseq (m + 1)`. -/
theorem troughSubseq_lt_peakSubseq_succ (m : ℕ) : troughSubseq m < peakSubseq (m + 1) := by
  rw [troughSubseq_def, peakSubseq_def, pow_succ']
  have hpow : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
  exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- Unique dyadic-quartic scale index `Nat.log 4 (Nat.log 2 k / 19)` locating `k` between
`peakSubseq m` and `peakSubseq (m + 1)` for `2 ^ 19 ≤ k`. -/
def oscScale (k : ℕ) : ℕ := Nat.log 4 (Nat.log 2 k / 19)

/-- Definitional unfolding of `oscScale`. -/
theorem oscScale_def (k : ℕ) : oscScale k = Nat.log 4 (Nat.log 2 k / 19) := by rfl

private lemma peakSubseq_le_and_lt_peakSubseq_succ {k : ℕ} (hk : 2 ^ 19 ≤ k) :
    peakSubseq (oscScale k) ≤ k ∧ k < peakSubseq (oscScale k + 1) := by
  have hk_ne : k ≠ 0 := by omega
  have hlog2_ge : 19 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) hk
  have hdiv_pos : 1 ≤ Nat.log 2 k / 19 := Nat.div_pos hlog2_ge (by decide)
  have hpow_le : 4 ^ oscScale k ≤ Nat.log 2 k / 19 :=
    Nat.pow_log_le_self 4 (by omega : Nat.log 2 k / 19 ≠ 0)
  have hlt_pow : Nat.log 2 k / 19 < 4 ^ (oscScale k + 1) :=
    Nat.lt_pow_succ_log_self (by decide) (Nat.log 2 k / 19)
  have hmul_le : 19 * 4 ^ oscScale k ≤ Nat.log 2 k := by
    rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by decide)).mp hpow_le
  have hmul_lt : Nat.log 2 k < 19 * 4 ^ (oscScale k + 1) := by
    rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul (by decide)).mp hlt_pow
  refine ⟨?_, ?_⟩
  · rw [peakSubseq_def]
    exact (Nat.pow_le_pow_right (by decide) hmul_le).trans (Nat.pow_log_le_self 2 hk_ne)
  · rw [peakSubseq_def]
    exact (Nat.lt_pow_succ_log_self (by decide) k).trans_le
      (Nat.pow_le_pow_right (by decide) hmul_lt)

private lemma oscScale_eq_of_mem {k m : ℕ} (hlo : peakSubseq m ≤ k)
    (hhi : k < peakSubseq (m + 1)) : oscScale k = m := by
  have hk_ne : k ≠ 0 := by have := three_le_peakSubseq m; omega
  rw [peakSubseq_def] at hlo hhi
  have hlog_lo : 19 * 4 ^ m ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) hlo
  have hlog_hi : Nat.log 2 k < 19 * 4 ^ (m + 1) := by
    by_contra hnot
    have hge : 19 * 4 ^ (m + 1) ≤ Nat.log 2 k := not_lt.mp hnot
    have hpow := (Nat.pow_le_pow_right (by decide) hge).trans (Nat.pow_log_le_self 2 hk_ne)
    omega
  have hdiv_lo : 4 ^ m ≤ Nat.log 2 k / 19 := by
    rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_comm]; exact hlog_lo
  have hdiv_hi : Nat.log 2 k / 19 < 4 ^ (m + 1) := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hlog_hi
  rw [oscScale_def, Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)]
  exact ⟨hdiv_lo, hdiv_hi⟩

/-- `oscScale (peakSubseq m) = m` for every `m : ℕ`. -/
@[simp]
theorem oscScale_peakSubseq (m : ℕ) : oscScale (peakSubseq m) = m :=
  oscScale_eq_of_mem le_rfl (strictMono_peakSubseq (Nat.lt_succ_self m))

/-- `oscScale (troughSubseq m) = m` for every `m : ℕ`. -/
@[simp]
theorem oscScale_troughSubseq (m : ℕ) : oscScale (troughSubseq m) = m :=
  oscScale_eq_of_mem (peakSubseq_lt_troughSubseq m).le (troughSubseq_lt_peakSubseq_succ m)

/-- Monotone index clamp flattening each plateau `[peakSubseq m, troughSubseq m]` onto
`peakSubseq m` and keeping `(troughSubseq m, peakSubseq (m + 1))` equal to `k`. -/
def oscIndexClamp (k : ℕ) : ℕ :=
  if k < 2 ^ 19 then 0
  else if k ≤ troughSubseq (oscScale k) then peakSubseq (oscScale k)
  else k

/-- Definitional unfolding of `oscIndexClamp`. -/
theorem oscIndexClamp_def (k : ℕ) :
    oscIndexClamp k =
      if k < 2 ^ 19 then 0
      else if k ≤ troughSubseq (oscScale k) then peakSubseq (oscScale k)
      else k := by rfl

/-- `oscIndexClamp k ≤ k` for every `k : ℕ`. -/
theorem oscIndexClamp_le (k : ℕ) : oscIndexClamp k ≤ k := by
  rw [oscIndexClamp_def]
  split_ifs with hk19 _
  · exact Nat.zero_le k
  · exact (peakSubseq_le_and_lt_peakSubseq_succ (not_lt.mp hk19)).1
  · exact le_rfl

/-- `oscIndexClamp (peakSubseq m) = peakSubseq m` for every `m : ℕ`. -/
@[simp]
theorem oscIndexClamp_peakSubseq (m : ℕ) : oscIndexClamp (peakSubseq m) = peakSubseq m := by
  have h19 : ¬ peakSubseq m < 2 ^ 19 := by
    have hp : 2 ^ 19 ≤ peakSubseq m := by
      simpa [peakSubseq_def] using strictMono_peakSubseq.monotone (Nat.zero_le m)
    omega
  have htr : peakSubseq m ≤ troughSubseq m := (peakSubseq_lt_troughSubseq m).le
  rw [oscIndexClamp_def]
  simp only [h19, oscScale_peakSubseq, htr, ↓reduceIte]

/-- `oscIndexClamp (troughSubseq m) = peakSubseq m` for every `m : ℕ`. -/
@[simp]
theorem oscIndexClamp_troughSubseq (m : ℕ) : oscIndexClamp (troughSubseq m) = peakSubseq m := by
  have h19 : ¬ troughSubseq m < 2 ^ 19 := by
    have hp : 2 ^ 19 ≤ peakSubseq m := by
      simpa [peakSubseq_def] using strictMono_peakSubseq.monotone (Nat.zero_le m)
    have ht := peakSubseq_lt_troughSubseq m
    omega
  rw [oscIndexClamp_def]
  simp only [h19, oscScale_troughSubseq, le_rfl, ↓reduceIte]

/-- `oscIndexClamp` is monotone on `ℕ`. -/
theorem monotone_oscIndexClamp : Monotone oscIndexClamp := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hk19 : k + 1 < 2 ^ 19
  · have hk' : k < 2 ^ 19 := by omega
    rw [oscIndexClamp_def, oscIndexClamp_def]; simp only [hk', hk19, ↓reduceIte]; exact le_rfl
  · by_cases hk_lt : k < 2 ^ 19
    · rw [oscIndexClamp_def]; simp only [hk_lt, ↓reduceIte]; exact Nat.zero_le _
    · have hk_ge : 2 ^ 19 ≤ k := not_lt.mp hk_lt
      have hbounds := peakSubseq_le_and_lt_peakSubseq_succ hk_ge
      rcases (by omega : k + 1 < peakSubseq (oscScale k + 1) ∨
          k + 1 = peakSubseq (oscScale k + 1)) with hk1_lt | hk1_eq
      · have hscale1 : oscScale (k + 1) = oscScale k :=
          oscScale_eq_of_mem (hbounds.1.trans (Nat.le_succ k)) hk1_lt
        rw [oscIndexClamp_def, oscIndexClamp_def]
        simp only [hk_lt, hk19, hscale1, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · exact (peakSubseq_lt_troughSubseq (oscScale k)).le.trans (by omega)
        · omega
        · omega
      · rw [hk1_eq, oscIndexClamp_peakSubseq]
        exact (oscIndexClamp_le k).trans (hk1_eq ▸ Nat.le_succ k)

/-- Monotone two-scale real envelope `irregularEnv (oscIndexClamp k)` for
`oscillatingThreeAPFreeSeq`. -/
noncomputable def oscEnv (k : ℕ) : ℝ := irregularEnv (oscIndexClamp k)

/-- Definitional unfolding of `oscEnv`. -/
theorem oscEnv_def (k : ℕ) : oscEnv k = irregularEnv (oscIndexClamp k) := by rfl

/-- `oscEnv k` is everywhere nonnegative. -/
theorem oscEnv_nonneg (k : ℕ) : 0 ≤ oscEnv k :=
  oscEnv_def k ▸ irregularEnv_nonneg (oscIndexClamp k)

/-- `oscEnv` is monotone on `ℕ`. -/
theorem monotone_oscEnv : Monotone oscEnv :=
  fun _ _ h ↦ monotone_irregularEnv (monotone_oscIndexClamp h)

/-- `oscEnv k ≤ irregularEnv k` for every `k : ℕ`. -/
theorem oscEnv_le_irregularEnv (k : ℕ) : oscEnv k ≤ irregularEnv k :=
  monotone_irregularEnv (oscIndexClamp_le k)

/-- Strictly increasing index map `k ↦ k + ⌊oscEnv k⌋₊` generating
`oscillatingThreeAPFreeSeq`. -/
noncomputable def oscIdx (k : ℕ) : ℕ := k + ⌊oscEnv k⌋₊

/-- Definitional unfolding of `oscIdx`. -/
theorem oscIdx_def (k : ℕ) : oscIdx k = k + ⌊oscEnv k⌋₊ := by rfl

/-- `oscIdx 0 = 0`. -/
@[simp]
theorem oscIdx_zero : oscIdx 0 = 0 := by
  have h019 : (0 : ℕ) < 2 ^ 19 := by decide
  have h03 : (0 : ℕ) < 3 := by decide
  rw [oscIdx_def, oscEnv_def, oscIndexClamp_def]
  simp only [h019, ↓reduceIte]
  rw [irregularEnv_def]
  simp only [h03, ↓reduceIte]
  simp

/-- `oscIdx` is strictly increasing. -/
theorem strictMono_oscIdx : StrictMono oscIdx := by
  intro i j hij
  rw [oscIdx_def, oscIdx_def]
  have hfloor : ⌊oscEnv i⌋₊ ≤ ⌊oscEnv j⌋₊ := Nat.floor_mono (monotone_oscEnv hij.le)
  omega

/-- `oscIdx k ≤ irregularIdx k` for every `k : ℕ`. -/
theorem oscIdx_le_irregularIdx (k : ℕ) : oscIdx k ≤ irregularIdx k := by
  rw [oscIdx_def, irregularIdx_def]
  exact Nat.add_le_add_left (Nat.floor_mono (oscEnv_le_irregularEnv k)) k

/-- Explicit strictly increasing `ThreeAPFree` sequence starting at `0` with exponentially spaced
peaks (`Θ(k ^ 2 / log k)`) and troughs (`Θ(k ^ (19 / 10) / log k)`), realizing exact
critical lower exponent gap `1 / 10`. -/
noncomputable def oscillatingThreeAPFreeSeq (k : ℕ) : ℕ :=
  StanleySequence.binaryToTernary (oscIdx k)

/-- Definitional unfolding of `oscillatingThreeAPFreeSeq`. -/
theorem oscillatingThreeAPFreeSeq_def (k : ℕ) :
    oscillatingThreeAPFreeSeq k = StanleySequence.binaryToTernary (oscIdx k) := by rfl

/-- `oscillatingThreeAPFreeSeq 0 = 0`. -/
@[simp]
theorem oscillatingThreeAPFreeSeq_zero : oscillatingThreeAPFreeSeq 0 = 0 := by
  rw [oscillatingThreeAPFreeSeq_def, oscIdx_zero, StanleySequence.binaryToTernary_zero]

/-- `oscillatingThreeAPFreeSeq` is strictly increasing. -/
theorem strictMono_oscillatingThreeAPFreeSeq : StrictMono oscillatingThreeAPFreeSeq := by
  intro i j hij
  rw [oscillatingThreeAPFreeSeq_def, oscillatingThreeAPFreeSeq_def]
  exact StanleySequence.strictMono_binaryToTernary (strictMono_oscIdx hij)

/-- Every term `oscillatingThreeAPFreeSeq k` with `1 ≤ k` is strictly positive. -/
theorem oscillatingThreeAPFreeSeq_pos {k : ℕ} (hk : 1 ≤ k) : 0 < oscillatingThreeAPFreeSeq k :=
  oscillatingThreeAPFreeSeq_zero ▸ strictMono_oscillatingThreeAPFreeSeq hk

/-- The range of `oscillatingThreeAPFreeSeq` is unconditionally `ThreeAPFree`. -/
theorem threeAPFree_range_oscillatingThreeAPFreeSeq :
    ThreeAPFree (Set.range oscillatingThreeAPFreeSeq) := by
  refine StanleySequence.threeAPFree_range_binaryToTernary.mono ?_
  rintro x ⟨k, rfl⟩
  exact ⟨oscIdx k, (oscillatingThreeAPFreeSeq_def k).symm⟩

/-- Pointwise dominance `oscillatingThreeAPFreeSeq k ≤ threeAPFreeIrregularSeq k`. -/
theorem oscillatingThreeAPFreeSeq_le_threeAPFreeIrregularSeq (k : ℕ) :
    oscillatingThreeAPFreeSeq k ≤ threeAPFreeIrregularSeq k := by
  rw [oscillatingThreeAPFreeSeq_def, threeAPFreeIrregularSeq_def]
  exact StanleySequence.strictMono_binaryToTernary.monotone (oscIdx_le_irregularIdx k)

/-- Global irregular upper bound `oscillatingThreeAPFreeSeq k = O(k ^ 2 / log k)`. -/
theorem isBigO_oscillatingThreeAPFreeSeq_sq_div_log :
    (fun k : ℕ ↦ (oscillatingThreeAPFreeSeq k : ℝ)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ 2 / Real.log (k : ℝ)) := by
  refine IsBigO.trans (IsBigO.of_bound 1 ?_)
    (StanleySequence.isIrregularGrowth_iff.mp isIrregularGrowth_threeAPFreeIrregularSeq).1
  filter_upwards with k
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
  exact_mod_cast oscillatingThreeAPFreeSeq_le_threeAPFreeIrregularSeq k

/-! #### Peak Behavior Along `peakSubseq` -/

/-- Along `peakSubseq`, `oscillatingThreeAPFreeSeq` agrees identically with
`threeAPFreeIrregularSeq`. -/
theorem oscillatingThreeAPFreeSeq_peakSubseq (m : ℕ) :
    oscillatingThreeAPFreeSeq (peakSubseq m) = threeAPFreeIrregularSeq (peakSubseq m) := by
  rw [oscillatingThreeAPFreeSeq_def, threeAPFreeIrregularSeq_def, oscIdx_def, irregularIdx_def,
    oscEnv_def, oscIndexClamp_peakSubseq]

/-- Peak asymptotic order:
`oscillatingThreeAPFreeSeq (peakSubseq m) = Θ((peakSubseq m) ^ 2 / log (peakSubseq m))`. -/
theorem isTheta_oscillatingThreeAPFreeSeq_peakSubseq :
    (fun m : ℕ ↦ (oscillatingThreeAPFreeSeq (peakSubseq m) : ℝ)) =Θ[atTop]
      (fun m : ℕ ↦ (peakSubseq m : ℝ) ^ 2 / Real.log (peakSubseq m : ℝ)) := by
  have hcomp : (fun m : ℕ ↦ (threeAPFreeIrregularSeq (peakSubseq m) : ℝ)) =Θ[atTop]
      (fun m : ℕ ↦ (peakSubseq m : ℝ) ^ 2 / Real.log (peakSubseq m : ℝ)) :=
    (StanleySequence.isIrregularGrowth_iff.mp
      isIrregularGrowth_threeAPFreeIrregularSeq).comp_tendsto
        strictMono_peakSubseq.tendsto_atTop
  refine ⟨hcomp.1.congr' (Eventually.of_forall fun m ↦ ?_) EventuallyEq.rfl,
    hcomp.2.congr' EventuallyEq.rfl (Eventually.of_forall fun m ↦ ?_)⟩ <;>
    exact congrArg ((↑) : ℕ → ℝ) (oscillatingThreeAPFreeSeq_peakSubseq _).symm

/-- Normalized peak `logRatio` expansion with `(A, B) = (2, -1)`. -/
theorem isBigO_logRatio_oscillatingThreeAPFreeSeq_peakSubseq :
    (fun m : ℕ ↦
        logRatio oscillatingThreeAPFreeSeq (peakSubseq m) -
          (2 + (-1 : ℝ) *
            (Real.log (Real.log (peakSubseq m : ℝ)) / Real.log (peakSubseq m : ℝ))))
      =O[atTop] (fun m : ℕ ↦ 1 / Real.log (peakSubseq m : ℝ)) :=
  isBigO_logRatio_rpow_div_log_sub_along strictMono_peakSubseq.tendsto_atTop
    (by simpa [Real.rpow_two] using isTheta_oscillatingThreeAPFreeSeq_peakSubseq)

/-- Jointly inhabits `eq_two_and_eq_neg_one_of_subseq_logRatio` on `oscillatingThreeAPFreeSeq`
along `peakSubseq`, certifying `(A, B) = (2, -1)`. -/
theorem eq_two_and_eq_neg_one_oscillatingThreeAPFreeSeq_peakSubseq {A B : ℝ}
    (hfit : (fun m : ℕ ↦
        logRatio oscillatingThreeAPFreeSeq (peakSubseq m) -
          (A + B * (Real.log (Real.log (peakSubseq m : ℝ)) / Real.log (peakSubseq m : ℝ))))
      =O[atTop] (fun m : ℕ ↦ 1 / Real.log (peakSubseq m : ℝ))) :
    A = 2 ∧ B = -1 :=
  eq_two_and_eq_neg_one_of_subseq_logRatio strictMono_peakSubseq
    isTheta_oscillatingThreeAPFreeSeq_peakSubseq hfit

/-- Along `peakSubseq`, `logRatio oscillatingThreeAPFreeSeq (peakSubseq m) → 2`. -/
theorem tendsto_logRatio_oscillatingThreeAPFreeSeq_peakSubseq :
    Tendsto (fun m : ℕ ↦ logRatio oscillatingThreeAPFreeSeq (peakSubseq m)) atTop (nhds 2) :=
  tendsto_logRatio_of_isTheta_rpow_div_log_along strictMono_peakSubseq.tendsto_atTop
    (by simpa [Real.rpow_two] using isTheta_oscillatingThreeAPFreeSeq_peakSubseq)

/-! #### Trough Behavior Along `troughSubseq` (`η = 1 / 10`, exponent `19 / 10`) -/

private lemma nineteen_mul_le_seventyEight_pow (n : ℕ) : 19 * n ≤ 78 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hpow : 1 ≤ 78 ^ n := Nat.one_le_pow n 78 (by decide)
    calc 19 * (n + 1)
        = 19 * n + 19 := by ring
      _ ≤ 78 ^ n + 77 * 78 ^ n := by nlinarith
      _ = 78 ^ (n + 1) := by ring

/-- At every scale `m : ℕ`, `troughSubseq m ≤ irregularEnv (peakSubseq m)` because
`3 ^ 20 * 78 ≤ 2 ^ 38`. -/
theorem troughSubseq_le_irregularEnv_peakSubseq (m : ℕ) :
    (troughSubseq m : ℝ) ≤ irregularEnv (peakSubseq m) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp3 := three_le_peakSubseq m
  have hlogp_pos := log_pos_of_three_le hp3
  have hpow_nat : (3 ^ 20) ^ (4 ^ m) * (19 * 4 ^ m) ≤ (2 ^ 38) ^ (4 ^ m) := by
    have h1 := nineteen_mul_le_seventyEight_pow (4 ^ m)
    have h2 : 3 ^ 20 * 78 ≤ 2 ^ 38 := by norm_num
    calc (3 ^ 20) ^ (4 ^ m) * (19 * 4 ^ m)
        ≤ (3 ^ 20) ^ (4 ^ m) * 78 ^ (4 ^ m) := Nat.mul_le_mul_left _ h1
      _ = (3 ^ 20 * 78) ^ (4 ^ m) := (Nat.mul_pow (3 ^ 20) 78 (4 ^ m)).symm
      _ ≤ (2 ^ 38) ^ (4 ^ m) := Nat.pow_le_pow_left h2 (4 ^ m)
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogp_eq : Real.log (peakSubseq m : ℝ) = ((19 * 4 ^ m : ℕ) : ℝ) * Real.log 2 := by
    rw [peakSubseq_def, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hrhs_eq : ((2 ^ 38 : ℕ) : ℝ) ^ (4 ^ m) = (peakSubseq m : ℝ) ^ 2 := by
    rw [peakSubseq_def, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul]
    congr 1; ring
  have hlhs_eq : (troughSubseq m : ℝ) ^ (Real.log 3 / Real.log 2) =
      ((3 ^ 20 : ℕ) : ℝ) ^ (4 ^ m) := by
    rw [troughSubseq_def, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ),
      ← Real.rpow_mul (by norm_num)]
    have hexp : ((20 * 4 ^ m : ℕ) : ℝ) * (Real.log 3 / Real.log 2) =
        (Real.log 3 / Real.log 2) * ((20 * 4 ^ m : ℕ) : ℝ) := by ring
    rw [hexp, Real.rpow_mul (by norm_num), two_rpow_log_three_div_log_two,
      Real.rpow_natCast, pow_mul]
    congr 1; norm_num
  have hmul_real :
      (troughSubseq m : ℝ) ^ (Real.log 3 / Real.log 2) * Real.log (peakSubseq m : ℝ) ≤
        (peakSubseq m : ℝ) ^ 2 := by
    rw [hlhs_eq, ← hrhs_eq, hlogp_eq]
    have hstep1 : ((19 * 4 ^ m : ℕ) : ℝ) * Real.log 2 ≤ ((19 * 4 ^ m : ℕ) : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2_le
    calc ((3 ^ 20 : ℕ) : ℝ) ^ (4 ^ m) * (((19 * 4 ^ m : ℕ) : ℝ) * Real.log 2)
        ≤ ((3 ^ 20 : ℕ) : ℝ) ^ (4 ^ m) * ((19 * 4 ^ m : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ ≤ ((2 ^ 38 : ℕ) : ℝ) ^ (4 ^ m) := by exact_mod_cast hpow_nat
  have hdiv : (troughSubseq m : ℝ) ^ (Real.log 3 / Real.log 2) ≤
      (peakSubseq m : ℝ) ^ 2 / Real.log (peakSubseq m : ℝ) :=
    (le_div_iff₀ hlogp_pos).mpr hmul_real
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv log_two_div_log_three_pos.le
  rw [← Real.rpow_mul (Nat.cast_nonneg _)] at hrpow
  have hone : (Real.log 3 / Real.log 2) * (Real.log 2 / Real.log 3) = 1 := by
    field_simp [hlog2_pos.ne', hlog3_pos.ne']
  rw [hone, Real.rpow_one] at hrpow
  have hnp : ¬ peakSubseq m < 3 := by omega
  rw [irregularEnv_def]; simp only [hnp, ↓reduceIte]; exact hrpow

/-- Exact scaling identity connecting `(peakSubseq m) ^ 2 / log (peakSubseq m)` to
`(troughSubseq m) ^ (19 / 10) / log (troughSubseq m)`. -/
theorem peakSubseq_sq_div_log_eq_troughSubseq (m : ℕ) :
    (peakSubseq m : ℝ) ^ 2 / Real.log (peakSubseq m : ℝ) =
      (20 / 19 : ℝ) * ((troughSubseq m : ℝ) ^ (19 / 10 : ℝ) / Real.log (troughSubseq m : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4pos : (0 : ℝ) < (4 ^ m : ℝ) := by positivity
  have hnum : (peakSubseq m : ℝ) ^ 2 = (troughSubseq m : ℝ) ^ (19 / 10 : ℝ) := by
    rw [peakSubseq_def, troughSubseq_def, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (2 : ℝ),
      ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have hlogp : Real.log (peakSubseq m : ℝ) = (19 : ℝ) * (4 ^ m : ℝ) * Real.log 2 := by
    rw [peakSubseq_def, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; push_cast; ring
  have hlogt : Real.log (troughSubseq m : ℝ) = (20 : ℝ) * (4 ^ m : ℝ) * Real.log 2 := by
    rw [troughSubseq_def, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; push_cast; ring
  rw [hnum, hlogp, hlogt]
  field_simp [hlog2_pos.ne', h4pos.ne']

/-- Explicit two-sided trough bounds for every `m : ℕ`:
`oscillatingThreeAPFreeSeq (troughSubseq m)` lies between `20 / 57` and `180 / 19` times
`(troughSubseq m) ^ (19 / 10) / log (troughSubseq m)`. -/
theorem oscillatingThreeAPFreeSeq_troughSubseq_bounds (m : ℕ) :
    (20 / 57 : ℝ) *
        ((troughSubseq m : ℝ) ^ (19 / 10 : ℝ) / Real.log (troughSubseq m : ℝ)) ≤
        (oscillatingThreeAPFreeSeq (troughSubseq m) : ℝ) ∧
      (oscillatingThreeAPFreeSeq (troughSubseq m) : ℝ) ≤
        (180 / 19 : ℝ) *
          ((troughSubseq m : ℝ) ^ (19 / 10 : ℝ) / Real.log (troughSubseq m : ℝ)) := by
  have hp3 := three_le_peakSubseq m
  have htr_ge : 1 ≤ troughSubseq m := by have := peakSubseq_lt_troughSubseq m; omega
  have hidx_pos : 1 ≤ oscIdx (troughSubseq m) := by rw [oscIdx_def]; omega
  have hbt := StanleySequence.binaryToTernary_bounds hidx_pos
  rw [← oscillatingThreeAPFreeSeq_def] at hbt
  have hclamp : oscEnv (troughSubseq m) = irregularEnv (peakSubseq m) := by
    rw [oscEnv_def, oscIndexClamp_troughSubseq]
  have hidx_lo : irregularEnv (peakSubseq m) ≤ (oscIdx (troughSubseq m) : ℝ) := by
    have ht_real : (1 : ℝ) ≤ (troughSubseq m : ℝ) := by exact_mod_cast htr_ge
    have hlt := Nat.lt_floor_add_one (irregularEnv (peakSubseq m))
    rw [oscIdx_def, hclamp, Nat.cast_add]; linarith
  have hidx_hi : (oscIdx (troughSubseq m) : ℝ) ≤ 2 * irregularEnv (peakSubseq m) := by
    rw [oscIdx_def, hclamp, Nat.cast_add]
    linarith [troughSubseq_le_irregularEnv_peakSubseq m,
      Nat.floor_le (irregularEnv_nonneg (peakSubseq m))]
  have hrpow_lo : (peakSubseq m : ℝ) ^ 2 / Real.log (peakSubseq m : ℝ) ≤
      (oscIdx (troughSubseq m) : ℝ) ^ (Real.log 3 / Real.log 2) := by
    rw [← irregularEnv_rpow_log_three_div_log_two hp3]
    exact Real.rpow_le_rpow (irregularEnv_nonneg _) hidx_lo log_three_div_log_two_pos.le
  have hrpow_hi : (oscIdx (troughSubseq m) : ℝ) ^ (Real.log 3 / Real.log 2) ≤
      3 * ((peakSubseq m : ℝ) ^ 2 / Real.log (peakSubseq m : ℝ)) := by
    calc (oscIdx (troughSubseq m) : ℝ) ^ (Real.log 3 / Real.log 2)
        ≤ (2 * irregularEnv (peakSubseq m)) ^ (Real.log 3 / Real.log 2) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hidx_hi log_three_div_log_two_pos.le
      _ = (2 : ℝ) ^ (Real.log 3 / Real.log 2) *
            (irregularEnv (peakSubseq m)) ^ (Real.log 3 / Real.log 2) :=
          Real.mul_rpow (by norm_num) (irregularEnv_nonneg _)
      _ = 3 * ((peakSubseq m : ℝ) ^ 2 / Real.log (peakSubseq m : ℝ)) := by
          rw [two_rpow_log_three_div_log_two, irregularEnv_rpow_log_three_div_log_two hp3]
  have hid := peakSubseq_sq_div_log_eq_troughSubseq m
  refine ⟨?_, ?_⟩ <;> linarith [hbt.1, hbt.2]

/-- Trough asymptotic order: `oscillatingThreeAPFreeSeq (troughSubseq m)` grows as
`Θ((troughSubseq m) ^ (19 / 10) / log (troughSubseq m))`. -/
theorem isTheta_oscillatingThreeAPFreeSeq_troughSubseq :
    (fun m : ℕ ↦ (oscillatingThreeAPFreeSeq (troughSubseq m) : ℝ)) =Θ[atTop]
      (fun m : ℕ ↦ (troughSubseq m : ℝ) ^ (19 / 10 : ℝ) / Real.log (troughSubseq m : ℝ)) := by
  refine ⟨IsBigO.of_bound (180 / 19 : ℝ) ?_, IsBigO.of_bound (57 / 20 : ℝ) ?_⟩
  · filter_upwards with m
    have hlog_pos :=
      log_pos_of_three_le ((three_le_peakSubseq m).trans (peakSubseq_lt_troughSubseq m).le)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact (oscillatingThreeAPFreeSeq_troughSubseq_bounds m).2
  · filter_upwards with m
    have hlog_pos :=
      log_pos_of_three_le ((three_le_peakSubseq m).trans (peakSubseq_lt_troughSubseq m).le)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith [(oscillatingThreeAPFreeSeq_troughSubseq_bounds m).1]

/-- Normalized trough `logRatio` expansion with `A = 19 / 10 < 2` and `B = -1`. -/
theorem isBigO_logRatio_oscillatingThreeAPFreeSeq_troughSubseq :
    (fun m : ℕ ↦
        logRatio oscillatingThreeAPFreeSeq (troughSubseq m) -
          ((19 / 10 : ℝ) +
            (-1 : ℝ) *
              (Real.log (Real.log (troughSubseq m : ℝ)) / Real.log (troughSubseq m : ℝ))))
      =O[atTop] (fun m : ℕ ↦ 1 / Real.log (troughSubseq m : ℝ)) :=
  isBigO_logRatio_rpow_div_log_sub_along strictMono_troughSubseq.tendsto_atTop
    isTheta_oscillatingThreeAPFreeSeq_troughSubseq

/-- Along `troughSubseq`, `logRatio oscillatingThreeAPFreeSeq (troughSubseq m) → 19 / 10`. -/
theorem tendsto_logRatio_oscillatingThreeAPFreeSeq_troughSubseq :
    Tendsto (fun m : ℕ ↦ logRatio oscillatingThreeAPFreeSeq (troughSubseq m)) atTop
      (nhds (19 / 10 : ℝ)) :=
  tendsto_logRatio_of_isTheta_rpow_div_log_along strictMono_troughSubseq.tendsto_atTop
    isTheta_oscillatingThreeAPFreeSeq_troughSubseq

/-- Jointly inhabits `not_isIrregularGrowth_of_subseq_logRatio` and
`two_sub_le_criticalLowerGap_of_subseq_logRatio` on `oscillatingThreeAPFreeSeq` along
`troughSubseq`. -/
theorem not_isIrregularGrowth_and_one_tenth_le_criticalLowerGap_oscillatingThreeAPFreeSeq :
    ¬ StanleySequence.IsIrregularGrowth oscillatingThreeAPFreeSeq ∧
      (1 / 10 : ℝ) ≤ StanleySequence.criticalLowerGap oscillatingThreeAPFreeSeq := by
  have ha_all : ∀ᶠ k in atTop, 0 < oscillatingThreeAPFreeSeq k := by
    filter_upwards [eventually_ge_atTop 1] with k hk using oscillatingThreeAPFreeSeq_pos hk
  refine ⟨not_isIrregularGrowth_of_subseq_logRatio strictMono_troughSubseq
      isBigO_logRatio_oscillatingThreeAPFreeSeq_troughSubseq (Or.inl (by norm_num)), ?_⟩
  have hle := two_sub_le_criticalLowerGap_of_subseq_logRatio strictMono_troughSubseq ha_all
    isBigO_logRatio_oscillatingThreeAPFreeSeq_troughSubseq
  linarith

/-- Linear trough drift of direct deviation:
`directDeviation oscillatingThreeAPFreeSeq (troughSubseq m) ≤ -(1 / 10) * log (troughSubseq m) + c₂`
along `troughSubseq`. -/
theorem directDeviation_oscillatingThreeAPFreeSeq_troughSubseq_le :
    ∃ c₂ : ℝ, ∀ᶠ m in atTop,
      directDeviation oscillatingThreeAPFreeSeq (troughSubseq m) ≤
        -(1 / 10 : ℝ) * Real.log (troughSubseq m : ℝ) + c₂ := by
  refine ⟨Real.log (180 / 19 : ℝ), Eventually.of_forall fun m ↦ ?_⟩
  have ht3 : 3 ≤ troughSubseq m := (three_le_peakSubseq m).trans (peakSubseq_lt_troughSubseq m).le
  have ht_pos : (0 : ℝ) < (troughSubseq m : ℝ) := by exact_mod_cast (by omega : 0 < troughSubseq m)
  have hlog_pos := log_pos_of_three_le ht3
  have ha_pos : 0 < (oscillatingThreeAPFreeSeq (troughSubseq m) : ℝ) := by
    exact_mod_cast oscillatingThreeAPFreeSeq_pos (by omega)
  have hup := (oscillatingThreeAPFreeSeq_troughSubseq_bounds m).2
  have hlog := Real.log_le_log ha_pos hup
  rw [Real.log_mul (by norm_num) (by positivity),
    Real.log_div (Real.rpow_pos_of_pos ht_pos _).ne' hlog_pos.ne',
    Real.log_rpow ht_pos] at hlog
  rw [directDeviation_def]
  linarith

/-- Because `logRatio oscillatingThreeAPFreeSeq` converges to `2` along `peakSubseq` and to
`19 / 10` along `troughSubseq`, `logRatio oscillatingThreeAPFreeSeq` has no limit at `atTop`. -/
theorem not_tendsto_logRatio_oscillatingThreeAPFreeSeq :
    ¬ ∃ L : ℝ, Tendsto (logRatio oscillatingThreeAPFreeSeq) atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have h1 := tendsto_nhds_unique (hL.comp strictMono_peakSubseq.tendsto_atTop)
    tendsto_logRatio_oscillatingThreeAPFreeSeq_peakSubseq
  have h2 := tendsto_nhds_unique (hL.comp strictMono_troughSubseq.tendsto_atTop)
    tendsto_logRatio_oscillatingThreeAPFreeSeq_troughSubseq
  norm_num [h1] at h2

/-! #### Global Two-Sided Envelope and Exact Growth Regime (`criticalLowerGap = 1 / 10`) -/

/-- Global polynomial-over-log lower bound for all `2 ^ 19 ≤ k`:
`(1 / 3) * (k ^ (19 / 10) / log k) ≤ oscillatingThreeAPFreeSeq k`. -/
theorem oscillatingThreeAPFreeSeq_lower_bound {k : ℕ} (hk : 2 ^ 19 ≤ k) :
    (1 / 3 : ℝ) * ((k : ℝ) ^ (19 / 10 : ℝ) / Real.log (k : ℝ)) ≤
      (oscillatingThreeAPFreeSeq k : ℝ) := by
  have hk1 : 1 ≤ oscIdx k := by rw [oscIdx_def]; omega
  have hbt := (StanleySequence.binaryToTernary_bounds hk1).1
  rw [← oscillatingThreeAPFreeSeq_def] at hbt
  have hbounds := peakSubseq_le_and_lt_peakSubseq_succ hk
  have hk3 : 3 ≤ k := (three_le_peakSubseq (oscScale k)).trans hbounds.1
  have hk_real1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hlogk_pos := log_pos_of_three_le hk3
  have hnk19 : ¬ k < 2 ^ 19 := not_lt.mpr hk
  have hmain : (k : ℝ) ^ (19 / 10 : ℝ) / Real.log (k : ℝ) ≤
      (oscIdx k : ℝ) ^ (Real.log 3 / Real.log 2) := by
    by_cases htr : k ≤ troughSubseq (oscScale k)
    · have hp3 := three_le_peakSubseq (oscScale k)
      have hlogp_pos := log_pos_of_three_le hp3
      have hclamp : oscEnv k = irregularEnv (peakSubseq (oscScale k)) := by
        rw [oscEnv_def, oscIndexClamp_def]; simp only [hnk19, htr, ↓reduceIte]
      have hidx_lo : irregularEnv (peakSubseq (oscScale k)) ≤ (oscIdx k : ℝ) := by
        have hlt := Nat.lt_floor_add_one (irregularEnv (peakSubseq (oscScale k)))
        rw [oscIdx_def, hclamp, Nat.cast_add]; linarith
      have hrpow : (peakSubseq (oscScale k) : ℝ) ^ 2 / Real.log (peakSubseq (oscScale k) : ℝ) ≤
          (oscIdx k : ℝ) ^ (Real.log 3 / Real.log 2) := by
        rw [← irregularEnv_rpow_log_three_div_log_two hp3]
        exact Real.rpow_le_rpow (irregularEnv_nonneg _) hidx_lo log_three_div_log_two_pos.le
      have hnum : (k : ℝ) ^ (19 / 10 : ℝ) ≤ (peakSubseq (oscScale k) : ℝ) ^ 2 := by
        calc (k : ℝ) ^ (19 / 10 : ℝ)
            ≤ (troughSubseq (oscScale k) : ℝ) ^ (19 / 10 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast htr) (by norm_num)
          _ = (peakSubseq (oscScale k) : ℝ) ^ 2 := by
              rw [peakSubseq_def, troughSubseq_def, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
                ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (2 : ℝ),
                ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul (by norm_num)]
              congr 1; push_cast; ring
      have hlog_le : Real.log (peakSubseq (oscScale k) : ℝ) ≤ Real.log (k : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hbounds.1)
      have hdiv : (k : ℝ) ^ (19 / 10 : ℝ) / Real.log (k : ℝ) ≤
          (peakSubseq (oscScale k) : ℝ) ^ 2 / Real.log (peakSubseq (oscScale k) : ℝ) :=
        div_le_div₀ (by positivity) hnum hlogp_pos hlog_le
      exact hdiv.trans hrpow
    · have hclamp : oscEnv k = irregularEnv k := by
        rw [oscEnv_def, oscIndexClamp_def]; simp only [hnk19, htr, ↓reduceIte]
      have hidx_lo : irregularEnv k ≤ (oscIdx k : ℝ) := by
        have hlt := Nat.lt_floor_add_one (irregularEnv k)
        rw [oscIdx_def, hclamp, Nat.cast_add]; linarith
      have hrpow : (k : ℝ) ^ 2 / Real.log (k : ℝ) ≤
          (oscIdx k : ℝ) ^ (Real.log 3 / Real.log 2) := by
        rw [← irregularEnv_rpow_log_three_div_log_two hk3]
        exact Real.rpow_le_rpow (irregularEnv_nonneg _) hidx_lo log_three_div_log_two_pos.le
      have hnum : (k : ℝ) ^ (19 / 10 : ℝ) ≤ (k : ℝ) ^ 2 := by
        rw [← Real.rpow_two (k : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hk_real1 (by norm_num)
      exact (div_le_div_of_nonneg_right hnum hlogk_pos.le).trans hrpow
  nlinarith

/-- Global two-sided direct-deviation bounds for `oscillatingThreeAPFreeSeq` at slope `η = 1 / 10`,
jointly inhabiting the hypotheses of `criticalLowerGap_eq_of_two_sided_directDeviation`. -/
theorem two_sided_directDeviation_oscillatingThreeAPFreeSeq :
    ∃ M c₁ c₂ : ℝ,
      (∀ᶠ (k : ℕ) in atTop, directDeviation oscillatingThreeAPFreeSeq k ≤ M) ∧
      (∀ᶠ (k : ℕ) in atTop,
        -(1 / 10 : ℝ) * Real.log (k : ℝ) + c₁ ≤ directDeviation oscillatingThreeAPFreeSeq k) ∧
      (∀ᶠ (m : ℕ) in atTop,
        directDeviation oscillatingThreeAPFreeSeq (troughSubseq m) ≤
          -(1 / 10 : ℝ) * Real.log (troughSubseq m : ℝ) + c₂) := by
  have ha_pos : ∀ᶠ (k : ℕ) in atTop, 0 < oscillatingThreeAPFreeSeq k := by
    filter_upwards [eventually_ge_atTop 1] with k hk using oscillatingThreeAPFreeSeq_pos hk
  obtain ⟨M, hup⟩ := (isBigO_sq_div_log_iff_eventually_directDeviation_le ha_pos).mp
    isBigO_oscillatingThreeAPFreeSeq_sq_div_log
  obtain ⟨c₂, htrough⟩ := directDeviation_oscillatingThreeAPFreeSeq_troughSubseq_le
  refine ⟨M, Real.log (1 / 3 : ℝ), c₂, hup, ?_, htrough⟩
  filter_upwards [eventually_ge_atTop (2 ^ 19)] with k hk
  have hk3 : 3 ≤ k := le_trans (by decide) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog_pos := log_pos_of_three_le hk3
  have ha_k_pos : 0 < (oscillatingThreeAPFreeSeq k : ℝ) := by
    exact_mod_cast oscillatingThreeAPFreeSeq_pos (by omega)
  have hlo := oscillatingThreeAPFreeSeq_lower_bound hk
  have hlog := Real.log_le_log (by positivity) hlo
  rw [Real.log_mul (by norm_num) (by positivity),
    Real.log_div (Real.rpow_pos_of_pos hk_pos _).ne' hlog_pos.ne',
    Real.log_rpow hk_pos] at hlog
  rw [directDeviation_def]
  linarith

/-- **Joint intended-domain non-vacuity of the two-sided direct-deviation regime**:
`oscillatingThreeAPFreeSeq` is a strictly increasing `ThreeAPFree` sequence starting at `0` that
simultaneously satisfies `O(k ^ 2 / log k)`, fails both `IsIrregularGrowth` and `IsRegularGrowth`,
has nonempty `lowerExponentGapSet`, and achieves exact `criticalLowerGap = 1 / 10`. -/
theorem growth_regime_oscillatingThreeAPFreeSeq :
    oscillatingThreeAPFreeSeq 0 = 0 ∧
      StrictMono oscillatingThreeAPFreeSeq ∧
      ThreeAPFree (Set.range oscillatingThreeAPFreeSeq) ∧
      ((fun k : ℕ ↦ (oscillatingThreeAPFreeSeq k : ℝ)) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ 2 / Real.log (k : ℝ))) ∧
      ¬ StanleySequence.IsIrregularGrowth oscillatingThreeAPFreeSeq ∧
      ¬ StanleySequence.IsRegularGrowth oscillatingThreeAPFreeSeq ∧
      (StanleySequence.lowerExponentGapSet oscillatingThreeAPFreeSeq).Nonempty ∧
      StanleySequence.criticalLowerGap oscillatingThreeAPFreeSeq = 1 / 10 := by
  obtain ⟨M, c₁, c₂, hup, hlo, htrough⟩ := two_sided_directDeviation_oscillatingThreeAPFreeSeq
  have ha_pos : ∀ᶠ (k : ℕ) in atTop, 0 < oscillatingThreeAPFreeSeq k := by
    filter_upwards [eventually_ge_atTop 1] with k hk using oscillatingThreeAPFreeSeq_pos hk
  obtain ⟨hO, hnot_irr, hne, hgap⟩ :=
    criticalLowerGap_eq_of_two_sided_directDeviation strictMono_troughSubseq
      (by norm_num : (0 : ℝ) < 1 / 10) ha_pos hup hlo htrough
  have hnot_reg : ¬ StanleySequence.IsRegularGrowth oscillatingThreeAPFreeSeq := by
    intro hreg
    have hgap_reg := StanleySequence.criticalLowerGap_eq_of_isRegularGrowth hreg
    linarith [one_tenth_lt_two_sub_log_three_div_log_two]
  exact ⟨oscillatingThreeAPFreeSeq_zero, strictMono_oscillatingThreeAPFreeSeq,
    threeAPFree_range_oscillatingThreeAPFreeSeq, hO, hnot_irr, hnot_reg, hne, hgap⟩

end OscillatingWitness

end Papers.arxiv_2512_11983
