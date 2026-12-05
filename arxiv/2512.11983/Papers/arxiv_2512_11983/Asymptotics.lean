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

public import PaperLib.Combinatorics.Additive.ThreeAP.StanleySequence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Diagnostics, Regression Models, and Direct-Deviation Criteria for Stanley Sequences

This module formalizes under standard Lean axioms the analytic diagnostics, least-squares
regression models, asymptotic coefficient characterizations, and direct-deviation envelope criteria
used by Nat Sothanaphan (`arXiv:2512.11983v1`) to analyze greedy `3`-AP-free Stanley sequences:

1. **Windowed local exponents** (`windowedExponent`, `windowedExponentReal`): exact recovery of `α`
   on pure power laws `x ↦ C * x ^ α` (`windowedExponentReal_mul_rpow`), convergence to `α` under
   `Θ(k ^ α)` when the logarithmic window width diverges
   (`tendsto_windowedExponent_of_isTheta_rpow_of_log_sub_atTop`), and divergence to `+∞` for any
   fixed window `w ≥ 1` along multiplicative jump scales
   (`tendsto_windowedExponent_atTop_of_mul_jump`), proved unconditionally for `S(0, 1)` along
   `k_m = 2 ^ m` (`tendsto_windowedExponent_twoSeed_one_two_pow_atTop`).
2. **Normalized log-ratios, boxcar smoothing, and asymptotic regression**: `logRatio`, `boxSmooth`
   (`boxSmooth_mem_Icc`, `tendsto_boxSmooth`), `regressionAnsatz`, disproof of the un-normalized
   logarithmic fit (`not_isBigO_log_sub_ansatz_of_isIrregularGrowth`, `irregularBenchmarkSeq`),
   repaired `logRatio` expansion (`isBigO_logRatio_sub_of_isIrregularGrowth`), subsequence
   coefficient uniqueness `(A, B) = (2, -1)` (`eq_two_and_eq_neg_one_of_subseq_logRatio`),
   refutation of `IsIrregularGrowth` when `A < 2 ∨ (A = 2 ∧ B < -1)`
   (`not_sq_div_log_isBigO_of_subseq_logRatio`, `not_isIrregularGrowth_of_subseq_logRatio`), and
   `2 - A ≤ criticalLowerGap a` (`two_sub_le_criticalLowerGap_of_subseq_logRatio`).
3. **Ordinary least-squares regression and `R²`**: `sampleMean`, `ssTot`, `ssRes`, `rSquared`,
   `ansatzVec`, `rSquared_le_one`, `rSquared_eq_one_iff`, global 3-parameter free-`A` and
   2-parameter fixed-`A₀` OLS minimizers via `Submodule.starProjection` in
   `EuclideanSpace ℝ (Fin m)` (`exists_ols_minimizer_freeA`, `exists_ols_minimizer_fixedA`),
   `nonneg_rSquared_of_ols_minimizer_freeA`, and `rSquared_fixedA_le_opt_freeA`.
4. **Direct-deviation plot and linear trough drift**: `directDeviation`, exact equivalences with
   `O(k ^ 2 / log k)`, `k ^ 2 / log k = O(a_k)`, and `IsIrregularGrowth a`
   (`isBigO_sq_div_log_iff_eventually_directDeviation_le`,
   `sq_div_log_isBigO_iff_eventually_le_directDeviation`,
   `isIrregularGrowth_iff_eventually_abs_directDeviation_le`), slanted linear envelope bounds on
   `criticalLowerGap` (`criticalLowerGap_le_of_linear_lower_directDeviation`,
   `le_criticalLowerGap_of_subseq_linear_upper_directDeviation`,
   `criticalLowerGap_eq_of_two_sided_directDeviation`), and consequences for
   `StanleySequence.SothanaphanFourConjecture`.

## Main declarations

* `Papers.arxiv_2512_11983.windowedExponent`, `Papers.arxiv_2512_11983.windowedExponentReal`,
  `Papers.arxiv_2512_11983.windowedExponentReal_mul_rpow`,
  `Papers.arxiv_2512_11983.windowedExponent_pos`,
  `Papers.arxiv_2512_11983.tendsto_windowedExponent_atTop_of_mul_jump`,
  `Papers.arxiv_2512_11983.tendsto_windowedExponent_twoSeed_one_two_pow_atTop`.
* `Papers.arxiv_2512_11983.logRatio`, `Papers.arxiv_2512_11983.boxSmooth`,
  `Papers.arxiv_2512_11983.regressionAnsatz`,
  `Papers.arxiv_2512_11983.not_isBigO_log_sub_ansatz_of_isIrregularGrowth`,
  `Papers.arxiv_2512_11983.isBigO_logRatio_sub_of_isIrregularGrowth`,
  `Papers.arxiv_2512_11983.eq_two_and_eq_neg_one_of_subseq_logRatio`,
  `Papers.arxiv_2512_11983.not_isIrregularGrowth_of_subseq_logRatio`,
  `Papers.arxiv_2512_11983.two_sub_le_criticalLowerGap_of_subseq_logRatio`.
* `Papers.arxiv_2512_11983.sampleMean`, `Papers.arxiv_2512_11983.ssTot`,
  `Papers.arxiv_2512_11983.ssRes`, `Papers.arxiv_2512_11983.rSquared`,
  `Papers.arxiv_2512_11983.ansatzVec`, `Papers.arxiv_2512_11983.exists_ols_minimizer_freeA`,
  `Papers.arxiv_2512_11983.exists_ols_minimizer_fixedA`,
  `Papers.arxiv_2512_11983.rSquared_fixedA_le_opt_freeA`.
* `Papers.arxiv_2512_11983.directDeviation`,
  `Papers.arxiv_2512_11983.isBigO_sq_div_log_iff_eventually_directDeviation_le`,
  `Papers.arxiv_2512_11983.sq_div_log_isBigO_iff_eventually_le_directDeviation`,
  `Papers.arxiv_2512_11983.isIrregularGrowth_iff_eventually_abs_directDeviation_le`,
  `Papers.arxiv_2512_11983.criticalLowerGap_le_of_linear_lower_directDeviation`,
  `Papers.arxiv_2512_11983.le_criticalLowerGap_of_subseq_linear_upper_directDeviation`,
  `Papers.arxiv_2512_11983.criticalLowerGap_eq_of_two_sided_directDeviation`.

## Source correspondence

* N. Sothanaphan, *Irregular Stanley sequences plausibly do not have growth `Θ(n^2/log n)`*,
  `arXiv:2512.11983v1` (2025): Section 3.2 (lines 71–83) and Appendix (lines 227–245); Section 3.3
  (lines 85–99) and Appendix (lines 251–276); Section 3.4 (lines 101–114) and Appendix `fit_model`
  (lines 368–497); Section 4.1 (lines 117–142) and Appendix `Direct plot` (lines 501–526).

## Formalization Notes

* In `arXiv:2512.11983v1`, Section 3.4 (line 106), the prose display equation writes the
  un-normalized logarithm `\log a_k \approx A + B (\log \log k / \log k) + C (1 / \log k)` and
  states (lines 107, 111) that growth `Θ(n^2 / \log n)` corresponds to `A = 2, B = -1`. Because
  `\log a_k \to +\infty` under `a_k = Θ(k^2 / \log k)` whereas `A + B (\log \log k / \log k)`
  converges to `A`, no `(A, B)` satisfies `\log a_k - (A + B \log \log k / \log k) = O(1 / \log k)`
  (`not_isBigO_log_sub_ansatz_of_isIrregularGrowth`, witnessed concretely by
  `irregularBenchmarkSeq` and `isIrregularGrowth_irregularBenchmarkSeq`). As confirmed by Section
  3.3 (line 89) and the Appendix implementation `fit_model` (lines 252, 356, 370), the quantity
  regressed is the normalized log-ratio `r_k = \log a_k / \log k`, for which `Θ(k^2 / \log k)`
  yields `r_k = 2 - (\log \log k) / \log k + O(1 / \log k)` with unique coefficients `A = 2, B = -1`
  (`isBigO_logRatio_sub_of_isIrregularGrowth`, `eq_two_and_eq_neg_one_of_subseq_logRatio`).
-/

public section

open Asymptotics Filter Finset PaperLib
open scoped Topology

namespace Papers.arxiv_2512_11983

/-! ### Helper Logarithmic Bounds and Asymptotics -/

private lemma one_lt_log_of_three_le {k : ℕ} (hk : 3 ≤ k) : 1 < Real.log (k : ℝ) :=
  (Real.lt_log_iff_exp_lt (by positivity)).mpr
    (Real.exp_one_lt_three.trans_le (by exact_mod_cast hk))

private lemma log_pos_of_two_le {k : ℕ} (hk : 2 ≤ k) : 0 < Real.log (k : ℝ) :=
  Real.log_pos (by exact_mod_cast hk)

private lemma log_pos_of_three_le {k : ℕ} (hk : 3 ≤ k) : 0 < Real.log (k : ℝ) :=
  zero_lt_one.trans (one_lt_log_of_three_le hk)

private lemma log_log_pos_of_three_le {k : ℕ} (hk : 3 ≤ k) : 0 < Real.log (Real.log (k : ℝ)) :=
  Real.log_pos (one_lt_log_of_three_le hk)

private lemma tendsto_log_natCast_atTop : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_natCast_atTop :
    Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_natCast_atTop

private lemma tendsto_one_div_log_atTop :
    Tendsto (fun k : ℕ ↦ 1 / Real.log (k : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop

private lemma tendsto_log_div_self_atTop : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
  refine (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _ using by rw [Real.rpow_one]

private lemma tendsto_log_log_div_log_atTop :
    Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) atTop (nhds 0) :=
  tendsto_log_div_self_atTop.comp tendsto_log_natCast_atTop

private lemma tendsto_linear_log_terms {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (u v w : ℝ) :
    Tendsto (fun m : ℕ ↦ u + v * (Real.log (Real.log (φ m : ℝ)) / Real.log (φ m : ℝ)) +
      w * (1 / Real.log (φ m : ℝ))) atTop (nhds u) := by
  have hv : Tendsto
      (fun m : ℕ ↦ v * (Real.log (Real.log (φ m : ℝ)) / Real.log (φ m : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_log_log_div_log_atTop.comp hφ).const_mul v
  have hw : Tendsto (fun m : ℕ ↦ w * (1 / Real.log (φ m : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_one_div_log_atTop.comp hφ).const_mul w
  simpa only [add_zero] using ((tendsto_const_nhds (x := u)).add hv).add hw

private lemma eventually_pos_of_sq_div_log_isBigO {a : ℕ → ℕ}
    (hO : (fun k : ℕ ↦ (k : ℝ) ^ 2 / Real.log (k : ℝ)) =O[atTop] (fun k : ℕ ↦ (a k : ℝ))) :
    ∀ᶠ k in atTop, 0 < a k := by
  obtain ⟨c, hc_pos, hbound⟩ := hO.exists_pos
  filter_upwards [eventually_ge_atTop 2, hbound.bound] with k hk hle
  have hlog_pos := log_pos_of_two_le hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hdiv_pos : 0 < (k : ℝ) ^ 2 / Real.log (k : ℝ) := by positivity
  rw [Real.norm_of_nonneg hdiv_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hle
  exact_mod_cast pos_of_mul_pos_right (hdiv_pos.trans_le hle) hc_pos.le

private lemma abs_le_max_abs {u x y : ℝ} (hlo : y ≤ u) (hhi : u ≤ x) : |u| ≤ max |x| |y| := by
  refine abs_le.mpr ⟨?_, hhi.trans ((le_abs_self x).trans (le_max_left _ _))⟩
  linarith [neg_abs_le y, le_max_right |x| |y|]

private lemma log_rpow_lower_of_norm_bound {k n : ℕ} {c β : ℝ} (hk1 : 1 ≤ k) (hc : 0 < c)
    (hb : ‖(k : ℝ) ^ β‖ ≤ c * ‖(n : ℝ)‖) :
    0 < n ∧ Real.log (1 / c) + β * Real.log (k : ℝ) ≤ Real.log (n : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hrpow_pos : 0 < (k : ℝ) ^ β := Real.rpow_pos_of_pos hk_pos β
  rw [Real.norm_of_nonneg hrpow_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb
  have hlo : (1 / c) * (k : ℝ) ^ β ≤ (n : ℝ) := by rw [one_div_mul_eq_div, div_le_iff₀ hc]; linarith
  have hn_pos : 0 < (n : ℝ) := (mul_pos (one_div_pos.mpr hc) hrpow_pos).trans_le hlo
  have hlog := Real.log_le_log (by positivity) hlo
  rw [Real.log_mul (one_div_pos.mpr hc).ne' hrpow_pos.ne', Real.log_rpow hk_pos] at hlog
  exact ⟨by exact_mod_cast hn_pos, hlog⟩

private lemma log_sq_div_log_lower_of_norm_bound {k n : ℕ} {c : ℝ} (hk3 : 3 ≤ k) (hc : 0 < c)
    (hb : ‖(k : ℝ) ^ 2 / Real.log (k : ℝ)‖ ≤ c * ‖(n : ℝ)‖) :
    0 < (n : ℝ) ∧
      Real.log (1 / c) + 2 * Real.log (k : ℝ) - Real.log (Real.log (k : ℝ)) ≤ Real.log (n : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog_pos := log_pos_of_three_le hk3
  have hq_pos : 0 < (k : ℝ) ^ 2 / Real.log (k : ℝ) := by positivity
  rw [Real.norm_of_nonneg hq_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb
  have hlo : (1 / c) * ((k : ℝ) ^ 2 / Real.log (k : ℝ)) ≤ (n : ℝ) := by
    rw [one_div_mul_eq_div, div_le_iff₀ hc]; linarith
  have hn_pos : 0 < (n : ℝ) := (mul_pos (one_div_pos.mpr hc) hq_pos).trans_le hlo
  have hlog := Real.log_le_log (by positivity) hlo
  rw [Real.log_mul (one_div_pos.mpr hc).ne' hq_pos.ne',
    Real.log_div (pow_pos hk_pos 2).ne' hlog_pos.ne', Real.log_pow, Nat.cast_ofNat] at hlog
  exact ⟨hn_pos, by linarith⟩

private lemma eventually_abs_log_sub_le_of_isTheta_rpow {a : ℕ → ℕ} {α : ℝ}
    (hΘ : (fun k : ℕ ↦ (a k : ℝ)) =Θ[atTop] (fun k : ℕ ↦ (k : ℝ) ^ α)) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ k in atTop, 0 < a k ∧ |Real.log (a k : ℝ) - α * Real.log (k : ℝ)| ≤ M := by
  obtain ⟨c₁, hc₁, hhi⟩ := hΘ.1.exists_pos
  obtain ⟨c₂, hc₂, hlo⟩ := hΘ.2.exists_pos
  refine ⟨max |Real.log c₁| |Real.log (1 / c₂)|, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hhi.bound, hlo.bound] with k hk1 hk_hi hk_lo
  obtain ⟨ha_pos, hlog_lo⟩ := log_rpow_lower_of_norm_bound hk1 hc₂ hk_lo
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hrpow_pos : 0 < (k : ℝ) ^ α := Real.rpow_pos_of_pos hk_pos α
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrpow_pos.le] at hk_hi
  have hlog_hi : Real.log (a k : ℝ) ≤ Real.log c₁ + α * Real.log (k : ℝ) := by
    rw [← Real.log_rpow hk_pos, ← Real.log_mul hc₁.ne' hrpow_pos.ne']
    exact Real.log_le_log (Nat.cast_pos.mpr ha_pos) hk_hi
  exact ⟨ha_pos, abs_le_max_abs (by linarith) (by linarith)⟩

/-! ### Section 3.2: Windowed Local Exponents -/

section WindowedExponent

/-- Discrete windowed local exponent `(log a_{k+w} - log a_{k-w}) / (log (k+w) - log (k-w))`
measuring local power-law growth across a symmetric index window of half-width `w`. -/
noncomputable def windowedExponent (a : ℕ → ℕ) (w k : ℕ) : ℝ :=
  (Real.log (a (k + w) : ℝ) - Real.log (a (k - w) : ℝ)) /
    (Real.log ((k + w : ℕ) : ℝ) - Real.log ((k - w : ℕ) : ℝ))

/-- Definitional unfolding of `windowedExponent`. -/
theorem windowedExponent_def (a : ℕ → ℕ) (w k : ℕ) :
    windowedExponent a w k =
      (Real.log (a (k + w) : ℝ) - Real.log (a (k - w) : ℝ)) /
        (Real.log ((k + w : ℕ) : ℝ) - Real.log ((k - w : ℕ) : ℝ)) := by rfl

/-- Real-valued windowed local exponent `(log f(k+w) - log f(k-w)) / (log (k+w) - log (k-w))`. -/
noncomputable def windowedExponentReal (f : ℝ → ℝ) (w k : ℕ) : ℝ :=
  (Real.log (f (k + w : ℕ)) - Real.log (f (k - w : ℕ))) /
    (Real.log ((k + w : ℕ) : ℝ) - Real.log ((k - w : ℕ) : ℝ))

/-- Definitional unfolding of `windowedExponentReal`. -/
theorem windowedExponentReal_def (f : ℝ → ℝ) (w k : ℕ) :
    windowedExponentReal f w k =
      (Real.log (f (k + w : ℕ)) - Real.log (f (k - w : ℕ))) /
        (Real.log ((k + w : ℕ) : ℝ) - Real.log ((k - w : ℕ) : ℝ)) := by rfl

/-- Compatibility between `windowedExponent` and `windowedExponentReal` when `f` agrees with `a`
on natural inputs. -/
theorem windowedExponentReal_eq_windowedExponent {a : ℕ → ℕ} {f : ℝ → ℝ}
    (hf : ∀ n : ℕ, f n = a n) (w k : ℕ) :
    windowedExponentReal f w k = windowedExponent a w k := by
  simp only [windowedExponentReal_def, windowedExponent_def, hf]

private lemma log_window_den_pos {w k : ℕ} (hw : 1 ≤ w) (hk : w + 1 ≤ k) :
    0 < Real.log ((k + w : ℕ) : ℝ) - Real.log ((k - w : ℕ) : ℝ) :=
  sub_pos.mpr (Real.log_lt_log (by exact_mod_cast (by omega : 0 < k - w))
    (by exact_mod_cast (by omega : k - w < k + w)))

/-- On an exact power law `x ↦ C * x ^ α` with `0 < C`, `windowedExponentReal` recovers `α`
identically for every `1 ≤ w` and `w + 1 ≤ k`. -/
theorem windowedExponentReal_mul_rpow {C : ℝ} (hC : 0 < C) (α : ℝ) {w k : ℕ}
    (hw : 1 ≤ w) (hk : w + 1 ≤ k) :
    windowedExponentReal (fun x : ℝ ↦ C * x ^ α) w k = α := by
  have hden_pos := log_window_den_pos hw hk
  have hminus_pos : (0 : ℝ) < ((k - w : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - w)
  have hplus_pos : (0 : ℝ) < ((k + w : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + w)
  rw [windowedExponentReal_def,
    Real.log_mul hC.ne' (Real.rpow_pos_of_pos hplus_pos α).ne',
    Real.log_mul hC.ne' (Real.rpow_pos_of_pos hminus_pos α).ne',
    Real.log_rpow hplus_pos, Real.log_rpow hminus_pos]
  have hnum :
      Real.log C + α * Real.log ((k + w : ℕ) : ℝ) -
        (Real.log C + α * Real.log ((k - w : ℕ) : ℝ)) =
        α * (Real.log ((k + w : ℕ) : ℝ) - Real.log ((k - w : ℕ) : ℝ)) := by ring
  rw [hnum, mul_div_cancel_right₀ α hden_pos.ne']

/-- On `x ↦ x ^ α`, `windowedExponentReal` recovers `α` for every `1 ≤ w` and `w + 1 ≤ k`. -/
@[simp]
theorem windowedExponentReal_rpow (α : ℝ) {w k : ℕ} (hw : 1 ≤ w) (hk : w + 1 ≤ k) :
    windowedExponentReal (fun x : ℝ ↦ x ^ α) w k = α := by
  simpa using windowedExponentReal_mul_rpow zero_lt_one α hw hk

/-- Nonnegativity of `windowedExponent` when `0 < a (k - w) ≤ a (k + w)`. -/
theorem windowedExponent_nonneg {a : ℕ → ℕ} {w k : ℕ} (hw : 1 ≤ w) (hk : w + 1 ≤ k)
    (hpos : 0 < a (k - w)) (hle : a (k - w) ≤ a (k + w)) :
    0 ≤ windowedExponent a w k := by
  rw [windowedExponent_def]
  exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hpos)
    (by exact_mod_cast hle))) (log_window_den_pos hw hk).le

/-- Strict positivity of `windowedExponent` when `0 < a (k - w) < a (k + w)`. -/
theorem windowedExponent_pos {a : ℕ → ℕ} {w k : ℕ} (hw : 1 ≤ w) (hk : w + 1 ≤ k)
    (hpos : 0 < a (k - w)) (hlt : a (k - w) < a (k + w)) :
    0 < windowedExponent a w k := by
  rw [windowedExponent_def]
  exact div_pos (sub_pos.mpr (Real.log_lt_log (by exact_mod_cast hpos)
    (by exact_mod_cast hlt))) (log_window_den_pos hw hk)

/-- Strict positivity of `windowedExponent` for `StanleySequence.twoSeed n₀` when `1 ≤ w` and
`w + 1 ≤ k`. -/
theorem windowedExponent_twoSeed_pos (n₀ : ℕ) {w k : ℕ} (hw : 1 ≤ w) (hk : w + 1 ≤ k) :
    0 < windowedExponent (StanleySequence.twoSeed n₀) w k :=
  windowedExponent_pos hw hk (StanleySequence.twoSeed_pos (by omega))
    (StanleySequence.strictMono_twoSeed n₀ (by omega))

/-- When `a k = Θ(k ^ α)` and windows `(w_m, φ_m)` satisfy `φ_m - w_m → +∞` and
`log (φ_m + w_m) - log (φ_m - w_m) → +∞`, `windowedExponent a (w m) (φ m)` converges to `α`. -/
theorem tendsto_windowedExponent_of_isTheta_rpow_of_log_sub_atTop {a w φ : ℕ → ℕ} {α : ℝ}
    (hΘ : (fun k : ℕ ↦ (a k : ℝ)) =Θ[atTop] (fun k : ℕ ↦ (k : ℝ) ^ α))
    (hminus : Tendsto (fun m : ℕ ↦ φ m - w m) atTop atTop)
    (hwidth : Tendsto
      (fun m : ℕ ↦ Real.log ((φ m + w m : ℕ) : ℝ) - Real.log ((φ m - w m : ℕ) : ℝ))
      atTop atTop) :
    Tendsto (fun m : ℕ ↦ windowedExponent a (w m) (φ m)) atTop (nhds α) := by
  obtain ⟨M, _, hM⟩ := eventually_abs_log_sub_le_of_isTheta_rpow hΘ
  have hplus := tendsto_atTop_mono (fun m ↦ by omega : ∀ m, φ m - w m ≤ φ m + w m) hminus
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop hwidth :
      Tendsto (fun m ↦ (2 * M) /
        (Real.log ((φ m + w m : ℕ) : ℝ) - Real.log ((φ m - w m : ℕ) : ℝ))) atTop (nhds 0))
  filter_upwards [hminus.eventually hM, hplus.eventually hM,
    hwidth.eventually_gt_atTop 0] with m ⟨_, hm_err⟩ ⟨_, hp_err⟩ hden_pos
  have hdiff : windowedExponent a (w m) (φ m) - α =
      ((Real.log (a (φ m + w m) : ℝ) - α * Real.log ((φ m + w m : ℕ) : ℝ)) -
        (Real.log (a (φ m - w m) : ℝ) - α * Real.log ((φ m - w m : ℕ) : ℝ))) /
        (Real.log ((φ m + w m : ℕ) : ℝ) - Real.log ((φ m - w m : ℕ) : ℝ)) := by
    rw [windowedExponent_def]; field_simp [hden_pos.ne']; ring
  rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith)) hden_pos.le

/-- Pointwise lower bound on `windowedExponent a w k` at a multiplicative jump
`c * a (k - w) ≤ a (k + w)` (`1 < c`): for a fixed additive window `1 ≤ w`, the local exponent
grows at least linearly in `k - w`. -/
theorem windowedExponent_ge_of_mul_le {a : ℕ → ℕ} {w k : ℕ} {c : ℝ}
    (hw : 1 ≤ w) (hk : w + 1 ≤ k) (hc : 1 < c) (hpos : 0 < a (k - w))
    (hjump : c * (a (k - w) : ℝ) ≤ (a (k + w) : ℝ)) :
    (Real.log c / (2 * (w : ℝ))) * ((k - w : ℕ) : ℝ) ≤ windowedExponent a w k := by
  have hu_pos : (0 : ℝ) < ((k - w : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_pos : 0 < (w : ℝ) := Nat.cast_pos.mpr hw
  have hkp : ((k + w : ℕ) : ℝ) = ((k - w : ℕ) : ℝ) + 2 * (w : ℝ) := by
    exact_mod_cast (by omega : k + w = (k - w) + 2 * w)
  have hden_pos := log_window_den_pos hw hk
  have hden_le : Real.log ((k + w : ℕ) : ℝ) - Real.log ((k - w : ℕ) : ℝ) ≤
      2 * (w : ℝ) / ((k - w : ℕ) : ℝ) := by
    rw [hkp, ← Real.log_div (by positivity) hu_pos.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp [hu_pos.ne']; ring
  have ham_pos : 0 < (a (k - w) : ℝ) := Nat.cast_pos.mpr hpos
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hnum_ge : Real.log c ≤ Real.log (a (k + w) : ℝ) - Real.log (a (k - w) : ℝ) := by
    have hle := Real.log_le_log (mul_pos hc_pos ham_pos) hjump
    rw [Real.log_mul hc_pos.ne' ham_pos.ne'] at hle; linarith
  rw [windowedExponent_def]
  calc (Real.log c / (2 * (w : ℝ))) * ((k - w : ℕ) : ℝ)
      = Real.log c / (2 * (w : ℝ) / ((k - w : ℕ) : ℝ)) := by field_simp [hu_pos.ne', hw_pos.ne']
    _ ≤ Real.log c / (Real.log ((k + w : ℕ) : ℝ) - Real.log ((k - w : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (Real.log_pos hc).le hden_pos hden_le
    _ ≤ (Real.log (a (k + w) : ℝ) - Real.log (a (k - w) : ℝ)) /
          (Real.log ((k + w : ℕ) : ℝ) - Real.log ((k - w : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hnum_ge hden_pos.le

/-- Divergence of the fixed-window local exponent along multiplicative jump scales: if `1 ≤ w`,
`1 < c`, `φ_m → +∞`, and eventually `0 < a (φ_m - w)` with `c * a (φ_m - w) ≤ a (φ_m + w)`, then
`windowedExponent a w (φ m) → +∞`. -/
theorem tendsto_windowedExponent_atTop_of_mul_jump {a φ : ℕ → ℕ} {w : ℕ} {c : ℝ}
    (hw : 1 ≤ w) (hc : 1 < c) (hφ : Tendsto φ atTop atTop)
    (hpos : ∀ᶠ m in atTop, 0 < a (φ m - w))
    (hjump : ∀ᶠ m in atTop, c * (a (φ m - w) : ℝ) ≤ (a (φ m + w) : ℝ)) :
    Tendsto (fun m : ℕ ↦ windowedExponent a w (φ m)) atTop atTop := by
  have hsub_nat : Tendsto (fun m : ℕ ↦ φ m - w) atTop atTop := by
    rw [tendsto_atTop_atTop] at hφ ⊢
    intro b; obtain ⟨N, hN⟩ := hφ (b + w); exact ⟨N, fun m hm ↦ by have := hN m hm; omega⟩
  have hcoeff_pos : 0 < Real.log c / (2 * (w : ℝ)) :=
    div_pos (Real.log_pos hc) (by have : (0 : ℝ) < w := Nat.cast_pos.mpr hw; positivity)
  refine tendsto_atTop_mono' atTop ?_
    (Tendsto.const_mul_atTop hcoeff_pos (tendsto_natCast_atTop_atTop.comp hsub_nat))
  filter_upwards [hφ.eventually (eventually_ge_atTop (w + 1)), hpos, hjump] with m hkm hm_pos hm_j
  exact windowedExponent_ge_of_mul_le hw hkm hc hm_pos hm_j

/-- Explicit evaluation of `StanleySequence.binaryToTernary` immediately below powers of `2`:
`2 * binaryToTernary (2 ^ m - 1) + 1 = 3 ^ m`. -/
theorem two_mul_binaryToTernary_two_pow_sub_one_add_one (m : ℕ) :
    2 * StanleySequence.binaryToTernary (2 ^ m - 1) + 1 = 3 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide); omega
    rw [hsplit, StanleySequence.binaryToTernary_two_mul_add_one, pow_succ']; omega

/-- For every fixed half-width `1 ≤ w`, `windowedExponent StanleySequence.binaryToTernary w (2 ^ m)`
diverges to `+∞` as `m → ∞`, even though `binaryToTernary k = Θ(k ^ (log 3 / log 2))`. -/
theorem tendsto_windowedExponent_binaryToTernary_two_pow_atTop {w : ℕ} (hw : 1 ≤ w) :
    Tendsto (fun m : ℕ ↦ windowedExponent StanleySequence.binaryToTernary w (2 ^ m))
      atTop atTop := by
  have hpow : Tendsto (fun m : ℕ ↦ (2 : ℕ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  refine tendsto_windowedExponent_atTop_of_mul_jump hw (c := 2) (by norm_num) hpow ?_ ?_
  · filter_upwards [hpow.eventually (eventually_ge_atTop (w + 1))] with m hm
    simpa using StanleySequence.strictMono_binaryToTernary (by omega : 0 < 2 ^ m - w)
  · filter_upwards [hpow.eventually (eventually_ge_atTop (w + 1))] with m hm
    have hlo :=
      StanleySequence.strictMono_binaryToTernary.monotone (by omega : 2 ^ m - w ≤ 2 ^ m - 1)
    have hhi : 3 ^ m ≤ StanleySequence.binaryToTernary (2 ^ m + w) :=
      StanleySequence.binaryToTernary_two_pow m ▸
        StanleySequence.strictMono_binaryToTernary.monotone (by omega)
    have hid := two_mul_binaryToTernary_two_pow_sub_one_add_one m
    exact_mod_cast (by omega :
      2 * StanleySequence.binaryToTernary (2 ^ m - w) ≤
        StanleySequence.binaryToTernary (2 ^ m + w))

/-- For every fixed half-width `1 ≤ w`, the windowed local exponent of `StanleySequence.twoSeed 1`
(`S(0, 1)`) diverges to `+∞` along `k_m = 2 ^ m`. -/
theorem tendsto_windowedExponent_twoSeed_one_two_pow_atTop {w : ℕ} (hw : 1 ≤ w) :
    Tendsto (fun m : ℕ ↦ windowedExponent (StanleySequence.twoSeed 1) w (2 ^ m)) atTop atTop := by
  rw [StanleySequence.twoSeed_one_eq_binaryToTernary]
  exact tendsto_windowedExponent_binaryToTernary_two_pow_atTop hw

end WindowedExponent

/-! ### Sections 3.3 & 3.4: Log-Ratios, Convolution Smoothing, and Asymptotic Regression -/

section LogRatioAndSmoothing

/-- Normalized logarithmic ratio `r_k := log a_k / log k`. -/
noncomputable def logRatio (a : ℕ → ℕ) (k : ℕ) : ℝ := Real.log (a k : ℝ) / Real.log (k : ℝ)

/-- Definitional unfolding of `logRatio`. -/
theorem logRatio_def (a : ℕ → ℕ) (k : ℕ) : logRatio a k = Real.log (a k : ℝ) / Real.log (k : ℝ) :=
  by rfl

/-- Nonnegativity of `logRatio a k` for `2 ≤ k` and `1 ≤ a k`. -/
theorem logRatio_nonneg {a : ℕ → ℕ} {k : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a k) : 0 ≤ logRatio a k :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast ha)) (log_pos_of_two_le hk).le

/-- Strict positivity of `logRatio a k` for `2 ≤ k` and `2 ≤ a k`. -/
theorem logRatio_pos {a : ℕ → ℕ} {k : ℕ} (hk : 2 ≤ k) (ha : 2 ≤ a k) : 0 < logRatio a k :=
  div_pos (log_pos_of_two_le ha) (log_pos_of_two_le hk)

/-- Whenever `a k = Θ(k ^ α)`, `logRatio a k` converges to `α`. -/
theorem tendsto_logRatio_of_isTheta_rpow {a : ℕ → ℕ} {α : ℝ}
    (hΘ : (fun k : ℕ ↦ (a k : ℝ)) =Θ[atTop] (fun k : ℕ ↦ (k : ℝ) ^ α)) :
    Tendsto (logRatio a) atTop (nhds α) := by
  obtain ⟨M, _, hM⟩ := eventually_abs_log_sub_le_of_isTheta_rpow hΘ
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Tendsto (fun k : ℕ ↦ M * (1 / Real.log (k : ℝ))) atTop (nhds 0) := by
    simpa using tendsto_one_div_log_atTop.const_mul M
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
  filter_upwards [eventually_ge_atTop 2, hM] with k hk2 ⟨_, herr⟩
  have hlog_pos := log_pos_of_two_le hk2
  have hdiff : logRatio a k - α =
      (Real.log (a k : ℝ) - α * Real.log (k : ℝ)) / Real.log (k : ℝ) := by
    rw [logRatio_def]; field_simp [hlog_pos.ne']
  rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos hlog_pos, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_right herr (by positivity)

/-- Under `StanleySequence.IsRegularGrowth a`, `logRatio a k → log 3 / log 2`. -/
theorem tendsto_logRatio_of_isRegularGrowth {a : ℕ → ℕ} (ha : StanleySequence.IsRegularGrowth a) :
    Tendsto (logRatio a) atTop (nhds (Real.log 3 / Real.log 2)) :=
  tendsto_logRatio_of_isTheta_rpow (StanleySequence.isRegularGrowth_iff.mp ha)

/-- Forward moving-average (boxcar convolution) smoothing `(∑_{j < L} r (k + j)) / L`. -/
noncomputable def boxSmooth (L : ℕ) (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range L, r (k + j)) / (L : ℝ)

/-- Definitional unfolding of `boxSmooth`. -/
theorem boxSmooth_def (L : ℕ) (r : ℕ → ℝ) (k : ℕ) :
    boxSmooth L r k = (∑ j ∈ Finset.range L, r (k + j)) / (L : ℝ) := by rfl

/-- At window width `L = 1`, `boxSmooth 1 r` equals `r`. -/
@[simp, grind =]
theorem boxSmooth_one (r : ℕ → ℝ) (k : ℕ) : boxSmooth 1 r k = r k := by simp [boxSmooth_def]

/-- Boxcar smoothing preserves constant sequences for every `1 ≤ L`. -/
@[simp]
theorem boxSmooth_const {L : ℕ} (hL : 1 ≤ L) (c : ℝ) (k : ℕ) : boxSmooth L (fun _ ↦ c) k = c := by
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  rw [boxSmooth_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel_left₀ c hL_ne]

/-- Lower bound preservation under `boxSmooth` for `1 ≤ L`. -/
theorem le_boxSmooth_of_forall_le {L : ℕ} (hL : 1 ≤ L) {r : ℕ → ℝ} {k : ℕ} {m : ℝ}
    (hlo : ∀ j < L, m ≤ r (k + j)) : m ≤ boxSmooth L r k := by
  rw [boxSmooth_def, le_div_iff₀ (Nat.cast_pos.mpr hL)]
  calc m * (L : ℝ)
      = ∑ _ ∈ Finset.range L, m := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ j ∈ Finset.range L, r (k + j) :=
        Finset.sum_le_sum fun j hj ↦ hlo j (Finset.mem_range.mp hj)

/-- Upper bound preservation under `boxSmooth` for `1 ≤ L`. -/
theorem boxSmooth_le_of_forall_le {L : ℕ} (hL : 1 ≤ L) {r : ℕ → ℝ} {k : ℕ} {M : ℝ}
    (hhi : ∀ j < L, r (k + j) ≤ M) : boxSmooth L r k ≤ M := by
  rw [boxSmooth_def, div_le_iff₀ (Nat.cast_pos.mpr hL)]
  calc ∑ j ∈ Finset.range L, r (k + j)
      ≤ ∑ _ ∈ Finset.range L, M := Finset.sum_le_sum fun j hj ↦ hhi j (Finset.mem_range.mp hj)
    _ = M * (L : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Convex-interval preservation under `boxSmooth` for `1 ≤ L`. -/
theorem boxSmooth_mem_Icc {L : ℕ} (hL : 1 ≤ L) {r : ℕ → ℝ} {k : ℕ} {m M : ℝ}
    (h : ∀ j < L, r (k + j) ∈ Set.Icc m M) : boxSmooth L r k ∈ Set.Icc m M :=
  ⟨le_boxSmooth_of_forall_le hL fun j hj ↦ (h j hj).1,
    boxSmooth_le_of_forall_le hL fun j hj ↦ (h j hj).2⟩

/-- Limit preservation under `boxSmooth`: if `r k → L₀` and `1 ≤ L`, then `boxSmooth L r k → L₀`. -/
theorem tendsto_boxSmooth {L : ℕ} (hL : 1 ≤ L) {r : ℕ → ℝ} {L₀ : ℝ}
    (hr : Tendsto r atTop (nhds L₀)) : Tendsto (boxSmooth L r) atTop (nhds L₀) := by
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hsum : ∀ n : ℕ,
      Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range n, r (k + j)) atTop (nhds ((n : ℝ) * L₀)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      simpa [Finset.sum_range_succ, add_one_mul] using ih.add (hr.comp (tendsto_add_atTop_nat n))
  have hdiv : Tendsto (fun k : ℕ ↦ (∑ j ∈ Finset.range L, r (k + j)) / (L : ℝ))
      atTop (nhds L₀) := by
    simpa [mul_div_cancel_left₀ L₀ hL_ne] using (hsum L).div_const (L : ℝ)
  exact hdiv.congr fun k ↦ (boxSmooth_def L r k).symm

end LogRatioAndSmoothing

section RegressionAsymptotics

/-- Three-parameter asymptotic regression ansatz
`A + B * (log (log k) / log k) + C * (1 / log k)` for normalized log-ratios. -/
noncomputable def regressionAnsatz (A B C : ℝ) (k : ℕ) : ℝ :=
  A + B * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) + C * (1 / Real.log (k : ℝ))

/-- Definitional unfolding of `regressionAnsatz`. -/
theorem regressionAnsatz_def (A B C : ℝ) (k : ℕ) :
    regressionAnsatz A B C k =
      A + B * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) +
        C * (1 / Real.log (k : ℝ)) := by rfl

/-- As `k → ∞`, `regressionAnsatz A B C k` converges to `A`. -/
theorem tendsto_regressionAnsatz (A B C : ℝ) :
    Tendsto (regressionAnsatz A B C) atTop (nhds A) :=
  (tendsto_linear_log_terms tendsto_id A B C).congr fun k ↦ (regressionAnsatz_def A B C k).symm

/-- Concrete natural-number benchmark sequence `⌊k ^ 2 / log k⌋₊` realizing
`StanleySequence.IsIrregularGrowth`. -/
noncomputable def irregularBenchmarkSeq (k : ℕ) : ℕ := ⌊(k : ℝ) ^ 2 / Real.log (k : ℝ)⌋₊

/-- Definitional unfolding of `irregularBenchmarkSeq`. -/
theorem irregularBenchmarkSeq_def (k : ℕ) :
    irregularBenchmarkSeq k = ⌊(k : ℝ) ^ 2 / Real.log (k : ℝ)⌋₊ := by rfl

/-- `irregularBenchmarkSeq` satisfies `StanleySequence.IsIrregularGrowth`, witnessing non-vacuity
of irregular-growth theorems and providing a concrete counterexample to the un-normalized ansatz. -/
theorem isIrregularGrowth_irregularBenchmarkSeq :
    StanleySequence.IsIrregularGrowth irregularBenchmarkSeq := by
  rw [StanleySequence.isIrregularGrowth_iff]
  refine ⟨IsBigO.of_bound 1 ?_, IsBigO.of_bound 2 ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hlog_pos := log_pos_of_two_le hk
    have hq_nonneg : 0 ≤ (k : ℝ) ^ 2 / Real.log (k : ℝ) := by positivity
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hq_nonneg, one_mul,
      irregularBenchmarkSeq_def]
    exact Nat.floor_le hq_nonneg
  · filter_upwards [eventually_ge_atTop 3] with k hk
    have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog_pos := log_pos_of_three_le hk
    have hlog_lt_k : Real.log (k : ℝ) ≤ (k : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have htwo_le : 2 ≤ (k : ℝ) ^ 2 / Real.log (k : ℝ) := by rw [le_div_iff₀ hlog_pos]; nlinarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _),
      irregularBenchmarkSeq_def]
    linarith [Nat.lt_floor_add_one ((k : ℝ) ^ 2 / Real.log (k : ℝ))]

/-- Under `StanleySequence.IsIrregularGrowth a`, `log a_k - regressionAnsatz A B C k → +∞`. -/
theorem tendsto_log_sub_regressionAnsatz_atTop_of_isIrregularGrowth {a : ℕ → ℕ}
    (ha : StanleySequence.IsIrregularGrowth a) (A B C : ℝ) :
    Tendsto (fun k : ℕ ↦ Real.log (a k : ℝ) - regressionAnsatz A B C k) atTop atTop := by
  obtain ⟨c, hc_pos, hlo⟩ := (StanleySequence.isIrregularGrowth_iff.mp ha).2.exists_pos
  have hk_div_log : Tendsto (fun k : ℕ ↦ (1 / c) * ((k : ℝ) ^ 2 / Real.log (k : ℝ)))
      atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Tendsto.const_mul_atTop (one_div_pos.mpr hc_pos) tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 3] with k hk
    have hlog_pos := log_pos_of_three_le hk
    have hlog_le : Real.log (k : ℝ) ≤ (k : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ))]
    have hdiv_ge : (k : ℝ) ≤ (k : ℝ) ^ 2 / Real.log (k : ℝ) := by
      rw [le_div_iff₀ hlog_pos, sq]; exact mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg k)
    exact mul_le_mul_of_nonneg_left hdiv_ge (by positivity)
  have ha_atTop : Tendsto (fun k : ℕ ↦ (a k : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hk_div_log
    filter_upwards [eventually_ge_atTop 2, hlo.bound] with k hk hbound
    have hlog_pos := log_pos_of_two_le hk
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbound
    rw [one_div_mul_eq_div, div_le_iff₀ hc_pos]; linarith
  exact Tendsto.atTop_add (Real.tendsto_log_atTop.comp ha_atTop)
    (tendsto_regressionAnsatz A B C).neg

/-- **Disproof of the un-normalized logarithmic ansatz**: for every sequence `a` with irregular
growth `Θ(k ^ 2 / log k)` and every `A B : ℝ`, `log a_k - (A + B * (log (log k) / log k))` is NOT
`O(1 / log k)`. -/
theorem not_isBigO_log_sub_ansatz_of_isIrregularGrowth {a : ℕ → ℕ}
    (ha : StanleySequence.IsIrregularGrowth a) (A B : ℝ) :
    ¬ ((fun k : ℕ ↦
        Real.log (a k : ℝ) - (A + B * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))))
      =O[atTop] (fun k : ℕ ↦ 1 / Real.log (k : ℝ))) := by
  intro hO
  have hatTop : Tendsto
      (fun k : ℕ ↦
        Real.log (a k : ℝ) - (A + B * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))))
      atTop atTop := by
    simpa [regressionAnsatz_def] using
      tendsto_log_sub_regressionAnsatz_atTop_of_isIrregularGrowth ha A B 0
  exact not_tendsto_nhds_of_tendsto_atTop hatTop 0 (hO.trans_tendsto tendsto_one_div_log_atTop)

private lemma isBigO_logRatio_sub_along {a φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hΘ : (fun m : ℕ ↦ (a (φ m) : ℝ)) =Θ[atTop]
      (fun m : ℕ ↦ (φ m : ℝ) ^ 2 / Real.log (φ m : ℝ))) :
    (fun m : ℕ ↦ logRatio a (φ m) - (2 - Real.log (Real.log (φ m : ℝ)) / Real.log (φ m : ℝ)))
      =O[atTop] (fun m : ℕ ↦ 1 / Real.log (φ m : ℝ)) := by
  obtain ⟨c₁, hc₁, hhi⟩ := hΘ.1.exists_pos
  obtain ⟨c₂, hc₂, hlo⟩ := hΘ.2.exists_pos
  refine IsBigO.of_bound (max |Real.log c₁| |Real.log (1 / c₂)|) ?_
  filter_upwards [hφ.eventually (eventually_ge_atTop 3), hhi.bound, hlo.bound] with
    m hm3 hm_hi hm_lo
  obtain ⟨ha_pos, hlog_lo⟩ := log_sq_div_log_lower_of_norm_bound hm3 hc₂ hm_lo
  have hpm_pos : (0 : ℝ) < (φ m : ℝ) := by exact_mod_cast (by omega : 0 < φ m)
  have hlog_pos := log_pos_of_three_le hm3
  have hq_pos : 0 < (φ m : ℝ) ^ 2 / Real.log (φ m : ℝ) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hq_pos.le] at hm_hi
  have hlog_hi : Real.log (a (φ m) : ℝ) ≤
      Real.log c₁ + 2 * Real.log (φ m : ℝ) - Real.log (Real.log (φ m : ℝ)) := by
    have hle := Real.log_le_log ha_pos hm_hi
    rw [Real.log_mul hc₁.ne' hq_pos.ne',
      Real.log_div (pow_pos hpm_pos 2).ne' hlog_pos.ne', Real.log_pow, Nat.cast_ofNat] at hle
    linarith
  have herr_abs :
      |Real.log (a (φ m) : ℝ) - 2 * Real.log (φ m : ℝ) + Real.log (Real.log (φ m : ℝ))| ≤
        max |Real.log c₁| |Real.log (1 / c₂)| := abs_le_max_abs (by linarith) (by linarith)
  have hrewrite :
      logRatio a (φ m) - (2 - Real.log (Real.log (φ m : ℝ)) / Real.log (φ m : ℝ)) =
        (Real.log (a (φ m) : ℝ) - 2 * Real.log (φ m : ℝ) + Real.log (Real.log (φ m : ℝ))) *
          (1 / Real.log (φ m : ℝ)) := by
    rw [logRatio_def]; field_simp [hlog_pos.ne']; ring
  rw [hrewrite, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right herr_abs (norm_nonneg _)

/-- **Repaired normalized log-ratio expansion**: if `StanleySequence.IsIrregularGrowth a`, then
`logRatio a k - (2 - log (log k) / log k) = O(1 / log k)`. -/
theorem isBigO_logRatio_sub_of_isIrregularGrowth {a : ℕ → ℕ}
    (ha : StanleySequence.IsIrregularGrowth a) :
    (fun k : ℕ ↦ logRatio a k - (2 - Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)))
      =O[atTop] (fun k : ℕ ↦ 1 / Real.log (k : ℝ)) :=
  isBigO_logRatio_sub_along tendsto_id (StanleySequence.isIrregularGrowth_iff.mp ha)

/-- Under `StanleySequence.IsIrregularGrowth a`, `logRatio a k → 2`. -/
theorem tendsto_logRatio_of_isIrregularGrowth {a : ℕ → ℕ}
    (ha : StanleySequence.IsIrregularGrowth a) : Tendsto (logRatio a) atTop (nhds 2) := by
  have hrem := (isBigO_logRatio_sub_of_isIrregularGrowth ha).trans_tendsto tendsto_one_div_log_atTop
  have hbase : Tendsto
      (fun k : ℕ ↦ 2 - Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) atTop (nhds 2) := by
    simpa [sub_eq_add_neg] using tendsto_linear_log_terms tendsto_id 2 (-1) 0
  simpa using hrem.add hbase

/-- **Subsequence coefficient uniqueness**: along any strictly increasing subsequence `φ` on which
`a (φ m) = Θ((φ m) ^ 2 / log (φ m))`, any fit
`logRatio a (φ m) = A + B * (log (log (φ m)) / log (φ m)) + O(1 / log (φ m))` forces `A = 2` and
`B = -1`. -/
theorem eq_two_and_eq_neg_one_of_subseq_logRatio {a φ : ℕ → ℕ} {A B : ℝ}
    (hφ : StrictMono φ)
    (hΘ : (fun m : ℕ ↦ (a (φ m) : ℝ)) =Θ[atTop]
      (fun m : ℕ ↦ (φ m : ℝ) ^ 2 / Real.log (φ m : ℝ)))
    (hfit : (fun m : ℕ ↦
        logRatio a (φ m) - (A + B * (Real.log (Real.log (φ m : ℝ)) / Real.log (φ m : ℝ))))
      =O[atTop] (fun m : ℕ ↦ 1 / Real.log (φ m : ℝ))) :
    A = 2 ∧ B = -1 := by
  have hφ_top : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hdiff :
      (fun m : ℕ ↦ (2 - A) + (-1 - B) * (Real.log (Real.log (φ m : ℝ)) / Real.log (φ m : ℝ)))
        =O[atTop] (fun m : ℕ ↦ 1 / Real.log (φ m : ℝ)) :=
    (hfit.sub (isBigO_logRatio_sub_along hφ_top hΘ)).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have hzero := hdiff.trans_tendsto (tendsto_one_div_log_atTop.comp hφ_top)
  have hlim : Tendsto
      (fun m : ℕ ↦ (2 - A) + (-1 - B) * (Real.log (Real.log (φ m : ℝ)) / Real.log (φ m : ℝ)))
      atTop (nhds (2 - A)) := by
    simpa using tendsto_linear_log_terms hφ_top (2 - A) (-1 - B) 0
  have hA : A = 2 := by linarith [tendsto_nhds_unique hlim hzero]
  refine ⟨hA, ?_⟩
  by_contra hB
  have hB_pos : 0 < |-1 - B| := abs_pos.mpr (by intro h; apply hB; linarith)
  obtain ⟨C, hC⟩ := hdiff.bound
  obtain ⟨m, hm3, hm_bound, hm_gt⟩ :=
    ((hφ_top.eventually (eventually_ge_atTop 3)).and
      (hC.and ((tendsto_log_log_natCast_atTop.comp hφ_top).eventually_gt_atTop
        (max C 0 / |-1 - B|)))).exists
  have hlog_pos := log_pos_of_three_le hm3
  subst hA
  simp only [sub_self, zero_add, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_pos hlog_pos, abs_of_pos (log_log_pos_of_three_le hm3), abs_one] at hm_bound
  have hmul_le : |-1 - B| * Real.log (Real.log (φ m : ℝ)) ≤ C := by
    have := mul_le_mul_of_nonneg_right hm_bound hlog_pos.le
    field_simp [hlog_pos.ne'] at this; linarith
  have hle_div : Real.log (Real.log (φ m : ℝ)) ≤ max C 0 / |-1 - B| := by
    rw [le_div_iff₀ hB_pos, mul_comm]; exact hmul_le.trans (le_max_left C 0)
  dsimp only [Function.comp_apply] at hm_gt
  linarith

private lemma log_ak_le_of_logRatio_fit {a : ℕ → ℕ} {k : ℕ} {A B M : ℝ} (hk3 : 3 ≤ k)
    (hfit : ‖logRatio a k - (A + B * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)))‖ ≤
      M * ‖1 / Real.log (k : ℝ)‖) :
    Real.log (a k : ℝ) ≤ A * Real.log (k : ℝ) + B * Real.log (Real.log (k : ℝ)) + max M 0 := by
  have hlog_pos := log_pos_of_three_le hk3
  have hinv_pos : 0 < 1 / Real.log (k : ℝ) := one_div_pos.mpr hlog_pos
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hinv_pos.le] at hfit
  have hfit' := ((le_abs_self _).trans hfit).trans
    (mul_le_mul_of_nonneg_right (le_max_left M 0) hinv_pos.le)
  have hmul := mul_le_mul_of_nonneg_right hfit' hlog_pos.le
  rw [logRatio_def] at hmul; field_simp [hlog_pos.ne'] at hmul; linarith

/-- If along a strictly increasing subsequence `φ`, `logRatio a (φ m)` admits an asymptotic
expansion with `A < 2` or `(A = 2 ∧ B < -1)`, then `k ^ 2 / log k` is NOT `O(a k)`. -/
theorem not_sq_div_log_isBigO_of_subseq_logRatio {a φ : ℕ → ℕ} {A B : ℝ}
    (hφ : StrictMono φ)
    (hfit : (fun m : ℕ ↦
        logRatio a (φ m) - (A + B * (Real.log (Real.log (φ m : ℝ)) / Real.log (φ m : ℝ))))
      =O[atTop] (fun m : ℕ ↦ 1 / Real.log (φ m : ℝ)))
    (hAB : A < 2 ∨ (A = 2 ∧ B < -1)) :
    ¬ ((fun k : ℕ ↦ (k : ℝ) ^ 2 / Real.log (k : ℝ)) =O[atTop] (fun k : ℕ ↦ (a k : ℝ))) := by
  intro hlo_all
  have hφ_top : Tendsto φ atTop atTop := hφ.tendsto_atTop
  obtain ⟨c, hc_pos, hc_bound⟩ := (hlo_all.comp_tendsto hφ_top).exists_pos
  obtain ⟨M, hM_bound⟩ := hfit.bound
  have hineq : ∀ᶠ m in atTop,
      (2 - A) * Real.log (φ m : ℝ) + (-1 - B) * Real.log (Real.log (φ m : ℝ)) ≤
        max M 0 - Real.log (1 / c) := by
    filter_upwards [hφ_top.eventually (eventually_ge_atTop 3),
      hc_bound.bound, hM_bound] with m hm3 hm_lo hm_fit
    dsimp only [Function.comp_apply] at hm_lo
    linarith [(log_sq_div_log_lower_of_norm_bound hm3 hc_pos hm_lo).2,
      log_ak_le_of_logRatio_fit hm3 hm_fit]
  have hlhs_top : Tendsto
      (fun m : ℕ ↦ (2 - A) * Real.log (φ m : ℝ) + (-1 - B) * Real.log (Real.log (φ m : ℝ)))
      atTop atTop := by
    rcases hAB with hA | ⟨rfl, hB⟩
    · have hcoef_lim : Tendsto
          (fun m : ℕ ↦ (2 - A) + (-1 - B) * (Real.log (Real.log (φ m : ℝ)) / Real.log (φ m : ℝ)))
          atTop (nhds (2 - A)) := by
        simpa using tendsto_linear_log_terms hφ_top (2 - A) (-1 - B) 0
      have hcoef_gt := hcoef_lim.eventually (eventually_gt_nhds (by linarith : (2 - A) / 2 < 2 - A))
      refine tendsto_atTop_mono' atTop ?_
        (Tendsto.const_mul_atTop (by linarith : 0 < (2 - A) / 2)
          (tendsto_log_natCast_atTop.comp hφ_top))
      filter_upwards [hφ_top.eventually (eventually_ge_atTop 3), hcoef_gt] with m hm3 hcm
      have hlog_pos := log_pos_of_three_le hm3
      have hmul := mul_le_mul_of_nonneg_right hcm.le hlog_pos.le
      field_simp [hlog_pos.ne'] at hmul; dsimp only [Function.comp_apply]; linarith
    · simpa using Tendsto.const_mul_atTop (by linarith : 0 < -1 - B)
        (tendsto_log_log_natCast_atTop.comp hφ_top)
  obtain ⟨m, hm_le, hm_gt⟩ :=
    (hineq.and (hlhs_top.eventually_gt_atTop (max M 0 - Real.log (1 / c)))).exists
  linarith

/-- If along a strictly increasing subsequence `φ`, `logRatio a (φ m)` admits an asymptotic
expansion with `A < 2` or `(A = 2 ∧ B < -1)`, then `a` does NOT have irregular growth
`Θ(k ^ 2 / log k)`. -/
theorem not_isIrregularGrowth_of_subseq_logRatio {a φ : ℕ → ℕ} {A B : ℝ}
    (hφ : StrictMono φ)
    (hfit : (fun m : ℕ ↦
        logRatio a (φ m) - (A + B * (Real.log (Real.log (φ m : ℝ)) / Real.log (φ m : ℝ))))
      =O[atTop] (fun m : ℕ ↦ 1 / Real.log (φ m : ℝ)))
    (hAB : A < 2 ∨ (A = 2 ∧ B < -1)) :
    ¬ StanleySequence.IsIrregularGrowth a :=
  fun hirr ↦ not_sq_div_log_isBigO_of_subseq_logRatio hφ hfit hAB
    (StanleySequence.isIrregularGrowth_iff.mp hirr).2

/-- Exact nonemptiness characterization for `StanleySequence.lowerExponentGapSet`: for `a : ℕ → ℕ`,
`lowerExponentGapSet a` is nonempty if and only if `0 < a k` eventually. -/
theorem nonempty_lowerExponentGapSet_iff_eventually_pos {a : ℕ → ℕ} :
    (StanleySequence.lowerExponentGapSet a).Nonempty ↔ ∀ᶠ k in atTop, 0 < a k := by
  refine ⟨?_, fun ha ↦ ⟨2, StanleySequence.mem_lowerExponentGapSet_iff.mpr ?_⟩⟩
  · rintro ⟨δ, hδ⟩
    obtain ⟨_, hO⟩ := StanleySequence.mem_lowerExponentGapSet_iff.mp hδ
    obtain ⟨c, hc_pos, hbound⟩ := hO.exists_pos
    filter_upwards [eventually_ge_atTop 1, hbound.bound] with k hk1 hle
    exact (log_rpow_lower_of_norm_bound hk1 hc_pos hle).1
  · refine ⟨by norm_num, IsBigO.of_bound 1 ?_⟩
    filter_upwards [ha] with k hk
    have ha1 : (1 : ℝ) ≤ (a k : ℝ) := by exact_mod_cast hk
    rw [show (2 : ℝ) - 2 = 0 by ring, Real.rpow_zero, Real.norm_eq_abs, abs_one,
      Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact ha1

/-- Lower bound on `StanleySequence.criticalLowerGap` from a subsequence log-ratio fit: if
`0 < a k` eventually and along a strictly increasing subsequence `φ`, `logRatio a (φ m)` satisfies
`logRatio a (φ m) - (A + B * (log (log (φ m)) / log (φ m))) = O(1 / log (φ m))`, then
`2 - A ≤ StanleySequence.criticalLowerGap a`. -/
theorem two_sub_le_criticalLowerGap_of_subseq_logRatio {a φ : ℕ → ℕ} {A B : ℝ}
    (hφ : StrictMono φ) (ha : ∀ᶠ k in atTop, 0 < a k)
    (hfit : (fun m : ℕ ↦
        logRatio a (φ m) - (A + B * (Real.log (Real.log (φ m : ℝ)) / Real.log (φ m : ℝ))))
      =O[atTop] (fun m : ℕ ↦ 1 / Real.log (φ m : ℝ))) :
    2 - A ≤ StanleySequence.criticalLowerGap a := by
  rw [StanleySequence.criticalLowerGap_def]
  refine le_csInf (nonempty_lowerExponentGapSet_iff_eventually_pos.mpr ha) fun δ hδ ↦ ?_
  have hφ_top : Tendsto φ atTop atTop := hφ.tendsto_atTop
  obtain ⟨c, hc_pos, hc_bound⟩ :=
    ((StanleySequence.mem_lowerExponentGapSet_iff.mp hδ).2.comp_tendsto hφ_top).exists_pos
  obtain ⟨M, hM_bound⟩ := hfit.bound
  by_contra hlt
  have hlim := tendsto_linear_log_terms hφ_top ((2 - A) - δ) (-B) (-(max M 0 - Real.log (1 / c)))
  obtain ⟨m, hm3, hm_lo, hm_fit, hm_gt⟩ :=
    ((hφ_top.eventually (eventually_ge_atTop 3)).and
      (hc_bound.bound.and (hM_bound.and
        (hlim.eventually (eventually_gt_nhds (by linarith : 0 < (2 - A) - δ)))))).exists
  dsimp only [Function.comp_apply] at hm_lo
  have hlog_pos := log_pos_of_three_le hm3
  have hlog_lower := (log_rpow_lower_of_norm_bound (by omega : 1 ≤ φ m) hc_pos hm_lo).2
  have hlog_upper := log_ak_le_of_logRatio_fit hm3 hm_fit
  have hmul := mul_pos hm_gt hlog_pos
  field_simp [hlog_pos.ne'] at hmul; linarith

end RegressionAsymptotics

/-! ### Ordinary Least-Squares Regression and `R²` -/

section OrdinaryLeastSquares

/-- Arithmetic sample mean `(∑ i, y i) / m` of `y : Fin m → ℝ`. -/
noncomputable def sampleMean {m : ℕ} (y : Fin m → ℝ) : ℝ := (∑ i : Fin m, y i) / (m : ℝ)

/-- Definitional unfolding of `sampleMean`. -/
theorem sampleMean_def {m : ℕ} (y : Fin m → ℝ) : sampleMean y = (∑ i : Fin m, y i) / (m : ℝ) := by
  rfl

/-- Total sum of squares `∑ i, (y i - sampleMean y) ^ 2`. -/
noncomputable def ssTot {m : ℕ} (y : Fin m → ℝ) : ℝ := ∑ i : Fin m, (y i - sampleMean y) ^ 2

/-- Definitional unfolding of `ssTot`. -/
theorem ssTot_def {m : ℕ} (y : Fin m → ℝ) : ssTot y = ∑ i : Fin m, (y i - sampleMean y) ^ 2 := by
  rfl

/-- Residual sum of squares `∑ i, (y i - yPred i) ^ 2`. -/
noncomputable def ssRes {m : ℕ} (y yPred : Fin m → ℝ) : ℝ := ∑ i : Fin m, (y i - yPred i) ^ 2

/-- Definitional unfolding of `ssRes`. -/
theorem ssRes_def {m : ℕ} (y yPred : Fin m → ℝ) :
    ssRes y yPred = ∑ i : Fin m, (y i - yPred i) ^ 2 := by rfl

/-- Coefficient of determination `R²`: `1` when `ssTot y = 0` and `1 - ssRes y yPred / ssTot y`
otherwise. -/
noncomputable def rSquared {m : ℕ} (y yPred : Fin m → ℝ) : ℝ :=
  if ssTot y = 0 then 1 else 1 - ssRes y yPred / ssTot y

/-- Definitional unfolding of `rSquared`. -/
theorem rSquared_def {m : ℕ} (y yPred : Fin m → ℝ) :
    rSquared y yPred = if ssTot y = 0 then 1 else 1 - ssRes y yPred / ssTot y := by rfl

/-- Predicted regression vector `i ↦ regressionAnsatz A B C (ks i)` at sample indices `ks`. -/
noncomputable def ansatzVec {m : ℕ} (ks : Fin m → ℕ) (A B C : ℝ) : Fin m → ℝ :=
  fun i ↦ regressionAnsatz A B C (ks i)

/-- Definitional unfolding of `ansatzVec`. -/
theorem ansatzVec_def {m : ℕ} (ks : Fin m → ℕ) (A B C : ℝ) :
    ansatzVec ks A B C = fun i ↦ regressionAnsatz A B C (ks i) := by rfl

/-- Coordinatewise evaluation of `ansatzVec`. -/
@[simp, grind =]
theorem ansatzVec_apply {m : ℕ} (ks : Fin m → ℕ) (A B C : ℝ) (i : Fin m) :
    ansatzVec ks A B C i = regressionAnsatz A B C (ks i) := by rfl

/-- `ssTot y` is nonnegative for every `y : Fin m → ℝ`. -/
theorem ssTot_nonneg {m : ℕ} (y : Fin m → ℝ) : 0 ≤ ssTot y := by
  rw [ssTot_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `ssRes y yPred` is nonnegative for all `y yPred : Fin m → ℝ`. -/
theorem ssRes_nonneg {m : ℕ} (y yPred : Fin m → ℝ) : 0 ≤ ssRes y yPred := by
  rw [ssRes_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `ssRes y y = 0`. -/
@[simp, grind =]
theorem ssRes_self {m : ℕ} (y : Fin m → ℝ) : ssRes y y = 0 := by simp [ssRes_def]

/-- `ssRes y yPred = 0` if and only if `yPred = y`. -/
@[simp, grind =]
theorem ssRes_eq_zero_iff {m : ℕ} {y yPred : Fin m → ℝ} : ssRes y yPred = 0 ↔ yPred = y := by
  rw [ssRes_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h _ _ ↦ by simp [h]⟩
  linarith [sq_eq_zero_iff.mp (h i (Finset.mem_univ i))]

/-- `ssTot y = 0` if and only if every coordinate of `y` equals `sampleMean y`. -/
theorem ssTot_eq_zero_iff {m : ℕ} {y : Fin m → ℝ} :
    ssTot y = 0 ↔ ∀ i : Fin m, y i = sampleMean y := by
  rw [ssTot_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by simp [h i]⟩
  linarith [sq_eq_zero_iff.mp (h i (Finset.mem_univ i))]

/-- Exact prediction achieves `rSquared y y = 1`. -/
@[simp, grind =]
theorem rSquared_self {m : ℕ} (y : Fin m → ℝ) : rSquared y y = 1 := by simp [rSquared_def]

/-- For all `y yPred : Fin m → ℝ`, `rSquared y yPred ≤ 1`. -/
theorem rSquared_le_one {m : ℕ} (y yPred : Fin m → ℝ) : rSquared y yPred ≤ 1 := by
  rw [rSquared_def]
  split_ifs with h0
  · exact le_rfl
  · linarith [div_nonneg (ssRes_nonneg y yPred) (lt_of_le_of_ne (ssTot_nonneg y) (Ne.symm h0)).le]

/-- When `ssTot y ≠ 0`, `rSquared y yPred = 1` if and only if `yPred = y`. -/
theorem rSquared_eq_one_iff {m : ℕ} {y yPred : Fin m → ℝ} (h : ssTot y ≠ 0) :
    rSquared y yPred = 1 ↔ yPred = y := by
  simp only [rSquared_def, h, ↓reduceIte, sub_eq_self, div_eq_zero_iff, or_false]
  exact ssRes_eq_zero_iff

/-- Smaller residual sum of squares implies larger (or equal) `rSquared`. -/
theorem rSquared_le_rSquared_of_ssRes_le {m : ℕ} {y yPred₁ yPred₂ : Fin m → ℝ}
    (hle : ssRes y yPred₂ ≤ ssRes y yPred₁) : rSquared y yPred₁ ≤ rSquared y yPred₂ := by
  rw [rSquared_def, rSquared_def]
  split_ifs with h0
  · exact le_rfl
  · linarith [div_le_div_of_nonneg_right hle (lt_of_le_of_ne (ssTot_nonneg y) (Ne.symm h0)).le]

/-- When `ssTot y ≠ 0`, `rSquared y yPred₁ ≤ rSquared y yPred₂` is equivalent to
`ssRes y yPred₂ ≤ ssRes y yPred₁`. -/
theorem rSquared_le_rSquared_iff_ssRes_le {m : ℕ} {y yPred₁ yPred₂ : Fin m → ℝ}
    (h : ssTot y ≠ 0) :
    rSquared y yPred₁ ≤ rSquared y yPred₂ ↔ ssRes y yPred₂ ≤ ssRes y yPred₁ := by
  refine ⟨fun hr ↦ ?_, rSquared_le_rSquared_of_ssRes_le⟩
  have hpos : 0 < ssTot y := lt_of_le_of_ne (ssTot_nonneg y) (Ne.symm h)
  simp only [rSquared_def, h, ↓reduceIte] at hr
  exact (div_le_div_iff_of_pos_right hpos).mp (by linarith)

private lemma norm_sq_toLp_sub_eq_ssRes {m : ℕ} (u v : Fin m → ℝ) :
    ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ ^ 2 = ssRes u v := by
  rw [EuclideanSpace.norm_sq_eq, ssRes_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma exists_mem_span_norm_sq_le {m : ℕ} {s : Set (EuclideanSpace ℝ (Fin m))}
    (hs : s.Finite) (z : EuclideanSpace ℝ (Fin m)) :
    ∃ p ∈ Submodule.span ℝ s, ∀ w ∈ Submodule.span ℝ s, ‖z - p‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ s
  have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ hs
  let p : EuclideanSpace ℝ (Fin m) := U.starProjection z
  have hp_mem : p ∈ U := Submodule.starProjection_apply_mem U z
  refine ⟨p, hp_mem, fun w hw ↦ ?_⟩
  have horth := Submodule.starProjection_inner_eq_zero z (p - w) (U.sub_mem hp_mem hw)
  rw [show z - w = (z - p) + (p - w) by abel, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real horth]
  nlinarith

/-- **Existence of global 3-parameter free-`A` ordinary least-squares minimizers**: for every
`ks : Fin m → ℕ` and `y : Fin m → ℝ`, there exist `(A, B, C)` globally minimizing
`ssRes y (ansatzVec ks A' B' C')`, constructed via `Submodule.starProjection` in
`EuclideanSpace ℝ (Fin m)`. -/
theorem exists_ols_minimizer_freeA {m : ℕ} (ks : Fin m → ℕ) (y : Fin m → ℝ) :
    ∃ A B C : ℝ, ∀ A' B' C' : ℝ,
      ssRes y (ansatzVec ks A B C) ≤ ssRes y (ansatzVec ks A' B' C') := by
  let v₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let v₁ : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun i ↦ Real.log (Real.log (ks i : ℝ)) / Real.log (ks i : ℝ))
  let v₂ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ 1 / Real.log (ks i : ℝ))
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ {v₀, v₁, v₂}
  obtain ⟨p, hp_mem, hp_min⟩ := exists_mem_span_norm_sq_le (s := {v₀, v₁, v₂}) (by simp)
    (WithLp.toLp 2 y)
  rw [Submodule.mem_span_insert] at hp_mem
  obtain ⟨A, z, hz_mem, hp_eq⟩ := hp_mem
  rw [Submodule.mem_span_pair] at hz_mem
  obtain ⟨B, C, rfl⟩ := hz_mem
  have hansatz_eq : ∀ a b c : ℝ,
      WithLp.toLp 2 (ansatzVec ks a b c) = a • v₀ + (b • v₁ + c • v₂) := fun a b c ↦ by
    ext i; simp [v₀, v₁, v₂, regressionAnsatz_def, add_assoc]
  refine ⟨A, B, C, fun A' B' C' ↦ ?_⟩
  have hw_mem : A' • v₀ + (B' • v₁ + C' • v₂) ∈ U :=
    U.add_mem (U.smul_mem A' (Submodule.subset_span (by simp)))
      (U.add_mem (U.smul_mem B' (Submodule.subset_span (by simp)))
        (U.smul_mem C' (Submodule.subset_span (by simp))))
  have hsq := hp_min _ hw_mem
  rwa [hp_eq, ← hansatz_eq A B C, norm_sq_toLp_sub_eq_ssRes,
    ← hansatz_eq A' B' C', norm_sq_toLp_sub_eq_ssRes] at hsq

/-- **Existence of 2-parameter fixed-`A₀` ordinary least-squares minimizers**: for every fixed
intercept `A₀ : ℝ`, `ks : Fin m → ℕ`, and `y : Fin m → ℝ`, there exist `(B, C)` globally
minimizing `ssRes y (ansatzVec ks A₀ B' C')`, constructed via `Submodule.starProjection`. -/
theorem exists_ols_minimizer_fixedA {m : ℕ} (ks : Fin m → ℕ) (y : Fin m → ℝ) (A₀ : ℝ) :
    ∃ B C : ℝ, ∀ B' C' : ℝ,
      ssRes y (ansatzVec ks A₀ B C) ≤ ssRes y (ansatzVec ks A₀ B' C') := by
  let v₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let v₁ : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun i ↦ Real.log (Real.log (ks i : ℝ)) / Real.log (ks i : ℝ))
  let v₂ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ 1 / Real.log (ks i : ℝ))
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ {v₁, v₂}
  let yShift : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 y - A₀ • v₀
  obtain ⟨p, hp_mem, hp_min⟩ := exists_mem_span_norm_sq_le (s := {v₁, v₂}) (by simp) yShift
  rw [Submodule.mem_span_pair] at hp_mem
  obtain ⟨B, C, hp_eq⟩ := hp_mem
  have hdiff_eq : ∀ b c : ℝ,
      WithLp.toLp 2 y - WithLp.toLp 2 (ansatzVec ks A₀ b c) = yShift - (b • v₁ + c • v₂) :=
    fun b c ↦ by ext i; simp [yShift, v₀, v₁, v₂, regressionAnsatz_def]; ring
  refine ⟨B, C, fun B' C' ↦ ?_⟩
  have hw_mem : B' • v₁ + C' • v₂ ∈ U :=
    U.add_mem (U.smul_mem B' (Submodule.subset_span (by simp)))
      (U.smul_mem C' (Submodule.subset_span (by simp)))
  have hsq := hp_min _ hw_mem
  rwa [← hp_eq, ← hdiff_eq B C, norm_sq_toLp_sub_eq_ssRes,
    ← hdiff_eq B' C', norm_sq_toLp_sub_eq_ssRes] at hsq

/-- Any global 3-parameter free-`A` least-squares minimizer `(A, B, C)` satisfies
`0 ≤ rSquared y (ansatzVec ks A B C)`. -/
theorem nonneg_rSquared_of_ols_minimizer_freeA {m : ℕ} (ks : Fin m → ℕ) (y : Fin m → ℝ)
    {A B C : ℝ}
    (hopt : ∀ A' B' C' : ℝ,
      ssRes y (ansatzVec ks A B C) ≤ ssRes y (ansatzVec ks A' B' C')) :
    0 ≤ rSquared y (ansatzVec ks A B C) := by
  have hle : ssRes y (ansatzVec ks A B C) ≤ ssTot y :=
    (hopt (sampleMean y) 0 0).trans_eq (by simp [ssRes_def, ssTot_def, regressionAnsatz_def])
  rw [rSquared_def]
  split_ifs with h0
  · exact zero_le_one
  · linarith [(div_le_one (lt_of_le_of_ne (ssTot_nonneg y) (Ne.symm h0))).mpr hle]

/-- **Dominance of optimal free-`A` `R²` over any fixed-`A₀` fit**: if `(A, B, C)` is a global
3-parameter OLS minimizer, then for every `A₀ B₀ C₀ : ℝ`,
`rSquared y (ansatzVec ks A₀ B₀ C₀) ≤ rSquared y (ansatzVec ks A B C)`. -/
theorem rSquared_fixedA_le_opt_freeA {m : ℕ} (ks : Fin m → ℕ) (y : Fin m → ℝ) {A B C : ℝ}
    (hopt : ∀ A' B' C' : ℝ,
      ssRes y (ansatzVec ks A B C) ≤ ssRes y (ansatzVec ks A' B' C'))
    (A₀ B₀ C₀ : ℝ) :
    rSquared y (ansatzVec ks A₀ B₀ C₀) ≤ rSquared y (ansatzVec ks A B C) :=
  rSquared_le_rSquared_of_ssRes_le (hopt A₀ B₀ C₀)

/-- Combined existence and `R²`-comparison theorem for `fit_model`: there exist a global
3-parameter OLS minimizer `(A, B, C)` and a fixed-`A₀` OLS minimizer `(B₀, C₀)` satisfying
`0 ≤ rSquared y (ansatzVec ks A B C)` and
`rSquared y (ansatzVec ks A₀ B₀ C₀) ≤ rSquared y (ansatzVec ks A B C) ≤ 1`. -/
theorem exists_ols_freeA_and_fixedA_rSquared_bounds {m : ℕ} (ks : Fin m → ℕ) (y : Fin m → ℝ)
    (A₀ : ℝ) :
    ∃ (A B C B₀ C₀ : ℝ),
      (∀ A' B' C' : ℝ, ssRes y (ansatzVec ks A B C) ≤ ssRes y (ansatzVec ks A' B' C')) ∧
      (∀ B' C' : ℝ, ssRes y (ansatzVec ks A₀ B₀ C₀) ≤ ssRes y (ansatzVec ks A₀ B' C')) ∧
      0 ≤ rSquared y (ansatzVec ks A B C) ∧
      rSquared y (ansatzVec ks A₀ B₀ C₀) ≤ rSquared y (ansatzVec ks A B C) ∧
      rSquared y (ansatzVec ks A B C) ≤ 1 := by
  obtain ⟨A, B, C, hfree⟩ := exists_ols_minimizer_freeA ks y
  obtain ⟨B₀, C₀, hfixed⟩ := exists_ols_minimizer_fixedA ks y A₀
  exact ⟨A, B, C, B₀, C₀, hfree, hfixed, nonneg_rSquared_of_ols_minimizer_freeA ks y hfree,
    rSquared_fixedA_le_opt_freeA ks y hfree A₀ B₀ C₀, rSquared_le_one y (ansatzVec ks A B C)⟩

end OrdinaryLeastSquares

/-! ### Section 4.1: Direct-Deviation Plot `f(k)` and Linear Trough Drift -/

section DirectDeviation

/-- Direct logarithmic deviation `f(k) := log a_k - 2 * log k + log (log k)` measuring departure
from the irregular Stanley benchmark `k ^ 2 / log k`. -/
noncomputable def directDeviation (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  Real.log (a k : ℝ) - 2 * Real.log (k : ℝ) + Real.log (Real.log (k : ℝ))

/-- Definitional unfolding of `directDeviation`. -/
theorem directDeviation_def (a : ℕ → ℕ) (k : ℕ) :
    directDeviation a k =
      Real.log (a k : ℝ) - 2 * Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) := by rfl

/-- Relation between `directDeviation` and the normalized `logRatio` residual for `3 ≤ k`
(where `1 < log k`, guarding both `log (log k)` and division by `log k`). -/
theorem directDeviation_eq_mul_logRatio {a : ℕ → ℕ} {k : ℕ} (hk : 3 ≤ k) :
    directDeviation a k =
      Real.log (k : ℝ) *
        (logRatio a k - (2 - Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))) := by
  have hlog_pos := log_pos_of_three_le hk
  rw [directDeviation_def, logRatio_def]; field_simp [hlog_pos.ne']; ring

/-- Exponential identity `exp (directDeviation a k) = a_k / (k ^ 2 / log k)` for `3 ≤ k` and
`0 < a k`. -/
theorem exp_directDeviation {a : ℕ → ℕ} {k : ℕ} (hk : 3 ≤ k) (ha : 0 < a k) :
    Real.exp (directDeviation a k) = (a k : ℝ) / ((k : ℝ) ^ 2 / Real.log (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog_pos := log_pos_of_three_le hk
  have h2log : 2 * Real.log (k : ℝ) = Real.log ((k : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
  rw [directDeviation_def, h2log, Real.exp_add, Real.exp_sub,
    Real.exp_log (Nat.cast_pos.mpr ha), Real.exp_log (pow_pos hk_pos 2), Real.exp_log hlog_pos]
  field_simp [(pow_pos hk_pos 2).ne', hlog_pos.ne']

/-- Upper-bound characterization of `directDeviation a k ≤ M` for `3 ≤ k` and `0 < a k`. -/
theorem directDeviation_le_iff {a : ℕ → ℕ} {k : ℕ} {M : ℝ} (hk : 3 ≤ k) (ha : 0 < a k) :
    directDeviation a k ≤ M ↔ (a k : ℝ) ≤ Real.exp M * ((k : ℝ) ^ 2 / Real.log (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog_pos := log_pos_of_three_le hk
  rw [← Real.exp_le_exp, exp_directDeviation hk ha, div_le_iff₀ (by positivity)]

/-- Lower-bound characterization of `m ≤ directDeviation a k` for `3 ≤ k` and `0 < a k`. -/
theorem le_directDeviation_iff {a : ℕ → ℕ} {k : ℕ} {m : ℝ} (hk : 3 ≤ k) (ha : 0 < a k) :
    m ≤ directDeviation a k ↔ Real.exp m * ((k : ℝ) ^ 2 / Real.log (k : ℝ)) ≤ (a k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog_pos := log_pos_of_three_le hk
  rw [← Real.exp_le_exp, exp_directDeviation hk ha, le_div_iff₀ (by positivity)]

/-- Two-sided characterization of `|directDeviation a k| ≤ M` for `3 ≤ k` and `0 < a k`. -/
theorem abs_directDeviation_le_iff {a : ℕ → ℕ} {k : ℕ} {M : ℝ} (hk : 3 ≤ k) (ha : 0 < a k) :
    |directDeviation a k| ≤ M ↔
      Real.exp (-M) * ((k : ℝ) ^ 2 / Real.log (k : ℝ)) ≤ (a k : ℝ) ∧
        (a k : ℝ) ≤ Real.exp M * ((k : ℝ) ^ 2 / Real.log (k : ℝ)) := by
  rw [abs_le, le_directDeviation_iff hk ha, directDeviation_le_iff hk ha]

/-- **Horizontal upper-bound characterization**: for `0 < a k` eventually,
`a k = O(k ^ 2 / log k)` if and only if `directDeviation a k` is eventually bounded above. -/
theorem isBigO_sq_div_log_iff_eventually_directDeviation_le {a : ℕ → ℕ}
    (ha : ∀ᶠ k in atTop, 0 < a k) :
    ((fun k : ℕ ↦ (a k : ℝ)) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ 2 / Real.log (k : ℝ))) ↔
      ∃ M : ℝ, ∀ᶠ k in atTop, directDeviation a k ≤ M := by
  refine ⟨fun hO ↦ ?_, fun ⟨M, hM⟩ ↦ IsBigO.of_bound (Real.exp M) ?_⟩
  · obtain ⟨C, hC_pos, hbound⟩ := hO.exists_pos
    refine ⟨Real.log C, ?_⟩
    filter_upwards [eventually_ge_atTop 3, ha, hbound.bound] with k hk3 hk_pos hle
    have hlog_pos := log_pos_of_three_le hk3
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hle
    rwa [directDeviation_le_iff hk3 hk_pos, Real.exp_log hC_pos]
  · filter_upwards [eventually_ge_atTop 3, ha, hM] with k hk3 hk_pos hle
    have hlog_pos := log_pos_of_three_le hk3
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact (directDeviation_le_iff hk3 hk_pos).mp hle

/-- **Horizontal lower-bound characterization**: `k ^ 2 / log k = O(a k)` if and only if
`0 < a k` eventually and `directDeviation a k` is eventually bounded below. -/
theorem sq_div_log_isBigO_iff_eventually_le_directDeviation {a : ℕ → ℕ} :
    ((fun k : ℕ ↦ (k : ℝ) ^ 2 / Real.log (k : ℝ)) =O[atTop] (fun k : ℕ ↦ (a k : ℝ))) ↔
      (∀ᶠ k in atTop, 0 < a k) ∧ ∃ m : ℝ, ∀ᶠ k in atTop, m ≤ directDeviation a k := by
  refine ⟨fun hO ↦ ?_, fun ⟨ha, m, hm⟩ ↦ IsBigO.of_bound (Real.exp (-m)) ?_⟩
  · have ha := eventually_pos_of_sq_div_log_isBigO hO
    obtain ⟨C, hC_pos, hbound⟩ := hO.exists_pos
    refine ⟨ha, Real.log (1 / C), ?_⟩
    filter_upwards [eventually_ge_atTop 3, ha, hbound.bound] with k hk3 hk_pos hle
    have hlog_pos := log_pos_of_three_le hk3
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hle
    rw [le_directDeviation_iff hk3 hk_pos, Real.exp_log (one_div_pos.mpr hC_pos),
      one_div_mul_eq_div, div_le_iff₀ hC_pos]; linarith
  · filter_upwards [eventually_ge_atTop 3, ha, hm] with k hk3 hk_pos hle
    have hlog_pos := log_pos_of_three_le hk3
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hexp := mul_le_mul_of_nonneg_left ((le_directDeviation_iff hk3 hk_pos).mp hle)
      (Real.exp_pos (-m)).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hexp

/-- **Direct-plot characterization of irregular growth**: for `0 < a k` eventually,
`StanleySequence.IsIrregularGrowth a` holds if and only if `|directDeviation a k|` is eventually
bounded. -/
theorem isIrregularGrowth_iff_eventually_abs_directDeviation_le {a : ℕ → ℕ}
    (ha : ∀ᶠ k in atTop, 0 < a k) :
    StanleySequence.IsIrregularGrowth a ↔
      ∃ M : ℝ, ∀ᶠ k in atTop, |directDeviation a k| ≤ M := by
  rw [StanleySequence.isIrregularGrowth_iff, IsTheta,
    isBigO_sq_div_log_iff_eventually_directDeviation_le ha,
    sq_div_log_isBigO_iff_eventually_le_directDeviation]
  refine ⟨fun ⟨⟨M₁, h₁⟩, _, ⟨m₂, h₂⟩⟩ ↦ ⟨max |M₁| |m₂|, ?_⟩,
    fun ⟨M, hM⟩ ↦ ⟨⟨M, ?_⟩, ha, ⟨-M, ?_⟩⟩⟩
  · filter_upwards [h₁, h₂] with k hk₁ hk₂ using abs_le_max_abs hk₂ hk₁
  · filter_upwards [hM] with k hk using (abs_le.mp hk).2
  · filter_upwards [hM] with k hk using (abs_le.mp hk).1

/-- Equivalence between `StanleySequence.IsIrregularGrowth a` and the normalized `logRatio`
asymptotic expansion with `(A, B) = (2, -1)` under `0 < a k` eventually. -/
theorem isIrregularGrowth_iff_isBigO_logRatio_sub {a : ℕ → ℕ} (ha : ∀ᶠ k in atTop, 0 < a k) :
    StanleySequence.IsIrregularGrowth a ↔
      (fun k : ℕ ↦ logRatio a k - (2 - Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)))
        =O[atTop] (fun k : ℕ ↦ 1 / Real.log (k : ℝ)) := by
  refine ⟨isBigO_logRatio_sub_of_isIrregularGrowth, fun hO ↦ ?_⟩
  rw [isIrregularGrowth_iff_eventually_abs_directDeviation_le ha]
  obtain ⟨M, hM⟩ := hO.bound
  refine ⟨max M 0, ?_⟩
  filter_upwards [eventually_ge_atTop 3, hM] with k hk3 hk_bound
  have hlog_pos := log_pos_of_three_le hk3
  have hinv_pos : 0 < 1 / Real.log (k : ℝ) := one_div_pos.mpr hlog_pos
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hinv_pos.le] at hk_bound
  have hk_bound' := hk_bound.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) hinv_pos.le)
  rw [directDeviation_eq_mul_logRatio hk3, abs_mul, abs_of_pos hlog_pos]
  calc Real.log (k : ℝ) * |logRatio a k - (2 - Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))|
      ≤ Real.log (k : ℝ) * (max M 0 * (1 / Real.log (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hk_bound' hlog_pos.le
    _ = max M 0 := by field_simp [hlog_pos.ne']

/-- **Slanted lower-envelope bound**: if `0 ≤ η`, `0 < a k` eventually, and `directDeviation a k`
lies eventually above `-η * log k + c`, then every `δ > η` belongs to
`StanleySequence.lowerExponentGapSet a` and `StanleySequence.criticalLowerGap a ≤ η`. -/
theorem criticalLowerGap_le_of_linear_lower_directDeviation {a : ℕ → ℕ} {η c : ℝ}
    (hη : 0 ≤ η) (ha : ∀ᶠ k in atTop, 0 < a k)
    (hlo : ∀ᶠ k : ℕ in atTop, -η * Real.log (k : ℝ) + c ≤ directDeviation a k) :
    (∀ δ : ℝ, η < δ → δ ∈ StanleySequence.lowerExponentGapSet a) ∧
      (StanleySequence.lowerExponentGapSet a).Nonempty ∧
      StanleySequence.criticalLowerGap a ≤ η := by
  have hmem : ∀ δ : ℝ, η < δ → δ ∈ StanleySequence.lowerExponentGapSet a := by
    intro δ hδ
    rw [StanleySequence.mem_lowerExponentGapSet_iff]
    refine ⟨hη.trans_lt hδ, IsBigO.of_bound (Real.exp (-c)) ?_⟩
    have hloglog_lt : ∀ᶠ k : ℕ in atTop,
        Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < δ - η :=
      tendsto_log_log_div_log_atTop.eventually (eventually_lt_nhds (sub_pos.mpr hδ))
    filter_upwards [eventually_ge_atTop 3, ha, hlo, hloglog_lt] with k hk3 hk_pos hk_lo hk_ll
    have hk_real_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hll_mul := (div_le_iff₀ (log_pos_of_three_le hk3)).mp hk_ll.le
    rw [directDeviation_def] at hk_lo
    have hexp := Real.exp_le_exp.mpr
      (by linarith : (2 - δ) * Real.log (k : ℝ) + c ≤ Real.log (a k : ℝ))
    rw [Real.exp_add, Real.exp_log (Nat.cast_pos.mpr hk_pos), mul_comm (2 - δ),
      ← Real.rpow_def_of_pos hk_real_pos] at hexp
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hk_real_pos (2 - δ)).le,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hmul := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-c)).le
    have hcancel : Real.exp (-c) * ((k : ℝ) ^ (2 - δ) * Real.exp c) = (k : ℝ) ^ (2 - δ) := by
      calc Real.exp (-c) * ((k : ℝ) ^ (2 - δ) * Real.exp c)
          = (Real.exp (-c) * Real.exp c) * (k : ℝ) ^ (2 - δ) := by ring
        _ = (k : ℝ) ^ (2 - δ) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  refine ⟨hmem, ⟨η + 1, hmem (η + 1) (by linarith)⟩, ?_⟩
  by_contra hgt
  have hlt : η < StanleySequence.criticalLowerGap a := not_le.mp hgt
  have hle := csInf_le (StanleySequence.bddBelow_lowerExponentGapSet a)
    (hmem ((η + StanleySequence.criticalLowerGap a) / 2) (by linarith))
  rw [← StanleySequence.criticalLowerGap_def] at hle; linarith

/-- **Subsequence linear trough-drift lower bound**: if `0 < a k` eventually and along a strictly
increasing trough subsequence `φ`, `directDeviation a (φ m) ≤ -η * log (φ m) + c` with `0 < η`,
then `¬ StanleySequence.IsIrregularGrowth a` and `η ≤ StanleySequence.criticalLowerGap a`. -/
theorem le_criticalLowerGap_of_subseq_linear_upper_directDeviation {a φ : ℕ → ℕ} {η c : ℝ}
    (hφ : StrictMono φ) (hη : 0 < η) (ha : ∀ᶠ k in atTop, 0 < a k)
    (hhi : ∀ᶠ m in atTop, directDeviation a (φ m) ≤ -η * Real.log (φ m : ℝ) + c) :
    ¬ StanleySequence.IsIrregularGrowth a ∧ η ≤ StanleySequence.criticalLowerGap a := by
  have hgap : η ≤ StanleySequence.criticalLowerGap a := by
    rw [StanleySequence.criticalLowerGap_def]
    refine le_csInf (nonempty_lowerExponentGapSet_iff_eventually_pos.mpr ha) fun δ hδ ↦ ?_
    have hφ_top : Tendsto φ atTop atTop := hφ.tendsto_atTop
    obtain ⟨C, hC_pos, hbound⟩ :=
      ((StanleySequence.mem_lowerExponentGapSet_iff.mp hδ).2.comp_tendsto hφ_top).exists_pos
    by_contra hlt
    have hlin : Tendsto (fun m : ℕ ↦ (η - δ) * Real.log (φ m : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith : 0 < η - δ) (tendsto_log_natCast_atTop.comp hφ_top)
    obtain ⟨m, hm3, hm_lo, hm_hi, hm_gt⟩ :=
      ((hφ_top.eventually (eventually_ge_atTop 3)).and
        (hbound.bound.and (hhi.and (hlin.eventually_gt_atTop (c - Real.log (1 / C)))))).exists
    dsimp only [Function.comp_apply] at hm_lo
    have hlog_lower := (log_rpow_lower_of_norm_bound (by omega : 1 ≤ φ m) hC_pos hm_lo).2
    have hll_pos := log_log_pos_of_three_le hm3
    rw [directDeviation_def] at hm_hi; linarith
  exact ⟨StanleySequence.not_isIrregularGrowth_of_criticalLowerGap_pos (hη.trans_le hgap), hgap⟩

/-- **Exact critical lower gap from two-sided direct-deviation bounds**: if `0 < a k` eventually,
`directDeviation a k ≤ M` eventually, `-η * log k + c₁ ≤ directDeviation a k` eventually, and
along a strictly increasing subsequence `φ`, `directDeviation a (φ m) ≤ -η * log (φ m) + c₂` for
`0 < η`, then `a k = O(k ^ 2 / log k)`, `¬ StanleySequence.IsIrregularGrowth a`,
`lowerExponentGapSet a` is nonempty, and `StanleySequence.criticalLowerGap a = η`. -/
theorem criticalLowerGap_eq_of_two_sided_directDeviation {a φ : ℕ → ℕ} {η M c₁ c₂ : ℝ}
    (hφ : StrictMono φ) (hη : 0 < η) (ha : ∀ᶠ k in atTop, 0 < a k)
    (hup : ∀ᶠ k in atTop, directDeviation a k ≤ M)
    (hlo : ∀ᶠ k : ℕ in atTop, -η * Real.log (k : ℝ) + c₁ ≤ directDeviation a k)
    (htrough : ∀ᶠ m in atTop, directDeviation a (φ m) ≤ -η * Real.log (φ m : ℝ) + c₂) :
    ((fun k : ℕ ↦ (a k : ℝ)) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ 2 / Real.log (k : ℝ))) ∧
      ¬ StanleySequence.IsIrregularGrowth a ∧
      (StanleySequence.lowerExponentGapSet a).Nonempty ∧
      StanleySequence.criticalLowerGap a = η := by
  have hO := (isBigO_sq_div_log_iff_eventually_directDeviation_le ha).mpr ⟨M, hup⟩
  obtain ⟨_, hne, hgap_le⟩ := criticalLowerGap_le_of_linear_lower_directDeviation hη.le ha hlo
  obtain ⟨hnot_irr, hle_gap⟩ :=
    le_criticalLowerGap_of_subseq_linear_upper_directDeviation hφ hη ha htrough
  exact ⟨hO, hnot_irr, hne, le_antisymm hgap_le hle_gap⟩

/-- The empirical trough-drift slope `1 / 10` (`0.1`) lies strictly below the regular Stanley
exponent gap `2 - log 3 / log 2` (since `3 ^ 10 = 59049 < 524288 = 2 ^ 19`). -/
theorem one_tenth_lt_two_sub_log_three_div_log_two :
    (1 / 10 : ℝ) < 2 - Real.log 3 / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hiff : Real.log 3 / Real.log 2 < 19 / 10 ↔
      (1 / 10 : ℝ) < 2 - Real.log 3 / Real.log 2 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [← hiff, div_lt_div_iff₀ hlog2_pos (by norm_num)]
  have h10 : Real.log 3 * 10 = Real.log ((3 : ℝ) ^ (10 : ℕ)) := by rw [Real.log_pow]; ring
  have h19 : 19 * Real.log 2 = Real.log ((2 : ℝ) ^ (19 : ℕ)) := by rw [Real.log_pow]; ring
  rw [h10, h19]
  exact Real.log_lt_log (by positivity) (by norm_num)

/-- Direct-plot sufficient condition for `StanleySequence.SothanaphanFourConjecture`: if
`StanleySequence.twoSeed 4` satisfies the horizontal upper bound and linear trough envelope with
slope `-η` (`0 < η`), then `SothanaphanFourConjecture` holds with
`criticalLowerGap (twoSeed 4) = η`. -/
theorem sothanaphanFourConjecture_of_two_sided_directDeviation {φ : ℕ → ℕ} {η M c₁ c₂ : ℝ}
    (hφ : StrictMono φ) (hη : 0 < η)
    (hup : ∀ᶠ k in atTop, directDeviation (StanleySequence.twoSeed 4) k ≤ M)
    (hlo : ∀ᶠ k : ℕ in atTop, -η * Real.log (k : ℝ) + c₁ ≤
      directDeviation (StanleySequence.twoSeed 4) k)
    (htrough : ∀ᶠ m in atTop,
      directDeviation (StanleySequence.twoSeed 4) (φ m) ≤ -η * Real.log (φ m : ℝ) + c₂) :
    StanleySequence.SothanaphanFourConjecture ∧
      StanleySequence.criticalLowerGap (StanleySequence.twoSeed 4) = η := by
  have ha : ∀ᶠ k in atTop, 0 < StanleySequence.twoSeed 4 k := by
    filter_upwards [eventually_ge_atTop 1] with k hk using StanleySequence.twoSeed_pos hk
  obtain ⟨hO, hnot_irr, hne, hgap⟩ :=
    criticalLowerGap_eq_of_two_sided_directDeviation hφ hη ha hup hlo htrough
  exact ⟨StanleySequence.sothanaphanFourConjecture_iff.mpr
    ⟨hnot_irr, hO, hne, hgap ▸ hη⟩, hgap⟩

end DirectDeviation

end Papers.arxiv_2512_11983
