module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Christophe Vignat, "Further
   Classes of Series Involving Central Binomial Coefficients", arXiv:2511.00109,
   https://arxiv.org/abs/2511.00109v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Central Binomial Power Series and Analytic Extension to Complex Parameters

This module formalizes Sections 1 and 2 of Karl Dilcher and Christophe Vignat,
*Further Classes of Series Involving Central Binomial Coefficients* (`arXiv:2511.00109v1`),
developing the generating series for $\binom{2k}{k}$, sharp two-sided Wallis inequalities, the
evaluation of $\sum_{k=0}^\infty \binom{2k}{k} / (4^k (2k + 1 + z))$ for nonnegative integers and
its meromorphic extension to $\mathbb{C} \setminus \{-1, -3, -5, \ldots\}$, as well as special
values and imaginary-axis modulus identities. All theorems in this module hold under
standard Lean axioms.

## Main declarations

* Generating power series: `hasSum_centralBinomHalf_mul_four_mul_pow_real`,
  `hasSum_centralBinomHalf_mul_pow_complex`, `hasSum_centralBinom_mul_pow_complex`.
* Sharp Wallis inequalities: `one_sub_one_div_eight_mul_lt_centralBinom`,
  `seven_div_eight_mul_lt_centralBinom`, `centralBinom_lt_four_pow_div_sqrt_pi_mul`,
  `centralBinom_bounds_wallis`, `centralBinomHalf_lt_inv_sqrt_pi_mul`,
  `one_sub_one_div_eight_mul_div_sqrt_lt_centralBinomHalf`.
* Summability, analyticity, and derivative of the parameter series:
  `summable_centralBinomHalf_div_linear`, `summable_centralBinomHalf_div_linear_real`,
  `summable_centralBinom_div_four_pow_mul_linear`, `isOpen_compl_neg_odd_nat`,
  `isPreconnected_compl_neg_odd_nat`, `analyticOnNhd_centralBinom_series`,
  `hasDerivAt_centralBinom_series`.
* Integral and Beta evaluation: `tsum_centralBinomHalf_div_linear_eq_integral`,
  `integral_rpow_div_sqrt_one_sub_sq`.
* Main Gamma-ratio identity and specializations: `centralBinom_series_eq_gamma_ratio`,
  `hasSum_centralBinomHalf_div_linear`, `tsum_centralBinomHalf_div_linear`,
  `centralBinom_series_eq_gamma_ratio_real`, `hasSum_centralBinomHalf_div_linear_real`,
  `tsum_centralBinomHalf_div_linear_real`, `gamma_duplication_complex`, `gamma_duplication_real`,
  `centralBinom_series_nat`, `hasSum_inv_two_mul_add_two_mul_add_one`,
  `hasSum_centralBinom_div_two_mul_add_two_mul_add_one`,
  `hasSum_inv_two_mul_add_two_mul_add_two`,
  `hasSum_centralBinom_div_two_mul_add_two_mul_add_two`, `hasSum_inv_two_mul_add_one`,
  `hasSum_centralBinom_div_two_mul_add_one`, `hasSum_inv_two_mul_add_two`,
  `hasSum_centralBinom_div_two_mul_add_two`.
* Special values and imaginary-axis identities: `hasSum_centralBinom_series_neg_two_mul`,
  `centralBinom_series_neg_two_mul`, `hasSum_centralBinom_neg_two_mul`,
  `tsum_centralBinom_neg_two_mul`, `centralBinom_series_one_half`,
  `tsum_centralBinom_one_half`, `centralBinom_series_neg_one_half`,
  `tsum_centralBinom_neg_one_half`, `norm_sq_Gamma_one_half_add_mul_I`,
  `norm_sq_Gamma_one_add_mul_I`, `norm_sq_centralBinom_series_mul_I`,
  `norm_sq_centralBinom_div_four_pow_mul_I`, `tendsto_pi_div_two_mul_tanh_nhdsNE_zero`.

## Source correspondence

* `(1.1a)`: `hasSum_centralBinomHalf_mul_four_mul_pow_real`,
  `hasSum_centralBinomHalf_mul_pow_complex`, `hasSum_centralBinom_mul_pow_complex`.
* `(1.1)`: `hasSum_inv_two_mul_add_one`, `hasSum_centralBinom_div_two_mul_add_one`,
  `hasSum_inv_two_mul_add_two`, `hasSum_centralBinom_div_two_mul_add_two`.
* `(1.2)`: `hasSum_inv_two_mul_add_two_mul_add_one`,
  `hasSum_centralBinom_div_two_mul_add_two_mul_add_one`.
* `(1.3)`: `hasSum_inv_two_mul_add_two_mul_add_two`,
  `hasSum_centralBinom_div_two_mul_add_two_mul_add_two`.
* `thm:1.1` / `(1.4)`: `centralBinom_series_nat`, `hasSum_centralBinomHalf_div_nat`.
* `(2.1)` & proof of `thm:1.1`: `gamma_duplication_complex`, `gamma_duplication_real`,
  `gamma_ratio_even_eq`, `gamma_ratio_odd_eq`.
* `thm:2.1` / `(2.2)`: `centralBinom_series_eq_gamma_ratio`,
  `hasSum_centralBinomHalf_div_linear`, `tsum_centralBinomHalf_div_linear`,
  `centralBinom_series_eq_gamma_ratio_real`.
* `(2.3)`–`(2.4)` (corrected Beta exponents in `(2.4)`):
  `tsum_centralBinomHalf_div_linear_eq_integral`, `integral_rpow_div_sqrt_one_sub_sq`.
* `(2.5)`: `seven_div_eight_le_one_sub_one_div_eight_mul`,
  `one_sub_one_div_eight_mul_lt_centralBinom`, `seven_div_eight_mul_lt_centralBinom`,
  `centralBinom_lt_four_pow_div_sqrt_pi_mul`, `centralBinom_bounds_wallis`.
* `cor:2.2` / `(2.6)`–`(2.8)`: `hasSum_centralBinom_series_neg_two_mul`,
  `centralBinom_series_neg_two_mul`, `hasSum_centralBinom_neg_two_mul`,
  `tsum_centralBinom_neg_two_mul`, `centralBinom_series_one_half`,
  `tsum_centralBinom_one_half`, `centralBinom_series_neg_one_half`,
  `tsum_centralBinom_neg_one_half`.
* `cor:2.3` / `(2.9)` and $y \to 0$ limit: `norm_sq_Gamma_one_half_add_mul_I`,
  `norm_sq_Gamma_one_add_mul_I`, `norm_sq_centralBinom_series_mul_I`,
  `norm_sq_centralBinom_div_four_pow_mul_I`, `tendsto_pi_div_two_mul_tanh_nhdsNE_zero`.

## Formalization Notes

In `further6.tex` (`arXiv:2511.00109v1`), eq. `(2.4)` prints
$\Gamma(\frac{z}{2} - \frac{1}{2})\Gamma(\frac{1}{2}) / (2\Gamma(\frac{1}{2} + 1))$ instead
of $\Gamma(\frac{z}{2} + \frac{1}{2})\Gamma(\frac{1}{2}) / (2\Gamma(\frac{z}{2} + 1))$; here
`integral_rpow_div_sqrt_one_sub_sq` proves the corrected identity and `Errata.lean`
(`erratum_eq_2_4_rhs_false`) disproves the printed formula (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Nat Real

namespace Papers.arxiv_2511_00109

/-! ### Helper identities and binomial generating series -/

/-- Rewrites a normalized central binomial term `c_k / d` as `(2k choose k) / (4 ^ k * d)`
in `ℂ`. -/
theorem centralBinomHalf_div_eq_complex (k : ℕ) (d : ℂ) :
    (Real.centralBinomHalf k : ℂ) / d = (Nat.centralBinom k : ℂ) / (4 ^ k * d) := by
  rw [Real.centralBinomHalf_def]
  push_cast
  rw [div_div]

/-- Rewrites a normalized central binomial term `c_k / d` as `(2k choose k) / (4 ^ k * d)`
in `ℝ`. -/
theorem centralBinomHalf_div_eq_real (k : ℕ) (d : ℝ) :
    Real.centralBinomHalf k / d = (Nat.centralBinom k : ℝ) / (4 ^ k * d) := by
  rw [Real.centralBinomHalf_def, div_div]

/-- Real generating series for the central binomial coefficients on `|x| < 1 / 4`. -/
theorem hasSum_centralBinomHalf_mul_four_mul_pow_real {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) * x ^ k) (1 / Real.sqrt (1 - 4 * x)) := by
  have h4x : |4 * x| < 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hpos : 0 < 1 - 4 * x := by linarith [(abs_lt.mp h4x).2]
  have hsum := Real.hasSum_centralBinomHalf_mul_pow h4x
  have hrpow : (1 - 4 * x) ^ (-1 / 2 : ℝ) = 1 / Real.sqrt (1 - 4 * x) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hpos.le,
      ← Real.sqrt_eq_rpow, one_div]
  rw [hrpow] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [Real.centralBinomHalf_def, mul_pow, div_mul_eq_mul_div, mul_comm ((4 : ℝ) ^ k) (x ^ k),
    ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]

/-- Complex generating series for the normalized central binomial coefficients on `‖w‖ < 1`. -/
theorem hasSum_centralBinomHalf_mul_pow_complex {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ ↦ (Real.centralBinomHalf k : ℂ) * w ^ k) ((1 - w) ^ (-1 / 2 : ℂ)) := by
  have hw_ball : -w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, Complex.dist_eq, sub_zero, norm_neg]
    exact ENNReal.ofReal_lt_one.mpr hw
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (-1 / 2 : ℂ))).hasSum hw_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun k ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  have hch : Ring.choose (-1 / 2 : ℂ) k = ((Ring.choose (-1 / 2 : ℝ) k : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      using (Complex.ofReal_choose (-1 / 2 : ℝ) k).symm
  have hc : (Real.centralBinomHalf k : ℂ) = (-1 : ℂ) ^ k * Ring.choose (-1 / 2 : ℂ) k := by
    rw [hch]
    exact_mod_cast Real.centralBinomHalf_eq_neg_one_pow_mul_choose k
  rw [hc, show (-w) = (-1 : ℂ) * w by ring, mul_pow]
  ring

/-- Complex generating series for the central binomial coefficients on `‖z‖ < 1 / 4`. -/
theorem hasSum_centralBinom_mul_pow_complex {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) * z ^ k) ((1 - 4 * z) ^ (-1 / 2 : ℂ)) := by
  have h4z : ‖(4 : ℂ) * z‖ < 1 := by
    rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    linarith
  refine (hasSum_centralBinomHalf_mul_pow_complex h4z).congr_fun fun k ↦ ?_
  rw [Real.centralBinomHalf_def]
  push_cast
  rw [mul_pow, div_mul_eq_mul_div, mul_comm ((4 : ℂ) ^ k) (z ^ k), ← mul_assoc,
    mul_div_cancel_right₀ _ (pow_ne_zero k (by norm_num : (4 : ℂ) ≠ 0))]

/-! ### Sharp two-sided Wallis bounds for central binomial coefficients -/

/-- Auxiliary sequence `B k = (1 - 1 / (8k))^2 / (k * c_k^2)` for the sharp lower Wallis bound. -/
private def wallisLowerSeq (k : ℕ) : ℝ :=
  (1 - 1 / (8 * (k : ℝ))) ^ 2 / ((k : ℝ) * Real.centralBinomHalf k ^ 2)

private lemma wallisLowerSeq_lt_succ {k : ℕ} (hk : 1 ≤ k) :
    wallisLowerSeq k < wallisLowerSeq (k + 1) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by positivity
  have hk_succ : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hc : 0 < Real.centralBinomHalf k := Real.centralBinomHalf_pos k
  have h8k : (8 : ℝ) * k - 1 ≠ 0 := by nlinarith
  have h8k1 : (8 : ℝ) * (k + 1) ≠ 0 := by positivity
  have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hc_succ : Real.centralBinomHalf (k + 1) =
      (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) * Real.centralBinomHalf k := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.centralBinomHalf_succ k
  have hLk : wallisLowerSeq k =
      (8 * (k : ℝ) - 1) ^ 2 / (64 * (k : ℝ) ^ 3 * Real.centralBinomHalf k ^ 2) := by
    rw [wallisLowerSeq]
    field_simp [hk0.ne', hc.ne']
    ring
  have hLk1 : wallisLowerSeq (k + 1) =
      (8 * (k : ℝ) + 7) ^ 2 /
        (16 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ 2 * Real.centralBinomHalf k ^ 2) := by
    rw [wallisLowerSeq, hc_succ]
    push_cast
    field_simp [hk_succ.ne', h2k1, hc.ne']
    ring
  rw [hLk, hLk1, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpoly :
      (8 * (k : ℝ) + 7) ^ 2 * (64 * (k : ℝ) ^ 3 * Real.centralBinomHalf k ^ 2) -
        (8 * (k : ℝ) - 1) ^ 2 *
          (16 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ 2 * Real.centralBinomHalf k ^ 2) =
        16 * Real.centralBinomHalf k ^ 2 * (8 * (k : ℝ) ^ 2 + 11 * (k : ℝ) - 1) := by
    ring
  have hpos_poly : 0 < 8 * (k : ℝ) ^ 2 + 11 * (k : ℝ) - 1 := by nlinarith
  have hpos : 0 < 16 * Real.centralBinomHalf k ^ 2 * (8 * (k : ℝ) ^ 2 + 11 * (k : ℝ) - 1) := by
    positivity
  linarith

private lemma tendsto_wallisLowerSeq : Tendsto wallisLowerSeq atTop (𝓝 Real.pi) := by
  have hW : Tendsto (fun k : ℕ ↦ 1 / Real.Wallis.W k) atTop (𝓝 (1 / (Real.pi / 2))) :=
    tendsto_const_nhds.div Real.Wallis.tendsto_W_nhds_pi_div_two (by positivity)
  have hW_eq : ∀ k : ℕ, 1 / Real.Wallis.W k =
      (2 * (k : ℝ) + 1) * Real.centralBinomHalf k ^ 2 := fun k ↦ by
    rw [Nat.wallis_W_eq_four_pow_div_centralBinom_sq, Real.centralBinomHalf_def, div_pow,
      one_div_div, show (4 : ℝ) ^ (2 * k) = ((4 : ℝ) ^ k) ^ 2 by rw [mul_comm, pow_mul]]
    field_simp
  have hratio : Tendsto (fun k : ℕ ↦ (k : ℝ) / (2 * (k : ℝ) + 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 + 1 / (k : ℝ))) atTop (𝓝 (1 / (2 + 0))) :=
      tendsto_const_nhds.div
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
        (by norm_num)
    rw [add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk0]
  have hkc2 :
      Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.centralBinomHalf k ^ 2) atTop (𝓝 (1 / Real.pi)) := by
    have hprod := hratio.mul hW
    rw [show (1 / 2 : ℝ) * (1 / (Real.pi / 2)) = 1 / Real.pi by field_simp] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k _
    rw [hW_eq k]
    have h2k1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h2k1]
  have hnum : Tendsto (fun k : ℕ ↦ (1 - 1 / (8 * (k : ℝ))) ^ 2) atTop (𝓝 ((1 - 0) ^ 2)) := by
    refine ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)).pow 2)
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  rw [sub_zero, one_pow] at hnum
  have hdiv := hnum.div hkc2 (by positivity)
  rw [one_div_one_div] at hdiv
  exact hdiv

private lemma wallisLowerSeq_lt_pi {k : ℕ} (hk : 1 ≤ k) : wallisLowerSeq k < Real.pi := by
  let f : ℕ → ℝ := fun n ↦ wallisLowerSeq (n + 1)
  have hf_mono : StrictMono f := strictMono_nat_of_lt_succ fun n ↦
    wallisLowerSeq_lt_succ (Nat.succ_le_succ (Nat.zero_le n))
  have hf_lim : Tendsto f atTop (𝓝 Real.pi) :=
    tendsto_wallisLowerSeq.comp (tendsto_add_atTop_nat 1)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hle : f (m + 1) ≤ Real.pi :=
    ge_of_tendsto hf_lim (eventually_atTop.mpr ⟨m + 1, fun j hj ↦ hf_mono.monotone hj⟩)
  exact (hf_mono (Nat.lt_succ_self m)).trans_le hle

/-- Elementary monotonicity bound `7 / 8 ≤ 1 - 1 / (8k)` scaled by `4^k / √(π k)` for `k ≥ 1`. -/
theorem seven_div_eight_le_one_sub_one_div_eight_mul {k : ℕ} (hk : 1 ≤ k) :
    (4 : ℝ) ^ k / Real.sqrt (Real.pi * k) * (7 / 8) ≤
      (4 : ℝ) ^ k / Real.sqrt (Real.pi * k) * (1 - 1 / (8 * (k : ℝ))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : 1 / (8 * (k : ℝ)) ≤ 1 / 8 := by
    rw [one_div_le_one_div (by positivity) (by positivity)]
    linarith
  linarith

/-- Sharp Wallis lower bound `(1 - 1 / (8k)) / √(π k) < c_k` for all `k ≥ 1`. -/
theorem one_sub_one_div_eight_mul_div_sqrt_lt_centralBinomHalf {k : ℕ} (hk : 1 ≤ k) :
    (1 - 1 / (8 * (k : ℝ))) / Real.sqrt (Real.pi * k) < Real.centralBinomHalf k := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpin : 0 < Real.pi * k := mul_pos Real.pi_pos hk0
  have hc : 0 < Real.centralBinomHalf k := Real.centralBinomHalf_pos k
  have hB : wallisLowerSeq k < Real.pi := wallisLowerSeq_lt_pi hk
  rw [wallisLowerSeq, div_lt_iff₀ (by positivity)] at hB
  have hsq : ((1 - 1 / (8 * (k : ℝ))) / Real.sqrt (Real.pi * k)) ^ 2 <
      Real.centralBinomHalf k ^ 2 := by
    rw [div_pow, Real.sq_sqrt hpin.le, div_lt_iff₀ hpin]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 hc.le hsq

/-- Sharp Wallis lower bound `(4^k / √(π k)) * (1 - 1 / (8k)) < (2k choose k)` for `k ≥ 1`. -/
theorem one_sub_one_div_eight_mul_lt_centralBinom {k : ℕ} (hk : 1 ≤ k) :
    (4 : ℝ) ^ k / Real.sqrt (Real.pi * k) * (1 - 1 / (8 * (k : ℝ))) <
      (Nat.centralBinom k : ℝ) := by
  have hlt := one_sub_one_div_eight_mul_div_sqrt_lt_centralBinomHalf hk
  have h4pos : (0 : ℝ) < 4 ^ k := by positivity
  have hmul := mul_lt_mul_of_pos_left hlt h4pos
  rw [Real.centralBinomHalf_def, mul_div_cancel₀ _ h4pos.ne'] at hmul
  convert hmul using 1
  ring

/-- Explicit Wallis lower bound `(4^k / √(π k)) * (7 / 8) < (2k choose k)` for `k ≥ 1`. -/
theorem seven_div_eight_mul_lt_centralBinom {k : ℕ} (hk : 1 ≤ k) :
    (4 : ℝ) ^ k / Real.sqrt (Real.pi * k) * (7 / 8) < (Nat.centralBinom k : ℝ) :=
  (seven_div_eight_le_one_sub_one_div_eight_mul hk).trans_lt
    (one_sub_one_div_eight_mul_lt_centralBinom hk)

/-- Sharp Wallis upper bound `(2k choose k) < 4^k / √(π k)` for `k ≥ 1`. -/
theorem centralBinom_lt_four_pow_div_sqrt_pi_mul {k : ℕ} (hk : 1 ≤ k) :
    (Nat.centralBinom k : ℝ) < (4 : ℝ) ^ k / Real.sqrt (Real.pi * k) :=
  Nat.centralBinom_lt_four_pow_div_sqrt_pi_mul hk

/-- Sharp Wallis upper bound `c_k < 1 / √(π k)` for `k ≥ 1`. -/
theorem centralBinomHalf_lt_inv_sqrt_pi_mul {k : ℕ} (hk : 1 ≤ k) :
    Real.centralBinomHalf k < 1 / Real.sqrt (Real.pi * k) := by
  have hlt := centralBinom_lt_four_pow_div_sqrt_pi_mul hk
  have h4pos : (0 : ℝ) < 4 ^ k := by positivity
  rw [Real.centralBinomHalf_def, div_lt_iff₀ h4pos]
  convert hlt using 1
  ring

/-- Combined two-sided sharp Wallis bounds for `(2k choose k)` when `k ≥ 1`. -/
theorem centralBinom_bounds_wallis {k : ℕ} (hk : 1 ≤ k) :
    (4 : ℝ) ^ k / Real.sqrt (Real.pi * k) * (7 / 8) ≤
        (4 : ℝ) ^ k / Real.sqrt (Real.pi * k) * (1 - 1 / (8 * (k : ℝ))) ∧
      (4 : ℝ) ^ k / Real.sqrt (Real.pi * k) * (1 - 1 / (8 * (k : ℝ))) <
        (Nat.centralBinom k : ℝ) ∧
      (Nat.centralBinom k : ℝ) < (4 : ℝ) ^ k / Real.sqrt (Real.pi * k) :=
  ⟨seven_div_eight_le_one_sub_one_div_eight_mul hk,
    one_sub_one_div_eight_mul_lt_centralBinom hk,
    centralBinom_lt_four_pow_div_sqrt_pi_mul hk⟩

/-! ### Summability, analyticity, and differentiation of the main series -/

private lemma centralBinomHalf_le_inv_sqrt_succ (k : ℕ) :
    Real.centralBinomHalf k ≤ 1 / Real.sqrt ((k : ℝ) + 1) := by
  refine (Real.centralBinomHalf_le_inv_sqrt k).trans ?_
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hk1)
    (Real.sqrt_le_sqrt (by linarith : (k : ℝ) + 1 ≤ 2 * (k : ℝ) + 1))

private lemma norm_centralBinomHalf_div_linear_le {z : ℂ} {k : ℕ}
    (hk : ‖z‖ ≤ (k : ℝ)) :
    ‖(Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z)‖ ≤ ((k : ℝ) + 1) ^ (-3 / 2 : ℝ) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hden_ge : (k : ℝ) + 1 ≤ ‖(2 * k + 1 : ℂ) + z‖ := by
    have hnorm_nat : ‖(2 * (k : ℂ) + 1 : ℂ)‖ = 2 * (k : ℝ) + 1 := by
      have : (2 * (k : ℂ) + 1 : ℂ) = (((2 * (k : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [this, Complex.norm_of_nonneg (by positivity)]
    have htri := norm_sub_norm_le (2 * (k : ℂ) + 1) (-z)
    rw [sub_neg_eq_add, norm_neg, hnorm_nat] at htri
    have hcast : (2 * k + 1 : ℂ) + z = 2 * (k : ℂ) + 1 + z := by ring
    rw [hcast]
    linarith
  have hden_pos : (0 : ℝ) < ‖(2 * k + 1 : ℂ) + z‖ := lt_of_lt_of_le hk1_pos hden_ge
  have hnum : ‖(Real.centralBinomHalf k : ℂ)‖ ≤ 1 / Real.sqrt ((k : ℝ) + 1) := by
    rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_centralBinomHalf]
    exact centralBinomHalf_le_inv_sqrt_succ k
  rw [norm_div]
  calc ‖(Real.centralBinomHalf k : ℂ)‖ / ‖(2 * k + 1 : ℂ) + z‖
      ≤ (1 / Real.sqrt ((k : ℝ) + 1)) / ((k : ℝ) + 1) :=
        div_le_div₀ (by positivity) hnum hk1_pos hden_ge
    _ = ((k : ℝ) + 1) ^ (-3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, one_div, div_eq_mul_inv, ← Real.rpow_neg hk1_pos.le,
          ← Real.rpow_neg_one, ← Real.rpow_add hk1_pos]
        congr 1
        ring

private lemma summable_succ_rpow_neg_three_halves :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-3 / 2 : ℝ)) := by
  have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-3 / 2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  exact ((summable_nat_add_iff 1).mpr hp).congr fun k ↦ by push_cast; rfl

/-- Unconditional summability of `c_k / (2k + 1 + z)` for every `z : ℂ` (with totalized
`0` at any pole `2k + 1 + z = 0`). -/
theorem summable_centralBinomHalf_div_linear (z : ℂ) :
    Summable (fun k : ℕ ↦ (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z)) := by
  let K : ℕ := ⌈‖z‖⌉₊
  rw [← summable_nat_add_iff K]
  refine Summable.of_norm_bounded
    ((summable_nat_add_iff K).mpr summable_succ_rpow_neg_three_halves) fun k ↦ ?_
  have hk : ‖z‖ ≤ ((k + K : ℕ) : ℝ) := by
    have hK : ‖z‖ ≤ (K : ℝ) := Nat.le_ceil ‖z‖
    have hle : (K : ℝ) ≤ ((k + K : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left K k
    exact hK.trans hle
  simpa [Nat.cast_add] using norm_centralBinomHalf_div_linear_le hk

/-- Unconditional summability of `c_k / (2k + 1 + z)` for every `z : ℝ`. -/
theorem summable_centralBinomHalf_div_linear_real (z : ℝ) :
    Summable (fun k : ℕ ↦ Real.centralBinomHalf k / (2 * k + 1 + z)) := by
  obtain ⟨s, hs⟩ := summable_centralBinomHalf_div_linear (z : ℂ)
  have h := (Complex.reCLM.hasSum hs).summable
  refine h.congr fun k ↦ ?_
  have hk : ((Real.centralBinomHalf k / (2 * k + 1 + z) : ℝ) : ℂ) =
      (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + (z : ℂ)) := by
    push_cast; rfl
  rw [Complex.reCLM_apply, ← hk, Complex.ofReal_re]

/-- Unconditional summability of `(2k choose k) / (4 ^ k * (2k + 1 + z))` for every `z : ℂ`. -/
theorem summable_centralBinom_div_four_pow_mul_linear (z : ℂ) :
    Summable (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z))) :=
  (summable_centralBinomHalf_div_linear z).congr fun k ↦ centralBinomHalf_div_eq_complex k _

/-- The complement `ℂ \ {-1, -3, -5, ...}` is open. -/
theorem isOpen_compl_neg_odd_nat :
    IsOpen {z : ℂ | ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0} := by
  rw [Metric.isOpen_iff]
  intro z₀ hz₀
  let K : ℕ := ⌈‖z₀‖ + 1⌉₊ + 1
  have hne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let r : ℝ := (Finset.range K).inf' hne (fun k ↦ ‖2 * (k : ℂ) + 1 + z₀‖)
  have hr_pos : 0 < r := (Finset.lt_inf'_iff hne).mpr fun k _ ↦ norm_pos_iff.mpr (hz₀ k)
  refine ⟨min 1 r, lt_min zero_lt_one hr_pos, fun z hz k ↦ ?_⟩
  rw [Metric.mem_ball, Complex.dist_eq] at hz
  by_cases hk : k < K
  · have hrk : r ≤ ‖2 * (k : ℂ) + 1 + z₀‖ := Finset.inf'_le _ (Finset.mem_range.mpr hk)
    have hdz : ‖z - z₀‖ < r := hz.trans_le (min_le_right 1 r)
    have hsub : ‖2 * (k : ℂ) + 1 + z₀‖ - ‖-(z - z₀)‖ ≤
        ‖(2 * (k : ℂ) + 1 + z₀) - -(z - z₀)‖ := norm_sub_norm_le _ _
    rw [sub_neg_eq_add, norm_neg,
      show (2 * (k : ℂ) + 1 + z₀) + (z - z₀) = 2 * (k : ℂ) + 1 + z by ring] at hsub
    exact norm_pos_iff.mp (by linarith)
  · have hk_ge : K ≤ k := Nat.le_of_not_lt hk
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h1 : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
      linarith [hz.trans_le (min_le_left 1 r)]
    have hnorm_le : ‖z‖ ≤ (k : ℝ) := by
      have hK : ‖z₀‖ + 1 ≤ (K : ℝ) :=
        (Nat.le_ceil (‖z₀‖ + 1)).trans (by exact_mod_cast Nat.le_succ _)
      exact hz_norm.trans (hK.trans (by exact_mod_cast hk_ge))
    have htri := norm_sub_norm_le (2 * (k : ℂ) + 1) (-z)
    rw [sub_neg_eq_add, norm_neg] at htri
    have hnat : ‖2 * (k : ℂ) + 1‖ = 2 * (k : ℝ) + 1 := by
      have : (2 * (k : ℂ) + 1 : ℂ) = (((2 * (k : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [this, Complex.norm_of_nonneg (by positivity)]
    rw [hnat] at htri
    exact norm_pos_iff.mp (by linarith : 0 < ‖2 * (k : ℂ) + 1 + z‖)

/-- The complement `ℂ \ {-1, -3, -5, ...}` is preconnected. -/
theorem isPreconnected_compl_neg_odd_nat :
    IsPreconnected {z : ℂ | ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0} := by
  have hset : {z : ℂ | ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0} =
      (Set.range (fun k : ℕ ↦ -(2 * (k : ℂ) + 1)))ᶜ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_range, not_exists]
    constructor
    · intro h k hk
      exact h k (by linear_combination -hk)
    · intro h k hk
      exact h k (by linear_combination -hk)
  rw [hset]
  exact (Set.Countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
    (Set.countable_range _)).isPreconnected

/-- Analyticity of the central binomial series on `ℂ \ {-1, -3, -5, ...}`. -/
theorem analyticOnNhd_centralBinom_series :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z))
      {z : ℂ | ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0} := by
  intro z₀ hz₀
  let K : ℕ := ⌈‖z₀‖ + 1⌉₊
  let tail : ℂ → ℂ := fun z ↦
    ∑' k : ℕ, (Real.centralBinomHalf (k + K) : ℂ) / (2 * ((k + K : ℕ) : ℂ) + 1 + z)
  let pref : ℂ → ℂ := fun z ↦
    ∑ k ∈ Finset.range K, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z)
  have htail_diff : DifferentiableOn ℂ tail (Metric.ball z₀ 1) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_nat_add_iff K).mpr summable_succ_rpow_neg_three_halves) ?_ Metric.isOpen_ball ?_
    · intro k z hz
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have hzn : ‖z‖ ≤ ((k + K : ℕ) : ℝ) := by
        have h1 : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
        have hK : ‖z₀‖ + 1 ≤ (K : ℝ) := Nat.le_ceil _
        exact (by linarith : ‖z‖ ≤ ‖z₀‖ + 1).trans
          (hK.trans (by exact_mod_cast Nat.le_add_left K k))
      have hne : 2 * ((k + K : ℕ) : ℂ) + 1 + z ≠ 0 := by
        have htri := norm_sub_norm_le (2 * ((k + K : ℕ) : ℂ) + 1) (-z)
        rw [sub_neg_eq_add, norm_neg] at htri
        have hnat : ‖2 * ((k + K : ℕ) : ℂ) + 1‖ = 2 * ((k + K : ℕ) : ℝ) + 1 := by
          have : (2 * ((k + K : ℕ) : ℂ) + 1 : ℂ) =
              (((2 * ((k + K : ℕ) : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; ring
          rw [this, Complex.norm_of_nonneg (by positivity)]
        rw [hnat] at htri
        exact norm_pos_iff.mp (by linarith)
      refine DifferentiableAt.differentiableWithinAt ?_
      exact (differentiableAt_const _).div
        ((differentiableAt_const _).add differentiableAt_id) hne
    · intro k z hz
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have hzn : ‖z‖ ≤ ((k + K : ℕ) : ℝ) := by
        have h1 : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
        have hK : ‖z₀‖ + 1 ≤ (K : ℝ) := Nat.le_ceil _
        exact (by linarith : ‖z‖ ≤ ‖z₀‖ + 1).trans
          (hK.trans (by exact_mod_cast Nat.le_add_left K k))
      simpa [Nat.cast_add] using norm_centralBinomHalf_div_linear_le hzn
  have htail_an : AnalyticAt ℂ tail z₀ :=
    (htail_diff.analyticOnNhd Metric.isOpen_ball) z₀ (Metric.mem_ball_self zero_lt_one)
  have hpref_an : AnalyticAt ℂ pref z₀ := by
    refine Finset.analyticAt_fun_sum _ fun k _ ↦ ?_
    refine analyticAt_const.div ((analyticAt_const).add analyticAt_id) ?_
    exact hz₀ k
  have heq : (fun z : ℂ ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z)) =
      fun z ↦ pref z + tail z := by
    ext z
    exact ((summable_centralBinomHalf_div_linear z).sum_add_tsum_nat_add K).symm
  rw [heq]
  exact hpref_an.add htail_an

/-- Termwise differentiation of the central binomial series on `ℂ \ {-1, -3, -5, ...}`. -/
theorem hasDerivAt_centralBinom_series {z₀ : ℂ} (hz₀ : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z₀ ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z))
      (-∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z₀) ^ 2) z₀ := by
  let K : ℕ := ⌈‖z₀‖ + 1⌉₊
  let tail : ℂ → ℂ := fun z ↦
    ∑' k : ℕ, (Real.centralBinomHalf (k + K) : ℂ) / (2 * ((k + K : ℕ) : ℂ) + 1 + z)
  let pref : ℂ → ℂ := fun z ↦
    ∑ k ∈ Finset.range K, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z)
  have hne_ball : ∀ (k : ℕ) (z : ℂ), z ∈ Metric.ball z₀ 1 →
      2 * ((k + K : ℕ) : ℂ) + 1 + z ≠ 0 := by
    intro k z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have hzn : ‖z‖ ≤ ((k + K : ℕ) : ℝ) := by
      have h1 : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
      have hK : ‖z₀‖ + 1 ≤ (K : ℝ) := Nat.le_ceil _
      exact (by linarith : ‖z‖ ≤ ‖z₀‖ + 1).trans
        (hK.trans (by exact_mod_cast Nat.le_add_left K k))
    have htri := norm_sub_norm_le (2 * ((k + K : ℕ) : ℂ) + 1) (-z)
    rw [sub_neg_eq_add, norm_neg] at htri
    have hnat : ‖2 * ((k + K : ℕ) : ℂ) + 1‖ = 2 * ((k + K : ℕ) : ℝ) + 1 := by
      have : (2 * ((k + K : ℕ) : ℂ) + 1 : ℂ) =
          (((2 * ((k + K : ℕ) : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [this, Complex.norm_of_nonneg (by positivity)]
    rw [hnat] at htri
    exact norm_pos_iff.mp (by linarith)
  have hterm_deriv : ∀ k : ℕ, ∀ z : ℂ, (2 * (k : ℂ) + 1 + z ≠ 0) →
      HasDerivAt (fun w : ℂ ↦ (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + w))
        (-(Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ 2) z := by
    intro k z hne
    have hd := (hasDerivAt_const z (Real.centralBinomHalf k : ℂ)).div
      ((hasDerivAt_const z (2 * (k : ℂ) + 1)).add (hasDerivAt_id z)) hne
    refine hd.congr_deriv ?_
    simp only [Pi.add_apply, id_eq, zero_mul, zero_sub, zero_add, mul_one, neg_div]
  have htail_sum :
      HasSum
        (fun k : ℕ ↦ -(Real.centralBinomHalf (k + K) : ℂ) / (2 * ((k + K : ℕ) : ℂ) + 1 + z₀) ^ 2)
        (deriv tail z₀) := by
    have hderiv_sum := Complex.hasSum_deriv_of_summable_norm
      ((summable_nat_add_iff K).mpr summable_succ_rpow_neg_three_halves)
      (fun k z hz ↦
        (hterm_deriv (k + K) z (hne_ball k z hz)).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball
      (fun k z hz ↦ by
        rw [Metric.mem_ball, Complex.dist_eq] at hz
        have h1 : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
        have hK : ‖z₀‖ + 1 ≤ (K : ℝ) := Nat.le_ceil _
        have hzn : ‖z‖ ≤ ((k + K : ℕ) : ℝ) := (by linarith : ‖z‖ ≤ ‖z₀‖ + 1).trans
          (hK.trans (by exact_mod_cast Nat.le_add_left K k))
        simpa [Nat.cast_add] using norm_centralBinomHalf_div_linear_le hzn)
      (Metric.mem_ball_self zero_lt_one)
    refine hderiv_sum.congr_fun fun k ↦ ?_
    exact (hterm_deriv (k + K) z₀ (hne_ball k z₀ (Metric.mem_ball_self zero_lt_one))).deriv.symm
  have htail_diffAt : DifferentiableAt ℂ tail z₀ := by
    have hdo := Complex.differentiableOn_tsum_of_summable_norm
      ((summable_nat_add_iff K).mpr summable_succ_rpow_neg_three_halves)
      (fun k z hz ↦
        (hterm_deriv (k + K) z (hne_ball k z hz)).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball
      (fun k z hz ↦ by
        rw [Metric.mem_ball, Complex.dist_eq] at hz
        have h1 : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
        have hK : ‖z₀‖ + 1 ≤ (K : ℝ) := Nat.le_ceil _
        have hzn : ‖z‖ ≤ ((k + K : ℕ) : ℝ) := (by linarith : ‖z‖ ≤ ‖z₀‖ + 1).trans
          (hK.trans (by exact_mod_cast Nat.le_add_left K k))
        simpa [Nat.cast_add] using norm_centralBinomHalf_div_linear_le hzn)
    exact hdo.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have hpref_deriv : HasDerivAt pref
      (∑ k ∈ Finset.range K, -(Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z₀) ^ 2) z₀ :=
    HasDerivAt.fun_sum fun k _ ↦ hterm_deriv k z₀ (hz₀ k)
  have htotal : HasDerivAt (fun z ↦ pref z + tail z)
      ((∑ k ∈ Finset.range K, -(Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z₀) ^ 2) +
        deriv tail z₀) z₀ := hpref_deriv.add htail_diffAt.hasDerivAt
  have heq : (fun z : ℂ ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z)) =
      fun z ↦ pref z + tail z := by
    ext z
    exact ((summable_centralBinomHalf_div_linear z).sum_add_tsum_nat_add K).symm
  have hsq_sum : Summable (fun k : ℕ ↦ (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z₀) ^ 2) := by
    rw [← summable_nat_add_iff K]
    exact htail_sum.summable.neg.congr fun k ↦ by simp [neg_div]
  have hsum_neg :
      Summable (fun k : ℕ ↦ -(Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z₀) ^ 2) := by
    simpa only [neg_div] using hsq_sum.neg
  have hsum_split := hsum_neg.sum_add_tsum_nat_add K
  rw [htail_sum.tsum_eq] at hsum_split
  rw [heq]
  refine htotal.congr_deriv ?_
  rw [hsum_split]
  simp_rw [neg_div, tsum_neg]

/-! ### Integral representation, Beta evaluation, and analytic extension -/

/-- Integral representation of the central binomial series for `z > -1`. -/
theorem tsum_centralBinomHalf_div_linear_eq_integral {z : ℝ} (hz : -1 < z) :
    (∑' k : ℕ, Real.centralBinomHalf k / (2 * k + 1 + z)) =
      ∫ t in Ioo (0 : ℝ) 1, t ^ z / Real.sqrt (1 - t ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℕ → ℝ → ℝ := fun k t ↦ Real.centralBinomHalf k * t ^ (2 * (k : ℝ) + z)
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦ by
    have hii : IntervalIntegrable (F k) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow'
        (by linarith : -1 < 2 * (k : ℝ) + z)).const_mul _
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hii
  have hF_eval : ∀ k : ℕ, ∫ t, F k t ∂μ = Real.centralBinomHalf k / (2 * k + 1 + z) := by
    intro k
    have hexp : 0 < 2 * (k : ℝ) + z + 1 := by linarith
    change ∫ t in Ioo (0 : ℝ) 1, F k t = _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simp only [F, intervalIntegral.integral_const_mul]
    rw [_root_.integral_rpow (Or.inl (by linarith : -1 < 2 * (k : ℝ) + z)),
      Real.one_rpow, Real.zero_rpow hexp.ne', sub_zero, mul_div_assoc', mul_one]
    congr 1
    ring
  have hF_norm : ∀ k : ℕ, ∫ t, ‖F k t‖ ∂μ = Real.centralBinomHalf k / (2 * k + 1 + z) := by
    intro k
    have heq : ∫ t, ‖F k t‖ ∂μ = ∫ t, F k t ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.centralBinomHalf_pos k).le
        (Real.rpow_nonneg ht.1.le _))]
    rw [heq, hF_eval k]
  have hF_sum : Summable (fun k : ℕ ↦ ∫ t, ‖F k t‖ ∂μ) := by
    simpa only [hF_norm] using summable_centralBinomHalf_div_linear_real z
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  simp_rw [hF_eval] at htsum
  rw [htsum]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht0 : 0 < t := ht.1
  have ht2 : |t ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg t)]
    nlinarith [ht.1, ht.2]
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hser := (Real.hasSum_centralBinomHalf_mul_pow ht2).mul_left (t ^ z)
  have hterm : ∀ k : ℕ, t ^ z * (Real.centralBinomHalf k * (t ^ 2) ^ k) = F k t := fun k ↦ by
    dsimp only [F]
    rw [mul_left_comm, ← Real.rpow_natCast (t ^ 2) k, ← Real.rpow_two t,
      ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
    congr 2
    ring
  simp_rw [hterm] at hser
  rw [hser.tsum_eq, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1t2.le,
    ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- Euler Beta evaluation of `∫ t in Ioo 0 1, t ^ z / √(1 - t ^ 2)` for `z > -1`. -/
theorem integral_rpow_div_sqrt_one_sub_sq {z : ℝ} (hz : -1 < z) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ z / Real.sqrt (1 - t ^ 2) =
      Real.sqrt Real.pi / 2 * Real.Gamma ((z + 1) / 2) / Real.Gamma ((z + 2) / 2) := by
  let g : ℝ → ℝ := fun u ↦ u ^ ((z + 1) / 2 - 1) * (1 - u) ^ (1 / 2 - 1 : ℝ)
  have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))
    (fun (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) ↦
      (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).hasDerivWithinAt)
    ((Real.rpow_left_injOn two_ne_zero).mono fun _ (ht : _ ∈ Ioo (0 : ℝ) 1) ↦ ht.1.le) g
  rw [Real.image_rpow_Ioo_zero_one two_pos] at himg
  have hcongr : ∫ t in Ioo (0 : ℝ) 1, |2 * t ^ (2 - 1 : ℝ)| • g (t ^ (2 : ℝ)) =
      ∫ t in Ioo (0 : ℝ) 1, 2 * (t ^ z / Real.sqrt (1 - t ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [smul_eq_mul, h21, Real.rpow_one, abs_of_pos (by positivity : 0 < 2 * t)]
    dsimp only [g]
    rw [← Real.rpow_mul ht0.le, Real.rpow_two, show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg h1t2.le, ← Real.sqrt_eq_rpow]
    have hpow : t * t ^ (2 * ((z + 1) / 2 - 1)) = t ^ z := by
      conv_lhs => lhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht0]
      congr 1
      ring
    calc 2 * t * (t ^ (2 * ((z + 1) / 2 - 1)) * (Real.sqrt (1 - t ^ 2))⁻¹)
        = 2 * ((t * t ^ (2 * ((z + 1) / 2 - 1))) * (Real.sqrt (1 - t ^ 2))⁻¹) := by ring
      _ = 2 * (t ^ z / Real.sqrt (1 - t ^ 2)) := by rw [hpow, div_eq_mul_inv]
  have hbeta : ∫ u in Ioo (0 : ℝ) 1, g u = ProbabilityTheory.beta ((z + 1) / 2) (1 / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by norm_num)
  rw [hcongr, integral_const_mul, hbeta] at himg
  rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq] at himg
  have hsum_arg : (z + 1) / 2 + 1 / 2 = (z + 2) / 2 := by ring
  rw [hsum_arg] at himg
  calc ∫ t in Ioo (0 : ℝ) 1, t ^ z / Real.sqrt (1 - t ^ 2)
      = (2 * ∫ t in Ioo (0 : ℝ) 1, t ^ z / Real.sqrt (1 - t ^ 2)) / 2 := by ring
    _ = (Real.Gamma ((z + 1) / 2) * Real.sqrt Real.pi / Real.Gamma ((z + 2) / 2)) / 2 := by
        rw [← himg]
    _ = Real.sqrt Real.pi / 2 * Real.Gamma ((z + 1) / 2) / Real.Gamma ((z + 2) / 2) := by ring

private lemma analyticOnNhd_gamma_ratio :
    AnalyticOnNhd ℂ
      (fun z : ℂ ↦ (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((z + 1) / 2) /
        Complex.Gamma ((z + 2) / 2))
      {z : ℂ | ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0} := by
  have heq : (fun z : ℂ ↦ (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((z + 1) / 2) /
      Complex.Gamma ((z + 2) / 2)) =
      fun z : ℂ ↦ ((Real.sqrt Real.pi : ℂ) / 2) *
        (Complex.Gamma ((z + 1) / 2) * (Complex.Gamma ((z + 2) / 2))⁻¹) := by
    ext z; ring
  rw [heq]
  have hlin1 : AnalyticOnNhd ℂ (fun z : ℂ ↦ (z + 1) / 2) Set.univ :=
    ((by fun_prop : Differentiable ℂ (fun z : ℂ ↦ (z + 1) / 2)).differentiableOn).analyticOnNhd
      isOpen_univ
  have hinv : AnalyticOnNhd ℂ (fun z : ℂ ↦ (Complex.Gamma ((z + 2) / 2))⁻¹) Set.univ :=
    ((Complex.differentiable_one_div_Gamma.comp
      ((differentiable_id.add_const 2).div_const 2)).differentiableOn).analyticOnNhd isOpen_univ
  refine AnalyticOnNhd.mul analyticOnNhd_const
    (AnalyticOnNhd.mul ?_ (hinv.mono (Set.subset_univ _)))
  intro z hz
  have hne : ∀ k : ℕ, (z + 1) / 2 ≠ -(k : ℂ) := fun k hk ↦ by
    apply hz k
    linear_combination 2 * hk
  exact (Complex.analyticAt_Gamma hne).comp (f := fun w : ℂ ↦ (w + 1) / 2)
    (hlin1 z (Set.mem_univ z))

/-- Main complex extension (`HasSum` in normalized `Real.centralBinomHalf` form) valid on
`ℂ \ {-1, -3, -5, ...}`. -/
theorem hasSum_centralBinomHalf_div_linear {z : ℂ} (hz : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0) :
    HasSum (fun k : ℕ ↦ (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z))
      ((Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((z + 1) / 2) /
        Complex.Gamma ((z + 2) / 2)) := by
  let U : Set ℂ := {w : ℂ | ∀ k : ℕ, 2 * (k : ℂ) + 1 + w ≠ 0}
  let f : ℂ → ℂ := fun w ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + w)
  let g : ℂ → ℂ := fun w ↦
    (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((w + 1) / 2) / Complex.Gamma ((w + 2) / 2)
  have h1U : (1 : ℂ) ∈ U := fun k hk ↦ by
    have him : ((2 * (k : ℂ) + 1 + 1 : ℂ)).re = 2 * (k : ℝ) + 2 := by
      simp [Complex.add_re, Complex.mul_re]
      ring
    rw [hk, Complex.zero_re] at him
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hreal : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ) := fun x hx ↦ by
    have hsum_r : HasSum (fun k : ℕ ↦ Real.centralBinomHalf k / (2 * k + 1 + x))
        (Real.sqrt Real.pi / 2 * Real.Gamma ((x + 1) / 2) / Real.Gamma ((x + 2) / 2)) := by
      have hts := (tsum_centralBinomHalf_div_linear_eq_integral (by linarith : -1 < x)).trans
        (integral_rpow_div_sqrt_one_sub_sq (by linarith : -1 < x))
      exact hts ▸ (summable_centralBinomHalf_div_linear_real x).hasSum
    have hsum_c := (Complex.ofRealCLM.hasSum hsum_r).tsum_eq
    have hterm : (fun k : ℕ ↦
        Complex.ofRealCLM (Real.centralBinomHalf k / (2 * k + 1 + x))) =
        fun k : ℕ ↦ (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + (x : ℂ)) := by
      ext k; simp [Complex.ofRealCLM_apply]
    rw [hterm] at hsum_c
    rw [show f (x : ℂ) = ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + (x : ℂ)) from rfl,
      hsum_c]
    simp only [Complex.ofRealCLM_apply, g]
    have hG1 : ((Real.Gamma ((x + 1) / 2) : ℝ) : ℂ) = Complex.Gamma (((x : ℂ) + 1) / 2) := by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl
    have hG2 : ((Real.Gamma ((x + 2) / 2) : ℝ) : ℂ) = Complex.Gamma (((x : ℂ) + 2) / 2) := by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl
    push_cast
    rw [hG1, hG2]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), f w = g w := by
    have htend : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_nhdsWithin_of_tendsto_nhds Complex.continuous_ofReal.continuousAt, ?_⟩
      exact eventually_nhdsWithin_iff.mpr
        (Eventually.of_forall fun x hx ↦ Complex.ofReal_ne_one.mpr hx)
    refine htend.frequently ?_
    refine ((Eventually.filter_mono nhdsWithin_le_nhds) ?_).frequently
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx
    exact hreal x hx
  have heqOn := analyticOnNhd_centralBinom_series.eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_gamma_ratio isPreconnected_compl_neg_odd_nat h1U hfreq
  have hz_eq : f z = g z := heqOn hz
  change HasSum (fun k : ℕ ↦ (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z)) (g z)
  rw [← hz_eq]
  exact (summable_centralBinomHalf_div_linear z).hasSum

/-- `tsum` form of the main complex extension on `ℂ \ {-1, -3, -5, ...}`. -/
theorem tsum_centralBinomHalf_div_linear {z : ℂ} (hz : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0) :
    (∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z)) =
      (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((z + 1) / 2) /
        Complex.Gamma ((z + 2) / 2) :=
  (hasSum_centralBinomHalf_div_linear hz).tsum_eq

/-- Main complex extension in `Nat.centralBinom` form for `z ∈ ℂ \ {-1, -3, -5, ...}`. -/
theorem centralBinom_series_eq_gamma_ratio {z : ℂ} (hz : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z)))
      ((Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((z + 1) / 2) /
        Complex.Gamma ((z + 2) / 2)) :=
  (hasSum_centralBinomHalf_div_linear hz).congr_fun fun k ↦
    (centralBinomHalf_div_eq_complex k _).symm

/-- Real version of the main extension (`HasSum`, `Real.centralBinomHalf` form) for
`z ∈ ℝ \ {-1, -3, -5, ...}`. -/
theorem hasSum_centralBinomHalf_div_linear_real {z : ℝ}
    (hz : ∀ k : ℕ, 2 * (k : ℝ) + 1 + z ≠ 0) :
    HasSum (fun k : ℕ ↦ Real.centralBinomHalf k / (2 * k + 1 + z))
      (Real.sqrt Real.pi / 2 * Real.Gamma ((z + 1) / 2) / Real.Gamma ((z + 2) / 2)) := by
  have hzc : ∀ k : ℕ, 2 * (k : ℂ) + 1 + (z : ℂ) ≠ 0 := fun k hk ↦ by
    apply hz k
    have hre := congr_arg Complex.re hk
    simpa [Complex.add_re, Complex.mul_re] using hre
  have hc := Complex.reCLM.hasSum (hasSum_centralBinomHalf_div_linear hzc)
  refine (hc.congr_fun fun k ↦ ?_).trans_eq ?_
  · have hk : ((Real.centralBinomHalf k / (2 * k + 1 + z) : ℝ) : ℂ) =
        (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + (z : ℂ)) := by
      push_cast; rfl
    rw [Complex.reCLM_apply, ← hk, Complex.ofReal_re]
  · simp only [Complex.reCLM_apply]
    have hG1 : ((Real.Gamma ((z + 1) / 2) : ℝ) : ℂ) = Complex.Gamma (((z : ℂ) + 1) / 2) := by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl
    have hG2 : ((Real.Gamma ((z + 2) / 2) : ℝ) : ℂ) = Complex.Gamma (((z : ℂ) + 2) / 2) := by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl
    have hrhs : ((Real.sqrt Real.pi / 2 * Real.Gamma ((z + 1) / 2) /
        Real.Gamma ((z + 2) / 2) : ℝ) : ℂ) =
        (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma (((z : ℂ) + 1) / 2) /
          Complex.Gamma (((z : ℂ) + 2) / 2) := by
      push_cast
      rw [hG1, hG2]
    rw [← hrhs, Complex.ofReal_re]

/-- `tsum` form of the real extension for `z ∈ ℝ \ {-1, -3, -5, ...}`. -/
theorem tsum_centralBinomHalf_div_linear_real {z : ℝ}
    (hz : ∀ k : ℕ, 2 * (k : ℝ) + 1 + z ≠ 0) :
    (∑' k : ℕ, Real.centralBinomHalf k / (2 * k + 1 + z)) =
      Real.sqrt Real.pi / 2 * Real.Gamma ((z + 1) / 2) / Real.Gamma ((z + 2) / 2) :=
  (hasSum_centralBinomHalf_div_linear_real hz).tsum_eq

/-- Real version of the main extension (`HasSum`, `Nat.centralBinom` form) for
`z ∈ ℝ \ {-1, -3, -5, ...}`. -/
theorem centralBinom_series_eq_gamma_ratio_real {z : ℝ}
    (hz : ∀ k : ℕ, 2 * (k : ℝ) + 1 + z ≠ 0) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1 + z)))
      (Real.sqrt Real.pi / 2 * Real.Gamma ((z + 1) / 2) / Real.Gamma ((z + 2) / 2)) :=
  (hasSum_centralBinomHalf_div_linear_real hz).congr_fun fun k ↦
    (centralBinomHalf_div_eq_real k _).symm

/-! ### Legendre duplication, nonnegative integer series, and base identities -/

/-- Legendre's duplication formula in complex form
`Γ(2z) = π^(-1/2) * 2^(2z - 1) * Γ(z) * Γ(z + 1/2)`. -/
theorem gamma_duplication_complex (z : ℂ) :
    Complex.Gamma (2 * z) =
      (Real.pi : ℂ) ^ (-1 / 2 : ℂ) * (2 : ℂ) ^ (2 * z - 1) *
        Complex.Gamma z * Complex.Gamma (z + 1 / 2) := by
  have h := Complex.Gamma_mul_Gamma_add_half z
  have hpi : (Real.pi : ℂ) ^ (-1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℂ))⁻¹ := by
    rw [show (-1 / 2 : ℂ) = ↑(-1 / 2 : ℝ) by push_cast; ring,
      ← Complex.ofReal_cpow Real.pi_pos.le, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow, Complex.ofReal_inv]
  have h2 : (2 : ℂ) ^ (2 * z - 1) = ((2 : ℂ) ^ (1 - 2 * z))⁻¹ := by
    rw [← Complex.cpow_neg, neg_sub]
  have h2ne : (2 : ℂ) ^ (1 - 2 * z) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hpine : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  rw [hpi, h2]
  calc Complex.Gamma (2 * z)
      = (Complex.Gamma (2 * z) * (2 : ℂ) ^ (1 - 2 * z) * (Real.sqrt Real.pi : ℂ)) *
          ((Real.sqrt Real.pi : ℂ))⁻¹ * ((2 : ℂ) ^ (1 - 2 * z))⁻¹ := by
          field_simp [h2ne, hpine]
    _ = (Complex.Gamma z * Complex.Gamma (z + 1 / 2)) *
          ((Real.sqrt Real.pi : ℂ))⁻¹ * ((2 : ℂ) ^ (1 - 2 * z))⁻¹ := by rw [← h]
    _ = ((Real.sqrt Real.pi : ℂ))⁻¹ * ((2 : ℂ) ^ (1 - 2 * z))⁻¹ *
          Complex.Gamma z * Complex.Gamma (z + 1 / 2) := by ring

/-- Legendre's duplication formula in real form
`Γ(2z) = π^(-1/2) * 2^(2z - 1) * Γ(z) * Γ(z + 1/2)`. -/
theorem gamma_duplication_real (z : ℝ) :
    Real.Gamma (2 * z) =
      Real.pi ^ (-1 / 2 : ℝ) * (2 : ℝ) ^ (2 * z - 1) * Real.Gamma z * Real.Gamma (z + 1 / 2) := by
  rw [← Complex.ofReal_inj]
  have h := gamma_duplication_complex (z : ℂ)
  simp only [Complex.ofReal_mul]
  rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
    Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  exact h

/-- Specialization of the main identity to any nonnegative integer `n : ℕ`. -/
theorem centralBinom_series_nat (n : ℕ) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1 + n : ℝ)))
      (Real.sqrt Real.pi / 2 * Real.Gamma ((n + 1 : ℝ) / 2) / Real.Gamma ((n + 2 : ℝ) / 2)) := by
  have hn : ∀ k : ℕ, 2 * (k : ℝ) + 1 + (n : ℝ) ≠ 0 := fun k ↦ by positivity
  simpa only [add_assoc] using centralBinom_series_eq_gamma_ratio_real hn

/-- Normalized `Real.centralBinomHalf` version at any nonnegative integer `n : ℕ`. -/
theorem hasSum_centralBinomHalf_div_nat (n : ℕ) :
    HasSum (fun k : ℕ ↦ Real.centralBinomHalf k / (2 * k + 1 + n : ℝ))
      (Real.sqrt Real.pi / 2 * Real.Gamma ((n + 1 : ℝ) / 2) / Real.Gamma ((n + 2 : ℝ) / 2)) :=
  (centralBinom_series_nat n).congr_fun fun k ↦ centralBinomHalf_div_eq_real k _

/-- Duplication-formula evaluation of the Gamma ratio at even integers `n = 2l`. -/
theorem gamma_ratio_even_eq (l : ℕ) :
    Real.sqrt Real.pi / 2 * Real.Gamma ((2 * (l : ℝ) + 1) / 2) /
      Real.Gamma ((2 * (l : ℝ) + 2) / 2) = Real.centralBinomHalf l * Real.pi / 2 := by
  have h1 : (2 * (l : ℝ) + 1) / 2 = (l : ℝ) + 1 / 2 := by ring
  have h2 : (2 * (l : ℝ) + 2) / 2 = (l : ℝ) + 1 := by ring
  rw [h1, h2, Real.Gamma_nat_add_half_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hfac : ((2 * l)! : ℝ) = (Nat.centralBinom l : ℝ) * (l ! : ℝ) ^ 2 := by
    have hnat : Nat.centralBinom l * l ! * l ! = (2 * l)! := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left l zero_lt_two)
      rw [show 2 * l - l = l by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
      exact h
    have hr : (Nat.centralBinom l : ℝ) * (l ! : ℝ) * (l ! : ℝ) = ((2 * l)! : ℝ) := by
      exact_mod_cast hnat
    linarith [show (Nat.centralBinom l : ℝ) * (l ! : ℝ) * (l ! : ℝ) =
      (Nat.centralBinom l : ℝ) * (l ! : ℝ) ^ 2 by ring]
  rw [Real.centralBinomHalf_def, hfac]
  have hl_ne : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have h4_ne : (4 : ℝ) ^ l ≠ 0 := by positivity
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  field_simp [hl_ne, h4_ne]
  calc Real.sqrt Real.pi ^ 2 * (Nat.centralBinom l : ℝ)
      = (Real.sqrt Real.pi * Real.sqrt Real.pi) * (Nat.centralBinom l : ℝ) := by ring
    _ = Real.pi * (Nat.centralBinom l : ℝ) := by rw [hsq]
    _ = (Nat.centralBinom l : ℝ) * Real.pi := by ring

/-- Duplication-formula evaluation of the Gamma ratio at odd integers `n = 2l + 1`. -/
theorem gamma_ratio_odd_eq (l : ℕ) :
    Real.sqrt Real.pi / 2 * Real.Gamma ((2 * (l : ℝ) + 2) / 2) /
      Real.Gamma ((2 * (l : ℝ) + 3) / 2) =
      2 ^ (2 * l) / ((2 * l + 1 : ℝ) * (Nat.centralBinom l : ℝ)) := by
  have h1 : (2 * (l : ℝ) + 2) / 2 = (l : ℝ) + 1 := by ring
  have h2 : (2 * (l : ℝ) + 3) / 2 = ((l + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
  rw [h1, h2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_add_half_eq_factorial]
  have hfac : ((2 * (l + 1))! : ℝ) =
      (2 * (l : ℝ) + 2) * (2 * (l : ℝ) + 1) * ((Nat.centralBinom l : ℝ) * (l ! : ℝ) ^ 2) := by
    have hnat :
        (2 * (l + 1))! = (2 * l + 2) * (2 * l + 1) * (Nat.centralBinom l * l ! * l !) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left l zero_lt_two)
      rw [show 2 * l - l = l by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
      rw [show 2 * (l + 1) = (2 * l + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ, h]
      ring
    have hr : ((2 * (l + 1))! : ℝ) =
        ((2 * l + 2 : ℕ) : ℝ) * ((2 * l + 1 : ℕ) : ℝ) *
          ((Nat.centralBinom l : ℝ) * (l ! : ℝ) * (l ! : ℝ)) := by
      exact_mod_cast hnat
    push_cast at hr
    linarith [show (Nat.centralBinom l : ℝ) * (l ! : ℝ) * (l ! : ℝ) =
      (Nat.centralBinom l : ℝ) * (l ! : ℝ) ^ 2 by ring]
  rw [hfac, Nat.factorial_succ]
  push_cast
  have hl_ne : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hcb_ne : (Nat.centralBinom l : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero l)
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h4 : (4 : ℝ) ^ (l + 1) = 4 * (2 : ℝ) ^ (2 * l) := by
    rw [pow_succ', show (4 : ℝ) ^ l = 2 ^ (2 * l) by rw [pow_mul]; norm_num]
  rw [h4]
  field_simp [hl_ne, hcb_ne, hpi_ne]
  ring

/-- Even-index series evaluation in normalized `Real.centralBinomHalf` form. -/
theorem hasSum_inv_two_mul_add_two_mul_add_one (l : ℕ) :
    HasSum (fun k : ℕ ↦ Real.centralBinomHalf k / (2 * k + 2 * l + 1 : ℝ))
      (Real.centralBinomHalf l * Real.pi / 2) := by
  have h := hasSum_centralBinomHalf_div_nat (2 * l)
  rw [show ((2 * l : ℕ) : ℝ) = 2 * (l : ℝ) by push_cast; ring] at h
  rw [gamma_ratio_even_eq l] at h
  refine h.congr_fun fun k ↦ ?_
  congr 1
  ring

/-- Even-index series evaluation in `Nat.centralBinom` form. -/
theorem hasSum_centralBinom_div_two_mul_add_two_mul_add_one (l : ℕ) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 2 * l + 1 : ℝ)))
      ((Nat.centralBinom l : ℝ) * Real.pi / 2 ^ (2 * l + 1)) := by
  have h := (hasSum_inv_two_mul_add_two_mul_add_one l).congr_fun fun k ↦
    (centralBinomHalf_div_eq_real k _).symm
  refine h.trans_eq ?_
  rw [Real.centralBinomHalf_def, div_mul_eq_mul_div, div_div,
    show (4 : ℝ) ^ l * 2 = 2 ^ (2 * l + 1) by
      rw [pow_succ, show (4 : ℝ) ^ l = 2 ^ (2 * l) by rw [pow_mul]; norm_num]]

/-- Odd-index series evaluation in normalized `Real.centralBinomHalf` form. -/
theorem hasSum_inv_two_mul_add_two_mul_add_two (l : ℕ) :
    HasSum (fun k : ℕ ↦ Real.centralBinomHalf k / (2 * k + 2 * l + 2 : ℝ))
      (2 ^ (2 * l) / ((2 * l + 1 : ℝ) * (Nat.centralBinom l : ℝ))) := by
  have h := hasSum_centralBinomHalf_div_nat (2 * l + 1)
  have hcast1 : (((2 * l + 1 : ℕ) : ℝ) + 1) / 2 = (2 * (l : ℝ) + 2) / 2 := by push_cast; ring
  have hcast2 : (((2 * l + 1 : ℕ) : ℝ) + 2) / 2 = (2 * (l : ℝ) + 3) / 2 := by push_cast; ring
  rw [hcast1, hcast2, gamma_ratio_odd_eq l] at h
  refine h.congr_fun fun k ↦ ?_
  congr 1
  push_cast
  ring

/-- Odd-index series evaluation in `Nat.centralBinom` form. -/
theorem hasSum_centralBinom_div_two_mul_add_two_mul_add_two (l : ℕ) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 2 * l + 2 : ℝ)))
      (2 ^ (2 * l) / ((2 * l + 1 : ℝ) * (Nat.centralBinom l : ℝ))) :=
  (hasSum_inv_two_mul_add_two_mul_add_two l).congr_fun fun k ↦
    (centralBinomHalf_div_eq_real k _).symm

/-- Base identity `∑ c_k / (2k + 1) = π / 2`. -/
theorem hasSum_inv_two_mul_add_one :
    HasSum (fun k : ℕ ↦ Real.centralBinomHalf k / (2 * k + 1 : ℝ)) (Real.pi / 2) := by
  simpa using hasSum_inv_two_mul_add_two_mul_add_one 0

/-- Base identity `∑ (2k choose k) / (4^k (2k + 1)) = π / 2`. -/
theorem hasSum_centralBinom_div_two_mul_add_one :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1 : ℝ))) (Real.pi / 2) :=
  hasSum_inv_two_mul_add_one.congr_fun fun k ↦ (centralBinomHalf_div_eq_real k _).symm

/-- Base identity `∑ c_k / (2k + 2) = 1`. -/
theorem hasSum_inv_two_mul_add_two :
    HasSum (fun k : ℕ ↦ Real.centralBinomHalf k / (2 * k + 2 : ℝ)) 1 := by
  simpa using hasSum_inv_two_mul_add_two_mul_add_two 0

/-- Base identity `∑ (2k choose k) / (4^k (2k + 2)) = 1`. -/
theorem hasSum_centralBinom_div_two_mul_add_two :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 2 : ℝ))) 1 :=
  hasSum_inv_two_mul_add_two.congr_fun fun k ↦ (centralBinomHalf_div_eq_real k _).symm

/-! ### Negative even integers, quarter-integers, and imaginary-axis identities -/

/-- Vanishing of the series at negative even parameters `z = -2m` (`m ≥ 1`). -/
theorem hasSum_centralBinom_series_neg_two_mul {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ Real.centralBinomHalf k / (2 * (k : ℝ) + 1 - 2 * m)) 0 := by
  have hz : ∀ k : ℕ, 2 * (k : ℝ) + 1 + (-(2 * (m : ℝ))) ≠ 0 := fun k hk ↦ by
    have hZ : (2 * (k : ℤ) + 1 + -(2 * (m : ℤ))) = 0 := by exact_mod_cast hk
    omega
  have h := hasSum_centralBinomHalf_div_linear_real hz
  have harg : (-(2 * (m : ℝ)) + 2) / 2 = -((m - 1 : ℕ) : ℝ) := by
    have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have : (m - 1 : ℕ) + 1 = m := Nat.sub_add_cancel hm
      have hr : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
      linarith
    rw [hsub]
    ring
  rw [harg, Real.Gamma_neg_nat_eq_zero, div_zero] at h
  refine h.congr_fun fun k ↦ ?_
  ring_nf

/-- `tsum` form of the vanishing at negative even parameters `z = -2m` (`m ≥ 1`). -/
theorem centralBinom_series_neg_two_mul {m : ℕ} (hm : 1 ≤ m) :
    ∑' k : ℕ, Real.centralBinomHalf k / (2 * (k : ℝ) + 1 - 2 * m) = 0 :=
  (hasSum_centralBinom_series_neg_two_mul hm).tsum_eq

/-- Vanishing of `(2k choose k) / (4^k (2k + 1 - 2m))` at negative even parameters `z = -2m`
(`1 ≤ m`, `HasSum` form). -/
theorem hasSum_centralBinom_neg_two_mul {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * (k : ℝ) + 1 - 2 * m))) 0 :=
  (hasSum_centralBinom_series_neg_two_mul hm).congr_fun fun k ↦
    (centralBinomHalf_div_eq_real k _).symm

/-- `tsum` form of the vanishing of `(2k choose k) / (4^k (2k + 1 - 2m))` for `1 ≤ m`. -/
theorem tsum_centralBinom_neg_two_mul {m : ℕ} (hm : 1 ≤ m) :
    ∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * (k : ℝ) + 1 - 2 * m)) = 0 :=
  (hasSum_centralBinom_neg_two_mul hm).tsum_eq

private lemma gamma_three_fourths_mul_gamma_one_fourth :
    Real.Gamma (1 / 4 : ℝ) * Real.Gamma (3 / 4 : ℝ) = Real.sqrt 2 * Real.pi := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
  rw [h]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]
  linarith [hsq]

/-- Exact evaluation at `z = -1 / 2`:
`∑' k, c_k / (2k + 1 / 2) = Γ(1 / 4)^2 / (2 √(2π))`. -/
theorem centralBinom_series_one_half :
    ∑' k : ℕ, Real.centralBinomHalf k / (2 * (k : ℝ) + 1 / 2) =
      Real.Gamma (1 / 4) ^ 2 / (2 * Real.sqrt (2 * Real.pi)) := by
  have hz : ∀ k : ℕ, 2 * (k : ℝ) + 1 + (-1 / 2 : ℝ) ≠ 0 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := tsum_centralBinomHalf_div_linear_real hz
  have h1 : ((-1 / 2 : ℝ) + 1) / 2 = 1 / 4 := by norm_num
  have h2 : ((-1 / 2 : ℝ) + 2) / 2 = 3 / 4 := by norm_num
  rw [h1, h2] at h
  have hcongr : (∑' k : ℕ, Real.centralBinomHalf k / (2 * (k : ℝ) + 1 / 2)) =
      ∑' k : ℕ, Real.centralBinomHalf k / (2 * k + 1 + (-1 / 2 : ℝ)) := by
    congr 1; ext k; ring_nf
  rw [hcongr, h]
  have hg3 : 0 < Real.Gamma (3 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hprod := gamma_three_fourths_mul_gamma_one_fourth
  have hsqrt_mul : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  have hpisq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  rw [hsqrt_mul]
  field_simp [hg3.ne']
  rw [sq, hpisq, mul_comm Real.pi (Real.sqrt 2), hprod]

/-- Exact evaluation of `∑' k, (2k choose k) / (4^k (2k + 1 / 2))` at `z = -1 / 2`. -/
theorem tsum_centralBinom_one_half :
    ∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * (k : ℝ) + 1 / 2)) =
      Real.Gamma (1 / 4) ^ 2 / (2 * Real.sqrt (2 * Real.pi)) := by
  simp_rw [← centralBinomHalf_div_eq_real]
  exact centralBinom_series_one_half

/-- Exact evaluation at `z = -3 / 2`:
`∑' k, c_k / (2k - 1 / 2) = -(2π)^(3/2) / Γ(1 / 4)^2`. -/
theorem centralBinom_series_neg_one_half :
    ∑' k : ℕ, Real.centralBinomHalf k / (2 * (k : ℝ) - 1 / 2) =
      -((2 * Real.pi) ^ (3 / 2 : ℝ)) / Real.Gamma (1 / 4) ^ 2 := by
  have hz : ∀ k : ℕ, 2 * (k : ℝ) + 1 + (-3 / 2 : ℝ) ≠ 0 := fun k ↦ by
    cases k with
    | zero => norm_num
    | succ m => push_cast; linarith
  have h := tsum_centralBinomHalf_div_linear_real hz
  have h1 : ((-3 / 2 : ℝ) + 1) / 2 = -1 / 4 := by norm_num
  have h2 : ((-3 / 2 : ℝ) + 2) / 2 = 1 / 4 := by norm_num
  rw [h1, h2] at h
  have hcongr : (∑' k : ℕ, Real.centralBinomHalf k / (2 * (k : ℝ) - 1 / 2)) =
      ∑' k : ℕ, Real.centralBinomHalf k / (2 * k + 1 + (-3 / 2 : ℝ)) := by
    congr 1; ext k; ring_nf
  rw [hcongr, h]
  have hrec : Real.Gamma (3 / 4 : ℝ) = (-1 / 4 : ℝ) * Real.Gamma (-1 / 4 : ℝ) := by
    simpa [show (-1 / 4 : ℝ) + 1 = 3 / 4 by norm_num] using
      Real.Gamma_add_one (by norm_num : (-1 / 4 : ℝ) ≠ 0)
  have hg1 : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hprod := gamma_three_fourths_mul_gamma_one_fourth
  have hrpow : (2 * Real.pi) ^ (3 / 2 : ℝ) =
      (2 * Real.pi) * (Real.sqrt 2 * Real.sqrt Real.pi) := by
    have hpos : 0 < 2 * Real.pi := by positivity
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num) Real.pi]
  have hpisq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  rw [hrpow]
  have hg_neg : Real.Gamma (-1 / 4 : ℝ) = -4 * Real.Gamma (3 / 4 : ℝ) := by linarith
  rw [hg_neg]
  field_simp [hg1.ne']
  have hmul : Real.Gamma (3 / 4) * Real.Gamma (1 / 4) = Real.sqrt 2 * Real.pi := by
    rw [mul_comm]; exact hprod
  calc -(4 * Real.Gamma (3 / 4) * Real.Gamma (1 / 4))
      = -(4 * (Real.Gamma (3 / 4) * Real.Gamma (1 / 4))) := by ring
    _ = -(4 * (Real.sqrt 2 * Real.pi)) := by rw [hmul]
    _ = -(2 ^ 2 * Real.pi * Real.sqrt 2) := by ring

/-- Exact evaluation of `∑' k, (2k choose k) / (4^k (2k - 1 / 2))` at `z = -3 / 2`. -/
theorem tsum_centralBinom_neg_one_half :
    ∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * (k : ℝ) - 1 / 2)) =
      -((2 * Real.pi) ^ (3 / 2 : ℝ)) / Real.Gamma (1 / 4) ^ 2 := by
  simp_rw [← centralBinomHalf_div_eq_real]
  exact centralBinom_series_neg_one_half

/-- Imaginary-axis modulus identity `‖Γ(1 / 2 + i y)‖^2 = π / cosh(π y)`. -/
theorem norm_sq_Gamma_one_half_add_mul_I (y : ℝ) :
    ‖Complex.Gamma (1 / 2 + (y : ℂ) * Complex.I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * y) := by
  let s : ℂ := 1 / 2 + (y : ℂ) * Complex.I
  have hconj : starRingEnd ℂ s = 1 - s := by
    apply Complex.ext
    · simp [s]; norm_num
    · simp [s]
  have hprod : ((‖Complex.Gamma s‖ ^ 2 : ℝ) : ℂ) = Complex.Gamma s * Complex.Gamma (1 - s) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm,
      ← Complex.Gamma_conj, hconj]
  rw [Complex.Gamma_mul_Gamma_one_sub s] at hprod
  have hsin : Complex.sin ((Real.pi : ℂ) * s) = (Real.cosh (Real.pi * y) : ℂ) := by
    have harg : (Real.pi : ℂ) * s = ((Real.pi * y : ℂ) * Complex.I) + Real.pi / 2 := by
      dsimp only [s]; ring
    rw [harg, Complex.sin_add_pi_div_two, Complex.cos_mul_I]
    norm_cast
  rw [hsin, ← Complex.ofReal_div] at hprod
  have hre := congr_arg Complex.re hprod
  rw [Complex.ofReal_re, Complex.ofReal_re] at hre
  exact hre

/-- Imaginary-axis modulus identity `‖Γ(1 + i y)‖^2 = π y / sinh(π y)` for `y ≠ 0`. -/
theorem norm_sq_Gamma_one_add_mul_I {y : ℝ} (hy : y ≠ 0) :
    ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ ^ 2 = Real.pi * y / Real.sinh (Real.pi * y) := by
  let s : ℂ := (y : ℂ) * Complex.I
  have hs_ne : s ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy) Complex.I_ne_zero
  have hconj : starRingEnd ℂ s = -s := by
    apply Complex.ext
    · simp [s]
    · simp [s]
  have hrec1 : Complex.Gamma (1 + s) = s * Complex.Gamma s := by
    rw [add_comm, Complex.Gamma_add_one s hs_ne]
  have hrec2 : Complex.Gamma (1 - s) = (-s) * Complex.Gamma (-s) := by
    rw [sub_eq_add_neg, add_comm, Complex.Gamma_add_one (-s) (neg_ne_zero.mpr hs_ne)]
  have hnorm_mul : ‖Complex.Gamma (1 + s)‖ ^ 2 = y ^ 2 * ‖Complex.Gamma s‖ ^ 2 := by
    rw [hrec1, norm_mul, mul_pow]
    have hns : ‖s‖ = |y| := by simp [s]
    rw [hns, sq_abs]
  have hprod : (-s) * ((‖Complex.Gamma s‖ ^ 2 : ℝ) : ℂ) =
      Complex.Gamma s * Complex.Gamma (1 - s) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm,
      ← Complex.Gamma_conj, hconj, hrec2]
    ring
  rw [Complex.Gamma_mul_Gamma_one_sub s] at hprod
  have hsin : Complex.sin ((Real.pi : ℂ) * s) = (Real.sinh (Real.pi * y) : ℂ) * Complex.I := by
    rw [show (Real.pi : ℂ) * s = ((Real.pi * y : ℂ)) * Complex.I by dsimp only [s]; ring,
      Complex.sin_mul_I]
    norm_cast
  rw [hsin] at hprod
  have hsinh_ne : Real.sinh (Real.pi * y) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hy)
  have hval : y * ‖Complex.Gamma s‖ ^ 2 = Real.pi / Real.sinh (Real.pi * y) := by
    have hre := congr_arg (fun z : ℂ ↦ (z * Complex.I).re) hprod
    simp only [s] at hre
    have hlhs : ((-(y * Complex.I) * ((‖Complex.Gamma ((y : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)) *
        Complex.I).re = y * ‖Complex.Gamma ((y : ℂ) * Complex.I)‖ ^ 2 := by
      have : (-(y * Complex.I) * ((‖Complex.Gamma ((y : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)) *
          Complex.I = ((y * ‖Complex.Gamma ((y : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
        calc (-(y * Complex.I) * ((‖Complex.Gamma ((y : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)) *
              Complex.I
            = -((y : ℂ) * ((‖Complex.Gamma ((y : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)) *
                (Complex.I * Complex.I) := by ring
          _ = ((y * ‖Complex.Gamma ((y : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.I_mul_I]; push_cast; ring
      rw [this, Complex.ofReal_re]
    have hrhs : ((Real.pi : ℂ) / ((Real.sinh (Real.pi * y) : ℂ) * Complex.I) *
        Complex.I).re = Real.pi / Real.sinh (Real.pi * y) := by
      have hdiv : (Real.pi : ℂ) / ((Real.sinh (Real.pi * y) : ℂ) * Complex.I) * Complex.I =
          ((Real.pi / Real.sinh (Real.pi * y) : ℝ) : ℂ) := by
        push_cast
        field_simp [Complex.I_ne_zero, hsinh_ne]
      rw [hdiv, Complex.ofReal_re]
    rw [hlhs, hrhs] at hre
    exact hre
  calc ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ ^ 2
      = y ^ 2 * ‖Complex.Gamma s‖ ^ 2 := hnorm_mul
    _ = y * (y * ‖Complex.Gamma s‖ ^ 2) := by ring
    _ = y * (Real.pi / Real.sinh (Real.pi * y)) := by rw [hval]
    _ = Real.pi * y / Real.sinh (Real.pi * y) := by ring

/-- Imaginary-axis squared modulus identity `‖∑ c_k / (2k + 1 + i y)‖^2 = (π / (2y)) tanh(πy / 2)`
for `y ≠ 0`. -/
theorem norm_sq_centralBinom_series_mul_I {y : ℝ} (hy : y ≠ 0) :
    ‖∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + (y : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / (2 * y) * Real.tanh (Real.pi * y / 2) := by
  have hz : ∀ k : ℕ, 2 * (k : ℂ) + 1 + (y : ℂ) * Complex.I ≠ 0 := fun k hk ↦ by
    have him : (2 * (k : ℂ) + 1 + (y : ℂ) * Complex.I).im = y := by simp
    have hzero : (2 * (k : ℂ) + 1 + (y : ℂ) * Complex.I).im = 0 := by
      rw [hk, Complex.zero_im]
    exact hy (him.symm.trans hzero)
  rw [tsum_centralBinomHalf_div_linear hz]
  have h1 : ((y : ℂ) * Complex.I + 1) / 2 = 1 / 2 + ((y / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : ((y : ℂ) * Complex.I + 2) / 2 = 1 + ((y / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, norm_div, norm_mul, div_pow, mul_pow]
  have hpref : ‖(Real.sqrt Real.pi : ℂ) / 2‖ ^ 2 = Real.pi / 4 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg Real.pi), show ‖(2 : ℂ)‖ = 2 by norm_num, div_pow,
      Real.sq_sqrt Real.pi_pos.le]
    norm_num
  have hy2 : y / 2 ≠ 0 := div_ne_zero hy two_ne_zero
  rw [hpref, norm_sq_Gamma_one_half_add_mul_I (y / 2), norm_sq_Gamma_one_add_mul_I hy2]
  have harg : Real.pi * (y / 2) = Real.pi * y / 2 := by ring
  rw [harg, Real.tanh_eq_sinh_div_cosh]
  have hcosh_ne : Real.cosh (Real.pi * y / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hsinh_ne : Real.sinh (Real.pi * y / 2) ≠ 0 :=
    Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero hy) two_ne_zero)
  field_simp [hy, hcosh_ne, hsinh_ne, Real.pi_ne_zero]
  norm_num

/-- Imaginary-axis squared modulus identity for `∑' k, (2k choose k) / (4^k (2k + 1 + i y))`
when `y ≠ 0`. -/
theorem norm_sq_centralBinom_div_four_pow_mul_I {y : ℝ} (hy : y ≠ 0) :
    ‖∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + (y : ℂ) * Complex.I))‖ ^ 2 =
      Real.pi / (2 * y) * Real.tanh (Real.pi * y / 2) := by
  simp_rw [← centralBinomHalf_div_eq_complex]
  exact norm_sq_centralBinom_series_mul_I hy

/-- Limit as `y → 0` recovering `(π / 2)^2` from the imaginary-axis identity. -/
theorem tendsto_pi_div_two_mul_tanh_nhdsNE_zero :
    Tendsto (fun y : ℝ ↦ Real.pi / (2 * y) * Real.tanh (Real.pi * y / 2))
      (𝓝[≠] 0) (𝓝 (Real.pi ^ 2 / 4)) := by
  have hslope : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
    have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
    simp only [Real.cosh_zero, Real.sinh_zero, sub_zero, zero_add, smul_eq_mul] at h
    exact h.congr fun u ↦ by ring
  have hmap : Tendsto (fun y : ℝ ↦ Real.pi * y / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun y hy ↦
      div_ne_zero (mul_ne_zero Real.pi_ne_zero hy) two_ne_zero)⟩
    have hcont : Continuous (fun y : ℝ ↦ Real.pi * y / 2) := by fun_prop
    simpa [mul_zero, zero_div] using
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hsinh_lim : Tendsto (fun y : ℝ ↦ Real.sinh (Real.pi * y / 2) / (Real.pi * y / 2))
      (𝓝[≠] 0) (𝓝 1) := hslope.comp hmap
  have hcosh_lim : Tendsto (fun y : ℝ ↦ Real.cosh (Real.pi * y / 2)) (𝓝[≠] 0) (𝓝 1) := by
    have hcont : Continuous (fun y : ℝ ↦ Real.cosh (Real.pi * y / 2)) := by fun_prop
    simpa [mul_zero, zero_div, Real.cosh_zero] using
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun y : ℝ ↦ (Real.pi ^ 2 / 4) *
        (Real.sinh (Real.pi * y / 2) / (Real.pi * y / 2)) / Real.cosh (Real.pi * y / 2))
      (𝓝[≠] 0) (𝓝 ((Real.pi ^ 2 / 4) * 1 / 1)) :=
    (tendsto_const_nhds.mul hsinh_lim).div hcosh_lim one_ne_zero
  rw [mul_one, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hy
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hy, Real.pi_ne_zero]
  norm_num

end Papers.arxiv_2511_00109

end
