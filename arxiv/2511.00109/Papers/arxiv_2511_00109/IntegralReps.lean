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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Papers.arxiv_2511_00109.Basic
public import Papers.arxiv_2511_00109.BellPolygamma
public import Papers.arxiv_2511_00109.BellSeries
public import Papers.arxiv_2511_00109.TransformIntegrals

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integral Representations and Higher-Order Beta Evaluations

This module formalizes Section 6 of Karl Dilcher and Christophe Vignat, *Further Classes of
Series Involving Central Binomial Coefficients* (`arXiv:2511.00109v1`), developing integral
representations for weighted central binomial power series via Boyadzhiev's binomial transform,
their full extension to the open unit disc and boundary point $z = 1$, the $\arcsin$ example, the
Bell-polynomial evaluation of $\int_0^1 (\log x)^p / \sqrt{1 - x^2}\,\mathrm{d}x$, and the
two-parameter extension in terms of Euler's beta function and its analytic continuation. All
theorems in this module hold under standard Lean axioms.

## Main declarations

- **Log-power central binomial integral representations (`thm:6.1`, `(6.2)`, `(6.4)`, `(6.9)`)**:
  `hasSum_centralBinom_mul_pow_div_pow_eq_integral_of_boyadzhiev`,
  `hasSum_centralBinom_mul_pow_div_pow_eq_integral`,
  `tsum_centralBinom_mul_pow_div_pow_eq_integral`,
  `hasSum_centralBinom_div_pow_mul_z_eq_integral`,
  `tsum_centralBinom_div_pow_mul_z_eq_integral`,
  `hasSum_centralBinom_div_pow_eq_integral_one`,
  `tsum_centralBinom_div_pow_eq_integral_one`,
  `integral_log_pow_div_sqrt_one_sub_sq_eq_tsum`.
- **Arcsin example**: `hasSum_centralBinom_mul_sq_div_odd_eq_arcsin_div`,
  `tsum_centralBinom_mul_sq_div_odd_eq_arcsin_div`,
  `integral_inv_sqrt_one_sub_mul_sq_eq_arcsin_div`,
  `hasSum_centralBinom_div_four_pow_mul_odd_eq_pi_div_two`.
- **Corollary 6.2 (`(6.5)`)**: `integral_log_pow_div_sqrt_one_sub_sq_eq_bell`,
  `integral_log_pow_div_sqrt_one_sub_sq_eq_bell_real`.
- **Theorem 6.3 (`(6.6)`, `(6.7)`, `(6.9)`)**: `meromorphicBetaHalf`, `meromorphicBetaHalf_def`,
  `meromorphicBetaHalf_eq_betaIntegral`, `analyticOnNhd_meromorphicBetaHalf`,
  `integral_rpow_log_pow_div_sqrt_one_sub_sq_eq_iteratedDeriv_betaIntegral`,
  `hasSum_centralBinom_div_pow_eq_iteratedDeriv_meromorphicBetaHalf`,
  `tsum_centralBinom_div_pow_eq_iteratedDeriv_meromorphicBetaHalf`,
  `hasSum_centralBinom_div_pow_eq_iteratedDeriv_betaIntegral`,
  `tsum_centralBinom_div_pow_eq_iteratedDeriv_betaIntegral`,
  `hasSum_tsum_centralBinom_div_pow_eq_meromorphicBetaHalf`,
  `tsum_tsum_centralBinom_div_pow_eq_meromorphicBetaHalf`,
  `hasSum_tsum_centralBinom_div_pow_eq_betaIntegral`.

## Source correspondence

From `further6.tex` (Section 6, `arXiv:2511.00109v1`):

- Eq. `(6.4)` and proof of `thm:6.1`:
  `hasSum_centralBinom_mul_pow_div_pow_eq_integral_of_boyadzhiev` (on `‖2z/(z+1)‖ < 1`),
  extended to `‖z‖ < 1` in `hasSum_centralBinom_div_pow_mul_z_eq_integral` (`(6.2)`) and at
  `z = 1` in `hasSum_centralBinom_div_pow_eq_integral_one`.
- `arcsin` Example (`p = 0`, `z = y^2`, and `y = 1`):
  `hasSum_centralBinom_mul_sq_div_odd_eq_arcsin_div`,
  `tsum_centralBinom_mul_sq_div_odd_eq_arcsin_div`,
  `integral_inv_sqrt_one_sub_mul_sq_eq_arcsin_div`,
  `hasSum_centralBinom_div_four_pow_mul_odd_eq_pi_div_two`.
- `cor:6.2` / eq. `(6.5)`: `integral_log_pow_div_sqrt_one_sub_sq_eq_bell`,
  `integral_log_pow_div_sqrt_one_sub_sq_eq_bell_real`.
- `thm:6.3` / eqs. `(6.6)`–`(6.7)` & `(6.9)`: `hasSum_centralBinom_mul_pow_div_pow_eq_integral`
  and `tsum_centralBinom_mul_pow_div_pow_eq_integral` for `(6.9)` (`0 < w.re`, `‖z‖ < 1`),
  `integral_rpow_log_pow_div_sqrt_one_sub_sq_eq_iteratedDeriv_betaIntegral` for the $z = 1$
  Prudnikov evaluation, `hasSum_centralBinom_div_pow_eq_iteratedDeriv_meromorphicBetaHalf` and
  `hasSum_centralBinom_div_pow_eq_iteratedDeriv_betaIntegral` for `(6.6)`, and
  `hasSum_tsum_centralBinom_div_pow_eq_meromorphicBetaHalf` and
  `hasSum_tsum_centralBinom_div_pow_eq_betaIntegral` for `(6.7)`.

## Formalization Notes

- In `further6.tex` (`arXiv:2511.00109v1`), Theorem 6.1 (`(6.2)`) omits the convergence domain
  hypothesis on $z$ ($|z| < 1$ or $|z| \le 1$), whereas the series diverges for $|z| > 1$ (and
  `(6.1)` / `(6.4)` used in its proof require $\|2z/(z+1)\| < 1$, e.g. $|z| < 1/3$).
- In Theorem 6.3 (`(6.7)`), the Maclaurin expansion in $z$ holds on the open disc
  $\|z\| < \inf_{k \in \mathbb{N}} \|2k + w\|$ (equivalently $\forall k \in \mathbb{N},\,
  \|z\| < \|2k + w\|$, avoiding the poles of $B(\frac{1}{2}, \frac{w - z}{2})$).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators Nat Real

namespace Papers.arxiv_2511_00109

/-! ### Helper Bounds and Integrability for Log-Power Integrals -/

private lemma re_one_sub_mul_sq_pos {z : ℂ} (hz : ‖z‖ < 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < (1 - z * (x : ℂ) ^ 2).re := by
  have hnorm : ‖z * (x : ℂ) ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.1]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    nlinarith [norm_nonneg z, sq_nonneg x]
  have hre : |((z * (x : ℂ) ^ 2).re)| ≤ ‖z * (x : ℂ) ^ 2‖ := Complex.abs_re_le_norm _
  rw [Complex.sub_re, Complex.one_re]
  linarith [(abs_le.mp hre).2]

private lemma norm_one_sub_mul_sq_inv_half_le {z : ℂ} (hz : ‖z‖ < 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖(1 - z * (x : ℂ) ^ 2) ^ (-1 / 2 : ℂ)‖ ≤ (1 - ‖z‖) ^ (-1 / 2 : ℝ) := by
  have hre : 0 < (1 - z * (x : ℂ) ^ 2).re := re_one_sub_mul_sq_pos hz hx
  have hne : 1 - z * (x : ℂ) ^ 2 ≠ 0 := by intro h; simp [h] at hre
  rw [Complex.norm_cpow_of_ne_zero hne]
  have hre_cpow : (-1 / 2 : ℂ).re = -1 / 2 := by simp
  have him_cpow : (-1 / 2 : ℂ).im = 0 := by simp
  rw [hre_cpow, him_cpow, mul_zero, Real.exp_zero, div_one]
  have hlow : 1 - ‖z‖ ≤ ‖1 - z * (x : ℂ) ^ 2‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (z * (x : ℂ) ^ 2)
    have hzx : ‖z * (x : ℂ) ^ 2‖ ≤ ‖z‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.1]
      exact mul_le_of_le_one_right (norm_nonneg z) (by nlinarith [hx.1, hx.2])
    rw [norm_one] at htri
    linarith
  exact Real.rpow_le_rpow_of_nonpos (by linarith) hlow (by norm_num)

private lemma intervalIntegrable_cpow_mul_log_pow_div_sqrt (p : ℕ) {w : ℂ} (hw : 0 < w.re)
    {z : ℂ} (hz : ‖z‖ < 1) :
    IntervalIntegrable
      (fun x : ℝ ↦ (x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p *
        (1 - z * (x : ℂ) ^ 2) ^ (-1 / 2 : ℂ))
      volume 0 1 := by
  have hint0 := intervalIntegrable_cpow_mul_log_pow p hw
  let C : ℝ := (1 - ‖z‖) ^ (-1 / 2 : ℝ)
  have hC : 0 ≤ C := Real.rpow_nonneg (by linarith) _
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hint0 ⊢
  refine (hint0.norm.const_mul C).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine (ContinuousOn.mul ?_ ?_).mul ?_
    · refine continuousOn_of_forall_continuousAt fun x hx ↦ ?_
      exact Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hx.1.ne')
    · refine (Complex.continuous_ofReal.continuousOn.comp ?_
        (Set.mapsTo_univ _ _)).pow p
      exact Real.continuousOn_log.mono fun x hx ↦ hx.1.ne'
    · refine ContinuousOn.cpow_const (by fun_prop) fun x hx ↦ ?_
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (re_one_sub_mul_sq_pos hz ⟨hx.1.le, hx.2.le⟩))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_mul, mul_comm C]
    gcongr
    exact norm_one_sub_mul_sq_inv_half_le hz ⟨hx.1.le, hx.2.le⟩

private lemma intervalIntegrable_cpow_mul_log_pow_div_sqrt_one (p : ℕ) {w : ℂ} (hw : 0 < w.re) :
    IntervalIntegrable
      (fun x : ℝ ↦ (x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p /
        ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ))
      volume 0 1 := by
  have hcont_on : ∀ a b : ℝ, 0 ≤ a → a < b → b < 1 →
      ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p /
        ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)) (Ioo a b) := by
    intro a b ha _ hb
    refine ContinuousOn.div (ContinuousOn.mul ?_ ?_) (by fun_prop) fun x hx ↦ ?_
    · refine continuousOn_of_forall_continuousAt fun x hx ↦ ?_
      exact Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ha.trans_lt hx.1).ne')
    · refine (Complex.continuous_ofReal.continuousOn.comp ?_
        (Set.mapsTo_univ _ _)).pow p
      exact Real.continuousOn_log.mono fun x hx ↦ (ha.trans_lt hx.1).ne'
    · have h1x2 : 0 < 1 - x ^ 2 := by
        have hx0 : 0 < x := ha.trans_lt hx.1
        have hx1 : x < 1 := hx.2.trans hb
        nlinarith
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1x2).ne'
  have hint_l : IntervalIntegrable
      (fun x : ℝ ↦ (x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p /
        ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)) volume 0 (1 / 2) := by
    have h0 : IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p) volume
        0 (1 / 2) :=
      (intervalIntegrable_cpow_mul_log_pow p hw).mono_set (by
        rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_right (by norm_num))
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at h0 ⊢
    refine (h0.norm.const_mul (2 / Real.sqrt 3)).mono'
      ((hcont_on 0 (1 / 2) le_rfl (by norm_num) (by norm_num)).aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
    have hsq : Real.sqrt 3 / 2 ≤ Real.sqrt (1 - x ^ 2) := by
      have h34 : Real.sqrt 3 / 2 = Real.sqrt (3 / 4) := by
        rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
          rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num]
      rw [h34]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := lt_of_lt_of_le (by positivity) hsq
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le, div_eq_mul_inv, mul_comm]
    gcongr
    rw [inv_le_iff_one_le_mul₀ hsq_pos]
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    calc (1 : ℝ) ≤ (2 / Real.sqrt 3) * (Real.sqrt 3 / 2) := by
          rw [div_mul_div_cancel₀ h3, div_self two_ne_zero]
      _ ≤ (2 / Real.sqrt 3) * Real.sqrt (1 - x ^ 2) := by gcongr
  have hint_r : IntervalIntegrable
      (fun x : ℝ ↦ (x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p /
        ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)) volume (1 / 2) 1 := by
    let C : ℝ := max (1 : ℝ) ((1 / 2 : ℝ) ^ (w.re - 1)) * |Real.log (1 / 2)| ^ p
    have hdom : IntervalIntegrable (fun x : ℝ ↦ C * (1 - x) ^ (-1 / 2 : ℝ)) volume (1 / 2) 1 := by
      have hi : IntervalIntegrable (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) volume 0 (1 / 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
      have h := hi.comp_sub_left 1
      rw [sub_zero] at h
      simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using h.symm.const_mul C
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at hdom ⊢
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine ContinuousOn.div (ContinuousOn.mul ?_ ?_) (by fun_prop) fun x hx ↦ ?_
      · exact continuousOn_of_forall_continuousAt fun x hx ↦
          Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (by linarith [hx.1]))
      · refine (Complex.continuous_ofReal.continuousOn.comp ?_
          (Set.mapsTo_univ _ _)).pow p
        exact Real.continuousOn_log.mono fun x hx ↦ (lt_trans (by norm_num) hx.1).ne'
      · exact Complex.ofReal_ne_zero.mpr
          (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2] : 0 < 1 - x ^ 2)).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx0 : 0 < x := lt_trans (by norm_num) hx.1
      have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
      have hpow_le : x ^ (w.re - 1) ≤ max (1 : ℝ) ((1 / 2 : ℝ) ^ (w.re - 1)) := by
        by_cases hw1 : 0 ≤ w.re - 1
        · exact (Real.rpow_le_one hx0.le hx.2.le hw1).trans (le_max_left _ _)
        · push Not at hw1
          exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1.le hw1.le).trans
            (le_max_right _ _)
      have hlog_le : |Real.log x| ^ p ≤ |Real.log (1 / 2)| ^ p := by
        rw [abs_of_nonpos (Real.log_nonpos hx0.le hx.2.le),
          abs_of_nonpos (Real.log_nonpos (by norm_num) (by norm_num))]
        exact pow_le_pow_left₀ (by linarith [Real.log_nonpos hx0.le hx.2.le])
          (by linarith [Real.log_le_log (by norm_num) hx.1.le]) p
      have hsq : Real.sqrt (1 - x) ≤ Real.sqrt (1 - x ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re,
        Complex.one_re, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
      calc x ^ (w.re - 1) * |Real.log x| ^ p * (Real.sqrt (1 - x ^ 2))⁻¹
          ≤ C * (Real.sqrt (1 - x))⁻¹ := by
            have hinv : (Real.sqrt (1 - x ^ 2))⁻¹ ≤ (Real.sqrt (1 - x))⁻¹ :=
              inv_anti₀ (Real.sqrt_pos.mpr hx1) hsq
            have hnum : x ^ (w.re - 1) * |Real.log x| ^ p ≤ C := by dsimp [C]; gcongr
            exact mul_le_mul hnum hinv (by positivity) (by positivity)
        _ = C * (1 - x) ^ (-1 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hx1.le]
  exact hint_l.trans hint_r

private lemma two_mul_nat_add_re_pos {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    0 < (2 * (n : ℂ) + w).re := by
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-! ### Section 6: Boyadzhiev Integral Derivation `(6.4)`, `thm:6.1` (`(6.2)`), and `(6.9)` -/

/-- **Boyadzhiev integral interchange (`(6.4)`)**: for `p : ℕ`, `0 < w.re`, and `z : ℂ` in the
Boyadzhiev convergence region (`z + 1 ≠ 0` and `‖2 * z / (z + 1)‖ < 1`), applying `(6.1)` with
`a_k = (2k + w)^{-p}` and `(6.8)` yields the intermediate integral representation
$$\sum_{n=0}^\infty \binom{2n}{n} \frac{z^n}{4^n (2n + w)^{p+1}}
  = \frac{(-1)^p}{p! (1 + z)^{1/2}} \int_0^1 x^{w-1} (\log x)^p
    \left(\sum_{n=0}^\infty \frac{\binom{2n}{n}}{4^n}
      \left(\frac{z (1 + x^2)}{z+1}\right)^n\right) \mathrm{d}x.$$ -/
theorem hasSum_centralBinom_mul_pow_div_pow_eq_integral_of_boyadzhiev (p : ℕ) {w z : ℂ}
    (hw : 0 < w.re) (hz1 : z + 1 ≠ 0) (hz : ‖2 * z / (z + 1)‖ < 1) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℂ) * z ^ n / (4 ^ n * (2 * n + w) ^ (p + 1)))
      (((-1 : ℂ) ^ p / ((p.factorial : ℂ) * (1 + z) ^ (1 / 2 : ℂ))) *
        ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p *
          ∑' n : ℕ, (Real.centralBinomHalf n : ℂ) *
            ((z / (z + 1)) * (1 + (x : ℂ) ^ 2)) ^ n) := by
  let a : ℕ → ℂ := fun k ↦ 1 / (2 * (k : ℂ) + w) ^ (p + 1)
  have ha : ∃ M : ℝ, ∀ k, ‖a k‖ ≤ M := by
    refine ⟨1 / w.re ^ (p + 1), fun k ↦ ?_⟩
    have hre : w.re ≤ ‖2 * (k : ℂ) + w‖ := by
      have h1 : w.re ≤ (2 * (k : ℂ) + w).re := by
        simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      exact h1.trans (Complex.re_le_norm _)
    dsimp only [a]
    rw [norm_div, norm_one, norm_pow]
    exact one_div_le_one_div_of_le (pow_pos hw (p + 1)) (pow_le_pow_left₀ hw.le hre (p + 1))
  have hboy := hasSum_boyadzhiev ha hz1 hz
  let u : ℂ := z / (z + 1)
  have hu2 : 2 * ‖u‖ < 1 := by
    simpa only [u, mul_div_assoc, norm_mul, Complex.norm_ofNat] using hz
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℕ → ℝ → ℂ := fun n x ↦
    u ^ n * (Real.centralBinomHalf n : ℂ) * ((x : ℂ) ^ (w - 1) * (1 + (x : ℂ) ^ 2) ^ n *
      (Real.log x : ℂ) ^ p)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦ by
    have hs : ∀ s : Finset ℕ, IntervalIntegrable
        (fun x : ℝ ↦ ∑ k ∈ s,
          (n.choose k : ℂ) * ((x : ℂ) ^ (2 * (k : ℂ) + w - 1) * (Real.log x : ℂ) ^ p))
        volume 0 1 := by
      intro s
      induction s using Finset.induction with
      | empty => simp [intervalIntegrable_const]
      | @insert k s hks ih =>
        simp_rw [Finset.sum_insert hks]
        exact ((intervalIntegrable_cpow_mul_log_pow p
          (two_mul_nat_add_re_pos hw k)).const_mul _).add ih
    have hii : IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ (w - 1) * (1 + (x : ℂ) ^ 2) ^ n *
        (Real.log x : ℂ) ^ p) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (hs (Finset.range (n + 1)))).congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
      rw [add_comm (1 : ℂ) ((x : ℂ) ^ 2), add_pow]
      simp only [one_pow, mul_one, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcp : (x : ℂ) ^ (w - 1) * ((x : ℂ) ^ 2) ^ k = (x : ℂ) ^ (2 * (k : ℂ) + w - 1) := by
        rw [← pow_mul, ← Complex.cpow_natCast (x : ℂ) (2 * k), ← Complex.cpow_add _ _ hx_ne]
        congr 1; push_cast; ring
      rw [← hcp]
      ring
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hii).const_mul _
  have hbase_int : Integrable (fun x : ℝ ↦ ‖(x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p‖) μ :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_cpow_mul_log_pow p hw)).norm
  have hF_norm_le : ∀ n : ℕ, ∫ x, ‖F n x‖ ∂μ ≤
      (2 * ‖u‖) ^ n * ∫ x, ‖(x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p‖ ∂μ := fun n ↦ by
    rw [← integral_const_mul]
    refine integral_mono_ae (hF_int n).norm (hbase_int.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h1x : ‖(1 + (x : ℂ) ^ 2) ^ n‖ ≤ 2 ^ n := by
      rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ n
      have hx2 : ‖(x : ℂ) ^ 2‖ ≤ 1 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
        nlinarith [hx.1, hx.2]
      calc ‖1 + (x : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖(x : ℂ) ^ 2‖ := norm_add_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    have hc1 : ‖(Real.centralBinomHalf n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_centralBinomHalf]
      exact Real.centralBinomHalf_le_one n
    dsimp [F]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
    calc ‖u‖ ^ n * ‖(Real.centralBinomHalf n : ℂ)‖ *
          (‖(x : ℂ) ^ (w - 1)‖ * ‖(1 + (x : ℂ) ^ 2) ^ n‖ * ‖(Real.log x : ℂ) ^ p‖)
        ≤ ‖u‖ ^ n * 1 * (‖(x : ℂ) ^ (w - 1)‖ * 2 ^ n * ‖(Real.log x : ℂ) ^ p‖) := by gcongr
      _ = (2 * ‖u‖) ^ n * ‖(x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p‖ := by
          rw [norm_mul, mul_pow]; ring
  have hF_sum_norm : Summable (fun n : ℕ ↦ ∫ x, ‖F n x‖ ∂μ) :=
    ((summable_geometric_of_lt_one (by positivity) hu2).mul_right _).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_le
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum_norm
  have hfac : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hpref_ne : (-1 : ℂ) ^ p / (p.factorial : ℂ) ≠ 0 :=
    div_ne_zero (pow_ne_zero p (by norm_num)) hfac
  have hterm_eq : ∀ n : ℕ, ∫ x, F n x ∂μ =
      ((-1 : ℂ) ^ p / (p.factorial : ℂ))⁻¹ *
        ((z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) *
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a k) := fun n ↦ by
    have hsum_eq := sum_choose_div_pow_eq_integral n p hw
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    change ∫ x in (0 : ℝ)..1, u ^ n * (Real.centralBinomHalf n : ℂ) *
        ((x : ℂ) ^ (w - 1) * (1 + (x : ℂ) ^ 2) ^ n * (Real.log x : ℂ) ^ p) = _
    rw [intervalIntegral.integral_const_mul]
    have hsum_a : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a k =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) / (2 * (k : ℂ) + w) ^ (p + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by simp only [a, mul_one_div]
    rw [hsum_a, hsum_eq]
    field_simp [hpref_ne]
    ring
  have htsum_lhs : (∑' n : ℕ, ∫ x, F n x ∂μ) =
      ((-1 : ℂ) ^ p / (p.factorial : ℂ))⁻¹ *
        ∑' n : ℕ, (z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) *
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a k := by
    simp_rw [hterm_eq]
    exact tsum_mul_left
  have htsum_rhs : ∫ x, (∑' n : ℕ, F n x) ∂μ =
      ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p *
        ∑' n : ℕ, (Real.centralBinomHalf n : ℂ) * ((z / (z + 1)) * (1 + (x : ℂ) ^ 2)) ^ n := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x _ ↦ ?_)
    have hterm_pt : ∀ n : ℕ, F n x =
        ((x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p) *
          ((Real.centralBinomHalf n : ℂ) * ((z / (z + 1)) * (1 + (x : ℂ) ^ 2)) ^ n) := fun n ↦ by
      dsimp [F, u]; rw [mul_pow]; ring
    simp_rw [hterm_pt, tsum_mul_left]
  have h1 := htsum_lhs.symm.trans (htsum_int.trans htsum_rhs)
  have hsum_int : ∑' n : ℕ, (z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) *
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a k =
      ((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
        ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p *
          ∑' n : ℕ, (Real.centralBinomHalf n : ℂ) * ((z / (z + 1)) * (1 + (x : ℂ) ^ 2)) ^ n := by
    rw [← h1, ← mul_assoc, mul_inv_cancel₀ hpref_ne, one_mul]
  have hboy_val : (1 / (1 + z) ^ (1 / 2 : ℂ)) *
      ∑' n : ℕ, (z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a k =
      ((-1 : ℂ) ^ p / ((p.factorial : ℂ) * (1 + z) ^ (1 / 2 : ℂ))) *
        ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p *
          ∑' n : ℕ, (Real.centralBinomHalf n : ℂ) * ((z / (z + 1)) * (1 + (x : ℂ) ^ 2)) ^ n := by
    rw [hsum_int]; ring
  rw [hboy_val] at hboy
  refine hboy.congr_fun fun n ↦ ?_
  dsimp only [a]
  rw [div_pow]
  field_simp [pow_ne_zero n (by norm_num : (4 : ℂ) ≠ 0)]

private lemma summable_centralBinom_mul_pow_div_pow (p : ℕ) (w : ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable fun n : ℕ ↦ (Nat.centralBinom n : ℂ) * z ^ n / (4 ^ n * (2 * n + w) ^ (p + 1)) := by
  have hnorm :
      Summable fun n : ℕ ↦ ‖(Nat.centralBinom n : ℂ) / (4 ^ n * (2 * n + w) ^ (p + 1))‖ := by
    let K : ℕ := ⌈‖w‖⌉₊ + 1
    rw [← summable_nat_add_iff K]
    have hcomp : Summable (fun n : ℕ ↦ ((n + K : ℕ) : ℝ) ^ (-3 / 2 : ℝ)) :=
      (summable_nat_add_iff K).mpr (Real.summable_nat_rpow.mpr (by norm_num))
    refine hcomp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hden_ge : ((n + K : ℕ) : ℝ) ≤ ‖2 * ((n + K : ℕ) : ℂ) + w‖ := by
      have htri := norm_sub_norm_le (2 * ((n + K : ℕ) : ℂ)) (-w)
      rw [sub_neg_eq_add, norm_neg] at htri
      have hnat : ‖2 * ((n + K : ℕ) : ℂ)‖ = 2 * ((n + K : ℕ) : ℝ) := by
        have hcast : 2 * ((n + K : ℕ) : ℂ) = (((2 * ((n + K : ℕ) : ℝ) : ℝ) : ℂ)) := by
          push_cast; ring
        rw [hcast, Complex.norm_of_nonneg (by positivity)]
      have hK : ‖w‖ ≤ ((n + K : ℕ) : ℝ) := by
        have hle : ⌈‖w‖⌉₊ ≤ n + K := Nat.le_trans (Nat.le_succ _) (Nat.le_add_left K n)
        exact (Nat.le_ceil ‖w‖).trans (by exact_mod_cast hle)
      rw [hnat] at htri
      linarith
    have hpos_den : (1 : ℝ) ≤ ((n + K : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_add_left 1 (n + ⌈‖w‖⌉₊)).trans_eq (by ring)
    have hpow_ge : ((n + K : ℕ) : ℝ) ≤ ‖(2 * ((n + K : ℕ) : ℂ) + w) ^ (p + 1)‖ := by
      rw [norm_pow]
      exact hden_ge.trans (le_self_pow₀ (hpos_den.trans hden_ge) (Nat.succ_ne_zero p))
    have hc : (Real.centralBinomHalf (n + K) : ℝ) ≤ 1 / Real.sqrt ((n + K : ℕ) : ℝ) :=
      (Real.centralBinomHalf_le_inv_sqrt _).trans (one_div_le_one_div_of_le
        (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by linarith : ((n + K : ℕ) : ℝ) ≤ 2 * ((n + K : ℕ) : ℝ) + 1)))
    rw [norm_div, Complex.norm_natCast, norm_mul, norm_pow,
      show ‖(4 : ℂ)‖ = 4 by norm_num, ← div_div, ← Real.centralBinomHalf_def]
    calc Real.centralBinomHalf (n + K) / ‖(2 * ((n + K : ℕ) : ℂ) + w) ^ (p + 1)‖
        ≤ (1 / Real.sqrt ((n + K : ℕ) : ℝ)) / ((n + K : ℕ) : ℝ) :=
          div_le_div₀ (by positivity) hc (by positivity) hpow_ge
      _ = ((n + K : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
          have hpos : (0 : ℝ) < ((n + K : ℕ) : ℝ) := by positivity
          rw [Real.sqrt_eq_rpow, one_div, div_eq_mul_inv, ← Real.rpow_neg hpos.le,
            ← Real.rpow_neg_one, ← Real.rpow_add hpos]
          congr 1; ring
  refine Summable.of_norm (hnorm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  have hre : (Nat.centralBinom n : ℂ) * z ^ n / (4 ^ n * (2 * n + w) ^ (p + 1)) =
      ((Nat.centralBinom n : ℂ) / (4 ^ n * (2 * n + w) ^ (p + 1))) * z ^ n := by ring
  rw [hre, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)

/-- **Two-parameter log-power integral identity (`(6.9)`)**: for `p : ℕ`, `0 < w.re`, and
`‖z‖ < 1`,
$$\sum_{n=0}^\infty \frac{\binom{2n}{n}}{4^n (2n + w)^{p+1}} z^n
  = \frac{(-1)^p}{p!} \int_0^1 \frac{x^{w-1} (\log x)^p}{(1 - z x^2)^{1/2}}\,\mathrm{d}x.$$ -/
theorem hasSum_centralBinom_mul_pow_div_pow_eq_integral (p : ℕ) {w z : ℂ} (hw : 0 < w.re)
    (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℂ) * z ^ n / (4 ^ n * (2 * n + w) ^ (p + 1)))
      (((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
        ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p *
          (1 - z * (x : ℂ) ^ 2) ^ (-1 / 2 : ℂ)) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℕ → ℝ → ℂ := fun n x ↦
    (Real.centralBinomHalf n : ℂ) * z ^ n * ((x : ℂ) ^ (2 * (n : ℂ) + w - 1) *
      (Real.log x : ℂ) ^ p)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_cpow_mul_log_pow p (two_mul_nat_add_re_pos hw n))).const_mul _
  have hbase_int : Integrable (fun x : ℝ ↦ ‖(x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p‖) μ :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_cpow_mul_log_pow p hw)).norm
  have hF_norm_le : ∀ n : ℕ, ∫ x, ‖F n x‖ ∂μ ≤
      ‖z‖ ^ n * ∫ x, ‖(x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p‖ ∂μ := fun n ↦ by
    rw [← integral_const_mul]
    refine integral_mono_ae (hF_int n).norm (hbase_int.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have hpow_le : x ^ ((2 * (n : ℂ) + w - 1).re) ≤ x ^ (w - 1).re := by
      have hre_eq : (2 * (n : ℂ) + w - 1).re = 2 * (n : ℝ) + (w - 1).re := by
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
          Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero,
          Complex.one_re]
        ring
      rw [hre_eq]
      exact Real.rpow_le_rpow_of_exponent_ge hx0 hx.2.le
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hc1 : ‖(Real.centralBinomHalf n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_centralBinomHalf]
      exact Real.centralBinomHalf_le_one n
    dsimp [F]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    calc ‖(Real.centralBinomHalf n : ℂ)‖ * ‖z‖ ^ n *
          (x ^ (2 * (n : ℂ) + w - 1).re * ‖(Real.log x : ℂ) ^ p‖)
        ≤ 1 * ‖z‖ ^ n * (x ^ (w - 1).re * ‖(Real.log x : ℂ) ^ p‖) := by gcongr
      _ = ‖z‖ ^ n * (x ^ (w - 1).re * ‖(Real.log x : ℂ) ^ p‖) := by ring
  have hF_sum_norm : Summable (fun n : ℕ ↦ ∫ x, ‖F n x‖ ∂μ) :=
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_right _).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_le
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum_norm
  have hfac : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hpref_ne : (-1 : ℂ) ^ p / (p.factorial : ℂ) ≠ 0 :=
    div_ne_zero (pow_ne_zero p (by norm_num)) hfac
  have hterm_eq : ∀ n : ℕ, ∫ x, F n x ∂μ =
      ((-1 : ℂ) ^ p / (p.factorial : ℂ))⁻¹ *
        ((Nat.centralBinom n : ℂ) * z ^ n / (4 ^ n * (2 * n + w) ^ (p + 1))) := fun n ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    change ∫ x in (0 : ℝ)..1, (Real.centralBinomHalf n : ℂ) * z ^ n *
        ((x : ℂ) ^ (2 * (n : ℂ) + w - 1) * (Real.log x : ℂ) ^ p) = _
    rw [intervalIntegral.integral_const_mul,
      integral_rpow_mul_log_pow p (two_mul_nat_add_re_pos hw n), Real.centralBinomHalf_def]
    push_cast
    have h4 : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hpow : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    field_simp [hfac, h4, hpref_ne]
    rw [show ((-1 : ℂ) ^ p) ^ 2 = (-1 : ℂ) ^ p * (-1 : ℂ) ^ p by ring, hpow, mul_one]
  have htsum_rhs : ∫ x, (∑' n : ℕ, F n x) ∂μ =
      ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p *
        (1 - z * (x : ℂ) ^ 2) ^ (-1 / 2 : ℂ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr_ae ?_
    have hIoo_ae : ∀ᵐ x ∂volume, x ∈ Ioc (0 : ℝ) 1 → x ∈ Ioo (0 : ℝ) 1 := by
      have hne1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := ae_iff.mpr (by simp [measure_singleton])
      filter_upwards [hne1] with x hx hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩
    filter_upwards [hIoo_ae] with x hx_imp hx_mem
    have hx := hx_imp (by simpa [uIoc_of_le zero_le_one] using hx_mem)
    have hzx2 : ‖z * (x : ℂ) ^ 2‖ < 1 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      nlinarith [norm_nonneg z, sq_nonneg x]
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    have hterm_pt : ∀ n : ℕ, F n x =
        ((x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p) *
          ((Real.centralBinomHalf n : ℂ) * (z * (x : ℂ) ^ 2) ^ n) := fun n ↦ by
      dsimp [F]
      have hcp : (x : ℂ) ^ (2 * (n : ℂ) + w - 1) = (x : ℂ) ^ (w - 1) * ((x : ℂ) ^ 2) ^ n := by
        rw [← pow_mul, ← Complex.cpow_natCast (x : ℂ) (2 * n), ← Complex.cpow_add _ _ hx_ne]
        congr 1; push_cast; ring
      rw [hcp, mul_pow]
      ring
    simp_rw [hterm_pt, tsum_mul_left, (hasSum_centralBinomHalf_mul_pow_complex hzx2).tsum_eq]
  have htsum_lhs : (∑' n : ℕ, ∫ x, F n x ∂μ) =
      ((-1 : ℂ) ^ p / (p.factorial : ℂ))⁻¹ *
        ∑' n : ℕ, (Nat.centralBinom n : ℂ) * z ^ n / (4 ^ n * (2 * n + w) ^ (p + 1)) := by
    simp_rw [hterm_eq]
    exact tsum_mul_left
  have h1 := htsum_lhs.symm.trans (htsum_int.trans htsum_rhs)
  have hsum_val :
      ∑' n : ℕ, (Nat.centralBinom n : ℂ) * z ^ n / (4 ^ n * (2 * n + w) ^ (p + 1)) =
        ((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
          ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p *
            (1 - z * (x : ℂ) ^ 2) ^ (-1 / 2 : ℂ) := by
    rw [← h1, ← mul_assoc, mul_inv_cancel₀ hpref_ne, one_mul]
  rw [← hsum_val]
  exact (summable_centralBinom_mul_pow_div_pow p w hz.le).hasSum

/-- `tsum` form of `(6.9)` for `p : ℕ`, `0 < w.re`, and `‖z‖ < 1`. -/
theorem tsum_centralBinom_mul_pow_div_pow_eq_integral (p : ℕ) {w z : ℂ} (hw : 0 < w.re)
    (hz : ‖z‖ < 1) :
    ∑' n : ℕ, (Nat.centralBinom n : ℂ) * z ^ n / (4 ^ n * (2 * n + w) ^ (p + 1)) =
      ((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
        ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p *
          (1 - z * (x : ℂ) ^ 2) ^ (-1 / 2 : ℂ) :=
  (hasSum_centralBinom_mul_pow_div_pow_eq_integral p hw hz).tsum_eq

/-- **Theorem 6.1 (`(6.2)`)**: for `p : ℕ` and `z : ℂ` with `‖z‖ < 1`,
$$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (2k + 1)^{p+1}} z^k
  = \frac{(-1)^p}{p!} \int_0^1 \frac{(\log x)^p}{\sqrt{1 - z x^2}}\,\mathrm{d}x.$$ -/
theorem hasSum_centralBinom_div_pow_mul_z_eq_integral (p : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) * z ^ k / (4 ^ k * (2 * k + 1) ^ (p + 1)))
      (((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
        ∫ x in (0 : ℝ)..1, (Real.log x : ℂ) ^ p * (1 - z * (x : ℂ) ^ 2) ^ (-1 / 2 : ℂ)) := by
  have h := hasSum_centralBinom_mul_pow_div_pow_eq_integral p (w := 1) (by norm_num) hz
  simpa only [sub_self, Complex.cpow_zero, one_mul] using h

/-- `tsum` form of **Theorem 6.1 (`(6.2)`)** on `‖z‖ < 1`. -/
theorem tsum_centralBinom_div_pow_mul_z_eq_integral (p : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' k : ℕ, (Nat.centralBinom k : ℂ) * z ^ k / (4 ^ k * (2 * k + 1) ^ (p + 1)) =
      ((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
        ∫ x in (0 : ℝ)..1, (Real.log x : ℂ) ^ p * (1 - z * (x : ℂ) ^ 2) ^ (-1 / 2 : ℂ) :=
  (hasSum_centralBinom_div_pow_mul_z_eq_integral p hz).tsum_eq

private lemma hasSum_centralBinom_div_pow_eq_integral_param (p : ℕ) {w : ℂ} (hw : 0 < w.re) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + w) ^ (p + 1)))
      (((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
        ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p /
          ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℕ → ℝ → ℂ := fun k x ↦
    (Real.centralBinomHalf k : ℂ) * ((x : ℂ) ^ (2 * (k : ℂ) + w - 1) * (Real.log x : ℂ) ^ p)
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_cpow_mul_log_pow p (two_mul_nat_add_re_pos hw k))).const_mul _
  have hdom_int : IntervalIntegrable
      (fun x : ℝ ↦ x ^ (w.re - 1) * |Real.log x| ^ p / Real.sqrt (1 - x ^ 2)) volume 0 1 := by
    have hc := (intervalIntegrable_cpow_mul_log_pow_div_sqrt_one p hw).norm
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hc ⊢
    refine hc.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.sub_re,
      Complex.one_re, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hF_norm_sum : Summable (fun k : ℕ ↦ ∫ x, ‖F k x‖ ∂μ) := by
    have hdom_μ : Integrable
        (fun x : ℝ ↦ x ^ (w.re - 1) * |Real.log x| ^ p / Real.sqrt (1 - x ^ 2)) μ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hdom_int
    have hle : ∀ N : ℕ, ∑ k ∈ Finset.range N, ∫ x, ‖F k x‖ ∂μ ≤
        ∫ x, x ^ (w.re - 1) * |Real.log x| ^ p / Real.sqrt (1 - x ^ 2) ∂μ := fun N ↦ by
      rw [← MeasureTheory.integral_finsetSum _ fun k _ ↦ (hF_int k).norm]
      refine integral_mono_ae (integrable_finsetSum _ fun k _ ↦ (hF_int k).norm) hdom_μ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx0 : 0 < x := hx.1
      have hx2 : |x ^ 2| < 1 := by
        rw [abs_of_nonneg (sq_nonneg x)]; nlinarith [hx.1, hx.2]
      have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hser := (Real.hasSum_centralBinomHalf_mul_pow hx2).mul_right
        (x ^ (w.re - 1) * |Real.log x| ^ p)
      have hsum_le : ∑ k ∈ Finset.range N,
          Real.centralBinomHalf k * (x ^ 2) ^ k * (x ^ (w.re - 1) * |Real.log x| ^ p) ≤
          (1 - x ^ 2) ^ (-1 / 2 : ℝ) * (x ^ (w.re - 1) * |Real.log x| ^ p) := by
        refine (hser.summable.sum_le_tsum (Finset.range N) fun k _ ↦ ?_).trans_eq hser.tsum_eq
        exact mul_nonneg
          (mul_nonneg (Real.centralBinomHalf_pos k).le (pow_nonneg (sq_nonneg x) k))
          (mul_nonneg (Real.rpow_nonneg hx0.le _) (pow_nonneg (abs_nonneg _) p))
      have hpt : ∑ k ∈ Finset.range N, ‖F k x‖ =
          ∑ k ∈ Finset.range N,
            Real.centralBinomHalf k * (x ^ 2) ^ k * (x ^ (w.re - 1) * |Real.log x| ^ p) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hre_eq : (2 * (k : ℂ) + w - 1).re = 2 * (k : ℝ) + (w.re - 1) := by
          simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
            Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero,
            Complex.one_re]
          ring
        have hrpow : x ^ (2 * (k : ℝ) + (w.re - 1)) = (x ^ 2) ^ k * x ^ (w.re - 1) := by
          rw [Real.rpow_add hx0, ← Real.rpow_natCast (x ^ 2) k, ← Real.rpow_two x,
            ← Real.rpow_mul hx0.le]
        dsimp [F]
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Real.abs_centralBinomHalf, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
          Complex.norm_real, Real.norm_eq_abs, hre_eq, hrpow]
        ring
      rw [hpt]
      calc ∑ k ∈ Finset.range N,
            Real.centralBinomHalf k * (x ^ 2) ^ k * (x ^ (w.re - 1) * |Real.log x| ^ p)
          ≤ (1 - x ^ 2) ^ (-1 / 2 : ℝ) * (x ^ (w.re - 1) * |Real.log x| ^ p) := hsum_le
        _ = x ^ (w.re - 1) * |Real.log x| ^ p / Real.sqrt (1 - x ^ 2) := by
            rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1x2.le,
              ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm]
    exact summable_of_sum_range_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hle
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  have hfac : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hpref_ne : (-1 : ℂ) ^ p / (p.factorial : ℂ) ≠ 0 :=
    div_ne_zero (pow_ne_zero p (by norm_num)) hfac
  have hterm_eq : ∀ k : ℕ, ∫ x, F k x ∂μ =
      ((-1 : ℂ) ^ p / (p.factorial : ℂ))⁻¹ *
        ((Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + w) ^ (p + 1))) := fun k ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    change ∫ x in (0 : ℝ)..1, (Real.centralBinomHalf k : ℂ) *
        ((x : ℂ) ^ (2 * (k : ℂ) + w - 1) * (Real.log x : ℂ) ^ p) = _
    rw [intervalIntegral.integral_const_mul,
      integral_rpow_mul_log_pow p (two_mul_nat_add_re_pos hw k), Real.centralBinomHalf_def]
    push_cast
    have h4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hpow : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    field_simp [hfac, h4, hpref_ne]
    rw [show ((-1 : ℂ) ^ p) ^ 2 = (-1 : ℂ) ^ p * (-1 : ℂ) ^ p by ring, hpow, mul_one]
  have htsum_rhs : ∫ x, (∑' k : ℕ, F k x) ∂μ =
      ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p /
        ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr_ae ?_
    have hIoo_ae : ∀ᵐ x ∂volume, x ∈ Ioc (0 : ℝ) 1 → x ∈ Ioo (0 : ℝ) 1 := by
      have hne1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := ae_iff.mpr (by simp [measure_singleton])
      filter_upwards [hne1] with x hx hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩
    filter_upwards [hIoo_ae] with x hx_imp hx_mem
    have hx := hx_imp (by simpa [uIoc_of_le zero_le_one] using hx_mem)
    have hx2 : |x ^ 2| < 1 := by rw [abs_of_nonneg (sq_nonneg x)]; nlinarith [hx.1, hx.2]
    have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    have hser := (Complex.ofRealCLM.hasSum (Real.hasSum_centralBinomHalf_mul_pow hx2)).tsum_eq
    have hser' : ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) * ((x : ℂ) ^ 2) ^ k =
        (((1 - x ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
      simpa [Complex.ofRealCLM_apply] using hser
    have hterm_pt : ∀ k : ℕ, F k x =
        ((x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p) *
          ((Real.centralBinomHalf k : ℂ) * ((x : ℂ) ^ 2) ^ k) := fun k ↦ by
      dsimp [F]
      have hcp : (x : ℂ) ^ (2 * (k : ℂ) + w - 1) = (x : ℂ) ^ (w - 1) * ((x : ℂ) ^ 2) ^ k := by
        rw [← pow_mul, ← Complex.cpow_natCast (x : ℂ) (2 * k), ← Complex.cpow_add _ _ hx_ne]
        congr 1; push_cast; ring
      rw [hcp]
      ring
    simp_rw [hterm_pt, tsum_mul_left, hser']
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1x2.le,
      ← Real.sqrt_eq_rpow, Complex.ofReal_inv, div_eq_mul_inv]
  have htsum_lhs : (∑' k : ℕ, ∫ x, F k x ∂μ) =
      ((-1 : ℂ) ^ p / (p.factorial : ℂ))⁻¹ *
        ∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + w) ^ (p + 1)) := by
    simp_rw [hterm_eq]
    exact tsum_mul_left
  have h1 := htsum_lhs.symm.trans (htsum_int.trans htsum_rhs)
  have hsum_val :
      ∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + w) ^ (p + 1)) =
        ((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
          ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p /
            ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) := by
    rw [← h1, ← mul_assoc, mul_inv_cancel₀ hpref_ne, one_mul]
  rw [← hsum_val]
  simpa using (summable_centralBinom_mul_pow_div_pow p w (z := 1) (by norm_num)).hasSum

/-- Boundary value of **Theorem 6.1 (`(6.2)`)** at `z = 1` (needed for `cor:6.2` and `y = 1`):
$$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (2k + 1)^{p+1}}
  = \frac{(-1)^p}{p!} \int_0^1 \frac{(\log x)^p}{\sqrt{1 - x^2}}\,\mathrm{d}x.$$ -/
theorem hasSum_centralBinom_div_pow_eq_integral_one (p : ℕ) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1) ^ (p + 1)))
      (((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
        ∫ x in (0 : ℝ)..1, (Real.log x : ℂ) ^ p / ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)) := by
  have h := hasSum_centralBinom_div_pow_eq_integral_param p (w := 1) (by norm_num)
  simpa only [sub_self, Complex.cpow_zero, one_mul] using h

/-- `tsum` form of **Theorem 6.1 (`(6.2)`)** at `z = 1`. -/
theorem tsum_centralBinom_div_pow_eq_integral_one (p : ℕ) :
    ∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1) ^ (p + 1)) =
      ((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
        ∫ x in (0 : ℝ)..1, (Real.log x : ℂ) ^ p / ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) :=
  (hasSum_centralBinom_div_pow_eq_integral_one p).tsum_eq

/-- Inverted real form of `(6.2)` at `z = 1`:
$$\int_0^1 \frac{(\log x)^p}{\sqrt{1 - x^2}}\,\mathrm{d}x
  = (-1)^p p! \sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (2k + 1)^{p+1}}.$$ -/
theorem integral_log_pow_div_sqrt_one_sub_sq_eq_tsum (p : ℕ) :
    ∫ x in (0 : ℝ)..1, Real.log x ^ p / Real.sqrt (1 - x ^ 2) =
      (-1 : ℝ) ^ p * (p.factorial : ℝ) *
        ∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1) ^ (p + 1)) := by
  have hc := tsum_centralBinom_div_pow_eq_integral_one p
  have hcoe_int :
      (∫ x in (0 : ℝ)..1, (Real.log x : ℂ) ^ p / ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)) =
      ((∫ x in (0 : ℝ)..1, Real.log x ^ p / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr_ae
      (Filter.Eventually.of_forall fun x _ ↦ by push_cast; rfl)
  have hcoe_sum : ∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1) ^ (p + 1)) =
      ((∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1) ^ (p + 1)) : ℝ) : ℂ) := by
    have hs : Summable fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1) ^ (p + 1)) :=
      (summable_centralBinom_div_pow_real p 0).congr fun k ↦ by ring_nf
    have hcs := (Complex.ofRealCLM.hasSum hs.hasSum).tsum_eq
    have hcongr : (fun k : ℕ ↦
        Complex.ofRealCLM ((Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1) ^ (p + 1)))) =
        fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1) ^ (p + 1)) := by
      ext k; simp [Complex.ofRealCLM_apply]
    rw [hcongr] at hcs
    exact (by simpa only [Complex.ofRealCLM_apply] using hcs :
      ∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1) ^ (p + 1)) =
        ((∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1) ^ (p + 1)) : ℝ) : ℂ))
  rw [hcoe_int, hcoe_sum] at hc
  have hre := congr_arg Complex.re hc
  have hlhs_re : (((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
      ((∫ x in (0 : ℝ)..1, Real.log x ^ p / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)).re =
      ((-1 : ℝ) ^ p / (p.factorial : ℝ)) *
        ∫ x in (0 : ℝ)..1, Real.log x ^ p / Real.sqrt (1 - x ^ 2) := by
    have hcast : ((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
        ((∫ x in (0 : ℝ)..1, Real.log x ^ p / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) =
        ((((-1 : ℝ) ^ p / (p.factorial : ℝ)) *
          ∫ x in (0 : ℝ)..1, Real.log x ^ p / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  rw [Complex.ofReal_re, hlhs_re] at hre
  have hfac : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hpow : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [hre]
  field_simp [hfac]
  rw [show ((-1 : ℝ) ^ p) ^ 2 = (-1 : ℝ) ^ p * (-1 : ℝ) ^ p by ring, hpow, mul_one]

/-! ### Arcsin Example (`p = 0`, `z = y^2`, and `y = 1`) -/

/-- Integral evaluation $\int_0^1 \frac{\mathrm{d}x}{\sqrt{1 - (y x)^2}} = \frac{\arcsin y}{y}$
for real $y \in (-1, 1) \setminus \{0\}$. -/
theorem integral_inv_sqrt_one_sub_mul_sq_eq_arcsin_div {y : ℝ} (hy0 : y ≠ 0) (hy1 : |y| < 1) :
    ∫ x in (0 : ℝ)..1, 1 / Real.sqrt (1 - (y * x) ^ 2) = Real.arcsin y / y := by
  have hsubst := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ 1 / Real.sqrt (1 - u ^ 2)) hy0 (a := 0) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hsubst
  have hint : IntervalIntegrable (fun u : ℝ ↦ 1 / Real.sqrt (1 - u ^ 2)) volume 0 y := by
    have hcont : ContinuousOn (fun u : ℝ ↦ 1 / Real.sqrt (1 - u ^ 2)) (uIcc 0 y) := by
      refine ContinuousOn.div continuousOn_const (by fun_prop) fun u hu ↦ ?_
      have hlt : |u| ≤ |y| := by
        rcases le_total 0 y with hy | hy
        · rw [uIcc_of_le hy] at hu
          rw [abs_of_nonneg hy, abs_of_nonneg hu.1]; exact hu.2
        · rw [uIcc_of_ge hy] at hu
          rw [abs_of_nonpos hy, abs_of_nonpos hu.2]; linarith [hu.1]
      have hu1 : u ^ 2 < 1 := by rw [← sq_abs u]; nlinarith [abs_nonneg u, hy1, hlt]
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
    exact hcont.intervalIntegrable
  have hderiv : ∀ u ∈ uIcc 0 y, HasDerivAt Real.arcsin (1 / Real.sqrt (1 - u ^ 2)) u := by
    intro u hu
    have hlt : |u| ≤ |y| := by
      rcases le_total 0 y with hy | hy
      · rw [uIcc_of_le hy] at hu
        rw [abs_of_nonneg hy, abs_of_nonneg hu.1]; exact hu.2
      · rw [uIcc_of_ge hy] at hu
        rw [abs_of_nonpos hy, abs_of_nonpos hu.2]; linarith [hu.1]
    have hu_lt : |u| < 1 := hlt.trans_lt hy1
    exact Real.hasDerivAt_arcsin (by linarith [(abs_lt.mp hu_lt).1])
      (by linarith [(abs_lt.mp hu_lt).2])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [Real.arcsin_zero, sub_zero] at hftc
  rw [show (fun x : ℝ ↦ 1 / Real.sqrt (1 - (y * x) ^ 2)) =
      fun x : ℝ ↦ (fun u : ℝ ↦ 1 / Real.sqrt (1 - u ^ 2)) (y * x) from rfl, hsubst,
    hftc, inv_mul_eq_div]

/-- **Arcsin Example** (`further6.tex`, `p = 0`, `z = y^2`): for real
$y \in (-1, 1) \setminus \{0\}$,
$$\sum_{k=0}^\infty \frac{\binom{2k}{k} y^{2k}}{4^k (2k + 1)}
  = \int_0^1 \frac{\mathrm{d}x}{\sqrt{1 - (yx)^2}} = \frac{\arcsin y}{y}.$$ -/
theorem hasSum_centralBinom_mul_sq_div_odd_eq_arcsin_div {y : ℝ} (hy0 : y ≠ 0) (hy1 : |y| < 1) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) * y ^ (2 * k) / (4 ^ k * (2 * k + 1)))
      (Real.arcsin y / y) := by
  have hy2 : ‖((y ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sq]
    rw [← sq_abs y]
    nlinarith [abs_nonneg y]
  have hc := hasSum_centralBinom_div_pow_mul_z_eq_integral 0 hy2
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_add,
    pow_one] at hc
  have hcongr : ∫ x in (0 : ℝ)..1, (1 - ((y ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) ^ (-1 / 2 : ℂ) =
      ((∫ x in (0 : ℝ)..1, 1 / Real.sqrt (1 - (y * x) ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hx
    have hyx : 0 < 1 - (y * x) ^ 2 := by
      have h1 : |y * x| < 1 := by
        rw [abs_mul, abs_of_nonneg hx.1.le]; nlinarith [abs_nonneg y, hy1, hx.1, hx.2]
      rw [← sq_abs (y * x)]
      nlinarith [abs_nonneg (y * x)]
    have hcast : (1 - ((y ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 : ℂ) =
        (((1 - (y * x) ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [hcast, show (-1 / 2 : ℂ) = ↑(-1 / 2 : ℝ) by push_cast; ring,
      ← Complex.ofReal_cpow hyx.le, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg hyx.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hcongr, integral_inv_sqrt_one_sub_mul_sq_eq_arcsin_div hy0 hy1] at hc
  have hr := Complex.reCLM.hasSum hc
  have hterm : ∀ k : ℕ,
      (Nat.centralBinom k : ℝ) * y ^ (2 * k) / (4 ^ k * (2 * k + 1)) =
        Complex.reCLM ((Nat.centralBinom k : ℂ) * ((y ^ 2 : ℝ) : ℂ) ^ k / (4 ^ k * (2 * k + 1))) :=
    fun k ↦ by
      have hk : (Nat.centralBinom k : ℂ) * ((y ^ 2 : ℝ) : ℂ) ^ k / (4 ^ k * (2 * k + 1)) =
          (((Nat.centralBinom k : ℝ) * y ^ (2 * k) / (4 ^ k * (2 * k + 1)) : ℝ) : ℂ) := by
        push_cast; rw [← pow_mul]
      rw [Complex.reCLM_apply, hk, Complex.ofReal_re]
  have hsum := hr.congr_fun hterm
  simpa only [Complex.reCLM_apply, Complex.ofReal_re] using hsum

/-- `tsum` form of the **Arcsin Example** for real $y \in (-1, 1) \setminus \{0\}$. -/
theorem tsum_centralBinom_mul_sq_div_odd_eq_arcsin_div {y : ℝ} (hy0 : y ≠ 0) (hy1 : |y| < 1) :
    ∑' k : ℕ, (Nat.centralBinom k : ℝ) * y ^ (2 * k) / (4 ^ k * (2 * k + 1)) =
      Real.arcsin y / y :=
  (hasSum_centralBinom_mul_sq_div_odd_eq_arcsin_div hy0 hy1).tsum_eq

/-- Specialization of the **Arcsin Example** at $y = 1$, recovering $\pi / 2$. -/
theorem hasSum_centralBinom_div_four_pow_mul_odd_eq_pi_div_two :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1))) (Real.pi / 2) :=
  hasSum_centralBinom_div_two_mul_add_one

/-! ### Corollary 6.2 (`(6.5)`): Log-Power Integrals via Bell Polynomials -/

/-- **Corollary 6.2 (`(6.5)`)** in `ℂ`:
$$\int_0^1 \frac{(\log x)^p}{\sqrt{1 - x^2}}\,\mathrm{d}x = \frac{\pi}{2} B_p(c_1, \dots, c_p),$$
where $c_k = g^{(k)}(0)$, i.e., $c_1 = -\log 2$ and
$c_k = (-1)^k (k - 1)! (1 - 2^{1-k}) \zeta(k)$ for $k \ge 2$. -/
theorem integral_log_pow_div_sqrt_one_sub_sq_eq_bell (p : ℕ) :
    (∫ x in (0 : ℝ)..1, (Real.log x : ℂ) ^ p / ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)) =
      ((Real.pi : ℂ) / 2) * Combinatorics.completeBellPoly p (fun k ↦ gDeriv k 0) := by
  have h527 := tsum_centralBinom_div_odd_pow_eq_bell p
  rw [tsum_centralBinom_div_pow_eq_integral_one p] at h527
  have hfac : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hpref_ne : (-1 : ℂ) ^ p / (p.factorial : ℂ) ≠ 0 :=
    div_ne_zero (pow_ne_zero p (by norm_num)) hfac
  have hrhs : (-1 : ℂ) ^ p * (Real.pi : ℂ) / (2 * (p.factorial : ℂ)) *
      Combinatorics.completeBellPoly p (fun k ↦ gDeriv k 0) =
      ((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
        (((Real.pi : ℂ) / 2) * Combinatorics.completeBellPoly p (fun k ↦ gDeriv k 0)) := by ring
  rw [hrhs] at h527
  exact mul_left_cancel₀ hpref_ne h527

/-- Real-valued form of **Corollary 6.2 (`(6.5)`)**:
$$\int_0^1 \frac{(\log x)^p}{\sqrt{1 - x^2}}\,\mathrm{d}x
  = \frac{\pi}{2} \mathrm{Re}\,B_p(c_1, \dots, c_p),$$
where `c_1 = -log 2` and `c_k = (-1)^k (k - 1)! (1 - 2^{1-k}) \zeta(k)` for `k ≥ 2`. -/
theorem integral_log_pow_div_sqrt_one_sub_sq_eq_bell_real (p : ℕ) :
    ∫ x in (0 : ℝ)..1, Real.log x ^ p / Real.sqrt (1 - x ^ 2) =
      (Real.pi / 2) * (Combinatorics.completeBellPoly p (fun k ↦ gDeriv k 0)).re := by
  have hc := integral_log_pow_div_sqrt_one_sub_sq_eq_bell p
  have hcoe_int :
      (∫ x in (0 : ℝ)..1, (Real.log x : ℂ) ^ p / ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)) =
      ((∫ x in (0 : ℝ)..1, Real.log x ^ p / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr_ae
      (Filter.Eventually.of_forall fun x _ ↦ by push_cast; rfl)
  rw [hcoe_int] at hc
  have hre := congr_arg Complex.re hc
  rw [Complex.ofReal_re] at hre
  rw [hre, Complex.mul_re]
  have hpi_re : ((Real.pi : ℂ) / 2).re = Real.pi / 2 := by simp
  have hpi_im : ((Real.pi : ℂ) / 2).im = 0 := by simp
  rw [hpi_re, hpi_im, zero_mul, sub_zero]

/-! ### Theorem 6.3 (`(6.6)`–`(6.7)`): Beta Integral and Meromorphic Generating Function -/

/-- Meromorphic continuation of Euler's beta function $B(\frac{1}{2}, \frac{u}{2})$ to
$\mathbb{C} \setminus \{0, -2, -4, \ldots\}$, given by
$\Gamma(\frac{1}{2}) \Gamma(\frac{u}{2}) / \Gamma(\frac{u + 1}{2})$. -/
def meromorphicBetaHalf (u : ℂ) : ℂ :=
  Complex.Gamma (1 / 2) * Complex.Gamma (u / 2) / Complex.Gamma ((u + 1) / 2)

/-- Definitional unfolding of `meromorphicBetaHalf`. -/
theorem meromorphicBetaHalf_def (u : ℂ) :
    meromorphicBetaHalf u =
      Complex.Gamma (1 / 2) * Complex.Gamma (u / 2) / Complex.Gamma ((u + 1) / 2) :=
  (rfl)

/-- Coincidence of `meromorphicBetaHalf u` with `Complex.betaIntegral (1 / 2) (u / 2)` on
the open right half-plane `0 < u.re`. -/
theorem meromorphicBetaHalf_eq_betaIntegral {u : ℂ} (hu : 0 < u.re) :
    meromorphicBetaHalf u = Complex.betaIntegral (1 / 2) (u / 2) := by
  have hu2 : 0 < (u / 2).re := by
    rw [Complex.div_ofNat_re]; exact half_pos hu
  rw [meromorphicBetaHalf_def, Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) hu2]
  congr 2; ring

private lemma even_ne_zero_iff_odd_sub_one (u : ℂ) :
    (∀ k : ℕ, 2 * (k : ℂ) + u ≠ 0) ↔ ∀ k : ℕ, 2 * (k : ℂ) + 1 + (u - 1) ≠ 0 := by
  refine forall_congr' fun k ↦ ?_
  ring_nf

private lemma meromorphicBetaHalf_eq_two_mul_gamma_ratio (u : ℂ) :
    meromorphicBetaHalf u =
      2 * ((Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma (((u - 1) + 1) / 2) /
        Complex.Gamma (((u - 1) + 2) / 2)) := by
  have hhalf : Complex.Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ) := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow,
      show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
      ← Complex.ofReal_cpow Real.pi_pos.le (1 / 2 : ℝ)]
  rw [meromorphicBetaHalf_def, hhalf, show (u - 1 + 1) / 2 = u / 2 by ring,
    show (u - 1 + 2) / 2 = (u + 1) / 2 by ring]
  ring

private lemma isOpen_compl_neg_even_nat : IsOpen {u : ℂ | ∀ k : ℕ, 2 * (k : ℂ) + u ≠ 0} := by
  have heq : {u : ℂ | ∀ k : ℕ, 2 * (k : ℂ) + u ≠ 0} =
      (fun u : ℂ ↦ u - 1) ⁻¹' {z : ℂ | ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact even_ne_zero_iff_odd_sub_one u
  rw [heq]
  exact isOpen_compl_neg_odd_nat.preimage (continuous_id.sub continuous_const)

/-- Analyticity of `meromorphicBetaHalf` on $\mathbb{C} \setminus \{0, -2, -4, \ldots\}$. -/
theorem analyticOnNhd_meromorphicBetaHalf :
    AnalyticOnNhd ℂ meromorphicBetaHalf {u : ℂ | ∀ k : ℕ, 2 * (k : ℂ) + u ≠ 0} := by
  intro u hu
  have hu' : ∀ k : ℕ, 2 * (k : ℂ) + 1 + (u - 1) ≠ 0 := (even_ne_zero_iff_odd_sub_one u).mp hu
  have hev : (fun v : ℂ ↦
        2 * ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + (v - 1))) =ᶠ[𝓝 u]
      meromorphicBetaHalf := by
    filter_upwards [isOpen_compl_neg_even_nat.mem_nhds hu] with v hv
    rw [meromorphicBetaHalf_eq_two_mul_gamma_ratio v,
      tsum_centralBinomHalf_div_linear ((even_ne_zero_iff_odd_sub_one v).mp hv)]
  have han : AnalyticAt ℂ
      (fun v : ℂ ↦ 2 * ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + (v - 1))) u := by
    have hcomp : AnalyticAt ℂ
        (fun v : ℂ ↦
          (fun z : ℂ ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z)) (v - 1)) u :=
      (analyticOnNhd_centralBinom_series (u - 1) hu').comp_of_eq
        ((analyticAt_id (𝕜 := ℂ)).sub analyticAt_const) rfl
    exact analyticAt_const.mul hcomp
  exact han.congr hev

/-- **Theorem 6.3 (`(6.6)` — meromorphic form)** on $\mathbb{C} \setminus \{0, -2, -4, \ldots\}$:
$$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (2k + w)^{p+1}}
  = \frac{(-1)^p}{2 p!}
    \frac{d^p}{dw^p} B_{\mathrm{mer}}\!\left(\frac{1}{2}, \frac{w}{2}\right).$$ -/
theorem hasSum_centralBinom_div_pow_eq_iteratedDeriv_meromorphicBetaHalf (p : ℕ) {w : ℂ}
    (hw : ∀ k : ℕ, 2 * (k : ℂ) + w ≠ 0) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + w) ^ (p + 1)))
      ((-1 : ℂ) ^ p / (2 * (p.factorial : ℂ)) * iteratedDeriv p meromorphicBetaHalf w) := by
  have hw' : ∀ k : ℕ, 2 * (k : ℂ) + 1 + (w - 1) ≠ 0 := (even_ne_zero_iff_odd_sub_one w).mp hw
  have hs := hasSum_centralBinom_div_pow_eq_iteratedDeriv p hw'
  let F : ℂ → ℂ := fun z ↦
    (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2)
  have hcomp : iteratedDeriv p (fun u : ℂ ↦ F (u - 1)) w = iteratedDeriv p F (w - 1) := by
    have h := congrFun (iteratedDeriv_comp_sub_const p F (1 : ℂ)) w
    simpa only using h
  have hmer : meromorphicBetaHalf = fun u : ℂ ↦ (2 : ℂ) * F (u - 1) := by
    ext u; exact meromorphicBetaHalf_eq_two_mul_gamma_ratio u
  have hF_an : AnalyticAt ℂ (fun u : ℂ ↦ F (u - 1)) w := by
    have hmer_an := analyticOnNhd_meromorphicBetaHalf w hw
    have hev : (fun u : ℂ ↦ (2 : ℂ)⁻¹ * meromorphicBetaHalf u) = fun u : ℂ ↦ F (u - 1) := by
      ext u; rw [meromorphicBetaHalf_eq_two_mul_gamma_ratio u]; ring
    rw [← hev]
    exact analyticAt_const.mul hmer_an
  have hiter_eq : iteratedDeriv p meromorphicBetaHalf w = 2 * iteratedDeriv p F (w - 1) := by
    rw [hmer, iteratedDeriv_const_mul (2 : ℂ) hF_an.contDiffAt, hcomp]
  rw [hiter_eq]
  have hrhs : (-1 : ℂ) ^ p / (2 * (p.factorial : ℂ)) * (2 * iteratedDeriv p F (w - 1)) =
      (-1 : ℂ) ^ p / (p.factorial : ℂ) * iteratedDeriv p F (w - 1) := by ring
  rw [hrhs]
  refine hs.congr_fun fun k ↦ ?_
  congr 2; ring

/-- `tsum` form of **Theorem 6.3 (`(6.6)` — meromorphic form)** on
$\mathbb{C} \setminus \{0, -2, -4, \ldots\}$. -/
theorem tsum_centralBinom_div_pow_eq_iteratedDeriv_meromorphicBetaHalf (p : ℕ) {w : ℂ}
    (hw : ∀ k : ℕ, 2 * (k : ℂ) + w ≠ 0) :
    ∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + w) ^ (p + 1)) =
      (-1 : ℂ) ^ p / (2 * (p.factorial : ℂ)) * iteratedDeriv p meromorphicBetaHalf w :=
  (hasSum_centralBinom_div_pow_eq_iteratedDeriv_meromorphicBetaHalf p hw).tsum_eq

/-- **Theorem 6.3 (`(6.6)` — Euler beta integral form)** on the open right half-plane
`0 < w.re`:
$$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (2k + w)^{p+1}}
  = \frac{(-1)^p}{2 p!} \frac{d^p}{dw^p} B\left(\frac{1}{2}, \frac{w}{2}\right).$$ -/
theorem hasSum_centralBinom_div_pow_eq_iteratedDeriv_betaIntegral (p : ℕ) {w : ℂ}
    (hw : 0 < w.re) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + w) ^ (p + 1)))
      ((-1 : ℂ) ^ p / (2 * (p.factorial : ℂ)) *
        iteratedDeriv p (fun u : ℂ ↦ Complex.betaIntegral (1 / 2) (u / 2)) w) := by
  have hw0 : ∀ k : ℕ, 2 * (k : ℂ) + w ≠ 0 := fun k hk ↦
    (two_mul_nat_add_re_pos hw k).ne' (by rw [hk, Complex.zero_re])
  have hmer := hasSum_centralBinom_div_pow_eq_iteratedDeriv_meromorphicBetaHalf p hw0
  have hev : meromorphicBetaHalf =ᶠ[𝓝 w] fun u : ℂ ↦ Complex.betaIntegral (1 / 2) (u / 2) := by
    have hre_open : IsOpen {u : ℂ | 0 < u.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hre_open.mem_nhds hw] with u hu
    exact meromorphicBetaHalf_eq_betaIntegral hu
  rwa [(hev.iteratedDeriv p).eq_of_nhds] at hmer

/-- `tsum` form of **Theorem 6.3 (`(6.6)` — Euler beta integral form)** on `0 < w.re`. -/
theorem tsum_centralBinom_div_pow_eq_iteratedDeriv_betaIntegral (p : ℕ) {w : ℂ} (hw : 0 < w.re) :
    ∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + w) ^ (p + 1)) =
      (-1 : ℂ) ^ p / (2 * (p.factorial : ℂ)) *
        iteratedDeriv p (fun u : ℂ ↦ Complex.betaIntegral (1 / 2) (u / 2)) w :=
  (hasSum_centralBinom_div_pow_eq_iteratedDeriv_betaIntegral p hw).tsum_eq

/-- Intermediate Prudnikov evaluation from the proof of **Theorem 6.3** (`0 < w.re`, `z = 1`):
$$\int_0^1 \frac{x^{w-1} (\log x)^p}{\sqrt{1 - x^2}}\,\mathrm{d}x
  = \frac{1}{2} \frac{d^p}{dw^p} B\left(\frac{1}{2}, \frac{w}{2}\right).$$ -/
theorem integral_rpow_log_pow_div_sqrt_one_sub_sq_eq_iteratedDeriv_betaIntegral (p : ℕ) {w : ℂ}
    (hw : 0 < w.re) :
    (∫ x in (0 : ℝ)..1, (x : ℂ) ^ (w - 1) * (Real.log x : ℂ) ^ p /
        ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)) =
      (1 / 2 : ℂ) * iteratedDeriv p (fun u : ℂ ↦ Complex.betaIntegral (1 / 2) (u / 2)) w := by
  have h1 := (hasSum_centralBinom_div_pow_eq_integral_param p hw).tsum_eq
  have h2 := tsum_centralBinom_div_pow_eq_iteratedDeriv_betaIntegral p hw
  have hfac : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hpref_ne : (-1 : ℂ) ^ p / (p.factorial : ℂ) ≠ 0 :=
    div_ne_zero (pow_ne_zero p (by norm_num)) hfac
  have heq := h1.symm.trans h2
  rw [show (-1 : ℂ) ^ p / (2 * (p.factorial : ℂ)) *
      iteratedDeriv p (fun u : ℂ ↦ Complex.betaIntegral (1 / 2) (u / 2)) w =
      ((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
        ((1 / 2 : ℂ) * iteratedDeriv p (fun u : ℂ ↦ Complex.betaIntegral (1 / 2) (u / 2)) w)
      by ring] at heq
  exact mul_left_cancel₀ hpref_ne heq

/-- **Theorem 6.3 (`(6.7)` — meromorphic generating function)**: for `w ∈ ℂ \ {0, -2, -4, ...}`
and `z : ℂ` inside the pole-free disc around `0` (`∀ k : ℕ, ‖z‖ < ‖2 * k + w‖`),
$$\sum_{p=0}^\infty \left(\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (2k + w)^{p+1}}\right) z^p
  = \frac{1}{2} B_{\mathrm{mer}}\!\left(\frac{1}{2}, \frac{w - z}{2}\right).$$ -/
theorem hasSum_tsum_centralBinom_div_pow_eq_meromorphicBetaHalf {w z : ℂ}
    (hw : ∀ k : ℕ, 2 * (k : ℂ) + w ≠ 0) (hz : ∀ k : ℕ, ‖z‖ < ‖2 * (k : ℂ) + w‖) :
    HasSum (fun p : ℕ ↦
        (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + w) ^ (p + 1))) * z ^ p)
      ((1 / 2 : ℂ) * meromorphicBetaHalf (w - z)) := by
  let K : ℕ := ⌈‖w‖ + ‖z‖ + 2⌉₊ + 1
  let s_fin : Finset ℕ := Finset.range K
  have hs_ne : s_fin.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let r_fin : ℝ := s_fin.inf' hs_ne fun k ↦ ‖2 * (k : ℂ) + w‖
  have hz_lt_fin : ‖z‖ < r_fin := (Finset.lt_inf'_iff hs_ne).mpr fun k _ ↦ hz k
  let r_tail : ℝ := ‖z‖ + 1
  let r0 : ℝ := min r_fin r_tail
  have hz_lt_r0 : ‖z‖ < r0 := lt_min hz_lt_fin (by linarith [norm_nonneg z])
  let R_val : ℝ := (‖z‖ + r0) / 2
  have hR_pos : 0 < R_val := by
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
    dsimp [R_val]; linarith
  let R : NNReal := ⟨R_val, hR_pos.le⟩
  have hR_gt_z : ‖z‖ < (R : ℝ) := by
    change ‖z‖ < R_val
    dsimp [R_val]; linarith
  have hR_lt_r0 : (R : ℝ) < r0 := by
    change R_val < r0
    dsimp [R_val]; linarith
  have hball_sub :
      ∀ u ∈ Metric.closedBall (0 : ℂ) (R : ℝ), ∀ k : ℕ, 2 * (k : ℂ) + (w - u) ≠ 0 := by
    intro u hu k
    rw [Metric.mem_closedBall, Complex.dist_eq, sub_zero] at hu
    by_cases hk : k < K
    · have hkr : (R : ℝ) < ‖2 * (k : ℂ) + w‖ :=
        hR_lt_r0.trans_le ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr hk)))
      have htri := norm_sub_norm_le (2 * (k : ℂ) + w) u
      have hsub : 2 * (k : ℂ) + w - u = 2 * (k : ℂ) + (w - u) := by ring
      rw [hsub] at htri
      exact norm_pos_iff.mp (by linarith)
    · have hkK : K ≤ k := Nat.le_of_not_lt hk
      have hK_ge : ‖w‖ + ‖z‖ + 2 ≤ (K : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have hR1 : (R : ℝ) < ‖z‖ + 1 := hR_lt_r0.trans_le (min_le_right _ _)
      have hnat : ‖2 * (k : ℂ)‖ = 2 * (k : ℝ) := by
        have hcast : 2 * (k : ℂ) = (((2 * (k : ℝ) : ℝ) : ℂ)) := by push_cast; ring
        rw [hcast, Complex.norm_of_nonneg (by positivity)]
      have htri2 := norm_sub_norm_le (2 * (k : ℂ)) (-(w - u))
      rw [sub_neg_eq_add, norm_neg, hnat] at htri2
      have hwu : ‖w - u‖ ≤ ‖w‖ + ‖u‖ := norm_sub_le w u
      have hk_ge : ‖w‖ + ‖z‖ + 2 ≤ (k : ℝ) := hK_ge.trans (by exact_mod_cast hkK)
      exact norm_pos_iff.mp (by linarith [norm_nonneg w, norm_nonneg z])
  let g : ℂ → ℂ := fun u ↦ (1 / 2 : ℂ) * meromorphicBetaHalf (w - u)
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) (R : ℝ)) := by
    intro u hu
    have han : AnalyticAt ℂ g u :=
      analyticAt_const.mul ((analyticOnNhd_meromorphicBetaHalf (w - u) (hball_sub u hu)).comp_of_eq
        ((analyticAt_const).sub (analyticAt_id (𝕜 := ℂ))) rfl)
    exact han.differentiableAt.differentiableWithinAt
  have hfps : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 (R : ℝ)) 0 (R : ENNReal) :=
    hg_diff.hasFPowerSeriesOnBall hR_pos
  have hz_ball : z ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
    rw [Metric.mem_eball, edist_dist, Complex.dist_eq, sub_zero, ENNReal.coe_nnreal_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hR_pos)).mpr hR_gt_z
  have hsum := hfps.hasSum hz_ball
  rw [zero_add] at hsum
  refine hsum.congr_fun fun p ↦ ?_
  have hfac : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hfps_term := hfps.factorial_smul z p
  have hiter_fderiv : (iteratedFDeriv ℂ p g 0) (fun _ : Fin p ↦ z) =
      z ^ p * iteratedDeriv p g 0 := by
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_fin,
      smul_eq_mul]
  have hcomp_deriv : iteratedDeriv p g 0 =
      (1 / 2 : ℂ) * ((-1 : ℂ) ^ p * iteratedDeriv p meromorphicBetaHalf w) := by
    have hg_an : AnalyticAt ℂ (fun u : ℂ ↦ meromorphicBetaHalf (w - u)) 0 :=
      (analyticOnNhd_meromorphicBetaHalf w hw).comp_of_eq
        ((analyticAt_const).sub (analyticAt_id (𝕜 := ℂ))) (sub_zero w)
    have hcomp_eq : iteratedDeriv p (fun u : ℂ ↦ meromorphicBetaHalf (w - u)) 0 =
        (-1 : ℂ) ^ p * iteratedDeriv p meromorphicBetaHalf w := by
      have h := congrFun (iteratedDeriv_comp_const_sub p meromorphicBetaHalf w) 0
      simpa only [sub_zero, zsmul_eq_mul, smul_eq_mul] using h
    dsimp [g]
    rw [iteratedDeriv_const_mul (1 / 2 : ℂ) hg_an.contDiffAt, hcomp_eq]
  have hp_smul : (p.factorial : ℂ) * ((cauchyPowerSeries g 0 (R : ℝ) p) fun _ ↦ z) =
      z ^ p * ((1 / 2 : ℂ) * ((-1 : ℂ) ^ p * iteratedDeriv p meromorphicBetaHalf w)) := by
    have h1 : (p.factorial : ℂ) * ((cauchyPowerSeries g 0 (R : ℝ) p) fun _ ↦ z) =
        (p.factorial • (cauchyPowerSeries g 0 (R : ℝ) p) fun _ ↦ z) := by
      rw [nsmul_eq_mul]
    rw [h1, hfps_term, hiter_fderiv, hcomp_deriv]
  have hterm_eq : ((cauchyPowerSeries g 0 (R : ℝ) p) fun _ ↦ z) =
      ((-1 : ℂ) ^ p / (2 * (p.factorial : ℂ)) * iteratedDeriv p meromorphicBetaHalf w) *
        z ^ p := by
    have hinv := congrArg (fun t : ℂ ↦ (p.factorial : ℂ)⁻¹ * t) hp_smul
    rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul] at hinv
    rw [hinv]
    ring
  rw [hterm_eq, tsum_centralBinom_div_pow_eq_iteratedDeriv_meromorphicBetaHalf p hw]

/-- `tsum` form of **Theorem 6.3 (`(6.7)` — meromorphic generating function)**. -/
theorem tsum_tsum_centralBinom_div_pow_eq_meromorphicBetaHalf {w z : ℂ}
    (hw : ∀ k : ℕ, 2 * (k : ℂ) + w ≠ 0) (hz : ∀ k : ℕ, ‖z‖ < ‖2 * (k : ℂ) + w‖) :
    ∑' p : ℕ, (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + w) ^ (p + 1))) * z ^ p =
      (1 / 2 : ℂ) * meromorphicBetaHalf (w - z) :=
  (hasSum_tsum_centralBinom_div_pow_eq_meromorphicBetaHalf hw hz).tsum_eq

/-- **Theorem 6.3 (`(6.7)` — Euler beta integral form)**: when additionally `0 < (w - z).re`,
$$\sum_{p=0}^\infty \left(\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (2k + w)^{p+1}}\right) z^p
  = \frac{1}{2} B\left(\frac{1}{2}, \frac{w - z}{2}\right).$$ -/
theorem hasSum_tsum_centralBinom_div_pow_eq_betaIntegral {w z : ℂ}
    (hw : ∀ k : ℕ, 2 * (k : ℂ) + w ≠ 0) (hz : ∀ k : ℕ, ‖z‖ < ‖2 * (k : ℂ) + w‖)
    (hwz : 0 < (w - z).re) :
    HasSum (fun p : ℕ ↦
        (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + w) ^ (p + 1))) * z ^ p)
      ((1 / 2 : ℂ) * Complex.betaIntegral (1 / 2) ((w - z) / 2)) := by
  simpa only [meromorphicBetaHalf_eq_betaIntegral hwz] using
    hasSum_tsum_centralBinom_div_pow_eq_meromorphicBetaHalf hw hz

end Papers.arxiv_2511_00109

end

end
