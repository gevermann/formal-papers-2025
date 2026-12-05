module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Kaplan, Xin Liu, "Confidence
   intervals for intentionally biased estimators", arXiv:2502.00450 (v1),
   https://arxiv.org/abs/2502.00450v1, DOI: https://doi.org/10.1080/07474938.2024.2312288.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00450.Setup

import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.GaussianTail.TaylorBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Equal-MSE, Lower-MSE, and Bias-Bound Calibrated Confidence Intervals

This module formalizes the equal-MSE coverage probability comparisons (Section 3), lower-MSE
coverage probability comparisons (Section 4), and bias-bound calibrated confidence interval
$\mathrm{CI}_5$ coverage and length theory (Section 5, including the worked $s_2 / s_1 = 1 / 2$
example of Section 5.2) from David M. Kaplan and Xin Liu, *"Confidence intervals for intentionally
biased estimators"* (`arXiv:2502.00450v1`), proved under standard Lean axioms.

## Main declarations

- `tendsto_cp_nhdsLT_pi_div_two_of_one_lt`, `tendsto_cp_nhdsLT_pi_div_two_one`,
  `tendsto_cp_nhdsLT_pi_div_two_of_lt_one`: boundary behavior of $\mathrm{CP}(t, z)$ as
  $t \to (\pi / 2)^-$ in the regimes $z > 1$, $z = 1$, and $0 \le z < 1$.
- `hasDerivAt_cp_t`, `stdNormalPdf_sub_div_eq_mul_exp`, `deriv_cp_t_eq`,
  `strictMonoOn_cp_t_of_sqrt_three_le`, `cp_gt_cp_zero_of_sqrt_three_le`: derivative factorization
  of $t \mapsto \mathrm{CP}(t, z)$ and strict monotonicity on $[0, \pi / 2)$ for $z \ge \sqrt{3}$.
- `stdNormalCdf_sqrt_three_lt`, `sqrt_three_lt_critVal`, `stdNormalCdf_16448535_lt`,
  `stdNormalCdf_1644854_gt`, `critVal_one_tenth_gt`, `critVal_one_tenth_lt`,
  `cp_critVal_one_tenth_gt`, `cp_scaled_critVal_one_tenth_gt`: certified Gaussian Taylor quantile
  and coverage probability enclosures at confidence levels $1 - \alpha \ge 0.917$ and
  $1 - \alpha = 0.9$.
- `cp_gt_of_equalMse_ge_917`, `coverageProbFormula_gt_of_equalMse`,
  `measureReal_mem_ci2_gt_of_equalMse`, `measureReal_mem_ci2_ge_of_equalMse_one_tenth`,
  `equalMse_coverage_comparison`: equal-MSE coverage dominance of $\mathrm{CI}_2$ over
  $\mathrm{CI}_1$.
- `measureReal_mem_ci2_gt_of_lowerMse_of_lt`, `measureReal_mem_ci2_gt_of_lowerMse_of_ne_zero`,
  `measureReal_mem_ci2_ge_of_lowerMse`, `measureReal_mem_ci2_ge_of_lowerMse_one_tenth`,
  `lowerMse_coverage_comparison`: lower-MSE coverage dominance of $\mathrm{CI}_2$ over
  $\mathrm{CI}_1$ and uniform convergence to $1$ as $|b_2| \to s_1$.
- `tildeZ_pos`, `cp_arccos_tildeZ`, `tildeZ_self`, `coverageProbFormula_tildeZ_eq_of_equalMse`,
  `coverageProbFormula_tildeZ_ge_of_lowerMse`, `coverageProbFormula_tildeZ_gt_of_strictLowerMse`,
  `measureReal_mem_ci5_eq_of_equalMse`, `measureReal_mem_ci5_eq_at_pm_sqrt`,
  `measureReal_mem_ci5_ge_of_lowerMse`, `isLeast_coverageProb_ci5`, `sInf_coverageProb_ci5_eq`:
  exact worst-case coverage $1 - \alpha$ of $\mathrm{CI}_5$ over the lower-MSE bias interval
  $[-\sqrt{s_1^2 - s_2^2}, \sqrt{s_1^2 - s_2^2}]$, attained at $\pm\sqrt{s_1^2 - s_2^2}$.
- `tildeZ_lt_critVal_of_ge_917`, `volume_real_ci5_lt_volume_real_ci2`,
  `tildeZ_one_tenth_lt_scaled`, `volume_real_ci5_lt_scaled_volume_real_ci2_one_tenth`,
  `volume_real_ci5_le_scaled_volume_real_ci2_one_tenth`, `tildeZ_one_half_one_tenth_lt_critVal`,
  `volume_real_ci5_one_half_lt_volume_real_ci2_one_tenth`: length comparisons between
  $\mathrm{CI}_5$ and $\mathrm{CI}_2$ and the worked $s_2 / s_1 = 1 / 2$ example.

## Source correspondence

`Kaplan_Liu_2024_CI_AM_arXiv.tex` (`arXiv:2502.00450v1`):
- `\label{sec:equal-MSE}`, `\label{res:equal-MSE}` (Section 3, Theorem 1,
  lines 542–679): `tendsto_cp_nhdsLT_pi_div_two_of_one_lt`, `tendsto_cp_nhdsLT_pi_div_two_one`,
  `tendsto_cp_nhdsLT_pi_div_two_of_lt_one`, `hasDerivAt_cp_t`, `stdNormalPdf_sub_div_eq_mul_exp`,
  `deriv_cp_t_eq`, `strictMonoOn_cp_t_of_sqrt_three_le`, `cp_gt_cp_zero_of_sqrt_three_le`,
  `stdNormalCdf_sqrt_three_lt`, `sqrt_three_lt_critVal`, `stdNormalCdf_16448535_lt`,
  `stdNormalCdf_1644854_gt`, `critVal_one_tenth_gt`, `critVal_one_tenth_lt`,
  `cp_critVal_one_tenth_gt`, `cp_gt_of_equalMse_ge_917`, `coverageProbFormula_gt_of_equalMse`,
  `measureReal_mem_ci2_gt_of_equalMse`, `measureReal_mem_ci2_ge_of_equalMse_one_tenth`,
  `equalMse_coverage_comparison`.
- `\label{sec:lower-MSE}`, `\label{res:lower-MSE}` (Section 4, Corollary 2, lines 687–706):
  `measureReal_mem_ci2_gt_of_lowerMse_of_lt`, `measureReal_mem_ci2_gt_of_lowerMse_of_ne_zero`,
  `measureReal_mem_ci2_ge_of_lowerMse`, `measureReal_mem_ci2_ge_of_lowerMse_one_tenth`,
  `lowerMse_coverage_comparison`.
- `\label{sec:bias-bound}`, `\label{res:CI5-length}` (Section 5, Theorems 4
  and 5 and Section 5.2, lines 766–934): `tildeZ_pos`, `cp_arccos_tildeZ`, `tildeZ_self`,
  `coverageProbFormula_tildeZ_eq_of_equalMse`, `coverageProbFormula_tildeZ_ge_of_lowerMse`,
  `coverageProbFormula_tildeZ_gt_of_strictLowerMse`, `measureReal_mem_ci5_eq_of_equalMse`,
  `measureReal_mem_ci5_eq_at_pm_sqrt`, `measureReal_mem_ci5_ge_of_lowerMse`,
  `isLeast_coverageProb_ci5`, `sInf_coverageProb_ci5_eq`, `tildeZ_lt_critVal_of_ge_917`,
  `volume_real_ci5_lt_volume_real_ci2`, `cp_scaled_critVal_one_tenth_gt`,
  `tildeZ_one_tenth_lt_scaled`, `volume_real_ci5_lt_scaled_volume_real_ci2_one_tenth`,
  `volume_real_ci5_le_scaled_volume_real_ci2_one_tenth`, `mseParam_half_half`,
  `coverageProbFormula_one_half_half`, `mseParam_sqrt_three_div_two_half`,
  `coverageProbFormula_one_sqrt_three_div_two_half`,
  `coverageProbFormula_tildeZ_example_max_bias`, `coverageProbFormula_tildeZ_example_half_bias_gt`,
  `tildeZ_one_half_one_tenth_lt_critVal`,
  `volume_real_ci5_one_half_lt_volume_real_ci2_one_tenth`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal

namespace Papers.arxiv_2502_00450

/-! ### Part 1: Boundary Limits, Calculus, and Monotonicity of `cp t z` in $t$ -/

private lemma tendsto_sin_nhdsLT_pi_div_two :
    Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
  rw [← Real.sin_pi_div_two]
  exact Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_cos_nhdsLT_pi_div_two :
    Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.cos ?_ ?_
  · rw [← Real.cos_pi_div_two]
    exact Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with t ht
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩

private lemma tendsto_inv_cos_nhdsLT_pi_div_two :
    Tendsto (fun t ↦ (Real.cos t)⁻¹) (𝓝[<] (Real.pi / 2)) atTop :=
  tendsto_inv_nhdsGT_zero.comp tendsto_cos_nhdsLT_pi_div_two

private lemma tendsto_neg_sub_sin_div_cos_nhdsLT_pi_div_two {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun t ↦ (-z - Real.sin t) / Real.cos t) (𝓝[<] (Real.pi / 2)) atBot := by
  have hnum : Tendsto (fun t ↦ -z - Real.sin t) (𝓝[<] (Real.pi / 2)) (𝓝 (-z - 1)) :=
    tendsto_const_nhds.sub tendsto_sin_nhdsLT_pi_div_two
  exact hnum.neg_mul_atTop (by linarith) tendsto_inv_cos_nhdsLT_pi_div_two

/-- As $t \to (\pi / 2)^-$ (maximal equal-MSE bias $|b_2| \to s_1$), $\mathrm{CP}(t, z) \to 1$
whenever the critical value satisfies $z > 1$. -/
theorem tendsto_cp_nhdsLT_pi_div_two_of_one_lt {z : ℝ} (hz : 1 < z) :
    Tendsto (fun t ↦ cp t z) (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
  have hnum : Tendsto (fun t ↦ z - Real.sin t) (𝓝[<] (Real.pi / 2)) (𝓝 (z - 1)) :=
    tendsto_const_nhds.sub tendsto_sin_nhdsLT_pi_div_two
  have h1 : Tendsto (fun t ↦ (z - Real.sin t) / Real.cos t) (𝓝[<] (Real.pi / 2)) atTop :=
    hnum.pos_mul_atTop (sub_pos.mpr hz) tendsto_inv_cos_nhdsLT_pi_div_two
  have h2 := tendsto_neg_sub_sin_div_cos_nhdsLT_pi_div_two (zero_le_one.trans hz.le)
  have hlim := (tendsto_stdNormalCdf_atTop.comp h1).sub (tendsto_stdNormalCdf_atBot.comp h2)
  rw [sub_zero] at hlim
  exact hlim.congr fun t ↦ (cp_eq_div t z).symm

/-- At the threshold critical value $z = 1$, $\mathrm{CP}(t, 1) \to 1 / 2$ as
$t \to (\pi / 2)^-$. -/
theorem tendsto_cp_nhdsLT_pi_div_two_one :
    Tendsto (fun t ↦ cp t 1) (𝓝[<] (Real.pi / 2)) (𝓝 (1 / 2)) := by
  have hcos0 : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    rw [← Real.cos_pi_div_two]
    exact Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun t ↦ 1 + Real.sin t) (𝓝[<] (Real.pi / 2)) (𝓝 (1 + 1)) :=
    tendsto_const_nhds.add tendsto_sin_nhdsLT_pi_div_two
  have hquot0 : Tendsto (fun t ↦ Real.cos t / (1 + Real.sin t)) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    have hdiv := hcos0.div hden (by norm_num)
    rwa [zero_div] at hdiv
  have h1 : Tendsto (fun t ↦ (1 - Real.sin t) / Real.cos t) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    refine hquot0.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with t ht
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
    have hsin_pos : 0 < 1 + Real.sin t := by
      linarith [Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [Real.pi_pos, ht.2])]
    rw [div_eq_div_iff hsin_pos.ne' hcos_pos.ne']
    linear_combination Real.sin_sq_add_cos_sq t
  have hcdf1 : Tendsto (fun t ↦ stdNormalCdf ((1 - Real.sin t) / Real.cos t))
      (𝓝[<] (Real.pi / 2)) (𝓝 (1 / 2)) := by
    rw [← stdNormalCdf_zero]
    exact continuous_stdNormalCdf.continuousAt.tendsto.comp h1
  have h2 := tendsto_neg_sub_sin_div_cos_nhdsLT_pi_div_two zero_le_one
  have hlim := hcdf1.sub (tendsto_stdNormalCdf_atBot.comp h2)
  rw [sub_zero] at hlim
  exact hlim.congr fun t ↦ (cp_eq_div t 1).symm

/-- For $0 \le z < 1$, $\mathrm{CP}(t, z) \to 0$ as $t \to (\pi / 2)^-$. -/
theorem tendsto_cp_nhdsLT_pi_div_two_of_lt_one {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1) :
    Tendsto (fun t ↦ cp t z) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
  have hnum : Tendsto (fun t ↦ z - Real.sin t) (𝓝[<] (Real.pi / 2)) (𝓝 (z - 1)) :=
    tendsto_const_nhds.sub tendsto_sin_nhdsLT_pi_div_two
  have h1 : Tendsto (fun t ↦ (z - Real.sin t) / Real.cos t) (𝓝[<] (Real.pi / 2)) atBot :=
    hnum.neg_mul_atTop (sub_neg.mpr hz₁) tendsto_inv_cos_nhdsLT_pi_div_two
  have h2 := tendsto_neg_sub_sin_div_cos_nhdsLT_pi_div_two hz₀
  have hlim := (tendsto_stdNormalCdf_atBot.comp h1).sub (tendsto_stdNormalCdf_atBot.comp h2)
  rw [sub_zero] at hlim
  exact hlim.congr fun t ↦ (cp_eq_div t z).symm

private lemma hasDerivAt_sub_sin_div_cos {t : ℝ} (ht : Real.cos t ≠ 0) (z : ℝ) :
    HasDerivAt (fun u ↦ (z - Real.sin u) / Real.cos u)
      ((z * Real.sin t - 1) / (Real.cos t) ^ 2) t := by
  have hnum : HasDerivAt (fun u ↦ z - Real.sin u) (-Real.cos t) t := by
    simpa using (Real.hasDerivAt_sin t).const_sub z
  refine (hnum.div (Real.hasDerivAt_cos t) ht).congr_deriv ?_
  congr 1
  linear_combination -Real.sin_sq_add_cos_sq t

/-- Derivative of $t \mapsto \mathrm{CP}(t, z)$ with respect to the equal-MSE angle parameter $t$
at any point with $\cos t \ne 0$. -/
theorem hasDerivAt_cp_t {t : ℝ} (ht : Real.cos t ≠ 0) (z : ℝ) :
    HasDerivAt (fun u ↦ cp u z)
      (((z * Real.sin t - 1) * stdNormalPdf ((z - Real.sin t) / Real.cos t) +
        (z * Real.sin t + 1) * stdNormalPdf ((z + Real.sin t) / Real.cos t)) /
          (Real.cos t) ^ 2) t := by
  have hfun : (fun u ↦ cp u z) = fun u ↦
      stdNormalCdf ((z - Real.sin u) / Real.cos u) -
        stdNormalCdf ((-z - Real.sin u) / Real.cos u) := funext fun u ↦ cp_eq_div u z
  rw [hfun]
  have hd1 := (hasDerivAt_stdNormalCdf ((z - Real.sin t) / Real.cos t)).comp t
    (hasDerivAt_sub_sin_div_cos ht z)
  have hd2 := (hasDerivAt_stdNormalCdf ((-z - Real.sin t) / Real.cos t)).comp t
    (hasDerivAt_sub_sin_div_cos ht (-z))
  have hpdf_eq : stdNormalPdf ((-z - Real.sin t) / Real.cos t) =
      stdNormalPdf ((z + Real.sin t) / Real.cos t) := by
    rw [show (-z - Real.sin t) / Real.cos t = -((z + Real.sin t) / Real.cos t) by ring,
      stdNormalPdf_neg]
  refine (hd1.sub hd2).congr_deriv ?_
  rw [hpdf_eq]
  ring

/-- Exponential ratio identity for the standard normal density at shifted arguments $(z - s) / c$
and $(z + s) / c$. -/
theorem stdNormalPdf_sub_div_eq_mul_exp (z s c : ℝ) :
    stdNormalPdf ((z - s) / c) =
      stdNormalPdf ((z + s) / c) * Real.exp (2 * z * s / c ^ 2) := by
  rw [stdNormalPdf_eq, stdNormalPdf_eq, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Factored formula for $\frac{\partial}{\partial t} \mathrm{CP}(t, z)$ when $\cos t \ne 0$. -/
theorem deriv_cp_t_eq {t : ℝ} (ht : Real.cos t ≠ 0) (z : ℝ) :
    deriv (fun u ↦ cp u z) t =
      stdNormalPdf ((z + Real.sin t) / Real.cos t) / (Real.cos t) ^ 2 *
        ((z * Real.sin t - 1) *
          Real.exp (2 * z * Real.sin t / (1 - Real.sin t ^ 2)) +
            (z * Real.sin t + 1)) := by
  rw [(hasDerivAt_cp_t ht z).deriv, stdNormalPdf_sub_div_eq_mul_exp, Real.cos_sq' t]
  ring

private def cpLogAux (z s : ℝ) : ℝ :=
  Real.log (1 + z * s) - Real.log (1 - z * s) - 2 * z * s / (1 - s ^ 2)

private lemma cpLogAux_zero (z : ℝ) : cpLogAux z 0 = 0 := by simp [cpLogAux]

private lemma hasDerivAt_cpLogAux {z s : ℝ} (hs1 : 1 + z * s ≠ 0) (hs2 : 1 - z * s ≠ 0)
    (hs3 : 1 - s ^ 2 ≠ 0) :
    HasDerivAt (cpLogAux z)
      (2 * z * s ^ 2 * ((z ^ 2 - 3) + (z ^ 2 + 1) * s ^ 2) /
        ((1 - z ^ 2 * s ^ 2) * (1 - s ^ 2) ^ 2)) s := by
  have hd1 : HasDerivAt (fun u ↦ Real.log (1 + z * u)) (z / (1 + z * s)) s :=
    (((hasDerivAt_id s).const_mul z).const_add 1 |>.congr_deriv (by ring)).log hs1
  have hd2 : HasDerivAt (fun u ↦ Real.log (1 - z * u)) (-z / (1 - z * s)) s :=
    (((hasDerivAt_id s).const_mul z).const_sub 1 |>.congr_deriv (by ring)).log hs2
  have hd3 : HasDerivAt (fun u ↦ 2 * z * u / (1 - u ^ 2))
      (2 * z * (1 + s ^ 2) / (1 - s ^ 2) ^ 2) s := by
    have hnum : HasDerivAt (fun u ↦ 2 * z * u) (2 * z) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * z)
    have hden : HasDerivAt (fun u ↦ 1 - u ^ 2) (-(2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_sub 1
    exact (hnum.div hden hs3).congr_deriv (by congr 1; ring)
  refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
  rw [div_sub_div _ _ hs1 hs2, div_sub_div _ _ (mul_ne_zero hs1 hs2) (pow_ne_zero 2 hs3)]
  congr 1 <;> ring

private lemma continuousOn_cpLogAux {z a b : ℝ} (ha : 0 ≤ a) (hb : b < 1) (hzb : z * b < 1)
    (hz : 0 < z) :
    ContinuousOn (cpLogAux z) (Set.Icc a b) := by
  unfold cpLogAux
  refine ((ContinuousOn.log (by fun_prop) ?_).sub
    (ContinuousOn.log (by fun_prop) ?_)).sub
    (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
  · intro u hu; exact (by nlinarith [hu.1, ha, hz] : 0 < 1 + z * u).ne'
  · intro u hu; exact (by nlinarith [hu.2, hzb, hz] : 0 < 1 - z * u).ne'
  · intro u hu; exact (by nlinarith [hu.1, hu.2, ha, hb] : 0 < 1 - u ^ 2).ne'

private lemma strictMonoOn_cpLogAux_of_ge {z a b : ℝ} (hz : 0 < z) (ha : 0 ≤ a) (hb : b < 1)
    (hzb : z * b < 1) (hturn : 3 - z ^ 2 ≤ (z ^ 2 + 1) * a ^ 2) :
    StrictMonoOn (cpLogAux z) (Set.Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) (continuousOn_cpLogAux ha hb hzb hz)
    fun u hu ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hu
  have hu_pos : 0 < u := ha.trans_lt hu.1
  have hu1 : 0 < 1 + z * u := by nlinarith [hz, hu_pos]
  have hu2 : 0 < 1 - z * u := by nlinarith [hu.2, hzb, hz]
  have hu3 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2, ha, hb]
  have hu4 : 0 < 1 - z ^ 2 * u ^ 2 := by
    rw [show 1 - z ^ 2 * u ^ 2 = (1 + z * u) * (1 - z * u) by ring]
    exact mul_pos hu1 hu2
  rw [(hasDerivAt_cpLogAux hu1.ne' hu2.ne' hu3.ne').deriv]
  have hu_sq : a ^ 2 < u ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg ha, abs_of_pos hu_pos]; exact hu.1)
  have hfac2 : 0 < (z ^ 2 - 3) + (z ^ 2 + 1) * u ^ 2 := by
    have : (z ^ 2 + 1) * a ^ 2 < (z ^ 2 + 1) * u ^ 2 :=
      mul_lt_mul_of_pos_left hu_sq (by positivity)
    linarith [hturn]
  exact div_pos (mul_pos (by positivity) hfac2) (by positivity)

private lemma deriv_cp_t_pos_of_one_le_mul {z t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 2))
    (hzs : 1 ≤ z * Real.sin t) :
    0 < deriv (fun u ↦ cp u z) t := by
  have hcos_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
  rw [deriv_cp_t_eq hcos_pos.ne' z]
  have hpdf_pos : 0 < stdNormalPdf ((z + Real.sin t) / Real.cos t) / (Real.cos t) ^ 2 :=
    div_pos (stdNormalPdf_pos _) (sq_pos_of_pos hcos_pos)
  have hnonneg : 0 ≤ (z * Real.sin t - 1) *
      Real.exp (2 * z * Real.sin t / (1 - Real.sin t ^ 2)) :=
    mul_nonneg (sub_nonneg.mpr hzs) (Real.exp_pos _).le
  exact mul_pos hpdf_pos (by linarith)

private lemma deriv_cp_t_pos_iff_cpLogAux_pos {z t : ℝ} (hz : 0 < z)
    (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) (hzs : z * Real.sin t < 1) :
    0 < deriv (fun u ↦ cp u z) t ↔ 0 < cpLogAux z (Real.sin t) := by
  set s := Real.sin t
  have hcos_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [Real.pi_pos, ht.2])
  have h1sub : 0 < 1 - z * s := sub_pos.mpr hzs
  have h1add : 0 < 1 + z * s := by nlinarith [hz, hs_pos]
  have hpdf_pos : 0 < stdNormalPdf ((z + s) / Real.cos t) / (Real.cos t) ^ 2 :=
    div_pos (stdNormalPdf_pos _) (sq_pos_of_pos hcos_pos)
  rw [deriv_cp_t_eq hcos_pos.ne' z, mul_pos_iff_of_pos_left hpdf_pos]
  change 0 < (z * s - 1) * Real.exp (2 * z * s / (1 - s ^ 2)) + (z * s + 1) ↔
    0 < Real.log (1 + z * s) - Real.log (1 - z * s) - 2 * z * s / (1 - s ^ 2)
  have h1 : 0 < (z * s - 1) * Real.exp (2 * z * s / (1 - s ^ 2)) + (z * s + 1) ↔
      Real.exp (2 * z * s / (1 - s ^ 2)) < (1 + z * s) / (1 - z * s) := by
    rw [lt_div_iff₀ h1sub]; constructor <;> intro h <;> linarith
  rw [h1, ← Real.lt_log_iff_exp_lt (div_pos h1add h1sub),
    Real.log_div h1add.ne' h1sub.ne', sub_pos]

private lemma deriv_cp_t_neg_iff_cpLogAux_neg {z t : ℝ} (hz : 0 < z)
    (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) (hzs : z * Real.sin t < 1) :
    deriv (fun u ↦ cp u z) t < 0 ↔ cpLogAux z (Real.sin t) < 0 := by
  set s := Real.sin t
  have hcos_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [Real.pi_pos, ht.2])
  have h1sub : 0 < 1 - z * s := sub_pos.mpr hzs
  have h1add : 0 < 1 + z * s := by nlinarith [hz, hs_pos]
  have hpdf_pos : 0 < stdNormalPdf ((z + s) / Real.cos t) / (Real.cos t) ^ 2 :=
    div_pos (stdNormalPdf_pos _) (sq_pos_of_pos hcos_pos)
  rw [deriv_cp_t_eq hcos_pos.ne' z]
  have hmul : stdNormalPdf ((z + s) / Real.cos t) / (Real.cos t) ^ 2 *
      ((z * s - 1) * Real.exp (2 * z * s / (1 - s ^ 2)) + (z * s + 1)) < 0 ↔
      (z * s - 1) * Real.exp (2 * z * s / (1 - s ^ 2)) + (z * s + 1) < 0 :=
    ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hpdf_pos h⟩
  rw [hmul]
  change (z * s - 1) * Real.exp (2 * z * s / (1 - s ^ 2)) + (z * s + 1) < 0 ↔
    Real.log (1 + z * s) - Real.log (1 - z * s) - 2 * z * s / (1 - s ^ 2) < 0
  have h1 : (z * s - 1) * Real.exp (2 * z * s / (1 - s ^ 2)) + (z * s + 1) < 0 ↔
      (1 + z * s) / (1 - z * s) < Real.exp (2 * z * s / (1 - s ^ 2)) := by
    rw [div_lt_iff₀ h1sub]; constructor <;> intro h <;> linarith
  rw [h1, ← Real.log_lt_iff_lt_exp (div_pos h1add h1sub),
    Real.log_div h1add.ne' h1sub.ne', sub_neg]

private lemma continuousOn_cp_t (z : ℝ) :
    ContinuousOn (fun t ↦ cp t z) (Set.Ico 0 (Real.pi / 2)) := by
  have hfun : (fun t ↦ cp t z) = fun t ↦
      stdNormalCdf ((z - Real.sin t) / Real.cos t) -
        stdNormalCdf ((-z - Real.sin t) / Real.cos t) := funext fun t ↦ cp_eq_div t z
  rw [hfun]
  have hcos_ne : ∀ t ∈ Set.Ico 0 (Real.pi / 2), Real.cos t ≠ 0 := fun t ht ↦
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩).ne'
  refine (continuous_stdNormalCdf.comp_continuousOn
    (ContinuousOn.div (by fun_prop) (by fun_prop) hcos_ne)).sub
    (continuous_stdNormalCdf.comp_continuousOn
      (ContinuousOn.div (by fun_prop) (by fun_prop) hcos_ne))

/-- When the critical value satisfies $z \ge \sqrt{3}$, the equal-MSE coverage probability
$t \mapsto \mathrm{CP}(t, z)$ is strictly increasing on $[0, \pi / 2)$. -/
theorem strictMonoOn_cp_t_of_sqrt_three_le {z : ℝ} (hz : Real.sqrt 3 ≤ z) :
    StrictMonoOn (fun t ↦ cp t z) (Set.Ico 0 (Real.pi / 2)) := by
  have hz_pos : 0 < z := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hz
  have hz_sq : 3 ≤ z ^ 2 := by
    have h := mul_self_le_mul_self (Real.sqrt_nonneg 3) hz
    rwa [← sq, ← sq, Real.sq_sqrt (by norm_num)] at h
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 (Real.pi / 2)) (continuousOn_cp_t z) fun t ht ↦ ?_
  rw [interior_Ico] at ht
  by_cases hzs : z * Real.sin t < 1
  · rw [deriv_cp_t_pos_iff_cpLogAux_pos hz_pos ht hzs]
    set s := Real.sin t
    have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [Real.pi_pos, ht.2])
    have hs_lt : s < 1 := by
      have : 1 < z := by nlinarith
      nlinarith
    have hmono := strictMonoOn_cpLogAux_of_ge hz_pos le_rfl hs_lt hzs (by simpa using hz_sq)
    rw [← cpLogAux_zero z]
    exact hmono ⟨le_rfl, hs_pos.le⟩ ⟨hs_pos.le, le_rfl⟩ hs_pos
  · exact deriv_cp_t_pos_of_one_le_mul ht (not_lt.mp hzs)

/-- For $z \ge \sqrt{3}$ and any nonzero angle $t \in (-\pi / 2, \pi / 2)$ ($t \ne 0$),
$\mathrm{CP}(0, z) < \mathrm{CP}(t, z)$. -/
theorem cp_gt_cp_zero_of_sqrt_three_le {t z : ℝ} (hz : Real.sqrt 3 ≤ z) (ht0 : t ≠ 0)
    (ht : |t| < Real.pi / 2) :
    cp 0 z < cp t z := by
  have habs_pos : 0 < |t| := abs_pos.mpr ht0
  have hlt : cp 0 z < cp |t| z :=
    strictMonoOn_cp_t_of_sqrt_three_le hz ⟨le_rfl, half_pos Real.pi_pos⟩
      ⟨habs_pos.le, ht⟩ habs_pos
  rcases abs_choice t with h | h
  · rwa [h] at hlt
  · rwa [h, cp_neg] at hlt

/-! ### Part 2: Certified Gaussian Quantile and Coverage Probability Enclosures -/

private lemma stdNormalCdf_eq_half_add_integral (x : ℝ) :
    stdNormalCdf x =
      1 / 2 + (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) := by
  have h1 := ProbabilityTheory.gaussianQ_eq_one_sub_cdf x
  have h2 := ProbabilityTheory.gaussianQ_eq_half_sub_intervalIntegral x
  rw [← stdNormalCdf_def] at h1
  linarith

private lemma stdNormalCdf_gt_of_even_taylor (m : ℕ) {x : ℝ} (hx : 0 < x)
    (hpoly : 0 ≤ Real.gaussianTailTaylorPoly (2 * m) x) :
    1 / 2 + 0.3989422804 * Real.gaussianTailTaylorPoly (2 * m) x < stdNormalCdf x := by
  rw [stdNormalCdf_eq_half_add_integral]
  have hint := Real.gaussianTailTaylorPoly_even_lt_integral m hx
  have h1 : 0.3989422804 * Real.gaussianTailTaylorPoly (2 * m) x ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.gaussianTailTaylorPoly (2 * m) x :=
    mul_le_mul_of_nonneg_right Real.inv_sqrt_two_pi_gt.le hpoly
  have h2 : (Real.sqrt (2 * Real.pi))⁻¹ * Real.gaussianTailTaylorPoly (2 * m) x <
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) :=
    mul_lt_mul_of_pos_left hint (by positivity)
  linarith

private lemma stdNormalCdf_lt_of_odd_taylor (m : ℕ) {x : ℝ} (hx : 0 < x) :
    stdNormalCdf x < 1 / 2 + 0.3989422805 * Real.gaussianTailTaylorPoly (2 * m + 1) x := by
  rw [stdNormalCdf_eq_half_add_integral]
  have hint := Real.integral_lt_gaussianTailTaylorPoly_odd m hx
  have hint_nonneg : 0 ≤ ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) :=
    Real.gaussianTailTaylorPoly_zero x ▸ Real.gaussianTailTaylorPoly_even_le_integral 0 hx.le
  have h1 : (Real.sqrt (2 * Real.pi))⁻¹ * (∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2)) <
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.gaussianTailTaylorPoly (2 * m + 1) x :=
    mul_lt_mul_of_pos_left hint (by positivity)
  have h2 : (Real.sqrt (2 * Real.pi))⁻¹ * Real.gaussianTailTaylorPoly (2 * m + 1) x ≤
      0.3989422805 * Real.gaussianTailTaylorPoly (2 * m + 1) x :=
    mul_le_mul_of_nonneg_right Real.inv_sqrt_two_pi_lt.le (hint_nonneg.trans hint.le)
  linarith

private lemma pow_two_mul_add_one_sqrt_three (k : ℕ) :
    (Real.sqrt 3) ^ (2 * k + 1) = (3 : ℝ) ^ k * Real.sqrt 3 := by
  rw [pow_add, pow_mul, Real.sq_sqrt (by norm_num), pow_one]

private lemma sqrt_three_lt_1732051 : Real.sqrt 3 < 1.732051 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma sqrt_three_gt_1732050 : 1.732050 < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- Certified upper bound $\Phi(\sqrt{3}) < 0.9585$ on the standard normal cumulative distribution
function at $\sqrt{3}$. -/
theorem stdNormalCdf_sqrt_three_lt : stdNormalCdf (Real.sqrt 3) < 0.9585 := by
  have hx : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlt := stdNormalCdf_lt_of_odd_taylor 4 hx
  have hpoly : Real.gaussianTailTaylorPoly 9 (Real.sqrt 3) =
      (∑ k ∈ Finset.range 9,
        (-1 : ℝ) ^ k * (3 : ℝ) ^ k / ((2 ^ k * k.factorial * (2 * k + 1) : ℕ) : ℝ)) *
          Real.sqrt 3 := by
    rw [Real.gaussianTailTaylorPoly_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_two_mul_add_one_sqrt_three]; ring
  rw [show 2 * 4 + 1 = 9 by rfl, hpoly] at hlt
  refine hlt.trans ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  linarith [sqrt_three_lt_1732051]

/-- For every nominal confidence level $1 - \alpha \ge 0.917$ with $\alpha > 0$, the standard normal
critical value satisfies $\sqrt{3} < z_{1 - \alpha / 2}$. -/
theorem sqrt_three_lt_critVal {α : ℝ} (hα : 0 < α) (hconf : 0.917 ≤ 1 - α) :
    Real.sqrt 3 < critVal α := by
  rw [critVal_def, lt_stdNormalQuantile_iff ⟨by linarith, by linarith⟩]
  linarith [stdNormalCdf_sqrt_three_lt]

/-- Certified upper bound $\Phi(1.6448535) < 0.95$. -/
theorem stdNormalCdf_16448535_lt : stdNormalCdf 1.6448535 < 0.95 := by
  refine (stdNormalCdf_lt_of_odd_taylor 6 (by norm_num : (0 : ℝ) < 1.6448535)).trans ?_
  simp only [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.factorial]
  norm_num

/-- Certified lower bound $0.95 < \Phi(1.644854)$. -/
theorem stdNormalCdf_1644854_gt : 0.95 < stdNormalCdf 1.644854 := by
  have hpoly : 0 ≤ Real.gaussianTailTaylorPoly (2 * 6) 1.644854 := by
    simp only [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial]
    norm_num
  refine lt_of_lt_of_le ?_ (stdNormalCdf_gt_of_even_taylor 6 (by norm_num) hpoly).le
  simp only [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.factorial]
  norm_num

/-- At confidence level $90\%$ ($\alpha = 0.1$), the critical value $z_{0.95}$ satisfies
$1.6448535 < z_{0.95}$. -/
theorem critVal_one_tenth_gt : 1.6448535 < critVal 0.1 := by
  rw [critVal_def, lt_stdNormalQuantile_iff ⟨by norm_num, by norm_num⟩]
  linarith [stdNormalCdf_16448535_lt]

/-- At confidence level $90\%$ ($\alpha = 0.1$), the critical value $z_{0.95}$ satisfies
$z_{0.95} < 1.644854$. -/
theorem critVal_one_tenth_lt : critVal 0.1 < 1.644854 := by
  rw [critVal_def, stdNormalQuantile_lt_iff ⟨by norm_num, by norm_num⟩]
  linarith [stdNormalCdf_1644854_gt]

/-! #### Log-Ratio Taylor Enclosures and Three-Interval Coverage Lower Bound -/

private def logRatioTaylorPoly (n : ℕ) (x : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.range n, x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)

private lemma logRatioTaylorPoly_zero_right (n : ℕ) : logRatioTaylorPoly n 0 = 0 := by
  simp [logRatioTaylorPoly]

private lemma hasDerivAt_logRatioTaylorPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (logRatioTaylorPoly n) (2 * ∑ k ∈ Finset.range n, x ^ (2 * k)) x := by
  induction n with
  | zero =>
    have h0 : logRatioTaylorPoly 0 = fun _ : ℝ ↦ (0 : ℝ) := by ext u; simp [logRatioTaylorPoly]
    rw [h0]; simpa using hasDerivAt_const x (0 : ℝ)
  | succ k ih =>
    have hfun : logRatioTaylorPoly (k + 1) = fun u ↦ logRatioTaylorPoly k u +
        2 * (u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) := by
      ext u; simp [logRatioTaylorPoly, Finset.sum_range_succ, mul_add]
    have hterm : HasDerivAt (fun u : ℝ ↦ 2 * (u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)))
        (2 * x ^ (2 * k)) x := by
      have h2k1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine (((hasDerivAt_pow (2 * k + 1) x).div_const
        ((2 * k + 1 : ℕ) : ℝ)).const_mul 2).congr_deriv ?_
      rw [Nat.add_sub_cancel, mul_div_cancel_left₀ _ h2k1]
    rw [hfun, Finset.sum_range_succ, mul_add]
    exact ih.add hterm

private lemma one_sub_sq_mul_geom_sum (n : ℕ) (x : ℝ) :
    (1 - x ^ 2) * (∑ k ∈ Finset.range n, x ^ (2 * k)) = 1 - x ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma hasDerivAt_log_one_add_sub_log_one_sub {x : ℝ} (hx1 : 1 + x ≠ 0)
    (hx2 : 1 - x ≠ 0) :
    HasDerivAt (fun u ↦ Real.log (1 + u) - Real.log (1 - u)) (2 / (1 - x ^ 2)) x := by
  have hd1 : HasDerivAt (fun u ↦ Real.log (1 + u)) (1 / (1 + x)) x := by
    simpa [one_div] using ((hasDerivAt_id x).const_add 1).log hx1
  have hd2 : HasDerivAt (fun u ↦ Real.log (1 - u)) (-1 / (1 - x)) x :=
    (((hasDerivAt_id x).const_sub 1).congr_deriv (by ring)).log hx2
  refine (hd1.sub hd2).congr_deriv ?_
  rw [div_sub_div _ _ hx1 hx2]; congr 1 <;> ring

private lemma logRatioTaylorPoly_lt_log_sub_log (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    logRatioTaylorPoly n x < Real.log (1 + x) - Real.log (1 - x) := by
  let f : ℝ → ℝ := fun u ↦ Real.log (1 + u) - Real.log (1 - u) - logRatioTaylorPoly n u
  have hcont : ContinuousOn f (Set.Icc 0 x) := by
    refine ((ContinuousOn.log (by fun_prop) ?_).sub (ContinuousOn.log (by fun_prop) ?_)).sub
      (by unfold logRatioTaylorPoly; fun_prop)
    · intro u hu; linarith [hu.1]
    · intro u hu; linarith [hu.2]
  have hmono : StrictMonoOn f (Set.Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) hcont fun u hu ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at hu
    have hu1 : 0 < 1 + u := by linarith [hu.1]
    have hu2 : 0 < 1 - u := by linarith [hu.2]
    have hu3 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hd : HasDerivAt f (2 * u ^ (2 * n) / (1 - u ^ 2)) u := by
      refine ((hasDerivAt_log_one_add_sub_log_one_sub hu1.ne' hu2.ne').sub
        (hasDerivAt_logRatioTaylorPoly n u)).congr_deriv ?_
      rw [sub_eq_iff_eq_add, div_eq_iff hu3.ne', add_mul, div_mul_cancel₀ _ hu3.ne']
      linear_combination -2 * one_sub_sq_mul_geom_sum n u
    rw [hd.deriv]
    have hu_pos : 0 < u := hu.1
    positivity
  have hf0 : f 0 = 0 := by simp [f, logRatioTaylorPoly_zero_right]
  exact sub_pos.mp (hf0 ▸ hmono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0)

private lemma log_sub_log_lt_logRatioTaylorPoly_add (n : ℕ) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) :
    Real.log (1 + x) - Real.log (1 - x) <
      logRatioTaylorPoly n x +
        2 * x ^ (2 * n + 1) / (((2 * n + 1 : ℕ) : ℝ) * (1 - x ^ 2)) := by
  have hx_sq : 0 < 1 - x ^ 2 := by nlinarith
  let g : ℝ → ℝ := fun u ↦
    logRatioTaylorPoly n u +
      2 * u ^ (2 * n + 1) / (((2 * n + 1 : ℕ) : ℝ) * (1 - x ^ 2)) -
      (Real.log (1 + u) - Real.log (1 - u))
  have hcont : ContinuousOn g (Set.Icc 0 x) := by
    refine ((by unfold logRatioTaylorPoly; fun_prop : ContinuousOn (logRatioTaylorPoly n) _).add
      (by fun_prop)).sub
      ((ContinuousOn.log (by fun_prop) ?_).sub (ContinuousOn.log (by fun_prop) ?_))
    · intro u hu; linarith [hu.1]
    · intro u hu; linarith [hu.2]
  have hmono : StrictMonoOn g (Set.Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) hcont fun u hu ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at hu
    have hu_pos : 0 < u := hu.1
    have hu1 : 0 < 1 + u := by linarith [hu.1]
    have hu2 : 0 < 1 - u := by linarith [hu.2]
    have hu3 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hrem : HasDerivAt
        (fun v : ℝ ↦ 2 * v ^ (2 * n + 1) / (((2 * n + 1 : ℕ) : ℝ) * (1 - x ^ 2)))
        (2 * u ^ (2 * n) / (1 - x ^ 2)) u := by
      have h2n1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine (((hasDerivAt_pow (2 * n + 1) u).const_mul 2).div_const
        (((2 * n + 1 : ℕ) : ℝ) * (1 - x ^ 2))).congr_deriv ?_
      rw [show 2 * (((2 * n + 1 : ℕ) : ℝ) * u ^ (2 * n + 1 - 1)) =
        ((2 * n + 1 : ℕ) : ℝ) * (2 * u ^ (2 * n)) by rw [Nat.add_sub_cancel]; ring,
        mul_div_mul_left _ _ h2n1]
    have hd : HasDerivAt g (2 * u ^ (2 * n) / (1 - x ^ 2) - 2 * u ^ (2 * n) / (1 - u ^ 2)) u := by
      refine (((hasDerivAt_logRatioTaylorPoly n u).add hrem).sub
        (hasDerivAt_log_one_add_sub_log_one_sub hu1.ne' hu2.ne')).congr_deriv ?_
      have hgeom : 2 / (1 - u ^ 2) - 2 * ∑ k ∈ Finset.range n, u ^ (2 * k) =
          2 * u ^ (2 * n) / (1 - u ^ 2) := by
        rw [sub_eq_iff_eq_add, div_eq_iff hu3.ne', add_mul, div_mul_cancel₀ _ hu3.ne']
        linear_combination -2 * one_sub_sq_mul_geom_sum n u
      linarith
    rw [hd.deriv, sub_pos]
    exact div_lt_div_of_pos_left (by positivity) hx_sq (by nlinarith [hu.1, hu.2])
  have hg0 : g 0 = 0 := by simp [g, logRatioTaylorPoly_zero_right]
  exact sub_pos.mp (hg0 ▸ hmono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0)

private lemma cpLogAux_lt_of_taylor (n : ℕ) {z s : ℝ} (hz : 0 < z) (hs : 0 < s)
    (hzs : z * s < 1) :
    cpLogAux z s <
      logRatioTaylorPoly n (z * s) +
        2 * (z * s) ^ (2 * n + 1) / (((2 * n + 1 : ℕ) : ℝ) * (1 - (z * s) ^ 2)) -
        2 * z * s / (1 - s ^ 2) := by
  unfold cpLogAux
  linarith [log_sub_log_lt_logRatioTaylorPoly_add n (mul_pos hz hs) hzs]

private lemma cpLogAux_gt_of_taylor (n : ℕ) {z s : ℝ} (hz : 0 < z) (hs : 0 < s)
    (hzs : z * s < 1) :
    logRatioTaylorPoly n (z * s) - 2 * z * s / (1 - s ^ 2) < cpLogAux z s := by
  unfold cpLogAux
  linarith [logRatioTaylorPoly_lt_log_sub_log n (mul_pos hz hs) hzs]

private lemma cp_ge_on_middle_interval {z sL sR cL cR t : ℝ} (hz1 : 1 < z)
    (hsL_pos : 0 < sL) (hsLR : sL < sR) (hzsR : z * sR < 1)
    (hcL_pos : 0 < cL) (hcL_sq : sL ^ 2 + cL ^ 2 = 1)
    (hcR_pos : 0 < cR) (hcR_sq : sR ^ 2 + cR ^ 2 = 1)
    (ht : t ∈ Set.Icc (Real.arcsin sL) (Real.arcsin sR)) :
    stdNormalCdf ((z - sR) / cR) + stdNormalCdf ((z + sL) / cL) - 1 ≤ cp t z := by
  have hsR_lt1 : sR < 1 := by nlinarith
  have hsL_lt1 : sL < 1 := hsLR.trans hsR_lt1
  have harcsinL_pos : 0 < Real.arcsin sL := Real.arcsin_pos.mpr hsL_pos
  have harcsinR_lt : Real.arcsin sR < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hsR_lt1
  have ht_pos : 0 < t := lt_of_lt_of_le harcsinL_pos ht.1
  have ht_lt : t < Real.pi / 2 := lt_of_le_of_lt ht.2 harcsinR_lt
  set s := Real.sin t
  set c := Real.cos t
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht_pos], ht_lt⟩
  have hsL_le : sL ≤ s := by
    rw [← Real.sin_arcsin (by linarith) hsL_lt1.le]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos, harcsinL_pos], (ht.1.trans ht.2).trans harcsinR_lt.le⟩
      ⟨by linarith [Real.pi_pos, ht_pos], ht_lt.le⟩ ht.1
  have hs_le : s ≤ sR := by
    rw [← Real.sin_arcsin (by linarith) hsR_lt1.le]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos, ht_pos], ht_lt.le⟩
      ⟨by linarith [Real.pi_pos, ht_pos, ht.2], harcsinR_lt.le⟩ ht.2
  have hc_sq : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have hc_le : c ≤ cL :=
    nonneg_le_nonneg_of_sq_le_sq hcL_pos.le (by nlinarith [hsL_pos, hsL_le, hs_le, hc_sq, hcL_sq])
  have h1 : (z - sR) / cR ≤ (z - s) / c := by
    rw [div_le_div_iff₀ hcR_pos hc_pos]
    have hdiff : ((z - s) * cR) ^ 2 - ((z - sR) * c) ^ 2 =
        (sR - s) * ((1 - z * s) * (z - sR) + (1 - z * sR) * (z - s)) := by
      linear_combination ((z - s) ^ 2) * hcR_sq - ((z - sR) ^ 2) * hc_sq
    have hzs : z * s < 1 := by nlinarith
    have hnonneg : 0 ≤ ((z - s) * cR) ^ 2 - ((z - sR) * c) ^ 2 := by
      rw [hdiff]
      exact mul_nonneg (sub_nonneg.mpr hs_le)
        (add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (by linarith) (by linarith)))
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (by linarith) hcR_pos.le) (by linarith)
  have h2 : (-z - s) / c ≤ -((z + sL) / cL) := by
    rw [show (-z - s) / c = -((z + s) / c) by ring, neg_le_neg_iff,
      div_le_div_iff₀ hcL_pos hc_pos]
    nlinarith
  have hcdf1 := strictMono_stdNormalCdf.monotone h1
  have hcdf2 := strictMono_stdNormalCdf.monotone h2
  rw [stdNormalCdf_neg] at hcdf2
  rw [cp_eq_div]; linarith

private lemma cpLogAux_neg_on_Ioc {z sL : ℝ} (hz1 : 1 < z) (hz3 : z ^ 2 < 3)
    (hsL_pos : 0 < sL) (hzsL : z * sL < 1)
    (hturn : 3 - z ^ 2 ≤ (z ^ 2 + 1) * sL ^ 2) (hlogL : cpLogAux z sL < 0) :
    ∀ s ∈ Set.Ioc 0 sL, cpLogAux z s < 0 := by
  have hsL_lt1 : sL < 1 := by nlinarith
  set s0 := Real.sqrt ((3 - z ^ 2) / (z ^ 2 + 1))
  have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr (div_pos (by linarith) (by positivity))
  have hs0_sq : s0 ^ 2 = (3 - z ^ 2) / (z ^ 2 + 1) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
  have hs0_le : s0 ≤ sL := by
    refine nonneg_le_nonneg_of_sq_le_sq hsL_pos.le ?_
    rw [← sq, ← sq, hs0_sq, div_le_iff₀ (by positivity)]; linarith
  have hanti : StrictAntiOn (cpLogAux z) (Set.Icc 0 s0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 s0)
      (continuousOn_cpLogAux le_rfl (hs0_le.trans_lt hsL_lt1)
        (by nlinarith) (by linarith)) fun u hu ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at hu
    have hu_pos : 0 < u := hu.1
    have hu_lt1 : u < 1 := hu.2.trans (hs0_le.trans_lt hsL_lt1)
    have hzu : z * u < 1 := by nlinarith [hu.2, hs0_le]
    have hu1 : 0 < 1 + z * u := by nlinarith
    have hu2 : 0 < 1 - z * u := by linarith
    have hu3 : 0 < 1 - u ^ 2 := by nlinarith
    have hu4 : 0 < 1 - z ^ 2 * u ^ 2 := by
      rw [show 1 - z ^ 2 * u ^ 2 = (1 + z * u) * (1 - z * u) by ring]
      exact mul_pos hu1 hu2
    rw [(hasDerivAt_cpLogAux hu1.ne' hu2.ne' hu3.ne').deriv]
    have hu_sq : u ^ 2 < s0 ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hu_pos, abs_of_pos hs0_pos]; exact hu.2)
    have hfac2 : (z ^ 2 - 3) + (z ^ 2 + 1) * u ^ 2 < 0 := by
      have hmul : (z ^ 2 + 1) * u ^ 2 < 3 - z ^ 2 := by
        calc (z ^ 2 + 1) * u ^ 2 < (z ^ 2 + 1) * s0 ^ 2 :=
              mul_lt_mul_of_pos_left hu_sq (by positivity)
          _ = 3 - z ^ 2 := by rw [hs0_sq, mul_div_cancel₀ _ (by positivity)]
      linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hfac2) (by positivity)
  have hturn0 : 3 - z ^ 2 ≤ (z ^ 2 + 1) * s0 ^ 2 := by
    rw [hs0_sq, mul_div_cancel₀ _ (by positivity)]
  have hmono := strictMonoOn_cpLogAux_of_ge (by linarith) hs0_pos.le hsL_lt1 hzsL hturn0
  intro s hs
  rcases le_total s s0 with hss0 | hs0s
  · rw [← cpLogAux_zero z]
    exact hanti ⟨le_rfl, hs0_pos.le⟩ ⟨hs.1.le, hss0⟩ hs.1
  · exact (hmono.monotoneOn ⟨hs0s, hs.2⟩ ⟨hs0_le, le_rfl⟩ hs.2).trans_lt hlogL

private lemma cpLogAux_pos_of_ge {z sR s : ℝ} (hz1 : 1 < z) (hsR_pos : 0 < sR)
    (hsR_le : sR ≤ s) (hzs : z * s < 1)
    (hturnR : 3 - z ^ 2 ≤ (z ^ 2 + 1) * sR ^ 2) (hlogR : 0 < cpLogAux z sR) :
    0 < cpLogAux z s := by
  have hmono := strictMonoOn_cpLogAux_of_ge (by linarith) hsR_pos.le (by nlinarith) hzs hturnR
  exact hlogR.trans_le (hmono.monotoneOn ⟨le_rfl, hsR_le⟩ ⟨hsR_le, le_rfl⟩ hsR_le)

private lemma cp_ge_of_three_interval_enclosure {z sL sR cL cR t : ℝ}
    (hz1 : 1 < z) (hz3 : z ^ 2 < 3)
    (hsL_pos : 0 < sL) (hsLR : sL < sR) (hzsR : z * sR < 1)
    (hcL_pos : 0 < cL) (hcL_sq : sL ^ 2 + cL ^ 2 = 1)
    (hcR_pos : 0 < cR) (hcR_sq : sR ^ 2 + cR ^ 2 = 1)
    (hturn : 3 - z ^ 2 ≤ (z ^ 2 + 1) * sL ^ 2)
    (hlogL : cpLogAux z sL < 0) (hlogR : 0 < cpLogAux z sR)
    (ht : |t| < Real.pi / 2) :
    stdNormalCdf ((z - sR) / cR) + stdNormalCdf ((z + sL) / cL) - 1 ≤ cp t z := by
  have hsR_lt1 : sR < 1 := by nlinarith
  have hsL_lt1 : sL < 1 := hsLR.trans hsR_lt1
  have hzsL : z * sL < 1 := by nlinarith
  have harcsinL_pos : 0 < Real.arcsin sL := Real.arcsin_pos.mpr hsL_pos
  have harcsinR_pos : 0 < Real.arcsin sR := Real.arcsin_pos.mpr (hsL_pos.trans hsLR)
  have harcsinLR : Real.arcsin sL < Real.arcsin sR :=
    Real.arcsin_lt_arcsin (by linarith) hsLR hsR_lt1.le
  have harcsinR_lt : Real.arcsin sR < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hsR_lt1
  have harcsinL_lt : Real.arcsin sL < Real.pi / 2 := harcsinLR.trans harcsinR_lt
  have hanti_left : StrictAntiOn (fun u ↦ cp u z) (Set.Icc 0 (Real.arcsin sL)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.arcsin sL))
      ((continuousOn_cp_t z).mono (Set.Icc_subset_Ico_right harcsinL_lt)) fun u hu ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at hu
    have hu_Ioo : u ∈ Set.Ioo 0 (Real.pi / 2) := ⟨hu.1, hu.2.trans harcsinL_lt⟩
    have hsin_pos : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi hu_Ioo.1 (by linarith [Real.pi_pos, hu_Ioo.2])
    have hsin_lt : Real.sin u < sL := by
      have h1 := Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos, hu.1], hu_Ioo.2.le⟩
        ⟨by linarith [Real.pi_pos, harcsinL_pos], harcsinL_lt.le⟩ hu.2
      rwa [Real.sin_arcsin (by linarith) hsL_lt1.le] at h1
    rw [deriv_cp_t_neg_iff_cpLogAux_neg (by linarith) hu_Ioo (by nlinarith)]
    exact cpLogAux_neg_on_Ioc hz1 hz3 hsL_pos hzsL hturn hlogL (Real.sin u) ⟨hsin_pos, hsin_lt.le⟩
  have hmono_right : StrictMonoOn (fun u ↦ cp u z) (Set.Ico (Real.arcsin sR) (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico (Real.arcsin sR) (Real.pi / 2))
      ((continuousOn_cp_t z).mono (Set.Ico_subset_Ico_left harcsinR_pos.le)) fun u hu ↦ ?_
    rw [interior_Ico, Set.mem_Ioo] at hu
    have hu_Ioo : u ∈ Set.Ioo 0 (Real.pi / 2) := ⟨harcsinR_pos.trans hu.1, hu.2⟩
    have hsin_gt : sR < Real.sin u := by
      have h1 := Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos, harcsinR_pos], harcsinR_lt.le⟩
        ⟨by linarith [Real.pi_pos, hu_Ioo.1], hu.2.le⟩ hu.1
      rwa [Real.sin_arcsin (by linarith) hsR_lt1.le] at h1
    by_cases hzu : z * Real.sin u < 1
    · rw [deriv_cp_t_pos_iff_cpLogAux_pos (by linarith) hu_Ioo hzu]
      have hturnR : 3 - z ^ 2 ≤ (z ^ 2 + 1) * sR ^ 2 := by
        have : sL ^ 2 < sR ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_pos hsL_pos, abs_of_pos (hsL_pos.trans hsLR)]; exact hsLR)
        nlinarith
      exact cpLogAux_pos_of_ge hz1 (hsL_pos.trans hsLR) hsin_gt.le hzu hturnR hlogR
    · exact deriv_cp_t_pos_of_one_le_mul hu_Ioo (not_lt.mp hzu)
  have hmain : ∀ u ∈ Set.Ico 0 (Real.pi / 2),
      stdNormalCdf ((z - sR) / cR) + stdNormalCdf ((z + sL) / cL) - 1 ≤ cp u z := by
    intro u hu
    rcases le_total u (Real.arcsin sL) with huL | hLu
    · have hmid := cp_ge_on_middle_interval hz1 hsL_pos hsLR hzsR hcL_pos hcL_sq hcR_pos hcR_sq
        ⟨le_rfl, harcsinLR.le⟩
      exact hmid.trans (hanti_left.antitoneOn ⟨hu.1, huL⟩ ⟨harcsinL_pos.le, le_rfl⟩ huL)
    · rcases le_total u (Real.arcsin sR) with huR | hRu
      · exact cp_ge_on_middle_interval hz1 hsL_pos hsLR hzsR hcL_pos hcL_sq hcR_pos hcR_sq
          ⟨hLu, huR⟩
      · have hmid := cp_ge_on_middle_interval hz1 hsL_pos hsLR hzsR hcL_pos hcL_sq hcR_pos hcR_sq
          ⟨harcsinLR.le, le_rfl⟩
        exact hmid.trans (hmono_right.monotoneOn ⟨le_rfl, harcsinR_lt⟩ ⟨hRu, hu.2⟩ hRu)
  have habs := hmain |t| ⟨abs_nonneg t, ht⟩
  rcases abs_choice t with h | h
  · rwa [h] at habs
  · rwa [h, cp_neg] at habs

private lemma cp_1644853_gt {t : ℝ} (ht : |t| < Real.pi / 2) :
    0.89995 < cp t 1.644853 := by
  set z : ℝ := 1.644853
  set sL : ℝ := (2 * 100000 * 18125 : ℝ) / (100000 ^ 2 + 18125 ^ 2)
  set cL : ℝ := (100000 ^ 2 - 18125 ^ 2 : ℝ) / (100000 ^ 2 + 18125 ^ 2)
  set sR : ℝ := (2 * 100000 * 18126 : ℝ) / (100000 ^ 2 + 18126 ^ 2)
  set cR : ℝ := (100000 ^ 2 - 18126 ^ 2 : ℝ) / (100000 ^ 2 + 18126 ^ 2)
  have hlogL : cpLogAux z sL < 0 := by
    refine (cpLogAux_lt_of_taylor 11 (by norm_num) (by norm_num) (by norm_num)).trans ?_
    simp only [logRatioTaylorPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hlogR : 0 < cpLogAux z sR := by
    refine lt_of_lt_of_le ?_
      (cpLogAux_gt_of_taylor 11 (by norm_num) (by norm_num) (by norm_num)).le
    simp only [logRatioTaylorPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hge := cp_ge_of_three_interval_enclosure (z := z) (sL := sL) (sR := sR) (cL := cL) (cR := cR)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlogL hlogR ht
  have hpoly1 : 0 ≤ Real.gaussianTailTaylorPoly (2 * 5) ((z - sR) / cR) := by
    simp only [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial]; norm_num
  have hpoly2 : 0 ≤ Real.gaussianTailTaylorPoly (2 * 7) ((z + sL) / cL) := by
    simp only [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial]; norm_num
  have hcdf1 := stdNormalCdf_gt_of_even_taylor 5 (by norm_num : (0 : ℝ) < (z - sR) / cR) hpoly1
  have hcdf2 := stdNormalCdf_gt_of_even_taylor 7 (by norm_num : (0 : ℝ) < (z + sL) / cL) hpoly2
  have hsum : 0.89995 <
      (1 / 2 + 0.3989422804 * Real.gaussianTailTaylorPoly (2 * 5) ((z - sR) / cR)) +
        (1 / 2 + 0.3989422804 * Real.gaussianTailTaylorPoly (2 * 7) ((z + sL) / cL)) - 1 := by
    simp only [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial]; norm_num
  linarith

/-- At the $90\%$ nominal confidence level ($\alpha = 0.1$), the equal-MSE coverage probability
$\mathrm{CP}(t, z_{0.95})$ exceeds $0.89995$ (which rounds to $0.9000$) for all
$t \in (-\pi / 2, \pi / 2)$. -/
theorem cp_critVal_one_tenth_gt {t : ℝ} (ht : |t| < Real.pi / 2) :
    0.89995 < cp t (critVal 0.1) := by
  have hcos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp ht).1, (abs_lt.mp ht).2⟩
  have hz : 1.644853 < critVal 0.1 := by linarith [critVal_one_tenth_gt]
  exact (cp_1644853_gt ht).trans (strictMono_cp_z hcos hz)

private lemma cp_16450837_gt {t : ℝ} (ht : |t| < Real.pi / 2) :
    0.9 < cp t 1.6450837 := by
  set z : ℝ := 1.6450837
  set sL : ℝ := (2 * 200000 * 36200 : ℝ) / (200000 ^ 2 + 36200 ^ 2)
  set cL : ℝ := (200000 ^ 2 - 36200 ^ 2 : ℝ) / (200000 ^ 2 + 36200 ^ 2)
  set sR : ℝ := (2 * 200000 * 36201 : ℝ) / (200000 ^ 2 + 36201 ^ 2)
  set cR : ℝ := (200000 ^ 2 - 36201 ^ 2 : ℝ) / (200000 ^ 2 + 36201 ^ 2)
  have hlogL : cpLogAux z sL < 0 := by
    refine (cpLogAux_lt_of_taylor 12 (by norm_num) (by norm_num) (by norm_num)).trans ?_
    simp only [logRatioTaylorPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hlogR : 0 < cpLogAux z sR := by
    refine lt_of_lt_of_le ?_
      (cpLogAux_gt_of_taylor 12 (by norm_num) (by norm_num) (by norm_num)).le
    simp only [logRatioTaylorPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hge := cp_ge_of_three_interval_enclosure (z := z) (sL := sL) (sR := sR) (cL := cL) (cR := cR)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlogL hlogR ht
  have hpoly1 : 0 ≤ Real.gaussianTailTaylorPoly (2 * 6) ((z - sR) / cR) := by
    simp only [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial]; norm_num
  have hpoly2 : 0 ≤ Real.gaussianTailTaylorPoly (2 * 8) ((z + sL) / cL) := by
    simp only [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial]; norm_num
  have hcdf1 := stdNormalCdf_gt_of_even_taylor 6 (by norm_num : (0 : ℝ) < (z - sR) / cR) hpoly1
  have hcdf2 := stdNormalCdf_gt_of_even_taylor 8 (by norm_num : (0 : ℝ) < (z + sL) / cL) hpoly2
  have hsum : 0.9 <
      (1 / 2 + 0.3989422804 * Real.gaussianTailTaylorPoly (2 * 6) ((z - sR) / cR)) +
        (1 / 2 + 0.3989422804 * Real.gaussianTailTaylorPoly (2 * 8) ((z + sL) / cL)) - 1 := by
    simp only [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial]; norm_num
  linarith

/-- At the $90\%$ nominal confidence level ($\alpha = 0.1$), scaling the critical value $z_{0.95}$
by $1.00014$ ($0.014\%$ expansion) yields coverage probability strictly exceeding $0.9$ across all
$t \in (-\pi / 2, \pi / 2)$. -/
theorem cp_scaled_critVal_one_tenth_gt {t : ℝ} (ht : |t| < Real.pi / 2) :
    0.9 < cp t (1.00014 * critVal 0.1) := by
  have hcos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp ht).1, (abs_lt.mp ht).2⟩
  have hz : 1.6450837 < 1.00014 * critVal 0.1 := by linarith [critVal_one_tenth_gt]
  exact (cp_16450837_gt ht).trans (strictMono_cp_z hcos hz)

/-! ### Part 3: Section 3 Main Results — Equal-MSE Coverage Probability Comparison -/

/-- For every nominal confidence level $1 - \alpha \ge 0.917$ ($\alpha > 0$) and every nonzero
equal-MSE angle $t \in (-\pi / 2, \pi / 2)$ ($t \ne 0$),
$1 - \alpha < \mathrm{CP}(t, z_{1 - \alpha / 2})$. -/
theorem cp_gt_of_equalMse_ge_917 {t α : ℝ} (hα : 0 < α) (hconf : 0.917 ≤ 1 - α)
    (ht0 : t ≠ 0) (ht : |t| < Real.pi / 2) :
    1 - α < cp t (critVal α) := by
  have hα_mem : α ∈ Set.Ioo 0 1 := ⟨hα, by linarith⟩
  rw [← cp_zero_critVal hα_mem]
  exact cp_gt_cp_zero_of_sqrt_three_le (sqrt_three_lt_critVal hα hconf).le ht0 ht

/-- Analytic equal-MSE overcoverage: when $b_2^2 + s_2^2 = s_1^2$ with $s_1 > 0$, $s_2 > 0$, and
$b_2 \ne 0$, the coverage probability of $\mathrm{CI}_2$ strictly exceeds $1 - \alpha$ whenever
$1 - \alpha \ge 0.917$. -/
theorem coverageProbFormula_gt_of_equalMse {s₁ b₂ s₂ α : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hmse : b₂ ^ 2 + s₂ ^ 2 = s₁ ^ 2) (hb₂ : b₂ ≠ 0)
    (hα : 0 < α) (hconf : 0.917 ≤ 1 - α) :
    1 - α < coverageProbFormula s₁ b₂ s₂ (critVal α) := by
  rw [coverageProbFormula_eq_cp_arccos hs₁ hs₂ hmse]
  have hs₂_lt : s₂ < s₁ := by
    have hsq : s₂ * s₂ < s₁ * s₁ := by nlinarith [sq_pos_of_ne_zero hb₂]
    exact lt_of_not_ge fun hge ↦ not_le_of_gt hsq (mul_self_le_mul_self hs₁.le hge)
  have hrat_pos : 0 < s₂ / s₁ := div_pos hs₂ hs₁
  have hrat_lt : s₂ / s₁ < 1 := (div_lt_one hs₁).mpr hs₂_lt
  have harccos_pos : 0 < Real.arccos (s₂ / s₁) := Real.arccos_pos.mpr hrat_lt
  have harccos_lt : Real.arccos (s₂ / s₁) < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hrat_pos
  exact cp_gt_of_equalMse_ge_917 hα hconf harccos_pos.ne'
    (by rwa [abs_of_pos harccos_pos])

/-- Under equal MSE ($b_2^2 + s_2^2 = s_1^2$ with $s_1 > 0$, $s_2 \ge 0$) and nonzero bias
$b_2 \ne 0$, the proposed confidence interval $\mathrm{CI}_2 = \hat\theta_2 \pm z_{1 - \alpha / 2}
s_1$ has coverage probability strictly exceeding the nominal level $1 - \alpha$ for all
$1 - \alpha \ge 0.917$. -/
theorem measureReal_mem_ci2_gt_of_equalMse {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {θHat₂ : Ω → ℝ} {θ s₁ b₂ s₂ α : ℝ}
    (h₂ : ProbabilityTheory.HasLaw θHat₂ (gaussianLaw (θ + b₂) s₂) P)
    (hs₁ : 0 < s₁) (hs₂ : 0 ≤ s₂) (hmse : b₂ ^ 2 + s₂ ^ 2 = s₁ ^ 2) (hb₂ : b₂ ≠ 0)
    (hα : 0 < α) (hconf : 0.917 ≤ 1 - α) :
    1 - α < P.real {ω | θ ∈ ci2 (θHat₂ ω) s₁ α} := by
  rcases eq_or_lt_of_le hs₂ with rfl | hs₂_pos
  · have habs : |b₂| = s₁ :=
      (sq_eq_sq₀ (abs_nonneg b₂) hs₁.le).mp (by rw [sq_abs]; linarith)
    rw [measureReal_mem_ci2_of_hasLaw_gaussianLaw_zero_se h₂ hs₁ habs]
    have h1 : 1 ≤ critVal α :=
      ((by linarith [sqrt_three_gt_1732050] : (1 : ℝ) < Real.sqrt 3).trans
        (sqrt_three_lt_critVal hα hconf)).le
    simp only [h1, ↓reduceIte]; linarith
  · have hα_mem : α ∈ Set.Ioo 0 1 := ⟨hα, by linarith⟩
    simp_rw [ci2_def]
    rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw h₂ hs₁.le hs₂_pos (critVal_pos hα_mem).le]
    exact coverageProbFormula_gt_of_equalMse hs₁ hs₂_pos hmse hb₂ hα hconf

/-- Under equal MSE ($b_2^2 + s_2^2 = s_1^2$ with $s_1 > 0$, $s_2 \ge 0$) at nominal confidence
level $1 - \alpha = 0.9$ ($\alpha = 0.1$), $\mathrm{CI}_2$ has coverage probability strictly
greater than $0.89995$ (which rounds to $90.00\%$) for every bias $b_2$. -/
theorem measureReal_mem_ci2_ge_of_equalMse_one_tenth {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {θHat₂ : Ω → ℝ} {θ s₁ b₂ s₂ : ℝ}
    (h₂ : ProbabilityTheory.HasLaw θHat₂ (gaussianLaw (θ + b₂) s₂) P)
    (hs₁ : 0 < s₁) (hs₂ : 0 ≤ s₂) (hmse : b₂ ^ 2 + s₂ ^ 2 = s₁ ^ 2) :
    0.89995 < P.real {ω | θ ∈ ci2 (θHat₂ ω) s₁ 0.1} := by
  rcases eq_or_lt_of_le hs₂ with rfl | hs₂_pos
  · have habs : |b₂| = s₁ :=
      (sq_eq_sq₀ (abs_nonneg b₂) hs₁.le).mp (by rw [sq_abs]; linarith)
    rw [measureReal_mem_ci2_of_hasLaw_gaussianLaw_zero_se h₂ hs₁ habs]
    have h1 : 1 ≤ critVal 0.1 := by linarith [critVal_one_tenth_gt]
    simp only [h1, ↓reduceIte]; norm_num
  · have hα_mem : (0.1 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    simp_rw [ci2_def]
    rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw h₂ hs₁.le hs₂_pos (critVal_pos hα_mem).le,
      coverageProbFormula_eq_cp_arccos hs₁ hs₂_pos hmse]
    have hrat_pos : 0 < s₂ / s₁ := div_pos hs₂_pos hs₁
    have harccos_nonneg : 0 ≤ Real.arccos (s₂ / s₁) := Real.arccos_nonneg (s₂ / s₁)
    have harccos_lt : Real.arccos (s₂ / s₁) < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hrat_pos
    exact cp_critVal_one_tenth_gt (by rwa [abs_of_nonneg harccos_nonneg])

/-- Complete equal-MSE coverage comparison between $\mathrm{CI}_1$ and $\mathrm{CI}_2$:
(1) $\mathrm{CI}_1$ has exact coverage probability $1 - \alpha$;
(2) for $1 - \alpha \ge 0.917$ and $b_2 \ne 0$, $\mathrm{CI}_2$ has coverage probability strictly
above $1 - \alpha$;
(3) for $1 - \alpha = 0.9$ ($\alpha = 0.1$) and any $b_2$, $\mathrm{CI}_2$ has coverage probability
above $0.89995$ ($90.00\%$ rounded), increasing to $1$ ($100\%$) as $t \to (\pi / 2)^-$. -/
theorem equalMse_coverage_comparison {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {θHat₁ θHat₂ : Ω → ℝ} {θ s₁ b₂ s₂ α : ℝ}
    (h₁ : ProbabilityTheory.HasLaw θHat₁ (gaussianLaw θ s₁) P)
    (h₂ : ProbabilityTheory.HasLaw θHat₂ (gaussianLaw (θ + b₂) s₂) P)
    (hs₁ : 0 < s₁) (hs₂ : 0 ≤ s₂) (hmse : b₂ ^ 2 + s₂ ^ 2 = s₁ ^ 2)
    (hα : α ∈ Set.Ioo 0 1) :
    P.real {ω | θ ∈ ci1 (θHat₁ ω) s₁ α} = 1 - α ∧
      (0.917 ≤ 1 - α → b₂ ≠ 0 → 1 - α < P.real {ω | θ ∈ ci2 (θHat₂ ω) s₁ α}) ∧
      (0.89995 < P.real {ω | θ ∈ ci2 (θHat₂ ω) s₁ 0.1} ∧
        Tendsto (fun t ↦ cp t (critVal 0.1)) (𝓝[<] (Real.pi / 2)) (𝓝 1)) :=
  ⟨measureReal_mem_ci1_of_hasLaw_gaussianLaw h₁ hs₁ hα,
    fun hconf hb₂ ↦ measureReal_mem_ci2_gt_of_equalMse h₂ hs₁ hs₂ hmse hb₂ hα.1 hconf,
    ⟨measureReal_mem_ci2_ge_of_equalMse_one_tenth h₂ hs₁ hs₂ hmse,
      tendsto_cp_nhdsLT_pi_div_two_of_one_lt (by linarith [critVal_one_tenth_gt])⟩⟩

/-! ### Part 4: Section 4 Main Result — Lower-MSE Coverage Probability Comparison -/

/-- Under weakly lower MSE ($b_2^2 + s_2^2 \le s_1^2$) with strictly smaller standard error
$0 \le s_2 < s_1$ and nominal confidence level $1 - \alpha \ge 0.917$, $\mathrm{CI}_2$ has coverage
probability strictly greater than $1 - \alpha$. -/
theorem measureReal_mem_ci2_gt_of_lowerMse_of_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {θHat₂ : Ω → ℝ} {θ s₁ b₂ s₂ α : ℝ}
    (h₂ : ProbabilityTheory.HasLaw θHat₂ (gaussianLaw (θ + b₂) s₂) P)
    (hs₂ : 0 ≤ s₂) (hlt : s₂ < s₁) (hmse : b₂ ^ 2 + s₂ ^ 2 ≤ s₁ ^ 2)
    (hα : 0 < α) (hconf : 0.917 ≤ 1 - α) :
    1 - α < P.real {ω | θ ∈ ci2 (θHat₂ ω) s₁ α} := by
  have hs₁ : 0 < s₁ := hs₂.trans_lt hlt
  set bB := Real.sqrt (s₁ ^ 2 - s₂ ^ 2)
  have hsub_pos : 0 < s₁ ^ 2 - s₂ ^ 2 := by
    have : s₂ * s₂ < s₁ * s₁ := mul_self_lt_mul_self hs₂ hlt
    linarith
  have hbB_pos : 0 < bB := Real.sqrt_pos.mpr hsub_pos
  have hbB_mse : bB ^ 2 + s₂ ^ 2 = s₁ ^ 2 := by
    dsimp [bB]; rw [Real.sq_sqrt hsub_pos.le]; ring
  have habs_le : |b₂| ≤ |bB| := by
    rw [abs_of_pos hbB_pos]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  rcases eq_or_lt_of_le hs₂ with rfl | hs₂_pos
  · simp_rw [ci2_def]
    rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw_zero_se h₂]
    have h1 : 1 < critVal α :=
      (by linarith [sqrt_three_gt_1732050] : (1 : ℝ) < Real.sqrt 3).trans
        (sqrt_three_lt_critVal hα hconf)
    have hb₂_le : |b₂| ≤ critVal α * s₁ := by
      have : |b₂| ≤ s₁ := by
        simpa [bB, Real.sqrt_sq hs₁.le, abs_of_pos hs₁] using habs_le
      nlinarith
    simp only [hb₂_le, ↓reduceIte]; linarith
  · have hα_mem : α ∈ Set.Ioo 0 1 := ⟨hα, by linarith⟩
    simp_rw [ci2_def]
    rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw h₂ hs₁.le hs₂_pos (critVal_pos hα_mem).le]
    exact (coverageProbFormula_gt_of_equalMse hs₁ hs₂_pos hbB_mse hbB_pos.ne' hα hconf).trans_le
      (coverageProbFormula_le_of_abs_le hs₁.le hs₂_pos (critVal_pos hα_mem).le habs_le)

/-- Under weakly lower MSE ($b_2^2 + s_2^2 \le s_1^2$ with $s_1 > 0$, $s_2 \ge 0$) and nonzero bias
$b_2 \ne 0$, $\mathrm{CI}_2$ has coverage probability strictly greater than $1 - \alpha$ for all
$1 - \alpha \ge 0.917$. -/
theorem measureReal_mem_ci2_gt_of_lowerMse_of_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {θHat₂ : Ω → ℝ} {θ s₁ b₂ s₂ α : ℝ}
    (h₂ : ProbabilityTheory.HasLaw θHat₂ (gaussianLaw (θ + b₂) s₂) P)
    (hs₁ : 0 < s₁) (hs₂ : 0 ≤ s₂) (hmse : b₂ ^ 2 + s₂ ^ 2 ≤ s₁ ^ 2) (hb₂ : b₂ ≠ 0)
    (hα : 0 < α) (hconf : 0.917 ≤ 1 - α) :
    1 - α < P.real {ω | θ ∈ ci2 (θHat₂ ω) s₁ α} := by
  have hlt : s₂ < s₁ := by
    have hsq : s₂ * s₂ < s₁ * s₁ := by nlinarith [sq_pos_of_ne_zero hb₂]
    exact lt_of_not_ge fun hge ↦ not_le_of_gt hsq (mul_self_le_mul_self hs₁.le hge)
  exact measureReal_mem_ci2_gt_of_lowerMse_of_lt h₂ hs₂ hlt hmse hα hconf

/-- Under weakly lower MSE ($b_2^2 + s_2^2 \le s_1^2$ with $s_1 > 0$, $s_2 \ge 0$) and nominal
confidence level $1 - \alpha \ge 0.917$, $\mathrm{CI}_2$ has coverage probability at least
$1 - \alpha$ (including the unbiased equal-variance boundary $b_2 = 0, s_2 = s_1$). -/
theorem measureReal_mem_ci2_ge_of_lowerMse {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {θHat₂ : Ω → ℝ} {θ s₁ b₂ s₂ α : ℝ}
    (h₂ : ProbabilityTheory.HasLaw θHat₂ (gaussianLaw (θ + b₂) s₂) P)
    (hs₁ : 0 < s₁) (hs₂ : 0 ≤ s₂) (hmse : b₂ ^ 2 + s₂ ^ 2 ≤ s₁ ^ 2)
    (hα : 0 < α) (hconf : 0.917 ≤ 1 - α) :
    1 - α ≤ P.real {ω | θ ∈ ci2 (θHat₂ ω) s₁ α} := by
  have hs₂_le : s₂ ≤ s₁ :=
    nonneg_le_nonneg_of_sq_le_sq hs₁.le (by nlinarith [sq_nonneg b₂])
  rcases eq_or_lt_of_le hs₂_le with rfl | hlt
  · have hb₂ : b₂ = 0 := by nlinarith [sq_nonneg b₂]
    subst hb₂
    have h₂' : ProbabilityTheory.HasLaw θHat₂ (gaussianLaw θ s₂) P := by
      simpa [add_zero] using h₂
    simp_rw [ci2_def, ← ci1_def]
    exact (measureReal_mem_ci1_of_hasLaw_gaussianLaw h₂' hs₁ ⟨hα, by linarith⟩).ge
  · exact (measureReal_mem_ci2_gt_of_lowerMse_of_lt h₂ hs₂ hlt hmse hα hconf).le

/-- Under weakly lower MSE ($b_2^2 + s_2^2 \le s_1^2$ with $s_1 > 0$, $s_2 \ge 0$) at nominal
confidence level $1 - \alpha = 0.9$ ($\alpha = 0.1$), $\mathrm{CI}_2$ has coverage probability
strictly greater than $0.89995$ ($90.00\%$ rounded) for every bias $b_2$. -/
theorem measureReal_mem_ci2_ge_of_lowerMse_one_tenth {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {θHat₂ : Ω → ℝ} {θ s₁ b₂ s₂ : ℝ}
    (h₂ : ProbabilityTheory.HasLaw θHat₂ (gaussianLaw (θ + b₂) s₂) P)
    (hs₁ : 0 < s₁) (hs₂ : 0 ≤ s₂) (hmse : b₂ ^ 2 + s₂ ^ 2 ≤ s₁ ^ 2) :
    0.89995 < P.real {ω | θ ∈ ci2 (θHat₂ ω) s₁ 0.1} := by
  set bB := Real.sqrt (s₁ ^ 2 - s₂ ^ 2)
  have hsub_nonneg : 0 ≤ s₁ ^ 2 - s₂ ^ 2 := by nlinarith [sq_nonneg b₂]
  have hbB_mse : bB ^ 2 + s₂ ^ 2 = s₁ ^ 2 := by
    dsimp [bB]; rw [Real.sq_sqrt hsub_nonneg]; ring
  have habs_le : |b₂| ≤ |bB| := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  have hB : ProbabilityTheory.HasLaw (fun x : ℝ ↦ x) (gaussianLaw (θ + bB) s₂)
      (gaussianLaw (θ + bB) s₂) :=
    { aemeasurable := aemeasurable_id, map_eq := Measure.map_id }
  rcases eq_or_lt_of_le hs₂ with rfl | hs₂_pos
  · simp_rw [ci2_def]
    rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw_zero_se h₂]
    have hb₂_le : |b₂| ≤ critVal 0.1 * s₁ := by
      have : |b₂| ≤ s₁ := by
        simpa [bB, Real.sqrt_sq hs₁.le, abs_of_pos hs₁] using habs_le
      nlinarith [critVal_one_tenth_gt]
    simp only [hb₂_le, ↓reduceIte]; norm_num
  · have hα_mem : (0.1 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    have hgtB := measureReal_mem_ci2_ge_of_equalMse_one_tenth hB hs₁ hs₂_pos.le hbB_mse
    simp_rw [ci2_def] at hgtB ⊢
    rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw hB hs₁.le hs₂_pos
      (critVal_pos hα_mem).le] at hgtB
    rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw h₂ hs₁.le hs₂_pos
      (critVal_pos hα_mem).le]
    exact hgtB.trans_le (coverageProbFormula_le_of_abs_le hs₁.le hs₂_pos
      (critVal_pos hα_mem).le habs_le)

/-- Complete lower-MSE coverage comparison between $\mathrm{CI}_1$ and $\mathrm{CI}_2$:
(1) $\mathrm{CI}_1$ has exact coverage probability $1 - \alpha$;
(2) for $1 - \alpha \ge 0.917$ and $b_2 \ne 0$, $\mathrm{CI}_2$ has coverage probability strictly
above $1 - \alpha$;
(3) for $1 - \alpha = 0.9$ ($\alpha = 0.1$) and any $b_2$ satisfying $b_2^2 + s_2^2 \le s_1^2$,
$\mathrm{CI}_2$ has coverage probability strictly above $0.89995$ ($90.00\%$ rounded), converging
uniformly to $1$ ($100\%$) as $|b_2| \to s_1$. -/
theorem lowerMse_coverage_comparison {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {θHat₁ θHat₂ : Ω → ℝ} {θ s₁ b₂ s₂ α : ℝ}
    (h₁ : ProbabilityTheory.HasLaw θHat₁ (gaussianLaw θ s₁) P)
    (h₂ : ProbabilityTheory.HasLaw θHat₂ (gaussianLaw (θ + b₂) s₂) P)
    (hs₁ : 0 < s₁) (hs₂ : 0 ≤ s₂) (hmse : b₂ ^ 2 + s₂ ^ 2 ≤ s₁ ^ 2)
    (hα : α ∈ Set.Ioo 0 1) :
    P.real {ω | θ ∈ ci1 (θHat₁ ω) s₁ α} = 1 - α ∧
      (0.917 ≤ 1 - α → b₂ ≠ 0 → 1 - α < P.real {ω | θ ∈ ci2 (θHat₂ ω) s₁ α}) ∧
      (0.89995 < P.real {ω | θ ∈ ci2 (θHat₂ ω) s₁ 0.1} ∧
        ∀ ε > 0, ∃ δ > 0, ∀ b s : ℝ, 0 ≤ s → b ^ 2 + s ^ 2 ≤ s₁ ^ 2 → s₁ - δ < |b| →
          1 - ε < (gaussianLaw (θ + b) s).real {x | θ ∈ ci2 x s₁ 0.1}) := by
  refine ⟨measureReal_mem_ci1_of_hasLaw_gaussianLaw h₁ hs₁ hα,
    fun hconf hb₂ ↦ measureReal_mem_ci2_gt_of_lowerMse_of_ne_zero h₂ hs₁ hs₂ hmse hb₂ hα.1 hconf,
    measureReal_mem_ci2_ge_of_lowerMse_one_tenth h₂ hs₁ hs₂ hmse, fun ε hε ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp <|
    tendsto_stdNormalCdf_atTop.eventually (eventually_gt_nhds (by linarith : 1 - ε / 2 < 1))
  set M : ℝ := max M₀ 1; set z : ℝ := critVal 0.1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right M₀ 1)
  have hcdfM : 1 - ε / 2 < stdNormalCdf M := hM₀ M (le_max_left M₀ 1)
  have hz1 : 1 < z := by dsimp only [z]; linarith [critVal_one_tenth_gt]
  set δ : ℝ := ((z - 1) * s₁ / M) ^ 2 / (2 * s₁)
  have hδ_pos : 0 < δ := by
    have : 0 < (z - 1) * s₁ / M := div_pos (mul_pos (sub_pos.mpr hz1) hs₁) hM_pos
    positivity
  refine ⟨δ, hδ_pos, fun b s hs hmse' hb_gt ↦ ?_⟩
  have hLaw : ProbabilityTheory.HasLaw (fun x : ℝ ↦ x)
      (gaussianLaw (θ + b) s) (gaussianLaw (θ + b) s) :=
    { aemeasurable := aemeasurable_id, map_eq := Measure.map_id }
  have habs_le : |b| ≤ s₁ :=
    nonneg_le_nonneg_of_sq_le_sq hs₁.le (by rw [abs_mul_abs_self]; nlinarith [sq_nonneg s])
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp_rw [ci2_def]; rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw_zero_se hLaw]
    have hle : |b| ≤ critVal 0.1 * s₁ := by dsimp only [z] at hz1; nlinarith
    simp only [hle, ↓reduceIte]; linarith
  · have hα_mem : (0.1 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    simp_rw [ci2_def]
    rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw hLaw hs₁.le hs_pos
      (critVal_pos hα_mem).le]
    have hsq_lt : s ^ 2 < ((z - 1) * s₁ / M) ^ 2 := by
      have h1 : s₁ ^ 2 - b ^ 2 = (s₁ - |b|) * (s₁ + |b|) := by rw [← sq_abs b]; ring
      have h4 : (s₁ - |b|) * (s₁ + |b|) < δ * (2 * s₁) := by nlinarith [abs_nonneg b]
      have h5 : δ * (2 * s₁) = ((z - 1) * s₁ / M) ^ 2 :=
        div_mul_cancel₀ _ (by positivity)
      linarith
    have hpos : 0 < (z - 1) * s₁ / M := div_pos (mul_pos (sub_pos.mpr hz1) hs₁) hM_pos
    have hs_lt : s < (z - 1) * s₁ / M := lt_of_not_ge fun hge ↦
      not_le_of_gt hsq_lt (by simpa [sq] using mul_self_le_mul_self hpos.le hge)
    have hM_lt : M < (z - 1) * s₁ / s := by
      rw [lt_div_iff₀ hs_pos]; linarith [(lt_div_iff₀ hM_pos).mp hs_lt]
    have hcp_abs : coverageProbFormula s₁ b s z = coverageProbFormula s₁ |b| s z := by
      rcases abs_choice b with h | h <;> [rw [h]; rw [h, coverageProbFormula_neg_bias]]
    rw [hcp_abs, coverageProbFormula_def]
    have hu : M < (z * s₁ - |b|) / s :=
      hM_lt.trans_le (div_le_div_of_nonneg_right (by linarith) hs_pos.le)
    have hv : (-z * s₁ - |b|) / s < -M := by
      have hle : (-z * s₁ - |b|) / s ≤ -((z - 1) * s₁ / s) := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith [abs_nonneg b]) hs_pos.le
      linarith
    have hcdf1 := strictMono_stdNormalCdf hu
    have hcdf2 := strictMono_stdNormalCdf hv
    rw [stdNormalCdf_neg] at hcdf2; linarith

/-! ### Part 5: Section 5 Main Results — Bias-Bound Calibrated Interval $\mathrm{CI}_5$ -/

private lemma cos_arccos_div_pos {s₁ s₂ : ℝ} (hs₂ : 0 < s₂) (hle : s₂ ≤ s₁) :
    0 < Real.cos (Real.arccos (s₂ / s₁)) := by
  have hs₁ : 0 < s₁ := hs₂.trans_le hle
  have hrat_pos : 0 < s₂ / s₁ := div_pos hs₂ hs₁
  rwa [Real.cos_arccos (by linarith) ((div_le_one hs₁).mpr hle)]

/-- For $0 < s_2 \le s_1$ and $\alpha \in (0, 1)$, the bias-bound calibrated critical value
$\tilde{z}_{1 - \alpha / 2}(s_1, s_2)$ is strictly positive. -/
theorem tildeZ_pos {s₁ s₂ α : ℝ} (hs₂ : 0 < s₂) (hle : s₂ ≤ s₁) (hα : α ∈ Set.Ioo 0 1) :
    0 < tildeZ s₁ s₂ α := by
  rw [tildeZ_def]
  exact calibratedCritVal_pos (cos_arccos_div_pos hs₂ hle)
    ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- For $0 < s_2 \le s_1$ and $\alpha \in (0, 1)$, $\tilde{z}_{1 - \alpha / 2}(s_1, s_2)$ solves
$\mathrm{CP}(\arccos(s_2 / s_1), \tilde{z}_{1 - \alpha / 2}) = 1 - \alpha$. -/
@[simp, grind =]
theorem cp_arccos_tildeZ {s₁ s₂ α : ℝ} (hs₂ : 0 < s₂) (hle : s₂ ≤ s₁) (hα : α ∈ Set.Ioo 0 1) :
    cp (Real.arccos (s₂ / s₁)) (tildeZ s₁ s₂ α) = 1 - α := by
  rw [tildeZ_def]
  exact cp_calibratedCritVal (cos_arccos_div_pos hs₂ hle)
    ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- When $s_2 = s_1 > 0$, the calibrated critical value $\tilde{z}_{1 - \alpha / 2}(s_1, s_1)$
coincides with the standard normal critical value $z_{1 - \alpha / 2}$. -/
@[simp, grind =]
theorem tildeZ_self {s₁ α : ℝ} (hs₁ : 0 < s₁) (hα : α ∈ Set.Ioo 0 1) :
    tildeZ s₁ s₁ α = critVal α := by
  rw [tildeZ_def, div_self hs₁.ne', Real.arccos_one, calibratedCritVal_zero hα]

/-- Under equal MSE ($b_2^2 + s_2^2 = s_1^2$ with $s_1 > 0, s_2 > 0$), the analytic coverage
probability of $\mathrm{CI}_5$ equals the nominal confidence level $1 - \alpha$. -/
theorem coverageProbFormula_tildeZ_eq_of_equalMse {s₁ b₂ s₂ α : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hmse : b₂ ^ 2 + s₂ ^ 2 = s₁ ^ 2) (hα : α ∈ Set.Ioo 0 1) :
    coverageProbFormula s₁ b₂ s₂ (tildeZ s₁ s₂ α) = 1 - α := by
  have hle : s₂ ≤ s₁ :=
    nonneg_le_nonneg_of_sq_le_sq hs₁.le (by nlinarith [sq_nonneg b₂])
  rw [coverageProbFormula_eq_cp_arccos hs₁ hs₂ hmse, cp_arccos_tildeZ hs₂ hle hα]

/-- Under weakly lower MSE ($b_2^2 + s_2^2 \le s_1^2$ with $s_2 > 0$), the analytic coverage
probability of $\mathrm{CI}_5$ is at least $1 - \alpha$. -/
theorem coverageProbFormula_tildeZ_ge_of_lowerMse {s₁ b₂ s₂ α : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hmse : b₂ ^ 2 + s₂ ^ 2 ≤ s₁ ^ 2) (hα : α ∈ Set.Ioo 0 1) :
    1 - α ≤ coverageProbFormula s₁ b₂ s₂ (tildeZ s₁ s₂ α) := by
  have hle : s₂ ≤ s₁ :=
    nonneg_le_nonneg_of_sq_le_sq hs₁.le (by nlinarith [sq_nonneg b₂])
  set bB := Real.sqrt (s₁ ^ 2 - s₂ ^ 2)
  have hsub_nonneg : 0 ≤ s₁ ^ 2 - s₂ ^ 2 := by nlinarith [sq_nonneg b₂]
  have hbB_mse : bB ^ 2 + s₂ ^ 2 = s₁ ^ 2 := by
    dsimp [bB]; rw [Real.sq_sqrt hsub_nonneg]; ring
  have habs_le : |b₂| ≤ |bB| := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  rw [← coverageProbFormula_tildeZ_eq_of_equalMse hs₁ hs₂ hbB_mse hα]
  exact coverageProbFormula_le_of_abs_le hs₁.le hs₂ (tildeZ_pos hs₂ hle hα).le habs_le

/-- Under strictly lower MSE ($b_2^2 + s_2^2 < s_1^2$ with $s_1 > 0, s_2 > 0$), the analytic
coverage probability of $\mathrm{CI}_5$ strictly exceeds $1 - \alpha$. -/
theorem coverageProbFormula_tildeZ_gt_of_strictLowerMse {s₁ b₂ s₂ α : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hmse : b₂ ^ 2 + s₂ ^ 2 < s₁ ^ 2) (hα : α ∈ Set.Ioo 0 1) :
    1 - α < coverageProbFormula s₁ b₂ s₂ (tildeZ s₁ s₂ α) := by
  have hle : s₂ ≤ s₁ :=
    nonneg_le_nonneg_of_sq_le_sq hs₁.le (by nlinarith [sq_nonneg b₂])
  set bB := Real.sqrt (s₁ ^ 2 - s₂ ^ 2)
  have hsub_pos : 0 < s₁ ^ 2 - s₂ ^ 2 := by nlinarith [sq_nonneg b₂]
  have hbB_mse : bB ^ 2 + s₂ ^ 2 = s₁ ^ 2 := by
    dsimp [bB]; rw [Real.sq_sqrt hsub_pos.le]; ring
  have habs_lt : |b₂| < |bB| := by
    rw [abs_of_pos (Real.sqrt_pos.mpr hsub_pos), Real.lt_sqrt (abs_nonneg b₂), sq_abs]
    linarith
  rw [← coverageProbFormula_tildeZ_eq_of_equalMse hs₁ hs₂ hbB_mse hα]
  exact coverageProbFormula_lt_of_abs_lt hs₁ hs₂ (tildeZ_pos hs₂ hle hα) habs_lt

/-- Measure-theoretic equal-MSE boundary coverage for $\mathrm{CI}_5$: when
$\hat\theta_2 \sim \mathcal{N}(\theta + b_2, s_2^2)$ with $b_2^2 + s_2^2 = s_1^2$ ($s_1 > 0,
s_2 > 0$), $P(\theta \in \mathrm{CI}_5) = 1 - \alpha$. -/
theorem measureReal_mem_ci5_eq_of_equalMse {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {θHat₂ : Ω → ℝ} {θ s₁ b₂ s₂ α : ℝ}
    (h₂ : ProbabilityTheory.HasLaw θHat₂ (gaussianLaw (θ + b₂) s₂) P)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hmse : b₂ ^ 2 + s₂ ^ 2 = s₁ ^ 2) (hα : α ∈ Set.Ioo 0 1) :
    P.real {ω | θ ∈ ci5 (θHat₂ ω) s₁ s₂ α} = 1 - α := by
  have hle : s₂ ≤ s₁ :=
    nonneg_le_nonneg_of_sq_le_sq hs₁.le (by nlinarith [sq_nonneg b₂])
  simp_rw [ci5_def]
  rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw h₂ hs₁.le hs₂ (tildeZ_pos hs₂ hle hα).le]
  exact coverageProbFormula_tildeZ_eq_of_equalMse hs₁ hs₂ hmse hα

/-- Measure-theoretic lower-MSE coverage guarantee for $\mathrm{CI}_5$: when
$\hat\theta_2 \sim \mathcal{N}(\theta + b_2, s_2^2)$ with $b_2^2 + s_2^2 \le s_1^2$ ($s_1 > 0,
s_2 > 0$), $P(\theta \in \mathrm{CI}_5) \ge 1 - \alpha$. -/
theorem measureReal_mem_ci5_ge_of_lowerMse {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {θHat₂ : Ω → ℝ} {θ s₁ b₂ s₂ α : ℝ}
    (h₂ : ProbabilityTheory.HasLaw θHat₂ (gaussianLaw (θ + b₂) s₂) P)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hmse : b₂ ^ 2 + s₂ ^ 2 ≤ s₁ ^ 2) (hα : α ∈ Set.Ioo 0 1) :
    1 - α ≤ P.real {ω | θ ∈ ci5 (θHat₂ ω) s₁ s₂ α} := by
  have hle : s₂ ≤ s₁ :=
    nonneg_le_nonneg_of_sq_le_sq hs₁.le (by nlinarith [sq_nonneg b₂])
  simp_rw [ci5_def]
  rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw h₂ hs₁.le hs₂ (tildeZ_pos hs₂ hle hα).le]
  exact coverageProbFormula_tildeZ_ge_of_lowerMse hs₁ hs₂ hmse hα

/-- Explicit attainment at both equal-MSE endpoints $b_2 = +\sqrt{s_1^2 - s_2^2}$ and
$b_2 = -\sqrt{s_1^2 - s_2^2}$: when $0 < s_2 \le s_1$ and $\alpha \in (0, 1)$, $\mathrm{CI}_5$
achieves exact coverage probability $1 - \alpha$ at both endpoints. -/
theorem measureReal_mem_ci5_eq_at_pm_sqrt {θ s₁ s₂ α : ℝ}
    (hs₂ : 0 < s₂) (hle : s₂ ≤ s₁) (hα : α ∈ Set.Ioo 0 1) :
    (gaussianLaw (θ + Real.sqrt (s₁ ^ 2 - s₂ ^ 2)) s₂).real {x | θ ∈ ci5 x s₁ s₂ α} = 1 - α ∧
      (gaussianLaw (θ + -Real.sqrt (s₁ ^ 2 - s₂ ^ 2)) s₂).real
        {x | θ ∈ ci5 x s₁ s₂ α} = 1 - α := by
  have hs₁ : 0 < s₁ := hs₂.trans_le hle
  have hsub : 0 ≤ s₁ ^ 2 - s₂ ^ 2 := by nlinarith [mul_self_le_mul_self hs₂.le hle]
  have hpos : (Real.sqrt (s₁ ^ 2 - s₂ ^ 2)) ^ 2 + s₂ ^ 2 = s₁ ^ 2 := by
    rw [Real.sq_sqrt hsub]; ring
  have hneg : (-Real.sqrt (s₁ ^ 2 - s₂ ^ 2)) ^ 2 + s₂ ^ 2 = s₁ ^ 2 := by
    rw [neg_sq, Real.sq_sqrt hsub]; ring
  have hLaw : ∀ b₂ : ℝ, ProbabilityTheory.HasLaw id
      (gaussianLaw (θ + b₂) s₂) (gaussianLaw (θ + b₂) s₂) := fun _ ↦ HasLaw.id
  exact ⟨measureReal_mem_ci5_eq_of_equalMse (hLaw _) hs₁ hs₂ hpos hα,
    measureReal_mem_ci5_eq_of_equalMse (hLaw _) hs₁ hs₂ hneg hα⟩

/-- Over the lower-MSE bias interval $b_2 \in [-\sqrt{s_1^2 - s_2^2}, \sqrt{s_1^2 - s_2^2}]$ with
$0 < s_2 \le s_1$ and $\alpha \in (0, 1)$, the nominal confidence level $1 - \alpha$ is the least
coverage probability of $\mathrm{CI}_5$. -/
theorem isLeast_coverageProb_ci5 {θ s₁ s₂ α : ℝ}
    (hs₂ : 0 < s₂) (hle : s₂ ≤ s₁) (hα : α ∈ Set.Ioo 0 1) :
    IsLeast
      ((fun b₂ ↦ (gaussianLaw (θ + b₂) s₂).real {x | θ ∈ ci5 x s₁ s₂ α}) ''
        Set.Icc (-Real.sqrt (s₁ ^ 2 - s₂ ^ 2)) (Real.sqrt (s₁ ^ 2 - s₂ ^ 2)))
      (1 - α) := by
  have hs₁ : 0 < s₁ := hs₂.trans_le hle
  set bB := Real.sqrt (s₁ ^ 2 - s₂ ^ 2)
  have hsub : 0 ≤ s₁ ^ 2 - s₂ ^ 2 := by nlinarith [mul_self_le_mul_self hs₂.le hle]
  have hbB_mse : bB ^ 2 + s₂ ^ 2 = s₁ ^ 2 := by dsimp [bB]; rw [Real.sq_sqrt hsub]; ring
  refine ⟨⟨bB, ⟨by linarith [Real.sqrt_nonneg (s₁ ^ 2 - s₂ ^ 2)], le_rfl⟩,
    (measureReal_mem_ci5_eq_at_pm_sqrt hs₂ hle hα).1⟩, ?_⟩
  rintro _ ⟨b₂, hb₂, rfl⟩
  have hmse : b₂ ^ 2 + s₂ ^ 2 ≤ s₁ ^ 2 := by
    have hsq : b₂ * b₂ ≤ bB * bB := by
      rw [← abs_mul_abs_self b₂]; exact mul_self_le_mul_self (abs_nonneg b₂) (abs_le.mpr hb₂)
    linarith
  exact measureReal_mem_ci5_ge_of_lowerMse (HasLaw.id : ProbabilityTheory.HasLaw id _ _)
    hs₁ hs₂ hmse hα

/-- The infimum of the coverage probability of $\mathrm{CI}_5$ over the lower-MSE bias interval
$[-\sqrt{s_1^2 - s_2^2}, \sqrt{s_1^2 - s_2^2}]$ equals $1 - \alpha$ for $0 < s_2 \le s_1$ and
$\alpha \in (0, 1)$. -/
theorem sInf_coverageProb_ci5_eq {θ s₁ s₂ α : ℝ}
    (hs₂ : 0 < s₂) (hle : s₂ ≤ s₁) (hα : α ∈ Set.Ioo 0 1) :
    sInf
      ((fun b₂ ↦ (gaussianLaw (θ + b₂) s₂).real {x | θ ∈ ci5 x s₁ s₂ α}) ''
        Set.Icc (-Real.sqrt (s₁ ^ 2 - s₂ ^ 2)) (Real.sqrt (s₁ ^ 2 - s₂ ^ 2))) =
      1 - α :=
  (isLeast_coverageProb_ci5 hs₂ hle hα).csInf_eq

/-- For $0 < s_2 < s_1$ and any nominal confidence level $1 - \alpha \ge 0.917$ ($\alpha > 0$),
the calibrated critical value is strictly smaller than the standard normal critical value:
$\tilde{z}_{1 - \alpha / 2}(s_1, s_2) < z_{1 - \alpha / 2}$. -/
theorem tildeZ_lt_critVal_of_ge_917 {s₁ s₂ α : ℝ}
    (hs₂ : 0 < s₂) (hlt : s₂ < s₁) (hα : 0 < α) (hconf : 0.917 ≤ 1 - α) :
    tildeZ s₁ s₂ α < critVal α := by
  have hs₁ : 0 < s₁ := hs₂.trans hlt
  have hrat_pos : 0 < s₂ / s₁ := div_pos hs₂ hs₁
  have hrat_lt : s₂ / s₁ < 1 := (div_lt_one hs₁).mpr hlt
  have harccos_pos : 0 < Real.arccos (s₂ / s₁) := Real.arccos_pos.mpr hrat_lt
  have harccos_lt : Real.arccos (s₂ / s₁) < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hrat_pos
  rw [tildeZ_def, calibratedCritVal_lt_iff (cos_arccos_div_pos hs₂ hlt.le)
    ⟨by linarith, by linarith⟩]
  exact cp_gt_of_equalMse_ge_917 hα hconf harccos_pos.ne' (by rwa [abs_of_pos harccos_pos])

/-- For $0 < s_2 < s_1$ and any nominal confidence level $1 - \alpha \ge 0.917$ ($\alpha > 0$),
$\mathrm{CI}_5$ has strictly smaller Lebesgue length than $\mathrm{CI}_2$. -/
theorem volume_real_ci5_lt_volume_real_ci2 {θHat₂ s₁ s₂ α : ℝ}
    (hs₂ : 0 < s₂) (hlt : s₂ < s₁) (hα : 0 < α) (hconf : 0.917 ≤ 1 - α) :
    MeasureTheory.volume.real (ci5 θHat₂ s₁ s₂ α) <
      MeasureTheory.volume.real (ci2 θHat₂ s₁ α) := by
  have hs₁ : 0 < s₁ := hs₂.trans hlt
  have hα_mem : α ∈ Set.Ioo 0 1 := ⟨hα, by linarith⟩
  rw [ci5_def, ci2_def,
    volume_real_ciSymmetric hs₁.le (tildeZ_pos hs₂ hlt.le hα_mem).le,
    volume_real_ciSymmetric hs₁.le (critVal_pos hα_mem).le]
  have hzt := tildeZ_lt_critVal_of_ge_917 hs₂ hlt hα hconf
  nlinarith

/-- At the $90\%$ nominal confidence level ($\alpha = 0.1$) with $0 < s_2 < s_1$, the calibrated
critical value $\tilde{z}_{0.95}(s_1, s_2)$ is strictly bounded above by $1.00014\,z_{0.95}$ (no
more than $0.014\%$ larger than $z_{0.95}$). -/
theorem tildeZ_one_tenth_lt_scaled {s₁ s₂ : ℝ} (hs₂ : 0 < s₂) (hlt : s₂ < s₁) :
    tildeZ s₁ s₂ 0.1 < 1.00014 * critVal 0.1 := by
  have hs₁ : 0 < s₁ := hs₂.trans hlt
  have hrat_pos : 0 < s₂ / s₁ := div_pos hs₂ hs₁
  have harccos_nonneg : 0 ≤ Real.arccos (s₂ / s₁) := Real.arccos_nonneg _
  have harccos_lt : Real.arccos (s₂ / s₁) < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hrat_pos
  rw [tildeZ_def, calibratedCritVal_lt_iff (cos_arccos_div_pos hs₂ hlt.le)
    ⟨by norm_num, by norm_num⟩]
  have hcp := cp_scaled_critVal_one_tenth_gt (t := Real.arccos (s₂ / s₁))
    (by rwa [abs_of_nonneg harccos_nonneg])
  linarith

/-- At the $90\%$ nominal confidence level ($\alpha = 0.1$) with $0 < s_2 < s_1$, the Lebesgue
length of $\mathrm{CI}_5$ is strictly less than $1.00014$ times the Lebesgue length of
$\mathrm{CI}_2$. -/
theorem volume_real_ci5_lt_scaled_volume_real_ci2_one_tenth {θHat₂ s₁ s₂ : ℝ}
    (hs₂ : 0 < s₂) (hlt : s₂ < s₁) :
    MeasureTheory.volume.real (ci5 θHat₂ s₁ s₂ 0.1) <
      1.00014 * MeasureTheory.volume.real (ci2 θHat₂ s₁ 0.1) := by
  have hs₁ : 0 < s₁ := hs₂.trans hlt
  have hα_mem : (0.1 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  rw [ci5_def, ci2_def,
    volume_real_ciSymmetric hs₁.le (tildeZ_pos hs₂ hlt.le hα_mem).le,
    volume_real_ciSymmetric hs₁.le (critVal_pos hα_mem).le]
  have hzt := tildeZ_one_tenth_lt_scaled hs₂ hlt
  nlinarith

/-- At the $90\%$ nominal confidence level ($\alpha = 0.1$) with $0 < s_2 < s_1$, the Lebesgue
length of $\mathrm{CI}_5$ is at most $1.00014$ times ($0.014\%$ longer than) the Lebesgue length of
$\mathrm{CI}_2$. -/
theorem volume_real_ci5_le_scaled_volume_real_ci2_one_tenth {θHat₂ s₁ s₂ : ℝ}
    (hs₂ : 0 < s₂) (hlt : s₂ < s₁) :
    MeasureTheory.volume.real (ci5 θHat₂ s₁ s₂ 0.1) ≤
      1.00014 * MeasureTheory.volume.real (ci2 θHat₂ s₁ 0.1) :=
  (volume_real_ci5_lt_scaled_volume_real_ci2_one_tenth hs₂ hlt).le

/-! #### Worked Example: $s_1 = 1$, $s_2 = 1 / 2$ -/

/-- For $s_2 = 1 / 2$ and bias $b_2 = 1 / 2$, the parametric mean squared error is
$b_2^2 + s_2^2 = 1 / 2$. -/
@[grind =]
theorem mseParam_half_half : mseParam (1 / 2) (1 / 2) = 1 / 2 := by
  rw [mseParam_def]; norm_num

/-- For $s_1 = 1$, $b_2 = 1 / 2$, and $s_2 = 1 / 2$, the coverage probability of
$\hat\theta_2 \pm z s_1$ simplifies to $\Phi(2z - 1) - \Phi(-2z - 1)$. -/
theorem coverageProbFormula_one_half_half (z : ℝ) :
    coverageProbFormula 1 (1 / 2) (1 / 2) z =
      stdNormalCdf (2 * z - 1) - stdNormalCdf (-2 * z - 1) := by
  rw [coverageProbFormula_def]; congr 2 <;> ring

/-- For $s_2 = 1 / 2$ and maximal equal-MSE bias $b_2 = \sqrt{3} / 2$, the parametric mean squared
error is $b_2^2 + s_2^2 = 1$. -/
@[grind =]
theorem mseParam_sqrt_three_div_two_half : mseParam (Real.sqrt 3 / 2) (1 / 2) = 1 := by
  rw [mseParam_def, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- For $s_1 = 1$, $b_2 = \sqrt{3} / 2$, and $s_2 = 1 / 2$, the coverage probability of
$\hat\theta_2 \pm z s_1$ simplifies to $\Phi(2z - \sqrt{3}) - \Phi(-2z - \sqrt{3})$. -/
theorem coverageProbFormula_one_sqrt_three_div_two_half (z : ℝ) :
    coverageProbFormula 1 (Real.sqrt 3 / 2) (1 / 2) z =
      stdNormalCdf (2 * z - Real.sqrt 3) - stdNormalCdf (-2 * z - Real.sqrt 3) := by
  rw [coverageProbFormula_def]; congr 2 <;> ring

/-- For $s_1 = 1$, $s_2 = 1 / 2$, and nominal confidence level $95\%$ ($\alpha = 0.05$),
$\mathrm{CI}_5$ has exact coverage probability $0.95$ at the maximal equal-MSE bias
$b_2 = \sqrt{3} / 2$. -/
theorem coverageProbFormula_tildeZ_example_max_bias :
    coverageProbFormula 1 (Real.sqrt 3 / 2) (1 / 2) (tildeZ 1 (1 / 2) 0.05) = 0.95 := by
  have hmse : (Real.sqrt 3 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h := coverageProbFormula_tildeZ_eq_of_equalMse one_pos (by norm_num) hmse
    (α := 0.05) ⟨by norm_num, by norm_num⟩
  linarith

/-- For $s_1 = 1$, $s_2 = 1 / 2$, and nominal confidence level $95\%$ ($\alpha = 0.05$),
$\mathrm{CI}_5$ has coverage probability strictly exceeding $0.95$ at bias $b_2 = 1 / 2$. -/
theorem coverageProbFormula_tildeZ_example_half_bias_gt :
    0.95 < coverageProbFormula 1 (1 / 2) (1 / 2) (tildeZ 1 (1 / 2) 0.05) := by
  have h := coverageProbFormula_tildeZ_gt_of_strictLowerMse (s₁ := 1) (b₂ := 1 / 2) (s₂ := 1 / 2)
    (α := 0.05) one_pos (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
  linarith

/-- At $s_2 / s_1 = 1 / 2$ ($s_1 = 1, s_2 = 1 / 2$) and confidence level $90\%$ ($\alpha = 0.1$),
the calibrated critical value $\tilde{z}_{0.95}(1, 1 / 2)$ is strictly smaller than $z_{0.95}$,
demonstrating that $\mathrm{CI}_5$ can be strictly shorter than $\mathrm{CI}_2$ even at confidence
level $90\%$. -/
theorem tildeZ_one_half_one_tenth_lt_critVal :
    tildeZ 1 (1 / 2) 0.1 < critVal 0.1 := by
  rw [tildeZ_def, calibratedCritVal_lt_iff (cos_arccos_div_pos (by norm_num) (by norm_num))
    ⟨by norm_num, by norm_num⟩]
  have hmse : (Real.sqrt 3 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [← coverageProbFormula_eq_cp_arccos one_pos (by norm_num) hmse,
    coverageProbFormula_one_sqrt_three_div_two_half]
  have hu : (3 / 2 : ℝ) < 2 * critVal 0.1 - Real.sqrt 3 := by
    linarith [critVal_one_tenth_gt, sqrt_three_lt_1732051]
  have hv : -2 * critVal 0.1 - Real.sqrt 3 < -(2 : ℝ) := by
    linarith [critVal_one_tenth_gt, sqrt_three_gt_1732050]
  have hcdf_u := strictMono_stdNormalCdf hu
  have hcdf_v := strictMono_stdNormalCdf hv
  rw [stdNormalCdf_neg] at hcdf_v
  have hpoly_u : 0 ≤ Real.gaussianTailTaylorPoly (2 * 3) (3 / 2) := by
    simp only [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial]; norm_num
  have hpoly_v : 0 ≤ Real.gaussianTailTaylorPoly (2 * 3) 2 := by
    simp only [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial]; norm_num
  have hgt_u := stdNormalCdf_gt_of_even_taylor 3 (by norm_num : (0 : ℝ) < 3 / 2) hpoly_u
  have hgt_v := stdNormalCdf_gt_of_even_taylor 3 (by norm_num : (0 : ℝ) < 2) hpoly_v
  have hsum : (1 - (0.1 : ℝ)) <
      (1 / 2 + 0.3989422804 * Real.gaussianTailTaylorPoly (2 * 3) (3 / 2)) +
        (1 / 2 + 0.3989422804 * Real.gaussianTailTaylorPoly (2 * 3) 2) - 1 := by
    simp only [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial]; norm_num
  linarith

/-- At $s_1 = 1$, $s_2 = 1 / 2$, and nominal confidence level $90\%$ ($\alpha = 0.1$),
$\mathrm{CI}_5$ has strictly smaller Lebesgue length than $\mathrm{CI}_2$. -/
theorem volume_real_ci5_one_half_lt_volume_real_ci2_one_tenth (θHat₂ : ℝ) :
    MeasureTheory.volume.real (ci5 θHat₂ 1 (1 / 2) 0.1) <
      MeasureTheory.volume.real (ci2 θHat₂ 1 0.1) := by
  have hα : (0.1 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  rw [ci5_def, ci2_def,
    volume_real_ciSymmetric zero_le_one (tildeZ_pos (by norm_num) (by norm_num) hα).le,
    volume_real_ciSymmetric zero_le_one (critVal_pos hα).le]
  linarith [tildeZ_one_half_one_tenth_lt_critVal]

end Papers.arxiv_2502_00450

end
