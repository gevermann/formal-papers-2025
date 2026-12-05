module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Majka, El-Mahdi El-Mhamdi, "The
   Strong, Weak and Benign Goodhart's law. An independence-free and paradigm-agnostic
   formalisation", arXiv:2505.23445 (v2), https://arxiv.org/abs/2505.23445v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23445.GaussianMoments

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian Goal and Gaussian Discrepancy Scenario

Section 4.3 (`sec:gaussian_gaussian`, `results.tex:127-218`, `tab:summary`) and Appendix 6.2–6.3
(`appendix.tex:145-388`, , , ,
) of Majka and El-Mhamdi (`arXiv:2505.23445v2`).

## Source correspondence

* `appendix.tex:151-280`: `lemma_NN_5_prob`, `lemma_NN_5_goal`,
  `lemma_NN_5_noise`, `lemma_NN_5_cross`, `lemma_NN_5_goal_sq`, `lemma_NN_5`.
* `appendix.tex:281-319` (, Lemma 6.5) and `appendix.tex:355-368`:
  `lemma_NN_6_var_goal`, `lemma_NN_6_var_noise`, `lemma_NN_6_cov_goal_proxy`,
  `lemma_NN_6_cov_goal_noise`, `lemma_NN_6_var_proxy`, `lemma_NN_6`.
* `results.tex:140-144` (, Lemma 4.1): `lemma_esp_G_normal`.
* `results.tex:163-169` (, Theorem 4.2): `thm_corr_normal`,
  `not_tendsto_condCorrAbove_zero_of_corr_eq_one`.
* `results.tex:14-17, 139, 161`: `benignGoodhart_bivariateGaussian`.
* `results.tex:18, 158, 191-218` (`fig:coefficient_correlation`, `tab:summary`):
  `gaussGoalSlope`, `gaussGoalSlope_def`, `strictAntiOn_gaussGoalSlope`,
  `gaussGoalSlope_zero_lt`, `gaussGoalSlope_lt_zero`, `gaussCorrCoeff`, `gaussCorrCoeff_def`,
  `hasDerivAt_gaussCorrCoeff_zero`, `deriv_gaussCorrCoeff_zero_pos`,
  `tendsto_condCorrAbove_one_nhdsLT_sqrt_mul`, `exists_condCorrAbove_near_one`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Topology ProbabilityTheory

namespace Papers.arxiv_2505_23445

section Helpers

private lemma sq_lt_mul {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : |c| < Real.sqrt (a * b)) : c ^ 2 < a * b := by
  have h1 := sq_lt_sq.mpr (hc.trans_eq (abs_of_nonneg (Real.sqrt_nonneg _)).symm)
  rwa [Real.sq_sqrt (mul_nonneg ha.le hb.le)] at h1

private lemma v_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : |c| < Real.sqrt (a * b)) : 0 < a + b + 2 * c := by
  have hsq : c ^ 2 < a * b := sq_lt_mul ha hb hc
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b + 2 * c)]

private lemma a_add_c_pos {a b c : ℝ} (hb : 0 < b) (hba : b < a)
    (hc : |c| < Real.sqrt (a * b)) : 0 < a + c := by
  have hsq : c ^ 2 < a * b := sq_lt_mul (hb.trans hba) hb hc; nlinarith

private lemma tendsto_const_div_pow_atTop {k : ℕ} (hk : 0 < k) (r : ℝ) :
    Tendsto (fun m : ℝ ↦ r / m ^ k) atTop (𝓝 0) := by
  have hz := (tendsto_zpow_atTop_zero (by omega : (-(k : ℤ)) < 0)).const_mul r; rw [mul_zero] at hz
  exact hz.congr' (Eventually.of_forall fun m ↦ by
    dsimp only; rw [zpow_neg, zpow_natCast, div_eq_mul_inv])

private lemma isBigO_div_sqrt_zpow {v : ℝ} (hv : 0 < v) (k : ℕ) :
    (fun m : ℝ ↦ (m / Real.sqrt v) ^ (-(k : ℤ))) =O[atTop] (fun m : ℝ ↦ m ^ (-(k : ℤ))) := by
  refine isBigO_iff.mpr ⟨Real.sqrt v ^ k, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  rw [Real.norm_of_nonneg (zpow_nonneg (div_pos hm hs).le _),
    Real.norm_of_nonneg (zpow_nonneg hm.le _), zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
    div_pow]
  field_simp [hm.ne', hs.ne']; exact le_rfl

private lemma isLittleO_inv_mills_div_rem {v : ℝ} (hv : 0 < v) :
    (fun m : ℝ ↦ (Real.sqrt v * (millsRatio (m / Real.sqrt v))⁻¹) / m -
        (1 + v / m ^ 2 - 2 * v ^ 2 / m ^ 4)) =o[atTop]
      (fun m : ℝ ↦ m ^ (-5 : ℤ)) := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  refine ((inv_mul_millsRatio_asymptotic_three.comp_tendsto
    (Tendsto.atTop_div_const hs tendsto_id)).trans_isBigO (isBigO_div_sqrt_zpow hv 5)).congr'
      (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm ↦ ?_) EventuallyEq.rfl
  have hs2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  have hs4 : Real.sqrt v ^ 4 = v ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]
  dsimp only [Function.comp_def, id_eq]; rw [mul_inv, inv_div]
  field_simp [hm.ne', hs.ne']; rw [hs2, hs4]; ring

private lemma isLittleO_inv_mills_rem {v : ℝ} (hv : 0 < v) :
    (fun m : ℝ ↦ Real.sqrt v * (millsRatio (m / Real.sqrt v))⁻¹ -
        m * (1 + v / m ^ 2 - 2 * v ^ 2 / m ^ 4)) =o[atTop]
      (fun m : ℝ ↦ m ^ (-4 : ℤ)) := by
  have hm_O : (fun m : ℝ ↦ m) =O[atTop] (fun m : ℝ ↦ m ^ (1 : ℤ)) :=
    (isBigO_refl (fun m : ℝ ↦ m) atTop).congr_right fun m ↦ (zpow_one m).symm
  refine (hm_O.mul_isLittleO (isLittleO_inv_mills_div_rem hv)).congr'
    (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm ↦ by field_simp [hm.ne'])
    (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm ↦ by
      dsimp only; rw [← zpow_add₀ hm.ne']; norm_num)

private lemma isLittleO_inv_mills_sq_rem {v : ℝ} (hv : 0 < v) :
    (fun m : ℝ ↦ v * (millsRatio (m / Real.sqrt v))⁻¹ ^ 2 -
        (m ^ 2 + 2 * v - 3 * v ^ 2 / m ^ 2)) =o[atTop]
      (fun m : ℝ ↦ m ^ (-3 : ℤ)) := by
  have hr := isLittleO_inv_mills_rem hv
  set P : ℝ → ℝ := fun m ↦ m * (1 + v / m ^ 2 - 2 * v ^ 2 / m ^ 4)
  set F : ℝ → ℝ := fun m ↦ Real.sqrt v * (millsRatio (m / Real.sqrt v))⁻¹
  have hP_O : P =O[atTop] (fun m : ℝ ↦ m ^ (1 : ℤ)) := by
    refine isBigO_iff.mpr ⟨1 + v + 2 * v ^ 2, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with m hm1
    have hm : 0 < m := zero_lt_one.trans_le hm1
    have h1 : v / m ^ 2 ≤ v := div_le_self hv.le (one_le_pow₀ hm1)
    have h2 : 2 * v ^ 2 / m ^ 4 ≤ 2 * v ^ 2 := div_le_self (by positivity) (one_le_pow₀ hm1)
    have hlo : 0 ≤ v / m ^ 2 := by positivity
    have hhi : 0 ≤ 2 * v ^ 2 / m ^ 4 := by positivity
    dsimp only [P]
    rw [zpow_one, Real.norm_of_nonneg hm.le, norm_mul, Real.norm_of_nonneg hm.le, mul_comm m]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hm.le
  have h41 : (fun m : ℝ ↦ m ^ (-4 : ℤ)) =O[atTop] (fun m : ℝ ↦ m ^ (1 : ℤ)) :=
    isBigO_iff.mpr ⟨1, Eventually.mono (eventually_ge_atTop (1 : ℝ)) fun m hm1 ↦ by
      rw [one_mul, Real.norm_of_nonneg (zpow_nonneg (zero_lt_one.trans_le hm1).le _),
        Real.norm_of_nonneg (zpow_nonneg (zero_lt_one.trans_le hm1).le _)]
      exact zpow_le_zpow_right₀ hm1 (by omega)⟩
  have hF_O : F =O[atTop] (fun m : ℝ ↦ m ^ (1 : ℤ)) :=
    ((hr.isBigO.trans h41).add hP_O).congr_left fun m ↦ by simp [F, P]
  have hsq_diff : (fun m ↦ (F m - P m) * (F m + P m)) =o[atTop] (fun m : ℝ ↦ m ^ (-3 : ℤ)) :=
    (hr.mul_isBigO (hF_O.add hP_O)).congr' EventuallyEq.rfl
      (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm ↦ by
        dsimp only; rw [← zpow_add₀ hm.ne']; norm_num)
  have hP2_rem : (fun m : ℝ ↦ P m ^ 2 - (m ^ 2 + 2 * v - 3 * v ^ 2 / m ^ 2)) =o[atTop]
      (fun m : ℝ ↦ m ^ (-3 : ℤ)) := by
    have ht := (tendsto_const_div_pow_atTop (by omega : 0 < 1) (-4 * v ^ 3)).add
      (tendsto_const_div_pow_atTop (by omega : 0 < 3) (4 * v ^ 4))
    rw [add_zero] at ht
    refine (isLittleO_iff_tendsto' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm h0 ↦
      absurd h0 (zpow_pos hm _).ne')).mpr (ht.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ))
        fun m hm ↦ by
          dsimp only [P]
          rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, div_inv_eq_mul]
          rw [pow_one]; field_simp [hm.ne']; ring))
  refine (hsq_diff.add hP2_rem).congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m _ ↦ ?_)
    EventuallyEq.rfl
  dsimp only; rw [show v * (millsRatio (m / Real.sqrt v))⁻¹ ^ 2 = F m ^ 2 by
    dsimp only [F]; rw [mul_pow, Real.sq_sqrt hv.le]]
  ring

private lemma isLittleO_condExp_sq_gaussProxy_rem_aux {v : ℝ} (hv : 0 < v) :
    (fun m : ℝ ↦ v * (1 + m / Real.sqrt v * (millsRatio (m / Real.sqrt v))⁻¹) -
        (m ^ 2 + 2 * v - 2 * v ^ 2 / m ^ 2)) =o[atTop]
      (fun m : ℝ ↦ m ^ (-3 : ℤ)) := by
  have hm_O : (fun m : ℝ ↦ m) =O[atTop] (fun m : ℝ ↦ m ^ (1 : ℤ)) :=
    (isBigO_refl (fun m : ℝ ↦ m) atTop).congr_right fun m ↦ (zpow_one m).symm
  refine (hm_O.mul_isLittleO (isLittleO_inv_mills_rem hv)).congr' ?_
    (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm ↦ by
      dsimp only; rw [← zpow_add₀ hm.ne']; norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  set r := (millsRatio (m / Real.sqrt v))⁻¹
  have hd : v / Real.sqrt v = Real.sqrt v :=
    (div_eq_iff (Real.sqrt_pos.mpr hv).ne').mpr (Real.mul_self_sqrt hv.le).symm
  have h1 : v * (1 + m / Real.sqrt v * r) = v + m * (Real.sqrt v * r) := by
    linear_combination m * r * hd
  have h2 : m * (m * (1 + v / m ^ 2 - 2 * v ^ 2 / m ^ 4)) = m ^ 2 + v - 2 * v ^ 2 / m ^ 2 := by
    field_simp [hm.ne']
  rw [mul_sub, h1, h2]; ring

private lemma isLittleO_condVar_gaussProxy_rem {v : ℝ} (hv : 0 < v) :
    (fun m : ℝ ↦ v * (1 + (m / Real.sqrt v) * (millsRatio (m / Real.sqrt v))⁻¹ -
        (millsRatio (m / Real.sqrt v))⁻¹ ^ 2) - v ^ 2 / m ^ 2) =o[atTop]
      (fun m : ℝ ↦ m ^ (-3 : ℤ)) :=
  ((isLittleO_condExp_sq_gaussProxy_rem_aux hv).sub (isLittleO_inv_mills_sq_rem hv)).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl

end Helpers

section LemmaNN5

/-- Section 6.2 (1) (, `appendix.tex:161`): tail probability expansion for
$\mathbb{P}(M > m)$ up to $o(m^{-5})$. -/
theorem lemma_NN_5_prob {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : |c| < Real.sqrt (a * b)) :
    (fun m : ℝ ↦
      (bivariateGaussianMeasure a b c).real {ω | m < gaussProxy ω} -
        Real.sqrt (a + b + 2 * c) / (Real.sqrt (2 * Real.pi) * m) *
          Real.exp (-m ^ 2 / (2 * (a + b + 2 * c))) *
          (1 - (a + b + 2 * c) / m ^ 2 + 3 * (a + b + 2 * c) ^ 2 / m ^ 4)) =o[atTop]
      (fun m : ℝ ↦
        Real.sqrt (a + b + 2 * c) / (Real.sqrt (2 * Real.pi) * m) *
          Real.exp (-m ^ 2 / (2 * (a + b + 2 * c))) * m ^ (-5 : ℤ)) := by
  have hv : 0 < a + b + 2 * c := v_pos ha hb hc
  set v : ℝ := a + b + 2 * c
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hs2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  have hs4 : Real.sqrt v ^ 4 = v ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]
  have hq := gaussianQ_asymptotic_three.comp_tendsto (Tendsto.atTop_div_const hs tendsto_id)
  refine (isLittleO_iff_tendsto' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm h00 ↦
    absurd h00 (by positivity : 0 < Real.sqrt v / (Real.sqrt (2 * Real.pi) * m) *
      Real.exp (-m ^ 2 / (2 * v)) * m ^ (-5 : ℤ)).ne')).mpr ?_
  have ht := (isLittleO_iff_tendsto' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm h00 ↦
    absurd h00 (div_pos (Real.exp_pos _) (pow_pos (div_pos hm hs) 6)).ne')).mp hq
  have hscaled := ht.const_mul (Real.sqrt (2 * Real.pi) * Real.sqrt v ^ 5)
  rw [mul_zero] at hscaled
  refine hscaled.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm ↦ ?_)
  dsimp only [Function.comp_def, id_eq]
  rw [probReal_gaussProxy_gt ha.le hb.le (sq_lt_mul ha hb hc).le hv m,
    show -(m / Real.sqrt v) ^ 2 / 2 = -m ^ 2 / (2 * v) by
      rw [div_pow, hs2, neg_div, div_div, mul_comm v 2, neg_div],
    show (-5 : ℤ) = -((5 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  field_simp [hm.ne', hs.ne', (Real.exp_pos (-m ^ 2 / (2 * v))).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
  rw [hs2, hs4]

/-- Section 6.2 (2) (, `appendix.tex:162`): asymptotic expansion of
$\mathbb{E}[G \mid M > m]$ up to $o(m^{-5})$ inside the bracket. -/
theorem lemma_NN_5_goal {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : |c| < Real.sqrt (a * b)) :
    (fun m : ℝ ↦ condExpAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy m / m -
        (a + c) / (a + b + 2 * c) *
          (1 + (a + b + 2 * c) / m ^ 2 - 2 * (a + b + 2 * c) ^ 2 / m ^ 4)) =o[atTop]
      (fun m : ℝ ↦ m ^ (-5 : ℤ)) :=
  have hv : 0 < a + b + 2 * c := v_pos ha hb hc
  ((isLittleO_inv_mills_div_rem hv).const_mul_left ((a + c) / (a + b + 2 * c))).congr'
    (Eventually.of_forall fun m ↦ by
      dsimp only; rw [condExpAbove_gaussGoal ha.le hb.le (sq_lt_mul ha hb hc).le hv m]; ring)
    EventuallyEq.rfl

/-- Section 6.2 (3) (, `appendix.tex:163`): asymptotic expansion of
$\mathbb{E}[\xi \mid M > m]$ up to $o(m^{-5})$ inside the bracket. -/
theorem lemma_NN_5_noise {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : |c| < Real.sqrt (a * b)) :
    (fun m : ℝ ↦ condExpAbove (bivariateGaussianMeasure a b c) gaussNoise gaussProxy m / m -
        (b + c) / (a + b + 2 * c) *
          (1 + (a + b + 2 * c) / m ^ 2 - 2 * (a + b + 2 * c) ^ 2 / m ^ 4)) =o[atTop]
      (fun m : ℝ ↦ m ^ (-5 : ℤ)) :=
  have hv : 0 < a + b + 2 * c := v_pos ha hb hc
  ((isLittleO_inv_mills_div_rem hv).const_mul_left ((b + c) / (a + b + 2 * c))).congr'
    (Eventually.of_forall fun m ↦ by
      dsimp only; rw [condExpAbove_gaussNoise ha.le hb.le (sq_lt_mul ha hb hc).le hv m]; ring)
    EventuallyEq.rfl

private lemma isLittleO_affine_condExp_sq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : |c| < Real.sqrt (a * b)) (d k : ℝ) :
    (fun m : ℝ ↦
      (d + k * condExpAbove (bivariateGaussianMeasure a b c) (fun ω ↦ gaussProxy ω ^ 2)
          gaussProxy m) -
        (k * m ^ 2 + (d + 2 * k * (a + b + 2 * c)) -
          2 * k * (a + b + 2 * c) ^ 2 / m ^ 2)) =o[atTop]
      (fun m : ℝ ↦ m ^ (-3 : ℤ)) :=
  have hv : 0 < a + b + 2 * c := v_pos ha hb hc
  ((isLittleO_condExp_sq_gaussProxy_rem_aux hv).const_mul_left k).congr'
    (Eventually.of_forall fun m ↦ by
      dsimp only; rw [condExpAbove_sq_gaussProxy ha.le hb.le (sq_lt_mul ha hb hc).le hv m]; ring)
    EventuallyEq.rfl

/-- Section 6.2 (4) (, `appendix.tex:164`): asymptotic expansion of
$\mathbb{E}[G \xi \mid M > m]$ up to $o(m^{-3})$. -/
theorem lemma_NN_5_cross {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : |c| < Real.sqrt (a * b)) :
    (fun m : ℝ ↦
      condExpAbove (bivariateGaussianMeasure a b c) (fun ω ↦ gaussGoal ω * gaussNoise ω)
          gaussProxy m -
        ((a + c) * (b + c) / (a + b + 2 * c) ^ 2 * m ^ 2 +
          (a + c) * (b + c) / (a + b + 2 * c) + c -
          2 * (a + c) * (b + c) / m ^ 2)) =o[atTop]
      (fun m : ℝ ↦ m ^ (-3 : ℤ)) := by
  have hv : 0 < a + b + 2 * c := v_pos ha hb hc
  set v : ℝ := a + b + 2 * c
  have hd : (c ^ 2 - a * b) / v + 2 * ((a + c) * (b + c) / v ^ 2) * v =
      (a + c) * (b + c) / v + c := by
    field_simp [hv.ne']; rw [show v = a + b + 2 * c from rfl]; ring
  have hk : 2 * ((a + c) * (b + c) / v ^ 2) * v ^ 2 = 2 * (a + c) * (b + c) := by
    field_simp [hv.ne']
  exact (isLittleO_affine_condExp_sq ha hb hc ((c ^ 2 - a * b) / v)
    ((a + c) * (b + c) / v ^ 2)).congr' (Eventually.of_forall fun m ↦ by
      dsimp only
      rw [condExpAbove_mul_gaussGoal_gaussNoise ha.le hb.le (sq_lt_mul ha hb hc).le hv m,
        hd, hk]; ring) EventuallyEq.rfl

/-- Section 6.2 (5) (, `appendix.tex:165`): asymptotic expansion of
$\mathbb{E}[G^2 \mid M > m]$ up to $o(m^{-3})$. -/
theorem lemma_NN_5_goal_sq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : |c| < Real.sqrt (a * b)) :
    (fun m : ℝ ↦
      condExpAbove (bivariateGaussianMeasure a b c) (fun ω ↦ gaussGoal ω ^ 2) gaussProxy m -
        ((a + c) ^ 2 / (a + b + 2 * c) ^ 2 * m ^ 2 +
          (a + c) ^ 2 / (a + b + 2 * c) + a - 2 * (a + c) ^ 2 / m ^ 2)) =o[atTop]
      (fun m : ℝ ↦ m ^ (-3 : ℤ)) := by
  have hv : 0 < a + b + 2 * c := v_pos ha hb hc
  set v : ℝ := a + b + 2 * c
  have hd : (a * b - c ^ 2) / v + 2 * ((a + c) / v) ^ 2 * v = (a + c) ^ 2 / v + a := by
    field_simp [hv.ne']; rw [show v = a + b + 2 * c from rfl]; ring
  have hk : 2 * ((a + c) / v) ^ 2 * v ^ 2 = 2 * (a + c) ^ 2 := by
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hv.ne')]
  exact (isLittleO_affine_condExp_sq ha hb hc ((a * b - c ^ 2) / v) (((a + c) / v) ^ 2)).congr'
    (Eventually.of_forall fun m ↦ by
      dsimp only
      rw [condExpAbove_sq_gaussGoal ha.le hb.le (sq_lt_mul ha hb hc).le hv m, hd, hk, div_pow]
      ring) EventuallyEq.rfl

/-- Bundled Section 6.2 (, `appendix.tex:151-167`): all five conditional moment
expansions for the bivariate Gaussian scenario. -/
theorem lemma_NN_5 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : |c| < Real.sqrt (a * b)) :
    ((fun m : ℝ ↦ (bivariateGaussianMeasure a b c).real {ω | m < gaussProxy ω} -
        Real.sqrt (a + b + 2 * c) / (Real.sqrt (2 * Real.pi) * m) *
          Real.exp (-m ^ 2 / (2 * (a + b + 2 * c))) *
          (1 - (a + b + 2 * c) / m ^ 2 + 3 * (a + b + 2 * c) ^ 2 / m ^ 4)) =o[atTop]
      fun m : ℝ ↦ Real.sqrt (a + b + 2 * c) / (Real.sqrt (2 * Real.pi) * m) *
        Real.exp (-m ^ 2 / (2 * (a + b + 2 * c))) * m ^ (-5 : ℤ)) ∧
    ((fun m : ℝ ↦ condExpAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy m / m -
        (a + c) / (a + b + 2 * c) *
          (1 + (a + b + 2 * c) / m ^ 2 - 2 * (a + b + 2 * c) ^ 2 / m ^ 4)) =o[atTop]
      fun m : ℝ ↦ m ^ (-5 : ℤ)) ∧
    ((fun m : ℝ ↦ condExpAbove (bivariateGaussianMeasure a b c) gaussNoise gaussProxy m / m -
        (b + c) / (a + b + 2 * c) *
          (1 + (a + b + 2 * c) / m ^ 2 - 2 * (a + b + 2 * c) ^ 2 / m ^ 4)) =o[atTop]
      fun m : ℝ ↦ m ^ (-5 : ℤ)) ∧
    ((fun m : ℝ ↦ condExpAbove (bivariateGaussianMeasure a b c)
        (fun ω ↦ gaussGoal ω * gaussNoise ω) gaussProxy m -
        ((a + c) * (b + c) / (a + b + 2 * c) ^ 2 * m ^ 2 +
          (a + c) * (b + c) / (a + b + 2 * c) + c - 2 * (a + c) * (b + c) / m ^ 2)) =o[atTop]
      fun m : ℝ ↦ m ^ (-3 : ℤ)) ∧
    ((fun m : ℝ ↦ condExpAbove (bivariateGaussianMeasure a b c)
        (fun ω ↦ gaussGoal ω ^ 2) gaussProxy m -
        ((a + c) ^ 2 / (a + b + 2 * c) ^ 2 * m ^ 2 +
          (a + c) ^ 2 / (a + b + 2 * c) + a - 2 * (a + c) ^ 2 / m ^ 2)) =o[atTop]
      fun m : ℝ ↦ m ^ (-3 : ℤ)) :=
  ⟨lemma_NN_5_prob ha hb hc, lemma_NN_5_goal ha hb hc, lemma_NN_5_noise ha hb hc,
    lemma_NN_5_cross ha hb hc, lemma_NN_5_goal_sq ha hb hc⟩

end LemmaNN5

section LemmaNN6

/-- Conditional variance expansion of $M$ up to $o(m^{-3})$. -/
theorem lemma_NN_6_var_proxy {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : |c| < Real.sqrt (a * b)) :
    (fun m : ℝ ↦ condVarAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m -
        (a + b + 2 * c) ^ 2 / m ^ 2) =o[atTop] (fun m : ℝ ↦ m ^ (-3 : ℤ)) :=
  have hv : 0 < a + b + 2 * c := v_pos ha hb hc
  (isLittleO_condVar_gaussProxy_rem hv).congr' (Eventually.of_forall fun m ↦ by
    dsimp only; rw [condVarAbove_gaussProxy ha.le hb.le (sq_lt_mul ha hb hc).le hv m])
    EventuallyEq.rfl

private lemma isLittleO_affine_condVar_proxy {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : |c| < Real.sqrt (a * b)) (d k : ℝ) :
    (fun m : ℝ ↦
      (d + k * condVarAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m) -
        (d + k * (a + b + 2 * c) ^ 2 / m ^ 2)) =o[atTop] (fun m : ℝ ↦ m ^ (-3 : ℤ)) :=
  ((lemma_NN_6_var_proxy ha hb hc).const_mul_left k).congr'
    (Eventually.of_forall fun m ↦ by dsimp only; ring) EventuallyEq.rfl

/-- Lemma 6.5 (1) (, `appendix.tex:283`): asymptotic expansion of
$\mathrm{Var}(G \mid M > m)$ up to $o(m^{-3})$. -/
theorem lemma_NN_6_var_goal {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : |c| < Real.sqrt (a * b)) :
    (fun m : ℝ ↦ condVarAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy m -
        ((a * b - c ^ 2) / (a + b + 2 * c) + (a + c) ^ 2 / m ^ 2)) =o[atTop]
      (fun m : ℝ ↦ m ^ (-3 : ℤ)) :=
  have hv : 0 < a + b + 2 * c := v_pos ha hb hc
  (isLittleO_affine_condVar_proxy ha hb hc ((a * b - c ^ 2) / (a + b + 2 * c))
    (((a + c) / (a + b + 2 * c)) ^ 2)).congr' (Eventually.of_forall fun m ↦ by
      dsimp only; rw [condVarAbove_gaussGoal ha.le hb.le (sq_lt_mul ha hb hc).le hv m,
        div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hv.ne')]) EventuallyEq.rfl

/-- Lemma 6.5 (2) (, `appendix.tex:284`): asymptotic expansion of
$\mathrm{Var}(\xi \mid M > m)$ up to $o(m^{-3})$. -/
theorem lemma_NN_6_var_noise {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : |c| < Real.sqrt (a * b)) :
    (fun m : ℝ ↦ condVarAbove (bivariateGaussianMeasure a b c) gaussNoise gaussProxy m -
        ((a * b - c ^ 2) / (a + b + 2 * c) + (b + c) ^ 2 / m ^ 2)) =o[atTop]
      (fun m : ℝ ↦ m ^ (-3 : ℤ)) :=
  have hv : 0 < a + b + 2 * c := v_pos ha hb hc
  (isLittleO_affine_condVar_proxy ha hb hc ((a * b - c ^ 2) / (a + b + 2 * c))
    (((b + c) / (a + b + 2 * c)) ^ 2)).congr' (Eventually.of_forall fun m ↦ by
      dsimp only; rw [condVarAbove_gaussNoise ha.le hb.le (sq_lt_mul ha hb hc).le hv m,
        div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hv.ne')]) EventuallyEq.rfl

/-- Lemma 6.5 (3) (, `appendix.tex:285`): asymptotic expansion of
$\mathrm{Cov}(G, M \mid M > m)$ up to $o(m^{-3})$. -/
theorem lemma_NN_6_cov_goal_proxy {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : |c| < Real.sqrt (a * b)) :
    (fun m : ℝ ↦ condCovAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy gaussProxy m -
        (a + c) * (a + b + 2 * c) / m ^ 2) =o[atTop]
      (fun m : ℝ ↦ m ^ (-3 : ℤ)) :=
  have hv : 0 < a + b + 2 * c := v_pos ha hb hc
  (isLittleO_affine_condVar_proxy ha hb hc 0 ((a + c) / (a + b + 2 * c))).congr'
    (Eventually.of_forall fun m ↦ by
      dsimp only; rw [condCovAbove_gaussGoal_gaussProxy ha.le hb.le (sq_lt_mul ha hb hc).le hv m,
        zero_add, zero_add]; congr 1; field_simp [hv.ne']) EventuallyEq.rfl

/-- Conditional covariance expansion of $\mathrm{Cov}(G, \xi \mid M > m)$ (`appendix.tex:360`). -/
theorem lemma_NN_6_cov_goal_noise {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : |c| < Real.sqrt (a * b)) :
    (fun m : ℝ ↦ condCovAbove (bivariateGaussianMeasure a b c) gaussGoal gaussNoise gaussProxy m -
        ((c ^ 2 - a * b) / (a + b + 2 * c) + (a + c) * (b + c) / m ^ 2)) =o[atTop]
      (fun m : ℝ ↦ m ^ (-3 : ℤ)) :=
  have hv : 0 < a + b + 2 * c := v_pos ha hb hc
  (isLittleO_affine_condVar_proxy ha hb hc ((c ^ 2 - a * b) / (a + b + 2 * c))
    ((a + c) * (b + c) / (a + b + 2 * c) ^ 2)).congr' (Eventually.of_forall fun m ↦ by
      dsimp only; rw [condCovAbove_gaussGoal_gaussNoise ha.le hb.le (sq_lt_mul ha hb hc).le hv m,
        div_mul_cancel₀ _ (pow_ne_zero 2 hv.ne')]) EventuallyEq.rfl

/-- Bundled Lemma 6.5 (, `appendix.tex:281-287`). -/
theorem lemma_NN_6 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : |c| < Real.sqrt (a * b)) :
    ((fun m : ℝ ↦ condVarAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy m -
        ((a * b - c ^ 2) / (a + b + 2 * c) + (a + c) ^ 2 / m ^ 2)) =o[atTop]
      fun m : ℝ ↦ m ^ (-3 : ℤ)) ∧
    ((fun m : ℝ ↦ condVarAbove (bivariateGaussianMeasure a b c) gaussNoise gaussProxy m -
        ((a * b - c ^ 2) / (a + b + 2 * c) + (b + c) ^ 2 / m ^ 2)) =o[atTop]
      fun m : ℝ ↦ m ^ (-3 : ℤ)) ∧
    ((fun m : ℝ ↦ condCovAbove (bivariateGaussianMeasure a b c)
        gaussGoal gaussProxy gaussProxy m - (a + c) * (a + b + 2 * c) / m ^ 2) =o[atTop]
      fun m : ℝ ↦ m ^ (-3 : ℤ)) :=
  ⟨lemma_NN_6_var_goal ha hb hc, lemma_NN_6_var_noise ha hb hc, lemma_NN_6_cov_goal_proxy ha hb hc⟩

end LemmaNN6

section MainTheorems

/-- Lemma 4.1 (, `results.tex:140-144`): when $\mathrm{Var}(G) >
\mathrm{Var}(\xi)$, $\mathbb{E}[G \mid M > m] \sim \frac{a+c}{a+b+2c} m$ and tends to $+\infty$. -/
theorem lemma_esp_G_normal {a b c : ℝ} (hb : 0 < b) (hba : b < a)
    (hc : |c| < Real.sqrt (a * b)) :
    (condExpAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy ~[atTop]
        fun m : ℝ ↦ (a + c) / (a + b + 2 * c) * m) ∧
      Tendsto (condExpAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy) atTop atTop := by
  have ha : 0 < a := hb.trans hba
  set slope : ℝ := (a + c) / (a + b + 2 * c)
  have hslope : 0 < slope := div_pos (a_add_c_pos hb hba hc) (v_pos ha hb hc)
  have hdiv_lim : Tendsto (fun m : ℝ ↦
      condExpAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy m / m)
      atTop (𝓝 slope) := by
    have ht0 := (lemma_NN_5_goal ha hb hc).trans_tendsto
      (tendsto_zpow_atTop_zero (by omega : (-5 : ℤ) < 0))
    have hbr : Tendsto (fun m : ℝ ↦
        1 + (a + b + 2 * c) / m ^ 2 - 2 * (a + b + 2 * c) ^ 2 / m ^ 4) atTop (𝓝 1) := by
      simpa only [add_zero, sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_div_pow_atTop (by omega : 0 < 2) (a + b + 2 * c))).sub
        (tendsto_const_div_pow_atTop (by omega : 0 < 4) (2 * (a + b + 2 * c) ^ 2))
    have hsum := ht0.add (by simpa only [mul_one] using hbr.const_mul slope)
    rw [zero_add] at hsum
    exact hsum.congr' (Eventually.of_forall fun m ↦ by dsimp only [slope]; ring)
  have hequiv : condExpAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy ~[atTop]
      fun m : ℝ ↦ slope * m := by
    rw [isEquivalent_iff_exists_eq_mul]
    have hr := hdiv_lim.div_const slope; rw [div_self hslope.ne'] at hr
    exact ⟨fun m ↦ condExpAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy m /
        (slope * m),
      hr.congr' (Eventually.of_forall fun m ↦ by dsimp only; rw [div_div, mul_comm m]),
      Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm ↦
        (div_mul_cancel₀ _ (mul_ne_zero hslope.ne' hm.ne')).symm⟩
  exact ⟨hequiv, hequiv.symm.tendsto_atTop (Tendsto.const_mul_atTop hslope tendsto_id)⟩

/-- Theorem 4.2 (, `results.tex:163-169`): for all $a, b > 0$ and
$|c| < \sqrt{ab}$ (including $a + c = 0$), $\mathrm{Corr}(G, M \mid M > m) \sim
\frac{(a+c)\sqrt{a+b+2c}}{m\sqrt{ab-c^2}}$ and tends to $0$. -/
theorem thm_corr_normal {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : |c| < Real.sqrt (a * b)) :
    (condCorrAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy gaussProxy ~[atTop]
        fun m : ℝ ↦ (a + c) * Real.sqrt (a + b + 2 * c) / (m * Real.sqrt (a * b - c ^ 2))) ∧
      Tendsto (condCorrAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy gaussProxy)
        atTop (𝓝 0) := by
  have hv : 0 < a + b + 2 * c := v_pos ha hb hc
  have hdet : 0 < a * b - c ^ 2 := sub_pos.mpr (sq_lt_mul ha hb hc)
  have hsq : c ^ 2 ≤ a * b := (sq_lt_mul ha hb hc).le
  have hden : 0 < Real.sqrt (a * b - c ^ 2) := Real.sqrt_pos.mpr hdet
  by_cases hac0 : a + c = 0
  · have heq : condCorrAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy gaussProxy =
        fun m : ℝ ↦ (a + c) * Real.sqrt (a + b + 2 * c) / (m * Real.sqrt (a * b - c ^ 2)) := by
      ext m; rw [condCorrAbove_gaussGoal_gaussProxy ha.le hb.le hsq hv m, hac0]; simp
    rw [heq]; refine ⟨IsEquivalent.refl, ?_⟩
    simp only [hac0, zero_mul, zero_div]; exact tendsto_const_nhds
  · have hm_var_eq : Tendsto (fun m : ℝ ↦ m ^ 2 *
        condVarAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m)
        atTop (𝓝 ((a + b + 2 * c) ^ 2)) := by
      have hlo : (fun m : ℝ ↦ m ^ 2 *
          (condVarAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m -
            (a + b + 2 * c) ^ 2 / m ^ 2)) =o[atTop] (fun m : ℝ ↦ m ^ (-1 : ℤ)) :=
        (((isBigO_refl (fun m : ℝ ↦ m ^ 2) atTop).congr_right fun m ↦
          (zpow_natCast m 2).symm).mul_isLittleO (lemma_NN_6_var_proxy ha hb hc)).congr'
          EventuallyEq.rfl (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm ↦ by
            dsimp only; rw [← zpow_add₀ hm.ne']; norm_num)
      have hsum := (hlo.trans_tendsto (tendsto_zpow_atTop_zero (by omega : (-1 : ℤ) < 0))).add_const
        ((a + b + 2 * c) ^ 2)
      rw [zero_add] at hsum
      exact hsum.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm ↦ by
        dsimp only; rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero 2 hm.ne'), sub_add_cancel])
    have hsqrt_num : Tendsto (fun m : ℝ ↦ m * Real.sqrt
        (condVarAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m))
        atTop (𝓝 (a + b + 2 * c)) := by
      have hs := hm_var_eq.sqrt; rw [Real.sqrt_sq hv.le] at hs
      exact hs.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm ↦ by
        dsimp only; rw [← Real.sqrt_sq hm.le, ← Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le])
    have hden_lim : Tendsto (fun m : ℝ ↦ Real.sqrt
        (condVarAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy m))
        atTop (𝓝 (Real.sqrt ((a * b - c ^ 2) / (a + b + 2 * c)))) := by
      have ht0 := (lemma_NN_6_var_goal ha hb hc).trans_tendsto
        (tendsto_zpow_atTop_zero (by omega : (-3 : ℤ) < 0))
      have h1 : Tendsto (fun m : ℝ ↦ (a * b - c ^ 2) / (a + b + 2 * c) +
          (a + c) ^ 2 / m ^ 2) atTop (𝓝 ((a * b - c ^ 2) / (a + b + 2 * c))) := by
        simpa only [add_zero] using
          tendsto_const_nhds.add (tendsto_const_div_pow_atTop (by omega : 0 < 2) ((a + c) ^ 2))
      exact (show Tendsto (condVarAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy)
        atTop (𝓝 ((a * b - c ^ 2) / (a + b + 2 * c))) by
          simpa only [sub_add_cancel, zero_add] using ht0.add h1).sqrt
    have hs_v : Real.sqrt (a + b + 2 * c) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    have hratio : Tendsto (fun m : ℝ ↦
        condCorrAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy gaussProxy m /
          ((a + c) * Real.sqrt (a + b + 2 * c) / (m * Real.sqrt (a * b - c ^ 2))))
        atTop (𝓝 1) := by
      have hden_ne : Real.sqrt ((a * b - c ^ 2) / (a + b + 2 * c)) ≠ 0 :=
        (Real.sqrt_pos.mpr (div_pos hdet hv)).ne'
      have hcomb := (hsqrt_num.const_mul (Real.sqrt (a * b - c ^ 2) /
          ((a + b + 2 * c) * Real.sqrt (a + b + 2 * c)))).div hden_lim hden_ne
      have hlim_eq : Real.sqrt (a * b - c ^ 2) / ((a + b + 2 * c) * Real.sqrt (a + b + 2 * c)) *
          (a + b + 2 * c) / Real.sqrt ((a * b - c ^ 2) / (a + b + 2 * c)) = 1 := by
        rw [Real.sqrt_div hdet.le, div_mul_eq_mul_div, div_div, div_eq_one_iff_eq
          (mul_ne_zero (mul_ne_zero hv.ne' hs_v) (div_ne_zero hden.ne' hs_v)),
          mul_assoc (a + b + 2 * c), mul_div_cancel₀ _ hs_v, mul_comm]
      rw [hlim_eq] at hcomb
      refine hcomb.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm ↦ ?_)
      simp only [Pi.div_apply]
      rw [condCorrAbove_gaussGoal_gaussProxy ha.le hb.le hsq hv m,
        ← condVarAbove_gaussGoal ha.le hb.le hsq hv m]
      field_simp [hm.ne', hv.ne', hden.ne', hs_v, hac0]
    have hequiv : condCorrAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy gaussProxy
        ~[atTop] fun m : ℝ ↦ (a + c) * Real.sqrt (a + b + 2 * c) /
          (m * Real.sqrt (a * b - c ^ 2)) := by
      rw [isEquivalent_iff_exists_eq_mul]
      exact ⟨fun m ↦ condCorrAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy gaussProxy
          m / ((a + c) * Real.sqrt (a + b + 2 * c) / (m * Real.sqrt (a * b - c ^ 2))), hratio,
        Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm ↦ (div_mul_cancel₀ _
          (div_ne_zero (mul_ne_zero hac0 hs_v) (mul_ne_zero hm.ne' hden.ne'))).symm⟩
    have htend0 : Tendsto (fun m : ℝ ↦
        (a + c) * Real.sqrt (a + b + 2 * c) / (m * Real.sqrt (a * b - c ^ 2))) atTop (𝓝 0) :=
      (tendsto_const_div_pow_atTop (by omega : 0 < 1)
        ((a + c) * Real.sqrt (a + b + 2 * c) / Real.sqrt (a * b - c ^ 2))).congr'
        (Eventually.of_forall fun m ↦ by dsimp only; rw [pow_one, div_div, mul_comm (Real.sqrt _)])
    exact ⟨hequiv, hequiv.symm.tendsto_nhds htend0⟩

/-- Degenerate rank-$1$ boundary case $c = \sqrt{ab}$: $\mathrm{Corr}(G, M \mid M > m) = 1$
identically for all $m \in \mathbb{R}$, so the correlation does not tend to $0$. -/
theorem not_tendsto_condCorrAbove_zero_of_corr_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ m : ℝ, condCorrAbove (bivariateGaussianMeasure a b (Real.sqrt (a * b)))
        gaussGoal gaussProxy gaussProxy m = 1) ∧
      ¬ Tendsto (condCorrAbove (bivariateGaussianMeasure a b (Real.sqrt (a * b)))
          gaussGoal gaussProxy gaussProxy) atTop (𝓝 0) := by
  set c : ℝ := Real.sqrt (a * b)
  have hcsq : c ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha.le hb.le)
  have hc0 : 0 < c := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hv : 0 < a + b + 2 * c := by linarith
  have hS : (covMatrix2 a b c).PosSemidef := posSemidef_covMatrix2 ha.le hb.le hcsq.le
  have _ : IsProbabilityMeasure (bivariateGaussianMeasure a b c) := by
    rw [bivariateGaussianMeasure_def]; infer_instance
  have hae : ∀ᵐ ω ∂(bivariateGaussianMeasure a b c),
      gaussProxy ω = (1 + c / a) * gaussGoal ω := by
    filter_upwards [ae_mem_affineRange_multivariateGaussian hS 0] with ω hω
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero,
      LinearMap.mem_range] at hω
    rcases hω with ⟨u, hu⟩
    have hcoord (i : Fin 2) : ω i = (covMatrix2 a b c).mulVec u i := by
      have h := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp) hu) i
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin] using h.symm
    have h0 := hcoord 0; have h1 := hcoord 1
    simp only [covMatrix2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    rw [gaussProxy_def, gaussGoal_def, h0, h1]
    have hba : a * b = c * c := by rw [← sq, hcsq]
    field_simp [ha.ne']; linear_combination u 1 * hba
  have hcond_all : ∀ m : ℝ, condCorrAbove (bivariateGaussianMeasure a b c)
      gaussGoal gaussProxy gaussProxy m = 1 := by
    intro m
    have hae_cond : ∀ᵐ ω ∂(condMeasureAbove (bivariateGaussianMeasure a b c) gaussProxy m),
        gaussProxy ω = (1 + c / a) * gaussGoal ω := by
      rw [condMeasureAbove_def]; exact cond_absolutelyContinuous hae
    have hm_ne : bivariateGaussianMeasure a b c {ω | m < gaussProxy ω} ≠ 0 := fun h0 ↦
      (gaussianQ_pos _).ne' (by
        have hr : (bivariateGaussianMeasure a b c).real {ω | m < gaussProxy ω} = 0 := by
          rw [Measure.real_def, h0, ENNReal.toReal_zero]
        rwa [probReal_gaussProxy_gt ha.le hb.le hcsq.le hv m] at hr)
    have _ : IsProbabilityMeasure (condMeasureAbove (bivariateGaussianMeasure a b c)
        gaussProxy m) := isProbabilityMeasure_condMeasureAbove hm_ne
    have hG_mem : MemLp gaussGoal 2
        (condMeasureAbove (bivariateGaussianMeasure a b c) gaussProxy m) := by
      have h0 : HasGaussianLaw id (bivariateGaussianMeasure a b c) := by
        rw [bivariateGaussianMeasure_def]; exact IsGaussian.hasGaussianLaw_id
      rw [condMeasureAbove_def, ProbabilityTheory.cond]
      exact ((h0.map_fun (EuclideanSpace.proj (𝕜 := ℝ) 0)).memLp_two.restrict _).smul_measure
        (ENNReal.inv_ne_top.mpr hm_ne)
    have hvarM_pos := condVarAbove_gaussProxy_pos ha.le hb.le hcsq.le hv m
    have hvarG_pos : 0 < Var[gaussGoal;
        condMeasureAbove (bivariateGaussianMeasure a b c) gaussProxy m] := by
      have hvar_eq : Var[gaussProxy;
          condMeasureAbove (bivariateGaussianMeasure a b c) gaussProxy m] =
          (1 + c / a) ^ 2 * Var[gaussGoal;
            condMeasureAbove (bivariateGaussianMeasure a b c) gaussProxy m] := by
        rw [variance_congr hae_cond, show (fun ω ↦ (1 + c / a) * gaussGoal ω) =
            (1 + c / a) • gaussGoal from rfl, variance_smul]
      rw [condVarAbove_def, ← condMeasureAbove_def] at hvarM_pos
      nlinarith [sq_pos_of_ne_zero (by positivity : 1 + c / a ≠ 0)]
    have haff := pearsonCorr_affine_pos hG_mem hG_mem zero_lt_one (by positivity : 0 < 1 + c / a)
      0 0
    rw [pearsonCorr_self hG_mem hvarG_pos] at haff; simp only [one_mul, add_zero] at haff
    rw [condCorrAbove_def, ← condMeasureAbove_def,
      pearsonCorr_congr EventuallyEq.rfl hae_cond, haff]
  exact ⟨hcond_all, fun ht ↦ one_ne_zero
    (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) (ht.congr hcond_all))⟩

/-- Benign Goodhart (`results.tex:14-17, 139, 161`): whenever $0 < b < a$ and $|c| < \sqrt{ab}$,
`BenignGoodhart` holds and `WeakGoodhart` fails. -/
theorem benignGoodhart_bivariateGaussian {a b c : ℝ} (hb : 0 < b) (hba : b < a)
    (hc : |c| < Real.sqrt (a * b)) :
    BenignGoodhart (bivariateGaussianMeasure a b c) gaussGoal gaussProxy ∧
      ¬ WeakGoodhart (bivariateGaussianMeasure a b c) gaussGoal gaussProxy := by
  have ha : 0 < a := hb.trans hba
  have hsq : c ^ 2 ≤ a * b := (sq_lt_mul ha hb hc).le
  have hGtop := rightEndpoint_map_gaussGoal ha hb.le hsq
  have hMtop := rightEndpoint_map_gaussProxy ha.le hb.le hsq (v_pos ha hb hc)
  have hbg : BenignGoodhart (bivariateGaussianMeasure a b c) gaussGoal gaussProxy := by
    rw [benignGoodhart_iff, rightEndpointLeftFilter_of_eq_top hMtop, hGtop]
    exact ⟨(thm_corr_normal ha hb hc).2, EReal.tendsto_nhds_top_iff_real.mpr fun x ↦
      ((lemma_esp_G_normal hb hba hc).2.eventually_gt_atTop x).mono fun _ hm ↦
        EReal.coe_lt_coe_iff.mpr hm⟩
  exact ⟨hbg, hbg.not_weakGoodhart_of_rightEndpoint_eq_top hGtop⟩

/-- Asymptotic slope $\frac{a+c}{a+b+2c}$ of $\mathbb{E}[G \mid M > m] / m$ (`results.tex:143`,
`tab:summary` row 1). -/
@[expose] def gaussGoalSlope (a b c : ℝ) : ℝ := (a + c) / (a + b + 2 * c)

/-- Unfolding formula for `gaussGoalSlope`. -/
theorem gaussGoalSlope_def (a b c : ℝ) :
    gaussGoalSlope a b c = (a + c) / (a + b + 2 * c) := rfl

/-- Strict antitonicity of $c \mapsto \frac{a+c}{a+b+2c}$ on $(-\sqrt{ab}, \sqrt{ab})$ when
$0 < b < a$ (`results.tex:158`, `tab:summary` row 1). -/
theorem strictAntiOn_gaussGoalSlope {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    StrictAntiOn (gaussGoalSlope a b) (Set.Ioo (-Real.sqrt (a * b)) (Real.sqrt (a * b))) := by
  have ha : 0 < a := hb.trans hba
  intro c₁ hc₁ c₂ hc₂ hlt
  have hv₁ : 0 < a + b + 2 * c₁ := v_pos ha hb (abs_lt.mpr hc₁)
  have hv₂ : 0 < a + b + 2 * c₂ := v_pos ha hb (abs_lt.mpr hc₂)
  rw [gaussGoalSlope_def, gaussGoalSlope_def, div_lt_div_iff₀ hv₂ hv₁]; nlinarith

/-- Negative covariance increases the asymptotic goal slope compared to $c = 0$
(`tab:summary` row 1, `c < 0`). -/
theorem gaussGoalSlope_zero_lt {a b c : ℝ} (hb : 0 < b) (hba : b < a)
    (hlo : -Real.sqrt (a * b) < c) (hc0 : c < 0) :
    gaussGoalSlope a b 0 < gaussGoalSlope a b c :=
  have hs := Real.sqrt_pos.mpr (mul_pos (hb.trans hba) hb)
  strictAntiOn_gaussGoalSlope hb hba ⟨hlo, hc0.trans hs⟩ ⟨neg_lt_zero.mpr hs, hs⟩ hc0

/-- Positive covariance decreases the asymptotic goal slope compared to $c = 0$
(`tab:summary` row 1, `c > 0`). -/
theorem gaussGoalSlope_lt_zero {a b c : ℝ} (hb : 0 < b) (hba : b < a)
    (hc0 : 0 < c) (hhi : c < Real.sqrt (a * b)) :
    gaussGoalSlope a b c < gaussGoalSlope a b 0 :=
  have hs := Real.sqrt_pos.mpr (mul_pos (hb.trans hba) hb)
  strictAntiOn_gaussGoalSlope hb hba ⟨neg_lt_zero.mpr hs, hs⟩
    ⟨(neg_lt_zero.mpr hs).trans hc0, hhi⟩ hc0

/-- Leading correlation coefficient $\frac{(a+c)\sqrt{a+b+2c}}{\sqrt{ab-c^2}}$ in
Theorem 4.2 (`results.tex:167`, `fig:coefficient_correlation`). -/
@[expose] def gaussCorrCoeff (a b c : ℝ) : ℝ :=
  (a + c) * Real.sqrt (a + b + 2 * c) / Real.sqrt (a * b - c ^ 2)

/-- Unfolding formula for `gaussCorrCoeff`. -/
theorem gaussCorrCoeff_def (a b c : ℝ) :
    gaussCorrCoeff a b c = (a + c) * Real.sqrt (a + b + 2 * c) / Real.sqrt (a * b - c ^ 2) := rfl

/-- Derivative at $c = 0$ of $c \mapsto \frac{(a+c)\sqrt{a+b+2c}}{\sqrt{ab-c^2}}$
(`results.tex:18, 193`, `tab:summary` row 2). -/
theorem hasDerivAt_gaussCorrCoeff_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (gaussCorrCoeff a b) ((2 * a + b) / Real.sqrt (a * b * (a + b))) 0 := by
  have hab : 0 < a + b := add_pos ha hb
  have hab_mul : 0 < a * b := mul_pos ha hb
  have hsab : 0 < Real.sqrt (a + b) := Real.sqrt_pos.mpr hab
  have hsab_mul : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr hab_mul
  have hd2 : HasDerivAt (fun c : ℝ ↦ Real.sqrt (a + b + 2 * c)) (1 / Real.sqrt (a + b)) 0 := by
    refine (((by simpa using ((hasDerivAt_id 0).const_mul 2).const_add (a + b)) :
      HasDerivAt (fun c : ℝ ↦ a + b + 2 * c) 2 0).sqrt (by simpa using hab.ne')).congr_deriv ?_
    simp only [mul_zero, add_zero, one_div]; rw [div_mul_cancel_left₀ two_ne_zero]
  have hd_num : HasDerivAt (fun c : ℝ ↦ (a + c) * Real.sqrt (a + b + 2 * c))
      ((2 * a + b) / Real.sqrt (a + b)) 0 := by
    refine (((hasDerivAt_id 0).const_add a).mul hd2).congr_deriv ?_
    simp only [add_zero, mul_zero, one_mul, id_eq]
    field_simp [hsab.ne']; rw [Real.sq_sqrt hab.le]; ring
  have hd_den : HasDerivAt (fun c : ℝ ↦ Real.sqrt (a * b - c ^ 2)) 0 0 :=
    by simpa using ((by simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_sub (a * b) :
      HasDerivAt (fun c : ℝ ↦ a * b - c ^ 2) 0 0)).sqrt (by simpa using hab_mul.ne')
  refine (hd_num.div hd_den (by simpa using hsab_mul.ne')).congr_deriv ?_
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  rw [Real.sqrt_mul hab_mul.le]; field_simp [hsab.ne', hsab_mul.ne']

/-- Positivity of the derivative of `gaussCorrCoeff` at $c = 0$ (`tab:summary` row 2). -/
theorem deriv_gaussCorrCoeff_zero_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < deriv (gaussCorrCoeff a b) 0 := by
  rw [(hasDerivAt_gaussCorrCoeff_zero ha hb).deriv]; positivity

/-- Near the degenerate boundary $c \to \sqrt{ab}^-$, for any fixed threshold $m \in \mathbb{R}$,
$\mathrm{Corr}(G, M \mid M > m) \to 1$ (`results.tex:18, 194`). -/
theorem tendsto_condCorrAbove_one_nhdsLT_sqrt_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℝ) :
    Tendsto (fun c : ℝ ↦
        condCorrAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy gaussProxy m)
      (𝓝[<] (Real.sqrt (a * b))) (𝓝 1) := by
  set c₀ : ℝ := Real.sqrt (a * b)
  set v₀ : ℝ := a + b + 2 * c₀
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hv₀_pos : 0 < v₀ := by positivity
  have hs₀_pos : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hv₀_pos
  have hid : Tendsto (fun c : ℝ ↦ c) (𝓝[<] c₀) (𝓝 c₀) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hv_tend : Tendsto (fun c : ℝ ↦ a + b + 2 * c) (𝓝[<] c₀) (𝓝 v₀) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hid)
  set V₀ : ℝ := v₀ * (1 + (m / Real.sqrt v₀) * (millsRatio (m / Real.sqrt v₀))⁻¹ -
    (millsRatio (m / Real.sqrt v₀))⁻¹ ^ 2)
  have hvarM_lim : Tendsto (fun c : ℝ ↦
      condVarAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m) (𝓝[<] c₀) (𝓝 V₀) := by
    have hz : Tendsto (fun v : ℝ ↦ m / Real.sqrt v) (𝓝 v₀) (𝓝 (m / Real.sqrt v₀)) :=
      tendsto_const_nhds.div Real.continuous_sqrt.continuousAt.tendsto hs₀_pos.ne'
    have hmills : Tendsto (fun v : ℝ ↦ (millsRatio (m / Real.sqrt v))⁻¹) (𝓝 v₀)
        (𝓝 (millsRatio (m / Real.sqrt v₀))⁻¹) :=
      (continuous_millsRatio.continuousAt.tendsto.comp hz).inv₀ (millsRatio_ne_zero _)
    refine ((tendsto_id.mul ((tendsto_const_nhds.add (hz.mul hmills)).sub (hmills.pow 2))).comp
      hv_tend).congr' (Eventually.mono (Ioo_mem_nhdsLT hc₀_pos) fun c ⟨_, hc_lt⟩ ↦ ?_)
    have hc_abs : |c| < Real.sqrt (a * b) := abs_lt.mpr ⟨by linarith, hc_lt⟩
    exact (condVarAbove_gaussProxy ha.le hb.le (sq_lt_mul ha hb hc_abs).le
      (v_pos ha hb hc_abs) m).symm
  have hV₀_pos : 0 < V₀ := mul_pos hv₀_pos (one_add_mul_inv_millsRatio_sub_sq_pos _)
  have hac_v_tend : Tendsto (fun c : ℝ ↦ (a + c) / (a + b + 2 * c)) (𝓝[<] c₀)
      (𝓝 ((a + c₀) / v₀)) := ((tendsto_const_nhds (x := a)).add hid).div hv_tend hv₀_pos.ne'
  have hp_pos : 0 < (a + c₀) / v₀ := div_pos (add_pos ha hc₀_pos) hv₀_pos
  have hdet_tend : Tendsto (fun c : ℝ ↦ (a * b - c ^ 2) / (a + b + 2 * c)) (𝓝[<] c₀) (𝓝 0) := by
    have hnum0 := (tendsto_const_nhds (x := a * b)).sub (hid.pow 2)
    rw [Real.sq_sqrt (mul_nonneg ha.le hb.le), sub_self] at hnum0
    have hd := hnum0.div hv_tend hv₀_pos.ne'; rw [zero_div] at hd; exact hd
  have hden_tend : Tendsto (fun c : ℝ ↦ Real.sqrt ((a * b - c ^ 2) / (a + b + 2 * c) +
      ((a + c) / (a + b + 2 * c)) ^ 2 *
        condVarAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m))
      (𝓝[<] c₀) (𝓝 ((a + c₀) / v₀ * Real.sqrt V₀)) := by
    have hinside := hdet_tend.add ((hac_v_tend.pow 2).mul hvarM_lim)
    rw [zero_add] at hinside
    have hsqrt := hinside.sqrt
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp_pos.le] at hsqrt
  have hL_pos : (a + c₀) / v₀ * Real.sqrt V₀ ≠ 0 := (mul_pos hp_pos (Real.sqrt_pos.mpr hV₀_pos)).ne'
  have hdiv := (hac_v_tend.mul hvarM_lim.sqrt).div hden_tend hL_pos
  rw [div_self hL_pos] at hdiv
  refine hdiv.congr' (Eventually.mono (Ioo_mem_nhdsLT hc₀_pos) fun c ⟨_, hc_lt⟩ ↦ ?_)
  have hc_abs : |c| < Real.sqrt (a * b) := abs_lt.mpr ⟨by linarith, hc_lt⟩
  exact (condCorrAbove_gaussGoal_gaussProxy ha.le hb.le (sq_lt_mul ha hb hc_abs).le
    (v_pos ha hb hc_abs) m).symm

/-- For all $a, b > 0$, threshold $m \in \mathbb{R}$, and tolerance $\varepsilon > 0$, there
exists $|c| < \sqrt{ab}$ with $\mathrm{Corr}(G, M \mid M > m) > 1 - \varepsilon$
(`results.tex:194`). -/
theorem exists_condCorrAbove_near_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, |c| < Real.sqrt (a * b) ∧
      1 - ε < condCorrAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy gaussProxy m := by
  have hev1 := (tendsto_condCorrAbove_one_nhdsLT_sqrt_mul ha hb m).eventually
    (Ioi_mem_nhds (by linarith : 1 - ε < 1))
  have hev2 := Ioo_mem_nhdsLT (Real.sqrt_pos.mpr (mul_pos ha hb))
  obtain ⟨c, h1, ⟨_, hclt⟩⟩ := (hev1.and hev2).exists
  exact ⟨c, abs_lt.mpr ⟨by linarith [Real.sqrt_pos.mpr (mul_pos ha hb)], hclt⟩, h1⟩

end MainTheorems

end Papers.arxiv_2505_23445

end
