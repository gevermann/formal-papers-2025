module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Barrera, Michael A. Högele,
   Pauliina Ilmonen, Lauri Viitasaari, "Cut-off phenomenon and asymptotic mixing for
   multivariate general linear processes", arXiv:2502.07911, https://arxiv.org/abs/2502.07911v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Papers.arxiv_2502_07911.Defs
public import Papers.arxiv_2502_07911.DistanceProperties

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Univariate Fractional Ornstein–Uhlenbeck Process: Ergodicity, Cut-Off, and Sample Average

This module formalizes the univariate fractional Ornstein–Uhlenbeck (fOU) theory and empirical
sample-mean application of `arXiv:2502.07911v1` under standard Lean axioms on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers (`ProbabilityTheory.IsFractionalBrownianMotion`,
`ProbabilityTheory.gaussianReal`, `ProbabilityTheory.probTvDist`, and `TauCeti.wassersteinEDist`).

## Main declarations (`foup_arxiv.tex`)

- **Pathwise ODE (`\label{modelo}`, L170–187)**: `fouProcess_zero`, `fouProcess_integral_eq`.
- **Moments & ergodicity (`\label{lem:ergasymp}`, L207–234)**:
  `fouStationaryVar_pos`, `fouStationaryVar_eq_integral`, `fouAutocovariance_zero`,
  `fouStationaryVar_half`, `fouAutocovariance_half`, `tendsto_rpow_mul_fouAutocovariance_atTop`,
  `tendsto_fouAutocovariance_atTop_zero`, `tendsto_fouVariance_atTop`, `fouVariance_nonneg`,
  `fouVariance_pos`, `hasLaw_fouPathwiseConv`, `map_fouProcess_eq_gaussianReal`,
  `fou_ergodicity_tv`, `fou_ergodicity_wasserstein`.
- **TV & Wasserstein-$p$ cut-off (`\label{th:tv}`, L243–395)**:
  `fouTvCutoffCurve_eq_erf`, `fouTvCutoffCurve_eq_integral`, `fou_cutoff_tv`,
  `hasProfileCutoff_fouTv`, `fouWpCutoffCurve_eq_exp_mul_abs`, `fou_cutoff_wasserstein`,
  `fou_cutoff_wasserstein_limits`, `hasProfileCutoff_fouWp`.
- **Empirical sample mean & non-vacuity (Subsection 4.3, L687–706)**: `fouSampleAverage`,
  `fbmNormalizedSum`, `baseCutoffTime_one_div_sqrt`,
  `fouSampleAverage_eq_fouProcess_of_continuous`, `isFractionalBrownianMotion_fbmNormalizedSum`,
  `fouSampleAverage_ae_eq_fouProcess`, `map_fouSampleAverage_eq`, `fouSampleAverage_cutoff_tv`,
  `fouSampleAverage_cutoff_wasserstein`, `exists_fou_profileCutoff_tv_and_wasserstein`.
- **Source erratum**: In `\label{lem:ergasymp}` (L226), `fouLimitLaw` uses the variance
  $\varepsilon^2 \mathcal{R}_{U^H}(0)$ (matching L306, L385) rather than $\mathcal{R}_{U^H}(0)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07911

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Pathwise Integral Equation (Variation of Constants) -/

/-- Initial condition $X^{\varepsilon,H}_0(x) = x$ whenever the driving path starts at $0$. -/
theorem fouProcess_zero {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hB0 : B 0 ω = 0) (lam ε x : ℝ) :
    fouProcess lam ε B x 0 ω = x := by
  rw [fouProcess_def, fouMean_zero_time, fouPathwiseConv_zero, hB0, mul_zero, add_zero]

private lemma integral_exp_neg_mul_eq (lam t : ℝ) :
    lam * (∫ s in (0 : ℝ)..t, Real.exp (-lam * s)) = 1 - Real.exp (-lam * t) := by
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ (show HasDerivAt (fun u : ℝ ↦ -lam * u) (-lam) s by
      simpa using (hasDerivAt_id s).const_mul (-lam)).exp.neg.congr_deriv (by ring))
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp [Real.exp_zero]; ring

/-- Pathwise variation-of-constants equation $X^{\varepsilon,H}_t(x) = x - \lambda \int_0^t
X^{\varepsilon,H}_s(x)\,\mathrm{d}s + \varepsilon B^H_t$ (`foup_arxiv.tex`). -/
theorem fouProcess_integral_eq {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB_cont : Continuous (B · ω)) (lam ε x t : ℝ) : fouProcess lam ε B x t ω =
      x - lam * (∫ s in (0 : ℝ)..t, fouProcess lam ε B x s ω) + ε * B (Real.toNNReal t) ω := by
  let b : ℝ → ℝ := fun u ↦ B (Real.toNNReal u) ω
  have hb_cont : Continuous b := hB_cont.comp continuous_real_toNNReal
  let g : ℝ → ℝ := fun u ↦ Real.exp (lam * u) * b u
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hb_cont
  let F : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, g u
  let Y : ℝ → ℝ := fun s ↦ Real.exp (-lam * s) * F s
  have hY_eq (s : ℝ) : (∫ u in (0 : ℝ)..s, Real.exp (-lam * (s - u)) * b u) = Y s := by
    rw [show (fun u ↦ Real.exp (-lam * (s - u)) * b u) = fun u ↦ Real.exp (-lam * s) * g u from
      funext fun u ↦ by dsimp only [g]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring,
      intervalIntegral.integral_const_mul]
  have hconv_eq (s : ℝ) : fouPathwiseConv lam B s ω = b s - lam * Y s := by
    rw [fouPathwiseConv_def, hY_eq]
  have hY_deriv (s : ℝ) : HasDerivAt Y (fouPathwiseConv lam B s ω) s := by
    have hF : HasDerivAt F (g s) s := intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 s) (hg_cont.stronglyMeasurableAtFilter volume (𝓝 s))
      hg_cont.continuousAt
    have hexp : HasDerivAt (fun u ↦ Real.exp (-lam * u)) (-lam * Real.exp (-lam * s)) s :=
      (show HasDerivAt (fun u : ℝ ↦ -lam * u) (-lam) s by
        simpa using (hasDerivAt_id s).const_mul (-lam)).exp.congr_deriv (by ring)
    rw [hconv_eq s]; refine (hexp.mul hF).congr_deriv ?_; dsimp only [Y, g]
    rw [show -lam * Real.exp (-lam * s) * F s + Real.exp (-lam * s) * (Real.exp (lam * s) * b s) =
        (Real.exp (-lam * s) * Real.exp (lam * s)) * b s - lam * (Real.exp (-lam * s) * F s) by
      ring, ← Real.exp_add]; simp
  have hconv_cont : Continuous (fun s ↦ fouPathwiseConv lam B s ω) := by
    simp_rw [hconv_eq]; exact hb_cont.sub (continuous_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (intervalIntegral.continuous_primitive hg_cont.intervalIntegrable 0)))
  have hint_conv : (∫ s in (0 : ℝ)..t, fouPathwiseConv lam B s ω) = Y t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hY_deriv s)
      (hconv_cont.intervalIntegrable 0 t)]; simp [Y, F]
  have hproc_int : (∫ s in (0 : ℝ)..t, fouProcess lam ε B x s ω) =
      (∫ s in (0 : ℝ)..t, Real.exp (-lam * s)) * x +
        ε * ∫ s in (0 : ℝ)..t, fouPathwiseConv lam B s ω := by
    simp_rw [fouProcess_def]; rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by rw [funext fun s ↦ fouMean_def lam s x]; fun_prop) 0 t)
      ((hconv_cont.const_mul ε).intervalIntegrable 0 t), intervalIntegral.integral_const_mul]
    simp_rw [fouMean_def]; rw [intervalIntegral.integral_mul_const]
  rw [hproc_int, hint_conv, fouProcess_def, fouMean_def, hconv_eq t,
    show Real.exp (-lam * t) * x + ε * (b t - lam * Y t) =
      x - (1 - Real.exp (-lam * t)) * x + ε * b t - ε * (lam * Y t) by ring,
    ← integral_exp_neg_mul_eq lam t]; ring

/-! ### 2. Stationary Variance, Autocovariance, and Asymptotics -/

private lemma integral_Ioi_zero_add_left (g : ℝ → ℝ) (t : ℝ) :
    (∫ w in Ioi (0 : ℝ), g (t + w)) = ∫ u in Ioi t, g u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self (fun u ↦ (Ioi t).indicator g u) t]
  congr 1; ext w; by_cases hw : 0 < w <;> simp [Set.indicator, hw]

/-- Strict positivity $\mathcal{R}_{U^H}(0) > 0$ of the stationary fOU variance. -/
theorem fouStationaryVar_pos {lam H : ℝ} (hlam : 0 < lam) (hH0 : 0 < H) :
    0 < fouStationaryVar lam H := by
  rw [fouStationaryVar_def]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hlam _) (Real.Gamma_pos_of_pos (by positivity)))
    two_pos

/-- Gamma-integral formula $\frac{\lambda}{2} \int_0^\infty e^{-\lambda s} s^{2H}\,\mathrm{d}s =
\mathcal{R}_{U^H}(0)$ (`foup_arxiv.tex`). -/
theorem fouStationaryVar_eq_integral {lam H : ℝ} (hlam : 0 < lam) (hH0 : 0 < H) :
    (lam / 2) * (∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * s ^ (2 * H)) =
      fouStationaryVar lam H := by
  rw [show (fun s : ℝ ↦ Real.exp (-lam * s) * s ^ (2 * H)) =
      fun s : ℝ ↦ s ^ ((2 * H + 1) - 1) * Real.exp (-(lam * s)) from funext fun s ↦ by
        rw [neg_mul, add_sub_cancel_right, mul_comm],
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hlam, fouStationaryVar_def,
    one_div, Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le]
  have hpow : lam * lam ^ (-(2 * H + 1)) = lam ^ (-2 * H) := by
    nth_rw 1 [← Real.rpow_one lam]; rw [← Real.rpow_add hlam]; congr 1; ring
  rw [show (lam / 2) * (lam ^ (-(2 * H + 1)) * Real.Gamma (2 * H + 1)) =
      (lam * lam ^ (-(2 * H + 1))) * Real.Gamma (2 * H + 1) / 2 by ring, hpow]

/-- At lag $t = 0$, $\mathcal{R}_{U^H}(0)$ coincides with `fouStationaryVar lam H`. -/
theorem fouAutocovariance_zero {lam H : ℝ} (hlam : 0 < lam) (hH0 : 0 < H) :
    fouAutocovariance lam H 0 = fouStationaryVar lam H := by
  rw [fouAutocovariance_def, ← fouStationaryVar_eq_integral hlam hH0,
    setIntegral_congr_fun measurableSet_Ioi
      (g := fun w ↦ 2 * (Real.exp (-lam * w) * w ^ (2 * H))) fun w (hw : 0 < w) ↦ by
        dsimp only; rw [zero_add, zero_sub, abs_neg, abs_of_pos hw, abs_zero,
          Real.zero_rpow (by positivity)]; ring,
    integral_const_mul]; ring

/-- At $H = 1 / 2$, $\mathcal{R}_{U^{1/2}}(0) = \frac{1}{2\lambda}$. -/
theorem fouStationaryVar_half {lam : ℝ} (hlam : 0 < lam) :
    fouStationaryVar lam (1 / 2) = 1 / (2 * lam) := by
  rw [fouStationaryVar_def, show -2 * (1 / 2 : ℝ) = -1 by norm_num,
    show 2 * (1 / 2 : ℝ) + 1 = 2 by norm_num, Real.rpow_neg_one,
    show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  field_simp [hlam.ne']

/-- For $t \ge 0$, $\mathcal{R}_{U^{1/2}}(t) = \mathcal{R}_{U^{1/2}}(0) e^{-\lambda t}$. -/
theorem fouAutocovariance_half {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    fouAutocovariance lam (1 / 2) t = fouStationaryVar lam (1 / 2) * Real.exp (-lam * t) := by
  rw [fouAutocovariance_def, fouStationaryVar_half hlam]
  have hcongr : EqOn (fun w : ℝ ↦ Real.exp (-lam * w) *
        (|t + w| ^ (2 * (1 / 2 : ℝ)) + |t - w| ^ (2 * (1 / 2 : ℝ)) - 2 * |t| ^ (2 * (1 / 2 : ℝ))))
      (fun w : ℝ ↦ (Ioi t).indicator (fun u ↦ 2 * (Real.exp (-lam * u) * (u - t))) w) (Ioi 0) :=
    fun w (hw : 0 < w) ↦ by
      dsimp only; rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one,
        Real.rpow_one, abs_of_pos (by linarith), abs_of_nonneg ht]
      rcases le_or_gt w t with hwt | htw
      · rw [abs_of_nonneg (sub_nonneg.mpr hwt), indicator_of_notMem (not_lt.mpr hwt)]; ring
      · rw [abs_of_neg (sub_neg.mpr htw), indicator_of_mem htw]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioi,
    inter_eq_self_of_subset_right (Ioi_subset_Ioi ht), ← integral_Ioi_zero_add_left,
    show (fun w : ℝ ↦ 2 * (Real.exp (-lam * (t + w)) * (t + w - t))) =
      fun w : ℝ ↦ 2 * Real.exp (-lam * t) * (w ^ ((2 : ℝ) - 1) * Real.exp (-(lam * w))) from
        funext fun w ↦ by
          rw [show -lam * (t + w) = -lam * t + -(lam * w) by ring, Real.exp_add,
            add_sub_cancel_left, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; ring,
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi two_pos hlam,
    show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
    one_div, Real.inv_rpow hlam.le, Real.rpow_add hlam, Real.rpow_one]
  field_simp [hlam.ne']; ring

/-- Second-difference kernel $\phi_H(u) = ((1 + u)^{2H} + |1 - u|^{2H} - 2) / u^2$ ($u > 0$). -/
private def fbmSecondDiffKernel (H u : ℝ) : ℝ :=
  ((1 + u) ^ (2 * H) + |1 - u| ^ (2 * H) - 2) / u ^ 2

private lemma tendsto_fbmSecondDiffKernel_nhdsWithin_zero (H : ℝ) :
    Tendsto (fbmSecondDiffKernel H) (𝓝[>] (0 : ℝ)) (𝓝 (2 * H * (2 * H - 1))) := by
  set α : ℝ := 2 * H
  let g : ℝ → ℝ := fun s ↦ α * (1 + s) ^ (α - 1) - α * (1 - s) ^ (α - 1)
  have hg_deriv : HasDerivAt g (2 * α * (α - 1)) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).const_add 1).rpow_const (p := α - 1)
      (Or.inl (by norm_num))).const_mul α |>.fun_sub <|
      (((hasDerivAt_const (0 : ℝ) 1).fun_sub (hasDerivAt_id' 0)).rpow_const (p := α - 1)
        (Or.inl (by norm_num))).const_mul α).congr_deriv (by simp; ring)
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hg_deriv.tendsto_slope_zero_right (ε / 2) (half_pos hε)
  refine ⟨min (1 / 2) (δ / 2), lt_min (by norm_num) (half_pos hδ_pos), fun u hu0 hu_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hu0] at hu_dist
  have hu_half : u < 1 / 2 := lt_of_lt_of_le hu_dist (min_le_left _ _)
  have hu_δ : u < δ := lt_of_lt_of_le hu_dist ((min_le_right _ _).trans (half_le_self hδ_pos.le))
  have hg_cont : ContinuousOn g (uIcc 0 u) := fun s hs ↦ by
    rw [uIcc_of_le hu0.le] at hs
    have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
    have hs2 : 1 - s ≠ 0 := by linarith [hs.2]
    exact ContinuousAt.continuousWithinAt <|
      (continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (Or.inl hs1)).comp
        (continuousAt_const.add continuousAt_id))).sub
      (continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (Or.inl hs2)).comp
        (continuousAt_const.sub continuousAt_id)))
  have h1 : (1 + u) ^ α + (1 - u) ^ α - 2 = ∫ s in (0 : ℝ)..u, g s := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) u, HasDerivAt (fun y ↦ (1 + y) ^ α + (1 - y) ^ α) (g s) s :=
      fun s hs ↦ by
        rw [uIcc_of_le hu0.le] at hs
        have ha : HasDerivAt (fun y ↦ (1 + y) ^ α) (α * (1 + s) ^ (α - 1)) s :=
          (((hasDerivAt_id' s).const_add 1).rpow_const (p := α)
            (Or.inl (by linarith [hs.1]))).congr_deriv (by ring)
        have hb : HasDerivAt (fun y ↦ (1 - y) ^ α) (-(α * (1 - s) ^ (α - 1))) s :=
          (((hasDerivAt_const s 1).fun_sub (hasDerivAt_id' s)).rpow_const (p := α)
            (Or.inl (by linarith [hs.2]))).congr_deriv (by ring)
        exact (ha.fun_add hb).congr_deriv (by dsimp [g]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg_cont.intervalIntegrable]; simp; ring
  have hu2_int : (∫ s in (0 : ℝ)..u, (2 * s)) = u ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
      (Continuous.intervalIntegrable (by fun_prop) 0 u)]; ring
  have hker : fbmSecondDiffKernel H u - α * (α - 1) =
      (∫ s in (0 : ℝ)..u, (g s - α * (α - 1) * (2 * s))) / u ^ 2 := by
    rw [fbmSecondDiffKernel, abs_of_pos (by linarith)]
    change (((1 + u) ^ α + (1 - u) ^ α - 2) / u ^ 2) - α * (α - 1) = _
    rw [div_sub' (pow_ne_zero 2 hu0.ne'), ← hu2_int, h1,
      mul_comm (∫ s in (0 : ℝ)..u, 2 * s) (α * (α - 1)), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hg_cont.intervalIntegrable
        (Continuous.intervalIntegrable (by fun_prop) 0 u)]
  have hpt (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) u) :
      ‖g s - α * (α - 1) * (2 * s)‖ ≤ (ε / 2) * (2 * s) := by
    have hd := hδ hs.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2])
    rw [zero_add, show g 0 = 0 by simp [g], sub_zero, smul_eq_mul, Real.dist_eq] at hd
    have hmul := mul_le_mul_of_nonneg_left hd.le hs.1.le
    have hrew : s * |s⁻¹ * g s - 2 * α * (α - 1)| = |g s - α * (α - 1) * (2 * s)| := by
      nth_rw 1 [← abs_of_pos hs.1]; rw [← abs_mul]; congr 1; field_simp [hs.1.ne']
    rw [Real.norm_eq_abs, ← hrew]; nlinarith [hs.1, hε]
  have houter := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hu0.le
    (Eventually.of_forall hpt) (Continuous.intervalIntegrable (by fun_prop) 0 u)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, hu2_int] at houter
  rw [Real.dist_eq]; change |fbmSecondDiffKernel H u - α * (α - 1)| < ε
  rw [hker, abs_div, abs_of_pos (sq_pos_of_pos hu0)]
  exact ((div_le_div_of_nonneg_right houter (sq_nonneg u)).trans_eq
    (mul_div_cancel_right₀ (ε / 2) (pow_ne_zero 2 hu0.ne'))).trans_lt (half_lt_self hε)

private lemma exists_bound_fbmSecondDiffKernel {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    ∃ M > 0, ∀ u > 0, |fbmSecondDiffKernel H u| ≤ M := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_fbmSecondDiffKernel_nhdsWithin_zero H) 1 zero_lt_one
  set η : ℝ := min δ (1 / 2); have hη : 0 < η := lt_min hδ_pos (by norm_num)
  set M₁ : ℝ := 1 + |2 * H * (2 * H - 1)|
  set M₂ : ℝ := 2 * (1 + 1 / η) ^ (2 * H) * η ^ (2 * H - 2) + 2 / η ^ 2
  refine ⟨max M₁ M₂ + 1, by positivity, fun u hu ↦ ?_⟩
  rcases lt_or_ge u η with hu_lt | hu_ge
  · have hdist := hδ hu (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu]; exact lt_of_lt_of_le hu_lt (min_le_left _ _))
    rw [Real.dist_eq] at hdist
    have htri := abs_sub_abs_le_abs_sub (fbmSecondDiffKernel H u) (2 * H * (2 * H - 1))
    exact (by linarith : |fbmSecondDiffKernel H u| ≤ M₁).trans
      ((le_max_left M₁ M₂).trans (by linarith))
  · have h1u : 1 + u ≤ (1 + 1 / η) * u := by
      have : 1 ≤ (1 / η) * u := by rw [one_div, inv_mul_eq_div, one_le_div hη]; exact hu_ge
      linarith
    have hpow1 : (1 + u) ^ (2 * H) ≤ (1 + 1 / η) ^ (2 * H) * u ^ (2 * H) :=
      (Real.rpow_le_rpow (by positivity) h1u (by positivity)).trans_eq
        (Real.mul_rpow (by positivity) hu.le)
    have hpow2 : |1 - u| ^ (2 * H) ≤ (1 + u) ^ (2 * H) := Real.rpow_le_rpow (abs_nonneg _)
      ((abs_sub 1 u).trans_eq (by rw [abs_one, abs_of_pos hu])) (by positivity)
    have hu_exp : u ^ (2 * H) / u ^ 2 ≤ η ^ (2 * H - 2) := by
      rw [← Real.rpow_natCast u 2, Nat.cast_ofNat, ← Real.rpow_sub hu]
      exact Real.rpow_le_rpow_of_nonpos hη hu_ge (by linarith)
    have hu2_le : 2 / u ^ 2 ≤ 2 / η ^ 2 :=
      div_le_div_of_nonneg_left zero_le_two (sq_pos_of_pos hη) (pow_le_pow_left₀ hη.le hu_ge 2)
    have hnum : |(1 + u) ^ (2 * H) + |1 - u| ^ (2 * H) - 2| ≤
        2 * (1 + 1 / η) ^ (2 * H) * u ^ (2 * H) + 2 := by
      have htri1 := abs_sub ((1 + u) ^ (2 * H) + |1 - u| ^ (2 * H)) 2
      rw [abs_of_nonneg (show 0 ≤ (1 + u) ^ (2 * H) + |1 - u| ^ (2 * H) by positivity),
        show |(2 : ℝ)| = 2 by norm_num] at htri1; linarith
    rw [fbmSecondDiffKernel, abs_div, abs_of_pos (sq_pos_of_pos hu)]
    exact (((div_le_div_of_nonneg_right hnum (sq_nonneg u)).trans_eq (by ring)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hu_exp (by positivity)) hu2_le)).trans
      ((le_max_right M₁ M₂).trans (by linarith))

private lemma fbmSecondDiff_scaling {H t w : ℝ} (ht : 0 < t) (hw : 0 < w) :
    t ^ (2 - 2 * H) * (|t + w| ^ (2 * H) + |t - w| ^ (2 * H) - 2 * |t| ^ (2 * H)) =
      w ^ 2 * fbmSecondDiffKernel H (w / t) := by
  have htw1 : |t + w| = t * (1 + w / t) := by rw [abs_of_pos (by linarith)]; field_simp [ht.ne']
  have htw2 : |t - w| = t * |1 - w / t| := by
    rw [← show t * (1 - w / t) = t - w by field_simp [ht.ne'], abs_mul, abs_of_pos ht]
  rw [htw1, htw2, abs_of_pos ht, Real.mul_rpow ht.le (by positivity),
    Real.mul_rpow ht.le (abs_nonneg _), fbmSecondDiffKernel, div_pow,
    show t ^ (2 - 2 * H) * (t ^ (2 * H) * (1 + w / t) ^ (2 * H) +
        t ^ (2 * H) * |1 - w / t| ^ (2 * H) - 2 * t ^ (2 * H)) =
      (t ^ (2 - 2 * H) * t ^ (2 * H)) *
        ((1 + w / t) ^ (2 * H) + |1 - w / t| ^ (2 * H) - 2) by ring,
    ← Real.rpow_add ht, show 2 - 2 * H + 2 * H = (2 : ℕ) by norm_num, Real.rpow_natCast]
  field_simp [pow_ne_zero 2 ht.ne', pow_ne_zero 2 hw.ne']

private lemma integrableOn_exp_neg_mul_rpow_Ioi {lam α : ℝ} (hlam : 0 < lam) (hα : -1 < α) :
    IntegrableOn (fun w : ℝ ↦ Real.exp (-lam * w) * w ^ α) (Ioi (0 : ℝ)) :=
  (integrableOn_rpow_mul_exp_neg_mul_rpow hα zero_lt_one hlam).congr_fun
    (fun _ _ ↦ by dsimp only; rw [Real.rpow_one, mul_comm]) measurableSet_Ioi

/-- Power-law tail asymptotic $\lim_{t \to \infty} t^{2 - 2H} \mathcal{R}_{U^H}(t) =
\frac{H(2H - 1)}{\lambda^2}$ (`foup_arxiv.tex`, line 233). -/
theorem tendsto_rpow_mul_fouAutocovariance_atTop {lam H : ℝ} (hlam : 0 < lam)
    (hH0 : 0 < H) (hH1 : H < 1) :
    Tendsto (fun t : ℝ ↦ t ^ (2 - 2 * H) * fouAutocovariance lam H t) atTop
      (𝓝 (H * (2 * H - 1) / lam ^ 2)) := by
  obtain ⟨M, _, hM⟩ := exists_bound_fbmSecondDiffKernel hH0 hH1
  have hdom_int : IntegrableOn (fun w : ℝ ↦ M * (Real.exp (-lam * w) * w ^ 2)) (Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_exp_neg_mul_rpow_Ioi hlam (by norm_num : (-1 : ℝ) < 2)).const_mul M)
      (fun _ _ ↦ by rw [Real.rpow_two]) measurableSet_Ioi
  have hlim_int : Tendsto (fun t : ℝ ↦ ∫ w in Ioi (0 : ℝ),
        Real.exp (-lam * w) * w ^ 2 * fbmSecondDiffKernel H (w / t)) atTop
      (𝓝 (∫ w in Ioi (0 : ℝ), Real.exp (-lam * w) * w ^ 2 * (2 * H * (2 * H - 1)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w ↦ M * (Real.exp (-lam * w) * w ^ 2)) ?_ ?_ hdom_int ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      exact (by unfold fbmSecondDiffKernel; fun_prop :
        Measurable fun w ↦ Real.exp (-lam * w) * w ^ 2 * fbmSecondDiffKernel H (w / t))
        |>.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw_pos : 0 < w)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) (sq_pos_of_pos hw_pos)),
        mul_comm _ |fbmSecondDiffKernel H (w / t)|]
      exact mul_le_mul_of_nonneg_right (hM (w / t) (div_pos hw_pos ht)) (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      exact ((tendsto_fbmSecondDiffKernel_nhdsWithin_zero H).comp <|
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
          (eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ div_pos hw ht⟩).const_mul _
  have hw2_int : (∫ w in Ioi (0 : ℝ), Real.exp (-lam * w) * w ^ 2) = 2 / lam ^ 3 := by
    rw [show (fun w : ℝ ↦ Real.exp (-lam * w) * w ^ 2) =
        fun w : ℝ ↦ w ^ ((3 : ℝ) - 1) * Real.exp (-(lam * w)) from funext fun w ↦ by
          rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, neg_mul, mul_comm],
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hlam,
      show (3 : ℝ) = (2 : ℝ) + 1 by norm_num, Real.Gamma_add_one two_ne_zero,
      show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      one_div, Real.inv_rpow hlam.le, show (1 : ℝ) + 1 + 1 = (3 : ℕ) by norm_num,
      Real.rpow_natCast]; field_simp [hlam.ne']
  rw [← show (lam / 4) * (∫ w in Ioi (0 : ℝ),
        Real.exp (-lam * w) * w ^ 2 * (2 * H * (2 * H - 1))) = H * (2 * H - 1) / lam ^ 2 by
      rw [integral_mul_const, hw2_int]; field_simp [hlam.ne']; ring]
  refine (hlim_int.const_mul (lam / 4)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [fouAutocovariance_def, ← mul_assoc, mul_comm (t ^ (2 - 2 * H)) (lam / 4), mul_assoc]
  congr 1; rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  rw [mul_assoc, ← fbmSecondDiff_scaling (H := H) ht hw]; ring

/-- Decay of the stationary autocovariance $\lim_{t \to \infty} \mathcal{R}_{U^H}(t) = 0$. -/
theorem tendsto_fouAutocovariance_atTop_zero {lam H : ℝ} (hlam : 0 < lam)
    (hH0 : 0 < H) (hH1 : H < 1) : Tendsto (fouAutocovariance lam H) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun t : ℝ ↦ t ^ (2 * H - 2)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 2 - 2 * H)).congr fun t ↦ by rw [neg_sub]
  have hprod := hrpow.mul (tendsto_rpow_mul_fouAutocovariance_atTop hlam hH0 hH1)
  rw [zero_mul] at hprod; refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← mul_assoc, ← Real.rpow_add ht, show 2 * H - 2 + (2 - 2 * H) = 0 by ring, Real.rpow_zero,
    one_mul]

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
    (Filter.Tendsto.const_mul_atTop hc tendsto_id))).congr fun _ ↦ by
      dsimp only [Function.comp_apply, id_eq]; congr 1; ring

/-- Asymptotic variance limit $\lim_{t \to \infty} \sigma^2(t; \varepsilon, H) =
\varepsilon^2 \mathcal{R}_{U^H}(0)$. -/
theorem tendsto_fouVariance_atTop {lam H : ℝ} (hlam : 0 < lam) (hH0 : 0 < H) (hH1 : H < 1)
    (ε : ℝ) : Tendsto (fouVariance lam ε H) atTop (𝓝 (ε ^ 2 * fouStationaryVar lam H)) := by
  have hexp2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * lam * t)) atTop (𝓝 0) :=
    (tendsto_exp_neg_mul_atTop (by positivity : 0 < 2 * lam)).congr fun _ ↦ by congr 1; ring
  have hinner : Tendsto (fun t : ℝ ↦ fouStationaryVar lam H +
        Real.exp (-2 * lam * t) * fouStationaryVar lam H -
        2 * Real.exp (-lam * t) * fouAutocovariance lam H t)
      atTop (𝓝 (fouStationaryVar lam H)) := by
    simpa using (tendsto_const_nhds.add (hexp2.mul_const (fouStationaryVar lam H))).sub
      (((tendsto_exp_neg_mul_atTop hlam).const_mul 2).mul
        (tendsto_fouAutocovariance_atTop_zero hlam hH0 hH1))
  rw [funext fun t ↦ fouVariance_def lam ε H t]; exact hinner.const_mul (ε ^ 2)

private lemma fouVariance_one_eq_intervalIntegral {lam H t : ℝ} (hlam : 0 < lam) (hH0 : 0 < H)
    (ht : 0 ≤ t) : fouVariance lam 1 H t = Real.exp (-lam * t) * t ^ (2 * H) +
      (lam / 2) * ∫ u in (0 : ℝ)..t,
        (Real.exp (-lam * u) - Real.exp (-lam * (2 * t - u))) * |u| ^ (2 * H) := by
  set R₀ := fouStationaryVar lam H
  have hint0 : IntegrableOn (fun w : ℝ ↦ Real.exp (-lam * w) * w ^ (2 * H)) (Ioi 0) :=
    integrableOn_exp_neg_mul_rpow_Ioi hlam (by linarith)
  have hint_c : IntegrableOn (fun w : ℝ ↦ Real.exp (-lam * w)) (Ioi 0) := by
    simpa using integrableOn_exp_neg_mul_rpow_Ioi hlam (α := 0) (by norm_num)
  have hma : Measurable (fun w : ℝ ↦ Real.exp (-lam * w) * |t + w| ^ (2 * H)) := by fun_prop
  have hms : Measurable (fun w : ℝ ↦ Real.exp (-lam * w) * |t - w| ^ (2 * H)) := by fun_prop
  have hint_shift : IntegrableOn (fun w ↦ Real.exp (-lam * w) * |t + w| ^ (2 * H)) (Ioi 0) := by
    refine ((hint_c.const_mul ((2 : ℝ) ^ (2 * H) * t ^ (2 * H))).add
      (hint0.const_mul ((2 : ℝ) ^ (2 * H)))).mono' hma.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw0 : 0 < w)
    rw [Real.norm_of_nonneg (by positivity), abs_of_pos (by linarith)]
    have htw : (t + w) ^ (2 * H) ≤ (2 : ℝ) ^ (2 * H) * (t ^ (2 * H) + w ^ (2 * H)) := by
      rcases le_total t w with h | h
      · exact (Real.rpow_le_rpow (by linarith) (by linarith : t + w ≤ 2 * w)
          (by positivity)).trans ((Real.mul_rpow zero_le_two hw0.le).trans_le
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ht _))
            (by positivity)))
      · exact (Real.rpow_le_rpow (by linarith) (by linarith : t + w ≤ 2 * t)
          (by positivity)).trans ((Real.mul_rpow zero_le_two ht).trans_le
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hw0.le _))
            (by positivity)))
    exact (mul_le_mul_of_nonneg_left htw (Real.exp_pos _).le).trans_eq
      (by dsimp only [Pi.add_apply]; ring)
  have hint_diff : IntegrableOn (fun w ↦ Real.exp (-lam * w) * |t - w| ^ (2 * H)) (Ioi 0) := by
    refine hint_shift.mono' hms.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw0 : 0 < w)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
      ((abs_sub t w).trans (by rw [abs_of_nonneg ht, abs_of_pos hw0, abs_of_pos (by linarith)]))
      (by positivity)) (Real.exp_pos _).le
  have hauto_split : fouAutocovariance lam H t = (lam / 4) *
      ((∫ w in Ioi (0 : ℝ), Real.exp (-lam * w) * |t + w| ^ (2 * H)) +
       (∫ w in Ioi (0 : ℝ), Real.exp (-lam * w) * |t - w| ^ (2 * H)) -
       (∫ w in Ioi (0 : ℝ), Real.exp (-lam * w) * (2 * |t| ^ (2 * H)))) := by
    rw [fouAutocovariance_def]; congr 1
    rw [show (fun w : ℝ ↦ Real.exp (-lam * w) *
        (|t + w| ^ (2 * H) + |t - w| ^ (2 * H) - 2 * |t| ^ (2 * H))) =
      fun w ↦ (Real.exp (-lam * w) * |t + w| ^ (2 * H) +
        Real.exp (-lam * w) * |t - w| ^ (2 * H)) -
        Real.exp (-lam * w) * (2 * |t| ^ (2 * H)) from funext fun _ ↦ by ring]
    exact (integral_sub (hint_shift.add hint_diff) (hint_c.mul_const _)).trans
      (congrArg (· - _) (integral_add hint_shift hint_diff))
  have hpiece1 : (lam / 2) * Real.exp (-lam * t) *
      (∫ w in Ioi (0 : ℝ), Real.exp (-lam * w) * |t + w| ^ (2 * H)) =
      R₀ - (lam / 2) * ∫ u in (0 : ℝ)..t, Real.exp (-lam * u) * |u| ^ (2 * H) := by
    have hrew : EqOn (fun w : ℝ ↦ Real.exp (-lam * t) * (Real.exp (-lam * w) * |t + w| ^ (2 * H)))
        (fun w : ℝ ↦ (fun u ↦ Real.exp (-lam * u) * u ^ (2 * H)) (t + w)) (Ioi 0) := fun w hw ↦ by
      dsimp only; rw [abs_of_pos (by linarith [show 0 < w from hw]), ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [mul_assoc, ← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi hrew,
      integral_Ioi_zero_add_left (fun u ↦ Real.exp (-lam * u) * u ^ (2 * H)) t]
    have hc_int : (∫ u in (0 : ℝ)..t, Real.exp (-lam * u) * u ^ (2 * H)) =
        ∫ u in (0 : ℝ)..t, Real.exp (-lam * u) * |u| ^ (2 * H) :=
      intervalIntegral.integral_congr fun u hu ↦ by rw [abs_of_nonneg (uIcc_of_le ht ▸ hu).1]
    dsimp only [R₀]; rw [← fouStationaryVar_eq_integral hlam hH0, ← hc_int,
      ← intervalIntegral.integral_Ioi_sub_Ioi hint0 ht]; ring
  have hpiece2 : (lam / 2) * Real.exp (-lam * t) *
      (∫ w in Ioi (0 : ℝ), Real.exp (-lam * w) * |t - w| ^ (2 * H)) =
      Real.exp (-2 * lam * t) * R₀ +
        (lam / 2) * ∫ u in (0 : ℝ)..t, Real.exp (-lam * (2 * t - u)) * |u| ^ (2 * H) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi ht, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hint_diff.mono_set Ioc_subset_Ioi_self)
      (hint_diff.mono_set (Ioi_subset_Ioi ht))]
    have hIoc : (∫ w in Ioc (0 : ℝ) t, Real.exp (-lam * w) * |t - w| ^ (2 * H)) =
        ∫ u in (0 : ℝ)..t, Real.exp (-lam * (t - u)) * |u| ^ (2 * H) := by
      rw [← intervalIntegral.integral_of_le ht]
      have hsub := intervalIntegral.integral_comp_sub_left
        (f := fun u ↦ Real.exp (-lam * (t - u)) * |u| ^ (2 * H)) t (a := 0) (b := t)
      simp only [sub_zero, sub_self, sub_sub_cancel] at hsub; exact hsub
    have hIoi : (∫ w in Ioi t, Real.exp (-lam * w) * |t - w| ^ (2 * H)) =
        Real.exp (-lam * t) * ∫ u in Ioi (0 : ℝ), Real.exp (-lam * u) * u ^ (2 * H) := by
      rw [← integral_Ioi_zero_add_left (fun w ↦ Real.exp (-lam * w) * |t - w| ^ (2 * H)) t,
        setIntegral_congr_fun measurableSet_Ioi
          (g := fun u ↦ Real.exp (-lam * t) * (Real.exp (-lam * u) * u ^ (2 * H)))
          fun u (hu : 0 < u) ↦ by
            dsimp only; rw [show t - (t + u) = -u by ring, abs_neg, abs_of_pos hu,
              show -lam * (t + u) = -lam * t + -lam * u by ring, Real.exp_add, mul_assoc],
        integral_const_mul]
    rw [hIoc, hIoi, mul_add]
    have hterm1 : (lam / 2) * Real.exp (-lam * t) *
        (Real.exp (-lam * t) * ∫ u in Ioi (0 : ℝ), Real.exp (-lam * u) * u ^ (2 * H)) =
        Real.exp (-2 * lam * t) * R₀ := by
      rw [show (lam / 2) * Real.exp (-lam * t) *
          (Real.exp (-lam * t) * ∫ u in Ioi (0 : ℝ), Real.exp (-lam * u) * u ^ (2 * H)) =
          (Real.exp (-lam * t) * Real.exp (-lam * t)) *
            ((lam / 2) * ∫ u in Ioi (0 : ℝ), Real.exp (-lam * u) * u ^ (2 * H)) by ring,
        ← Real.exp_add, show -lam * t + -lam * t = -2 * lam * t by ring,
        fouStationaryVar_eq_integral hlam hH0]
    have hterm2 : (lam / 2) * Real.exp (-lam * t) *
        (∫ u in (0 : ℝ)..t, Real.exp (-lam * (t - u)) * |u| ^ (2 * H)) =
        (lam / 2) * ∫ u in (0 : ℝ)..t, Real.exp (-lam * (2 * t - u)) * |u| ^ (2 * H) := by
      rw [mul_assoc, ← intervalIntegral.integral_const_mul]; congr 1
      exact intervalIntegral.integral_congr fun u _ ↦ by
        rw [← mul_assoc, ← Real.exp_add,
          show -lam * t + -lam * (t - u) = -lam * (2 * t - u) by ring]
    rw [hterm1, hterm2, add_comm]
  have hpiece3 : (lam / 2) * Real.exp (-lam * t) *
      (∫ w in Ioi (0 : ℝ), Real.exp (-lam * w) * (2 * |t| ^ (2 * H))) =
      Real.exp (-lam * t) * t ^ (2 * H) := by
    rw [integral_mul_const, show (fun w : ℝ ↦ Real.exp (-lam * w)) =
        fun w : ℝ ↦ w ^ ((1 : ℝ) - 1) * Real.exp (-(lam * w)) from funext fun w ↦ by
          rw [sub_self, Real.rpow_zero, one_mul, neg_mul],
      Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hlam, Real.Gamma_one, Real.rpow_one,
      mul_one, abs_of_nonneg ht]; field_simp [hlam.ne']
  rw [fouVariance_def, one_pow, one_mul, hauto_split, show (∫ u in (0 : ℝ)..t,
        (Real.exp (-lam * u) - Real.exp (-lam * (2 * t - u))) * |u| ^ (2 * H)) =
      (∫ u in (0 : ℝ)..t, Real.exp (-lam * u) * |u| ^ (2 * H)) -
        (∫ u in (0 : ℝ)..t, Real.exp (-lam * (2 * t - u)) * |u| ^ (2 * H)) by
    simp_rw [sub_mul]; exact intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
      (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  linarith [hpiece1, hpiece2, hpiece3]

/-- Nonnegativity $\sigma^2(t; \varepsilon, H) \ge 0$ of the fOU variance for $t \ge 0$. -/
theorem fouVariance_nonneg {lam H t : ℝ} (hlam : 0 < lam) (hH0 : 0 < H) (ht : 0 ≤ t) (ε : ℝ) :
    0 ≤ fouVariance lam ε H t := by
  rw [show fouVariance lam ε H t = ε ^ 2 * fouVariance lam 1 H t by
      rw [fouVariance_def, fouVariance_def]; ring,
    fouVariance_one_eq_intervalIntegral hlam hH0 ht]
  refine mul_nonneg (sq_nonneg ε) (add_nonneg (by positivity) (mul_nonneg (by positivity) ?_))
  exact intervalIntegral.integral_nonneg ht fun u hu ↦
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hu.2])))
      (Real.rpow_nonneg (abs_nonneg u) _)

/-- Strict positivity $\sigma^2(t; \varepsilon, H) > 0$ of the fOU variance for $t > 0$. -/
theorem fouVariance_pos {lam ε H t : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (hH0 : 0 < H) (ht : 0 < t) :
    0 < fouVariance lam ε H t := by
  rw [show fouVariance lam ε H t = ε ^ 2 * fouVariance lam 1 H t by
      rw [fouVariance_def, fouVariance_def]; ring,
    fouVariance_one_eq_intervalIntegral hlam hH0 ht.le]
  refine mul_pos (sq_pos_of_pos hε) (add_pos_of_pos_of_nonneg
    (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht _)) (mul_nonneg (by positivity) ?_))
  exact intervalIntegral.integral_nonneg ht.le fun u hu ↦
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hu.2])))
      (Real.rpow_nonneg (abs_nonneg u) _)

/-! ### 3. Gaussian Marginal Law and Ergodicity -/

private def riemannNode (t : ℝ) (n k : ℕ) : ℝ := (k : ℝ) * t / ((n : ℝ) + 1)

private lemma riemannNode_mem_Icc {t : ℝ} (ht : 0 ≤ t) {n k : ℕ} (hk : k ≤ n + 1) :
    riemannNode t n k ∈ Icc 0 t :=
  ⟨by rw [riemannNode]; positivity, by
    rw [riemannNode, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1), mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) ht⟩

private lemma riemannSum_error_le {t η : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 t)) (n : ℕ)
    (hosc : ∀ x ∈ Icc 0 t, ∀ y ∈ Icc 0 t, |x - y| ≤ t / ((n : ℝ) + 1) → |f x - f y| ≤ η) :
    |(t / ((n : ℝ) + 1)) * (∑ k ∈ Finset.range (n + 1), f (riemannNode t n k)) -
        ∫ s in (0 : ℝ)..t, f s| ≤ t * η := by
  let a : ℕ → ℝ := riemannNode t n
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha0 : a 0 = 0 := by simp [a, riemannNode]
  have han : a (n + 1) = t := by dsimp [a, riemannNode]; push_cast; field_simp [hn.ne']
  have hstep (k : ℕ) : a (k + 1) - a k = t / ((n : ℝ) + 1) := by
    dsimp [a, riemannNode]; push_cast; ring
  have hale (k : ℕ) : a k ≤ a (k + 1) := by linarith [hstep k, div_nonneg ht hn.le]
  have hint (k : ℕ) (hk : k < n + 1) : IntervalIntegrable f volume (a k) (a (k + 1)) :=
    (hf.mono fun s hs ↦ by
      rw [uIcc_of_le (hale k)] at hs
      exact ⟨(riemannNode_mem_Icc ht (Nat.le_of_lt hk)).1.trans hs.1,
        hs.2.trans (riemannNode_mem_Icc ht hk).2⟩).intervalIntegrable
  have hsum_int : (∫ s in (0 : ℝ)..t, f s) =
      ∑ k ∈ Finset.range (n + 1), ∫ s in a k..a (k + 1), f s := by
    rw [← ha0, ← han, ← intervalIntegral.sum_integral_adjacent_intervals hint]
  have hsum_riem : (t / ((n : ℝ) + 1)) * (∑ k ∈ Finset.range (n + 1), f (a k)) =
      ∑ k ∈ Finset.range (n + 1), ∫ _ in a k..a (k + 1), f (a k) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [hstep k]
  rw [hsum_int, hsum_riem, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      |(∫ _ in a k..a (k + 1), f (a k)) - ∫ s in a k..a (k + 1), f s| ≤
        η * (t / ((n : ℝ) + 1)) := by
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint k hk_lt)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a k) (b := a (k + 1)) (C := η) fun s hs ↦ by
        rw [uIoc_of_le (hale k)] at hs
        have hak := riemannNode_mem_Icc ht (Nat.le_of_lt hk_lt)
        rw [Real.norm_eq_abs]; refine hosc (a k) hak s
          ⟨hak.1.trans hs.1.le, hs.2.trans (riemannNode_mem_Icc ht hk_lt).2⟩ ?_
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]; linarith [hs.2, hstep k]
    rwa [Real.norm_eq_abs, hstep k, abs_of_nonneg (div_nonneg ht hn.le)] at hnorm
  calc ∑ k ∈ Finset.range (n + 1), |(∫ _ in a k..a (k + 1), f (a k)) - ∫ s in a k..a (k + 1), f s|
      ≤ ∑ _ ∈ Finset.range (n + 1), η * (t / ((n : ℝ) + 1)) := Finset.sum_le_sum hterm
    _ = ((n : ℝ) + 1) * (η * (t / ((n : ℝ) + 1))) := by simp
    _ = t * η := by field_simp [hn.ne']

private lemma exists_step_lt {t δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, t / ((n : ℝ) + 1) < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t / δ); refine ⟨N, fun n hn ↦ ?_⟩
  have hle : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hn
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; nlinarith [(div_lt_iff₀ hδ).mp hN]

private lemma tendsto_riemannSum_intervalIntegral {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ}
    (ht : 0 ≤ t) : Tendsto (fun n : ℕ ↦
      (t / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1), f (riemannNode t n k))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, f s)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 t) hf.continuousOn)
    (ε / (t + 1)) (div_pos hε (by positivity))
  obtain ⟨N, hN⟩ := exists_step_lt (t := t) hδ_pos; refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]; refine (riemannSum_error_le ht hf.continuousOn n fun x hx y hy hxy ↦
    (hδ x hx y hy (lt_of_le_of_lt hxy (hN n hn))).le).trans_lt ?_
  calc t * (ε / (t + 1)) = ε * (t / (t + 1)) := by ring
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε
    _ = ε := mul_one ε

private lemma tendsto_riemannSum2_intervalIntegral {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ (t / ((n : ℝ) + 1)) ^ 2 * ∑ j ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (n + 1), g (riemannNode t n j) (riemannNode t n k))
      atTop (𝓝 (∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t, g u v)) := by
  let G : ℝ → ℝ := fun u ↦ ∫ v in (0 : ℝ)..t, g u v
  have h1D := tendsto_riemannSum_intervalIntegral (f := G)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg 0 t)
    ht
  suffices hdiff : Tendsto (fun n : ℕ ↦ (t / ((n : ℝ) + 1)) ^ 2 *
      (∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        g (riemannNode t n j) (riemannNode t n k)) -
      (t / ((n : ℝ) + 1)) * ∑ j ∈ Finset.range (n + 1), G (riemannNode t n j)) atTop (𝓝 0) by
    simpa using hdiff.add h1D
  rw [Metric.tendsto_atTop]; intro ε hε; set η : ℝ := ε / (t ^ 2 + 1)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (s := Icc 0 t ×ˢ Icc 0 t) hg.continuousOn) η (div_pos hε (by positivity))
  obtain ⟨N, hN⟩ := exists_step_lt (t := t) hδ_pos; refine ⟨N, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.dist_eq, sub_zero, sq, mul_assoc, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg (div_nonneg ht hn_pos.le)]
  have hrow (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      |(t / ((n : ℝ) + 1)) * (∑ k ∈ Finset.range (n + 1),
          g (riemannNode t n j) (riemannNode t n k)) - G (riemannNode t n j)| ≤ t * η := by
    have hj_mem := riemannNode_mem_Icc ht (Nat.le_of_lt (Finset.mem_range.mp hj))
    refine riemannSum_error_le ht (hg.comp (continuous_const.prodMk continuous_id)).continuousOn n
      fun x hx y hy hxy ↦ (hδ (riemannNode t n j, x) ⟨hj_mem, hx⟩ (riemannNode t n j, y)
        ⟨hj_mem, hy⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    exact lt_of_le_of_lt hxy (hN n hn)
  have hsum_le : |∑ j ∈ Finset.range (n + 1), ((t / ((n : ℝ) + 1)) *
      (∑ k ∈ Finset.range (n + 1), g (riemannNode t n j) (riemannNode t n k)) -
      G (riemannNode t n j))| ≤ ((n : ℝ) + 1) * (t * η) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hrow).trans_eq (by simp))
  calc (t / ((n : ℝ) + 1)) * |∑ j ∈ Finset.range (n + 1), ((t / ((n : ℝ) + 1)) *
        (∑ k ∈ Finset.range (n + 1), g (riemannNode t n j) (riemannNode t n k)) -
        G (riemannNode t n j))|
      ≤ (t / ((n : ℝ) + 1)) * (((n : ℝ) + 1) * (t * η)) :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg ht hn_pos.le)
    _ = ε * (t ^ 2 / (t ^ 2 + 1)) := by dsimp [η]; field_simp [hn_pos.ne']
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε
    _ = ε := mul_one ε

private lemma double_integral_exp_abs_sub_rpow {lam H : ℝ} (hlam : 0 < lam) (hH0 : 0 < H)
    (t : ℝ) : (∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t,
        Real.exp (-lam * (2 * t - u - v)) * |u - v| ^ (2 * H)) =
      lam⁻¹ * (∫ w in (0 : ℝ)..t, Real.exp (-lam * w) * |w| ^ (2 * H)) -
        lam⁻¹ * ∫ w in (0 : ℝ)..t, Real.exp (-lam * (2 * t - w)) * |w| ^ (2 * H) := by
  let k₁ : ℝ → ℝ := fun w ↦ Real.exp (-lam * w) * |w| ^ (2 * H)
  let k₂ : ℝ → ℝ := fun w ↦ Real.exp (lam * w) * |w| ^ (2 * H)
  have hk₁ : Continuous k₁ := by fun_prop
  have hk₂ : Continuous k₂ := by fun_prop
  let H₁ : ℝ → ℝ := fun s ↦ ∫ w in (0 : ℝ)..s, k₁ w
  let H₂ : ℝ → ℝ := fun s ↦ ∫ w in (0 : ℝ)..s, k₂ w
  have hH₁d (s : ℝ) : HasDerivAt H₁ (k₁ s) s := intervalIntegral.integral_hasDerivAt_right
    (hk₁.intervalIntegrable 0 s) (hk₁.stronglyMeasurableAtFilter volume (𝓝 s)) hk₁.continuousAt
  have hH₂d (s : ℝ) : HasDerivAt H₂ (k₂ s) s := intervalIntegral.integral_hasDerivAt_right
    (hk₂.intervalIntegrable 0 s) (hk₂.stronglyMeasurableAtFilter volume (𝓝 s)) hk₂.continuousAt
  have hH₁c : Continuous H₁ := intervalIntegral.continuous_primitive hk₁.intervalIntegrable 0
  have hH₂c : Continuous H₂ := intervalIntegral.continuous_primitive hk₂.intervalIntegrable 0
  have hinner (u : ℝ) : (∫ v in (0 : ℝ)..t, Real.exp (lam * (u + v)) * |u - v| ^ (2 * H)) =
      Real.exp (2 * lam * u) * (H₁ u + H₂ (t - u)) := by
    let fv : ℝ → ℝ := fun v ↦ Real.exp (lam * (u + v)) * |u - v| ^ (2 * H)
    have hfv : Continuous fv := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hfv.intervalIntegrable 0 u) (hfv.intervalIntegrable u t)]
    have hleft : (∫ v in (0 : ℝ)..u, fv v) = Real.exp (2 * lam * u) * H₁ u := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (f := fun w ↦ Real.exp (2 * lam * u) * k₁ w) u (a := 0) (b := u)
      simp only [sub_zero, sub_self] at hsub; rw [← intervalIntegral.integral_const_mul, ← hsub]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_; dsimp only [fv, k₁]
      rw [← mul_assoc, ← Real.exp_add, show lam * (u + v) = 2 * lam * u + -lam * (u - v) by ring]
    have hright : (∫ v in u..t, fv v) = Real.exp (2 * lam * u) * H₂ (t - u) := by
      have hsub := intervalIntegral.integral_comp_sub_right
        (f := fun w ↦ Real.exp (2 * lam * u) * k₂ w) u (a := u) (b := t)
      simp only [sub_self] at hsub; rw [← intervalIntegral.integral_const_mul, ← hsub]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_; dsimp only [fv, k₂]
      rw [abs_sub_comm u v, ← mul_assoc, ← Real.exp_add,
        show lam * (u + v) = 2 * lam * u + lam * (v - u) by ring]
    rw [hleft, hright, ← mul_add]
  let P : ℝ → ℝ := fun u ↦ (Real.exp (2 * lam * u) / (2 * lam)) * (H₁ u + H₂ (t - u)) -
    H₂ u / (2 * lam) - (Real.exp (2 * lam * t) / (2 * lam)) * H₁ (t - u)
  have hP_deriv (u : ℝ) : HasDerivAt P (Real.exp (2 * lam * u) * (H₁ u + H₂ (t - u))) u := by
    have hexp : HasDerivAt (fun x ↦ Real.exp (2 * lam * x) / (2 * lam))
        (Real.exp (2 * lam * u)) u :=
      (((hasDerivAt_id' u).const_mul (2 * lam)).exp.div_const (2 * lam)).congr_deriv
        (by field_simp [hlam.ne'])
    have hH₂s : HasDerivAt (fun x ↦ H₂ (t - x)) (-k₂ (t - u)) u :=
      ((hH₂d (t - u)).comp u ((hasDerivAt_const u t).fun_sub (hasDerivAt_id' u))).congr_deriv
        (by ring)
    have hH₁s : HasDerivAt (fun x ↦ H₁ (t - x)) (-k₁ (t - u)) u :=
      ((hH₁d (t - u)).comp u ((hasDerivAt_const u t).fun_sub (hasDerivAt_id' u))).congr_deriv
        (by ring)
    refine (((hexp.mul ((hH₁d u).fun_add hH₂s)).fun_sub ((hH₂d u).div_const (2 * lam))).fun_sub
      (hH₁s.const_mul (Real.exp (2 * lam * t) / (2 * lam)))).congr_deriv ?_; dsimp only [k₁, k₂]
    have he1 : Real.exp (2 * lam * u) * Real.exp (-lam * u) = Real.exp (lam * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (2 * lam * u) * Real.exp (lam * (t - u)) =
        Real.exp (2 * lam * t) * Real.exp (-lam * (t - u)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [show Real.exp (2 * lam * u) * (H₁ u + H₂ (t - u)) +
          Real.exp (2 * lam * u) / (2 * lam) * (Real.exp (-lam * u) * |u| ^ (2 * H) +
            -(Real.exp (lam * (t - u)) * |t - u| ^ (2 * H))) -
          Real.exp (lam * u) * |u| ^ (2 * H) / (2 * lam) -
          Real.exp (2 * lam * t) / (2 * lam) * -(Real.exp (-lam * (t - u)) * |t - u| ^ (2 * H)) =
        Real.exp (2 * lam * u) * (H₁ u + H₂ (t - u)) +
          ((Real.exp (2 * lam * u) * Real.exp (-lam * u) - Real.exp (lam * u)) * |u| ^ (2 * H) -
           (Real.exp (2 * lam * u) * Real.exp (lam * (t - u)) -
            Real.exp (2 * lam * t) * Real.exp (-lam * (t - u))) * |t - u| ^ (2 * H)) /
            (2 * lam) by ring, he1, he2]; ring
  have hc : Continuous (fun u ↦ Real.exp (2 * lam * u) * (H₁ u + H₂ (t - u))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hH₁c.add (hH₂c.comp (continuous_const.sub continuous_id)))
  have houter : (∫ u in (0 : ℝ)..t, Real.exp (2 * lam * u) * (H₁ u + H₂ (t - u))) =
      lam⁻¹ * Real.exp (2 * lam * t) * H₁ t - lam⁻¹ * H₂ t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hP_deriv u)
      (hc.intervalIntegrable 0 t)]; dsimp only [P, H₁, H₂]
    simp only [sub_self, sub_zero, intervalIntegral.integral_same, Real.exp_zero, add_zero,
      zero_add, mul_zero, zero_div]; field_simp [hlam.ne']; ring
  have hpull : (∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t,
        Real.exp (-lam * (2 * t - u - v)) * |u - v| ^ (2 * H)) = Real.exp (-2 * lam * t) *
          ∫ u in (0 : ℝ)..t, Real.exp (2 * lam * u) * (H₁ u + H₂ (t - u)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← hinner u, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add, show -2 * lam * t + lam * (u + v) = -lam * (2 * t - u - v) by
      ring]
  have hH₂s : Real.exp (-2 * lam * t) * H₂ t =
      ∫ w in (0 : ℝ)..t, Real.exp (-lam * (2 * t - w)) * |w| ^ (2 * H) := by
    dsimp only [H₂, k₂]; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add, show -2 * lam * t + lam * w = -lam * (2 * t - w) by ring]
  rw [hpull, houter, show Real.exp (-2 * lam * t) * (lam⁻¹ * Real.exp (2 * lam * t) * H₁ t -
      lam⁻¹ * H₂ t) = lam⁻¹ * (Real.exp (-2 * lam * t) * Real.exp (2 * lam * t)) * H₁ t -
      lam⁻¹ * (Real.exp (-2 * lam * t) * H₂ t) by ring,
    show Real.exp (-2 * lam * t) * Real.exp (2 * lam * t) = 1 by rw [← Real.exp_add]; simp,
    mul_one, hH₂s]

private lemma fbmCov_double_integral_eq_fouVariance {lam H t : ℝ} (hlam : 0 < lam)
    (hH0 : 0 < H) (ht : 0 ≤ t) :
    fbmCov H (Real.toNNReal t) (Real.toNNReal t) - 2 * lam * (∫ s in (0 : ℝ)..t,
        Real.exp (-lam * (t - s)) * fbmCov H (Real.toNNReal t) (Real.toNNReal s)) +
      lam ^ 2 * (∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t,
        Real.exp (-lam * (2 * t - u - v)) * fbmCov H (Real.toNNReal u) (Real.toNNReal v)) =
      fouVariance lam 1 H t := by
  let A : ℝ := ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * |s| ^ (2 * H)
  let E : ℝ := ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s))
  let H₁ : ℝ := ∫ w in (0 : ℝ)..t, Real.exp (-lam * w) * |w| ^ (2 * H)
  let K : ℝ := ∫ w in (0 : ℝ)..t, Real.exp (-lam * (2 * t - w)) * |w| ^ (2 * H)
  have hii {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 t :=
    hf.intervalIntegrable 0 t
  have hE : lam * E = 1 - Real.exp (-lam * t) := by
    have hsub := intervalIntegral.integral_comp_sub_left (f := fun w ↦ Real.exp (-lam * w)) t
      (a := 0) (b := t)
    simp only [sub_zero, sub_self] at hsub; dsimp only [E]; rw [hsub]
    exact integral_exp_neg_mul_eq _ _
  have hmid : 2 * (∫ s in (0 : ℝ)..t,
        Real.exp (-lam * (t - s)) * fbmCov H (Real.toNNReal t) (Real.toNNReal s)) =
      t ^ (2 * H) * E + A - H₁ := by
    rw [← intervalIntegral.integral_const_mul]
    have hc : (∫ s in (0 : ℝ)..t,
          2 * (Real.exp (-lam * (t - s)) * fbmCov H (Real.toNNReal t) (Real.toNNReal s))) =
        ∫ s in (0 : ℝ)..t, ((Real.exp (-lam * (t - s)) * t ^ (2 * H) +
          Real.exp (-lam * (t - s)) * |s| ^ (2 * H)) -
          Real.exp (-lam * (t - s)) * |t - s| ^ (2 * H)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht] at hs; rw [fbmCov_apply, Real.coe_toNNReal t ht,
          Real.coe_toNNReal s hs.1, abs_of_nonneg hs.1, abs_sub_comm]; ring
    rw [hc, intervalIntegral.integral_sub (hii (by fun_prop)) (hii (by fun_prop)),
      intervalIntegral.integral_add (hii (by fun_prop)) (hii (by fun_prop)),
      intervalIntegral.integral_mul_const]
    have hrefl := intervalIntegral.integral_comp_sub_left
      (f := fun w ↦ Real.exp (-lam * w) * |w| ^ (2 * H)) t (a := 0) (b := t)
    simp only [sub_zero, sub_self] at hrefl; dsimp only [E, A, H₁]; rw [hrefl]; ring
  have hdbl : (∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t,
        Real.exp (-lam * (2 * t - u - v)) * fbmCov H (Real.toNNReal u) (Real.toNNReal v)) =
      E * A - (1 / 2) * (lam⁻¹ * H₁ - lam⁻¹ * K) := by
    have hinner_eq (u : ℝ) (hu : u ∈ uIcc 0 t) :
        (∫ v in (0 : ℝ)..t,
            Real.exp (-lam * (2 * t - u - v)) * fbmCov H (Real.toNNReal u) (Real.toNNReal v)) =
          (1 / 2) * ((Real.exp (-lam * (t - u)) * |u| ^ (2 * H)) * E +
            Real.exp (-lam * (t - u)) * A) - (1 / 2) *
              ∫ v in (0 : ℝ)..t, Real.exp (-lam * (2 * t - u - v)) * |u - v| ^ (2 * H) := by
      rw [uIcc_of_le ht] at hu
      have hc : (∫ v in (0 : ℝ)..t,
            Real.exp (-lam * (2 * t - u - v)) * fbmCov H (Real.toNNReal u) (Real.toNNReal v)) =
          ∫ v in (0 : ℝ)..t,
            ((1 / 2) * ((Real.exp (-lam * (t - u)) * |u| ^ (2 * H)) * Real.exp (-lam * (t - v)) +
              Real.exp (-lam * (t - u)) * (Real.exp (-lam * (t - v)) * |v| ^ (2 * H))) -
              (1 / 2) * (Real.exp (-lam * (2 * t - u - v)) * |u - v| ^ (2 * H))) :=
        intervalIntegral.integral_congr fun v hv ↦ by
          rw [uIcc_of_le ht] at hv; rw [fbmCov_apply, Real.coe_toNNReal u hu.1,
            Real.coe_toNNReal v hv.1, abs_of_nonneg hu.1, abs_of_nonneg hv.1, abs_sub_comm,
            show Real.exp (-lam * (2 * t - u - v)) =
              Real.exp (-lam * (t - u)) * Real.exp (-lam * (t - v)) by
                rw [← Real.exp_add]; congr 1; ring]; ring
      rw [hc, intervalIntegral.integral_sub (hii (by fun_prop)) (hii (by fun_prop)),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hii (by fun_prop)) (hii (by fun_prop)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_congr hinner_eq,
      intervalIntegral.integral_sub (hii (by fun_prop))
        (hii ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun u v ↦ Real.exp (-lam * (2 * t - u - v)) * |u - v| ^ (2 * H))
          (by fun_prop) 0 t).const_mul (1 / 2))),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hii (by fun_prop)) (hii (by fun_prop)),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, double_integral_exp_abs_sub_rpow hlam hH0 t]
    dsimp only [A, E, H₁, K]; ring
  have hAK : Real.exp (-lam * t) * A = K := by
    dsimp only [A, K]; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add, show -lam * t + -lam * (t - u) = -lam * (2 * t - u) by ring]
  have hHK : (∫ u in (0 : ℝ)..t,
      (Real.exp (-lam * u) - Real.exp (-lam * (2 * t - u))) * |u| ^ (2 * H)) = H₁ - K := by
    dsimp only [H₁, K]; simp_rw [sub_mul]
    exact intervalIntegral.integral_sub (hii (by fun_prop)) (hii (by fun_prop))
  rw [fbmCov_self hH0.ne', Real.coe_toNNReal t ht, show 2 * lam * (∫ s in (0 : ℝ)..t,
        Real.exp (-lam * (t - s)) * fbmCov H (Real.toNNReal t) (Real.toNNReal s)) =
      lam * (2 * ∫ s in (0 : ℝ)..t,
        Real.exp (-lam * (t - s)) * fbmCov H (Real.toNNReal t) (Real.toNNReal s)) by ring,
    hmid, hdbl, fouVariance_one_eq_intervalIntegral hlam hH0 ht, hHK]
  have hlam_inv : lam ^ 2 * lam⁻¹ = lam := by field_simp [hlam.ne']
  calc t ^ (2 * H) - lam * (t ^ (2 * H) * E + A - H₁) +
        lam ^ 2 * (E * A - 1 / 2 * (lam⁻¹ * H₁ - lam⁻¹ * K))
      = t ^ (2 * H) * (1 - lam * E) + A * (lam * (lam * E) - lam) +
          (lam - (lam ^ 2 * lam⁻¹) / 2) * H₁ + ((lam ^ 2 * lam⁻¹) / 2) * K := by ring
    _ = Real.exp (-lam * t) * t ^ (2 * H) - lam * (Real.exp (-lam * t) * A) +
          (lam / 2) * H₁ + (lam / 2) * K := by rw [hE, hlam_inv]; ring
    _ = Real.exp (-lam * t) * t ^ (2 * H) + (lam / 2) * (H₁ - K) := by rw [hAK]; ring

private def fouRiemannApprox {Ω : Type*} (lam : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  B (Real.toNNReal t) ω - lam * (t / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1),
    Real.exp (-lam * (t - riemannNode t n k)) * B (Real.toNNReal (riemannNode t n k)) ω

/-- Centered Gaussian law $\mathcal{N}(0, \sigma^2(t; 1, H))$ of `fouPathwiseConv lam B t`. -/
theorem hasLaw_fouPathwiseConv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion H B P) {lam t : ℝ} (hlam : 0 < lam)
    (hH0 : 0 < H) (ht : 0 ≤ t) : HasLaw (fouPathwiseConv lam B t)
      (gaussianReal 0 (Real.toNNReal (fouVariance lam 1 H t))) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let R : ℕ → Ω → ℝ := fouRiemannApprox lam B t
  have hR_gauss (n : ℕ) : HasGaussianLaw (R n) P := by
    let τ : ℕ → ℝ≥0 := fun k ↦
      if k < n + 1 then Real.toNNReal (riemannNode t n k) else Real.toNNReal t
    let c : ℕ → ℝ := fun k ↦ if k < n + 1 then
      -lam * (t / ((n : ℝ) + 1)) * Real.exp (-lam * (t - riemannNode t n k)) else 1
    refine (((hB.isGaussianProcess.comp_right τ).smul c).hasGaussianLaw_fun_sum
      (I := Finset.range (n + 2))).congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply, smul_eq_mul, c, τ, R, fouRiemannApprox]
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl (n + 1)), ite_eq_right (lt_irrefl (n + 1)),
      one_mul, Finset.mul_sum, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ite_eq_left (Finset.mem_range.mp hk), ite_eq_left (Finset.mem_range.mp hk)]; ring
  have hR_mean (n : ℕ) : ∫ ω, R n ω ∂P = 0 := by
    dsimp only [R, fouRiemannApprox]
    have hti (k : ℕ) := (hB.integrable_eval (Real.toNNReal (riemannNode t n k))).const_mul
      (Real.exp (-lam * (t - riemannNode t n k)))
    rw [integral_sub (hB.integrable_eval _)
        ((integrable_finsetSum _ fun k _ ↦ hti k).const_mul _),
      hB.integral_eval, integral_const_mul, integral_finsetSum _ fun k _ ↦ hti k]
    simp [integral_const_mul, hB.integral_eval]
  have hR_var (n : ℕ) : Var[R n; P] = fbmCov H (Real.toNNReal t) (Real.toNNReal t) -
      2 * lam * ((t / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1),
        Real.exp (-lam * (t - riemannNode t n k)) *
          fbmCov H (Real.toNNReal t) (Real.toNNReal (riemannNode t n k))) +
      lam ^ 2 * ((t / ((n : ℝ) + 1)) ^ 2 * ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        Real.exp (-lam * (2 * t - riemannNode t n j - riemannNode t n k)) *
          fbmCov H (Real.toNNReal (riemannNode t n j)) (Real.toNNReal (riemannNode t n k))) := by
    rw [← covariance_self (hR_gauss n).aemeasurable]
    let f : ℕ → Ω → ℝ := fun k ω ↦
      Real.exp (-lam * (t - riemannNode t n k)) * B (Real.toNNReal (riemannNode t n k)) ω
    let S : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range (n + 1), f k ω
    set α : ℝ := lam * (t / ((n : ℝ) + 1))
    have hBt : MemLp (B (Real.toNNReal t)) 2 P :=
      (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    have hf (k : ℕ) : MemLp (f k) 2 P :=
      (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two.const_mul _
    have hS : MemLp S 2 P := memLp_finsetSum _ fun k _ ↦ hf k
    change cov[fun ω ↦ B (Real.toNNReal t) ω - α * S ω,
      fun ω ↦ B (Real.toNNReal t) ω - α * S ω; P] = _
    rw [covariance_fun_sub_fun_sub hBt (hS.const_mul α) hBt (hS.const_mul α),
      covariance_const_mul_right, covariance_const_mul_left,
      covariance_comm S (B (Real.toNNReal t)), covariance_const_mul_left,
      covariance_const_mul_right, hB.covariance_eval]; dsimp only [S]
    rw [covariance_fun_sum_right' (fun k _ ↦ hf k) hBt,
      covariance_fun_sum_fun_sum' (fun j _ ↦ hf j) (fun k _ ↦ hf k)]
    have hc1 : (∑ k ∈ Finset.range (n + 1), cov[B (Real.toNNReal t), f k; P]) =
        ∑ k ∈ Finset.range (n + 1), Real.exp (-lam * (t - riemannNode t n k)) *
          fbmCov H (Real.toNNReal t) (Real.toNNReal (riemannNode t n k)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [f]; rw [covariance_const_mul_right, hB.covariance_eval]
    have hc2 : (∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), cov[f j, f k; P]) =
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          Real.exp (-lam * (2 * t - riemannNode t n j - riemannNode t n k)) *
            fbmCov H (Real.toNNReal (riemannNode t n j)) (Real.toNNReal (riemannNode t n k)) :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [f]; rw [covariance_const_mul_left, covariance_const_mul_right,
          hB.covariance_eval, ← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hc1, hc2]; dsimp only [α]; ring
  have hfbm_cont : Continuous (fun p : ℝ × ℝ ↦
      fbmCov H (Real.toNNReal p.1) (Real.toNNReal p.2)) := by
    have hrpow : Continuous (fun x : ℝ ↦ (Real.toNNReal x : ℝ) ^ (2 * H)) :=
      (NNReal.continuous_coe.comp continuous_real_toNNReal).rpow_const
        fun _ ↦ Or.inr (by positivity)
    rw [funext fun p : ℝ × ℝ ↦ fbmCov_apply H _ _]; refine continuous_const.mul ?_
    exact ((hrpow.comp continuous_fst).add (hrpow.comp continuous_snd)).sub
      ((continuous_abs.comp ((NNReal.continuous_coe.comp (continuous_real_toNNReal.comp
        continuous_snd)).sub (NNReal.continuous_coe.comp (continuous_real_toNNReal.comp
        continuous_fst)))).rpow_const fun _ ↦ Or.inr (by positivity))
  have hvar_lim : Tendsto (fun n : ℕ ↦ Var[R n; P]) atTop (𝓝 (fouVariance lam 1 H t)) := by
    rw [← fbmCov_double_integral_eq_fouVariance hlam hH0 ht]
    have h1 := tendsto_riemannSum_intervalIntegral
      (f := fun s ↦ Real.exp (-lam * (t - s)) * fbmCov H (Real.toNNReal t) (Real.toNNReal s))
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (hfbm_cont.comp (continuous_const.prodMk continuous_id))) ht
    have h2 := tendsto_riemannSum2_intervalIntegral (g := fun u v ↦
        Real.exp (-lam * (2 * t - u - v)) * fbmCov H (Real.toNNReal u) (Real.toNNReal v))
      ((Real.continuous_exp.comp (continuous_const.mul
        ((continuous_const.sub continuous_fst).sub continuous_snd))).mul hfbm_cont) ht
    simpa only [hR_var] using
      (tendsto_const_nhds.sub (h1.const_mul (2 * lam))).add (h2.const_mul (lam ^ 2))
  have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ R n ω) atTop (𝓝 (fouPathwiseConv lam B t ω)) := by
    filter_upwards [hB.ae_continuous] with ω hω; rw [fouPathwiseConv_def]
    have hfc : Continuous (fun s : ℝ ↦ Real.exp (-lam * (t - s)) * B (Real.toNNReal s) ω) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (hω.comp continuous_real_toNNReal)
    simpa only [R, fouRiemannApprox, mul_assoc] using
      tendsto_const_nhds.sub ((tendsto_riemannSum_intervalIntegral hfc ht).const_mul lam)
  have haemeas := aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hR_gauss n).aemeasurable)
    hae_lim
  refine ⟨haemeas, ?_⟩
  have : IsProbabilityMeasure (P.map (fouPathwiseConv lam B t)) :=
    (Measure.isProbabilityMeasure_map_iff haemeas).mpr inferInstance
  apply Measure.ext_of_charFun; ext ξ
  have hchar_R (n : ℕ) :
      charFun (P.map (R n)) ξ = Complex.exp (-((Var[R n; P] : ℂ) * (ξ : ℂ) ^ 2 / 2)) := by
    rw [(hR_gauss n).map_eq_gaussianReal, hR_mean n, charFun_gaussianReal,
      Real.coe_toNNReal _ (variance_nonneg _ _)]; simp
  have hchar_target : Tendsto (fun n : ℕ ↦ charFun (P.map (R n)) ξ) atTop
      (𝓝 (charFun (gaussianReal 0 (Real.toNNReal (fouVariance lam 1 H t))) ξ)) := by
    rw [charFun_gaussianReal, Real.coe_toNNReal _ (fouVariance_nonneg hlam hH0 ht 1)]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, hchar_R]
    exact ((by fun_prop : Continuous fun v : ℝ ↦
      Complex.exp (-((v : ℂ) * (ξ : ℂ) ^ 2 / 2))).tendsto _).comp hvar_lim
  have hc : Continuous (fun y : ℝ ↦ Complex.exp ((ξ : ℂ) * (y : ℂ) * Complex.I)) := by fun_prop
  have hchar_dct : Tendsto (fun n : ℕ ↦ charFun (P.map (R n)) ξ) atTop
      (𝓝 (charFun (P.map (fouPathwiseConv lam B t)) ξ)) := by
    simp_rw [charFun_apply_real, integral_map (hR_gauss _).aemeasurable hc.aestronglyMeasurable,
      integral_map haemeas hc.aestronglyMeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ hc.comp_aestronglyMeasurable (hR_gauss n).aemeasurable.aestronglyMeasurable)
      (integrable_const 1) (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [show (ξ : ℂ) * (R n ω : ℂ) * Complex.I = ((ξ * R n ω : ℝ) : ℂ) * Complex.I by
          push_cast; rfl]
        exact (Complex.norm_exp_ofReal_mul_I _).le)
      (hae_lim.mono fun ω hω ↦ (hc.tendsto _).comp hω)
  exact tendsto_nhds_unique hchar_dct hchar_target

/-- Exact finite-time normal marginal law $X^{\varepsilon,H}_t(x) \sim
\mathcal{N}(m_t(x), \sigma^2(t; \varepsilon, H))$ (`foup_arxiv.tex`). -/
theorem map_fouProcess_eq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion H B P)
    {lam t : ℝ} (hlam : 0 < lam) (hH0 : 0 < H) (ht : 0 ≤ t) (ε x : ℝ) :
    P.map (fouProcess lam ε B x t) =
      gaussianReal (fouMean lam t x) (Real.toNNReal (fouVariance lam ε H t)) := by
  have hconv := hasLaw_fouPathwiseConv hB hlam hH0 ht
  rw [funext fun ω ↦ fouProcess_def lam ε B x t ω,
    show (fun ω ↦ fouMean lam t x + ε * fouPathwiseConv lam B t ω) =
      (fun z : ℝ ↦ fouMean lam t x + ε * z) ∘ fouPathwiseConv lam B t from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hconv.aemeasurable,
    hconv.map_eq, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  congr 1; · ring
  · apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (fouVariance_nonneg hlam hH0 ht 1),
      Real.coe_toNNReal _ (fouVariance_nonneg hlam hH0 ht ε), fouVariance_def, fouVariance_def]
    ring

private lemma tendsto_fouMean_atTop {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ fouMean lam t x) atTop (𝓝 0) := by
  rw [funext fun t ↦ fouMean_def lam t x]
  simpa using (tendsto_exp_neg_mul_atTop hlam).mul_const x

/-- Ergodic convergence in total variation distance (`foup_arxiv.tex`). -/
theorem fou_ergodicity_tv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion H B P) {lam ε : ℝ} (hlam : 0 < lam)
    (hε : 0 < ε) (hH0 : 0 < H) (hH1 : H < 1) (x : ℝ) :
    Tendsto (fouTvDiscrepancy P lam ε H B x) atTop (𝓝 0) := by
  have hv := (continuous_real_toNNReal.tendsto _).comp (tendsto_fouVariance_atTop hlam hH0 hH1 ε)
  have hv₀ :=
    (Real.toNNReal_pos.mpr (mul_pos (sq_pos_of_pos hε) (fouStationaryVar_pos hlam hH0))).ne'
  refine (tendsto_probTvDist_gaussianReal (tendsto_fouMean_atTop hlam x) hv hv₀).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [fouTvDiscrepancy_def, map_fouProcess_eq_gaussianReal hB hlam hH0 ht ε x, fouLimitLaw_def]
  rfl

/-- Ergodic convergence in Wasserstein-$p$ distance (`foup_arxiv.tex`). -/
theorem fou_ergodicity_wasserstein {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion H B P) {lam p : ℝ} (hlam : 0 < lam)
    (hH0 : 0 < H) (hH1 : H < 1) (hp : 1 ≤ p) (ε x : ℝ) :
    Tendsto (fun t : ℝ ↦ wassersteinDist p (P.map (fouProcess lam ε B x t)) (fouLimitLaw lam ε H))
      atTop (𝓝 0) := by
  have hv := (continuous_real_toNNReal.tendsto _).comp (tendsto_fouVariance_atTop hlam hH0 hH1 ε)
  refine (tendsto_wassersteinDist_gaussianReal hp (tendsto_fouMean_atTop hlam x) hv).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [map_fouProcess_eq_gaussianReal hB hlam hH0 ht ε x, fouLimitLaw_def]; rfl

/-! ### 4. Total Variation Cut-Off (Theorem 2.2 and Remark 2.3) -/

private lemma tendsto_baseCutoffTime_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (baseCutoffTime lam) (𝓝[>] (0 : ℝ)) atTop := by
  rw [funext fun ε ↦ baseCutoffTime_def lam ε]
  exact Filter.Tendsto.const_mul_atTop (inv_pos.mpr hlam)
    (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)

private lemma tendsto_add_atTop_of_nhds {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {c : ℝ}
    (hf : Tendsto f l atTop) (hg : Tendsto g l (𝓝 c)) : Tendsto (fun i ↦ f i + g i) l atTop :=
  tendsto_atTop_mono' l ((hg.eventually (lt_mem_nhds (sub_one_lt c))).mono fun _ hi ↦ by
      dsimp only [Function.comp_apply, id_eq]; linarith)
    ((tendsto_atTop_add_const_right atTop (c - 1) tendsto_id).comp hf)

private lemma inv_mul_fouMean_baseCutoffTime_add {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (s x : ℝ) : ε⁻¹ * fouMean lam (baseCutoffTime lam ε + s) x = Real.exp (-lam * s) * x := by
  rw [fouMean_def, baseCutoffTime_def,
    show -lam * (lam⁻¹ * Real.log ε⁻¹ + s) = -Real.log ε⁻¹ + -lam * s by
      field_simp [hlam.ne']; ring,
    Real.exp_add, Real.exp_neg, Real.exp_log (inv_pos.mpr hε), inv_inv]
  field_simp [hε.ne']

private lemma fouGaussian_rescale_var {lam ε H t : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (hH0 : 0 < H) (ht : 0 ≤ t) :
    NNReal.mk ((ε⁻¹) ^ 2) (sq_nonneg _) * Real.toNNReal (fouVariance lam ε H t) =
      Real.toNNReal (fouVariance lam 1 H t) ∧
    NNReal.mk ((ε⁻¹) ^ 2) (sq_nonneg _) * Real.toNNReal (ε ^ 2 * fouStationaryVar lam H) =
      Real.toNNReal (fouStationaryVar lam H) := by
  have hR0 : 0 ≤ fouStationaryVar lam H := (fouStationaryVar_pos hlam hH0).le
  refine ⟨NNReal.eq ?_, NNReal.eq ?_⟩
  · rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (fouVariance_nonneg hlam hH0 ht ε),
      Real.coe_toNNReal _ (fouVariance_nonneg hlam hH0 ht 1), fouVariance_def, fouVariance_def]
    field_simp [hε.ne']
  · rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg ε) hR0),
      Real.coe_toNNReal _ hR0]; field_simp [hε.ne']

private lemma fouGaussian_rescale_tv {lam ε H t x : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (hH0 : 0 < H) (ht : 0 ≤ t) :
    probTvDist (gaussianReal (fouMean lam t x) (Real.toNNReal (fouVariance lam ε H t)))
        (fouLimitLaw lam ε H) =
      probTvDist (gaussianReal (ε⁻¹ * fouMean lam t x) (Real.toNNReal (fouVariance lam 1 H t)))
        (gaussianReal 0 (Real.toNNReal (fouStationaryVar lam H))) := by
  obtain ⟨hv1, hv2⟩ := fouGaussian_rescale_var hlam hε hH0 ht
  rw [fouLimitLaw_def, ← probTvDist_map_mul_left (inv_ne_zero hε.ne'),
    gaussianReal_map_const_mul, gaussianReal_map_const_mul, mul_zero, hv1, hv2]

private lemma tendsto_fouCutoffMeanVar {ι : Type*} {l : Filter ι} {εF wF : ι → ℝ}
    {lam H w : ℝ} (hlam : 0 < lam) (hH0 : 0 < H) (hH1 : H < 1)
    (hε : Tendsto εF l (𝓝[>] (0 : ℝ))) (hw : Tendsto wF l (𝓝 w)) (x r : ℝ) :
    Tendsto (fun i ↦ baseCutoffTime lam (εF i) + r * wF i) l atTop ∧
    Tendsto (fun i ↦ Real.exp (-lam * (r * wF i)) * x) l (𝓝 (Real.exp (-lam * r * w) * x)) ∧
    Tendsto (fun i ↦ Real.toNNReal (fouVariance lam 1 H (baseCutoffTime lam (εF i) + r * wF i)))
      l (𝓝 (Real.toNNReal (fouStationaryVar lam H))) := by
  have htF := tendsto_add_atTop_of_nhds ((tendsto_baseCutoffTime_atTop hlam).comp hε)
    (hw.const_mul r)
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (-lam * (r * u)) * x) := by fun_prop
  have hv1 := (continuous_real_toNNReal.tendsto _).comp (tendsto_fouVariance_atTop hlam hH0 hH1 1)
  rw [one_pow, one_mul] at hv1
  exact ⟨htF, by simpa [Function.comp_def, mul_assoc] using (hcont.tendsto w).comp hw,
    hv1.comp htF⟩

private lemma tendsto_fouGaussian_cutoff_tv {ι : Type*} {l : Filter ι} {εF wF : ι → ℝ}
    {lam H w x r : ℝ} (hlam : 0 < lam) (hH0 : 0 < H) (hH1 : H < 1)
    (hε : Tendsto εF l (𝓝[>] (0 : ℝ))) (hw : Tendsto wF l (𝓝 w)) :
    Tendsto (fun i ↦ probTvDist
        (gaussianReal (fouMean lam (baseCutoffTime lam (εF i) + r * wF i) x)
          (Real.toNNReal (fouVariance lam (εF i) H (baseCutoffTime lam (εF i) + r * wF i))))
        (fouLimitLaw lam (εF i) H)) l (𝓝 (fouTvCutoffCurve lam H w x r)) := by
  obtain ⟨htF, hm, hv⟩ := tendsto_fouCutoffMeanVar hlam hH0 hH1 hε hw x r
  set m₀ : ℝ := Real.exp (-lam * r * w) * x
  set v₀ : ℝ≥0 := Real.toNNReal (fouStationaryVar lam H)
  have hv₀ : v₀ ≠ 0 := (Real.toNNReal_pos.mpr (fouStationaryVar_pos hlam hH0)).ne'
  let m : ι → ℝ := fun i ↦ Real.exp (-lam * (r * wF i)) * x
  let v : ι → ℝ≥0 := fun i ↦
    Real.toNNReal (fouVariance lam 1 H (baseCutoffTime lam (εF i) + r * wF i))
  have hlim0 : Tendsto (fun i ↦ |probTvDist (gaussianReal (m i) (v i)) (gaussianReal 0 v₀) -
      fouTvCutoffCurve lam H w x r|) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_probTvDist_gaussianReal hm hv hv₀) (fun _ ↦ abs_nonneg _) fun i ↦ ?_
    rw [fouTvCutoffCurve_def]
    have h1 := probTvDist_triangle (gaussianReal (m i) (v i)) (gaussianReal m₀ v₀)
      (gaussianReal 0 v₀)
    have h2 := probTvDist_triangle (gaussianReal m₀ v₀) (gaussianReal (m i) (v i))
      (gaussianReal 0 v₀)
    rw [probTvDist_comm (gaussianReal m₀ v₀) (gaussianReal (m i) (v i))] at h2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  refine (tendsto_iff_norm_sub_tendsto_zero.mpr
    (by simpa only [Real.norm_eq_abs] using hlim0)).congr' ?_
  filter_upwards [hε.eventually self_mem_nhdsWithin, htF.eventually (eventually_ge_atTop 0)]
    with i hε_i ht_i
  dsimp only [m, v, v₀]; rw [← inv_mul_fouMean_baseCutoffTime_add hlam hε_i (r * wF i) x,
    ← fouGaussian_rescale_tv hlam hε_i hH0 ht_i]

/-- Error-function formula for `fouTvCutoffCurve` (`foup_arxiv.tex`, Remark 2.3). -/
theorem fouTvCutoffCurve_eq_erf {lam H : ℝ} (hlam : 0 < lam) (hH0 : 0 < H) (w x r : ℝ) :
    fouTvCutoffCurve lam H w x r = TauCeti.Real.erf
      (|x| * Real.exp (-lam * r * w) / (2 * Real.sqrt (2 * fouStationaryVar lam H))) := by
  have hR : 0 < fouStationaryVar lam H := fouStationaryVar_pos hlam hH0
  rw [fouTvCutoffCurve_def, probTvDist_gaussianReal_zero_eq_erf _ (Real.toNNReal_pos.mpr hR).ne',
    Real.coe_toNNReal _ hR.le, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm _ |x|]

/-- Gaussian integral formula for `fouTvCutoffCurve` (`foup_arxiv.tex`). -/
theorem fouTvCutoffCurve_eq_integral {lam H : ℝ} (hlam : 0 < lam) (hH0 : 0 < H) (w x r : ℝ) :
    fouTvCutoffCurve lam H w x r = (2 / Real.sqrt (2 * Real.pi)) *
      ∫ y in (0 : ℝ)..(|x| * Real.exp (-lam * r * w) /
        (2 * Real.sqrt (fouStationaryVar lam H))), Real.exp (-(y ^ 2) / 2) := by
  have hR : 0 < fouStationaryVar lam H := fouStationaryVar_pos hlam hH0
  rw [fouTvCutoffCurve_def, probTvDist_gaussianReal_zero _ (Real.toNNReal_pos.mpr hR).ne',
    Real.coe_toNNReal _ hR.le, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm _ |x|]

/-- Total-variation cut-off convergence (`foup_arxiv.tex`, Theorem 2.2). -/
theorem fou_cutoff_tv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion H B P) {lam w x : ℝ} {wF : ℝ → ℝ}
    (hlam : 0 < lam) (hH0 : 0 < H) (hH1 : H < 1) (hx : x ≠ 0) (hw_pos : 0 < w)
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    (∀ r : ℝ, Tendsto (fun ε ↦ fouTvDiscrepancy P lam ε H B x (baseCutoffTime lam ε + r * wF ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (fouTvCutoffCurve lam H w x r))) ∧
    Tendsto (fouTvCutoffCurve lam H w x) atBot (𝓝 1) ∧
    Tendsto (fouTvCutoffCurve lam H w x) atTop (𝓝 0) := by
  have hR : 0 < fouStationaryVar lam H := fouStationaryVar_pos hlam hH0
  set c : ℝ := |x| / (2 * Real.sqrt (2 * fouStationaryVar lam H))
  have hc_pos : 0 < c := div_pos (abs_pos.mpr hx) (by positivity)
  have hcurve_eq : fouTvCutoffCurve lam H w x =
      fun r ↦ TauCeti.Real.erf (c * Real.exp (-(lam * w) * r)) := funext fun r ↦ by
    rw [fouTvCutoffCurve_eq_erf hlam hH0, show -lam * r * w = -(lam * w) * r by ring]
    congr 1; dsimp [c]; ring
  refine ⟨fun r ↦ ?_, ?_, ?_⟩
  · have htF := tendsto_add_atTop_of_nhds (tendsto_baseCutoffTime_atTop hlam) (hw.const_mul r)
    refine (tendsto_fouGaussian_cutoff_tv hlam hH0 hH1 tendsto_id hw).congr' ?_
    filter_upwards [htF.eventually (eventually_ge_atTop 0)] with ε hε_t
    rw [fouTvDiscrepancy_def, map_fouProcess_eq_gaussianReal hB hlam hH0 hε_t ε x]; rfl
  · rw [hcurve_eq]
    exact TauCeti.Real.tendsto_erf_atTop.comp (Filter.Tendsto.const_mul_atTop hc_pos <|
      Real.tendsto_exp_atTop.comp <|
        (Filter.Tendsto.const_mul_atTop (mul_pos hlam hw_pos) tendsto_neg_atBot_atTop).congr
          fun _ ↦ by ring)
  · rw [hcurve_eq]
    have h0 : Tendsto (fun r : ℝ ↦ c * Real.exp (-(lam * w) * r)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_atTop (mul_pos hlam hw_pos)).const_mul c
    simpa [Function.comp_def] using (TauCeti.Real.continuous_erf.tendsto 0).comp h0

/-- Abstract profile cut-off (`HasProfileCutoff`) for the univariate fOU total-variation
discrepancy (`foup_arxiv.tex`, Theorem 2.2). -/
theorem hasProfileCutoff_fouTv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion H B P) {lam w x : ℝ} {wF : ℝ → ℝ}
    (hlam : 0 < lam) (hH0 : 0 < H) (hH1 : H < 1) (hx : x ≠ 0) (hw_pos : 0 < w)
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    HasProfileCutoff (fun ε t ↦ fouTvDiscrepancy P lam ε H B x t)
      (baseCutoffTime lam) wF (fouTvCutoffCurve lam H w x) 1 := by
  obtain ⟨hprof, hbot, htop⟩ := fou_cutoff_tv hB hlam hH0 hH1 hx hw_pos hw
  have hR : 0 < fouStationaryVar lam H := fouStationaryVar_pos hlam hH0
  rw [hasProfileCutoff_iff]
  refine ⟨hw.eventually (lt_mem_nhds hw_pos), tendsto_baseCutoffTime_atTop hlam,
    hw.div_atTop (tendsto_baseCutoffTime_atTop hlam), ?_, fun r ↦ ?_, fun r ↦ ?_,
    hprof, htop, ?_, zero_lt_one⟩
  · rw [funext fun r ↦ fouTvCutoffCurve_eq_erf hlam hH0 w x r]; fun_prop
  · rw [fouTvCutoffCurve_eq_erf hlam hH0]
    exact TauCeti.Real.erf_pos
      (div_pos (mul_pos (abs_pos.mpr hx) (Real.exp_pos _)) (by positivity))
  · rw [fouTvCutoffCurve_def]; exact ENNReal.ofReal_le_one.mpr (probTvDist_le_one _ _)
  · simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp hbot

/-! ### 5. Wasserstein-$p$ Cut-Off (Theorem 2.4 and Remark 2.5) -/

private lemma fouGaussian_rescale_wp {p lam ε H t x : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (hH0 : 0 < H) (ht : 0 ≤ t) :
    ε⁻¹ * wassersteinDist p
        (gaussianReal (fouMean lam t x) (Real.toNNReal (fouVariance lam ε H t)))
        (fouLimitLaw lam ε H) =
      wassersteinDist p
        (gaussianReal (ε⁻¹ * fouMean lam t x) (Real.toNNReal (fouVariance lam 1 H t)))
        (gaussianReal 0 (Real.toNNReal (fouStationaryVar lam H))) := by
  obtain ⟨hv1, hv2⟩ := fouGaussian_rescale_var hlam hε hH0 ht; rw [fouLimitLaw_def]
  have hscale := wassersteinDist_map_mul_left p ε⁻¹
    (gaussianReal (fouMean lam t x) (Real.toNNReal (fouVariance lam ε H t)))
    (gaussianReal 0 (Real.toNNReal (ε ^ 2 * fouStationaryVar lam H)))
  rw [abs_of_pos (inv_pos.mpr hε), gaussianReal_map_const_mul, gaussianReal_map_const_mul,
    mul_zero, hv1, hv2] at hscale; exact hscale.symm

private lemma hasFiniteMoment_gaussianReal (p m : ℝ) (v : ℝ≥0) :
    TauCeti.HasFiniteMoment (ENNReal.ofReal p) (gaussianReal m v) := by
  simpa [Measure.map_id] using hasFiniteMoment_map_of_memLp
    ((IsGaussian.hasGaussianLaw_id (μ := gaussianReal m v)).memLp ENNReal.ofReal_ne_top)

private lemma tendsto_fouGaussian_cutoff_wp {ι : Type*} {l : Filter ι} {εF wF : ι → ℝ}
    {p lam H w x r : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam) (hH0 : 0 < H) (hH1 : H < 1)
    (hε : Tendsto εF l (𝓝[>] (0 : ℝ))) (hw : Tendsto wF l (𝓝 w)) :
    Tendsto (fun i ↦ (εF i)⁻¹ * wassersteinDist p
        (gaussianReal (fouMean lam (baseCutoffTime lam (εF i) + r * wF i) x)
          (Real.toNNReal (fouVariance lam (εF i) H (baseCutoffTime lam (εF i) + r * wF i))))
        (fouLimitLaw lam (εF i) H)) l (𝓝 (fouWpCutoffCurve p lam H w x r)) := by
  obtain ⟨htF, hm, hv⟩ := tendsto_fouCutoffMeanVar hlam hH0 hH1 hε hw x r
  set m₀ : ℝ := Real.exp (-lam * r * w) * x
  set v₀ : ℝ≥0 := Real.toNNReal (fouStationaryVar lam H)
  let m : ι → ℝ := fun i ↦ Real.exp (-lam * (r * wF i)) * x
  let v : ι → ℝ≥0 := fun i ↦
    Real.toNNReal (fouVariance lam 1 H (baseCutoffTime lam (εF i) + r * wF i))
  have hlim0 : Tendsto (fun i ↦
      |wassersteinDist p (gaussianReal (m i) (v i)) (gaussianReal 0 v₀) -
        fouWpCutoffCurve p lam H w x r|) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_wassersteinDist_gaussianReal hp hm hv) (fun _ ↦ abs_nonneg _) fun i ↦ ?_
    rw [fouWpCutoffCurve_def]
    have h1 := wassersteinDist_triangle hp (hasFiniteMoment_gaussianReal p (m i) (v i))
      (hasFiniteMoment_gaussianReal p m₀ v₀) (hasFiniteMoment_gaussianReal p 0 v₀)
    have h2 := wassersteinDist_triangle hp (hasFiniteMoment_gaussianReal p m₀ v₀)
      (hasFiniteMoment_gaussianReal p (m i) (v i)) (hasFiniteMoment_gaussianReal p 0 v₀)
    rw [wassersteinDist_comm p (gaussianReal m₀ v₀) (gaussianReal (m i) (v i))] at h2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  refine (tendsto_iff_norm_sub_tendsto_zero.mpr
    (by simpa only [Real.norm_eq_abs] using hlim0)).congr' ?_
  filter_upwards [hε.eventually self_mem_nhdsWithin, htF.eventually (eventually_ge_atTop 0)]
    with i hε_i ht_i
  dsimp only [m, v, v₀]; rw [← inv_mul_fouMean_baseCutoffTime_add hlam hε_i (r * wF i) x,
    ← fouGaussian_rescale_wp hlam hε_i hH0 ht_i]

/-- Universal exponential formula $\mathcal{P}^H_{\mathcal{W}_p}(r) = e^{-\lambda r w} |x|$ for
all $p \ge 1$ (`foup_arxiv.tex`, Remark 2.5). -/
theorem fouWpCutoffCurve_eq_exp_mul_abs {p : ℝ} (hp : 1 ≤ p) (lam H w x r : ℝ) :
    fouWpCutoffCurve p lam H w x r = Real.exp (-lam * r * w) * |x| := by
  rw [fouWpCutoffCurve_def]
  have hs := gaussianReal_map_const_add (μ := 0) (v := Real.toNNReal (fouStationaryVar lam H))
    (Real.exp (-lam * r * w) * x)
  rw [zero_add] at hs; rw [← hs, wassersteinDist_map_add_left_self hp, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]

/-- Wasserstein-$p$ cut-off convergence (`foup_arxiv.tex`, Theorem 2.4). -/
theorem fou_cutoff_wasserstein {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion H B P) {p lam w : ℝ} {wF : ℝ → ℝ}
    (hlam : 0 < lam) (hH0 : 0 < H) (hH1 : H < 1) (hp : 1 ≤ p)
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) (x r : ℝ) :
    Tendsto (fun ε ↦ fouWpDiscrepancy P p lam ε H B x (baseCutoffTime lam ε + r * wF ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (fouWpCutoffCurve p lam H w x r)) := by
  have htF := tendsto_add_atTop_of_nhds (tendsto_baseCutoffTime_atTop hlam) (hw.const_mul r)
  refine (tendsto_fouGaussian_cutoff_wp hp hlam hH0 hH1 tendsto_id hw).congr' ?_
  filter_upwards [htF.eventually (eventually_ge_atTop 0)] with ε hε_t
  rw [fouWpDiscrepancy_def, map_fouProcess_eq_gaussianReal hB hlam hH0 hε_t ε x]; rfl

/-- Boundary limits $\lim_{r \to -\infty} \mathcal{P}^H_{\mathcal{W}_p}(r) = +\infty$ and
$\lim_{r \to +\infty} \mathcal{P}^H_{\mathcal{W}_p}(r) = 0$. -/
theorem fou_cutoff_wasserstein_limits {p lam w x : ℝ} (hlam : 0 < lam) (hp : 1 ≤ p)
    (hx : x ≠ 0) (hw_pos : 0 < w) (H : ℝ) :
    Tendsto (fouWpCutoffCurve p lam H w x) atBot atTop ∧
    Tendsto (fouWpCutoffCurve p lam H w x) atTop (𝓝 0) := by
  rw [show fouWpCutoffCurve p lam H w x = fun r ↦ Real.exp (-(lam * w) * r) * |x| from
    funext fun r ↦ by rw [fouWpCutoffCurve_eq_exp_mul_abs hp]; congr 2; ring]
  refine ⟨Filter.Tendsto.atTop_mul_const (abs_pos.mpr hx) <| Real.tendsto_exp_atTop.comp <|
      (Filter.Tendsto.const_mul_atTop (mul_pos hlam hw_pos) tendsto_neg_atBot_atTop).congr
        fun _ ↦ by ring,
    by simpa using (tendsto_exp_neg_mul_atTop (mul_pos hlam hw_pos)).mul_const |x|⟩

/-- Abstract profile cut-off (`HasProfileCutoff` with diameter $\infty$) for the renormalized
Wasserstein-$p$ discrepancy when $x \ne 0$ (`foup_arxiv.tex`, Theorem 2.4). -/
theorem hasProfileCutoff_fouWp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion H B P) {p lam w x : ℝ} {wF : ℝ → ℝ}
    (hlam : 0 < lam) (hH0 : 0 < H) (hH1 : H < 1) (hp : 1 ≤ p) (hx : x ≠ 0) (hw_pos : 0 < w)
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    HasProfileCutoff (fun ε t ↦ fouWpDiscrepancy P p lam ε H B x t)
      (baseCutoffTime lam) wF (fouWpCutoffCurve p lam H w x) ⊤ := by
  obtain ⟨hbot, htop⟩ := fou_cutoff_wasserstein_limits hlam hp hx hw_pos H
  rw [hasProfileCutoff_iff]
  refine ⟨hw.eventually (lt_mem_nhds hw_pos), tendsto_baseCutoffTime_atTop hlam,
    hw.div_atTop (tendsto_baseCutoffTime_atTop hlam), ?_, fun r ↦ ?_, fun _ ↦ le_top,
    fou_cutoff_wasserstein hB hlam hH0 hH1 hp hw x, htop,
    ENNReal.tendsto_ofReal_atTop.comp hbot, ENNReal.zero_lt_top⟩
  · rw [funext fun r ↦ fouWpCutoffCurve_eq_exp_mul_abs hp lam H w x r]; fun_prop
  · rw [fouWpCutoffCurve_eq_exp_mul_abs hp]; exact mul_pos (Real.exp_pos _) (abs_pos.mpr hx)

/-! ### 6. Empirical Sample Mean of i.i.d. fOU Processes and Non-Vacuity (Subsection 4.3) -/

/-- Empirical sample average $S^{H,N}_t(x) = \frac{1}{N} \sum_{j=1}^N X^{H,j}_t(x)$ of $N$
unit-noise fOU processes (`foup_arxiv.tex`, Subsection 4.3). -/
def fouSampleAverage {Ω : Type*} {N : ℕ} (lam : ℝ) (B : Fin N → ℝ≥0 → Ω → ℝ) (x t : ℝ) (ω : Ω) :
    ℝ := (N : ℝ)⁻¹ * ∑ j : Fin N, fouProcess lam 1 (B j) x t ω

theorem fouSampleAverage_def {Ω : Type*} {N : ℕ} (lam : ℝ) (B : Fin N → ℝ≥0 → Ω → ℝ)
    (x t : ℝ) (ω : Ω) :
    fouSampleAverage lam B x t ω = (N : ℝ)⁻¹ * ∑ j : Fin N, fouProcess lam 1 (B j) x t ω := by rfl

/-- Normalized empirical sum $\widetilde{B}^H_t = \frac{1}{\sqrt{N}} \sum_{j=1}^N B^{H,j}_t$. -/
def fbmNormalizedSum {Ω : Type*} {N : ℕ} (B : Fin N → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (Real.sqrt N)⁻¹ * ∑ j : Fin N, B j t ω

theorem fbmNormalizedSum_def {Ω : Type*} {N : ℕ} (B : Fin N → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    fbmNormalizedSum B t ω = (Real.sqrt N)⁻¹ * ∑ j : Fin N, B j t ω := by rfl

/-- Cut-off time scale $t_{1/\sqrt{N}} = \frac{1}{2\lambda} \ln(N)$ (`foup_arxiv.tex`, L704). -/
theorem baseCutoffTime_one_div_sqrt (lam : ℝ) (N : ℕ) :
    baseCutoffTime lam (1 / Real.sqrt N) = (1 / (2 * lam)) * Real.log N := by
  rw [baseCutoffTime_def, one_div, inv_inv, Real.log_sqrt (Nat.cast_nonneg N)]; ring

/-- Pathwise identity $S^{H,N}_t(x) = X^{1/\sqrt{N}, H}_t(x)$ for continuous sample paths. -/
theorem fouSampleAverage_eq_fouProcess_of_continuous {Ω : Type*} {N : ℕ} (hN : 0 < N)
    {B : Fin N → ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : ∀ j : Fin N, Continuous (B j · ω)) (lam x t : ℝ) :
    fouSampleAverage lam B x t ω =
      fouProcess lam (1 / Real.sqrt N) (fbmNormalizedSum B) x t ω := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hint (j : Fin N) : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (-lam * (t - s)) * B j (Real.toNNReal s) ω) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      ((hcont j).comp continuous_real_toNNReal)).intervalIntegrable 0 t
  rw [fouSampleAverage_def, fouProcess_def, fouPathwiseConv_def, fbmNormalizedSum_def]
  simp_rw [fouProcess_def, one_mul, fouPathwiseConv_def, fbmNormalizedSum_def]
  have hsum_int : (∫ s in (0 : ℝ)..t,
        Real.exp (-lam * (t - s)) * ((Real.sqrt N)⁻¹ * ∑ j : Fin N, B j (Real.toNNReal s) ω)) =
      (Real.sqrt N)⁻¹ * ∑ j : Fin N,
        ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * B j (Real.toNNReal s) ω := by
    simp_rw [mul_left_comm (Real.exp _) (Real.sqrt N)⁻¹]; rw [intervalIntegral.integral_const_mul]
    congr 1; simp_rw [Finset.mul_sum]; exact intervalIntegral.integral_finsetSum fun j _ ↦ hint j
  rw [hsum_int, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, mul_add,
    inv_mul_cancel_left₀ hN_pos.ne', show (N : ℝ)⁻¹ = (1 / Real.sqrt N) * (Real.sqrt N)⁻¹ by
      rw [one_div, ← mul_inv, Real.mul_self_sqrt hN_pos.le]]; ring

/-- Normalized sum $\widetilde{B}^H = \frac{1}{\sqrt{N}} \sum_{j=1}^N B^{H,j}$ of $N$ independent
fBMs is an fBM of Hurst index $H$ (`foup_arxiv.tex`, line 703). -/
theorem isFractionalBrownianMotion_fbmNormalizedSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} (hN : 0 < N) {H : ℝ} {B : Fin N → ℝ≥0 → Ω → ℝ}
    (hB : ∀ j : Fin N, IsFractionalBrownianMotion H (B j) P)
    (hindep : iIndepFun (fun j ω t ↦ B j t ω) P) :
    IsFractionalBrownianMotion H (fbmNormalizedSum B) P where
  isGaussianProcess := ⟨fun I ↦ by
    have : IsProbabilityMeasure P := (hB ⟨0, hN⟩).isProbabilityMeasure
    refine ((ProbabilityTheory.iIndepFun.hasGaussianLaw_fun_sum
      (fun j ↦ (hB j).isGaussianProcess.hasGaussianLaw I)
      (hindep.comp (fun _ ↦ I.restrict) (fun _ ↦ Finset.measurable_restrict I))).fun_smul
      (Real.sqrt N)⁻¹).congr (Eventually.of_forall fun ω ↦ ?_)
    ext u; simp [fbmNormalizedSum_def]⟩
  integral_eval t := by
    simp_rw [fbmNormalizedSum_def]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hB j).integrable_eval t]
    simp [(hB _).integral_eval t]
  covariance_eval s t := by
    have : IsProbabilityMeasure P := (hB ⟨0, hN⟩).isProbabilityMeasure
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hm (j : Fin N) (u : ℝ≥0) : MemLp (B j u) 2 P :=
      ((hB j).isGaussianProcess.hasGaussianLaw_eval u).memLp_two
    change cov[fun ω ↦ (Real.sqrt N)⁻¹ * ∑ j : Fin N, B j s ω,
      fun ω ↦ (Real.sqrt N)⁻¹ * ∑ k : Fin N, B k t ω; P] = fbmCov H s t
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_fun_sum_fun_sum' (fun j _ ↦ hm j s) (fun k _ ↦ hm k t)]
    have hinner (j : Fin N) : (∑ k : Fin N, cov[B j s, B k t; P]) = fbmCov H s t := by
      rw [Finset.sum_eq_single j]
      · exact (hB j).covariance_eval s t
      · intro k _ hkj; exact ((hindep.indepFun hkj.symm).comp (measurable_pi_apply s)
          (measurable_pi_apply t)).covariance_eq_zero (hm j s) (hm k t)
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hN_pos.le, inv_mul_cancel_left₀ hN_pos.ne']
  ae_continuous := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hB j).ae_continuous] with ω hω
    rw [funext fun t ↦ fbmNormalizedSum_def B t ω]; exact continuous_const.mul (by fun_prop)

/-- Almost-sure equality between `fouSampleAverage` and `fouProcess` on `fbmNormalizedSum B`. -/
theorem fouSampleAverage_ae_eq_fouProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 0 < N) {H : ℝ} {B : Fin N → ℝ≥0 → Ω → ℝ}
    (hB : ∀ j : Fin N, IsFractionalBrownianMotion H (B j) P) (lam x t : ℝ) :
    fouSampleAverage lam B x t =ᵐ[P]
      fouProcess lam (1 / Real.sqrt N) (fbmNormalizedSum B) x t := by
  filter_upwards [ae_all_iff.mpr fun j ↦ (hB j).ae_continuous] with ω hω
  exact fouSampleAverage_eq_fouProcess_of_continuous hN hω lam x t

/-- Law identity between `fouSampleAverage` and `fouProcess` driven by `fbmNormalizedSum B`. -/
theorem map_fouSampleAverage_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (hN : 0 < N) {H : ℝ} {B : Fin N → ℝ≥0 → Ω → ℝ}
    (hB : ∀ j : Fin N, IsFractionalBrownianMotion H (B j) P) (lam x t : ℝ) :
    P.map (fouSampleAverage lam B x t) =
      P.map (fouProcess lam (1 / Real.sqrt N) (fbmNormalizedSum B) x t) :=
  Measure.map_congr (fouSampleAverage_ae_eq_fouProcess hN hB lam x t)

private lemma tendsto_one_div_sqrt_succ_nhdsGT_zero :
    Tendsto (fun N : ℕ ↦ 1 / Real.sqrt ((N : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop <| Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop),
    Eventually.of_forall fun N ↦ show (0 : ℝ) < 1 / Real.sqrt ((N : ℝ) + 1) by positivity⟩

private lemma eventually_map_fouSampleAverage_cutoff {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {H : ℝ} {B : ∀ N, Fin (N + 1) → ℝ≥0 → Ω N → ℝ}
    (hB : ∀ N j, IsFractionalBrownianMotion H (B N j) (P N))
    (hindep : ∀ N, iIndepFun (fun j ω t ↦ B N j t ω) (P N))
    {lam w : ℝ} {wSeq : ℕ → ℝ} (hlam : 0 < lam) (hH0 : 0 < H) (hw : Tendsto wSeq atTop (𝓝 w))
    (x r : ℝ) : ∀ᶠ N : ℕ in atTop, (P N).map (fouSampleAverage lam (B N) x
        ((1 / (2 * lam)) * Real.log ((N : ℝ) + 1) + r * wSeq N)) =
      gaussianReal
        (fouMean lam (baseCutoffTime lam (1 / Real.sqrt ((N : ℝ) + 1)) + r * wSeq N) x)
        (Real.toNNReal (fouVariance lam (1 / Real.sqrt ((N : ℝ) + 1)) H
          (baseCutoffTime lam (1 / Real.sqrt ((N : ℝ) + 1)) + r * wSeq N))) := by
  let εSeq : ℕ → ℝ := fun N ↦ 1 / Real.sqrt ((N : ℝ) + 1)
  have htF : Tendsto (fun N ↦ baseCutoffTime lam (εSeq N) + r * wSeq N) atTop atTop :=
    tendsto_add_atTop_of_nhds
      ((tendsto_baseCutoffTime_atTop hlam).comp tendsto_one_div_sqrt_succ_nhdsGT_zero)
      (hw.const_mul r)
  filter_upwards [htF.eventually (eventually_ge_atTop 0)] with N hN_t
  have hpos := Nat.add_pos_right N one_pos; have hb := baseCutoffTime_one_div_sqrt lam (N + 1)
  rw [Nat.cast_add, Nat.cast_one] at hb
  have hmap :=
    map_fouSampleAverage_eq hpos (hB N) lam x (baseCutoffTime lam (εSeq N) + r * wSeq N)
  rw [Nat.cast_add, Nat.cast_one] at hmap; dsimp only [εSeq] at hmap hN_t ⊢
  rw [← hb, hmap, map_fouProcess_eq_gaussianReal
    (isFractionalBrownianMotion_fbmNormalizedSum hpos (hB N) (hindep N)) hlam hH0 hN_t _ x]

/-- Total-variation cut-off along $N \to \infty$ for $S^{H,N+1}$ (`foup_arxiv.tex`, L704). -/
theorem fouSampleAverage_cutoff_tv {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {H : ℝ} {B : ∀ N, Fin (N + 1) → ℝ≥0 → Ω N → ℝ}
    (hB : ∀ N j, IsFractionalBrownianMotion H (B N j) (P N))
    (hindep : ∀ N, iIndepFun (fun j ω t ↦ B N j t ω) (P N)) {lam w : ℝ} {wSeq : ℕ → ℝ}
    (hlam : 0 < lam) (hH0 : 0 < H) (hH1 : H < 1) (hw : Tendsto wSeq atTop (𝓝 w)) (x r : ℝ) :
    Tendsto (fun N : ℕ ↦ probTvDist ((P N).map (fouSampleAverage lam (B N) x
        ((1 / (2 * lam)) * Real.log ((N : ℝ) + 1) + r * wSeq N)))
      (fouLimitLaw lam (1 / Real.sqrt ((N : ℝ) + 1)) H))
      atTop (𝓝 (fouTvCutoffCurve lam H w x r)) :=
  (tendsto_fouGaussian_cutoff_tv hlam hH0 hH1 tendsto_one_div_sqrt_succ_nhdsGT_zero hw).congr'
    ((eventually_map_fouSampleAverage_cutoff hB hindep hlam hH0 hw x r).mono fun _ hN ↦ by
      dsimp only; rw [hN])

/-- Wasserstein-$p$ cut-off along $N \to \infty$ for $S^{H,N+1}$ (`foup_arxiv.tex`, L704). -/
theorem fouSampleAverage_cutoff_wasserstein {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {H : ℝ} {B : ∀ N, Fin (N + 1) → ℝ≥0 → Ω N → ℝ}
    (hB : ∀ N j, IsFractionalBrownianMotion H (B N j) (P N))
    (hindep : ∀ N, iIndepFun (fun j ω t ↦ B N j t ω) (P N))
    {p lam w : ℝ} {wSeq : ℕ → ℝ} (hp : 1 ≤ p) (hlam : 0 < lam) (hH0 : 0 < H) (hH1 : H < 1)
    (hw : Tendsto wSeq atTop (𝓝 w)) (x r : ℝ) :
    Tendsto (fun N : ℕ ↦ Real.sqrt ((N : ℝ) + 1) * wassersteinDist p ((P N).map (fouSampleAverage
        lam (B N) x ((1 / (2 * lam)) * Real.log ((N : ℝ) + 1) + r * wSeq N)))
      (fouLimitLaw lam (1 / Real.sqrt ((N : ℝ) + 1)) H))
      atTop (𝓝 (fouWpCutoffCurve p lam H w x r)) :=
  (tendsto_fouGaussian_cutoff_wp hp hlam hH0 hH1 tendsto_one_div_sqrt_succ_nhdsGT_zero hw).congr'
    ((eventually_map_fouSampleAverage_cutoff hB hindep hlam hH0 hw x r).mono fun _ hN ↦ by
      dsimp only; rw [hN, one_div, inv_inv])

/-- Concrete non-vacuity witness on `ℝ≥0 → ℝ` at $H = 1 / 4 \ne 1 / 2$, $\lambda = 1$, $x = 1$. -/
theorem exists_fou_profileCutoff_tv_and_wasserstein :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P) (B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsFractionalBrownianMotion (1 / 4) B P ∧ (∀ ω, Continuous (B · ω)) ∧
      HasProfileCutoff (fun ε t ↦ fouTvDiscrepancy P 1 ε (1 / 4) B 1 t)
        (baseCutoffTime 1) (fun _ ↦ 1) (fouTvCutoffCurve 1 (1 / 4) 1 1) 1 ∧
      HasProfileCutoff (fun ε t ↦ fouWpDiscrepancy P 2 1 ε (1 / 4) B 1 t)
        (baseCutoffTime 1) (fun _ ↦ 1) (fouWpCutoffCurve 2 1 (1 / 4) 1 1) ⊤ := by
  obtain ⟨P, hP, B, hB, hcont, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion (H := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨P, hP, B, hB, hcont, hasProfileCutoff_fouTv hB one_pos (by norm_num) (by norm_num)
      one_ne_zero one_pos tendsto_const_nhds,
    hasProfileCutoff_fouWp hB one_pos (by norm_num) (by norm_num) one_le_two one_ne_zero one_pos
      tendsto_const_nhds⟩

end Papers.arxiv_2502_07911

end
