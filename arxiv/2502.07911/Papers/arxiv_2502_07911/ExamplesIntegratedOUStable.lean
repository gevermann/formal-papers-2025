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

public import PaperLib.Probability.LevyProcess.AlphaStableProcess
public import PaperLib.Probability.LevyProcess.Basic
public import Papers.arxiv_2502_07911.Defs
public import Papers.arxiv_2502_07911.ExamplesStableIntegral
public import Papers.arxiv_2502_07911.MultivariateCutoff
public import Papers.arxiv_2502_07911.MultivariateWasserstein
public import TauCeti.Probability.Distributions.Stable.Basic

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.Matrix.Metzler
import PaperLib.MeasureTheory.Group.TranslationOverlap
import PaperLib.Probability.SkorokhodSpace.HalfLine
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2502_07911.DistanceProperties
import Papers.arxiv_2502_07911.HartmanGrobman
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.Probability.Distributions.Stable.Exponent
import TauCeti.Probability.Distributions.Stable.Moments
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.Distributions.Stable.PDF

/-!
# $\alpha$-Stable Integrated Ornstein–Uhlenbeck Mixing, Cut-Off, and Witness (Subsection 4.7)

This module completes Subsection 4.7 of `arXiv:2502.07911v1` under standard Lean axioms on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, proving total variation and
Wasserstein-$p$ ($1 \le p < \alpha$) mixing at scale $\sigma_t = t^{1/\alpha}$, instantiating the
window and profile cut-off theorems (Theorems 3.2, 3.4, 3.5, and 3.6), and constructing a concrete
symmetric $(3/2)$-stable Lévy process witness.

## Main declarations

- **Total variation and Wasserstein-$p$ mixing ($1 \le p < \alpha$)**:
  `tendsto_inv_mul_integral_one_sub_exp_rpow`,
  `tendsto_probTvDist_stableIntegratedStochasticConv`,
  `tendsto_wassersteinDist_stableIntegratedStochasticConv`.
- **Cut-off phenomenon at $\sigma_t = t^{1/\alpha}$ and $\alpha = 3/2$ witness**:
  `stableIntegratedStochasticConvVec`, `stableIntegratedCenteredYVec`,
  `hasLinearProcessLaw_stableIntegratedOUVec`, `stableIntegratedOU_window_cutoff_tv`,
  `hasProfileCutoff_stableIntegratedOU_tv`, `stableIntegratedOU_profile_cutoff_tv`,
  `stableIntegratedOU_window_cutoff_wasserstein`,
  `hasProfileCutoff_stableIntegratedOU_wasserstein`,
  `stableIntegratedOU_profile_cutoff_wasserstein`, `isSymmetricAlphaStableLevy_sub_prod`,
  `exists_stableIntegratedOU_cutoff_witness`.

## Source correspondence

In `foup_arxiv.tex` (`arXiv:2502.07911v1`, Subsection 4.7,
lines 883–900):
- Time-average limit $\lim_{t \to \infty} t^{-1} \int_0^t (1 - e^{-\lambda r})^\alpha\,\mathrm{d}r
  = 1$ (line 885): `tendsto_inv_mul_integral_one_sub_exp_rpow`.
- Limiting law $\exp(-|z|^\alpha C_\alpha / \lambda^\alpha)$, total variation and
  Wasserstein-$p$ ($1 \le p < \alpha$) mixing, and profile cut-off with $\sigma_t = t^{1/\alpha}$
  (lines 893–900, eq. (4.12)): `tendsto_probTvDist_stableIntegratedStochasticConv`,
  `tendsto_wassersteinDist_stableIntegratedStochasticConv`,
  `hasProfileCutoff_stableIntegratedOU_tv`, `hasProfileCutoff_stableIntegratedOU_wasserstein`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07911

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal Real RealInnerProductSpace

/-! ### 1. Time-Average Limit and Total Variation / Wasserstein-$p$ Mixing -/

section StableMixing

/-- Elementary time-average limit $\lim_{t \to \infty} t^{-1} \int_0^t (1 - e^{-\lambda r})^\alpha\,
\mathrm{d}r = 1$ for $\lambda, \alpha > 0$ (`foup_arxiv.tex`, line 885). -/
theorem tendsto_inv_mul_integral_one_sub_exp_rpow {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ r in (0 : ℝ)..t, (1 - Real.exp (-lam * r)) ^ α) atTop (𝓝 1) := by
  have hlim_c : Tendsto (fun R : ℝ ↦ (1 - Real.exp (-lam * R)) ^ α) atTop (𝓝 1) := by
    have hbase : Tendsto (fun R : ℝ ↦ 1 - Real.exp (-lam * R)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)))
    simpa [Function.comp_def, Real.one_rpow] using
      ((Real.continuousAt_rpow_const (1 : ℝ) α (Or.inl one_ne_zero)).tendsto.comp hbase)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨R, hR⟩ :=
    (hlim_c.eventually (Metric.ball_mem_nhds 1 (half_pos hε))).exists_forall_of_atTop
  set R0 : ℝ := max R 0
  have hR0_ge : 1 - ε / 2 < (1 - Real.exp (-lam * R0)) ^ α := by
    have hball : |(1 - Real.exp (-lam * R0)) ^ α - 1| < ε / 2 := by
      simpa [Real.dist_eq] using hR R0 (le_max_left R 0)
    linarith [(abs_lt.mp hball).1]
  have hbase_R0 : 0 ≤ 1 - Real.exp (-lam * R0) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [le_max_right R 0]))
  let c : ℝ := (1 - Real.exp (-lam * R0)) ^ α
  have hinv_top : Tendsto (fun t : ℝ ↦ c * (1 - R0 / t)) atTop (𝓝 c) := by
    have hdiv : Tendsto (fun t : ℝ ↦ 1 - R0 / t) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_id : Tendsto id atTop atTop))
    rw [sub_zero] at hdiv
    simpa only [mul_one] using tendsto_const_nhds.mul hdiv
  filter_upwards [eventually_gt_atTop R0, eventually_gt_atTop (0 : ℝ),
    hinv_top.eventually (lt_mem_nhds (by linarith : 1 - ε < c))] with t htR ht0 htc
  have hcont_f : Continuous fun r : ℝ ↦ (1 - Real.exp (-lam * r)) ^ α :=
    (continuous_const.sub (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).rpow_const fun _ ↦ Or.inr hα.le
  have hint_le : ∫ r in (0 : ℝ)..t, (1 - Real.exp (-lam * r)) ^ α ≤ t := by
    calc ∫ r in (0 : ℝ)..t, (1 - Real.exp (-lam * r)) ^ α
        ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
          intervalIntegral.integral_mono_on ht0.le (hcont_f.intervalIntegrable 0 t)
            intervalIntegrable_const fun r hr ↦ Real.rpow_le_one
              (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hr.1])))
              (sub_le_self 1 (Real.exp_nonneg _)) hα.le
      _ = t := by simp
  have hint_ge : c * (t - R0) ≤ ∫ r in (0 : ℝ)..t, (1 - Real.exp (-lam * r)) ^ α := by
    have hpart1 : 0 ≤ ∫ r in (0 : ℝ)..R0, (1 - Real.exp (-lam * r)) ^ α :=
      intervalIntegral.integral_nonneg (le_max_right R 0) fun r hr ↦
        Real.rpow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hr.1]))) α
    have hpart2 : c * (t - R0) ≤ ∫ r in R0..t, (1 - Real.exp (-lam * r)) ^ α := by
      rw [show c * (t - R0) = ∫ _ in R0..t, c by simp [mul_comm]]
      exact intervalIntegral.integral_mono_on htR.le intervalIntegrable_const
        (hcont_f.intervalIntegrable R0 t) fun r hr ↦ Real.rpow_le_rpow hbase_R0
          (by have := Real.exp_le_exp.mpr (by nlinarith [hr.1] : -lam * r ≤ -lam * R0); linarith)
          hα.le
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_f.intervalIntegrable 0 R0) (hcont_f.intervalIntegrable R0 t)]
  have hlow : 1 - ε < t⁻¹ * ∫ r in (0 : ℝ)..t, (1 - Real.exp (-lam * r)) ^ α := by
    rw [show c * (1 - R0 / t) = t⁻¹ * (c * (t - R0)) by field_simp [ht0.ne']] at htc
    exact htc.trans_le (mul_le_mul_of_nonneg_left hint_ge (inv_nonneg.mpr ht0.le))
  have hup : t⁻¹ * ∫ r in (0 : ℝ)..t, (1 - Real.exp (-lam * r)) ^ α ≤ 1 :=
    (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr ht0.le)).trans_eq (inv_mul_cancel₀ ht0.ne')
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private def stableIntegratedLimitScale (α Cα lam : ℝ) : ℝ≥0 :=
  Real.toNNReal (lam⁻¹ * Cα ^ α⁻¹)

private lemma stableIntegratedLimitScale_pos {α Cα lam : ℝ} (hCα : 0 < Cα) (hlam : 0 < lam) :
    0 < stableIntegratedLimitScale α Cα lam :=
  Real.toNNReal_pos.mpr (mul_pos (inv_pos.mpr hlam) (Real.rpow_pos_of_pos hCα _))

private lemma tendsto_rescaled_stableIntegratedConvScale {α Cα lam : ℝ} (hα : 0 < α)
    (hCα : 0 < Cα) (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦ ‖(t ^ α⁻¹)⁻¹‖₊ * stableIntegratedConvScale α Cα lam t)
      atTop (𝓝 (stableIntegratedLimitScale α Cα lam)) := by
  have hinner : Tendsto (fun t : ℝ ↦ Cα * lam⁻¹ ^ α *
      (t⁻¹ * ∫ r in (0 : ℝ)..t, (1 - Real.exp (-lam * r)) ^ α)) atTop (𝓝 (Cα * lam⁻¹ ^ α)) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_mul_integral_one_sub_exp_rpow hlam hα)
  have hpow := (NNReal.continuousAt_rpow_const (Or.inr (inv_nonneg.mpr hα.le))).tendsto.comp
    (continuous_real_toNNReal.continuousAt.tendsto.comp hinner)
  have heq_inf : (Real.toNNReal (Cα * lam⁻¹ ^ α)) ^ α⁻¹ = stableIntegratedLimitScale α Cα lam := by
    apply NNReal.coe_inj.mp
    rw [NNReal.coe_rpow, Real.coe_toNNReal _ (by positivity), Real.mul_rpow hCα.le (by positivity),
      ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hα.ne', Real.rpow_one,
      stableIntegratedLimitScale, Real.coe_toNNReal _ (by positivity), mul_comm]
  rw [heq_inf] at hpow
  refine hpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
  apply NNReal.coe_inj.mp
  have hint_nn : 0 ≤ Cα * lam⁻¹ ^ α * ∫ r in (0 : ℝ)..t, (1 - Real.exp (-lam * r)) ^ α :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht0.le fun r hr ↦
      Real.rpow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hr.1]))) _)
  rw [Function.comp_apply, Function.comp_apply, NNReal.coe_mul, coe_nnNorm,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos ht0 _).le),
    stableIntegratedConvScale_def, NNReal.coe_rpow, NNReal.coe_rpow,
    Real.coe_toNNReal _ hint_nn, Real.coe_toNNReal _ (mul_nonneg (by positivity)
      (mul_nonneg (inv_nonneg.mpr ht0.le) (intervalIntegral.integral_nonneg ht0.le fun r hr ↦
        Real.rpow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hr.1]))) _))),
    ← Real.inv_rpow ht0.le, ← Real.mul_rpow (inv_nonneg.mpr ht0.le) hint_nn]
  congr 1; ring

private lemma tendsto_probTvDist_stableMeasure_zero {α : ℝ} (hα : α ∈ Ioc 0 2)
    {s : ℝ → ℝ≥0} {s₀ : ℝ≥0} (hs₀ : 0 < s₀) (hs : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun t : ℝ ↦
      probTvDist (TauCeti.Probability.stableMeasure α 0 (s t) 0)
        (TauCeti.Probability.stableMeasure α 0 s₀ 0)) atTop (𝓝 0) := by
  have hs_half : ∀ᶠ t in atTop, s₀ / 2 < s t := hs.eventually (lt_mem_nhds (half_lt_self hs₀))
  have hs_pos : ∀ᶠ t in atTop, 0 < s t := hs_half.mono fun _ ht ↦ (half_pos hs₀).trans ht
  have hpdf_lim (x : ℝ) : Tendsto (fun t : ℝ ↦ TauCeti.Probability.stablePDFReal α 0 (s t) 0 x)
      atTop (𝓝 (TauCeti.Probability.stablePDFReal α 0 s₀ 0 x)) := by
    simp_rw [TauCeti.Probability.stablePDFReal_eq hα (by norm_num : |(0 : ℝ)| ≤ 1)]
    let F : ℝ≥0 → ℝ → ℂ := fun r u ↦
      Complex.exp (-(u * x * Complex.I)) *
        Complex.exp ((0 * u : ℝ) * Complex.I +
          TauCeti.Probability.stableCharacteristicExponent α 0 ((r : ℝ) * u))
    have hce (r : ℝ≥0) (u : ℝ) :
        TauCeti.Probability.stableCharacteristicExponent α 0 ((r : ℝ) * u) =
          ((-|(r : ℝ) * u| ^ α : ℝ) : ℂ) :=
      Complex.ext (by simp [hα.1.ne'])
        (by rw [TauCeti.Probability.stableCharacteristicExponent_im_eq_mul]; simp)
    have hF_eq (r : ℝ≥0) (u : ℝ) : F r u =
        Complex.exp (-(u * x * Complex.I)) * Complex.exp ((-|(r : ℝ) * u| ^ α : ℝ) : ℂ) := by
      simp only [F, zero_mul, Complex.ofReal_zero, zero_add, hce]
    have hF_meas (r : ℝ≥0) : AEStronglyMeasurable (F r) volume := by
      rw [show F r = fun u : ℝ ↦ Complex.exp (-(u * x * Complex.I)) *
          Complex.exp ((-|(r : ℝ) * u| ^ α : ℝ) : ℂ) from funext (hF_eq r)]
      have hc1 : Continuous fun u : ℝ ↦ Complex.exp (-(u * x * Complex.I)) :=
        Complex.continuous_exp.comp
          ((((Complex.continuous_ofReal.comp continuous_id).mul continuous_const).mul
            continuous_const).neg)
      have hc2 : Continuous fun u : ℝ ↦ Complex.exp ((-|(r : ℝ) * u| ^ α : ℝ) : ℂ) :=
        Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
          ((((continuous_const : Continuous fun _ : ℝ ↦ (r : ℝ)).mul continuous_id).abs.rpow_const
            fun _ ↦ Or.inr hα.1.le).neg))
      exact (hc1.mul hc2).aestronglyMeasurable
    let hbound : ℝ → ℝ := fun u ↦ ‖charFun (TauCeti.Probability.stableMeasure α 0 (s₀ / 2) 0) u‖
    have hbound_int : Integrable hbound volume :=
      (TauCeti.Probability.integrable_charFun_stableMeasure α 0 (half_pos hs₀) 0).norm
    have hF_bound : ∀ᶠ t in atTop, ∀ᵐ u ∂volume, ‖F (s t) u‖ ≤ hbound u := by
      refine hs_half.mono fun t ht ↦ ae_of_all _ fun u ↦ ?_
      have h1 : ‖Complex.exp (-(u * x * Complex.I))‖ = 1 := by
        rw [show -(u * x * Complex.I) = ((-u * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖Complex.exp ((0 * u : ℝ) * Complex.I +
          TauCeti.Probability.stableCharacteristicExponent α 0 ((s t : ℝ) * u))‖ =
          Real.exp (-|(s t : ℝ) * u| ^ α) := by
        simp [Complex.norm_exp, TauCeti.Probability.stableCharacteristicExponent_re hα.1.ne']
      dsimp only [hbound]
      rw [norm_mul, h1, one_mul, h2,
        TauCeti.Probability.norm_charFun_stableMeasure hα (β := 0) (by norm_num) (s₀ / 2) 0 u]
      refine Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow (abs_nonneg _) ?_ hα.1.le))
      rw [abs_mul, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _),
        abs_of_nonneg (NNReal.coe_nonneg _)]
      exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht.le) (abs_nonneg u)
    have hF_ae : ∀ᵐ u ∂volume, Tendsto (fun t ↦ F (s t) u) atTop (𝓝 (F s₀ u)) :=
      ae_of_all _ fun u ↦ by
        have hF_cont : ContinuousAt (fun r : ℝ≥0 ↦ F r u) s₀ := by
          rw [show (fun r : ℝ≥0 ↦ F r u) = fun r : ℝ≥0 ↦
              Complex.exp (-(u * x * Complex.I)) * Complex.exp ((-|(r : ℝ) * u| ^ α : ℝ) : ℂ) from
            funext fun r ↦ hF_eq r u]
          exact continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
            (Complex.continuous_ofReal.continuousAt.comp
              ((((NNReal.continuous_coe.mul continuous_const).abs.rpow_const
                fun _ ↦ Or.inr hα.1.le).neg).continuousAt)))
        exact hF_cont.tendsto.comp hs
    exact tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_integral_filter_of_dominated_convergence hbound
        (Eventually.of_forall fun t ↦ hF_meas (s t)) hF_bound hbound_int hF_ae))
  have hmass_one (r : ℝ≥0) (hr : 0 < r) :
      ∫ x, TauCeti.Probability.stablePDFReal α 0 r 0 x = 1 := by
    have : IsProbabilityMeasure (TauCeti.Probability.stableMeasure α 0 r 0) :=
      TauCeti.Probability.isProbabilityMeasure_stableMeasure hα (by norm_num) r 0
    have h1 : (volume.withDensity fun x ↦
        ENNReal.ofReal (TauCeti.Probability.stablePDFReal α 0 r 0 x)) univ = 1 := by
      rw [← TauCeti.Probability.stableMeasure_eq_withDensity_ofReal α 0 hr 0, measure_univ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (TauCeti.Probability.integrable_stablePDFReal α 0 r 0)
        (ae_of_all _ (TauCeti.Probability.stablePDFReal_nonneg α 0 r 0))] at h1
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun x ↦ TauCeti.Probability.stablePDFReal_nonneg α 0 r 0 x)
      zero_le_one] at h1
  have hmass : Tendsto (fun t : ℝ ↦ ∫ x, TauCeti.Probability.stablePDFReal α 0 (s t) 0 x)
      atTop (𝓝 (∫ x, TauCeti.Probability.stablePDFReal α 0 s₀ 0 x)) := by
    rw [hmass_one s₀ hs₀]
    exact tendsto_const_nhds.congr' (hs_pos.mono fun t ht ↦ (hmass_one (s t) ht).symm)
  refine (tendsto_probTvDist_withDensity_of_tendsto_ae (l := atTop) volume
    (Eventually.of_forall fun t ↦ TauCeti.Probability.integrable_stablePDFReal α 0 (s t) 0)
    (TauCeti.Probability.integrable_stablePDFReal α 0 s₀ 0)
    (Eventually.of_forall fun t ↦
      ae_of_all _ (TauCeti.Probability.stablePDFReal_nonneg α 0 (s t) 0))
    (ae_of_all _ (TauCeti.Probability.stablePDFReal_nonneg α 0 s₀ 0))
    hmass (ae_of_all _ hpdf_lim)).congr' (hs_pos.mono fun t ht ↦ by
      dsimp only
      rw [TauCeti.Probability.stableMeasure_eq_withDensity_ofReal α 0 ht 0,
        TauCeti.Probability.stableMeasure_eq_withDensity_ofReal α 0 hs₀ 0])

/-- Total variation mixing $\mathrm{d}_{\mathrm{TV}}(t^{-1/\alpha} S_t, L_\infty) \to 0$ as
$t \to \infty$, where $L_\infty$ has characteristic function
$\exp(-|z|^\alpha C_\alpha / \lambda^\alpha)$ (`foup_arxiv.tex`, lines 893–900). -/
theorem tendsto_probTvDist_stableIntegratedStochasticConv {Ω : Type*} [MeasurableSpace Ω]
    {α Cα : ℝ} {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsSymmetricAlphaStableLevy α Cα P L)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦
      probTvDist (P.map (fun ω ↦ (t ^ α⁻¹)⁻¹ * stableIntegratedStochasticConv L lam t ω))
        (TauCeti.Probability.stableMeasure α 0 (Real.toNNReal (lam⁻¹ * Cα ^ α⁻¹)) 0))
      atTop (𝓝 0) := by
  obtain ⟨hα1, hα2, hCα, _, _⟩ := isSymmetricAlphaStableLevy_iff.mp hL
  have hα0 : 0 < α := lt_trans zero_lt_one hα1
  have hα_mem : α ∈ Ioc 0 2 := ⟨hα0, hα2.le⟩
  have heq : ∀ᶠ t in atTop,
      probTvDist (P.map (fun ω ↦ (t ^ α⁻¹)⁻¹ * stableIntegratedStochasticConv L lam t ω))
        (TauCeti.Probability.stableMeasure α 0 (Real.toNNReal (lam⁻¹ * Cα ^ α⁻¹)) 0) =
        probTvDist (TauCeti.Probability.stableMeasure α 0
          (‖(t ^ α⁻¹)⁻¹‖₊ * stableIntegratedConvScale α Cα lam t) 0)
          (TauCeti.Probability.stableMeasure α 0 (stableIntegratedLimitScale α Cα lam) 0) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hlaw := TauCeti.Probability.hasLaw_affine_stableMeasure 0 (t ^ α⁻¹)⁻¹
      (Or.inr ⟨hα_mem, by norm_num⟩) (hasLaw_stableIntegratedStochasticConv hL hlam ht)
    simp only [zero_add, mul_zero] at hlaw
    rw [hlaw.map_eq]; rfl
  exact (tendsto_probTvDist_stableMeasure_zero hα_mem
    (stableIntegratedLimitScale_pos hCα hlam)
    (tendsto_rescaled_stableIntegratedConvScale hα0 hCα hlam)).congr'
    (heq.mono fun _ ht ↦ ht.symm)

private lemma memLp_id_stableMeasure {α p : ℝ} (hα : α ∈ Ioc 0 2) (hp0 : 0 < p) (hpα : p < α)
    (s : ℝ≥0) (m : ℝ) :
    MemLp (id : ℝ → ℝ) (ENNReal.ofReal p) (TauCeti.Probability.stableMeasure α 0 s m) := by
  have hint : Integrable (fun x : ℝ ↦ |x| ^ p) (TauCeti.Probability.stableMeasure α 0 s m) :=
    (TauCeti.Probability.integrable_abs_rpow_stableMeasure_iff hα (by norm_num) hp0).mpr
      (Or.inr (Or.inr hpα))
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top aestronglyMeasurable_id, ENNReal.toReal_ofReal hp0.le]
  have hlt : ∫⁻ x : ℝ, ‖x‖ₑ ^ p ∂(TauCeti.Probability.stableMeasure α 0 s m) < ⊤ := by
    have heq : (fun x : ℝ ↦ ‖x‖ₑ ^ p) = fun x : ℝ ↦ ENNReal.ofReal (|x| ^ p) := funext fun x ↦ by
      rw [← Real.norm_eq_abs, ← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) hp0.le]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

private lemma wassersteinDist_stableMeasure_zero_le {α p : ℝ} (hα : α ∈ Ioc 0 2) (hp : 1 ≤ p)
    (hpα : p < α) (s₁ s₂ : ℝ≥0) :
    wassersteinDist p (TauCeti.Probability.stableMeasure α 0 s₁ 0)
      (TauCeti.Probability.stableMeasure α 0 s₂ 0) ≤
      |(s₁ : ℝ) - (s₂ : ℝ)| *
        (eLpNorm (id : ℝ → ℝ) (ENNReal.ofReal p)
          (TauCeti.Probability.stableMeasure α 0 1 0)).toReal := by
  set q : ℝ≥0∞ := ENNReal.ofReal p
  let μ : Measure ℝ := TauCeti.Probability.stableMeasure α 0 1 0
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα (by norm_num) 1 0
  have hdiag : Measurable fun z : ℝ ↦ (z, z) := measurable_id.prodMk measurable_id
  let γ : Measure (ℝ × ℝ) := μ.map fun z ↦ (z, z)
  have hcoup : TauCeti.IsCoupling γ μ μ :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hdiag]; exact Measure.map_id,
     by rw [Measure.snd, Measure.map_map measurable_snd hdiag]; exact Measure.map_id⟩
  have hmap (s : ℝ≥0) :
      TauCeti.Probability.stableMeasure α 0 s 0 = μ.map (fun z : ℝ ↦ (s : ℝ) * z) := by
    simpa only [zero_add] using (TauCeti.Probability.stableMeasure_one_zero_map_affine
      (α := α) (β := 0) (s := s) (m := 0)).symm
  have hmem : MemLp (id : ℝ → ℝ) q μ :=
    memLp_id_stableMeasure hα (lt_of_lt_of_le zero_lt_one hp) hpα 1 0
  have hed : TauCeti.wassersteinEDist q (TauCeti.Probability.stableMeasure α 0 s₁ 0)
      (TauCeti.Probability.stableMeasure α 0 s₂ 0) ≤
      ENNReal.ofReal |(s₁ : ℝ) - (s₂ : ℝ)| * eLpNorm (id : ℝ → ℝ) q μ := by
    rw [hmap s₁, hmap s₂]
    refine (TauCeti.wassersteinEDist_map_le_eLpNorm hcoup
      (measurable_const_mul _).aestronglyMeasurable
      (measurable_const_mul _).aestronglyMeasurable).trans ?_
    have hd : AEStronglyMeasurable
        (fun p0 : ℝ × ℝ ↦ edist ((s₁ : ℝ) * p0.1) ((s₂ : ℝ) * p0.2)) γ :=
      (measurable_edist.comp ((measurable_const_mul _).comp measurable_fst |>.prodMk
        ((measurable_const_mul _).comp measurable_snd))).aestronglyMeasurable
    have heq_ed : (fun z : ℝ ↦ edist ((s₁ : ℝ) * z) ((s₂ : ℝ) * z)) =
        fun z ↦ ‖((s₁ : ℝ) - (s₂ : ℝ)) * z‖ₑ := funext fun z ↦ by
      rw [eDist_eq_eNorm_sub, ← sub_mul]
    rw [eLpNorm_map_measure hd hdiag.aemeasurable]
    dsimp only [Function.comp_def]
    rw [heq_ed, eLpNorm_eNorm]
    · change eLpNorm (((s₁ : ℝ) - (s₂ : ℝ)) • (id : ℝ → ℝ)) q μ ≤ _
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
    · exact (measurable_const_mul _).aestronglyMeasurable
  simpa [wassersteinDist_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem.eLpNorm_ne_top) hed

/-- Wasserstein-$p$ mixing ($1 \le p < \alpha$) $\mathcal{W}_p(t^{-1/\alpha} S_t, L_\infty) \to 0$
as $t \to \infty$ (`foup_arxiv.tex`, line 900). -/
theorem tendsto_wassersteinDist_stableIntegratedStochasticConv {Ω : Type*} [MeasurableSpace Ω]
    {α Cα : ℝ} {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsSymmetricAlphaStableLevy α Cα P L)
    {p lam : ℝ} (hp : 1 ≤ p) (hpα : p < α) (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦
      wassersteinDist p (P.map (fun ω ↦ (t ^ α⁻¹)⁻¹ * stableIntegratedStochasticConv L lam t ω))
        (TauCeti.Probability.stableMeasure α 0 (Real.toNNReal (lam⁻¹ * Cα ^ α⁻¹)) 0))
      atTop (𝓝 0) := by
  obtain ⟨hα1, hα2, hCα, _, _⟩ := isSymmetricAlphaStableLevy_iff.mp hL
  have hα0 : 0 < α := lt_trans zero_lt_one hα1
  have hα_mem : α ∈ Ioc 0 2 := ⟨hα0, hα2.le⟩
  have hdiff : Tendsto (fun t : ℝ ↦
      ((‖(t ^ α⁻¹)⁻¹‖₊ * stableIntegratedConvScale α Cα lam t : ℝ≥0) : ℝ))
      atTop (𝓝 (stableIntegratedLimitScale α Cα lam : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp
      (tendsto_rescaled_stableIntegratedConvScale hα0 hCα hlam)
  have hsub : Tendsto (fun t : ℝ ↦
      ((‖(t ^ α⁻¹)⁻¹‖₊ * stableIntegratedConvScale α Cα lam t : ℝ≥0) : ℝ) -
        ((stableIntegratedLimitScale α Cα lam : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa only [sub_self] using
      hdiff.sub (tendsto_const_nhds (x := (stableIntegratedLimitScale α Cα lam : ℝ)))
  have h0 : Tendsto (fun t : ℝ ↦
      |((‖(t ^ α⁻¹)⁻¹‖₊ * stableIntegratedConvScale α Cα lam t : ℝ≥0) : ℝ) -
        ((stableIntegratedLimitScale α Cα lam : ℝ≥0) : ℝ)|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hsub
  let C : ℝ :=
    (eLpNorm (id : ℝ → ℝ) (ENNReal.ofReal p) (TauCeti.Probability.stableMeasure α 0 1 0)).toReal
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ wassersteinDist_nonneg _ _ _) ?_
    (by simpa only [zero_mul] using h0.mul_const C)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hlaw := TauCeti.Probability.hasLaw_affine_stableMeasure 0 (t ^ α⁻¹)⁻¹
    (Or.inr ⟨hα_mem, by norm_num⟩) (hasLaw_stableIntegratedStochasticConv hL hlam ht)
  simp only [zero_add, mul_zero] at hlaw
  rw [hlaw.map_eq]
  exact wassersteinDist_stableMeasure_zero_le hα_mem hp hpα _ _

end StableMixing

/-! ### 2. Lift to `EuclideanSpace ℝ (Fin 1)`, Cut-Off Theorems, and $\alpha = 3/2$ Witness -/

section IntegratedStableOUCutoff

private def euclideanOneEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun y := WithLp.toLp 2 ![y]
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i; rfl
  map_add' _ _ := by ext i; fin_cases i; rfl
  map_smul' _ _ := by ext i; fin_cases i; rfl
  norm_map' x := by rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]; rfl

private lemma linearDriftFlow_smul_one_fin_one (lam t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    linearDriftFlow (lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)) t x = Real.exp (-lam * t) • x := by
  ext i
  have hof := congrFun (ofLp_linearDriftFlow (lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)) t x) i
  have hsm : -t • (lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (-lam * t) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [smul_smul, show -t * lam = -lam * t by ring]
  rw [hsm, Matrix.exp_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec] at hof
  exact hof

private lemma isHurwitzStable_neg_smul_one_fin_one {lam : ℝ} (hlam : 0 < lam) :
    (-(lam • (1 : Matrix (Fin 1) (Fin 1) ℝ))).IsHurwitzStable := by
  rw [← neg_smul]
  exact (Matrix.isHurwitzStable_smul_one_iff (-lam)).mpr (neg_lt_zero.mpr hlam)

private lemma toLp_singleton_ne_zero {x : ℝ} (hx : x ≠ 0) :
    WithLp.toLp 2 ![x] ≠ (0 : EuclideanSpace ℝ (Fin 1)) := fun h0 ↦
  hx (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0)

private lemma norm_toLp_singleton (x : ℝ) :
    ‖(WithLp.toLp 2 ![x] : EuclideanSpace ℝ (Fin 1))‖ = |x| :=
  (euclideanOneEquiv.norm_map x).trans (Real.norm_eq_abs x)

private lemma rvTvDist_euclideanOne_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) {f₁ : Ω₁ → ℝ} (hf₁ : AEMeasurable f₁ P₁)
    (P₂ : Measure Ω₂) {f₂ : Ω₂ → ℝ} (hf₂ : AEMeasurable f₂ P₂) :
    rvTvDist P₁ (fun ω ↦ WithLp.toLp 2 ![f₁ ω]) P₂ (fun ω ↦ WithLp.toLp 2 ![f₂ ω]) =
      probTvDist (P₁.map f₁) (P₂.map f₂) := by
  have h1 : P₁.map (fun ω ↦ WithLp.toLp 2 ![f₁ ω]) = (P₁.map f₁).map euclideanOneEquiv :=
    (AEMeasurable.map_map_of_aemeasurable euclideanOneEquiv.continuous.measurable.aemeasurable
      hf₁).symm
  have h2 : P₂.map (fun ω ↦ WithLp.toLp 2 ![f₂ ω]) = (P₂.map f₂).map euclideanOneEquiv :=
    (AEMeasurable.map_map_of_aemeasurable euclideanOneEquiv.continuous.measurable.aemeasurable
      hf₂).symm
  rw [rvTvDist_def, h1, h2, probTvDist_def, probTvDist_def]
  congr 1
  exact MeasureTheory.tvDist_map_eq_of_measurableEquiv
    euclideanOneEquiv.toMeasurableEquiv (P₁.map f₁) (P₂.map f₂)

private lemma rvWassersteinDist_euclideanOne_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (p : ℝ)
    (P₁ : Measure Ω₁) {f₁ : Ω₁ → ℝ} (hf₁ : AEMeasurable f₁ P₁)
    (P₂ : Measure Ω₂) {f₂ : Ω₂ → ℝ} (hf₂ : AEMeasurable f₂ P₂) :
    rvWassersteinDist p P₁ (fun ω ↦ WithLp.toLp 2 ![f₁ ω])
        P₂ (fun ω ↦ WithLp.toLp 2 ![f₂ ω]) =
      wassersteinDist p (P₁.map f₁) (P₂.map f₂) := by
  have h1 : P₁.map (fun ω ↦ WithLp.toLp 2 ![f₁ ω]) = (P₁.map f₁).map euclideanOneEquiv :=
    (AEMeasurable.map_map_of_aemeasurable euclideanOneEquiv.continuous.measurable.aemeasurable
      hf₁).symm
  have h2 : P₂.map (fun ω ↦ WithLp.toLp 2 ![f₂ ω]) = (P₂.map f₂).map euclideanOneEquiv :=
    (AEMeasurable.map_map_of_aemeasurable euclideanOneEquiv.continuous.measurable.aemeasurable
      hf₂).symm
  rw [rvWassersteinDist_def, wassersteinDist_def, wassersteinDist_def, h1, h2]
  congr 1
  exact TauCeti.wassersteinEDist_map_eq
    euclideanOneEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    euclideanOneEquiv.isometry (P₁.map f₁) (P₂.map f₂)

private lemma map_stableMeasure_euclideanOne_ac {α : ℝ} {s : ℝ≥0} (hs : 0 < s) :
    (TauCeti.Probability.stableMeasure α 0 s 0).map (fun y : ℝ ↦ WithLp.toLp 2 ![y]) ≪
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  have hmp : MeasurePreserving euclideanOneEquiv volume
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    euclideanOneEquiv.measurePreserving
  have hac : (TauCeti.Probability.stableMeasure α 0 s 0).map euclideanOneEquiv ≪
      (volume : Measure ℝ).map euclideanOneEquiv :=
    (TauCeti.Probability.stableMeasure_absolutelyContinuous hs).map
      euclideanOneEquiv.continuous.measurable
  rwa [hmp.map_eq] at hac

private lemma memLp_toLp_of_map_eq_stableMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : AEMeasurable f P) {α p m : ℝ} {s : ℝ≥0}
    (hα : α ∈ Ioc 0 2) (hp0 : 0 < p) (hpα : p < α)
    (hmap : P.map f = TauCeti.Probability.stableMeasure α 0 s m) :
    MemLp (fun ω ↦ WithLp.toLp 2 ![f ω]) (ENNReal.ofReal p) P := by
  have hmem := memLp_id_stableMeasure hα hp0 hpα s m
  rw [← hmap] at hmem
  have hf_lp : MemLp f (ENNReal.ofReal p) P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hf).mp hmem
  exact hf_lp.congr_norm
    (euclideanOneEquiv.continuous.measurable.comp_aemeasurable hf).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ (euclideanOneEquiv.norm_map (f ω)).symm)

/-- Lift of the integrated $\alpha$-stable OU stochastic convolution $S_t$ to
`EuclideanSpace ℝ (Fin 1)`. -/
def stableIntegratedStochasticConvVec {Ω : Type*} (L : ℝ → Ω → ℝ) (lam t : ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![stableIntegratedStochasticConv L lam t ω]

theorem stableIntegratedStochasticConvVec_def {Ω : Type*} (L : ℝ → Ω → ℝ) (lam t : ℝ) (ω : Ω) :
    stableIntegratedStochasticConvVec L lam t ω =
      WithLp.toLp 2 ![stableIntegratedStochasticConv L lam t ω] := by rfl

/-- Lift of the centered integrated $\alpha$-stable OU process $Y^\varepsilon_t(x, y)
- (y + x / \lambda)$ to `EuclideanSpace ℝ (Fin 1)`. -/
def stableIntegratedCenteredYVec {Ω : Type*} (L : ℝ → Ω → ℝ) (lam x y ε t : ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![stableIntegratedCenteredY L lam ε x y t ω]

theorem stableIntegratedCenteredYVec_def {Ω : Type*} (L : ℝ → Ω → ℝ) (lam x y ε t : ℝ) (ω : Ω) :
    stableIntegratedCenteredYVec L lam x y ε t ω =
      WithLp.toLp 2 ![stableIntegratedCenteredY L lam ε x y t ω] := by rfl

/-- The lifted centered integrated $\alpha$-stable OU process satisfies `HasLinearProcessLaw` on
`EuclideanSpace ℝ (Fin 1)` with drift matrix $\Lambda = \lambda I_1$ and initial state
$-x / \lambda$. -/
theorem hasLinearProcessLaw_stableIntegratedOUVec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {lam : ℝ} (hlam : lam ≠ 0)
    (x y : ℝ) :
    HasLinearProcessLaw (lam • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (WithLp.toLp 2 ![-(x / lam)]) P (stableIntegratedCenteredYVec L lam x y)
      P (stableIntegratedStochasticConvVec L lam) := by
  rw [hasLinearProcessLaw_iff]
  intro ε _ t ht
  congr 1; ext ω i; fin_cases i
  simp only [stableIntegratedCenteredYVec_def, stableIntegratedStochasticConvVec_def,
    linearDriftFlow_smul_one_fin_one, stableIntegratedCenteredY_eq hL hlam ε x y ht ω,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change -(lam⁻¹ * Real.exp (-lam * t) * x) + ε * stableIntegratedStochasticConv L lam t ω =
    Real.exp (-lam * t) * -(x / lam) + ε * stableIntegratedStochasticConv L lam t ω
  rw [div_eq_inv_mul]; ring

private lemma stableIntegratedOU_tv_hypotheses {Ω : Type*} [MeasurableSpace Ω] {α Cα : ℝ}
    {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsSymmetricAlphaStableLevy α Cα P L)
    {lam : ℝ} (hlam : 0 < lam) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := lam • 1
    let xVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-(x / lam)]
    let sInf : ℝ≥0 := Real.toNNReal (lam⁻¹ * Cα ^ α⁻¹)
    let PZ : Measure ℝ := TauCeti.Probability.stableMeasure α 0 sInf 0
    let Z : ℝ → EuclideanSpace ℝ (Fin 1) := fun z ↦ WithLp.toLp 2 ![z]
    let σ : ℝ → ℝ := fun t ↦ t ^ α⁻¹
    IsProbabilityMeasure P ∧ IsProbabilityMeasure PZ ∧ (-Λ).IsHurwitzStable ∧ xVec ≠ 0 ∧
      (∀ ε > 0, ∀ t ≥ 0, AEMeasurable (stableIntegratedCenteredYVec L lam x y ε t) P) ∧
      (∀ t ≥ 0, AEMeasurable (stableIntegratedStochasticConvVec L lam t) P) ∧
      AEMeasurable Z PZ ∧ PZ.map Z ≪ volume ∧ IsAsymptoticCutoffScale σ ∧
      HasLinearProcessLaw Λ xVec P (stableIntegratedCenteredYVec L lam x y) P
        (stableIntegratedStochasticConvVec L lam) ∧
      Tendsto (fun t ↦ rvTvDist P (fun ω ↦ (σ t)⁻¹ •
        stableIntegratedStochasticConvVec L lam t ω) PZ Z) atTop (𝓝 0) := by
  intro Λ xVec sInf PZ Z σ
  obtain ⟨hα1, hα2, hCα, hLevy, _⟩ := isSymmetricAlphaStableLevy_iff.mp hL
  have hP : IsProbabilityMeasure P := hLevy.isProbabilityMeasure
  have hPZ : IsProbabilityMeasure PZ :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure
      ⟨lt_trans zero_lt_one hα1, hα2.le⟩ (by norm_num) sInf 0
  refine ⟨hP, hPZ, isHurwitzStable_neg_smul_one_fin_one hlam,
    toLp_singleton_ne_zero (neg_ne_zero.mpr (div_ne_zero hx hlam.ne')),
    fun _ _ _ ht ↦ (euclideanOneEquiv.continuous.measurable.comp
      (measurable_stableIntegratedCenteredY hLevy hlam.ne' _ x y ht)).aemeasurable,
    fun _ ht ↦ (euclideanOneEquiv.continuous.measurable.comp
      (measurable_stableIntegratedStochasticConv hLevy lam ht)).aemeasurable,
    euclideanOneEquiv.continuous.measurable.aemeasurable,
    map_stableMeasure_euclideanOne_ac (stableIntegratedLimitScale_pos hCα hlam),
    isAsymptoticCutoffScale_rpow α⁻¹,
    hasLinearProcessLaw_stableIntegratedOUVec hLevy hlam.ne' x y, ?_⟩
  have hconv : (fun t ↦ rvTvDist P (fun ω ↦ (σ t)⁻¹ •
        stableIntegratedStochasticConvVec L lam t ω) PZ Z) =ᶠ[atTop]
      fun t ↦ probTvDist (P.map (fun ω ↦ (t ^ α⁻¹)⁻¹ *
        stableIntegratedStochasticConv L lam t ω)) PZ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hsm : (fun ω ↦ (σ t)⁻¹ • stableIntegratedStochasticConvVec L lam t ω) =
        fun ω ↦ WithLp.toLp 2 ![(t ^ α⁻¹)⁻¹ * stableIntegratedStochasticConv L lam t ω] := by
      ext ω i; fin_cases i; simp [σ, stableIntegratedStochasticConvVec_def]
    rw [hsm]
    simpa [Measure.map_id] using rvTvDist_euclideanOne_eq P
      ((measurable_stableIntegratedStochasticConv hLevy lam ht).const_mul _).aemeasurable
      PZ aemeasurable_id
  exact (tendsto_probTvDist_stableIntegratedStochasticConv hL hlam).congr'
    (hconv.mono fun _ ht ↦ ht.symm)

/-- Instantiation of Theorem 3.2 (`window_cutoff_tv`) for the integrated $\alpha$-stable OU
process with scale $\sigma_t = t^{1/\alpha}$ (`foup_arxiv.tex`, lines 886–900). -/
theorem stableIntegratedOU_window_cutoff_tv {Ω : Type*} [MeasurableSpace Ω] {α Cα : ℝ}
    {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsSymmetricAlphaStableLevy α Cα P L)
    {lam : ℝ} (hlam : 0 < lam) {x : ℝ} (hx : x ≠ 0) (y : ℝ)
    {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w) (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := lam • 1
    let xVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-(x / lam)]
    let PZ : Measure ℝ :=
      TauCeti.Probability.stableMeasure α 0 (Real.toNNReal (lam⁻¹ * Cα ^ α⁻¹)) 0
    let Z : ℝ → EuclideanSpace ℝ (Fin 1) := fun z ↦ WithLp.toLp 2 ![z]
    let σ : ℝ → ℝ := fun t ↦ t ^ α⁻¹
    (∀ r : ℝ,
      (∃ vCheck ∈ hartmanOmegaSet Λ xVec,
        Filter.liminf (fun ε ↦ multivariateTvDiscrepancy P
          (stableIntegratedCenteredYVec L lam x y) PZ Z σ ε
          (multivariateCutoffTime Λ xVec σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvTvDist PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
              Real.exp (-hartmanRate Λ xVec * r * w)) • vCheck + Z ω) PZ Z) ∧
      (∃ vHat ∈ hartmanOmegaSet Λ xVec,
        Filter.limsup (fun ε ↦ multivariateTvDiscrepancy P
          (stableIntegratedCenteredYVec L lam x y) PZ Z σ ε
          (multivariateCutoffTime Λ xVec σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvTvDist PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
              Real.exp (-hartmanRate Λ xVec * r * w)) • vHat + Z ω) PZ Z)) ∧
    Tendsto (fun r : ℝ ↦ Filter.liminf (fun ε ↦ multivariateTvDiscrepancy P
      (stableIntegratedCenteredYVec L lam x y) PZ Z σ ε
      (multivariateCutoffTime Λ xVec σ ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atBot (𝓝 1) ∧
    Tendsto (fun r : ℝ ↦ Filter.limsup (fun ε ↦ multivariateTvDiscrepancy P
      (stableIntegratedCenteredYVec L lam x y) PZ Z σ ε
      (multivariateCutoffTime Λ xVec σ ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atTop (𝓝 0) := by
  obtain ⟨_, _, hΛ, hxVec, hX_meas, hS_meas, hZ_meas, hZ_ac, hσ, hLaw, hS_lim⟩ :=
    stableIntegratedOU_tv_hypotheses hL hlam hx y
  exact window_cutoff_tv hΛ hxVec hX_meas hS_meas hZ_meas hZ_ac hσ hLaw hS_lim hw_pos hw

/-- Abstract `HasProfileCutoff` instantiation (Theorem 3.4 with asymptotic diameter `1`) for the
integrated $\alpha$-stable OU process with $\sigma_t = t^{1/\alpha}$. -/
theorem hasProfileCutoff_stableIntegratedOU_tv {Ω : Type*} [MeasurableSpace Ω] {α Cα : ℝ}
    {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsSymmetricAlphaStableLevy α Cα P L)
    {lam : ℝ} (hlam : 0 < lam) {x : ℝ} (hx : x ≠ 0) (y : ℝ)
    {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w) (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    let sInf : ℝ≥0 := Real.toNNReal (lam⁻¹ * Cα ^ α⁻¹)
    let PZ : Measure ℝ := TauCeti.Probability.stableMeasure α 0 sInf 0
    HasProfileCutoff
      (multivariateTvDiscrepancy P (stableIntegratedCenteredYVec L lam x y)
        PZ (fun z : ℝ ↦ WithLp.toLp 2 ![z]) (fun t ↦ t ^ α⁻¹))
      (cutoffTime lam 1 (fun t ↦ t ^ α⁻¹)) wF
      (fun r ↦ probTvDist
        (PZ.map (fun z ↦ Real.exp (-lam * r * w) * (-(x / lam)) + z)) PZ) 1 := by
  intro sInf PZ
  obtain ⟨_, _, hΛ, hxVec, hX_meas, hS_meas, hZ_meas, hZ_ac, hσ, hLaw, hS_lim⟩ :=
    stableIntegratedOU_tv_hypotheses hL hlam hx y
  obtain ⟨hrate, hsize, homega⟩ := hartmanParameters_dim_one hΛ hxVec
  rw [show (lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = lam by simp] at hrate
  have hmain := hasProfileCutoff_multivariate_tv hΛ hxVec hX_meas hS_meas hZ_meas hZ_ac hσ hLaw
    hS_lim hw_pos hw (homega ▸ mem_singleton _) (fun ρ _ v₁ hv₁ v₂ hv₂ ↦ by
      rw [homega, mem_singleton_iff] at hv₁ hv₂; subst hv₁; subst hv₂; rfl)
  have htcut : multivariateCutoffTime (lam • 1) (WithLp.toLp 2 ![-(x / lam)]) (fun t ↦ t ^ α⁻¹) =
      cutoffTime lam 1 (fun t ↦ t ^ α⁻¹) := funext fun ε ↦ by
    rw [multivariateCutoffTime_def, hrate, hsize]
  have hcurve : (fun r ↦ rvTvDist PZ (fun ω ↦
        ((hartmanRate (lam • 1) (WithLp.toLp 2 ![-(x / lam)])) ^
          (1 - (hartmanSize (lam • 1) (WithLp.toLp 2 ![-(x / lam)]) : ℤ)) *
          Real.exp (-hartmanRate (lam • 1) (WithLp.toLp 2 ![-(x / lam)]) * r * w)) •
          WithLp.toLp 2 ![-(x / lam)] + WithLp.toLp 2 ![ω]) PZ (fun z ↦ WithLp.toLp 2 ![z])) =
      fun r ↦ probTvDist
        (PZ.map (fun z ↦ Real.exp (-lam * r * w) * (-(x / lam)) + z)) PZ :=
    funext fun r ↦ by
      rw [hrate, hsize]; simp only [Nat.cast_one, sub_self, zpow_zero, one_mul]
      have hfun : (fun z : ℝ ↦ Real.exp (-lam * r * w) • WithLp.toLp 2 ![-(x / lam)] +
          WithLp.toLp 2 ![z]) =
          fun z : ℝ ↦ WithLp.toLp 2 ![Real.exp (-lam * r * w) * (-(x / lam)) + z] := by
        ext z i; fin_cases i; simp
      rw [hfun]
      simpa only [id_eq, Measure.map_id] using rvTvDist_euclideanOne_eq PZ
        (measurable_const_add (Real.exp (-lam * r * w) * (-(x / lam)))).aemeasurable
        PZ (aemeasurable_id (μ := PZ))
  rwa [htcut, hcurve] at hmain

/-- Instantiation of Theorem 3.4 (`profile_cutoff_tv_iff`) for the integrated $\alpha$-stable OU
process with $\sigma_t = t^{1/\alpha}$ (`foup_arxiv.tex`, line 900). -/
theorem stableIntegratedOU_profile_cutoff_tv {Ω : Type*} [MeasurableSpace Ω] {α Cα : ℝ}
    {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsSymmetricAlphaStableLevy α Cα P L)
    {lam : ℝ} (hlam : 0 < lam) {x : ℝ} (hx : x ≠ 0) (y : ℝ)
    {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w) (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) (r : ℝ) :
    let sInf : ℝ≥0 := Real.toNNReal (lam⁻¹ * Cα ^ α⁻¹)
    let PZ : Measure ℝ := TauCeti.Probability.stableMeasure α 0 sInf 0
    Tendsto (fun ε ↦ multivariateTvDiscrepancy P (stableIntegratedCenteredYVec L lam x y)
        PZ (fun z : ℝ ↦ WithLp.toLp 2 ![z]) (fun t ↦ t ^ α⁻¹) ε
        (cutoffTime lam 1 (fun t ↦ t ^ α⁻¹) ε + r * wF ε))
      (𝓝[>] (0 : ℝ))
      (𝓝 (probTvDist (PZ.map (fun z ↦ Real.exp (-lam * r * w) * (-(x / lam)) + z)) PZ)) :=
  (hasProfileCutoff_iff.mp
    (hasProfileCutoff_stableIntegratedOU_tv hL hlam hx y hw_pos hw)).2.2.2.2.2.2.1 r

private lemma stableIntegratedOU_wp_hypotheses {Ω : Type*} [MeasurableSpace Ω] {α Cα : ℝ}
    {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsSymmetricAlphaStableLevy α Cα P L)
    {p lam : ℝ} (hp : 1 ≤ p) (hpα : p < α) (hlam : 0 < lam) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := lam • 1
    let xVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-(x / lam)]
    let sInf : ℝ≥0 := Real.toNNReal (lam⁻¹ * Cα ^ α⁻¹)
    let PZ : Measure ℝ := TauCeti.Probability.stableMeasure α 0 sInf 0
    let Z : ℝ → EuclideanSpace ℝ (Fin 1) := fun z ↦ WithLp.toLp 2 ![z]
    let σ : ℝ → ℝ := fun t ↦ t ^ α⁻¹
    IsProbabilityMeasure P ∧ IsProbabilityMeasure PZ ∧ (-Λ).IsHurwitzStable ∧ xVec ≠ 0 ∧
      (∀ ε > 0, ∀ t ≥ 0, AEMeasurable (stableIntegratedCenteredYVec L lam x y ε t) P) ∧
      (∀ t ≥ 0, MemLp (stableIntegratedStochasticConvVec L lam t) (ENNReal.ofReal p) P) ∧
      MemLp Z (ENNReal.ofReal p) PZ ∧ IsAsymptoticCutoffScale σ ∧
      HasLinearProcessLaw Λ xVec P (stableIntegratedCenteredYVec L lam x y) P
        (stableIntegratedStochasticConvVec L lam) ∧
      Tendsto (fun t ↦ rvWassersteinDist p P (fun ω ↦ (σ t)⁻¹ •
        stableIntegratedStochasticConvVec L lam t ω) PZ Z) atTop (𝓝 0) := by
  intro Λ xVec sInf PZ Z σ
  obtain ⟨hα1, hα2, _, hLevy, _⟩ := isSymmetricAlphaStableLevy_iff.mp hL
  have hP : IsProbabilityMeasure P := hLevy.isProbabilityMeasure
  have hα_mem : α ∈ Ioc 0 2 := ⟨lt_trans zero_lt_one hα1, hα2.le⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hPZ : IsProbabilityMeasure PZ :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα_mem (by norm_num) sInf 0
  refine ⟨hP, hPZ, isHurwitzStable_neg_smul_one_fin_one hlam,
    toLp_singleton_ne_zero (neg_ne_zero.mpr (div_ne_zero hx hlam.ne')),
    fun _ _ _ ht ↦ (euclideanOneEquiv.continuous.measurable.comp
      (measurable_stableIntegratedCenteredY hLevy hlam.ne' _ x y ht)).aemeasurable,
    fun t ht ↦ by
      rw [show stableIntegratedStochasticConvVec L lam t =
          fun ω ↦ WithLp.toLp 2 ![stableIntegratedStochasticConv L lam t ω] from
        funext fun ω ↦ stableIntegratedStochasticConvVec_def L lam t ω]
      exact memLp_toLp_of_map_eq_stableMeasure
        (measurable_stableIntegratedStochasticConv hLevy lam ht).aemeasurable
        hα_mem hp0 hpα (hasLaw_stableIntegratedStochasticConv hL hlam ht).map_eq,
    memLp_toLp_of_map_eq_stableMeasure (aemeasurable_id (μ := PZ)) hα_mem hp0 hpα Measure.map_id,
    isAsymptoticCutoffScale_rpow α⁻¹,
    hasLinearProcessLaw_stableIntegratedOUVec hLevy hlam.ne' x y, ?_⟩
  have hconv : (fun t ↦ rvWassersteinDist p P (fun ω ↦ (σ t)⁻¹ •
        stableIntegratedStochasticConvVec L lam t ω) PZ Z) =ᶠ[atTop]
      fun t ↦ wassersteinDist p (P.map (fun ω ↦ (t ^ α⁻¹)⁻¹ *
        stableIntegratedStochasticConv L lam t ω)) PZ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hsm : (fun ω ↦ (σ t)⁻¹ • stableIntegratedStochasticConvVec L lam t ω) =
        fun ω ↦ WithLp.toLp 2 ![(t ^ α⁻¹)⁻¹ * stableIntegratedStochasticConv L lam t ω] := by
      ext ω i; fin_cases i; simp [σ, stableIntegratedStochasticConvVec_def]
    rw [hsm]
    simpa [Measure.map_id] using rvWassersteinDist_euclideanOne_eq p P
      ((measurable_stableIntegratedStochasticConv hLevy lam ht).const_mul _).aemeasurable
      PZ aemeasurable_id
  exact (tendsto_wassersteinDist_stableIntegratedStochasticConv hL hp hpα hlam).congr'
    (hconv.mono fun _ ht ↦ ht.symm)

/-- Instantiation of Theorem 3.5 (`window_cutoff_wasserstein`) for the integrated $\alpha$-stable
OU process ($1 \le p < \alpha$) with scale $\sigma_t = t^{1/\alpha}$ (`foup_arxiv.tex`,
line 900). -/
theorem stableIntegratedOU_window_cutoff_wasserstein {Ω : Type*} [MeasurableSpace Ω] {α Cα : ℝ}
    {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsSymmetricAlphaStableLevy α Cα P L)
    {p lam : ℝ} (hp : 1 ≤ p) (hpα : p < α) (hlam : 0 < lam) {x : ℝ} (hx : x ≠ 0) (y : ℝ)
    {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w) (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := lam • 1
    let xVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-(x / lam)]
    let PZ : Measure ℝ :=
      TauCeti.Probability.stableMeasure α 0 (Real.toNNReal (lam⁻¹ * Cα ^ α⁻¹)) 0
    let Z : ℝ → EuclideanSpace ℝ (Fin 1) := fun z ↦ WithLp.toLp 2 ![z]
    let σ : ℝ → ℝ := fun t ↦ t ^ α⁻¹
    (∀ r : ℝ,
      (∃ vCheck ∈ hartmanOmegaSet Λ xVec,
        Filter.liminf (fun ε ↦ multivariateWpDiscrepancy p P
          (stableIntegratedCenteredYVec L lam x y) PZ Z σ ε
          (multivariateCutoffTime Λ xVec σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
              Real.exp (-hartmanRate Λ xVec * r * w)) • vCheck + Z ω) PZ Z ∧
        rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
            Real.exp (-hartmanRate Λ xVec * r * w)) • vCheck + Z ω) PZ Z =
          (hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
            Real.exp (-hartmanRate Λ xVec * r * w) * ‖vCheck‖) ∧
      (∃ vHat ∈ hartmanOmegaSet Λ xVec,
        Filter.limsup (fun ε ↦ multivariateWpDiscrepancy p P
          (stableIntegratedCenteredYVec L lam x y) PZ Z σ ε
          (multivariateCutoffTime Λ xVec σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
              Real.exp (-hartmanRate Λ xVec * r * w)) • vHat + Z ω) PZ Z ∧
        rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
            Real.exp (-hartmanRate Λ xVec * r * w)) • vHat + Z ω) PZ Z =
          (hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
            Real.exp (-hartmanRate Λ xVec * r * w) * ‖vHat‖)) ∧
    Tendsto (fun r : ℝ ↦ Filter.liminf (fun ε ↦ multivariateWpDiscrepancy p P
      (stableIntegratedCenteredYVec L lam x y) PZ Z σ ε
      (multivariateCutoffTime Λ xVec σ ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atBot atTop ∧
    Tendsto (fun r : ℝ ↦ Filter.limsup (fun ε ↦ multivariateWpDiscrepancy p P
      (stableIntegratedCenteredYVec L lam x y) PZ Z σ ε
      (multivariateCutoffTime Λ xVec σ ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atTop (𝓝 0) := by
  obtain ⟨_, _, hΛ, hxVec, hX_meas, hS_lp, hZ_lp, hσ, hLaw, hS_lim⟩ :=
    stableIntegratedOU_wp_hypotheses hL hp hpα hlam hx y
  exact window_cutoff_wasserstein hp hΛ hxVec hX_meas hS_lp hZ_lp hσ hLaw hS_lim hw_pos hw

/-- Abstract `HasProfileCutoff` instantiation (Theorem 3.6 with asymptotic diameter `⊤`) in
Wasserstein-$p$ distance ($1 \le p < \alpha$) for the integrated $\alpha$-stable OU process with
$\sigma_t = t^{1/\alpha}$. -/
theorem hasProfileCutoff_stableIntegratedOU_wasserstein {Ω : Type*} [MeasurableSpace Ω]
    {α Cα : ℝ} {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsSymmetricAlphaStableLevy α Cα P L)
    {p lam : ℝ} (hp : 1 ≤ p) (hpα : p < α) (hlam : 0 < lam) {x : ℝ} (hx : x ≠ 0) (y : ℝ)
    {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w) (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    let sInf : ℝ≥0 := Real.toNNReal (lam⁻¹ * Cα ^ α⁻¹)
    let PZ : Measure ℝ := TauCeti.Probability.stableMeasure α 0 sInf 0
    HasProfileCutoff
      (multivariateWpDiscrepancy p P (stableIntegratedCenteredYVec L lam x y)
        PZ (fun z : ℝ ↦ WithLp.toLp 2 ![z]) (fun t ↦ t ^ α⁻¹))
      (cutoffTime lam 1 (fun t ↦ t ^ α⁻¹)) wF
      (fun r ↦ Real.exp (-lam * r * w) * (|x| / lam)) ⊤ := by
  intro sInf PZ
  obtain ⟨_, _, hΛ, hxVec, hX_meas, hS_lp, hZ_lp, hσ, hLaw, hS_lim⟩ :=
    stableIntegratedOU_wp_hypotheses hL hp hpα hlam hx y
  obtain ⟨hrate, hsize, homega⟩ := hartmanParameters_dim_one hΛ hxVec
  rw [show (lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = lam by simp] at hrate
  have hmain := hasProfileCutoff_multivariate_wasserstein hp hΛ hxVec hX_meas hS_lp hZ_lp hσ hLaw
    hS_lim hw_pos hw (homega ▸ mem_singleton _) (fun v₁ hv₁ v₂ hv₂ ↦ by
      rw [homega, mem_singleton_iff] at hv₁ hv₂; subst hv₁; subst hv₂; rfl)
  have htcut : multivariateCutoffTime (lam • 1) (WithLp.toLp 2 ![-(x / lam)]) (fun t ↦ t ^ α⁻¹) =
      cutoffTime lam 1 (fun t ↦ t ^ α⁻¹) := funext fun ε ↦ by
    rw [multivariateCutoffTime_def, hrate, hsize]
  have hcurve : (fun r ↦ (hartmanRate (lam • 1) (WithLp.toLp 2 ![-(x / lam)])) ^
        (1 - (hartmanSize (lam • 1) (WithLp.toLp 2 ![-(x / lam)]) : ℤ)) *
        Real.exp (-hartmanRate (lam • 1) (WithLp.toLp 2 ![-(x / lam)]) * r * w) *
        ‖(WithLp.toLp 2 ![-(x / lam)] : EuclideanSpace ℝ (Fin 1))‖) =
      fun r ↦ Real.exp (-lam * r * w) * (|x| / lam) := funext fun r ↦ by
    rw [hrate, hsize, norm_toLp_singleton (-(x / lam)), abs_neg, abs_div, abs_of_pos hlam]
    simp only [Nat.cast_one, sub_self, zpow_zero, one_mul]
  rwa [htcut, hcurve] at hmain

/-- Instantiation of Theorem 3.6 (`profile_cutoff_wasserstein_iff`) for the integrated
$\alpha$-stable OU process ($1 \le p < \alpha$) with scale $\sigma_t = t^{1/\alpha}$
(`foup_arxiv.tex`, line 900). -/
theorem stableIntegratedOU_profile_cutoff_wasserstein {Ω : Type*} [MeasurableSpace Ω]
    {α Cα : ℝ} {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsSymmetricAlphaStableLevy α Cα P L)
    {p lam : ℝ} (hp : 1 ≤ p) (hpα : p < α) (hlam : 0 < lam) {x : ℝ} (hx : x ≠ 0) (y : ℝ)
    {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w) (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) (r : ℝ) :
    let sInf : ℝ≥0 := Real.toNNReal (lam⁻¹ * Cα ^ α⁻¹)
    let PZ : Measure ℝ := TauCeti.Probability.stableMeasure α 0 sInf 0
    Tendsto (fun ε ↦ multivariateWpDiscrepancy p P (stableIntegratedCenteredYVec L lam x y)
        PZ (fun z : ℝ ↦ WithLp.toLp 2 ![z]) (fun t ↦ t ^ α⁻¹) ε
        (cutoffTime lam 1 (fun t ↦ t ^ α⁻¹) ε + r * wF ε))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-lam * r * w) * (|x| / lam))) :=
  (hasProfileCutoff_iff.mp
    (hasProfileCutoff_stableIntegratedOU_wasserstein hL hp hpα hlam hx y hw_pos hw)).2.2.2.2.2.2.1 r

private lemma charFun_map_sub_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) [IsFiniteMeasure μ₁] (μ₂ : Measure Ω₂) [IsFiniteMeasure μ₂]
    {f : Ω₁ → ℝ} (hf : Measurable f) {g : Ω₂ → ℝ} (hg : Measurable g) (z : ℝ) :
    charFun ((μ₁.prod μ₂).map (fun ω ↦ f ω.1 - g ω.2)) z =
      charFun (μ₁.map f) z * charFun (μ₂.map g) (-z) := by
  have hm : Measurable (fun ω : Ω₁ × Ω₂ ↦ f ω.1 - g ω.2) :=
    (hf.comp measurable_fst).sub (hg.comp measurable_snd)
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop),
    charFun_apply_real, integral_map hf.aemeasurable (by fun_prop),
    charFun_apply_real, integral_map hg.aemeasurable (by fun_prop)]
  have heq : (fun ω : Ω₁ × Ω₂ ↦ Complex.exp ((z * (f ω.1 - g ω.2) : ℝ) * Complex.I)) =
      fun ω : Ω₁ × Ω₂ ↦
        Complex.exp ((z * f ω.1 : ℝ) * Complex.I) *
          Complex.exp (((-z) * g ω.2 : ℝ) * Complex.I) := funext fun ω ↦ by
    rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hint₁ : Integrable (fun ω₁ : Ω₁ ↦ Complex.exp ((z * f ω₁ : ℝ) * Complex.I)) μ₁ :=
    Integrable.of_bound
      ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((z * x : ℝ) * Complex.I)).measurable.comp hf).aestronglyMeasurable
      1 (ae_of_all _ fun ω₁ ↦ (Complex.norm_exp_ofReal_mul_I (z * f ω₁)).le)
  have hint₂ : Integrable (fun ω₂ : Ω₂ ↦ Complex.exp (((-z) * g ω₂ : ℝ) * Complex.I)) μ₂ :=
    Integrable.of_bound
      ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (((-z) * x : ℝ) * Complex.I)).measurable.comp hg).aestronglyMeasurable
      1 (ae_of_all _ fun ω₂ ↦ (Complex.norm_exp_ofReal_mul_I ((-z) * g ω₂)).le)
  rw [show (fun x : Ω₁ × Ω₂ ↦ Complex.exp (↑z * ↑(f x.1 - g x.2) * Complex.I)) =
      fun ω : Ω₁ × Ω₂ ↦ Complex.exp ((z * (f ω.1 - g ω.2) : ℝ) * Complex.I) from
      funext fun _ ↦ by push_cast; rfl,
    heq, integral_prod_mul (f := fun ω₁ ↦ Complex.exp ((z * f ω₁ : ℝ) * Complex.I))
      (g := fun ω₂ ↦ Complex.exp (((-z) * g ω₂ : ℝ) * Complex.I))]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg]

/-- Symmetrization of `strictlyAlphaStablePosProcess α c₀`: taking the difference of two
independent copies `X t ω.1 - X t ω.2` on `(strictlyAlphaStableLaw α c₀).prod
(strictlyAlphaStableLaw α c₀)` constructs a genuine symmetric $\alpha$-stable Lévy process with
scale constant `2 * c₀`. -/
theorem isSymmetricAlphaStableLevy_sub_prod {α c₀ : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hc₀ : 0 < c₀) :
    IsSymmetricAlphaStableLevy α (2 * c₀)
      ((strictlyAlphaStableLaw α c₀).prod (strictlyAlphaStableLaw α c₀))
      (fun t ω ↦ strictlyAlphaStablePosProcess α c₀ t ω.1 -
        strictlyAlphaStablePosProcess α c₀ t ω.2) := by
  let Q := strictlyAlphaStableLaw α c₀
  let X := strictlyAlphaStablePosProcess α c₀
  have hX := (isSpectrallyPositiveLevyProcess_strictlyAlphaStablePosProcess hα1 hα2 hc₀).1
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  let P := Q.prod Q
  let L : ℝ → Measure (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ := fun t ω ↦ X t ω.1 - X t ω.2
  have hL_meas : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (L t) := fun t ht ↦
    ((hX.measurable_eval ht).comp measurable_fst).sub ((hX.measurable_eval ht).comp measurable_snd)
  have hL_zero : ∀ ω, L 0 ω = 0 := fun ω ↦ by
    dsimp only [L, X]; rw [hX.zero_apply ω.1, hX.zero_apply ω.2, sub_zero]
  have hL_cadlag : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ L (t : ℝ) ω) := fun ω ↦
    (hX.isCadlag ω.1).sub (hX.isCadlag ω.2)
  have hL_stat : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      P.map (fun ω ↦ L t ω - L s ω) = P.map (L (t - s)) := fun s t hs hst ↦ by
    have hm1 : Measurable (fun ω₁ ↦ X t ω₁ - X s ω₁) :=
      (hX.measurable_eval (hs.trans hst)).sub (hX.measurable_eval hs)
    have h1 : P.map (fun ω ↦ L t ω - L s ω) =
        ((Q.map (fun ω₁ ↦ X t ω₁ - X s ω₁)).prod (Q.map (fun ω₂ ↦ X t ω₂ - X s ω₂))).map
          (fun p : ℝ × ℝ ↦ p.1 - p.2) := by
      rw [Measure.map_prod_map Q Q hm1 hm1, Measure.map_map measurable_sub (hm1.prodMap hm1)]
      congr 1; ext ω; simp [L]; ring
    have hm2 := hX.measurable_eval (sub_nonneg.mpr hst)
    have h2 : P.map (L (t - s)) =
        ((Q.map (X (t - s))).prod (Q.map (X (t - s)))).map (fun p : ℝ × ℝ ↦ p.1 - p.2) := by
      rw [Measure.map_prod_map Q Q hm2 hm2, Measure.map_map measurable_sub (hm2.prodMap hm2)]; rfl
    rw [h1, hX.map_sub_eq hs hst, h2]
  have hL_cont : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun s ↦ P {ω | ε < ‖L s ω - L t ω‖}) (𝓝[Ici 0] t) (𝓝 0) := by
    intro t ht ε hε
    have hlim2 : Tendsto (fun s ↦ (2 : ℝ≥0∞) * Q {ω₁ | ε / 2 < ‖X s ω₁ - X t ω₁‖})
        (𝓝[Ici 0] t) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul
        (hX.tendsto_measure_norm_sub_gt ht (half_pos hε)) (Or.inr ENNReal.ofNat_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
    let A := {ω₁ | ε / 2 < ‖X s ω₁ - X t ω₁‖}
    have hsub : {ω | ε < ‖L s ω - L t ω‖} ⊆ A ×ˢ univ ∪ univ ×ˢ A := fun ω hω ↦ by
      simp only [mem_ofPred_eq, Real.norm_eq_abs] at hω
      have htri : |L s ω - L t ω| ≤ |X s ω.1 - X t ω.1| + |X s ω.2 - X t ω.2| := by
        rw [show L s ω - L t ω = (X s ω.1 - X t ω.1) - (X s ω.2 - X t ω.2) by dsimp [L]; ring]
        exact abs_sub _ _
      by_cases h1 : ε / 2 < |X s ω.1 - X t ω.1|
      · exact Or.inl ⟨by simpa [A, Real.norm_eq_abs] using h1, mem_univ _⟩
      · exact Or.inr ⟨mem_univ _, by simpa [A, Real.norm_eq_abs] using (by linarith :
          ε / 2 < |X s ω.2 - X t ω.2|)⟩
    calc P {ω | ε < ‖L s ω - L t ω‖} ≤ P (A ×ˢ univ ∪ univ ×ˢ A) := measure_mono hsub
      _ ≤ P (A ×ˢ univ) + P (univ ×ˢ A) := measure_union_le _ _
      _ = 2 * Q A := by simp [P, Measure.prod_prod, two_mul]
  have hL_indep : HasIndepIncrements (fun t : ℝ≥0 ↦ L (t : ℝ)) P := by
    intro n τ hτ
    let Δ : Fin n → Measure (ℝ × ℝ) → ℝ := fun i ω₁ ↦
      X (τ i.succ : ℝ) ω₁ - X (τ i.castSucc : ℝ) ω₁
    have hInd : iIndepFun Δ Q := hX.hasIndepIncrements n τ hτ
    have hΔm (i : Fin n) : Measurable (Δ i) :=
      (hX.measurable_eval (NNReal.coe_nonneg _)).sub (hX.measurable_eval (NNReal.coe_nonneg _))
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S s hs
    have hpre_eq : (⋂ i ∈ S, (fun ω ↦ L (τ i.succ : ℝ) ω - L (τ i.castSucc : ℝ) ω) ⁻¹' s i) =
        ⋂ i ∈ S, (fun ω : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦ Δ i ω.1 - Δ i ω.2) ⁻¹' s i := by
      ext ω; simp only [mem_iInter, mem_preimage, L, Δ]
      exact forall₂_congr fun i _ ↦ by rw [sub_sub_sub_comm]
    rw [hpre_eq]
    let E := ⋂ i ∈ S, (fun ω : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦ Δ i ω.1 - Δ i ω.2) ⁻¹' s i
    have hEm : MeasurableSet E := MeasurableSet.biInter S.countable_toSet fun i hi ↦
      (hs i hi).preimage (((hΔm i).comp measurable_fst).sub ((hΔm i).comp measurable_snd))
    let f : Fin n → ℝ → ℝ≥0∞ := fun i y ↦
      ∫⁻ x : ℝ, (s i).indicator 1 (y - x) ∂(Q.map (Δ i))
    have hfm (i : Fin n) (hi : i ∈ S) : Measurable (f i) :=
      ((measurable_const.indicator (hs i hi)).comp
        (measurable_fst.sub measurable_snd)).lintegral_prod_right'
    have hf_eval (i : Fin n) (hi : i ∈ S) (y : ℝ) :
        f i y = Q (Δ i ⁻¹' ((fun x ↦ y - x) ⁻¹' s i)) := by
      dsimp only [f]
      rw [show (fun x ↦ (s i).indicator (1 : ℝ → ℝ≥0∞) (y - x)) =
          ((s i).indicator 1) ∘ (fun x ↦ y - x) from rfl,
        lintegral_map (f := ((s i).indicator 1) ∘ (fun x ↦ y - x))
          ((measurable_const.indicator (hs i hi)).comp (measurable_const_sub y)) (hΔm i)]
      have heq : (fun ω₂ ↦ ((s i).indicator (1 : ℝ → ℝ≥0∞) ∘ (fun x ↦ y - x)) (Δ i ω₂)) =
          (Δ i ⁻¹' ((fun x ↦ y - x) ⁻¹' s i)).indicator 1 := by
        ext ω₂; by_cases h : y - Δ i ω₂ ∈ s i <;> simp [h]
      rw [heq,
        lintegral_indicator_one (((hs i hi).preimage (measurable_const_sub y)).preimage (hΔm i))]
    have hP_E : P E = ∫⁻ ω₁, ∏ i ∈ S, f i (Δ i ω₁) ∂Q := by
      rw [show P E = ∫⁻ ω₁, Q (Prod.mk ω₁ ⁻¹' E) ∂Q from Measure.prod_apply hEm]
      refine lintegral_congr_ae (ae_of_all _ fun ω₁ ↦ ?_)
      dsimp only
      have hslice : Prod.mk ω₁ ⁻¹' E = ⋂ i ∈ S, Δ i ⁻¹' ((fun x ↦ Δ i ω₁ - x) ⁻¹' s i) := by
        ext ω₂; simp [E]
      rw [hslice, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hInd S
        ((fun i hi ↦ (hs i hi).preimage (measurable_const_sub _)) :
          ∀ i ∈ S, MeasurableSet ((fun x ↦ Δ i ω₁ - x) ⁻¹' s i))]
      exact Finset.prod_congr rfl fun i hi ↦ (hf_eval i hi (Δ i ω₁)).symm
    have hInd_f : iIndepFun (fun i ω₁ ↦ if i ∈ S then f i (Δ i ω₁) else 1) Q :=
      hInd.comp (fun i y ↦ if i ∈ S then f i y else 1) fun i ↦ by
        by_cases hi : i ∈ S
        · simp [hi, hfm i hi]
        · simp [hi, measurable_const]
    have hprod_eq : ∫⁻ ω₁, ∏ i ∈ S, f i (Δ i ω₁) ∂Q = ∏ i ∈ S, ∫⁻ ω₁, f i (Δ i ω₁) ∂Q := by
      have hc1 : ∫⁻ ω₁, ∏ i ∈ S, f i (Δ i ω₁) ∂Q =
          ∫⁻ ω₁, ∏ i ∈ S, (if i ∈ S then f i (Δ i ω₁) else 1) ∂Q :=
        lintegral_congr_ae (ae_of_all _ fun ω₁ ↦
          Finset.prod_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte])
      have hc2 : (∏ i ∈ S, ∫⁻ ω₁, (if i ∈ S then f i (Δ i ω₁) else 1) ∂Q) =
          ∏ i ∈ S, ∫⁻ ω₁, f i (Δ i ω₁) ∂Q :=
        Finset.prod_congr rfl fun i hi ↦
          lintegral_congr_ae (ae_of_all _ fun ω₁ ↦ by simp only [hi, ↓reduceIte])
      rw [hc1, ← hc2]
      exact lintegral_prod_eq_prod_lintegral_of_indepFun S _ hInd_f fun i ↦ by
        split_ifs with hi
        · exact (hfm i hi).comp (hΔm i)
        · exact measurable_const
    have hfac_eval (i : Fin n) (hi : i ∈ S) : ∫⁻ ω₁, f i (Δ i ω₁) ∂Q =
        P ((fun ω ↦ L (τ i.succ : ℝ) ω - L (τ i.castSucc : ℝ) ω) ⁻¹' s i) := by
      have hEi : MeasurableSet ((fun ω : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
          Δ i ω.1 - Δ i ω.2) ⁻¹' s i) :=
        (hs i hi).preimage (((hΔm i).comp measurable_fst).sub ((hΔm i).comp measurable_snd))
      have hpre_i : (fun ω ↦ L (τ i.succ : ℝ) ω - L (τ i.castSucc : ℝ) ω) ⁻¹' s i =
          (fun ω : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦ Δ i ω.1 - Δ i ω.2) ⁻¹' s i := by
        ext ω; simp only [mem_preimage, L, Δ]; rw [sub_sub_sub_comm]
      rw [hpre_i, Measure.prod_apply hEi]
      refine lintegral_congr_ae (ae_of_all _ fun ω₁ ↦ ?_)
      dsimp only
      rw [hf_eval i hi (Δ i ω₁)]
      rfl
    rw [hP_E, hprod_eq, Finset.prod_congr rfl hfac_eval]
  have hL_char : ∀ t ≥ 0, ∀ z : ℝ,
      charFun (P.map (L t)) z = Complex.exp (-((|z| ^ α * (2 * c₀) * t : ℝ) : ℂ)) := by
    intro t ht z
    rw [charFun_map_sub_prod Q Q (hX.measurable_eval ht) (hX.measurable_eval ht) z,
      charFun_map_strictlyAlphaStablePosProcess hα1 hα2 hc₀ ht z,
      charFun_map_strictlyAlphaStablePosProcess hα1 hα2 hc₀ ht (-z),
      ← Complex.exp_add, abs_neg, Real.sign_neg]
    congr 1; push_cast; ring
  exact isSymmetricAlphaStableLevy_iff.mpr ⟨hα1, hα2, by positivity,
    ⟨⟨inferInstance, hL_meas, ae_of_all _ hL_zero, hL_indep, hL_stat, hL_cont⟩,
      hL_cadlag, hL_zero⟩, hL_char⟩

/-- Concrete non-vacuity witness at $\alpha = 3/2$ constructed from the symmetrized strictly
$(3/2)$-stable Lévy process `strictlyAlphaStablePosProcess (3/2) 1`, with $\lambda = 1$, $x = 1$,
$y = 2$, $C_\alpha = 2$, and $\sigma_t = t^{2/3}$, jointly satisfying `IsSymmetricAlphaStableLevy`,
`HasLinearProcessLaw`, total variation and $\mathcal{W}_p$ mixing, and `HasProfileCutoff` in both
total variation and Wasserstein-$p$ for every $1 \le p < 3/2$. -/
theorem exists_stableIntegratedOU_cutoff_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (L : ℝ → Ω → ℝ),
      IsSymmetricAlphaStableLevy (3 / 2) 2 P L ∧
      HasLinearProcessLaw (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.toLp 2 ![(-1 : ℝ)])
        P (stableIntegratedCenteredYVec L 1 1 2) P (stableIntegratedStochasticConvVec L 1) ∧
      Tendsto (fun t : ℝ ↦
        probTvDist (P.map (fun ω ↦ (t ^ (2 / 3 : ℝ))⁻¹ * stableIntegratedStochasticConv L 1 t ω))
          (TauCeti.Probability.stableMeasure (3 / 2) 0 (Real.toNNReal ((2 : ℝ) ^ (2 / 3 : ℝ))) 0))
        atTop (𝓝 0) ∧
      (∀ p : ℝ, 1 ≤ p → p < 3 / 2 →
        Tendsto (fun t : ℝ ↦
          wassersteinDist p
            (P.map (fun ω ↦ (t ^ (2 / 3 : ℝ))⁻¹ * stableIntegratedStochasticConv L 1 t ω))
            (TauCeti.Probability.stableMeasure (3 / 2) 0
              (Real.toNNReal ((2 : ℝ) ^ (2 / 3 : ℝ))) 0)) atTop (𝓝 0)) ∧
      HasProfileCutoff
        (multivariateTvDiscrepancy P (stableIntegratedCenteredYVec L 1 1 2)
          (TauCeti.Probability.stableMeasure (3 / 2) 0 (Real.toNNReal ((2 : ℝ) ^ (2 / 3 : ℝ))) 0)
          (fun z : ℝ ↦ WithLp.toLp 2 ![z]) (fun t ↦ t ^ (2 / 3 : ℝ)))
        (cutoffTime 1 1 (fun t ↦ t ^ (2 / 3 : ℝ))) (fun _ ↦ 1)
        (fun r ↦ probTvDist
          ((TauCeti.Probability.stableMeasure (3 / 2) 0
            (Real.toNNReal ((2 : ℝ) ^ (2 / 3 : ℝ))) 0).map (fun z ↦ Real.exp (-r) * (-1) + z))
          (TauCeti.Probability.stableMeasure (3 / 2) 0
            (Real.toNNReal ((2 : ℝ) ^ (2 / 3 : ℝ))) 0))
        1 ∧
      (∀ p : ℝ, 1 ≤ p → p < 3 / 2 →
        HasProfileCutoff
          (multivariateWpDiscrepancy p P (stableIntegratedCenteredYVec L 1 1 2)
            (TauCeti.Probability.stableMeasure (3 / 2) 0
              (Real.toNNReal ((2 : ℝ) ^ (2 / 3 : ℝ))) 0)
            (fun z : ℝ ↦ WithLp.toLp 2 ![z]) (fun t ↦ t ^ (2 / 3 : ℝ)))
          (cutoffTime 1 1 (fun t ↦ t ^ (2 / 3 : ℝ))) (fun _ ↦ 1) (fun r ↦ Real.exp (-r)) ⊤) := by
  let Q := strictlyAlphaStableLaw (3 / 2) 1
  let P := Q.prod Q
  let L : ℝ → Measure (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ := fun t ω ↦
    strictlyAlphaStablePosProcess (3 / 2) 1 t ω.1 -
      strictlyAlphaStablePosProcess (3 / 2) 1 t ω.2
  have hL : IsSymmetricAlphaStableLevy (3 / 2) 2 P L := by
    simpa only [mul_one] using
      isSymmetricAlphaStableLevy_sub_prod (α := 3 / 2) (c₀ := 1) (by norm_num) (by norm_num) one_pos
  have : IsProbabilityMeasure P := hL.isLevyProcess.isProbabilityMeasure
  have hLaw := hasLinearProcessLaw_stableIntegratedOUVec hL.isLevyProcess one_ne_zero 1 2
  simp only [one_smul, div_one] at hLaw
  have hinv : (3 / 2 : ℝ)⁻¹ = 2 / 3 := by norm_num
  have hS_tv := tendsto_probTvDist_stableIntegratedStochasticConv hL one_pos
  simp only [inv_one, one_mul, hinv] at hS_tv
  have hS_wp : ∀ p : ℝ, 1 ≤ p → p < 3 / 2 →
      Tendsto (fun t : ℝ ↦
        wassersteinDist p
          (P.map (fun ω ↦ (t ^ (2 / 3 : ℝ))⁻¹ * stableIntegratedStochasticConv L 1 t ω))
          (TauCeti.Probability.stableMeasure (3 / 2) 0
            (Real.toNNReal ((2 : ℝ) ^ (2 / 3 : ℝ))) 0)) atTop (𝓝 0) := fun p hp hpα ↦ by
    simpa only [inv_one, one_mul, hinv] using
      tendsto_wassersteinDist_stableIntegratedStochasticConv hL hp hpα one_pos
  have hprof_tv := hasProfileCutoff_stableIntegratedOU_tv hL one_pos one_ne_zero 2
    one_pos (tendsto_const_nhds (x := (1 : ℝ)))
  simp only [inv_one, one_mul, div_one, neg_mul, mul_one, hinv] at hprof_tv
  have hprof_wp : ∀ p : ℝ, 1 ≤ p → p < 3 / 2 →
      HasProfileCutoff
        (multivariateWpDiscrepancy p P (stableIntegratedCenteredYVec L 1 1 2)
          (TauCeti.Probability.stableMeasure (3 / 2) 0 (Real.toNNReal ((2 : ℝ) ^ (2 / 3 : ℝ))) 0)
          (fun z : ℝ ↦ WithLp.toLp 2 ![z]) (fun t ↦ t ^ (2 / 3 : ℝ)))
        (cutoffTime 1 1 (fun t ↦ t ^ (2 / 3 : ℝ))) (fun _ ↦ 1) (fun r ↦ Real.exp (-r)) ⊤ :=
    fun p hp hpα ↦ by
      simpa only [inv_one, one_mul, div_one, abs_one, mul_one, neg_mul, hinv] using
        hasProfileCutoff_stableIntegratedOU_wasserstein hL hp hpα one_pos one_ne_zero 2
          one_pos (tendsto_const_nhds (x := (1 : ℝ)))
  exact ⟨Measure (ℝ × ℝ) × Measure (ℝ × ℝ), inferInstance, P, inferInstance, L,
    hL, hLaw, hS_tv, hS_wp, hprof_tv, hprof_wp⟩

end IntegratedStableOUCutoff

end Papers.arxiv_2502_07911

end
