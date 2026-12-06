module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Models with Accelerated
   Failure Conditionals", arXiv:2511.15769 (v1), https://arxiv.org/abs/2511.15769v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Covariance
public import PaperLib.Probability.Kernel.BivariateDensity
public import PaperLib.Statistics.Dependence.Copula.Sklar
public import PaperLib.Statistics.Survival.Defs
public import Papers.arxiv_2511_15769.Defs

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bivariate Measure Construction and Marginal Survival Laws for AFC Models

This module proves that whenever the mixed-partial density `afcJointDensity` is nonnegative on
$(0, \infty)^2$, the planar Lebesgue-weighted measure `afcJointMeasure` is a valid probability
measure on $\mathbb{R} \times \mathbb{R}$ realizing the joint survival specification
$P(X > x, Y > y) = \bar{F}_0(x)\,\bar{F}_1(\beta(x) y)$, `HasAcceleratedFailureConditionals`, and
the marginal densities $f_X(x) = f_0(x)$ and $f_Y(y) = \beta(0) f_1(\beta(0) y)$
(`arXiv:2511.15769v1`, `main.tex:100-131`).

## Main declarations

* `Papers.arxiv_2511_15769.integral_Ioi_afcJointDensity_right`
* `Papers.arxiv_2511_15769.iteratedIntegral_Ioi_afcJointDensity`
* `Papers.arxiv_2511_15769.isProbabilityMeasure_afcJointMeasure`
* `Papers.arxiv_2511_15769.hasBivariatePDF_afcJointMeasure`
* `Papers.arxiv_2511_15769.jointSurvival_afcJointMeasure`
* `Papers.arxiv_2511_15769.hasAcceleratedFailureConditionals_afcJointMeasure`
* `Papers.arxiv_2511_15769.survivalFun_fst_afcJointMeasure`
* `Papers.arxiv_2511_15769.survivalFun_snd_afcJointMeasure`
* `Papers.arxiv_2511_15769.fst_afcJointMeasure`
* `Papers.arxiv_2511_15769.snd_afcJointMeasure`
* `Papers.arxiv_2511_15769.covariance_eq_iteratedIntegral_afc_of_survival_le`

## Source correspondence

Source file: `main.tex` (`arXiv:2511.15769v1`):
* Marginal and joint survival / density recovery (`main.tex:100-131`):
  `integral_Ioi_afcJointDensity_right`, `iteratedIntegral_Ioi_afcJointDensity`,
  `isProbabilityMeasure_afcJointMeasure`, `hasBivariatePDF_afcJointMeasure`,
  `jointSurvival_afcJointMeasure`, `hasAcceleratedFailureConditionals_afcJointMeasure`,
  `survivalFun_fst_afcJointMeasure`, `survivalFun_snd_afcJointMeasure`,
  `fst_afcJointMeasure`, `snd_afcJointMeasure`.
* $L^1$ survival Hoeffding identity under tail sub-factorization (`main.tex:179-181`):
  `covariance_eq_iteratedIntegral_afc_of_survival_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_15769

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

private lemma afcJointDensity_nonneg_all {S₀ f₀ f₁ β β' : ℝ → ℝ}
    (hker_nn : ∀ x > 0, ∀ y > 0, 0 ≤ afcJointDensity S₀ f₀ f₁ β β' x y) (x y : ℝ) :
    0 ≤ afcJointDensity S₀ f₀ f₁ β β' x y := by
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · exact hker_nn x hx y hy
    · simp [afcJointDensity_of_nonpos_right _ _ _ _ _ x (not_lt.mp hy)]
  · simp [afcJointDensity_of_nonpos_left _ _ _ _ _ (not_lt.mp hx) y]

private lemma integrableOn_and_integral_Ioi_afcJointDensity_right {S₀ f₀ S₁ f₁ β β' : ℝ → ℝ}
    (h1 : IsSmoothLifetimePair S₁ f₁)
    (htf₁ : Tendsto (fun t : ℝ ↦ t * f₁ t) atTop (𝓝 0))
    (hf₁_diff : ∀ t > 0, DifferentiableAt ℝ f₁ t)
    (hf₁_cont0 : ContinuousWithinAt (fun t : ℝ ↦ t * f₁ t) (Ici 0) 0)
    (hker_nn : ∀ x > 0, ∀ y > 0, 0 ≤ afcJointDensity S₀ f₀ f₁ β β' x y)
    {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hβx : 0 < β x) :
    IntegrableOn (afcJointDensity S₀ f₀ f₁ β β' x) (Ioi y) ∧
      (∫ v in Ioi y, afcJointDensity S₀ f₀ f₁ β β' x v) =
        f₀ x * S₁ (β x * y) + S₀ x * β' x * y * f₁ (β x * y) := by
  have h1_c := h1.continuousOn_Ici
  rw [isSmoothLifetimePair_iff] at h1
  let G : ℝ → ℝ :=
    fun v ↦ f₀ x * S₁ (β x * v) + S₀ x * (β' x / β x) * ((β x * v) * f₁ (β x * v))
  have hG_cont : ContinuousWithinAt G (Ici y) y := by
    have hmul_cont : ContinuousWithinAt (fun v : ℝ ↦ β x * v) (Ici y) y :=
      (continuous_const.mul continuous_id).continuousWithinAt
    have hmaps : MapsTo (fun v : ℝ ↦ β x * v) (Ici y) (Ici 0) := fun v hv ↦
      mul_nonneg hβx.le (hy.trans hv)
    have hS1_c : ContinuousWithinAt (fun v ↦ S₁ (β x * v)) (Ici y) y :=
      ContinuousWithinAt.comp (g := S₁) (f := fun v ↦ β x * v)
        (h1_c (β x * y) (mul_nonneg hβx.le hy)) hmul_cont hmaps
    have htf1_c : ContinuousWithinAt (fun v ↦ (β x * v) * f₁ (β x * v)) (Ici y) y := by
      rcases eq_or_lt_of_le hy with rfl | hy_pos
      · have hf0' : ContinuousWithinAt (fun t : ℝ ↦ t * f₁ t) (Ici 0) (β x * 0) := by
          simpa only [mul_zero] using hf₁_cont0
        exact ContinuousWithinAt.comp (g := fun t : ℝ ↦ t * f₁ t) (f := fun v ↦ β x * v)
          hf0' hmul_cont hmaps
      · have hpos : 0 < β x * y := mul_pos hβx hy_pos
        have hdiff : ContinuousAt (fun t : ℝ ↦ t * f₁ t) (β x * y) :=
          continuousAt_id.mul (hf₁_diff (β x * y) hpos).continuousAt
        exact ContinuousWithinAt.comp (g := fun t : ℝ ↦ t * f₁ t) (f := fun v ↦ β x * v)
          hdiff.continuousWithinAt hmul_cont hmaps
    exact (continuousWithinAt_const.mul hS1_c).add (continuousWithinAt_const.mul htf1_c)
  have hG_deriv : ∀ v ∈ Ioi y, HasDerivAt G (-afcJointDensity S₀ f₀ f₁ β β' x v) v := by
    intro v hv
    have hv_pos : 0 < v := hy.trans_lt hv
    have htv_pos : 0 < β x * v := mul_pos hβx hv_pos
    have hlin : HasDerivAt (fun u : ℝ ↦ β x * u) (β x) v := by
      simpa using (hasDerivAt_id v).const_mul (β x)
    have hd1 : HasDerivAt (fun u : ℝ ↦ S₁ (β x * u)) (-f₁ (β x * v) * β x) v :=
      HasDerivAt.comp v (h1.2.2.2.1 (β x * v) htv_pos) hlin
    have huf1 : DifferentiableAt ℝ (fun u : ℝ ↦ u * f₁ u) (β x * v) :=
      differentiableAt_id.mul (hf₁_diff (β x * v) htv_pos)
    have hd2 : HasDerivAt (fun u : ℝ ↦ (β x * u) * f₁ (β x * u))
        (deriv (fun u : ℝ ↦ u * f₁ u) (β x * v) * β x) v :=
      HasDerivAt.comp v huf1.hasDerivAt hlin
    have hdG := (hd1.const_mul (f₀ x)).add (hd2.const_mul (S₀ x * (β' x / β x)))
    refine hdG.congr_deriv ?_
    rw [afcJointDensity_of_pos _ _ _ _ _ hx hv_pos]
    have hβne : β x ≠ 0 := hβx.ne'
    field_simp [hβne]
    ring
  have hG_neg : ∀ v ∈ Ioi y, -afcJointDensity S₀ f₀ f₁ β β' x v ≤ 0 := fun v hv ↦
    neg_nonpos.mpr (hker_nn x hx v (hy.trans_lt hv))
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have hmul_top : Tendsto (fun v : ℝ ↦ β x * v) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hβx tendsto_id
    have h1_lim := (h1.2.2.1.comp hmul_top).const_mul (f₀ x)
    have h2_lim := (htf₁.comp hmul_top).const_mul (S₀ x * (β' x / β x))
    simpa [G] using h1_lim.add h2_lim
  refine ⟨integrable_neg_iff.mp (integrableOn_Ioi_deriv_of_nonpos hG_cont hG_deriv hG_neg hG_lim),
    ?_⟩
  have hint := integral_Ioi_of_hasDerivAt_of_nonpos hG_cont hG_deriv hG_neg hG_lim
  have hsub : (∫ v in Ioi y, afcJointDensity S₀ f₀ f₁ β β' x v) =
      -∫ v in Ioi y, -afcJointDensity S₀ f₀ f₁ β β' x v := by
    rw [← integral_neg]
    simp
  rw [hsub, hint, zero_sub, neg_neg]
  dsimp [G]
  have hβne : β x ≠ 0 := hβx.ne'
  field_simp [hβne]

/-- Inner `y`-tail integral of `afcJointDensity`: for `x > 0` and `y ≥ 0`, integrating out `v > y`
recovers `-∂/∂x [S₀(x) S₁(β(x) y)] = f₀(x) S₁(β(x) y) + S₀(x) β'(x) y f₁(β(x) y)`. -/
theorem integral_Ioi_afcJointDensity_right {S₀ f₀ S₁ f₁ β β' : ℝ → ℝ}
    (h1 : IsSmoothLifetimePair S₁ f₁)
    (htf₁ : Tendsto (fun t : ℝ ↦ t * f₁ t) atTop (𝓝 0))
    (hf₁_diff : ∀ t > 0, DifferentiableAt ℝ f₁ t)
    (hf₁_cont0 : ContinuousWithinAt (fun t : ℝ ↦ t * f₁ t) (Ici 0) 0)
    (hker_nn : ∀ x > 0, ∀ y > 0, 0 ≤ afcJointDensity S₀ f₀ f₁ β β' x y)
    {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hβx : 0 < β x) :
    ∫ v in Ioi y, afcJointDensity S₀ f₀ f₁ β β' x v =
      f₀ x * S₁ (β x * y) + S₀ x * β' x * y * f₁ (β x * y) :=
  (integrableOn_and_integral_Ioi_afcJointDensity_right h1 htf₁ hf₁_diff hf₁_cont0 hker_nn
    hx hy hβx).2

/-- Iterated quadrant tail integral of `afcJointDensity`: for `x ≥ 0` and `y ≥ 0`,
`∫ u in (x, ∞), ∫ v in (y, ∞), afcJointDensity u v = S₀ x * S₁ (β x * y)`. -/
theorem iteratedIntegral_Ioi_afcJointDensity {S₀ f₀ S₁ f₁ β β' : ℝ → ℝ}
    (h0 : IsSmoothLifetimePair S₀ f₀) (h1 : IsSmoothLifetimePair S₁ f₁)
    (htf₁ : Tendsto (fun t : ℝ ↦ t * f₁ t) atTop (𝓝 0))
    (hf₁_diff : ∀ t > 0, DifferentiableAt ℝ f₁ t)
    (hf₁_cont0 : ContinuousWithinAt (fun t : ℝ ↦ t * f₁ t) (Ici 0) 0)
    (hβ_cont : ContinuousWithinAt β (Ici 0) 0)
    (hβ_pos : ∀ x ≥ 0, 0 < β x)
    (hβ_deriv : ∀ x > 0, HasDerivAt β (β' x) x)
    (hker_nn : ∀ x > 0, ∀ y > 0, 0 ≤ afcJointDensity S₀ f₀ f₁ β β' x y)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ u in Ioi x, ∫ v in Ioi y, afcJointDensity S₀ f₀ f₁ β β' u v) = S₀ x * S₁ (β x * y) := by
  have h0_c := h0.continuousOn_Ici
  have h1_c := h1.continuousOn_Ici
  have h0_pos : ∀ u ≥ 0, 0 < S₀ u := fun u hu ↦ h0.pos_of_nonneg hu
  have h1_pos : ∀ t ≥ 0, 0 < S₁ t := fun t ht ↦ h1.pos_of_nonneg ht
  have h1_le1 : ∀ t ≥ 0, S₁ t ≤ 1 := fun t ht ↦ h1.le_one_of_nonneg ht
  let H : ℝ → ℝ := fun u ↦ S₀ u * S₁ (β u * y)
  let g : ℝ → ℝ := fun u ↦ f₀ u * S₁ (β u * y) + S₀ u * β' u * y * f₁ (β u * y)
  have hβ_on : ContinuousOn β (Ici 0) := by
    intro u hu
    rcases eq_or_lt_of_le (mem_Ici.mp hu) with rfl | hu_pos
    · exact hβ_cont
    · exact (hβ_deriv u hu_pos).continuousAt.continuousWithinAt
  have hH_cont : ContinuousWithinAt H (Ici x) x := by
    have hS0_c := (h0_c x hx).mono (Ici_subset_Ici.mpr hx)
    have hmul_c : ContinuousWithinAt (fun u ↦ β u * y) (Ici x) x :=
      ((hβ_on x hx).mono (Ici_subset_Ici.mpr hx)).mul continuousWithinAt_const
    have hmaps : MapsTo (fun u ↦ β u * y) (Ici x) (Ici 0) := fun u hu ↦
      mul_nonneg (hβ_pos u (hx.trans hu)).le hy
    have hS1_c : ContinuousWithinAt (fun u ↦ S₁ (β u * y)) (Ici x) x :=
      ContinuousWithinAt.comp (g := S₁) (f := fun u ↦ β u * y)
        (h1_c (β x * y) (mul_nonneg (hβ_pos x hx).le hy)) hmul_c hmaps
    exact hS0_c.mul hS1_c
  have hg_eq : ∀ u ∈ Ioi x,
      (∫ v in Ioi y, afcJointDensity S₀ f₀ f₁ β β' u v) = g u := by
    intro u hu
    have hu_pos : 0 < u := hx.trans_lt hu
    exact integral_Ioi_afcJointDensity_right h1 htf₁ hf₁_diff hf₁_cont0 hker_nn
      hu_pos hy (hβ_pos u hu_pos.le)
  rw [isSmoothLifetimePair_iff] at h0 h1
  have hH_deriv : ∀ u ∈ Ioi x, HasDerivAt H (-g u) u := by
    intro u hu
    have hu_pos : 0 < u := hx.trans_lt hu
    have hd0 := h0.2.2.2.1 u hu_pos
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · have hHeq : H = fun t ↦ S₀ t * S₁ 0 := by ext t; simp [H]
      rw [hHeq]
      simpa [g, h1.1] using hd0.mul_const (S₁ 0)
    · have htu_pos : 0 < β u * y := mul_pos (hβ_pos u hu_pos.le) hy_pos
      have hdβ : HasDerivAt (fun t ↦ β t * y) (β' u * y) u :=
        (hβ_deriv u hu_pos).mul_const y
      have hd1 : HasDerivAt (fun t ↦ S₁ (β t * y)) (-f₁ (β u * y) * (β' u * y)) u :=
        HasDerivAt.comp u (h1.2.2.2.1 (β u * y) htu_pos) hdβ
      refine (hd0.mul hd1).congr_deriv ?_
      dsimp [g]
      ring
  have hg_nn : ∀ u ∈ Ioi x, 0 ≤ g u := by
    intro u hu
    rw [← hg_eq u hu]
    refine setIntegral_nonneg measurableSet_Ioi fun v hv ↦ ?_
    exact hker_nn u (hx.trans_lt hu) v (hy.trans_lt hv)
  have hH_lim : Tendsto H atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0.2.2.1
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have hS0_nn : 0 ≤ S₀ u := (h0_pos u hu).le
    have htu_nn : 0 ≤ β u * y := mul_nonneg (hβ_pos u hu).le hy
    have hS1_nn : 0 ≤ S₁ (β u * y) := (h1_pos (β u * y) htu_nn).le
    have hS1_le : S₁ (β u * y) ≤ 1 := h1_le1 (β u * y) htu_nn
    rw [Real.norm_of_nonneg (mul_nonneg hS0_nn hS1_nn)]
    exact mul_le_of_le_one_right hS0_nn hS1_le
  have hint := integral_Ioi_of_hasDerivAt_of_nonpos hH_cont hH_deriv
    (fun u hu ↦ neg_nonpos.mpr (hg_nn u hu)) hH_lim
  have hcongr : (∫ u in Ioi x, ∫ v in Ioi y, afcJointDensity S₀ f₀ f₁ β β' u v) =
      ∫ u in Ioi x, g u := setIntegral_congr_fun measurableSet_Ioi hg_eq
  rw [hcongr]
  have hsub : (∫ u in Ioi x, g u) = -∫ u in Ioi x, -g u := by
    rw [← integral_neg]; simp
  rw [hsub, hint, zero_sub, neg_neg]

/-- When `afcJointDensity ≥ 0` on `(0, ∞)²`, `afcJointMeasure` is a genuine probability measure on
`ℝ × ℝ`. -/
theorem isProbabilityMeasure_afcJointMeasure {S₀ f₀ S₁ f₁ β β' : ℝ → ℝ}
    (h0 : IsSmoothLifetimePair S₀ f₀) (h1 : IsSmoothLifetimePair S₁ f₁)
    (htf₁ : Tendsto (fun t : ℝ ↦ t * f₁ t) atTop (𝓝 0))
    (hf₁_diff : ∀ t > 0, DifferentiableAt ℝ f₁ t)
    (hf₁_cont0 : ContinuousWithinAt (fun t : ℝ ↦ t * f₁ t) (Ici 0) 0)
    (hS₀_meas : Measurable S₀)
    (hβ_pos : ∀ x ≥ 0, 0 < β x)
    (hβ_meas : Measurable β) (hβ'_meas : Measurable β')
    (hker_nn : ∀ x > 0, ∀ y > 0, 0 ≤ afcJointDensity S₀ f₀ f₁ β β' x y) :
    IsProbabilityMeasure (afcJointMeasure S₀ f₀ f₁ β β') := by
  constructor
  have hf0_int : IntegrableOn f₀ (Ioi 0) := h0.integrableOn_Ioi (le_refl 0)
  have hf0_eq : ∫ u in Ioi 0, f₀ u = S₀ 0 := h0.integral_Ioi_eq (le_refl 0)
  have h0_raw := h0
  have h1_raw := h1
  rw [isSmoothLifetimePair_iff] at h0_raw h1_raw
  rw [afcJointMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hm : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (afcJointDensity S₀ f₀ f₁ β β' p.1 p.2)) :=
    (measurable_uncurry_afcJointDensity hS₀_meas h0_raw.2.2.2.2.2 h1_raw.2.2.2.2.2
      hβ_meas hβ'_meas).ennreal_ofReal
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have hinner : ∀ x : ℝ,
      (∫⁻ y : ℝ, ENNReal.ofReal (afcJointDensity S₀ f₀ f₁ β β' x y)) =
        (Ioi (0 : ℝ)).indicator (fun u ↦ ENNReal.ofReal (f₀ u)) x := by
    intro x
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem hx]
      have hsupp : (∫⁻ y : ℝ, ENNReal.ofReal (afcJointDensity S₀ f₀ f₁ β β' x y)) =
          ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (afcJointDensity S₀ f₀ f₁ β β' x y) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        congr 1; ext y
        by_cases hy : 0 < y
        · simp [Set.indicator_of_mem, hy]
        · simp [Set.indicator_of_notMem, hy,
            afcJointDensity_of_nonpos_right _ _ _ _ _ x (not_lt.mp hy)]
      rw [hsupp]
      have hpair := integrableOn_and_integral_Ioi_afcJointDensity_right h1 htf₁ hf₁_diff
        hf₁_cont0 hker_nn hx (le_refl 0) (hβ_pos x hx.le)
      have hnn_y : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] afcJointDensity S₀ f₀ f₁ β β' x :=
        ae_of_all _ fun y ↦ afcJointDensity_nonneg_all hker_nn x y
      rw [← ofReal_integral_eq_lintegral_ofReal hpair.1 hnn_y, hpair.2]
      simp [h1_raw.1]
    · rw [Set.indicator_of_notMem hx]
      simp [afcJointDensity_of_nonpos_left _ _ _ _ _ (not_lt.mp hx)]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ioi]
  have hnn_x : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f₀ :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ (h0_raw.2.2.2.2.1 x hx).le
  rw [← ofReal_integral_eq_lintegral_ofReal hf0_int hnn_x, hf0_eq, h0_raw.1]
  simp

/-- The coordinate projections `(Prod.fst, Prod.snd)` under `afcJointMeasure` admit bivariate
Lebesgue density `afcJointDensity`. -/
theorem hasBivariatePDF_afcJointMeasure {S₀ f₀ f₁ β β' : ℝ → ℝ}
    (hS₀_meas : Measurable S₀) (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hβ_meas : Measurable β) (hβ'_meas : Measurable β')
    (hker_nn : ∀ x > 0, ∀ y > 0, 0 ≤ afcJointDensity S₀ f₀ f₁ β β' x y) :
    HasBivariatePDF Prod.fst Prod.snd (afcJointMeasure S₀ f₀ f₁ β β')
      (afcJointDensity S₀ f₀ f₁ β β') := by
  rw [hasBivariatePDF_iff]
  refine ⟨measurable_fst, measurable_snd,
    measurable_uncurry_afcJointDensity hS₀_meas hf₀_meas hf₁_meas hβ_meas hβ'_meas,
    afcJointDensity_nonneg_all hker_nn, ?_⟩
  simp [afcJointMeasure_def]

private lemma hasBivariatePDF_of_smoothLifetimePair {S₀ f₀ S₁ f₁ β β' : ℝ → ℝ}
    (h0 : IsSmoothLifetimePair S₀ f₀) (h1 : IsSmoothLifetimePair S₁ f₁)
    (hS₀_meas : Measurable S₀) (hβ_meas : Measurable β) (hβ'_meas : Measurable β')
    (hker_nn : ∀ x > 0, ∀ y > 0, 0 ≤ afcJointDensity S₀ f₀ f₁ β β' x y) :
    HasBivariatePDF Prod.fst Prod.snd (afcJointMeasure S₀ f₀ f₁ β β')
      (afcJointDensity S₀ f₀ f₁ β β') := by
  rw [isSmoothLifetimePair_iff] at h0 h1
  exact hasBivariatePDF_afcJointMeasure hS₀_meas h0.2.2.2.2.2 h1.2.2.2.2.2 hβ_meas hβ'_meas hker_nn

/-- On `[0, ∞)²`, the joint survival function of `afcJointMeasure` equals `S₀ x * S₁ (β x * y)`. -/
theorem jointSurvival_afcJointMeasure {S₀ f₀ S₁ f₁ β β' : ℝ → ℝ}
    (h0 : IsSmoothLifetimePair S₀ f₀) (h1 : IsSmoothLifetimePair S₁ f₁)
    (htf₁ : Tendsto (fun t : ℝ ↦ t * f₁ t) atTop (𝓝 0))
    (hf₁_diff : ∀ t > 0, DifferentiableAt ℝ f₁ t)
    (hf₁_cont0 : ContinuousWithinAt (fun t : ℝ ↦ t * f₁ t) (Ici 0) 0)
    (hS₀_meas : Measurable S₀)
    (hβ_cont : ContinuousWithinAt β (Ici 0) 0)
    (hβ_pos : ∀ x ≥ 0, 0 < β x)
    (hβ_deriv : ∀ x > 0, HasDerivAt β (β' x) x)
    (hβ_meas : Measurable β) (hβ'_meas : Measurable β')
    (hker_nn : ∀ x > 0, ∀ y > 0, 0 ≤ afcJointDensity S₀ f₀ f₁ β β' x y)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    jointSurvival (afcJointMeasure S₀ f₀ f₁ β β') x y = S₀ x * S₁ (β x * y) := by
  have : IsProbabilityMeasure (afcJointMeasure S₀ f₀ f₁ β β') :=
    isProbabilityMeasure_afcJointMeasure h0 h1 htf₁ hf₁_diff hf₁_cont0 hS₀_meas hβ_pos
      hβ_meas hβ'_meas hker_nn
  have hpdf := hasBivariatePDF_of_smoothLifetimePair h0 h1 hS₀_meas hβ_meas hβ'_meas hker_nn
  rw [jointSurvival_def, Measure.real]
  have hset : (Ioi x ×ˢ Ioi y : Set (ℝ × ℝ)) = {p : ℝ × ℝ | x < p.1 ∧ y < p.2} := rfl
  rw [hset, hpdf.toReal_measure_lt_and_lt x y]
  exact iteratedIntegral_Ioi_afcJointDensity h0 h1 htf₁ hf₁_diff hf₁_cont0 hβ_cont hβ_pos
    hβ_deriv hker_nn hx hy

/-- The canonical coordinate projections `(Prod.fst, Prod.snd)` on `afcJointMeasure` satisfy
`HasAcceleratedFailureConditionals`. -/
theorem hasAcceleratedFailureConditionals_afcJointMeasure {S₀ f₀ S₁ f₁ β β' : ℝ → ℝ}
    (h0 : IsSmoothLifetimePair S₀ f₀) (h1 : IsSmoothLifetimePair S₁ f₁)
    (htf₁ : Tendsto (fun t : ℝ ↦ t * f₁ t) atTop (𝓝 0))
    (hf₁_diff : ∀ t > 0, DifferentiableAt ℝ f₁ t)
    (hf₁_cont0 : ContinuousWithinAt (fun t : ℝ ↦ t * f₁ t) (Ici 0) 0)
    (hS₀_meas : Measurable S₀)
    (hβ_cont : ContinuousWithinAt β (Ici 0) 0)
    (hβ_pos : ∀ x ≥ 0, 0 < β x)
    (hβ_deriv : ∀ x > 0, HasDerivAt β (β' x) x)
    (hβ_meas : Measurable β) (hβ'_meas : Measurable β')
    (hker_nn : ∀ x > 0, ∀ y > 0, 0 ≤ afcJointDensity S₀ f₀ f₁ β β' x y) :
    HasAcceleratedFailureConditionals Prod.fst Prod.snd
      (afcJointMeasure S₀ f₀ f₁ β β') S₀ S₁ β := by
  have : IsProbabilityMeasure (afcJointMeasure S₀ f₀ f₁ β β') :=
    isProbabilityMeasure_afcJointMeasure h0 h1 htf₁ hf₁_diff hf₁_cont0 hS₀_meas hβ_pos
      hβ_meas hβ'_meas hker_nn
  have hpdf := hasBivariatePDF_of_smoothLifetimePair h0 h1 hS₀_meas hβ_meas hβ'_meas hker_nn
  have h1_zero : S₁ 0 = 1 := (isSmoothLifetimePair_iff.mp h1).1
  have hsupp : ∀ x y, x < 0 ∨ y < 0 → afcJointDensity S₀ f₀ f₁ β β' x y = 0 := by
    rintro x y (hx | hy)
    · exact afcJointDensity_of_nonpos_left _ _ _ _ _ hx.le y
    · exact afcJointDensity_of_nonpos_right _ _ _ _ _ x hy.le
  rw [hasAcceleratedFailureConditionals_iff]
  refine ⟨measurable_fst, measurable_snd, hpdf.measure_fst_nonpos_eq_zero hsupp,
    hpdf.measure_snd_nonpos_eq_zero hsupp, ?_, ?_⟩
  · intro x hx
    have hypos : ∀ᵐ p ∂afcJointMeasure S₀ f₀ f₁ β β', 0 < p.2 := by
      rw [ae_iff]
      simpa [not_lt] using hpdf.measure_snd_nonpos_eq_zero hsupp
    have hcongr : afcJointMeasure S₀ f₀ f₁ β β' {p : ℝ × ℝ | x < p.1} =
        afcJointMeasure S₀ f₀ f₁ β β' (Ioi x ×ˢ Ioi 0) := by
      refine measure_congr ?_
      filter_upwards [hypos] with p hp
      simp [hp]
    have heq : (afcJointMeasure S₀ f₀ f₁ β β').real {p : ℝ × ℝ | x < p.1} =
        jointSurvival (afcJointMeasure S₀ f₀ f₁ β β') x 0 := by
      rw [jointSurvival_def, Measure.real, Measure.real, hcongr]
    rw [heq, jointSurvival_afcJointMeasure h0 h1 htf₁ hf₁_diff hf₁_cont0 hS₀_meas
      hβ_cont hβ_pos hβ_deriv hβ_meas hβ'_meas hker_nn hx.le (le_refl 0), mul_zero,
      h1_zero, mul_one]
  · intro x hx y hy
    have heq : (afcJointMeasure S₀ f₀ f₁ β β').real {p : ℝ × ℝ | x < p.1 ∧ y < p.2} =
        jointSurvival (afcJointMeasure S₀ f₀ f₁ β β') x y := by
      rw [jointSurvival_def]
      rfl
    rw [heq]
    exact jointSurvival_afcJointMeasure h0 h1 htf₁ hf₁_diff hf₁_cont0 hS₀_meas
      hβ_cont hβ_pos hβ_deriv hβ_meas hβ'_meas hker_nn hx.le hy.le

/-- Survival function of the first marginal of `afcJointMeasure`. -/
theorem survivalFun_fst_afcJointMeasure {S₀ f₀ S₁ f₁ β β' : ℝ → ℝ}
    (h0 : IsSmoothLifetimePair S₀ f₀) (h1 : IsSmoothLifetimePair S₁ f₁)
    (htf₁ : Tendsto (fun t : ℝ ↦ t * f₁ t) atTop (𝓝 0))
    (hf₁_diff : ∀ t > 0, DifferentiableAt ℝ f₁ t)
    (hf₁_cont0 : ContinuousWithinAt (fun t : ℝ ↦ t * f₁ t) (Ici 0) 0)
    (hS₀_meas : Measurable S₀)
    (hβ_cont : ContinuousWithinAt β (Ici 0) 0)
    (hβ_pos : ∀ x ≥ 0, 0 < β x)
    (hβ_deriv : ∀ x > 0, HasDerivAt β (β' x) x)
    (hβ_meas : Measurable β) (hβ'_meas : Measurable β')
    (hker_nn : ∀ x > 0, ∀ y > 0, 0 ≤ afcJointDensity S₀ f₀ f₁ β β' x y) (x : ℝ) :
    survivalFun (afcJointMeasure S₀ f₀ f₁ β β').fst x = if 0 < x then S₀ x else 1 := by
  let π := afcJointMeasure S₀ f₀ f₁ β β'
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_afcJointMeasure h0 h1 htf₁ hf₁_diff hf₁_cont0 hS₀_meas hβ_pos
      hβ_meas hβ'_meas hker_nn
  have hafc := hasAcceleratedFailureConditionals_afcJointMeasure h0 h1 htf₁ hf₁_diff hf₁_cont0
    hS₀_meas hβ_cont hβ_pos hβ_deriv hβ_meas hβ'_meas hker_nn
  rw [hasAcceleratedFailureConditionals_iff] at hafc
  rw [survivalFun_eq_measureReal_Ioi]
  have hfst : π.fst.real (Ioi x) = π.real {p : ℝ × ℝ | x < p.1} := by
    rw [Measure.fst, Measure.real, Measure.real, Measure.map_apply measurable_fst measurableSet_Ioi]
    rfl
  rw [hfst]
  by_cases hx : 0 < x
  · simp only [hx, ↓reduceIte]
    exact hafc.2.2.2.2.1 x hx
  · have hle : x ≤ 0 := not_lt.mp hx
    have hxpos : ∀ᵐ p ∂π, 0 < p.1 := by rw [ae_iff]; simpa [not_lt] using hafc.2.2.1
    have huniv : π {p : ℝ × ℝ | x < p.1} = π univ :=
      measure_congr (by filter_upwards [hxpos] with p hp; simp [hle.trans_lt hp])
    simp [hx, Measure.real, huniv]

/-- Survival function of the second marginal of `afcJointMeasure`. -/
theorem survivalFun_snd_afcJointMeasure {S₀ f₀ S₁ f₁ β β' : ℝ → ℝ}
    (h0 : IsSmoothLifetimePair S₀ f₀) (h1 : IsSmoothLifetimePair S₁ f₁)
    (htf₁ : Tendsto (fun t : ℝ ↦ t * f₁ t) atTop (𝓝 0))
    (hf₁_diff : ∀ t > 0, DifferentiableAt ℝ f₁ t)
    (hf₁_cont0 : ContinuousWithinAt (fun t : ℝ ↦ t * f₁ t) (Ici 0) 0)
    (hS₀_meas : Measurable S₀)
    (hβ_cont : ContinuousWithinAt β (Ici 0) 0)
    (hβ_pos : ∀ x ≥ 0, 0 < β x)
    (hβ_deriv : ∀ x > 0, HasDerivAt β (β' x) x)
    (hβ_meas : Measurable β) (hβ'_meas : Measurable β')
    (hker_nn : ∀ x > 0, ∀ y > 0, 0 ≤ afcJointDensity S₀ f₀ f₁ β β' x y) (y : ℝ) :
    survivalFun (afcJointMeasure S₀ f₀ f₁ β β').snd y = if 0 < y then S₁ (β 0 * y) else 1 := by
  let π := afcJointMeasure S₀ f₀ f₁ β β'
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_afcJointMeasure h0 h1 htf₁ hf₁_diff hf₁_cont0 hS₀_meas hβ_pos
      hβ_meas hβ'_meas hker_nn
  have hafc := hasAcceleratedFailureConditionals_afcJointMeasure h0 h1 htf₁ hf₁_diff hf₁_cont0
    hS₀_meas hβ_cont hβ_pos hβ_deriv hβ_meas hβ'_meas hker_nn
  have h0_raw := h0; have h1_raw := h1
  rw [isSmoothLifetimePair_iff] at h0_raw h1_raw
  rw [survivalFun_eq_measureReal_Ioi]
  have hsnd : π.snd.real (Ioi y) = π.real {p : ℝ × ℝ | y < p.2} := by
    rw [Measure.snd, Measure.real, Measure.real, Measure.map_apply measurable_snd measurableSet_Ioi]
    rfl
  rw [hsnd]
  by_cases hy : 0 < y
  · have hS0_0 : Tendsto S₀ (𝓝[>] 0) (𝓝 1) := by
      rw [← h0_raw.1]
      exact h0_raw.2.1.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hβ_0 : Tendsto β (𝓝[>] 0) (𝓝 (β 0)) :=
      hβ_cont.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hS1_c : ContinuousAt S₁ (β 0 * y) :=
      (h1_raw.2.2.2.1 (β 0 * y) (mul_pos (hβ_pos 0 (le_refl 0)) hy)).continuousAt
    simp only [hy, ↓reduceIte]
    exact hafc.marginal_snd_gt hS0_0 hβ_0 hy hS1_c
  · rw [hasAcceleratedFailureConditionals_iff] at hafc
    have hle : y ≤ 0 := not_lt.mp hy
    have hypos : ∀ᵐ p ∂π, 0 < p.2 := by rw [ae_iff]; simpa [not_lt] using hafc.2.2.2.1
    have huniv : π {p : ℝ × ℝ | y < p.2} = π univ :=
      measure_congr (by filter_upwards [hypos] with p hp; simp [hle.trans_lt hp])
    simp [hy, Measure.real, huniv]

/-- First marginal law of `afcJointMeasure`: Lebesgue measure weighted by `f₀` on `(0, ∞)`. -/
theorem fst_afcJointMeasure {S₀ f₀ S₁ f₁ β β' : ℝ → ℝ}
    (h0 : IsSmoothLifetimePair S₀ f₀) (h1 : IsSmoothLifetimePair S₁ f₁)
    (htf₁ : Tendsto (fun t : ℝ ↦ t * f₁ t) atTop (𝓝 0))
    (hf₁_diff : ∀ t > 0, DifferentiableAt ℝ f₁ t)
    (hf₁_cont0 : ContinuousWithinAt (fun t : ℝ ↦ t * f₁ t) (Ici 0) 0)
    (hS₀_meas : Measurable S₀)
    (hβ_pos : ∀ x ≥ 0, 0 < β x)
    (hβ_meas : Measurable β) (hβ'_meas : Measurable β')
    (hker_nn : ∀ x > 0, ∀ y > 0, 0 ≤ afcJointDensity S₀ f₀ f₁ β β' x y) :
    (afcJointMeasure S₀ f₀ f₁ β β').fst =
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (if 0 < x then f₀ x else 0)) := by
  have : IsProbabilityMeasure (afcJointMeasure S₀ f₀ f₁ β β') :=
    isProbabilityMeasure_afcJointMeasure h0 h1 htf₁ hf₁_diff hf₁_cont0 hS₀_meas hβ_pos
      hβ_meas hβ'_meas hker_nn
  have h0_raw := h0; have h1_raw := h1
  rw [isSmoothLifetimePair_iff] at h0_raw h1_raw
  have hpdf := hasBivariatePDF_afcJointMeasure hS₀_meas h0_raw.2.2.2.2.2 h1_raw.2.2.2.2.2
    hβ_meas hβ'_meas hker_nn
  rw [Measure.fst, hpdf.map_fst_eq_withDensity]
  congr 1; ext x
  by_cases hx : 0 < x
  · have hsupp : (∫ y, afcJointDensity S₀ f₀ f₁ β β' x y) =
        ∫ y in Ioi 0, afcJointDensity S₀ f₀ f₁ β β' x y := by
      rw [← integral_indicator measurableSet_Ioi]
      congr 1; ext y
      by_cases hy : 0 < y
      · simp [Set.indicator_of_mem, hy]
      · simp [Set.indicator_of_notMem, hy,
          afcJointDensity_of_nonpos_right _ _ _ _ _ x (not_lt.mp hy)]
    rw [hsupp,
      integral_Ioi_afcJointDensity_right h1 htf₁ hf₁_diff hf₁_cont0 hker_nn
        hx (le_refl 0) (hβ_pos x hx.le)]
    simp [hx, h1_raw.1]
  · simp [hx, afcJointDensity_of_nonpos_left _ _ _ _ _ (not_lt.mp hx)]

private lemma survivalFun_withDensity_smoothLifetimePair {S f : ℝ → ℝ}
    (h : IsSmoothLifetimePair S f) :
    IsProbabilityMeasure
        (volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (if 0 < x then f x else 0))) ∧
      ∀ t : ℝ,
        (volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (if 0 < x then f x else 0))).real (Ioi t) =
          if 0 < t then S t else 1 := by
  let ν := volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (if 0 < x then f x else 0))
  have hpos : ∀ t ≥ 0, 0 < S t := fun t ht ↦ h.pos_of_nonneg ht
  have hint : ∀ t ≥ 0, IntegrableOn f (Ioi t) := fun t ht ↦ h.integrableOn_Ioi ht
  have hval : ∀ t ≥ 0, ∫ y in Ioi t, f y = S t := fun t ht ↦ h.integral_Ioi_eq ht
  rw [isSmoothLifetimePair_iff] at h
  have hν_tail : ∀ t : ℝ, ν (Ioi t) = ENNReal.ofReal (if 0 < t then S t else 1) := by
    intro t
    rw [withDensity_apply _ measurableSet_Ioi]
    by_cases ht : 0 < t
    · have hcongr :
          (∫⁻ y in Ioi t, ENNReal.ofReal (if 0 < y then f y else 0)) =
            ∫⁻ y in Ioi t, ENNReal.ofReal (f y) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
        have hy_pos : 0 < y := ht.trans hy
        simp [hy_pos]
      have hnn : 0 ≤ᵐ[volume.restrict (Ioi t)] f :=
        (ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ (h.2.2.2.2.1 y (ht.trans hy)).le
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hint t ht.le) hnn, hval t ht.le]
      simp [ht]
    · have hle : t ≤ 0 := not_lt.mp ht
      have hsplit : (∫⁻ y in Ioi t, ENNReal.ofReal (if 0 < y then f y else 0)) =
          ∫⁻ y in Ioi 0, ENNReal.ofReal (f y) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        congr 1; ext y
        by_cases hy : 0 < y
        · simp [Set.indicator_of_mem, hy, hle.trans_lt hy]
        · simp [Set.indicator_of_notMem, hy]
      have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f :=
        (ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ (h.2.2.2.2.1 y hy).le
      rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal (hint 0 (le_refl 0)) hnn,
        hval 0 (le_refl 0), h.1]
      simp [ht]
  refine ⟨⟨?_⟩, fun t ↦ ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hsplit : (∫⁻ y : ℝ, ENNReal.ofReal (if 0 < y then f y else 0)) = ν (Ioi 0) := by
      rw [withDensity_apply _ measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      congr 1; ext y
      by_cases hy : 0 < y <;> simp [hy]
    rw [hsplit, hν_tail 0]
    simp
  · rw [Measure.real, hν_tail t]
    by_cases ht : 0 < t
    · simp [ht, ENNReal.toReal_ofReal (hpos t ht.le).le]
    · simp [ht]

/-- Second marginal law of `afcJointMeasure`: Lebesgue measure weighted by `y ↦ β 0 * f₁ (β 0 * y)`
on `(0, ∞)`. -/
theorem snd_afcJointMeasure {S₀ f₀ S₁ f₁ β β' : ℝ → ℝ}
    (h0 : IsSmoothLifetimePair S₀ f₀) (h1 : IsSmoothLifetimePair S₁ f₁)
    (htf₁ : Tendsto (fun t : ℝ ↦ t * f₁ t) atTop (𝓝 0))
    (hf₁_diff : ∀ t > 0, DifferentiableAt ℝ f₁ t)
    (hf₁_cont0 : ContinuousWithinAt (fun t : ℝ ↦ t * f₁ t) (Ici 0) 0)
    (hS₀_meas : Measurable S₀)
    (hβ_cont : ContinuousWithinAt β (Ici 0) 0)
    (hβ_pos : ∀ x ≥ 0, 0 < β x)
    (hβ_deriv : ∀ x > 0, HasDerivAt β (β' x) x)
    (hβ_meas : Measurable β) (hβ'_meas : Measurable β')
    (hker_nn : ∀ x > 0, ∀ y > 0, 0 ≤ afcJointDensity S₀ f₀ f₁ β β' x y) :
    (afcJointMeasure S₀ f₀ f₁ β β').snd =
      volume.withDensity
        (fun y : ℝ ↦ ENNReal.ofReal (if 0 < y then β 0 * f₁ (β 0 * y) else 0)) := by
  let π := afcJointMeasure S₀ f₀ f₁ β β'
  let ν := volume.withDensity
    (fun y : ℝ ↦ ENNReal.ofReal (if 0 < y then β 0 * f₁ (β 0 * y) else 0))
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_afcJointMeasure h0 h1 htf₁ hf₁_diff hf₁_cont0 hS₀_meas hβ_pos
      hβ_meas hβ'_meas hker_nn
  have hβ0 : 0 < β 0 := hβ_pos 0 (le_refl 0)
  have h1_raw := h1
  rw [isSmoothLifetimePair_iff] at h1_raw
  have h1_scaled : IsSmoothLifetimePair (fun y ↦ S₁ (β 0 * y)) (fun y ↦ β 0 * f₁ (β 0 * y)) := by
    rw [isSmoothLifetimePair_iff]
    refine ⟨by simp [h1_raw.1], ?_, ?_, ?_, ?_, ?_⟩
    · have hm : ContinuousWithinAt (fun y : ℝ ↦ β 0 * y) (Ici 0) 0 :=
        (continuous_const.mul continuous_id).continuousWithinAt
      have hmaps : MapsTo (fun y : ℝ ↦ β 0 * y) (Ici 0) (Ici 0) := fun y hy ↦
        mul_nonneg hβ0.le hy
      have hc0 : ContinuousWithinAt S₁ (Ici 0) (β 0 * 0) := by
        simpa only [mul_zero] using h1_raw.2.1
      exact ContinuousWithinAt.comp (g := S₁) (f := fun y ↦ β 0 * y) hc0 hm hmaps
    · exact h1_raw.2.2.1.comp (Filter.Tendsto.const_mul_atTop hβ0 tendsto_id)
    · intro y hy
      exact hasDerivAt_marginalSurvival_snd (h1_raw.2.2.2.1 (β 0 * y) (mul_pos hβ0 hy))
    · intro y hy
      exact mul_pos hβ0 (h1_raw.2.2.2.2.1 (β 0 * y) (mul_pos hβ0 hy))
    · exact measurable_const.mul (h1_raw.2.2.2.2.2.comp (measurable_const.mul measurable_id))
  obtain ⟨hν_prob, hν_tail⟩ := survivalFun_withDensity_smoothLifetimePair h1_scaled
  rw [← survivalFun_eq_iff π.snd ν]
  intro t
  rw [survivalFun_snd_afcJointMeasure h0 h1 htf₁ hf₁_diff hf₁_cont0 hS₀_meas
    hβ_cont hβ_pos hβ_deriv hβ_meas hβ'_meas hker_nn t,
    survivalFun_eq_measureReal_Ioi ν t, hν_tail t]

/-- Positive-quadrant survival Hoeffding covariance integral for `L¹` AFC pairs whose joint tail
probabilities satisfy `P {x < X ∧ y < Y} ≤ P {x < X} * P {y < Y}` on `(0, ∞)²`. -/
theorem covariance_eq_iteratedIntegral_afc_of_survival_le {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {S₀ S₁ β : ℝ → ℝ}
    (h : HasAcceleratedFailureConditionals X Y P S₀ S₁ β)
    (hX : Integrable X P) (hY : Integrable Y P)
    (hle : ∀ x > 0, ∀ y > 0, P {ω | x < X ω ∧ y < Y ω} ≤ P {ω | x < X ω} * P {ω | y < Y ω})
    (hS₀_zero : Tendsto S₀ (𝓝[>] 0) (𝓝 1)) (hβ_zero : Tendsto β (𝓝[>] 0) (𝓝 (β 0)))
    (hβ0_pos : 0 < β 0) (hS₁_cont : ContinuousOn S₁ (Ioi 0)) :
    cov[X, Y; P] = ∫ x in Ioi 0, ∫ y in Ioi 0, S₀ x * (S₁ (β x * y) - S₁ (β 0 * y)) := by
  have hraw := h; rw [hasAcceleratedFailureConditionals_iff] at hraw
  have hxpos : ∀ᵐ ω ∂P, 0 < X ω := by rw [ae_iff]; simpa [not_lt] using hraw.2.2.1
  have hypos : ∀ᵐ ω ∂P, 0 < Y ω := by rw [ae_iff]; simpa [not_lt] using hraw.2.2.2.1
  have hxnn : 0 ≤ᵐ[P] X := hxpos.mono fun _ hω ↦ hω.le
  have hynn : 0 ≤ᵐ[P] Y := hypos.mono fun _ hω ↦ hω.le
  let E : Ω × (ℝ × ℝ) → ℝ≥0∞ := fun q ↦ if q.2.1 < X q.1 ∧ q.2.2 < Y q.1 then 1 else 0
  have hEm : Measurable E := Measurable.ite ((measurableSet_lt (measurable_fst.comp measurable_snd)
    (hraw.1.comp measurable_fst)).inter (measurableSet_lt (measurable_snd.comp measurable_snd)
      (hraw.2.1.comp measurable_fst))) measurable_const measurable_const
  have hE_ind (p : ℝ × ℝ) :
      (fun ω ↦ E (ω, p)) = ({ω | p.1 < X ω} ∩ {ω | p.2 < Y ω}).indicator 1 := by
    ext ω; by_cases h1 : p.1 < X ω <;> by_cases h2 : p.2 < Y ω <;> simp [E, h1, h2]
  have hlin_xy : ∫⁻ ω, ENNReal.ofReal (X ω * Y ω) ∂P =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), P {ω | p.1 < X ω ∧ p.2 < Y ω} := by
    have hswap := lintegral_lintegral_swap (f := fun ω p ↦ E (ω, p))
      (μ := P) (ν := volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) hEm.aemeasurable
    have hlhs : ∫⁻ ω, ENNReal.ofReal (X ω * Y ω) ∂P =
        ∫⁻ ω, (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), E (ω, p)) ∂P := by
      refine lintegral_congr_ae ?_; filter_upwards [hxnn, hynn] with ω hx hy
      have hE_eq : (fun p : ℝ × ℝ ↦ E (ω, p)) = fun p ↦
          (if p.1 < X ω then (1 : ℝ≥0∞) else 0) * (if p.2 < Y ω then 1 else 0) := by
        ext ⟨x, y⟩; by_cases h1 : x < X ω <;> by_cases h2 : y < Y ω <;> simp [E, h1, h2]
      have hvol (a : ℝ) :
          (∫⁻ x in Ioi (0 : ℝ), if x < a then (1 : ℝ≥0∞) else 0) = ENNReal.ofReal a := by
        have : (fun x : ℝ ↦ if x < a then (1 : ℝ≥0∞) else 0) = (Iio a).indicator 1 := by
          ext x; simp [Set.indicator]
        rw [this, lintegral_indicator_one measurableSet_Iio,
          Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ENNReal.ofReal_mul hx]
      simp_rw [hE_eq]
      rw [lintegral_prod_mul (f := fun x : ℝ ↦ if x < X ω then (1 : ℝ≥0∞) else 0)
        (g := fun y : ℝ ↦ if y < Y ω then (1 : ℝ≥0∞) else 0)
        (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
          measurable_const).aemeasurable
        (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
          measurable_const).aemeasurable, hvol (X ω), hvol (Y ω)]
    rw [hlhs, hswap]
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun p _ ↦ ?_
    rw [hE_ind p, lintegral_indicator_one ((measurableSet_lt measurable_const hraw.1).inter
      (measurableSet_lt measurable_const hraw.2.1))]; rfl
  have hm_tail {Z : Ω → ℝ} : Measurable (fun t : ℝ ↦ P {ω | t < Z ω}) :=
    Antitone.measurable fun _ _ h ↦ measure_mono fun _ hz ↦ h.trans_lt hz
  have hlin_lt {Z : Ω → ℝ} (hZm : Measurable Z) (hZnn : 0 ≤ᵐ[P] Z) (hZ : Integrable Z P) :
      (∫⁻ t in Ioi (0 : ℝ), P {ω | t < Z ω}) < ⊤ := by
    rw [← lintegral_eq_lintegral_meas_lt P hZnn hZm.aemeasurable]
    exact lt_of_le_of_lt (lintegral_mono fun ω ↦ by
      simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (le_abs_self (Z ω))) hZ.2
  have hprod_lt : (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), P {ω | p.1 < X ω ∧ p.2 < Y ω}) < ⊤ := by
    refine lt_of_le_of_lt (setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioi)
      fun p hp ↦ hle p.1 hp.1 p.2 hp.2) ?_
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_mul hm_tail.aemeasurable hm_tail.aemeasurable]
    exact ENNReal.mul_lt_top (hlin_lt hraw.1 hxnn hX) (hlin_lt hraw.2.1 hynn hY)
  have hXY_int : Integrable (fun ω ↦ X ω * Y ω) P := by
    refine ⟨(hraw.1.mul hraw.2.1).aestronglyMeasurable, ?_⟩
    dsimp [HasFiniteIntegral]
    have heq : (∫⁻ ω, ‖X ω * Y ω‖ₑ ∂P) = ∫⁻ ω, ENNReal.ofReal (X ω * Y ω) ∂P :=
      lintegral_congr_ae (hxnn.mp (hynn.mono fun ω hy hx ↦ by
        dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hx hy)]))
    rw [heq, hlin_xy]; exact hprod_lt
  have hcov_sub : cov[X, Y; P] = ∫ ω, X ω * Y ω ∂P - (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) := by
    rw [covariance]
    have h1 : (fun ω ↦ (X ω - ∫ x, X x ∂P) * (Y ω - ∫ y, Y y ∂P)) =
        (fun ω ↦ (X ω * Y ω - X ω * ∫ y, Y y ∂P) -
          ((∫ x, X x ∂P) * Y ω - (∫ x, X x ∂P) * ∫ y, Y y ∂P)) := by ext ω; ring
    have ha := integral_sub (f := fun ω ↦ X ω * Y ω - X ω * ∫ y, Y y ∂P)
      (g := fun ω ↦ (∫ x, X x ∂P) * Y ω - (∫ x, X x ∂P) * ∫ y, Y y ∂P)
      (hXY_int.sub (hX.mul_const (∫ y, Y y ∂P)))
      ((hY.const_mul (∫ x, X x ∂P)).sub (integrable_const ((∫ x, X x ∂P) * ∫ y, Y y ∂P)))
    have hb := integral_sub (f := fun ω ↦ X ω * Y ω) (g := fun ω ↦ X ω * ∫ y, Y y ∂P)
      hXY_int (hX.mul_const (∫ y, Y y ∂P))
    have hc := integral_sub (f := fun ω ↦ (∫ x, X x ∂P) * Y ω)
      (g := fun _ ↦ (∫ x, X x ∂P) * ∫ y, Y y ∂P)
      (hY.const_mul (∫ x, X x ∂P)) (integrable_const ((∫ x, X x ∂P) * ∫ y, Y y ∂P))
    rw [h1, ha, hb, hc, integral_mul_const, integral_const_mul, integral_const,
      probReal_univ, one_smul]; ring
  have hg₁_m : Measurable (fun p : ℝ × ℝ ↦ P.real {ω | p.1 < X ω ∧ p.2 < Y ω}) := by
    refine Measurable.ennreal_toReal ?_
    have heq : (fun p : ℝ × ℝ ↦ P {ω | p.1 < X ω ∧ p.2 < Y ω}) = fun p ↦ ∫⁻ ω, E (ω, p) ∂P := by
      ext p; rw [hE_ind p, lintegral_indicator_one ((measurableSet_lt measurable_const hraw.1).inter
        (measurableSet_lt measurable_const hraw.2.1))]; rfl
    rw [heq]; exact (hEm.comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'
  have hg₁ : IntegrableOn (fun p : ℝ × ℝ ↦ P.real {ω | p.1 < X ω ∧ p.2 < Y ω})
      (Ioi 0 ×ˢ Ioi 0) := by
    refine ⟨hg₁_m.aestronglyMeasurable, ?_⟩
    dsimp [HasFiniteIntegral]
    simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg measureReal_nonneg, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top P _)] using hprod_lt
  have hu_int {Z : Ω → ℝ} (hZm : Measurable Z) (hZnn : 0 ≤ᵐ[P] Z) (hZ : Integrable Z P) :
      IntegrableOn (fun t : ℝ ↦ P.real {ω | t < Z ω}) (Ioi 0) := by
    refine ⟨hm_tail.ennreal_toReal.aestronglyMeasurable, ?_⟩
    dsimp [HasFiniteIntegral]
    simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg measureReal_nonneg, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top P _)] using hlin_lt hZm hZnn hZ
  have hg₂ : IntegrableOn (fun p : ℝ × ℝ ↦ P.real {ω | p.1 < X ω} * P.real {ω | p.2 < Y ω})
      (Ioi 0 ×ˢ Ioi 0) := by
    dsimp [IntegrableOn]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (hu_int hraw.1 hxnn hX).mul_prod (hu_int hraw.2.1 hynn hY)
  have hint₁ : (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), P.real {ω | p.1 < X ω ∧ p.2 < Y ω}) =
      ∫ ω, X ω * Y ω ∂P := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      hg₁.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
      (hxnn.mp (hynn.mono fun ω hy hx ↦ mul_nonneg hx hy))
      (hraw.1.mul hraw.2.1).aestronglyMeasurable]
    simp_rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _), ← hlin_xy]
  have hint₂ : (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      P.real {ω | p.1 < X ω} * P.real {ω | p.2 < Y ω}) = (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) := by
    rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun x ↦ P.real {ω | x < X ω})
      (fun y ↦ P.real {ω | y < Y ω}) (Ioi 0) (Ioi 0),
      hX.integral_eq_integral_meas_lt hxnn, hY.integral_eq_integral_meas_lt hynn]
  rw [hcov_sub, ← hint₁, ← hint₂, ← integral_sub hg₁ hg₂]
  have hsub_int : IntegrableOn (fun p : ℝ × ℝ ↦
      P.real {ω | p.1 < X ω ∧ p.2 < Y ω} - P.real {ω | p.1 < X ω} * P.real {ω | p.2 < Y ω})
      (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hg₁.sub hg₂
  rw [Measure.volume_eq_prod, setIntegral_prod _ hsub_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hy_eq : P.real {ω | y < Y ω} = S₁ (β 0 * y) := h.marginal_snd_gt hS₀_zero hβ_zero hy
    (hS₁_cont.continuousAt (Ioi_mem_nhds (mul_pos hβ0_pos hy)))
  rw [hraw.2.2.2.2.2 x hx y hy, hraw.2.2.2.2.1 x hx, hy_eq]; ring

end Papers.arxiv_2511_15769
