module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Martinez-Finkelshtein, Evgenii A.
   Rakhmanov, "Weighted equilibrium and the flow of derivatives of polynomials",
   arXiv:2501.09199, https://arxiv.org/abs/2501.09199. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.LogarithmicCapacity.ExteriorGreenPotential
public import PaperLib.Analysis.Complex.LogarithmicPotential.NodalAsymptotics
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2501_09199.Defs
public import TauCeti.Analysis.Complex.Poisson.Integral

import PaperLib.Analysis.Complex.LogarithmicPotential.SpecialMeasures
import PaperLib.Analysis.Complex.LogarithmicPotential.Subharmonic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Arcsine Equilibrium Potential and Exterior Interval Dirichlet Problem

This module establishes the foundational properties of the limiting measure `muTMeasure t`
(`\eqref{eqArcsine}`) and the exterior Dirichlet problem on nondegenerate intervals `[a, b]` used
to identify `muTMeasure t` as the weighted equilibrium measure for `phiField t` (`\eqref{phi}`,
`\eqref{valueM}`, `lemma:identifyequil`, `identityM`) in Martínez-Finkelshtein and Rakhmanov
(2025), *"Weighted equilibrium and the flow of derivatives of polynomials"*, `arXiv:2501.09199`.

## Main declarations

* `muTMeasure_real_univ`, `isMassSupported_muTMeasure`, `support_muTMeasure`,
  `continuous_logPotential_muTMeasure`, `extLogPotential_muTMeasure`: mass `1 - t`, support
  `[-√(1 - t²), √(1 - t²)]`, global potential continuity, and extended-potential agreement.
* `logPotential_muTMeasure_of_notMem_Icc`, `logPotential_muTMeasure_add_phiField_eq`,
  `valueMExpr_lt_logPotential_muTMeasure_add_phiField`,
  `valueMExpr_le_logPotential_muTMeasure_add_phiField`: closed-form potential of `muTMeasure t`,
  equilibrium constancy on `[-√(1 - t²), √(1 - t²)]`, and strict inequality off the support.
* `intervalInvJoukowsky`, `intervalDirichletSol`, `intervalDirichletSol_infty`,
  `harmonicOnNhd_intervalDirichletSol`, `tendsto_intervalDirichletSol_cobounded`,
  `tendsto_intervalDirichletSol_nhdsWithin`, `bounded_intervalDirichletSol`: exterior Dirichlet
  problem on any nondegenerate compact interval `[a, b] ⊂ ℝ`.

## Source correspondence

Supports Section 2 (`\eqref{eqArcsine}`, `\eqref{phi}`, `\eqref{valueM}`,
`Lemma \ref{lemma:identifyequil}`, and `Lemma \ref{identityM}`) of
`main.tex`.

## Formalization Notes

None.
-/

public section

open Bornology Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TauCeti
  Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2501_09199

/-! ### Part 1: Mass, support, continuity, and extended potential of `muTMeasure` -/

private lemma muTMeasure_isFinite {t : ℝ} (ht0 : 0 ≤ t) : IsFiniteMeasure (muTMeasure t) := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · rw [muTMeasure_zero]; infer_instance
  · obtain ⟨c, hc⟩ := muTMeasure_le_smul_uniformMeasure htpos
    exact isFiniteMeasure_of_le_smul_uniformMeasure hc

private lemma poissonKernel_doubleAngle_eq {t θ : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    poissonKernel 0 (((1 - t) / (1 + t) : ℝ) : ℂ) (circleMap 0 1 (2 * θ)) =
      t / (1 - (Real.sqrt (1 - t ^ 2)) ^ 2 * Real.cos θ ^ 2) := by
  set r : ℝ := (1 - t) / (1 + t)
  set s : ℝ := Real.sqrt (1 - t ^ 2)
  have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  have hden_pos : 0 < 1 - s ^ 2 * Real.cos θ ^ 2 := by
    have hcos : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
    nlinarith [sq_nonneg s, sq_nonneg (Real.cos θ)]
  have h1t : (1 + t : ℝ) ≠ 0 := by linarith
  have hnorm_sub :
      ‖circleMap 0 1 (2 * θ) - ((r : ℝ) : ℂ)‖ ^ 2 =
        4 * (1 - s ^ 2 * Real.cos θ ^ 2) / (1 + t) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hcm : circleMap 0 1 (2 * θ) =
        ((Real.cos (2 * θ) : ℝ) : ℂ) + ((Real.sin (2 * θ) : ℝ) : ℂ) * Complex.I := by
      simp [circleMap, Complex.exp_mul_I]
    rw [hcm]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.sub_im,
      Complex.add_im, Complex.mul_im, mul_one, zero_add]
    have hcs2 : Real.sin (2 * θ) ^ 2 + Real.cos (2 * θ) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (2 * θ)
    have hc2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    dsimp only [r]
    field_simp [h1t]
    linear_combination
      (1 + t) ^ 2 * hcs2 - 2 * (1 - t) * (1 + t) * hc2 + 4 * Real.cos θ ^ 2 * hs_sq
  rw [poissonKernel_def, sub_zero, sub_zero, norm_circleMap_zero, abs_one, one_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) (by linarith)),
    hnorm_sub]
  dsimp only [r]
  field_simp [h1t, hden_pos.ne']
  ring

private lemma one_sub_mul_poissonKernel_doubleAngle {t θ : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    1 - t * poissonKernel 0 (((1 - t) / (1 + t) : ℝ) : ℂ) (circleMap 0 1 (2 * θ)) =
      (Real.sqrt (1 - t ^ 2) ^ 2 * Real.sin θ ^ 2) /
        (1 - Real.sqrt (1 - t ^ 2) ^ 2 * Real.cos θ ^ 2) := by
  rw [poissonKernel_doubleAngle_eq ht0 ht1]
  set s : ℝ := Real.sqrt (1 - t ^ 2)
  have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  have hden_pos : 0 < 1 - s ^ 2 * Real.cos θ ^ 2 := by
    nlinarith [sq_nonneg s, sq_nonneg (Real.cos θ), Real.cos_sq_le_one θ]
  have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  field_simp [hden_pos.ne']
  rw [hsc]
  linear_combination -hs_sq

private lemma integral_muTMeasure_eq_integral_cos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f : ℝ → ℝ} :
    ∫ x, f x ∂muTMeasure t =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        f (Real.sqrt (1 - t ^ 2) * Real.cos θ) *
          (1 - t * poissonKernel 0 (((1 - t) / (1 + t) : ℝ) : ℂ) (circleMap 0 1 (2 * θ))) := by
  set s : ℝ := Real.sqrt (1 - t ^ 2)
  have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  have hs_lt : s < 1 := Real.sqrt_lt' one_pos |>.2 (by nlinarith)
  let fInd : ℝ → ℝ := (Set.Icc (-s) s).indicator f
  have hf_ae : f =ᵐ[muTMeasure t] fInd := by
    filter_upwards [mem_ae_iff.2 (muTMeasure_compl_Icc_sqrt_eq_zero t)] with x hx
    exact (Set.indicator_of_mem hx f).symm
  rw [integral_congr_ae hf_ae, muTMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (Measurable.ennreal_ofReal (measurable_muTDensity t))
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (muTDensity_nonneg t _)]
  have hvol :
      ∫ x, muTDensity t x * fInd x ∂volume = ∫ x in (-s)..s, f x * muTDensity t x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-s) s)
        (fun x hx ↦ by simp [fInd, hx]),
      setIntegral_congr_fun measurableSet_Icc (g := fun x ↦ f x * muTDensity t x)
        (fun x hx ↦ by simp [fInd, Set.indicator_of_mem hx, mul_comm]),
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith : -s ≤ s)]
  have hsub :
      ∫ x in (-s)..s, f x * muTDensity t x =
        s * ∫ u in (-1 : ℝ)..1, f (s * u) * muTDensity t (s * u) := by
    have hcomp := intervalIntegral.mul_integral_comp_mul_left
      (a := (-1 : ℝ)) (b := 1) (f := fun x ↦ f x * muTDensity t x) s
    rw [show s * (-1 : ℝ) = -s by ring, show s * (1 : ℝ) = s by ring] at hcomp
    exact hcomp.symm
  let h : ℝ → ℝ := fun u ↦ f (s * u) * ((s ^ 2 - (s * u) ^ 2) / (1 - (s * u) ^ 2))
  have hcongr_u :
      s * ∫ u in (-1 : ℝ)..1, f (s * u) * muTDensity t (s * u) =
        ∫ u in (-1 : ℝ)..1, h u * equilibriumArcsineDensity u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with u hu1 huIoc
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at huIoc
    have huIoo : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨huIoc.1, lt_of_le_of_ne huIoc.2 hu1⟩
    have hsuIoo : s * u ∈ Set.Ioo (-1 : ℝ) 1 := by
      constructor <;> nlinarith [huIoo.1, huIoo.2, hs_pos, hs_lt]
    have h1u : 0 < 1 - u ^ 2 := by nlinarith [huIoo.1, huIoo.2]
    have hsqrt_su : Real.sqrt (1 - t ^ 2 - (s * u) ^ 2) = s * Real.sqrt (1 - u ^ 2) := by
      rw [show 1 - t ^ 2 - (s * u) ^ 2 = s ^ 2 * (1 - u ^ 2) by linear_combination -hs_sq,
        Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le]
    have h1su : (1 - (s * u) ^ 2) ≠ 0 := by nlinarith [hsuIoo.1, hsuIoo.2]
    simp only [h, muTDensity_def, hsuIoo, ↓reduceIte, equilibriumArcsineDensity_def, hsqrt_su]
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.2 h1u).ne', h1su]
    rw [Real.sq_sqrt h1u.le]
  rw [hvol, hsub, hcongr_u, ← integral_equilibriumArcsineMeasure_eq_intervalIntegral h,
    integral_equilibriumArcsineMeasure_eq_integral_cos h]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  dsimp only [h]
  rw [one_sub_mul_poissonKernel_doubleAngle ht0 ht1, show Real.sqrt (1 - t ^ 2) = s by rfl]
  simp only [mul_pow]
  rw [show s ^ 2 - s ^ 2 * Real.cos θ ^ 2 = s ^ 2 * Real.sin θ ^ 2 by
    rw [Real.sin_sq θ]; ring]

private lemma circleAverage_poissonKernel_doubleAngle {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        poissonKernel 0 (((1 - t) / (1 + t) : ℝ) : ℂ) (circleMap 0 1 (2 * θ)) =
      1 := by
  set r : ℝ := (1 - t) / (1 + t)
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (by linarith) (by linarith))]
    exact (div_lt_one (by linarith)).2 (by linarith)
  have hc := TauCeti.circleAverage_poissonKernel (c := (0 : ℂ)) (R := (1 : ℝ)) (w := (r : ℂ))
    (by simpa using hr_ball)
  rw [Real.circleAverage_def, smul_eq_mul] at hc
  have hcomp := intervalIntegral.mul_integral_comp_mul_left
    (a := (0 : ℝ)) (b := Real.pi) (f := fun φ ↦ poissonKernel 0 (r : ℂ) (circleMap 0 1 φ))
    (2 : ℝ)
  rw [mul_zero] at hcomp
  have h2 : (2 * Real.pi)⁻¹ * (2 * ∫ θ in (0 : ℝ)..Real.pi,
      poissonKernel 0 (r : ℂ) (circleMap 0 1 (2 * θ))) = 1 := by
    rw [hcomp, hc]
  calc Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        poissonKernel 0 (r : ℂ) (circleMap 0 1 (2 * θ))
      = (2 * Real.pi)⁻¹ * (2 * ∫ θ in (0 : ℝ)..Real.pi,
          poissonKernel 0 (r : ℂ) (circleMap 0 1 (2 * θ))) := by ring
    _ = 1 := h2

/-- For `t ∈ [0, 1)`, `muTMeasure t` has total real mass `1 - t`. -/
theorem muTMeasure_real_univ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (muTMeasure t).real Set.univ = 1 - t := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · rw [muTMeasure_zero, sub_zero, measureReal_def, measure_univ, ENNReal.toReal_one]
  have : IsFiniteMeasure (muTMeasure t) := muTMeasure_isFinite ht0
  have hint :
      (muTMeasure t).real Set.univ = ∫ _x : ℝ, (1 : ℝ) ∂muTMeasure t := by
    simp [measureReal_def]
  rw [hint, integral_muTMeasure_eq_integral_cos htpos ht1]
  simp_rw [one_mul]
  have hcont : Continuous fun θ : ℝ ↦
      poissonKernel 0 (((1 - t) / (1 + t) : ℝ) : ℂ) (circleMap 0 1 (2 * θ)) := by
    have hball : (((1 - t) / (1 + t) : ℝ) : ℂ) ∉ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos (by linarith) (by linarith))]
      exact ne_of_lt ((div_lt_one (by linarith)).2 (by linarith))
    exact (TauCeti.continuousOn_poissonKernel hball).comp_continuous
      (continuous_circleMap 0 1 |>.comp (continuous_const.mul continuous_id))
      (fun θ ↦ circleMap_mem_sphere 0 zero_le_one (2 * θ))
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hcont.const_mul t |>.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    intervalIntegral.integral_const_mul, mul_sub, inv_mul_cancel₀ Real.pi_pos.ne',
    ← mul_assoc, mul_comm (Real.pi⁻¹) t, mul_assoc,
    circleAverage_poissonKernel_doubleAngle htpos ht1, mul_one]

/-- For `t ∈ [0, 1)`, `muTMeasure t` belongs to the mass-`1 - t` class supported on `[-1, 1]`. -/
theorem isMassSupported_muTMeasure {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    IsMassSupported (1 - t) (muTMeasure t) deltaSet := by
  have : IsFiniteMeasure (muTMeasure t) := muTMeasure_isFinite ht0
  refine (isMassSupported_iff _ _ _).2 ⟨by linarith, inferInstance, ?_, ?_⟩
  · have hm := muTMeasure_real_univ ht0 ht1
    rw [measureReal_def] at hm
    rw [← hm, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · have hsub : Set.Icc (-Real.sqrt (1 - t ^ 2)) (Real.sqrt (1 - t ^ 2)) ⊆ deltaSet := by
      intro x hx
      rw [mem_deltaSet_iff]
      have hsq : Real.sqrt (1 - t ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg t])
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact measure_mono_null (Set.compl_subset_compl.2 hsub) (muTMeasure_compl_Icc_sqrt_eq_zero t)

/-- For `t ∈ [0, 1)`, the topological support of `muTMeasure t` is `[-√(1 - t²), √(1 - t²)]`. -/
theorem support_muTMeasure {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (muTMeasure t).support = Set.Icc (-Real.sqrt (1 - t ^ 2)) (Real.sqrt (1 - t ^ 2)) := by
  set s : ℝ := Real.sqrt (1 - t ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg t])
  refine subset_antisymm
    (Measure.support_subset_of_isClosed isClosed_Icc
      (mem_ae_iff.2 (muTMeasure_compl_Icc_sqrt_eq_zero t))) ?_
  rw [← closure_Ioo (neg_lt_self hs).ne]
  refine closure_minimal (fun x hx ↦ ?_) Measure.isClosed_support
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨V, hVU, hVopen, hxV⟩ := _root_.mem_nhds_iff.1 hU
  let W : Set ℝ := V ∩ Set.Ioo (-s) s
  have hWopen : IsOpen W := hVopen.inter isOpen_Ioo
  have hWvol : 0 < volume W := hWopen.measure_pos volume ⟨x, hxV, hx⟩
  refine lt_of_lt_of_le ?_ (measure_mono (show W ⊆ U from Set.inter_subset_left.trans hVU))
  rw [muTMeasure_def, withDensity_apply _ hWopen.measurableSet, pos_iff_ne_zero]
  intro hzero
  have hae := (setLIntegral_eq_zero_iff hWopen.measurableSet
    (ENNReal.continuous_ofReal.measurable.comp (measurable_muTDensity t))).1 hzero
  have hzeroW : volume W = 0 := by
    refine measure_mono_null (fun y hyW ↦ ?_) (ae_iff.1 hae)
    have hyIoo : y ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [hyW.2.1], by linarith [hyW.2.2]⟩
    have hy_pos : 0 < muTDensity t y := by
      rw [muTDensity_def, ite_eq_left hyIoo]
      have hnum : 0 < 1 - t ^ 2 - y ^ 2 := by
        have : y ^ 2 < s ^ 2 := sq_lt_sq.2 (by rw [abs_of_pos hs]; exact abs_lt.2 hyW.2)
        nlinarith [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - t ^ 2)]
      exact mul_pos (inv_pos.2 Real.pi_pos)
        (div_pos (Real.sqrt_pos.2 hnum) (by nlinarith [hyIoo.1, hyIoo.2]))
    intro hy0
    exact absurd (ENNReal.ofReal_eq_zero.1 (hy0 hyW)) hy_pos.not_ge
  exact hWvol.ne' hzeroW

/-- For `t ∈ [0, 1)`, the logarithmic potential of `muTMeasure t` is continuous everywhere
on `ℂ`. -/
@[fun_prop]
theorem continuous_logPotential_muTMeasure {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Continuous (logPotential (muTMeasure t)) := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · rw [muTMeasure_zero]; exact continuous_logPotential_equilibriumArcsineMeasure
  · obtain ⟨c, hc⟩ := muTMeasure_le_smul_uniformMeasure htpos
    exact continuous_logPotential_of_le_smul_uniformMeasure hc

/-- For `t ∈ [0, 1)`, the extended logarithmic potential of `muTMeasure t` agrees everywhere on
`ℂ` with its finite Bochner potential. -/
theorem extLogPotential_muTMeasure {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (z : ℂ) :
    extLogPotential (muTMeasure t) z = (logPotential (muTMeasure t) z : EReal) := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · rw [muTMeasure_zero]; exact extLogPotential_equilibriumArcsineMeasure_eq z
  · obtain ⟨c, hc⟩ := muTMeasure_le_smul_uniformMeasure htpos
    exact extLogPotential_eq_coe_logPotential_of_le_smul_uniformMeasure hc z

/-! ### Part 2: Closed-form potential of `muTMeasure` and equilibrium inequality -/

private lemma inv_re_eq_of_add_inv_eq {w z : ℂ} (hw : 1 < ‖w‖) (hJ : (w + w⁻¹) / 2 = z) :
    (w⁻¹).re = 2 * z.re / (1 + ‖w‖ ^ 2) := by
  have hw_ne : w ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hw)
  have hmc : w * starRingEnd ℂ w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hstar : starRingEnd ℂ w = ((‖w‖ ^ 2 : ℝ) : ℂ) * w⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ hw_ne).2 (by rw [mul_comm, hmc])
  have hconj : w = ((‖w‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ w⁻¹ := by
    have h := congrArg (starRingEnd ℂ) hstar
    simpa [Complex.conj_ofReal] using h
  have hre_w : w.re = ‖w‖ ^ 2 * (w⁻¹).re := by
    nth_rw 1 [hconj]
    rw [Complex.re_ofReal_mul, Complex.conj_re]
  have hre_sum : (w⁻¹).re * (1 + ‖w‖ ^ 2) = 2 * z.re := by
    have h2 : w + w⁻¹ = 2 * z := by linear_combination 2 * hJ
    have hre := congrArg Complex.re h2
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero] at hre
    linarith
  exact eq_div_of_mul_eq (by positivity) hre_sum

private lemma tendsto_norm_invJoukowsky_eq_one {α : Type*} {l : Filter α} {f : α → ℂ} {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hf_lim : Tendsto f l (𝓝 (u : ℂ)))
    (hf_out : ∀ᶠ a in l, f a ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    Tendsto (fun a ↦ ‖Complex.invJoukowsky (f a)‖) l (𝓝 1) := by
  have hev :
      (fun a ↦ ‖Complex.invJoukowsky (f a)‖) =ᶠ[l] fun a ↦ Complex.joukowskyOuterRadius (f a) :=
    hf_out.mono fun a ha ↦
      (Complex.joukowskyOuterRadius_eq_norm_of_one_le
        (Complex.one_lt_norm_invJoukowsky ha).le
        (by rw [Complex.joukowsky_def]; exact Complex.invJoukowsky_add_inv_div_two ha)).symm
  have hR : Complex.joukowskyOuterRadius (u : ℂ) = 1 := by
    have hsum : (‖(u : ℂ) + 1‖ + ‖(u : ℂ) - 1‖) / 2 = 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hu.1]), abs_of_nonpos (by linarith [hu.2])]
      ring
    rw [Complex.joukowskyOuterRadius_def, hsum]
    norm_num
  have hc : Tendsto (fun a ↦ Complex.joukowskyOuterRadius (f a)) l (𝓝 1) :=
    hR ▸ (Complex.continuous_joukowskyOuterRadius.tendsto (u : ℂ)).comp hf_lim
  exact hc.congr' hev.symm

private lemma poissonKernel_log_norm_one_sub_sq_avg {a : ℂ} (ha : ‖a‖ < 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        (Real.log ‖1 - a * Complex.exp ((θ : ℂ) * Complex.I)‖ +
            Real.log ‖1 - a * Complex.exp (-((θ : ℂ) * Complex.I))‖) *
          poissonKernel 0 (r : ℂ) (circleMap 0 1 (2 * θ)) =
      Real.log ‖1 - (r : ℂ) * a ^ 2‖ := by
  let K : ℝ → ℝ := fun θ ↦ poissonKernel 0 (r : ℂ) (circleMap 0 1 (2 * θ))
  let F : ℝ → ℝ := fun θ ↦ Real.log ‖1 - a * Complex.exp ((θ : ℂ) * Complex.I)‖ * K θ
  let Fneg : ℝ → ℝ := fun θ ↦ Real.log ‖1 - a * Complex.exp (-((θ : ℂ) * Complex.I))‖ * K θ
  let Fshift : ℝ → ℝ := fun θ ↦ F (θ + Real.pi)
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  have hr_not_sph : (r : ℂ) ∉ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1.ne
  have hK_cont : Continuous K :=
    (TauCeti.continuousOn_poissonKernel hr_not_sph).comp_continuous
      (continuous_circleMap 0 1 |>.comp (continuous_const.mul continuous_id))
      (fun θ ↦ circleMap_mem_sphere 0 zero_le_one (2 * θ))
  have hne_exp (θ : ℝ) : 1 - a * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have h1 : ‖a * Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
      rw [(sub_eq_zero.1 h0).symm, norm_one]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at h1
    linarith
  have hF_cont : Continuous F :=
    (Continuous.log (by fun_prop) fun θ ↦ norm_ne_zero_iff.2 (hne_exp θ)).mul hK_cont
  have hFneg_cont : Continuous Fneg :=
    (Continuous.log (by fun_prop) fun θ ↦ norm_ne_zero_iff.2 (by
      simpa [neg_mul] using hne_exp (-θ))).mul hK_cont
  have hFshift_cont : Continuous Fshift := hF_cont.comp (continuous_id.add continuous_const)
  have hK_neg (θ : ℝ) : K (-θ) = K θ := by
    dsimp only [K]
    simp only [poissonKernel_def, sub_zero, norm_circleMap_zero, abs_one, one_pow]
    have hconj : circleMap 0 1 (2 * (-θ)) = starRingEnd ℂ (circleMap 0 1 (2 * θ)) := by
      simp only [circleMap, zero_add, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, Complex.ofReal_one, one_mul]
      exact congrArg Complex.exp (by push_cast; ring)
    have hnorm : ‖circleMap 0 1 (2 * (-θ)) - (r : ℂ)‖ = ‖circleMap 0 1 (2 * θ) - (r : ℂ)‖ := by
      rw [hconj]
      nth_rw 1 [← Complex.conj_ofReal r]
      rw [← map_sub, Complex.norm_conj]
    rw [hnorm]
  have hK_per : Function.Periodic K Real.pi := fun θ ↦ by
    dsimp only [K]
    rw [show 2 * (θ + Real.pi) = 2 * θ + 2 * Real.pi by ring, periodic_circleMap]
  have hF_per : Function.Periodic F (2 * Real.pi) := fun θ ↦ by
    dsimp only [F]
    rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I + (2 * Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
      show θ + 2 * Real.pi = (θ + Real.pi) + Real.pi by ring, hK_per, hK_per]
  have hneg_int : ∫ θ in (0 : ℝ)..Real.pi, Fneg θ = ∫ θ in Real.pi..(2 * Real.pi), F θ := by
    have h1 := intervalIntegral.integral_comp_neg F (a := (0 : ℝ)) (b := Real.pi)
    rw [neg_zero] at h1
    have h1' : ∫ θ in (0 : ℝ)..Real.pi, Fneg θ = ∫ θ in (-Real.pi)..0, F θ := by
      rw [← h1]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp only [Fneg, F]
      rw [hK_neg, Complex.ofReal_neg, neg_mul]
    have h2 := intervalIntegral.integral_comp_add_right F (2 * Real.pi)
      (a := (-Real.pi : ℝ)) (b := 0)
    rw [show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring, zero_add] at h2
    rw [h1', ← h2]
    exact intervalIntegral.integral_congr fun θ _ ↦ (hF_per θ).symm
  have hsplit_2pi :
      ∫ θ in (0 : ℝ)..Real.pi,
          (Real.log ‖1 - a * Complex.exp ((θ : ℂ) * Complex.I)‖ +
              Real.log ‖1 - a * Complex.exp (-((θ : ℂ) * Complex.I))‖) * K θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ := by
    have hadd_fn :
        (fun θ : ℝ ↦ (Real.log ‖1 - a * Complex.exp ((θ : ℂ) * Complex.I)‖ +
            Real.log ‖1 - a * Complex.exp (-((θ : ℂ) * Complex.I))‖) * K θ) =
          fun θ : ℝ ↦ F θ + Fneg θ := funext fun _ ↦ add_mul _ _ _
    rw [hadd_fn, intervalIntegral.integral_add (hF_cont.intervalIntegrable _ _)
        (hFneg_cont.intervalIntegrable _ _), hneg_int,
      intervalIntegral.integral_add_adjacent_intervals (hF_cont.intervalIntegrable _ _)
        (hF_cont.intervalIntegrable _ _)]
  have hshift_pi :
      ∫ θ in Real.pi..(2 * Real.pi), F θ = ∫ θ in (0 : ℝ)..Real.pi, Fshift θ := by
    have h2 := intervalIntegral.integral_comp_add_right F Real.pi (a := (0 : ℝ)) (b := Real.pi)
    rw [zero_add, ← two_mul] at h2
    exact h2.symm
  have hpair :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ =
        ∫ θ in (0 : ℝ)..Real.pi, Real.log ‖1 - a ^ 2 * circleMap 0 1 (2 * θ)‖ * K θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable 0 Real.pi) (hF_cont.intervalIntegrable Real.pi (2 * Real.pi)),
      hshift_pi, ← intervalIntegral.integral_add (hF_cont.intervalIntegrable 0 Real.pi)
        (hFshift_cont.intervalIntegrable 0 Real.pi)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [Fshift, F]
    rw [hK_per θ]
    have hexp_pi : Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) =
        -Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    have hprod :
        (1 - a * Complex.exp ((θ : ℂ) * Complex.I)) *
            (1 - a * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I)) =
          1 - a ^ 2 * circleMap 0 1 (2 * θ) := by
      rw [hexp_pi, show circleMap 0 1 (2 * θ) = Complex.exp ((θ : ℂ) * Complex.I) ^ 2 by
        simp [circleMap, ← Complex.exp_nat_mul]; congr 1; ring]
      ring
    rw [← add_mul, ← Real.log_mul (norm_ne_zero_iff.2 (hne_exp θ))
      (norm_ne_zero_iff.2 (hne_exp (θ + Real.pi))), ← norm_mul, hprod]
  let g : ℂ → ℝ := fun ξ ↦ Real.log ‖1 - a ^ 2 * ξ‖
  have hharm : HarmonicOnNhd g (Metric.closedBall (0 : ℂ) 1) := fun ξ hξ ↦ by
    have hξ_norm : ‖ξ‖ ≤ 1 := by simpa using hξ
    have hmul_lt : ‖a ^ 2 * ξ‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖a‖ ^ 2 * ‖ξ‖ ≤ ‖a‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hξ_norm (sq_nonneg _)
        _ < 1 * 1 := by nlinarith [norm_nonneg a]
        _ = 1 := one_mul 1
    have hne : 1 - a ^ 2 * ξ ≠ 0 := sub_ne_zero.2 fun h ↦ by
      have : ‖a ^ 2 * ξ‖ = 1 := by rw [← h, norm_one]
      linarith
    exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).harmonicAt_log_norm hne
  have hpois := hharm.circleAverage_poissonKernel_smul hr_ball
  rw [Real.circleAverage_def, smul_eq_mul] at hpois
  have hdouble := intervalIntegral.mul_integral_comp_mul_left
    (a := (0 : ℝ)) (b := Real.pi)
    (f := fun φ ↦ (poissonKernel 0 (r : ℂ) • g) (circleMap 0 1 φ)) (2 : ℝ)
  rw [mul_zero] at hdouble
  rw [hsplit_2pi, hpair]
  have hswap :
      ∫ θ in (0 : ℝ)..Real.pi, Real.log ‖1 - a ^ 2 * circleMap 0 1 (2 * θ)‖ * K θ =
        (2 : ℝ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (poissonKernel 0 (r : ℂ) • g) (circleMap 0 1 φ) := by
    rw [← hdouble]
    have heq : (∫ θ in (0 : ℝ)..Real.pi,
        Real.log ‖1 - a ^ 2 * circleMap 0 1 (2 * θ)‖ * K θ) =
        ∫ θ in (0 : ℝ)..Real.pi,
          (poissonKernel 0 (r : ℂ) • g) (circleMap 0 1 (2 * θ)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp [g, K, mul_comm]
    rw [heq]
    ring
  rw [hswap, show Real.pi⁻¹ * ((2 : ℝ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (poissonKernel 0 (r : ℂ) • g) (circleMap 0 1 φ)) =
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (poissonKernel 0 (r : ℂ) • g) (circleMap 0 1 φ) by ring, hpois]
  dsimp only [g]
  rw [mul_comm (a ^ 2)]

/-- Closed-form logarithmic potential of `muTMeasure t` outside `[-√(1 - t²), √(1 - t²)]` for
`t ∈ (0, 1)`. -/
theorem logPotential_muTMeasure_of_notMem_Icc {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-Real.sqrt (1 - t ^ 2)) (Real.sqrt (1 - t ^ 2))) :
    logPotential (muTMeasure t) z =
      valueMExpr t - (1 - t) * Real.log ‖Complex.invJoukowsky (z / (Real.sqrt (1 - t ^ 2) : ℂ))‖ +
        t * Real.log ((1 + t) / 2) +
        t * Real.log
          ‖1 - (((1 - t) / (1 + t) : ℝ) : ℂ) *
            (Complex.invJoukowsky (z / (Real.sqrt (1 - t ^ 2) : ℂ)))⁻¹ ^ 2‖ := by
  set s : ℝ := Real.sqrt (1 - t ^ 2)
  set r : ℝ := (1 - t) / (1 + t)
  set w : ℂ := Complex.invJoukowsky (z / (s : ℂ))
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
  have hr_lt : r < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hz_div : z / (s : ℂ) ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
    rintro ⟨u, hu, heq⟩
    apply hz
    refine ⟨s * u, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, ?_⟩
    have hmul := congrArg (· * (s : ℂ)) heq
    rw [div_mul_cancel₀ z (Complex.ofReal_ne_zero.2 hs_pos.ne')] at hmul
    simpa [Complex.ofReal_mul, mul_comm] using hmul
  have hw_gt : 1 < ‖w‖ := Complex.one_lt_norm_invJoukowsky hz_div
  have hw_pos : 0 < ‖w‖ := zero_lt_one.trans hw_gt
  have hw_ne : w ≠ 0 := norm_pos_iff.1 hw_pos
  have ha_lt : ‖w⁻¹‖ < 1 := by
    rw [norm_inv, ← one_div]; exact (div_lt_one hw_pos).2 hw_gt
  have hJ : (w + w⁻¹) / 2 = z / (s : ℂ) := Complex.invJoukowsky_add_inv_div_two hz_div
  rw [logPotential_def, integral_muTMeasure_eq_integral_cos ht0 ht1]
  have hne_exp (θ : ℝ) : 1 - w⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have h1 : ‖w⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
      rw [(sub_eq_zero.1 h0).symm, norm_one]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at h1
    linarith
  have hne_exp_neg (θ : ℝ) : 1 - w⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I)) ≠ 0 := by
    simpa [neg_mul] using hne_exp (-θ)
  have hfac (θ : ℝ) :
      z - ((s * Real.cos θ : ℝ) : ℂ) =
        ((s : ℂ) * w / 2) * (1 - w⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)) *
          (1 - w⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I))) := by
    have hz_eq : z = (s : ℂ) * ((w + w⁻¹) / 2) := by
      rw [hJ, mul_div_cancel₀ z (Complex.ofReal_ne_zero.2 hs_pos.ne')]
    have hcos : ((Real.cos θ : ℝ) : ℂ) =
        (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos, neg_mul]
    rw [Complex.ofReal_mul, hz_eq, hcos, Complex.exp_neg]
    field_simp [hw_ne, Complex.exp_ne_zero _]
    ring
  have hlog_fac (θ : ℝ) :
      Real.log ‖z - ((s * Real.cos θ : ℝ) : ℂ)‖ =
        Real.log (s / 2) + Real.log ‖w‖ +
          (Real.log ‖1 - w⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)‖ +
            Real.log ‖1 - w⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I))‖) := by
    have hsw_ne : (s : ℂ) * w / 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hs_pos.ne') hw_ne) two_ne_zero
    have hsw_pos : 0 < ‖(s : ℂ) * w / 2‖ := norm_pos_iff.2 hsw_ne
    have h1_pos : 0 < ‖1 - w⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)‖ :=
      norm_pos_iff.2 (hne_exp θ)
    have h2_pos : 0 < ‖1 - w⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I))‖ :=
      norm_pos_iff.2 (hne_exp_neg θ)
    rw [hfac θ, norm_mul, norm_mul,
      Real.log_mul (mul_pos hsw_pos h1_pos).ne' h2_pos.ne',
      Real.log_mul hsw_pos.ne' h1_pos.ne', norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs_pos, Complex.norm_ofNat, mul_div_right_comm,
      Real.log_mul (div_pos hs_pos two_pos).ne' hw_pos.ne']
    ring
  let K : ℝ → ℝ := fun θ ↦ poissonKernel 0 (r : ℂ) (circleMap 0 1 (2 * θ))
  have hr_not_sph : (r : ℂ) ∉ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    exact hr_lt.ne
  have hK_cont : Continuous K :=
    (TauCeti.continuousOn_poissonKernel hr_not_sph).comp_continuous
      (continuous_circleMap 0 1 |>.comp (continuous_const.mul continuous_id))
      (fun θ ↦ circleMap_mem_sphere 0 zero_le_one (2 * θ))
  have hlog_pos_cont : Continuous fun θ : ℝ ↦ Real.log ‖z - ((s * Real.cos θ : ℝ) : ℂ)‖ :=
    Continuous.log (by fun_prop) fun θ ↦
      norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦ hz ⟨s * Real.cos θ,
        ⟨by nlinarith [Real.neg_one_le_cos θ], by nlinarith [Real.cos_le_one θ]⟩, h.symm⟩)
  have hlog_neg_cont : Continuous fun θ : ℝ ↦ -Real.log ‖z - ((s * Real.cos θ : ℝ) : ℂ)‖ :=
    hlog_pos_cont.neg
  have hterm1 :
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, -Real.log ‖z - ((s * Real.cos θ : ℝ) : ℂ)‖ =
        Real.log 2 - Real.log s - Real.log ‖w‖ := by
    have hresc := logPotential_rescaledArcsineMeasure 0 hs_pos z
    rw [logPotential_def, rescaledArcsineMeasure_def,
      integral_map (by fun_prop : Measurable fun u : ℝ ↦ 0 + s * u).aemeasurable
        (by fun_prop : Measurable fun x : ℝ ↦ -Real.log ‖z - (x : ℂ)‖).aestronglyMeasurable,
      integral_equilibriumArcsineMeasure_eq_integral_cos] at hresc
    simp only [zero_add, Complex.ofReal_zero, sub_zero] at hresc
    rw [hresc, ← Complex.invJoukowsky_add_inv_div_two hz_div,
      show ((z / (s : ℂ)).invJoukowsky + (z / (s : ℂ)).invJoukowsky⁻¹) / 2 =
        Complex.joukowsky w by rw [Complex.joukowsky_def],
      logPotential_equilibriumArcsineMeasure_joukowsky hw_gt.le]
    ring
  have hterm2 :
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
          Real.log ‖z - ((s * Real.cos θ : ℝ) : ℂ)‖ * K θ =
        Real.log (s / 2) + Real.log ‖w‖ + Real.log ‖1 - (r : ℂ) * w⁻¹ ^ 2‖ := by
    have hsplit_fn : (fun θ : ℝ ↦ Real.log ‖z - ((s * Real.cos θ : ℝ) : ℂ)‖ * K θ) =
        fun θ : ℝ ↦ (Real.log (s / 2) + Real.log ‖w‖) * K θ +
          (Real.log ‖1 - w⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)‖ +
            Real.log ‖1 - w⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I))‖) * K θ := by
      ext θ; rw [hlog_fac θ, add_mul]
    have h1_int : IntervalIntegrable
        (fun θ : ℝ ↦ (Real.log (s / 2) + Real.log ‖w‖) * K θ) volume 0 Real.pi :=
      (continuous_const.mul hK_cont).intervalIntegrable _ _
    have h2_int : IntervalIntegrable
        (fun θ : ℝ ↦ (Real.log ‖1 - w⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)‖ +
          Real.log ‖1 - w⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I))‖) * K θ) volume 0 Real.pi :=
      (((Continuous.log (by fun_prop) (fun θ ↦ norm_ne_zero_iff.2 (hne_exp θ))).add
        (Continuous.log (by fun_prop) (fun θ ↦ norm_ne_zero_iff.2 (hne_exp_neg θ)))).mul
          hK_cont).intervalIntegrable _ _
    rw [hsplit_fn, intervalIntegral.integral_add h1_int h2_int, mul_add,
      intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (Real.pi⁻¹) _, mul_assoc,
      circleAverage_poissonKernel_doubleAngle ht0 ht1, mul_one,
      poissonKernel_log_norm_one_sub_sq_avg ha_lt hr_pos hr_lt]
  have hmain :
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
          (-Real.log ‖z - ((s * Real.cos θ : ℝ) : ℂ)‖) * (1 - t * K θ) =
        (Real.log 2 - Real.log s - Real.log ‖w‖) +
          t * (Real.log (s / 2) + Real.log ‖w‖ + Real.log ‖1 - (r : ℂ) * w⁻¹ ^ 2‖) := by
    have hsplit : (fun θ : ℝ ↦ (-Real.log ‖z - ((s * Real.cos θ : ℝ) : ℂ)‖) * (1 - t * K θ)) =
        fun θ : ℝ ↦ -Real.log ‖z - ((s * Real.cos θ : ℝ) : ℂ)‖ +
          t * (Real.log ‖z - ((s * Real.cos θ : ℝ) : ℂ)‖ * K θ) := funext fun _ ↦ by ring
    have h1_int : IntervalIntegrable
        (fun θ : ℝ ↦ -Real.log ‖z - ((s * Real.cos θ : ℝ) : ℂ)‖) volume 0 Real.pi :=
      hlog_neg_cont.intervalIntegrable _ _
    have h2_int : IntervalIntegrable
        (fun θ : ℝ ↦ t * (Real.log ‖z - ((s * Real.cos θ : ℝ) : ℂ)‖ * K θ)) volume 0 Real.pi :=
      (continuous_const.mul (hlog_pos_cont.mul hK_cont)).intervalIntegrable _ _
    rw [hsplit, intervalIntegral.integral_add h1_int h2_int,
      intervalIntegral.integral_const_mul, mul_add, hterm1, ← mul_assoc, mul_comm (Real.pi⁻¹) t,
      mul_assoc, hterm2]
  rw [hmain]
  have hlogs : Real.log s = (Real.log (1 + t) + Real.log (1 - t)) / 2 := by
    have h2 : 2 * Real.log s = Real.log (1 + t) + Real.log (1 - t) := by
      rw [← Real.log_mul (by linarith) (by linarith), show (1 + t) * (1 - t) = s ^ 2 by
        linear_combination -hs_sq, Real.log_pow]
      push_cast; ring
    linarith
  rw [valueMExpr_def, Real.log_div hs_pos.ne' two_pos.ne',
    Real.log_div (by linarith : 1 + t ≠ 0) two_pos.ne', hlogs]
  ring

private lemma tendsto_norm_sq_one_sub_inv_sq_of_mem_Icc {t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hx : |x| ≤ Real.sqrt (1 - t ^ 2)) :
    Tendsto (fun ε : ℝ ↦
        ‖1 - (((1 - t) / (1 + t) : ℝ) : ℂ) *
          (Complex.invJoukowsky (((x : ℂ) + (ε : ℂ) * Complex.I) /
            (Real.sqrt (1 - t ^ 2) : ℂ)))⁻¹ ^ 2‖)
      (𝓝[>] 0) (𝓝 (2 * Real.sqrt (1 - x ^ 2) / (1 + t))) := by
  set s : ℝ := Real.sqrt (1 - t ^ 2)
  set r : ℝ := (1 - t) / (1 + t)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  have h1x : 0 < 1 - x ^ 2 := by
    have hx2 : x ^ 2 ≤ s ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg x]) hx
    nlinarith [hs_sq]
  let zε : ℝ → ℂ := fun ε ↦ (x : ℂ) + (ε : ℂ) * Complex.I
  let wε : ℝ → ℂ := fun ε ↦ Complex.invJoukowsky (zε ε / (s : ℂ))
  have hz_tend : Tendsto (fun ε : ℝ ↦ zε ε / (s : ℂ)) (𝓝[>] 0) (𝓝 ((x / s : ℝ) : ℂ)) := by
    have hc : Continuous fun ε : ℝ ↦ (x : ℂ) + (ε : ℂ) * Complex.I := by fun_prop
    simpa [zε, Complex.ofReal_div] using ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).div_const
      (s : ℂ)
  have hz_out : ∀ᶠ ε : ℝ in 𝓝[>] 0, zε ε / (s : ℂ) ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rintro ⟨u, _, heq⟩
    have him := congrArg Complex.im heq
    simp [zε, Complex.div_ofReal_im] at him
    exact div_ne_zero hε.ne' hs_pos.ne' him.symm
  have hxs_Icc : x / s ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.1 (by rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]; exact hx)
  have hw_norm_tend : Tendsto (fun ε : ℝ ↦ ‖wε ε‖) (𝓝[>] 0) (𝓝 1) :=
    tendsto_norm_invJoukowsky_eq_one hxs_Icc hz_tend hz_out
  have hre_ev : (fun ε : ℝ ↦ ((wε ε)⁻¹ ^ 2).re) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ 2 * (2 * (zε ε / (s : ℂ)) ^ 2 - 1).re / (1 + ‖wε ε‖ ^ 4) := by
    filter_upwards [hz_out] with ε hnot
    set w := wε ε
    have hw1 : 1 < ‖w‖ := Complex.one_lt_norm_invJoukowsky hnot
    have hw_ne : w ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hw1)
    have hw2_norm : 1 < ‖w ^ 2‖ := by rw [norm_pow]; exact one_lt_pow₀ hw1 two_ne_zero
    have hz2 : zε ε / (s : ℂ) = (w + w⁻¹) / 2 := (Complex.invJoukowsky_add_inv_div_two hnot).symm
    have hJ2 : (w ^ 2 + (w ^ 2)⁻¹) / 2 = 2 * (zε ε / (s : ℂ)) ^ 2 - 1 := by
      rw [hz2]
      field_simp [hw_ne]; ring
    have hre := inv_re_eq_of_add_inv_eq hw2_norm hJ2
    simpa [w, inv_pow, norm_pow, show (‖wε ε‖ ^ 2) ^ 2 = ‖wε ε‖ ^ 4 by ring] using hre
  have hre_tend :
      Tendsto (fun ε : ℝ ↦ ((wε ε)⁻¹ ^ 2).re) (𝓝[>] 0) (𝓝 (2 * (x / s) ^ 2 - 1)) := by
    have hre_pt :
        2 * (2 * ((x / s : ℝ) : ℂ) ^ 2 - 1).re = 2 * (2 * (x / s) ^ 2 - 1) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.ofReal_re]
    have hnum_tend :
        Tendsto (fun ε : ℝ ↦ 2 * (2 * (zε ε / (s : ℂ)) ^ 2 - 1).re) (𝓝[>] 0)
          (𝓝 (2 * (2 * (x / s) ^ 2 - 1))) := by
      have hcont : Continuous fun u : ℂ ↦ 2 * (2 * u ^ 2 - 1).re :=
        continuous_const.mul (Complex.continuous_re.comp (by fun_prop))
      rw [← hre_pt]
      exact (hcont.tendsto ((x / s : ℝ) : ℂ)).comp hz_tend
    have hden_tend : Tendsto (fun ε : ℝ ↦ 1 + ‖wε ε‖ ^ 4) (𝓝[>] 0) (𝓝 2) := by
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (hw_norm_tend.pow 4)
    have hq := hnum_tend.div hden_tend two_ne_zero
    rw [mul_div_cancel_left₀ _ two_ne_zero] at hq
    exact hq.congr' (hre_ev.mono fun _ h ↦ h.symm)
  have hnsq_tend :
      Tendsto (fun ε : ℝ ↦ ‖1 - (r : ℂ) * (wε ε)⁻¹ ^ 2‖ ^ 2) (𝓝[>] 0)
        (𝓝 ((2 * Real.sqrt (1 - x ^ 2) / (1 + t)) ^ 2)) := by
    have hrew (ε : ℝ) :
        ‖1 - (r : ℂ) * (wε ε)⁻¹ ^ 2‖ ^ 2 =
          1 - 2 * r * ((wε ε)⁻¹ ^ 2).re + r ^ 2 * ‖wε ε‖⁻¹ ^ 4 := by
      set u := (wε ε)⁻¹ ^ 2
      have hu_norm : u.re ^ 2 + u.im ^ 2 = ‖wε ε‖⁻¹ ^ 4 := by
        simp_rw [sq]
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_pow, norm_inv]
        ring
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.sub_im,
        Complex.one_im, Complex.im_ofReal_mul, zero_sub]
      linear_combination r ^ 2 * hu_norm
    simp_rw [hrew]
    have hlim : Tendsto
        (fun ε : ℝ ↦ 1 - 2 * r * ((wε ε)⁻¹ ^ 2).re + r ^ 2 * ‖wε ε‖⁻¹ ^ 4) (𝓝[>] 0)
        (𝓝 (1 - 2 * r * (2 * (x / s) ^ 2 - 1) + r ^ 2 * (1 : ℝ)⁻¹ ^ 4)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hre_tend)).add
        (tendsto_const_nhds.mul ((hw_norm_tend.inv₀ one_ne_zero).pow 4))
    have hval : 1 - 2 * r * (2 * (x / s) ^ 2 - 1) + r ^ 2 * (1 : ℝ)⁻¹ ^ 4 =
        (2 * Real.sqrt (1 - x ^ 2) / (1 + t)) ^ 2 := by
      dsimp only [r]
      rw [inv_one, one_pow, mul_one, div_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt h1x.le]
      field_simp [hs_pos.ne', (by linarith : (1 + t : ℝ) ≠ 0)]
      rw [hs_sq]; ring
    rwa [hval] at hlim
  have hpos_val : 0 ≤ 2 * Real.sqrt (1 - x ^ 2) / (1 + t) := by positivity
  have hsqrt := hnsq_tend.sqrt
  rw [Real.sqrt_sq hpos_val] at hsqrt
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- On the support `[-√(1 - t²), √(1 - t²)]`, `U^{μ_t}(x) + φ_t(x) = m_{1-t, φ_t}`. -/
theorem logPotential_muTMeasure_add_phiField_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {x : ℝ}
    (hx : |x| ≤ Real.sqrt (1 - t ^ 2)) :
    extLogPotential (muTMeasure t) (x : ℂ) + phiField t x = (valueMExpr t : EReal) := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · have hx1 : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 (by simpa using hx)
    rw [muTMeasure_zero, extLogPotential_equilibriumArcsineMeasure_eq,
      logPotential_equilibriumArcsineMeasure_of_mem_Icc hx1, phiField_zero, add_zero,
      valueMExpr_zero]
  set s : ℝ := Real.sqrt (1 - t ^ 2)
  set r : ℝ := (1 - t) / (1 + t)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  have hs_lt : s < 1 := Real.sqrt_lt' one_pos |>.2 (by nlinarith)
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x, hx.trans_lt hs_lt]
  let zε : ℝ → ℂ := fun ε ↦ (x : ℂ) + (ε : ℂ) * Complex.I
  let wε : ℝ → ℂ := fun ε ↦ Complex.invJoukowsky (zε ε / (s : ℂ))
  have hz_tend : Tendsto zε (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have hc : Continuous fun ε : ℝ ↦ (x : ℂ) + (ε : ℂ) * Complex.I := by fun_prop
    simpa [zε] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpot_lhs : Tendsto (fun ε : ℝ ↦ logPotential (muTMeasure t) (zε ε)) (𝓝[>] 0)
      (𝓝 (logPotential (muTMeasure t) (x : ℂ))) :=
    (continuous_logPotential_muTMeasure htpos.le ht1).tendsto (x : ℂ) |>.comp hz_tend
  have hz_out : ∀ᶠ ε : ℝ in 𝓝[>] 0, zε ε / (s : ℂ) ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rintro ⟨u, _, heq⟩
    have him := congrArg Complex.im heq
    simp [zε, Complex.div_ofReal_im] at him
    exact div_ne_zero hε.ne' hs_pos.ne' him.symm
  have hxs_Icc : x / s ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.1 (by rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]; exact hx)
  have hw_norm_tend : Tendsto (fun ε : ℝ ↦ ‖wε ε‖) (𝓝[>] 0) (𝓝 1) :=
    tendsto_norm_invJoukowsky_eq_one hxs_Icc
      (by simpa [Complex.ofReal_div] using hz_tend.div_const (s : ℂ)) hz_out
  have hlog_sq_tend :
      Tendsto (fun ε : ℝ ↦ Real.log ‖1 - (r : ℂ) * (wε ε)⁻¹ ^ 2‖) (𝓝[>] 0)
        (𝓝 (Real.log (2 * Real.sqrt (1 - x ^ 2) / (1 + t)))) :=
    (tendsto_norm_sq_one_sub_inv_sq_of_mem_Icc htpos ht1 hx).log
      (div_pos (mul_pos two_pos (Real.sqrt_pos.2 h1x)) (by linarith)).ne'
  have hpot_rhs_tend :
      Tendsto (fun ε : ℝ ↦ valueMExpr t - (1 - t) * Real.log ‖wε ε‖ + t * Real.log ((1 + t) / 2) +
          t * Real.log ‖1 - (r : ℂ) * (wε ε)⁻¹ ^ 2‖)
        (𝓝[>] 0)
        (𝓝 (valueMExpr t - (1 - t) * Real.log 1 + t * Real.log ((1 + t) / 2) +
          t * Real.log (2 * Real.sqrt (1 - x ^ 2) / (1 + t)))) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (hw_norm_tend.log one_ne_zero))).add
      tendsto_const_nhds).add (tendsto_const_nhds.mul hlog_sq_tend)
  have heq_ev : (fun ε : ℝ ↦ logPotential (muTMeasure t) (zε ε)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ valueMExpr t - (1 - t) * Real.log ‖wε ε‖ + t * Real.log ((1 + t) / 2) +
        t * Real.log ‖1 - (r : ℂ) * (wε ε)⁻¹ ^ 2‖ := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hnot : zε ε ∉ Complex.ofReal '' Set.Icc (-s) s := by
      rintro ⟨u, _, heq⟩
      have him := congrArg Complex.im heq
      simp [zε] at him
      exact hε.ne' him.symm
    exact logPotential_muTMeasure_of_notMem_Icc htpos ht1 hnot
  have hpot_eq :
      logPotential (muTMeasure t) (x : ℂ) =
        valueMExpr t - (1 - t) * Real.log 1 + t * Real.log ((1 + t) / 2) +
          t * Real.log (2 * Real.sqrt (1 - x ^ 2) / (1 + t)) :=
    tendsto_nhds_unique (hpot_lhs.congr' heq_ev) hpot_rhs_tend
  have hsimp_rhs :
      valueMExpr t - (1 - t) * Real.log 1 + t * Real.log ((1 + t) / 2) +
          t * Real.log (2 * Real.sqrt (1 - x ^ 2) / (1 + t)) +
        (t / 2) * Real.log (1 / |x ^ 2 - 1|) = valueMExpr t := by
    have habs : |x ^ 2 - 1| = 1 - x ^ 2 := by rw [abs_sub_comm, abs_of_pos h1x]
    rw [Real.log_one, mul_zero, sub_zero, habs, one_div, Real.log_inv,
      Real.log_div (by linarith) two_pos.ne',
      Real.log_div (mul_pos two_pos (Real.sqrt_pos.2 h1x)).ne' (by linarith),
      Real.log_mul two_ne_zero (Real.sqrt_pos.2 h1x).ne', Real.log_sqrt h1x.le]
    ring
  rw [extLogPotential_muTMeasure htpos.le ht1, phiField_of_mem_Ioo (abs_lt.1 (hx.trans_lt hs_lt)),
    ← EReal.coe_add, hpot_eq, hsimp_rhs]

/-- Off the support `[-√(1 - t²), √(1 - t²)]` inside `[-1, 1]`, the strict inequality
`m_{1-t, φ_t} < U^{μ_t}(x) + φ_t(x)` holds. -/
theorem valueMExpr_lt_logPotential_muTMeasure_add_phiField {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {x : ℝ} (hx1 : x ∈ deltaSet) (hx2 : Real.sqrt (1 - t ^ 2) < |x|) :
    (valueMExpr t : EReal) < extLogPotential (muTMeasure t) (x : ℂ) + phiField t x := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · rw [mem_deltaSet_iff] at hx1
    have h1 : |x| ≤ 1 := abs_le.2 hx1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Real.sqrt_one] at hx2
    linarith
  set s : ℝ := Real.sqrt (1 - t ^ 2)
  set r : ℝ := (1 - t) / (1 + t)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
  have hr_lt : r < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hx_abs_le : |x| ≤ 1 := abs_le.2 ((mem_deltaSet_iff x).1 hx1)
  rcases eq_or_lt_of_le hx_abs_le with hxabs1 | hxabs_lt1
  · rw [extLogPotential_muTMeasure htpos.le ht1, phiField_of_one_le_abs htpos hxabs1.ge,
      EReal.coe_add_top]
    exact EReal.coe_lt_top _
  have hlog_even (y : ℝ) (hy : s < |y|) :
      logPotential (muTMeasure t) ((-y : ℝ) : ℂ) = logPotential (muTMeasure t) (y : ℂ) := by
    have hnot : (y : ℂ) ∉ Complex.ofReal '' Set.Icc (-s) s := by
      rintro ⟨u, hu, heq⟩
      have heq' := Complex.ofReal_injective heq
      rw [← heq'] at hy
      exact absurd hy (not_lt.2 (abs_le.2 hu))
    have hnot_neg : ((-y : ℝ) : ℂ) ∉ Complex.ofReal '' Set.Icc (-s) s := by
      rintro ⟨u, hu, heq⟩
      have heq' := Complex.ofReal_injective heq
      rw [← abs_neg y, ← heq'] at hy
      exact absurd hy (not_lt.2 (abs_le.2 hu))
    rw [logPotential_muTMeasure_of_notMem_Icc htpos ht1 hnot,
      logPotential_muTMeasure_of_notMem_Icc htpos ht1 hnot_neg]
    have harg_neg : ((-y : ℝ) : ℂ) / (s : ℂ) = -((y : ℂ) / (s : ℂ)) := by push_cast; ring
    have hnot1 : (y : ℂ) / (s : ℂ) ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
      rintro ⟨u, hu, heq⟩
      apply hnot
      refine ⟨s * u, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, ?_⟩
      rw [← Complex.ofReal_div] at heq
      have hdiv := Complex.ofReal_injective heq
      field_simp [hs_pos.ne'] at hdiv
      rw [mul_comm] at hdiv
      exact congrArg Complex.ofReal hdiv
    rw [harg_neg, Complex.invJoukowsky_neg hnot1, norm_neg, inv_neg, neg_sq]
  wlog hxpos : s < x generalizing x
  · have hx_neg : s < -x := by
      rcases le_or_gt 0 x with h | h
      · exfalso; exact hxpos (by rwa [abs_of_nonneg h] at hx2)
      · rwa [abs_of_neg h] at hx2
    have hmem_neg : -x ∈ deltaSet := by
      rw [mem_deltaSet_iff] at hx1 ⊢; exact ⟨by linarith [hx1.2], by linarith [hx1.1]⟩
    have hres := this hmem_neg (by simpa using hx2) (by simpa using hx_abs_le)
      (by simpa using hxabs_lt1) hx_neg
    rwa [extLogPotential_muTMeasure htpos.le ht1, hlog_even x hx2,
      ← extLogPotential_muTMeasure htpos.le ht1, phiField_neg] at hres
  have hx_lt1 : x < 1 := (abs_lt.1 hxabs_lt1).2
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hs_pos, hxpos, hx_lt1]
  have hnot_x : (x : ℂ) ∉ Complex.ofReal '' Set.Icc (-s) s := by
    rintro ⟨u, hu, heq⟩
    have heq' := Complex.ofReal_injective heq
    linarith [hu.2]
  have hy_gt : 1 < x / s := (one_lt_div hs_pos).2 hxpos
  set y : ℝ := x / s
  set ρ : ℝ := y + Real.sqrt (y ^ 2 - 1)
  have hsqrt_y : Real.sqrt (y ^ 2 - 1) ^ 2 = y ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hρ_gt1 : 1 < ρ := by dsimp [ρ]; linarith [Real.sqrt_nonneg (y ^ 2 - 1)]
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  have hρ_inv : ρ⁻¹ = y - Real.sqrt (y ^ 2 - 1) :=
    inv_eq_of_mul_eq_one_right (by dsimp [ρ]; nlinarith)
  have hw_eq : Complex.invJoukowsky ((x : ℂ) / (s : ℂ)) = (ρ : ℂ) := by
    have hJ : (((ρ : ℂ) + (ρ : ℂ)⁻¹) / 2) = (x : ℂ) / (s : ℂ) := by
      rw [← Complex.ofReal_inv, hρ_inv]
      dsimp only [ρ, y]
      push_cast; ring
    rw [← hJ]
    exact Complex.invJoukowsky_joukowsky (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos]; exact hρ_gt1)
  set u : ℝ := ρ ^ 2
  have hu_gt1 : 1 < u := by dsimp [u]; nlinarith
  have hu_lt_rinv : u < r⁻¹ := by
    have hy_lt : y < s⁻¹ := by simpa [y, one_div] using div_lt_div_of_pos_right hx_lt1 hs_pos
    have hysq : y ^ 2 < (s ^ 2)⁻¹ := by
      simpa [inv_pow] using pow_lt_pow_left₀ hy_lt (by positivity) two_ne_zero
    have hts : (t / s) ^ 2 = (s ^ 2)⁻¹ - 1 := by
      rw [div_pow]; field_simp [hs_pos.ne']; linear_combination hs_sq
    have hsub : y ^ 2 - 1 < (t / s) ^ 2 := by rw [hts]; linarith
    have hsqrt_lt : Real.sqrt (y ^ 2 - 1) < t / s :=
      (Real.sqrt_lt' (div_pos htpos hs_pos)).2 hsub
    have hρ_lt : ρ < (1 + t) / s := by
      dsimp [ρ]
      calc y + Real.sqrt (y ^ 2 - 1) < s⁻¹ + t / s := add_lt_add hy_lt hsqrt_lt
        _ = (1 + t) / s := by rw [← one_div, add_div]
    have hsq_lt : u < ((1 + t) / s) ^ 2 := pow_lt_pow_left₀ hρ_lt hρ_pos.le two_ne_zero
    have heq_rinv : ((1 + t) / s) ^ 2 = r⁻¹ := by
      rw [div_pow, hs_sq]; dsimp only [r]; rw [inv_div]
      field_simp [(by linarith : (1 + t : ℝ) ≠ 0), (by linarith : (1 - t : ℝ) ≠ 0),
        (by nlinarith : 1 - t ^ 2 ≠ 0)]
      ring
    linarith
  have h1x_eq : 1 - x ^ 2 = (u - r) * (1 - r * u) / ((1 + r) ^ 2 * u) := by
    have h2y : 2 * y = ρ + ρ⁻¹ := by dsimp only [ρ]; rw [hρ_inv]; ring
    have hy_u : 4 * u * y ^ 2 = (u + 1) ^ 2 := by
      have h4 := congrArg (· ^ 2) h2y
      dsimp only [u]
      field_simp [hρ_pos.ne'] at h4 ⊢
      linear_combination h4
    have ht_r : t = (1 - r) / (1 + r) := by
      dsimp only [r]; field_simp [(by linarith : (1 + t : ℝ) ≠ 0)]; ring
    have hs_r : s ^ 2 = 4 * r / (1 + r) ^ 2 := by
      rw [hs_sq, ht_r]; field_simp [(by linarith : (1 + r : ℝ) ≠ 0)]; ring
    have hx_eq : x ^ 2 = s ^ 2 * y ^ 2 := by dsimp only [y]; field_simp [hs_pos.ne']
    have hy2 : y ^ 2 = (u + 1) ^ 2 / (4 * u) := by
      field_simp [(by positivity : u ≠ 0)]; linear_combination hy_u
    rw [hx_eq, hs_r, hy2]
    field_simp [(by linarith : (1 + r : ℝ) ≠ 0), (by positivity : u ≠ 0)]
    ring
  have hur_pos : 0 < u - r := by linarith
  have h1ru_pos : 0 < 1 - r * u := by
    have := mul_lt_mul_of_pos_left hu_lt_rinv hr_pos
    rw [mul_inv_cancel₀ hr_pos.ne'] at this
    linarith
  let g : ℝ → ℝ := fun v ↦ t * Real.log (v - r) - t * Real.log (1 - r * v) - Real.log v
  have hg_deriv : ∀ v ∈ Set.Ico 1 r⁻¹, HasDerivAt g
      (r * (v - 1) ^ 2 / (v * (v - r) * (1 - r * v))) v := fun v hv ↦ by
    have hv0 : 0 < v := zero_lt_one.trans_le hv.1
    have hvr : 0 < v - r := by linarith [hv.1]
    have h1rv : 0 < 1 - r * v := by
      have := mul_lt_mul_of_pos_left hv.2 hr_pos
      rw [mul_inv_cancel₀ hr_pos.ne'] at this
      linarith
    have h1rv_deriv : HasDerivAt (fun w : ℝ ↦ 1 - r * w) (-r) v := by
      simpa using ((hasDerivAt_id' v).const_mul r).const_sub (1 : ℝ)
    have hg1 : HasDerivAt (fun w : ℝ ↦ t * Real.log (w - r)) (t * (1 / (v - r))) v :=
      (((hasDerivAt_id' v).sub_const r).log hvr.ne').const_mul t
    have hg2 : HasDerivAt (fun w : ℝ ↦ t * Real.log (1 - r * w)) (t * (-r / (1 - r * v))) v :=
      (h1rv_deriv.log h1rv.ne').const_mul t
    have hd := (hg1.sub hg2).sub ((hasDerivAt_id' v).log hv0.ne')
    have ht_r : t = (1 - r) / (1 + r) := by
      dsimp only [r]; field_simp [(by linarith : (1 + t : ℝ) ≠ 0)]; ring
    convert hd using 1
    rw [ht_r]
    field_simp [hv0.ne', hvr.ne', h1rv.ne', (by linarith : (1 + r : ℝ) ≠ 0)]
    ring
  have hg_strict : StrictMonoOn g (Set.Ico 1 r⁻¹) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 1 r⁻¹) ?_ fun v hv ↦ ?_
    · intro v hv
      exact (hg_deriv v hv).continuousAt.continuousWithinAt
    · rw [interior_Ico] at hv
      rw [(hg_deriv v ⟨hv.1.le, hv.2⟩).deriv]
      have hv0 : 0 < v := zero_lt_one.trans hv.1
      have hvr : 0 < v - r := by linarith [hv.1]
      have h1rv : 0 < 1 - r * v := by
        have := mul_lt_mul_of_pos_left hv.2 hr_pos
        rw [mul_inv_cancel₀ hr_pos.ne'] at this
        linarith
      exact div_pos (mul_pos hr_pos (sq_pos_of_pos (sub_pos.2 hv.1)))
        (mul_pos (mul_pos hv0 hvr) h1rv)
  have hgu_pos : 0 < g u := by
    have h1_mem : (1 : ℝ) ∈ Set.Ico 1 r⁻¹ := ⟨le_rfl, one_lt_inv₀ hr_pos |>.2 hr_lt⟩
    have hg1 : g 1 = 0 := by simp [g]
    rw [← hg1]
    exact hg_strict h1_mem ⟨hu_gt1.le, hu_lt_rinv⟩ hu_gt1
  have hdiff_eq :
      logPotential (muTMeasure t) (x : ℂ) + (t / 2) * Real.log (1 / |x ^ 2 - 1|) - valueMExpr t =
        g u / 2 := by
    rw [logPotential_muTMeasure_of_notMem_Icc htpos ht1 hnot_x, hw_eq]
    have hnorm_ρ : ‖(ρ : ℂ)‖ = ρ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos]
    have hnorm_fac : ‖1 - (r : ℂ) * (ρ : ℂ)⁻¹ ^ 2‖ = (u - r) / u := by
      have hpos_val : 0 < (u - r) / u := div_pos hur_pos (by positivity)
      rw [show (1 : ℂ) - (r : ℂ) * (ρ : ℂ)⁻¹ ^ 2 = (((u - r) / u : ℝ) : ℂ) by
        dsimp only [u]; push_cast; field_simp [hρ_pos.ne'],
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_val]
    have habs : |x ^ 2 - 1| = 1 - x ^ 2 := by rw [abs_sub_comm, abs_of_pos h1x]
    have h1t_r : (1 + t) / 2 = (1 + r)⁻¹ := by
      dsimp only [r]; field_simp [(by linarith : (1 + t : ℝ) ≠ 0)]; ring
    have hlog_ρ : Real.log ρ = Real.log u / 2 := by
      have h2 := Real.log_pow ρ 2
      change Real.log u = ((2 : ℕ) : ℝ) * Real.log ρ at h2
      norm_num at h2
      linarith
    have hlog_sq_1r : Real.log ((1 + r) ^ 2) = 2 * Real.log (1 + r) := by
      simp [Real.log_pow (1 + r) 2]
    rw [hnorm_ρ, hnorm_fac, habs, one_div, Real.log_inv, h1t_r, Real.log_inv, hlog_ρ,
      Real.log_div hur_pos.ne' (by positivity), h1x_eq,
      Real.log_div (mul_pos hur_pos h1ru_pos).ne' (by positivity),
      Real.log_mul hur_pos.ne' h1ru_pos.ne',
      Real.log_mul (pow_pos (by linarith : 0 < 1 + r) 2).ne' (by positivity),
      hlog_sq_1r]
    dsimp only [g]
    ring
  rw [extLogPotential_muTMeasure htpos.le ht1, phiField_of_mem_Ioo (abs_lt.1 hxabs_lt1),
    ← EReal.coe_add, EReal.coe_lt_coe_iff]
  linarith

/-- On `deltaSet = [-1, 1]`, `m_{1-t, φ_t} ≤ U^{μ_t}(x) + φ_t(x)`. -/
theorem valueMExpr_le_logPotential_muTMeasure_add_phiField {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {x : ℝ} (hx : x ∈ deltaSet) :
    (valueMExpr t : EReal) ≤ extLogPotential (muTMeasure t) (x : ℂ) + phiField t x := by
  rcases le_or_gt |x| (Real.sqrt (1 - t ^ 2)) with hle | hlt
  · rw [logPotential_muTMeasure_add_phiField_eq ht0 ht1 hle]
  · exact (valueMExpr_lt_logPotential_muTMeasure_add_phiField ht0 ht1 hx hlt).le

/-! ### Part 3: Exterior Dirichlet problem on `[a, b]` -/

/-- Rescaled exterior inverse Joukowsky map sending `ℂ \ [a, b]` conformally onto `{‖w‖ > 1}`. -/
noncomputable def intervalInvJoukowsky (a b : ℝ) (z : ℂ) : ℂ :=
  Complex.invJoukowsky ((2 * z - ((a + b : ℝ) : ℂ)) / ((b - a : ℝ) : ℂ))

/-- Definitional unfolding of `intervalInvJoukowsky`. -/
theorem intervalInvJoukowsky_def (a b : ℝ) (z : ℂ) :
    intervalInvJoukowsky a b z =
      Complex.invJoukowsky ((2 * z - ((a + b : ℝ) : ℂ)) / ((b - a : ℝ) : ℂ)) := by rfl

/-- Explicit solution of the exterior Dirichlet problem on `ℂ \ [a, b]` with boundary data `g`. -/
noncomputable def intervalDirichletSol (a b : ℝ) (g : ℝ → ℝ) (z : ℂ) : ℝ :=
  TauCeti.planarPoissonIntegral
    (fun ξ : ℂ ↦ g ((a + b) / 2 + (b - a) / 2 * ξ.re)) 0 1 (intervalInvJoukowsky a b z)⁻¹

/-- Definitional unfolding of `intervalDirichletSol`. -/
theorem intervalDirichletSol_def (a b : ℝ) (g : ℝ → ℝ) (z : ℂ) :
    intervalDirichletSol a b g z =
      TauCeti.planarPoissonIntegral
        (fun ξ : ℂ ↦ g ((a + b) / 2 + (b - a) / 2 * ξ.re)) 0 1
        (intervalInvJoukowsky a b z)⁻¹ := by rfl

/-- Limiting value at infinity of `intervalDirichletSol a b g`. -/
noncomputable def intervalDirichletSol_infty (a b : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, g x ∂rescaledArcsineMeasure ((a + b) / 2) ((b - a) / 2)

/-- Definitional unfolding of `intervalDirichletSol_infty`. -/
theorem intervalDirichletSol_infty_def (a b : ℝ) (g : ℝ → ℝ) :
    intervalDirichletSol_infty a b g =
      ∫ x : ℝ, g x ∂rescaledArcsineMeasure ((a + b) / 2) ((b - a) / 2) := by rfl

private noncomputable def poissonExt (a b : ℝ) (g : ℝ → ℝ) (ζ : ℂ) : ℝ := by
  classical
  let h : ℂ → ℝ := fun ξ ↦ g ((a + b) / 2 + (b - a) / 2 * ξ.re)
  exact if ζ ∈ Metric.ball (0 : ℂ) 1 then TauCeti.planarPoissonIntegral h 0 1 ζ else h ζ

private lemma poissonExt_of_mem {a b : ℝ} {g : ℝ → ℝ} {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    poissonExt a b g ζ =
      TauCeti.planarPoissonIntegral (fun ξ : ℂ ↦ g ((a + b) / 2 + (b - a) / 2 * ξ.re)) 0 1 ζ := by
  dsimp only [poissonExt]
  split_ifs
  rfl

private lemma poissonExt_of_notMem {a b : ℝ} {g : ℝ → ℝ} {ζ : ℂ}
    (hζ : ζ ∉ Metric.ball (0 : ℂ) 1) :
    poissonExt a b g ζ = g ((a + b) / 2 + (b - a) / 2 * ζ.re) := by
  dsimp only [poissonExt]
  split_ifs
  rfl

private lemma affine_mem_Icc_iff {a b : ℝ} (hab : a < b) (z : ℂ) :
    (2 * z - ((a + b : ℝ) : ℂ)) / ((b - a : ℝ) : ℂ) ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 ↔
      z ∈ Complex.ofReal '' Set.Icc a b := by
  have hba : (b - a : ℝ) ≠ 0 := (sub_pos.2 hab).ne'
  constructor
  · rintro ⟨u, hu, heq⟩
    refine ⟨(a + b) / 2 + (b - a) / 2 * u, ⟨by nlinarith [hu.1, hu.2],
      by nlinarith [hu.1, hu.2]⟩, ?_⟩
    have hmul := congrArg (· * ((b - a : ℝ) : ℂ)) heq
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hba)] at hmul
    push_cast at hmul ⊢
    linear_combination hmul / 2
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(2 * x - (a + b)) / (b - a),
      ⟨(le_div_iff₀ (sub_pos.2 hab)).2 (by linarith [hx.1]),
        (div_le_one (sub_pos.2 hab)).2 (by linarith [hx.2])⟩, ?_⟩
    push_cast; rfl

private lemma boundaryData_continuousOn_closedBall {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    ContinuousOn (fun ξ : ℂ ↦ g ((a + b) / 2 + (b - a) / 2 * ξ.re))
      (Metric.closedBall (0 : ℂ) 1) := by
  have hmaps : MapsTo (fun ξ : ℂ ↦ (a + b) / 2 + (b - a) / 2 * ξ.re)
      (Metric.closedBall (0 : ℂ) 1) (Set.Icc a b) := fun ξ hξ ↦ by
    have hre : |ξ.re| ≤ 1 := (Complex.abs_re_le_norm ξ).trans (by simpa using hξ)
    obtain ⟨h1, h2⟩ := abs_le.1 hre
    exact ⟨by nlinarith, by nlinarith⟩
  exact hg.comp ((continuous_const.add (continuous_const.mul Complex.continuous_re)).continuousOn)
    hmaps

private lemma intervalInvJoukowsky_inv_mem_ball {a b : ℝ} (hab : a < b) {z : ℂ}
    (hz : z ∈ (Complex.ofReal '' Set.Icc a b)ᶜ) :
    (intervalInvJoukowsky a b z)⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
  have hnot : (2 * z - ((a + b : ℝ) : ℂ)) / ((b - a : ℝ) : ℂ) ∉
      Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := fun hmem ↦ hz ((affine_mem_Icc_iff hab z).1 hmem)
  have hw := Complex.one_lt_norm_invJoukowsky hnot
  rw [intervalInvJoukowsky_def, mem_ball_zero_iff, norm_inv, ← one_div]
  exact (div_lt_one (zero_lt_one.trans hw)).2 hw

/-- `intervalDirichletSol a b g` is harmonic on `ℂ \ [a, b]`. -/
theorem harmonicOnNhd_intervalDirichletSol {a b : ℝ} (hab : a < b) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Icc a b)) :
    HarmonicOnNhd (intervalDirichletSol a b g) (Complex.ofReal '' Set.Icc a b)ᶜ := by
  let h : ℂ → ℝ := fun ξ ↦ g ((a + b) / 2 + (b - a) / 2 * ξ.re)
  have hh_cont : ContinuousOn h (Metric.sphere (0 : ℂ) 1) :=
    (boundaryData_continuousOn_closedBall hab hg).mono sphere_subset_closedBall
  have hh_int : CircleIntegrable h 0 1 :=
    (by simpa [abs_one] using hh_cont :
      ContinuousOn h (Metric.sphere (0 : ℂ) |1|)).circleIntegrable'
  have hharm_disk : HarmonicOnNhd (TauCeti.planarPoissonIntegral h 0 1) (Metric.ball (0 : ℂ) 1) :=
    fun ζ hζ ↦ TauCeti.harmonicOnNhd_planarPoissonIntegral hh_int ζ (by
      rw [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one]
      exact (mem_ball_zero_iff.1 hζ).ne)
  let aff : ℂ → ℂ := fun z ↦ (2 * z - ((a + b : ℝ) : ℂ)) / ((b - a : ℝ) : ℂ)
  have haff_diff : DifferentiableOn ℂ aff (Complex.ofReal '' Set.Icc a b)ᶜ :=
    (((differentiableOn_id.const_mul 2).sub_const _).div_const _)
  have haff_maps : MapsTo aff (Complex.ofReal '' Set.Icc a b)ᶜ
      (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ := fun z hz hmem ↦
    hz ((affine_mem_Icc_iff hab z).1 hmem)
  have hJ_diff : DifferentiableOn ℂ (intervalInvJoukowsky a b) (Complex.ofReal '' Set.Icc a b)ᶜ :=
    (Complex.differentiableOn_invJoukowsky.comp haff_diff haff_maps).congr fun _ _ ↦ rfl
  have hf_diff : DifferentiableOn ℂ (fun z ↦ (intervalInvJoukowsky a b z)⁻¹)
      (Complex.ofReal '' Set.Icc a b)ᶜ := by
    refine hJ_diff.inv fun z hz h0 ↦ ?_
    have h1 := Complex.one_lt_norm_invJoukowsky (haff_maps hz)
    rw [intervalInvJoukowsky_def] at h0
    rw [h0, norm_zero] at h1
    linarith
  have hopen : IsOpen (Complex.ofReal '' Set.Icc a b)ᶜ :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl
  intro z hz
  have hζ : (intervalInvJoukowsky a b z)⁻¹ ∈ Metric.ball (0 : ℂ) 1 :=
    intervalInvJoukowsky_inv_mem_ball hab hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isOpen_setOfPred_harmonicAt (TauCeti.planarPoissonIntegral h 0 1)) _ (hharm_disk _ hζ)
  obtain ⟨F, hF_an, hF_eq⟩ :=
    InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (fun _ hy ↦ hball hy)
  have hf_an : AnalyticAt ℂ (fun y ↦ (intervalInvJoukowsky a b y)⁻¹) z :=
    hf_diff.analyticAt (hopen.mem_nhds hz)
  have hev : intervalDirichletSol a b g =ᶠ[𝓝 z]
      fun y ↦ (F ((intervalInvJoukowsky a b y)⁻¹)).re := by
    filter_upwards [hf_an.continuousAt.tendsto (ball_mem_nhds _ hε)] with y hy
    rw [intervalDirichletSol_def]
    exact (hF_eq hy).symm
  have hg_an : AnalyticAt ℂ (fun y ↦ F ((intervalInvJoukowsky a b y)⁻¹)) z :=
    AnalyticAt.comp (g := F) (f := fun y ↦ (intervalInvJoukowsky a b y)⁻¹)
      (hF_an _ (mem_ball_self hε)) hf_an
  exact (harmonicAt_congr_nhds hev).2 hg_an.harmonicAt_re

/-- As `z → ∞`, `intervalDirichletSol a b g z` converges to `intervalDirichletSol_infty a b g`. -/
theorem tendsto_intervalDirichletSol_cobounded {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    Tendsto (intervalDirichletSol a b g) (cobounded ℂ) (𝓝 (intervalDirichletSol_infty a b g)) := by
  let c : ℝ := (a + b) / 2
  let δ : ℝ := (b - a) / 2
  have hδ : 0 < δ := half_pos (sub_pos.2 hab)
  let h : ℂ → ℝ := fun ξ ↦ g (c + δ * ξ.re)
  have hh_cont : ContinuousOn h (Metric.sphere (0 : ℂ) 1) :=
    (boundaryData_continuousOn_closedBall hab hg).mono sphere_subset_closedBall
  have hh_int : CircleIntegrable h 0 1 :=
    (by simpa [abs_one] using hh_cont :
      ContinuousOn h (Metric.sphere (0 : ℂ) |1|)).circleIntegrable'
  have h0_eq : TauCeti.planarPoissonIntegral h 0 1 0 = intervalDirichletSol_infty a b g := by
    rw [TauCeti.planarPoissonIntegral_def, intervalDirichletSol_infty_def]
    have hK0 : Set.EqOn (poissonKernel 0 0 • h) h (Metric.sphere (0 : ℂ) |1|) :=
      fun ξ hξ ↦ by
        rw [abs_one, mem_sphere_zero_iff_norm] at hξ
        simp [poissonKernel_def, hξ]
    rw [Real.circleAverage_congr_sphere hK0, Real.circleAverage_def, smul_eq_mul]
    have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap 0 1 θ) =
        2 * ∫ θ in (0 : ℝ)..Real.pi, h (circleMap 0 1 θ) := by
      have hcont_θ : Continuous (fun θ : ℝ ↦ h (circleMap 0 1 θ)) :=
        hh_cont.comp_continuous (continuous_circleMap 0 1) (circleMap_mem_sphere 0 zero_le_one)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hcont_θ.intervalIntegrable (μ := volume) 0 Real.pi)
        (hcont_θ.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun θ : ℝ ↦ h (circleMap 0 1 θ)) (2 * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
      have hcos_eq : ∀ θ : ℝ, h (circleMap 0 1 (2 * Real.pi - θ)) = h (circleMap 0 1 θ) :=
        fun θ ↦ by
          dsimp only [h]
          rw [circleMap_zero_re, circleMap_zero_re, one_mul, one_mul,
            show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
      simp_rw [hcos_eq, sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
      linarith
    rw [hsplit]
    have hpi : (2 * Real.pi)⁻¹ * (2 * ∫ θ in (0 : ℝ)..Real.pi, h (circleMap 0 1 θ)) =
        Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, g (c + δ * Real.cos θ) := by
      rw [← mul_assoc, mul_inv_rev, mul_assoc Real.pi⁻¹, inv_mul_cancel₀ two_ne_zero, mul_one]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp [h, circleMap_zero_re]
    rw [hpi]
    let gProj : ℝ → ℝ := fun x ↦ g ((Set.projIcc a b hab.le x : Set.Icc a b) : ℝ)
    have hgProj_cont : Continuous gProj :=
      hg.comp_continuous continuous_projIcc.subtype_val fun x ↦ (Set.projIcc a b hab.le x).2
    have hsupp : rescaledArcsineMeasure c δ (Set.Icc a b)ᶜ = 0 := by
      have hca : c - δ = a := by dsimp [c, δ]; ring
      have hcb : c + δ = b := by dsimp [c, δ]; ring
      simpa [hca, hcb] using rescaledArcsineMeasure_compl_Icc c hδ.le
    have hae_g : g =ᵐ[rescaledArcsineMeasure c δ] gProj := by
      filter_upwards [mem_ae_iff.2 hsupp] with x hx
      simp [gProj, Set.projIcc_of_mem hab.le hx]
    rw [integral_congr_ae hae_g, rescaledArcsineMeasure_def,
      integral_map (by fun_prop : Measurable fun t : ℝ ↦ c + δ * t).aemeasurable
        hgProj_cont.aestronglyMeasurable,
      integral_equilibriumArcsineMeasure_eq_integral_cos]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hmem : c + δ * Real.cos θ ∈ Set.Icc a b := by
      dsimp only [c, δ]
      exact ⟨by nlinarith [Real.neg_one_le_cos θ, hab], by nlinarith [Real.cos_le_one θ, hab]⟩
    simp [gProj, Set.projIcc_of_mem hab.le hmem]
  let aff : ℂ → ℂ := fun z ↦ (2 * z - ((a + b : ℝ) : ℂ)) / ((b - a : ℝ) : ℂ)
  have haff_cb : Tendsto aff (cobounded ℂ) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded] at *
    have h2 : Tendsto (fun z : ℂ ↦ ‖2 * z - ((a + b : ℝ) : ℂ)‖) (cobounded ℂ) atTop := by
      refine tendsto_atTop_mono (fun z ↦ ?_)
        ((tendsto_norm_cobounded_atTop.const_mul_atTop two_pos).atTop_add
          (tendsto_const_nhds (x := -‖((a + b : ℝ) : ℂ)‖)))
      calc 2 * ‖z‖ + (-‖((a + b : ℝ) : ℂ)‖) = ‖2 * z‖ - ‖((a + b : ℝ) : ℂ)‖ := by simp; ring
        _ ≤ ‖2 * z - ((a + b : ℝ) : ℂ)‖ := norm_sub_norm_le _ _
    refine (h2.atTop_div_const (sub_pos.2 hab)).congr fun z ↦ ?_
    dsimp only [aff]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hab)]
  have hw_cb : Tendsto (intervalInvJoukowsky a b) (cobounded ℂ) (cobounded ℂ) := by
    have hnorm : Tendsto (fun z : ℂ ↦ ‖Complex.invJoukowsky (aff z) / aff z‖ * ‖aff z‖)
        (cobounded ℂ) atTop := by
      have hdiv : Tendsto (fun z : ℂ ↦ ‖Complex.invJoukowsky (aff z) / aff z‖) (cobounded ℂ)
          (𝓝 2) := by
        simpa using (Complex.tendsto_invJoukowsky_div_id.comp haff_cb).norm
      exact hdiv.pos_mul_atTop two_pos (tendsto_norm_atTop_iff_cobounded.2 haff_cb)
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine hnorm.congr' ?_
    filter_upwards [haff_cb.eventually (eventually_ne_of_tendsto_norm_atTop
      tendsto_norm_cobounded_atTop 0)] with z hz
    rw [intervalInvJoukowsky_def, ← norm_mul, div_mul_cancel₀ _ hz]
  have hinv_0 : Tendsto (fun z : ℂ ↦ (intervalInvJoukowsky a b z)⁻¹) (cobounded ℂ) (𝓝 0) :=
    Filter.tendsto_inv₀_cobounded.comp hw_cb
  have hharm0 : HarmonicAt (TauCeti.planarPoissonIntegral h 0 1) 0 :=
    TauCeti.harmonicOnNhd_planarPoissonIntegral hh_int 0 (by simp)
  rw [← h0_eq]
  exact hharm0.1.continuousAt.tendsto.comp hinv_0

private lemma continuousOn_poissonExt {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    ContinuousOn (poissonExt a b g) (Metric.closedBall (0 : ℂ) 1) := by
  intro ζ₀ hζ₀
  let h : ℂ → ℝ := fun ξ ↦ g ((a + b) / 2 + (b - a) / 2 * ξ.re)
  have hh_cl : ContinuousOn h (Metric.closedBall (0 : ℂ) 1) :=
    boundaryData_continuousOn_closedBall hab hg
  have hh_sph : ContinuousOn h (Metric.sphere (0 : ℂ) 1) := hh_cl.mono sphere_subset_closedBall
  have hh_int : CircleIntegrable h 0 1 :=
    (by simpa [abs_one] using hh_sph : ContinuousOn h (Metric.sphere (0 : ℂ) |1|)).circleIntegrable'
  rcases lt_or_eq_of_le (by simpa using hζ₀ : ‖ζ₀‖ ≤ 1) with hlt | heq
  · have hball : ζ₀ ∈ Metric.ball (0 : ℂ) 1 := by simpa using hlt
    have hU_eq : poissonExt a b g =ᶠ[𝓝 ζ₀] TauCeti.planarPoissonIntegral h 0 1 := by
      filter_upwards [isOpen_ball.mem_nhds hball] with ζ hζ
      exact poissonExt_of_mem hζ
    have hharm : HarmonicAt (TauCeti.planarPoissonIntegral h 0 1) ζ₀ :=
      TauCeti.harmonicOnNhd_planarPoissonIntegral hh_int ζ₀ (by
        rw [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one]
        exact hlt.ne)
    exact (hharm.1.continuousAt.congr hU_eq.symm).continuousWithinAt
  · have hsph : ζ₀ ∈ Metric.sphere (0 : ℂ) 1 := by simpa using heq
    have hnot₀ : ζ₀ ∉ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, not_lt, heq]
    have hU_eq_sph : poissonExt a b g ζ₀ = h ζ₀ := poissonExt_of_notMem hnot₀
    rw [ContinuousWithinAt, hU_eq_sph, ← Metric.ball_union_sphere (x := (0 : ℂ)) (ε := 1),
      nhdsWithin_union, tendsto_sup]
    refine ⟨?_, ?_⟩
    · have htend := TauCeti.tendsto_planarPoissonIntegral (c := (0 : ℂ)) (R := (1 : ℝ))
        (by simpa [abs_one] using hh_sph) (by simpa [abs_one] using hsph)
      rw [abs_one] at htend
      refine htend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      exact (poissonExt_of_mem hζ).symm
    · have htend := (hh_sph ζ₀ hsph).tendsto
      refine htend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      have hnot : ζ ∉ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, not_lt, mem_sphere_zero_iff_norm.1 hζ]
      exact (poissonExt_of_notMem hnot).symm

/-- As `z → x ∈ [a, b]` from `ℂ \ [a, b]`, `intervalDirichletSol a b g z → g x`. -/
theorem tendsto_intervalDirichletSol_nhdsWithin {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    Tendsto (intervalDirichletSol a b g) (𝓝[(Complex.ofReal '' Set.Icc a b)ᶜ] (x : ℂ))
      (𝓝 (g x)) := by
  let c : ℝ := (a + b) / 2
  let δ : ℝ := (b - a) / 2
  have hba : 0 < b - a := sub_pos.2 hab
  let u₀ : ℝ := (2 * x - (a + b)) / (b - a)
  have hu₀_Icc : u₀ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ hba).2 (by linarith [hx.1]), (div_le_one hba).2 (by linarith [hx.2])⟩
  have hcu : c + δ * u₀ = x := by dsimp [c, δ, u₀]; field_simp [hba.ne']; ring
  have hU_cont := continuousOn_poissonExt hab hg
  let aff : ℂ → ℂ := fun z ↦ (2 * z - ((a + b : ℝ) : ℂ)) / ((b - a : ℝ) : ℂ)
  have haff_x : aff (x : ℂ) = (u₀ : ℂ) := by dsimp [aff, u₀]; push_cast; rfl
  refine Filter.tendsto_of_subseq_tendsto fun zs hzs ↦ ?_
  have hzs_lim : Tendsto zs atTop (𝓝 (x : ℂ)) := hzs.mono_right nhdsWithin_le_nhds
  have hzs_compl : ∀ᶠ n in atTop, zs n ∈ (Complex.ofReal '' Set.Icc a b)ᶜ :=
    hzs (mem_nhdsWithin.2 ⟨Set.univ, isOpen_univ, mem_univ _, by simp⟩)
  let ζs : ℕ → ℂ := fun n ↦ (intervalInvJoukowsky a b (zs n))⁻¹
  have hζs_mem : ∀ᶠ n in atTop, ζs n ∈ Metric.closedBall (0 : ℂ) 1 :=
    hzs_compl.mono fun _ hn ↦ ball_subset_closedBall (intervalInvJoukowsky_inv_mem_ball hab hn)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hζs_mem
  have hsub_mem : ∀ n, ζs (n + N) ∈ Metric.closedBall (0 : ℂ) 1 := fun n ↦ hN _ (by omega)
  obtain ⟨ξ₀, hξ₀_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hsub_mem
  let ms : ℕ → ℕ := fun n ↦ φ n + N
  have hms_top : Tendsto ms atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right _ N) hφ_mono.tendsto_atTop
  have hms_compl : ∀ᶠ n in atTop, zs (ms n) ∈ (Complex.ofReal '' Set.Icc a b)ᶜ :=
    hms_top.eventually hzs_compl
  have haff_out : ∀ᶠ n in atTop, aff (zs (ms n)) ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 :=
    hms_compl.mono fun _ hn hm ↦ hn ((affine_mem_Icc_iff hab _).1 hm)
  have haff_tend : Tendsto (fun n ↦ aff (zs (ms n))) atTop (𝓝 (u₀ : ℂ)) := by
    have hcont : Continuous aff := ((continuous_id.const_mul 2).sub continuous_const).div_const _
    exact haff_x ▸ (hcont.tendsto (x : ℂ)).comp (hzs_lim.comp hms_top)
  have hw_norm_tend : Tendsto (fun n ↦ ‖intervalInvJoukowsky a b (zs (ms n))‖) atTop (𝓝 1) :=
    tendsto_norm_invJoukowsky_eq_one hu₀_Icc haff_tend haff_out
  have hζ_norm_tend : Tendsto (fun n ↦ ‖ζs (ms n)‖) atTop (𝓝 1) := by
    simpa [ζs, norm_inv] using hw_norm_tend.inv₀ one_ne_zero
  have hξ₀_norm : ‖ξ₀‖ = 1 := tendsto_nhds_unique hφ_lim.norm hζ_norm_tend
  have hre_ev :
      (fun n ↦ (ζs (ms n)).re) =ᶠ[atTop]
        fun n ↦ 2 * (aff (zs (ms n))).re / (1 + ‖intervalInvJoukowsky a b (zs (ms n))‖ ^ 2) :=
    haff_out.mono fun n hnot ↦
      inv_re_eq_of_add_inv_eq (Complex.one_lt_norm_invJoukowsky hnot)
        (Complex.invJoukowsky_add_inv_div_two hnot)
  have hre_tend : Tendsto (fun n ↦ (ζs (ms n)).re) atTop (𝓝 u₀) := by
    have hnum : Tendsto (fun n ↦ 2 * (aff (zs (ms n))).re) atTop (𝓝 (2 * u₀)) := by
      simpa using ((Complex.continuous_re.tendsto (u₀ : ℂ)).comp haff_tend).const_mul 2
    have hden : Tendsto (fun n ↦ 1 + ‖intervalInvJoukowsky a b (zs (ms n))‖ ^ 2) atTop (𝓝 2) := by
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (hw_norm_tend.pow 2)
    have hq := hnum.div hden two_ne_zero
    rw [mul_div_cancel_left₀ _ two_ne_zero] at hq
    exact hq.congr' (hre_ev.mono fun _ h ↦ h.symm)
  have hξ₀_re : ξ₀.re = u₀ :=
    tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp hφ_lim) hre_tend
  have hU_lim : Tendsto (fun n ↦ poissonExt a b g (ζs (ms n))) atTop (𝓝 (poissonExt a b g ξ₀)) :=
    (hU_cont ξ₀ hξ₀_mem).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hφ_lim, Eventually.of_forall fun n ↦ hsub_mem (φ n)⟩)
  have hU_ξ₀ : poissonExt a b g ξ₀ = g x := by
    have hnot : ξ₀ ∉ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, not_lt, hξ₀_norm]
    rw [poissonExt_of_notMem hnot, hξ₀_re]
    change g (c + δ * u₀) = g x
    rw [hcu]
  refine ⟨ms, ?_⟩
  rw [← hU_ξ₀]
  refine hU_lim.congr' ?_
  filter_upwards [hms_compl] with n hn
  have hball : ζs (ms n) ∈ Metric.ball (0 : ℂ) 1 := intervalInvJoukowsky_inv_mem_ball hab hn
  rw [poissonExt_of_mem hball, intervalDirichletSol_def]

/-- `intervalDirichletSol a b g` is uniformly bounded on `ℂ \ [a, b]`. -/
theorem bounded_intervalDirichletSol {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    ∃ M : ℝ, ∀ z ∈ (Complex.ofReal '' Set.Icc a b)ᶜ, |intervalDirichletSol a b g z| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuousOn_poissonExt hab hg)
  refine ⟨M, fun z hz ↦ ?_⟩
  have hball := intervalInvJoukowsky_inv_mem_ball hab hz
  have hbound := hM _ (ball_subset_closedBall hball)
  rw [Real.norm_eq_abs, poissonExt_of_mem hball, ← intervalDirichletSol_def] at hbound
  exact hbound

end Papers.arxiv_2501_09199
