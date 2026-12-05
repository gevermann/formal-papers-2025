module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Obradovic, N. Tuneski, "On the
   difference of the two initial logarithmic coefficients for Bazilevic class of univalent
   functions", arXiv:2504.09928, https://arxiv.org/abs/2504.09928v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import Papers.arxiv_2504_09928.Defs
public import Papers.arxiv_2504_09928.Realization

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Univalence, Converse Integral Realization, and Logarithmic Series for `IsBazilevic α`

Proves the converse ODE integral identity recovering `Complex.exp ((α : ℂ) * bazilevicLog f z)`
as `bazilevicAuxIntegral α (bazilevicTransform α f) z`, the resulting positive-real-part and
imaginary-part bounds on `bazilevicLog f`, the converse integral representation
`bazilevicRealize α (bazilevicTransform α f) z = f z`, agreement of `bazilevicTransform α f` with
the principal-branch power `(dslope f 0 z) ^ (α - 1) * deriv f z` when `1 / 2 ≤ α`, univalence
$\mathcal{B}_1(\alpha) \subseteq \mathcal{S}$ (`IsBazilevic.isSchlicht`) for all `0 < α`, and the
global logarithmic coefficient series for `bazilevicLog f` on `Metric.ball (0 : ℂ) 1`, all under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_09928.IsBazilevic.bazilevicAuxIntegral_bazilevicTransform`: ODE integral
  recovery of `Complex.exp ((α : ℂ) * bazilevicLog f z)`.
- `Papers.arxiv_2504_09928.IsBazilevic.re_exp_mul_bazilevicLog_pos`,
  `Papers.arxiv_2504_09928.IsBazilevic.mul_bazilevicLog_eq_log_exp`,
  `Papers.arxiv_2504_09928.IsBazilevic.abs_im_bazilevicLog_lt`: right-half-plane, principal-log,
  and strip bounds for `bazilevicLog f`.
- `Papers.arxiv_2504_09928.IsBazilevic.eq_bazilevicRealize`,
  `Papers.arxiv_2504_09928.IsBazilevic.bazilevicTransform_eq_cpow_dslope_mul_deriv_of_half_le`:
  converse integral realization and principal complex-power agreement for `1 / 2 ≤ α`.
- `Papers.arxiv_2504_09928.IsBazilevic.isSchlicht`: univalence of every `f ∈ IsBazilevic α` for
  `0 < α`.
- `Papers.arxiv_2504_09928.IsBazilevic.hasSum_bazilevicLog`,
  `Papers.arxiv_2504_09928.IsBazilevic.hasSum_bazilevicLog_succ`: global logarithmic power
  series of `bazilevicLog f` on `Metric.ball (0 : ℂ) 1`.

## Source correspondence

In `arXiv:2504.09928v1` (`main.tex`):
- Line 80: logarithmic series `IsBazilevic.hasSum_bazilevicLog` and
  `IsBazilevic.hasSum_bazilevicLog_succ`.
- Line 112 ($\mathcal{B}_1(\alpha) \subseteq \mathcal{S}$): univalence `IsBazilevic.isSchlicht`,
  together with `IsBazilevic.re_exp_mul_bazilevicLog_pos`,
  `IsBazilevic.mul_bazilevicLog_eq_log_exp`, `IsBazilevic.abs_im_bazilevicLog_lt`, and
  `IsBazilevic.bazilevicTransform_eq_cpow_dslope_mul_deriv_of_half_le`.
- Lines 168–176 (`\label{eq6}`–`\label{eq7}`): converse ODE integration
  `IsBazilevic.bazilevicAuxIntegral_bazilevicTransform` and converse integral representation
  `IsBazilevic.eq_bazilevicRealize`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_09928

open Complex Metric Set Filter Topology MeasureTheory
open scoped Interval

/-! ### Converse ODE integration and strip bounds for `bazilevicLog` -/

private lemma ofReal_mul_mem_unitBall {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
  calc
    u * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu1 (norm_nonneg z)
    _ < 1 := by simpa using mem_ball_zero_iff.mp hz

private lemma bazilevicTransform_eq_exp_mul_one_add {α : ℝ} {f : ℂ → ℂ} (hf : IsBazilevic α f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bazilevicTransform α f z =
      Complex.exp ((α : ℂ) * bazilevicLog f z) * (1 + z * deriv (bazilevicLog f) z) := by
  let L : ℂ → ℂ := bazilevicLog f
  obtain ⟨hL_diff, _, hL_exp⟩ := hf.bazilevicLog_spec
  have hf_eq : f =ᶠ[𝓝 z] fun w ↦ w * Complex.exp (L w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [hf.isNormalizedAnalytic.eq_mul_dslope w, ← hL_exp w hw]
  have hL_der : HasDerivAt L (deriv L z) z :=
    (hL_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hf_der : HasDerivAt f (Complex.exp (L z) * (1 + z * deriv L z)) z := by
    have hprod := (hasDerivAt_id' z).fun_mul hL_der.cexp
    exact (hprod.congr_of_eventuallyEq hf_eq).congr_deriv (by ring)
  rw [bazilevicTransform_apply, hf_der.deriv, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma intervalIntegrable_mul_bazilevicTransform {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ}
    (hf : IsBazilevic α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    IntervalIntegrable
      (fun u : ℝ ↦ (α : ℂ) * (((u ^ (α - 1) : ℝ) : ℂ) * bazilevicTransform α f ((u : ℂ) * z)))
      volume 0 1 := by
  let h : ℂ → ℂ := bazilevicTransform α f
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp
      (isNormalizedCaratheodory_iff.mp hf.isNormalizedCaratheodory_bazilevicTransform).1).1
  have hcont_h : ContinuousOn (fun u : ℝ ↦ h ((u : ℂ) * z)) (Icc 0 1) :=
    hh_diff.continuousOn.comp (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      fun _ hu ↦ ofReal_mul_mem_unitBall hu.1 hu.2 hz
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_h
  have hcont_rpow : ContinuousOn (fun u : ℝ ↦ ((u ^ (α - 1) : ℝ) : ℂ)) (Ioc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun u (hu : u ∈ Ioc 0 1) ↦ Or.inl hu.1.ne')
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ ((u ^ (α - 1) : ℝ) : ℂ) * h ((u : ℂ) * z)) (volume.restrict (Ioc 0 1)) :=
    (hcont_rpow.mul (hcont_h.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
  have hrpow_int : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * C) (Ioc 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1))).mul_const C
  refine (IntervalIntegrable.const_mul · (α : ℂ)) <|
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hrpow_int.mono' hmeas ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)]
  exact mul_le_mul_of_nonneg_left (hC u (Ioc_subset_Icc_self hu)) (Real.rpow_nonneg hu.1.le _)

/-- For `0 < α` and `hf : IsBazilevic α f`, the auxiliary integral of `bazilevicTransform α f`
on `Metric.ball (0 : ℂ) 1` equals `Complex.exp ((α : ℂ) * bazilevicLog f z)`. -/
theorem IsBazilevic.bazilevicAuxIntegral_bazilevicTransform {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ}
    (hf : IsBazilevic α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bazilevicAuxIntegral α (bazilevicTransform α f) z =
      Complex.exp ((α : ℂ) * bazilevicLog f z) := by
  let L : ℂ → ℂ := bazilevicLog f
  let h : ℂ → ℂ := bazilevicTransform α f
  obtain ⟨hL_diff, _, _⟩ := hf.bazilevicLog_spec
  rw [bazilevicAuxIntegral_apply, ← intervalIntegral.integral_const_mul]
  let G : ℝ → ℂ := fun u ↦ ((u ^ α : ℝ) : ℂ) * Complex.exp ((α : ℂ) * L ((u : ℂ) * z))
  let G' : ℝ → ℂ := fun u ↦ (α : ℂ) * (((u ^ (α - 1) : ℝ) : ℂ) * h ((u : ℂ) * z))
  have hG_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' u) u := fun u hu ↦ by
    have huz : (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := ofReal_mul_mem_unitBall hu.1.le hu.2.le hz
    have hd_rpow : HasDerivAt (fun x : ℝ ↦ ((x ^ α : ℝ) : ℂ)) ((α * u ^ (α - 1) : ℝ) : ℂ) u :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (Real.hasDerivAt_rpow_const (Or.inl hu.1.ne'))
    have hd_lin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * z) z u := by
      simpa using (hasDerivAt_id u).ofReal_comp.mul_const z
    have hd_L : HasDerivAt L (deriv L ((u : ℂ) * z)) ((u : ℂ) * z) :=
      (hL_diff.differentiableAt (isOpen_ball.mem_nhds huz)).hasDerivAt
    have hd_comp : HasDerivAt (fun x : ℝ ↦ (α : ℂ) * L ((x : ℂ) * z))
        ((α : ℂ) * (z * deriv L ((u : ℂ) * z))) u :=
      ((hd_L.scomp u hd_lin).congr_deriv (by rw [smul_eq_mul])).const_mul (α : ℂ)
    have hu_pow : u ^ (α - 1) * u = u ^ α := by rw [← Real.rpow_add_one hu.1.ne', sub_add_cancel]
    refine (hd_rpow.mul hd_comp.cexp).congr_deriv ?_
    dsimp only [G', h]
    rw [bazilevicTransform_eq_exp_mul_one_add hf huz,
      (show ((u ^ α : ℝ) : ℂ) = ((u ^ (α - 1) : ℝ) : ℂ) * (u : ℂ) by
        rw [← hu_pow, Complex.ofReal_mul])]
    push_cast; ring
  have hG_cont : ∀ u ∈ Icc (0 : ℝ) 1, ContinuousAt G u := fun u hu ↦ by
    have hc1 : ContinuousAt (fun x : ℝ ↦ ((x ^ α : ℝ) : ℂ)) u :=
      Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const u α (Or.inr hα.le))
    have huz : (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := ofReal_mul_mem_unitBall hu.1 hu.2 hz
    have hc_L : ContinuousAt L ((u : ℂ) * z) :=
      (hL_diff.differentiableAt (isOpen_ball.mem_nhds huz)).continuousAt
    have hc2 : ContinuousAt (fun x : ℝ ↦ Complex.exp ((α : ℂ) * L ((x : ℂ) * z))) u :=
      Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (ContinuousAt.comp (g := L) hc_L
          (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)))
    exact hc1.mul hc2
  have ha : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [G, Real.zero_rpow hα.ne'] using
      (hG_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left nhdsWithin_le_nhds
  have hb : Tendsto G (𝓝[<] (1 : ℝ)) (𝓝 (Complex.exp ((α : ℂ) * L z))) := by
    simpa [G] using (hG_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hG_deriv
    (intervalIntegrable_mul_bazilevicTransform hα hf hz) ha hb
  rwa [sub_zero] at hftc

/-- For `0 < α` and `hf : IsBazilevic α f`, `Complex.exp ((α : ℂ) * bazilevicLog f z)` has
strictly positive real part on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBazilevic.re_exp_mul_bazilevicLog_pos {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ}
    (hf : IsBazilevic α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (Complex.exp ((α : ℂ) * bazilevicLog f z)).re := by
  rw [← hf.bazilevicAuxIntegral_bazilevicTransform hα hz]
  exact re_bazilevicAuxIntegral_pos hα hf.isNormalizedCaratheodory_bazilevicTransform hz

/-- For `0 < α` and `hf : IsBazilevic α f`, `(α : ℂ) * bazilevicLog f z` coincides on
`Metric.ball (0 : ℂ) 1` with the principal logarithm of its exponential. -/
theorem IsBazilevic.mul_bazilevicLog_eq_log_exp {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ}
    (hf : IsBazilevic α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (α : ℂ) * bazilevicLog f z =
      Complex.log (Complex.exp ((α : ℂ) * bazilevicLog f z)) := by
  obtain ⟨hL_diff, hL0, _⟩ := hf.bazilevicLog_spec
  let f₁ : ℂ → ℂ := fun w ↦ (α : ℂ) * bazilevicLog f w
  let g : ℂ → ℂ := fun w ↦ Complex.exp (f₁ w)
  let f₂ : ℂ → ℂ := fun w ↦ Complex.log (g w)
  have hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1) := (differentiableOn_const _).mul hL_diff
  have hg : DifferentiableOn ℂ g (Metric.ball 0 1) := hf₁.cexp
  have hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1) := fun w hw ↦
    ((hg.differentiableAt (isOpen_ball.mem_nhds hw)).clog
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hf.re_exp_mul_bazilevicLog_pos hα hw))))
      |>.differentiableWithinAt
  have h0_eq : f₁ 0 = f₂ 0 := by simp [f₁, f₂, g, hL0]
  exact TauCeti.eqOn_of_eqOn_exp_comp isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
    hf₁ hf₂ (fun _ _ ↦ rfl) (fun w _ ↦ Complex.exp_log (Complex.exp_ne_zero _))
    (mem_ball_self one_pos) h0_eq hz

/-- For `0 < α` and `hf : IsBazilevic α f`, the imaginary part of `bazilevicLog f z` lies in the
open strip `|(bazilevicLog f z).im| < Real.pi / (2 * α)` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBazilevic.abs_im_bazilevicLog_lt {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ}
    (hf : IsBazilevic α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    |(bazilevicLog f z).im| < Real.pi / (2 * α) := by
  have him := congrArg Complex.im (hf.mul_bazilevicLog_eq_log_exp hα hz)
  rw [Complex.im_ofReal_mul, Complex.log_im] at him
  have harg : |(Complex.exp ((α : ℂ) * bazilevicLog f z)).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hf.re_exp_mul_bazilevicLog_pos hα hz))
  rw [← him, abs_mul, abs_of_pos hα] at harg
  rw [show Real.pi / (2 * α) = (Real.pi / 2) / α by ring, lt_div_iff₀ hα]
  linarith

/-! ### Converse integral realization and principal complex-power agreement -/

/-- Every function `f ∈ IsBazilevic α` (`0 < α`) is recovered on `Metric.ball (0 : ℂ) 1` as the
integral realization `bazilevicRealize α (bazilevicTransform α f)`. -/
theorem IsBazilevic.eq_bazilevicRealize {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ}
    (hf : IsBazilevic α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bazilevicRealize α (bazilevicTransform α f) z = f z := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  rw [bazilevicRealize_apply, hf.bazilevicAuxIntegral_bazilevicTransform hα hz,
    Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), ← hf.mul_bazilevicLog_eq_log_exp hα hz,
    show ((α : ℂ) * bazilevicLog f z) * ((1 / α : ℝ) : ℂ) = bazilevicLog f z by
      push_cast; field_simp [hαC],
    hf.bazilevicLog_spec.2.2 z hz, ← hf.isNormalizedAnalytic.eq_mul_dslope z]

/-- When `1 / 2 ≤ α`, `bazilevicTransform α f z` agrees on `Metric.ball (0 : ℂ) 1` with the
principal-branch complex power `(dslope f 0 z) ^ ((α - 1 : ℝ) : ℂ) * deriv f z`. -/
theorem IsBazilevic.bazilevicTransform_eq_cpow_dslope_mul_deriv_of_half_le {α : ℝ}
    (hα : 1 / 2 ≤ α) {f : ℂ → ℂ} (hf : IsBazilevic α f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bazilevicTransform α f z = (dslope f 0 z) ^ ((α - 1 : ℝ) : ℂ) * deriv f z := by
  have hα0 : 0 < α := by linarith
  have him_lt : |(bazilevicLog f z).im| < Real.pi := by
    calc
      |(bazilevicLog f z).im| < Real.pi / (2 * α) := hf.abs_im_bazilevicLog_lt hα0 hz
      _ ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith)
  obtain ⟨h_gt, h_lt⟩ := abs_lt.mp him_lt
  rw [bazilevicTransform_apply, Complex.cpow_def_of_ne_zero (hf.dslope_ne_zero hz),
    ← hf.bazilevicLog_spec.2.2 z hz, Complex.log_exp h_gt h_lt.le,
    mul_comm (bazilevicLog f z)]

/-! ### Univalence of `IsBazilevic α` and global logarithmic power series -/

private lemma exp_mem_halfBall_and_log_eq {u : ℂ} (hu_re : u.re < 0)
    (hu_im : |u.im| < Real.pi / 2) :
    Complex.exp u ∈ Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | 0 < w.re} ∧
      Complex.log (Complex.exp u) = u := by
  obtain ⟨him_gt, him_lt⟩ := abs_lt.mp hu_im
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr hu_re
  · change 0 < (Complex.exp u).re
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, him_lt⟩)
  · exact Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- Every function `f ∈ IsBazilevic α` (`0 < α`) is univalent on `Metric.ball (0 : ℂ) 1` and
hence belongs to the schlicht class `IsSchlicht`. -/
theorem IsBazilevic.isSchlicht {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ} (hf : IsBazilevic α f) :
    IsSchlicht f := by
  rw [isSchlicht_iff_isNormalizedAnalytic_and_injOn]
  refine ⟨hf.isNormalizedAnalytic, fun z₁ hz₁ z₂ hz₂ hfeq ↦ ?_⟩
  have hzero_iff : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → (f z = 0 ↔ z = 0) :=
    fun {z} hz ↦ by
      rw [hf.isNormalizedAnalytic.eq_mul_dslope z, mul_eq_zero]
      exact or_iff_left (hf.dslope_ne_zero hz)
  by_cases hz₁0 : z₁ = 0
  · subst hz₁0; exact ((hzero_iff hz₂).mp (hfeq.symm.trans hf.isNormalizedAnalytic.map_zero)).symm
  by_cases hz₂0 : z₂ = 0
  · subst hz₂0; exact (hzero_iff hz₁).mp (hfeq.trans hf.isNormalizedAnalytic.map_zero)
  let L : ℂ → ℂ := bazilevicLog f
  let h : ℂ → ℂ := bazilevicTransform α f
  obtain ⟨hL_diff, _, hL_exp⟩ := hf.bazilevicLog_spec
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  let ζ₁ : ℂ := Complex.log z₁
  let ζ₂ : ℂ := ζ₁ + L z₁ - L z₂
  have hζ₁_exp : Complex.exp ζ₁ = z₁ := Complex.exp_log hz₁0
  have hζ₂_exp : Complex.exp ζ₂ = z₂ := by
    dsimp only [ζ₂]
    rw [Complex.exp_sub, Complex.exp_add, hζ₁_exp, hL_exp z₁ hz₁, hL_exp z₂ hz₂,
      ← hf.isNormalizedAnalytic.eq_mul_dslope z₁, hfeq,
      hf.isNormalizedAnalytic.eq_mul_dslope z₂, mul_div_cancel_right₀ _ (hf.dslope_ne_zero hz₂)]
  have hsum_eq : ζ₁ + L (Complex.exp ζ₁) = ζ₂ + L (Complex.exp ζ₂) := by
    rw [hζ₁_exp, hζ₂_exp]; dsimp only [ζ₂]; ring
  have hre_neg_of_exp : ∀ {ζ z : ℂ}, Complex.exp ζ = z → z ∈ Metric.ball (0 : ℂ) 1 → ζ.re < 0 :=
    fun {ζ z} hexp hz ↦ Real.exp_lt_one_iff.mp <| by
      rw [← Complex.norm_exp, hexp]; exact mem_ball_zero_iff.mp hz
  have hζ₁_re : ζ₁.re < 0 := hre_neg_of_exp hζ₁_exp hz₁
  have hζ₂_re : ζ₂.re < 0 := hre_neg_of_exp hζ₂_exp hz₂
  let θ₀ : ℝ := α * (ζ₁.im + ζ₂.im) / 2
  let u₁ : ℂ := (α : ℂ) * ζ₁ - (θ₀ : ℂ) * I
  let u₂ : ℂ := (α : ℂ) * ζ₂ - (θ₀ : ℂ) * I
  have hu₁_re : u₁.re < 0 := by simpa [u₁] using mul_neg_of_pos_of_neg hα hζ₁_re
  have hu₂_re : u₂.re < 0 := by simpa [u₂] using mul_neg_of_pos_of_neg hα hζ₂_re
  have hL_im : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → |α * (L z).im| < Real.pi / 2 :=
    fun {z} hz ↦ by
      rw [abs_mul, abs_of_pos hα]
      have hlt := hf.abs_im_bazilevicLog_lt hα hz
      rwa [show Real.pi / (2 * α) = (Real.pi / 2) / α by ring, lt_div_iff₀ hα, mul_comm] at hlt
  have hu₁_im_eq : u₁.im = (α * (L z₂).im - α * (L z₁).im) / 2 := by
    simp only [u₁, θ₀, ζ₂, sub_im, add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im, mul_one,
      mul_zero, add_zero]; ring
  have hu₂_im_eq : u₂.im = -u₁.im := by
    simp only [u₁, u₂, θ₀, sub_im, ofReal_re, ofReal_im, mul_im, I_re, I_im, mul_one, mul_zero,
      add_zero]; ring
  have hu₁_im : |u₁.im| < Real.pi / 2 := by
    obtain ⟨h1a, h1b⟩ := abs_lt.mp (hL_im hz₁); obtain ⟨h2a, h2b⟩ := abs_lt.mp (hL_im hz₂)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hu₂_im : |u₂.im| < Real.pi / 2 := by rw [hu₂_im_eq, abs_neg]; exact hu₁_im
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | 0 < w.re}
  have hU_conv : Convex ℝ U := (convex_ball (0 : ℂ) 1).inter (convex_halfSpace_re_gt 0)
  let w₁ : ℂ := Complex.exp u₁
  let w₂ : ℂ := Complex.exp u₂
  obtain ⟨hw₁_U, hlog_w₁⟩ := exp_mem_halfBall_and_log_eq hu₁_re hu₁_im
  obtain ⟨hw₂_U, hlog_w₂⟩ := exp_mem_halfBall_and_log_eq hu₂_re hu₂_im
  let ζ : ℂ → ℂ := fun w ↦ (Complex.log w + (θ₀ : ℂ) * I) / (α : ℂ)
  let Φ : ℂ → ℂ := fun w ↦
    Complex.exp (-(θ₀ : ℂ) * I) * Complex.exp ((α : ℂ) * (ζ w + L (Complex.exp (ζ w))))
  have hζ_w₁ : ζ w₁ = ζ₁ := by
    dsimp only [ζ, u₁] at hlog_w₁ ⊢; rw [hlog_w₁, sub_add_cancel, mul_div_cancel_left₀ _ hαC]
  have hζ_w₂ : ζ w₂ = ζ₂ := by
    dsimp only [ζ, u₂] at hlog_w₂ ⊢; rw [hlog_w₂, sub_add_cancel, mul_div_cancel_left₀ _ hαC]
  have hΦ_eq : Φ w₁ = Φ w₂ := by dsimp only [Φ]; rw [hζ_w₁, hζ_w₂, hsum_eq]
  have hΦ_re : ∀ w ∈ U, 0 < (deriv Φ w).re := fun w ⟨hw_ball, hw_re⟩ ↦ by
    have hw_ne : w ≠ 0 := fun hw0 ↦ by subst hw0; simp at hw_re
    have hw_slit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw_re)
    have hζw_ball : Complex.exp (ζ w) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
      have hre_ζ : (ζ w).re = Real.log ‖w‖ / α := by
        dsimp only [ζ]
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul,
          add_re, Complex.log_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_zero, add_zero, mul_comm, ← div_eq_mul_inv]
      rw [hre_ζ]
      exact div_neg_of_neg_of_pos
        (Real.log_neg (norm_pos_iff.mpr hw_ne) (mem_ball_zero_iff.mp hw_ball)) hα
    have hd_ζ : HasDerivAt ζ (w⁻¹ / (α : ℂ)) w :=
      ((Complex.hasDerivAt_log hw_slit).add_const ((θ₀ : ℂ) * I)).div_const (α : ℂ)
    have hd_L : HasDerivAt L (deriv L (Complex.exp (ζ w))) (Complex.exp (ζ w)) :=
      (hL_diff.differentiableAt (isOpen_ball.mem_nhds hζw_ball)).hasDerivAt
    have hd_inner : HasDerivAt (fun x ↦ (α : ℂ) * (ζ x + L (Complex.exp (ζ x))))
        ((1 + Complex.exp (ζ w) * deriv L (Complex.exp (ζ w))) * w⁻¹) w :=
      (((hd_ζ.add (hd_L.comp w hd_ζ.cexp)).const_mul (α : ℂ)).congr_deriv
        (by field_simp [hαC, hw_ne]))
    have hd_Φ : HasDerivAt Φ (h (Complex.exp (ζ w))) w := by
      refine (hd_inner.cexp.const_mul (Complex.exp (-(θ₀ : ℂ) * I))).congr_deriv ?_
      dsimp only [h, L]
      rw [bazilevicTransform_eq_exp_mul_one_add hf hζw_ball, ← mul_assoc, ← Complex.exp_add]
      have hexp_log :
          -(θ₀ : ℂ) * I + (α : ℂ) * (ζ w + bazilevicLog f (Complex.exp (ζ w))) =
            Complex.log w + (α : ℂ) * bazilevicLog f (Complex.exp (ζ w)) := by
        dsimp only [ζ]; field_simp [hαC]; ring
      rw [hexp_log, Complex.exp_add, Complex.exp_log hw_ne]; field_simp [hw_ne]
    rw [hd_Φ.deriv]
    exact hf.isNormalizedCaratheodory_bazilevicTransform.re_pos hζw_ball
  have hw_eq : w₁ = w₂ := by
    by_contra hw_ne
    have hpos := Complex.re_div_sub_pos_of_convex_of_deriv_re_pos hU_conv hΦ_re hw₁_U hw₂_U hw_ne
    rw [hΦ_eq, sub_self, zero_div, zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hζ_eq : ζ₁ = ζ₂ := by rw [← hζ_w₁, hw_eq, hζ_w₂]
  rw [← hζ₁_exp, hζ_eq, hζ₂_exp]

/-- For `0 < α` and `hf : IsBazilevic α f`, `bazilevicLog f z` admits the convergent power series
`∑' n : ℕ, 2 * logCoeff f n * z ^ n` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBazilevic.hasSum_bazilevicLog {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ}
    (hf : IsBazilevic α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ 2 * logCoeff f n * z ^ n) (bazilevicLog f z) := by
  obtain ⟨L_half, hdiff, h0, hexp, hsum⟩ := (hf.isSchlicht hα).exists_holomorphic_half_log_dslope
  have hspec : bazilevicLog f z = 2 * L_half z :=
    bazilevicLog_eq_of_spec ((differentiableOn_const (2 : ℂ)).mul hdiff) (by simp [h0]) hexp hz
  rw [hspec]
  simpa only [mul_assoc] using (hsum z hz).mul_left (2 : ℂ)

/-- Shifted index form (`n + 1` for `n : ℕ`) of the global logarithmic power series for
`bazilevicLog f` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBazilevic.hasSum_bazilevicLog_succ {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ}
    (hf : IsBazilevic α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ 2 * logCoeff f (n + 1) * z ^ (n + 1)) (bazilevicLog f z) := by
  refine (hasSum_nat_add_iff (f := fun n : ℕ ↦ 2 * logCoeff f n * z ^ n) 1).mpr ?_
  simpa [hf.isNormalizedAnalytic.logCoeff_zero] using hf.hasSum_bazilevicLog hα hz

end Papers.arxiv_2504_09928
