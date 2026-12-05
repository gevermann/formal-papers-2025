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

public import PaperLib.Analysis.Complex.PositiveRealPart
public import Papers.arxiv_2504_09928.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Carathéodory Integral Realization of `IsBazilevic α`

Formalizes the Carathéodory integral realization for the Bazilevic class `IsBazilevic α` (`0 < α`)
on `Metric.ball (0 : ℂ) 1`:
$$Q(z) = \alpha \int_0^1 u^{\alpha - 1} h(u z)\,du, \qquad
  f(z) = z \bigl(Q(z)\bigr)^{1/\alpha},$$
verifying holomorphy, strict positivity of $\mathrm{Re}\, Q(z)$, the differential equation
$Q(z) + \frac{z}{\alpha} Q'(z) = h(z)$, membership `IsBazilevic α (bazilevicRealize α h)`, the
Carathéodory transform identity `bazilevicTransform α (bazilevicRealize α h) z = h z`, and explicit
formulas for the initial Taylor coefficients $a_2$ and $a_3$, all proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2504_09928.bazilevicAuxIntegral`: the auxiliary integral $Q(z)$.
- `Papers.arxiv_2504_09928.re_bazilevicAuxIntegral_pos`,
  `Papers.arxiv_2504_09928.differentiableOn_bazilevicAuxIntegral`,
  `Papers.arxiv_2504_09928.bazilevicAuxIntegral_ode`: holomorphy, positive real part, and ODE.
- `Papers.arxiv_2504_09928.bazilevicRealize`: the Bazilevic integral realization $f(z)$.
- `Papers.arxiv_2504_09928.isBazilevic_bazilevicRealize`,
  `Papers.arxiv_2504_09928.bazilevicTransform_bazilevicRealize`,
  `Papers.arxiv_2504_09928.coeff_two_bazilevicRealize`,
  `Papers.arxiv_2504_09928.coeff_three_bazilevicRealize`.

## Source correspondence

Anchored to `arXiv:2504.09928v1` (`main.tex`, lines 167–178):
- Differential equation `\label{eq6}` (`main.tex`, lines 168–172): `bazilevicAuxIntegral_ode`,
  `bazilevicTransform_bazilevicRealize`.
- Integral representation `\label{eq7}` and Taylor coefficient formulas (`main.tex`,
  lines 174–178): `bazilevicRealize`, `isBazilevic_bazilevicRealize`,
  `coeff_two_bazilevicRealize`, `coeff_three_bazilevicRealize`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_09928

open Complex Metric Set Filter Topology MeasureTheory
open scoped Interval

/-! ### Auxiliary integral `bazilevicAuxIntegral` and differential equation -/

section AuxIntegral

/-- Auxiliary integral `Q(z) = α * ∫ u in (0 : ℝ)..1, u ^ (α - 1) * h (u * z)` used to
integrate the Bazilevic ODE `(f(z)/z)^(α - 1) f'(z) = h(z)`. -/
noncomputable def bazilevicAuxIntegral (α : ℝ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  (α : ℂ) * ∫ u in (0 : ℝ)..1, ((u ^ (α - 1) : ℝ) : ℂ) * h ((u : ℂ) * z)

/-- Definitional formula for `bazilevicAuxIntegral α h` as a function `ℂ → ℂ`. -/
theorem bazilevicAuxIntegral_def (α : ℝ) (h : ℂ → ℂ) :
    bazilevicAuxIntegral α h = fun z ↦
      (α : ℂ) * ∫ u in (0 : ℝ)..1, ((u ^ (α - 1) : ℝ) : ℂ) * h ((u : ℂ) * z) := by
  funext z
  rw [bazilevicAuxIntegral]

/-- Pointwise evaluation formula for `bazilevicAuxIntegral`. -/
@[simp, grind =]
theorem bazilevicAuxIntegral_apply (α : ℝ) (h : ℂ → ℂ) (z : ℂ) :
    bazilevicAuxIntegral α h z =
      (α : ℂ) * ∫ u in (0 : ℝ)..1, ((u ^ (α - 1) : ℝ) : ℂ) * h ((u : ℂ) * z) := by
  rw [bazilevicAuxIntegral]

private lemma differentiableOn_caratheodory {h : ℂ → ℂ} (hh : IsNormalizedCaratheodory h) :
    DifferentiableOn ℂ h (Metric.ball 0 1) :=
  (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hh).1).1

private lemma map_zero_caratheodory {h : ℂ → ℂ} (hh : IsNormalizedCaratheodory h) : h 0 = 1 :=
  (isNormalizedCaratheodory_iff.mp hh).2

private lemma ofReal_mul_mem_ball {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
  calc
    u * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu1 (norm_nonneg z)
    _ < 1 := by simpa using mem_ball_zero_iff.mp hz

private lemma continuousOn_ofReal_mul_comp {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ContinuousOn (fun u : ℝ ↦ F ((u : ℂ) * z)) (Icc 0 1) :=
  hF.continuousOn.comp
    (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
    fun _ hu ↦ ofReal_mul_mem_ball hu.1 hu.2 hz

private lemma integrableOn_bazilevicAuxIntegrand {α : ℝ} (hα : 0 < α) {h : ℂ → ℂ}
    (hh : IsNormalizedCaratheodory h) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    IntegrableOn (fun u : ℝ ↦ ((u ^ (α - 1) : ℝ) : ℂ) * h ((u : ℂ) * z))
      (Ioc 0 1) volume := by
  have hcont_h : ContinuousOn (fun u : ℝ ↦ h ((u : ℂ) * z)) (Icc 0 1) :=
    continuousOn_ofReal_mul_comp (differentiableOn_caratheodory hh) hz
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_h
  have hcont_rpow : ContinuousOn (fun u : ℝ ↦ ((u ^ (α - 1) : ℝ) : ℂ)) (Ioc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun u (hu : u ∈ Ioc 0 1) ↦ Or.inl hu.1.ne')
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ ((u ^ (α - 1) : ℝ) : ℂ) * h ((u : ℂ) * z)) (volume.restrict (Ioc 0 1)) :=
    (hcont_rpow.mul (hcont_h.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
  have hrpow_int : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * C) (Ioc 0 1) volume := by
    have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1)) (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1))
    exact h1.mul_const C
  refine hrpow_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)]
  exact mul_le_mul_of_nonneg_left (hC u (Ioc_subset_Icc_self hu))
    (Real.rpow_nonneg hu.1.le _)

private lemma intervalIntegrable_bazilevicAuxIntegrand {α : ℝ} (hα : 0 < α) {h : ℂ → ℂ}
    (hh : IsNormalizedCaratheodory h) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    IntervalIntegrable (fun u : ℝ ↦ ((u ^ (α - 1) : ℝ) : ℂ) * h ((u : ℂ) * z))
      volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (integrableOn_bazilevicAuxIntegrand hα hh hz)

/-- Evaluation at `0` of `bazilevicAuxIntegral`: `Q 0 = 1`. -/
theorem bazilevicAuxIntegral_zero {α : ℝ} (hα : 0 < α) {h : ℂ → ℂ}
    (hh : IsNormalizedCaratheodory h) : bazilevicAuxIntegral α h 0 = 1 := by
  rw [bazilevicAuxIntegral_apply]
  simp only [mul_zero, map_zero_caratheodory hh, mul_one, intervalIntegral.integral_ofReal]
  rw [integral_rpow (Or.inl (by linarith : -1 < α - 1)), sub_add_cancel,
    Real.one_rpow, Real.zero_rpow hα.ne', sub_zero, Complex.ofReal_div, Complex.ofReal_one,
    mul_one_div, div_self (ofReal_ne_zero.mpr hα.ne')]

/-- Strict positivity of the real part of `bazilevicAuxIntegral` on `Metric.ball (0 : ℂ) 1`. -/
theorem re_bazilevicAuxIntegral_pos {α : ℝ} (hα : 0 < α) {h : ℂ → ℂ}
    (hh : IsNormalizedCaratheodory h) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (bazilevicAuxIntegral α h z).re := by
  rw [bazilevicAuxIntegral_apply, Complex.re_ofReal_mul]
  refine mul_pos hα ?_
  have hint_c := intervalIntegrable_bazilevicAuxIntegrand hα hh hz
  have hint_re : IntervalIntegrable
      (fun u : ℝ ↦ u ^ (α - 1) * (h ((u : ℂ) * z)).re) volume 0 1 := by
    have hclm := Complex.reCLM.integrable_comp (integrableOn_bazilevicAuxIntegrand hα hh hz)
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_
    simpa [IntegrableOn, Function.comp_def, Complex.re_ofReal_mul] using hclm
  have hre_eq : (∫ u in (0 : ℝ)..1, ((u ^ (α - 1) : ℝ) : ℂ) * h ((u : ℂ) * z)).re =
      ∫ u in (0 : ℝ)..1, u ^ (α - 1) * (h ((u : ℂ) * z)).re := by
    simpa [Function.comp_def, Complex.re_ofReal_mul] using
      (Complex.reCLM.intervalIntegral_comp_comm hint_c).symm
  rw [hre_eq]
  have hint1 : IntervalIntegrable
      (fun u : ℝ ↦ u ^ (α - 1) * (h ((u : ℂ) * z)).re) volume 0 (1 / 2) :=
    hint_re.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ u ^ (α - 1) * (h ((u : ℂ) * z)).re) volume (1 / 2) 1 :=
    hint_re.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hnonneg1 : 0 ≤ ∫ u in (0 : ℝ)..(1 / 2), u ^ (α - 1) * (h ((u : ℂ) * z)).re := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦ ?_
    have huz : (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 :=
      ofReal_mul_mem_ball hu.1 (hu.2.trans (by norm_num)) hz
    exact mul_nonneg (Real.rpow_nonneg hu.1 _) (hh.re_pos huz).le
  have hpos2 : 0 < ∫ u in (1 / 2 : ℝ)..1, u ^ (α - 1) * (h ((u : ℂ) * z)).re := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hint2 (fun u hu ↦ ?_) (by norm_num)
    have huz : (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 :=
      ofReal_mul_mem_ball (by linarith [hu.1]) hu.2.le hz
    exact mul_pos (Real.rpow_pos_of_pos (by linarith [hu.1]) _) (hh.re_pos huz)
  linarith

private lemma hasDerivAt_bazilevicAuxIntegral {α : ℝ} (hα : 0 < α) {h : ℂ → ℂ}
    (hh : IsNormalizedCaratheodory h) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (bazilevicAuxIntegral α h)
      ((α : ℂ) * ∫ u in (0 : ℝ)..1, ((u ^ α : ℝ) : ℂ) * deriv h ((u : ℂ) * z₀)) z₀ := by
  let r : ℝ := (‖z₀‖ + 1) / 2
  let δ : ℝ := (1 - ‖z₀‖) / 2
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hball_sub : ∀ z ∈ Metric.ball z₀ δ, z ∈ Metric.closedBall (0 : ℂ) r := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    have hzd : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    calc
      ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ δ + ‖z₀‖ := by linarith
      _ = r := by dsimp [δ, r]; ring
  have hderiv_cont : ContinuousOn (deriv h) (Metric.closedBall (0 : ℂ) r) :=
    ((differentiableOn_caratheodory hh).deriv isOpen_ball).continuousOn.mono
      (closedBall_subset_ball hr_lt)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hderiv_cont
  have hM_nonneg : 0 ≤ M := by
    have h0r : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff, norm_zero]
      dsimp [r]
      linarith [norm_nonneg z₀]
    exact (norm_nonneg _).trans (hM 0 h0r)
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let F : ℂ → ℝ → ℂ := fun z u ↦ ((u ^ (α - 1) : ℝ) : ℂ) * h ((u : ℂ) * z)
  let F' : ℂ → ℝ → ℂ := fun z u ↦ ((u ^ α : ℝ) : ℂ) * deriv h ((u : ℂ) * z)
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ := by
    filter_upwards [Metric.ball_mem_nhds z₀ hδ_pos] with z hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball hr_lt (hball_sub z hz)
    have hcont_rpow : ContinuousOn (fun u : ℝ ↦ ((u ^ (α - 1) : ℝ) : ℂ)) (Ioc 0 1) :=
      Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun u (hu : u ∈ Ioc 0 1) ↦ Or.inl hu.1.ne')
    have hcont_h : ContinuousOn (fun u : ℝ ↦ h ((u : ℂ) * z)) (Ioc 0 1) :=
      (continuousOn_ofReal_mul_comp (differentiableOn_caratheodory hh) hz1).mono
        Ioc_subset_Icc_self
    exact (hcont_rpow.mul hcont_h).aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable (F z₀) μ := integrableOn_bazilevicAuxIntegrand hα hh hz₀
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ := by
    have hcont_rpow : ContinuousOn (fun u : ℝ ↦ ((u ^ α : ℝ) : ℂ)) (Ioc 0 1) :=
      Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun u (hu : u ∈ Ioc 0 1) ↦ Or.inl hu.1.ne')
    have hcont_dh : ContinuousOn (fun u : ℝ ↦ deriv h ((u : ℂ) * z₀)) (Ioc 0 1) :=
      (continuousOn_ofReal_mul_comp
        ((differentiableOn_caratheodory hh).deriv isOpen_ball) hz₀).mono Ioc_subset_Icc_self
    exact (hcont_rpow.mul hcont_dh).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ u ∂μ, ∀ z ∈ Metric.ball z₀ δ, ‖F' z u‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu z hz
    have huz_norm : ‖(u : ℂ) * z‖ ≤ r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) hu.2).trans
        (mem_closedBall_zero_iff.mp (hball_sub z hz))
    have huα_le : u ^ α ≤ 1 := Real.rpow_le_one hu.1.le hu.2 hα.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)]
    calc
      u ^ α * ‖deriv h ((u : ℂ) * z)‖ ≤ 1 * M :=
        mul_le_mul huα_le (hM _ (mem_closedBall_zero_iff.mpr huz_norm)) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hbound_int : Integrable (fun _ : ℝ ↦ M) μ :=
    integrableOn_const (by simp)
  have h_diff : ∀ᵐ u ∂μ, ∀ z ∈ Metric.ball z₀ δ, HasDerivAt (F · u) (F' z u) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu z hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball hr_lt (hball_sub z hz)
    have huz1 : (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := ofReal_mul_mem_ball hu.1.le hu.2 hz1
    have hd_h : HasDerivAt h (deriv h ((u : ℂ) * z)) ((u : ℂ) * z) :=
      ((differentiableOn_caratheodory hh).differentiableAt (isOpen_ball.mem_nhds huz1)).hasDerivAt
    have hd_mul : HasDerivAt (fun w : ℂ ↦ (u : ℂ) * w) (u : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (u : ℂ)
    have hd_comp : HasDerivAt (fun w : ℂ ↦ h ((u : ℂ) * w))
        (deriv h ((u : ℂ) * z) * (u : ℂ)) z := hd_h.comp z hd_mul
    have hu_pow : u ^ (α - 1) * u = u ^ α := by
      rw [← Real.rpow_add_one hu.1.ne', sub_add_cancel]
    have hd_F : HasDerivAt (F · u)
        (((u ^ (α - 1) : ℝ) : ℂ) * (deriv h ((u : ℂ) * z) * (u : ℂ))) z :=
      hd_comp.const_mul ((u ^ (α - 1) : ℝ) : ℂ)
    refine hd_F.congr_deriv ?_
    calc
      ((u ^ (α - 1) : ℝ) : ℂ) * (deriv h ((u : ℂ) * z) * (u : ℂ))
          = (((u ^ (α - 1) * u : ℝ) : ℂ)) * deriv h ((u : ℂ) * z) := by push_cast; ring
      _ = F' z u := by rw [hu_pow]
  have hkey := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hδ_pos)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  rw [bazilevicAuxIntegral_def]
  convert hkey.const_mul (α : ℂ) using 2
  · simp [F, μ, intervalIntegral.integral_of_le zero_le_one]
  · simp [F', μ, intervalIntegral.integral_of_le zero_le_one]

/-- Holomorphy of `bazilevicAuxIntegral α h` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_bazilevicAuxIntegral {α : ℝ} (hα : 0 < α) {h : ℂ → ℂ}
    (hh : IsNormalizedCaratheodory h) :
    DifferentiableOn ℂ (bazilevicAuxIntegral α h) (Metric.ball 0 1) :=
  fun _ hz ↦ (hasDerivAt_bazilevicAuxIntegral hα hh hz).differentiableAt.differentiableWithinAt

/-- Fundamental ODE satisfied by `bazilevicAuxIntegral α h` on `Metric.ball (0 : ℂ) 1`:
`Q z + (z / α) * Q' z = h z`. -/
theorem bazilevicAuxIntegral_ode {α : ℝ} (hα : 0 < α) {h : ℂ → ℂ}
    (hh : IsNormalizedCaratheodory h) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bazilevicAuxIntegral α h z + (z / (α : ℂ)) * deriv (bazilevicAuxIntegral α h) z = h z := by
  have hder := (hasDerivAt_bazilevicAuxIntegral hα hh hz).deriv
  have hαC : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα.ne'
  rw [bazilevicAuxIntegral_apply, hder]
  have hmul1 :
      (α : ℂ) * ∫ u in (0 : ℝ)..1, ((u ^ (α - 1) : ℝ) : ℂ) * h ((u : ℂ) * z) =
        ∫ u in (0 : ℝ)..1, ((α * u ^ (α - 1) : ℝ) : ℂ) * h ((u : ℂ) * z) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    push_cast
    ring
  have hmul2 :
      (z / (α : ℂ)) *
          ((α : ℂ) * ∫ u in (0 : ℝ)..1, ((u ^ α : ℝ) : ℂ) * deriv h ((u : ℂ) * z)) =
        ∫ u in (0 : ℝ)..1, ((u ^ α : ℝ) : ℂ) * (z * deriv h ((u : ℂ) * z)) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hαC, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  have hint1 : IntervalIntegrable
      (fun u : ℝ ↦ ((α * u ^ (α - 1) : ℝ) : ℂ) * h ((u : ℂ) * z)) volume 0 1 := by
    have heq :
        (fun u : ℝ ↦ ((α * u ^ (α - 1) : ℝ) : ℂ) * h ((u : ℂ) * z)) =
          fun u : ℝ ↦ (α : ℂ) * (((u ^ (α - 1) : ℝ) : ℂ) * h ((u : ℂ) * z)) := by
      ext u
      push_cast
      ring
    rw [heq]
    exact (intervalIntegrable_bazilevicAuxIntegrand hα hh hz).const_mul (α : ℂ)
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ ((u ^ α : ℝ) : ℂ) * (z * deriv h ((u : ℂ) * z))) volume 0 1 := by
    have hcont_rpow : ContinuousOn (fun u : ℝ ↦ ((u ^ α : ℝ) : ℂ)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.le)
    have hcont_dh : ContinuousOn (fun u : ℝ ↦ z * deriv h ((u : ℂ) * z)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul
        (continuousOn_ofReal_mul_comp ((differentiableOn_caratheodory hh).deriv isOpen_ball) hz)
    exact (hcont_rpow.mul hcont_dh).intervalIntegrable
  rw [hmul1, hmul2, ← intervalIntegral.integral_add hint1 hint2]
  let G : ℝ → ℂ := fun u ↦ ((u ^ α : ℝ) : ℂ) * h ((u : ℂ) * z)
  let G' : ℝ → ℂ := fun u ↦
    ((α * u ^ (α - 1) : ℝ) : ℂ) * h ((u : ℂ) * z) +
      ((u ^ α : ℝ) : ℂ) * (z * deriv h ((u : ℂ) * z))
  have hG_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' u) u := fun u hu ↦ by
    have hu_pos : 0 < u := hu.1
    have huz : (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := ofReal_mul_mem_ball hu.1.le hu.2.le hz
    have hd_rpow : HasDerivAt (fun x : ℝ ↦ ((x ^ α : ℝ) : ℂ))
        ((α * u ^ (α - 1) : ℝ) : ℂ) u :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
        (Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne'))
    have hd_lin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * z) z u := by
      simpa using (hasDerivAt_id u).ofReal_comp.mul_const z
    have hd_h : HasDerivAt h (deriv h ((u : ℂ) * z)) ((u : ℂ) * z) :=
      ((differentiableOn_caratheodory hh).differentiableAt (isOpen_ball.mem_nhds huz)).hasDerivAt
    have hd_comp : HasDerivAt (fun x : ℝ ↦ h ((x : ℂ) * z)) (z * deriv h ((u : ℂ) * z)) u :=
      (hd_h.scomp u hd_lin).congr_deriv (by rw [smul_eq_mul])
    exact hd_rpow.mul hd_comp
  have ha : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht1 : Tendsto (fun u : ℝ ↦ ((u ^ α : ℝ) : ℂ)) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun u : ℝ ↦ u ^ α) 0 :=
        Real.continuousAt_rpow_const 0 α (Or.inr hα.le)
      have h0 : ((0 : ℝ) ^ α : ℝ) = 0 := Real.zero_rpow hα.ne'
      have ht := (Complex.continuous_ofReal.continuousAt.comp hc).tendsto
      dsimp only [Function.comp_def] at ht
      simpa [h0] using ht
    have ht2 : Tendsto (fun u : ℝ ↦ h ((u : ℂ) * z)) (𝓝 0) (𝓝 (h 0)) := by
      have h0 : (0 : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by simp
      have hc_h : ContinuousAt h ((0 : ℂ) * z) :=
        ((differentiableOn_caratheodory hh).differentiableAt (isOpen_ball.mem_nhds h0)).continuousAt
      have hc_m : ContinuousAt (fun u : ℝ ↦ (u : ℂ) * z) 0 :=
        Complex.continuous_ofReal.continuousAt.mul continuousAt_const
      have ht := (ContinuousAt.comp (g := h) (f := fun u : ℝ ↦ (u : ℂ) * z) hc_h hc_m).tendsto
      simpa [Function.comp_def] using ht
    simpa [G] using (ht1.mul ht2).mono_left nhdsWithin_le_nhds
  have hb : Tendsto G (𝓝[<] (1 : ℝ)) (𝓝 (h z)) := by
    have ht1 : Tendsto (fun u : ℝ ↦ ((u ^ α : ℝ) : ℂ)) (𝓝 1) (𝓝 1) := by
      have hc : ContinuousAt (fun u : ℝ ↦ u ^ α) 1 :=
        Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)
      have ht := (Complex.continuous_ofReal.continuousAt.comp hc).tendsto
      dsimp only [Function.comp_def] at ht
      simpa using ht
    have ht2 : Tendsto (fun u : ℝ ↦ h ((u : ℂ) * z)) (𝓝 1) (𝓝 (h z)) := by
      have h1 : (1 : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
      have hc_h : ContinuousAt h ((1 : ℂ) * z) :=
        ((differentiableOn_caratheodory hh).differentiableAt (isOpen_ball.mem_nhds h1)).continuousAt
      have hc_m : ContinuousAt (fun u : ℝ ↦ (u : ℂ) * z) 1 :=
        Complex.continuous_ofReal.continuousAt.mul continuousAt_const
      have ht := (ContinuousAt.comp (g := h) (f := fun u : ℝ ↦ (u : ℂ) * z) hc_h hc_m).tendsto
      simpa [Function.comp_def] using ht
    simpa [G] using (ht1.mul ht2).mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hG_deriv
    (hint1.add hint2) ha hb
  simpa [G'] using hftc

end AuxIntegral

/-! ### Integral realization `bazilevicRealize` and Taylor coefficients -/

section BazilevicRealize

/-- The Bazilevic integral realization `f(z) = z * (bazilevicAuxIntegral α h z) ^ (1 / α)`
associated to a parameter `α : ℝ` and normalized Carathéodory function `h : ℂ → ℂ`. -/
noncomputable def bazilevicRealize (α : ℝ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * (bazilevicAuxIntegral α h z) ^ ((1 / α : ℝ) : ℂ)

/-- Definitional formula for `bazilevicRealize α h` as a function `ℂ → ℂ`. -/
theorem bazilevicRealize_def (α : ℝ) (h : ℂ → ℂ) :
    bazilevicRealize α h = fun z ↦ z * (bazilevicAuxIntegral α h z) ^ ((1 / α : ℝ) : ℂ) := by
  funext z
  rw [bazilevicRealize]

/-- Pointwise evaluation formula for `bazilevicRealize`. -/
@[simp, grind =]
theorem bazilevicRealize_apply (α : ℝ) (h : ℂ → ℂ) (z : ℂ) :
    bazilevicRealize α h z = z * (bazilevicAuxIntegral α h z) ^ ((1 / α : ℝ) : ℂ) := by
  rw [bazilevicRealize]

private lemma bazilevicRealize_branch_spec {α : ℝ} (hα : 0 < α) {h : ℂ → ℂ}
    (hh : IsNormalizedCaratheodory h) :
    let Q := bazilevicAuxIntegral α h
    let L : ℂ → ℂ := fun z ↦ ((1 / α : ℝ) : ℂ) * Complex.log (Q z)
    IsNormalizedAnalytic (bazilevicRealize α h) ∧
      DifferentiableOn ℂ L (Metric.ball 0 1) ∧ L 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L z) = dslope (bazilevicRealize α h) 0 z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.exp (((α - 1 : ℝ) : ℂ) * L z) * deriv (bazilevicRealize α h) z = h z := by
  intro Q L
  have hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 1) :=
    differentiableOn_bazilevicAuxIntegral hα hh
  have hQ0 : Q 0 = 1 := bazilevicAuxIntegral_zero hα hh
  have hQ_slit : ∀ z ∈ Metric.ball (0 : ℂ) 1, Q z ∈ Complex.slitPlane := fun z hz ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (re_bazilevicAuxIntegral_pos hα hh hz))
  have hQ_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, Q z ≠ 0 := fun z hz ↦
    Complex.slitPlane_ne_zero (hQ_slit z hz)
  have hL_hasDeriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt L (((1 / α : ℝ) : ℂ) * (deriv Q z / Q z)) z := fun z hz ↦
    ((hQ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.clog
      (hQ_slit z hz)).const_mul ((1 / α : ℝ) : ℂ)
  have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1) := fun _ hz ↦
    (hL_hasDeriv _ hz).differentiableAt.differentiableWithinAt
  have hL0 : L 0 = 0 := by dsimp [L]; rw [hQ0, Complex.log_one, mul_zero]
  have hf_eq : Set.EqOn (bazilevicRealize α h) (fun z ↦ z * Complex.exp (L z))
      (Metric.ball 0 1) := fun z hz ↦ by
    rw [bazilevicRealize_apply, Complex.cpow_def_of_ne_zero (hQ_ne z hz)]
    congr 2
    dsimp [L]
    ring
  have hf_diff : DifferentiableOn ℂ (bazilevicRealize α h) (Metric.ball 0 1) :=
    (differentiableOn_id.mul hL_diff.cexp).congr hf_eq
  have hf0 : bazilevicRealize α h 0 = 0 := by rw [bazilevicRealize_apply, zero_mul]
  have hαC : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα.ne'
  have hf_hasDeriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (bazilevicRealize α h)
        (Complex.exp (L z) * (1 + (z / (α : ℂ)) * (deriv Q z / Q z))) z := fun z hz ↦ by
    have hprod := (hasDerivAt_id' z).fun_mul
      ((Complex.hasDerivAt_exp (L z)).comp z (hL_hasDeriv z hz))
    have hcongr := hprod.congr_of_eventuallyEq
      (hf_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))
    refine hcongr.congr_deriv ?_
    dsimp only [Function.comp_def]
    push_cast
    ring
  have hf'0 : deriv (bazilevicRealize α h) 0 = 1 := by
    have h := (hf_hasDeriv 0 (mem_ball_self one_pos)).deriv
    simpa [hL0] using h
  have hfA : IsNormalizedAnalytic (bazilevicRealize α h) :=
    isNormalizedAnalytic_iff.mpr ⟨hf_diff, hf0, hf'0⟩
  refine ⟨hfA, hL_diff, hL0, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hz0 : z = 0
    · subst hz0; rw [hL0, Complex.exp_zero, hfA.dslope_zero]
    · rw [hfA.dslope_eq_div hz0, hf_eq hz, mul_div_cancel_left₀ _ hz0]
  · rw [(hf_hasDeriv z hz).deriv, ← mul_assoc, ← Complex.exp_add]
    have hexp_eq : Complex.exp (((α - 1 : ℝ) : ℂ) * L z + L z) = Q z := by
      have hmul : ((α - 1 : ℝ) : ℂ) * L z + L z = Complex.log (Q z) := by
        dsimp [L]
        push_cast
        field_simp [hαC]
        ring
      rw [hmul, Complex.exp_log (hQ_ne z hz)]
    rw [hexp_eq]
    have hcalc : Q z * (1 + z / (α : ℂ) * (deriv Q z / Q z)) =
        Q z + (z / (α : ℂ)) * deriv Q z := by
      field_simp [hQ_ne z hz]
    rw [hcalc]
    exact bazilevicAuxIntegral_ode hα hh hz

/-- For `0 < α` and `h ∈ IsNormalizedCaratheodory`, `bazilevicRealize α h` belongs to
`IsBazilevic α`. -/
theorem isBazilevic_bazilevicRealize {α : ℝ} (hα : 0 < α) {h : ℂ → ℂ}
    (hh : IsNormalizedCaratheodory h) : IsBazilevic α (bazilevicRealize α h) := by
  obtain ⟨hfA, hL_diff, hL0, hL_exp, h_ode⟩ := bazilevicRealize_branch_spec hα hh
  rw [isBazilevic_iff]
  refine ⟨hfA, _, hL_diff, hL0, hL_exp, fun z hz ↦ ?_⟩
  rw [h_ode z hz]
  exact hh.re_pos hz

/-- On `Metric.ball (0 : ℂ) 1`, the Carathéodory transform of `bazilevicRealize α h` recovers
`h`. -/
theorem bazilevicTransform_bazilevicRealize {α : ℝ} (hα : 0 < α) {h : ℂ → ℂ}
    (hh : IsNormalizedCaratheodory h) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bazilevicTransform α (bazilevicRealize α h) z = h z := by
  obtain ⟨_, hL_diff, hL0, hL_exp, h_ode⟩ := bazilevicRealize_branch_spec hα hh
  rw [bazilevicTransform_eq_of_log α hL_diff hL0 hL_exp hz]
  exact h_ode z hz

/-- Second Taylor coefficient of `bazilevicRealize α h` at `0`:
`a₂ = h'(0) / (α + 1)`. -/
theorem coeff_two_bazilevicRealize {α : ℝ} (hα : 0 < α) {h : ℂ → ℂ}
    (hh : IsNormalizedCaratheodory h) :
    iteratedDeriv 2 (bazilevicRealize α h) 0 / 2 = deriv h 0 / ((α + 1 : ℝ) : ℂ) := by
  have hf := isBazilevic_bazilevicRealize hα hh
  have hev : bazilevicTransform α (bazilevicRealize α h) =ᶠ[𝓝 (0 : ℂ)] h :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      fun _ hz ↦ bazilevicTransform_bazilevicRealize hα hh hz
  have hd1 := hev.deriv_eq
  rw [hf.deriv_bazilevicTransform_zero] at hd1
  have hα1 : ((α + 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  push_cast at hd1 hα1 ⊢
  exact eq_div_of_mul_eq hα1 (by linear_combination hd1)

/-- Third Taylor coefficient of `bazilevicRealize α h` at `0`:
`a₃ = (h''(0) / 2) / (α + 2) - ((α - 1) / (2 * (α + 1) ^ 2)) * h'(0) ^ 2`. -/
theorem coeff_three_bazilevicRealize {α : ℝ} (hα : 0 < α) {h : ℂ → ℂ}
    (hh : IsNormalizedCaratheodory h) :
    iteratedDeriv 3 (bazilevicRealize α h) 0 / 6 =
      (iteratedDeriv 2 h 0 / 2) / ((α + 2 : ℝ) : ℂ) -
        (((α - 1) / (2 * (α + 1) ^ 2) : ℝ) : ℂ) * deriv h 0 ^ 2 := by
  have hf := isBazilevic_bazilevicRealize hα hh
  have ha2 := coeff_two_bazilevicRealize hα hh
  have hev : bazilevicTransform α (bazilevicRealize α h) =ᶠ[𝓝 (0 : ℂ)] h :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      fun _ hz ↦ bazilevicTransform_bazilevicRealize hα hh hz
  have hd2 := congrArg (· / 2) (hev.iteratedDeriv_eq 2)
  rw [hf.iteratedDeriv_two_bazilevicTransform_zero_div_two, ha2] at hd2
  have hα1 : ((α + 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hα2 : ((α + 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  push_cast at hd2 hα1 hα2 ⊢
  field_simp [hα1, hα2] at hd2 ⊢
  linear_combination hd2

end BazilevicRealize

end Papers.arxiv_2504_09928
