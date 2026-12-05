/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Melbourne, Michael Roysdon, Colin
   Tang, Tomasz Tkocz, "From simplex slicing to sharp reverse Hölder inequalities",
   arXiv:2505.00944v2, https://arxiv.org/abs/2505.00944v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.IsotropicConvex.LogConcaveDensity
public import Papers.arxiv_2505_00944.LogConcaveMoments
public import Papers.arxiv_2505_00944.TwoSidedExpParams
public import Papers.arxiv_2505_00944.TwoSidedExpSign
import Mathlib.Analysis.Convex.Function
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Fradelizi's Convex Expectation Upper Bound (`cor:Fra`)

This module proves Corollary `cor:Fra` (recovering the upper bound `(6)` of Fradelizi 1999) from
Lemma `lm:reduction` (`\eqref{eq:sup-two-slopes}`): for every convex function `φ : ℝ → ℝ` and every
centered log-concave probability density `f : ℝ → ℝ` continuous at `0` (or evaluated via its
canonical open-support representative `openSupportDensity f`),
`∫ x, φ x * f x ≤ ∫ x, φ x * (f 0 * Real.exp (-2 * f 0 * |x|))`.

## Main declarations

- **Origin density dominance**: `origin_le_twoSidedExp_zero`.
- **Two-sided vs. symmetric exponential bound**: `integral_convex_twoSidedExp_le_symmetric`.
- **Symmetric exponential scaling bound**: `integral_convex_symmetricExp_mono`.
- **Fradelizi's convex bound (`cor:Fra`)**: `integral_convex_le_symmetricExp_origin`,
  `integral_convex_le_symmetricExp_openSupport`.

## Source correspondence

- `simplex-slicing.tex`, Section 2.3 (Corollary `\label{cor:Fra}` at
  lines 501–509).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_00944

private lemma measurable_abs_real_fra : Measurable (abs : ℝ → ℝ) := by fun_prop

/-! ### Section 1: Origin Density Dominance `f(0) ≤ g_{a,b}(0)` -/

/-- For a centered log-concave open-support density `f` matched with `twoSidedExpPDFReal a b`,
`f 0 ≤ twoSidedExpPDFReal a b 0`. -/
theorem origin_le_twoSidedExp_zero {f : ℝ → ℝ} {a b : ℝ}
    (hcent : IsCenteredDensity f) (hlc : IsLogConcaveDensity f) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hIoi : (twoSidedExpMeasure a b).real (Ioi 0) = ∫ x in Ioi 0, f x)
    (habs : ∫ x, |x| ∂twoSidedExpMeasure a b = ∫ x, |x| * f x) :
    openSupportDensity f 0 ≤ twoSidedExpPDFReal a b 0 := by
  have hM_pos : 0 < ∫ x, |x| * f x := density_firstMoment_pos hcent hlc
  have hab_pos : 0 < a + b := twoSidedExpMeasure_pos_sum ha hb hM_pos habs
  let f₀ := openSupportDensity f
  have hf₀_cent := isCenteredDensity_openSupportDensity hcent hlc
  have hf₀_lc := isLogConcaveDensity_openSupportDensity hlc
  have hf₀_ae : f₀ =ᵐ[volume] f := openSupportDensity_ae_eq hlc
  have hIoi₀ : (twoSidedExpMeasure a b).real (Ioi 0) = ∫ x in Ioi 0, f₀ x := by
    rw [hIoi]
    exact (setIntegral_congr_ae measurableSet_Ioi (hf₀_ae.mono fun x hx _ ↦ hx)).symm
  have habs₀ : ∫ x, |x| ∂twoSidedExpMeasure a b = ∫ x, |x| * f₀ x := by
    rw [habs]
    exact (integral_congr_ae (hf₀_ae.mono fun x hx ↦ by simp [hx])).symm
  rcases le_or_gt b a with hba | hab_lt
  · have ha_pos : 0 < a := by linarith
    have hf₀_supp : Function.support f₀ = interior (Function.support f₀) := by
      rw [support_openSupportDensity_eq f, interior_interior]
    have hf₀_cont : ContinuousOn f₀ (Function.support f₀) := by
      rw [support_openSupportDensity_eq f]
      exact continuousOn_openSupportDensity hlc
    have hpat := (twoSidedExp_signPattern_of_ge hf₀_supp
      (convex_support_openSupportDensity hlc) (zero_mem_support_openSupportDensity hcent hlc)
      (openSupportDensity_nonneg hlc) hf₀_cont
      (concaveOn_log_openSupportDensity hlc) hf₀_cent hf₀_lc hb hba ha_pos hIoi₀ habs₀).1
    exact hpat 0 ⟨by linarith, le_rfl⟩
  · have hb_pos : 0 < b := by linarith
    let fR : ℝ → ℝ := fun x ↦ f₀ (-x)
    have hfR_supp : Function.support fR = interior (Function.support fR) := by
      have hmap : Function.support fR = Homeomorph.neg ℝ ⁻¹' Function.support f₀ := rfl
      rw [hmap, ← (Homeomorph.neg ℝ).preimage_interior, support_openSupportDensity_eq f,
        interior_interior]
    have hfR_conv : Convex ℝ (Function.support fR) :=
      (convex_support_openSupportDensity hlc).linear_preimage (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    have hfR_0 : (0 : ℝ) ∈ Function.support fR := by
      simpa [fR] using zero_mem_support_openSupportDensity hcent hlc
    have hfR_nn : ∀ x, 0 ≤ fR x := fun x ↦ openSupportDensity_nonneg hlc (-x)
    have hfR_cont : ContinuousOn fR (Function.support fR) := by
      refine (continuousOn_openSupportDensity hlc).comp continuous_neg.continuousOn ?_
      intro x hx
      have hx' : -x ∈ Function.support f₀ := Function.mem_support.mpr (Function.mem_support.mp hx)
      rwa [support_openSupportDensity_eq f] at hx'
    have hfR_log : ConcaveOn ℝ (Function.support fR) (Real.log ∘ fR) := by
      have h1 : Function.support fR = (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) ⁻¹' Function.support f₀ := by
        ext x; simp [fR]
      have h2 : Real.log ∘ fR = (Real.log ∘ f₀) ∘ (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by ext x; simp [fR]
      rw [h1, h2]
      exact (concaveOn_log_openSupportDensity hlc).comp_linearMap _
    have hfR_cent : IsCenteredDensity fR := isCenteredDensity_comp_neg hf₀_cent
    have hfR_lc : IsLogConcaveDensity fR := isLogConcaveDensity_comp_neg hf₀_lc
    have hIoiR : (twoSidedExpMeasure b a).real (Ioi 0) = ∫ x in Ioi 0, fR x := by
      rw [twoSidedExpMeasure_real_Ioi_swap b a]
      have hsum_g := twoSidedExpMeasure_real_Iio_add_Ioi a b (ha := ha) (hb := hb) (hab := hab_pos)
      have hsum_f := density_Iio_add_Ioi_eq_one hf₀_lc
      have h0 := integral_comp_neg_Ioi (c := (0 : ℝ)) f₀
      simp only [neg_zero] at h0
      rw [setIntegral_congr_set Iio_ae_eq_Iic.symm] at h0
      have hIio : ∫ x in Iio 0, f₀ x = (twoSidedExpMeasure a b).real (Iio 0) := by linarith [hIoi₀]
      rw [show ∫ x in Ioi 0, fR x = ∫ x in Iio 0, f₀ x from h0, hIio]
    have habsR : ∫ x, |x| ∂twoSidedExpMeasure b a = ∫ x, |x| * fR x := by
      have h1 : ∫ x, |x| ∂twoSidedExpMeasure b a = ∫ x, |x| ∂twoSidedExpMeasure a b := by
        rw [← map_neg_twoSidedExpMeasure a b,
          integral_map measurable_neg.aemeasurable measurable_abs_real_fra.aestronglyMeasurable]
        simp_rw [abs_neg]
      have h2 : ∫ x, |x| * fR x = ∫ x, |x| * f₀ x := by
        have h := (Measure.measurePreserving_neg volume).integral_comp
          (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x ↦ |x| * f₀ x)
        simpa [fR, abs_neg] using h
      rw [h1, h2, habs₀]
    have hpatR := (twoSidedExp_signPattern_of_ge hfR_supp hfR_conv hfR_0 hfR_nn hfR_cont hfR_log
      hfR_cent hfR_lc ha hab_lt.le hb_pos hIoiR habsR).1 0 ⟨by linarith, le_rfl⟩
    have hg0 : twoSidedExpPDFReal b a 0 = twoSidedExpPDFReal a b 0 := by
      rw [twoSidedExpPDFReal_of_le hb_pos ha (by linarith),
        twoSidedExpPDFReal_of_lt ha hb_pos (by linarith)]
      congr 1; · ring
      congr 1; ring
    simpa [fR, hg0] using hpatR

/-! ### Section 2: Symmetric Exponential Comparison on `ℝ` -/

private lemma symmetricExpPDF_eq_twoSidedExpPDFReal {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ c * Real.exp (-2 * c * |x|)) =
      twoSidedExpPDFReal (2 * c)⁻¹ (2 * c)⁻¹ := by
  ext x
  have hpos : 0 < (2 * c)⁻¹ := inv_pos.mpr (by positivity)
  have hc0 : c ≠ 0 := hc.ne'
  have h1 : ((2 * c)⁻¹ + (2 * c)⁻¹)⁻¹ = c := by field_simp; ring_nf
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, twoSidedExpPDFReal_of_le hpos hpos.le (by linarith), h1]
    congr 1; field_simp; ring_nf
  · rw [abs_of_neg hx, twoSidedExpPDFReal_of_lt hpos.le hpos (by linarith), h1]
    congr 1; field_simp; ring_nf

private lemma symmetricExpPDF_isCentered {c : ℝ} (hc : 0 < c) :
    IsCenteredDensity (fun x : ℝ ↦ c * Real.exp (-2 * c * |x|)) := by
  rw [symmetricExpPDF_eq_twoSidedExpPDFReal hc]
  have hpos : 0 < (2 * c)⁻¹ := inv_pos.mpr (by positivity)
  exact isCenteredDensity_twoSidedExpPDFReal hpos.le hpos.le (by positivity)

/-- Comparison between a matched two-sided exponential density `g = twoSidedExpPDFReal a b` and its
origin-matched symmetric exponential `g_sym(x) = g(0) * exp(-2 * g(0) * |x|)`: for any convex
`φ : ℝ → ℝ`, `∫ φ(x) g(x) ≤ ∫ φ(x) g_sym(x)`. -/
theorem integral_convex_twoSidedExp_le_symmetric {a b : ℝ} {φ : ℝ → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) (hφ_conv : ConvexOn ℝ univ φ)
    (hInt_g : Integrable (fun x ↦ φ x * twoSidedExpPDFReal a b x))
    (hInt_sym : Integrable (fun x ↦
      φ x * (twoSidedExpPDFReal a b 0 * Real.exp (-2 * twoSidedExpPDFReal a b 0 * |x|)))) :
    ∫ x, φ x * twoSidedExpPDFReal a b x ≤
      ∫ x, φ x * (twoSidedExpPDFReal a b 0 * Real.exp (-2 * twoSidedExpPDFReal a b 0 * |x|)) := by
  let g : ℝ → ℝ := twoSidedExpPDFReal a b
  have hg0_pos : 0 < g 0 := by
    rcases le_or_gt b a with hba | hab_lt
    · have ha_pos : 0 < a := by linarith
      rw [show g 0 = twoSidedExpPDFReal a b 0 from rfl,
        twoSidedExpPDFReal_of_le ha_pos hb (by linarith)]
      positivity
    · have hb_pos : 0 < b := by linarith
      rw [show g 0 = twoSidedExpPDFReal a b 0 from rfl,
        twoSidedExpPDFReal_of_lt ha hb_pos (by linarith)]
      positivity
  let gSym : ℝ → ℝ := fun x ↦ g 0 * Real.exp (-2 * g 0 * |x|)
  let h : ℝ → ℝ := fun x ↦ gSym x - g x
  have hg_cent := isCenteredDensity_twoSidedExpPDFReal ha hb hab
  have hgSym_cent := symmetricExpPDF_isCentered hg0_pos
  have hInt0 : Integrable h volume := hgSym_cent.isProbabilityDensity.integrable.sub
    hg_cent.isProbabilityDensity.integrable
  have hInt1_sym : Integrable (fun x ↦ x * gSym x) volume :=
    hgSym_cent.integrable_smul.congr (ae_of_all volume fun x ↦ by
      dsimp only [gSym, smul_eq_mul]; ring)
  have hInt1_g : Integrable (fun x ↦ x * g x) volume :=
    hg_cent.integrable_smul.congr (ae_of_all volume fun x ↦ by
      dsimp only [g, smul_eq_mul]; ring)
  have hInt1 : Integrable (fun x ↦ x * h x) volume := by
    have heq : (fun x ↦ x * h x) = fun x ↦ x * gSym x - x * g x := by ext x; dsimp only [h]; ring
    rw [heq]; exact hInt1_sym.sub hInt1_g
  have hz0 : ∫ x, h x = 0 := by
    rw [integral_sub hgSym_cent.isProbabilityDensity.integrable
      hg_cent.isProbabilityDensity.integrable,
      hgSym_cent.isProbabilityDensity.integral_eq_one,
      hg_cent.isProbabilityDensity.integral_eq_one, sub_self]
  have hz1 : ∫ x, x * h x = 0 := by
    have heq : (fun x ↦ x * h x) = fun x ↦ x * gSym x - x * g x := by ext x; dsimp only [h]; ring
    have h1 : ∫ x, x * gSym x = 0 := by
      have h0 := hgSym_cent.densityFirstMoment_eq_zero
      rw [InformationTheory.densityFirstMoment_def] at h0
      have heq1 : (fun x : ℝ ↦ x * gSym x) = fun x : ℝ ↦ gSym x • x := by
        ext x; dsimp only [gSym, smul_eq_mul]; ring
      rwa [heq1]
    have h2 : ∫ x, x * g x = 0 := by
      have h0 := hg_cent.densityFirstMoment_eq_zero
      rw [InformationTheory.densityFirstMoment_def] at h0
      have heq2 : (fun x : ℝ ↦ x * g x) = fun x : ℝ ↦ g x • x := by
        ext x; dsimp only [g, smul_eq_mul]; ring
      rwa [heq2]
    rw [heq, integral_sub hInt1_sym hInt1_g, h1, h2, sub_self]
  have hIntφ : Integrable (fun x ↦ φ x * h x) volume := by
    have heq : (fun x ↦ φ x * h x) = fun x ↦ φ x * gSym x - φ x * g x := by
      ext x; dsimp only [h]; ring
    rw [heq]; exact hInt_sym.sub hInt_g
  suffices h0 : 0 ≤ ∫ x, φ x * h x by
    have heq : (fun x ↦ φ x * h x) = fun x ↦ φ x * gSym x - φ x * g x := by
      ext x; dsimp only [h]; ring
    rw [heq, integral_sub hInt_sym hInt_g] at h0
    linarith
  by_cases hab_eq : a = b
  · subst hab_eq
    have ha_pos : 0 < a := by linarith
    have heq0 : g 0 = (2 * a)⁻¹ := by
      rw [show g 0 = twoSidedExpPDFReal a a 0 from rfl,
        twoSidedExpPDFReal_of_le ha_pos ha_pos.le (by linarith)]
      simp [two_mul]
    have hzero : h = 0 := by
      ext x
      simp only [Pi.zero_apply]
      change g 0 * Real.exp (-2 * g 0 * |x|) - twoSidedExpPDFReal a a x = 0
      rw [heq0]
      have ha0 : a ≠ 0 := ha_pos.ne'
      have h1 : (2 * a)⁻¹ = (a + a)⁻¹ := by ring_nf
      rw [h1]
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx, twoSidedExpPDFReal_of_le ha_pos ha_pos.le (by linarith)]
        have h2 : -2 * (a + a)⁻¹ * x = -(x + a - a) / a := by field_simp; ring
        rw [h2, sub_self]
      · rw [abs_of_neg hx, twoSidedExpPDFReal_of_lt ha_pos.le ha_pos (by linarith)]
        have h2 : -2 * (a + a)⁻¹ * (-x) = (x + a - a) / a := by field_simp; ring
        rw [h2, sub_self]
    rw [hzero]
    simp
  · rcases lt_or_gt_of_ne hab_eq with hab_lt | hba_lt
    · have hb_pos : 0 < b := by linarith
      have hg0_eq : g 0 = (a + b)⁻¹ * Real.exp ((a - b) / b) := by
        rw [show g 0 = twoSidedExpPDFReal a b 0 from rfl,
          twoSidedExpPDFReal_of_lt ha hb_pos (by linarith)]
        congr 2; ring
      have hslope_lt : 2 * g 0 < b⁻¹ := by
        have hu_mem : a / b ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg ha hb_pos.le, (div_le_one hb_pos).mpr hab_lt.le⟩
        have hu_lt : a / b < 1 := (div_lt_one hb_pos).mpr hab_lt
        have hsm := strictMonoOn_exp_div_one_add hu_mem (right_mem_Icc.mpr zero_le_one) hu_lt
        have hval1 : Real.exp (-1) * (Real.exp 1 / (1 + 1)) = 1 / 2 := by
          rw [← mul_div_assoc, ← Real.exp_add]; norm_num
        dsimp only at hsm
        have hprod : Real.exp (-1) * (Real.exp (a / b) / (1 + a / b)) < 1 / 2 := by linarith
        have hrel : g 0 = b⁻¹ * (Real.exp (-1) * (Real.exp (a / b) / (1 + a / b))) := by
          rw [hg0_eq]
          have hb0 : b ≠ 0 := hb_pos.ne'
          have hab0 : a + b ≠ 0 := by linarith
          have h1ab : 1 + a / b ≠ 0 := by positivity
          have hexp : Real.exp ((a - b) / b) = Real.exp (-1) * Real.exp (a / b) := by
            rw [← Real.exp_add]; congr 1; field_simp; ring
          rw [hexp]; field_simp; ring
        rw [hrel]
        nlinarith [inv_pos.mpr hb_pos]
      have h_neg_pos : ∀ x < (0 : ℝ), 0 ≤ h x := fun x hx ↦ by
        dsimp only [h, gSym, g]
        rw [abs_of_neg hx, twoSidedExpPDFReal_of_lt ha hb_pos (by linarith)]
        have hrewrite : twoSidedExpPDFReal a b x = g 0 * Real.exp (x / b) := by
          rw [twoSidedExpPDFReal_of_lt ha hb_pos (by linarith), hg0_eq]
          have hb0 : b ≠ 0 := hb_pos.ne'
          have hexp : Real.exp ((x + a - b) / b) = Real.exp ((a - b) / b) * Real.exp (x / b) := by
            rw [← Real.exp_add]; congr 1; field_simp; ring
          rw [hexp]; ring
        rw [hrewrite]
        have hexp_le : Real.exp (x / b) ≤ Real.exp (-2 * g 0 * (-x)) := by
          refine Real.exp_le_exp.mpr ?_
          have hb0 : b ≠ 0 := hb_pos.ne'
          have hdiv : x / b = b⁻¹ * x := div_eq_inv_mul x b
          rw [hdiv]
          nlinarith
        simp only [zero_add]
        rw [← hg0_eq]
        nlinarith [hg0_pos]
      rcases ha.eq_or_lt with rfl | ha_pos
      · have h_mid : ∀ x ∈ Ioo 0 b, h x ≤ 0 := fun x hx ↦ by
          dsimp only [h, gSym, g]
          rw [abs_of_pos hx.1, twoSidedExpPDFReal_of_lt le_rfl hb_pos (by linarith [hx.2])]
          have hg_rw : twoSidedExpPDFReal 0 b x = g 0 * Real.exp (x / b) := by
            rw [twoSidedExpPDFReal_of_lt le_rfl hb_pos (by linarith [hx.2]), hg0_eq]
            simp only [zero_add, zero_sub]
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          rw [hg_rw]
          have hexp_le : Real.exp (-2 * g 0 * x) ≤ Real.exp (x / b) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : 0 ≤ x / b := div_nonneg hx.1.le hb_pos.le
            nlinarith [hg0_pos, hx.1]
          simp only [zero_add] at hg0_eq ⊢
          rw [← hg0_eq]
          nlinarith [hg0_pos]
        have h_gt_b : ∀ x > b, 0 ≤ h x := fun x hx ↦ by
          dsimp only [h, gSym, g]
          rw [twoSidedExpPDFReal_zero_left_of_le hb_pos hx.le, sub_zero]
          positivity
        exact Real.integral_mul_nonneg_of_convex_twoSignChanges hφ_conv hInt0 hInt1 hIntφ hz0 hz1
          ⟨hb_pos, h_neg_pos, h_mid, h_gt_b⟩
      · let m : ℝ := -(a - b)
        have hm_pos : 0 < m := by dsimp only [m]; linarith
        have hm_le : gSym m < g m := by
          have hm_eq_g : g m = (a + b)⁻¹ := by
            rw [show g m = twoSidedExpPDFReal a b m from rfl,
              twoSidedExpPDFReal_of_le ha_pos hb_pos.le le_rfl]
            simp
          have hm_eq_sym : gSym m = (a + b)⁻¹ * Real.exp ((a - b) / b - 2 * g 0 * (b - a)) := by
            dsimp only [gSym]
            rw [abs_of_pos hm_pos, hg0_eq, mul_assoc, ← Real.exp_add]
            congr 2; dsimp only [m]; ring
          rw [hm_eq_g, hm_eq_sym]
          have hexp_lt : Real.exp ((a - b) / b - 2 * g 0 * (b - a)) < 1 := by
            rw [Real.exp_lt_one_iff]
            have hba_pos : 0 < b - a := by linarith
            have hb0 : b ≠ 0 := hb_pos.ne'
            have h1 : (a - b) / b = -(b - a) * b⁻¹ := by field_simp; ring
            rw [h1]
            nlinarith
          nlinarith [inv_pos.mpr hab]
        have h2g0_lt_a : 2 * g 0 < a⁻¹ := by
          have hexp1 : Real.exp ((a - b) / b) < 1 :=
            Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hb_pos)
          have hinv : (a + b)⁻¹ < (2 * a)⁻¹ :=
            inv_strictAnti₀ (by positivity) (by linarith)
          rw [hg0_eq]
          have hmul : (a + b)⁻¹ * Real.exp ((a - b) / b) < (2 * a)⁻¹ * 1 :=
            mul_lt_mul'' hinv hexp1 (inv_nonneg.mpr hab.le) (Real.exp_pos _).le
          have ha0 : a ≠ 0 := ha_pos.ne'
          have h2a : 2 * ((2 * a)⁻¹ * 1) = a⁻¹ := by field_simp
          linarith
        let d : ℝ := a⁻¹ - 2 * g 0
        have hd_pos : 0 < d := sub_pos.mpr h2g0_lt_a
        let x₂ : ℝ := m + Real.log (g m / gSym m) / d
        have hm_sym_pos : 0 < gSym m := by dsimp only [gSym]; positivity
        have hratio_gt1 : 1 < g m / gSym m := (one_lt_div hm_sym_pos).mpr hm_le
        have hlog_pos : 0 < Real.log (g m / gSym m) := Real.log_pos hratio_gt1
        have hx₂_gt_m : m < x₂ := by
          dsimp only [x₂]; linarith [div_pos hlog_pos hd_pos]
        have hx₂_pos : 0 < x₂ := hm_pos.trans hx₂_gt_m
        have h_mid1 : ∀ x ∈ Ioo 0 m, h x ≤ 0 := fun x hx ↦ by
          dsimp only [h, gSym, g]
          rw [abs_of_pos hx.1, twoSidedExpPDFReal_of_lt ha_pos.le hb_pos (by linarith [hx.2])]
          have hg_rw : twoSidedExpPDFReal a b x = g 0 * Real.exp (x / b) := by
            rw [twoSidedExpPDFReal_of_lt ha_pos.le hb_pos (by linarith [hx.2]), hg0_eq]
            have hb0 : b ≠ 0 := hb_pos.ne'
            have hexp : Real.exp ((x + a - b) / b) = Real.exp ((a - b) / b) * Real.exp (x / b) := by
              rw [← Real.exp_add]; congr 1; field_simp; ring
            rw [hexp]; ring
          rw [hg_rw]
          have hexp_le : Real.exp (-2 * g 0 * x) ≤ Real.exp (x / b) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : 0 ≤ x / b := div_nonneg hx.1.le hb_pos.le
            nlinarith [hg0_pos, hx.1]
          simp only [zero_add]
          rw [← hg0_eq]
          nlinarith [hg0_pos]
        have h_ge_m_formula : ∀ x ≥ m,
            gSym x = gSym m * Real.exp (-2 * g 0 * (x - m)) ∧
            g x = g m * Real.exp (-a⁻¹ * (x - m)) := by
          intro x hx
          refine ⟨?_, ?_⟩
          · dsimp only [gSym]
            rw [abs_of_pos (hm_pos.trans_le hx), abs_of_pos hm_pos, mul_assoc (g 0), ← Real.exp_add]
            congr 2; ring
          · rw [show g x = twoSidedExpPDFReal a b x from rfl,
              show g m = twoSidedExpPDFReal a b m from rfl,
              twoSidedExpPDFReal_of_le ha_pos hb_pos.le (by dsimp only [m] at hx ⊢; linarith),
              twoSidedExpPDFReal_of_le ha_pos hb_pos.le (by dsimp only [m]; linarith),
              mul_assoc, ← Real.exp_add]
            congr 2
            have ha0 : a ≠ 0 := ha_pos.ne'
            dsimp only [m]; field_simp; ring
        have h_mid2 : ∀ x ∈ Ico m x₂, h x ≤ 0 := fun x hx ↦ by
          obtain ⟨hsym_x, hg_x⟩ := h_ge_m_formula x hx.1
          dsimp only [h]; rw [hsym_x, hg_x]
          have hlog_eq : Real.log (gSym m * Real.exp (-2 * g 0 * (x - m))) <
              Real.log (g m * Real.exp (-a⁻¹ * (x - m))) := by
            rw [Real.log_mul hm_sym_pos.ne' (Real.exp_pos _).ne',
              Real.log_mul (hm_sym_pos.trans hm_le).ne' (Real.exp_pos _).ne',
              Real.log_exp, Real.log_exp]
            have hdiff : Real.log (g m) - Real.log (gSym m) = Real.log (g m / gSym m) :=
              (Real.log_div (hm_sym_pos.trans hm_le).ne' hm_sym_pos.ne').symm
            have hdx : x - m < Real.log (g m / gSym m) / d := by
              dsimp only [x₂] at hx; linarith [hx.2]
            have hd_mul : d * (x - m) < Real.log (g m / gSym m) := (lt_div_iff₀' hd_pos).mp hdx
            dsimp only [d] at hd_mul
            linarith
          have hlt := (Real.log_lt_log_iff (mul_pos hm_sym_pos (Real.exp_pos _))
            (mul_pos (hm_sym_pos.trans hm_le) (Real.exp_pos _))).mp hlog_eq
          linarith
        have h_mid_all : ∀ x ∈ Ioo 0 x₂, h x ≤ 0 := fun x hx ↦ by
          rcases lt_or_ge x m with hxm | hxm
          · exact h_mid1 x ⟨hx.1, hxm⟩
          · exact h_mid2 x ⟨hxm, hx.2⟩
        have h_gt_x₂ : ∀ x > x₂, 0 ≤ h x := fun x hx ↦ by
          obtain ⟨hsym_x, hg_x⟩ := h_ge_m_formula x (hx₂_gt_m.le.trans hx.le)
          dsimp only [h]; rw [hsym_x, hg_x]
          have hlog_eq : Real.log (g m * Real.exp (-a⁻¹ * (x - m))) <
              Real.log (gSym m * Real.exp (-2 * g 0 * (x - m))) := by
            rw [Real.log_mul hm_sym_pos.ne' (Real.exp_pos _).ne',
              Real.log_mul (hm_sym_pos.trans hm_le).ne' (Real.exp_pos _).ne',
              Real.log_exp, Real.log_exp]
            have hdiff : Real.log (g m) - Real.log (gSym m) = Real.log (g m / gSym m) :=
              (Real.log_div (hm_sym_pos.trans hm_le).ne' hm_sym_pos.ne').symm
            have hdx : Real.log (g m / gSym m) / d < x - m := by dsimp only [x₂] at hx; linarith
            have hd_mul : Real.log (g m / gSym m) < d * (x - m) := (div_lt_iff₀' hd_pos).mp hdx
            dsimp only [d] at hd_mul
            linarith
          have hlt := (Real.log_lt_log_iff (mul_pos (hm_sym_pos.trans hm_le) (Real.exp_pos _))
            (mul_pos hm_sym_pos (Real.exp_pos _))).mp hlog_eq
          linarith
        exact Real.integral_mul_nonneg_of_convex_twoSignChanges hφ_conv hInt0 hInt1 hIntφ hz0 hz1
          ⟨hx₂_pos, h_neg_pos, h_mid_all, h_gt_x₂⟩
    · let φR : ℝ → ℝ := fun x ↦ φ (-x)
      have hφR_conv : ConvexOn ℝ univ φR := by
        have hlin := hφ_conv.comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
        simpa [φR, Function.comp_def] using hlin
      have hg0_swap : twoSidedExpPDFReal b a 0 = twoSidedExpPDFReal a b 0 := by
        have ha_pos : 0 < a := by linarith
        rw [twoSidedExpPDFReal_of_lt hb ha_pos (by linarith),
          twoSidedExpPDFReal_of_le ha_pos hb (by linarith)]
        have ha0 : a ≠ 0 := ha_pos.ne'
        congr 1; · ring
        congr 1; field_simp; ring
      have hInt_gR : Integrable (fun x ↦ φR x * twoSidedExpPDFReal b a x) := by
        have h := (Measure.measurePreserving_neg volume).integrable_comp_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding (g := fun x ↦ φ x * twoSidedExpPDFReal a b x)
        have h1 := h.mpr hInt_g
        refine h1.congr ?_
        filter_upwards [twoSidedExpPDFReal_neg_ae a b] with x hx
        dsimp only [φR, Function.comp_apply] at hx ⊢
        rw [hx]
      have hInt_symR : Integrable (fun x ↦
          φR x * (twoSidedExpPDFReal b a 0 * Real.exp (-2 * twoSidedExpPDFReal b a 0 * |x|))) := by
        have h := (Measure.measurePreserving_neg volume).integrable_comp_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding
          (g := fun x ↦
            φ x * (twoSidedExpPDFReal a b 0 * Real.exp (-2 * twoSidedExpPDFReal a b 0 * |x|)))
        refine (h.mpr hInt_sym).congr (ae_of_all volume fun x ↦ ?_)
        dsimp only [φR, Function.comp_apply]; rw [hg0_swap, abs_neg]
      have hmain : ∫ x, φR x * twoSidedExpPDFReal b a x ≤
          ∫ x, φR x *
            (twoSidedExpPDFReal b a 0 * Real.exp (-2 * twoSidedExpPDFReal b a 0 * |x|)) := by
        let g' := twoSidedExpPDFReal b a
        have hg'0 : 0 < g' 0 := by rwa [show g' 0 = twoSidedExpPDFReal b a 0 from rfl, hg0_swap]
        let gSym' : ℝ → ℝ := fun x ↦ g' 0 * Real.exp (-2 * g' 0 * |x|)
        let h' : ℝ → ℝ := fun x ↦ gSym' x - g' x
        have hg'_cent := isCenteredDensity_twoSidedExpPDFReal hb ha (by linarith)
        have hgSym'_cent := symmetricExpPDF_isCentered hg'0
        have hInt0' : Integrable h' volume := hgSym'_cent.isProbabilityDensity.integrable.sub
          hg'_cent.isProbabilityDensity.integrable
        have hInt1' : Integrable (fun x ↦ x * h' x) volume := by
          have heq : (fun x ↦ x * h' x) = fun x ↦ x * gSym' x - x * g' x := by
            ext x; dsimp only [h']; ring
          rw [heq]
          exact (hgSym'_cent.integrable_smul.congr (ae_of_all volume fun x ↦ by
            simp [gSym', smul_eq_mul, mul_comm])).sub
            (hg'_cent.integrable_smul.congr (ae_of_all volume fun x ↦ by
              simp [g', smul_eq_mul, mul_comm]))
        have hz0' : ∫ x, h' x = 0 := by
          rw [integral_sub hgSym'_cent.isProbabilityDensity.integrable
            hg'_cent.isProbabilityDensity.integrable,
            hgSym'_cent.isProbabilityDensity.integral_eq_one,
            hg'_cent.isProbabilityDensity.integral_eq_one, sub_self]
        have hz1' : ∫ x, x * h' x = 0 := by
          have heq : (fun x ↦ x * h' x) = fun x ↦ x * gSym' x - x * g' x := by
            ext x; dsimp only [h']; ring
          have h1 : ∫ x, x * gSym' x = 0 := by
            simpa [gSym', smul_eq_mul, mul_comm, InformationTheory.densityFirstMoment_def] using
              hgSym'_cent.densityFirstMoment_eq_zero
          have h2 : ∫ x, x * g' x = 0 := by
            simpa [g', smul_eq_mul, mul_comm, InformationTheory.densityFirstMoment_def] using
              hg'_cent.densityFirstMoment_eq_zero
          rw [heq, integral_sub
            (hgSym'_cent.integrable_smul.congr (ae_of_all volume fun x ↦ by
              simp [gSym', smul_eq_mul, mul_comm]))
            (hg'_cent.integrable_smul.congr (ae_of_all volume fun x ↦ by
              simp [g', smul_eq_mul, mul_comm])),
            h1, h2, sub_self]
        have hIntφ' : Integrable (fun x ↦ φR x * h' x) volume := by
          have heq : (fun x ↦ φR x * h' x) = fun x ↦ φR x * gSym' x - φR x * g' x := by
            ext x; dsimp only [h']; ring
          rw [heq]; exact hInt_symR.sub hInt_gR
        suffices hsuff : 0 ≤ ∫ x, φR x * h' x by
          have heq : (fun x ↦ φR x * h' x) = fun x ↦ φR x * gSym' x - φR x * g' x := by
            ext x; dsimp only [h']; ring
          rw [heq, integral_sub hInt_symR hInt_gR] at hsuff
          linarith
        -- Notice `b < a` so `(b, a)` satisfies the exact `a < b` branch!
        have ha_pos : 0 < a := by linarith
        have hg'0_eq : g' 0 = (b + a)⁻¹ * Real.exp ((b - a) / a) := by
          rw [show g' 0 = twoSidedExpPDFReal b a 0 from rfl,
            twoSidedExpPDFReal_of_lt hb ha_pos (by linarith)]
          congr 2; ring
        have hslope_lt' : 2 * g' 0 < a⁻¹ := by
          have hu_mem : b / a ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hb ha_pos.le, (div_le_one ha_pos).mpr hba_lt.le⟩
          have hu_lt : b / a < 1 := (div_lt_one ha_pos).mpr hba_lt
          have hsm := strictMonoOn_exp_div_one_add hu_mem (right_mem_Icc.mpr zero_le_one) hu_lt
          have hval1 : Real.exp (-1) * (Real.exp 1 / (1 + 1)) = 1 / 2 := by
            rw [← mul_div_assoc, ← Real.exp_add]; norm_num
          dsimp only at hsm
          have hprod : Real.exp (-1) * (Real.exp (b / a) / (1 + b / a)) < 1 / 2 := by linarith
          have hrel : g' 0 = a⁻¹ * (Real.exp (-1) * (Real.exp (b / a) / (1 + b / a))) := by
            rw [hg'0_eq]
            have ha0 : a ≠ 0 := ha_pos.ne'
            have hba0 : b + a ≠ 0 := by linarith
            have h1ba : 1 + b / a ≠ 0 := by positivity
            have hexp : Real.exp ((b - a) / a) = Real.exp (-1) * Real.exp (b / a) := by
              rw [← Real.exp_add]; congr 1; field_simp; ring
            rw [hexp]; field_simp; ring
          rw [hrel]; nlinarith [inv_pos.mpr ha_pos]
        have h_neg_pos' : ∀ x < (0 : ℝ), 0 ≤ h' x := fun x hx ↦ by
          dsimp only [h', gSym', g']
          rw [abs_of_neg hx]
          have hrewrite : twoSidedExpPDFReal b a x = g' 0 * Real.exp (x / a) := by
            rw [twoSidedExpPDFReal_of_lt hb ha_pos (by linarith), hg'0_eq]
            have ha0 : a ≠ 0 := ha_pos.ne'
            have hexp : Real.exp ((x + b - a) / a) = Real.exp ((b - a) / a) * Real.exp (x / a) := by
              rw [← Real.exp_add]; congr 1; field_simp; ring
            rw [hexp]; ring
          rw [hrewrite]
          have hexp_le : Real.exp (x / a) ≤ Real.exp (-2 * g' 0 * (-x)) := by
            refine Real.exp_le_exp.mpr ?_
            have hdiv : x / a = a⁻¹ * x := div_eq_inv_mul x a
            rw [hdiv]; nlinarith
          nlinarith [hg'0]
        rcases hb.eq_or_lt with rfl | hb_pos
        · have h_mid' : ∀ x ∈ Ioo 0 a, h' x ≤ 0 := fun x hx ↦ by
            dsimp only [h', gSym', g']
            rw [abs_of_pos hx.1]
            have hg_rw : twoSidedExpPDFReal 0 a x = g' 0 * Real.exp (x / a) := by
              rw [twoSidedExpPDFReal_of_lt le_rfl ha_pos (by linarith [hx.2]), hg'0_eq]
              simp only [zero_add, zero_sub]
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            rw [hg_rw]
            have hexp_le : Real.exp (-2 * g' 0 * x) ≤ Real.exp (x / a) := by
              refine Real.exp_le_exp.mpr ?_
              have h1 : 0 ≤ x / a := div_nonneg hx.1.le ha_pos.le
              nlinarith [hg'0, hx.1]
            change g' 0 * Real.exp (-2 * g' 0 * x) - g' 0 * Real.exp (x / a) ≤ 0
            nlinarith [hg'0]
          have h_gt_a : ∀ x > a, 0 ≤ h' x := fun x hx ↦ by
            dsimp only [h', gSym', g']
            rw [twoSidedExpPDFReal_zero_left_of_le ha_pos hx.le, sub_zero]
            positivity
          exact Real.integral_mul_nonneg_of_convex_twoSignChanges hφR_conv hInt0' hInt1' hIntφ'
            hz0' hz1' ⟨ha_pos, h_neg_pos', h_mid', h_gt_a⟩
        · let m' : ℝ := -(b - a)
          have hm'_pos : 0 < m' := by dsimp only [m']; linarith
          have hm'_le : gSym' m' < g' m' := by
            have hm'_eq_g : g' m' = (b + a)⁻¹ := by
              rw [show g' m' = twoSidedExpPDFReal b a m' from rfl,
                twoSidedExpPDFReal_of_le hb_pos ha_pos.le le_rfl]
              simp
            have hm'_eq_sym : gSym' m' =
                (b + a)⁻¹ * Real.exp ((b - a) / a - 2 * g' 0 * (a - b)) := by
              dsimp only [gSym']
              rw [abs_of_pos hm'_pos, hg'0_eq, mul_assoc, ← Real.exp_add]
              congr 2; dsimp only [m']; ring
            rw [hm'_eq_g, hm'_eq_sym]
            have hexp_lt : Real.exp ((b - a) / a - 2 * g' 0 * (a - b)) < 1 := by
              rw [Real.exp_lt_one_iff]
              have ha0 : a ≠ 0 := ha_pos.ne'
              have h1 : (b - a) / a = -(a - b) * a⁻¹ := by field_simp; ring
              rw [h1]; nlinarith
            nlinarith [inv_pos.mpr (by linarith : 0 < b + a)]
          have h2g'0_lt_b : 2 * g' 0 < b⁻¹ := by
            have hexp1 : Real.exp ((b - a) / a) < 1 :=
              Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) ha_pos)
            have hinv : (b + a)⁻¹ < (2 * b)⁻¹ :=
              inv_strictAnti₀ (by positivity) (by linarith)
            rw [hg'0_eq]
            have hmul : (b + a)⁻¹ * Real.exp ((b - a) / a) < (2 * b)⁻¹ * 1 :=
              mul_lt_mul'' hinv hexp1 (inv_nonneg.mpr (by linarith : 0 ≤ b + a)) (Real.exp_pos _).le
            have hb0 : b ≠ 0 := hb_pos.ne'
            have h2b : 2 * ((2 * b)⁻¹ * 1) = b⁻¹ := by field_simp
            linarith
          let d' : ℝ := b⁻¹ - 2 * g' 0
          have hd'_pos : 0 < d' := sub_pos.mpr h2g'0_lt_b
          let x₂' : ℝ := m' + Real.log (g' m' / gSym' m') / d'
          have hm'_sym_pos : 0 < gSym' m' := by dsimp only [gSym']; positivity
          have hratio'_gt1 : 1 < g' m' / gSym' m' := (one_lt_div hm'_sym_pos).mpr hm'_le
          have hlog'_pos : 0 < Real.log (g' m' / gSym' m') := Real.log_pos hratio'_gt1
          have hx₂'_gt_m' : m' < x₂' := by dsimp only [x₂']; linarith [div_pos hlog'_pos hd'_pos]
          have hx₂'_pos : 0 < x₂' := hm'_pos.trans hx₂'_gt_m'
          have h_mid1' : ∀ x ∈ Ioo 0 m', h' x ≤ 0 := fun x hx ↦ by
            dsimp only [h', gSym', g']
            rw [abs_of_pos hx.1]
            have hg_rw : twoSidedExpPDFReal b a x = g' 0 * Real.exp (x / a) := by
              rw [twoSidedExpPDFReal_of_lt hb_pos.le ha_pos (by linarith [hx.2]), hg'0_eq]
              have ha0 : a ≠ 0 := ha_pos.ne'
              have hexp : Real.exp ((x + b - a) / a) =
                  Real.exp ((b - a) / a) * Real.exp (x / a) := by
                rw [← Real.exp_add]; congr 1; field_simp; ring
              rw [hexp]; ring
            rw [hg_rw]
            have hexp_le : Real.exp (-2 * g' 0 * x) ≤ Real.exp (x / a) := by
              refine Real.exp_le_exp.mpr ?_
              have h1 : 0 ≤ x / a := div_nonneg hx.1.le ha_pos.le
              nlinarith [hg'0, hx.1]
            change g' 0 * Real.exp (-2 * g' 0 * x) - g' 0 * Real.exp (x / a) ≤ 0
            nlinarith [hg'0]
          have h_ge_m'_formula : ∀ x ≥ m',
              gSym' x = gSym' m' * Real.exp (-2 * g' 0 * (x - m')) ∧
              g' x = g' m' * Real.exp (-b⁻¹ * (x - m')) := by
            intro x hx
            refine ⟨?_, ?_⟩
            · dsimp only [gSym']
              rw [abs_of_pos (hm'_pos.trans_le hx), abs_of_pos hm'_pos, mul_assoc (g' 0),
                ← Real.exp_add]
              congr 2; ring
            · rw [show g' x = twoSidedExpPDFReal b a x from rfl,
                show g' m' = twoSidedExpPDFReal b a m' from rfl,
                twoSidedExpPDFReal_of_le hb_pos ha_pos.le (by dsimp only [m'] at hx ⊢; linarith),
                twoSidedExpPDFReal_of_le hb_pos ha_pos.le (by dsimp only [m']; linarith),
                mul_assoc, ← Real.exp_add]
              congr 2
              have hb0 : b ≠ 0 := hb_pos.ne'
              dsimp only [m']; field_simp; ring
          have h_mid2' : ∀ x ∈ Ico m' x₂', h' x ≤ 0 := fun x hx ↦ by
            obtain ⟨hsym_x, hg_x⟩ := h_ge_m'_formula x hx.1
            dsimp only [h']; rw [hsym_x, hg_x]
            have hlog_eq : Real.log (gSym' m' * Real.exp (-2 * g' 0 * (x - m'))) <
                Real.log (g' m' * Real.exp (-b⁻¹ * (x - m'))) := by
              rw [Real.log_mul hm'_sym_pos.ne' (Real.exp_pos _).ne',
                Real.log_mul (hm'_sym_pos.trans hm'_le).ne' (Real.exp_pos _).ne',
                Real.log_exp, Real.log_exp]
              have hdiff : Real.log (g' m') - Real.log (gSym' m') = Real.log (g' m' / gSym' m') :=
                (Real.log_div (hm'_sym_pos.trans hm'_le).ne' hm'_sym_pos.ne').symm
              have hdx : x - m' < Real.log (g' m' / gSym' m') / d' := by
                dsimp only [x₂'] at hx; linarith [hx.2]
              have hd_mul : d' * (x - m') < Real.log (g' m' / gSym' m') :=
                (lt_div_iff₀' hd'_pos).mp hdx
              dsimp only [d'] at hd_mul
              linarith
            have hlt := (Real.log_lt_log_iff (mul_pos hm'_sym_pos (Real.exp_pos _))
              (mul_pos (hm'_sym_pos.trans hm'_le) (Real.exp_pos _))).mp hlog_eq
            linarith
          have h_mid_all' : ∀ x ∈ Ioo 0 x₂', h' x ≤ 0 := fun x hx ↦ by
            rcases lt_or_ge x m' with hxm | hxm
            · exact h_mid1' x ⟨hx.1, hxm⟩
            · exact h_mid2' x ⟨hxm, hx.2⟩
          have h_gt_x₂' : ∀ x > x₂', 0 ≤ h' x := fun x hx ↦ by
            obtain ⟨hsym_x, hg_x⟩ := h_ge_m'_formula x (hx₂'_gt_m'.le.trans hx.le)
            dsimp only [h']; rw [hsym_x, hg_x]
            have hlog_eq : Real.log (g' m' * Real.exp (-b⁻¹ * (x - m'))) <
                Real.log (gSym' m' * Real.exp (-2 * g' 0 * (x - m'))) := by
              rw [Real.log_mul hm'_sym_pos.ne' (Real.exp_pos _).ne',
                Real.log_mul (hm'_sym_pos.trans hm'_le).ne' (Real.exp_pos _).ne',
                Real.log_exp, Real.log_exp]
              have hdiff : Real.log (g' m') - Real.log (gSym' m') = Real.log (g' m' / gSym' m') :=
                (Real.log_div (hm'_sym_pos.trans hm'_le).ne' hm'_sym_pos.ne').symm
              have hdx : Real.log (g' m' / gSym' m') / d' < x - m' := by
                dsimp only [x₂'] at hx; linarith
              have hd_mul : Real.log (g' m' / gSym' m') < d' * (x - m') :=
                (div_lt_iff₀' hd'_pos).mp hdx
              dsimp only [d'] at hd_mul
              linarith
            have hlt := (Real.log_lt_log_iff (mul_pos (hm'_sym_pos.trans hm'_le) (Real.exp_pos _))
              (mul_pos hm'_sym_pos (Real.exp_pos _))).mp hlog_eq
            linarith
          exact Real.integral_mul_nonneg_of_convex_twoSignChanges hφR_conv hInt0' hInt1' hIntφ'
            hz0' hz1' ⟨hx₂'_pos, h_neg_pos', h_mid_all', h_gt_x₂'⟩
      have hLHS_eq : ∫ x, φR x * twoSidedExpPDFReal b a x =
          ∫ x, φ x * twoSidedExpPDFReal a b x := by
        have h := (Measure.measurePreserving_neg volume).integral_comp
          (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x ↦ φ x * twoSidedExpPDFReal a b x)
        refine (integral_congr_ae ?_).trans h
        filter_upwards [twoSidedExpPDFReal_neg_ae a b] with x hx
        dsimp only [φR, Function.comp_apply] at hx ⊢
        rw [hx]
      have hRHS_eq : ∫ x, φR x *
          (twoSidedExpPDFReal b a 0 * Real.exp (-2 * twoSidedExpPDFReal b a 0 * |x|)) =
          ∫ x, φ x *
            (twoSidedExpPDFReal a b 0 * Real.exp (-2 * twoSidedExpPDFReal a b 0 * |x|)) := by
        have h := (Measure.measurePreserving_neg volume).integral_comp
          (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun x ↦
            φ x * (twoSidedExpPDFReal a b 0 * Real.exp (-2 * twoSidedExpPDFReal a b 0 * |x|)))
        refine (integral_congr_ae (ae_of_all volume fun x ↦ ?_)).trans h
        dsimp only [φR, Function.comp_apply]; rw [hg0_swap, abs_neg]
      rw [hLHS_eq, hRHS_eq] at hmain
      have heq : (fun x ↦ φ x * h x) = fun x ↦ φ x * gSym x - φ x * g x := by
        ext x; dsimp only [h]; ring
      rw [heq, integral_sub hInt_sym hInt_g]
      linarith

/-- Monotonicity of symmetric exponential expectations under convex test functions: if `0 < c₁ ≤ c₂`
and `φ : ℝ → ℝ` is convex, then
`∫ φ(x) (c₂ e^{-2 c₂ |x|}) dx ≤ ∫ φ(x) (c₁ e^{-2 c₁ |x|}) dx`. -/
theorem integral_convex_symmetricExp_mono {c₁ c₂ : ℝ} {φ : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hφ_conv : ConvexOn ℝ univ φ)
    (hInt₁ : Integrable (fun x ↦ φ x * (c₁ * Real.exp (-2 * c₁ * |x|))))
    (hInt₂ : Integrable (fun x ↦ φ x * (c₂ * Real.exp (-2 * c₂ * |x|)))) :
    ∫ x, φ x * (c₂ * Real.exp (-2 * c₂ * |x|)) ≤
      ∫ x, φ x * (c₁ * Real.exp (-2 * c₁ * |x|)) := by
  rcases hc₁₂.eq_or_lt with rfl | hlt
  · exact le_rfl
  · let f₁ : ℝ → ℝ := fun x ↦ c₁ * Real.exp (-2 * c₁ * |x|)
    let f₂ : ℝ → ℝ := fun x ↦ c₂ * Real.exp (-2 * c₂ * |x|)
    let h : ℝ → ℝ := fun x ↦ f₁ x - f₂ x
    have hf₁_cent := symmetricExpPDF_isCentered hc₁
    have hf₂_cent := symmetricExpPDF_isCentered (hc₁.trans hlt)
    have hInt0 : Integrable h volume := hf₁_cent.isProbabilityDensity.integrable.sub
      hf₂_cent.isProbabilityDensity.integrable
    have hInt1_f₁ : Integrable (fun x ↦ x * f₁ x) volume :=
      hf₁_cent.integrable_smul.congr (ae_of_all volume fun x ↦ by
        dsimp only [f₁, smul_eq_mul]; ring)
    have hInt1_f₂ : Integrable (fun x ↦ x * f₂ x) volume :=
      hf₂_cent.integrable_smul.congr (ae_of_all volume fun x ↦ by
        dsimp only [f₂, smul_eq_mul]; ring)
    have hInt1 : Integrable (fun x ↦ x * h x) volume := by
      have heq : (fun x ↦ x * h x) = fun x ↦ x * f₁ x - x * f₂ x := by ext x; dsimp only [h]; ring
      rw [heq]; exact hInt1_f₁.sub hInt1_f₂
    have hz0 : ∫ x, h x = 0 := by
      rw [integral_sub hf₁_cent.isProbabilityDensity.integrable
        hf₂_cent.isProbabilityDensity.integrable,
        hf₁_cent.isProbabilityDensity.integral_eq_one,
        hf₂_cent.isProbabilityDensity.integral_eq_one, sub_self]
    have hz1 : ∫ x, x * h x = 0 := by
      have heq : (fun x ↦ x * h x) = fun x ↦ x * f₁ x - x * f₂ x := by ext x; dsimp only [h]; ring
      have h1 : ∫ x, x * f₁ x = 0 := by
        have h0 := hf₁_cent.densityFirstMoment_eq_zero
        rw [InformationTheory.densityFirstMoment_def] at h0
        have heq1 : (fun x : ℝ ↦ x * f₁ x) = fun x : ℝ ↦ f₁ x • x := by
          ext x; dsimp only [f₁, smul_eq_mul]; ring
        rwa [heq1]
      have h2 : ∫ x, x * f₂ x = 0 := by
        have h0 := hf₂_cent.densityFirstMoment_eq_zero
        rw [InformationTheory.densityFirstMoment_def] at h0
        have heq2 : (fun x : ℝ ↦ x * f₂ x) = fun x : ℝ ↦ f₂ x • x := by
          ext x; dsimp only [f₂, smul_eq_mul]; ring
        rwa [heq2]
      rw [heq, integral_sub hInt1_f₁ hInt1_f₂, h1, h2, sub_self]
    have hIntφ : Integrable (fun x ↦ φ x * h x) volume := by
      have heq : (fun x ↦ φ x * h x) = fun x ↦ φ x * f₁ x - φ x * f₂ x := by
        ext x; dsimp only [h]; ring
      rw [heq]; exact hInt₁.sub hInt₂
    suffices hsuff : 0 ≤ ∫ x, φ x * h x by
      have heq : (fun x ↦ φ x * h x) = fun x ↦ φ x * f₁ x - φ x * f₂ x := by
        ext x; dsimp only [h]; ring
      rw [heq, integral_sub hInt₁ hInt₂] at hsuff
      linarith
    let x₀ : ℝ := Real.log (c₂ / c₁) / (2 * (c₂ - c₁))
    have hx₀_pos : 0 < x₀ := div_pos (Real.log_pos ((one_lt_div hc₁).mpr hlt)) (by linarith)
    have h_gt : ∀ x > x₀, 0 ≤ h x := fun x hx ↦ by
      dsimp only [h, f₁, f₂]
      rw [abs_of_pos (hx₀_pos.trans hx)]
      have hlog : Real.log (c₂ * Real.exp (-2 * c₂ * x)) <
          Real.log (c₁ * Real.exp (-2 * c₁ * x)) := by
        rw [Real.log_mul (hc₁.trans hlt).ne' (Real.exp_pos _).ne',
          Real.log_mul hc₁.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
        have hdiff : Real.log c₂ - Real.log c₁ = Real.log (c₂ / c₁) :=
          (Real.log_div (hc₁.trans hlt).ne' hc₁.ne').symm
        have hmul : Real.log (c₂ / c₁) < 2 * (c₂ - c₁) * x :=
          (div_lt_iff₀' (by linarith : 0 < 2 * (c₂ - c₁))).mp (by dsimp only [x₀] at hx; exact hx)
        linarith
      have hlt' := (Real.log_lt_log_iff (mul_pos (hc₁.trans hlt) (Real.exp_pos _))
        (mul_pos hc₁ (Real.exp_pos _))).mp hlog
      linarith
    have h_lt : ∀ x < -x₀, 0 ≤ h x := fun x hx ↦ by
      have hneg := h_gt (-x) (by linarith)
      dsimp only [h, f₁, f₂] at hneg ⊢
      simpa using hneg
    have h_mid : ∀ x ∈ Ioo (-x₀) x₀, h x ≤ 0 := fun x hx ↦ by
      dsimp only [h, f₁, f₂]
      have habs_lt : |x| < x₀ := abs_lt.mpr hx
      have hlog : Real.log (c₁ * Real.exp (-2 * c₁ * |x|)) <
          Real.log (c₂ * Real.exp (-2 * c₂ * |x|)) := by
        rw [Real.log_mul (hc₁.trans hlt).ne' (Real.exp_pos _).ne',
          Real.log_mul hc₁.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
        have hdiff : Real.log c₂ - Real.log c₁ = Real.log (c₂ / c₁) :=
          (Real.log_div (hc₁.trans hlt).ne' hc₁.ne').symm
        have hmul : 2 * (c₂ - c₁) * |x| < Real.log (c₂ / c₁) :=
          (lt_div_iff₀' (by linarith : 0 < 2 * (c₂ - c₁))).mp habs_lt
        linarith
      have hlt' := (Real.log_lt_log_iff (mul_pos hc₁ (Real.exp_pos _))
        (mul_pos (hc₁.trans hlt) (Real.exp_pos _))).mp hlog
      linarith
    exact Real.integral_mul_nonneg_of_convex_twoSignChanges hφ_conv hInt0 hInt1 hIntφ hz0 hz1
      ⟨by linarith, h_lt, h_mid, h_gt⟩

/-! ### Section 3: Fradelizi's Convex Expectation Upper Bound (`cor:Fra`) -/

/-- Corollary `cor:Fra` (upper bound `(6)` of Fradelizi 1999) stated on the canonical open-support
representative `openSupportDensity f`: for every convex function `φ : ℝ → ℝ` and every centered
log-concave probability density `f : ℝ → ℝ`,
`∫ x, φ x * f x ≤
  ∫ x, φ x * (openSupportDensity f 0 * Real.exp (-2 * openSupportDensity f 0 * |x|))`. -/
theorem integral_convex_le_symmetricExp_openSupport {f : ℝ → ℝ} {φ : ℝ → ℝ}
    (hcent : IsCenteredDensity f) (hlc : IsLogConcaveDensity f) (hφ_conv : ConvexOn ℝ univ φ)
    (hInt_f : Integrable (fun x ↦ φ x * f x))
    (hInt_sym : Integrable
      (fun x ↦ φ x * (openSupportDensity f 0 * Real.exp (-2 * openSupportDensity f 0 * |x|)))) :
    ∫ x, φ x * f x ≤
      ∫ x, φ x * (openSupportDensity f 0 * Real.exp (-2 * openSupportDensity f 0 * |x|)) := by
  let f₀ := openSupportDensity f
  have hf₀_cent := isCenteredDensity_openSupportDensity hcent hlc
  have hf₀_lc := isLogConcaveDensity_openSupportDensity hlc
  have hf₀_ae : f₀ =ᵐ[volume] f := openSupportDensity_ae_eq hlc
  obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hIoi, habs⟩, _⟩ :=
    existsUnique_twoSidedExp_params_density hf₀_cent hf₀_lc
  have hM_pos : 0 < ∫ x, |x| * f₀ x := density_firstMoment_pos hf₀_cent hf₀_lc
  have hab_pos : 0 < a + b := twoSidedExpMeasure_pos_sum ha hb hM_pos habs
  let g := twoSidedExpPDFReal a b
  have hg_lc := isLogConcaveDensity_twoSidedExpPDFReal ha hb hab_pos
  have hf₀0_pos : 0 < f₀ 0 := openSupportDensity_pos_at_zero hcent hlc
  have hfg0 : f₀ 0 ≤ g 0 := by
    have hf₀_idem : openSupportDensity f₀ 0 = f₀ 0 :=
      openSupportDensity_zero_eq hf₀_cent hf₀_lc
    rw [← hf₀_idem]
    exact origin_le_twoSidedExp_zero hf₀_cent hf₀_lc ha hb hIoi habs
  have hg0_pos : 0 < g 0 := hf₀0_pos.trans_le hfg0
  have hφ_cont : Continuous φ :=
    continuousOn_univ.mp (hφ_conv.continuousOn isOpen_univ)
  obtain ⟨B, _, hB⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, by norm_num, by norm_num⟩ : (Icc (-1 : ℝ) 1).Nonempty) hφ_cont.continuousOn
  let K₁ : ℝ := |φ 1 - φ 0| + |φ (-1) - φ 0|
  let K₀ : ℝ := |φ 0| + |φ 1| + |φ (-1)| + |φ B|
  have hφ_lb : ∀ x : ℝ, -K₁ * |x| - K₀ ≤ φ x := by
    intro x
    rcases le_total x (-1) with hx_le | hx_ge1
    · have hx_neg : x < 0 := by linarith
      have hmx_pos : 0 < -x := by linarith
      have ha_nn : 0 ≤ (x + 1) / x := by
        rw [← neg_div_neg_eq]; exact div_nonneg (by linarith) hmx_pos.le
      have hb_nn : 0 ≤ (-1) / x := by
        rw [← neg_div_neg_eq, neg_neg]; exact div_nonneg zero_le_one hmx_pos.le
      have hab : (x + 1) / x + (-1) / x = 1 := by
        have hx0 : x ≠ 0 := hx_neg.ne
        field_simp; ring
      have hcomb : ((x + 1) / x) • (0 : ℝ) + ((-1) / x) • x = -1 := by
        have hx0 : x ≠ 0 := hx_neg.ne
        simp only [smul_eq_mul]; field_simp; ring
      have hc := hφ_conv.2 (mem_univ (0 : ℝ)) (mem_univ x) ha_nn hb_nn hab
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
      have hmul := mul_le_mul_of_nonneg_left hc hmx_pos.le
      have hmul_eq : (-x) * (((x + 1) / x) * φ 0 + ((-1) / x) * φ x) = -(x + 1) * φ 0 + φ x := by
        have hx0 : x ≠ 0 := hx_neg.ne
        field_simp; ring
      rw [hmul_eq] at hmul
      have habs_x : |x| = -x := abs_of_neg hx_neg
      have h1 : -|φ (-1) - φ 0| * |x| ≤ (-x) * (φ (-1) - φ 0) := by
        rw [habs_x, mul_comm (-x)]
        exact mul_le_mul_of_nonneg_right (neg_abs_le _) hmx_pos.le
      have h2 : -|φ 0| ≤ φ 0 := neg_abs_le _
      have h3 : |φ (-1) - φ 0| * |x| ≤ K₁ * |x| :=
        mul_le_mul_of_nonneg_right
          (by dsimp only [K₁]; linarith [abs_nonneg (φ 1 - φ 0)]) (abs_nonneg x)
      have h4 : |φ 0| ≤ K₀ := by
        dsimp only [K₀]
        linarith [abs_nonneg (φ 1), abs_nonneg (φ (-1)), abs_nonneg (φ B)]
      linarith
    · rcases le_total x 1 with hx_le1 | hx_ge1'
      · have h1 : -|φ B| ≤ φ x := (neg_abs_le (φ B)).trans (hB ⟨hx_ge1, hx_le1⟩)
        have h2 : 0 ≤ K₁ * |x| := mul_nonneg
          (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg x)
        have h3 : |φ B| ≤ K₀ := by
          dsimp only [K₀]; linarith [abs_nonneg (φ 0), abs_nonneg (φ 1), abs_nonneg (φ (-1))]
        linarith
      · have hx_pos : 0 < x := by linarith
        have ha_nn : 0 ≤ (x - 1) / x := div_nonneg (by linarith) hx_pos.le
        have hb_nn : 0 ≤ 1 / x := div_nonneg zero_le_one hx_pos.le
        have hab : (x - 1) / x + 1 / x = 1 := by field_simp [hx_pos.ne']; ring
        have hcomb : ((x - 1) / x) • (0 : ℝ) + (1 / x) • x = 1 := by
          simp only [smul_eq_mul]; field_simp [hx_pos.ne']; ring
        have hc := hφ_conv.2 (mem_univ (0 : ℝ)) (mem_univ x) ha_nn hb_nn hab
        rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
        have hmul := mul_le_mul_of_nonneg_left hc hx_pos.le
        have hmul_eq : x * (((x - 1) / x) * φ 0 + (1 / x) * φ x) = (x - 1) * φ 0 + φ x := by
          field_simp [hx_pos.ne']
        rw [hmul_eq] at hmul
        have habs_x : |x| = x := abs_of_pos hx_pos
        have h1 : -|φ 1 - φ 0| * |x| ≤ x * (φ 1 - φ 0) := by
          rw [habs_x, mul_comm x]
          exact mul_le_mul_of_nonneg_right (neg_abs_le _) hx_pos.le
        have h2 : -|φ 0| ≤ φ 0 := neg_abs_le _
        have h3 : |φ 1 - φ 0| * |x| ≤ K₁ * |x| :=
          mul_le_mul_of_nonneg_right
            (by dsimp only [K₁]; linarith [abs_nonneg (φ (-1) - φ 0)]) (abs_nonneg x)
        have h4 : |φ 0| ≤ K₀ := by
          dsimp only [K₀]
          linarith [abs_nonneg (φ 1), abs_nonneg (φ (-1)), abs_nonneg (φ B)]
        linarith
  let ψ : ℝ → ℝ := fun x ↦ φ x + 2 * (K₁ * |x| + K₀)
  have hK_nn : ∀ x, 0 ≤ K₁ * |x| + K₀ := fun x ↦ add_nonneg
    (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg x))
    (by
      dsimp only [K₀]
      linarith [abs_nonneg (φ 0), abs_nonneg (φ 1), abs_nonneg (φ (-1)), abs_nonneg (φ B)])
  have hψ_nn : ∀ x, 0 ≤ ψ x := fun x ↦ by dsimp only [ψ]; linarith [hφ_lb x, hK_nn x]
  have hφ_abs_le : ∀ x, |φ x| ≤ ψ x := fun x ↦ by
    dsimp only [ψ]; rw [abs_le]
    refine ⟨?_, ?_⟩ <;> linarith [hφ_lb x, hK_nn x]
  let c₀ : ℝ := 2 * f₀ 0
  have hc₀_pos : 0 < c₀ := by positivity
  have hInt_φ_c₀ : Integrable (fun x ↦ φ x * Real.exp (-c₀ * |x|)) := by
    refine (hInt_sym.const_mul (f₀ 0)⁻¹).congr (ae_of_all volume fun x ↦ ?_)
    dsimp only [c₀, f₀]
    have hf0_ne : openSupportDensity f 0 ≠ 0 := hf₀0_pos.ne'
    field_simp [hf0_ne]
  have hInt_ψ_c₀ : Integrable (fun x ↦ ψ x * Real.exp (-c₀ * |x|)) := by
    have heq : (fun x ↦ ψ x * Real.exp (-c₀ * |x|)) =
        fun x ↦ φ x * Real.exp (-c₀ * |x|) +
          (2 * K₁ / c₀) * (|x| * (c₀ * Real.exp (-c₀ * |x|))) +
          (2 * K₀ / c₀) * (c₀ * Real.exp (-c₀ * |x|)) := by
      ext x; dsimp only [ψ]; field_simp [hc₀_pos.ne']; ring
    rw [heq]
    have hsym := symmetricExpPDF_isCentered (by positivity : 0 < c₀ / 2)
    have hx_int : Integrable (fun x ↦ |x| * (c₀ * Real.exp (-c₀ * |x|))) volume := by
      have h := hsym.integrable_smul.norm.const_mul 2
      refine h.congr (ae_of_all volume fun x ↦ ?_)
      simp only [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_pos (by positivity : 0 < c₀ / 2),
        abs_of_pos (Real.exp_pos _)]
      ring_nf
    have hc_int : Integrable (fun x ↦ c₀ * Real.exp (-c₀ * |x|)) volume := by
      have h := hsym.isProbabilityDensity.integrable.const_mul 2
      refine h.congr (ae_of_all volume fun x ↦ ?_)
      ring_nf
    exact (hInt_φ_c₀.add (hx_int.const_mul (2 * K₁ / c₀))).add (hc_int.const_mul (2 * K₀ / c₀))
  have hInt_dom : ∀ {d : ℝ → ℝ} {C c : ℝ}, c₀ ≤ c → AEMeasurable d volume →
      (∀ x, 0 ≤ d x) → (∀ x, d x ≤ C * Real.exp (-c * |x|)) →
      Integrable (fun x ↦ φ x * d x) := by
    intro d C c hc hd_m hd_nn hd_le
    refine (hInt_ψ_c₀.const_mul (max C 0)).mono'
      (hφ_cont.aemeasurable.mul hd_m).aestronglyMeasurable (ae_of_all volume fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd_nn x)]
    have hexp_le : Real.exp (-c * |x|) ≤ Real.exp (-c₀ * |x|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) (abs_nonneg x))
    calc |φ x| * d x
        ≤ ψ x * (C * Real.exp (-c * |x|)) :=
          mul_le_mul (hφ_abs_le x) (hd_le x) (hd_nn x) (hψ_nn x)
      _ ≤ ψ x * (max C 0 * Real.exp (-c₀ * |x|)) :=
          mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le).trans
              (mul_le_mul_of_nonneg_left hexp_le (le_max_right C 0))) (hψ_nn x)
      _ = max C 0 * (ψ x * Real.exp (-c₀ * |x|)) := by ring
  have hInt_f₀ : Integrable (fun x ↦ φ x * f₀ x) :=
    hInt_f.congr (hf₀_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hInt_fSym : Integrable (fun x ↦ φ x * (f₀ 0 * Real.exp (-2 * f₀ 0 * |x|))) := hInt_sym
  have hInt_gSym : Integrable (fun x ↦ φ x * (g 0 * Real.exp (-2 * g 0 * |x|))) :=
    hInt_dom (c := 2 * g 0) (C := g 0) (by dsimp only [c₀]; linarith [hfg0])
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_abs))).aemeasurable)
      (fun x ↦ mul_nonneg hg0_pos.le (Real.exp_pos _).le) (fun x ↦ le_of_eq (by ring_nf))
  have hexp_neg_one_le : Real.exp (-1) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le zero_lt_two h2
  have hInt_g : Integrable (fun x ↦ φ x * g x) := by
    have hg_nn : ∀ x, 0 ≤ g x := hg_lc.isProbabilityDensity.1
    have hg_m : AEMeasurable g volume := hg_lc.isProbabilityDensity.2.1.aemeasurable
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb_pos : 0 < b := by linarith
      have h2g_le : c₀ ≤ b⁻¹ := by
        have hg0_eq : g 0 = b⁻¹ * Real.exp (-1) := by
          rw [show g 0 = twoSidedExpPDFReal 0 b 0 from rfl,
            twoSidedExpPDFReal_of_lt le_rfl hb_pos (by linarith), zero_add]
          congr 1; congr 1; field_simp [hb_pos.ne']; ring
        have hg0_le : 2 * g 0 ≤ b⁻¹ := by
          rw [hg0_eq]
          nlinarith [inv_pos.mpr hb_pos, hexp_neg_one_le]
        exact (by dsimp only [c₀]; linarith [hfg0] : c₀ ≤ 2 * g 0).trans hg0_le
      refine hInt_dom (C := b⁻¹ * Real.exp 1) h2g_le hg_m hg_nn fun x ↦ ?_
      dsimp only [g]
      have hb0 : b ≠ 0 := hb_pos.ne'
      rcases lt_or_ge x b with hxb | hxb
      · rw [twoSidedExpPDFReal_of_lt le_rfl hb_pos (by linarith), zero_add, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hb_pos.le)
        rw [mul_comm (Real.exp 1), ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : (x + 0 - b) / b = x / b - 1 := by field_simp; ring
        have h2 : -b⁻¹ * |x| + 1 = (-|x| + b) / b := by field_simp
        rw [h1, h2]
        have hdiv : x / b ≤ (-|x| + b) / b + 1 := by
          have hle : x ≤ -|x| + 2 * b := by
            rcases le_or_gt x 0 with hx0 | hx0
            · rw [abs_of_nonpos hx0]; linarith
            · rw [abs_of_pos hx0]; linarith
          have hdiv' : x / b ≤ (-|x| + 2 * b) / b :=
            (div_le_div_iff_of_pos_right hb_pos).mpr hle
          have hsplit : (-|x| + 2 * b) / b = (-|x| + b) / b + 1 := by field_simp; ring
          linarith
        linarith
      · rw [twoSidedExpPDFReal_zero_left_of_le hb_pos hxb]
        exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hb_pos.le) (Real.exp_pos _).le)
          (Real.exp_pos _).le
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have h2g_le : c₀ ≤ a⁻¹ := by
          have hg0_eq : g 0 = a⁻¹ * Real.exp (-1) := by
            rw [show g 0 = twoSidedExpPDFReal a 0 0 from rfl,
              twoSidedExpPDFReal_of_le ha_pos le_rfl (by linarith), add_zero]
            congr 1; congr 1; field_simp [ha_pos.ne']; ring
          have hg0_le : 2 * g 0 ≤ a⁻¹ := by
            rw [hg0_eq]
            nlinarith [inv_pos.mpr ha_pos, hexp_neg_one_le]
          exact (by dsimp only [c₀]; linarith [hfg0] : c₀ ≤ 2 * g 0).trans hg0_le
        refine hInt_dom (C := a⁻¹ * Real.exp 1) h2g_le hg_m hg_nn fun x ↦ ?_
        dsimp only [g]
        have ha0 : a ≠ 0 := ha_pos.ne'
        rcases lt_or_ge x (-a) with hax | hax
        · rw [twoSidedExpPDFReal_zero_right_of_lt ha_pos (by linarith)]
          exact mul_nonneg (mul_nonneg (inv_nonneg.mpr ha_pos.le) (Real.exp_pos _).le)
            (Real.exp_pos _).le
        · rw [twoSidedExpPDFReal_of_le ha_pos le_rfl (by linarith), add_zero, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ha_pos.le)
          rw [mul_comm (Real.exp 1), ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 : -(x + a - 0) / a = -x / a - 1 := by field_simp; ring
          have h2 : -a⁻¹ * |x| + 1 = (-|x| + a) / a := by field_simp
          rw [h1, h2]
          have hdiv : -x / a ≤ (-|x| + a) / a + 1 := by
            have hle : -x ≤ -|x| + 2 * a := by
              rcases le_or_gt x 0 with hx0 | hx0
              · rw [abs_of_nonpos hx0]; linarith
              · rw [abs_of_pos hx0]; linarith
            have hdiv' : -x / a ≤ (-|x| + 2 * a) / a :=
              (div_le_div_iff_of_pos_right ha_pos).mpr hle
            have hsplit : (-|x| + 2 * a) / a = (-|x| + a) / a + 1 := by field_simp; ring
            linarith
          linarith
      · let c := min a⁻¹ b⁻¹
        have hc_pos : 0 < c := lt_min (inv_pos.mpr ha_pos) (inv_pos.mpr hb_pos)
        have h2g_le : c₀ ≤ c := by
          have hg0_le : 2 * g 0 ≤ c := by
            rcases le_or_gt a b with hab_le | hba_lt
            · have hc_eq : c = b⁻¹ := min_eq_right (inv_anti₀ ha_pos hab_le)
              have hu_mem : a / b ∈ Icc (0 : ℝ) 1 :=
                ⟨div_nonneg ha_pos.le hb_pos.le, (div_le_one hb_pos).mpr hab_le⟩
              have hmono := strictMonoOn_exp_div_one_add.monotoneOn hu_mem
                (right_mem_Icc.mpr zero_le_one) hu_mem.2
              have hval1 : Real.exp (-1) * (Real.exp 1 / (1 + 1)) = 1 / 2 := by
                rw [mul_div_assoc', ← Real.exp_add, neg_add_cancel, Real.exp_zero]; norm_num
              rw [hval1] at hmono
              have hg0_eq : g 0 = b⁻¹ * (Real.exp (-1) * (Real.exp (a / b) / (1 + a / b))) := by
                rcases eq_or_lt_of_le hab_le with rfl | hab_lt
                · rw [show g 0 = twoSidedExpPDFReal a a 0 from rfl,
                    twoSidedExpPDFReal_of_le ha_pos ha_pos.le (by linarith)]
                  have ha0 : a ≠ 0 := ha_pos.ne'
                  rw [div_self ha0, show -(0 + a - a) / a = (0 : ℝ) by ring, Real.exp_zero,
                    mul_one, mul_div_assoc', ← Real.exp_add, neg_add_cancel, Real.exp_zero]
                  field_simp
                · rw [show g 0 = twoSidedExpPDFReal a b 0 from rfl,
                    twoSidedExpPDFReal_of_lt ha_pos.le hb_pos (by linarith)]
                  have hb0 : b ≠ 0 := hb_pos.ne'
                  have hexp_eq :
                      Real.exp ((0 + a - b) / b) = Real.exp (-1) * Real.exp (a / b) := by
                    rw [← Real.exp_add]; congr 1; field_simp; ring
                  rw [hexp_eq]
                  field_simp; ring
              rw [hc_eq, hg0_eq]
              nlinarith [inv_pos.mpr hb_pos, hmono]
            · have hc_eq : c = a⁻¹ := min_eq_left (inv_anti₀ hb_pos hba_lt.le)
              have hu_mem : b / a ∈ Icc (0 : ℝ) 1 :=
                ⟨div_nonneg hb_pos.le ha_pos.le, (div_le_one ha_pos).mpr hba_lt.le⟩
              have hmono := strictMonoOn_exp_div_one_add.monotoneOn hu_mem
                (right_mem_Icc.mpr zero_le_one) hu_mem.2
              have hval1 : Real.exp (-1) * (Real.exp 1 / (1 + 1)) = 1 / 2 := by
                rw [mul_div_assoc', ← Real.exp_add, neg_add_cancel, Real.exp_zero]; norm_num
              rw [hval1] at hmono
              have hg0_eq : g 0 = a⁻¹ * (Real.exp (-1) * (Real.exp (b / a) / (1 + b / a))) := by
                rw [show g 0 = twoSidedExpPDFReal a b 0 from rfl,
                  twoSidedExpPDFReal_of_le ha_pos hb_pos.le (by linarith)]
                have ha0 : a ≠ 0 := ha_pos.ne'
                have hexp_eq : Real.exp (-(0 + a - b) / a) = Real.exp (-1) * Real.exp (b / a) := by
                  rw [← Real.exp_add]; congr 1; field_simp; ring
                rw [hexp_eq]
                field_simp
              rw [hc_eq, hg0_eq]
              nlinarith [inv_pos.mpr ha_pos, hmono]
          exact (by dsimp only [c₀]; linarith [hfg0] : c₀ ≤ 2 * g 0).trans hg0_le
        let K := |a - b| * ((min a b)⁻¹ + c)
        refine hInt_dom (C := (a + b)⁻¹ * Real.exp K) h2g_le hg_m hg_nn fun x ↦ ?_
        dsimp only [g]
        have hmin_pos : 0 < min a b := lt_min ha_pos hb_pos
        have hK_a : (b - a) / a ≤ K := by
          have h1 : (b - a) / a ≤ |a - b| * (min a b)⁻¹ := by
            rw [div_eq_mul_inv, abs_sub_comm]
            exact mul_le_mul (le_abs_self _)
              (inv_anti₀ hmin_pos (min_le_left a b))
              (inv_nonneg.mpr ha_pos.le) (abs_nonneg _)
          have h2 : 0 ≤ |a - b| * c := mul_nonneg (abs_nonneg _) hc_pos.le
          dsimp only [K]; linarith
        have hK_b : (a - b) / b ≤ K := by
          have h1 : (a - b) / b ≤ |a - b| * (min a b)⁻¹ := by
            rw [div_eq_mul_inv]
            exact mul_le_mul (le_abs_self _)
              (inv_anti₀ hmin_pos (min_le_right a b))
              (inv_nonneg.mpr hb_pos.le) (abs_nonneg _)
          have h2 : 0 ≤ |a - b| * c := mul_nonneg (abs_nonneg _) hc_pos.le
          dsimp only [K]; linarith
        have hK_c : c * |a - b| ≤ K := by
          have h1 : 0 ≤ |a - b| * (min a b)⁻¹ :=
            mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hmin_pos.le)
          dsimp only [K]; linarith
        rcases lt_or_ge x (-(a - b)) with hx | hx
        · rw [twoSidedExpPDFReal_of_lt ha_pos.le hb_pos hx, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hab_pos.le)
          rw [mul_comm (Real.exp K), ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          dsimp only
          rcases le_or_gt x 0 with hx0 | hx0
          · rw [abs_of_nonpos hx0]
            have hle : c ≤ b⁻¹ := min_le_right _ _
            have h1 : -b⁻¹ * -x ≤ -c * -x :=
              mul_le_mul_of_nonneg_right (neg_le_neg hle) (by linarith)
            have h2 : (x + a - b) / b = -b⁻¹ * -x + (a - b) / b := by
              field_simp [hb_pos.ne']; ring
            linarith
          · rw [abs_of_pos hx0]
            have h1 : (x + a - b) / b ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) hb_pos.le
            have h2 : x ≤ |a - b| := (by linarith : x ≤ b - a).trans (by
              rw [abs_sub_comm]; exact le_abs_self _)
            have h3 : -c * x ≥ -K := by nlinarith [hc_pos]
            linarith
        · rw [twoSidedExpPDFReal_of_le ha_pos hb_pos.le hx, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hab_pos.le)
          rw [mul_comm (Real.exp K), ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          dsimp only
          rcases le_or_gt 0 x with hx0 | hx0
          · rw [abs_of_nonneg hx0]
            have hle : c ≤ a⁻¹ := min_le_left _ _
            have h1 : -a⁻¹ * x ≤ -c * x :=
              mul_le_mul_of_nonneg_right (neg_le_neg hle) hx0
            have h2 : -(x + a - b) / a = -a⁻¹ * x + (b - a) / a := by
              field_simp [ha_pos.ne']; ring
            linarith
          · rw [abs_of_neg hx0]
            have h1 : -(x + a - b) / a ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) ha_pos.le
            have h2 : -x ≤ |a - b| := (by linarith : -x ≤ a - b).trans (le_abs_self _)
            have h3 : -c * -x ≥ -K := by nlinarith [hc_pos]
            linarith
  have hstep1 : ∫ x, φ x * f x ≤ ∫ x, φ x * g x := by
    have heq : ∫ x, φ x * f x = ∫ x, φ x * f₀ x :=
      integral_congr_ae (hf₀_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [heq]
    let φ₁ : ℝ → ℝ := fun x ↦ φ x - φ 0
    have hφ₁_conv : ConvexOn ℝ univ φ₁ := hφ_conv.add (convexOn_const (-φ 0) convex_univ)
    let ψ_pos : ℝ → ℝ := fun x ↦ if 0 < x then φ₁ x else 0
    let ψ_neg : ℝ → ℝ := fun x ↦ if x < 0 then φ₁ x else 0
    have hInt_φ₁_f₀ : Integrable (fun x ↦ φ₁ x * f₀ x) := by
      have hsub : (fun x ↦ φ₁ x * f₀ x) = fun x ↦ φ x * f₀ x - φ 0 * f₀ x := by
        ext x; dsimp only [φ₁]; ring
      rw [hsub]
      exact hInt_f₀.sub (hf₀_lc.isProbabilityDensity.2.1.const_mul (φ 0))
    have hInt_φ₁_g : Integrable (fun x ↦ φ₁ x * g x) := by
      have hsub : (fun x ↦ φ₁ x * g x) = fun x ↦ φ x * g x - φ 0 * g x := by
        ext x; dsimp only [φ₁]; ring
      rw [hsub]
      exact hInt_g.sub (hg_lc.isProbabilityDensity.2.1.const_mul (φ 0))
    have hInt_pos_f₀ : Integrable (fun x ↦ ψ_pos x * f₀ x) := by
      have heq' : (fun x ↦ ψ_pos x * f₀ x) = (Ioi (0 : ℝ)).indicator fun x ↦ φ₁ x * f₀ x := by
        ext x; dsimp only [ψ_pos, indicator]
        by_cases hx : 0 < x
        · rw [ite_eq_left hx, ite_eq_left (mem_Ioi.mpr hx)]
        · rw [ite_eq_right hx, ite_eq_right (show x ∉ Ioi (0 : ℝ) from hx), zero_mul]
      rw [heq']; exact hInt_φ₁_f₀.indicator measurableSet_Ioi
    have hInt_pos_g : Integrable (fun x ↦ ψ_pos x * g x) := by
      have heq' : (fun x ↦ ψ_pos x * g x) = (Ioi (0 : ℝ)).indicator fun x ↦ φ₁ x * g x := by
        ext x; dsimp only [ψ_pos, indicator]
        by_cases hx : 0 < x
        · rw [ite_eq_left hx, ite_eq_left (mem_Ioi.mpr hx)]
        · rw [ite_eq_right hx, ite_eq_right (show x ∉ Ioi (0 : ℝ) from hx), zero_mul]
      rw [heq']; exact hInt_φ₁_g.indicator measurableSet_Ioi
    have hInt_neg_f₀ : Integrable (fun x ↦ ψ_neg x * f₀ x) := by
      have heq' : (fun x ↦ ψ_neg x * f₀ x) = (Iio (0 : ℝ)).indicator fun x ↦ φ₁ x * f₀ x := by
        ext x; dsimp only [ψ_neg, indicator]
        by_cases hx : x < 0
        · rw [ite_eq_left hx, ite_eq_left (mem_Iio.mpr hx)]
        · rw [ite_eq_right hx, ite_eq_right (show x ∉ Iio (0 : ℝ) from hx), zero_mul]
      rw [heq']; exact hInt_φ₁_f₀.indicator measurableSet_Iio
    have hInt_neg_g : Integrable (fun x ↦ ψ_neg x * g x) := by
      have heq' : (fun x ↦ ψ_neg x * g x) = (Iio (0 : ℝ)).indicator fun x ↦ φ₁ x * g x := by
        ext x; dsimp only [ψ_neg, indicator]
        by_cases hx : x < 0
        · rw [ite_eq_left hx, ite_eq_left (mem_Iio.mpr hx)]
        · rw [ite_eq_right hx, ite_eq_right (show x ∉ Iio (0 : ℝ) from hx), zero_mul]
      rw [heq']; exact hInt_φ₁_g.indicator measurableSet_Iio
    have hpos_le : ∫ x, ψ_pos x * f₀ x ≤ ∫ x, ψ_pos x * g x :=
      integral_convex_Ioi_le_twoSidedExp_density hf₀_cent hf₀_lc ha hb hIoi habs
        ((hφ₁_conv.subset (subset_univ _) (convex_Ioi 0)).congr fun x hx ↦
          (ite_eq_left (mem_Ioi.mp hx)).symm)
        (fun x hx ↦ ite_eq_right (not_lt.mpr hx)) hInt_pos_f₀ hInt_pos_g
    have hneg_le : ∫ x, ψ_neg x * f₀ x ≤ ∫ x, ψ_neg x * g x := by
      let fR : ℝ → ℝ := fun x ↦ f₀ (-x)
      let ψR : ℝ → ℝ := fun x ↦ ψ_neg (-x)
      have hIoiR : (twoSidedExpMeasure b a).real (Ioi 0) = ∫ x in Ioi 0, fR x := by
        rw [twoSidedExpMeasure_real_Ioi_swap b a]
        have hsum_g := twoSidedExpMeasure_real_Iio_add_Ioi a b
          (ha := ha) (hb := hb) (hab := hab_pos)
        have hsum_f := density_Iio_add_Ioi_eq_one hf₀_lc
        have h0 := integral_comp_neg_Ioi (c := (0 : ℝ)) f₀
        simp only [neg_zero] at h0
        rw [setIntegral_congr_set Iio_ae_eq_Iic.symm] at h0
        have hIio : ∫ x in Iio 0, f₀ x = (twoSidedExpMeasure a b).real (Iio 0) := by linarith [hIoi]
        rw [show ∫ x in Ioi 0, fR x = ∫ x in Iio 0, f₀ x from h0, hIio]
      have habsR : ∫ x, |x| ∂twoSidedExpMeasure b a = ∫ x, |x| * fR x := by
        have h1 : ∫ x, |x| ∂twoSidedExpMeasure b a = ∫ x, |x| ∂twoSidedExpMeasure a b := by
          rw [← map_neg_twoSidedExpMeasure a b,
            integral_map measurable_neg.aemeasurable measurable_abs_real_fra.aestronglyMeasurable]
          simp_rw [abs_neg]
        have h2 : ∫ x, |x| * fR x = ∫ x, |x| * f₀ x := by
          have h := (Measure.measurePreserving_neg volume).integral_comp
            (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x ↦ |x| * f₀ x)
          simpa [fR, abs_neg] using h
        rw [h1, h2, habs]
      have hψR_conv : ConvexOn ℝ (Ioi 0) ψR := by
        have hlin := hφ₁_conv.comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
        refine (hlin.subset (subset_univ _) (convex_Ioi 0)).congr fun x hx ↦ ?_
        dsimp only [ψR, ψ_neg, Function.comp_apply, LinearMap.neg_apply, LinearMap.id_apply]
        have hx0 : 0 < x := hx
        exact (ite_eq_left (by linarith)).symm
      have hInt_ψR_fR : Integrable (fun x ↦ ψR x * fR x) := by
        have h := (Measure.measurePreserving_neg volume).integrable_comp_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding (g := fun x ↦ ψ_neg x * f₀ x)
        exact h.mpr hInt_neg_f₀
      have hInt_ψR_gR : Integrable (fun x ↦ ψR x * twoSidedExpPDFReal b a x) := by
        have h := (Measure.measurePreserving_neg volume).integrable_comp_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding (g := fun x ↦ ψ_neg x * g x)
        refine (h.mpr hInt_neg_g).congr ?_
        filter_upwards [twoSidedExpPDFReal_neg_ae a b] with x hx
        dsimp only [ψR, g, Function.comp_apply] at hx ⊢
        rw [hx]
      have hR_le := integral_convex_Ioi_le_twoSidedExp_density
        (isCenteredDensity_comp_neg hf₀_cent) (isLogConcaveDensity_comp_neg hf₀_lc)
        hb ha hIoiR habsR hψR_conv (fun x hx ↦ ite_eq_right (by linarith)) hInt_ψR_fR hInt_ψR_gR
      have hLHS_R : ∫ x, ψR x * fR x = ∫ x, ψ_neg x * f₀ x :=
        (Measure.measurePreserving_neg volume).integral_comp
          (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x ↦ ψ_neg x * f₀ x)
      have hRHS_R : ∫ x, ψR x * twoSidedExpPDFReal b a x = ∫ x, ψ_neg x * g x := by
        have h := (Measure.measurePreserving_neg volume).integral_comp
          (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x ↦ ψ_neg x * g x)
        refine (integral_congr_ae ?_).trans h
        filter_upwards [twoSidedExpPDFReal_neg_ae a b] with x hx
        dsimp only [ψR, g, Function.comp_apply] at hx ⊢
        rw [hx]
      linarith
    have hdecomp_f₀ : ∫ x, φ x * f₀ x =
        (∫ x, ψ_pos x * f₀ x) + (∫ x, ψ_neg x * f₀ x) + φ 0 := by
      have heq1 : (fun x ↦ φ x * f₀ x) =
          fun x ↦ (ψ_pos x * f₀ x + ψ_neg x * f₀ x) + φ 0 * f₀ x := by
        ext x; dsimp only [ψ_pos, ψ_neg]
        split_ifs with h1 h2
        · exfalso; linarith
        · simp only [φ₁]; ring
        · simp only [φ₁]; ring
        · have hx0 : x = 0 := by linarith
          subst hx0; simp
      rw [heq1, integral_add (f := fun x ↦ ψ_pos x * f₀ x + ψ_neg x * f₀ x)
        (g := fun x ↦ φ 0 * f₀ x) (hInt_pos_f₀.add hInt_neg_f₀)
        (hf₀_lc.isProbabilityDensity.2.1.const_mul (φ 0)),
        integral_add hInt_pos_f₀ hInt_neg_f₀, integral_const_mul,
        hf₀_lc.isProbabilityDensity.2.2, mul_one]
    have hdecomp_g : ∫ x, φ x * g x =
        (∫ x, ψ_pos x * g x) + (∫ x, ψ_neg x * g x) + φ 0 := by
      have heq1 : (fun x ↦ φ x * g x) =
          fun x ↦ (ψ_pos x * g x + ψ_neg x * g x) + φ 0 * g x := by
        ext x; dsimp only [ψ_pos, ψ_neg]
        split_ifs with h1 h2
        · exfalso; linarith
        · simp only [φ₁]; ring
        · simp only [φ₁]; ring
        · have hx0 : x = 0 := by linarith
          subst hx0; simp
      rw [heq1, integral_add (f := fun x ↦ ψ_pos x * g x + ψ_neg x * g x)
        (g := fun x ↦ φ 0 * g x) (hInt_pos_g.add hInt_neg_g)
        (hg_lc.isProbabilityDensity.2.1.const_mul (φ 0)),
        integral_add hInt_pos_g hInt_neg_g, integral_const_mul,
        hg_lc.isProbabilityDensity.2.2, mul_one]
    linarith
  have hstep2 : ∫ x, φ x * g x ≤ ∫ x, φ x * (g 0 * Real.exp (-2 * g 0 * |x|)) :=
    integral_convex_twoSidedExp_le_symmetric ha hb hab_pos hφ_conv hInt_g hInt_gSym
  have hstep3 : ∫ x, φ x * (g 0 * Real.exp (-2 * g 0 * |x|)) ≤
      ∫ x, φ x * (f₀ 0 * Real.exp (-2 * f₀ 0 * |x|)) :=
    integral_convex_symmetricExp_mono hf₀0_pos hfg0 hφ_conv hInt_fSym hInt_gSym
  exact hstep1.trans (hstep2.trans hstep3)

/-- Corollary `cor:Fra` (upper bound `(6)` of Fradelizi 1999) for a centered log-concave
probability density `f : ℝ → ℝ`:
`∫ x, φ x * f x ≤ ∫ x, φ x * (f 0 * Real.exp (-2 * f 0 * |x|))`. -/
theorem integral_convex_le_symmetricExp_origin {f : ℝ → ℝ} {φ : ℝ → ℝ}
    (hcent : IsCenteredDensity f) (hlc : IsLogConcaveDensity f) (hφ_conv : ConvexOn ℝ univ φ)
    (hInt_f : Integrable (fun x ↦ φ x * f x))
    (hInt_sym : Integrable (fun x ↦ φ x * (f 0 * Real.exp (-2 * f 0 * |x|)))) :
    ∫ x, φ x * f x ≤ ∫ x, φ x * (f 0 * Real.exp (-2 * f 0 * |x|)) := by
  have heq0 : openSupportDensity f 0 = f 0 := openSupportDensity_zero_eq hcent hlc
  rw [← heq0]
  rw [← heq0] at hInt_sym
  exact integral_convex_le_symmetricExp_openSupport hcent hlc hφ_conv hInt_f hInt_sym

end Papers.arxiv_2505_00944
