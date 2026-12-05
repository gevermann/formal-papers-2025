module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Min Huang, Yu Lin, Xiang-Sheng Wang,
   R. Wong, "Error bounds for the asymptotic expansions of the Jacobi polynomials",
   arXiv:2508.04520, https://arxiv.org/abs/2508.04520. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2508.04520/README.md.
-/

public import Papers.arxiv_2508_04520.OuterContour
public import Papers.arxiv_2508_04520.Lauwerier

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Outer-Region Keyhole Cauchy Bridge and Remainder Kernel Bounds

Establishes the log-polar rectangle approximation to `outerKeyholeIntegral`, the keyhole Cauchy
formula for `outerAmplitude α β γ (outerSteepestZ γ u) / deriv (outerW γ) (outerSteepestZ γ u)`,
the keyhole identity for `asymptoticCoeffReal α β j (Real.exp γ)`, the geometric-series expansion
with `outerRemainderKernel`, and the explicit norm bounds of Lemma 3 under standard Lean axioms.

## Source correspondence
* `Jacobi-polynomials-leading-term.tex` (`arXiv:2508.04520v1`),
  Section 2.2 (`\label{Eq:ginu}`, `\label{Eq:Aj1}`, `\label{Eq:Cpu1}`, `\label{Eq:I2juer+}`,
  lines 445–540) and Lemma 3 (`\label{Le:Cpo}`, `\label{Eq:Cp}`, `\label{Eq:erAj}`,
  `\label{Eq:eringg}`, `\label{Eq:Mg}`, lines 679–765).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2508_04520

/-! ### Section 1: Log-Polar Rectangle Contour and Winding Number -/

private def outerLogPolar (γ : ℝ) (ζ : ℂ) : ℂ := (Real.cosh γ : ℂ) + Complex.exp ζ
private def outerRectCorner1 (γ θ₀ : ℝ) : ℂ :=
  (Real.log (outerInnerRadius γ) : ℂ) - Complex.I * (θ₀ : ℂ)
private def outerRectCorner2 (γ θ₀ : ℝ) : ℂ :=
  (Real.log (outerOuterRadius γ) : ℂ) + Complex.I * (θ₀ : ℂ)
private def outerLogPolarCurve (γ θ₀ : ℝ) (s : ℝ) : ℂ :=
  outerLogPolar γ (Complex.rectBoundary (outerRectCorner1 γ θ₀) (outerRectCorner2 γ θ₀) s)
private def logPolarStrip : Set ℂ := {ζ : ℂ | -Real.pi < ζ.im ∧ ζ.im < Real.pi}
private theorem two_pi_I_ne_zero : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
private theorem isOpen_logPolarStrip : IsOpen logPolarStrip :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

private theorem starConvex_logPolarStrip : StarConvex ℝ (0 : ℂ) logPolarStrip :=
    fun ζ hζ _ b _ hb _ ↦ by
  simp only [logPolarStrip, Set.mem_ofPred_eq, smul_zero, zero_add, Complex.real_smul,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rcases eq_or_lt_of_le hb with rfl | _
  · simp [Real.pi_pos]
  · exact ⟨by nlinarith [hζ.1, Real.pi_pos], by nlinarith [hζ.2, Real.pi_pos]⟩
private theorem exp_injOn_logPolarStrip {ζ ξ : ℂ} (hζ : ζ ∈ logPolarStrip)
    (hξ : ξ ∈ logPolarStrip) (h : Complex.exp ζ = Complex.exp ξ) : ζ = ξ := by
  rw [← Complex.log_exp hζ.1 hζ.2.le, ← Complex.log_exp hξ.1 hξ.2.le, h]
private theorem outerLogPolar_mem_outerSlitDomain {γ : ℝ} {ζ : ℂ} (hζ : ζ ∈ logPolarStrip) :
    outerLogPolar γ ζ ∈ outerSlitDomain γ := by
  rw [mem_outerSlitDomain_iff, outerLogPolar]
  by_cases him0 : ζ.im = 0
  · right; rw [Complex.add_re, Complex.ofReal_re, Complex.exp_re, him0, Real.cos_zero, mul_one]
    linarith [Real.exp_pos ζ.re]
  · left; rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.exp_im]
    exact mul_ne_zero (Real.exp_pos ζ.re).ne' ((lt_or_gt_of_ne him0).elim
      (fun h ↦ (Real.sin_neg_of_neg_of_neg_pi_lt h hζ.1).ne)
      (fun h ↦ (Real.sin_pos_of_pos_of_lt_pi h hζ.2).ne'))
private theorem rect_mem_logPolarStrip {γ θ₀ : ℝ} {ζ : ℂ} (hθ0 : 0 < θ₀) (hθpi : θ₀ < Real.pi)
    (hζ : ζ ∈ Complex.Rectangle (outerRectCorner1 γ θ₀) (outerRectCorner2 γ θ₀)) :
    ζ ∈ logPolarStrip := by
  have him : ζ.im ∈ Set.uIcc (-θ₀) θ₀ := by
    simpa [Complex.Rectangle, Complex.mem_reProdIm, outerRectCorner1, outerRectCorner2] using hζ.2
  rw [Set.uIcc_of_le (by linarith)] at him; exact ⟨by linarith [him.1], by linarith [him.2]⟩
private theorem frontier_rect_dichotomy {γ θ₀ : ℝ} {ζ : ℂ} (hγ : 0 < γ) (hθ0 : 0 < θ₀)
    (hζ : ζ ∈ frontier (Complex.Rectangle (outerRectCorner1 γ θ₀) (outerRectCorner2 γ θ₀))) :
    (Real.exp ζ.re ∈ Set.Icc (outerInnerRadius γ) (outerOuterRadius γ) ∧ (ζ.im = -θ₀ ∨ ζ.im = θ₀)) ∨
      ((Real.exp ζ.re = outerInnerRadius γ ∨ Real.exp ζ.re = outerOuterRadius γ) ∧
        ζ.im ∈ Set.Icc (-θ₀) θ₀) := by
  have hlog_le := Real.log_le_log (outerInnerRadius_pos hγ)
    ((outerInnerRadius_lt_sinh hγ).trans (sinh_lt_outerOuterRadius γ)).le
  simp only [Complex.frontier_rectangle, outerRectCorner1, outerRectCorner2, Complex.sub_re,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im, zero_mul, mul_zero,
    one_mul, sub_zero, add_zero, zero_add, zero_sub, Set.uIcc_of_le hlog_le,
    Set.uIcc_of_le (by linarith : -θ₀ ≤ θ₀), Set.mem_union, Complex.mem_reProdIm,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hζ
  rcases hζ with ⟨hre, him⟩ | ⟨hre, him⟩
  · exact Or.inl ⟨⟨(Real.exp_log (outerInnerRadius_pos hγ)).symm.trans_le
      (Real.exp_le_exp.mpr hre.1),
      (Real.exp_le_exp.mpr hre.2).trans_eq (Real.exp_log (outerOuterRadius_pos γ))⟩, him⟩
  · exact Or.inr ⟨hre.elim (fun h ↦ Or.inl (by rw [h, Real.exp_log (outerInnerRadius_pos hγ)]))
      (fun h ↦ Or.inr (by rw [h, Real.exp_log (outerOuterRadius_pos γ)])), him⟩
private theorem outerLogPolar_eq_outerArcParam (γ : ℝ) (ζ : ℂ) :
    outerLogPolar γ ζ = outerArcParam γ (Real.exp ζ.re) ζ.im := by
  rw [outerLogPolar, outerArcParam_def]; nth_rw 1 [← Complex.re_add_im ζ]
  rw [Complex.exp_add, Complex.ofReal_exp, mul_comm Complex.I]
private theorem isPiecewiseC1On_outerLogPolarCurve (γ θ₀ : ℝ) :
    TauCeti.IsPiecewiseC1On (outerLogPolarCurve γ θ₀) 0 4 :=
  (contDiff_const.add (Complex.contDiff_exp (𝕜 := ℝ))).contDiffOn.comp_isPiecewiseC1On
    (Complex.isPiecewiseC1On_rectBoundary _ _) (Set.mapsTo_univ _ _)
private theorem outerLogPolarCurve_mem_outerSlitDomain {γ θ₀ : ℝ}
    (hθ0 : 0 < θ₀) (hθpi : θ₀ < Real.pi) (s : ℝ) :
    outerLogPolarCurve γ θ₀ s ∈ outerSlitDomain γ :=
  outerLogPolar_mem_outerSlitDomain
    (rect_mem_logPolarStrip hθ0 hθpi (Complex.rectBoundary_mem_rectangle s))
private theorem outerLogPolarCurve_ne_of_mem_rect {γ θ₀ : ℝ} {ζ₀ : ℂ}
    (hθ0 : 0 < θ₀) (hθpi : θ₀ < Real.pi) (hζ₀ : ζ₀ ∈ logPolarStrip)
    (hrect : ζ₀ ∈ Set.Ioo (outerRectCorner1 γ θ₀).re (outerRectCorner2 γ θ₀).re ×ℂ
      Set.Ioo (outerRectCorner1 γ θ₀).im (outerRectCorner2 γ θ₀).im) :
    ∀ s ∈ Set.uIcc 0 4, outerLogPolarCurve γ θ₀ s ≠ outerLogPolar γ ζ₀ := fun s _ h ↦ by
  have hinj := exp_injOn_logPolarStrip
    (rect_mem_logPolarStrip hθ0 hθpi (Complex.rectBoundary_mem_rectangle s)) hζ₀
    (add_left_cancel (show outerLogPolar γ _ = outerLogPolar γ ζ₀ from h))
  exact Set.disjoint_left.mp disjoint_interior_frontier
    ((Complex.interior_rectangle (hrect.1.1.trans hrect.1.2).le
      (hrect.2.1.trans hrect.2.2).le).symm ▸ hrect) (hinj ▸ Complex.rectBoundary_mem_frontier s)
private theorem ae_deriv_outerLogPolarCurve (γ θ₀ : ℝ) :
    ∀ᵐ s ∂volume.restrict (Set.uIoc 0 4), deriv (outerLogPolarCurve γ θ₀) s =
      deriv (Complex.rectBoundary (outerRectCorner1 γ θ₀) (outerRectCorner2 γ θ₀)) s *
        Complex.exp (Complex.rectBoundary (outerRectCorner1 γ θ₀) (outerRectCorner2 γ θ₀) s) := by
  set r := Complex.rectBoundary (outerRectCorner1 γ θ₀) (outerRectCorner2 γ θ₀)
  obtain ⟨p, hp⟩ := (Complex.isPiecewiseC1On_rectBoundary (outerRectCorner1 γ θ₀)
    (outerRectCorner2 γ θ₀)).exists_finset_differentiableAt
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [compl_mem_ae_iff.mpr
    (Set.Finite.measure_zero (p.finite_toSet.union (by simp : ({0, 4} : Set ℝ).Finite)) volume)]
    with s hs hsu
  rw [Set.uIoc_of_le (by norm_num)] at hsu
  have hs_ioo : s ∈ Set.Ioo (min (0 : ℝ) 4) (max (0 : ℝ) 4) \ (↑p : Set ℝ) := by
    rw [min_eq_left (by norm_num), max_eq_right (by norm_num)]
    exact ⟨⟨hsu.1, lt_of_le_of_ne hsu.2 fun h4 ↦ hs (Or.inr (by simp [h4]))⟩, fun h ↦ hs (Or.inl h)⟩
  have hcomp := (((Complex.hasDerivAt_exp (r s)).const_add (Real.cosh γ : ℂ)).scomp s
    (hp s hs_ioo).hasDerivAt).deriv
  change deriv (outerLogPolar γ ∘ r) s = deriv r s * Complex.exp (r s); rwa [smul_eq_mul] at hcomp
private theorem contourIntegral_outerLogPolarCurve {γ θ₀ : ℝ} {F : ℂ → ℂ} (hγ : 0 < γ)
    (hF : ContinuousOn F (outerLogPolar γ '' frontier
      (Complex.Rectangle (outerRectCorner1 γ θ₀) (outerRectCorner2 γ θ₀)))) :
    (∫ s in (0 : ℝ)..4, deriv (outerLogPolarCurve γ θ₀) s • F (outerLogPolarCurve γ θ₀ s)) =
      (∫ t in (Real.cosh γ - outerOuterRadius γ)..(Real.cosh γ - outerInnerRadius γ),
          Complex.exp (-Complex.I * (θ₀ : ℂ)) * F (outerArcParam γ (Real.cosh γ - t) (-θ₀))) +
      (∫ t in (Real.cosh γ - outerOuterRadius γ)..(Real.cosh γ - outerInnerRadius γ),
          (-Complex.exp (Complex.I * (θ₀ : ℂ))) * F (outerArcParam γ (Real.cosh γ - t) θ₀)) +
      (∫ y in (-θ₀)..θ₀, deriv (outerArcParam γ (outerOuterRadius γ)) y *
          F (outerArcParam γ (outerOuterRadius γ) y)) -
      (∫ y in (-θ₀)..θ₀, deriv (outerArcParam γ (outerInnerRadius γ)) y *
          F (outerArcParam γ (outerInnerRadius γ) y)) := by
  set z₁ := outerRectCorner1 γ θ₀; set z₂ := outerRectCorner2 γ θ₀
  let G : ℂ → ℂ := fun ζ ↦ Complex.exp ζ * F (outerLogPolar γ ζ)
  have hG_cont : ContinuousOn G (frontier (z₁.Rectangle z₂)) :=
    Complex.continuous_exp.continuousOn.mul
      (hF.comp (continuous_const.add Complex.continuous_exp).continuousOn (Set.mapsTo_image _ _))
  have hae : (fun s ↦ deriv (outerLogPolarCurve γ θ₀) s • F (outerLogPolarCurve γ θ₀ s)) =ᵐ[
      volume.restrict (Set.uIoc 0 4)]
      (fun s ↦ deriv (Complex.rectBoundary z₁ z₂) s • G (Complex.rectBoundary z₁ z₂ s)) := by
    filter_upwards [ae_deriv_outerLogPolarCurve γ θ₀] with s hs
    simp only [outerLogPolarCurve, G, smul_eq_mul, z₁, z₂]; rw [hs, mul_assoc]
  rw [intervalIntegral.integral_congr_ae_restrict hae, Complex.integral_rectBoundary hG_cont,
    show z₁.re = Real.log (outerInnerRadius γ) by simp [z₁, outerRectCorner1],
    show z₂.re = Real.log (outerOuterRadius γ) by simp [z₂, outerRectCorner2],
    show z₁.im = -θ₀ by simp [z₁, outerRectCorner1],
    show z₂.im = θ₀ by simp [z₂, outerRectCorner2] ]
  set a₁ := Real.log (outerInnerRadius γ); set a₂ := Real.log (outerOuterRadius γ)
  have hrx := outerInnerRadius_pos hγ; have hro := outerOuterRadius_pos γ
  have hhoriz (ϑ : ℝ) : (∫ x in a₁..a₂, G ((x : ℂ) + (ϑ : ℂ) * Complex.I)) =
      ∫ t in (Real.cosh γ - outerOuterRadius γ)..(Real.cosh γ - outerInnerRadius γ),
        Complex.exp (Complex.I * (ϑ : ℂ)) * F (outerArcParam γ (Real.cosh γ - t) ϑ) := by
    let g_h : ℝ → ℂ := fun t ↦
      -Complex.exp (Complex.I * (ϑ : ℂ)) * F (outerArcParam γ (Real.cosh γ - t) ϑ)
    have hcov := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
      (a := a₁) (b := a₂) (f := fun x : ℝ ↦ Real.cosh γ - Real.exp x)
      (f' := fun x : ℝ ↦ -Real.exp x) (g := g_h)
      (continuous_const.sub Real.continuous_exp).continuousOn
      (fun x _ ↦ (Real.hasDerivAt_exp x).const_sub (Real.cosh γ))
      (fun x _ ↦ by linarith [Real.exp_pos x])
    rw [show Real.cosh γ - Real.exp a₁ = Real.cosh γ - outerInnerRadius γ by
        simp [a₁, Real.exp_log hrx],
      show Real.cosh γ - Real.exp a₂ = Real.cosh γ - outerOuterRadius γ by
        simp [a₂, Real.exp_log hro],
      intervalIntegral.integral_symm (Real.cosh γ - outerOuterRadius γ)] at hcov
    have hcongr : (∫ x in a₁..a₂, G ((x : ℂ) + (ϑ : ℂ) * Complex.I)) =
        ∫ x in a₁..a₂, (-Real.exp x) • (g_h ∘ fun x : ℝ ↦ Real.cosh γ - Real.exp x) x :=
      intervalIntegral.integral_congr fun x _ ↦ by
        dsimp only [g_h, G, outerLogPolar, Function.comp_apply]
        rw [Complex.real_smul, Complex.exp_add, ← Complex.ofReal_exp, mul_comm (ϑ : ℂ) Complex.I,
          show Real.cosh γ - (Real.cosh γ - Real.exp x) = Real.exp x by ring, outerArcParam_def]
        push_cast; ring
    rw [hcongr, hcov, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [g_h]; ring
  have harc (R : ℝ) (hR : 0 < R) :
      Complex.I • (∫ y in (-θ₀)..θ₀, G ((Real.log R : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y in (-θ₀)..θ₀, deriv (outerArcParam γ R) y * F (outerArcParam γ R y) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      dsimp only [G, outerLogPolar]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR, mul_comm (y : ℂ) Complex.I,
        deriv_outerArcParam, outerArcParam_def]; ring
  rw [sub_eq_add_neg _ (∫ x in a₁..a₂, G ((x : ℂ) + (θ₀ : ℂ) * Complex.I)), hhoriz (-θ₀),
    hhoriz θ₀, ← intervalIntegral.integral_neg, harc _ hro, harc _ hrx]
  exact congrArg₂ (· - ·) (congrArg (· + _) (congrArg₂ (· + ·)
    (intervalIntegral.integral_congr fun _ _ ↦ by rw [Complex.ofReal_neg, mul_neg, neg_mul])
    (intervalIntegral.integral_congr fun _ _ ↦ by ring))) rfl
private theorem windingNumber_outerLogPolarCurve_eq_one {γ θ₀ : ℝ} {ζ₀ : ℂ}
    (hθ0 : 0 < θ₀) (hθpi : θ₀ < Real.pi)
    (hζ₀ : ζ₀ ∈ Set.Ioo (outerRectCorner1 γ θ₀).re (outerRectCorner2 γ θ₀).re ×ℂ
      Set.Ioo (outerRectCorner1 γ θ₀).im (outerRectCorner2 γ θ₀).im) :
    TauCeti.Contour.windingNumber (outerLogPolarCurve γ θ₀) 0 4 (outerLogPolar γ ζ₀) = 1 := by
  set z₁ := outerRectCorner1 γ θ₀; set z₂ := outerRectCorner2 γ θ₀; set c := outerLogPolarCurve γ θ₀
  have hζ₀_strip : ζ₀ ∈ logPolarStrip := by
    have him : ζ₀.im ∈ Set.Ioo (-θ₀) θ₀ := by
      simpa [z₁, z₂, outerRectCorner1, outerRectCorner2] using hζ₀.2
    exact ⟨by linarith [him.1], by linarith [him.2]⟩
  have hr_ne : ∀ s ∈ Set.uIcc 0 4, Complex.rectBoundary z₁ z₂ s ≠ ζ₀ := fun s _ h ↦
    Set.disjoint_left.mp disjoint_interior_frontier
      ((Complex.interior_rectangle (hζ₀.1.1.trans hζ₀.1.2).le
        (hζ₀.2.1.trans hζ₀.2.2).le).symm ▸ hζ₀) (h ▸ Complex.rectBoundary_mem_frontier s)
  have hc_ne := outerLogPolarCurve_ne_of_mem_rect hθ0 hθpi hζ₀_strip hζ₀
  have hc_pw := isPiecewiseC1On_outerLogPolarCurve γ θ₀
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hc_pw.continuousOn hc_ne
    (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hc_pw.continuousOn hc_ne
      hc_pw.intervalIntegrable_deriv)]
  let H : ℂ → ℂ := dslope Complex.exp ζ₀
  have hH_mul (ζ : ℂ) : (ζ - ζ₀) * H ζ = Complex.exp ζ - Complex.exp ζ₀ := by
    simpa [H, smul_eq_mul] using sub_smul_dslope Complex.exp ζ₀ ζ
  have hH_ne : ∀ ζ ∈ logPolarStrip, H ζ ≠ 0 := fun ζ hζ h0 ↦ by
    by_cases hζeq : ζ = ζ₀
    · subst hζeq; simp only [H, dslope_same, Complex.deriv_exp] at h0
      exact Complex.exp_ne_zero ζ h0
    · have hm := hH_mul ζ; rw [h0, mul_zero] at hm
      exact hζeq (exp_injOn_logPolarStrip hζ hζ₀_strip (sub_eq_zero.mp hm.symm))
  let F : ℂ → ℂ := fun ζ ↦ Complex.exp ζ / H ζ
  have hF_diff : DifferentiableOn ℂ F logPolarStrip :=
    Complex.differentiable_exp.differentiableOn.div
      ((Complex.differentiableOn_dslope (isOpen_logPolarStrip.mem_nhds hζ₀_strip)).mpr
        Complex.differentiable_exp.differentiableOn) hH_ne
  have hae : (fun s ↦ (c s - outerLogPolar γ ζ₀)⁻¹ * deriv c s) =ᵐ[volume.restrict (Set.uIoc 0 4)]
      (fun s ↦ deriv (Complex.rectBoundary z₁ z₂) s •
        (F (Complex.rectBoundary z₁ z₂ s) / (Complex.rectBoundary z₁ z₂ s - ζ₀))) := by
    filter_upwards [ae_deriv_outerLogPolarCurve γ θ₀] with s hs
    change (c s - outerLogPolar γ ζ₀)⁻¹ * deriv (outerLogPolarCurve γ θ₀) s =
      deriv (Complex.rectBoundary z₁ z₂) s *
        (F (Complex.rectBoundary z₁ z₂ s) / (Complex.rectBoundary z₁ z₂ s - ζ₀))
    rw [hs, show c s - outerLogPolar γ ζ₀ = Complex.exp (Complex.rectBoundary z₁ z₂ s) -
        Complex.exp ζ₀ by simp [c, outerLogPolarCurve, outerLogPolar, z₁, z₂],
      ← hH_mul (Complex.rectBoundary z₁ z₂ s)]
    dsimp only [F, z₁, z₂]
    field_simp [hH_ne _ (rect_mem_logPolarStrip hθ0 hθpi (Complex.rectBoundary_mem_rectangle s))]
  rw [intervalIntegral.integral_congr_ae_restrict hae,
    TauCeti.Contour.cauchyIntegralFormula_starConvex starConvex_logPolarStrip isOpen_logPolarStrip
      hF_diff (Complex.isPiecewiseC1On_rectBoundary z₁ z₂)
      (fun s _ ↦ rect_mem_logPolarStrip hθ0 hθpi (Complex.rectBoundary_mem_rectangle s))
      (by simp) hr_ne,
    TauCeti.Contour.windingNumber_rectBoundary_eq_one hζ₀,
    show F ζ₀ = 1 by simp [F, H, dslope_same, Complex.deriv_exp],
    mul_one, mul_one, inv_mul_cancel₀ two_pi_I_ne_zero]

/-! ### Section 2: Uniform Slit-Approach Bounds and Keyhole Convergence -/

private theorem norm_outerArcParam_sub_cosh {γ r θ : ℝ} (hr : 0 ≤ r) :
    ‖outerArcParam γ r θ - (Real.cosh γ : ℂ)‖ = r := by
  rw [show outerArcParam γ r θ - (Real.cosh γ : ℂ) =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by simp [outerArcParam_def, mul_comm],
    norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]
private theorem norm_deriv_outerArcParam {γ R θ : ℝ} (hR : 0 ≤ R) :
    ‖deriv (outerArcParam γ R) θ‖ = R := by
  rw [deriv_outerArcParam, mul_assoc, norm_mul, Complex.norm_I, one_mul, norm_mul,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hR]
private theorem ae_ne_pm_one : ∀ᵐ t : ℝ ∂volume, t ≠ -1 ∧ t ≠ 1 := by
  filter_upwards [compl_mem_ae_iff.mpr
    (Set.Finite.measure_zero (s := ({-1, 1} : Set ℝ)) (by simp) volume)] with t ht
  exact ⟨fun h ↦ ht (by simp [h]), fun h ↦ ht (by simp [h])⟩
private theorem isOpen_slitReal (γ : ℝ) : IsOpen ({s : ℝ | s < Real.cosh γ} \ {-1, 1}) :=
  (isOpen_lt continuous_id continuous_const).sdiff (Set.Finite.isClosed (by simp))

private theorem norm_outerW_ge_slit_mid {γ r η : ℝ} {z : ℂ} (hγ : 0 < γ) (hη_pos : 0 < η)
    (hy_pos : 0 < z.im) (hy_1 : z.im ≤ 1) (hy_eg : 3 * z.im ≤ (Real.exp (γ / 2) - 1) * η)
    (hmid : |z.re| < 1 - η) (hre_z : z.re ≥ Real.cosh γ - r) (hn12 : 0 < ‖z - 1‖ * ‖z + 1‖)
    (hre_w2 : ((outerW γ z) ^ 2).re = Real.log (2 * Real.exp γ * r / (‖z - 1‖ * ‖z + 1‖))) :
    ((6 / 5 : ℝ) * outerDelta γ) ^ 2 ≤ ‖(outerW γ z) ^ 2‖ := by
  have h_abs := abs_lt.mp hmid; have h1x2 : η ≤ 1 - z.re ^ 2 := by nlinarith [sq_nonneg η]
  have heg_pos : 0 < Real.exp (γ / 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have htri1 : ‖z ^ 2 - 1‖ ≤ 1 - z.re ^ 2 + (z.im ^ 2 + 2 * |z.re| * z.im) := by
    rw [show z ^ 2 - 1 = ((z.re ^ 2 - 1 : ℝ) : ℂ) +
        (((-(z.im ^ 2) : ℝ) : ℂ) + ((2 * z.re * z.im : ℝ) : ℂ) * Complex.I) by
      nth_rw 1 [← Complex.re_add_im z]; push_cast; ring_nf; simp [Complex.I_sq]; ring]
    refine ((norm_add_le ((z.re ^ 2 - 1 : ℝ) : ℂ) _).trans
      (add_le_add le_rfl (norm_add_le ((-(z.im ^ 2) : ℝ) : ℂ) _))).trans_eq ?_
    simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (sq_nonneg z.im), abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos hy_pos,
      abs_of_neg (by nlinarith : z.re ^ 2 - 1 < 0)]; ring
  have hprod : ‖z - 1‖ * ‖z + 1‖ ≤ Real.exp (γ / 2) * (1 - z.re ^ 2) := by
    rw [← norm_mul, show (z - 1) * (z + 1) = z ^ 2 - 1 by ring]; nlinarith [hy_pos, hy_1, heg_pos]
  have he2 : Real.exp (2 * γ) * (1 - z.re ^ 2) ≤ 2 * Real.exp γ * r := by
    have : Real.exp (2 * γ) = Real.exp γ ^ 2 := by rw [two_mul, Real.exp_add, sq]
    have : 2 * Real.exp γ * Real.cosh γ = Real.exp γ ^ 2 + 1 := by
      have h1 : Real.exp γ * Real.exp (-γ) = 1 := by rw [← Real.exp_add]; simp
      rw [Real.cosh_eq]; nlinarith [h1]
    nlinarith [sq_nonneg (Real.exp γ * z.re - 1), Real.exp_pos γ]
  have hquot : Real.exp (3 * γ / 2) ≤ 2 * Real.exp γ * r / (‖z - 1‖ * ‖z + 1‖) := by
    rw [le_div_iff₀ hn12]
    exact (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le).trans
      ((by rw [← mul_assoc, ← Real.exp_add, show 3 * γ / 2 + γ / 2 = 2 * γ by ring] :
        Real.exp (3 * γ / 2) * (Real.exp (γ / 2) * (1 - z.re ^ 2)) =
          Real.exp (2 * γ) * (1 - z.re ^ 2)).le.trans he2)
  calc ((6 / 5 : ℝ) * outerDelta γ) ^ 2 ≤ 3 * outerDelta γ ^ 2 := by nlinarith [outerDelta_pos hγ]
    _ ≤ 3 * γ / 2 := by linarith [four_mul_outerDelta_sq_le_two_mul hγ]
    _ ≤ ((outerW γ z) ^ 2).re :=
      hre_w2 ▸ (Real.log_exp (3 * γ / 2)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hquot)
    _ ≤ ‖(outerW γ z) ^ 2‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
private theorem norm_outerW_ge_slit_near {γ r η : ℝ} {z : ℂ} (hγ : 0 < γ)
    (hη_half : η ≤ 1 / 2) (hη_rx : 9 * η ≤ r) (hy_pos : 0 < z.im) (hy_η2 : z.im ≤ η / 2)
    (hge : 1 - η ≤ |z.re|) (hnear : |z.re| ≤ 1 + η) (hn12 : 0 < ‖z - 1‖ * ‖z + 1‖)
    (hre_w2 : ((outerW γ z) ^ 2).re = Real.log (2 * Real.exp γ * r / (‖z - 1‖ * ‖z + 1‖))) :
    ((6 / 5 : ℝ) * outerDelta γ) ^ 2 ≤ ‖(outerW γ z) ^ 2‖ := by
  have htri (c : ℝ) : ‖z - (c : ℂ)‖ ≤ |z.re - c| + z.im := by
    rw [show z - (c : ℂ) = ((z.re - c : ℝ) : ℂ) + (z.im : ℂ) * Complex.I by
      nth_rw 1 [← Complex.re_add_im z]; push_cast; ring]
    exact (norm_add_le _ _).trans_eq (by
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg hy_pos.le])
  have hn1 : ‖z - 1‖ ≤ |z.re - 1| + z.im := by simpa using htri 1
  have hn2 : ‖z + 1‖ ≤ |z.re + 1| + z.im := by simpa [sub_neg_eq_add] using htri (-1)
  have hprod_small : ‖z - 1‖ * ‖z + 1‖ ≤ 6 * η := by
    rcases le_or_gt 0 z.re with h | h
    · rw [abs_of_nonneg h] at hge hnear
      have : |z.re - 1| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
      have : |z.re + 1| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [norm_nonneg (z - 1), norm_nonneg (z + 1)]
    · rw [abs_of_neg h] at hge hnear
      have : |z.re + 1| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
      have : |z.re - 1| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [norm_nonneg (z - 1), norm_nonneg (z + 1)]
  have hquot : Real.exp 1 ≤ 2 * Real.exp γ * r / (‖z - 1‖ * ‖z + 1‖) := by
    rw [le_div_iff₀ hn12]; nlinarith [Real.exp_one_lt_three, Real.one_lt_exp_iff.mpr hγ]
  calc ((6 / 5 : ℝ) * outerDelta γ) ^ 2 ≤ 4 * outerDelta γ ^ 2 := by nlinarith [outerDelta_pos hγ]
    _ ≤ 1 := four_mul_outerDelta_sq_le_one hγ
    _ ≤ ((outerW γ z) ^ 2).re :=
      hre_w2 ▸ (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hquot)
    _ ≤ ‖(outerW γ z) ^ 2‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
private theorem norm_outerW_ge_slit_far {γ θ η : ℝ} {z : ℂ} (hγ : 0 < γ)
    (hθ23 : 2 * Real.pi / 3 < θ) (hθpi : θ < Real.pi)
    (hy_pos : 0 < z.im) (hy_η2 : z.im ≤ η / 2) (hfar : 1 + η < |z.re|)
    (him_w2 : ((outerW γ z) ^ 2).im = θ - Complex.arg (z - 1) - Complex.arg (z + 1)) :
    ((6 / 5 : ℝ) * outerDelta γ) ^ 2 ≤ ‖(outerW γ z) ^ 2‖ := by
  have hd_le : ((6 / 5 : ℝ) * outerDelta γ) ^ 2 ≤ 1 :=
    (by nlinarith [outerDelta_pos hγ] : ((6 / 5 : ℝ) * outerDelta γ) ^ 2 ≤
      4 * outerDelta γ ^ 2).trans (four_mul_outerDelta_sq_le_one hγ)
  have harg_le {w : ℂ} (him : 0 < w.im) (hre : 2 * w.im ≤ w.re) :
      Complex.arg w ≤ Real.pi / 6 := by
    rw [Complex.arg_of_re_nonneg (by linarith), ← Real.arcsin_sin (x := Real.pi / 6)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]), Real.sin_pi_div_six]
    exact Real.arcsin_le_arcsin ((div_le_div_iff₀
      (by linarith [(le_abs_self w.re).trans (Complex.abs_re_le_norm w)]) two_pos).mpr
      (by linarith [(le_abs_self w.re).trans (Complex.abs_re_le_norm w)]))
  have harg_ge {w : ℂ} (him : 0 < w.im) (hre : w.re ≤ -(2 * w.im)) :
      5 * Real.pi / 6 ≤ Complex.arg w := by
    rw [Complex.arg_of_re_neg_of_im_nonneg (by linarith) him.le,
      show 5 * Real.pi / 6 = -(Real.pi / 6) + Real.pi by ring]
    refine add_le_add ?_ le_rfl
    rw [← Real.arcsin_sin (x := -(Real.pi / 6)) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]), Real.sin_neg, Real.sin_pi_div_six]
    exact Real.arcsin_le_arcsin (by
      rw [Complex.neg_im, le_div_iff₀
        (by linarith [(neg_le_abs w.re).trans (Complex.abs_re_le_norm w)])]
      linarith [(neg_le_abs w.re).trans (Complex.abs_re_le_norm w)])
  rcases lt_or_ge z.re 0 with hneg | hnonneg
  · rw [abs_of_neg hneg] at hfar
    have := harg_ge (w := z - 1) (by simpa using hy_pos) (by simp; linarith)
    have := harg_ge (w := z + 1) (by simpa using hy_pos) (by simp; linarith)
    have him_lt : ((outerW γ z) ^ 2).im ≤ -1 := by rw [him_w2]; linarith [Real.pi_gt_three, hθpi]
    exact hd_le.trans ((by rw [abs_of_neg (by linarith)]; linarith :
      1 ≤ |((outerW γ z) ^ 2).im|).trans (Complex.abs_im_le_norm _))
  · rw [abs_of_nonneg hnonneg] at hfar
    have := harg_le (w := z - 1) (by simpa using hy_pos) (by simp; linarith)
    have := harg_le (w := z + 1) (by simpa using hy_pos) (by simp; linarith)
    exact hd_le.trans (((by rw [him_w2]; linarith [Real.pi_gt_three, hθ23] :
      1 ≤ ((outerW γ z) ^ 2).im).trans (le_abs_self _)).trans (Complex.abs_im_le_norm _))
private theorem eventually_norm_outerW_ge_slit {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ θ in 𝓝[<] Real.pi, ∀ r ∈ Set.Icc (outerInnerRadius γ) (outerOuterRadius γ),
      (6 / 5 : ℝ) * outerDelta γ ≤ ‖outerW γ (outerArcParam γ r θ)‖ ∧
      (6 / 5 : ℝ) * outerDelta γ ≤ ‖outerW γ (outerArcParam γ r (-θ))‖ := by
  have hrx := outerInnerRadius_pos hγ; set η : ℝ := min (1 / 2) (outerInnerRadius γ / 9)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have heg_pos : 0 < Real.exp (γ / 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  set εy : ℝ := min (η / 2) (min 1 (((Real.exp (γ / 2) - 1) * η) / 3))
  have hεy_pos : 0 < εy := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hsin_lim : Tendsto (fun θ : ℝ ↦ outerOuterRadius γ * Real.sin θ) (𝓝[<] Real.pi) (𝓝 0) := by
    simpa [Real.sin_pi] using
      (tendsto_const_nhds.mul (Real.continuous_sin.tendsto Real.pi)).mono_left nhdsWithin_le_nhds
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds
      (by linarith [Real.pi_pos] : 2 * Real.pi / 3 < Real.pi)),
    self_mem_nhdsWithin, hsin_lim.eventually (gt_mem_nhds hεy_pos)] with
    θ hθ23 (hθpi : θ < Real.pi) hsin_lt r hr
  have hθ23' : 2 * Real.pi / 3 < θ := Set.mem_Ioi.mp hθ23
  have hr_pos : 0 < r := hrx.trans_le hr.1
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hθpi
  set z := outerArcParam γ r θ
  have hz_dom := outerArcParam_mem_outerSlitDomain (γ := γ) hr_pos ⟨by linarith [Real.pi_pos], hθpi⟩
  have hz_re_im : z.re = Real.cosh γ + r * Real.cos θ ∧ z.im = r * Real.sin θ := by
    have hzc : z = (Real.cosh γ : ℂ) +
        (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
      rw [show z = outerArcParam γ r θ from rfl, outerArcParam_def, mul_comm Complex.I (θ : ℂ),
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    exact ⟨by have h := congrArg Complex.re hzc; simp only [Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at h; linarith,
      by have h := congrArg Complex.im hzc; simp only [Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at h; linarith⟩
  have hy_pos : 0 < z.im := hz_re_im.2 ▸ mul_pos hr_pos hsin_pos
  have hy_le : z.im ≤ εy :=
    hz_re_im.2 ▸ (mul_le_mul_of_nonneg_right hr.2 hsin_pos.le).trans hsin_lt.le
  have hy_η2 : z.im ≤ η / 2 := hy_le.trans (min_le_left _ _)
  have hn1 := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (sub_one_mem_slitPlane hz_dom))
  have hn2 := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (add_one_mem_slitPlane hz_dom))
  have hn12 : 0 < ‖z - 1‖ * ‖z + 1‖ := mul_pos hn1 hn2
  have hre_w2 : ((outerW γ z) ^ 2).re = Real.log (2 * Real.exp γ * r / (‖z - 1‖ * ‖z + 1‖)) := by
    rw [outerW_sq hγ hz_dom, outerPhase_def, outerPhase_exp hγ]
    simp only [Complex.sub_re, Complex.neg_re, Complex.log_re, Complex.ofReal_re]
    rw [norm_outerArcParam_sub_cosh hr_pos.le, Real.log_div (by positivity) hn12.ne',
      Real.log_mul (by positivity) hr_pos.ne', Real.log_mul two_ne_zero (Real.exp_pos γ).ne',
      Real.log_exp, Real.log_mul hn1.ne' hn2.ne']; ring
  have him_w2 : ((outerW γ z) ^ 2).im = θ - Complex.arg (z - 1) - Complex.arg (z + 1) := by
    rw [outerW_sq hγ hz_dom, outerPhase_def, outerPhase_exp hγ]
    simp only [Complex.sub_im, Complex.neg_im, Complex.log_im, Complex.ofReal_im, sub_zero,
      neg_zero]
    rw [show z - (Real.cosh γ : ℂ) = (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) by
      rw [← Complex.exp_mul_I]; simp [z, outerArcParam_def, mul_comm],
      Complex.arg_mul_cos_add_sin_mul_I hr_pos ⟨by linarith [Real.pi_pos], hθpi.le⟩]
  have hsq : ((6 / 5 : ℝ) * outerDelta γ) ^ 2 ≤ ‖(outerW γ z) ^ 2‖ := by
    by_cases hmid : |z.re| < 1 - η
    · exact norm_outerW_ge_slit_mid hγ hη_pos hy_pos
        (hy_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (by have := hy_le.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith) hmid
        (by rw [hz_re_im.1]; nlinarith [Real.neg_one_le_cos θ, hr_pos]) hn12 hre_w2
    · by_cases hnear : |z.re| ≤ 1 + η
      · exact norm_outerW_ge_slit_near hγ (min_le_left _ _)
          (by have : η ≤ outerInnerRadius γ / 9 := min_le_right _ _; linarith [hr.1])
          hy_pos hy_η2 (not_lt.mp hmid) hnear hn12 hre_w2
      · exact norm_outerW_ge_slit_far hγ hθ23' hθpi hy_pos hy_η2 (not_le.mp hnear) him_w2
  have hup : (6 / 5 : ℝ) * outerDelta γ ≤ ‖outerW γ z‖ := by
    rw [norm_pow] at hsq; nlinarith [norm_nonneg (outerW γ z), outerDelta_pos hγ]
  refine ⟨hup, ?_⟩
  rw [show outerArcParam γ r (-θ) = starRingEnd ℂ z by
      simp only [z, outerArcParam_def, Complex.ofReal_neg, mul_neg, map_add, map_mul,
        Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, neg_mul],
    outerW_conj hγ hz_dom, norm_neg, Complex.norm_conj]; exact hup
private theorem abs_sub_rpow_mul_le_add {α β t : ℝ} (hα0 : α ≤ 0) (hβ0 : β ≤ 0) :
    |t - 1| ^ α * |t + 1| ^ β ≤ |t + 1| ^ β + |t - 1| ^ α := by
  rcases le_or_gt t 0 with ht0 | ht0
  · have : |t - 1| ^ α ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one
        (by rw [abs_of_neg (by linarith)]; linarith : 1 ≤ |t - 1|) hα0
    nlinarith [Real.rpow_nonneg (abs_nonneg (t + 1)) β, Real.rpow_nonneg (abs_nonneg (t - 1)) α]
  · have : |t + 1| ^ β ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one
        (by rw [abs_of_pos (by linarith)]; linarith : 1 ≤ |t + 1|) hβ0
    nlinarith [Real.rpow_nonneg (abs_nonneg (t + 1)) β, Real.rpow_nonneg (abs_nonneg (t - 1)) α]
private theorem norm_outerArcParam_sub_ofReal_ge_abs' {γ r θ c : ℝ}
    (hc : c ≤ Real.cosh γ) (hr : 0 ≤ r) :
    |Real.cosh γ - c - r| ≤ ‖outerArcParam γ r θ - (c : ℂ)‖ := by
  have hsub : outerArcParam γ r θ - (c : ℂ) =
      ((Real.cosh γ - c : ℝ) : ℂ) + (outerArcParam γ r θ - (Real.cosh γ : ℂ)) := by push_cast; ring
  have h1 := norm_sub_norm_le ((Real.cosh γ - c : ℝ) : ℂ)
    (-(outerArcParam γ r θ - (Real.cosh γ : ℂ)))
  have h2 := norm_sub_norm_le (outerArcParam γ r θ - (Real.cosh γ : ℂ))
    (-((Real.cosh γ - c : ℝ) : ℂ))
  rw [sub_neg_eq_add, ← hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_neg,
    norm_outerArcParam_sub_cosh hr] at h1
  rw [sub_neg_eq_add, add_comm, ← hsub, norm_outerArcParam_sub_cosh hr, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩
private theorem norm_outerAmplitude_arc_le_slitMajorant (α β : ℝ) {γ t θ : ℝ}
    (hγ : 0 < γ) (hα0 : α ≤ 0) (hβ0 : β ≤ 0)
    (ht : t ≤ Real.cosh γ - outerInnerRadius γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    ‖outerAmplitude α β γ (outerArcParam γ (Real.cosh γ - t) θ)‖ ≤
      (|t + 1| ^ β + |t - 1| ^ α) / outerInnerRadius γ := by
  have hrx := outerInnerRadius_pos hγ; have hc := Real.one_lt_cosh.mpr hγ.ne'
  set r := Real.cosh γ - t
  have hr_ge : outerInnerRadius γ ≤ r := by dsimp only [r]; linarith
  have hr_pos : 0 < r := hrx.trans_le hr_ge
  have hd1 : |t - 1| ≤ ‖outerArcParam γ r θ - 1‖ := by
    have h := norm_outerArcParam_sub_ofReal_ge_abs' (γ := γ) (r := r) (θ := θ) (c := 1)
      (by linarith) hr_pos.le
    rw [show Real.cosh γ - 1 - r = t - 1 by dsimp only [r]; ring] at h; simpa using h
  have hd2 : |t + 1| ≤ ‖outerArcParam γ r θ + 1‖ := by
    have h := norm_outerArcParam_sub_ofReal_ge_abs' (γ := γ) (r := r) (θ := θ) (c := -1)
      (by linarith) hr_pos.le
    rwa [show Real.cosh γ - -1 - r = t + 1 by dsimp only [r]; ring,
      show outerArcParam γ r θ - ((-1 : ℝ) : ℂ) = outerArcParam γ r θ + 1 by push_cast; ring] at h
  have ha := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr ht2)) hd1 hα0
  have hb := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (fun h ↦ ht1 (by linarith))) hd2 hβ0
  rw [norm_outerAmplitude, norm_outerArcParam_sub_cosh hr_pos.le]
  exact (div_le_div_of_nonneg_right
      ((mul_le_mul ha hb (by positivity) (by positivity)).trans (abs_sub_rpow_mul_le_add hα0 hβ0))
      hr_pos.le).trans (div_le_div_of_nonneg_left (by positivity) hrx hr_ge)
private theorem intervalIntegrable_abs_rpow {s : ℝ} (hs : -1 < s) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |x| ^ s) volume a b :=
  ((intervalIntegral.intervalIntegrable_cpow' (a := a) (b := b) (r := (s : ℂ))
    (by simpa using hs)).norm).congr fun x _ ↦ by
      rw [Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs]
private theorem intervalIntegrable_slitMajorant {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (a b C : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ C * (|t + 1| ^ β + |t - 1| ^ α)) volume a b :=
  (((by simpa [add_sub_cancel_right] using
      (intervalIntegrable_abs_rpow hβ (a + 1) (b + 1)).comp_add_right 1 :
      IntervalIntegrable (fun t : ℝ ↦ |t + 1| ^ β) volume a b).add
    (by simpa [sub_add_cancel] using
      (intervalIntegrable_abs_rpow hα (a - 1) (b - 1)).comp_sub_right 1 :
      IntervalIntegrable (fun t : ℝ ↦ |t - 1| ^ α) volume a b)).const_mul C)
private theorem nhdsWithin_im_sgn_neBot (t sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    (𝓝[{z : ℂ | 0 < sgn * z.im}] (t : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]; intro ε hε
  refine ⟨(t : ℂ) + ((sgn * (ε / 2) : ℝ) : ℂ) * Complex.I,
    by rcases hsgn with rfl | rfl <;> simp [half_pos hε], ?_⟩
  rw [dist_eq_norm, show (t : ℂ) - ((t : ℂ) + ((sgn * (ε / 2) : ℝ) : ℂ) * Complex.I) =
      -((sgn * (ε / 2) : ℝ) : ℂ) * Complex.I by ring, norm_mul, norm_neg, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul,
    show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul,
    abs_of_pos (half_pos hε)]; linarith
private theorem continuous_outerArcParam (γ R : ℝ) : Continuous (outerArcParam γ R) :=
  (continuous_const.add
    (continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).cexp))).congr
    fun θ ↦ (outerArcParam_def γ R θ).symm
private theorem tendsto_outerArcParam_slit (γ t : ℝ) (ht : t < Real.cosh γ) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    Tendsto (fun θ : ℝ ↦ outerArcParam γ (Real.cosh γ - t) (sgn * θ))
      (𝓝[<] Real.pi) (𝓝[{z : ℂ | 0 < sgn * z.im}] (t : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · refine (((continuous_outerArcParam γ (Real.cosh γ - t)).comp
      (continuous_const.mul continuous_id)).tendsto Real.pi).mono_left nhdsWithin_le_nhds
      |>.trans_eq ?_
    change 𝓝 (outerArcParam γ (Real.cosh γ - t) (sgn * Real.pi)) = 𝓝 (t : ℂ)
    refine congrArg 𝓝 ?_
    rw [outerArcParam_def, Complex.ofReal_mul]
    rcases hsgn with rfl | rfl
    · simp only [Complex.ofReal_one, one_mul, mul_comm Complex.I, Complex.exp_pi_mul_I]
      push_cast; ring
    · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, mul_comm Complex.I,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      push_cast; ring
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds
        (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)),
      self_mem_nhdsWithin] with θ hθ1 (hθ2 : θ < Real.pi)
    have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, Set.mem_Ioi.mp hθ1]) hθ2
    change 0 < sgn * (outerArcParam γ (Real.cosh γ - t) (sgn * θ)).im
    rw [outerArcParam_def, Complex.add_im, Complex.ofReal_im, zero_add,
      mul_comm Complex.I ((sgn * θ : ℝ) : ℂ), Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    rcases hsgn with rfl | rfl <;> simp [Real.sin_neg] <;> nlinarith
private theorem tendsto_symm_arc_integral {h : ℝ → ℂ} {M : ℝ}
    (h_meas : AEStronglyMeasurable h (volume.restrict (Ι (-Real.pi) Real.pi)))
    (h_bound : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, ‖h θ‖ ≤ M) :
    Tendsto (fun θ₀ : ℝ ↦ ∫ y in (-θ₀)..θ₀, h y) (𝓝[<] Real.pi)
      (𝓝 (∫ y in (-Real.pi)..Real.pi, h y)) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h_bound 0 ⟨by linarith [Real.pi_pos], Real.pi_pos⟩)
  have hae_eq : ∀ᶠ θ₀ in 𝓝[<] Real.pi, (∫ y in (-θ₀)..θ₀, h y) =
      ∫ y in (-Real.pi)..Real.pi, Set.indicator (Set.Ioc (-θ₀) θ₀) h y := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds
        (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)),
      self_mem_nhdsWithin] with θ₀ hθ1 (hθ2 : θ₀ < Real.pi)
    have hθ1' : Real.pi / 2 < θ₀ := Set.mem_Ioi.mp hθ1
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -θ₀ ≤ θ₀),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioc,
      max_eq_left (by linarith : -Real.pi ≤ -θ₀), min_eq_left hθ2.le]
  refine Tendsto.congr' (EventuallyEq.symm hae_eq) <|
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (Eventually.of_forall fun θ₀ ↦ h_meas.indicator measurableSet_Ioc) ?_
      intervalIntegrable_const ?_
  · refine Eventually.of_forall fun θ₀ ↦ ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with y hy hy_mem
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hy_mem
    by_cases hm : y ∈ Set.Ioc (-θ₀) θ₀
    · simp [Set.indicator_of_mem hm, h_bound y ⟨hy_mem.1, lt_of_le_of_ne hy_mem.2 hy⟩]
    · simp [Set.indicator_of_notMem hm, hM]
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with y hy hy_mem
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hy_mem
    have hy_ioo : y ∈ Set.Ioo (-Real.pi) Real.pi := ⟨hy_mem.1, lt_of_le_of_ne hy_mem.2 hy⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (max_lt (neg_lt.mp hy_ioo.1) hy_ioo.2))]
      with θ₀ (hθ₀ : max (-y) y < θ₀)
    have hle : -θ₀ < y ∧ y ≤ θ₀ := ⟨by linarith [(max_lt_iff.mp hθ₀).1], (max_lt_iff.mp hθ₀).2.le⟩
    exact (Set.indicator_of_mem hle h).symm
private theorem tendsto_outerLogPolar_integral_div (α β : ℝ) {γ c_Q : ℝ}
    {Q : ℂ → ℂ} {Q_upper Q_lower : ℝ → ℂ}
    (hγ : 0 < γ) (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β) (hβ0 : β ≤ 0) (hcQ : 0 < c_Q)
    (hQ_cont : ContinuousOn Q (outerSlitDomain γ))
    (hQ_in : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, c_Q ≤ ‖Q (outerArcParam γ (outerInnerRadius γ) θ)‖)
    (hQ_out : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, c_Q ≤ ‖Q (outerArcParam γ (outerOuterRadius γ) θ)‖)
    (hQ_slit : ∀ᶠ θ in 𝓝[<] Real.pi, ∀ r ∈ Set.Icc (outerInnerRadius γ) (outerOuterRadius γ),
      c_Q ≤ ‖Q (outerArcParam γ r θ)‖ ∧ c_Q ≤ ‖Q (outerArcParam γ r (-θ))‖)
    (hQ_up : ∀ t : ℝ, t < Real.cosh γ → t ≠ -1 → t ≠ 1 →
      Tendsto Q (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) (𝓝 (Q_upper t)) ∧ c_Q ≤ ‖Q_upper t‖)
    (hQ_lo : ∀ t : ℝ, t < Real.cosh γ → t ≠ -1 → t ≠ 1 →
      Tendsto Q (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) (𝓝 (Q_lower t)) ∧ c_Q ≤ ‖Q_lower t‖) :
    Tendsto (fun θ₀ : ℝ ↦ ∫ s in (0 : ℝ)..4, deriv (outerLogPolarCurve γ θ₀) s •
        (outerAmplitude α β γ (outerLogPolarCurve γ θ₀ s) / Q (outerLogPolarCurve γ θ₀ s)))
      (𝓝[<] Real.pi)
      (𝓝 (outerKeyholeIntegral γ (fun z ↦ outerAmplitude α β γ z / Q z))) := by
  let F : ℂ → ℂ := fun z ↦ outerAmplitude α β γ z / Q z
  set a := Real.cosh γ - outerOuterRadius γ; set b := Real.cosh γ - outerInnerRadius γ
  have hab : a < b := by
    dsimp only [a, b]; linarith [outerInnerRadius_lt_sinh hγ, sinh_lt_outerOuterRadius γ]
  have hrx := outerInnerRadius_pos hγ; have hro := outerOuterRadius_pos γ
  have hF_contAt (z : ℂ) (hz : z ∈ outerSlitDomain γ) (hQz : Q z ≠ 0) : ContinuousAt F z :=
    ((differentiableOn_outerAmplitude α β γ).continuousOn.continuousAt
      ((isOpen_outerSlitDomain γ).mem_nhds hz)).div
      (hQ_cont.continuousAt ((isOpen_outerSlitDomain γ).mem_nhds hz)) hQz
  have hev_split : ∀ᶠ θ₀ in 𝓝[<] Real.pi,
      (∫ s in (0 : ℝ)..4, deriv (outerLogPolarCurve γ θ₀) s • F (outerLogPolarCurve γ θ₀ s)) =
        (∫ t in a..b,
            Complex.exp (-Complex.I * (θ₀ : ℂ)) * F (outerArcParam γ (Real.cosh γ - t) (-θ₀))) +
        (∫ t in a..b,
            (-Complex.exp (Complex.I * (θ₀ : ℂ))) * F (outerArcParam γ (Real.cosh γ - t) θ₀)) +
        (∫ y in (-θ₀)..θ₀, deriv (outerArcParam γ (outerOuterRadius γ)) y *
            F (outerArcParam γ (outerOuterRadius γ) y)) -
        (∫ y in (-θ₀)..θ₀, deriv (outerArcParam γ (outerInnerRadius γ)) y *
            F (outerArcParam γ (outerInnerRadius γ) y)) := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds
        (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)),
      self_mem_nhdsWithin, hQ_slit] with θ₀ hθ1 (hθ2 : θ₀ < Real.pi) hQs
    have hθ0 : 0 < θ₀ := by linarith [Real.pi_pos, Set.mem_Ioi.mp hθ1]
    refine contourIntegral_outerLogPolarCurve hγ fun _ ⟨ζ, hζ_fr, hζ_eq⟩ ↦ hζ_eq ▸ ?_
    refine (hF_contAt _ (outerLogPolar_mem_outerSlitDomain (rect_mem_logPolarStrip hθ0 hθ2
      ((Complex.isClosed_rectangle _ _).frontier_subset hζ_fr))) ?_).continuousWithinAt
    rw [outerLogPolar_eq_outerArcParam]; refine norm_ne_zero_iff.mp (ne_of_gt (hcQ.trans_le ?_))
    rcases frontier_rect_dichotomy hγ hθ0 hζ_fr with ⟨hr_m, him_m⟩ | ⟨hre_m, him_m⟩
    · exact him_m.elim (fun h ↦ h ▸ (hQs _ hr_m).2) (fun h ↦ h ▸ (hQs _ hr_m).1)
    · have him_ioo : ζ.im ∈ Set.Ioo (-Real.pi) Real.pi :=
        ⟨by linarith [him_m.1], by linarith [him_m.2]⟩
      exact hre_m.elim (fun h ↦ h ▸ hQ_in _ him_ioo) (fun h ↦ h ▸ hQ_out _ him_ioo)
  let maj : ℝ → ℝ := fun t ↦ (1 / c_Q) * ((|t + 1| ^ β + |t - 1| ^ α) / outerInnerRadius γ)
  have hmaj_int : IntervalIntegrable maj volume a b := by
    simpa [maj, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      intervalIntegrable_slitMajorant hα hβ a b (1 / (c_Q * outerInnerRadius γ))
  have hslit_tend (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (pref : ℝ → ℂ)
      (hpref_cont : Continuous pref) (hpref_norm : ∀ θ, ‖pref θ‖ = 1)
      (hpref_lim : pref Real.pi = sgn)
      (hQ_s : ∀ᶠ θ in 𝓝[<] Real.pi, ∀ r ∈ Set.Icc (outerInnerRadius γ) (outerOuterRadius γ),
        c_Q ≤ ‖Q (outerArcParam γ r (sgn * θ))‖) (limF : ℝ → ℂ)
      (hlimF_eq : ∀ t : ℝ, t < Real.cosh γ → t ≠ -1 → t ≠ 1 →
        Tendsto F (𝓝[{z : ℂ | 0 < sgn * z.im}] (t : ℂ)) (𝓝 (limF t))) :
      Tendsto (fun θ₀ : ℝ ↦ ∫ t in a..b, pref θ₀ * F (outerArcParam γ (Real.cosh γ - t) (sgn * θ₀)))
        (𝓝[<] Real.pi) (𝓝 (∫ t in a..b, (sgn : ℂ) * limF t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence maj ?_ ?_ hmaj_int ?_
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds
          (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)),
        self_mem_nhdsWithin, hQ_s] with θ₀ hθ1 (hθ2 : θ₀ < Real.pi) hQs
      have hθ1' : Real.pi / 2 < θ₀ := Set.mem_Ioi.mp hθ1
      have hϑ_ioo : sgn * θ₀ ∈ Set.Ioo (-Real.pi) Real.pi := by
        rcases hsgn with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]
      refine (ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_uIoc).const_mul _
      rw [Set.uIoc_of_le hab.le] at ht
      have hr_m : Real.cosh γ - t ∈ Set.Icc (outerInnerRadius γ) (outerOuterRadius γ) :=
        ⟨by dsimp only [b] at ht; linarith [ht.2], by dsimp only [a] at ht; linarith [ht.1]⟩
      exact (ContinuousAt.comp (f := fun s : ℝ ↦ outerArcParam γ (Real.cosh γ - s) (sgn * θ₀))
        (g := F) (hF_contAt _ (outerArcParam_mem_outerSlitDomain (hrx.trans_le hr_m.1) hϑ_ioo)
          (norm_ne_zero_iff.mp (ne_of_gt (hcQ.trans_le (hQs _ hr_m)))))
        ((continuous_const.add ((Complex.continuous_ofReal.comp
          (continuous_const.sub continuous_id)).mul continuous_const)).congr
          fun s ↦ (outerArcParam_def γ (Real.cosh γ - s) (sgn * θ₀)).symm).continuousAt
        ).continuousWithinAt
    · filter_upwards [hQ_s] with θ₀ hQs
      filter_upwards [ae_ne_pm_one] with t ⟨ht1, ht2⟩ ht_mem
      rw [Set.uIoc_of_le hab.le] at ht_mem
      rw [norm_mul, hpref_norm, one_mul]; dsimp only [F, maj]; rw [norm_div, one_div_mul_eq_div]
      exact div_le_div₀ (by positivity)
        (norm_outerAmplitude_arc_le_slitMajorant α β hγ hα0 hβ0 ht_mem.2 ht1 ht2) hcQ
        (hQs _ ⟨by dsimp only [b] at ht_mem; linarith [ht_mem.2],
          by dsimp only [a] at ht_mem; linarith [ht_mem.1]⟩)
    · filter_upwards [ae_ne_pm_one] with t ⟨ht1, ht2⟩ ht_mem
      rw [Set.uIoc_of_le hab.le] at ht_mem
      have htc : t < Real.cosh γ := by dsimp only [b] at ht_mem; linarith [ht_mem.2]
      exact (hpref_lim ▸ (hpref_cont.tendsto Real.pi).mono_left nhdsWithin_le_nhds).mul
        ((hlimF_eq t htc ht1 ht2).comp (tendsto_outerArcParam_slit γ t htc sgn hsgn))
  have hup_tendsto : Tendsto (fun θ₀ : ℝ ↦ ∫ t in a..b,
        (-Complex.exp (Complex.I * (θ₀ : ℂ))) * F (outerArcParam γ (Real.cosh γ - t) θ₀))
      (𝓝[<] Real.pi) (𝓝 (outerUpperSlitIntegral γ (outerUpperLimit F))) := by
    rw [outerUpperSlitIntegral_def]
    simpa only [one_mul, Complex.ofReal_one] using hslit_tend 1 (Or.inl rfl)
      (fun θ₀ ↦ -Complex.exp (Complex.I * (θ₀ : ℂ))) (by fun_prop)
      (fun θ₀ ↦ by rw [norm_neg, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
      (by simp [mul_comm Complex.I, Complex.exp_pi_mul_I])
      (by filter_upwards [hQ_slit] with θ₀ hQs r hr; simpa using (hQs r hr).1)
      (outerUpperLimit F) fun t htc ht1 ht2 ↦ by
        have hne_up : (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)).NeBot := by
          simpa using nhdsWithin_im_sgn_neBot t 1 (Or.inl rfl)
        have hF_lim : Tendsto F (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ))
            (𝓝 (outerAmplitudeUpper α β γ t / Q_upper t)) :=
          (tendsto_outerAmplitude_nhdsWithin_im_pos α β htc ht1 ht2).div
            (hQ_up t htc ht1 ht2).1 (norm_ne_zero_iff.mp (by linarith [(hQ_up t htc ht1 ht2).2]))
        rw [outerUpperLimit_def, hF_lim.limUnder_eq,
          show {z : ℂ | 0 < (1 : ℝ) * z.im} = {z : ℂ | 0 < z.im} by ext z; simp]
        exact hF_lim
  have hlo_tendsto : Tendsto (fun θ₀ : ℝ ↦ ∫ t in a..b,
        Complex.exp (-Complex.I * (θ₀ : ℂ)) * F (outerArcParam γ (Real.cosh γ - t) (-θ₀)))
      (𝓝[<] Real.pi) (𝓝 (outerLowerSlitIntegral γ (outerLowerLimit F))) := by
    rw [outerLowerSlitIntegral_def]
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
        intervalIntegral.integral_neg] using hslit_tend (-1) (Or.inr rfl)
      (fun θ₀ ↦ Complex.exp (-Complex.I * (θ₀ : ℂ))) (by fun_prop)
      (fun θ₀ ↦ by
        rw [show -Complex.I * (θ₀ : ℂ) = ((-θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
      (by rw [neg_mul, mul_comm Complex.I, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num)
      (by filter_upwards [hQ_slit] with θ₀ hQs r hr; simpa using (hQs r hr).2)
      (outerLowerLimit F) fun t htc ht1 ht2 ↦ by
        have hne_lo : (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)).NeBot := by
          simpa using nhdsWithin_im_sgn_neBot t (-1) (Or.inr rfl)
        have hF_lim : Tendsto F (𝓝[{z : ℂ | z.im < 0}] (t : ℂ))
            (𝓝 (outerAmplitudeLower α β γ t / Q_lower t)) :=
          (tendsto_outerAmplitude_nhdsWithin_im_neg α β htc ht1 ht2).div
            (hQ_lo t htc ht1 ht2).1 (norm_ne_zero_iff.mp (by linarith [(hQ_lo t htc ht1 ht2).2]))
        rw [outerLowerLimit_def, hF_lim.limUnder_eq,
          show {z : ℂ | 0 < (-1 : ℝ) * z.im} = {z : ℂ | z.im < 0} by ext z; simp]
        exact hF_lim
  have harc_tendsto (R : ℝ) (hR_pos : 0 < R)
      (hQR : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, c_Q ≤ ‖Q (outerArcParam γ R θ)‖)
      (hR1 : |Real.cosh γ - 1 - R| ≠ 0) (hR2 : |Real.cosh γ + 1 - R| ≠ 0) :
      Tendsto (fun θ₀ : ℝ ↦ ∫ y in (-θ₀)..θ₀, deriv (outerArcParam γ R) y * F (outerArcParam γ R y))
        (𝓝[<] Real.pi) (𝓝 (∫ y in (-Real.pi)..Real.pi,
          deriv (outerArcParam γ R) y * F (outerArcParam γ R y))) := by
    let h : ℝ → ℂ := fun y ↦ deriv (outerArcParam γ R) y * F (outerArcParam γ R y)
    have hh_cont : ContinuousOn h (Set.Ioo (-Real.pi) Real.pi) := fun y hy ↦ by
      have hc_der : Continuous (deriv (outerArcParam γ R)) := by
        rw [funext (deriv_outerArcParam γ R)]; fun_prop
      exact ((hc_der.continuousAt (x := y)).mul (ContinuousAt.comp (f := outerArcParam γ R) (g := F)
        (hF_contAt _ (outerArcParam_mem_outerSlitDomain hR_pos hy)
          (norm_ne_zero_iff.mp (ne_of_gt (hcQ.trans_le (hQR y hy)))))
        (continuous_outerArcParam γ R).continuousAt)).continuousWithinAt
    refine tendsto_symm_arc_integral (by
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos]), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact hh_cont.aestronglyMeasurable measurableSet_Ioo)
      (M := |Real.cosh γ - 1 - R| ^ α * |Real.cosh γ + 1 - R| ^ β / c_Q) fun y hy ↦ ?_
    have hd1 : |Real.cosh γ - 1 - R| ≤ ‖outerArcParam γ R y - 1‖ := by
      simpa using norm_outerArcParam_sub_ofReal_ge_abs' (γ := γ) (r := R) (θ := y) (c := 1)
        (Real.one_le_cosh γ) hR_pos.le
    have hd2 : |Real.cosh γ + 1 - R| ≤ ‖outerArcParam γ R y + 1‖ := by
      have h0 := norm_outerArcParam_sub_ofReal_ge_abs' (γ := γ) (r := R) (θ := y) (c := -1)
        (by linarith [Real.one_le_cosh γ]) hR_pos.le
      rwa [show Real.cosh γ - -1 - R = Real.cosh γ + 1 - R by ring, show outerArcParam γ R y -
        ((-1 : ℝ) : ℂ) = outerArcParam γ R y + 1 by push_cast; ring] at h0
    have ha := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (abs_ne_zero.mp hR1)) hd1 hα0
    have hb := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (abs_ne_zero.mp hR2)) hd2 hβ0
    dsimp only [h, F]
    rw [norm_mul, norm_deriv_outerArcParam hR_pos.le, norm_div, norm_outerAmplitude,
      norm_outerArcParam_sub_cosh hR_pos.le,
      show R * (‖outerArcParam γ R y - 1‖ ^ α * ‖outerArcParam γ R y + 1‖ ^ β / R /
          ‖Q (outerArcParam γ R y)‖) = (‖outerArcParam γ R y - 1‖ ^ α *
            ‖outerArcParam γ R y + 1‖ ^ β) / ‖Q (outerArcParam γ R y)‖ by field_simp [hR_pos.ne'] ]
    exact div_le_div₀ (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) (mul_le_mul ha hb (by positivity) (by positivity))
      hcQ (hQR y hy)
  have hout := harc_tendsto (outerOuterRadius γ) hro hQ_out
    (abs_ne_zero.mpr (by rw [outerOuterRadius_def]; linarith [Real.one_le_cosh γ]))
    (abs_ne_zero.mpr (by rw [outerOuterRadius_def]; linarith [Real.one_le_cosh γ]))
  have hin := harc_tendsto (outerInnerRadius γ) hrx hQ_in
    (abs_ne_zero.mpr (by linarith [one_lt_cosh_sub_outerInnerRadius hγ]))
    (abs_ne_zero.mpr (by linarith [one_lt_cosh_sub_outerInnerRadius hγ]))
  refine Tendsto.congr' (EventuallyEq.symm hev_split)
    ((((hlo_tendsto.add hup_tendsto).add hout).sub hin).trans_eq ?_)
  rw [outerKeyholeIntegral_def, outerOuterArcIntegral_def, outerInnerArcIntegral_def]
  simp only [F, div_eq_mul_inv]; abel_nf
private theorem eventually_norm_outerW_sub_ge_slit {γ u : ℝ} (hγ : 0 < γ)
    (hu : u ∈ Set.Icc (-outerDelta γ) (outerDelta γ)) :
    ∀ᶠ θ in 𝓝[<] Real.pi, ∀ r ∈ Set.Icc (outerInnerRadius γ) (outerOuterRadius γ),
      (1 / 5 : ℝ) * outerDelta γ ≤ ‖outerW γ (outerArcParam γ r θ) - (u : ℂ)‖ ∧
      (1 / 5 : ℝ) * outerDelta γ ≤ ‖outerW γ (outerArcParam γ r (-θ)) - (u : ℂ)‖ := by
  filter_upwards [eventually_norm_outerW_ge_slit hγ] with θ hθ r hr
  have h1 := norm_sub_norm_le (outerW γ (outerArcParam γ r θ)) (u : ℂ)
  have h2 := norm_sub_norm_le (outerW γ (outerArcParam γ r (-θ))) (u : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h1 h2
  exact ⟨by linarith [(hθ r hr).1, abs_le.mpr hu], by linarith [(hθ r hr).2, abs_le.mpr hu]⟩
private theorem norm_pow_mul_sub_ge {c₁ c₂ u : ℝ} {z : ℂ} (m k : ℕ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h1 : c₁ ≤ ‖z‖) (h2 : c₂ ≤ ‖z - (u : ℂ)‖) : c₁ ^ m * c₂ ^ k ≤ ‖z ^ m * (z - (u : ℂ)) ^ k‖ := by
  rw [norm_mul, norm_pow, norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ hc₁ h1 m) (pow_le_pow_left₀ hc₂ h2 k) (by positivity)
    (by positivity)
private theorem tendsto_outerLogPolar_integral_pow_mul_sub (α β : ℝ) {γ u : ℝ} (hγ : 0 < γ)
    (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β) (hβ0 : β ≤ 0) (m k : ℕ)
    (hu : u ∈ Set.Icc (-outerDelta γ) (outerDelta γ)) :
    Tendsto (fun θ₀ : ℝ ↦ ∫ s in (0 : ℝ)..4, deriv (outerLogPolarCurve γ θ₀) s •
        (outerAmplitude α β γ (outerLogPolarCurve γ θ₀ s) /
          ((outerW γ (outerLogPolarCurve γ θ₀ s)) ^ m *
            (outerW γ (outerLogPolarCurve γ θ₀ s) - (u : ℂ)) ^ k)))
      (𝓝[<] Real.pi) (𝓝 (outerKeyholeIntegral γ (fun z ↦ outerAmplitude α β γ z /
        ((outerW γ z) ^ m * (outerW γ z - (u : ℂ)) ^ k)))) := by
  have hd_pos := outerDelta_pos hγ
  have h65 : (6 / 5 : ℝ) * outerDelta γ ≤ 2 * outerDelta γ := by linarith
  have h15 : (1 / 5 : ℝ) * outerDelta γ ≤ outerDelta γ := by linarith
  have hmul {z : ℂ} := norm_pow_mul_sub_ge (u := u) (z := z) m k
    (by positivity : 0 ≤ (6 / 5 : ℝ) * outerDelta γ)
    (by positivity : 0 ≤ (1 / 5 : ℝ) * outerDelta γ)
  exact tendsto_outerLogPolar_integral_div α β
    (Q := fun z ↦ (outerW γ z) ^ m * (outerW γ z - (u : ℂ)) ^ k)
    (Q_upper := fun t ↦ (outerWUpper γ t) ^ m * (outerWUpper γ t - (u : ℂ)) ^ k)
    (Q_lower := fun t ↦ (outerWLower γ t) ^ m * (outerWLower γ t - (u : ℂ)) ^ k)
    hγ hα hα0 hβ hβ0 (by positivity) (((differentiableOn_outerW hγ).continuousOn.pow m).mul
      (((differentiableOn_outerW hγ).continuousOn.sub continuousOn_const).pow k))
    (fun θ hθ ↦ hmul (h65.trans (norm_outerW_ge_two_mul_outerDelta_innerArc hγ hθ))
      (h15.trans (norm_outerW_sub_ge_outerDelta_innerArc hγ hθ hu)))
    (fun θ hθ ↦ hmul (h65.trans (norm_outerW_ge_two_mul_outerDelta_outerArc hγ hθ))
      (h15.trans (norm_outerW_sub_ge_outerDelta_outerArc hγ hθ hu)))
    (by filter_upwards [eventually_norm_outerW_ge_slit hγ,
          eventually_norm_outerW_sub_ge_slit hγ hu] with θ hθ hθu r hr
        exact ⟨hmul (hθ r hr).1 (hθu r hr).1, hmul (hθ r hr).2 (hθu r hr).2⟩)
    (fun t ht ht1 ht2 ↦ ⟨((tendsto_outerW_nhdsWithin_im_pos hγ ht ht1 ht2).pow m).mul
        (((tendsto_outerW_nhdsWithin_im_pos hγ ht ht1 ht2).sub tendsto_const_nhds).pow k),
      hmul (h65.trans (norm_outerWUpper_ge_two_mul_outerDelta hγ ht ht1 ht2))
        (h15.trans (norm_outerWUpper_sub_ge_outerDelta hγ ht ht1 ht2 hu))⟩)
    (fun t ht ht1 ht2 ↦ ⟨((tendsto_outerW_nhdsWithin_im_neg hγ ht ht1 ht2).pow m).mul
        (((tendsto_outerW_nhdsWithin_im_neg hγ ht ht1 ht2).sub tendsto_const_nhds).pow k),
      hmul (h65.trans (norm_outerWLower_ge_two_mul_outerDelta hγ ht ht1 ht2))
        (h15.trans (norm_outerWLower_sub_ge_outerDelta hγ ht ht1 ht2 hu))⟩)

/-! ### Section 3: Keyhole Cauchy Formula, Asymptotic Coefficients, and Remainder Kernel -/

/-- For `0 < γ` and `u ∈ [-outerDelta γ, outerDelta γ]`, `outerSteepestZ γ u` lies in
`outerSlitDomain γ`, has distance `sinh γ ∈ (outerInnerRadius γ, outerOuterRadius γ)` from
`Real.cosh γ`, and satisfies `|arg (outerSteepestZ γ u - Real.cosh γ)| < π`. -/
theorem outerSteepestZ_in_logPolarInterior {γ u : ℝ} (hγ : 0 < γ)
    (hu : u ∈ Set.Icc (-outerDelta γ) (outerDelta γ)) :
    outerSteepestZ γ u ∈ outerSlitDomain γ ∧
      ‖outerSteepestZ γ u - Real.cosh γ‖ ∈ Set.Ioo (outerInnerRadius γ) (outerOuterRadius γ) ∧
      |Complex.arg (outerSteepestZ γ u - Real.cosh γ)| < Real.pi := by
  have hu2 := sq_lt_two_mul_of_mem_Icc_outerDelta hγ hu
  have hz_dom := outerSteepestZ_mem_outerSlitDomain hγ hu2
  exact ⟨hz_dom, (norm_outerSteepestZ_sub_cosh hγ hu2) ▸
      ⟨outerInnerRadius_lt_sinh hγ, sinh_lt_outerOuterRadius γ⟩,
    abs_lt.mpr ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _)
      (Complex.slitPlane_arg_ne_pi (sub_cosh_mem_slitPlane hz_dom))⟩⟩
/-- Keyhole Cauchy integral formula representing
`outerAmplitude α β γ (outerSteepestZ γ u) / deriv (outerW γ) (outerSteepestZ γ u)` along the
outer keyhole contour for `0 < γ`, `-1 < α ≤ 0`, `-1 < β ≤ 0`, and
`u ∈ [-outerDelta γ, outerDelta γ]`. -/
theorem outerAmplitude_div_deriv_outerW_eq_keyhole (α β : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β) (hβ0 : β ≤ 0)
    {u : ℝ} (hu : u ∈ Set.Icc (-outerDelta γ) (outerDelta γ)) :
    outerAmplitude α β γ (outerSteepestZ γ u) / deriv (outerW γ) (outerSteepestZ γ u) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        outerKeyholeIntegral γ (fun z ↦ outerAmplitude α β γ z / (outerW γ z - (u : ℂ))) := by
  set z_u := outerSteepestZ γ u; have hu2 := sq_lt_two_mul_of_mem_Icc_outerDelta hγ hu
  obtain ⟨hz_dom, hnorm_ioo, harg_lt⟩ := outerSteepestZ_in_logPolarInterior hγ hu
  let H : ℂ → ℂ := dslope (outerW γ) z_u
  have hH_mul (z : ℂ) : (z - z_u) * H z = outerW γ z - (u : ℂ) := by
    rw [← outerW_outerSteepestZ hγ hu2]
    simpa [H, smul_eq_mul] using sub_smul_dslope (outerW γ) z_u z
  have hH_ne : ∀ z ∈ outerSlitDomain γ, H z ≠ 0 := fun z hz h0 ↦ by
    by_cases hzz : z = z_u
    · subst hzz; simp only [H, dslope_same] at h0
      exact deriv_outerW_outerSteepestZ_ne_zero hγ hu2 h0
    · have hm := hH_mul z; rw [h0, mul_zero] at hm
      exact hzz ((outerW_eq_ofReal_iff hγ hu2 hz).mp (sub_eq_zero.mp hm.symm))
  let G : ℂ → ℂ := fun z ↦ outerAmplitude α β γ z / H z
  have hG_diff : DifferentiableOn ℂ G (outerSlitDomain γ) :=
    (differentiableOn_outerAmplitude α β γ).div
      ((Complex.differentiableOn_dslope ((isOpen_outerSlitDomain γ).mem_nhds hz_dom)).mpr
        (differentiableOn_outerW hγ)) hH_ne
  set ζ_u := Complex.log (z_u - Real.cosh γ)
  have hlp_zu : outerLogPolar γ ζ_u = z_u := by
    rw [outerLogPolar, Complex.exp_log (Complex.slitPlane_ne_zero (sub_cosh_mem_slitPlane hz_dom)),
      add_sub_cancel]
  have hζu_re : ζ_u.re ∈ Set.Ioo (Real.log (outerInnerRadius γ)) (Real.log (outerOuterRadius γ)) :=
    Complex.log_re (z_u - Real.cosh γ) ▸ ⟨Real.log_lt_log (outerInnerRadius_pos hγ) hnorm_ioo.1,
      Real.log_lt_log ((outerInnerRadius_pos hγ).trans hnorm_ioo.1) hnorm_ioo.2⟩
  have hζu_im : |ζ_u.im| < Real.pi := by rwa [Complex.log_im]
  have hev_eq : ∀ᶠ θ₀ in 𝓝[<] Real.pi, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∫ s in (0 : ℝ)..4, deriv (outerLogPolarCurve γ θ₀) s •
        (outerAmplitude α β γ (outerLogPolarCurve γ θ₀ s) /
          (outerW γ (outerLogPolarCurve γ θ₀ s) - (u : ℂ)))) =
      outerAmplitude α β γ z_u / deriv (outerW γ) z_u := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (max_lt Real.pi_pos hζu_im)),
      self_mem_nhdsWithin] with θ₀ hθ_gt (hθpi : θ₀ < Real.pi)
    have hθ0 : 0 < θ₀ := (le_max_left _ _).trans_lt hθ_gt
    have hζu_rect : ζ_u ∈ Set.Ioo (outerRectCorner1 γ θ₀).re (outerRectCorner2 γ θ₀).re ×ℂ
        Set.Ioo (outerRectCorner1 γ θ₀).im (outerRectCorner2 γ θ₀).im :=
      ⟨by simpa [outerRectCorner1, outerRectCorner2] using hζu_re,
        by simpa [outerRectCorner1, outerRectCorner2] using
          abs_lt.mp ((le_max_right _ _).trans_lt hθ_gt)⟩
    have hcongr : (∫ s in (0 : ℝ)..4, deriv (outerLogPolarCurve γ θ₀) s •
          (outerAmplitude α β γ (outerLogPolarCurve γ θ₀ s) /
            (outerW γ (outerLogPolarCurve γ θ₀ s) - (u : ℂ)))) =
        ∫ s in (0 : ℝ)..4, deriv (outerLogPolarCurve γ θ₀) s •
          (G (outerLogPolarCurve γ θ₀ s) / (outerLogPolarCurve γ θ₀ s - z_u)) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        congr 1; dsimp only [G]; rw [div_div, mul_comm (H _), hH_mul]
    rw [hcongr,
      TauCeti.Contour.cauchyIntegralFormula_starConvex (starConvex_outerSlitDomain hγ)
        (isOpen_outerSlitDomain γ) hG_diff (isPiecewiseC1On_outerLogPolarCurve γ θ₀)
        (fun s _ ↦ outerLogPolarCurve_mem_outerSlitDomain hθ0 hθpi s) (by simp [outerLogPolarCurve])
        (fun s hs ↦ hlp_zu ▸ outerLogPolarCurve_ne_of_mem_rect hθ0 hθpi (abs_lt.mp hζu_im)
          hζu_rect s hs),
      ← hlp_zu, windingNumber_outerLogPolarCurve_eq_one hθ0 hθpi hζu_rect, hlp_zu, mul_one,
      inv_mul_cancel_left₀ two_pi_I_ne_zero]
    simp [G, H, dslope_same]
  have htend := tendsto_outerLogPolar_integral_pow_mul_sub α β hγ hα hα0 hβ hβ0 0 1 hu
  simp only [pow_zero, pow_one, one_mul] at htend
  have hne_pi : (𝓝[<] Real.pi).NeBot := nhdsWithin_Iio_neBot le_rfl
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (EventuallyEq.symm hev_eq))
    (htend.const_mul ((2 * (Real.pi : ℂ) * Complex.I)⁻¹))
/-- Keyhole contour representation of `asymptoticCoeffReal α β j (Real.exp γ)` for `0 < γ`,
`-1 < α ≤ 0`, `-1 < β ≤ 0`, and `j : ℕ`. -/
theorem asymptoticCoeffReal_exp_eq_keyhole (α β : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β) (hβ0 : β ≤ 0) (j : ℕ) :
    -(((Real.Gamma ((j : ℝ) + 1 / 2) * Real.sqrt (Real.exp (2 * γ) - 1) /
        (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α *
          (Real.exp γ + 1) ^ β) : ℝ) : ℂ)) *
      outerKeyholeIntegral γ (fun z ↦ outerAmplitude α β γ z / (outerW γ z) ^ (2 * j + 1)) =
      (asymptoticCoeffReal α β j (Real.exp γ) : ℂ) := by
  set pref : ℂ := -(((Real.Gamma ((j : ℝ) + 1 / 2) * Real.sqrt (Real.exp (2 * γ) - 1) /
      (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α *
        (Real.exp γ + 1) ^ β) : ℝ) : ℂ))
  set ζ₀ : ℂ := (Real.log (Real.sinh γ) : ℂ); have hs_pos := Real.sinh_pos_iff.mpr hγ
  have hlp_exp : outerLogPolar γ ζ₀ = (Real.exp γ : ℂ) := by
    rw [outerLogPolar, show ζ₀ = ((Real.log (Real.sinh γ) : ℝ) : ℂ) from rfl,
      ← Complex.ofReal_exp, Real.exp_log hs_pos]
    exact_mod_cast (show Real.cosh γ + Real.sinh γ = Real.exp γ by
      rw [Real.cosh_eq, Real.sinh_eq]; ring)
  have hev_eq : ∀ᶠ θ₀ in 𝓝[<] Real.pi,
      pref * (∫ s in (0 : ℝ)..4, deriv (outerLogPolarCurve γ θ₀) s •
        (outerAmplitude α β γ (outerLogPolarCurve γ θ₀ s) /
          (outerW γ (outerLogPolarCurve γ θ₀ s)) ^ (2 * j + 1))) =
      (asymptoticCoeffReal α β j (Real.exp γ) : ℂ) := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds
        (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)),
      self_mem_nhdsWithin] with θ₀ hθ1 (hθ2 : θ₀ < Real.pi)
    have hθ0 : 0 < θ₀ := by linarith [Real.pi_pos, Set.mem_Ioi.mp hθ1]
    have hζ₀_rect : ζ₀ ∈ Set.Ioo (outerRectCorner1 γ θ₀).re (outerRectCorner2 γ θ₀).re ×ℂ
        Set.Ioo (outerRectCorner1 γ θ₀).im (outerRectCorner2 γ θ₀).im :=
      ⟨by simpa [ζ₀, outerRectCorner1, outerRectCorner2] using
          ⟨Real.log_lt_log (outerInnerRadius_pos hγ) (outerInnerRadius_lt_sinh hγ),
            Real.log_lt_log hs_pos (sinh_lt_outerOuterRadius γ)⟩,
        by simpa [ζ₀, outerRectCorner1, outerRectCorner2] using And.intro (neg_lt_zero.mpr hθ0) hθ0⟩
    exact asymptoticCoeffReal_exp_eq_contourIntegral α β hγ j
      (isPiecewiseC1On_outerLogPolarCurve γ θ₀)
      (fun s _ ↦ outerLogPolarCurve_mem_outerSlitDomain hθ0 hθ2 s) (by simp [outerLogPolarCurve])
      (fun s hs ↦ hlp_exp ▸ outerLogPolarCurve_ne_of_mem_rect hθ0 hθ2
        ⟨by simp [ζ₀, Real.pi_pos], by simp [ζ₀, Real.pi_pos]⟩ hζ₀_rect s hs)
      (by rw [← hlp_exp]; exact windingNumber_outerLogPolarCurve_eq_one hθ0 hθ2 hζ₀_rect)
  have htend := tendsto_outerLogPolar_integral_pow_mul_sub α β hγ hα hα0 hβ hβ0 (2 * j + 1) 0
    ⟨by linarith [outerDelta_pos hγ], (outerDelta_pos hγ).le⟩
  simp only [pow_zero, mul_one] at htend
  have hne_pi : (𝓝[<] Real.pi).NeBot := nhdsWithin_Iio_neBot le_rfl
  exact tendsto_nhds_unique (htend.const_mul pref)
    (tendsto_const_nhds.congr' (EventuallyEq.symm hev_eq))
/-- Leading outer asymptotic coefficient normalization
`asymptoticCoeffReal α β 0 (Real.exp γ) = 1`. -/
theorem asymptoticCoeffReal_zero_exp (α β γ : ℝ) :
    asymptoticCoeffReal α β 0 (Real.exp γ) = 1 :=
  asymptoticCoeffReal_zero α β (Real.exp γ)
/-- Keyhole normalization identity for `j = 0`: the leading keyhole integral of
`outerAmplitude α β γ z / outerW γ z` evaluates to `1` after multiplying by the saddle prefactor. -/
theorem outerKeyholeIntegral_div_outerW (α β : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β) (hβ0 : β ≤ 0) :
    -(((Real.sqrt (Real.exp (2 * γ) - 1) /
        (4 * Real.pi * Real.exp γ * (Real.exp γ - 1) ^ α *
          (Real.exp γ + 1) ^ β) : ℝ) : ℂ)) *
      outerKeyholeIntegral γ (fun z ↦ outerAmplitude α β γ z / outerW γ z) = 1 := by
  have hj0 := asymptoticCoeffReal_exp_eq_keyhole α β hγ hα hα0 hβ hβ0 0
  simp only [Nat.mul_zero, zero_add, pow_one, Nat.cast_zero, Real.Gamma_one_half_eq,
    asymptoticCoeffReal_zero_exp, Complex.ofReal_one] at hj0
  have hpi3 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add Real.pi_pos,
      Real.rpow_one]
  rwa [show Real.sqrt (Real.exp (2 * γ) - 1) /
      (4 * Real.pi * Real.exp γ * (Real.exp γ - 1) ^ α * (Real.exp γ + 1) ^ β) =
      Real.sqrt Real.pi * Real.sqrt (Real.exp (2 * γ) - 1) /
      (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α * (Real.exp γ + 1) ^ β) by
    rw [hpi3]; field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos] ]
/-- Outer keyhole remainder kernel `C_p(u)` integrating
`outerAmplitude α β γ z / ((outerW γ z) ^ (2 * p) * (outerW γ z - u))` along `Γ^0`. -/
noncomputable def outerRemainderKernel (α β γ : ℝ) (p : ℕ) (u : ℝ) : ℂ :=
  outerKeyholeIntegral γ
    (fun z ↦ outerAmplitude α β γ z / ((outerW γ z) ^ (2 * p) * (outerW γ z - (u : ℂ))))
theorem outerRemainderKernel_def (α β γ : ℝ) (p : ℕ) (u : ℝ) :
    outerRemainderKernel α β γ p u =
      outerKeyholeIntegral γ
        (fun z ↦ outerAmplitude α β γ z / ((outerW γ z) ^ (2 * p) * (outerW γ z - (u : ℂ)))) :=
  by rfl
private theorem geom_div_sub_identity (g w u : ℂ) (hw : w ≠ 0) (hwu : w - u ≠ 0) :
    ∀ n : ℕ, g / (w - u) =
      (∑ k ∈ Finset.range n, u ^ k * (g / w ^ (k + 1))) + u ^ n * (g / (w ^ n * (w - u)))
  | 0 => by simp
  | n + 1 => by
      rw [geom_div_sub_identity g w u hw hwu n, Finset.sum_range_succ, add_assoc]
      congr 1; rw [pow_succ w n]; field_simp [hw, pow_ne_zero n hw, hwu]; ring
/-- Truncated geometric-series expansion of the keyhole Cauchy integral into inverse-power
moments and `outerRemainderKernel`. -/
theorem outerKeyholeIntegral_div_sub_eq_sum (α β : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β) (hβ0 : β ≤ 0) (p : ℕ)
    {u : ℝ} (hu : u ∈ Set.Icc (-outerDelta γ) (outerDelta γ)) :
    outerKeyholeIntegral γ (fun z ↦ outerAmplitude α β γ z / (outerW γ z - (u : ℂ))) =
      (∑ k ∈ Finset.range (2 * p),
        (u : ℂ) ^ k * outerKeyholeIntegral γ
          (fun z ↦ outerAmplitude α β γ z / (outerW γ z) ^ (k + 1))) +
      (u : ℂ) ^ (2 * p) * outerRemainderKernel α β γ p u := by
  have hd_pos := outerDelta_pos hγ
  have hev_eq : ∀ᶠ θ₀ in 𝓝[<] Real.pi,
      (∫ s in (0 : ℝ)..4, deriv (outerLogPolarCurve γ θ₀) s •
        (outerAmplitude α β γ (outerLogPolarCurve γ θ₀ s) /
          (outerW γ (outerLogPolarCurve γ θ₀ s) - (u : ℂ)))) =
      (∑ k ∈ Finset.range (2 * p), (u : ℂ) ^ k *
        (∫ s in (0 : ℝ)..4, deriv (outerLogPolarCurve γ θ₀) s •
          (outerAmplitude α β γ (outerLogPolarCurve γ θ₀ s) /
            (outerW γ (outerLogPolarCurve γ θ₀ s)) ^ (k + 1)))) +
      (u : ℂ) ^ (2 * p) * (∫ s in (0 : ℝ)..4, deriv (outerLogPolarCurve γ θ₀) s •
        (outerAmplitude α β γ (outerLogPolarCurve γ θ₀ s) /
          ((outerW γ (outerLogPolarCurve γ θ₀ s)) ^ (2 * p) *
            (outerW γ (outerLogPolarCurve γ θ₀ s) - (u : ℂ))))) := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds
        (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)),
      self_mem_nhdsWithin, eventually_norm_outerW_ge_slit hγ] with θ₀ hθ1 (hθ2 : θ₀ < Real.pi) hQs
    have hθ0 : 0 < θ₀ := by linarith [Real.pi_pos, Set.mem_Ioi.mp hθ1]
    set c := outerLogPolarCurve γ θ₀; have hc_pw := isPiecewiseC1On_outerLogPolarCurve γ θ₀
    have hw_ge (s : ℝ) : (6 / 5 : ℝ) * outerDelta γ ≤ ‖outerW γ (c s)‖ := by
      set ζ := Complex.rectBoundary (outerRectCorner1 γ θ₀) (outerRectCorner2 γ θ₀) s
      rw [show c s = outerArcParam γ (Real.exp ζ.re) ζ.im from outerLogPolar_eq_outerArcParam γ ζ]
      rcases frontier_rect_dichotomy hγ hθ0 (Complex.rectBoundary_mem_frontier s) with
        ⟨hr_m, him_m⟩ | ⟨hre_m, him_m⟩
      · exact him_m.elim (fun h ↦ h ▸ (hQs _ hr_m).2) (fun h ↦ h ▸ (hQs _ hr_m).1)
      · have him_ioo : ζ.im ∈ Set.Ioo (-Real.pi) Real.pi :=
          ⟨by linarith [him_m.1], by linarith [him_m.2]⟩
        have h65 : (6 / 5 : ℝ) * outerDelta γ ≤ 2 * outerDelta γ := by linarith
        exact hre_m.elim
          (fun h ↦ h ▸ h65.trans (norm_outerW_ge_two_mul_outerDelta_innerArc hγ him_ioo))
          (fun h ↦ h ▸ h65.trans (norm_outerW_ge_two_mul_outerDelta_outerArc hγ him_ioo))
    have hw_ne (s : ℝ) : outerW γ (c s) ≠ 0 :=
      norm_ne_zero_iff.mp (ne_of_gt ((by positivity : 0 < (6 / 5 : ℝ) * outerDelta γ).trans_le
        (hw_ge s)))
    have hwu_ne (s : ℝ) : outerW γ (c s) - (u : ℂ) ≠ 0 := by
      have htri := norm_sub_norm_le (outerW γ (c s)) (u : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at htri
      exact norm_ne_zero_iff.mp (ne_of_gt (by linarith [hw_ge s, abs_le.mpr hu]))
    have hint_div {Q : ℂ → ℂ} (hQ_cont : ContinuousOn Q (outerSlitDomain γ))
        (hQ_ne : ∀ s ∈ Set.uIcc 0 4, Q (c s) ≠ 0) :
        IntervalIntegrable (fun s ↦ deriv c s • (outerAmplitude α β γ (c s) / Q (c s)))
          volume 0 4 :=
      (hc_pw.intervalIntegrable_deriv.continuousOn_mul
        (((differentiableOn_outerAmplitude α β γ).continuousOn.comp hc_pw.continuousOn
          fun s _ ↦ outerLogPolarCurve_mem_outerSlitDomain hθ0 hθ2 s).div
          (hQ_cont.comp hc_pw.continuousOn
            fun s _ ↦ outerLogPolarCurve_mem_outerSlitDomain hθ0 hθ2 s) hQ_ne)).congr
        fun s _ ↦ by simp only [c, Pi.div_apply, Function.comp_apply, smul_eq_mul, mul_comm]
    let fk : ℕ → ℝ → ℂ := fun k s ↦
      (u : ℂ) ^ k * (deriv c s • (outerAmplitude α β γ (c s) / (outerW γ (c s)) ^ (k + 1)))
    have hint_k : ∀ k ∈ Finset.range (2 * p), IntervalIntegrable (fk k) volume 0 4 := fun k _ ↦
      (hint_div ((differentiableOn_outerW hγ).continuousOn.pow (k + 1))
        fun s _ ↦ pow_ne_zero _ (hw_ne s)).const_mul _
    have hint_rem := (hint_div (((differentiableOn_outerW hγ).continuousOn.pow (2 * p)).mul
      ((differentiableOn_outerW hγ).continuousOn.sub continuousOn_const))
      fun s _ ↦ mul_ne_zero (pow_ne_zero _ (hw_ne s)) (hwu_ne s)).const_mul ((u : ℂ) ^ (2 * p))
    have hpt : Set.EqOn
        (fun s ↦ deriv c s • (outerAmplitude α β γ (c s) / (outerW γ (c s) - (u : ℂ))))
        (fun s ↦ (∑ k ∈ Finset.range (2 * p), fk k s) + (u : ℂ) ^ (2 * p) *
          (deriv c s • (outerAmplitude α β γ (c s) /
            ((outerW γ (c s)) ^ (2 * p) * (outerW γ (c s) - (u : ℂ))))))
        (Set.uIcc 0 4) := fun s _ ↦ by
      dsimp only [fk]
      rw [geom_div_sub_identity (outerAmplitude α β γ (c s)) (outerW γ (c s)) (u : ℂ)
        (hw_ne s) (hwu_ne s) (2 * p), smul_eq_mul, mul_add, Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul]; ring)
        (by rw [smul_eq_mul]; ring)
    have hsum_int : IntervalIntegrable (fun s ↦ ∑ k ∈ Finset.range (2 * p), fk k s) volume 0 4 := by
      convert IntervalIntegrable.sum (Finset.range (2 * p)) hint_k using 1; funext s; simp
    have hint_rem' : IntervalIntegrable (fun s ↦ (u : ℂ) ^ (2 * p) *
        (deriv c s • (outerAmplitude α β γ (c s) /
          ((outerW γ (c s)) ^ (2 * p) * (outerW γ (c s) - (u : ℂ)))))) volume 0 4 := by
      simpa [c] using hint_rem
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_add hsum_int hint_rem',
      intervalIntegral.integral_finsetSum hint_k, intervalIntegral.integral_const_mul]
    exact congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _)
  have hsub := tendsto_outerLogPolar_integral_pow_mul_sub α β hγ hα hα0 hβ hβ0 0 1 hu
  simp only [pow_zero, pow_one, one_mul] at hsub
  have hrem := tendsto_outerLogPolar_integral_pow_mul_sub α β hγ hα hα0 hβ hβ0 (2 * p) 1 hu
  simp only [pow_one, ← outerRemainderKernel_def] at hrem
  have hsum_tend := tendsto_finsetSum (Finset.range (2 * p)) fun k _ ↦ by
    have hk := tendsto_outerLogPolar_integral_pow_mul_sub α β hγ hα hα0 hβ hβ0 (k + 1) 0 hu
    simp only [pow_zero, mul_one] at hk; exact hk.const_mul ((u : ℂ) ^ k)
  have hne_pi : (𝓝[<] Real.pi).NeBot := nhdsWithin_Iio_neBot le_rfl
  exact tendsto_nhds_unique hsub
    ((hsum_tend.add (hrem.const_mul ((u : ℂ) ^ (2 * p)))).congr' (EventuallyEq.symm hev_eq))
/-! ### Section 4: Keyhole Amplitude Bound `outerMg` and Lemma 3 (`\label{Le:Cpo}`) -/
/-- Explicit keyhole amplitude integral bound `M_g` from `\label{Eq:Mg}`. -/
noncomputable def outerMg (α β γ : ℝ) : ℝ :=
  2 * (Real.pi + 9 / (β + 1) + 2 / ((β + 1) * (Real.cosh γ - 1)) +
    4 * (Real.cosh γ + 2) ^ 4 * (Real.cosh γ - 1) ^ α / (α + 1) +
    2 * Real.pi * (Real.cosh γ - 1) ^ α)
theorem outerMg_def (α β γ : ℝ) :
    outerMg α β γ = 2 * (Real.pi + 9 / (β + 1) + 2 / ((β + 1) * (Real.cosh γ - 1)) +
      4 * (Real.cosh γ + 2) ^ 4 * (Real.cosh γ - 1) ^ α / (α + 1) +
      2 * Real.pi * (Real.cosh γ - 1) ^ α) := by rfl
/-- Polynomial-in-`cosh γ` upper bound `\label{Eq:Mg}` on `outerMg α β γ` for
`0 < γ`, `-1 < β ≤ α ≤ 0`. -/
theorem outerMg_le {α β γ : ℝ} (hγ : 0 < γ) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) :
    outerMg α β γ ≤ 10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1)) := by
  have hc := Real.one_lt_cosh.mpr hγ.ne'; have hc1 : 0 < Real.cosh γ - 1 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hca_le : (Real.cosh γ - 1) ^ α ≤ (Real.cosh γ + 2) / (Real.cosh γ - 1) := by
    rcases le_or_gt (Real.cosh γ - 1) 1 with hle | hgt
    · have h1 := Real.rpow_le_rpow_of_exponent_ge hc1 hle (by linarith : (-1 : ℝ) ≤ α)
      rw [Real.rpow_neg_one, ← one_div] at h1
      exact h1.trans (div_le_div_of_nonneg_right (by linarith) hc1.le)
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hgt.le hα0).trans
        ((le_div_iff₀ hc1).mpr (by linarith))
  have hc_mul_pos : 0 < (β + 1) * (Real.cosh γ - 1) := mul_pos hβ1 hc1
  have h1 : Real.pi ≤ 4 * (Real.cosh γ + 2) / ((β + 1) * (Real.cosh γ - 1)) := by
    rw [le_div_iff₀ hc_mul_pos]; nlinarith [hpi, Real.pi_pos]
  have h2 : 9 / (β + 1) = 9 * (Real.cosh γ - 1) / ((β + 1) * (Real.cosh γ - 1)) := by
    field_simp [hβ1.ne', hc1.ne']
  have h3 : 4 * (Real.cosh γ + 2) ^ 4 * (Real.cosh γ - 1) ^ α / (α + 1) ≤
      4 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1)) :=
    (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hca_le (by positivity)) hβ1
      (by linarith)).trans_eq (by field_simp [hβ1.ne', hc1.ne'])
  have h4 : 2 * Real.pi * (Real.cosh γ - 1) ^ α ≤
      8 * (Real.cosh γ + 2) / ((β + 1) * (Real.cosh γ - 1)) := by
    refine (mul_le_mul (by linarith [hpi] : 2 * Real.pi ≤ 8) hca_le (by positivity)
      (by norm_num)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hc_mul_pos
      (mul_le_of_le_one_left hc1.le (by linarith))
  have hsum : Real.pi + 9 / (β + 1) + 2 / ((β + 1) * (Real.cosh γ - 1)) +
      4 * (Real.cosh γ + 2) ^ 4 * (Real.cosh γ - 1) ^ α / (α + 1) +
      2 * Real.pi * (Real.cosh γ - 1) ^ α ≤ (4 * (Real.cosh γ + 2) + 9 * (Real.cosh γ - 1) + 2 +
        4 * (Real.cosh γ + 2) ^ 5 + 8 * (Real.cosh γ + 2)) / ((β + 1) * (Real.cosh γ - 1)) := by
    rw [h2, add_div, add_div, add_div, add_div]; linarith [h1, h3, h4]
  have hnum : 2 * (4 * (Real.cosh γ + 2) + 9 * (Real.cosh γ - 1) + 2 +
      4 * (Real.cosh γ + 2) ^ 5 + 8 * (Real.cosh γ + 2)) ≤ 10 * (Real.cosh γ + 2) ^ 5 := by
    set u := Real.cosh γ + 2; have hu2 : 9 ≤ u ^ 2 := by nlinarith
    have hu4 : 81 ≤ u ^ 4 := by nlinarith
    rw [show Real.cosh γ - 1 = u - 3 by dsimp only [u]; ring]; nlinarith
  rw [outerMg_def]
  exact (mul_le_mul_of_nonneg_left hsum zero_le_two).trans
    ((mul_div_assoc' _ _ _).le.trans (div_le_div_of_nonneg_right hnum hc_mul_pos.le))
private theorem norm_integral_le_abs_sub {F_up : ℝ → ℂ} {a b c C s : ℝ} (hab : a ≤ b)
    (hs : -1 < s) (hc : c = a ∨ c = b)
    (h_le : ∀ᵐ t ∂volume, t ∈ Set.Ioc a b → ‖F_up t‖ ≤ C * |t - c| ^ s) :
    ‖∫ t in a..b, F_up t‖ ≤ C * ((b - a) ^ (s + 1) / (s + 1)) := by
  have hi_abs : IntervalIntegrable (fun t : ℝ ↦ |t - c| ^ s) volume a b := by
    simpa [sub_add_cancel] using (intervalIntegrable_abs_rpow hs (a - c) (b - c)).comp_sub_right c
  have hpos : (∫ x in (0 : ℝ)..(b - a), |x| ^ s) = (b - a) ^ (s + 1) / (s + 1) := by
    rw [intervalIntegral.integral_congr (g := fun x : ℝ ↦ x ^ s) fun x hx ↦ by
        rw [Set.uIcc_of_le (sub_nonneg.mpr hab)] at hx; exact congrArg (· ^ s) (abs_of_nonneg hx.1),
      integral_rpow (Or.inl hs), Real.zero_rpow (by linarith), sub_zero]
  have hi_eq : (∫ t in a..b, |t - c| ^ s) = (b - a) ^ (s + 1) / (s + 1) := by
    rcases hc with rfl | rfl
    · rw [← hpos]; simpa [sub_self] using intervalIntegral.integral_comp_sub_right
        (f := fun x : ℝ ↦ |x| ^ s) c (a := c) (b := b)
    · rw [← hpos, intervalIntegral.integral_congr (g := fun t : ℝ ↦ |c - t| ^ s)
        fun t _ ↦ congrArg (· ^ s) (abs_sub_comm t c)]
      simpa [sub_self] using intervalIntegral.integral_comp_sub_left
        (f := fun x : ℝ ↦ |x| ^ s) c (a := a) (b := c)
  have hle := intervalIntegral.norm_integral_le_of_norm_le hab h_le (hi_abs.const_mul C)
  rwa [intervalIntegral.integral_const_mul, hi_eq] at hle
private theorem continuousAt_slitReal_congr {γ : ℝ} {f g : ℝ → ℂ} {t : ℝ}
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) (hg : ContinuousAt g t)
    (heq : ∀ s : ℝ, s < Real.cosh γ → s ≠ -1 → s ≠ 1 → f s = g s) : ContinuousAt f t := by
  refine hg.congr ?_
  filter_upwards [(isOpen_slitReal γ).mem_nhds ⟨ht, by simp [ht1, ht2]⟩] with s ⟨hsc, hs12⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs12
  exact (heq s hsc hs12.1 hs12.2).symm
private theorem upperSlit_norm_integral_le {α β γ B : ℝ} {F_up : ℝ → ℂ}
    (hγ : 0 < γ) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (hB : 0 ≤ B)
    (hF_cont : ∀ t : ℝ, t < Real.cosh γ → t ≠ -1 → t ≠ 1 → ContinuousAt F_up t)
    (hF_bound : ∀ t ∈ Set.Icc (Real.cosh γ - outerOuterRadius γ) (Real.cosh γ - outerInnerRadius γ),
      t ≠ -1 → t ≠ 1 → ‖F_up t‖ ≤ B * ‖outerAmplitudeUpper α β γ t‖) :
    ‖outerUpperSlitIntegral γ F_up‖ ≤ B * (9 / (β + 1) + 2 / ((β + 1) * (Real.cosh γ - 1)) +
      4 * (Real.cosh γ + 2) ^ 4 * (Real.cosh γ - 1) ^ α / (α + 1)) := by
  have hc := Real.one_lt_cosh.mpr hγ.ne'; have hc1 : 0 < Real.cosh γ - 1 := by linarith
  have hα : -1 < α := hβ.trans_le hβα; have hβ0 : β ≤ 0 := hβα.trans hα0
  have hα1 : 0 < α + 1 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  set a := Real.cosh γ - outerOuterRadius γ; set b := Real.cosh γ - outerInnerRadius γ
  have ha1 := cosh_sub_outerOuterRadius_lt_neg_one γ
  have hb1 := one_lt_cosh_sub_outerInnerRadius hγ; have hrx := outerInnerRadius_pos hγ
  have hint_sub (c d : ℝ) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
      IntervalIntegrable F_up volume c d := by
    have hmeas : AEStronglyMeasurable F_up (volume.restrict (Ι c d)) := by
      rw [Set.uIoc_of_le hcd, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hset : (Set.Ioo c d \ ({-1, 1} : Set ℝ)) =ᵐ[volume] Set.Ioo c d := by
        filter_upwards [ae_ne_pm_one] with t ⟨ht1, ht2⟩
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [ht1, ht2]⟩⟩
      rw [← Measure.restrict_congr_set hset]
      exact ContinuousOn.aestronglyMeasurable
        (fun t (ht : t ∈ Set.Ioo c d \ ({-1, 1} : Set ℝ)) ↦
          (hF_cont t (by linarith [ht.1.2, hdb]) (fun h ↦ ht.2 (by simp [h]))
            (fun h ↦ ht.2 (by simp [h]))).continuousWithinAt) (measurableSet_Ioo.diff (by simp))
    refine (intervalIntegrable_slitMajorant hα hβ c d (B / outerInnerRadius γ)).mono_fun' hmeas ?_
    change ∀ᵐ t ∂volume.restrict (Ι c d),
      ‖F_up t‖ ≤ B / outerInnerRadius γ * (|t + 1| ^ β + |t - 1| ^ α)
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_ne_pm_one] with t ⟨ht1, ht2⟩ ht_mem
    rw [Set.uIoc_of_le hcd] at ht_mem
    have hamp : ‖outerAmplitudeUpper α β γ t‖ ≤
        (|t + 1| ^ β + |t - 1| ^ α) / outerInnerRadius γ := by
      rw [norm_outerAmplitudeUpper α β (by linarith [ht_mem.2, hdb]) ht1 ht2]
      exact (div_le_div_of_nonneg_right (abs_sub_rpow_mul_le_add hα0 hβ0) (abs_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) hrx
          (by rw [abs_of_neg (by linarith [ht_mem.2, hdb])]; linarith [ht_mem.2, hdb]))
    exact (hF_bound t ⟨hac.trans ht_mem.1.le, ht_mem.2.trans hdb⟩ ht1 ht2).trans
      ((mul_le_mul_of_nonneg_left hamp hB).trans_eq (by ring))
  have hi1 := hint_sub a (-1) le_rfl ha1.le (by linarith [hb1])
  have hi2 := hint_sub (-1) 1 (by linarith [ha1]) (by norm_num) hb1.le
  have hi3 := hint_sub 1 b (by linarith [ha1]) hb1.le le_rfl
  have hbnd1 : ‖∫ t in a..(-1 : ℝ), F_up t‖ ≤ B * (9 / (β + 1)) := by
    have hle := norm_integral_le_abs_sub (F_up := F_up) (C := B / (Real.cosh γ + 1))
      ha1.le hβ (Or.inr rfl) (by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (-1 : ℝ))] with t ht htm
        have hmem : t ∈ Set.Ico a (-1) := ⟨htm.1.le, lt_of_le_of_ne htm.2 ht⟩
        simpa [sub_neg_eq_add, mul_div_assoc', div_mul_eq_mul_div] using
          (hF_bound t ⟨hmem.1, by linarith [hmem.2, hb1]⟩ ht (by linarith [htm.2])).trans
            (mul_le_mul_of_nonneg_left (norm_outerAmplitudeUpper_slit1_le hγ hα0 hmem) hB))
    rw [show -1 - a = 9 * (Real.cosh γ + 1) by
      dsimp only [a]; rw [outerOuterRadius_def]; ring] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by linarith) (by linarith)) hβ1.le) (by positivity)).trans_eq
      (by field_simp [(by linarith : Real.cosh γ + 1 ≠ 0), hβ1.ne']))
  have hbnd2 : ‖∫ t in (-1 : ℝ)..1, F_up t‖ ≤ 2 * B / ((β + 1) * (Real.cosh γ - 1)) := by
    have hi2a := hint_sub (-1) 0 (by linarith [ha1]) (by norm_num) (by linarith [hb1])
    have hi2b := hint_sub 0 1 (by linarith [ha1]) (by norm_num) hb1.le
    have h2a : ‖∫ t in (-1 : ℝ)..0, F_up t‖ ≤ B / ((β + 1) * (Real.cosh γ - 1)) := by
      refine (norm_integral_le_abs_sub (F_up := F_up) (a := -1) (b := 0)
        (C := B / (Real.cosh γ - 1)) (by norm_num) hβ (Or.inl rfl) ?_).trans_eq
        (by rw [sub_neg_eq_add, zero_add, Real.one_rpow]; field_simp [hc1.ne', hβ1.ne'])
      filter_upwards with t htm
      have ha_le : |t - 1| ^ α ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one
          (by rw [abs_of_neg (by linarith [htm.2])]; linarith [htm.2] : 1 ≤ |t - 1|) hα0
      simpa [sub_neg_eq_add, mul_div_assoc', div_mul_eq_mul_div] using
        (hF_bound t ⟨by linarith [ha1, htm.1], by linarith [htm.2, hb1]⟩ htm.1.ne'
          (by linarith [htm.2])).trans (mul_le_mul_of_nonneg_left
            ((norm_outerAmplitudeUpper_slit2_le hγ ⟨htm.1, by linarith [htm.2]⟩).trans
              (div_le_div_of_nonneg_right
                (by simpa using mul_le_mul_of_nonneg_right ha_le (by positivity)) hc1.le)) hB)
    have h2b : ‖∫ t in (0 : ℝ)..1, F_up t‖ ≤ B / ((β + 1) * (Real.cosh γ - 1)) := by
      have hle := norm_integral_le_abs_sub (F_up := F_up) (a := 0) (b := 1)
        (C := B / (Real.cosh γ - 1)) zero_le_one hα (Or.inr rfl) (by
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht htm
          have hb_le : |t + 1| ^ β ≤ 1 := by
            simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one
              (by rw [abs_of_pos (by linarith [htm.1])]; linarith [htm.1] : 1 ≤ |t + 1|) hβ0
          simpa [mul_div_assoc', div_mul_eq_mul_div] using
            (hF_bound t ⟨by linarith [ha1, htm.1], by linarith [htm.2, hb1]⟩ (by linarith [htm.1])
              ht).trans (mul_le_mul_of_nonneg_left ((norm_outerAmplitudeUpper_slit2_le hγ
                ⟨by linarith [htm.1], lt_of_le_of_ne htm.2 ht⟩).trans (div_le_div_of_nonneg_right
                  (by simpa using mul_le_mul_of_nonneg_left hb_le (by positivity)) hc1.le)) hB))
      have hle' : ‖∫ t in (0 : ℝ)..1, F_up t‖ ≤ B / ((α + 1) * (Real.cosh γ - 1)) :=
        hle.trans_eq (by rw [sub_zero, Real.one_rpow]; field_simp [hc1.ne', hα1.ne'])
      exact hle'.trans (div_le_div_of_nonneg_left hB (mul_pos hβ1 hc1)
        (mul_le_mul_of_nonneg_right (by linarith) hc1.le))
    rw [← intervalIntegral.integral_add_adjacent_intervals hi2a hi2b]
    exact (norm_add_le _ _).trans ((add_le_add h2a h2b).trans_eq (by ring))
  have hbnd3 : ‖∫ t in (1 : ℝ)..b, F_up t‖ ≤
      B * (4 * (Real.cosh γ + 2) ^ 4 * (Real.cosh γ - 1) ^ α / (α + 1)) := by
    set C3 := 4 * (Real.cosh γ + 2) ^ 4 / (Real.cosh γ - 1)
    have hle := norm_integral_le_abs_sub (F_up := F_up) (C := B * C3) hb1.le hα (Or.inl rfl) (by
      filter_upwards with t htm
      simpa [C3, mul_assoc] using (hF_bound t ⟨by linarith [ha1, htm.1], htm.2⟩
        (by linarith [htm.1]) htm.1.ne').trans
        (mul_le_mul_of_nonneg_left (norm_outerAmplitudeUpper_slit3_le hγ hβ0 htm) hB))
    have hpow_le : (b - 1) ^ (α + 1) ≤ (Real.cosh γ - 1) ^ α * (Real.cosh γ - 1) := by
      have hmul : (Real.cosh γ - 1) ^ (α + 1) = (Real.cosh γ - 1) ^ α * (Real.cosh γ - 1) := by
        rw [Real.rpow_add hc1, Real.rpow_one]
      exact hmul ▸ Real.rpow_le_rpow (by linarith : 0 ≤ b - 1)
        (by dsimp only [b]; linarith : b - 1 ≤ Real.cosh γ - 1) hα1.le
    exact hle.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow_le hα1.le)
      (by positivity)).trans_eq (by dsimp only [C3]; field_simp [hc1.ne', hα1.ne']))
  rw [outerUpperSlitIntegral_eq_add_subintervals hi1 hi2 hi3,
    outerUpperSlitIntegral1_def, outerUpperSlitIntegral2_def, outerUpperSlitIntegral3_def]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hbnd1 hbnd2) hbnd3).trans_eq (by ring))
/-- General keyhole integral norm bound (`\label{Eq:eringg}`) for `F = outerAmplitude / Q` with
`c_Q ≤ ‖Q‖` on the four contour pieces. -/
theorem norm_outerKeyholeIntegral_div_le (α β : ℝ) {γ c_Q : ℝ}
    {Q : ℂ → ℂ} (hγ : 0 < γ) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (hcQ : 0 < c_Q)
    (hQ_in : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, c_Q ≤ ‖Q (outerArcParam γ (outerInnerRadius γ) θ)‖)
    (hQ_out : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, c_Q ≤ ‖Q (outerArcParam γ (outerOuterRadius γ) θ)‖)
    (hQ_up : ∀ t : ℝ, t < Real.cosh γ → t ≠ -1 → t ≠ 1 →
      Tendsto Q (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) (𝓝 (outerUpperLimit Q t)) ∧
        c_Q ≤ ‖outerUpperLimit Q t‖)
    (hQ_lo : ∀ t : ℝ, t < Real.cosh γ → t ≠ -1 → t ≠ 1 →
      Tendsto Q (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) (𝓝 (outerLowerLimit Q t)) ∧
        c_Q ≤ ‖outerLowerLimit Q t‖)
    (hQ_up_cont : ∀ t : ℝ, t < Real.cosh γ → t ≠ -1 → t ≠ 1 → ContinuousAt (outerUpperLimit Q) t)
    (hQ_lo_cont : ∀ t : ℝ, t < Real.cosh γ → t ≠ -1 → t ≠ 1 → ContinuousAt (outerLowerLimit Q) t) :
    ‖outerKeyholeIntegral γ (fun z ↦ outerAmplitude α β γ z / Q z)‖ ≤ outerMg α β γ / c_Q := by
  have hα : -1 < α := hβ.trans_le hβα; have hB : 0 ≤ (1 / c_Q : ℝ) := by positivity
  let F : ℂ → ℂ := fun z ↦ outerAmplitude α β γ z / Q z
  have hup_eq (t : ℝ) (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
      outerUpperLimit F t = outerAmplitudeUpper α β γ t / outerUpperLimit Q t := by
    have hne_up : (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)).NeBot := by
      simpa using nhdsWithin_im_sgn_neBot t 1 (Or.inl rfl)
    rw [outerUpperLimit_def]
    exact ((tendsto_outerAmplitude_nhdsWithin_im_pos α β ht ht1 ht2).div (hQ_up t ht ht1 ht2).1
      (norm_ne_zero_iff.mp (by linarith [(hQ_up t ht ht1 ht2).2]))).limUnder_eq
  have hlo_eq (t : ℝ) (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
      outerLowerLimit F t = outerAmplitudeLower α β γ t / outerLowerLimit Q t := by
    have hne_lo : (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)).NeBot := by
      simpa using nhdsWithin_im_sgn_neBot t (-1) (Or.inr rfl)
    rw [outerLowerLimit_def]
    exact ((tendsto_outerAmplitude_nhdsWithin_im_neg α β ht ht1 ht2).div (hQ_lo t ht ht1 ht2).1
      (norm_ne_zero_iff.mp (by linarith [(hQ_lo t ht ht1 ht2).2]))).limUnder_eq
  have hb_lt : Real.cosh γ - outerInnerRadius γ < Real.cosh γ := by
    linarith [outerInnerRadius_pos hγ]
  have hup_bnd := upperSlit_norm_integral_le (α := α) (β := β) (γ := γ) (B := 1 / c_Q)
    (F_up := outerUpperLimit F) hγ hβ hβα hα0 hB
    (fun t ht ht1 ht2 ↦ continuousAt_slitReal_congr ht ht1 ht2
      ((continuousAt_outerAmplitudeUpper α β ht ht1 ht2).div (hQ_up_cont t ht ht1 ht2)
        (norm_ne_zero_iff.mp (by linarith [(hQ_up t ht ht1 ht2).2]))) hup_eq)
    fun t ht ht1 ht2 ↦ by
      have htc : t < Real.cosh γ := ht.2.trans_lt hb_lt
      rw [hup_eq t htc ht1 ht2, norm_div, one_div_mul_eq_div]
      exact div_le_div₀ (norm_nonneg _) le_rfl hcQ (hQ_up t htc ht1 ht2).2
  have hlo_bnd : ‖outerLowerSlitIntegral γ (outerLowerLimit F)‖ ≤
      (1 / c_Q) * (9 / (β + 1) + 2 / ((β + 1) * (Real.cosh γ - 1)) +
        4 * (Real.cosh γ + 2) ^ 4 * (Real.cosh γ - 1) ^ α / (α + 1)) := by
    rw [outerLowerSlitIntegral_def, norm_neg, ← outerUpperSlitIntegral_def]
    exact upperSlit_norm_integral_le (α := α) (β := β) (γ := γ) (B := 1 / c_Q)
      (F_up := outerLowerLimit F) hγ hβ hβα hα0 hB
      (fun t ht ht1 ht2 ↦ continuousAt_slitReal_congr ht ht1 ht2
        ((continuousAt_outerAmplitudeLower α β ht ht1 ht2).div (hQ_lo_cont t ht ht1 ht2)
          (norm_ne_zero_iff.mp (by linarith [(hQ_lo t ht ht1 ht2).2]))) hlo_eq)
      fun t ht ht1 ht2 ↦ by
        have htc : t < Real.cosh γ := ht.2.trans_lt hb_lt
        rw [hlo_eq t htc ht1 ht2, norm_div, one_div_mul_eq_div,
          norm_outerAmplitudeLower α β htc ht1 ht2, ← norm_outerAmplitudeUpper α β htc ht1 ht2]
        exact div_le_div₀ (norm_nonneg _) le_rfl hcQ (hQ_lo t htc ht1 ht2).2
  have harc_bnd (R M : ℝ) (hM : 0 ≤ M)
      (hQR : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, c_Q ≤ ‖Q (outerArcParam γ R θ)‖)
      (hbound : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
        ‖deriv (outerArcParam γ R) θ * outerAmplitude α β γ (outerArcParam γ R θ)‖ ≤ M) :
      ‖∫ θ in (-Real.pi)..Real.pi, deriv (outerArcParam γ R) θ * F (outerArcParam γ R θ)‖ ≤
        (M / c_Q) * (2 * Real.pi) := by
    let g : ℝ → ℂ := fun θ ↦ deriv (outerArcParam γ R) θ * F (outerArcParam γ R θ)
    have hcongr : (∫ θ in (-Real.pi)..Real.pi, g θ) =
        ∫ θ in (-Real.pi)..Real.pi, Set.indicator (Set.Ioo (-Real.pi) Real.pi) g θ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with θ hθ_ne hθ_mem
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ_mem
      have hioo : -Real.pi < θ ∧ θ < Real.pi := ⟨hθ_mem.1, lt_of_le_of_ne hθ_mem.2 hθ_ne⟩
      exact (Set.indicator_of_mem hioo g).symm
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
      (f := Set.indicator (Set.Ioo (-Real.pi) Real.pi) g) (C := M / c_Q) fun θ _ ↦ by
        by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
        · rw [Set.indicator_of_mem hθ]; dsimp only [g, F]; rw [← mul_div_assoc, norm_div]
          exact div_le_div₀ hM (hbound θ hθ) hcQ (hQR θ hθ)
        · rw [Set.indicator_of_notMem hθ, norm_zero]; positivity
    exact hcongr.symm ▸ hle.trans_eq (by rw [show |Real.pi - -Real.pi| = 2 * Real.pi by
      rw [abs_of_pos (by linarith [Real.pi_pos])]; ring])
  have hin_bnd :
      ‖outerInnerArcIntegral γ F‖ ≤ (1 / c_Q) * (4 * Real.pi * (Real.cosh γ - 1) ^ α) := by
    rw [outerInnerArcIntegral_def, norm_neg]
    have hc1_nn := Real.rpow_nonneg (by linarith [Real.one_lt_cosh.mpr hγ.ne'] :
      0 ≤ Real.cosh γ - 1) α
    have hb := harc_bnd (outerInnerRadius γ) (2 * (Real.cosh γ - 1) ^ α) (by positivity) hQ_in
      fun θ _ ↦ by
        rw [norm_mul, norm_deriv_outerArcParam (outerInnerRadius_pos hγ).le]
        have hamp := norm_outerAmplitude_innerArc_le (θ := θ) hγ hα hα0 hβα
        rw [norm_outerArcParam_sub_cosh (outerInnerRadius_pos hγ).le] at hamp
        exact (mul_le_mul_of_nonneg_left hamp (outerInnerRadius_pos hγ).le).trans_eq
          (by field_simp [(outerInnerRadius_pos hγ).ne'])
    linarith [show (2 * (Real.cosh γ - 1) ^ α / c_Q) * (2 * Real.pi) =
      (1 / c_Q) * (4 * Real.pi * (Real.cosh γ - 1) ^ α) by ring]
  have hout_bnd : ‖outerOuterArcIntegral γ F‖ ≤ (1 / c_Q) * (2 * Real.pi) := by
    rw [outerOuterArcIntegral_def]
    exact harc_bnd (outerOuterRadius γ) 1 zero_le_one hQ_out fun θ _ ↦ by
      rw [norm_mul, norm_deriv_outerArcParam (outerOuterRadius_pos γ).le]
      exact (mul_le_mul_of_nonneg_left (norm_outerAmplitude_outerArc_le (θ := θ) hγ hα0 hβα)
        (outerOuterRadius_pos γ).le).trans_eq
        (by rw [outerOuterRadius_def]; field_simp [(by linarith [Real.one_le_cosh γ] :
          Real.cosh γ + 1 ≠ 0)])
  rw [outerKeyholeIntegral_def]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
  exact (add_le_add (add_le_add (add_le_add hin_bnd hup_bnd) hlo_bnd) hout_bnd).trans_eq
    (by rw [outerMg_def]; ring)
private theorem norm_outerKeyholeIntegral_pow_mul_sub_le {α β γ : ℝ} (hγ : 0 < γ)
    (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (m k : ℕ)
    {u : ℝ} (hu : u ∈ Set.Icc (-outerDelta γ) (outerDelta γ)) :
    ‖outerKeyholeIntegral γ (fun z ↦ outerAmplitude α β γ z /
        ((outerW γ z) ^ m * (outerW γ z - (u : ℂ)) ^ k))‖ ≤
      10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1)) *
        (1 / ((2 * outerDelta γ) ^ m * outerDelta γ ^ k)) := by
  have hd_pos := outerDelta_pos hγ
  set Q : ℂ → ℂ := fun z ↦ (outerW γ z) ^ m * (outerW γ z - (u : ℂ)) ^ k
  have hmul {z : ℂ} := norm_pow_mul_sub_ge (u := u) (z := z) m k
    (by positivity : 0 ≤ 2 * outerDelta γ) hd_pos.le
  have hup_tnd (s : ℝ) (hs : s < Real.cosh γ) (hs1 : s ≠ -1) (hs2 : s ≠ 1) :
      Tendsto Q (𝓝[{z : ℂ | 0 < z.im}] (s : ℂ))
        (𝓝 ((outerWUpper γ s) ^ m * (outerWUpper γ s - (u : ℂ)) ^ k)) :=
    ((tendsto_outerW_nhdsWithin_im_pos hγ hs hs1 hs2).pow m).mul
      (((tendsto_outerW_nhdsWithin_im_pos hγ hs hs1 hs2).sub tendsto_const_nhds).pow k)
  have hlo_tnd (s : ℝ) (hs : s < Real.cosh γ) (hs1 : s ≠ -1) (hs2 : s ≠ 1) :
      Tendsto Q (𝓝[{z : ℂ | z.im < 0}] (s : ℂ))
        (𝓝 ((outerWLower γ s) ^ m * (outerWLower γ s - (u : ℂ)) ^ k)) :=
    ((tendsto_outerW_nhdsWithin_im_neg hγ hs hs1 hs2).pow m).mul
      (((tendsto_outerW_nhdsWithin_im_neg hγ hs hs1 hs2).sub tendsto_const_nhds).pow k)
  have hup_lim (s : ℝ) (hs : s < Real.cosh γ) (hs1 : s ≠ -1) (hs2 : s ≠ 1) :
      outerUpperLimit Q s = (outerWUpper γ s) ^ m * (outerWUpper γ s - (u : ℂ)) ^ k := by
    have hne_up : (𝓝[{z : ℂ | 0 < z.im}] (s : ℂ)).NeBot := by
      simpa using nhdsWithin_im_sgn_neBot s 1 (Or.inl rfl)
    rw [outerUpperLimit_def]; exact (hup_tnd s hs hs1 hs2).limUnder_eq
  have hlo_lim (s : ℝ) (hs : s < Real.cosh γ) (hs1 : s ≠ -1) (hs2 : s ≠ 1) :
      outerLowerLimit Q s = (outerWLower γ s) ^ m * (outerWLower γ s - (u : ℂ)) ^ k := by
    have hne_lo : (𝓝[{z : ℂ | z.im < 0}] (s : ℂ)).NeBot := by
      simpa using nhdsWithin_im_sgn_neBot s (-1) (Or.inr rfl)
    rw [outerLowerLimit_def]; exact (hlo_tnd s hs hs1 hs2).limUnder_eq
  exact (norm_outerKeyholeIntegral_div_le α β (γ := γ) (Q := Q) hγ hβ hβα hα0 (by positivity)
    (fun θ hθ ↦ hmul (norm_outerW_ge_two_mul_outerDelta_innerArc hγ hθ)
      (norm_outerW_sub_ge_outerDelta_innerArc hγ hθ hu))
    (fun θ hθ ↦ hmul (norm_outerW_ge_two_mul_outerDelta_outerArc hγ hθ)
      (norm_outerW_sub_ge_outerDelta_outerArc hγ hθ hu))
    (fun t ht ht1 ht2 ↦ ⟨hup_lim t ht ht1 ht2 ▸ hup_tnd t ht ht1 ht2, hup_lim t ht ht1 ht2 ▸
      hmul (norm_outerWUpper_ge_two_mul_outerDelta hγ ht ht1 ht2)
        (norm_outerWUpper_sub_ge_outerDelta hγ ht ht1 ht2 hu)⟩)
    (fun t ht ht1 ht2 ↦ ⟨hlo_lim t ht ht1 ht2 ▸ hlo_tnd t ht ht1 ht2, hlo_lim t ht ht1 ht2 ▸
      hmul (norm_outerWLower_ge_two_mul_outerDelta hγ ht ht1 ht2)
        (norm_outerWLower_sub_ge_outerDelta hγ ht ht1 ht2 hu)⟩)
    (fun t ht ht1 ht2 ↦ continuousAt_slitReal_congr ht ht1 ht2
      (((continuousAt_outerWUpper hγ ht ht1 ht2).pow m).mul
        (((continuousAt_outerWUpper hγ ht ht1 ht2).sub continuousAt_const).pow k)) hup_lim)
    (fun t ht ht1 ht2 ↦ continuousAt_slitReal_congr ht ht1 ht2
      (((continuousAt_outerWLower hγ ht ht1 ht2).pow m).mul
        (((continuousAt_outerWLower hγ ht ht1 ht2).sub continuousAt_const).pow k)) hlo_lim)).trans
    ((div_eq_mul_one_div _ _).le.trans
      (mul_le_mul_of_nonneg_right (outerMg_le hγ hβ hβα hα0) (by positivity)))
/-- Lemma 3(1) (`\label{Eq:Cp}`): explicit norm bound on the outer keyhole remainder kernel
`outerRemainderKernel α β γ p u`. -/
theorem norm_outerRemainderKernel_le {α β γ : ℝ} (hγ : 0 < γ)
    (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ)
    {u : ℝ} (hu : u ∈ Set.Icc (-outerDelta γ) (outerDelta γ)) :
    ‖outerRemainderKernel α β γ p u‖ ≤
      10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1)) *
        (1 / ((4 : ℝ) ^ p * outerDelta γ ^ (2 * p + 1))) := by
  have h := norm_outerKeyholeIntegral_pow_mul_sub_le (α := α) (β := β) hγ hβ hβα hα0 (2 * p) 1 hu
  simp only [pow_one, ← outerRemainderKernel_def] at h
  exact h.trans_eq (by
    rw [mul_pow, show (2 : ℝ) ^ (2 * p) = (4 : ℝ) ^ p by rw [pow_mul]; norm_num, mul_assoc,
      ← pow_succ])
/-- Lemma 3(2) (`\label{Eq:erAj}`): explicit upper bound on
`|asymptoticCoeffReal α β j (exp γ)|`. -/
theorem abs_asymptoticCoeffReal_exp_le {α β γ : ℝ} (hγ : 0 < γ)
    (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (j : ℕ) :
    |asymptoticCoeffReal α β j (Real.exp γ)| ≤
      Real.Gamma ((j : ℝ) + 1 / 2) * Real.sqrt (Real.exp (2 * γ) - 1) /
        (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α *
          (Real.exp γ + 1) ^ β) *
      (10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1))) *
      (1 / (2 * outerDelta γ) ^ (2 * j + 1)) := by
  have hα : -1 < α := hβ.trans_le hβα; have hβ0 : β ≤ 0 := hβα.trans hα0
  have hkey_le := norm_outerKeyholeIntegral_pow_mul_sub_le (α := α) (β := β) hγ hβ hβα hα0
    (2 * j + 1) 0 (u := 0) ⟨by linarith [outerDelta_pos hγ], (outerDelta_pos hγ).le⟩
  simp only [pow_zero, mul_one] at hkey_le
  set prefR : ℝ := Real.Gamma ((j : ℝ) + 1 / 2) * Real.sqrt (Real.exp (2 * γ) - 1) /
    (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α * (Real.exp γ + 1) ^ β)
  have hpref_nn : 0 ≤ prefR := by
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1 / 2)
    have := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ); positivity
  have hn := congrArg norm (asymptoticCoeffReal_exp_eq_keyhole α β hγ hα hα0 hβ hβ0 j)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hpref_nn] at hn
  rw [← hn]; exact (mul_le_mul_of_nonneg_left hkey_le hpref_nn).trans_eq (by ring)

end Papers.arxiv_2508_04520
end
