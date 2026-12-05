module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Horning, Lloyd N. Trefethen,
   "Quadrature formulas from rational approximations", arXiv:2507.14971,
   https://arxiv.org/abs/2507.14971, DOI: https://doi.org/10.1093/imanum/draf138. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.CauchyTransform
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Interval Quadrature Applications (`arXiv:2507.14971`, Sections 3–6)

This module formalizes the four real-interval quadrature applications on `[-1, 1]` in Sections 3–6
(lines 229–687) of Horning and Trefethen, *Quadrature formulas from rational approximations*
(`arXiv:2507.14971`):

1. **Section 3 (Gauss–Legendre quadrature, lines 229–394)**: exact evaluation
   `\mathcal{C}(s) = \log((s + 1)/(s - 1))` on `\mathbb{C} \setminus [-1, 1]`, the test integrand
   `f(z) = 1/(1 + 20 z^2)`, Bernstein ellipse parameter `\rho = 1/\sqrt{20} + \sqrt{21/20}`, and
   the `\varepsilon`-neighborhood stadium domain.
2. **Section 4 (Nearby singularities, lines 395–474)**: the rational test integrand
   `f(z) = 1/(1 + 100 z^2)` with poles at `\pm 0.1 i` and the asymmetric logarithmic variant
   `f(z) = \log((z - 0.01i)i) + \log((z - (0.5 - 0.01i))/i)`.
3. **Section 5 (Singular integrals, lines 475–597)**: integrability of the asymmetric Jacobi
   weight `w(z) = (1 + z)^{3/2}(1 - z)^{-1/2}` and the disjoint-interval weight `\eqref{oscwt2}`
   supported on `[-1, -0.5] \cup [0.5, 1]`, whose Cauchy transform extends analytically across the
   gap `(-0.5, 0.5)`.
4. **Section 6 (Oscillatory integrals, lines 598–687)**: the oscillatory weight
   `w(z) = \exp(i \omega g(z))` in `\eqref{eqn:osc}`, the linear Fourier phase `g(z) = z` with
   `\omega = 25\pi` (no stationary points), and the quartic phase `g(z) = z^4` (stationary point of
   order `3` at `z = 0`).

## Main declarations

* `Papers.arxiv_2507_14971.gaussLegendreCauchy_eq_log`,
  `Papers.arxiv_2507_14971.bernsteinRho20_gt_one`,
  `Papers.arxiv_2507_14971.bernsteinRho20_semiminor_eq`,
  `Papers.arxiv_2507_14971.differentiableOn_gaussLegendreTestIntegrand`,
  `Papers.arxiv_2507_14971.unitRealSegment_subset_gaussLegendreDomain`,
  `Papers.arxiv_2507_14971.gaussLegendre_quadrature_error_bound`: Section 3 exact Cauchy
  transform, Bernstein ellipse geometry, test integrand holomorphicity, and quadrature bound.
* `Papers.arxiv_2507_14971.differentiableOn_nearbySingIntegrand`,
  `Papers.arxiv_2507_14971.differentiableOn_nearbyLogIntegrand`: Section 4 strip analyticity for
  nearby rational and logarithmic singularities.
* `Papers.arxiv_2507_14971.intervalIntegrable_jacobiWeight`,
  `Papers.arxiv_2507_14971.differentiableOn_cauchyTransform_jacobi`,
  `Papers.arxiv_2507_14971.gappedSemicircleWeight`,
  `Papers.arxiv_2507_14971.intervalIntegrable_gappedSemicircleWeight`,
  `Papers.arxiv_2507_14971.intervalWeightedIntegral_gappedSemicircleWeight_eq`,
  `Papers.arxiv_2507_14971.differentiableOn_cauchyTransform_gappedSemicircle`: Section 5 singular
  and gapped-support weights.
* `Papers.arxiv_2507_14971.oscillatoryWeight`,
  `Papers.arxiv_2507_14971.norm_oscillatoryWeight_eq_one`,
  `Papers.arxiv_2507_14971.intervalIntegrable_oscillatoryWeight`,
  `Papers.arxiv_2507_14971.oscillatory_quadrature_error_bound`,
  `Papers.arxiv_2507_14971.fourierLinearOscillatory_quadrature_error_bound`,
  `Papers.arxiv_2507_14971.quarticStationaryPhase_order_three`: Section 6 oscillatory quadrature
  bounds and stationary-phase order verification.

## Source correspondence

* `p.tex`, Sections 3–6 (lines 229–687).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti TauCeti.Contour Quadrature
open scoped BigOperators Interval Real

namespace Papers.arxiv_2507_14971

/-! ### 1. Section 3: Gauss–Legendre quadrature and Bernstein ellipse geometry -/

/-- The unit real interval `[-1, 1]` embedded in `ℂ`. -/
def unitRealSegment : Set ℂ := ((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1

private lemma not_mem_unitRealSegment_iff {s : ℂ} :
    s ∉ unitRealSegment ↔ s.im ≠ 0 ∨ s.re < -1 ∨ 1 < s.re := by
  simp only [unitRealSegment, Set.mem_image, Set.mem_Icc, not_exists, not_and]
  constructor
  · intro hs
    by_cases him : s.im = 0
    · right
      by_contra hbounds
      push Not at hbounds
      exact hs s.re hbounds (Complex.ext rfl him.symm)
    · exact Or.inl him
  · rintro (him | hlt | hgt) t ht rfl
    · exact him rfl
    · simp at hlt; linarith [ht.1]
    · simp at hgt; linarith [ht.2]

private lemma add_one_div_sub_one_mem_slitPlane {s : ℂ} (hs : s ∉ unitRealSegment) :
    (s + 1) / (s - 1) ∈ Complex.slitPlane := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hs ⟨1, ⟨by norm_num, by norm_num⟩, h.symm⟩
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hre, him⟩
  set q : ℂ := (s + 1) / (s - 1)
  have hq_real : (q.re : ℂ) = q := Complex.ext rfl him.symm
  have hsq : s + 1 = q * (s - 1) := (div_eq_iff hs1).mp rfl
  have h1q_pos : 0 < 1 - q.re := by linarith
  have h1q_ne : (1 - (q.re : ℂ)) ≠ 0 := by
    exact_mod_cast h1q_pos.ne'
  have hs_eq : s = (((-1 - q.re) / (1 - q.re) : ℝ) : ℂ) := by
    apply mul_left_cancel₀ h1q_ne
    have hcalc : (1 - (q.re : ℂ)) * s = -1 - (q.re : ℂ) := by
      rw [hq_real]
      linear_combination hsq
    calc (1 - (q.re : ℂ)) * s = -1 - (q.re : ℂ) := hcalc
      _ = (1 - (q.re : ℂ)) * (((-1 - q.re) / (1 - q.re) : ℝ) : ℂ) := by
          push_cast
          field_simp [h1q_ne]
  refine hs ⟨(-1 - q.re) / (1 - q.re), ⟨?_, ?_⟩, hs_eq.symm⟩
  · rw [le_div_iff₀ h1q_pos]; linarith
  · rw [div_le_iff₀ h1q_pos]; linarith

private lemma ray_not_mem_unitRealSegment {s : ℂ} (hs : s ∉ unitRealSegment) {r : ℝ}
    (hr : 1 ≤ r) : (r : ℂ) * s ∉ unitRealSegment := by
  rw [not_mem_unitRealSegment_iff] at hs ⊢
  rcases hs with him | hlt | hgt
  · left
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    exact mul_ne_zero (by linarith) him
  · right; left
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith
  · right; right
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith

private lemma hasDerivAt_gaussLegendreCauchy {s : ℂ} (hs : s ∉ unitRealSegment) :
    HasDerivAt (cauchyTransformInterval (-1) 1 (fun _ ↦ 1)) (-2 / (s ^ 2 - 1)) s := by
  have heq : cauchyTransformInterval (-1) 1 (fun _ ↦ 1) =
      cauchyTransformArc (fun t : ℝ ↦ (t : ℂ)) (-1) 1 (fun _ ↦ 1) := by
    funext z
    exact cauchyTransformInterval_eq_cauchyTransformArc (-1) 1 (w_ext := fun _ ↦ 1)
      (fun _ ↦ rfl) z
  have hderiv1 : deriv (fun x : ℝ ↦ (x : ℂ)) = fun _ ↦ 1 := by
    funext t; simpa using ((hasDerivAt_id' t).ofReal_comp).deriv
  have hw : IntervalIntegrable (fun t : ℝ ↦ (1 : ℂ) * deriv (fun x : ℝ ↦ (x : ℂ)) t)
      MeasureTheory.volume (-1) 1 := by
    rw [hderiv1]; exact intervalIntegrable_const
  have hs' : s ∉ (fun t : ℝ ↦ (t : ℂ)) '' Set.uIcc (-1) 1 := by
    rwa [Set.uIcc_of_le (by norm_num)]
  have hd := hasDerivAt_cauchyTransformArc (w := fun _ ↦ 1)
    Complex.continuous_ofReal.continuousOn hw hs'
  rw [heq]
  refine hd.congr_deriv ?_
  have hanti : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (s - (x : ℂ))⁻¹)
        ((1 : ℂ) * deriv (fun x : ℝ ↦ (x : ℂ)) t / (s - (t : ℂ)) ^ 2) t := by
    intro t ht
    have hne : s - (t : ℂ) ≠ 0 := fun h0 ↦
      hs ⟨t, Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ ht, (sub_eq_zero.mp h0).symm⟩
    have hsub : HasDerivAt (fun x : ℝ ↦ s - (x : ℂ)) (-1) t := by
      simpa using ((hasDerivAt_id' t).ofReal_comp).const_sub s
    refine (hsub.inv hne).congr_deriv ?_
    rw [hderiv1]
    dsimp
    ring
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hanti (by
    rw [hderiv1]
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    exact continuousOn_const.div
      ((continuousOn_const.sub Complex.continuous_ofReal.continuousOn).pow 2)
      fun t ht h0 ↦ hs ⟨t, ht, (sub_eq_zero.mp (sq_eq_zero_iff.mp h0)).symm⟩)
  rw [hint_eq]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hs ⟨1, ⟨by norm_num, by norm_num⟩, h.symm⟩
  have hsm1 : s + 1 ≠ 0 := fun h ↦ hs ⟨-1, ⟨by norm_num, by norm_num⟩, by
    calc ((-1 : ℝ) : ℂ) = s - (s + 1) := by push_cast; ring
      _ = s := by rw [h, sub_zero]⟩
  have hs2 : s ^ 2 - 1 ≠ 0 := by
    have hfac : s ^ 2 - 1 = (s + 1) * (s - 1) := by ring
    rw [hfac]
    exact mul_ne_zero hsm1 hs1
  push_cast
  have hsp : s - (-1 : ℂ) = s + 1 := by ring
  rw [hsp]
  field_simp [hs1, hsm1, hs2]; ring

private lemma hasDerivAt_log_cayley {s : ℂ} (hs : s ∉ unitRealSegment) :
    HasDerivAt (fun z : ℂ ↦ Complex.log ((z + 1) / (z - 1))) (-2 / (s ^ 2 - 1)) s := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hs ⟨1, ⟨by norm_num, by norm_num⟩, h.symm⟩
  have hsm1 : s + 1 ≠ 0 := fun h ↦ hs ⟨-1, ⟨by norm_num, by norm_num⟩, by
    calc ((-1 : ℝ) : ℂ) = s - (s + 1) := by push_cast; ring
      _ = s := by rw [h, sub_zero]⟩
  have hs2 : s ^ 2 - 1 ≠ 0 := by
    have hfac : s ^ 2 - 1 = (s + 1) * (s - 1) := by ring
    rw [hfac]
    exact mul_ne_zero hsm1 hs1
  have hnum : HasDerivAt (fun z : ℂ ↦ z + 1) 1 s := (hasDerivAt_id' s).add_const 1
  have hden : HasDerivAt (fun z : ℂ ↦ z - 1) 1 s := (hasDerivAt_id' s).sub_const 1
  have hquot : HasDerivAt (fun z : ℂ ↦ (z + 1) / (z - 1))
      ((1 * (s - 1) - (s + 1) * 1) / (s - 1) ^ 2) s := hnum.div hden hs1
  refine (HasDerivAt.clog hquot (add_one_div_sub_one_mem_slitPlane hs)).congr_deriv ?_
  field_simp [hs1, hsm1, hs2]; ring

/-- **Exact Cauchy transform of the unit weight on `[-1, 1]`** (Section 3, line 241):
`\mathcal{C}(s) = \int_{-1}^1 \frac{dt}{s - t} = \log\bigl(\frac{s + 1}{s - 1}\bigr)` for every
`s ∈ ℂ \ [-1, 1]`. -/
theorem gaussLegendreCauchy_eq_log {s : ℂ} (hs : s ∉ unitRealSegment) :
    cauchyTransformInterval (-1) 1 (fun _ ↦ 1) s = Complex.log ((s + 1) / (s - 1)) := by
  let diff : ℂ → ℂ := fun z ↦
    cauchyTransformInterval (-1) 1 (fun _ ↦ 1) z - Complex.log ((z + 1) / (z - 1))
  have hdiff_ray : ∀ R : ℝ, 1 ≤ R → diff ((R : ℂ) * s) = diff s := by
    intro R hR
    have hderiv_zero : ∀ r ∈ Set.uIcc (1 : ℝ) R,
        HasDerivAt (fun t : ℝ ↦ diff ((t : ℂ) * s)) 0 r := by
      intro r hr
      have hr1 : 1 ≤ r := (Set.uIcc_of_le hR ▸ hr).1
      have hrs : (r : ℂ) * s ∉ unitRealSegment := ray_not_mem_unitRealSegment hs hr1
      have hray : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * s) s r := by
        simpa using ((hasDerivAt_id' r).ofReal_comp).mul_const s
      have hd1 := (hasDerivAt_gaussLegendreCauchy hrs).comp r hray
      have hd2 := (hasDerivAt_log_cayley hrs).comp r hray
      exact (hd1.fun_sub hd2).congr_deriv (sub_self _)
    have hmv := (convex_Icc (1 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ ↦ diff ((t : ℂ) * s)) (f' := fun _ ↦ (0 : ℂ)) (C := 0)
      (fun r hr ↦ (hderiv_zero r (Set.uIcc_of_le hR ▸ hr)).hasDerivWithinAt)
      (fun _ _ ↦ by simp)
      (Set.right_mem_Icc.mpr hR) (Set.left_mem_Icc.mpr hR)
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, Complex.ofReal_one, one_mul] at hmv
    exact hmv.symm
  have hs_ne : s ≠ 0 := fun h0 ↦ hs ⟨0, ⟨by norm_num, by norm_num⟩, by simp [h0]⟩
  have htend_norm : Filter.Tendsto (fun R : ℝ ↦ ‖(R : ℂ) * s‖) Filter.atTop Filter.atTop := by
    simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : Filter.Tendsto (fun R : ℝ ↦ |R|) Filter.atTop Filter.atTop :=
      tendsto_abs_atTop_atTop.comp tendsto_id
    exact h1.atTop_mul_const (norm_pos_iff.mpr hs_ne)
  have htend_ray : Filter.Tendsto (fun R : ℝ ↦ (R : ℂ) * s) Filter.atTop
      (Bornology.cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.mp htend_norm
  have htend_cauchy : Filter.Tendsto
      (fun R : ℝ ↦ cauchyTransformInterval (-1) 1 (fun _ ↦ 1) ((R : ℂ) * s))
      Filter.atTop (nhds 0) := by
    have heq : cauchyTransformInterval (-1) 1 (fun _ ↦ 1) =
        cauchyTransformArc (fun t : ℝ ↦ (t : ℂ)) (-1) 1 (fun _ ↦ 1) := by
      funext z
      exact cauchyTransformInterval_eq_cauchyTransformArc (-1) 1 (w_ext := fun _ ↦ 1)
        (fun _ ↦ rfl) z
    have hderiv1 : deriv (fun x : ℝ ↦ (x : ℂ)) = fun _ ↦ 1 := by
      funext t; simpa using ((hasDerivAt_id' t).ofReal_comp).deriv
    have hw : IntervalIntegrable (fun t : ℝ ↦ (1 : ℂ) * deriv (fun x : ℝ ↦ (x : ℂ)) t)
        MeasureTheory.volume (-1) 1 := by
      rw [hderiv1]; exact intervalIntegrable_const
    rw [heq]
    exact (tendsto_cauchyTransformArc_cobounded Complex.continuous_ofReal.continuousOn hw).comp
      htend_ray
  have htend_quot : Filter.Tendsto
      (fun R : ℝ ↦ (((R : ℂ) * s + 1) / ((R : ℂ) * s - 1))) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun R : ℝ ↦ ((R : ℂ) * s)⁻¹) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [norm_inv]
      exact tendsto_inv_atTop_zero.comp htend_norm
    have hrew : ∀ᶠ R : ℝ in Filter.atTop,
        (((R : ℂ) * s + 1) / ((R : ℂ) * s - 1)) =
          (1 + ((R : ℂ) * s)⁻¹) / (1 - ((R : ℂ) * s)⁻¹) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      have hne : (R : ℂ) * s ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)) hs_ne
      calc (((R : ℂ) * s + 1) / ((R : ℂ) * s - 1))
          = (((R : ℂ) * s) * (1 + ((R : ℂ) * s)⁻¹)) /
              (((R : ℂ) * s) * (1 - ((R : ℂ) * s)⁻¹)) := by
            rw [mul_add, mul_sub, mul_one, mul_inv_cancel₀ hne]
        _ = (1 + ((R : ℂ) * s)⁻¹) / (1 - ((R : ℂ) * s)⁻¹) := mul_div_mul_left _ _ hne
    refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hrew) ?_
    have hdiv : Filter.Tendsto
        (fun R : ℝ ↦ (1 + ((R : ℂ) * s)⁻¹) / (1 - ((R : ℂ) * s)⁻¹))
        Filter.atTop (nhds ((1 + 0) / (1 - 0))) :=
      (tendsto_const_nhds.add hinv).div (tendsto_const_nhds.sub hinv)
        (by norm_num : (1 : ℂ) - 0 ≠ 0)
    simpa using hdiv
  have htend_log : Filter.Tendsto
      (fun R : ℝ ↦ Complex.log (((R : ℂ) * s + 1) / ((R : ℂ) * s - 1)))
      Filter.atTop (nhds 0) := by
    have hcont : ContinuousAt Complex.log 1 :=
      (HasDerivAt.clog (hasDerivAt_id (1 : ℂ)) Complex.one_mem_slitPlane).continuousAt
    simpa [Function.comp_def, Complex.log_one] using hcont.tendsto.comp htend_quot
  have htend_diff : Filter.Tendsto (fun R : ℝ ↦ diff ((R : ℂ) * s)) Filter.atTop (nhds 0) := by
    simpa [diff] using htend_cauchy.sub htend_log
  have htend_const : Filter.Tendsto (fun R : ℝ ↦ diff ((R : ℂ) * s)) Filter.atTop
      (nhds (diff s)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      exact (hdiff_ray R hR).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique htend_const htend_diff)

/-- Section 3 test integrand `f(z) = 1 / (1 + 20 z^2)` (line 251). -/
def gaussLegendreTestIntegrand (z : ℂ) : ℂ := 1 / (1 + 20 * z ^ 2)

/-- Section 3 Bernstein ellipse parameter `\rho = 1/\sqrt{20} + \sqrt{21/20}` passing through the
singularities `\pm i/\sqrt{20}` of `gaussLegendreTestIntegrand` (line 258). -/
def bernsteinRho20 : ℝ := 1 / Real.sqrt 20 + Real.sqrt (21 / 20)

/-- The Bernstein ellipse parameter `\rho = 1/\sqrt{20} + \sqrt{21/20}` exceeds `1`. -/
theorem bernsteinRho20_gt_one : 1 < bernsteinRho20 := by
  have h1 : 1 < Real.sqrt (21 / 20) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have h2 : 0 < 1 / Real.sqrt 20 := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  dsimp [bernsteinRho20]; linarith

/-- The Bernstein ellipse with parameter `\rho = 1/\sqrt{20} + \sqrt{21/20}` has semiminor axis
`(\rho - \rho^{-1}) / 2 = 1 / \sqrt{20}` passing through `\pm i / \sqrt{20}`. -/
theorem bernsteinRho20_semiminor_eq :
    (bernsteinRho20 - bernsteinRho20⁻¹) / 2 = 1 / Real.sqrt 20 := by
  have hs20 : Real.sqrt 20 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs21 : Real.sqrt (21 / 20) ^ 2 = 21 / 20 := Real.sq_sqrt (by norm_num)
  have hs20_sq : Real.sqrt 20 ^ 2 = 20 := Real.sq_sqrt (by norm_num)
  have hne : bernsteinRho20 ≠ 0 := (zero_lt_one.trans bernsteinRho20_gt_one).ne'
  have hprod : (Real.sqrt (21 / 20) + 1 / Real.sqrt 20) *
      (Real.sqrt (21 / 20) - 1 / Real.sqrt 20) = 1 := by
    have hdiff : Real.sqrt (21 / 20) ^ 2 - (1 / Real.sqrt 20) ^ 2 = 1 := by
      rw [hs21, one_div, inv_pow, hs20_sq]; norm_num
    linear_combination hdiff
  have hinv : bernsteinRho20⁻¹ = Real.sqrt (21 / 20) - 1 / Real.sqrt 20 := by
    apply inv_eq_of_mul_eq_one_right
    dsimp [bernsteinRho20]
    linear_combination hprod
  rw [hinv]; dsimp [bernsteinRho20]; ring

/-- `gaussLegendreTestIntegrand` is holomorphic on the open stadium strip
`{z : ℂ | |z.im| < 1 / Real.sqrt 20}` containing `[-1, 1]` (lines 251, 362–377). -/
theorem differentiableOn_gaussLegendreTestIntegrand :
    DifferentiableOn ℂ gaussLegendreTestIntegrand {z : ℂ | |z.im| < 1 / Real.sqrt 20} := by
  intro z hz
  have hne : 1 + 20 * z ^ 2 ≠ 0 := by
    intro h0
    have hsq : z ^ 2 = -(1 / 20 : ℂ) := by linear_combination h0 / 20
    have hre_sq := congrArg Complex.re hsq
    have him_sq := congrArg Complex.im hsq
    simp only [sq, mul_re, mul_im, neg_re, div_ofNat_re, one_re, neg_im, div_ofNat_im,
      one_im] at hre_sq him_sq
    have hzr : z.re = 0 := by
      rcases mul_eq_zero.mp (by linarith : z.re * z.im = 0) with h | h
      · exact h
      · rw [h] at hre_sq; nlinarith
    rw [hzr] at hre_sq
    have him2 : z.im ^ 2 = 1 / 20 := by linarith
    have habs : |z.im| < 1 / Real.sqrt 20 := hz
    have hsq_lt : |z.im| ^ 2 < (1 / Real.sqrt 20) ^ 2 :=
      pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
    rw [sq_abs, one_div, inv_pow, Real.sq_sqrt (by norm_num)] at hsq_lt
    linarith
  have hden : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + 20 * w ^ 2) z :=
    (((hasDerivAt_pow 2 z).const_mul (20 : ℂ)).const_add (1 : ℂ)).differentiableAt
  exact ((differentiableAt_const (1 : ℂ)).div hden hne).differentiableWithinAt

/-- The unit interval `[-1, 1]` lies inside the Section 3 stadium domain
`{z : ℂ | |z.im| < 1 / Real.sqrt 20}`. -/
theorem unitRealSegment_subset_gaussLegendreDomain :
    unitRealSegment ⊆ {z : ℂ | |z.im| < 1 / Real.sqrt 20} := by
  rintro _ ⟨t, _, rfl⟩
  change |(t : ℂ).im| < 1 / Real.sqrt 20
  simp only [Complex.ofReal_im, abs_zero]
  exact div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))

/-- Rational quadrature error bound for Gauss–Legendre integration `\int_{-1}^1 f(t)\,dt`
(Section 3, eq. `\eqref{gauss-leg}`). -/
theorem gaussLegendre_quadrature_error_bound {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {Γ : Cycle} (hΓU : Γ.IsIn U)
    (hnull : Γ.IsNullHomologous U)
    (hIcc_sub : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (t : ℂ) ∈ U \ Cycle.trace Γ)
    (hIcc_wind : ∀ t ∈ Set.Icc (-1 : ℝ) 1, Cycle.windingNumber (t : ℂ) Γ = 1)
    {n : ℕ} {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hpoles : ∀ k : Fin n, poles k ∉ Cycle.trace Γ)
    (hwind : ∀ k : Fin n, Cycle.windingNumber (poles k) Γ = 1) {ε M : ℝ}
    (hε : ∀ s ∈ Cycle.trace Γ,
      ‖cauchyTransformInterval (-1) 1 (fun _ ↦ 1) s - simplePoleRat C₀ poles res s‖ ≤ ε)
    (hM : ∀ s ∈ Cycle.trace Γ, ‖f s‖ ≤ M) :
    ‖intervalWeightedIntegral (-1) 1 (fun _ ↦ 1) (fun t : ℝ ↦ f (t : ℂ)) -
        quadratureSum f poles res‖ ≤
      (ε / (2 * Real.pi)) * cycleLength Γ * M :=
  norm_intervalWeightedIntegral_sub_quadratureSum_le (by norm_num) intervalIntegrable_const
    hU hf hΓU hnull hIcc_sub hIcc_wind hpoles hwind hε hM

/-! ### 2. Section 4: Quadrature with nearby singularities -/

/-- Section 4 test integrand `f(z) = 1 / (1 + 100 z^2)` with singularities at `\pm 0.1 i`
(line 422). -/
def nearbySingIntegrand (z : ℂ) : ℂ := 1 / (1 + 100 * z ^ 2)

/-- `nearbySingIntegrand` is holomorphic on `{z : ℂ | |z.im| < 1 / 10}`, containing `[-1, 1]`. -/
theorem differentiableOn_nearbySingIntegrand :
    DifferentiableOn ℂ nearbySingIntegrand {z : ℂ | |z.im| < 1 / 10} := by
  intro z hz
  have hne : 1 + 100 * z ^ 2 ≠ 0 := by
    intro h0
    have hsq : z ^ 2 = -(1 / 100 : ℂ) := by linear_combination h0 / 100
    have hre_sq := congrArg Complex.re hsq
    have him_sq := congrArg Complex.im hsq
    simp only [sq, mul_re, mul_im, neg_re, div_ofNat_re, one_re, neg_im, div_ofNat_im,
      one_im] at hre_sq him_sq
    have hzr : z.re = 0 := by
      rcases mul_eq_zero.mp (by linarith : z.re * z.im = 0) with h | h
      · exact h
      · rw [h] at hre_sq; nlinarith
    rw [hzr] at hre_sq
    have habs : |z.im| < 1 / 10 := hz
    have hsq_lt : |z.im| ^ 2 < (1 / 10 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
    rw [sq_abs] at hsq_lt
    linarith
  have hden : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + 100 * w ^ 2) z :=
    (((hasDerivAt_pow 2 z).const_mul (100 : ℂ)).const_add (1 : ℂ)).differentiableAt
  exact ((differentiableAt_const (1 : ℂ)).div hden hne).differentiableWithinAt

/-- Section 4 variant integrand `f(z) = \log((z - 0.01i)i) + \log((z - (0.5 - 0.01i))/i)` with
asymmetric branch points at `0.01i` and `0.5 - 0.01i` (lines 448–449, 462–463). -/
def nearbyLogIntegrand (z : ℂ) : ℂ :=
  Complex.log ((z - (1 / 100 : ℂ) * Complex.I) * Complex.I) +
    Complex.log ((z - ((1 / 2 : ℂ) - (1 / 100 : ℂ) * Complex.I)) / Complex.I)

/-- `nearbyLogIntegrand` is holomorphic on the open strip `{z : ℂ | |z.im| < 1 / 100}` containing
`[-1, 1]`. -/
theorem differentiableOn_nearbyLogIntegrand :
    DifferentiableOn ℂ nearbyLogIntegrand {z : ℂ | |z.im| < 1 / 100} := by
  intro z hz
  have hb := abs_lt.mp (show |z.im| < 1 / 100 from hz)
  have hslit1 : (z - (1 / 100 : ℂ) * Complex.I) * Complex.I ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    have hre1 : ((z - (1 / 100 : ℂ) * Complex.I) * Complex.I).re = 1 / 100 - z.im := by
      simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]
    linarith [hb.2, hre1]
  have hslit2 : (z - ((1 / 2 : ℂ) - (1 / 100 : ℂ) * Complex.I)) / Complex.I ∈
      Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    have hre2 : ((z - ((1 / 2 : ℂ) - (1 / 100 : ℂ) * Complex.I)) / Complex.I).re =
        z.im + 1 / 100 := by
      simp [Complex.div_I, Complex.mul_re, Complex.sub_re, Complex.sub_im]
    linarith [hb.1, hre2]
  have hd1 : DifferentiableAt ℂ
      (fun w : ℂ ↦ Complex.log ((w - (1 / 100 : ℂ) * Complex.I) * Complex.I)) z :=
    (HasDerivAt.clog
      (((hasDerivAt_id z).sub_const ((1 / 100 : ℂ) * Complex.I)).mul_const Complex.I)
      hslit1).differentiableAt
  have hd2 : DifferentiableAt ℂ
      (fun w : ℂ ↦ Complex.log ((w - ((1 / 2 : ℂ) - (1 / 100 : ℂ) * Complex.I)) / Complex.I)) z :=
    (HasDerivAt.clog
      (((hasDerivAt_id z).sub_const ((1 / 2 : ℂ) - (1 / 100 : ℂ) * Complex.I)).div_const
        Complex.I)
      hslit2).differentiableAt
  exact (hd1.add hd2).differentiableWithinAt

/-! ### 3. Section 5: Singular and gapped-support weights -/

/-- Asymmetric Jacobi weight `w(z) = (1 + z)^{3/2}(1 - z)^{-1/2}` on `[-1, 1]` (line 504). -/
def jacobiWeight (t : ℝ) : ℂ :=
  ((Real.rpow (1 + t) (3 / 2 : ℝ) * Real.rpow (1 - t) (-1 / 2 : ℝ) : ℝ) : ℂ)

/-- The asymmetric Jacobi weight `w(t) = (1 + t)^{3/2}(1 - t)^{-1/2}` is interval-integrable on
`[-1, 1]` despite blowing up at `t = 1`. -/
theorem intervalIntegrable_jacobiWeight :
    IntervalIntegrable jacobiWeight MeasureTheory.volume (-1) 1 := by
  have hrpow_base : IntervalIntegrable (fun u : ℝ ↦ Real.rpow u (-1 / 2 : ℝ))
      MeasureTheory.volume 0 2 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hrpow_shift : IntervalIntegrable (fun t : ℝ ↦ Real.rpow (1 - t) (-1 / 2 : ℝ))
      MeasureTheory.volume (-1) 1 := by
    have hsub := (hrpow_base.comp_sub_left 1).symm
    have h12 : (1 : ℝ) - 2 = -1 := by norm_num
    rw [h12] at hsub
    simpa [neg_div] using hsub
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.rpow (1 + t) (3 / 2 : ℝ)) (Set.uIcc (-1) 1) :=
    (continuous_const.add continuous_id).continuousOn.rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hreal : IntervalIntegrable
      (fun t : ℝ ↦ Real.rpow (1 + t) (3 / 2 : ℝ) * Real.rpow (1 - t) (-1 / 2 : ℝ))
      MeasureTheory.volume (-1) 1 :=
    hrpow_shift.continuousOn_mul hcont
  exact ⟨hreal.1.ofReal, hreal.2.ofReal⟩

/-- The Cauchy transform of the singular Jacobi weight `w(t) = (1 + t)^{3/2}(1 - t)^{-1/2}` on
`[-1, 1]` is holomorphic on `ℂ \ [-1, 1]`. -/
theorem differentiableOn_cauchyTransform_jacobi :
    DifferentiableOn ℂ (cauchyTransformInterval (-1) 1 jacobiWeight) unitRealSegmentᶜ := by
  have heq : unitRealSegmentᶜ = (((↑) : ℝ → ℂ) '' Set.uIcc (-1 : ℝ) 1)ᶜ := by
    rw [unitRealSegment, Set.uIcc_of_le (by norm_num)]
  rw [heq]
  exact differentiableOn_cauchyTransformInterval intervalIntegrable_jacobiWeight

/-- Non-classical weight `\eqref{oscwt2}` supported on `[-1, -0.5] \cup [0.5, 1]`
(lines 566–570). -/
def gappedSemicircleWeight (t : ℝ) : ℂ :=
  if (1 / 2 : ℝ) ≤ |t| ∧ |t| ≤ 1 then (Real.sqrt (1 - t ^ 2) : ℂ) else 0

/-- `gappedSemicircleWeight` is interval-integrable on `[-1, 1]`. -/
theorem intervalIntegrable_gappedSemicircleWeight :
    IntervalIntegrable gappedSemicircleWeight MeasureTheory.volume (-1) 1 := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (Real.sqrt (1 - t ^ 2) : ℂ)) (Set.Icc (-1) 1) :=
    Complex.continuous_ofReal.continuousOn.comp
      ((continuous_const.sub (continuous_pow 2)).sqrt.continuousOn) (Set.mapsTo_univ _ _)
  have hint_base : IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt (1 - t ^ 2) : ℂ))
      MeasureTheory.volume (-1) 1 :=
    hcont.intervalIntegrable_of_Icc (by norm_num)
  have hmeas : MeasurableSet {t : ℝ | (1 / 2 : ℝ) ≤ |t| ∧ |t| ≤ 1} :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have heq : gappedSemicircleWeight =
      {t : ℝ | (1 / 2 : ℝ) ≤ |t| ∧ |t| ≤ 1}.indicator
        (fun t : ℝ ↦ (Real.sqrt (1 - t ^ 2) : ℂ)) := by
    funext t; simp [gappedSemicircleWeight, Set.indicator]
  rw [heq]
  exact ⟨hint_base.1.indicator hmeas, hint_base.2.indicator hmeas⟩

/-- Decomposition of the weighted integral `\int_{-1}^1 f(t) w(t)\,dt` for `\eqref{oscwt2}` into
the sum of integrals over `[-1, -0.5]` and `[0.5, 1]` with zero contribution on `(-0.5, 0.5)`. -/
theorem intervalWeightedIntegral_gappedSemicircleWeight_eq {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (-1) 1)) :
    intervalWeightedIntegral (-1) 1 gappedSemicircleWeight f =
      (∫ t in (-1 : ℝ)..(-1 / 2 : ℝ), f t * (Real.sqrt (1 - t ^ 2) : ℂ)) +
        ∫ t in (1 / 2 : ℝ)..1, f t * (Real.sqrt (1 - t ^ 2) : ℂ) := by
  have hint_all : IntervalIntegrable (fun t : ℝ ↦ f t * gappedSemicircleWeight t)
      MeasureTheory.volume (-1) 1 :=
    intervalIntegrable_gappedSemicircleWeight.continuousOn_mul
      (Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hf)
  have hsub1 : Set.uIcc (-1 : ℝ) (-1 / 2) ⊆ Set.uIcc (-1) 1 :=
    Set.uIcc_subset_uIcc (by simp) (by rw [Set.uIcc_of_le (by norm_num)]; norm_num)
  have hsub2 : Set.uIcc (-1 / 2 : ℝ) 1 ⊆ Set.uIcc (-1) 1 :=
    Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by norm_num)]; norm_num) (by simp)
  have hsub3 : Set.uIcc (-1 / 2 : ℝ) (1 / 2) ⊆ Set.uIcc (-1 / 2) 1 :=
    Set.uIcc_subset_uIcc (by simp) (by rw [Set.uIcc_of_le (by norm_num)]; norm_num)
  have hsub4 : Set.uIcc (1 / 2 : ℝ) 1 ⊆ Set.uIcc (-1 / 2) 1 :=
    Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by norm_num)]; norm_num) (by simp)
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set hsub1) (hint_all.mono_set hsub2)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    ((hint_all.mono_set hsub2).mono_set hsub3) ((hint_all.mono_set hsub2).mono_set hsub4)
  rw [intervalWeightedIntegral_def, ← h1, ← h2]
  have hleft : (∫ t in (-1 : ℝ)..(-1 / 2 : ℝ), f t * gappedSemicircleWeight t) =
      ∫ t in (-1 : ℝ)..(-1 / 2 : ℝ), f t * (Real.sqrt (1 - t ^ 2) : ℂ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have habs : (1 / 2 : ℝ) ≤ |t| ∧ |t| ≤ 1 := by
      rw [abs_of_nonpos (by linarith [ht.2])]; constructor <;> linarith [ht.1, ht.2]
    simp only [gappedSemicircleWeight, habs, and_self, ↓reduceIte]
  have hmid : (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f t * gappedSemicircleWeight t) = 0 := by
    rw [intervalIntegral.integral_congr_ae ?_, intervalIntegral.integral_zero]
    have hne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (1 / 2 : ℝ) := by simp [ae_iff]
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le (by norm_num)] at ht
    rcases ht with ⟨ht1, ht2⟩
    have hlt : t < 1 / 2 := lt_of_le_of_ne ht2 hne
    have hnot : ¬ ((1 / 2 : ℝ) ≤ |t| ∧ |t| ≤ 1) := fun h ↦ by
      have hab : |t| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith [h.1]
    simp only [gappedSemicircleWeight, hnot, ↓reduceIte, mul_zero]
  have hright : (∫ t in (1 / 2 : ℝ)..1, f t * gappedSemicircleWeight t) =
      ∫ t in (1 / 2 : ℝ)..1, f t * (Real.sqrt (1 - t ^ 2) : ℂ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have habs : (1 / 2 : ℝ) ≤ |t| ∧ |t| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [ht.1])]; constructor <;> linarith [ht.1, ht.2]
    simp only [gappedSemicircleWeight, habs, and_self, ↓reduceIte]
  rw [hleft, hmid, hright, zero_add]

/-- The Cauchy transform of `\eqref{oscwt2}` is holomorphic on `ℂ \ ([-1, -0.5] ∪ [0.5, 1])`,
including across the open gap `(-0.5, 0.5)` between the two support intervals. -/
theorem differentiableOn_cauchyTransform_gappedSemicircle :
    DifferentiableOn ℂ (cauchyTransformInterval (-1) 1 gappedSemicircleWeight)
      ((((↑) : ℝ → ℂ) '' (Set.Icc (-1 : ℝ) (-1 / 2) ∪ Set.Icc (1 / 2 : ℝ) 1))ᶜ) := by
  have hcont_sqrt : Continuous (fun t : ℝ ↦ (Real.sqrt (1 - t ^ 2) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_const.sub (continuous_pow 2)).sqrt)
  have hd_left := differentiableOn_cauchyTransformInterval (a := -1) (b := -1 / 2)
    (hcont_sqrt.intervalIntegrable (-1) (-1 / 2))
  have hd_right := differentiableOn_cauchyTransformInterval (a := 1 / 2) (b := 1)
    (hcont_sqrt.intervalIntegrable (1 / 2) 1)
  have hsum : DifferentiableOn ℂ
      (fun s : ℂ ↦
        cauchyTransformInterval (-1) (-1 / 2) (fun t ↦ (Real.sqrt (1 - t ^ 2) : ℂ)) s +
          cauchyTransformInterval (1 / 2) 1 (fun t ↦ (Real.sqrt (1 - t ^ 2) : ℂ)) s)
      ((((↑) : ℝ → ℂ) '' (Set.Icc (-1 : ℝ) (-1 / 2) ∪ Set.Icc (1 / 2 : ℝ) 1))ᶜ) := by
    intro s hs
    have hsL : s ∉ ((↑) : ℝ → ℂ) '' Set.uIcc (-1 : ℝ) (-1 / 2) := fun ⟨t, ht, hst⟩ ↦
      hs ⟨t, Or.inl (Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ -1 / 2) ▸ ht), hst⟩
    have hsR : s ∉ ((↑) : ℝ → ℂ) '' Set.uIcc (1 / 2 : ℝ) 1 := fun ⟨t, ht, hst⟩ ↦
      hs ⟨t, Or.inr (Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1) ▸ ht), hst⟩
    exact ((hd_left s hsL).differentiableAt
      ((isCompact_uIcc.image Complex.continuous_ofReal).isClosed.isOpen_compl.mem_nhds hsL)).add
      ((hd_right s hsR).differentiableAt
        ((isCompact_uIcc.image Complex.continuous_ofReal).isClosed.isOpen_compl.mem_nhds hsR))
      |>.differentiableWithinAt
  refine hsum.congr fun s hs ↦ ?_
  have hsL : s ∉ ((↑) : ℝ → ℂ) '' Set.uIcc (-1 : ℝ) (-1 / 2) := fun ⟨t, ht, hst⟩ ↦
    hs ⟨t, Or.inl (Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ -1 / 2) ▸ ht), hst⟩
  have hsR : s ∉ ((↑) : ℝ → ℂ) '' Set.uIcc (1 / 2 : ℝ) 1 := fun ⟨t, ht, hst⟩ ↦
    hs ⟨t, Or.inr (Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1) ▸ ht), hst⟩
  have hint_left : IntervalIntegrable (fun t : ℝ ↦ gappedSemicircleWeight t / (s - (t : ℂ)))
      MeasureTheory.volume (-1) (-1 / 2) := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ gappedSemicircleWeight t / (s - (t : ℂ)))
        (fun t : ℝ ↦ (Real.sqrt (1 - t ^ 2) : ℂ) / (s - (t : ℂ)))
        (Set.uIcc (-1 : ℝ) (-1 / 2)) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have habs : (1 / 2 : ℝ) ≤ |t| ∧ |t| ≤ 1 := by
        rw [abs_of_nonpos (by linarith [ht.2])]; constructor <;> linarith [ht.1, ht.2]
      simp only [gappedSemicircleWeight, habs, and_self, ↓reduceIte]
    have hcont_L : ContinuousOn (fun t : ℝ ↦ (Real.sqrt (1 - t ^ 2) : ℂ) / (s - (t : ℂ)))
        (Set.uIcc (-1 : ℝ) (-1 / 2)) :=
      hcont_sqrt.continuousOn.div (continuousOn_const.sub Complex.continuous_ofReal.continuousOn)
        fun t ht h0 ↦ hsL ⟨t, ht, (sub_eq_zero.mp h0).symm⟩
    exact IntervalIntegrable.congr_ae hcont_L.intervalIntegrable
      ((ae_restrict_iff' measurableSet_uIoc).mpr
        (Filter.Eventually.of_forall fun t ht ↦ (hcongr (Set.uIoc_subset_uIcc ht)).symm))
  have hae_mid : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Ι (-1 / 2 : ℝ) (1 / 2) → gappedSemicircleWeight t / (s - (t : ℂ)) = 0 := by
    have hne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (1 / 2 : ℝ) := by simp [ae_iff]
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le (by norm_num)] at ht
    rcases ht with ⟨ht1, ht2⟩
    have hlt : t < 1 / 2 := lt_of_le_of_ne ht2 hne
    have hnot : ¬ ((1 / 2 : ℝ) ≤ |t| ∧ |t| ≤ 1) := fun h ↦ by
      have hab : |t| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith [h.1]
    simp only [gappedSemicircleWeight, hnot, ↓reduceIte, zero_div]
  have hint_mid : IntervalIntegrable (fun t : ℝ ↦ gappedSemicircleWeight t / (s - (t : ℂ)))
      MeasureTheory.volume (-1 / 2) (1 / 2) :=
    IntervalIntegrable.congr_ae (intervalIntegrable_const (c := (0 : ℂ)))
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae_mid.mono fun _ h ht ↦ (h ht).symm))
  have hint_right : IntervalIntegrable (fun t : ℝ ↦ gappedSemicircleWeight t / (s - (t : ℂ)))
      MeasureTheory.volume (1 / 2) 1 := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ gappedSemicircleWeight t / (s - (t : ℂ)))
        (fun t : ℝ ↦ (Real.sqrt (1 - t ^ 2) : ℂ) / (s - (t : ℂ)))
        (Set.uIcc (1 / 2 : ℝ) 1) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have habs : (1 / 2 : ℝ) ≤ |t| ∧ |t| ≤ 1 := by
        rw [abs_of_nonneg (by linarith [ht.1])]; constructor <;> linarith [ht.1, ht.2]
      simp only [gappedSemicircleWeight, habs, and_self, ↓reduceIte]
    have hcont_R : ContinuousOn (fun t : ℝ ↦ (Real.sqrt (1 - t ^ 2) : ℂ) / (s - (t : ℂ)))
        (Set.uIcc (1 / 2 : ℝ) 1) :=
      hcont_sqrt.continuousOn.div (continuousOn_const.sub Complex.continuous_ofReal.continuousOn)
        fun t ht h0 ↦ hsR ⟨t, ht, (sub_eq_zero.mp h0).symm⟩
    exact IntervalIntegrable.congr_ae hcont_R.intervalIntegrable
      ((ae_restrict_iff' measurableSet_uIoc).mpr
        (Filter.Eventually.of_forall fun t ht ↦ (hcongr (Set.uIoc_subset_uIcc ht)).symm))
  have hL : (∫ t in (-1 : ℝ)..(-1 / 2 : ℝ), gappedSemicircleWeight t / (s - (t : ℂ))) =
      cauchyTransformInterval (-1) (-1 / 2) (fun t ↦ (Real.sqrt (1 - t ^ 2) : ℂ)) s := by
    rw [cauchyTransformInterval_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have habs : (1 / 2 : ℝ) ≤ |t| ∧ |t| ≤ 1 := by
      rw [abs_of_nonpos (by linarith [ht.2])]; constructor <;> linarith [ht.1, ht.2]
    simp only [gappedSemicircleWeight, habs, and_self, ↓reduceIte]
  have hM : (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), gappedSemicircleWeight t / (s - (t : ℂ))) = 0 := by
    rw [intervalIntegral.integral_congr_ae hae_mid, intervalIntegral.integral_zero]
  have hR : (∫ t in (1 / 2 : ℝ)..1, gappedSemicircleWeight t / (s - (t : ℂ))) =
      cauchyTransformInterval (1 / 2) 1 (fun t ↦ (Real.sqrt (1 - t ^ 2) : ℂ)) s := by
    rw [cauchyTransformInterval_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have habs : (1 / 2 : ℝ) ≤ |t| ∧ |t| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [ht.1])]; constructor <;> linarith [ht.1, ht.2]
    simp only [gappedSemicircleWeight, habs, and_self, ↓reduceIte]
  rw [cauchyTransformInterval_def,
    ← intervalIntegral.integral_add_adjacent_intervals hint_left (hint_mid.trans hint_right),
    ← intervalIntegral.integral_add_adjacent_intervals hint_mid hint_right, hL, hM, hR, zero_add]

/-! ### 4. Section 6: Oscillatory integrals and stationary-phase orders -/

/-- Oscillatory weight `w(t) = \exp(i \omega g(t))` in eq. `\eqref{eqn:osc}` (line 603). -/
def oscillatoryWeight (ω : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (ω : ℂ) * (g t : ℂ))

/-- Pointwise unit-modulus property `‖\exp(i \omega g(t))‖ = 1` for real `\omega` and `g(t)`. -/
theorem norm_oscillatoryWeight_eq_one (ω : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    ‖oscillatoryWeight ω g t‖ = 1 := by
  have harg : Complex.I * (ω : ℂ) * (g t : ℂ) = ((ω * g t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [oscillatoryWeight, harg, Complex.norm_exp_ofReal_mul_I]

/-- Continuity of `g` on `[-1, 1]` implies interval integrability of `oscillatoryWeight ω g`. -/
theorem intervalIntegrable_oscillatoryWeight (ω : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1) 1)) :
    IntervalIntegrable (oscillatoryWeight ω g) MeasureTheory.volume (-1) 1 := by
  refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
  exact Complex.continuous_exp.continuousOn.comp
    ((continuousOn_const.mul continuousOn_const).mul
      (Complex.continuous_ofReal.continuousOn.comp hg (Set.mapsTo_univ _ _)))
    (Set.mapsTo_univ _ _)

/-- Uniform contour quadrature error bound for the oscillatory integral
`\int_{-1}^1 f(t) \exp(i \omega g(t))\,dt` in eq. `\eqref{eqn:osc}`. -/
theorem oscillatory_quadrature_error_bound (ω : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1) 1)) {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {Γ : Cycle} (hΓU : Γ.IsIn U)
    (hnull : Γ.IsNullHomologous U)
    (hIcc_sub : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (t : ℂ) ∈ U \ Cycle.trace Γ)
    (hIcc_wind : ∀ t ∈ Set.Icc (-1 : ℝ) 1, Cycle.windingNumber (t : ℂ) Γ = 1)
    {n : ℕ} {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hpoles : ∀ k : Fin n, poles k ∉ Cycle.trace Γ)
    (hwind : ∀ k : Fin n, Cycle.windingNumber (poles k) Γ = 1) {ε M : ℝ}
    (hε : ∀ s ∈ Cycle.trace Γ,
      ‖cauchyTransformInterval (-1) 1 (oscillatoryWeight ω g) s -
        simplePoleRat C₀ poles res s‖ ≤ ε)
    (hM : ∀ s ∈ Cycle.trace Γ, ‖f s‖ ≤ M) :
    ‖intervalWeightedIntegral (-1) 1 (oscillatoryWeight ω g) (fun t : ℝ ↦ f (t : ℂ)) -
        quadratureSum f poles res‖ ≤
      (ε / (2 * Real.pi)) * cycleLength Γ * M :=
  norm_intervalWeightedIntegral_sub_quadratureSum_le (by norm_num)
    (intervalIntegrable_oscillatoryWeight ω hg) hU hf hΓU hnull hIcc_sub hIcc_wind
    hpoles hwind hε hM

/-- Section 6 linear Fourier oscillatory integral `\int_{-1}^1 f(t) e^{25\pi i t}\,dt`
(lines 630–645): the linear phase `g(t) = t` has non-vanishing derivative `g'(t) = 1 ≠ 0`
(no stationary points), and rational quadrature satisfies the uniform contour error bound. -/
theorem fourierLinearOscillatory_quadrature_error_bound {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {Γ : Cycle} (hΓU : Γ.IsIn U)
    (hnull : Γ.IsNullHomologous U)
    (hIcc_sub : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (t : ℂ) ∈ U \ Cycle.trace Γ)
    (hIcc_wind : ∀ t ∈ Set.Icc (-1 : ℝ) 1, Cycle.windingNumber (t : ℂ) Γ = 1)
    {n : ℕ} {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hpoles : ∀ k : Fin n, poles k ∉ Cycle.trace Γ)
    (hwind : ∀ k : Fin n, Cycle.windingNumber (poles k) Γ = 1) {ε M : ℝ}
    (hε : ∀ s ∈ Cycle.trace Γ,
      ‖cauchyTransformInterval (-1) 1 (oscillatoryWeight (25 * Real.pi) id) s -
        simplePoleRat C₀ poles res s‖ ≤ ε)
    (hM : ∀ s ∈ Cycle.trace Γ, ‖f s‖ ≤ M) :
    (∀ t : ℝ, deriv (fun x : ℝ ↦ x) t ≠ 0) ∧
      ‖intervalWeightedIntegral (-1) 1 (oscillatoryWeight (25 * Real.pi) id)
          (fun t : ℝ ↦ f (t : ℂ)) - quadratureSum f poles res‖ ≤
        (ε / (2 * Real.pi)) * cycleLength Γ * M :=
  ⟨fun _ ↦ by simp,
    oscillatory_quadrature_error_bound (25 * Real.pi) continuousOn_id hU hf hΓU hnull
      hIcc_sub hIcc_wind hpoles hwind hε hM⟩

/-- Section 6 quartic phase `g(t) = t^4` (line 676) has a stationary point of order `3` at `t = 0`:
`g'(0) = g''(0) = g'''(0) = 0` while `g^{(4)}(0) = 24 ≠ 0`. -/
theorem quarticStationaryPhase_order_three :
    deriv (fun x : ℝ ↦ x ^ 4) 0 = 0 ∧
      iteratedDeriv 2 (fun x : ℝ ↦ x ^ 4) 0 = 0 ∧
      iteratedDeriv 3 (fun x : ℝ ↦ x ^ 4) 0 = 0 ∧
      iteratedDeriv 4 (fun x : ℝ ↦ x ^ 4) 0 = 24 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun x : ℝ ↦ x ^ 4) = fun x : ℝ ↦ 4 * x ^ 3 := by funext x; simp
    rw [hd1]; simp
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun x : ℝ ↦ x ^ 4) = fun x : ℝ ↦ 4 * x ^ 3 := by funext x; simp
    have hd2 : deriv (fun x : ℝ ↦ 4 * x ^ 3) = fun x : ℝ ↦ 12 * x ^ 2 := by
      funext x; simp; ring
    rw [hd1, hd2]; simp
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun x : ℝ ↦ x ^ 4) = fun x : ℝ ↦ 4 * x ^ 3 := by funext x; simp
    have hd2 : deriv (fun x : ℝ ↦ 4 * x ^ 3) = fun x : ℝ ↦ 12 * x ^ 2 := by
      funext x; simp; ring
    have hd3 : deriv (fun x : ℝ ↦ 12 * x ^ 2) = fun x : ℝ ↦ 24 * x := by
      funext x; simp; ring
    rw [hd1, hd2, hd3]; simp

end Papers.arxiv_2507_14971

end
