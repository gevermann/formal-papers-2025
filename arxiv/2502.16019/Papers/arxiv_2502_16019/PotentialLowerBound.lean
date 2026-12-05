module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter M. Koolen, Muriel Felipe
   Pérez-Ortiz, Tyron Lardy, "A Generalisation of Ville's Inequality to Monotonic Lower Bounds
   and Thresholds", arXiv:2502.16019, https://arxiv.org/abs/2502.16019. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Hyperbolic Lower Bound and Convexity of the Error-Function Potential Bound

This module formalizes the hyperbolic-secant integral representation,
the pointwise lower bound `potentialLowerBound_le_erfPotential_integral`, and the derivative,
strict convexity, and global tangent-line bound
used by `Papers.arxiv_2502_16019.PotentialInversion`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_16019.potentialLowerBound`
* `Papers.arxiv_2502_16019.erfPotential_integral_eq_sech_integral`
* `Papers.arxiv_2502_16019.potentialLowerBound_le_erfPotential_integral`
* `Papers.arxiv_2502_16019.hasDerivAt_potentialLowerBound`,
  `Papers.arxiv_2502_16019.deriv_potentialLowerBound`,
  `Papers.arxiv_2502_16019.deriv_potentialLowerBound_pos`
* `Papers.arxiv_2502_16019.strictConvexOn_potentialLowerBound`,
  `Papers.arxiv_2502_16019.convexOn_potentialLowerBound`,
  `Papers.arxiv_2502_16019.strictMonoOn_potentialLowerBound_Ici`,
  `Papers.arxiv_2502_16019.potentialLowerBound_tangent_le`
-/

@[expose] public section

open MeasureTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2502_16019

/-! ### Definitions of the lower bound and inversion remainders -/

/-- Explicit convex lower bound `ℓ(x) = √((exp(x² / 2) - 1)³ / (x² exp(x² / 2)))` for the
error-function potential `∫ u in 0..x, exp(u² / 2) erf(u / √2)`. At `x = 0`, division by zero in
`ℝ` evaluates to `0`, matching the continuous limit `0`. -/
noncomputable def potentialLowerBound (x : ℝ) : ℝ :=
  Real.sqrt ((Real.exp (x ^ 2 / 2) - 1) ^ 3 / (x ^ 2 * Real.exp (x ^ 2 / 2)))

/-- Defining formula for `potentialLowerBound`. -/
theorem potentialLowerBound_def (x : ℝ) :
    potentialLowerBound x =
      Real.sqrt ((Real.exp (x ^ 2 / 2) - 1) ^ 3 / (x ^ 2 * Real.exp (x ^ 2 / 2))) := by
  rfl

/-- `potentialLowerBound` vanishes at the origin. -/
@[simp, grind =]
theorem potentialLowerBound_zero : potentialLowerBound 0 = 0 := by
  simp [potentialLowerBound]

/-- `potentialLowerBound` is an even function. -/
@[simp, grind =]
theorem potentialLowerBound_neg (x : ℝ) :
    potentialLowerBound (-x) = potentialLowerBound x := by
  simp [potentialLowerBound]

/-- `potentialLowerBound` is nonnegative everywhere. -/
theorem potentialLowerBound_nonneg (x : ℝ) : 0 ≤ potentialLowerBound x :=
  Real.sqrt_nonneg _


/-! ### Private calculus helpers -/

private lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
  have h : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
  exact h.exp.congr_deriv (by ring)

private lemma one_lt_add_exp_neg {x : ℝ} (hx : 0 < x) : 1 < x + Real.exp (-x) := by
  have h1 : 1 - x < Real.exp (-x) := by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')]
  linarith

/-! ### Section 1: Hyperbolic-secant integral representation -/

private lemma integrableOn_inv_cosh_sq :
    IntegrableOn (fun w : ℝ ↦ 1 / Real.cosh w ^ 2) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (g := Real.tanh)
    (fun w _ ↦ Real.hasDerivAt_tanh w) (fun w _ ↦ by positivity) Real.tendsto_tanh_atTop

private lemma continuous_sech_integrand (x : ℝ) :
    Continuous (fun w : ℝ ↦ Real.exp (x ^ 2 / (2 * Real.cosh w ^ 2)) - 1) :=
  (Real.continuous_exp.comp
    (continuous_const.div (continuous_const.mul (Real.continuous_cosh.pow 2))
      (fun w ↦ (mul_pos two_pos (pow_pos (Real.cosh_pos w) 2)).ne'))).sub continuous_const

private lemma continuous_sech_deriv_integrand (x : ℝ) :
    Continuous (fun w : ℝ ↦
      (x / Real.cosh w ^ 2) * Real.exp (x ^ 2 / (2 * Real.cosh w ^ 2))) :=
  (continuous_const.div (Real.continuous_cosh.pow 2)
    (fun w ↦ (pow_pos (Real.cosh_pos w) 2).ne')).mul
    (Real.continuous_exp.comp
      (continuous_const.div (continuous_const.mul (Real.continuous_cosh.pow 2))
        (fun w ↦ by positivity)))

private lemma integrable_sech_integrand (x : ℝ) :
    IntegrableOn (fun w : ℝ ↦ Real.exp (x ^ 2 / (2 * Real.cosh w ^ 2)) - 1) (Ioi 0) := by
  refine Integrable.mono'
    (integrableOn_inv_cosh_sq.const_mul (x ^ 2 / 2 * Real.exp (x ^ 2 / 2)))
    (continuous_sech_integrand x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w _
  have hc2 : 1 ≤ Real.cosh w ^ 2 := by nlinarith [Real.one_le_cosh w]
  have hu_nonneg : 0 ≤ x ^ 2 / (2 * Real.cosh w ^ 2) := by positivity
  have hu_le : x ^ 2 / (2 * Real.cosh w ^ 2) ≤ x ^ 2 / 2 :=
    div_le_div_of_nonneg_left (sq_nonneg x) two_pos (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu_nonneg))]
  have hlin : Real.exp (x ^ 2 / (2 * Real.cosh w ^ 2)) - 1 ≤
      (x ^ 2 / (2 * Real.cosh w ^ 2)) * Real.exp (x ^ 2 / (2 * Real.cosh w ^ 2)) := by
    set u := x ^ 2 / (2 * Real.cosh w ^ 2)
    have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
    have hprod : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
    linarith
  calc Real.exp (x ^ 2 / (2 * Real.cosh w ^ 2)) - 1
      ≤ (x ^ 2 / (2 * Real.cosh w ^ 2)) * Real.exp (x ^ 2 / (2 * Real.cosh w ^ 2)) := hlin
    _ ≤ (x ^ 2 / (2 * Real.cosh w ^ 2)) * Real.exp (x ^ 2 / 2) := by gcongr
    _ = x ^ 2 / 2 * Real.exp (x ^ 2 / 2) * (1 / Real.cosh w ^ 2) := by ring

private lemma sech_deriv_integral_eq (x : ℝ) :
    ∫ w in Ioi (0 : ℝ),
        (x / Real.cosh w ^ 2) * Real.exp (x ^ 2 / (2 * Real.cosh w ^ 2)) =
      Real.sqrt (Real.pi / 2) * Real.exp (x ^ 2 / 2) * TauCeti.Real.erf (x / Real.sqrt 2) := by
  set G : ℝ → ℝ := fun w ↦
    Real.sqrt (Real.pi / 2) * Real.exp (x ^ 2 / 2) *
      TauCeti.Real.erf (x / Real.sqrt 2 * Real.tanh w)
  set g : ℝ → ℝ := fun w ↦
    (x / Real.cosh w ^ 2) * Real.exp (x ^ 2 / (2 * Real.cosh w ^ 2))
  have hderiv : ∀ w : ℝ, HasDerivAt G (g w) w := by
    intro w
    have ht : HasDerivAt (fun w ↦ x / Real.sqrt 2 * Real.tanh w)
        (x / Real.sqrt 2 * (1 / Real.cosh w ^ 2)) w :=
      (Real.hasDerivAt_tanh w).const_mul (x / Real.sqrt 2)
    have herf : HasDerivAt (fun w ↦ TauCeti.Real.erf (x / Real.sqrt 2 * Real.tanh w))
        ((2 / Real.sqrt Real.pi * Real.exp (-(x / Real.sqrt 2 * Real.tanh w) ^ 2)) *
          (x / Real.sqrt 2 * (1 / Real.cosh w ^ 2))) w :=
      (TauCeti.Real.hasDerivAt_erf _).comp w ht
    refine (herf.const_mul (Real.sqrt (Real.pi / 2) * Real.exp (x ^ 2 / 2))).congr_deriv ?_
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have hsqrt_rel : Real.sqrt (Real.pi / 2) * (2 / Real.sqrt Real.pi) / Real.sqrt 2 = 1 := by
      rw [Real.sqrt_div hpi.le]
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp
      rw [hsq2]
    have hexp_rel :
        Real.exp (x ^ 2 / 2) * Real.exp (-(x / Real.sqrt 2 * Real.tanh w) ^ 2) =
          Real.exp (x ^ 2 / (2 * Real.cosh w ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      have h1 : (x / Real.sqrt 2 * Real.tanh w) ^ 2 = x ^ 2 / 2 * Real.tanh w ^ 2 := by
        rw [mul_pow, div_pow, hsq2]
      rw [h1]
      calc x ^ 2 / 2 + -(x ^ 2 / 2 * Real.tanh w ^ 2)
          = x ^ 2 / 2 * (1 - Real.tanh w ^ 2) := by ring
        _ = x ^ 2 / 2 * (1 / Real.cosh w ^ 2) := by rw [Real.one_sub_tanh_sq]
        _ = x ^ 2 / (2 * Real.cosh w ^ 2) := by ring
    simp only [g]
    calc Real.sqrt (Real.pi / 2) * Real.exp (x ^ 2 / 2) *
          (2 / Real.sqrt Real.pi * Real.exp (-(x / Real.sqrt 2 * Real.tanh w) ^ 2) *
            (x / Real.sqrt 2 * (1 / Real.cosh w ^ 2)))
        = (Real.sqrt (Real.pi / 2) * (2 / Real.sqrt Real.pi) / Real.sqrt 2) *
            (x / Real.cosh w ^ 2) *
            (Real.exp (x ^ 2 / 2) * Real.exp (-(x / Real.sqrt 2 * Real.tanh w) ^ 2)) := by ring
      _ = (x / Real.cosh w ^ 2) * Real.exp (x ^ 2 / (2 * Real.cosh w ^ 2)) := by
          rw [hsqrt_rel, hexp_rel, one_mul]
  have hint : IntegrableOn g (Ioi 0) := by
    refine Integrable.mono'
      (integrableOn_inv_cosh_sq.const_mul (|x| * Real.exp (x ^ 2 / 2)))
      (continuous_sech_deriv_integrand x).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w _
    simp only [g, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos (pow_pos (Real.cosh_pos w) 2), abs_of_pos (Real.exp_pos _)]
    have hc2 : 1 ≤ Real.cosh w ^ 2 := by nlinarith [Real.one_le_cosh w]
    have hu_le : x ^ 2 / (2 * Real.cosh w ^ 2) ≤ x ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg x) two_pos (by linarith)
    calc |x| / Real.cosh w ^ 2 * Real.exp (x ^ 2 / (2 * Real.cosh w ^ 2))
        ≤ |x| / Real.cosh w ^ 2 * Real.exp (x ^ 2 / 2) := by gcongr
      _ = |x| * Real.exp (x ^ 2 / 2) * (1 / Real.cosh w ^ 2) := by ring
  have htend : Tendsto G atTop
      (𝓝 (Real.sqrt (Real.pi / 2) * Real.exp (x ^ 2 / 2) *
        TauCeti.Real.erf (x / Real.sqrt 2))) := by
    have h1 : Tendsto (fun w ↦ x / Real.sqrt 2 * Real.tanh w) atTop
        (𝓝 (x / Real.sqrt 2 * 1)) :=
      Real.tendsto_tanh_atTop.const_mul (x / Real.sqrt 2)
    rw [mul_one] at h1
    exact (TauCeti.Real.continuous_erf.continuousAt.tendsto.comp h1).const_mul _
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun w _ ↦ hderiv w) hint htend
  have hG0 : G 0 = 0 := by simp [G]
  rw [hG0, sub_zero] at hftc
  exact hftc

/-- Hyperbolic-secant integral representation of the error-function potential:
`∫ u in 0..x, exp(u² / 2) erf(u / √2) = √(2 / π) ∫_{0}^{∞} (exp(x² / (2 cosh² w)) - 1) dw`. -/
theorem erfPotential_integral_eq_sech_integral (x : ℝ) :
    (∫ u in (0 : ℝ)..x, Real.exp (u ^ 2 / 2) * TauCeti.Real.erf (u / Real.sqrt 2)) =
      Real.sqrt (2 / Real.pi) *
        ∫ w in Ioi (0 : ℝ), (Real.exp (x ^ 2 / (2 * Real.cosh w ^ 2)) - 1) := by
  set J : ℝ → ℝ := fun y ↦
    Real.sqrt (2 / Real.pi) *
      ∫ w in Ioi (0 : ℝ), (Real.exp (y ^ 2 / (2 * Real.cosh w ^ 2)) - 1)
  have hderivJ : ∀ y : ℝ,
      HasDerivAt J (Real.exp (y ^ 2 / 2) * TauCeti.Real.erf (y / Real.sqrt 2)) y := by
    intro y
    set μ := volume.restrict (Ioi (0 : ℝ))
    set F : ℝ → ℝ → ℝ := fun z w ↦ Real.exp (z ^ 2 / (2 * Real.cosh w ^ 2)) - 1
    set F' : ℝ → ℝ → ℝ := fun z w ↦
      (z / Real.cosh w ^ 2) * Real.exp (z ^ 2 / (2 * Real.cosh w ^ 2))
    set R : ℝ := |y| + 1
    have hR_pos : 0 < R := by positivity
    have hs : Metric.ball y 1 ∈ 𝓝 y := Metric.ball_mem_nhds y one_pos
    have hsub : ∀ z ∈ Metric.ball y 1, |z| ≤ R := by
      intro z hz
      rw [Metric.mem_ball, Real.dist_eq] at hz
      linarith [abs_sub_abs_le_abs_sub z y]
    have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := F) (F' := F')
      (bound := fun w ↦ R * Real.exp (R ^ 2 / 2) * (1 / Real.cosh w ^ 2)) hs
      (Eventually.of_forall fun z ↦ (continuous_sech_integrand z).aestronglyMeasurable)
      (integrable_sech_integrand y)
      (continuous_sech_deriv_integrand y).aestronglyMeasurable
      (Eventually.of_forall fun w z hz ↦ by
        have hzR : |z| ≤ R := hsub z hz
        have hz2 : z ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hR_pos])
        have hc2 : 1 ≤ Real.cosh w ^ 2 := by nlinarith [Real.one_le_cosh w]
        have hu : z ^ 2 / (2 * Real.cosh w ^ 2) ≤ R ^ 2 / 2 := by
          calc z ^ 2 / (2 * Real.cosh w ^ 2)
              ≤ R ^ 2 / (2 * Real.cosh w ^ 2) := by gcongr
            _ ≤ R ^ 2 / 2 := div_le_div_of_nonneg_left (sq_nonneg R) two_pos (by linarith)
        simp only [F', Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_pos (pow_pos (Real.cosh_pos w) 2), abs_of_pos (Real.exp_pos _)]
        calc |z| / Real.cosh w ^ 2 * Real.exp (z ^ 2 / (2 * Real.cosh w ^ 2))
            ≤ R / Real.cosh w ^ 2 * Real.exp (R ^ 2 / 2) := by gcongr
          _ = R * Real.exp (R ^ 2 / 2) * (1 / Real.cosh w ^ 2) := by ring)
      (integrableOn_inv_cosh_sq.const_mul _)
      (Eventually.of_forall fun w z _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * Real.cosh w ^ 2))
            (2 * z / (2 * Real.cosh w ^ 2)) z := by
          simpa using (hasDerivAt_pow 2 z).div_const (2 * Real.cosh w ^ 2)
        exact ((h1.exp).sub_const 1).congr_deriv (by simp only [F']; ring))).2
    refine (hdiff.const_mul (Real.sqrt (2 / Real.pi))).congr_deriv ?_
    change Real.sqrt (2 / Real.pi) *
        (∫ w in Ioi (0 : ℝ), (y / Real.cosh w ^ 2) * Real.exp (y ^ 2 / (2 * Real.cosh w ^ 2))) =
      Real.exp (y ^ 2 / 2) * TauCeti.Real.erf (y / Real.sqrt 2)
    rw [sech_deriv_integral_eq y]
    have hmul : Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hcancel : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp
      rw [hcancel, Real.sqrt_one]
    calc Real.sqrt (2 / Real.pi) *
          (Real.sqrt (Real.pi / 2) * Real.exp (y ^ 2 / 2) * TauCeti.Real.erf (y / Real.sqrt 2))
        = (Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2)) *
            (Real.exp (y ^ 2 / 2) * TauCeti.Real.erf (y / Real.sqrt 2)) := by ring
      _ = Real.exp (y ^ 2 / 2) * TauCeti.Real.erf (y / Real.sqrt 2) := by rw [hmul, one_mul]
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ Real.exp (u ^ 2 / 2) * TauCeti.Real.erf (u / Real.sqrt 2)) volume 0 x :=
    (by fun_prop : Continuous fun u : ℝ ↦
      Real.exp (u ^ 2 / 2) * TauCeti.Real.erf (u / Real.sqrt 2)).intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderivJ y) hint]
  have hJ0 : J 0 = 0 := by simp [J]
  rw [hJ0, sub_zero]

/-! ### Section 2: Pointwise hyperbolic lower bound and potential lower bound -/

private lemma monotoneOn_mul_exp_div_exp_sub_one :
    MonotoneOn (fun u : ℝ ↦ u * Real.exp u / (Real.exp u - 1)) (Ioi 0) := by
  set k : ℝ → ℝ := fun u ↦ u * Real.exp u / (Real.exp u - 1)
  set k' : ℝ → ℝ := fun u ↦ Real.exp u * (Real.exp u - 1 - u) / (Real.exp u - 1) ^ 2
  have hk_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt k (k' u) u := by
    intro u hu
    have hexp_gt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
    have hne : Real.exp u - 1 ≠ 0 := (sub_pos.mpr hexp_gt).ne'
    have hnum : HasDerivAt (fun t ↦ t * Real.exp t) (1 * Real.exp u + u * Real.exp u) u :=
      (hasDerivAt_id u).mul (Real.hasDerivAt_exp u)
    have hden : HasDerivAt (fun t ↦ Real.exp t - 1) (Real.exp u) u :=
      (Real.hasDerivAt_exp u).sub_const 1
    exact (hnum.div hden hne).congr_deriv (by simp only [k']; ring)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := k') (convex_Ioi 0)
    (fun u hu ↦ (hk_deriv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hk_deriv u (interior_subset hu)).hasDerivWithinAt) ?_
  intro u hu
  rw [interior_Ioi] at hu
  have hexp_gt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have hsub : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
  simp only [k']
  positivity

private lemma exp_mul_exp_neg_sub_one_ge {y t : ℝ} (hy : 0 < y) (ht : 0 ≤ t) :
    (Real.exp y - 1) * Real.exp (-(y * Real.exp y / (Real.exp y - 1)) * t) ≤
      Real.exp (y * Real.exp (-t)) - 1 := by
  set v : ℝ := y * Real.exp y / (Real.exp y - 1)
  set φ : ℝ → ℝ := fun s ↦ Real.log (Real.exp (y * Real.exp (-s)) - 1) + v * s
  set φ' : ℝ → ℝ := fun s ↦
    -(y * Real.exp (-s) * Real.exp (y * Real.exp (-s)) / (Real.exp (y * Real.exp (-s)) - 1)) + v
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt φ (φ' s) s := by
    intro s _
    have hu_pos : 0 < y * Real.exp (-s) := by positivity
    have hexp_pos : 0 < Real.exp (y * Real.exp (-s)) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr hu_pos)
    have h1 : HasDerivAt (fun r ↦ y * Real.exp (-r)) (y * (-Real.exp (-s))) s :=
      (hasDerivAt_exp_neg s).const_mul y
    have h2 : HasDerivAt (fun r ↦ Real.exp (y * Real.exp (-r)) - 1)
        (Real.exp (y * Real.exp (-s)) * (y * (-Real.exp (-s)))) s :=
      (h1.exp).sub_const 1
    exact ((h2.log hexp_pos.ne').add ((hasDerivAt_id s).const_mul v)).congr_deriv
      (by simp only [φ']; ring)
  have hmono : MonotoneOn φ (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := φ') (convex_Ici 0)
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt) ?_
    intro s hs
    rw [interior_Ici] at hs
    have hs_pos : 0 < s := hs
    have hu_pos : 0 < y * Real.exp (-s) := by positivity
    have hu_le : y * Real.exp (-s) ≤ y :=
      mul_le_of_le_one_right hy.le (Real.exp_le_one_iff.mpr (by linarith))
    have hle := monotoneOn_mul_exp_div_exp_sub_one hu_pos hy hu_le
    simp only [φ', v] at hle ⊢
    linarith
  have h0t : φ 0 ≤ φ t := hmono self_mem_Ici ht ht
  simp only [φ, neg_zero, Real.exp_zero, mul_one, mul_zero, add_zero] at h0t
  have hlog : Real.log (Real.exp y - 1) + (-v * t) ≤
      Real.log (Real.exp (y * Real.exp (-t)) - 1) := by linarith
  have hexp := Real.exp_le_exp.mpr hlog
  have hy_pos : 0 < Real.exp y - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)
  have hyt_pos : 0 < Real.exp (y * Real.exp (-t)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  rwa [Real.exp_add, Real.exp_log hy_pos, Real.exp_log hyt_pos] at hexp

private lemma sech_integrand_ge_gaussian {x : ℝ} (hx : x ≠ 0) (w : ℝ) :
    (Real.exp (x ^ 2 / 2) - 1) *
        Real.exp (-(x ^ 2 * Real.exp (x ^ 2 / 2) / (2 * (Real.exp (x ^ 2 / 2) - 1))) * w ^ 2) ≤
      Real.exp (x ^ 2 / (2 * Real.cosh w ^ 2)) - 1 := by
  set y : ℝ := x ^ 2 / 2
  have hy : 0 < y := by positivity
  have hcosh_sq : Real.cosh w ^ 2 ≤ Real.exp (w ^ 2) := by
    calc Real.cosh w ^ 2
        ≤ Real.exp (w ^ 2 / 2) ^ 2 :=
          pow_le_pow_left₀ (Real.cosh_pos w).le (Real.cosh_le_exp_half_sq w) 2
      _ = Real.exp (w ^ 2) := by rw [← Real.exp_nat_mul]; ring_nf
  have hexp_inv : Real.exp (-w ^ 2) ≤ 1 / Real.cosh w ^ 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (pow_pos (Real.cosh_pos w) 2) hcosh_sq
  have hy_le : y * Real.exp (-w ^ 2) ≤ x ^ 2 / (2 * Real.cosh w ^ 2) := by
    calc y * Real.exp (-w ^ 2)
        ≤ y * (1 / Real.cosh w ^ 2) := by gcongr
      _ = x ^ 2 / (2 * Real.cosh w ^ 2) := by simp only [y]; ring
  have hstep1 := exp_mul_exp_neg_sub_one_ge hy (sq_nonneg w)
  have hv_eq : y * Real.exp y / (Real.exp y - 1) =
      x ^ 2 * Real.exp (x ^ 2 / 2) / (2 * (Real.exp (x ^ 2 / 2) - 1)) := by
    have hey : Real.exp y - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)).ne'
    simp only [y] at hey ⊢
    field_simp
  rw [hv_eq] at hstep1
  exact hstep1.trans (sub_le_sub_right (Real.exp_le_exp.mpr hy_le) 1)

/-- Pointwise lower bound on the error-function potential:
`potentialLowerBound x ≤ ∫ u in 0..x, exp(u² / 2) erf(u / √2)` for all `x : ℝ`. -/
theorem potentialLowerBound_le_erfPotential_integral (x : ℝ) :
    potentialLowerBound x ≤
      ∫ u in (0 : ℝ)..x, Real.exp (u ^ 2 / 2) * TauCeti.Real.erf (u / Real.sqrt 2) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [erfPotential_integral_eq_sech_integral]
    set y : ℝ := x ^ 2 / 2
    have hy : 0 < y := by positivity
    have hey : 0 < Real.exp y - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)
    set b : ℝ := x ^ 2 * Real.exp y / (2 * (Real.exp y - 1))
    have hb : 0 < b := by positivity
    have hint_gauss : IntegrableOn
        (fun w : ℝ ↦ (Real.exp y - 1) * Real.exp (-b * w ^ 2)) (Ioi 0) :=
      (integrable_exp_neg_mul_sq hb).integrableOn.const_mul (Real.exp y - 1)
    have hint_le : ∫ w in Ioi (0 : ℝ), (Real.exp y - 1) * Real.exp (-b * w ^ 2) ≤
        ∫ w in Ioi (0 : ℝ), (Real.exp (x ^ 2 / (2 * Real.cosh w ^ 2)) - 1) :=
      setIntegral_mono_on hint_gauss (integrable_sech_integrand x) measurableSet_Ioi
        (fun w _ ↦ sech_integrand_ge_gaussian hx w)
    rw [integral_const_mul, integral_gaussian_Ioi b] at hint_le
    have hmul_le := mul_le_mul_of_nonneg_left hint_le (Real.sqrt_nonneg (2 / Real.pi))
    refine le_trans (le_of_eq ?_) hmul_le
    refine (sq_eq_sq₀ (potentialLowerBound_nonneg x) (by positivity)).mp ?_
    rw [potentialLowerBound_def, Real.sq_sqrt (by positivity),
      mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    simp only [b, y] at hb hey ⊢
    field_simp

/-! ### Section 3: Derivative and strict convexity of `potentialLowerBound` -/

lemma potentialLowerBound_eq_of_pos {x : ℝ} (hx : 0 < x) :
    potentialLowerBound x =
      ((Real.exp (x ^ 2 / 2) - 1) / x) * Real.sqrt (1 - Real.exp (-(x ^ 2 / 2))) := by
  have hy : 0 < x ^ 2 / 2 := by positivity
  have hey : 0 < Real.exp (x ^ 2 / 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)
  have h1 : 0 < 1 - Real.exp (-(x ^ 2 / 2)) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  refine (sq_eq_sq₀ (potentialLowerBound_nonneg x) (by positivity)).mp ?_
  rw [potentialLowerBound_def, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt h1.le,
    Real.exp_neg]
  field_simp

private lemma hasDerivAt_potentialLowerBound_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt potentialLowerBound
      ((1 / x ^ 2) * Real.sqrt ((Real.exp (x ^ 2 / 2) - 1) / Real.exp (x ^ 2 / 2)) *
        (Real.exp (x ^ 2 / 2) * (x ^ 2 - 1) + x ^ 2 / 2 + 1)) x := by
  set u : ℝ → ℝ := fun y ↦ (Real.exp (y ^ 2 / 2) - 1) / y
  set v : ℝ → ℝ := fun y ↦ Real.sqrt (1 - Real.exp (-(y ^ 2 / 2)))
  have heq : potentialLowerBound =ᶠ[𝓝 x] fun y ↦ u y * v y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact potentialLowerBound_eq_of_pos hy
  have hhalf : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
    convert (hasDerivAt_pow 2 x).div_const 2 using 1
    ring
  have hu : HasDerivAt u
      ((Real.exp (x ^ 2 / 2) * (x ^ 2 - 1) + 1) / x ^ 2) x := by
    have hnum : HasDerivAt (fun y : ℝ ↦ Real.exp (y ^ 2 / 2) - 1)
        (Real.exp (x ^ 2 / 2) * x) x := (hhalf.exp).sub_const 1
    exact (hnum.div (hasDerivAt_id x) hx.ne').congr_deriv (by simp only [id]; ring)
  have hv_pos : 0 < 1 - Real.exp (-(x ^ 2 / 2)) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    have : 0 < x ^ 2 / 2 := by positivity
    linarith
  have hv : HasDerivAt v (x * Real.exp (-(x ^ 2 / 2)) / (2 * v x)) x := by
    have hin : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-(y ^ 2 / 2)))
        (x * Real.exp (-(x ^ 2 / 2))) x := by
      have hneg : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-x) x := hhalf.neg
      exact ((hneg.exp).const_sub 1).congr_deriv (by ring)
    exact (hin.sqrt hv_pos.ne').congr_deriv (by simp only [v])
  refine ((hu.mul hv).congr_of_eventuallyEq heq).congr_deriv ?_
  have hv_sq : v x ^ 2 = 1 - Real.exp (-(x ^ 2 / 2)) := Real.sq_sqrt hv_pos.le
  have hv_ne : v x ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
  have hv_eq : v x = Real.sqrt ((Real.exp (x ^ 2 / 2) - 1) / Real.exp (x ^ 2 / 2)) := by
    simp only [v, Real.exp_neg]; congr 1; field_simp
  have hexp_inv : (Real.exp (x ^ 2 / 2) - 1) * Real.exp (-(x ^ 2 / 2)) = v x ^ 2 := by
    rw [hv_sq, Real.exp_neg]; field_simp
  calc (Real.exp (x ^ 2 / 2) * (x ^ 2 - 1) + 1) / x ^ 2 * v x +
        u x * (x * Real.exp (-(x ^ 2 / 2)) / (2 * v x))
      = (Real.exp (x ^ 2 / 2) * (x ^ 2 - 1) + 1) / x ^ 2 * v x +
          ((Real.exp (x ^ 2 / 2) - 1) * Real.exp (-(x ^ 2 / 2))) / (2 * v x) := by
          simp only [u]; field_simp
    _ = (Real.exp (x ^ 2 / 2) * (x ^ 2 - 1) + 1) / x ^ 2 * v x + v x / 2 := by
          rw [hexp_inv]; field_simp
    _ = (1 / x ^ 2) * v x * (Real.exp (x ^ 2 / 2) * (x ^ 2 - 1) + x ^ 2 / 2 + 1) := by
          field_simp; ring
    _ = (1 / x ^ 2) * Real.sqrt ((Real.exp (x ^ 2 / 2) - 1) / Real.exp (x ^ 2 / 2)) *
          (Real.exp (x ^ 2 / 2) * (x ^ 2 - 1) + x ^ 2 / 2 + 1) := by rw [hv_eq]

/-- Derivative of `potentialLowerBound` at every nonzero real `x`, matching the formula
`(sign(x) / x²) √((exp(x² / 2) - 1) / exp(x² / 2)) (exp(x² / 2)(x² - 1) + x² / 2 + 1)`. -/
theorem hasDerivAt_potentialLowerBound_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt potentialLowerBound
      ((Real.sign x / x ^ 2) * Real.sqrt ((Real.exp (x ^ 2 / 2) - 1) / Real.exp (x ^ 2 / 2)) *
        (Real.exp (x ^ 2 / 2) * (x ^ 2 - 1) + x ^ 2 / 2 + 1)) x := by
  rcases hx.lt_or_gt with hneg | hpos
  · have hp := hasDerivAt_potentialLowerBound_of_pos (neg_pos.mpr hneg)
    have hneg_id : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
    have hcomp := hp.comp x hneg_id
    have heq_fn : potentialLowerBound ∘ (fun y : ℝ ↦ -y) = potentialLowerBound := by
      funext y; simp [Function.comp_apply]
    rw [heq_fn] at hcomp
    refine hcomp.congr_deriv ?_
    rw [Real.sign_of_neg hneg, neg_sq]
    ring
  · rw [Real.sign_of_pos hpos]
    exact hasDerivAt_potentialLowerBound_of_pos hpos

/-- `potentialLowerBound` is differentiable at `0` with derivative `0`. -/
theorem hasDerivAt_potentialLowerBound_zero : HasDerivAt potentialLowerBound 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have habs0 : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ habs0
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  simp only [zero_add, potentialLowerBound_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs]
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have ht2_lt : t ^ 2 < 1 := by
      calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
        _ < 1 ^ 2 := pow_lt_pow_left₀ ht (abs_nonneg t) two_ne_zero
        _ = 1 := one_pow 2
    have hu_le : t ^ 2 / 2 ≤ 1 / 2 := by linarith
    have hu_nonneg : 0 ≤ t ^ 2 / 2 := by positivity
    have h1 : (1 - t ^ 2 / 2) * Real.exp (t ^ 2 / 2) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right
        (show 1 - t ^ 2 / 2 ≤ Real.exp (-(t ^ 2 / 2)) by
          linarith [Real.add_one_le_exp (-(t ^ 2 / 2))])
        (Real.exp_pos (t ^ 2 / 2)).le
      have hprod : Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2 / 2) = 1 := by
        rw [← Real.exp_add]; simp
      linarith
    have hexp_sub_le : Real.exp (t ^ 2 / 2) - 1 ≤ t ^ 2 := by nlinarith [Real.exp_pos (t ^ 2 / 2)]
    have hexp_sub_nonneg : 0 ≤ Real.exp (t ^ 2 / 2) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp hu_nonneg)
    have hexp_ge_one : 1 ≤ Real.exp (t ^ 2 / 2) := Real.one_le_exp hu_nonneg
    have hquot_le : (Real.exp (t ^ 2 / 2) - 1) ^ 3 / (t ^ 2 * Real.exp (t ^ 2 / 2)) ≤ t ^ 4 := by
      have hnum : (Real.exp (t ^ 2 / 2) - 1) ^ 3 ≤ (t ^ 2) ^ 3 :=
        pow_le_pow_left₀ hexp_sub_nonneg hexp_sub_le 3
      have hden : t ^ 2 ≤ t ^ 2 * Real.exp (t ^ 2 / 2) :=
        le_mul_of_one_le_right (sq_nonneg t) hexp_ge_one
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
      calc (Real.exp (t ^ 2 / 2) - 1) ^ 3 / (t ^ 2 * Real.exp (t ^ 2 / 2))
          ≤ (t ^ 2) ^ 3 / (t ^ 2 * Real.exp (t ^ 2 / 2)) := by gcongr
        _ ≤ (t ^ 2) ^ 3 / t ^ 2 := div_le_div_of_nonneg_left (by positivity) ht2_pos hden
        _ = t ^ 4 := by field_simp
    have hplb_le : potentialLowerBound t ≤ t ^ 2 := by
      rw [potentialLowerBound_def]
      calc Real.sqrt ((Real.exp (t ^ 2 / 2) - 1) ^ 3 / (t ^ 2 * Real.exp (t ^ 2 / 2)))
          ≤ Real.sqrt (t ^ 4) := Real.sqrt_le_sqrt hquot_le
        _ = Real.sqrt ((t ^ 2) ^ 2) := by ring_nf
        _ = t ^ 2 := Real.sqrt_sq (sq_nonneg t)
    rw [abs_mul, abs_inv, abs_of_nonneg (potentialLowerBound_nonneg t)]
    rw [inv_mul_le_iff₀ (abs_pos.mpr ht0), ← sq, sq_abs]
    exact hplb_le

/-- Closed-form derivative of `potentialLowerBound` valid at all `x : ℝ` (evaluating to `0` at
`x = 0` via `Real.sign 0 = 0`). -/
theorem hasDerivAt_potentialLowerBound (x : ℝ) :
    HasDerivAt potentialLowerBound
      ((Real.sign x / x ^ 2) * Real.sqrt ((Real.exp (x ^ 2 / 2) - 1) / Real.exp (x ^ 2 / 2)) *
        (Real.exp (x ^ 2 / 2) * (x ^ 2 - 1) + x ^ 2 / 2 + 1)) x := by
  by_cases hx : x = 0
  · subst hx; simpa using hasDerivAt_potentialLowerBound_zero
  · exact hasDerivAt_potentialLowerBound_of_ne_zero hx

/-- `deriv` formula for `potentialLowerBound` at every `x : ℝ`. -/
theorem deriv_potentialLowerBound (x : ℝ) :
    deriv potentialLowerBound x =
      (Real.sign x / x ^ 2) * Real.sqrt ((Real.exp (x ^ 2 / 2) - 1) / Real.exp (x ^ 2 / 2)) *
        (Real.exp (x ^ 2 / 2) * (x ^ 2 - 1) + x ^ 2 / 2 + 1) :=
  (hasDerivAt_potentialLowerBound x).deriv

/-- `potentialLowerBound` is differentiable everywhere on `ℝ`. -/
theorem differentiable_potentialLowerBound : Differentiable ℝ potentialLowerBound :=
  fun x ↦ (hasDerivAt_potentialLowerBound x).differentiableAt

/-- `potentialLowerBound` is continuous on `ℝ`. -/
theorem continuous_potentialLowerBound : Continuous potentialLowerBound :=
  differentiable_potentialLowerBound.continuous

lemma exp_mul_two_mul_sub_one_add_pos {y : ℝ} (hy : 0 < y) :
    0 < Real.exp y * (2 * y - 1) + y + 1 := by
  set f : ℝ → ℝ := fun t ↦ Real.exp t * (2 * t - 1) + t + 1
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (Real.exp t * (2 * t + 1) + 1) t := by
    intro t
    have h1 := (Real.hasDerivAt_exp t).mul (((hasDerivAt_id t).const_mul 2).sub_const 1)
    exact ((h1.add (hasDerivAt_id t)).add_const 1).congr_deriv (by simp only [id]; ring)
  have hmono : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf_deriv t).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := ht
    positivity
  have h0 : f 0 = 0 := by simp [f]
  linarith [hmono self_mem_Ici hy.le hy]

/-- `deriv potentialLowerBound x` is strictly positive for `x > 0`. -/
theorem deriv_potentialLowerBound_pos {x : ℝ} (hx : 0 < x) :
    0 < deriv potentialLowerBound x := by
  rw [deriv_potentialLowerBound, Real.sign_of_pos hx]
  have hy : 0 < x ^ 2 / 2 := by positivity
  have hey : 0 < Real.exp (x ^ 2 / 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)
  have hf : 0 < Real.exp (x ^ 2 / 2) * (x ^ 2 - 1) + x ^ 2 / 2 + 1 := by
    convert exp_mul_two_mul_sub_one_add_pos hy using 1; ring
  positivity

private lemma strictMonoOn_deriv_potentialLowerBound_Ioi :
    StrictMonoOn (deriv potentialLowerBound) (Ioi 0) := by
  set g : ℝ → ℝ := fun y ↦
    (1 / (2 * y)) * Real.sqrt (1 - Real.exp (-y)) * (Real.exp y * (2 * y - 1) + y + 1)
  set M : ℝ → ℝ := fun y ↦
    (4 * y ^ 2 - 2 * y + 2) * Real.exp y + (y ^ 2 + y + 2) * Real.exp (-y) - 2 * y ^ 2 + y - 4
  set M1 : ℝ → ℝ := fun y ↦
    (4 * y ^ 2 + 6 * y) * Real.exp y + (-y ^ 2 + y - 1) * Real.exp (-y) - 4 * y + 1
  have hM1_deriv : ∀ y : ℝ, HasDerivAt M1
      ((4 * y ^ 2 + 14 * y + 6) * Real.exp y + (y ^ 2 - 3 * y + 2) * Real.exp (-y) - 4) y := by
    intro y
    have hp1 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2 + 6 * t) (8 * y + 6) y :=
      (((hasDerivAt_pow 2 y).const_mul 4).add
        ((hasDerivAt_id y).const_mul 6)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun t : ℝ ↦ (4 * t ^ 2 + 6 * t) * Real.exp t)
        ((8 * y + 6) * Real.exp y + (4 * y ^ 2 + 6 * y) * Real.exp y) y :=
      hp1.mul (Real.hasDerivAt_exp y)
    have hp2 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 + t - 1) (-2 * y + 1) y :=
      ((((hasDerivAt_pow 2 y).neg).add (hasDerivAt_id y)).sub_const 1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ (-t ^ 2 + t - 1) * Real.exp (-t))
        ((-2 * y + 1) * Real.exp (-y) + (-y ^ 2 + y - 1) * (-Real.exp (-y))) y :=
      hp2.mul (hasDerivAt_exp_neg y)
    have h3 : HasDerivAt (fun t : ℝ ↦ -4 * t + 1) (-4) y := by
      simpa using ((hasDerivAt_id y).const_mul (-4)).add_const 1
    have hsum12 := h1.add h2
    have hsum := hsum12.add h3
    have hfn :
        (fun t : ℝ ↦
          ((4 * t ^ 2 + 6 * t) * Real.exp t + (-t ^ 2 + t - 1) * Real.exp (-t)) +
            (-4 * t + 1)) = M1 := by
      funext t; simp only [M1]; ring
    change HasDerivAt
      (fun t : ℝ ↦
        ((4 * t ^ 2 + 6 * t) * Real.exp t + (-t ^ 2 + t - 1) * Real.exp (-t)) +
          (-4 * t + 1)) _ y at hsum
    rw [hfn] at hsum
    exact hsum.congr_deriv (by ring)
  have hM1_pos : ∀ y > 0, 0 < M1 y := by
    have hmono : StrictMonoOn M1 (Ici 0) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
        (fun y _ ↦ (hM1_deriv y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hM1_deriv y).hasDerivWithinAt) ?_
      intro y hy
      rw [interior_Ici] at hy
      have hy_pos : 0 < y := hy
      have hexp1 : 1 ≤ Real.exp y := Real.one_le_exp hy_pos.le
      have hexp2 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hexp2_pos : 0 < Real.exp (-y) := Real.exp_pos (-y)
      have hquad1 : 6 ≤ (4 * y ^ 2 + 14 * y + 6) * Real.exp y := by
        have : 6 ≤ 4 * y ^ 2 + 14 * y + 6 := by nlinarith
        nlinarith
      have hquad2 : -(1 / 4) ≤ (y ^ 2 - 3 * y + 2) * Real.exp (-y) := by
        have hsq : -(1 / 4) ≤ y ^ 2 - 3 * y + 2 := by nlinarith [sq_nonneg (y - 3 / 2)]
        by_cases hsign : 0 ≤ y ^ 2 - 3 * y + 2
        · linarith [mul_nonneg hsign hexp2_pos.le]
        · nlinarith
      linarith
    intro y hy
    have h0 : M1 0 = 0 := by simp [M1]
    linarith [hmono self_mem_Ici hy.le hy]
  have hM_deriv : ∀ y : ℝ, HasDerivAt M (M1 y) y := by
    intro y
    have hp1 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2 - 2 * t + 2) (8 * y - 2) y :=
      ((((hasDerivAt_pow 2 y).const_mul 4).sub
        ((hasDerivAt_id y).const_mul 2)).add_const 2).congr_deriv (by ring)
    have h1 : HasDerivAt (fun t : ℝ ↦ (4 * t ^ 2 - 2 * t + 2) * Real.exp t)
        ((8 * y - 2) * Real.exp y + (4 * y ^ 2 - 2 * y + 2) * Real.exp y) y :=
      hp1.mul (Real.hasDerivAt_exp y)
    have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + t + 2) (2 * y + 1) y :=
      (((hasDerivAt_pow 2 y).add (hasDerivAt_id y)).add_const 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + t + 2) * Real.exp (-t))
        ((2 * y + 1) * Real.exp (-y) + (y ^ 2 + y + 2) * (-Real.exp (-y))) y :=
      hp2.mul (hasDerivAt_exp_neg y)
    have h3 : HasDerivAt (fun t : ℝ ↦ -2 * t ^ 2 + t - 4) (-4 * y + 1) y :=
      ((((hasDerivAt_pow 2 y).const_mul (-2)).add (hasDerivAt_id y)).sub_const 4).congr_deriv
        (by ring)
    have hsum12 := h1.add h2
    have hsum := hsum12.add h3
    have hfn :
        (fun t : ℝ ↦
          ((4 * t ^ 2 - 2 * t + 2) * Real.exp t + (t ^ 2 + t + 2) * Real.exp (-t)) +
            (-2 * t ^ 2 + t - 4)) = M := by
      funext t; simp only [M]; ring
    change HasDerivAt
      (fun t : ℝ ↦
        ((4 * t ^ 2 - 2 * t + 2) * Real.exp t + (t ^ 2 + t + 2) * Real.exp (-t)) +
          (-2 * t ^ 2 + t - 4)) _ y at hsum
    rw [hfn] at hsum
    exact hsum.congr_deriv (by simp only [M1]; ring)
  have hM_pos : ∀ y > 0, 0 < M y := by
    have hmono : StrictMonoOn M (Ici 0) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
        (fun y _ ↦ (hM_deriv y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hM_deriv y).hasDerivWithinAt) ?_
      intro y hy
      rw [interior_Ici] at hy
      exact hM1_pos y hy
    intro y hy
    have h0 : M 0 = 0 := by simp [M]; norm_num
    linarith [hmono self_mem_Ici hy.le hy]
  have hg_deriv : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivAt g (M y / (4 * y ^ 2 * Real.sqrt (1 - Real.exp (-y)))) y := by
    intro y hy
    have hy_pos : 0 < y := hy
    have hr_pos : 0 < 1 - Real.exp (-y) := by rw [sub_pos, Real.exp_lt_one_iff]; linarith
    set A : ℝ → ℝ := fun t ↦ Real.sqrt (1 - Real.exp (-t))
    set B : ℝ → ℝ := fun t ↦ (Real.exp t * (2 * t - 1) + t + 1) / (2 * t)
    have hA : HasDerivAt A (Real.exp (-y) / (2 * A y)) y := by
      have hin : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-y)) y := by
        simpa using (hasDerivAt_exp_neg y).const_sub 1
      exact (hin.sqrt hr_pos.ne').congr_deriv (by simp only [A])
    have hB : HasDerivAt B ((Real.exp y * (4 * y ^ 2 - 2 * y + 2) - 2) / (4 * y ^ 2)) y := by
      have hnum : HasDerivAt (fun t : ℝ ↦ Real.exp t * (2 * t - 1) + t + 1)
          (Real.exp y * (2 * y + 1) + 1) y := by
        have h1 := (Real.hasDerivAt_exp y).mul (((hasDerivAt_id y).const_mul 2).sub_const 1)
        exact ((h1.add (hasDerivAt_id y)).add_const 1).congr_deriv (by simp only [id]; ring)
      have hden : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 y := by
        simpa using (hasDerivAt_id y).const_mul 2
      exact (hnum.div hden (by positivity)).congr_deriv (by ring)
    have hg_eq : g = fun t ↦ A t * B t := by funext t; simp only [g, A, B]; ring
    rw [hg_eq]
    refine (hA.mul hB).congr_deriv ?_
    have hA_ne : A y ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    have hA_sq : A y ^ 2 = 1 - Real.exp (-y) := Real.sq_sqrt hr_pos.le
    have hexp_prod : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    have hAy_def : Real.sqrt (1 - Real.exp (-y)) = A y := rfl
    simp only [B, M, hAy_def]
    have h1 : Real.exp (-y) * (Real.exp y * (2 * y - 1) + y + 1) =
        (2 * y - 1) + (y + 1) * Real.exp (-y) := by
      calc Real.exp (-y) * (Real.exp y * (2 * y - 1) + y + 1)
          = (Real.exp (-y) * Real.exp y) * (2 * y - 1) + (y + 1) * Real.exp (-y) := by ring
        _ = (2 * y - 1) + (y + 1) * Real.exp (-y) := by rw [hexp_prod, one_mul]
    have h2 : (1 - Real.exp (-y)) * (Real.exp y * (4 * y ^ 2 - 2 * y + 2) - 2) =
        (4 * y ^ 2 - 2 * y + 2) * Real.exp y + 2 * Real.exp (-y) - (4 * y ^ 2 - 2 * y + 4) := by
      calc (1 - Real.exp (-y)) * (Real.exp y * (4 * y ^ 2 - 2 * y + 2) - 2)
          = (4 * y ^ 2 - 2 * y + 2) * Real.exp y -
              (Real.exp (-y) * Real.exp y) * (4 * y ^ 2 - 2 * y + 2) + 2 * Real.exp (-y) - 2 := by
            ring
        _ = (4 * y ^ 2 - 2 * y + 2) * Real.exp y + 2 * Real.exp (-y) -
              (4 * y ^ 2 - 2 * y + 4) := by
            rw [hexp_prod, one_mul]; ring
    have hnum_eq :
        Real.exp (-y) / (2 * A y) * ((Real.exp y * (2 * y - 1) + y + 1) / (2 * y)) +
          A y * ((Real.exp y * (4 * y ^ 2 - 2 * y + 2) - 2) / (4 * y ^ 2)) =
        (y * Real.exp (-y) * (Real.exp y * (2 * y - 1) + y + 1) +
            A y ^ 2 * (Real.exp y * (4 * y ^ 2 - 2 * y + 2) - 2)) / (4 * y ^ 2 * A y) := by
      field_simp; ring
    rw [hnum_eq, hA_sq]
    congr 1
    calc y * Real.exp (-y) * (Real.exp y * (2 * y - 1) + y + 1) +
          (1 - Real.exp (-y)) * (Real.exp y * (4 * y ^ 2 - 2 * y + 2) - 2)
        = y * (Real.exp (-y) * (Real.exp y * (2 * y - 1) + y + 1)) +
            (1 - Real.exp (-y)) * (Real.exp y * (4 * y ^ 2 - 2 * y + 2) - 2) := by ring
      _ = y * ((2 * y - 1) + (y + 1) * Real.exp (-y)) +
            ((4 * y ^ 2 - 2 * y + 2) * Real.exp y + 2 * Real.exp (-y) -
              (4 * y ^ 2 - 2 * y + 4)) := by rw [h1, h2]
      _ = (4 * y ^ 2 - 2 * y + 2) * Real.exp y + (y ^ 2 + y + 2) * Real.exp (-y) -
            2 * y ^ 2 + y - 4 := by ring
  have hg_mono : StrictMonoOn g (Ioi 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
      (fun y hy ↦ (hg_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hg_deriv y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    rw [interior_Ioi] at hy
    have hy_pos : 0 < y := hy
    have hMp : 0 < M y := hM_pos y hy_pos
    have hr_pos : 0 < 1 - Real.exp (-y) := by rw [sub_pos, Real.exp_lt_one_iff]; linarith
    positivity
  intro x₁ hx₁ x₂ hx₂ hlt
  have hx₁_pos : 0 < x₁ := hx₁
  have hx₂_pos : 0 < x₂ := hx₂
  have hy_lt : x₁ ^ 2 / 2 < x₂ ^ 2 / 2 := by nlinarith
  have hd_eq : ∀ x > 0, deriv potentialLowerBound x = g (x ^ 2 / 2) := by
    intro x hx
    rw [deriv_potentialLowerBound, Real.sign_of_pos hx]
    simp only [g]
    have hsqrt : Real.sqrt ((Real.exp (x ^ 2 / 2) - 1) / Real.exp (x ^ 2 / 2)) =
        Real.sqrt (1 - Real.exp (-(x ^ 2 / 2))) := by
      congr 1; rw [Real.exp_neg]; field_simp
    rw [hsqrt]
    field_simp
  rw [hd_eq x₁ hx₁_pos, hd_eq x₂ hx₂_pos]
  exact hg_mono (show 0 < x₁ ^ 2 / 2 by positivity) (show 0 < x₂ ^ 2 / 2 by positivity) hy_lt

/-- `deriv potentialLowerBound` is strictly increasing on the entire real line. -/
theorem strictMono_deriv_potentialLowerBound : StrictMono (deriv potentialLowerBound) := by
  have hodd : ∀ x : ℝ, deriv potentialLowerBound (-x) = -deriv potentialLowerBound x := by
    intro x; simp only [deriv_potentialLowerBound, Real.sign_neg, neg_sq]; ring
  have hzero : deriv potentialLowerBound 0 = 0 := by simp [deriv_potentialLowerBound]
  intro a b hab
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
    · have h := strictMonoOn_deriv_potentialLowerBound_Ioi
        (neg_pos.mpr hb_neg) (neg_pos.mpr ha_neg) (by linarith)
      rw [hodd, hodd] at h; linarith
    · have h := deriv_potentialLowerBound_pos (neg_pos.mpr ha_neg)
      rw [hodd] at h; rw [hzero]; linarith
    · have ha' : deriv potentialLowerBound a < 0 := by
        have h := deriv_potentialLowerBound_pos (neg_pos.mpr ha_neg)
        rw [hodd] at h; linarith
      linarith [deriv_potentialLowerBound_pos hb_pos]
  · rw [hzero]; exact deriv_potentialLowerBound_pos hab
  · exact strictMonoOn_deriv_potentialLowerBound_Ioi ha_pos (ha_pos.trans hab) hab

/-- `potentialLowerBound` is strictly convex on `ℝ`. -/
theorem strictConvexOn_potentialLowerBound :
    StrictConvexOn ℝ univ potentialLowerBound :=
  strictMono_deriv_potentialLowerBound.strictConvexOn_univ_of_deriv continuous_potentialLowerBound

/-- `potentialLowerBound` is convex on `ℝ`. -/
theorem convexOn_potentialLowerBound : ConvexOn ℝ univ potentialLowerBound :=
  strictConvexOn_potentialLowerBound.convexOn

/-- `potentialLowerBound` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_potentialLowerBound_Ici :
    StrictMonoOn potentialLowerBound (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_potentialLowerBound.continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  exact deriv_potentialLowerBound_pos hx

/-- Every tangent line to `potentialLowerBound` is a global lower bound on `ℝ`. -/
theorem potentialLowerBound_tangent_le (ξ x : ℝ) :
    potentialLowerBound ξ + deriv potentialLowerBound ξ * (x - ξ) ≤
      potentialLowerBound x := by
  rcases lt_trichotomy ξ x with hlt | rfl | hgt
  · have h := convexOn_potentialLowerBound.deriv_le_slope (mem_univ ξ) (mem_univ x) hlt
      (differentiable_potentialLowerBound ξ)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at h; linarith
  · simp
  · have h := convexOn_potentialLowerBound.slope_le_deriv (mem_univ x) (mem_univ ξ) hgt
      (differentiable_potentialLowerBound ξ)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at h; linarith


end Papers.arxiv_2502_16019
