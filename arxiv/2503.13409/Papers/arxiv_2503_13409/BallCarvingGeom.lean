module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Guillaume Lagarde, "A
   $(1+ε)$-Approximation for Ultrametric Embedding in Subquadratic Time", arXiv:2503.13409,
   https://arxiv.org/abs/2503.13409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.LocalitySensitiveHash.PStable
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real

import CslibFrontier.Foundations.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Geometric and Concentration Primitives for Ball-Carving LSH

This module provides the self-contained probabilistic and Euclidean geometric inequalities used to
analyze the Andoni–Indyk (FOCS 2006) ball-carving LSH family in `BallCarvingLSH`:

1. Exponential lower and upper tail bounds for $\chi^2_t$ random variables (`chiSq_lower_tail`,
   `chiSq_upper_tail`) via the exact Gaussian quadratic moment generating function.
2. Elementary two-ball intersection volume ratio bounds in $\mathbb{R}^t$
   (`volume_real_ball_inter_ball_le`, `volume_real_ball_inter_ball_ge`) via the parallelogram law,
   Householder reflection, and an inscribed orthogonal cylinder.
3. Measure-preserving periodic wrapping (`torusWrap`, `measurePreserving_torusWrap_sub`) on the
   shifted $4w$-torus.

## Main results

* `Papers.arxiv_2503_13409.chiSq_lower_tail`, `chiSq_upper_tail`: $\chi^2_t$ exponential tails.
* `Papers.arxiv_2503_13409.volume_real_ball_inter_ball_le`, `volume_real_ball_inter_ball_ge`:
  upper and lower bounds on two-ball overlap volume in `EuclideanSpace ℝ (Fin t)`.
* `Papers.arxiv_2503_13409.measurePreserving_torusWrap_sub`: shift-wrapping preserves uniform
  measure.
-/

public section

namespace Papers.arxiv_2503_13409

open Cslib.Probability MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

/-! ### Elementary $\chi^2_t$ Exponential Concentration -/

/-- Exact `lintegral` Gaussian quadratic moment generating function: for every `a > -1/2`,
`∫⁻ x, ofReal (exp (-a * x ^ 2)) ∂(gaussianReal 0 1) = ofReal ((√(1 + 2 * a))⁻¹)`. -/
private theorem lintegral_exp_neg_mul_sq_gaussianReal {a : ℝ} (ha : -(1 / 2 : ℝ) < a) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-a * x ^ 2)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal ((Real.sqrt (1 + 2 * a))⁻¹) := by
  have h12a : 0 < 1 + 2 * a := by linarith
  have hb : 0 < (1 + 2 * a) / 2 := by linarith
  have hm_f : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-a * x ^ 2))) := by fun_prop
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hm_f]
  have hcongr : ∀ x : ℝ,
      gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (-a * x ^ 2)) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 + 2 * a) / 2) * x ^ 2)) := by
    intro x
    rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
    congr 1
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [Pi.mul_apply, hcongr]
  have hint : Integrable (fun x : ℝ ↦
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 + 2 * a) / 2) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le),
    integral_const_mul, integral_gaussian ((1 + 2 * a) / 2)]
  congr 1
  have hsqrt : Real.sqrt (Real.pi / ((1 + 2 * a) / 2)) =
      Real.sqrt (2 * Real.pi) * (Real.sqrt (1 + 2 * a))⁻¹ := by
    rw [div_div_eq_mul_div, mul_comm Real.pi 2, Real.sqrt_div (by positivity), div_eq_mul_inv]
  rw [hsqrt, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]

/-- **Lower tail of $\chi^2_t$**: for `t ≥ 1` and `0 < β < 1`,
`Pr[(∑ j, Z_j^2) / t ≤ β] ≤ (√(β * exp (1 - β))) ^ t`. -/
theorem chiSq_lower_tail {t : ℕ} (ht : 0 < t) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (Measure.pi fun _ : Fin t ↦ gaussianReal 0 1).real
        {z : Fin t → ℝ | (∑ j : Fin t, (z j) ^ 2) / (t : ℝ) ≤ β} ≤
      (Real.sqrt (β * Real.exp (1 - β))) ^ t := by
  set μ := Measure.pi fun _ : Fin t ↦ gaussianReal 0 1
  set a : ℝ := (1 - β) / (2 * β)
  have ha : 0 < a := div_pos (by linarith) (by positivity)
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  set f : (Fin t → ℝ) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (Real.exp (-a * ∑ j : Fin t, (z j) ^ 2))
  have hf_eq : f = fun z ↦ ∏ j : Fin t, ENNReal.ofReal (Real.exp (-a * (z j) ^ 2)) := by
    funext z
    simp only [f, Finset.mul_sum, Real.exp_sum]
    rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ (Real.exp_pos _).le)]
  have hfm : Measurable f := by
    rw [hf_eq]
    refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
    exact ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_pi_apply j).pow_const 2)))
  have hlint : ∫⁻ z, f z ∂μ = ENNReal.ofReal ((Real.sqrt (1 + 2 * a))⁻¹) ^ t := by
    have hm1 : ∀ _j : Fin t, Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-a * x ^ 2))) :=
      fun _ ↦ by fun_prop
    rw [hf_eq, MeasureTheory.lintegral_fintype_prod_eq_prod hm1]
    simp_rw [lintegral_exp_neg_mul_sq_gaussianReal (by linarith : -(1 / 2 : ℝ) < a)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsub : {z : Fin t → ℝ | (∑ j : Fin t, (z j) ^ 2) / (t : ℝ) ≤ β} ⊆
      {z : Fin t → ℝ | ENNReal.ofReal (Real.exp (-a * (β * t))) ≤ f z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, f] at hz ⊢
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hsum : ∑ j : Fin t, (z j) ^ 2 ≤ β * t := (div_le_iff₀ htR).mp hz
    nlinarith
  have hmarkov := mul_meas_ge_le_lintegral (μ := μ) hfm (ENNReal.ofReal (Real.exp (-a * (β * t))))
  have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-a * (β * t))) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hmeas_le : μ {z : Fin t → ℝ | (∑ j : Fin t, (z j) ^ 2) / (t : ℝ) ≤ β} ≤
      ENNReal.ofReal ((Real.sqrt (1 + 2 * a))⁻¹) ^ t /
        ENNReal.ofReal (Real.exp (-a * (β * t))) := by
    refine (measure_mono hsub).trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc_pos.ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hmarkov.trans hlint.le
  have h12a : 1 + 2 * a = β⁻¹ := by
    dsimp only [a]; field_simp [hβ0.ne']; ring
  have hbase : (Real.sqrt (1 + 2 * a))⁻¹ ^ t / Real.exp (-a * (β * t)) =
      (Real.sqrt (β * Real.exp (1 - β))) ^ t := by
    rw [h12a, Real.sqrt_inv, inv_inv, div_eq_mul_inv, ← Real.exp_neg]
    have hexp : Real.exp (-(-a * (β * (t : ℝ)))) = (Real.sqrt (Real.exp (1 - β))) ^ t := by
      have haβ : -(-a * (β * (t : ℝ))) = (t : ℝ) * ((1 - β) / 2) := by
        dsimp only [a]; field_simp [hβ0.ne']
      rw [haβ, Real.exp_nat_mul]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
      congr 1; ring
    rw [hexp, ← mul_pow, ← Real.sqrt_mul hβ0.le]
  rw [measureReal_def, ← hbase]
  refine (ENNReal.toReal_mono ?_ hmeas_le).trans_eq ?_
  · exact ENNReal.div_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hc_pos.ne'
  · rw [ENNReal.toReal_div, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- **Upper tail of $\chi^2_t$**: for `t ≥ 1` and `α > 1`,
`Pr[α ≤ (∑ j, Z_j^2) / t] ≤ (√(α * exp (1 - α))) ^ t`. -/
theorem chiSq_upper_tail {t : ℕ} (ht : 0 < t) {α : ℝ} (hα : 1 < α) :
    (Measure.pi fun _ : Fin t ↦ gaussianReal 0 1).real
        {z : Fin t → ℝ | α ≤ (∑ j : Fin t, (z j) ^ 2) / (t : ℝ)} ≤
      (Real.sqrt (α * Real.exp (1 - α))) ^ t := by
  set μ := Measure.pi fun _ : Fin t ↦ gaussianReal 0 1
  set s : ℝ := (α - 1) / (2 * α)
  have hα0 : 0 < α := by linarith
  have hs0 : 0 < s := div_pos (by linarith) (by positivity)
  have hs_lt : s < 1 / 2 := by
    dsimp only [s]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  set f : (Fin t → ℝ) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (Real.exp (s * ∑ j : Fin t, (z j) ^ 2))
  have hf_eq : f = fun z ↦ ∏ j : Fin t, ENNReal.ofReal (Real.exp (-(-s) * (z j) ^ 2)) := by
    funext z
    simp only [f, neg_neg, Finset.mul_sum, Real.exp_sum]
    rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ (Real.exp_pos _).le)]
  have hfm : Measurable f := by
    rw [hf_eq]
    refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
    exact ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_pi_apply j).pow_const 2)))
  have hlint : ∫⁻ z, f z ∂μ = ENNReal.ofReal ((Real.sqrt (1 + 2 * (-s)))⁻¹) ^ t := by
    have hm1 : ∀ _j : Fin t, Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(-s) * x ^ 2))) :=
      fun _ ↦ by fun_prop
    rw [hf_eq, MeasureTheory.lintegral_fintype_prod_eq_prod hm1]
    simp_rw [lintegral_exp_neg_mul_sq_gaussianReal (by linarith : -(1 / 2 : ℝ) < -s)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsub : {z : Fin t → ℝ | α ≤ (∑ j : Fin t, (z j) ^ 2) / (t : ℝ)} ⊆
      {z : Fin t → ℝ | ENNReal.ofReal (Real.exp (s * (α * t))) ≤ f z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, f] at hz ⊢
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hsum : α * t ≤ ∑ j : Fin t, (z j) ^ 2 := (le_div_iff₀ htR).mp hz
    nlinarith
  have hmarkov := mul_meas_ge_le_lintegral (μ := μ) hfm (ENNReal.ofReal (Real.exp (s * (α * t))))
  have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (s * (α * t))) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hmeas_le : μ {z : Fin t → ℝ | α ≤ (∑ j : Fin t, (z j) ^ 2) / (t : ℝ)} ≤
      ENNReal.ofReal ((Real.sqrt (1 + 2 * (-s)))⁻¹) ^ t /
        ENNReal.ofReal (Real.exp (s * (α * t))) := by
    refine (measure_mono hsub).trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc_pos.ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hmarkov.trans hlint.le
  have h12s : 1 + 2 * (-s) = α⁻¹ := by
    dsimp only [s]; field_simp [hα0.ne']; ring
  have hbase : (Real.sqrt (1 + 2 * (-s)))⁻¹ ^ t / Real.exp (s * (α * t)) =
      (Real.sqrt (α * Real.exp (1 - α))) ^ t := by
    rw [h12s, Real.sqrt_inv, inv_inv, div_eq_mul_inv, ← Real.exp_neg]
    have hexp : Real.exp (-(s * (α * (t : ℝ)))) = (Real.sqrt (Real.exp (1 - α))) ^ t := by
      have hsα : -(s * (α * (t : ℝ))) = (t : ℝ) * ((1 - α) / 2) := by
        dsimp only [s]; field_simp [hα0.ne']; ring
      rw [hsα, Real.exp_nat_mul]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
      congr 1; ring
    rw [hexp, ← mul_pow, ← Real.sqrt_mul hα0.le]
  rw [measureReal_def, ← hbase]
  refine (ENNReal.toReal_mono ?_ hmeas_le).trans_eq ?_
  · exact ENNReal.div_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hc_pos.ne'
  · rw [ENNReal.toReal_div, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Elementary inequality `(1 - δ) * exp δ ≤ exp (-δ ^ 2 / 2)` for `δ ∈ [0, 1]`. -/
theorem one_sub_mul_exp_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 - δ) * Real.exp δ ≤ Real.exp (-(δ ^ 2 / 2)) := by
  let g : ℝ → ℝ := fun x ↦ (1 - x) * Real.exp (x + x ^ 2 / 2)
  have hderiv : ∀ x : ℝ, HasDerivAt g (-(x ^ 2) * Real.exp (x + x ^ 2 / 2)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun t : ℝ ↦ t + t ^ 2 / 2) (1 + x) x := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
      exact (hasDerivAt_id x).add hp
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.exp (t + t ^ 2 / 2))
        (Real.exp (x + x ^ 2 / 2) * (1 + x)) x := h2.exp
    convert h1.mul h3 using 1
    ring
  have hanti : AntitoneOn g (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ by
        rw [(hderiv x).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (Real.exp_pos _).le)
  have hle : g δ ≤ g 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨hδ0, hδ1⟩ hδ0
  simp only [g, sub_zero, zero_pow two_ne_zero, zero_div, add_zero, Real.exp_zero, mul_one] at hle
  rw [Real.exp_add] at hle
  calc (1 - δ) * Real.exp δ
      = ((1 - δ) * (Real.exp δ * Real.exp (δ ^ 2 / 2))) * Real.exp (-(δ ^ 2 / 2)) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (-(δ ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = Real.exp (-(δ ^ 2 / 2)) := one_mul _

/-- Elementary inequality `exp (-2 * x) ≤ 1 - x` for `0 ≤ x ≤ 1 / 2`. -/
theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h2 : (1 - x) * (1 + 2 * x) ≥ 1 := by nlinarith
  have h3 : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  nlinarith [Real.exp_pos (-2 * x), Real.exp_pos (2 * x)]

/-! ### Two-Ball Intersection Volume Ratio in $\mathbb{R}^t$ -/

/-- Scaling formula for the Lebesgue volume of a ball in `EuclideanSpace ℝ (Fin t)`. -/
theorem volume_real_ball_scale (t : ℕ) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) r) =
      r ^ t * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) 1) := by
  have hb : Metric.ball (0 : EuclideanSpace ℝ (Fin t)) r =
      r • Metric.ball (0 : EuclideanSpace ℝ (Fin t)) 1 := by
    ext y
    simp only [Metric.mem_ball, dist_zero_right, Set.mem_smul_set]
    constructor
    · intro hy
      refine ⟨r⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr, mul_one]
      exact hy
    · rintro ⟨z, hz, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      simpa using mul_lt_mul_of_pos_left hz hr
  rw [hb, Measure.real_def, Measure.addHaar_smul_of_nonneg volume hr.le,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le t),
    ← Measure.real_def]

/-- Householder linear isometry equivalence on `EuclideanSpace ℝ (Fin t)` mapping a given unit
vector `e` to `EuclideanSpace.single 0 1` (for `t ≥ 1`). -/
private noncomputable def householderToZero {t : ℕ} (ht : 0 < t)
    (e : EuclideanSpace ℝ (Fin t)) :
    EuclideanSpace ℝ (Fin t) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin t) := by
  classical
  let e0 : EuclideanSpace ℝ (Fin t) := EuclideanSpace.single ⟨0, ht⟩ (1 : ℝ)
  exact if h : e = e0 then LinearIsometryEquiv.refl ℝ _
  else
    let d : EuclideanSpace ℝ (Fin t) := e - e0
    let u : EuclideanSpace ℝ (Fin t) := ‖d‖⁻¹ • d
    have hd0 : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg d)),
        inv_mul_cancel₀ hd0]
    let f : EuclideanSpace ℝ (Fin t) →ₗ[ℝ] EuclideanSpace ℝ (Fin t) :=
      LinearMap.id - (2 : ℝ) • ((innerSL ℝ u).toLinearMap.smulRight u)
    have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x ↦ by
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        have hfx : f x = x - (2 * ⟪u, x⟫) • u := by
          simp [f, smul_smul]
        rw [hfx, norm_sub_sq_real, norm_smul, hu, mul_one, real_inner_smul_right,
          real_inner_comm x u, Real.norm_eq_abs, sq_abs]
        ring
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    have hinv : ∀ x, f (f x) = x := fun x ↦ by
      have hfx : ∀ y, f y = y - (2 * ⟪u, y⟫) • u := fun y ↦ by simp [f, smul_smul]
      rw [hfx, hfx, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
      module
    { toLinearEquiv := LinearEquiv.ofInvolutive f hinv
      norm_map' := hnorm }

/-- `householderToZero` sends the unit vector `e` to `EuclideanSpace.single 0 1`. -/
private theorem householderToZero_apply {t : ℕ} (ht : 0 < t)
    (e : EuclideanSpace ℝ (Fin t)) (he : ‖e‖ = 1) :
    householderToZero ht e e = EuclideanSpace.single ⟨0, ht⟩ (1 : ℝ) := by
  classical
  let e0 : EuclideanSpace ℝ (Fin t) := EuclideanSpace.single ⟨0, ht⟩ (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  dsimp only [householderToZero]
  split_ifs with h
  · exact h
  · change e - (2 : ℝ) • (⟪‖e - e0‖⁻¹ • (e - e0), e⟫ • (‖e - e0‖⁻¹ • (e - e0))) = e0
    have hd0 : ‖e - e0‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have hinner : 2 * ⟪e - e0, e⟫ = ‖e - e0‖ ^ 2 := by
      rw [norm_sub_sq_real, he, he0, inner_sub_left, real_inner_self_eq_norm_sq, he,
        real_inner_comm e0 e]
      ring
    rw [real_inner_smul_left, smul_smul, smul_smul]
    have hcoeff : 2 * (‖e - e0‖⁻¹ * ⟪e - e0, e⟫) * ‖e - e0‖⁻¹ = 1 := by
      have : 2 * (‖e - e0‖⁻¹ * ⟪e - e0, e⟫) * ‖e - e0‖⁻¹ =
          (2 * ⟪e - e0, e⟫) / ‖e - e0‖ ^ 2 := by ring
      rw [this, hinner, div_self (pow_ne_zero 2 hd0)]
    rw [hcoeff, one_smul, sub_sub_cancel]

/-- **Parallelogram upper bound on two-ball intersection volume**:
for `r > 0` and `‖v‖ < 2 * r` in `EuclideanSpace ℝ (Fin t)`,
`volume.real (ball 0 r ∩ ball v r) ≤ (√(1 - (‖v‖ / (2 * r))^2)) ^ t * volume.real (ball 0 r)`. -/
theorem volume_real_ball_inter_ball_le {t : ℕ} {r : ℝ} (hr : 0 < r)
    {v : EuclideanSpace ℝ (Fin t)} (hv : ‖v‖ < 2 * r) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) r ∩ Metric.ball v r) ≤
      (Real.sqrt (1 - (‖v‖ / (2 * r)) ^ 2)) ^ t *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) r) := by
  set u : ℝ := ‖v‖ / (2 * r)
  have hu1 : u < 1 := (div_lt_one (by positivity)).mpr hv
  have hu0 : 0 ≤ u := div_nonneg (norm_nonneg v) (by positivity)
  have h1u : 0 < 1 - u ^ 2 := by nlinarith
  set ρ : ℝ := Real.sqrt (1 - u ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr h1u
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin t)) r ∩ Metric.ball v r ⊆
      Metric.ball ((2 : ℝ)⁻¹ • v) (ρ * r) := by
    intro x ⟨hx0, hxv⟩
    rw [Metric.mem_ball, dist_zero_right] at hx0
    rw [Metric.mem_ball, dist_eq_norm] at hxv ⊢
    have hpar : ‖x - (2 : ℝ)⁻¹ • v‖ ^ 2 + ‖(2 : ℝ)⁻¹ • v‖ ^ 2 =
        (‖x‖ ^ 2 + ‖x - v‖ ^ 2) / 2 := by
      have hadd := norm_add_sq_real (x - (2 : ℝ)⁻¹ • v) ((2 : ℝ)⁻¹ • v)
      have hsub := norm_sub_sq_real (x - (2 : ℝ)⁻¹ • v) ((2 : ℝ)⁻¹ • v)
      have h1 : (x - (2 : ℝ)⁻¹ • v) + (2 : ℝ)⁻¹ • v = x := by module
      have h2 : (x - (2 : ℝ)⁻¹ • v) - (2 : ℝ)⁻¹ • v = x - v := by module
      rw [h1] at hadd
      rw [h2] at hsub
      linarith
    have hnorm_half : ‖(2 : ℝ)⁻¹ • v‖ = u * r := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      dsimp only [u]; field_simp [hr.ne']
    have hsq : ‖x - (2 : ℝ)⁻¹ • v‖ ^ 2 < (ρ * r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1u.le]
      have hx0_sq : ‖x‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg x]
      have hxv_sq : ‖x - v‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg (x - v)]
      rw [hnorm_half] at hpar
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hvol_ball : volume.real (Metric.ball ((2 : ℝ)⁻¹ • v) (ρ * r)) =
      ρ ^ t * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) r) := by
    have htrans : Metric.ball ((2 : ℝ)⁻¹ • v) (ρ * r) =
        (fun y ↦ (2 : ℝ)⁻¹ • v + y) '' (ρ • Metric.ball (0 : EuclideanSpace ℝ (Fin t)) r) := by
      ext y
      simp only [Metric.mem_ball, dist_eq_norm, Set.mem_image, Set.mem_smul_set]
      constructor
      · intro hy
        refine ⟨y - (2 : ℝ)⁻¹ • v, ⟨ρ⁻¹ • (y - (2 : ℝ)⁻¹ • v), ?_, ?_⟩, add_sub_cancel _ _⟩
        · rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le),
            inv_mul_lt_iff₀ hρ_pos]
          exact hy
        · rw [smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_pos.le]
        rw [sub_zero] at hz
        exact mul_lt_mul_of_pos_left hz hρ_pos
    rw [htrans, Measure.real_def, Set.image_add_left, measure_preimage_add,
      Measure.addHaar_smul_of_nonneg volume hρ_pos.le, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ_pos.le t), ← Measure.real_def]
  calc volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) r ∩ Metric.ball v r)
      ≤ volume.real (Metric.ball ((2 : ℝ)⁻¹ • v) (ρ * r)) :=
        measureReal_mono hsub measure_ball_lt_top.ne
    _ = ρ ^ t * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) r) := hvol_ball

/-- Splitting `EuclideanSpace ℝ (Fin (m + 1))` into its first coordinate and tail coordinates
preserves Lebesgue volume. -/
private theorem volume_preserving_splitHead (m : ℕ) :
    MeasurePreserving
      (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (x 0, WithLp.toLp 2 (fun j : Fin m ↦ x j.succ)))
      volume (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin m)))) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (m + 1))
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin m))
  exact (h3.comp h2).comp h1

/-- Unit ball volume ratio bound: `volume.real (ball 0 r)` in `ℝ^(m + 1)` is at most
`2 * r * volume.real (ball 0 r)` in `ℝ^m`. -/
private theorem volume_real_ball_succ_le {m : ℕ} {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r) ≤
      (2 * r) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) := by
  let split := fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
    (x 0, WithLp.toLp 2 (fun j : Fin m ↦ x j.succ))
  let target : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
    Set.Ioo (-r) r ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r
  have hmp := volume_preserving_splitHead m
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r ⊆ split ⁻¹' target := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hsum : (x 0) ^ 2 + ‖WithLp.toLp 2 (fun j : Fin m ↦ x j.succ)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [Real.norm_eq_abs, sq_abs]
    have hx_sq : ‖x‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg x]
    have h0_sq : (x 0) ^ 2 < r ^ 2 := by
      nlinarith [sq_nonneg ‖WithLp.toLp 2 (fun j : Fin m ↦ x j.succ)‖]
    have htail_sq : ‖WithLp.toLp 2 (fun j : Fin m ↦ x j.succ)‖ ^ 2 < r ^ 2 := by
      nlinarith [sq_nonneg (x 0)]
    have habs : |x 0| < r := by
      have : |x 0| ^ 2 < r ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg (x 0)]
    refine ⟨abs_lt.mp habs, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_pow_lt_pow_left₀ 2 hr.le htail_sq
  have hprod_meas : MeasurableSet target := measurableSet_Ioo.prod measurableSet_ball
  have hfin : volume (split ⁻¹' target) ≠ ⊤ := by
    rw [hmp.measure_preimage hprod_meas.nullMeasurableSet, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp [Real.volume_Ioo]) measure_ball_lt_top.ne
  calc volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)
      ≤ volume.real (split ⁻¹' target) := measureReal_mono hsub hfin
    _ = (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin m)))).real target :=
        hmp.measureReal_preimage hprod_meas.nullMeasurableSet
    _ = volume.real (Set.Ioo (-r) r) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) := by
        rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
          ← Measure.real_def]
    _ = (2 * r) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) := by
        rw [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
        ring

/-- **Orthogonal-cylinder lower bound on two-ball intersection volume**:
for `t ≥ 2`, `r > 0`, `0 < u < 1`, and `‖v‖ ≤ 2 * u * r`,
`(1 - u ^ 2) / (12 * t) * (√(1 - u ^ 2)) ^ (t - 1) * volume.real (ball 0 r) ≤
  volume.real (ball 0 r ∩ ball v r)`. -/
theorem volume_real_ball_inter_ball_ge {t : ℕ} (ht : 2 ≤ t) {r u : ℝ} (hr : 0 < r)
    (hu0 : 0 < u) (hu1 : u < 1) {v : EuclideanSpace ℝ (Fin t)} (hv : ‖v‖ ≤ 2 * u * r) :
    ((1 - u ^ 2) / (12 * (t : ℝ))) * (Real.sqrt (1 - u ^ 2)) ^ (t - 1) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) r) ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) r ∩ Metric.ball v r) := by
  have h1u : 0 < 1 - u ^ 2 := by nlinarith
  have ht_ge2R : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  by_cases hv0 : v = 0
  · subst hv0
    rw [Set.inter_self]
    have h1 : (1 - u ^ 2) / (12 * (t : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h2 : (Real.sqrt (1 - u ^ 2)) ^ (t - 1) ≤ 1 :=
      pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by nlinarith))
    have hcoeff : ((1 - u ^ 2) / (12 * (t : ℝ))) * (Real.sqrt (1 - u ^ 2)) ^ (t - 1) ≤ 1 := by
      calc ((1 - u ^ 2) / (12 * (t : ℝ))) * (Real.sqrt (1 - u ^ 2)) ^ (t - 1)
          ≤ 1 * 1 := mul_le_mul h1 h2 (pow_nonneg (Real.sqrt_nonneg _) _) zero_le_one
        _ = 1 := one_mul 1
    exact mul_le_of_le_one_left measureReal_nonneg hcoeff
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  set d : ℝ := ‖v‖
  have hd_pos : 0 < d := norm_pos_iff.mpr hv0
  let e : EuclideanSpace ℝ (Fin (m + 1)) := d⁻¹ • v
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le)]
    exact inv_mul_cancel₀ hd_pos.ne'
  let R := householderToZero (Nat.succ_pos m) e
  let e0 : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  have hRv : R v = d • e0 := by
    have hv_eq : v = d • e := by
      dsimp only [e]
      rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
    conv_lhs => rw [hv_eq]
    rw [map_smul, householderToZero_apply (Nat.succ_pos m) e he]
    rfl
  have hpre : R ⁻¹' (Metric.ball 0 r ∩ Metric.ball (d • e0) r) =
      Metric.ball 0 r ∩ Metric.ball v r := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero,
      R.norm_map, ← hRv, ← map_sub]
  have hvol_rot : volume.real (Metric.ball 0 r ∩ Metric.ball v r) =
      volume.real (Metric.ball 0 r ∩ Metric.ball (d • e0) r) := by
    rw [← hpre]
    exact R.measurePreserving.measureReal_preimage
      (measurableSet_ball.inter measurableSet_ball).nullMeasurableSet
  rw [hvol_rot]
  set δ : ℝ := (1 - u ^ 2) / (6 * ((m + 1 : ℕ) : ℝ))
  have hδ_pos : 0 < δ := div_pos h1u (by positivity)
  have hδ_lt : δ < 1 := by
    dsimp only [δ]; rw [div_lt_one (by positivity)]; nlinarith
  set c_fac : ℝ := 1 - 1 / (2 * ((m + 1 : ℕ) : ℝ))
  have hc_pos : 0 < c_fac := by
    dsimp only [c_fac]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  set r_perp : ℝ := Real.sqrt ((1 - u ^ 2) * c_fac) * r
  let split := fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
    (x 0, WithLp.toLp 2 (fun j : Fin m ↦ x j.succ))
  let cyl : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
    Set.Ioo (d / 2 - δ * r) (d / 2 + δ * r) ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_perp
  have hcyl_sub : split ⁻¹' cyl ⊆ Metric.ball 0 r ∩ Metric.ball (d • e0) r := by
    intro x ⟨hx0, hxt⟩
    rw [Set.mem_Ioo] at hx0
    rw [Metric.mem_ball, dist_zero_right] at hxt
    set s : ℝ := x 0 - d / 2 with hs_def
    have hs_abs : |s| < δ * r :=
      abs_lt.mpr ⟨by linarith [hx0.1, hs_def], by linarith [hx0.2, hs_def]⟩
    have hsum_s : |s| + d / 2 < (u + δ) * r := by
      have : d / 2 ≤ u * r := by linarith
      linarith
    have hstep1 : (|s| + d / 2) ^ 2 < (u + δ) ^ 2 * r ^ 2 := by
      have h1 : (|s| + d / 2) ^ 2 < ((u + δ) * r) ^ 2 :=
        sq_lt_sq' (by linarith [abs_nonneg s, hd_pos, mul_pos (add_pos hu0 hδ_pos) hr]) hsum_s
      rwa [mul_pow] at h1
    have hstep2 : (u + δ) ^ 2 ≤ u ^ 2 + 3 * δ := by nlinarith
    have h3δ : 3 * δ = (1 - u ^ 2) / (2 * ((m + 1 : ℕ) : ℝ)) := by dsimp only [δ]; ring
    have htail_sq : ‖WithLp.toLp 2 (fun j : Fin m ↦ x j.succ)‖ ^ 2 <
        (1 - u ^ 2) * c_fac * r ^ 2 := by
      have h1 : ‖WithLp.toLp 2 (fun j : Fin m ↦ x j.succ)‖ ^ 2 < r_perp ^ 2 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun j : Fin m ↦ x j.succ))]
      rwa [show r_perp ^ 2 = (1 - u ^ 2) * c_fac * r ^ 2 by
        dsimp only [r_perp]; rw [mul_pow, Real.sq_sqrt (mul_pos h1u hc_pos).le]] at h1
    have hsum_bound :
        (|s| + d / 2) ^ 2 + ‖WithLp.toLp 2 (fun j : Fin m ↦ x j.succ)‖ ^ 2 < r ^ 2 := by
      have hcomb : (u ^ 2 + 3 * δ) * r ^ 2 + (1 - u ^ 2) * c_fac * r ^ 2 = r ^ 2 := by
        rw [h3δ]; dsimp only [c_fac]; ring
      have hstep3 : (u + δ) ^ 2 * r ^ 2 ≤ (u ^ 2 + 3 * δ) * r ^ 2 :=
        mul_le_mul_of_nonneg_right hstep2 (sq_nonneg r)
      linarith
    have hd2_pos : 0 < d / 2 := half_pos hd_pos
    constructor
    · rw [Metric.mem_ball, dist_zero_right]
      have hnorm_sq : ‖x‖ ^ 2 = (x 0) ^ 2 + ‖WithLp.toLp 2 (fun j : Fin m ↦ x j.succ)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp [Real.norm_eq_abs, sq_abs]
      have hx0_abs : |x 0| ≤ |s| + d / 2 := by
        calc |x 0| = |s + d / 2| := by simp [s]
          _ ≤ |s| + |d / 2| := abs_add_le _ _
          _ = |s| + d / 2 := by rw [abs_of_pos hd2_pos]
      have hx0_sq : (x 0) ^ 2 ≤ (|s| + d / 2) ^ 2 := by
        rw [← sq_abs (x 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) hx0_abs 2
      exact lt_of_pow_lt_pow_left₀ 2 hr.le (by linarith)
    · rw [Metric.mem_ball, dist_eq_norm]
      have he0_zero : (e0 : Fin (m + 1) → ℝ) 0 = 1 := by simp [e0]
      have he0_succ : ∀ j : Fin m, (e0 : Fin (m + 1) → ℝ) j.succ = 0 := fun j ↦ by
        simp [e0, Fin.succ_ne_zero]
      have hnorm_sq : ‖x - d • e0‖ ^ 2 =
          (x 0 - d) ^ 2 + ‖WithLp.toLp 2 (fun j : Fin m ↦ x j.succ)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp [e0, Real.norm_eq_abs, sq_abs, Fin.succ_ne_zero]
      have hxd_abs : |x 0 - d| ≤ |s| + d / 2 := by
        calc |x 0 - d| = |s - d / 2| := by congr 1; dsimp only [s]; ring
          _ ≤ |s| + |d / 2| := abs_sub _ _
          _ = |s| + d / 2 := by rw [abs_of_pos hd2_pos]
      have hxd_sq : (x 0 - d) ^ 2 ≤ (|s| + d / 2) ^ 2 := by
        rw [← sq_abs (x 0 - d)]
        exact pow_le_pow_left₀ (abs_nonneg _) hxd_abs 2
      exact lt_of_pow_lt_pow_left₀ 2 hr.le (by linarith)
  have hcyl_meas : MeasurableSet cyl := measurableSet_Ioo.prod measurableSet_ball
  have hfin_inter : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r ∩
      Metric.ball (d • e0) r) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.inter_subset_left)
  have hvol_cyl : volume.real (split ⁻¹' cyl) =
      (2 * δ * r) * (Real.sqrt ((1 - u ^ 2) * c_fac)) ^ m *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) := by
    rw [(volume_preserving_splitHead m).measureReal_preimage hcyl_meas.nullMeasurableSet,
      Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
      ← Measure.real_def]
    have hIoo : volume.real (Set.Ioo (d / 2 - δ * r) (d / 2 + δ * r)) = 2 * δ * r := by
      rw [Measure.real_def, Real.volume_Ioo,
        show (d / 2 + δ * r) - (d / 2 - δ * r) = 2 * δ * r by ring,
        ENNReal.toReal_ofReal (by positivity)]
    have hBm : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_perp) =
        (Real.sqrt ((1 - u ^ 2) * c_fac)) ^ m *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) := by
      have hα_pos : 0 < Real.sqrt ((1 - u ^ 2) * c_fac) := Real.sqrt_pos.mpr (mul_pos h1u hc_pos)
      rw [show r_perp = Real.sqrt ((1 - u ^ 2) * c_fac) * r from rfl,
        volume_real_ball_scale m (mul_pos hα_pos hr), volume_real_ball_scale m hr, mul_pow,
        mul_assoc]
    rw [hIoo, hBm]
    ring
  have hbern : (1 / 2 : ℝ) ≤ (Real.sqrt c_fac) ^ m := by
    have hcm : (1 / 2 : ℝ) ≤ c_fac ^ m := by
      have hle2 : -(2 : ℝ) ≤ -(1 / (2 * ((m + 1 : ℕ) : ℝ))) := by
        have : 1 / (2 * ((m + 1 : ℕ) : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
      have h1 : 1 - (m : ℝ) * (1 / (2 * ((m + 1 : ℕ) : ℝ))) ≤ c_fac ^ m := by
        simpa [c_fac, sub_eq_add_neg, mul_neg] using one_add_mul_le_pow hle2 m
      have h2 : (m : ℝ) * (1 / (2 * ((m + 1 : ℕ) : ℝ))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        push_cast; linarith
      exact (by linarith : (1 / 2 : ℝ) ≤ _).trans h1
    have hsq : ((Real.sqrt c_fac) ^ m) ^ 2 = c_fac ^ m := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hc_pos.le]
    nlinarith [pow_nonneg (Real.sqrt_nonneg c_fac) m]
  have hvol_le := volume_real_ball_succ_le (m := m) hr
  have hvol_cyl_le : volume.real (split ⁻¹' cyl) ≤
      volume.real (Metric.ball 0 r ∩ Metric.ball (d • e0) r) :=
    measureReal_mono hcyl_sub hfin_inter
  have hsqrt_split : (Real.sqrt ((1 - u ^ 2) * c_fac)) ^ m =
      (Real.sqrt (1 - u ^ 2)) ^ m * (Real.sqrt c_fac) ^ m := by
    rw [Real.sqrt_mul h1u.le, mul_pow]
  rw [hvol_cyl, hsqrt_split] at hvol_cyl_le
  simp only [Nat.add_sub_cancel]
  calc ((1 - u ^ 2) / (12 * ((m + 1 : ℕ) : ℝ))) * (Real.sqrt (1 - u ^ 2)) ^ m *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)
      ≤ ((1 - u ^ 2) / (12 * ((m + 1 : ℕ) : ℝ))) * (Real.sqrt (1 - u ^ 2)) ^ m *
          ((2 * r) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r)) := by
        gcongr
    _ = ((2 * δ * r) * (Real.sqrt (1 - u ^ 2)) ^ m * (1 / 2)) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) := by
        dsimp only [δ]; ring
    _ ≤ ((2 * δ * r) * (Real.sqrt (1 - u ^ 2)) ^ m * (Real.sqrt c_fac) ^ m) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) := by
        gcongr
    _ = (2 * δ * r) * ((Real.sqrt (1 - u ^ 2)) ^ m * (Real.sqrt c_fac) ^ m) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) := by ring
    _ ≤ volume.real (Metric.ball 0 r ∩ Metric.ball (d • e0) r) := hvol_cyl_le

/-! ### Torus Wrap Measure Preservation -/

/-- Periodic wrap modulo `L` into `[-L/2, L/2)`. -/
noncomputable def torusWrap (L z : ℝ) : ℝ :=
  z - L * (⌊(z + L / 2) / L⌋ : ℝ)

/-- Definitional unfolding of `torusWrap`. -/
theorem torusWrap_eq (L z : ℝ) :
    torusWrap L z = z - L * (⌊(z + L / 2) / L⌋ : ℝ) := by rfl

/-- `torusWrap L z` always lies in `[-L/2, L/2)` when `L > 0`. -/
theorem torusWrap_mem_Ico {L : ℝ} (hL : 0 < L) (z : ℝ) :
    torusWrap L z ∈ Set.Ico (-(L / 2)) (L / 2) := by
  have hlo : (⌊(z + L / 2) / L⌋ : ℝ) ≤ (z + L / 2) / L := Int.floor_le _
  have hhi : (z + L / 2) / L < (⌊(z + L / 2) / L⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : L * (⌊(z + L / 2) / L⌋ : ℝ) ≤ z + L / 2 := (le_div_iff₀' hL).mp hlo
  have h2 : z + L / 2 < L * ((⌊(z + L / 2) / L⌋ : ℝ) + 1) := (div_lt_iff₀' hL).mp hhi
  exact ⟨by rw [torusWrap_eq]; linarith, by rw [torusWrap_eq]; linarith⟩

/-- `torusWrap L` is `L`-periodic when `L > 0`. -/
theorem torusWrap_periodic {L : ℝ} (hL : 0 < L) :
    Function.Periodic (torusWrap L) L := fun z ↦ by
  rw [torusWrap_eq, torusWrap_eq]
  have hdiv : (z + L + L / 2) / L = (z + L / 2) / L + 1 := by field_simp [hL.ne']; ring
  rw [hdiv, Int.floor_add_one]
  push_cast
  ring

/-- `torusWrap L` acts as the identity on `[-L/2, L/2)`. -/
theorem torusWrap_eq_self {L z : ℝ} (hL : 0 < L)
    (hz : z ∈ Set.Ico (-(L / 2)) (L / 2)) :
    torusWrap L z = z := by
  rw [torusWrap_eq]
  have h0 : 0 ≤ (z + L / 2) / L := div_nonneg (by linarith [hz.1]) hL.le
  have h1 : (z + L / 2) / L < 1 := (div_lt_one hL).mpr (by linarith [hz.2])
  have hfl : ⌊(z + L / 2) / L⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h0, h1⟩
  simp [hfl]

/-- `torusWrap L` is measurable. -/
theorem measurable_torusWrap (L : ℝ) : Measurable (torusWrap L) := by
  unfold torusWrap
  exact measurable_id.sub
    (measurable_const.mul
      (measurable_from_top.comp
        (Int.measurable_floor.comp ((measurable_id.add measurable_const).div_const L))))

/-- Shifting by `x` and wrapping modulo `L` carries `uniformInterval L` to the uniform measure on
`[-L/2, L/2)`. -/
theorem measurePreserving_torusWrap_sub {L : ℝ} (hL : 0 < L) (x : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ torusWrap L (x - s))
      (uniformInterval L) ((volume : Measure ℝ)[|Set.Ico (-(L / 2)) (L / 2)]) := by
  have hfm : Measurable (fun s : ℝ ↦ torusWrap L (x - s)) :=
    (measurable_torusWrap L).comp (measurable_const.sub measurable_id)
  refine ⟨hfm, ?_⟩
  have hprob1 : IsProbabilityMeasure (uniformInterval L) := isProbabilityMeasure_uniformInterval hL
  have hprob2 : IsProbabilityMeasure ((volume : Measure ℝ)[|Set.Ico (-(L / 2)) (L / 2)]) :=
    cond_isProbabilityMeasure_of_finite (by simp [Real.volume_Ico]; linarith)
      (by simp [Real.volume_Ico])
  ext A hA
  rw [Measure.map_apply hfm hA]
  have hne1 : uniformInterval L ((fun s ↦ torusWrap L (x - s)) ⁻¹' A) ≠ ⊤ := measure_ne_top _ _
  have hne2 : ((volume : Measure ℝ)[|Set.Ico (-(L / 2)) (L / 2)]) A ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hne1, ← ENNReal.ofReal_toReal hne2]
  congr 1
  change (uniformInterval L).real ((fun s ↦ torusWrap L (x - s)) ⁻¹' A) =
    ((volume : Measure ℝ)[|Set.Ico (-(L / 2)) (L / 2)]).real A
  rw [uniformInterval_real_apply hL]
  conv_rhs =>
    rw [Measure.real_def, cond_apply measurableSet_Ico, Real.volume_Ico,
      show L / 2 - -(L / 2) = L by ring, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hL.le, ← Measure.real_def]
  congr 1
  set I := Set.Ico (-(L / 2)) (L / 2)
  let g : ℝ → ℝ := fun u ↦ (I ∩ A).indicator (fun _ ↦ (1 : ℝ)) (torusWrap L u)
  have hg_per : Function.Periodic g L := fun u ↦ by
    dsimp only [g]; rw [torusWrap_periodic hL u]
  have hlhs_eq : volume.real (Set.Ico 0 L ∩ (fun s ↦ torusWrap L (x - s)) ⁻¹' A) =
      ∫ s in (0 : ℝ)..L, g (x - s) := by
    have hpre_eq : Set.Ico 0 L ∩ (fun s ↦ torusWrap L (x - s)) ⁻¹' A =
        Set.Ico 0 L ∩ (fun s ↦ torusWrap L (x - s)) ⁻¹' (I ∩ A) := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, torusWrap_mem_Ico hL _, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hpre_eq, Measure.real_def, measure_congr (Ico_ae_eq_Ioc.inter .rfl), ← Measure.real_def,
      intervalIntegral.integral_of_le hL.le]
    have hmeas_pre : MeasurableSet ((fun s ↦ torusWrap L (x - s)) ⁻¹' (I ∩ A)) :=
      hfm (measurableSet_Ico.inter hA)
    have hind : (fun s ↦ g (x - s)) =
        ((fun s ↦ torusWrap L (x - s)) ⁻¹' (I ∩ A)).indicator (fun _ ↦ (1 : ℝ)) := by
      funext s
      by_cases h : torusWrap L (x - s) ∈ I ∩ A
      · rw [Set.indicator_of_mem (show s ∈ (fun s ↦ torusWrap L (x - s)) ⁻¹' (I ∩ A) from h)]
        exact Set.indicator_of_mem h (fun _ ↦ (1 : ℝ))
      · rw [Set.indicator_of_notMem (show s ∉ (fun s ↦ torusWrap L (x - s)) ⁻¹' (I ∩ A) from h)]
        exact Set.indicator_of_notMem h (fun _ ↦ (1 : ℝ))
    rw [hind, setIntegral_indicator hmeas_pre, setIntegral_const, smul_eq_mul, mul_one,
      Set.inter_comm]
  have hrhs_eq : volume.real (I ∩ A) = ∫ u in (-(L / 2))..(L / 2), g u := by
    have h1 : volume.real (I ∩ A) =
        ∫ u in (-(L / 2))..(L / 2), (I ∩ A).indicator (fun _ ↦ (1 : ℝ)) u := by
      rw [Measure.real_def, measure_congr (Ico_ae_eq_Ioc.inter .rfl), ← Measure.real_def,
        intervalIntegral.integral_of_le (by linarith),
        setIntegral_indicator (measurableSet_Ico.inter hA), setIntegral_const, smul_eq_mul,
        mul_one, Set.inter_comm]
      rw [Measure.real_def, Measure.real_def]
      congr 1
      have hae : (Set.Ioc (-(L / 2)) (L / 2) ∩ A : Set ℝ) =ᵐ[volume]
          (Set.Ioc (-(L / 2)) (L / 2) ∩ (I ∩ A) : Set ℝ) := by
        filter_upwards [Ico_ae_eq_Ioc (μ := volume) (a := -(L / 2)) (b := L / 2)] with u hu
        simp only [I, Set.mem_inter_iff]
        tauto
      rw [Set.inter_comm A]
      exact measure_congr hae
    rw [h1]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Ico_ae_eq_Ioc (μ := volume) (a := -(L / 2)) (b := L / 2)] with u hu
    intro hu_uIoc
    rw [Set.uIoc_of_le (by linarith)] at hu_uIoc
    have huI : u ∈ I := hu.mpr hu_uIoc
    dsimp only [g]
    rw [torusWrap_eq_self hL huI]
  rw [hlhs_eq, hrhs_eq]
  have hsub_int := intervalIntegral.integral_comp_sub_left (f := g) (a := (0 : ℝ)) (b := L) x
  rw [sub_zero] at hsub_int
  rw [hsub_int]
  have hshift := hg_per.intervalIntegral_add_eq (x - L) (-(L / 2))
  rw [show x - L + L = x by ring, show -(L / 2) + L = L / 2 by ring] at hshift
  exact hshift

/-- The product of uniform probability measures on `[-L/2, L/2)` equals `(L^t)⁻¹ • volume.restrict`
on the box `[-L/2, L/2)^t`. -/
theorem pi_cond_Ico_eq_smul_restrict (t : ℕ) {L : ℝ} (hL : 0 < L) :
    Measure.pi (fun _ : Fin t ↦ (volume : Measure ℝ)[|Set.Ico (-(L / 2)) (L / 2)]) =
      (ENNReal.ofReal L ^ t)⁻¹ •
        (volume : Measure (Fin t → ℝ)).restrict
          (Set.pi Set.univ fun _ : Fin t ↦ Set.Ico (-(L / 2)) (L / 2)) := by
  set I := Set.Ico (-(L / 2)) (L / 2)
  have hprob : ∀ _ : Fin t, IsProbabilityMeasure ((volume : Measure ℝ)[|I]) := fun _ ↦
    cond_isProbabilityMeasure_of_finite (by simp [I, Real.volume_Ico]; linarith)
      (by simp [I, Real.volume_Ico])
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply (MeasurableSet.univ_pi hs),
    ← Set.pi_inter_distrib, MeasureTheory.volume_pi_pi]
  have hLvol : volume I = ENNReal.ofReal L := by
    simp only [I, Real.volume_Ico]
    congr 1; ring
  have hprod : ∏ i : Fin t, ((volume : Measure ℝ)[|I]) (s i) =
      ∏ i : Fin t, ((ENNReal.ofReal L)⁻¹ * volume (s i ∩ I)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [cond_apply measurableSet_Ico, hLvol, Set.inter_comm]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.inv_pow]

/-! ### Single-Layer Shifted $4w$-Lattice Cell Assignment -/

/-- Grid cell index in a single $4w$-periodic ball-carving layer in `ℝ^t`: returns `some k` if `x`
lies in the open ball `B(4w * k + s, w)` of the shifted grid, and `none` otherwise. -/
noncomputable def cellIndex {t : ℕ} (w : ℝ) (s : Fin t → ℝ)
    (x : EuclideanSpace ℝ (Fin t)) : Option (Fin t → ℤ) :=
  let _ := Classical.dec
  if ∑ i : Fin t, (torusWrap (4 * w) (x i - s i)) ^ 2 < w ^ 2 then
    some (fun i ↦ ⌊(x i - s i + 2 * w) / (4 * w)⌋)
  else
    none

/-- Exact characterization of `cellIndex w s x = some k`. -/
private theorem cellIndex_eq_some_iff {t : ℕ} {w : ℝ} (hw : 0 < w) (s : Fin t → ℝ)
    (x : EuclideanSpace ℝ (Fin t)) (k : Fin t → ℤ) :
    cellIndex w s x = some k ↔
      WithLp.toLp 2 (fun i ↦ x i - s i - (4 * w) * (k i : ℝ)) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin t)) w := by
  classical
  unfold cellIndex
  constructor
  · intro h
    split_ifs at h with hlt
    cases h
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 (fun i ↦ x i - s i - (4 * w) *
          (⌊(x i - s i + 2 * w) / (4 * w)⌋ : ℝ))‖ ^ 2 < w ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, torusWrap_eq,
        show (4 * w) / 2 = 2 * w by ring] using hlt
    exact lt_of_pow_lt_pow_left₀ 2 hw.le hsq
  · intro hmem
    rw [Metric.mem_ball, dist_zero_right] at hmem
    have hsq : ∑ i : Fin t, (x i - s i - (4 * w) * (k i : ℝ)) ^ 2 < w ^ 2 := by
      have h1 : ‖WithLp.toLp 2 (fun i ↦ x i - s i - (4 * w) * (k i : ℝ))‖ ^ 2 < w ^ 2 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ x i - s i - (4 * w) * (k i : ℝ)))]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using h1
    have hk_eq : ∀ i : Fin t, ⌊(x i - s i + 2 * w) / (4 * w)⌋ = k i := fun i ↦ by
      have hi_sq : (x i - s i - (4 * w) * (k i : ℝ)) ^ 2 < w ^ 2 :=
        lt_of_le_of_lt
          (Finset.single_le_sum (f := fun j ↦ (x j - s j - (4 * w) * (k j : ℝ)) ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)) hsq
      have hi_abs : |x i - s i - (4 * w) * (k i : ℝ)| < w := by
        have : |x i - s i - (4 * w) * (k i : ℝ)| ^ 2 < w ^ 2 := by rwa [sq_abs]
        nlinarith [abs_nonneg (x i - s i - (4 * w) * (k i : ℝ))]
      have hlo : (k i : ℝ) ≤ (x i - s i + 2 * w) / (4 * w) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [(abs_lt.mp hi_abs).1]
      have hhi : (x i - s i + 2 * w) / (4 * w) < (k i : ℝ) + 1 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [(abs_lt.mp hi_abs).2]
      exact Int.floor_eq_iff.mpr ⟨hlo, hhi⟩
    have hlt : ∑ i : Fin t, (torusWrap (4 * w) (x i - s i)) ^ 2 < w ^ 2 := by
      have : ∀ i : Fin t, torusWrap (4 * w) (x i - s i) = x i - s i - (4 * w) * (k i : ℝ) := by
        intro i
        rw [torusWrap_eq, show (4 * w) / 2 = 2 * w by ring, hk_eq i]
      simpa only [this] using hsq
    simp only [hlt, ↓reduceIte, Option.some.injEq]
    funext i
    exact hk_eq i

/-- Two points `x, y` land in the SAME ball of layer `s` iff the wrapped residual of `x` lies in
`ball 0 w ∩ ball (x - y) w`. -/
theorem cellIndex_same_ball_iff {t : ℕ} {w : ℝ} (hw : 0 < w) (s : Fin t → ℝ)
    (x y : EuclideanSpace ℝ (Fin t)) :
    (∃ k, cellIndex w s x = some k ∧ cellIndex w s y = some k) ↔
      WithLp.toLp 2 (fun i ↦ torusWrap (4 * w) (x i - s i)) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin t)) w ∩ Metric.ball (x - y) w := by
  let z : EuclideanSpace ℝ (Fin t) := WithLp.toLp 2 (fun i ↦ torusWrap (4 * w) (x i - s i))
  let k0 : Fin t → ℤ := fun i ↦ ⌊(x i - s i + 2 * w) / (4 * w)⌋
  have hz_eq : ∀ i, z i = x i - s i - (4 * w) * (k0 i : ℝ) := fun i ↦ by
    simp only [z, k0, torusWrap_eq, show (4 * w) / 2 = 2 * w by ring]
  have hsub_eq : z - (x - y) = WithLp.toLp 2 (fun i ↦ y i - s i - (4 * w) * (k0 i : ℝ)) := by
    ext i
    simp only [PiLp.sub_apply, hz_eq i]
    ring
  have hz_vec : z = WithLp.toLp 2 (fun i ↦ x i - s i - (4 * w) * (k0 i : ℝ)) := by
    ext i; exact hz_eq i
  constructor
  · rintro ⟨k, hkx, hky⟩
    have hk_eq : k = k0 := by
      have h1 : cellIndex w s x = some k0 := by
        classical
        unfold cellIndex at hkx ⊢
        split_ifs at hkx with hlt'
        simp [hlt', k0]
      exact Option.some.inj (hkx.symm.trans h1)
    subst hk_eq
    have hbx := (cellIndex_eq_some_iff hw s x k0).mp hkx
    have hby := (cellIndex_eq_some_iff hw s y k0).mp hky
    refine ⟨?_, ?_⟩
    · change z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin t)) w
      rw [hz_vec]; exact hbx
    · change z ∈ Metric.ball (x - y) w
      rw [Metric.mem_ball, dist_eq_norm, hsub_eq]
      simpa [Metric.mem_ball, dist_zero_right] using hby
  · rintro ⟨hz0, hzy⟩
    refine ⟨k0, (cellIndex_eq_some_iff hw s x k0).mpr ?_,
      (cellIndex_eq_some_iff hw s y k0).mpr ?_⟩
    · rw [← hz_vec]; exact hz0
    · change z ∈ Metric.ball (x - y) w at hzy
      rw [Metric.mem_ball, dist_eq_norm, hsub_eq] at hzy
      simpa [Metric.mem_ball, dist_zero_right] using hzy

/-- Measurability of single-layer capture event `{s | (cellIndex w s x).isSome}`. -/
theorem measurableSet_cellIndex_isSome {t : ℕ} (w : ℝ)
    (x : EuclideanSpace ℝ (Fin t)) :
    MeasurableSet {s : Fin t → ℝ | (cellIndex w s x).isSome} := by
  have heq : {s : Fin t → ℝ | (cellIndex w s x).isSome} =
      {s : Fin t → ℝ | ∑ i : Fin t, (torusWrap (4 * w) (x i - s i)) ^ 2 < w ^ 2} := by
    classical
    ext s; simp [cellIndex]
  rw [heq]
  refine measurableSet_lt ?_ measurable_const
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_torusWrap (4 * w)).comp (measurable_const.sub (measurable_pi_apply i))).pow_const 2

/-- Measurability of single-layer same-ball collision event. -/
theorem measurableSet_cellIndex_same_ball {t : ℕ} {w : ℝ} (hw : 0 < w)
    (x y : EuclideanSpace ℝ (Fin t)) :
    MeasurableSet {s : Fin t → ℝ | ∃ k, cellIndex w s x = some k ∧ cellIndex w s y = some k} := by
  have heq : {s : Fin t → ℝ | ∃ k, cellIndex w s x = some k ∧ cellIndex w s y = some k} =
      (fun s : Fin t → ℝ ↦ WithLp.toLp 2 (fun i ↦ torusWrap (4 * w) (x i - s i))) ⁻¹'
        (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) w ∩ Metric.ball (x - y) w) := by
    ext s; exact cellIndex_same_ball_iff hw s x y
  rw [heq]
  have hm : Measurable (fun s : Fin t → ℝ ↦
      WithLp.toLp 2 (fun i ↦ torusWrap (4 * w) (x i - s i))) :=
    (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun i ↦
        (measurable_torusWrap (4 * w)).comp (measurable_const.sub (measurable_pi_apply i)))
  exact hm (measurableSet_ball.inter measurableSet_ball)

/-- Single-layer shift probability measure `Unif([0, 4w)^t)`. -/
noncomputable def layerMeasure (t : ℕ) (w : ℝ) : Measure (Fin t → ℝ) :=
  Measure.pi fun _ : Fin t ↦ uniformInterval (4 * w)

/-- `layerMeasure t w` is a probability measure whenever `w > 0`. -/
theorem isProbabilityMeasure_layerMeasure (t : ℕ) {w : ℝ} (hw : 0 < w) :
    IsProbabilityMeasure (layerMeasure t w) := by
  have : IsProbabilityMeasure (uniformInterval (4 * w)) :=
    isProbabilityMeasure_uniformInterval (by positivity)
  unfold layerMeasure
  infer_instance

/-- Under `layerMeasure t w`, the wrapped residual of `x - s` maps any measurable subset `E` of
`ball 0 w` to probability `((4 * w) ^ t)⁻¹ * volume.real E`. -/
private theorem layerMeasure_real_torusWrap_mem {t : ℕ} {w : ℝ} (hw : 0 < w)
    (x : EuclideanSpace ℝ (Fin t)) {E : Set (EuclideanSpace ℝ (Fin t))}
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin t)) w) :
    (layerMeasure t w).real
        {s : Fin t → ℝ | WithLp.toLp 2 (fun i ↦ torusWrap (4 * w) (x i - s i)) ∈ E} =
      ((4 * w) ^ t)⁻¹ * volume.real E := by
  have h4w : 0 < 4 * w := by positivity
  set I := Set.Ico (-(4 * w / 2)) (4 * w / 2)
  have hprobI : ∀ _ : Fin t, IsProbabilityMeasure ((volume : Measure ℝ)[|I]) := fun _ ↦
    cond_isProbabilityMeasure_of_finite (by simp [I, Real.volume_Ico]; linarith)
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hmp_pi : MeasurePreserving (fun s : Fin t → ℝ ↦ fun i ↦ torusWrap (4 * w) (x i - s i))
      (layerMeasure t w) (Measure.pi fun _ : Fin t ↦ (volume : Measure ℝ)[|I]) :=
    measurePreserving_pi _ _ fun i ↦ measurePreserving_torusWrap_sub h4w (x i)
  set E' : Set (Fin t → ℝ) := WithLp.toLp 2 ⁻¹' E
  have hE'_meas : MeasurableSet E' := (WithLp.measurable_toLp 2 _) hE_meas
  have hE'_sub : E' ⊆ Set.pi Set.univ fun _ : Fin t ↦ I := by
    intro z hz i _
    have hzb : WithLp.toLp 2 z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin t)) w := hE_sub hz
    rw [Metric.mem_ball, dist_zero_right] at hzb
    have hzi : |z i| < w := by
      have h1 : |z i| ≤ ‖WithLp.toLp 2 z‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 z) i
      exact h1.trans_lt hzb
    refine ⟨?_, ?_⟩
    · have := (abs_lt.mp hzi).1; linarith
    · have := (abs_lt.mp hzi).2; linarith
  have hset : {s : Fin t → ℝ | WithLp.toLp 2 (fun i ↦ torusWrap (4 * w) (x i - s i)) ∈ E} =
      (fun s : Fin t → ℝ ↦ fun i ↦ torusWrap (4 * w) (x i - s i)) ⁻¹' E' := rfl
  rw [hset, hmp_pi.measureReal_preimage hE'_meas.nullMeasurableSet,
    pi_cond_Ico_eq_smul_restrict t h4w, Measure.real_def, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.restrict_apply hE'_meas, Set.inter_eq_left.mpr hE'_sub,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofReal h4w.le]
  congr 1
  rw [← Measure.real_def]
  exact (PiLp.volume_preserving_toLp (Fin t)).measureReal_preimage hE_meas.nullMeasurableSet

/-- Probability that `x` is captured by a single random $4w$-grid layer equals
`volume.real (ball 0 1) / 4^t`. -/
theorem layerMeasure_real_isSome {t : ℕ} {w : ℝ} (hw : 0 < w)
    (x : EuclideanSpace ℝ (Fin t)) :
    (layerMeasure t w).real {s : Fin t → ℝ | (cellIndex w s x).isSome} =
      ((4 : ℝ) ^ t)⁻¹ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) 1) := by
  have heq : {s : Fin t → ℝ | (cellIndex w s x).isSome} =
      {s : Fin t → ℝ | WithLp.toLp 2 (fun i ↦ torusWrap (4 * w) (x i - s i)) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin t)) w} := by
    ext s
    classical
    simp only [Set.mem_ofPred_eq, cellIndex, Metric.mem_ball, dist_zero_right]
    constructor
    · intro h
      split_ifs at h with hlt
      · have hsq : ‖WithLp.toLp 2 (fun i ↦ torusWrap (4 * w) (x i - s i))‖ ^ 2 < w ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simpa [Real.norm_eq_abs, sq_abs] using hlt
        exact lt_of_pow_lt_pow_left₀ 2 hw.le hsq
      · simp at h
    · intro hlt
      have hsq : ∑ i : Fin t, (torusWrap (4 * w) (x i - s i)) ^ 2 < w ^ 2 := by
        have h1 : ‖WithLp.toLp 2 (fun i ↦ torusWrap (4 * w) (x i - s i))‖ ^ 2 < w ^ 2 := by
          nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ torusWrap (4 * w) (x i - s i)))]
        rw [EuclideanSpace.norm_sq_eq] at h1
        simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using h1
      simp [hsq]
  rw [heq, layerMeasure_real_torusWrap_mem hw x measurableSet_ball Subset.rfl,
    volume_real_ball_scale t hw, mul_pow, mul_inv]
  field_simp [pow_ne_zero t hw.ne']

/-- Exact single-layer same-ball collision probability. -/
theorem layerMeasure_real_same_ball {t : ℕ} {w : ℝ} (hw : 0 < w)
    (x y : EuclideanSpace ℝ (Fin t)) :
    (layerMeasure t w).real
        {s : Fin t → ℝ | ∃ k, cellIndex w s x = some k ∧ cellIndex w s y = some k} =
      ((4 * w) ^ t)⁻¹ *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) w ∩ Metric.ball (x - y) w) := by
  have heq : {s : Fin t → ℝ | ∃ k, cellIndex w s x = some k ∧ cellIndex w s y = some k} =
      {s : Fin t → ℝ | WithLp.toLp 2 (fun i ↦ torusWrap (4 * w) (x i - s i)) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin t)) w ∩ Metric.ball (x - y) w} := by
    ext s; exact cellIndex_same_ball_iff hw s x y
  rw [heq]
  exact layerMeasure_real_torusWrap_mem hw x (measurableSet_ball.inter measurableSet_ball)
    Set.inter_subset_left

end Papers.arxiv_2503_13409
