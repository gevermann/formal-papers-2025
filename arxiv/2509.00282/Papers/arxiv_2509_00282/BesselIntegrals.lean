module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Hnizdo, G. Vaman, "Novel distributional
   Laplacians and a Coulomb-gauge problem", arXiv:2509.00282 (v1),
   https://arxiv.org/abs/2509.00282v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Papers.arxiv_2509_00282.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Cylindrical Bessel and Exponential Integrals for the Inverse Distributional Laplacian

This module establishes the radial Bessel integrals, axial exponential integrals, Hankel–Laplace
inverse hyperbolic sine identity, and cylindrical inverse-Laplacian identities used in Section 2 of
V. Hnizdo and G. Vaman, `arXiv:2509.00282v1`.

## Main declarations

* `integral_mul_besselJ_zero_div_rpow_three_halves`: radial Bessel integral
  `∫₀^∞ s J₀(k s) / (s² + α²)^{3/2} ds = α⁻¹ e^{-α k}`.
* `integral_sign_mul_exp_neg_abs`, `integral_sign_mul_exp_neg_abs_zero`: axial exponential
  integrals with respect to `z'`.
* `integral_one_sub_exp_div_mul_besselJ_zero`: Hankel–Laplace integral
  `∫₀^∞ ((1 - e^{-ρ k}) / k) J₀(k s) dk = arsinh(ρ / s)` for `0 < s` and `0 ≤ ρ`.
* `besselInvLaplacianNonDelta`, `besselInvLaplacianDelta`, `besselInvLaplacianNonDelta_eq`,
  `besselInvLaplacianDelta_eq`, `besselInvLaplacian_sum_eq`: cylindrical inverse-Laplacian
  operators and closed-form evaluations.

## Source correspondence

* `DistributionalLaplacians.tex`:
  `\label{nondlt1}`–`\label{invLdlt}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00282

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal Real

/-! ### Elementary Improper Integrals and Gaussian Subordination -/

private lemma hasDerivAt_exp_neg_mul {u : ℝ} (hu : 0 < u) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -u⁻¹ * Real.exp (-u * x)) (Real.exp (-u * t)) t := by
  convert (((hasDerivAt_id' t).const_mul (-u)).exp).const_mul (-u⁻¹) using 1; field_simp [hu.ne']

private lemma tendsto_exp_neg_mul_atTop {u : ℝ} (hu : 0 < u) :
    Tendsto (fun x : ℝ ↦ -u⁻¹ * Real.exp (-u * x)) atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hu))).const_mul (-u⁻¹)

private lemma integrableOn_Ioi_exp_neg_mul {u : ℝ} (hu : 0 < u) (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t)) (Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hasDerivAt_exp_neg_mul hu t)
    (fun _ _ ↦ (Real.exp_pos _).le) (tendsto_exp_neg_mul_atTop hu)

private lemma integral_Ioi_exp_neg_mul {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) = u⁻¹ := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hasDerivAt_exp_neg_mul hu t)
    (integrableOn_Ioi_exp_neg_mul hu 0) (tendsto_exp_neg_mul_atTop hu), mul_zero, Real.exp_zero,
    mul_one]; ring

private lemma hasDerivAt_exp_mul {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ r⁻¹ * Real.exp (r * t)) (Real.exp (r * x)) x := by
  convert (((hasDerivAt_id' x).const_mul r).exp).const_mul r⁻¹ using 1; field_simp [hr.ne']

private lemma tendsto_exp_mul_atBot {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ r⁻¹ * Real.exp (r * t)) atBot (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hr)).const_mul r⁻¹

private lemma integrableOn_Iic_of_Ioi_neg {f : ℝ → ℝ} {b : ℝ}
    (hf : IntegrableOn (fun x : ℝ ↦ f (-x)) (Ioi (-b))) : IntegrableOn f (Iic b) := by
  rw [integrableOn_Iic_iff_integrableOn_Iio]
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have himg : Neg.neg ⁻¹' Iio b = Ioi (-b) := by ext x; simp
  rwa [← hneg.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding, himg]

private lemma integrableOn_Iic_exp_mul {r : ℝ} (hr : 0 < r) (b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (r * x)) (Iic b) :=
  integrableOn_Iic_of_Ioi_neg ((integrableOn_Ioi_exp_neg_mul hr (-b)).congr_fun
    (fun _ _ ↦ by simp [mul_neg]) measurableSet_Ioi)

private lemma integral_Iic_exp_mul {r : ℝ} (hr : 0 < r) (b : ℝ) :
    ∫ x in Iic b, Real.exp (r * x) = r⁻¹ * Real.exp (r * b) := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ ↦ hasDerivAt_exp_mul hr x)
    (integrableOn_Iic_exp_mul hr b) (tendsto_exp_mul_atBot hr), sub_zero]

private lemma integrableOn_Ioi_mul_exp_neg_mul {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-u * t)) (Ioi 0) := by
  let F : ℝ → ℝ := fun t ↦ -(u⁻¹ * t + u⁻¹ ^ 2) * Real.exp (-u * t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (t * Real.exp (-u * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(u⁻¹ * x + u⁻¹ ^ 2)) (-u⁻¹) t :=
      (((hasDerivAt_id' t).const_mul u⁻¹).add_const (u⁻¹ ^ 2)).neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-u * x)) (-u * Real.exp (-u * t)) t := by
      convert (((hasDerivAt_id' t).const_mul (-u)).exp) using 1; ring
    refine (h1.mul h2).congr_deriv ?_; field_simp [hu.ne']; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ t * Real.exp (-u * t)) atTop (𝓝 0) := by
      have heq : (fun t : ℝ ↦ t * Real.exp (-u * t)) =
          fun t : ℝ ↦ u⁻¹ * ((u * t) ^ 1 * Real.exp (-(u * t))) := by ext t; field_simp [hu.ne']
      rw [heq]; simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hu)).const_mul u⁻¹
    have hFeq : F = fun t : ℝ ↦
        -u⁻¹ * (t * Real.exp (-u * t)) + u⁻¹ * (-u⁻¹ * Real.exp (-u * t)) := by
      ext t; dsimp only [F]; ring
    rw [hFeq]
    simpa using (hlim.const_mul (-u⁻¹)).add ((tendsto_exp_neg_mul_atTop hu).const_mul u⁻¹)
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun t (ht : 0 < t) ↦ mul_nonneg ht.le (Real.exp_pos _).le) htend

private lemma integral_Ioi_rpow_neg_three_halves {α : ℝ} (hα : 0 < α) :
    ∫ s in Ioi (0 : ℝ), s / (s ^ 2 + α ^ 2) ^ ((3 : ℝ) / 2) = α⁻¹ := by
  have hpos : ∀ s : ℝ, 0 < s ^ 2 + α ^ 2 := fun s ↦ by positivity
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -((x ^ 2 + α ^ 2) ^ (-(1 : ℝ) / 2)))
        (s / (s ^ 2 + α ^ 2) ^ ((3 : ℝ) / 2)) s := by
    intro s _
    have hq : HasDerivAt (fun x : ℝ ↦ x ^ 2 + α ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).add_const (α ^ 2)
    refine ((hq.rpow_const (p := -(1 : ℝ) / 2) (Or.inl (hpos s).ne')).neg).congr_deriv ?_
    have hpow : (s ^ 2 + α ^ 2) ^ (-(1 : ℝ) / 2 - 1) =
        ((s ^ 2 + α ^ 2) ^ ((3 : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_neg (hpos s).le]; congr 1; norm_num
    rw [hpow]; field_simp
  have htend : Tendsto (fun x : ℝ ↦ -((x ^ 2 + α ^ 2) ^ (-(1 : ℝ) / 2))) atTop (𝓝 0) := by
    have hlim1 : Tendsto (fun x : ℝ ↦ x ^ 2 + α ^ 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (α ^ 2) (tendsto_pow_atTop two_ne_zero)
    have hlim2 : Tendsto (fun y : ℝ ↦ y ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
      simpa [neg_div] using tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    simpa using (hlim2.comp hlim1).neg
  have hint : IntegrableOn (fun s : ℝ ↦ s / (s ^ 2 + α ^ 2) ^ ((3 : ℝ) / 2)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun s (hs : 0 < s) ↦ by positivity) htend
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp only [zero_sub, neg_neg, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le,
    show ((2 : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]

private lemma integral_rpow_neg_three_halves {c : ℝ} (hc : 0 < c) :
    ∫ x : ℝ, (x ^ 2 + c ^ 2) ^ (-(3 : ℝ) / 2) = 2 / c ^ 2 := by
  have hpos : ∀ x : ℝ, 0 < x ^ 2 + c ^ 2 := fun x ↦ by positivity
  let F : ℝ → ℝ := fun x ↦ x / (c ^ 2 * Real.sqrt (x ^ 2 + c ^ 2))
  have hderiv : ∀ x : ℝ, HasDerivAt F ((x ^ 2 + c ^ 2) ^ (-(3 : ℝ) / 2)) x := by
    intro x
    have hq : HasDerivAt (fun y : ℝ ↦ y ^ 2 + c ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (c ^ 2)
    have hden : HasDerivAt (fun y : ℝ ↦ c ^ 2 * Real.sqrt (y ^ 2 + c ^ 2))
        (c ^ 2 * (2 * x / (2 * Real.sqrt (x ^ 2 + c ^ 2)))) x :=
      (hq.sqrt (hpos x).ne').const_mul (c ^ 2)
    have hden_ne : c ^ 2 * Real.sqrt (x ^ 2 + c ^ 2) ≠ 0 := by positivity
    refine ((hasDerivAt_id' x).div hden hden_ne).congr_deriv ?_
    have hsq : Real.sqrt (x ^ 2 + c ^ 2) ^ 2 = x ^ 2 + c ^ 2 := Real.sq_sqrt (hpos x).le
    have hrpow : (x ^ 2 + c ^ 2) ^ (-(3 : ℝ) / 2) =
        ((x ^ 2 + c ^ 2) * Real.sqrt (x ^ 2 + c ^ 2))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (hpos x).le (by norm_num),
        ← Real.rpow_neg (hpos x).le]; congr 1; norm_num
    rw [hrpow]
    have hsqrt_ne : Real.sqrt (x ^ 2 + c ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (hpos x)
    field_simp [hc.ne', hsqrt_ne]; nlinarith [hsq]
  have htop : Tendsto F atTop (𝓝 (c ^ 2)⁻¹) := by
    have heq : ∀ᶠ x : ℝ in atTop, F x = (c ^ 2)⁻¹ * (Real.sqrt (1 + (c / x) ^ 2))⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; dsimp only [F]
      have hsq : x ^ 2 + c ^ 2 = x ^ 2 * (1 + (c / x) ^ 2) := by field_simp [hx.ne']
      rw [hsq, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]; field_simp [hx.ne', hc.ne']
    have hlim : Tendsto (fun x : ℝ ↦ (c ^ 2)⁻¹ * (Real.sqrt (1 + (c / x) ^ 2))⁻¹)
        atTop (𝓝 ((c ^ 2)⁻¹ * (Real.sqrt (1 + 0 ^ 2))⁻¹)) :=
      Tendsto.const_mul _ (Tendsto.inv₀ (Tendsto.sqrt
        (Tendsto.const_add 1 (Tendsto.pow (tendsto_const_nhds.div_atTop tendsto_id) 2)))
        (by norm_num))
    rw [tendsto_congr' heq]; simpa using hlim
  have hbot : Tendsto F atBot (𝓝 (-(c ^ 2)⁻¹)) := by
    have heq : ∀ᶠ x : ℝ in atBot, F x = -(c ^ 2)⁻¹ * (Real.sqrt (1 + (c / x) ^ 2))⁻¹ := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx; dsimp only [F]
      have hsq : x ^ 2 + c ^ 2 = x ^ 2 * (1 + (c / x) ^ 2) := by field_simp [hx.ne]
      rw [hsq, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq_eq_abs, abs_of_neg hx]
      field_simp [hx.ne, hc.ne']
    have hlim : Tendsto (fun x : ℝ ↦ -(c ^ 2)⁻¹ * (Real.sqrt (1 + (c / x) ^ 2))⁻¹)
        atBot (𝓝 (-(c ^ 2)⁻¹ * (Real.sqrt (1 + 0 ^ 2))⁻¹)) :=
      Tendsto.const_mul _ (Tendsto.inv₀ (Tendsto.sqrt
        (Tendsto.const_add 1 (Tendsto.pow (tendsto_const_nhds.div_atBot tendsto_id) 2)))
        (by norm_num))
    rw [tendsto_congr' heq]; simpa using hlim
  have hint : Integrable (fun x : ℝ ↦ (x ^ 2 + c ^ 2) ^ (-(3 : ℝ) / 2)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union (integrableOn_Iic_of_Ioi_neg ?_)
      (integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hderiv x)
        (fun x _ ↦ (Real.rpow_pos_of_pos (hpos x) _).le) htop)
    rw [neg_zero]
    exact integrableOn_Ioi_deriv_of_nonneg'
      (fun x _ ↦ by simpa using ((hderiv (-x)).comp x (hasDerivAt_neg x)).neg)
      (fun x _ ↦ (Real.rpow_pos_of_pos (hpos (-x)) _).le)
      (by simpa [Function.comp_def, Pi.neg_def] using (hbot.comp tendsto_neg_atTop_atBot).neg)
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop]; ring

private lemma integral_Ioi_exp_neg_sq_mul {α : ℝ} (hα : 0 < α) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-α ^ 2 * u ^ 2) = Real.sqrt π / (2 * α) := by
  have hgaussian : ∫ u : ℝ, Real.exp (-(α ^ 2) * u ^ 2) = Real.sqrt (π / α ^ 2) := by
    simpa using integral_gaussian (α ^ 2)
  have heven : ∫ u : ℝ, Real.exp (-α ^ 2 * u ^ 2) =
      2 * ∫ u in Ioi (0 : ℝ), Real.exp (-α ^ 2 * u ^ 2) := by
    have hsplit := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic
      (integrable_exp_neg_mul_sq (by positivity : 0 < α ^ 2))
    have hIic : ∫ u in Iic (0 : ℝ), Real.exp (-α ^ 2 * u ^ 2) =
        ∫ u in Ioi (0 : ℝ), Real.exp (-α ^ 2 * u ^ 2) := by
      rw [integral_Iic_eq_integral_Iio]
      have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
      have himg : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext x; simp
      rw [← himg, ← hneg.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]; simp
    rw [compl_Iic] at hsplit; linarith
  have hsqrt : Real.sqrt (π / α ^ 2) = Real.sqrt π / α := by
    rw [Real.sqrt_div Real.pi_nonneg, Real.sqrt_sq hα.le]
  have h1 : ∫ u : ℝ, Real.exp (-α ^ 2 * u ^ 2) = Real.sqrt π / α := by
    simpa [neg_mul, hsqrt] using hgaussian
  rw [heven] at h1; field_simp [hα.ne'] at h1 ⊢; linarith

private lemma integral_Ioi_exp_neg_sq_sub_div_sq {k α : ℝ} (hk : 0 < k) (hα : 0 < α) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-α ^ 2 * u ^ 2 - k ^ 2 / (4 * u ^ 2)) =
      (Real.sqrt π / (2 * α)) * Real.exp (-α * k) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-(α * u - k / (2 * u)) ^ 2)
  have hdecomp : ∀ u ∈ Ioi (0 : ℝ),
      Real.exp (-α ^ 2 * u ^ 2 - k ^ 2 / (4 * u ^ 2)) = Real.exp (-α * k) * g u := by
    intro u hu; rw [← Real.exp_add]; congr 1
    field_simp [(show 0 < u from hu).ne']; ring
  let ψ : ℝ → ℝ := fun u ↦ k / (2 * α * u)
  have hψ_img : ψ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext v; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, (hu : 0 < u), h⟩ ↦ h ▸ by positivity,
      fun hv ↦ ⟨k / (2 * α * v), by positivity, by
        dsimp only [ψ]; field_simp [hk.ne', hα.ne', hv.ne']⟩⟩
  have hψ_inj : InjOn ψ (Ioi (0 : ℝ)) := by
    intro u₁ hu₁ u₂ hu₂ h; dsimp only [ψ] at h
    field_simp [hk.ne', hα.ne', (show 0 < u₁ from hu₁).ne', (show 0 < u₂ from hu₂).ne'] at h
    linarith
  have hψ_deriv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt ψ (-k / (2 * α * u ^ 2)) (Ioi (0 : ℝ)) u := by
    intro u hu; have hu_pos : 0 < u := hu
    have hd : HasDerivAt (fun x : ℝ ↦ 2 * α * x) (2 * α) u := by
      simpa using (hasDerivAt_id' u).const_mul (2 * α)
    refine ((hd.inv (by positivity)).const_mul k).hasDerivWithinAt.congr_deriv ?_
    field_simp [hk.ne', hα.ne', hu_pos.ne']
  have hinv : ∫ u in Ioi (0 : ℝ), g u =
      ∫ u in Ioi (0 : ℝ), (k / (2 * α * u ^ 2)) * g u := by
    conv_lhs => rw [← hψ_img]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψ_deriv hψ_inj g]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < u := hu
    have habs : |-k / (2 * α * u ^ 2)| = k / (2 * α * u ^ 2) := by
      rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    have hsym : g (ψ u) = g u := by
      dsimp only [g, ψ]; congr 1
      have harg : α * (k / (2 * α * u)) - k / (2 * (k / (2 * α * u))) =
          -(α * u - k / (2 * u)) := by field_simp [hk.ne', hα.ne', hu_pos.ne']; ring
      rw [harg, neg_sq]
    rw [habs, smul_eq_mul, hsym]
  let w : ℝ → ℝ := fun u ↦ α * u - k / (2 * u)
  have hw_img : w '' Ioi (0 : ℝ) = univ := by
    rw [eq_univ_iff_forall]; intro y
    let r : ℝ := Real.sqrt (y ^ 2 + 2 * α * k)
    have hr_sq : r ^ 2 = y ^ 2 + 2 * α * k := Real.sq_sqrt (by positivity)
    have hlt : |y| < r := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith [show 0 < 2 * α * k by positivity])
    have hpos_num : 0 < y + r := by linarith [neg_abs_le y]
    refine ⟨(y + r) / (2 * α), div_pos hpos_num (by positivity), ?_⟩
    dsimp only [w]
    have hinv_eq : k / (2 * ((y + r) / (2 * α))) = (r - y) / 2 := by
      rw [div_eq_iff (by positivity)]
      calc
        k = ((y ^ 2 + 2 * α * k) - y ^ 2) / (2 * α) := by field_simp [hα.ne']; ring
        _ = (r ^ 2 - y ^ 2) / (2 * α) := by rw [hr_sq]
        _ = (r - y) / 2 * (2 * ((y + r) / (2 * α))) := by field_simp [hα.ne']; ring
    calc
      α * ((y + r) / (2 * α)) - k / (2 * ((y + r) / (2 * α)))
          = (y + r) / 2 - (r - y) / 2 := by rw [hinv_eq]; field_simp [hα.ne']
      _ = y := by ring
  have hw_inj : InjOn w (Ioi (0 : ℝ)) := by
    intro u₁ hu₁ u₂ hu₂ h; dsimp only [w] at h
    have hu₁_pos : 0 < u₁ := hu₁; have hu₂_pos : 0 < u₂ := hu₂
    have h1 : (u₁ - u₂) * (α + k / (2 * u₁ * u₂)) = 0 := by
      have : α * u₁ - k / (2 * u₁) - (α * u₂ - k / (2 * u₂)) =
          (u₁ - u₂) * (α + k / (2 * u₁ * u₂)) := by
        field_simp [hu₁_pos.ne', hu₂_pos.ne']; ring
      linarith
    rcases mul_eq_zero.mp h1 with hsub | hpos_fac
    · linarith
    · exfalso; linarith [show 0 < α + k / (2 * u₁ * u₂) by positivity]
  have hw_deriv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt w (α * (1 + k / (2 * α * u ^ 2))) (Ioi (0 : ℝ)) u := by
    intro u hu; have hu_pos : 0 < u := hu
    have h1 : HasDerivAt (fun x : ℝ ↦ α * x) α u := by
      simpa using (hasDerivAt_id' u).const_mul α
    have h2 : HasDerivAt (fun x : ℝ ↦ k / (2 * x)) (-k / (2 * u ^ 2)) u := by
      have hd : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
        simpa using (hasDerivAt_id' u).const_mul 2
      refine ((hd.inv (by positivity)).const_mul k).congr_deriv ?_
      field_simp [hu_pos.ne']
    refine (h1.sub h2).hasDerivWithinAt.congr_deriv ?_
    field_simp [hα.ne', hu_pos.ne']; ring
  have hgauss_sub : ∫ u in Ioi (0 : ℝ), (1 + k / (2 * α * u ^ 2)) * g u =
      α⁻¹ * Real.sqrt π := by
    have hG := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hw_deriv hw_inj
      (fun y : ℝ ↦ Real.exp (-y ^ 2))
    have hg1 : ∫ y : ℝ, Real.exp (-y ^ 2) = Real.sqrt π := by
      simpa using integral_gaussian (1 : ℝ)
    rw [hw_img, setIntegral_univ, hg1] at hG
    have hG' : α * ∫ u in Ioi (0 : ℝ), (1 + k / (2 * α * u ^ 2)) * g u = Real.sqrt π := by
      rw [← integral_const_mul]
      refine (setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_).trans hG.symm
      have hu_pos : 0 < u := hu
      rw [abs_of_pos (by positivity), smul_eq_mul]; dsimp only [g, w]; ring
    rw [show ∫ u in Ioi (0 : ℝ), (1 + k / (2 * α * u ^ 2)) * g u =
        α⁻¹ * (α * ∫ u in Ioi (0 : ℝ), (1 + k / (2 * α * u ^ 2)) * g u) by field_simp [hα.ne'], hG']
  have hint_g : IntegrableOn g (Ioi (0 : ℝ)) := by
    refine (((integrable_exp_neg_mul_sq (by positivity : 0 < α ^ 2)).integrableOn).const_mul
      (Real.exp (α * k))).mono' (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    have hu_pos : 0 < u := hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ k ^ 2 / (4 * u ^ 2) := by positivity
    have hid : -(α * u - k / (2 * u)) ^ 2 = α * k + -α ^ 2 * u ^ 2 - k ^ 2 / (4 * u ^ 2) := by
      field_simp [hu_pos.ne']; ring
    linarith
  have hint_g2 : IntegrableOn (fun u : ℝ ↦ (k / (2 * α * u ^ 2)) * g u) (Ioi (0 : ℝ)) := by
    refine (((integrable_exp_neg_mul_sq (by positivity : 0 < α ^ 2)).integrableOn).const_mul
      ((2 / (α * k)) * Real.exp (α * k))).mono' (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    have hu_pos : 0 < u := hu
    rw [Real.norm_of_nonneg (by positivity)]
    have hbound1 : (k ^ 2 / (4 * u ^ 2)) * Real.exp (-k ^ 2 / (4 * u ^ 2)) ≤ 1 := by
      have hx : k ^ 2 / (4 * u ^ 2) ≤ Real.exp (k ^ 2 / (4 * u ^ 2)) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, show k ^ 2 / (4 * u ^ 2) + -k ^ 2 / (4 * u ^ 2) = 0 by ring,
        Real.exp_zero]
    have hid : (k / (2 * α * u ^ 2)) * g u =
        ((2 / (α * k)) * Real.exp (α * k) * Real.exp (-α ^ 2 * u ^ 2)) *
          ((k ^ 2 / (4 * u ^ 2)) * Real.exp (-k ^ 2 / (4 * u ^ 2))) := by
      dsimp only [g]
      have hfac : k / (2 * α * u ^ 2) = (2 / (α * k)) * (k ^ 2 / (4 * u ^ 2)) := by
        field_simp [hα.ne', hk.ne', hu_pos.ne']; ring
      have hexp : Real.exp (-(α * u - k / (2 * u)) ^ 2) =
          Real.exp (α * k) * Real.exp (-α ^ 2 * u ^ 2) * Real.exp (-k ^ 2 / (4 * u ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hu_pos.ne']; ring
      rw [hfac, hexp]; ring
    rw [hid]
    simpa using mul_le_mul_of_nonneg_left hbound1
      (show 0 ≤ (2 / (α * k)) * Real.exp (α * k) * Real.exp (-α ^ 2 * u ^ 2) by positivity)
  have hsum : ∫ u in Ioi (0 : ℝ), (1 + k / (2 * α * u ^ 2)) * g u =
      (∫ u in Ioi (0 : ℝ), g u) + ∫ u in Ioi (0 : ℝ), (k / (2 * α * u ^ 2)) * g u := by
    rw [show (fun u : ℝ ↦ (1 + k / (2 * α * u ^ 2)) * g u) =
      fun u : ℝ ↦ g u + (k / (2 * α * u ^ 2)) * g u by ext u; ring, integral_add hint_g hint_g2]
  have hg_val : ∫ u in Ioi (0 : ℝ), g u = Real.sqrt π / (2 * α) := by
    linarith [hinv, hsum, hgauss_sub, show α⁻¹ * Real.sqrt π = 2 * (Real.sqrt π / (2 * α)) by ring]
  rw [setIntegral_congr_fun measurableSet_Ioi hdecomp, integral_const_mul, hg_val]; ring

private lemma integral_Ioi_sqrt_div_mul_exp {k α : ℝ} (hk : 0 ≤ k) (hα : 0 < α) :
    ∫ t in Ioi (0 : ℝ), Real.sqrt (π / t) * Real.exp (-α ^ 2 * t - k ^ 2 / (4 * t)) =
      (π / α) * Real.exp (-α * k) := by
  let φ : ℝ → ℝ := fun u ↦ u ^ 2
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ by positivity,
      fun ht ↦ ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩⟩
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := fun u₁ hu₁ u₂ hu₂ h ↦ by
    dsimp only [φ] at h; nlinarith [show 0 < u₁ from hu₁, show 0 < u₂ from hu₂]
  have hsub : ∫ t in Ioi (0 : ℝ),
      Real.sqrt (π / t) * Real.exp (-α ^ 2 * t - k ^ 2 / (4 * t)) =
      2 * Real.sqrt π * ∫ u in Ioi (0 : ℝ), Real.exp (-α ^ 2 * u ^ 2 - k ^ 2 / (4 * u ^ 2)) := by
    conv_lhs => rw [← hφ_img]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ by simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt) hφ_inj,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < u := hu
    rw [abs_of_pos (by positivity), smul_eq_mul]; dsimp only [φ]
    rw [Real.sqrt_div Real.pi_nonneg, Real.sqrt_sq hu_pos.le]
    field_simp [hu_pos.ne']
  rw [hsub]
  have hsq : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt Real.pi_nonneg
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      mul_zero, Real.exp_zero, mul_one, integral_Ioi_exp_neg_sq_mul hα]
    field_simp [hα.ne']; linarith [hsq]
  · rw [integral_Ioi_exp_neg_sq_sub_div_sq hk_pos hα]
    field_simp [hα.ne']; nlinarith [hsq]

private lemma integral_cexp_div_sq_add_sq {k α : ℝ} (hk : 0 ≤ k) (hα : 0 < α) :
    ∫ x₁ : ℝ, Complex.exp (I * (k : ℂ) * x₁) / ((x₁ ^ 2 + α ^ 2 : ℝ) : ℂ) =
      (((π / α) * Real.exp (-α * k) : ℝ) : ℂ) := by
  let G : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (I * (k : ℂ) * p.1) * ((Real.exp (-p.2 * (p.1 ^ 2 + α ^ 2)) : ℝ) : ℂ)
  have hsub_pt : ∀ x₁ : ℝ,
      Complex.exp (I * (k : ℂ) * x₁) / ((x₁ ^ 2 + α ^ 2 : ℝ) : ℂ) =
        ∫ t in Ioi (0 : ℝ), G (x₁, t) := by
    intro x₁
    have hu : 0 < x₁ ^ 2 + α ^ 2 := by positivity
    have h1 : (∫ t in Ioi (0 : ℝ), Real.exp (-t * (x₁ ^ 2 + α ^ 2))) = (x₁ ^ 2 + α ^ 2)⁻¹ := by
      have : (fun t : ℝ ↦ Real.exp (-t * (x₁ ^ 2 + α ^ 2))) =
          fun t : ℝ ↦ Real.exp (-(x₁ ^ 2 + α ^ 2) * t) := by ext t; ring_nf
      rw [this]; exact integral_Ioi_exp_neg_mul hu
    have h2 : (∫ t in Ioi (0 : ℝ), ((Real.exp (-t * (x₁ ^ 2 + α ^ 2)) : ℝ) : ℂ)) =
        (((∫ t in Ioi (0 : ℝ), Real.exp (-t * (x₁ ^ 2 + α ^ 2)) : ℝ) : ℂ)) := integral_ofReal
    dsimp only [G]; rw [integral_const_mul, h2, h1, Complex.ofReal_inv, div_eq_mul_inv]
  have hG_norm : ∀ p : ℝ × ℝ, ‖G p‖ = Real.exp (-α ^ 2 * p.2) * Real.exp (-p.2 * p.1 ^ 2) := by
    intro p; dsimp only [G]
    rw [norm_mul, show I * (k : ℂ) * p.1 = ((k * p.1 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    congr 1; ring
  have hG_int : Integrable G ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff (by fun_prop : Continuous G).aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x₁ ↦ ?_, ?_⟩
    · change IntegrableOn (fun t : ℝ ↦ G (x₁, t)) (Ioi (0 : ℝ))
      refine (integrableOn_Ioi_exp_neg_mul (by positivity : 0 < x₁ ^ 2 + α ^ 2) 0).mono'
        (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
      refine le_of_eq ?_; rw [hG_norm, ← Real.exp_add]; congr 1; ring
    · have heq_norm : (fun x₁ : ℝ ↦ ∫ t in Ioi (0 : ℝ), ‖G (x₁, t)‖) =
          fun x₁ : ℝ ↦ (x₁ ^ 2 + α ^ 2)⁻¹ := by
        ext x₁
        have h1 : (∫ t in Ioi (0 : ℝ), Real.exp (-t * (x₁ ^ 2 + α ^ 2))) = (x₁ ^ 2 + α ^ 2)⁻¹ := by
          have : (fun t : ℝ ↦ Real.exp (-t * (x₁ ^ 2 + α ^ 2))) =
              fun t : ℝ ↦ Real.exp (-(x₁ ^ 2 + α ^ 2) * t) := by ext t; ring_nf
          rw [this]; exact integral_Ioi_exp_neg_mul (by positivity)
        rw [← h1]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [hG_norm, ← Real.exp_add]; congr 1; ring
      have hcont : Continuous fun x₁ : ℝ ↦ (x₁ ^ 2 + α ^ 2)⁻¹ :=
        ((continuous_pow 2).add continuous_const).inv₀ fun x₁ ↦
          (add_pos_of_nonneg_of_pos (sq_nonneg x₁) (sq_pos_of_pos hα)).ne'
      rw [heq_norm, ← integrableOn_univ, ← Iic_union_Ioi (a := (1 : ℝ)),
        ← Iic_union_Ioc_eq_Iic (by norm_num : (-1 : ℝ) ≤ 1)]
      have hIoi1 : IntegrableOn (fun x₁ : ℝ ↦ (x₁ ^ 2 + α ^ 2)⁻¹) (Ioi (1 : ℝ)) := by
        refine (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num)
          zero_lt_one).mono' hcont.aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x₁ hx₁ ↦ ?_)
        have hx1 : 1 < x₁ := hx₁
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
          show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast]
        exact inv_anti₀ (by positivity) (by linarith [sq_pos_of_pos hα])
      have hIic1 : IntegrableOn (fun x₁ : ℝ ↦ (x₁ ^ 2 + α ^ 2)⁻¹) (Iic (-1 : ℝ)) :=
        integrableOn_Iic_of_Ioi_neg (by simpa [neg_sq] using hIoi1)
      exact (hIic1.union hcont.integrableOn_Ioc).union hIoi1
  calc
    ∫ x₁ : ℝ, Complex.exp (I * (k : ℂ) * x₁) / ((x₁ ^ 2 + α ^ 2 : ℝ) : ℂ)
        = ∫ x₁ : ℝ, ∫ t in Ioi (0 : ℝ), G (x₁, t) := by simp_rw [hsub_pt]
    _ = ∫ t in Ioi (0 : ℝ), ∫ x₁ : ℝ, G (x₁, t) := integral_integral_swap hG_int
    _ = ∫ t in Ioi (0 : ℝ),
          ((Real.sqrt (π / t) * Real.exp (-α ^ 2 * t - k ^ 2 / (4 * t)) : ℝ) : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have ht_pos : 0 < t := ht
        have hgauss := fourierIntegral_gaussian (b := (t : ℂ)) (by simpa using ht_pos) (k : ℂ)
        have hinner : (∫ x₁ : ℝ, G (x₁, t)) =
            ((Real.exp (-α ^ 2 * t) : ℝ) : ℂ) *
              ∫ x₁ : ℝ, Complex.exp (I * (k : ℂ) * x₁) *
                Complex.exp (-(t : ℂ) * (x₁ : ℂ) ^ 2) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun x₁ ↦ ?_)
          dsimp only [G]
          have h1 : Complex.exp (-(t : ℂ) * (x₁ : ℂ) ^ 2) =
              ((Real.exp (-t * x₁ ^ 2) : ℝ) : ℂ) := by
            rw [Complex.ofReal_exp]; congr 1; push_cast; ring
          have h2 : ((Real.exp (-α ^ 2 * t) : ℝ) : ℂ) * ((Real.exp (-t * x₁ ^ 2) : ℝ) : ℂ) =
              ((Real.exp (-t * (x₁ ^ 2 + α ^ 2)) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
          rw [h1, ← h2]; ring
        have hcpow : ((π : ℂ) / (t : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (π / t) : ℝ) : ℂ) := by
          rw [show ((π : ℂ) / (t : ℂ)) = ((π / t : ℝ) : ℂ) by push_cast; rfl,
            show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
        have hexp2 : Complex.exp (-(k : ℂ) ^ 2 / (4 * (t : ℂ))) =
            ((Real.exp (-k ^ 2 / (4 * t)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [hinner, hgauss, hcpow, hexp2, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← mul_assoc, mul_comm (Real.exp (-α ^ 2 * t)), mul_assoc, ← Real.exp_add]
        congr 3; ring
    _ = (((π / α) * Real.exp (-α * k) : ℝ) : ℂ) := by
        have hreal : (∫ t in Ioi (0 : ℝ),
              ((Real.sqrt (π / t) * Real.exp (-α ^ 2 * t - k ^ 2 / (4 * t)) : ℝ) : ℂ)) =
            (((∫ t in Ioi (0 : ℝ),
              Real.sqrt (π / t) * Real.exp (-α ^ 2 * t - k ^ 2 / (4 * t)) : ℝ) : ℂ)) :=
          integral_ofReal
        rw [hreal, integral_Ioi_sqrt_div_mul_exp hk hα]

/-! ### Section 1: Radial Bessel Integral -/

/-- Radial Bessel integral of order zero:
`∫₀^∞ s J₀(k s) / (s² + α²)^{3/2} ds = α⁻¹ e^{-α k}` for `0 ≤ k` and `0 < α`. -/
theorem integral_mul_besselJ_zero_div_rpow_three_halves {k α : ℝ}
    (hk : 0 ≤ k) (hα : 0 < α) :
    ∫ s in Ioi (0 : ℝ),
      s * (Real.besselJ 0 (k * s) / (s ^ 2 + α ^ 2) ^ ((3 : ℝ) / 2)) =
      α⁻¹ * Real.exp (-α * k) := by
  let F : ℝ × ℝ → ℂ := fun q ↦
    Complex.exp (I * (k : ℂ) * q.1) /
      (((q.1 ^ 2 + q.2 ^ 2 + α ^ 2) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)
  have hsq : ∀ r θ : ℝ, (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := fun r θ ↦ by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  have hF_cont : Continuous F :=
    Continuous.div (by fun_prop) (by fun_prop) fun q ↦
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hF_norm_polar : ∀ p ∈ polarCoord.target,
      ‖p.1 • F (polarCoord.symm p)‖ = p.1 / (p.1 ^ 2 + α ^ 2) ^ ((3 : ℝ) / 2) := by
    intro p hp; have hs : 0 < p.1 := hp.1
    rw [norm_smul, Real.norm_of_nonneg hs.le, norm_div]
    rw [polarCoord_symm_apply, hsq]
    rw [show I * (k : ℂ) * ((p.1 * Real.cos p.2 : ℝ) : ℂ) =
        ((k * (p.1 * Real.cos p.2) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_one_div]
  have hF_int_polar : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • F (polarCoord.symm p))
      polarCoord.target := by
    have hdom : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 / (p.1 ^ 2 + α ^ 2) ^ ((3 : ℝ) / 2))
        (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
      have h1 : IntegrableOn (fun s : ℝ ↦ s / (s ^ 2 + α ^ 2) ^ ((3 : ℝ) / 2)) (Ioi 0) := by
        have hval := integral_Ioi_rpow_neg_three_halves hα
        by_contra hnot; rw [integral_undef hnot] at hval; linarith [inv_pos.mpr hα]
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      simpa only [mul_one] using
        h1.mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)))
    rw [polarCoord_target]
    refine hdom.mono'
      (continuous_fst.smul (hF_cont.comp continuous_polarCoord_symm)).aestronglyMeasurable
      (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_)
    rw [← polarCoord_target] at hp; rw [hF_norm_polar p hp]
  have hF_int : Integrable F := by
    rw [← integrableOn_univ, ← integrableOn_congr_set_ae polarCoord_source_ae_eq_univ,
      ← polarCoord.symm_image_target_eq_source,
      integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
        polarCoord.open_target.measurableSet
        (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) polarCoord.symm.injOn]
    refine hF_int_polar.congr_fun (fun p hp ↦ ?_) polarCoord.open_target.measurableSet
    rw [polarCoord_target] at hp; rw [det_fderivPolarCoordSymm, abs_of_pos hp.1]
  have hpolar : ∫ q : ℝ × ℝ, F q =
      (2 * π : ℂ) *
        ((∫ s in Ioi (0 : ℝ),
          s * (Real.besselJ 0 (k * s) / (s ^ 2 + α ^ 2) ^ ((3 : ℝ) / 2)) : ℝ) : ℂ) := by
    have hofR : (∫ s in Ioi (0 : ℝ),
          ((s * (Real.besselJ 0 (k * s) / (s ^ 2 + α ^ 2) ^ ((3 : ℝ) / 2)) : ℝ) : ℂ)) =
        (((∫ s in Ioi (0 : ℝ),
          s * (Real.besselJ 0 (k * s) / (s ^ 2 + α ^ 2) ^ ((3 : ℝ) / 2)) : ℝ) : ℂ)) :=
      integral_ofReal
    rw [← integral_comp_polarCoord_symm F, polarCoord_target, Measure.volume_eq_prod,
      setIntegral_prod _ hF_int_polar, ← hofR, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hang : (∫ θ in Ioo (-π) π,
        Complex.exp (I * (k : ℂ) * ((s * Real.cos θ : ℝ) : ℂ))) =
        2 * π * (Real.besselJ 0 (k * s) : ℂ) := by
      have hja := Real.integral_jacobiAnger_neg_pi_to_pi 0 (k * s)
      simp only [Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, pow_zero,
        mul_one] at hja
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Ioc_eq_integral_Ioo] at hja
      refine Eq.trans ?_ hja
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      congr 1; push_cast; ring
    have hinner : (∫ θ in Ioo (-π) π, s • F (polarCoord.symm (s, θ))) =
        (((s / (s ^ 2 + α ^ 2) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) *
          ∫ θ in Ioo (-π) π, Complex.exp (I * (k : ℂ) * ((s * Real.cos θ : ℝ) : ℂ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      dsimp only [F]; rw [polarCoord_symm_apply, hsq, Complex.real_smul, Complex.ofReal_div]; ring
    rw [hinner, hang]; simp only [Complex.ofReal_mul, Complex.ofReal_div]; ring
  have hcart : ∫ q : ℝ × ℝ, F q =
      2 * (((π / α) * Real.exp (-α * k) : ℝ) : ℂ) := by
    rw [Measure.volume_eq_prod, integral_prod F hF_int, ← integral_cexp_div_sq_add_sq hk hα,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x₁ ↦ ?_)
    have hc : 0 < Real.sqrt (x₁ ^ 2 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hcsq : Real.sqrt (x₁ ^ 2 + α ^ 2) ^ 2 = x₁ ^ 2 + α ^ 2 := Real.sq_sqrt (by positivity)
    have hx2 : (∫ x₂ : ℝ, F (x₁, x₂)) =
        Complex.exp (I * (k : ℂ) * x₁) *
          (((∫ x₂ : ℝ, (x₂ ^ 2 + Real.sqrt (x₁ ^ 2 + α ^ 2) ^ 2) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ)) := by
      have hofR : (∫ x₂ : ℝ,
            (((x₂ ^ 2 + Real.sqrt (x₁ ^ 2 + α ^ 2) ^ 2) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ)) =
          (((∫ x₂ : ℝ, (x₂ ^ 2 + Real.sqrt (x₁ ^ 2 + α ^ 2) ^ 2) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ)) :=
        integral_ofReal
      rw [← hofR, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x₂ ↦ ?_)
      dsimp only [F]
      rw [hcsq, div_eq_mul_inv, ← Complex.ofReal_inv,
        ← Real.rpow_neg (by positivity : 0 ≤ x₁ ^ 2 + x₂ ^ 2 + α ^ 2)]
      congr 3 <;> ring
    dsimp only
    rw [hx2, integral_rpow_neg_three_halves hc, hcsq, Complex.ofReal_div]; push_cast; ring
  have hre := congrArg Complex.re (hpolar.symm.trans hcart)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.re_ofNat, Complex.im_ofNat] at hre
  field_simp [(show (2 * π : ℝ) ≠ 0 by positivity), hα.ne'] at hre ⊢
  simp_rw [mul_comm k] at hre ⊢
  linarith

/-! ### Section 2: Axial Exponential Integrals -/

private lemma measurable_real_sign : Measurable Real.sign := by
  have heq : Real.sign = fun x : ℝ ↦ if 0 < x then 1 else if x < 0 then -1 else 0 := by
    ext x; rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · rw [Real.sign_of_neg hlt, ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt]
    · simp
    · rw [Real.sign_of_pos hgt, ite_eq_left hgt]
  rw [heq]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private lemma abs_real_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · simp [Real.sign_of_neg hlt]
  · simp
  · simp [Real.sign_of_pos hgt]

private lemma integrable_exp_neg_mul_abs {k : ℝ} (hk : 0 < k) (z : ℝ) :
    Integrable (fun z' : ℝ ↦ Real.exp (-k * |z - z'|)) := by
  have hsplit1 : IntegrableOn (fun z' : ℝ ↦ Real.exp (-k * |z - z'|)) (Iic z) := by
    have h1 : IntegrableOn (fun z' : ℝ ↦ Real.exp (-k * z) * Real.exp (k * z')) (Iic z) :=
      (integrableOn_Iic_exp_mul hk z).const_mul (Real.exp (-k * z))
    refine h1.congr_fun (fun z' hz' ↦ ?_) measurableSet_Iic
    dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr hz'), ← Real.exp_add]; congr 1; ring
  have hsplit2 : IntegrableOn (fun z' : ℝ ↦ Real.exp (-k * |z - z'|)) (Ioi z) := by
    have h2 : IntegrableOn (fun z' : ℝ ↦ Real.exp (k * z) * Real.exp (-k * z')) (Ioi z) :=
      (integrableOn_Ioi_exp_neg_mul hk z).const_mul (Real.exp (k * z))
    refine h2.congr_fun (fun z' hz' ↦ ?_) measurableSet_Ioi
    dsimp only; rw [abs_of_neg (sub_neg.mpr hz'), ← Real.exp_add]; congr 1; ring
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := z)]
  exact hsplit1.union hsplit2

private lemma integral_sign_mul_exp_neg_abs_of_lt {a b z k : ℝ}
    (hk : 0 < k) (ha : a ^ 2 ≠ 1) (hbz : b < z) :
    ∫ z' : ℝ, Real.sign (z' - b) * Real.exp (-k * |z - z'| - |a * (z' - b)| * k) =
      (2 / ((a ^ 2 - 1) * k)) *
        (1 - Real.exp (-|a| * (z - b) * k) - (1 - Real.exp (-(z - b) * k))) := by
  let f : ℝ → ℝ := fun z' ↦ Real.sign (z' - b) * Real.exp (-k * |z - z'| - |a * (z' - b)| * k)
  have ha_abs_ne : |a| ≠ 1 := fun h1 ↦ ha (by rw [← sq_abs a, h1, one_pow])
  have hf_int : Integrable f := by
    refine (integrable_exp_neg_mul_abs hk z).mono'
      ((measurable_real_sign.comp (measurable_id.sub_const b)).mul
        (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun z' ↦ ?_)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-k * |z - z'| - |a * (z' - b)| * k) ≤ Real.exp (-k * |z - z'|) :=
      Real.exp_le_exp.mpr (by linarith [show 0 ≤ |a * (z' - b)| * k by positivity])
    exact (mul_le_mul (abs_real_sign_le_one _) hexp (Real.exp_pos _).le zero_le_one).trans
      (one_mul _).le
  let r₁ : ℝ := (1 + |a|) * k
  have hr₁ : 0 < r₁ := by positivity
  let r₂ : ℝ := (1 - |a|) * k
  have hr₂ : r₂ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ha_abs_ne.symm) hk.ne'
  have h1 : ∫ z' in Iic b, f z' = -r₁⁻¹ * Real.exp (-k * (z - b)) := by
    rw [integral_Iic_eq_integral_Iio]
    have hcongr : ∫ z' in Iio b, f z' =
        ∫ z' in Iio b, (-Real.exp (-k * z - |a| * b * k)) * Real.exp (r₁ * z') := by
      refine setIntegral_congr_fun measurableSet_Iio fun z' hz' ↦ ?_
      have hlt : z' < b := hz'; dsimp only [f, r₁]
      rw [Real.sign_of_neg (sub_neg.mpr hlt), abs_of_nonneg (by linarith), abs_mul,
        abs_of_neg (sub_neg.mpr hlt), neg_one_mul, neg_mul (Real.exp _), ← Real.exp_add]
      congr 2; ring
    rw [hcongr, integral_const_mul, ← integral_Iic_eq_integral_Iio, integral_Iic_exp_mul hr₁ b,
      show (-Real.exp (-k * z - |a| * b * k)) * (r₁⁻¹ * Real.exp (r₁ * b)) =
        -r₁⁻¹ * (Real.exp (-k * z - |a| * b * k) * Real.exp (r₁ * b)) by ring, ← Real.exp_add]
    dsimp only [r₁]; congr 2; ring
  have h2 : ∫ z' in Ioc b z, f z' =
      r₂⁻¹ * (Real.exp (-|a| * (z - b) * k) - Real.exp (-k * (z - b))) := by
    have hcongr : ∫ z' in Ioc b z, f z' =
        ∫ z' in Ioc b z, Real.exp (-k * z + |a| * b * k) * Real.exp (r₂ * z') := by
      refine setIntegral_congr_fun measurableSet_Ioc fun z' hz' ↦ ?_
      dsimp only [f, r₂]
      rw [Real.sign_of_pos (sub_pos.mpr hz'.1), abs_of_nonneg (sub_nonneg.mpr hz'.2), abs_mul,
        abs_of_pos (sub_pos.mpr hz'.1), one_mul, ← Real.exp_add]
      congr 1; ring
    rw [hcongr, integral_const_mul, ← intervalIntegral.integral_of_le hbz.le]
    have hderiv : ∀ x ∈ uIcc b z,
        HasDerivAt (fun t : ℝ ↦ r₂⁻¹ * Real.exp (r₂ * t)) (Real.exp (r₂ * x)) x := fun x _ ↦ by
      convert (((hasDerivAt_id' x).const_mul r₂).exp).const_mul r₂⁻¹ using 1; field_simp [hr₂]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (r₂ * x)).intervalIntegrable b z),
      mul_sub, ← mul_assoc, mul_comm _ r₂⁻¹, ← mul_assoc, mul_comm _ r₂⁻¹, mul_assoc r₂⁻¹,
      mul_assoc r₂⁻¹, ← mul_sub, ← Real.exp_add, ← Real.exp_add]
    dsimp only [r₂]; congr 3 <;> ring
  have h3 : ∫ z' in Ioi z, f z' = r₁⁻¹ * Real.exp (-|a| * (z - b) * k) := by
    have hcongr : ∫ z' in Ioi z, f z' =
        ∫ z' in Ioi z, Real.exp (k * z + |a| * b * k) * Real.exp (-r₁ * z') := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z' hz' ↦ ?_
      have hlt : z < z' := hz'; dsimp only [f, r₁]
      rw [Real.sign_of_pos (sub_pos.mpr (lt_trans hbz hlt)), abs_of_neg (sub_neg.mpr hlt),
        abs_mul, abs_of_pos (sub_pos.mpr (lt_trans hbz hlt)), one_mul, ← Real.exp_add]
      congr 1; ring
    rw [hcongr, integral_const_mul]
    have hshift : ∫ z' in Ioi z, Real.exp (-r₁ * z') =
        Real.exp (-r₁ * z) * ∫ u in Ioi (0 : ℝ), Real.exp (-r₁ * u) := by
      have hmap : (fun u : ℝ ↦ z + u) '' Ioi (0 : ℝ) = Ioi z := by ext x; simp
      rw [← hmap, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun u _ ↦ ((hasDerivAt_id' u).const_add z).hasDerivWithinAt)
        (fun u₁ _ u₂ _ h ↦ add_left_cancel h), ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      simp only [abs_one, smul_eq_mul, one_mul, ← Real.exp_add]; congr 1; ring
    rw [hshift, integral_Ioi_exp_neg_mul hr₁, ← mul_assoc, ← Real.exp_add, mul_comm _ r₁⁻¹]
    dsimp only [r₁]; congr 2; ring
  have hsplit_z := integral_add_compl (s := Iic z) measurableSet_Iic hf_int
  have hsplit_b : ∫ z' in Iic z, f z' = (∫ z' in Iic b, f z') + ∫ z' in Ioc b z, f z' := by
    rw [← Iic_union_Ioc_eq_Iic hbz.le]
    exact setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hf_int.integrableOn hf_int.integrableOn
  rw [compl_Iic] at hsplit_z
  change ∫ z' : ℝ, f z' = _
  rw [← hsplit_z, hsplit_b, h1, h2, h3,
    show -r₁⁻¹ * Real.exp (-k * (z - b)) +
        r₂⁻¹ * (Real.exp (-|a| * (z - b) * k) - Real.exp (-k * (z - b))) +
        r₁⁻¹ * Real.exp (-|a| * (z - b) * k) =
      (r₁⁻¹ + r₂⁻¹) * (Real.exp (-|a| * (z - b) * k) - Real.exp (-k * (z - b))) by ring]
  dsimp only [r₁, r₂]
  have hsqa : (1 + |a|) * (1 - |a|) = 1 - a ^ 2 := by linear_combination -sq_abs a
  field_simp [(show 1 + |a| ≠ 0 by positivity), sub_ne_zero.mpr ha_abs_ne.symm,
    hk.ne', sub_ne_zero.mpr ha]
  rw [hsqa]; ring

/-- Axial exponential integral for `a² ≠ 1`:
`∫_{-∞}^∞ sgn(z' - b) e^{-k |z - z'| - |a(z' - b)| k} dz'`. -/
theorem integral_sign_mul_exp_neg_abs {a b z k : ℝ}
    (hk : 0 < k) (ha : a ^ 2 ≠ 1) (hzb : z ≠ b) :
    ∫ z' : ℝ, Real.sign (z' - b) * Real.exp (-k * |z - z'| - |a * (z' - b)| * k) =
      (2 / ((a ^ 2 - 1) * k)) *
        if b < z then
          (1 - Real.exp (-|a| * (z - b) * k) - (1 - Real.exp (-(z - b) * k)))
        else
          (1 - Real.exp (-(b - z) * k) - (1 - Real.exp (-|a| * (b - z) * k))) := by
  rcases lt_or_gt_of_ne hzb with hlt | hgt
  · rw [ite_eq_right (not_lt.mpr hlt.le)]
    have hrefl : (∫ z' : ℝ, Real.sign (z' - b) * Real.exp (-k * |z - z'| - |a * (z' - b)| * k)) =
        -(∫ w : ℝ, Real.sign (w - b) *
          Real.exp (-k * |(2 * b - z) - w| - |a * (w - b)| * k)) := by
      have hneg := integral_neg_eq_self (μ := volume) (fun w : ℝ ↦
        Real.sign ((2 * b - w) - b) *
          Real.exp (-k * |z - (2 * b - w)| - |a * ((2 * b - w) - b)| * k))
      have hsub := integral_add_left_eq_self (μ := volume)
        (fun w : ℝ ↦ Real.sign (w - b) * Real.exp (-k * |z - w| - |a * (w - b)| * k)) (2 * b)
      simp only [sub_neg_eq_add] at hneg
      rw [← hsub, hneg, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only
      have hs1 : 2 * b - w - b = -(w - b) := by ring
      have hs2 : z - (2 * b - w) = -((2 * b - z) - w) := by ring
      rw [hs1, hs2, Real.sign_neg, abs_neg, mul_neg, abs_neg]; ring
    rw [hrefl, integral_sign_mul_exp_neg_abs_of_lt hk ha (by linarith),
      show (2 * b - z) - b = b - z by ring]; ring
  · rw [ite_eq_left hgt]
    exact integral_sign_mul_exp_neg_abs_of_lt hk ha hgt

/-- Axial exponential integral for `a = 0`:
`∫_{-∞}^∞ sgn(z' - b) e^{-k |z - z'|} dz' = (2 / k) sgn(z - b) (1 - e^{-k |z - b|})`. -/
theorem integral_sign_mul_exp_neg_abs_zero (b z : ℝ) {k : ℝ} (hk : 0 < k) :
    ∫ z' : ℝ, Real.sign (z' - b) * Real.exp (-k * |z - z'|) =
      (2 / k) * Real.sign (z - b) * (1 - Real.exp (-k * |z - b|)) := by
  rcases eq_or_ne z b with hzb | hzb
  · subst hzb
    simp only [sub_self, Real.sign_zero, zero_mul, mul_zero]
    have hshift : (∫ z' : ℝ, Real.sign (z' - z) * Real.exp (-k * |z - z'|)) =
        ∫ u : ℝ, Real.sign u * Real.exp (-k * |z - (z + u)|) := by
      rw [← integral_add_left_eq_self (μ := volume)
        (fun z' : ℝ ↦ Real.sign (z' - z) * Real.exp (-k * |z - z'|)) z]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [add_sub_cancel_left])
    rw [hshift]
    have hneg := integral_neg_eq_self (μ := volume)
      (fun u : ℝ ↦ Real.sign u * Real.exp (-k * |z - (z + u)|))
    have hodd : ∀ u : ℝ, Real.sign (-u) * Real.exp (-k * |z - (z + -u)|) =
        -(Real.sign u * Real.exp (-k * |z - (z + u)|)) := fun u ↦ by
      simp [Real.sign_neg, abs_neg]
    simp_rw [hodd, integral_neg] at hneg; linarith
  · have h0 := integral_sign_mul_exp_neg_abs (a := 0) (b := b) (z := z) hk (by norm_num) hzb
    simp only [zero_mul, neg_zero, abs_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_sub, Real.exp_zero] at h0
    rw [h0]
    rcases lt_or_gt_of_ne hzb with hlt | hgt
    · rw [ite_eq_right (not_lt.mpr hlt.le), Real.sign_of_neg (sub_neg.mpr hlt),
        abs_of_neg (sub_neg.mpr hlt)]; ring_nf
    · rw [ite_eq_left hgt, Real.sign_of_pos (sub_pos.mpr hgt), abs_of_pos (sub_pos.mpr hgt)]
      ring_nf

/-! ### Section 3: Hankel–Laplace `arsinh` Integral -/

private lemma abs_besselJ_zero_le_one (x : ℝ) : |Real.besselJ 0 x| ≤ 1 := by
  simpa using Real.abs_besselJ_natCast_le_one 0 x

private lemma continuous_besselJ_zero : Continuous (Real.besselJ 0) := by
  simpa using Real.continuous_besselJ_natCast 0

private lemma exists_bound_sqrt_mul_besselJ_zero :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → |Real.besselJ 0 x| ≤ C / Real.sqrt x := by
  let w : ℝ → ℝ := fun x ↦ Real.sqrt x * Real.besselJ 0 x
  let w' : ℝ → ℝ := fun x ↦
    1 / (2 * Real.sqrt x) * Real.besselJ 0 x - Real.sqrt x * Real.besselJ 1 x
  let M : ℝ → ℝ := fun x ↦ (w x ^ 2 + w' x ^ 2) * Real.exp (1 / (4 * x))
  have hw_deriv : ∀ x : ℝ, 0 < x → HasDerivAt w (w' x) x := fun x hx ↦ by
    refine ((Real.hasDerivAt_sqrt hx.ne').mul (Real.hasDerivAt_besselJ_zero x)).congr_deriv ?_
    dsimp only [w']; ring
  have hw'_deriv : ∀ x : ℝ, 0 < x → HasDerivAt w' (-(1 + 1 / (4 * x ^ 2)) * w x) x := by
    intro x hx
    have hx_ne : x ≠ 0 := hx.ne'
    have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    have hd_sqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx_ne
    have hd_inv : HasDerivAt (fun y : ℝ ↦ 1 / (2 * Real.sqrt y))
        (-(1 / (4 * x * Real.sqrt x))) x := by
      refine (((hd_sqrt.const_mul 2).inv (mul_ne_zero two_ne_zero hsqrt_ne)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ one_div (2 * Real.sqrt y))).congr_deriv ?_
      field_simp [hx_ne, hsqrt_ne]; nlinarith [hsq]
    have hd_J1 : HasDerivAt (Real.besselJ 1) (Real.besselJ 0 x - Real.besselJ 1 x / x) x := by
      have hdiv : Real.besselJ 1 =ᶠ[𝓝 x] (fun y : ℝ ↦ (y * Real.besselJ 1 y) / y) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact (mul_div_cancel_left₀ _ (show 0 < y from hy).ne').symm
      refine (((Real.hasDerivAt_mul_besselJ_one x).div (hasDerivAt_id' x)
        hx_ne).congr_of_eventuallyEq hdiv).congr_deriv ?_
      field_simp [hx_ne]
    refine ((hd_inv.mul (Real.hasDerivAt_besselJ_zero x)).sub (hd_sqrt.mul hd_J1)).congr_deriv ?_
    dsimp only [w]; field_simp [hx_ne, hsqrt_ne]
    simp only [sq, Real.mul_self_sqrt hx.le]; ring
  have hM_deriv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt M
        ((-(1 / (2 * x ^ 2)) * (w x * w' x) -
          (1 / (4 * x ^ 2)) * (w x ^ 2 + w' x ^ 2)) * Real.exp (1 / (4 * x))) x := by
    intro x hx; have hx_pos : 0 < x := hx
    have hE : HasDerivAt (fun y : ℝ ↦ w y ^ 2 + w' y ^ 2)
        (2 * w x * w' x + 2 * w' x * (-(1 + 1 / (4 * x ^ 2)) * w x)) x := by
      convert ((hw_deriv x hx_pos).pow 2).add ((hw'_deriv x hx_pos).pow 2) using 1; ring
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (1 / (4 * y)))
        (-(1 / (4 * x ^ 2)) * Real.exp (1 / (4 * x))) x := by
      have hd : HasDerivAt (fun y : ℝ ↦ 4 * y) 4 x := by
        simpa using (hasDerivAt_id' x).const_mul 4
      refine (((hd.inv (by positivity)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ one_div (4 * y))).exp).congr_deriv ?_
      field_simp [hx_pos.ne']
    refine (hE.mul hexp).congr_deriv ?_; ring
  have hM_anti : AntitoneOn M (Ici (1 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun x hx ↦ (hM_deriv x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Ici] at hx
        exact (hM_deriv x (lt_trans zero_lt_one hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Ici] at hx; have hx_pos : 0 < x := lt_trans zero_lt_one hx
        rw [(hM_deriv x hx_pos).deriv]
        refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
        rw [show -(1 / (2 * x ^ 2)) * (w x * w' x) - (1 / (4 * x ^ 2)) * (w x ^ 2 + w' x ^ 2) =
          -(1 / (4 * x ^ 2)) * (w x + w' x) ^ 2 by ring]
        have h4 : (0 : ℝ) < 4 * x ^ 2 := by positivity
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (one_div_nonneg.mpr h4.le))
          (sq_nonneg _))
  refine ⟨Real.sqrt (M 1) + 1, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hM_le : M x ≤ M 1 := hM_anti (le_rfl : (1 : ℝ) ∈ Ici 1) hx hx
  have hw_sq : w x ^ 2 ≤ M 1 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans
      ((le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))).trans hM_le)
  have habs_w : |w x| ≤ Real.sqrt (M 1) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hw_sq
  dsimp only [w] at habs_w
  rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr hx_pos)] at habs_w
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hx_pos), mul_comm]; linarith

private lemma choose_succ_right (r : ℝ) (j : ℕ) :
    Ring.choose r (j + 1) = Ring.choose r j * ((r - j) / (j + 1)) := by
  have h0 := Ring.descPochhammer_eq_factorial_smul_choose r (j + 1)
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r j
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, h1] at h0
  simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
    pow_one, pow_zero, mul_one, nsmul_eq_mul] at h0
  have hfac : (((j + 1).factorial : ℕ) : ℝ) = (j + 1 : ℝ) * (j.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ j
  rw [hfac] at h0
  have hj : (j + 1 : ℝ) ≠ 0 := by positivity
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have h0' : Ring.choose r j * (r - j) = (j + 1 : ℝ) * Ring.choose r (j + 1) :=
    mul_left_cancel₀ hjf (by linear_combination h0)
  field_simp [hj]; linarith

private lemma ring_choose_neg_half (j : ℕ) :
    Ring.choose (-1 / 2 : ℝ) j =
      (-1 : ℝ) ^ j * ((2 * j).factorial : ℝ) /
        ((2 : ℝ) ^ (2 * j) * ((j.factorial : ℝ) * (j.factorial : ℝ))) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [choose_succ_right, ih]
    have hfac1 : ((2 * (j + 1)).factorial : ℝ) =
        (2 * j + 2 : ℝ) * (2 * j + 1 : ℝ) * ((2 * j).factorial : ℝ) := by
      have hnat : (2 * (j + 1)).factorial = (2 * j + 2) * (2 * j + 1) * (2 * j).factorial := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      exact_mod_cast hnat
    have hfac2 : ((j + 1).factorial : ℝ) = (j + 1 : ℝ) * (j.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ j
    have hpow : (2 : ℝ) ^ (2 * (j + 1)) = 4 * (2 : ℝ) ^ (2 * j) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]; ring
    rw [hfac1, hfac2, hpow, pow_succ]
    field_simp [(show (j + 1 : ℝ) ≠ 0 by positivity), (show (2 : ℝ) ^ (2 * j) ≠ 0 by positivity),
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
    ring

private lemma integral_Ioi_exp_neg_mul_pow {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ∫ k in Ioi (0 : ℝ), Real.exp (-ρ * k) * k ^ n =
      (n.factorial : ℝ) / ρ ^ (n + 1) := by
  have hgam_eq : ∫ k in Ioi (0 : ℝ), Real.exp (-ρ * k) * k ^ n =
      ρ ^ (-(n + 1 : ℝ)) * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ ((n + 1 : ℝ) - 1) := by
    have hmap : (fun u : ℝ ↦ ρ⁻¹ * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext x; simp only [mem_image, mem_Ioi]
      exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ mul_pos (inv_pos.mpr hρ) hu,
        fun hx ↦ ⟨ρ * x, by positivity, by field_simp [hρ.ne']⟩⟩
    conv_lhs => rw [← hmap]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ ((hasDerivAt_id' u).const_mul ρ⁻¹).hasDerivWithinAt)
      (fun u₁ _ u₂ _ h ↦ mul_left_cancel₀ (inv_ne_zero hρ.ne') h), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < u := hu
    have hexp : Real.exp (-ρ * (ρ⁻¹ * u)) = Real.exp (-u) := by
      congr 1; field_simp [hρ.ne']
    simp only [smul_eq_mul, mul_one, add_sub_cancel_right, hexp, abs_of_pos (inv_pos.mpr hρ)]
    rw [Real.rpow_natCast, Real.rpow_neg hρ.le, Real.rpow_add hρ, Real.rpow_natCast,
      Real.rpow_one, mul_inv, mul_pow, inv_pow]
    ring
  rw [hgam_eq, ← Real.Gamma_eq_integral (by positivity : 0 < (n + 1 : ℝ)),
    Real.Gamma_nat_eq_factorial, Real.rpow_neg hρ.le,
    show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, div_eq_mul_inv,
    mul_comm]

private lemma integral_exp_neg_mul_besselJ_zero_of_lt {s ρ : ℝ} (hs : 0 < s) (hsρ : s < ρ) :
    ∫ k in Ioi (0 : ℝ), Real.exp (-ρ * k) * Real.besselJ 0 (k * s) =
      (Real.sqrt (ρ ^ 2 + s ^ 2))⁻¹ := by
  have hρ : 0 < ρ := lt_trans hs hsρ
  let f : ℕ → ℝ → ℝ := fun j k ↦
    Real.exp (-ρ * k) *
      ((-1 : ℝ) ^ j * (k * s / 2) ^ (2 * j) / ((j.factorial : ℝ) * (j.factorial : ℝ)))
  let g : ℕ → ℝ → ℝ := fun j k ↦
    Real.exp (-ρ * k) *
      ((k * s / 2) ^ (2 * j) / ((j.factorial : ℝ) * (j.factorial : ℝ)))
  have hsum_k : ∀ k : ℝ, HasSum (fun j : ℕ ↦ f j k)
      (Real.exp (-ρ * k) * Real.besselJ 0 (k * s)) := fun k ↦ by
    simpa [f] using (Real.hasSum_besselJ_natCast 0 (k * s)).mul_left (Real.exp (-ρ * k))
  have hg_sum : ∀ k ∈ Ioi (0 : ℝ), Summable (fun j : ℕ ↦ g j k) := by
    intro k hk; have hk_pos : 0 < k := hk; dsimp only [g]
    refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
      ((Real.summable_pow_div_factorial ((k * s / 2) ^ 2)).mul_left (Real.exp (-ρ * k)))
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hpow : (k * s / 2) ^ (2 * j) = ((k * s / 2) ^ 2) ^ j := by rw [pow_mul]
    have hj1 : (1 : ℝ) ≤ (j.factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos j)
    have hden : (j.factorial : ℝ) ≤ (j.factorial : ℝ) * (j.factorial : ℝ) :=
      le_mul_of_one_le_right (by positivity) hj1
    rw [hpow]
    exact div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg _) _) (by positivity) hden
  have hg_tsum_le : ∀ k ∈ Ioi (0 : ℝ),
      (∑' j : ℕ, g j k) ≤ Real.exp (-(ρ - s) * k) := by
    intro k hk; have hk_pos : 0 < k := hk
    have hterm : ∀ j : ℕ,
        g j k ≤ Real.exp (-ρ * k) * ((k * s) ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
      intro j; dsimp only [g]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hfac2 : ((2 * j).factorial : ℝ) ≤
          (2 : ℝ) ^ (2 * j) * ((j.factorial : ℝ) * (j.factorial : ℝ)) := by
        have hch := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ 2 * j)
        rw [show 2 * j - j = j by omega] at hch
        have hle_nat : (2 * j).factorial ≤ 2 ^ (2 * j) * (j.factorial * j.factorial) := by
          linarith [hch, Nat.mul_le_mul_right (j.factorial * j.factorial)
            (Nat.choose_le_two_pow (2 * j) j)]
        exact_mod_cast hle_nat
      rw [div_pow, div_div]
      exact div_le_div_of_nonneg_left (pow_nonneg (by positivity) _)
        (Nat.cast_pos.mpr (Nat.factorial_pos (2 * j))) hfac2
    have hsub_sum : Summable (fun j : ℕ ↦ (k * s) ^ (2 * j) / ((2 * j).factorial : ℝ)) :=
      (Real.summable_pow_div_factorial (k * s)).comp_injective (fun a b h ↦ by linarith)
    calc
      (∑' j : ℕ, g j k) ≤ ∑' j : ℕ, Real.exp (-ρ * k) *
          ((k * s) ^ (2 * j) / ((2 * j).factorial : ℝ)) :=
        (hg_sum k hk).tsum_le_tsum hterm (hsub_sum.mul_left _)
      _ = Real.exp (-ρ * k) * ∑' j : ℕ, (k * s) ^ (2 * j) / ((2 * j).factorial : ℝ) :=
        tsum_mul_left
      _ ≤ Real.exp (-ρ * k) * ∑' m : ℕ, (k * s) ^ m / (m.factorial : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Summable.tsum_le_tsum_of_inj (fun j ↦ 2 * j) (fun a b h ↦ by linarith)
            (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hsub_sum
            (Real.summable_pow_div_factorial (k * s))) (Real.exp_pos _).le
      _ = Real.exp (-ρ * k) * Real.exp (k * s) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      _ = Real.exp (-(ρ - s) * k) := by rw [← Real.exp_add]; congr 1; ring
  have hg_int : IntegrableOn (fun k : ℝ ↦ ∑' j : ℕ, g j k) (Ioi (0 : ℝ)) := by
    refine (integrableOn_Ioi_exp_neg_mul (sub_pos.mpr hsρ) 0).mono'
      (AEStronglyMeasurable.tsum fun j ↦ (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun k hk ↦ ?_)
    have hnonneg : 0 ≤ ∑' j : ℕ, g j k := tsum_nonneg fun j ↦ by
      dsimp only [g]; have hks_nn : 0 ≤ k * s := mul_nonneg (show 0 < k from hk).le hs.le
      exact mul_nonneg (Real.exp_pos _).le
        (div_nonneg (pow_nonneg (div_nonneg hks_nn zero_le_two) _) (by positivity))
    rw [Real.norm_of_nonneg hnonneg]; exact hg_tsum_le k hk
  have hseries := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (fun j ↦ g j) (fun j ↦ (by fun_prop : Continuous (f j)).aestronglyMeasurable)
    (fun j ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun k hk ↦ by
      have hk_pos : 0 < k := hk; dsimp only [f, g]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg (by positivity) _), abs_of_nonneg (by positivity)])
    (ae_restrict_of_forall_mem measurableSet_Ioi hg_sum) hg_int (ae_of_all _ hsum_k)
  have hterm_int : ∀ j : ℕ,
      (∫ k in Ioi (0 : ℝ), f j k) =
        ρ⁻¹ * (Ring.choose (-1 / 2 : ℝ) j * ((s / ρ) ^ 2) ^ j) := by
    intro j
    have heq : f j = fun k : ℝ ↦
        ((-1 : ℝ) ^ j * (s / 2) ^ (2 * j) / ((j.factorial : ℝ) * (j.factorial : ℝ))) *
          (Real.exp (-ρ * k) * k ^ (2 * j)) := by ext k; dsimp only [f]; ring
    rw [heq, integral_const_mul, integral_Ioi_exp_neg_mul_pow hρ (2 * j), ring_choose_neg_half,
      div_pow, div_pow, div_pow, pow_mul, pow_succ]
    field_simp [two_ne_zero, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)),
      (show (2 : ℝ) ^ (2 * j) ≠ 0 by positivity), (show ρ ^ (2 * j + 1) ≠ 0 by positivity),
      hρ.ne']
    ring
  simp_rw [hterm_int] at hseries
  have hbin : HasSum (fun j : ℕ ↦ Ring.choose (-1 / 2 : ℝ) j * ((s / ρ) ^ 2) ^ j)
      ((1 + (s / ρ) ^ 2) ^ (-1 / 2 : ℝ)) := by
    have hnorm : dist ((s / ρ) ^ 2) 0 < 1 := by
      rw [dist_zero_right, norm_pow, Real.norm_eq_abs, abs_of_pos (div_pos hs hρ)]
      exact pow_lt_one₀ (div_nonneg hs.le hρ.le) ((div_lt_one hρ).mpr hsρ) two_ne_zero
    have heball : (s / ρ) ^ 2 ∈ Metric.eball 0 1 := by
      rw [Metric.mem_eball, edist_dist]; exact ENNReal.ofReal_lt_one.mpr hnorm
    have hps := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -1 / 2)).hasSum heball
    have hcoeff : ∀ n : ℕ, (binomialSeries ℝ (-1 / 2)).coeff n = Ring.choose (-1 / 2 : ℝ) n :=
      fun n ↦ by
        simp only [FormalMultilinearSeries.coeff, binomialSeries_apply, smul_eq_mul,
          List.prod_ofFn, Pi.one_apply, Finset.prod_const_one, mul_one]
    simpa [hcoeff, mul_comm] using hps
  have hval : ρ⁻¹ * ((1 + (s / ρ) ^ 2) ^ (-1 / 2 : ℝ)) = (Real.sqrt (ρ ^ 2 + s ^ 2))⁻¹ := by
    have hrpow : (1 + (s / ρ) ^ 2) ^ (-1 / 2 : ℝ) = (Real.sqrt (1 + (s / ρ) ^ 2))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]; congr 1; norm_num
    rw [hrpow, ← mul_inv_rev, mul_comm (Real.sqrt (1 + (s / ρ) ^ 2)) ρ]; congr 1
    calc
      ρ * Real.sqrt (1 + (s / ρ) ^ 2)
          = Real.sqrt (ρ ^ 2) * Real.sqrt (1 + (s / ρ) ^ 2) := by rw [Real.sqrt_sq hρ.le]
      _ = Real.sqrt (ρ ^ 2 * (1 + (s / ρ) ^ 2)) := (Real.sqrt_mul (sq_nonneg ρ) _).symm
      _ = Real.sqrt (ρ ^ 2 + s ^ 2) := by congr 1; field_simp [hρ.ne']
  exact (hseries.unique (hbin.mul_left ρ⁻¹)).trans hval

private lemma integral_exp_neg_mul_besselJ_zero {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) :
    ∫ k in Ioi (0 : ℝ), Real.exp (-ρ * k) * Real.besselJ 0 (k * s) =
      (Real.sqrt (ρ ^ 2 + s ^ 2))⁻¹ := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    simp only [U, mem_ofPred_eq, Complex.add_re, Complex.smul_re, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy
    · linarith [mul_pos ha_pos hx, mul_nonneg hb hy.le]
  have hJ0_cont : Continuous (fun k : ℝ ↦ (Real.besselJ 0 (k * s) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_besselJ_zero.comp (by fun_prop))
  let F : ℂ → ℂ := fun z ↦
    ∫ k in Ioi (0 : ℝ), Complex.exp (-z * (k : ℂ)) * (Real.besselJ 0 (k * s) : ℂ)
  let G : ℂ → ℂ := fun z ↦ (z ^ 2 + (s : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))
  have hslit : ∀ z ∈ U, z ^ 2 + (s : ℂ) ^ 2 ∈ Complex.slitPlane := by
    intro z hz; have hz_re : 0 < z.re := hz
    rw [Complex.mem_slitPlane_iff]
    have hre : (z ^ 2 + (s : ℂ) ^ 2).re = z.re ^ 2 - z.im ^ 2 + s ^ 2 := by simp [sq]
    have him : (z ^ 2 + (s : ℂ) ^ 2).im = 2 * z.re * z.im := by simp [sq]; ring
    by_cases him0 : z.im = 0
    · left; rw [hre, him0]; linarith [sq_pos_of_pos hs, sq_pos_of_pos hz_re]
    · right; rw [him]; exact mul_ne_zero (mul_ne_zero two_ne_zero hz_re.ne') him0
  have hF_diff : DifferentiableOn ℂ F U := by
    intro z₀ hz₀; have hz₀_re : 0 < z₀.re := hz₀
    let c : ℝ := z₀.re / 2; have hc : 0 < c := half_pos hz₀_re
    have hF_meas : ∀ᶠ z in 𝓝 z₀,
        AEStronglyMeasurable
          (fun k : ℝ ↦ Complex.exp (-z * (k : ℂ)) * (Real.besselJ 0 (k * s) : ℂ))
          (volume.restrict (Ioi (0 : ℝ))) :=
      Eventually.of_forall fun z ↦
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          hJ0_cont).aestronglyMeasurable
    have hF_int : Integrable
        (fun k : ℝ ↦ Complex.exp (-z₀ * (k : ℂ)) * (Real.besselJ 0 (k * s) : ℂ))
        (volume.restrict (Ioi (0 : ℝ))) := by
      refine (integrableOn_Ioi_exp_neg_mul hz₀_re 0).mono'
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          hJ0_cont).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun k _ ↦ ?_)
      rw [norm_mul, Complex.norm_exp, show (-z₀ * (k : ℂ)).re = -z₀.re * k by simp,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_besselJ_zero_le_one (k * s))
    have hF'_meas : AEStronglyMeasurable
        (fun k : ℝ ↦ -(k : ℂ) * Complex.exp (-z₀ * (k : ℂ)) * (Real.besselJ 0 (k * s) : ℂ))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (((Complex.continuous_ofReal.neg).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
        hJ0_cont).aestronglyMeasurable
    have hderiv_le : ∀ᵐ k : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ∀ z ∈ Metric.ball z₀ c,
        ‖-(k : ℂ) * Complex.exp (-z * (k : ℂ)) * (Real.besselJ 0 (k * s) : ℂ)‖ ≤
          k * Real.exp (-c * k) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun k hk z hz ↦ ?_
      have hk_pos : 0 < k := hk
      have hdist : |z.re - z₀.re| < c := (Complex.abs_re_le_norm (z - z₀)).trans_lt
        (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
      have hz_re : c < z.re := by dsimp only [c] at hdist ⊢; linarith [(abs_lt.mp hdist).1]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hk_pos.le,
        Complex.norm_exp, show (-z * (k : ℂ)).re = -z.re * k by simp,
        Complex.norm_real, Real.norm_eq_abs]
      calc
        k * Real.exp (-z.re * k) * |Real.besselJ 0 (k * s)|
            ≤ k * Real.exp (-z.re * k) * 1 :=
              mul_le_mul_of_nonneg_left (abs_besselJ_zero_le_one (k * s)) (by positivity)
        _ ≤ k * Real.exp (-c * k) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hk_pos.le
    have hdiff_pt : ∀ᵐ k : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ∀ z ∈ Metric.ball z₀ c,
        HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (k : ℂ)) * (Real.besselJ 0 (k * s) : ℂ))
          (-(k : ℂ) * Complex.exp (-z * (k : ℂ)) * (Real.besselJ 0 (k * s) : ℂ)) z := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun k _ z _ ↦ ?_
      convert (((hasDerivAt_id' z).neg.mul_const (k : ℂ)).cexp.mul_const
        (Real.besselJ 0 (k * s) : ℂ)) using 1; simp only [Pi.neg_apply]; ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (z : ℂ) (k : ℝ) ↦ Complex.exp (-z * (k : ℂ)) * (Real.besselJ 0 (k * s) : ℂ))
      (F' := fun (z : ℂ) (k : ℝ) ↦
        -(k : ℂ) * Complex.exp (-z * (k : ℂ)) * (Real.besselJ 0 (k * s) : ℂ))
      (Metric.ball_mem_nhds z₀ hc) hF_meas hF_int hF'_meas
      hderiv_le (integrableOn_Ioi_mul_exp_neg_mul hc)
      hdiff_pt).2.differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G U := fun z hz ↦
    ((((differentiableAt_id (𝕜 := ℂ) (x := z)).pow 2).add (differentiableAt_const _)).cpow_const
      (hslit z hz)).differentiableWithinAt
  have hF_ofReal : ∀ r : ℝ, F (r : ℂ) =
      (((∫ k in Ioi (0 : ℝ), Real.exp (-r * k) * Real.besselJ 0 (k * s) : ℝ) : ℂ)) := by
    intro r; dsimp only [F]
    have hofR : (∫ k in Ioi (0 : ℝ), ((Real.exp (-r * k) * Real.besselJ 0 (k * s) : ℝ) : ℂ)) =
        (((∫ k in Ioi (0 : ℝ), Real.exp (-r * k) * Real.besselJ 0 (k * s) : ℝ) : ℂ)) :=
      integral_ofReal
    rw [← hofR]; refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
  have hG_ofReal : ∀ r : ℝ, G (r : ℂ) = (((Real.sqrt (r ^ 2 + s ^ 2))⁻¹ : ℝ) : ℂ) := by
    intro r; dsimp only [G]; have hpos : 0 < r ^ 2 + s ^ 2 := by positivity
    rw [show ((r : ℂ) ^ 2 + (s : ℂ) ^ 2) = ((r ^ 2 + s ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      show -(1 / 2 : ℂ) = (((-(1 : ℝ) / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hpos.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]; congr 2; norm_num
  let z₀ : ℂ := ((s + 1 : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ U := by simp only [U, z₀, mem_ofPred_eq, Complex.ofReal_re]; linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, F z = G z := by
    let seq : ℕ → ℂ := fun n ↦ ((s + 1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have htend : Tendsto seq atTop (𝓝[≠] z₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have hlim : Tendsto (fun n : ℕ ↦ s + 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (s + 1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        have hcomp : Tendsto (fun n : ℕ ↦ ((s + 1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
            (𝓝 ((s + 1 + 0 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp hlim
        simpa [seq, z₀] using hcomp
      · intro heq
        have hre := congrArg Complex.re heq
        simp only [seq, z₀, Complex.ofReal_re] at hre
        linarith [show 0 < 1 / ((n : ℝ) + 1) from one_div_pos.mpr (by positivity)]
    have hall : ∀ᶠ n : ℕ in atTop, F (seq n) = G (seq n) :=
      Filter.Eventually.of_forall fun n : ℕ ↦ by
        dsimp only [seq]; rw [hF_ofReal, hG_ofReal, integral_exp_neg_mul_besselJ_zero_of_lt hs
          (by linarith [show 0 < 1 / ((n : ℝ) + 1) from one_div_pos.mpr (by positivity)])]
    have hall' : ∃ᶠ z in Filter.map seq atTop, F z = G z := hall.frequently
    exact hall'.filter_mono htend
  have hFG := (hF_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hG_diff.analyticOnNhd hU_open) hU_conv.isPreconnected hz₀_mem hfreq
    (by change 0 < (ρ : ℂ).re; simpa using hρ)
  rw [hF_ofReal, hG_ofReal] at hFG; exact Complex.ofReal_injective hFG

private lemma norm_one_sub_exp_div_mul_besselJ_zero_le {s r k : ℝ}
    (hs : 0 < s) (hr : 0 ≤ r) (hk : 0 < k) :
    ‖((1 - Real.exp (-r * k)) / k) * Real.besselJ 0 (k * s)‖ ≤
      if k ≤ s⁻¹ then r else
        ((Classical.choose exists_bound_sqrt_mul_besselJ_zero) / Real.sqrt s) *
          k ^ (-(3 : ℝ) / 2) := by
  have hC_spec := Classical.choose_spec exists_bound_sqrt_mul_besselJ_zero
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hk]
  have hnum1 : 0 ≤ 1 - Real.exp (-r * k) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  split_ifs with hle
  · have hnum2 : 1 - Real.exp (-r * k) ≤ r * k := by linarith [Real.add_one_le_exp (-r * k)]
    have hq : |1 - Real.exp (-r * k)| / k ≤ r := by
      rw [abs_of_nonneg hnum1, div_le_iff₀ hk]; linarith
    exact (mul_le_mul hq (abs_besselJ_zero_le_one (k * s)) (abs_nonneg _) hr).trans (mul_one _).le
  · push Not at hle
    have hks_ge : 1 ≤ k * s := by
      have h1 : 1 ≤ s * k := by simpa using (inv_mul_le_iff₀ hs).mp (by simpa using hle.le)
      linarith
    have hnum2 : |1 - Real.exp (-r * k)| ≤ 1 := by
      rw [abs_of_nonneg hnum1]; linarith [Real.exp_pos (-r * k)]
    have hJ := hC_spec.2 (k * s) hks_ge
    rw [Real.sqrt_mul hk.le] at hJ
    calc
      (|1 - Real.exp (-r * k)| / k) * |Real.besselJ 0 (k * s)|
          ≤ (1 / k) * (Classical.choose exists_bound_sqrt_mul_besselJ_zero /
              (Real.sqrt k * Real.sqrt s)) :=
            mul_le_mul (div_le_div_of_nonneg_right hnum2 hk.le) hJ (abs_nonneg _) (by positivity)
      _ = (Classical.choose exists_bound_sqrt_mul_besselJ_zero / Real.sqrt s) *
            k ^ (-(3 : ℝ) / 2) := by
            rw [one_div, ← Real.rpow_neg_one, Real.sqrt_eq_rpow, div_eq_mul_inv, mul_inv,
              ← Real.rpow_neg hk.le, ← mul_assoc, mul_comm (k ^ (-(1 : ℝ))), ← mul_assoc,
              mul_assoc (Classical.choose exists_bound_sqrt_mul_besselJ_zero),
              ← Real.rpow_add hk, ← div_eq_mul_inv]; norm_num; ring

private lemma integrableOn_one_sub_exp_div_mul_besselJ_zero {s ρ : ℝ} (hs : 0 < s) (hρ : 0 ≤ ρ) :
    IntegrableOn (fun k : ℝ ↦ ((1 - Real.exp (-ρ * k)) / k) * Real.besselJ 0 (k * s))
      (Ioi (0 : ℝ)) := by
  have hs_inv : 0 < s⁻¹ := inv_pos.mpr hs
  have haes : AEStronglyMeasurable
      (fun k : ℝ ↦ ((1 - Real.exp (-ρ * k)) / k) * Real.besselJ 0 (k * s)) volume :=
    (((measurable_const.sub (by fun_prop)).div measurable_id).mul
      (continuous_besselJ_zero.comp
        (continuous_id.mul continuous_const)).measurable).aestronglyMeasurable
  rw [← Ioc_union_Ioi_eq_Ioi hs_inv.le]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := ρ)).mono' haes.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioc fun k hk ↦ ?_)
    have hle := norm_one_sub_exp_div_mul_besselJ_zero_le hs hρ hk.1
    rw [ite_eq_left hk.2] at hle; exact hle
  · refine ((integrableOn_Ioi_rpow_of_lt (show (-(3 : ℝ) / 2) < -1 by norm_num)
      hs_inv).const_mul _).mono' (g := fun k : ℝ ↦
        ((Classical.choose exists_bound_sqrt_mul_besselJ_zero) / Real.sqrt s) *
          k ^ (-(3 : ℝ) / 2)) haes.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioi fun k hk ↦ ?_)
    have hle := norm_one_sub_exp_div_mul_besselJ_zero_le hs hρ (lt_trans hs_inv hk)
    rw [ite_eq_right (not_le.mpr hk)] at hle; exact hle

/-- Hankel–Laplace inverse hyperbolic sine integral:
`∫₀^∞ ((1 - e^{-ρ k}) / k) J₀(k s) dk = arsinh(ρ / s)` for `0 < s` and `0 ≤ ρ`. -/
theorem integral_one_sub_exp_div_mul_besselJ_zero {s ρ : ℝ} (hs : 0 < s) (hρ : 0 ≤ ρ) :
    ∫ k in Ioi (0 : ℝ), ((1 - Real.exp (-ρ * k)) / k) * Real.besselJ 0 (k * s) =
      Real.arsinh (ρ / s) := by
  let Φ : ℝ → ℝ := fun r ↦
    ∫ k in Ioi (0 : ℝ), ((1 - Real.exp (-r * k)) / k) * Real.besselJ 0 (k * s)
  let Ψ : ℝ → ℝ := fun r ↦ Real.arsinh (r / s)
  have hΦ_cont0 : ContinuousWithinAt Φ (Ici (0 : ℝ)) 0 := by
    have hs_inv : 0 < s⁻¹ := inv_pos.mpr hs
    let C0 : ℝ := Classical.choose exists_bound_sqrt_mul_besselJ_zero
    let B : ℝ → ℝ := fun k ↦ if k ≤ s⁻¹ then 1 else (C0 / Real.sqrt s) * k ^ (-(3 : ℝ) / 2)
    have hB_int : Integrable B (volume.restrict (Ioi (0 : ℝ))) := by
      change IntegrableOn B (Ioi (0 : ℝ)); rw [← Ioc_union_Ioi_eq_Ioi hs_inv.le]
      have hB1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 s⁻¹) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))
      have hB2 : IntegrableOn (fun k : ℝ ↦ (C0 / Real.sqrt s) * k ^ (-(3 : ℝ) / 2)) (Ioi s⁻¹) :=
        (integrableOn_Ioi_rpow_of_lt (show (-(3 : ℝ) / 2) < -1 by norm_num) hs_inv).const_mul _
      refine IntegrableOn.union
        (hB1.congr_fun (fun k hk ↦ by dsimp only [B]; rw [ite_eq_left hk.2]) measurableSet_Ioc)
        (hB2.congr_fun (fun k hk ↦ by dsimp only [B]; rw [ite_eq_right (not_le.mpr hk)])
          measurableSet_Ioi)
    have hcw : ContinuousWithinAt Φ (Icc (0 : ℝ) 1) 0 := by
      refine continuousWithinAt_of_dominated
        (Eventually.of_forall fun r ↦
          (((measurable_const.sub (by fun_prop)).div measurable_id).mul
            (continuous_besselJ_zero.comp
              (continuous_id.mul continuous_const)).measurable).aestronglyMeasurable)
        ?_ hB_int (Eventually.of_forall fun k ↦
          (Continuous.continuousAt (by fun_prop : Continuous fun x : ℝ ↦
            ((1 - Real.exp (-x * k)) / k) * Real.besselJ 0 (k * s))).continuousWithinAt)
      filter_upwards [self_mem_nhdsWithin] with r hr
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun k hk ↦ ?_
      have hle := norm_one_sub_exp_div_mul_besselJ_zero_le hs hr.1 hk
      dsimp only [B, C0]
      split_ifs with hk_le
      · rw [ite_eq_left hk_le] at hle; exact hle.trans hr.2
      · rw [ite_eq_right hk_le] at hle; exact hle
    exact hcw.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
  have hΦ_deriv : ∀ r : ℝ, 0 < r → HasDerivAt Φ ((Real.sqrt (r ^ 2 + s ^ 2))⁻¹) r := by
    intro r hr; let c : ℝ := r / 2; have hc : 0 < c := half_pos hr
    have hF_meas : ∀ᶠ x in 𝓝 r,
        AEStronglyMeasurable
          (fun k : ℝ ↦ ((1 - Real.exp (-x * k)) / k) * Real.besselJ 0 (k * s))
          (volume.restrict (Ioi (0 : ℝ))) :=
      Eventually.of_forall fun x ↦
        (((measurable_const.sub (by fun_prop)).div measurable_id).mul
          (continuous_besselJ_zero.comp
            (continuous_id.mul continuous_const)).measurable).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable
        (fun k : ℝ ↦ Real.exp (-r * k) * Real.besselJ 0 (k * s))
        (volume.restrict (Ioi (0 : ℝ))) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_besselJ_zero.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
    have hderiv_le : ∀ᵐ k : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ∀ x ∈ Metric.ball r c,
        ‖Real.exp (-x * k) * Real.besselJ 0 (k * s)‖ ≤ Real.exp (-c * k) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun k hk x hx ↦ ?_
      have hk_pos : 0 < k := hk
      have hdist : |x - r| < c := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
      have hx_gt : c < x := by dsimp only [c] at hdist ⊢; linarith [(abs_lt.mp hdist).1]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (abs_besselJ_zero_le_one (k * s))
        (Real.exp_pos _).le).trans
        (by rw [mul_one]; exact Real.exp_le_exp.mpr (by nlinarith))
    have hdiff_pt : ∀ᵐ k : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ∀ x ∈ Metric.ball r c,
        HasDerivAt (fun y : ℝ ↦ ((1 - Real.exp (-y * k)) / k) * Real.besselJ 0 (k * s))
          (Real.exp (-x * k) * Real.besselJ 0 (k * s)) x := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun k hk x _ ↦ ?_
      have hd1 : HasDerivAt (fun y : ℝ ↦ -y * k) (-k) x := by
        simpa using ((hasDerivAt_id' x).neg.mul_const k)
      refine (((hd1.exp.const_sub 1).div_const k).mul_const (Real.besselJ 0 (k * s))).congr_deriv ?_
      field_simp [(show 0 < k from hk).ne']
    have hhd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x k ↦ ((1 - Real.exp (-x * k)) / k) * Real.besselJ 0 (k * s))
      (F' := fun x k ↦ Real.exp (-x * k) * Real.besselJ 0 (k * s))
      (Metric.ball_mem_nhds r hc) hF_meas
      (integrableOn_one_sub_exp_div_mul_besselJ_zero hs hr.le) hF'_meas
      hderiv_le (integrableOn_Ioi_exp_neg_mul hc 0) hdiff_pt).2
    rw [integral_exp_neg_mul_besselJ_zero hs hr] at hhd; exact hhd
  have hΨ_deriv : ∀ r : ℝ, HasDerivAt Ψ ((Real.sqrt (r ^ 2 + s ^ 2))⁻¹) r := by
    intro r
    refine ((Real.hasDerivAt_arsinh (r / s)).comp r ((hasDerivAt_id' r).div_const s)).congr_deriv ?_
    rw [one_div, ← mul_inv_rev]; congr 1
    calc
      s * Real.sqrt (1 + (r / s) ^ 2)
          = Real.sqrt (s ^ 2) * Real.sqrt (1 + (r / s) ^ 2) := by rw [Real.sqrt_sq hs.le]
      _ = Real.sqrt (s ^ 2 * (1 + (r / s) ^ 2)) := (Real.sqrt_mul (sq_nonneg s) _).symm
      _ = Real.sqrt (r ^ 2 + s ^ 2) := by congr 1; field_simp [hs.ne']; ring
  have hanti : ∀ (f : ℝ → ℝ), ContinuousWithinAt f (Ici 0) 0 →
      (∀ r : ℝ, 0 < r → HasDerivAt f 0 r) → AntitoneOn f (Ici 0) :=
    fun f hf0 hfd ↦ antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun r hr ↦ (eq_or_lt_of_le hr).elim (fun h ↦ h ▸ hf0)
        (fun h ↦ (hfd r h).continuousAt.continuousWithinAt))
      (fun r hr ↦ (hfd r (by simpa using hr)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by rw [(hfd r (by simpa using hr)).deriv])
  have hle1 := hanti (fun r ↦ Φ r - Ψ r)
    (hΦ_cont0.sub (hΨ_deriv 0).continuousAt.continuousWithinAt)
    (fun r hr ↦ ((hΦ_deriv r hr).sub (hΨ_deriv r)).congr_deriv (sub_self _))
    (le_rfl : (0 : ℝ) ∈ Ici 0) hρ hρ
  have hle2 := hanti (fun r ↦ Ψ r - Φ r)
    ((hΨ_deriv 0).continuousAt.continuousWithinAt.sub hΦ_cont0)
    (fun r hr ↦ ((hΨ_deriv r).sub (hΦ_deriv r hr)).congr_deriv (sub_self _))
    (le_rfl : (0 : ℝ) ∈ Ici 0) hρ hρ
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
  change Φ ρ = Ψ ρ; linarith

/-! ### Section 4: Cylindrical Inverse-Laplacian Identities -/

/-- Cylindrical Bessel inverse-Laplacian integral for the non-delta source term
`a(1 - a²)(z' - b) / [s'² + a²(z' - b)²]^{3/2}` after radial `s'`-integration. -/
@[expose] def besselInvLaplacianNonDelta (a b s z : ℝ) : ℝ :=
  (a * (a ^ 2 - 1) / (2 * |a|)) *
    ∫ k in Ioi (0 : ℝ), Real.besselJ 0 (k * s) *
      ∫ z' : ℝ, Real.sign (z' - b) * Real.exp (-k * |z - z'| - |a * (z' - b)| * k)

/-- Defining formula for `besselInvLaplacianNonDelta`. -/
lemma besselInvLaplacianNonDelta_def (a b s z : ℝ) :
    besselInvLaplacianNonDelta a b s z =
      (a * (a ^ 2 - 1) / (2 * |a|)) *
        ∫ k in Ioi (0 : ℝ), Real.besselJ 0 (k * s) *
          ∫ z' : ℝ, Real.sign (z' - b) * Real.exp (-k * |z - z'| - |a * (z' - b)| * k) :=
  rfl

/-- Cylindrical Bessel inverse-Laplacian integral for the axis line-delta source term
`-sgn[a(z' - b)] δ(s') / s'`. -/
@[expose] def besselInvLaplacianDelta (a b s z : ℝ) : ℝ :=
  (Real.sign a / 2) *
    ∫ k in Ioi (0 : ℝ), Real.besselJ 0 (k * s) *
      ∫ z' : ℝ, Real.sign (z' - b) * Real.exp (-k * |z - z'|)

/-- Defining formula for `besselInvLaplacianDelta`. -/
lemma besselInvLaplacianDelta_def (a b s z : ℝ) :
    besselInvLaplacianDelta a b s z =
      (Real.sign a / 2) *
        ∫ k in Ioi (0 : ℝ), Real.besselJ 0 (k * s) *
          ∫ z' : ℝ, Real.sign (z' - b) * Real.exp (-k * |z - z'|) :=
  rfl

private lemma div_abs_eq_sign {a : ℝ} (ha : a ≠ 0) : a / |a| = Real.sign a := by
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · rw [abs_of_neg hlt, Real.sign_of_neg hlt, div_neg_self ha]
  · rw [abs_of_pos hgt, Real.sign_of_pos hgt, div_self ha]

private lemma sign_mul_arsinh_abs_mul (a x : ℝ) :
    Real.sign a * Real.arsinh (|a| * x) = Real.arsinh (a * x) := by
  rcases lt_trichotomy a 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt, show -a * x = -(a * x) by ring, Real.arsinh_neg]; ring
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt, one_mul]

private lemma integral_besselJ_zero_sub_exp_div {s r₁ r₂ : ℝ}
    (hs : 0 < s) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    (∫ k in Ioi (0 : ℝ), (((1 - Real.exp (-r₁ * k)) / k) * Real.besselJ 0 (k * s) -
      ((1 - Real.exp (-r₂ * k)) / k) * Real.besselJ 0 (k * s))) =
    Real.arsinh (r₁ / s) - Real.arsinh (r₂ / s) := by
  rw [integral_sub (integrableOn_one_sub_exp_div_mul_besselJ_zero hs hr₁)
    (integrableOn_one_sub_exp_div_mul_besselJ_zero hs hr₂),
    integral_one_sub_exp_div_mul_besselJ_zero hs hr₁,
    integral_one_sub_exp_div_mul_besselJ_zero hs hr₂]

/-- Closed-form evaluation of `besselInvLaplacianNonDelta`:
for `a ≠ 0`, `a² ≠ 1`, `0 < s`, and `z ≠ b`,
`besselInvLaplacianNonDelta a b s z = arsinh(a(z - b)/s) - sgn(a) arsinh((z - b)/s)`. -/
theorem besselInvLaplacianNonDelta_eq {a b s z : ℝ}
    (ha0 : a ≠ 0) (ha1 : a ^ 2 ≠ 1) (hs : 0 < s) (hzb : z ≠ b) :
    besselInvLaplacianNonDelta a b s z =
      Real.arsinh (a * (z - b) / s) - Real.sign a * Real.arsinh ((z - b) / s) := by
  rw [besselInvLaplacianNonDelta_def]
  have ha1' : a ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ha1; have habs_ne : |a| ≠ 0 := abs_ne_zero.mpr ha0
  have hpre : (a * (a ^ 2 - 1) / (2 * |a|)) * (2 / (a ^ 2 - 1)) = Real.sign a := by
    rw [show (a * (a ^ 2 - 1) / (2 * |a|)) * (2 / (a ^ 2 - 1)) = a / |a| by
      field_simp [ha1', habs_ne]]; exact div_abs_eq_sign ha0
  have hstep :
      (∫ k in Ioi (0 : ℝ), Real.besselJ 0 (k * s) *
        ∫ z' : ℝ, Real.sign (z' - b) * Real.exp (-k * |z - z'| - |a * (z' - b)| * k)) =
      (2 / (a ^ 2 - 1)) * (Real.arsinh (|a| * (z - b) / s) - Real.arsinh ((z - b) / s)) := by
    rcases lt_or_gt_of_ne hzb with hlt | hgt
    · have hbz : 0 < b - z := sub_pos.mpr hlt; have habz := mul_nonneg (abs_nonneg a) hbz.le
      have hcongr : (∫ k in Ioi (0 : ℝ), Real.besselJ 0 (k * s) *
            ∫ z' : ℝ, Real.sign (z' - b) * Real.exp (-k * |z - z'| - |a * (z' - b)| * k)) =
          (2 / (a ^ 2 - 1)) * ∫ k in Ioi (0 : ℝ),
            (((1 - Real.exp (-(b - z) * k)) / k) * Real.besselJ 0 (k * s) -
              ((1 - Real.exp (-(|a| * (b - z)) * k)) / k) * Real.besselJ 0 (k * s)) := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
        have hk_pos : 0 < k := hk
        rw [integral_sign_mul_exp_neg_abs hk_pos ha1 hzb, ite_eq_right (not_lt.mpr hlt.le),
          show -|a| * (b - z) * k = -(|a| * (b - z)) * k by ring]; field_simp [hk_pos.ne', ha1']
      rw [hcongr, integral_besselJ_zero_sub_exp_div hs hbz.le habz,
        show (b - z) / s = -((z - b) / s) by ring, Real.arsinh_neg,
        show |a| * (b - z) / s = -(|a| * (z - b) / s) by ring, Real.arsinh_neg]; ring
    · have hzb' : 0 < z - b := sub_pos.mpr hgt; have hazb := mul_nonneg (abs_nonneg a) hzb'.le
      have hcongr : (∫ k in Ioi (0 : ℝ), Real.besselJ 0 (k * s) *
            ∫ z' : ℝ, Real.sign (z' - b) * Real.exp (-k * |z - z'| - |a * (z' - b)| * k)) =
          (2 / (a ^ 2 - 1)) * ∫ k in Ioi (0 : ℝ),
            (((1 - Real.exp (-(|a| * (z - b)) * k)) / k) * Real.besselJ 0 (k * s) -
              ((1 - Real.exp (-(z - b) * k)) / k) * Real.besselJ 0 (k * s)) := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
        have hk_pos : 0 < k := hk
        rw [integral_sign_mul_exp_neg_abs hk_pos ha1 hzb, ite_eq_left hgt,
          show -|a| * (z - b) * k = -(|a| * (z - b)) * k by ring]; field_simp [hk_pos.ne', ha1']
      rw [hcongr, integral_besselJ_zero_sub_exp_div hs hazb hzb'.le]
  rw [hstep, ← mul_assoc, hpre, mul_sub,
    show |a| * (z - b) / s = |a| * ((z - b) / s) by ring, sign_mul_arsinh_abs_mul]; congr 2; ring

/-- Closed-form evaluation of `besselInvLaplacianDelta`:
for `0 < s`, `besselInvLaplacianDelta a b s z = sgn(a) arsinh((z - b) / s)`. -/
theorem besselInvLaplacianDelta_eq (a b : ℝ) {s : ℝ} (hs : 0 < s) (z : ℝ) :
    besselInvLaplacianDelta a b s z = Real.sign a * Real.arsinh ((z - b) / s) := by
  rw [besselInvLaplacianDelta_def]
  have hcongr : (∫ k in Ioi (0 : ℝ), Real.besselJ 0 (k * s) *
        ∫ z' : ℝ, Real.sign (z' - b) * Real.exp (-k * |z - z'|)) =
      (2 * Real.sign (z - b)) * ∫ k in Ioi (0 : ℝ),
        ((1 - Real.exp (-|z - b| * k)) / k) * Real.besselJ 0 (k * s) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
    have hk_pos : 0 < k := hk
    rw [integral_sign_mul_exp_neg_abs_zero b z hk_pos, show -k * |z - b| = -|z - b| * k by ring]
    field_simp [hk_pos.ne']
  rw [hcongr, integral_one_sub_exp_div_mul_besselJ_zero hs (abs_nonneg _), ← mul_assoc,
    show (Real.sign a / 2) * (2 * Real.sign (z - b)) = Real.sign a * Real.sign (z - b) by ring,
    mul_assoc]; congr 1
  have habs : |z - b| / s = |(z - b) / s| := by rw [abs_div, abs_of_pos hs]
  have hsign : Real.sign (z - b) = Real.sign ((z - b) / s) := by
    rcases lt_trichotomy (z - b) 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg hlt, Real.sign_of_neg (div_neg_of_neg_of_pos hlt hs)]
    · simp [heq]
    · rw [Real.sign_of_pos hgt, Real.sign_of_pos (div_pos hgt hs)]
  rw [habs, hsign, ← mul_one |(z - b) / s|, sign_mul_arsinh_abs_mul, mul_one]

/-- Total cylindrical inverse-Laplacian identity (Eqs. (15)–(16)):
for `a ≠ 0`, `a² ≠ 1`, `0 < s`, and `z ≠ b`,
`besselInvLaplacianNonDelta a b s z + besselInvLaplacianDelta a b s z = arsinh(a(z - b)/s)`. -/
theorem besselInvLaplacian_sum_eq {a b s z : ℝ}
    (ha0 : a ≠ 0) (ha1 : a ^ 2 ≠ 1) (hs : 0 < s) (hzb : z ≠ b) :
    besselInvLaplacianNonDelta a b s z + besselInvLaplacianDelta a b s z =
      Real.arsinh (a * (z - b) / s) := by
  rw [besselInvLaplacianNonDelta_eq ha0 ha1 hs hzb, besselInvLaplacianDelta_eq a b hs z]; ring

end Papers.arxiv_2509_00282
end
