module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cauchy/Poisson Oscillatory Integrals and Asymptotic Bounds

Exact evaluation and asymptotic tail, linear, and quadratic remainder bounds for the
one-dimensional oscillatory Cauchy/Poisson integrals arising in Section 3.2 of Alexey Elokhin,
*Asymptotics for a class of singular integrals of quotients with highly degenerate denominators*
(`arXiv:2509.21604v1`).

## Main declarations

* `Papers.arxiv_2509_21604.integrable_cos_div_sq_add_one`: global integrability of
  `v ↦ Real.cos (ρ * v) / (v ^ 2 + 1)` on `ℝ`.
* `Papers.arxiv_2509_21604.integral_cos_div_sq_add_one`: exact Fourier evaluation
  `∫ v : ℝ, Real.cos (ρ * v) / (v ^ 2 + 1) = Real.pi * Real.exp (-|ρ|)`.
* `Papers.arxiv_2509_21604.abs_setIntegral_cos_div_sq_add_one_Ioi_le` and
  `Papers.arxiv_2509_21604.abs_setIntegral_cos_div_sq_add_one_Iic_le`: tail bounds `≤ R⁻¹`
  on `(R, ∞)` and `(-∞, -R]` for `R > 0`.
* `Papers.arxiv_2509_21604.abs_intervalIntegral_cos_div_sq_add_sq_sub_le`: leading-term
  approximation on `[a, b]` (`a < 0 < b`) with error `≤ |a|⁻¹ + b⁻¹` (`\eqref{Yint_def}`).
* `Papers.arxiv_2509_21604.abs_intervalIntegral_mul_cos_div_sq_add_sq_le`: logarithmic
  odd-symmetry bound `≤ |Real.log (b / |a|)|` for the linear numerator term.
* `Papers.arxiv_2509_21604.abs_intervalIntegral_rem_sq_cos_div_sq_add_sq_le`: bound
  `≤ M * (b - a)` for the quadratic remainder integral (`\eqref{Yint_diff}`).

## Source correspondence

* Section 3.2 (`\eqref{Yint_def}`–`\eqref{Yint_diff}`):
  `integrals_en_7_.tex` lines 444–474.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set intervalIntegral
open scoped FourierTransform Real RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2509_21604

/-! ### Exact Fourier evaluation of `\int_{-\infty}^{\infty} \frac{\cos(\rho v)}{v^2 + 1}\,dv` -/

private def laplaceKernel (t : ℝ) : ℂ :=
  (Real.exp (-2 * Real.pi * |t|) : ℝ)

private lemma continuous_laplaceKernel : Continuous laplaceKernel := by
  unfold laplaceKernel
  fun_prop

private lemma laplaceKernel_integrand_Ioi_eq (v : ℝ) :
    EqOn (fun t : ℝ ↦ 𝐞 (-(t * v)) • laplaceKernel t)
      (fun t : ℝ ↦ Complex.exp ((-2 * Real.pi * (1 + v * Complex.I)) * t)) (Ioi 0) := by
  intro t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  simp only [laplaceKernel, Circle.smul_def, Real.fourierChar_apply, abs_of_nonneg ht0,
    Complex.ofReal_exp, ← Complex.exp_add, smul_eq_mul]
  congr 1
  push_cast
  ring

private lemma laplaceKernel_integrand_Iic_eq (v : ℝ) :
    EqOn (fun t : ℝ ↦ 𝐞 (-(t * v)) • laplaceKernel t)
      (fun t : ℝ ↦ Complex.exp ((2 * Real.pi * (1 - v * Complex.I)) * t)) (Iic 0) := by
  intro t ht
  have ht0 : t ≤ 0 := ht
  simp only [laplaceKernel, Circle.smul_def, Real.fourierChar_apply, abs_of_nonpos ht0,
    Complex.ofReal_exp, ← Complex.exp_add, smul_eq_mul]
  congr 1
  push_cast
  ring

private lemma re_neg_two_pi_mul_one_add_I_lt_zero (v : ℝ) :
    (-2 * (Real.pi : ℂ) * (1 + v * Complex.I)).re < 0 := by
  have hre : (-2 * (Real.pi : ℂ) * (1 + v * Complex.I)).re = -2 * Real.pi := by
    simp [mul_add]
  rw [hre]
  linarith [Real.pi_pos]

private lemma re_two_pi_mul_one_sub_I_pos (v : ℝ) :
    0 < (2 * (Real.pi : ℂ) * (1 - v * Complex.I)).re := by
  have hre : (2 * (Real.pi : ℂ) * (1 - v * Complex.I)).re = 2 * Real.pi := by
    simp [mul_sub]
  rw [hre]
  linarith [Real.pi_pos]

private lemma integrable_laplaceKernel : Integrable laplaceKernel := by
  have h0 : (fun t : ℝ ↦ 𝐞 (-(t * (0 : ℝ))) • laplaceKernel t) = laplaceKernel := by
    ext t
    simp
  rw [← h0, ← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, ?_⟩
  · exact (integrableOn_exp_mul_complex_Iic (re_two_pi_mul_one_sub_I_pos 0) 0).congr_fun
      (laplaceKernel_integrand_Iic_eq 0).symm measurableSet_Iic
  · exact (integrableOn_exp_mul_complex_Ioi (re_neg_two_pi_mul_one_add_I_lt_zero 0) 0).congr_fun
      (laplaceKernel_integrand_Ioi_eq 0).symm measurableSet_Ioi

private lemma fourier_laplaceKernel (v : ℝ) :
    𝓕 laplaceKernel v = (((Real.pi * (1 + v ^ 2))⁻¹ : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq]
  have hIic : IntegrableOn (fun t : ℝ ↦ 𝐞 (-(t * v)) • laplaceKernel t) (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic (re_two_pi_mul_one_sub_I_pos v) 0).congr_fun
      (laplaceKernel_integrand_Iic_eq v).symm measurableSet_Iic
  have hIoi : IntegrableOn (fun t : ℝ ↦ 𝐞 (-(t * v)) • laplaceKernel t) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (re_neg_two_pi_mul_one_add_I_lt_zero v) 0).congr_fun
      (laplaceKernel_integrand_Ioi_eq v).symm measurableSet_Ioi
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic hIoi,
    setIntegral_congr_fun measurableSet_Iic (laplaceKernel_integrand_Iic_eq v),
    setIntegral_congr_fun measurableSet_Ioi (laplaceKernel_integrand_Ioi_eq v),
    integral_exp_mul_complex_Iic (re_two_pi_mul_one_sub_I_pos v) 0,
    integral_exp_mul_complex_Ioi (re_neg_two_pi_mul_one_add_I_lt_zero v) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : (1 - (v : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp at this
  have h2 : (1 + (v : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp at this
  have hsq : (1 + (v : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : (1 + v ^ 2 : ℝ) ≠ 0)
  push_cast
  field_simp [hpi, h1, h2, hsq]
  ring_nf
  simp [Complex.I_sq]

private lemma integrable_fourier_laplaceKernel : Integrable (𝓕 laplaceKernel) := by
  have heq : 𝓕 laplaceKernel =
      fun v : ℝ ↦ Complex.ofRealCLM (Real.pi⁻¹ * (1 + v ^ 2)⁻¹) := by
    ext v
    rw [fourier_laplaceKernel]
    simp [mul_comm]
  rw [heq]
  exact Complex.ofRealCLM.integrable_comp (integrable_inv_one_add_sq.const_mul Real.pi⁻¹)

/-- For every real frequency `ρ`, the oscillatory Cauchy density
`v ↦ Real.cos (ρ * v) / (v ^ 2 + 1)` is Bochner integrable on `ℝ`. -/
theorem integrable_cos_div_sq_add_one (ρ : ℝ) :
    Integrable (fun v : ℝ ↦ Real.cos (ρ * v) / (v ^ 2 + 1)) := by
  refine integrable_inv_one_add_sq.mono' ?_ ?_
  · refine (Continuous.div (by fun_prop) (by fun_prop) (fun v ↦ by positivity)).aestronglyMeasurable
  · filter_upwards with v
    have hden : 0 < v ^ 2 + 1 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, add_comm (1 : ℝ) (v ^ 2), inv_eq_one_div]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hden.le

/-- Exact Fourier evaluation of the oscillatory Cauchy integral: for every `ρ : ℝ`,
`∫ v : ℝ, Real.cos (ρ * v) / (v ^ 2 + 1) = Real.pi * Real.exp (-|ρ|)`. -/
theorem integral_cos_div_sq_add_one (ρ : ℝ) :
    ∫ v : ℝ, Real.cos (ρ * v) / (v ^ 2 + 1) = Real.pi * Real.exp (-|ρ|) := by
  have hinv := congr_fun (continuous_laplaceKernel.fourierInv_fourier_eq
    integrable_laplaceKernel integrable_fourier_laplaceKernel) (ρ / (2 * Real.pi))
  have hre := congr_arg Complex.reCLM hinv
  rw [Real.fourierInv_eq'] at hre
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hrhs : Complex.reCLM (laplaceKernel (ρ / (2 * Real.pi))) = Real.exp (-|ρ|) := by
    simp only [laplaceKernel, Complex.reCLM_apply, Complex.ofReal_re, abs_div, abs_of_pos h2pi_pos]
    congr 1
    field_simp [h2pi]
  have hint : Integrable
      (fun v : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪v, ρ / (2 * Real.pi)⟫) * Complex.I) •
        𝓕 laplaceKernel v) := by
    have heq_int : (fun v : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪v, ρ / (2 * Real.pi)⟫) * Complex.I) •
        𝓕 laplaceKernel v) =
        fun v : ℝ ↦ 𝐞 (-(⟪v, -(ρ / (2 * Real.pi))⟫)) • 𝓕 laplaceKernel v := by
      ext v
      simp [Circle.smul_def, Real.fourierChar_apply]
    rw [heq_int, Real.fourierIntegral_convergent_iff]
    exact integrable_fourier_laplaceKernel
  rw [hrhs, ← Complex.reCLM.integral_comp_comm hint] at hre
  have hfun : (fun v : ℝ ↦
      Complex.reCLM (Complex.exp (↑(2 * Real.pi * ⟪v, ρ / (2 * Real.pi)⟫) * Complex.I) •
        𝓕 laplaceKernel v)) =
      fun v : ℝ ↦ Real.pi⁻¹ * (Real.cos (ρ * v) / (v ^ 2 + 1)) := by
    ext v
    rw [fourier_laplaceKernel]
    simp only [Complex.reCLM_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.mul_re,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have harg : 2 * Real.pi * (ρ / (2 * Real.pi) * v) = ρ * v := by
      field_simp [h2pi]
    rw [harg, mul_inv, add_comm (1 : ℝ) (v ^ 2)]
    ring
  rw [hfun, MeasureTheory.integral_const_mul] at hre
  calc
    ∫ v : ℝ, Real.cos (ρ * v) / (v ^ 2 + 1)
      = Real.pi * (Real.pi⁻¹ * ∫ v : ℝ, Real.cos (ρ * v) / (v ^ 2 + 1)) := by
          field_simp [Real.pi_ne_zero]
    _ = Real.pi * Real.exp (-|ρ|) := by rw [hre]

/-! ### Upper and lower tail bounds -/

/-- Upper tail bound: for `R > 0` and any `ρ : ℝ`,
`|∫ v in Set.Ioi R, Real.cos (ρ * v) / (v ^ 2 + 1)| ≤ R⁻¹`. -/
theorem abs_setIntegral_cos_div_sq_add_one_Ioi_le {R : ℝ} (hR : 0 < R) (ρ : ℝ) :
    |∫ v in Set.Ioi R, Real.cos (ρ * v) / (v ^ 2 + 1)| ≤ R⁻¹ := by
  have hint_rpow : IntegrableOn (fun v : ℝ ↦ v ^ (-2 : ℝ)) (Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hR
  have hle : ‖∫ v in Ioi R, Real.cos (ρ * v) / (v ^ 2 + 1)‖ ≤ ∫ v in Ioi R, v ^ (-2 : ℝ) := by
    refine norm_integral_le_of_norm_le hint_rpow ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_pos : 0 < v := hR.trans hv
    have hv2_pos : 0 < v ^ 2 := sq_pos_of_pos hv_pos
    have hden_pos : 0 < v ^ 2 + 1 := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    calc
      |Real.cos (ρ * v)| / (v ^ 2 + 1) ≤ 1 / (v ^ 2 + 1) :=
        div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hden_pos.le
      _ ≤ 1 / v ^ 2 := one_div_le_one_div_of_le hv2_pos (by linarith)
      _ = v ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hv_pos.le,
          Real.rpow_natCast, one_div]
  have heval : ∫ v in Ioi R, v ^ (-2 : ℝ) = R⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hR]
    norm_num [Real.rpow_neg_one]
  rwa [Real.norm_eq_abs, heval] at hle

/-- Lower tail bound: for `R > 0` and any `ρ : ℝ`,
`|∫ v in Set.Iic (-R), Real.cos (ρ * v) / (v ^ 2 + 1)| ≤ R⁻¹`. -/
theorem abs_setIntegral_cos_div_sq_add_one_Iic_le {R : ℝ} (hR : 0 < R) (ρ : ℝ) :
    |∫ v in Set.Iic (-R), Real.cos (ρ * v) / (v ^ 2 + 1)| ≤ R⁻¹ := by
  have hcomp : ∫ v in Iic (-R), Real.cos (ρ * v) / (v ^ 2 + 1) =
      ∫ v in Ioi R, Real.cos ((-ρ) * v) / (v ^ 2 + 1) := by
    rw [← integral_comp_neg_Ioi]
    congr 1 with v
    rw [neg_mul, mul_neg, Real.cos_neg, neg_sq]
  rw [hcomp]
  exact abs_setIntegral_cos_div_sq_add_one_Ioi_le hR (-ρ)

/-! ### Leading-term approximation on `[a, b]` -/

/-- Leading-term approximation on a straddling interval `[a, b]` (`a < 0 < b`) at scale `ε > 0`:
`|(∫ u in a..b, Real.cos (ρ * ε⁻¹ * u) / (u ^ 2 + ε ^ 2)) - ε⁻¹ * Real.pi * Real.exp (-|ρ|)| ≤`
`|a|⁻¹ + b⁻¹`. -/
theorem abs_intervalIntegral_cos_div_sq_add_sq_sub_le {a b ε ρ : ℝ}
    (ha : a < 0) (hb : 0 < b) (hε : 0 < ε) :
    |(∫ u in a..b, Real.cos (ρ * ε⁻¹ * u) / (u ^ 2 + ε ^ 2)) -
      ε⁻¹ * Real.pi * Real.exp (-|ρ|)| ≤ |a|⁻¹ + b⁻¹ := by
  have hscale : ∫ u in a..b, Real.cos (ρ * ε⁻¹ * u) / (u ^ 2 + ε ^ 2) =
      ε⁻¹ * ∫ v in (a / ε)..(b / ε), Real.cos (ρ * v) / (v ^ 2 + 1) := by
    have h1 := intervalIntegral.integral_comp_div
      (f := fun v : ℝ ↦ (ε ^ 2)⁻¹ * (Real.cos (ρ * v) / (v ^ 2 + 1))) (a := a) (b := b) hε.ne'
    have hfun : (fun u : ℝ ↦ Real.cos (ρ * ε⁻¹ * u) / (u ^ 2 + ε ^ 2)) =
        fun u : ℝ ↦ (ε ^ 2)⁻¹ * (Real.cos (ρ * (u / ε)) / ((u / ε) ^ 2 + 1)) := by
      ext u
      have harg : ρ * ε⁻¹ * u = ρ * (u / ε) := by ring
      rw [harg]
      field_simp [hε.ne']
    rw [hfun, h1, intervalIntegral.integral_const_mul, smul_eq_mul]
    field_simp [hε.ne']
  let R₁ : ℝ := |a| / ε
  let R₂ : ℝ := b / ε
  have hR₁ : 0 < R₁ := div_pos (abs_pos.mpr ha.ne) hε
  have hR₂ : 0 < R₂ := div_pos hb hε
  have ha_eq : a / ε = -R₁ := by
    simp only [R₁, abs_of_neg ha]
    ring
  let h : ℝ → ℝ := fun v ↦ Real.cos (ρ * v) / (v ^ 2 + 1)
  have hint : Integrable h := integrable_cos_div_sq_add_one ρ
  have huniv : ∫ v : ℝ, h v =
      (∫ v in Iic (-R₁), h v) + (∫ v in Ioc (-R₁) R₂, h v) + (∫ v in Ioi R₂, h v) := by
    have hunion : (Iic (-R₁) ∪ Ioc (-R₁) R₂) ∪ Ioi R₂ = univ := by
      rw [Iic_union_Ioc_eq_Iic (by linarith : -R₁ ≤ R₂), Iic_union_Ioi]
    have hdisj1 : Disjoint (Iic (-R₁)) (Ioc (-R₁) R₂) := Iic_disjoint_Ioc le_rfl
    have hdisj2 : Disjoint (Iic (-R₁) ∪ Ioc (-R₁) R₂) (Ioi R₂) := by
      rw [Iic_union_Ioc_eq_Iic (by linarith : -R₁ ≤ R₂)]
      exact Iic_disjoint_Ioi le_rfl
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj2 measurableSet_Ioi hint.integrableOn hint.integrableOn,
      setIntegral_union hdisj1 measurableSet_Ioc hint.integrableOn hint.integrableOn]
  have hint_eq : ∫ v in (a / ε)..(b / ε), h v = ∫ v in Ioc (-R₁) R₂, h v := by
    rw [ha_eq]
    exact intervalIntegral.integral_of_le (by linarith : -R₁ ≤ R₂)
  have hdiff : (∫ v in (a / ε)..(b / ε), h v) - Real.pi * Real.exp (-|ρ|) =
      -(∫ v in Iic (-R₁), h v) - (∫ v in Ioi R₂, h v) := by
    rw [hint_eq, ← integral_cos_div_sq_add_one ρ, huniv]
    ring
  have hbound : |(∫ v in (a / ε)..(b / ε), h v) - Real.pi * Real.exp (-|ρ|)| ≤ R₁⁻¹ + R₂⁻¹ := by
    rw [hdiff, sub_eq_add_neg]
    calc
      |-(∫ v in Iic (-R₁), h v) + -(∫ v in Ioi R₂, h v)|
        ≤ |-(∫ v in Iic (-R₁), h v)| + |-(∫ v in Ioi R₂, h v)| := abs_add_le _ _
      _ = |∫ v in Iic (-R₁), h v| + |∫ v in Ioi R₂, h v| := by simp only [abs_neg]
      _ ≤ R₁⁻¹ + R₂⁻¹ := add_le_add (abs_setIntegral_cos_div_sq_add_one_Iic_le hR₁ ρ)
          (abs_setIntegral_cos_div_sq_add_one_Ioi_le hR₂ ρ)
  rw [hscale, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hε)]
  calc
    ε⁻¹ * |(∫ v in (a / ε)..(b / ε), h v) - Real.pi * Real.exp (-|ρ|)|
      ≤ ε⁻¹ * (R₁⁻¹ + R₂⁻¹) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hε.le)
    _ = |a|⁻¹ + b⁻¹ := by
      simp only [R₁, R₂, inv_div]
      field_simp [hε.ne']

/-! ### Odd logarithmic cancellation for the linear numerator term -/

private lemma abs_intervalIntegral_mul_cos_div_sq_add_sq_pos_le {r₁ r₂ ε ρ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hε : 0 < ε) :
    |∫ u in r₁..r₂, u * Real.cos (ρ * ε⁻¹ * u) / (u ^ 2 + ε ^ 2)| ≤ Real.log (r₂ / r₁) := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  have hcont_f : Continuous (fun u : ℝ ↦ u * Real.cos (ρ * ε⁻¹ * u) / (u ^ 2 + ε ^ 2)) := by
    refine Continuous.div (by fun_prop) (by fun_prop) (fun u ↦ ?_)
    positivity
  have hcont_inv : ContinuousOn (fun u : ℝ ↦ u⁻¹) (uIcc r₁ r₂) := by
    refine ContinuousOn.inv₀ continuousOn_id (fun u hu ↦ ?_)
    rw [uIcc_of_le hr₁₂] at hu
    exact (hr₁.trans_le hu.1).ne'
  have hmono := intervalIntegral.integral_mono_on hr₁₂
    (hcont_f.intervalIntegrable (μ := volume) r₁ r₂)
    (hcont_inv.intervalIntegrable (μ := volume)) (fun u hu ↦ ?_)
  · have hneg := intervalIntegral.integral_mono_on hr₁₂
      (hcont_f.neg.intervalIntegrable (μ := volume) r₁ r₂)
      (hcont_inv.intervalIntegrable (μ := volume)) (fun u hu ↦ ?_)
    · simp only [Pi.neg_apply] at hneg
      rw [intervalIntegral.integral_neg] at hneg
      rw [integral_inv_of_pos hr₁ hr₂] at hneg hmono
      exact abs_le.mpr ⟨by linarith, hmono⟩
    · have hu_pos : 0 < u := hr₁.trans_le hu.1
      have hden_pos : 0 < u ^ 2 + ε ^ 2 := by positivity
      calc
        -(u * Real.cos (ρ * ε⁻¹ * u) / (u ^ 2 + ε ^ 2))
          ≤ |u * Real.cos (ρ * ε⁻¹ * u) / (u ^ 2 + ε ^ 2)| := neg_le_abs _
        _ = u * |Real.cos (ρ * ε⁻¹ * u)| / (u ^ 2 + ε ^ 2) := by
          rw [abs_div, abs_mul, abs_of_pos hu_pos, abs_of_pos hden_pos]
        _ ≤ u * 1 / u ^ 2 := by
          refine div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hu_pos.le)
            (sq_pos_of_pos hu_pos) (by linarith [sq_nonneg ε])
        _ = u⁻¹ := by field_simp [hu_pos.ne']
  · have hu_pos : 0 < u := hr₁.trans_le hu.1
    have hden_pos : 0 < u ^ 2 + ε ^ 2 := by positivity
    calc
      u * Real.cos (ρ * ε⁻¹ * u) / (u ^ 2 + ε ^ 2)
        ≤ |u * Real.cos (ρ * ε⁻¹ * u) / (u ^ 2 + ε ^ 2)| := le_abs_self _
      _ = u * |Real.cos (ρ * ε⁻¹ * u)| / (u ^ 2 + ε ^ 2) := by
        rw [abs_div, abs_mul, abs_of_pos hu_pos, abs_of_pos hden_pos]
      _ ≤ u * 1 / u ^ 2 := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hu_pos.le)
          (sq_pos_of_pos hu_pos) (by linarith [sq_nonneg ε])
      _ = u⁻¹ := by field_simp [hu_pos.ne']

/-- Logarithmic odd-cancellation bound for the linear numerator term on `[a, b]` (`a < 0 < b`):
`|∫ u in a..b, u * Real.cos (ρ * ε⁻¹ * u) / (u ^ 2 + ε ^ 2)| ≤ |Real.log (b / |a|)|`. -/
theorem abs_intervalIntegral_mul_cos_div_sq_add_sq_le {a b ε ρ : ℝ}
    (ha : a < 0) (hb : 0 < b) (hε : 0 < ε) :
    |∫ u in a..b, u * Real.cos (ρ * ε⁻¹ * u) / (u ^ 2 + ε ^ 2)| ≤ |Real.log (b / |a|)| := by
  let f : ℝ → ℝ := fun u ↦ u * Real.cos (ρ * ε⁻¹ * u) / (u ^ 2 + ε ^ 2)
  have hcont : Continuous f := by
    refine Continuous.div (by fun_prop) (by fun_prop) (fun u ↦ ?_)
    positivity
  have hodd : ∀ u : ℝ, f (-u) = -f u := by
    intro u
    simp only [f, mul_neg, Real.cos_neg, neg_sq, neg_mul, neg_div]
  have hsymm : ∀ r : ℝ, ∫ u in (-r)..r, f u = 0 := by
    intro r
    have hcomp := intervalIntegral.integral_comp_neg (f := f) (a := -r) (b := 0)
    simp only [neg_neg, neg_zero] at hcomp
    have hneg : (fun u : ℝ ↦ f (-u)) = fun u : ℝ ↦ -f u := funext hodd
    rw [hneg, intervalIntegral.integral_neg] at hcomp
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-r) 0)
      (hcont.intervalIntegrable (μ := volume) 0 r)
    linarith
  have ha_abs : |a| = -a := abs_of_neg ha
  rcases le_or_gt (-a) b with hle | hgt
  · have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) a (-a))
      (hcont.intervalIntegrable (μ := volume) (-a) b)
    have hzero : ∫ u in a..(-a), f u = 0 := by
      simpa only [neg_neg] using hsymm (-a)
    have hint_eq : ∫ u in a..b, f u = ∫ u in (-a)..b, f u := by linarith
    rw [hint_eq, ha_abs]
    exact (abs_intervalIntegral_mul_cos_div_sq_add_sq_pos_le (neg_pos.mpr ha) hle hε).trans
      (le_abs_self _)
  · have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) a (-b))
      (hcont.intervalIntegrable (μ := volume) (-b) b)
    have hint_eq : ∫ u in a..b, f u = ∫ u in a..(-b), f u := by linarith [hsymm b]
    have hcomp := intervalIntegral.integral_comp_neg (f := f) (a := a) (b := -b)
    simp only [neg_neg] at hcomp
    have hneg : (fun u : ℝ ↦ f (-u)) = fun u : ℝ ↦ -f u := funext hodd
    rw [hneg, intervalIntegral.integral_neg] at hcomp
    have habs_eq : |∫ u in a..b, f u| = |∫ u in b..(-a), f u| := by
      rw [hint_eq, ← hcomp, abs_neg]
    rw [habs_eq, ha_abs]
    have hlog_eq : Real.log ((-a) / b) = -Real.log (b / (-a)) := by
      rw [← Real.log_inv, inv_div]
    calc
      |∫ u in b..(-a), f u| ≤ Real.log ((-a) / b) :=
        abs_intervalIntegral_mul_cos_div_sq_add_sq_pos_le hb hgt.le hε
      _ = -Real.log (b / (-a)) := hlog_eq
      _ ≤ |Real.log (b / (-a))| := neg_le_abs _

/-! ### Quadratic remainder bound -/

/-- Quadratic remainder estimate on `[a, b]` (`a ≤ b`) at scale `ε > 0`: if `B` is interval
integrable on `[a, b]` and bounded by `M` on `Set.Icc a b`, then
`|∫ u in a..b, B u * u ^ 2 * Real.cos (ρ * ε⁻¹ * u) / (u ^ 2 + ε ^ 2)| ≤ M * (b - a)`. -/
theorem abs_intervalIntegral_rem_sq_cos_div_sq_add_sq_le {B : ℝ → ℝ} {a b ε ρ M : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) (hB_meas : IntervalIntegrable B MeasureTheory.volume a b)
    (hB : ∀ u ∈ Set.Icc a b, |B u| ≤ M) :
    |∫ u in a..b, B u * u ^ 2 * Real.cos (ρ * ε⁻¹ * u) / (u ^ 2 + ε ^ 2)| ≤ M * (b - a) := by
  let g : ℝ → ℝ := fun u ↦ u ^ 2 * Real.cos (ρ * ε⁻¹ * u) / (u ^ 2 + ε ^ 2)
  have hcont_g : Continuous g := by
    refine Continuous.div (by fun_prop) (by fun_prop) (fun u ↦ ?_)
    positivity
  have hfun : (fun u : ℝ ↦ B u * u ^ 2 * Real.cos (ρ * ε⁻¹ * u) / (u ^ 2 + ε ^ 2)) =
      fun u : ℝ ↦ B u * g u := by
    ext u
    simp only [g]
    ring
  have hint : IntervalIntegrable (fun u : ℝ ↦ B u * g u) volume a b :=
    hB_meas.mul_continuousOn hcont_g.continuousOn
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := a) (b := b)
    (f := fun u : ℝ ↦ B u * g u) (fun u hu ↦ ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hle
    rwa [hfun]
  · rw [uIoc_of_le hab] at hu
    have hu_icc : u ∈ Icc a b := Ioc_subset_Icc_self hu
    have hden_pos : 0 < u ^ 2 + ε ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul]
    have hg_le : |g u| ≤ 1 := by
      simp only [g, abs_div, abs_mul, abs_sq, abs_of_pos hden_pos]
      calc
        u ^ 2 * |Real.cos (ρ * ε⁻¹ * u)| / (u ^ 2 + ε ^ 2)
          ≤ u ^ 2 * 1 / (u ^ 2 + ε ^ 2) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (sq_nonneg u)) hden_pos.le
        _ ≤ (u ^ 2 + ε ^ 2) / (u ^ 2 + ε ^ 2) :=
            div_le_div_of_nonneg_right (by linarith [sq_nonneg ε]) hden_pos.le
        _ = 1 := div_self hden_pos.ne'
    calc
      |B u| * |g u| ≤ M * 1 :=
        mul_le_mul (hB u hu_icc) hg_le (abs_nonneg _) ((abs_nonneg (B u)).trans (hB u hu_icc))
      _ = M := mul_one M

end Papers.arxiv_2509_21604
