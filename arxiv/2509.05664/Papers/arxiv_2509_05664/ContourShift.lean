module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico M. Temme, "Asymptotic analysis of the
   normal inverse Gaussian cumulative distribution", arXiv:2509.05664v2,
   https://arxiv.org/abs/2509.05664. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05664.Defs
public import Papers.arxiv_2509_05664.Transformations
import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Contour Shifts and Bessel-$K_1$ Integral Identities for the NIG Distribution

Complex contour shifts and Bessel-$K_1$ to elementary-function integral identities from Sections 1–2
of Nico M. Temme, *Asymptotic analysis of the normal inverse Gaussian cumulative distribution*
(`arXiv:2509.05664v2`), using standard Lean axioms.

## Main results

* `Papers.arxiv_2509_05664.nigIntegralTrans07_eq_nigShiftedIntegralG`,
  `nigIntegralTrans07_eq_one_sub_nigShiftedIntegralF`: contour shift of Eq. (2.7) to
  $\mathrm{Im}\, t = \nu$ across the pole $t = i\tau$ (Eqs. (2.9)–(2.10)).
* `Papers.arxiv_2509_05664.nigComplementaryElem_eq_nigShiftedIntegralG`,
  `nigComplementaryElem_eq_one_sub_nigShiftedIntegralF`,
  `one_sub_nigComplementaryElem_eq_nigIntegralPrep05`: combined Section 2 transformation chains.
* `Papers.arxiv_2509_05664.besselK_zero_eq_cosine_integral`,
  `besselK_one_mul_eq_sine_integral`: Fourier cosine and sine representations of $K_0$ and $K_1$.
* `Papers.arxiv_2509_05664.integral_Ioi_nigPDFBessel_eq_nigComplementaryElem`,
  `nigCDFBessel_eq_nigCDFElemNeg`, `integrable_nigPDFBessel`: equivalence of the Bessel-$K_1$ and
  elementary-function integral representations (Eqs. (1.4), (1.6)) and global $L^1$ integrability.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_05664

open Complex Filter MeasureTheory Set
open scoped Topology

/-! ### Private complex contour-shift, hyperbolic, and integration helpers -/

private lemma integrable_of_integrableOn_Ioi_of_even {f : ℝ → ℝ}
    (heven : ∀ t, f (-t) = f t) (hright : IntegrableOn f (Ioi (0 : ℝ))) :
    Integrable f volume := by
  have hcomp : IntegrableOn (f ∘ Neg.neg) (Neg.neg ⁻¹' Ioi (0 : ℝ)) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hright
  have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext t; simp [mem_Iio]
  have hfn : f ∘ Neg.neg = f := funext heven
  rw [hpre, hfn] at hcomp
  rw [← integrableOn_univ]
  refine (hcomp.union hright).mono_set_ae ?_
  rw [ae_subset]
  refine measure_mono_null (fun t ht ↦ ?_) (measure_singleton (0 : ℝ))
  simp only [Set.mem_sdiff, mem_univ, mem_union, mem_Iio, mem_Ioi, true_and, not_or, not_lt] at ht
  exact le_antisymm ht.2 ht.1

private lemma integral_Ioi_zero_eq_half_integral_of_even {f : ℝ → ℝ}
    (heven : ∀ t, f (-t) = f t) :
    ∫ t in Ioi (0 : ℝ), f t = (1 / 2 : ℝ) * ∫ t : ℝ, f t := by
  by_cases hI : Integrable f volume
  · have hneg : ∫ t in Iic (0 : ℝ), f t = ∫ t in Ioi (0 : ℝ), f t := by
      have h1 := integral_comp_neg_Ioi (0 : ℝ) f
      simp only [neg_zero, heven] at h1; exact h1.symm
    linarith [intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hI.integrableOn hI.integrableOn]
  · rw [integral_undef hI,
      integral_undef (fun hright ↦ hI (integrable_of_integrableOn_Ioi_of_even heven hright)),
      mul_zero]

private lemma integrable_exp_neg_mul_cosh {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ Real.exp (-a * Real.cosh t)) volume := by
  have h1 := integrable_of_integrableOn_Ioi_of_even
    (f := fun t : ℝ ↦ Real.exp (-a * Real.cosh t) * Real.cosh (0 * t))
    (fun t ↦ by rw [Real.cosh_neg, mul_neg, Real.cosh_neg])
    (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 ha)
  simpa using h1

private lemma sinh_log_add_sqrt (y : ℝ) :
    Real.sinh (Real.log (y + Real.sqrt (y ^ 2 + 1))) = y := by
  have hsq : Real.sqrt (y ^ 2 + 1) ^ 2 = y ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hpos : 0 < y + Real.sqrt (y ^ 2 + 1) := by nlinarith [Real.sqrt_nonneg (y ^ 2 + 1)]
  rw [Real.sinh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos,
    show (y + Real.sqrt (y ^ 2 + 1))⁻¹ = Real.sqrt (y ^ 2 + 1) - y by
      field_simp [ne_of_gt hpos]; linarith]
  ring

private lemma tendsto_exp_neg_mul_cosh_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun R : ℝ ↦ Real.exp (-c * Real.cosh R)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun R : ℝ ↦ -(c / 2) * R) atTop atBot :=
    (tendsto_id.const_mul_atTop_of_neg (by linarith : -(c / 2) < 0))
  refine squeeze_zero_norm' (a := fun R : ℝ ↦ Real.exp (-(c / 2) * R))
    (Filter.eventually_atTop.mpr ⟨0, fun R hR ↦ ?_⟩) (Real.tendsto_exp_atBot.comp hlin)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hcosh : R / 2 ≤ Real.cosh R := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp R, Real.exp_pos (-R)]
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma norm_exp_neg_mul_cosh_sub_I_mul_le {a ν x y : ℝ} (ha : 0 < a)
    (hν : ν ∈ Ioo 0 (Real.pi / 2)) (hy : y ∈ Icc 0 ν) :
    ‖Complex.exp (-((a : ℝ) : ℂ) *
      Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I - Complex.I * (ν : ℂ)))‖ ≤
      Real.exp (-a * Real.cos ν * Real.cosh x) := by
  rw [show (x : ℂ) + (y : ℂ) * Complex.I - Complex.I * (ν : ℂ) =
      (x : ℂ) + Complex.I * ((y - ν : ℝ) : ℂ) by push_cast; ring,
    cosh_add_I_mul_eq, Complex.norm_exp]
  have hre : (-((a : ℝ) : ℂ) *
      (((Real.cosh x * Real.cos (y - ν) : ℝ) : ℂ) +
        Complex.I * ((Real.sinh x * Real.sin (y - ν) : ℝ) : ℂ))).re =
      -a * Real.cosh x * Real.cos (y - ν) := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, neg_zero]
    ring
  rw [hre]
  have hcos : Real.cos ν ≤ Real.cos (y - ν) := by
    have h1 : Real.cos (y - ν) = Real.cos (ν - y) := by
      rw [show y - ν = -(ν - y) by ring, Real.cos_neg]
    rw [h1]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [hy.2], by linarith [hy.1, hν.2, Real.pi_pos]⟩
      ⟨le_of_lt hν.1, by linarith [hν.2, Real.pi_pos]⟩
      (by linarith [hy.1])
  have hach : 0 < a * Real.cosh x := mul_pos ha (Real.cosh_pos x)
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma norm_sinh_div_cosh_sub_cos_le {x y τ : ℝ} (hx : 2 ≤ |x|) :
    ‖Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I) /
      (Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I) - ((Real.cos τ : ℝ) : ℂ))‖ ≤ 8 := by
  have hw : (x : ℂ) + (y : ℂ) * Complex.I = (x : ℂ) + Complex.I * (y : ℂ) := by ring
  rw [hw, sinh_add_I_mul_eq, cosh_add_I_mul_eq, norm_div]
  have hsinh_norm :
      ‖((Real.sinh x * Real.cos y : ℝ) : ℂ) + Complex.I * ((Real.cosh x * Real.sin y : ℝ) : ℂ)‖ ≤
        Real.cosh x := by
    rw [← sq_le_sq₀ (norm_nonneg _) (le_of_lt (Real.cosh_pos x)), Complex.sq_norm,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, one_mul, add_zero, zero_add, sub_zero]
    have h1 := Real.sin_sq_add_cos_sq y
    have h2 := Real.cosh_sq_sub_sinh_sq x
    nlinarith [sq_nonneg (Real.sin y), sq_nonneg (Real.cos y)]
  have hcosh_norm :
      Real.sinh |x| ≤
        ‖((Real.cosh x * Real.cos y : ℝ) : ℂ) +
          Complex.I * ((Real.sinh x * Real.sin y : ℝ) : ℂ)‖ := by
    have hsh_nonneg : 0 ≤ Real.sinh |x| := Real.sinh_nonneg_iff.mpr (abs_nonneg x)
    rw [← sq_le_sq₀ hsh_nonneg (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, one_mul, add_zero, zero_add, sub_zero]
    have hsh_abs : Real.sinh |x| ^ 2 = Real.sinh x ^ 2 := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]
      · rw [abs_of_neg hx0, Real.sinh_neg, neg_sq]
    rw [hsh_abs]
    have h1 := Real.sin_sq_add_cos_sq y
    have h2 := Real.cosh_sq_sub_sinh_sq x
    nlinarith [sq_nonneg (Real.cos y)]
  have hexp_ge : 4 ≤ Real.exp |x| := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := by nlinarith
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      _ ≤ Real.exp |x| := Real.exp_le_exp.mpr hx
  have hexp_neg_le : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])
  have hcosh_abs : Real.cosh |x| = Real.cosh x := Real.cosh_abs x
  have hlb : Real.cosh x / 8 ≤ Real.sinh |x| - 1 := by
    rw [← hcosh_abs, Real.cosh_eq, Real.sinh_eq]
    linarith [Real.exp_pos (-|x|)]
  have hden : Real.cosh x / 8 ≤
      ‖((Real.cosh x * Real.cos y : ℝ) : ℂ) +
        Complex.I * ((Real.sinh x * Real.sin y : ℝ) : ℂ) - ((Real.cos τ : ℝ) : ℂ)‖ := by
    have htri := norm_sub_norm_le
      (((Real.cosh x * Real.cos y : ℝ) : ℂ) + Complex.I * ((Real.sinh x * Real.sin y : ℝ) : ℂ))
      ((Real.cos τ : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at htri
    linarith [Real.abs_cos_le_one τ]
  have hch_pos : 0 < Real.cosh x / 8 := div_pos (Real.cosh_pos x) (by norm_num)
  calc ‖((Real.sinh x * Real.cos y : ℝ) : ℂ) + Complex.I * ((Real.cosh x * Real.sin y : ℝ) : ℂ)‖ /
        ‖((Real.cosh x * Real.cos y : ℝ) : ℂ) +
          Complex.I * ((Real.sinh x * Real.sin y : ℝ) : ℂ) - ((Real.cos τ : ℝ) : ℂ)‖
      ≤ Real.cosh x / (Real.cosh x / 8) :=
        div_le_div₀ (le_of_lt (Real.cosh_pos x)) hsinh_norm hch_pos hden
    _ = 8 := by field_simp [ne_of_gt (Real.cosh_pos x)]

private lemma contour_shift_limit {f : ℂ → ℂ} {ν : ℝ} {C : ℂ} (hν : 0 ≤ ν)
    (hbot : Integrable (fun x : ℝ ↦ f (x : ℂ)) volume)
    (htop : Integrable (fun x : ℝ ↦ f ((x : ℂ) + (ν : ℂ) * Complex.I)) volume)
    (hrect : ∀ᶠ R : ℝ in atTop,
      (∫ x : ℝ in -R..R, f (x : ℂ)) -
        (∫ x : ℝ in -R..R, f ((x : ℂ) + (ν : ℂ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (0 : ℝ)..ν, f ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in (0 : ℝ)..ν, f (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = C)
    {g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hside : ∀ᶠ R : ℝ in atTop, ∀ y ∈ Icc (0 : ℝ) ν,
      ‖f ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ g R ∧
        ‖f (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ g R) :
    (∫ x : ℝ, f (x : ℂ)) - (∫ x : ℝ, f ((x : ℂ) + (ν : ℂ) * Complex.I)) = C := by
  have hbot_lim : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in -R..R, f (x : ℂ)) atTop
      (𝓝 (∫ x : ℝ, f (x : ℂ))) :=
    intervalIntegral_tendsto_integral hbot tendsto_neg_atTop_atBot tendsto_id
  have htop_lim : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in -R..R, f ((x : ℂ) + (ν : ℂ) * Complex.I)) atTop
      (𝓝 (∫ x : ℝ, f ((x : ℂ) + (ν : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral htop tendsto_neg_atTop_atBot tendsto_id
  have hgν : Tendsto (fun R : ℝ ↦ g R * |ν - 0|) atTop (𝓝 0) := by
    simpa using hg.mul_const |ν - 0|
  have hright_lim :
      Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..ν, f ((R : ℂ) + (y : ℂ) * Complex.I)) atTop
        (𝓝 0) :=
    squeeze_zero_norm' (hside.mono fun R hR ↦
      intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
        rw [uIoc_of_le hν] at hy
        exact (hR y ⟨le_of_lt hy.1, hy.2⟩).1) hgν
  have hleft_lim :
      Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..ν, f (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop
        (𝓝 0) :=
    squeeze_zero_norm' (hside.mono fun R hR ↦
      intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
        rw [uIoc_of_le hν] at hy
        exact (hR y ⟨le_of_lt hy.1, hy.2⟩).2) hgν
  have hlim := ((hbot_lim.sub htop_lim).add (hright_lim.const_smul Complex.I)).sub
    (hleft_lim.const_smul Complex.I)
  have hlim' : Tendsto (fun _ : ℝ ↦ C) atTop
      (𝓝 ((∫ x : ℝ, f (x : ℂ)) - (∫ x : ℝ, f ((x : ℂ) + (ν : ℂ) * Complex.I)) +
        Complex.I • (0 : ℂ) - Complex.I • (0 : ℂ))) :=
    hlim.congr' hrect
  have hEq := tendsto_nhds_unique hlim' tendsto_const_nhds
  simpa using hEq

private lemma cosh_eq_cos_strip {w : ℂ} {τ ν : ℝ} (hτ : τ ∈ Ioo 0 Real.pi)
    (hν : ν ∈ Ioo 0 (Real.pi / 2)) (hy : w.im ∈ Icc 0 ν)
    (h0 : Complex.cosh w = ((Real.cos τ : ℝ) : ℂ)) :
    w = Complex.I * (τ : ℂ) := by
  have hw : w = (w.re : ℂ) + Complex.I * (w.im : ℂ) := by
    apply Complex.ext <;> simp
  rw [hw, cosh_add_I_mul_eq] at h0
  have hre := congr_arg Complex.re h0
  have him := congr_arg Complex.im h0
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, one_mul, add_zero, zero_add, sub_zero] at hre him
  have hy_pos : 0 < w.im := by
    rcases eq_or_lt_of_le hy.1 with h0y | hpos
    · rw [← h0y, Real.cos_zero, mul_one] at hre
      have hcos_lt : Real.cos τ < 1 := by
        simpa using Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
          ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩ hτ.1
      linarith [Real.one_le_cosh w.re]
    · exact hpos
  have hsin_pos : 0 < Real.sin w.im :=
    Real.sin_pos_of_pos_of_lt_pi hy_pos (by linarith [hy.2, hν.2, Real.pi_pos])
  have hsinh0 : Real.sinh w.re = 0 := (mul_eq_zero.mp him).resolve_right (ne_of_gt hsin_pos)
  have hx0 : w.re = 0 := Real.sinh_eq_zero.mp hsinh0
  rw [hx0, Real.cosh_zero, one_mul] at hre
  have hym : w.im = τ :=
    Real.strictAntiOn_cos.injOn
      ⟨le_of_lt hy_pos, by linarith [hy.2, hν.2, Real.pi_pos]⟩
      ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩ hre
  apply Complex.ext <;> simp [hx0, hym]

private lemma integrable_trans07_bottom {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hξ : 0 < nigXi x μ) :
    Integrable (fun t : ℝ ↦
      Complex.exp (-((α * nigOmega x μ δ : ℝ) : ℂ) *
        Complex.cosh ((t : ℂ) - Complex.I * (nigNu x μ δ : ℂ))) *
      (Complex.sinh (t : ℂ) / (Complex.cosh (t : ℂ) - ((Real.cos (nigTau α β) : ℝ) : ℂ))))
      volume := by
  rcases (validNIGParams_iff ..).mp h with ⟨hα, _, hβ2, _⟩
  have hω := nigOmega_pos (x := x) h
  have hν := nigNu_mem_Ioo_pi_div_two h hξ
  have hden_lb : 0 < 1 - Real.cos (nigTau α β) := by
    rw [cos_nigTau h]; linarith [(div_lt_one hα).mpr hβ2]
  have hden_pos : ∀ t : ℝ, 0 < Real.cosh t - Real.cos (nigTau α β) :=
    fun t ↦ by linarith [Real.one_le_cosh t]
  have hcont : Continuous (fun t : ℝ ↦
      Complex.exp (-((α * nigOmega x μ δ : ℝ) : ℂ) *
        Complex.cosh ((t : ℂ) - Complex.I * (nigNu x μ δ : ℂ))) *
      (Complex.sinh (t : ℂ) / (Complex.cosh (t : ℂ) - ((Real.cos (nigTau α β) : ℝ) : ℂ)))) := by
    refine (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_cosh.comp (Complex.continuous_ofReal.sub continuous_const)))).mul ?_
    refine (Complex.continuous_sinh.comp Complex.continuous_ofReal).div
      ((Complex.continuous_cosh.comp Complex.continuous_ofReal).sub continuous_const) fun t ↦ ?_
    rw [← Complex.ofReal_cosh, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    exact ne_of_gt (hden_pos t)
  have hdom := (integrable_of_integrableOn_Ioi_of_even
    (f := fun t : ℝ ↦ Real.exp (-(α * nigXi x μ) * Real.cosh t) * Real.cosh (1 * t))
    (fun t ↦ by rw [Real.cosh_neg, mul_neg, Real.cosh_neg])
    (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 1 (mul_pos hα hξ))).const_mul
    (1 - Real.cos (nigTau α β))⁻¹
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sub,
    ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (hden_pos t)]
  have hexp : ‖Complex.exp (-((α * nigOmega x μ δ : ℝ) : ℂ) *
      Complex.cosh ((t : ℂ) - Complex.I * (nigNu x μ δ : ℂ)))‖ ≤
      Real.exp (-(α * nigXi x μ) * Real.cosh t) := by
    have h1 := norm_exp_neg_mul_cosh_sub_I_mul_le (a := α * nigOmega x μ δ)
      (ν := nigNu x μ δ) (x := t) (y := 0) (mul_pos hα hω) hν ⟨le_refl 0, le_of_lt hν.1⟩
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1
    rw [show -(α * nigOmega x μ δ) * Real.cos (nigNu x μ δ) = -(α * nigXi x μ) by
      rw [cos_nigNu h]; field_simp [ne_of_gt hω]] at h1
    exact h1
  have hsinh : |Real.sinh t| ≤ Real.cosh t := abs_le.mpr
    ⟨by nlinarith [Real.cosh_sq_sub_sinh_sq t, Real.cosh_pos t],
      by nlinarith [Real.cosh_sq_sub_sinh_sq t, Real.cosh_pos t]⟩
  have hq : |Real.sinh t| / (Real.cosh t - Real.cos (nigTau α β)) ≤
      (1 - Real.cos (nigTau α β))⁻¹ * Real.cosh t := by
    rw [← div_eq_inv_mul]
    exact div_le_div₀ (le_of_lt (Real.cosh_pos t)) hsinh hden_lb (by linarith [Real.one_le_cosh t])
  calc ‖Complex.exp (-((α * nigOmega x μ δ : ℝ) : ℂ) *
          Complex.cosh ((t : ℂ) - Complex.I * (nigNu x μ δ : ℂ)))‖ *
        (|Real.sinh t| / (Real.cosh t - Real.cos (nigTau α β)))
      ≤ Real.exp (-(α * nigXi x μ) * Real.cosh t) *
        ((1 - Real.cos (nigTau α β))⁻¹ * Real.cosh t) :=
        mul_le_mul hexp hq (div_nonneg (abs_nonneg _) (le_of_lt (hden_pos t)))
          (le_of_lt (Real.exp_pos _))
    _ = (1 - Real.cos (nigTau α β))⁻¹ *
        (Real.exp (-(α * nigXi x μ) * Real.cosh t) * Real.cosh (1 * t)) := by
        rw [one_mul]; ring

private lemma integrable_trans07_top {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hξ : 0 < nigXi x μ) (hne : nigTau α β ≠ nigNu x μ δ) :
    Integrable (fun s : ℝ ↦
      ((Real.exp (-α * nigOmega x μ δ * Real.cosh s) : ℝ) : ℂ) *
        (Complex.sinh ((s : ℂ) + (nigNu x μ δ : ℂ) * Complex.I) /
          (Complex.cosh ((s : ℂ) + (nigNu x μ δ : ℂ) * Complex.I) -
            ((Real.cos (nigTau α β) : ℝ) : ℂ)))) volume := by
  have hα := ((validNIGParams_iff ..).mp h).1
  have hω := nigOmega_pos (x := x) h
  have hτ := nigTau_mem_Ioo h
  have hν := nigNu_mem_Ioo_pi_div_two h hξ
  have hden_ne : ∀ s : ℝ,
      Complex.cosh ((s : ℂ) + (nigNu x μ δ : ℂ) * Complex.I) -
        ((Real.cos (nigTau α β) : ℝ) : ℂ) ≠ 0 := fun s h0 ↦ by
    have him_mem : ((s : ℂ) + (nigNu x μ δ : ℂ) * Complex.I).im ∈ Icc 0 (nigNu x μ δ) := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
        mul_one, mul_zero, add_zero, zero_add]
      exact ⟨le_of_lt hν.1, le_refl _⟩
    have heq := cosh_eq_cos_strip hτ hν him_mem (sub_eq_zero.mp h0)
    have him := congr_arg Complex.im heq
    simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
      Complex.I_im, Complex.I_re, mul_one, one_mul, mul_zero, add_zero, zero_add] at him
    exact hne him.symm
  have hcont : Continuous (fun s : ℝ ↦
      ((Real.exp (-α * nigOmega x μ δ * Real.cosh s) : ℝ) : ℂ) *
        (Complex.sinh ((s : ℂ) + (nigNu x μ δ : ℂ) * Complex.I) /
          (Complex.cosh ((s : ℂ) + (nigNu x μ δ : ℂ) * Complex.I) -
            ((Real.cos (nigTau α β) : ℝ) : ℂ)))) := by
    refine (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).mul ?_
    refine (Complex.continuous_sinh.comp (Complex.continuous_ofReal.add continuous_const)).div
      ((Complex.continuous_cosh.comp (Complex.continuous_ofReal.add continuous_const)).sub
        continuous_const) hden_ne
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (-2 : ℝ) 2,
      ‖Complex.sinh ((s : ℂ) + (nigNu x μ δ : ℂ) * Complex.I) /
        (Complex.cosh ((s : ℂ) + (nigNu x μ δ : ℂ) * Complex.I) -
          ((Real.cos (nigTau α β) : ℝ) : ℂ))‖ ≤ M := by
    have hqc : Continuous (fun s : ℝ ↦
        ‖Complex.sinh ((s : ℂ) + (nigNu x μ δ : ℂ) * Complex.I) /
          (Complex.cosh ((s : ℂ) + (nigNu x μ δ : ℂ) * Complex.I) -
            ((Real.cos (nigTau α β) : ℝ) : ℂ))‖) :=
      ((Complex.continuous_sinh.comp (Complex.continuous_ofReal.add continuous_const)).div
        ((Complex.continuous_cosh.comp (Complex.continuous_ofReal.add continuous_const)).sub
          continuous_const) hden_ne).norm
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by norm_num : (-2 : ℝ) ≤ 2)) hqc.continuousOn
    exact ⟨_, norm_nonneg _, fun s hs ↦ hs₀ hs⟩
  refine ((integrable_exp_neg_mul_cosh (mul_pos hα hω)).const_mul (max M 8)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hq : ‖Complex.sinh ((s : ℂ) + (nigNu x μ δ : ℂ) * Complex.I) /
      (Complex.cosh ((s : ℂ) + (nigNu x μ δ : ℂ) * Complex.I) -
        ((Real.cos (nigTau α β) : ℝ) : ℂ))‖ ≤ max M 8 := by
    by_cases hs : 2 ≤ |s|
    · exact (norm_sinh_div_cosh_sub_cos_le hs).trans (le_max_right M 8)
    · push Not at hs
      exact (hM.2 s (abs_le.mp (le_of_lt hs))).trans (le_max_left M 8)
  rw [show -α * nigOmega x μ δ * Real.cosh s = -(α * nigOmega x μ δ) * Real.cosh s by ring]
  calc Real.exp (-(α * nigOmega x μ δ) * Real.cosh s) * _
      ≤ Real.exp (-(α * nigOmega x μ δ) * Real.cosh s) * max M 8 :=
        mul_le_mul_of_nonneg_left hq (le_of_lt (Real.exp_pos _))
    _ = max M 8 * Real.exp (-(α * nigOmega x μ δ) * Real.cosh s) := by ring

/-! ### Section 2: Contour shifts of Eq. (2.7) to $\mathrm{Im}\, t = \nu$ (Eqs. (2.9)–(2.10)) -/

/-- Contour shift of Eq. (2.7) to $\mathrm{Im}\, t = \nu$ when $\nu < \tau$ (no pole crossed,
first line of Eq. (2.9)). -/
theorem nigIntegralTrans07_eq_nigShiftedIntegralG {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hξ : 0 < nigXi x μ) (hgt : nigNu x μ δ < nigTau α β) :
    nigIntegralTrans07 x α β μ δ = nigShiftedIntegralG x α β μ δ := by
  have hα := ((validNIGParams_iff ..).mp h).1
  have hω := nigOmega_pos (x := x) h
  have hτ := nigTau_mem_Ioo h
  have hν := nigNu_mem_Ioo_pi_div_two h hξ
  set τ := nigTau α β
  set ν := nigNu x μ δ
  set a := α * nigOmega x μ δ
  let f : ℂ → ℂ := fun w ↦
    Complex.exp (-((a : ℝ) : ℂ) * Complex.cosh (w - Complex.I * (ν : ℂ))) *
      (Complex.sinh w / (Complex.cosh w - ((Real.cos τ : ℝ) : ℂ)))
  have hden_ne : ∀ w : ℂ, w.im ∈ Icc 0 ν →
      Complex.cosh w - ((Real.cos τ : ℝ) : ℂ) ≠ 0 := fun w hw h0 ↦ by
    have heq := cosh_eq_cos_strip hτ hν hw (sub_eq_zero.mp h0)
    have him := congr_arg Complex.im heq
    simp at him
    linarith [hw.2]
  have hdiff : ∀ R : ℝ, 0 ≤ R →
      DifferentiableOn ℂ f (uIcc (-R) R ×ℂ uIcc 0 ν) := fun R hR w hw ↦ by
    rw [uIcc_of_le (by linarith), uIcc_of_le (le_of_lt hν.1)] at hw
    refine DifferentiableAt.differentiableWithinAt ?_
    have hexp : DifferentiableAt ℂ
        (fun z : ℂ ↦ Complex.exp (-((a : ℝ) : ℂ) * Complex.cosh (z - Complex.I * (ν : ℂ)))) w :=
      ((Complex.differentiable_cosh.comp (differentiable_id.sub (differentiable_const _))).const_mul
        _).cexp.differentiableAt
    have hrat : DifferentiableAt ℂ
        (fun z : ℂ ↦ Complex.sinh z / (Complex.cosh z - ((Real.cos τ : ℝ) : ℂ))) w :=
      Complex.differentiable_sinh.differentiableAt.div
        (Complex.differentiable_cosh.differentiableAt.sub (differentiableAt_const _))
        (hden_ne w hw.2)
    exact hexp.mul hrat
  have htop_eq : ∀ s : ℝ, f ((s : ℂ) + (ν : ℂ) * Complex.I) =
      ((Real.exp (-α * nigOmega x μ δ * Real.cosh s) : ℝ) : ℂ) *
        (Complex.sinh ((s : ℂ) + (ν : ℂ) * Complex.I) /
          (Complex.cosh ((s : ℂ) + (ν : ℂ) * Complex.I) - ((Real.cos τ : ℝ) : ℂ))) := fun s ↦ by
    simp only [f, a]
    congr 1
    rw [show (s : ℂ) + (ν : ℂ) * Complex.I - Complex.I * (ν : ℂ) = (s : ℂ) by ring,
      ← Complex.ofReal_cosh, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 2; ring
  have hc_pos : 0 < a * Real.cos ν := by
    have hcos : 0 < Real.cos ν := by rw [cos_nigNu h]; exact div_pos hξ hω
    exact mul_pos (mul_pos hα hω) hcos
  have hshift : (∫ t : ℝ, f (t : ℂ)) - (∫ s : ℝ, f ((s : ℂ) + (ν : ℂ) * Complex.I)) = 0 := by
    refine contour_shift_limit (le_of_lt hν.1)
      (integrable_trans07_bottom h hξ)
      (by simpa only [htop_eq] using integrable_trans07_top h hξ (ne_of_gt hgt))
      (Filter.eventually_atTop.mpr ⟨0, fun R hR ↦ by
        simpa using Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
          ⟨-R, 0⟩ ⟨R, ν⟩ (hdiff R hR)⟩)
      (g := fun R : ℝ ↦ 8 * Real.exp (-(a * Real.cos ν) * Real.cosh R))
      (by simpa using (tendsto_exp_neg_mul_cosh_atTop hc_pos).const_mul 8)
      (Filter.eventually_atTop.mpr ⟨2, fun R hR y hy ↦ ⟨?_, ?_⟩⟩)
    · simp only [f, norm_mul]
      calc ‖Complex.exp (-((a : ℝ) : ℂ) *
              Complex.cosh ((R : ℂ) + (y : ℂ) * Complex.I - Complex.I * (ν : ℂ)))‖ *
            ‖Complex.sinh ((R : ℂ) + (y : ℂ) * Complex.I) /
              (Complex.cosh ((R : ℂ) + (y : ℂ) * Complex.I) - ((Real.cos τ : ℝ) : ℂ))‖
          ≤ Real.exp (-a * Real.cos ν * Real.cosh R) * 8 :=
            mul_le_mul (norm_exp_neg_mul_cosh_sub_I_mul_le (mul_pos hα hω) hν hy)
              (norm_sinh_div_cosh_sub_cos_le (by rwa [abs_of_nonneg (by linarith)]))
              (norm_nonneg _) (le_of_lt (Real.exp_pos _))
        _ = 8 * Real.exp (-(a * Real.cos ν) * Real.cosh R) := by
            rw [mul_comm, show -a * Real.cos ν * Real.cosh R = -(a * Real.cos ν) * Real.cosh R by
              ring]
    · simp only [f, norm_mul]
      calc ‖Complex.exp (-((a : ℝ) : ℂ) *
              Complex.cosh (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I - Complex.I * (ν : ℂ)))‖ *
            ‖Complex.sinh (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
              (Complex.cosh (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I) - ((Real.cos τ : ℝ) : ℂ))‖
          ≤ Real.exp (-a * Real.cos ν * Real.cosh (-R)) * 8 :=
            mul_le_mul (norm_exp_neg_mul_cosh_sub_I_mul_le (mul_pos hα hω) hν hy)
              (norm_sinh_div_cosh_sub_cos_le
                (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hR))
              (norm_nonneg _) (le_of_lt (Real.exp_pos _))
        _ = 8 * Real.exp (-(a * Real.cos ν) * Real.cosh R) := by
            rw [Real.cosh_neg, mul_comm,
              show -a * Real.cos ν * Real.cosh R = -(a * Real.cos ν) * Real.cosh R by ring]
  have hint_eq : (∫ t : ℝ, f (t : ℂ)) = ∫ s : ℝ, f ((s : ℂ) + (ν : ℂ) * Complex.I) :=
    sub_eq_zero.mp hshift
  rw [nigIntegralTrans07_def, nigShiftedIntegralG_def]
  congr 1
  calc ∫ t : ℝ, Complex.exp (-((a : ℝ) : ℂ) * Complex.cosh ((t : ℂ) - Complex.I * (ν : ℂ))) *
          (((Real.sinh t / (Real.cosh t - Real.cos τ) : ℝ)) : ℂ)
      = ∫ t : ℝ, f (t : ℂ) := by
        congr 1; ext t; simp only [f, Complex.ofReal_div, Complex.ofReal_sub,
          Complex.ofReal_sinh, Complex.ofReal_cosh]
    _ = ∫ s : ℝ, f ((s : ℂ) + (ν : ℂ) * Complex.I) := hint_eq
    _ = ∫ s : ℝ, ((Real.exp (-α * nigOmega x μ δ * Real.cosh s) : ℝ) : ℂ) *
          (Complex.sinh ((s : ℂ) + Complex.I * (ν : ℂ)) /
            (Complex.cosh ((s : ℂ) + Complex.I * (ν : ℂ)) - ((Real.cos τ : ℝ) : ℂ))) := by
        congr 1; ext s; rw [htop_eq, mul_comm Complex.I (ν : ℂ)]

/-- Contour shift of Eq. (2.7) to $\mathrm{Im}\, t = \nu$ when $\tau < \nu$ (crossing the simple
pole at $t = i\tau$ with residue contribution $1$, second line of Eq. (2.9) and Eq. (2.10)). -/
theorem nigIntegralTrans07_eq_one_sub_nigShiftedIntegralF {x α β μ δ : ℝ}
    (h : ValidNIGParams α β μ δ) (hξ : 0 < nigXi x μ) (hlt : nigTau α β < nigNu x μ δ) :
    nigIntegralTrans07 x α β μ δ = 1 - nigShiftedIntegralF x α β μ δ := by
  have hα := ((validNIGParams_iff ..).mp h).1
  have hω := nigOmega_pos (x := x) h
  have hτ := nigTau_mem_Ioo h
  have hν := nigNu_mem_Ioo_pi_div_two h hξ
  set τ := nigTau α β
  set ν := nigNu x μ δ
  set a := α * nigOmega x μ δ
  set s₀ : ℂ := Complex.I * (τ : ℂ)
  have hs₀_re : s₀.re = 0 := by simp [s₀]
  have hs₀_im : s₀.im = τ := by simp [s₀]
  have hcosh_s₀ : Complex.cosh s₀ = ((Real.cos τ : ℝ) : ℂ) := by
    simp [s₀, mul_comm Complex.I, Complex.cosh_mul_I, Complex.ofReal_cos]
  have hdslope_ne : ∀ w : ℂ, w.im ∈ Icc 0 ν → dslope Complex.cosh s₀ w ≠ 0 := fun w hw ↦ by
    by_cases hws : w = s₀
    · rw [hws, dslope_same, Complex.deriv_cosh]
      simp only [s₀, mul_comm Complex.I, Complex.sinh_mul_I, mul_ne_zero_iff,
        ← Complex.ofReal_sin, Complex.ofReal_ne_zero]
      exact ⟨ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hτ.1 hτ.2), Complex.I_ne_zero⟩
    · rw [dslope_of_ne _ hws, slope_def_field, hcosh_s₀]
      exact div_ne_zero (fun h0 ↦ hws (cosh_eq_cos_strip hτ hν hw (sub_eq_zero.mp h0)))
        (sub_ne_zero.mpr hws)
  let F : ℂ → ℂ := fun w ↦
    Complex.exp (-((a : ℝ) : ℂ) * Complex.cosh (w - Complex.I * (ν : ℂ))) *
      (Complex.sinh w / dslope Complex.cosh s₀ w)
  let f : ℂ → ℂ := fun w ↦
    Complex.exp (-((a : ℝ) : ℂ) * Complex.cosh (w - Complex.I * (ν : ℂ))) *
      (Complex.sinh w / (Complex.cosh w - ((Real.cos τ : ℝ) : ℂ)))
  have hf_eq : ∀ w : ℂ, w ≠ s₀ → (w - s₀)⁻¹ • F w = f w := fun w hws ↦ by
    simp only [F, f, smul_eq_mul, dslope_of_ne _ hws, slope_def_field, hcosh_s₀]
    have hne : w - s₀ ≠ 0 := sub_ne_zero.mpr hws
    field_simp [hne]
  have hdslope_diff : Differentiable ℂ (dslope Complex.cosh s₀) :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        Complex.differentiable_cosh.differentiableOn)
  have hF_diff : ∀ w : ℂ, w.im ∈ Icc 0 ν → DifferentiableAt ℂ F w := fun w hw ↦
    (((Complex.differentiable_cosh.comp (differentiable_id.sub (differentiable_const _))).const_mul
      _).cexp.differentiableAt).mul
      (Complex.differentiable_sinh.differentiableAt.div
        (hdslope_diff.differentiableAt) (hdslope_ne w hw))
  have hFs₀ : F s₀ = ((Real.exp (-β * nigXi x μ - δ * nigGamma α β) : ℝ) : ℂ) := by
    have hsinh_ne : Complex.sinh s₀ ≠ 0 := by
      simp only [s₀, mul_comm Complex.I, Complex.sinh_mul_I, mul_ne_zero_iff,
        ← Complex.ofReal_sin, Complex.ofReal_ne_zero]
      exact ⟨ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hτ.1 hτ.2), Complex.I_ne_zero⟩
    simp only [F, dslope_same, Complex.deriv_cosh, div_self hsinh_ne, mul_one, s₀, a]
    rw [neg_mul_cosh_I_mul_sub_eq, ← Complex.ofReal_neg,
      show -(α * nigOmega x μ δ * Real.cos (τ - ν)) =
        -α * nigOmega x μ δ * Real.cos (τ - ν) by ring,
      neg_mul_cos_nigTau_sub_nigNu h, Complex.ofReal_exp]
  have htop_eq : ∀ s : ℝ, f ((s : ℂ) + (ν : ℂ) * Complex.I) =
      ((Real.exp (-α * nigOmega x μ δ * Real.cosh s) : ℝ) : ℂ) *
        (Complex.sinh ((s : ℂ) + (ν : ℂ) * Complex.I) /
          (Complex.cosh ((s : ℂ) + (ν : ℂ) * Complex.I) - ((Real.cos τ : ℝ) : ℂ))) := fun s ↦ by
    simp only [f, a]
    congr 1
    rw [show (s : ℂ) + (ν : ℂ) * Complex.I - Complex.I * (ν : ℂ) = (s : ℂ) by ring,
      ← Complex.ofReal_cosh, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 2; ring
  have hrect : ∀ᶠ R : ℝ in atTop,
      (∫ x : ℝ in -R..R, f (x : ℂ)) -
        (∫ x : ℝ in -R..R, f ((x : ℂ) + (ν : ℂ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (0 : ℝ)..ν, f ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in (0 : ℝ)..ν, f (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        (2 * (Real.pi : ℂ) * Complex.I) • F s₀ := by
    refine Filter.eventually_atTop.mpr ⟨1, fun R hR ↦ ?_⟩
    have hcauchy := Complex.integral_boundary_rect_sub_inv_smul (F := F)
      (a := -R) (b := R) (c := 0) (d := ν) (s₀ := s₀)
      (by linarith [hs₀_re]) (by linarith [hs₀_re])
      (by linarith [hs₀_im, hτ.1]) (by linarith [hs₀_im, hlt])
      (fun z hz ↦ hF_diff z hz.2)
    have hbot_congr :
        (∫ x : ℝ in -R..R, ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I - s₀)⁻¹ •
          F ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) = ∫ x : ℝ in -R..R, f (x : ℂ) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      exact hf_eq (x : ℂ) (fun h0 ↦ by
        have him := congr_arg Complex.im h0; simp [hs₀_im] at him; linarith [hτ.1])
    have htop_congr :
        (∫ x : ℝ in -R..R, ((x : ℂ) + (ν : ℂ) * Complex.I - s₀)⁻¹ •
          F ((x : ℂ) + (ν : ℂ) * Complex.I)) =
          ∫ x : ℝ in -R..R, f ((x : ℂ) + (ν : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun x _ ↦ hf_eq _ (fun h0 ↦ ?_)
      have him := congr_arg Complex.im h0; simp [hs₀_im] at him; linarith [hlt]
    have hright_congr :
        (∫ y : ℝ in (0 : ℝ)..ν, ((R : ℂ) + (y : ℂ) * Complex.I - s₀)⁻¹ •
          F ((R : ℂ) + (y : ℂ) * Complex.I)) =
          ∫ y : ℝ in (0 : ℝ)..ν, f ((R : ℂ) + (y : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun y _ ↦ hf_eq _ (fun h0 ↦ ?_)
      have hre := congr_arg Complex.re h0; simp [hs₀_re] at hre; linarith
    have hleft_congr :
        (∫ y : ℝ in (0 : ℝ)..ν, (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I - s₀)⁻¹ •
          F (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
          ∫ y : ℝ in (0 : ℝ)..ν, f (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun y _ ↦ hf_eq _ (fun h0 ↦ ?_)
      have hre := congr_arg Complex.re h0; simp [hs₀_re] at hre; linarith
    rwa [hbot_congr, htop_congr, hright_congr, hleft_congr] at hcauchy
  have hc_pos : 0 < a * Real.cos ν := by
    have hcos : 0 < Real.cos ν := by rw [cos_nigNu h]; exact div_pos hξ hω
    exact mul_pos (mul_pos hα hω) hcos
  have hshift := contour_shift_limit (le_of_lt hν.1)
    (integrable_trans07_bottom h hξ)
    (by simpa only [htop_eq] using integrable_trans07_top h hξ (ne_of_lt hlt))
    hrect
    (g := fun R : ℝ ↦ 8 * Real.exp (-(a * Real.cos ν) * Real.cosh R))
    (by simpa using (tendsto_exp_neg_mul_cosh_atTop hc_pos).const_mul 8)
    (Filter.eventually_atTop.mpr ⟨2, fun R hR y hy ↦ ⟨by
      simp only [f, norm_mul]
      calc _ ≤ Real.exp (-a * Real.cos ν * Real.cosh R) * 8 :=
            mul_le_mul (norm_exp_neg_mul_cosh_sub_I_mul_le (mul_pos hα hω) hν hy)
              (norm_sinh_div_cosh_sub_cos_le (by rwa [abs_of_nonneg (by linarith)]))
              (norm_nonneg _) (le_of_lt (Real.exp_pos _))
        _ = 8 * Real.exp (-(a * Real.cos ν) * Real.cosh R) := by
            rw [mul_comm, show -a * Real.cos ν * Real.cosh R = -(a * Real.cos ν) * Real.cosh R by
              ring],
      by
      simp only [f, norm_mul]
      calc _ ≤ Real.exp (-a * Real.cos ν * Real.cosh (-R)) * 8 :=
            mul_le_mul (norm_exp_neg_mul_cosh_sub_I_mul_le (mul_pos hα hω) hν hy)
              (norm_sinh_div_cosh_sub_cos_le
                (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hR))
              (norm_nonneg _) (le_of_lt (Real.exp_pos _))
        _ = 8 * Real.exp (-(a * Real.cos ν) * Real.cosh R) := by
            rw [Real.cosh_neg, mul_comm,
              show -a * Real.cos ν * Real.cosh R = -(a * Real.cos ν) * Real.cosh R by ring]⟩⟩)
  have hbot_eq : (∫ t : ℝ, Complex.exp (-((a : ℝ) : ℂ) *
        Complex.cosh ((t : ℂ) - Complex.I * (ν : ℂ))) *
      (((Real.sinh t / (Real.cosh t - Real.cos τ) : ℝ)) : ℂ)) = ∫ t : ℝ, f (t : ℂ) := by
    congr 1; ext t; simp only [f, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_sinh, Complex.ofReal_cosh]
  have htop_neg : (∫ s : ℝ, ((Real.exp (-α * nigOmega x μ δ * Real.cosh s) : ℝ) : ℂ) *
      (Complex.sinh ((s : ℂ) + Complex.I * (ν : ℂ)) /
        (((Real.cos τ : ℝ) : ℂ) - Complex.cosh ((s : ℂ) + Complex.I * (ν : ℂ))))) =
      -(∫ s : ℝ, f ((s : ℂ) + (ν : ℂ) * Complex.I)) := by
    rw [← integral_neg]; congr 1; ext s
    rw [htop_eq, mul_comm Complex.I (ν : ℂ), ← mul_neg, ← div_neg, neg_sub]
  rw [nigIntegralTrans07_def, nigShiftedIntegralF_def, hbot_eq, htop_neg]
  have hdiff_eq : (∫ t : ℝ, f (t : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I) * ((Real.exp (-β * nigXi x μ - δ * nigGamma α β) : ℝ) : ℂ) +
        ∫ s : ℝ, f ((s : ℂ) + (ν : ℂ) * Complex.I) := by
    rw [hFs₀, smul_eq_mul] at hshift
    exact eq_add_of_sub_eq hshift
  rw [hdiff_eq]
  have hexp_mul :
      ((Real.exp (δ * nigGamma α β + β * nigXi x μ) : ℝ) : ℂ) *
        ((Real.exp (-β * nigXi x μ - δ * nigGamma α β) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add,
      show δ * nigGamma α β + β * nigXi x μ + (-β * nigXi x μ - δ * nigGamma α β) = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
      Complex.I_ne_zero
  rw [mul_add, show ((Real.exp (δ * nigGamma α β + β * nigXi x μ) : ℝ) : ℂ) /
        (2 * (Real.pi : ℂ) * Complex.I) *
      ((2 * (Real.pi : ℂ) * Complex.I) *
        ((Real.exp (-β * nigXi x μ - δ * nigGamma α β) : ℝ) : ℂ)) = 1 by
    calc _ = ((Real.exp (δ * nigGamma α β + β * nigXi x μ) : ℝ) : ℂ) *
            ((Real.exp (-β * nigXi x μ - δ * nigGamma α β) : ℝ) : ℂ) := by
          field_simp [h2piI]
      _ = 1 := hexp_mul]
  ring

/-- Combined Section 2 chain for $\xi > 0$ and $\nu < \tau$: `nigComplementaryElem` equals
`nigShiftedIntegralG` (Eqs. (1.4) -> (2.7) -> first line of (2.9)). -/
theorem nigComplementaryElem_eq_nigShiftedIntegralG {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hξ : 0 < nigXi x μ) (hgt : nigNu x μ δ < nigTau α β) :
    ((nigComplementaryElem x α β μ δ : ℝ) : ℂ) = nigShiftedIntegralG x α β μ δ := by
  rw [nigComplementaryElem_eq_nigIntegralTrans07 h hξ,
    nigIntegralTrans07_eq_nigShiftedIntegralG h hξ hgt]

/-- Combined Section 2 chain for $\xi > 0$ and $\tau < \nu$: `nigComplementaryElem` equals
`1 - nigShiftedIntegralF` (Eqs. (1.4) -> (2.7) -> second line of (2.9)). -/
theorem nigComplementaryElem_eq_one_sub_nigShiftedIntegralF {x α β μ δ : ℝ}
    (h : ValidNIGParams α β μ δ) (hξ : 0 < nigXi x μ) (hlt : nigTau α β < nigNu x μ δ) :
    ((nigComplementaryElem x α β μ δ : ℝ) : ℂ) = 1 - nigShiftedIntegralF x α β μ δ := by
  rw [nigComplementaryElem_eq_nigIntegralTrans07 h hξ,
    nigIntegralTrans07_eq_one_sub_nigShiftedIntegralF h hξ hlt]

/-- Combined Sections 2–3 real identity for $\xi > 0$ and $\tau < \nu$:
`1 - nigComplementaryElem = nigIntegralPrep05` (Eqs. (1.4) -> (2.9) -> (3.3) -> (3.5)). -/
theorem one_sub_nigComplementaryElem_eq_nigIntegralPrep05 {x α β μ δ : ℝ}
    (h : ValidNIGParams α β μ δ) (hξ : 0 < nigXi x μ) (hlt : nigTau α β < nigNu x μ δ) :
    1 - nigComplementaryElem x α β μ δ = nigIntegralPrep05 x α β μ δ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, Complex.ofReal_one,
    nigComplementaryElem_eq_one_sub_nigShiftedIntegralF h hξ hlt, sub_sub_cancel,
    nigShiftedIntegralF_eq_nigIntegralPrep03 h (ne_of_lt hlt),
    nigIntegralPrep03_eq_nigIntegralPrep05]

/-! ### Section 1: Bessel-$K_0$/$K_1$ Fourier integrals and Eqs. (1.4), (1.6) -/

/-- Fourier cosine integral representation of the modified Bessel function $K_0$:
$K_0(\alpha\sqrt{u^2 + \delta^2}) =
\int_0^\infty \frac{e^{-u\sqrt{r^2+\alpha^2}}}{\sqrt{r^2+\alpha^2}} \cos(\delta r)\,dr$
for $\alpha, u, \delta > 0$. -/
theorem besselK_zero_eq_cosine_integral {α u δ : ℝ} (hα : 0 < α) (hu : 0 < u) (hδ : 0 < δ) :
    Real.besselK 0 (α * Real.sqrt (u ^ 2 + δ ^ 2)) =
      ∫ r in Ioi (0 : ℝ),
        Real.exp (-u * Real.sqrt (r ^ 2 + α ^ 2)) / Real.sqrt (r ^ 2 + α ^ 2) *
          Real.cos (δ * r) := by
  set ω := Real.sqrt (u ^ 2 + δ ^ 2)
  have hω : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hωsq : ω ^ 2 = u ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
  set θ := Real.arccos (u / ω)
  have hθ : θ ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arccos_pos.mpr ((div_lt_one hω).mpr (by nlinarith)),
      Real.arccos_lt_pi_div_two.mpr (div_pos hu hω)⟩
  have hcosθ : Real.cos θ = u / ω :=
    Real.cos_arccos ((le_div_iff₀ hω).mpr (by nlinarith)) ((div_le_one hω).mpr (by nlinarith))
  have hsinθ : Real.sin θ = δ / ω := by
    rw [Real.sin_arccos,
      show 1 - (u / ω) ^ 2 = δ ^ 2 / ω ^ 2 by field_simp [ne_of_gt hω]; linarith,
      Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq (le_of_lt hδ), Real.sqrt_sq (le_of_lt hω)]
  let φ : ℝ → ℝ := fun s ↦ α * Real.sinh s
  have himg : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext r; simp only [mem_image, mem_Ioi, φ]
    refine ⟨fun ⟨s, hs, hEq⟩ ↦ hEq ▸ mul_pos hα (Real.sinh_pos_iff.mpr hs), fun hr ↦ ?_⟩
    refine ⟨Real.log (r / α + Real.sqrt ((r / α) ^ 2 + 1)), Real.log_pos ?_,
      by rw [sinh_log_add_sqrt, mul_div_cancel₀ _ (ne_of_gt hα)]⟩
    have h1 : 1 ≤ Real.sqrt ((r / α) ^ 2 + 1) :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg (r / α)]))
    linarith [div_pos hr hα]
  have hsub :
      (∫ r in Ioi (0 : ℝ),
        Real.exp (-u * Real.sqrt (r ^ 2 + α ^ 2)) / Real.sqrt (r ^ 2 + α ^ 2) *
          Real.cos (δ * r)) =
        ∫ s in Ioi (0 : ℝ), Real.exp (-α * u * Real.cosh s) * Real.cos (α * δ * Real.sinh s) := by
    conv_lhs => rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun s _ ↦ ((Real.hasDerivAt_sinh s).const_mul α).hasDerivWithinAt)
      (fun _ _ _ _ heq ↦ Real.sinh_injective (mul_left_cancel₀ (ne_of_gt hα) heq))]
    congr 1; ext s
    have hch := Real.cosh_pos s
    have hsq : Real.sqrt ((α * Real.sinh s) ^ 2 + α ^ 2) = α * Real.cosh s := by
      rw [show (α * Real.sinh s) ^ 2 + α ^ 2 = (α * Real.cosh s) ^ 2 by
        nlinarith [Real.cosh_sq_sub_sinh_sq s], Real.sqrt_sq (by positivity)]
    simp only [smul_eq_mul, abs_of_pos (mul_pos hα hch), hsq]
    rw [show -u * (α * Real.cosh s) = -α * u * Real.cosh s by ring,
      show δ * (α * Real.sinh s) = α * δ * Real.sinh s by ring]
    field_simp [ne_of_gt hα, ne_of_gt hch]
  let f : ℂ → ℂ := fun w ↦
    Complex.exp (-((α * ω : ℝ) : ℂ) * Complex.cosh (w - Complex.I * (θ : ℂ)))
  have hf_bot : ∀ s : ℝ, f (s : ℂ) =
      ((Real.exp (-α * u * Real.cosh s) * Real.cos (α * δ * Real.sinh s) : ℝ) : ℂ) +
        Complex.I * ((Real.exp (-α * u * Real.cosh s) * Real.sin (α * δ * Real.sinh s) : ℝ) : ℂ) :=
    fun s ↦ by
      have harg : -((α * ω : ℝ) : ℂ) * Complex.cosh ((s : ℂ) - Complex.I * (θ : ℂ)) =
          ((-α * u * Real.cosh s : ℝ) : ℂ) + ((α * δ * Real.sinh s : ℝ) : ℂ) * Complex.I := by
        rw [show (s : ℂ) - Complex.I * (θ : ℂ) = (s : ℂ) + Complex.I * ((-θ : ℝ) : ℂ) by
            push_cast; ring,
          cosh_add_I_mul_eq, Real.cos_neg, Real.sin_neg, hcosθ, hsinθ]
        apply Complex.ext <;>
          simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
            Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, zero_mul, one_mul, add_zero, zero_add,
            sub_zero, neg_zero] <;>
          field_simp [ne_of_gt hω]
      simp only [f, harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
  have hf_top : ∀ s : ℝ, f ((s : ℂ) + (θ : ℂ) * Complex.I) =
      ((Real.exp (-(α * ω) * Real.cosh s) : ℝ) : ℂ) := fun s ↦ by
    simp only [f, show (s : ℂ) + (θ : ℂ) * Complex.I - Complex.I * (θ : ℂ) = (s : ℂ) by ring,
      ← Complex.ofReal_cosh, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  have hint_bot : Integrable (fun s : ℝ ↦ f (s : ℂ)) volume := by
    refine (integrable_exp_neg_mul_cosh (mul_pos hα hu)).mono'
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_cosh.comp
        (Complex.continuous_ofReal.sub continuous_const)))).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ ?_)
    have h1 := norm_exp_neg_mul_cosh_sub_I_mul_le (a := α * ω) (ν := θ) (x := s) (y := 0)
      (mul_pos hα hω) hθ ⟨le_refl 0, le_of_lt hθ.1⟩
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1
    rwa [hcosθ, show -(α * ω) * (u / ω) = -(α * u) by field_simp [ne_of_gt hω]] at h1
  have hint_top : Integrable (fun s : ℝ ↦ f ((s : ℂ) + (θ : ℂ) * Complex.I)) volume := by
    have hfn : (fun s : ℝ ↦ f ((s : ℂ) + (θ : ℂ) * Complex.I)) =
        fun s : ℝ ↦ ((Real.exp (-(α * ω) * Real.cosh s) : ℝ) : ℂ) := funext hf_top
    rw [hfn]
    exact (integrable_exp_neg_mul_cosh (mul_pos hα hω)).ofReal
  have hc_pos : 0 < α * ω * Real.cos θ := by
    rw [hcosθ]; exact mul_pos (mul_pos hα hω) (div_pos hu hω)
  have hshift : (∫ s : ℝ, f (s : ℂ)) - (∫ s : ℝ, f ((s : ℂ) + (θ : ℂ) * Complex.I)) = 0 := by
    refine contour_shift_limit (le_of_lt hθ.1) hint_bot hint_top
      (Filter.eventually_atTop.mpr ⟨0, fun R _ ↦ by
        have hdiff : Differentiable ℂ f :=
          ((Complex.differentiable_cosh.comp
            (differentiable_id.sub (differentiable_const _))).const_mul _).cexp
        simpa using Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
          ⟨-R, 0⟩ ⟨R, θ⟩ hdiff.differentiableOn⟩)
      (g := fun R : ℝ ↦ Real.exp (-(α * ω * Real.cos θ) * Real.cosh R))
      (tendsto_exp_neg_mul_cosh_atTop hc_pos)
      (Filter.eventually_atTop.mpr ⟨0, fun R _ y hy ↦ ⟨?_, ?_⟩⟩)
    · have h1 := norm_exp_neg_mul_cosh_sub_I_mul_le (a := α * ω) (ν := θ)
        (x := R) (y := y) (mul_pos hα hω) hθ hy
      rwa [show -(α * ω) * Real.cos θ * Real.cosh R = -(α * ω * Real.cos θ) * Real.cosh R by
        ring] at h1
    · have h1 := norm_exp_neg_mul_cosh_sub_I_mul_le (a := α * ω) (ν := θ)
        (x := -R) (y := y) (mul_pos hα hω) hθ hy
      rwa [Real.cosh_neg,
        show -(α * ω) * Real.cos θ * Real.cosh R = -(α * ω * Real.cos θ) * Real.cosh R by
          ring] at h1
  have hre_eq : (∫ s : ℝ, (f (s : ℂ)).re) = ∫ s : ℝ, (f ((s : ℂ) + (θ : ℂ) * Complex.I)).re := by
    have h1 := Complex.reCLM.integral_comp_comm hint_bot
    have h2 := Complex.reCLM.integral_comp_comm hint_top
    simp only [Complex.reCLM_apply] at h1 h2
    rw [h1, h2, sub_eq_zero.mp hshift]
  have hbot_re : ∀ s : ℝ, (f (s : ℂ)).re =
      Real.exp (-α * u * Real.cosh s) * Real.cos (α * δ * Real.sinh s) := fun s ↦ by
    rw [hf_bot]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have htop_re : ∀ s : ℝ, (f ((s : ℂ) + (θ : ℂ) * Complex.I)).re =
      Real.exp (-(α * ω) * Real.cosh s) := fun s ↦ by
    rw [hf_top]; exact Complex.ofReal_re _
  simp_rw [hbot_re, htop_re] at hre_eq
  rw [hsub, integral_Ioi_zero_eq_half_integral_of_even (fun s ↦ by
      rw [Real.cosh_neg, Real.sinh_neg, mul_neg, Real.cos_neg]),
    hre_eq, ← integral_Ioi_zero_eq_half_integral_of_even (fun s ↦ by rw [Real.cosh_neg]),
    Real.besselK_def]
  simp

/-- Fourier sine integral representation of the modified Bessel function $K_1$:
$\frac{\alpha\delta}{\sqrt{u^2 + \delta^2}} K_1(\alpha\sqrt{u^2 + \delta^2}) =
\int_0^\infty \frac{r e^{-u\sqrt{r^2+\alpha^2}}}{\sqrt{r^2+\alpha^2}} \sin(\delta r)\,dr$
for $\alpha, u, \delta > 0$. -/
theorem besselK_one_mul_eq_sine_integral {α u δ : ℝ} (hα : 0 < α) (hu : 0 < u) (hδ : 0 < δ) :
    α * δ * Real.besselK 1 (α * Real.sqrt (u ^ 2 + δ ^ 2)) / Real.sqrt (u ^ 2 + δ ^ 2) =
      ∫ r in Ioi (0 : ℝ),
        r * Real.exp (-u * Real.sqrt (r ^ 2 + α ^ 2)) / Real.sqrt (r ^ 2 + α ^ 2) *
          Real.sin (δ * r) := by
  let LHS : ℝ → ℝ := fun d ↦ Real.besselK 0 (α * Real.sqrt (u ^ 2 + d ^ 2))
  let F : ℝ → ℝ → ℝ := fun d r ↦
    Real.exp (-u * Real.sqrt (r ^ 2 + α ^ 2)) / Real.sqrt (r ^ 2 + α ^ 2) * Real.cos (d * r)
  let F' : ℝ → ℝ → ℝ := fun d r ↦
    -(r * Real.exp (-u * Real.sqrt (r ^ 2 + α ^ 2)) / Real.sqrt (r ^ 2 + α ^ 2) * Real.sin (d * r))
  let RHS : ℝ → ℝ := fun d ↦ ∫ r in Ioi (0 : ℝ), F d r
  have hLHS_deriv : HasDerivAt LHS
      (-(α * δ * Real.besselK 1 (α * Real.sqrt (u ^ 2 + δ ^ 2)) / Real.sqrt (u ^ 2 + δ ^ 2)))
      δ := by
    have hsq_pos : 0 < u ^ 2 + δ ^ 2 := by positivity
    have hinner : HasDerivAt (fun d : ℝ ↦ u ^ 2 + d ^ 2) (2 * δ) δ := by
      have h1 : HasDerivAt (fun d : ℝ ↦ u ^ 2 + d ^ 2) (0 + (2 : ℕ) * δ ^ (2 - 1)) δ :=
        (hasDerivAt_const δ (u ^ 2)).add (hasDerivAt_pow 2 δ)
      simpa using h1
    have hsqrt : HasDerivAt (fun d : ℝ ↦ Real.sqrt (u ^ 2 + d ^ 2))
        (2 * δ / (2 * Real.sqrt (u ^ 2 + δ ^ 2))) δ :=
      hinner.sqrt (ne_of_gt hsq_pos)
    have hmul : HasDerivAt (fun d : ℝ ↦ α * Real.sqrt (u ^ 2 + d ^ 2))
        (α * (2 * δ / (2 * Real.sqrt (u ^ 2 + δ ^ 2)))) δ :=
      hsqrt.const_mul α
    have hK := Real.hasDerivAt_besselK 0 (mul_pos hα (Real.sqrt_pos.mpr hsq_pos))
    have hcomp := hK.comp δ hmul
    have hval : -(Real.besselK (0 - 1) (α * Real.sqrt (u ^ 2 + δ ^ 2)) +
          Real.besselK (0 + 1) (α * Real.sqrt (u ^ 2 + δ ^ 2))) / 2 *
        (α * (2 * δ / (2 * Real.sqrt (u ^ 2 + δ ^ 2)))) =
        -(α * δ * Real.besselK 1 (α * Real.sqrt (u ^ 2 + δ ^ 2)) / Real.sqrt (u ^ 2 + δ ^ 2)) := by
      rw [zero_sub, zero_add, Real.besselK_neg_left]
      have hrt : Real.sqrt (u ^ 2 + δ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsq_pos)
      field_simp [hrt]; ring
    exact hval ▸ hcomp
  have hcont_F : ∀ d : ℝ, Continuous (F d) := fun d ↦
    ((Real.continuous_exp.comp (continuous_const.mul
      (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)))).div
      (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
      (fun r ↦ ne_of_gt (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg r)
        (sq_pos_of_pos hα))))).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hcont_F' : Continuous (F' δ) :=
    (((continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul
      (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))))).div
      (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
      (fun r ↦ ne_of_gt (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg r)
        (sq_pos_of_pos hα))))).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg
  have hF_int : Integrable (F δ) (volume.restrict (Ioi (0 : ℝ))) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) (0 : ℝ)).const_mul α⁻¹).mono'
      (hcont_F δ).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_)
    have hr0 : 0 < r := hr
    have hrt_r : r ≤ Real.sqrt (r ^ 2 + α ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg α])
    have hrt_a : α ≤ Real.sqrt (r ^ 2 + α ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg r])
    have hexp_le : Real.exp (-u * Real.sqrt (r ^ 2 + α ^ 2)) ≤ Real.exp (-u * r) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    calc Real.exp (-u * Real.sqrt (r ^ 2 + α ^ 2)) / Real.sqrt (r ^ 2 + α ^ 2) * |Real.cos (δ * r)|
        ≤ Real.exp (-u * r) / α * 1 :=
          mul_le_mul (div_le_div₀ (le_of_lt (Real.exp_pos _)) hexp_le hα hrt_a)
            (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = α⁻¹ * Real.exp (-u * r) := by ring
  have hRHS_deriv : HasDerivAt RHS (∫ r in Ioi (0 : ℝ), F' δ r) δ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioi (0 : ℝ))
      (bound := fun r : ℝ ↦ Real.exp (-u * r))
      (Ioi_mem_nhds hδ)
      (Eventually.of_forall fun d ↦ (hcont_F d).aestronglyMeasurable)
      hF_int hcont_F'.aestronglyMeasurable ?_
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) (0 : ℝ)) ?_).2
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr d _ ↦ ?_
      have hr0 : 0 < r := hr
      have hrt_pos : 0 < Real.sqrt (r ^ 2 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hrt_r : r ≤ Real.sqrt (r ^ 2 + α ^ 2) :=
        Real.le_sqrt_of_sq_le (by linarith [sq_nonneg α])
      have hexp_le : Real.exp (-u * Real.sqrt (r ^ 2 + α ^ 2)) ≤ Real.exp (-u * r) :=
        Real.exp_le_exp.mpr (by nlinarith)
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_div, abs_mul, abs_of_pos hr0,
        abs_of_pos (Real.exp_pos _), abs_of_pos hrt_pos]
      calc r * Real.exp (-u * Real.sqrt (r ^ 2 + α ^ 2)) / Real.sqrt (r ^ 2 + α ^ 2) *
            |Real.sin (d * r)|
          ≤ (r / Real.sqrt (r ^ 2 + α ^ 2)) * Real.exp (-u * r) * 1 := by
            rw [mul_div_right_comm]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left hexp_le (div_nonneg (le_of_lt hr0) (le_of_lt hrt_pos)))
              (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
        _ ≤ 1 * Real.exp (-u * r) * 1 := by
            gcongr; exact (div_le_one hrt_pos).mpr hrt_r
        _ = Real.exp (-u * r) := by ring
    · refine Eventually.of_forall fun r d _ ↦ ?_
      have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t * r)) (-Real.sin (d * r) * r) d := by
        simpa [Function.comp_def] using (Real.hasDerivAt_cos (d * r)).comp d
          ((hasDerivAt_id d).mul_const r)
      have hmul := hcos.const_mul
        (Real.exp (-u * Real.sqrt (r ^ 2 + α ^ 2)) / Real.sqrt (r ^ 2 + α ^ 2))
      convert hmul using 1
      dsimp [F']; ring
  have hEq : LHS =ᶠ[𝓝 δ] RHS :=
    Filter.eventually_of_mem (Ioi_mem_nhds hδ) fun d hd ↦
      besselK_zero_eq_cosine_integral hα hu hd
  have hderiv_eq := (hLHS_deriv.congr_of_eventuallyEq hEq.symm).unique hRHS_deriv
  rw [integral_neg] at hderiv_eq
  exact neg_injective hderiv_eq

private lemma sqrt_sq_add_sub_ge_linear {α β r : ℝ} (hα : 0 < α) (hβ : β < α) (hr : 0 ≤ r) :
    min ((α - β) / (2 * α)) (1 / 2) * (r + α) ≤ Real.sqrt (r ^ 2 + α ^ 2) - β := by
  have hrt_a : α ≤ Real.sqrt (r ^ 2 + α ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg r])
  have hrt_lin : (r + α) / 2 ≤ Real.sqrt (r ^ 2 + α ^ 2) := by
    rw [← sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (r - α)]
  rcases le_or_gt 0 β with hβ0 | hβ0
  · have h1 : (α - β) / α * Real.sqrt (r ^ 2 + α ^ 2) ≤ Real.sqrt (r ^ 2 + α ^ 2) - β := by
      have : Real.sqrt (r ^ 2 + α ^ 2) - β - (α - β) / α * Real.sqrt (r ^ 2 + α ^ 2) =
          β / α * (Real.sqrt (r ^ 2 + α ^ 2) - α) := by field_simp [ne_of_gt hα]; ring
      nlinarith [div_nonneg hβ0 (le_of_lt hα)]
    calc min ((α - β) / (2 * α)) (1 / 2) * (r + α)
        ≤ (α - β) / (2 * α) * (r + α) := by gcongr; exact min_le_left _ _
      _ = (α - β) / α * ((r + α) / 2) := by ring
      _ ≤ (α - β) / α * Real.sqrt (r ^ 2 + α ^ 2) :=
          mul_le_mul_of_nonneg_left hrt_lin (div_nonneg (by linarith) (le_of_lt hα))
      _ ≤ Real.sqrt (r ^ 2 + α ^ 2) - β := h1
  · calc min ((α - β) / (2 * α)) (1 / 2) * (r + α)
        ≤ (1 / 2) * (r + α) := by gcongr; exact min_le_right _ _
      _ = (r + α) / 2 := by ring
      _ ≤ Real.sqrt (r ^ 2 + α ^ 2) := hrt_lin
      _ ≤ Real.sqrt (r ^ 2 + α ^ 2) - β := by linarith

private lemma nigKernel_prod_integrable {ξ α β δ : ℝ} (hα : 0 < α) (hβ : β < α) (hξ : 0 < ξ) :
    Integrable (Function.uncurry fun u r : ℝ ↦
      r * Real.exp (-u * (Real.sqrt (r ^ 2 + α ^ 2) - β)) /
        Real.sqrt (r ^ 2 + α ^ 2) * Real.sin (δ * r))
      ((volume.restrict (Ioi ξ)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  set c : ℝ := min ((α - β) / (2 * α)) (1 / 2)
  have hc : 0 < c := lt_min (div_pos (by linarith) (by positivity)) (by norm_num)
  have hprod : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(c * α) * p.1) * Real.exp (-(c * ξ) * p.2))
      ((volume.restrict (Ioi ξ)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hc hα)) ξ).mul_prod
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hc hξ)) (0 : ℝ))
  have hcont : Continuous (Function.uncurry fun u r : ℝ ↦
      r * Real.exp (-u * (Real.sqrt (r ^ 2 + α ^ 2) - β)) /
        Real.sqrt (r ^ 2 + α ^ 2) * Real.sin (δ * r)) := by
    have hrt : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (p.2 ^ 2 + α ^ 2)) :=
      Real.continuous_sqrt.comp ((continuous_snd.pow 2).add continuous_const)
    exact ((continuous_snd.mul (Real.continuous_exp.comp
      (continuous_fst.neg.mul (hrt.sub continuous_const)))).div hrt
      (fun p ↦ ne_of_gt (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg p.2)
        (sq_pos_of_pos hα))))).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_snd))
  refine hprod.mono' hcont.aestronglyMeasurable ?_
  have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi ξ)).prod (volume.restrict (Ioi (0 : ℝ))),
      p.1 ∈ Ioi ξ ∧ p.2 ∈ Ioi (0 : ℝ) := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact ⟨hu, hr⟩
  refine hae.mono fun ⟨u, r⟩ ⟨hu, hr⟩ ↦ ?_
  have hu' : ξ < u := hu
  have hr' : 0 < r := hr
  have hrt_pos : 0 < Real.sqrt (r ^ 2 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrt_r : r ≤ Real.sqrt (r ^ 2 + α ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg α])
  have hlin : c * (r + α) ≤ Real.sqrt (r ^ 2 + α ^ 2) - β :=
    sqrt_sq_add_sub_ge_linear hα hβ (le_of_lt hr')
  have hexp_le : Real.exp (-u * (Real.sqrt (r ^ 2 + α ^ 2) - β)) ≤
      Real.exp (-(c * α) * u + -(c * ξ) * r) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_pos hc hr'])
  simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hr',
    abs_of_pos (Real.exp_pos _), abs_of_pos hrt_pos]
  calc r * Real.exp (-u * (Real.sqrt (r ^ 2 + α ^ 2) - β)) / Real.sqrt (r ^ 2 + α ^ 2) *
        |Real.sin (δ * r)|
      ≤ (r / Real.sqrt (r ^ 2 + α ^ 2)) * Real.exp (-(c * α) * u + -(c * ξ) * r) * 1 := by
        rw [mul_div_right_comm]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hexp_le (div_nonneg (le_of_lt hr') (le_of_lt hrt_pos)))
          (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
    _ ≤ 1 * Real.exp (-(c * α) * u + -(c * ξ) * r) * 1 := by
        gcongr; exact (div_le_one hrt_pos).mpr hrt_r
    _ = Real.exp (-(c * α) * u) * Real.exp (-(c * ξ) * r) := by
        rw [one_mul, mul_one, Real.exp_add]

private lemma nigPDFBessel_add_eq_integral {α β μ δ u : ℝ} (h : ValidNIGParams α β μ δ)
    (hu : 0 < u) :
    nigPDFBessel α β μ δ (u + μ) =
      Real.exp (δ * nigGamma α β) / Real.pi *
        ∫ r in Ioi (0 : ℝ),
          r * Real.exp (-u * (Real.sqrt (r ^ 2 + α ^ 2) - β)) /
            Real.sqrt (r ^ 2 + α ^ 2) * Real.sin (δ * r) := by
  rcases (validNIGParams_iff ..).mp h with ⟨hα, _, _, hδ⟩
  rw [nigPDFBessel_def, add_sub_cancel_right, add_comm (δ ^ 2) (u ^ 2)]
  have hK := besselK_one_mul_eq_sine_integral hα hu hδ
  calc α * δ * Real.exp (δ * nigGamma α β) / Real.pi *
        (Real.besselK 1 (α * Real.sqrt (u ^ 2 + δ ^ 2)) / Real.sqrt (u ^ 2 + δ ^ 2)) *
        Real.exp (β * u)
      = Real.exp (δ * nigGamma α β) / Real.pi *
        ((α * δ * Real.besselK 1 (α * Real.sqrt (u ^ 2 + δ ^ 2)) / Real.sqrt (u ^ 2 + δ ^ 2)) *
          Real.exp (β * u)) := by ring
    _ = Real.exp (δ * nigGamma α β) / Real.pi *
        ((∫ r in Ioi (0 : ℝ),
            r * Real.exp (-u * Real.sqrt (r ^ 2 + α ^ 2)) /
              Real.sqrt (r ^ 2 + α ^ 2) * Real.sin (δ * r)) * Real.exp (β * u)) := by rw [hK]
    _ = Real.exp (δ * nigGamma α β) / Real.pi *
        ∫ r in Ioi (0 : ℝ),
          r * Real.exp (-u * (Real.sqrt (r ^ 2 + α ^ 2) - β)) /
            Real.sqrt (r ^ 2 + α ^ 2) * Real.sin (δ * r) := by
        rw [← integral_mul_const]
        congr 2; ext r
        rw [show Real.exp (-u * (Real.sqrt (r ^ 2 + α ^ 2) - β)) =
          Real.exp (-u * Real.sqrt (r ^ 2 + α ^ 2)) * Real.exp (β * u) by
          rw [← Real.exp_add]; congr 1; ring]
        ring

private lemma integrableOn_nigPDFBessel_Ioi {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hξ : 0 < nigXi x μ) :
    IntegrableOn (nigPDFBessel α β μ δ) (Ioi x) := by
  rcases (validNIGParams_iff ..).mp h with ⟨hα, _, hβ2, _⟩
  have hshift_int : IntegrableOn (fun u : ℝ ↦ nigPDFBessel α β μ δ (u + μ)) (Ioi (nigXi x μ)) := by
    have h1 := ((nigKernel_prod_integrable (δ := δ) hα hβ2 hξ).integral_prod_left).const_mul
      (Real.exp (δ * nigGamma α β) / Real.pi)
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (nigPDFBessel_add_eq_integral h (lt_trans hξ hu)).symm
  have hpre : (fun u : ℝ ↦ u + μ) ⁻¹' Ioi x = Ioi (nigXi x μ) := by
    ext u; simp only [mem_preimage, mem_Ioi, nigXi_def]; exact sub_lt_iff_lt_add.symm
  exact ((measurePreserving_add_right (volume : Measure ℝ) μ).integrableOn_comp_preimage
    (MeasurableEquiv.addRight μ).measurableEmbedding).mp (hpre ▸ hshift_int)

/-- Equivalence of the Bessel-$K_1$ tail integral and the elementary-function representation
$G(x; \alpha, \beta, \mu, \delta)$ for $\xi = x - \mu > 0$ (Eq. (1.4)). -/
theorem integral_Ioi_nigPDFBessel_eq_nigComplementaryElem {x α β μ δ : ℝ}
    (h : ValidNIGParams α β μ δ) (hξ : 0 < nigXi x μ) :
    ∫ t in Ioi x, nigPDFBessel α β μ δ t = nigComplementaryElem x α β μ δ := by
  rcases (validNIGParams_iff ..).mp h with ⟨hα, _, hβ2, _⟩
  have hpre : (fun u : ℝ ↦ u + μ) ⁻¹' Ioi x = Ioi (nigXi x μ) := by
    ext u; simp only [mem_preimage, mem_Ioi, nigXi_def]; exact sub_lt_iff_lt_add.symm
  have hshift : (∫ t in Ioi x, nigPDFBessel α β μ δ t) =
      ∫ u in Ioi (nigXi x μ), nigPDFBessel α β μ δ (u + μ) := by
    rw [← hpre]
    exact ((measurePreserving_add_right (volume : Measure ℝ) μ).setIntegral_preimage_emb
      (MeasurableEquiv.addRight μ).measurableEmbedding (nigPDFBessel α β μ δ) (Ioi x)).symm
  rw [hshift, nigComplementaryElem_def]
  have hcongr : (∫ u in Ioi (nigXi x μ), nigPDFBessel α β μ δ (u + μ)) =
      ∫ u in Ioi (nigXi x μ), Real.exp (δ * nigGamma α β) / Real.pi *
        ∫ r in Ioi (0 : ℝ),
          r * Real.exp (-u * (Real.sqrt (r ^ 2 + α ^ 2) - β)) /
            Real.sqrt (r ^ 2 + α ^ 2) * Real.sin (δ * r) :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
      nigPDFBessel_add_eq_integral h (lt_trans hξ hu)
  rw [hcongr, integral_const_mul,
    MeasureTheory.integral_integral_swap (nigKernel_prod_integrable hα hβ2 hξ)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  have hrt_sub_pos : 0 < Real.sqrt (r ^ 2 + α ^ 2) - β := by
    have hrt_a : α ≤ Real.sqrt (r ^ 2 + α ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg r])
    linarith
  have hu_int : (∫ u in Ioi (nigXi x μ),
      r * Real.exp (-u * (Real.sqrt (r ^ 2 + α ^ 2) - β)) /
        Real.sqrt (r ^ 2 + α ^ 2) * Real.sin (δ * r)) =
      r / Real.sqrt (r ^ 2 + α ^ 2) * Real.sin (δ * r) *
        ∫ u in Ioi (nigXi x μ), Real.exp (-(Real.sqrt (r ^ 2 + α ^ 2) - β) * u) := by
    rw [← integral_const_mul]
    congr 1; ext u
    rw [show -(Real.sqrt (r ^ 2 + α ^ 2) - β) * u = -u * (Real.sqrt (r ^ 2 + α ^ 2) - β) by ring]
    ring
  rw [hu_int, integral_exp_mul_Ioi (neg_lt_zero.mpr hrt_sub_pos) (nigXi x μ)]
  rw [show -(Real.sqrt (r ^ 2 + α ^ 2) - β) * nigXi x μ =
    -nigXi x μ * (Real.sqrt (r ^ 2 + α ^ 2) - β) by ring]
  have hrt_ne : Real.sqrt (r ^ 2 + α ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp [hrt_ne, ne_of_gt hrt_sub_pos]

/-- Equivalence of the Bessel-$K_1$ cumulative distribution function and the elementary-function
representation for $\xi = x - \mu < 0$ (Eq. (1.6)). -/
theorem nigCDFBessel_eq_nigCDFElemNeg {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hξ : nigXi x μ < 0) :
    nigCDFBessel x α β μ δ = nigCDFElemNeg x α β μ δ := by
  have hneg : ValidNIGParams α (-β) (-μ) δ := by
    rcases (validNIGParams_iff ..).mp h with ⟨hα, hβ1, hβ2, hδ⟩
    exact (validNIGParams_iff ..).mpr ⟨hα, by linarith, by linarith, hδ⟩
  have hξneg : 0 < nigXi (-x) (-μ) := by
    rw [nigXi_def] at hξ ⊢; linarith
  have hpdf_neg : ∀ t : ℝ, nigPDFBessel α β μ δ (-t) = nigPDFBessel α (-β) (-μ) δ t := fun t ↦ by
    rw [nigPDFBessel_def, nigPDFBessel_def]
    have hγ : nigGamma α (-β) = nigGamma α β := by simp
    rw [hγ, show -t - μ = -(t - -μ) by ring, neg_sq,
      show β * -(t - -μ) = -β * (t - -μ) by ring]
  rw [nigCDFBessel_def, ← nigComplementaryElem_neg_eq_nigCDFElemNeg,
    ← integral_Ioi_nigPDFBessel_eq_nigComplementaryElem hneg hξneg]
  have h1 := integral_comp_neg_Ioi (-x) (nigPDFBessel α β μ δ)
  simp only [neg_neg, hpdf_neg] at h1
  exact h1.symm

/-- Global $L^1$ integrability of the Bessel-$K_1$ NIG probability density function on $\mathbb{R}$
under `ValidNIGParams` (Eq. (1.1)). -/
theorem integrable_nigPDFBessel {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    Integrable (nigPDFBessel α β μ δ) volume := by
  rcases (validNIGParams_iff ..).mp h with ⟨hα, hβ1, hβ2, hδ⟩
  have hright : IntegrableOn (nigPDFBessel α β μ δ) (Ioi (μ + 1)) :=
    integrableOn_nigPDFBessel_Ioi h (by rw [nigXi_def]; linarith)
  have hneg_params : ValidNIGParams α (-β) (-μ) δ :=
    (validNIGParams_iff ..).mpr ⟨hα, by linarith, by linarith, hδ⟩
  have hleft_neg : IntegrableOn (nigPDFBessel α (-β) (-μ) δ) (Ioi (-μ + 1)) :=
    integrableOn_nigPDFBessel_Ioi hneg_params (by rw [nigXi_def]; linarith)
  have hleft : IntegrableOn (nigPDFBessel α β μ δ) (Iio (μ - 1)) := by
    have hcomp : IntegrableOn (nigPDFBessel α β μ δ ∘ Neg.neg) (Neg.neg ⁻¹' Iio (μ - 1)) := by
      have hpre : Neg.neg ⁻¹' Iio (μ - 1) = Ioi (-μ + 1) := by
        ext t; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro ht <;> linarith
      rw [hpre]
      refine hleft_neg.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      simp only [Function.comp_apply, nigPDFBessel_def]
      have hγ : nigGamma α (-β) = nigGamma α β := by simp
      rw [hγ, show -t - μ = -(t - -μ) by ring, neg_sq,
        show β * -(t - -μ) = -β * (t - -μ) by ring]
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mp hcomp
  have hcont : Continuous (nigPDFBessel α β μ δ) := by
    have hrt : Continuous (fun t : ℝ ↦ Real.sqrt (δ ^ 2 + (t - μ) ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
    have hK_cont : Continuous (fun t : ℝ ↦ Real.besselK 1 (α * Real.sqrt (δ ^ 2 + (t - μ) ^ 2))) :=
      (Real.contDiffOn_besselK_Ioi 1).continuousOn.comp_continuous (continuous_const.mul hrt)
        (fun t ↦ mul_pos hα (Real.sqrt_pos.mpr (by positivity)))
    have heq : nigPDFBessel α β μ δ = fun t : ℝ ↦
        α * δ * Real.exp (δ * nigGamma α β) / Real.pi *
          (Real.besselK 1 (α * Real.sqrt (δ ^ 2 + (t - μ) ^ 2)) /
            Real.sqrt (δ ^ 2 + (t - μ) ^ 2)) *
          Real.exp (β * (t - μ)) := funext (nigPDFBessel_def α β μ δ)
    rw [heq]
    exact ((continuous_const.mul (hK_cont.div hrt
      (fun t ↦ ne_of_gt (Real.sqrt_pos.mpr (by positivity))))).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))
  have hmid : IntegrableOn (nigPDFBessel α β μ δ) (Icc (μ - 1) (μ + 1)) :=
    hcont.continuousOn.integrableOn_Icc
  rw [← integrableOn_univ]
  refine ((hleft.union hmid).union hright).mono_set fun t _ ↦ ?_
  by_cases h1 : t < μ - 1
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : t ≤ μ + 1
    · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
    · exact Or.inr (not_le.mp h2)

end Papers.arxiv_2509_05664
