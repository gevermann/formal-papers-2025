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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Integral Transformations and Theorem 3.1 for the NIG Distribution

Parameter and trigonometric identities, integral transformations, and pole-splitting decomposition
from Sections 1–3 of Nico M. Temme, *Asymptotic analysis of the normal inverse Gaussian cumulative
distribution* (`arXiv:2509.05664v2`), culminating in Theorem 3.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_05664

open Complex Filter MeasureTheory Set
open scoped Topology

/-! ### Private integration, hyperbolic, and trigonometric helpers -/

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

private lemma integral_eq_zero_of_odd {f : ℝ → ℝ} (hodd : ∀ t, f (-t) = -f t) :
    ∫ t : ℝ, f t = 0 := by
  have himg : (-id : ℝ → ℝ) '' (univ : Set ℝ) = univ := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨-x, trivial, neg_neg x⟩⟩
  have h1 : ∫ x : ℝ, f x = ∫ x : ℝ, |(-1 : ℝ)| • f (-x) := by
    rw [← setIntegral_univ, ← himg,
      integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun x _ ↦ (hasDerivAt_id x).neg.hasDerivWithinAt)
        (fun _ _ _ _ h ↦ neg_injective h) f,
      setIntegral_univ]
    rfl
  simp only [abs_neg, abs_one, one_smul, hodd, integral_neg] at h1; linarith

private lemma integral_ofReal_add_I_mul_of_odd {fre fim : ℝ → ℝ}
    (hfre : Integrable fre volume) (hfim : Integrable fim volume)
    (hodd : ∀ t, fre (-t) = -fre t) :
    (∫ t : ℝ, (fre t : ℂ) + Complex.I * (fim t : ℂ)) =
      Complex.I * ((∫ t : ℝ, fim t : ℝ) : ℂ) := by
  have h1 : Integrable (fun t : ℝ ↦ (fre t : ℂ)) volume := hfre.ofReal
  have h2 : Integrable (fun t : ℝ ↦ Complex.I * (fim t : ℂ)) volume :=
    hfim.ofReal.const_mul Complex.I
  have hre := Complex.ofRealCLM.integral_comp_comm hfre
  have him := Complex.ofRealCLM.integral_comp_comm hfim
  simp only [Complex.ofRealCLM_apply] at hre him
  rw [integral_add h1 h2, integral_const_mul, hre, him, integral_eq_zero_of_odd hodd]
  simp

private lemma integrable_exp_neg_mul_cosh_mul_cosh (ν : ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ Real.exp (-a * Real.cosh t) * Real.cosh (ν * t)) volume :=
  integrable_of_integrableOn_Ioi_of_even
    (fun t ↦ by rw [Real.cosh_neg, mul_neg, Real.cosh_neg])
    (Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν ha)

private lemma sinh_log_add_sqrt (y : ℝ) :
    Real.sinh (Real.log (y + Real.sqrt (y ^ 2 + 1))) = y := by
  have hsq : Real.sqrt (y ^ 2 + 1) ^ 2 = y ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hpos : 0 < y + Real.sqrt (y ^ 2 + 1) := by nlinarith [Real.sqrt_nonneg (y ^ 2 + 1)]
  rw [Real.sinh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos,
    show (y + Real.sqrt (y ^ 2 + 1))⁻¹ = Real.sqrt (y ^ 2 + 1) - y by
      field_simp [ne_of_gt hpos]; linarith]
  ring

private lemma sq_sin_half (θ : ℝ) : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
  have h1 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h1
  linarith [Real.sin_sq_add_cos_sq (θ / 2)]

private lemma sin_pos_iff_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    0 < Real.sin θ ↔ 0 < θ := by
  refine ⟨fun hpos ↦ ?_, fun hpos ↦ Real.sin_pos_of_pos_of_lt_pi hpos hθ.2⟩
  by_contra hle; push Not at hle
  rcases lt_or_eq_of_le hle with hlt | rfl
  · have h1 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -θ) (by linarith [hθ.1])
    rw [Real.sin_neg] at h1; linarith
  · simp at hpos

private lemma sin_eq_zero_iff_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Real.sin θ = 0 ↔ θ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, Real.sin_zero]⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -θ) (by linarith [hθ.1])
    rw [Real.sin_neg] at h1; linarith
  · linarith [Real.sin_pos_of_pos_of_lt_pi hgt hθ.2]

/-! ### Section 1 & 2: Parameter, angle, phase, pole, and transition-point identities -/

/-- $\gamma^2 = \alpha^2 - \beta^2$ under `ValidNIGParams` (Eq. (1.5)). -/
theorem nigGamma_sq {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    (nigGamma α β) ^ 2 = α ^ 2 - β ^ 2 := by
  rcases (validNIGParams_iff ..).mp h with ⟨hα, hβ1, hβ2, _⟩
  rw [nigGamma_def, Real.sq_sqrt (by nlinarith)]

/-- $\gamma = \sqrt{\alpha^2 - \beta^2} > 0$ under `ValidNIGParams` (Eq. (1.5)). -/
theorem nigGamma_pos {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) : 0 < nigGamma α β := by
  rcases (validNIGParams_iff ..).mp h with ⟨hα, hβ1, hβ2, _⟩
  rw [nigGamma_def]; exact Real.sqrt_pos.mpr (by nlinarith)

/-- $\omega^2 = \xi^2 + \delta^2$ (Eq. (2.4)). -/
theorem nigOmega_sq (x μ δ : ℝ) : (nigOmega x μ δ) ^ 2 = (nigXi x μ) ^ 2 + δ ^ 2 := by
  rw [nigOmega_def, Real.sq_sqrt (by positivity)]

/-- $\omega = \sqrt{\xi^2 + \delta^2} > 0$ under `ValidNIGParams` (Eq. (2.4)). -/
theorem nigOmega_pos {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) : 0 < nigOmega x μ δ := by
  rcases (validNIGParams_iff ..).mp h with ⟨_, _, _, hδ⟩
  rw [nigOmega_def]; exact Real.sqrt_pos.mpr (by positivity)

/-- $z = 2\alpha\omega > 0$ under `ValidNIGParams` (Eq. (3.11)). -/
theorem nigLargeParam_pos {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    0 < nigLargeParam x α μ δ := by
  have hα := ((validNIGParams_iff ..).mp h).1; have hω := nigOmega_pos (x := x) h
  rw [nigLargeParam_def]; positivity

/-- $\tau = \arccos(\beta / \alpha) \in (0, \pi)$ (Eqs. (2.2), (3.11)). -/
theorem nigTau_mem_Ioo {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigTau α β ∈ Set.Ioo 0 Real.pi := by
  rcases (validNIGParams_iff ..).mp h with ⟨hα, hβ1, hβ2, _⟩
  rw [nigTau_def]
  exact ⟨Real.arccos_pos.mpr ((div_lt_one hα).mpr hβ2),
    Real.arccos_lt_pi.mpr ((lt_div_iff₀ hα).mpr (by linarith))⟩

/-- $\cos(\tau) = \beta / \alpha$ (Eqs. (2.2), (3.11)). -/
theorem cos_nigTau {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    Real.cos (nigTau α β) = β / α := by
  rcases (validNIGParams_iff ..).mp h with ⟨hα, hβ1, hβ2, _⟩
  rw [nigTau_def, Real.cos_arccos ((le_div_iff₀ hα).mpr (by linarith))
    ((div_le_one hα).mpr (le_of_lt hβ2))]

/-- $\sin(\tau) = \gamma / \alpha$ (Eqs. (2.2), (3.11)). -/
theorem sin_nigTau {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    Real.sin (nigTau α β) = nigGamma α β / α := by
  rcases (validNIGParams_iff ..).mp h with ⟨hα, hβ1, hβ2, _⟩
  rw [nigTau_def, Real.sin_arccos, nigGamma_def,
    show 1 - (β / α) ^ 2 = (α ^ 2 - β ^ 2) / α ^ 2 by field_simp,
    Real.sqrt_div (by nlinarith), Real.sqrt_sq (le_of_lt hα)]

/-- $\gamma = \alpha \sin(\tau)$ (Eq. (3.11)). -/
theorem nigGamma_eq_mul_sin_nigTau {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigGamma α β = α * Real.sin (nigTau α β) := by
  rw [sin_nigTau h, mul_div_cancel₀ _ (ne_of_gt ((validNIGParams_iff ..).mp h).1)]

/-- $\nu = \arccos(\xi / \omega) \in (0, \pi)$ (Eqs. (2.5), (2.11), (3.11)). -/
theorem nigNu_mem_Ioo {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigNu x μ δ ∈ Set.Ioo 0 Real.pi := by
  have hω := nigOmega_pos (x := x) h; have hωsq := nigOmega_sq x μ δ
  have hδ := ((validNIGParams_iff ..).mp h).2.2.2; rw [nigNu_def]
  exact ⟨Real.arccos_pos.mpr ((div_lt_one hω).mpr (by nlinarith [sq_nonneg (nigXi x μ)])),
    Real.arccos_lt_pi.mpr ((lt_div_iff₀ hω).mpr (by nlinarith [sq_nonneg (nigXi x μ)]))⟩

/-- $\cos(\nu) = \xi / \omega$ (Eqs. (2.5), (3.11)). -/
theorem cos_nigNu {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    Real.cos (nigNu x μ δ) = nigXi x μ / nigOmega x μ δ := by
  have hω := nigOmega_pos (x := x) h; have hωsq := nigOmega_sq x μ δ
  have hδ := ((validNIGParams_iff ..).mp h).2.2.2
  rw [nigNu_def, Real.cos_arccos
    ((le_div_iff₀ hω).mpr (by nlinarith [sq_nonneg (nigXi x μ)]))
    ((div_le_one hω).mpr (by nlinarith [sq_nonneg (nigXi x μ)]))]

/-- $\sin(\nu) = \delta / \omega$ (Eqs. (2.5), (3.11)). -/
theorem sin_nigNu {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    Real.sin (nigNu x μ δ) = δ / nigOmega x μ δ := by
  have hω := nigOmega_pos (x := x) h; have hωsq := nigOmega_sq x μ δ
  have hδ := ((validNIGParams_iff ..).mp h).2.2.2
  rw [nigNu_def, Real.sin_arccos,
    show 1 - (nigXi x μ / nigOmega x μ δ) ^ 2 = δ ^ 2 / (nigOmega x μ δ) ^ 2 by
      field_simp [ne_of_gt hω]; linarith,
    Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq (le_of_lt hδ), Real.sqrt_sq (le_of_lt hω)]

/-- $\xi = \omega \cos(\nu)$ (Eqs. (2.5), (3.11)). -/
theorem nigXi_eq_nigOmega_mul_cos_nigNu {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigXi x μ = nigOmega x μ δ * Real.cos (nigNu x μ δ) := by
  rw [cos_nigNu h, mul_div_cancel₀ _ (ne_of_gt (nigOmega_pos (x := x) h))]

/-- $\delta = \omega \sin(\nu)$ (Eqs. (2.5), (3.11)). -/
theorem delta_eq_nigOmega_mul_sin_nigNu {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    δ = nigOmega x μ δ * Real.sin (nigNu x μ δ) := by
  rw [sin_nigNu h, mul_div_cancel₀ _ (ne_of_gt (nigOmega_pos (x := x) h))]

/-- For $\xi > 0$, $\nu \in (0, \pi / 2)$ (Eqs. (2.5), (3.11)). -/
theorem nigNu_mem_Ioo_pi_div_two {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hξ : 0 < nigXi x μ) : nigNu x μ δ ∈ Set.Ioo 0 (Real.pi / 2) :=
  ⟨(nigNu_mem_Ioo (x := x) h).1, by
    rw [nigNu_def, Real.arccos_lt_pi_div_two]; exact div_pos hξ (nigOmega_pos (x := x) h)⟩

/-- For $\xi > 0$, $\nu = \arctan(\delta / \xi)$ (Eqs. (2.5), (3.11)). -/
theorem nigNu_eq_arctan {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) (hξ : 0 < nigXi x μ) :
    nigNu x μ δ = Real.arctan (δ / nigXi x μ) := by
  have hmem := nigNu_mem_Ioo_pi_div_two h hξ
  have htan : Real.tan (nigNu x μ δ) = δ / nigXi x μ := by
    rw [Real.tan_eq_sin_div_cos, sin_nigNu h, cos_nigNu h,
      div_div_div_cancel_right₀ (ne_of_gt (nigOmega_pos (x := x) h))]
  rw [← htan, Real.arctan_tan (by linarith [hmem.1, Real.pi_pos]) hmem.2]

/-- Trigonometric form $\phi(t) = \cosh(t)\cos(\nu) - i\sinh(t)\sin(\nu)$ (Eq. (2.6)). -/
theorem nigPhase_eq_cos_sub_I_mul_sin {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) (t : ℝ) :
    nigPhase x μ δ t = (Real.cosh t * Real.cos (nigNu x μ δ) : ℂ) -
      Complex.I * (Real.sinh t * Real.sin (nigNu x μ δ) : ℂ) := by
  rw [nigPhase_def, cos_nigNu h, sin_nigNu h]; push_cast; ring

/-- Hyperbolic form $\phi(t) = \cosh(t - i\nu)$ (Eq. (2.6)). -/
theorem nigPhase_eq_cosh_sub_I_mul_nigNu {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) (t : ℝ) :
    nigPhase x μ δ t = Complex.cosh ((t : ℂ) - Complex.I * (nigNu x μ δ : ℂ)) := by
  rw [nigPhase_eq_cos_sub_I_mul_sin h, Complex.cosh_sub,
    mul_comm Complex.I (nigNu x μ δ : ℂ), Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast; ring

/-- Complex residue exponent $-\alpha\omega\cosh(i\tau - i\nu) = -\alpha\omega\cos(\tau - \nu)$
(first equality of Eq. (2.8)). -/
theorem neg_mul_cosh_I_mul_sub_eq (x α β μ δ : ℝ) :
    -((α * nigOmega x μ δ : ℝ) : ℂ) *
        Complex.cosh (Complex.I * (nigTau α β : ℂ) - Complex.I * (nigNu x μ δ : ℂ)) =
      -((α * nigOmega x μ δ * Real.cos (nigTau α β - nigNu x μ δ) : ℝ) : ℂ) := by
  rw [show Complex.I * (nigTau α β : ℂ) - Complex.I * (nigNu x μ δ : ℂ) =
      ((nigTau α β - nigNu x μ δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.cosh_mul_I]
  push_cast; ring

/-- Real residue exponent $-\alpha\omega\cos(\tau - \nu) = -\beta\xi - \delta\gamma$
(second equality of Eq. (2.8)). -/
theorem neg_mul_cos_nigTau_sub_nigNu {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    -α * nigOmega x μ δ * Real.cos (nigTau α β - nigNu x μ δ) =
      -β * nigXi x μ - δ * nigGamma α β := by
  have hα := ne_of_gt ((validNIGParams_iff ..).mp h).1
  have hω := ne_of_gt (nigOmega_pos (x := x) h)
  rw [Real.cos_sub, cos_nigTau h, cos_nigNu h, sin_nigTau h, sin_nigNu h]
  field_simp [hα, hω]; ring

/-- Imaginary part of $s_+ = -i(\nu - \tau)$ is $\tau - \nu$ (Eq. (2.11)). -/
theorem nigPoleSPlus_im (x α β μ δ : ℝ) :
    (nigPoleSPlus x α β μ δ).im = nigTau α β - nigNu x μ δ := by
  rw [nigPoleSPlus_def]; simp [sub_eq_add_neg]

/-- Imaginary part of $s_- = -i(\nu + \tau)$ is $-(\nu + \tau)$ (Eq. (2.11)). -/
theorem nigPoleSMinus_im (x α β μ δ : ℝ) :
    (nigPoleSMinus x α β μ δ).im = -(nigNu x μ δ + nigTau α β) := by
  rw [nigPoleSMinus_def]; simp

/-- $\mathrm{Im}\, s_- < 0$ for all valid parameters and all $x \in \mathbb{R}$ (Eq. (2.13)). -/
theorem nigPoleSMinus_im_lt_zero {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    (nigPoleSMinus x α β μ δ).im < 0 := by
  rw [nigPoleSMinus_im]; linarith [(nigNu_mem_Ioo (x := x) h).1, (nigTau_mem_Ioo h).1]

private lemma sin_nigTau_sub_nigNu {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    Real.sin (nigTau α β - nigNu x μ δ) =
      nigGamma α β / (α * nigOmega x μ δ) * (x - nigTransitionPoint α β μ δ) := by
  have hα := ne_of_gt ((validNIGParams_iff ..).mp h).1
  have hω := ne_of_gt (nigOmega_pos (x := x) h); have hγ := ne_of_gt (nigGamma_pos h)
  rw [Real.sin_sub, sin_nigTau h, cos_nigNu h, cos_nigTau h, sin_nigNu h,
    nigTransitionPoint_def, nigXiZero_def, nigXi_def]
  field_simp [hα, hω, hγ]; ring

/-- $\nu < \tau \iff x_0 < x$ (Eqs. (2.12)–(2.13)). -/
theorem nigTau_gt_nigNu_iff {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigNu x μ δ < nigTau α β ↔ nigTransitionPoint α β μ δ < x := by
  have hτ := nigTau_mem_Ioo h; have hν := nigNu_mem_Ioo (x := x) h
  have hc : 0 < nigGamma α β / (α * nigOmega x μ δ) :=
    div_pos (nigGamma_pos h) (mul_pos ((validNIGParams_iff ..).mp h).1 (nigOmega_pos (x := x) h))
  rw [← sub_pos, ← sin_pos_iff_of_mem_Ioo ⟨by linarith [hτ.1, hν.2], by linarith [hτ.2, hν.1]⟩,
    sin_nigTau_sub_nigNu (x := x) h, mul_pos_iff_of_pos_left hc, sub_pos]

/-- $\tau = \nu \iff x = x_0$ (Eqs. (2.12)–(2.13)). -/
theorem nigTau_eq_nigNu_iff {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigTau α β = nigNu x μ δ ↔ x = nigTransitionPoint α β μ δ := by
  have hτ := nigTau_mem_Ioo h; have hν := nigNu_mem_Ioo (x := x) h
  have hc : nigGamma α β / (α * nigOmega x μ δ) ≠ 0 := ne_of_gt <|
    div_pos (nigGamma_pos h) (mul_pos ((validNIGParams_iff ..).mp h).1 (nigOmega_pos (x := x) h))
  rw [← sub_eq_zero,
    ← sin_eq_zero_iff_of_mem_Ioo ⟨by linarith [hτ.1, hν.2], by linarith [hτ.2, hν.1]⟩,
    sin_nigTau_sub_nigNu (x := x) h, mul_eq_zero, or_iff_right hc, sub_eq_zero]

/-- $\tau < \nu \iff x < x_0$ (Eqs. (2.12)–(2.13)). -/
theorem nigTau_lt_nigNu_iff {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigTau α β < nigNu x μ δ ↔ x < nigTransitionPoint α β μ δ := by
  have hτ := nigTau_mem_Ioo h; have hν := nigNu_mem_Ioo (x := x) h
  have hc : 0 < nigGamma α β / (α * nigOmega x μ δ) :=
    div_pos (nigGamma_pos h) (mul_pos ((validNIGParams_iff ..).mp h).1 (nigOmega_pos (x := x) h))
  have hnot : ¬ nigGamma α β / (α * nigOmega x μ δ) < 0 := not_lt.mpr (le_of_lt hc)
  rw [← sub_pos, ← sin_pos_iff_of_mem_Ioo ⟨by linarith [hν.1, hτ.2], by linarith [hν.2, hτ.1]⟩,
    show nigNu x μ δ - nigTau α β = -(nigTau α β - nigNu x μ δ) by ring, Real.sin_neg,
    sin_nigTau_sub_nigNu (x := x) h, neg_pos, mul_neg_iff]
  simp only [hc, hnot, sub_neg, true_and, false_and, or_false]

/-- $\mathrm{Im}\, s_+ > 0 \iff x_0 < x$ (Eq. (2.13)). -/
theorem nigPoleSPlus_im_pos_iff {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    0 < (nigPoleSPlus x α β μ δ).im ↔ nigTransitionPoint α β μ δ < x := by
  rw [nigPoleSPlus_im, sub_pos, nigTau_gt_nigNu_iff h]

/-- $s_+ = 0 \iff x = x_0$ (Eq. (2.13)). -/
theorem nigPoleSPlus_eq_zero_iff {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigPoleSPlus x α β μ δ = 0 ↔ x = nigTransitionPoint α β μ δ := by
  rw [nigPoleSPlus_def, mul_eq_zero]
  simp only [neg_eq_zero, Complex.I_ne_zero, false_or, Complex.ofReal_eq_zero, sub_eq_zero]
  rw [eq_comm, nigTau_eq_nigNu_iff h]

/-- $\mathrm{Im}\, s_+ < 0 \iff x < x_0$ (Eq. (2.13)). -/
theorem nigPoleSPlus_im_neg_iff {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    (nigPoleSPlus x α β μ δ).im < 0 ↔ x < nigTransitionPoint α β μ δ := by
  rw [nigPoleSPlus_im, sub_neg, nigTau_lt_nigNu_iff h]

/-- $\sigma_+ = \sinh(s_+ / 2)$ (Eq. (3.7)). -/
theorem nigSigmaPlus_eq_sinh_half_nigPoleSPlus (x α β μ δ : ℝ) :
    nigSigmaPlus x α β μ δ = Complex.sinh (nigPoleSPlus x α β μ δ / 2) := by
  rw [nigSigmaPlus_def, nigPoleSPlus_def,
    show -Complex.I * ((nigNu x μ δ - nigTau α β : ℝ) : ℂ) / 2 =
      -((((nigNu x μ δ - nigTau α β) / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.sinh_neg, Complex.sinh_mul_I]
  push_cast; ring

/-- $\sigma_- = \sinh(s_- / 2)$ (Eq. (3.7)). -/
theorem nigSigmaMinus_eq_sinh_half_nigPoleSMinus (x α β μ δ : ℝ) :
    nigSigmaMinus x α β μ δ = Complex.sinh (nigPoleSMinus x α β μ δ / 2) := by
  rw [nigSigmaMinus_def, nigPoleSMinus_def,
    show -Complex.I * ((nigNu x μ δ + nigTau α β : ℝ) : ℂ) / 2 =
      -((((nigNu x μ δ + nigTau α β) / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.sinh_neg, Complex.sinh_mul_I]
  push_cast; ring

/-- $\mathrm{Re}(\sigma_+^2) = -\sin^2((\nu - \tau) / 2)$ (Eqs. (3.7), (3.9)). -/
theorem nigSigmaPlus_sq_re (x α β μ δ : ℝ) :
    ((nigSigmaPlus x α β μ δ) ^ 2).re = -Real.sin ((nigNu x μ δ - nigTau α β) / 2) ^ 2 := by
  rw [nigSigmaPlus_def, mul_pow, neg_sq, Complex.I_sq]
  simp only [neg_mul, one_mul, Complex.neg_re, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- $\mathrm{Re}(\sigma_-^2) = -\sin^2((\nu + \tau) / 2)$ (Eq. (3.7)). -/
theorem nigSigmaMinus_sq_re (x α β μ δ : ℝ) :
    ((nigSigmaMinus x α β μ δ) ^ 2).re = -Real.sin ((nigNu x μ δ + nigTau α β) / 2) ^ 2 := by
  rw [nigSigmaMinus_def, mul_pow, neg_sq, Complex.I_sq]
  simp only [neg_mul, one_mul, Complex.neg_re, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- $w(\sigma_+) = \cos((\nu - \tau) / 2)$ (Eq. (4.19)). -/
theorem nigW_nigSigmaPlus {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigW (nigSigmaPlus x α β μ δ) = Real.cos ((nigNu x μ δ - nigTau α β) / 2) := by
  have hν := nigNu_mem_Ioo (x := x) h; have hτ := nigTau_mem_Ioo h
  rw [nigW_def, nigSigmaPlus_sq_re,
    show 1 + -Real.sin ((nigNu x μ δ - nigTau α β) / 2) ^ 2 =
      Real.cos ((nigNu x μ δ - nigTau α β) / 2) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq ((nigNu x μ δ - nigTau α β) / 2)],
    Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hν.1, hτ.2], by linarith [hν.2, hτ.1]⟩)]

/-- $w(\sigma_-) = |\cos((\nu + \tau) / 2)|$ for all parameters. -/
theorem nigW_nigSigmaMinus_eq_abs (x α β μ δ : ℝ) :
    nigW (nigSigmaMinus x α β μ δ) = |Real.cos ((nigNu x μ δ + nigTau α β) / 2)| := by
  rw [nigW_def, nigSigmaMinus_sq_re,
    show 1 + -Real.sin ((nigNu x μ δ + nigTau α β) / 2) ^ 2 =
      Real.cos ((nigNu x μ δ + nigTau α β) / 2) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq ((nigNu x μ δ + nigTau α β) / 2)],
    Real.sqrt_sq_eq_abs]

/-- $w(\sigma_-) = \cos((\nu + \tau) / 2)$ whenever $\nu + \tau \le \pi$ (Eq. (4.19)). -/
theorem nigW_nigSigmaMinus {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hsum : nigNu x μ δ + nigTau α β ≤ Real.pi) :
    nigW (nigSigmaMinus x α β μ δ) = Real.cos ((nigNu x μ δ + nigTau α β) / 2) := by
  have hν := nigNu_mem_Ioo (x := x) h; have hτ := nigTau_mem_Ioo h
  rw [nigW_nigSigmaMinus_eq_abs, abs_of_nonneg
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hν.1, hτ.1, Real.pi_pos], by linarith⟩)]

/-- Exponent identity $\delta\gamma + \beta\xi - \alpha\omega =
-2\alpha\omega\sin^2((\nu - \tau)/2)$ (first equality of Eq. (3.9)). -/
theorem exponent_identity_prep09 {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    δ * nigGamma α β + β * nigXi x μ - α * nigOmega x μ δ =
      -2 * α * nigOmega x μ δ * Real.sin ((nigNu x μ δ - nigTau α β) / 2) ^ 2 := by
  have h1 := neg_mul_cos_nigTau_sub_nigNu (x := x) h
  rw [show nigTau α β - nigNu x μ δ = -(nigNu x μ δ - nigTau α β) by ring, Real.cos_neg] at h1
  linear_combination h1 + 2 * α * nigOmega x μ δ * sq_sin_half (nigNu x μ δ - nigTau α β)

/-- Exponent identity $\delta\gamma + \beta\xi - \alpha\omega = z\,\mathrm{Re}(\sigma_+^2)$
(second equality of Eq. (3.9)). -/
theorem exponent_identity_prep09_sigmaPlus {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    δ * nigGamma α β + β * nigXi x μ - α * nigOmega x μ δ =
      nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re := by
  rw [exponent_identity_prep09 h, nigLargeParam_def, nigSigmaPlus_sq_re]; ring

/-- Strict positivity of the Bessel-$K_1$ NIG probability density function (Eq. (1.1)). -/
theorem nigPDFBessel_pos {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) (t : ℝ) :
    0 < nigPDFBessel α β μ δ t := by
  rcases (validNIGParams_iff ..).mp h with ⟨hα, _, _, hδ⟩
  have hsq : 0 < Real.sqrt (δ ^ 2 + (t - μ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hK := Real.besselK_pos 1 (mul_pos hα hsq)
  rw [nigPDFBessel_def]; positivity

/-- Reflection identity $G(-x; \alpha, -\beta, -\mu, \delta) = F_{\mathrm{elem}}(x; \alpha, \beta,
\mu, \delta)$ (Eq. (1.6)). -/
theorem nigComplementaryElem_neg_eq_nigCDFElemNeg (x α β μ δ : ℝ) :
    nigComplementaryElem (-x) α (-β) (-μ) δ = nigCDFElemNeg x α β μ δ := by
  rw [nigComplementaryElem_def, nigCDFElemNeg_def]
  have hγ : nigGamma α (-β) = nigGamma α β := by simp
  have hξ : -nigXi (-x) (-μ) = nigXi x μ := by simp; ring
  simp only [hγ, hξ, sub_neg_eq_add]

/-! ### Section 2: Integral transformations (Eqs. (1.4) -> (2.1) -> (2.3) -> (2.7)) -/

/-- Substitution $r = \alpha \sinh(t)$ and evenness transform Eq. (1.4) into Eq. (2.1). -/
theorem nigComplementaryElem_eq_nigIntegralTrans01 {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigComplementaryElem x α β μ δ = nigIntegralTrans01 x α β μ δ := by
  rcases (validNIGParams_iff ..).mp h with ⟨hα, _, hβ2, _⟩
  rw [nigComplementaryElem_def, nigIntegralTrans01_def]
  let g : ℝ → ℝ := fun r ↦
    r * Real.exp (-nigXi x μ * (Real.sqrt (r ^ 2 + α ^ 2) - β)) /
      (Real.sqrt (r ^ 2 + α ^ 2) * (Real.sqrt (r ^ 2 + α ^ 2) - β)) * Real.sin (δ * r)
  let φ : ℝ → ℝ := fun t ↦ α * Real.sinh t
  have himg : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext r; simp only [mem_image, mem_Ioi, φ]
    refine ⟨fun ⟨t, ht, hEq⟩ ↦ hEq ▸ mul_pos hα (Real.sinh_pos_iff.mpr ht), fun hr ↦ ?_⟩
    refine ⟨Real.log (r / α + Real.sqrt ((r / α) ^ 2 + 1)), Real.log_pos ?_,
      by rw [sinh_log_add_sqrt, mul_div_cancel₀ _ (ne_of_gt hα)]⟩
    have h1 : 1 ≤ Real.sqrt ((r / α) ^ 2 + 1) :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg (r / α)]))
    linarith [div_pos hr hα]
  have hsub : ∫ r in Ioi (0 : ℝ), g r = ∫ t in Ioi (0 : ℝ), |α * Real.cosh t| • g (φ t) := by
    conv_lhs => rw [← himg]
    exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ ((Real.hasDerivAt_sinh t).const_mul α).hasDerivWithinAt)
      (fun _ _ _ _ heq ↦ Real.sinh_injective (mul_left_cancel₀ (ne_of_gt hα) heq)) g
  have hsimp : ∀ t : ℝ, |α * Real.cosh t| • g (φ t) = Real.exp (β * nigXi x μ) *
      (Real.exp (-nigXi x μ * α * Real.cosh t) *
        (Real.sinh t * Real.sin (α * δ * Real.sinh t) /
          (Real.cosh t - Real.cos (nigTau α β)))) := fun t ↦ by
    have hch := Real.cosh_pos t
    have hsq : Real.sqrt ((α * Real.sinh t) ^ 2 + α ^ 2) = α * Real.cosh t := by
      rw [show (α * Real.sinh t) ^ 2 + α ^ 2 = (α * Real.cosh t) ^ 2 by
        nlinarith [Real.cosh_sq_sub_sinh_sq t], Real.sqrt_sq (by positivity)]
    simp only [smul_eq_mul, g, φ, abs_of_pos (mul_pos hα hch), hsq, cos_nigTau h]
    rw [show Real.exp (-nigXi x μ * (α * Real.cosh t - β)) =
        Real.exp (β * nigXi x μ) * Real.exp (-nigXi x μ * α * Real.cosh t) by
        rw [← Real.exp_add]; congr 1; ring,
      show α * Real.cosh t - β = α * (Real.cosh t - β / α) by field_simp [ne_of_gt hα],
      show δ * (α * Real.sinh t) = α * δ * Real.sinh t by ring]
    have hden : Real.cosh t - β / α ≠ 0 := by linarith [Real.one_le_cosh t, (div_lt_one hα).mpr hβ2]
    field_simp [ne_of_gt hα, ne_of_gt hch, hden]
  change Real.exp (δ * nigGamma α β) / Real.pi * (∫ r in Ioi (0 : ℝ), g r) = _
  rw [hsub]; simp_rw [hsimp]; rw [integral_const_mul,
    integral_Ioi_zero_eq_half_integral_of_even (fun t ↦ by
      rw [Real.cosh_neg, Real.sinh_neg, mul_neg, Real.sin_neg]; ring), Real.exp_add]
  ring

/-- Complex phase representation Eq. (2.3) obtained from Eq. (2.1) by
dropping the odd cosine term for $\xi > 0$. -/
theorem nigIntegralTrans01_eq_nigIntegralTrans03 {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hξ : 0 < nigXi x μ) :
    ((nigIntegralTrans01 x α β μ δ : ℝ) : ℂ) = nigIntegralTrans03 x α β μ δ := by
  rcases (validNIGParams_iff ..).mp h with ⟨hα, _, hβ2, _⟩
  rw [nigIntegralTrans01_def, nigIntegralTrans03_def]
  let a : ℝ := nigXi x μ * α; let b : ℝ := α * δ
  let q : ℝ → ℝ := fun t ↦ Real.sinh t / (Real.cosh t - Real.cos (nigTau α β))
  let fre : ℝ → ℝ := fun t ↦ Real.exp (-a * Real.cosh t) * Real.cos (b * Real.sinh t) * q t
  let fim : ℝ → ℝ := fun t ↦ Real.exp (-a * Real.cosh t) * Real.sin (b * Real.sinh t) * q t
  have hden_lb : 0 < 1 - Real.cos (nigTau α β) := by
    rw [cos_nigTau h]; linarith [(div_lt_one hα).mpr hβ2]
  have hden_pos : ∀ t, 0 < Real.cosh t - Real.cos (nigTau α β) :=
    fun t ↦ by linarith [Real.one_le_cosh t]
  have hcont_q : Continuous q := Real.continuous_sinh.div
    (Real.continuous_cosh.sub continuous_const) (fun t ↦ ne_of_gt (hden_pos t))
  have hint_aux : ∀ {u : ℝ → ℝ}, Continuous u → (∀ t, |u t| ≤ 1) →
      Integrable (fun t ↦ Real.exp (-a * Real.cosh t) * u t * q t) volume := fun {u} hu hbd ↦
    ((integrable_exp_neg_mul_cosh_mul_cosh 1 (mul_pos hξ hα)).const_mul
      (1 - Real.cos (nigTau α β))⁻¹).mono'
      (((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).mul hu).mul hcont_q
        |>.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
        have hsinh : |Real.sinh t| ≤ Real.cosh t := abs_le.mpr
          ⟨by nlinarith [Real.cosh_sq_sub_sinh_sq t, Real.cosh_pos t],
            by nlinarith [Real.cosh_sq_sub_sinh_sq t, Real.cosh_pos t]⟩
        have hq : |q t| ≤ (1 - Real.cos (nigTau α β))⁻¹ * Real.cosh t := by
          rw [abs_div, abs_of_pos (hden_pos t), ← div_eq_inv_mul]
          exact div_le_div₀ (le_of_lt (Real.cosh_pos t)) hsinh hden_lb
            (by linarith [Real.one_le_cosh t])
        calc Real.exp (-a * Real.cosh t) * |u t| * |q t|
            ≤ Real.exp (-a * Real.cosh t) * 1 * ((1 - Real.cos (nigTau α β))⁻¹ * Real.cosh t) := by
              gcongr; exact hbd t
          _ = (1 - Real.cos (nigTau α β))⁻¹ * (Real.exp (-a * Real.cosh t) * Real.cosh t) := by
              ring)
  have hdecomp : ∀ t : ℝ,
      Complex.exp (-((α * nigOmega x μ δ : ℝ) : ℂ) * nigPhase x μ δ t) * ((q t : ℝ) : ℂ) =
        (fre t : ℂ) + Complex.I * (fim t : ℂ) := fun t ↦ by
    have hωne := ne_of_gt (nigOmega_pos (x := x) h)
    have harg : -((α * nigOmega x μ δ : ℝ) : ℂ) * nigPhase x μ δ t =
        ((-a * Real.cosh t : ℝ) : ℂ) + ((b * Real.sinh t : ℝ) : ℂ) * Complex.I := by
      rw [nigPhase_def]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.sub_re,
          Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, sub_zero, add_zero, neg_zero]
        dsimp [a]; field_simp [hωne]
      · simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.sub_im,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, add_zero, neg_zero, mul_one, one_mul, zero_sub]
        dsimp [b]; field_simp [hωne]; ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
    simp only [fre, fim, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  change _ = ((Real.exp (δ * nigGamma α β + β * nigXi x μ) : ℝ) : ℂ) /
    (2 * Real.pi * Complex.I) * ∫ t : ℝ,
      Complex.exp (-((α * nigOmega x μ δ : ℝ) : ℂ) * nigPhase x μ δ t) * ((q t : ℝ) : ℂ)
  simp_rw [hdecomp]
  have hfre_int : Integrable fre volume :=
    hint_aux (u := fun t ↦ Real.cos (b * Real.sinh t))
      (Real.continuous_cos.comp (continuous_const.mul Real.continuous_sinh))
      (fun t ↦ Real.abs_cos_le_one _)
  have hfim_int : Integrable fim volume :=
    hint_aux (u := fun t ↦ Real.sin (b * Real.sinh t))
      (Real.continuous_sin.comp (continuous_const.mul Real.continuous_sinh))
      (fun t ↦ Real.abs_sin_le_one _)
  rw [integral_ofReal_add_I_mul_of_odd hfre_int hfim_int (fun t ↦ by
      simp only [fre, q, Real.cosh_neg, Real.sinh_neg, mul_neg, Real.cos_neg]; ring),
    show (fun t ↦ Real.exp (-nigXi x μ * α * Real.cosh t) *
      (Real.sinh t * Real.sin (α * δ * Real.sinh t) /
        (Real.cosh t - Real.cos (nigTau α β)))) = fim by
      ext t; simp only [fim, a, b, q, neg_mul]; ring]
  push_cast; field_simp [Complex.I_ne_zero]

/-- Shifted-argument complex integral representation Eq. (2.7). -/
theorem nigIntegralTrans03_eq_nigIntegralTrans07 {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigIntegralTrans03 x α β μ δ = nigIntegralTrans07 x α β μ δ := by
  rw [nigIntegralTrans03_def, nigIntegralTrans07_def]
  simp_rw [nigPhase_eq_cosh_sub_I_mul_nigNu h]

/-- Full chain of Section 2 integral transformations: Eqs. (1.4) -> (2.1) -> (2.3) -> (2.7). -/
theorem nigComplementaryElem_eq_nigIntegralTrans07 {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hξ : 0 < nigXi x μ) :
    ((nigComplementaryElem x α β μ δ : ℝ) : ℂ) = nigIntegralTrans07 x α β μ δ := by
  rw [nigComplementaryElem_eq_nigIntegralTrans01 h,
    nigIntegralTrans01_eq_nigIntegralTrans03 h hξ, nigIntegralTrans03_eq_nigIntegralTrans07 h]

/-! ### Section 3: Steepest-descent real integral, substitution, and Theorem 3.1 -/

/-- $\sinh(s + i\nu) = \sinh(s)\cos(\nu) + i\cosh(s)\sin(\nu)$ (Eq. (3.1)). -/
theorem sinh_add_I_mul_eq (s ν : ℝ) :
    Complex.sinh ((s : ℂ) + Complex.I * (ν : ℂ)) =
      ((Real.sinh s * Real.cos ν : ℝ) : ℂ) + Complex.I * ((Real.cosh s * Real.sin ν : ℝ) : ℂ) := by
  rw [Complex.sinh_add, mul_comm Complex.I (ν : ℂ), Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast; ring

/-- $\cosh(s + i\nu) = \cosh(s)\cos(\nu) + i\sinh(s)\sin(\nu)$ (Eq. (3.1)). -/
theorem cosh_add_I_mul_eq (s ν : ℝ) :
    Complex.cosh ((s : ℂ) + Complex.I * (ν : ℂ)) =
      ((Real.cosh s * Real.cos ν : ℝ) : ℂ) + Complex.I * ((Real.sinh s * Real.sin ν : ℝ) : ℂ) := by
  rw [Complex.cosh_add, mul_comm Complex.I (ν : ℂ), Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast; ring

private lemma prep02_denom_eq_mul (s τ ν : ℝ) :
    (Real.cosh s - Real.cos τ * Real.cos ν) ^ 2 - Real.sin τ ^ 2 * Real.sin ν ^ 2 =
      (Real.cosh s - Real.cos (ν - τ)) * (Real.cosh s - Real.cos (ν + τ)) := by
  rw [Real.cos_sub, Real.cos_add]; ring

private lemma prep02_denom_pos {τ ν : ℝ} (hτ : τ ∈ Set.Ioo 0 Real.pi)
    (hν : ν ∈ Set.Ioo 0 Real.pi) (hne : τ ≠ ν) (s : ℝ) :
    0 < (Real.cosh s - Real.cos τ * Real.cos ν) ^ 2 - Real.sin τ ^ 2 * Real.sin ν ^ 2 := by
  rw [prep02_denom_eq_mul]
  have h0 : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_refl 0, le_of_lt Real.pi_pos⟩
  have h1 : Real.cos (ν - τ) < 1 := by
    have hc := Real.strictAntiOn_cos h0
      ⟨abs_nonneg _, le_of_lt (abs_lt.mpr ⟨by linarith [hν.1, hτ.2], by linarith [hν.2, hτ.1]⟩)⟩
      (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne)))
    rwa [Real.cos_abs, Real.cos_zero] at hc
  have h2 : Real.cos (ν + τ) < 1 := by
    rcases le_or_gt (ν + τ) Real.pi with hle | hgt
    · simpa using Real.strictAntiOn_cos h0 ⟨by linarith [hν.1, hτ.1], hle⟩
        (by linarith [hν.1, hτ.1])
    · have hc := Real.strictAntiOn_cos (a := 0) (b := 2 * Real.pi - (ν + τ)) h0
        ⟨by linarith [hν.2, hτ.2], by linarith⟩ (by linarith [hν.2, hτ.2])
      rwa [Real.cos_two_pi_sub, Real.cos_zero] at hc
  exact mul_pos (by linarith [Real.one_le_cosh s]) (by linarith [Real.one_le_cosh s])

/-- Exact real and imaginary decomposition of $\frac{\sinh(s + i\nu)}{\cos\tau - \cosh(s + i\nu)}$
(Eq. (3.2)). -/
theorem shifted_quotient_eq_re_add_im {τ ν : ℝ} (hτ : τ ∈ Set.Ioo 0 Real.pi)
    (hν : ν ∈ Set.Ioo 0 Real.pi) (hne : τ ≠ ν) (s : ℝ) :
    Complex.sinh ((s : ℂ) + Complex.I * (ν : ℂ)) /
        (((Real.cos τ : ℝ) : ℂ) - Complex.cosh ((s : ℂ) + Complex.I * (ν : ℂ))) =
      (((Real.sinh s * (Real.cos τ * Real.cos ν - Real.cosh s) /
          ((Real.cosh s - Real.cos τ * Real.cos ν) ^ 2 -
            Real.sin τ ^ 2 * Real.sin ν ^ 2) : ℝ)) : ℂ) +
        Complex.I *
          (((Real.sin ν * (Real.cos τ * Real.cosh s - Real.cos ν) /
            ((Real.cosh s - Real.cos τ * Real.cos ν) ^ 2 -
              Real.sin τ ^ 2 * Real.sin ν ^ 2) : ℝ)) : ℂ) := by
  set D : ℝ := (Real.cosh s - Real.cos τ * Real.cos ν) ^ 2 - Real.sin τ ^ 2 * Real.sin ν ^ 2
  have hDne : D ≠ 0 := ne_of_gt (prep02_denom_pos hτ hν hne s)
  have hst : Real.sin τ ^ 2 = 1 - Real.cos τ ^ 2 := by linarith [Real.sin_sq_add_cos_sq τ]
  have hsn : Real.sin ν ^ 2 = 1 - Real.cos ν ^ 2 := by linarith [Real.sin_sq_add_cos_sq ν]
  have hsh : Real.sinh s ^ 2 = Real.cosh s ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq s]
  have hden_ne : ((Real.cos τ : ℝ) : ℂ) - Complex.cosh ((s : ℂ) + Complex.I * (ν : ℂ)) ≠ 0 := by
    intro h0; rw [cosh_add_I_mul_eq] at h0
    have hre := congr_arg Complex.re h0; have him := congr_arg Complex.im h0
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re, mul_zero, zero_mul, sub_zero, add_zero] at hre
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_im, mul_zero, one_mul, zero_add, zero_sub] at him
    exact hDne (by
      have hDsq :
          (Real.cos τ - Real.cosh s * Real.cos ν) ^ 2 + (Real.sinh s * Real.sin ν) ^ 2 = D := by
        dsimp [D]; rw [mul_pow, hsh, hsn, hst]; ring
      rw [← hDsq, hre, neg_eq_zero.mp him]; ring)
  rw [div_eq_iff hden_ne, sinh_add_I_mul_eq, cosh_add_I_mul_eq]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.add_im, Complex.mul_im,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, one_mul, zero_add, zero_sub]
    field_simp [hDne]; dsimp [D]; rw [hst, hsn]; ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.add_re, Complex.mul_re,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, one_mul, zero_add, zero_sub]
    field_simp [hDne]; dsimp [D]; rw [hst, hsn, hsh]; ring

/-- Elimination of the odd real part transforms `nigShiftedIntegralF` into `nigIntegralPrep03`
(Eq. (3.3)). -/
theorem nigShiftedIntegralF_eq_nigIntegralPrep03 {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hne : nigTau α β ≠ nigNu x μ δ) :
    nigShiftedIntegralF x α β μ δ = ((nigIntegralPrep03 x α β μ δ : ℝ) : ℂ) := by
  rw [nigShiftedIntegralF_def, nigIntegralPrep03_def]
  have hτ := nigTau_mem_Ioo h; have hν := nigNu_mem_Ioo (x := x) h
  set τ := nigTau α β; set ν := nigNu x μ δ; set a := α * nigOmega x μ δ
  have ha : 0 < a := mul_pos ((validNIGParams_iff ..).mp h).1 (nigOmega_pos (x := x) h)
  set D : ℝ → ℝ := fun s ↦
    (Real.cosh s - Real.cos τ * Real.cos ν) ^ 2 - Real.sin τ ^ 2 * Real.sin ν ^ 2
  set c0 : ℝ := (1 - Real.cos (ν - τ)) * (1 - Real.cos (ν + τ))
  have hc0 : 0 < c0 := by
    have h0 := prep02_denom_pos hτ hν hne 0; rwa [prep02_denom_eq_mul, Real.cosh_zero] at h0
  have hD_pos : ∀ s : ℝ, 0 < D s := fun s ↦ prep02_denom_pos hτ hν hne s
  let fre : ℝ → ℝ := fun s ↦
    Real.exp (-a * Real.cosh s) * (Real.sinh s * (Real.cos τ * Real.cos ν - Real.cosh s) / D s)
  let fim : ℝ → ℝ := fun s ↦
    Real.exp (-a * Real.cosh s) * (Real.sin ν * (Real.cos τ * Real.cosh s - Real.cos ν) / D s)
  have hcont_D : Continuous D :=
    ((Real.continuous_cosh.sub continuous_const).pow 2).sub continuous_const
  have hcosh2 : ∀ s : ℝ, Real.cosh s ^ 2 ≤ Real.cosh (2 * s) := fun s ↦ by
    rw [two_mul, Real.cosh_add]; nlinarith [Real.cosh_sq_sub_sinh_sq s, Real.one_le_cosh s]
  have hint_dom : ∀ {u : ℝ → ℝ}, Continuous u → (∀ s, |u s| ≤ 2 * Real.cosh (2 * s)) →
      Integrable (fun s ↦ Real.exp (-a * Real.cosh s) * (u s / D s)) volume := fun {u} hu hbd ↦
    ((integrable_exp_neg_mul_cosh_mul_cosh 2 ha).const_mul (2 * c0⁻¹)).mono'
      (((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).mul
        (hu.div hcont_D (fun s ↦ ne_of_gt (hD_pos s)))).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (hD_pos s)]
        have hD_ge : c0 ≤ D s := by
          dsimp [D, c0]; rw [prep02_denom_eq_mul]
          nlinarith [Real.one_le_cosh s, Real.cos_le_one (ν - τ), Real.cos_le_one (ν + τ)]
        calc Real.exp (-a * Real.cosh s) * (|u s| / D s)
            ≤ Real.exp (-a * Real.cosh s) * (2 * Real.cosh (2 * s) / c0) :=
              mul_le_mul_of_nonneg_left
                (div_le_div₀ (by positivity) (hbd s) hc0 hD_ge) (le_of_lt (Real.exp_pos _))
          _ = 2 * c0⁻¹ * (Real.exp (-a * Real.cosh s) * Real.cosh (2 * s)) := by ring)
  have hct := abs_le.mp (Real.abs_cos_le_one τ); have hcn := abs_le.mp (Real.abs_cos_le_one ν)
  have hfre_int : Integrable fre volume := hint_dom
    (Real.continuous_sinh.mul (continuous_const.sub Real.continuous_cosh)) fun s ↦ by
      rw [abs_mul]
      have hsinh : |Real.sinh s| ≤ Real.cosh s := abs_le.mpr
        ⟨by nlinarith [Real.cosh_sq_sub_sinh_sq s, Real.cosh_pos s],
          by nlinarith [Real.cosh_sq_sub_sinh_sq s, Real.cosh_pos s]⟩
      have hfac : |Real.cos τ * Real.cos ν - Real.cosh s| ≤ 2 * Real.cosh s :=
        abs_le.mpr ⟨by nlinarith [Real.one_le_cosh s], by nlinarith [Real.one_le_cosh s]⟩
      nlinarith [hsinh, hcosh2 s, Real.cosh_pos s, abs_nonneg (Real.sinh s),
        abs_nonneg (Real.cos τ * Real.cos ν - Real.cosh s)]
  have hfim_int : Integrable fim volume := hint_dom
    (continuous_const.mul ((continuous_const.mul Real.continuous_cosh).sub continuous_const))
    fun s ↦ by
      rw [abs_mul]
      have hfac : |Real.cos τ * Real.cosh s - Real.cos ν| ≤ 2 * Real.cosh s :=
        abs_le.mpr ⟨by nlinarith [Real.one_le_cosh s], by nlinarith [Real.one_le_cosh s]⟩
      nlinarith [Real.abs_sin_le_one ν, hcosh2 s, Real.one_le_cosh s,
        abs_nonneg (Real.sin ν), abs_nonneg (Real.cos τ * Real.cosh s - Real.cos ν)]
  simp_rw [show ∀ s : ℝ, ((Real.exp (-α * nigOmega x μ δ * Real.cosh s) : ℝ) : ℂ) *
      (Complex.sinh ((s : ℂ) + Complex.I * (ν : ℂ)) /
        (((Real.cos τ : ℝ) : ℂ) - Complex.cosh ((s : ℂ) + Complex.I * (ν : ℂ)))) =
      (fre s : ℂ) + Complex.I * (fim s : ℂ) from fun s ↦ by
    rw [shifted_quotient_eq_re_add_im hτ hν hne s]; simp only [fre, fim, D, a, neg_mul]
    push_cast; ring]
  rw [integral_ofReal_add_I_mul_of_odd hfre_int hfim_int (fun s ↦ by
      simp only [fre, D, Real.cosh_neg, Real.sinh_neg]; ring),
    show (fun s : ℝ ↦ Real.exp (-α * nigOmega x μ δ * Real.cosh s) * Real.sin ν *
      (Real.cos τ * Real.cosh s - Real.cos ν) / D s) = fim by
      ext s; simp only [fim, a, neg_mul]; ring]
  push_cast; field_simp [Complex.I_ne_zero]

/-- Factorization of the denominator of `nigIntegrandF` in terms of $\sigma_\pm^2$
(second line of Eq. (3.6)). -/
theorem nigIntegrandF_denom_eq (x α β μ δ σ : ℝ) :
    (σ ^ 2 + 1 / 2 - 1 / 2 * Real.cos (nigTau α β) * Real.cos (nigNu x μ δ)) ^ 2 -
        1 / 4 * Real.sin (nigTau α β) ^ 2 * Real.sin (nigNu x μ δ) ^ 2 =
      (σ ^ 2 - ((nigSigmaPlus x α β μ δ) ^ 2).re) *
        (σ ^ 2 - ((nigSigmaMinus x α β μ δ) ^ 2).re) := by
  rw [nigSigmaPlus_sq_re, nigSigmaMinus_sq_re, sq_sin_half, sq_sin_half,
    Real.cos_sub, Real.cos_add]; ring

/-- Factored pole form of `nigIntegrandF` (second line of Eq. (3.6)). -/
theorem nigIntegrandF_eq_factored (x α β μ δ σ : ℝ) :
    nigIntegrandF x α β μ δ σ =
      Real.sin (nigNu x μ δ) / Real.sqrt (1 + σ ^ 2) *
        ((Real.cos (nigTau α β) * (1 + 2 * σ ^ 2) - Real.cos (nigNu x μ δ)) /
          ((σ ^ 2 - ((nigSigmaPlus x α β μ δ) ^ 2).re) *
            (σ ^ 2 - ((nigSigmaMinus x α β μ δ) ^ 2).re))) := by
  rw [nigIntegrandF_def, nigIntegrandF_denom_eq]

private lemma sigmaPlus_sq_re_lt_zero {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hne : nigTau α β ≠ nigNu x μ δ) : ((nigSigmaPlus x α β μ δ) ^ 2).re < 0 := by
  have hν := nigNu_mem_Ioo (x := x) h; have hτ := nigTau_mem_Ioo h
  have hsin_ne : Real.sin ((nigNu x μ δ - nigTau α β) / 2) ≠ 0 := by
    rw [ne_eq, sin_eq_zero_iff_of_mem_Ioo
      ⟨by linarith [hν.1, hτ.2, Real.pi_pos], by linarith [hν.2, hτ.1, Real.pi_pos]⟩]
    exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hne)) two_ne_zero
  rw [nigSigmaPlus_sq_re]; linarith [sq_pos_of_ne_zero hsin_ne]

private lemma sigmaMinus_sq_re_lt_zero {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    ((nigSigmaMinus x α β μ δ) ^ 2).re < 0 := by
  have hν := nigNu_mem_Ioo (x := x) h; have hτ := nigTau_mem_Ioo h
  have hp := Real.sin_pos_of_pos_of_lt_pi (x := (nigNu x μ δ + nigTau α β) / 2)
    (by linarith [hν.1, hτ.1]) (by linarith [hν.2, hτ.2])
  rw [nigSigmaMinus_sq_re]; linarith [sq_pos_of_pos hp]

private lemma sigmaMinus_sq_sub_sigmaPlus_sq (x α β μ δ : ℝ) :
    ((nigSigmaMinus x α β μ δ) ^ 2).re - ((nigSigmaPlus x α β μ δ) ^ 2).re =
      -Real.sin (nigNu x μ δ) * Real.sin (nigTau α β) := by
  rw [nigSigmaMinus_sq_re, nigSigmaPlus_sq_re, sq_sin_half, sq_sin_half,
    Real.cos_sub, Real.cos_add]; ring

/-- Intermediate partial-fraction splitting of `nigIntegrandF` (first line of Eq. (3.8)). -/
theorem nigIntegrandF_eq_partial_fractions_first {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hne : nigTau α β ≠ nigNu x μ δ) (σ : ℝ) :
    nigIntegrandF x α β μ δ σ =
      Real.sin (nigNu x μ δ) /
          (Real.sqrt (1 + σ ^ 2) *
            (((nigSigmaMinus x α β μ δ) ^ 2).re - ((nigSigmaPlus x α β μ δ) ^ 2).re)) *
        ((Real.cos (nigNu x μ δ) -
            Real.cos (nigTau α β) * (1 + 2 * ((nigSigmaPlus x α β μ δ) ^ 2).re)) /
          (σ ^ 2 - ((nigSigmaPlus x α β μ δ) ^ 2).re) -
          (Real.cos (nigNu x μ δ) -
            Real.cos (nigTau α β) * (1 + 2 * ((nigSigmaMinus x α β μ δ) ^ 2).re)) /
          (σ ^ 2 - ((nigSigmaMinus x α β μ δ) ^ 2).re)) := by
  rw [nigIntegrandF_eq_factored]
  have hp : σ ^ 2 - ((nigSigmaPlus x α β μ δ) ^ 2).re ≠ 0 :=
    ne_of_gt (by linarith [sq_nonneg σ, sigmaPlus_sq_re_lt_zero h hne])
  have hm : σ ^ 2 - ((nigSigmaMinus x α β μ δ) ^ 2).re ≠ 0 :=
    ne_of_gt (by linarith [sq_nonneg σ, sigmaMinus_sq_re_lt_zero (x := x) h])
  have hν := nigNu_mem_Ioo (x := x) h; have hτ := nigTau_mem_Ioo h
  have hmp : ((nigSigmaMinus x α β μ δ) ^ 2).re - ((nigSigmaPlus x α β μ δ) ^ 2).re ≠ 0 := by
    rw [sigmaMinus_sq_sub_sigmaPlus_sq]
    exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hν.1 hν.2)))
      (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hτ.1 hτ.2))
  have hsq : Real.sqrt (1 + σ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp [hp, hm, hmp, hsq]; ring

/-- Simplified partial-fraction splitting of `nigIntegrandF` (second line of Eq. (3.8)). -/
theorem nigIntegrandF_eq_partial_fractions {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hne : nigTau α β ≠ nigNu x μ δ) (σ : ℝ) :
    nigIntegrandF x α β μ δ σ =
      1 / Real.sqrt (1 + σ ^ 2) *
        (Real.sin (nigNu x μ δ - nigTau α β) / (σ ^ 2 - ((nigSigmaPlus x α β μ δ) ^ 2).re) +
          Real.sin (nigNu x μ δ + nigTau α β) /
            (σ ^ 2 - ((nigSigmaMinus x α β μ δ) ^ 2).re)) := by
  rw [nigIntegrandF_eq_partial_fractions_first h hne σ, sigmaMinus_sq_sub_sigmaPlus_sq]
  have hν := nigNu_mem_Ioo (x := x) h; have hτ := nigTau_mem_Ioo h
  have hsinν := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hν.1 hν.2)
  have hsinτ := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hτ.1 hτ.2)
  have hsq : Real.sqrt (1 + σ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  rw [show Real.cos (nigNu x μ δ) - Real.cos (nigTau α β) *
        (1 + 2 * ((nigSigmaPlus x α β μ δ) ^ 2).re) =
        -Real.sin (nigTau α β) * Real.sin (nigNu x μ δ - nigTau α β) by
      rw [nigSigmaPlus_sq_re, sq_sin_half, Real.cos_sub, Real.sin_sub]
      linear_combination -Real.cos (nigNu x μ δ) * Real.sin_sq_add_cos_sq (nigTau α β),
    show Real.cos (nigNu x μ δ) - Real.cos (nigTau α β) *
        (1 + 2 * ((nigSigmaMinus x α β μ δ) ^ 2).re) =
        Real.sin (nigTau α β) * Real.sin (nigNu x μ δ + nigTau α β) by
      rw [nigSigmaMinus_sq_re, sq_sin_half, Real.cos_add, Real.sin_add]
      linear_combination -Real.cos (nigNu x μ δ) * Real.sin_sq_add_cos_sq (nigTau α β)]
  have hp : σ ^ 2 - ((nigSigmaPlus x α β μ δ) ^ 2).re ≠ 0 :=
    ne_of_gt (by linarith [sq_nonneg σ, sigmaPlus_sq_re_lt_zero h hne])
  have hm : σ ^ 2 - ((nigSigmaMinus x α β μ δ) ^ 2).re ≠ 0 :=
    ne_of_gt (by linarith [sq_nonneg σ, sigmaMinus_sq_re_lt_zero (x := x) h])
  field_simp [hsinν, hsinτ, hsq, hp, hm]; ring

/-- Substitution $\sigma = \sinh(s / 2)$ transforms `nigIntegralPrep03` into `nigIntegralPrep05`
(Eqs. (3.4)–(3.5)). -/
theorem nigIntegralPrep03_eq_nigIntegralPrep05 (x α β μ δ : ℝ) :
    nigIntegralPrep03 x α β μ δ = nigIntegralPrep05 x α β μ δ := by
  rw [nigIntegralPrep03_def, nigIntegralPrep05_def]
  let φ : ℝ → ℝ := fun s ↦ Real.sinh (s / 2)
  let G : ℝ → ℝ := fun σ ↦
    Real.exp (-2 * α * nigOmega x μ δ * σ ^ 2) * nigIntegrandF x α β μ δ σ
  have himg : φ '' univ = univ := by
    ext σ; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨2 * Real.log (σ + Real.sqrt (σ ^ 2 + 1)), trivial,
      by dsimp [φ]; rw [mul_div_cancel_left₀ _ two_ne_zero, sinh_log_add_sqrt]⟩⟩
  have hderiv :
      ∀ s ∈ (univ : Set ℝ), HasDerivWithinAt φ (Real.cosh (s / 2) / 2) univ s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id s).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sinh (t / 2)) (Real.cosh (s / 2) * (1 / 2)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sinh (s / 2)).comp s h1
    exact (show Real.cosh (s / 2) * (1 / 2) = Real.cosh (s / 2) / 2 by ring) ▸ h2.hasDerivWithinAt
  have hsub : ∫ σ : ℝ, G σ = ∫ s : ℝ, |Real.cosh (s / 2) / 2| • G (φ s) := by
    rw [← setIntegral_univ, ← himg,
      integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv
        (fun _ _ _ _ heq ↦ by linarith [Real.sinh_injective heq]) G, setIntegral_univ]
  have hpt : ∀ s : ℝ, |Real.cosh (s / 2) / 2| • G (φ s) =
      2 * Real.exp (α * nigOmega x μ δ) *
        (Real.exp (-α * nigOmega x μ δ * Real.cosh s) * Real.sin (nigNu x μ δ) *
          (Real.cos (nigTau α β) * Real.cosh s - Real.cos (nigNu x μ δ)) /
          ((Real.cosh s - Real.cos (nigTau α β) * Real.cos (nigNu x μ δ)) ^ 2 -
            Real.sin (nigTau α β) ^ 2 * Real.sin (nigNu x μ δ) ^ 2)) := fun s ↦ by
    have hch := Real.cosh_pos (s / 2)
    have hsq : Real.sqrt (1 + Real.sinh (s / 2) ^ 2) = Real.cosh (s / 2) := by
      rw [show 1 + Real.sinh (s / 2) ^ 2 = Real.cosh (s / 2) ^ 2 by
        linarith [Real.cosh_sq_sub_sinh_sq (s / 2)], Real.sqrt_sq (le_of_lt hch)]
    have hcosh_s : Real.cosh s = 1 + 2 * Real.sinh (s / 2) ^ 2 := by
      conv_lhs => rw [show s = s / 2 + s / 2 by ring, Real.cosh_add]
      nlinarith [Real.cosh_sq_sub_sinh_sq (s / 2)]
    simp only [smul_eq_mul, G, φ, nigIntegrandF_def, abs_of_pos (div_pos hch two_pos), hsq,
      show Real.exp (-2 * α * nigOmega x μ δ * Real.sinh (s / 2) ^ 2) =
        Real.exp (α * nigOmega x μ δ) * Real.exp (-α * nigOmega x μ δ * Real.cosh s) by
        rw [← Real.exp_add, hcosh_s]; congr 1; ring]
    rw [show (Real.sinh (s / 2) ^ 2 + 1 / 2 -
          1 / 2 * Real.cos (nigTau α β) * Real.cos (nigNu x μ δ)) ^ 2 -
        1 / 4 * Real.sin (nigTau α β) ^ 2 * Real.sin (nigNu x μ δ) ^ 2 =
        1 / 4 * ((Real.cosh s - Real.cos (nigTau α β) * Real.cos (nigNu x μ δ)) ^ 2 -
          Real.sin (nigTau α β) ^ 2 * Real.sin (nigNu x μ δ) ^ 2) by rw [hcosh_s]; ring,
      ← hcosh_s]
    field_simp [ne_of_gt hch]; ring
  change _ = Real.exp (δ * nigGamma α β + β * nigXi x μ - α * nigOmega x μ δ) /
      (4 * Real.pi) * (∫ σ : ℝ, G σ)
  rw [hsub]; simp_rw [hpt]; rw [integral_const_mul,
    show Real.exp (δ * nigGamma α β + β * nigXi x μ) =
      Real.exp (δ * nigGamma α β + β * nigXi x μ - α * nigOmega x μ δ) *
        Real.exp (α * nigOmega x μ δ) by rw [← Real.exp_add]; congr 1; ring]
  ring

private lemma integrable_nigIntegralU_integrand {z r : ℝ} (hz : 0 < z) (hr : r < 0) :
    Integrable (fun σ : ℝ ↦ Real.exp (-z * σ ^ 2) / ((σ ^ 2 - r) * Real.sqrt (1 + σ ^ 2)))
      volume := by
  have hden : ∀ σ : ℝ, 0 < (σ ^ 2 - r) * Real.sqrt (1 + σ ^ 2) := fun σ ↦
    mul_pos (by linarith [sq_nonneg σ]) (Real.sqrt_pos.mpr (by positivity))
  refine ((integrable_exp_neg_mul_sq hz).const_mul (-r)⁻¹).mono'
    (((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).div
      (((continuous_pow 2).sub continuous_const).mul
        (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))))
      (fun σ ↦ ne_of_gt (hden σ))).aestronglyMeasurable)
    (Eventually.of_forall fun σ ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (hden σ)]
      have hsq : 1 ≤ Real.sqrt (1 + σ ^ 2) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg σ]))
      calc Real.exp (-z * σ ^ 2) / ((σ ^ 2 - r) * Real.sqrt (1 + σ ^ 2))
          ≤ Real.exp (-z * σ ^ 2) / (-r) := div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _))
              (by linarith) (by nlinarith [sq_nonneg σ])
        _ = (-r)⁻¹ * Real.exp (-z * σ ^ 2) := by ring)

/-- **Theorem 3.1** (`\label{thm:thm01}`, Eqs. (3.10)–(3.11)) in the Gaussian-integral form:
`nigIntegralPrep05 = nigFPlusIntegral + nigFMinus` for $\tau \ne \nu$. -/
theorem thm01_nigIntegralPrep05_eq_add {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hne : nigTau α β ≠ nigNu x μ δ) :
    nigIntegralPrep05 x α β μ δ = nigFPlusIntegral x α β μ δ + nigFMinus x α β μ δ := by
  rw [nigIntegralPrep05_def, nigFPlusIntegral_def, nigFMinus_def,
    nigIntegralU_def, nigIntegralU_def, exponent_identity_prep09_sigmaPlus h]
  have hz := nigLargeParam_pos (x := x) h
  have hint_p := (integrable_nigIntegralU_integrand hz (sigmaPlus_sq_re_lt_zero h hne)).const_mul
    (Real.sin (nigNu x μ δ - nigTau α β))
  have hint_m :=
    (integrable_nigIntegralU_integrand hz (sigmaMinus_sq_re_lt_zero (x := x) h)).const_mul
      (Real.sin (nigNu x μ δ + nigTau α β))
  simp_rw [show ∀ σ : ℝ,
      Real.exp (-2 * α * nigOmega x μ δ * σ ^ 2) * nigIntegrandF x α β μ δ σ =
        Real.sin (nigNu x μ δ - nigTau α β) *
          (Real.exp (-nigLargeParam x α μ δ * σ ^ 2) /
            ((σ ^ 2 - ((nigSigmaPlus x α β μ δ) ^ 2).re) * Real.sqrt (1 + σ ^ 2))) +
        Real.sin (nigNu x μ δ + nigTau α β) *
          (Real.exp (-nigLargeParam x α μ δ * σ ^ 2) /
            ((σ ^ 2 - ((nigSigmaMinus x α β μ δ) ^ 2).re) * Real.sqrt (1 + σ ^ 2))) from fun σ ↦ by
    rw [nigIntegrandF_eq_partial_fractions h hne σ, nigLargeParam_def,
      show -2 * α * nigOmega x μ δ * σ ^ 2 = -(2 * α * nigOmega x μ δ) * σ ^ 2 by ring]
    have hsq : Real.sqrt (1 + σ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hp : σ ^ 2 - ((nigSigmaPlus x α β μ δ) ^ 2).re ≠ 0 :=
      ne_of_gt (by linarith [sq_nonneg σ, sigmaPlus_sq_re_lt_zero h hne])
    have hm : σ ^ 2 - ((nigSigmaMinus x α β μ δ) ^ 2).re ≠ 0 :=
      ne_of_gt (by linarith [sq_nonneg σ, sigmaMinus_sq_re_lt_zero (x := x) h])
    field_simp [hsq, hp, hm]]
  rw [integral_add hint_p hint_m, integral_const_mul, integral_const_mul]; ring

/-- **Theorem 3.1** (`\label{thm:thm01}`, Eqs. (3.10)–(3.11)) in the shifted-path integral form:
`nigShiftedIntegralF = nigFPlusIntegral + nigFMinus` for $\tau \ne \nu$. -/
theorem thm01_nigShiftedIntegralF_eq_add {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hne : nigTau α β ≠ nigNu x μ δ) :
    nigShiftedIntegralF x α β μ δ =
      ((nigFPlusIntegral x α β μ δ + nigFMinus x α β μ δ : ℝ) : ℂ) := by
  rw [nigShiftedIntegralF_eq_nigIntegralPrep03 h hne,
    nigIntegralPrep03_eq_nigIntegralPrep05, thm01_nigIntegralPrep05_eq_add h hne]

end Papers.arxiv_2509_05664
