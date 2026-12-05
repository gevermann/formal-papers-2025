module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas, Monika Pandey,
"The Complex-Step Integral Transform", arXiv:2512.09459 (v1), https://arxiv.org/abs/2512.09459.
Original paper copyright (c) 2025 Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas,
Monika Pandey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2512_09459.Core

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetric Complex-Step Integral Transform: Existence, Error Bounds, and Operator Properties

This module proves the main analytical theorems of Section 2 of Abreu, Durand, Kamm, Thomas, and
Pandey, *The Complex-Step Integral Transform* (`arXiv:2512.09459v1`), for the symmetric
Complex-Step Integral Transform (`csit`):

## Main declarations

* **Existence, second-order remainder bound, and sharpness/transcendental witnesses**:
  - `Papers.arxiv_2512_09459.tendsto_csitTrunc`: existence of the improper double integral
    defining `csit H Z f x`.
  - `Papers.arxiv_2512_09459.abs_csit_sub_deriv_le`: sharp second-order remainder bound
    $|(\mathcal{C}_{H,Z} f)(x) - \mathrm{Re}\,f'(x)| \le \frac{M}{6} H^2 + \frac{M}{18} Z^2$.
  - `Papers.arxiv_2512_09459.csit_cube`: exact cubic evaluation
    $\mathcal{C}_{H,Z}(z^3)(x) = 3 x^2 + H^2 - \frac{1}{3} Z^2$ witnessing sharpness of both
    $\frac{M}{6}$ and $\frac{M}{18}$.
  - `Papers.arxiv_2512_09459.abs_csit_sin_sub_cos_le`: concrete transcendental error bound for
    `Complex.sin` with $M = \cosh Z$.
* **Operator properties**:
  - `Papers.arxiv_2512_09459.csit_add`, `Papers.arxiv_2512_09459.csit_smul_real`,
    `Papers.arxiv_2512_09459.csit_linear_combination`: $\mathbb{R}$-linearity on analytic
    functions that are real-valued on $[x - H, x + H]$.
  - `Papers.arxiv_2512_09459.csitTrunc_translate`, `Papers.arxiv_2512_09459.csit_translate`:
    translation invariance.
  - `Papers.arxiv_2512_09459.abs_csit_le`, `Papers.arxiv_2512_09459.abs_csit_le_of_strip`:
    pointwise and uniform $L^\infty(\mathbb{R})$ boundedness.

## Source correspondence

* `CSHT_V0.tex` (`arXiv:2512.09459v1`):
  - Theorem 2.1 and Table 4 (`\label{tb:derivative_comparison_clean}`,
    column 5): `Papers.arxiv_2512_09459.tendsto_csitTrunc`,
    `Papers.arxiv_2512_09459.abs_csit_sub_deriv_le`, `Papers.arxiv_2512_09459.csit_cube`,
    `Papers.arxiv_2512_09459.abs_csit_sin_sub_cos_le`.
  - Section 2.2 (linearity, translation invariance, uniform boundedness):
    `Papers.arxiv_2512_09459.csit_add`, `Papers.arxiv_2512_09459.csit_smul_real`,
    `Papers.arxiv_2512_09459.csit_linear_combination`,
    `Papers.arxiv_2512_09459.csitTrunc_translate`, `Papers.arxiv_2512_09459.csit_translate`,
    `Papers.arxiv_2512_09459.abs_csit_le`, `Papers.arxiv_2512_09459.abs_csit_le_of_strip`.

## Formalization Notes

* Existence of the improper $\varepsilon \to 0^+$ limit requires $\mathrm{Im}\,f = 0$ on
  $[x - H, x + H]$ (`hreal`), and linearity of `csit` holds over $\mathbb{R}$ (`α β : ℝ`) rather
  than $\mathbb{C}$ because $\mathrm{Im}$ is only $\mathbb{R}$-linear; see
  `README.md#formalization-notes` Items 1–2.
-/

public section

namespace Papers.arxiv_2512_09459

open Filter MeasureTheory Set Topology intervalIntegral
open scoped Real ComplexConjugate

/-! ### Internal Taylor and parametric rectangular integral estimates -/

private lemma continuousOn_intervalIntegral_of_isCompact {α : Type*} [PseudoMetricSpace α]
    {K : Set α} (hK : IsCompact K) {c d : ℝ} (hcd : c ≤ d) {F : α → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (K ×ˢ Icc c d)) :
    ContinuousOn (fun a ↦ ∫ t in c..d, F a t) K := by
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · simp only [intervalIntegral.integral_same]
    exact continuousOn_const
  · have hunif := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
    rw [Metric.uniformContinuousOn_iff] at hunif
    intro a ha
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hdc : 0 < d - c := sub_pos.mpr hlt
    obtain ⟨δ, hδ, hFδ⟩ := hunif (ε / (2 * (d - c))) (by positivity)
    refine ⟨δ, hδ, fun a' ha' hdist ↦ ?_⟩
    rw [Real.dist_eq]
    have hi : ∀ b ∈ K, IntervalIntegrable (F b) volume c d := fun b hb ↦ by
      have hc : ContinuousOn (F b) (uIcc c d) := by
        rw [uIcc_of_le hcd]
        exact hF.comp (Continuous.prodMk_right b).continuousOn fun t ht ↦ ⟨hb, ht⟩
      exact hc.intervalIntegrable
    rw [← intervalIntegral.integral_sub (hi a' ha') (hi a ha), ← Real.norm_eq_abs]
    have hle : ‖∫ t in c..d, (F a' t - F a t)‖ ≤ (ε / (2 * (d - c))) * |d - c| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [uIoc_of_le hcd] at ht
      have ht' : t ∈ Icc c d := ⟨ht.1.le, ht.2⟩
      have hd_pair : dist (a', t) (a, t) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
      have hlt_pt := hFδ (a', t) ⟨ha', ht'⟩ (a, t) ⟨ha, ht'⟩ hd_pair
      rw [Real.dist_eq] at hlt_pt; rw [Real.norm_eq_abs]; exact hlt_pt.le
    rw [abs_of_pos hdc] at hle
    have hmul : ε / (2 * (d - c)) * (d - c) = ε / 2 := by field_simp [hdc.ne']
    linarith

private lemma vertical_quotient_eq_integral {f : ℂ → ℂ} {U : Set ℂ} {u τ : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hτ0 : τ ≠ 0)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, ((u : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I) ∈ U)
    (h0 : (f (u : ℂ)).im = 0) :
    (f ((u : ℂ) + (τ : ℂ) * Complex.I)).im / τ =
      ∫ s in (0 : ℝ)..1, (deriv f ((u : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)).re := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (f ((u : ℂ) + ((t * τ : ℝ) : ℂ) * Complex.I)).im)
        (τ * (deriv f ((u : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)).re) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hv := hasDerivAt_im_vertical hU hf (hseg s hs)
    have hlin : HasDerivAt (fun t : ℝ ↦ t * τ) τ s := by
      simpa using (hasDerivAt_id s).mul_const τ
    exact ((hv.comp s hlin).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [Function.comp_apply])).congr_deriv (mul_comm _ _)
  have hf1 : DifferentiableOn ℂ (deriv f) U := by
    simpa only [iteratedDeriv_one] using differentiableOn_iteratedDeriv_of_isOpen hU hf 1
  have hcont_s : ContinuousOn
      (fun s : ℝ ↦ τ * (deriv f ((u : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)).re) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine continuousOn_const.mul (Complex.continuous_re.comp_continuousOn ?_)
    exact hf1.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦ hseg s hs
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_s.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [one_mul, zero_mul, Complex.ofReal_zero, add_zero, h0, sub_zero] at hftc
  rw [← hftc, mul_div_cancel_left₀ _ hτ0]

private lemma continuousOn_vertical_quotient_ext {f : ℂ → ℂ} {U : Set ℂ} {u Z : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hseg : ∀ τ ∈ Icc 0 Z, ((u : ℂ) + (τ : ℂ) * Complex.I) ∈ U) :
    ContinuousOn
      (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..1,
        (deriv f ((u : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)).re) (Icc 0 Z) := by
  have hf1 : DifferentiableOn ℂ (deriv f) U := by
    simpa only [iteratedDeriv_one] using differentiableOn_iteratedDeriv_of_isOpen hU hf 1
  have hF : ContinuousOn
      (Function.uncurry fun τ s : ℝ ↦
        (deriv f ((u : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)).re)
      (Icc 0 Z ×ˢ Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn <|
      hf1.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun p hp ↦
        hseg (p.2 * p.1)
          ⟨mul_nonneg hp.2.1 hp.1.1, (mul_le_of_le_one_left hp.1.1 hp.2.2).trans hp.1.2⟩
  exact continuousOn_intervalIntegral_of_isCompact isCompact_Icc zero_le_one hF

private lemma vertical_integral_bound {f : ℂ → ℂ} {U : Set ℂ} {u Z M : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hZ : 0 < Z)
    (hseg : ∀ τ ∈ Icc 0 Z, ((u : ℂ) + (τ : ℂ) * Complex.I) ∈ U)
    (h0 : (f (u : ℂ)).im = 0) (h2 : (iteratedDeriv 2 f (u : ℂ)).im = 0)
    (hM : ∀ τ ∈ Icc 0 Z, ‖iteratedDeriv 3 f ((u : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ M) :
    |(1 / Z) * (∫ τ in (0 : ℝ)..Z, (f ((u : ℂ) + (τ : ℂ) * Complex.I)).im / τ) -
      (deriv f (u : ℂ)).re| ≤ (M / 18) * Z ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ (f ((u : ℂ) + (t : ℂ) * Complex.I)).im
  let g₁ : ℝ → ℝ := fun t ↦ (deriv f ((u : ℂ) + (t : ℂ) * Complex.I)).re
  let g₂ : ℝ → ℝ := fun t ↦ -(iteratedDeriv 2 f ((u : ℂ) + (t : ℂ) * Complex.I)).im
  let g₃ : ℝ → ℝ := fun t ↦ -(iteratedDeriv 3 f ((u : ℂ) + (t : ℂ) * Complex.I)).re
  have hf1 : DifferentiableOn ℂ (deriv f) U := by
    simpa only [iteratedDeriv_one] using differentiableOn_iteratedDeriv_of_isOpen hU hf 1
  have hf2 := differentiableOn_iteratedDeriv_of_isOpen hU hf 2
  have hf3 := differentiableOn_iteratedDeriv_of_isOpen hU hf 3
  have hd0 : ∀ t ∈ Icc 0 Z, HasDerivAt g (g₁ t) t := fun t ht ↦
    hasDerivAt_im_vertical hU hf (hseg t ht)
  have hd1 : ∀ t ∈ Icc 0 Z, HasDerivAt g₁ (g₂ t) t := fun t ht ↦ by
    have h := hasDerivAt_re_vertical hU hf1 (hseg t ht)
    change HasDerivAt g₁ (-(deriv (deriv f) ((u : ℂ) + (t : ℂ) * Complex.I)).im) t at h
    rwa [show deriv (deriv f) = iteratedDeriv 2 f by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      at h
  have hd2 : ∀ t ∈ Icc 0 Z, HasDerivAt g₂ (g₃ t) t := fun t ht ↦ by
    have h := (hasDerivAt_im_vertical hU hf2 (hseg t ht)).neg
    change HasDerivAt (fun t : ℝ ↦ -(iteratedDeriv 2 f ((u : ℂ) + (t : ℂ) * Complex.I)).im)
      (-(deriv (iteratedDeriv 2 f) ((u : ℂ) + (t : ℂ) * Complex.I)).re) t at h
    rwa [← iteratedDeriv_succ] at h
  have hcont3 : ContinuousOn g₃ (Icc 0 Z) :=
    (Complex.continuous_re.comp_continuousOn
      (hf3.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun t ht ↦ hseg t ht)).neg
  have hpt : ∀ τ ∈ Ioc 0 Z, |g τ / τ - g₁ 0| ≤ (M / 6) * τ ^ 2 := by
    intro τ ⟨hτ_pos, hτ_le⟩
    have hsubIcc : Icc 0 τ ⊆ Icc 0 Z := Icc_subset_Icc_right hτ_le
    let F : ℝ → ℝ := fun s ↦ g s + (τ - s) * g₁ s + ((τ - s) ^ 2 / 2) * g₂ s
    have hF_deriv : ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt F (((τ - s) ^ 2 / 2) * g₃ s) s := by
      intro s hs; rw [uIcc_of_le hτ_pos.le] at hs; have hsZ := hsubIcc hs
      have h2' := ((hasDerivAt_const s τ).sub (hasDerivAt_id s)).mul (hd1 s hsZ)
      have h3' : HasDerivAt (fun t : ℝ ↦ (τ - t) ^ 2 / 2) (-(τ - s)) s :=
        ((((hasDerivAt_const s τ).sub (hasDerivAt_id s)).pow 2).div_const 2).congr_deriv
          (by dsimp; ring)
      exact (((hd0 s hsZ).add h2').add (h3'.mul (hd2 s hsZ))).congr_deriv (by dsimp; ring)
    have hF_int : IntervalIntegrable (fun s : ℝ ↦ ((τ - s) ^ 2 / 2) * g₃ s) volume 0 τ := by
      have hc : ContinuousOn (fun s : ℝ ↦ ((τ - s) ^ 2 / 2) * g₃ s) (uIcc 0 τ) := by
        rw [uIcc_of_le hτ_pos.le]
        exact (Continuous.continuousOn (by fun_prop)).mul (hcont3.mono hsubIcc)
      exact hc.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int
    have hF0 : F 0 = τ * g₁ 0 := by
      simp only [F, g, g₂, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, h0, h2, neg_zero,
        mul_zero, zero_add]
    rw [show F τ = g τ by simp [F], hF0] at hftc
    have hdiff : g τ / τ - g₁ 0 = (1 / τ) * ∫ s in (0 : ℝ)..τ, ((τ - s) ^ 2 / 2) * g₃ s := by
      calc g τ / τ - g₁ 0 = (1 / τ) * (g τ - τ * g₁ 0) := by field_simp [hτ_pos.ne']
        _ = (1 / τ) * ∫ s in (0 : ℝ)..τ, ((τ - s) ^ 2 / 2) * g₃ s := by rw [← hftc]
    rw [hdiff, abs_mul, abs_of_pos (one_div_pos.mpr hτ_pos)]
    have hbd : |∫ s in (0 : ℝ)..τ, ((τ - s) ^ 2 / 2) * g₃ s| ≤ (M / 6) * τ ^ 3 := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hτ_pos.le).trans <|
        (intervalIntegral.integral_mono_on hτ_pos.le hF_int.norm
          ((by fun_prop : Continuous fun s : ℝ ↦ ((τ - s) ^ 2 / 2) * M).intervalIntegrable 0 τ)
          fun s hs ↦ ?_).trans_eq ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (τ - s) ^ 2 / 2)]
        have hg3 : |g₃ s| ≤ M := by
          dsimp only [g₃]; rw [abs_neg]
          exact (Complex.abs_re_le_norm _).trans (hM s (hsubIcc hs))
        exact mul_le_mul_of_nonneg_left hg3 (by positivity)
      · have hprim : ∀ s ∈ uIcc (0 : ℝ) τ,
            HasDerivAt (fun t : ℝ ↦ -((τ - t) ^ 3 / 6) * M) (((τ - s) ^ 2 / 2) * M) s :=
          fun s _ ↦ ((((hasDerivAt_const s τ).sub (hasDerivAt_id s)).pow 3).div_const 6
            |>.neg.mul_const M).congr_deriv (by dsimp; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
          ((by fun_prop : Continuous fun s : ℝ ↦ ((τ - s) ^ 2 / 2) * M).intervalIntegrable 0 τ)]
        ring
    exact (mul_le_mul_of_nonneg_left hbd (one_div_nonneg.mpr hτ_pos.le)).trans_eq
      (by field_simp [hτ_pos.ne'])
  let q : ℝ → ℝ := fun τ ↦
    ∫ s in (0 : ℝ)..1, (deriv f ((u : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)).re
  have hq_cont := continuousOn_vertical_quotient_ext hU hf hseg
  have hq_int : IntervalIntegrable q volume 0 Z := by
    rw [← uIcc_of_le hZ.le] at hq_cont; exact hq_cont.intervalIntegrable
  have hq_eq : ∀ τ ∈ Ioc 0 Z, q τ = g τ / τ := fun τ hτ ↦
    (vertical_quotient_eq_integral hU hf hτ.1.ne'
      (fun s hs ↦ hseg (s * τ)
        ⟨mul_nonneg hs.1 hτ.1.le, (mul_le_of_le_one_left hτ.1.le hs.2).trans hτ.2⟩) h0).symm
  have hint_eq : ∫ τ in (0 : ℝ)..Z, (f ((u : ℂ) + (τ : ℂ) * Complex.I)).im / τ =
      ∫ τ in (0 : ℝ)..Z, q τ :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
      rw [uIoc_of_le hZ.le] at hτ; exact (hq_eq τ hτ).symm)
  have hsub : (1 / Z) * (∫ τ in (0 : ℝ)..Z, q τ) - (deriv f (u : ℂ)).re =
      (1 / Z) * ∫ τ in (0 : ℝ)..Z, (q τ - (deriv f (u : ℂ)).re) := by
    rw [intervalIntegral.integral_sub hq_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    set I := ∫ τ in (0 : ℝ)..Z, q τ; field_simp [hZ.ne']
  rw [hint_eq, hsub, abs_mul, abs_of_pos (one_div_pos.mpr hZ)]
  have hbound_int : |∫ τ in (0 : ℝ)..Z, (q τ - (deriv f (u : ℂ)).re)| ≤ (M / 18) * Z ^ 3 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hZ.le).trans <|
      (intervalIntegral.integral_mono_on hZ.le (hq_int.sub intervalIntegrable_const).norm
        ((by fun_prop : Continuous fun τ : ℝ ↦ (M / 6) * τ ^ 2).intervalIntegrable 0 Z)
        fun τ hτ ↦ ?_).trans_eq
          (by rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by norm_num)]; ring)
    rw [Real.norm_eq_abs]
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
    · simp [q]
    · rw [hq_eq τ ⟨hτ0, hτ.2⟩]; simpa [g₁] using hpt τ ⟨hτ0, hτ.2⟩
  exact (mul_le_mul_of_nonneg_left hbound_int (one_div_nonneg.mpr hZ.le)).trans_eq
    (by field_simp [hZ.ne'])

private lemma horizontal_taylor_bound {f : ℂ → ℂ} {U : Set ℂ} {x H M : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hH : 0 < H)
    (hseg : ∀ η ∈ Icc (-H) H, ((x + η : ℝ) : ℂ) ∈ U)
    (hM : ∀ η ∈ Icc (-H) H, ‖iteratedDeriv 3 f ((x + η : ℝ) : ℂ)‖ ≤ M)
    {η : ℝ} (hη : η ∈ Icc (-H) H) :
    |(deriv f ((x + η : ℝ) : ℂ)).re - (deriv f (x : ℂ)).re -
      η * (iteratedDeriv 2 f (x : ℂ)).re| ≤ (M / 2) * η ^ 2 := by
  let h : ℝ → ℝ := fun t ↦ (deriv f ((x + t : ℝ) : ℂ)).re
  let h₁ : ℝ → ℝ := fun t ↦ (iteratedDeriv 2 f ((x + t : ℝ) : ℂ)).re
  let h₂ : ℝ → ℝ := fun t ↦ (iteratedDeriv 3 f ((x + t : ℝ) : ℂ)).re
  have hf1 : DifferentiableOn ℂ (deriv f) U := by
    simpa only [iteratedDeriv_one] using differentiableOn_iteratedDeriv_of_isOpen hU hf 1
  have hf2 := differentiableOn_iteratedDeriv_of_isOpen hU hf 2
  have hf3 := differentiableOn_iteratedDeriv_of_isOpen hU hf 3
  have hd0 : ∀ t ∈ Icc (-H) H, HasDerivAt h (h₁ t) t := fun t ht ↦ by
    have hd_real := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x + t)
      (hasDerivAt_comp_ofReal hU hf1 (hseg t ht))
    change HasDerivAt (fun s : ℝ ↦ (deriv f (s : ℂ)).re)
      (deriv (deriv f) ((x + t : ℝ) : ℂ)).re (x + t) at hd_real
    rw [show deriv (deriv f) = iteratedDeriv 2 f by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      at hd_real
    exact (hd_real.comp t ((hasDerivAt_id t).const_add x)).congr_deriv (mul_one _)
  have hd1 : ∀ t ∈ Icc (-H) H, HasDerivAt h₁ (h₂ t) t := fun t ht ↦ by
    have hd_real := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x + t)
      (hasDerivAt_comp_ofReal hU hf2 (hseg t ht))
    change HasDerivAt (fun s : ℝ ↦ (iteratedDeriv 2 f (s : ℂ)).re)
      (deriv (iteratedDeriv 2 f) ((x + t : ℝ) : ℂ)).re (x + t) at hd_real
    rw [← iteratedDeriv_succ] at hd_real
    exact (hd_real.comp t ((hasDerivAt_id t).const_add x)).congr_deriv (mul_one _)
  have htη_mem : ∀ t ∈ Icc (0 : ℝ) 1, t * η ∈ Icc (-H) H := fun t ht ↦ by
    refine uIcc_subset_Icc ⟨by linarith, hH.le⟩ hη ?_
    rcases le_total 0 η with hη0 | hη0
    · rw [uIcc_of_le hη0]; exact ⟨mul_nonneg ht.1 hη0, mul_le_of_le_one_left hη0 ht.2⟩
    · rw [uIcc_of_ge hη0]
      exact ⟨by nlinarith [ht.1, ht.2], mul_nonpos_of_nonneg_of_nonpos ht.1 hη0⟩
  let G : ℝ → ℝ := fun t ↦ h (t * η) + (1 - t) * η * h₁ (t * η)
  have hG_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt G ((1 - t) * η ^ 2 * h₂ (t * η)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hlin : HasDerivAt (fun s : ℝ ↦ s * η) η t := by
      simpa using (hasDerivAt_id t).mul_const η
    have h1 := (hd0 (t * η) (htη_mem t ht)).comp t hlin
    have h2a := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const η
    have h2b := (hd1 (t * η) (htη_mem t ht)).comp t hlin
    exact (h1.add (h2a.mul h2b)).congr_deriv (by dsimp [Function.comp_apply]; ring)
  have hG_cont : ContinuousOn (fun t : ℝ ↦ (1 - t) * η ^ 2 * h₂ (t * η)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine (Continuous.continuousOn (by fun_prop)).mul (Complex.continuous_re.comp_continuousOn ?_)
    exact hf3.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun t ht ↦
      hseg (t * η) (htη_mem t ht)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG_cont.intervalIntegrable
  rw [show G 1 = (deriv f ((x + η : ℝ) : ℂ)).re by simp [G, h],
    show G 0 = (deriv f (x : ℂ)).re + η * (iteratedDeriv 2 f (x : ℂ)).re by simp [G, h, h₁]] at hftc
  rw [show (deriv f ((x + η : ℝ) : ℂ)).re - (deriv f (x : ℂ)).re -
      η * (iteratedDeriv 2 f (x : ℂ)).re = ∫ t in (0 : ℝ)..1, (1 - t) * η ^ 2 * h₂ (t * η)
    by linarith, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans <|
    (intervalIntegral.integral_mono_on zero_le_one hG_cont.intervalIntegrable.norm
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * η ^ 2 * M).intervalIntegrable 0 1)
      fun t ht ↦ ?_).trans_eq ?_
  · have hw : 0 ≤ (1 - t) * η ^ 2 := mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg η)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hM _ (htη_mem t ht))) hw
  · have hprim : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -((1 - s) ^ 2 / 2) * η ^ 2 * M) ((1 - t) * η ^ 2 * M) t :=
      fun t _ ↦ ((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 2).div_const 2
        |>.neg.mul_const (η ^ 2)).mul_const M)).congr_deriv (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * η ^ 2 * M).intervalIntegrable 0 1)]; ring

private lemma continuousOn_rect_quotient_ext {f : ℂ → ℂ} {U : Set ℂ} {x H Z : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hrect : ∀ η ∈ Icc (-H) H, ∀ τ ∈ Icc 0 Z, ((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I ∈ U) :
    ContinuousOn
      (Function.uncurry fun η τ : ℝ ↦
        ∫ s in (0 : ℝ)..1, (deriv f (((x + η : ℝ) : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)).re)
      (Icc (-H) H ×ˢ Icc 0 Z) := by
  have hf1 : DifferentiableOn ℂ (deriv f) U := by
    simpa only [iteratedDeriv_one] using differentiableOn_iteratedDeriv_of_isOpen hU hf 1
  have hG_cont : ContinuousOn
      (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) ↦
        (deriv f (((x + p.1 : ℝ) : ℂ) + ((s * p.2 : ℝ) : ℂ) * Complex.I)).re)
      ((Icc (-H) H ×ˢ Icc 0 Z) ×ˢ Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn <|
      hf1.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun p hp ↦
        hrect p.1.1 hp.1.1 (p.2 * p.1.2)
          ⟨mul_nonneg hp.2.1 hp.1.2.1, (mul_le_of_le_one_left hp.1.2.1 hp.2.2).trans hp.1.2.2⟩
  exact continuousOn_intervalIntegral_of_isCompact
    (isCompact_Icc.prod isCompact_Icc) zero_le_one hG_cont

private lemma continuousOn_rect_inner_integral {f : ℂ → ℂ} {U : Set ℂ} {x H Z : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hZ : 0 < Z)
    (hrect : ∀ η ∈ Icc (-H) H, ∀ τ ∈ Icc 0 Z, ((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I ∈ U)
    (hreal : ∀ η ∈ Icc (-H) H, (f ((x + η : ℝ) : ℂ)).im = 0) :
    ContinuousOn (fun η : ℝ ↦
      ∫ τ in (0 : ℝ)..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ) (Icc (-H) H) := by
  refine (continuousOn_intervalIntegral_of_isCompact isCompact_Icc hZ.le
    (continuousOn_rect_quotient_ext hU hf hrect)).congr fun η hη ↦ ?_
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
  rw [uIoc_of_le hZ.le] at hτ
  exact vertical_quotient_eq_integral hU hf hτ.1.ne'
    (fun s hs ↦ hrect η hη (s * τ)
      ⟨mul_nonneg hs.1 hτ.1.le, (mul_le_of_le_one_left hτ.1.le hs.2).trans hτ.2⟩) (hreal η hη)

/-! ### Symmetric CSIT existence, second-order remainder bound, and concrete witnesses -/

/-- Existence of the improper limit defining the symmetric CSIT: if `f` is analytic in a
neighborhood of `csitRect x H Z` (`0 < H`, `0 < Z`) and real-valued on `[x - H, x + H]`, then
$\lim_{\varepsilon \to 0^+} \mathrm{csitTrunc}_{H,Z}(f)(x, \varepsilon)$ exists and equals the
normalized iterated integral over $[-H, H] \times [0, Z]$. -/
theorem tendsto_csitTrunc {f : ℂ → ℂ} {x H Z : ℝ}
    (hf : AnalyticOnNhd ℂ f (csitRect x H Z)) (hH : 0 < H) (hZ : 0 < Z)
    (hreal : ∀ η ∈ Icc (-H) H, (f ((x + η : ℝ) : ℂ)).im = 0) :
    Tendsto (csitTrunc H Z f x) (𝓝[>] 0)
      (𝓝 ((1 / (2 * H * Z)) *
        ∫ η in (-H)..H, ∫ τ in (0 : ℝ)..Z,
          (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ)) := by
  obtain ⟨U, hU, hrectU, hfU⟩ := exists_isOpen_differentiableOn_of_analyticOnNhd hf
  have hrect : ∀ η ∈ Icc (-H) H, ∀ τ ∈ Icc 0 Z, ((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I ∈ U :=
    fun _ hη _ hτ ↦ hrectU (add_add_mul_I_mem_csitRect hη hτ)
  let Q : ℝ → ℝ → ℝ := fun η τ ↦
    ∫ s in (0 : ℝ)..1, (deriv f (((x + η : ℝ) : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)).re
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_rect_quotient_ext hU hfU hrect)
  have hab : -H ≤ H := by linarith
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ η in (-H)..H, ∫ τ in ε..Z,
        (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ)
      (𝓝[>] 0)
      (𝓝 (∫ η in (-H)..H, ∫ τ in (0 : ℝ)..Z,
        (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero' (g := fun ε : ℝ ↦ (max C 0) * |ε| * |H - (-H)|)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hZ] with ε ⟨hε0, hεZ⟩
      have hcont_full := continuousOn_rect_inner_integral hU hfU hZ hrect hreal
      have hnum : ContinuousOn (fun p : ℝ × ℝ ↦
          (f (((x + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)).im) (Icc (-H) H ×ˢ Icc ε Z) :=
        Complex.continuous_im.comp_continuousOn
          (hfU.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun p hp ↦
            hrect p.1 hp.1 p.2 ⟨hε0.le.trans hp.2.1, hp.2.2⟩)
      have hcont_eps := continuousOn_intervalIntegral_of_isCompact isCompact_Icc hεZ.le
        (F := fun η τ : ℝ ↦ (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ)
        (hnum.div continuousOn_snd fun p hp ↦ (hε0.trans_le hp.2.1).ne')
      have hi_full : IntervalIntegrable (fun η : ℝ ↦
          ∫ τ in (0 : ℝ)..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ)
          volume (-H) H := by
        rw [← uIcc_of_le hab] at hcont_full; exact hcont_full.intervalIntegrable
      have hi_eps : IntervalIntegrable (fun η : ℝ ↦
          ∫ τ in ε..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ)
          volume (-H) H := by
        rw [← uIcc_of_le hab] at hcont_eps; exact hcont_eps.intervalIntegrable
      rw [← intervalIntegral.integral_sub hi_eps hi_full]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun η hη ↦ ?_
      rw [uIoc_of_le hab] at hη
      have hη' : η ∈ Icc (-H) H := ⟨hη.1.le, hη.2⟩
      have hcont_q := continuousOn_vertical_quotient_ext hU hfU (hrect η hη')
      have hint_q : IntervalIntegrable (Q η) volume 0 Z := by
        rw [← uIcc_of_le hZ.le] at hcont_q; exact hcont_q.intervalIntegrable
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_q.mono_set (by
          rw [uIcc_of_le hε0.le, uIcc_of_le hZ.le]; exact Icc_subset_Icc_right hεZ.le))
        (hint_q.mono_set (by
          rw [uIcc_of_le hεZ.le, uIcc_of_le hZ.le]; exact Icc_subset_Icc_left hε0.le))
      have hq_eq : ∀ τ ∈ Ioc 0 Z,
          Q η τ = (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ := fun τ hτ ↦
        (vertical_quotient_eq_integral hU hfU hτ.1.ne'
          (fun s hs ↦ hrect η hη' (s * τ)
            ⟨mul_nonneg hs.1 hτ.1.le, (mul_le_of_le_one_left hτ.1.le hs.2).trans hτ.2⟩)
          (hreal η hη')).symm
      have heq0Z : ∫ τ in (0 : ℝ)..Z, Q η τ =
          ∫ τ in (0 : ℝ)..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
          rw [uIoc_of_le hZ.le] at hτ; exact hq_eq τ hτ)
      have heqεZ : ∫ τ in ε..Z, Q η τ =
          ∫ τ in ε..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [uIcc_of_le hεZ.le] at hτ; exact hq_eq τ ⟨hε0.trans_le hτ.1, hτ.2⟩
      rw [show (∫ τ in ε..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ) -
          (∫ τ in (0 : ℝ)..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ) =
          -(∫ τ in (0 : ℝ)..ε, Q η τ) by linarith, norm_neg]
      simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := ε) (C := max C 0) fun τ hτ ↦ by
          rw [uIoc_of_le hε0.le] at hτ
          exact (hC (η, τ) ⟨hη', ⟨hτ.1.le, hτ.2.trans hεZ.le⟩⟩).trans (le_max_left C 0)
    · have hc : Continuous (fun ε : ℝ ↦ (max C 0) * |ε| * |H - (-H)|) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact (hlim.const_mul (1 / (2 * H * Z))).congr fun ε ↦ (csitTrunc_def H Z f x ε).symm

/-- Uniform second-order remainder bound for the symmetric CSIT: if `f` is analytic in a
neighborhood of `csitRect x H Z` (`0 < H`, `0 < Z`), real-valued on `[x - H, x + H]`, and
satisfies `‖f^{(3)}(z)‖ ≤ M` on `csitRect x H Z`, then
$$|(\mathcal{C}_{H,Z} f)(x) - \mathrm{Re}\,f'(x)| \le \frac{M}{6} H^2 + \frac{M}{18} Z^2.$$ -/
theorem abs_csit_sub_deriv_le {f : ℂ → ℂ} {x H Z M : ℝ}
    (hf : AnalyticOnNhd ℂ f (csitRect x H Z)) (hH : 0 < H) (hZ : 0 < Z)
    (hreal : ∀ η ∈ Icc (-H) H, (f ((x + η : ℝ) : ℂ)).im = 0)
    (hM : ∀ z ∈ csitRect x H Z, ‖iteratedDeriv 3 f z‖ ≤ M) :
    |csit H Z f x - (deriv f (x : ℂ)).re| ≤ (M / 6) * H ^ 2 + (M / 18) * Z ^ 2 := by
  rw [csit_def, (tendsto_csitTrunc hf hH hZ hreal).limUnder_eq]
  obtain ⟨U, hU, hrectU, hfU⟩ := exists_isOpen_differentiableOn_of_analyticOnNhd hf
  have hrect : ∀ η ∈ Icc (-H) H, ∀ τ ∈ Icc 0 Z, ((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I ∈ U :=
    fun _ hη _ hτ ↦ hrectU (add_add_mul_I_mem_csitRect hη hτ)
  have h2_im : ∀ η ∈ Icc (-H) H, (iteratedDeriv 2 f ((x + η : ℝ) : ℂ)).im = 0 := fun η hη ↦
    im_iteratedDeriv_ofReal_eq_zero hU hfU (by linarith : x - H < x + H)
      (fun t ht ↦ hrectU (mem_csitRect_iff.mpr
        ⟨by simpa using ht.1, by simpa using ht.2, by simp, by simpa using hZ.le⟩))
      (fun t ht ↦ by
        simpa [add_sub_cancel] using hreal (t - x) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      2 (x + η) ⟨by linarith [hη.1], by linarith [hη.2]⟩
  let V : ℝ → ℝ := fun η ↦
    (1 / Z) * ∫ τ in (0 : ℝ)..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ
  let D : ℝ → ℝ := fun η ↦ (deriv f ((x + η : ℝ) : ℂ)).re
  have hV_cont : ContinuousOn V (Icc (-H) H) :=
    continuousOn_const.mul (continuousOn_rect_inner_integral hU hfU hZ hrect hreal)
  have hf1 : DifferentiableOn ℂ (deriv f) U := by
    simpa only [iteratedDeriv_one] using differentiableOn_iteratedDeriv_of_isOpen hU hfU 1
  have hD_cont : ContinuousOn D (Icc (-H) H) :=
    Complex.continuous_re.comp_continuousOn <| hf1.continuousOn.comp
      (Continuous.continuousOn (by fun_prop)) fun η hη ↦ by simpa using hrect η hη 0 ⟨le_rfl, hZ.le⟩
  have hV_int : IntervalIntegrable V volume (-H) H := by
    rw [← uIcc_of_le (by linarith : -H ≤ H)] at hV_cont; exact hV_cont.intervalIntegrable
  have hD_int : IntervalIntegrable D volume (-H) H := by
    rw [← uIcc_of_le (by linarith : -H ≤ H)] at hD_cont; exact hD_cont.intervalIntegrable
  have hlin_int : IntervalIntegrable (fun η ↦ η * (iteratedDeriv 2 f (x : ℂ)).re) volume (-H) H :=
    (continuous_id.mul continuous_const).intervalIntegrable (-H) H
  have hrewrite : (1 / (2 * H * Z)) * (∫ η in (-H)..H, ∫ τ in (0 : ℝ)..Z,
        (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ) - (deriv f (x : ℂ)).re =
      (1 / (2 * H)) * (∫ η in (-H)..H, (V η - D η)) + (1 / (2 * H)) * (∫ η in (-H)..H,
        (D η - (deriv f (x : ℂ)).re - η * (iteratedDeriv 2 f (x : ℂ)).re)) := by
    have hV_eq : (1 / (2 * H * Z)) * (∫ η in (-H)..H, ∫ τ in (0 : ℝ)..Z,
          (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ) =
        (1 / (2 * H)) * ∫ η in (-H)..H, V η := by
      simp only [V, intervalIntegral.integral_const_mul]
      set I := ∫ η in (-H)..H, ∫ τ in (0 : ℝ)..Z,
        (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ
      field_simp [hH.ne', hZ.ne']
    have hodd : ∫ η in (-H)..H, η * (iteratedDeriv 2 f (x : ℂ)).re = 0 := by
      rw [intervalIntegral.integral_mul_const, integral_id]; ring
    have hconst : ∫ _ in (-H)..H, (deriv f (x : ℂ)).re = 2 * H * (deriv f (x : ℂ)).re := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hV_eq, intervalIntegral.integral_sub hV_int hD_int,
      intervalIntegral.integral_sub (hD_int.sub intervalIntegrable_const) hlin_int,
      intervalIntegral.integral_sub hD_int intervalIntegrable_const, hodd, hconst]
    set IV := ∫ η in (-H)..H, V η; set ID := ∫ η in (-H)..H, D η; field_simp [hH.ne']; ring
  rw [hrewrite]
  have hterm1 : |(1 / (2 * H)) * ∫ η in (-H)..H, (V η - D η)| ≤ (M / 18) * Z ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * H)), ← Real.norm_eq_abs]
    have hbd : ‖∫ η in (-H)..H, (V η - D η)‖ ≤ ((M / 18) * Z ^ 2) * |H - (-H)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun η hη ↦ by
        rw [uIoc_of_le (by linarith : -H ≤ H)] at hη
        have hη' : η ∈ Icc (-H) H := ⟨hη.1.le, hη.2⟩
        simpa [V, D, Real.norm_eq_abs] using vertical_integral_bound hU hfU hZ (hrect η hη')
          (hreal η hη') (h2_im η hη') fun _ hτ ↦ hM _ (add_add_mul_I_mem_csitRect hη' hτ)
    rw [show H - (-H) = 2 * H by ring, abs_of_pos (by positivity : (0 : ℝ) < 2 * H)] at hbd
    exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by field_simp [hH.ne'])
  have hterm2 : |(1 / (2 * H)) * ∫ η in (-H)..H,
      (D η - (deriv f (x : ℂ)).re - η * (iteratedDeriv 2 f (x : ℂ)).re)| ≤ (M / 6) * H ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * H)), ← Real.norm_eq_abs]
    have hbd : ‖∫ η in (-H)..H,
        (D η - (deriv f (x : ℂ)).re - η * (iteratedDeriv 2 f (x : ℂ)).re)‖ ≤ (M / 3) * H ^ 3 :=
      (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans <|
        (intervalIntegral.integral_mono_on (by linarith)
          ((hD_int.sub intervalIntegrable_const).sub hlin_int).norm
          ((by fun_prop : Continuous fun η : ℝ ↦ (M / 2) * η ^ 2).intervalIntegrable (-H) H)
          fun η hη ↦ by
            simpa [D, Real.norm_eq_abs] using horizontal_taylor_bound hU hfU hH
              (fun t ht ↦ by simpa using hrect t ht 0 ⟨le_rfl, hZ.le⟩)
              (fun t ht ↦ by
                have hm := add_add_mul_I_mem_csitRect (x := x) (H := H) (Z := Z) ht ⟨le_rfl, hZ.le⟩
                simpa using hM _ hm) hη).trans_eq
          (by rw [intervalIntegral.integral_const_mul, integral_pow]; ring)
    exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by field_simp [hH.ne']; ring)
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (add_comm _ _))

/-- Sharpness witness for the symmetric CSIT remainder bound: for $f(z) = z^3$ (where
$f^{(3)} \equiv 6$), $(\mathcal{C}_{H,Z} f)(x) = 3 x^2 + H^2 - \frac{1}{3} Z^2$, attaining both
coefficients $\frac{M}{6} = 1$ and $\frac{M}{18} = \frac{1}{3}$ separately as $Z \to 0$ or
$H \to 0$. -/
theorem csit_cube {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) (x : ℝ) :
    csit H Z (fun z : ℂ ↦ z ^ 3) x = 3 * x ^ 2 + H ^ 2 - Z ^ 2 / 3 := by
  have hf : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ 3) (csitRect x H Z) :=
    analyticOnNhd_of_differentiable (differentiable_pow 3) _
  rw [csit_def, (tendsto_csitTrunc hf hH hZ (fun _ _ ↦ by norm_cast)).limUnder_eq]
  have hinner : ∀ η : ℝ,
      ∫ τ in (0 : ℝ)..Z, ((((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 3).im / τ =
        3 * (x + η) ^ 2 * Z - Z ^ 3 / 3 := fun η ↦ by
    have hcongr : ∫ τ in (0 : ℝ)..Z, ((((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 3).im / τ =
        ∫ τ in (0 : ℝ)..Z, (3 * (x + η) ^ 2 - τ ^ 2) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
        rw [uIoc_of_le hZ.le] at hτ
        have hpow : ((((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 3).im =
            3 * (x + η) ^ 2 * τ - τ ^ 3 := by simp [pow_three, Complex.mul_im, Complex.mul_re]; ring
        rw [hpow]; field_simp [hτ.1.ne'])
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_pow 2).intervalIntegrable 0 Z),
      intervalIntegral.integral_const, integral_pow]
    simp only [smul_eq_mul, zero_pow (by norm_num : 2 + 1 ≠ 0), sub_zero]; ring
  simp_rw [hinner]
  have hprim : ∀ η ∈ uIcc (-H) H,
      HasDerivAt (fun t : ℝ ↦ (x + t) ^ 3 * Z - t * (Z ^ 3 / 3))
        (3 * (x + η) ^ 2 * Z - Z ^ 3 / 3) η := fun η _ ↦
    (((((hasDerivAt_id η).const_add x).pow 3).mul_const Z).sub
      ((hasDerivAt_id η).mul_const (Z ^ 3 / 3))).congr_deriv (by dsimp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    ((by fun_prop : Continuous fun η : ℝ ↦ 3 * (x + η) ^ 2 * Z - Z ^ 3 / 3).intervalIntegrable
      (-H) H)]
  field_simp [hH.ne', hZ.ne']; ring

/-- Transcendental specialization of `abs_csit_sub_deriv_le` to `Complex.sin` on
`csitRect x H Z` (`0 < H`, `0 < Z`), where $\|(\sin)^{(3)}(z)\| = \|-\cos z\| \le \cosh Z$:
$$|(\mathcal{C}_{H,Z} \sin)(x) - \cos x| \le \frac{\cosh Z}{6} H^2 + \frac{\cosh Z}{18} Z^2.$$ -/
theorem abs_csit_sin_sub_cos_le {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) (x : ℝ) :
    |csit H Z Complex.sin x - Real.cos x| ≤
      (Real.cosh Z / 6) * H ^ 2 + (Real.cosh Z / 18) * Z ^ 2 := by
  have hf : AnalyticOnNhd ℂ Complex.sin (csitRect x H Z) :=
    analyticOnNhd_of_differentiable Complex.differentiable_sin _
  have h3 : iteratedDeriv 3 Complex.sin = fun z ↦ -Complex.cos z := by
    ext z; rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, show (2 : ℕ) = 1 + 1 from rfl,
      iteratedDeriv_succ, iteratedDeriv_one, Complex.deriv_sin, Complex.deriv_cos']
    exact (Complex.hasStrictDerivAt_sin z).hasDerivAt.neg.deriv
  have hM : ∀ z ∈ csitRect x H Z, ‖iteratedDeriv 3 Complex.sin z‖ ≤ Real.cosh Z := fun z hz ↦ by
    rw [mem_csitRect_iff] at hz; rw [h3, norm_neg]
    have h1 : 2 * ‖Complex.cos z‖ ≤
        ‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖ := by
      rw [show 2 * ‖Complex.cos z‖ = ‖(2 : ℂ) * Complex.cos z‖ by rw [norm_mul, Complex.norm_ofNat],
        Complex.two_cos]
      exact norm_add_le _ _
    have h2 : ‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖ =
        2 * Real.cosh z.im := by simp [Complex.norm_exp, Real.cosh_eq]; ring
    have hcosh : Real.cosh z.im ≤ Real.cosh Z :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hz.2.2.1, abs_of_nonneg hZ.le]; exact hz.2.2.2)
    linarith
  have hderiv : (deriv Complex.sin (x : ℂ)).re = Real.cos x := by
    rw [Complex.deriv_sin, Complex.cos_ofReal_re]
  simpa only [hderiv] using
    abs_csit_sub_deriv_le hf hH hZ (fun η _ ↦ Complex.sin_ofReal_im (x + η)) hM

/-! ### Real-CSIT operator properties: linearity, translation invariance, and boundedness -/

/-- Additivity of the symmetric CSIT on functions analytic in a neighborhood of `csitRect x H Z`
(`0 < H`, `0 < Z`) that are real-valued on `[x - H, x + H]`. -/
theorem csit_add {f g : ℂ → ℂ} {x H Z : ℝ}
    (hf : AnalyticOnNhd ℂ f (csitRect x H Z)) (hg : AnalyticOnNhd ℂ g (csitRect x H Z))
    (hH : 0 < H) (hZ : 0 < Z)
    (hf_real : ∀ η ∈ Icc (-H) H, (f ((x + η : ℝ) : ℂ)).im = 0)
    (hg_real : ∀ η ∈ Icc (-H) H, (g ((x + η : ℝ) : ℂ)).im = 0) :
    csit H Z (fun z ↦ f z + g z) x = csit H Z f x + csit H Z g x := by
  have hfg : AnalyticOnNhd ℂ (fun z ↦ f z + g z) (csitRect x H Z) := hf.add hg
  have hfg_real : ∀ η ∈ Icc (-H) H, ((fun z ↦ f z + g z) ((x + η : ℝ) : ℂ)).im = 0 :=
    fun η hη ↦ by simp only [Complex.add_im, hf_real η hη, hg_real η hη, add_zero]
  rw [csit_def, csit_def, csit_def, (tendsto_csitTrunc hf hH hZ hf_real).limUnder_eq,
    (tendsto_csitTrunc hg hH hZ hg_real).limUnder_eq,
    (tendsto_csitTrunc hfg hH hZ hfg_real).limUnder_eq]
  obtain ⟨Uf, hUf, hrectUf, hfU⟩ := exists_isOpen_differentiableOn_of_analyticOnNhd hf
  obtain ⟨Ug, hUg, hrectUg, hgU⟩ := exists_isOpen_differentiableOn_of_analyticOnNhd hg
  have hrectf : ∀ η ∈ Icc (-H) H, ∀ τ ∈ Icc 0 Z, ((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I ∈ Uf :=
    fun _ hη _ hτ ↦ hrectUf (add_add_mul_I_mem_csitRect hη hτ)
  have hrectg : ∀ η ∈ Icc (-H) H, ∀ τ ∈ Icc 0 Z, ((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I ∈ Ug :=
    fun _ hη _ hτ ↦ hrectUg (add_add_mul_I_mem_csitRect hη hτ)
  have hcf := continuousOn_rect_inner_integral hUf hfU hZ hrectf hf_real
  have hcg := continuousOn_rect_inner_integral hUg hgU hZ hrectg hg_real
  have hif : IntervalIntegrable (fun η : ℝ ↦
      ∫ τ in (0 : ℝ)..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ) volume (-H) H := by
    rw [← uIcc_of_le (by linarith : -H ≤ H)] at hcf; exact hcf.intervalIntegrable
  have hig : IntervalIntegrable (fun η : ℝ ↦
      ∫ τ in (0 : ℝ)..Z, (g (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ) volume (-H) H := by
    rw [← uIcc_of_le (by linarith : -H ≤ H)] at hcg; exact hcg.intervalIntegrable
  rw [← mul_add, ← intervalIntegral.integral_add hif hig]; congr 1
  refine intervalIntegral.integral_congr fun η hη ↦ ?_
  rw [uIcc_of_le (by linarith : -H ≤ H)] at hη
  have hint_vert : ∀ (h : ℂ → ℂ) (W : Set ℂ), IsOpen W → DifferentiableOn ℂ h W →
      (∀ τ ∈ Icc 0 Z, ((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I ∈ W) → (h ((x + η : ℝ) : ℂ)).im = 0 →
      IntervalIntegrable
        (fun τ : ℝ ↦ (h (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ) volume 0 Z := by
    intro h W hW hhW hsegW h0W
    have hc := continuousOn_vertical_quotient_ext hW hhW hsegW
    rw [← uIcc_of_le hZ.le] at hc
    refine hc.intervalIntegrable.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact Eventually.of_forall fun τ hτ ↦ by
      rw [uIoc_of_le hZ.le] at hτ
      exact (vertical_quotient_eq_integral hW hhW hτ.1.ne'
        (fun s hs ↦ hsegW (s * τ)
          ⟨mul_nonneg hs.1 hτ.1.le, (mul_le_of_le_one_left hτ.1.le hs.2).trans hτ.2⟩) h0W).symm
  rw [← intervalIntegral.integral_add (hint_vert f Uf hUf hfU (hrectf η hη) (hf_real η hη))
    (hint_vert g Ug hUg hgU (hrectg η hη) (hg_real η hη))]
  exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [Complex.add_im, add_div]

/-- Real scalar homogeneity of the symmetric CSIT: for every `α : ℝ`,
`csit H Z (fun z ↦ (α : ℂ) * f z) x = α * csit H Z f x`. -/
theorem csit_smul_real {f : ℂ → ℂ} {x H Z : ℝ} (α : ℝ)
    (hf : AnalyticOnNhd ℂ f (csitRect x H Z)) (hH : 0 < H) (hZ : 0 < Z)
    (hf_real : ∀ η ∈ Icc (-H) H, (f ((x + η : ℝ) : ℂ)).im = 0) :
    csit H Z (fun z ↦ (α : ℂ) * f z) x = α * csit H Z f x := by
  have hαf : AnalyticOnNhd ℂ (fun z ↦ (α : ℂ) * f z) (csitRect x H Z) := analyticOnNhd_const.mul hf
  have hαf_real : ∀ η ∈ Icc (-H) H, ((α : ℂ) * f ((x + η : ℝ) : ℂ)).im = 0 := fun η hη ↦ by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      hf_real η hη, mul_zero]
  rw [csit_def, csit_def, (tendsto_csitTrunc hf hH hZ hf_real).limUnder_eq,
    (tendsto_csitTrunc hαf hH hZ hαf_real).limUnder_eq]
  have hstep : ∀ η : ℝ,
      ∫ τ in (0 : ℝ)..Z, ((α : ℂ) * f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ =
        α * ∫ τ in (0 : ℝ)..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ := fun η ↦ by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by simp [mul_div_assoc]
  simp_rw [hstep, intervalIntegral.integral_const_mul]; ring

/-- $\mathbb{R}$-linear combination law for the symmetric CSIT on functions analytic in a
neighborhood of `csitRect x H Z` (`0 < H`, `0 < Z`) that are real-valued on `[x - H, x + H]`. -/
theorem csit_linear_combination {f g : ℂ → ℂ} {x H Z : ℝ} (α β : ℝ)
    (hf : AnalyticOnNhd ℂ f (csitRect x H Z)) (hg : AnalyticOnNhd ℂ g (csitRect x H Z))
    (hH : 0 < H) (hZ : 0 < Z)
    (hf_real : ∀ η ∈ Icc (-H) H, (f ((x + η : ℝ) : ℂ)).im = 0)
    (hg_real : ∀ η ∈ Icc (-H) H, (g ((x + η : ℝ) : ℂ)).im = 0) :
    csit H Z (fun z ↦ (α : ℂ) * f z + (β : ℂ) * g z) x =
      α * csit H Z f x + β * csit H Z g x := by
  have hα_real : ∀ η ∈ Icc (-H) H, ((α : ℂ) * f ((x + η : ℝ) : ℂ)).im = 0 := fun η hη ↦ by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      hf_real η hη, mul_zero]
  have hβ_real : ∀ η ∈ Icc (-H) H, ((β : ℂ) * g ((x + η : ℝ) : ℂ)).im = 0 := fun η hη ↦ by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      hg_real η hη, mul_zero]
  rw [csit_add (analyticOnNhd_const.mul hf) (analyticOnNhd_const.mul hg) hH hZ hα_real hβ_real,
    csit_smul_real α hf hH hZ hf_real, csit_smul_real β hg hH hZ hg_real]

/-- Unconditional translation invariance of the truncated symmetric CSIT `csitTrunc`. -/
theorem csitTrunc_translate (H Z : ℝ) (f : ℂ → ℂ) (x x₀ ε : ℝ) :
    csitTrunc H Z (fun z ↦ f (z - (x₀ : ℂ))) x ε = csitTrunc H Z f (x - x₀) ε := by
  rw [csitTrunc_def, csitTrunc_def]; congr 1
  refine intervalIntegral.integral_congr fun η _ ↦ intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [show ((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I - (x₀ : ℂ) =
      ((x - x₀ + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I by push_cast; ring]

/-- Unconditional translation invariance of the symmetric CSIT:
`csit H Z (fun z ↦ f (z - x₀)) x = csit H Z f (x - x₀)`. -/
theorem csit_translate (H Z : ℝ) (f : ℂ → ℂ) (x x₀ : ℝ) :
    csit H Z (fun z ↦ f (z - (x₀ : ℂ))) x = csit H Z f (x - x₀) := by
  rw [csit_def, csit_def]; congr 1; funext ε; exact csitTrunc_translate H Z f x x₀ ε

/-- Pointwise boundedness of the symmetric CSIT: if `f` is analytic in a neighborhood of
`csitRect x H Z` (`0 < H`, `0 < Z`), real-valued on `[x - H, x + H]`, and satisfies
`‖deriv f x‖ ≤ A` and `‖f^{(3)}(z)‖ ≤ M` on `csitRect x H Z`, then
$|(\mathcal{C}_{H,Z} f)(x)| \le A + \frac{M}{6} H^2 + \frac{M}{18} Z^2$. -/
theorem abs_csit_le {f : ℂ → ℂ} {x H Z A M : ℝ}
    (hf : AnalyticOnNhd ℂ f (csitRect x H Z)) (hH : 0 < H) (hZ : 0 < Z)
    (hreal : ∀ η ∈ Icc (-H) H, (f ((x + η : ℝ) : ℂ)).im = 0)
    (hA : ‖deriv f (x : ℂ)‖ ≤ A)
    (hM : ∀ z ∈ csitRect x H Z, ‖iteratedDeriv 3 f z‖ ≤ M) :
    |csit H Z f x| ≤ A + (M / 6) * H ^ 2 + (M / 18) * Z ^ 2 := by
  have herr := abs_csit_sub_deriv_le hf hH hZ hreal hM
  have h1 : |(deriv f (x : ℂ)).re| ≤ A := (Complex.abs_re_le_norm _).trans hA
  have htri := abs_add_le (csit H Z f x - (deriv f (x : ℂ)).re) (deriv f (x : ℂ)).re
  rw [sub_add_cancel] at htri
  linarith

/-- Uniform $L^\infty(\mathbb{R})$ bound for the symmetric CSIT across all `x : ℝ` when `f` is
analytic in a neighborhood of the strip $\{z \in \mathbb{C} : 0 \le \mathrm{Im}\,z \le Z\}$
(`0 < H`, `0 < Z`), real-valued on $\mathbb{R}$, and satisfies `‖deriv f y‖ ≤ A` on $\mathbb{R}$
and `‖f^{(3)}(z)‖ ≤ M` on the strip. -/
theorem abs_csit_le_of_strip {f : ℂ → ℂ} {H Z A M : ℝ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 ≤ z.im ∧ z.im ≤ Z})
    (hH : 0 < H) (hZ : 0 < Z)
    (hreal : ∀ y : ℝ, (f (y : ℂ)).im = 0)
    (hA : ∀ y : ℝ, ‖deriv f (y : ℂ)‖ ≤ A)
    (hM : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ Z → ‖iteratedDeriv 3 f z‖ ≤ M)
    (x : ℝ) :
    |csit H Z f x| ≤ A + (M / 6) * H ^ 2 + (M / 18) * Z ^ 2 := by
  have hsub : csitRect x H Z ⊆ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ Z} := fun _ hz ↦
    ⟨(mem_csitRect_iff.mp hz).2.2.1, (mem_csitRect_iff.mp hz).2.2.2⟩
  exact abs_csit_le (hf.mono hsub) hH hZ (fun η _ ↦ hreal (x + η)) (hA x)
    fun z hz ↦ hM z (mem_csitRect_iff.mp hz).2.2.1 (mem_csitRect_iff.mp hz).2.2.2

end Papers.arxiv_2512_09459
