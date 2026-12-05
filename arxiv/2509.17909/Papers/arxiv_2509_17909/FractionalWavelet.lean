module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snježana Maksimović, "Asymptotic results
   for the distributional fractional Stockwell and fractional wavelet transforms",
   arXiv:2509.17909v1, https://arxiv.org/abs/2509.17909. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_17909/README.md.
-/

public import Papers.arxiv_2509_17909.FractionalFourier

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Fractional Wavelet Transform on `𝓢(ℝ, ℂ)` and Reconstruction

This module formalizes the classical and Schwartz-space fractional wavelet transform identities in
Section 4.1 (*Continuity theorems for the FRWT of distributions*) of Snježana Maksimović,
*Asymptotic results for the distributional fractional Stockwell and fractional wavelet transforms*
(`arXiv:2509.17909v1`) under standard Lean axioms, together with the repairs documented in
`README.md#formalization-notes`. Continuity and duality theorems on `chirpLizorkinSubmodule`,
`schwartzYSubmodule`, and `schwartzYPlusSubmodule` (Theorems 4.1–4.4) live in
`Papers/arxiv_2509_17909/FractionalWaveletDuality.lean`.

## Main declarations

* `frwtFun_eq_frft_integral`: repaired eq. (4.1) (`\eqref{talasic1}`), expressing `W_g^α f` in
  terms of `frftCLM α` and `star (fourierSymmCLM g (frftCsc α * t * ξ))`.
* `conjSchwartz_mem_lizorkinSubmodule`,
  `mem_lizorkinSubmodule_iff_fourierSymmCLM_mem_psiSubmodule`, `fourierSymm_conjSchwartz`,
  `waveletAdmissibilityConst_conjSchwartz`, `integrable_norm_fourierSymm_sq_div`,
  `waveletAdmissibilityConst_pos`: Lizorkin admissibility positivity and conjugation invariance.
* `frwtFullFun`, `frwtFullSynthFun`, `frwtHalfSynthRepairedFun`,
  `frwtFullFun_eq_fourier_integral`, `frwtFullFun_eq_frft_integral`: full-plane and repaired
  half-plane FRWT operators and Fourier representations.
* `frwtFull_reconstruction_schwartz`, `frwt_reconstruction_schwartz_of_even_fourierNorm`:
  repaired wavelet reconstruction on `𝓢(ℝ, ℂ)`.

## Source correspondence

* `Asymptotic_results_FRST_and_FRWT.tex` (`arXiv:2509.17909v1`),
  Section 4.1 (`\eqref{talasic1}`, `\eqref{reconstructionfw}`, lines 331–353).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2509_17909/Errata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform NNReal Pointwise RealInnerProductSpace SchwartzMap
  Topology

/-! ### 1. Repaired Eq. (4.1), Admissibility Positivity, and Full-Plane FRWT -/

theorem conjSchwartz_mem_lizorkinSubmodule {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    conjSchwartz g ∈ SchwartzMap.lizorkinSubmodule ℝ := by
  rw [SchwartzMap.mem_lizorkinSubmodule_iff] at hg ⊢
  intro n v
  have heq : (fun x : ℝ ↦ (∏ i, (⟪x, v i⟫ : ℂ)) * conjSchwartz g x) =
      fun x : ℝ ↦ (starRingEnd ℂ) ((∏ i, (⟪x, v i⟫ : ℂ)) * g x) :=
    funext fun x ↦ by simp [RCLike.inner_apply, conj_trivial]
  rw [heq, integral_conj, hg n v, map_zero]

theorem mem_lizorkinSubmodule_iff_fourierSymmCLM_mem_psiSubmodule {g : 𝓢(ℝ, ℂ)} :
    g ∈ SchwartzMap.lizorkinSubmodule ℝ ↔ fourierSymmCLM g ∈ SchwartzMap.psiSubmodule ℝ := by
  rw [SchwartzMap.mem_lizorkinSubmodule_iff_fourierPhysCLM_mem_psiSubmodule]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  have hcoe : fourierSymmCLM g = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) •
      SchwartzMap.fourierPhysCLM ℝ ℂ g := by
    ext ξ
    rw [fourierSymmCLM_apply, fourierSymm_def, smul_apply, smul_eq_mul,
      SchwartzMap.fourierPhysCLM_apply_eq_integral]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm (g x)]
    congr 2
    push_cast
    ring
  rw [hcoe]
  refine ⟨fun h ↦ (SchwartzMap.psiSubmodule ℝ).smul_mem _ h, fun h ↦ ?_⟩
  have h1 := (SchwartzMap.psiSubmodule ℝ).smul_mem (Real.sqrt (2 * Real.pi) : ℂ) h
  rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hs,
    Complex.ofReal_one, one_smul] at h1
  exact h1

theorem fourierSymm_conjSchwartz (g : 𝓢(ℝ, ℂ)) (w : ℝ) :
    fourierSymm (conjSchwartz g) w = star (fourierSymm g (-w)) := by
  rw [fourierSymm_def, fourierSymm_def, star_mul, Complex.star_def, ← Complex.ofReal_inv,
    Complex.conj_ofReal, ← integral_conj (f := fun x : ℝ ↦
      g x * Complex.exp (-Complex.I * (x : ℂ) * ((-w : ℝ) : ℂ))), mul_comm]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [conjSchwartz_apply, Complex.star_def, map_mul, ← Complex.exp_conj,
    map_neg, Complex.conj_I, Complex.conj_ofReal]
  congr 2
  push_cast
  ring

theorem waveletAdmissibilityConst_conjSchwartz (g : 𝓢(ℝ, ℂ)) :
    waveletAdmissibilityConst (conjSchwartz g) = waveletAdmissibilityConst g := by
  rw [waveletAdmissibilityConst_def, waveletAdmissibilityConst_def]
  have h1 : (fun w : ℝ ↦ ‖fourierSymm (conjSchwartz g) w‖ ^ 2 / |w|) =
      fun w : ℝ ↦ ‖fourierSymm g (-w)‖ ^ 2 / |-w| := by
    ext w
    rw [fourierSymm_conjSchwartz, norm_star, abs_neg]
  rw [h1]
  exact integral_neg_eq_self (fun w : ℝ ↦ ‖fourierSymm g w‖ ^ 2 / |w|) volume

theorem integrable_norm_fourierSymm_sq_div {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    Integrable (fun w : ℝ ↦ ‖fourierSymm g w‖ ^ 2 / |w|) := by
  let ψ : 𝓢(ℝ, ℂ) := fourierSymmCLM g
  have hψ : ψ ∈ SchwartzMap.psiSubmodule ℝ :=
    mem_lizorkinSubmodule_iff_fourierSymmCLM_mem_psiSubmodule.mp hg
  let C₁ : ℝ := SchwartzMap.seminorm ℂ 0 1 ψ
  have hC₁ : ∀ w : ℝ, ‖ψ w‖ ≤ C₁ * |w| := fun w ↦ by
    have hmvt := (convex_Icc (min w 0) (max w 0)).norm_image_sub_le_of_norm_fderiv_le
      (C := C₁) (fun u _ ↦ ψ.differentiableAt)
      (fun u _ ↦ by
        rw [← norm_deriv_eq_norm_fderiv, ← iteratedDeriv_one]
        simpa [C₁] using ψ.le_seminorm' ℂ 0 1 u)
      ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
    simpa [SchwartzMap.apply_zero_of_mem_psiSubmodule hψ, Real.norm_eq_abs] using hmvt
  let C₂ : ℝ := 2 * (Finset.Iic (1, 0)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) ψ
  have hC₂0 : 0 ≤ C₂ := mul_nonneg zero_le_two (apply_nonneg _ _)
  have hC₂ : ∀ w : ℝ, (1 + |w|) * ‖ψ w‖ ≤ C₂ := fun w ↦ by
    simpa [C₂] using ψ.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (1, 0)) le_rfl le_rfl w
  have hint_dom : Integrable (fun w : ℝ ↦ (2 * C₁ ^ 2 + C₂ ^ 2) * (1 + w ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  have hae : AEStronglyMeasurable (fun w : ℝ ↦ ‖fourierSymm g w‖ ^ 2 / |w|) volume := by
    rw [show (fun w : ℝ ↦ ‖fourierSymm g w‖ ^ 2 / |w|) = fun w : ℝ ↦ ‖ψ w‖ ^ 2 / |w| from
      funext fun w ↦ by simp [ψ]]
    exact ((ψ.continuous.norm.pow 2).measurable.div
      continuous_abs.measurable).aestronglyMeasurable
  refine hint_dom.mono' hae (.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (abs_nonneg w)),
    show ‖fourierSymm g w‖ = ‖ψ w‖ from by simp [ψ]]
  by_cases hw0 : w = 0
  · subst hw0; simp only [abs_zero, div_zero]; positivity
  have hw_pos : 0 < |w| := abs_pos.mpr hw0
  by_cases hw1 : |w| ≤ 1
  · have hdiv : ‖ψ w‖ ^ 2 / |w| ≤ C₁ ^ 2 * |w| :=
      ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC₁ w) 2)
        hw_pos.le)).trans_eq (by rw [mul_pow]; field_simp [hw_pos.ne'])
    have hinv : (1 : ℝ) ≤ 2 * (1 + w ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      have hw2 : w ^ 2 ≤ 1 := by rw [← sq_abs w]; nlinarith [abs_nonneg w]
      linarith
    calc ‖ψ w‖ ^ 2 / |w| ≤ C₁ ^ 2 * |w| := hdiv
      _ ≤ C₁ ^ 2 * (2 * (1 + w ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (hw1.trans hinv) (sq_nonneg C₁)
      _ ≤ (2 * C₁ ^ 2 + C₂ ^ 2) * (1 + w ^ 2)⁻¹ := by
          rw [mul_left_comm, ← mul_assoc]; gcongr; linarith [sq_nonneg C₂]
  · have hw_gt : 1 < |w| := lt_of_not_ge hw1
    have hle : (1 + |w|) ^ 2 * ‖ψ w‖ ^ 2 ≤ C₂ ^ 2 := by
      have : ((1 + |w|) * ‖ψ w‖) ^ 2 ≤ C₂ ^ 2 := by gcongr; exact hC₂ w
      linarith [show ((1 + |w|) * ‖ψ w‖) ^ 2 = (1 + |w|) ^ 2 * ‖ψ w‖ ^ 2 by ring]
    have h1w2 : 1 + w ^ 2 ≤ (1 + |w|) ^ 2 := by rw [← sq_abs w]; nlinarith [abs_nonneg w]
    have hdiv : ‖ψ w‖ ^ 2 / |w| ≤ C₂ ^ 2 * (1 + w ^ 2)⁻¹ := by
      refine (div_le_self (sq_nonneg _) hw_gt.le).trans ?_
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left h1w2 (sq_nonneg _)).trans
        ((mul_comm _ _).trans_le hle)
    exact hdiv.trans (by gcongr; linarith [sq_nonneg C₁])

theorem waveletAdmissibilityConst_pos {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (hg0 : g ≠ 0) :
    0 < waveletAdmissibilityConst g := by
  rw [waveletAdmissibilityConst_def]
  have hint := integrable_norm_fourierSymm_sq_div hg
  have hnonneg : 0 ≤ᵐ[volume] (fun w : ℝ ↦ ‖fourierSymm g w‖ ^ 2 / |w|) :=
    .of_forall fun w ↦ div_nonneg (sq_nonneg _) (abs_nonneg w)
  have hne_zero : fourierSymmCLM g ≠ 0 := fun h0 ↦
    hg0 (by simpa using congrArg fourierSymmInvCLM h0)
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℝ, fourierSymmCLM g w₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne_zero (by ext w; exact hall w)
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
    subst h0; apply hw₀
    have hpsi := mem_lizorkinSubmodule_iff_fourierSymmCLM_mem_psiSubmodule.mp hg
    simpa [fourierSymmCLM_apply] using SchwartzMap.apply_zero_of_mem_psiSubmodule hpsi
  have hcont_at : ContinuousAt (fun w : ℝ ↦ ‖fourierSymm g w‖ ^ 2 / |w|) w₀ := by
    rw [show (fun w : ℝ ↦ ‖fourierSymm g w‖ ^ 2 / |w|) =
      fun w : ℝ ↦ ‖fourierSymmCLM g w‖ ^ 2 / |w| from funext fun w ↦ by simp]
    exact ((fourierSymmCLM g).continuous.continuousAt.norm.pow 2).div
      continuous_abs.continuousAt (abs_ne_zero.mpr hw₀_ne)
  have hpos_at : 0 < ‖fourierSymm g w₀‖ ^ 2 / |w₀| :=
    div_pos (sq_pos_of_pos (by rw [← fourierSymmCLM_apply]; exact norm_pos_iff.mpr hw₀))
      (abs_pos.mpr hw₀_ne)
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.eventually_nhds_iff.mp (hcont_at.eventually (lt_mem_nhds hpos_at))
  have hset_pos : 0 < ∫ w in Metric.ball w₀ r, ‖fourierSymm g w‖ ^ 2 / |w| := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_ae hnonneg) hint.integrableOn,
      Set.inter_eq_right.mpr (fun w hw ↦ (hr hw).ne')]
    exact Metric.measure_ball_pos volume w₀ hr_pos
  linarith [MeasureTheory.setIntegral_le_integral (s := Metric.ball w₀ r) hint hnonneg]

/-- Full-plane fractional wavelet transform on `ℝ × (ℝ \ {0})` using `|ξ|^{-1/2}`. -/
def frwtFullFun (α : ℝ) (g f : ℝ → ℂ) (x ξ : ℝ) : ℂ :=
  ((Real.sqrt |ξ|)⁻¹ : ℂ) *
    ∫ t : ℝ, f t * star (g ((t - x) / ξ)) * chirpFun (frftCot α) t * chirpFun (-frftCot α) x

theorem frwtFullFun_def (α : ℝ) (g f : ℝ → ℂ) (x ξ : ℝ) :
    frwtFullFun α g f x ξ = ((Real.sqrt |ξ|)⁻¹ : ℂ) *
      ∫ t : ℝ, f t * star (g ((t - x) / ξ)) *
        chirpFun (frftCot α) t * chirpFun (-frftCot α) x := by
  rfl

theorem frwtFullFun_eq_frwtFun_of_pos (α : ℝ) (g f : ℝ → ℂ) (x : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    frwtFullFun α g f x ξ = frwtFun α g f x ξ := by
  rw [frwtFullFun_def, frwtFun_def, abs_of_pos hξ]

/-- Full-plane repaired fractional wavelet synthesis operator on `ℝ × (ℝ \ {0})`, restoring the
missing `|ξ|^{-1/2}` normalization factor. -/
def frwtFullSynthFun (α : ℝ) (g : ℝ → ℂ) (F : ℝ × ℝ → ℂ) (t : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
    ∫ p : ℝ × ℝ, (if p.2 ≠ 0 then
      F p * ((Real.sqrt |p.2|)⁻¹ : ℂ) * g ((t - p.1) / p.2) *
        chirpFun (-frftCot α) t * chirpFun (frftCot α) p.1 * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ)
    else 0)

theorem frwtFullSynthFun_def (α : ℝ) (g : ℝ → ℂ) (F : ℝ × ℝ → ℂ) (t : ℝ) :
    frwtFullSynthFun α g F t = (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
      ∫ p : ℝ × ℝ, (if p.2 ≠ 0 then
        F p * ((Real.sqrt |p.2|)⁻¹ : ℂ) * g ((t - p.1) / p.2) *
          chirpFun (-frftCot α) t * chirpFun (frftCot α) p.1 * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ)
      else 0) := by
  rfl

/-- Half-plane repaired fractional wavelet synthesis operator on `ℝ × ℝ⁺`, restoring the missing
`ξ^{-1/2}` normalization factor. -/
def frwtHalfSynthRepairedFun (α : ℝ) (g : ℝ → ℂ) (F : ℝ × ℝ → ℂ) (t : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
    ∫ p : ℝ × ℝ, (if 0 < p.2 then
      F p * ((Real.sqrt p.2)⁻¹ : ℂ) * g ((t - p.1) / p.2) *
        chirpFun (-frftCot α) t * chirpFun (frftCot α) p.1 * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ)
    else 0)

theorem frwtHalfSynthRepairedFun_def (α : ℝ) (g : ℝ → ℂ) (F : ℝ × ℝ → ℂ) (t : ℝ) :
    frwtHalfSynthRepairedFun α g F t = (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
      ∫ p : ℝ × ℝ, (if 0 < p.2 then
        F p * ((Real.sqrt p.2)⁻¹ : ℂ) * g ((t - p.1) / p.2) *
          chirpFun (-frftCot α) t * chirpFun (frftCot α) p.1 * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ)
      else 0) := by
  rfl

/-- Fourier representation of the full-plane fractional wavelet transform for `Real.sin α ≠ 0` and
`ξ ≠ 0`. -/
theorem frwtFullFun_eq_fourier_integral {α : ℝ} (_hsin : Real.sin α ≠ 0) (g f : 𝓢(ℝ, ℂ))
    (x : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    frwtFullFun α g f x ξ =
      ((Real.sqrt |ξ| : ℝ) : ℂ) * chirpFun (-frftCot α) x *
        ∫ w : ℝ, fourierSymmCLM (chirpCLM (frftCot α) f) w *
          star (fourierSymmCLM g (ξ * w)) * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ)) := by
  let F : 𝓢(ℝ, ℂ) := chirpCLM (frftCot α) f
  let h : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ x (dilateCLM ξ⁻¹ (inv_ne_zero hξ) g)
  have hlhs : frwtFullFun α g f x ξ =
      ((Real.sqrt |ξ|)⁻¹ : ℂ) * chirpFun (-frftCot α) x * ∫ t : ℝ, F t * star (h t) := by
    rw [frwtFullFun_def, mul_assoc ((Real.sqrt |ξ|)⁻¹ : ℂ)]
    congr 1; rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [F, h, chirpCLM_apply, SchwartzMap.compSubConstCLM_apply, dilateCLM_apply,
      dilateFun_apply, div_eq_inv_mul]; ring
  rw [hlhs, ← integral_fourierSymmCLM_mul_star F h]
  have hfour_h : (fun w : ℝ ↦ fourierSymmCLM F w * star (fourierSymmCLM h w)) =
      fun w : ℝ ↦ ((|ξ| : ℝ) : ℂ) * (fourierSymmCLM F w * star (fourierSymmCLM g (ξ * w)) *
        Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))) := by
    ext w; rw [fourierSymmCLM_compSubConst_dilate g x hξ w]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, map_neg, Complex.conj_I]
    rw [show (-(-Complex.I) * (x : ℂ) * (w : ℂ)) = Complex.I * (x : ℂ) * (w : ℂ) by ring]; ring
  rw [hfour_h, integral_const_mul]
  have hs_pos : 0 < Real.sqrt |ξ| := Real.sqrt_pos.mpr (abs_pos.mpr hξ)
  have hreal : ((Real.sqrt |ξ|)⁻¹ : ℂ) * ((|ξ| : ℝ) : ℂ) = ((Real.sqrt |ξ| : ℝ) : ℂ) := by
    exact_mod_cast (by nth_rw 2 [← Real.mul_self_sqrt (abs_nonneg ξ)]; field_simp [hs_pos.ne'] :
      (Real.sqrt |ξ|)⁻¹ * |ξ| = Real.sqrt |ξ|)
  calc _ = (((Real.sqrt |ξ|)⁻¹ : ℂ) * ((|ξ| : ℝ) : ℂ)) * chirpFun (-frftCot α) x *
        ∫ w : ℝ, fourierSymmCLM F w * star (fourierSymmCLM g (ξ * w)) *
          Complex.exp (Complex.I * (x : ℂ) * (w : ℂ)) := by ring
    _ = _ := by rw [hreal]

theorem frwtFullFun_eq_frft_integral {α : ℝ} (hα : Real.sin α ≠ 0) (f g : 𝓢(ℝ, ℂ)) (x : ℝ)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    frwtFullFun α g f x ξ =
      ((Real.sqrt (2 * Real.pi * |ξ|) : ℝ) : ℂ) *
        ∫ t : ℝ, frftCLM α hα f t * star (fourierSymmCLM g (frftCsc α * t * ξ)) *
          frftKernel (-α) t x := by
  have hcsc : frftCsc α ≠ 0 := frftCsc_ne_zero hα
  rw [frwtFullFun_eq_fourier_integral hα g f x hξ]
  let F : 𝓢(ℝ, ℂ) := chirpCLM (frftCot α) f
  have hsub := Measure.integral_comp_mul_left
    (fun w : ℝ ↦ fourierSymmCLM F w * star (fourierSymmCLM g (ξ * w)) *
      Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))) (frftCsc α)
  have hfrft_eq : (fun t : ℝ ↦ frftCLM α hα f t * star (fourierSymmCLM g (frftCsc α * t * ξ)) *
      frftKernel (-α) t x) =
      fun t : ℝ ↦ (frftConst α * frftConst (-α) * (Real.sqrt (2 * Real.pi) : ℂ) *
        chirpFun (-frftCot α) x) *
        (fourierSymmCLM F (frftCsc α * t) * star (fourierSymmCLM g (ξ * (frftCsc α * t))) *
          Complex.exp (Complex.I * (x : ℂ) * ((frftCsc α * t : ℝ) : ℂ))) := by
    ext t
    rw [frftCLM_def, frftKernel_def, frftCot_neg, frftCsc_neg]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, chirpCLM_apply,
      dilateCLM_apply, dilateFun_apply]
    have hmul_c : chirpFun (frftCot α) t * Complex.exp (Complex.I *
        (((t ^ 2 + x ^ 2 : ℝ) / 2 * (-frftCot α) - t * x * (-frftCsc α) : ℝ) : ℂ)) =
        chirpFun (-frftCot α) x *
          Complex.exp (Complex.I * (x : ℂ) * ((frftCsc α * t : ℝ) : ℂ)) := by
      simp only [chirpFun_apply, ← Complex.exp_add]; congr 1; push_cast; ring
    have hcomm : frftCsc α * t * ξ = ξ * (frftCsc α * t) := by ring
    change (frftConst α * (Real.sqrt (2 * Real.pi) : ℂ) *
        (chirpFun (frftCot α) t * fourierSymmCLM F (frftCsc α * t))) *
        star (fourierSymmCLM g (frftCsc α * t * ξ)) *
        (frftConst (-α) * Complex.exp (Complex.I *
          (((t ^ 2 + x ^ 2 : ℝ) / 2 * (-frftCot α) - t * x * (-frftCsc α) : ℝ) : ℂ))) = _
    rw [hcomm]
    calc _ = (frftConst α * frftConst (-α) * (Real.sqrt (2 * Real.pi) : ℂ)) *
            (chirpFun (frftCot α) t * Complex.exp (Complex.I *
              (((t ^ 2 + x ^ 2 : ℝ) / 2 * (-frftCot α) - t * x * (-frftCsc α) : ℝ) : ℂ))) *
            (fourierSymmCLM F (frftCsc α * t) *
              star (fourierSymmCLM g (ξ * (frftCsc α * t)))) := by ring
      _ = _ := by rw [hmul_c]; ring
  rw [hfrft_eq, integral_const_mul]
  simp only [Complex.real_smul, abs_inv] at hsub
  rw [hsub]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc_abs : |frftCsc α| ≠ 0 := abs_ne_zero.mpr hcsc
  have hreal_rhs : ((Real.sqrt (2 * Real.pi * |ξ|) : ℝ) : ℂ) *
      (frftConst α * frftConst (-α) * (Real.sqrt (2 * Real.pi) : ℂ) *
        ((|frftCsc α|⁻¹ : ℝ) : ℂ)) = ((Real.sqrt |ξ| : ℝ) : ℂ) := by
    rw [frftConst_mul_neg hα, Real.sqrt_mul hpi_pos.le]
    exact_mod_cast (show (Real.sqrt (2 * Real.pi) * Real.sqrt |ξ|) *
        ((|frftCsc α| / (2 * Real.pi)) * Real.sqrt (2 * Real.pi) * |frftCsc α|⁻¹) =
        Real.sqrt |ξ| by
      calc _ = Real.sqrt |ξ| * (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
            (|frftCsc α| / (2 * Real.pi)) * |frftCsc α|⁻¹ := by ring
        _ = Real.sqrt |ξ| := by
            rw [Real.mul_self_sqrt hpi_pos.le]; field_simp [hpi_pos.ne', hc_abs])
  rw [← hreal_rhs]; ring

/-- Repaired Eq. (4.1) (`\eqref{talasic1}`): fractional wavelet transform expressed in terms of
`frftCLM α` and `star (fourierSymmCLM g (frftCsc α * t * ξ))`. -/
theorem frwtFun_eq_frft_integral {α : ℝ} (hα : Real.sin α ≠ 0) (f g : 𝓢(ℝ, ℂ)) (x : ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    frwtFun α g f x ξ =
      ((Real.sqrt (2 * Real.pi * ξ) : ℝ) : ℂ) *
        ∫ t : ℝ, frftCLM α hα f t * star (fourierSymmCLM g (frftCsc α * t * ξ)) *
          frftKernel (-α) t x := by
  rw [← frwtFullFun_eq_frwtFun_of_pos α g f x hξ,
    frwtFullFun_eq_frft_integral hα f g x hξ.ne', abs_of_pos hξ]

private theorem wavelet_inner_x_integral (F g : 𝓢(ℝ, ℂ)) (t : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ∫ x : ℝ, (((Real.sqrt |ξ|)⁻¹ : ℂ) * ∫ s : ℝ, F s * star (g ((s - x) / ξ))) *
        ((Real.sqrt |ξ|)⁻¹ : ℂ) * g ((t - x) / ξ) * ((ξ ^ 2 : ℝ)⁻¹ : ℂ) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ w : ℝ, fourierSymmCLM F w * Complex.exp (Complex.I * (t : ℂ) * (w : ℂ)) *
          (((‖fourierSymm g (ξ * w)‖ ^ 2 / |ξ| : ℝ) : ℂ)) := by
  let ψ : 𝓢(ℝ, ℂ) :=
    ((Real.sqrt (2 * Real.pi) * Real.sqrt |ξ| : ℝ) : ℂ) •
      SchwartzMap.smulLeftCLM ℂ (fourierSymmCLM F : ℝ → ℂ)
        (dilateCLM ξ hξ (conjSchwartz (fourierSymmCLM g)))
  let k_ξ : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compSubConstCLM ℂ t (dilateCLM (-ξ)⁻¹ (inv_ne_zero (neg_ne_zero.mpr hξ)) g)
  have hψ_inv (x : ℝ) : fourierSymmInvCLM ψ x =
      ((Real.sqrt |ξ| : ℝ) : ℂ) *
        ∫ w : ℝ, fourierSymmCLM F w * star (fourierSymmCLM g (ξ * w)) *
          Complex.exp (Complex.I * (x : ℂ) * (w : ℂ)) := by
    rw [fourierSymmInvCLM_apply, fourierSymmInv_def]
    simp only [ψ, smul_apply, smul_eq_mul,
      SchwartzMap.smulLeftCLM_apply_apply (fourierSymmCLM F).hasTemperateGrowth,
      dilateCLM_apply, dilateFun_apply, conjSchwartz_apply]
    have hs_pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hpull : (fun w : ℝ ↦ ((Real.sqrt (2 * Real.pi) * Real.sqrt |ξ| : ℝ) : ℂ) *
        (fourierSymmCLM F w * star (fourierSymmCLM g (ξ * w))) *
          Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))) =
        fun w : ℝ ↦ ((Real.sqrt (2 * Real.pi) * Real.sqrt |ξ| : ℝ) : ℂ) *
          (fourierSymmCLM F w * star (fourierSymmCLM g (ξ * w)) *
            Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))) := funext fun _ ↦ by ring
    rw [hpull, integral_const_mul, ← mul_assoc]
    congr 1; exact_mod_cast (by field_simp [hs_pi] :
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi) * Real.sqrt |ξ|) = Real.sqrt |ξ|)
  have hk_four (w : ℝ) : fourierSymmInvCLM k_ξ w =
      ((|ξ| : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (w : ℂ)) *
        fourierSymmCLM g (ξ * w) := by
    have hinv_symm : fourierSymmInvCLM k_ξ w = fourierSymmCLM k_ξ (-w) := by
      rw [fourierSymmInvCLM_apply, fourierSymmCLM_apply, fourierSymmInv_def, fourierSymm_def]
      congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_); push_cast; ring_nf
    rw [hinv_symm, fourierSymmCLM_compSubConst_dilate g t (neg_ne_zero.mpr hξ) (-w)]
    simp only [abs_neg, mul_neg, neg_mul, neg_neg]; congr 2; push_cast; ring
  have hlhs_eq : (fun x : ℝ ↦ (((Real.sqrt |ξ|)⁻¹ : ℂ) * ∫ s : ℝ, F s * star (g ((s - x) / ξ))) *
      ((Real.sqrt |ξ|)⁻¹ : ℂ) * g ((t - x) / ξ) * ((ξ ^ 2 : ℝ)⁻¹ : ℂ)) =
      fun x : ℝ ↦ (((Real.sqrt |ξ|)⁻¹ * (ξ ^ 2)⁻¹ : ℝ) : ℂ) *
        (fourierSymmInvCLM ψ x * k_ξ x) := by
    ext x
    have hF_inv : ((Real.sqrt |ξ|)⁻¹ : ℂ) * ∫ s : ℝ, F s * star (g ((s - x) / ξ)) =
        fourierSymmInvCLM ψ x := by
      have hsin_pi2 : Real.sin (Real.pi / 2) ≠ 0 := by simp
      have h0 := frwtFullFun_eq_fourier_integral hsin_pi2 g F x hξ
      have hc0 : frftCot (Real.pi / 2) = 0 := by simp [frftCot_def]
      have hL : frwtFullFun (Real.pi / 2) g F x ξ =
          ((Real.sqrt |ξ|)⁻¹ : ℂ) * ∫ s : ℝ, F s * star (g ((s - x) / ξ)) := by
        rw [frwtFullFun_def, hc0]
        congr 1
        exact integral_congr_ae (.of_forall fun _ ↦ by simp)
      have hch : chirpCLM 0 F = F := by ext s; simp [chirpCLM_apply]
      rw [← hL, h0, hc0, neg_zero, chirpFun_zero, mul_one, hch, hψ_inv x]
    have hk_val : k_ξ x = g ((t - x) / ξ) := by
      simp only [k_ξ, SchwartzMap.compSubConstCLM_apply, dilateCLM_apply, dilateFun_apply]
      congr 1; field_simp [hξ]; ring
    rw [hF_inv, hk_val]; push_cast; ring
  rw [hlhs_eq, integral_const_mul, integral_fourierSymmInvCLM_mul_eq]
  have hintegrand : (fun w : ℝ ↦ ψ w * fourierSymmInvCLM k_ξ w) =
      fun w : ℝ ↦ ((Real.sqrt (2 * Real.pi) * Real.sqrt |ξ| * |ξ| : ℝ) : ℂ) *
        (fourierSymmCLM F w * Complex.exp (Complex.I * (t : ℂ) * (w : ℂ)) *
          ((‖fourierSymm g (ξ * w)‖ ^ 2 : ℝ) : ℂ)) := by
    ext w; rw [hk_four w]
    simp only [ψ, smul_apply, smul_eq_mul,
      SchwartzMap.smulLeftCLM_apply_apply (fourierSymmCLM F).hasTemperateGrowth,
      dilateCLM_apply, dilateFun_apply, conjSchwartz_apply]
    have hnorm : star (fourierSymmCLM g (ξ * w)) * fourierSymmCLM g (ξ * w) =
        ((‖fourierSymm g (ξ * w)‖ ^ 2 : ℝ) : ℂ) := by
      rw [fourierSymmCLM_apply, Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    calc _ = ((Real.sqrt (2 * Real.pi) * Real.sqrt |ξ| : ℝ) : ℂ) * ((|ξ| : ℝ) : ℂ) *
          (fourierSymmCLM F w * Complex.exp (Complex.I * (t : ℂ) * (w : ℂ))) *
          (star (fourierSymmCLM g (ξ * w)) * fourierSymmCLM g (ξ * w)) := by ring
      _ = _ := by rw [hnorm]; push_cast; ring
  rw [hintegrand, integral_const_mul, ← mul_assoc]
  have hs_ne : Real.sqrt |ξ| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hξ)).ne'
  have hξ_abs : |ξ| ≠ 0 := abs_ne_zero.mpr hξ
  have h_out : (((Real.sqrt |ξ|)⁻¹ * (ξ ^ 2)⁻¹ : ℝ) : ℂ) *
      ((Real.sqrt (2 * Real.pi) * Real.sqrt |ξ| * |ξ| : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi) * |ξ|⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast (by rw [← sq_abs ξ]; field_simp [hs_ne, hξ_abs] :
      ((Real.sqrt |ξ|)⁻¹ * (ξ ^ 2)⁻¹) * (Real.sqrt (2 * Real.pi) * Real.sqrt |ξ| * |ξ|) =
        Real.sqrt (2 * Real.pi) * |ξ|⁻¹)
  rw [h_out, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun _ ↦ ?_); push_cast; ring

/-- Decay estimate `‖W_g^α f(x, ξ)‖ ≤ C |ξ|^{5/2}` for `Real.sin α ≠ 0`, `g ∈ 𝓢₀(ℝ)`, and
`f ∈ 𝓢(ℝ)`. -/
theorem norm_frwtFullFun_le_of_lizorkin {α : ℝ} (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (f : 𝓢(ℝ, ℂ)) :
    ∃ C ≥ 0, ∀ x : ℝ, ∀ ξ : ℝ, ξ ≠ 0 →
      ‖frwtFullFun α g f x ξ‖ ≤ C * |ξ| ^ (5 / 2 : ℝ) := by
  let F : 𝓢(ℝ, ℂ) := chirpCLM (frftCot α) f
  let ψ : 𝓢(ℝ, ℂ) := fourierSymmCLM g
  have hψ : ψ ∈ SchwartzMap.psiSubmodule ℝ :=
    mem_lizorkinSubmodule_iff_fourierSymmCLM_mem_psiSubmodule.mp hg
  let Cg : ℝ := SchwartzMap.seminorm ℂ 0 2 ψ
  have hCg0 : 0 ≤ Cg := apply_nonneg _ _
  have h1 : ∀ u : ℝ, ‖iteratedDeriv 1 (ψ : ℝ → ℂ) u‖ ≤ Cg * |u| := fun u ↦ by
    have hsm := (ψ.smooth 2).differentiable_iteratedDeriv 1 (by norm_num)
    have hmvt := (convex_Icc (min u 0) (max u 0)).norm_image_sub_le_of_norm_fderiv_le
      (C := Cg) (fun z _ ↦ hsm.differentiableAt)
      (fun z _ ↦ by
        rw [← norm_deriv_eq_norm_fderiv, ← iteratedDeriv_succ]
        simpa [Cg] using ψ.le_seminorm' ℂ 0 2 z)
      ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
    have h0 : iteratedDeriv 1 (ψ : ℝ → ℂ) 0 = 0 := by
      rw [← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        (SchwartzMap.mem_psiSubmodule_iff.mp hψ) 1, norm_zero]
    simpa [h0, Real.norm_eq_abs] using hmvt
  have hCg : ∀ u : ℝ, ‖ψ u‖ ≤ Cg * |u| ^ 2 := fun u ↦ by
    have hmvt := (convex_Icc (min u 0) (max u 0)).norm_image_sub_le_of_norm_fderiv_le
      (C := Cg * |u|) (fun z _ ↦ ψ.differentiableAt)
      (fun z hz ↦ by
        have hzu : |z| ≤ |u| := by
          rcases le_total u 0 with hu | hu
          · rw [min_eq_left hu, max_eq_right hu] at hz
            rw [abs_of_nonpos hu, abs_of_nonpos hz.2]; linarith [hz.1]
          · rw [min_eq_right hu, max_eq_left hu] at hz
            rw [abs_of_nonneg hu, abs_of_nonneg hz.1]; linarith [hz.2]
        rw [← norm_deriv_eq_norm_fderiv, ← iteratedDeriv_one]
        exact (h1 z).trans (mul_le_mul_of_nonneg_left hzu hCg0))
      ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
    simpa [SchwartzMap.apply_zero_of_mem_psiSubmodule hψ, Real.norm_eq_abs, sq, mul_assoc] using
      hmvt
  have hint_F : Integrable (fun w : ℝ ↦ |w| ^ 2 * ‖fourierSymmCLM F w‖) volume := by
    simpa [Real.norm_eq_abs, norm_iteratedFDeriv_zero] using
      (fourierSymmCLM F).integrable_pow_mul_norm_iteratedFDeriv (μ := volume) 2 0
  let I_F : ℝ := ∫ w : ℝ, |w| ^ 2 * ‖fourierSymmCLM F w‖
  refine ⟨Cg * I_F, mul_nonneg hCg0 (integral_nonneg fun _ ↦ by positivity), fun x ξ hξ ↦ ?_⟩
  rw [frwtFullFun_eq_fourier_integral hsin g f x hξ, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_chirpFun, mul_one]
  have hint_bd : ‖∫ w : ℝ, fourierSymmCLM F w * star (fourierSymmCLM g (ξ * w)) *
      Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))‖ ≤ Cg * |ξ| ^ 2 * I_F := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hint_F.const_mul _)
      (.of_forall fun w ↦ ?_)).trans_eq (integral_const_mul _ _)
    dsimp only
    rw [norm_mul, norm_mul, norm_star, mul_assoc (Complex.I : ℂ), ← Complex.ofReal_mul,
      Complex.norm_exp_I_mul_ofReal, mul_one]
    have hψw : ‖fourierSymmCLM g (ξ * w)‖ ≤ Cg * |ξ| ^ 2 * |w| ^ 2 := by
      calc ‖ψ (ξ * w)‖ ≤ Cg * |ξ * w| ^ 2 := hCg (ξ * w)
        _ = Cg * |ξ| ^ 2 * |w| ^ 2 := by rw [abs_mul, mul_pow]; ring
    calc ‖fourierSymmCLM F w‖ * ‖fourierSymmCLM g (ξ * w)‖
        ≤ ‖fourierSymmCLM F w‖ * (Cg * |ξ| ^ 2 * |w| ^ 2) := by gcongr
      _ = Cg * |ξ| ^ 2 * (|w| ^ 2 * ‖fourierSymmCLM F w‖) := by ring
  have hrpow : Real.sqrt |ξ| * |ξ| ^ 2 = |ξ| ^ (5 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast |ξ| 2, ← Real.rpow_add (abs_pos.mpr hξ)]
    norm_num
  calc Real.sqrt |ξ| * ‖∫ w : ℝ, fourierSymmCLM F w * star (fourierSymmCLM g (ξ * w)) *
        Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))‖
      ≤ Real.sqrt |ξ| * (Cg * |ξ| ^ 2 * I_F) := by gcongr
    _ = Cg * I_F * (Real.sqrt |ξ| * |ξ| ^ 2) := by ring
    _ = Cg * I_F * |ξ| ^ (5 / 2 : ℝ) := by rw [hrpow]

private theorem continuousOn_frwtFullFun {α : ℝ} (_hsin : Real.sin α ≠ 0) (g f : 𝓢(ℝ, ℂ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ frwtFullFun α g f p.1 p.2) {p : ℝ × ℝ | p.2 ≠ 0} := by
  intro p₀ hp₀
  have hξ₀ : p₀.2 ≠ 0 := hp₀
  have hsqrt_ne : ((Real.sqrt |p₀.2| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hξ₀)).ne'
  have hpre : ContinuousAt (fun p : ℝ × ℝ ↦ ((Real.sqrt |p.2|)⁻¹ : ℂ)) p₀ :=
    (Complex.continuous_ofReal.continuousAt.comp
      (continuous_abs.comp continuous_snd).sqrt.continuousAt).inv₀ hsqrt_ne
  let G : (ℝ × ℝ) → ℝ → ℂ := fun p s ↦
    f s * star (g ((s - p.1) / p.2)) * chirpFun (frftCot α) s * chirpFun (-frftCot α) p.1
  have hint_dom : Integrable (fun s : ℝ ↦ ‖f s‖ * SchwartzMap.seminorm ℂ 0 0 g) volume :=
    (f.integrable (μ := volume)).norm.mul_const _
  have hint_cont : ContinuousAt (fun p : ℝ × ℝ ↦ ∫ s : ℝ, G p s) p₀ := by
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun s : ℝ ↦ ‖f s‖ * SchwartzMap.seminorm ℂ 0 0 g)
      (.of_forall fun p ↦ ?_) (.of_forall fun p ↦ .of_forall fun s ↦ ?_) hint_dom
      (.of_forall fun s ↦ ?_)
    · have hc_g : Continuous fun s : ℝ ↦ star (g ((s - p.1) / p.2)) :=
        g.continuous.star.comp ((continuous_id.sub continuous_const).div_const _)
      exact (((f.continuous.mul hc_g).mul
        (hasTemperateGrowth_chirpFun (frftCot α)).1.continuous).mul
          continuous_const).aestronglyMeasurable
    · dsimp [G]
      rw [norm_mul, norm_mul, norm_mul, norm_chirpFun, norm_chirpFun, mul_one, mul_one,
        Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (g.norm_le_seminorm ℂ _) (norm_nonneg _)
    · have hdiv : ContinuousAt (fun p : ℝ × ℝ ↦ (s - p.1) / p.2) p₀ :=
        (continuousAt_const.sub continuousAt_fst).div continuousAt_snd hξ₀
      exact (((continuousAt_const.mul (g.continuous.star.continuousAt.comp hdiv)).mul
        continuousAt_const).mul
        ((hasTemperateGrowth_chirpFun (-frftCot α)).1.continuous.continuousAt.comp
          continuousAt_fst))
  exact (hpre.mul hint_cont).continuousWithinAt

private theorem integrable_norm_fourierSymm_sq_div_mul {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) {w : ℝ} (hw : w ≠ 0) :
    Integrable (fun ξ : ℝ ↦ ‖fourierSymm g (ξ * w)‖ ^ 2 / |ξ|) volume := by
  have heq : (fun ξ : ℝ ↦ ‖fourierSymm g (ξ * w)‖ ^ 2 / |ξ|) =
      fun ξ : ℝ ↦ |w| * (‖fourierSymm g (w * ξ)‖ ^ 2 / |w * ξ|) := by
    ext ξ; rw [mul_comm ξ w, abs_mul]; field_simp [abs_ne_zero.mpr hw]
  rw [heq]
  exact ((integrable_norm_fourierSymm_sq_div hg).comp_mul_left' hw).const_mul |w|

private theorem frwt_reconstruction_schwartz_set {α : ℝ} (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (h0S : (0 : ℝ) ∉ S) (c : ℝ)
    (hc : ∀ w : ℝ, w ≠ 0 → ∫ ξ in S, ‖fourierSymm g (ξ * w)‖ ^ 2 / |ξ| = c)
    (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ p : ℝ × ℝ, (Prod.snd ⁻¹' S).indicator (fun p : ℝ × ℝ ↦
          frwtFullFun α g f p.1 p.2 * ((Real.sqrt |p.2|)⁻¹ : ℂ) * g ((t - p.1) / p.2) *
            chirpFun (-frftCot α) t * chirpFun (frftCot α) p.1 * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ)) p =
      (c : ℂ) * f t := by
  let F : 𝓢(ℝ, ℂ) := chirpCLM (frftCot α) f
  let k0 : ℝ × ℝ → ℂ := fun p ↦
    frwtFullFun α g f p.1 p.2 * ((Real.sqrt |p.2|)⁻¹ : ℂ) * g ((t - p.1) / p.2) *
      chirpFun (-frftCot α) t * chirpFun (frftCot α) p.1 * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ)
  let K : ℝ × ℝ → ℂ := (Prod.snd ⁻¹' S).indicator k0
  have hS_prod : MeasurableSet (Prod.snd ⁻¹' S : Set (ℝ × ℝ)) := hS.preimage measurable_snd
  have hsub : (Prod.snd ⁻¹' S : Set (ℝ × ℝ)) ⊆ {p : ℝ × ℝ | p.2 ≠ 0} := fun p hp h0 ↦
    h0S (h0 ▸ hp)
  have hK_mem {x ξ : ℝ} (h : ξ ∈ S) : K (x, ξ) = k0 (x, ξ) :=
    Set.indicator_of_mem (s := Prod.snd ⁻¹' S) h k0
  have hK_nmem {x ξ : ℝ} (h : ξ ∉ S) : K (x, ξ) = 0 :=
    Set.indicator_of_notMem (s := Prod.snd ⁻¹' S) h k0
  have hcont_on : ContinuousOn k0 (Prod.snd ⁻¹' S) := by
    have hc_frwt := (continuousOn_frwtFullFun hsin g f).mono hsub
    have hc_sq : ContinuousOn (fun p : ℝ × ℝ ↦ ((Real.sqrt |p.2|)⁻¹ : ℂ)) (Prod.snd ⁻¹' S) :=
      fun p hp ↦ ((Complex.continuous_ofReal.continuousAt.comp
        (continuous_abs.comp continuous_snd).sqrt.continuousAt).inv₀
          (Complex.ofReal_ne_zero.mpr
            (Real.sqrt_pos.mpr (abs_pos.mpr (hsub hp))).ne')).continuousWithinAt
    have hc_g : ContinuousOn (fun p : ℝ × ℝ ↦ g ((t - p.1) / p.2)) (Prod.snd ⁻¹' S) :=
      fun p hp ↦ (g.continuous.continuousAt.comp
        ((continuousAt_const.sub continuousAt_fst).div continuousAt_snd
          (hsub hp))).continuousWithinAt
    have hc_ch : ContinuousOn (fun p : ℝ × ℝ ↦ chirpFun (frftCot α) p.1) (Prod.snd ⁻¹' S) :=
      ((hasTemperateGrowth_chirpFun (frftCot α)).1.continuous.comp continuous_fst).continuousOn
    have hc_inv2 : ContinuousOn (fun p : ℝ × ℝ ↦ ((p.2 ^ 2 : ℝ)⁻¹ : ℂ)) (Prod.snd ⁻¹' S) :=
      fun p hp ↦ ((Complex.continuous_ofReal.continuousAt.comp
        (continuous_snd.pow 2).continuousAt).inv₀
          (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (hsub hp)))).continuousWithinAt
    exact ((((hc_frwt.mul hc_sq).mul hc_g).mul continuousOn_const).mul hc_ch).mul hc_inv2
  have hK_meas : AEStronglyMeasurable K (volume.prod volume) := by
    rw [show K = (Prod.snd ⁻¹' S).indicator k0 from rfl,
      aestronglyMeasurable_indicator_iff hS_prod]
    exact hcont_on.aestronglyMeasurable hS_prod
  obtain ⟨C₁, hC₁0, hC₁⟩ := norm_frwtFullFun_le_of_lizorkin hsin hg f
  let C₂ : ℝ := SchwartzMap.seminorm ℂ 0 0 g * ∫ s : ℝ, ‖f s‖
  have hC₂0 : 0 ≤ C₂ := mul_nonneg (apply_nonneg _ _) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hC₂ : ∀ x ξ : ℝ, ξ ≠ 0 → ‖frwtFullFun α g f x ξ‖ ≤ C₂ * (Real.sqrt |ξ|)⁻¹ := by
    intro x ξ hξ
    rw [frwtFullFun_def, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm (Real.sqrt |ξ|)⁻¹]
    refine mul_le_mul_of_nonneg_right
      ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
    refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      ((f.integrable (μ := volume)).norm.mul_const (SchwartzMap.seminorm ℂ 0 0 g))
      (.of_forall fun s ↦ ?_)).trans_eq ((integral_mul_const _ _).trans (mul_comm _ _))
    dsimp only
    rw [norm_mul, norm_mul, norm_mul, norm_chirpFun, norm_chirpFun, mul_one, mul_one, norm_star]
    exact mul_le_mul_of_nonneg_left (g.norm_le_seminorm ℂ _) (norm_nonneg _)
  let Ig : ℝ := ∫ u : ℝ, ‖g u‖
  have hIg0 : 0 ≤ Ig := integral_nonneg fun _ ↦ norm_nonneg _
  have hg_slice_int {ξ : ℝ} (hξ : ξ ≠ 0) : Integrable (fun x : ℝ ↦ ‖g ((t - x) / ξ)‖) volume := by
    rw [show (fun x : ℝ ↦ ‖g ((t - x) / ξ)‖) = fun x : ℝ ↦ ‖g (-((x - t) / ξ))‖ by
      ext x; congr 2; ring]
    exact (((g.integrable (μ := volume)).norm.comp_neg).comp_div hξ).comp_sub_right t
  have hg_slice_val {ξ : ℝ} : ∫ x : ℝ, ‖g ((t - x) / ξ)‖ = |ξ| * Ig := by
    have h1 := integral_sub_left_eq_self (fun y : ℝ ↦ ‖g (y / ξ)‖) volume t
    simpa [Ig, smul_eq_mul, h1] using Measure.integral_comp_div (fun y : ℝ ↦ ‖g y‖) ξ
  have hK_norm (x ξ : ℝ) :
      ‖k0 (x, ξ)‖ =
        ‖frwtFullFun α g f x ξ‖ * (Real.sqrt |ξ|)⁻¹ * (ξ ^ 2)⁻¹ * ‖g ((t - x) / ξ)‖ := by
    simp only [k0, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_chirpFun, Real.norm_of_nonneg (sq_nonneg ξ)]
    ring
  have hslice_int (ξ : ℝ) : Integrable (fun x : ℝ ↦ K (x, ξ)) volume := by
    by_cases hξS : ξ ∈ S
    · have hξ : ξ ≠ 0 := fun h0 ↦ h0S (h0 ▸ hξS)
      have hcont : Continuous (fun x : ℝ ↦ K (x, ξ)) := by
        rw [show (fun x : ℝ ↦ K (x, ξ)) = fun x : ℝ ↦ k0 (x, ξ) from funext fun x ↦ hK_mem hξS]
        exact hcont_on.comp_continuous (continuous_id.prodMk continuous_const) (fun _ ↦ hξS)
      refine ((hg_slice_int hξ).const_mul
        (C₂ * (Real.sqrt |ξ|)⁻¹ * (Real.sqrt |ξ|)⁻¹ * (ξ ^ 2)⁻¹)).mono'
        hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [hK_mem hξS, hK_norm]; have h1 := hC₂ x ξ hξ; gcongr
    · rw [show (fun x : ℝ ↦ K (x, ξ)) = fun _ ↦ 0 from funext fun x ↦ hK_nmem hξS]
      exact integrable_zero ℝ ℂ volume
  let B : ℝ := 2 * (C₁ * Ig + C₂ * Ig)
  have hB_bound (ξ : ℝ) : ∫ x : ℝ, ‖K (x, ξ)‖ ≤ B * (1 + ξ ^ 2)⁻¹ := by
    by_cases hξS : ξ ∈ S
    · have hξ : ξ ≠ 0 := fun h0 ↦ h0S (h0 ▸ hξS)
      have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
      have hbd_int (A : ℝ) (hA : ∀ x : ℝ, ‖k0 (x, ξ)‖ ≤ A * ‖g ((t - x) / ξ)‖) :
          ∫ x : ℝ, ‖K (x, ξ)‖ ≤ A * (|ξ| * Ig) := by
        rw [← hg_slice_val, ← integral_const_mul]
        exact integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((hg_slice_int hξ).const_mul A)
          (.of_forall fun x ↦ by dsimp only; rw [hK_mem hξS]; exact hA x)
      by_cases hξ1 : |ξ| ≤ 1
      · have hpt := hbd_int (C₁ * |ξ| ^ (5 / 2 : ℝ) * (Real.sqrt |ξ|)⁻¹ * (ξ ^ 2)⁻¹) fun x ↦ by
          rw [hK_norm]; have h1 := hC₁ x ξ hξ; gcongr
        have hpow : |ξ| ^ (5 / 2 : ℝ) * (Real.sqrt |ξ|)⁻¹ * (ξ ^ 2)⁻¹ * |ξ| = |ξ| := by
          have hs2 : |ξ| ^ (5 / 2 : ℝ) = Real.sqrt |ξ| * |ξ| ^ 2 := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast |ξ| 2, ← Real.rpow_add hξ_pos]; norm_num
          rw [hs2, ← sq_abs ξ]; field_simp [(Real.sqrt_pos.mpr hξ_pos).ne', hξ_pos.ne']
        have hinv2 : (1 : ℝ) ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
          have hsq : ξ ^ 2 ≤ 1 := by rw [← sq_abs ξ]; nlinarith [abs_nonneg ξ]
          rw [← div_eq_mul_inv, one_le_div (by positivity)]; linarith
        calc ∫ x : ℝ, ‖K (x, ξ)‖ ≤ C₁ * Ig * |ξ| := hpt.trans_eq (by
              rw [show C₁ * |ξ| ^ (5 / 2 : ℝ) * (Real.sqrt |ξ|)⁻¹ * (ξ ^ 2)⁻¹ * (|ξ| * Ig) =
                C₁ * Ig * (|ξ| ^ (5 / 2 : ℝ) * (Real.sqrt |ξ|)⁻¹ * (ξ ^ 2)⁻¹ * |ξ|) by ring,
                hpow])
          _ ≤ C₁ * Ig * (2 * (1 + ξ ^ 2)⁻¹) := by
              gcongr; exact hξ1.trans hinv2
          _ ≤ B * (1 + ξ ^ 2)⁻¹ := by
              rw [mul_left_comm, ← mul_assoc]; dsimp [B]; gcongr; linarith [mul_nonneg hC₂0 hIg0]
      · have hpt := hbd_int (C₂ * (Real.sqrt |ξ|)⁻¹ * (Real.sqrt |ξ|)⁻¹ * (ξ ^ 2)⁻¹) fun x ↦ by
          rw [hK_norm]; have h1 := hC₂ x ξ hξ; gcongr
        have hpow : (Real.sqrt |ξ|)⁻¹ * (Real.sqrt |ξ|)⁻¹ * (ξ ^ 2)⁻¹ * |ξ| = (ξ ^ 2)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (abs_nonneg ξ)]; field_simp [hξ_pos.ne']
        have hinv2' : (ξ ^ 2)⁻¹ ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
          have hgt : 1 < |ξ| := lt_of_not_ge hξ1
          have hsq : 1 ≤ ξ ^ 2 := by rw [← sq_abs ξ]; nlinarith [abs_nonneg ξ]
          rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_ne_zero hξ) (by positivity)]
          linarith
        calc ∫ x : ℝ, ‖K (x, ξ)‖ ≤ C₂ * Ig * (ξ ^ 2)⁻¹ := hpt.trans_eq (by
              rw [show C₂ * (Real.sqrt |ξ|)⁻¹ * (Real.sqrt |ξ|)⁻¹ * (ξ ^ 2)⁻¹ * (|ξ| * Ig) =
                C₂ * Ig * ((Real.sqrt |ξ|)⁻¹ * (Real.sqrt |ξ|)⁻¹ * (ξ ^ 2)⁻¹ * |ξ|) by ring,
                hpow])
          _ ≤ C₂ * Ig * (2 * (1 + ξ ^ 2)⁻¹) := by gcongr
          _ ≤ B * (1 + ξ ^ 2)⁻¹ := by
              rw [mul_left_comm, ← mul_assoc]; dsimp [B]; gcongr; linarith [mul_nonneg hC₁0 hIg0]
    · simp_rw [hK_nmem hξS, norm_zero, integral_zero]
      exact mul_nonneg (by positivity) (by positivity)
  have hK_int : Integrable K (volume.prod volume) := by
    refine (MeasureTheory.integrable_prod_iff' hK_meas).2 ⟨.of_forall hslice_int, ?_⟩
    exact (integrable_inv_one_add_sq.const_mul B).mono'
      hK_meas.norm.prod_swap.integral_prod_right' (.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hB_bound ξ)
  let kM0 : ℝ × ℝ → ℂ := fun p ↦
    fourierSymmCLM F p.2 * Complex.exp (Complex.I * (t : ℂ) * (p.2 : ℂ)) *
      (((‖fourierSymm g (p.1 * p.2)‖ ^ 2 / |p.1| : ℝ) : ℂ))
  let K_M : ℝ × ℝ → ℂ := (Prod.fst ⁻¹' S).indicator kM0
  have hKM_mem {ξ w : ℝ} (h : ξ ∈ S) : K_M (ξ, w) = kM0 (ξ, w) :=
    Set.indicator_of_mem (s := Prod.fst ⁻¹' S) h kM0
  have hKM_nmem {ξ w : ℝ} (h : ξ ∉ S) : K_M (ξ, w) = 0 :=
    Set.indicator_of_notMem (s := Prod.fst ⁻¹' S) h kM0
  have hinner_eval (ξ : ℝ) :
      ∫ x : ℝ, K (x, ξ) = chirpFun (-frftCot α) t * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ w : ℝ, K_M (ξ, w) := by
    by_cases hξS : ξ ∈ S
    · have hξ : ξ ≠ 0 := fun h0 ↦ h0S (h0 ▸ hξS)
      have hrew : (fun x : ℝ ↦ K (x, ξ)) = fun x : ℝ ↦ chirpFun (-frftCot α) t *
          ((((Real.sqrt |ξ|)⁻¹ : ℂ) * ∫ s : ℝ, F s * star (g ((s - x) / ξ))) *
            ((Real.sqrt |ξ|)⁻¹ : ℂ) * g ((t - x) / ξ) * ((ξ ^ 2 : ℝ)⁻¹ : ℂ)) := by
        ext x; rw [hK_mem hξS]; dsimp only [k0]; rw [frwtFullFun_def]
        have hp : (∫ s : ℝ, f s * star (g ((s - x) / ξ)) * chirpFun (frftCot α) s *
              chirpFun (-frftCot α) x) =
            chirpFun (-frftCot α) x * ∫ s : ℝ, F s * star (g ((s - x) / ξ)) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun s ↦ ?_); simp only [F, chirpCLM_apply]; ring
        rw [hp]
        calc _ = chirpFun (-frftCot α) t * (chirpFun (frftCot α) x * chirpFun (-frftCot α) x) *
              ((((Real.sqrt |ξ|)⁻¹ : ℂ) * ∫ s : ℝ, F s * star (g ((s - x) / ξ))) *
                ((Real.sqrt |ξ|)⁻¹ : ℂ) * g ((t - x) / ξ) * ((ξ ^ 2 : ℝ)⁻¹ : ℂ)) := by ring
          _ = _ := by rw [chirpFun_mul_chirpFun_neg, mul_one]
      rw [hrew, integral_const_mul, wavelet_inner_x_integral F g t hξ, mul_assoc]
      congr 2; exact integral_congr_ae (.of_forall fun w ↦ (hKM_mem hξS).symm)
    · simp_rw [hK_nmem hξS, hKM_nmem hξS, integral_zero, mul_zero]
  have hK_M_meas : AEStronglyMeasurable K_M (volume.prod volume) := by
    have hg_meas : Measurable (fun p : ℝ × ℝ ↦ ‖fourierSymm g (p.1 * p.2)‖) := by
      rw [show (fun p : ℝ × ℝ ↦ ‖fourierSymm g (p.1 * p.2)‖) =
        fun p : ℝ × ℝ ↦ ‖fourierSymmCLM g (p.1 * p.2)‖ from funext fun p ↦ by simp]
      exact ((fourierSymmCLM g).continuous.norm.comp
        (continuous_fst.mul continuous_snd)).measurable
    refine Measurable.indicator ?_ (hS.preimage measurable_fst) |>.aestronglyMeasurable
    exact (((fourierSymmCLM F).continuous.measurable.comp measurable_snd).mul
      ((Complex.continuous_exp.comp (by fun_prop)).measurable)).mul
      (Complex.continuous_ofReal.measurable.comp
        ((hg_meas.pow_const 2).div (continuous_abs.measurable.comp measurable_fst)))
  have hae0 : ({0} : Set ℝ)ᶜ ∈ ae volume := mem_ae_iff.mpr (by simp)
  have hkM_norm (ξ w : ℝ) :
      ‖kM0 (ξ, w)‖ = ‖fourierSymmCLM F w‖ * (‖fourierSymm g (ξ * w)‖ ^ 2 / |ξ|) := by
    simp only [kM0, norm_mul]
    rw [mul_assoc (Complex.I : ℂ), ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (abs_nonneg _))]
  have hK_M_int : Integrable K_M (volume.prod volume) := by
    have h_ae_w : ∀ᵐ w : ℝ ∂volume, Integrable (fun ξ : ℝ ↦ K_M (ξ, w)) volume := by
      filter_upwards [hae0] with w hw
      have hw0 : w ≠ 0 := by simpa using hw
      have hmeas_ξ : AEStronglyMeasurable (fun ξ : ℝ ↦ K_M (ξ, w)) volume := by
        rw [show (fun ξ : ℝ ↦ K_M (ξ, w)) = S.indicator (fun ξ : ℝ ↦ kM0 (ξ, w)) from rfl,
          aestronglyMeasurable_indicator_iff hS]
        have hg_c : Continuous (fun ξ : ℝ ↦ ‖fourierSymm g (ξ * w)‖) := by
          rw [show (fun ξ : ℝ ↦ ‖fourierSymm g (ξ * w)‖) =
            fun ξ : ℝ ↦ ‖fourierSymmCLM g (ξ * w)‖ from funext fun ξ ↦ by simp]
          exact (fourierSymmCLM g).continuous.norm.comp (continuous_id.mul continuous_const)
        exact ((measurable_const (a := fourierSymmCLM F w *
          Complex.exp (Complex.I * (t : ℂ) * (w : ℂ))).mul
          (Complex.continuous_ofReal.measurable.comp
            ((hg_c.measurable.pow_const 2).div
              continuous_abs.measurable))).aestronglyMeasurable).restrict
      refine ((integrable_norm_fourierSymm_sq_div_mul hg hw0).const_mul
        ‖fourierSymmCLM F w‖).mono' hmeas_ξ (.of_forall fun ξ ↦ ?_)
      by_cases hξS : ξ ∈ S
      · rw [hKM_mem hξS, hkM_norm]
      · rw [hKM_nmem hξS, norm_zero]
        exact mul_nonneg (norm_nonneg _) (div_nonneg (sq_nonneg _) (abs_nonneg _))
    refine (MeasureTheory.integrable_prod_iff' hK_M_meas).2 ⟨h_ae_w, ?_⟩
    have h_ae_int : (fun w : ℝ ↦ ∫ ξ : ℝ, ‖K_M (ξ, w)‖) =ᵐ[volume]
        fun w : ℝ ↦ ‖fourierSymmCLM F w‖ * c := by
      filter_upwards [hae0] with w hw
      have hw0 : w ≠ 0 := by simpa using hw
      have heq : (fun ξ : ℝ ↦ ‖K_M (ξ, w)‖) = S.indicator (fun ξ : ℝ ↦
          ‖fourierSymmCLM F w‖ * (‖fourierSymm g (ξ * w)‖ ^ 2 / |ξ|)) := by
        ext ξ; by_cases hξ : ξ ∈ S
        · rw [Set.indicator_of_mem hξ, hKM_mem hξ, hkM_norm]
        · rw [Set.indicator_of_notMem hξ, hKM_nmem hξ, norm_zero]
      rw [heq, integral_indicator hS, integral_const_mul, hc w hw0]
    exact (((fourierSymmCLM F).integrable (μ := volume)).norm.mul_const c).congr h_ae_int.symm
  have hw_eval : (fun w : ℝ ↦ ∫ ξ : ℝ, K_M (ξ, w)) =ᵐ[volume]
      fun w : ℝ ↦ (c : ℂ) *
        (fourierSymmCLM F w * Complex.exp (Complex.I * (t : ℂ) * (w : ℂ))) := by
    filter_upwards [hae0] with w hw
    have hw0 : w ≠ 0 := by simpa using hw
    rw [show (fun ξ : ℝ ↦ K_M (ξ, w)) = S.indicator (fun ξ : ℝ ↦ kM0 (ξ, w)) from rfl,
      integral_indicator hS]
    dsimp only [kM0]; rw [integral_const_mul]
    have hreal_c : (∫ ξ in S, (((‖fourierSymm g (ξ * w)‖ ^ 2 / |ξ| : ℝ) : ℂ))) = (c : ℂ) := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm
        ((integrable_norm_fourierSymm_sq_div_mul hg hw0).integrableOn (s := S))
      simpa [Complex.ofRealCLM_apply, hc w hw0] using hcomm
    rw [hreal_c, mul_comm]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  have hinv_F : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ w : ℝ, fourierSymmCLM F w * Complex.exp (Complex.I * (t : ℂ) * (w : ℂ)) = F t := by
    rw [← fourierSymmInv_def, ← fourierSymmInvCLM_apply, fourierSymmInvCLM_fourierSymmCLM]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.integral_prod_symm _ hK_int]
  simp_rw [hinner_eval]
  rw [integral_const_mul,
    MeasureTheory.integral_integral_swap (f := fun ξ w ↦ K_M (ξ, w)) hK_M_int,
    integral_congr_ae hw_eval, integral_const_mul]
  have hr : (2 * Real.pi : ℝ)⁻¹ * Real.sqrt (2 * Real.pi) = (Real.sqrt (2 * Real.pi))⁻¹ := by
    calc (2 * Real.pi : ℝ)⁻¹ * Real.sqrt (2 * Real.pi)
        = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi) := by
            rw [Real.mul_self_sqrt hpi_pos.le]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ := by field_simp [hs_ne]
  calc _ = (c : ℂ) * chirpFun (-frftCot α) t *
        ((((2 * Real.pi : ℝ)⁻¹ * Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ∫ w : ℝ, fourierSymmCLM F w * Complex.exp (Complex.I * (t : ℂ) * (w : ℂ))) := by
        push_cast; ring
    _ = (c : ℂ) * (chirpFun (frftCot α) t * chirpFun (-frftCot α) t) * f t := by
        rw [hr, Complex.ofReal_inv, hinv_F]; simp only [F, chirpCLM_apply]; ring
    _ = (c : ℂ) * f t := by rw [chirpFun_mul_chirpFun_neg, mul_one]

/-- Full-plane wavelet reconstruction formula (`\eqref{reconstructionfw}`) for `Real.sin α ≠ 0`,
`g ∈ 𝓢₀(ℝ)`, and `f ∈ 𝓢(ℝ)`. -/
theorem frwtFull_reconstruction_schwartz {α : ℝ} (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    frwtFullSynthFun α g (fun p ↦ frwtFullFun α g f p.1 p.2) t =
      (waveletAdmissibilityConst g : ℂ) * f t := by
  have hS : MeasurableSet ({ξ : ℝ | ξ ≠ 0}) := isClosed_singleton.isOpen_compl.measurableSet
  have hrec := frwt_reconstruction_schwartz_set hsin hg hS (by simp)
    (waveletAdmissibilityConst g) (fun w hw ↦ ?_) f t
  · rw [frwtFullSynthFun_def]; refine Eq.trans ?_ hrec; congr 2; ext p
    by_cases hp : p.2 ≠ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h,
        Set.indicator_of_mem (s := Prod.snd ⁻¹' {ξ : ℝ | ξ ≠ 0}) hp]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp,
        Set.indicator_of_notMem (s := Prod.snd ⁻¹' {ξ : ℝ | ξ ≠ 0}) hp]
  · rw [show ({ξ : ℝ | ξ ≠ 0} : Set ℝ) = ({0} : Set ℝ)ᶜ from rfl,
      MeasureTheory.setIntegral_compl (measurableSet_singleton 0)
        (integrable_norm_fourierSymm_sq_div_mul hg hw)]
    simp only [MeasureTheory.integral_singleton, abs_zero, div_zero, smul_zero, sub_zero]
    have heq : (fun ξ : ℝ ↦ ‖fourierSymm g (ξ * w)‖ ^ 2 / |ξ|) =
        fun ξ : ℝ ↦ |w| * (‖fourierSymm g (w * ξ)‖ ^ 2 / |w * ξ|) := by
      ext ξ; rw [mul_comm ξ w, abs_mul]; field_simp [abs_ne_zero.mpr hw]
    rw [heq, integral_const_mul,
      Measure.integral_comp_mul_left (fun u ↦ ‖fourierSymm g u‖ ^ 2 / |u|) w,
      smul_eq_mul, abs_inv, waveletAdmissibilityConst_def]
    field_simp [abs_ne_zero.mpr hw]

/-- Half-plane wavelet reconstruction formula (`\eqref{reconstructionfw}`) on `ℝ × ℝ⁺` for
`Real.sin α ≠ 0`, `g ∈ 𝓢₀(ℝ)` with even Fourier norm `∀ w, ‖ℱ g (-w)‖ = ‖ℱ g w‖`. -/
theorem frwt_reconstruction_schwartz_of_even_fourierNorm {α : ℝ} (hsin : Real.sin α ≠ 0)
    {g : 𝓢(ℝ, ℂ)} (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ)
    (heven : ∀ w : ℝ, ‖fourierSymm g (-w)‖ = ‖fourierSymm g w‖) (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    frwtHalfSynthRepairedFun α g (fun p ↦ frwtFun α g f p.1 p.2) t =
      ((waveletAdmissibilityConst g / 2 : ℝ) : ℂ) * f t := by
  let h : ℝ → ℝ := fun u ↦ ‖fourierSymm g u‖ ^ 2 / |u|
  have h_even : ∀ u : ℝ, h (-u) = h u := fun u ↦ by simp [h, heven u, abs_neg]
  have h_ioi : ∫ u in Ioi (0 : ℝ), h u = waveletAdmissibilityConst g / 2 := by
    have heq_iio : ∫ u in Ioi (0 : ℝ), h u = ∫ u in Iio (0 : ℝ), h u := by
      have hsc := Measure.setIntegral_comp_smul volume h (Ioi (0 : ℝ))
        (by norm_num : (-1 : ℝ) ≠ 0)
      have hsm : (-1 : ℝ) • Ioi (0 : ℝ) = Iio (0 : ℝ) := by
        ext y; simp only [Set.mem_smul_set, Set.mem_Ioi, Set.mem_Iio, smul_eq_mul]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ by linarith, fun hy ↦ ⟨-y, by linarith, by linarith⟩⟩
      simp only [hsm, Module.finrank_self, pow_one, inv_neg, inv_one, abs_neg, abs_one,
        smul_eq_mul, one_mul, neg_one_mul, h_even] at hsc
      exact hsc
    have hint := integrable_norm_fourierSymm_sq_div hg
    have hunion : Ioi (0 : ℝ) ∪ Iio (0 : ℝ) = ({0} : Set ℝ)ᶜ := by
      ext u; simp only [mem_union, mem_Ioi, mem_Iio, mem_compl_iff, mem_singleton_iff,
        ne_iff_lt_or_gt]; exact or_comm
    have hsum := MeasureTheory.setIntegral_union (Ioi_disjoint_Iio_same (a := (0 : ℝ)))
      (measurableSet_Iio (a := (0 : ℝ))) (hint.integrableOn (s := Ioi 0))
      (hint.integrableOn (s := Iio 0))
    rw [hunion, MeasureTheory.setIntegral_compl (measurableSet_singleton 0) hint] at hsum
    simp only [MeasureTheory.integral_singleton, abs_zero, div_zero, smul_zero, sub_zero] at hsum
    rw [← heq_iio, ← waveletAdmissibilityConst_def] at hsum; linarith
  have hrec := frwt_reconstruction_schwartz_set hsin hg measurableSet_Ioi
    (Set.notMem_Ioi.mpr le_rfl) (waveletAdmissibilityConst g / 2) (fun w hw ↦ ?_) f t
  · rw [frwtHalfSynthRepairedFun_def]; refine Eq.trans ?_ hrec; congr 2; ext p
    by_cases hp : 0 < p.2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h,
        Set.indicator_of_mem (s := Prod.snd ⁻¹' Ioi (0 : ℝ)) hp,
        frwtFullFun_eq_frwtFun_of_pos _ _ _ _ hp, abs_of_pos hp]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp,
        Set.indicator_of_notMem (s := Prod.snd ⁻¹' Ioi (0 : ℝ)) hp]
  · have hwp : 0 < |w| := abs_pos.mpr hw
    have hfun : EqOn (fun ξ : ℝ ↦ ‖fourierSymm g (ξ * w)‖ ^ 2 / |ξ|)
        (fun ξ : ℝ ↦ |w| * h (|w| * ξ)) (Ioi 0) := fun ξ hξ ↦ by
      have hev : ‖fourierSymm g (ξ * w)‖ = ‖fourierSymm g (|w| * ξ)‖ := by
        rcases le_or_gt 0 w with hw0 | hw0
        · rw [abs_of_nonneg hw0, mul_comm]
        · rw [abs_of_neg hw0, show ξ * w = -(-w * ξ) by ring, heven]
      have hξp : 0 < ξ := hξ
      simp only [h, hev, abs_of_pos hξp, abs_of_pos (mul_pos hwp hξp)]
      field_simp [hwp.ne', hξp.ne']
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi h 0 hwp, smul_eq_mul, mul_zero,
      ← mul_assoc, mul_inv_cancel₀ hwp.ne', one_mul, h_ioi]

end Papers.arxiv_2509_17909
