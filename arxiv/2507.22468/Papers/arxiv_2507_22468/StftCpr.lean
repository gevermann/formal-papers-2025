module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cheng Cheng, Baixiang Wu, Jun Xian, "Conjugate phase retrieval on graphs and with applications in
shift-invariant spaces", arXiv:2507.22468 (v1), https://arxiv.org/abs/2507.22468v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_22468/README.md. -/

public import PaperLib.Analysis.Gabor.ShortTimeFourier
public import Papers.arxiv_2507_22468.BandlimitedL1Cpr
public import Papers.arxiv_2507_22468.GraphCirculant

/-!
# STFT Conjugate Phase Retrieval in Complex Paley–Wiener Spaces

This module formalizes Section 5 of Cheng, Wu, and Xian
(`arXiv:2507.22468v1`) on time-domain conjugate phase retrieval from short-time Fourier transform
(STFT) magnitudes `‖Gabor.stft ψ f x 0‖` for complex-valued Paley–Wiener signals `f ∈ PW²_B` and
real-valued windows `ψ ∈ L²(ℝ)` whose Fourier transform is nonzero almost everywhere on `(-B, B)`.

Rather than assuming `f ⋆ ψ^# ∈ PW¹_B ⊂ PW²_B`, the proofs work directly with the bandlimited
`L¹([-B, B])` Fourier-inverse representation `fourierInvIcc B u` and the `L²` conjugation operator
`conjLp` developed in `BandlimitedL1Basic` and `BandlimitedL1Cpr`, and call
`conjugatePhaseEquiv_of_circulant12Int` directly for three-times-Nyquist retrieval.

## Main declarations

* `Papers.arxiv_2507_22468.stft_zero_freq_eq_integral`,
  `Papers.arxiv_2507_22468.stft_zero_freq_eq_fourierInvIcc`, and
  `Papers.arxiv_2507_22468.stft_translate_sub_zero_freq`: Plancherel and `L¹([-B, B])`
  Fourier-inverse representation of `Gabor.stft ψ f x 0` and its window-difference form.
* `Papers.arxiv_2507_22468.stft_cpr_fourB`,
  `Papers.arxiv_2507_22468.stftFun_cpr_fourB_ae`, and
  `Papers.arxiv_2507_22468.stftFun_cpr_fourB`: four-times-Nyquist STFT conjugate phase retrieval
  with two structured windows (Theorem `\label{thm4}`).
* `Papers.arxiv_2507_22468.stft_cpr_adj`,
  `Papers.arxiv_2507_22468.stftFun_cpr_adj_ae`, and
  `Papers.arxiv_2507_22468.stftFun_cpr_adj`: three-times-Nyquist STFT conjugate phase retrieval
  with three structured windows (Theorem `\label{thm6}`).

## Source correspondence

* Section 5: Theorem 5.1 and Theorem 5.2
  in `arXiv:2507.22468v1`.

## Formalization Notes

Theorems 5.1 and 5.2 hold as stated without modification, and are proved directly via
`fourierInvIcc` rather than via the intermediate claim `f ⋆ ψ^# ∈ PW¹_B ⊂ PW²_B` (see
`README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory Real Set Filter Gabor
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace Papers.arxiv_2507_22468

/-! ### Plancherel and `L¹([-B, B])` Spectral Representations -/

/-- Plancherel representation of the zero-frequency STFT:
`stft ψ f x 0 = ∫ ξ, (𝓕 f ξ) * star (𝓕 ψ ξ) * exp (2π i x ξ)`. -/
theorem stft_zero_freq_eq_integral (ψ f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    stft ψ f x 0 =
      ∫ ξ : ℝ, (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ *
        star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ) *
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
  rw [stft_apply, ← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map,
    fourierTransform_timeFreqShiftLp x 0 ψ,
    show (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) * ((0 : ℝ) : ℂ) = 0 by simp,
    Complex.exp_zero, one_smul, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_timeFreqShiftLp 0 (-x) (Lp.fourierTransformₗᵢ ℝ ℂ ψ)] with ξ hξ
  rw [hξ, timeFreqShiftFun_apply, sub_zero, RCLike.inner_apply, starRingEnd_apply, star_mul']
  have hstar_exp : star (Complex.exp (2 * Real.pi * Complex.I * ((-x : ℝ) : ℂ) * (ξ : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [hstar_exp]
  ring

/-- Spectral `L¹([-B, B])` Fourier-inverse representation of `stft ψ f x 0` when `f ∈ PW²_B`:
`stft ψ f x 0 = fourierInvIcc B (fun ξ ↦ (𝓕 f ξ) * star (𝓕 ψ ξ)) x`. -/
theorem stft_zero_freq_eq_fourierInvIcc {B : ℝ} {ψ f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : Lp.IsPaleyWiener B f) (x : ℝ) :
    stft ψ f x 0 =
      fourierInvIcc B
        (fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ *
          star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ)) (x : ℂ) := by
  rw [stft_zero_freq_eq_integral, fourierInvIcc_apply, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [Lp.isPaleyWiener_iff.mp hf] with ξ hξ
  by_cases hm : ξ ∈ Icc (-B) B
  · rw [Set.indicator_of_mem hm]
  · have hlt : B < |ξ| := by
      by_cases hB : 0 ≤ B
      · rw [mem_Icc, ← abs_le] at hm; exact lt_of_not_ge hm
      · exact lt_of_lt_of_le (lt_of_not_ge hB) (abs_nonneg ξ)
    rw [Set.indicator_of_notMem hm, hξ hlt, zero_mul, zero_mul]

/-- Shifting the window by `translateLp c ψ - ψ` turns `stft · f x 0` into the finite
difference `stft ψ f (x + c) 0 - stft ψ f x 0`. -/
theorem stft_translate_sub_zero_freq (ψ f : Lp ℂ 2 (volume : Measure ℝ)) (c x : ℝ) :
    stft (translateLp c ψ - ψ) f x 0 = stft ψ f (x + c) 0 - stft ψ f x 0 := by
  rw [stft_sub_left]
  congr 1
  simp only [stft_apply, timeFreqShiftLp_apply, modulateLp_zero, ← translateLp_add]

/-- For `ψ, f ∈ L²(ℝ, ℂ)`, the product `(𝓕 f) · star (𝓕 ψ)` is integrable on `[-B, B]`. -/
lemma integrableOn_fourier_mul_star_Icc (B : ℝ) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) :
    IntegrableOn
      (fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ *
        star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ))
      (Icc (-B) B) volume := by
  have hf2 : MemLp (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) 2 volume := Lp.memLp _
  have hψ2 : MemLp (fun ξ : ℝ ↦ star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ)) 2 volume :=
    (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ ψ)).norm.mono'
      (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (.of_forall fun ξ ↦ by simp)
  exact (hf2.integrable_mul hψ2).integrableOn

private lemma stft_div_fourier_window {B : ℝ}
    {ψ f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hψ_real : ∀ᵐ t ∂volume, star ((ψ : ℝ → ℂ) t) = (ψ : ℝ → ℂ) t)
    (hψ_ne : ∀ᵐ ξ ∂volume.restrict (Ioo (-B) B),
      (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ ≠ 0)
    (hf : Lp.IsPaleyWiener B f) (hg : Lp.IsPaleyWiener B g)
    (hspec : ∃ α : ℝ,
      ((fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ *
        star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ)) =ᵐ[volume.restrict (Icc (-B) B)]
        fun ξ : ℝ ↦ Complex.exp (Complex.I * (α : ℂ)) *
          ((Lp.fourierTransformₗᵢ ℝ ℂ g : ℝ → ℂ) ξ *
            star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ))) ∨
      ((fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ *
        star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ)) =ᵐ[volume.restrict (Icc (-B) B)]
        fun ξ : ℝ ↦ Complex.exp (Complex.I * (α : ℂ)) *
          star ((Lp.fourierTransformₗᵢ ℝ ℂ g : ℝ → ℂ) (-ξ) *
            star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) (-ξ))))) :
    ∃ α : ℝ,
      f = Complex.exp (Complex.I * (α : ℂ)) • g ∨
      f = Complex.exp (Complex.I * (α : ℂ)) • conjLp g := by
  have hψ_ne_Icc : ∀ᵐ ξ ∂volume.restrict (Icc (-B) B),
      (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ ≠ 0 := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  obtain ⟨α, h | h⟩ := hspec
  · refine ⟨α, Or.inl ?_⟩
    apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
    refine Lp.ext ?_
    have hIcc : (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) =ᵐ[volume.restrict (Icc (-B) B)]
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.exp (Complex.I * (α : ℂ)) • g) : ℝ → ℂ) := by
      have hsm := Lp.coeFn_smul (Complex.exp (Complex.I * (α : ℂ)))
        (Lp.fourierTransformₗᵢ ℝ ℂ g)
      rw [← map_smul] at hsm
      filter_upwards [h, hψ_ne_Icc, ae_restrict_of_ae hsm] with ξ hξ hne hsmξ
      have hmul : (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ *
          star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ) =
          (Complex.exp (Complex.I * (α : ℂ)) *
            (Lp.fourierTransformₗᵢ ℝ ℂ g : ℝ → ℂ) ξ) *
            star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ) := by
        simpa [mul_assoc] using hξ
      have hdiv := mul_right_cancel₀ (by simpa using hne) hmul
      rw [hsmξ, Pi.smul_apply, smul_eq_mul]
      exact hdiv
    have hsm_pw : Lp.IsPaleyWiener B (Complex.exp (Complex.I * (α : ℂ)) • g) :=
      hg.smul (Complex.exp (Complex.I * (α : ℂ)))
    have hcomp : ∀ᵐ ξ ∂volume.restrict (Icc (-B) B)ᶜ,
        (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ =
          (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.exp (Complex.I * (α : ℂ)) • g) : ℝ → ℂ) ξ := by
      filter_upwards [ae_restrict_of_ae (Lp.isPaleyWiener_iff.mp hf),
        ae_restrict_of_ae (Lp.isPaleyWiener_iff.mp hsm_pw),
        ae_restrict_mem measurableSet_Icc.compl] with ξ h1 h2 hm
      have hlt : B < |ξ| := by
        rw [Set.mem_compl_iff, mem_Icc, ← abs_le] at hm; exact lt_of_not_ge hm
      rw [h1 hlt, h2 hlt]
    exact ae_of_ae_restrict_of_ae_restrict_compl (Icc (-B) B) hIcc hcomp
  · refine ⟨α, Or.inr ?_⟩
    apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
    refine Lp.ext ?_
    have hψ_herm := fourierTransform_neg_of_real_ae hψ_real
    have hFg_conj := fourierTransform_conjLp_ae g
    have hsm := Lp.coeFn_smul (Complex.exp (Complex.I * (α : ℂ)))
      (Lp.fourierTransformₗᵢ ℝ ℂ (conjLp g))
    rw [← map_smul] at hsm
    have hIcc : (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) =ᵐ[volume.restrict (Icc (-B) B)]
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.exp (Complex.I * (α : ℂ)) • conjLp g) : ℝ → ℂ) := by
      filter_upwards [h, hψ_ne_Icc, ae_restrict_of_ae hψ_herm, ae_restrict_of_ae hFg_conj,
        ae_restrict_of_ae hsm] with ξ hξ hne hherm hcg hsmξ
      simp only [star_mul', star_star] at hξ
      rw [hherm] at hξ
      have hmul : (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ *
          star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ) =
          (Complex.exp (Complex.I * (α : ℂ)) *
            star ((Lp.fourierTransformₗᵢ ℝ ℂ g : ℝ → ℂ) (-ξ))) *
            star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ) := by
        calc (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ *
              star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ)
            = Complex.exp (Complex.I * (α : ℂ)) *
                (star ((Lp.fourierTransformₗᵢ ℝ ℂ g : ℝ → ℂ) (-ξ)) *
                  star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ)) := hξ
          _ = _ := by ring
      have hdiv := mul_right_cancel₀ (by simpa using hne) hmul
      rw [hsmξ, Pi.smul_apply, smul_eq_mul, hcg, hdiv]
    have hconj_pw : Lp.IsPaleyWiener B (conjLp g) := by
      rw [Lp.isPaleyWiener_iff]
      have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
      filter_upwards [hFg_conj, hqmp.ae (Lp.isPaleyWiener_iff.mp hg)] with ξ h1 h2 hlt
      rw [h1, h2 (by rwa [abs_neg]), star_zero]
    have hsm_pw : Lp.IsPaleyWiener B (Complex.exp (Complex.I * (α : ℂ)) • conjLp g) :=
      hconj_pw.smul (Complex.exp (Complex.I * (α : ℂ)))
    have hcomp : ∀ᵐ ξ ∂volume.restrict (Icc (-B) B)ᶜ,
        (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ =
          (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.exp (Complex.I * (α : ℂ)) • conjLp g) :
            ℝ → ℂ) ξ := by
      filter_upwards [ae_restrict_of_ae (Lp.isPaleyWiener_iff.mp hf),
        ae_restrict_of_ae (Lp.isPaleyWiener_iff.mp hsm_pw),
        ae_restrict_mem measurableSet_Icc.compl] with ξ h1 h2 hm
      have hlt : B < |ξ| := by
        rw [Set.mem_compl_iff, mem_Icc, ← abs_le] at hm; exact lt_of_not_ge hm
      rw [h1 hlt, h2 hlt]
    exact ae_of_ae_restrict_of_ae_restrict_compl (Icc (-B) B) hIcc hcomp

/-! ### Four-Times-Nyquist STFT Conjugate Phase Retrieval (Theorem 5.1 `\label{thm4}`) -/

/-- **Four-times-Nyquist STFT conjugate phase retrieval (`L²` form)**:
if `0 < B`, `0 < c ≤ (2B)⁻¹`, `x₀ ∈ ℝ`, `ψ ∈ L²(ℝ)` is real-valued a.e. with `(𝓕 ψ) ξ ≠ 0` a.e.
on `(-B, B)`, and `f, g ∈ PW²_B` have matching magnitudes `‖stft ψ · (x₀ + n / (4B)) 0‖` and
`‖stft (translateLp c ψ - ψ) · (x₀ + n / (4B)) 0‖` for all `n ∈ ℤ`, then `f = e^{iα} g` or
`f = e^{iα} conjLp g` for some `α ∈ ℝ`. -/
theorem stft_cpr_fourB {B c : ℝ} (hB : 0 < B) (hc : 0 < c) (hcB : c ≤ 1 / (2 * B)) (x₀ : ℝ)
    {ψ f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hψ_real : ∀ᵐ t ∂volume, star ((ψ : ℝ → ℂ) t) = (ψ : ℝ → ℂ) t)
    (hψ_ne : ∀ᵐ ξ ∂volume.restrict (Ioo (-B) B),
      (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ ≠ 0)
    (hf : Lp.IsPaleyWiener B f) (hg : Lp.IsPaleyWiener B g)
    (hnorm : ∀ n : ℤ,
      ‖stft ψ f (x₀ + (n : ℝ) / (4 * B)) 0‖ = ‖stft ψ g (x₀ + (n : ℝ) / (4 * B)) 0‖)
    (hdiff : ∀ n : ℤ,
      ‖stft (translateLp c ψ - ψ) f (x₀ + (n : ℝ) / (4 * B)) 0‖ =
        ‖stft (translateLp c ψ - ψ) g (x₀ + (n : ℝ) / (4 * B)) 0‖) :
    ∃ α : ℝ,
      f = Complex.exp (Complex.I * (α : ℂ)) • g ∨
      f = Complex.exp (Complex.I * (α : ℂ)) • conjLp g := by
  let u : ℝ → ℂ := fun ξ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ *
    star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ)
  let v : ℝ → ℂ := fun ξ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ g : ℝ → ℂ) ξ *
    star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ)
  have hu_int : IntegrableOn u (Icc (-B) B) volume := integrableOn_fourier_mul_star_Icc B ψ f
  have hv_int : IntegrableOn v (Icc (-B) B) volume := integrableOn_fourier_mul_star_Icc B ψ g
  have hnorm' : ∀ n : ℤ,
      ‖fourierInvIcc B u ((x₀ + (n : ℝ) / (4 * B) : ℝ) : ℂ)‖ =
        ‖fourierInvIcc B v ((x₀ + (n : ℝ) / (4 * B) : ℝ) : ℂ)‖ := fun n ↦ by
    rw [← stft_zero_freq_eq_fourierInvIcc hf, ← stft_zero_freq_eq_fourierInvIcc hg]
    exact hnorm n
  have hdiff' : ∀ n : ℤ,
      ‖fourierInvIcc B u ((x₀ + (n : ℝ) / (4 * B) + c : ℝ) : ℂ) -
          fourierInvIcc B u ((x₀ + (n : ℝ) / (4 * B) : ℝ) : ℂ)‖ =
        ‖fourierInvIcc B v ((x₀ + (n : ℝ) / (4 * B) + c : ℝ) : ℂ) -
          fourierInvIcc B v ((x₀ + (n : ℝ) / (4 * B) : ℝ) : ℂ)‖ := fun n ↦ by
    rw [← stft_zero_freq_eq_fourierInvIcc hf, ← stft_zero_freq_eq_fourierInvIcc hf,
      ← stft_zero_freq_eq_fourierInvIcc hg, ← stft_zero_freq_eq_fourierInvIcc hg,
      ← stft_translate_sub_zero_freq ψ f c, ← stft_translate_sub_zero_freq ψ g c]
    exact hdiff n
  exact stft_div_fourier_window hψ_real hψ_ne hf hg
    (fourierInvIcc_conjugatePhaseEquiv_of_shifted_fourB_samples hB hc hcB x₀ hu_int hv_int
      hnorm' hdiff')

/-- **Four-times-Nyquist STFT conjugate phase retrieval (pointwise `stftFun`, a.e. equality)**:
for a real-valued window `ψ : ℝ → ℝ` with `ψ ∈ L²(ℝ)` and `(𝓕 ψ) ξ ≠ 0` a.e. on `(-B, B)`, any
`f, g ∈ PW²_B` with matching `stftFun` magnitudes on `x₀ + (4B)⁻¹ ℤ` for windows `ψ` and
`ψ(· - c) - ψ(·)` satisfy `f =ᵐ e^{iα} g` or `f =ᵐ e^{iα} star g`. -/
theorem stftFun_cpr_fourB_ae {B c : ℝ} (hB : 0 < B) (hc : 0 < c) (hcB : c ≤ 1 / (2 * B))
    (x₀ : ℝ) {ψ : ℝ → ℝ} (hψ : MemLp (fun t : ℝ ↦ (ψ t : ℂ)) 2 volume)
    (hψ_ne : ∀ᵐ ξ ∂volume.restrict (Ioo (-B) B),
      (Lp.fourierTransformₗᵢ ℝ ℂ (hψ.toLp (fun t : ℝ ↦ (ψ t : ℂ))) : ℝ → ℂ) ξ ≠ 0)
    {f g : ℝ → ℂ} (hf : IsPaleyWiener B f) (hg : IsPaleyWiener B g)
    (hnorm : ∀ n : ℤ,
      ‖stftFun (fun t : ℝ ↦ (ψ t : ℂ)) f (x₀ + (n : ℝ) / (4 * B)) 0‖ =
        ‖stftFun (fun t : ℝ ↦ (ψ t : ℂ)) g (x₀ + (n : ℝ) / (4 * B)) 0‖)
    (hdiff : ∀ n : ℤ,
      ‖stftFun (fun t : ℝ ↦ (ψ (t - c) - ψ t : ℂ)) f (x₀ + (n : ℝ) / (4 * B)) 0‖ =
        ‖stftFun (fun t : ℝ ↦ (ψ (t - c) - ψ t : ℂ)) g (x₀ + (n : ℝ) / (4 * B)) 0‖) :
    ∃ α : ℝ,
      (f =ᵐ[volume] fun x : ℝ ↦ Complex.exp (Complex.I * (α : ℂ)) * g x) ∨
      (f =ᵐ[volume] fun x : ℝ ↦ Complex.exp (Complex.I * (α : ℂ)) * star (g x)) := by
  let ψC : ℝ → ℂ := fun t ↦ (ψ t : ℂ)
  let ψLp : Lp ℂ 2 (volume : Measure ℝ) := hψ.toLp ψC
  have hψ_real : ∀ᵐ t ∂volume, star ((ψLp : ℝ → ℂ) t) = (ψLp : ℝ → ℂ) t := by
    filter_upwards [hψ.coeFn_toLp] with t ht
    rw [ht]
    simp
  have htr_sub : ∀ (h : ℝ → ℂ) (hh : MemLp h 2 volume) (x : ℝ),
      stft (translateLp c ψLp - ψLp) (hh.toLp h) x 0 =
        stftFun (fun t : ℝ ↦ (ψ (t - c) - ψ t : ℂ)) h x 0 := by
    intro h hh x
    rw [stft_translate_sub_zero_freq, stft_toLp_eq_stftFun hψ hh, stft_toLp_eq_stftFun hψ hh,
      stftFun_apply, stftFun_apply, stftFun_apply]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hψ_sub_int : Integrable (fun t : ℝ ↦ h t * star (ψC (t - (x + c)))) volume :=
      hh.integrable_mul
        ((hψ.comp_measurePreserving (measurePreserving_sub_right volume (x + c))).norm.mono'
          (continuous_star.comp_aestronglyMeasurable
            (hψ.comp_measurePreserving
              (measurePreserving_sub_right volume (x + c))).aestronglyMeasurable)
          (.of_forall fun t ↦ by simp [ψC]))
    have hψ_int : Integrable (fun t : ℝ ↦ h t * star (ψC (t - x))) volume :=
      hh.integrable_mul
        ((hψ.comp_measurePreserving (measurePreserving_sub_right volume x)).norm.mono'
          (continuous_star.comp_aestronglyMeasurable
            (hψ.comp_measurePreserving (measurePreserving_sub_right volume x)).aestronglyMeasurable)
          (.of_forall fun t ↦ by simp [ψC]))
    rw [← integral_sub hψ_sub_int hψ_int]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [ψC, Complex.star_def, map_sub, Complex.conj_ofReal]
    rw [show t - (x + c) = t - x - c by ring]
    ring
  obtain ⟨α, h | h⟩ := stft_cpr_fourB hB hc hcB x₀ hψ_real hψ_ne
    hf.lp_isPaleyWiener hg.lp_isPaleyWiener
    (fun n ↦ by
      rw [stft_toLp_eq_stftFun hψ hf.memLp_two, stft_toLp_eq_stftFun hψ hg.memLp_two]
      exact hnorm n)
    (fun n ↦ by
      rw [htr_sub f hf.memLp_two, htr_sub g hg.memLp_two]
      exact hdiff n)
  · refine ⟨α, Or.inl ?_⟩
    have hae := Lp.ext_iff.mp h
    filter_upwards [hf.memLp_two.coeFn_toLp, hae,
      Lp.coeFn_smul (Complex.exp (Complex.I * (α : ℂ))) (hg.memLp_two.toLp g),
      hg.memLp_two.coeFn_toLp] with x h1 h2 h3 h4
    rw [← h1, h2, h3, Pi.smul_apply, smul_eq_mul, h4]
  · refine ⟨α, Or.inr ?_⟩
    have hae := Lp.ext_iff.mp h
    filter_upwards [hf.memLp_two.coeFn_toLp, hae,
      Lp.coeFn_smul (Complex.exp (Complex.I * (α : ℂ))) (conjLp (hg.memLp_two.toLp g)),
      coeFn_conjLp (hg.memLp_two.toLp g), hg.memLp_two.coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [← h1, h2, h3, Pi.smul_apply, smul_eq_mul, h4, h5]

/-- **Four-times-Nyquist STFT conjugate phase retrieval (pointwise `stftFun`, continuous)**:
everywhere equality version of `stftFun_cpr_fourB_ae` returning `ConjugatePhaseEquiv f g` when
`f` and `g` are continuous. -/
theorem stftFun_cpr_fourB {B c : ℝ} (hB : 0 < B) (hc : 0 < c) (hcB : c ≤ 1 / (2 * B))
    (x₀ : ℝ) {ψ : ℝ → ℝ} (hψ : MemLp (fun t : ℝ ↦ (ψ t : ℂ)) 2 volume)
    (hψ_ne : ∀ᵐ ξ ∂volume.restrict (Ioo (-B) B),
      (Lp.fourierTransformₗᵢ ℝ ℂ (hψ.toLp (fun t : ℝ ↦ (ψ t : ℂ))) : ℝ → ℂ) ξ ≠ 0)
    {f g : ℝ → ℂ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : IsPaleyWiener B f) (hg : IsPaleyWiener B g)
    (hnorm : ∀ n : ℤ,
      ‖stftFun (fun t : ℝ ↦ (ψ t : ℂ)) f (x₀ + (n : ℝ) / (4 * B)) 0‖ =
        ‖stftFun (fun t : ℝ ↦ (ψ t : ℂ)) g (x₀ + (n : ℝ) / (4 * B)) 0‖)
    (hdiff : ∀ n : ℤ,
      ‖stftFun (fun t : ℝ ↦ (ψ (t - c) - ψ t : ℂ)) f (x₀ + (n : ℝ) / (4 * B)) 0‖ =
        ‖stftFun (fun t : ℝ ↦ (ψ (t - c) - ψ t : ℂ)) g (x₀ + (n : ℝ) / (4 * B)) 0‖) :
    ConjugatePhaseEquiv f g := by
  rw [conjugatePhaseEquiv_iff]
  obtain ⟨α, h | h⟩ := stftFun_cpr_fourB_ae hB hc hcB x₀ hψ hψ_ne hf hg hnorm hdiff
  · exact ⟨α, Or.inl fun x ↦
      congrFun ((hf_cont.ae_eq_iff_eq volume (continuous_const.mul hg_cont)).mp h) x⟩
  · exact ⟨α, Or.inr fun x ↦
      congrFun ((hf_cont.ae_eq_iff_eq volume
        (continuous_const.mul (Complex.conjCLE.continuous.comp hg_cont))).mp h) x⟩

/-! ### Three-Times-Nyquist STFT Conjugate Phase Retrieval (Theorem 5.2 `\label{thm6}`) -/

/-- **Three-times-Nyquist STFT conjugate phase retrieval (`L²` form)**:
if `0 < B`, `x₀ ∈ ℝ`, `ψ ∈ L²(ℝ)` is real-valued a.e. with `(𝓕 ψ) ξ ≠ 0` a.e. on `(-B, B)`,
`f ∈ PW²_B` satisfies adjacent non-collinearity of `stft ψ f (x₀ + n / (2B)) 0`, and `g ∈ PW²_B`
has matching magnitudes for windows `ψ`, `ψ(· - (2B)⁻¹) - ψ(·)`, and `ψ(· - B⁻¹) - ψ(·)` on
`x₀ + (2B)⁻¹ ℤ`, then `f = e^{iα} g` or `f = e^{iα} conjLp g` for some `α ∈ ℝ`. -/
theorem stft_cpr_adj {B : ℝ} (hB : 0 < B) (x₀ : ℝ) {ψ f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hψ_real : ∀ᵐ t ∂volume, star ((ψ : ℝ → ℂ) t) = (ψ : ℝ → ℂ) t)
    (hψ_ne : ∀ᵐ ξ ∂volume.restrict (Ioo (-B) B),
      (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ ≠ 0)
    (hf : Lp.IsPaleyWiener B f) (hg : Lp.IsPaleyWiener B g)
    (hnc : ∀ n : ℤ,
      NonCollinear (stft ψ f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B)) 0)
        (stft ψ f (x₀ + (n : ℝ) / (2 * B)) 0))
    (hnorm : ∀ n : ℤ,
      ‖stft ψ f (x₀ + (n : ℝ) / (2 * B)) 0‖ = ‖stft ψ g (x₀ + (n : ℝ) / (2 * B)) 0‖)
    (hd1 : ∀ n : ℤ,
      ‖stft (translateLp (1 / (2 * B)) ψ - ψ) f (x₀ + (n : ℝ) / (2 * B)) 0‖ =
        ‖stft (translateLp (1 / (2 * B)) ψ - ψ) g (x₀ + (n : ℝ) / (2 * B)) 0‖)
    (hd2 : ∀ n : ℤ,
      ‖stft (translateLp (1 / B) ψ - ψ) f (x₀ + (n : ℝ) / (2 * B)) 0‖ =
        ‖stft (translateLp (1 / B) ψ - ψ) g (x₀ + (n : ℝ) / (2 * B)) 0‖) :
    ∃ α : ℝ,
      f = Complex.exp (Complex.I * (α : ℂ)) • g ∨
      f = Complex.exp (Complex.I * (α : ℂ)) • conjLp g := by
  let a : ℤ → ℂ := fun n ↦ stft ψ f (x₀ + (n : ℝ) / (2 * B)) 0
  let b : ℤ → ℂ := fun n ↦ stft ψ g (x₀ + (n : ℝ) / (2 * B)) 0
  have hd1' : ∀ n : ℤ, ‖a (n + 1) - a n‖ = ‖b (n + 1) - b n‖ := fun n ↦ by
    have hshift : x₀ + (n : ℝ) / (2 * B) + 1 / (2 * B) =
        x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B) := by push_cast; ring
    have h1 := hd1 n
    rw [stft_translate_sub_zero_freq, stft_translate_sub_zero_freq, hshift] at h1
    exact h1
  have hd2' : ∀ n : ℤ, ‖a (n + 2) - a n‖ = ‖b (n + 2) - b n‖ := fun n ↦ by
    have hshift : x₀ + (n : ℝ) / (2 * B) + 1 / B =
        x₀ + ((n + 2 : ℤ) : ℝ) / (2 * B) := by
      push_cast; field_simp [hB.ne']; ring
    have h2 := hd2 n
    rw [stft_translate_sub_zero_freq, stft_translate_sub_zero_freq, hshift] at h2
    exact h2
  have hdiff_graph : ∀ {n m : ℤ}, circulant12Int.Adj n m → ‖a n - a m‖ = ‖b n - b m‖ := by
    intro n m hnm
    rw [circulant12Int_adj_iff] at hnm
    rcases hnm.2 with h | h | h | h
    · have hm : m = n + 1 := by omega
      subst hm
      rw [norm_sub_rev (a n), norm_sub_rev (b n)]
      exact hd1' n
    · have hn : n = m + 1 := by omega
      subst hn
      exact hd1' m
    · have hm : m = n + 2 := by omega
      subst hm
      rw [norm_sub_rev (a n), norm_sub_rev (b n)]
      exact hd2' n
    · have hn : n = m + 2 := by omega
      subst hn
      exact hd2' m
  have hcpe := conjugatePhaseEquiv_of_circulant12Int (f := a) (g := b)
    (fun n ↦ (hnc n).symm) hnorm hdiff_graph
  rw [conjugatePhaseEquiv_iff] at hcpe
  obtain ⟨α, hseq | hseq⟩ := hcpe
  · let u : ℝ → ℂ := fun ξ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ *
      star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ)
    let v : ℝ → ℂ := fun ξ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ g : ℝ → ℂ) ξ *
      star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ)
    have hu_int : IntegrableOn u (Icc (-B) B) volume := integrableOn_fourier_mul_star_Icc B ψ f
    have hv_int : IntegrableOn v (Icc (-B) B) volume := integrableOn_fourier_mul_star_Icc B ψ g
    let c : ℂ := Complex.exp (Complex.I * (α : ℂ))
    have hdiff_zero : (u - fun ξ ↦ c * v ξ) =ᵐ[volume.restrict (Icc (-B) B)] 0 := by
      refine fourierInvIcc_eq_zero_of_shifted_samples_eq_zero hB x₀
        (hu_int.sub (hv_int.const_mul c)) fun n ↦ ?_
      have hsplit : fourierInvIcc B (u - fun ξ ↦ c * v ξ) ((x₀ + (n : ℝ) / (2 * B) : ℝ) : ℂ) =
          fourierInvIcc B u ((x₀ + (n : ℝ) / (2 * B) : ℝ) : ℂ) -
            c * fourierInvIcc B v ((x₀ + (n : ℝ) / (2 * B) : ℝ) : ℂ) := by
        rw [fourierInvIcc_apply]
        change ∫ ξ in Icc (-B) B,
            (u ξ - c * v ξ) * Complex.exp (2 * Real.pi * Complex.I *
              ((x₀ + (n : ℝ) / (2 * B) : ℝ) : ℂ) * (ξ : ℂ)) = _
        simp_rw [sub_mul]
        simp_rw [mul_assoc c]
        rw [integral_sub (integrableOn_mul_exp hu_int _)
          ((integrableOn_mul_exp hv_int _).const_mul c), integral_const_mul]
        simp only [fourierInvIcc_apply]
      rw [hsplit, ← stft_zero_freq_eq_fourierInvIcc hf, ← stft_zero_freq_eq_fourierInvIcc hg]
      exact sub_eq_zero.mpr (hseq n)
    have hdiff_eq : u =ᵐ[volume.restrict (Icc (-B) B)] fun ξ ↦ c * v ξ := by
      filter_upwards [hdiff_zero] with ξ hξ
      exact sub_eq_zero.mp hξ
    exact stft_div_fourier_window hψ_real hψ_ne hf hg ⟨α, Or.inl hdiff_eq⟩
  · let u : ℝ → ℂ := fun ξ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ *
      star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ)
    let vs : ℝ → ℂ := fun ξ ↦ star ((Lp.fourierTransformₗᵢ ℝ ℂ g : ℝ → ℂ) (-ξ) *
      star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) (-ξ)))
    have hu_int : IntegrableOn u (Icc (-B) B) volume := integrableOn_fourier_mul_star_Icc B ψ f
    have hv_int : IntegrableOn (fun ξ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ g : ℝ → ℂ) ξ *
        star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ)) (Icc (-B) B) volume :=
      integrableOn_fourier_mul_star_Icc B ψ g
    have hvs_int : IntegrableOn vs (Icc (-B) B) volume := by
      have hv_full : Integrable ((Icc (-B) B).indicator fun ξ ↦
          (Lp.fourierTransformₗᵢ ℝ ℂ g : ℝ → ℂ) ξ *
            star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ)) volume :=
        hv_int.integrable_indicator measurableSet_Icc
      have hneg : Integrable (fun ξ : ℝ ↦ star (((Icc (-B) B).indicator fun ξ ↦
          (Lp.fourierTransformₗᵢ ℝ ℂ g : ℝ → ℂ) ξ *
            star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ)) (-ξ))) volume :=
        hv_full.comp_neg.norm.mono'
          (continuous_star.comp_aestronglyMeasurable hv_full.comp_neg.aestronglyMeasurable)
          (.of_forall fun ξ ↦ by simp)
      refine hneg.integrableOn.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Icc
      have hneg_mem : -ξ ∈ Icc (-B) B := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
      simp [vs, Set.indicator_of_mem hneg_mem]
    let c : ℂ := Complex.exp (Complex.I * (α : ℂ))
    have hG_star : ∀ x : ℝ, star (stft ψ g x 0) = fourierInvIcc B vs (x : ℂ) := fun x ↦ by
      rw [stft_zero_freq_eq_fourierInvIcc hg, fourierInvIcc_apply, fourierInvIcc_apply,
        ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
        ← integral_neg_eq_self]
      change (starRingEnd ℂ) _ = _
      rw [← Complex.conjCLE_apply, ← Complex.conjCLE.integral_comp_comm]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [vs, Complex.conjCLE_apply, map_mul, Complex.star_def]
      by_cases hξ : ξ ∈ Icc (-B) B
      · have hneg : -ξ ∈ Icc (-B) B := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
        simp only [Set.indicator_of_mem hξ, Set.indicator_of_mem hneg, map_mul]
        congr 2
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
        push_cast
        ring
      · have hneg : -ξ ∉ Icc (-B) B := by
          intro hm; apply hξ; exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
        simp [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hneg]
    have hdiff_zero : (u - fun ξ ↦ c * vs ξ) =ᵐ[volume.restrict (Icc (-B) B)] 0 := by
      refine fourierInvIcc_eq_zero_of_shifted_samples_eq_zero hB x₀
        (hu_int.sub (hvs_int.const_mul c)) fun n ↦ ?_
      have hsplit : fourierInvIcc B (u - fun ξ ↦ c * vs ξ) ((x₀ + (n : ℝ) / (2 * B) : ℝ) : ℂ) =
          fourierInvIcc B u ((x₀ + (n : ℝ) / (2 * B) : ℝ) : ℂ) -
            c * fourierInvIcc B vs ((x₀ + (n : ℝ) / (2 * B) : ℝ) : ℂ) := by
        rw [fourierInvIcc_apply]
        change ∫ ξ in Icc (-B) B,
            (u ξ - c * vs ξ) * Complex.exp (2 * Real.pi * Complex.I *
              ((x₀ + (n : ℝ) / (2 * B) : ℝ) : ℂ) * (ξ : ℂ)) = _
        simp_rw [sub_mul]
        simp_rw [mul_assoc c]
        rw [integral_sub (integrableOn_mul_exp hu_int _)
          ((integrableOn_mul_exp hvs_int _).const_mul c), integral_const_mul]
        simp only [fourierInvIcc_apply]
      rw [hsplit, ← stft_zero_freq_eq_fourierInvIcc hf, ← hG_star]
      exact sub_eq_zero.mpr (hseq n)
    have hdiff_eq : u =ᵐ[volume.restrict (Icc (-B) B)] fun ξ ↦ c * vs ξ := by
      filter_upwards [hdiff_zero] with ξ hξ
      exact sub_eq_zero.mp hξ
    exact stft_div_fourier_window hψ_real hψ_ne hf hg ⟨α, Or.inr hdiff_eq⟩

/-- **Three-times-Nyquist STFT conjugate phase retrieval (pointwise `stftFun`, a.e. equality)**:
for a real-valued window `ψ : ℝ → ℝ` with `ψ ∈ L²(ℝ)` and `(𝓕 ψ) ξ ≠ 0` a.e. on `(-B, B)`, any
`f, g ∈ PW²_B` satisfying adjacent non-collinearity of `stftFun ψ f (x₀ + n / (2B)) 0` and
matching magnitudes for windows `ψ`, `ψ(· - (2B)⁻¹) - ψ(·)`, and `ψ(· - B⁻¹) - ψ(·)` on
`x₀ + (2B)⁻¹ ℤ` satisfy `f =ᵐ e^{iα} g` or `f =ᵐ e^{iα} star g`. -/
theorem stftFun_cpr_adj_ae {B : ℝ} (hB : 0 < B) (x₀ : ℝ) {ψ : ℝ → ℝ}
    (hψ : MemLp (fun t : ℝ ↦ (ψ t : ℂ)) 2 volume)
    (hψ_ne : ∀ᵐ ξ ∂volume.restrict (Ioo (-B) B),
      (Lp.fourierTransformₗᵢ ℝ ℂ (hψ.toLp (fun t : ℝ ↦ (ψ t : ℂ))) : ℝ → ℂ) ξ ≠ 0)
    {f g : ℝ → ℂ} (hf : IsPaleyWiener B f) (hg : IsPaleyWiener B g)
    (hnc : ∀ n : ℤ,
      NonCollinear (stftFun (fun t : ℝ ↦ (ψ t : ℂ)) f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B)) 0)
        (stftFun (fun t : ℝ ↦ (ψ t : ℂ)) f (x₀ + (n : ℝ) / (2 * B)) 0))
    (hnorm : ∀ n : ℤ,
      ‖stftFun (fun t : ℝ ↦ (ψ t : ℂ)) f (x₀ + (n : ℝ) / (2 * B)) 0‖ =
        ‖stftFun (fun t : ℝ ↦ (ψ t : ℂ)) g (x₀ + (n : ℝ) / (2 * B)) 0‖)
    (hd1 : ∀ n : ℤ,
      ‖stftFun (fun t : ℝ ↦ (ψ (t - 1 / (2 * B)) - ψ t : ℂ)) f (x₀ + (n : ℝ) / (2 * B)) 0‖ =
        ‖stftFun (fun t : ℝ ↦ (ψ (t - 1 / (2 * B)) - ψ t : ℂ)) g (x₀ + (n : ℝ) / (2 * B)) 0‖)
    (hd2 : ∀ n : ℤ,
      ‖stftFun (fun t : ℝ ↦ (ψ (t - 1 / B) - ψ t : ℂ)) f (x₀ + (n : ℝ) / (2 * B)) 0‖ =
        ‖stftFun (fun t : ℝ ↦ (ψ (t - 1 / B) - ψ t : ℂ)) g (x₀ + (n : ℝ) / (2 * B)) 0‖) :
    ∃ α : ℝ,
      (f =ᵐ[volume] fun x : ℝ ↦ Complex.exp (Complex.I * (α : ℂ)) * g x) ∨
      (f =ᵐ[volume] fun x : ℝ ↦ Complex.exp (Complex.I * (α : ℂ)) * star (g x)) := by
  let ψC : ℝ → ℂ := fun t ↦ (ψ t : ℂ)
  let ψLp : Lp ℂ 2 (volume : Measure ℝ) := hψ.toLp ψC
  have hψ_real : ∀ᵐ t ∂volume, star ((ψLp : ℝ → ℂ) t) = (ψLp : ℝ → ℂ) t := by
    filter_upwards [hψ.coeFn_toLp] with t ht
    rw [ht]; simp
  have htr_sub : ∀ (d : ℝ) (h : ℝ → ℂ) (hh : MemLp h 2 volume) (x : ℝ),
      stft (translateLp d ψLp - ψLp) (hh.toLp h) x 0 =
        stftFun (fun t : ℝ ↦ (ψ (t - d) - ψ t : ℂ)) h x 0 := by
    intro d h hh x
    rw [stft_translate_sub_zero_freq, stft_toLp_eq_stftFun hψ hh, stft_toLp_eq_stftFun hψ hh,
      stftFun_apply, stftFun_apply, stftFun_apply]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hψ_sub_int : Integrable (fun t : ℝ ↦ h t * star (ψC (t - (x + d)))) volume :=
      hh.integrable_mul
        ((hψ.comp_measurePreserving (measurePreserving_sub_right volume (x + d))).norm.mono'
          (continuous_star.comp_aestronglyMeasurable
            (hψ.comp_measurePreserving
              (measurePreserving_sub_right volume (x + d))).aestronglyMeasurable)
          (.of_forall fun t ↦ by simp [ψC]))
    have hψ_int : Integrable (fun t : ℝ ↦ h t * star (ψC (t - x))) volume :=
      hh.integrable_mul
        ((hψ.comp_measurePreserving (measurePreserving_sub_right volume x)).norm.mono'
          (continuous_star.comp_aestronglyMeasurable
            (hψ.comp_measurePreserving (measurePreserving_sub_right volume x)).aestronglyMeasurable)
          (.of_forall fun t ↦ by simp [ψC]))
    rw [← integral_sub hψ_sub_int hψ_int]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [ψC, Complex.star_def, map_sub, Complex.conj_ofReal]
    rw [show t - (x + d) = t - x - d by ring]
    ring
  obtain ⟨α, h | h⟩ := stft_cpr_adj hB x₀ hψ_real hψ_ne hf.lp_isPaleyWiener hg.lp_isPaleyWiener
    (fun n ↦ by
      rw [stft_toLp_eq_stftFun hψ hf.memLp_two, stft_toLp_eq_stftFun hψ hf.memLp_two]
      exact hnc n)
    (fun n ↦ by
      rw [stft_toLp_eq_stftFun hψ hf.memLp_two, stft_toLp_eq_stftFun hψ hg.memLp_two]
      exact hnorm n)
    (fun n ↦ by
      rw [htr_sub (1 / (2 * B)) f hf.memLp_two, htr_sub (1 / (2 * B)) g hg.memLp_two]
      exact hd1 n)
    (fun n ↦ by
      rw [htr_sub (1 / B) f hf.memLp_two, htr_sub (1 / B) g hg.memLp_two]
      exact hd2 n)
  · refine ⟨α, Or.inl ?_⟩
    have hae := Lp.ext_iff.mp h
    filter_upwards [hf.memLp_two.coeFn_toLp, hae,
      Lp.coeFn_smul (Complex.exp (Complex.I * (α : ℂ))) (hg.memLp_two.toLp g),
      hg.memLp_two.coeFn_toLp] with x h1 h2 h3 h4
    rw [← h1, h2, h3, Pi.smul_apply, smul_eq_mul, h4]
  · refine ⟨α, Or.inr ?_⟩
    have hae := Lp.ext_iff.mp h
    filter_upwards [hf.memLp_two.coeFn_toLp, hae,
      Lp.coeFn_smul (Complex.exp (Complex.I * (α : ℂ))) (conjLp (hg.memLp_two.toLp g)),
      coeFn_conjLp (hg.memLp_two.toLp g), hg.memLp_two.coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [← h1, h2, h3, Pi.smul_apply, smul_eq_mul, h4, h5]

/-- **Three-times-Nyquist STFT conjugate phase retrieval (pointwise `stftFun`, continuous)**:
everywhere equality version of `stftFun_cpr_adj_ae` returning `ConjugatePhaseEquiv f g` when
`f` and `g` are continuous. -/
theorem stftFun_cpr_adj {B : ℝ} (hB : 0 < B) (x₀ : ℝ) {ψ : ℝ → ℝ}
    (hψ : MemLp (fun t : ℝ ↦ (ψ t : ℂ)) 2 volume)
    (hψ_ne : ∀ᵐ ξ ∂volume.restrict (Ioo (-B) B),
      (Lp.fourierTransformₗᵢ ℝ ℂ (hψ.toLp (fun t : ℝ ↦ (ψ t : ℂ))) : ℝ → ℂ) ξ ≠ 0)
    {f g : ℝ → ℂ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : IsPaleyWiener B f) (hg : IsPaleyWiener B g)
    (hnc : ∀ n : ℤ,
      NonCollinear (stftFun (fun t : ℝ ↦ (ψ t : ℂ)) f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B)) 0)
        (stftFun (fun t : ℝ ↦ (ψ t : ℂ)) f (x₀ + (n : ℝ) / (2 * B)) 0))
    (hnorm : ∀ n : ℤ,
      ‖stftFun (fun t : ℝ ↦ (ψ t : ℂ)) f (x₀ + (n : ℝ) / (2 * B)) 0‖ =
        ‖stftFun (fun t : ℝ ↦ (ψ t : ℂ)) g (x₀ + (n : ℝ) / (2 * B)) 0‖)
    (hd1 : ∀ n : ℤ,
      ‖stftFun (fun t : ℝ ↦ (ψ (t - 1 / (2 * B)) - ψ t : ℂ)) f (x₀ + (n : ℝ) / (2 * B)) 0‖ =
        ‖stftFun (fun t : ℝ ↦ (ψ (t - 1 / (2 * B)) - ψ t : ℂ)) g (x₀ + (n : ℝ) / (2 * B)) 0‖)
    (hd2 : ∀ n : ℤ,
      ‖stftFun (fun t : ℝ ↦ (ψ (t - 1 / B) - ψ t : ℂ)) f (x₀ + (n : ℝ) / (2 * B)) 0‖ =
        ‖stftFun (fun t : ℝ ↦ (ψ (t - 1 / B) - ψ t : ℂ)) g (x₀ + (n : ℝ) / (2 * B)) 0‖) :
    ConjugatePhaseEquiv f g := by
  rw [conjugatePhaseEquiv_iff]
  obtain ⟨α, h | h⟩ := stftFun_cpr_adj_ae hB x₀ hψ hψ_ne hf hg hnc hnorm hd1 hd2
  · exact ⟨α, Or.inl fun x ↦
      congrFun ((hf_cont.ae_eq_iff_eq volume (continuous_const.mul hg_cont)).mp h) x⟩
  · exact ⟨α, Or.inr fun x ↦
      congrFun ((hf_cont.ae_eq_iff_eq volume
        (continuous_const.mul (Complex.conjCLE.continuous.comp hg_cont))).mp h) x⟩

end Papers.arxiv_2507_22468

end
