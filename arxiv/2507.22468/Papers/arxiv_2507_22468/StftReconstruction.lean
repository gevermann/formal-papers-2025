module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cheng Cheng, Baixiang Wu, Jun Xian, "Conjugate phase retrieval on graphs and with applications in
shift-invariant spaces", arXiv:2507.22468 (v1), https://arxiv.org/abs/2507.22468v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_22468/README.md. -/

public import PaperLib.Analysis.Gabor.GaussianWindow
public import Papers.arxiv_2507_22468.PaleyWienerGeneric
public import Papers.arxiv_2507_22468.ReconstructionCirculant
public import Papers.arxiv_2507_22468.StftCpr

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# STFT Circulant Reconstruction, Gaussian-Window Witness, and Convolution Erratum

This module completes Section 5 of Cheng, Wu, and Xian
(`arXiv:2507.22468v1`).

## Main declarations

* `Papers.arxiv_2507_22468.stft_reconstructCirculant_exact`,
  `Papers.arxiv_2507_22468.stft_reconstructCirculant_unique`, and
  `Papers.arxiv_2507_22468.stft_reconstructCirculant_paleyWiener_hasSum_of_integrable`:
  explicit circulant-graph STFT sample and `PW²_B` WSK reconstruction.
* `Papers.arxiv_2507_22468.exists_stft_adj_witness`: joint intended-domain non-vacuity witness
  using the canonical real Gaussian window `Gabor.gaussianWindow`.
* `Papers.arxiv_2507_22468.erratum_stft_convolution_not_mem_pw`: explicit `|ξ|^{-1/3}`
  counterexample showing that `(𝓕 f)(𝓕 ψ^#) ∈ L¹([-B, B])` does not imply `f ⋆ ψ^# ∈ PW¹_B`
  or `f ⋆ ψ^# ∈ PW²_B`.

## Source correspondence

* Section 5: Remark 5.3 (lines 1164–1166) and non-vacuity for Theorems
  5.1–5.2 in `arXiv:2507.22468v1`.

## Formalization Notes

`erratum_stft_convolution_not_mem_pw` disproves the intermediate step `f ⋆ ψ^# ∈ PW¹_B ⊂ PW²_B`
asserted in line 1109 of `arXiv:2507.22468v1` for general `f ∈ PW²_B` and `ψ ∈ L²(ℝ)`, while
`stft_reconstructCirculant_paleyWiener_hasSum_of_integrable` shows that `x ↦ stft ψ f x 0 ∈ PW²_B`
holds whenever `ψ ∈ L¹(ℝ) ∩ L²(ℝ)`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter Gabor
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace Papers.arxiv_2507_22468

private lemma stft_isPaleyWiener_of_integrable {B : ℝ} {ψ₀ : ℝ → ℂ}
    (hψ₁ : Integrable ψ₀ volume) (hψ₂ : MemLp ψ₀ 2 volume)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWiener B f) :
    let u₀ : ℝ → ℂ := (Icc (-B) B).indicator fun ξ : ℝ ↦
      (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ * star (𝓕 ψ₀ ξ)
    ∃ FLp : Lp ℂ 2 (volume : Measure ℝ),
      Lp.IsPaleyWiener B FLp ∧
      (fun x : ℝ ↦ stft (hψ₂.toLp ψ₀) f x 0) =ᵐ[volume] (FLp : ℝ → ℂ) ∧
      (Lp.fourierTransformₗᵢ ℝ ℂ FLp : ℝ → ℂ) =ᵐ[volume] u₀ ∧
      IsPaleyWiener B (fun x : ℝ ↦ stft (hψ₂.toLp ψ₀) f x 0) := by
  intro u₀
  let ψLp := hψ₂.toLp ψ₀
  let F : ℝ → ℂ := fun x ↦ stft ψLp f x 0
  have hψ_bdd : ∀ ξ : ℝ, ‖star (𝓕 ψ₀ ξ)‖ ≤ ∫ t : ℝ, ‖ψ₀ t‖ := fun ξ ↦ by
    rw [norm_star]
    exact Real.norm_fourier_le_integral_norm _ _
  have hu₀_mem2 : MemLp u₀ 2 volume := by
    have h2 : MemLp (fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ * star (𝓕 ψ₀ ξ))
        2 volume := by
      refine ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ f)).norm.const_mul (∫ t : ℝ, ‖ψ₀ t‖)).mono'
        ((Lp.aestronglyMeasurable _).mul
          (continuous_star.comp hψ₁.continuous_fourier).aestronglyMeasurable)
        (.of_forall fun ξ ↦ ?_)
      rw [norm_mul, mul_comm (∫ t : ℝ, ‖ψ₀ t‖)]
      exact mul_le_mul_of_nonneg_left (hψ_bdd ξ) (norm_nonneg _)
    exact h2.norm.mono' (h2.aestronglyMeasurable.indicator measurableSet_Icc)
      (.of_forall fun ξ ↦ by
        by_cases hm : ξ ∈ Icc (-B) B
        · simp only [u₀, Set.indicator_of_mem hm, norm_mul]
          exact le_rfl
        · simp only [u₀, Set.indicator_of_notMem hm, norm_zero]
          positivity)
  have hu₀_int : Integrable u₀ volume := by
    have hFψ := hψ₁.coeFn_fourier_toLp hψ₂
    have hmul_int : IntegrableOn (fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ *
        star (𝓕 ψ₀ ξ)) (Icc (-B) B) volume := by
      refine (integrableOn_fourier_mul_star_Icc B ψLp f).congr_fun_ae ?_
      filter_upwards [ae_restrict_of_ae hFψ] with ξ hξ
      dsimp only [ψLp]
      rw [show Lp.fourierTransformₗᵢ ℝ ℂ (hψ₂.toLp ψ₀) = 𝓕 (hψ₂.toLp ψ₀) from rfl, hξ]
    exact hmul_int.integrable_indicator measurableSet_Icc
  let FLp : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hu₀_mem2.toLp u₀)
  have hF_ae : F =ᵐ[volume] (FLp : ℝ → ℂ) := by
    have hinv : (FLp : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ u₀ := by
      refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _
        hu₀_int.continuous_fourierInv.locallyIntegrable fun φ ↦ ?_
      change ((𝓕⁻ (hu₀_mem2.toLp u₀) : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) φ = _
      rw [← Lp.fourierInv_toTemperedDistribution_eq]
      exact Lp.fourierInv_toTemperedDistribution_apply _ hu₀_int hu₀_mem2.coeFn_toLp φ
    have hF_inv : ∀ x : ℝ, F x = 𝓕⁻ u₀ x := fun x ↦ by
      dsimp only [F]
      rw [stft_zero_freq_eq_fourierInvIcc hf, fourierInvIcc_apply, Real.fourierInv_eq',
        ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae ?_
      filter_upwards [hψ₁.coeFn_fourier_toLp hψ₂] with ξ hξ
      by_cases hm : ξ ∈ Icc (-B) B
      · dsimp only [u₀, ψLp]
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm,
          show Lp.fourierTransformₗᵢ ℝ ℂ (hψ₂.toLp ψ₀) = 𝓕 (hψ₂.toLp ψ₀) from rfl, hξ,
          smul_eq_mul, mul_comm]
        simp only [RCLike.inner_apply, conj_trivial]
        congr 2
        push_cast
        ring
      · dsimp only [u₀]
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, smul_zero]
    filter_upwards [hinv] with x hx
    rw [hF_inv x, hx]
  have hFLp_pw : Lp.IsPaleyWiener B FLp := by
    rw [Lp.isPaleyWiener_iff, (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
    filter_upwards [hu₀_mem2.coeFn_toLp] with ξ hξ hlt
    dsimp only [u₀] at hξ
    rw [hξ, Set.indicator_of_notMem]
    intro hm
    exact absurd (abs_le.mpr hm) (not_le_of_gt hlt)
  have hFLp_hat : (Lp.fourierTransformₗᵢ ℝ ℂ FLp : ℝ → ℂ) =ᵐ[volume] u₀ := by
    rw [show Lp.fourierTransformₗᵢ ℝ ℂ FLp = hu₀_mem2.toLp u₀ from
      (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _]
    exact hu₀_mem2.coeFn_toLp
  have hF_pw : IsPaleyWiener B F := hFLp_pw.isPaleyWiener_coeFn.of_ae_eq hF_ae.symm
  exact ⟨FLp, hFLp_pw, hF_ae, hFLp_hat, hF_pw⟩

/-! ### Explicit Circulant-Graph STFT Reconstruction -/

/-- Explicit circulant-graph sample reconstruction for the STFT on `x₀ + (2B)⁻¹ ℤ`:
`reconstructCirculant a d1 d2` is conjugate-phase equivalent to `n ↦ stft ψ f (x₀ + n / (2B)) 0`. -/
theorem stft_reconstructCirculant_exact {B : ℝ} (hB : 0 < B) (x₀ : ℝ)
    {ψ f : Lp ℂ 2 (volume : Measure ℝ)}
    (hnc : ∀ n : ℤ,
      NonCollinear (stft ψ f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B)) 0)
        (stft ψ f (x₀ + (n : ℝ) / (2 * B)) 0))
    {a d1 d2 : ℤ → ℝ}
    (ha : ∀ n : ℤ, a n = ‖stft ψ f (x₀ + (n : ℝ) / (2 * B)) 0‖)
    (hd1 : ∀ n : ℤ,
      d1 n = ‖stft (translateLp (1 / (2 * B)) ψ - ψ) f (x₀ + (n : ℝ) / (2 * B)) 0‖)
    (hd2 : ∀ n : ℤ,
      d2 n = ‖stft (translateLp (1 / B) ψ - ψ) f (x₀ + (n : ℝ) / (2 * B)) 0‖) :
    ConjugatePhaseEquiv (reconstructCirculant a d1 d2)
      (fun n : ℤ ↦ stft ψ f (x₀ + (n : ℝ) / (2 * B)) 0) := by
  have hd1' : ∀ n : ℤ,
      d1 n = ‖stft ψ f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B)) 0 -
        stft ψ f (x₀ + (n : ℝ) / (2 * B)) 0‖ := fun n ↦ by
    have hshift : x₀ + (n : ℝ) / (2 * B) + 1 / (2 * B) =
        x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B) := by push_cast; ring
    rw [hd1 n, stft_translate_sub_zero_freq, hshift]
  have hd2' : ∀ n : ℤ,
      d2 n = ‖stft ψ f (x₀ + ((n + 2 : ℤ) : ℝ) / (2 * B)) 0 -
        stft ψ f (x₀ + (n : ℝ) / (2 * B)) 0‖ := fun n ↦ by
    have hshift : x₀ + (n : ℝ) / (2 * B) + 1 / B =
        x₀ + ((n + 2 : ℤ) : ℝ) / (2 * B) := by
      push_cast; field_simp [hB.ne']; ring
    rw [hd2 n, stft_translate_sub_zero_freq, hshift]
  exact reconstructCirculant_exact hnc ha hd1' hd2'

/-- Uniqueness of `f ∈ PW²_B` given the reconstructed STFT samples `reconstructCirculant a d1 d2` on
`x₀ + (2B)⁻¹ ℤ`: any `h ∈ PW²_B` whose STFT samples match `reconstructCirculant a d1 d2` equals
`e^{iα} f` or `e^{iα} conjLp f`. -/
theorem stft_reconstructCirculant_unique {B : ℝ} (hB : 0 < B) (x₀ : ℝ)
    {ψ f h : Lp ℂ 2 (volume : Measure ℝ)}
    (hψ_real : ∀ᵐ t ∂volume, star ((ψ : ℝ → ℂ) t) = (ψ : ℝ → ℂ) t)
    (hψ_ne : ∀ᵐ ξ ∂volume.restrict (Ioo (-B) B),
      (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ ≠ 0)
    (hf : Lp.IsPaleyWiener B f) (hh : Lp.IsPaleyWiener B h)
    (hnc : ∀ n : ℤ,
      NonCollinear (stft ψ f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B)) 0)
        (stft ψ f (x₀ + (n : ℝ) / (2 * B)) 0))
    {a d1 d2 : ℤ → ℝ}
    (ha : ∀ n : ℤ, a n = ‖stft ψ f (x₀ + (n : ℝ) / (2 * B)) 0‖)
    (hd1 : ∀ n : ℤ,
      d1 n = ‖stft (translateLp (1 / (2 * B)) ψ - ψ) f (x₀ + (n : ℝ) / (2 * B)) 0‖)
    (hd2 : ∀ n : ℤ,
      d2 n = ‖stft (translateLp (1 / B) ψ - ψ) f (x₀ + (n : ℝ) / (2 * B)) 0‖)
    (hh_samples : ∀ n : ℤ,
      stft ψ h (x₀ + (n : ℝ) / (2 * B)) 0 = reconstructCirculant a d1 d2 n) :
    ∃ α : ℝ,
      h = Complex.exp (Complex.I * (α : ℂ)) • f ∨
      h = Complex.exp (Complex.I * (α : ℂ)) • conjLp f := by
  have hcpe := stft_reconstructCirculant_exact hB x₀ hnc ha hd1 hd2
  rw [conjugatePhaseEquiv_iff] at hcpe
  obtain ⟨α, hg | hg⟩ := hcpe
  · have hnorm : ∀ n : ℤ,
        ‖stft ψ h (x₀ + (n : ℝ) / (2 * B)) 0‖ = ‖stft ψ f (x₀ + (n : ℝ) / (2 * B)) 0‖ :=
      fun n ↦ by
        rw [hh_samples n, hg n, norm_mul, mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, one_mul]
    have hdiff1 : ∀ n : ℤ,
        ‖stft (translateLp (1 / (2 * B)) ψ - ψ) h (x₀ + (n : ℝ) / (2 * B)) 0‖ =
          ‖stft (translateLp (1 / (2 * B)) ψ - ψ) f (x₀ + (n : ℝ) / (2 * B)) 0‖ := fun n ↦ by
      have hshift : x₀ + (n : ℝ) / (2 * B) + 1 / (2 * B) =
          x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B) := by push_cast; ring
      rw [stft_translate_sub_zero_freq, stft_translate_sub_zero_freq, hshift,
        hh_samples (n + 1), hh_samples n, hg (n + 1), hg n, ← mul_sub, norm_mul,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hdiff2 : ∀ n : ℤ,
        ‖stft (translateLp (1 / B) ψ - ψ) h (x₀ + (n : ℝ) / (2 * B)) 0‖ =
          ‖stft (translateLp (1 / B) ψ - ψ) f (x₀ + (n : ℝ) / (2 * B)) 0‖ := fun n ↦ by
      have hshift : x₀ + (n : ℝ) / (2 * B) + 1 / B =
          x₀ + ((n + 2 : ℤ) : ℝ) / (2 * B) := by
        push_cast; field_simp [hB.ne']; ring
      rw [stft_translate_sub_zero_freq, stft_translate_sub_zero_freq, hshift,
        hh_samples (n + 2), hh_samples n, hg (n + 2), hg n, ← mul_sub, norm_mul,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    obtain ⟨β, hβ | hβ⟩ := stft_cpr_adj hB x₀ hψ_real hψ_ne hf hh
      hnc (fun n ↦ (hnorm n).symm) (fun n ↦ (hdiff1 n).symm) (fun n ↦ (hdiff2 n).symm)
    · refine ⟨-β, Or.inl ?_⟩
      rw [hβ, smul_smul, ← Complex.exp_add]
      have : Complex.I * ((-β : ℝ) : ℂ) + Complex.I * (β : ℂ) = 0 := by push_cast; ring
      rw [this, Complex.exp_zero, one_smul]
    · refine ⟨β, Or.inr ?_⟩
      have hconj := congrArg conjLp hβ
      rw [conjLp_smul, conjLp_conjLp] at hconj
      have hsm := congrArg (Complex.exp (Complex.I * (β : ℂ)) • ·) hconj
      simp only [smul_smul] at hsm
      have hstar_exp : Complex.I * (β : ℂ) + -(Complex.I * (β : ℂ)) = 0 := by ring
      have hstar_eq : star (Complex.exp (Complex.I * (β : ℂ))) =
          Complex.exp (-(Complex.I * (β : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        simp
      rw [hstar_eq, ← Complex.exp_add, hstar_exp, Complex.exp_zero, one_smul] at hsm
      exact hsm.symm
  · have hnorm : ∀ n : ℤ,
        ‖stft ψ h (x₀ + (n : ℝ) / (2 * B)) 0‖ = ‖stft ψ f (x₀ + (n : ℝ) / (2 * B)) 0‖ :=
      fun n ↦ by
        rw [hh_samples n, hg n, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
          one_mul, norm_star]
    have hdiff1 : ∀ n : ℤ,
        ‖stft (translateLp (1 / (2 * B)) ψ - ψ) h (x₀ + (n : ℝ) / (2 * B)) 0‖ =
          ‖stft (translateLp (1 / (2 * B)) ψ - ψ) f (x₀ + (n : ℝ) / (2 * B)) 0‖ := fun n ↦ by
      have hshift : x₀ + (n : ℝ) / (2 * B) + 1 / (2 * B) =
          x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B) := by push_cast; ring
      rw [stft_translate_sub_zero_freq, stft_translate_sub_zero_freq, hshift,
        hh_samples (n + 1), hh_samples n, hg (n + 1), hg n, ← mul_sub, ← star_sub, norm_mul,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, norm_star]
    have hdiff2 : ∀ n : ℤ,
        ‖stft (translateLp (1 / B) ψ - ψ) h (x₀ + (n : ℝ) / (2 * B)) 0‖ =
          ‖stft (translateLp (1 / B) ψ - ψ) f (x₀ + (n : ℝ) / (2 * B)) 0‖ := fun n ↦ by
      have hshift : x₀ + (n : ℝ) / (2 * B) + 1 / B =
          x₀ + ((n + 2 : ℤ) : ℝ) / (2 * B) := by
        push_cast; field_simp [hB.ne']; ring
      rw [stft_translate_sub_zero_freq, stft_translate_sub_zero_freq, hshift,
        hh_samples (n + 2), hh_samples n, hg (n + 2), hg n, ← mul_sub, ← star_sub, norm_mul,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, norm_star]
    obtain ⟨β, hβ | hβ⟩ := stft_cpr_adj hB x₀ hψ_real hψ_ne hf hh
      hnc (fun n ↦ (hnorm n).symm) (fun n ↦ (hdiff1 n).symm) (fun n ↦ (hdiff2 n).symm)
    · refine ⟨-β, Or.inl ?_⟩
      rw [hβ, smul_smul, ← Complex.exp_add]
      have : Complex.I * ((-β : ℝ) : ℂ) + Complex.I * (β : ℂ) = 0 := by push_cast; ring
      rw [this, Complex.exp_zero, one_smul]
    · refine ⟨β, Or.inr ?_⟩
      have hconj := congrArg conjLp hβ
      rw [conjLp_smul, conjLp_conjLp] at hconj
      have hsm := congrArg (Complex.exp (Complex.I * (β : ℂ)) • ·) hconj
      simp only [smul_smul] at hsm
      have hstar_eq : star (Complex.exp (Complex.I * (β : ℂ))) =
          Complex.exp (-(Complex.I * (β : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]; simp
      have hstar_exp : Complex.I * (β : ℂ) + -(Complex.I * (β : ℂ)) = 0 := by ring
      rw [hstar_eq, ← Complex.exp_add, hstar_exp, Complex.exp_zero, one_smul] at hsm
      exact hsm.symm

/-- When the window `ψ ∈ L¹(ℝ) ∩ L²(ℝ)`, the time-domain STFT `x ↦ stft ψ f x 0` lies in
`PW²_B` for every `f ∈ PW²_B`, so the circulant WSK series with coefficients
`reconstructCirculant a d1 d2` converges unconditionally everywhere on `ℝ` to `e^{iα} stft ψ f x 0`
or `e^{iα} star (stft ψ f x 0)`. -/
theorem stft_reconstructCirculant_paleyWiener_hasSum_of_integrable {B : ℝ} (hB : 0 < B)
    (x₀ : ℝ) {ψ₀ : ℝ → ℂ} (hψ₁ : Integrable ψ₀ volume) (hψ₂ : MemLp ψ₀ 2 volume)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWiener B f)
    (hnc : ∀ n : ℤ,
      NonCollinear (stft (hψ₂.toLp ψ₀) f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B)) 0)
        (stft (hψ₂.toLp ψ₀) f (x₀ + (n : ℝ) / (2 * B)) 0))
    {a d1 d2 : ℤ → ℝ}
    (ha : ∀ n : ℤ, a n = ‖stft (hψ₂.toLp ψ₀) f (x₀ + (n : ℝ) / (2 * B)) 0‖)
    (hd1 : ∀ n : ℤ,
      d1 n = ‖stft (translateLp (1 / (2 * B)) (hψ₂.toLp ψ₀) - hψ₂.toLp ψ₀) f
        (x₀ + (n : ℝ) / (2 * B)) 0‖)
    (hd2 : ∀ n : ℤ,
      d2 n = ‖stft (translateLp (1 / B) (hψ₂.toLp ψ₀) - hψ₂.toLp ψ₀) f
        (x₀ + (n : ℝ) / (2 * B)) 0‖) :
    ∃ α : ℝ,
      (∀ x : ℝ, HasSum (fun n : ℤ ↦
        reconstructCirculant a d1 d2 n *
          (normalizedSinc (2 * B * (x - x₀) - (n : ℝ)) : ℂ))
        (Complex.exp (Complex.I * (α : ℂ)) * stft (hψ₂.toLp ψ₀) f x 0)) ∨
      (∀ x : ℝ, HasSum (fun n : ℤ ↦
        reconstructCirculant a d1 d2 n *
          (normalizedSinc (2 * B * (x - x₀) - (n : ℝ)) : ℂ))
        (Complex.exp (Complex.I * (α : ℂ)) * star (stft (hψ₂.toLp ψ₀) f x 0))) := by
  let ψLp := hψ₂.toLp ψ₀
  let F : ℝ → ℂ := fun x ↦ stft ψLp f x 0
  have hF_cont : Continuous F :=
    (continuous_stft ψLp f).comp (Continuous.prodMk_left 0)
  obtain ⟨_, _, _, _, hF_pw⟩ := stft_isPaleyWiener_of_integrable hψ₁ hψ₂ hf
  have hd1' : ∀ n : ℤ,
      d1 n = ‖F (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B)) - F (x₀ + (n : ℝ) / (2 * B))‖ := fun n ↦ by
    have hshift : x₀ + (n : ℝ) / (2 * B) + 1 / (2 * B) =
        x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B) := by push_cast; ring
    rw [hd1 n, stft_translate_sub_zero_freq, hshift]
  have hd2' : ∀ n : ℤ,
      d2 n = ‖F (x₀ + ((n + 2 : ℤ) : ℝ) / (2 * B)) - F (x₀ + (n : ℝ) / (2 * B))‖ := fun n ↦ by
    have hshift : x₀ + (n : ℝ) / (2 * B) + 1 / B =
        x₀ + ((n + 2 : ℤ) : ℝ) / (2 * B) := by
      push_cast; field_simp [hB.ne']; ring
    rw [hd2 n, stft_translate_sub_zero_freq, hshift]
  exact reconstructCirculant_paleyWiener_hasSum hB x₀ hF_cont hF_pw hnc ha hd1' hd2'

/-! ### Joint Intended-Domain Non-Vacuity Witness and Section 5 Erratum Counterexample -/

/-- Joint intended-domain non-vacuity witness for time-domain STFT conjugate phase retrieval:
for every `0 < B`, taking the real Gaussian window `Gabor.gaussianWindow`, there exist a continuous
signal `f ∈ PW²_B` and a lattice offset `x₀ ∈ ℝ` such that `(𝓕 gaussianWindow) ξ ≠ 0`
everywhere on `ℝ` and every consecutive pair `stftFun gaussianWindow f (x₀ + (n+1)/(2B)) 0` and
`stftFun gaussianWindow f (x₀ + n/(2B)) 0` is non-collinear. -/
theorem exists_stft_adj_witness {B : ℝ} (hB : 0 < B) :
    ∃ (f : ℝ → ℂ) (x₀ : ℝ),
      Continuous f ∧ IsPaleyWiener B f ∧
      (∀ ξ : ℝ, 𝓕 gaussianWindow ξ ≠ 0) ∧
      (∀ x : ℝ, star (gaussianWindow x) = gaussianWindow x) ∧
      ∀ n : ℤ,
        NonCollinear
          (stftFun gaussianWindow f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B)) 0)
          (stftFun gaussianWindow f (x₀ + (n : ℝ) / (2 * B)) 0) := by
  let f₁ : ℝ → ℂ := fun x ↦ (normalizedSinc (2 * B * (x - 0) - (0 : ℤ)) : ℂ)
  let f₂ : ℝ → ℂ := fun x ↦ (normalizedSinc (2 * B * (x - 0) - (1 : ℤ)) : ℂ)
  let f : ℝ → ℂ := fun x ↦ f₁ x + Complex.I * f₂ x
  have hf₁_cont : Continuous f₁ :=
    Complex.continuous_ofReal.comp
      (continuous_normalizedSinc.comp
        ((continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const))
  have hf₂_cont : Continuous f₂ :=
    Complex.continuous_ofReal.comp
      (continuous_normalizedSinc.comp
        ((continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const))
  have hf_cont : Continuous f := hf₁_cont.add (continuous_const.mul hf₂_cont)
  have hf_pw : IsPaleyWiener B f :=
    (isPaleyWiener_normalizedSinc_shift hB 0 0).add
      ((isPaleyWiener_normalizedSinc_shift hB 0 1).smul Complex.I)
  let ψLp : Lp ℂ 2 (volume : Measure ℝ) := memLp_two_gaussianWindow.toLp gaussianWindow
  let fLp : Lp ℂ 2 (volume : Measure ℝ) := hf_pw.memLp_two.toLp f
  let F : ℝ → ℂ := fun x ↦ stftFun gaussianWindow f x 0
  have hF_eq_stft : ∀ x : ℝ, F x = stft ψLp fLp x 0 := fun x ↦
    (stft_toLp_eq_stftFun memLp_two_gaussianWindow hf_pw.memLp_two x 0).symm
  have hF_cont : Continuous F := by
    rw [show F = fun x : ℝ ↦ stft ψLp fLp x 0 from funext hF_eq_stft]
    exact (continuous_stft ψLp fLp).comp (Continuous.prodMk_left 0)
  let u₀ : ℝ → ℂ := (Icc (-B) B).indicator fun ξ : ℝ ↦
    (Lp.fourierTransformₗᵢ ℝ ℂ fLp : ℝ → ℂ) ξ * star (𝓕 gaussianWindow ξ)
  obtain ⟨FLp, hFLp_pw, hF_ae₀, hFLp_hat, hF_pw₀⟩ :=
    stft_isPaleyWiener_of_integrable integrable_gaussianWindow memLp_two_gaussianWindow
      hf_pw.lp_isPaleyWiener
  have hF_ae : F =ᵐ[volume] (FLp : ℝ → ℂ) := by
    filter_upwards [hF_ae₀] with x hx
    rw [hF_eq_stft x, hx]
  have hF_pw : IsPaleyWiener B F :=
    hF_pw₀.of_ae_eq (.of_forall fun x ↦ (hF_eq_stft x).symm)
  have hnot : ¬ IsRealUpToPhase F := by
    intro hreal
    rw [isRealUpToPhase_iff] at hreal
    obtain ⟨α, r, hr⟩ := hreal
    have hFg_conj_ae : (fun x : ℝ ↦ star (F x)) =ᵐ[volume]
        fun x : ℝ ↦ Complex.exp (-(2 * Complex.I * (α : ℂ))) * F x := by
      filter_upwards with x
      rw [hr x, star_mul', Complex.star_def, Complex.conj_ofReal,
        show (starRingEnd ℂ) (Complex.exp (Complex.I * (α : ℂ))) =
          Complex.exp (-(Complex.I * (α : ℂ))) by rw [← Complex.exp_conj]; simp]
      calc Complex.exp (-(Complex.I * (α : ℂ))) * (r x : ℂ)
          = (Complex.exp (-(2 * Complex.I * (α : ℂ))) * Complex.exp (Complex.I * (α : ℂ))) *
              (r x : ℂ) := by
              rw [← Complex.exp_add]
              congr 2
              ring
        _ = Complex.exp (-(2 * Complex.I * (α : ℂ))) *
              (Complex.exp (Complex.I * (α : ℂ)) * (r x : ℂ)) := by ring
    have hconj_F_eq : conjLp FLp = Complex.exp (-(2 * Complex.I * (α : ℂ))) • FLp := by
      refine Lp.ext ?_
      filter_upwards [coeFn_conjLp FLp, hF_ae, hFg_conj_ae,
        Lp.coeFn_smul (Complex.exp (-(2 * Complex.I * (α : ℂ)))) FLp] with x h1 h2 h3 h4
      rw [h1, ← h2, h3, h4, Pi.smul_apply, smul_eq_mul, h2]
    have hhat_eq := congrArg (Lp.fourierTransformₗᵢ ℝ ℂ) hconj_F_eq
    have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    have hF_hat_conj : (Lp.fourierTransformₗᵢ ℝ ℂ fLp : ℝ → ℂ) =ᵐ[volume]
        fun ξ : ℝ ↦ Complex.exp (2 * Complex.I * (α : ℂ)) *
          star ((Lp.fourierTransformₗᵢ ℝ ℂ fLp : ℝ → ℂ) (-ξ)) := by
      have hsub_ae : (Lp.fourierTransformₗᵢ ℝ ℂ (conjLp FLp) : ℝ → ℂ) =ᵐ[volume]
          (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.exp (-(2 * Complex.I * (α : ℂ))) • FLp) :
            ℝ → ℂ) :=
        EventuallyEq.of_eq (congrArg (fun z : Lp ℂ 2 volume ↦ (z : ℝ → ℂ)) hhat_eq)
      have hIcc : (Lp.fourierTransformₗᵢ ℝ ℂ fLp : ℝ → ℂ) =ᵐ[volume.restrict (Icc (-B) B)]
          fun ξ : ℝ ↦ Complex.exp (2 * Complex.I * (α : ℂ)) *
            star ((Lp.fourierTransformₗᵢ ℝ ℂ fLp : ℝ → ℂ) (-ξ)) := by
        filter_upwards [ae_restrict_of_ae (fourierTransform_conjLp_ae FLp),
          ae_restrict_of_ae hsub_ae,
          ae_restrict_of_ae (Lp.coeFn_smul (Complex.exp (-(2 * Complex.I * (α : ℂ))))
            (Lp.fourierTransformₗᵢ ℝ ℂ FLp)),
          ae_restrict_of_ae hFLp_hat, ae_restrict_of_ae (hqmp.ae hFLp_hat),
          ae_restrict_mem measurableSet_Icc] with ξ h1 h2 h3 h4 h5 hm
        have hneg : -ξ ∈ Icc (-B) B := ⟨by linarith [hm.2], by linarith [hm.1]⟩
        have h_eq : star (u₀ (-ξ)) = Complex.exp (-(2 * Complex.I * (α : ℂ))) * u₀ ξ := by
          dsimp only [u₀, fLp]
          rw [← h5, ← h1, h2, map_smul, h3, Pi.smul_apply, smul_eq_mul, h4]
        simp only [u₀, Set.indicator_of_mem hneg, Set.indicator_of_mem hm, star_mul',
          star_star] at h_eq
        rw [fourier_gaussianWindow, fourier_gaussianWindow, gaussianWindow_neg,
          star_gaussianWindow] at h_eq
        have hmul : (Lp.fourierTransformₗᵢ ℝ ℂ fLp : ℝ → ℂ) ξ * gaussianWindow ξ =
            (Complex.exp (2 * Complex.I * (α : ℂ)) *
              star ((Lp.fourierTransformₗᵢ ℝ ℂ fLp : ℝ → ℂ) (-ξ))) * gaussianWindow ξ := by
          calc (Lp.fourierTransformₗᵢ ℝ ℂ fLp : ℝ → ℂ) ξ * gaussianWindow ξ
              = Complex.exp (2 * Complex.I * (α : ℂ)) *
                  (Complex.exp (-(2 * Complex.I * (α : ℂ))) *
                    ((Lp.fourierTransformₗᵢ ℝ ℂ fLp : ℝ → ℂ) ξ * gaussianWindow ξ)) := by
                  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
            _ = Complex.exp (2 * Complex.I * (α : ℂ)) *
                  (star ((Lp.fourierTransformₗᵢ ℝ ℂ fLp : ℝ → ℂ) (-ξ)) *
                    gaussianWindow ξ) := by rw [← h_eq, mul_comm _ (gaussianWindow ξ)]
            _ = _ := by ring
        exact mul_right_cancel₀ (gaussianWindow_ne_zero ξ) hmul
      have hcomp : (Lp.fourierTransformₗᵢ ℝ ℂ fLp : ℝ → ℂ) =ᵐ[volume.restrict (Icc (-B) B)ᶜ]
          fun ξ : ℝ ↦ Complex.exp (2 * Complex.I * (α : ℂ)) *
            star ((Lp.fourierTransformₗᵢ ℝ ℂ fLp : ℝ → ℂ) (-ξ)) := by
        filter_upwards [ae_restrict_of_ae (Lp.isPaleyWiener_iff.mp hf_pw.lp_isPaleyWiener),
          ae_restrict_of_ae (hqmp.ae (Lp.isPaleyWiener_iff.mp hf_pw.lp_isPaleyWiener)),
          ae_restrict_mem measurableSet_Icc.compl] with ξ h1 h2 hm
        have hlt : B < |ξ| := by
          rw [Set.mem_compl_iff, mem_Icc, ← abs_le] at hm; exact lt_of_not_ge hm
        rw [h1 hlt, h2 (by rwa [abs_neg]), star_zero, mul_zero]
      exact ae_of_ae_restrict_of_ae_restrict_compl (Icc (-B) B) hIcc hcomp
    have hfLp_conj : fLp = Complex.exp (2 * Complex.I * (α : ℂ)) • conjLp fLp := by
      apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
      rw [map_smul]
      refine Lp.ext ?_
      filter_upwards [hF_hat_conj,
        Lp.coeFn_smul (Complex.exp (2 * Complex.I * (α : ℂ)))
          (Lp.fourierTransformₗᵢ ℝ ℂ (conjLp fLp)),
        fourierTransform_conjLp_ae fLp] with ξ h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    have hf_ae_conj : f =ᵐ[volume] fun x : ℝ ↦
        Complex.exp (2 * Complex.I * (α : ℂ)) * star (f x) := by
      have hae := Lp.ext_iff.mp hfLp_conj
      filter_upwards [hf_pw.memLp_two.coeFn_toLp, hae,
        Lp.coeFn_smul (Complex.exp (2 * Complex.I * (α : ℂ))) (conjLp fLp),
        coeFn_conjLp fLp] with x h1 h2 h3 h4
      calc f x = (fLp : ℝ → ℂ) x := h1.symm
        _ = _ := by rw [h2, h3, Pi.smul_apply, smul_eq_mul, h4, h1]
    have hf_all : ∀ x : ℝ, f x = Complex.exp (2 * Complex.I * (α : ℂ)) * star (f x) :=
      fun x ↦ congrFun ((hf_cont.ae_eq_iff_eq volume
        (continuous_const.mul (Complex.conjCLE.continuous.comp hf_cont))).mp hf_ae_conj) x
    have hsn1 : normalizedSinc (-1 : ℝ) = 0 := by
      simpa using normalizedSinc_int_eq_zero (n := (-1 : ℤ)) (by decide)
    have hs1 : normalizedSinc (1 : ℝ) = 0 := by
      simpa using normalizedSinc_int_eq_zero (n := (1 : ℤ)) (by decide)
    have hf0 : f 0 = 1 := by
      have ha1 : 2 * B * ((0 : ℝ) - 0) - ((0 : ℤ) : ℝ) = 0 := by ring
      have ha2 : 2 * B * ((0 : ℝ) - 0) - ((1 : ℤ) : ℝ) = -1 := by ring
      change (normalizedSinc (2 * B * ((0 : ℝ) - 0) - ((0 : ℤ) : ℝ)) : ℂ) +
        Complex.I * (normalizedSinc (2 * B * ((0 : ℝ) - 0) - ((1 : ℤ) : ℝ)) : ℂ) = 1
      rw [ha1, ha2, normalizedSinc_zero, hsn1]; simp
    have hf1 : f (1 / (2 * B)) = Complex.I := by
      have h2B : (2 * B : ℝ) ≠ 0 := by positivity
      have ha1 : 2 * B * (1 / (2 * B) - 0) - ((0 : ℤ) : ℝ) = 1 := by field_simp [h2B]; ring
      have ha2 : 2 * B * (1 / (2 * B) - 0) - ((1 : ℤ) : ℝ) = 0 := by field_simp [h2B]; ring
      change (normalizedSinc (2 * B * (1 / (2 * B) - 0) - ((0 : ℤ) : ℝ)) : ℂ) +
        Complex.I * (normalizedSinc (2 * B * (1 / (2 * B) - 0) - ((1 : ℤ) : ℝ)) : ℂ) = Complex.I
      rw [ha1, ha2, hs1, normalizedSinc_zero]; simp
    have h0 := hf_all 0
    have h1 := hf_all (1 / (2 * B))
    rw [hf0, star_one, mul_one] at h0
    rw [hf1, Complex.star_def, Complex.conj_I, ← h0] at h1
    have hneg : Complex.I = -Complex.I := by
      calc Complex.I = 1 * (-Complex.I) := h1
        _ = -Complex.I := by ring
    have him := congrArg Complex.im hneg
    norm_num at him
  obtain ⟨hbad_cnt, -⟩ :=
    ae_nonCollinear_shifted_lattice_of_not_realUpToPhase hB hF_cont hF_pw hnot
  have hex : ∃ x₀ : ℝ, ∀ n : ℤ,
      NonCollinear (F (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B))) (F (x₀ + (n : ℝ) / (2 * B))) := by
    by_contra hall
    push Not at hall
    have huniv : (Set.univ : Set ℝ) ⊆ {x₀ : ℝ | ¬ ∀ n : ℤ,
        NonCollinear (F (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B))) (F (x₀ + (n : ℝ) / (2 * B)))} := by
      intro x₀ _; push Not; exact hall x₀
    exact Cardinal.not_countable_real (hbad_cnt.mono huniv)
  obtain ⟨x₀, hx₀⟩ := hex
  exact ⟨f, x₀, hf_cont, hf_pw,
    fun ξ ↦ by rw [fourier_gaussianWindow]; exact gaussianWindow_ne_zero ξ,
    star_gaussianWindow, hx₀⟩

/-- **Counterexample to the intermediate claim `f ⋆ ψ^# ∈ PW¹_B ⊂ PW²_B`**:
for every `0 < B`, taking `f, ψ ∈ L²(ℝ)` whose Fourier transforms are
`|ξ|^{-1/3} · 1_{[-B, B] \ {0}}`, we have `f ∈ PW²_B`, `ψ` is real-valued a.e. with
`(𝓕 ψ) ξ ≠ 0` a.e. on `(-B, B)`, yet `x ↦ stft ψ f x 0` belongs to neither `L²(ℝ, ℂ)` nor
`L¹(ℝ, ℂ)`. -/
theorem erratum_stft_convolution_not_mem_pw {B : ℝ} (hB : 0 < B) :
    ∃ (f ψ : Lp ℂ 2 (volume : Measure ℝ)),
      Lp.IsPaleyWiener B f ∧
      (∀ᵐ t ∂volume, star ((ψ : ℝ → ℂ) t) = (ψ : ℝ → ℂ) t) ∧
      (∀ᵐ ξ ∂volume.restrict (Ioo (-B) B),
        (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ ≠ 0) ∧
      ¬ MemLp (fun x : ℝ ↦ stft ψ f x 0) 2 volume ∧
      ¬ Integrable (fun x : ℝ ↦ stft ψ f x 0) volume := by
  let S : Set ℝ := Icc (-B) B \ {0}
  have hS_meas : MeasurableSet S := measurableSet_Icc.diff (measurableSet_singleton 0)
  let h : ℝ → ℂ := S.indicator fun ξ : ℝ ↦ ((|ξ| ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)
  have hh_meas : AEStronglyMeasurable h volume := by
    refine AEStronglyMeasurable.indicator ?_ hS_meas
    exact (Complex.continuous_ofReal.measurable.comp
      (continuous_abs.measurable.pow_const _)).aestronglyMeasurable
  have hrpow_pos_mem2 :
      IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ (-(2 / 3 : ℝ))) (Ioo 0 B) volume := by
    have h1 := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(2 / 3 : ℝ)) hB).mpr (by norm_num)
    refine h1.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioo
    rw [abs_of_pos hξ.1]
  have hrpow_neg_mem2 :
      IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ (-(2 / 3 : ℝ))) (Ioo (-B) 0) volume := by
    have hfull : Integrable ((Ioo 0 B).indicator fun ξ : ℝ ↦ |ξ| ^ (-(2 / 3 : ℝ))) volume :=
      hrpow_pos_mem2.integrable_indicator measurableSet_Ioo
    refine hfull.comp_neg.integrableOn.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioo
    have hneg : -ξ ∈ Ioo 0 B := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
    simp [Set.indicator_of_mem hneg]
  have hh_sq_int : Integrable (fun ξ : ℝ ↦ ‖h ξ‖ ^ 2) volume := by
    have h_Ioo : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ (-(2 / 3 : ℝ))) (Ioo (-B) B \ {0}) volume := by
      have hunion : Ioo (-B) B \ {0} = Ioo (-B) 0 ∪ Ioo 0 B := by
        ext ξ; simp only [Set.mem_sdiff, mem_Ioo, mem_singleton_iff, mem_union]
        constructor
        · rintro ⟨⟨h1, h2⟩, hne⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨h1, hlt⟩
          · exact Or.inr ⟨hgt, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨⟨h1, h2.trans hB⟩, h2.ne⟩
          · exact ⟨⟨(neg_lt_zero.mpr hB).trans h1, h2⟩, h1.ne'⟩
      rw [hunion]
      exact hrpow_neg_mem2.union hrpow_pos_mem2
    have h_ae : (Ioo (-B) B \ {0} : Set ℝ) =ᵐ[volume] S :=
      Ioo_ae_eq_Icc.diff Filter.EventuallyEqSet.rfl
    have h_S : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ (-(2 / 3 : ℝ))) S volume :=
      h_Ioo.congr_set_ae h_ae.symm
    refine h_S.integrable_indicator hS_meas |>.congr (.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ S
    · simp only [h, Set.indicator_of_mem hξ, Complex.norm_real, Real.norm_of_nonneg
        (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_natCast,
        ← Real.rpow_mul (abs_nonneg _)]
      norm_num
    · simp [h, Set.indicator_of_notMem hξ]
  have hh_mem2 : MemLp h 2 volume :=
    (memLp_two_iff_integrable_sq_norm hh_meas).mpr hh_sq_int
  let uLp : Lp ℂ 2 (volume : Measure ℝ) := hh_mem2.toLp h
  let f : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm uLp
  have hf_pw : Lp.IsPaleyWiener B f := by
    rw [Lp.isPaleyWiener_iff, (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
    filter_upwards [hh_mem2.coeFn_toLp] with ξ hξ hlt
    dsimp only [h] at hξ
    rw [hξ, Set.indicator_of_notMem]
    intro hm
    exact absurd (abs_le.mpr hm.1) (not_le_of_gt hlt)
  have hf_real : ∀ᵐ t ∂volume, star ((f : ℝ → ℂ) t) = (f : ℝ → ℂ) t := by
    have hh_herm : (fun ξ : ℝ ↦ (uLp : ℝ → ℂ) (-ξ)) =ᵐ[volume]
        fun ξ : ℝ ↦ star ((uLp : ℝ → ℂ) ξ) := by
      have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
      filter_upwards [hh_mem2.coeFn_toLp, hqmp.ae hh_mem2.coeFn_toLp] with ξ h1 h2
      rw [h1, h2]
      by_cases hξ : ξ ∈ S
      · have hneg : -ξ ∈ S := ⟨⟨by linarith [hξ.1.2], by linarith [hξ.1.1]⟩,
          neg_ne_zero.mpr hξ.2⟩
        dsimp only [h]
        rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hneg]
        simp
      · have hneg : -ξ ∉ S := by
          intro hm; apply hξ
          exact ⟨⟨by linarith [hm.1.2], by linarith [hm.1.1]⟩,
            by simpa using neg_ne_zero.mp hm.2⟩
        dsimp only [h]
        rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hneg]
        simp
    have hconj : conjLp f = f := by
      apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
      refine Lp.ext ?_
      have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
      have hFu : (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) =ᵐ[volume] (uLp : ℝ → ℂ) :=
        EventuallyEq.of_eq (congrArg (fun z : Lp ℂ 2 volume ↦ (z : ℝ → ℂ))
          ((Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply uLp))
      filter_upwards [fourierTransform_conjLp_ae f, hFu, hqmp.ae hFu, hh_herm]
        with ξ h1 h2 h2neg h3
      rw [h1, h2neg, h3, star_star, h2]
    have hae := Lp.ext_iff.mp hconj
    filter_upwards [coeFn_conjLp f, hae] with t h1 h2
    rw [← h1, h2]
  have hf_ne : ∀ᵐ ξ ∂volume.restrict (Ioo (-B) B),
      (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ ≠ 0 := by
    have hF_ae : (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) =ᵐ[volume] h := by
      rw [(Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
      exact hh_mem2.coeFn_toLp
    have hnot0 : ∀ᵐ ξ ∂volume.restrict (Ioo (-B) B), ξ ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hF_ae, ae_restrict_mem measurableSet_Ioo,
      hnot0] with ξ h1 h2 hne
    dsimp only [h] at h1
    have hmem : ξ ∈ S := ⟨Ioo_subset_Icc_self h2, hne⟩
    rw [h1, Set.indicator_of_mem hmem]
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hne) _).ne'
  let F : ℝ → ℂ := fun x ↦ stft f f x 0
  have hF_not_mem2 : ¬ MemLp F 2 volume := by
    intro hF_mem2
    let FLp : Lp ℂ 2 (volume : Measure ℝ) := hF_mem2.toLp F
    have hF_ae_int : ∀ x : ℝ, F x = 𝓕⁻ (fun ξ : ℝ ↦ h ξ * star (h ξ)) x := fun x ↦ by
      dsimp only [F]
      rw [stft_zero_freq_eq_integral, Real.fourierInv_eq']
      refine integral_congr_ae ?_
      have hF_ae : (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) =ᵐ[volume] h := by
        rw [(Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
        exact hh_mem2.coeFn_toLp
      filter_upwards [hF_ae] with ξ hξ
      simp only [hξ, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [mul_comm (Complex.exp _)]
      congr 2
      push_cast
      ring
    have hprod_int : Integrable (fun ξ : ℝ ↦ h ξ * star (h ξ)) volume :=
      hh_mem2.integrable_mul
        (hh_mem2.norm.mono' (continuous_star.comp_aestronglyMeasurable hh_meas)
          (.of_forall fun ξ ↦ by simp))
    have hF_hat : (Lp.fourierTransformₗᵢ ℝ ℂ FLp : ℝ → ℂ) =ᵐ[volume]
        fun ξ : ℝ ↦ h ξ * star (h ξ) := by
      have hdist : (FLp : 𝓢'(ℝ, ℂ)) =
          𝓕⁻ ((hprod_int.toL1 _ : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
        ext φ
        rw [Lp.fourierInv_toTemperedDistribution_apply _ hprod_int hprod_int.coeFn_toL1,
          Lp.toTemperedDistribution_apply]
        refine integral_congr_ae ?_
        filter_upwards [hF_mem2.coeFn_toLp] with x hx
        rw [hx, hF_ae_int x]
      have hFdist : ((Lp.fourierTransformₗᵢ ℝ ℂ FLp : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) =
          ((hprod_int.toL1 _ : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
        change ((𝓕 FLp : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) = _
        rw [← Lp.fourier_toTemperedDistribution_eq, hdist, FourierTransform.fourier_fourierInv_eq]
      refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hprod_int.locallyIntegrable fun φ ↦ ?_
      rw [hFdist, Lp.toTemperedDistribution_apply]
      exact integral_congr_ae (hprod_int.coeFn_toL1.mono fun ξ hξ ↦ by simp only [hξ])
    have hprod_sq_int : Integrable (fun ξ : ℝ ↦ ‖h ξ * star (h ξ)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm
        (hh_meas.mul (continuous_star.comp_aestronglyMeasurable hh_meas))).mp
        ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ FLp)).ae_eq hF_hat)
    have h_Ioo_not : ¬ IntegrableOn (fun ξ : ℝ ↦ ξ ^ (-(4 / 3 : ℝ))) (Ioo 0 B) volume := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff hB]
      norm_num
    apply h_Ioo_not
    have hsub : IntegrableOn (fun ξ : ℝ ↦ ‖h ξ * star (h ξ)‖ ^ 2) (Ioo 0 B) volume :=
      hprod_sq_int.integrableOn
    refine hsub.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioo
    have hmem : ξ ∈ S := ⟨⟨(neg_lt_zero.mpr hB).trans hξ.1 |>.le, hξ.2.le⟩, hξ.1.ne'⟩
    simp only [h, Set.indicator_of_mem hmem, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hξ.1, ← Real.rpow_add hξ.1, abs_of_nonneg (Real.rpow_nonneg hξ.1.le _)]
    rw [show (ξ ^ (-(1 / 3 : ℝ) + -(1 / 3 : ℝ))) ^ (2 : ℕ) =
      (ξ ^ (-(1 / 3 : ℝ) + -(1 / 3 : ℝ))) ^ ((2 : ℕ) : ℝ) from (Real.rpow_natCast _ 2).symm,
      ← Real.rpow_mul hξ.1.le]
    norm_num
  have hF_not_int : ¬ Integrable F volume := by
    intro hF_int
    apply hF_not_mem2
    have hF_cont : Continuous F :=
      (continuous_stft f f).comp (Continuous.prodMk_left 0)
    have hF_bdd : ∀ x : ℝ, ‖F x‖ ≤ ‖f‖ * ‖f‖ := fun x ↦ norm_stft_le f f x 0
    refine (memLp_two_iff_integrable_sq_norm hF_cont.aestronglyMeasurable).mpr ?_
    refine (hF_int.norm.const_mul (‖f‖ * ‖f‖)).mono'
      (hF_cont.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [norm_pow, norm_norm, sq]
    exact mul_le_mul_of_nonneg_right (hF_bdd x) (norm_nonneg _)
  exact ⟨f, f, hf_pw, hf_real, hf_ne, hF_not_mem2, hF_not_int⟩

end Papers.arxiv_2507_22468

end
