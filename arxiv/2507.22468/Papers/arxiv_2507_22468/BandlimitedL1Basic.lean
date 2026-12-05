module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cheng Cheng, Baixiang Wu, Jun Xian, "Conjugate phase retrieval on graphs and with applications in
shift-invariant spaces", arXiv:2507.22468 (v1), https://arxiv.org/abs/2507.22468v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_22468/README.md. -/

public import PaperLib.Analysis.Fourier.PaleyWienerSampling

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Conjugation in `L²(ℝ, ℂ)` and `L¹([-B, B])` Fourier-Inverse Uniqueness

This module develops two foundational components used in Section 5 of Cheng,
Wu, and Xian (`arXiv:2507.22468v1`):

1. Pointwise complex conjugation `conjLp` on `L²(ℝ, ℂ)`, its frequency-reflection law
   `fourierTransform_conjLp_ae`, and Hermitian symmetry `fourierTransform_neg_of_real_ae`.
2. The bandlimited `L¹([-B, B])` Fourier-inverse integral `fourierInvIcc`, its entire extension
   (`differentiable_fourierInvIcc`), Nyquist sampling uniqueness on `x₀ + (2B)⁻¹ ℤ`
   (`fourierInvIcc_eq_zero_of_shifted_samples_eq_zero`), and twice-Nyquist modulus uniqueness on
   `x₀ + (4B)⁻¹ ℤ` (`fourierInvIcc_norm_eq_of_shifted_samples_eq`), bypassing the false intermediate
   inclusion `f ⋆ ψ^# ∈ PW¹_B ⊂ PW²_B` (see `README.md#formalization-notes`).

## Main declarations

* `Papers.arxiv_2507_22468.conjLp`, `coeFn_conjLp`, `norm_conjLp`, `conjLp_conjLp`,
  `conjLp_smul`, `fourierTransform_conjLp_ae`, `fourierTransform_neg_of_real_ae`.
* `Papers.arxiv_2507_22468.fourierInvIcc`, `differentiable_fourierInvIcc`,
  `fourierInvIcc_eq_zero_of_shifted_samples_eq_zero`, `fourierInvIcc_norm_eq_of_shifted_samples_eq`.

## Source correspondence

* Section 5: spectral toolkit underlying Theorems 5.1 and
  5.2 in `arXiv:2507.22468v1`.

## Formalization Notes

Section 5 (proof of Theorem 5.1, line 1109) asserts that `(𝓕 f)(𝓕 ψ^#) ∈ L¹([-B, B])` implies
`f ⋆ ψ^# ∈ PW¹_B ⊂ PW²_B`; `fourierInvIcc` provides the direct `L¹([-B, B])` Fourier-inverse
uniqueness theory needed without `L²` integrability of the product spectrum. See
`README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Convolution Topology

namespace Papers.arxiv_2507_22468

/-! ### Complex Conjugation in `L²(ℝ, ℂ)` and Hermitian Fourier Symmetry -/

/-- Pointwise complex conjugation on `L²(ℝ, ℂ)`. -/
def conjLp (f : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  Complex.conjCLE.toContinuousLinearMap.compLp f

/-- Unfolding equation for `conjLp`. -/
theorem conjLp_def (f : Lp ℂ 2 (volume : Measure ℝ)) :
    conjLp f = Complex.conjCLE.toContinuousLinearMap.compLp f := by rfl

/-- Almost-everywhere evaluation formula for `conjLp`. -/
theorem coeFn_conjLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (conjLp f : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ star ((f : ℝ → ℂ) x) := by
  rw [conjLp_def]
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp f] with x hx
  simpa [Complex.star_def] using hx

/-- `conjLp` preserves the `L²` norm. -/
@[simp, grind =]
theorem norm_conjLp (f : Lp ℂ 2 (volume : Measure ℝ)) : ‖conjLp f‖ = ‖f‖ := by
  have h1 : eLpNorm (conjLp f : ℝ → ℂ) 2 volume = eLpNorm (f : ℝ → ℂ) 2 volume := by
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [coeFn_conjLp f] with x hx
    rw [hx, norm_star]
  rw [Lp.norm_def, Lp.norm_def, h1]

/-- Pointwise conjugation `conjLp` is an involution on `L²(ℝ, ℂ)`. -/
@[simp]
theorem conjLp_conjLp (f : Lp ℂ 2 (volume : Measure ℝ)) : conjLp (conjLp f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjLp (conjLp f), coeFn_conjLp f] with x hx1 hx2
  rw [hx1, hx2, star_star]

/-- Semilinearity of `conjLp` with respect to complex scalar multiplication. -/
theorem conjLp_smul (c : ℂ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    conjLp (c • f) = star c • conjLp f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjLp (c • f), Lp.coeFn_smul c f,
    Lp.coeFn_smul (star c) (conjLp f), coeFn_conjLp f] with x h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h4, star_mul']

/-- Conjugation in `L²(ℝ, ℂ)` commutes with `Lp.fourierTransformₗᵢ` via frequency reflection:
`𝓕 (conjLp f) ξ = star (𝓕 f (-ξ))` almost everywhere. -/
theorem fourierTransform_conjLp_ae (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (Lp.fourierTransformₗᵢ ℝ ℂ (conjLp f) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ star ((Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) (-ξ)) := by
  let conjCLM : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
    Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ)
  let negCLM : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
    (Lp.compMeasurePreservingₗᵢ ℂ (Neg.neg : ℝ → ℝ)
      (Measure.measurePreserving_neg volume)).toContinuousLinearMap.restrictScalars ℝ
  let FL : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hnegCLM : ∀ u : Lp ℂ 2 (volume : Measure ℝ),
      (negCLM u : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (u : ℝ → ℂ) (-x) := fun u ↦
    Lp.coeFn_compMeasurePreserving u (Measure.measurePreserving_neg volume)
  have heq : FL.comp conjCLM = conjCLM.comp (negCLM.comp FL) := by
    ext1 u
    refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
      ENNReal.ofNat_ne_top).induction_on u
      (isClosed_eq (FL.comp conjCLM).continuous (conjCLM.comp (negCLM.comp FL)).continuous) ?_
    · intro φ
      let φC : 𝓢(ℝ, ℂ) := φ.postcompCLM Complex.conjCLE.toContinuousLinearMap
      have hconjφ : conjLp (φ.toLp 2 volume) = φC.toLp 2 volume := by
        refine Lp.ext ?_
        filter_upwards [coeFn_conjLp (φ.toLp 2 volume), φ.coeFn_toLp 2 volume,
          φC.coeFn_toLp 2 volume] with x h1 h2 h3
        rw [h1, h2, h3]
        rfl
      have hL1 : (FL.comp conjCLM) (φ.toLp 2 volume) = (𝓕 φC).toLp 2 volume := by
        change 𝓕 (conjLp (φ.toLp 2 volume)) = (𝓕 φC).toLp 2 volume
        rw [hconjφ, SchwartzMap.toLp_fourier_eq]
      have hFφ : (FL (φ.toLp 2 volume) : ℝ → ℂ) =ᵐ[volume] fun ξ : ℝ ↦ (𝓕 φ : 𝓢(ℝ, ℂ)) ξ := by
        have h1 : FL (φ.toLp 2 volume) = (𝓕 φ).toLp 2 volume := by
          change 𝓕 (φ.toLp 2 volume) = _
          exact SchwartzMap.toLp_fourier_eq φ
        rw [h1]
        exact (𝓕 φ : 𝓢(ℝ, ℂ)).coeFn_toLp 2 volume
      apply Lp.ext
      filter_upwards [EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℝ → ℂ)) hL1),
        (𝓕 φC : 𝓢(ℝ, ℂ)).coeFn_toLp 2 volume,
        coeFn_conjLp (negCLM (FL (φ.toLp 2 volume))),
        hnegCLM (FL (φ.toLp 2 volume)),
        (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hFφ]
        with ξ h0 h1 h2 h3 h4
      have h4' : (FL (φ.toLp 2 volume) : ℝ → ℂ) (-ξ) = (𝓕 φ : 𝓢(ℝ, ℂ)) (-ξ) := h4
      change ((FL.comp conjCLM) (φ.toLp 2 volume) : ℝ → ℂ) ξ =
        (conjLp (negCLM (FL (φ.toLp 2 volume))) : ℝ → ℂ) ξ
      rw [h0, h1, h2, h3, h4']
      change 𝓕 (fun x : ℝ ↦ star ((φ : ℝ → ℂ) x)) ξ = star (𝓕 (φ : ℝ → ℂ) (-ξ))
      simp only [Real.fourier_eq', Complex.star_def, ← integral_conj]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, map_mul, ← Complex.exp_conj]
      congr 2
      simp [Complex.conj_ofReal, map_ofNat]
  have hpt := congrArg (fun T : Lp ℂ 2 volume →L[ℝ] Lp ℂ 2 volume ↦ T f) heq
  have hae : ((FL.comp conjCLM) f : ℝ → ℂ) =ᵐ[volume]
      ((conjCLM.comp (negCLM.comp FL)) f : ℝ → ℂ) :=
    EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℝ → ℂ)) hpt)
  filter_upwards [hae, coeFn_conjLp (negCLM (FL f)), hnegCLM (FL f)] with ξ h1 h2 h3
  change ((FL.comp conjCLM) f : ℝ → ℂ) ξ = star ((FL f : ℝ → ℂ) (-ξ))
  rw [h1]
  change (conjLp (negCLM (FL f)) : ℝ → ℂ) ξ = _
  rw [h2, h3]

/-- Hermitian symmetry of the `L²` Fourier transform for real-valued `ψ ∈ L²(ℝ, ℂ)`:
`𝓕 ψ (-ξ) = star (𝓕 ψ ξ)` almost everywhere. -/
theorem fourierTransform_neg_of_real_ae {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hreal : ∀ᵐ t ∂volume, star ((ψ : ℝ → ℂ) t) = (ψ : ℝ → ℂ) t) :
    (fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) (-ξ)) =ᵐ[volume]
      fun ξ : ℝ ↦ star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ξ) := by
  have hconj : conjLp ψ = ψ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_conjLp ψ, hreal] with t h1 h2
    rw [h1, h2]
  have hF := fourierTransform_conjLp_ae ψ
  rw [hconj] at hF
  filter_upwards [hF] with ξ hξ
  have hstar := congrArg star hξ
  simpa using hstar.symm

/-! ### Fourier-Inverse Toolkit on `L¹([-B, B])` -/

/-- Inverse Fourier integral of an `L¹([-B, B])` spectral density evaluated on `ℂ`:
`fourierInvIcc B u z = ∫ ξ in Icc (-B) B, u ξ * exp (2π i z ξ)`. -/
def fourierInvIcc (B : ℝ) (u : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ ξ in Icc (-B) B, u ξ * Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))

/-- Unapplied unfolding equation for `fourierInvIcc`. -/
theorem fourierInvIcc_def (B : ℝ) (u : ℝ → ℂ) :
    fourierInvIcc B u = fun z : ℂ ↦
      ∫ ξ in Icc (-B) B, u ξ * Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ)) := by rfl

/-- Pointwise integral formula for `fourierInvIcc B u z`. -/
@[simp, grind =]
theorem fourierInvIcc_apply (B : ℝ) (u : ℝ → ℂ) (z : ℂ) :
    fourierInvIcc B u z =
      ∫ ξ in Icc (-B) B, u ξ * Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ)) := by rfl

private lemma norm_exp_two_pi_I_mul_stft (z : ℂ) (ξ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))‖ =
      Real.exp (-(2 * Real.pi * z.im * ξ)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma norm_exp_two_pi_I_mul_le_stft {B : ℝ} {z : ℂ} {ξ : ℝ} (hξ : ξ ∈ Icc (-B) B) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))‖ ≤
      Real.exp (2 * Real.pi * B * |z.im|) := by
  rw [norm_exp_two_pi_I_mul_stft]
  refine Real.exp_le_exp.mpr ?_
  have habs : |ξ| ≤ B := abs_le.mpr hξ
  have h1 : -(2 * Real.pi * z.im * ξ) ≤ |-(2 * Real.pi * z.im * ξ)| := le_abs_self _
  have h2 : |-(2 * Real.pi * z.im * ξ)| = 2 * Real.pi * |z.im| * |ξ| := by
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
  calc -(2 * Real.pi * z.im * ξ) ≤ 2 * Real.pi * |z.im| * |ξ| := h2 ▸ h1
    _ ≤ 2 * Real.pi * |z.im| * B := by gcongr
    _ = 2 * Real.pi * B * |z.im| := by ring

/-- If `u` is integrable on `[-B, B]`, then `ξ ↦ u ξ * exp(2π i z ξ)` is integrable on `[-B, B]`
for every `z ∈ ℂ`. -/
lemma integrableOn_mul_exp {B : ℝ} {u : ℝ → ℂ} (hu : IntegrableOn u (Icc (-B) B) volume)
    (z : ℂ) :
    Integrable (fun ξ : ℝ ↦ u ξ * Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ)))
      (volume.restrict (Icc (-B) B)) := by
  refine (hu.norm.const_mul (Real.exp (2 * Real.pi * B * |z.im|))).mono'
    (hu.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
  rw [norm_mul, mul_comm (Real.exp _)]
  gcongr
  exact norm_exp_two_pi_I_mul_le_stft hξ

/-- If `u` is integrable on `[-B, B]`, then `fourierInvIcc B u` is an entire function on `ℂ`. -/
theorem differentiable_fourierInvIcc {B : ℝ} {u : ℝ → ℂ}
    (hu : IntegrableOn u (Icc (-B) B) volume) :
    Differentiable ℂ (fourierInvIcc B u) := by
  by_cases hB : 0 ≤ B
  · intro z₀
    set μ : Measure ℝ := volume.restrict (Icc (-B) B)
    set F : ℂ → ℝ → ℂ := fun z ξ ↦ u ξ * Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))
    set F' : ℂ → ℝ → ℂ := fun z ξ ↦
      u ξ * (Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ)) *
        (2 * Real.pi * Complex.I * (ξ : ℂ)))
    have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ :=
      Filter.Eventually.of_forall fun z ↦ (integrableOn_mul_exp hu z).aestronglyMeasurable
    have hF_int : Integrable (F z₀) μ := integrableOn_mul_exp hu z₀
    have hF'_meas : AEStronglyMeasurable (F' z₀) μ :=
      hu.aestronglyMeasurable.mul
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
    let C : ℝ := 2 * Real.pi * B * Real.exp (2 * Real.pi * B * (‖z₀‖ + 1))
    have h_bound : ∀ᵐ ξ ∂μ, ∀ z ∈ Metric.ball z₀ 1, ‖F' z ξ‖ ≤ C * ‖u ξ‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ z hz
      have hξ_le : |ξ| ≤ B := abs_le.mpr hξ
      have hzim : |z.im| ≤ ‖z₀‖ + 1 := by
        have hd : dist z z₀ < 1 := Metric.mem_ball.mp hz
        calc |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
          _ = dist z 0 := (dist_zero_right z).symm
          _ ≤ dist z z₀ + dist z₀ 0 := dist_triangle z z₀ 0
          _ ≤ ‖z₀‖ + 1 := by rw [dist_zero_right]; linarith
      have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))‖ ≤
          Real.exp (2 * Real.pi * B * (‖z₀‖ + 1)) :=
        (norm_exp_two_pi_I_mul_le_stft hξ).trans (Real.exp_le_exp.mpr (by gcongr))
      have hcoeff : ‖(2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))‖ ≤ 2 * Real.pi * B := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
        gcongr
      dsimp only [F', C]
      rw [norm_mul, norm_mul]
      calc ‖u ξ‖ * (‖Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))‖ *
              ‖2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)‖)
          ≤ ‖u ξ‖ * (Real.exp (2 * Real.pi * B * (‖z₀‖ + 1)) * (2 * Real.pi * B)) := by
            gcongr
        _ = 2 * Real.pi * B * Real.exp (2 * Real.pi * B * (‖z₀‖ + 1)) * ‖u ξ‖ := by ring
    have h_diff : ∀ᵐ ξ ∂μ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (F · ξ) (F' z ξ) z := by
      refine Filter.Eventually.of_forall fun ξ z _ ↦ ?_
      have hlin : HasDerivAt (fun w : ℂ ↦ 2 * Real.pi * Complex.I * w * (ξ : ℂ))
          (2 * Real.pi * Complex.I * (ξ : ℂ)) z := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          (hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))
      exact (hlin.cexp).const_mul (u ξ)
    exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
      hF_meas hF_int hF'_meas h_bound (hu.norm.const_mul C) h_diff).2).differentiableAt
  · have hempty : Icc (-B) B = ∅ := Icc_eq_empty (by linarith)
    have hzero : fourierInvIcc B u = 0 := by ext z; simp [fourierInvIcc_apply, hempty]
    rw [hzero]; exact differentiable_const 0

/-- Bandwidth enlargement invariance of `fourierInvIcc` when `u` vanishes a.e. outside `[-B₁, B₁]`.
-/
theorem fourierInvIcc_mono {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) {u : ℝ → ℂ}
    (hu : ∀ᵐ ξ ∂volume, B₁ < |ξ| → u ξ = 0) (z : ℂ) :
    fourierInvIcc B₁ u z = fourierInvIcc B₂ u z := by
  rw [fourierInvIcc_apply, fourierInvIcc_apply,
    ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [hu] with ξ hξ
  by_cases hm₁ : ξ ∈ Icc (-B₁) B₁
  · have hm₂ : ξ ∈ Icc (-B₂) B₂ := Icc_subset_Icc (by linarith) hB hm₁
    rw [Set.indicator_of_mem hm₁, Set.indicator_of_mem hm₂]
  · have hlt : B₁ < |ξ| := by
      by_cases hB₁ : 0 ≤ B₁
      · rw [mem_Icc, ← abs_le] at hm₁; exact lt_of_not_ge hm₁
      · exact lt_of_lt_of_le (lt_of_not_ge hB₁) (abs_nonneg ξ)
    rw [Set.indicator_of_notMem hm₁]
    by_cases hm₂ : ξ ∈ Icc (-B₂) B₂
    · simp [Set.indicator_of_mem hm₂, hξ hlt]
    · simp [Set.indicator_of_notMem hm₂]

/-- **Nyquist sampling uniqueness for `L¹([-B, B])` spectra**: if `0 < B`, `u` is integrable on
`[-B, B]`, and `fourierInvIcc B u` vanishes on `x₀ + (2B)⁻¹ ℤ`, then `u = 0` almost everywhere on
`[-B, B]`. -/
theorem fourierInvIcc_eq_zero_of_shifted_samples_eq_zero {B : ℝ} (hB : 0 < B) (x₀ : ℝ)
    {u : ℝ → ℂ} (hu : IntegrableOn u (Icc (-B) B) volume)
    (h0 : ∀ n : ℤ, fourierInvIcc B u ((x₀ + (n : ℝ) / (2 * B) : ℝ) : ℂ) = 0) :
    u =ᵐ[volume.restrict (Icc (-B) B)] 0 := by
  have : Fact (0 < 2 * B) := ⟨by positivity⟩
  let u' : ℝ → ℂ := fun ξ ↦ u ξ * Complex.exp (2 * Real.pi * Complex.I * (x₀ : ℂ) * (ξ : ℂ))
  have hu'_int : IntegrableOn u' (Icc (-B) B) volume := by
    refine (hu.norm).mono' (hu.aestronglyMeasurable.mul
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable))
      (.of_forall fun ξ ↦ ?_)
    rw [norm_mul, norm_exp_two_pi_I_mul_stft, Complex.ofReal_im, mul_zero, zero_mul, neg_zero,
      Real.exp_zero, mul_one]
  have hu'_Ioc : IntegrableOn u' (Ioc (-B) (-B + 2 * B)) volume := by
    rw [show -B + 2 * B = B by ring]
    exact hu'_int.mono_set Ioc_subset_Icc_self
  have hu'_mem1 : MemLp u' 1 (volume.restrict (Ioc (-B) (-B + 2 * B))) :=
    memLp_one_iff_integrable.mpr hu'_Ioc
  let L : AddCircle (2 * B) → ℂ := AddCircle.liftIoc (2 * B) (-B) u'
  have hL_int : Integrable L AddCircle.haarAddCircle :=
    memLp_one_iff_integrable.mp hu'_mem1.memLp_liftIoc.haarAddCircle
  have hnegB : -B < B := by linarith
  have hlen : B - (-B) = 2 * B := by ring
  have hcoeff : ∀ n : ℤ, fourierCoeff L n = 0 := fun n ↦ by
    rw [fourierCoeff_liftIoc_eq]
    have hgen : ∀ (b : ℝ) (hb : -B < b), b = B →
        fourierCoeffOn hb u' n = fourierCoeffOn hnegB u' n := by
      rintro b hb rfl; rfl
    rw [hgen (-B + 2 * B) _ (by ring), fourierCoeffOn_eq_integral,
      intervalIntegral.integral_of_le hnegB.le, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      hlen, Complex.real_smul]
    have hint_eq : ∫ ξ in Icc (-B) B, fourier (-n) (ξ : AddCircle (2 * B)) • u' ξ =
        fourierInvIcc B u ((x₀ + ((-n : ℤ) : ℝ) / (2 * B) : ℝ) : ℂ) := by
      rw [fourierInvIcc_apply]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [u', smul_eq_mul, fourier_coe_apply]
      have hexp : Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (ξ : ℂ) /
          ((2 * B : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (x₀ : ℂ) * (ξ : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I *
            ((x₀ + ((-n : ℤ) : ℝ) / (2 * B) : ℝ) : ℂ) * (ξ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (ξ : ℂ) / ((2 * B : ℝ) : ℂ)) *
            (u ξ * Complex.exp (2 * Real.pi * Complex.I * (x₀ : ℂ) * (ξ : ℂ)))
            = u ξ * (Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (ξ : ℂ) /
                ((2 * B : ℝ) : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * (x₀ : ℂ) * (ξ : ℂ))) := by ring
        _ = u ξ * Complex.exp (2 * Real.pi * Complex.I *
              ((x₀ + ((-n : ℤ) : ℝ) / (2 * B) : ℝ) : ℂ) * (ξ : ℂ)) := by rw [hexp]
    rw [hint_eq, h0 (-n), mul_zero]
  have hL_ae : L =ᵐ[AddCircle.haarAddCircle] 0 :=
    hL_int.ae_eq_zero_of_forall_fourierCoeff_eq_zero hcoeff
  have hL_vol : ∀ᵐ t ∂(volume : Measure (AddCircle (2 * B))), L t = 0 := by
    have hL0 : ∀ᵐ t ∂AddCircle.haarAddCircle, L t = 0 := hL_ae
    rw [ae_iff] at hL0
    rw [AddCircle.volume_eq_smul_haarAddCircle, ae_iff, smul_apply, smul_eq_mul, hL0, mul_zero]
  have hmp : MeasurePreserving (β := AddCircle (2 * B)) ((↑) : ℝ → AddCircle (2 * B))
      (volume.restrict (Ioc (-B) B)) := by
    have h := AddCircle.measurePreserving_mk (2 * B) (-B)
    rwa [show -B + 2 * B = B by ring] at h
  have hu'_Ioc_zero : u' =ᵐ[volume.restrict (Ioc (-B) B)] 0 := by
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hL_vol,
      ae_restrict_mem measurableSet_Ioc] with ξ hξ hm
    simp only [Function.comp_apply, Pi.zero_apply] at hξ ⊢
    change L (ξ : AddCircle (2 * B)) = 0 at hξ
    dsimp only [L] at hξ
    rwa [AddCircle.liftIoc_coe_apply (by rwa [show -B + 2 * B = B by ring] :
      ξ ∈ Ioc (-B) (-B + 2 * B))] at hξ
  have hu'_Icc_zero : u' =ᵐ[volume.restrict (Icc (-B) B)] 0 := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  filter_upwards [hu'_Icc_zero] with ξ hξ
  simp only [Pi.zero_apply, u', mul_eq_zero] at hξ ⊢
  exact hξ.resolve_right (Complex.exp_ne_zero _)

private lemma fourierInvIcc_eq_fourierInv_indicator {B : ℝ} (u : ℝ → ℂ) (x : ℝ) :
    fourierInvIcc B u (x : ℂ) = 𝓕⁻ ((Icc (-B) B).indicator u) x := by
  rw [fourierInvIcc_apply, Real.fourierInv_eq', ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ Icc (-B) B
  · simp only [Set.indicator_of_mem hξ, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  · simp [Set.indicator_of_notMem hξ]

private lemma fourierInvIcc_norm_sq_eq_fourierInvIcc_double {B : ℝ} {u : ℝ → ℂ}
    (hu : IntegrableOn u (Icc (-B) B) volume) :
    ∃ w : ℝ → ℂ, IntegrableOn w (Icc (-(2 * B)) (2 * B)) volume ∧
      ∀ x : ℝ, ((‖fourierInvIcc B u (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = fourierInvIcc (2 * B) w (x : ℂ) := by
  let u₁ : ℝ → ℂ := (Icc (-B) B).indicator u
  let u₂ : ℝ → ℂ := fun ξ ↦ star (u₁ (-ξ))
  have hu₁ : Integrable u₁ volume := hu.integrable_indicator measurableSet_Icc
  have hu₂ : Integrable u₂ volume :=
    hu₁.comp_neg.norm.mono'
      (continuous_star.comp_aestronglyMeasurable hu₁.comp_neg.aestronglyMeasurable)
      (.of_forall fun ξ ↦ by simp [u₂])
  let w : ℝ → ℂ := u₁ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u₂
  have hw_int : Integrable w volume :=
    hu₁.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hu₂
  refine ⟨w, hw_int.integrableOn, fun x ↦ ?_⟩
  have hstar : star (fourierInvIcc B u (x : ℂ)) = 𝓕⁻ u₂ x := by
    rw [fourierInvIcc_eq_fourierInv_indicator, Real.fourierInv_eq', Real.fourierInv_eq',
      ← integral_neg_eq_self]
    change (starRingEnd ℂ) _ = _
    rw [← Complex.conjCLE_apply, ← Complex.conjCLE.integral_comp_comm]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [u₂, Complex.conjCLE_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
      map_mul, Complex.star_def, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_ofReal, map_ofNat]
  have hsq : ((‖fourierInvIcc B u (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = 𝓕⁻ w x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
      hstar, fourierInvIcc_eq_fourierInv_indicator, ← Real.fourierInv_mul_convolution_eq hu₁ hu₂ x]
  have hsupp : ∀ ξ : ℝ, 2 * B < |ξ| → w ξ = 0 := by
    intro ξ hξ
    have hzero : (fun t : ℝ ↦ u₁ t * u₂ (ξ - t)) = 0 := by
      ext t
      by_cases ht : t ∈ Icc (-B) B
      · have hnt : ξ - t ∉ Icc (-B) B := by
          intro hmem
          have h1 : |t| ≤ B := abs_le.mpr ht
          have h2 : |ξ - t| ≤ B := abs_le.mpr hmem
          have htri : |ξ| ≤ |t| + |ξ - t| := by
            calc |ξ| = |t + (ξ - t)| := by ring_nf
              _ ≤ |t| + |ξ - t| := abs_add_le _ _
          linarith
        have hneg : -(ξ - t) ∉ Icc (-B) B := by
          intro hmem; apply hnt; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
        simp only [u₂, u₁, Set.indicator_of_notMem hneg, star_zero, mul_zero, Pi.zero_apply]
      · simp only [u₁, Set.indicator_of_notMem ht, zero_mul, Pi.zero_apply]
    change (u₁ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u₂) ξ = 0
    rw [convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
    rw [hzero]
    simp
  rw [hsq, fourierInvIcc_apply, Real.fourierInv_eq', ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ Icc (-(2 * B)) (2 * B)
  · simp only [Set.indicator_of_mem hξ, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  · have hlt : 2 * B < |ξ| := by
      rw [mem_Icc, ← abs_le] at hξ
      exact lt_of_not_ge hξ
    simp only [Set.indicator_of_notMem hξ, hsupp ξ hlt, smul_zero]

/-- **Twice-Nyquist modulus uniqueness for `L¹([-B, B])` spectra**: if `0 < B`, `u` and `v` are
integrable on `[-B, B]`, and `‖fourierInvIcc B u‖ = ‖fourierInvIcc B v‖` on `x₀ + (4B)⁻¹ ℤ`, then
`‖fourierInvIcc B u x‖ = ‖fourierInvIcc B v x‖` for all `x ∈ ℝ`. -/
theorem fourierInvIcc_norm_eq_of_shifted_samples_eq {B : ℝ} (hB : 0 < B) (x₀ : ℝ)
    {u v : ℝ → ℂ} (hu : IntegrableOn u (Icc (-B) B) volume)
    (hv : IntegrableOn v (Icc (-B) B) volume)
    (h : ∀ n : ℤ,
      ‖fourierInvIcc B u ((x₀ + (n : ℝ) / (4 * B) : ℝ) : ℂ)‖ =
        ‖fourierInvIcc B v ((x₀ + (n : ℝ) / (4 * B) : ℝ) : ℂ)‖) :
    ∀ x : ℝ, ‖fourierInvIcc B u (x : ℂ)‖ = ‖fourierInvIcc B v (x : ℂ)‖ := by
  obtain ⟨wu, hwu_int, hwu_eq⟩ := fourierInvIcc_norm_sq_eq_fourierInvIcc_double hu
  obtain ⟨wv, hwv_int, hwv_eq⟩ := fourierInvIcc_norm_sq_eq_fourierInvIcc_double hv
  have h2B : 0 < 2 * B := by linarith
  have hdiff_zero : (wu - wv) =ᵐ[volume.restrict (Icc (-(2 * B)) (2 * B))] 0 := by
    refine fourierInvIcc_eq_zero_of_shifted_samples_eq_zero h2B x₀ (hwu_int.sub hwv_int) fun n ↦ ?_
    have hk : (n : ℝ) / (2 * (2 * B)) = (n : ℝ) / (4 * B) := by ring
    rw [hk, fourierInvIcc_apply]
    have hsplit : ∫ ξ in Icc (-(2 * B)) (2 * B),
        (wu - wv) ξ * Complex.exp (2 * Real.pi * Complex.I *
          ((x₀ + (n : ℝ) / (4 * B) : ℝ) : ℂ) * (ξ : ℂ)) =
        fourierInvIcc (2 * B) wu ((x₀ + (n : ℝ) / (4 * B) : ℝ) : ℂ) -
        fourierInvIcc (2 * B) wv ((x₀ + (n : ℝ) / (4 * B) : ℝ) : ℂ) := by
      simp only [fourierInvIcc_apply, Pi.sub_apply, sub_mul]
      exact integral_sub (integrableOn_mul_exp hwu_int _) (integrableOn_mul_exp hwv_int _)
    rw [hsplit, ← hwu_eq, ← hwv_eq, h n, sub_self]
  intro x
  have hsq : ((‖fourierInvIcc B u (x : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ((‖fourierInvIcc B v (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hwu_eq x, hwv_eq x, fourierInvIcc_apply, fourierInvIcc_apply]
    refine integral_congr_ae (hdiff_zero.mono fun ξ hξ ↦ ?_)
    have heq : wu ξ = wv ξ := sub_eq_zero.mp hξ
    dsimp only
    rw [heq]
  have hsqR : ‖fourierInvIcc B u (x : ℂ)‖ ^ 2 = ‖fourierInvIcc B v (x : ℂ)‖ ^ 2 := by
    exact_mod_cast hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsqR

end Papers.arxiv_2507_22468

end
