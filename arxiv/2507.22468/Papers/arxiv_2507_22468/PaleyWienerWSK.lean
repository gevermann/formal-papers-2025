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

/-!
# Shifted WSK Sampling Reconstruction in Paley–Wiener Spaces

This module formalizes Appendix Lemma A.1 and shifted Whittaker–Shannon–
Kotel'nikov (WSK) sampling uniqueness and series reconstruction in `PW²_B`
(`MeasureTheory.IsPaleyWiener B` and `MeasureTheory.Lp.IsPaleyWiener B`) from Section 3 of Cheng,
Wu, and Xian (`arXiv:2507.22468v1`).

## Main declarations

* `Papers.arxiv_2507_22468.normalizedSinc` and `Papers.arxiv_2507_22468.sincShiftLp`:
  normalized cardinal sine `Real.sinc (π * x)` and shifted `L²(ℝ, ℂ)` sampling atoms.
* `Papers.arxiv_2507_22468.isPaleyWiener_comp_add_right`,
  `Papers.arxiv_2507_22468.paleyWiener_eq_zero_of_shifted_samples_eq_zero`,
  `Papers.arxiv_2507_22468.paleyWiener_eq_of_shifted_samples_eq`, and
  `Papers.arxiv_2507_22468.paleyWiener_norm_eq_of_shifted_samples_eq`: shifted Nyquist and
  twice-Nyquist sampling uniqueness in `PW²_B`.
* `Papers.arxiv_2507_22468.paleyWiener_hasSum_wsk_lp`,
  `Papers.arxiv_2507_22468.paleyWiener_hasSum_wsk`,
  `Papers.arxiv_2507_22468.paleyWiener_tsum_wsk`,
  `Papers.arxiv_2507_22468.lp_isPaleyWiener_hasSum_wsk`, and
  `Papers.arxiv_2507_22468.lp_isPaleyWiener_hasSum_wsk_eval`: shifted WSK sampling series in
  `L²` and pointwise.

## Source correspondence

* Section 3 (`\label{cpr.pw.sec}`, `\eqref{pw.rec.for1}`) and Appendix Lemma A.1
  in `arXiv:2507.22468v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2507_22468

/-! ### Normalized Sinc Function and Shifted `L²` Sampling Atoms -/

/-- The normalized cardinal sine function `normalizedSinc x = sin (π x) / (π x)` for `x ≠ 0` and
`1` at `x = 0`, defined as `Real.sinc (π * x)`. -/
def normalizedSinc (x : ℝ) : ℝ :=
  Real.sinc (Real.pi * x)

theorem normalizedSinc_def :
    normalizedSinc = fun x : ℝ ↦ Real.sinc (Real.pi * x) := by rfl

@[simp, grind =]
theorem normalizedSinc_apply (x : ℝ) :
    normalizedSinc x = Real.sinc (Real.pi * x) := by rfl

/-- The normalized cardinal sine function equals `1` at `0`. -/
@[grind =]
theorem normalizedSinc_zero : normalizedSinc 0 = 1 := by
  simp [normalizedSinc_apply]

/-- Away from `0`, `normalizedSinc x` equals `Real.sin (Real.pi * x) / (Real.pi * x)`. -/
theorem normalizedSinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    normalizedSinc x = Real.sin (Real.pi * x) / (Real.pi * x) := by
  rw [normalizedSinc_apply, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx)]

/-- The normalized sinc function vanishes at every nonzero integer. -/
theorem normalizedSinc_int_eq_zero {n : ℤ} (hn : n ≠ 0) :
    normalizedSinc (n : ℝ) = 0 := by
  rw [normalizedSinc_of_ne_zero (Int.cast_ne_zero.mpr hn), mul_comm, Real.sin_int_mul_pi, zero_div]

/-- The normalized sinc function is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_normalizedSinc : Continuous normalizedSinc := by
  rw [normalizedSinc_def]
  exact Real.continuous_sinc.comp (continuous_const.mul continuous_id)

/-! #### Internal spectral-atom helpers for WSK reconstruction -/

private lemma integral_exp_Icc_eq_normalizedSinc {B : ℝ} (hB : 0 < B) (t : ℝ) :
    ((2 * B : ℝ) : ℂ)⁻¹ *
      ∫ ξ in Icc (-B) B, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) =
      (normalizedSinc (2 * B * t) : ℂ) := by
  have h2B : (2 * B : ℝ) ≠ 0 := by positivity
  have h2BC : ((2 * B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2B
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by linarith : -B ≤ B)]
  by_cases ht : t = 0
  · subst ht
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, normalizedSinc_zero, Complex.ofReal_one]
    have hsub : B - -B = 2 * B := by ring
    rw [hsub, Complex.real_smul, mul_one, inv_mul_cancel₀ h2BC]
  · set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, ht, or_self, not_false_eq_true]
    have hint : ∫ ξ in (-B)..B, Complex.exp (c * (ξ : ℂ)) =
        (Complex.exp (c * (B : ℂ)) - Complex.exp (c * ((-B : ℝ) : ℂ))) / c :=
      integral_exp_mul_complex hc
    rw [hint, normalizedSinc_of_ne_zero (mul_ne_zero h2B ht)]
    have hsin : (Real.sin (Real.pi * (2 * B * t)) : ℂ) =
        (Complex.exp (c * (B : ℂ)) - Complex.exp (c * ((-B : ℝ) : ℂ))) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have harg1 : ((Real.pi * (2 * B * t) : ℝ) : ℂ) * Complex.I = c * (B : ℂ) := by
        simp only [c]; push_cast; ring
      have harg2 : -((Real.pi * (2 * B * t) : ℝ) : ℂ) * Complex.I = c * ((-B : ℝ) : ℂ) := by
        simp only [c]; push_cast; ring
      rw [harg1, harg2]
      have h2I : (2 : ℂ) * Complex.I ≠ 0 := by simp
      field_simp [h2I]
      linear_combination (Complex.exp (c * ((-B : ℝ) : ℂ)) - Complex.exp (c * (B : ℂ))) *
        Complex.I_sq
    rw [Complex.ofReal_div, hsin]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    simp only [c]
    push_cast
    field_simp [h2BC, hpi, htC, hI]

private lemma memLp_two_indicator_Icc_of_bound {B C : ℝ} {g : ℝ → ℂ} (hgc : Continuous g)
    (hbd : ∀ ξ, ‖g ξ‖ ≤ C) : MemLp ((Icc (-B) B).indicator g) 2 volume := by
  have : IsFiniteMeasure (volume.restrict (Icc (-B) B)) := ⟨by simp⟩
  exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
    (MemLp.of_bound hgc.aestronglyMeasurable C (.of_forall hbd))

private def sincSpectralFun (B x₀ : ℝ) (n : ℤ) (ξ : ℝ) : ℂ :=
  (Icc (-B) B).indicator
    (fun w : ℝ ↦ ((2 * B : ℝ) : ℂ)⁻¹ *
      Complex.exp (-(2 * Real.pi * Complex.I * (x₀ + (n : ℝ) / (2 * B) : ℝ) * (w : ℂ)))) ξ

private lemma integrable_sincSpectralFun (B x₀ : ℝ) (n : ℤ) :
    Integrable (sincSpectralFun B x₀ n) volume :=
  (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc

private lemma memLp_two_sincSpectralFun (B x₀ : ℝ) (n : ℤ) :
    MemLp (sincSpectralFun B x₀ n) 2 volume := by
  refine memLp_two_indicator_Icc_of_bound (C := ‖((2 * B : ℝ) : ℂ)⁻¹‖) (by fun_prop) fun w ↦ ?_
  rw [norm_mul, Complex.norm_exp]
  have hre :
      (-(2 * (Real.pi : ℂ) * Complex.I * ((x₀ + (n : ℝ) / (2 * B) : ℝ) : ℂ) * (w : ℂ))).re
        = 0 := by
    have hmul :
        -(2 * (Real.pi : ℂ) * Complex.I * ((x₀ + (n : ℝ) / (2 * B) : ℝ) : ℂ) * (w : ℂ)) =
          ((-(2 * Real.pi * (x₀ + (n : ℝ) / (2 * B)) * w) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero, mul_one]

private lemma fourierInv_sincSpectralFun {B : ℝ} (hB : 0 < B) (x₀ : ℝ) (n : ℤ) (x : ℝ) :
    𝓕⁻ (sincSpectralFun B x₀ n) x = (normalizedSinc (2 * B * (x - x₀) - (n : ℝ)) : ℂ) := by
  rw [Real.fourierInv_eq']
  have hrew : (fun w : ℝ ↦
      Complex.exp (↑(2 * Real.pi * inner ℝ w x) * Complex.I) • sincSpectralFun B x₀ n w) =
      (Icc (-B) B).indicator (fun w : ℝ ↦ ((2 * B : ℝ) : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I *
          ((x - x₀ - (n : ℝ) / (2 * B) : ℝ) : ℂ) * (w : ℂ))) := by
    ext w
    by_cases hw : w ∈ Icc (-B) B
    · simp only [sincSpectralFun, Set.indicator_of_mem hw, smul_eq_mul,
        RCLike.inner_apply, conj_trivial]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp [sincSpectralFun, Set.indicator_of_notMem hw]
  rw [hrew, integral_indicator measurableSet_Icc, integral_const_mul,
    integral_exp_Icc_eq_normalizedSinc hB]
  congr 2
  have h2B : (2 * B : ℝ) ≠ 0 := by positivity
  field_simp [h2B]

private lemma coeFn_fourierInv_toLp_aux {g : ℝ → ℂ} (hg : Integrable g volume)
    (hg₂ : MemLp g 2 volume) :
    (⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hg₂.toLp g)) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ g := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hg.continuous_fourierInv.locallyIntegrable
    fun φ ↦ ?_
  change ((𝓕⁻ (hg₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) φ = _
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hg hg₂.coeFn_toLp φ

/-- The shifted normalized sinc function `x ↦ normalizedSinc (2B(x - x₀) - n)` is square-integrable
on `ℝ` for every `0 < B`, `x₀ ∈ ℝ`, and `n ∈ ℤ`. -/
theorem memLp_two_normalizedSinc_shift {B : ℝ} (hB : 0 < B) (x₀ : ℝ) (n : ℤ) :
    MemLp (fun x : ℝ ↦ (normalizedSinc (2 * B * (x - x₀) - (n : ℝ)) : ℂ)) 2 volume := by
  have hae := coeFn_fourierInv_toLp_aux (integrable_sincSpectralFun B x₀ n)
    (memLp_two_sincSpectralFun B x₀ n)
  refine (Lp.memLp ((Lp.fourierTransformₗᵢ ℝ ℂ).symm
    ((memLp_two_sincSpectralFun B x₀ n).toLp _))).ae_eq ?_
  filter_upwards [hae] with x hx
  rw [hx, fourierInv_sincSpectralFun hB x₀ n x]

/-- The shifted normalized sinc atom `x ↦ normalizedSinc (2B(x - x₀) - n)` belongs to the
Paley–Wiener space `PW²_B` for every `0 < B`, `x₀ ∈ ℝ`, and `n ∈ ℤ`. -/
theorem isPaleyWiener_normalizedSinc_shift {B : ℝ} (hB : 0 < B) (x₀ : ℝ) (n : ℤ) :
    IsPaleyWiener B (fun x : ℝ ↦ (normalizedSinc (2 * B * (x - x₀) - (n : ℝ)) : ℂ)) := by
  have hmem := memLp_two_normalizedSinc_shift hB x₀ n
  refine (isPaleyWiener_iff_lp hmem).mpr ?_
  have hae := coeFn_fourierInv_toLp_aux (integrable_sincSpectralFun B x₀ n)
    (memLp_two_sincSpectralFun B x₀ n)
  have hlp : hmem.toLp (fun x : ℝ ↦ (normalizedSinc (2 * B * (x - x₀) - (n : ℝ)) : ℂ)) =
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm
        ((memLp_two_sincSpectralFun B x₀ n).toLp (sincSpectralFun B x₀ n)) := by
    refine Lp.ext ?_
    filter_upwards [hmem.coeFn_toLp, hae] with x hx1 hx2
    rw [hx1, hx2, fourierInv_sincSpectralFun hB x₀ n x]
  rw [hlp, Lp.isPaleyWiener_iff, (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
  filter_upwards [(memLp_two_sincSpectralFun B x₀ n).coeFn_toLp] with ξ hξ hlt
  rw [hξ, sincSpectralFun, Set.indicator_of_notMem]
  intro hmem'
  exact absurd (abs_le.mpr hmem') (not_le_of_gt hlt)

/-- The `L²(ℝ, ℂ)` element representing the shifted normalized sinc atom
`x ↦ normalizedSinc (2B(x - x₀) - n)` for `0 < B`. -/
def sincShiftLp {B : ℝ} (hB : 0 < B) (x₀ : ℝ) (n : ℤ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_two_normalizedSinc_shift hB x₀ n).toLp
    (fun x : ℝ ↦ (normalizedSinc (2 * B * (x - x₀) - (n : ℝ)) : ℂ))

theorem sincShiftLp_def {B : ℝ} (hB : 0 < B) (x₀ : ℝ) (n : ℤ) :
    sincShiftLp hB x₀ n =
      (memLp_two_normalizedSinc_shift hB x₀ n).toLp
        (fun x : ℝ ↦ (normalizedSinc (2 * B * (x - x₀) - (n : ℝ)) : ℂ)) := by rfl

/-- For `0 < B`, `sincShiftLp hB x₀ n` agrees almost everywhere on `ℝ` with
`x ↦ normalizedSinc (2B(x - x₀) - n)`. -/
theorem coeFn_sincShiftLp {B : ℝ} (hB : 0 < B) (x₀ : ℝ) (n : ℤ) :
    (sincShiftLp hB x₀ n : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (normalizedSinc (2 * B * (x - x₀) - (n : ℝ)) : ℂ) := by
  rw [sincShiftLp_def]
  exact (memLp_two_normalizedSinc_shift hB x₀ n).coeFn_toLp

private lemma sincShiftLp_eq_fourierInv {B : ℝ} (hB : 0 < B) (x₀ : ℝ) (n : ℤ) :
    sincShiftLp hB x₀ n =
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm
        ((memLp_two_sincSpectralFun B x₀ n).toLp (sincSpectralFun B x₀ n)) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_sincShiftLp hB x₀ n,
    coeFn_fourierInv_toLp_aux (integrable_sincSpectralFun B x₀ n)
      (memLp_two_sincSpectralFun B x₀ n)] with x hx1 hx2
  rw [hx1, hx2, fourierInv_sincSpectralFun hB x₀ n x]

/-! ### Shifted WSK Sampling Uniqueness and Series Reconstruction (Lemma A.1) -/

/-- Shifting the argument of a Paley–Wiener function by `x₀ : ℝ` preserves `PW²_B`. -/
theorem isPaleyWiener_comp_add_right {B : ℝ} {f : ℝ → ℂ} (hf : IsPaleyWiener B f) (x₀ : ℝ) :
    IsPaleyWiener B (fun x : ℝ ↦ f (x + x₀)) := by
  have htr_pw : Lp.IsPaleyWiener B (Gabor.translateLp (-x₀) (hf.memLp_two.toLp f)) :=
    hf.lp_isPaleyWiener.translate (-x₀)
  have hae : (Gabor.translateLp (-x₀) (hf.memLp_two.toLp f) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ f (x + x₀) := by
    filter_upwards [Gabor.coeFn_translateLp_toLp (-x₀) hf.memLp_two] with x hx
    simp only [Gabor.translateFun_apply, sub_neg_eq_add] at hx
    exact hx
  exact htr_pw.isPaleyWiener_coeFn.of_ae_eq hae

/-- Shifted Whittaker–Shannon–Nyquist sampling uniqueness: a continuous `f ∈ PW²_B` (`0 < B`) that
vanishes on the shifted Nyquist lattice `x₀ + (2B)⁻¹ ℤ` vanishes identically on `ℝ`. -/
theorem paleyWiener_eq_zero_of_shifted_samples_eq_zero {B : ℝ} (hB : 0 < B) (x₀ : ℝ)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_pw : IsPaleyWiener B f)
    (h0 : ∀ n : ℤ, f (x₀ + (n : ℝ) / (2 * B)) = 0) : ∀ x : ℝ, f x = 0 := by
  have hg_cont : Continuous (fun t : ℝ ↦ f (t + x₀)) :=
    hf_cont.comp (continuous_id.add continuous_const)
  have hg_pw : IsPaleyWiener B (fun t : ℝ ↦ f (t + x₀)) := isPaleyWiener_comp_add_right hf_pw x₀
  have hzero := paleyWiener_eq_zero_of_samples_eq_zero hB hg_cont hg_pw
    fun n ↦ by rw [add_comm]; exact h0 n
  intro x
  simpa [sub_add_cancel] using hzero (x - x₀)

/-- Two continuous functions in `PW²_B` (`0 < B`) that agree on a shifted Nyquist lattice
`x₀ + (2B)⁻¹ ℤ` agree everywhere on `ℝ`. -/
theorem paleyWiener_eq_of_shifted_samples_eq {B : ℝ} (hB : 0 < B) (x₀ : ℝ)
    {f g : ℝ → ℂ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_pw : IsPaleyWiener B f) (hg_pw : IsPaleyWiener B g)
    (h : ∀ n : ℤ, f (x₀ + (n : ℝ) / (2 * B)) = g (x₀ + (n : ℝ) / (2 * B))) :
    ∀ x : ℝ, f x = g x := fun x ↦
  sub_eq_zero.mp (paleyWiener_eq_zero_of_shifted_samples_eq_zero hB x₀ (hf_cont.sub hg_cont)
    (hf_pw.sub hg_pw) (fun n ↦ sub_eq_zero.mpr (h n)) x)

/-- Shifted twice-Nyquist magnitude sampling uniqueness: if two continuous `f, g ∈ PW²_B` (`0 < B`)
have equal moduli on `x₀ + (4B)⁻¹ ℤ`, then `‖f x‖ = ‖g x‖` for all `x ∈ ℝ`. -/
theorem paleyWiener_norm_eq_of_shifted_samples_eq {B : ℝ} (hB : 0 < B) (x₀ : ℝ)
    {f g : ℝ → ℂ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_pw : IsPaleyWiener B f) (hg_pw : IsPaleyWiener B g)
    (h : ∀ n : ℤ, ‖f (x₀ + (n : ℝ) / (4 * B))‖ = ‖g (x₀ + (n : ℝ) / (4 * B))‖) :
    ∀ x : ℝ, ‖f x‖ = ‖g x‖ := by
  have hshift := paleyWiener_norm_eq_of_samples_eq hB
    (hf_cont.comp (continuous_id.add continuous_const))
    (hg_cont.comp (continuous_id.add continuous_const))
    (isPaleyWiener_comp_add_right hf_pw x₀) (isPaleyWiener_comp_add_right hg_pw x₀) fun n ↦ by
      rw [add_comm]; exact h n
  intro x
  simpa [sub_add_cancel] using hshift (x - x₀)

/-! #### WSK series convergence (`L²` and pointwise) -/

private lemma fourierCoeffOn_fourier_eq {B : ℝ} (hB : 0 < B) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_pw : IsPaleyWiener B f) (n : ℤ) :
    fourierCoeffOn (by linarith : -B < B)
      (Lp.fourierTransformₗᵢ ℝ ℂ (hf_pw.memLp_two.toLp f) : ℝ → ℂ) (-n) =
      ((2 * B : ℝ) : ℂ)⁻¹ * f ((n : ℝ) / (2 * B)) := by
  have hnegB : -B < B := by linarith
  have hlen : B - (-B) = 2 * B := by ring
  rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hnegB.le,
    Measure.restrict_congr_set Ioc_ae_eq_Icc, hlen, Complex.real_smul, one_div,
    Complex.ofReal_inv]
  congr 1
  rw [hf_pw.eq_paleyWienerExt_of_continuous hf_cont ((n : ℝ) / (2 * B)), Lp.paleyWienerExt_apply]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [neg_neg, smul_eq_mul, fourier_coe_apply]
  rw [mul_comm]
  congr 2
  push_cast
  ring

private lemma indicator_ae_eq_of_restrict {s : Set ℝ} (hs : MeasurableSet s) {g₁ g₂ : ℝ → ℂ}
    (h : g₁ =ᵐ[volume.restrict s] g₂) : s.indicator g₁ =ᵐ[volume] s.indicator g₂ := by
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {ξ : ℝ | s.indicator g₁ ξ ≠ s.indicator g₂ ξ} ⊆ s ∩ {ξ : ℝ | g₁ ξ ≠ g₂ ξ} := by
    intro ξ hξ
    by_cases hm : ξ ∈ s
    · exact ⟨hm, by simpa [Set.indicator_of_mem hm] using hξ⟩
    · exfalso; apply hξ; simp [Set.indicator_of_notMem hm]
  refine measure_mono_null hsub ?_
  have h0 : volume.restrict s {ξ : ℝ | g₁ ξ ≠ g₂ ξ} = 0 := ae_iff.mp h
  rwa [Measure.restrict_apply' hs, Set.inter_comm] at h0

private lemma ae_volume_of_ae_haarAddCircle {T : ℝ} [hT : Fact (0 < T)]
    {p : AddCircle T → Prop} (h : ∀ᵐ t ∂(@AddCircle.haarAddCircle T hT), p t) :
    ∀ᵐ t ∂(volume : Measure (AddCircle T)), p t := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ae_iff, smul_apply, smul_eq_mul,
    ae_iff.mp h, mul_zero]

private lemma memLp_circleToL2_fun (B : ℝ) [hT : Fact (0 < 2 * B)]
    (u : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * B) hT)) :
    MemLp ((Ioc (-B) B).indicator (fun ξ : ℝ ↦ (u : AddCircle (2 * B) → ℂ) ξ)) 2 volume := by
  have hmp : MeasurePreserving (β := AddCircle (2 * B)) ((↑) : ℝ → AddCircle (2 * B))
      (volume.restrict (Ioc (-B) B)) := by
    have h := AddCircle.measurePreserving_mk (2 * B) (-B)
    rwa [show -B + 2 * B = B by ring] at h
  exact (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr
    ((Lp.memLp u).of_haarAddCircle.comp_measurePreserving hmp)

private def circleToL2 (B : ℝ) [hT : Fact (0 < 2 * B)] :
    Lp ℂ 2 (@AddCircle.haarAddCircle (2 * B) hT) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) := by
  have hmp : MeasurePreserving (β := AddCircle (2 * B)) ((↑) : ℝ → AddCircle (2 * B))
      (volume.restrict (Ioc (-B) B)) := by
    have h := AddCircle.measurePreserving_mk (2 * B) (-B)
    rwa [show -B + 2 * B = B by ring] at h
  let F : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * B) hT) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    { toFun := fun u ↦ (memLp_circleToL2_fun B u).toLp _
      map_add' := fun u v ↦ by
        refine Lp.ext ?_
        have hae_vol : (⇑(u + v) : AddCircle (2 * B) → ℂ) =ᵐ[volume]
            fun t ↦ (u : AddCircle (2 * B) → ℂ) t + (v : AddCircle (2 * B) → ℂ) t :=
          ae_volume_of_ae_haarAddCircle (Lp.coeFn_add u v)
        have hind := indicator_ae_eq_of_restrict measurableSet_Ioc
          (hmp.quasiMeasurePreserving.ae_eq_comp hae_vol)
        filter_upwards [(memLp_circleToL2_fun B (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_circleToL2_fun B u).toLp _) ((memLp_circleToL2_fun B v).toLp _),
          (memLp_circleToL2_fun B u).coeFn_toLp, (memLp_circleToL2_fun B v).coeFn_toLp, hind] with
          ξ h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        change (Ioc (-B) B).indicator (⇑(u + v) ∘ QuotientAddGroup.mk) ξ = _
        rw [h5]
        by_cases hm : ξ ∈ Ioc (-B) B <;> simp [Set.indicator, hm]
      map_smul' := fun c u ↦ by
        refine Lp.ext ?_
        have hae_vol : (⇑(c • u) : AddCircle (2 * B) → ℂ) =ᵐ[volume]
            fun t ↦ c • (u : AddCircle (2 * B) → ℂ) t :=
          ae_volume_of_ae_haarAddCircle (Lp.coeFn_smul c u)
        have hind := indicator_ae_eq_of_restrict measurableSet_Ioc
          (hmp.quasiMeasurePreserving.ae_eq_comp hae_vol)
        filter_upwards [(memLp_circleToL2_fun B (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_circleToL2_fun B u).toLp _),
          (memLp_circleToL2_fun B u).coeFn_toLp, hind] with ξ h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        change (Ioc (-B) B).indicator (⇑(c • u) ∘ QuotientAddGroup.mk) ξ = _
        rw [h4]
        by_cases hm : ξ ∈ Ioc (-B) B <;> simp [Set.indicator, hm] }
  refine F.mkContinuous (Real.sqrt (2 * B)) fun u ↦ ?_
  have hnorm_eq : ‖F u‖ = Real.sqrt (2 * B) * ‖u‖ := by
    have he1 : eLpNorm ((Ioc (-B) B).indicator (fun ξ : ℝ ↦ (u : AddCircle (2 * B) → ℂ) ξ))
        2 volume = eLpNorm (u : AddCircle (2 * B) → ℂ) 2 volume := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet]
      exact eLpNorm_comp_measurePreserving
        ((Lp.memLp u).of_haarAddCircle.aestronglyMeasurable) hmp
    have he2 : eLpNorm (u : AddCircle (2 * B) → ℂ) 2 volume =
        ENNReal.ofReal (Real.sqrt (2 * B)) *
          eLpNorm (u : AddCircle (2 * B) → ℂ) 2 (@AddCircle.haarAddCircle (2 * B) hT) := by
      rw [AddCircle.volume_eq_smul_haarAddCircle,
        eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hT.out).ne']
      congr 1
      have hhalf : ((1 : ℝ≥0∞) / 2).toReal = (1 : ℝ) / 2 := by simp
      rw [hhalf, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_pos hT.out]
    have heF : eLpNorm (F u : ℝ → ℂ) 2 volume =
        eLpNorm ((Ioc (-B) B).indicator (fun ξ : ℝ ↦ (u : AddCircle (2 * B) → ℂ) ξ)) 2 volume :=
      eLpNorm_congr_ae (memLp_circleToL2_fun B u).coeFn_toLp
    rw [show ‖F u‖ = (eLpNorm (F u : ℝ → ℂ) 2 volume).toReal from Lp.norm_def (F u),
      show ‖u‖ = (eLpNorm (u : AddCircle (2 * B) → ℂ) 2
          (@AddCircle.haarAddCircle (2 * B) hT)).toReal from Lp.norm_def u,
      heF, he1, he2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact hnorm_eq.le

private lemma coeFn_circleToL2 (B : ℝ) [hT : Fact (0 < 2 * B)]
    (u : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * B) hT)) :
    (circleToL2 B u : ℝ → ℂ) =ᵐ[volume]
      (Ioc (-B) B).indicator (fun ξ : ℝ ↦ (u : AddCircle (2 * B) → ℂ) ξ) :=
  (memLp_circleToL2_fun B u).coeFn_toLp

private lemma paleyWiener_hasSum_wsk_lp_zero {B : ℝ} (hB : 0 < B) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_pw : IsPaleyWiener B f) :
    HasSum (fun n : ℤ ↦ f ((n : ℝ) / (2 * B)) • sincShiftLp hB 0 n) (hf_pw.memLp_two.toLp f) := by
  have : Fact (0 < 2 * B) := ⟨by positivity⟩
  set fLp : Lp ℂ 2 (volume : Measure ℝ) := hf_pw.memLp_two.toLp f
  set fHat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ fLp : ℝ → ℂ)
  have hnegB : -B < B := by linarith
  have hmp : MeasurePreserving (β := AddCircle (2 * B)) ((↑) : ℝ → AddCircle (2 * B))
      (volume.restrict (Ioc (-B) B)) := by
    have h := AddCircle.measurePreserving_mk (2 * B) (-B)
    rwa [show -B + 2 * B = B by ring] at h
  have hL2 : MemLp fHat 2 (volume.restrict (Ioc (-B) (-B + 2 * B))) := by
    rw [show -B + 2 * B = B by ring]
    exact (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ fLp)).restrict (Ioc (-B) B)
  have hLift_mem : MemLp (AddCircle.liftIoc (2 * B) (-B) fHat) 2
      (@AddCircle.haarAddCircle (2 * B) _) := hL2.memLp_liftIoc.haarAddCircle
  set u : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * B) _) := hLift_mem.toLp _
  have hsum_neg : HasSum (fun n : ℤ ↦ fourierCoeff u (-n) • fourierLp 2 (-n)) u :=
    (Equiv.neg ℤ).hasSum_iff.mpr (hasSum_fourier_series_L2 u)
  have hsum_L2_hat := hsum_neg.map (circleToL2 B) (circleToL2 B).continuous
  have hcircle_u : circleToL2 B u = Lp.fourierTransformₗᵢ ℝ ℂ fLp := by
    refine Lp.ext ?_
    have hu_ae : (u : AddCircle (2 * B) → ℂ) =ᵐ[volume] AddCircle.liftIoc (2 * B) (-B) fHat :=
      ae_volume_of_ae_haarAddCircle hLift_mem.coeFn_toLp
    have hcomp : (fun ξ : ℝ ↦ (u : AddCircle (2 * B) → ℂ) ξ) =ᵐ[volume.restrict (Ioc (-B) B)]
        fHat := by
      filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hu_ae,
        ae_restrict_mem measurableSet_Ioc] with ξ hξ hm
      simp only [Function.comp_apply] at hξ
      rw [hξ, AddCircle.liftIoc_coe_apply (by rwa [show -B + 2 * B = B by ring] :
        ξ ∈ Ioc (-B) (-B + 2 * B))]
    have hind := indicator_ae_eq_of_restrict measurableSet_Ioc hcomp
    have hind_fHat : (Ioc (-B) B).indicator fHat =ᵐ[volume] fHat := by
      refine (indicator_ae_eq_of_ae_eq_set Ioc_ae_eq_Icc).trans ?_
      filter_upwards [(Lp.isPaleyWiener_iff.mp hf_pw.lp_isPaleyWiener)] with ξ hξ
      by_cases hm : ξ ∈ Icc (-B) B
      · exact Set.indicator_of_mem hm _
      · rw [Set.indicator_of_notMem hm]
        exact (hξ (lt_of_not_ge (by rwa [mem_Icc, ← abs_le] at hm))).symm
    exact (coeFn_circleToL2 B u).trans (hind.trans hind_fHat)
  rw [hcircle_u] at hsum_L2_hat
  have hsum_inv := hsum_L2_hat.map (Lp.fourierTransformₗᵢ ℝ ℂ).symm
    (Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous
  rw [(Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply] at hsum_inv
  refine hsum_inv.congr_fun fun n ↦ ?_
  have hcoeff : fourierCoeff u (-n) = ((2 * B : ℝ) : ℂ)⁻¹ * f ((n : ℝ) / (2 * B)) := by
    have h1 : fourierCoeff u (-n) = fourierCoeff (AddCircle.liftIoc (2 * B) (-B) fHat) (-n) :=
      congrFun (fourierCoeff_congr_ae hLift_mem.coeFn_toLp) (-n)
    rw [h1, fourierCoeff_liftIoc_eq]
    have h2 : fourierCoeffOn (lt_add_of_pos_right (-B) (by positivity : 0 < 2 * B)) fHat (-n) =
        fourierCoeffOn hnegB fHat (-n) := by
      have hgen : ∀ (b : ℝ) (hb : -B < b), b = B →
          fourierCoeffOn hb fHat (-n) = fourierCoeffOn hnegB fHat (-n) := by
        rintro b hb rfl; rfl
      exact hgen (-B + 2 * B) _ (by ring)
    rw [h2]
    exact fourierCoeffOn_fourier_eq hB hf_cont hf_pw n
  have hterm : circleToL2 B (fourierCoeff u (-n) • fourierLp 2 (-n)) =
      f ((n : ℝ) / (2 * B)) •
        (memLp_two_sincSpectralFun B 0 n).toLp (sincSpectralFun B 0 n) := by
    rw [map_smul, hcoeff]
    refine Lp.ext ?_
    have hfour_vol : (⇑(@fourierLp (2 * B) _ 2 _ (-n)) : AddCircle (2 * B) → ℂ) =ᵐ[volume]
        fourier (-n) := ae_volume_of_ae_haarAddCircle (coeFn_fourierLp 2 (-n))
    have hind : (Ioc (-B) B).indicator
        (fun ξ : ℝ ↦ (⇑(@fourierLp (2 * B) _ 2 _ (-n)) : AddCircle (2 * B) → ℂ) ξ) =ᵐ[volume]
        (Icc (-B) B).indicator (fun ξ : ℝ ↦ fourier (-n) (ξ : AddCircle (2 * B))) :=
      (indicator_ae_eq_of_restrict measurableSet_Ioc
        (hmp.quasiMeasurePreserving.ae_eq_comp hfour_vol)).trans
        (indicator_ae_eq_of_ae_eq_set Ioc_ae_eq_Icc)
    filter_upwards [Lp.coeFn_smul (((2 * B : ℝ) : ℂ)⁻¹ * f ((n : ℝ) / (2 * B)))
        (circleToL2 B (fourierLp 2 (-n))),
      coeFn_circleToL2 B (fourierLp 2 (-n)), hind,
      Lp.coeFn_smul (f ((n : ℝ) / (2 * B))) ((memLp_two_sincSpectralFun B 0 n).toLp _),
      (memLp_two_sincSpectralFun B 0 n).coeFn_toLp] with ξ h1 h2 h3 h4 h5
    rw [h1, Pi.smul_apply, h2, h3, h4, Pi.smul_apply, h5]
    by_cases hm : ξ ∈ Icc (-B) B
    · simp only [sincSpectralFun, Set.indicator_of_mem hm, smul_eq_mul, fourier_coe_apply,
        zero_add]
      have hexp : Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (ξ : ℂ) /
          ((2 * B : ℝ) : ℂ)) =
          Complex.exp (-(2 * Real.pi * Complex.I * (((n : ℝ) / (2 * B) : ℝ) : ℂ) * (ξ : ℂ))) := by
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    · simp [sincSpectralFun, Set.indicator_of_notMem hm]
  change f ((n : ℝ) / (2 * B)) • sincShiftLp hB 0 n =
    (Lp.fourierTransformₗᵢ ℝ ℂ).symm (circleToL2 B (fourierCoeff u (-n) • fourierLp 2 (-n)))
  rw [hterm, map_smul, sincShiftLp_eq_fourierInv]

/-- **Shifted Whittaker–Shannon–Kotel'nikov (WSK) sampling theorem in `L²(ℝ, ℂ)`**:
for `0 < B`, `x₀ ∈ ℝ`, and any continuous `f ∈ PW²_B`, the shifted sampling series
`∑ n : ℤ, f (x₀ + n / (2B)) • sincShiftLp hB x₀ n` converges unconditionally to `f` in
`L²(ℝ, ℂ)`. -/
theorem paleyWiener_hasSum_wsk_lp {B : ℝ} (hB : 0 < B) (x₀ : ℝ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_pw : IsPaleyWiener B f) :
    HasSum (fun n : ℤ ↦ f (x₀ + (n : ℝ) / (2 * B)) • sincShiftLp hB x₀ n)
      (hf_pw.memLp_two.toLp f) := by
  let g : ℝ → ℂ := fun t ↦ f (t + x₀)
  have hg_cont : Continuous g := hf_cont.comp (continuous_id.add continuous_const)
  have hg_pw : IsPaleyWiener B g := isPaleyWiener_comp_add_right hf_pw x₀
  have hsum_tr := (paleyWiener_hasSum_wsk_lp_zero hB hg_cont hg_pw).map
    (Gabor.translateLp x₀) (Gabor.translateLp x₀).continuous
  have htarget : Gabor.translateLp x₀ (hg_pw.memLp_two.toLp g) = hf_pw.memLp_two.toLp f := by
    refine Lp.ext ?_
    filter_upwards [Gabor.coeFn_translateLp_toLp x₀ hg_pw.memLp_two,
      hf_pw.memLp_two.coeFn_toLp] with x hx1 hx2
    simp only [Gabor.translateFun_apply, g, sub_add_cancel] at hx1
    exact hx1.trans hx2.symm
  rw [htarget] at hsum_tr
  refine hsum_tr.congr_fun fun n ↦ ?_
  change f (x₀ + (n : ℝ) / (2 * B)) • sincShiftLp hB x₀ n =
    Gabor.translateLp x₀ (g ((n : ℝ) / (2 * B)) • sincShiftLp hB 0 n)
  rw [map_smul, show g ((n : ℝ) / (2 * B)) = f (x₀ + (n : ℝ) / (2 * B)) by simp [g, add_comm]]
  congr 1
  refine Lp.ext ?_
  have hqmp := (measurePreserving_sub_right (volume : Measure ℝ) x₀).quasiMeasurePreserving
  filter_upwards [coeFn_sincShiftLp hB x₀ n, Gabor.coeFn_translateLp x₀ (sincShiftLp hB 0 n),
    hqmp.ae_eq_comp (coeFn_sincShiftLp hB 0 n)] with x h1 h2 h3
  simp only [Gabor.translateFun_apply, Function.comp_apply, sub_zero] at h2 h3
  rw [h1, h2, h3]

/-- **Shifted Whittaker–Shannon–Kotel'nikov (WSK) sampling theorem (pointwise)**: for `0 < B`,
`x₀ ∈ ℝ`, continuous `f ∈ PW²_B`, and every `x ∈ ℝ`, the shifted sampling series
`∑ n : ℤ, f (x₀ + n / (2B)) * normalizedSinc (2B(x - x₀) - n)` converges unconditionally
to `f x`. -/
theorem paleyWiener_hasSum_wsk {B : ℝ} (hB : 0 < B) (x₀ : ℝ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_pw : IsPaleyWiener B f) (x : ℝ) :
    HasSum (fun n : ℤ ↦
      f (x₀ + (n : ℝ) / (2 * B)) * (normalizedSinc (2 * B * (x - x₀) - (n : ℝ)) : ℂ)) (f x) := by
  have hsum_hat := (paleyWiener_hasSum_wsk_lp hB x₀ hf_cont hf_pw).map
    (Lp.fourierTransformₗᵢ ℝ ℂ) (Lp.fourierTransformₗᵢ ℝ ℂ).continuous
  let ψ_fun : ℝ → ℂ := (Icc (-B) B).indicator
    (fun ξ : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))))
  have hψ_mem : MemLp ψ_fun 2 volume :=
    memLp_two_indicator_Icc_of_bound (C := 1) (by fun_prop) fun ξ ↦ by
      rw [Complex.norm_exp]
      have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ξ : ℂ))).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre, Real.exp_zero]
  set ψ : Lp ℂ 2 (volume : Measure ℝ) := hψ_mem.toLp ψ_fun
  have hsum_inner := hsum_hat.map (innerSL ℂ ψ) (innerSL ℂ ψ).continuous
  have htarget : innerSL ℂ ψ (Lp.fourierTransformₗᵢ ℝ ℂ (hf_pw.memLp_two.toLp f)) = f x := by
    rw [innerSL_apply_apply, L2.inner_def,
      hf_pw.eq_paleyWienerExt_of_continuous hf_cont x, Lp.paleyWienerExt_apply,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hψ_mem.coeFn_toLp] with ξ hξ
    rw [RCLike.inner_apply, hξ]
    by_cases hm : ξ ∈ Icc (-B) B
    · simp only [ψ_fun, Set.indicator_of_mem hm, ← Complex.exp_conj]
      congr 2
      simp [Complex.conj_ofReal, map_ofNat]
    · simp [ψ_fun, Set.indicator_of_notMem hm]
  rw [htarget] at hsum_inner
  refine hsum_inner.congr_fun fun n ↦ ?_
  change f (x₀ + (n : ℝ) / (2 * B)) * (normalizedSinc (2 * B * (x - x₀) - (n : ℝ)) : ℂ) =
    innerSL ℂ ψ (Lp.fourierTransformₗᵢ ℝ ℂ (f (x₀ + (n : ℝ) / (2 * B)) • sincShiftLp hB x₀ n))
  rw [map_smul, map_smul, smul_eq_mul]
  congr 1
  rw [sincShiftLp_eq_fourierInv, (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply,
    innerSL_apply_apply, L2.inner_def, ← fourierInv_sincSpectralFun hB x₀ n x, Real.fourierInv_eq']
  refine integral_congr_ae ?_
  filter_upwards [hψ_mem.coeFn_toLp, (memLp_two_sincSpectralFun B x₀ n).coeFn_toLp] with ξ h1 h2
  rw [RCLike.inner_apply, h1, h2]
  by_cases hm : ξ ∈ Icc (-B) B
  · simp only [ψ_fun, sincSpectralFun, Set.indicator_of_mem hm, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, ← Complex.exp_conj]
    rw [mul_comm]
    congr 2
    simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  · simp [ψ_fun, sincSpectralFun, Set.indicator_of_notMem hm]

/-- Shifted Whittaker–Shannon–Kotel'nikov (WSK) sampling reconstruction for continuous
`f ∈ PW²_B` (`0 < B`) written with `tsum`. -/
theorem paleyWiener_tsum_wsk {B : ℝ} (hB : 0 < B) (x₀ : ℝ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_pw : IsPaleyWiener B f) (x : ℝ) :
    f x = ∑' n : ℤ,
      f (x₀ + (n : ℝ) / (2 * B)) * (normalizedSinc (2 * B * (x - x₀) - (n : ℝ)) : ℂ) :=
  (paleyWiener_hasSum_wsk hB x₀ hf_cont hf_pw x).tsum_eq.symm

/-- **Shifted WSK sampling theorem in `L²(ℝ, ℂ)` for `Lp.IsPaleyWiener`**:
for `0 < B`, `x₀ ∈ ℝ`, and any `f ∈ L²(ℝ, ℂ)` satisfying `Lp.IsPaleyWiener B f`, the shifted
sampling series evaluated on its canonical entire representative `Lp.paleyWienerExt B f` converges
unconditionally to `f` in `L²(ℝ, ℂ)`. -/
theorem lp_isPaleyWiener_hasSum_wsk {B : ℝ} (hB : 0 < B) (x₀ : ℝ)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWiener B f) :
    HasSum (fun n : ℤ ↦
      Lp.paleyWienerExt B f ((x₀ + (n : ℝ) / (2 * B) : ℝ) : ℂ) • sincShiftLp hB x₀ n) f := by
  let fc : ℝ → ℂ := fun t ↦ Lp.paleyWienerExt B f (t : ℂ)
  have hfc_cont : Continuous fc :=
    (Lp.differentiable_paleyWienerExt B f).continuous.comp Complex.continuous_ofReal
  have hfc_pw : MeasureTheory.IsPaleyWiener B fc :=
    hf.isPaleyWiener_coeFn.of_ae_eq hf.coeFn_ae_eq_paleyWienerExt
  have htoLp : hfc_pw.memLp_two.toLp fc = f :=
    Lp.ext (hfc_pw.memLp_two.coeFn_toLp.trans hf.coeFn_ae_eq_paleyWienerExt.symm)
  simpa only [fc, htoLp] using paleyWiener_hasSum_wsk_lp hB x₀ hfc_cont hfc_pw

/-- **Pointwise shifted WSK sampling theorem for `Lp.IsPaleyWiener`**:
for `0 < B`, `x₀ ∈ ℝ`, and any `f ∈ L²(ℝ, ℂ)` satisfying `Lp.IsPaleyWiener B f`, its canonical
entire representative `Lp.paleyWienerExt B f` equals its shifted WSK sampling series at every
`x ∈ ℝ`. -/
theorem lp_isPaleyWiener_hasSum_wsk_eval {B : ℝ} (hB : 0 < B) (x₀ : ℝ)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWiener B f) (x : ℝ) :
    HasSum (fun n : ℤ ↦
      Lp.paleyWienerExt B f ((x₀ + (n : ℝ) / (2 * B) : ℝ) : ℂ) *
        (normalizedSinc (2 * B * (x - x₀) - (n : ℝ)) : ℂ))
      (Lp.paleyWienerExt B f (x : ℂ)) := by
  let fc : ℝ → ℂ := fun t ↦ Lp.paleyWienerExt B f (t : ℂ)
  have hfc_cont : Continuous fc :=
    (Lp.differentiable_paleyWienerExt B f).continuous.comp Complex.continuous_ofReal
  have hfc_pw : MeasureTheory.IsPaleyWiener B fc :=
    hf.isPaleyWiener_coeFn.of_ae_eq hf.coeFn_ae_eq_paleyWienerExt
  exact paleyWiener_hasSum_wsk hB x₀ hfc_cont hfc_pw x

end Papers.arxiv_2507_22468

end
