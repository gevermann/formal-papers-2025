module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Lee, Shinya Moritoh,
   "Pandey-Upadhyay's wavelet transform and microlocal Sobolev singularities of functions",
   arXiv:2502.14832, https://arxiv.org/abs/2502.14832. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14832.WaveletTransform
public import PaperLib.Analysis.Sobolev.Microlocal.AngularFourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Plancherel Identity, Inversion, and Joint Continuity for Pandey-Upadhyay's Wavelet Transform

Formalizes the Section 1 `L²` Plancherel/Calderón energy identity, wavelet inversion formula
(`\label{30}`), multiplicative Haar kernel normalization, and joint continuity of Pandey-Upadhyay's
wavelet transform from Akira Lee and Shinya Moritoh,
*Pandey-Upadhyay's wavelet transform and microlocal Sobolev singularities of functions*
(`arXiv:2502.14832v1`).

## Main declarations

* `Papers.«arxiv-2502.14832».integrableOn_coordDiv_angularFourierEuclidean_wavelet`,
  `Papers.«arxiv-2502.14832».integral_coordDiv_angularFourierEuclidean_wavelet`:
  multiplicative Haar integrability and constant normalization of
  `‖angularFourierEuclidean ψ (ξ⁻¹ τ)‖^2 |∏ ξᵢ|⁻¹`.
* `Papers.«arxiv-2502.14832».integral_norm_sq_waveletTransform`: Plancherel identity in `(x, ξ)`
  (`Calderón` energy equality `∬ |W_ψ f(x, ξ)|² dx dξ / |ξ₁⋯ξₙ| = C_ψ ‖f‖²`).
* `Papers.«arxiv-2502.14832».waveletInversion_ae`: `L²` wavelet inversion formula (`\label{30}`)
  under integrable angular Fourier transform.
* `Papers.«arxiv-2502.14832».continuousOn_waveletTransform`: joint continuity of
  `(x, ξ) ↦ W_ψ f x ξ` on `ℝⁿ × (ℝ \ {0})ⁿ`.

## Source correspondence

* `CA_Lee_Moritoh.tex`:
  * Section 1 (`173–193`): admissibility normalization `C_ψ` and wavelet inversion formula
    (`\label{30}`).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Convolution ENNReal FourierTransform InnerProductSpace Real RealInnerProductSpace
  SchwartzMap Topology

namespace Papers.arxiv_2502_14832

/-! ### Multiplicative Haar Kernel Normalization -/

private theorem volume_hyperplane_zero (n : ℕ) (i : Fin n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) {τ | τ i = 0} = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.ker (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have hmem : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) ∈ S :=
      htop.symm ▸ Submodule.mem_top
    simp [S] at hmem
  have hset : {τ : EuclideanSpace ℝ (Fin n) | τ i = 0} = (S : Set (EuclideanSpace ℝ (Fin n))) := by
    ext τ
    simp [S]
  rw [hset]
  exact MeasureTheory.Measure.addHaar_submodule
    (volume : Measure (EuclideanSpace ℝ (Fin n))) S hS_ne

private theorem continuous_angularFourierEuclidean_schwartz {n : ℕ}
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Continuous (MeasureTheory.angularFourierEuclidean ψ) := by
  rw [← MeasureTheory.angularFourierEuclidean_schwartz_eq ψ]
  exact (SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin n)) ℂ ψ).continuous

private theorem measurable_inv_abs_prod (n : ℕ) :
    Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ |∏ i : Fin n, ξ i|⁻¹) :=
  (by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, ξ i).abs.measurable.inv

private theorem coordDivSet_measurableSet (n : ℕ) :
    MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0} := by
  have hs : {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0} =
      ⋂ i : Fin n, {ξ : EuclideanSpace ℝ (Fin n) | ξ i ≠ 0} := by ext; simp
  rw [hs]
  exact (isOpen_iInter_of_finite fun i ↦
    isOpen_ne_fun (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i) continuous_const).measurableSet

private theorem coordDivSet_compl_null (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
      {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0}ᶜ = 0 := by
  have hs : {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0}ᶜ =
      ⋃ i : Fin n, {τ : EuclideanSpace ℝ (Fin n) | τ i = 0} := by
    ext τ; simp
  rw [hs]
  exact measure_iUnion_null fun i ↦ volume_hyperplane_zero n i

private theorem coordDivSet_ae_mem (n : ℕ) :
    ∀ᵐ ξ : EuclideanSpace ℝ (Fin n), ∀ i : Fin n, ξ i ≠ 0 := by
  rw [ae_iff]
  exact coordDivSet_compl_null n

private theorem measurable_coordDiv_prod (n : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 fun i : Fin n ↦ (p.1 i)⁻¹ * p.2 i) :=
  (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).measurable.comp
    (Measurable.of_eval fun i ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp measurable_fst).inv.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp measurable_snd))

private theorem measurable_coordDiv_left {n : ℕ} (τ : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) :=
  (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).measurable.comp
    (Measurable.of_eval fun i ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.inv).mul measurable_const)

private theorem lintegral_coordDiv_sq_norm_of_integrable {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    (τ : EuclideanSpace ℝ (Fin n)) (hτ : ∀ i : Fin n, τ i ≠ 0) :
    (∫⁻ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0},
      ENNReal.ofReal
        (‖MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
          |∏ i : Fin n, ξ i|⁻¹)) =
      ENNReal.ofReal (admissibilityConst ψ) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ∀ i : Fin n, ξ i ≠ 0}
  have hS_meas : MeasurableSet S := coordDivSet_measurableSet n
  let F : EuclideanSpace ℝ (Fin n) → ENNReal :=
    fun ω ↦ ENNReal.ofReal (‖MeasureTheory.angularFourierEuclidean ψ ω‖ ^ 2)
  have hcov := MeasureTheory.lintegral_coordDiv_eq F τ hτ
  have hlhs : (∫⁻ ξ in S, ENNReal.ofReal
      (‖MeasureTheory.angularFourierEuclidean ψ
          (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
        |∏ i : Fin n, ξ i|⁻¹)) =
      ∫⁻ ξ in S, F (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) *
        ENNReal.ofReal |∏ i : Fin n, ξ i|⁻¹ :=
    setLIntegral_congr_fun hS_meas fun ξ _ ↦ ENNReal.ofReal_mul (sq_nonneg _)
  have hS_ae : volume.restrict S = volume :=
    Measure.restrict_eq_self_of_ae_mem (coordDivSet_ae_mem n)
  have hrhs : (∫⁻ x in S, F x * ENNReal.ofReal |∏ i : Fin n, x i|⁻¹) =
      ENNReal.ofReal (admissibilityConst ψ) := by
    have hcongr : (∫⁻ x in S, F x * ENNReal.ofReal |∏ i : Fin n, x i|⁻¹) =
        ∫⁻ x in S, ENNReal.ofReal
          (‖MeasureTheory.angularFourierEuclidean ψ x‖ ^ 2 * |∏ i : Fin n, x i|⁻¹) :=
      setLIntegral_congr_fun hS_meas fun x _ ↦ (ENNReal.ofReal_mul (sq_nonneg _)).symm
    rw [hcongr, hS_ae, ← ofReal_integral_eq_lintegral_ofReal
      hψ.integrable_admissibility (.of_forall fun _ ↦ by positivity)]
    rfl
  rw [hlhs, hcov, hrhs]

/-- Multiplicative Haar integrability of
`ξ ↦ ‖angularFourierEuclidean ψ (ξ₁⁻¹ τ₁, ..., ξₙ⁻¹ τₙ)‖^2 * |∏ ξᵢ|⁻¹` on `(ℝ \ {0})ⁿ` for any
non-degenerate frequency `τ`. -/
theorem integrableOn_coordDiv_angularFourierEuclidean_wavelet {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    (τ : EuclideanSpace ℝ (Fin n)) (hτ : ∀ i : Fin n, τ i ≠ 0) :
    IntegrableOn
      (fun ξ ↦ ‖MeasureTheory.angularFourierEuclidean ψ
          (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
        |∏ i : Fin n, ξ i|⁻¹)
      {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0} := by
  refine ⟨((((continuous_angularFourierEuclidean_schwartz ψ).norm.pow 2).measurable.comp
    (measurable_coordDiv_left τ)).mul (measurable_inv_abs_prod n)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity),
    lintegral_coordDiv_sq_norm_of_integrable hψ τ hτ]
  exact ENNReal.ofReal_lt_top

/-- Multiplicative Haar admissibility normalization: for any `τ ∈ (ℝ \ {0})ⁿ`,
`∫ ξ in {ξ | ∀ i, ξ i ≠ 0}, ‖angularFourierEuclidean ψ (ξ⁻¹ τ)‖^2 * |∏ i, ξ i|⁻¹ =
  admissibilityConst ψ`. -/
theorem integral_coordDiv_angularFourierEuclidean_wavelet {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    (τ : EuclideanSpace ℝ (Fin n)) (hτ : ∀ i : Fin n, τ i ≠ 0) :
    (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0},
      ‖MeasureTheory.angularFourierEuclidean ψ
          (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
        |∏ i : Fin n, ξ i|⁻¹) = admissibilityConst ψ := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ by positivity)
    hψ.admissibilityConst_pos.le,
    ofReal_integral_eq_lintegral_ofReal
      (integrableOn_coordDiv_angularFourierEuclidean_wavelet hψ τ hτ)
      (.of_forall fun _ ↦ by positivity),
    lintegral_coordDiv_sq_norm_of_integrable hψ τ hτ]

/-! ### Plancherel / Calderón Identity -/

private theorem integral_norm_sq_waveletTransform_slice {n : ℕ}
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ∀ i : Fin n, ξ i ≠ 0) :
    (∫ x, ‖waveletTransform ψ f x ξ‖ ^ 2) =
      (2 * Real.pi)⁻¹ ^ n * ∫ τ,
        ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ‖ ^ 2 *
          ‖MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 := by
  let Wξ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (waveletTransform_memLp ψ (Lp.memLp f) hξ).toLp (fun x ↦ waveletTransform ψ f x ξ)
  have hx_eq : (∫ x, ‖waveletTransform ψ f x ξ‖ ^ 2) = ∫ x, ‖Wξ x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [(waveletTransform_memLp ψ (Lp.memLp f) hξ).coeFn_toLp] with x hx
    rw [hx]
  have hτ_eq : (∫ τ, ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ Wξ τ‖ ^ 2) =
      ∫ τ, ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ‖ ^ 2 *
        ‖MeasureTheory.angularFourierEuclidean ψ
          (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [unnormalizedFourierLp_waveletTransform_ae ψ f hξ] with τ hτ
    rw [hτ, norm_mul, mul_pow, norm_star]
  have hpl : ∫ τ, ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ Wξ τ‖ ^ 2 =
      (2 * Real.pi) ^ n * ∫ x, ‖Wξ x‖ ^ 2 := by
    simpa only [finrank_euclideanSpace_fin] using
      MeasureTheory.integral_norm_sq_unnormalizedFourierLp Wξ
  rw [hx_eq, ← hτ_eq, hpl, ← mul_assoc, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero n Real.two_pi_pos.ne'), one_mul]

private theorem aesm_integral_norm_sq_waveletTransform {n : ℕ}
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (∫ x, ‖waveletTransform ψ f x ξ‖ ^ 2) * |∏ i : Fin n, ξ i|⁻¹)
      (volume.restrict {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0}) := by
  have hg_aesm : AEStronglyMeasurable
      (fun τ ↦ ‖(MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f :
        EuclideanSpace ℝ (Fin n) → ℂ) τ‖ ^ 2) volume :=
    (Lp.aestronglyMeasurable
      (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f)).norm.pow 2
  let g_rep : EuclideanSpace ℝ (Fin n) → ℝ := hg_aesm.mk _
  have hg_meas : Measurable g_rep := hg_aesm.stronglyMeasurable_mk.measurable
  have hg_ae : (fun τ ↦
      ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ‖ ^ 2) =ᵐ[volume]
      g_rep :=
    hg_aesm.ae_eq_mk
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun ξ τ ↦
    (2 * Real.pi)⁻¹ ^ n * max (g_rep τ) 0 *
      (‖MeasureTheory.angularFourierEuclidean ψ
          (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
        |∏ i : Fin n, ξ i|⁻¹)
  have hF_meas : Measurable (Function.uncurry F) :=
    (measurable_const.mul ((hg_meas.comp measurable_snd).max measurable_const)).mul
      ((((continuous_angularFourierEuclidean_schwartz ψ).norm.pow 2).measurable.comp
        (measurable_coordDiv_prod n)).mul ((measurable_inv_abs_prod n).comp measurable_fst))
  have hm_int : Measurable (fun ξ ↦ ∫ τ, F ξ τ) :=
    hF_meas.stronglyMeasurable.integral_prod_right.measurable
  refine hm_int.aestronglyMeasurable.congr ?_
  refine (ae_restrict_iff' (coordDivSet_measurableSet n)).2 (.of_forall fun ξ hξ ↦ ?_)
  have hF_ae : (fun τ ↦ F ξ τ) =ᵐ[volume] fun τ ↦
      (2 * Real.pi)⁻¹ ^ n * |∏ i : Fin n, ξ i|⁻¹ *
        (‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ‖ ^ 2 *
          ‖MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2) := by
    filter_upwards [hg_ae] with τ hτ
    dsimp only [F]
    rw [← hτ, max_eq_left (sq_nonneg _)]
    ring
  dsimp only
  rw [integral_congr_ae hF_ae, integral_const_mul, integral_norm_sq_waveletTransform_slice ψ f hξ]
  ring

/-- **Section 1 Plancherel / Calderón identity** for `W_ψ f` on `(ℝⁿ × (ℝ \ {0})ⁿ)`:
`∫ ξ in {ξ | ∀ i, ξ i ≠ 0}, (∫ x, ‖W_ψ f x ξ‖ ^ 2) * |∏ i, ξ i|⁻¹ =
  admissibilityConst ψ * ∫ x, ‖f x‖ ^ 2`. -/
theorem integral_norm_sq_waveletTransform {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0},
      (∫ x, ‖waveletTransform ψ f x ξ‖ ^ 2) * |∏ i : Fin n, ξ i|⁻¹) =
      admissibilityConst ψ * ∫ x, ‖f x‖ ^ 2 := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ∀ i : Fin n, ξ i ≠ 0}
  have hS_meas : MeasurableSet S := coordDivSet_measurableSet n
  have hS_ae : ∀ᵐ τ : EuclideanSpace ℝ (Fin n), τ ∈ S := coordDivSet_ae_mem n
  have hg_aesm : AEStronglyMeasurable
      (fun τ ↦ ‖(MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f :
        EuclideanSpace ℝ (Fin n) → ℂ) τ‖ ^ 2) volume :=
    (Lp.aestronglyMeasurable
      (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f)).norm.pow 2
  let g_rep : EuclideanSpace ℝ (Fin n) → ℝ := hg_aesm.mk _
  have hg_meas : Measurable g_rep := hg_aesm.stronglyMeasurable_mk.measurable
  have hg_ae : (fun τ ↦
      ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ‖ ^ 2) =ᵐ[volume]
      g_rep :=
    hg_aesm.ae_eq_mk
  have hg_nn : ∀ᵐ τ, 0 ≤ g_rep τ := hg_ae.mono fun τ h ↦ h ▸ sq_nonneg _
  let H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun ξ τ ↦
    (2 * Real.pi)⁻¹ ^ n * max (g_rep τ) 0 *
      (‖MeasureTheory.angularFourierEuclidean ψ
          (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
        |∏ i : Fin n, ξ i|⁻¹)
  have hH_nn : ∀ ξ τ, 0 ≤ H ξ τ := fun ξ τ ↦ by dsimp only [H]; positivity
  have hg_max_ae : (fun τ ↦
      ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ‖ ^ 2) =ᵐ[volume]
      fun τ ↦ max (g_rep τ) 0 := by
    filter_upwards [hg_ae, hg_nn] with τ h1 _
    rw [← h1, max_eq_left (sq_nonneg _)]
  have hψ_cont := continuous_angularFourierEuclidean_schwartz ψ
  have hm_prod := measurable_inv_abs_prod n
  have hslice_enn : ∀ ξ ∈ S,
      ENNReal.ofReal ((∫ x, ‖waveletTransform ψ f x ξ‖ ^ 2) * |∏ i : Fin n, ξ i|⁻¹) =
        ∫⁻ τ in S, ENNReal.ofReal (H ξ τ) := by
    intro ξ hξ
    have hint_τ : Integrable (fun τ ↦
        ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ‖ ^ 2 *
          ‖MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2) := by
      have hf_sq : Integrable (fun τ : EuclideanSpace ℝ (Fin n) ↦
          ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ‖ ^ 2) :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1
          (Lp.memLp (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f))
      let Mψ := SchwartzMap.seminorm ℝ 0 0
        (SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin n)) ℂ ψ)
      refine (hf_sq.const_mul (Mψ ^ 2)).mono' ?_ (.of_forall fun τ ↦ ?_)
      · have hm : Measurable (fun τ : EuclideanSpace ℝ (Fin n) ↦
            WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) :=
          (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).measurable.comp
            (Measurable.of_eval fun i ↦
              measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable)
        exact (Lp.aestronglyMeasurable _).norm.pow 2 |>.mul
          ((hψ_cont.norm.pow 2).measurable.comp hm).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        have hb : ‖MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ≤ Mψ := by
          rw [← MeasureTheory.angularFourierEuclidean_schwartz_eq ψ]
          simpa using
            (SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin n)) ℂ ψ).le_seminorm ℝ 0 0 _
        calc ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ‖ ^ 2 *
              ‖MeasureTheory.angularFourierEuclidean ψ
                (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2
            ≤ ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ‖ ^ 2 *
                Mψ ^ 2 := by gcongr
          _ = Mψ ^ 2 *
                ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ‖ ^ 2 := by
              ring
    have hint_H : Integrable (fun τ ↦ H ξ τ) := by
      refine hint_τ.const_mul ((2 * Real.pi)⁻¹ ^ n * |∏ i : Fin n, ξ i|⁻¹) |>.congr ?_
      filter_upwards [hg_max_ae] with τ hτ
      dsimp only [H]
      rw [← hτ]
      ring
    have hset_eq : (∫ τ in S, H ξ τ) = ∫ τ, H ξ τ :=
      (integral_eq_setIntegral hS_ae (fun τ ↦ H ξ τ)).symm
    have hval_eq : (∫ x, ‖waveletTransform ψ f x ξ‖ ^ 2) * |∏ i : Fin n, ξ i|⁻¹ =
        ∫ τ, H ξ τ := by
      rw [integral_norm_sq_waveletTransform_slice ψ f hξ, mul_right_comm, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hg_max_ae] with τ hτ
      dsimp only [H]
      rw [← hτ]
      ring
    rw [hval_eq, ← hset_eq, ofReal_integral_eq_lintegral_ofReal hint_H.integrableOn
      (.of_forall fun τ ↦ hH_nn ξ τ)]
  have hH_meas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (H p.1 p.2)) :=
    ((measurable_const.mul ((hg_meas.comp measurable_snd).max measurable_const)).mul
      (((hψ_cont.norm.pow 2).measurable.comp (measurable_coordDiv_prod n)).mul
        (hm_prod.comp measurable_fst))).ennreal_ofReal
  have hl_eq :
      (∫⁻ ξ in S, ENNReal.ofReal ((∫ x, ‖waveletTransform ψ f x ξ‖ ^ 2) * |∏ i : Fin n, ξ i|⁻¹)) =
        ENNReal.ofReal (admissibilityConst ψ * ∫ x, ‖f x‖ ^ 2) := by
    have hcongr : (∫⁻ ξ in S, ENNReal.ofReal
        ((∫ x, ‖waveletTransform ψ f x ξ‖ ^ 2) * |∏ i : Fin n, ξ i|⁻¹)) =
        ∫⁻ ξ in S, ∫⁻ τ in S, ENNReal.ofReal (H ξ τ) :=
      setLIntegral_congr_fun hS_meas fun ξ hξ ↦ hslice_enn ξ hξ
    rw [hcongr, lintegral_lintegral_swap hH_meas.aemeasurable]
    have hinner_τ : ∀ τ ∈ S, (∫⁻ ξ in S, ENNReal.ofReal (H ξ τ)) =
        ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n * max (g_rep τ) 0) *
          ENNReal.ofReal (admissibilityConst ψ) := by
      intro τ hτ
      have hm_inner : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal
          (‖MeasureTheory.angularFourierEuclidean ψ
              (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
            |∏ i : Fin n, ξ i|⁻¹)) :=
        (((hψ_cont.norm.pow 2).measurable.comp (measurable_coordDiv_left τ)).mul
          hm_prod).ennreal_ofReal
      have hfactor : (∫⁻ ξ in S, ENNReal.ofReal (H ξ τ)) =
          ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n * max (g_rep τ) 0) *
            ∫⁻ ξ in S, ENNReal.ofReal
              (‖MeasureTheory.angularFourierEuclidean ψ
                  (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
                |∏ i : Fin n, ξ i|⁻¹) := by
        rw [← lintegral_const_mul _ hm_inner]
        refine setLIntegral_congr_fun hS_meas fun ξ _ ↦ ?_
        dsimp only [H]
        exact ENNReal.ofReal_mul (by positivity)
      rw [hfactor, lintegral_coordDiv_sq_norm_of_integrable hψ τ hτ]
    rw [setLIntegral_congr_fun hS_meas hinner_τ]
    have hconst_out : (∫⁻ τ in S, ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n * max (g_rep τ) 0) *
        ENNReal.ofReal (admissibilityConst ψ)) =
        ENNReal.ofReal (admissibilityConst ψ) *
          ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n) *
            ∫⁻ τ in S, ENNReal.ofReal (max (g_rep τ) 0) := by
      have hm_g : Measurable (fun τ ↦ ENNReal.ofReal (max (g_rep τ) 0)) :=
        (hg_meas.max measurable_const).ennreal_ofReal
      have hmul_eq : (fun τ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n * max (g_rep τ) 0) *
          ENNReal.ofReal (admissibilityConst ψ)) =
          fun τ ↦ (ENNReal.ofReal (admissibilityConst ψ) * ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n)) *
            ENNReal.ofReal (max (g_rep τ) 0) := by
        ext τ
        rw [ENNReal.ofReal_mul (by positivity)]
        ring
      rw [hmul_eq, lintegral_const_mul _ hm_g]
    have hf_sq : Integrable (fun τ : EuclideanSpace ℝ (Fin n) ↦
        ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1
        (Lp.memLp (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f))
    have hS_ae_meas : volume.restrict S = volume :=
      Measure.restrict_eq_self_of_ae_mem hS_ae
    have hg_int_max : Integrable (fun τ ↦ max (g_rep τ) 0) := hf_sq.congr hg_max_ae
    have htau_int : (∫⁻ τ in S, ENNReal.ofReal (max (g_rep τ) 0)) =
        ENNReal.ofReal
          (∫ τ, ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ‖ ^ 2) := by
      rw [hS_ae_meas, ← ofReal_integral_eq_lintegral_ofReal hg_int_max
        (.of_forall fun _ ↦ le_max_right _ _), integral_congr_ae hg_max_ae.symm]
    have hpl_f := MeasureTheory.integral_norm_sq_unnormalizedFourierLp f
    rw [finrank_euclideanSpace_fin] at hpl_f
    rw [hconst_out, htau_int, hpl_f, mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 Real.two_pi_pos.le) n)]
    have hcancel : (2 * Real.pi)⁻¹ ^ n * ((2 * Real.pi) ^ n * ∫ x, ‖f x‖ ^ 2) =
        ∫ x, ‖f x‖ ^ 2 := by
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero n Real.two_pi_pos.ne'), one_mul]
    rw [hcancel, ← ENNReal.ofReal_mul hψ.admissibilityConst_pos.le]
  have hint_outer : IntegrableOn
      (fun ξ ↦ (∫ x, ‖waveletTransform ψ f x ξ‖ ^ 2) * |∏ i : Fin n, ξ i|⁻¹) S := by
    refine ⟨aesm_integral_norm_sq_waveletTransform ψ f, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun ξ ↦ by positivity)]
    rw [hl_eq]
    exact ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ by positivity)
    (mul_nonneg hψ.admissibilityConst_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hint_outer (.of_forall fun _ ↦ by positivity), hl_eq]

/-! ### Wavelet Inversion Formula (`\label{30}`) -/

private theorem waveletInversion_slice_eq {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (t ξ : EuclideanSpace ℝ (Fin n)) (hξ : ∀ i : Fin n, ξ i ≠ 0) :
    (∫ x, waveletTransform ψ f x ξ * ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) *
        ψ (WithLp.toLp 2 fun i : Fin n ↦ ξ i * (t i - x i))) *
      ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ) =
    ((2 * Real.pi : ℂ)⁻¹ ^ n) * ∫ τ, Complex.exp ((⟪t, τ⟫_ℝ : ℂ) * Complex.I) *
      MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ *
      ((‖MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
        |∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ) := by
  let Wξ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (waveletTransform_memLp ψ (Lp.memLp f) hξ).toLp (fun x ↦ waveletTransform ψ f x ξ)
  have h1 : (∫ x, waveletTransform ψ f x ξ * ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) *
        ψ (WithLp.toLp 2 fun i : Fin n ↦ ξ i * (t i - x i))) =
      ∫ x, Wξ x * ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) *
        ψ (WithLp.toLp 2 fun i : Fin n ↦ ξ i * (t i - x i)) := by
    refine integral_congr_ae ?_
    filter_upwards [(waveletTransform_memLp ψ (Lp.memLp f) hξ).coeFn_toLp] with x hx
    rw [hx]
  rw [h1, integral_lp_mul_waveletAtom ψ Wξ t ξ hξ]
  have h2 : (∫ τ, Complex.exp ((⟪t, τ⟫_ℝ : ℂ) * Complex.I) *
        MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ Wξ τ *
        MeasureTheory.angularFourierEuclidean ψ
          (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)) =
      ∫ τ, Complex.exp ((⟪t, τ⟫_ℝ : ℂ) * Complex.I) *
        MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ *
        ((‖MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [unnormalizedFourierLp_waveletTransform_ae ψ f hξ] with τ hτ
    rw [hτ]
    have hsq : star (MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)) *
        MeasureTheory.angularFourierEuclidean ψ (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) =
        ((‖MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    calc Complex.exp ((⟪t, τ⟫_ℝ : ℂ) * Complex.I) *
          (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ *
            star (MeasureTheory.angularFourierEuclidean ψ
              (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i))) *
          MeasureTheory.angularFourierEuclidean ψ (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)
        = Complex.exp ((⟪t, τ⟫_ℝ : ℂ) * Complex.I) *
            MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ *
            (star (MeasureTheory.angularFourierEuclidean ψ
                (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)) *
              MeasureTheory.angularFourierEuclidean ψ
                (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)) := by ring
      _ = _ := by rw [hsq]
  rw [h2, mul_comm _ ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ), ← mul_assoc,
    mul_comm ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ), mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  push_cast
  ring

private theorem coeFn_unnormalizedFourierLp_eq_fourier_inv {n : ℕ}
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ g) =ᵐ[volume]
      fun τ ↦ ⇑((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ) g)
        ((2 * Real.pi)⁻¹ • τ) := by
  have h1 := MeasureTheory.coeFn_unnormalizedFourierLp g
  have h2 := MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv
    (E := EuclideanSpace ℝ (Fin n)) (H := ℂ) (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')
    ((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ) g)
  filter_upwards [h1, h2] with τ hτ1 hτ2
  rw [hτ1, MeasureTheory.Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
  change ((2 * Real.pi) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2) : ℝ) •
      (⇑(MeasureTheory.Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin n)) ℂ
        (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')
        ((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ) g))) τ = _
  rw [hτ2, smul_smul, abs_inv, abs_of_pos Real.two_pi_pos,
    Real.inv_rpow Real.two_pi_pos.le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos Real.two_pi_pos _).ne', one_smul]

private theorem unnormalizedFourier_ae_inversion {n : ℕ}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : Integrable (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f :
      EuclideanSpace ℝ (Fin n) → ℂ)) :
    ∀ᵐ t : EuclideanSpace ℝ (Fin n),
      ((2 * Real.pi : ℂ)⁻¹ ^ n) *
        ∫ τ, Complex.exp ((⟪t, τ⟫_ℝ : ℂ) * Complex.I) *
          MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ = f t := by
  let T : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne') :
      EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)).toHomeomorph.toMeasurableEquiv
  have hT_apply : ∀ η, T η = (2 * Real.pi) • η := fun _ ↦ rfl
  have hF_ae_comp :
      (fun η ↦ ⇑(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) η) =ᵐ[volume]
      fun η ↦ ⇑(MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f) (T η) := by
    have hqmp : QuasiMeasurePreserving T volume volume :=
      Measure.quasiMeasurePreserving_smul volume Real.two_pi_pos.ne'
    filter_upwards [hqmp.ae_eq_comp (coeFn_unnormalizedFourierLp_eq_fourier_inv f)] with η hη
    have h1 : ⇑(MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f) (T η) =
        ⇑((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ) f)
          ((2 * Real.pi)⁻¹ • T η) := hη
    rw [hT_apply, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul] at h1
    exact h1.symm
  have hF_comp_int : Integrable (fun η ↦
      ⇑(MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f) (T η)) := by
    have hmap : Measure.map T volume =
        ENNReal.ofReal |(2 * Real.pi)⁻¹ ^ n| • volume := by
      change Measure.map (fun x : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi) • x) volume = _
      rw [Measure.map_addHaar_smul volume Real.two_pi_pos.ne', finrank_euclideanSpace_fin,
        inv_pow]
    have hsm : Integrable (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f :
        EuclideanSpace ℝ (Fin n) → ℂ) (Measure.map T volume) := by
      rw [hmap]
      exact hf.smul_measure ENNReal.ofReal_ne_top
    exact (T.measurableEmbedding.integrable_map_iff
      (g := ⇑(MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f))).1 hsm
  have hF_int : Integrable (⇑(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) :=
    hF_comp_int.congr hF_ae_comp.symm
  let v : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (memLp_one_iff_integrable.2 hF_int).toLp _
  have hv_ae : (v : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      ⇑(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    (memLp_one_iff_integrable.2 hF_int).coeFn_toLp
  have hv_dist : 𝓕 (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
    rw [MeasureTheory.Lp.fourier_toTemperedDistribution_eq]
    ext φ
    rw [MeasureTheory.Lp.toTemperedDistribution_apply,
      MeasureTheory.Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hv_ae] with η hη
    rw [hη]
  have hf_inv := MeasureTheory.Lp.ae_eq_fourierInv_of_fourier_eq hv_dist
  filter_upwards [hf_inv] with t ht
  rw [ht]
  have hv_eq : (𝓕⁻ (v : EuclideanSpace ℝ (Fin n) → ℂ)) t =
      𝓕⁻ (fun η ↦
        ⇑(MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f) (T η)) t := by
    refine Real.fourierInv_congr_ae ?_ t
    filter_upwards [hv_ae, hF_ae_comp] with η h1 h2
    rw [h1, h2]
  rw [hv_eq, Real.fourierInv_eq']
  have hsub : (fun η : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (((2 * Real.pi * ⟪η, t⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f (T η)) =
      fun η ↦ Complex.exp ((⟪t, (2 * Real.pi) • η⟫_ℝ : ℂ) * Complex.I) *
        MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f
          ((2 * Real.pi) • η) := by
    ext η
    rw [smul_eq_mul, real_inner_smul_right, real_inner_comm η t]
    rfl
  rw [hsub, Measure.integral_comp_smul volume
    (fun τ ↦ Complex.exp ((⟪t, τ⟫_ℝ : ℂ) * Complex.I) *
      MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ)
    (2 * Real.pi),
    finrank_euclideanSpace_fin, abs_inv, abs_of_pos (pow_pos Real.two_pi_pos n),
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  push_cast
  rw [inv_pow]

/-- **Section 1 wavelet inversion (`\label{30}`)** for `f ∈ L²(ℝⁿ)` with integrable angular
Fourier transform `unnormalizedFourierLp _ ℂ f`:
`(C_ψ)⁻¹ * ∫ ξ in {ξ | ∀ i, ξ i ≠ 0}, (∫ x, W_ψ f x ξ * |∏ i, ξ i| *
  ψ(ξ₁ (t₁ - x₁), ..., ξₙ (tₙ - xₙ))) * |∏ i, ξ i|⁻¹ = f t` almost everywhere. -/
theorem waveletInversion_ae {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : Integrable (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f :
      EuclideanSpace ℝ (Fin n) → ℂ)) :
    ∀ᵐ t : EuclideanSpace ℝ (Fin n),
      ((admissibilityConst ψ : ℝ) : ℂ)⁻¹ *
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0},
          (∫ x, waveletTransform ψ f x ξ * ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) *
            ψ (WithLp.toLp 2 fun i : Fin n ↦ ξ i * (t i - x i))) *
            ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ) = f t := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ∀ i : Fin n, ξ i ≠ 0}
  have hS_meas : MeasurableSet S := coordDivSet_measurableSet n
  have hS_ae : ∀ᵐ τ : EuclideanSpace ℝ (Fin n), τ ∈ S := coordDivSet_ae_mem n
  have hψ_cont := continuous_angularFourierEuclidean_schwartz ψ
  have hm_prod := measurable_inv_abs_prod n
  filter_upwards [unnormalizedFourier_ae_inversion hf] with t hft
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℂ := fun p ↦
    Complex.exp ((⟪t, p.2⟫_ℝ : ℂ) * Complex.I) *
      MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f p.2 *
      ((‖MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin n ↦ (p.1 i)⁻¹ * p.2 i)‖ ^ 2 *
        |∏ i : Fin n, p.1 i|⁻¹ : ℝ) : ℂ)
  have hG_aesm : AEStronglyMeasurable G ((volume.restrict S).prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Complex.exp ((⟪t, p.2⟫_ℝ : ℂ) * Complex.I) *
          MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f p.2)
        ((volume.restrict S).prod volume) :=
      (((by fun_prop : Continuous fun τ : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp ((⟪t, τ⟫_ℝ : ℂ) * Complex.I)).measurable.comp
            measurable_snd).aestronglyMeasurable.mul
        (AEStronglyMeasurable.comp_quasiMeasurePreserving
          (Lp.aestronglyMeasurable
            (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f))
          Measure.quasiMeasurePreserving_snd))
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ((‖MeasureTheory.angularFourierEuclidean ψ
              (WithLp.toLp 2 fun i : Fin n ↦ (p.1 i)⁻¹ * p.2 i)‖ ^ 2 *
          |∏ i : Fin n, p.1 i|⁻¹ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (((hψ_cont.norm.pow 2).measurable.comp (measurable_coordDiv_prod n)).mul
          (hm_prod.comp measurable_fst))
    exact h1.mul h2.aestronglyMeasurable
  have hG_int_prod : Integrable G ((volume.restrict S).prod volume) := by
    refine (integrable_prod_iff' hG_aesm).2 ⟨?_, ?_⟩
    · refine .of_forall fun τ ↦ ?_
      have hdom : IntegrableOn (fun ξ ↦
          ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ‖ *
            (‖MeasureTheory.angularFourierEuclidean ψ
                (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
              |∏ i : Fin n, ξ i|⁻¹)) S := by
        by_cases hτ0 : ∀ i : Fin n, τ i ≠ 0
        · exact (integrableOn_coordDiv_angularFourierEuclidean_wavelet hψ τ hτ0).const_mul _
        · have hz : ∃ i, τ i = 0 := by push Not at hτ0; exact hτ0
          obtain ⟨i₀, hi₀⟩ := hz
          have h0 : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
              ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ‖ *
                (‖MeasureTheory.angularFourierEuclidean ψ
                    (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
                  |∏ i : Fin n, ξ i|⁻¹)) = 0 := by
            ext ξ
            have hnot : (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) ∉ waveletCube n := by
              intro hmem
              rw [mem_waveletCube] at hmem
              have := (hmem i₀).1
              simp [hi₀] at this
              linarith
            have hzero : MeasureTheory.angularFourierEuclidean ψ
                (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) = 0 :=
              image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (hψ.1 hm))
            dsimp only [Pi.zero_apply]
            rw [hzero, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero]
          rw [h0]
          exact integrable_zero _ _ _
      have hG_slice_aesm : AEStronglyMeasurable (fun ξ ↦ G (ξ, τ)) (volume.restrict S) := by
        have h1 : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
            Complex.exp ((⟪t, τ⟫_ℝ : ℂ) * Complex.I) *
              MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ)
            (volume.restrict S) := aestronglyMeasurable_const
        have h2 : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
            ((‖MeasureTheory.angularFourierEuclidean ψ
                  (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
              |∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            (((hψ_cont.norm.pow 2).measurable.comp (measurable_coordDiv_left τ)).mul hm_prod)
        exact h1.mul h2.aestronglyMeasurable
      refine hdom.mono' hG_slice_aesm (.of_forall fun ξ ↦ ?_)
      dsimp only [G]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm]
    · have hnorm_slice : ∀ᵐ τ : EuclideanSpace ℝ (Fin n),
          (∫ ξ in S, ‖G (ξ, τ)‖) =
            admissibilityConst ψ *
              ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ‖ := by
        filter_upwards [hS_ae] with τ hτ
        have hslice_eq : (fun ξ ↦ ‖G (ξ, τ)‖) = fun ξ ↦
            ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ‖ *
              (‖MeasureTheory.angularFourierEuclidean ψ
                  (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
                |∏ i : Fin n, ξ i|⁻¹) := by
          ext ξ
          dsimp only [G]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm]
        rw [setIntegral_congr_fun hS_meas (fun ξ _ ↦ congrFun hslice_eq ξ), integral_const_mul,
          integral_coordDiv_angularFourierEuclidean_wavelet hψ τ hτ, mul_comm]
      exact (hf.norm.const_mul (admissibilityConst ψ)).congr (hnorm_slice.mono fun _ h ↦ h.symm)
  have hcongr_int : (∫ ξ in S,
      (∫ x, waveletTransform ψ f x ξ * ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) *
          ψ (WithLp.toLp 2 fun i : Fin n ↦ ξ i * (t i - x i))) *
        ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ)) =
      ((2 * Real.pi : ℂ)⁻¹ ^ n) * ∫ ξ in S, ∫ τ, G (ξ, τ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hS_meas fun ξ hξ ↦ waveletInversion_slice_eq ψ f t ξ hξ
  rw [hcongr_int, integral_integral_swap hG_int_prod]
  have hinner_τ_eq : ∀ᵐ τ : EuclideanSpace ℝ (Fin n),
      (∫ ξ in S, G (ξ, τ)) =
        (Complex.exp ((⟪t, τ⟫_ℝ : ℂ) * Complex.I) *
            MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ) *
          (admissibilityConst ψ : ℂ) := by
    filter_upwards [hS_ae] with τ hτ
    have hG_slice : (fun ξ ↦ G (ξ, τ)) = fun ξ ↦
        (Complex.exp ((⟪t, τ⟫_ℝ : ℂ) * Complex.I) *
            MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ) *
          ((‖MeasureTheory.angularFourierEuclidean ψ
                (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
            |∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ) := funext fun _ ↦ rfl
    rw [setIntegral_congr_fun hS_meas (fun ξ _ ↦ congrFun hG_slice ξ), integral_const_mul,
      integral_complex_ofReal, integral_coordDiv_angularFourierEuclidean_wavelet hψ τ hτ]
  rw [integral_congr_ae hinner_τ_eq, integral_mul_const]
  have hC : (admissibilityConst ψ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hψ.admissibilityConst_pos.ne'
  calc ((admissibilityConst ψ : ℝ) : ℂ)⁻¹ *
        (((2 * Real.pi : ℂ)⁻¹ ^ n) *
          ((∫ τ, Complex.exp ((⟪t, τ⟫_ℝ : ℂ) * Complex.I) *
              MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ) *
            (admissibilityConst ψ : ℂ)))
      = (((admissibilityConst ψ : ℂ)⁻¹ * (admissibilityConst ψ : ℂ)) *
          (((2 * Real.pi : ℂ)⁻¹ ^ n) *
            ∫ τ, Complex.exp ((⟪t, τ⟫_ℝ : ℂ) * Complex.I) *
              MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ)) := by
          ring
    _ = f t := by rw [inv_mul_cancel₀ hC, one_mul, hft]

/-! ### Joint Continuity -/

/-- **Joint continuity** of Pandey–Upadhyay's wavelet transform `(x, ξ) ↦ W_ψ f x ξ` on
`ℝⁿ × (ℝ \ {0})ⁿ` for any Schwartz wavelet `ψ` and `f ∈ L²(ℝⁿ)`. -/
theorem continuousOn_waveletTransform {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        waveletTransform ψ f p.1 p.2)
      (Set.univ ×ˢ {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0}) := by
  intro ⟨x₀, ξ₀⟩ ⟨_, hξ₀⟩
  refine ContinuousAt.continuousWithinAt ?_
  let F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → ℂ := fun p t ↦
    f t * ((|∏ i : Fin n, p.2 i| : ℝ) : ℂ) *
      star (ψ (WithLp.toLp 2 fun i : Fin n ↦ p.2 i * (t i - p.1 i)))
  let N : ℕ := n + 1
  let Cψ : ℝ := 2 ^ N * (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ N 0 ψ)
  have hCψ : 0 ≤ Cψ := by positivity
  have hψ_decay : ∀ u : EuclideanSpace ℝ (Fin n), (1 + ‖u‖) ^ N * ‖ψ u‖ ≤ Cψ := by
    intro u
    have hpow : (1 + ‖u‖) ^ N ≤ 2 ^ N * (1 + ‖u‖ ^ N) := by
      calc (1 + ‖u‖) ^ N
          ≤ 2 ^ (N - 1) * (1 ^ N + ‖u‖ ^ N) := add_pow_le zero_le_one (norm_nonneg u) N
        _ ≤ 2 ^ N * (1 + ‖u‖ ^ N) := by
            rw [one_pow]
            gcongr
            exacts [one_le_two, Nat.sub_le _ 1]
    have hs0 : ‖ψ u‖ ≤ SchwartzMap.seminorm ℝ 0 0 ψ := by
      simpa using ψ.le_seminorm ℝ 0 0 u
    have hsN : ‖u‖ ^ N * ‖ψ u‖ ≤ SchwartzMap.seminorm ℝ N 0 ψ := by
      simpa using ψ.le_seminorm ℝ N 0 u
    calc (1 + ‖u‖) ^ N * ‖ψ u‖
        ≤ 2 ^ N * (1 + ‖u‖ ^ N) * ‖ψ u‖ := by gcongr
      _ = 2 ^ N * (‖ψ u‖ + ‖u‖ ^ N * ‖ψ u‖) := by ring
      _ ≤ Cψ := by dsimp only [Cψ]; gcongr
  let K : ℝ := ∑ i : Fin n, (|ξ₀ i| / 2)⁻¹
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ by positivity
  let M : ℝ := max 2 K
  let P₀ : ℝ := ∏ i : Fin n, (3 / 2 * |ξ₀ i|)
  have hP₀ : 0 ≤ P₀ := Finset.prod_nonneg fun _ _ ↦ by positivity
  let w : EuclideanSpace ℝ (Fin n) → ℂ := fun t ↦ (((1 + ‖t - x₀‖) ^ (-(N : ℝ)) : ℝ) : ℂ)
  have hw_mem : MemLp w 2 := by
    have hcont : Continuous w :=
      Complex.continuous_ofReal.comp
        ((continuous_const.add
          (continuous_norm.comp (continuous_id.sub continuous_const))).rpow_const
          fun t ↦ Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖t - x₀‖)))
    refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 ?_
    have hint0 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
        (1 + ‖z‖) ^ (-((2 * N : ℕ) : ℝ))) :=
      integrable_one_add_norm
        (by rw [finrank_euclideanSpace_fin]; dsimp only [N]; push_cast; linarith)
    have htrans : Integrable (fun t : EuclideanSpace ℝ (Fin n) ↦
        (1 + ‖x₀ - t‖) ^ (-((2 * N : ℕ) : ℝ))) :=
      ((Measure.measurePreserving_sub_left volume x₀).integrable_comp_emb
        (Homeomorph.subLeft x₀).measurableEmbedding).2 hint0
    refine htrans.congr (.of_forall fun t ↦ ?_)
    dsimp only [w]
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hfw_int : Integrable (fun t ↦ f t * w t) := (Lp.memLp f).integrable_mul hw_mem
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun t ↦ (P₀ * Cψ * M ^ N) * ‖f t * w t‖
  have hbound_int : Integrable bound := hfw_int.norm.const_mul _
  let Uξ : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋂ i : Fin n, (fun ξ : EuclideanSpace ℝ (Fin n) ↦ dist (ξ i) (ξ₀ i)) ⁻¹' Set.Iio (|ξ₀ i| / 2)
  have hUξ_open : IsOpen Uξ :=
    isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).dist continuous_const)
  have hξ₀_mem : ξ₀ ∈ Uξ := by
    simp only [Uξ, Set.mem_iInter, Set.mem_preimage, Set.mem_Iio, dist_self]
    exact fun i ↦ half_pos (abs_pos.2 (hξ₀ i))
  let U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := Metric.ball x₀ 1 ×ˢ Uξ
  have hU_nhds : U ∈ 𝓝 (x₀, ξ₀) :=
    (Metric.isOpen_ball.prod hUξ_open).mem_nhds ⟨Metric.mem_ball_self one_pos, hξ₀_mem⟩
  refine MeasureTheory.continuousAt_of_dominated ?_ ?_ hbound_int ?_
  · refine .of_forall fun p ↦ ?_
    have hcont_r : Continuous fun t : EuclideanSpace ℝ (Fin n) ↦
        ((|∏ i : Fin n, p.2 i| : ℝ) : ℂ) *
          star (ψ (WithLp.toLp 2 fun i : Fin n ↦ p.2 i * (t i - p.1 i))) := by
      have hψc : Continuous (ψ : EuclideanSpace ℝ (Fin n) → ℂ) := ψ.continuous
      have hlin : Continuous fun t : EuclideanSpace ℝ (Fin n) ↦
          WithLp.toLp 2 fun i : Fin n ↦ p.2 i * (t i - p.1 i) :=
        (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).comp <|
          continuous_pi fun i ↦ continuous_const.mul
            ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).sub continuous_const)
      exact continuous_const.mul (hψc.comp hlin).star
    simp_rw [mul_assoc]
    exact (Lp.aestronglyMeasurable f).mul hcont_r.aestronglyMeasurable
  · refine eventually_of_mem hU_nhds fun p hp ↦ .of_forall fun t ↦ ?_
    rcases hp with ⟨hx, hξ⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx
    simp only [Uξ, Set.mem_iInter, Set.mem_preimage, Set.mem_Iio, Real.dist_eq] at hξ
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦ p.2 i * (t i - p.1 i)
    have hprod_le : |∏ i : Fin n, p.2 i| ≤ P₀ := by
      rw [Finset.abs_prod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
      have hi := (hξ i).le
      calc |p.2 i| = |(p.2 i - ξ₀ i) + ξ₀ i| := by ring_nf
        _ ≤ |p.2 i - ξ₀ i| + |ξ₀ i| := abs_add_le _ _
        _ ≤ |ξ₀ i| / 2 + |ξ₀ i| := by linarith
        _ = 3 / 2 * |ξ₀ i| := by ring
    have hcoord_le : ∀ i : Fin n, |t i - p.1 i| ≤ (|ξ₀ i| / 2)⁻¹ * ‖u‖ := by
      intro i
      have hlow : |ξ₀ i| / 2 ≤ |p.2 i| := by
        have hsub : |ξ₀ i| ≤ |ξ₀ i - p.2 i| + |p.2 i| := by
          calc |ξ₀ i| = |(ξ₀ i - p.2 i) + p.2 i| := by ring_nf
            _ ≤ |ξ₀ i - p.2 i| + |p.2 i| := abs_add_le _ _
        rw [abs_sub_comm] at hsub
        linarith [hξ i]
      have hpos : 0 < |ξ₀ i| / 2 := half_pos (abs_pos.2 (hξ₀ i))
      have hmul : (|ξ₀ i| / 2) * |t i - p.1 i| ≤ ‖u‖ := by
        calc (|ξ₀ i| / 2) * |t i - p.1 i|
            ≤ |p.2 i| * |t i - p.1 i| := mul_le_mul_of_nonneg_right hlow (abs_nonneg _)
          _ = ‖u i‖ := by simp [u, Real.norm_eq_abs]
          _ ≤ ‖u‖ := PiLp.norm_apply_le u i
      calc |t i - p.1 i| = (|ξ₀ i| / 2)⁻¹ * ((|ξ₀ i| / 2) * |t i - p.1 i|) := by
            rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        _ ≤ (|ξ₀ i| / 2)⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_left hmul (by positivity)
    have hnorm_sum : ‖t - p.1‖ ≤ ∑ i : Fin n, |t i - p.1 i| := by
      have hsq : ‖t - p.1‖ ^ 2 ≤ (∑ i : Fin n, |t i - p.1 i|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum_eq : (∑ i : Fin n, |t i - p.1 i|) ^ 2 =
            ∑ i : Fin n, |t i - p.1 i| * (∑ j : Fin n, |t j - p.1 j|) := by
          rw [sq, Finset.sum_mul]
        rw [hsum_eq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ ↦ abs_nonneg (t j - p.1 j)) (Finset.mem_univ i))
          (abs_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).1 hsq
    have hnorm_tx : ‖t - x₀‖ ≤ K * ‖u‖ + 1 := by
      calc ‖t - x₀‖ = ‖(t - p.1) + (p.1 - x₀)‖ := by abel_nf
        _ ≤ ‖t - p.1‖ + ‖p.1 - x₀‖ := norm_add_le _ _
        _ ≤ (∑ i : Fin n, |t i - p.1 i|) + 1 := add_le_add hnorm_sum hx.le
        _ ≤ (∑ i : Fin n, (|ξ₀ i| / 2)⁻¹ * ‖u‖) + 1 := by
            gcongr with i
            exact hcoord_le i
        _ = K * ‖u‖ + 1 := by rw [← Finset.sum_mul]
    have h1norm : 1 + ‖t - x₀‖ ≤ M * (1 + ‖u‖) := by
      have hM2 : 2 ≤ M := le_max_left 2 K
      have hMK : K ≤ M := le_max_right 2 K
      calc 1 + ‖t - x₀‖ ≤ 2 + K * ‖u‖ := by linarith
        _ ≤ M + M * ‖u‖ := by gcongr
        _ = M * (1 + ‖u‖) := by ring
    have hψ_le : ‖ψ u‖ ≤ Cψ * M ^ N * (1 + ‖t - x₀‖) ^ (-(N : ℝ)) := by
      have hpow1 : (1 + ‖t - x₀‖) ^ N ≤ (M * (1 + ‖u‖)) ^ N :=
        pow_le_pow_left₀ (by positivity) h1norm N
      have hpow2 : (1 + ‖t - x₀‖) ^ (N : ℝ) * ‖ψ u‖ ≤ Cψ * M ^ N := by
        rw [Real.rpow_natCast]
        calc (1 + ‖t - x₀‖) ^ N * ‖ψ u‖
            ≤ (M * (1 + ‖u‖)) ^ N * ‖ψ u‖ := by gcongr
          _ = M ^ N * ((1 + ‖u‖) ^ N * ‖ψ u‖) := by rw [mul_pow]; ring
          _ ≤ M ^ N * Cψ := by gcongr; exact hψ_decay u
          _ = Cψ * M ^ N := mul_comm _ _
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact hpow2
    have hw_norm : ‖w t‖ = (1 + ‖t - x₀‖) ^ (-(N : ℝ)) := by
      dsimp only [w]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ‖F p t‖ = ‖f t‖ * |∏ i : Fin n, p.2 i| * ‖ψ u‖ := by
          dsimp only [F, u]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _), norm_star]
      _ ≤ ‖f t‖ * P₀ * (Cψ * M ^ N * (1 + ‖t - x₀‖) ^ (-(N : ℝ))) := by gcongr
      _ = (P₀ * Cψ * M ^ N) * ‖f t * w t‖ := by
          rw [norm_mul, hw_norm]
          ring
  · refine .of_forall fun t ↦ ?_
    have hcont_p : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        F p t := by
      have hψc : Continuous (ψ : EuclideanSpace ℝ (Fin n) → ℂ) := ψ.continuous
      have hprod : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ((|∏ i : Fin n, p.2 i| : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp
          ((by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            ∏ i : Fin n, p.2 i).abs)
      have harg : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          WithLp.toLp 2 fun i : Fin n ↦ p.2 i * (t i - p.1 i) :=
        (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).comp <|
          continuous_pi fun i ↦
            ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_snd).mul
              (continuous_const.sub
                ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_fst))
      exact (continuous_const.mul hprod).mul (hψc.comp harg).star
    exact hcont_p.continuousAt

end Papers.arxiv_2502_14832
