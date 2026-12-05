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

public import Papers.arxiv_2502_14832.WaveletCone
public import PaperLib.Analysis.Sobolev.Microlocal.CornerSharpness
public import PaperLib.Analysis.Sobolev.Microlocal.Regularity
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Papers.arxiv_2502_14832.CalderonOffBall
import Papers.arxiv_2502_14832.CalderonSynthesis
import Papers.arxiv_2502_14832.WaveletInversion
import PaperLib.Analysis.Sobolev.Microlocal.AngularFourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Theorem 1: Microlocal Sobolev Regularity Comparison via Pandey-Upadhyay's Wavelet Transform

Formalizes Theorem 1(a), Theorem 1(b), their combined equivalence statement, and non-vacuous
intended-domain positive Schwartz and planar corner-singularity sharpness witnesses from Section 2
of Akira Lee and Shinya Moritoh,
*Pandey-Upadhyay's wavelet transform and microlocal Sobolev singularities of functions*
(`arXiv:2502.14832v1`).

## Main declarations

* `Papers.«arxiv-2502.14832».memWaveletMicrolocalSobolevAt_of_angularFourierEuclidean_cone`:
  **Theorem 1(a)** — Hörmander's condition (`\label{2}`) on `waveletCone ξ₀` (`\label{3}`) implies
  wavelet microlocal `H^s` regularity (`\label{1}`) at `(x₀, ξ₀)`.
* `Papers.«arxiv-2502.14832».isMicrolocallySobolevAt_ofFun_of_waveletTransform_cone`:
  **Theorem 1(b)** — wavelet microlocal `H^s` integrability (`\label{1}`) on `U × waveletCone ξ₀`
  implies Hörmander's microlocal `H^s` regularity (`Distribution.IsMicrolocallySobolevAt`) at
  `(x₀, ξ₀)`.
* `Papers.«arxiv-2502.14832».waveletCone_comparison`:
  combined statement of Theorem 1(a) and Theorem 1(b).
* `Papers.«arxiv-2502.14832».schwartz_memWaveletMicrolocalSobolevAt`,
  `Papers.«arxiv-2502.14832».not_integrableOn_waveletTransform_indicator_box`:
  intended-domain positive Schwartz witness and corner-singularity non-integrability witness on
  `[0, 1]²`.

## Source correspondence

* `CA_Lee_Moritoh.tex`:
  * Theorem 1(a) & proof (`278–292`, `329–374`)
  * Theorem 1(b) & proof (`295–301`, `375–474`)
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace TestFunction
open scoped ContDiff Distributions ENNReal FourierTransform InnerProductSpace Real
  RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2502_14832

/-! ### Theorem 1(a) (`CA_Lee_Moritoh.tex:283–292, 329–374`) -/

/-- **Theorem 1(a) (`CA_Lee_Moritoh.tex:283–292, 329–374`).**
Let `f ∈ L²(ℝ²)`, `(x₀, ξ₀) ∈ ℝ² × (ℝ_{>0})²`, and `s ≥ 0`. If Hörmander's weighted Fourier
integrability condition (`\label{2}`) holds on `waveletCone ξ₀` (`\label{3}`) for a smooth
compactly supported cutoff `φ ∈ C_0^∞(ℝ²)` equal to `1` in a neighborhood of `x₀`, then `f`
belongs to the Sobolev space `H^s` microlocally at `(x₀, ξ₀)` in the sense of Pandey–Upadhyay
(`MemWaveletMicrolocalSobolevAt ψ f x₀ ξ₀ s`, `\label{1}`). -/
theorem memWaveletMicrolocalSobolevAt_of_angularFourierEuclidean_cone
    {ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x₀ : EuclideanSpace ℝ (Fin 2)) {ξ₀ : EuclideanSpace ℝ (Fin 2)}
    (hξ₀ : ∀ i : Fin 2, 0 < ξ₀ i) {s : ℝ} (hs : 0 ≤ s)
    {φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)}
    (hφ : ∀ᶠ x in 𝓝 x₀, φ x = 1)
    (hf : IntegrableOn
      (fun τ ↦ ‖MeasureTheory.angularFourierEuclidean (fun x ↦ (φ x : ℂ) * f x) τ‖ ^ 2 *
        (1 + ‖τ‖ ^ 2) ^ s)
      (waveletCone ξ₀)) :
    MemWaveletMicrolocalSobolevAt ψ f x₀ ξ₀ s := by
  obtain ⟨r, hr, hφ_ball⟩ := Metric.eventually_nhds_iff_ball.1 hφ
  let φ_fun : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (φ x : ℂ)
  have hφ_comp : HasCompactSupport φ_fun := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hφ_cont : Continuous φ_fun := Complex.continuous_ofReal.comp φ.contDiff.continuous
  obtain ⟨Mφ, hMφ⟩ := hφ_comp.exists_bound_of_continuous hφ_cont
  have hf₁_mem2 : MemLp (fun x ↦ φ_fun x * f x) 2 := by
    refine (memLp_two_iff_integrable_sq_norm
      (hφ_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))).2 ?_
    refine (((Lp.memLp f).integrable_norm_pow two_ne_zero).const_mul (Mφ ^ 2)).mono'
      ((hφ_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).norm.pow 2)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.mul_apply, norm_mul, mul_pow]
    have hsq : ‖φ_fun x‖ ^ 2 ≤ Mφ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hMφ x) 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hf₁_int : Integrable (fun x ↦ φ_fun x * f x) := by
    have hφ_mem2 : MemLp φ_fun 2 := hφ_cont.memLp_of_hasCompactSupport hφ_comp
    exact hφ_mem2.integrable_mul (Lp.memLp f)
  let f₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    hf₁_mem2.toLp (fun x ↦ φ_fun x * f x)
  let f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := f - f₁
  have hf₁_ae : (f₁ : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume] fun x ↦ φ_fun x * f x :=
    hf₁_mem2.coeFn_toLp
  have hf_decomp_ae : (f : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      fun x ↦ f₁ x + f₂ x := by
    have hadd_eq : f₁ + f₂ = f := add_sub_cancel f₁ f
    filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
    have hx' : (f₁ + f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) x = f x :=
      congrArg (fun g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ↦ g x) hadd_eq
    exact hx'.symm.trans hx
  have hf₂_zero : ∀ᵐ t : EuclideanSpace ℝ (Fin 2), t ∈ Metric.ball x₀ r → f₂ t = 0 := by
    filter_upwards [Lp.coeFn_sub f f₁, hf₁_ae] with t hsub ht₁ ht_ball
    rw [hsub, Pi.sub_apply, ht₁]
    dsimp only [φ_fun]
    rw [hφ_ball t ht_ball, Complex.ofReal_one, one_mul, sub_self]
  let Γ' : Opens (EuclideanSpace ℝ (Fin 2)) := innerWaveletConeOpens ξ₀
  have hΓ'_cone : Distribution.IsOpenCone Γ' := isOpenCone_innerWaveletCone ξ₀
  have hξ₀_mem : ξ₀ ∈ Γ' := self_mem_innerWaveletCone hξ₀
  have hΓ'_ne : ∀ ξ ∈ Γ', ∀ i : Fin 2, ξ i ≠ 0 :=
    fun _ hξ i ↦ coord_ne_zero_of_mem_innerWaveletCone hξ i
  -- Part 1 (`CA_Lee_Moritoh.tex:344–373`): global `(x, ξ)` bound on `univ ×ˢ Γ'` for `f₁ = φ f`.
  let G₁ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    ‖waveletTransform ψ f₁ p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s * |∏ i : Fin 2, p.2 i|⁻¹
  have hG₁_int : IntegrableOn G₁ (Set.univ ×ˢ (Γ' : Set (EuclideanSpace ℝ (Fin 2)))) := by
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | ∀ i : Fin 2, ξ i ≠ 0}
    have hmeas_Γ' : MeasurableSet (Γ' : Set (EuclideanSpace ℝ (Fin 2))) := Γ'.isOpen.measurableSet
    have hmeas_prod : MeasurableSet
        ((Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ
          (Γ' : Set (EuclideanSpace ℝ (Fin 2)))) :=
      MeasurableSet.univ.prod hmeas_Γ'
    have hsub_S :
        (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ (Γ' : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          Set.univ ×ˢ S :=
      Set.prod_mono subset_rfl fun ξ hξ i ↦ hΓ'_ne ξ hξ i
    have hG₁_aesm : AEStronglyMeasurable G₁
        ((volume : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).restrict
          (Set.univ ×ˢ (Γ' : Set (EuclideanSpace ℝ (Fin 2))))) :=
      ((continuousOn_weighted_waveletTransform ψ f₁ s).mono hsub_S).aestronglyMeasurable
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))) hmeas_prod
    refine ⟨hG₁_aesm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun p ↦ by dsimp only [G₁]; positivity)]
    have hprod_eq :
        volume.restrict ((Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ
            (Γ' : Set (EuclideanSpace ℝ (Fin 2)))) =
          (volume : Measure (EuclideanSpace ℝ (Fin 2))).prod
            (volume.restrict (Γ' : Set (EuclideanSpace ℝ (Fin 2)))) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hae_meas : AEMeasurable
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (G₁ p))
        ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod
          (volume.restrict (Γ' : Set (EuclideanSpace ℝ (Fin 2))))) := by
      rw [← hprod_eq]
      exact hG₁_aesm.aemeasurable.ennreal_ofReal
    change (∫⁻ p, ENNReal.ofReal (G₁ p)
      ∂volume.restrict (Set.univ ×ˢ (Γ' : Set (EuclideanSpace ℝ (Fin 2))))) < ⊤
    rw [hprod_eq, lintegral_prod_symm _ hae_meas]
    let gτ : EuclideanSpace ℝ (Fin 2) → ℝ := fun τ ↦
      ‖MeasureTheory.angularFourierEuclidean (fun x ↦ (φ x : ℂ) * f x) τ‖ ^ 2
    have hgτ_cont : Continuous gτ := by
      have hcF : Continuous
          (MeasureTheory.angularFourierEuclidean (fun x ↦ (φ x : ℂ) * f x)) := by
        rw [show MeasureTheory.angularFourierEuclidean (fun x ↦ (φ x : ℂ) * f x) =
            fun τ ↦ 𝓕 (fun x ↦ (φ x : ℂ) * f x) ((2 * Real.pi)⁻¹ • τ) from
          funext (MeasureTheory.angularFourierEuclidean_eq_fourier _)]
        exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ hf₁_int).comp (continuous_const_smul _)
      exact hcF.norm.pow 2
    have hgτ_int : Integrable gτ := by
      have h1 : (fun τ ↦
          ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ f₁ τ‖ ^ 2) =ᵐ[
            volume] gτ := by
        filter_upwards [MeasureTheory.coeFn_unnormalizedFourierLp_toLp hf₁_int hf₁_mem2] with
          τ hτ
        dsimp only [f₁, gτ, φ_fun] at hτ ⊢
        rw [hτ, ← MeasureTheory.angularFourierEuclidean_eq_unnormalizedFourier]
      exact ((Lp.memLp (MeasureTheory.unnormalizedFourierLp
        (EuclideanSpace ℝ (Fin 2)) ℂ f₁)).integrable_norm_pow two_ne_zero).congr h1
    let ψ_hat : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun u ↦ ‖MeasureTheory.angularFourierEuclidean ψ u‖ ^ 2
    have hψ_hat_cont : Continuous ψ_hat := by
      have heq : ψ_hat =
          fun u ↦ ‖SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin 2)) ℂ ψ u‖ ^ 2 := by
        ext u
        dsimp only [ψ_hat]
        rw [← MeasureTheory.angularFourierEuclidean_schwartz_eq ψ]
      rw [heq]
      exact (SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin 2)) ℂ ψ).continuous.norm.pow
        2
    have hslice_le : ∀ ξ ∈ Γ',
        (∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (G₁ (x, ξ))) ≤
          ∫⁻ τ in waveletCone ξ₀,
            ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2 * 4 ^ s *
              (gτ τ * (1 + ‖τ‖ ^ 2) ^ s) *
              (ψ_hat (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i) *
                |∏ i : Fin 2, ξ i|⁻¹)) := by
      intro ξ hξ
      have hξ_ne : ∀ i : Fin 2, ξ i ≠ 0 := hΓ'_ne ξ hξ
      have hint_x : Integrable (fun x ↦ G₁ (x, ξ)) :=
        (((waveletTransform_memLp ψ (Lp.memLp f₁) hξ_ne).integrable_norm_pow two_ne_zero).mul_const
          ((1 + ‖ξ‖ ^ 2) ^ s)).mul_const (|∏ i : Fin 2, ξ i|⁻¹)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x
        (.of_forall fun _ ↦ by dsimp [G₁]; positivity)]
      dsimp only [G₁]
      rw [integral_mul_const, integral_mul_const]
      let Wξ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
        (waveletTransform_memLp ψ (Lp.memLp f₁) hξ_ne).toLp (fun x ↦ waveletTransform ψ f₁ x ξ)
      have hx_eq : (∫ x, ‖waveletTransform ψ f₁ x ξ‖ ^ 2) =
          (2 * Real.pi)⁻¹ ^ 2 * ∫ τ, gτ τ *
            ψ_hat (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i) := by
        have h1 : (∫ x, ‖waveletTransform ψ f₁ x ξ‖ ^ 2) = ∫ x, ‖Wξ x‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [(waveletTransform_memLp ψ (Lp.memLp f₁) hξ_ne).coeFn_toLp] with x hx
          rw [hx]
        have h2 : (∫ τ,
            ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ Wξ τ‖ ^ 2) =
            ∫ τ, gτ τ * ψ_hat (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i) := by
          refine integral_congr_ae ?_
          filter_upwards [unnormalizedFourierLp_waveletTransform_ae ψ f₁ hξ_ne,
            MeasureTheory.coeFn_unnormalizedFourierLp_toLp hf₁_int hf₁_mem2] with τ hτ1 hτ2
          dsimp only [f₁, φ_fun] at hτ1 hτ2
          rw [hτ1, hτ2, ← MeasureTheory.angularFourierEuclidean_eq_unnormalizedFourier,
            norm_mul, mul_pow, norm_star]
        have hpl : (∫ τ,
            ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ Wξ τ‖ ^ 2) =
            (2 * Real.pi) ^ 2 * ∫ x, ‖Wξ x‖ ^ 2 := by
          simpa only [finrank_euclideanSpace_fin] using
            MeasureTheory.integral_norm_sq_unnormalizedFourierLp Wξ
        rw [h1, ← h2, hpl, ← mul_assoc, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 Real.two_pi_pos.ne'), one_mul]
      let Mψ := SchwartzMap.seminorm ℝ 0 0
        (SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin 2)) ℂ ψ)
      have hint_τ_prod : Integrable (fun τ : EuclideanSpace ℝ (Fin 2) ↦
          gτ τ * ψ_hat (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i)) := by
        have hm : Continuous (fun τ : EuclideanSpace ℝ (Fin 2) ↦
            WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i) :=
          (PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).comp
            (continuous_pi fun i ↦ continuous_const.mul (PiLp.continuous_apply 2 _ i))
        refine (hgτ_int.const_mul (Mψ ^ 2)).mono'
          (hgτ_cont.mul (hψ_hat_cont.comp hm)).aestronglyMeasurable (.of_forall fun τ ↦ ?_)
        rw [Real.norm_of_nonneg (by dsimp [gτ, ψ_hat]; positivity)]
        have hb : ‖MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i)‖ ≤ Mψ := by
          rw [← congr_fun (MeasureTheory.angularFourierEuclidean_schwartz_eq ψ) _]
          simpa using
            (SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin 2)) ℂ ψ).le_seminorm
              ℝ 0 0 _
        have hg_nn : 0 ≤ gτ τ := by dsimp [gτ]; positivity
        dsimp only [ψ_hat]
        calc gτ τ * ‖MeasureTheory.angularFourierEuclidean ψ
              (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i)‖ ^ 2
            ≤ gτ τ * Mψ ^ 2 := by gcongr
          _ = Mψ ^ 2 * gτ τ := by ring
      have hint_lhs_τ : Integrable (fun τ : EuclideanSpace ℝ (Fin 2) ↦
          (2 * Real.pi)⁻¹ ^ 2 * (gτ τ * ψ_hat (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i)) *
            (1 + ‖ξ‖ ^ 2) ^ s * |∏ i : Fin 2, ξ i|⁻¹) :=
        ((hint_τ_prod.const_mul ((2 * Real.pi)⁻¹ ^ 2)).mul_const ((1 + ‖ξ‖ ^ 2) ^ s)).mul_const _
      have hlhs_int_eq :
          (∫ x, ‖waveletTransform ψ f₁ x ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) ^ s * |∏ i : Fin 2, ξ i|⁻¹ =
            ∫ τ, (2 * Real.pi)⁻¹ ^ 2 *
              (gτ τ * ψ_hat (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i)) *
                (1 + ‖ξ‖ ^ 2) ^ s * |∏ i : Fin 2, ξ i|⁻¹ := by
        rw [hx_eq, ← integral_const_mul, ← integral_mul_const, ← integral_mul_const]
      rw [hlhs_int_eq, ofReal_integral_eq_lintegral_ofReal hint_lhs_τ
        (.of_forall fun τ ↦ by dsimp [gτ, ψ_hat]; positivity)]
      have hzero_out : ∀ τ ∉ waveletCone ξ₀,
          ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2 *
            (gτ τ * ψ_hat (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i)) *
              (1 + ‖ξ‖ ^ 2) ^ s * |∏ i : Fin 2, ξ i|⁻¹) = 0 := by
        intro τ hτ_not
        have hnot_box : τ ∉ waveletFrequencyBox ξ :=
          fun hbox ↦ hτ_not (mem_waveletCone_of_mem_innerWaveletCone_of_mem_box hξ hbox)
        have hnot_cube : (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i) ∉ waveletCube 2 := by
          intro hc
          apply hnot_box
          rw [mem_waveletFrequencyBox]
          intro i
          rw [mem_waveletCube] at hc
          have hξ_pos : 0 < ξ i := hξ.1 i
          rw [Set.uIcc_of_le (by linarith)]
          refine ⟨?_, ?_⟩
          · have := mul_le_mul_of_nonneg_left (hc i).1 hξ_pos.le
            rwa [mul_inv_cancel_left₀ hξ_pos.ne', mul_comm (ξ i)] at this
          · have := mul_le_mul_of_nonneg_left (hc i).2 hξ_pos.le
            rwa [mul_inv_cancel_left₀ hξ_pos.ne', mul_comm (ξ i)] at this
        have hz : MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot_cube (hψ.1 hm))
        dsimp only [ψ_hat]
        rw [hz]
        simp
      have hset_eq : (∫⁻ τ, ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2 *
            (gτ τ * ψ_hat (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i)) *
              (1 + ‖ξ‖ ^ 2) ^ s * |∏ i : Fin 2, ξ i|⁻¹)) =
          ∫⁻ τ in waveletCone ξ₀, ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2 *
            (gτ τ * ψ_hat (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i)) *
              (1 + ‖ξ‖ ^ 2) ^ s * |∏ i : Fin 2, ξ i|⁻¹) := by
        rw [← lintegral_indicator (isOpen_waveletCone ξ₀).measurableSet]
        refine lintegral_congr fun τ ↦ ?_
        by_cases hτc : τ ∈ waveletCone ξ₀
        · rw [Set.indicator_of_mem hτc]
        · rw [Set.indicator_of_notMem hτc, hzero_out τ hτc]
      rw [hset_eq]
      refine setLIntegral_mono' (isOpen_waveletCone ξ₀).measurableSet fun τ _hτc ↦ ?_
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hbox : τ ∈ waveletFrequencyBox ξ
      · have hbr := (one_add_norm_sq_le_of_mem_waveletFrequencyBox hbox).1
        have hrpow : (1 + ‖ξ‖ ^ 2) ^ s ≤ 4 ^ s * (1 + ‖τ‖ ^ 2) ^ s := by
          calc (1 + ‖ξ‖ ^ 2) ^ s
              ≤ (4 * (1 + ‖τ‖ ^ 2)) ^ s := Real.rpow_le_rpow (by positivity) hbr hs
            _ = 4 ^ s * (1 + ‖τ‖ ^ 2) ^ s := Real.mul_rpow (by positivity) (by positivity)
        have hnn1 : 0 ≤ gτ τ := by dsimp [gτ]; positivity
        have hnn2 : 0 ≤ ψ_hat (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i) := by
          dsimp [ψ_hat]; positivity
        calc (2 * Real.pi)⁻¹ ^ 2 *
              (gτ τ * ψ_hat (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i)) *
                (1 + ‖ξ‖ ^ 2) ^ s * |∏ i : Fin 2, ξ i|⁻¹
            ≤ (2 * Real.pi)⁻¹ ^ 2 *
                (gτ τ * ψ_hat (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i)) *
                  (4 ^ s * (1 + ‖τ‖ ^ 2) ^ s) * |∏ i : Fin 2, ξ i|⁻¹ := by gcongr
          _ = (2 * Real.pi)⁻¹ ^ 2 * 4 ^ s * (gτ τ * (1 + ‖τ‖ ^ 2) ^ s) *
                (ψ_hat (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i) *
                  |∏ i : Fin 2, ξ i|⁻¹) := by ring
      · have hnot_cube : (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i) ∉ waveletCube 2 := by
          intro hc
          apply hbox
          rw [mem_waveletFrequencyBox]
          intro i
          rw [mem_waveletCube] at hc
          have hξ_pos : 0 < ξ i := hξ.1 i
          rw [Set.uIcc_of_le (by linarith)]
          refine ⟨?_, ?_⟩
          · have := mul_le_mul_of_nonneg_left (hc i).1 hξ_pos.le
            rwa [mul_inv_cancel_left₀ hξ_pos.ne', mul_comm (ξ i)] at this
          · have := mul_le_mul_of_nonneg_left (hc i).2 hξ_pos.le
            rwa [mul_inv_cancel_left₀ hξ_pos.ne', mul_comm (ξ i)] at this
        have hz : MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot_cube (hψ.1 hm))
        dsimp only [ψ_hat]
        rw [hz]
        simp
    -- Integrate `hslice_le` over `ξ ∈ Γ' ⊆ S` and swap `(ξ, τ)` by Tonelli.
    let H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ENNReal := fun ξ τ ↦
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2 * 4 ^ s * (gτ τ * (1 + ‖τ‖ ^ 2) ^ s) *
        (ψ_hat (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i) * |∏ i : Fin 2, ξ i|⁻¹))
    have hH_meas : Measurable (Function.uncurry H) := by
      have hm_div : Measurable
          (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            WithLp.toLp 2 fun i : Fin 2 ↦ (p.1 i)⁻¹ * p.2 i) :=
        (PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).measurable.comp
          (Measurable.of_eval fun i ↦
            ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable.comp
              measurable_fst).inv.mul
            ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable.comp measurable_snd))
      have hm_inv : Measurable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ |∏ i : Fin 2, ξ i|⁻¹) :=
        (by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          ∏ i : Fin 2, ξ i).abs.measurable.inv
      have hm_br : Measurable (fun τ : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖τ‖ ^ 2) ^ s) :=
        ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun τ ↦
          Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖τ‖ ^ 2))).measurable
      exact ((measurable_const.mul ((hgτ_cont.measurable.mul hm_br).comp measurable_snd)).mul
        ((hψ_hat_cont.measurable.comp hm_div).mul (hm_inv.comp measurable_fst))).ennreal_ofReal
    have hstep1 : (∫⁻ ξ in (Γ' : Set (EuclideanSpace ℝ (Fin 2))),
          ∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (G₁ (x, ξ))) ≤
        ∫⁻ ξ in S, ∫⁻ τ in waveletCone ξ₀, H ξ τ := by
      have h1 : (∫⁻ ξ in (Γ' : Set (EuclideanSpace ℝ (Fin 2))),
            ∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (G₁ (x, ξ))) ≤
          ∫⁻ ξ in (Γ' : Set (EuclideanSpace ℝ (Fin 2))), ∫⁻ τ in waveletCone ξ₀, H ξ τ :=
        setLIntegral_mono_ae (hH_meas.lintegral_prod_right').aemeasurable
          (.of_forall fun ξ hξ ↦ hslice_le ξ hξ)
      have hsub_Γ'S : (Γ' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S := fun ξ hξ i ↦ hΓ'_ne ξ hξ i
      exact h1.trans (lintegral_mono' (Measure.restrict_mono hsub_Γ'S le_rfl) le_rfl)
    have hswap : (∫⁻ ξ in S, ∫⁻ τ in waveletCone ξ₀, H ξ τ) =
        ∫⁻ τ in waveletCone ξ₀, ∫⁻ ξ in S, H ξ τ :=
      lintegral_lintegral_swap hH_meas.aemeasurable
    have hS_meas : MeasurableSet S := by
      have hs : S = ⋂ i : Fin 2, {ξ : EuclideanSpace ℝ (Fin 2) | ξ i ≠ 0} := by ext; simp [S]
      rw [hs]
      exact (isOpen_iInter_of_finite fun i ↦
        isOpen_ne_fun (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)
          continuous_const).measurableSet
    have hinner_S : ∀ τ ∈ waveletCone ξ₀,
        (∫⁻ ξ in S, H ξ τ) =
          ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2 * 4 ^ s * admissibilityConst ψ *
            (gτ τ * (1 + ‖τ‖ ^ 2) ^ s)) := by
      intro τ hτc
      have hτ_ne : ∀ i : Fin 2, τ i ≠ 0 := fun i ↦ coord_ne_zero_of_mem_waveletCone hτc i
      have hint_ker := integrableOn_coordDiv_angularFourierEuclidean_wavelet hψ τ hτ_ne
      have hint_H : IntegrableOn (fun ξ ↦
          (2 * Real.pi)⁻¹ ^ 2 * 4 ^ s * (gτ τ * (1 + ‖τ‖ ^ 2) ^ s) *
            (ψ_hat (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i) *
              |∏ i : Fin 2, ξ i|⁻¹)) S :=
        hint_ker.const_mul ((2 * Real.pi)⁻¹ ^ 2 * 4 ^ s * (gτ τ * (1 + ‖τ‖ ^ 2) ^ s))
      change (∫⁻ ξ in S, ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2 * 4 ^ s *
          (gτ τ * (1 + ‖τ‖ ^ 2) ^ s) *
            (ψ_hat (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i) *
              |∏ i : Fin 2, ξ i|⁻¹))) = _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_H
        (.of_forall fun _ ↦ by dsimp [gτ, ψ_hat]; positivity),
        integral_const_mul]
      have hker_eq : (∫ ξ in S, ψ_hat (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i) *
          |∏ i : Fin 2, ξ i|⁻¹) = admissibilityConst ψ :=
        integral_coordDiv_angularFourierEuclidean_wavelet hψ τ hτ_ne
      rw [hker_eq]
      congr 1
      ring
    have hcone_meas : MeasurableSet (waveletCone ξ₀) := (isOpen_waveletCone ξ₀).measurableSet
    have hrhs_lt : (∫⁻ τ in waveletCone ξ₀, ∫⁻ ξ in S, H ξ τ) < ⊤ := by
      rw [setLIntegral_congr_fun hcone_meas hinner_S]
      have hint_cone : IntegrableOn (fun τ ↦
          (2 * Real.pi)⁻¹ ^ 2 * 4 ^ s * admissibilityConst ψ *
            (gτ τ * (1 + ‖τ‖ ^ 2) ^ s)) (waveletCone ξ₀) :=
        hf.const_mul ((2 * Real.pi)⁻¹ ^ 2 * 4 ^ s * admissibilityConst ψ)
      have hC_pos : 0 < admissibilityConst ψ := hψ.admissibilityConst_pos
      rw [← ofReal_integral_eq_lintegral_ofReal hint_cone
        (.of_forall fun _ ↦ by dsimp [gτ]; positivity)]
      exact ENNReal.ofReal_lt_top
    exact (hstep1.trans_eq hswap).trans_lt hrhs_lt
  -- Part 2 (`CA_Lee_Moritoh.tex:321–327, 341–343`): local rapid decay for `f₂` on `ball ×ˢ Γ'`.
  obtain ⟨c, hc, hΓ'_sep⟩ := exists_coord_abs_ge_on_subcone
    (Γ := waveletConeOpens ξ₀) hΓ'_cone (closure_innerWaveletCone_inter_sphere_subset hξ₀)
    (fun _ hτ i ↦ coord_ne_zero_of_mem_waveletCone hτ i)
  have hG₂_int : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖waveletTransform ψ f₂ p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s *
          |∏ i : Fin 2, p.2 i|⁻¹)
      (Metric.ball x₀ (r / 2) ×ˢ (Γ' : Set (EuclideanSpace ℝ (Fin 2)))) :=
    integrableOn_waveletTransform_of_ae_zero_ball hψ f₂ x₀ hr hf₂_zero hΓ'_ne hc hΓ'_sep hs
  refine ⟨Metric.ball x₀ (r / 2), Metric.ball_mem_nhds x₀ (half_pos hr), Γ', hΓ'_cone, hξ₀_mem,
    hΓ'_ne, ?_⟩
  have hG₁_sub : IntegrableOn G₁
      (Metric.ball x₀ (r / 2) ×ˢ (Γ' : Set (EuclideanSpace ℝ (Fin 2)))) :=
    hG₁_int.mono_set (Set.prod_mono (subset_univ _) subset_rfl)
  have hmeas_dom : MeasurableSet
      (Metric.ball x₀ (r / 2) ×ˢ (Γ' : Set (EuclideanSpace ℝ (Fin 2)))) :=
    Metric.isOpen_ball.measurableSet.prod Γ'.isOpen.measurableSet
  have hsub_dom : Metric.ball x₀ (r / 2) ×ˢ (Γ' : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Set.univ ×ˢ {ξ : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, ξ i ≠ 0} :=
    Set.prod_mono (subset_univ _) fun ξ hξ i ↦ hΓ'_ne ξ hξ i
  have haesm_f : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖waveletTransform ψ f p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s *
          |∏ i : Fin 2, p.2 i|⁻¹)
      ((volume : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).restrict
        (Metric.ball x₀ (r / 2) ×ˢ (Γ' : Set (EuclideanSpace ℝ (Fin 2))))) :=
    ((continuousOn_weighted_waveletTransform ψ f s).mono hsub_dom).aestronglyMeasurable
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))) hmeas_dom
  refine ((hG₁_sub.add hG₂_int).const_mul 2).mono' haesm_f
    ((ae_restrict_iff' hmeas_dom).2 (.of_forall fun p hp ↦ ?_))
  rw [Real.norm_of_nonneg (by positivity)]
  have hW_sum : waveletTransform ψ f p.1 p.2 =
      waveletTransform ψ f₁ p.1 p.2 + waveletTransform ψ f₂ p.1 p.2 := by
    rw [waveletTransform_congr_ae ψ hf_decomp_ae p.1 p.2]
    exact waveletTransform_add ψ p.1 (hΓ'_ne p.2 hp.2)
  have hnorm_sq : ‖waveletTransform ψ f p.1 p.2‖ ^ 2 ≤
      2 * (‖waveletTransform ψ f₁ p.1 p.2‖ ^ 2 + ‖waveletTransform ψ f₂ p.1 p.2‖ ^ 2) := by
    rw [hW_sum]
    have htri : ‖waveletTransform ψ f₁ p.1 p.2 + waveletTransform ψ f₂ p.1 p.2‖ ≤
        ‖waveletTransform ψ f₁ p.1 p.2‖ + ‖waveletTransform ψ f₂ p.1 p.2‖ := norm_add_le _ _
    have hsq1 : ‖waveletTransform ψ f₁ p.1 p.2 + waveletTransform ψ f₂ p.1 p.2‖ ^ 2 ≤
        (‖waveletTransform ψ f₁ p.1 p.2‖ + ‖waveletTransform ψ f₂ p.1 p.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 := two_mul_le_add_sq ‖waveletTransform ψ f₁ p.1 p.2‖ ‖waveletTransform ψ f₂ p.1 p.2‖
    nlinarith
  dsimp only [G₁, Pi.add_apply]
  calc ‖waveletTransform ψ f p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s * |∏ i : Fin 2, p.2 i|⁻¹
      ≤ (2 * (‖waveletTransform ψ f₁ p.1 p.2‖ ^ 2 + ‖waveletTransform ψ f₂ p.1 p.2‖ ^ 2)) *
          (1 + ‖p.2‖ ^ 2) ^ s * |∏ i : Fin 2, p.2 i|⁻¹ := by gcongr
    _ = 2 * (‖waveletTransform ψ f₁ p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s *
          |∏ i : Fin 2, p.2 i|⁻¹ +
        ‖waveletTransform ψ f₂ p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s *
          |∏ i : Fin 2, p.2 i|⁻¹) := by ring

/-! ### Theorem 1(b) (`CA_Lee_Moritoh.tex:295–301, 375–474`) -/

private def strictInnerCone (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {τ | (∀ i : Fin 2, 0 < τ i) ∧
    (9 / 10 : ℝ) * (ξ₀ 0 / ξ₀ 1) < τ 0 / τ 1 ∧
    τ 0 / τ 1 < (10 / 9 : ℝ) * (ξ₀ 0 / ξ₀ 1)}

private theorem isOpen_strictInnerCone (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    IsOpen (strictInnerCone ξ₀) := by
  let a : ℝ := (9 / 10 : ℝ) * (ξ₀ 0 / ξ₀ 1)
  let b : ℝ := (10 / 9 : ℝ) * (ξ₀ 0 / ξ₀ 1)
  have hc0 : Continuous fun τ : EuclideanSpace ℝ (Fin 2) ↦ τ 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun τ : EuclideanSpace ℝ (Fin 2) ↦ τ 1 := PiLp.continuous_apply 2 _ 1
  have hpos_open : IsOpen {τ : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < τ i} := by
    have hs : {τ : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < τ i} =
        ⋂ i : Fin 2, {τ : EuclideanSpace ℝ (Fin 2) | 0 < τ i} := by ext; simp
    rw [hs]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
  have heq : strictInnerCone ξ₀ =
      {τ | ∀ i : Fin 2, 0 < τ i} ∩ {τ | a * τ 1 < τ 0 ∧ τ 0 < b * τ 1} := by
    ext τ
    simp only [strictInnerCone, a, b, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hp, h1, h2⟩ ↦ ⟨hp, (lt_div_iff₀ (hp 1)).1 h1, (div_lt_iff₀ (hp 1)).1 h2⟩,
      fun ⟨hp, h1, h2⟩ ↦ ⟨hp, (lt_div_iff₀ (hp 1)).2 h1, (div_lt_iff₀ (hp 1)).2 h2⟩⟩
  rw [heq]
  exact hpos_open.inter ((isOpen_lt (continuous_const.mul hc1) hc0).inter
    (isOpen_lt hc0 (continuous_const.mul hc1)))

private def strictInnerConeOpens (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨strictInnerCone ξ₀, isOpen_strictInnerCone ξ₀⟩

private theorem isOpenCone_strictInnerCone (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    Distribution.IsOpenCone (strictInnerConeOpens ξ₀) := by
  intro t ht τ hτ
  obtain ⟨hp, h1, h2⟩ := hτ
  refine ⟨fun i ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_pos ht (hp i), ?_, ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht.ne']
    exact h1
  · simp only [PiLp.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht.ne']
    exact h2

private theorem self_mem_strictInnerCone {ξ₀ : EuclideanSpace ℝ (Fin 2)}
    (hξ₀ : ∀ i : Fin 2, 0 < ξ₀ i) : ξ₀ ∈ strictInnerCone ξ₀ := by
  have hdiv : 0 < ξ₀ 0 / ξ₀ 1 := div_pos (hξ₀ 0) (hξ₀ 1)
  exact ⟨hξ₀, by linarith, by linarith⟩

private theorem closure_strictInnerCone_inter_sphere_subset {ξ₀ : EuclideanSpace ℝ (Fin 2)}
    (hξ₀ : ∀ i : Fin 2, 0 < ξ₀ i) :
    closure (strictInnerCone ξ₀ ∩ Metric.sphere 0 1) ⊆ innerWaveletCone ξ₀ := by
  let r : ℝ := ξ₀ 0 / ξ₀ 1
  have hr : 0 < r := div_pos (hξ₀ 0) (hξ₀ 1)
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {τ | 0 ≤ τ 0 ∧ 0 ≤ τ 1 ∧ (9 / 10 : ℝ) * r * τ 1 ≤ τ 0 ∧
      τ 0 ≤ (10 / 9 : ℝ) * r * τ 1} ∩ Metric.sphere 0 1
  have hK_closed : IsClosed K := by
    have hc0 : Continuous fun τ : EuclideanSpace ℝ (Fin 2) ↦ τ 0 := PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous fun τ : EuclideanSpace ℝ (Fin 2) ↦ τ 1 := PiLp.continuous_apply 2 _ 1
    exact ((isClosed_le continuous_const hc0).inter
      ((isClosed_le continuous_const hc1).inter
        ((isClosed_le (continuous_const.mul hc1) hc0).inter
          (isClosed_le hc0 (continuous_const.mul hc1))))).inter Metric.isClosed_sphere
  have hsub_K : strictInnerCone ξ₀ ∩ Metric.sphere 0 1 ⊆ K := by
    rintro τ ⟨⟨hp, h1, h2⟩, hs⟩
    exact ⟨⟨(hp 0).le, (hp 1).le, ((lt_div_iff₀ (hp 1)).1 h1).le,
      ((div_lt_iff₀ (hp 1)).1 h2).le⟩, hs⟩
  refine (closure_minimal hsub_K hK_closed).trans ?_
  rintro τ ⟨⟨_, h1, hlo, hhi⟩, hsph⟩
  rw [Metric.mem_sphere, dist_zero_right] at hsph
  have hτ1_pos : 0 < τ 1 := by
    rcases eq_or_lt_of_le h1 with hτ1_eq | hpos
    · exfalso
      have hτ0_eq : τ 0 = 0 := by nlinarith
      have hτ_zero : τ = 0 := by
        ext i; fin_cases i
        · exact hτ0_eq
        · exact hτ1_eq.symm
      rw [hτ_zero, norm_zero] at hsph
      norm_num at hsph
    · exact hpos
  have hτ0_pos : 0 < τ 0 := lt_of_lt_of_le (by positivity) hlo
  refine ⟨fun i ↦ by fin_cases i <;> assumption, ?_, ?_⟩
  · rw [lt_div_iff₀ hτ1_pos]
    have : (4 / 5 : ℝ) * r * τ 1 < (9 / 10 : ℝ) * r * τ 1 := by nlinarith
    linarith
  · rw [div_lt_iff₀ hτ1_pos]
    have : (10 / 9 : ℝ) * r * τ 1 < (5 / 4 : ℝ) * r * τ 1 := by nlinarith
    linarith

private theorem isCalderonIntegrable_mul_indicator
    {ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    {m : EuclideanSpace ℝ (Fin 2) → ℂ} (hm_cont : Continuous m)
    {M : ℝ} (hm_le : ∀ x, ‖m x‖ ≤ M)
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : MeasurableSet E) :
    IsCalderonIntegrable (fun x ξ ↦ E.indicator (fun _ ↦ m x * waveletTransform ψ f x ξ) ξ) := by
  let hW := isCalderonIntegrable_waveletTransform hψ f
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | ∀ i : Fin 2, ξ i ≠ 0}
  have hS_meas : MeasurableSet S := by
    have hs : S = ⋂ i : Fin 2, {ξ : EuclideanSpace ℝ (Fin 2) | ξ i ≠ 0} := by ext; simp [S]
    rw [hs]
    exact (isOpen_iInter_of_finite fun i ↦
      isOpen_ne_fun (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)
        continuous_const).measurableSet
  have hmeas_prod : MeasurableSet
      ((Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ S) := MeasurableSet.univ.prod hS_meas
  have h_uncurry : Function.uncurry
      (fun x ξ ↦ E.indicator (fun _ ↦ m x * waveletTransform ψ f x ξ) ξ) =
      (Set.univ ×ˢ E).indicator
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          m p.1 * waveletTransform ψ f p.1 p.2) := by
    ext ⟨x, ξ⟩
    by_cases hξE : ξ ∈ E <;> simp [hξE]
  have haesm_joint : AEStronglyMeasurable
      (Function.uncurry (fun x ξ ↦ E.indicator (fun _ ↦ m x * waveletTransform ψ f x ξ) ξ))
      (volume.restrict (Set.univ ×ˢ S)) := by
    rw [h_uncurry]
    exact ((hm_cont.comp continuous_fst).aestronglyMeasurable.mul hW.1).indicator
      (MeasurableSet.univ.prod hE)
  refine ⟨haesm_joint, fun ξ hξ ↦ ?_, ?_⟩
  · by_cases hξE : ξ ∈ E
    · simp only [hξE, Set.indicator_of_mem]
      refine MemLp.of_le_mul (c := M) (hW.2.1 ξ hξ)
        (hm_cont.aestronglyMeasurable.mul (hW.2.1 ξ hξ).aestronglyMeasurable)
        (.of_forall fun x ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hm_le x) (norm_nonneg _)
    · simp only [hξE, not_false_eq_true, Set.indicator_of_notMem]
      exact MemLp.zero
  · have haesm_sq : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ‖E.indicator (fun _ ↦ m p.1 * waveletTransform ψ f p.1 p.2) p.2‖ ^ 2 *
            |∏ i : Fin 2, p.2 i|⁻¹)
        (volume.restrict (Set.univ ×ˢ S)) := by
      have hinv_m : Measurable
          (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            |∏ i : Fin 2, p.2 i|⁻¹) :=
        (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ∏ i : Fin 2, p.2 i).abs.measurable.inv
      exact (haesm_joint.norm.pow 2).mul hinv_m.aestronglyMeasurable
    refine (hW.2.2.const_mul (M ^ 2)).mono' haesm_sq
      ((ae_restrict_iff' hmeas_prod).2 (.of_forall fun p _ ↦ ?_))
    dsimp only
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hpE : p.2 ∈ E
    · rw [Set.indicator_of_mem hpE, norm_mul, mul_pow]
      have hsq : ‖m p.1‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hm_le p.1) 2
      calc (‖m p.1‖ ^ 2 * ‖waveletTransform ψ f p.1 p.2‖ ^ 2) * |∏ i : Fin 2, p.2 i|⁻¹
          ≤ (M ^ 2 * ‖waveletTransform ψ f p.1 p.2‖ ^ 2) * |∏ i : Fin 2, p.2 i|⁻¹ := by gcongr
        _ = M ^ 2 * (‖waveletTransform ψ f p.1 p.2‖ ^ 2 * |∏ i : Fin 2, p.2 i|⁻¹) := by ring
    · rw [Set.indicator_of_notMem hpE, norm_zero, sq, zero_mul, zero_mul]
      positivity

/-- **Theorem 1(b) (`CA_Lee_Moritoh.tex:295–301, 375–474`).**
Conversely, let `f ∈ L²(ℝ²)`, `(x₀, ξ₀) ∈ ℝ² × (ℝ_{>0})²`, and `s ≥ 0`. If the weighted wavelet
integrability condition (`\label{1}`) holds on `U × waveletCone ξ₀` for a neighborhood `U` of `x₀`
and the conical neighborhood `waveletCone ξ₀` (`\label{3}`), then `f` belongs to the Sobolev space
`H^s` microlocally at `(x₀, ξ₀)` in the sense of Hörmander
(`Distribution.IsMicrolocallySobolevAt`). -/
theorem isMicrolocallySobolevAt_ofFun_of_waveletTransform_cone
    {ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x₀ : EuclideanSpace ℝ (Fin 2)) {ξ₀ : EuclideanSpace ℝ (Fin 2)}
    (hξ₀ : ∀ i : Fin 2, 0 < ξ₀ i) {s : ℝ} (hs : 0 ≤ s)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : U ∈ 𝓝 x₀)
    (hf : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖waveletTransform ψ f p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s *
          |∏ i : Fin 2, p.2 i|⁻¹)
      (U ×ˢ waveletCone ξ₀)) :
    (Distribution.ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → ℂ) volume ⊤).IsMicrolocallySobolevAt s x₀ ξ₀ := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨φ, hφ_bounds, hφ_one, hφ_supp⟩ := MeasureTheory.exists_contDiff_cutoff_ball x₀ r hr
  obtain ⟨χ, _, hχ_one, hχ_supp⟩ :=
    MeasureTheory.exists_contDiff_cutoff_ball x₀ (r / 4) (by positivity)
  have hχ_nhds : ∀ᶠ t in 𝓝 x₀, χ t = 1 :=
    eventually_of_mem (Metric.ball_mem_nhds x₀ (by positivity : 0 < (r / 4) / 2)) hχ_one
  let E_low : Set (EuclideanSpace ℝ (Fin 2)) := waveletCone ξ₀ ∩ Metric.closedBall 0 1
  let E_high : Set (EuclideanSpace ℝ (Fin 2)) := waveletCone ξ₀ \ Metric.closedBall 0 1
  let E_compl : Set (EuclideanSpace ℝ (Fin 2)) := (waveletCone ξ₀)ᶜ
  have hcone_meas : MeasurableSet (waveletCone ξ₀) := (isOpen_waveletCone ξ₀).measurableSet
  have hE_low_meas : MeasurableSet E_low :=
    hcone_meas.inter Metric.isClosed_closedBall.measurableSet
  have hE_high_meas : MeasurableSet E_high :=
    hcone_meas.diff Metric.isClosed_closedBall.measurableSet
  have hE_compl_meas : MeasurableSet E_compl := hcone_meas.compl
  have hφ_cont : Continuous (fun x ↦ (φ x : ℂ)) :=
    Complex.continuous_ofReal.comp φ.contDiff.continuous
  have hφ_le1 : ∀ x, ‖(φ x : ℂ)‖ ≤ 1 := fun x ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (hφ_bounds x).1]
    exact (hφ_bounds x).2
  have h1mφ_cont : Continuous (fun x ↦ (1 : ℂ) - (φ x : ℂ)) := continuous_const.sub hφ_cont
  have h1mφ_le1 : ∀ x, ‖(1 : ℂ) - (φ x : ℂ)‖ ≤ 1 := fun x ↦ by
    have hsub : (1 : ℂ) - (φ x : ℂ) = ((1 - φ x : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hφ_bounds x).2])]
    linarith [(hφ_bounds x).1]
  -- Four Calderón-integrable phase-space pieces summing to `waveletTransform ψ f`.
  let h_low : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun x ξ ↦ E_low.indicator (fun _ ↦ (1 : ℂ) * waveletTransform ψ f x ξ) ξ
  let h_high_in : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun x ξ ↦ E_high.indicator (fun _ ↦ (φ x : ℂ) * waveletTransform ψ f x ξ) ξ
  let h_near : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun x ξ ↦ h_low x ξ + h_high_in x ξ
  let h_off : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun x ξ ↦ E_high.indicator (fun _ ↦ ((1 : ℂ) - (φ x : ℂ)) * waveletTransform ψ f x ξ) ξ
  let h_compl : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun x ξ ↦ E_compl.indicator (fun _ ↦ (1 : ℂ) * waveletTransform ψ f x ξ) ξ
  have hh_low : IsCalderonIntegrable h_low :=
    isCalderonIntegrable_mul_indicator hψ f continuous_const (M := 1) (fun _ ↦ by simp) hE_low_meas
  have hh_high_in : IsCalderonIntegrable h_high_in :=
    isCalderonIntegrable_mul_indicator hψ f hφ_cont hφ_le1 hE_high_meas
  have hh_near : IsCalderonIntegrable h_near := hh_low.add hh_high_in
  have hh_off : IsCalderonIntegrable h_off :=
    isCalderonIntegrable_mul_indicator hψ f h1mφ_cont h1mφ_le1 hE_high_meas
  have hh_compl : IsCalderonIntegrable h_compl :=
    isCalderonIntegrable_mul_indicator hψ f continuous_const (M := 1) (fun _ ↦ by simp)
      hE_compl_meas
  let f_near : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := calderonSynth hψ hh_near
  let f_off : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := calderonSynth hψ hh_off
  let f_compl : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := calderonSynth hψ hh_compl
  have hf_sum : f = f_near + f_off + f_compl := by
    have hpt_sum : (fun x ξ ↦ h_near x ξ + h_off x ξ + h_compl x ξ) = waveletTransform ψ f := by
      ext x ξ
      dsimp only [h_near, h_low, h_high_in, h_off, h_compl]
      by_cases hcone : ξ ∈ waveletCone ξ₀
      · have hnc : ξ ∉ E_compl := fun hc ↦ hc hcone
        by_cases hball : ξ ∈ Metric.closedBall 0 1
        · have hl : ξ ∈ E_low := ⟨hcone, hball⟩
          have hh : ξ ∉ E_high := fun hh ↦ hh.2 hball
          simp [hl, hh, hnc]
        · have hl : ξ ∉ E_low := fun hl ↦ hball hl.2
          have hh : ξ ∈ E_high := ⟨hcone, hball⟩
          simp [hl, hh, hnc]
          ring
      · have hl : ξ ∉ E_low := fun hl ↦ hcone hl.1
        have hh : ξ ∉ E_high := fun hh ↦ hcone hh.1
        have hc : ξ ∈ E_compl := hcone
        simp [hl, hh, hc]
    have hW := isCalderonIntegrable_waveletTransform hψ f
    have h12 := hh_near.add hh_off
    have h123 := h12.add hh_compl
    have heq_synth : calderonSynth hψ h123 = calderonSynth hψ hW := by
      congr 1
    rw [← calderonSynth_waveletTransform hψ f, ← heq_synth,
      calderonSynth_add hψ h12 hh_compl, calderonSynth_add hψ hh_near hh_off]
  -- Piece 1 (`f_near`): global `H^s(ℝ²)` via Calderón synthesis.
  have hf_near_global : Integrable (fun τ : EuclideanSpace ℝ (Fin 2) ↦
      ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ f_near τ‖ ^ 2 *
        (1 + ‖τ‖ ^ 2) ^ s) := by
    refine integrable_weighted_unnormalizedFourierLp_calderonSynth hψ hh_near hs hcone_meas
      (fun x ξ hξ ↦ ?_) ?_
    · have hl : ξ ∉ E_low := fun hm ↦ hξ hm.1
      have hh : ξ ∉ E_high := fun hm ↦ hξ hm.1
      simp [h_near, h_low, h_high_in, hl, hh]
    · let S : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | ∀ i : Fin 2, ξ i ≠ 0}
      have hS_meas : MeasurableSet S := by
        have hs_eq : S = ⋂ i : Fin 2, {ξ : EuclideanSpace ℝ (Fin 2) | ξ i ≠ 0} := by ext; simp [S]
        rw [hs_eq]
        exact (isOpen_iInter_of_finite fun i ↦
          isOpen_ne_fun (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)
            continuous_const).measurableSet
      have hΓS_eq : waveletCone ξ₀ ∩ S = waveletCone ξ₀ :=
        Set.inter_eq_left.2 fun ξ hξ i ↦ coord_ne_zero_of_mem_waveletCone hξ i
      rw [hΓS_eq]
      have hpart : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ waveletCone ξ₀ =
          (Set.univ ×ˢ E_low) ∪ (Set.univ ×ˢ E_high) := by
        rw [← Set.prod_union, Set.inter_union_sdiff]
      rw [hpart]
      refine IntegrableOn.union ?_ ?_
      · -- On `Set.univ ×ˢ E_low`: `‖ξ‖ ≤ 1`, dominated via the Calderón identity.
        have hmeas_l : MeasurableSet
            ((Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ E_low) :=
          MeasurableSet.univ.prod hE_low_meas
        have hsub_S : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ E_low ⊆ Set.univ ×ˢ S :=
          Set.prod_mono subset_rfl fun ξ hξ i ↦ coord_ne_zero_of_mem_waveletCone hξ.1 i
        have haesm_l : AEStronglyMeasurable
            (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              ‖h_near p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s * |∏ i : Fin 2, p.2 i|⁻¹)
            (volume.restrict (Set.univ ×ˢ E_low)) := by
          have hw_m : Measurable
              (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
                (1 + ‖p.2‖ ^ 2) ^ s) :=
            ((continuous_const.add (continuous_norm.comp continuous_snd |>.pow 2)).rpow_const
              fun p ↦ Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖p.2‖ ^ 2))).measurable
          have hinv_m : Measurable
              (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
                |∏ i : Fin 2, p.2 i|⁻¹) :=
            (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              ∏ i : Fin 2, p.2 i).abs.measurable.inv
          exact (((hh_near.1.mono_set hsub_S).norm.pow 2).mul
            hw_m.aestronglyMeasurable).mul hinv_m.aestronglyMeasurable
        have hdom_l := ((integrableOn_norm_sq_waveletTransform_prod hψ f).mono_set hsub_S).const_mul
          ((2 : ℝ) ^ s)
        refine hdom_l.mono' haesm_l ((ae_restrict_iff' hmeas_l).2 (.of_forall fun p hp ↦ ?_))
        dsimp only
        rw [Real.norm_of_nonneg (by positivity)]
        have hp_low : p.2 ∈ E_low := hp.2
        have hp_nhigh : p.2 ∉ E_high := fun hh ↦ hh.2 hp_low.2
        have hh_eq : h_near p.1 p.2 = waveletTransform ψ f p.1 p.2 := by
          simp [h_near, h_low, h_high_in, hp_low, hp_nhigh]
        rw [hh_eq]
        have hp2 : ‖p.2‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp_low.2
        have hrpow : (1 + ‖p.2‖ ^ 2) ^ s ≤ 2 ^ s :=
          Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg p.2]) hs
        calc ‖waveletTransform ψ f p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s * |∏ i : Fin 2, p.2 i|⁻¹
            ≤ ‖waveletTransform ψ f p.1 p.2‖ ^ 2 * 2 ^ s * |∏ i : Fin 2, p.2 i|⁻¹ := by gcongr
          _ = 2 ^ s * (‖waveletTransform ψ f p.1 p.2‖ ^ 2 * |∏ i : Fin 2, p.2 i|⁻¹) := by ring
      · -- On `Set.univ ×ˢ E_high`: `φ(x) = 0` outside `ball x₀ r ⊆ U`, dominated by `hf`.
        have hmeas_h : MeasurableSet
            ((Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ E_high) :=
          MeasurableSet.univ.prod hE_high_meas
        have hsub_S : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ E_high ⊆ Set.univ ×ˢ S :=
          Set.prod_mono subset_rfl fun ξ hξ i ↦ coord_ne_zero_of_mem_waveletCone hξ.1 i
        have haesm_h : AEStronglyMeasurable
            (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              ‖h_near p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s * |∏ i : Fin 2, p.2 i|⁻¹)
            (volume.restrict (Set.univ ×ˢ E_high)) := by
          have hw_m : Measurable
              (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
                (1 + ‖p.2‖ ^ 2) ^ s) :=
            ((continuous_const.add (continuous_norm.comp continuous_snd |>.pow 2)).rpow_const
              fun p ↦ Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖p.2‖ ^ 2))).measurable
          have hinv_m : Measurable
              (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
                |∏ i : Fin 2, p.2 i|⁻¹) :=
            (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              ∏ i : Fin 2, p.2 i).abs.measurable.inv
          exact (((hh_near.1.mono_set hsub_S).norm.pow 2).mul
            hw_m.aestronglyMeasurable).mul hinv_m.aestronglyMeasurable
        -- Split `Set.univ ×ˢ E_high = (ball x₀ r ×ˢ E_high) ∪ ((ball x₀ r)ᶜ ×ˢ E_high)`.
        have hsplit_x : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ E_high =
            (Metric.ball x₀ r ×ˢ E_high) ∪ ((Metric.ball x₀ r)ᶜ ×ˢ E_high) := by
          rw [← Set.union_prod, Set.union_compl_self]
        rw [hsplit_x]
        refine IntegrableOn.union ?_ ?_
        · have hsub_U : Metric.ball x₀ r ×ˢ E_high ⊆ U ×ˢ waveletCone ξ₀ :=
            Set.prod_mono hrU Set.sdiff_subset
          have hmeas_bh : MeasurableSet (Metric.ball x₀ r ×ˢ E_high) :=
            Metric.isOpen_ball.measurableSet.prod hE_high_meas
          refine (hf.mono_set hsub_U).mono'
            (haesm_h.mono_set (Set.prod_mono (subset_univ _) subset_rfl))
            ((ae_restrict_iff' hmeas_bh).2 (.of_forall fun p hp ↦ ?_))
          dsimp only
          rw [Real.norm_of_nonneg (by positivity)]
          have hp_high : p.2 ∈ E_high := hp.2
          have hp_nlow : p.2 ∉ E_low := fun hl ↦ hp_high.2 hl.2
          have hh_eq : h_near p.1 p.2 = (φ p.1 : ℂ) * waveletTransform ψ f p.1 p.2 := by
            simp [h_near, h_low, h_high_in, hp_high, hp_nlow]
          rw [hh_eq, norm_mul, mul_pow]
          have hφ_sq : ‖(φ p.1 : ℂ)‖ ^ 2 ≤ 1 := by
            simpa using pow_le_pow_left₀ (norm_nonneg _) (hφ_le1 p.1) 2
          calc (‖(φ p.1 : ℂ)‖ ^ 2 * ‖waveletTransform ψ f p.1 p.2‖ ^ 2) *
                (1 + ‖p.2‖ ^ 2) ^ s * |∏ i : Fin 2, p.2 i|⁻¹
              ≤ (1 * ‖waveletTransform ψ f p.1 p.2‖ ^ 2) *
                  (1 + ‖p.2‖ ^ 2) ^ s * |∏ i : Fin 2, p.2 i|⁻¹ := by gcongr
            _ = ‖waveletTransform ψ f p.1 p.2‖ ^ 2 *
                  (1 + ‖p.2‖ ^ 2) ^ s * |∏ i : Fin 2, p.2 i|⁻¹ := by ring
        · -- Outside `ball x₀ r`, `φ = 0` so the integrand is identically `0`.
          have hzero : EqOn
              (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
                ‖h_near p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s * |∏ i : Fin 2, p.2 i|⁻¹)
              0 ((Metric.ball x₀ r)ᶜ ×ˢ E_high) := by
            intro p hp
            have hx_not_supp : p.1 ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :=
              fun hm ↦ hp.1 (hφ_supp hm)
            have hφ0 : φ p.1 = 0 := image_eq_zero_of_notMem_tsupport hx_not_supp
            have hp_high : p.2 ∈ E_high := hp.2
            have hp_nlow : p.2 ∉ E_low := fun hl ↦ hp_high.2 hl.2
            simp [h_near, h_low, h_high_in, hp_high, hp_nlow, hφ0]
          exact integrableOn_zero.congr_fun hzero.symm
            (Metric.isOpen_ball.measurableSet.compl.prod hE_high_meas)
  have hint_near : Integrable (fun τ : EuclideanSpace ℝ (Fin 2) ↦
      ‖MeasureTheory.angularFourierEuclidean (fun t ↦ (χ t : ℂ) * f_near t) τ‖ ^ 2 *
        (1 + ‖τ‖ ^ 2) ^ s) :=
    MeasureTheory.integrable_weighted_angularFourierEuclidean_mul_of_global
      f_near s hf_near_global χ
  -- Piece 2 (`f_off`): global `H^s(ℝ²)` after multiplying by `χ` via `CalderonOffBall`.
  have hint_off : Integrable (fun τ : EuclideanSpace ℝ (Fin 2) ↦
      ‖MeasureTheory.angularFourierEuclidean (fun t ↦ (χ t : ℂ) * f_off t) τ‖ ^ 2 *
        (1 + ‖τ‖ ^ 2) ^ s) := by
    refine integrable_weighted_angularFourierEuclidean_mul_calderonSynth_off_ball
      hψ hh_off x₀ hr hξ₀ (fun x hx ξ ↦ ?_) (fun x ξ hξ ↦ ?_) χ hχ_supp s
    · simp [h_off, hφ_one x hx]
    · simp [h_off, E_high, hξ]
  -- Piece 3 (`f_compl`): microlocal `H^s` on `strictInnerConeOpens ξ₀` via cone vanishing.
  let Γ₂ : Opens (EuclideanSpace ℝ (Fin 2)) := strictInnerConeOpens ξ₀
  have hΓ₂_cone : Distribution.IsOpenCone Γ₂ := isOpenCone_strictInnerCone ξ₀
  have hξ₀_Γ₂ : ξ₀ ∈ Γ₂ := self_mem_strictInnerCone hξ₀
  have hsub_Γ₂ : closure ((Γ₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.sphere 0 1) ⊆
      innerWaveletCone ξ₀ :=
    closure_strictInnerCone_inter_sphere_subset hξ₀
  have hf_compl_zero :
      (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ f_compl :
        EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume.restrict (innerWaveletCone ξ₀)] 0 :=
    unnormalizedFourierLp_calderonSynth_ae_zero_of_compl hψ hh_compl fun x ξ hξ ↦ by
      have hnc : ξ ∉ E_compl := fun hc ↦ hc hξ
      simp [h_compl, hnc]
  have hint_compl : IntegrableOn (fun τ : EuclideanSpace ℝ (Fin 2) ↦
      ‖MeasureTheory.angularFourierEuclidean (fun t ↦ (χ t : ℂ) * f_compl t) τ‖ ^ 2 *
        (1 + ‖τ‖ ^ 2) ^ s) (Γ₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
    MeasureTheory.integrableOn_weighted_angularFourierEuclidean_mul_of_ae_zero
      f_compl s (isOpenCone_innerWaveletCone ξ₀) hΓ₂_cone hsub_Γ₂ hf_compl_zero χ
  -- Combine `f = f_near + f_off + f_compl` on `(χ, Γ₂)`.
  refine (Distribution.isMicrolocallySobolevAt_ofFun_iff_angularFourierEuclidean
    ((Lp.memLp f).locallyIntegrable one_le_two) x₀ ξ₀ s).2
    ⟨χ, hχ_nhds, Γ₂, hΓ₂_cone, hξ₀_Γ₂, ?_⟩
  have hχ_mem2 : MemLp (fun t : EuclideanSpace ℝ (Fin 2) ↦ (χ t : ℂ)) 2 :=
    (Complex.continuous_ofReal.comp χ.contDiff.continuous).memLp_of_hasCompactSupport
      (χ.hasCompactSupport.comp_left Complex.ofReal_zero)
  have hint_χ_near : Integrable (fun t ↦ (χ t : ℂ) * f_near t) :=
    hχ_mem2.integrable_mul (Lp.memLp f_near)
  have hint_χ_off : Integrable (fun t ↦ (χ t : ℂ) * f_off t) :=
    hχ_mem2.integrable_mul (Lp.memLp f_off)
  have hint_χ_compl : Integrable (fun t ↦ (χ t : ℂ) * f_compl t) :=
    hχ_mem2.integrable_mul (Lp.memLp f_compl)
  have hχf_ae : (fun t ↦ (χ t : ℂ) * f t) =ᵐ[volume]
      fun t ↦ (χ t : ℂ) * f_near t + (χ t : ℂ) * f_off t + (χ t : ℂ) * f_compl t := by
    have hadd1 := Lp.coeFn_add (f_near + f_off) f_compl
    have hadd2 := Lp.coeFn_add f_near f_off
    filter_upwards [hadd1, hadd2] with t ht1 ht2
    have hft : f t = (f_near + f_off + f_compl : Lp ℂ 2 volume) t := by rw [hf_sum]
    rw [hft, ht1, Pi.add_apply, ht2, Pi.add_apply]
    ring
  have hfa_sum : ∀ τ, MeasureTheory.angularFourierEuclidean (fun t ↦ (χ t : ℂ) * f t) τ =
      MeasureTheory.angularFourierEuclidean (fun t ↦ (χ t : ℂ) * f_near t) τ +
        MeasureTheory.angularFourierEuclidean (fun t ↦ (χ t : ℂ) * f_off t) τ +
        MeasureTheory.angularFourierEuclidean (fun t ↦ (χ t : ℂ) * f_compl t) τ := fun τ ↦ by
    rw [MeasureTheory.angularFourierEuclidean_congr_ae hχf_ae]
    have h1 := MeasureTheory.angularFourierEuclidean_add
      (hint_χ_near.add hint_χ_off) hint_χ_compl τ
    have h2 := MeasureTheory.angularFourierEuclidean_add hint_χ_near hint_χ_off τ
    exact h1.trans (by rw [h2])
  have haesm_tot : AEStronglyMeasurable
      (fun τ : EuclideanSpace ℝ (Fin 2) ↦
        ‖MeasureTheory.angularFourierEuclidean (fun t ↦ (χ t : ℂ) * f t) τ‖ ^ 2 *
          (1 + ‖τ‖ ^ 2) ^ s)
      (volume.restrict (Γ₂ : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hint_χf : Integrable (fun t ↦ (χ t : ℂ) * f t) := hχ_mem2.integrable_mul (Lp.memLp f)
    have hcF : Continuous
        (MeasureTheory.angularFourierEuclidean (fun t ↦ (χ t : ℂ) * f t)) := by
      rw [show MeasureTheory.angularFourierEuclidean (fun t ↦ (χ t : ℂ) * f t) =
          fun τ ↦ 𝓕 (fun t ↦ (χ t : ℂ) * f t) ((2 * Real.pi)⁻¹ • τ) from
        funext (MeasureTheory.angularFourierEuclidean_eq_fourier _)]
      exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hint_χf).comp (continuous_const_smul _)
    exact ((hcF.norm.pow 2).mul
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun τ ↦
        Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖τ‖ ^ 2)))).aestronglyMeasurable
  have hdom_tot := ((hint_near.integrableOn.add hint_off.integrableOn).add hint_compl).const_mul 4
  refine hdom_tot.mono' haesm_tot
    ((ae_restrict_iff' Γ₂.isOpen.measurableSet).2 (.of_forall fun τ _ ↦ ?_))
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity), hfa_sum τ]
  let fa_near := MeasureTheory.angularFourierEuclidean (fun t ↦ (χ t : ℂ) * f_near t) τ
  let fa_off := MeasureTheory.angularFourierEuclidean (fun t ↦ (χ t : ℂ) * f_off t) τ
  let fa_compl := MeasureTheory.angularFourierEuclidean (fun t ↦ (χ t : ℂ) * f_compl t) τ
  set a := ‖fa_near‖
  set b := ‖fa_off‖
  set c := ‖fa_compl‖
  have htri : ‖fa_near + fa_off + fa_compl‖ ≤ a + b + c :=
    (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have hsq1 : ‖fa_near + fa_off + fa_compl‖ ^ 2 ≤ (a + b + c) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq3 : (a + b + c) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - c), sq_nonneg c]
  have hsq_le : ‖fa_near + fa_off + fa_compl‖ ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2) :=
    hsq1.trans hsq3
  calc ‖fa_near + fa_off + fa_compl‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s
      ≤ (4 * (a ^ 2 + b ^ 2 + c ^ 2)) * (1 + ‖τ‖ ^ 2) ^ s := by gcongr
    _ = 4 * (a ^ 2 * (1 + ‖τ‖ ^ 2) ^ s + b ^ 2 * (1 + ‖τ‖ ^ 2) ^ s +
          c ^ 2 * (1 + ‖τ‖ ^ 2) ^ s) := by ring

/-! ### Combined Theorem 1 and Intended-Domain Witnesses -/

/-- **Theorem 1 (`CA_Lee_Moritoh.tex:278–301`, combined statement).**
For every `f ∈ L²(ℝ²)`, `(x₀, ξ₀) ∈ ℝ² × (ℝ_{>0})²`, `s ≥ 0`, and admissible box-supported
Schwartz wavelet `ψ`:
* `(a)` Hörmander's condition (`\label{2}`) on `waveletCone ξ₀` (`\label{3}`) implies
  Pandey–Upadhyay's wavelet microlocal `H^s` regularity (`\label{1}`) at `(x₀, ξ₀)`;
* `(b)` Pandey–Upadhyay's wavelet condition (`\label{1}`) on `U × waveletCone ξ₀` implies
  Hörmander's microlocal `H^s` regularity (`Distribution.IsMicrolocallySobolevAt`) at
  `(x₀, ξ₀)`. -/
theorem waveletCone_comparison
    {ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x₀ : EuclideanSpace ℝ (Fin 2)) {ξ₀ : EuclideanSpace ℝ (Fin 2)}
    (hξ₀ : ∀ i : Fin 2, 0 < ξ₀ i) {s : ℝ} (hs : 0 ≤ s) :
    ((∃ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ),
        (∀ᶠ x in 𝓝 x₀, φ x = 1) ∧
        IntegrableOn
          (fun τ ↦ ‖MeasureTheory.angularFourierEuclidean (fun x ↦ (φ x : ℂ) * f x) τ‖ ^ 2 *
            (1 + ‖τ‖ ^ 2) ^ s)
          (waveletCone ξ₀)) →
      MemWaveletMicrolocalSobolevAt ψ f x₀ ξ₀ s) ∧
    ((∃ U ∈ 𝓝 x₀,
        IntegrableOn
          (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            ‖waveletTransform ψ f p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s *
              |∏ i : Fin 2, p.2 i|⁻¹)
          (U ×ˢ waveletCone ξ₀)) →
      (Distribution.ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
        (f : EuclideanSpace ℝ (Fin 2) → ℂ) volume ⊤).IsMicrolocallySobolevAt s x₀ ξ₀) :=
  ⟨fun ⟨_, hφ, hf⟩ ↦
      memWaveletMicrolocalSobolevAt_of_angularFourierEuclidean_cone hψ f x₀ hξ₀ hs hφ hf,
   fun ⟨_, hU, hf⟩ ↦
      isMicrolocallySobolevAt_ofFun_of_waveletTransform_cone hψ f x₀ hξ₀ hs hU hf⟩

/-- **Positive intended-domain witness.** Every Schwartz function `g ∈ 𝓢(ℝ², ℂ)` belongs to the
Pandey–Upadhyay wavelet microlocal Sobolev space `H^s` at every `(x₀, ξ₀) ∈ ℝ² × (ℝ_{>0})²` and
every `s ≥ 0`. -/
theorem schwartz_memWaveletMicrolocalSobolevAt
    {ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (x₀ : EuclideanSpace ℝ (Fin 2)) {ξ₀ : EuclideanSpace ℝ (Fin 2)}
    (hξ₀ : ∀ i : Fin 2, 0 < ξ₀ i) {s : ℝ} (hs : 0 ≤ s) :
    MemWaveletMicrolocalSobolevAt ψ (g.toLp 2) x₀ ξ₀ s := by
  let f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := g.toLp 2
  obtain ⟨φ₀, _, hφ₀1, _⟩ := MeasureTheory.exists_contDiff_cutoff_ball x₀ 1 one_pos
  have hnhds₀ : ∀ᶠ x in 𝓝 x₀, φ₀ x = 1 :=
    eventually_of_mem (Metric.ball_mem_nhds x₀ (by norm_num)) hφ₀1
  let Φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    (φ₀.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp φ₀.contDiff)
  let η : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin 2)) ℂ
      (SchwartzMap.smulLeftCLM ℂ (Φ : EuclideanSpace ℝ (Fin 2) → ℂ) g)
  have hη_int : Integrable (fun τ : EuclideanSpace ℝ (Fin 2) ↦ ‖η τ‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s) := by
    have haesm : AEStronglyMeasurable
        (fun τ : EuclideanSpace ℝ (Fin 2) ↦ ‖η τ‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s) := by
      have hc : Continuous (fun τ : EuclideanSpace ℝ (Fin 2) ↦ ‖η τ‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s) :=
        (η.continuous.norm.pow 2).mul
          ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun τ ↦
            Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖τ‖ ^ 2)))
      exact hc.aestronglyMeasurable
    refine ((η.integrable_one_add_norm_sq_rpow_mul_norm s).const_mul
      (SchwartzMap.seminorm ℝ 0 0 η)).mono' haesm (.of_forall fun τ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h0 : ‖η τ‖ ≤ SchwartzMap.seminorm ℝ 0 0 η := by
      simpa using η.le_seminorm ℝ 0 0 τ
    calc ‖η τ‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s
        = ‖η τ‖ * ((1 + ‖τ‖ ^ 2) ^ s * ‖η τ‖) := by ring
      _ ≤ SchwartzMap.seminorm ℝ 0 0 η * ((1 + ‖τ‖ ^ 2) ^ s * ‖η τ‖) := by gcongr
  have hfa_eq : ∀ τ,
      MeasureTheory.angularFourierEuclidean (fun x ↦ (φ₀ x : ℂ) * f x) τ = η τ := fun τ ↦ by
    have hae_mul : (fun x ↦ (φ₀ x : ℂ) * f x) =ᵐ[volume] fun x ↦ (φ₀ x : ℂ) * g x := by
      filter_upwards [g.coeFn_toLp 2 volume] with x hx
      rw [hx]
    rw [MeasureTheory.angularFourierEuclidean_congr_ae hae_mul]
    have hη_fn : (η : EuclideanSpace ℝ (Fin 2) → ℂ) =
        MeasureTheory.angularFourierEuclidean (fun x ↦ (φ₀ x : ℂ) * g x) := by
      dsimp only [η]
      rw [MeasureTheory.angularFourierEuclidean_schwartz_eq]
      congr 1
      ext x
      rw [SchwartzMap.smulLeftCLM_apply_apply Φ.hasTemperateGrowth, smul_eq_mul]
      rfl
    exact (congr_fun hη_fn τ).symm
  have hint_cone : IntegrableOn
      (fun τ ↦ ‖MeasureTheory.angularFourierEuclidean (fun x ↦ (φ₀ x : ℂ) * f x) τ‖ ^ 2 *
        (1 + ‖τ‖ ^ 2) ^ s)
      (waveletCone ξ₀) := by
    refine hη_int.integrableOn.congr_fun (fun τ _ ↦ ?_) (isOpen_waveletCone ξ₀).measurableSet
    dsimp only
    rw [hfa_eq τ]
  exact memWaveletMicrolocalSobolevAt_of_angularFourierEuclidean_cone
    hψ f x₀ hξ₀ hs hnhds₀ hint_cone

/-- **Corner-singularity sharpness witness on `[0, 1]²`.**
For any admissible box-supported Schwartz wavelet `ψ` and any neighborhood `U` of `0 ∈ ℝ²`, the
weighted wavelet integral of the indicator function of `[0, 1]²` with Sobolev exponent `s = 1`
diverges on `U × waveletCone (1, 1)`. -/
theorem not_integrableOn_waveletTransform_indicator_box
    {ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 2))) :
    ¬ IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖waveletTransform ψ (Set.indicator MeasureTheory.unitBoxTwo (fun _ ↦ (1 : ℂ)))
            p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ (1 : ℝ) * |∏ i : Fin 2, p.2 i|⁻¹)
      (U ×ˢ waveletCone (WithLp.toLp 2 ![1, 1])) := by
  intro hint
  let boxInd : EuclideanSpace ℝ (Fin 2) → ℂ :=
    Set.indicator MeasureTheory.unitBoxTwo (fun _ ↦ (1 : ℂ))
  have hB_closed : IsClosed MeasureTheory.unitBoxTwo := by
    rw [MeasureTheory.unitBoxTwo_def]
    exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage (PiLp.continuous_ofLp 2 _)
  have hB_bdd : Bornology.IsBounded MeasureTheory.unitBoxTwo := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2, fun x hx ↦ ?_⟩
    rw [MeasureTheory.unitBoxTwo_def] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := hx 0 (Set.mem_univ 0)
    have hx1 : x 1 ∈ Set.Icc (0 : ℝ) 1 := hx 1 (Set.mem_univ 1)
    have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp
    have hle : ‖x‖ ^ 2 ≤ 2 ^ 2 := by nlinarith [hx0.1, hx0.2, hx1.1, hx1.2]
    nlinarith [norm_nonneg x]
  have hB_comp : IsCompact MeasureTheory.unitBoxTwo :=
    Metric.isCompact_of_isClosed_isBounded hB_closed hB_bdd
  have hbox_mem : MemLp boxInd 2 :=
    memLp_indicator_const 2 hB_closed.measurableSet.nullMeasurableSet 1
      (Or.inr hB_comp.measure_lt_top.ne)
  let f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := hbox_mem.toLp boxInd
  have hξ₀_pos : ∀ i : Fin 2, 0 < (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) i := by
    intro i; fin_cases i <;> simp
  have hint_f : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖waveletTransform ψ f p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ (1 : ℝ) *
          |∏ i : Fin 2, p.2 i|⁻¹)
      (U ×ˢ waveletCone (WithLp.toLp 2 ![1, 1])) := by
    refine hint.congr_fun_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [waveletTransform_congr_ae ψ hbox_mem.coeFn_toLp.symm p.1 p.2]
  have hmem_f :=
    isMicrolocallySobolevAt_ofFun_of_waveletTransform_cone hψ f 0 hξ₀_pos zero_le_one hU hint_f
  have hmem_box :=
    (Distribution.isMicrolocallySobolevAt_ofFun_congr_ae
      ((Lp.memLp f).locallyIntegrable one_le_two) hbox_mem.coeFn_toLp
      0 (WithLp.toLp 2 ![1, 1]) 1).1 hmem_f
  exact Distribution.not_isMicrolocallySobolevAt_ofFun_indicator_box hmem_box

end Papers.arxiv_2502_14832

