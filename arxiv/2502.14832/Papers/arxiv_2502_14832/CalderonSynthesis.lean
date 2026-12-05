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

public import Papers.arxiv_2502_14832.CalderonSlice
public import PaperLib.Analysis.Sobolev.Microlocal.AngularFourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Papers.arxiv_2502_14832.WaveletInversion
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Frequency-Side Calderón `L²` Wavelet Synthesis and Global `H^s` Sobolev Bound

Formalizes the Calderón `L²` wavelet synthesis operator `calderonSynth` reconstructing `f ∈ L²(ℝⁿ)`
from its Pandey–Upadhyay wavelet transform (`\label{30}`, `\label{4}`), its additivity, its global
`H^s` Sobolev synthesis inequality (`\label{4}`–`\label{5}`), and frequency-cone vanishing off
`waveletCone ξ₀` (`arXiv:2502.14832v1`).

## Main declarations

* `Papers.«arxiv-2502.14832».calderonFreq`,
  `Papers.«arxiv-2502.14832».integrable_weighted_calderonFreq`,
  `Papers.«arxiv-2502.14832».calderonFreq_memLp`:
  frequency-side Calderón synthesis integral and weighted `H^s` integrability (`\label{4}`,
  `\label{5}`).
* `Papers.«arxiv-2502.14832».calderonSynth`,
  `Papers.«arxiv-2502.14832».unnormalizedFourierLp_calderonSynth_ae`,
  `Papers.«arxiv-2502.14832».calderonSynth_add`,
  `Papers.«arxiv-2502.14832».calderonSynth_waveletTransform`:
  `L²(ℝⁿ)` Calderón synthesis operator, additivity, and exact wavelet reconstruction (`\label{30}`).
* `Papers.«arxiv-2502.14832».integrable_weighted_unnormalizedFourierLp_calderonSynth`:
  global `H^s` Sobolev bound for `calderonSynth`.
* `Papers.«arxiv-2502.14832».unnormalizedFourierLp_calderonSynth_ae_zero_of_compl`:
  almost-everywhere vanishing of `unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ
  (calderonSynth hψ hh)` on `innerWaveletCone ξ₀` when `h` vanishes on `ℝ² × waveletCone ξ₀`.

## Source correspondence

* `CA_Lee_Moritoh.tex`:
  * Section 1 (`175–193`, `\label{30}`) and Section 2 (`384–473`, `\label{4}`, `\label{5}`).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Real
  RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2502_14832

private theorem nonZeroSet_measurable2 (n : ℕ) :
    MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0} := by
  have hs : {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0} =
      ⋂ i : Fin n, {ξ : EuclideanSpace ℝ (Fin n) | ξ i ≠ 0} := by ext; simp
  rw [hs]
  exact (isOpen_iInter_of_finite fun i ↦
    isOpen_ne_fun (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)
      continuous_const).measurableSet

private theorem nonZeroSet_ae2 (n : ℕ) :
    ∀ᵐ τ : EuclideanSpace ℝ (Fin n), ∀ i : Fin n, τ i ≠ 0 := by
  rw [eventually_all]
  intro i
  have hsub : {τ : EuclideanSpace ℝ (Fin n) | τ i = 0} =
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).ker :
        Set (EuclideanSpace ℝ (Fin n))) := by
    ext τ
    simp [LinearMap.mem_ker]
  have hker_ne : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).ker ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).ker := by
      rw [htop]
      trivial
    simp [LinearMap.mem_ker] at hmem
  have hnull : volume {τ : EuclideanSpace ℝ (Fin n) | τ i ≠ 0}ᶜ = 0 := by
    have hc : {τ : EuclideanSpace ℝ (Fin n) | τ i ≠ 0}ᶜ =
        {τ : EuclideanSpace ℝ (Fin n) | τ i = 0} := by ext; simp
    rw [hc, hsub]
    exact Measure.addHaar_submodule volume _ hker_ne
  exact mem_ae_iff.2 hnull

private theorem measurable_coordDiv_prod2 (n : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 fun i : Fin n ↦ (p.1 i)⁻¹ * p.2 i) :=
  (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).measurable.comp
    (Measurable.of_eval fun i ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp measurable_fst).inv.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp measurable_snd))

private theorem continuous_angularFourierEuclidean_schwartz2 {n : ℕ}
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Continuous (MeasureTheory.angularFourierEuclidean ψ) := by
  rw [← MeasureTheory.angularFourierEuclidean_schwartz_eq ψ]
  exact (SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin n)) ℂ ψ).continuous

/-- Frequency-side Calderón synthesis integral
`C_ψ⁻¹ ∫_{ξ ∈ (ℝ \ {0})ⁿ} (h · ξ)^(τ) * ψ^(ξ⁻¹ τ) * |∏ᵢ ξᵢ|⁻¹ dξ`. -/
@[expose] def calderonFreq {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : IsCalderonIntegrable h) (τ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((admissibilityConst ψ : ℝ) : ℂ)⁻¹ *
    ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0},
      calderonSliceFourier hh ξ τ *
        MeasureTheory.angularFourierEuclidean ψ (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) *
        ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ)

/-- Definitional equation for `calderonFreq`. -/
theorem calderonFreq_def {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : IsCalderonIntegrable h) (τ : EuclideanSpace ℝ (Fin n)) :
    calderonFreq ψ hh τ =
      ((admissibilityConst ψ : ℝ) : ℂ)⁻¹ *
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0},
          calderonSliceFourier hh ξ τ *
            MeasureTheory.angularFourierEuclidean ψ
              (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) *
            ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ) := rfl

/-- Weighted `H^s` frequency integrability for `calderonFreq`: if `h` is Calderón-integrable,
vanishes outside `ℝⁿ × Γ`, and satisfies
`∬_{ℝⁿ × (Γ ∩ (ℝ \ {0})ⁿ)} ‖h(x, ξ)‖^2 (1 + ‖ξ‖^2)^s |∏ᵢ ξᵢ|⁻¹ dx dξ < ∞`, then
`‖calderonFreq ψ hh τ‖^2 * (1 + ‖τ‖^2)^s` is integrable on `ℝⁿ` (`CA_Lee_Moritoh.tex:410–473`). -/
theorem integrable_weighted_calderonFreq {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : IsCalderonIntegrable h)
    {s : ℝ} (hs : 0 ≤ s)
    {Γ : Set (EuclideanSpace ℝ (Fin n))} (hΓ_meas : MeasurableSet Γ)
    (h_supp : ∀ x : EuclideanSpace ℝ (Fin n), ∀ ξ ∉ Γ, h x ξ = 0)
    (hh_s : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖h p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s * |∏ i : Fin n, p.2 i|⁻¹)
      (Set.univ ×ˢ (Γ ∩ {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0}))) :
    Integrable (fun τ : EuclideanSpace ℝ (Fin n) ↦
      ‖calderonFreq ψ hh τ‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ∀ i : Fin n, ξ i ≠ 0}
  have hS_meas : MeasurableSet S := nonZeroSet_measurable2 n
  have hm_prod : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ |∏ i : Fin n, ξ i|⁻¹) :=
    (by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ∏ i : Fin n, ξ i).abs.measurable.inv
  have hcf_meas : Measurable (calderonFreq ψ hh) := by
    let K_int : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℂ := fun q ↦
      calderonSliceFourier hh q.2 q.1 *
        MeasureTheory.angularFourierEuclidean ψ (WithLp.toLp 2 fun i : Fin n ↦ (q.2 i)⁻¹ * q.1 i) *
        ((|∏ i : Fin n, q.2 i|⁻¹ : ℝ) : ℂ)
    have hK_meas : Measurable K_int := by
      have h1 : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          calderonSliceFourier hh q.2 q.1) :=
        (measurable_calderonSliceFourier hh).comp measurable_swap
      have h2 : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin n ↦ (q.2 i)⁻¹ * q.1 i)) :=
        (continuous_angularFourierEuclidean_schwartz2 ψ).measurable.comp
          ((measurable_coordDiv_prod2 n).comp measurable_swap)
      have h3 : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ((|∏ i : Fin n, q.2 i|⁻¹ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (hm_prod.comp measurable_snd)
      exact (h1.mul h2).mul h3
    exact measurable_const.mul
      (hK_meas.stronglyMeasurable.integral_prod_right' (ν := volume.restrict S) |>.measurable)
  have haesm_out : AEStronglyMeasurable
      (fun τ : EuclideanSpace ℝ (Fin n) ↦ ‖calderonFreq ψ hh τ‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s)
      volume := by
    have hw : Continuous fun τ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖τ‖ ^ 2) ^ s :=
      (continuous_const.add (continuous_norm.pow 2)).rpow_const
        fun τ ↦ Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖τ‖ ^ 2))
    exact ((hcf_meas.norm.pow_const 2).mul hw.measurable).aestronglyMeasurable
  refine ⟨haesm_out, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)]
  have hzero_swap : ∀ᵐ τ : EuclideanSpace ℝ (Fin n), ∀ᵐ ξ ∂volume.restrict S,
      ξ ∉ Γ → calderonSliceFourier hh ξ τ = 0 := by
    have hzero_xi : ∀ᵐ ξ ∂volume.restrict S, ∀ᵐ τ : EuclideanSpace ℝ (Fin n),
        ξ ∉ Γ → calderonSliceFourier hh ξ τ = 0 := by
      filter_upwards [ae_restrict_mem hS_meas, calderonSliceFourier_ae_eq hh] with ξ hξ h_ae
      by_cases hξΓ : ξ ∈ Γ
      · exact .of_forall fun _ hnot ↦ absurd hξΓ hnot
      · have hsl0 : calderonSliceLp hh hξ = 0 := by
          apply Lp.ext
          filter_upwards [(hh.2.1 ξ hξ).coeFn_toLp, Lp.coeFn_zero ℂ 2 volume] with x hx hz
          rw [calderonSliceLp_def, hx, hz, Pi.zero_apply, h_supp x ξ hξΓ]
        filter_upwards [h_ae hξ, Lp.coeFn_zero ℂ 2 volume] with τ hτ hz
        intro _
        rw [hτ, hsl0, map_zero, hz, Pi.zero_apply]
    have hm_zero_set : MeasurableSet
        {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          q.1 ∉ Γ → calderonSliceFourier hh q.1 q.2 = 0} := by
      have heq_set : {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          q.1 ∉ Γ → calderonSliceFourier hh q.1 q.2 = 0} =
          (Γ ×ˢ Set.univ) ∪ (Function.uncurry (calderonSliceFourier hh) ⁻¹' {0}) := by
        ext ⟨ξ, τ⟩
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true,
          Set.mem_preimage, Set.mem_singleton_iff, Function.uncurry_apply_pair]
        tauto
      rw [heq_set]
      exact (hΓ_meas.prod MeasurableSet.univ).union
        ((measurable_calderonSliceFourier hh) (measurableSet_singleton 0))
    have hprod_zero : ∀ᵐ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
        ∂(volume.restrict S).prod volume,
        q.1 ∉ Γ → calderonSliceFourier hh q.1 q.2 = 0 :=
      (Measure.ae_prod_iff_ae_ae hm_zero_set).2 hzero_xi
    exact Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae hprod_zero)
  have hCψ_pos : 0 < admissibilityConst ψ := hψ.admissibilityConst_pos
  have hpt_ae : ∀ᵐ τ : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (‖calderonFreq ψ hh τ‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s) ≤
        ENNReal.ofReal ((4 : ℝ) ^ s * (admissibilityConst ψ)⁻¹) *
          ∫⁻ ξ in Γ ∩ S,
            ENNReal.ofReal (‖calderonSliceFourier hh ξ τ‖ ^ 2 *
              (1 + ‖ξ‖ ^ 2) ^ s * |∏ i : Fin n, ξ i|⁻¹) := by
    filter_upwards [nonZeroSet_ae2 n, hzero_swap] with τ hτ hξ_zero
    let μΓS : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Γ ∩ S)
    let fA : EuclideanSpace ℝ (Fin n) → ENNReal := fun ξ ↦
      ENNReal.ofReal (‖calderonSliceFourier hh ξ τ‖ * (1 + ‖ξ‖ ^ 2) ^ (s / 2) *
        Real.sqrt (|∏ i : Fin n, ξ i|⁻¹))
    let fB : EuclideanSpace ℝ (Fin n) → ENNReal := fun ξ ↦
      ENNReal.ofReal (‖MeasureTheory.angularFourierEuclidean ψ
          (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ *
        ((1 + ‖τ‖ ^ 2) / (1 + ‖ξ‖ ^ 2)) ^ (s / 2) *
        Real.sqrt (|∏ i : Fin n, ξ i|⁻¹))
    have hfA_meas : Measurable fA := by
      have h1 : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦ calderonSliceFourier hh ξ τ :=
        (measurable_calderonSliceFourier hh).comp (measurable_id.prodMk measurable_const)
      have h2 : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) :=
        (continuous_const.add (continuous_norm.pow 2)).rpow_const
          fun ξ ↦ Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖ξ‖ ^ 2))
      exact ((h1.norm.mul h2.measurable).mul hm_prod.sqrt).ennreal_ofReal
    have hfB_meas : Measurable fB := by
      have h1 : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
          MeasureTheory.angularFourierEuclidean ψ (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) :=
        (continuous_angularFourierEuclidean_schwartz2 ψ).measurable.comp
          ((measurable_coordDiv_prod2 n).comp (measurable_id.prodMk measurable_const))
      have h2 : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((1 + ‖τ‖ ^ 2) / (1 + ‖ξ‖ ^ 2)) ^ (s / 2) :=
        (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
          fun ξ ↦ ne_of_gt (by positivity : 0 < 1 + ‖ξ‖ ^ 2)).rpow_const
          fun ξ ↦ Or.inl (ne_of_gt (by positivity : 0 < (1 + ‖τ‖ ^ 2) / (1 + ‖ξ‖ ^ 2)))
      exact ((h1.norm.mul h2.measurable).mul hm_prod.sqrt).ennreal_ofReal
    have hint_enorm : ‖∫ ξ in S, calderonSliceFourier hh ξ τ *
          MeasureTheory.angularFourierEuclidean ψ (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) *
          ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ)‖ₑ *
          ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2)) ≤
        ∫⁻ ξ, (fA * fB) ξ ∂μΓS := by
      have hle1 := eNorm_integral_le_lintegral_eNorm (μ := volume.restrict S)
        (fun ξ ↦ calderonSliceFourier hh ξ τ *
          MeasureTheory.angularFourierEuclidean ψ (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) *
          ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ))
      have hmul1 : ‖∫ ξ in S, calderonSliceFourier hh ξ τ *
            MeasureTheory.angularFourierEuclidean ψ
              (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) *
            ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ)‖ₑ *
            ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2)) ≤
          ∫⁻ ξ in S, ‖calderonSliceFourier hh ξ τ *
              MeasureTheory.angularFourierEuclidean ψ
                (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) *
              ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ)‖ₑ *
            ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2)) := by
        calc _ ≤ (∫⁻ ξ in S, ‖calderonSliceFourier hh ξ τ *
              MeasureTheory.angularFourierEuclidean ψ
                (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) *
              ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ)‖ₑ) *
              ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2)) := by gcongr
          _ = _ := (lintegral_mul_const _ (by
              have h1 : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
                  calderonSliceFourier hh ξ τ :=
                (measurable_calderonSliceFourier hh).comp (measurable_id.prodMk measurable_const)
              have h2 : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
                  MeasureTheory.angularFourierEuclidean ψ
                    (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) :=
                (continuous_angularFourierEuclidean_schwartz2 ψ).measurable.comp
                  ((measurable_coordDiv_prod2 n).comp (measurable_id.prodMk measurable_const))
              have h3 : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
                  ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ) :=
                Complex.continuous_ofReal.measurable.comp hm_prod
              exact ((h1.mul h2).mul h3).eNorm)).symm
      refine hmul1.trans ?_
      rw [← lintegral_indicator (hΓ_meas.inter hS_meas)]
      have hrestrict_S : ∫⁻ ξ in S, ‖calderonSliceFourier hh ξ τ *
            MeasureTheory.angularFourierEuclidean ψ
              (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) *
            ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ)‖ₑ *
            ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2)) =
          ∫⁻ ξ in S, (Γ ∩ S).indicator (fA * fB) ξ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem hS_meas, hξ_zero] with ξ hξS hzero_not
        by_cases hξΓ : ξ ∈ Γ
        · have hmem : ξ ∈ Γ ∩ S := ⟨hξΓ, hξS⟩
          rw [Set.indicator_of_mem hmem]
          dsimp only [Pi.mul_apply, fA, fB]
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            Real.div_rpow (by positivity) (by positivity)]
          have hsq_rt : Real.sqrt (|∏ i : Fin n, ξ i|⁻¹) *
              Real.sqrt (|∏ i : Fin n, ξ i|⁻¹) = |∏ i : Fin n, ξ i|⁻¹ :=
            Real.mul_self_sqrt (by positivity)
          have hrpow_pos : (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≠ 0 := ne_of_gt (by positivity)
          calc ‖calderonSliceFourier hh ξ τ‖ *
                ‖MeasureTheory.angularFourierEuclidean ψ
                  (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ *
                |∏ i : Fin n, ξ i|⁻¹ * (1 + ‖τ‖ ^ 2) ^ (s / 2)
              = ‖calderonSliceFourier hh ξ τ‖ *
                ‖MeasureTheory.angularFourierEuclidean ψ
                  (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ *
                (Real.sqrt (|∏ i : Fin n, ξ i|⁻¹) * Real.sqrt (|∏ i : Fin n, ξ i|⁻¹)) *
                ((1 + ‖ξ‖ ^ 2) ^ (s / 2) *
                  ((1 + ‖τ‖ ^ 2) ^ (s / 2) / (1 + ‖ξ‖ ^ 2) ^ (s / 2))) := by
                  rw [hsq_rt, mul_div_cancel₀ _ hrpow_pos]
            _ = _ := by ring
        · have hnot_mem : ξ ∉ Γ ∩ S := fun hm ↦ hξΓ hm.1
          rw [Set.indicator_of_notMem hnot_mem, hzero_not hξΓ]
          simp
      rw [hrestrict_S]
      exact setLIntegral_le_lintegral S _
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μΓS Real.HolderConjugate.two_two
      hfA_meas.aemeasurable hfB_meas.aemeasurable
    have hfB_sq_le : (∫⁻ ξ, fB ξ ^ (2 : ℝ) ∂μΓS) ≤
        ENNReal.ofReal ((4 : ℝ) ^ s * admissibilityConst ψ) := by
      have hsub_S : μΓS ≤ volume.restrict S :=
        Measure.restrict_mono Set.inter_subset_right le_rfl
      have hle_S : (∫⁻ ξ, fB ξ ^ (2 : ℝ) ∂μΓS) ≤ ∫⁻ ξ in S, fB ξ ^ (2 : ℝ) :=
        lintegral_mono' hsub_S le_rfl
      refine hle_S.trans ?_
      have hdom_B : ∀ ξ ∈ S, fB ξ ^ (2 : ℝ) ≤
          ENNReal.ofReal ((4 : ℝ) ^ s *
            (‖MeasureTheory.angularFourierEuclidean ψ
                (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
              |∏ i : Fin n, ξ i|⁻¹)) := by
        intro ξ hξ
        dsimp only [fB]
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hbox : τ ∈ waveletFrequencyBox ξ
        · have hbr := (one_add_norm_sq_le_of_mem_waveletFrequencyBox hbox).2
          have hdiv_le : (1 + ‖τ‖ ^ 2) / (1 + ‖ξ‖ ^ 2) ≤ 4 :=
            (div_le_iff₀ (by positivity)).2 (by linarith)
          have hrpow_le : (((1 + ‖τ‖ ^ 2) / (1 + ‖ξ‖ ^ 2)) ^ (s / 2)) ^ 2 ≤ (4 : ℝ) ^ s := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
            have hexp : s / 2 * ((2 : ℕ) : ℝ) = s := by push_cast; ring
            rw [hexp]
            exact Real.rpow_le_rpow (by positivity) hdiv_le hs
          have hrt_sq : Real.sqrt (|∏ i : Fin n, ξ i|⁻¹) ^ 2 = |∏ i : Fin n, ξ i|⁻¹ :=
            Real.sq_sqrt (by positivity)
          calc (‖MeasureTheory.angularFourierEuclidean ψ
                  (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ *
                ((1 + ‖τ‖ ^ 2) / (1 + ‖ξ‖ ^ 2)) ^ (s / 2) *
                Real.sqrt (|∏ i : Fin n, ξ i|⁻¹)) ^ 2
              = (((1 + ‖τ‖ ^ 2) / (1 + ‖ξ‖ ^ 2)) ^ (s / 2)) ^ 2 *
                  (‖MeasureTheory.angularFourierEuclidean ψ
                    (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
                    Real.sqrt (|∏ i : Fin n, ξ i|⁻¹) ^ 2) := by ring
            _ ≤ (4 : ℝ) ^ s *
                  (‖MeasureTheory.angularFourierEuclidean ψ
                    (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
                    |∏ i : Fin n, ξ i|⁻¹) := by rw [hrt_sq]; gcongr
        · have hnot_cube : (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) ∉ waveletCube n := by
            intro hc
            apply hbox
            rw [mem_waveletFrequencyBox]
            intro i
            rw [mem_waveletCube] at hc
            obtain ⟨h1, h2⟩ := hc i
            rcases lt_or_gt_of_ne (hξ i) with hneg | hpos
            · exact Set.mem_uIcc.2 (Or.inr
                ⟨by have := mul_le_mul_of_nonpos_left h2 hneg.le
                    rw [mul_inv_cancel_left₀ (hξ i)] at this; linarith,
                 by have := mul_le_mul_of_nonpos_left h1 hneg.le
                    rw [mul_inv_cancel_left₀ (hξ i)] at this; linarith⟩)
            · exact Set.mem_uIcc.2 (Or.inl
                ⟨by have := mul_le_mul_of_nonneg_left h1 hpos.le
                    rw [mul_inv_cancel_left₀ (hξ i)] at this; linarith,
                 by have := mul_le_mul_of_nonneg_left h2 hpos.le
                    rw [mul_inv_cancel_left₀ (hξ i)] at this; linarith⟩)
          have hz : MeasureTheory.angularFourierEuclidean ψ
              (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) = 0 :=
            image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot_cube (hψ.1 hm))
          rw [hz]
          simp
      have hint_w :=
        (integrableOn_coordDiv_angularFourierEuclidean_wavelet hψ τ hτ).const_mul ((4 : ℝ) ^ s)
      calc (∫⁻ ξ in S, fB ξ ^ (2 : ℝ))
          ≤ ∫⁻ ξ in S, ENNReal.ofReal ((4 : ℝ) ^ s *
              (‖MeasureTheory.angularFourierEuclidean ψ
                (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
                |∏ i : Fin n, ξ i|⁻¹)) := setLIntegral_mono' hS_meas hdom_B
        _ = ENNReal.ofReal (∫ ξ in S, (4 : ℝ) ^ s *
              (‖MeasureTheory.angularFourierEuclidean ψ
                (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
                |∏ i : Fin n, ξ i|⁻¹)) :=
              (ofReal_integral_eq_lintegral_ofReal hint_w
                (.of_forall fun _ ↦ by positivity)).symm
        _ = ENNReal.ofReal ((4 : ℝ) ^ s * admissibilityConst ψ) := by
              rw [integral_const_mul,
                integral_coordDiv_angularFourierEuclidean_wavelet hψ τ hτ]
    have hfA_sq_eq : (∫⁻ ξ, fA ξ ^ (2 : ℝ) ∂μΓS) =
        ∫⁻ ξ in Γ ∩ S, ENNReal.ofReal
          (‖calderonSliceFourier hh ξ τ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s * |∏ i : Fin n, ξ i|⁻¹) := by
      refine lintegral_congr fun ξ ↦ ?_
      dsimp only [fA]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two]
      congr 1
      have hrt : Real.sqrt (|∏ i : Fin n, ξ i|⁻¹) ^ 2 = |∏ i : Fin n, ξ i|⁻¹ :=
        Real.sq_sqrt (by positivity)
      have hrp : ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ s := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      calc (‖calderonSliceFourier hh ξ τ‖ * (1 + ‖ξ‖ ^ 2) ^ (s / 2) *
              Real.sqrt (|∏ i : Fin n, ξ i|⁻¹)) ^ 2
          = ‖calderonSliceFourier hh ξ τ‖ ^ 2 * (((1 + ‖ξ‖ ^ 2) ^ (s / 2)) ^ 2) *
              (Real.sqrt (|∏ i : Fin n, ξ i|⁻¹) ^ 2) := by ring
        _ = _ := by rw [hrp, hrt]
    have hsq_both : (‖∫ ξ in S, calderonSliceFourier hh ξ τ *
            MeasureTheory.angularFourierEuclidean ψ (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) *
            ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ)‖ₑ *
          ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2))) ^ (2 : ℝ) ≤
        (∫⁻ ξ, fA ξ ^ (2 : ℝ) ∂μΓS) * ENNReal.ofReal ((4 : ℝ) ^ s * admissibilityConst ψ) := by
      have h12 := hint_enorm.trans hcs
      have hp2 := ENNReal.rpow_le_rpow h12 zero_le_two
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
        ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hp2
      have hhalf : (1 / 2 : ℝ) * 2 = 1 := by norm_num
      rw [hhalf, ENNReal.rpow_one, ENNReal.rpow_one] at hp2
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
      exact hp2.trans (mul_le_mul_right hfB_sq_le _)
    have hlhs_eq : ENNReal.ofReal (‖calderonFreq ψ hh τ‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s) =
        ENNReal.ofReal ((admissibilityConst ψ)⁻¹ ^ 2) *
          (‖∫ ξ in S, calderonSliceFourier hh ξ τ *
              MeasureTheory.angularFourierEuclidean ψ
                (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) *
              ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ)‖ₑ *
            ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2))) ^ (2 : ℝ) := by
      rw [calderonFreq_def, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hCψ_pos.le, mul_pow, mul_assoc,
        ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
        Real.rpow_two, ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 2
      symm
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [hlhs_eq]
    calc ENNReal.ofReal ((admissibilityConst ψ)⁻¹ ^ 2) *
          (‖∫ ξ in S, calderonSliceFourier hh ξ τ *
              MeasureTheory.angularFourierEuclidean ψ
                (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) *
              ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ)‖ₑ *
            ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2))) ^ (2 : ℝ)
        ≤ ENNReal.ofReal ((admissibilityConst ψ)⁻¹ ^ 2) *
            ((∫⁻ ξ, fA ξ ^ (2 : ℝ) ∂μΓS) *
              ENNReal.ofReal ((4 : ℝ) ^ s * admissibilityConst ψ)) :=
          mul_le_mul_right hsq_both _
      _ = (ENNReal.ofReal ((admissibilityConst ψ)⁻¹ ^ 2) *
            ENNReal.ofReal ((4 : ℝ) ^ s * admissibilityConst ψ)) *
            ∫⁻ ξ, fA ξ ^ (2 : ℝ) ∂μΓS := by ring
      _ = ENNReal.ofReal ((4 : ℝ) ^ s * (admissibilityConst ψ)⁻¹) *
            ∫⁻ ξ in Γ ∩ S, ENNReal.ofReal
              (‖calderonSliceFourier hh ξ τ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s * |∏ i : Fin n, ξ i|⁻¹) := by
          rw [← ENNReal.ofReal_mul (by positivity), hfA_sq_eq]
          congr 2
          have hne := hCψ_pos.ne'
          field_simp
  have htonelli : (∫⁻ τ : EuclideanSpace ℝ (Fin n),
      ∫⁻ ξ in Γ ∩ S, ENNReal.ofReal
        (‖calderonSliceFourier hh ξ τ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s * |∏ i : Fin n, ξ i|⁻¹)) < ⊤ := by
    have hm_joint : Measurable
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (‖calderonSliceFourier hh q.2 q.1‖ ^ 2 *
            (1 + ‖q.2‖ ^ 2) ^ s * |∏ i : Fin n, q.2 i|⁻¹)) := by
      have h1 : Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          calderonSliceFourier hh q.2 q.1 :=
        (measurable_calderonSliceFourier hh).comp measurable_swap
      have h2 : Continuous fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (1 + ‖q.2‖ ^ 2) ^ s :=
        (continuous_const.add (continuous_snd.norm.pow 2)).rpow_const
          fun q ↦ Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖q.2‖ ^ 2))
      exact (((h1.norm.pow_const 2).mul h2.measurable).mul
        (hm_prod.comp measurable_snd)).ennreal_ofReal
    rw [← lintegral_prod _ hm_joint.aemeasurable, lintegral_prod_symm _ hm_joint.aemeasurable]
    have hpl_slice : ∀ᵐ ξ ∂volume.restrict (Γ ∩ S),
        (∫⁻ τ, ENNReal.ofReal
          (‖calderonSliceFourier hh ξ τ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s * |∏ i : Fin n, ξ i|⁻¹)) =
        ENNReal.ofReal ((2 * Real.pi) ^ n) *
          ∫⁻ x, ENNReal.ofReal (‖h x ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s * |∏ i : Fin n, ξ i|⁻¹) := by
      filter_upwards [ae_restrict_mem (hΓ_meas.inter hS_meas),
        ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right
          (calderonSliceFourier_ae_eq hh)] with ξ hmem h_ae
      have hξ : ∀ i : Fin n, ξ i ≠ 0 := hmem.2
      let w_ξ : ℝ := (1 + ‖ξ‖ ^ 2) ^ s * |∏ i : Fin n, ξ i|⁻¹
      have hw_nn : 0 ≤ w_ξ := by dsimp only [w_ξ]; positivity
      have hfa_int : Integrable (fun τ ↦ ‖calderonSliceFourier hh ξ τ‖ ^ 2 * w_ξ) := by
        have hbase := ((Lp.memLp (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ
          (calderonSliceLp hh hξ))).integrable_norm_pow two_ne_zero).mul_const w_ξ
        refine hbase.congr ?_
        filter_upwards [h_ae hξ] with τ hτ
        dsimp only [w_ξ]
        rw [hτ]
      have hx_int : Integrable (fun x ↦ ‖h x ξ‖ ^ 2 * w_ξ) :=
        ((hh.2.1 ξ hξ).integrable_norm_pow two_ne_zero).mul_const w_ξ
      have hpl_eq : (∫ τ, ‖calderonSliceFourier hh ξ τ‖ ^ 2) =
          (2 * Real.pi) ^ n * ∫ x, ‖h x ξ‖ ^ 2 := by
        have hl : (∫ τ, ‖calderonSliceFourier hh ξ τ‖ ^ 2) =
            ∫ τ, ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ
              (calderonSliceLp hh hξ) τ‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [h_ae hξ] with τ hτ
          rw [hτ]
        have hr : (∫ x, ‖(calderonSliceLp hh hξ : EuclideanSpace ℝ (Fin n) → ℂ) x‖ ^ 2) =
            ∫ x, ‖h x ξ‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [(hh.2.1 ξ hξ).coeFn_toLp] with x hx
          rw [calderonSliceLp_def, hx]
        rw [hl, MeasureTheory.integral_norm_sq_unnormalizedFourierLp,
          finrank_euclideanSpace_fin, hr]
      have hmul_eq1 : (∫⁻ τ, ENNReal.ofReal (‖calderonSliceFourier hh ξ τ‖ ^ 2 *
          (1 + ‖ξ‖ ^ 2) ^ s * |∏ i : Fin n, ξ i|⁻¹)) =
          ∫⁻ τ, ENNReal.ofReal (‖calderonSliceFourier hh ξ τ‖ ^ 2 * w_ξ) :=
        lintegral_congr fun τ ↦ by dsimp only [w_ξ]; rw [mul_assoc]
      have hmul_eq2 : (∫⁻ x, ENNReal.ofReal (‖h x ξ‖ ^ 2 *
          (1 + ‖ξ‖ ^ 2) ^ s * |∏ i : Fin n, ξ i|⁻¹)) =
          ∫⁻ x, ENNReal.ofReal (‖h x ξ‖ ^ 2 * w_ξ) :=
        lintegral_congr fun x ↦ by dsimp only [w_ξ]; rw [mul_assoc]
      rw [hmul_eq1, hmul_eq2,
        ← ofReal_integral_eq_lintegral_ofReal hfa_int (.of_forall fun _ ↦ by positivity),
        ← ofReal_integral_eq_lintegral_ofReal hx_int (.of_forall fun _ ↦ by positivity),
        integral_mul_const, integral_mul_const, hpl_eq, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [lintegral_congr_ae hpl_slice]
    have hprod_ΓS :
        (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).restrict
          (Set.univ ×ˢ (Γ ∩ S)) =
        (volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume.restrict (Γ ∩ S)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hae_m_hs : AEMeasurable
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (‖h p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s * |∏ i : Fin n, p.2 i|⁻¹))
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume.restrict (Γ ∩ S))) := by
      rw [← hprod_ΓS]
      exact hh_s.1.aemeasurable.ennreal_ofReal
    rw [lintegral_const_mul'' _ hae_m_hs.lintegral_prod_left',
      ← lintegral_prod_symm _ hae_m_hs, ← hprod_ΓS]
    have hfin := (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)).1 hh_s.2
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have hle_tot := lintegral_mono_ae hpt_ae
  have hm_rhs : AEMeasurable (fun τ : EuclideanSpace ℝ (Fin n) ↦
      ∫⁻ ξ in Γ ∩ S, ENNReal.ofReal
        (‖calderonSliceFourier hh ξ τ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s * |∏ i : Fin n, ξ i|⁻¹)) volume := by
    have hm_j : Measurable
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (‖calderonSliceFourier hh q.2 q.1‖ ^ 2 *
            (1 + ‖q.2‖ ^ 2) ^ s * |∏ i : Fin n, q.2 i|⁻¹)) := by
      have h1 : Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          calderonSliceFourier hh q.2 q.1 :=
        (measurable_calderonSliceFourier hh).comp measurable_swap
      have h2 : Continuous fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (1 + ‖q.2‖ ^ 2) ^ s :=
        (continuous_const.add (continuous_snd.norm.pow 2)).rpow_const
          fun q ↦ Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖q.2‖ ^ 2))
      exact (((h1.norm.pow_const 2).mul h2.measurable).mul
        (hm_prod.comp measurable_snd)).ennreal_ofReal
    exact hm_j.aemeasurable.lintegral_prod_right'
  refine hle_tot.trans_lt ?_
  rw [lintegral_const_mul'' _ hm_rhs]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htonelli

/-- `calderonFreq ψ hh` belongs to `L²(ℝⁿ)` for every admissible wavelet `ψ` and
Calderón-integrable `h` (`s = 0` specialization of `integrable_weighted_calderonFreq`). -/
theorem calderonFreq_memLp {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : IsCalderonIntegrable h) :
    MemLp (calderonFreq ψ hh) 2 := by
  have hint0 := integrable_weighted_calderonFreq hψ hh le_rfl MeasurableSet.univ
    (fun _ _ hnot ↦ absurd (Set.mem_univ _) hnot)
    (by
      simp only [Set.univ_inter, Real.rpow_zero, mul_one]
      exact hh.2.2)
  simp only [Real.rpow_zero, mul_one] at hint0
  have hcf_meas : AEStronglyMeasurable (calderonFreq ψ hh) volume := by
    let S : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ∀ i : Fin n, ξ i ≠ 0}
    have hm_prod : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ |∏ i : Fin n, ξ i|⁻¹) :=
      (by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ∏ i : Fin n, ξ i).abs.measurable.inv
    let K_int : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℂ := fun q ↦
      calderonSliceFourier hh q.2 q.1 *
        MeasureTheory.angularFourierEuclidean ψ (WithLp.toLp 2 fun i : Fin n ↦ (q.2 i)⁻¹ * q.1 i) *
        ((|∏ i : Fin n, q.2 i|⁻¹ : ℝ) : ℂ)
    have hK_meas : Measurable K_int :=
      (((measurable_calderonSliceFourier hh).comp measurable_swap).mul
        ((continuous_angularFourierEuclidean_schwartz2 ψ).measurable.comp
          ((measurable_coordDiv_prod2 n).comp measurable_swap))).mul
        (Complex.continuous_ofReal.measurable.comp (hm_prod.comp measurable_snd))
    exact (measurable_const.mul
      (hK_meas.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict S) |>.measurable)).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm hcf_meas).2 hint0

/-- **Calderón `L²` wavelet synthesis operator (`\label{30}`, `\label{4}`).**
Maps any Calderón-integrable phase-space function `h` on `ℝⁿ × (ℝ \ {0})ⁿ` to the `L²(ℝⁿ)`
function whose angular Fourier transform is `calderonFreq ψ hh`. -/
@[expose] def calderonSynth {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : IsCalderonIntegrable h) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  MeasureTheory.unnormalizedFourierInvLp (EuclideanSpace ℝ (Fin n)) ℂ
    ((calderonFreq_memLp hψ hh).toLp (calderonFreq ψ hh))

/-- Definitional equation for `calderonSynth`. -/
theorem calderonSynth_def {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : IsCalderonIntegrable h) :
    calderonSynth hψ hh =
      MeasureTheory.unnormalizedFourierInvLp (EuclideanSpace ℝ (Fin n)) ℂ
        ((calderonFreq_memLp hψ hh).toLp (calderonFreq ψ hh)) := rfl

/-- Almost-everywhere angular Fourier formula for `calderonSynth`:
`unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ (calderonSynth hψ hh) =ᵐ calderonFreq ψ hh`. -/
theorem unnormalizedFourierLp_calderonSynth_ae {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : IsCalderonIntegrable h) :
    (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ (calderonSynth hψ hh) :
      EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] calderonFreq ψ hh := by
  rw [calderonSynth_def, MeasureTheory.unnormalizedFourierLp_unnormalizedFourierInvLp]
  exact (calderonFreq_memLp hψ hh).coeFn_toLp

/-- Slice-by-slice integrability of the `calderonFreq` integrand for a.e. `τ ∈ ℝⁿ`. -/
theorem integrableOn_calderonFreq_slice {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : IsCalderonIntegrable h) :
    ∀ᵐ τ : EuclideanSpace ℝ (Fin n),
      IntegrableOn
        (fun ξ ↦ calderonSliceFourier hh ξ τ *
          MeasureTheory.angularFourierEuclidean ψ (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) *
          ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ))
        {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0} := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ∀ i : Fin n, ξ i ≠ 0}
  have hS_meas : MeasurableSet S := nonZeroSet_measurable2 n
  have hm_prod : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ |∏ i : Fin n, ξ i|⁻¹) :=
    (by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ∏ i : Fin n, ξ i).abs.measurable.inv
  have hfin_slice : ∀ᵐ τ : EuclideanSpace ℝ (Fin n),
      (∫⁻ ξ in S, ENNReal.ofReal
        (‖calderonSliceFourier hh ξ τ‖ ^ 2 * |∏ i : Fin n, ξ i|⁻¹)) < ⊤ := by
    have hm_j : Measurable
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (‖calderonSliceFourier hh q.2 q.1‖ ^ 2 * |∏ i : Fin n, q.2 i|⁻¹)) :=
      ((((measurable_calderonSliceFourier hh).comp measurable_swap).norm.pow_const 2).mul
        (hm_prod.comp measurable_snd)).ennreal_ofReal
    have htot : (∫⁻ τ : EuclideanSpace ℝ (Fin n),
        ∫⁻ ξ in S, ENNReal.ofReal
          (‖calderonSliceFourier hh ξ τ‖ ^ 2 * |∏ i : Fin n, ξ i|⁻¹)) < ⊤ := by
      rw [← lintegral_prod _ hm_j.aemeasurable, lintegral_prod_symm _ hm_j.aemeasurable]
      have hpl : ∀ᵐ ξ ∂volume.restrict S,
          (∫⁻ τ, ENNReal.ofReal (‖calderonSliceFourier hh ξ τ‖ ^ 2 * |∏ i : Fin n, ξ i|⁻¹)) =
          ENNReal.ofReal ((2 * Real.pi) ^ n) *
            ∫⁻ x, ENNReal.ofReal (‖h x ξ‖ ^ 2 * |∏ i : Fin n, ξ i|⁻¹) := by
        filter_upwards [ae_restrict_mem hS_meas, calderonSliceFourier_ae_eq hh] with ξ hξ h_ae
        have hfa_i : Integrable
            (fun τ ↦ ‖calderonSliceFourier hh ξ τ‖ ^ 2 * |∏ i : Fin n, ξ i|⁻¹) := by
          refine (((Lp.memLp (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ
            (calderonSliceLp hh hξ))).integrable_norm_pow two_ne_zero).mul_const
            (|∏ i : Fin n, ξ i|⁻¹)).congr ?_
          filter_upwards [h_ae hξ] with τ hτ
          rw [hτ]
        have hx_i := ((hh.2.1 ξ hξ).integrable_norm_pow two_ne_zero).mul_const
          (|∏ i : Fin n, ξ i|⁻¹)
        have hpl_eq : (∫ τ, ‖calderonSliceFourier hh ξ τ‖ ^ 2) =
            (2 * Real.pi) ^ n * ∫ x, ‖h x ξ‖ ^ 2 := by
          have hl : (∫ τ, ‖calderonSliceFourier hh ξ τ‖ ^ 2) =
              ∫ τ, ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ
                (calderonSliceLp hh hξ) τ‖ ^ 2 := by
            refine integral_congr_ae ?_
            filter_upwards [h_ae hξ] with τ hτ
            rw [hτ]
          have hr : (∫ x, ‖(calderonSliceLp hh hξ : EuclideanSpace ℝ (Fin n) → ℂ) x‖ ^ 2) =
              ∫ x, ‖h x ξ‖ ^ 2 := by
            refine integral_congr_ae ?_
            filter_upwards [(hh.2.1 ξ hξ).coeFn_toLp] with x hx
            rw [calderonSliceLp_def, hx]
          rw [hl, MeasureTheory.integral_norm_sq_unnormalizedFourierLp,
            finrank_euclideanSpace_fin, hr]
        rw [← ofReal_integral_eq_lintegral_ofReal hfa_i (.of_forall fun _ ↦ by positivity),
          ← ofReal_integral_eq_lintegral_ofReal hx_i (.of_forall fun _ ↦ by positivity),
          integral_mul_const, integral_mul_const, hpl_eq, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [lintegral_congr_ae hpl]
      have hprod_eq :
          (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).restrict
            (Set.univ ×ˢ S) =
          (volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume.restrict S) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      have hae_m : AEMeasurable
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            ENNReal.ofReal (‖h p.1 p.2‖ ^ 2 * |∏ i : Fin n, p.2 i|⁻¹))
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume.restrict S)) := by
        rw [← hprod_eq]
        exact hh.2.2.1.aemeasurable.ennreal_ofReal
      rw [lintegral_const_mul'' _ hae_m.lintegral_prod_left',
        ← lintegral_prod_symm _ hae_m, ← hprod_eq]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)).1 hh.2.2.2)
    exact ae_lt_top hm_j.lintegral_prod_right' htot.ne
  filter_upwards [nonZeroSet_ae2 n, hfin_slice] with τ hτ hfin
  have haesm_sl : AEStronglyMeasurable
      (fun ξ ↦ calderonSliceFourier hh ξ τ *
        MeasureTheory.angularFourierEuclidean ψ (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) *
        ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ)) (volume.restrict S) := by
    have h1 : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦ calderonSliceFourier hh ξ τ :=
      (measurable_calderonSliceFourier hh).comp (measurable_id.prodMk measurable_const)
    have h2 : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
        MeasureTheory.angularFourierEuclidean ψ (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) :=
      (continuous_angularFourierEuclidean_schwartz2 ψ).measurable.comp
        ((measurable_coordDiv_prod2 n).comp (measurable_id.prodMk measurable_const))
    have h3 : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp hm_prod
    exact ((h1.mul h2).mul h3).aestronglyMeasurable
  refine ⟨haesm_sl, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hle_amgm : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal ‖calderonSliceFourier hh ξ τ *
          MeasureTheory.angularFourierEuclidean ψ (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) *
          ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ)‖ ≤
        ENNReal.ofReal (‖calderonSliceFourier hh ξ τ‖ ^ 2 * |∏ i : Fin n, ξ i|⁻¹) +
          ENNReal.ofReal (‖MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 * |∏ i : Fin n, ξ i|⁻¹) := by
    intro ξ
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2ab := two_mul_le_add_sq ‖calderonSliceFourier hh ξ τ‖
      ‖MeasureTheory.angularFourierEuclidean ψ (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖
    have hw_nn : 0 ≤ |∏ i : Fin n, ξ i|⁻¹ := by positivity
    nlinarith
  refine (lintegral_mono hle_amgm).trans_lt ?_
  have hm1 : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (‖calderonSliceFourier hh ξ τ‖ ^ 2 * |∏ i : Fin n, ξ i|⁻¹) :=
    ((((measurable_calderonSliceFourier hh).comp
      (measurable_id.prodMk measurable_const)).norm.pow_const 2).mul hm_prod).ennreal_ofReal
  rw [lintegral_add_left hm1]
  have h2_fin : (∫⁻ ξ in S, ENNReal.ofReal
      (‖MeasureTheory.angularFourierEuclidean ψ (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
        |∏ i : Fin n, ξ i|⁻¹)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)).1
      (integrableOn_coordDiv_angularFourierEuclidean_wavelet hψ τ hτ).2
  exact ENNReal.add_lt_top.2 ⟨hfin, h2_fin⟩

/-- Additivity of `calderonSynth` in `Lp ℂ 2 volume`. -/
theorem calderonSynth_add {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    {h₁ h₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hh₁ : IsCalderonIntegrable h₁) (hh₂ : IsCalderonIntegrable h₂) :
    calderonSynth hψ (hh₁.add hh₂) = calderonSynth hψ hh₁ + calderonSynth hψ hh₂ := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ∀ i : Fin n, ξ i ≠ 0}
  have hS_meas : MeasurableSet S := nonZeroSet_measurable2 n
  have hfreq_ae : calderonFreq ψ (hh₁.add hh₂) =ᵐ[volume]
      fun τ ↦ calderonFreq ψ hh₁ τ + calderonFreq ψ hh₂ τ := by
    have hsum_xi : ∀ᵐ ξ ∂volume.restrict S, ∀ᵐ τ : EuclideanSpace ℝ (Fin n),
        calderonSliceFourier (hh₁.add hh₂) ξ τ =
          calderonSliceFourier hh₁ ξ τ + calderonSliceFourier hh₂ ξ τ := by
      filter_upwards [ae_restrict_mem hS_meas, calderonSliceFourier_ae_eq (hh₁.add hh₂),
        calderonSliceFourier_ae_eq hh₁, calderonSliceFourier_ae_eq hh₂] with ξ hξ hae hae1 hae2
      have hsl_eq : calderonSliceLp (hh₁.add hh₂) hξ =
          calderonSliceLp hh₁ hξ + calderonSliceLp hh₂ hξ := by
        apply Lp.ext
        filter_upwards [((hh₁.add hh₂).2.1 ξ hξ).coeFn_toLp,
          Lp.coeFn_add (calderonSliceLp hh₁ hξ) (calderonSliceLp hh₂ hξ),
          (hh₁.2.1 ξ hξ).coeFn_toLp, (hh₂.2.1 ξ hξ).coeFn_toLp] with x hx hadd hx1 hx2
        rw [calderonSliceLp_def, hx, hadd, Pi.add_apply, calderonSliceLp_def, hx1,
          calderonSliceLp_def, hx2]
      have hmap_add :
          MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ
              (calderonSliceLp (hh₁.add hh₂) hξ) =
            MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ
                (calderonSliceLp hh₁ hξ) +
              MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ
                (calderonSliceLp hh₂ hξ) := by
        rw [hsl_eq, map_add]
      filter_upwards [hae hξ, hae1 hξ, hae2 hξ,
        Lp.coeFn_add
          (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ
            (calderonSliceLp hh₁ hξ))
          (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ
            (calderonSliceLp hh₂ hξ))] with τ hτ hτ1 hτ2 hadd
      rw [hτ, hmap_add, hadd, Pi.add_apply, hτ1, hτ2]
    have hm_eq_set : MeasurableSet
        {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          calderonSliceFourier (hh₁.add hh₂) q.1 q.2 =
            calderonSliceFourier hh₁ q.1 q.2 + calderonSliceFourier hh₂ q.1 q.2} :=
      measurableSet_eq_fun (measurable_calderonSliceFourier (hh₁.add hh₂))
        ((measurable_calderonSliceFourier hh₁).add (measurable_calderonSliceFourier hh₂))
    have hprod_eq_s : ∀ᵐ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
        ∂(volume.restrict S).prod volume,
        calderonSliceFourier (hh₁.add hh₂) q.1 q.2 =
          calderonSliceFourier hh₁ q.1 q.2 + calderonSliceFourier hh₂ q.1 q.2 :=
      (Measure.ae_prod_iff_ae_ae hm_eq_set).2 hsum_xi
    have hswap_eq : ∀ᵐ τ : EuclideanSpace ℝ (Fin n), ∀ᵐ ξ ∂volume.restrict S,
        calderonSliceFourier (hh₁.add hh₂) ξ τ =
          calderonSliceFourier hh₁ ξ τ + calderonSliceFourier hh₂ ξ τ :=
      Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae hprod_eq_s)
    filter_upwards [hswap_eq, integrableOn_calderonFreq_slice hψ hh₁,
      integrableOn_calderonFreq_slice hψ hh₂] with τ hξ_eq hi1 hi2
    rw [calderonFreq_def, calderonFreq_def, calderonFreq_def, ← mul_add, ← integral_add hi1 hi2]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hξ_eq] with ξ hξ
    rw [hξ, add_mul, add_mul]
  have htoLp_eq : (calderonFreq_memLp hψ (hh₁.add hh₂)).toLp (calderonFreq ψ (hh₁.add hh₂)) =
      (calderonFreq_memLp hψ hh₁).toLp (calderonFreq ψ hh₁) +
        (calderonFreq_memLp hψ hh₂).toLp (calderonFreq ψ hh₂) := by
    apply Lp.ext
    filter_upwards [(calderonFreq_memLp hψ (hh₁.add hh₂)).coeFn_toLp,
      Lp.coeFn_add ((calderonFreq_memLp hψ hh₁).toLp (calderonFreq ψ hh₁))
        ((calderonFreq_memLp hψ hh₂).toLp (calderonFreq ψ hh₂)),
      (calderonFreq_memLp hψ hh₁).coeFn_toLp,
      (calderonFreq_memLp hψ hh₂).coeFn_toLp, hfreq_ae] with τ h0 hadd h1 h2 hf
    rw [h0, hf, hadd, Pi.add_apply, h1, h2]
  rw [calderonSynth_def, calderonSynth_def, calderonSynth_def, htoLp_eq, map_add]

/-- **`L²(ℝⁿ)` Calderón wavelet reconstruction (`\label{30}`).**
For every `f ∈ L²(ℝⁿ)`, `calderonSynth` applied to `waveletTransform ψ f` reconstructs `f`
exactly in `Lp ℂ 2 volume`. -/
theorem calderonSynth_waveletTransform {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    calderonSynth hψ (isCalderonIntegrable_waveletTransform hψ f) = f := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ∀ i : Fin n, ξ i ≠ 0}
  have hS_meas : MeasurableSet S := nonZeroSet_measurable2 n
  let hh := isCalderonIntegrable_waveletTransform hψ f
  have hfa_aesm : AEStronglyMeasurable
      (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f) volume :=
    Lp.aestronglyMeasurable (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f)
  let G_target : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ := fun ξ τ ↦
    hfa_aesm.mk _ τ *
      star (MeasureTheory.angularFourierEuclidean ψ (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i))
  have hG_meas : Measurable (Function.uncurry G_target) := by
    have h1 : Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        hfa_aesm.mk _ q.2 :=
      hfa_aesm.stronglyMeasurable_mk.measurable.comp measurable_snd
    have h2 : Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        star (MeasureTheory.angularFourierEuclidean ψ
          (WithLp.toLp 2 fun i : Fin n ↦ (q.1 i)⁻¹ * q.2 i)) :=
      Complex.continuous_conj.measurable.comp
        ((continuous_angularFourierEuclidean_schwartz2 ψ).measurable.comp
          (measurable_coordDiv_prod2 n))
    exact h1.mul h2
  have hxi_ae : ∀ᵐ ξ ∂volume.restrict S, ∀ᵐ τ : EuclideanSpace ℝ (Fin n),
      calderonSliceFourier hh ξ τ = G_target ξ τ := by
    filter_upwards [ae_restrict_mem hS_meas, calderonSliceFourier_ae_eq hh] with ξ hξ hae
    filter_upwards [hae hξ, unnormalizedFourierLp_waveletTransform_ae ψ f hξ,
      hfa_aesm.ae_eq_mk] with τ h1 h2 hmk
    rw [h1]
    change ⇑(MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ
      ((waveletTransform_memLp ψ (Lp.memLp f) hξ).toLp (fun x ↦ waveletTransform ψ f x ξ))) τ =
      G_target ξ τ
    rw [h2]
    dsimp only [G_target]
    rw [← hmk]
  have hm_eq_s : MeasurableSet
      {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        calderonSliceFourier hh q.1 q.2 = G_target q.1 q.2} :=
    measurableSet_eq_fun (measurable_calderonSliceFourier hh) hG_meas
  have hprod_s := (Measure.ae_prod_iff_ae_ae hm_eq_s).2 hxi_ae
  have hswap_s : ∀ᵐ τ : EuclideanSpace ℝ (Fin n), ∀ᵐ ξ ∂volume.restrict S,
      calderonSliceFourier hh ξ τ = G_target ξ τ :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae hprod_s)
  have hfreq_f : calderonFreq ψ hh =ᵐ[volume]
      MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f := by
    filter_upwards [nonZeroSet_ae2 n, hswap_s, hfa_aesm.ae_eq_mk] with τ hτ hξ_eq hmk
    rw [calderonFreq_def]
    have hcon_int : (∫ ξ in S, calderonSliceFourier hh ξ τ *
          MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) *
          ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ)) =
        MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ *
          (admissibilityConst ψ : ℂ) := by
      have hint_eq : (∫ ξ in S, calderonSliceFourier hh ξ τ *
            MeasureTheory.angularFourierEuclidean ψ
              (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) *
            ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ)) =
          ∫ ξ in S, MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ *
            ((‖MeasureTheory.angularFourierEuclidean ψ
                  (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 *
              |∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ) := by
        refine integral_congr_ae ?_
        filter_upwards [hξ_eq] with ξ hξ
        rw [hξ]
        dsimp only [G_target]
        rw [← hmk]
        have hmul_conj : star (MeasureTheory.angularFourierEuclidean ψ
              (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)) *
            MeasureTheory.angularFourierEuclidean ψ
              (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) =
            ((‖MeasureTheory.angularFourierEuclidean ψ
              (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ *
              star (MeasureTheory.angularFourierEuclidean ψ
                (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)) *
              MeasureTheory.angularFourierEuclidean ψ
                (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) *
              ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ)
            = MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ *
                (star (MeasureTheory.angularFourierEuclidean ψ
                    (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)) *
                  MeasureTheory.angularFourierEuclidean ψ
                    (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)) *
                ((|∏ i : Fin n, ξ i|⁻¹ : ℝ) : ℂ) := by ring
          _ = _ := by rw [hmul_conj]; push_cast; ring
      rw [hint_eq, integral_const_mul, integral_complex_ofReal,
        integral_coordDiv_angularFourierEuclidean_wavelet hψ τ hτ]
    rw [hcon_int]
    have hC : (admissibilityConst ψ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 hψ.admissibilityConst_pos.ne'
    calc (admissibilityConst ψ : ℂ)⁻¹ *
          (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ *
            (admissibilityConst ψ : ℂ))
        = ((admissibilityConst ψ : ℂ)⁻¹ * (admissibilityConst ψ : ℂ)) *
            MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ := by ring
      _ = MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ := by
            rw [inv_mul_cancel₀ hC, one_mul]
  have htoLp_eq : (calderonFreq_memLp hψ hh).toLp (calderonFreq ψ hh) =
      MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f := by
    apply Lp.ext
    filter_upwards [(calderonFreq_memLp hψ hh).coeFn_toLp, hfreq_f] with τ h1 h2
    rw [h1, h2]
  rw [calderonSynth_def, htoLp_eq, MeasureTheory.unnormalizedFourierInvLp_unnormalizedFourierLp]

/-- **Global `H^s` Sobolev synthesis inequality (`\label{4}`–`\label{5}`,
`CA_Lee_Moritoh.tex:410–473`).**
If `h` is Calderón-integrable, vanishes outside `ℝⁿ × Γ`, and satisfies
`∬_{ℝⁿ × (Γ ∩ (ℝ \ {0})ⁿ)} ‖h(x, ξ)‖^2 (1 + ‖ξ‖^2)^s |∏ᵢ ξᵢ|⁻¹ dx dξ < ∞`, then
`‖unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ (calderonSynth hψ hh) τ‖^2 *
  (1 + ‖τ‖^2)^s` is integrable on `ℝⁿ`. -/
theorem integrable_weighted_unnormalizedFourierLp_calderonSynth {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : IsCalderonIntegrable h) {s : ℝ} (hs : 0 ≤ s)
    {Γ : Set (EuclideanSpace ℝ (Fin n))} (hΓ_meas : MeasurableSet Γ)
    (h_supp : ∀ x : EuclideanSpace ℝ (Fin n), ∀ ξ ∉ Γ, h x ξ = 0)
    (hh_s : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖h p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s * |∏ i : Fin n, p.2 i|⁻¹)
      (Set.univ ×ˢ (Γ ∩ {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0}))) :
    Integrable (fun τ : EuclideanSpace ℝ (Fin n) ↦
      ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ
        (calderonSynth hψ hh) τ‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s) := by
  refine (integrable_weighted_calderonFreq hψ hh hs hΓ_meas h_supp hh_s).congr ?_
  filter_upwards [unnormalizedFourierLp_calderonSynth_ae hψ hh] with τ hτ
  rw [hτ]

/-- **Frequency-cone vanishing off `waveletCone ξ₀` (`CA_Lee_Moritoh.tex:384–387`).**
If `h` is Calderón-integrable and vanishes whenever `ξ ∈ waveletCone ξ₀`, then
`unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ (calderonSynth hψ hh)` vanishes almost
everywhere on `innerWaveletCone ξ₀`. -/
theorem unnormalizedFourierLp_calderonSynth_ae_zero_of_compl
    {ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    {h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hh : IsCalderonIntegrable h) {ξ₀ : EuclideanSpace ℝ (Fin 2)}
    (h_compl : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ ξ ∈ waveletCone ξ₀, h x ξ = 0) :
    (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ
        (calderonSynth hψ hh) : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[
      volume.restrict (innerWaveletCone ξ₀)] 0 := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | ∀ i : Fin 2, ξ i ≠ 0}
  have hS_meas : MeasurableSet S := nonZeroSet_measurable2 2
  have hcone_meas : MeasurableSet (waveletCone ξ₀) :=
    (isOpen_waveletCone ξ₀).measurableSet
  have hzero_cone_swap : ∀ᵐ τ : EuclideanSpace ℝ (Fin 2), ∀ᵐ ξ ∂volume.restrict S,
      ξ ∈ waveletCone ξ₀ → calderonSliceFourier hh ξ τ = 0 := by
    have hzero_xi : ∀ᵐ ξ ∂volume.restrict S, ∀ᵐ τ : EuclideanSpace ℝ (Fin 2),
        ξ ∈ waveletCone ξ₀ → calderonSliceFourier hh ξ τ = 0 := by
      filter_upwards [ae_restrict_mem hS_meas, calderonSliceFourier_ae_eq hh] with ξ hξ h_ae
      by_cases hξΓ : ξ ∈ waveletCone ξ₀
      · have hsl0 : calderonSliceLp hh hξ = 0 := by
          apply Lp.ext
          filter_upwards [(hh.2.1 ξ hξ).coeFn_toLp, Lp.coeFn_zero ℂ 2 volume] with x hx hz
          rw [calderonSliceLp_def, hx, hz, Pi.zero_apply, h_compl x ξ hξΓ]
        filter_upwards [h_ae hξ, Lp.coeFn_zero ℂ 2 volume] with τ hτ hz
        intro _
        rw [hτ, hsl0, map_zero, hz, Pi.zero_apply]
      · exact .of_forall fun _ hmem ↦ absurd hmem hξΓ
    have hm_set : MeasurableSet
        {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
          q.1 ∈ waveletCone ξ₀ → calderonSliceFourier hh q.1 q.2 = 0} := by
      have heq_s : {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
          q.1 ∈ waveletCone ξ₀ → calderonSliceFourier hh q.1 q.2 = 0} =
          ((waveletCone ξ₀)ᶜ ×ˢ Set.univ) ∪
            (Function.uncurry (calderonSliceFourier hh) ⁻¹' {0}) := by
        ext ⟨ξ, τ⟩
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_compl_iff,
          Set.mem_univ, and_true, Set.mem_preimage, Set.mem_singleton_iff,
          Function.uncurry_apply_pair]
        tauto
      rw [heq_s]
      exact (hcone_meas.compl.prod MeasurableSet.univ).union
        ((measurable_calderonSliceFourier hh) (measurableSet_singleton 0))
    have hprod_z := (Measure.ae_prod_iff_ae_ae hm_set).2 hzero_xi
    exact Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae hprod_z)
  have hae_univ : ∀ᵐ τ : EuclideanSpace ℝ (Fin 2),
      τ ∈ innerWaveletCone ξ₀ →
        MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ
          (calderonSynth hψ hh) τ = 0 := by
    filter_upwards [unnormalizedFourierLp_calderonSynth_ae hψ hh, hzero_cone_swap] with
        τ hfa hξ_z hτ_in
    rw [hfa, calderonFreq_def]
    have hint0 : (∫ ξ in S, calderonSliceFourier hh ξ τ *
        MeasureTheory.angularFourierEuclidean ψ (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i) *
        ((|∏ i : Fin 2, ξ i|⁻¹ : ℝ) : ℂ)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem hS_meas, hξ_z] with ξ hξS hξ_cone
      by_cases hmem : ξ ∈ waveletCone ξ₀
      · rw [hξ_cone hmem, zero_mul, zero_mul]
        rfl
      · have hnot_box : τ ∉ waveletFrequencyBox ξ :=
          not_mem_waveletFrequencyBox_of_not_mem_waveletCone hmem hτ_in
        have hnot_cube : (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i) ∉ waveletCube 2 := by
          intro hc
          apply hnot_box
          rw [mem_waveletFrequencyBox]
          intro i
          rw [mem_waveletCube] at hc
          obtain ⟨h1, h2⟩ := hc i
          rcases lt_or_gt_of_ne (hξS i) with hneg | hpos
          · exact Set.mem_uIcc.2 (Or.inr
              ⟨by have := mul_le_mul_of_nonpos_left h2 hneg.le
                  rw [mul_inv_cancel_left₀ (hξS i)] at this; linarith,
               by have := mul_le_mul_of_nonpos_left h1 hneg.le
                  rw [mul_inv_cancel_left₀ (hξS i)] at this; linarith⟩)
          · exact Set.mem_uIcc.2 (Or.inl
              ⟨by have := mul_le_mul_of_nonneg_left h1 hpos.le
                  rw [mul_inv_cancel_left₀ (hξS i)] at this; linarith,
               by have := mul_le_mul_of_nonneg_left h2 hpos.le
                  rw [mul_inv_cancel_left₀ (hξS i)] at this; linarith⟩)
        have hz : MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * τ i) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot_cube (hψ.1 hm))
        rw [hz, mul_zero, zero_mul]
        rfl
    rw [hint0, mul_zero]
  exact (ae_restrict_iff' (isOpen_innerWaveletCone ξ₀).measurableSet).2 hae_univ

end Papers.arxiv_2502_14832
