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
public import PaperLib.Analysis.Sobolev.Microlocal.AngularFourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Papers.arxiv_2502_14832.WaveletInversion
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Phase-Space Calderón Integrability and Jointly Measurable Slice Fourier Representative

Defines Calderón-integrable phase-space functions on `ℝⁿ × (ℝ \ {0})ⁿ` with respect to
`dx dξ / |∏ᵢ ξᵢ|` (`IsCalderonIntegrable`) and constructs a jointly measurable `(ξ, τ)`
representative `calderonSliceFourier` of the slice angular Fourier transform
`unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ (calderonSliceLp hh hξ)` via spatial ball
truncations and weighted `L²` Cauchy convergence (`arXiv:2502.14832v1`).

## Main declarations

* `Papers.«arxiv-2502.14832».IsCalderonIntegrable`,
  `Papers.«arxiv-2502.14832».isCalderonIntegrable_def`,
  `Papers.«arxiv-2502.14832».IsCalderonIntegrable.add`,
  `Papers.«arxiv-2502.14832».isCalderonIntegrable_waveletTransform`:
  admissible phase-space integrability on `ℝⁿ × (ℝ \ {0})ⁿ`, additivity, and wavelet-transform
  admissibility.
* `Papers.«arxiv-2502.14832».calderonSliceLp`,
  `Papers.«arxiv-2502.14832».calderonSliceFourier`,
  `Papers.«arxiv-2502.14832».measurable_calderonSliceFourier`,
  `Papers.«arxiv-2502.14832».calderonSliceFourier_ae_eq`:
  slice `L²` class and jointly measurable `(ξ, τ)` angular Fourier representative.

## Source correspondence

* `CA_Lee_Moritoh.tex`:
  * Section 1 (`175–193`, `\label{30}`) and Section 2 (`388–415`, `\label{4}`, `\label{5}`).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Real
  RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2502_14832

/-- Admissible phase-space functions `h : ℝⁿ × ℝⁿ → ℂ` for Calderón synthesis: jointly
a.e.-measurable on `ℝⁿ × (ℝ \ {0})ⁿ`, square-integrable in `x` on every non-degenerate scale slice
`ξ ∈ (ℝ \ {0})ⁿ`, and jointly square-integrable on `ℝⁿ × (ℝ \ {0})ⁿ` with respect to
`dx dξ / |∏ᵢ ξᵢ|`. -/
@[expose] def IsCalderonIntegrable {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  AEStronglyMeasurable (Function.uncurry h)
    ((volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).restrict
      (Set.univ ×ˢ {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0})) ∧
  (∀ ξ : EuclideanSpace ℝ (Fin n), (∀ i : Fin n, ξ i ≠ 0) → MemLp (fun x ↦ h x ξ) 2) ∧
  IntegrableOn
    (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖h p.1 p.2‖ ^ 2 * |∏ i : Fin n, p.2 i|⁻¹)
    (Set.univ ×ˢ {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0})

/-- Definitional equation for `IsCalderonIntegrable`. -/
theorem isCalderonIntegrable_def {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ) :
    IsCalderonIntegrable h =
      (AEStronglyMeasurable (Function.uncurry h)
        ((volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).restrict
          (Set.univ ×ˢ {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0})) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin n), (∀ i : Fin n, ξ i ≠ 0) → MemLp (fun x ↦ h x ξ) 2) ∧
      IntegrableOn
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖h p.1 p.2‖ ^ 2 * |∏ i : Fin n, p.2 i|⁻¹)
        (Set.univ ×ˢ {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0})) := rfl

private theorem nonZeroSet_measurable (n : ℕ) :
    MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0} := by
  have hs : {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0} =
      ⋂ i : Fin n, {ξ : EuclideanSpace ℝ (Fin n) | ξ i ≠ 0} := by ext; simp
  rw [hs]
  exact (isOpen_iInter_of_finite fun i ↦
    isOpen_ne_fun (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)
      continuous_const).measurableSet

/-- Additivity of `IsCalderonIntegrable`. -/
theorem IsCalderonIntegrable.add {n : ℕ}
    {h₁ h₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hh₁ : IsCalderonIntegrable h₁) (hh₂ : IsCalderonIntegrable h₂) :
    IsCalderonIntegrable (fun x ξ ↦ h₁ x ξ + h₂ x ξ) := by
  refine ⟨hh₁.1.add hh₂.1, fun ξ hξ ↦ (hh₁.2.1 ξ hξ).add (hh₂.2.1 ξ hξ), ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ∀ i : Fin n, ξ i ≠ 0}
  have hS_meas : MeasurableSet S := nonZeroSet_measurable n
  have hmeas_prod : MeasurableSet
      ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ S) := MeasurableSet.univ.prod hS_meas
  have hdom := (hh₁.2.2.add hh₂.2.2).const_mul 2
  have haesm_sum : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖h₁ p.1 p.2 + h₂ p.1 p.2‖ ^ 2 * |∏ i : Fin n, p.2 i|⁻¹)
      (volume.restrict (Set.univ ×ˢ S)) := by
    have hinv_m : Measurable
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ |∏ i : Fin n, p.2 i|⁻¹) :=
      (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ∏ i : Fin n, p.2 i).abs.measurable.inv
    exact ((hh₁.1.add hh₂.1).norm.pow 2).mul hinv_m.aestronglyMeasurable
  refine hdom.mono' haesm_sum
    ((ae_restrict_iff' hmeas_prod).2 (.of_forall fun p _ ↦ ?_))
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity)]
  have htri : ‖h₁ p.1 p.2 + h₂ p.1 p.2‖ ≤ ‖h₁ p.1 p.2‖ + ‖h₂ p.1 p.2‖ := norm_add_le _ _
  have hsq1 : ‖h₁ p.1 p.2 + h₂ p.1 p.2‖ ^ 2 ≤ (‖h₁ p.1 p.2‖ + ‖h₂ p.1 p.2‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 := two_mul_le_add_sq ‖h₁ p.1 p.2‖ ‖h₂ p.1 p.2‖
  have hle : ‖h₁ p.1 p.2 + h₂ p.1 p.2‖ ^ 2 ≤ 2 * (‖h₁ p.1 p.2‖ ^ 2 + ‖h₂ p.1 p.2‖ ^ 2) := by
    nlinarith
  calc ‖h₁ p.1 p.2 + h₂ p.1 p.2‖ ^ 2 * |∏ i : Fin n, p.2 i|⁻¹
      ≤ (2 * (‖h₁ p.1 p.2‖ ^ 2 + ‖h₂ p.1 p.2‖ ^ 2)) * |∏ i : Fin n, p.2 i|⁻¹ := by gcongr
    _ = 2 * (‖h₁ p.1 p.2‖ ^ 2 * |∏ i : Fin n, p.2 i|⁻¹ +
          ‖h₂ p.1 p.2‖ ^ 2 * |∏ i : Fin n, p.2 i|⁻¹) := by ring

/-- Every wavelet transform `waveletTransform ψ f` of `f ∈ L²(ℝⁿ)` is Calderón-integrable. -/
theorem isCalderonIntegrable_waveletTransform {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    IsCalderonIntegrable (waveletTransform ψ f) := by
  exact ⟨(continuousOn_waveletTransform ψ f).aestronglyMeasurable
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
      (MeasurableSet.univ.prod (nonZeroSet_measurable n)),
    fun _ hξ ↦ waveletTransform_memLp ψ (Lp.memLp f) hξ,
    integrableOn_norm_sq_waveletTransform_prod hψ f⟩

/-- Slice `L²(ℝⁿ)` class of a Calderón-integrable phase-space function at `ξ ∈ (ℝ \ {0})ⁿ`. -/
@[expose] def calderonSliceLp {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : IsCalderonIntegrable h) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ∀ i : Fin n, ξ i ≠ 0) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (hh.2.1 ξ hξ).toLp (fun x ↦ h x ξ)

/-- Definitional equation for `calderonSliceLp`. -/
theorem calderonSliceLp_def {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : IsCalderonIntegrable h) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ∀ i : Fin n, ξ i ≠ 0) :
    calderonSliceLp hh hξ = (hh.2.1 ξ hξ).toLp (fun x ↦ h x ξ) := rfl

/-- Existence of a jointly measurable representative `(ξ, τ) ↦ H(ξ, τ)` agreeing with
`unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ (calderonSliceLp hh hξ)` for a.e.
`ξ ∈ (ℝ \ {0})ⁿ` and a.e. `τ ∈ ℝⁿ`. -/
private theorem exists_measurable_calderonSliceFourier {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : IsCalderonIntegrable h) :
    ∃ H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ,
      Measurable (Function.uncurry H) ∧
      ∀ᵐ ξ ∂volume.restrict {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0},
        ∀ (hξ : ∀ i : Fin n, ξ i ≠ 0),
          H ξ =ᵐ[volume]
            MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ
              (calderonSliceLp hh hξ) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ∀ i : Fin n, ξ i ≠ 0}
  have hS_meas : MeasurableSet S := nonZeroSet_measurable n
  have hprod_eq : (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).restrict
      (Set.univ ×ˢ S) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume.restrict S) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hh_aesm : AEStronglyMeasurable (Function.uncurry h)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume.restrict S)) := by
    rw [← hprod_eq]
    exact hh.1
  let h_rep : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℂ := hh_aesm.mk _
  have h_rep_meas : Measurable h_rep := hh_aesm.stronglyMeasurable_mk.measurable
  have h_rep_ae : Function.uncurry h =ᵐ[volume.prod (volume.restrict S)] h_rep :=
    hh_aesm.ae_eq_mk
  have h_slice_ae : ∀ᵐ ξ ∂volume.restrict S,
      (fun x ↦ h x ξ) =ᵐ[volume] fun x ↦ h_rep (x, ξ) := by
    have hae_swap : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        h q.2 q.1) =ᵐ[(volume.restrict S).prod volume] fun q ↦ h_rep (q.2, q.1) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp h_rep_ae
    exact Measure.ae_ae_of_ae_prod hae_swap
  let F_seq : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℂ := fun k p ↦
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1),
      Complex.exp (-((⟪x, p.2⟫_ℝ : ℂ) * Complex.I)) * h_rep (x, p.1)
  have hF_meas : ∀ k : ℕ, Measurable (F_seq k) := fun k ↦ by
    let integrand : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin n) → ℂ := fun q ↦
      Complex.exp (-((⟪q.2, q.1.2⟫_ℝ : ℂ) * Complex.I)) * h_rep (q.2, q.1.1)
    have hint_meas : Measurable integrand := by
      have hexp : Continuous (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
          EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (-((⟪q.2, q.1.2⟫_ℝ : ℂ) * Complex.I))) := by fun_prop
      exact hexp.measurable.mul (h_rep_meas.comp (measurable_snd.prodMk
        (measurable_fst.comp measurable_fst)))
    exact hint_meas.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Metric.ball 0 ((k : ℝ) + 1))) |>.measurable
  let wt : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ Real.sqrt (|∏ i : Fin n, ξ i|⁻¹)
  have hwt_meas : Measurable wt :=
    (by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ∏ i : Fin n, ξ i).abs.measurable.inv.sqrt
  have hwt_pos : ∀ ξ ∈ S, 0 < wt ξ := fun ξ hξ ↦
    Real.sqrt_pos.2 (inv_pos.2 (abs_pos.2 (Finset.prod_ne_zero_iff.2 fun i _ ↦ hξ i)))
  let μP : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    (volume.restrict S).prod volume
  have hF_wt_mem : ∀ k : ℕ, MemLp (fun p ↦ (wt p.1 : ℂ) * F_seq k p) 2 μP := by
    intro k
    let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 ((k : ℝ) + 1)
    have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have haesm_k : AEStronglyMeasurable (fun p ↦ (wt p.1 : ℂ) * F_seq k p) μP :=
      ((Complex.continuous_ofReal.measurable.comp
        (hwt_meas.comp measurable_fst)).mul (hF_meas k)).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm haesm_k).2 ?_
    refine ⟨haesm_k.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
    have hm_norm : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (‖(wt p.1 : ℂ) * F_seq k p‖ ^ 2)) :=
      ((((Complex.continuous_ofReal.measurable.comp (hwt_meas.comp measurable_fst)).mul
        (hF_meas k)).norm).pow_const 2).ennreal_ofReal
    change (∫⁻ p, ENNReal.ofReal (‖(wt p.1 : ℂ) * F_seq k p‖ ^ 2) ∂μP) < ⊤
    rw [lintegral_prod _ hm_norm.aemeasurable]
    have hslice_k : ∀ᵐ ξ ∂volume.restrict S,
        (∫⁻ τ, ENNReal.ofReal (‖(wt ξ : ℂ) * F_seq k (ξ, τ)‖ ^ 2)) ≤
          ENNReal.ofReal ((2 * Real.pi) ^ n *
            (∫ x, ‖h x ξ‖ ^ 2) * |∏ i : Fin n, ξ i|⁻¹) := by
      filter_upwards [ae_restrict_mem hS_meas, h_slice_ae] with ξ hξ h_ae_x
      let hk_fn : EuclideanSpace ℝ (Fin n) → ℂ := B.indicator (fun x ↦ h x ξ)
      have hhk_mem2 : MemLp hk_fn 2 := (hh.2.1 ξ hξ).indicator hB_meas.nullMeasurableSet
      have hhk_int : Integrable hk_fn := by
        have h1_mem : MemLp (B.indicator fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℂ)) 2 :=
          memLp_indicator_const 2 hB_meas.nullMeasurableSet 1 (Or.inr measure_ball_lt_top.ne)
        refine (h1_mem.integrable_mul hhk_mem2).congr (.of_forall fun x ↦ ?_)
        by_cases hxB : x ∈ B <;> simp [hk_fn, hxB]
      have hF_eq : ∀ τ, F_seq k (ξ, τ) = MeasureTheory.angularFourierEuclidean hk_fn τ := by
        intro τ
        dsimp only [F_seq, hk_fn]
        rw [MeasureTheory.angularFourierEuclidean_apply]
        have hind_eq : (fun x ↦ B.indicator (fun y ↦ h y ξ) x *
              Complex.exp (-Complex.I * ⟪x, τ⟫_ℝ)) =
            B.indicator (fun x ↦ Complex.exp (-((⟪x, τ⟫_ℝ : ℂ) * Complex.I)) * h x ξ) := by
          ext x
          by_cases hxB : x ∈ B
          · simp [hxB, mul_comm]
          · simp [hxB]
        rw [hind_eq, integral_indicator hB_meas]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae h_ae_x] with x hx
        rw [hx]
      have hint_sq_k : Integrable (fun τ ↦ ‖(wt ξ : ℂ) * F_seq k (ξ, τ)‖ ^ 2) := by
        have hfa_int :
            Integrable (fun τ ↦ ‖MeasureTheory.angularFourierEuclidean hk_fn τ‖ ^ 2) := by
          have hae := MeasureTheory.coeFn_unnormalizedFourierLp_toLp hhk_int hhk_mem2
          refine ((Lp.memLp (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ
              (hhk_mem2.toLp hk_fn))).integrable_norm_pow two_ne_zero).congr
            (hae.mono fun τ hτ ↦ ?_)
          dsimp only
          rw [hτ, ← MeasureTheory.angularFourierEuclidean_eq_unnormalizedFourier]
        refine (hfa_int.const_mul (wt ξ ^ 2)).congr (.of_forall fun τ ↦ ?_)
        dsimp only
        rw [hF_eq τ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sq_k (.of_forall fun _ ↦ sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hval : (∫ τ, ‖(wt ξ : ℂ) * F_seq k (ξ, τ)‖ ^ 2) =
          wt ξ ^ 2 * ((2 * Real.pi) ^ n * ∫ x, ‖hk_fn x‖ ^ 2) := by
        have hcon : (fun τ ↦ ‖(wt ξ : ℂ) * F_seq k (ξ, τ)‖ ^ 2) =
            fun τ ↦ wt ξ ^ 2 * ‖MeasureTheory.angularFourierEuclidean hk_fn τ‖ ^ 2 := by
          ext τ
          rw [hF_eq τ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            mul_pow]
        rw [hcon, integral_const_mul,
          MeasureTheory.integral_norm_sq_angularFourierEuclidean hhk_int hhk_mem2]
      rw [hval]
      have hwt_sq : wt ξ ^ 2 = |∏ i : Fin n, ξ i|⁻¹ := Real.sq_sqrt (by positivity)
      have hle_int : (∫ x, ‖hk_fn x‖ ^ 2) ≤ ∫ x, ‖h x ξ‖ ^ 2 := by
        refine integral_mono (hhk_mem2.integrable_norm_pow two_ne_zero)
          ((hh.2.1 ξ hξ).integrable_norm_pow two_ne_zero) fun x ↦ ?_
        by_cases hxB : x ∈ B <;> simp [hk_fn, hxB]
      rw [hwt_sq]
      calc |∏ i : Fin n, ξ i|⁻¹ * ((2 * Real.pi) ^ n * ∫ x, ‖hk_fn x‖ ^ 2)
          ≤ |∏ i : Fin n, ξ i|⁻¹ * ((2 * Real.pi) ^ n * ∫ x, ‖h x ξ‖ ^ 2) := by gcongr
        _ = (2 * Real.pi) ^ n * (∫ x, ‖h x ξ‖ ^ 2) * |∏ i : Fin n, ξ i|⁻¹ := by ring
    have hdom_S : (∫⁻ ξ in S, ENNReal.ofReal
        ((2 * Real.pi) ^ n * (∫ x, ‖h x ξ‖ ^ 2) * |∏ i : Fin n, ξ i|⁻¹)) < ⊤ := by
      have h1 : (∫⁻ p, ENNReal.ofReal (‖h p.1 p.2‖ ^ 2 * |∏ i : Fin n, p.2 i|⁻¹)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume.restrict S)) < ⊤ := by
        rw [← hprod_eq]
        exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)).1 hh.2.2.2
      have hae_m : AEMeasurable
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            ENNReal.ofReal (‖h p.1 p.2‖ ^ 2 * |∏ i : Fin n, p.2 i|⁻¹))
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume.restrict S)) := by
        rw [← hprod_eq]
        exact hh.2.2.1.aemeasurable.ennreal_ofReal
      rw [lintegral_prod_symm _ hae_m] at h1
      have hcongr_S : ∀ ξ ∈ S,
          ENNReal.ofReal ((2 * Real.pi) ^ n * (∫ x, ‖h x ξ‖ ^ 2) * |∏ i : Fin n, ξ i|⁻¹) =
            ENNReal.ofReal ((2 * Real.pi) ^ n) *
              ∫⁻ x, ENNReal.ofReal (‖h x ξ‖ ^ 2 * |∏ i : Fin n, ξ i|⁻¹) := by
        intro ξ hξ
        have hint_x := ((hh.2.1 ξ hξ).integrable_norm_pow two_ne_zero).mul_const
          (|∏ i : Fin n, ξ i|⁻¹)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_x (.of_forall fun _ ↦ by positivity),
          integral_mul_const, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      rw [setLIntegral_congr_fun hS_meas hcongr_S,
        lintegral_const_mul'' _ hae_m.lintegral_prod_left']
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1
    exact (lintegral_mono_ae hslice_k).trans_lt hdom_S
  let u_seq : ℕ → Lp ℂ 2 μP := fun k ↦ (hF_wt_mem k).toLp (fun p ↦ (wt p.1 : ℂ) * F_seq k p)
  have hu_cauchy : CauchySeq u_seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let H_energy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
      ‖h p.1 p.2‖ ^ 2 * |∏ i : Fin n, p.2 i|⁻¹
    have hH_nn : ∀ p, 0 ≤ H_energy p := fun p ↦ by dsimp only [H_energy]; positivity
    have hH_int : Integrable H_energy (volume.restrict (Set.univ ×ˢ S)) := hh.2.2
    have htend_tail : Tendsto
        (fun N : ℕ ↦ ∫ p in Set.univ ×ˢ S,
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((N : ℝ) + 1))ᶜ.indicator
            (fun _ ↦ (1 : ℝ)) p.1 * H_energy p)
        atTop (𝓝 0) := by
      have hmeas_N : ∀ N : ℕ, AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((N : ℝ) + 1))ᶜ.indicator
              (fun _ ↦ (1 : ℝ)) p.1 * H_energy p)
          (volume.restrict (Set.univ ×ˢ S)) := fun N ↦
        ((measurable_const.indicator
          Metric.isOpen_ball.measurableSet.compl).comp measurable_fst).aestronglyMeasurable.mul
          hH_int.aestronglyMeasurable
      have hbd_N : ∀ N : ℕ, ∀ᵐ p ∂volume.restrict (Set.univ ×ˢ S),
          ‖(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((N : ℝ) + 1))ᶜ.indicator
              (fun _ ↦ (1 : ℝ)) p.1 * H_energy p‖ ≤ H_energy p := fun N ↦
        .of_forall fun p ↦ by
          by_cases hpB : p.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((N : ℝ) + 1)
          · have hnot : p.1 ∉ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((N : ℝ) + 1))ᶜ :=
              fun hc ↦ hc hpB
            rw [Set.indicator_of_notMem hnot, zero_mul, norm_zero]
            exact hH_nn p
          · rw [Set.indicator_of_mem hpB, one_mul, Real.norm_of_nonneg (hH_nn p)]
      have hlim_pt : ∀ᵐ p ∂volume.restrict (Set.univ ×ˢ S),
          Tendsto (fun N : ℕ ↦
            (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((N : ℝ) + 1))ᶜ.indicator
              (fun _ ↦ (1 : ℝ)) p.1 * H_energy p) atTop (𝓝 0) :=
        .of_forall fun p ↦ by
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖p.1‖
          refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
          have hmem : p.1 ∈ Metric.ball 0 ((N : ℝ) + 1) := by
            rw [Metric.mem_ball, dist_zero_right]
            have : (N₀ : ℝ) ≤ N := Nat.cast_le.2 hN
            linarith
          simp [hmem]
      simpa using tendsto_integral_of_dominated_convergence H_energy hmeas_N hH_int hbd_N hlim_pt
    have hε_pos : 0 < (ε / (4 * Real.sqrt ((2 * Real.pi) ^ n))) ^ 2 := by positivity
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 htend_tail
      ((ε / (4 * Real.sqrt ((2 * Real.pi) ^ n))) ^ 2) hε_pos
    refine ⟨N₀, fun k hk m hm ↦ ?_⟩
    let B₀ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 ((N₀ : ℝ) + 1)
    let Bk : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 ((k : ℝ) + 1)
    let Bm : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 ((m : ℝ) + 1)
    have hBk_meas : MeasurableSet Bk := Metric.isOpen_ball.measurableSet
    have hBm_meas : MeasurableSet Bm := Metric.isOpen_ball.measurableSet
    have hB₀_meas : MeasurableSet B₀ := Metric.isOpen_ball.measurableSet
    have hB₀_sub_k : B₀ ⊆ Bk := Metric.ball_subset_ball (by gcongr)
    have hB₀_sub_m : B₀ ⊆ Bm := Metric.ball_subset_ball (by gcongr)
    have htail_nn : ∀ p, 0 ≤ B₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.1 * H_energy p := fun p ↦ by
      by_cases hpB : p.1 ∈ B₀
      · simp [hpB]
      · simp only [Set.mem_compl_iff, hpB, not_false_eq_true, Set.indicator_of_mem, one_mul]
        exact hH_nn p
    have hm_diff : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (‖(wt p.1 : ℂ) * (F_seq k p - F_seq m p)‖ ^ 2)) :=
      ((((Complex.continuous_ofReal.measurable.comp (hwt_meas.comp measurable_fst)).mul
        ((hF_meas k).sub (hF_meas m))).norm).pow_const 2).ennreal_ofReal
    have hl_le : (∫⁻ p, ENNReal.ofReal (‖(wt p.1 : ℂ) * (F_seq k p - F_seq m p)‖ ^ 2) ∂μP) ≤
        ENNReal.ofReal (4 * (2 * Real.pi) ^ n *
          ∫ p in Set.univ ×ˢ S, B₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.1 * H_energy p) := by
      rw [lintegral_prod _ hm_diff.aemeasurable]
      have hslice_km : ∀ᵐ ξ ∂volume.restrict S,
          (∫⁻ τ, ENNReal.ofReal (‖(wt ξ : ℂ) * (F_seq k (ξ, τ) - F_seq m (ξ, τ))‖ ^ 2)) ≤
            ENNReal.ofReal (4 * (2 * Real.pi) ^ n *
              ∫ x, B₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) x * H_energy (x, ξ)) := by
        filter_upwards [ae_restrict_mem hS_meas, h_slice_ae] with ξ hξ h_ae_x
        let d_fn : EuclideanSpace ℝ (Fin n) → ℂ :=
          Bk.indicator (fun y ↦ h y ξ) + (-1 : ℂ) • Bm.indicator (fun y ↦ h y ξ)
        have hdk_mem2 : MemLp (Bk.indicator fun y ↦ h y ξ) 2 :=
          (hh.2.1 ξ hξ).indicator hBk_meas.nullMeasurableSet
        have hdm_mem2 : MemLp (Bm.indicator fun y ↦ h y ξ) 2 :=
          (hh.2.1 ξ hξ).indicator hBm_meas.nullMeasurableSet
        have hd_mem2 : MemLp d_fn 2 := hdk_mem2.add (hdm_mem2.const_smul (-1 : ℂ))
        have hk1 : Integrable (Bk.indicator fun y ↦ h y ξ) := by
          have h1_m : MemLp (Bk.indicator fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℂ)) 2 :=
            memLp_indicator_const 2 hBk_meas.nullMeasurableSet 1 (Or.inr measure_ball_lt_top.ne)
          refine (h1_m.integrable_mul hdk_mem2).congr (.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ Bk <;> simp [hx]
        have hm1 : Integrable (Bm.indicator fun y ↦ h y ξ) := by
          have h1_m : MemLp (Bm.indicator fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℂ)) 2 :=
            memLp_indicator_const 2 hBm_meas.nullMeasurableSet 1 (Or.inr measure_ball_lt_top.ne)
          refine (h1_m.integrable_mul hdm_mem2).congr (.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ Bm <;> simp [hx]
        have hd_int : Integrable d_fn := hk1.add (hm1.smul (-1 : ℂ))
        have hF_diff : ∀ τ,
            F_seq k (ξ, τ) - F_seq m (ξ, τ) = MeasureTheory.angularFourierEuclidean d_fn τ := by
          intro τ
          have heq_B : ∀ (B : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet B →
              (∫ x in B, Complex.exp (-((⟪x, τ⟫_ℝ : ℂ) * Complex.I)) * h_rep (x, ξ)) =
                MeasureTheory.angularFourierEuclidean (B.indicator fun y ↦ h y ξ) τ := by
            intro B hBm_s
            rw [MeasureTheory.angularFourierEuclidean_apply]
            have hind_eq : (fun x ↦ B.indicator (fun y ↦ h y ξ) x *
                  Complex.exp (-Complex.I * ⟪x, τ⟫_ℝ)) =
                B.indicator (fun x ↦ Complex.exp (-((⟪x, τ⟫_ℝ : ℂ) * Complex.I)) * h x ξ) := by
              ext x
              by_cases hxB : x ∈ B
              · simp [hxB, mul_comm]
              · simp [hxB]
            rw [hind_eq, integral_indicator hBm_s]
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_of_ae h_ae_x] with x hx
            rw [hx]
          dsimp only [F_seq, d_fn]
          rw [heq_B Bk hBk_meas, heq_B Bm hBm_meas,
            MeasureTheory.angularFourierEuclidean_add hk1 (hm1.smul (-1 : ℂ)) τ,
            MeasureTheory.angularFourierEuclidean_smul]
          ring
        have hint_sq_d : Integrable
            (fun τ ↦ ‖(wt ξ : ℂ) * (F_seq k (ξ, τ) - F_seq m (ξ, τ))‖ ^ 2) := by
          have hfa_int :
              Integrable (fun τ ↦ ‖MeasureTheory.angularFourierEuclidean d_fn τ‖ ^ 2) := by
            have hae := MeasureTheory.coeFn_unnormalizedFourierLp_toLp hd_int hd_mem2
            refine ((Lp.memLp (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ
                (hd_mem2.toLp d_fn))).integrable_norm_pow two_ne_zero).congr
              (hae.mono fun τ hτ ↦ ?_)
            dsimp only
            rw [hτ, ← MeasureTheory.angularFourierEuclidean_eq_unnormalizedFourier]
          refine (hfa_int.const_mul (wt ξ ^ 2)).congr (.of_forall fun τ ↦ ?_)
          dsimp only
          rw [hF_diff τ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            mul_pow]
        rw [← ofReal_integral_eq_lintegral_ofReal hint_sq_d (.of_forall fun _ ↦ sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hval : (∫ τ, ‖(wt ξ : ℂ) * (F_seq k (ξ, τ) - F_seq m (ξ, τ))‖ ^ 2) =
            wt ξ ^ 2 * ((2 * Real.pi) ^ n * ∫ x, ‖d_fn x‖ ^ 2) := by
          have hcon : (fun τ ↦ ‖(wt ξ : ℂ) * (F_seq k (ξ, τ) - F_seq m (ξ, τ))‖ ^ 2) =
              fun τ ↦ wt ξ ^ 2 * ‖MeasureTheory.angularFourierEuclidean d_fn τ‖ ^ 2 := by
            ext τ
            rw [hF_diff τ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
              mul_pow]
          rw [hcon, integral_const_mul,
            MeasureTheory.integral_norm_sq_angularFourierEuclidean hd_int hd_mem2]
        rw [hval, Real.sq_sqrt (by positivity)]
        have htail_x_int : Integrable
            (fun x ↦ B₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) x * H_energy (x, ξ)) := by
          have hbase : Integrable (fun x ↦ H_energy (x, ξ)) :=
            ((hh.2.1 ξ hξ).integrable_norm_pow two_ne_zero).mul_const (|∏ i : Fin n, ξ i|⁻¹)
          refine hbase.mono' ((measurable_const.indicator
              hB₀_meas.compl).aestronglyMeasurable.mul hbase.aestronglyMeasurable)
            (.of_forall fun x ↦ ?_)
          by_cases hxB₀ : x ∈ B₀
          · have hnot : x ∉ B₀ᶜ := fun hc ↦ hc hxB₀
            rw [Set.indicator_of_notMem hnot, zero_mul, norm_zero]
            exact hH_nn (x, ξ)
          · rw [Set.indicator_of_mem hxB₀, one_mul, Real.norm_of_nonneg (hH_nn (x, ξ))]
        have hd_le_tail : ∀ x, ‖d_fn x‖ ^ 2 * |∏ i : Fin n, ξ i|⁻¹ ≤
            4 * (B₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) x * H_energy (x, ξ)) := fun x ↦ by
          by_cases hxB₀ : x ∈ B₀
          · have hxk : x ∈ Bk := hB₀_sub_k hxB₀
            have hxm : x ∈ Bm := hB₀_sub_m hxB₀
            have hd0 : d_fn x = 0 := by simp [d_fn, hxk, hxm]
            simp [hd0, hxB₀]
          · simp only [Set.mem_compl_iff, hxB₀, not_false_eq_true, Set.indicator_of_mem, one_mul,
              H_energy]
            have hd_bd : ‖d_fn x‖ ≤ 2 * ‖h x ξ‖ := by
              dsimp only [d_fn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have h1 : ‖Bk.indicator (fun y ↦ h y ξ) x‖ ≤ ‖h x ξ‖ := by
                by_cases hxk : x ∈ Bk <;> simp [hxk]
              have h2 : ‖Bm.indicator (fun y ↦ h y ξ) x‖ ≤ ‖h x ξ‖ := by
                by_cases hxm : x ∈ Bm <;> simp [hxm]
              calc ‖Bk.indicator (fun y ↦ h y ξ) x + (-1 : ℂ) * Bm.indicator (fun y ↦ h y ξ) x‖
                  ≤ ‖Bk.indicator (fun y ↦ h y ξ) x‖ +
                      ‖(-1 : ℂ) * Bm.indicator (fun y ↦ h y ξ) x‖ := norm_add_le _ _
                _ = ‖Bk.indicator (fun y ↦ h y ξ) x‖ + ‖Bm.indicator (fun y ↦ h y ξ) x‖ := by simp
                _ ≤ 2 * ‖h x ξ‖ := by linarith
            have hsq : ‖d_fn x‖ ^ 2 ≤ 4 * ‖h x ξ‖ ^ 2 := by
              calc ‖d_fn x‖ ^ 2 ≤ (2 * ‖h x ξ‖) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) hd_bd 2
                _ = 4 * ‖h x ξ‖ ^ 2 := by ring
            calc ‖d_fn x‖ ^ 2 * |∏ i : Fin n, ξ i|⁻¹
                ≤ (4 * ‖h x ξ‖ ^ 2) * |∏ i : Fin n, ξ i|⁻¹ := by gcongr
              _ = 4 * (‖h x ξ‖ ^ 2 * |∏ i : Fin n, ξ i|⁻¹) := by ring
        have hint_lhs := ((hd_mem2.integrable_norm_pow two_ne_zero).mul_const
          (|∏ i : Fin n, ξ i|⁻¹))
        have hmono := integral_mono hint_lhs (htail_x_int.const_mul 4) hd_le_tail
        rw [integral_mul_const, integral_const_mul] at hmono
        calc |∏ i : Fin n, ξ i|⁻¹ * ((2 * Real.pi) ^ n * ∫ x, ‖d_fn x‖ ^ 2)
            = (2 * Real.pi) ^ n * ((∫ x, ‖d_fn x‖ ^ 2) * |∏ i : Fin n, ξ i|⁻¹) := by ring
          _ ≤ (2 * Real.pi) ^ n *
                (4 * ∫ x, B₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) x * H_energy (x, ξ)) :=
              mul_le_mul_of_nonneg_left hmono (by positivity)
          _ = 4 * (2 * Real.pi) ^ n *
                ∫ x, B₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) x * H_energy (x, ξ) := by ring
      have htail_fub : (∫⁻ ξ in S, ENNReal.ofReal (4 * (2 * Real.pi) ^ n *
          ∫ x, B₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) x * H_energy (x, ξ))) =
          ENNReal.ofReal (4 * (2 * Real.pi) ^ n *
            ∫ p in Set.univ ×ˢ S, B₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.1 * H_energy p) := by
        have htail_prod_int : Integrable
            (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
              B₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.1 * H_energy p)
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume.restrict S)) := by
          rw [← hprod_eq]
          refine hH_int.mono' (((measurable_const.indicator
              hB₀_meas.compl).comp measurable_fst).aestronglyMeasurable.mul
              hH_int.aestronglyMeasurable) (.of_forall fun p ↦ ?_)
          by_cases hpB : p.1 ∈ B₀
          · have hnot : p.1 ∉ B₀ᶜ := fun hc ↦ hc hpB
            rw [Set.indicator_of_notMem hnot, zero_mul, norm_zero]
            exact hH_nn p
          · rw [Set.indicator_of_mem hpB, one_mul, Real.norm_of_nonneg (hH_nn p)]
        have hae_m_tail : AEMeasurable
            (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
              ENNReal.ofReal (B₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.1 * H_energy p))
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume.restrict S)) :=
          htail_prod_int.1.aemeasurable.ennreal_ofReal
        have hcon_S : ∀ ξ ∈ S,
            ENNReal.ofReal (4 * (2 * Real.pi) ^ n *
              ∫ x, B₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) x * H_energy (x, ξ)) =
              ENNReal.ofReal (4 * (2 * Real.pi) ^ n) *
                ∫⁻ x, ENNReal.ofReal
                  (B₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) x * H_energy (x, ξ)) := by
          intro ξ hξ
          have hbase : Integrable (fun x ↦ H_energy (x, ξ)) :=
            ((hh.2.1 ξ hξ).integrable_norm_pow two_ne_zero).mul_const (|∏ i : Fin n, ξ i|⁻¹)
          have htx : Integrable (fun x ↦ B₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) x * H_energy (x, ξ)) :=
            hbase.mono' ((measurable_const.indicator hB₀_meas.compl).aestronglyMeasurable.mul
              hbase.aestronglyMeasurable) (.of_forall fun x ↦ by
                by_cases hxB₀ : x ∈ B₀
                · have hnot : x ∉ B₀ᶜ := fun hc ↦ hc hxB₀
                  rw [Set.indicator_of_notMem hnot, zero_mul, norm_zero]
                  exact hH_nn (x, ξ)
                · rw [Set.indicator_of_mem hxB₀, one_mul, Real.norm_of_nonneg (hH_nn (x, ξ))])
          rw [← ofReal_integral_eq_lintegral_ofReal htx (.of_forall fun x ↦ htail_nn (x, ξ)),
            ← ENNReal.ofReal_mul (by positivity)]
        rw [setLIntegral_congr_fun hS_meas hcon_S,
          lintegral_const_mul'' _ hae_m_tail.lintegral_prod_left',
          ← lintegral_prod_symm _ hae_m_tail, ← hprod_eq,
          ← ofReal_integral_eq_lintegral_ofReal
            (by rwa [hprod_eq] : Integrable _ (volume.restrict (Set.univ ×ˢ S)))
            (.of_forall htail_nn),
          ← ENNReal.ofReal_mul (by positivity)]
      exact (lintegral_mono_ae hslice_km).trans_eq htail_fub
    have htail_lt := hN₀ N₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg htail_nn)] at htail_lt
    have hdist_sq : dist (u_seq k) (u_seq m) ≤
        Real.sqrt (4 * (2 * Real.pi) ^ n *
          ∫ p in Set.univ ×ˢ S, B₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.1 * H_energy p) := by
      rw [Lp.dist_edist, Lp.edist_toLp_toLp]
      have hcon : (fun p ↦ (wt p.1 : ℂ) * F_seq k p) - (fun p ↦ (wt p.1 : ℂ) * F_seq m p) =
          fun p ↦ (wt p.1 : ℂ) * (F_seq k p - F_seq m p) := by
        ext p; simp [mul_sub]
      have haesm_km : AEStronglyMeasurable
          (fun p ↦ (wt p.1 : ℂ) * (F_seq k p - F_seq m p)) μP :=
        ((Complex.continuous_ofReal.measurable.comp (hwt_meas.comp measurable_fst)).mul
          ((hF_meas k).sub (hF_meas m))).aestronglyMeasurable
      rw [hcon, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top haesm_km]
      simp only [ENNReal.toReal_ofNat, one_div]
      have hen_eq : (∫⁻ p, ‖(wt p.1 : ℂ) * (F_seq k p - F_seq m p)‖ₑ ^ (2 : ℝ) ∂μP) =
          ∫⁻ p, ENNReal.ofReal (‖(wt p.1 : ℂ) * (F_seq k p - F_seq m p)‖ ^ 2) ∂μP := by
        refine lintegral_congr fun p ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
          Real.rpow_two]
      rw [hen_eq, ← ENNReal.toReal_rpow, ← one_div, ← Real.sqrt_eq_rpow]
      refine Real.sqrt_le_sqrt ?_
      exact ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (by positivity) (integral_nonneg htail_nn)) hl_le
    have hsqrt_lt : Real.sqrt (4 * (2 * Real.pi) ^ n *
        ∫ p in Set.univ ×ˢ S, B₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.1 * H_energy p) < ε := by
      have hsq_pi : Real.sqrt ((2 * Real.pi) ^ n) ^ 2 = (2 * Real.pi) ^ n :=
        Real.sq_sqrt (pow_nonneg Real.two_pi_pos.le n)
      have hlt_mul : 4 * (2 * Real.pi) ^ n *
          (∫ p in Set.univ ×ˢ S, B₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.1 * H_energy p) <
          (ε / 2) ^ 2 := by
        calc 4 * (2 * Real.pi) ^ n *
              (∫ p in Set.univ ×ˢ S, B₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.1 * H_energy p)
            < 4 * (2 * Real.pi) ^ n *
                (ε / (4 * Real.sqrt ((2 * Real.pi) ^ n))) ^ 2 := by gcongr
          _ = (ε / 2) ^ 2 := by
              have hne : (2 * Real.pi) ^ n ≠ 0 := (pow_pos Real.two_pi_pos n).ne'
              rw [div_pow, mul_pow 4 (Real.sqrt ((2 * Real.pi) ^ n)) 2, hsq_pi]
              field_simp
              ring
      calc Real.sqrt (4 * (2 * Real.pi) ^ n *
            ∫ p in Set.univ ×ˢ S, B₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.1 * H_energy p)
          ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt hlt_mul.le
        _ = ε / 2 := Real.sqrt_sq (by positivity)
        _ < ε := half_lt_self hε
    exact hdist_sq.trans_lt hsqrt_lt
  obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  obtain ⟨ns, hns_tend, hns_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hu_lim).exists_seq_tendsto_ae'
  let u_mk : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℂ :=
    (Lp.aestronglyMeasurable u_lim).mk _
  have hu_mk_meas : Measurable u_mk :=
    (Lp.aestronglyMeasurable u_lim).stronglyMeasurable_mk.measurable
  have hu_mk_ae : (u_lim : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[μP] u_mk :=
    (Lp.aestronglyMeasurable u_lim).ae_eq_mk
  let H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ := fun ξ τ ↦
    (wt ξ : ℂ)⁻¹ * u_mk (ξ, τ)
  have hH_meas : Measurable (Function.uncurry H) :=
    ((Complex.continuous_ofReal.measurable.comp (hwt_meas.comp measurable_fst)).inv).mul hu_mk_meas
  have hco_all : ∀ᵐ p ∂μP, ∀ j : ℕ,
      (u_seq (ns j) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℂ) p =
        (wt p.1 : ℂ) * F_seq (ns j) p :=
    ae_all_iff.2 fun j ↦ (hF_wt_mem (ns j)).coeFn_toLp
  have hF_tend_prod : ∀ᵐ p ∂μP,
      Tendsto (fun j ↦ (wt p.1 : ℂ) * F_seq (ns j) p) atTop (𝓝 (u_mk p)) := by
    filter_upwards [hns_ae, hco_all, hu_mk_ae] with p hp hco hmk
    rw [← hmk]
    exact hp.congr hco
  have hF_tend_slice : ∀ᵐ ξ ∂volume.restrict S, ∀ᵐ τ ∂volume,
      Tendsto (fun j ↦ (wt ξ : ℂ) * F_seq (ns j) (ξ, τ)) atTop (𝓝 (u_mk (ξ, τ))) :=
    Measure.ae_ae_of_ae_prod hF_tend_prod
  refine ⟨H, hH_meas, ?_⟩
  filter_upwards [ae_restrict_mem hS_meas, h_slice_ae, hF_tend_slice] with ξ hξ h_ae_x hτ_tend hξ'
  let g_seq : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := fun k ↦
    ((hh.2.1 ξ hξ').indicator (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin n)))
      (ε := (k : ℝ) + 1)).measurableSet.nullMeasurableSet).toLp
      ((Metric.ball 0 ((k : ℝ) + 1)).indicator fun x ↦ h x ξ)
  have hg_tend : Tendsto g_seq atTop (𝓝 (calderonSliceLp hh hξ')) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsq_int : Integrable (fun x ↦ ‖h x ξ‖ ^ 2) :=
      (hh.2.1 ξ hξ').integrable_norm_pow two_ne_zero
    have hdct : Tendsto (fun k : ℕ ↦ ∫ x,
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1))ᶜ.indicator
          (fun y ↦ ‖h y ξ‖ ^ 2) x) atTop (𝓝 0) := by
      have hm_k : ∀ k : ℕ, AEStronglyMeasurable (fun x ↦
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1))ᶜ.indicator
            (fun y ↦ ‖h y ξ‖ ^ 2) x) volume := fun k ↦
        hsq_int.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet.compl
      have hbd_k : ∀ k : ℕ, ∀ᵐ x, ‖(Metric.ball (0 : EuclideanSpace ℝ (Fin n))
          ((k : ℝ) + 1))ᶜ.indicator (fun y ↦ ‖h y ξ‖ ^ 2) x‖ ≤ ‖h x ξ‖ ^ 2 := fun k ↦
        .of_forall fun x ↦ by
          by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1) <;>
            simp [hx]
      have hpt_k : ∀ᵐ x, Tendsto (fun k : ℕ ↦
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1))ᶜ.indicator
            (fun y ↦ ‖h y ξ‖ ^ 2) x) atTop (𝓝 0) := .of_forall fun x ↦ by
        obtain ⟨K₀, hK₀⟩ := exists_nat_gt ‖x‖
        refine tendsto_atTop_of_eventually_const (i₀ := K₀) fun k hk ↦ ?_
        have hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1) := by
          rw [Metric.mem_ball, dist_zero_right]
          have : (K₀ : ℝ) ≤ k := Nat.cast_le.2 hk
          linarith
        simp [hmem]
      simpa using tendsto_integral_of_dominated_convergence _ hm_k hsq_int hbd_k hpt_k
    filter_upwards [Metric.tendsto_nhds.1 hdct ((ε / 2) ^ 2) (by positivity)] with k hk
    have hnn_ind : ∀ x, 0 ≤ (Metric.ball (0 : EuclideanSpace ℝ (Fin n))
        ((k : ℝ) + 1))ᶜ.indicator (fun y ↦ ‖h y ξ‖ ^ 2) x := fun x ↦ by
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)
      · simp [hx]
      · simp only [Set.mem_compl_iff, hx, not_false_eq_true, Set.indicator_of_mem]
        exact sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg hnn_ind)] at hk
    rw [Lp.dist_edist, calderonSliceLp, Lp.edist_toLp_toLp]
    let Bk : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 ((k : ℝ) + 1)
    have hsub_eq : (Bk.indicator fun x ↦ h x ξ) - (fun x ↦ h x ξ) =
        fun x ↦ -(Bkᶜ.indicator (fun y ↦ h y ξ) x) := by
      ext x
      by_cases hx : x ∈ Bk <;> simp [hx]
    have haesm_sub : AEStronglyMeasurable
        (fun x ↦ -(Bkᶜ.indicator (fun y ↦ h y ξ) x)) volume :=
      ((hh.2.1 ξ hξ').aestronglyMeasurable.indicator
        Metric.isOpen_ball.measurableSet.compl).neg
    rw [hsub_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      haesm_sub]
    simp only [ENNReal.toReal_ofNat, one_div, eNorm_neg]
    have hen_eq : (∫⁻ x, ‖Bkᶜ.indicator (fun y ↦ h y ξ) x‖ₑ ^ (2 : ℝ)) =
        ENNReal.ofReal (∫ x, Bkᶜ.indicator (fun y ↦ ‖h y ξ‖ ^ 2) x) := by
      have hint_c : Integrable (fun x ↦ Bkᶜ.indicator (fun y ↦ ‖h y ξ‖ ^ 2) x) :=
        hsq_int.indicator Metric.isOpen_ball.measurableSet.compl
      have hl_con : (∫⁻ x, ‖Bkᶜ.indicator (fun y ↦ h y ξ) x‖ₑ ^ (2 : ℝ)) =
          ∫⁻ x, ENNReal.ofReal (Bkᶜ.indicator (fun y ↦ ‖h y ξ‖ ^ 2) x) := by
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ Bk
        · simp [hx]
        · simp only [Set.mem_compl_iff, hx, not_false_eq_true, Set.indicator_of_mem]
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
            Real.rpow_two]
      rw [hl_con, ofReal_integral_eq_lintegral_ofReal hint_c (.of_forall hnn_ind)]
    rw [hen_eq, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg hnn_ind),
      ← one_div, ← Real.sqrt_eq_rpow]
    calc Real.sqrt (∫ x, Bkᶜ.indicator (fun y ↦ ‖h y ξ‖ ^ 2) x)
        ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt hk.le
      _ = ε / 2 := Real.sqrt_sq (by positivity)
      _ < ε := half_lt_self hε
  have hfa_tend :
      Tendsto (fun j ↦
          MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ (g_seq (ns j)))
        atTop
        (𝓝 (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ
          (calderonSliceLp hh hξ'))) :=
    (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ).continuous.tendsto _
      |>.comp (hg_tend.comp hns_tend)
  obtain ⟨ms, hms_tend, hms_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hfa_tend).exists_seq_tendsto_ae'
  have hg_fa_eq : ∀ j : ℕ, ∀ᵐ τ : EuclideanSpace ℝ (Fin n),
      (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ (g_seq (ns j)) : _ → ℂ)
        τ = F_seq (ns j) (ξ, τ) := fun j ↦ by
    let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 ((ns j : ℝ) + 1)
    have hB_m : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hmem2 : MemLp (B.indicator fun x ↦ h x ξ) 2 :=
      (hh.2.1 ξ hξ').indicator hB_m.nullMeasurableSet
    have hint1 : Integrable (B.indicator fun x ↦ h x ξ) := by
      have h1_m : MemLp (B.indicator fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℂ)) 2 :=
        memLp_indicator_const 2 hB_m.nullMeasurableSet 1 (Or.inr measure_ball_lt_top.ne)
      refine (h1_m.integrable_mul hmem2).congr (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ B <;> simp [hx]
    filter_upwards [MeasureTheory.coeFn_unnormalizedFourierLp_toLp hint1 hmem2] with τ hτ
    rw [hτ, ← MeasureTheory.angularFourierEuclidean_eq_unnormalizedFourier,
      MeasureTheory.angularFourierEuclidean_apply]
    dsimp only [F_seq, B]
    have hind_eq : (fun x ↦ B.indicator (fun y ↦ h y ξ) x *
          Complex.exp (-Complex.I * ⟪x, τ⟫_ℝ)) =
        B.indicator (fun x ↦ Complex.exp (-((⟪x, τ⟫_ℝ : ℂ) * Complex.I)) * h x ξ) := by
      ext x
      by_cases hxB : x ∈ B
      · simp [hxB, mul_comm]
      · simp [hxB]
    rw [hind_eq, integral_indicator hB_m]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae h_ae_x] with x hx
    rw [hx]
  filter_upwards [hτ_tend, hms_ae, ae_all_iff.2 hg_fa_eq] with τ hτ1 hτ2 hτ_eq
  have hsub1 : Tendsto (fun i ↦ (wt ξ : ℂ) * F_seq (ns (ms i)) (ξ, τ)) atTop
      (𝓝 (u_mk (ξ, τ))) := hτ1.comp hms_tend
  have hsub2 : Tendsto (fun i ↦ (wt ξ : ℂ) * F_seq (ns (ms i)) (ξ, τ)) atTop
      (𝓝 ((wt ξ : ℂ) *
        MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ
          (calderonSliceLp hh hξ') τ)) := by
    refine (tendsto_const_nhds.mul hτ2).congr fun i ↦ ?_
    exact congrArg ((wt ξ : ℂ) * ·) (hτ_eq (ms i))
  have heq_wt := tendsto_nhds_unique hsub1 hsub2
  have hwt_ne : (wt ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hwt_pos ξ hξ).ne'
  change (wt ξ : ℂ)⁻¹ * u_mk (ξ, τ) = _
  rw [heq_wt, inv_mul_cancel_left₀ hwt_ne]

/-- Jointly measurable `(ξ, τ)` representative of the slice angular Fourier transform
`unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ (calderonSliceLp hh hξ)`. -/
def calderonSliceFourier {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : IsCalderonIntegrable h) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ :=
  (exists_measurable_calderonSliceFourier hh).choose

/-- Joint measurability of `Function.uncurry (calderonSliceFourier hh)`. -/
theorem measurable_calderonSliceFourier {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : IsCalderonIntegrable h) :
    Measurable (Function.uncurry (calderonSliceFourier hh)) :=
  (exists_measurable_calderonSliceFourier hh).choose_spec.1

/-- For a.e. `ξ ∈ (ℝ \ {0})ⁿ`, `calderonSliceFourier hh ξ` agrees almost everywhere with
`MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ (calderonSliceLp hh hξ)`. -/
theorem calderonSliceFourier_ae_eq {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : IsCalderonIntegrable h) :
    ∀ᵐ ξ ∂volume.restrict {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0},
      ∀ (hξ : ∀ i : Fin n, ξ i ≠ 0),
        calderonSliceFourier hh ξ =ᵐ[volume]
          MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ
            (calderonSliceLp hh hξ) :=
  (exists_measurable_calderonSliceFourier hh).choose_spec.2

end Papers.arxiv_2502_14832
