module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian, "New
   duality in choices of feature spaces via kernel analysis", arXiv:2501.11206,
   https://arxiv.org/abs/2501.11206. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Papers.arxiv_2501_11206.KernelDuality
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Signed-Measure Kernel Transform and Moore–Penrose Pseudoinverse

Signed-measure duality and Moore–Penrose inversion for real-valued positive-semidefinite kernels
from Subsection 7.2 of
`arXiv:2501.11206`, proved under standard Lean axioms:

1. The subspace `\mathscr{M}_2(K)` of finite signed measures `\mu` whose kernel feature map is
   Bochner-integrable with respect to the total variation `|\mu|`, together with its double-integral
   bilinear kernel pairing `\nu K \mu` and the linear measure transform `T_K : \mathscr{M}_2(K)
   → H`.
2. The separated Hilbert completion `SignedMeasureM2Completion K hK` of `\mathscr{M}_2(K)` under
   `\nu K \mu`, the isometric extension `completedKernelTransform`, and its bounded Moore–Penrose
   pseudoinverse `kernelPenroseInverse`, which coincides unconditionally with the Hilbert adjoint
   `T_K^*`.
3. The real Szegő kernel `K(x, y) = (1 - x y)^{-1}` on `(-1, 1)`, showing that `f(x) = x` in the
   separable reproducing kernel Hilbert space admits no uncompleted finite signed measure
   `\nu ∈ \mathscr{M}_2(K)` representing `T_K^* f = K^{-1} f`.

## Main declarations

* `Papers.arxiv_2501_11206.RealKernelRKHS`, `Papers.arxiv_2501_11206.SignedMeasureM2`,
  `Papers.arxiv_2501_11206.signedMeasureKernelPairing`,
  `Papers.arxiv_2501_11206.kernelMeasureTransform`,
  `Papers.arxiv_2501_11206.SignedMeasureM2PreHilbert`,
  `Papers.arxiv_2501_11206.SignedMeasureM2Completion`,
  `Papers.arxiv_2501_11206.toSignedMeasureCompletion`,
  `Papers.arxiv_2501_11206.completedKernelTransform`,
  `Papers.arxiv_2501_11206.kernelPenroseInverse`,
  `Papers.arxiv_2501_11206.kernelPenroseInverse_eq_adjoint`,
  `Papers.arxiv_2501_11206.inner_completedKernelTransform_eq_inner_kernelPenroseInverse`,
  `Papers.arxiv_2501_11206.forall_inner_kernelMeasureTransform_eq_pairing_iff`,
  `Papers.arxiv_2501_11206.realIntervalSzegoKernel`,
  `Papers.arxiv_2501_11206.not_exists_signedMeasure_adjoint_realIntervalSzego_id`.

## Source correspondence

* `\label{sec:G}` (Subsection 7.2): `RealKernelRKHS`, `SignedMeasureM2`,
  `signedMeasureKernelPairing`,
  `kernelMeasureTransform`, `SignedMeasureM2Completion`, `completedKernelTransform`,
  `kernelPenroseInverse`, `kernelPenroseInverse_eq_adjoint`,
  `inner_completedKernelTransform_eq_inner_kernelPenroseInverse`,
  `forall_inner_kernelMeasureTransform_eq_pairing_iff`, `range_kernelMeasureTransform_eq_top`, and
  `not_exists_signedMeasure_adjoint_realIntervalSzego_id`.

## Formalization Notes

* In `\label{eq:nm2}`–`\label{eq:nm3}`, the adjoint / Moore–Penrose inverse `T_K^* f = K^{-1} f`
  maps into the Hilbert completion `SignedMeasureM2Completion` rather than uncompleted finite
  signed measures: on `(-1, 1)` with `K(x, y) = (1 - x y)^{-1}`, `f(x) = x` admits no
  `ν ∈ SignedMeasureM2 K hK` satisfying `⟪T_K μ, f⟫_ℝ = μ K ν` for all `μ`
  (`not_exists_signedMeasure_adjoint_realIntervalSzego_id`).
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology lp

namespace Papers.arxiv_2501_11206

section SignedMeasureTransform

/-- Canonical real scalar reproducing kernel Hilbert space associated to `hK : Matrix.PosSemidef K`.
-/
abbrev RealKernelRKHS {X : Type*} (K : X → X → ℝ) (hK : Matrix.PosSemidef K) : Type _ :=
  hK.KolmogorovSpace

theorem kernel_realKernelRKHS_one {X : Type*} (K : X → X → ℝ) (hK : Matrix.PosSemidef K)
    (x y : X) : RKHS.kernel (RealKernelRKHS K hK) x y 1 = K x y := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK⟩
  change RKHS.kernel (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)) x y 1 = K x y
  rw [RKHS.OfKernel.kernel_ofKernel]; simp

private lemma dense_span_realKerFun_one (H : Type*) {X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] :
    (Submodule.span ℝ (Set.range fun x : X ↦ RKHS.kerFun H x 1)).topologicalClosure = ⊤ := by
  have hspan : Submodule.span ℝ {RKHS.kerFun H x v | (x : X) (v : ℝ)} =
      Submodule.span ℝ (Set.range fun x : X ↦ RKHS.kerFun H x 1) :=
    le_antisymm
      (Submodule.span_le.mpr fun _ ⟨x, v, hv⟩ ↦ by
        subst hv
        rw [show RKHS.kerFun H x v = v • RKHS.kerFun H x 1 by rw [← map_smul, smul_eq_mul, mul_one]]
        exact Submodule.smul_mem _ v (Submodule.subset_span ⟨x, rfl⟩))
      (Submodule.span_le.mpr fun _ ⟨x, hx⟩ ↦ by subst hx; exact Submodule.subset_span ⟨x, 1, rfl⟩)
  have hd := RKHS.kerFun_dense H; rwa [hspan] at hd

private def kolmogorovEquivRealRKHS (H : Type*) {X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {K : X → X → ℝ}
    (hK : Matrix.PosSemidef K) (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) :
    hK.KolmogorovSpace ≃ₗᵢ[ℝ] H :=
  hK.kolmogorovEquiv (fun x ↦ RKHS.kerFun H x 1)
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).2 (dense_span_realKerFun_one H)

private lemma totalVariation_eq_variation {X : Type*} [MeasurableSpace X]
    (μ : SignedMeasure X) : μ.totalVariation = (μ : VectorMeasure X ℝ).variation := by
  let j := μ.toJordanDecomposition
  obtain ⟨S, hS_meas, -, -, hpos_S, hneg_Sc⟩ := j.exists_compl_positive_negative
  have hμ_eq : μ = j.posPart.toSignedMeasure - j.negPart.toSignedMeasure :=
    μ.toSignedMeasure_toJordanDecomposition.symm
  have hpos_rest : j.posPart.restrict S = 0 := Measure.restrict_eq_zero.mpr hpos_S
  have hneg_rest : j.negPart.restrict Sᶜ = 0 := Measure.restrict_eq_zero.mpr hneg_Sc
  have hpos_rest_c : j.posPart.restrict Sᶜ = j.posPart := by
    have h := Measure.restrict_add_restrict_compl (μ := j.posPart) hS_meas
    rwa [hpos_rest, zero_add] at h
  have hneg_rest_s : j.negPart.restrict S = j.negPart := by
    have h := Measure.restrict_add_restrict_compl (μ := j.negPart) hS_meas
    rwa [hneg_rest, add_zero] at h
  have hμS : μ.restrict S = -j.negPart.toSignedMeasure := by
    rw [hμ_eq, VectorMeasure.restrict_sub, VectorMeasure.restrict_toSignedMeasure hS_meas,
      VectorMeasure.restrict_toSignedMeasure hS_meas, Measure.toSignedMeasure_congr hpos_rest,
      Measure.toSignedMeasure_congr hneg_rest_s, Measure.toSignedMeasure_zero, zero_sub]
  have hμSc : μ.restrict Sᶜ = j.posPart.toSignedMeasure := by
    rw [hμ_eq, VectorMeasure.restrict_sub, VectorMeasure.restrict_toSignedMeasure hS_meas.compl,
      VectorMeasure.restrict_toSignedMeasure hS_meas.compl,
      Measure.toSignedMeasure_congr hpos_rest_c, Measure.toSignedMeasure_congr hneg_rest,
      Measure.toSignedMeasure_zero, sub_zero]
  rw [SignedMeasure.totalVariation,
    ← Measure.restrict_add_restrict_compl (μ := (μ : VectorMeasure X ℝ).variation) hS_meas,
    ← VectorMeasure.variation_restrict hS_meas, ← VectorMeasure.variation_restrict hS_meas.compl,
    hμS, hμSc, VectorMeasure.variation_neg, Measure.variation_toSignedMeasure,
    Measure.variation_toSignedMeasure, add_comm]

/-- Subspace `\mathscr{M}_2(K)` of finite signed measures `μ` on `X` whose kernel feature map is
Bochner-integrable with respect to `μ.totalVariation`. -/
@[expose]
def SignedMeasureM2 {X : Type*} [MeasurableSpace X] (K : X → X → ℝ) (hK : Matrix.PosSemidef K) :
    Submodule ℝ (SignedMeasure X) where
  carrier := {μ : SignedMeasure X | Integrable hK.kolmogorovFeature μ.totalVariation}
  zero_mem' := by
    change Integrable hK.kolmogorovFeature (0 : SignedMeasure X).totalVariation
    rw [SignedMeasure.totalVariation_zero]; exact integrable_zero_measure
  add_mem' {μ ν} hμ hν := by
    change Integrable hK.kolmogorovFeature (μ + ν).totalVariation
    rw [totalVariation_eq_variation]; refine (hμ.add_measure hν).mono_measure ?_
    rw [totalVariation_eq_variation, totalVariation_eq_variation]
    exact VectorMeasure.variation_add_le
  smul_mem' r μ hμ := by
    change Integrable hK.kolmogorovFeature (r • μ).totalVariation
    rw [totalVariation_eq_variation, VectorMeasure.variation_smul, ← totalVariation_eq_variation]
    exact hμ.smul_measure (by simp)

/-- Definitional carrier of `SignedMeasureM2`. -/
theorem signedMeasureM2_def {X : Type*} [MeasurableSpace X] (K : X → X → ℝ)
    (hK : Matrix.PosSemidef K) (μ : SignedMeasure X) :
    (μ ∈ SignedMeasureM2 K hK) = Integrable hK.kolmogorovFeature μ.totalVariation := rfl

@[simp, grind =]
theorem mem_signedMeasureM2_iff {X : Type*} [MeasurableSpace X] {K : X → X → ℝ}
    {hK : Matrix.PosSemidef K} {μ : SignedMeasure X} :
    μ ∈ SignedMeasureM2 K hK ↔ Integrable hK.kolmogorovFeature μ.totalVariation := Iff.rfl

/-- On a compact space with Borel-compatible measurable sets, every finite signed measure belongs
to `SignedMeasureM2 K hK` for any jointly continuous kernel `K`. -/
theorem signedMeasureM2_eq_top_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hKc : Continuous (Function.uncurry K)) : SignedMeasureM2 K hK = ⊤ :=
  eq_top_iff.mpr fun μ _ ↦ hK.integrable_kolmogorovFeature hKc μ.totalVariation

/-- Every Dirac signed measure belongs to `SignedMeasureM2 K hK` on a measurable-singleton space. -/
theorem dirac_mem_signedMeasureM2 {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : X → X → ℝ) (hK : Matrix.PosSemidef K) (x : X) :
    (Measure.dirac x).toSignedMeasure ∈ SignedMeasureM2 K hK := by
  rw [mem_signedMeasureM2_iff, totalVariation_eq_variation, Measure.variation_toSignedMeasure]
  exact integrable_dirac (by simp)

/-- Double-integral bilinear kernel pairing `\nu K \mu` on `SignedMeasureM2 K hK`. -/
@[expose]
def signedMeasureKernelPairing {X : Type*} [MeasurableSpace X] (K : X → X → ℝ)
    (hK : Matrix.PosSemidef K) (ν μ : SignedMeasureM2 K hK) : ℝ :=
  let νPos := (ν : SignedMeasure X).toJordanDecomposition.posPart
  let νNeg := (ν : SignedMeasure X).toJordanDecomposition.negPart
  let μPos := (μ : SignedMeasure X).toJordanDecomposition.posPart
  let μNeg := (μ : SignedMeasure X).toJordanDecomposition.negPart
  ∫ y, (∫ x, K x y ∂νPos - ∫ x, K x y ∂νNeg) ∂μPos -
    ∫ y, (∫ x, K x y ∂νPos - ∫ x, K x y ∂νNeg) ∂μNeg

/-- Definitional unfolding of `signedMeasureKernelPairing`. -/
theorem signedMeasureKernelPairing_def {X : Type*} [MeasurableSpace X] (K : X → X → ℝ)
    (hK : Matrix.PosSemidef K) (ν μ : SignedMeasureM2 K hK) :
    signedMeasureKernelPairing K hK ν μ =
      ∫ y, (∫ x, K x y ∂(ν : SignedMeasure X).toJordanDecomposition.posPart -
          ∫ x, K x y ∂(ν : SignedMeasure X).toJordanDecomposition.negPart)
        ∂(μ : SignedMeasure X).toJordanDecomposition.posPart -
      ∫ y, (∫ x, K x y ∂(ν : SignedMeasure X).toJordanDecomposition.posPart -
          ∫ x, K x y ∂(ν : SignedMeasure X).toJordanDecomposition.negPart)
        ∂(μ : SignedMeasure X).toJordanDecomposition.negPart := rfl

private lemma integral_posPart_sub_negPart_eq {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : X → E} {μ : SignedMeasure X}
    {α₁ α₂ : Measure X} [IsFiniteMeasure α₁] [IsFiniteMeasure α₂]
    (hμ_eq : μ = α₁.toSignedMeasure - α₂.toSignedMeasure)
    (hpos : Integrable Φ μ.toJordanDecomposition.posPart)
    (hneg : Integrable Φ μ.toJordanDecomposition.negPart)
    (hα₁ : Integrable Φ α₁) (hα₂ : Integrable Φ α₂) :
    ∫ x, Φ x ∂μ.toJordanDecomposition.posPart - ∫ x, Φ x ∂μ.toJordanDecomposition.negPart =
      ∫ x, Φ x ∂α₁ - ∫ x, Φ x ∂α₂ := by
  have hsm : (μ.toJordanDecomposition.posPart + α₂).toSignedMeasure =
      (α₁ + μ.toJordanDecomposition.negPart).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    exact sub_eq_sub_iff_add_eq_add.mp (μ.toSignedMeasure_toJordanDecomposition.trans hμ_eq)
  have hint_eq := congrArg (fun m : Measure X ↦ ∫ x, Φ x ∂m)
    (Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp hsm)
  rw [integral_add_measure hpos hα₂, integral_add_measure hα₁ hneg] at hint_eq
  exact sub_eq_sub_iff_add_eq_add.mpr hint_eq

section WithRealRKHS

variable (H : Type*) {X : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- Membership in `SignedMeasureM2 K hK` is equivalent to Bochner integrability of
`x ↦ RKHS.kerFun H x 1` with respect to `μ.totalVariation`. -/
theorem mem_signedMeasureM2_iff_integrable_kerFun {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) (μ : SignedMeasure X) :
    μ ∈ SignedMeasureM2 K hK ↔ Integrable (fun x ↦ RKHS.kerFun H x 1) μ.totalVariation := by
  let U := kolmogorovEquivRealRKHS H hK hker
  have hUf : ∀ x, U (hK.kolmogorovFeature x) = RKHS.kerFun H x 1 := hK.kolmogorovEquiv_apply _ _ _
  refine ⟨fun hμ ↦ (U.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hμ).congr
    (ae_of_all _ hUf), fun hμ ↦ ?_⟩
  refine (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hμ).congr
    (ae_of_all _ fun x ↦ ?_)
  change U.symm (RKHS.kerFun H x 1) = hK.kolmogorovFeature x
  have hx : U.symm (U (hK.kolmogorovFeature x)) = hK.kolmogorovFeature x := U.symm_apply_apply _
  rwa [hUf x] at hx

/-- When `x ↦ RKHS.kerFun H x 1` is strongly measurable, `μ ∈ SignedMeasureM2 K hK` is equivalent to
`∫⁻ x, ENNReal.ofReal √(K x x) ∂μ.totalVariation < ⊤`. -/
theorem mem_signedMeasureM2_iff_lintegral_sqrt_diag_lt_top {K : X → X → ℝ}
    (hK : Matrix.PosSemidef K) (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) {μ : SignedMeasure X}
    (hmeas : AEStronglyMeasurable (fun x ↦ RKHS.kerFun H x 1) μ.totalVariation) :
    μ ∈ SignedMeasureM2 K hK ↔
      ∫⁻ x, ENNReal.ofReal (Real.sqrt (K x x)) ∂μ.totalVariation < (⊤ : ℝ≥0∞) := by
  rw [mem_signedMeasureM2_iff_integrable_kerFun H hK hker μ, Integrable, and_iff_right hmeas,
    hasFiniteIntegral_iff_norm]
  have hnorm : ∀ x : X, ‖RKHS.kerFun H x 1‖ = Real.sqrt (K x x) := fun x ↦ by
    have hsq : ‖RKHS.kerFun H x 1‖ ^ 2 = K x x := by
      rw [← real_inner_self_eq_norm_sq, (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).2 x x]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hnorm]

/-- Finite diagonal integral `∫⁻ x, ENNReal.ofReal (K x x) ∂μ.totalVariation < ⊤` implies
`μ ∈ SignedMeasureM2 K hK` when `x ↦ RKHS.kerFun H x 1` is strongly measurable. -/
theorem mem_signedMeasureM2_of_lintegral_diag_lt_top {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) {μ : SignedMeasure X}
    (hmeas : AEStronglyMeasurable (fun x ↦ RKHS.kerFun H x 1) μ.totalVariation)
    (hdiag : ∫⁻ x, ENNReal.ofReal (K x x) ∂μ.totalVariation < (⊤ : ℝ≥0∞)) :
    μ ∈ SignedMeasureM2 K hK := by
  rw [mem_signedMeasureM2_iff_lintegral_sqrt_diag_lt_top H hK hker hmeas]
  have hle : ∫⁻ x, ENNReal.ofReal (Real.sqrt (K x x)) ∂μ.totalVariation ≤
      ∫⁻ x, ((1 : ℝ≥0∞) + ENNReal.ofReal (K x x)) ∂μ.totalVariation :=
    lintegral_mono fun x ↦ by
      have h0 : 0 ≤ K x x := by simpa using hK.diag_nonneg (i := x)
      have hsq : Real.sqrt (K x x) ≤ 1 + K x x := by
        nlinarith [Real.sq_sqrt h0, sq_nonneg (Real.sqrt (K x x) - 1)]
      calc ENNReal.ofReal (Real.sqrt (K x x))
          ≤ ENNReal.ofReal (1 + K x x) := ENNReal.ofReal_le_ofReal hsq
        _ = 1 + ENNReal.ofReal (K x x) := by
          rw [ENNReal.ofReal_add zero_le_one h0, ENNReal.ofReal_one]
  refine hle.trans_lt ?_
  rw [lintegral_add_left measurable_const]
  exact ENNReal.add_lt_top.mpr ⟨by simp [measure_lt_top], hdiag⟩

private lemma integrable_kerFun_parts {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) {μ : SignedMeasure X}
    (hμ : μ ∈ SignedMeasureM2 K hK) :
    Integrable (fun x ↦ RKHS.kerFun H x 1) μ.toJordanDecomposition.posPart ∧
      Integrable (fun x ↦ RKHS.kerFun H x 1) μ.toJordanDecomposition.negPart :=
  let h := (mem_signedMeasureM2_iff_integrable_kerFun H hK hker μ).mp hμ
  ⟨h.mono_measure (Measure.le_add_right le_rfl), h.mono_measure (Measure.le_add_left le_rfl)⟩

/-- Linear kernel measure transform `T_K : SignedMeasureM2 K hK →ₗ[ℝ] H` sending `\mu` to
`∫ x, RKHS.kerFun H x 1 ∂\mu⁺ - ∫ x, RKHS.kerFun H x 1 ∂\mu⁻`. -/
@[expose]
def kernelMeasureTransform {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) : SignedMeasureM2 K hK →ₗ[ℝ] H where
  toFun μ :=
    ∫ x, RKHS.kerFun H x 1 ∂(μ : SignedMeasure X).toJordanDecomposition.posPart -
      ∫ x, RKHS.kerFun H x 1 ∂(μ : SignedMeasure X).toJordanDecomposition.negPart
  map_add' μ ν := by
    obtain ⟨hμp, hμn⟩ := integrable_kerFun_parts H hK hker μ.2
    obtain ⟨hνp, hνn⟩ := integrable_kerFun_parts H hK hker ν.2
    obtain ⟨hsp, hsn⟩ := integrable_kerFun_parts H hK hker (μ + ν).2
    have hadd_eq : ((μ + ν : SignedMeasureM2 K hK) : SignedMeasure X) =
        ((μ : SignedMeasure X).toJordanDecomposition.posPart +
          (ν : SignedMeasure X).toJordanDecomposition.posPart).toSignedMeasure -
        ((μ : SignedMeasure X).toJordanDecomposition.negPart +
          (ν : SignedMeasure X).toJordanDecomposition.negPart).toSignedMeasure := by
      rw [Submodule.coe_add, Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
      have h1 := (μ : SignedMeasure X).toSignedMeasure_toJordanDecomposition.symm
      have h2 := (ν : SignedMeasure X).toSignedMeasure_toJordanDecomposition.symm
      calc (μ : SignedMeasure X) + (ν : SignedMeasure X)
          = ((μ : SignedMeasure X).toJordanDecomposition.posPart.toSignedMeasure -
              (μ : SignedMeasure X).toJordanDecomposition.negPart.toSignedMeasure) +
            ((ν : SignedMeasure X).toJordanDecomposition.posPart.toSignedMeasure -
              (ν : SignedMeasure X).toJordanDecomposition.negPart.toSignedMeasure) :=
            congrArg₂ (· + ·) h1 h2
        _ = _ := by abel
    rw [integral_posPart_sub_negPart_eq hadd_eq hsp hsn (hμp.add_measure hνp) (hμn.add_measure hνn),
      integral_add_measure hμp hνp, integral_add_measure hμn hνn]; abel
  map_smul' r μ := by
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower]
    rw [SignedMeasure.toJordanDecomposition_smul_real]
    by_cases hr : 0 ≤ r
    · rw [JordanDecomposition.real_smul_posPart_nonneg _ _ hr,
        JordanDecomposition.real_smul_negPart_nonneg _ _ hr,
        integral_smul_nnreal_measure, integral_smul_nnreal_measure,
        NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal r hr, smul_sub]
    · have hr' : r < 0 := not_le.mp hr
      rw [JordanDecomposition.real_smul_posPart_neg _ _ hr',
        JordanDecomposition.real_smul_negPart_neg _ _ hr',
        integral_smul_nnreal_measure, integral_smul_nnreal_measure,
        NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal (-r) (by linarith),
        neg_smul, neg_smul, sub_neg_eq_add, smul_sub, neg_add_eq_sub]

/-- Definitional formula for `kernelMeasureTransform`. -/
theorem kernelMeasureTransform_def {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) (μ : SignedMeasureM2 K hK) :
    kernelMeasureTransform H hK hker μ =
      ∫ x, RKHS.kerFun H x 1 ∂(μ : SignedMeasure X).toJordanDecomposition.posPart -
        ∫ x, RKHS.kerFun H x 1 ∂(μ : SignedMeasure X).toJordanDecomposition.negPart := rfl

@[simp]
theorem kernelMeasureTransform_dirac [MeasurableSingletonClass X] {K : X → X → ℝ}
    (hK : Matrix.PosSemidef K) (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) (x : X) :
    kernelMeasureTransform H hK hker ⟨(Measure.dirac x).toSignedMeasure,
      dirac_mem_signedMeasureM2 K hK x⟩ = RKHS.kerFun H x 1 := by
  obtain ⟨hp, hn⟩ := integrable_kerFun_parts H hK hker (dirac_mem_signedMeasureM2 K hK x)
  rw [kernelMeasureTransform_def, integral_posPart_sub_negPart_eq (α₁ := Measure.dirac x)
    (α₂ := 0) (by simp) hp hn (integrable_dirac (by simp)) integrable_zero_measure]
  rw [integral_dirac, integral_zero_measure, sub_zero]

/-- Inner product `⟪kernelMeasureTransform H hK hker μ, f⟫_ℝ` equals
`∫ x, f x ∂μ⁺ - ∫ x, f x ∂μ⁻`. -/
theorem inner_kernelMeasureTransform_left {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) (μ : SignedMeasureM2 K hK) (f : H) :
    ⟪kernelMeasureTransform H hK hker μ, f⟫_ℝ =
      ∫ x, f x ∂(μ : SignedMeasure X).toJordanDecomposition.posPart -
        ∫ x, f x ∂(μ : SignedMeasure X).toJordanDecomposition.negPart := by
  obtain ⟨hp, hn⟩ := integrable_kerFun_parts H hK hker μ.2
  rw [real_inner_comm, kernelMeasureTransform_def, inner_sub_right]
  have h1 := (innerSL ℝ f).integral_comp_comm hp
  have h2 := (innerSL ℝ f).integral_comp_comm hn
  have hval : ∀ x : X, (innerSL ℝ f) (RKHS.kerFun H x 1) = f x := fun x ↦ by
    change ⟪f, RKHS.kerFun H x 1⟫_ℝ = f x
    rw [RKHS.inner_kerFun, RCLike.inner_apply, RCLike.conj_to_real, one_mul]
  rw [show ∫ x, (innerSL ℝ f) (RKHS.kerFun H x 1)
      ∂(μ : SignedMeasure X).toJordanDecomposition.posPart =
    ∫ x, f x ∂(μ : SignedMeasure X).toJordanDecomposition.posPart from
      integral_congr_ae (ae_of_all _ hval)] at h1
  rw [show ∫ x, (innerSL ℝ f) (RKHS.kerFun H x 1)
      ∂(μ : SignedMeasure X).toJordanDecomposition.negPart =
    ∫ x, f x ∂(μ : SignedMeasure X).toJordanDecomposition.negPart from
      integral_congr_ae (ae_of_all _ hval)] at h2
  change ((innerSL ℝ f)
      (∫ x, RKHS.kerFun H x 1 ∂(μ : SignedMeasure X).toJordanDecomposition.posPart)) -
    ((innerSL ℝ f)
      (∫ x, RKHS.kerFun H x 1 ∂(μ : SignedMeasure X).toJordanDecomposition.negPart)) = _
  rw [← h1, ← h2]

@[simp, grind =]
theorem kernelMeasureTransform_apply_eval {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) (μ : SignedMeasureM2 K hK) (y : X) :
    kernelMeasureTransform H hK hker μ y =
      ∫ x, K x y ∂(μ : SignedMeasure X).toJordanDecomposition.posPart -
        ∫ x, K x y ∂(μ : SignedMeasure X).toJordanDecomposition.negPart := by
  have hrep : kernelMeasureTransform H hK hker μ y =
      ⟪kernelMeasureTransform H hK hker μ, RKHS.kerFun H y 1⟫_ℝ := by
    rw [RKHS.inner_kerFun, RCLike.inner_apply, RCLike.conj_to_real, one_mul]
  rw [hrep, inner_kernelMeasureTransform_left]
  exact congrArg₂ (· - ·)
    (integral_congr_ae (ae_of_all _ fun x ↦ (RKHS.kerFun_apply (H := H) y 1 x).trans (hker x y)))
    (integral_congr_ae (ae_of_all _ fun x ↦ (RKHS.kerFun_apply (H := H) y 1 x).trans (hker x y)))

/-- Inner product of two kernel measure transforms equals `signedMeasureKernelPairing K hK ν μ`. -/
theorem inner_kernelMeasureTransform_self {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) (ν μ : SignedMeasureM2 K hK) :
    ⟪kernelMeasureTransform H hK hker ν, kernelMeasureTransform H hK hker μ⟫_ℝ =
      signedMeasureKernelPairing K hK ν μ := by
  rw [real_inner_comm, inner_kernelMeasureTransform_left]
  simp_rw [kernelMeasureTransform_apply_eval H hK hker ν]; rfl

/-- **Isometry identity** `‖kernelMeasureTransform H hK hker μ‖ ^ 2 = signedMeasureKernelPairing K
hK μ μ`. -/
theorem norm_kernelMeasureTransform_sq {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) (μ : SignedMeasureM2 K hK) :
    ‖kernelMeasureTransform H hK hker μ‖ ^ 2 = signedMeasureKernelPairing K hK μ μ := by
  rw [← real_inner_self_eq_norm_sq, inner_kernelMeasureTransform_self]

end WithRealRKHS

/-- Symmetry of `signedMeasureKernelPairing`. -/
theorem signedMeasureKernelPairing_symm {X : Type*} [MeasurableSpace X] (K : X → X → ℝ)
    (hK : Matrix.PosSemidef K) (ν μ : SignedMeasureM2 K hK) :
    signedMeasureKernelPairing K hK ν μ = signedMeasureKernelPairing K hK μ ν := by
  rw [← inner_kernelMeasureTransform_self (RealKernelRKHS K hK) hK (kernel_realKernelRKHS_one K hK),
    real_inner_comm,
    inner_kernelMeasureTransform_self (RealKernelRKHS K hK) hK (kernel_realKernelRKHS_one K hK)]

/-- Pre-Hilbert wrapper on `SignedMeasureM2 K hK` carrying `signedMeasureKernelPairing K hK`. -/
@[ext]
structure SignedMeasureM2PreHilbert {X : Type*} [MeasurableSpace X] (K : X → X → ℝ)
    (hK : Matrix.PosSemidef K) where
  /-- Underlying finite-energy signed measure in `SignedMeasureM2 K hK`. -/
  val : SignedMeasureM2 K hK

namespace SignedMeasureM2PreHilbert

variable {X : Type*} [MeasurableSpace X] {K : X → X → ℝ} {hK : Matrix.PosSemidef K}

instance : Zero (SignedMeasureM2PreHilbert K hK) := ⟨⟨0⟩⟩
instance : Add (SignedMeasureM2PreHilbert K hK) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
instance : Neg (SignedMeasureM2PreHilbert K hK) := ⟨fun a ↦ ⟨-a.val⟩⟩
instance : Sub (SignedMeasureM2PreHilbert K hK) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
instance {R : Type*} [SMul R (SignedMeasureM2 K hK)] : SMul R (SignedMeasureM2PreHilbert K hK) :=
  ⟨fun r a ↦ ⟨r • a.val⟩⟩

instance : AddCommGroup (SignedMeasureM2PreHilbert K hK) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ SignedMeasureM2PreHilbert.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (SignedMeasureM2PreHilbert K hK) :=
  Function.Injective.module ℝ ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ SignedMeasureM2PreHilbert.ext) (fun _ _ ↦ rfl)

instance : PreInnerProductSpace.Core ℝ (SignedMeasureM2PreHilbert K hK) where
  inner ν μ := signedMeasureKernelPairing K hK ν.val μ.val
  conj_inner_symm ν μ := by simpa using signedMeasureKernelPairing_symm K hK μ.val ν.val
  add_left ν₁ ν₂ μ := by
    change signedMeasureKernelPairing K hK (ν₁.val + ν₂.val) μ.val = _
    simp only [← inner_kernelMeasureTransform_self (RealKernelRKHS K hK) hK
      (kernel_realKernelRKHS_one K hK), map_add, inner_add_left]
  smul_left ν μ r := by
    change signedMeasureKernelPairing K hK (r • ν.val) μ.val = _
    simp only [← inner_kernelMeasureTransform_self (RealKernelRKHS K hK) hK
      (kernel_realKernelRKHS_one K hK), map_smul, inner_smul_left]
  re_inner_nonneg μ := by
    rw [RCLike.re_to_real, ← norm_kernelMeasureTransform_sq (RealKernelRKHS K hK) hK
      (kernel_realKernelRKHS_one K hK)]
    exact sq_nonneg _

@[reducible]
instance : SeminormedAddCommGroup (SignedMeasureM2PreHilbert K hK) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ (SignedMeasureM2PreHilbert K hK) := InnerProductSpace.ofCore _

end SignedMeasureM2PreHilbert

/-- Separated Hilbert completion of `SignedMeasureM2 K hK` under `signedMeasureKernelPairing K hK`.
-/
abbrev SignedMeasureM2Completion {X : Type*} [MeasurableSpace X] (K : X → X → ℝ)
    (hK : Matrix.PosSemidef K) : Type _ :=
  UniformSpace.Completion (SignedMeasureM2PreHilbert K hK)

/-- Canonical linear map embedding `SignedMeasureM2 K hK` into `SignedMeasureM2Completion K hK`. -/
def toSignedMeasureCompletion {X : Type*} [MeasurableSpace X] (K : X → X → ℝ)
    (hK : Matrix.PosSemidef K) :
    SignedMeasureM2 K hK →ₗ[ℝ] SignedMeasureM2Completion K hK where
  toFun μ := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (⟨μ⟩ : SignedMeasureM2PreHilbert K hK)
  map_add' μ ν := map_add (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ))
    (⟨μ⟩ : SignedMeasureM2PreHilbert K hK) ⟨ν⟩
  map_smul' r μ := map_smul (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ)) r
    (⟨μ⟩ : SignedMeasureM2PreHilbert K hK)

/-- Dense range of `toSignedMeasureCompletion K hK`. -/
theorem denseRange_toSignedMeasureCompletion {X : Type*} [MeasurableSpace X] (K : X → X → ℝ)
    (hK : Matrix.PosSemidef K) : DenseRange (toSignedMeasureCompletion K hK) := by
  refine UniformSpace.Completion.denseRange_coe.mono ?_; rintro _ ⟨⟨μ⟩, rfl⟩; exact ⟨μ, rfl⟩

@[simp, grind =]
theorem inner_toSignedMeasureCompletion {X : Type*} [MeasurableSpace X] (K : X → X → ℝ)
    (hK : Matrix.PosSemidef K) (ν μ : SignedMeasureM2 K hK) :
    ⟪toSignedMeasureCompletion K hK ν, toSignedMeasureCompletion K hK μ⟫_ℝ =
      signedMeasureKernelPairing K hK ν μ :=
  UniformSpace.Completion.inner_coe (𝕜 := ℝ) (⟨ν⟩ : SignedMeasureM2PreHilbert K hK) ⟨μ⟩

@[simp]
theorem norm_toSignedMeasureCompletion_sq {X : Type*} [MeasurableSpace X] (K : X → X → ℝ)
    (hK : Matrix.PosSemidef K) (μ : SignedMeasureM2 K hK) :
    ‖toSignedMeasureCompletion K hK μ‖ ^ 2 = signedMeasureKernelPairing K hK μ μ := by
  rw [← real_inner_self_eq_norm_sq, inner_toSignedMeasureCompletion]

section CompletedTransform

variable (H : Type*) {X : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

private def preHilbertMeasureTransformCLM {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) : SignedMeasureM2PreHilbert K hK →L[ℝ] H :=
  ({ toFun := fun u ↦ kernelMeasureTransform H hK hker u.val
     map_add' := fun u v ↦ map_add (kernelMeasureTransform H hK hker) u.val v.val
     map_smul' := fun r u ↦ map_smul (kernelMeasureTransform H hK hker) r u.val } :
    SignedMeasureM2PreHilbert K hK →ₗ[ℝ] H).mkContinuous 1 fun u ↦ by
    rw [one_mul]
    have h1 : ‖kernelMeasureTransform H hK hker u.val‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_kernelMeasureTransform_sq H hK hker u.val, ← real_inner_self_eq_norm_sq]; rfl
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1)

/-- Completed bounded linear kernel transform `SignedMeasureM2Completion K hK →L[ℝ] H`. -/
def completedKernelTransform {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) : SignedMeasureM2Completion K hK →L[ℝ] H :=
  (preHilbertMeasureTransformCLM H hK hker).extend
    (UniformSpace.Completion.toComplL :
      SignedMeasureM2PreHilbert K hK →L[ℝ] SignedMeasureM2Completion K hK)

@[simp, grind =]
theorem completedKernelTransform_toCompletion {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) (μ : SignedMeasureM2 K hK) :
    completedKernelTransform H hK hker (toSignedMeasureCompletion K hK μ) =
      kernelMeasureTransform H hK hker μ := by
  let e : SignedMeasureM2PreHilbert K hK →L[ℝ] SignedMeasureM2Completion K hK :=
    UniformSpace.Completion.toComplL
  have hcoe : (⇑e : SignedMeasureM2PreHilbert K hK → SignedMeasureM2Completion K hK) =
      UniformSpace.Completion.coe' := funext fun _ ↦ rfl
  have hd : DenseRange e := by rw [hcoe]; exact UniformSpace.Completion.denseRange_coe
  have hi : IsUniformInducing e := by
    rw [hcoe]; exact UniformSpace.Completion.isUniformInducing_coe _
  exact (preHilbertMeasureTransformCLM H hK hker).extend_eq hd hi
    (⟨μ⟩ : SignedMeasureM2PreHilbert K hK)

/-- `completedKernelTransform` preserves norms (`‖completedKernelTransform u‖ = ‖u‖`). -/
theorem norm_completedKernelTransform {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) (u : SignedMeasureM2Completion K hK) :
    ‖completedKernelTransform H hK hker u‖ = ‖u‖ :=
  (denseRange_toSignedMeasureCompletion K hK).induction_on u
    (isClosed_eq (completedKernelTransform H hK hker).continuous.norm continuous_norm) fun μ ↦ by
      rw [completedKernelTransform_toCompletion]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        ((norm_kernelMeasureTransform_sq H hK hker μ).trans
          (norm_toSignedMeasureCompletion_sq K hK μ).symm)

/-- `completedKernelTransform` is an `Isometry`. -/
theorem isometry_completedKernelTransform {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) :
    Isometry (completedKernelTransform H hK hker) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_completedKernelTransform H hK hker)

/-- The range of `completedKernelTransform` is closed in `H`. -/
theorem isClosed_range_completedKernelTransform {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) :
    IsClosed ((completedKernelTransform H hK hker).range : Set H) :=
  (isometry_completedKernelTransform H hK hker).isClosedEmbedding.isClosed_range

/-- When singletons are measurable, `completedKernelTransform` is surjective onto `H`. -/
theorem surjective_completedKernelTransform [MeasurableSingletonClass X] {K : X → X → ℝ}
    (hK : Matrix.PosSemidef K) (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) :
    Function.Surjective (completedKernelTransform H hK hker) := by
  have hsub : (Submodule.span ℝ (Set.range fun x : X ↦ RKHS.kerFun H x 1) : Set H) ⊆
      ((completedKernelTransform H hK hker).range : Set H) :=
    Submodule.span_le.mpr fun _ ⟨x, hx⟩ ↦ by
      subst hx
      exact ⟨toSignedMeasureCompletion K hK
        ⟨(Measure.dirac x).toSignedMeasure, dirac_mem_signedMeasureM2 K hK x⟩,
        (completedKernelTransform_toCompletion H hK hker _).trans
          (kernelMeasureTransform_dirac H hK hker x)⟩
  intro f
  have hf : f ∈ closure (Submodule.span ℝ (Set.range fun x : X ↦ RKHS.kerFun H x 1) : Set H) := by
    change f ∈ (Submodule.span ℝ (Set.range fun x : X ↦ RKHS.kerFun H x 1)).topologicalClosure
    rw [dense_span_realKerFun_one H]; trivial
  exact (isClosed_range_completedKernelTransform H hK hker).closure_subset_iff.mpr hsub hf

/-- Bounded Moore–Penrose pseudoinverse `K⁻¹ : H →L[ℝ] SignedMeasureM2Completion K hK` of
`completedKernelTransform`. -/
@[expose]
def kernelPenroseInverse {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) : H →L[ℝ] SignedMeasureM2Completion K hK :=
  (completedKernelTransform H hK hker).moorePenrose
    (isClosed_range_completedKernelTransform H hK hker)

/-- Definitional unfolding of `kernelPenroseInverse`. -/
theorem kernelPenroseInverse_def {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) :
    kernelPenroseInverse H hK hker =
      (completedKernelTransform H hK hker).moorePenrose
        (isClosed_range_completedKernelTransform H hK hker) := rfl

/-- Because `completedKernelTransform` is a Hilbert-space isometry, its bounded Moore–Penrose
pseudoinverse `kernelPenroseInverse` equals its Hilbert adjoint unconditionally. -/
theorem kernelPenroseInverse_eq_adjoint {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) :
    kernelPenroseInverse H hK hker = (completedKernelTransform H hK hker).adjoint := by
  let T := completedKernelTransform H hK hker
  have hclosed := isClosed_range_completedKernelTransform H hK hker
  have hleft : ∀ u, T.adjoint (T u) = u := fun u ↦ by
    simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using
      DFunLike.congr_fun
        (ContinuousLinearMap.adjoint_comp_self_eq_one_of_isometry
          (isometry_completedKernelTransform H hK hker)) u
  refine ((T.eq_moorePenrose_iff_isMoorePenroseInverse hclosed T.adjoint).mp ?_).symm
  exact
    { comp_comp_self := LinearMap.ext fun u ↦ by change T (T.adjoint (T u)) = T u; rw [hleft]
      comp_comp_self' := LinearMap.ext fun f ↦ by
        change T.adjoint (T (T.adjoint f)) = T.adjoint f; rw [hleft]
      isSymmetric_comp := fun f g ↦ by
        change ⟪T (T.adjoint f), g⟫_ℝ = ⟪f, T (T.adjoint g)⟫_ℝ
        rw [← ContinuousLinearMap.adjoint_inner_right T (T.adjoint f) g,
          ← ContinuousLinearMap.adjoint_inner_left T (T.adjoint g) f]
      isSymmetric_comp' := fun u v ↦ by
        change ⟪T.adjoint (T u), v⟫_ℝ = ⟪u, T.adjoint (T v)⟫_ℝ; rw [hleft, hleft] }

/-- **Completed adjoint duality** for the kernel transform and its Penrose inverse:
`⟪completedKernelTransform (toSignedMeasureCompletion μ), f⟫_ℝ =
⟪toSignedMeasureCompletion μ, kernelPenroseInverse f⟫_ℝ` for all `μ : SignedMeasureM2 K hK` and
`f : H`. -/
theorem inner_completedKernelTransform_eq_inner_kernelPenroseInverse {K : X → X → ℝ}
    (hK : Matrix.PosSemidef K) (hker : ∀ x y, RKHS.kernel H x y 1 = K x y)
    (μ : SignedMeasureM2 K hK) (f : H) :
    ⟪completedKernelTransform H hK hker (toSignedMeasureCompletion K hK μ), f⟫_ℝ =
      ⟪toSignedMeasureCompletion K hK μ, kernelPenroseInverse H hK hker f⟫_ℝ := by
  rw [kernelPenroseInverse_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- On a measurable-singleton space, an uncompleted signed measure `ν : SignedMeasureM2 K hK`
satisfies `∀ μ, ⟪kernelMeasureTransform μ, f⟫_ℝ = signedMeasureKernelPairing K hK μ ν` if and only
if `kernelMeasureTransform ν = f`. -/
theorem forall_inner_kernelMeasureTransform_eq_pairing_iff [MeasurableSingletonClass X]
    {K : X → X → ℝ} (hK : Matrix.PosSemidef K) (hker : ∀ x y, RKHS.kernel H x y 1 = K x y)
    (f : H) (ν : SignedMeasureM2 K hK) :
    (∀ μ : SignedMeasureM2 K hK,
        ⟪kernelMeasureTransform H hK hker μ, f⟫_ℝ = signedMeasureKernelPairing K hK μ ν) ↔
      kernelMeasureTransform H hK hker ν = f := by
  refine ⟨fun h ↦ RKHS.ext fun x ↦ ?_, ?_⟩
  · have hx := h ⟨(Measure.dirac x).toSignedMeasure, dirac_mem_signedMeasureM2 K hK x⟩
    rw [← inner_kernelMeasureTransform_self H hK hker _ ν, kernelMeasureTransform_dirac] at hx
    simpa only [RKHS.kerFun_inner, RCLike.inner_apply, RCLike.conj_to_real, mul_one] using hx.symm
  · rintro rfl μ; exact inner_kernelMeasureTransform_self H hK hker μ ν

end CompletedTransform

/-- When `H` is finite-dimensional and singletons are measurable, `kernelMeasureTransform` is
surjective onto `H` (`LinearMap.range = ⊤`). -/
theorem range_kernelMeasureTransform_eq_top (H : Type*) {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [RKHS ℝ H X ℝ] {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hker : ∀ x y, RKHS.kernel H x y 1 = K x y) :
    LinearMap.range (kernelMeasureTransform H hK hker) = ⊤ := by
  have hsub : (Submodule.span ℝ (Set.range fun x : X ↦ RKHS.kerFun H x 1) : Set H) ⊆
      (LinearMap.range (kernelMeasureTransform H hK hker) : Set H) :=
    Submodule.span_le.mpr fun _ ⟨x, hx⟩ ↦ by
      subst hx
      exact ⟨⟨(Measure.dirac x).toSignedMeasure, dirac_mem_signedMeasureM2 K hK x⟩,
        kernelMeasureTransform_dirac H hK hker x⟩
  rw [eq_top_iff]; intro f _
  have hf : f ∈ closure (Submodule.span ℝ (Set.range fun x : X ↦ RKHS.kerFun H x 1) : Set H) := by
    change f ∈ (Submodule.span ℝ (Set.range fun x : X ↦ RKHS.kerFun H x 1)).topologicalClosure
    rw [dense_span_realKerFun_one H]; trivial
  exact (Submodule.isClosed_of_finiteDimensional
    (LinearMap.range (kernelMeasureTransform H hK hker))).closure_subset_iff.mpr hsub hf

/-- Real Szegő kernel `K(x, y) = (1 - x y)⁻¹` on `Set.Ioo (-1 : ℝ) 1`. -/
@[expose]
def realIntervalSzegoKernel (x y : Set.Ioo (-1 : ℝ) 1) : ℝ := (1 - (x : ℝ) * (y : ℝ))⁻¹

/-- Definitional unfolding of `realIntervalSzegoKernel`. -/
theorem realIntervalSzegoKernel_def (x y : Set.Ioo (-1 : ℝ) 1) :
    realIntervalSzegoKernel x y = (1 - (x : ℝ) * (y : ℝ))⁻¹ := rfl

@[simp, grind =]
theorem realIntervalSzegoKernel_apply (x y : Set.Ioo (-1 : ℝ) 1) :
    realIntervalSzegoKernel x y = (1 - (x : ℝ) * (y : ℝ))⁻¹ := rfl

private def realIntervalMonomialLp (x : Set.Ioo (-1 : ℝ) 1) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun k ↦ (x : ℝ) ^ k, memℓp_gen (by
    have hx : (x : ℝ) ^ 2 < 1 := by
      nlinarith [abs_lt.mpr ⟨x.2.1, x.2.2⟩, sq_abs (x : ℝ), abs_nonneg (x : ℝ)]
    exact (summable_geometric_of_lt_one (sq_nonneg _) hx).congr fun k ↦ by
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, ← pow_mul,
        mul_comm 2 k, pow_mul])⟩

private lemma inner_realIntervalMonomialLp (x y : Set.Ioo (-1 : ℝ) 1) :
    ⟪realIntervalMonomialLp x, realIntervalMonomialLp y⟫_ℝ = realIntervalSzegoKernel x y := by
  have hxy : |(x : ℝ) * (y : ℝ)| < 1 := by
    rw [abs_mul]
    nlinarith [abs_lt.mpr ⟨x.2.1, x.2.2⟩, abs_lt.mpr ⟨y.2.1, y.2.2⟩,
      abs_nonneg (x : ℝ), abs_nonneg (y : ℝ)]
  refine (lp.hasSum_inner (𝕜 := ℝ) (realIntervalMonomialLp x) (realIntervalMonomialLp y)).unique ?_
  rw [realIntervalSzegoKernel_apply]
  exact (hasSum_geometric_of_abs_lt_one hxy).congr_fun fun k ↦ by
    simp only [realIntervalMonomialLp, RCLike.inner_apply, RCLike.conj_to_real, mul_pow, mul_comm]

/-- Positive semidefiniteness of `realIntervalSzegoKernel` on `Set.Ioo (-1 : ℝ) 1`. -/
theorem isPosSemidef_realIntervalSzegoKernel : Matrix.PosSemidef realIntervalSzegoKernel :=
  TauCeti.posSemidef_of_inner_eq inner_realIntervalMonomialLp

private lemma dense_span_realIntervalMonomialLp :
    (Submodule.span ℝ (Set.range realIntervalMonomialLp)).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]; intro u hu
  let uC : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun k ↦ ((u : ℕ → ℝ) k : ℂ), memℓp_gen (by
    exact ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp u.2).congr fun _ ↦ by simp)⟩
  have hzero : l2SynthesisMap (intervalPowerFeature 1) uC = 0 := funext fun x ↦ by
    have horth : ⟪realIntervalMonomialLp x, u⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hu _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self x)))
    have hsum := (lp.hasSum_inner (𝕜 := ℝ) (realIntervalMonomialLp x) u).tsum_eq.symm.trans horth
    rw [l2SynthesisMap_apply, Pi.zero_apply]
    have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) hsum
    rw [Complex.ofReal_zero] at hcast
    have htsum : (∑' k : ℕ, (uC : ℕ → ℂ) k * intervalPowerFeature 1 k x) =
        ((∑' k : ℕ, ⟪(realIntervalMonomialLp x : ℕ → ℝ) k, (u : ℕ → ℝ) k⟫_ℝ : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun k ↦ ?_
      rw [intervalPowerFeature_apply, negBinomCoeff_one, Nat.cast_one, Real.sqrt_one,
        Complex.ofReal_one, one_mul, RCLike.inner_apply, RCLike.conj_to_real, Complex.ofReal_mul]
      have huC : (uC : ℕ → ℂ) k = ((u : ℕ → ℝ) k : ℂ) := rfl
      have hmon : (realIntervalMonomialLp x : ℕ → ℝ) k = (x : ℝ) ^ k := rfl
      rw [huC, hmon, Complex.ofReal_pow, mul_comm]
    exact htsum.trans hcast
  have huC0 : uC = 0 := injective_l2SynthesisMap_intervalPowerFeature le_rfl
    (hzero.trans (funext fun x ↦ by simp [l2SynthesisMap_apply]))
  exact lp.ext (funext fun k ↦ Complex.ofReal_injective
    (congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (v : ℕ → ℂ) k) huC0))

private def realIntervalSzegoEquivLp :
    RealKernelRKHS realIntervalSzegoKernel isPosSemidef_realIntervalSzegoKernel ≃ₗᵢ[ℝ]
      lp (fun _ : ℕ ↦ ℝ) 2 :=
  (kolmogorovEquivRealRKHS
    (RealKernelRKHS realIntervalSzegoKernel isPosSemidef_realIntervalSzegoKernel)
    isPosSemidef_realIntervalSzegoKernel
    (kernel_realKernelRKHS_one realIntervalSzegoKernel
      isPosSemidef_realIntervalSzegoKernel)).symm.trans
    (isPosSemidef_realIntervalSzegoKernel.kolmogorovEquiv realIntervalMonomialLp
      inner_realIntervalMonomialLp dense_span_realIntervalMonomialLp)

/-- Separability of the real Szegő reproducing kernel Hilbert space on `(-1, 1)`. -/
theorem separableSpace_realKernelRKHS_realIntervalSzego :
    TopologicalSpace.SeparableSpace
      (RealKernelRKHS realIntervalSzegoKernel isPosSemidef_realIntervalSzegoKernel) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  exact realIntervalSzegoEquivLp.symm.toHomeomorph.isQuotientMap.separableSpace

/-- **Compiled-source discrepancy counterexample**: on `X = Set.Ioo (-1 : ℝ) 1` with the real Szegő
kernel `K(x, y) = (1 - x y)⁻¹`, `RealKernelRKHS K hK` is separable, every Dirac measure belongs to
`SignedMeasureM2 K hK`, and there exists `f : RealKernelRKHS K hK` with `f(x) = x` for which **no**
uncompleted signed measure `ν : SignedMeasureM2 K hK` satisfies
`∀ μ, ⟪kernelMeasureTransform μ, f⟫_ℝ = signedMeasureKernelPairing K hK μ ν`. -/
theorem not_exists_signedMeasure_adjoint_realIntervalSzego_id :
    let K := realIntervalSzegoKernel
    let hK := isPosSemidef_realIntervalSzegoKernel
    let H := RealKernelRKHS K hK
    let hker := kernel_realKernelRKHS_one K hK
    TopologicalSpace.SeparableSpace H ∧
      (∀ x : Set.Ioo (-1 : ℝ) 1, (Measure.dirac x).toSignedMeasure ∈ SignedMeasureM2 K hK) ∧
      ∃ f : H, (∀ x : Set.Ioo (-1 : ℝ) 1, f x = (x : ℝ)) ∧
        ¬ ∃ ν : SignedMeasureM2 K hK, ∀ μ : SignedMeasureM2 K hK,
            ⟪kernelMeasureTransform H hK hker μ, f⟫_ℝ = signedMeasureKernelPairing K hK μ ν := by
  intro K hK H hker
  let U := realIntervalSzegoEquivLp
  let e : ℕ → H := fun k ↦ U.symm (lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ))
  have he_eval : ∀ (k : ℕ) (x : Set.Ioo (-1 : ℝ) 1), e k x = (x : ℝ) ^ k := fun k x ↦ by
    have hUker : U (RKHS.kerFun H x 1) = realIntervalMonomialLp x := by
      let U₁ := kolmogorovEquivRealRKHS H hK hker
      let U₂ := hK.kolmogorovEquiv realIntervalMonomialLp inner_realIntervalMonomialLp
        dense_span_realIntervalMonomialLp
      change U₂ (U₁.symm (RKHS.kerFun H x 1)) = realIntervalMonomialLp x
      have h1 : U₁ (hK.kolmogorovFeature x) = RKHS.kerFun H x 1 := hK.kolmogorovEquiv_apply _ _ _ x
      rw [← h1, U₁.symm_apply_apply]; exact hK.kolmogorovEquiv_apply _ _ _ x
    calc e k x = ⟪RKHS.kerFun H x 1, e k⟫_ℝ := by
          rw [RKHS.kerFun_inner, RCLike.inner_apply, RCLike.conj_to_real, mul_one]
      _ = ⟪U (RKHS.kerFun H x 1), U (e k)⟫_ℝ := (U.inner_map_map _ _).symm
      _ = ⟪realIntervalMonomialLp x, lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)⟫_ℝ := by
          rw [hUker]; simp [e]
      _ = (x : ℝ) ^ k := by
          rw [lp.inner_single_right, RCLike.inner_apply, RCLike.conj_to_real, one_mul]; rfl
  have he_inner : ∀ j k : ℕ, ⟪e j, e k⟫_ℝ = if j = k then 1 else 0 := fun j k ↦ by
    rw [← U.inner_map_map]; simp [e, lp.inner_single_left, lp.single_apply, Pi.single_apply]
  refine ⟨separableSpace_realKernelRKHS_realIntervalSzego, dirac_mem_signedMeasureM2 K hK,
    e 1, fun x ↦ by rw [he_eval 1 x, pow_one], ?_⟩
  rintro ⟨ν, hν⟩
  have hTν : kernelMeasureTransform H hK hker ν = e 1 :=
    (forall_inner_kernelMeasureTransform_eq_pairing_iff H hK hker (e 1) ν).mp hν
  let h : ℕ → H := fun m ↦
    ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j * (Nat.choose m j : ℝ)) • e (2 * j + 1)
  have hh_eval : ∀ (m : ℕ) (y : Set.Ioo (-1 : ℝ) 1),
      h m y = (y : ℝ) * (1 - (y : ℝ) ^ 2) ^ m := fun m y ↦ by
    have hfun : (h m) y =
        ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j * (Nat.choose m j : ℝ)) * e (2 * j + 1) y := by
      have h' := map_sum (RKHS.eval H y)
        (fun j ↦ ((-1 : ℝ) ^ j * (Nat.choose m j : ℝ)) • e (2 * j + 1)) (Finset.range (m + 1))
      simpa only [h, RKHS.eval_apply, map_smul, smul_eq_mul] using h'
    rw [hfun]
    simp_rw [he_eval]
    rw [show 1 - (y : ℝ) ^ 2 = -(y : ℝ) ^ 2 + 1 by ring, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul ((y : ℝ) ^ 2), mul_pow, ← pow_mul, pow_succ]; ring
  have hh_inner : ∀ m : ℕ, ⟪e 1, h m⟫_ℝ = 1 := fun m ↦ by
    simp only [h, inner_sum, inner_smul_right, he_inner]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0; split_ifs with h1 <;> [omega; simp]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ m)))
  have hint_one : ∀ m : ℕ,
      ∫ y, h m y ∂(ν : SignedMeasure (Set.Ioo (-1 : ℝ) 1)).toJordanDecomposition.posPart -
        ∫ y, h m y ∂(ν : SignedMeasure (Set.Ioo (-1 : ℝ) 1)).toJordanDecomposition.negPart = 1 :=
    fun m ↦ by rw [← inner_kernelMeasureTransform_left H hK hker ν (h m), hTν, hh_inner m]
  have htendsto_zero : ∀ (ν₀ : Measure (Set.Ioo (-1 : ℝ) 1)) [IsFiniteMeasure ν₀],
      Tendsto (fun m : ℕ ↦ ∫ y, h m y ∂ν₀) atTop (𝓝 0) := fun ν₀ _ ↦ by
    have ht := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := ν₀)
      (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
      (fun m ↦ (show Continuous fun y : Set.Ioo (-1 : ℝ) 1 ↦
          (y : ℝ) * (1 - (y : ℝ) ^ 2) ^ m by fun_prop).aestronglyMeasurable.congr
        (ae_of_all _ fun y ↦ (hh_eval m y).symm))
      (integrable_const (1 : ℝ))
      (fun m ↦ ae_of_all _ fun y ↦ by
        rw [hh_eval m y, Real.norm_eq_abs, abs_mul, abs_pow]
        have hy_abs : |(y : ℝ)| < 1 := abs_lt.mpr ⟨y.2.1, y.2.2⟩
        have hy_sq : (y : ℝ) ^ 2 < 1 := by nlinarith [sq_abs (y : ℝ), abs_nonneg (y : ℝ)]
        have h1_abs : |1 - (y : ℝ) ^ 2| ≤ 1 := by
          rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg (y : ℝ)]
        calc |(y : ℝ)| * |1 - (y : ℝ) ^ 2| ^ m
            ≤ 1 * (1 : ℝ) ^ m := mul_le_mul hy_abs.le
              (by simpa only [one_pow] using pow_le_one₀ (abs_nonneg _) h1_abs :
                |1 - (y : ℝ) ^ 2| ^ m ≤ (1 : ℝ) ^ m)
              (by positivity) zero_le_one
          _ = 1 := by simp)
      (ae_of_all _ fun y ↦ by
        simp_rw [hh_eval _ y]
        by_cases hy0 : (y : ℝ) = 0
        · simp only [hy0, zero_mul]
          exact (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
        · have hy_sq_pos : 0 < (y : ℝ) ^ 2 := sq_pos_of_ne_zero hy0
          have hy_sq_lt : (y : ℝ) ^ 2 < 1 := by
            nlinarith [abs_lt.mpr ⟨y.2.1, y.2.2⟩, sq_abs (y : ℝ), abs_nonneg (y : ℝ)]
          simpa only [mul_zero] using (tendsto_const_nhds (x := (y : ℝ))).mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)))
    simpa only [integral_zero] using ht
  have htend := (htendsto_zero (ν : SignedMeasure _).toJordanDecomposition.posPart).sub
    (htendsto_zero (ν : SignedMeasure _).toJordanDecomposition.negPart)
  rw [sub_self] at htend
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun m ↦ (hint_one m).symm) htend
  norm_num at h10

end SignedMeasureTransform

end Papers.arxiv_2501_11206

end
