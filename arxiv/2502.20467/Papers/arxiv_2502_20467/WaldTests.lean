module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María González-Calderón, María Jaenada,
   Leandro Pardo, "Robust statistical inference for accelerated life-tests with one-shot devices
   under log-logistic distributions", arXiv:2502.20467, https://arxiv.org/abs/2502.20467.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.SalicruTest
public import PaperLib.Statistics.Asymptotic.WaldWilks.Trilogy
public import Papers.arxiv_2502_20467.AltMatrixBridges

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Robust Wald-Type Test Statistics and Null Chi-Squared Calibration

This module formalizes the Wald-type test definitions and null asymptotic distribution from
Section 5.1 of González-Calderón, Jaenada, and Pardo (`arXiv:2502.20467`), for smooth composite
null hypotheses `H₀ : m(θ) = 0`:

1. **Wald-type test statistics**: `waldVarianceMatrix`, `wmdpWaldStat`,
   `mleWaldVarianceMatrix`, `mleWaldStat`, and the repaired `γ = 0` MLE specialization
   (`wmdpWaldStat_zero_eq_mleWaldStat`).
2. **Continuity and measurability of plug-in covariance matrices**:
   `continuousWithinAt_waldVarianceMatrix_prod`, `continuousWithinAt_mleWaldVarianceMatrix_prod`,
   `measurable_waldVarianceMatrix`, and `measurable_mleWaldVarianceMatrix`.
3. **Null chi-squared asymptotic distribution and level calibration**:
   convergence in distribution of `wmdpWaldStat` (`γ > 0`) and `mleWaldStat` (`γ = 0`) to
   `chiSquaredMeasure (Fintype.card ρ)` under `H₀ : m(θ₀) = 0`, and asymptotic rejection
   probability calibration to `α ∈ (0, 1)`.

## Main declarations

* `Papers.arxiv_2502_20467.waldVarianceMatrix`, `wmdpWaldStat`, `mleWaldVarianceMatrix`,
  `mleWaldStat`, `wmdpWaldStat_zero_eq_mleWaldStat`, `wmdpWaldStat_eq_compositeWaldStat`.
* `Papers.arxiv_2502_20467.tendstoInDistribution_wmdpWaldStat`,
  `tendsto_measureReal_gt_chiSquaredQuantile_wmdpWaldStat`,
  `tendstoInDistribution_mleWaldStat_of_klMinimizer`, `tendstoInDistribution_mleWaldStat`,
  `tendsto_measureReal_gt_chiSquaredQuantile_mleWaldStat`.

## Source correspondence

* Section 5.1: `\label{eq:H0Wald}`, Definition `\label{def:Wald}`, and
  null limit `\label{distrWald}`.

## Formalization Notes

* At `γ = 0`, the paper writes `Mᵀ I_F(θ̂) M` instead of `Mᵀ I_F(θ̂)⁻¹ M` inside the Wald
  statistic; `mleWaldVarianceMatrix` and `wmdpWaldStat_zero_eq_mleWaldStat` use the repaired
  inverse Fisher matrix `I_F⁻¹` (see `ErrataCounterexamples.lean`).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace
  Topology

namespace Papers.arxiv_2502_20467

/-! ### 1. Wald-Type Test Statistics -/

section WaldDefinitions

/-- Asymptotic variance matrix `M(θ)ᵀ Σ_γ(θ) M(θ)` for the smooth constraint `m(θ) = 0` under
weights `w`. -/
def waldVarianceMatrix {I J : ℕ} {ρ : Type*}
    (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ) (γ : ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ : ParamSpace J) :
    Matrix ρ ρ ℝ :=
  (M θ).transpose * sandwichCovMatrix x τ w γ θ * M θ

/-- Unfolding lemma for `waldVarianceMatrix`. -/
theorem waldVarianceMatrix_def {I J : ℕ} {ρ : Type*}
    (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ) (γ : ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ : ParamSpace J) :
    waldVarianceMatrix x τ w γ M θ =
      (M θ).transpose * sandwichCovMatrix x τ w γ θ * M θ := rfl

/-- Repaired MLE (`γ = 0`) asymptotic constraint variance matrix `M(θ)ᵀ I_F(θ)⁻¹ M(θ)`. -/
def mleWaldVarianceMatrix {I J : ℕ} {ρ : Type*}
    (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ : ParamSpace J) :
    Matrix ρ ρ ℝ :=
  (M θ).transpose * (logLogisticFisherMatrix x τ w θ)⁻¹ * M θ

/-- Unfolding lemma for `mleWaldVarianceMatrix`. -/
theorem mleWaldVarianceMatrix_def {I J : ℕ} {ρ : Type*}
    (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ : ParamSpace J) :
    mleWaldVarianceMatrix x τ w M θ =
      (M θ).transpose * (logLogisticFisherMatrix x τ w θ)⁻¹ * M θ := rfl

/-- At `γ = 0`, `waldVarianceMatrix` reduces to `mleWaldVarianceMatrix` whenever `∀ i, 0 < τ i`
and `logLogisticFisherMatrix` has unit determinant. -/
theorem waldVarianceMatrix_zero_eq_mle {I J : ℕ} {ρ : Type*}
    (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ : ParamSpace J)
    (hτ : ∀ i, 0 < τ i) (hI_unit : IsUnit (logLogisticFisherMatrix x τ w θ).det) :
    waldVarianceMatrix x τ w 0 M θ = mleWaldVarianceMatrix x τ w M θ := by
  rw [waldVarianceMatrix_def, mleWaldVarianceMatrix_def,
    sandwichCovMatrix_zero_eq_inv_fisher x τ w θ hτ hI_unit]

/-- WMDPDE-based Wald-type test statistic `W_K(θ_hat)` for testing
`H₀ : m(θ) = 0`: `K * m(θ_hat)ᵀ (M(θ_hat)ᵀ Σ_γ(θ_hat) M(θ_hat))⁻¹ m(θ_hat)`. -/
def wmdpWaldStat {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K : Fin I → ℕ) (γ : ℝ)
    (m : ParamSpace J → EuclideanSpace ℝ ρ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ_hat : ParamSpace J) : ℝ :=
  let w : Fin I → ℝ := fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)
  (totalDevices K : ℝ) * mahalanobisForm (waldVarianceMatrix x τ w γ M θ_hat) (m θ_hat)

/-- Unfolding lemma for `wmdpWaldStat`. -/
theorem wmdpWaldStat_def {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K : Fin I → ℕ) (γ : ℝ)
    (m : ParamSpace J → EuclideanSpace ℝ ρ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ_hat : ParamSpace J) :
    wmdpWaldStat x τ K γ m M θ_hat =
      (totalDevices K : ℝ) *
        mahalanobisForm
          (waldVarianceMatrix x τ (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) γ M θ_hat)
          (m θ_hat) := rfl

/-- Repaired classical MLE (`γ = 0`) Wald test statistic using `(Mᵀ I_F⁻¹ M)⁻¹`. -/
def mleWaldStat {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K : Fin I → ℕ)
    (m : ParamSpace J → EuclideanSpace ℝ ρ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ_hat : ParamSpace J) : ℝ :=
  let w : Fin I → ℝ := fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)
  (totalDevices K : ℝ) * mahalanobisForm (mleWaldVarianceMatrix x τ w M θ_hat) (m θ_hat)

/-- Unfolding lemma for `mleWaldStat`. -/
theorem mleWaldStat_def {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K : Fin I → ℕ)
    (m : ParamSpace J → EuclideanSpace ℝ ρ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ_hat : ParamSpace J) :
    mleWaldStat x τ K m M θ_hat =
      (totalDevices K : ℝ) *
        mahalanobisForm
          (mleWaldVarianceMatrix x τ (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) M θ_hat)
          (m θ_hat) := rfl

/-- At `γ = 0`, `wmdpWaldStat` coincides with `mleWaldStat` whenever `I_F(θ_hat)` is nonsingular.
-/
theorem wmdpWaldStat_zero_eq_mleWaldStat {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K : Fin I → ℕ)
    (m : ParamSpace J → EuclideanSpace ℝ ρ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ_hat : ParamSpace J)
    (hτ : ∀ i, 0 < τ i)
    (hI_unit : IsUnit (logLogisticFisherMatrix x τ
      (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) θ_hat).det) :
    wmdpWaldStat x τ K 0 m M θ_hat = mleWaldStat x τ K m M θ_hat := by
  rw [wmdpWaldStat_def, mleWaldStat_def, waldVarianceMatrix_zero_eq_mle x τ _ M θ_hat hτ hI_unit]

/-- Identification of `wmdpWaldStat` with `ProbabilityTheory.compositeWaldStat` at rate
`√(totalDevices K)` when `m θ₀ = 0`. -/
theorem wmdpWaldStat_eq_compositeWaldStat {I J : ℕ} {ρ Ω : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K : Fin I → ℕ) (γ : ℝ)
    (m : ParamSpace J → EuclideanSpace ℝ ρ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ)
    (θ₀ : ParamSpace J) (hm0 : m θ₀ = 0) (θ_hat : Ω → ParamSpace J) (ω : Ω) :
    wmdpWaldStat x τ K γ m M (θ_hat ω) =
      compositeWaldStat (√(totalDevices K : ℝ)) m θ₀ θ_hat
        (fun ω' ↦ waldVarianceMatrix x τ (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) γ M
          (θ_hat ω')) ω := by
  rw [wmdpWaldStat_def, compositeWaldStat_eq_mahalanobisForm, hm0, sub_zero, mahalanobisForm_smul,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- When `m θ_hat = 0`, `wmdpWaldStat` vanishes. -/
theorem wmdpWaldStat_of_constraint_eq_zero {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K : Fin I → ℕ) (γ : ℝ)
    (m : ParamSpace J → EuclideanSpace ℝ ρ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ)
    {θ_hat : ParamSpace J} (hm : m θ_hat = 0) :
    wmdpWaldStat x τ K γ m M θ_hat = 0 := by
  simp [wmdpWaldStat_def, hm]

end WaldDefinitions

/-! ### 2. Plug-In Covariance Continuity and Measurability -/

section WaldCovarianceRegularity

/-- Joint continuity at `(w, θ₀)` within `Set.univ ×ˢ Θ` of `waldVarianceMatrix`. -/
lemma continuousWithinAt_waldVarianceMatrix_prod {I J : ℕ} {ρ : Type*}
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) (w : Fin I → ℝ) (γ : ℝ) (θ₀ : ParamSpace J)
    (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    {Θ : Set (ParamSpace J)}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hM_cont : ContinuousOn M Θ) (hθ₀_mem : θ₀ ∈ Θ) :
    ContinuousWithinAt
      (fun p : (Fin I → ℝ) × ParamSpace J ↦ waldVarianceMatrix x τ p.1 γ M p.2)
      (Set.univ ×ˢ Θ) (w, θ₀) := by
  have hM_within : ContinuousWithinAt (fun p : (Fin I → ℝ) × ParamSpace J ↦ M p.2)
      (Set.univ ×ˢ Θ) (w, θ₀) :=
    (hM_cont θ₀ hθ₀_mem).comp continuous_snd.continuousWithinAt fun _ hp ↦ hp.2
  have hS_within : ContinuousWithinAt
      (fun p : (Fin I → ℝ) × ParamSpace J ↦ sandwichCovMatrix x τ p.1 γ p.2)
      (Set.univ ×ˢ Θ) (w, θ₀) :=
    (continuousAt_sandwichCovMatrix_prod x hτ w γ θ₀ hJ_unit).continuousWithinAt
  have hMT_within : ContinuousWithinAt
      (fun p : (Fin I → ℝ) × ParamSpace J ↦ (M p.2).transpose)
      (Set.univ ×ˢ Θ) (w, θ₀) :=
    continuous_matrix_transpose.continuousAt.comp_continuousWithinAt hM_within
  have hmul := continuousWithinAt_matrix_mul
    (continuousWithinAt_matrix_mul hMT_within hS_within) hM_within
  simpa only [waldVarianceMatrix_def] using hmul

private lemma continuousWithinAt_matrix_inv_prod {X ι : Type*} [TopologicalSpace X]
    [Fintype ι] [DecidableEq ι] {f : X → Matrix ι ι ℝ} {s : Set X} {x : X}
    (hf : ContinuousWithinAt f s x) (hdet : IsUnit (f x).det) :
    ContinuousWithinAt (fun y ↦ (f y)⁻¹) s x := by
  change ContinuousWithinAt (fun y a b ↦ (f y)⁻¹ a b) s x
  rw [continuousWithinAt_pi]; intro a
  rw [continuousWithinAt_pi]; intro b
  have heq : (fun y ↦ (f y)⁻¹ a b) = fun y ↦ ((f y).det)⁻¹ * (f y).adjugate a b := by
    ext y; simp [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [heq]
  have hdet_c : ContinuousWithinAt (fun y ↦ (f y).det) s x :=
    continuous_id.matrix_det.continuousAt.comp_continuousWithinAt hf
  have hadj_c : ContinuousWithinAt (fun y ↦ (f y).adjugate a b) s x :=
    (continuous_id.matrix_adjugate.matrix_elem a b).continuousAt.comp_continuousWithinAt hf
  exact (hdet_c.inv₀ hdet.ne_zero).mul hadj_c

/-- Joint continuity at `(w, θ₀)` within `Set.univ ×ˢ Θ` of `mleWaldVarianceMatrix`. -/
lemma continuousWithinAt_mleWaldVarianceMatrix_prod {I J : ℕ} {ρ : Type*}
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) (w : Fin I → ℝ) (θ₀ : ParamSpace J)
    (hI_unit : IsUnit (logLogisticFisherMatrix x τ w θ₀).det)
    {Θ : Set (ParamSpace J)}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hM_cont : ContinuousOn M Θ) (hθ₀_mem : θ₀ ∈ Θ) :
    ContinuousWithinAt
      (fun p : (Fin I → ℝ) × ParamSpace J ↦ mleWaldVarianceMatrix x τ p.1 M p.2)
      (Set.univ ×ˢ Θ) (w, θ₀) := by
  have hM_within : ContinuousWithinAt (fun p : (Fin I → ℝ) × ParamSpace J ↦ M p.2)
      (Set.univ ×ˢ Θ) (w, θ₀) :=
    (hM_cont θ₀ hθ₀_mem).comp continuous_snd.continuousWithinAt fun _ hp ↦ hp.2
  have hFinv_within : ContinuousWithinAt
      (fun p : (Fin I → ℝ) × ParamSpace J ↦ (logLogisticFisherMatrix x τ p.1 p.2)⁻¹)
      (Set.univ ×ˢ Θ) (w, θ₀) :=
    continuousWithinAt_matrix_inv_prod
      (continuous_logLogisticFisherMatrix x hτ).continuousWithinAt hI_unit
  have hMT_within : ContinuousWithinAt
      (fun p : (Fin I → ℝ) × ParamSpace J ↦ (M p.2).transpose)
      (Set.univ ×ˢ Θ) (w, θ₀) :=
    continuous_matrix_transpose.continuousAt.comp_continuousWithinAt hM_within
  have hmul := continuousWithinAt_matrix_mul
    (continuousWithinAt_matrix_mul hMT_within hFinv_within) hM_within
  simpa only [mleWaldVarianceMatrix_def] using hmul

/-- Measurability of `ω ↦ waldVarianceMatrix x τ w γ M (θ_hat ω)` for compact `Θ`. -/
lemma measurable_waldVarianceMatrix {I J : ℕ} {ρ Ω : Type*} [Finite ρ] [MeasurableSpace Ω]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    (w : Fin I → ℝ) (γ : ℝ) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ} (hM_cont : ContinuousOn M Θ)
    {θ_hat : Ω → ParamSpace J} (hθ_meas : Measurable θ_hat) (hθ_mem : ∀ ω, θ_hat ω ∈ Θ) :
    Measurable (fun ω ↦ waldVarianceMatrix x τ w γ M (θ_hat ω)) := by
  have hM_meas : Measurable (fun ω ↦ M (θ_hat ω)) :=
    measurable_comp_of_continuousOn_compact hΘ_compact hM_cont hθ_meas hθ_mem
  have hJ_cont : Continuous (fun θ : ParamSpace J ↦ logLogisticJMatrix x τ w γ θ) :=
    (continuous_logLogisticJMatrix x hτ γ).comp (continuous_const.prodMk continuous_id)
  have hK_cont : Continuous (fun θ : ParamSpace J ↦ logLogisticKMatrix x τ w γ θ) :=
    (continuous_logLogisticKMatrix x hτ γ).comp (continuous_const.prodMk continuous_id)
  have hS_meas : Measurable (fun ω ↦ sandwichCovMatrix x τ w γ (θ_hat ω)) := by
    have hJinv : Measurable (fun ω ↦ (logLogisticJMatrix x τ w γ (θ_hat ω))⁻¹) :=
      measurable_matrix_inv.comp (hJ_cont.measurable.comp hθ_meas)
    have hK_meas : Measurable (fun ω ↦ logLogisticKMatrix x τ w γ (θ_hat ω)) :=
      hK_cont.measurable.comp hθ_meas
    simpa only [sandwichCovMatrix_def] using measurable_matrix_mul
      (measurable_matrix_mul hJinv hK_meas) hJinv
  have hMT_meas : Measurable (fun ω ↦ (M (θ_hat ω)).transpose) :=
    continuous_matrix_transpose.measurable.comp hM_meas
  simpa only [waldVarianceMatrix_def] using
    measurable_matrix_mul (measurable_matrix_mul hMT_meas hS_meas) hM_meas

/-- Measurability of `ω ↦ mleWaldVarianceMatrix x τ w M (θ_hat ω)` for compact `Θ`. -/
lemma measurable_mleWaldVarianceMatrix {I J : ℕ} {ρ Ω : Type*} [Finite ρ] [MeasurableSpace Ω]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    (w : Fin I → ℝ) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ} (hM_cont : ContinuousOn M Θ)
    {θ_hat : Ω → ParamSpace J} (hθ_meas : Measurable θ_hat) (hθ_mem : ∀ ω, θ_hat ω ∈ Θ) :
    Measurable (fun ω ↦ mleWaldVarianceMatrix x τ w M (θ_hat ω)) := by
  have hM_meas : Measurable (fun ω ↦ M (θ_hat ω)) :=
    measurable_comp_of_continuousOn_compact hΘ_compact hM_cont hθ_meas hθ_mem
  have hF_cont : Continuous (fun θ : ParamSpace J ↦ logLogisticFisherMatrix x τ w θ) :=
    (continuous_logLogisticFisherMatrix x hτ).comp (continuous_const.prodMk continuous_id)
  have hFinv_meas : Measurable (fun ω ↦ (logLogisticFisherMatrix x τ w (θ_hat ω))⁻¹) :=
    measurable_matrix_inv.comp (hF_cont.measurable.comp hθ_meas)
  have hMT_meas : Measurable (fun ω ↦ (M (θ_hat ω)).transpose) :=
    continuous_matrix_transpose.measurable.comp hM_meas
  simpa only [mleWaldVarianceMatrix_def] using
    measurable_matrix_mul (measurable_matrix_mul hMT_meas hFinv_meas) hM_meas

end WaldCovarianceRegularity

/-! ### 3. Null Chi-Squared Asymptotic Distribution and Level Calibration -/

section WaldNullAsymptotics

/-- Shorthand for weak convergence of a test statistic sequence to `chiSquaredMeasure (card ρ)`
under the log-logistic model at `θ₀`. -/
abbrev WaldChiSqLimit {I J : ℕ} (ρ : Type*) [Fintype ρ]
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (hτ : ∀ i, 0 < τ i)
    (θ₀ : ParamSpace J) (K : ℕ → Fin I → ℕ)
    (stat : (m_idx : ℕ) → DeviceSample (K m_idx) → ℝ) : Prop :=
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card ρ)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  TendstoInDistribution stat atTop (id : ℝ → ℝ)
    (fun m_idx ↦ altSampleMeasure (fun i ↦
      ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
        (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx))
    (chiSquaredMeasure (Fintype.card ρ))

private theorem tendstoInDistribution_wmdpWaldStat_of_normality {I J : ℕ} {ρ : Type*}
    [Fintype ρ] [DecidableEq ρ] (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {θ₀ : ParamSpace J} (hθ₀_mem : θ₀ ∈ Θ) {w : Fin I → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (γ : ℝ)
    (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    {m : ParamSpace J → EuclideanSpace ℝ ρ}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hm0 : m θ₀ = 0) (hm_cont : ContinuousOn m Θ) (hM_cont : ContinuousOn M Θ)
    (hm_deriv : HasFDerivAt m (LinearMap.toContinuousLinearMap (M θ₀).transpose.toEuclideanLin) θ₀)
    (hM_inj : ∀ v : ρ → ℝ, (M θ₀) *ᵥ v = 0 → v = 0)
    (K : ℕ → Fin I → ℕ)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_meas : ∀ m_idx, Measurable (θ_hat m_idx)) (hθ_mem : ∀ m_idx ω, θ_hat m_idx ω ∈ Θ)
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
        {ω | ε ≤ dist (θ_hat m_idx ω) θ₀}) atTop (𝓝 0))
    (hθ_dist : TendstoInDistribution
      (fun m_idx ω ↦ √(totalDevices (K m_idx) : ℝ) • (θ_hat m_idx ω - θ₀)) atTop
      (id : ParamSpace J → ParamSpace J)
      (fun m_idx ↦ altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx))
      (multivariateGaussian 0 (sandwichCovMatrix x τ w γ θ₀))) :
    WaldChiSqLimit ρ x τ hτ θ₀ K
      (fun m_idx ω ↦ wmdpWaldStat x τ (K m_idx) γ m M (θ_hat m_idx ω)) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card ρ)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  let p_unit : Fin I → unitInterval := fun i ↦
    ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
      (modelFailureProb_lt_one θ₀ (hτ i)).le⟩
  let P : (m_idx : ℕ) → Measure (DeviceSample (K m_idx)) := fun m_idx ↦
    altSampleMeasure p_unit (K m_idx)
  let S₀ := sandwichCovMatrix x τ w γ θ₀
  have hS₀ : S₀.PosDef := posDef_sandwichCovMatrix x τ hw_nn hτ γ θ₀ hJ_unit
  let I₀_mat := S₀⁻¹
  have hI₀ : I₀_mat.PosDef := hS₀.inv
  have hI₀_inv : I₀_mat⁻¹ = S₀ :=
    Matrix.nonsing_inv_nonsing_inv S₀ (isUnit_iff_ne_zero.mpr hS₀.det_pos.ne')
  let JM : Matrix ρ (Fin (J + 1) ⊕ Fin (J + 1)) ℝ := (M θ₀).transpose
  have hV_eq : JM * I₀_mat⁻¹ * JM.transpose = waldVarianceMatrix x τ w γ M θ₀ := by
    rw [hI₀_inv, waldVarianceMatrix_def]
    dsimp only [JM, S₀]
    rfl
  have hV : (JM * I₀_mat⁻¹ * JM.transpose).PosDef := by
    rw [hV_eq, waldVarianceMatrix_def]
    exact posDef_transpose_mul_mul hS₀ hM_inj
  let L_inv : ParamSpace J →L[ℝ] ParamSpace J := Matrix.toEuclideanCLM (𝕜 := ℝ) I₀_mat
  let Δ : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J :=
    fun m_idx ω ↦ L_inv (√(totalDevices (K m_idx) : ℝ) • (θ_hat m_idx ω - θ₀))
  have hΔ : TendstoInDistribution Δ atTop (fun z ↦ L_inv z) P (multivariateGaussian 0 S₀) :=
    hθ_dist.continuous_comp (g := fun z ↦ L_inv z) L_inv.continuous
  have hZ : HasLaw (fun z : ParamSpace J ↦ L_inv z) (multivariateGaussian 0 I₀_mat)
      (multivariateGaussian 0 S₀) := by
    refine ⟨L_inv.measurable.aemeasurable, ?_⟩
    have hfun : (fun z : ParamSpace J ↦ L_inv z) = fun z ↦ I₀_mat.toEuclideanLin z + 0 := by
      ext z a; simp [L_inv]
    rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian 0 hS₀.posSemidef I₀_mat 0,
      map_zero, add_zero]
    have hcov : I₀_mat * S₀ * I₀_mat.transpose = I₀_mat := by
      have hu : IsUnit S₀.det := isUnit_iff_ne_zero.mpr hS₀.det_pos.ne'
      have hsym : I₀_mat.transpose = I₀_mat := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hI₀.isHermitian.eq
      rw [hsym, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    rw [hcov]
  have hm_meas (m_idx : ℕ) : AEMeasurable (fun ω ↦ m (θ_hat m_idx ω)) (P m_idx) :=
    (measurable_comp_of_continuousOn_compact hΘ_compact hm_cont (hθ_meas m_idx)
      (hθ_mem m_idx)).aemeasurable
  let V_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → Matrix ρ ρ ℝ := fun m_idx ω ↦
    waldVarianceMatrix x τ (fun i ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) γ M
      (θ_hat m_idx ω)
  have hV_meas (m_idx : ℕ) (j k : ρ) : AEMeasurable (fun ω ↦ V_hat m_idx ω j k) (P m_idx) :=
    (measurable_matrix_elem
      (measurable_waldVarianceMatrix x hτ _ γ hΘ_compact hM_cont (hθ_meas m_idx)
        (hθ_mem m_idx)) j k).aemeasurable
  have hbahadur (ε : ℝ) (hε : 0 < ε) : Tendsto (fun m_idx ↦ (P m_idx).real
      {ω | ε ≤ ‖√(totalDevices (K m_idx) : ℝ) • (θ_hat m_idx ω - θ₀) -
        I₀_mat⁻¹.toEuclideanLin (Δ m_idx ω)‖}) atTop (𝓝 0) := by
    have hzero (m_idx : ℕ) (ω : DeviceSample (K m_idx)) :
        √(totalDevices (K m_idx) : ℝ) • (θ_hat m_idx ω - θ₀) -
          I₀_mat⁻¹.toEuclideanLin (Δ m_idx ω) = 0 := by
      have hu : IsUnit S₀.det := isUnit_iff_ne_zero.mpr hS₀.det_pos.ne'
      ext a
      simp only [Δ, L_inv, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
        Matrix.mulVec_mulVec, hI₀_inv]
      rw [show I₀_mat = S₀⁻¹ from rfl, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec,
        PiLp.sub_apply, sub_self, PiLp.zero_apply]
    simp_rw [hzero, norm_zero]
    refine tendsto_const_nhds.congr fun m_idx ↦ ?_
    have hemp_m : {ω : DeviceSample (K m_idx) | ε ≤ (0 : ℝ)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hge ↦ not_lt_of_ge hge hε
    rw [hemp_m, measureReal_empty]
  have hV_conv (j k : ρ) (ε : ℝ) (hε : 0 < ε) : Tendsto (fun m_idx ↦ (P m_idx).real
      {ω | ε ≤ |V_hat m_idx ω j k - (JM * I₀_mat⁻¹ * JM.transpose) j k|}) atTop (𝓝 0) := by
    rw [hV_eq]
    exact tendsto_measureReal_matrix_entry_sub_ge_of_continuousWithinAt_prod K hw hθ_mem hθ_cons
      (continuousWithinAt_waldVarianceMatrix_prod x hτ w γ θ₀ hJ_unit hM_cont hθ₀_mem) j k hε
  have hr : Tendsto (fun m_idx ↦ √(totalDevices (K m_idx) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hKtot
  have hcomp := tendstoInDistribution_compositeWaldStat_chiSquared hI₀ hV hr hΔ hZ
    (fun m_idx ↦ (hθ_meas m_idx).aemeasurable) hm_meas hV_meas hbahadur hm_deriv hV_conv
    (HasLaw.id : HasLaw (id : ℝ → ℝ) (chiSquaredMeasure (Fintype.card ρ))
      (chiSquaredMeasure (Fintype.card ρ)))
  refine hcomp.congr (fun m_idx ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  exact (wmdpWaldStat_eq_compositeWaldStat x τ (K m_idx) γ m M θ₀ hm0 (θ_hat m_idx) ω).symm

/-- **Theorem `\label{distrWald}` (`γ > 0`)**: under `H₀ : m(θ₀) = 0`, full column rank of
`M(θ₀)`, and nonsingularity of `logLogisticJMatrix x τ w γ θ₀`, the WMDPDE Wald statistic
`wmdpWaldStat x τ (K m) γ m M (θ_hat m)` converges in distribution to `chiSquaredMeasure (card ρ)`.
-/
theorem tendstoInDistribution_wmdpWaldStat {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ) {θ₀ : ParamSpace J}
    (hθ₀_int : θ₀ ∈ interior Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) →
      θ = θ₀)
    {γ : ℝ} (hγ : 0 < γ) (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    {m : ParamSpace J → EuclideanSpace ℝ ρ}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hm0 : m θ₀ = 0) (hm_cont : ContinuousOn m Θ) (hM_cont : ContinuousOn M Θ)
    (hm_deriv : HasFDerivAt m (LinearMap.toContinuousLinearMap (M θ₀).transpose.toEuclideanLin) θ₀)
    (hM_inj : ∀ v : ρ → ℝ, (M θ₀) *ᵥ v = 0 → v = 0)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_meas : ∀ m_idx, Measurable (θ_hat m_idx)) (hθ_mem : ∀ m_idx ω, θ_hat m_idx ω ∈ Θ)
    (hθ_min : ∀ m_idx ω,
      IsMinOn (weightedDPDCore x τ (K m_idx) (failureCount (K m_idx) ω) γ) Θ (θ_hat m_idx ω)) :
    WaldChiSqLimit ρ x τ hτ θ₀ K
      (fun m_idx ω ↦ wmdpWaldStat x τ (K m_idx) γ m M (θ_hat m_idx ω)) := by
  have hw_nn : ∀ i, 0 ≤ w i := weight_nonneg_of_tendsto hK_pos hKtot hw
  have hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
        {ω | ε ≤ dist (θ_hat m_idx ω) θ₀}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_dist_ge_wmdpMinimizer x hτ hΘ_compact
      (interior_subset hθ₀_int) hident hγ K hK_pos hKtot hw hθ_mem hθ_min hε
  have hθ_dist := tendstoInDistribution_wmdpMinimizer x hτ hΘ_compact hθ₀_int hident hγ hJ_unit
    K hK_pos hKtot hw hθ_meas hθ_mem hθ_min
  exact tendstoInDistribution_wmdpWaldStat_of_normality x hτ hΘ_compact (interior_subset hθ₀_int)
    hw_nn γ hJ_unit hm0 hm_cont hM_cont hm_deriv hM_inj K hKtot hw hθ_meas hθ_mem hθ_cons hθ_dist

/-- **Asymptotic level calibration for the WMDPDE Wald test (`γ > 0`)**: under `H₀ : m(θ₀) = 0`,
for `[Nonempty ρ]` and `0 < α < 1`, the rejection probability converges to `α`. -/
theorem tendsto_measureReal_gt_chiSquaredQuantile_wmdpWaldStat {I J : ℕ} {ρ : Type*}
    [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ) {θ₀ : ParamSpace J}
    (hθ₀_int : θ₀ ∈ interior Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) →
      θ = θ₀)
    {γ : ℝ} (hγ : 0 < γ) (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    {m : ParamSpace J → EuclideanSpace ℝ ρ}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hm0 : m θ₀ = 0) (hm_cont : ContinuousOn m Θ) (hM_cont : ContinuousOn M Θ)
    (hm_deriv : HasFDerivAt m (LinearMap.toContinuousLinearMap (M θ₀).transpose.toEuclideanLin) θ₀)
    (hM_inj : ∀ v : ρ → ℝ, (M θ₀) *ᵥ v = 0 → v = 0)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_meas : ∀ m_idx, Measurable (θ_hat m_idx)) (hθ_mem : ∀ m_idx ω, θ_hat m_idx ω ∈ Θ)
    (hθ_min : ∀ m_idx ω,
      IsMinOn (weightedDPDCore x τ (K m_idx) (failureCount (K m_idx) ω) γ) Θ (θ_hat m_idx ω))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
      {ω | (chiSquaredMeasure (Fintype.card ρ)).quantile (1 - α) <
        wmdpWaldStat x τ (K m_idx) γ m M (θ_hat m_idx ω)}) atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card ρ)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  have hk : (0 : ℝ) < (Fintype.card ρ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact tendsto_measureReal_gt_chiSquaredQuantile hk hα₀ hα₁
    (tendstoInDistribution_wmdpWaldStat x hτ hΘ_compact hθ₀_int hident hγ hJ_unit hm0 hm_cont
      hM_cont hm_deriv hM_inj K hK_pos hKtot hw hθ_meas hθ_mem hθ_min)
    (HasLaw.id : HasLaw (id : ℝ → ℝ) (chiSquaredMeasure (Fintype.card ρ))
      (chiSquaredMeasure (Fintype.card ρ)))

/-- **Null chi-squared limit for the repaired MLE Wald statistic (`γ = 0`)** for `weightedKL`
minimizers. -/
theorem tendstoInDistribution_mleWaldStat_of_klMinimizer {I J : ℕ} {ρ : Type*}
    [Fintype ρ] [DecidableEq ρ] (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {θ₀ : ParamSpace J} (hθ₀_int : θ₀ ∈ interior Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) →
      θ = θ₀)
    (hI_unit : IsUnit (logLogisticFisherMatrix x τ w θ₀).det)
    {m : ParamSpace J → EuclideanSpace ℝ ρ}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hm0 : m θ₀ = 0) (hm_cont : ContinuousOn m Θ) (hM_cont : ContinuousOn M Θ)
    (hm_deriv : HasFDerivAt m (LinearMap.toContinuousLinearMap (M θ₀).transpose.toEuclideanLin) θ₀)
    (hM_inj : ∀ v : ρ → ℝ, (M θ₀) *ᵥ v = 0 → v = 0)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_meas : ∀ m_idx, Measurable (θ_hat m_idx)) (hθ_mem : ∀ m_idx ω, θ_hat m_idx ω ∈ Θ)
    (hθ_min : ∀ m_idx ω,
      IsMinOn (weightedKL x τ (K m_idx) (failureCount (K m_idx) ω)) Θ (θ_hat m_idx ω)) :
    WaldChiSqLimit ρ x τ hτ θ₀ K
      (fun m_idx ω ↦ mleWaldStat x τ (K m_idx) m M (θ_hat m_idx ω)) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card ρ)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  let p_unit : Fin I → unitInterval := fun i ↦
    ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
      (modelFailureProb_lt_one θ₀ (hτ i)).le⟩
  let P : (m_idx : ℕ) → Measure (DeviceSample (K m_idx)) := fun m_idx ↦
    altSampleMeasure p_unit (K m_idx)
  have hw_nn : ∀ i, 0 ≤ w i := weight_nonneg_of_tendsto hK_pos hKtot hw
  have hJ_unit : IsUnit (logLogisticJMatrix x τ w 0 θ₀).det := by
    rwa [logLogisticJMatrix_zero_eq_fisher]
  have hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m_idx ↦ (P m_idx).real {ω | ε ≤ dist (θ_hat m_idx ω) θ₀}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_dist_ge_weightedKLMinimizer x hτ hΘ_compact
      (interior_subset hθ₀_int) hident K hK_pos hKtot hw hθ_mem hθ_min hε
  have hθ_dist_fisher := tendstoInDistribution_weightedKLMinimizer x hτ hΘ_compact hθ₀_int hident
    hI_unit K hK_pos hKtot hw hθ_meas hθ_mem hθ_min
  have hθ_dist : TendstoInDistribution
      (fun m_idx ω ↦ √(totalDevices (K m_idx) : ℝ) • (θ_hat m_idx ω - θ₀)) atTop
      (id : ParamSpace J → ParamSpace J) P
      (multivariateGaussian 0 (sandwichCovMatrix x τ w 0 θ₀)) := by
    rwa [sandwichCovMatrix_zero_eq_inv_fisher x τ w θ₀ hτ hI_unit]
  have hw_dist := tendstoInDistribution_wmdpWaldStat_of_normality x hτ hΘ_compact
    (interior_subset hθ₀_int) hw_nn 0 hJ_unit hm0 hm_cont hM_cont hm_deriv hM_inj K hKtot hw
    hθ_meas hθ_mem hθ_cons hθ_dist
  have hdet_open : IsOpen {p : (Fin I → ℝ) × ParamSpace J |
      IsUnit (logLogisticFisherMatrix x τ p.1 p.2).det} := by
    have hcont_det : Continuous (fun p : (Fin I → ℝ) × ParamSpace J ↦
        (logLogisticFisherMatrix x τ p.1 p.2).det) :=
      (continuous_logLogisticFisherMatrix x hτ).matrix_det
    have hne : {p : (Fin I → ℝ) × ParamSpace J |
        (logLogisticFisherMatrix x τ p.1 p.2).det ≠ 0} =
        ((fun p ↦ (logLogisticFisherMatrix x τ p.1 p.2).det) ⁻¹' {0}ᶜ) := rfl
    simp_rw [isUnit_iff_ne_zero]
    rw [hne]
    exact isClosed_singleton.isOpen_compl.preimage hcont_det
  have hnhds : {p : (Fin I → ℝ) × ParamSpace J |
      IsUnit (logLogisticFisherMatrix x τ p.1 p.2).det} ∈ 𝓝 (w, θ₀) :=
    hdet_open.mem_nhds hI_unit
  obtain ⟨U, hU_mem, V, hV_mem, hUV⟩ := mem_nhds_prod_iff.mp hnhds
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hV_mem
  have hU_ev : ∀ᶠ m_idx in atTop,
      (fun i ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) ∈ U :=
    (tendsto_pi_nhds.mpr hw).eventually hU_mem
  have hprob_eq : ∀ ε : ℝ, 0 < ε → Tendsto (fun m_idx ↦ (P m_idx).real
      {ω | ε ≤ dist (mleWaldStat x τ (K m_idx) m M (θ_hat m_idx ω))
        (wmdpWaldStat x τ (K m_idx) 0 m M (θ_hat m_idx ω))}) atTop (𝓝 0) := by
    intro ε hε
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hθ_cons δ hδ_pos)
    filter_upwards [hU_ev] with m_idx hm_U
    refine measureReal_mono fun ω hω ↦ ?_
    change δ ≤ dist (θ_hat m_idx ω) θ₀
    by_contra hlt
    rw [not_le] at hlt
    have hmem_V : θ_hat m_idx ω ∈ V := hball (Metric.mem_ball.mpr hlt)
    have hunit : IsUnit (logLogisticFisherMatrix x τ
        (fun i ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) (θ_hat m_idx ω)).det :=
      hUV (Set.mk_mem_prod hm_U hmem_V)
    have heq := wmdpWaldStat_zero_eq_mleWaldStat x τ (K m_idx) m M (θ_hat m_idx ω) hτ hunit
    change ε ≤ dist (mleWaldStat x τ (K m_idx) m M (θ_hat m_idx ω))
      (wmdpWaldStat x τ (K m_idx) 0 m M (θ_hat m_idx ω)) at hω
    rw [heq, dist_self] at hω
    linarith
  have hmle_meas (m_idx : ℕ) : AEMeasurable
      (fun ω ↦ mleWaldStat x τ (K m_idx) m M (θ_hat m_idx ω)) (P m_idx) := by
    have hm_m := measurable_comp_of_continuousOn_compact hΘ_compact hm_cont (hθ_meas m_idx)
      (hθ_mem m_idx)
    have hV_m := measurable_mleWaldVarianceMatrix x hτ
      (fun i ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) hΘ_compact hM_cont
      (hθ_meas m_idx) (hθ_mem m_idx)
    exact ((measurable_mahalanobisForm_comp hV_m hm_m).const_mul
      (totalDevices (K m_idx) : ℝ)).aemeasurable
  exact tendstoInDistribution_of_tendsto_measure_dist_ge hw_dist hmle_meas hprob_eq

/-- **Null chi-squared limit for the repaired MLE Wald statistic (`γ = 0`)** for maximum
likelihood estimators maximizing `Real.log (altLikelihood ...)`. -/
theorem tendstoInDistribution_mleWaldStat {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ) {θ₀ : ParamSpace J}
    (hθ₀_int : θ₀ ∈ interior Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) →
      θ = θ₀)
    (hI_unit : IsUnit (logLogisticFisherMatrix x τ w θ₀).det)
    {m : ParamSpace J → EuclideanSpace ℝ ρ}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hm0 : m θ₀ = 0) (hm_cont : ContinuousOn m Θ) (hM_cont : ContinuousOn M Θ)
    (hm_deriv : HasFDerivAt m (LinearMap.toContinuousLinearMap (M θ₀).transpose.toEuclideanLin) θ₀)
    (hM_inj : ∀ v : ρ → ℝ, (M θ₀) *ᵥ v = 0 → v = 0)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_meas : ∀ m_idx, Measurable (θ_hat m_idx)) (hθ_mem : ∀ m_idx ω, θ_hat m_idx ω ∈ Θ)
    (hθ_max : ∀ m_idx ω,
      IsMaxOn (fun θ ↦ Real.log (altLikelihood x τ (K m_idx) (failureCount (K m_idx) ω) θ))
        Θ (θ_hat m_idx ω)) :
    WaldChiSqLimit ρ x τ hτ θ₀ K
      (fun m_idx ω ↦ mleWaldStat x τ (K m_idx) m M (θ_hat m_idx ω)) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card ρ)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  classical
  have hKtot_pos := pos_of_tendsto_totalDevices K hK_pos hKtot
  let p_unit : Fin I → unitInterval := fun i ↦
    ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
      (modelFailureProb_lt_one θ₀ (hτ i)).le⟩
  have hΘ_ne : Θ.Nonempty := ⟨θ₀, interior_subset hθ₀_int⟩
  have hex_kl (m_idx : ℕ) :=
    exists_measurable_weightedKLMinimizer x hτ hΘ_compact hΘ_ne (K m_idx)
  let θ_kl : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J :=
    fun m_idx ↦ Classical.choose (hex_kl m_idx)
  have hkl_spec (m_idx : ℕ) := Classical.choose_spec (hex_kl m_idx)
  let θ_hat' : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J := fun m_idx ω ↦
    if ∀ i, failureCount (K m_idx) ω i ≤ K m_idx i then θ_hat m_idx ω else θ_kl m_idx ω
  have hgood_meas (m_idx : ℕ) :
      MeasurableSet {ω : DeviceSample (K m_idx) | ∀ i, failureCount (K m_idx) ω i ≤ K m_idx i} := by
    have heq : {ω : DeviceSample (K m_idx) | ∀ i, failureCount (K m_idx) ω i ≤ K m_idx i} =
        ⋂ i : Fin I, (fun ω ↦ failureCount (K m_idx) ω i) ⁻¹' Set.Iic (K m_idx i) := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (measurable_failureCount_apply (K m_idx) i) measurableSet_Iic
  have hθ'_meas (m_idx : ℕ) : Measurable (θ_hat' m_idx) :=
    Measurable.ite (hgood_meas m_idx) (hθ_meas m_idx) (hkl_spec m_idx).1
  have hθ'_mem (m_idx : ℕ) (ω : DeviceSample (K m_idx)) : θ_hat' m_idx ω ∈ Θ := by
    dsimp only [θ_hat']
    split_ifs
    · exact hθ_mem m_idx ω
    · exact (hkl_spec m_idx).2.1 ω
  have hθ'_min (m_idx : ℕ) (ω : DeviceSample (K m_idx)) :
      IsMinOn (weightedKL x τ (K m_idx) (failureCount (K m_idx) ω)) Θ (θ_hat' m_idx ω) := by
    dsimp only [θ_hat']
    split_ifs with hle
    · exact (isMaxOn_log_altLikelihood_iff_isMinOn_weightedKL x τ (K m_idx)
        (failureCount (K m_idx) ω) hτ (hK_pos m_idx) hle (hKtot_pos m_idx) Θ
        (θ_hat m_idx ω)).mp (hθ_max m_idx ω)
    · exact (hkl_spec m_idx).2.2 ω
  have hdist' := tendstoInDistribution_mleWaldStat_of_klMinimizer x hτ hΘ_compact hθ₀_int hident
    hI_unit hm0 hm_cont hM_cont hm_deriv hM_inj K hK_pos hKtot hw hθ'_meas hθ'_mem hθ'_min
  refine hdist'.congr (fun m_idx ↦ ?_) EventuallyEq.rfl
  filter_upwards [ae_failureCount_le p_unit (K m_idx)] with ω hω
  simp only [θ_hat', ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hω)]

/-- **Asymptotic level calibration for the MLE Wald test (`γ = 0`)**: under `H₀ : m(θ₀) = 0`,
for `[Nonempty ρ]` and `0 < α < 1`, the rejection probability converges to `α`. -/
theorem tendsto_measureReal_gt_chiSquaredQuantile_mleWaldStat {I J : ℕ} {ρ : Type*}
    [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ) {θ₀ : ParamSpace J}
    (hθ₀_int : θ₀ ∈ interior Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) →
      θ = θ₀)
    (hI_unit : IsUnit (logLogisticFisherMatrix x τ w θ₀).det)
    {m : ParamSpace J → EuclideanSpace ℝ ρ}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hm0 : m θ₀ = 0) (hm_cont : ContinuousOn m Θ) (hM_cont : ContinuousOn M Θ)
    (hm_deriv : HasFDerivAt m (LinearMap.toContinuousLinearMap (M θ₀).transpose.toEuclideanLin) θ₀)
    (hM_inj : ∀ v : ρ → ℝ, (M θ₀) *ᵥ v = 0 → v = 0)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_meas : ∀ m_idx, Measurable (θ_hat m_idx)) (hθ_mem : ∀ m_idx ω, θ_hat m_idx ω ∈ Θ)
    (hθ_max : ∀ m_idx ω,
      IsMaxOn (fun θ ↦ Real.log (altLikelihood x τ (K m_idx) (failureCount (K m_idx) ω) θ))
        Θ (θ_hat m_idx ω))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
      {ω | (chiSquaredMeasure (Fintype.card ρ)).quantile (1 - α) <
        mleWaldStat x τ (K m_idx) m M (θ_hat m_idx ω)}) atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card ρ)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  have hk : (0 : ℝ) < (Fintype.card ρ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact tendsto_measureReal_gt_chiSquaredQuantile hk hα₀ hα₁
    (tendstoInDistribution_mleWaldStat x hτ hΘ_compact hθ₀_int hident hI_unit hm0 hm_cont
      hM_cont hm_deriv hM_inj K hK_pos hKtot hw hθ_meas hθ_mem hθ_max)
    (HasLaw.id : HasLaw (id : ℝ → ℝ) (chiSquaredMeasure (Fintype.card ρ))
      (chiSquaredMeasure (Fintype.card ρ)))

end WaldNullAsymptotics

end Papers.arxiv_2502_20467

end
