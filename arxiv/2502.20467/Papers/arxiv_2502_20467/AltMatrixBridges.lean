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

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Papers.arxiv_2502_20467.AsymptoticNormality

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-!
# Matrix Positivity, Continuity, and Measurability Bridges for Log-Logistic ALTs

This module supplies shared matrix positivity, continuity, measurability, and consistency-to-
test-statistic convergence bridges used by the Wald and Rao hypothesis-testing modules for
González-Calderón, Jaenada, and Pardo (`arXiv:2502.20467`, Section 5):

1. **Positive definiteness**: equivalence of positive definiteness for `logLogisticJMatrix` and
   `logLogisticKMatrix`, congruence preservation `Aᵀ B A` along column-injective `A`, and
   positive definiteness of `sandwichCovMatrix`.
2. **Continuity and measurability**: joint continuity of `logLogisticJMatrix`,
   `logLogisticKMatrix`, `logLogisticFisherMatrix`, and `sandwichCovMatrix`, together with
   rectangular matrix transpose/multiplication continuity and measurability helpers and
   `measurable_mahalanobisForm_comp`.
3. **Plug-in and quadratic-form convergence**: entrywise convergence in probability of plug-in
   matrix estimators (`tendsto_measureReal_matrix_entry_sub_ge_of_continuousWithinAt_prod`),
   weighted KL minimizer consistency (`tendsto_measureReal_dist_ge_weightedKLMinimizer`), and
   general Fraser consistency of diverging scaled Mahalanobis quadratic forms
   (`tendsto_measureReal_gt_scaled_mahalanobis_of_tendsto_prob` and
   `tendsto_measureReal_gt_scaled_mahalanobis_of_consistent`).

## Main declarations

* `Papers.arxiv_2502_20467.posDef_logLogisticJMatrix_iff_isUnit_det`,
  `posDef_logLogisticKMatrix_iff_posDef_logLogisticJMatrix`, `posDef_transpose_mul_mul`,
  `posDef_sandwichCovMatrix`.
* `Papers.arxiv_2502_20467.continuous_modelFailureProb`, `continuous_logLogisticJMatrix`,
  `continuous_logLogisticKMatrix`, `continuous_logLogisticFisherMatrix`,
  `continuousAt_sandwichCovMatrix_prod`, `measurable_matrix_inv`, `measurable_matrix_mul`,
  `measurable_mahalanobisForm_comp`.
* `Papers.arxiv_2502_20467.tendsto_measureReal_matrix_entry_sub_ge_of_continuousWithinAt_prod`,
  `tendsto_measureReal_dist_ge_weightedKLMinimizer`,
  `tendsto_measureReal_gt_scaled_mahalanobis_of_tendsto_prob`,
  `tendsto_measureReal_gt_scaled_mahalanobis_of_consistent`.

## Source correspondence

* Shared technical bridges supporting Section 5.1 (Wald tests) and Section 5.2 (RWMDPDE and
  Rao tests).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set WithLp
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace
  Topology

namespace Papers.arxiv_2502_20467

/-! ### 1. Matrix Positive Definiteness -/

section MatrixPositivity

/-- When `w i ≥ 0` and `τ i > 0` for all `i`, `logLogisticJMatrix` is positive definite if and only
if its determinant is a unit. -/
theorem posDef_logLogisticJMatrix_iff_isUnit_det {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) {w : Fin I → ℝ} (hw : ∀ i, 0 ≤ w i) (hτ : ∀ i, 0 < τ i)
    (γ : ℝ) (θ : ParamSpace J) :
    (logLogisticJMatrix x τ w γ θ).PosDef ↔ IsUnit (logLogisticJMatrix x τ w γ θ).det := by
  rw [(posSemidef_logLogisticJMatrix x τ hw hτ γ θ).posDef_iff_det_ne_zero, isUnit_iff_ne_zero]

/-- When `w i ≥ 0` and `τ i > 0` for all `i`, `logLogisticKMatrix` is positive definite if and only
if `logLogisticJMatrix` is positive definite. -/
theorem posDef_logLogisticKMatrix_iff_posDef_logLogisticJMatrix {I J : ℕ}
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) {w : Fin I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hτ : ∀ i, 0 < τ i) (γ : ℝ) (θ : ParamSpace J) :
    (logLogisticKMatrix x τ w γ θ).PosDef ↔ (logLogisticJMatrix x τ w γ θ).PosDef := by
  have hquad_pos {c : Fin I → ℝ} (hc_nn : ∀ i, 0 ≤ c i)
      (hc_iff : ∀ i, 0 < c i ↔ 0 < w i) :
      (∑ i : Fin I, c i • infoBlockMatrix x τ θ i).PosDef ↔
        ∀ v : Fin (J + 1) ⊕ Fin (J + 1) → ℝ, v ≠ 0 →
          ∃ i : Fin I, 0 < w i ∧ 0 < star v ⬝ᵥ (infoBlockMatrix x τ θ i).mulVec v := by
    have hsum_psd : (∑ i : Fin I, c i • infoBlockMatrix x τ θ i).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v ↦ ?_⟩
      · change (∑ i : Fin I, c i • infoBlockMatrix x τ θ i)ᴴ = _
        rw [Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.conjTranspose_smul, star_trivial,
          (posSemidef_infoBlockMatrix x τ θ i).isHermitian.eq]
      · simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
          smul_eq_mul]
        exact Finset.sum_nonneg fun i _ ↦
          mul_nonneg (hc_nn i) ((posSemidef_infoBlockMatrix x τ θ i).dotProduct_mulVec_nonneg v)
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨fun h v hv ↦ ?_, fun h ↦ ⟨hsum_psd.isHermitian, fun v hv ↦ ?_⟩⟩
    · have hpos := h.2 hv
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        smul_eq_mul] at hpos
      have hex : ∃ i ∈ Finset.univ,
          0 < c i * (star v ⬝ᵥ (infoBlockMatrix x τ θ i).mulVec v) := by
        by_contra hnot
        push Not at hnot
        have hle : ∑ i : Fin I, c i * (star v ⬝ᵥ (infoBlockMatrix x τ θ i).mulVec v) ≤ 0 :=
          Finset.sum_nonpos fun i hi ↦ hnot i hi
        linarith
      obtain ⟨i, _, hi⟩ := hex
      rcases mul_pos_iff.mp hi with ⟨hc_pos, hq_pos⟩ | ⟨hc_neg, _⟩
      · exact ⟨i, (hc_iff i).mp hc_pos, hq_pos⟩
      · exact absurd hc_neg (not_lt.mpr (hc_nn i))
    · obtain ⟨i, hwi, hqi⟩ := h v hv
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        smul_eq_mul]
      refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hc_nn j)
        ((posSemidef_infoBlockMatrix x τ θ j).dotProduct_mulVec_nonneg v))
        ⟨i, Finset.mem_univ i, mul_pos ((hc_iff i).mpr hwi) hqi⟩
  have hJ_iff : (logLogisticJMatrix x τ w γ θ).PosDef ↔
      ∀ v : Fin (J + 1) ⊕ Fin (J + 1) → ℝ, v ≠ 0 →
        ∃ i : Fin I, 0 < w i ∧ 0 < star v ⬝ᵥ (infoBlockMatrix x τ θ i).mulVec v := by
    rw [logLogisticJMatrix_def]
    refine hquad_pos (fun i ↦ ?_) (fun i ↦ ?_)
    · have hF := modelFailureProb_pos (x := x) (τ := τ) θ (hτ i)
      have hR := modelSurvivalProb_pos (x := x) (τ := τ) θ (hτ i)
      have h1 := Real.rpow_pos_of_pos hF (γ - 1)
      have h2 := Real.rpow_pos_of_pos hR (γ - 1)
      have hwi := hw i
      positivity
    · have hF := modelFailureProb_pos (x := x) (τ := τ) θ (hτ i)
      have hR := modelSurvivalProb_pos (x := x) (τ := τ) θ (hτ i)
      have ha : 0 < (modelSurvivalProb x τ θ i * modelFailureProb x τ θ i) ^ 2 *
          ((modelFailureProb x τ θ i) ^ (γ - 1) + (modelSurvivalProb x τ θ i) ^ (γ - 1)) := by
        have h1 := Real.rpow_pos_of_pos hF (γ - 1)
        have h2 := Real.rpow_pos_of_pos hR (γ - 1)
        positivity
      rw [mul_assoc]
      exact mul_pos_iff_of_pos_right ha
  have hK_iff : (logLogisticKMatrix x τ w γ θ).PosDef ↔
      ∀ v : Fin (J + 1) ⊕ Fin (J + 1) → ℝ, v ≠ 0 →
        ∃ i : Fin I, 0 < w i ∧ 0 < star v ⬝ᵥ (infoBlockMatrix x τ θ i).mulVec v := by
    rw [logLogisticKMatrix_def]
    refine hquad_pos (fun i ↦ ?_) (fun i ↦ ?_)
    · have hF := modelFailureProb_pos (x := x) (τ := τ) θ (hτ i)
      have hR := modelSurvivalProb_pos (x := x) (τ := τ) θ (hτ i)
      have h1 := Real.rpow_pos_of_pos hF (γ - 1)
      have h2 := Real.rpow_pos_of_pos hR (γ - 1)
      have hwi := hw i
      positivity
    · have hF := modelFailureProb_pos (x := x) (τ := τ) θ (hτ i)
      have hR := modelSurvivalProb_pos (x := x) (τ := τ) θ (hτ i)
      have ha : 0 < (((modelFailureProb x τ θ i) ^ (γ - 1) +
          (modelSurvivalProb x τ θ i) ^ (γ - 1)) ^ 2 *
          (modelFailureProb x τ θ i) ^ 3 * (modelSurvivalProb x τ θ i) ^ 3) := by
        have h1 := Real.rpow_pos_of_pos hF (γ - 1)
        have h2 := Real.rpow_pos_of_pos hR (γ - 1)
        positivity
      have hrew : w i * ((modelFailureProb x τ θ i) ^ (γ - 1) +
          (modelSurvivalProb x τ θ i) ^ (γ - 1)) ^ 2 *
          (modelFailureProb x τ θ i) ^ 3 * (modelSurvivalProb x τ θ i) ^ 3 =
          w i * (((modelFailureProb x τ θ i) ^ (γ - 1) +
            (modelSurvivalProb x τ θ i) ^ (γ - 1)) ^ 2 *
            (modelFailureProb x τ θ i) ^ 3 * (modelSurvivalProb x τ θ i) ^ 3) := by ring
      rw [hrew]
      exact mul_pos_iff_of_pos_right ha
  exact hK_iff.trans hJ_iff.symm

/-- Congruence `Aᵀ * B * A` of a positive definite matrix `B` along a column-injective matrix `A`
is positive definite. -/
theorem posDef_transpose_mul_mul {α β : Type*} [Fintype α] [Fintype β]
    {B : Matrix α α ℝ} (hB : B.PosDef)
    {A : Matrix α β ℝ} (hA : ∀ v : β → ℝ, A *ᵥ v = 0 → v = 0) :
    (A.transpose * B * A).PosDef := by
  classical
  have hinj : Function.Injective A.mulVec := by
    change Function.Injective A.mulVecLin
    rw [injective_iff_map_eq_zero]
    exact hA
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hB.conjTranspose_mul_mul_same hinj

/-- Positive definiteness of `sandwichCovMatrix x τ w γ θ` whenever `w i ≥ 0`, `τ i > 0`, and
`logLogisticJMatrix x τ w γ θ` has unit determinant. -/
theorem posDef_sandwichCovMatrix {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) {w : Fin I → ℝ} (hw : ∀ i, 0 ≤ w i) (hτ : ∀ i, 0 < τ i)
    (γ : ℝ) (θ : ParamSpace J) (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ).det) :
    (sandwichCovMatrix x τ w γ θ).PosDef := by
  have hJ : (logLogisticJMatrix x τ w γ θ).PosDef :=
    (posDef_logLogisticJMatrix_iff_isUnit_det x τ hw hτ γ θ).mpr hJ_unit
  have hK : (logLogisticKMatrix x τ w γ θ).PosDef :=
    (posDef_logLogisticKMatrix_iff_posDef_logLogisticJMatrix x τ hw hτ γ θ).mpr hJ
  have hJinv_inj : ∀ v : Fin (J + 1) ⊕ Fin (J + 1) → ℝ,
      (logLogisticJMatrix x τ w γ θ)⁻¹ *ᵥ v = 0 → v = 0 := by
    intro v hv
    have := congrArg ((logLogisticJMatrix x τ w γ θ).mulVec) hv
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJ_unit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  have hsymm : (logLogisticJMatrix x τ w γ θ)⁻¹.transpose = (logLogisticJMatrix x τ w γ θ)⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hJ.inv.isHermitian.eq
  have h := posDef_transpose_mul_mul hK hJinv_inj
  rwa [hsymm, ← sandwichCovMatrix_def] at h

end MatrixPositivity

/-! ### 2. Continuity and Measurability Bridges -/

section ContinuityAndMeasurability

/-- Composition of a map continuous on a compact set `Θ` with a measurable `Θ`-valued map is
measurable. -/
lemma measurable_comp_of_continuousOn_compact {Ω E F : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {Θ : Set E} (_hΘ : IsCompact Θ) {f : E → F} (hf : ContinuousOn f Θ)
    {g : Ω → E} (hg_meas : Measurable g) (hg_mem : ∀ ω, g ω ∈ Θ) :
    Measurable (fun ω ↦ f (g ω)) := by
  let g_sub : Ω → ↥Θ := fun ω ↦ ⟨g ω, hg_mem ω⟩
  have hg_sub : Measurable g_sub := hg_meas.subtype_mk
  exact (continuousOn_iff_continuous_domRestrict.mp hf).measurable.comp hg_sub

/-- Continuity of `Matrix.transpose : Matrix α β ℝ → Matrix β α ℝ`. -/
lemma continuous_matrix_transpose {α β : Type*} :
    Continuous (Matrix.transpose : Matrix α β ℝ → Matrix β α ℝ) :=
  continuous_id.matrix_transpose

/-- Entrywise measurability of a measurable matrix-valued function. -/
lemma measurable_matrix_elem {Ω α β : Type*} [MeasurableSpace Ω]
    {A : Ω → Matrix α β ℝ} (hA : Measurable A) (a : α) (b : β) :
    Measurable (fun ω ↦ A ω a b) := by
  have hA' : Measurable (fun ω a b ↦ A ω a b) := hA
  exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hA')

/-- Entrywise construction of measurability for matrix-valued functions. -/
lemma measurable_matrix {Ω α β : Type*} [MeasurableSpace Ω]
    {A : Ω → Matrix α β ℝ} (h : ∀ a b, Measurable (fun ω ↦ A ω a b)) :
    Measurable A := by
  change Measurable (fun ω a b ↦ A ω a b)
  exact measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr (h a)

/-- Measurability of matrix transposition `ω ↦ (A ω).transpose`. -/
lemma measurable_matrix_transpose {Ω α β : Type*} [MeasurableSpace Ω]
    {A : Ω → Matrix α β ℝ} (hA : Measurable A) :
    Measurable (fun ω ↦ (A ω).transpose) :=
  measurable_matrix fun a b ↦ measurable_matrix_elem hA b a

/-- `ContinuousWithinAt` for rectangular matrix multiplication `f y * g y`. -/
lemma continuousWithinAt_matrix_mul {X α β γ : Type*} [TopologicalSpace X] [Fintype β]
    {f : X → Matrix α β ℝ} {g : X → Matrix β γ ℝ} {s : Set X} {x : X}
    (hf : ContinuousWithinAt f s x) (hg : ContinuousWithinAt g s x) :
    ContinuousWithinAt (fun y ↦ f y * g y) s x := by
  change ContinuousWithinAt (fun y a c ↦ (f y * g y) a c) s x
  rw [continuousWithinAt_pi]; intro a
  rw [continuousWithinAt_pi]; intro c
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum Finset.univ fun b _ ↦
    ((continuous_id.matrix_elem a b).continuousAt.comp_continuousWithinAt hf).mul
      ((continuous_id.matrix_elem b c).continuousAt.comp_continuousWithinAt hg)

/-- `ContinuousAt` for rectangular matrix multiplication `f y * g y`. -/
lemma continuousAt_matrix_mul {X α β γ : Type*} [TopologicalSpace X] [Fintype β]
    {f : X → Matrix α β ℝ} {g : X → Matrix β γ ℝ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y ↦ f y * g y) x := by
  rw [← continuousWithinAt_univ] at hf hg ⊢
  exact continuousWithinAt_matrix_mul hf hg

/-- Measurability of rectangular matrix multiplication `A ω * B ω`. -/
lemma measurable_matrix_mul {Ω α β γ : Type*} [MeasurableSpace Ω] [Fintype β]
    {A : Ω → Matrix α β ℝ} {B : Ω → Matrix β γ ℝ}
    (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω * B ω) :=
  measurable_matrix fun a c ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun b _ ↦
      (measurable_matrix_elem hA a b).mul (measurable_matrix_elem hB b c)

/-- Continuity of `θ ↦ modelFailureProb x τ θ i` on `ParamSpace J` when `∀ i, 0 < τ i`. -/
lemma continuous_modelFailureProb {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i) (i : Fin I) :
    Continuous (fun θ : ParamSpace J ↦ modelFailureProb x τ θ i) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasFDerivAt_modelFailureProb x τ (hτ i) θ).continuousAt

private lemma continuous_infoBlockMatrix {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i) (i : Fin I) :
    Continuous (fun θ : ParamSpace J ↦ infoBlockMatrix x τ θ i) := by
  have hF : Continuous (fun θ : ParamSpace J ↦ modelFailureProb x τ θ i) :=
    continuous_modelFailureProb x hτ i
  have hR : Continuous (fun θ : ParamSpace J ↦ modelSurvivalProb x τ θ i) := by
    simp_rw [modelSurvivalProb_def]; exact continuous_const.sub hF
  have hgrad := continuous_modelFailureGrad x hτ i
  have hunit : Continuous (fun θ : ParamSpace J ↦ logLogisticScoreUnit x τ θ i) := by
    have hu (θ : ParamSpace J) :
        logLogisticScoreUnit x τ θ i =
          (modelFailureProb x τ θ i * modelSurvivalProb x τ θ i)⁻¹ • modelFailureGrad x τ θ i := by
      have hF0 : modelFailureProb x τ θ i ≠ 0 :=
        (modelFailureProb_pos (x := x) (τ := τ) θ (hτ i)).ne'
      have hR0 : modelSurvivalProb x τ θ i ≠ 0 :=
        (modelSurvivalProb_pos (x := x) (τ := τ) θ (hτ i)).ne'
      have hgrad_eq : modelFailureGrad x τ θ i =
          (modelFailureProb x τ θ i * modelSurvivalProb x τ θ i) •
            logLogisticScoreUnit x τ θ i := by
        ext s
        rcases s with j | j <;> simp [modelFailureGrad_def, logLogisticScoreUnit_def] <;> ring
      rw [hgrad_eq, smul_smul, inv_mul_cancel₀ (mul_ne_zero hF0 hR0), one_smul]
    simp_rw [hu]
    exact ((hF.mul hR).inv₀ fun θ ↦ mul_ne_zero
      (modelFailureProb_pos (x := x) (τ := τ) θ (hτ i)).ne'
      (modelSurvivalProb_pos (x := x) (τ := τ) θ (hτ i)).ne').smul hgrad
  refine continuous_matrix fun a b ↦ ?_
  simp only [infoBlockMatrix_def, Matrix.vecMulVec_apply]
  exact ((PiLp.continuous_apply 2 _ a).comp hunit).mul
    ((PiLp.continuous_apply 2 _ b).comp hunit)

/-- Joint continuity of `(w, θ) ↦ logLogisticJMatrix x τ w γ θ` on `(Fin I → ℝ) × ParamSpace J`
when `∀ i, 0 < τ i`. -/
theorem continuous_logLogisticJMatrix {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i) (γ : ℝ) :
    Continuous (fun p : (Fin I → ℝ) × ParamSpace J ↦ logLogisticJMatrix x τ p.1 γ p.2) := by
  have heq : (fun p : (Fin I → ℝ) × ParamSpace J ↦ logLogisticJMatrix x τ p.1 γ p.2) =
      fun p ↦ ∑ i : Fin I,
        (p.1 i * (modelSurvivalProb x τ p.2 i * modelFailureProb x τ p.2 i) ^ 2 *
          ((modelFailureProb x τ p.2 i) ^ (γ - 1) +
            (modelSurvivalProb x τ p.2 i) ^ (γ - 1))) • infoBlockMatrix x τ p.2 i := by
    ext p a b; simp [logLogisticJMatrix_def]
  rw [heq]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  have hF : Continuous (fun p : (Fin I → ℝ) × ParamSpace J ↦ modelFailureProb x τ p.2 i) :=
    (continuous_modelFailureProb x hτ i).comp continuous_snd
  have hR : Continuous (fun p : (Fin I → ℝ) × ParamSpace J ↦ modelSurvivalProb x τ p.2 i) := by
    simp_rw [modelSurvivalProb_def]; exact continuous_const.sub hF
  have hFg : Continuous (fun p : (Fin I → ℝ) × ParamSpace J ↦
      (modelFailureProb x τ p.2 i) ^ (γ - 1)) :=
    hF.rpow_const fun p ↦ Or.inl (modelFailureProb_pos (x := x) (τ := τ) p.2 (hτ i)).ne'
  have hRg : Continuous (fun p : (Fin I → ℝ) × ParamSpace J ↦
      (modelSurvivalProb x τ p.2 i) ^ (γ - 1)) :=
    hR.rpow_const fun p ↦ Or.inl (modelSurvivalProb_pos (x := x) (τ := τ) p.2 (hτ i)).ne'
  exact ((((continuous_apply i).comp continuous_fst).mul ((hR.mul hF).pow 2)).mul
    (hFg.add hRg)).smul ((continuous_infoBlockMatrix x hτ i).comp continuous_snd)

/-- Joint continuity of `(w, θ) ↦ logLogisticKMatrix x τ w γ θ` on `(Fin I → ℝ) × ParamSpace J`
when `∀ i, 0 < τ i`. -/
theorem continuous_logLogisticKMatrix {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i) (γ : ℝ) :
    Continuous (fun p : (Fin I → ℝ) × ParamSpace J ↦ logLogisticKMatrix x τ p.1 γ p.2) := by
  have heq : (fun p : (Fin I → ℝ) × ParamSpace J ↦ logLogisticKMatrix x τ p.1 γ p.2) =
      fun p ↦ ∑ i : Fin I,
        (p.1 i * ((modelFailureProb x τ p.2 i) ^ (γ - 1) +
            (modelSurvivalProb x τ p.2 i) ^ (γ - 1)) ^ 2 *
          (modelFailureProb x τ p.2 i) ^ 3 * (modelSurvivalProb x τ p.2 i) ^ 3) •
          infoBlockMatrix x τ p.2 i := by
    ext p a b; simp [logLogisticKMatrix_def]
  rw [heq]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  have hF : Continuous (fun p : (Fin I → ℝ) × ParamSpace J ↦ modelFailureProb x τ p.2 i) :=
    (continuous_modelFailureProb x hτ i).comp continuous_snd
  have hR : Continuous (fun p : (Fin I → ℝ) × ParamSpace J ↦ modelSurvivalProb x τ p.2 i) := by
    simp_rw [modelSurvivalProb_def]; exact continuous_const.sub hF
  have hFg : Continuous (fun p : (Fin I → ℝ) × ParamSpace J ↦
      (modelFailureProb x τ p.2 i) ^ (γ - 1)) :=
    hF.rpow_const fun p ↦ Or.inl (modelFailureProb_pos (x := x) (τ := τ) p.2 (hτ i)).ne'
  have hRg : Continuous (fun p : (Fin I → ℝ) × ParamSpace J ↦
      (modelSurvivalProb x τ p.2 i) ^ (γ - 1)) :=
    hR.rpow_const fun p ↦ Or.inl (modelSurvivalProb_pos (x := x) (τ := τ) p.2 (hτ i)).ne'
  exact ((((((continuous_apply i).comp continuous_fst).mul ((hFg.add hRg).pow 2)).mul
    (hF.pow 3)).mul (hR.pow 3))).smul ((continuous_infoBlockMatrix x hτ i).comp continuous_snd)

/-- Joint continuity of `(w, θ) ↦ logLogisticFisherMatrix x τ w θ` on `(Fin I → ℝ) × ParamSpace J`
when `∀ i, 0 < τ i`. -/
theorem continuous_logLogisticFisherMatrix {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i) :
    Continuous (fun p : (Fin I → ℝ) × ParamSpace J ↦ logLogisticFisherMatrix x τ p.1 p.2) := by
  have heq : (fun p : (Fin I → ℝ) × ParamSpace J ↦ logLogisticFisherMatrix x τ p.1 p.2) =
      fun p ↦ logLogisticJMatrix x τ p.1 0 p.2 := by
    ext p a b; rw [logLogisticJMatrix_zero_eq_fisher]
  rw [heq]
  exact continuous_logLogisticJMatrix x hτ 0

/-- Joint continuity at `(w, θ₀)` of `p ↦ sandwichCovMatrix x τ p.1 γ p.2` whenever
`logLogisticJMatrix x τ w γ θ₀` has unit determinant. -/
theorem continuousAt_sandwichCovMatrix_prod {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i) (w : Fin I → ℝ) (γ : ℝ) (θ₀ : ParamSpace J)
    (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det) :
    ContinuousAt (fun p : (Fin I → ℝ) × ParamSpace J ↦ sandwichCovMatrix x τ p.1 γ p.2)
      (w, θ₀) := by
  have hinv_at : ContinuousAt Inv.inv (logLogisticJMatrix x τ w γ θ₀) := by
    apply continuousAt_matrix_inv (logLogisticJMatrix x τ w γ θ₀)
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hJ_unit.ne_zero
  have hJ_at : ContinuousAt
      (fun p : (Fin I → ℝ) × ParamSpace J ↦ logLogisticJMatrix x τ p.1 γ p.2) (w, θ₀) :=
    (continuous_logLogisticJMatrix x hτ γ).continuousAt
  have hJ_inv : ContinuousAt
      (fun p : (Fin I → ℝ) × ParamSpace J ↦ (logLogisticJMatrix x τ p.1 γ p.2)⁻¹) (w, θ₀) :=
    ContinuousAt.comp (g := Inv.inv) hinv_at hJ_at
  have hK := (continuous_logLogisticKMatrix x hτ γ).continuousAt (x := (w, θ₀))
  have hmul := continuousAt_matrix_mul (continuousAt_matrix_mul hJ_inv hK) hJ_inv
  simpa only [sandwichCovMatrix_def] using hmul

/-- Measurability of matrix inversion entrywise for finite square real matrices. -/
lemma measurable_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  refine measurable_matrix fun a b ↦ ?_
  have hadj : Continuous (fun A : Matrix ι ι ℝ ↦ A.adjugate a b) :=
    continuous_id.matrix_adjugate.matrix_elem a b
  have heq : (fun A : Matrix ι ι ℝ ↦ A⁻¹ a b) = fun A ↦ (A.det)⁻¹ * A.adjugate a b := by
    ext A; simp [Matrix.inv_def, Ring.inverse_eq_inv]
  exact heq ▸ continuous_id.matrix_det.measurable.inv.mul hadj.measurable

/-- Measurability of `ω ↦ mahalanobisForm (V_ω ω) (m_ω ω)` for measurable `V_ω` and `m_ω`. -/
lemma measurable_mahalanobisForm_comp {ρ Ω : Type*} [Fintype ρ] [DecidableEq ρ]
    [MeasurableSpace Ω] {V_ω : Ω → Matrix ρ ρ ℝ} (hV : Measurable V_ω)
    {m_ω : Ω → EuclideanSpace ℝ ρ} (hm : Measurable m_ω) :
    Measurable (fun ω ↦ mahalanobisForm (V_ω ω) (m_ω ω)) := by
  have hVinv : Measurable (fun ω ↦ (V_ω ω)⁻¹) := measurable_matrix_inv.comp hV
  have heq : (fun ω ↦ mahalanobisForm (V_ω ω) (m_ω ω)) = fun ω ↦
      ∑ a : ρ, ∑ b : ρ, m_ω ω a * m_ω ω b * (V_ω ω)⁻¹ a b := by
    ext ω
    simp only [mahalanobisForm_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun a _ ↦
    Finset.measurable_sum Finset.univ fun b _ ↦ ?_
  exact (((PiLp.continuous_apply 2 _ a).measurable.comp hm).mul
    ((PiLp.continuous_apply 2 _ b).measurable.comp hm)).mul
    (measurable_matrix_elem hVinv a b)

end ContinuityAndMeasurability

/-! ### 3. Plug-In Convergence, KL Consistency, and Quadratic-Form Divergence -/

section ConvergenceBridges

/-- Convergence in probability of a rectangular or square matrix-valued plug-in
`f (w_m m, θ_hat m ω)` to `f (w, θ₀)` entrywise on `Set.univ ×ˢ Θ`. -/
theorem tendsto_measureReal_matrix_entry_sub_ge_of_continuousWithinAt_prod {I J : ℕ} {α β : Type*}
    {p_unit : Fin I → unitInterval} (K : ℕ → Fin I → ℕ)
    {w_m : ℕ → Fin I → ℝ} {w : Fin I → ℝ}
    (hw : ∀ i, Tendsto (fun m ↦ w_m m i) atTop (𝓝 (w i)))
    {Θ : Set (ParamSpace J)} {θ_hat : (m : ℕ) → DeviceSample (K m) → ParamSpace J}
    (hθ_mem : ∀ m ω, θ_hat m ω ∈ Θ) {θ₀ : ParamSpace J}
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (altSampleMeasure p_unit (K m)).real {ω | ε ≤ dist (θ_hat m ω) θ₀})
        atTop (𝓝 0))
    {f : (Fin I → ℝ) × ParamSpace J → Matrix α β ℝ}
    (hf : ContinuousWithinAt f (Set.univ ×ˢ Θ) (w, θ₀))
    (j : α) (k : β) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (altSampleMeasure p_unit (K m)).real
      {ω | ε ≤ |f (w_m m, θ_hat m ω) j k - f (w, θ₀) j k|}) atTop (𝓝 0) := by
  have h_ent : ContinuousWithinAt (fun p ↦ f p j k) (Set.univ ×ˢ Θ) (w, θ₀) :=
    (continuous_id.matrix_elem j k).continuousAt.comp_continuousWithinAt hf
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp h_ent ε hε
  have hw_ev : ∀ᶠ m in atTop, dist (w_m m) w < δ :=
    (tendsto_pi_nhds.mpr hw).eventually (Metric.ball_mem_nhds w hδ_pos)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hθ_cons δ hδ_pos)
  filter_upwards [hw_ev] with m hm_w
  refine measureReal_mono fun ω hω ↦ ?_
  change δ ≤ dist (θ_hat m ω) θ₀
  by_contra hlt
  rw [not_le] at hlt
  have hmem : (w_m m, θ_hat m ω) ∈ Set.univ ×ˢ Θ := ⟨Set.mem_univ _, hθ_mem m ω⟩
  have hprod : dist (w_m m, θ_hat m ω) (w, θ₀) < δ := max_lt hm_w hlt
  have hlt_eps : |f (w_m m, θ_hat m ω) j k - f (w, θ₀) j k| < ε := by
    simpa only [Real.dist_eq] using hδ hmem hprod
  exact not_le_of_gt hlt_eps hω

/-- Consistency in probability of global minimizers of `weightedKL` on compact `Θ`. -/
theorem tendsto_measureReal_dist_ge_weightedKLMinimizer {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {θ₀ : ParamSpace J} (hθ₀_mem : θ₀ ∈ Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) →
      θ = θ₀)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_mem : ∀ m_idx ω, θ_hat m_idx ω ∈ Θ)
    (hθ_min : ∀ m_idx ω,
      IsMinOn (weightedKL x τ (K m_idx) (failureCount (K m_idx) ω)) Θ (θ_hat m_idx ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
      ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
        (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
      {ω | ε ≤ dist (θ_hat m_idx ω) θ₀}) atTop (𝓝 0) := by
  have hp01 (θ : ParamSpace J) (i : Fin I) :
      0 < modelFailureProb x τ θ i ∧ modelFailureProb x τ θ i < 1 :=
    ⟨modelFailureProb_pos θ (hτ i), modelFailureProb_lt_one θ (hτ i)⟩
  have hmin' (m_idx : ℕ) (ω : DeviceSample (K m_idx)) :
      IsMinOn (paramWeightedKL (modelFailureProb x τ) (K m_idx) (failureCount (K m_idx) ω))
        Θ (θ_hat m_idx ω) := by
    change IsMinOn (weightedKL x τ (K m_idx) (failureCount (K m_idx) ω)) Θ (θ_hat m_idx ω)
    exact hθ_min m_idx ω
  exact tendsto_measureReal_dist_ge_klMinimizer (continuous_modelFailureProb x hτ) hp01
    hΘ_compact hθ₀_mem hident K hK_pos hKtot hw hθ_mem hmin' hε

private lemma tendsto_measureReal_gt_scaled_quad_of_tendsto_prob {ι ρ : Type*}
    {l : Filter ι} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ι) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [Fintype ρ]
    {r : ι → ℝ} (hr : Tendsto r l atTop)
    {Q : Matrix ρ ρ ℝ → EuclideanSpace ℝ ρ → ℝ}
    {V_ω : (m : ι) → Ω m → Matrix ρ ρ ℝ} {V₀ : Matrix ρ ρ ℝ}
    (hV_conv : ∀ j k : ρ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |V_ω m ω j k - V₀ j k|}) l (𝓝 0))
    {v_ω : (m : ι) → Ω m → EuclideanSpace ℝ ρ} {v₀ : EuclideanSpace ℝ ρ}
    (hv_conv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ dist (v_ω m ω) v₀}) l (𝓝 0))
    (hQ_cont : ContinuousAt (fun p : Matrix ρ ρ ℝ × EuclideanSpace ℝ ρ ↦ Q p.1 p.2) (V₀, v₀))
    (hQ_pos : 0 < Q V₀ v₀)
    (hQ_meas : ∀ m, Measurable (fun ω ↦ Q (V_ω m ω) (v_ω m ω)))
    (C : ℝ) :
    Tendsto (fun m ↦ (P m).real {ω | C < r m * Q (V_ω m ω) (v_ω m ω)}) l (𝓝 1) := by
  let c₀ : ℝ := Q V₀ v₀
  have hc₀_pos : 0 < c₀ := hQ_pos
  have hnhds : (fun p : Matrix ρ ρ ℝ × EuclideanSpace ℝ ρ ↦ Q p.1 p.2) ⁻¹'
      Set.Ioi (c₀ / 2) ∈ 𝓝 (V₀, v₀) :=
    hQ_cont.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hc₀_pos))
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hnhds
  have hf_of : Continuous (Matrix.of : (ρ → ρ → ℝ) → Matrix ρ ρ ℝ) :=
    continuous_matrix fun a b ↦ (continuous_apply b).comp (continuous_apply a)
  have hU' : (Matrix.of : (ρ → ρ → ℝ) → Matrix ρ ρ ℝ) ⁻¹' U ∈ 𝓝 (fun a b : ρ ↦ V₀ a b) :=
    hf_of.continuousAt.preimage_mem_nhds hU
  rw [nhds_pi] at hU'
  obtain ⟨_, t_row, ht_row, ht_sub⟩ := Filter.mem_pi'.mp hU'
  have hU_entry : ∃ δ₁ > 0, ∀ V : Matrix ρ ρ ℝ, (∀ a b : ρ, |V a b - V₀ a b| < δ₁) → V ∈ U := by
    have hcol (a : ρ) : ∃ δa > 0, ∀ row : ρ → ℝ, (∀ b : ρ, |row b - V₀ a b| < δa) →
        row ∈ t_row a := by
      have ha : t_row a ∈ 𝓝 (V₀ a) := ht_row a
      rw [Metric.mem_nhds_iff] at ha
      obtain ⟨δa, hδa, hball⟩ := ha
      refine ⟨δa, hδa, fun row hrow ↦ hball ?_⟩
      rw [Metric.mem_ball, dist_pi_lt_iff hδa]
      intro b
      simpa only [Real.dist_eq] using hrow b
    let δf : ρ → ℝ := fun a ↦ Classical.choose (hcol a)
    by_cases hρ : Nonempty ρ
    · obtain ⟨a₀⟩ := hρ
      let δ₁ := Finset.univ.inf' ⟨a₀, Finset.mem_univ a₀⟩ δf
      have hδ₁ : 0 < δ₁ :=
        (Finset.lt_inf'_iff ⟨a₀, Finset.mem_univ a₀⟩).mpr fun a _ ↦
          (Classical.choose_spec (hcol a)).1
      refine ⟨δ₁, hδ₁, fun V hV ↦ ht_sub fun a _ ↦ ?_⟩
      exact (Classical.choose_spec (hcol a)).2 (V a) fun b ↦
        (hV a b).trans_le (Finset.inf'_le δf (Finset.mem_univ a))
    · refine ⟨1, one_pos, fun V _ ↦ ht_sub fun a _ ↦ False.elim (hρ ⟨a⟩)⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hU_entry
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp hW
  have hK_ev : ∀ᶠ m in l, 0 < r m ∧ C < r m * (c₀ / 2) :=
    (hr.eventually (eventually_gt_atTop 0)).and
      ((hr.atTop_mul_const (half_pos hc₀_pos)).eventually (eventually_gt_atTop C))
  have hbad_sum : Tendsto (fun m ↦ (P m).real {ω | δ₂ ≤ dist (v_ω m ω) v₀} +
      ∑ a : ρ, ∑ b : ρ, (P m).real {ω | δ₁ ≤ |V_ω m ω a b - V₀ a b|}) l (𝓝 0) := by
    have hzero : (0 : ℝ) = 0 + ∑ _a : ρ, ∑ _b : ρ, (0 : ℝ) := by simp
    rw [hzero]
    exact (hv_conv δ₂ hδ₂_pos).add
      (tendsto_finsetSum Finset.univ fun a _ ↦
        tendsto_finsetSum Finset.univ fun b _ ↦ hV_conv a b δ₁ hδ₁_pos)
  have hcomp_tend : Tendsto (fun m ↦ (P m).real
      {ω | r m * Q (V_ω m ω) (v_ω m ω) ≤ C}) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbad_sum
    filter_upwards [hK_ev] with m ⟨hr_pos, hrC⟩
    have hsub : {ω | r m * Q (V_ω m ω) (v_ω m ω) ≤ C} ⊆
        {ω | δ₂ ≤ dist (v_ω m ω) v₀} ∪
          ⋃ a : ρ, ⋃ b : ρ, {ω | δ₁ ≤ |V_ω m ω a b - V₀ a b|} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
        not_le] at hnot
      have hV_mem : V_ω m ω ∈ U := hδ₁ (V_ω m ω) hnot.2
      have hv_mem : v_ω m ω ∈ W := hδ₂ (Metric.mem_ball.mpr hnot.1)
      have hc_lt : c₀ / 2 < Q (V_ω m ω) (v_ω m ω) :=
        Set.mem_Ioi.mp (Set.mem_preimage.mp (hUW (Set.mk_mem_prod hV_mem hv_mem)))
      have hmul : C < r m * Q (V_ω m ω) (v_ω m ω) :=
        hrC.trans (mul_lt_mul_of_pos_left hc_lt hr_pos)
      exact not_le_of_gt hmul hω
    calc
      (P m).real {ω | r m * Q (V_ω m ω) (v_ω m ω) ≤ C}
          ≤ (P m).real ({ω | δ₂ ≤ dist (v_ω m ω) v₀} ∪
              ⋃ a : ρ, ⋃ b : ρ, {ω | δ₁ ≤ |V_ω m ω a b - V₀ a b|}) := measureReal_mono hsub
      _ ≤ (P m).real {ω | δ₂ ≤ dist (v_ω m ω) v₀} +
            (P m).real (⋃ a : ρ, ⋃ b : ρ, {ω | δ₁ ≤ |V_ω m ω a b - V₀ a b|}) :=
          measureReal_union_le _ _
      _ ≤ (P m).real {ω | δ₂ ≤ dist (v_ω m ω) v₀} +
            ∑ a : ρ, (P m).real (⋃ b : ρ, {ω | δ₁ ≤ |V_ω m ω a b - V₀ a b|}) :=
          add_le_add le_rfl (measureReal_iUnion_fintype_le _)
      _ ≤ (P m).real {ω | δ₂ ≤ dist (v_ω m ω) v₀} +
            ∑ a : ρ, ∑ b : ρ, (P m).real {ω | δ₁ ≤ |V_ω m ω a b - V₀ a b|} :=
          add_le_add le_rfl
            (Finset.sum_le_sum fun a _ ↦ measureReal_iUnion_fintype_le _)
  have hsub : Tendsto (fun m ↦ 1 - (P m).real
      {ω | r m * Q (V_ω m ω) (v_ω m ω) ≤ C}) l (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hcomp_tend
  refine hsub.congr fun m ↦ ?_
  have hset : {ω | C < r m * Q (V_ω m ω) (v_ω m ω)} =
      {ω | r m * Q (V_ω m ω) (v_ω m ω) ≤ C}ᶜ := by
    ext ω; simp [not_le]
  rw [hset]
  have hmeas : MeasurableSet {ω | r m * Q (V_ω m ω) (v_ω m ω) ≤ C} :=
    ((hQ_meas m).const_mul (r m)) measurableSet_Iic
  exact (probReal_compl_eq_one_sub hmeas).symm

/-- General divergence to `1` in probability for scaled Mahalanobis quadratic forms
`r m * mahalanobisForm (V_ω m ω) (v_ω m ω)` when `r m → +∞`, `V_ω m → V₀` (`V₀.PosDef`)
entrywise in probability, and `v_ω m → v₀ ≠ 0` in probability. -/
theorem tendsto_measureReal_gt_scaled_mahalanobis_of_tendsto_prob {ι ρ : Type*}
    {l : Filter ι} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ι) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [Fintype ρ] [DecidableEq ρ]
    {r : ι → ℝ} (hr : Tendsto r l atTop)
    {V_ω : (m : ι) → Ω m → Matrix ρ ρ ℝ} {V₀ : Matrix ρ ρ ℝ} (hV₀ : V₀.PosDef)
    (hV_conv : ∀ j k : ρ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |V_ω m ω j k - V₀ j k|}) l (𝓝 0))
    {v_ω : (m : ι) → Ω m → EuclideanSpace ℝ ρ} {v₀ : EuclideanSpace ℝ ρ} (hv₀ : v₀ ≠ 0)
    (hv_conv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ dist (v_ω m ω) v₀}) l (𝓝 0))
    (hQ_meas : ∀ m, Measurable (fun ω ↦ mahalanobisForm (V_ω m ω) (v_ω m ω)))
    (C : ℝ) :
    Tendsto (fun m ↦ (P m).real {ω | C < r m * mahalanobisForm (V_ω m ω) (v_ω m ω)}) l
      (𝓝 1) := by
  have hQ_cont : ContinuousAt (fun p : Matrix ρ ρ ℝ × EuclideanSpace ℝ ρ ↦
      mahalanobisForm p.1 p.2) (V₀, v₀) := by
    have hinv_at : ContinuousAt Inv.inv V₀ := by
      apply continuousAt_matrix_inv V₀
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hV₀.det_pos.ne'
    have hinv_fst : ContinuousAt (fun p : Matrix ρ ρ ℝ × EuclideanSpace ℝ ρ ↦ p.1⁻¹) (V₀, v₀) :=
      hinv_at.comp (continuous_fst.continuousAt (x := (V₀, v₀)))
    have heq : (fun p : Matrix ρ ρ ℝ × EuclideanSpace ℝ ρ ↦ mahalanobisForm p.1 p.2) =
        fun p ↦ ∑ a : ρ, ∑ b : ρ, p.2 a * p.2 b * p.1⁻¹ a b := by
      ext p
      simp only [mahalanobisForm_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]
    refine tendsto_finsetSum Finset.univ fun a _ ↦
      tendsto_finsetSum Finset.univ fun b _ ↦ ?_
    have ha := ((PiLp.continuous_apply 2 _ a).comp continuous_snd).continuousAt (x := (V₀, v₀))
    have hb := ((PiLp.continuous_apply 2 _ b).comp continuous_snd).continuousAt (x := (V₀, v₀))
    have hVab := (continuous_id.matrix_elem a b).continuousAt.comp hinv_fst
    exact (ha.mul hb).mul hVab
  exact tendsto_measureReal_gt_scaled_quad_of_tendsto_prob hr hV_conv hv_conv hQ_cont
    (mahalanobisForm_pos_of_ne_zero hV₀ hv₀) hQ_meas C


/-- Fraser-consistency helper for consistent estimators `θ_hat m → θ₀` in probability,
continuous constraint `m θ₀ ≠ 0`, and consistent plug-in covariance `V_fn (w_m m, θ_hat m ω)`. -/
theorem tendsto_measureReal_gt_scaled_mahalanobis_of_consistent {I J : ℕ} {ρ : Type*}
    [Fintype ρ] [DecidableEq ρ] {p_unit : Fin I → unitInterval} (K : ℕ → Fin I → ℕ)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    {Θ : Set (ParamSpace J)} {θ₀ : ParamSpace J} (hθ₀_mem : θ₀ ∈ Θ)
    {w_m : ℕ → Fin I → ℝ} {w : Fin I → ℝ}
    (hw : ∀ i, Tendsto (fun m_idx ↦ w_m m_idx i) atTop (𝓝 (w i)))
    {θ_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_mem : ∀ m_idx ω, θ_hat m_idx ω ∈ Θ)
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m_idx ↦ (altSampleMeasure p_unit (K m_idx)).real
        {ω | ε ≤ dist (θ_hat m_idx ω) θ₀}) atTop (𝓝 0))
    {m : ParamSpace J → EuclideanSpace ℝ ρ} (hm_cont : ContinuousOn m Θ) (hm_ne : m θ₀ ≠ 0)
    {V_fn : (Fin I → ℝ) × ParamSpace J → Matrix ρ ρ ℝ}
    (hV_cont : ContinuousWithinAt V_fn (Set.univ ×ˢ Θ) (w, θ₀))
    (hV_pos : (V_fn (w, θ₀)).PosDef)
    (hQ_meas : ∀ m_idx, Measurable (fun ω ↦
      mahalanobisForm (V_fn (w_m m_idx, θ_hat m_idx ω)) (m (θ_hat m_idx ω))))
    (C : ℝ) :
    Tendsto (fun m_idx ↦ (altSampleMeasure p_unit (K m_idx)).real
      {ω | C < (totalDevices (K m_idx) : ℝ) *
        mahalanobisForm (V_fn (w_m m_idx, θ_hat m_idx ω)) (m (θ_hat m_idx ω))}) atTop (𝓝 1) := by
  have hm_conv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m_idx ↦ (altSampleMeasure p_unit (K m_idx)).real
        {ω | ε ≤ dist (m (θ_hat m_idx ω)) (m θ₀)}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hm_cont θ₀ hθ₀_mem) ε hε
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun m_idx ↦ measureReal_mono fun ω hω ↦ ?_) (hθ_cons δ hδ_pos)
    change δ ≤ dist (θ_hat m_idx ω) θ₀
    by_contra hlt
    rw [not_le] at hlt
    exact not_le_of_gt (hδ (hθ_mem m_idx ω) hlt) hω
  exact tendsto_measureReal_gt_scaled_mahalanobis_of_tendsto_prob hKtot hV_pos
    (fun j k ε hε ↦ tendsto_measureReal_matrix_entry_sub_ge_of_continuousWithinAt_prod
      K hw hθ_mem hθ_cons hV_cont j k hε)
    hm_ne hm_conv hQ_meas C

end ConvergenceBridges

end Papers.arxiv_2502_20467

end
