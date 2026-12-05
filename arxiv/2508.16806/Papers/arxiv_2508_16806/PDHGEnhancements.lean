module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiyan Hu, Titus Parker, Connor Phillips, Yifa Yu, "Accelerating a Linear Programming Algorithm on
AMD GPUs", arXiv:2508.16806 (v1), https://arxiv.org/abs/2508.16806v1. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2508_16806.PDHGAlgorithm

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Sort

/-!
# PDLP Algorithmic Enhancements and Fishnet Casting

Lean 4 formalization of Chapter 2, Sections 2.4.1–2.4.4 and Section 2.5 of Xiyan Hu, Titus
Parker, Connor Phillips, and
Yifa Yu, *Accelerating a Linear Programming Algorithm on AMD GPUs* (`arXiv:2508.16806v1`,
`chapter2.tex`).

## Main declarations

- **Diagonal preconditioning and Ruiz scaling (§2.4.1)**: `erealScale`, `precondLP`, `scaleVec`,
  `primalObj_precondLP`,
  `dualObj_precondLP`, `isPrimalFeasible_precondLP_iff`, `isDualFeasible_precondLP_iff`,
  `isPrimalDualOptimal_precondLP_iff`, `rowInfNorm`, `colInfNorm`, `ruizFactor`,
  `ruizScalingStep`, `ruizScaling`, `ruizScaling_pos`, `ruizScaling_fst_eq`,
  `abs_ruizScaling_le_one`, `rowInfNorm_ruizScaling_le_one`, `colInfNorm_ruizScaling_le_one`.
- **Adaptive restarts, primal weight updates, and adaptive step sizes (§2.4.2–2.4.4)**:
  `weightedIterateAvg`, `weightedIterateAvg_mem_box`, `getRestartCandidate`,
  `kktError_getRestartCandidate_le`, `shouldRestart`, `initPrimalWeight`, `initPrimalWeight_pos`,
  `primalWeightUpdate`, `primalWeightUpdate_pos`, `primalWeightUpdate_eq_sqrt_mul`,
  `adaptiveStepCandidate`, `adaptiveStepCandidate_eq_lpPdhgStep`, `adaptiveStepBound`,
  `adaptiveStepAccepted`, `adaptiveStepNextEta`, `adaptiveStep_bound_of_le_inv_opNorm`,
  `adaptiveStepAccepted_iff_le_adaptiveStepBound`, `adaptiveStep_rejection_contraction`.
- **Fishnet casting (§2.5)**:
  `spectralCastingBall`, `batchedLpPdhgStep`, `batchedLpPdhgStep_mem_box`,
  `iterate_batchedLpPdhgStep_mem_box`, `repopulateConvexComb`, `repopulateConvexComb_mem_box`,
  `cullBestHalfIdx`, `cullBestHalfIdx_injective`, `cullBestHalfDualityGap`,
  `cullBestHalfDualityGap_mem_box`, `cullBestHalfDualityGap_dualityGapResidual_le`,
  `cullBestHalf`, `cullBestHalf_mem_box`, `cullBestHalf_kktError_le`.
- **Two-dimensional witnesses**: `fin2_satisfiesRelativeKKT_and_adaptiveStep_witness`,
  `fin2_precondLP_optimal_witness`, `fin2MixedLP_ruizScaling_witness`.

## Source correspondence

Anchored to `arXiv:2508.16806v1` (`chapter2.tex`):
- **§2.4.1**: `erealScale`, `precondLP`,
  `scaleVec`, `isPrimalFeasible_precondLP_iff`, `isDualFeasible_precondLP_iff`,
  `isPrimalDualOptimal_precondLP_iff`, `rowInfNorm`, `colInfNorm`, `ruizScalingStep`,
  `ruizScaling`, `ruizScaling_pos`, `ruizScaling_fst_eq`, `abs_ruizScaling_le_one`,
  `rowInfNorm_ruizScaling_le_one`, `colInfNorm_ruizScaling_le_one`,
  `fin2MixedLP_ruizScaling_witness`.
- **§2.4.2–2.4.4**: `weightedIterateAvg`,
  `getRestartCandidate`, `kktError_getRestartCandidate_le`, `shouldRestart`, `initPrimalWeight`,
  `primalWeightUpdate`, `primalWeightUpdate_eq_sqrt_mul`, `adaptiveStepCandidate`,
  `adaptiveStepBound`, `adaptiveStepAccepted`, `adaptiveStepNextEta`,
  `adaptiveStep_bound_of_le_inv_opNorm`, `adaptiveStepAccepted_iff_le_adaptiveStepBound`,
  `adaptiveStep_rejection_contraction`.
- **§2.5**: `spectralCastingBall`,
  `batchedLpPdhgStep`, `batchedLpPdhgStep_mem_box`, `iterate_batchedLpPdhgStep_mem_box`,
  `repopulateConvexComb`, `repopulateConvexComb_mem_box`, `cullBestHalfIdx`,
  `cullBestHalfDualityGap`, `cullBestHalfDualityGap_mem_box`,
  `cullBestHalfDualityGap_dualityGapResidual_le`, `cullBestHalf`, `cullBestHalf_mem_box`,
  `cullBestHalf_kktError_le`.

## Implementation notes

- In `ruizFactor`, zero row or column infinity norms default to
  scaling factor `1`.
- In `primalWeightUpdate`, the log-ratio argument uses `Δy / Δx` as
  defined in the accompanying prose (`chapter2.tex` line 225, whereas line 237 prints the typo
  `Δ_n^y / Δ_n^y`).
- Section 2.5 describes Fishnet Casting as a multi-start heuristic combining normal sampling around
  `spectralCastingBall`, batched fixed-step PDHG (`batchedLpPdhgStep`), deterministic duality-gap
  culling (`cullBestHalfDualityGap`), and convex-combination repopulation (`repopulateConvexComb`);
  the deterministic operators and their box-invariance and culling-monotonicity guarantees are
  formalized here. In Algorithm 7 (`\label{alg:fishnet}`, `chapter2.tex` lines 409, 415–416, 424,
  427, 433), lines 415 and 427 print `j ← columns(K)` whereas prose line 433 specifies tracking
  the iterate-matrix column count (`columns(X)`, parameterized here by `m : ℕ`), and line 424
  tests `i ≡ 1 (mod 2)` (`& j > 2`) from `i ← 0` matching 1-based even iterations.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2508_16806

/-! ### Section 2.4.1: Diagonal Preconditioning and Ruiz Scaling -/

section PreconditioningAndRuiz

variable {m₁ m₂ n : ℕ}

/-- Scaling of an extended-real bound by a scalar `a`: finite reals scale by `a`, while `⊥` and
`⊤` remain fixed. -/
@[expose] def erealScale (a : ℝ) (z : EReal) : EReal :=
  match z with
  | ⊥ => ⊥
  | ⊤ => ⊤
  | (r : ℝ) => ((a * r : ℝ) : EReal)

@[simp, grind =] theorem erealScale_bot (a : ℝ) : erealScale a ⊥ = ⊥ := rfl
@[simp, grind =] theorem erealScale_top (a : ℝ) : erealScale a ⊤ = ⊤ := rfl
@[simp, grind =] theorem erealScale_coe (a r : ℝ) :
    erealScale a (r : EReal) = ((a * r : ℝ) : EReal) := rfl

theorem erealScale_le_coe_iff {a : ℝ} (ha : 0 < a) (z : EReal) (t : ℝ) :
    erealScale a z ≤ ((a * t : ℝ) : EReal) ↔ z ≤ (t : EReal) := by
  cases z with
  | bot => simp
  | top =>
    exact iff_of_false (fun h ↦ EReal.coe_ne_top _ (top_le_iff.mp h))
      (fun h ↦ EReal.coe_ne_top _ (top_le_iff.mp h))
  | coe r => simp only [erealScale_coe, EReal.coe_le_coe_iff]; exact mul_le_mul_iff_right₀ ha

theorem coe_le_erealScale_iff {a : ℝ} (ha : 0 < a) (z : EReal) (t : ℝ) :
    ((a * t : ℝ) : EReal) ≤ erealScale a z ↔ (t : EReal) ≤ z := by
  cases z with
  | bot =>
    exact iff_of_false (fun h ↦ EReal.coe_ne_bot _ (le_bot_iff.mp h))
      (fun h ↦ EReal.coe_ne_bot _ (le_bot_iff.mp h))
  | top => simp
  | coe r => simp only [erealScale_coe, EReal.coe_le_coe_iff]; exact mul_le_mul_iff_right₀ ha

/-- Positive diagonal scaling preserves `dualConeSet` (`\Lambda_i`). -/
theorem mul_mem_dualConeSet_erealScale_iff {a : ℝ} (ha : 0 < a) {l u : Fin n → EReal}
    (dc : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    a * t ∈ dualConeSet (fun j ↦ erealScale (dc j) (l j))
        (fun j ↦ erealScale (dc j) (u j)) i ↔ t ∈ dualConeSet l u i := by
  rw [mem_dualConeSet_iff, mem_dualConeSet_iff]
  have hbot_l : erealScale (dc i) (l i) = ⊥ ↔ l i = ⊥ := by
    cases l i with
    | bot => exact iff_of_true rfl rfl
    | top => exact iff_of_false top_ne_bot top_ne_bot
    | coe r => exact iff_of_false (EReal.coe_ne_bot _) (EReal.coe_ne_bot _)
  have htop_u : erealScale (dc i) (u i) = ⊤ ↔ u i = ⊤ := by
    cases u i with
    | bot => exact iff_of_false bot_ne_top bot_ne_top
    | top => exact iff_of_true rfl rfl
    | coe s => exact iff_of_false (EReal.coe_ne_top _) (EReal.coe_ne_top _)
  have hex_u : (∃ s : ℝ, erealScale (dc i) (u i) = (s : EReal)) ↔ ∃ s : ℝ, u i = (s : EReal) := by
    cases u i with
    | bot =>
      exact iff_of_false (fun ⟨s, h⟩ ↦ EReal.bot_ne_coe s h) (fun ⟨s, h⟩ ↦ EReal.bot_ne_coe s h)
    | top =>
      exact iff_of_false (fun ⟨s, h⟩ ↦ EReal.top_ne_coe s h) (fun ⟨s, h⟩ ↦ EReal.top_ne_coe s h)
    | coe s => exact ⟨fun _ ↦ ⟨s, rfl⟩, fun _ ↦ ⟨dc i * s, rfl⟩⟩
  have hex_l : (∃ r : ℝ, erealScale (dc i) (l i) = (r : EReal)) ↔ ∃ r : ℝ, l i = (r : EReal) := by
    cases l i with
    | bot =>
      exact iff_of_false (fun ⟨r, h⟩ ↦ EReal.bot_ne_coe r h) (fun ⟨r, h⟩ ↦ EReal.bot_ne_coe r h)
    | top =>
      exact iff_of_false (fun ⟨r, h⟩ ↦ EReal.top_ne_coe r h) (fun ⟨r, h⟩ ↦ EReal.top_ne_coe r h)
    | coe r => exact ⟨fun _ ↦ ⟨r, rfl⟩, fun _ ↦ ⟨dc i * r, rfl⟩⟩
  simp only [hbot_l, htop_u, hex_u, hex_l, mul_eq_zero, ha.ne', false_or,
    mul_nonneg_iff_of_pos_left ha]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact forall_congr' fun _ ↦ ⟨fun h ↦ nonpos_of_mul_nonpos_right h ha,
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos ha.le h⟩

/-- Diagonal preconditioning of `GeneralLP`:
`K̃ = D_r⁻¹ K' D_c⁻¹`, `c̃ = D_c⁻¹ c`, `q̃ = D_r⁻¹ q`, `l̃ = D_c l`, `ũ = D_c u`. -/
@[expose] def precondLP (P : GeneralLP m₁ m₂ n) (dr : Fin m₁ ⊕ Fin m₂ → ℝ) (dc : Fin n → ℝ) :
    GeneralLP m₁ m₂ n where
  G := Matrix.of fun i j ↦ (dr (.inl i))⁻¹ * P.G i j * (dc j)⁻¹
  A := Matrix.of fun i j ↦ (dr (.inr i))⁻¹ * P.A i j * (dc j)⁻¹
  c := WithLp.toLp 2 fun j ↦ (dc j)⁻¹ * P.c j
  h := WithLp.toLp 2 fun i ↦ (dr (.inl i))⁻¹ * P.h i
  b := WithLp.toLp 2 fun i ↦ (dr (.inr i))⁻¹ * P.b i
  l := fun j ↦ erealScale (dc j) (P.l j)
  u := fun j ↦ erealScale (dc j) (P.u j)

/-- Coordinatewise diagonal scaling `v ↦ D v` in `EuclideanSpace ℝ ι`. -/
@[expose] def scaleVec {ι : Type*} (d : ι → ℝ) (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ d i * v i

@[simp, grind =] theorem scaleVec_apply {ι : Type*} (d : ι → ℝ) (v : EuclideanSpace ℝ ι) (i : ι) :
    scaleVec d v i = d i * v i := rfl

private lemma precondLP_G_mulVec {P : GeneralLP m₁ m₂ n} {dr : Fin m₁ ⊕ Fin m₂ → ℝ}
    {dc : Fin n → ℝ} (hdc : ∀ j, dc j ≠ 0) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m₁) :
    matrixToEuclideanCLM (precondLP P dr dc).G (scaleVec dc x) i =
      (dr (.inl i))⁻¹ * matrixToEuclideanCLM P.G x i := by
  simp only [matrixToEuclideanCLM_apply, precondLP, Matrix.of_apply, scaleVec_apply]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hdc j]

private lemma precondLP_A_mulVec {P : GeneralLP m₁ m₂ n} {dr : Fin m₁ ⊕ Fin m₂ → ℝ}
    {dc : Fin n → ℝ} (hdc : ∀ j, dc j ≠ 0) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m₂) :
    matrixToEuclideanCLM (precondLP P dr dc).A (scaleVec dc x) i =
      (dr (.inr i))⁻¹ * matrixToEuclideanCLM P.A x i := by
  simp only [matrixToEuclideanCLM_apply, precondLP, Matrix.of_apply, scaleVec_apply]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hdc j]

private lemma precondLP_adjoint_stacked {P : GeneralLP m₁ m₂ n} {dr : Fin m₁ ⊕ Fin m₂ → ℝ}
    {dc : Fin n → ℝ} (hdr : ∀ k, dr k ≠ 0) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    (matrixToEuclideanCLM (precondLP P dr dc).stackedMatrix).adjoint (scaleVec dr y) =
      scaleVec (fun j ↦ (dc j)⁻¹) ((matrixToEuclideanCLM P.stackedMatrix).adjoint y) := by
  rw [adjoint_matrixToEuclideanCLM, adjoint_matrixToEuclideanCLM]; ext j
  simp only [matrixToEuclideanCLM_apply, Matrix.transpose_apply, scaleVec_apply,
    Fintype.sum_sum_type, GeneralLP.stackedMatrix_inl, GeneralLP.stackedMatrix_inr, precondLP,
    Matrix.of_apply]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp [hdr (.inl i)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp [hdr (.inr i)]

/-- Primal objective invariance under positive diagonal preconditioning: `c̃ᵀ (D_c x) = cᵀ x`. -/
theorem primalObj_precondLP {P : GeneralLP m₁ m₂ n} {dr : Fin m₁ ⊕ Fin m₂ → ℝ} {dc : Fin n → ℝ}
    (hdc : ∀ j, dc j ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    primalObj (precondLP P dr dc) (scaleVec dc x) = primalObj P x := by
  simp only [primalObj_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, precondLP,
    scaleVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hdc j]

/-- Dual objective invariance under positive diagonal preconditioning. -/
theorem dualObj_precondLP {P : GeneralLP m₁ m₂ n} {dr : Fin m₁ ⊕ Fin m₂ → ℝ} {dc : Fin n → ℝ}
    (hdr : ∀ k, dr k ≠ 0) (hdc : ∀ j, 0 < dc j)
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (lam : EuclideanSpace ℝ (Fin n)) :
    dualObj (precondLP P dr dc) (scaleVec dr y) (scaleVec (fun j ↦ (dc j)⁻¹) lam) =
      dualObj P y lam := by
  rw [dualObj_def, dualObj_def]; congr 1
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
      GeneralLP.rhs_inl, GeneralLP.rhs_inr, scaleVec_apply, precondLP]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp [hdr (.inl i)]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp [hdr (.inr i)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [precondLP, scaleVec_apply, dualBoundTerm_eq_toReal]
    have hdc_pos := hdc j
    have hmax : max 0 ((dc j)⁻¹ * lam j) = (dc j)⁻¹ * max 0 (lam j) := by
      rcases le_total 0 (lam j) with h | h
      · rw [max_eq_right (mul_nonneg (inv_nonneg.mpr hdc_pos.le) h), max_eq_right h]
      · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hdc_pos.le) h),
          max_eq_left h, mul_zero]
    have hmin : min 0 ((dc j)⁻¹ * lam j) = (dc j)⁻¹ * min 0 (lam j) := by
      rcases le_total 0 (lam j) with h | h
      · rw [min_eq_left (mul_nonneg (inv_nonneg.mpr hdc_pos.le) h), min_eq_left h, mul_zero]
      · rw [min_eq_right (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hdc_pos.le) h),
          min_eq_right h]
    have htoReal : ∀ z : EReal, (erealScale (dc j) z).toReal = dc j * z.toReal := fun z ↦ by
      cases z with
      | bot => simp
      | top => simp
      | coe r => simp only [erealScale_coe, EReal.toReal_coe]
    rw [hmax, hmin, htoReal (P.l j), htoReal (P.u j)]; field_simp [hdc_pos.ne']

/-- **Preconditioning Primal Feasibility Equivalence**. -/
theorem isPrimalFeasible_precondLP_iff {P : GeneralLP m₁ m₂ n} {dr : Fin m₁ ⊕ Fin m₂ → ℝ}
    {dc : Fin n → ℝ} (hdr : ∀ k, 0 < dr k) (hdc : ∀ j, 0 < dc j)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsPrimalFeasible (precondLP P dr dc) (scaleVec dc x) ↔ IsPrimalFeasible P x := by
  have hdc_ne : ∀ j, dc j ≠ 0 := fun j ↦ (hdc j).ne'
  rw [isPrimalFeasible_iff, isPrimalFeasible_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall_congr' fun i ↦ ?_
    rw [precondLP_G_mulVec hdc_ne x i]
    change (dr (.inl i))⁻¹ * P.h i ≤ (dr (.inl i))⁻¹ * matrixToEuclideanCLM P.G x i ↔ _
    exact mul_le_mul_iff_right₀ (inv_pos.mpr (hdr (.inl i)))
  · constructor
    · intro hA; ext i
      have hi := congrArg (fun v ↦ v i) hA; rw [precondLP_A_mulVec hdc_ne x i] at hi
      exact mul_left_cancel₀ (inv_pos.mpr (hdr (.inr i))).ne' hi
    · intro hA; ext i; rw [precondLP_A_mulVec hdc_ne x i, hA]; rfl
  · simp only [GeneralLP.mem_primalBox_iff, BoxProjection.mem_extendedScalarInterval_iff,
      scaleVec_apply, precondLP]
    exact forall_congr' fun j ↦
      and_congr (erealScale_le_coe_iff (hdc j) (P.l j) (x j))
        (coe_le_erealScale_iff (hdc j) (P.u j) (x j))

/-- **Preconditioning Dual Feasibility Equivalence**. -/
theorem isDualFeasible_precondLP_iff {P : GeneralLP m₁ m₂ n} {dr : Fin m₁ ⊕ Fin m₂ → ℝ}
    {dc : Fin n → ℝ} (hdr : ∀ k, 0 < dr k) (hdc : ∀ j, 0 < dc j)
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (lam : EuclideanSpace ℝ (Fin n)) :
    IsDualFeasible (precondLP P dr dc) (scaleVec dr y) (scaleVec (fun j ↦ (dc j)⁻¹) lam) ↔
      IsDualFeasible P y lam := by
  rw [isDualFeasible_iff, isDualFeasible_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [precondLP_adjoint_stacked (fun k ↦ (hdr k).ne') y]
    constructor
    · intro heq; ext j
      have hj := congrArg (fun v ↦ v j) heq
      simp only [scaleVec_apply, PiLp.sub_apply, precondLP] at hj
      rw [← mul_sub] at hj; exact mul_left_cancel₀ (inv_pos.mpr (hdc j)).ne' hj
    · intro heq; ext j
      have hj := congrArg (fun v ↦ v j) heq
      simp only [scaleVec_apply, PiLp.sub_apply, precondLP]; rw [← mul_sub, hj]; rfl
  · simp only [GeneralLP.mem_dualBox_iff, scaleVec_apply]
    exact forall_congr' fun i ↦ mul_nonneg_iff_of_pos_left (hdr (.inl i))
  · exact forall_congr' fun j ↦
      mul_mem_dualConeSet_erealScale_iff (inv_pos.mpr (hdc j)) dc j (lam j)

/-- **Preconditioning Primal-Dual Optimality Equivalence**. -/
theorem isPrimalDualOptimal_precondLP_iff {P : GeneralLP m₁ m₂ n} {dr : Fin m₁ ⊕ Fin m₂ → ℝ}
    {dc : Fin n → ℝ} (hdr : ∀ k, 0 < dr k) (hdc : ∀ j, 0 < dc j)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (lam : EuclideanSpace ℝ (Fin n)) :
    IsPrimalDualOptimal (precondLP P dr dc) (scaleVec dc x) (scaleVec dr y)
        (scaleVec (fun j ↦ (dc j)⁻¹) lam) ↔ IsPrimalDualOptimal P x y lam := by
  rw [isPrimalDualOptimal_iff_feasible_and_eq, isPrimalDualOptimal_iff_feasible_and_eq,
    isPrimalFeasible_precondLP_iff hdr hdc x, isDualFeasible_precondLP_iff hdr hdc y lam,
    primalObj_precondLP (fun j ↦ (hdc j).ne') x, dualObj_precondLP (fun k ↦ (hdr k).ne') hdc y lam]

/-- Row infinity norm `‖K_{i, :}‖_∞` (`0` if `c = 0`). -/
@[expose] def rowInfNorm {r c : ℕ} (K : Matrix (Fin r) (Fin c) ℝ) (i : Fin r) : ℝ :=
  if h : 0 < c then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j ↦ |K i j|) else 0

/-- Column infinity norm `‖K_{:, j}‖_∞` (`0` if `r = 0`). -/
@[expose] def colInfNorm {r c : ℕ} (K : Matrix (Fin r) (Fin c) ℝ) (j : Fin c) : ℝ :=
  if h : 0 < r then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ |K i j|) else 0

/-- Guarded Ruiz reciprocal-square-root factor `1 / √ν` (`1` when `ν ≤ 0`). -/
@[expose] def ruizFactor (ν : ℝ) : ℝ := if 0 < ν then (Real.sqrt ν)⁻¹ else 1

theorem ruizFactor_pos (ν : ℝ) : 0 < ruizFactor ν := by
  dsimp only [ruizFactor]; split_ifs with h
  · exact inv_pos.mpr (Real.sqrt_pos.mpr h)
  · exact zero_lt_one

/-- One iterative Ruiz equilibration step updating `(K̃, dr, dc)`. -/
@[expose] def ruizScalingStep {r c : ℕ}
    (st : Matrix (Fin r) (Fin c) ℝ × (Fin r → ℝ) × (Fin c → ℝ)) :
    Matrix (Fin r) (Fin c) ℝ × (Fin r → ℝ) × (Fin c → ℝ) :=
  let sr : Fin r → ℝ := fun i ↦ ruizFactor (rowInfNorm st.1 i)
  let sc : Fin c → ℝ := fun j ↦ ruizFactor (colInfNorm st.1 j)
  (Matrix.of (fun i j ↦ sr i * st.1 i j * sc j),
    fun i ↦ st.2.1 i / sr i, fun j ↦ st.2.2 j / sc j)

/-- `N`-step Ruiz equilibration initialized at `(K, 1, 1)`. -/
@[expose] def ruizScaling {r c : ℕ} (K : Matrix (Fin r) (Fin c) ℝ) (N : ℕ) :
    Matrix (Fin r) (Fin c) ℝ × (Fin r → ℝ) × (Fin c → ℝ) :=
  (ruizScalingStep)^[N] (K, fun _ ↦ 1, fun _ ↦ 1)

/-- Positivity invariant of `ruizScaling`: accumulated diagonal entries stay strictly positive. -/
theorem ruizScaling_pos {r c : ℕ} (K : Matrix (Fin r) (Fin c) ℝ) (N : ℕ) :
    (∀ i, 0 < (ruizScaling K N).2.1 i) ∧ (∀ j, 0 < (ruizScaling K N).2.2 j) := by
  dsimp only [ruizScaling]; induction N with
  | zero => exact ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨fun i ↦ div_pos (ih.1 i) (ruizFactor_pos _),
      fun j ↦ div_pos (ih.2 j) (ruizFactor_pos _)⟩

/-- Factorization invariant of `ruizScaling`: after `N` Ruiz steps, the scaled matrix equals
`D_r⁻¹ K D_c⁻¹` for the accumulated positive diagonal vectors `(dr, dc)`. -/
theorem ruizScaling_fst_eq {r c : ℕ} (K : Matrix (Fin r) (Fin c) ℝ) (N : ℕ)
    (i : Fin r) (j : Fin c) :
    (ruizScaling K N).1 i j =
      ((ruizScaling K N).2.1 i)⁻¹ * K i j * ((ruizScaling K N).2.2 j)⁻¹ := by
  induction N with
  | zero => simp [ruizScaling]
  | succ k ih =>
    have hpos := ruizScaling_pos K k
    have hsr : ruizFactor (rowInfNorm (ruizScaling K k).1 i) ≠ 0 := (ruizFactor_pos _).ne'
    have hsc : ruizFactor (colInfNorm (ruizScaling K k).1 j) ≠ 0 := (ruizFactor_pos _).ne'
    have hdr : (ruizScaling K k).2.1 i ≠ 0 := (hpos.1 i).ne'
    have hdc : (ruizScaling K k).2.2 j ≠ 0 := (hpos.2 j).ne'
    have hstep : ruizScaling K (k + 1) = ruizScalingStep (ruizScaling K k) := by
      dsimp only [ruizScaling]; exact Function.iterate_succ_apply' ruizScalingStep k _
    rw [hstep]
    dsimp only [ruizScalingStep]
    rw [Matrix.of_apply, ih]
    field_simp [hsr, hsc, hdr, hdc]

private lemma abs_le_rowInfNorm {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (i : Fin r) (j : Fin c) :
    |M i j| ≤ rowInfNorm M i := by
  dsimp only [rowInfNorm]; split_ifs with h
  · exact Finset.le_sup' (fun j' ↦ |M i j'|) (Finset.mem_univ j)
  · exact absurd (Fin.pos j) h

private lemma abs_le_colInfNorm {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (i : Fin r) (j : Fin c) :
    |M i j| ≤ colInfNorm M j := by
  dsimp only [colInfNorm]; split_ifs with h
  · exact Finset.le_sup' (fun i' ↦ |M i' j|) (Finset.mem_univ i)
  · exact absurd (Fin.pos i) h

/-- Entrywise unit bound for `ruizScaling`: after `N ≥ 1` Ruiz steps, every entry satisfies
`|(ruizScaling K N).1 i j| ≤ 1`. -/
theorem abs_ruizScaling_le_one {r c : ℕ} (K : Matrix (Fin r) (Fin c) ℝ) {N : ℕ} (hN : 1 ≤ N)
    (i : Fin r) (j : Fin c) : |(ruizScaling K N).1 i j| ≤ 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hstep : ruizScaling K (k + 1) = ruizScalingStep (ruizScaling K k) := by
    dsimp only [ruizScaling]; exact Function.iterate_succ_apply' ruizScalingStep k _
  rw [hstep]
  dsimp only [ruizScalingStep]
  rw [Matrix.of_apply, abs_mul, abs_mul, abs_of_pos (ruizFactor_pos _),
    abs_of_pos (ruizFactor_pos _)]
  set M := (ruizScaling K k).1
  by_cases hM0 : M i j = 0
  · change ruizFactor (rowInfNorm M i) * |M i j| * ruizFactor (colInfNorm M j) ≤ 1
    rw [hM0, abs_zero, mul_zero, zero_mul]
    exact zero_le_one
  · have hM_pos : 0 < |M i j| := abs_pos.mpr hM0
    have hrow_le : |M i j| ≤ rowInfNorm M i := abs_le_rowInfNorm M i j
    have hcol_le : |M i j| ≤ colInfNorm M j := abs_le_colInfNorm M i j
    have hrow_pos : 0 < rowInfNorm M i := lt_of_lt_of_le hM_pos hrow_le
    have hcol_pos : 0 < colInfNorm M j := lt_of_lt_of_le hM_pos hcol_le
    have hsqrt_pos : 0 < Real.sqrt |M i j| := Real.sqrt_pos.mpr hM_pos
    have hsr : ruizFactor (rowInfNorm M i) ≤ (Real.sqrt |M i j|)⁻¹ := by
      dsimp only [ruizFactor]; split_ifs
      exact inv_anti₀ hsqrt_pos (Real.sqrt_le_sqrt hrow_le)
    have hsc : ruizFactor (colInfNorm M j) ≤ (Real.sqrt |M i j|)⁻¹ := by
      dsimp only [ruizFactor]; split_ifs
      exact inv_anti₀ hsqrt_pos (Real.sqrt_le_sqrt hcol_le)
    calc ruizFactor (rowInfNorm (ruizScaling K k).1 i) * |(ruizScaling K k).1 i j| *
          ruizFactor (colInfNorm (ruizScaling K k).1 j)
        ≤ (Real.sqrt |M i j|)⁻¹ * |M i j| * (Real.sqrt |M i j|)⁻¹ := by
          gcongr; exact (ruizFactor_pos _).le
      _ = (Real.sqrt |M i j|)⁻¹ * (Real.sqrt |M i j| * Real.sqrt |M i j|) *
            (Real.sqrt |M i j|)⁻¹ := by
          rw [Real.mul_self_sqrt hM_pos.le]
      _ = 1 := by field_simp [hsqrt_pos.ne']

/-- Row infinity-norm bound for `ruizScaling`: after `N ≥ 1` Ruiz steps, every row infinity norm
is at most `1`. -/
theorem rowInfNorm_ruizScaling_le_one {r c : ℕ} (K : Matrix (Fin r) (Fin c) ℝ) {N : ℕ}
    (hN : 1 ≤ N) (i : Fin r) : rowInfNorm (ruizScaling K N).1 i ≤ 1 := by
  dsimp only [rowInfNorm]; split_ifs with hc
  · exact Finset.sup'_le _ _ fun j _ ↦ abs_ruizScaling_le_one K hN i j
  · exact zero_le_one

/-- Column infinity-norm bound for `ruizScaling`: after `N ≥ 1` Ruiz steps, every column infinity
norm is at most `1`. -/
theorem colInfNorm_ruizScaling_le_one {r c : ℕ} (K : Matrix (Fin r) (Fin c) ℝ) {N : ℕ}
    (hN : 1 ≤ N) (j : Fin c) : colInfNorm (ruizScaling K N).1 j ≤ 1 := by
  dsimp only [colInfNorm]; split_ifs with hr
  · exact Finset.sup'_le _ _ fun i _ ↦ abs_ruizScaling_le_one K hN i j
  · exact zero_le_one

end PreconditioningAndRuiz

/-! ### Sections 2.4.2–2.4.4: Adaptive Restarts, Primal Weight Updates, and Adaptive Step Sizes -/

section RestartsPrimalWeightAdaptiveStep

variable {m₁ m₂ n : ℕ}

/-- Step-size weighted iterate average `(∑_{i ∈ s} η i)⁻¹ • ∑_{i ∈ s} η i • z i`. -/
@[expose] def weightedIterateAvg {ι : Type*} (s : Finset ι) (η : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin n)) (y : ι → EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
  let w := ∑ i ∈ s, η i
  (w⁻¹ • ∑ i ∈ s, η i • x i, w⁻¹ • ∑ i ∈ s, η i • y i)

/-- Weighted average of iterates in `P.primalBox × P.dualBox` stays in `P.primalBox × P.dualBox`. -/
theorem weightedIterateAvg_mem_box {P : GeneralLP m₁ m₂ n} {ι : Type*} (s : Finset ι)
    {η : ι → ℝ} (hη : ∀ i ∈ s, 0 ≤ η i) (hsum : 0 < ∑ i ∈ s, η i)
    {x : ι → EuclideanSpace ℝ (Fin n)} {y : ι → EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hx : ∀ i ∈ s, x i ∈ P.primalBox) (hy : ∀ i ∈ s, y i ∈ P.dualBox) :
    (weightedIterateAvg s η x y).1 ∈ P.primalBox ∧
      (weightedIterateAvg s η x y).2 ∈ P.dualBox := by
  set w := ∑ i ∈ s, η i
  have hsum1 : ∑ i ∈ s, w⁻¹ * η i = 1 := by rw [← Finset.mul_sum, inv_mul_cancel₀ hsum.ne']
  have hwnn : ∀ i ∈ s, 0 ≤ w⁻¹ * η i := fun i hi ↦ mul_nonneg (inv_nonneg.mpr hsum.le) (hη i hi)
  dsimp only [weightedIterateAvg]
  refine ⟨?_, ?_⟩
  · have hEq : w⁻¹ • ∑ i ∈ s, η i • x i = ∑ i ∈ s, (w⁻¹ * η i) • x i := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_smul w⁻¹ (η i) (x i)
    exact hEq ▸ P.convex_primalBox.sum_mem hwnn hsum1 hx
  · have hEq : w⁻¹ • ∑ i ∈ s, η i • y i = ∑ i ∈ s, (w⁻¹ * η i) • y i := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_smul w⁻¹ (η i) (y i)
    exact hEq ▸ P.convex_dualBox.sum_mem hwnn hsum1 hy

/-- Restart candidate selection `GetRestartCandidate(z, zBar)` choosing the smaller `kktError`. -/
@[expose] def getRestartCandidate (P : GeneralLP m₁ m₂ n) (ω : ℝ)
    (z zBar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
  if kktError P ω z.1 z.2 < kktError P ω zBar.1 zBar.2 then z else zBar

/-- The selected restart candidate achieves KKT error `≤ min (kktError z) (kktError zBar)`. -/
theorem kktError_getRestartCandidate_le (P : GeneralLP m₁ m₂ n) (ω : ℝ)
    (z zBar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    kktError P ω (getRestartCandidate P ω z zBar).1 (getRestartCandidate P ω z zBar).2 ≤
      min (kktError P ω z.1 z.2) (kktError P ω zBar.1 zBar.2) := by
  dsimp only [getRestartCandidate]; split_ifs with h
  · exact le_min le_rfl h.le
  · exact le_min (not_lt.mp h) le_rfl

/-- Adaptive restart trigger combining sufficient decay, necessary decay without progress, and
artificial epoch length thresholds. -/
@[expose] def shouldRestart (kktCand kktPrevCand kktInit βSuff βNec βArt : ℝ)
    (innerIters totalIters : ℕ) : Prop :=
  kktCand ≤ βSuff * kktInit ∨ (kktCand ≤ βNec * kktInit ∧ kktPrevCand < kktCand) ∨
    βArt * (totalIters : ℝ) < (innerIters : ℝ)

@[simp, grind =] theorem shouldRestart_iff (kktCand kktPrevCand kktInit βSuff βNec βArt : ℝ)
    (innerIters totalIters : ℕ) :
    shouldRestart kktCand kktPrevCand kktInit βSuff βNec βArt innerIters totalIters ↔
      kktCand ≤ βSuff * kktInit ∨ (kktCand ≤ βNec * kktInit ∧ kktPrevCand < kktCand) ∨
        βArt * (totalIters : ℝ) < (innerIters : ℝ) := Iff.rfl

/-- Primal weight initialization: `‖c‖₂ / ‖q‖₂` when both norms exceed `epsZero`, and `1`
otherwise. -/
@[expose] def initPrimalWeight (P : GeneralLP m₁ m₂ n) (epsZero : ℝ) : ℝ :=
  if epsZero < ‖P.c‖ ∧ epsZero < ‖P.rhs‖ then ‖P.c‖ / ‖P.rhs‖ else 1

/-- Positivity of `initPrimalWeight` whenever `0 ≤ epsZero`. -/
theorem initPrimalWeight_pos (P : GeneralLP m₁ m₂ n) {epsZero : ℝ} (heps : 0 ≤ epsZero) :
    0 < initPrimalWeight P epsZero := by
  dsimp only [initPrimalWeight]; split_ifs with h
  · exact div_pos (heps.trans_lt h.1) (heps.trans_lt h.2)
  · exact zero_lt_one

/-- Exponentially smoothed primal weight update driven by the iterate-movement ratio
`‖Δy‖₂ / ‖Δx‖₂`. -/
@[expose] def primalWeightUpdate (xNew xOld : EuclideanSpace ℝ (Fin n))
    (yNew yOld : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (ωPrev epsZero : ℝ) : ℝ :=
  let dx := ‖xNew - xOld‖
  let dy := ‖yNew - yOld‖
  if epsZero < dx ∧ epsZero < dy then
    Real.exp ((1 / 2 : ℝ) * Real.log (dy / dx) + (1 / 2 : ℝ) * Real.log ωPrev)
  else ωPrev

/-- Positivity of `primalWeightUpdate` whenever `0 < ωPrev`. -/
theorem primalWeightUpdate_pos (xNew xOld : EuclideanSpace ℝ (Fin n))
    (yNew yOld : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) {ωPrev : ℝ} (hω : 0 < ωPrev)
    (epsZero : ℝ) : 0 < primalWeightUpdate xNew xOld yNew yOld ωPrev epsZero := by
  dsimp only [primalWeightUpdate]; split_ifs
  · exact Real.exp_pos _
  · exact hω

/-- Geometric-mean identity for `primalWeightUpdate`: when `0 ≤ epsZero < ‖Δx‖, ‖Δy‖` and
`0 < ωPrev`, the log-dampened update equals `√((‖Δy‖ / ‖Δx‖) * ωPrev)`. -/
theorem primalWeightUpdate_eq_sqrt_mul {xNew xOld : EuclideanSpace ℝ (Fin n)}
    {yNew yOld : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {ωPrev epsZero : ℝ}
    (heps : 0 ≤ epsZero) (hdx : epsZero < ‖xNew - xOld‖) (hdy : epsZero < ‖yNew - yOld‖)
    (hω : 0 < ωPrev) :
    primalWeightUpdate xNew xOld yNew yOld ωPrev epsZero =
      Real.sqrt ((‖yNew - yOld‖ / ‖xNew - xOld‖) * ωPrev) := by
  dsimp only [primalWeightUpdate]
  split_ifs with h
  · have hdiv_pos : 0 < ‖yNew - yOld‖ / ‖xNew - xOld‖ :=
      div_pos (heps.trans_lt hdy) (heps.trans_lt hdx)
    set a : ℝ := (1 / 2 : ℝ) * Real.log (‖yNew - yOld‖ / ‖xNew - xOld‖) +
      (1 / 2 : ℝ) * Real.log ωPrev
    have hsq : (Real.exp a) ^ 2 = (‖yNew - yOld‖ / ‖xNew - xOld‖) * ωPrev := by
      rw [sq, ← Real.exp_add,
        show a + a = Real.log (‖yNew - yOld‖ / ‖xNew - xOld‖) + Real.log ωPrev by
          dsimp only [a]; ring,
        Real.exp_add, Real.exp_log hdiv_pos, Real.exp_log hω]
    rw [← hsq, Real.sqrt_sq (Real.exp_pos a).le]
  · exact absurd ⟨hdx, hdy⟩ h

/-- Single trial step of adaptive-step-size PDHG at scale `η` and primal weight `ω`. -/
@[expose] def adaptiveStepCandidate (P : GeneralLP m₁ m₂ n) (ω η : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
  let K' := matrixToEuclideanCLM P.stackedMatrix
  let x' := BoxProjection.extendedEuclideanBoxProj P.l P.u
    (z.1 - (η / ω) • (P.c - K'.adjoint z.2))
  let y' := BoxProjection.extendedEuclideanBoxProj P.dualLower P.dualUpper
    (z.2 + (η * ω) • (P.rhs - K' ((2 : ℝ) • x' - z.1)))
  (x', y')

/-- Adaptive trial iterates coincide with `lpPdhgStep` at `θ = 1` when `0 ≤ η` and `0 < ω`. -/
theorem adaptiveStepCandidate_eq_lpPdhgStep (P : GeneralLP m₁ m₂ n) {ω η : ℝ} (hω : 0 < ω)
    (hη : 0 ≤ η) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    adaptiveStepCandidate P ω η z =
      lpPdhgStep P (tauOfNNReal ⟨η, hη⟩ ⟨ω, hω.le⟩)
        (sigmaOfNNReal ⟨η, hη⟩ ⟨ω, hω.le⟩) 1 z := by
  rw [adaptiveStepCandidate, lpPdhgStep_def]
  have hτ : (tauOfNNReal ⟨η, hη⟩ ⟨ω, hω.le⟩ : ℝ) = η / ω := rfl
  have hσ : (sigmaOfNNReal ⟨η, hη⟩ ⟨ω, hω.le⟩ : ℝ) = η * ω := rfl
  rw [hτ, hσ]
  have h2x : ∀ u : EuclideanSpace ℝ (Fin n), (2 : ℝ) • u - z.1 = u + (1 : ℝ) • (u - z.1) := by
    intro u; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  rw [h2x]

/-- Upper step-size bound `ηBar = ‖(x' - x, y' - y)‖_ω² / |2 ⟪y' - y, K'(x' - x)⟫|`. -/
@[expose] def adaptiveStepBound (P : GeneralLP m₁ m₂ n) (ω : ℝ)
    (z z' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : ℝ :=
  omegaNorm ω (z'.1 - z.1) (z'.2 - z.2) ^ 2 /
    |2 * inner ℝ (z'.2 - z.2) (matrixToEuclideanCLM P.stackedMatrix (z'.1 - z.1))|

/-- Adaptive step-size acceptance condition
`2 η |⟪y' - y, K'(x' - x)⟫| ≤ ‖(x' - x, y' - y)‖_ω²`. -/
@[expose] def adaptiveStepAccepted (P : GeneralLP m₁ m₂ n) (ω η : ℝ)
    (z z' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : Prop :=
  2 * η * |inner ℝ (z'.2 - z.2) (matrixToEuclideanCLM P.stackedMatrix (z'.1 - z.1))| ≤
    omegaNorm ω (z'.1 - z.1) (z'.2 - z.2) ^ 2

/-- Next adaptive step-size candidate
`min ((1 - (k + 1)^(-0.3)) * ηBar) ((1 + (k + 1)^(-0.6)) * η)`. -/
@[expose] def adaptiveStepNextEta (η ηBar : ℝ) (k : ℕ) : ℝ :=
  min ((1 - ((k + 1 : ℝ) ^ (-(3 / 10 : ℝ)))) * ηBar)
    ((1 + ((k + 1 : ℝ) ^ (-(3 / 5 : ℝ)))) * η)

/-- **Adaptive Step-Size Guarantee**: for any `0 ≤ η`, `0 < ω`, and any `z, z'`, `η * ‖K'‖ ≤ 1`
implies `2 η |⟪y' - y, K'(x' - x)⟫| ≤ ‖(x' - x, y' - y)‖_ω²`. -/
theorem adaptiveStep_bound_of_le_inv_opNorm (P : GeneralLP m₁ m₂ n) {ω η : ℝ} (hω : 0 < ω)
    (hη : 0 ≤ η) (hstep : η * ‖matrixToEuclideanCLM P.stackedMatrix‖ ≤ 1)
    (z z' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    adaptiveStepAccepted P ω η z z' := by
  dsimp only [adaptiveStepAccepted]
  set K' := matrixToEuclideanCLM P.stackedMatrix
  set dx := z'.1 - z.1
  set dy := z'.2 - z.2
  have hcs : |inner ℝ dy (K' dx)| ≤ ‖K'‖ * ‖dx‖ * ‖dy‖ :=
    (abs_real_inner_le_norm dy (K' dx)).trans
      ((mul_le_mul_of_nonneg_left (K'.le_opNorm dx) (norm_nonneg dy)).trans_eq (by ring))
  have hamgm : 2 * (‖dx‖ * ‖dy‖) ≤ ω * ‖dx‖ ^ 2 + ‖dy‖ ^ 2 / ω := by
    have hdiff : ω * ‖dx‖ ^ 2 + ‖dy‖ ^ 2 / ω - 2 * (‖dx‖ * ‖dy‖) =
        (Real.sqrt ω * ‖dx‖ - ‖dy‖ / Real.sqrt ω) ^ 2 := by
      have hsq : Real.sqrt ω ^ 2 = ω := Real.sq_sqrt hω.le
      field_simp [(Real.sqrt_pos.mpr hω).ne']; rw [hsq]; ring
    linarith [sq_nonneg (Real.sqrt ω * ‖dx‖ - ‖dy‖ / Real.sqrt ω)]
  calc 2 * η * |inner ℝ dy (K' dx)| ≤ 2 * η * (‖K'‖ * ‖dx‖ * ‖dy‖) :=
        mul_le_mul_of_nonneg_left hcs (by linarith)
    _ = (η * ‖K'‖) * (2 * (‖dx‖ * ‖dy‖)) := by ring
    _ ≤ 1 * (2 * (‖dx‖ * ‖dy‖)) := mul_le_mul_of_nonneg_right hstep (by positivity)
    _ ≤ ω * ‖dx‖ ^ 2 + ‖dy‖ ^ 2 / ω := by linarith
    _ = omegaNorm ω dx dy ^ 2 := (omegaNorm_sq hω.le dx dy).symm

/-- Equivalence `adaptiveStepAccepted P ω η z z' ↔ η ≤ adaptiveStepBound P ω z z'` when the
denominator is positive. -/
theorem adaptiveStepAccepted_iff_le_adaptiveStepBound (P : GeneralLP m₁ m₂ n) (ω η : ℝ)
    (z z' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (hdenom : 0 < |2 * inner ℝ (z'.2 - z.2) (matrixToEuclideanCLM P.stackedMatrix (z'.1 - z.1))|) :
    adaptiveStepAccepted P ω η z z' ↔ η ≤ adaptiveStepBound P ω z z' := by
  rw [adaptiveStepAccepted, adaptiveStepBound, le_div_iff₀ hdenom]
  have habs2 : |2 * inner ℝ (z'.2 - z.2) (matrixToEuclideanCLM P.stackedMatrix (z'.1 - z.1))| =
      2 * |inner ℝ (z'.2 - z.2) (matrixToEuclideanCLM P.stackedMatrix (z'.1 - z.1))| := by
    rw [abs_mul, abs_of_pos zero_lt_two]
  rw [habs2]; constructor <;> intro h <;> linarith

/-- When an adaptive trial step is rejected at `η > 0`, the denominator
`|2 ⟪y' - y, K'(x' - x)⟫|` is strictly positive, `adaptiveStepBound P ω z z' < η`, and the
updated step size shrinks by at least `(1 - (k + 1) ^ (-(3 / 10 : ℝ)))`. -/
theorem adaptiveStep_rejection_contraction (P : GeneralLP m₁ m₂ n) {ω η : ℝ} (hη : 0 < η)
    (z z' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (hrej : ¬ adaptiveStepAccepted P ω η z z') (k : ℕ) :
    0 < |2 * inner ℝ (z'.2 - z.2) (matrixToEuclideanCLM P.stackedMatrix (z'.1 - z.1))| ∧
      adaptiveStepBound P ω z z' < η ∧
      adaptiveStepNextEta η (adaptiveStepBound P ω z z') k ≤
        (1 - ((k + 1 : ℝ) ^ (-(3 / 10 : ℝ)))) * η := by
  have hlt : omegaNorm ω (z'.1 - z.1) (z'.2 - z.2) ^ 2 <
      2 * η * |inner ℝ (z'.2 - z.2) (matrixToEuclideanCLM P.stackedMatrix (z'.1 - z.1))| :=
    lt_of_not_ge hrej
  have habs2 : |2 * inner ℝ (z'.2 - z.2) (matrixToEuclideanCLM P.stackedMatrix (z'.1 - z.1))| =
      2 * |inner ℝ (z'.2 - z.2) (matrixToEuclideanCLM P.stackedMatrix (z'.1 - z.1))| := by
    rw [abs_mul, abs_of_pos zero_lt_two]
  have hmul_pos : 0 < η *
      |2 * inner ℝ (z'.2 - z.2) (matrixToEuclideanCLM P.stackedMatrix (z'.1 - z.1))| := by
    rw [habs2]
    linarith [sq_nonneg (omegaNorm ω (z'.1 - z.1) (z'.2 - z.2))]
  have hdenom : 0 <
      |2 * inner ℝ (z'.2 - z.2) (matrixToEuclideanCLM P.stackedMatrix (z'.1 - z.1))| :=
    pos_of_mul_pos_right hmul_pos hη.le
  have hbound : adaptiveStepBound P ω z z' < η := by
    rw [adaptiveStepBound, div_lt_iff₀ hdenom, habs2]
    linarith
  have hk_base : (1 : ℝ) ≤ (k + 1 : ℝ) := by norm_cast; omega
  have hrpow : (k + 1 : ℝ) ^ (-(3 / 10 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hk_base (by norm_num)
  have hnext : adaptiveStepNextEta η (adaptiveStepBound P ω z z') k ≤
      (1 - ((k + 1 : ℝ) ^ (-(3 / 10 : ℝ)))) * η :=
    (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hbound.le (sub_nonneg.mpr hrpow))
  exact ⟨hdenom, hbound, hnext⟩

end RestartsPrimalWeightAdaptiveStep

/-! ### Section 2.5: Fishnet Casting Deterministic Operators -/

section FishnetCasting

variable {m₁ m₂ n : ℕ}

/-- Spectral casting ball `B_r := closedBall 0 ‖K'‖₂` in primal space. -/
@[expose] def spectralCastingBall (P : GeneralLP m₁ m₂ n) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall 0 ‖matrixToEuclideanCLM P.stackedMatrix‖

/-- Batched fixed-step PDHG update applied independently across `m` primal-dual candidates. -/
@[expose] def batchedLpPdhgStep (P : GeneralLP m₁ m₂ n) (τ σ : ℝ≥0) (θ : ℝ) {m : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin n))
    (Y : Fin m → EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    (Fin m → EuclideanSpace ℝ (Fin n)) × (Fin m → EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :=
  (fun i ↦ (lpPdhgStep P τ σ θ (X i, Y i)).1, fun i ↦ (lpPdhgStep P τ σ θ (X i, Y i)).2)

/-- Every column produced by `batchedLpPdhgStep` lies in `P.primalBox × P.dualBox`. -/
theorem batchedLpPdhgStep_mem_box {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) (τ σ : ℝ≥0) (θ : ℝ) {m : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin n))
    (Y : Fin m → EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (i : Fin m) :
    (batchedLpPdhgStep P τ σ θ X Y).1 i ∈ P.primalBox ∧
      (batchedLpPdhgStep P τ σ θ X Y).2 i ∈ P.dualBox :=
  lpPdhgStep_mem_box hBox τ σ θ (X i, Y i)

/-- Every column produced after `k ≥ 1` iterations of `batchedLpPdhgStep` lies in
`P.primalBox × P.dualBox`. -/
theorem iterate_batchedLpPdhgStep_mem_box {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) (τ σ : ℝ≥0) (θ : ℝ) {m : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin n))
    (Y : Fin m → EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) {k : ℕ} (hk : 1 ≤ k) (i : Fin m) :
    ((Function.uncurry (batchedLpPdhgStep P τ σ θ))^[k] (X, Y)).1 i ∈ P.primalBox ∧
      ((Function.uncurry (batchedLpPdhgStep P τ σ θ))^[k] (X, Y)).2 i ∈ P.dualBox := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_succ_apply']
  exact batchedLpPdhgStep_mem_box hBox τ σ θ _ _ i

/-- Deterministic convex-combination repopulation operator over surviving primal-dual
candidates. -/
@[expose] def repopulateConvexComb {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin n)) (y : ι → EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
  (∑ i ∈ s, w i • x i, ∑ i ∈ s, w i • y i)

/-- Convex combination repopulation preserves membership in `P.primalBox × P.dualBox`. -/
theorem repopulateConvexComb_mem_box {P : GeneralLP m₁ m₂ n} {ι : Type*} (s : Finset ι)
    {w : ι → ℝ} (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    {x : ι → EuclideanSpace ℝ (Fin n)} {y : ι → EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hx : ∀ i ∈ s, x i ∈ P.primalBox) (hy : ∀ i ∈ s, y i ∈ P.dualBox) :
    (repopulateConvexComb s w x y).1 ∈ P.primalBox ∧
      (repopulateConvexComb s w x y).2 ∈ P.dualBox :=
  ⟨P.convex_primalBox.sum_mem hw0 hw1 hx, P.convex_dualBox.sum_mem hw0 hw1 hy⟩

/-- Deterministic tie-broken total order on candidate indices induced by `score`. -/
@[expose] def scoreRel {m : ℕ} (score : Fin m → ℝ) (i j : Fin m) : Prop :=
  score i < score j ∨ (score i = score j ∧ i ≤ j)

/-- Transitivity of the lexicographically tie-broken candidate order `scoreRel score`. -/
private instance instIsTransScoreRel {m : ℕ} (score : Fin m → ℝ) :
    IsTrans (Fin m) (scoreRel score) where
  trans i j k hij hjk := by
    rcases hij with hij | ⟨hij_eq, hij_le⟩ <;> rcases hjk with hjk | ⟨hjk_eq, hjk_le⟩
    · exact Or.inl (hij.trans hjk)
    · exact Or.inl (hjk_eq ▸ hij)
    · exact Or.inl (hij_eq.symm ▸ hjk)
    · exact Or.inr ⟨hij_eq.trans hjk_eq, hij_le.trans hjk_le⟩

/-- Antisymmetry of the lexicographically tie-broken candidate order `scoreRel score`. -/
private instance instAntisymmScoreRel {m : ℕ} (score : Fin m → ℝ) :
    Std.Antisymm (scoreRel score) where
  antisymm i j hij hji := by
    rcases hij with hij | ⟨_, hij_le⟩ <;> rcases hji with hji | ⟨_, hji_le⟩
    · exact (lt_asymm hij hji).elim
    · exact (hij.ne (by linarith)).elim
    · exact (hji.ne (by linarith)).elim
    · exact le_antisymm hij_le hji_le

/-- Totality of the lexicographically tie-broken candidate order `scoreRel score`. -/
private instance instTotalScoreRel {m : ℕ} (score : Fin m → ℝ) :
    Std.Total (scoreRel score) where
  total i j := by
    rcases lt_trichotomy (score i) (score j) with hij | hij | hji
    · exact Or.inl (Or.inl hij)
    · rcases le_total i j with hij_le | hji_le
      · exact Or.inl (Or.inr ⟨hij, hij_le⟩)
      · exact Or.inr (Or.inr ⟨hij.symm, hji_le⟩)
    · exact Or.inr (Or.inl hji)

private lemma score_le_of_scoreRel {m : ℕ} {score : Fin m → ℝ} {i j : Fin m}
    (h : scoreRel score i j) : score i ≤ score j := by
  rcases h with hlt | ⟨heq, _⟩; exacts [hlt.le, heq.le]

/-- Sorted list of `Fin m` indices ordered by `scoreRel score`. -/
def scoreSortedList {m : ℕ} (score : Fin m → ℝ) : List (Fin m) :=
  @Finset.sort (Fin m) Finset.univ (scoreRel score) (Classical.decRel _)
    (instIsTransScoreRel score) (instAntisymmScoreRel score) (instTotalScoreRel score)

private lemma length_scoreSortedList {m : ℕ} (score : Fin m → ℝ) :
    (scoreSortedList score).length = m := by
  rw [scoreSortedList]
  exact (@Finset.length_sort (Fin m) Finset.univ (scoreRel score) (Classical.decRel _)
    (instIsTransScoreRel score) (instAntisymmScoreRel score) (instTotalScoreRel score)).trans
    (Finset.card_fin m)

/-- Deterministic half-culling index map keeping the best `m / 2` candidate indices ordered by
`score`. -/
@[expose] def cullBestHalfIdx {m : ℕ} (score : Fin m → ℝ) : Fin (m / 2) → Fin m :=
  fun k ↦ (scoreSortedList score)[k.1]'(by
    rw [length_scoreSortedList]; exact lt_of_lt_of_le k.2 (Nat.div_le_self m 2))

private lemma score_cullBestHalfIdx_le {m : ℕ} (score : Fin m → ℝ) (k : Fin (m / 2)) {j : Fin m}
    (hj : j ∉ Set.range (cullBestHalfIdx score)) :
    score (cullBestHalfIdx score k) ≤ score j := by
  have hj_mem : j ∈ scoreSortedList score := by
    rw [scoreSortedList]
    exact (@Finset.mem_sort (Fin m) Finset.univ (scoreRel score) (Classical.decRel _)
      (instIsTransScoreRel score) (instAntisymmScoreRel score) (instTotalScoreRel score) j).mpr
      (Finset.mem_univ j)
  obtain ⟨pos, hpos_lt, hpos_eq⟩ := List.mem_iff_getElem.mp hj_mem
  have hk_lt_pos : k.1 < pos := by
    by_contra hle; push Not at hle
    exact hj ⟨⟨pos, lt_of_le_of_lt hle k.2⟩, hpos_eq⟩
  have hpair : List.Pairwise (scoreRel score) (scoreSortedList score) := by
    rw [scoreSortedList]
    exact @Finset.pairwise_sort (Fin m) Finset.univ (scoreRel score) (Classical.decRel _)
      (instIsTransScoreRel score) (instAntisymmScoreRel score) (instTotalScoreRel score)
  have hk_lt : k.1 < (scoreSortedList score).length := by
    rw [length_scoreSortedList]; exact lt_of_lt_of_le k.2 (Nat.div_le_self m 2)
  have hle := score_le_of_scoreRel ((List.pairwise_iff_getElem.mp hpair)
    k.1 pos hk_lt hpos_lt hk_lt_pos)
  rwa [hpos_eq] at hle

/-- Injectivity of `cullBestHalfIdx`: kept indices are pairwise distinct. -/
theorem cullBestHalfIdx_injective {m : ℕ} (score : Fin m → ℝ) :
    Function.Injective (cullBestHalfIdx score) := by
  intro k₁ k₂ heq
  have hnodup : (scoreSortedList score).Nodup := by
    rw [scoreSortedList]
    exact @Finset.sort_nodup (Fin m) Finset.univ (scoreRel score) (Classical.decRel _)
      (instIsTransScoreRel score) (instAntisymmScoreRel score) (instTotalScoreRel score)
  have hlt1 : k₁.1 < (scoreSortedList score).length := by
    rw [length_scoreSortedList]; exact lt_of_lt_of_le k₁.2 (Nat.div_le_self m 2)
  have hlt2 : k₂.1 < (scoreSortedList score).length := by
    rw [length_scoreSortedList]; exact lt_of_lt_of_le k₂.2 (Nat.div_le_self m 2)
  have hget : (scoreSortedList score)[k₁.1]'hlt1 = (scoreSortedList score)[k₂.1]'hlt2 := heq
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  have hfin : (⟨k₁.1, hlt1⟩ : Fin (scoreSortedList score).length) = ⟨k₂.1, hlt2⟩ := hinj hget
  exact Fin.ext (congrArg (Fin.val (n := (scoreSortedList score).length)) hfin)

/-- Deterministic half-culling operator ordered by `dualityGapResidual`, keeping the `m / 2`
candidates with smallest duality gap. -/
@[expose] def cullBestHalfDualityGap (P : GeneralLP m₁ m₂ n) {m : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (Y : Fin m → EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    (Fin (m / 2) → EuclideanSpace ℝ (Fin n)) ×
      (Fin (m / 2) → EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :=
  let idx := cullBestHalfIdx (fun i ↦ dualityGapResidual P (X i) (Y i))
  (fun k ↦ X (idx k), fun k ↦ Y (idx k))

/-- Box invariance of `cullBestHalfDualityGap`: if all input columns lie in
`P.primalBox × P.dualBox`, so do all surviving columns. -/
theorem cullBestHalfDualityGap_mem_box {P : GeneralLP m₁ m₂ n} {m : ℕ}
    {X : Fin m → EuclideanSpace ℝ (Fin n)} {Y : Fin m → EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hx : ∀ i, X i ∈ P.primalBox) (hy : ∀ i, Y i ∈ P.dualBox) (k : Fin (m / 2)) :
    (cullBestHalfDualityGap P X Y).1 k ∈ P.primalBox ∧
      (cullBestHalfDualityGap P X Y).2 k ∈ P.dualBox :=
  ⟨hx _, hy _⟩

/-- Monotonicity of `cullBestHalfDualityGap`: every kept candidate has duality-gap residual at most
that of every discarded candidate. -/
theorem cullBestHalfDualityGap_dualityGapResidual_le (P : GeneralLP m₁ m₂ n) {m : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (Y : Fin m → EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (k : Fin (m / 2)) {j : Fin m}
    (hj : j ∉ Set.range (cullBestHalfIdx (fun i ↦ dualityGapResidual P (X i) (Y i)))) :
    dualityGapResidual P ((cullBestHalfDualityGap P X Y).1 k)
        ((cullBestHalfDualityGap P X Y).2 k) ≤
      dualityGapResidual P (X j) (Y j) :=
  score_cullBestHalfIdx_le (fun i ↦ dualityGapResidual P (X i) (Y i)) k hj

/-- Weighted-KKT variant of `cull_points`: restricts `m` primal-dual candidates to the `m / 2`
candidates with smallest `kktError P ω`. -/
@[expose] def cullBestHalf (P : GeneralLP m₁ m₂ n) (ω : ℝ) {m : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (Y : Fin m → EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    (Fin (m / 2) → EuclideanSpace ℝ (Fin n)) ×
      (Fin (m / 2) → EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :=
  let idx := cullBestHalfIdx (fun i ↦ kktError P ω (X i) (Y i))
  (fun k ↦ X (idx k), fun k ↦ Y (idx k))

/-- Box invariance of `cullBestHalf`: if all input columns lie in `P.primalBox × P.dualBox`,
so do all surviving columns. -/
theorem cullBestHalf_mem_box {P : GeneralLP m₁ m₂ n} (ω : ℝ) {m : ℕ}
    {X : Fin m → EuclideanSpace ℝ (Fin n)} {Y : Fin m → EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hx : ∀ i, X i ∈ P.primalBox) (hy : ∀ i, Y i ∈ P.dualBox) (k : Fin (m / 2)) :
    (cullBestHalf P ω X Y).1 k ∈ P.primalBox ∧ (cullBestHalf P ω X Y).2 k ∈ P.dualBox :=
  ⟨hx _, hy _⟩

/-- Monotonicity of `cullBestHalf`: every kept candidate has KKT error at most that of every
discarded candidate. -/
theorem cullBestHalf_kktError_le (P : GeneralLP m₁ m₂ n) (ω : ℝ) {m : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (Y : Fin m → EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (k : Fin (m / 2)) {j : Fin m}
    (hj : j ∉ Set.range (cullBestHalfIdx (fun i ↦ kktError P ω (X i) (Y i)))) :
    kktError P ω ((cullBestHalf P ω X Y).1 k) ((cullBestHalf P ω X Y).2 k) ≤
      kktError P ω (X j) (Y j) :=
  score_cullBestHalfIdx_le (fun i ↦ kktError P ω (X i) (Y i)) k hj

end FishnetCasting

/-! ### Concrete Two-Dimensional Witnesses -/

section Witnesses

/-- Non-optimal concrete iterate witness on `fin2MixedLP`: starting at `(0, 0)`, one adaptive trial
step at `η = (2 * ‖K'‖)⁻¹` enters `primalBox × dualBox`, has positive `kktError`, and satisfies
`adaptiveStepAccepted`, while `(0, 0)` fails `SatisfiesRelativeKKT fin2MixedLP 0`. -/
theorem fin2_satisfiesRelativeKKT_and_adaptiveStep_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let y₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := 0
    let K' := matrixToEuclideanCLM fin2MixedLP.stackedMatrix
    let η : ℝ := (2 * ‖K'‖)⁻¹
    let z₁ := adaptiveStepCandidate fin2MixedLP 1 η (x₀, y₀)
    z₁.1 ∈ fin2MixedLP.primalBox ∧ z₁.2 ∈ fin2MixedLP.dualBox ∧
      0 < kktError fin2MixedLP 1 z₁.1 z₁.2 ∧ ¬ SatisfiesRelativeKKT fin2MixedLP 0 x₀ y₀ ∧
      adaptiveStepAccepted fin2MixedLP 1 η (x₀, y₀) z₁ := by
  intro x₀ y₀ K' η z₁
  have hK'_pos : 0 < ‖K'‖ := by
    obtain ⟨_, _, _, _, _, _, _, _, hpos⟩ := exists_fin2_primalDualOptimal; exact hpos
  have hη_pos : 0 < η := inv_pos.mpr (mul_pos zero_lt_two hK'_pos)
  have hstep_le : η * ‖K'‖ ≤ 1 := by
    dsimp only [η]; rw [inv_mul_eq_div, div_le_one (mul_pos zero_lt_two hK'_pos)]; linarith
  have hmem : z₁.1 ∈ fin2MixedLP.primalBox ∧ z₁.2 ∈ fin2MixedLP.dualBox := by
    dsimp only [z₁]
    rw [adaptiveStepCandidate_eq_lpPdhgStep fin2MixedLP zero_lt_one hη_pos.le]
    exact lpPdhgStep_mem_box isExtendedBox_fin2MixedLP _ _ 1 (x₀, y₀)
  have hKv_ge : (1 : ℝ) ≤ ‖K' !₂[1, 0]‖ := by
    have hG_0 : matrixToEuclideanCLM fin2MixedLP.G !₂[1, 0] 0 = 1 := by
      rw [matrixToEuclideanCLM_apply, Fin.sum_univ_two]
      change fin2MixedLP.G 0 0 * 1 + fin2MixedLP.G 0 1 * 0 = 1
      rw [show fin2MixedLP.G 0 0 = 1 from rfl]; ring
    have h0 : 1 ≤ |K' !₂[1, 0] (.inl 0)| := by
      have hG_inl : K' !₂[1, 0] (.inl 0) = matrixToEuclideanCLM fin2MixedLP.G !₂[1, 0] 0 := by
        rw [← fin2MixedLP.sumLeft_matrixToEuclideanCLM_stackedMatrix !₂[1, 0], sumLeft_apply]
      rw [hG_inl, hG_0, abs_one]
    exact h0.trans (PiLp.norm_apply_le (K' !₂[1, 0]) (.inl 0))
  have hK_ge : (1 : ℝ) ≤ ‖K'‖ := by
    have hv := K'.le_opNorm !₂[1, 0]
    have hnorm1 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    rw [hnorm1, mul_one] at hv; exact hKv_ge.trans hv
  have hc0 : fin2MixedLP.c 0 = 4 := rfl
  have hc1 : fin2MixedLP.c 1 = -1 := rfl
  have hh0 : fin2MixedLP.h 0 = 3 := rfl
  have hpos_kkt : 0 < kktError fin2MixedLP 1 z₁.1 z₁.2 := by
    refine lt_of_le_of_ne (kktError_nonneg _ _ _ _) (fun h0 ↦ ?_)
    have hopt := (kktError_eq_zero_iff_isPrimalDualOptimal hmem.1 hmem.2 zero_lt_one).mp h0.symm
    have hprimal_opt : primalObj fin2MixedLP z₁.1 = 3 := by
      obtain ⟨x_star, _, _, hopt_star, _, _, _, hobj_star, _⟩ := exists_fin2_primalDualOptimal
      exact le_antisymm (hobj_star ▸ hopt.1.2 x_star hopt_star.1.1)
        (hobj_star ▸ hopt_star.1.2 z₁.1 hopt.1.1)
    have hz1_fst : z₁.1 = BoxProjection.extendedEuclideanBoxProj fin2MixedLP.l fin2MixedLP.u
        (x₀ - η • fin2MixedLP.c) := by dsimp only [z₁, adaptiveStepCandidate]; simp [y₀]
    have hz1_0 : z₁.1 0 = 1 := by
      rw [hz1_fst, BoxProjection.extendedEuclideanBoxProj_apply]
      change BoxProjection.extendedScalarBoxProj ((1 : ℝ) : EReal) ⊤ (x₀ 0 - η * fin2MixedLP.c 0) =
        1
      rw [BoxProjection.extendedScalarBoxProj_coe_top, hc0, show x₀ 0 = 0 from rfl]
      exact max_eq_right (by linarith)
    have hz1_1 : z₁.1 1 = η := by
      rw [hz1_fst, BoxProjection.extendedEuclideanBoxProj_apply]
      change BoxProjection.extendedScalarBoxProj ⊥ ((4 : ℝ) : EReal) (x₀ 1 - η * fin2MixedLP.c 1) =
        η
      rw [BoxProjection.extendedScalarBoxProj_bot_coe, hc1, show x₀ 1 = 0 from rfl, mul_neg_one,
        sub_neg_eq_add, zero_add]
      exact min_eq_left ((inv_le_one_of_one_le₀ (by linarith)).trans (by norm_num))
    have hobj_eq : primalObj fin2MixedLP z₁.1 = 4 - η := by
      rw [primalObj_def, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Fin.sum_univ_two, Fin.isValue, star_trivial, dotProduct]
      rw [hc0, hc1, hz1_0, hz1_1]; ring
    have hη_eq : η = 1 := by linarith
    have h2K_eq : 2 * ‖K'‖ = 1 := by dsimp only [η] at hη_eq; simpa using congrArg Inv.inv hη_eq
    linarith
  refine ⟨hmem.1, hmem.2, hpos_kkt, ?_, ?_⟩
  · intro hkkt
    have hprim := hkkt.2.1
    rw [zero_mul, primalResidualNorm_eq_sqrt] at hprim
    have hprim0 : primalResidualSq fin2MixedLP x₀ = 0 :=
      (Real.sqrt_eq_zero (by rw [primalResidualSq_def]; positivity)).mp
        (le_antisymm hprim (Real.sqrt_nonneg _))
    have hG := ((primalResidualSq_eq_zero_iff fin2MixedLP x₀).mp hprim0).1 0
    have hG00 : matrixToEuclideanCLM fin2MixedLP.G x₀ 0 = 0 := by
      rw [matrixToEuclideanCLM_apply, Fin.sum_univ_two, show x₀ 0 = 0 from rfl,
        show x₀ 1 = 0 from rfl]; ring
    rw [hh0] at hG; linarith
  · exact adaptiveStep_bound_of_le_inv_opNorm fin2MixedLP zero_lt_one hη_pos.le hstep_le (x₀, y₀) z₁

/-- Preconditioning witness on `fin2MixedLP`: diagonal scaling `dr = (2, 1/2)` and `dc = (3, 1)`
preserves optimality and objective value under `precondLP`. -/
theorem fin2_precondLP_optimal_witness :
    let dr : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 2) (fun _ ↦ 1 / 2)
    let dc : Fin 2 → ℝ := ![3, 1]
    ∃ (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (lam : EuclideanSpace ℝ (Fin 2)),
      IsPrimalDualOptimal (precondLP fin2MixedLP dr dc) (scaleVec dc x) (scaleVec dr y)
        (scaleVec (fun j ↦ (dc j)⁻¹) lam) ∧
      primalObj (precondLP fin2MixedLP dr dc) (scaleVec dc x) = 3 := by
  intro dr dc
  obtain ⟨x, y, lam, hopt, _, _, _, hobj, _⟩ := exists_fin2_primalDualOptimal
  have hdr : ∀ k, 0 < dr k := by rintro (i | j) <;> norm_num [dr]
  have hdc : ∀ j, 0 < dc j := by intro j; fin_cases j <;> norm_num [dc]
  exact ⟨x, y, lam, (isPrimalDualOptimal_precondLP_iff hdr hdc x y lam).mpr hopt,
    (primalObj_precondLP (fun j ↦ (hdc j).ne') x).trans hobj⟩

/-- Ruiz equilibration witness on `fin2MixedLP` at `N = 1`: reindexing `stackedMatrix` via
`finSumFinEquiv` preserves strict positivity of diagonal scalings, achieves unit-bounded row and
column infinity norms, matches `precondLP` entries, and preserves primal-dual optimality and optimal
objective value `3`. -/
theorem fin2MixedLP_ruizScaling_witness :
    let K : Matrix (Fin (1 + 1)) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ fin2MixedLP.stackedMatrix (finSumFinEquiv.symm i) j
    let res := ruizScaling K 1
    let dr : Fin 1 ⊕ Fin 1 → ℝ := fun k ↦ res.2.1 (finSumFinEquiv k)
    let dc : Fin 2 → ℝ := res.2.2
    (∀ i, 0 < res.2.1 i) ∧ (∀ j, 0 < res.2.2 j) ∧
      (∀ i, rowInfNorm res.1 i ≤ 1) ∧ (∀ j, colInfNorm res.1 j ≤ 1) ∧
      (∀ k j, (precondLP fin2MixedLP dr dc).stackedMatrix k j = res.1 (finSumFinEquiv k) j) ∧
      (∃ (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
        (lam : EuclideanSpace ℝ (Fin 2)),
        (IsPrimalDualOptimal (precondLP fin2MixedLP dr dc) (scaleVec dc x) (scaleVec dr y)
            (scaleVec (fun j ↦ (dc j)⁻¹) lam) ↔ IsPrimalDualOptimal fin2MixedLP x y lam) ∧
        IsPrimalDualOptimal (precondLP fin2MixedLP dr dc) (scaleVec dc x) (scaleVec dr y)
          (scaleVec (fun j ↦ (dc j)⁻¹) lam) ∧
        primalObj (precondLP fin2MixedLP dr dc) (scaleVec dc x) = 3) := by
  intro K res dr dc
  have hpos := ruizScaling_pos K 1
  have hdr : ∀ k, 0 < dr k := fun k ↦ hpos.1 (finSumFinEquiv k)
  have hdc : ∀ j, 0 < dc j := hpos.2
  have hrow : ∀ i, rowInfNorm res.1 i ≤ 1 := fun i ↦ rowInfNorm_ruizScaling_le_one K le_rfl i
  have hcol : ∀ j, colInfNorm res.1 j ≤ 1 := fun j ↦ colInfNorm_ruizScaling_le_one K le_rfl j
  have hmat : ∀ k j,
      (precondLP fin2MixedLP dr dc).stackedMatrix k j = res.1 (finSumFinEquiv k) j := by
    intro k j
    rw [show res = ruizScaling K 1 from rfl, ruizScaling_fst_eq K 1 (finSumFinEquiv k) j]
    have hK : K (finSumFinEquiv k) j = fin2MixedLP.stackedMatrix k j := by simp [K]
    rw [hK]
    cases k <;> rfl
  obtain ⟨x, y, lam, hopt, _, _, _, hobj, _⟩ := exists_fin2_primalDualOptimal
  have hiff := isPrimalDualOptimal_precondLP_iff (P := fin2MixedLP) hdr hdc x y lam
  exact ⟨hpos.1, hpos.2, hrow, hcol, hmat,
    ⟨x, y, lam, hiff, hiff.mpr hopt, (primalObj_precondLP (fun j ↦ (hdc j).ne') x).trans hobj⟩⟩

end Witnesses

end Papers.arxiv_2508_16806

end
