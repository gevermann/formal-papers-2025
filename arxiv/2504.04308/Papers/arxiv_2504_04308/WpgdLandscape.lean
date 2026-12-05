module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Davoud Ataee Tarzanagh, Ankit
   Singh Rawat, Maryam Fazel, Samet Oymak, "Gating is Weighting: Understanding Gated Linear
   Attention through In-context Learning", arXiv:2504.04308 (v1),
   https://arxiv.org/abs/2504.04308. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04308.WpgdConvexity

import TauCeti.Analysis.Matrix.PosDef

/-!
# Optimization Landscape of One-Step WPGD

This module proves the main stationary-point, global-uniqueness, and isotropic-covariance landscape
theorems for sample-wise Weighted Preconditioned Gradient Descent (WPGD) from `sec/wpgd.tex` and
`supp/supp_wpgd_unique.tex` of `arXiv:2504.04308v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_04308.wpgdPrecondOfGamma`, `Papers.arxiv_2504_04308.wpgdWeightOfGamma`,
  `Papers.arxiv_2504_04308.wpgdScaleConst`: canonical preconditioner `P(γ) = ((γ / M) Σ + I)⁻¹`,
  weight vector `ω(γ) = (h₂(γ) R + I)⁻¹ r`, and hyperbolic product constant `cStar`.
* `Papers.arxiv_2504_04308.thm_station_wpgd`,
  `Papers.arxiv_2504_04308.isWpgdStationary_nonzero_iff`,
  `Papers.arxiv_2504_04308.isWpgdStationary_classification`: fixed-point stationary solutions and
  complete classification of stationary points of `wpgdRisk S` (`thm:station:wpgd`).
* `Papers.arxiv_2504_04308.thm_unique_wpgd_contracting`,
  `Papers.arxiv_2504_04308.thm_unique_wpgd`,
  `Papers.arxiv_2504_04308.thm_unique_wpgd_spectrum`: contraction of the fixed-point map and
  uniqueness of the global minimizer up to hyperbolic rescaling `α * β = cStar`
  (`thm:unique:wpgd`).
* `Papers.arxiv_2504_04308.coroll_unique`: isotropic specialization `covX = 1`
  (`coroll:unique`, `eqn:opt:obj`, `optim wpgd risk`).

## Source correspondence

* Section `Optimization landscape of WPGD` (`sec/wpgd.tex`): `thm:station:wpgd`, `thm:unique:wpgd`,
  `coroll:unique`, and `eqn:pstar_and_wstar`.
* Appendix `Optimization landscape of WPGD` (`supp/supp_wpgd_unique.tex`): fixed-point reduction,
  uniqueness up to rescaling, and isotropic risk simplification.

## Formalization Notes

* In `sec/wpgd.tex` (`eqn:pstar_and_wstar`) and `supp/supp_wpgd_unique.tex`, `P*` is printed as
  `Σ^{-1/2} ((γ* / M) Σ + I)⁻¹ Σ^{-1/2}` instead of `Σ^{-1/2} ((γ* / M) I + Σ⁻¹)⁻¹ Σ^{-1/2} =
  ((γ* / M) Σ + I)⁻¹`. `thm_station_wpgd` and `thm_unique_wpgd` prove the repaired formula
  `wpgdPrecondOfGamma S γStar` (and record its equality with `Σ^{-1/2} ((γ* / M) I + Σ⁻¹)⁻¹
  Σ^{-1/2}`); the printed formula is refuted in `WpgdCounterexample.lean`.
* Degenerate boundary pairs `(P = 0, ω ⬝ᵥ r = 0)` and `(ω = 0, tr(Σ² P) = 0)` also have zero
  gradients (`isWpgdStationary_classification`), whereas nondegenerate stationary points
  (`P ≠ 0 ∧ ω ≠ 0`) and all global minimizers satisfy the exact fixed-point characterization
  (`isWpgdStationary_nonzero_iff`, `thm_unique_wpgd`).
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal MatrixOrder

namespace Papers.arxiv_2504_04308

/-! ## Stationarity, Uniqueness, and Isotropic Specialization -/

section MainLandscapeTheorems

private lemma dotProduct_self_pos {m : ℕ} {x : Fin m → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    fun h ↦ hx (dotProduct_self_eq_zero.mp h.symm)

/-- Preconditioner matrix `P(γ) = ((γ / M) • covX + 1)⁻¹` parameterized by `γ`. -/
noncomputable def wpgdPrecondOfGamma {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (γ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((γ / (S.covX.trace + S.noiseStd ^ 2)) • S.covX + 1)⁻¹

/-- Unfolding lemma for `wpgdPrecondOfGamma`. -/
theorem wpgdPrecondOfGamma_def {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (γ : ℝ) :
    wpgdPrecondOfGamma S γ = ((γ / (S.covX.trace + S.noiseStd ^ 2)) • S.covX + 1)⁻¹ := rfl

/-- Gating weight vector `ω(γ) = (h2Mat covX σ γ • R + 1)⁻¹ *ᵥ r` parameterized by `γ`. -/
noncomputable def wpgdWeightOfGamma {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (γ : ℝ) : Fin n → ℝ :=
  (h2Mat S.covX S.noiseStd γ • S.taskCorrMat + 1)⁻¹ *ᵥ S.taskCorrVec

/-- Unfolding lemma for `wpgdWeightOfGamma`. -/
theorem wpgdWeightOfGamma_def {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (γ : ℝ) :
    wpgdWeightOfGamma S γ = (h2Mat S.covX S.noiseStd γ • S.taskCorrMat + 1)⁻¹ *ᵥ S.taskCorrVec :=
  rfl

/-- Optimal scaling constant `c(ω) = (ω ⬝ᵥ r) / (M * (ω ⬝ᵥ ω))`. -/
noncomputable def wpgdScaleConst {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (ω : Fin n → ℝ) : ℝ :=
  (ω ⬝ᵥ S.taskCorrVec) / ((S.covX.trace + S.noiseStd ^ 2) * (ω ⬝ᵥ ω))

/-- Unfolding lemma for `wpgdScaleConst`. -/
theorem wpgdScaleConst_def {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (ω : Fin n → ℝ) :
    wpgdScaleConst S ω = (ω ⬝ᵥ S.taskCorrVec) / ((S.covX.trace + S.noiseStd ^ 2) * (ω ⬝ᵥ ω)) :=
  rfl

/-- Positive-definiteness of `wpgdPrecondOfGamma S γ` for `0 ≤ γ`. -/
theorem wpgdPrecondOfGamma_posDef {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S) {γ : ℝ} (hγ : 0 ≤ γ) :
    (wpgdPrecondOfGamma S γ).PosDef := by
  have : NeZero d := ⟨hS.correlatedTask.pos_d.ne'⟩
  have hM : 0 < S.covX.trace + S.noiseStd ^ 2 := by
    linarith [hS.covX_posDef.trace_pos, sq_nonneg S.noiseStd]
  exact (Matrix.PosDef.posSemidef_add
    (hS.covX_posDef.posSemidef.smul (div_nonneg hγ hM.le)) Matrix.PosDef.one).inv

/-- Positive-definiteness of `h2Mat S.covX S.noiseStd γ • S.taskCorrMat + 1` for `0 ≤ γ`. -/
theorem wpgdWeightOfGamma_posDef_mat {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S) {γ : ℝ} (hγ : 0 ≤ γ) :
    (h2Mat S.covX S.noiseStd γ • S.taskCorrMat + 1).PosDef := by
  have : NeZero d := ⟨hS.correlatedTask.pos_d.ne'⟩
  exact Matrix.PosDef.posSemidef_add (hS.correlatedTask.taskCorrMat_posSemidef.smul
    (h2Mat_pos hS.covX_posDef hS.noiseStd_nonneg hγ).le) Matrix.PosDef.one

/-- `wpgdWeightOfGamma S γ` is nonzero whenever `S.taskCorrVec ≠ 0` and `0 ≤ γ`. -/
theorem wpgdWeightOfGamma_ne_zero {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S) (hr : S.taskCorrVec ≠ 0)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    wpgdWeightOfGamma S γ ≠ 0 := by
  intro h0
  let _ := (wpgdWeightOfGamma_posDef_mat hS hγ).isUnit.invertible
  have hmul : (h2Mat S.covX S.noiseStd γ • S.taskCorrMat + 1) *ᵥ wpgdWeightOfGamma S γ =
      S.taskCorrVec := by
    rw [wpgdWeightOfGamma_def, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, one_mulVec]
  rw [h0, mulVec_zero] at hmul; exact hr hmul.symm

private lemma wpgdScaleConst_pos_of_gamma {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S) (hr : S.taskCorrVec ≠ 0)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    0 < wpgdScaleConst S (wpgdWeightOfGamma S γ) := by
  have : NeZero d := ⟨hS.correlatedTask.pos_d.ne'⟩
  have hM : 0 < S.covX.trace + S.noiseStd ^ 2 := by
    linarith [hS.covX_posDef.trace_pos, sq_nonneg S.noiseStd]
  have hdot_pos : 0 < wpgdWeightOfGamma S γ ⬝ᵥ S.taskCorrVec := by
    simpa [star_trivial, wpgdWeightOfGamma_def, dotProduct_comm] using
      (wpgdWeightOfGamma_posDef_mat hS hγ).inv.dotProduct_mulVec_pos hr
  exact div_pos hdot_pos
    (mul_pos hM (dotProduct_self_pos (wpgdWeightOfGamma_ne_zero hS hr hγ)))

private lemma wpgdPrecondOfGamma_comm_covX {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S) {γ : ℝ} (hγ : 0 ≤ γ) :
    wpgdPrecondOfGamma S γ * S.covX = S.covX * wpgdPrecondOfGamma S γ := by
  let A := (γ / (S.covX.trace + S.noiseStd ^ 2)) • S.covX + 1
  have hA_pos : A.PosDef := Matrix.posDef_inv_iff.mp (wpgdPrecondOfGamma_posDef hS hγ)
  let _ := hA_pos.isUnit.invertible
  have hcomm : A * S.covX = S.covX * A := by
    simp only [A, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
  calc
    A⁻¹ * S.covX = A⁻¹ * ((S.covX * A) * A⁻¹) := by
        rw [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
    _ = (A⁻¹ * A) * S.covX * A⁻¹ := by rw [← hcomm]; simp only [Matrix.mul_assoc]
    _ = S.covX * A⁻¹ := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]

private lemma wpgdPrecondOfGamma_traces {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S) {γ : ℝ} (hγ : 0 ≤ γ) :
    let K := wpgdPrecondOfGamma S γ
    let M := S.covX.trace + S.noiseStd ^ 2
    let T₁ := (S.covX * Kᵀ * S.covX * K).trace
    let T₂ := (S.covX * S.covX * Kᵀ * S.covX * K).trace
    0 < T₁ ∧ 0 < T₂ ∧ 0 < (S.covX * S.covX * K).trace ∧
      h2Mat S.covX S.noiseStd γ = T₂ / (M * T₁ + T₂) ∧
      (S.covX * S.covX * K).trace = (M * T₁ + γ * T₂) / M := by
  have : NeZero d := ⟨hS.correlatedTask.pos_d.ne'⟩
  let K := wpgdPrecondOfGamma S γ; let M := S.covX.trace + S.noiseStd ^ 2
  let T₁ := (S.covX * Kᵀ * S.covX * K).trace
  let T₂ := (S.covX * S.covX * Kᵀ * S.covX * K).trace
  have hM : 0 < M := by linarith [hS.covX_posDef.trace_pos, sq_nonneg S.noiseStd]
  have hM0 : M ≠ 0 := hM.ne'
  have hK_pos := wpgdPrecondOfGamma_posDef hS hγ
  have hK_sym : Kᵀ = K := hK_pos.isHermitian.isSymm.eq
  have hK_ne : K ≠ 0 := fun h0 ↦ by
    have htr := hK_pos.trace_pos
    change K.trace > 0 at htr
    simp [h0] at htr
  have hT1_pos : 0 < T₁ := lt_of_le_of_ne
    (trace_covX_mul_transpose_mul_covX_mul_nonneg hS.covX_posDef.posSemidef K) fun h0 ↦ hK_ne
      ((trace_covX_mul_transpose_mul_covX_mul_eq_zero_iff hS.covX_posDef K).mp h0.symm)
  have hT2_pos : 0 < T₂ := lt_of_le_of_ne
    (trace_covX_sq_mul_transpose_mul_covX_mul_nonneg hS.covX_posDef.posSemidef K) fun h0 ↦ hK_ne
      ((trace_covX_sq_mul_transpose_mul_covX_mul_eq_zero_iff hS.covX_posDef K).mp h0.symm)
  have hh2_eq : h2Mat S.covX S.noiseStd γ = T₂ / (M * T₁ + T₂) := by
    rw [h2Mat_def]
    have hK' : ((γ / M) • S.covX + 1)⁻¹ = K := rfl
    have hT1' : (S.covX * K * S.covX * K).trace = T₁ := by
      dsimp only [T₁]; rw [hK_sym]
    have hT2' : (S.covX * S.covX * K * S.covX * K).trace = T₂ := by
      dsimp only [T₂]; rw [hK_sym]
    change (1 + M * (S.covX * ((γ / M) • S.covX + 1)⁻¹ * S.covX *
        ((γ / M) • S.covX + 1)⁻¹).trace /
      (S.covX * S.covX * ((γ / M) • S.covX + 1)⁻¹ * S.covX *
        ((γ / M) • S.covX + 1)⁻¹).trace)⁻¹ = T₂ / (M * T₁ + T₂)
    rw [hK', hT1', hT2']
    have hden : M * T₁ + T₂ ≠ 0 := by positivity
    field_simp [hT2_pos.ne', hden]; ring
  let _ := (Matrix.posDef_inv_iff.mp hK_pos).isUnit.invertible
  have hK_exp : K = (γ / M) • (K * S.covX * K) + K * K := by
    calc
      K = K * ((((γ / M) • S.covX + 1) : Matrix (Fin d) (Fin d) ℝ) * K) := by
          rw [← Matrix.mul_assoc,
            show K * ((γ / M) • S.covX + 1) = 1 from Matrix.inv_mul_of_invertible _,
            Matrix.one_mul]
      _ = (γ / M) • (K * S.covX * K) + K * K := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_assoc]
  have hcomm : K * S.covX = S.covX * K := wpgdPrecondOfGamma_comm_covX hS hγ
  have htr_id : (S.covX * S.covX * K).trace = (M * T₁ + γ * T₂) / M := by
    have hmul : S.covX * S.covX * K =
        (γ / M) • (S.covX * S.covX * K * S.covX * K) + S.covX * S.covX * K * K := by
      conv_lhs => rw [hK_exp]
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
    have h1 : (S.covX * S.covX * K * K).trace = T₁ := by
      dsimp only [T₁]; rw [hK_sym]
      calc
        (S.covX * S.covX * K * K).trace = (S.covX * (S.covX * K) * K).trace := by
            simp only [Matrix.mul_assoc]
        _ = (S.covX * (K * S.covX) * K).trace := by rw [← hcomm]
        _ = (S.covX * K * S.covX * K).trace := by simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, h1, show (S.covX * S.covX * K *
      S.covX * K).trace = T₂ from by dsimp only [T₂]; rw [hK_sym]]
    field_simp [hM0]; ring
  exact ⟨hT1_pos, hT2_pos, trace_covX_sq_mul_posDef_pos hS.covX_posDef hK_pos, hh2_eq, htr_id⟩

private lemma stationary_of_fixedPoint {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S) (hr : S.taskCorrVec ≠ 0)
    {γStar : ℝ} (hγ1 : 1 ≤ γStar)
    (hfix : h1Mat S.taskCorrMat S.taskCorrVec (h2Mat S.covX S.noiseStd γStar) + 1 = γStar)
    {α β : ℝ} (hαβ : α * β = wpgdScaleConst S (wpgdWeightOfGamma S γStar)) :
    IsWpgdStationary S (α • wpgdPrecondOfGamma S γStar) (β • wpgdWeightOfGamma S γStar) := by
  have hγ0 : 0 ≤ γStar := zero_le_one.trans hγ1
  have : NeZero d := ⟨hS.correlatedTask.pos_d.ne'⟩
  let M := S.covX.trace + S.noiseStd ^ 2
  let K := wpgdPrecondOfGamma S γStar; let ω := wpgdWeightOfGamma S γStar
  let cStar := wpgdScaleConst S ω
  have hM : 0 < M := by linarith [hS.covX_posDef.trace_pos, sq_nonneg S.noiseStd]
  have hM0 : M ≠ 0 := hM.ne'
  have hww := dotProduct_self_pos (wpgdWeightOfGamma_ne_zero hS hr hγ0)
  have hK_pos := wpgdPrecondOfGamma_posDef hS hγ0
  let _ := (Matrix.posDef_inv_iff.mp hK_pos).isUnit.invertible
  have hKA : K * ((γStar / M) • S.covX + 1) = 1 := Matrix.inv_mul_of_invertible _
  let _ := (wpgdWeightOfGamma_posDef_mat hS hγ0).isUnit.invertible
  have hBω : (h2Mat S.covX S.noiseStd γStar • S.taskCorrMat + 1) *ᵥ ω = S.taskCorrVec := by
    rw [show ω = wpgdWeightOfGamma S γStar from rfl, wpgdWeightOfGamma_def, Matrix.mulVec_mulVec,
      Matrix.mul_inv_of_invertible, one_mulVec]
  have hγ_eq : (ω ⬝ᵥ (S.taskCorrMat *ᵥ ω)) / (ω ⬝ᵥ ω) + 1 = γStar := hfix
  have hwRw : ω ⬝ᵥ (S.taskCorrMat *ᵥ ω) = (γStar - 1) * (ω ⬝ᵥ ω) :=
    (div_eq_iff hww.ne').mp (by linarith)
  have hwr : ω ⬝ᵥ S.taskCorrVec =
      (h2Mat S.covX S.noiseStd γStar * (γStar - 1) + 1) * (ω ⬝ᵥ ω) := by
    calc
      ω ⬝ᵥ S.taskCorrVec = ω ⬝ᵥ ((h2Mat S.covX S.noiseStd γStar • S.taskCorrMat + 1) *ᵥ ω) := by
          rw [hBω]
      _ = (h2Mat S.covX S.noiseStd γStar * (γStar - 1) + 1) * (ω ⬝ᵥ ω) := by
          simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
            dotProduct_smul, smul_eq_mul, hwRw]; ring
  obtain ⟨hT1, hT2, _, hh2_eq, htr_id⟩ := wpgdPrecondOfGamma_traces hS hγ0
  let T₁ := (S.covX * Kᵀ * S.covX * K).trace; let T₂ := (S.covX * S.covX * Kᵀ * S.covX * K).trace
  change 0 < T₁ at hT1; change 0 < T₂ at hT2
  change h2Mat S.covX S.noiseStd γStar = T₂ / (M * T₁ + T₂) at hh2_eq
  change (S.covX * S.covX * K).trace = (M * T₁ + γStar * T₂) / M at htr_id
  have hM_T : M * T₁ + T₂ ≠ 0 := by positivity
  have hgradP :
      wpgdRiskGradP S.covX S.taskCorrMat S.taskCorrVec S.noiseStd (α • K) (β • ω) = 0 := by
    rw [wpgdRiskGradP_def]
    have hsc' : cStar * (M * (ω ⬝ᵥ ω)) = ω ⬝ᵥ S.taskCorrVec :=
      div_mul_cancel₀ _ (mul_pos hM hww).ne'
    have hc1 : 2 * M * ((β • ω) ⬝ᵥ (β • ω)) * α = 2 * β * (ω ⬝ᵥ S.taskCorrVec) := by
      simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
      calc 2 * M * (β * (β * (ω ⬝ᵥ ω))) * α = 2 * β * ((α * β) * (M * (ω ⬝ᵥ ω))) := by ring
        _ = 2 * β * (ω ⬝ᵥ S.taskCorrVec) := by rw [hαβ, hsc']
    have hc2 : 2 * ((β • ω) ⬝ᵥ (β • ω) + (β • ω) ⬝ᵥ (S.taskCorrMat *ᵥ (β • ω))) * α =
        2 * β * (ω ⬝ᵥ S.taskCorrVec) * (γStar / M) := by
      simp only [dotProduct_smul, smul_dotProduct, Matrix.mulVec_smul, smul_eq_mul, hwRw]
      have h1 : 2 * (β * (β * (ω ⬝ᵥ ω)) + β * (β * ((γStar - 1) * (ω ⬝ᵥ ω)))) * α =
          2 * β * ((α * β) * (M * (ω ⬝ᵥ ω))) * (γStar / M) := by field_simp [hM0]; ring
      rw [h1, hαβ, hsc']
    have hc0 : -2 * ((β • ω) ⬝ᵥ S.taskCorrVec) = -(2 * β * (ω ⬝ᵥ S.taskCorrVec)) := by
      simp [smul_dotProduct, smul_eq_mul]; ring
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hc0,
      show S.covX.trace + S.noiseStd ^ 2 = M from rfl, hc1, hc2]
    calc
      (-(2 * β * (ω ⬝ᵥ S.taskCorrVec))) • (S.covX * S.covX) +
          (2 * β * (ω ⬝ᵥ S.taskCorrVec)) • (S.covX * K * S.covX) +
          (2 * β * (ω ⬝ᵥ S.taskCorrVec) * (γStar / M)) • (S.covX * K * S.covX * S.covX)
          = (2 * β * (ω ⬝ᵥ S.taskCorrVec)) • (S.covX * (-1 + K * ((γStar / M) • S.covX + 1)) *
              S.covX) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.mul_assoc]
            module
      _ = 0 := by rw [hKA, neg_add_cancel, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
  have hgradW :
      wpgdRiskGradW S.covX S.taskCorrMat S.taskCorrVec S.noiseStd (α • K) (β • ω) = 0 := by
    rw [wpgdRiskGradW_def]
    have hcoeff : cStar * (M * T₁ + T₂) = (S.covX * S.covX * K).trace := by
      dsimp only [cStar]
      rw [wpgdScaleConst_def, hwr, hh2_eq, htr_id,
        show S.covX.trace + S.noiseStd ^ 2 = M from rfl]
      have hww0 : ω ⬝ᵥ ω ≠ 0 := hww.ne'
      field_simp [hM0, hww0, hM_T]; ring
    have h1 : -2 * (S.covX * S.covX * (α • K)).trace = -(2 * α * (cStar * (M * T₁ + T₂))) := by
      rw [hcoeff, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
    have h2 : 2 * M * (S.covX * (α • K)ᵀ * S.covX * (α • K)).trace * β =
        2 * α * cStar * M * T₁ := by
      simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul]; calc 2 * M * (α * (α * T₁)) * β = 2 * α * (α * β) * M * T₁ := by ring
        _ = 2 * α * cStar * M * T₁ := by rw [hαβ]
    have h3 : 2 * (S.covX * S.covX * (α • K)ᵀ * S.covX * (α • K)).trace * β =
        2 * α * cStar * T₂ := by
      simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul]; calc 2 * (α * (α * T₂)) * β = 2 * α * (α * β) * T₂ := by ring
        _ = 2 * α * cStar * T₂ := by rw [hαβ]
    have hBω' : T₂ • (S.taskCorrMat *ᵥ ω) + (M * T₁ + T₂) • ω = (M * T₁ + T₂) • S.taskCorrVec := by
      have hmul := congrArg ((M * T₁ + T₂) • ·) hBω
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, smul_add, smul_smul,
        show (M * T₁ + T₂) * h2Mat S.covX S.noiseStd γStar = T₂ from by
          rw [hh2_eq]; exact mul_div_cancel₀ _ hM_T] at hmul
      exact hmul
    simp only [smul_smul, Matrix.mulVec_smul, show S.covX.trace + S.noiseStd ^ 2 = M from rfl,
      h1, h2, h3]
    calc
      (-(2 * α * (cStar * (M * T₁ + T₂)))) • S.taskCorrVec + (2 * α * cStar * M * T₁) • ω +
          (2 * α * cStar * T₂) • ((1 + S.taskCorrMat) *ᵥ ω)
          = (2 * α * cStar) • ((-(M * T₁ + T₂)) • S.taskCorrVec +
              (T₂ • (S.taskCorrMat *ᵥ ω) + (M * T₁ + T₂) • ω)) := by
            simp only [Matrix.add_mulVec, Matrix.one_mulVec]; module
      _ = 0 := by rw [hBω', neg_smul, neg_add_cancel, smul_zero]
  exact (isWpgdStationary_iff_grad hS _ _).mpr ⟨hgradP, hgradW⟩

/-- Existence of a stationary fixed-point solution `(P*, ω*)` up to hyperbolic rescaling
`α * β = cStar` (`thm:station:wpgd`). -/
theorem thm_station_wpgd {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S) (hr : S.taskCorrVec ≠ 0) :
    ∃ γStar : ℝ, 1 ≤ γStar ∧
      h1Mat S.taskCorrMat S.taskCorrVec (h2Mat S.covX S.noiseStd γStar) + 1 = γStar ∧
      let PStar := wpgdPrecondOfGamma S γStar
      let ωStar := wpgdWeightOfGamma S γStar
      let cStar := wpgdScaleConst S ωStar
      0 < cStar ∧
      PStar = (CFC.sqrt S.covX)⁻¹ *
        ((γStar / (S.covX.trace + S.noiseStd ^ 2)) • 1 + S.covX⁻¹)⁻¹ *
        (CFC.sqrt S.covX)⁻¹ ∧
      ∀ α β : ℝ, α * β = cStar → IsWpgdStationary S (α • PStar) (β • ωStar) := by
  have : NeZero d := ⟨hS.correlatedTask.pos_d.ne'⟩
  let hCov := hS.covX_posDef.isHermitian
  let hR := hS.correlatedTask.taskCorrMat_posSemidef.isHermitian
  let a := (hR.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ S.taskCorrVec
  obtain ⟨_, ha_ne, _⟩ := hS.taskCorrVec_eigenvector_decomp hr
  obtain ⟨γStar, hγ1, hfix_eig, _, _⟩ := exists_fixedPoint_h1_comp_h2_bounds
    hR.eigenvalues a hCov.eigenvalues S.noiseStd
    hS.taskCorrMat_eigenvalues_nonneg ha_ne hS.covX_eigenvalues_pos
  have hγ0 := zero_le_one.trans hγ1
  have hh2_nn := (h2Mat_pos hS.covX_posDef hS.noiseStd_nonneg hγ0).le
  have hfix : h1Mat S.taskCorrMat S.taskCorrVec (h2Mat S.covX S.noiseStd γStar) + 1 = γStar := by
    rw [h1Mat_eq_h1_eigenvalues hS.correlatedTask.taskCorrMat_posSemidef S.taskCorrVec hh2_nn,
      h2Mat_eq_h2_eigenvalues hS.covX_posDef hS.noiseStd_nonneg hγ0]
    exact hfix_eig
  have hM_pos : 0 < S.covX.trace + S.noiseStd ^ 2 := by
    linarith [hS.covX_posDef.trace_pos, sq_nonneg S.noiseStd]
  refine ⟨γStar, hγ1, hfix, wpgdScaleConst_pos_of_gamma hS hr hγ0,
    pstar_cfcSqrt_eq hS.covX_posDef (div_nonneg hγ0 hM_pos.le), fun α β hαβ ↦
    stationary_of_fixedPoint hS hr hγ1 hfix hαβ⟩

/-- Exact characterization of stationary points `(P, ω)` with `P ≠ 0 ∧ ω ≠ 0`: they are
precisely the hyperbolic rescalings `(α • P(γ), β • ω(γ))` with `α * β = cStar(γ)` coming
from fixed points `γ ≥ 1`. -/
theorem isWpgdStationary_nonzero_iff {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S) (hr : S.taskCorrVec ≠ 0)
    (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    ((P ≠ 0 ∧ ω ≠ 0) ∧ IsWpgdStationary S P ω) ↔
      ∃ γ : ℝ, 1 ≤ γ ∧ h1Mat S.taskCorrMat S.taskCorrVec (h2Mat S.covX S.noiseStd γ) + 1 = γ ∧
        ∃ α β : ℝ, α * β = wpgdScaleConst S (wpgdWeightOfGamma S γ) ∧
          P = α • wpgdPrecondOfGamma S γ ∧ ω = β • wpgdWeightOfGamma S γ := by
  have : NeZero d := ⟨hS.correlatedTask.pos_d.ne'⟩
  have hM : 0 < S.covX.trace + S.noiseStd ^ 2 := by
    linarith [hS.covX_posDef.trace_pos, sq_nonneg S.noiseStd]
  constructor
  · rintro ⟨⟨hP, hω⟩, hstat⟩
    obtain ⟨hgradP, hgradW⟩ := (isWpgdStationary_iff_grad hS P ω).mp hstat
    let M := S.covX.trace + S.noiseStd ^ 2
    have hM0 : M ≠ 0 := hM.ne'
    let γ := (ω ⬝ᵥ (S.taskCorrMat *ᵥ ω)) / (ω ⬝ᵥ ω) + 1
    have hww := dotProduct_self_pos hω
    have hwRw : 0 ≤ ω ⬝ᵥ (S.taskCorrMat *ᵥ ω) := by
      simpa [star_trivial] using hS.correlatedTask.taskCorrMat_posSemidef.dotProduct_mulVec_nonneg ω
    have hγ1 : 1 ≤ γ := by linarith [div_nonneg hwRw hww.le]
    have hγ0 := zero_le_one.trans hγ1
    let _ := hS.covX_posDef.isUnit.invertible
    have hgradP' : S.covX * (-(ω ⬝ᵥ S.taskCorrVec) • 1 +
        (M * (ω ⬝ᵥ ω)) • (P * ((γ / M) • S.covX + 1))) * S.covX = 0 := by
      have hcoeff : ω ⬝ᵥ ω + ω ⬝ᵥ (S.taskCorrMat *ᵥ ω) = (M * (ω ⬝ᵥ ω)) * (γ / M) := by
        dsimp only [γ]; field_simp [hM0, hww.ne']; ring
      rw [wpgdRiskGradP_def] at hgradP
      have hsc := congrArg ((2⁻¹ : ℝ) • ·) hgradP
      have h0 : -(ω ⬝ᵥ S.taskCorrVec) • (S.covX * S.covX) +
          (M * (ω ⬝ᵥ ω)) • (S.covX * P * S.covX) +
          (M * (ω ⬝ᵥ ω) * (γ / M)) • (S.covX * P * S.covX * S.covX) = 0 := by
        rw [← hcoeff]
        simpa [M, smul_add, smul_smul, ← mul_assoc,
          inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)] using hsc
      calc
        S.covX * (-(ω ⬝ᵥ S.taskCorrVec) • 1 +
            (M * (ω ⬝ᵥ ω)) • (P * ((γ / M) • S.covX + 1))) * S.covX
            = -(ω ⬝ᵥ S.taskCorrVec) • (S.covX * S.covX) +
              (M * (ω ⬝ᵥ ω)) • (S.covX * P * S.covX) +
              (M * (ω ⬝ᵥ ω) * (γ / M)) • (S.covX * P * S.covX * S.covX) := by
                simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.mul_one, Matrix.mul_assoc]; module
        _ = 0 := h0
    have hP_eq_mid : -(ω ⬝ᵥ S.taskCorrVec) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (M * (ω ⬝ᵥ ω)) • (P * ((γ / M) • S.covX + 1)) = 0 :=
      hS.covX_posDef.isUnit.mul_right_cancel
        (hS.covX_posDef.isUnit.mul_left_cancel (by simpa [Matrix.mul_assoc] using hgradP'))
    let K := wpgdPrecondOfGamma S γ
    have hK_pos := wpgdPrecondOfGamma_posDef hS hγ0
    let _ := (Matrix.posDef_inv_iff.mp hK_pos).isUnit.invertible
    let α := wpgdScaleConst S ω
    have hP_eq : P = α • K := by
      have hmul : (M * (ω ⬝ᵥ ω)) • (P * ((γ / M) • S.covX + 1)) =
          (ω ⬝ᵥ S.taskCorrVec) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        rw [neg_smul, neg_add_eq_zero] at hP_eq_mid; exact hP_eq_mid.symm
      have hmul' : P * ((γ / M) • S.covX + 1) = α • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        have := congrArg ((M * (ω ⬝ᵥ ω))⁻¹ • ·) hmul
        rwa [smul_smul, inv_mul_cancel₀ (mul_pos hM hww).ne', one_smul, smul_smul,
          ← div_eq_inv_mul] at this
      have hAK : ((γ / M) • S.covX + 1) * K = 1 := Matrix.mul_inv_of_invertible _
      calc
        P = P * (((γ / M) • S.covX + 1) * K) := by rw [hAK, Matrix.mul_one]
        _ = α • K := by rw [← Matrix.mul_assoc, hmul', Matrix.smul_mul, Matrix.one_mul]
    have hα_ne : α ≠ 0 := fun h0 ↦ hP (by rw [h0, zero_smul] at hP_eq; exact hP_eq)
    obtain ⟨hT1, hT2, _, hh2_eq, _⟩ := wpgdPrecondOfGamma_traces hS hγ0
    let T₁ := (S.covX * Kᵀ * S.covX * K).trace; let T₂ := (S.covX * S.covX * Kᵀ * S.covX * K).trace
    change 0 < T₁ at hT1; change 0 < T₂ at hT2
    change h2Mat S.covX S.noiseStd γ = T₂ / (M * T₁ + T₂) at hh2_eq
    have hMT_pos : 0 < M * T₁ + T₂ := by positivity
    let β := (S.covX * S.covX * K).trace / (α * (M * T₁ + T₂))
    let _ := (wpgdWeightOfGamma_posDef_mat hS hγ0).isUnit.invertible
    have hgradW' : (h2Mat S.covX S.noiseStd γ • S.taskCorrMat + 1) *ᵥ ω = β • S.taskCorrVec := by
      rw [wpgdRiskGradW_def, hP_eq] at hgradW
      have hc0 : -2 * (S.covX * S.covX * (α • K)).trace =
          -(2 * α ^ 2 * (M * T₁ + T₂)) * β := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        dsimp only [β]; field_simp [hα_ne, hMT_pos.ne']
      have hc1 : 2 * M * (S.covX * (α • K)ᵀ * S.covX * (α • K)).trace +
          2 * (S.covX * S.covX * (α • K)ᵀ * S.covX * (α • K)).trace =
          2 * α ^ 2 * (M * T₁ + T₂) := by
        simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
          smul_eq_mul]
        change 2 * M * (α * (α * T₁)) + 2 * (α * (α * T₂)) = 2 * α ^ 2 * (M * T₁ + T₂)
        ring
      have hc2 : 2 * (S.covX * S.covX * (α • K)ᵀ * S.covX * (α • K)).trace =
          (2 * α ^ 2 * (M * T₁ + T₂)) * h2Mat S.covX S.noiseStd γ := by
        simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
          smul_eq_mul]
        change 2 * (α * (α * T₂)) = (2 * α ^ 2 * (M * T₁ + T₂)) * h2Mat S.covX S.noiseStd γ
        rw [hh2_eq]; field_simp [hMT_pos.ne']
      have hfactor : (2 * α ^ 2 * (M * T₁ + T₂)) •
          (-β • S.taskCorrVec + (ω + h2Mat S.covX S.noiseStd γ • (S.taskCorrMat *ᵥ ω))) = 0 := by
        calc
          (2 * α ^ 2 * (M * T₁ + T₂)) •
              (-β • S.taskCorrVec + (ω + h2Mat S.covX S.noiseStd γ • (S.taskCorrMat *ᵥ ω)))
              = (-(2 * α ^ 2 * (M * T₁ + T₂)) * β) • S.taskCorrVec +
                  (2 * α ^ 2 * (M * T₁ + T₂)) • ω +
                  ((2 * α ^ 2 * (M * T₁ + T₂)) * h2Mat S.covX S.noiseStd γ) •
                    (S.taskCorrMat *ᵥ ω) := by
                simp only [smul_add, smul_smul]; module
          _ = (-2 * (S.covX * S.covX * (α • K)).trace) • S.taskCorrVec +
                (2 * (S.covX.trace + S.noiseStd ^ 2) *
                  (S.covX * (α • K)ᵀ * S.covX * (α • K)).trace) • ω +
                (2 * (S.covX * S.covX * (α • K)ᵀ * S.covX * (α • K)).trace) •
                  ((1 + S.taskCorrMat) *ᵥ ω) := by
                rw [← hc0, ← hc2, ← hc1, show S.covX.trace + S.noiseStd ^ 2 = M from rfl,
                  Matrix.add_mulVec, Matrix.one_mulVec, smul_add]
                module
          _ = 0 := hgradW
      have hsum0 : -β • S.taskCorrVec +
          (ω + h2Mat S.covX S.noiseStd γ • (S.taskCorrMat *ᵥ ω)) = 0 := by
        have hnz : 2 * α ^ 2 * (M * T₁ + T₂) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hα_ne)) hMT_pos.ne'
        have := congrArg ((2 * α ^ 2 * (M * T₁ + T₂))⁻¹ • ·) hfactor
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul, smul_zero] at this
      rw [neg_smul, neg_add_eq_zero] at hsum0
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_comm]
      exact hsum0.symm
    let ωγ := wpgdWeightOfGamma S γ
    have hω_eq : ω = β • ωγ := by
      calc
        ω = (h2Mat S.covX S.noiseStd γ • S.taskCorrMat + 1)⁻¹ *ᵥ
            ((h2Mat S.covX S.noiseStd γ • S.taskCorrMat + 1) *ᵥ ω) := by
              rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, one_mulVec]
        _ = β • ωγ := by rw [hgradW', Matrix.mulVec_smul]; rfl
    have hβ_ne : β ≠ 0 := fun h0 ↦ hω (by rw [h0, zero_smul] at hω_eq; exact hω_eq)
    have hfix : h1Mat S.taskCorrMat S.taskCorrVec (h2Mat S.covX S.noiseStd γ) + 1 = γ := by
      rw [h1Mat_def]; dsimp only
      change (ωγ ⬝ᵥ (S.taskCorrMat *ᵥ ωγ)) / (ωγ ⬝ᵥ ωγ) + 1 = γ
      have hnum_eq : (ω ⬝ᵥ (S.taskCorrMat *ᵥ ω)) / (ω ⬝ᵥ ω) =
          (ωγ ⬝ᵥ (S.taskCorrMat *ᵥ ωγ)) / (ωγ ⬝ᵥ ωγ) := by
        rw [hω_eq]; simp only [dotProduct_smul, smul_dotProduct, Matrix.mulVec_smul, smul_eq_mul]
        rw [show β * (β * (ωγ ⬝ᵥ (S.taskCorrMat *ᵥ ωγ))) = β ^ 2 * (ωγ ⬝ᵥ (S.taskCorrMat *ᵥ ωγ))
            from by ring,
          show β * (β * (ωγ ⬝ᵥ ωγ)) = β ^ 2 * (ωγ ⬝ᵥ ωγ) from by ring,
          mul_div_mul_left _ _ (pow_ne_zero 2 hβ_ne)]
      rw [← hnum_eq]
    have hαβ : α * β = wpgdScaleConst S ωγ := by
      dsimp only [α]; rw [hω_eq, wpgdScaleConst_def, wpgdScaleConst_def]
      simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
      field_simp [hβ_ne, hM.ne']
    exact ⟨γ, hγ1, hfix, α, β, hαβ, hP_eq, hω_eq⟩
  · rintro ⟨γ, hγ1, hfix, α, β, hαβ, rfl, rfl⟩
    have hγ0 := zero_le_one.trans hγ1
    have hc_pos := wpgdScaleConst_pos_of_gamma hS hr hγ0
    have hα_ne : α ≠ 0 := fun h ↦ by rw [h, zero_mul] at hαβ; linarith
    have hβ_ne : β ≠ 0 := fun h ↦ by rw [h, mul_zero] at hαβ; linarith
    have hK_ne : wpgdPrecondOfGamma S γ ≠ 0 := fun h0 ↦ by
      have := (wpgdPrecondOfGamma_posDef hS hγ0).trace_pos; simp [h0] at this
    exact ⟨⟨smul_ne_zero hα_ne hK_ne, smul_ne_zero hβ_ne (wpgdWeightOfGamma_ne_zero hS hr hγ0)⟩,
      stationary_of_fixedPoint hS hr hγ1 hfix hαβ⟩

/-- Complete classification of all stationary points of `wpgdRisk S`, separating the two
degenerate zero-branch families `(P = 0, ω ⬝ᵥ r = 0)` and `(ω = 0, tr(Σ² P) = 0)` from the
nondegenerate fixed-point family. -/
theorem isWpgdStationary_classification {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S) (hr : S.taskCorrVec ≠ 0)
    (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    IsWpgdStationary S P ω ↔
      (P = 0 ∧ ω ⬝ᵥ S.taskCorrVec = 0) ∨
      (ω = 0 ∧ (S.covX * S.covX * P).trace = 0) ∨
      (∃ γ : ℝ, 1 ≤ γ ∧ h1Mat S.taskCorrMat S.taskCorrVec (h2Mat S.covX S.noiseStd γ) + 1 = γ ∧
        ∃ α β : ℝ, α * β = wpgdScaleConst S (wpgdWeightOfGamma S γ) ∧
          P = α • wpgdPrecondOfGamma S γ ∧ ω = β • wpgdWeightOfGamma S γ) := by
  have : NeZero d := ⟨hS.correlatedTask.pos_d.ne'⟩
  constructor
  · intro hstat
    by_cases hP : P = 0
    · refine Or.inl ⟨hP, ?_⟩
      obtain ⟨hgradP, _⟩ := (isWpgdStationary_iff_grad hS P ω).mp hstat
      rw [hP, wpgdRiskGradP_def] at hgradP
      simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero] at hgradP
      have htr := congrArg Matrix.trace hgradP
      simp only [Matrix.trace_smul, Matrix.trace_zero, smul_eq_mul] at htr
      have hcov2_pos : 0 < (S.covX * S.covX).trace := by
        simpa [Matrix.mul_one] using trace_covX_sq_mul_posDef_pos hS.covX_posDef Matrix.PosDef.one
      nlinarith [mul_eq_zero.mp htr]
    · by_cases hω : ω = 0
      · refine Or.inr (Or.inl ⟨hω, ?_⟩)
        obtain ⟨_, hgradW⟩ := (isWpgdStationary_iff_grad hS P ω).mp hstat
        rw [hω, wpgdRiskGradW_def] at hgradW
        simp only [Matrix.mulVec_zero, smul_zero, add_zero] at hgradW
        by_contra htr_ne
        have : S.taskCorrVec = 0 := by
          have := congrArg ((-2 * (S.covX * S.covX * P).trace)⁻¹ • ·) hgradW
          rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) htr_ne), one_smul,
            smul_zero] at this
        exact hr this
      · exact Or.inr (Or.inr ((isWpgdStationary_nonzero_iff hS hr P ω).mp ⟨⟨hP, hω⟩, hstat⟩))
  · rintro (⟨rfl, hwr⟩ | ⟨rfl, htr⟩ | hnz)
    · rw [isWpgdStationary_iff_grad hS]; simp [wpgdRiskGradP_def, wpgdRiskGradW_def, hwr]
    · rw [isWpgdStationary_iff_grad hS]; simp [wpgdRiskGradP_def, wpgdRiskGradW_def, htr]
    · exact ((isWpgdStationary_nonzero_iff hS hr P ω).mpr hnz).2

/-- Contraction mapping property for the basis-free composite fixed-point map
`γ ↦ h1Mat R r (h2Mat covX σ γ) + 1` on `[1, ∞)` (`thm:unique:wpgd` part T1). -/
theorem thm_unique_wpgd_contracting {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [NeZero d]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S) (hr : S.taskCorrVec ≠ 0)
    (hgap : specGap hS.covX_posDef.isHermitian.eigenvalues *
        nzSpecGap hS.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues <
      (S.noiseStd ^ 2 + S.covX.trace) +
        specMin hS.covX_posDef.isHermitian.eigenvalues) :
    ContractingWith
      ⟨(specGap hS.covX_posDef.isHermitian.eigenvalues *
          nzSpecGap hS.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues /
        ((S.noiseStd ^ 2 + S.covX.trace) +
          specMin hS.covX_posDef.isHermitian.eigenvalues)) ^ 2, sq_nonneg _⟩
      (fun γ : Set.Ici (1 : ℝ) ↦
        ⟨h1Mat S.taskCorrMat S.taskCorrVec (h2Mat S.covX S.noiseStd γ.1) + 1, by
          have hh2 := (h2Mat_pos hS.covX_posDef hS.noiseStd_nonneg (zero_le_one.trans γ.2)).le
          rw [h1Mat_eq_h1_eigenvalues hS.correlatedTask.taskCorrMat_posSemidef S.taskCorrVec hh2]
          exact le_add_of_nonneg_left (h1_nonneg _ _ hS.taskCorrMat_eigenvalues_nonneg _)⟩) := by
  let hCov := hS.covX_posDef.isHermitian
  let hR := hS.correlatedTask.taskCorrMat_posSemidef.isHermitian
  let a := (hR.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ S.taskCorrVec
  obtain ⟨_, ha_ne, ha_supp⟩ := hS.taskCorrVec_eigenvector_decomp hr
  have hgap' : specGap hCov.eigenvalues * nzSpecGap hR.eigenvalues <
      (S.noiseStd ^ 2 + ∑ i, hCov.eigenvalues i) + specMin hCov.eigenvalues := by
    rwa [hS.covX_trace_eq_sum_eigenvalues]
  have hc := contractingWith_h1_comp_h2 hR.eigenvalues a hCov.eigenvalues S.noiseStd
    hS.taskCorrMat_eigenvalues_nonneg ha_ne ha_supp hS.covX_eigenvalues_pos hgap'
  have hK_eq : (⟨(specGap hCov.eigenvalues * nzSpecGap hR.eigenvalues /
      ((S.noiseStd ^ 2 + ∑ i, hCov.eigenvalues i) + specMin hCov.eigenvalues)) ^ 2,
      sq_nonneg _⟩ : ℝ≥0) =
      ⟨(specGap hCov.eigenvalues * nzSpecGap hR.eigenvalues /
        ((S.noiseStd ^ 2 + S.covX.trace) + specMin hCov.eigenvalues)) ^ 2,
        sq_nonneg _⟩ := by ext; rw [hS.covX_trace_eq_sum_eigenvalues]
  have hfn : (fun γ : Set.Ici (1 : ℝ) ↦
      (⟨h1 hR.eigenvalues a (h2 hCov.eigenvalues S.noiseStd γ.1) + 1,
        one_le_h1_comp_h2_add_one hR.eigenvalues a hCov.eigenvalues S.noiseStd γ.1
          hS.taskCorrMat_eigenvalues_nonneg⟩ : Set.Ici (1 : ℝ))) =
      fun γ : Set.Ici (1 : ℝ) ↦
        ⟨h1Mat S.taskCorrMat S.taskCorrVec (h2Mat S.covX S.noiseStd γ.1) + 1, by
          have hh2 := (h2Mat_pos hS.covX_posDef hS.noiseStd_nonneg (zero_le_one.trans γ.2)).le
          rw [h1Mat_eq_h1_eigenvalues hS.correlatedTask.taskCorrMat_posSemidef S.taskCorrVec hh2]
          exact le_add_of_nonneg_left (h1_nonneg _ _ hS.taskCorrMat_eigenvalues_nonneg _)⟩ := by
    ext γ
    dsimp only
    have hγ0 := zero_le_one.trans γ.2
    have hh2 := (h2Mat_pos hS.covX_posDef hS.noiseStd_nonneg hγ0).le
    rw [h1Mat_eq_h1_eigenvalues hS.correlatedTask.taskCorrMat_posSemidef S.taskCorrVec hh2,
      h2Mat_eq_h2_eigenvalues hS.covX_posDef hS.noiseStd_nonneg hγ0]
  rw [← hK_eq, ← hfn]
  exact hc

/-- Global landscape uniqueness of WPGD (`thm:unique:wpgd`): under the spectral-gap inequality,
(T1) the fixed-point map is a contraction on `[1, ∞)` with a unique fixed point `γStar`, and
(T2) `(cStar • PStar, ωStar)` is a global minimizer, and every global minimizer is of the form
`(α • PStar, β • ωStar)` with `α * β = cStar`. -/
theorem thm_unique_wpgd {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [NeZero d]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S) (hr : S.taskCorrVec ≠ 0)
    (hgap : specGap hS.covX_posDef.isHermitian.eigenvalues *
        nzSpecGap hS.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues <
      (S.noiseStd ^ 2 + S.covX.trace) +
        specMin hS.covX_posDef.isHermitian.eigenvalues) :
    (∃! γStar : ℝ, 1 ≤ γStar ∧
      h1Mat S.taskCorrMat S.taskCorrVec (h2Mat S.covX S.noiseStd γStar) + 1 = γStar) ∧
    ContractingWith
      ⟨(specGap hS.covX_posDef.isHermitian.eigenvalues *
          nzSpecGap hS.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues /
        ((S.noiseStd ^ 2 + S.covX.trace) +
          specMin hS.covX_posDef.isHermitian.eigenvalues)) ^ 2, sq_nonneg _⟩
      (fun γ : Set.Ici (1 : ℝ) ↦
        ⟨h1Mat S.taskCorrMat S.taskCorrVec (h2Mat S.covX S.noiseStd γ.1) + 1, by
          have hh2 := (h2Mat_pos hS.covX_posDef hS.noiseStd_nonneg (zero_le_one.trans γ.2)).le
          rw [h1Mat_eq_h1_eigenvalues hS.correlatedTask.taskCorrMat_posSemidef S.taskCorrVec hh2]
          exact le_add_of_nonneg_left (h1_nonneg _ _ hS.taskCorrMat_eigenvalues_nonneg _)⟩) ∧
    (∀ γStar : ℝ, 1 ≤ γStar →
      h1Mat S.taskCorrMat S.taskCorrVec (h2Mat S.covX S.noiseStd γStar) + 1 = γStar →
      let PStar := wpgdPrecondOfGamma S γStar
      let ωStar := wpgdWeightOfGamma S γStar
      let cStar := wpgdScaleConst S ωStar
      0 < cStar ∧ IsWpgdGlobalMin S (cStar • PStar) ωStar ∧
      (∀ P ω, IsWpgdGlobalMin S P ω ↔
        ∃ α β : ℝ, α * β = cStar ∧ P = α • PStar ∧ ω = β • ωStar)) := by
  let hCov := hS.covX_posDef.isHermitian
  let hR := hS.correlatedTask.taskCorrMat_posSemidef.isHermitian
  let a := (hR.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ S.taskCorrVec
  obtain ⟨_, ha_ne, ha_supp⟩ := hS.taskCorrVec_eigenvector_decomp hr
  have hgap' : specGap hCov.eigenvalues * nzSpecGap hR.eigenvalues <
      (S.noiseStd ^ 2 + ∑ i, hCov.eigenvalues i) + specMin hCov.eigenvalues := by
    rwa [hS.covX_trace_eq_sum_eigenvalues]
  have huniq_eig := existsUnique_fixedPoint_h1_comp_h2 hR.eigenvalues a hCov.eigenvalues S.noiseStd
    hS.taskCorrMat_eigenvalues_nonneg ha_ne ha_supp hS.covX_eigenvalues_pos hgap'
  have huniq : ∃! γStar : ℝ, 1 ≤ γStar ∧
      h1Mat S.taskCorrMat S.taskCorrVec (h2Mat S.covX S.noiseStd γStar) + 1 = γStar := by
    refine huniq_eig.imp fun γ ⟨hmain, hother⟩ ↦ ⟨?_, fun y ⟨hy1, hyfix⟩ ↦ hother y ⟨hy1, ?_⟩⟩
    · refine ⟨hmain.1, ?_⟩
      have hγ0 := zero_le_one.trans hmain.1
      have hh2 := (h2Mat_pos hS.covX_posDef hS.noiseStd_nonneg hγ0).le
      rw [h1Mat_eq_h1_eigenvalues hS.correlatedTask.taskCorrMat_posSemidef S.taskCorrVec hh2,
        h2Mat_eq_h2_eigenvalues hS.covX_posDef hS.noiseStd_nonneg hγ0]
      exact hmain.2
    · have hγ0 := zero_le_one.trans hy1
      have hh2 := (h2Mat_pos hS.covX_posDef hS.noiseStd_nonneg hγ0).le
      rwa [h1Mat_eq_h1_eigenvalues hS.correlatedTask.taskCorrMat_posSemidef S.taskCorrVec hh2,
        h2Mat_eq_h2_eigenvalues hS.covX_posDef hS.noiseStd_nonneg hγ0] at hyfix
  refine ⟨huniq, thm_unique_wpgd_contracting hS hr hgap, ?_⟩
  intro γStar hγ1 hfix
  let PStar := wpgdPrecondOfGamma S γStar; let ωStar := wpgdWeightOfGamma S γStar
  let cStar := wpgdScaleConst S ωStar
  have hγ0 := zero_le_one.trans hγ1
  have hc_pos := wpgdScaleConst_pos_of_gamma hS hr hγ0
  have hω_ne := wpgdWeightOfGamma_ne_zero hS hr hγ0
  have hlt_M : wpgdRisk S (cStar • PStar) ωStar < S.covX.trace + S.noiseStd ^ 2 := by
    rw [wpgdRisk_eq_wpgdRiskPoly hS]
    let M := S.covX.trace + S.noiseStd ^ 2
    let Rω := (M * (ωStar ⬝ᵥ ωStar)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
      (ωStar ⬝ᵥ ωStar + ωStar ⬝ᵥ (S.taskCorrMat *ᵥ ωStar)) • S.covX
    have hγ_eq : (ωStar ⬝ᵥ (S.taskCorrMat *ᵥ ωStar)) / (ωStar ⬝ᵥ ωStar) + 1 = γStar := hfix
    have hww := dotProduct_self_pos hω_ne
    have hww' : ωStar ⬝ᵥ ωStar ≠ 0 := hww.ne'
    have hM : 0 < M := by linarith [hS.covX_posDef.trace_pos, sq_nonneg S.noiseStd]
    have hM0 : M ≠ 0 := hM.ne'
    have hRω_eq : Rω = (M * (ωStar ⬝ᵥ ωStar)) • ((γStar / M) • S.covX + 1) := by
      have hcoef : ωStar ⬝ᵥ ωStar + ωStar ⬝ᵥ (S.taskCorrMat *ᵥ ωStar) =
          (M * (ωStar ⬝ᵥ ωStar)) * (γStar / M) := by
        rw [← hγ_eq]; field_simp [hM0, hww']; ring
      dsimp only [Rω]; rw [hcoef, smul_add, smul_smul, add_comm]
    have hRω_inv : Rω⁻¹ = (M * (ωStar ⬝ᵥ ωStar))⁻¹ • PStar := by
      rw [hRω_eq]; apply Matrix.inv_eq_right_inv
      let _ := (Matrix.posDef_inv_iff.mp (wpgdPrecondOfGamma_posDef hS hγ0)).isUnit.invertible
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (mul_pos hM hww).ne',
        one_smul]
      exact Matrix.mul_inv_of_invertible _
    have hP_eq : cStar • PStar = (ωStar ⬝ᵥ S.taskCorrVec) • Rω⁻¹ := by
      rw [hRω_inv, smul_smul, ← div_eq_mul_inv]; rfl
    rw [hP_eq, wpgdRiskPoly_optP_val S.taskCorrVec hS.covX_posDef
      hS.correlatedTask.taskCorrMat_posSemidef hω_ne (σ := S.noiseStd)]
    have hwr_pos : 0 < ωStar ⬝ᵥ S.taskCorrVec := by
      simpa [star_trivial, ωStar, wpgdWeightOfGamma_def, dotProduct_comm] using
        (wpgdWeightOfGamma_posDef_mat hS hγ0).inv.dotProduct_mulVec_pos hr
    have htr_pos := trace_covX_sq_mul_posDef_pos hS.covX_posDef
      (posDef_R_omega hS.covX_posDef hS.correlatedTask.taskCorrMat_posSemidef hω_ne
        (σ := S.noiseStd)).inv
    linarith [mul_pos (sq_pos_of_pos hwr_pos) htr_pos]
  obtain ⟨P₀, ω₀, hmin₀⟩ := exists_isWpgdGlobalMin hS
  have hmin_form : ∀ P ω, IsWpgdGlobalMin S P ω →
      ∃ α β : ℝ, α * β = cStar ∧ P = α • PStar ∧ ω = β • ωStar := by
    intro P ω hmin
    have hlt : wpgdRisk S P ω < S.covX.trace + S.noiseStd ^ 2 :=
      (hmin (cStar • PStar) ωStar).trans_lt hlt_M
    have hP_ne : P ≠ 0 := fun h0 ↦
      lt_irrefl _ (by rwa [h0, wpgdRisk_eq_wpgdRiskPoly hS, wpgdRiskPoly_zero_left] at hlt)
    have hω_ne' : ω ≠ 0 := fun h0 ↦
      lt_irrefl _ (by rwa [h0, wpgdRisk_eq_wpgdRiskPoly hS, wpgdRiskPoly_zero_right] at hlt)
    obtain ⟨γ, hγ1', hfix', α, β, hαβ, hP_eq, hω_eq⟩ :=
      (isWpgdStationary_nonzero_iff hS hr P ω).mp ⟨⟨hP_ne, hω_ne'⟩, hmin.isWpgdStationary hS⟩
    have hγ_eq : γ = γStar := huniq.unique ⟨hγ1', hfix'⟩ ⟨hγ1, hfix⟩
    subst hγ_eq; exact ⟨α, β, hαβ, hP_eq, hω_eq⟩
  obtain ⟨α₀, β₀, hαβ₀, hP₀, hω₀⟩ := hmin_form P₀ ω₀ hmin₀
  have hrisk_eq : ∀ α β : ℝ, α * β = cStar →
      wpgdRisk S (α • PStar) (β • ωStar) = wpgdRisk S P₀ ω₀ := fun α β hαβ ↦ by
    rw [hP₀, hω₀, wpgdRisk_eq_wpgdRiskPoly hS, wpgdRisk_eq_wpgdRiskPoly hS,
      wpgdRiskPoly_smul_pair, wpgdRiskPoly_smul_pair, hαβ, hαβ₀]
  refine ⟨hc_pos, fun P' ω' ↦ ?_, fun P ω ↦ ⟨hmin_form P ω, fun ⟨α, β, hαβ, hP, hω⟩ P' ω' ↦ by
      rw [hP, hω, hrisk_eq α β hαβ]; exact hmin₀ P' ω'⟩⟩
  have h1 : wpgdRisk S (cStar • PStar) ωStar = wpgdRisk S P₀ ω₀ := by
    simpa using hrisk_eq cStar 1 (mul_one cStar)
  rw [h1]; exact hmin₀ P' ω'

/-- `spectrum`-based version of `thm_unique_wpgd` avoiding explicit eigenvalue indexing and
`[NeZero d]`. -/
theorem thm_unique_wpgd_spectrum {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S) (hr : S.taskCorrVec ≠ 0)
    (hgap : (sSup (spectrum ℝ S.covX) - sInf (spectrum ℝ S.covX)) *
        (sSup (spectrum ℝ S.taskCorrMat \ {0}) - sInf (spectrum ℝ S.taskCorrMat \ {0})) <
      (S.noiseStd ^ 2 + S.covX.trace) + sInf (spectrum ℝ S.covX)) :
    (∃! γStar : ℝ, 1 ≤ γStar ∧
      h1Mat S.taskCorrMat S.taskCorrVec (h2Mat S.covX S.noiseStd γStar) + 1 = γStar) ∧
    (∀ γStar : ℝ, 1 ≤ γStar →
      h1Mat S.taskCorrMat S.taskCorrVec (h2Mat S.covX S.noiseStd γStar) + 1 = γStar →
      let PStar := wpgdPrecondOfGamma S γStar
      let ωStar := wpgdWeightOfGamma S γStar
      let cStar := wpgdScaleConst S ωStar
      0 < cStar ∧ IsWpgdGlobalMin S (cStar • PStar) ωStar ∧
      (∀ P ω, IsWpgdGlobalMin S P ω ↔
        ∃ α β : ℝ, α * β = cStar ∧ P = α • PStar ∧ ω = β • ωStar)) := by
  have : NeZero d := ⟨hS.correlatedTask.pos_d.ne'⟩
  have hgap' : specGap hS.covX_posDef.isHermitian.eigenvalues *
      nzSpecGap hS.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues <
      (S.noiseStd ^ 2 + S.covX.trace) + specMin hS.covX_posDef.isHermitian.eigenvalues := by
    rw [specGap_eigenvalues_eq_spectrum, nzSpecGap_eigenvalues_eq_spectrum,
      specMin_eigenvalues_eq_sInf_spectrum]
    exact hgap
  obtain ⟨h1, _, h3⟩ := thm_unique_wpgd hS hr hgap'
  exact ⟨h1, h3⟩

/-- Isotropic specialization (`covX = 1`, `coroll:unique`): computes `h2Mat`, global optimality of
`(1, ωId)`, the closed-form optimal risk `wpgdOptRisk S`, and (when `taskCorrVec ≠ 0`) vanishing
spectral gap and uniqueness up to `α * β = 1`. -/
theorem coroll_unique {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S)
    (hcov : S.covX = (1 : Matrix (Fin d) (Fin d) ℝ)) :
    let ωId := (S.taskCorrMat + (d + S.noiseStd ^ 2 + 1) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
      S.taskCorrVec
    (∀ γ : ℝ, 0 ≤ γ → h2Mat S.covX S.noiseStd γ = (d + S.noiseStd ^ 2 + 1)⁻¹) ∧
    IsWpgdGlobalMin S 1 ωId ∧
    wpgdOptRisk S = d + S.noiseStd ^ 2 - d * (S.taskCorrVec ⬝ᵥ ωId) ∧
    (S.taskCorrVec ≠ 0 →
      (∃ _ : NeZero d, specGap hS.covX_posDef.isHermitian.eigenvalues = 0) ∧
      (∀ P ω, IsWpgdGlobalMin S P ω ↔
        ∃ α β : ℝ, α * β = 1 ∧ P = α • (1 : Matrix (Fin d) (Fin d) ℝ) ∧ ω = β • ωId)) := by
  have hnd : NeZero d := ⟨hS.correlatedTask.pos_d.ne'⟩
  let A : Matrix (Fin n) (Fin n) ℝ :=
    S.taskCorrMat + (d + S.noiseStd ^ 2 + 1) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let ωId : Fin n → ℝ := A⁻¹ *ᵥ S.taskCorrVec
  have hA_pos : A.PosDef := Matrix.PosDef.posSemidef_add hS.correlatedTask.taskCorrMat_posSemidef
    (Matrix.PosDef.one.smul (by have : (0 : ℝ) < d := Nat.cast_pos.mpr hS.correlatedTask.pos_d
                                linarith [sq_nonneg S.noiseStd]))
  let _ := hA_pos.isUnit.invertible
  have hAω : A *ᵥ ωId = S.taskCorrVec := by
    rw [show ωId = A⁻¹ *ᵥ S.taskCorrVec from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_inv_of_invertible, one_mulVec]
  have hh2 : ∀ γ : ℝ, 0 ≤ γ → h2Mat S.covX S.noiseStd γ = (d + S.noiseStd ^ 2 + 1)⁻¹ :=
    fun γ hγ ↦ by rw [hcov]; exact h2Mat_one hS.noiseStd_nonneg hγ
  have hval_id : wpgdRisk S 1 ωId = d + S.noiseStd ^ 2 - d * (S.taskCorrVec ⬝ᵥ ωId) := by
    rw [wpgdRisk_eq_wpgdRiskPoly hS, wpgdRiskPoly_def, hcov]
    simp only [Matrix.trace_one, Fintype.card_fin, Matrix.one_mul, Matrix.transpose_one]
    have hA_quad : (d + S.noiseStd ^ 2 + 1) * (ωId ⬝ᵥ ωId) + ωId ⬝ᵥ (S.taskCorrMat *ᵥ ωId) =
        S.taskCorrVec ⬝ᵥ ωId := by
      calc
        (d + S.noiseStd ^ 2 + 1) * (ωId ⬝ᵥ ωId) + ωId ⬝ᵥ (S.taskCorrMat *ᵥ ωId)
            = ωId ⬝ᵥ (A *ᵥ ωId) := by
              simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
        _ = S.taskCorrVec ⬝ᵥ ωId := by rw [hAω, dotProduct_comm]
    calc
      ↑d + S.noiseStd ^ 2 - 2 * ↑d * (ωId ⬝ᵥ S.taskCorrVec) +
          (↑d + S.noiseStd ^ 2) * (ωId ⬝ᵥ ωId) * ↑d +
          (ωId ⬝ᵥ ωId + ωId ⬝ᵥ (S.taskCorrMat *ᵥ ωId)) * ↑d
          = ↑d + S.noiseStd ^ 2 - 2 * ↑d * (S.taskCorrVec ⬝ᵥ ωId) +
            ↑d * ((↑d + S.noiseStd ^ 2 + 1) * (ωId ⬝ᵥ ωId) + ωId ⬝ᵥ (S.taskCorrMat *ᵥ ωId)) := by
              rw [dotProduct_comm ωId S.taskCorrVec]; ring
      _ = ↑d + S.noiseStd ^ 2 - ↑d * (S.taskCorrVec ⬝ᵥ ωId) := by rw [hA_quad]; ring
  have hmin_id : IsWpgdGlobalMin S 1 ωId := by
    intro P' ω'
    rw [hval_id, wpgdRisk_eq_wpgdRiskPoly hS, hcov]
    by_cases hω' : ω' = 0
    · subst hω'; rw [wpgdRiskPoly_zero_right, Matrix.trace_one, Fintype.card_fin]
      have hquad_nn : 0 ≤ S.taskCorrVec ⬝ᵥ ωId := by
        simpa [star_trivial, ωId] using hA_pos.inv.posSemidef.dotProduct_mulVec_nonneg S.taskCorrVec
      linarith [mul_nonneg (Nat.cast_nonneg d) hquad_nn]
    · have hle := (wpgdRiskPoly_optP_identity S.taskCorrVec S.noiseStd
        hS.correlatedTask.taskCorrMat_posSemidef P' hω').2
      set denom := (d + S.noiseStd ^ 2 + 1) * (ω' ⬝ᵥ ω') + ω' ⬝ᵥ (S.taskCorrMat *ᵥ ω')
      have hdenom_eq : denom = ω' ⬝ᵥ (A *ᵥ ω') := by
        simp only [denom, A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      have hdenom_pos : 0 < denom := by
        rw [hdenom_eq]; simpa [star_trivial] using hA_pos.dotProduct_mulVec_pos hω'
      have hcs : (ω' ⬝ᵥ S.taskCorrVec) ^ 2 ≤ denom * (S.taskCorrVec ⬝ᵥ ωId) := by
        have hwr_eq : ω' ⬝ᵥ S.taskCorrVec = ω' ⬝ᵥ (A *ᵥ ωId) := by rw [hAω]
        have hrw_eq : S.taskCorrVec ⬝ᵥ ωId = ωId ⬝ᵥ (A *ᵥ ωId) := by rw [hAω, dotProduct_comm]
        rw [hwr_eq, hrw_eq, hdenom_eq]
        by_cases hωId : ωId = 0
        · simp [hωId]
        · have hb : 0 < ωId ⬝ᵥ (A *ᵥ ωId) := by
            simpa [star_trivial] using hA_pos.dotProduct_mulVec_pos hωId
          let t := (ω' ⬝ᵥ (A *ᵥ ωId)) / (ωId ⬝ᵥ (A *ᵥ ωId))
          have hnn : 0 ≤ (ω' - t • ωId) ⬝ᵥ (A *ᵥ (ω' - t • ωId)) := by
            simpa [star_trivial] using hA_pos.posSemidef.dotProduct_mulVec_nonneg (ω' - t • ωId)
          have hsym : ωId ⬝ᵥ (A *ᵥ ω') = ω' ⬝ᵥ (A *ᵥ ωId) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose A ωId,
              hA_pos.isHermitian.isSymm.eq, dotProduct_comm]
          have hexp : (ω' - t • ωId) ⬝ᵥ (A *ᵥ (ω' - t • ωId)) =
              ω' ⬝ᵥ (A *ᵥ ω') - (ω' ⬝ᵥ (A *ᵥ ωId)) ^ 2 / (ωId ⬝ᵥ (A *ᵥ ωId)) := by
            simp only [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, smul_dotProduct,
              Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hsym]
            dsimp only [t]; field_simp [hb.ne']; ring
          rw [hexp, sub_nonneg, div_le_iff₀ hb] at hnn
          exact hnn
      have hdiv : (ω' ⬝ᵥ S.taskCorrVec) ^ 2 / denom ≤ S.taskCorrVec ⬝ᵥ ωId :=
        (div_le_iff₀ hdenom_pos).mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg d)
      rw [← mul_div_assoc] at hmul; linarith
  refine ⟨hh2, hmin_id, by rw [wpgdOptRisk_eq_of_isWpgdGlobalMin hmin_id, hval_id], fun hr ↦ ?_⟩
  have hdiag : S.covX = 1 * diagonal (fun _ : Fin d ↦ (1 : ℝ)) * 1ᵀ := by rw [hcov]; simp
  have hgap0 : specGap hS.covX_posDef.isHermitian.eigenvalues = 0 := by
    rw [specGap_eq_of_orth_diag hS.covX_posDef.isHermitian (by simp) hdiag, specGap_const]
  refine ⟨⟨hnd, hgap0⟩, ?_⟩
  have hgap_cond : specGap hS.covX_posDef.isHermitian.eigenvalues *
      nzSpecGap hS.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues <
      (S.noiseStd ^ 2 + S.covX.trace) + specMin hS.covX_posDef.isHermitian.eigenvalues := by
    rw [hgap0, zero_mul]
    linarith [hS.covX_posDef.trace_pos, sq_nonneg S.noiseStd, specMin_pos hS.covX_eigenvalues_pos]
  obtain ⟨⟨γStar, ⟨hγ1, hfix⟩, _⟩, _, hT2⟩ := thm_unique_wpgd hS hr hgap_cond
  obtain ⟨hc_pos', _, hiff_star⟩ := hT2 γStar hγ1 hfix
  obtain ⟨α₁, β₁, hαβ₁, hP₁, hω₁⟩ := (hiff_star 1 ωId).mp hmin_id
  have hα₁_ne : α₁ ≠ 0 := fun h ↦ by
    rw [h] at hP₁; simp [zero_smul] at hP₁
  have hβ₁_ne : β₁ ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hαβ₁; linarith
  have hω₁' : (S.taskCorrMat + (↑d + S.noiseStd ^ 2 + 1) •
      (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ S.taskCorrVec = β₁ • wpgdWeightOfGamma S γStar := hω₁
  intro P ω
  rw [hiff_star P ω]
  constructor
  · rintro ⟨α, β, hαβ, rfl, rfl⟩
    refine ⟨α / α₁, β / β₁, ?_, ?_, ?_⟩
    · field_simp [hα₁_ne, hβ₁_ne]; rw [hαβ, hαβ₁]
    · conv_rhs => rw [hP₁, smul_smul, div_mul_cancel₀ _ hα₁_ne]
    · conv_rhs => rw [hω₁', smul_smul, div_mul_cancel₀ _ hβ₁_ne]
  · rintro ⟨α, β, hαβ, rfl, rfl⟩
    refine ⟨α * α₁, β * β₁, ?_, ?_, ?_⟩
    · calc α * α₁ * (β * β₁) = (α * β) * (α₁ * β₁) := by ring
        _ = wpgdScaleConst S (wpgdWeightOfGamma S γStar) := by rw [hαβ, hαβ₁, one_mul]
    · rw [hP₁, smul_smul]
    · rw [hω₁', smul_smul]

end MainLandscapeTheorems

end Papers.arxiv_2504_04308
