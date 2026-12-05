module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diyou Liu, Mohammad Khosravi,
   "Probabilistic Formulations for System Identification of Linear Dynamics with Bilinear
   Observation Models", arXiv:2502.15667 (v1), https://arxiv.org/abs/2502.15667. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Invex
public import Papers.arxiv_2502_15667.EMObjective
public import Papers.arxiv_2502_15667.LikelihoodDerivatives

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Closed-Form M-Step Updates and Surrogate Derivatives (`arXiv:2502.15667v1`)

Section 5.2 closed-form M-step updates, covariance symmetry, Proposition 5 one-step feasibility,
and Appendix D Fréchet and partial derivatives of the EM surrogate $J_k$ for Diyou Liu and
Mohammad Khosravi (`arXiv:2502.15667v1`), proved under standard Lean axioms.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2502_15667

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix Kronecker Matrix.Norms.Elementwise RealInnerProductSpace

/-! ### 1. Closed-Form M-Step Updates, Symmetry, and Proposition 5 One-Step Feasibility -/

section MStepUpdates

private def matTransposeCLE (α : Type*) : Matrix α α ℝ ≃L[ℝ] Matrix α α ℝ where
  toFun := Matrix.transpose; invFun := Matrix.transpose
  map_add' := Matrix.transpose_add; map_smul' := Matrix.transpose_smul
  left_inv := Matrix.transpose_transpose; right_inv := Matrix.transpose_transpose
  continuous_toFun := continuous_matrix fun i j ↦ continuous_id.matrix_elem j i
  continuous_invFun := continuous_matrix fun i j ↦ continuous_id.matrix_elem j i

private lemma integral_transpose_of_symm {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    {μ : Measure Ω} {F : Ω → Matrix α α ℝ} (hsym : ∀ ω, (F ω)ᵀ = F ω) :
    (∫ ω, F ω ∂μ)ᵀ = ∫ ω, F ω ∂μ := by
  calc (∫ ω, F ω ∂μ)ᵀ = matTransposeCLE α (∫ ω, F ω ∂μ) := rfl
    _ = ∫ ω, matTransposeCLE α (F ω) ∂μ := ((matTransposeCLE α).integral_comp_comm F).symm
    _ = ∫ ω, F ω ∂μ := by simp_rw [show ∀ ω, matTransposeCLE α (F ω) = F ω from hsym]

/-- A real square matrix satisfying `Mᵀ = M` belongs to `selfAdjoint (Matrix α α ℝ)`. -/
theorem isSelfAdjoint_of_transpose_eq {α : Type*} {M : Matrix α α ℝ} (h : Mᵀ = M) :
    IsSelfAdjoint M := by
  rw [← Matrix.isHermitian_iff_isSelfAdjoint, Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial]; exact h

private lemma selfAdjoint_smul_one_fin {m : ℕ} (c : ℝ) :
    IsSelfAdjoint (c • (1 : Matrix (Fin m) (Fin m) ℝ)) :=
  isSelfAdjoint_of_transpose_eq (by rw [Matrix.transpose_smul, Matrix.transpose_one])

@[simp, grind =] theorem emOutputMoment_transpose {ny : Type*} {nD : ℕ} (y : Fin nD → ny → ℝ) :
    (emOutputMoment y)ᵀ = emOutputMoment y := by
  rw [emOutputMoment_def, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ext _ _; simp [Matrix.vecMulVec_apply, mul_comm]

section CovSymmetry
variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]

private lemma kalmanMeasUpdateCov_transpose {H : Matrix ny nx ℝ} {R : Matrix ny ny ℝ}
    {P : Matrix nx nx ℝ} (hR : Rᵀ = R) (hP : Pᵀ = P) :
    (ProbabilityTheory.kalmanMeasUpdateCov H R P)ᵀ =
      ProbabilityTheory.kalmanMeasUpdateCov H R P := by
  have hS : (H * P * Hᵀ + R)ᵀ = H * P * Hᵀ + R := by simp [hP, hR, Matrix.mul_assoc]
  rw [ProbabilityTheory.kalmanMeasUpdateCov_def, ProbabilityTheory.kalmanFilterGain_def,
    Matrix.sub_mul, Matrix.one_mul, Matrix.transpose_sub, hP, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hS, hP]
  simp only [Matrix.mul_assoc]

@[simp, grind =] theorem kfPredCov_transpose {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (k : ℕ) : (kfPredCov θ u k)ᵀ = kfPredCov θ u k := by
  induction k with
  | zero => rw [kfPredCov_zero, θ.covX0_transpose]
  | succ k ih =>
    by_cases hk : k < nD
    · let t : Fin nD := ⟨k, hk⟩
      rw [show kfPredCov θ u (k + 1) = kfPredCov θ u (t.1 + 1) from rfl, kfPredCov_succ,
        Matrix.transpose_add, θ.covW_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, kfFiltCov_def,
        kalmanMeasUpdateCov_transpose θ.covV_transpose ih, ← kfFiltCov_def, Matrix.mul_assoc]
    · have hk_eq : kfPredCov θ u (k + 1) = kfPredCov θ u k := dite_eq_right fun h ↦ absurd h hk
      rw [hk_eq, ih]

@[simp, grind =] theorem kfFiltCov_transpose {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (t : Fin nD) : (kfFiltCov θ u t)ᵀ = kfFiltCov θ u t :=
  kalmanMeasUpdateCov_transpose θ.covV_transpose (kfPredCov_transpose θ u t.1)

@[simp, grind =] theorem rtsCov_transpose {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (s : Fin (nD + 1)) : (rtsCov θ u s)ᵀ = rtsCov θ u s := by
  induction s using Fin.reverseInduction with
  | last => rw [rtsCov_last, kfPredCov_transpose]
  | cast _ ih =>
    rw [rtsCov_castSucc, Matrix.transpose_add, kfFiltCov_transpose, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sub, ih,
      kfPredCov_transpose, Matrix.mul_assoc]

@[simp, grind =] theorem posteriorPhi_transpose {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) : (posteriorPhi θ u y)ᵀ = posteriorPhi θ u y := by
  rw [posteriorPhi_def]; refine integral_transpose_of_symm fun _ ↦ ?_
  ext _ _; simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]

@[simp, grind =] theorem posteriorPsi_transpose {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) : (posteriorPsi θ u y)ᵀ = posteriorPsi θ u y := by
  rw [posteriorPsi_def]; refine integral_transpose_of_symm fun _ ↦ ?_
  ext _ _; simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]

@[simp, grind =] theorem emNextStateMoment_transpose {nD : ℕ} (θhat : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    (emNextStateMoment θhat u y)ᵀ = emNextStateMoment θhat u y := by
  rw [emNextStateMoment_def, Matrix.transpose_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Matrix.transpose_add, rtsCov_transpose]; congr 1
  ext _ _; simp [Matrix.vecMulVec_apply, mul_comm]

/-- Closed-form M-step initial-state mean update $\hat{x}_{0\mid n_D}$. -/
def emUpdateMeanX0 {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : nx → ℝ := rtsMean θhat u y 0
/-- Closed-form M-step initial-state covariance update $P_{0\mid n_D}$. -/
def emUpdateCovX0 {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (_y : Fin nD → ny → ℝ) : Matrix nx nx ℝ := rtsCov θhat u 0

theorem emUpdateMeanX0_def {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : emUpdateMeanX0 θhat u y = rtsMean θhat u y 0 := rfl
theorem emUpdateCovX0_def {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : emUpdateCovX0 θhat u y = rtsCov θhat u 0 := rfl
@[simp, grind =] theorem emUpdateCovX0_transpose {nD : ℕ} (θhat : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    (emUpdateCovX0 θhat u y)ᵀ = emUpdateCovX0 θhat u y := rtsCov_transpose θhat u 0

/-- Exact identity $\hat{S}_{x_0,k+1} = F_k(\hat{\mu}_{x_0,k+1})$ for $\hat{\theta} \in \Theta$.
-/
theorem emUpdateCovX0_eq_emFk {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    emUpdateCovX0 θhat u y = emFk θhat u y (emUpdateMeanX0 θhat u y) := by
  rw [emUpdateCovX0_def, emUpdateMeanX0_def, emFk_eq_rtsCov_add hθhat u y, sub_self]; ext; simp

section DecidableNuDefs
variable [DecidableEq nu]

/-- Closed-form M-step dynamics matrix update $\hat{M}_{k+1} = \mathrm{emCrossM} \cdot \Phi^{-1}$.
-/
def emUpdateM {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    Matrix nx (nx ⊕ nu) ℝ := emCrossM θhat u y * (posteriorPhi θhat u y)⁻¹
/-- Closed-form M-step observation matrix update $\hat{N}_{k+1} = \Pi^\top \Psi^{-1}$. -/
def emUpdateN {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    Matrix ny ((nx ⊕ (nu × nx)) ⊕ nu) ℝ := emCrossN θhat u y * (posteriorPsi θhat u y)⁻¹
/-- Closed-form M-step process-noise covariance update $\hat{S}_{w,k+1}$. -/
def emUpdateCovW {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : Matrix nx nx ℝ :=
  (1 / (nD : ℝ)) • (emNextStateMoment θhat u y -
    emCrossM θhat u y * (posteriorPhi θhat u y)⁻¹ * (emCrossM θhat u y)ᵀ)
/-- Closed-form M-step measurement-noise covariance update $\hat{S}_{v,k+1}$. -/
def emUpdateCovV {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : Matrix ny ny ℝ :=
  (1 / (nD : ℝ)) • (emOutputMoment y -
    emCrossN θhat u y * (posteriorPsi θhat u y)⁻¹ * (emCrossN θhat u y)ᵀ)

theorem emUpdateM_def {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : emUpdateM θhat u y = emCrossM θhat u y * (posteriorPhi θhat u y)⁻¹ :=
  rfl
theorem emUpdateN_def {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : emUpdateN θhat u y = emCrossN θhat u y * (posteriorPsi θhat u y)⁻¹ :=
  rfl
theorem emUpdateCovW_def {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : emUpdateCovW θhat u y = (1 / (nD : ℝ)) • (emNextStateMoment θhat u y -
      emCrossM θhat u y * (posteriorPhi θhat u y)⁻¹ * (emCrossM θhat u y)ᵀ) := rfl
theorem emUpdateCovV_def {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : emUpdateCovV θhat u y = (1 / (nD : ℝ)) • (emOutputMoment y -
      emCrossN θhat u y * (posteriorPsi θhat u y)⁻¹ * (emCrossN θhat u y)ᵀ) := rfl

@[simp, grind =] theorem emUpdateCovW_transpose {nD : ℕ} (θhat : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    (emUpdateCovW θhat u y)ᵀ = emUpdateCovW θhat u y := by
  rw [emUpdateCovW_def, Matrix.transpose_smul, Matrix.transpose_sub, emNextStateMoment_transpose,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, posteriorPhi_transpose, Matrix.mul_assoc]

@[simp, grind =] theorem emUpdateCovV_transpose {nD : ℕ} (θhat : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    (emUpdateCovV θhat u y)ᵀ = emUpdateCovV θhat u y := by
  rw [emUpdateCovV_def, Matrix.transpose_smul, Matrix.transpose_sub, emOutputMoment_transpose,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, posteriorPsi_transpose, Matrix.mul_assoc]

/-- Assembled closed-form EM next-parameter map $\hat{\theta}_{k+1}$. -/
def emNextParams {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : ParamSpace nx nu ny :=
  let pM := packMatMEquiv.symm (emUpdateM θhat u y)
  let pN := packMatNEquiv.symm (emUpdateN θhat u y)
  ParamSpace.mk' pM.1 pM.2 pN.1 pN.2.1 pN.2.2 (emUpdateMeanX0 θhat u y)
    ⟨emUpdateCovX0 θhat u y, isSelfAdjoint_of_transpose_eq (emUpdateCovX0_transpose θhat u y)⟩
    ⟨emUpdateCovW θhat u y, isSelfAdjoint_of_transpose_eq (emUpdateCovW_transpose θhat u y)⟩
    ⟨emUpdateCovV θhat u y, isSelfAdjoint_of_transpose_eq (emUpdateCovV_transpose θhat u y)⟩

section NextParamsProjections
variable {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
@[simp, grind =] theorem matA_emNextParams :
    (emNextParams θhat u y).matA = (emUpdateM θhat u y).toCols₁ := rfl
@[simp, grind =] theorem matB_emNextParams :
    (emNextParams θhat u y).matB = (emUpdateM θhat u y).toCols₂ := rfl
@[simp, grind =] theorem matM_emNextParams :
    (emNextParams θhat u y).matM = emUpdateM θhat u y := packMatMEquiv.apply_symm_apply _
@[simp, grind =] theorem matN_emNextParams :
    (emNextParams θhat u y).matN = emUpdateN θhat u y := packMatNEquiv.apply_symm_apply _
@[simp, grind =] theorem meanX0_emNextParams :
    (emNextParams θhat u y).meanX0 = emUpdateMeanX0 θhat u y := rfl
@[simp, grind =] theorem covX0_emNextParams :
    (emNextParams θhat u y).covX0 = emUpdateCovX0 θhat u y := rfl
@[simp, grind =] theorem covW_emNextParams :
    (emNextParams θhat u y).covW = emUpdateCovW θhat u y := rfl
@[simp, grind =] theorem covV_emNextParams :
    (emNextParams θhat u y).covV = emUpdateCovV θhat u y := rfl
end NextParamsProjections

/-- Exact identity $\hat{S}_{v,k+1} = \frac{1}{n_D} G_k(\hat{N}_{k+1})$. -/
theorem emUpdateCovV_eq_smul_emGk {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    (y : Fin nD → ny → ℝ) :
    emUpdateCovV θhat u y = (1 / (nD : ℝ)) • emGk θhat u y (emUpdateN θhat u y) := by
  rw [emUpdateCovV_def, emUpdateN_def, (emGk_eq_opt_add hθhat hu y (emUpdateN θhat u y)).1]

/-- Exact identity $\hat{S}_{w,k+1} = \frac{1}{n_D} H_k(\hat{M}_{k+1})$. -/
theorem emUpdateCovW_eq_smul_emHk {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    (y : Fin nD → ny → ℝ) :
    emUpdateCovW θhat u y = (1 / (nD : ℝ)) • emHk θhat u y (emUpdateM θhat u y) := by
  rw [emUpdateCovW_def, emUpdateM_def, (emHk_eq_opt_add hθhat hu y (emUpdateM θhat u y)).1]

/-- **One-Step EM Feasibility**: for $\hat{\theta} \in \Theta$, `InputExcitation u`, and
`OutputExcitation u y`, `emNextParams θhat u y ∈ FeasibleParams nx nu ny`. -/
theorem emNextParams_mem_feasibleParams {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    {y : Fin nD → ny → ℝ} (hy : OutputExcitation u y) :
    emNextParams θhat u y ∈ FeasibleParams nx nu ny := by
  have hnD : 0 < (1 / (nD : ℝ)) := one_div_pos.mpr (Nat.cast_pos.mpr hu.one_le_horizon)
  rw [mem_feasibleParams_iff, covX0_emNextParams, covW_emNextParams, covV_emNextParams,
    emUpdateCovX0_eq_emFk hθhat u y, emUpdateCovW_eq_smul_emHk hθhat hu y,
    emUpdateCovV_eq_smul_emGk hθhat hu y]
  exact ⟨(emFk_posDef hθhat u y _).1, ((emHk_posDef hθhat hu y).2.1 _).smul hnD,
    ((emGk_posDef hθhat hu hy).1 _).smul hnD⟩

end DecidableNuDefs
end CovSymmetry
end MStepUpdates

/-! ### 2. Fréchet Differentiability and Appendix D Partial Derivatives of $J_k$ -/

section EMJkDerivatives

/-- Component update replacing `(θ.matA, θ.matB)` by `packMatMEquiv.symm M`. -/
def ParamSpace.withMatM {nx nu ny : Type*} (θ : ParamSpace nx nu ny)
    (M : Matrix nx (nx ⊕ nu) ℝ) : ParamSpace nx nu ny :=
  let p := packMatMEquiv.symm M
  ParamSpace.mk' p.1 p.2 θ.matC0 θ.matC θ.matD θ.meanX0 θ.symCovX0 θ.symCovW θ.symCovV

/-- Component update replacing `(θ.matC0, θ.matC, θ.matD)` by `packMatNEquiv.symm N`. -/
def ParamSpace.withMatN {nx nu ny : Type*}
    (θ : ParamSpace nx nu ny) (N : Matrix ny ((nx ⊕ (nu × nx)) ⊕ nu) ℝ) : ParamSpace nx nu ny :=
  let p := packMatNEquiv.symm N
  ParamSpace.mk' θ.matA θ.matB p.1 p.2.1 p.2.2 θ.meanX0 θ.symCovX0 θ.symCovW θ.symCovV

@[simp, grind =] theorem ParamSpace.matM_withMatM {nx nu ny : Type*}
    (θ : ParamSpace nx nu ny) (M : Matrix nx (nx ⊕ nu) ℝ) : (θ.withMatM M).matM = M :=
  packMatMEquiv.apply_symm_apply M
@[simp, grind =] theorem ParamSpace.matN_withMatN {nx nu ny : Type*}
    (θ : ParamSpace nx nu ny) (N : Matrix ny ((nx ⊕ (nu × nx)) ⊕ nu) ℝ) :
    (θ.withMatN N).matN = N := packMatNEquiv.apply_symm_apply N

theorem symCovX0_spd {nx nu ny : Type*} {θ : ParamSpace nx nu ny}
    (h : θ ∈ FeasibleParams nx nu ny) : θ.symCovX0 ∈ Optimization.spdCone nx :=
  Optimization.mem_spdCone_iff.mpr (FeasibleParams.covX0_posDef h)
theorem symCovW_spd {nx nu ny : Type*} {θ : ParamSpace nx nu ny}
    (h : θ ∈ FeasibleParams nx nu ny) : θ.symCovW ∈ Optimization.spdCone nx :=
  Optimization.mem_spdCone_iff.mpr (FeasibleParams.covW_posDef h)
theorem symCovV_spd {nx nu ny : Type*} {θ : ParamSpace nx nu ny}
    (h : θ ∈ FeasibleParams nx nu ny) : θ.symCovV ∈ Optimization.spdCone ny :=
  Optimization.mem_spdCone_iff.mpr (FeasibleParams.covV_posDef h)

/-- Packed parameter space $(M, N, \mu_{x_0}, S_{x_0}, S_w, S_v)$ used for M-step derivatives. -/
abbrev PackedParam (nx nu ny : Type*) :=
  Matrix nx (nx ⊕ nu) ℝ × Matrix ny ((nx ⊕ (nu × nx)) ⊕ nu) ℝ × (nx → ℝ) ×
    selfAdjoint (Matrix nx nx ℝ) × selfAdjoint (Matrix nx nx ℝ) × selfAdjoint (Matrix ny ny ℝ)

/-- Continuous linear equivalence between `ParamSpace nx nu ny` and `PackedParam nx nu ny`. -/
def paramPackedCLE (nx nu ny : Type*) :
    ParamSpace nx nu ny ≃L[ℝ] PackedParam nx nu ny where
  toFun θ := (θ.matM, θ.matN, θ.meanX0, θ.symCovX0, θ.symCovW, θ.symCovV)
  invFun q :=
    let pM := packMatMEquiv.symm q.1; let pN := packMatNEquiv.symm q.2.1
    ParamSpace.mk' pM.1 pM.2 pN.1 pN.2.1 pN.2.2 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2
  map_add' _ _ := Prod.ext (by ext _ (_ | _) <;> rfl)
    (Prod.ext (by ext _ ((_ | ⟨_, _⟩) | _) <;> rfl) rfl)
  map_smul' _ _ := Prod.ext (by ext _ (_ | _) <;> rfl)
    (Prod.ext (by ext _ ((_ | ⟨_, _⟩) | _) <;> rfl) rfl)
  left_inv _ := ParamSpace.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
  right_inv q := Prod.ext (packMatMEquiv.apply_symm_apply q.1)
    (Prod.ext (packMatNEquiv.apply_symm_apply q.2.1) rfl)
  continuous_toFun := by
    have hM : Continuous fun θ : ParamSpace nx nu ny ↦ θ.matM :=
      packMatMEquiv.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have hN : Continuous fun θ : ParamSpace nx nu ny ↦ θ.matN :=
      packMatNEquiv.continuous.comp
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
          ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).prodMk
            (continuous_fst.comp (continuous_snd.comp
              (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
    exact hM.prodMk (hN.prodMk (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd)))))
  continuous_invFun := by
    have hM : Continuous fun q : PackedParam nx nu ny ↦ packMatMEquiv.symm q.1 :=
      packMatMEquiv.symm.continuous.comp continuous_fst
    have hN : Continuous fun q : PackedParam nx nu ny ↦ packMatNEquiv.symm q.2.1 :=
      packMatNEquiv.symm.continuous.comp (continuous_fst.comp continuous_snd)
    exact (continuous_fst.comp hM).prodMk ((continuous_snd.comp hM).prodMk
      ((continuous_fst.comp hN).prodMk ((continuous_fst.comp (continuous_snd.comp hN)).prodMk
      ((continuous_snd.comp (continuous_snd.comp hN)).prodMk
        (continuous_snd.comp continuous_snd)))))

private lemma trace_transpose_mul_single_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (W : Matrix α β ℝ) (i : α) (j : β) :
    (Wᵀ * Matrix.single i j (1 : ℝ)).trace = W i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.single_apply]
  rw [Finset.sum_eq_single j _ (by simp), Finset.sum_eq_single i _ (by simp)] <;>
    [simp; (intro r _ hr; simp [hr.symm]); (intro c _ hc; simp [hc.symm])]

private lemma spd_inv_entry_deriv {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype α] [DecidableEq α] {f : E → selfAdjoint (Matrix α α ℝ)} {x : E}
    (hf : DifferentiableAt ℝ f x) (hf_spd : f x ∈ Optimization.spdCone α) (i j : α) :
    DifferentiableAt ℝ (fun e ↦ (f e : Matrix α α ℝ)⁻¹ i j) x ∧
      ∀ dx, fderiv ℝ (fun e ↦ (f e : Matrix α α ℝ)⁻¹ i j) x dx =
        -((f x : Matrix α α ℝ)⁻¹ * (fderiv ℝ f x dx : Matrix α α ℝ) *
          (f x : Matrix α α ℝ)⁻¹) i j := by
  let g := Optimization.spdLogDetTraceInv 0 1 (Matrix.single j i (1 : ℝ))
  have hg (S : selfAdjoint (Matrix α α ℝ)) : g S = (S : Matrix α α ℝ)⁻¹ i j := by
    simp only [g, Optimization.spdLogDetTraceInv_apply, zero_mul, one_mul, zero_add,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i _ (by simp), Finset.sum_eq_single j _ (by simp)] <;>
      [simp; (intro c _ hc; simp [hc.symm]); (intro r _ hr; simp [hr.symm])]
  have hd : HasFDerivAt (fun e ↦ g (f e)) (fderiv ℝ g (f x) ∘L fderiv ℝ f x) x :=
    (Optimization.differentiableAt_spdLogDetTraceInv 0 1 _ hf_spd).hasFDerivAt.comp x hf.hasFDerivAt
  simp_rw [hg] at hd; refine ⟨hd.differentiableAt, fun dx ↦ ?_⟩
  rw [DFunLike.congr_fun hd.fderiv dx, ContinuousLinearMap.comp_apply,
    Optimization.fderiv_spdLogDetTraceInv_apply 0 1 _ hf_spd]
  simp only [zero_mul, one_mul, zero_sub, neg_inj, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i _ (by simp), Finset.sum_eq_single j _ (by simp)] <;>
    [simp; (intro c _ hc; simp [hc.symm]); (intro r _ hr; simp [hr.symm])]

private lemma fderiv_logDet_quad_block {E α β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype α] [DecidableEq α] [Fintype β] (a : ℝ) (C : Matrix α α ℝ) (B : Matrix α β ℝ)
    {A : Matrix β β ℝ} (hAsym : Aᵀ = A) {X : E → Matrix α β ℝ}
    {S : E → selfAdjoint (Matrix α α ℝ)} {z : E} (hX : DifferentiableAt ℝ X z)
    (hS : DifferentiableAt ℝ S z) (hSpd : S z ∈ Optimization.spdCone α) :
    let Q := fun M : Matrix α β ℝ ↦ C - B * Mᵀ - M * Bᵀ + M * A * Mᵀ
    let φ := fun e : E ↦ a * Real.log (S e : Matrix α α ℝ).det +
      (1 / 2) * ((S e : Matrix α α ℝ)⁻¹ * Q (X e)).trace
    DifferentiableAt ℝ φ z ∧ ∀ dz, fderiv ℝ φ z dz =
      (((S z : Matrix α α ℝ)⁻¹ * (-B + X z * A))ᵀ * fderiv ℝ X z dz).trace +
      (1 / 2) * (((2 * a) • (S z : Matrix α α ℝ)⁻¹ - (S z : Matrix α α ℝ)⁻¹ * Q (X z) *
        (S z : Matrix α α ℝ)⁻¹) * (fderiv ℝ S z dz : Matrix α α ℝ)).trace := by
  intro Q φ
  have hSinv_sym : (S z : Matrix α α ℝ)⁻¹ᵀ = (S z : Matrix α α ℝ)⁻¹ :=
    (Optimization.mem_spdCone_iff.mp hSpd).inv.isHermitian.isSymm.eq
  let proj (r : α) (k : β) : Matrix α β ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M r k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_id.matrix_elem r k }
  have hXe (r : α) (k : β) : HasFDerivAt (fun e ↦ X e r k)
      ((proj r k).comp (fderiv ℝ X z)) z := (proj r k).hasFDerivAt.comp z hX.hasFDerivAt
  have hfXe (r : α) (k : β) (dz : E) :
      fderiv ℝ (fun e ↦ X e r k) z dz = fderiv ℝ X z dz r k :=
    DFunLike.congr_fun (hXe r k).fderiv dz
  have hlog : DifferentiableAt ℝ (fun e ↦ a * Real.log (S e : Matrix α α ℝ).det) z ∧
      ∀ dz, fderiv ℝ (fun e ↦ a * Real.log (S e : Matrix α α ℝ).det) z dz =
        a * ((S z : Matrix α α ℝ)⁻¹ * (fderiv ℝ S z dz : Matrix α α ℝ)).trace := by
    let g : selfAdjoint (Matrix α α ℝ) → ℝ := fun T ↦ a * Real.log (T : Matrix α α ℝ).det
    have heq : g = Optimization.spdLogDetTraceInv a 0 0 := by
      ext T; simp [g, Optimization.spdLogDetTraceInv_apply]
    have hd : HasFDerivAt (fun e ↦ g (S e)) (fderiv ℝ g (S z) ∘L fderiv ℝ S z) z :=
      (heq ▸ Optimization.differentiableAt_spdLogDetTraceInv a 0 0 hSpd).hasFDerivAt.comp z
        hS.hasFDerivAt
    refine ⟨hd.differentiableAt, fun dz ↦ ?_⟩
    rw [DFunLike.congr_fun hd.fderiv dz, ContinuousLinearMap.comp_apply,
      show fderiv ℝ g (S z) (fderiv ℝ S z dz) =
        fderiv ℝ (Optimization.spdLogDetTraceInv a 0 0) (S z) (fderiv ℝ S z dz) from by rw [heq],
      Optimization.fderiv_spdLogDetTraceInv_apply a 0 0 hSpd]; ring
  have hQ (j i : α) : DifferentiableAt ℝ (fun e ↦ Q (X e) j i) z ∧ ∀ dz,
      fderiv ℝ (fun e ↦ Q (X e) j i) z dz =
        let dX := fderiv ℝ X z dz
        (-(B * dXᵀ) - dX * Bᵀ + dX * A * (X z)ᵀ + X z * A * dXᵀ) j i := by
    have hd1 : DifferentiableAt ℝ (fun e ↦ ∑ k : β, B j k * X e i k) z :=
      DifferentiableAt.fun_sum fun k _ ↦
        (differentiableAt_const _).fun_mul (hXe i k).differentiableAt
    have hd2 : DifferentiableAt ℝ (fun e ↦ ∑ k : β, X e j k * B i k) z :=
      DifferentiableAt.fun_sum fun k _ ↦
        (hXe j k).differentiableAt.fun_mul (differentiableAt_const _)
    have hd3 : DifferentiableAt ℝ (fun e ↦ ∑ k : β, ∑ l : β, A l k * (X e j l * X e i k)) z :=
      DifferentiableAt.fun_sum fun _ _ ↦ DifferentiableAt.fun_sum fun _ _ ↦
        (differentiableAt_const _).fun_mul
          ((hXe _ _).differentiableAt.fun_mul (hXe _ _).differentiableAt)
    have hQeq : (fun e ↦ Q (X e) j i) = fun e ↦ C j i - (∑ k : β, B j k * X e i k) -
        (∑ k : β, X e j k * B i k) + ∑ k : β, ∑ l : β, A l k * (X e j l * X e i k) := by
      ext e; simp only [Q, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    refine ⟨hQeq ▸ (((differentiableAt_const _).fun_sub hd1).fun_sub hd2).fun_add hd3, fun dz ↦ ?_⟩
    rw [hQeq, fderiv_fun_add (((differentiableAt_const _).fun_sub hd1).fun_sub hd2) hd3, add_apply,
      fderiv_fun_sub ((differentiableAt_const _).fun_sub hd1) hd2, sub_apply,
      fderiv_fun_sub (differentiableAt_const _) hd1, sub_apply, fderiv_const_apply, zero_apply,
      zero_sub]
    have hs1 : fderiv ℝ (fun e ↦ ∑ k : β, B j k * X e i k) z dz =
        ∑ k : β, B j k * fderiv ℝ X z dz i k := by
      rw [fderiv_fun_sum fun k _ ↦ (differentiableAt_const _).fun_mul (hXe i k).differentiableAt,
        sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [fderiv_const_mul (hXe i k).differentiableAt, smul_apply, smul_eq_mul, hfXe]
    have hs2 : fderiv ℝ (fun e ↦ ∑ k : β, X e j k * B i k) z dz =
        ∑ k : β, fderiv ℝ X z dz j k * B i k := by
      rw [fderiv_fun_sum fun k _ ↦ (hXe j k).differentiableAt.fun_mul (differentiableAt_const _),
        sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [fderiv_mul_const (hXe j k).differentiableAt, smul_apply, smul_eq_mul, hfXe, mul_comm]
    have hs3 : fderiv ℝ (fun e ↦ ∑ k : β, ∑ l : β, A l k * (X e j l * X e i k)) z dz =
        ∑ k : β, ∑ l : β, (fderiv ℝ X z dz j l * A l k * X z i k +
          X z j l * A l k * fderiv ℝ X z dz i k) := by
      rw [fderiv_fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦
        (differentiableAt_const _).fun_mul ((hXe j l).differentiableAt.fun_mul
          (hXe i k).differentiableAt), sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [fderiv_fun_sum fun l _ ↦ (differentiableAt_const _).fun_mul
        ((hXe j l).differentiableAt.fun_mul (hXe i k).differentiableAt), sum_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [fderiv_const_mul ((hXe j l).differentiableAt.fun_mul (hXe i k).differentiableAt),
        smul_apply, smul_eq_mul,
        fderiv_fun_mul (hXe j l).differentiableAt (hXe i k).differentiableAt,
        add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hfXe, hfXe]; ring
    rw [hs1, hs2, hs3]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul, Finset.sum_add_distrib]; ring
  have hInv (i j : α) := spd_inv_entry_deriv hS hSpd i j
  have htr_eq : (fun e ↦ ((S e : Matrix α α ℝ)⁻¹ * Q (X e)).trace) =
      fun e ↦ ∑ i : α, ∑ j : α, (S e : Matrix α α ℝ)⁻¹ i j * Q (X e) j i := by
    ext e; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have htr_d : DifferentiableAt ℝ (fun e ↦ ((S e : Matrix α α ℝ)⁻¹ * Q (X e)).trace) z :=
    htr_eq ▸ DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
      (hInv i j).1.fun_mul (hQ j i).1
  refine ⟨hlog.1.fun_add (htr_d.const_mul (1 / 2)), fun dz ↦ ?_⟩
  set dX := fderiv ℝ X z dz; set dS := (fderiv ℝ S z dz : Matrix α α ℝ)
  have hftr : fderiv ℝ (fun e ↦ ((S e : Matrix α α ℝ)⁻¹ * Q (X e)).trace) z dz =
      2 * (((S z : Matrix α α ℝ)⁻¹ * (-B + X z * A))ᵀ * dX).trace -
        ((S z : Matrix α α ℝ)⁻¹ * Q (X z) * (S z : Matrix α α ℝ)⁻¹ * dS).trace := by
    rw [htr_eq, fderiv_fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
      (hInv i j).1.fun_mul (hQ j i).1, sum_apply]
    have hsum : ∑ i : α, fderiv ℝ (fun e ↦ ∑ j : α, (S e : Matrix α α ℝ)⁻¹ i j * Q (X e) j i) z dz =
        ∑ i : α, ∑ j : α, ((S z : Matrix α α ℝ)⁻¹ i j * (-(B * dXᵀ) - dX * Bᵀ + dX * A * (X z)ᵀ +
          X z * A * dXᵀ) j i -
          ((S z : Matrix α α ℝ)⁻¹ * dS * (S z : Matrix α α ℝ)⁻¹) i j * Q (X z) j i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fderiv_fun_sum fun j _ ↦ (hInv i j).1.fun_mul (hQ j i).1, sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fderiv_fun_mul (hInv i j).1 (hQ j i).1, add_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, (hInv i j).2 dz, (hQ j i).2 dz]; ring
    rw [hsum]; simp_rw [Finset.sum_sub_distrib]
    have hraw1 : ∑ i : α, ∑ j : α, (S z : Matrix α α ℝ)⁻¹ i j *
        (-(B * dXᵀ) - dX * Bᵀ + dX * A * (X z)ᵀ + X z * A * dXᵀ) j i =
        ((S z : Matrix α α ℝ)⁻¹ *
          (-(B * dXᵀ) - dX * Bᵀ + dX * A * (X z)ᵀ + X z * A * dXᵀ)).trace := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have hraw2 : ∑ i : α, ∑ j : α,
        ((S z : Matrix α α ℝ)⁻¹ * dS * (S z : Matrix α α ℝ)⁻¹) i j * Q (X z) j i =
        ((S z : Matrix α α ℝ)⁻¹ * Q (X z) * (S z : Matrix α α ℝ)⁻¹ * dS).trace := by
      rw [show ∑ i : α, ∑ j : α,
            ((S z : Matrix α α ℝ)⁻¹ * dS * (S z : Matrix α α ℝ)⁻¹) i j * Q (X z) j i =
          (((S z : Matrix α α ℝ)⁻¹ * dS * (S z : Matrix α α ℝ)⁻¹) * Q (X z)).trace from by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply],
        Matrix.mul_assoc ((S z : Matrix α α ℝ)⁻¹ * dS),
        Matrix.trace_mul_comm ((S z : Matrix α α ℝ)⁻¹ * dS)]; simp only [Matrix.mul_assoc]
    have hlin (W : Matrix α β ℝ) :
        ((S z : Matrix α α ℝ)⁻¹ * (W * dXᵀ)).trace = (((S z : Matrix α α ℝ)⁻¹ * W)ᵀ * dX).trace ∧
        ((S z : Matrix α α ℝ)⁻¹ * (dX * Wᵀ)).trace = (((S z : Matrix α α ℝ)⁻¹ * W)ᵀ * dX).trace :=
      ⟨by rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, hSinv_sym, Matrix.mul_assoc,
            Matrix.trace_mul_comm dX _, Matrix.transpose_mul, hSinv_sym],
       by rw [← Matrix.mul_assoc (S z : Matrix α α ℝ)⁻¹ dX Wᵀ,
            Matrix.trace_mul_comm ((S z : Matrix α α ℝ)⁻¹ * dX) Wᵀ, ← Matrix.mul_assoc,
            Matrix.transpose_mul, hSinv_sym]⟩
    have htr_dX : ((S z : Matrix α α ℝ)⁻¹ *
        (-(B * dXᵀ) - dX * Bᵀ + dX * A * (X z)ᵀ + X z * A * dXᵀ)).trace =
        2 * (((S z : Matrix α α ℝ)⁻¹ * (-B + X z * A))ᵀ * dX).trace := by
      rw [show dX * A * (X z)ᵀ = dX * (X z * A)ᵀ by
          rw [Matrix.transpose_mul, hAsym, Matrix.mul_assoc],
        Matrix.mul_add, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.trace_add,
        Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, (hlin B).1, (hlin B).2,
        (hlin (X z * A)).2, (hlin (X z * A)).1, Matrix.mul_add, Matrix.mul_neg,
        Matrix.transpose_add, Matrix.transpose_neg, Matrix.add_mul, Matrix.neg_mul,
        Matrix.trace_add, Matrix.trace_neg]; ring
    rw [hraw1, hraw2, htr_dX]
  rw [fderiv_fun_add hlog.1 (htr_d.const_mul (1 / 2)), add_apply, fderiv_const_mul htr_d,
    smul_apply, smul_eq_mul, hlog.2, hftr, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul]; ring

private lemma fderiv_logDet_vec_block {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype α] [DecidableEq α] (P : Matrix α α ℝ) (m : α → ℝ) {v : E → α → ℝ}
    {S : E → selfAdjoint (Matrix α α ℝ)} {z : E} (hv : DifferentiableAt ℝ v z)
    (hS : DifferentiableAt ℝ S z) (hSpd : S z ∈ Optimization.spdCone α) :
    let F := fun w : α → ℝ ↦ P + Matrix.vecMulVec (m - w) (m - w)
    let φ := fun e : E ↦ (1 / 2) * Real.log (S e : Matrix α α ℝ).det +
      (1 / 2) * ((S e : Matrix α α ℝ)⁻¹ * F (v e)).trace
    DifferentiableAt ℝ φ z ∧ ∀ dz, fderiv ℝ φ z dz =
      ((S z : Matrix α α ℝ)⁻¹ *ᵥ (v z - m)) ⬝ᵥ fderiv ℝ v z dz +
      (1 / 2) * (((S z : Matrix α α ℝ)⁻¹ - (S z : Matrix α α ℝ)⁻¹ * F (v z) *
        (S z : Matrix α α ℝ)⁻¹) * (fderiv ℝ S z dz : Matrix α α ℝ)).trace := by
  intro F φ
  have hSsym : (S z : Matrix α α ℝ)⁻¹ᵀ = (S z : Matrix α α ℝ)⁻¹ :=
    (Optimization.mem_spdCone_iff.mp hSpd).inv.isHermitian.isSymm.eq
  let eCLM : (α → ℝ) →L[ℝ] Matrix α Unit ℝ :=
    { toFun := fun w i _ ↦ w i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_matrix fun i _ ↦ continuous_apply i }
  have heCLM (w : α → ℝ) (i : α) (u : Unit) : eCLM w i u = w i := rfl
  let B : Matrix α Unit ℝ := Matrix.of fun i _ ↦ m i
  let C : Matrix α α ℝ := P + Matrix.vecMulVec m m
  have hQ (w : α → ℝ) :
      C - B * (eCLM w)ᵀ - eCLM w * Bᵀ + eCLM w * (1 : Matrix Unit Unit ℝ) * (eCLM w)ᵀ = F w := by
    ext i j; simp only [C, B, F, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      Fintype.sum_unique, ite_true, mul_one, Pi.sub_apply, heCLM]; ring
  have hX : HasFDerivAt (fun e ↦ eCLM (v e)) (eCLM.comp (fderiv ℝ v z)) z :=
    eCLM.hasFDerivAt.comp z hv.hasFDerivAt
  obtain ⟨hd, hfd⟩ := fderiv_logDet_quad_block (1 / 2 : ℝ) C B Matrix.transpose_one
    hX.differentiableAt hS hSpd
  have heq : (fun e : E ↦ (1 / 2 : ℝ) * Real.log (S e : Matrix α α ℝ).det +
      (1 / 2) * ((S e : Matrix α α ℝ)⁻¹ * (C - B * (eCLM (v e))ᵀ - eCLM (v e) * Bᵀ +
        eCLM (v e) * (1 : Matrix Unit Unit ℝ) * (eCLM (v e))ᵀ)).trace) = φ := by
    ext e; simp only [φ, hQ]
  rw [← heq]; refine ⟨hd, fun dz ↦ ?_⟩; dsimp only at hd hfd
  rw [hfd dz, hQ (v z), show (2 * (1 / 2 : ℝ)) • (S z : Matrix α α ℝ)⁻¹ =
    (S z : Matrix α α ℝ)⁻¹ by norm_num]; congr 1
  rw [DFunLike.congr_fun hX.fderiv dz, ContinuousLinearMap.comp_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.neg_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_unique,
    ite_true, mul_one, B, heCLM, dotProduct, Matrix.mulVec, Pi.sub_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * fderiv ℝ v z dz j) ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← congrFun (congrFun hSsym j) i, Matrix.transpose_apply]; ring

section EMJkDerivTheorems
variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]

private lemma clm_hasFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E) :
    HasFDerivAt L L x := by
  rw [hasFDerivAt_iff_isLittleOTVS]
  rw [show (fun y : E ↦ L y - L x - L (y - x)) = 0 by
    ext1 y; simp only [map_sub, sub_self, Pi.zero_apply]]
  exact Asymptotics.IsLittleOTVS.zero _ _

private lemma clm_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (x dx : E) :
    fderiv ℝ L x dx = L dx := DFunLike.congr_fun (clm_hasFDerivAt L x).fderiv dx

/-- **Master Fréchet Differentiability and Explicit Derivative of $J_k$** at any $\theta \in \Theta$
given $\hat{\theta} \in \Theta$. -/
theorem fderiv_emJk_apply {nD : ℕ} {θhat θ : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    DifferentiableAt ℝ (emJk θhat u y) θ ∧ ∀ dθ : ParamSpace nx nu ny,
      fderiv ℝ (emJk θhat u y) θ dθ =
        (θ.covX0⁻¹ *ᵥ (θ.meanX0 - rtsMean θhat u y 0)) ⬝ᵥ dθ.meanX0 +
        (1 / 2) * ((θ.covX0⁻¹ - θ.covX0⁻¹ * emFk θhat u y θ.meanX0 * θ.covX0⁻¹) * dθ.covX0).trace +
        ((θ.covW⁻¹ * (-emCrossM θhat u y + θ.matM * posteriorPhi θhat u y))ᵀ * dθ.matM).trace +
        (1 / 2) * (((nD : ℝ) • θ.covW⁻¹ -
          θ.covW⁻¹ * emHk θhat u y θ.matM * θ.covW⁻¹) * dθ.covW).trace +
        ((θ.covV⁻¹ * (-emCrossN θhat u y + θ.matN * posteriorPsi θhat u y))ᵀ * dθ.matN).trace +
        (1 / 2) * (((nD : ℝ) • θ.covV⁻¹ -
          θ.covV⁻¹ * emGk θhat u y θ.matN * θ.covV⁻¹) * dθ.covV).trace := by
  let e := paramPackedCLE nx nu ny
  let pM : ParamSpace nx nu ny →L[ℝ] Matrix nx (nx ⊕ nu) ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp e.toContinuousLinearMap
  let q1 := (ContinuousLinearMap.snd ℝ _ _).comp e.toContinuousLinearMap
  let pN : ParamSpace nx nu ny →L[ℝ] Matrix ny ((nx ⊕ (nu × nx)) ⊕ nu) ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp q1
  let q2 := (ContinuousLinearMap.snd ℝ _ _).comp q1
  let pm : ParamSpace nx nu ny →L[ℝ] (nx → ℝ) := (ContinuousLinearMap.fst ℝ _ _).comp q2
  let q3 := (ContinuousLinearMap.snd ℝ _ _).comp q2
  let pX0 : ParamSpace nx nu ny →L[ℝ] selfAdjoint (Matrix nx nx ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp q3
  let q4 := (ContinuousLinearMap.snd ℝ _ _).comp q3
  let pW : ParamSpace nx nu ny →L[ℝ] selfAdjoint (Matrix nx nx ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp q4
  let pV : ParamSpace nx nu ny →L[ℝ] selfAdjoint (Matrix ny ny ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp q4
  obtain ⟨hdX0, hfdX0⟩ := fderiv_logDet_vec_block (rtsCov θhat u 0) (rtsMean θhat u y 0)
    (v := pm) (S := pX0) (clm_hasFDerivAt pm θ).differentiableAt
    (clm_hasFDerivAt pX0 θ).differentiableAt (symCovX0_spd hθ)
  obtain ⟨hdW, hfdW⟩ := fderiv_logDet_quad_block ((nD : ℝ) / 2) (emNextStateMoment θhat u y)
    (emCrossM θhat u y) (posteriorPhi_transpose θhat u y) (X := pM) (S := pW)
    (clm_hasFDerivAt pM θ).differentiableAt (clm_hasFDerivAt pW θ).differentiableAt
    (symCovW_spd hθ)
  obtain ⟨hdV, hfdV⟩ := fderiv_logDet_quad_block ((nD : ℝ) / 2) (emOutputMoment y)
    (emCrossN θhat u y) (posteriorPsi_transpose θhat u y) (X := pN) (S := pV)
    (clm_hasFDerivAt pN θ).differentiableAt (clm_hasFDerivAt pV θ).differentiableAt
    (symCovV_spd hθ)
  have hF1 : (fun e ↦ (1 / 2 : ℝ) * Real.log (pX0 e : Matrix nx nx ℝ).det +
      (1 / 2) * ((pX0 e : Matrix nx nx ℝ)⁻¹ * (fun w ↦ rtsCov θhat u 0 + Matrix.vecMulVec
        (rtsMean θhat u y 0 - w) (rtsMean θhat u y 0 - w)) (pm e)).trace) +
      (fun e ↦ ((nD : ℝ) / 2) * Real.log (pW e : Matrix nx nx ℝ).det +
        (1 / 2) * ((pW e : Matrix nx nx ℝ)⁻¹ * (fun M ↦ emNextStateMoment θhat u y -
          emCrossM θhat u y * Mᵀ - M * (emCrossM θhat u y)ᵀ +
          M * posteriorPhi θhat u y * Mᵀ) (pM e)).trace) +
      (fun e ↦ ((nD : ℝ) / 2) * Real.log (pV e : Matrix ny ny ℝ).det +
        (1 / 2) * ((pV e : Matrix ny ny ℝ)⁻¹ * (fun M ↦ emOutputMoment y -
          emCrossN θhat u y * Mᵀ - M * (emCrossN θhat u y)ᵀ +
          M * posteriorPsi θhat u y * Mᵀ) (pN e)).trace) = emJk θhat u y := funext fun z ↦ by
    have hG : emOutputMoment y - emCrossN θhat u y * z.matNᵀ - z.matN * (emCrossN θhat u y)ᵀ +
        z.matN * posteriorPsi θhat u y * z.matNᵀ = emGk θhat u y z.matN := by
      rw [emGk_eq_quad hθhat u y z.matN]; abel
    change ((1 / 2 : ℝ) * Real.log z.covX0.det + (1 / 2) * (z.covX0⁻¹ * (rtsCov θhat u 0 +
        Matrix.vecMulVec (rtsMean θhat u y 0 - z.meanX0) (rtsMean θhat u y 0 - z.meanX0))).trace +
      (((nD : ℝ) / 2) * Real.log z.covW.det + (1 / 2) * (z.covW⁻¹ * (emNextStateMoment θhat u y -
        emCrossM θhat u y * z.matMᵀ - z.matM * (emCrossM θhat u y)ᵀ +
        z.matM * posteriorPhi θhat u y * z.matMᵀ)).trace)) +
      (((nD : ℝ) / 2) * Real.log z.covV.det + (1 / 2) * (z.covV⁻¹ * (emOutputMoment y -
        emCrossN θhat u y * z.matNᵀ - z.matN * (emCrossN θhat u y)ᵀ +
        z.matN * posteriorPsi θhat u y * z.matNᵀ)).trace) = emJk θhat u y z
    rw [← emFk_eq_rtsCov_add hθhat u y z.meanX0,
      ← emHk_eq_quad hθhat u y z.matM, hG, emJk_def]; ring
  refine ⟨hF1 ▸ (hdX0.fun_add hdW).fun_add hdV, fun dθ ↦ ?_⟩
  have hf :=
    DFunLike.congr_fun ((hdX0.hasFDerivAt.add hdW.hasFDerivAt).add hdV.hasFDerivAt).fderiv dθ
  rw [← hF1]; refine hf.trans ?_
  rw [add_apply, add_apply, hfdX0 dθ, hfdW dθ, hfdV dθ]
  erw [clm_fderiv_apply pM θ dθ, clm_fderiv_apply pN θ dθ, clm_fderiv_apply pm θ dθ,
    clm_fderiv_apply pX0 θ dθ, clm_fderiv_apply pW θ dθ, clm_fderiv_apply pV θ dθ]
  change (θ.covX0⁻¹ *ᵥ (θ.meanX0 - rtsMean θhat u y 0)) ⬝ᵥ dθ.meanX0 +
      (1 / 2) * ((θ.covX0⁻¹ - θ.covX0⁻¹ * (rtsCov θhat u 0 +
        Matrix.vecMulVec (rtsMean θhat u y 0 - θ.meanX0) (rtsMean θhat u y 0 - θ.meanX0)) *
        θ.covX0⁻¹) * dθ.covX0).trace +
    (((θ.covW⁻¹ * (-emCrossM θhat u y + θ.matM * posteriorPhi θhat u y))ᵀ * dθ.matM).trace +
      (1 / 2) * (((2 * ((nD : ℝ) / 2)) • θ.covW⁻¹ - θ.covW⁻¹ * (emNextStateMoment θhat u y -
        emCrossM θhat u y * θ.matMᵀ - θ.matM * (emCrossM θhat u y)ᵀ +
        θ.matM * posteriorPhi θhat u y * θ.matMᵀ) * θ.covW⁻¹) * dθ.covW).trace) +
    (((θ.covV⁻¹ * (-emCrossN θhat u y + θ.matN * posteriorPsi θhat u y))ᵀ * dθ.matN).trace +
      (1 / 2) * (((2 * ((nD : ℝ) / 2)) • θ.covV⁻¹ - θ.covV⁻¹ * (emOutputMoment y -
        emCrossN θhat u y * θ.matNᵀ - θ.matN * (emCrossN θhat u y)ᵀ +
        θ.matN * posteriorPsi θhat u y * θ.matNᵀ) * θ.covV⁻¹) * dθ.covV).trace) = _
  have hGeq : emOutputMoment y - emCrossN θhat u y * θ.matNᵀ - θ.matN * (emCrossN θhat u y)ᵀ +
      θ.matN * posteriorPsi θhat u y * θ.matNᵀ = emGk θhat u y θ.matN := by
    rw [emGk_eq_quad hθhat u y θ.matN]; abel
  rw [← emFk_eq_rtsCov_add hθhat u y θ.meanX0, ← emHk_eq_quad hθhat u y θ.matM, hGeq,
    show (2 : ℝ) * ((nD : ℝ) / 2) = (nD : ℝ) by ring]; ring

/-- Fréchet differentiability of `emJk θhat u y` on `FeasibleParams nx nu ny`. -/
theorem differentiableAt_emJk {nD : ℕ} {θhat θ : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) : DifferentiableAt ℝ (emJk θhat u y) θ :=
  (fderiv_emJk_apply hθhat hθ u y).1

theorem fderiv_emJk_dir {nD : ℕ} {θhat θ : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (dM : Matrix nx (nx ⊕ nu) ℝ)
    (dN : Matrix ny ((nx ⊕ (nu × nx)) ⊕ nu) ℝ) (dm : nx → ℝ)
    (dX0 dW : selfAdjoint (Matrix nx nx ℝ)) (dV : selfAdjoint (Matrix ny ny ℝ)) :
    fderiv ℝ (emJk θhat u y) θ ((paramPackedCLE nx nu ny).symm (dM, dN, dm, dX0, dW, dV)) =
      (θ.covX0⁻¹ *ᵥ (θ.meanX0 - rtsMean θhat u y 0)) ⬝ᵥ dm +
      (1 / 2) * ((θ.covX0⁻¹ - θ.covX0⁻¹ * emFk θhat u y θ.meanX0 * θ.covX0⁻¹) * dX0.1).trace +
      ((θ.covW⁻¹ * (-emCrossM θhat u y + θ.matM * posteriorPhi θhat u y))ᵀ * dM).trace +
      (1 / 2) * (((nD : ℝ) • θ.covW⁻¹ -
        θ.covW⁻¹ * emHk θhat u y θ.matM * θ.covW⁻¹) * dW.1).trace +
      ((θ.covV⁻¹ * (-emCrossN θhat u y + θ.matN * posteriorPsi θhat u y))ᵀ * dN).trace +
      (1 / 2) * (((nD : ℝ) • θ.covV⁻¹ -
        θ.covV⁻¹ * emGk θhat u y θ.matN * θ.covV⁻¹) * dV.1).trace := by
  set dθ := (paramPackedCLE nx nu ny).symm (dM, dN, dm, dX0, dW, dV)
  have he : paramPackedCLE nx nu ny dθ = (dM, dN, dm, dX0, dW, dV) :=
    (paramPackedCLE nx nu ny).apply_symm_apply _
  rw [(fderiv_emJk_apply hθhat hθ u y).2 dθ, show dθ.matM = dM from congrArg Prod.fst he,
    show dθ.matN = dN from congrArg (fun q ↦ q.2.1) he,
    show dθ.meanX0 = dm from congrArg (fun q ↦ q.2.2.1) he,
    ParamSpace.covX0_def dθ, ParamSpace.covW_def dθ, ParamSpace.covV_def dθ,
    show dθ.symCovX0 = dX0 from congrArg (fun q ↦ q.2.2.2.1) he,
    show dθ.symCovW = dW from congrArg (fun q ↦ q.2.2.2.2.1) he,
    show dθ.symCovV = dV from congrArg (fun q ↦ q.2.2.2.2.2) he]

private lemma fderiv_emJk_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nD : ℕ} {θhat θ : ParamSpace nx nu ny} (hθhat : θhat ∈ FeasibleParams nx nu ny)
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (ι : E →L[ℝ] PackedParam nx nu ny) (x₀ : E) (f : E → ParamSpace nx nu ny)
    (hf : ∀ x, paramPackedCLE nx nu ny (f x) = paramPackedCLE nx nu ny θ + ι (x - x₀))
    (dx : E) : fderiv ℝ (fun x ↦ emJk θhat u y (f x)) x₀ dx =
      fderiv ℝ (emJk θhat u y) θ ((paramPackedCLE nx nu ny).symm (ι dx)) := by
  let L := (paramPackedCLE nx nu ny).symm.toContinuousLinearMap.comp ι
  have hfL (x : E) : f x = θ + L (x - x₀) := (paramPackedCLE nx nu ny).injective <| by
    rw [map_add]
    exact (hf x).trans (congrArg _ ((paramPackedCLE nx nu ny).apply_symm_apply _).symm)
  have hf0 : f x₀ = θ := by rw [hfL x₀, sub_self, map_zero, add_zero]
  have hd_aff : HasFDerivAt (fun x ↦ θ + L (x - x₀)) L x₀ := by
    rw [hasFDerivAt_iff_isLittleOTVS,
      show (fun x : E ↦ θ + L (x - x₀) - (θ + L (x₀ - x₀)) - L (x - x₀)) = 0 by
        ext1 _; simp only [sub_self, map_zero, add_zero, Pi.zero_apply]; abel]
    exact Asymptotics.IsLittleOTVS.zero _ _
  exact DFunLike.congr_fun ((show HasFDerivAt (emJk θhat u y)
      (fderiv ℝ (emJk θhat u y) θ) (f x₀) from
      hf0 ▸ (differentiableAt_emJk hθhat hθ u y).hasFDerivAt).comp x₀
      (hd_aff.congr_of_eventuallyEq (Eventually.of_forall hfL))).fderiv dx

end EMJkDerivTheorems

section EMJkDerivTheorems2
variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]

/-- Partial matrix derivative $\partial J_k / \partial M$ at $\theta \in \Theta$ given
$\hat{\theta} \in \Theta$. -/
theorem matDeriv_emJk_matM [DecidableEq nu] {nD : ℕ} {θhat θ : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    matDeriv (fun M ↦ emJk θhat u y (θ.withMatM M)) θ.matM =
      θ.covW⁻¹ * (-emCrossM θhat u y + θ.matM * posteriorPhi θhat u y) := by
  ext i j; rw [matDeriv_apply]
  refine (fderiv_emJk_slice hθhat hθ u y (ContinuousLinearMap.inl ℝ _ _) θ.matM
    (fun M ↦ θ.withMatM M) (fun M ↦ Prod.ext (by
      change (θ.withMatM M).matM = θ.matM + (M - θ.matM)
      rw [ParamSpace.matM_withMatM, add_sub_cancel])
      (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm
        (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (add_zero _).symm)))))
    (Matrix.single i j 1)).trans ?_
  change fderiv ℝ (emJk θhat u y) θ
    ((paramPackedCLE nx nu ny).symm (Matrix.single i j 1, 0, 0, 0, 0, 0)) = _
  rw [fderiv_emJk_dir hθhat hθ u y]
  simp only [ZeroMemClass.coe_zero, dotProduct_zero, Matrix.mul_zero, Matrix.trace_zero, mul_zero,
    zero_add, add_zero, trace_transpose_mul_single_eq]

/-- Partial matrix derivative $\partial J_k / \partial N$ at $\theta \in \Theta$ given
$\hat{\theta} \in \Theta$. -/
theorem matDeriv_emJk_matN [DecidableEq nu] {nD : ℕ} {θhat θ : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    matDeriv (fun N ↦ emJk θhat u y (θ.withMatN N)) θ.matN =
      θ.covV⁻¹ * (-emCrossN θhat u y + θ.matN * posteriorPsi θhat u y) := by
  ext i j; rw [matDeriv_apply]
  refine (fderiv_emJk_slice hθhat hθ u y
    ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)) θ.matN
    (fun N ↦ θ.withMatN N) (fun N ↦ Prod.ext (add_zero _).symm (Prod.ext (by
      change (θ.withMatN N).matN = θ.matN + (N - θ.matN)
      rw [ParamSpace.matN_withMatN, add_sub_cancel])
      (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm
        (Prod.ext (add_zero _).symm (add_zero _).symm))))) (Matrix.single i j 1)).trans ?_
  change fderiv ℝ (emJk θhat u y) θ
    ((paramPackedCLE nx nu ny).symm (0, Matrix.single i j 1, 0, 0, 0, 0)) = _
  rw [fderiv_emJk_dir hθhat hθ u y]
  simp only [ZeroMemClass.coe_zero, dotProduct_zero, Matrix.mul_zero, Matrix.trace_zero, mul_zero,
    zero_add, add_zero, trace_transpose_mul_single_eq]

/-- Partial gradient $\partial J_k / \partial \mu_{x_0}$ at $\theta \in \Theta$ given
$\hat{\theta} \in \Theta$. -/
theorem vecGrad_emJk_meanX0 {nD : ℕ} {θhat θ : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    vecGrad (fun mux0 ↦ emJk θhat u y (θ.withMeanX0 mux0)) θ.meanX0 =
      θ.covX0⁻¹ *ᵥ (θ.meanX0 - rtsMean θhat u y 0) := by
  ext i; rw [vecGrad_apply]
  refine (fderiv_emJk_slice hθhat hθ u y
    ((ContinuousLinearMap.inr ℝ _ _).comp ((ContinuousLinearMap.inr ℝ _ _).comp
      (ContinuousLinearMap.inl ℝ _ _))) θ.meanX0 (fun m ↦ θ.withMeanX0 m)
    (fun m ↦ Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (Prod.ext (by
      have h : (θ.withMeanX0 m).meanX0 = m := rfl
      change (θ.withMeanX0 m).meanX0 = θ.meanX0 + (m - θ.meanX0); rw [h, add_sub_cancel])
      (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (add_zero _).symm)))))
    (Pi.single i 1)).trans ?_
  change fderiv ℝ (emJk θhat u y) θ
    ((paramPackedCLE nx nu ny).symm (0, 0, Pi.single i 1, 0, 0, 0)) = _
  rw [fderiv_emJk_dir hθhat hθ u y]; simp [dotProduct_single]

/-- Symmetric directional derivative $\mathrm{d}_{S_w} J_k(\theta)[H]$ at $\theta \in \Theta$ given
$\hat{\theta} \in \Theta$. -/
theorem fderiv_emJk_symCovW {nD : ℕ} {θhat θ : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (H : selfAdjoint (Matrix nx nx ℝ)) :
    fderiv ℝ (fun Sw ↦ emJk θhat u y (θ.withSymCovW Sw)) θ.symCovW H = (1 / 2) *
      (((nD : ℝ) • θ.covW⁻¹ - θ.covW⁻¹ * emHk θhat u y θ.matM * θ.covW⁻¹) * H.1).trace := by
  refine (fderiv_emJk_slice hθhat hθ u y
    ((ContinuousLinearMap.inr ℝ _ _).comp ((ContinuousLinearMap.inr ℝ _ _).comp
      ((ContinuousLinearMap.inr ℝ _ _).comp ((ContinuousLinearMap.inr ℝ _ _).comp
        (ContinuousLinearMap.inl ℝ _ _))))) θ.symCovW (fun S ↦ θ.withSymCovW S)
    (fun S ↦ Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm
      (Prod.ext (add_zero _).symm (Prod.ext (by
        have h : (θ.withSymCovW S).symCovW = S := rfl
        change (θ.withSymCovW S).symCovW = θ.symCovW + (S - θ.symCovW); rw [h, add_sub_cancel])
        (add_zero _).symm))))) H).trans ?_
  change fderiv ℝ (emJk θhat u y) θ
    ((paramPackedCLE nx nu ny).symm (0, 0, 0, 0, H, 0)) = _
  rw [fderiv_emJk_dir hθhat hθ u y]; simp

/-- Symmetric directional derivative $\mathrm{d}_{S_v} J_k(\theta)[H]$ at $\theta \in \Theta$ given
$\hat{\theta} \in \Theta$. -/
theorem fderiv_emJk_symCovV {nD : ℕ} {θhat θ : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (H : selfAdjoint (Matrix ny ny ℝ)) :
    fderiv ℝ (fun Sv ↦ emJk θhat u y (θ.withSymCovV Sv)) θ.symCovV H = (1 / 2) *
      (((nD : ℝ) • θ.covV⁻¹ - θ.covV⁻¹ * emGk θhat u y θ.matN * θ.covV⁻¹) * H.1).trace := by
  refine (fderiv_emJk_slice hθhat hθ u y
    ((ContinuousLinearMap.inr ℝ _ _).comp ((ContinuousLinearMap.inr ℝ _ _).comp
      ((ContinuousLinearMap.inr ℝ _ _).comp ((ContinuousLinearMap.inr ℝ _ _).comp
        (ContinuousLinearMap.inr ℝ _ _))))) θ.symCovV (fun S ↦ θ.withSymCovV S)
    (fun S ↦ Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm
      (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (by
        have h : (θ.withSymCovV S).symCovV = S := rfl
        change (θ.withSymCovV S).symCovV = θ.symCovV + (S - θ.symCovV); rw [h, add_sub_cancel]))))))
    H).trans ?_
  change fderiv ℝ (emJk θhat u y) θ
    ((paramPackedCLE nx nu ny).symm (0, 0, 0, 0, 0, H)) = _
  rw [fderiv_emJk_dir hθhat hθ u y]; simp

/-- Symmetric directional derivative $\mathrm{d}_{S_{x_0}} J_k(\theta)[H]$ at $\theta \in \Theta$
given $\hat{\theta} \in \Theta$. -/
theorem fderiv_emJk_symCovX0 {nD : ℕ} {θhat θ : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (H : selfAdjoint (Matrix nx nx ℝ)) :
    fderiv ℝ (fun Sx0 ↦ emJk θhat u y (θ.withSymCovX0 Sx0)) θ.symCovX0 H =
      (1 / 2) * ((θ.covX0⁻¹ - θ.covX0⁻¹ * emFk θhat u y θ.meanX0 * θ.covX0⁻¹) * H.1).trace := by
  refine (fderiv_emJk_slice hθhat hθ u y
    ((ContinuousLinearMap.inr ℝ _ _).comp ((ContinuousLinearMap.inr ℝ _ _).comp
      ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _))))
    θ.symCovX0 (fun S ↦ θ.withSymCovX0 S)
    (fun S ↦ Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm
      (Prod.ext (by
        have h : (θ.withSymCovX0 S).symCovX0 = S := rfl
        change (θ.withSymCovX0 S).symCovX0 = θ.symCovX0 + (S - θ.symCovX0); rw [h, add_sub_cancel])
        (Prod.ext (add_zero _).symm (add_zero _).symm))))) H).trans ?_
  change fderiv ℝ (emJk θhat u y) θ
    ((paramPackedCLE nx nu ny).symm (0, 0, 0, H, 0, 0)) = _
  rw [fderiv_emJk_dir hθhat hθ u y]; simp

end EMJkDerivTheorems2
end EMJkDerivatives

end Papers.arxiv_2502_15667
