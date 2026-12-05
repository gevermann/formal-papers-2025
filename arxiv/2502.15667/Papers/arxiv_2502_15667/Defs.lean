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

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosDef

/-!
# Core Carriers, Gaussian Laws, ML Objective, and Excitation Conditions (`arXiv:2502.15667v1`)

Foundational parameter spaces, linear state-space dynamics with bilinear observations, stacked
trajectory mean and covariance operators, multivariate Gaussian laws and Lebesgue densities,
maximum likelihood cost functional, and persistent-excitation conditions for Diyou Liu and Mohammad
Khosravi, *"Probabilistic Formulations for System Identification of Linear Dynamics with Bilinear
Observation Models"* (`arXiv:2502.15667v1`).

## Main declarations

- **Parameter space & feasible cone**: `ParamSpace`, `ParamSpace.mk'`, `packMatM`, `packMatC`,
  `packMatN`, `packMatMEquiv`, `packMatNEquiv`, `FeasibleParams`, `isOpen_feasibleParams`,
  `convex_feasibleParams`.
- **Dynamics & bilinear observations**: `obsMatrix`, `ParamSpace.xiAt`, `kroneckerVec`,
  `augDynReg`, `augObsStateReg`, `augObsReg`, `packMatM_mulVec_augDynReg`,
  `packMatN_mulVec_augObsReg`, `stateStep`, `obsStep`, `stateRollout`, `stateRollout_eq`.
- **Trajectory moments & positive definiteness**: `stackVec`, `unstackVec`, `toEuc`, `stackEuc`,
  `stateMeanAt`, `finStateMeanAt`, `stateCovBlock`, `trajMeanX`, `trajCovX`, `fullTrajMeanX`,
  `fullTrajCovX`, `obsBlockDiag`, `fullObsBlockDiag`, `feedthroughBlockDiag`, `trajMeanY`,
  `trajCovY`, `marginalMeanY`, `marginalCovY`, `postPrecisionX`, `postCovX`, `trajCovX_posDef`,
  `fullTrajCovX_posDef`, `trajCovY_posDef`, `marginalCovY_posDef`, `postPrecisionX_posDef`,
  `postCovX_posDef`.
- **Gaussian laws, densities & ML objective**: `statePriorLaw`, `statePriorPDF`, `outputCondLaw`,
  `outputCondPDF`, `marginalOutputLaw`, `marginalOutputPDF`, `marginalLikelihood`,
  `fullStatePriorLaw`, `fullStatePriorPDF`, `completeDataMean`, `completeDataCov`,
  `completeDataCov_posDef`, `completeDataLaw`, `completeDataPDF`, `posteriorStateMean`,
  `posteriorStateCov`, `posteriorStateCov_posDef`, `posteriorStateLaw`, `posteriorStatePDF`,
  `mlCost`, `mlCostEReal`.
- **Excitation conditions**: `inputAugMatrix`, `InputExcitation`, `inputVariationSet`,
  `inputExcitation_iff_span_variations_eq_top`, `ioDataMatrix`, `OutputExcitation`,
  `outputExcitation_iff_span_eq_top`.

## Source correspondence

- `sec_03_problem.tex` (`\label{eqn:dynamics1}`, `\label{eqn:dynamics2}`): `obsMatrix`,
  `stateStep`, `obsStep`.
- `sec_04_ML.tex` (`\label{sec:ML}`, `\label{eq:law_of_total_probability}`, `\label{eqn:x_t}`,
  `\label{eq:mean x}`, `\label{eq:covariance x}`, `\label{eqn:Xi_t}`, `\label{eq:mean y}`,
  `\label{eq:covariance y}`, `\label{Pro:loglikelihood}`, `\label{eq:cost function ML}`,
  `\label{eqn:Sq}`): `ParamSpace`, `FeasibleParams`, `stateRollout_eq`, `trajMeanX`, `trajCovX`,
  `obsBlockDiag`, `feedthroughBlockDiag`, `trajMeanY`, `trajCovY`, `postPrecisionX`, `postCovX`,
  `marginalLikelihood`, `mlCost`, `mlCostEReal`.
- `sec_05_EM.tex` (`\label{eqn:Q_theta_theta_k}`, `\label{assum:input}`,
  `\label{eqn:rank_1_u_i_s}`, `\label{assum:output}`, `\label{eqn:rank_y_i_s}`, Remarks 4 & 5):
  `packMatM`, `packMatC`, `packMatN`, `completeDataLaw`, `posteriorStateLaw`, `InputExcitation`,
  `inputExcitation_iff_span_variations_eq_top`, `OutputExcitation`,
  `outputExcitation_iff_span_eq_top`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2502_15667

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker Matrix.Norms.Elementwise

/-! ### 1. Parameter Space $\mathbb{V}$ and Feasible Positive-Definite Cone $\Theta$ -/

section ParamSpaceDefs

/-- Ambient parameter vector space $\mathbb{V}$ storing
$\theta = (A, B, C_0, (C_i)_{i \in n_u}, D, \mu_{x_0}, S_{x_0}, S_w, S_v)$ with symmetric
covariance components in `selfAdjoint`. -/
abbrev ParamSpace (nx nu ny : Type*) : Type _ :=
  Matrix nx nx ℝ × Matrix nx nu ℝ × Matrix ny nx ℝ × (nu → Matrix ny nx ℝ) ×
    Matrix ny nu ℝ × (nx → ℝ) × selfAdjoint (Matrix nx nx ℝ) ×
    selfAdjoint (Matrix nx nx ℝ) × selfAdjoint (Matrix ny ny ℝ)

variable {nx nu ny : Type*}

/-- State transition matrix $A \in \mathbb{R}^{n_x \times n_x}$ of $\theta$. -/
def ParamSpace.matA (θ : ParamSpace nx nu ny) : Matrix nx nx ℝ := θ.1
/-- Input matrix $B \in \mathbb{R}^{n_x \times n_u}$ of $\theta$. -/
def ParamSpace.matB (θ : ParamSpace nx nu ny) : Matrix nx nu ℝ := θ.2.1
/-- Baseline observation matrix $C_0 \in \mathbb{R}^{n_y \times n_x}$ of $\theta$. -/
def ParamSpace.matC0 (θ : ParamSpace nx nu ny) : Matrix ny nx ℝ := θ.2.2.1
/-- Input-modulated bilinear observation matrices $(C_i)_{i \in n_u}$ of $\theta$. -/
def ParamSpace.matC (θ : ParamSpace nx nu ny) : nu → Matrix ny nx ℝ := θ.2.2.2.1
/-- Feedthrough matrix $D \in \mathbb{R}^{n_y \times n_u}$ of $\theta$. -/
def ParamSpace.matD (θ : ParamSpace nx nu ny) : Matrix ny nu ℝ := θ.2.2.2.2.1
/-- Initial state mean vector $\mu_{x_0} \in \mathbb{R}^{n_x}$ of $\theta$. -/
def ParamSpace.meanX0 (θ : ParamSpace nx nu ny) : nx → ℝ := θ.2.2.2.2.2.1
/-- Symmetric initial state covariance $S_{x_0} \in \mathbb{S}^{n_x \times n_x}$ of $\theta$. -/
def ParamSpace.symCovX0 (θ : ParamSpace nx nu ny) : selfAdjoint (Matrix nx nx ℝ) := θ.2.2.2.2.2.2.1
/-- Initial state covariance matrix $S_{x_0} \in \mathbb{R}^{n_x \times n_x}$ of $\theta$. -/
def ParamSpace.covX0 (θ : ParamSpace nx nu ny) : Matrix nx nx ℝ := θ.symCovX0
/-- Symmetric process-noise covariance $S_w \in \mathbb{S}^{n_x \times n_x}$ of $\theta$. -/
def ParamSpace.symCovW (θ : ParamSpace nx nu ny) : selfAdjoint (Matrix nx nx ℝ) :=
  θ.2.2.2.2.2.2.2.1
/-- Process-noise covariance matrix $S_w \in \mathbb{R}^{n_x \times n_x}$ of $\theta$. -/
def ParamSpace.covW (θ : ParamSpace nx nu ny) : Matrix nx nx ℝ := θ.symCovW
/-- Symmetric measurement-noise covariance $S_v \in \mathbb{S}^{n_y \times n_y}$ of $\theta$. -/
def ParamSpace.symCovV (θ : ParamSpace nx nu ny) : selfAdjoint (Matrix ny ny ℝ) :=
  θ.2.2.2.2.2.2.2.2
/-- Measurement-noise covariance matrix $S_v \in \mathbb{R}^{n_y \times n_y}$ of $\theta$. -/
def ParamSpace.covV (θ : ParamSpace nx nu ny) : Matrix ny ny ℝ := θ.symCovV

theorem ParamSpace.matA_def (θ : ParamSpace nx nu ny) : θ.matA = θ.1 := rfl
theorem ParamSpace.matB_def (θ : ParamSpace nx nu ny) : θ.matB = θ.2.1 := rfl
theorem ParamSpace.matC0_def (θ : ParamSpace nx nu ny) : θ.matC0 = θ.2.2.1 := rfl
theorem ParamSpace.matC_def (θ : ParamSpace nx nu ny) : θ.matC = θ.2.2.2.1 := rfl
theorem ParamSpace.matD_def (θ : ParamSpace nx nu ny) : θ.matD = θ.2.2.2.2.1 := rfl
theorem ParamSpace.meanX0_def (θ : ParamSpace nx nu ny) : θ.meanX0 = θ.2.2.2.2.2.1 := rfl
theorem ParamSpace.symCovX0_def (θ : ParamSpace nx nu ny) : θ.symCovX0 = θ.2.2.2.2.2.2.1 := rfl
theorem ParamSpace.covX0_def (θ : ParamSpace nx nu ny) : θ.covX0 = θ.symCovX0 := rfl
theorem ParamSpace.symCovW_def (θ : ParamSpace nx nu ny) : θ.symCovW = θ.2.2.2.2.2.2.2.1 := rfl
theorem ParamSpace.covW_def (θ : ParamSpace nx nu ny) : θ.covW = θ.symCovW := rfl
theorem ParamSpace.symCovV_def (θ : ParamSpace nx nu ny) : θ.symCovV = θ.2.2.2.2.2.2.2.2 := rfl
theorem ParamSpace.covV_def (θ : ParamSpace nx nu ny) : θ.covV = θ.symCovV := rfl

/-- Explicit 9-tuple constructor for `ParamSpace`. -/
def ParamSpace.mk' (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C0 : Matrix ny nx ℝ)
    (C : nu → Matrix ny nx ℝ) (D : Matrix ny nu ℝ) (mux0 : nx → ℝ)
    (Sx0 Sw : selfAdjoint (Matrix nx nx ℝ)) (Sv : selfAdjoint (Matrix ny ny ℝ)) :
    ParamSpace nx nu ny :=
  (A, B, C0, C, D, mux0, Sx0, Sw, Sv)

section MkSimp
variable (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C0 : Matrix ny nx ℝ)
  (C : nu → Matrix ny nx ℝ) (D : Matrix ny nu ℝ) (mux0 : nx → ℝ)
  (Sx0 Sw : selfAdjoint (Matrix nx nx ℝ)) (Sv : selfAdjoint (Matrix ny ny ℝ))

theorem ParamSpace.mk'_def :
    ParamSpace.mk' A B C0 C D mux0 Sx0 Sw Sv = (A, B, C0, C, D, mux0, Sx0, Sw, Sv) := rfl
@[simp, grind =] theorem ParamSpace.matA_mk' :
    (ParamSpace.mk' A B C0 C D mux0 Sx0 Sw Sv).matA = A := rfl
@[simp, grind =] theorem ParamSpace.matB_mk' :
    (ParamSpace.mk' A B C0 C D mux0 Sx0 Sw Sv).matB = B := rfl
@[simp, grind =] theorem ParamSpace.matC0_mk' :
    (ParamSpace.mk' A B C0 C D mux0 Sx0 Sw Sv).matC0 = C0 := rfl
@[simp, grind =] theorem ParamSpace.matC_mk' :
    (ParamSpace.mk' A B C0 C D mux0 Sx0 Sw Sv).matC = C := rfl
@[simp, grind =] theorem ParamSpace.matD_mk' :
    (ParamSpace.mk' A B C0 C D mux0 Sx0 Sw Sv).matD = D := rfl
@[simp, grind =] theorem ParamSpace.meanX0_mk' :
    (ParamSpace.mk' A B C0 C D mux0 Sx0 Sw Sv).meanX0 = mux0 := rfl
@[simp, grind =] theorem ParamSpace.symCovX0_mk' :
    (ParamSpace.mk' A B C0 C D mux0 Sx0 Sw Sv).symCovX0 = Sx0 := rfl
@[simp, grind =] theorem ParamSpace.covX0_mk' :
    (ParamSpace.mk' A B C0 C D mux0 Sx0 Sw Sv).covX0 = Sx0 := rfl
@[simp, grind =] theorem ParamSpace.symCovW_mk' :
    (ParamSpace.mk' A B C0 C D mux0 Sx0 Sw Sv).symCovW = Sw := rfl
@[simp, grind =] theorem ParamSpace.covW_mk' :
    (ParamSpace.mk' A B C0 C D mux0 Sx0 Sw Sv).covW = Sw := rfl
@[simp, grind =] theorem ParamSpace.symCovV_mk' :
    (ParamSpace.mk' A B C0 C D mux0 Sx0 Sw Sv).symCovV = Sv := rfl
@[simp, grind =] theorem ParamSpace.covV_mk' :
    (ParamSpace.mk' A B C0 C D mux0 Sx0 Sw Sv).covV = Sv := rfl
end MkSimp

@[simp, grind =] theorem ParamSpace.mk'_eta (θ : ParamSpace nx nu ny) :
    ParamSpace.mk' θ.matA θ.matB θ.matC0 θ.matC θ.matD θ.meanX0
      θ.symCovX0 θ.symCovW θ.symCovV = θ := rfl

/-- Componentwise extensionality for `ParamSpace`. -/
theorem ParamSpace.ext {θ₁ θ₂ : ParamSpace nx nu ny}
    (hA : θ₁.matA = θ₂.matA) (hB : θ₁.matB = θ₂.matB) (hC0 : θ₁.matC0 = θ₂.matC0)
    (hC : θ₁.matC = θ₂.matC) (hD : θ₁.matD = θ₂.matD) (hm : θ₁.meanX0 = θ₂.meanX0)
    (hSx0 : θ₁.symCovX0 = θ₂.symCovX0) (hSw : θ₁.symCovW = θ₂.symCovW)
    (hSv : θ₁.symCovV = θ₂.symCovV) : θ₁ = θ₂ := by
  rw [← θ₁.mk'_eta, ← θ₂.mk'_eta, hA, hB, hC0, hC, hD, hm, hSx0, hSw, hSv]

@[simp, grind =] theorem ParamSpace.covX0_transpose (θ : ParamSpace nx nu ny) :
    θ.covX0ᵀ = θ.covX0 := by
  simpa only [ParamSpace.covX0, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using θ.symCovX0.prop.star_eq

@[simp, grind =] theorem ParamSpace.covW_transpose (θ : ParamSpace nx nu ny) :
    θ.covWᵀ = θ.covW := by
  simpa only [ParamSpace.covW, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using θ.symCovW.prop.star_eq

@[simp, grind =] theorem ParamSpace.covV_transpose (θ : ParamSpace nx nu ny) :
    θ.covVᵀ = θ.covV := by
  simpa only [ParamSpace.covV, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using θ.symCovV.prop.star_eq

/-- Packed dynamics block matrix $M = [A, B] \in \mathbb{R}^{n_x \times (n_x + n_u)}$. -/
def packMatM (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) : Matrix nx (nx ⊕ nu) ℝ :=
  Matrix.fromCols A B

/-- Packed bilinear observation matrix $C = [C_0, C_1, \dots, C_{n_u}]$. -/
def packMatC (C0 : Matrix ny nx ℝ) (C : nu → Matrix ny nx ℝ) : Matrix ny (nx ⊕ (nu × nx)) ℝ :=
  Matrix.fromCols C0 (Matrix.of fun r p ↦ C p.1 r p.2)

/-- Packed full observation matrix $N = [C, D] \in \mathbb{R}^{n_y \times ((n_x + n_u n_x) + n_u)}$.
-/
def packMatN (C0 : Matrix ny nx ℝ) (C : nu → Matrix ny nx ℝ) (D : Matrix ny nu ℝ) :
    Matrix ny ((nx ⊕ (nu × nx)) ⊕ nu) ℝ :=
  Matrix.fromCols (packMatC C0 C) D

/-- Combined dynamics block matrix $M(\theta) = [A, B]$ of $\theta$. -/
def ParamSpace.matM (θ : ParamSpace nx nu ny) : Matrix nx (nx ⊕ nu) ℝ := packMatM θ.matA θ.matB

/-- Combined observation block matrix $N(\theta) = [C_0, C_1, \dots, C_{n_u}, D]$ of $\theta$. -/
def ParamSpace.matN (θ : ParamSpace nx nu ny) : Matrix ny ((nx ⊕ (nu × nx)) ⊕ nu) ℝ :=
  packMatN θ.matC0 θ.matC θ.matD

theorem packMatM_def (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) :
    packMatM A B = Matrix.fromCols A B := rfl
theorem packMatC_def (C0 : Matrix ny nx ℝ) (C : nu → Matrix ny nx ℝ) :
    packMatC C0 C = Matrix.fromCols C0 (Matrix.of fun r p ↦ C p.1 r p.2) := rfl
theorem packMatN_def (C0 : Matrix ny nx ℝ) (C : nu → Matrix ny nx ℝ) (D : Matrix ny nu ℝ) :
    packMatN C0 C D = Matrix.fromCols (packMatC C0 C) D := rfl
theorem ParamSpace.matM_def (θ : ParamSpace nx nu ny) : θ.matM = packMatM θ.matA θ.matB := rfl
theorem ParamSpace.matN_def (θ : ParamSpace nx nu ny) :
    θ.matN = packMatN θ.matC0 θ.matC θ.matD := rfl

/-- Feasible parameter cone $\Theta \subseteq \mathbb{V}$ with $S_{x_0}, S_w, S_v \succ 0$. -/
def FeasibleParams (nx nu ny : Type*) : Set (ParamSpace nx nu ny) :=
  {θ : ParamSpace nx nu ny | θ.covX0.PosDef ∧ θ.covW.PosDef ∧ θ.covV.PosDef}

theorem feasibleParams_def :
    FeasibleParams nx nu ny = {θ | θ.covX0.PosDef ∧ θ.covW.PosDef ∧ θ.covV.PosDef} := rfl

@[simp, grind =] theorem mem_feasibleParams_iff {θ : ParamSpace nx nu ny} :
    θ ∈ FeasibleParams nx nu ny ↔ θ.covX0.PosDef ∧ θ.covW.PosDef ∧ θ.covV.PosDef := Iff.rfl

/-- Initial state covariance $S_{x_0}$ is positive definite on $\Theta$. -/
theorem FeasibleParams.covX0_posDef {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny) :
    θ.covX0.PosDef := hθ.1
/-- Process-noise covariance $S_w$ is positive definite on $\Theta$. -/
theorem FeasibleParams.covW_posDef {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny) :
    θ.covW.PosDef := hθ.2.1
/-- Measurement-noise covariance $S_v$ is positive definite on $\Theta$. -/
theorem FeasibleParams.covV_posDef {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny) :
    θ.covV.PosDef := hθ.2.2

/-- The feasible cone $\Theta$ is convex over $\mathbb{R}$. -/
theorem convex_feasibleParams : Convex ℝ (FeasibleParams nx nu ny) := by
  rw [convex_iff_forall_pos]
  exact fun _ h₁ _ h₂ _ _ ha hb _ ↦ ⟨(h₁.1.smul ha).add (h₂.1.smul hb),
    (h₁.2.1.smul ha).add (h₂.2.1.smul hb), (h₁.2.2.smul ha).add (h₂.2.2.smul hb)⟩

/-- The feasible parameter cone $\Theta$ is open in the ambient parameter space $\mathbb{V}$. -/
theorem isOpen_feasibleParams [Finite nx] [Finite ny] : IsOpen (FeasibleParams nx nu ny) :=
  (Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage
    (show Continuous ParamSpace.symCovX0 from by unfold ParamSpace.symCovX0; fun_prop)).inter
    ((Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage
      (show Continuous ParamSpace.symCovW from by unfold ParamSpace.symCovW; fun_prop)).inter
      (Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage
        (show Continuous ParamSpace.symCovV from by unfold ParamSpace.symCovV; fun_prop)))

/-- Continuous linear equivalence between $(A, B)$ and $M = [A, B]$. -/
def packMatMEquiv :
    (Matrix nx nx ℝ × Matrix nx nu ℝ) ≃L[ℝ] Matrix nx (nx ⊕ nu) ℝ where
  toFun p := packMatM p.1 p.2
  map_add' _ _ := by ext _ (_ | _) <;> rfl
  map_smul' _ _ := by ext _ (_ | _) <;> rfl
  invFun M := (M.toCols₁, M.toCols₂)
  left_inv _ := by ext <;> rfl
  right_inv := Matrix.fromCols_toCols
  continuous_toFun := continuous_matrix fun i j ↦ by
    cases j <;> simp only [packMatM, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr] <;>
      fun_prop
  continuous_invFun := Continuous.prodMk
    (continuous_matrix fun i j ↦ continuous_id.matrix_elem i (Sum.inl j))
    (continuous_matrix fun i j ↦ continuous_id.matrix_elem i (Sum.inr j))

@[simp, grind =] theorem packMatMEquiv_apply
    (p : Matrix nx nx ℝ × Matrix nx nu ℝ) : packMatMEquiv p = packMatM p.1 p.2 := rfl
@[simp, grind =] theorem packMatMEquiv_symm_apply
    (M : Matrix nx (nx ⊕ nu) ℝ) : packMatMEquiv.symm M = (M.toCols₁, M.toCols₂) := rfl

/-- Continuous linear equivalence between $(C_0, C, D)$ and $N = [C_0, C, D]$. -/
def packMatNEquiv :
    (Matrix ny nx ℝ × (nu → Matrix ny nx ℝ) × Matrix ny nu ℝ) ≃L[ℝ]
      Matrix ny ((nx ⊕ (nu × nx)) ⊕ nu) ℝ where
  toFun p := packMatN p.1 p.2.1 p.2.2
  map_add' _ _ := by ext _ ((_ | ⟨_, _⟩) | _) <;> rfl
  map_smul' _ _ := by ext _ ((_ | ⟨_, _⟩) | _) <;> rfl
  invFun N :=
    (N.toCols₁.toCols₁, (fun i ↦ Matrix.of fun r j ↦ N.toCols₁.toCols₂ r (i, j)), N.toCols₂)
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext _ ((_ | ⟨_, _⟩) | _) <;> rfl
  continuous_toFun := continuous_matrix fun r col ↦ by
    rcases col with ((j | ⟨i, j⟩) | k) <;>
      simp only [packMatN, packMatC, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
        Matrix.of_apply]
    · exact continuous_fst.matrix_elem r j
    · exact ((continuous_apply i).comp continuous_snd.fst).matrix_elem r j
    · exact continuous_snd.snd.matrix_elem r k
  continuous_invFun := Continuous.prodMk
    (continuous_matrix fun r j ↦ continuous_id.matrix_elem r (Sum.inl (Sum.inl j)))
    (Continuous.prodMk
      (continuous_pi fun i ↦ continuous_matrix fun r j ↦
        continuous_id.matrix_elem r (Sum.inl (Sum.inr (i, j))))
      (continuous_matrix fun r k ↦ continuous_id.matrix_elem r (Sum.inr k)))

@[simp, grind =] theorem packMatNEquiv_apply
    (p : Matrix ny nx ℝ × (nu → Matrix ny nx ℝ) × Matrix ny nu ℝ) :
    packMatNEquiv p = packMatN p.1 p.2.1 p.2.2 := rfl
@[simp, grind =] theorem packMatNEquiv_symm_apply
    (N : Matrix ny ((nx ⊕ (nu × nx)) ⊕ nu) ℝ) :
    packMatNEquiv.symm N =
      (N.toCols₁.toCols₁, (fun i ↦ Matrix.of fun r j ↦ N.toCols₁.toCols₂ r (i, j)), N.toCols₂) :=
  rfl

end ParamSpaceDefs

/-! ### 2. Linear State-Space Dynamics and Bilinear Observation Model -/

section Dynamics

variable {nx nu ny : Type*}

/-- Input-dependent observation matrix $\Xi(u_t) = C_0 + \sum_{i \in n_u} u_{t,i} C_i$. -/
def obsMatrix [Fintype nu] (C0 : Matrix ny nx ℝ) (C : nu → Matrix ny nx ℝ) (ut : nu → ℝ) :
    Matrix ny nx ℝ :=
  C0 + ∑ i : nu, ut i • C i

/-- Parameterized observation matrix $\Xi_t(\theta) = C_0 + \sum_{i \in n_u} u_{t,i} C_i$. -/
def ParamSpace.xiAt [Fintype nu] (θ : ParamSpace nx nu ny) (ut : nu → ℝ) : Matrix ny nx ℝ :=
  obsMatrix θ.matC0 θ.matC ut

/-- Kronecker-product vector $u \otimes x \in \mathbb{R}^{n_u \times n_x}$. -/
def kroneckerVec (u : nu → ℝ) (x : nx → ℝ) : nu × nx → ℝ := fun p ↦ u p.1 * x p.2

/-- Augmented dynamics regressor $[x_t^\top, u_t^\top]^\top \in \mathbb{R}^{n_x + n_u}$. -/
def augDynReg (xt : nx → ℝ) (ut : nu → ℝ) : nx ⊕ nu → ℝ := Sum.elim xt ut

/-- Augmented bilinear state-input regressor $[x_t^\top, (u_t \otimes x_t)^\top]^\top$. -/
def augObsStateReg (ut : nu → ℝ) (xt : nx → ℝ) : nx ⊕ (nu × nx) → ℝ :=
  Sum.elim xt (kroneckerVec ut xt)

/-- Full augmented observation regressor $[x_t^\top, (u_t \otimes x_t)^\top, u_t^\top]^\top$. -/
def augObsReg (ut : nu → ℝ) (xt : nx → ℝ) : (nx ⊕ (nu × nx)) ⊕ nu → ℝ :=
  Sum.elim (augObsStateReg ut xt) ut

theorem obsMatrix_def [Fintype nu] (C0 : Matrix ny nx ℝ) (C : nu → Matrix ny nx ℝ) (ut : nu → ℝ) :
    obsMatrix C0 C ut = C0 + ∑ i : nu, ut i • C i := rfl
theorem ParamSpace.xiAt_def [Fintype nu] (θ : ParamSpace nx nu ny) (ut : nu → ℝ) :
    θ.xiAt ut = obsMatrix θ.matC0 θ.matC ut := rfl
@[simp, grind =] theorem kroneckerVec_apply (u : nu → ℝ) (x : nx → ℝ) (i : nu) (j : nx) :
    kroneckerVec u x (i, j) = u i * x j := rfl
theorem augDynReg_def (xt : nx → ℝ) (ut : nu → ℝ) : augDynReg xt ut = Sum.elim xt ut := rfl
theorem augObsStateReg_def (ut : nu → ℝ) (xt : nx → ℝ) :
    augObsStateReg ut xt = Sum.elim xt (kroneckerVec ut xt) := rfl
theorem augObsReg_def (ut : nu → ℝ) (xt : nx → ℝ) :
    augObsReg ut xt = Sum.elim (augObsStateReg ut xt) ut := rfl

@[simp, grind =] theorem packMatM_mulVec_augDynReg [Fintype nx] [Fintype nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (xt : nx → ℝ) (ut : nu → ℝ) :
    packMatM A B *ᵥ augDynReg xt ut = A *ᵥ xt + B *ᵥ ut :=
  Matrix.fromCols_mulVec_sumElim A B xt ut

@[simp, grind =] theorem packMatC_mulVec_augObsStateReg [Fintype nx] [Fintype nu]
    (C0 : Matrix ny nx ℝ) (C : nu → Matrix ny nx ℝ) (ut : nu → ℝ) (xt : nx → ℝ) :
    packMatC C0 C *ᵥ augObsStateReg ut xt = obsMatrix C0 C ut *ᵥ xt := by
  rw [packMatC, augObsStateReg, Matrix.fromCols_mulVec_sumElim, obsMatrix, Matrix.add_mulVec]
  congr 1; ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, kroneckerVec_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem packMatN_mulVec_augObsReg [Fintype nx] [Fintype nu]
    (C0 : Matrix ny nx ℝ) (C : nu → Matrix ny nx ℝ) (D : Matrix ny nu ℝ)
    (ut : nu → ℝ) (xt : nx → ℝ) :
    packMatN C0 C D *ᵥ augObsReg ut xt = obsMatrix C0 C ut *ᵥ xt + D *ᵥ ut := by
  rw [packMatN, augObsReg, Matrix.fromCols_mulVec_sumElim, packMatC_mulVec_augObsStateReg]

/-- Single-step linear state transition $x_{k+1} = A x_k + B u_k + w_k$. -/
def stateStep [Fintype nx] [Fintype nu] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (xt : nx → ℝ) (ut : nu → ℝ) (wt : nx → ℝ) : nx → ℝ :=
  A *ᵥ xt + B *ᵥ ut + wt

/-- Single-step bilinear observation $y_t = \Xi(u_t) x_t + D u_t + v_t$. -/
def obsStep [Fintype nx] [Fintype nu] (C0 : Matrix ny nx ℝ) (C : nu → Matrix ny nx ℝ)
    (D : Matrix ny nu ℝ) (xt : nx → ℝ) (ut : nu → ℝ) (vt : ny → ℝ) : ny → ℝ :=
  obsMatrix C0 C ut *ᵥ xt + D *ᵥ ut + vt

theorem stateStep_def [Fintype nx] [Fintype nu] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (xt : nx → ℝ) (ut : nu → ℝ) (wt : nx → ℝ) : stateStep A B xt ut wt = A *ᵥ xt + B *ᵥ ut + wt :=
  rfl
theorem obsStep_def [Fintype nx] [Fintype nu] (C0 : Matrix ny nx ℝ) (C : nu → Matrix ny nx ℝ)
    (D : Matrix ny nu ℝ) (xt : nx → ℝ) (ut : nu → ℝ) (vt : ny → ℝ) :
    obsStep C0 C D xt ut vt = obsMatrix C0 C ut *ᵥ xt + D *ᵥ ut + vt := rfl

/-- Recursive state trajectory $x_t$ generated from $x_0$, inputs $u$, and process noise $w$. -/
def stateRollout [Fintype nx] [Fintype nu] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (x0 : nx → ℝ) (u : ℕ → nu → ℝ) (w : ℕ → nx → ℝ) : ℕ → nx → ℝ
  | 0 => x0
  | t + 1 => stateStep A B (stateRollout A B x0 u w t) (u t) (w t)

@[simp, grind =] theorem stateRollout_zero [Fintype nx] [Fintype nu] (A : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (x0 : nx → ℝ) (u : ℕ → nu → ℝ) (w : ℕ → nx → ℝ) :
    stateRollout A B x0 u w 0 = x0 := rfl
@[simp, grind =] theorem stateRollout_succ [Fintype nx] [Fintype nu] (A : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (x0 : nx → ℝ) (u : ℕ → nu → ℝ) (w : ℕ → nx → ℝ) (t : ℕ) :
    stateRollout A B x0 u w (t + 1) = stateStep A B (stateRollout A B x0 u w t) (u t) (w t) := rfl

/-- Closed-form unrolled state trajectory formula:
$x_t = A^t x_0 + \sum_{k=0}^{t-1} A^{t-1-k} B u_k + \sum_{k=0}^{t-1} A^{t-1-k} w_k$. -/
theorem stateRollout_eq [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (x0 : nx → ℝ)
    (u : ℕ → nu → ℝ) (w : ℕ → nx → ℝ) (t : ℕ) :
    stateRollout A B x0 u w t =
      (A ^ t) *ᵥ x0 + ∑ k ∈ Finset.range t, (A ^ (t - 1 - k)) *ᵥ (B *ᵥ u k) +
        ∑ k ∈ Finset.range t, (A ^ (t - 1 - k)) *ᵥ w k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [stateRollout_succ, stateStep, ih, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, ← pow_succ', Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec, Matrix.mulVec_sum]
    have hpow (v : ℕ → nx → ℝ) : (∑ k ∈ Finset.range t, A *ᵥ ((A ^ (t - 1 - k)) *ᵥ v k)) =
        ∑ k ∈ Finset.range t, (A ^ (t - k)) *ᵥ v k :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Matrix.mulVec_mulVec, ← pow_succ',
          show t - 1 - k + 1 = t - k by have := Finset.mem_range.mp hk; omega]
    rw [hpow (fun k ↦ B *ᵥ u k), hpow w]; abel

end Dynamics

/-! ### 3. Stacked Trajectory Means, Covariances, and Positive Definiteness -/

section TrajectoryStacking

/-- Flatten a time-indexed vector sequence `ι → α → ℝ` into a stacked vector `ι × α → ℝ`. -/
def stackVec {ι α : Type*} (v : ι → α → ℝ) : ι × α → ℝ := fun p ↦ v p.1 p.2
/-- Unflatten a stacked vector `ι × α → ℝ` into a time-indexed sequence `ι → α → ℝ`. -/
def unstackVec {ι α : Type*} (w : ι × α → ℝ) : ι → α → ℝ := fun t i ↦ w (t, i)
/-- Embed a coordinate function `ι → ℝ` into `EuclideanSpace ℝ ι`. -/
def toEuc {ι : Type*} (v : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 v
/-- Flatten and embed a trajectory `ι → α → ℝ` into `EuclideanSpace ℝ (ι × α)`. -/
def stackEuc {ι α : Type*} (v : ι → α → ℝ) : EuclideanSpace ℝ (ι × α) := toEuc (stackVec v)

theorem toEuc_def {ι : Type*} (v : ι → ℝ) : toEuc v = WithLp.toLp 2 v := rfl
theorem stackEuc_def {ι α : Type*} (v : ι → α → ℝ) : stackEuc v = toEuc (stackVec v) := rfl
@[simp, grind =] theorem stackVec_apply {ι α : Type*} (v : ι → α → ℝ) (t : ι) (i : α) :
    stackVec v (t, i) = v t i := rfl
@[simp, grind =] theorem unstackVec_apply {ι α : Type*} (w : ι × α → ℝ) (t : ι) (i : α) :
    unstackVec w t i = w (t, i) := rfl
@[simp, grind =] theorem unstackVec_stackVec {ι α : Type*} (v : ι → α → ℝ) :
    unstackVec (stackVec v) = v := rfl
@[simp, grind =] theorem stackVec_unstackVec {ι α : Type*} (w : ι × α → ℝ) :
    stackVec (unstackVec w) = w := rfl
@[simp, grind =] theorem toEuc_ofLp {ι : Type*} (x : EuclideanSpace ℝ ι) : toEuc x.ofLp = x := rfl
@[simp, grind =] theorem ofLp_toEuc {ι : Type*} (v : ι → ℝ) : (toEuc v).ofLp = v := rfl
@[simp, grind =] theorem ofLp_stackEuc {ι α : Type*} (v : ι → α → ℝ) :
    (stackEuc v).ofLp = stackVec v := rfl

end TrajectoryStacking

section TrajectoryBlocks

variable {nx nu ny : Type*}

/-- Block-diagonal observation operator
$\Xi(\theta) = \mathrm{diag}(\Xi_0(\theta), \dots, \Xi_{n_D-1}(\theta))$. -/
def obsBlockDiag [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    Matrix (Fin nD × ny) (Fin nD × nx) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then θ.xiAt (u p.1) p.2 q.2 else 0

/-- Observation operator extracting $x_0, \dots, x_{n_D-1}$ from $(x_0, \dots, x_{n_D})$ and
applying $\Xi_t(\theta)$. -/
def fullObsBlockDiag [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    Matrix (Fin nD × ny) (Fin (nD + 1) × nx) ℝ :=
  Matrix.of fun p q ↦ if Fin.castSucc p.1 = q.1 then θ.xiAt (u p.1) p.2 q.2 else 0

/-- Block-diagonal feedthrough matrix $\mathbf{D}(\theta) = I_{n_D} \otimes D$. -/
def feedthroughBlockDiag (θ : ParamSpace nx nu ny) (nD : ℕ) :
    Matrix (Fin nD × ny) (Fin nD × nu) ℝ :=
  (1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ θ.matD

/-- Conditional output trajectory mean
$\mu^{(\mathbf{y})}(\theta, \mathbf{x}) = \Xi(\theta)\mathbf{x} + \mathbf{D}(\theta)\mathbf{u}$. -/
def trajMeanY [Fintype nx] [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (x : Fin nD × nx → ℝ) : Fin nD × ny → ℝ :=
  obsBlockDiag θ u *ᵥ x + feedthroughBlockDiag θ nD *ᵥ stackVec u

/-- Output noise trajectory covariance $S^{(\mathbf{y})}(\theta) = I_{n_D} \otimes S_v$. -/
def trajCovY (θ : ParamSpace nx nu ny) (nD : ℕ) : Matrix (Fin nD × ny) (Fin nD × ny) ℝ :=
  (1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ θ.covV

@[simp, grind =] theorem obsBlockDiag_apply [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (p : Fin nD × ny) (q : Fin nD × nx) :
    obsBlockDiag θ u p q = if p.1 = q.1 then θ.xiAt (u p.1) p.2 q.2 else 0 := rfl
@[simp, grind =] theorem fullObsBlockDiag_apply [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (p : Fin nD × ny) (q : Fin (nD + 1) × nx) :
    fullObsBlockDiag θ u p q = if Fin.castSucc p.1 = q.1 then θ.xiAt (u p.1) p.2 q.2 else 0 := rfl
theorem feedthroughBlockDiag_def (θ : ParamSpace nx nu ny) (nD : ℕ) :
    feedthroughBlockDiag θ nD = (1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ θ.matD := rfl
theorem trajMeanY_def [Fintype nx] [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (x : Fin nD × nx → ℝ) :
    trajMeanY θ u x = obsBlockDiag θ u *ᵥ x + feedthroughBlockDiag θ nD *ᵥ stackVec u := rfl
theorem trajCovY_def (θ : ParamSpace nx nu ny) (nD : ℕ) :
    trajCovY θ nD = (1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ θ.covV := rfl

@[simp, grind =] theorem obsBlockDiag_mulVec_apply [Fintype nx] [Fintype nu] {nD : ℕ}
    (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (x : Fin nD × nx → ℝ) (t : Fin nD) (i : ny) :
    (obsBlockDiag θ u *ᵥ x) (t, i) = (θ.xiAt (u t) *ᵥ fun j ↦ x (t, j)) i := by
  simp [obsBlockDiag, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]

@[simp, grind =] theorem fullObsBlockDiag_mulVec_apply [Fintype nx] [Fintype nu] {nD : ℕ}
    (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (x : Fin (nD + 1) × nx → ℝ)
    (t : Fin nD) (i : ny) :
    (fullObsBlockDiag θ u *ᵥ x) (t, i) = (θ.xiAt (u t) *ᵥ fun j ↦ x (t.castSucc, j)) i := by
  simp [fullObsBlockDiag, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]

@[simp, grind =] theorem feedthroughBlockDiag_mulVec_stackVec [Fintype nu] {nD : ℕ}
    (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (t : Fin nD) (i : ny) :
    (feedthroughBlockDiag θ nD *ᵥ stackVec u) (t, i) = (θ.matD *ᵥ u t) i := by
  simp only [feedthroughBlockDiag, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  simp [ite_mul]

@[simp, grind =] theorem trajMeanY_apply [Fintype nx] [Fintype nu] {nD : ℕ}
    (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (x : Fin nD × nx → ℝ) (t : Fin nD) (i : ny) :
    trajMeanY θ u x (t, i) = (θ.xiAt (u t) *ᵥ (fun j ↦ x (t, j)) + θ.matD *ᵥ u t) i := by
  simp [trajMeanY]

@[simp, grind =] theorem trajCovY_transpose (θ : ParamSpace nx nu ny) (nD : ℕ) :
    (trajCovY θ nD)ᵀ = trajCovY θ nD := by
  ext ⟨t, i⟩ ⟨s, j⟩
  simp only [trajCovY, Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]
  rw [← Matrix.transpose_apply θ.covV i j, θ.covV_transpose]

/-- Output noise covariance $S^{(\mathbf{y})}(\theta) = I_{n_D} \otimes S_v$ is positive definite
for all $\theta \in \Theta$ and $n_D \in \mathbb{N}$. -/
theorem trajCovY_posDef [Finite ny] {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (nD : ℕ) : (trajCovY θ nD).PosDef := by
  classical
  let _ := Fintype.ofFinite ny
  exact ((Matrix.PosDef.one (n := Fin nD) (R := ℝ)).posSemidef.kronecker
    hθ.2.2.posSemidef).posDef_iff_isUnit.mpr (Matrix.IsUnit.kronecker isUnit_one hθ.2.2.isUnit)

end TrajectoryBlocks

section TrajectoryMoments

variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx]

/-- State mean vector $\mu_t^{(\mathbf{x})}(\theta)$ at time $t \in \mathbb{N}$ for an infinite
input sequence. -/
def stateMeanAt [Fintype nu] (θ : ParamSpace nx nu ny) (u : ℕ → nu → ℝ) (t : ℕ) : nx → ℝ :=
  (θ.matA ^ t) *ᵥ θ.meanX0 + ∑ k ∈ Finset.range t, (θ.matA ^ (t - 1 - k)) *ᵥ (θ.matB *ᵥ u k)

/-- State mean vector $\mu_t^{(\mathbf{x})}(\theta)$ at time $t \le n_D$ from finite-horizon inputs
$u_0, \dots, u_{n_D - 1}$. -/
def finStateMeanAt [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (t : ℕ) : nx → ℝ :=
  (θ.matA ^ t) *ᵥ θ.meanX0 +
    ∑ k ∈ Finset.univ.filter (fun k : Fin nD ↦ k.1 < t),
      (θ.matA ^ (t - 1 - k.1)) *ᵥ (θ.matB *ᵥ u k)

theorem stateMeanAt_def [Fintype nu] (θ : ParamSpace nx nu ny) (u : ℕ → nu → ℝ) (t : ℕ) :
    stateMeanAt θ u t = (θ.matA ^ t) *ᵥ θ.meanX0 +
      ∑ k ∈ Finset.range t, (θ.matA ^ (t - 1 - k)) *ᵥ (θ.matB *ᵥ u k) := rfl
theorem finStateMeanAt_def [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (t : ℕ) : finStateMeanAt θ u t = (θ.matA ^ t) *ᵥ θ.meanX0 +
      ∑ k ∈ Finset.univ.filter (fun k : Fin nD ↦ k.1 < t),
        (θ.matA ^ (t - 1 - k.1)) *ᵥ (θ.matB *ᵥ u k) := rfl

@[simp, grind =] theorem finStateMeanAt_zero [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) : finStateMeanAt θ u 0 = θ.meanX0 := by simp [finStateMeanAt]

/-- One-step recursion $\mu_{t+1}^{(\mathbf{x})} = A \mu_t^{(\mathbf{x})} + B u_t$ for
$t \in \{0, \dots, n_D - 1\}$. -/
theorem finStateMeanAt_succ [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (t : Fin nD) :
    finStateMeanAt θ u (t.1 + 1) = θ.matA *ᵥ finStateMeanAt θ u t.1 + θ.matB *ᵥ u t := by
  rw [finStateMeanAt, finStateMeanAt, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
    Matrix.mulVec_sum]
  have hfilt : Finset.univ.filter (fun k : Fin nD ↦ k.1 < t.1 + 1) =
      insert t (Finset.univ.filter (fun k : Fin nD ↦ k.1 < t.1)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert (by simp)]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec]
  have hsum : (∑ k ∈ Finset.univ.filter (fun k : Fin nD ↦ k.1 < t.1),
        (θ.matA ^ (t.1 - k.1)) *ᵥ (θ.matB *ᵥ u k)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin nD ↦ k.1 < t.1),
        θ.matA *ᵥ ((θ.matA ^ (t.1 - 1 - k.1)) *ᵥ (θ.matB *ᵥ u k)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hlt : k.1 < t.1 := (Finset.mem_filter.mp hk).2
      simp only [← show t.1 - 1 - k.1 + 1 = t.1 - k.1 by omega, pow_succ', Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
  rw [hsum]; abel

/-- State covariance block $S_{t,s}^{(\mathbf{x})}(\theta) = A^t S_{x_0} (A^s)^\top +
\sum_{k=0}^{\min(s,t)-1} A^{t-1-k} S_w (A^{s-1-k})^\top$. -/
def stateCovBlock (θ : ParamSpace nx nu ny) (t s : ℕ) : Matrix nx nx ℝ :=
  (θ.matA ^ t) * θ.covX0 * (θ.matA ^ s)ᵀ +
    ∑ k ∈ Finset.range (min s t), (θ.matA ^ (t - 1 - k)) * θ.covW * (θ.matA ^ (s - 1 - k))ᵀ

theorem stateCovBlock_def (θ : ParamSpace nx nu ny) (t s : ℕ) :
    stateCovBlock θ t s = (θ.matA ^ t) * θ.covX0 * (θ.matA ^ s)ᵀ +
      ∑ k ∈ Finset.range (min s t), (θ.matA ^ (t - 1 - k)) * θ.covW * (θ.matA ^ (s - 1 - k))ᵀ :=
  rfl

@[simp, grind =] theorem stateCovBlock_zero_zero (θ : ParamSpace nx nu ny) :
    stateCovBlock θ 0 0 = θ.covX0 := by simp [stateCovBlock]

/-- Symmetry relation $(S_{t,s}^{(\mathbf{x})})^\top = S_{s,t}^{(\mathbf{x})}$ between state
covariance blocks. -/
theorem stateCovBlock_transpose (θ : ParamSpace nx nu ny) (t s : ℕ) :
    (stateCovBlock θ t s)ᵀ = stateCovBlock θ s t := by
  simp only [stateCovBlock, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    θ.covX0_transpose, Matrix.transpose_sum, θ.covW_transpose, min_comm, Matrix.mul_assoc]

/-- Cross-covariance propagation $S_{t+1,s}^{(\mathbf{x})} = A S_{t,s}^{(\mathbf{x})}$ for
$s \le t$. -/
theorem stateCovBlock_succ_left_of_le (θ : ParamSpace nx nu ny) {t s : ℕ} (hs : s ≤ t) :
    stateCovBlock θ (t + 1) s = θ.matA * stateCovBlock θ t s := by
  rw [stateCovBlock, stateCovBlock, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← pow_succ', min_eq_left hs, min_eq_left (Nat.le_succ_of_le hs), Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt : k < s := Finset.mem_range.mp hk
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_succ',
    show t - 1 - k + 1 = t + 1 - 1 - k by omega]

/-- Diagonal covariance propagation
$S_{t+1,t+1}^{(\mathbf{x})} = A S_{t,t}^{(\mathbf{x})} A^\top + S_w$. -/
theorem stateCovBlock_succ_diag (θ : ParamSpace nx nu ny) (t : ℕ) :
    stateCovBlock θ (t + 1) (t + 1) = θ.matA * stateCovBlock θ t t * θ.matAᵀ + θ.covW := by
  rw [stateCovBlock, stateCovBlock, min_self, min_self, Finset.sum_range_succ, Matrix.mul_add,
    Matrix.add_mul]
  have h0 : θ.matA * ((θ.matA ^ t) * θ.covX0 * (θ.matA ^ t)ᵀ) * θ.matAᵀ =
      (θ.matA ^ (t + 1)) * θ.covX0 * (θ.matA ^ (t + 1))ᵀ := by
    rw [pow_succ', Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have hsum : θ.matA * (∑ k ∈ Finset.range t,
        (θ.matA ^ (t - 1 - k)) * θ.covW * (θ.matA ^ (t - 1 - k))ᵀ) * θ.matAᵀ =
      ∑ k ∈ Finset.range t,
        (θ.matA ^ (t + 1 - 1 - k)) * θ.covW * (θ.matA ^ (t + 1 - 1 - k))ᵀ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlt : k < t := Finset.mem_range.mp hk
    rw [← show t - 1 - k + 1 = t + 1 - 1 - k by omega, pow_succ', Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [h0, hsum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one, add_assoc]

/-- Stacked $n_D$-step state trajectory mean $\mu^{(\mathbf{x})}(\theta)$. -/
def trajMeanX [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    Fin nD × nx → ℝ := stackVec fun t ↦ finStateMeanAt θ u t.1

/-- Stacked $n_D$-step state trajectory covariance $S^{(\mathbf{x})}(\theta)$. -/
def trajCovX (θ : ParamSpace nx nu ny) (nD : ℕ) : Matrix (Fin nD × nx) (Fin nD × nx) ℝ :=
  Matrix.of fun p q ↦ stateCovBlock θ p.1.1 q.1.1 p.2 q.2

/-- Stacked $(n_D + 1)$-step complete-data state mean vector for $(x_0, \dots, x_{n_D})$. -/
def fullTrajMeanX [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    Fin (nD + 1) × nx → ℝ := stackVec fun t ↦ finStateMeanAt θ u t.1

/-- Stacked $(n_D + 1)$-step complete-data state covariance matrix for $(x_0, \dots, x_{n_D})$. -/
def fullTrajCovX (θ : ParamSpace nx nu ny) (nD : ℕ) :
    Matrix (Fin (nD + 1) × nx) (Fin (nD + 1) × nx) ℝ :=
  Matrix.of fun p q ↦ stateCovBlock θ p.1.1 q.1.1 p.2 q.2

theorem trajMeanX_def [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    trajMeanX θ u = stackVec fun t ↦ finStateMeanAt θ u t.1 := rfl
theorem fullTrajMeanX_def [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    fullTrajMeanX θ u = stackVec fun t ↦ finStateMeanAt θ u t.1 := rfl
@[simp, grind =] theorem trajMeanX_apply [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (t : Fin nD) (i : nx) :
    trajMeanX θ u (t, i) = finStateMeanAt θ u t.1 i := rfl
@[simp, grind =] theorem fullTrajMeanX_apply [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (t : Fin (nD + 1)) (i : nx) :
    fullTrajMeanX θ u (t, i) = finStateMeanAt θ u t.1 i := rfl
@[simp, grind =] theorem trajCovX_apply (θ : ParamSpace nx nu ny) (nD : ℕ) (p q : Fin nD × nx) :
    trajCovX θ nD p q = stateCovBlock θ p.1.1 q.1.1 p.2 q.2 := rfl
@[simp, grind =] theorem fullTrajCovX_apply (θ : ParamSpace nx nu ny) (nD : ℕ)
    (p q : Fin (nD + 1) × nx) :
    fullTrajCovX θ nD p q = stateCovBlock θ p.1.1 q.1.1 p.2 q.2 := rfl

/-- Marginal output trajectory mean
$\Xi(\theta)\mu^{(\mathbf{x})}(\theta) + \mathbf{D}(\theta)\mathbf{u}$. -/
def marginalMeanY [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    Fin nD × ny → ℝ :=
  obsBlockDiag θ u *ᵥ trajMeanX θ u + feedthroughBlockDiag θ nD *ᵥ stackVec u

/-- Marginal output trajectory covariance
$F(\theta) = \Xi(\theta) S^{(\mathbf{x})}(\theta) \Xi(\theta)^\top + S^{(\mathbf{y})}(\theta)$. -/
def marginalCovY [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    Matrix (Fin nD × ny) (Fin nD × ny) ℝ :=
  obsBlockDiag θ u * trajCovX θ nD * (obsBlockDiag θ u)ᵀ + trajCovY θ nD

/-- Posterior precision matrix
$\Xi(\theta)^\top S^{(\mathbf{y})}(\theta)^{-1} \Xi(\theta) + S^{(\mathbf{x})}(\theta)^{-1}$. -/
def postPrecisionX [Fintype nu] [Fintype ny] [DecidableEq ny] {nD : ℕ}
    (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) : Matrix (Fin nD × nx) (Fin nD × nx) ℝ :=
  (obsBlockDiag θ u)ᵀ * (trajCovY θ nD)⁻¹ * obsBlockDiag θ u + (trajCovX θ nD)⁻¹

/-- Posterior state covariance $S_{\mathbf{q}}(\theta) =
(\Xi(\theta)^\top S^{(\mathbf{y})}(\theta)^{-1} \Xi(\theta) + S^{(\mathbf{x})}(\theta)^{-1})^{-1}$.
-/
def postCovX [Fintype nu] [Fintype ny] [DecidableEq ny] {nD : ℕ}
    (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) : Matrix (Fin nD × nx) (Fin nD × nx) ℝ :=
  (postPrecisionX θ u)⁻¹

theorem marginalMeanY_def [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    marginalMeanY θ u =
      obsBlockDiag θ u *ᵥ trajMeanX θ u + feedthroughBlockDiag θ nD *ᵥ stackVec u := rfl
theorem marginalCovY_def [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    marginalCovY θ u = obsBlockDiag θ u * trajCovX θ nD * (obsBlockDiag θ u)ᵀ + trajCovY θ nD := rfl
theorem postPrecisionX_def [Fintype nu] [Fintype ny] [DecidableEq ny] {nD : ℕ}
    (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) : postPrecisionX θ u =
      (obsBlockDiag θ u)ᵀ * (trajCovY θ nD)⁻¹ * obsBlockDiag θ u + (trajCovX θ nD)⁻¹ := rfl
theorem postCovX_def [Fintype nu] [Fintype ny] [DecidableEq ny] {nD : ℕ}
    (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) : postCovX θ u = (postPrecisionX θ u)⁻¹ := rfl

/-- Projecting the $(n_D + 1)$-step state covariance through `fullObsBlockDiag` coincides with the
$n_D$-step observation covariance block. -/
theorem fullObsBlockDiag_mul_fullTrajCovX_mul_transpose [Fintype nu] {nD : ℕ}
    (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    fullObsBlockDiag θ u * fullTrajCovX θ nD * (fullObsBlockDiag θ u)ᵀ =
      obsBlockDiag θ u * trajCovX θ nD * (obsBlockDiag θ u)ᵀ := by
  have hL (t : Fin nD) (i : ny) (r : Fin (nD + 1)) (k : nx) :
      (fullObsBlockDiag θ u * fullTrajCovX θ nD) (t, i) (r, k) =
        ∑ j : nx, θ.xiAt (u t) i j * stateCovBlock θ t.1 r.1 j k := by
    simp only [Matrix.mul_apply, fullObsBlockDiag_apply, fullTrajCovX_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t.castSucc] <;> [simp [Fin.val_castSucc];
      (intro _ _ hr; simp [hr.symm]); simp]
  have hR (t : Fin nD) (i : ny) (r : Fin nD) (k : nx) :
      (obsBlockDiag θ u * trajCovX θ nD) (t, i) (r, k) =
        ∑ j : nx, θ.xiAt (u t) i j * stateCovBlock θ t.1 r.1 j k := by
    simp only [Matrix.mul_apply, obsBlockDiag_apply, trajCovX_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t] <;> [simp; (intro _ _ hr; simp [hr.symm]); simp]
  ext ⟨t, i⟩ ⟨s, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [hL, hR, Matrix.transpose_apply, fullObsBlockDiag_apply, obsBlockDiag_apply]
  rw [Finset.sum_eq_single s.castSucc, Finset.sum_eq_single s] <;>
    [simp [Fin.val_castSucc]; (intro _ _ hr; simp [hr.symm]); simp;
      (intro _ _ hr; simp [hr.symm]); simp]

private lemma posDef_fromBlocks_innovation {α β : Type*} [Fintype α] [Finite β]
    {S : Matrix α α ℝ} {R : Matrix β β ℝ} (hS : S.PosDef) (hR : R.PosDef) (H : Matrix β α ℝ) :
    (Matrix.fromBlocks S (S * Hᵀ) (H * S) (H * S * Hᵀ + R)).PosDef := by
  classical
  let _ := Fintype.ofFinite β
  let _ := hS.isUnit.invertible
  have hSsym : Sᵀ = S := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS.1
  have hBH : (S * Hᵀ)ᴴ = H * S := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, hSsym]
  have hschur : H * S * Hᵀ + R - (S * Hᵀ)ᴴ * S⁻¹ * (S * Hᵀ) = R := by
    rw [hBH, Matrix.mul_assoc H S S⁻¹,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit),
      Matrix.mul_one, ← Matrix.mul_assoc H S Hᵀ, add_sub_cancel_left]
  have hM : Matrix.fromBlocks S (S * Hᵀ) (H * S) (H * S * Hᵀ + R) =
      Matrix.fromBlocks S (S * Hᵀ) (S * Hᵀ)ᴴ (H * S * Hᵀ + R) := by rw [hBH]
  rw [hM]
  refine ((hS.fromBlocks₁₁ (S * Hᵀ) (H * S * Hᵀ + R)).mpr
    (hschur.symm ▸ hR.posSemidef)).posDef_iff_det_ne_zero.mpr ?_
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hschur]
  exact mul_ne_zero hS.det_pos.ne' hR.det_pos.ne'

private lemma stateTrajCov_posDef {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) :
    ∀ m : ℕ, (Matrix.of fun p q : Fin m × nx ↦ stateCovBlock θ p.1.1 q.1.1 p.2 q.2).PosDef
  | 0 => Matrix.PosDef.of_dotProduct_mulVec_pos (by ext ⟨t, _⟩ _; exact Fin.elim0 t)
      (fun _ hv ↦ False.elim (hv (by ext ⟨t, _⟩; exact Fin.elim0 t)))
  | 1 => by
      let e : nx ≃ Fin 1 × nx := ⟨fun i ↦ (0, i), Prod.snd, fun _ ↦ rfl,
        fun ⟨_, _⟩ ↦ Prod.ext (Subsingleton.elim _ _) rfl⟩
      rw [show (Matrix.of fun p q : Fin 1 × nx ↦ stateCovBlock θ p.1.1 q.1.1 p.2 q.2) =
        θ.covX0.submatrix e.symm e.symm by
        ext ⟨t, i⟩ ⟨s, j⟩; rw [Subsingleton.elim t 0, Subsingleton.elim s 0]; simp [e]]
      exact hθ.1.submatrix e.symm.injective
  | m + 2 => by
      let S := Matrix.of fun p q : Fin (m + 1) × nx ↦ stateCovBlock θ p.1.1 q.1.1 p.2 q.2
      let H : Matrix nx (Fin (m + 1) × nx) ℝ :=
        Matrix.of fun i q ↦ if q.1 = Fin.last m then θ.matA i q.2 else 0
      have hHS : H * S = Matrix.of fun i q ↦ stateCovBlock θ (m + 1) q.1.1 i q.2 := by
        ext i ⟨s, j⟩
        rw [Matrix.of_apply, stateCovBlock_succ_left_of_le θ (Nat.le_of_lt_succ s.2)]
        simp only [H, S, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (Fin.last m)] <;> [simp; (intro _ _ hr; simp [hr]); simp]
      have hSHt : S * Hᵀ = (H * S)ᵀ := by
        rw [Matrix.transpose_mul, show Sᵀ = S by
          ext p q; exact congrFun (congrFun (stateCovBlock_transpose θ q.1.1 p.1.1) p.2) q.2]
      have hHSHt : H * S * Hᵀ + θ.covW = stateCovBlock θ (m + 1) (m + 1) := by
        rw [stateCovBlock_succ_diag θ m]; congr 1; ext i j
        simp only [hHS, H, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (Fin.last m)]
        · simp only [Fin.val_last, ↓reduceIte]
          rw [stateCovBlock_succ_left_of_le θ (le_refl m)]; rfl
        · intro _ _ hr; simp [hr]
        · simp
      let e : Fin (m + 2) × nx ≃ (Fin (m + 1) × nx) ⊕ nx :=
        { toFun := fun ⟨t, i⟩ ↦ if ht : t.1 < m + 1 then Sum.inl (⟨t.1, ht⟩, i) else Sum.inr i
          invFun := Sum.elim (fun ⟨s, i⟩ ↦ (s.castSucc, i)) (fun i ↦ (Fin.last (m + 1), i))
          left_inv := fun ⟨t, i⟩ ↦ by
            by_cases ht : t.1 < m + 1
            · simp [ht]
            · simp only [ht, ↓reduceDIte, Sum.elim_inr]
              exact Prod.ext (Fin.ext (by dsimp [Fin.last]; omega)) rfl
          right_inv := by
            rintro (⟨s, i⟩ | i)
            · simp [s.isLt]
            · simp }
      have hsub : (Matrix.of fun p q : Fin (m + 2) × nx ↦ stateCovBlock θ p.1.1 q.1.1 p.2 q.2) =
          (Matrix.fromBlocks S (S * Hᵀ) (H * S) (H * S * Hᵀ + θ.covW)).submatrix e e := by
        ext ⟨t, i⟩ ⟨s, j⟩; simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk]
        by_cases ht : t.1 < m + 1 <;> by_cases hs : s.1 < m + 1
        · simp [ht, hs, S]
        · have hs_eq : s.1 = m + 1 := by omega
          simp only [ht, hs, ↓reduceDIte, Matrix.fromBlocks_apply₁₂, hSHt, hHS,
            Matrix.transpose_apply, Matrix.of_apply]
          rw [hs_eq]
          exact (congrFun (congrFun (stateCovBlock_transpose θ (m + 1) t.1) i) j).symm
        · have ht_eq : t.1 = m + 1 := by omega
          simp only [ht, hs, ↓reduceDIte, Matrix.fromBlocks_apply₂₁, hHS, Matrix.of_apply]
          rw [ht_eq]
        · have ht_eq : t.1 = m + 1 := by omega
          have hs_eq : s.1 = m + 1 := by omega
          simp only [ht, hs, ↓reduceDIte, Matrix.fromBlocks_apply₂₂, hHSHt, Matrix.of_apply]
          rw [ht_eq, hs_eq]
      rw [hsub]
      exact (posDef_fromBlocks_innovation (stateTrajCov_posDef hθ (m + 1)) hθ.2.1 H).submatrix
        e.injective

/-- Stacked $n_D$-step state covariance $S^{(\mathbf{x})}(\theta)$ is positive definite for all
$\theta \in \Theta$ and $n_D \in \mathbb{N}$. -/
theorem trajCovX_posDef {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny) (nD : ℕ) :
    (trajCovX θ nD).PosDef := stateTrajCov_posDef hθ nD

/-- Complete-data $(n_D + 1)$-step state covariance is positive definite for all
$\theta \in \Theta$ and $n_D \in \mathbb{N}$. -/
theorem fullTrajCovX_posDef {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny) (nD : ℕ) :
    (fullTrajCovX θ nD).PosDef := stateTrajCov_posDef hθ (nD + 1)

/-- Marginal output covariance $\Xi(\theta) S^{(\mathbf{x})}(\theta) \Xi(\theta)^\top +
S^{(\mathbf{y})}(\theta)$ is positive definite on $\Theta$. -/
theorem marginalCovY_posDef [Fintype nu] [Finite ny] {nD : ℕ}
    {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) :
    (marginalCovY θ u).PosDef := by
  rw [marginalCovY, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.posSemidef_add
    ((trajCovX_posDef hθ nD).posSemidef.mul_mul_conjTranspose_same (obsBlockDiag θ u))
    (trajCovY_posDef hθ nD)

/-- Posterior precision matrix $\Xi(\theta)^\top S^{(\mathbf{y})}(\theta)^{-1} \Xi(\theta) +
S^{(\mathbf{x})}(\theta)^{-1}$ is positive definite on $\Theta$. -/
theorem postPrecisionX_posDef [Fintype nu] [Fintype ny] [DecidableEq ny] {nD : ℕ}
    {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) :
    (postPrecisionX θ u).PosDef := by
  rw [postPrecisionX, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.posSemidef_add
    ((trajCovY_posDef hθ nD).inv.posSemidef.conjTranspose_mul_mul_same (obsBlockDiag θ u))
    (trajCovX_posDef hθ nD).inv

/-- Posterior state covariance $S_{\mathbf{q}}(\theta)$ is positive definite on $\Theta$. -/
theorem postCovX_posDef [Fintype nu] [Fintype ny] [DecidableEq ny] {nD : ℕ}
    {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) :
    (postCovX θ u).PosDef := (postPrecisionX_posDef hθ u).inv

@[simp, grind =] theorem trajCovX_transpose (θ : ParamSpace nx nu ny) (nD : ℕ) :
    (trajCovX θ nD)ᵀ = trajCovX θ nD := by
  ext p q; exact congrFun (congrFun (stateCovBlock_transpose θ q.1.1 p.1.1) p.2) q.2

@[simp, grind =] theorem fullTrajCovX_transpose (θ : ParamSpace nx nu ny) (nD : ℕ) :
    (fullTrajCovX θ nD)ᵀ = fullTrajCovX θ nD := by
  ext p q; exact congrFun (congrFun (stateCovBlock_transpose θ q.1.1 p.1.1) p.2) q.2

@[simp, grind =] theorem marginalCovY_transpose [Fintype nu] {nD : ℕ}
    (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    (marginalCovY θ u)ᵀ = marginalCovY θ u := by
  simp [marginalCovY, Matrix.mul_assoc]

@[simp, grind =] theorem postPrecisionX_transpose [Fintype nu] [Fintype ny] [DecidableEq ny]
    {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    (postPrecisionX θ u)ᵀ = postPrecisionX θ u := by
  simp [postPrecisionX, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

@[simp, grind =] theorem postCovX_transpose [Fintype nu] [Fintype ny] [DecidableEq ny] {nD : ℕ}
    (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    (postCovX θ u)ᵀ = postCovX θ u := by
  simp [postCovX, Matrix.transpose_nonsing_inv]

end TrajectoryMoments

/-! ### 4. Multivariate Gaussian Laws, Densities, and Maximum Likelihood Objective -/

section CompleteDataMoments

variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]

/-- Joint mean vector of the complete data $(\mathbf{x}_{0:n_D}, \mathbf{y}_{0:n_D-1})$. -/
def completeDataMean {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    EuclideanSpace ℝ ((Fin (nD + 1) × nx) ⊕ (Fin nD × ny)) :=
  toEuc (Sum.elim (fullTrajMeanX θ u) (marginalMeanY θ u))

/-- Joint covariance matrix of the complete data $(\mathbf{x}_{0:n_D}, \mathbf{y}_{0:n_D-1})$. -/
def completeDataCov {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    Matrix ((Fin (nD + 1) × nx) ⊕ (Fin nD × ny)) ((Fin (nD + 1) × nx) ⊕ (Fin nD × ny)) ℝ :=
  Matrix.fromBlocks (fullTrajCovX θ nD) (fullTrajCovX θ nD * (fullObsBlockDiag θ u)ᵀ)
    (fullObsBlockDiag θ u * fullTrajCovX θ nD) (marginalCovY θ u)

theorem completeDataMean_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    completeDataMean θ u = toEuc (Sum.elim (fullTrajMeanX θ u) (marginalMeanY θ u)) := rfl
theorem completeDataCov_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    completeDataCov θ u = Matrix.fromBlocks (fullTrajCovX θ nD)
      (fullTrajCovX θ nD * (fullObsBlockDiag θ u)ᵀ)
      (fullObsBlockDiag θ u * fullTrajCovX θ nD) (marginalCovY θ u) := rfl

/-- Joint covariance of complete data $(\mathbf{x}_{0:n_D}, \mathbf{y}_{0:n_D-1})$ is positive
definite on $\Theta$. -/
theorem completeDataCov_posDef [Finite ny] {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) :
    (completeDataCov θ u).PosDef := by
  classical
  let _ := Fintype.ofFinite ny
  rw [completeDataCov, marginalCovY, ← fullObsBlockDiag_mul_fullTrajCovX_mul_transpose]
  exact posDef_fromBlocks_innovation (fullTrajCovX_posDef hθ nD) (trajCovY_posDef hθ nD)
    (fullObsBlockDiag θ u)

end CompleteDataMoments

section StatePriorLaws

variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]

/-- Prior $n_D$-step state trajectory Gaussian law
$\mathcal{N}(\mu^{(\mathbf{x})}(\theta), S^{(\mathbf{x})}(\theta))$. -/
def statePriorLaw {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    Measure (EuclideanSpace ℝ (Fin nD × nx)) :=
  multivariateGaussian (toEuc (trajMeanX θ u)) (trajCovX θ nD)

/-- Real Lebesgue density $p(\mathbf{x} \mid \theta, \mathbf{u})$ of the $n_D$-step state
trajectory. -/
def statePriorPDF {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (x : EuclideanSpace ℝ (Fin nD × nx)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (toEuc (trajMeanX θ u)) (trajCovX θ nD) x

/-- Prior $(n_D + 1)$-step state trajectory Gaussian law for $(x_0, \dots, x_{n_D})$. -/
def fullStatePriorLaw {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    Measure (EuclideanSpace ℝ (Fin (nD + 1) × nx)) :=
  multivariateGaussian (toEuc (fullTrajMeanX θ u)) (fullTrajCovX θ nD)

/-- Prior $(n_D + 1)$-step state trajectory Gaussian density. -/
def fullStatePriorPDF {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (x : EuclideanSpace ℝ (Fin (nD + 1) × nx)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (toEuc (fullTrajMeanX θ u)) (fullTrajCovX θ nD) x

theorem statePriorLaw_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    statePriorLaw θ u = multivariateGaussian (toEuc (trajMeanX θ u)) (trajCovX θ nD) := rfl
theorem statePriorPDF_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (x : EuclideanSpace ℝ (Fin nD × nx)) : statePriorPDF θ u x =
      TauCeti.Probability.multivariateGaussianPDFReal (toEuc (trajMeanX θ u)) (trajCovX θ nD) x :=
  rfl
theorem fullStatePriorLaw_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    fullStatePriorLaw θ u = multivariateGaussian (toEuc (fullTrajMeanX θ u)) (fullTrajCovX θ nD) :=
  rfl
theorem fullStatePriorPDF_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (x : EuclideanSpace ℝ (Fin (nD + 1) × nx)) : fullStatePriorPDF θ u x =
      TauCeti.Probability.multivariateGaussianPDFReal (toEuc (fullTrajMeanX θ u))
        (fullTrajCovX θ nD) x := rfl

end StatePriorLaws

section OutputCondLaws

variable {nx nu ny : Type*} [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq ny]

/-- Conditional output Gaussian law
$\mathcal{N}(\mu^{(\mathbf{y})}(\theta, \mathbf{x}), S^{(\mathbf{y})}(\theta))$. -/
def outputCondLaw {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (x : EuclideanSpace ℝ (Fin nD × nx)) : Measure (EuclideanSpace ℝ (Fin nD × ny)) :=
  multivariateGaussian (toEuc (trajMeanY θ u x.ofLp)) (trajCovY θ nD)

/-- Real Lebesgue density $p(\mathbf{y} \mid \mathbf{x}, \theta, \mathbf{u})$ of the output
trajectory given the states. -/
def outputCondPDF {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (x : EuclideanSpace ℝ (Fin nD × nx)) (y : EuclideanSpace ℝ (Fin nD × ny)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (toEuc (trajMeanY θ u x.ofLp)) (trajCovY θ nD) y

theorem outputCondLaw_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (x : EuclideanSpace ℝ (Fin nD × nx)) :
    outputCondLaw θ u x = multivariateGaussian (toEuc (trajMeanY θ u x.ofLp)) (trajCovY θ nD) := rfl
theorem outputCondPDF_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (x : EuclideanSpace ℝ (Fin nD × nx)) (y : EuclideanSpace ℝ (Fin nD × ny)) :
    outputCondPDF θ u x y = TauCeti.Probability.multivariateGaussianPDFReal
      (toEuc (trajMeanY θ u x.ofLp)) (trajCovY θ nD) y := rfl

end OutputCondLaws

section GaussianLawsAndML

variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]

/-- Marginal output Gaussian law
$\mathcal{N}(\Xi(\theta)\mu^{(\mathbf{x})}(\theta) + \mathbf{D}(\theta)\mathbf{u}, F(\theta))$. -/
def marginalOutputLaw {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    Measure (EuclideanSpace ℝ (Fin nD × ny)) :=
  multivariateGaussian (toEuc (marginalMeanY θ u)) (marginalCovY θ u)

/-- Closed-form marginal output Gaussian density. -/
def marginalOutputPDF {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : EuclideanSpace ℝ (Fin nD × ny)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (toEuc (marginalMeanY θ u)) (marginalCovY θ u) y

/-- Marginal output likelihood $p(\mathbf{y} \mid \theta, \mathbf{u})$ defined as the Lebesgue
integral over $\mathbb{R}^{n_D n_x}$. -/
def marginalLikelihood {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin nD × nx), outputCondPDF θ u x (stackEuc y) * statePriorPDF θ u x

/-- Joint complete-data Gaussian law on $(\mathbf{x}_{0:n_D}, \mathbf{y}_{0:n_D-1})$. -/
def completeDataLaw {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    Measure (EuclideanSpace ℝ ((Fin (nD + 1) × nx) ⊕ (Fin nD × ny))) :=
  multivariateGaussian (completeDataMean θ u) (completeDataCov θ u)

/-- Joint complete-data Gaussian Lebesgue density
$p(\mathbf{x}_{0:n_D}, \mathbf{y} \mid \theta, \mathbf{u})$. -/
def completeDataPDF {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (z : EuclideanSpace ℝ ((Fin (nD + 1) × nx) ⊕ (Fin nD × ny))) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (completeDataMean θ u) (completeDataCov θ u) z

/-- Conditional posterior state mean
$\mathbb{E}[\mathbf{x}_{0:n_D} \mid \mathbf{y}, \hat{\theta}, \mathbf{u}]$. -/
def posteriorStateMean {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : EuclideanSpace ℝ (Fin (nD + 1) × nx) :=
  (completeDataMean θ u).gaussianCondMean (completeDataCov θ u) (stackEuc y)

/-- Conditional posterior state covariance
$\mathrm{Cov}(\mathbf{x}_{0:n_D} \mid \mathbf{y}, \hat{\theta}, \mathbf{u})$. -/
def posteriorStateCov {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    Matrix (Fin (nD + 1) × nx) (Fin (nD + 1) × nx) ℝ :=
  (completeDataCov θ u).gaussianCondCov

/-- Conditional posterior state covariance is positive definite on $\Theta$. -/
theorem posteriorStateCov_posDef {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) :
    (posteriorStateCov θ u).PosDef :=
  (completeDataCov_posDef hθ u).gaussianCondCov

/-- Conditional posterior state Gaussian law
$p(\mathbf{x}_{0:n_D} \mid \mathbf{y}, \hat{\theta}, \mathbf{u})$. -/
def posteriorStateLaw {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : Measure (EuclideanSpace ℝ (Fin (nD + 1) × nx)) :=
  multivariateGaussian (posteriorStateMean θ u y) (posteriorStateCov θ u)

/-- Conditional posterior state Gaussian density
$p(\mathbf{x}_{0:n_D} \mid \mathbf{y}, \hat{\theta}, \mathbf{u})$. -/
def posteriorStatePDF {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (x : EuclideanSpace ℝ (Fin (nD + 1) × nx)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (posteriorStateMean θ u y)
    (posteriorStateCov θ u) x

/-- Maximum likelihood cost function $J(\theta)$ on $\Theta$. -/
def mlCost {nD : ℕ} (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (θ : ParamSpace nx nu ny) : ℝ :=
  let r := feedthroughBlockDiag θ nD *ᵥ stackVec u - stackVec y +
    obsBlockDiag θ u *ᵥ trajMeanX θ u
  Real.log (postPrecisionX θ u).det + Real.log (trajCovX θ nD).det +
    Real.log (trajCovY θ nD).det + r ⬝ᵥ ((marginalCovY θ u)⁻¹ *ᵥ r)

/-- Extended-real maximum likelihood objective $J : \mathbb{V} \to \overline{\mathbb{R}}$ taking
value `mlCost u y θ` on $\Theta$ and $+\infty$ outside $\Theta$. -/
def mlCostEReal {nD : ℕ} (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (θ : ParamSpace nx nu ny) : EReal := by
  classical exact if θ ∈ FeasibleParams nx nu ny then (mlCost u y θ : EReal) else ⊤

theorem marginalOutputLaw_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    marginalOutputLaw θ u = multivariateGaussian (toEuc (marginalMeanY θ u)) (marginalCovY θ u) :=
  rfl
theorem marginalOutputPDF_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : EuclideanSpace ℝ (Fin nD × ny)) : marginalOutputPDF θ u y =
      TauCeti.Probability.multivariateGaussianPDFReal (toEuc (marginalMeanY θ u))
        (marginalCovY θ u) y := rfl
theorem marginalLikelihood_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : marginalLikelihood θ u y =
      ∫ x : EuclideanSpace ℝ (Fin nD × nx),
        outputCondPDF θ u x (stackEuc y) * statePriorPDF θ u x := rfl
theorem completeDataLaw_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    completeDataLaw θ u = multivariateGaussian (completeDataMean θ u) (completeDataCov θ u) := rfl
theorem completeDataPDF_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (z : EuclideanSpace ℝ ((Fin (nD + 1) × nx) ⊕ (Fin nD × ny))) : completeDataPDF θ u z =
      TauCeti.Probability.multivariateGaussianPDFReal (completeDataMean θ u)
        (completeDataCov θ u) z := rfl
theorem posteriorStateMean_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : posteriorStateMean θ u y =
      (completeDataMean θ u).gaussianCondMean (completeDataCov θ u) (stackEuc y) := rfl
theorem posteriorStateCov_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    posteriorStateCov θ u = (completeDataCov θ u).gaussianCondCov := rfl
theorem posteriorStateLaw_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) :
    posteriorStateLaw θ u y = multivariateGaussian (posteriorStateMean θ u y)
      (posteriorStateCov θ u) := rfl
theorem posteriorStatePDF_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (x : EuclideanSpace ℝ (Fin (nD + 1) × nx)) : posteriorStatePDF θ u y x =
      TauCeti.Probability.multivariateGaussianPDFReal (posteriorStateMean θ u y)
        (posteriorStateCov θ u) x := rfl
theorem mlCost_def {nD : ℕ} (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (θ : ParamSpace nx nu ny) :
    mlCost u y θ =
      let r := feedthroughBlockDiag θ nD *ᵥ stackVec u - stackVec y +
        obsBlockDiag θ u *ᵥ trajMeanX θ u
      Real.log (postPrecisionX θ u).det + Real.log (trajCovX θ nD).det +
        Real.log (trajCovY θ nD).det + r ⬝ᵥ ((marginalCovY θ u)⁻¹ *ᵥ r) := rfl

@[simp, grind =] theorem mlCostEReal_of_mem {nD : ℕ} (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny) :
    mlCostEReal u y θ = (mlCost u y θ : EReal) := by classical simp [mlCostEReal, hθ]
@[simp, grind =] theorem mlCostEReal_of_not_mem {nD : ℕ} (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) {θ : ParamSpace nx nu ny} (hθ : θ ∉ FeasibleParams nx nu ny) :
    mlCostEReal u y θ = ⊤ := by classical simp [mlCostEReal, hθ]

end GaussianLawsAndML

/-! ### 5. Persistent-Excitation Conditions and Span Equivalences -/

section Excitation

variable {nu ny : Type*}

private lemma matrix_rank_eq_card_iff_span_cols_eq_top {m : Type*} [Fintype m]
    {nD : ℕ} (M : Matrix m (Fin nD) ℝ) :
    M.rank = Fintype.card m ↔ Submodule.span ℝ (Set.range fun t : Fin nD ↦ M.col t) = ⊤ := by
  rw [Matrix.rank, Matrix.range_mulVecLin]
  have hfin : Module.finrank ℝ (m → ℝ) = Fintype.card m := Module.finrank_pi ℝ
  exact ⟨fun h ↦ Submodule.eq_top_of_finrank_eq (h.trans hfin.symm),
    fun h ↦ by rw [h, finrank_top, hfin]⟩

private lemma matrix_rank_eq_card_iff_surjective_mulVecLin {m : Type*} [Fintype m]
    {nD : ℕ} (M : Matrix m (Fin nD) ℝ) :
    M.rank = Fintype.card m ↔ Function.Surjective M.mulVecLin := by
  rw [matrix_rank_eq_card_iff_span_cols_eq_top, ← Matrix.range_mulVecLin, LinearMap.range_eq_top]

private lemma matrix_rank_eq_card_iff_transpose_mulVec_eq_zero {m : Type*} [Fintype m]
    {nD : ℕ} (M : Matrix m (Fin nD) ℝ) :
    M.rank = Fintype.card m ↔ ∀ z : m → ℝ, Mᵀ *ᵥ z = 0 → z = 0 := by
  rw [← Matrix.rank_transpose, Matrix.rank, ← Matrix.ker_mulVecLin_eq_bot_iff]
  have hdim := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  rw [Module.finrank_pi ℝ] at hdim
  exact ⟨fun hr ↦ Submodule.finrank_eq_zero.mp (by omega),
    fun hk ↦ by rw [hk, finrank_bot] at hdim; omega⟩

/-- Augmented input matrix
$\begin{bmatrix} 1 & \cdots & 1 \\ u_0 & \cdots & u_{n_D-1} \end{bmatrix} \in
\mathbb{R}^{(1 + n_u) \times n_D}$. -/
def inputAugMatrix {nD : ℕ} (u : Fin nD → nu → ℝ) : Matrix (Unit ⊕ nu) (Fin nD) ℝ :=
  Matrix.of fun r t ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (u t) r

/-- Persistent-excitation condition requiring full row rank
$\mathrm{rank}([1; u_t]_{t=0}^{n_D-1}) = n_u + 1$ of the augmented input sequence. -/
def InputExcitation [Fintype nu] {nD : ℕ} (u : Fin nD → nu → ℝ) : Prop :=
  (inputAugMatrix u).rank = Fintype.card nu + 1

@[simp, grind =] theorem inputAugMatrix_apply {nD : ℕ} (u : Fin nD → nu → ℝ)
    (r : Unit ⊕ nu) (t : Fin nD) : inputAugMatrix u r t = Sum.elim (fun _ ↦ (1 : ℝ)) (u t) r := rfl
theorem inputExcitation_def [Fintype nu] {nD : ℕ} (u : Fin nD → nu → ℝ) :
    InputExcitation u ↔ (inputAugMatrix u).rank = Fintype.card nu + 1 := Iff.rfl

/-- Full row rank of the augmented input matrix implies $n_u + 1 \le n_D$. -/
theorem InputExcitation.card_add_one_le_horizon [Fintype nu] {nD : ℕ}
    {u : Fin nD → nu → ℝ} (hu : InputExcitation u) : Fintype.card nu + 1 ≤ nD := by
  have hle : (inputAugMatrix u).rank ≤ Fintype.card (Fin nD) := Matrix.rank_le_card_width _
  rw [InputExcitation] at hu; rw [Fintype.card_fin] at hle; omega

/-- Full row rank of the augmented input matrix implies $1 \le n_D$. -/
theorem InputExcitation.one_le_horizon [Fintype nu] {nD : ℕ}
    {u : Fin nD → nu → ℝ} (hu : InputExcitation u) : 1 ≤ nD :=
  le_trans (Nat.le_add_left 1 _) hu.card_add_one_le_horizon

/-- Input excitation holds if and only if `(inputAugMatrix u).mulVecLin` is surjective. -/
theorem inputExcitation_iff_surjective_mulVecLin [Fintype nu] {nD : ℕ} (u : Fin nD → nu → ℝ) :
    InputExcitation u ↔ Function.Surjective (inputAugMatrix u).mulVecLin := by
  have hcard : Fintype.card (Unit ⊕ nu) = Fintype.card nu + 1 := by
    rw [Fintype.card_sum, Fintype.card_unit, add_comm]
  rw [InputExcitation, ← hcard, matrix_rank_eq_card_iff_surjective_mulVecLin]

/-- Input excitation holds if and only if `(inputAugMatrix u)ᵀ *ᵥ z = 0 → z = 0`. -/
theorem inputExcitation_iff_transpose_mulVec_eq_zero [Fintype nu] {nD : ℕ} (u : Fin nD → nu → ℝ) :
    InputExcitation u ↔ ∀ z : Unit ⊕ nu → ℝ, (inputAugMatrix u)ᵀ *ᵥ z = 0 → z = 0 := by
  have hcard : Fintype.card (Unit ⊕ nu) = Fintype.card nu + 1 := by
    rw [Fintype.card_sum, Fintype.card_unit, add_comm]
  rw [InputExcitation, ← hcard, matrix_rank_eq_card_iff_transpose_mulVec_eq_zero]

/-- Set of consecutive input variations $\{u_{t+1} - u_t : 0 \le t < n_D - 1\}$. -/
def inputVariationSet {nD : ℕ} (u : Fin nD → nu → ℝ) : Set (nu → ℝ) :=
  {v : nu → ℝ | ∃ t : Fin (nD - 1), v = u ⟨t.1 + 1, by omega⟩ - u ⟨t.1, by omega⟩}

@[simp, grind =] theorem mem_inputVariationSet_iff {nD : ℕ} (u : Fin nD → nu → ℝ) (v : nu → ℝ) :
    v ∈ inputVariationSet u ↔
      ∃ t : Fin (nD - 1), v = u ⟨t.1 + 1, by omega⟩ - u ⟨t.1, by omega⟩ := Iff.rfl

/-- For a nonempty horizon ($1 \le n_D$), `InputExcitation u` holds if and only if the consecutive
input variations $u_1 - u_0, \dots, u_{n_D-1} - u_{n_D-2}$ span $\mathbb{R}^{n_u}$. -/
theorem inputExcitation_iff_span_variations_eq_top [Fintype nu] {nD : ℕ}
    (hnD : 1 ≤ nD) (u : Fin nD → nu → ℝ) :
    InputExcitation u ↔ Submodule.span ℝ (inputVariationSet u) = ⊤ := by
  let t0 : Fin nD := ⟨0, hnD⟩
  constructor
  · rw [inputExcitation_iff_surjective_mulVecLin, Submodule.eq_top_iff']
    intro hsurj y
    rcases hsurj (Sum.elim 0 y) with ⟨α, hα⟩
    have hsum0 : ∑ t : Fin nD, α t = 0 := by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using congrFun hα (Sum.inl ())
    have hy : ∑ t : Fin nD, α t • u t = y := by
      ext i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using
        congrFun hα (Sum.inr i)
    have hmem : ∀ (k : ℕ) (hk : k < nD),
        u ⟨k, hk⟩ - u t0 ∈ Submodule.span ℝ (inputVariationSet u) := by
      intro k; induction k with
      | zero => intro _; simp [t0]
      | succ k ih =>
        intro hk
        rw [show u ⟨k + 1, hk⟩ - u t0 = (u ⟨k + 1, hk⟩ - u ⟨k, by omega⟩) +
          (u ⟨k, by omega⟩ - u t0) by abel]
        exact add_mem (Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩) (ih (by omega))
    have hdecomp : y = ∑ t : Fin nD, α t • (u t - u t0) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum0, zero_smul, sub_zero, hy]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (hmem t.1 t.2)
  · rw [inputExcitation_iff_transpose_mulVec_eq_zero]
    intro hspan z hz
    have hrow (t : Fin nD) : z (Sum.inl ()) + u t ⬝ᵥ (z ∘ Sum.inr) = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hz t
    have hw_mem : z ∘ Sum.inr ∈ Submodule.span ℝ (inputVariationSet u) :=
      hspan ▸ Submodule.mem_top
    have hdot0 : (z ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inr) = 0 :=
      Submodule.span_induction (p := fun v _ ↦ v ⬝ᵥ (z ∘ Sum.inr) = 0)
        (by rintro _ ⟨s, rfl⟩
            rw [sub_dotProduct]; linarith [hrow ⟨s.1 + 1, by omega⟩, hrow ⟨s.1, by omega⟩])
        (zero_dotProduct _) (fun _ _ _ _ ha hb ↦ by rw [add_dotProduct, ha, hb, add_zero])
        (fun c _ _ ha ↦ by rw [smul_dotProduct, ha, smul_eq_mul, mul_zero]) hw_mem
    have hw0 : z ∘ Sum.inr = 0 := by
      ext i
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun j _ ↦ mul_self_nonneg (z (Sum.inr j))).mp hdot0 i (Finset.mem_univ i))
    have hc0 : z (Sum.inl ()) = 0 := by simpa [hw0] using hrow t0
    ext (u0 | i) <;> [exact u0.rec hc0; exact congrFun hw0 i]

/-- Input-output data matrix
$\begin{bmatrix} u_0 & \cdots & u_{n_D-1} \\ y_0 & \cdots & y_{n_D-1} \end{bmatrix} \in
\mathbb{R}^{(n_u + n_y) \times n_D}$. -/
def ioDataMatrix {nD : ℕ} (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    Matrix (nu ⊕ ny) (Fin nD) ℝ :=
  Matrix.of fun r t ↦ Sum.elim (u t) (y t) r

/-- Input-output excitation condition requiring full row rank
$\mathrm{rank}([u_t; y_t]_{t=0}^{n_D-1}) = n_u + n_y$. -/
def OutputExcitation [Fintype nu] [Fintype ny] {nD : ℕ}
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) : Prop :=
  (ioDataMatrix u y).rank = Fintype.card nu + Fintype.card ny

@[simp, grind =] theorem ioDataMatrix_apply {nD : ℕ} (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (r : nu ⊕ ny) (t : Fin nD) : ioDataMatrix u y r t = Sum.elim (u t) (y t) r := rfl
theorem outputExcitation_def [Fintype nu] [Fintype ny] {nD : ℕ}
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    OutputExcitation u y ↔ (ioDataMatrix u y).rank = Fintype.card nu + Fintype.card ny := Iff.rfl

/-- Input-output excitation holds if and only if `(ioDataMatrix u y)ᵀ *ᵥ z = 0 → z = 0`. -/
theorem outputExcitation_iff_transpose_mulVec_eq_zero [Fintype nu] [Fintype ny] {nD : ℕ}
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    OutputExcitation u y ↔ ∀ z : nu ⊕ ny → ℝ, (ioDataMatrix u y)ᵀ *ᵥ z = 0 → z = 0 := by
  rw [OutputExcitation, ← Fintype.card_sum, matrix_rank_eq_card_iff_transpose_mulVec_eq_zero]

/-- Input-output excitation holds if and only if the stacked vectors
$\{[u_t^\top, y_t^\top]^\top : 0 \le t < n_D\}$ span $\mathbb{R}^{n_u + n_y}$. -/
theorem outputExcitation_iff_span_eq_top [Fintype nu] [Fintype ny] {nD : ℕ}
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    OutputExcitation u y ↔
      Submodule.span ℝ (Set.range fun t : Fin nD ↦ Sum.elim (u t) (y t)) = ⊤ := by
  rw [OutputExcitation, ← Fintype.card_sum, matrix_rank_eq_card_iff_span_cols_eq_top]; rfl

end Excitation

end Papers.arxiv_2502_15667
