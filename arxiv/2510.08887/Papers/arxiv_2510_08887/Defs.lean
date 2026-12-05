/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Mingyao Cui, "Observation
   Matrix Design for Densifying MIMO Channel Estimation via 2D Ice Filling", arXiv:2510.08887
   (v1), https://arxiv.org/abs/2510.08887v1, DOI: https://doi.org/10.1109/TSP.2026.3657342. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_08887/README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for 2D Ice-Filling MIMO Observation Matrix Design

Canonical definitions for Zhang and Cui (*Observation Matrix Design for Densifying MIMO Channel
Estimation via 2D Ice Filling*, `arXiv:2510.08887v1`, DOI `10.1109/TSP.2026.3657342`).
All declarations live inside `namespace Papers.arxiv_2510_08887` using canonical `Mathlib`,
`TauCeti`, and `PaperLib` matrix, Kronecker, spectral, Euclidean-norm, Frobenius-norm, and
special-function carriers.

## Main declarations

- **Transceiver & observation matrices**: `obsMatrix`, `obsBlockMatrix`, `obsBlockAppend`,
  `prodFinSuccEquiv`, `noiseCovMatrix`, `jointChannelObsCov`, `lmmsePosteriorMean`,
  `lmmsePosteriorCov`, `posteriorKernel`, `channelMutualInfoNats`, `channelMutualInfoBits`,
  `whiteNoiseMIBits`.
- **Correlated Rayleigh channel & prior covariance**: `txKernel`, `rxKernel`,
  `correlatedChannelMatrix`, `posteriorEigenKernel`.
- **2D Ice Filling (Algorithms 1 & 2)**: `iceLevel`, `iceStep`, `eigSelObjective`,
  `eigSelReceiveList`, `topKIndicesFin`, `eigSelReceiveChoice`, `eigSelBestTx`, `eigSelChoice`,
  `updateEigenTable`, `greedy2DIFState`, `greedy2DIFPrecoder`, `greedy2DIFCombiner`.
- **TS-2DIF (Algorithm 3)**: `obsBlockSlice`, `unitModulusAnalogSet`, `tsFrobeniusObjective`,
  `tsDigitalUpdate`, `tsSurrogateMatrixJ`, `tsAnalogUpdate`, `tsPrecoderTargetVec`,
  `tsPrecoderUpdate`.
- **Kernel models (Section V.B)**: `ulaCenteredPos`, `laplaceSpatialKernel`,
  `besselSpatialKernel`, `compositeCoupledKernel`, `mlGaussianLogLik`, `adaptiveTxKernelStep`,
  `adaptiveRxKernelStep`.

## Source correspondence

- Transceiver & problem formulation (`sec:model`): equations `eqn:y_p`, `eqn:y`,
  `eq:channel_model`, `eq:postmean`, `eq:Entropy`.
- 2DIF (`sec:2DIF`): Algorithms `alg:2DIF`, `alg:TS_eig`, equations `lemma:Sigma_decomp`,
  `eq:Sigma_t`, `eq:Sigma_t_definition`, `eq:lambda_update`, `eq:problem_t+1_reorg`,
  `eq:lambda_update_new`.
- TS-2DIF (`sec:TS-2DIF`): Algorithm `alg:twostage`, equations `eq:P1`–`eq:vopt`.
- Kernels (`subsec:kernel_sel`): `laplaceSpatialKernel`, `besselSpatialKernel`, `eq:eta_opt`,
  `eq:flow`, `eq:kernel_learning`.

## Formalization Notes

None in this definitions module.
-/

@[expose] public section

open scoped ComplexOrder Kronecker Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2510_08887

/-! ### 1. Transceiver Model, Observation Matrices, LMMSE & Mutual Information -/

section Transceiver

/-- Per-pilot Kronecker observation matrix `X_q = v_q^* ⊗ W_q` of size `(N_T * N_R) × N_RF`,
indexed on `(Fin N_T × Fin N_R) × Fin N_RF` via `Fin 1 × Fin N_RF`. -/
def obsMatrix {N_T N_R N_RF : ℕ} (v : Fin N_T → ℂ) (W : Matrix (Fin N_R) (Fin N_RF) ℂ) :
    Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ :=
  ((Matrix.replicateCol (Fin 1) (star v)) ⊗ₖ W).submatrix id (fun j ↦ (0, j))

lemma obsMatrix_def {N_T N_R N_RF : ℕ} (v : Fin N_T → ℂ)
    (W : Matrix (Fin N_R) (Fin N_RF) ℂ) :
    obsMatrix v W =
      ((Matrix.replicateCol (Fin 1) (star v)) ⊗ₖ W).submatrix id (fun j ↦ (0, j)) := rfl

@[simp, grind =]
theorem obsMatrix_apply {N_T N_R N_RF : ℕ} (v : Fin N_T → ℂ)
    (W : Matrix (Fin N_R) (Fin N_RF) ℂ) (a : Fin N_T) (b : Fin N_R) (j : Fin N_RF) :
    obsMatrix v W (a, b) j = star (v a) * W b j := rfl

/-- Overall observation matrix `X̄_t = [X_1, …, X_t]` over `t` timeslots, indexed by
`(Fin N_T × Fin N_R) × (Fin t × Fin N_RF)`. -/
def obsBlockMatrix {N_T N_R N_RF t : ℕ}
    (v : Fin t → Fin N_T → ℂ) (W : Fin t → Matrix (Fin N_R) (Fin N_RF) ℂ) :
    Matrix (Fin N_T × Fin N_R) (Fin t × Fin N_RF) ℂ :=
  Matrix.of fun ij qk ↦ obsMatrix (v qk.1) (W qk.1) ij qk.2

lemma obsBlockMatrix_def {N_T N_R N_RF t : ℕ}
    (v : Fin t → Fin N_T → ℂ) (W : Fin t → Matrix (Fin N_R) (Fin N_RF) ℂ) :
    obsBlockMatrix v W = Matrix.of fun ij qk ↦ obsMatrix (v qk.1) (W qk.1) ij qk.2 := rfl

@[simp, grind =]
theorem obsBlockMatrix_apply {N_T N_R N_RF t : ℕ}
    (v : Fin t → Fin N_T → ℂ) (W : Fin t → Matrix (Fin N_R) (Fin N_RF) ℂ)
    (ij : Fin N_T × Fin N_R) (qk : Fin t × Fin N_RF) :
    obsBlockMatrix v W ij qk = obsMatrix (v qk.1) (W qk.1) ij qk.2 := rfl

/-- Equivalent block matrix `obsBlockMatrix` when restricting from `Fin (t + 1)` to `Fin t` and
concatenating the `(t + 1)`-th observation matrix. -/
def obsBlockAppend {N_T N_R N_RF t : ℕ}
    (Xbar : Matrix (Fin N_T × Fin N_R) (Fin t × Fin N_RF) ℂ)
    (Xnext : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ) :
    Matrix (Fin N_T × Fin N_R) ((Fin t × Fin N_RF) ⊕ Fin N_RF) ℂ :=
  Matrix.fromCols Xbar Xnext

lemma obsBlockAppend_def {N_T N_R N_RF t : ℕ}
    (Xbar : Matrix (Fin N_T × Fin N_R) (Fin t × Fin N_RF) ℂ)
    (Xnext : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ) :
    obsBlockAppend Xbar Xnext = Matrix.fromCols Xbar Xnext := rfl

@[simp, grind =]
theorem obsBlockAppend_apply_inl {N_T N_R N_RF t : ℕ}
    (Xbar : Matrix (Fin N_T × Fin N_R) (Fin t × Fin N_RF) ℂ)
    (Xnext : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ)
    (ij : Fin N_T × Fin N_R) (qk : Fin t × Fin N_RF) :
    obsBlockAppend Xbar Xnext ij (Sum.inl qk) = Xbar ij qk :=
  Matrix.fromCols_apply_inl Xbar Xnext ij qk

@[simp, grind =]
theorem obsBlockAppend_apply_inr {N_T N_R N_RF t : ℕ}
    (Xbar : Matrix (Fin N_T × Fin N_R) (Fin t × Fin N_RF) ℂ)
    (Xnext : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ)
    (ij : Fin N_T × Fin N_R) (k : Fin N_RF) :
    obsBlockAppend Xbar Xnext ij (Sum.inr k) = Xnext ij k :=
  Matrix.fromCols_apply_inr Xbar Xnext ij k

/-- Equivalence reindexing `(Fin (t + 1) × Fin N_RF)` as `(Fin t × Fin N_RF) ⊕ Fin N_RF`. -/
def prodFinSuccEquiv (t N_RF : ℕ) :
    (Fin (t + 1) × Fin N_RF) ≃ (Fin t × Fin N_RF) ⊕ Fin N_RF where
  toFun p := Fin.lastCases (Sum.inr p.2) (fun q ↦ Sum.inl (q, p.2)) p.1
  invFun s := match s with
    | Sum.inl (q, k) => (q.castSucc, k)
    | Sum.inr k => (Fin.last t, k)
  left_inv p := by
    rcases p with ⟨q, k⟩
    induction q using Fin.lastCases with
    | last => simp
    | cast q => simp
  right_inv s := by
    rcases s with ⟨q, k⟩ | k
    · simp
    · simp

lemma prodFinSuccEquiv_def (t N_RF : ℕ) :
    prodFinSuccEquiv t N_RF =
      { toFun := fun p ↦ Fin.lastCases (Sum.inr p.2) (fun q ↦ Sum.inl (q, p.2)) p.1
        invFun := fun s ↦ match s with
          | Sum.inl (q, k) => (q.castSucc, k)
          | Sum.inr k => (Fin.last t, k)
        left_inv := (prodFinSuccEquiv t N_RF).left_inv
        right_inv := (prodFinSuccEquiv t N_RF).right_inv } := rfl

@[simp, grind =]
theorem prodFinSuccEquiv_symm_inl (t N_RF : ℕ) (q : Fin t) (k : Fin N_RF) :
    (prodFinSuccEquiv t N_RF).symm (Sum.inl (q, k)) = (q.castSucc, k) := rfl

@[simp, grind =]
theorem prodFinSuccEquiv_symm_inr (t N_RF : ℕ) (k : Fin N_RF) :
    (prodFinSuccEquiv t N_RF).symm (Sum.inr k) = (Fin.last t, k) := rfl

/-- Colored noise covariance matrix `Ξ = σ^2 * blkdiag(W_1ᴴ W_1, …, W_Qᴴ W_Q)` indexed on
`Fin Q × Fin N_RF` (note Mathlib `Matrix.blockDiagonal` uses `(Fin N_RF × Fin Q)`, so we swap
coordinates explicitly via `Prod.swap`). -/
noncomputable def noiseCovMatrix {N_R N_RF Q : ℕ} (σsq : ℝ)
    (W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ) :
    Matrix (Fin Q × Fin N_RF) (Fin Q × Fin N_RF) ℂ :=
  (σsq : ℂ) • (Matrix.blockDiagonal fun q ↦ (W q)ᴴ * W q).submatrix Prod.swap Prod.swap

lemma noiseCovMatrix_def {N_R N_RF Q : ℕ} (σsq : ℝ)
    (W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ) :
    noiseCovMatrix σsq W =
      (σsq : ℂ) • (Matrix.blockDiagonal fun q ↦ (W q)ᴴ * W q).submatrix Prod.swap Prod.swap :=
  rfl

@[simp, grind =]
theorem noiseCovMatrix_apply {N_R N_RF Q : ℕ} (σsq : ℝ)
    (W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ) (q₁ q₂ : Fin Q) (k₁ k₂ : Fin N_RF) :
    noiseCovMatrix σsq W (q₁, k₁) (q₂, k₂) =
      if q₁ = q₂ then (σsq : ℂ) * ((W q₁)ᴴ * W q₁) k₁ k₂ else 0 := by
  classical
  simp only [noiseCovMatrix_def, Matrix.smul_apply, Matrix.submatrix_apply, Prod.swap_prod_mk,
    Matrix.blockDiagonal_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

/-- Joint complex covariance matrix of `(h, y)` where `y = Xᴴ h + z`, `h ~ CN(0, Σ_h)`,
`z ~ CN(0, Ξ)` independent of `h`. -/
noncomputable def jointChannelObsCov {α β : Type*} [Fintype α]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) :
    Matrix (α ⊕ β) (α ⊕ β) ℂ :=
  Matrix.fromBlocks SigmaH (SigmaH * X) (Xᴴ * SigmaH) (Xᴴ * SigmaH * X + Xi)

lemma jointChannelObsCov_def {α β : Type*} [Fintype α]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) :
    jointChannelObsCov SigmaH X Xi =
      Matrix.fromBlocks SigmaH (SigmaH * X) (Xᴴ * SigmaH) (Xᴴ * SigmaH * X + Xi) := rfl

@[simp, grind =]
theorem jointChannelObsCov_inl_inl {α β : Type*} [Fintype α]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) :
    (jointChannelObsCov SigmaH X Xi).toBlocks₁₁ = SigmaH := rfl

@[simp, grind =]
theorem jointChannelObsCov_inl_inr {α β : Type*} [Fintype α]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) :
    (jointChannelObsCov SigmaH X Xi).toBlocks₁₂ = SigmaH * X := rfl

@[simp, grind =]
theorem jointChannelObsCov_inr_inl {α β : Type*} [Fintype α]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) :
    (jointChannelObsCov SigmaH X Xi).toBlocks₂₁ = Xᴴ * SigmaH := rfl

@[simp, grind =]
theorem jointChannelObsCov_inr_inr {α β : Type*} [Fintype α]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) :
    (jointChannelObsCov SigmaH X Xi).toBlocks₂₂ = Xᴴ * SigmaH * X + Xi := rfl

/-- LMMSE / Gaussian posterior mean `μ_{h|y} = Σ_h X (Xᴴ Σ_h X + Ξ)⁻¹ y`. -/
noncomputable def lmmsePosteriorMean {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) (y : β → ℂ) : α → ℂ :=
  (SigmaH * X * (Xᴴ * SigmaH * X + Xi)⁻¹) *ᵥ y

lemma lmmsePosteriorMean_def {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) (y : β → ℂ) :
    lmmsePosteriorMean SigmaH X Xi y = (SigmaH * X * (Xᴴ * SigmaH * X + Xi)⁻¹) *ᵥ y := rfl

/-- LMMSE / Gaussian posterior covariance `Σ_{h|y} = Σ_h - Σ_h X (Xᴴ Σ_h X + Ξ)⁻¹ Xᴴ Σ_h`. -/
noncomputable def lmmsePosteriorCov {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) : Matrix α α ℂ :=
  SigmaH - SigmaH * X * (Xᴴ * SigmaH * X + Xi)⁻¹ * Xᴴ * SigmaH

lemma lmmsePosteriorCov_def {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) :
    lmmsePosteriorCov SigmaH X Xi =
      SigmaH - SigmaH * X * (Xᴴ * SigmaH * X + Xi)⁻¹ * Xᴴ * SigmaH := rfl

/-- Posterior kernel `Σ_t` given `t` orthonormal observations `X̄_t` under noise variance `σ^2`:
`Σ_t = Σ_h - Σ_h X̄_t (X̄_tᴴ Σ_h X̄_t + σ^2 I)⁻¹ X̄_tᴴ Σ_h`. -/
noncomputable def posteriorKernel {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (SigmaH : Matrix α α ℂ) (σsq : ℝ) (Xbar : Matrix α β ℂ) : Matrix α α ℂ :=
  lmmsePosteriorCov SigmaH Xbar ((σsq : ℂ) • (1 : Matrix β β ℂ))

lemma posteriorKernel_def {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (SigmaH : Matrix α α ℂ) (σsq : ℝ) (Xbar : Matrix α β ℂ) :
    posteriorKernel SigmaH σsq Xbar =
      lmmsePosteriorCov SigmaH Xbar ((σsq : ℂ) • (1 : Matrix β β ℂ)) := rfl

@[simp, grind =]
theorem posteriorKernel_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (SigmaH : Matrix α α ℂ) (σsq : ℝ) (Xbar : Matrix α β ℂ) :
    posteriorKernel SigmaH σsq Xbar =
      SigmaH - SigmaH * Xbar *
        (Xbarᴴ * SigmaH * Xbar + (σsq : ℂ) • (1 : Matrix β β ℂ))⁻¹ * Xbarᴴ * SigmaH := rfl

/-- Mutual information `I(y; h)` in nats: `log Re(det(I + Ξ⁻¹ Xᴴ Σ_h X))`. -/
noncomputable def channelMutualInfoNats {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) : ℝ :=
  Real.log ((1 + Xi⁻¹ * Xᴴ * SigmaH * X).det).re

lemma channelMutualInfoNats_def {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) :
    channelMutualInfoNats SigmaH X Xi =
      Real.log ((1 + Xi⁻¹ * Xᴴ * SigmaH * X).det).re := rfl

/-- Mutual information `I(y; h)` in bits (base-2 logarithm):
`log₂ Re(det(I + Ξ⁻¹ Xᴴ Σ_h X))`. -/
noncomputable def channelMutualInfoBits {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) : ℝ :=
  Real.logb 2 ((1 + Xi⁻¹ * Xᴴ * SigmaH * X).det).re

lemma channelMutualInfoBits_def {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) :
    channelMutualInfoBits SigmaH X Xi =
      Real.logb 2 ((1 + Xi⁻¹ * Xᴴ * SigmaH * X).det).re := rfl

/-- Mutual information formula with scalar white noise `σ^2 I` in bits. -/
noncomputable def whiteNoiseMIBits {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (Sigma : Matrix α α ℂ) (σsq : ℝ) (X : Matrix α β ℂ) : ℝ :=
  Real.logb 2 ((1 + ((σsq : ℂ)⁻¹ • (Xᴴ * Sigma * X))).det).re

lemma whiteNoiseMIBits_def {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (Sigma : Matrix α α ℂ) (σsq : ℝ) (X : Matrix α β ℂ) :
    whiteNoiseMIBits Sigma σsq X =
      Real.logb 2 ((1 + ((σsq : ℂ)⁻¹ • (Xᴴ * Sigma * X))).det).re := rfl

end Transceiver

/-! ### 2. Correlated Rayleigh Channel & Kernel Factorization -/

section ChannelModel

/-- Transmit-side channel kernel `Σ_T = (C_tx^{1/2})ᵀ R_tx^* (C_tx^{1/2})^*`. -/
noncomputable def txKernel {N_T : ℕ} (C_tx R_tx : Matrix (Fin N_T) (Fin N_T) ℂ) :
    Matrix (Fin N_T) (Fin N_T) ℂ :=
  (CFC.sqrt C_tx)ᵀ * R_tx.map star * (CFC.sqrt C_tx).map star

lemma txKernel_def {N_T : ℕ} (C_tx R_tx : Matrix (Fin N_T) (Fin N_T) ℂ) :
    txKernel C_tx R_tx = (CFC.sqrt C_tx)ᵀ * R_tx.map star * (CFC.sqrt C_tx).map star := rfl

/-- Receive-side channel kernel `Σ_R = C_rx^{1/2} R_rx (C_rx^{1/2})ᴴ`. -/
noncomputable def rxKernel {N_R : ℕ} (C_rx R_rx : Matrix (Fin N_R) (Fin N_R) ℂ) :
    Matrix (Fin N_R) (Fin N_R) ℂ :=
  CFC.sqrt C_rx * R_rx * (CFC.sqrt C_rx)ᴴ

lemma rxKernel_def {N_R : ℕ} (C_rx R_rx : Matrix (Fin N_R) (Fin N_R) ℂ) :
    rxKernel C_rx R_rx = CFC.sqrt C_rx * R_rx * (CFC.sqrt C_rx)ᴴ := rfl

/-- Correlated Rayleigh-fading MIMO channel matrix
`H = C_rx^{1/2} R_rx^{1/2} H_iid R_tx^{1/2} C_tx^{1/2}`. -/
noncomputable def correlatedChannelMatrix {N_R N_T : ℕ}
    (C_rx R_rx : Matrix (Fin N_R) (Fin N_R) ℂ)
    (C_tx R_tx : Matrix (Fin N_T) (Fin N_T) ℂ)
    (H_iid : Matrix (Fin N_R) (Fin N_T) ℂ) : Matrix (Fin N_R) (Fin N_T) ℂ :=
  CFC.sqrt C_rx * CFC.sqrt R_rx * H_iid * CFC.sqrt R_tx * CFC.sqrt C_tx

lemma correlatedChannelMatrix_def {N_R N_T : ℕ}
    (C_rx R_rx : Matrix (Fin N_R) (Fin N_R) ℂ)
    (C_tx R_tx : Matrix (Fin N_T) (Fin N_T) ℂ)
    (H_iid : Matrix (Fin N_R) (Fin N_T) ℂ) :
    correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid =
      CFC.sqrt C_rx * CFC.sqrt R_rx * H_iid * CFC.sqrt R_tx * CFC.sqrt C_tx := rfl

/-- Spectral decomposition outer product matrix `∑_{n_T, n_R} λ_{n_T, n_R} (a ⊗ b)(aᴴ ⊗ bᴴ)`
built from orthonormal eigenvector bases `a` and `b`. -/
noncomputable def posteriorEigenKernel {N_T N_R : ℕ}
    (a : Fin N_T → Fin N_T → ℂ) (b : Fin N_R → Fin N_R → ℂ)
    (lam : Fin N_T → Fin N_R → ℝ) :
    Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ :=
  ∑ i : Fin N_T, ∑ j : Fin N_R,
    (lam i j : ℂ) •
      Matrix.vecMulVec (fun p : Fin N_T × Fin N_R ↦ a i p.1 * b j p.2)
        (star fun p : Fin N_T × Fin N_R ↦ a i p.1 * b j p.2)

lemma posteriorEigenKernel_def {N_T N_R : ℕ}
    (a : Fin N_T → Fin N_T → ℂ) (b : Fin N_R → Fin N_R → ℂ)
    (lam : Fin N_T → Fin N_R → ℝ) :
    posteriorEigenKernel a b lam =
      ∑ i : Fin N_T, ∑ j : Fin N_R,
        (lam i j : ℂ) •
          Matrix.vecMulVec (fun p : Fin N_T × Fin N_R ↦ a i p.1 * b j p.2)
            (star fun p : Fin N_T × Fin N_R ↦ a i p.1 * b j p.2) := rfl

@[simp, grind =]
theorem posteriorEigenKernel_apply {N_T N_R : ℕ}
    (a : Fin N_T → Fin N_T → ℂ) (b : Fin N_R → Fin N_R → ℂ)
    (lam : Fin N_T → Fin N_R → ℝ) (i₁ i₂ : Fin N_T) (j₁ j₂ : Fin N_R) :
    posteriorEigenKernel a b lam (i₁, j₁) (i₂, j₂) =
      ∑ i : Fin N_T, ∑ j : Fin N_R,
        (lam i j : ℂ) * (a i i₁ * b j j₁) * star (a i i₂ * b j j₂) := by
  simp [posteriorEigenKernel_def, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_assoc]

end ChannelModel

/-! ### 3. Two-Dimensional Ice Filling (Algorithms 1 & 2) -/

section IceFilling

/-- Ice-level `σ^2 / λ` associated with noise variance `σsq` and eigenvalue `lam`. -/
noncomputable def iceLevel (σsq lam : ℝ) : ℝ := σsq / lam

lemma iceLevel_def (σsq lam : ℝ) : iceLevel σsq lam = σsq / lam := rfl

/-- 2DIF eigenvalue update rule `λ^{t+1} = λ^t σ^2 / (P λ^t + σ^2)` when selected. -/
noncomputable def iceStep (P σsq lam : ℝ) : ℝ := (lam * σsq) / (P * lam + σsq)

lemma iceStep_def (P σsq lam : ℝ) : iceStep P σsq lam = (lam * σsq) / (P * lam + σsq) := rfl

/-- Mutual-information increment objective `∑ k ∈ s, log₂(1 + P * lam n_T k / σ^2)` for
selecting a transmit mode `n_T` and a subset `s` of receive modes in `Fin N_R`. -/
noncomputable def eigSelObjective {N_T N_R : ℕ} (P σsq : ℝ)
    (lam : Fin N_T → Fin N_R → ℝ) (nT : Fin N_T) (s : Finset (Fin N_R)) : ℝ :=
  ∑ nR ∈ s, Real.logb 2 (1 + (P * lam nT nR) / σsq)

lemma eigSelObjective_def {N_T N_R : ℕ} (P σsq : ℝ)
    (lam : Fin N_T → Fin N_R → ℝ) (nT : Fin N_T) (s : Finset (Fin N_R)) :
    eigSelObjective P σsq lam nT s =
      ∑ nR ∈ s, Real.logb 2 (1 + (P * lam nT nR) / σsq) := rfl

/-- Descending tie-broken list of `Fin N_R` indices ordered by
`(row j < row i) ∨ (row i = row j ∧ i.1 ≤ j.1)` using `List.mergeSort`. -/
noncomputable def eigSelRowOrderList {N_R : ℕ} (row : Fin N_R → ℝ) : List (Fin N_R) :=
  (List.finRange N_R).mergeSort fun i j ↦
    @decide (row j < row i ∨ (row i = row j ∧ i.1 ≤ j.1)) (Classical.propDecidable _)

lemma eigSelRowOrderList_def {N_R : ℕ} (row : Fin N_R → ℝ) :
    eigSelRowOrderList row =
      (List.finRange N_R).mergeSort fun i j ↦
        @decide (row j < row i ∨ (row i = row j ∧ i.1 ≤ j.1)) (Classical.propDecidable _) := rfl

/-- Canonical top-`K` indices among `Fin N_R` maximizing a real-valued array `row`, obtained by
sorting `List.finRange N_R` in descending order of `(row i, -i.1)` and taking the first `K`. -/
noncomputable def topKIndicesFin {N_R : ℕ} (row : Fin N_R → ℝ) (K : ℕ) :
    Finset (Fin N_R) :=
  ((eigSelRowOrderList row).take K).toFinset

lemma topKIndicesFin_def {N_R : ℕ} (row : Fin N_R → ℝ) (K : ℕ) :
    topKIndicesFin row K = ((eigSelRowOrderList row).take K).toFinset := rfl

/-- Selected top-`N_RF` receive-mode subset `s_{n_T}` for a fixed transmit mode `n_T`. -/
noncomputable def eigSelReceiveChoice {N_T N_R : ℕ} (lam : Fin N_T → Fin N_R → ℝ)
    (N_RF : ℕ) (nT : Fin N_T) : Finset (Fin N_R) :=
  topKIndicesFin (lam nT) N_RF

lemma eigSelReceiveChoice_def {N_T N_R : ℕ} (lam : Fin N_T → Fin N_R → ℝ)
    (N_RF : ℕ) (nT : Fin N_T) :
    eigSelReceiveChoice lam N_RF nT = topKIndicesFin (lam nT) N_RF := rfl

/-- Linear search over `Fin N_T` selecting the transmit mode maximizing
`eigSelObjective P σsq lam nT (eigSelReceiveChoice lam N_RF nT)`. -/
noncomputable def eigSelBestTx {N_T N_R : ℕ} [NeZero N_T] (P σsq : ℝ)
    (lam : Fin N_T → Fin N_R → ℝ) (N_RF : ℕ) : Fin N_T :=
  Fin.foldl N_T
    (fun best nT ↦
      if eigSelObjective P σsq lam best (eigSelReceiveChoice lam N_RF best) <
          eigSelObjective P σsq lam nT (eigSelReceiveChoice lam N_RF nT)
      then nT else best)
    0

lemma eigSelBestTx_def {N_T N_R : ℕ} [NeZero N_T] (P σsq : ℝ)
    (lam : Fin N_T → Fin N_R → ℝ) (N_RF : ℕ) :
    eigSelBestTx P σsq lam N_RF =
      Fin.foldl N_T
        (fun best nT ↦
          if eigSelObjective P σsq lam best (eigSelReceiveChoice lam N_RF best) <
              eigSelObjective P σsq lam nT (eigSelReceiveChoice lam N_RF nT)
          then nT else best)
        0 := rfl

/-- Single-step greedy transmit-and-receive eigenmode selection `(n_T^opt, s_R^opt)` at eigenvalue
table `lam`. -/
noncomputable def eigSelChoice {N_T N_R : ℕ} [NeZero N_T] (P σsq : ℝ)
    (lam : Fin N_T → Fin N_R → ℝ) (N_RF : ℕ) : Fin N_T × Finset (Fin N_R) :=
  let nT := eigSelBestTx P σsq lam N_RF
  (nT, eigSelReceiveChoice lam N_RF nT)

lemma eigSelChoice_def {N_T N_R : ℕ} [NeZero N_T] (P σsq : ℝ)
    (lam : Fin N_T → Fin N_R → ℝ) (N_RF : ℕ) :
    eigSelChoice P σsq lam N_RF =
      (eigSelBestTx P σsq lam N_RF,
        eigSelReceiveChoice lam N_RF (eigSelBestTx P σsq lam N_RF)) := rfl

/-- One-timeslot update of the 2D eigenvalue table `λ^t ↦ λ^{t+1}` applying `iceStep P σsq` on the
selected transmit-and-receive eigenmodes. -/
noncomputable def updateEigenTable {N_T N_R : ℕ} (P σsq : ℝ)
    (lam : Fin N_T → Fin N_R → ℝ) (nT_opt : Fin N_T) (sR_opt : Finset (Fin N_R)) :
    Fin N_T → Fin N_R → ℝ :=
  fun nT nR ↦ if nT = nT_opt ∧ nR ∈ sR_opt then iceStep P σsq (lam nT nR) else lam nT nR

lemma updateEigenTable_def {N_T N_R : ℕ} (P σsq : ℝ)
    (lam : Fin N_T → Fin N_R → ℝ) (nT_opt : Fin N_T) (sR_opt : Finset (Fin N_R)) :
    updateEigenTable P σsq lam nT_opt sR_opt =
      fun nT nR ↦ if nT = nT_opt ∧ nR ∈ sR_opt then iceStep P σsq (lam nT nR) else lam nT nR :=
  rfl

@[simp, grind =]
theorem updateEigenTable_apply {N_T N_R : ℕ} (P σsq : ℝ)
    (lam : Fin N_T → Fin N_R → ℝ) (nT_opt : Fin N_T) (sR_opt : Finset (Fin N_R))
    (nT : Fin N_T) (nR : Fin N_R) :
    updateEigenTable P σsq lam nT_opt sR_opt nT nR =
      if nT = nT_opt ∧ nR ∈ sR_opt then iceStep P σsq (lam nT nR) else lam nT nR := rfl

/-- Greedy 2D ice-filling eigenvalue trajectory `(λ^t)` indexed by timeslot `t : ℕ` starting from
`lam₀`. -/
noncomputable def greedy2DIFState {N_T N_R : ℕ} [NeZero N_T] (P σsq : ℝ) (N_RF : ℕ)
    (lam₀ : Fin N_T → Fin N_R → ℝ) : ℕ → Fin N_T → Fin N_R → ℝ
  | 0 => lam₀
  | t + 1 =>
    let prev := greedy2DIFState P σsq N_RF lam₀ t
    let ch := eigSelChoice P σsq prev N_RF
    updateEigenTable P σsq prev ch.1 ch.2

@[simp, grind =]
theorem greedy2DIFState_zero {N_T N_R : ℕ} [NeZero N_T] (P σsq : ℝ) (N_RF : ℕ)
    (lam₀ : Fin N_T → Fin N_R → ℝ) :
    greedy2DIFState P σsq N_RF lam₀ 0 = lam₀ := rfl

@[simp, grind =]
theorem greedy2DIFState_succ {N_T N_R : ℕ} [NeZero N_T] (P σsq : ℝ) (N_RF : ℕ)
    (lam₀ : Fin N_T → Fin N_R → ℝ) (t : ℕ) :
    greedy2DIFState P σsq N_RF lam₀ (t + 1) =
      let prev := greedy2DIFState P σsq N_RF lam₀ t
      let ch := eigSelChoice P σsq prev N_RF
      updateEigenTable P σsq prev ch.1 ch.2 := rfl

/-- Ordered list of top `N_RF` receive indices selected for transmit mode `nT`. -/
noncomputable def eigSelReceiveList {N_T N_R : ℕ} (lam : Fin N_T → Fin N_R → ℝ)
    (N_RF : ℕ) (nT : Fin N_T) : List (Fin N_R) :=
  (eigSelRowOrderList (lam nT)).take N_RF

lemma eigSelReceiveList_def {N_T N_R : ℕ} (lam : Fin N_T → Fin N_R → ℝ)
    (N_RF : ℕ) (nT : Fin N_T) :
    eigSelReceiveList lam N_RF nT = (eigSelRowOrderList (lam nT)).take N_RF := rfl

/-- Greedy 2D ice-filling precoder `√P a_{n_T^{opt}}^*` at timeslot `t`. -/
noncomputable def greedy2DIFPrecoder {N_T N_R : ℕ} [NeZero N_T] (P σsq : ℝ) (N_RF : ℕ)
    (a : Fin N_T → Fin N_T → ℂ) (lam₀ : Fin N_T → Fin N_R → ℝ) (t : ℕ) : Fin N_T → ℂ :=
  let ch := eigSelChoice P σsq (greedy2DIFState P σsq N_RF lam₀ t) N_RF
  fun i ↦ (Real.sqrt P : ℂ) * star (a ch.1 i)

lemma greedy2DIFPrecoder_def {N_T N_R : ℕ} [NeZero N_T] (P σsq : ℝ) (N_RF : ℕ)
    (a : Fin N_T → Fin N_T → ℂ) (lam₀ : Fin N_T → Fin N_R → ℝ) (t : ℕ) :
    greedy2DIFPrecoder P σsq N_RF a lam₀ t =
      let ch := eigSelChoice P σsq (greedy2DIFState P σsq N_RF lam₀ t) N_RF
      fun i ↦ (Real.sqrt P : ℂ) * star (a ch.1 i) := rfl

/-- Greedy 2D ice-filling combiner `[b_{n_{R,1}}, …, b_{n_{R, N_RF}}]` at timeslot `t` when
`N_RF ≤ N_R`. -/
noncomputable def greedy2DIFCombiner {N_T N_R N_RF : ℕ} [NeZero N_T] (P σsq : ℝ)
    (b : Fin N_R → Fin N_R → ℂ) (lam₀ : Fin N_T → Fin N_R → ℝ) (t : ℕ)
    (hRF : N_RF ≤ N_R) : Matrix (Fin N_R) (Fin N_RF) ℂ :=
  let nT := eigSelBestTx P σsq (greedy2DIFState P σsq N_RF lam₀ t) N_RF
  let lst := eigSelReceiveList (greedy2DIFState P σsq N_RF lam₀ t) N_RF nT
  Matrix.of fun r k ↦
    if hk : k.1 < lst.length then b lst[k.1] r
    else b (Fin.castLE hRF k) r

lemma greedy2DIFCombiner_def {N_T N_R N_RF : ℕ} [NeZero N_T] (P σsq : ℝ)
    (b : Fin N_R → Fin N_R → ℂ) (lam₀ : Fin N_T → Fin N_R → ℝ) (t : ℕ)
    (hRF : N_RF ≤ N_R) :
    greedy2DIFCombiner P σsq b lam₀ t hRF =
      let nT := eigSelBestTx P σsq (greedy2DIFState P σsq N_RF lam₀ t) N_RF
      let lst := eigSelReceiveList (greedy2DIFState P σsq N_RF lam₀ t) N_RF nT
      Matrix.of fun r k ↦
        if hk : k.1 < lst.length then b lst[k.1] r
        else b (Fin.castLE hRF k) r := rfl

end IceFilling

/-! ### 4. Two-Stage Hybrid Transceiver Approximation -/

section TwoStage

/-- Block slice `X_{q, n} ∈ ℂ^{N_R × N_RF}` of an observation matrix
`X_q ∈ ℂ^{(N_T × N_R) × N_RF}`. -/
def obsBlockSlice {N_T N_R N_RF : ℕ}
    (Xq : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ) (n : Fin N_T) :
    Matrix (Fin N_R) (Fin N_RF) ℂ :=
  Matrix.of fun r k ↦ Xq (n, r) k

lemma obsBlockSlice_def {N_T N_R N_RF : ℕ}
    (Xq : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ) (n : Fin N_T) :
    obsBlockSlice Xq n = Matrix.of fun r k ↦ Xq (n, r) k := rfl

@[simp, grind =]
theorem obsBlockSlice_apply {N_T N_R N_RF : ℕ}
    (Xq : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ) (n : Fin N_T)
    (r : Fin N_R) (k : Fin N_RF) :
    obsBlockSlice Xq n r k = Xq (n, r) k := rfl

/-- Constant-modulus feasible set for analog combiners `|A_q(r, k)| = 1 / √N_R`. -/
def unitModulusAnalogSet (N_R N_RF : ℕ) : Set (Matrix (Fin N_R) (Fin N_RF) ℂ) :=
  {A | ∀ r k, ‖A r k‖ = 1 / Real.sqrt N_R}

lemma unitModulusAnalogSet_def (N_R N_RF : ℕ) :
    unitModulusAnalogSet N_R N_RF = {A | ∀ r k, ‖A r k‖ = 1 / Real.sqrt N_R} := rfl

@[simp, grind =]
theorem mem_unitModulusAnalogSet_iff {N_R N_RF : ℕ} (A : Matrix (Fin N_R) (Fin N_RF) ℂ) :
    A ∈ unitModulusAnalogSet N_R N_RF ↔ ∀ r k, ‖A r k‖ = 1 / Real.sqrt N_R := Iff.rfl

/-- Squared Frobenius norm objective `‖X_IF - v^* ⊗ (A D)‖_F^2` for hybrid transceiver fitting. -/
noncomputable def tsFrobeniusObjective {N_T N_R N_RF : ℕ}
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ)
    (v : Fin N_T → ℂ) (A : Matrix (Fin N_R) (Fin N_RF) ℂ)
    (D : Matrix (Fin N_RF) (Fin N_RF) ℂ) : ℝ :=
  ‖X_IF - obsMatrix v (A * D)‖ ^ 2

lemma tsFrobeniusObjective_def {N_T N_R N_RF : ℕ}
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ)
    (v : Fin N_T → ℂ) (A : Matrix (Fin N_R) (Fin N_RF) ℂ)
    (D : Matrix (Fin N_RF) (Fin N_RF) ℂ) :
    tsFrobeniusObjective X_IF v A D = ‖X_IF - obsMatrix v (A * D)‖ ^ 2 := rfl

/-- Least-squares digital combiner update `((1 / P) (Aᴴ A)⁻¹ Aᴴ) ∑_n v(n) X_{IF, n}`. -/
noncomputable def tsDigitalUpdate {N_T N_R N_RF : ℕ} (P : ℝ)
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ)
    (v : Fin N_T → ℂ) (A : Matrix (Fin N_R) (Fin N_RF) ℂ) :
    Matrix (Fin N_RF) (Fin N_RF) ℂ :=
  ((P : ℂ)⁻¹ • (Aᴴ * A)⁻¹ * Aᴴ) * ∑ n : Fin N_T, v n • obsBlockSlice X_IF n

lemma tsDigitalUpdate_def {N_T N_R N_RF : ℕ} (P : ℝ)
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ)
    (v : Fin N_T → ℂ) (A : Matrix (Fin N_R) (Fin N_RF) ℂ) :
    tsDigitalUpdate P X_IF v A =
      ((P : ℂ)⁻¹ • (Aᴴ * A)⁻¹ * Aᴴ) * ∑ n : Fin N_T, v n • obsBlockSlice X_IF n := rfl

/-- Surrogate target matrix `J = (∑_n v(n) X_{IF, n}) D⁻¹` for phase-only analog combining. -/
noncomputable def tsSurrogateMatrixJ {N_T N_R N_RF : ℕ}
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ)
    (v : Fin N_T → ℂ) (D : Matrix (Fin N_RF) (Fin N_RF) ℂ) :
    Matrix (Fin N_R) (Fin N_RF) ℂ :=
  (∑ n : Fin N_T, v n • obsBlockSlice X_IF n) * D⁻¹

lemma tsSurrogateMatrixJ_def {N_T N_R N_RF : ℕ}
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ)
    (v : Fin N_T → ℂ) (D : Matrix (Fin N_RF) (Fin N_RF) ℂ) :
    tsSurrogateMatrixJ X_IF v D = (∑ n : Fin N_T, v n • obsBlockSlice X_IF n) * D⁻¹ := rfl

/-- Phase-only analog combiner update `(1 / √N_R) exp(i ∠J(r, k))` with zero-entry fallback `1`. -/
noncomputable def tsAnalogUpdate {N_R N_RF : ℕ} (J : Matrix (Fin N_R) (Fin N_RF) ℂ) :
    Matrix (Fin N_R) (Fin N_RF) ℂ :=
  Matrix.of fun r k ↦
    ((1 / Real.sqrt N_R : ℝ) : ℂ) * if J r k = 0 then 1 else J r k / (‖J r k‖ : ℂ)

lemma tsAnalogUpdate_def {N_R N_RF : ℕ} (J : Matrix (Fin N_R) (Fin N_RF) ℂ) :
    tsAnalogUpdate J = Matrix.of fun r k ↦
      ((1 / Real.sqrt N_R : ℝ) : ℂ) * if J r k = 0 then 1 else J r k / (‖J r k‖ : ℂ) := rfl

@[simp, grind =]
theorem tsAnalogUpdate_apply {N_R N_RF : ℕ} (J : Matrix (Fin N_R) (Fin N_RF) ℂ)
    (r : Fin N_R) (k : Fin N_RF) :
    tsAnalogUpdate J r k =
      ((1 / Real.sqrt N_R : ℝ) : ℂ) * if J r k = 0 then 1 else J r k / (‖J r k‖ : ℂ) := rfl

/-- Slice-trace correlation vector `c(n) = Tr(X_{IF, n}ᴴ A D)` for precoder optimization. -/
noncomputable def tsPrecoderTargetVec {N_T N_R N_RF : ℕ}
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ)
    (A : Matrix (Fin N_R) (Fin N_RF) ℂ) (D : Matrix (Fin N_RF) (Fin N_RF) ℂ) : Fin N_T → ℂ :=
  fun n ↦ ((obsBlockSlice X_IF n)ᴴ * (A * D)).trace

lemma tsPrecoderTargetVec_def {N_T N_R N_RF : ℕ}
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ)
    (A : Matrix (Fin N_R) (Fin N_RF) ℂ) (D : Matrix (Fin N_RF) (Fin N_RF) ℂ) :
    tsPrecoderTargetVec X_IF A D = fun n ↦ ((obsBlockSlice X_IF n)ᴴ * (A * D)).trace := rfl

@[simp, grind =]
theorem tsPrecoderTargetVec_apply {N_T N_R N_RF : ℕ}
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ)
    (A : Matrix (Fin N_R) (Fin N_RF) ℂ) (D : Matrix (Fin N_RF) (Fin N_RF) ℂ)
    (n : Fin N_T) :
    tsPrecoderTargetVec X_IF A D n = ((obsBlockSlice X_IF n)ᴴ * (A * D)).trace := rfl

/-- Digital precoder update `(√P / ‖WithLp.toLp 2 c‖) • c` using the canonical Euclidean `ℓ₂`
norm on `EuclideanSpace ℂ (Fin N_T)`. -/
noncomputable def tsPrecoderUpdate {N_T : ℕ} (P : ℝ) (c : Fin N_T → ℂ) : Fin N_T → ℂ :=
  fun n ↦ ((Real.sqrt P / ‖WithLp.toLp 2 c‖ : ℝ) : ℂ) * c n

lemma tsPrecoderUpdate_def {N_T : ℕ} (P : ℝ) (c : Fin N_T → ℂ) :
    tsPrecoderUpdate P c = fun n ↦ ((Real.sqrt P / ‖WithLp.toLp 2 c‖ : ℝ) : ℂ) * c n := rfl

@[simp, grind =]
theorem tsPrecoderUpdate_apply {N_T : ℕ} (P : ℝ) (c : Fin N_T → ℂ) (n : Fin N_T) :
    tsPrecoderUpdate P c n = ((Real.sqrt P / ‖WithLp.toLp 2 c‖ : ℝ) : ℂ) * c n := rfl

end TwoStage

/-! ### 5. Spatial Kernel Models & Adaptive Kernel Updates -/

section Kernels

/-- Centered ULA index coordinates `n_N = [-(N-1)/2, -(N-3)/2, …, (N-1)/2]`. -/
noncomputable def ulaCenteredPos (N : ℕ) (i : Fin N) : ℝ :=
  (i : ℝ) - ((N : ℝ) - 1) / 2

lemma ulaCenteredPos_def (N : ℕ) (i : Fin N) :
    ulaCenteredPos N i = (i : ℝ) - ((N : ℝ) - 1) / 2 := rfl

/-- Laplace (Gaussian-squared-distance) spatial correlation kernel
`R_{La}(m, n) = exp(-η² (d/λ)² |u_m - u_n|²)` on arbitrary 1D coordinates `u`. -/
noncomputable def laplaceSpatialKernel {N : ℕ} (η dOverLambda : ℝ) (u : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun m n ↦ (Real.exp (-η ^ 2 * dOverLambda ^ 2 * (u m - u n) ^ 2) : ℂ)

lemma laplaceSpatialKernel_def {N : ℕ} (η dOverLambda : ℝ) (u : Fin N → ℝ) :
    laplaceSpatialKernel η dOverLambda u =
      Matrix.of fun m n ↦ (Real.exp (-η ^ 2 * dOverLambda ^ 2 * (u m - u n) ^ 2) : ℂ) := rfl

@[simp, grind =]
theorem laplaceSpatialKernel_apply {N : ℕ} (η dOverLambda : ℝ) (u : Fin N → ℝ)
    (m n : Fin N) :
    laplaceSpatialKernel η dOverLambda u m n =
      (Real.exp (-η ^ 2 * dOverLambda ^ 2 * (u m - u n) ^ 2) : ℂ) := rfl

/-- Bessel spatial correlation kernel `R_{Be}(m, n) = J₀(η (d/λ) |u_m - u_n|)` on arbitrary 1D
coordinates `u`. -/
noncomputable def besselSpatialKernel {N : ℕ} (η dOverLambda : ℝ) (u : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun m n ↦ (Real.besselJ 0 (η * dOverLambda * |u m - u n|) : ℂ)

lemma besselSpatialKernel_def {N : ℕ} (η dOverLambda : ℝ) (u : Fin N → ℝ) :
    besselSpatialKernel η dOverLambda u =
      Matrix.of fun m n ↦ (Real.besselJ 0 (η * dOverLambda * |u m - u n|) : ℂ) := rfl

@[simp, grind =]
theorem besselSpatialKernel_apply {N : ℕ} (η dOverLambda : ℝ) (u : Fin N → ℝ)
    (m n : Fin N) :
    besselSpatialKernel η dOverLambda u m n =
      (Real.besselJ 0 (η * dOverLambda * |u m - u n|) : ℂ) := rfl

/-- Composite channel kernel
`(C_tx^{1/2, T} R_T C_tx^{1/2, *}) ⊗ (C_rx^{1/2} R_R C_rx^{1/2, H})`. -/
noncomputable def compositeCoupledKernel {N_T N_R : ℕ}
    (C_tx R_T : Matrix (Fin N_T) (Fin N_T) ℂ) (C_rx R_R : Matrix (Fin N_R) (Fin N_R) ℂ) :
    Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ :=
  txKernel C_tx R_T ⊗ₖ rxKernel C_rx R_R

lemma compositeCoupledKernel_def {N_T N_R : ℕ}
    (C_tx R_T : Matrix (Fin N_T) (Fin N_T) ℂ) (C_rx R_R : Matrix (Fin N_R) (Fin N_R) ℂ) :
    compositeCoupledKernel C_tx R_T C_rx R_R = txKernel C_tx R_T ⊗ₖ rxKernel C_rx R_R := rfl

/-- Centered proper complex Gaussian log-likelihood `-(yᴴ Σ_Y⁻¹ y).re - |β| log π - log Re(det Σ_Y)`
for covariance hyperparameter estimation. -/
noncomputable def mlGaussianLogLik {β : Type*} [Fintype β] [DecidableEq β]
    (SigmaY : Matrix β β ℂ) (y : β → ℂ) : ℝ :=
  -(star y ⬝ᵥ SigmaY⁻¹ *ᵥ y).re - (Fintype.card β : ℝ) * Real.log Real.pi -
    Real.log SigmaY.det.re

lemma mlGaussianLogLik_def {β : Type*} [Fintype β] [DecidableEq β]
    (SigmaY : Matrix β β ℂ) (y : β → ℂ) :
    mlGaussianLogLik SigmaY y =
      -(star y ⬝ᵥ SigmaY⁻¹ *ᵥ y).re - (Fintype.card β : ℝ) * Real.log Real.pi -
        Real.log SigmaY.det.re := rfl

/-- Single-frame adaptive transmit kernel update
`((t_f - 1)/t_f) Σ̂_T^{(t_f - 1)} + (1 / (t_f N_R)) Ĥᵀ Ĥ^*`. -/
noncomputable def adaptiveTxKernelStep {N_R N_T : ℕ} (t_f : ℕ)
    (SigmaT_prev : Matrix (Fin N_T) (Fin N_T) ℂ)
    (H_hat : Matrix (Fin N_R) (Fin N_T) ℂ) : Matrix (Fin N_T) (Fin N_T) ℂ :=
  (((t_f - 1 : ℝ) / (t_f : ℝ) : ℝ) : ℂ) • SigmaT_prev +
    ((1 / ((t_f : ℝ) * (N_R : ℝ)) : ℝ) : ℂ) • (H_hatᵀ * H_hat.map star)

lemma adaptiveTxKernelStep_def {N_R N_T : ℕ} (t_f : ℕ)
    (SigmaT_prev : Matrix (Fin N_T) (Fin N_T) ℂ)
    (H_hat : Matrix (Fin N_R) (Fin N_T) ℂ) :
    adaptiveTxKernelStep t_f SigmaT_prev H_hat =
      (((t_f - 1 : ℝ) / (t_f : ℝ) : ℝ) : ℂ) • SigmaT_prev +
        ((1 / ((t_f : ℝ) * (N_R : ℝ)) : ℝ) : ℂ) • (H_hatᵀ * H_hat.map star) := rfl

/-- Single-frame adaptive receive kernel update
`((t_f - 1)/t_f) Σ̂_R^{(t_f - 1)} + (1 / (t_f N_T)) Ĥ Ĥᴴ`. -/
noncomputable def adaptiveRxKernelStep {N_R N_T : ℕ} (t_f : ℕ)
    (SigmaR_prev : Matrix (Fin N_R) (Fin N_R) ℂ)
    (H_hat : Matrix (Fin N_R) (Fin N_T) ℂ) : Matrix (Fin N_R) (Fin N_R) ℂ :=
  (((t_f - 1 : ℝ) / (t_f : ℝ) : ℝ) : ℂ) • SigmaR_prev +
    ((1 / ((t_f : ℝ) * (N_T : ℝ)) : ℝ) : ℂ) • (H_hat * H_hatᴴ)

lemma adaptiveRxKernelStep_def {N_R N_T : ℕ} (t_f : ℕ)
    (SigmaR_prev : Matrix (Fin N_R) (Fin N_R) ℂ)
    (H_hat : Matrix (Fin N_R) (Fin N_T) ℂ) :
    adaptiveRxKernelStep t_f SigmaR_prev H_hat =
      (((t_f - 1 : ℝ) / (t_f : ℝ) : ℝ) : ℂ) • SigmaR_prev +
        ((1 / ((t_f : ℝ) * (N_T : ℝ)) : ℝ) : ℂ) • (H_hat * H_hatᴴ) := rfl

end Kernels

end Papers.arxiv_2510_08887
