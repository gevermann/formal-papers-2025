module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ji Li, Chao Wang, "Efficient Diffusion
   Posterior Sampling for Noisy Inverse Problems", arXiv:2503.10237 (v1),
   https://arxiv.org/abs/2503.10237. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.SpecificLimits.RegularizedInverse
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Parameterized DDIM-like Guidance, MAP Regularization, Matrix Lemma, and Noiseless Limit

This module formalizes the parameterized DDIM-like conditional sampler, MAP quadratic
regularization, Conjugate Gradient applicability, regularized normal-matrix commutation, SVD
diagonalization, noiseless Moore–Penrose limit, null-space inpainting preservation, and VE-SDE
guidance under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_10237.ddimParamStep`, `Papers.arxiv_2503_10237.ddimParamStep_ode_zero`,
  `Papers.arxiv_2503_10237.ddimParamStep_cond_eq_twoStep`,
  `Papers.arxiv_2503_10237.ddimParamStep_cond_eq_postGuidance`: parameterized DDIM-like step,
  deterministic ODE specialization (`ξ = 0`), two-step decomposition, and post-guidance form.
* `Papers.arxiv_2503_10237.mapObjective`, `Papers.arxiv_2503_10237.regularizedNormalMatrix`,
  `Papers.arxiv_2503_10237.mapNormalMatrix`, `Papers.arxiv_2503_10237.mapClosedFormSol`,
  `Papers.arxiv_2503_10237.isStrictGlobalMin_mapClosedFormSol`,
  `Papers.arxiv_2503_10237.cgIterate_regularizedNormal_eq_mapClosedFormSol_sub`,
  `Papers.arxiv_2503_10237.mapClosedFormSol_inner_eq_of_mem_ker`: MAP quadratic optimization,
  positive definiteness, strict global minimality, Conjugate Gradient termination and energy
  optimality, and null-space prior preservation for masked coordinates.
* `Papers.arxiv_2503_10237.inv_regularizedNormal_mul_transpose`,
  `Papers.arxiv_2503_10237.not_isUnit_regularizedNormal_at_zero_noise`,
  `Papers.arxiv_2503_10237.pinv_regularizedNormal_mul_transpose`: regularized Gram-matrix
  commutation under `α_t ≠ 0, σ_y ≠ 0`, singularity sharpness at `σ_y = 0`, and unconditional
  Moore–Penrose commutation.
* `Papers.arxiv_2503_10237.inv_regularizedNormal_svd`,
  `Papers.arxiv_2503_10237.noiseless_minNorm_projection_eq`,
  `Papers.arxiv_2503_10237.tendsto_mapGuidance_nhdsGT_zero`,
  `Papers.arxiv_2503_10237.mapGuidance_of_mul_transpose_eq_one`,
  `Papers.arxiv_2503_10237.veSDE_interp_guidance_eq`: SVD inverse formula, constrained
  minimum-norm projection, noiseless `σ_y → 0⁺` limit, row-orthonormal simplification, and VE-SDE
  guidance equivalence.

## Source correspondence

* `score_cg_siam_acc.tex`, Section 3.2, Remark 3.1 (`arXiv:2503.10237v1`, lines 210–212): ODE
  specialization (`ddimParamStep_ode_zero`).
* `score_cg_siam_acc.tex`, Sections 4.1–4.3 (`arXiv:2503.10237v1`, lines 272–425): parameterized
  sampler (`eq:unc` eq. `(4.1)`, `eq:cond` eq. `(4.2)`, `eq:eq5` eq. `(4.5)`), MAP objective and
  guidance (`eq:ma` eq. `(4.7)`, `eq:ours` eq. `(4.10)`), SVD inverse (eq. `(4.12)`), regularized
  normal-matrix commutation lemma (Lemma 4.2, eq. `(4.16)`, lines 380–389), noiseless DDNM
  projection and limit (`eq:ddnm`, eqs. `(4.17)`–`(4.19)`), and `A * Aᵀ = I` specialization
  (`eq:ls`, eq. `(4.20)`).
* `score_cg_siam_acc.tex`, Section 5 (`arXiv:2503.10237v1`, lines 485–497, 707–717): VE-SDE
  discretization (`eq:sm0` eq. `(5.2)`, `eq:vesde` eq. `(5.3)`) and Section 5.1 Remark 5.1
  inpainting null-space comparison (eqs. `(5.4)`–`(5.5)`).

-/

public section

noncomputable section

open Filter Topology
open scoped Matrix RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2503_10237

/-! ### 1. Parameterized DDIM-like Sampler and Post-Guidance Equivalence -/

section Sampler

variable {n : Type*}

/-- Parameterized DDIM-like sampling step mixing signal prediction `μ₀`, normalized score
residual, and fresh noise `z` with stochasticity parameter `ξ`. -/
def ddimParamStep (α_prev α_curr σ_prev σ_curr ξ : ℝ)
    (x_curr μ₀ z : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  α_prev • μ₀ +
    σ_prev • (Real.sqrt (1 - ξ) • (σ_curr⁻¹ • (x_curr - α_curr • μ₀)) + Real.sqrt ξ • z)

/-- Definitional unfolding of `ddimParamStep`. -/
theorem ddimParamStep_def :
    ddimParamStep (n := n) = fun α_prev α_curr σ_prev σ_curr ξ x_curr μ₀ z ↦
      α_prev • μ₀ +
        σ_prev •
          (Real.sqrt (1 - ξ) • (σ_curr⁻¹ • (x_curr - α_curr • μ₀)) + Real.sqrt ξ • z) := by
  rfl

/-- Pointwise evaluation formula for `ddimParamStep`. -/
@[simp, grind =]
theorem ddimParamStep_apply (α_prev α_curr σ_prev σ_curr ξ : ℝ)
    (x_curr μ₀ z : EuclideanSpace ℝ n) :
    ddimParamStep α_prev α_curr σ_prev σ_curr ξ x_curr μ₀ z =
      α_prev • μ₀ +
        σ_prev •
          (Real.sqrt (1 - ξ) • (σ_curr⁻¹ • (x_curr - α_curr • μ₀)) + Real.sqrt ξ • z) := by
  rfl

/-- Deterministic probability-flow ODE specialization (`ξ = 0`) of `ddimParamStep`. -/
theorem ddimParamStep_ode_zero (α_prev α_curr σ_prev σ_curr : ℝ)
    (x_curr μ₀ z : EuclideanSpace ℝ n) :
    ddimParamStep α_prev α_curr σ_prev σ_curr 0 x_curr μ₀ z =
      α_prev • μ₀ + σ_prev • (σ_curr⁻¹ • (x_curr - α_curr • μ₀)) := by
  simp [ddimParamStep_apply]

/-- Two-step decomposition of conditional sampling into unconditional sampling plus guidance. -/
theorem ddimParamStep_cond_eq_twoStep (α_prev α_curr σ_prev σ_curr ξ : ℝ)
    (x_curr μ_uncond μ_cond z : EuclideanSpace ℝ n) :
    ddimParamStep α_prev α_curr σ_prev σ_curr ξ x_curr μ_cond z =
      ddimParamStep α_prev α_curr σ_prev σ_curr ξ x_curr μ_uncond z +
        (α_prev - σ_prev * α_curr * Real.sqrt (1 - ξ) / σ_curr) • (μ_cond - μ_uncond) := by
  simp only [ddimParamStep_apply, smul_sub, smul_add, smul_smul, sub_smul]
  rw [show σ_prev * (Real.sqrt (1 - ξ) * (σ_curr⁻¹ * α_curr)) =
      σ_prev * α_curr * Real.sqrt (1 - ξ) / σ_curr by ring]
  abel

/-- Post-measurement guidance reformulation when `μ_cond - μ_uncond = (σ_curr ^ 2 / α_curr) • g`
with `σ_curr ≠ 0`, `α_curr ≠ 0`, and `α_prev ≠ 0`. -/
theorem ddimParamStep_cond_eq_postGuidance (α_prev α_curr σ_prev σ_curr ξ : ℝ)
    (hσ : σ_curr ≠ 0) (hα : α_curr ≠ 0) (hαp : α_prev ≠ 0)
    (x_curr μ_uncond μ_cond g z : EuclideanSpace ℝ n)
    (hdiff : μ_cond - μ_uncond = (σ_curr ^ 2 / α_curr) • g) :
    ddimParamStep α_prev α_curr σ_prev σ_curr ξ x_curr μ_cond z =
      ddimParamStep α_prev α_curr σ_prev σ_curr ξ x_curr μ_uncond z +
        (α_prev * (σ_curr / α_curr - Real.sqrt (1 - ξ) * (σ_prev / α_prev)) * σ_curr) • g := by
  rw [ddimParamStep_cond_eq_twoStep α_prev α_curr σ_prev σ_curr ξ x_curr μ_uncond μ_cond z,
    hdiff, smul_smul]
  congr 1
  field_simp [hσ, hα, hαp]

end Sampler

/-! ### 2. MAP Regularized Optimization, Normal Matrices, and CG Applicability -/

section MAPOptimization

section MAPObjectiveDef

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- MAP quadratic objective `(1 / 2) * ‖y - A x‖ ^ 2 + (σ_y ^ 2 / (2 * (σ_t ^ 2 / α_t ^ 2))) *
‖x - x₀_hat‖ ^ 2`. -/
def mapObjective (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (x₀_hat : EuclideanSpace ℝ n) (σ_y α_t σ_t : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  (1 / 2 : ℝ) * ‖y - A.toEuclideanLin x‖ ^ 2 +
    (σ_y ^ 2 / (2 * (σ_t ^ 2 / α_t ^ 2))) * ‖x - x₀_hat‖ ^ 2

/-- Definitional unfolding of `mapObjective`. -/
theorem mapObjective_def :
    mapObjective (m := m) (n := n) = fun A y x₀_hat σ_y α_t σ_t x ↦
      (1 / 2 : ℝ) * ‖y - A.toEuclideanLin x‖ ^ 2 +
        (σ_y ^ 2 / (2 * (σ_t ^ 2 / α_t ^ 2))) * ‖x - x₀_hat‖ ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `mapObjective`. -/
@[simp, grind =]
theorem mapObjective_apply (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (x₀_hat : EuclideanSpace ℝ n) (σ_y α_t σ_t : ℝ) (x : EuclideanSpace ℝ n) :
    mapObjective A y x₀_hat σ_y α_t σ_t x =
      (1 / 2 : ℝ) * ‖y - A.toEuclideanLin x‖ ^ 2 +
        (σ_y ^ 2 / (2 * (σ_t ^ 2 / α_t ^ 2))) * ‖x - x₀_hat‖ ^ 2 := by
  rfl

end MAPObjectiveDef

section NormalMatrixDefs

variable {m n : Type*} [Fintype m] [DecidableEq n]

/-- Rescaled regularized normal matrix `(α_t ^ 2 * σ_y ^ 2) • 1 + σ_t ^ 2 • (Aᵀ * A)`. -/
def regularizedNormalMatrix (A : Matrix m n ℝ) (α_t σ_y σ_t : ℝ) : Matrix n n ℝ :=
  (α_t ^ 2 * σ_y ^ 2) • (1 : Matrix n n ℝ) + σ_t ^ 2 • (Aᵀ * A)

/-- Definitional unfolding of `regularizedNormalMatrix`. -/
theorem regularizedNormalMatrix_def :
    regularizedNormalMatrix (m := m) (n := n) = fun A α_t σ_y σ_t ↦
      (α_t ^ 2 * σ_y ^ 2) • (1 : Matrix n n ℝ) + σ_t ^ 2 • (Aᵀ * A) := by
  rfl

/-- Evaluation formula for `regularizedNormalMatrix`. -/
@[simp, grind =]
theorem regularizedNormalMatrix_apply (A : Matrix m n ℝ) (α_t σ_y σ_t : ℝ) :
    regularizedNormalMatrix A α_t σ_y σ_t =
      (α_t ^ 2 * σ_y ^ 2) • (1 : Matrix n n ℝ) + σ_t ^ 2 • (Aᵀ * A) := by
  rfl

/-- Unrescaled MAP normal matrix `σ_y ^ 2 • 1 + (σ_t ^ 2 / α_t ^ 2) • (Aᵀ * A)`. -/
def mapNormalMatrix (A : Matrix m n ℝ) (σ_y σ_t α_t : ℝ) : Matrix n n ℝ :=
  σ_y ^ 2 • (1 : Matrix n n ℝ) + (σ_t ^ 2 / α_t ^ 2) • (Aᵀ * A)

/-- Definitional unfolding of `mapNormalMatrix`. -/
theorem mapNormalMatrix_def :
    mapNormalMatrix (m := m) (n := n) = fun A σ_y σ_t α_t ↦
      σ_y ^ 2 • (1 : Matrix n n ℝ) + (σ_t ^ 2 / α_t ^ 2) • (Aᵀ * A) := by
  rfl

/-- Evaluation formula for `mapNormalMatrix`. -/
@[simp, grind =]
theorem mapNormalMatrix_apply (A : Matrix m n ℝ) (σ_y σ_t α_t : ℝ) :
    mapNormalMatrix A σ_y σ_t α_t =
      σ_y ^ 2 • (1 : Matrix n n ℝ) + (σ_t ^ 2 / α_t ^ 2) • (Aᵀ * A) := by
  rfl

/-- Scaling identity `regularizedNormalMatrix A α_t σ_y σ_t = α_t ^ 2 • mapNormalMatrix`. -/
theorem regularizedNormalMatrix_eq_smul_mapNormalMatrix (A : Matrix m n ℝ)
    {α_t : ℝ} (hα : α_t ≠ 0) (σ_y σ_t : ℝ) :
    regularizedNormalMatrix A α_t σ_y σ_t = α_t ^ 2 • mapNormalMatrix A σ_y σ_t α_t := by
  simp only [regularizedNormalMatrix_apply, mapNormalMatrix_apply, smul_add, smul_smul]
  congr 2
  exact (mul_div_cancel₀ _ (pow_ne_zero 2 hα)).symm

end NormalMatrixDefs

section NormalMatrixPos

/-- `regularizedNormalMatrix A α_t σ_y σ_t` is always positive semidefinite. -/
theorem posSemidef_regularizedNormalMatrix {m n : Type*} [Fintype m] [Finite n] [DecidableEq n]
    (A : Matrix m n ℝ) (α_t σ_y σ_t : ℝ) :
    (regularizedNormalMatrix A α_t σ_y σ_t).PosSemidef := by
  cases nonempty_fintype n
  have h1 : ((α_t ^ 2 * σ_y ^ 2) • (1 : Matrix n n ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  have h2 : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  exact h1.add (h2.smul (by positivity))

/-- `mapNormalMatrix A σ_y σ_t α_t` is always positive semidefinite. -/
theorem posSemidef_mapNormalMatrix {m n : Type*} [Fintype m] [Finite n] [DecidableEq n]
    (A : Matrix m n ℝ) (σ_y σ_t α_t : ℝ) :
    (mapNormalMatrix A σ_y σ_t α_t).PosSemidef := by
  cases nonempty_fintype n
  have h1 : (σ_y ^ 2 • (1 : Matrix n n ℝ)).PosSemidef := Matrix.PosSemidef.one.smul (by positivity)
  have h2 : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  exact h1.add (h2.smul (by positivity))

/-- When `α_t ≠ 0` and `σ_y ≠ 0`, `regularizedNormalMatrix A α_t σ_y σ_t` is positive definite. -/
theorem posDef_regularizedNormalMatrix {m n : Type*} [Fintype m] [Finite n] [DecidableEq n]
    (A : Matrix m n ℝ) {α_t σ_y : ℝ} (hα : α_t ≠ 0) (hσy : σ_y ≠ 0) (σ_t : ℝ) :
    (regularizedNormalMatrix A α_t σ_y σ_t).PosDef := by
  cases nonempty_fintype n
  have h1 : ((α_t ^ 2 * σ_y ^ 2) • (1 : Matrix n n ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  have h2 : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  exact h1.add_posSemidef (h2.smul (by positivity))

/-- When `σ_y ≠ 0`, `mapNormalMatrix A σ_y σ_t α_t` is positive definite. -/
theorem posDef_mapNormalMatrix {m n : Type*} [Fintype m] [Finite n] [DecidableEq n]
    (A : Matrix m n ℝ) {σ_y : ℝ} (hσy : σ_y ≠ 0) (σ_t α_t : ℝ) :
    (mapNormalMatrix A σ_y σ_t α_t).PosDef := by
  cases nonempty_fintype n
  have h1 : (σ_y ^ 2 • (1 : Matrix n n ℝ)).PosDef := Matrix.PosDef.one.smul (by positivity)
  have h2 : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  exact h1.add_posSemidef (h2.smul (by positivity))

/-- When `α_t ≠ 0` and `σ_y ≠ 0`, `regularizedNormalMatrix A α_t σ_y σ_t` is invertible. -/
theorem isUnit_regularizedNormalMatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {α_t σ_y : ℝ} (hα : α_t ≠ 0) (hσy : σ_y ≠ 0) (σ_t : ℝ) :
    IsUnit (regularizedNormalMatrix A α_t σ_y σ_t) :=
  (posDef_regularizedNormalMatrix A hα hσy σ_t).isUnit

/-- When `σ_y ≠ 0`, `mapNormalMatrix A σ_y σ_t α_t` is invertible. -/
theorem isUnit_mapNormalMatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {σ_y : ℝ} (hσy : σ_y ≠ 0) (σ_t α_t : ℝ) :
    IsUnit (mapNormalMatrix A σ_y σ_t α_t) :=
  (posDef_mapNormalMatrix A hσy σ_t α_t).isUnit

end NormalMatrixPos

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Closed-form MAP estimator for the linear inverse problem `y ≈ A x`. -/
def mapClosedFormSol (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (x₀_hat : EuclideanSpace ℝ n) (σ_y α_t σ_t : ℝ) : EuclideanSpace ℝ n :=
  (mapNormalMatrix A σ_y σ_t α_t)⁻¹.toEuclideanLin
    (σ_y ^ 2 • x₀_hat + (σ_t ^ 2 / α_t ^ 2) • Aᵀ.toEuclideanLin y)

/-- Definitional unfolding of `mapClosedFormSol`. -/
theorem mapClosedFormSol_def :
    mapClosedFormSol (m := m) (n := n) = fun A y x₀_hat σ_y α_t σ_t ↦
      (mapNormalMatrix A σ_y σ_t α_t)⁻¹.toEuclideanLin
        (σ_y ^ 2 • x₀_hat + (σ_t ^ 2 / α_t ^ 2) • Aᵀ.toEuclideanLin y) := by
  rfl

/-- Evaluation formula for `mapClosedFormSol`. -/
@[simp, grind =]
theorem mapClosedFormSol_apply (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (x₀_hat : EuclideanSpace ℝ n) (σ_y α_t σ_t : ℝ) :
    mapClosedFormSol A y x₀_hat σ_y α_t σ_t =
      (mapNormalMatrix A σ_y σ_t α_t)⁻¹.toEuclideanLin
        (σ_y ^ 2 • x₀_hat + (σ_t ^ 2 / α_t ^ 2) • Aᵀ.toEuclideanLin y) := by
  rfl

omit [Fintype m] [DecidableEq m] in
private lemma inv_smul_eq_of_isUnit {M : Matrix n n ℝ} (hM : IsUnit M) {c : ℝ} (hc : c ≠ 0) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv M hdet]

omit [Fintype m] [DecidableEq m] in
private lemma toEuclideanLin_inv_mul_self {M : Matrix n n ℝ} (hM : IsUnit M)
    (v : EuclideanSpace ℝ n) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul M hdet]
  simp

omit [Fintype m] [DecidableEq m] in
private lemma toEuclideanLin_mul_inv {M : Matrix n n ℝ} (hM : IsUnit M)
    (v : EuclideanSpace ℝ n) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv M hdet]
  simp

private lemma inner_toEuclideanLin_transpose (A : Matrix m n ℝ)
    (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪Aᵀ.toEuclideanLin u, v⟫ := by
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hadj := LinearMap.adjoint_inner_left A.toEuclideanLin v u
  simpa only [← h, real_inner_comm] using hadj.symm

/-- Normal equation satisfied by `mapClosedFormSol`. -/
theorem mapNormalMatrix_toEuclideanLin_mapClosedFormSol (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) (x₀_hat : EuclideanSpace ℝ n)
    {σ_y : ℝ} (hσy : σ_y ≠ 0) (α_t σ_t : ℝ) :
    (mapNormalMatrix A σ_y σ_t α_t).toEuclideanLin
        (mapClosedFormSol A y x₀_hat σ_y α_t σ_t) =
      σ_y ^ 2 • x₀_hat + (σ_t ^ 2 / α_t ^ 2) • Aᵀ.toEuclideanLin y :=
  toEuclideanLin_mul_inv (isUnit_mapNormalMatrix A hσy σ_t α_t) _

/-- Exact square-completion identity for `mapObjective` around `mapClosedFormSol`. -/
theorem mapObjective_sub_eq_quadratic (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (x₀_hat : EuclideanSpace ℝ n) {σ_y α_t σ_t : ℝ}
    (hα : α_t ≠ 0) (hσt : σ_t ≠ 0) (hσy : σ_y ≠ 0) (x : EuclideanSpace ℝ n) :
    let x_star := mapClosedFormSol A y x₀_hat σ_y α_t σ_t
    mapObjective A y x₀_hat σ_y α_t σ_t x - mapObjective A y x₀_hat σ_y α_t σ_t x_star =
      (2 * σ_t ^ 2)⁻¹ *
        ⟪x - x_star, (regularizedNormalMatrix A α_t σ_y σ_t).toEuclideanLin (x - x_star)⟫ := by
  intro x_star
  set c : ℝ := σ_t ^ 2 / α_t ^ 2
  have hc : c ≠ 0 := by positivity
  set d : EuclideanSpace ℝ n := x - x_star
  have hx : x = x_star + d := by simp [d]
  have hnorm1 : ‖y - A.toEuclideanLin x‖ ^ 2 - ‖y - A.toEuclideanLin x_star‖ ^ 2 =
      -2 * ⟪y - A.toEuclideanLin x_star, A.toEuclideanLin d⟫ + ‖A.toEuclideanLin d‖ ^ 2 := by
    rw [hx, map_add, show y - (A.toEuclideanLin x_star + A.toEuclideanLin d) =
        (y - A.toEuclideanLin x_star) - A.toEuclideanLin d by abel, norm_sub_sq_real]
    ring
  have hnorm2 : ‖x - x₀_hat‖ ^ 2 - ‖x_star - x₀_hat‖ ^ 2 =
      2 * ⟪x_star - x₀_hat, d⟫ + ‖d‖ ^ 2 := by
    rw [hx, show (x_star + d) - x₀_hat = (x_star - x₀_hat) + d by abel, norm_add_sq_real]
    ring
  have hAtA : ‖A.toEuclideanLin d‖ ^ 2 = ⟪d, (Aᵀ * A).toEuclideanLin d⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose, real_inner_comm,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hnormD : ‖d‖ ^ 2 = ⟪d, (1 : Matrix n n ℝ).toEuclideanLin d⟫ := by simp
  have hlin : c * (-2 * ⟪y - A.toEuclideanLin x_star, A.toEuclideanLin d⟫) +
      σ_y ^ 2 * (2 * ⟪x_star - x₀_hat, d⟫) = 0 := by
    have hM := mapNormalMatrix_toEuclideanLin_mapClosedFormSol A y x₀_hat hσy α_t σ_t
    have hexp : (mapNormalMatrix A σ_y σ_t α_t).toEuclideanLin x_star =
        σ_y ^ 2 • x_star + c • (Aᵀ * A).toEuclideanLin x_star := by
      simp only [mapNormalMatrix_apply, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply, c]
    have hM' : σ_y ^ 2 • (x_star - x₀_hat) -
        c • Aᵀ.toEuclideanLin (y - A.toEuclideanLin x_star) = 0 := by
      rw [map_sub, smul_sub, smul_sub, ← LinearMap.comp_apply Aᵀ.toEuclideanLin,
        ← Matrix.toLpLin_mul_same, sub_eq_zero]
      rw [hexp] at hM
      calc σ_y ^ 2 • x_star - σ_y ^ 2 • x₀_hat
          = (σ_y ^ 2 • x₀_hat + c • Aᵀ.toEuclideanLin y - c • (Aᵀ * A).toEuclideanLin x_star) -
              σ_y ^ 2 • x₀_hat := by rw [← hM]; abel
        _ = c • Aᵀ.toEuclideanLin y - c • (Aᵀ * A).toEuclideanLin x_star := by abel
    have hinner := congrArg (fun v ↦ ⟪v, d⟫) hM'
    simp only [inner_sub_left, inner_smul_left, inner_zero_left, conj_trivial] at hinner
    rw [← inner_toEuclideanLin_transpose] at hinner
    rw [inner_sub_left x_star]
    linarith
  have hquad : c * ‖A.toEuclideanLin d‖ ^ 2 + σ_y ^ 2 * ‖d‖ ^ 2 =
      ⟪d, (mapNormalMatrix A σ_y σ_t α_t).toEuclideanLin d⟫ := by
    rw [hAtA, hnormD]
    simp only [mapNormalMatrix_apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, inner_add_right, inner_smul_right, c]
    ring
  have hB : ⟪d, (regularizedNormalMatrix A α_t σ_y σ_t).toEuclideanLin d⟫ =
      α_t ^ 2 * ⟪d, (mapNormalMatrix A σ_y σ_t α_t).toEuclideanLin d⟫ := by
    rw [regularizedNormalMatrix_eq_smul_mapNormalMatrix A hα, map_smul,
      LinearMap.smul_apply, inner_smul_right]
  have hmul : c * (mapObjective A y x₀_hat σ_y α_t σ_t x -
      mapObjective A y x₀_hat σ_y α_t σ_t x_star) =
      (1 / 2 : ℝ) * ⟪d, (mapNormalMatrix A σ_y σ_t α_t).toEuclideanLin d⟫ := by
    simp only [mapObjective_apply, c]
    have h1 : σ_y ^ 2 / (2 * c) * (‖x - x₀_hat‖ ^ 2 - ‖x_star - x₀_hat‖ ^ 2) * c =
        (1 / 2 : ℝ) * (σ_y ^ 2 * (‖x - x₀_hat‖ ^ 2 - ‖x_star - x₀_hat‖ ^ 2)) := by
      field_simp [hc]
    calc c * ((1 / 2 : ℝ) * ‖y - A.toEuclideanLin x‖ ^ 2 +
            σ_y ^ 2 / (2 * c) * ‖x - x₀_hat‖ ^ 2 -
            ((1 / 2 : ℝ) * ‖y - A.toEuclideanLin x_star‖ ^ 2 +
              σ_y ^ 2 / (2 * c) * ‖x_star - x₀_hat‖ ^ 2))
        = (1 / 2 : ℝ) * (c * (‖y - A.toEuclideanLin x‖ ^ 2 - ‖y - A.toEuclideanLin x_star‖ ^ 2)) +
            σ_y ^ 2 / (2 * c) * (‖x - x₀_hat‖ ^ 2 - ‖x_star - x₀_hat‖ ^ 2) * c := by ring
      _ = (1 / 2 : ℝ) * (c * (‖y - A.toEuclideanLin x‖ ^ 2 - ‖y - A.toEuclideanLin x_star‖ ^ 2) +
            σ_y ^ 2 * (‖x - x₀_hat‖ ^ 2 - ‖x_star - x₀_hat‖ ^ 2)) := by rw [h1]; ring
      _ = (1 / 2 : ℝ) * ((c * (-2 * ⟪y - A.toEuclideanLin x_star, A.toEuclideanLin d⟫) +
            σ_y ^ 2 * (2 * ⟪x_star - x₀_hat, d⟫)) +
            (c * ‖A.toEuclideanLin d‖ ^ 2 + σ_y ^ 2 * ‖d‖ ^ 2)) := by
          rw [hnorm1, hnorm2]; ring
      _ = (1 / 2 : ℝ) * ⟪d, (mapNormalMatrix A σ_y σ_t α_t).toEuclideanLin d⟫ := by
          rw [hlin, zero_add, hquad]
  rw [hB]
  calc mapObjective A y x₀_hat σ_y α_t σ_t x - mapObjective A y x₀_hat σ_y α_t σ_t x_star
      = c⁻¹ * (c * (mapObjective A y x₀_hat σ_y α_t σ_t x -
          mapObjective A y x₀_hat σ_y α_t σ_t x_star)) := by rw [inv_mul_cancel_left₀ hc]
    _ = c⁻¹ * ((1 / 2 : ℝ) * ⟪d, (mapNormalMatrix A σ_y σ_t α_t).toEuclideanLin d⟫) := by
        rw [hmul]
    _ = (2 * σ_t ^ 2)⁻¹ * (α_t ^ 2 * ⟪d, (mapNormalMatrix A σ_y σ_t α_t).toEuclideanLin d⟫) := by
        simp only [c]; field_simp [hα, hσt]

/-- `mapClosedFormSol` is the strict global minimizer of `mapObjective` whenever `α_t ≠ 0`,
`σ_t ≠ 0`, and `σ_y ≠ 0`. -/
theorem isStrictGlobalMin_mapClosedFormSol (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (x₀_hat : EuclideanSpace ℝ n) {σ_y α_t σ_t : ℝ}
    (hα : α_t ≠ 0) (hσt : σ_t ≠ 0) (hσy : σ_y ≠ 0) :
    ∀ x : EuclideanSpace ℝ n, x ≠ mapClosedFormSol A y x₀_hat σ_y α_t σ_t →
      mapObjective A y x₀_hat σ_y α_t σ_t (mapClosedFormSol A y x₀_hat σ_y α_t σ_t) <
        mapObjective A y x₀_hat σ_y α_t σ_t x := by
  intro x hx
  have hsub := mapObjective_sub_eq_quadratic A y x₀_hat hα hσt hσy x
  dsimp only at hsub
  have hB : (regularizedNormalMatrix A α_t σ_y σ_t).PosDef :=
    posDef_regularizedNormalMatrix A hα hσy σ_t
  set d := x - mapClosedFormSol A y x₀_hat σ_y α_t σ_t
  have hd_ne : d.ofLp ≠ 0 := fun h0 ↦ hx (sub_eq_zero.mp (PiLp.ext fun i ↦ congrFun h0 i))
  have hdot : 0 < ⟪d, (regularizedNormalMatrix A α_t σ_y σ_t).toEuclideanLin d⟫ := by
    have hp := hB.dotProduct_mulVec_pos hd_ne
    rw [PiLp.inner_apply]
    convert hp using 1
    simp only [RCLike.inner_apply, conj_trivial, star_trivial, Matrix.toLpLin_apply, dotProduct,
      mul_comm]
  have hpos : 0 < (2 * σ_t ^ 2)⁻¹ *
      ⟪d, (regularizedNormalMatrix A α_t σ_y σ_t).toEuclideanLin d⟫ :=
    mul_pos (by positivity) hdot
  linarith [hsub]

omit [DecidableEq m] in
/-- Existence and uniqueness of the global minimizer of `mapObjective`. -/
theorem existsUnique_min_mapObjective (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (x₀_hat : EuclideanSpace ℝ n) {σ_y α_t σ_t : ℝ}
    (hα : α_t ≠ 0) (hσt : σ_t ≠ 0) (hσy : σ_y ≠ 0) :
    ∃! x_star : EuclideanSpace ℝ n,
      ∀ x : EuclideanSpace ℝ n,
        mapObjective A y x₀_hat σ_y α_t σ_t x_star ≤ mapObjective A y x₀_hat σ_y α_t σ_t x := by
  classical
  refine ⟨mapClosedFormSol A y x₀_hat σ_y α_t σ_t, fun x ↦ ?_, fun x' hx' ↦ ?_⟩
  · by_cases h : x = mapClosedFormSol A y x₀_hat σ_y α_t σ_t
    · rw [h]
    · exact (isStrictGlobalMin_mapClosedFormSol A y x₀_hat hα hσt hσy x h).le
  · by_contra hne
    have h1 := isStrictGlobalMin_mapClosedFormSol A y x₀_hat hα hσt hσy x' hne
    have h2 := hx' (mapClosedFormSol A y x₀_hat σ_y α_t σ_t)
    linarith

/-- Residual form of `mapClosedFormSol - x₀_hat` in terms of `mapNormalMatrix`. -/
theorem mapClosedFormSol_sub_hat_eq_mapNormal (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (x₀_hat : EuclideanSpace ℝ n) {σ_y : ℝ} (hσy : σ_y ≠ 0) (α_t σ_t : ℝ) :
    mapClosedFormSol A y x₀_hat σ_y α_t σ_t - x₀_hat =
      (σ_t ^ 2 / α_t ^ 2) • (mapNormalMatrix A σ_y σ_t α_t)⁻¹.toEuclideanLin
        (Aᵀ.toEuclideanLin (y - A.toEuclideanLin x₀_hat)) := by
  set M := mapNormalMatrix A σ_y σ_t α_t
  have hx₀ : M⁻¹.toEuclideanLin (M.toEuclideanLin x₀_hat) = x₀_hat :=
    toEuclideanLin_inv_mul_self (isUnit_mapNormalMatrix A hσy σ_t α_t) x₀_hat
  have hMx₀ : M.toEuclideanLin x₀_hat =
      σ_y ^ 2 • x₀_hat + (σ_t ^ 2 / α_t ^ 2) • (Aᵀ * A).toEuclideanLin x₀_hat := by
    simp only [M, mapNormalMatrix_apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply]
  have hdiff : σ_y ^ 2 • x₀_hat + (σ_t ^ 2 / α_t ^ 2) • Aᵀ.toEuclideanLin y -
      (σ_y ^ 2 • x₀_hat + (σ_t ^ 2 / α_t ^ 2) • (Aᵀ * A).toEuclideanLin x₀_hat) =
      (σ_t ^ 2 / α_t ^ 2) • Aᵀ.toEuclideanLin (y - A.toEuclideanLin x₀_hat) := by
    rw [map_sub, ← LinearMap.comp_apply Aᵀ.toEuclideanLin, ← Matrix.toLpLin_mul_same, smul_sub]
    abel
  calc mapClosedFormSol A y x₀_hat σ_y α_t σ_t - x₀_hat
      = M⁻¹.toEuclideanLin (σ_y ^ 2 • x₀_hat + (σ_t ^ 2 / α_t ^ 2) • Aᵀ.toEuclideanLin y) -
          M⁻¹.toEuclideanLin (M.toEuclideanLin x₀_hat) := by
        rw [mapClosedFormSol_apply, hx₀]
    _ = M⁻¹.toEuclideanLin (σ_y ^ 2 • x₀_hat + (σ_t ^ 2 / α_t ^ 2) • Aᵀ.toEuclideanLin y -
          M.toEuclideanLin x₀_hat) := (map_sub _ _ _).symm
    _ = (σ_t ^ 2 / α_t ^ 2) • M⁻¹.toEuclideanLin
          (Aᵀ.toEuclideanLin (y - A.toEuclideanLin x₀_hat)) := by
        rw [hMx₀, hdiff, map_smul]

/-- Residual form of `mapClosedFormSol - x₀_hat` in terms of `regularizedNormalMatrix`. -/
theorem mapClosedFormSol_sub_hat_eq (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (x₀_hat : EuclideanSpace ℝ n) {σ_y α_t : ℝ} (hα : α_t ≠ 0) (hσy : σ_y ≠ 0) (σ_t : ℝ) :
    mapClosedFormSol A y x₀_hat σ_y α_t σ_t - x₀_hat =
      σ_t ^ 2 • (regularizedNormalMatrix A α_t σ_y σ_t)⁻¹.toEuclideanLin
        (Aᵀ.toEuclideanLin (y - A.toEuclideanLin x₀_hat)) := by
  rw [mapClosedFormSol_sub_hat_eq_mapNormal A y x₀_hat hσy α_t σ_t,
    regularizedNormalMatrix_eq_smul_mapNormalMatrix A hα,
    inv_smul_eq_of_isUnit (isUnit_mapNormalMatrix A hσy σ_t α_t) (pow_ne_zero 2 hα),
    map_smul, LinearMap.smul_apply, smul_smul]
  congr 1

/-- On `ker A.toEuclideanLin`, `mapClosedFormSol A y x₀_hat σ_y α_t σ_t` agrees with the prior
center `x₀_hat` independently of the measurement `y`: for any masked direction `w` with `A w = 0`,
`⟪w, mapClosedFormSol A y x₀_hat σ_y α_t σ_t⟫ = ⟪w, x₀_hat⟫`. -/
theorem mapClosedFormSol_inner_eq_of_mem_ker (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (x₀_hat : EuclideanSpace ℝ n) {σ_y : ℝ} (hσy : σ_y ≠ 0) (α_t σ_t : ℝ)
    {w : EuclideanSpace ℝ n} (hw : A.toEuclideanLin w = 0) :
    ⟪w, mapClosedFormSol A y x₀_hat σ_y α_t σ_t⟫ = ⟪w, x₀_hat⟫ := by
  set M := mapNormalMatrix A σ_y σ_t α_t
  have hMw : M.toEuclideanLin w = σ_y ^ 2 • w := by
    simp only [M, mapNormalMatrix_apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, hw, map_zero, smul_zero, add_zero]
  have hMinv_w : M⁻¹.toEuclideanLin w = (σ_y ^ 2)⁻¹ • w := by
    have h1 := congrArg M⁻¹.toEuclideanLin hMw
    rw [toEuclideanLin_inv_mul_self (isUnit_mapNormalMatrix A hσy σ_t α_t) w, map_smul] at h1
    calc M⁻¹.toEuclideanLin w
        = (σ_y ^ 2)⁻¹ • (σ_y ^ 2 • M⁻¹.toEuclideanLin w) := by
          rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hσy), one_smul]
      _ = (σ_y ^ 2)⁻¹ • w := by rw [← h1]
  have hMsym : Mᵀ = M := by
    simp [M, mapNormalMatrix_apply, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_mul]
  have hMinv_sym : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMsym]
  have hdiff := mapClosedFormSol_sub_hat_eq_mapNormal A y x₀_hat hσy α_t σ_t
  suffices h0 : ⟪w, mapClosedFormSol A y x₀_hat σ_y α_t σ_t - x₀_hat⟫ = 0 by
    rw [inner_sub_right] at h0; exact sub_eq_zero.mp h0
  rw [hdiff, inner_smul_right, inner_toEuclideanLin_transpose, hMinv_sym, hMinv_w,
    inner_smul_left, conj_trivial, real_inner_comm _ w, ← inner_toEuclideanLin_transpose, hw,
    inner_zero_right]
  ring

/-- Post-measurement guidance formula substituting `mapClosedFormSol` into `ddimParamStep`. -/
theorem ddimParamStep_map_eq_ours (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (α_prev α_curr σ_prev σ_curr σ_y ξ : ℝ)
    (hσ : σ_curr ≠ 0) (hα : α_curr ≠ 0) (hαp : α_prev ≠ 0) (hσy : σ_y ≠ 0)
    (x_curr x₀_hat z : EuclideanSpace ℝ n) :
    let μ_cond := mapClosedFormSol A y x₀_hat σ_y α_curr σ_curr
    let g := α_curr⁻¹ • (mapNormalMatrix A σ_y σ_curr α_curr)⁻¹.toEuclideanLin
      (Aᵀ.toEuclideanLin (y - A.toEuclideanLin x₀_hat))
    ddimParamStep α_prev α_curr σ_prev σ_curr ξ x_curr μ_cond z =
      ddimParamStep α_prev α_curr σ_prev σ_curr ξ x_curr x₀_hat z +
        (α_prev * (σ_curr / α_curr - Real.sqrt (1 - ξ) * (σ_prev / α_prev)) * σ_curr) • g := by
  intro μ_cond g
  refine ddimParamStep_cond_eq_postGuidance α_prev α_curr σ_prev σ_curr ξ hσ hα hαp
    x_curr x₀_hat μ_cond g z ?_
  rw [show μ_cond - x₀_hat = (σ_curr ^ 2 / α_curr ^ 2) •
      (mapNormalMatrix A σ_y σ_curr α_curr)⁻¹.toEuclideanLin
        (Aᵀ.toEuclideanLin (y - A.toEuclideanLin x₀_hat)) from
    mapClosedFormSol_sub_hat_eq_mapNormal A y x₀_hat hσy α_curr σ_curr]
  simp only [g, smul_smul]
  congr 1
  field_simp [hα]

/-- Conjugate Gradient finite termination and energy-norm optimality on the SPD system
`regularizedNormalMatrix A α_t σ_y σ_t` computing `mapClosedFormSol - x₀_hat`. -/
theorem cgIterate_regularizedNormal_eq_mapClosedFormSol_sub (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) (x₀_hat z₀ : EuclideanSpace ℝ n)
    {α_t σ_y : ℝ} (hα : α_t ≠ 0) (hσy : σ_y ≠ 0) (σ_t : ℝ) (k : ℕ) :
    let B := regularizedNormalMatrix A α_t σ_y σ_t
    let b := σ_t ^ 2 • Aᵀ.toEuclideanLin (y - A.toEuclideanLin x₀_hat)
    let x_star := mapClosedFormSol A y x₀_hat σ_y α_t σ_t - x₀_hat
    (Fintype.card n ≤ k → B.cgIterate b z₀ k = x_star) ∧
      B.cgIterate b z₀ k - z₀ ∈
        Module.End.krylovSubspace B.toEuclideanLin (b - B.toEuclideanLin z₀) k ∧
      ∀ w : EuclideanSpace ℝ n,
        w - z₀ ∈ Module.End.krylovSubspace B.toEuclideanLin (b - B.toEuclideanLin z₀) k →
        B.energyNorm (B.cgIterate b z₀ k - x_star) ≤ B.energyNorm (w - x_star) := by
  intro B b x_star
  have hB : B.PosDef := posDef_regularizedNormalMatrix A hα hσy σ_t
  have hx : B⁻¹.toEuclideanLin b = x_star := by
    simp only [x_star, b, map_smul]
    exact (mapClosedFormSol_sub_hat_eq A y x₀_hat hα hσy σ_t).symm
  have hmem := Matrix.cgIterate_sub_mem_krylovSubspace hB b z₀ k
  refine ⟨fun hk ↦ ?_, hmem, fun w hw ↦ ?_⟩
  · rw [Matrix.cgIterate_eq_of_card_le hB b z₀ hk, hx]
  · rw [← hx]
    exact ((Matrix.existsUnique_cgIterate_orthog hB b z₀ k).2
      (B.cgIterate b z₀ k) hmem).1.mpr (fun _ hu ↦ Matrix.cgIterate_orthog hB b z₀ k hu) w hw

private lemma multivariateGaussianPDFReal_smul_one_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {s2 : ℝ} (hs2 : 0 < s2) (x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal μ (s2 • (1 : Matrix ι ι ℝ)) x =
      (2 * Real.pi * s2) ^ (-(Fintype.card ι : ℝ) / 2) *
        Real.exp (-‖x - μ‖ ^ 2 / (2 * s2)) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Matrix.det_smul, Matrix.det_one, mul_one,
    inv_smul_eq_of_isUnit Matrix.PosDef.one.isUnit hs2.ne', inv_one,
    map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply, inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hpow : (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      (s2 ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) =
      (2 * Real.pi * s2) ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hs2.le, ← Real.rpow_natCast s2 (Fintype.card ι),
      ← Real.rpow_mul hs2.le]
    congr 2
    ring
  rw [hpow, show -(s2⁻¹ * ‖x - μ‖ ^ 2) / 2 = -‖x - μ‖ ^ 2 / (2 * s2) by field_simp [hs2.ne']]

/-- Negative log-density of the Gaussian likelihood-prior product equals a constant plus
`σ_y⁻¹ ^ 2 * mapObjective`. -/
theorem neg_log_gaussian_product_eq_mapObjective (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (x₀_hat : EuclideanSpace ℝ n) {σ_y α_t σ_t : ℝ}
    (hσy : 0 < σ_y) (hα : α_t ≠ 0) (hσt : 0 < σ_t) (x : EuclideanSpace ℝ n) :
    -Real.log
        (TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x)
            (σ_y ^ 2 • (1 : Matrix m m ℝ)) y *
          TauCeti.Probability.multivariateGaussianPDFReal x₀_hat
            ((σ_t ^ 2 / α_t ^ 2) • (1 : Matrix n n ℝ)) x) =
      ((Fintype.card m : ℝ) / 2 * Real.log (2 * Real.pi * σ_y ^ 2) +
          (Fintype.card n : ℝ) / 2 * Real.log (2 * Real.pi * (σ_t ^ 2 / α_t ^ 2))) +
        σ_y⁻¹ ^ 2 * mapObjective A y x₀_hat σ_y α_t σ_t x := by
  have hsy2 : 0 < σ_y ^ 2 := by positivity
  have hst2 : 0 < σ_t ^ 2 / α_t ^ 2 := by positivity
  rw [multivariateGaussianPDFReal_smul_one_local (A.toEuclideanLin x) hsy2 y,
    multivariateGaussianPDFReal_smul_one_local x₀_hat hst2 x,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow (by positivity),
    Real.log_exp, Real.log_exp, mapObjective_apply]
  have hterm : ‖y - A.toEuclideanLin x‖ ^ 2 / (2 * σ_y ^ 2) +
      ‖x - x₀_hat‖ ^ 2 / (2 * (σ_t ^ 2 / α_t ^ 2)) =
      σ_y⁻¹ ^ 2 * ((1 / 2 : ℝ) * ‖y - A.toEuclideanLin x‖ ^ 2 +
        σ_y ^ 2 / (2 * (σ_t ^ 2 / α_t ^ 2)) * ‖x - x₀_hat‖ ^ 2) := by
    field_simp [hσy.ne', hα, hσt.ne']
  rw [← hterm]
  ring

end MAPOptimization

/-! ### 3. Regularized Normal-Matrix Commutation and Singularity Sharpness -/

section MatrixLemma

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- General matrix commutation `(c • 1 + d • (Aᵀ * A))⁻¹ * Aᵀ = Aᵀ * (c • 1 + d • (A * Aᵀ))⁻¹`
assuming both shifted Gram matrices are units. -/
theorem inv_add_transpose_mul_eq_of_isUnit {R : Type*} [CommRing R]
    (A : Matrix m n R) (c d : R)
    (hL : IsUnit (c • (1 : Matrix n n R) + d • (Aᵀ * A)))
    (hR : IsUnit (c • (1 : Matrix m m R) + d • (A * Aᵀ))) :
    (c • (1 : Matrix n n R) + d • (Aᵀ * A))⁻¹ * Aᵀ =
      Aᵀ * (c • (1 : Matrix m m R) + d • (A * Aᵀ))⁻¹ := by
  set L := c • (1 : Matrix n n R) + d • (Aᵀ * A)
  set Rmat := c • (1 : Matrix m m R) + d • (A * Aᵀ)
  have hdetL : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hdetR : IsUnit Rmat.det := (Matrix.isUnit_iff_isUnit_det Rmat).mp hR
  have hcomm : L * Aᵀ = Aᵀ * Rmat := by
    simp only [L, Rmat, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  calc L⁻¹ * Aᵀ
      = L⁻¹ * (Aᵀ * (Rmat * Rmat⁻¹)) := by rw [Matrix.mul_nonsing_inv Rmat hdetR, Matrix.mul_one]
    _ = (L⁻¹ * (L * Aᵀ)) * Rmat⁻¹ := by
        rw [← Matrix.mul_assoc Aᵀ Rmat Rmat⁻¹, ← hcomm, ← Matrix.mul_assoc]
    _ = Aᵀ * Rmat⁻¹ := by
        rw [← Matrix.mul_assoc L⁻¹ L Aᵀ, Matrix.nonsing_inv_mul L hdetL, Matrix.one_mul]

/-- Regularized normal-matrix commutation under `α_t ≠ 0` and `σ_y ≠ 0`:
`(regularizedNormalMatrix A α_t σ_y σ_t)⁻¹ * Aᵀ` equals
`Aᵀ * (regularizedNormalMatrix Aᵀ α_t σ_y σ_t)⁻¹`. -/
theorem inv_regularizedNormal_mul_transpose (A : Matrix m n ℝ)
    {α_t σ_y : ℝ} (hα : α_t ≠ 0) (hσy : σ_y ≠ 0) (σ_t : ℝ) :
    (regularizedNormalMatrix A α_t σ_y σ_t)⁻¹ * Aᵀ =
      Aᵀ * (regularizedNormalMatrix Aᵀ α_t σ_y σ_t)⁻¹ := by
  have hL : IsUnit ((α_t ^ 2 * σ_y ^ 2) • (1 : Matrix n n ℝ) + σ_t ^ 2 • (Aᵀ * A)) :=
    isUnit_regularizedNormalMatrix A hα hσy σ_t
  have hR : IsUnit ((α_t ^ 2 * σ_y ^ 2) • (1 : Matrix m m ℝ) + σ_t ^ 2 • (A * Aᵀ)) := by
    simpa only [regularizedNormalMatrix_apply, Matrix.transpose_transpose] using
      isUnit_regularizedNormalMatrix Aᵀ hα hσy σ_t
  simpa only [regularizedNormalMatrix_apply, Matrix.transpose_transpose] using
    inv_add_transpose_mul_eq_of_isUnit A (α_t ^ 2 * σ_y ^ 2) (σ_t ^ 2) hL hR

/-- Sharpness of the `σ_y ≠ 0` invertibility condition: at `σ_y = 0`, for
`A = Matrix.of ![![1, 0]]`, `regularizedNormalMatrix A 1 0 1` is singular (`¬ IsUnit`) while
`regularizedNormalMatrix Aᵀ 1 0 1` is a unit. -/
theorem not_isUnit_regularizedNormal_at_zero_noise :
    ∃ A : Matrix (Fin 1) (Fin 2) ℝ,
      ¬ IsUnit (regularizedNormalMatrix A 1 0 1) ∧
      IsUnit (regularizedNormalMatrix Aᵀ 1 0 1) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  have hL : regularizedNormalMatrix A 1 0 1 = Matrix.of ![![1, 0], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, regularizedNormalMatrix_apply, Matrix.mul_apply]
  have hR : regularizedNormalMatrix Aᵀ 1 0 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [A, regularizedNormalMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨A, ?_, ?_⟩
  · rw [hL, Matrix.isUnit_iff_isUnit_det]; simp [Matrix.det_fin_two]
  · rw [hR]; exact isUnit_one

end MatrixLemma

/-! ### 4. SVD Inverse, Noiseless Pseudoinverse Limit, Isometric Rows, and VE-SDE -/

section SVDNoiselessVE

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- SVD diagonalization formula for `(regularizedNormalMatrix A α_t σ_y σ_t)⁻¹` when
`A = U * S * Vᵀ` with `U ∈ orthogonalGroup m ℝ`, `V ∈ orthogonalGroup n ℝ`, and
`Sᵀ * S = diagonal (fun j ↦ s j ^ 2)`. -/
theorem inv_regularizedNormal_svd (A : Matrix m n ℝ)
    (U : Matrix.orthogonalGroup m ℝ) (V : Matrix.orthogonalGroup n ℝ)
    (S : Matrix m n ℝ) (s : n → ℝ)
    (hA : A = (U : Matrix m m ℝ) * S * (V : Matrix n n ℝ)ᵀ)
    (hS : Sᵀ * S = Matrix.diagonal (fun j ↦ s j ^ 2))
    {α_t σ_y : ℝ} (hα : α_t ≠ 0) (hσy : σ_y ≠ 0) (σ_t : ℝ) :
    (regularizedNormalMatrix A α_t σ_y σ_t)⁻¹ =
      (V : Matrix n n ℝ) * Matrix.diagonal (fun j ↦ (α_t ^ 2 * σ_y ^ 2 + σ_t ^ 2 * s j ^ 2)⁻¹) *
        (V : Matrix n n ℝ)ᵀ := by
  have hUl : (U : Matrix m m ℝ)ᵀ * (U : Matrix m m ℝ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp U.property
  have hVr : (V : Matrix n n ℝ) * (V : Matrix n n ℝ)ᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp V.property
  have hAtA : Aᵀ * A = (V : Matrix n n ℝ) * Matrix.diagonal (fun j ↦ s j ^ 2) *
      (V : Matrix n n ℝ)ᵀ := by
    rw [hA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hmid : (V : Matrix n n ℝ) * (Sᵀ * (U : Matrix m m ℝ)ᵀ) *
        ((U : Matrix m m ℝ) * S * (V : Matrix n n ℝ)ᵀ) =
        (V : Matrix n n ℝ) * ((Sᵀ * ((U : Matrix m m ℝ)ᵀ * (U : Matrix m m ℝ))) * S) *
          (V : Matrix n n ℝ)ᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hmid, hUl, Matrix.mul_one, hS]
  have hsmul_conj : ∀ (c : ℝ) (f : n → ℝ),
      c • ((V : Matrix n n ℝ) * Matrix.diagonal f * (V : Matrix n n ℝ)ᵀ) =
        (V : Matrix n n ℝ) * Matrix.diagonal (fun j ↦ c * f j) * (V : Matrix n n ℝ)ᵀ := by
    intro c f
    have hd : Matrix.diagonal (fun j ↦ c * f j) = c • Matrix.diagonal f :=
      Matrix.diagonal_smul c f
    rw [hd, Matrix.mul_smul, Matrix.smul_mul]
  have h1 : (1 : Matrix n n ℝ) =
      (V : Matrix n n ℝ) * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * (V : Matrix n n ℝ)ᵀ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hVr]
  have hreg : regularizedNormalMatrix A α_t σ_y σ_t =
      (V : Matrix n n ℝ) * Matrix.diagonal (fun j ↦ α_t ^ 2 * σ_y ^ 2 + σ_t ^ 2 * s j ^ 2) *
        (V : Matrix n n ℝ)ᵀ := by
    rw [regularizedNormalMatrix_apply, hAtA]
    nth_rw 1 [h1]
    rw [hsmul_conj, hsmul_conj, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]
    simp only [mul_one]
  rw [hreg]
  exact Matrix.inv_orthogonal_mul_diagonal_mul_transpose V (fun j ↦ by positivity)

/-- Bridge connecting `Matrix.pinv` with `LinearMap.moorePenroseInverse`. -/
theorem toEuclideanLin_pinv_eq_moorePenroseInverse (A : Matrix m n ℝ) :
    A.pinv.toEuclideanLin = A.toEuclideanLin.moorePenroseInverse := by
  have hMP := Matrix.isMoorePenroseInverse_pinv A
  have hlin := Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose
    hMP.1 hMP.2.1 hMP.2.2.1 hMP.2.2.2
  exact (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse A.toEuclideanLin).mp hlin

/-- Constrained minimum-norm projection theorem: for any `y ∈ LinearMap.range A.toEuclideanLin`,
`x₀_hat + A.pinv (y - A x₀_hat)` is the unique minimizer of `‖x - x₀_hat‖ ^ 2` over
`{x | A x = y}`. -/
theorem noiseless_minNorm_projection_eq (A : Matrix m n ℝ)
    {y : EuclideanSpace ℝ m} (hy : y ∈ LinearMap.range A.toEuclideanLin)
    (x₀_hat : EuclideanSpace ℝ n) :
    let x_star := x₀_hat + A.pinv.toEuclideanLin (y - A.toEuclideanLin x₀_hat)
    A.toEuclideanLin x_star = y ∧
      (∀ x : EuclideanSpace ℝ n, A.toEuclideanLin x = y →
        ‖x - x₀_hat‖ ^ 2 = ‖x_star - x₀_hat‖ ^ 2 + ‖x - x_star‖ ^ 2) ∧
      (∃! x : EuclideanSpace ℝ n, A.toEuclideanLin x = y ∧
        ∀ z : EuclideanSpace ℝ n, A.toEuclideanLin z = y →
          ‖x - x₀_hat‖ ^ 2 ≤ ‖z - x₀_hat‖ ^ 2) := by
  intro x_star
  obtain ⟨x₁, hx₁⟩ := hy
  have hfeas : A.toEuclideanLin x_star = y := by
    simp only [x_star, map_add, ← hx₁, ← map_sub]
    rw [← LinearMap.comp_apply A.toEuclideanLin, ← Matrix.toLpLin_mul_same,
      ← LinearMap.comp_apply _ A.toEuclideanLin, ← Matrix.toLpLin_mul_same,
      Matrix.mul_pinv_mul_self A, map_sub]
    abel
  have hpyth : ∀ x : EuclideanSpace ℝ n, A.toEuclideanLin x = y →
      ‖x - x₀_hat‖ ^ 2 = ‖x_star - x₀_hat‖ ^ 2 + ‖x - x_star‖ ^ 2 := by
    intro x hx
    have hdiff_ker : A.toEuclideanLin (x - x_star) = 0 := by rw [map_sub, hx, hfeas, sub_self]
    have hxstar_sub : x_star - x₀_hat = (A.pinv * A).toEuclideanLin (x - x₀_hat) := by
      simp only [x_star, add_sub_cancel_left, ← hx, ← map_sub]
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    have hsymm : (A.pinv * A)ᵀ = A.pinv * A := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_pinv_mul A
    have horth : ⟪x_star - x₀_hat, x - x_star⟫ = 0 := by
      rw [hxstar_sub]
      have hcomm : ⟪(A.pinv * A).toEuclideanLin (x - x₀_hat), x - x_star⟫ =
          ⟪x - x₀_hat, (A.pinv * A).toEuclideanLin (x - x_star)⟫ := by
        calc ⟪(A.pinv * A).toEuclideanLin (x - x₀_hat), x - x_star⟫
            = ⟪(A.pinv * A)ᵀ.toEuclideanLin (x - x₀_hat), x - x_star⟫ := by rw [hsymm]
          _ = ⟪x - x₀_hat, (A.pinv * A).toEuclideanLin (x - x_star)⟫ := by
              rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
                Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      have hnull : (A.pinv * A).toEuclideanLin (x - x_star) = 0 := by
        rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hdiff_ker, map_zero]
      rw [hcomm, hnull, inner_zero_right]
    rw [show x - x₀_hat = (x_star - x₀_hat) + (x - x_star) by abel, norm_add_sq_real, horth]
    ring
  refine ⟨hfeas, hpyth, x_star, ⟨hfeas, fun z hz ↦ ?_⟩, fun x' ⟨hx'feas, hx'min⟩ ↦ ?_⟩
  · linarith [hpyth z hz, sq_nonneg ‖z - x_star‖]
  · have hle := hx'min x_star hfeas
    have hsq := hpyth x' hx'feas
    have hnorm0 : ‖x' - x_star‖ ^ 2 = 0 := by linarith [hle, hsq, sq_nonneg ‖x' - x_star‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

omit [DecidableEq m] in
private lemma pinv_orthogonal_diag (Q : Matrix.orthogonalGroup n ℝ) (d : n → ℝ) :
    ((Q : Matrix n n ℝ) * Matrix.diagonal d * (Q : Matrix n n ℝ)ᵀ).pinv =
      (Q : Matrix n n ℝ) * Matrix.diagonal (fun i ↦ (d i)⁻¹) * (Q : Matrix n n ℝ)ᵀ := by
  let Qm : Matrix n n ℝ := Q
  let D : Matrix n n ℝ := Matrix.diagonal d
  let Dinv : Matrix n n ℝ := Matrix.diagonal (fun i ↦ (d i)⁻¹)
  have hQl : Qmᵀ * Qm = 1 := by
    simpa only [Qm, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Matrix.mem_unitaryGroup_iff'.mp Q.property
  have hcommD : D * Dinv = Dinv * D := by
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, mul_comm]
  have hDDinvD : D * Dinv * D = D := by
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hdi : d i = 0 <;> simp [hdi]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hDinvDDinv : Dinv * D * Dinv = Dinv := by
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hdi : d i = 0 <;> simp [hdi]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hprod : ∀ X Y : Matrix n n ℝ,
      (Qm * X * Qmᵀ) * (Qm * Y * Qmᵀ) = Qm * (X * Y) * Qmᵀ := fun X Y ↦ by
    calc (Qm * X * Qmᵀ) * (Qm * Y * Qmᵀ)
        = Qm * (X * (Qmᵀ * Qm) * Y) * Qmᵀ := by simp only [Matrix.mul_assoc]
      _ = Qm * (X * Y) * Qmᵀ := by rw [hQl, Matrix.mul_one]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hprod, hprod, hDDinvD]
  · rw [hprod, hprod, hDinvDDinv]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hprod]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
    rw [← Matrix.mul_assoc, hcommD]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hprod]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
    rw [← Matrix.mul_assoc, ← hcommD]

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
private lemma pinv_smul_of_ne_zero {k l : Type*} [Fintype k] [Fintype l]
    {c : ℝ} (hc : c ≠ 0) (M : Matrix k l ℝ) :
    (c • M).pinv = c⁻¹ • M.pinv := by
  have hMP := Matrix.isMoorePenroseInverse_pinv M
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show c * (c⁻¹ * c) = c by field_simp [hc], hMP.1]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show c⁻¹ * (c * c⁻¹) = c⁻¹ by field_simp [hc], hMP.2.1]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact hMP.2.2.1
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    exact hMP.2.2.2

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
private lemma pinv_transpose_real {k l : Type*} [Fintype k] [Fintype l]
    (M : Matrix k l ℝ) :
    Mᵀ.pinv = M.pinvᵀ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose M

/-- Unconditional Moore–Penrose analogue of `inv_regularizedNormal_mul_transpose`, valid for all
`α_t, σ_y, σ_t` including `σ_y = 0`. -/
theorem pinv_regularizedNormal_mul_transpose (A : Matrix m n ℝ) (α_t σ_y σ_t : ℝ) :
    (regularizedNormalMatrix A α_t σ_y σ_t).pinv * Aᵀ =
      Aᵀ * (regularizedNormalMatrix Aᵀ α_t σ_y σ_t).pinv := by
  by_cases hunit : α_t ≠ 0 ∧ σ_y ≠ 0
  · rw [Matrix.IsUnit.pinv_eq_inv (isUnit_regularizedNormalMatrix A hunit.1 hunit.2 σ_t),
      Matrix.IsUnit.pinv_eq_inv (isUnit_regularizedNormalMatrix Aᵀ hunit.1 hunit.2 σ_t)]
    exact inv_regularizedNormal_mul_transpose A hunit.1 hunit.2 σ_t
  · have hprod0 : α_t ^ 2 * σ_y ^ 2 = 0 := by
      rcases not_and_or.mp hunit with hα0 | hσy0
      · push Not at hα0; simp [hα0]
      · push Not at hσy0; simp [hσy0]
    simp only [regularizedNormalMatrix_apply, hprod0, zero_smul, zero_add,
      Matrix.transpose_transpose]
    by_cases hσt : σ_t = 0
    · simp [hσt, Matrix.pinv_zero]
    · have hc : σ_t ^ 2 ≠ 0 := pow_ne_zero 2 hσt
      rw [pinv_smul_of_ne_zero hc, pinv_smul_of_ne_zero hc, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.pinv_transpose_mul_self_mul_transpose A]
      have htr := congrArg Matrix.transpose (Matrix.pinv_transpose_mul_self_mul_transpose Aᵀ)
      simp only [Matrix.transpose_transpose, Matrix.transpose_mul, ← pinv_transpose_real] at htr
      rw [htr]

omit [DecidableEq m] in
/-- Matrix limit `(ε • 1 + Aᵀ * A)⁻¹ * Aᵀ → A.pinv` as `ε → 0⁺`. -/
theorem tendsto_inv_smul_one_add_transpose_mul_self_mul_transpose (A : Matrix m n ℝ) :
    Tendsto (fun ε : ℝ ↦ (ε • (1 : Matrix n n ℝ) + Aᵀ * A)⁻¹ * Aᵀ) (𝓝[>] 0) (𝓝 A.pinv) := by
  have hAtA : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  obtain ⟨Q, d, hd, hQeq⟩ := hAtA.exists_orthogonal_mul_diagonal_mul_transpose
  let s : n → ℝ := fun i ↦ Real.sqrt (d i)
  have hs2 : ∀ i, s i ^ 2 = d i := fun i ↦ Real.sq_sqrt (hd i)
  let B : Matrix n m ℝ := (Q : Matrix n n ℝ)ᵀ * Aᵀ
  have hQl : (Q : Matrix n n ℝ)ᵀ * (Q : Matrix n n ℝ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp Q.property
  have hQr : (Q : Matrix n n ℝ) * (Q : Matrix n n ℝ)ᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp Q.property
  have hBB : B * Bᵀ = Matrix.diagonal d := by
    calc B * Bᵀ
        = (Q : Matrix n n ℝ)ᵀ * (Aᵀ * A) * (Q : Matrix n n ℝ) := by
          simp [B, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((Q : Matrix n n ℝ)ᵀ * (Q : Matrix n n ℝ)) * Matrix.diagonal d *
            ((Q : Matrix n n ℝ)ᵀ * (Q : Matrix n n ℝ)) := by
          rw [hQeq]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hQl, Matrix.one_mul, Matrix.mul_one]
  have hBzero : ∀ i j, s i = 0 → B i j = 0 := by
    intro i j hsi
    have hdiag := congrArg (fun M : Matrix n n ℝ ↦ M i i) hBB
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq] at hdiag
    have hdi0 : d i = 0 := by rw [← hs2 i, hsi, sq, mul_zero]
    rw [hdi0] at hdiag
    have hle : B i j * B i j ≤ ∑ k : m, B i k * B i k :=
      Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (B i k)) (Finset.mem_univ j)
    have hge : 0 ≤ B i j * B i j := mul_self_nonneg (B i j)
    exact mul_self_eq_zero.mp (by linarith)
  have hlim : (Q : Matrix n n ℝ) * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * B) = A.pinv := by
    calc (Q : Matrix n n ℝ) * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * B)
        = ((Q : Matrix n n ℝ) * Matrix.diagonal (fun i ↦ (d i)⁻¹) * (Q : Matrix n n ℝ)ᵀ) * Aᵀ := by
          simp only [B, Matrix.mul_assoc]
      _ = (Aᵀ * A).pinv * Aᵀ := by rw [← pinv_orthogonal_diag Q d, ← hQeq]
      _ = A.pinv := Matrix.pinv_transpose_mul_self_mul_transpose A
  have hinner : Tendsto (fun ε : ℝ ↦ Matrix.diagonal (fun i ↦ (s i ^ 2 + ε)⁻¹) * B)
      (𝓝[>] 0) (𝓝 (Matrix.diagonal (fun i ↦ (d i)⁻¹) * B)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp only [Matrix.diagonal_mul]
    have hlim_i : Tendsto (fun ε : ℝ ↦ (s i / (s i ^ 2 + ε)) * ((s i)⁻¹ * B i j))
        (𝓝[>] 0) (𝓝 ((s i)⁻¹ * ((s i)⁻¹ * B i j))) :=
      (Real.tendsto_div_sq_add_nhdsGT_zero (s i)).mul_const _
    have heq_target : (s i)⁻¹ * ((s i)⁻¹ * B i j) = (d i)⁻¹ * B i j := by
      rw [← mul_assoc, ← hs2 i, sq, mul_inv]
    rw [heq_target] at hlim_i
    refine hlim_i.congr' (Eventually.of_forall fun ε ↦ ?_)
    by_cases hsi : s i = 0
    · simp [hsi, hBzero i j hsi]
    · field_simp [hsi]
  have hmulQ : Continuous (fun M : Matrix n m ℝ ↦ (Q : Matrix n n ℝ) * M) := by fun_prop
  have houter := (hmulQ.tendsto _).comp hinner
  rw [hlim] at houter
  refine houter.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hreg : ε • (1 : Matrix n n ℝ) + Aᵀ * A =
      (Q : Matrix n n ℝ) * Matrix.diagonal (fun i ↦ s i ^ 2 + ε) * (Q : Matrix n n ℝ)ᵀ := by
    have h1 : ε • (1 : Matrix n n ℝ) =
        (Q : Matrix n n ℝ) * Matrix.diagonal (fun _ ↦ ε) * (Q : Matrix n n ℝ)ᵀ := by
      have hd : Matrix.diagonal (fun _ : n ↦ ε) = ε • (1 : Matrix n n ℝ) := by
        rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
        congr 1; ext i; simp
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQr]
    rw [h1, hQeq, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [hs2 i, add_comm]
    · simp [Matrix.diagonal_apply_ne _ hij]
  dsimp only [Function.comp_def]
  rw [hreg, Matrix.inv_orthogonal_mul_diagonal_mul_transpose Q (fun i ↦ by positivity)]
  simp only [B, Matrix.mul_assoc]

/-- Noiseless limit (`σ_y → 0⁺`): MAP guidance converges to `A.pinv.toEuclideanLin v`. -/
theorem tendsto_mapGuidance_nhdsGT_zero (A : Matrix m n ℝ) {α_t σ_t : ℝ}
    (hα : α_t ≠ 0) (hσt : σ_t ≠ 0) (v : EuclideanSpace ℝ m) :
    Tendsto
      (fun σ_y ↦ σ_t ^ 2 • (regularizedNormalMatrix A α_t σ_y σ_t)⁻¹.toEuclideanLin
        (Aᵀ.toEuclideanLin v))
      (𝓝[>] 0) (𝓝 (A.pinv.toEuclideanLin v)) := by
  let c : ℝ := α_t ^ 2 / σ_t ^ 2
  have hc : 0 < c := by positivity
  have hε : Tendsto (fun σ_y : ℝ ↦ c * σ_y ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont_sq : Continuous (fun σ_y : ℝ ↦ c * σ_y ^ 2) := by fun_prop
      simpa using (hcont_sq.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ_y (hσy : 0 < σ_y)
      exact mul_pos hc (sq_pos_of_pos hσy)
  have hmat := (tendsto_inv_smul_one_add_transpose_mul_self_mul_transpose A).comp hε
  have hcont : Continuous (fun M : Matrix n m ℝ ↦ M.toEuclideanLin v) := by
    have hpi : Continuous (fun M : Matrix n m ℝ ↦ fun i : n ↦ ∑ j : m, M i j * v j) := by
      fun_prop
    exact (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).comp hpi
  refine ((hcont.tendsto A.pinv).comp hmat).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ_y (hσy : 0 < σ_y)
  have hunit : IsUnit ((c * σ_y ^ 2) • (1 : Matrix n n ℝ) + Aᵀ * A) := by
    have hp : ((c * σ_y ^ 2) • (1 : Matrix n n ℝ) + Aᵀ * A).PosDef :=
      (Matrix.PosDef.one.smul (mul_pos hc (sq_pos_of_pos hσy))).add_posSemidef (by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self A)
    exact hp.isUnit
  have hscale : regularizedNormalMatrix A α_t σ_y σ_t =
      σ_t ^ 2 • ((c * σ_y ^ 2) • (1 : Matrix n n ℝ) + Aᵀ * A) := by
    simp only [regularizedNormalMatrix_apply, smul_add, smul_smul, c]
    congr 1; congr 1; field_simp [hσt]
  dsimp only [Function.comp_def]
  rw [hscale, inv_smul_eq_of_isUnit hunit (pow_ne_zero 2 hσt), Matrix.toLpLin_mul_same,
    LinearMap.comp_apply, map_smul, LinearMap.smul_apply, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero 2 hσt), one_smul]

/-- For row-orthonormal `A` (`A * Aᵀ = 1`), the MAP normal inverse on `range Aᵀ` simplifies to
scalar scaling by `(σ_y ^ 2 + σ_t ^ 2 / α_t ^ 2)⁻¹`. -/
theorem mapGuidance_of_mul_transpose_eq_one (A : Matrix m n ℝ) (hAAt : A * Aᵀ = 1)
    {α_t σ_y : ℝ} (hα : α_t ≠ 0) (hσy : σ_y ≠ 0) (σ_t : ℝ)
    (v : EuclideanSpace ℝ m) :
    (mapNormalMatrix A σ_y σ_t α_t)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin v) =
      (σ_y ^ 2 + σ_t ^ 2 / α_t ^ 2)⁻¹ • Aᵀ.toEuclideanLin v := by
  have hM : (mapNormalMatrix A σ_y σ_t α_t)⁻¹ * Aᵀ =
      (σ_y ^ 2 + σ_t ^ 2 / α_t ^ 2)⁻¹ • Aᵀ := by
    have hL := isUnit_mapNormalMatrix A hσy σ_t α_t
    have hR : IsUnit (σ_y ^ 2 • (1 : Matrix m m ℝ) + (σ_t ^ 2 / α_t ^ 2) • (A * Aᵀ)) := by
      rw [hAAt, ← add_smul]
      exact Matrix.PosDef.isUnit (Matrix.PosDef.one.smul (by positivity))
    rw [mapNormalMatrix_apply, inv_add_transpose_mul_eq_of_isUnit A _ _ hL hR, hAAt, ← add_smul,
      inv_smul_eq_of_isUnit Matrix.PosDef.one.isUnit (by positivity), inv_one,
      Matrix.mul_smul, Matrix.mul_one]
  rw [← LinearMap.comp_apply _ Aᵀ.toEuclideanLin, ← Matrix.toLpLin_mul_same, hM,
    map_smul, LinearMap.smul_apply]

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- Unconditional VE-SDE Euler–Maruyama discretization step. -/
def veSDEUncondStep (σ_prev σ_curr : ℝ)
    (x_curr s z : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  x_curr + (σ_curr ^ 2 - σ_prev ^ 2) • s + Real.sqrt (σ_curr ^ 2 - σ_prev ^ 2) • z

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- Definitional unfolding of `veSDEUncondStep`. -/
theorem veSDEUncondStep_def :
    veSDEUncondStep (n := n) = fun σ_prev σ_curr x_curr s z ↦
      x_curr + (σ_curr ^ 2 - σ_prev ^ 2) • s + Real.sqrt (σ_curr ^ 2 - σ_prev ^ 2) • z := by
  rfl

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- Evaluation formula for `veSDEUncondStep`. -/
@[simp, grind =]
theorem veSDEUncondStep_apply (σ_prev σ_curr : ℝ) (x_curr s z : EuclideanSpace ℝ n) :
    veSDEUncondStep σ_prev σ_curr x_curr s z =
      x_curr + (σ_curr ^ 2 - σ_prev ^ 2) • s + Real.sqrt (σ_curr ^ 2 - σ_prev ^ 2) • z := by
  rfl

/-- Conditional VE-SDE measurement-guided discretization step. -/
def veSDECondStep (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (σ_prev σ_curr σ_y : ℝ)
    (x_curr s z : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  let x₀_hat := x_curr + σ_curr ^ 2 • s
  veSDEUncondStep σ_prev σ_curr x_curr s z -
    (σ_curr ^ 2 - σ_prev ^ 2) •
      (regularizedNormalMatrix A 1 σ_y σ_curr)⁻¹.toEuclideanLin
        (Aᵀ.toEuclideanLin (A.toEuclideanLin x₀_hat - y))

/-- Definitional unfolding of `veSDECondStep`. -/
theorem veSDECondStep_def :
    veSDECondStep (m := m) (n := n) = fun A y σ_prev σ_curr σ_y x_curr s z ↦
      let x₀_hat := x_curr + σ_curr ^ 2 • s
      veSDEUncondStep σ_prev σ_curr x_curr s z -
        (σ_curr ^ 2 - σ_prev ^ 2) •
          (regularizedNormalMatrix A 1 σ_y σ_curr)⁻¹.toEuclideanLin
            (Aᵀ.toEuclideanLin (A.toEuclideanLin x₀_hat - y)) := by
  rfl

/-- Evaluation formula for `veSDECondStep`. -/
@[simp, grind =]
theorem veSDECondStep_apply (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (σ_prev σ_curr σ_y : ℝ) (x_curr s z : EuclideanSpace ℝ n) :
    veSDECondStep A y σ_prev σ_curr σ_y x_curr s z =
      veSDEUncondStep σ_prev σ_curr x_curr s z -
        (σ_curr ^ 2 - σ_prev ^ 2) •
          (regularizedNormalMatrix A 1 σ_y σ_curr)⁻¹.toEuclideanLin
            (Aᵀ.toEuclideanLin (A.toEuclideanLin (x_curr + σ_curr ^ 2 • s) - y)) := by
  rfl

/-- Equivalence of `veSDECondStep` with Tweedie score replacement by `mapClosedFormSol` (`α_t = 1`)
and matching post-guidance coefficient at `α = 1`, `ξ = 1 - (σ_prev / σ_curr) ^ 2`. -/
theorem veSDE_interp_guidance_eq (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (σ_prev σ_curr σ_y : ℝ) (hσ : σ_curr ≠ 0) (hσy : σ_y ≠ 0) (hord : 0 ≤ σ_prev)
    (hle : σ_prev ≤ σ_curr) (x_curr s z : EuclideanSpace ℝ n) :
    let x₀_hat := x_curr + σ_curr ^ 2 • s
    let μ_cond := mapClosedFormSol A y x₀_hat σ_y 1 σ_curr
    let s_cond := (σ_curr ^ 2)⁻¹ • (μ_cond - x_curr)
    let ξ := 1 - (σ_prev / σ_curr) ^ 2
    veSDECondStep A y σ_prev σ_curr σ_y x_curr s z =
      veSDEUncondStep σ_prev σ_curr x_curr s_cond z ∧
      1 * (σ_curr / 1 - Real.sqrt (1 - ξ) * (σ_prev / 1)) * σ_curr = σ_curr ^ 2 - σ_prev ^ 2 := by
  intro x₀_hat μ_cond s_cond ξ
  have hdiff := mapClosedFormSol_sub_hat_eq A y x₀_hat one_ne_zero hσy σ_curr
  have hx : μ_cond - x_curr = (μ_cond - x₀_hat) + σ_curr ^ 2 • s := by
    simp only [x₀_hat]; abel
  have hs_diff : s_cond - s =
      (regularizedNormalMatrix A 1 σ_y σ_curr)⁻¹.toEuclideanLin
        (Aᵀ.toEuclideanLin (y - A.toEuclideanLin x₀_hat)) := by
    calc s_cond - s
        = (σ_curr ^ 2)⁻¹ • ((μ_cond - x₀_hat) + σ_curr ^ 2 • s) - s := by simp [s_cond, hx]
      _ = (σ_curr ^ 2)⁻¹ • (μ_cond - x₀_hat) +
            ((σ_curr ^ 2)⁻¹ • (σ_curr ^ 2 • s) - s) := by rw [smul_add]; abel
      _ = (σ_curr ^ 2)⁻¹ • (μ_cond - x₀_hat) := by
          rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hσ), one_smul, sub_self, add_zero]
      _ = (regularizedNormalMatrix A 1 σ_y σ_curr)⁻¹.toEuclideanLin
            (Aᵀ.toEuclideanLin (y - A.toEuclideanLin x₀_hat)) := by
          rw [hdiff, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hσ), one_smul]
  refine ⟨?_, ?_⟩
  · have hstep : veSDEUncondStep σ_prev σ_curr x_curr s_cond z -
        veSDEUncondStep σ_prev σ_curr x_curr s z =
        (σ_curr ^ 2 - σ_prev ^ 2) • (s_cond - s) := by
      simp only [veSDEUncondStep_apply, smul_sub]; abel
    rw [hs_diff, show y - A.toEuclideanLin x₀_hat = -(A.toEuclideanLin x₀_hat - y) by abel,
      map_neg, map_neg, smul_neg] at hstep
    rw [veSDECondStep_apply]
    calc veSDEUncondStep σ_prev σ_curr x_curr s z - (σ_curr ^ 2 - σ_prev ^ 2) •
          (regularizedNormalMatrix A 1 σ_y σ_curr)⁻¹.toEuclideanLin
            (Aᵀ.toEuclideanLin (A.toEuclideanLin x₀_hat - y))
        = veSDEUncondStep σ_prev σ_curr x_curr s z +
            (veSDEUncondStep σ_prev σ_curr x_curr s_cond z -
              veSDEUncondStep σ_prev σ_curr x_curr s z) := by
          rw [hstep, sub_eq_add_neg]
      _ = veSDEUncondStep σ_prev σ_curr x_curr s_cond z := by abel
  · have hsqrt : Real.sqrt (1 - ξ) = σ_prev / σ_curr := by
      rw [show 1 - ξ = (σ_prev / σ_curr) ^ 2 by simp [ξ],
        Real.sqrt_sq (div_nonneg hord (le_trans hord hle))]
    rw [hsqrt]
    field_simp [hσ]

end SVDNoiselessVE

end Papers.arxiv_2503_10237
