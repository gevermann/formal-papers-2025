module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Charles Kulick, Sui Tang,
   "Data-driven Learning of Interaction Laws in Multispecies Particle Systems with Gaussian
   Processes: Convergence Theory and Applications", arXiv:2511.02053 (v1),
   https://arxiv.org/abs/2511.02053. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02053.GaussianProcess
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Cholesky-Based Gaussian Process Prediction Algorithm (Algorithm 1)

Formalizes Algorithm 1 (`\label{Algorithm}`, lines 672–689) of Jinchao Feng, Charles Kulick, and
Sui Tang, *Data-driven Learning of Interaction Laws in Multispecies Particle Systems with Gaussian
Processes: Convergence Theory and Applications* (`arXiv:2511.02053v1`), using `TauCeti.cholesky`
on the positive-definite noisy observation covariance matrix, under standard Lean axioms.

## Main declarations

* `obsIndexEquiv`, `noisyCovFinMatrix`, `noisyCovPosDefMatrix`, `noisyCovCholesky`: canonical
  indexing of `ObsIdx d N₁ N₂ M L` into `Fin (d * totalAgents N₁ N₂ * M * L)` and Cholesky
  factorization
  $L := \mathrm{cholesky}(K_{\boldsymbol{\phi}}(\mathbb{X}, \mathbb{X}) + \sigma^2 I)$.
* `choleskyForwardSolve`, `choleskyBackSolve`, `choleskyGamma`, `choleskyCrossCovVec`,
  `choleskyVarVec`, `choleskyPosteriorMean`, `choleskyPosteriorVar`,
  `choleskyNegLogMarginalLikelihood`: triangular solves
  $\gamma := L^T \backslash (L \backslash \mathbb{Z})$,
  $\mathbf{v}_{pq} := L \backslash K_{pq}^*$, Cholesky predictive mean and variance, and the
  Cholesky log marginal likelihood formula.
* `choleskyPosteriorMean_eq_gpPosteriorMean`, `choleskyPosteriorVar_eq_gpPosteriorVar`,
  `choleskyNegLogMarginalLikelihood_eq_gpNegLogMarginalLikelihood`: exact algebraic equivalence of
  Algorithm 1 with `gpPosteriorMean`, `gpPosteriorVar`, and `gpNegLogMarginalLikelihood`.
* `nlml_theta_trace_gradient_eq_zero_of_isLocalMin`,
  `nlml_sigma_trace_gradient_eq_zero_of_isLocalMin`: first-order NLML stationarity conditions for
  Step 1 (`\eqref{eqtheta}`–`\eqref{eqsigma}`).

## Source correspondence

* Section 3.3, Algorithm 1 (`\label{Algorithm}`, `main_file.tex:672–689`): `noisyCovCholesky`,
  `choleskyGamma`, `choleskyVarVec`, `choleskyPosteriorMean`, `choleskyPosteriorVar`,
  `choleskyPosteriorMean_eq_gpPosteriorMean`, `choleskyPosteriorVar_eq_gpPosteriorVar`,
  `nlml_theta_trace_gradient_eq_zero_of_isLocalMin`,
  `nlml_sigma_trace_gradient_eq_zero_of_isLocalMin`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped Matrix

namespace Papers.arxiv_2511_02053

/-! ### Reindexing and Cholesky factorization of the noisy GP covariance -/

/-- Equivalence between `ObsIdx d N₁ N₂ M L` and `Fin (d * totalAgents N₁ N₂ * M * L)`. -/
noncomputable def obsIndexEquiv (d N₁ N₂ M L : ℕ) :
    ObsIdx d N₁ N₂ M L ≃ Fin (d * totalAgents N₁ N₂ * M * L) :=
  Fintype.equivFinOfCardEq (card_obsIdx d N₁ N₂ M L)

/-- Unfolding equation for `obsIndexEquiv`. -/
theorem obsIndexEquiv_def (d N₁ N₂ M L : ℕ) :
    obsIndexEquiv d N₁ N₂ M L = Fintype.equivFinOfCardEq (card_obsIdx d N₁ N₂ M L) := by
  unfold obsIndexEquiv; rfl

/-- Noisy GP covariance matrix `datasetNoisyCov K Xdata σ` reindexed onto
`Fin (d * totalAgents N₁ N₂ * M * L)` for `TauCeti.cholesky`. -/
noncomputable def noisyCovFinMatrix {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (σ : ℝ) :
    Matrix (Fin (d * totalAgents N₁ N₂ * M * L)) (Fin (d * totalAgents N₁ N₂ * M * L)) ℝ :=
  Matrix.reindex (obsIndexEquiv d N₁ N₂ M L) (obsIndexEquiv d N₁ N₂ M L)
    (datasetNoisyCov K Xdata σ)

/-- Unfolding equation for `noisyCovFinMatrix`. -/
theorem noisyCovFinMatrix_def {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (σ : ℝ) :
    noisyCovFinMatrix K Xdata σ =
      Matrix.reindex (obsIndexEquiv d N₁ N₂ M L) (obsIndexEquiv d N₁ N₂ M L)
        (datasetNoisyCov K Xdata σ) := by
  unfold noisyCovFinMatrix; rfl

/-- Strict positive definiteness of `noisyCovFinMatrix` when `datasetNoisyCov K Xdata σ` is
positive definite. -/
theorem posDef_noisyCovFinMatrix {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) :
    (noisyCovFinMatrix K Xdata σ).PosDef := by
  rw [noisyCovFinMatrix_def, Matrix.reindex_apply]
  exact hcov.submatrix (obsIndexEquiv d N₁ N₂ M L).symm.injective

/-- Positive-definite matrix bundle `TauCeti.PosDefMatrix` wrapping `noisyCovFinMatrix`. -/
noncomputable def noisyCovPosDefMatrix {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) :
    TauCeti.PosDefMatrix (d * totalAgents N₁ N₂ * M * L) :=
  ⟨⟨noisyCovFinMatrix K Xdata σ,
      Matrix.isHermitian_iff_isSelfAdjoint.1 (posDef_noisyCovFinMatrix hcov).1⟩,
    posDef_noisyCovFinMatrix hcov⟩

/-- Unfolding equation for the underlying matrix of `noisyCovPosDefMatrix`. -/
theorem noisyCovPosDefMatrix_coe {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) :
    ((noisyCovPosDefMatrix hcov).1 :
      Matrix (Fin (d * totalAgents N₁ N₂ * M * L)) (Fin (d * totalAgents N₁ N₂ * M * L)) ℝ) =
      noisyCovFinMatrix K Xdata σ := by
  unfold noisyCovPosDefMatrix; rfl

/-- Algorithm 1 Step 2: lower-triangular Cholesky factor with positive
diagonal $L := \mathrm{cholesky}(K_{\boldsymbol{\phi}}(\mathbb{X}, \mathbb{X}) + \sigma^2 I)$. -/
noncomputable def noisyCovCholesky {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) :
    TauCeti.PosDiagLowerTriangular (d * totalAgents N₁ N₂ * M * L) :=
  TauCeti.cholesky (noisyCovPosDefMatrix hcov)

/-- Unfolding equation for `noisyCovCholesky`. -/
theorem noisyCovCholesky_def {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) :
    noisyCovCholesky hcov = TauCeti.cholesky (noisyCovPosDefMatrix hcov) := by
  unfold noisyCovCholesky; rfl

/-- Cholesky reconstruction $L L^T = K_{\boldsymbol{\phi}}(\mathbb{X}, \mathbb{X}) + \sigma^2 I$
in `Fin (d * totalAgents N₁ N₂ * M * L)` coordinates. -/
theorem noisyCovCholesky_mul_transpose {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) :
    (noisyCovCholesky hcov).1 * ((noisyCovCholesky hcov).1)ᵀ =
      noisyCovFinMatrix K Xdata σ := by
  rw [noisyCovCholesky_def, TauCeti.cholesky_mul_transpose, noisyCovPosDefMatrix_coe]

private lemma det_posDiagLowerTriangular_pos {p : ℕ}
    (L : TauCeti.PosDiagLowerTriangular p) : 0 < L.1.det := by
  rw [Matrix.det_of_isLowerTriangular L.1 L.2.1]
  exact Finset.prod_pos fun i _ ↦ L.2.2 i

private lemma inv_mul_transpose_inv_eq_cholesky_inv {p : ℕ}
    (L : TauCeti.PosDiagLowerTriangular p) :
    ((L.1)ᵀ)⁻¹ * (L.1)⁻¹ = (L.1 * (L.1)ᵀ)⁻¹ := by
  have hdetL : L.1.det ≠ 0 := (det_posDiagLowerTriangular_pos L).ne'
  have hdetLT : (L.1)ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hdetP : (L.1 * (L.1)ᵀ).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hdetL hdetLT
  refine (Matrix.inv_eq_right_inv ?_).symm
  calc (L.1 * (L.1)ᵀ) * (((L.1)ᵀ)⁻¹ * (L.1)⁻¹)
      = L.1 * ((L.1)ᵀ * ((L.1)ᵀ)⁻¹) * (L.1)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = L.1 * 1 * (L.1)⁻¹ := by rw [Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hdetLT)]
    _ = L.1 * (L.1)⁻¹ := by rw [Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hdetL)

/-- Log determinant via the positive diagonal of the Cholesky factor:
$\log\det(C) = 2 \sum_i \log L_{ii}$. -/
theorem log_det_datasetNoisyCov_eq_cholesky {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) :
    Real.log (datasetNoisyCov K Xdata σ).det =
      2 * ∑ i, Real.log ((noisyCovCholesky hcov).1 i i) := by
  set Lchol := noisyCovCholesky hcov
  have hdet_eq : (datasetNoisyCov K Xdata σ).det = (Lchol.1.det) ^ 2 := by
    calc (datasetNoisyCov K Xdata σ).det
        = (noisyCovFinMatrix K Xdata σ).det := by
          rw [noisyCovFinMatrix_def, Matrix.det_reindex_self]
      _ = (Lchol.1 * (Lchol.1)ᵀ).det := by rw [noisyCovCholesky_mul_transpose hcov]
      _ = Lchol.1.det * (Lchol.1)ᵀ.det := Matrix.det_mul _ _
      _ = (Lchol.1.det) ^ 2 := by rw [Matrix.det_transpose, sq]
  have hdiag_pos : ∀ i, 0 < Lchol.1 i i := Lchol.2.2
  rw [hdet_eq, Matrix.det_of_isLowerTriangular Lchol.1 Lchol.2.1,
    Real.log_pow, Real.log_prod fun i _ ↦ (hdiag_pos i).ne']
  norm_num

/-! ### Triangular solves, Cholesky predictions, and equivalence with GP formulas -/

/-- Forward substitution $L \backslash b := L^{-1} b$ for a lower-triangular matrix $L$. -/
noncomputable def choleskyForwardSolve {p : ℕ} (Lmat : Matrix (Fin p) (Fin p) ℝ)
    (b : Fin p → ℝ) : Fin p → ℝ :=
  Lmat⁻¹ *ᵥ b

/-- Unfolding equation for `choleskyForwardSolve`. -/
theorem choleskyForwardSolve_def {p : ℕ} (Lmat : Matrix (Fin p) (Fin p) ℝ) (b : Fin p → ℝ) :
    choleskyForwardSolve Lmat b = Lmat⁻¹ *ᵥ b := by
  unfold choleskyForwardSolve; rfl

/-- Backward substitution $L^T \backslash y := (L^T)^{-1} y$ for the transpose of a
lower-triangular matrix $L$. -/
noncomputable def choleskyBackSolve {p : ℕ} (Lmat : Matrix (Fin p) (Fin p) ℝ)
    (y : Fin p → ℝ) : Fin p → ℝ :=
  (Lmatᵀ)⁻¹ *ᵥ y

/-- Unfolding equation for `choleskyBackSolve`. -/
theorem choleskyBackSolve_def {p : ℕ} (Lmat : Matrix (Fin p) (Fin p) ℝ) (y : Fin p → ℝ) :
    choleskyBackSolve Lmat y = (Lmatᵀ)⁻¹ *ᵥ y := by
  unfold choleskyBackSolve; rfl

/-- Algorithm 1 Step 3:
$\gamma := L^T \backslash (L \backslash \mathbb{Z})$. -/
noncomputable def choleskyGamma {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) :
    Fin (d * totalAgents N₁ N₂ * M * L) → ℝ :=
  choleskyBackSolve (noisyCovCholesky hcov).1
    (choleskyForwardSolve (noisyCovCholesky hcov).1
      (Zdata ∘ (obsIndexEquiv d N₁ N₂ M L).symm))

/-- Unfolding equation for `choleskyGamma`. -/
theorem choleskyGamma_def {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) :
    choleskyGamma hcov Zdata =
      choleskyBackSolve (noisyCovCholesky hcov).1
        (choleskyForwardSolve (noisyCovCholesky hcov).1
          (Zdata ∘ (obsIndexEquiv d N₁ N₂ M L).symm)) := by
  unfold choleskyGamma; rfl

/-- Algorithm 1 Step 4: reindexed cross-covariance vector
$K_{pq}^* := K_{\boldsymbol{\phi}, \phi^{pq}}(\mathbb{X}, r^*)$. -/
noncomputable def choleskyCrossCovVec {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) (rStar : ℝ) :
    Fin (d * totalAgents N₁ N₂ * M * L) → ℝ :=
  forceKernelCrossCov K Xdata pq rStar ∘ (obsIndexEquiv d N₁ N₂ M L).symm

/-- Unfolding equation for `choleskyCrossCovVec`. -/
theorem choleskyCrossCovVec_def {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) (rStar : ℝ) :
    choleskyCrossCovVec K Xdata pq rStar =
      forceKernelCrossCov K Xdata pq rStar ∘ (obsIndexEquiv d N₁ N₂ M L).symm := by
  unfold choleskyCrossCovVec; rfl

/-- Algorithm 1 Step 5: Cholesky predictive mean
$\bar\phi^{pq}(r^*) := (K_{pq}^*)^T \gamma$. -/
noncomputable def choleskyPosteriorMean {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) (Zdata : ObsIdx d N₁ N₂ M L → ℝ)
    (pq : SpeciesPair) (rStar : ℝ) : ℝ :=
  choleskyCrossCovVec K Xdata pq rStar ⬝ᵥ choleskyGamma hcov Zdata

/-- Unfolding equation for `choleskyPosteriorMean`. -/
theorem choleskyPosteriorMean_def {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) (Zdata : ObsIdx d N₁ N₂ M L → ℝ)
    (pq : SpeciesPair) (rStar : ℝ) :
    choleskyPosteriorMean hcov Zdata pq rStar =
      choleskyCrossCovVec K Xdata pq rStar ⬝ᵥ choleskyGamma hcov Zdata := by
  unfold choleskyPosteriorMean; rfl

/-- Algorithm 1 Step 6: $\mathbf{v}_{pq} := L \backslash K_{pq}^*$. -/
noncomputable def choleskyVarVec {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) (pq : SpeciesPair) (rStar : ℝ) :
    Fin (d * totalAgents N₁ N₂ * M * L) → ℝ :=
  choleskyForwardSolve (noisyCovCholesky hcov).1 (choleskyCrossCovVec K Xdata pq rStar)

/-- Unfolding equation for `choleskyVarVec`. -/
theorem choleskyVarVec_def {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) (pq : SpeciesPair) (rStar : ℝ) :
    choleskyVarVec hcov pq rStar =
      choleskyForwardSolve (noisyCovCholesky hcov).1 (choleskyCrossCovVec K Xdata pq rStar) := by
  unfold choleskyVarVec; rfl

/-- Algorithm 1 Step 7: Cholesky predictive variance
$\mathrm{var}(\phi^{pq}(r^*)) := K^{pq}(r^*, r^*) - \mathbf{v}_{pq}^T \mathbf{v}_{pq}$. -/
noncomputable def choleskyPosteriorVar {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) (pq : SpeciesPair) (rStar : ℝ) : ℝ :=
  K pq rStar rStar - choleskyVarVec hcov pq rStar ⬝ᵥ choleskyVarVec hcov pq rStar

/-- Unfolding equation for `choleskyPosteriorVar`. -/
theorem choleskyPosteriorVar_def {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) (pq : SpeciesPair) (rStar : ℝ) :
    choleskyPosteriorVar hcov pq rStar =
      K pq rStar rStar - choleskyVarVec hcov pq rStar ⬝ᵥ choleskyVarVec hcov pq rStar := by
  unfold choleskyPosteriorVar; rfl

/-- Cholesky form of the negative log marginal likelihood:
$\frac{1}{2}\|L^{-1}\mathbb{Z}\|_2^2 + \sum_i \log L_{ii} + \frac{dNML}{2}\log(2\pi)$. -/
noncomputable def choleskyNegLogMarginalLikelihood {d N₁ N₂ M L : ℕ}
    {K : SpeciesPair → ℝ → ℝ → ℝ} {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) : ℝ :=
  let y := choleskyForwardSolve (noisyCovCholesky hcov).1 (Zdata ∘ (obsIndexEquiv d N₁ N₂ M L).symm)
  (1 / 2 : ℝ) * (y ⬝ᵥ y) + ∑ i, Real.log ((noisyCovCholesky hcov).1 i i) +
    (((d * totalAgents N₁ N₂ * M * L : ℕ) : ℝ) / 2) * Real.log (2 * Real.pi)

/-- Unfolding equation for `choleskyNegLogMarginalLikelihood`. -/
theorem choleskyNegLogMarginalLikelihood_def {d N₁ N₂ M L : ℕ}
    {K : SpeciesPair → ℝ → ℝ → ℝ} {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) :
    choleskyNegLogMarginalLikelihood hcov Zdata =
      let y := choleskyForwardSolve (noisyCovCholesky hcov).1
        (Zdata ∘ (obsIndexEquiv d N₁ N₂ M L).symm)
      (1 / 2 : ℝ) * (y ⬝ᵥ y) + ∑ i, Real.log ((noisyCovCholesky hcov).1 i i) +
        (((d * totalAgents N₁ N₂ * M * L : ℕ) : ℝ) / 2) * Real.log (2 * Real.pi) := by
  unfold choleskyNegLogMarginalLikelihood; rfl

private lemma reindex_inv_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (A : Matrix α α ℝ) :
    (Matrix.reindex e e A)⁻¹ = Matrix.reindex e e (A⁻¹) :=
  Matrix.inv_reindex e e A

private lemma quadForm_reindex_inv_eq {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (u v : ObsIdx d N₁ N₂ M L → ℝ) :
    (u ∘ (obsIndexEquiv d N₁ N₂ M L).symm) ⬝ᵥ
        ((noisyCovFinMatrix K Xdata σ)⁻¹ *ᵥ (v ∘ (obsIndexEquiv d N₁ N₂ M L).symm)) =
      u ⬝ᵥ ((datasetNoisyCov K Xdata σ)⁻¹ *ᵥ v) := by
  set e := obsIndexEquiv d N₁ N₂ M L
  rw [noisyCovFinMatrix_def, reindex_inv_eq e (datasetNoisyCov K Xdata σ)]
  simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  rw [← e.sum_comp]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
  simp only [Equiv.symm_apply_apply]; congr 1
  rw [← e.sum_comp]; refine Finset.sum_congr rfl fun idx' _ ↦ ?_
  simp only [Equiv.symm_apply_apply]

/-- Equivalence of `choleskyGamma` with the exact linear solve
`(datasetNoisyCov K Xdata σ)⁻¹ *ᵥ Zdata` under reindexing. -/
theorem choleskyGamma_eq_inv_mulVec {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) :
    choleskyGamma hcov Zdata =
      (noisyCovFinMatrix K Xdata σ)⁻¹ *ᵥ (Zdata ∘ (obsIndexEquiv d N₁ N₂ M L).symm) := by
  rw [choleskyGamma_def, choleskyBackSolve_def, choleskyForwardSolve_def, Matrix.mulVec_mulVec,
    inv_mul_transpose_inv_eq_cholesky_inv, noisyCovCholesky_mul_transpose hcov]

/-- Exact equivalence between Algorithm 1's Cholesky predictive mean and `gpPosteriorMean`
(`\label{Algorithm}`, `\eqref{eq:estimated phie}`). -/
theorem choleskyPosteriorMean_eq_gpPosteriorMean {d N₁ N₂ M L : ℕ}
    {K : SpeciesPair → ℝ → ℝ → ℝ} {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) (Zdata : ObsIdx d N₁ N₂ M L → ℝ)
    (pq : SpeciesPair) (rStar : ℝ) :
    choleskyPosteriorMean hcov Zdata pq rStar = gpPosteriorMean K Xdata σ Zdata pq rStar := by
  rw [choleskyPosteriorMean_def, choleskyCrossCovVec_def, choleskyGamma_eq_inv_mulVec,
    quadForm_reindex_inv_eq, gpPosteriorMean_def]

/-- Quadratic-form identity $\|L^{-1} b\|_2^2 = b^T (L L^T)^{-1} b$ for a Cholesky factor $L$. -/
private lemma dotProduct_inv_mulVec_self_eq {p : ℕ} (L : TauCeti.PosDiagLowerTriangular p)
    (b : Fin p → ℝ) :
    (L.1⁻¹ *ᵥ b) ⬝ᵥ (L.1⁻¹ *ᵥ b) = b ⬝ᵥ ((L.1 * L.1ᵀ)⁻¹ *ᵥ b) := by
  set Lmat := L.1
  calc (Lmat⁻¹ *ᵥ b) ⬝ᵥ (Lmat⁻¹ *ᵥ b)
      = ((Lmat⁻¹ *ᵥ b) ᵥ* Lmat⁻¹) ⬝ᵥ b := Matrix.dotProduct_mulVec _ _ _
    _ = ((Lmat⁻¹)ᵀ *ᵥ (Lmat⁻¹ *ᵥ b)) ⬝ᵥ b := by rw [← Matrix.mulVec_transpose]
    _ = b ⬝ᵥ ((Lmatᵀ)⁻¹ *ᵥ (Lmat⁻¹ *ᵥ b)) := by rw [dotProduct_comm, Matrix.transpose_nonsing_inv]
    _ = b ⬝ᵥ ((Lmat * Lmatᵀ)⁻¹ *ᵥ b) := by
        rw [Matrix.mulVec_mulVec, inv_mul_transpose_inv_eq_cholesky_inv L]

/-- Exact equivalence between Algorithm 1's Cholesky predictive variance and `gpPosteriorVar`
(`\label{Algorithm}`, `\eqref{eq:estimated var phie}`). -/
theorem choleskyPosteriorVar_eq_gpPosteriorVar {d N₁ N₂ M L : ℕ}
    {K : SpeciesPair → ℝ → ℝ → ℝ} {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) (pq : SpeciesPair) (rStar : ℝ) :
    choleskyPosteriorVar hcov pq rStar = gpPosteriorVar K Xdata σ pq rStar := by
  rw [choleskyPosteriorVar_def, choleskyVarVec_def, choleskyForwardSolve_def,
    dotProduct_inv_mulVec_self_eq (noisyCovCholesky hcov), noisyCovCholesky_mul_transpose hcov,
    choleskyCrossCovVec_def, quadForm_reindex_inv_eq, gpPosteriorVar_def]

/-- Exact equivalence between `choleskyNegLogMarginalLikelihood` and `gpNegLogMarginalLikelihood`
(`\label{Algorithm}`, `\eqref{eq:likelihood}`). -/
theorem choleskyNegLogMarginalLikelihood_eq_gpNegLogMarginalLikelihood {d N₁ N₂ M L : ℕ}
    {K : SpeciesPair → ℝ → ℝ → ℝ} {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) :
    choleskyNegLogMarginalLikelihood hcov Zdata = gpNegLogMarginalLikelihood K Xdata σ Zdata := by
  rw [choleskyNegLogMarginalLikelihood_def]
  dsimp only
  rw [choleskyForwardSolve_def, dotProduct_inv_mulVec_self_eq (noisyCovCholesky hcov),
    noisyCovCholesky_mul_transpose hcov, quadForm_reindex_inv_eq, gpNegLogMarginalLikelihood_eq,
    log_det_datasetNoisyCov_eq_cholesky hcov]
  ring

/-- Algorithm 1 Step 1 (`\label{Algorithm}`, `\eqref{eqtheta}`): at any local minimum `θ` of
`t ↦ gpNegLogMarginalLikelihood (K t) Xdata σ Zdata`, the trace gradient vanishes. -/
theorem nlml_theta_trace_gradient_eq_zero_of_isLocalMin {d N₁ N₂ M L : ℕ}
    {K : ℝ → SpeciesPair → ℝ → ℝ → ℝ} {dK : SpeciesPair → ℝ → ℝ → ℝ} {θ : ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hC : (datasetNoisyCov (K θ) Xdata σ).PosDef)
    (hdK : ∀ pq r r', HasDerivAt (fun t ↦ K t pq r r') (dK pq r r') θ)
    (Zdata : ObsIdx d N₁ N₂ M L → ℝ)
    (hmin : IsLocalMin (fun t : ℝ ↦ gpNegLogMarginalLikelihood (K t) Xdata σ Zdata) θ) :
    (1 / 2 : ℝ) * Matrix.trace ((Matrix.vecMulVec ((datasetNoisyCov (K θ) Xdata σ)⁻¹ *ᵥ Zdata)
      ((datasetNoisyCov (K θ) Xdata σ)⁻¹ *ᵥ Zdata) - (datasetNoisyCov (K θ) Xdata σ)⁻¹) *
      datasetForceCov dK Xdata) = 0 := by
  have hneg : IsLocalMax (fun t : ℝ ↦ -gpNegLogMarginalLikelihood (K t) Xdata σ Zdata) θ :=
    hmin.neg
  exact hneg.hasDerivAt_eq_zero
    (hasDerivAt_neg_gpNegLogMarginalLikelihood_theta hC hdK Zdata)

/-- Algorithm 1 Step 1 (`\label{Algorithm}`, `\eqref{eqsigma}`): at any local minimum `σ` of
`s ↦ gpNegLogMarginalLikelihood K Xdata s Zdata`, the noise trace gradient vanishes. -/
theorem nlml_sigma_trace_gradient_eq_zero_of_isLocalMin {d N₁ N₂ M L : ℕ}
    {K : SpeciesPair → ℝ → ℝ → ℝ} {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hC : (datasetNoisyCov K Xdata σ).PosDef) (Zdata : ObsIdx d N₁ N₂ M L → ℝ)
    (hmin : IsLocalMin (fun s : ℝ ↦ gpNegLogMarginalLikelihood K Xdata s Zdata) σ) :
    Matrix.trace (Matrix.vecMulVec ((datasetNoisyCov K Xdata σ)⁻¹ *ᵥ Zdata)
      ((datasetNoisyCov K Xdata σ)⁻¹ *ᵥ Zdata) - (datasetNoisyCov K Xdata σ)⁻¹) * σ = 0 := by
  have hneg : IsLocalMax (fun s : ℝ ↦ -gpNegLogMarginalLikelihood K Xdata s Zdata) σ :=
    hmin.neg
  exact hneg.hasDerivAt_eq_zero (hasDerivAt_neg_gpNegLogMarginalLikelihood_sigma hC Zdata)

end Papers.arxiv_2511_02053
