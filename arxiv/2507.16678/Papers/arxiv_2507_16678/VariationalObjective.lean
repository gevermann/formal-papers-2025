/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni S. Alberti, Damiana Lazzaro,
   Serena Morigi, Luca Ratti, Matteo Santacesaria, "Deep Unfolding Network for Nonlinear
   Multi-Frequency Electrical Impedance Tomography", arXiv:2507.16678,
   https://arxiv.org/abs/2507.16678, DOI: https://doi.org/10.1016/j.jcp.2026.115293. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2507_16678.EntropyDuality
public import Papers.arxiv_2507_16678.FrequencyDifference

/-!
# Regularized Variational Objective, Gauss–Newton Metric, and Proximal Subproblem

Formalization of Section 3.1 (regularized least-squares objective `\eqref{eq:functional2}`,
augmented residual `\eqref{eq:falpha_GN}`, unconstrained indicator formulation
`\eqref{eq:functional55}`, exact gradient formula, Gauss–Newton Hessian `\eqref{eq:hessian}`,
inexact Newton step `\eqref{eq:PRGN_1}`, and scaled proximal subproblem `\eqref{eq:PRGN_2}` /
`\eqref{eq:md1}`) of Alberti, Lazzaro, Morigi, Ratti, and Santacesaria, *Deep Unfolding Network
for Nonlinear Multi-Frequency Electrical Impedance Tomography* (`arXiv:2507.16678`,
`arxiv_submission.tex`) under standard Lean axioms.

## Main declarations

* `vecFracEquiv`, `vecMeasEquiv`, `dotProduct_vecFracEquiv`, `dotProduct_vecMeasEquiv`,
  `vecMeasEquiv_cemDiffForwardMapFlatFDeriv`, `vecFracCLM`: column-block vectorization
  equivalences, continuous linear maps, and Jacobian matrix compatibility.
* `prgnSmoothTerm`, `cemVecForwardMap`, `cemPrgnSmoothTerm`, `prgnAugResidual`,
  `half_dotProduct_prgnAugResidual_eq_prgnSmoothTerm`, `prgnObjective`, `fracIndicator`,
  `prgnCompositeG`, `prgnUnconstrainedObj`,
  `isMinOn_prgnObjective_iff_isMinOn_prgnUnconstrainedObj`, `exists_isMinOn_prgnObjective`,
  `exists_isMinOn_cemPrgnObjective`, `prgnGrad`, `prgnAugJacobian`, `hasFDerivAt_prgnSmoothTerm`:
  regularized variational objective, unconstrained indicator reformulation, existence of
  constrained minimizers, and exact gradient formula.
* `prgnHessian`, `posDef_prgnHessian`, `isUnit_prgnHessian`, `quadNormSq`, `prgnGradStep`,
  `prgnSubproblemObj`, `prgnProxUnconstrainedObj`: regularized Gauss–Newton metric, inexact
  Newton step, and scaled proximal subproblem objective.

## Source correspondence

Formalization of `arxiv_submission.tex` (`arXiv:2507.16678`),
Section 3.1 (`\eqref{eq:functional2}`, `\eqref{eq:falpha_GN}`, `\eqref{eq:functional55}`,
`\eqref{eq:hessian}`, `\eqref{eq:PRGN_1}`, `\eqref{eq:PRGN_2}`, `\eqref{eq:md1}`, lines
348–405).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2507_16678

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix

/-! ### 0. Column-Block Vectorization Equivalences -/

section Vectorization

/-- Linear equivalence flattening an `N × T` fraction matrix into `ℝ^{T * N}` via column-major
block indexing `finProdFinEquiv : Fin T × Fin N ≃ Fin (T * N)`. -/
def vecFracEquiv (N T : ℕ) : Matrix (Fin N) (Fin T) ℝ ≃ₗ[ℝ] (Fin (T * N) → ℝ) where
  toFun F p := F (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1
  invFun v := Matrix.of fun n j ↦ v (finProdFinEquiv (j, n))
  left_inv F := by
    ext n j
    simp
  right_inv v := by
    ext p
    dsimp
    simp only [finProdFinEquiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma vecFracEquiv_def (N T : ℕ) (F : Matrix (Fin N) (Fin T) ℝ) :
    vecFracEquiv N T F = fun p ↦ F (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1 := rfl

@[simp, grind =]
lemma vecFracEquiv_apply (N T : ℕ) (F : Matrix (Fin N) (Fin T) ℝ) (p : Fin (T * N)) :
    vecFracEquiv N T F p = F (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1 := rfl

lemma vecFracEquiv_apply_prod (N T : ℕ) (F : Matrix (Fin N) (Fin T) ℝ) (j : Fin T) (n : Fin N) :
    vecFracEquiv N T F (finProdFinEquiv (j, n)) = F n j := by
  simp [vecFracEquiv_apply]

@[simp, grind =]
lemma vecFracEquiv_symm_apply (N T : ℕ) (v : Fin (T * N) → ℝ) (n : Fin N) (j : Fin T) :
    (vecFracEquiv N T).symm v n j = v (finProdFinEquiv (j, n)) := rfl

/-- `vecFracEquiv` is an isometry between the Euclidean dot product and `matInner`. -/
theorem dotProduct_vecFracEquiv {N T : ℕ} (A B : Matrix (Fin N) (Fin T) ℝ) :
    dotProduct (vecFracEquiv N T A) (vecFracEquiv N T B) = matInner A B := by
  rw [dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
    matInner_apply]
  simp only [vecFracEquiv_apply_prod]

/-- Inverse inner-product preservation for `(vecFracEquiv N T).symm`. -/
theorem matInner_vecFracEquiv_symm {N T : ℕ} (u v : Fin (T * N) → ℝ) :
    matInner ((vecFracEquiv N T).symm u) ((vecFracEquiv N T).symm v) = dotProduct u v := by
  simpa using
    (dotProduct_vecFracEquiv ((vecFracEquiv N T).symm u) ((vecFracEquiv N T).symm v)).symm

/-- Adjoint relation between `matInner` and `dotProduct` across `vecFracEquiv`. -/
theorem matInner_vecFracEquiv_symm_left {N T : ℕ} (u : Fin (T * N) → ℝ)
    (B : Matrix (Fin N) (Fin T) ℝ) :
    matInner ((vecFracEquiv N T).symm u) B = dotProduct u (vecFracEquiv N T B) := by
  simpa using matInner_vecFracEquiv_symm u (vecFracEquiv N T B)

/-- `vecFracEquiv N T F = 0` if and only if `F = 0`. -/
theorem vecFracEquiv_eq_zero_iff {N T : ℕ} {F : Matrix (Fin N) (Fin T) ℝ} :
    vecFracEquiv N T F = 0 ↔ F = 0 :=
  (vecFracEquiv N T).map_eq_zero_iff

/-- Linear equivalence flattening multi-frequency electrode voltage differences
`Fin M → Fin H → Fin (P - 1) → ℝ` into `Fin (M * (H * (P - 1))) → ℝ`. -/
def vecMeasEquiv (M H P : ℕ) :
    (Fin M → Fin H → Fin (P - 1) → ℝ) ≃ₗ[ℝ] (Fin (M * (H * (P - 1))) → ℝ) where
  toFun y row :=
    let ir := finProdFinEquiv.symm row
    let hp := finProdFinEquiv.symm ir.2
    y ir.1 hp.1 hp.2
  invFun v i h p := v (finProdFinEquiv (i, finProdFinEquiv (h, p)))
  left_inv y := by
    ext i h p
    simp
  right_inv v := by
    ext row
    dsimp
    simp only [finProdFinEquiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma vecMeasEquiv_def (M H P : ℕ) (y : Fin M → Fin H → Fin (P - 1) → ℝ) :
    vecMeasEquiv M H P y = fun row ↦
      let ir := finProdFinEquiv.symm row
      let hp := finProdFinEquiv.symm ir.2
      y ir.1 hp.1 hp.2 := rfl

@[simp, grind =]
lemma vecMeasEquiv_apply (M H P : ℕ) (y : Fin M → Fin H → Fin (P - 1) → ℝ)
    (row : Fin (M * (H * (P - 1)))) :
    vecMeasEquiv M H P y row =
      let ir := finProdFinEquiv.symm row
      let hp := finProdFinEquiv.symm ir.2
      y ir.1 hp.1 hp.2 := rfl

lemma vecMeasEquiv_apply_prod (M H P : ℕ) (y : Fin M → Fin H → Fin (P - 1) → ℝ)
    (i : Fin M) (h : Fin H) (p : Fin (P - 1)) :
    vecMeasEquiv M H P y (finProdFinEquiv (i, finProdFinEquiv (h, p))) = y i h p := by
  simp [vecMeasEquiv_apply]

@[simp, grind =]
lemma vecMeasEquiv_symm_apply (M H P : ℕ) (v : Fin (M * (H * (P - 1))) → ℝ)
    (i : Fin M) (h : Fin H) (p : Fin (P - 1)) :
    (vecMeasEquiv M H P).symm v i h p = v (finProdFinEquiv (i, finProdFinEquiv (h, p))) := rfl

/-- `vecMeasEquiv` preserves the standard Euclidean inner product across frequencies, current
patterns, and electrodes. -/
theorem dotProduct_vecMeasEquiv {M H P : ℕ} (y₁ y₂ : Fin M → Fin H → Fin (P - 1) → ℝ) :
    dotProduct (vecMeasEquiv M H P y₁) (vecMeasEquiv M H P y₂) =
      ∑ i : Fin M, ∑ h : Fin H, ∑ p : Fin (P - 1), y₁ i h p * y₂ i h p := by
  rw [dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [vecMeasEquiv_apply_prod]

/-- Compatibility of `cemFullJacobianMatrix` with the vectorized Fréchet derivative
`cemDiffForwardMapFlatFDeriv` across `vecFracEquiv` and `vecMeasEquiv`. -/
theorem vecMeasEquiv_cemDiffForwardMapFlatFDeriv {d P N T M H : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (E : ElectrodeFamily (Ω : Set (EuclideanSpace ℝ (Fin d))) P)
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsMeasurablePartition (Ω : Set (EuclideanSpace ℝ (Fin d))) part)
    (W : Submodule ℝ (W1p volume Ω 2)) (hW : IsClosed (W : Set (W1p volume Ω 2)))
    (z : Fin P → ℝ) (I : Fin H → Fin P → ℝ) (E_mat : Matrix (Fin T) (Fin M) ℝ)
    (ε₀ : Fin T → ℝ) (hP : 1 ≤ P) (F dF : Matrix (Fin N) (Fin T) ℝ) :
    vecMeasEquiv M H P
        (cemDiffForwardMapFlatFDeriv hd hΩ E hpart W hW z I E_mat ε₀ hP
          (matrixEquivCols N T F) (matrixEquivCols N T dF)) =
      cemFullJacobianMatrix hd hΩ E hpart W hW z I E_mat ε₀ hP (matrixEquivCols N T F) *ᵥ
        vecFracEquiv N T dF := by
  ext row
  obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective row
  obtain ⟨⟨h, p⟩, rfl⟩ := finProdFinEquiv.surjective r
  simp only [vecMeasEquiv_apply_prod, Matrix.mulVec, dotProduct]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [cemFullJacobianMatrix_apply, cemDiffBlockJacobianMatrix_apply,
    Equiv.symm_apply_apply, vecFracEquiv_apply_prod]
  have hdecomp : matrixEquivCols N T dF =
      ∑ j : Fin T, ∑ n : Fin N, dF n j • Pi.single j (Pi.single n 1) := by
    ext k m
    set A : Fin N → Fin T → ℝ := dF
    change A m k = _
    conv_rhs =>
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
        apply_ite (fun f : Fin N → ℝ ↦ f m), Pi.zero_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      simp
  rw [hdecomp, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

section ContinuousVec
open scoped Matrix.Norms.Elementwise

/-- Continuous linear map corresponding to `vecFracEquiv N T` under elementwise matrix norm. -/
def vecFracCLM (N T : ℕ) :
    Matrix (Fin N) (Fin T) ℝ →L[ℝ] (Fin (T * N) → ℝ) :=
  LinearMap.mkContinuous (vecFracEquiv N T).toLinearMap 1 fun F ↦ by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg F)]
    intro p
    simpa [vecFracEquiv_apply] using Matrix.norm_apply_le_norm F

@[simp, grind =]
lemma vecFracCLM_apply (N T : ℕ) (F : Matrix (Fin N) (Fin T) ℝ) :
    vecFracCLM N T F = vecFracEquiv N T F := rfl

private def vecMeasCLM (M H P : ℕ) :
    (Fin M → Fin H → Fin (P - 1) → ℝ) →L[ℝ] (Fin (M * (H * (P - 1))) → ℝ) :=
  LinearMap.mkContinuous (vecMeasEquiv M H P).toLinearMap 1 fun y ↦ by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg y)]
    intro row
    let ir := finProdFinEquiv.symm row
    let hp := finProdFinEquiv.symm ir.2
    have h1 : ‖y ir.1 hp.1 hp.2‖ ≤ ‖y ir.1 hp.1‖ := norm_le_pi_norm (y ir.1 hp.1) hp.2
    have h2 : ‖y ir.1 hp.1‖ ≤ ‖y ir.1‖ := norm_le_pi_norm (y ir.1) hp.1
    have h3 : ‖y ir.1‖ ≤ ‖y‖ := norm_le_pi_norm y ir.1
    exact (h1.trans h2).trans h3

private lemma vecMeasCLM_apply (M H P : ℕ) (y : Fin M → Fin H → Fin (P - 1) → ℝ) :
    vecMeasCLM M H P y = vecMeasEquiv M H P y := rfl

private def matrixEquivColsCLM (N T : ℕ) :
    Matrix (Fin N) (Fin T) ℝ →L[ℝ] (Fin T → Fin N → ℝ) :=
  LinearMap.mkContinuous (matrixEquivCols N T).toLinearMap 1 fun F ↦ by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg F)]
    intro j
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg F)]
    intro n
    simpa using Matrix.norm_apply_le_norm F

private lemma matrixEquivColsCLM_apply (N T : ℕ) (F : Matrix (Fin N) (Fin T) ℝ) :
    matrixEquivColsCLM N T F = matrixEquivCols N T F := rfl

private def vecFracSymmCLM (N T : ℕ) :
    (Fin (T * N) → ℝ) →L[ℝ] Matrix (Fin N) (Fin T) ℝ :=
  LinearMap.mkContinuous (vecFracEquiv N T).symm.toLinearMap 1 fun v ↦ by
    rw [one_mul]
    refine (Matrix.norm_le_iff (norm_nonneg v)).mpr fun n j ↦ ?_
    simpa [vecFracEquiv_symm_apply] using norm_le_pi_norm v (finProdFinEquiv (j, n))

private lemma vecFracSymmCLM_apply (N T : ℕ) (v : Fin (T * N) → ℝ) :
    vecFracSymmCLM N T v = (vecFracEquiv N T).symm v := rfl

private def matrixEquivColsSymmCLM (N T : ℕ) :
    (Fin T → Fin N → ℝ) →L[ℝ] Matrix (Fin N) (Fin T) ℝ :=
  LinearMap.mkContinuous (matrixEquivCols N T).symm.toLinearMap 1 fun f ↦ by
    rw [one_mul]
    refine (Matrix.norm_le_iff (norm_nonneg f)).mpr fun n j ↦ ?_
    exact (norm_le_pi_norm (f j) n).trans (norm_le_pi_norm f j)

private lemma matrixEquivColsSymmCLM_apply (N T : ℕ) (f : Fin T → Fin N → ℝ) :
    matrixEquivColsSymmCLM N T f = (matrixEquivCols N T).symm f := rfl

end ContinuousVec

end Vectorization

/-! ### 1. FR-PRGN Variational Objective and Unconstrained Indicator Reformulation -/

section VariationalObjective

/-- Continuous linear map `(Fin M_dim → ℝ) →L[ℝ] (Fin K_m → ℝ)` multiplying by matrix `J`. -/
def mulVecCLM {K_m M_dim : ℕ} (J : Matrix (Fin K_m) (Fin M_dim) ℝ) :
    (Fin M_dim → ℝ) →L[ℝ] (Fin K_m → ℝ) :=
  LinearMap.mkContinuous (Matrix.mulVecLin J)
    (∑ col : Fin M_dim, ∑ row : Fin K_m, |J row col|) fun v ↦ by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro row
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs]
      calc |∑ col : Fin M_dim, J row col * v col|
          ≤ ∑ col : Fin M_dim, |J row col * v col| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ col : Fin M_dim, |J row col| * ‖v‖ := by
            refine Finset.sum_le_sum fun col _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (Real.norm_eq_abs (v col) ▸ norm_le_pi_norm v col) (abs_nonneg _)
        _ ≤ (∑ col : Fin M_dim, ∑ r : Fin K_m, |J r col|) * ‖v‖ := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun col _ ↦ ?_) (norm_nonneg v)
            exact Finset.single_le_sum (fun r _ ↦ abs_nonneg (J r col)) (Finset.mem_univ row)

lemma mulVecCLM_def {K_m M_dim : ℕ} (J : Matrix (Fin K_m) (Fin M_dim) ℝ) :
    ⇑(mulVecCLM J) = fun v ↦ J *ᵥ v := rfl

@[simp, grind =]
lemma mulVecCLM_apply {K_m M_dim : ℕ} (J : Matrix (Fin K_m) (Fin M_dim) ℝ)
    (v : Fin M_dim → ℝ) : mulVecCLM J v = J *ᵥ v := rfl

/-- Smooth regularized data-fidelity functional
`f_α(F) = (1 / 2) * ‖Φ_vec(vec(F)) - y‖₂² + (α / 2) * ‖F - F_hat‖_F²`. -/
def prgnSmoothTerm {N T K_m : ℕ} (Φ_vec : (Fin (T * N) → ℝ) → (Fin K_m → ℝ))
    (y : Fin K_m → ℝ) (α : ℝ) (F_hat F : Matrix (Fin N) (Fin T) ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (Φ_vec (vecFracEquiv N T F) - y) (Φ_vec (vecFracEquiv N T F) - y) +
    (α / 2) * matInner (F - F_hat) (F - F_hat)

lemma prgnSmoothTerm_def {N T K_m : ℕ} (Φ_vec : (Fin (T * N) → ℝ) → (Fin K_m → ℝ))
    (y : Fin K_m → ℝ) (α : ℝ) (F_hat F : Matrix (Fin N) (Fin T) ℝ) :
    prgnSmoothTerm Φ_vec y α F_hat F =
      (1 / 2 : ℝ) * dotProduct (Φ_vec (vecFracEquiv N T F) - y) (Φ_vec (vecFracEquiv N T F) - y) +
        (α / 2) * matInner (F - F_hat) (F - F_hat) := rfl

@[simp, grind =]
lemma prgnSmoothTerm_apply {N T K_m : ℕ} (Φ_vec : (Fin (T * N) → ℝ) → (Fin K_m → ℝ))
    (y : Fin K_m → ℝ) (α : ℝ) (F_hat F : Matrix (Fin N) (Fin T) ℝ) :
    prgnSmoothTerm Φ_vec y α F_hat F =
      (1 / 2 : ℝ) * dotProduct (Φ_vec (vecFracEquiv N T F) - y) (Φ_vec (vecFracEquiv N T F) - y) +
        (α / 2) * matInner (F - F_hat) (F - F_hat) := rfl

section CEMSmooth
variable {d P N T M H : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (E : ElectrodeFamily (Ω : Set (EuclideanSpace ℝ (Fin d))) P)
  {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
  (hpart : IsMeasurablePartition (Ω : Set (EuclideanSpace ℝ (Fin d))) part)
  (W : Submodule ℝ (W1p volume Ω 2)) (hW : IsClosed (W : Set (W1p volume Ω 2)))
  (z : Fin P → ℝ) (I : Fin H → Fin P → ℝ) (E_mat : Matrix (Fin T) (Fin M) ℝ) (ε₀ : Fin T → ℝ)

/-- Vectorized frequency-difference CEM forward map `ℝ^{T * N} → ℝ^{M * (H * (P - 1))}`. -/
def cemVecForwardMap (hP : 1 ≤ P) (v : Fin (T * N) → ℝ) : Fin (M * (H * (P - 1))) → ℝ :=
  vecMeasEquiv M H P
    (cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP
      (matrixEquivCols N T ((vecFracEquiv N T).symm v)))

@[simp, grind =]
lemma cemVecForwardMap_apply (hP : 1 ≤ P) (v : Fin (T * N) → ℝ) :
    cemVecForwardMap hd hΩ E hpart W hW z I E_mat ε₀ hP v =
      vecMeasEquiv M H P
        (cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP
          (matrixEquivCols N T ((vecFracEquiv N T).symm v))) := rfl

/-- Specialization of `prgnSmoothTerm` to the multi-frequency CEM forward model. -/
def cemPrgnSmoothTerm (hP : 1 ≤ P) (y : Fin M → Fin H → Fin (P - 1) → ℝ) (α : ℝ)
    (F_hat F : Matrix (Fin N) (Fin T) ℝ) : ℝ :=
  prgnSmoothTerm (cemVecForwardMap hd hΩ E hpart W hW z I E_mat ε₀ hP)
    (vecMeasEquiv M H P y) α F_hat F

@[simp, grind =]
lemma cemPrgnSmoothTerm_apply (hP : 1 ≤ P) (y : Fin M → Fin H → Fin (P - 1) → ℝ) (α : ℝ)
    (F_hat F : Matrix (Fin N) (Fin T) ℝ) :
    cemPrgnSmoothTerm hd hΩ E hpart W hW z I E_mat ε₀ hP y α F_hat F =
      prgnSmoothTerm (cemVecForwardMap hd hΩ E hpart W hW z I E_mat ε₀ hP)
        (vecMeasEquiv M H P y) α F_hat F := rfl

/-- Exact decomposition of `cemPrgnSmoothTerm` into `cemLeastSquaresObj` plus the quadratic
reference penalty `(α / 2) * matInner (F - F_hat) (F - F_hat)`. -/
theorem cemPrgnSmoothTerm_eq_cemLeastSquaresObj_add (hP : 1 ≤ P)
    (y : Fin M → Fin H → Fin (P - 1) → ℝ) (α : ℝ) (F_hat F : Matrix (Fin N) (Fin T) ℝ) :
    cemPrgnSmoothTerm hd hΩ E hpart W hW z I E_mat ε₀ hP y α F_hat F =
      cemLeastSquaresObj hd hΩ E hpart W hW z I E_mat ε₀ hP y F +
        (α / 2) * matInner (F - F_hat) (F - F_hat) := by
  simp only [cemPrgnSmoothTerm_apply, prgnSmoothTerm_apply, cemVecForwardMap_apply,
    LinearEquiv.symm_apply_apply, ← map_sub, dotProduct_vecMeasEquiv, cemLeastSquaresObj_apply,
    Pi.sub_apply, sq]

end CEMSmooth

/-- Augmented residual vector `r_α(F) = [r(F); √α (F - F_hat)] ∈ ℝ^{K_m + T * N}`. -/
def prgnAugResidual {N T K_m : ℕ} (r_vec : Fin K_m → ℝ) (α : ℝ)
    (F_hat F : Matrix (Fin N) (Fin T) ℝ) : Fin K_m ⊕ Fin (T * N) → ℝ :=
  Sum.elim r_vec (Real.sqrt α • vecFracEquiv N T (F - F_hat))

lemma prgnAugResidual_def {N T K_m : ℕ} (r_vec : Fin K_m → ℝ) (α : ℝ)
    (F_hat F : Matrix (Fin N) (Fin T) ℝ) :
    prgnAugResidual r_vec α F_hat F =
      Sum.elim r_vec (Real.sqrt α • vecFracEquiv N T (F - F_hat)) := rfl

@[simp, grind =]
lemma prgnAugResidual_inl {N T K_m : ℕ} (r_vec : Fin K_m → ℝ) (α : ℝ)
    (F_hat F : Matrix (Fin N) (Fin T) ℝ) (i : Fin K_m) :
    prgnAugResidual r_vec α F_hat F (Sum.inl i) = r_vec i := rfl

@[simp, grind =]
lemma prgnAugResidual_inr {N T K_m : ℕ} (r_vec : Fin K_m → ℝ) (α : ℝ)
    (F_hat F : Matrix (Fin N) (Fin T) ℝ) (p : Fin (T * N)) :
    prgnAugResidual r_vec α F_hat F (Sum.inr p) =
      Real.sqrt α * vecFracEquiv N T (F - F_hat) p := rfl

/-- Exact augmented-residual identity: for `0 ≤ α`,
`(1 / 2) * ‖r_α(F)‖₂² = f_α(F)`. -/
theorem half_dotProduct_prgnAugResidual_eq_prgnSmoothTerm {N T K_m : ℕ}
    (Φ_vec : (Fin (T * N) → ℝ) → (Fin K_m → ℝ)) (y : Fin K_m → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (F_hat F : Matrix (Fin N) (Fin T) ℝ) :
    (1 / 2 : ℝ) *
        dotProduct (prgnAugResidual (Φ_vec (vecFracEquiv N T F) - y) α F_hat F)
          (prgnAugResidual (Φ_vec (vecFracEquiv N T F) - y) α F_hat F) =
      prgnSmoothTerm Φ_vec y α F_hat F := by
  simp only [dotProduct, Fintype.sum_sum_type, prgnAugResidual_inl, prgnAugResidual_inr,
    prgnSmoothTerm_apply]
  have hsecond :
      (∑ p : Fin (T * N),
        (Real.sqrt α * vecFracEquiv N T (F - F_hat) p) *
          (Real.sqrt α * vecFracEquiv N T (F - F_hat) p)) =
      α * matInner (F - F_hat) (F - F_hat) := by
    have hterm : ∀ p : Fin (T * N),
        (Real.sqrt α * vecFracEquiv N T (F - F_hat) p) *
          (Real.sqrt α * vecFracEquiv N T (F - F_hat) p) =
        α * (vecFracEquiv N T (F - F_hat) p * vecFracEquiv N T (F - F_hat) p) := fun p ↦ by
      calc (Real.sqrt α * vecFracEquiv N T (F - F_hat) p) *
            (Real.sqrt α * vecFracEquiv N T (F - F_hat) p)
          = (Real.sqrt α * Real.sqrt α) *
              (vecFracEquiv N T (F - F_hat) p * vecFracEquiv N T (F - F_hat) p) := by ring
        _ = α * (vecFracEquiv N T (F - F_hat) p * vecFracEquiv N T (F - F_hat) p) := by
              rw [Real.mul_self_sqrt hα]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← dotProduct, dotProduct_vecFracEquiv]
  rw [hsecond, mul_add]
  ring

/-- Constrained variational objective `𝒥(F) = f_α(F) + R(F)`. -/
def prgnObjective {N T : ℕ} (f_α R : Matrix (Fin N) (Fin T) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin T) ℝ) : ℝ :=
  f_α F + R F

lemma prgnObjective_def {N T : ℕ} (f_α R : Matrix (Fin N) (Fin T) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin T) ℝ) : prgnObjective f_α R F = f_α F + R F := rfl

@[simp, grind =]
lemma prgnObjective_apply {N T : ℕ} (f_α R : Matrix (Fin N) (Fin T) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin T) ℝ) : prgnObjective f_α R F = f_α F + R F := rfl

/-- Extended-real characteristic indicator function `ι_Γ(F)` equal to `0` on `fracSet N T` and
`⊤` outside `fracSet N T`. -/
def fracIndicator (N T : ℕ) (F : Matrix (Fin N) (Fin T) ℝ) : EReal := by
  classical
  exact if F ∈ fracSet N T then 0 else ⊤

@[simp, grind =]
lemma fracIndicator_of_mem {N T : ℕ} {F : Matrix (Fin N) (Fin T) ℝ} (hF : F ∈ fracSet N T) :
    fracIndicator N T F = 0 := by
  classical
  simp [fracIndicator, hF]

@[simp, grind =]
lemma fracIndicator_of_notMem {N T : ℕ} {F : Matrix (Fin N) (Fin T) ℝ} (hF : F ∉ fracSet N T) :
    fracIndicator N T F = ⊤ := by
  classical
  simp [fracIndicator, hF]

/-- `fracIndicator N T F` never takes the value `⊥`. -/
theorem fracIndicator_ne_bot {N T : ℕ} (F : Matrix (Fin N) (Fin T) ℝ) :
    fracIndicator N T F ≠ ⊥ := by
  by_cases hF : F ∈ fracSet N T <;> simp [hF]

/-- `fracIndicator N T F = ⊤` if and only if `F ∉ fracSet N T`. -/
theorem fracIndicator_eq_top_iff {N T : ℕ} {F : Matrix (Fin N) (Fin T) ℝ} :
    fracIndicator N T F = ⊤ ↔ F ∉ fracSet N T := by
  by_cases hF : F ∈ fracSet N T <;> simp [hF]

/-- Nonsmooth extended-real composite term `g(F) = R(F) + ι_Γ(F)`. -/
def prgnCompositeG {N T : ℕ} (R : Matrix (Fin N) (Fin T) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin T) ℝ) : EReal :=
  (R F : EReal) + fracIndicator N T F

lemma prgnCompositeG_def {N T : ℕ} (R : Matrix (Fin N) (Fin T) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin T) ℝ) :
    prgnCompositeG R F = (R F : EReal) + fracIndicator N T F := rfl

@[simp, grind =]
lemma prgnCompositeG_of_mem {N T : ℕ} (R : Matrix (Fin N) (Fin T) ℝ → ℝ)
    {F : Matrix (Fin N) (Fin T) ℝ} (hF : F ∈ fracSet N T) :
    prgnCompositeG R F = (R F : EReal) := by
  simp [prgnCompositeG_def, hF]

@[simp, grind =]
lemma prgnCompositeG_of_notMem {N T : ℕ} (R : Matrix (Fin N) (Fin T) ℝ → ℝ)
    {F : Matrix (Fin N) (Fin T) ℝ} (hF : F ∉ fracSet N T) :
    prgnCompositeG R F = ⊤ := by
  simp [prgnCompositeG_def, hF]

/-- `prgnCompositeG R F` never takes the value `⊥`. -/
theorem prgnCompositeG_ne_bot {N T : ℕ} (R : Matrix (Fin N) (Fin T) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin T) ℝ) : prgnCompositeG R F ≠ ⊥ := by
  by_cases hF : F ∈ fracSet N T <;> simp [hF]

/-- Unconstrained extended-real variational objective `(f_α F : EReal) + g(F)`. -/
def prgnUnconstrainedObj {N T : ℕ} (f_α R : Matrix (Fin N) (Fin T) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin T) ℝ) : EReal :=
  (f_α F : EReal) + prgnCompositeG R F

lemma prgnUnconstrainedObj_def {N T : ℕ} (f_α R : Matrix (Fin N) (Fin T) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin T) ℝ) :
    prgnUnconstrainedObj f_α R F = (f_α F : EReal) + prgnCompositeG R F := rfl

@[simp, grind =]
lemma prgnUnconstrainedObj_of_mem {N T : ℕ} (f_α R : Matrix (Fin N) (Fin T) ℝ → ℝ)
    {F : Matrix (Fin N) (Fin T) ℝ} (hF : F ∈ fracSet N T) :
    prgnUnconstrainedObj f_α R F = (prgnObjective f_α R F : EReal) := by
  simp [prgnUnconstrainedObj_def, hF, EReal.coe_add]

@[simp, grind =]
lemma prgnUnconstrainedObj_of_notMem {N T : ℕ} (f_α R : Matrix (Fin N) (Fin T) ℝ → ℝ)
    {F : Matrix (Fin N) (Fin T) ℝ} (hF : F ∉ fracSet N T) :
    prgnUnconstrainedObj f_α R F = ⊤ := by
  simp [prgnUnconstrainedObj_def, hF]

/-- **Equivalence between constrained and unconstrained variational minimization**:
when `0 < T`, `FStar` is a constrained minimizer of `f_α + R` on `fracSet N T` if and only if
`FStar` is a global minimizer of `(f_α : EReal) + prgnCompositeG R` over all of
`Matrix (Fin N) (Fin T) ℝ`. -/
theorem isMinOn_prgnObjective_iff_isMinOn_prgnUnconstrainedObj {N T : ℕ} (hT : 0 < T)
    (f_α R : Matrix (Fin N) (Fin T) ℝ → ℝ) (FStar : Matrix (Fin N) (Fin T) ℝ) :
    (FStar ∈ fracSet N T ∧ IsMinOn (prgnObjective f_α R) (fracSet N T) FStar) ↔
      IsMinOn (prgnUnconstrainedObj f_α R) Set.univ FStar := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal]
  constructor
  · rintro ⟨hFStar, hmin⟩ F _
    by_cases hF : F ∈ fracSet N T
    · rw [prgnUnconstrainedObj_of_mem f_α R hFStar, prgnUnconstrainedObj_of_mem f_α R hF,
        EReal.coe_le_coe_iff]
      exact hmin F hF
    · rw [prgnUnconstrainedObj_of_notMem f_α R hF]
      exact le_top
  · intro hmin
    have hFStar : FStar ∈ fracSet N T := by
      by_contra hnot
      obtain ⟨F₀, hF₀⟩ := fracSet_nonempty N hT
      have hle := hmin F₀ (Set.mem_univ F₀)
      rw [prgnUnconstrainedObj_of_notMem f_α R hnot, prgnUnconstrainedObj_of_mem f_α R hF₀] at hle
      simp at hle
    refine ⟨hFStar, fun F hF ↦ ?_⟩
    have hle := hmin F (Set.mem_univ F)
    rwa [prgnUnconstrainedObj_of_mem f_α R hFStar, prgnUnconstrainedObj_of_mem f_α R hF,
      EReal.coe_le_coe_iff] at hle

/-- Existence of a constrained (and unconstrained) global minimizer whenever `0 < T` and
`prgnObjective f_α R` is continuous on `fracSet N T`. -/
theorem exists_isMinOn_prgnObjective {N T : ℕ} (hT : 0 < T)
    {f_α R : Matrix (Fin N) (Fin T) ℝ → ℝ}
    (hcont : ContinuousOn (prgnObjective f_α R) (fracSet N T)) :
    ∃ FStar ∈ fracSet N T,
      IsMinOn (prgnObjective f_α R) (fracSet N T) FStar ∧
      IsMinOn (prgnUnconstrainedObj f_α R) Set.univ FStar := by
  obtain ⟨FStar, hFStar, hmin⟩ :=
    (isCompact_fracSet N T).exists_isMinOn (fracSet_nonempty N hT) hcont
  exact ⟨FStar, hFStar, hmin,
    (isMinOn_prgnObjective_iff_isMinOn_prgnUnconstrainedObj hT f_α R FStar).mp ⟨hFStar, hmin⟩⟩

/-- Existence of a global minimizer for the multi-frequency CEM variational objective
`cemPrgnSmoothTerm + R` when `0 < T`, the spectra are strictly positive, and `R` is continuous
on `fracSet N T`. -/
theorem exists_isMinOn_cemPrgnObjective {d P N T M H : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (E : ElectrodeFamily (Ω : Set (EuclideanSpace ℝ (Fin d))) P)
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsMeasurablePartition (Ω : Set (EuclideanSpace ℝ (Fin d))) part)
    (W : Submodule ℝ (W1p volume Ω 2)) (hW : IsClosed (W : Set (W1p volume Ω 2)))
    (z : Fin P → ℝ) (I : Fin H → Fin P → ℝ) (E_mat : Matrix (Fin T) (Fin M) ℝ)
    (ε₀ : Fin T → ℝ) (hP : 1 ≤ P) (hT : 0 < T)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hz : ∀ p, 0 < z p) (hE : ∀ j i, 0 < E_mat j i) (hε₀ : ∀ j, 0 < ε₀ j)
    (y : Fin M → Fin H → Fin (P - 1) → ℝ) (α : ℝ) (F_hat : Matrix (Fin N) (Fin T) ℝ)
    {R : Matrix (Fin N) (Fin T) ℝ → ℝ} (hR : ContinuousOn R (fracSet N T)) :
    ∃ FStar ∈ fracSet N T,
      IsMinOn (prgnObjective (cemPrgnSmoothTerm hd hΩ E hpart W hW z I E_mat ε₀ hP y α F_hat) R)
        (fracSet N T) FStar := by
  have hcont_ls :
      ContinuousOn (cemLeastSquaresObj hd hΩ E hpart W hW z I E_mat ε₀ hP y) (fracSet N T) := by
    intro F hF
    have hcone : matrixEquivCols N T F ∈ posConductivityCone N T M E_mat ε₀ :=
      mem_posConductivityCone_of_mem_fracSet hT hE hε₀ (by simpa using hF)
    have hlin :
        Continuous (matrixEquivCols N T : Matrix (Fin N) (Fin T) ℝ → Fin T → Fin N → ℝ) :=
      continuous_pi fun j ↦ continuous_pi fun n ↦ continuous_id.matrix_elem n j
    have hdiff_cont : ContinuousAt
        (fun G : Matrix (Fin N) (Fin T) ℝ ↦
          cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ (matrixEquivCols N T G)) F :=
      (contDiffAt_cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ hP hconn hz
        hcone).continuousAt.comp hlin.continuousAt
    have hflat_cont : ∀ (i : Fin M) (h : Fin H) (p : Fin (P - 1)), ContinuousAt
        (fun G : Matrix (Fin N) (Fin T) ℝ ↦
          cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP (matrixEquivCols N T G) i h p)
        F := fun i h p ↦ by
      have hi : ContinuousAt
          (fun G : Matrix (Fin N) (Fin T) ℝ ↦
            cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ (matrixEquivCols N T G) i) F :=
        (continuous_apply i).continuousAt.comp hdiff_cont
      have hfl : ContinuousAt
          (fun G : Matrix (Fin N) (Fin T) ℝ ↦
            flattenElectrodeL P H hP
              (cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ (matrixEquivCols N T G) i)) F :=
        (flattenElectrodeL P H hP).continuous.continuousAt.comp hi
      exact (continuous_apply p).continuousAt.comp ((continuous_apply h).continuousAt.comp hfl)
    have hsum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
        {g : ι → Matrix (Fin N) (Fin T) ℝ → ℝ},
        (∀ i ∈ s, ContinuousAt (g i) F) → ContinuousAt (fun G ↦ ∑ i ∈ s, g i G) F := by
      intro ι _ s g hg
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have hobj_cont : ContinuousAt
        (cemLeastSquaresObj hd hΩ E hpart W hW z I E_mat ε₀ hP y) F := by
      rw [show cemLeastSquaresObj hd hΩ E hpart W hW z I E_mat ε₀ hP y =
          fun G ↦ (1 / 2 : ℝ) * ∑ i : Fin M, ∑ h : Fin H, ∑ p : Fin (P - 1),
            (cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP
              (matrixEquivCols N T G) i h p - y i h p) ^ 2
        from funext fun G ↦ cemLeastSquaresObj_apply ..]
      refine continuousAt_const.mul (hsum Finset.univ fun i _ ↦
        hsum Finset.univ fun h _ ↦ hsum Finset.univ fun p _ ↦ ?_)
      exact ((hflat_cont i h p).sub continuousAt_const).pow 2
    exact hobj_cont.continuousWithinAt
  have hcont_pen : Continuous (fun F : Matrix (Fin N) (Fin T) ℝ ↦
      (α / 2) * matInner (F - F_hat) (F - F_hat)) := by
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun n _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦ ?_)
    have helem : Continuous (fun F : Matrix (Fin N) (Fin T) ℝ ↦ F n j - F_hat n j) :=
      (continuous_id.matrix_elem n j).sub continuous_const
    exact helem.mul helem
  have hcont_obj : ContinuousOn
      (prgnObjective (cemPrgnSmoothTerm hd hΩ E hpart W hW z I E_mat ε₀ hP y α F_hat) R)
      (fracSet N T) := by
    have heq : prgnObjective (cemPrgnSmoothTerm hd hΩ E hpart W hW z I E_mat ε₀ hP y α F_hat) R =
        fun F ↦ (cemLeastSquaresObj hd hΩ E hpart W hW z I E_mat ε₀ hP y F +
          (α / 2) * matInner (F - F_hat) (F - F_hat)) + R F :=
      funext fun F ↦ by
        simp only [prgnObjective_apply, cemPrgnSmoothTerm_eq_cemLeastSquaresObj_add]
    rw [heq]
    exact (hcont_ls.add hcont_pen.continuousOn).add hR
  obtain ⟨FStar, hFStar, hmin, -⟩ := exists_isMinOn_prgnObjective hT hcont_obj
  exact ⟨FStar, hFStar, hmin⟩

/-- Gradient matrix `∇f_α(F) = Jᵀ r_vec + α (F - F_hat)` of the smooth regularized data-fidelity
functional. -/
def prgnGrad {N T K_m : ℕ} (J : Matrix (Fin K_m) (Fin (T * N)) ℝ) (r_vec : Fin K_m → ℝ)
    (α : ℝ) (F_hat F : Matrix (Fin N) (Fin T) ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  (vecFracEquiv N T).symm (Jᵀ *ᵥ r_vec) + α • (F - F_hat)

lemma prgnGrad_def {N T K_m : ℕ} (J : Matrix (Fin K_m) (Fin (T * N)) ℝ) (r_vec : Fin K_m → ℝ)
    (α : ℝ) (F_hat F : Matrix (Fin N) (Fin T) ℝ) :
    prgnGrad J r_vec α F_hat F = (vecFracEquiv N T).symm (Jᵀ *ᵥ r_vec) + α • (F - F_hat) := rfl

@[simp, grind =]
lemma prgnGrad_apply {N T K_m : ℕ} (J : Matrix (Fin K_m) (Fin (T * N)) ℝ) (r_vec : Fin K_m → ℝ)
    (α : ℝ) (F_hat F : Matrix (Fin N) (Fin T) ℝ) :
    prgnGrad J r_vec α F_hat F = (vecFracEquiv N T).symm (Jᵀ *ᵥ r_vec) + α • (F - F_hat) := rfl

/-- Augmented Jacobian matrix `J_{r_α}(F) = [J; √α I] ∈ ℝ^{(K_m + T * N) × (T * N)}`. -/
def prgnAugJacobian {N T K_m : ℕ} (J : Matrix (Fin K_m) (Fin (T * N)) ℝ) (α : ℝ) :
    Matrix (Fin K_m ⊕ Fin (T * N)) (Fin (T * N)) ℝ :=
  Matrix.of fun row col ↦
    Sum.elim (fun i ↦ J i col)
      (fun p ↦ (Real.sqrt α • (1 : Matrix (Fin (T * N)) (Fin (T * N)) ℝ)) p col) row

lemma prgnAugJacobian_def {N T K_m : ℕ} (J : Matrix (Fin K_m) (Fin (T * N)) ℝ) (α : ℝ) :
    prgnAugJacobian J α = Matrix.of fun row col ↦
      Sum.elim (fun i ↦ J i col)
        (fun p ↦ (Real.sqrt α • (1 : Matrix (Fin (T * N)) (Fin (T * N)) ℝ)) p col) row := rfl

@[simp, grind =]
lemma prgnAugJacobian_inl {N T K_m : ℕ} (J : Matrix (Fin K_m) (Fin (T * N)) ℝ) (α : ℝ)
    (i : Fin K_m) (col : Fin (T * N)) :
    prgnAugJacobian J α (Sum.inl i) col = J i col := rfl

@[simp, grind =]
lemma prgnAugJacobian_inr {N T K_m : ℕ} (J : Matrix (Fin K_m) (Fin (T * N)) ℝ) (α : ℝ)
    (p col : Fin (T * N)) :
    prgnAugJacobian J α (Sum.inr p) col =
      (Real.sqrt α • (1 : Matrix (Fin (T * N)) (Fin (T * N)) ℝ)) p col := rfl

/-- Augmented gradient identity: for `0 ≤ α`, `J_{r_α}(F)ᵀ r_α(F) = Jᵀ r(F) + α (F - F_hat)`. -/
theorem prgnAugJacobian_transpose_mulVec_prgnAugResidual {N T K_m : ℕ}
    (J : Matrix (Fin K_m) (Fin (T * N)) ℝ) (r_vec : Fin K_m → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (F_hat F : Matrix (Fin N) (Fin T) ℝ) :
    (vecFracEquiv N T).symm
        ((prgnAugJacobian J α)ᵀ *ᵥ prgnAugResidual r_vec α F_hat F) =
      prgnGrad J r_vec α F_hat F := by
  ext n j
  simp only [prgnGrad_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    vecFracEquiv_symm_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fintype.sum_sum_type, prgnAugJacobian_inl, prgnAugJacobian_inr, prgnAugResidual_inl,
    prgnAugResidual_inr]
  congr 1
  have hdiag :
      (∑ p : Fin (T * N),
        (Real.sqrt α • (1 : Matrix (Fin (T * N)) (Fin (T * N)) ℝ)) p (finProdFinEquiv (j, n)) *
          (Real.sqrt α * vecFracEquiv N T (F - F_hat) p)) =
      α * (F n j - F_hat n j) := by
    rw [Finset.sum_eq_single (finProdFinEquiv (j, n))]
    · simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
        vecFracEquiv_apply_prod, Matrix.sub_apply]
      calc (Real.sqrt α * (Real.sqrt α * (F n j - F_hat n j)))
          = (Real.sqrt α * Real.sqrt α) * (F n j - F_hat n j) := by ring
        _ = α * (F n j - F_hat n j) := by rw [Real.mul_self_sqrt hα]
    · intro p _ hp
      simp [hp]
    · intro hm
      exact (hm (Finset.mem_univ _)).elim
  exact hdiag

section FDerivSmooth
open scoped Matrix.Norms.Elementwise

private lemma hasFDerivAt_half_dotProduct {K_m : ℕ} (r_vec : Fin K_m → ℝ) :
    HasFDerivAt (fun u : Fin K_m → ℝ ↦ (1 / 2 : ℝ) * dotProduct u u)
      (∑ i : Fin K_m,
        r_vec i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K_m ↦ ℝ) i) r_vec := by
  let projI : Fin K_m → (Fin K_m → ℝ) →L[ℝ] ℝ := fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K_m ↦ ℝ) i
  have hterm : ∀ i : Fin K_m,
      HasFDerivAt (fun u : Fin K_m → ℝ ↦ u i * u i) ((2 * r_vec i) • projI i) r_vec := fun i ↦ by
    have hm := ((projI i).hasFDerivAt (x := r_vec)).mul ((projI i).hasFDerivAt (x := r_vec))
    change HasFDerivAt (fun u : Fin K_m → ℝ ↦ u i * u i)
      (projI i r_vec • projI i + projI i r_vec • projI i) r_vec at hm
    have hcoeff : projI i r_vec • projI i + projI i r_vec • projI i =
        (2 * r_vec i) • projI i := by
      ext du
      simp [projI, two_mul, add_mul]
    rwa [hcoeff] at hm
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).const_mul (1 / 2 : ℝ)
  have hclm :
      (1 / 2 : ℝ) • ∑ i : Fin K_m, (2 * r_vec i) • projI i =
      ∑ i : Fin K_m, r_vec i • projI i := by
    ext du
    dsimp only [projI]
    simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hfun : (fun u : Fin K_m → ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin K_m, u i * u i) =
      fun u ↦ (1 / 2 : ℝ) * dotProduct u u := rfl
  rwa [hfun, hclm] at hsum

/-- Fréchet derivative of `G ↦ (1 / 2) * matInner (G - F_hat) (G - F_hat)` at `F`. -/
theorem hasFDerivAt_half_matInner_sub {N T : ℕ} (F_hat F : Matrix (Fin N) (Fin T) ℝ) :
    HasFDerivAt (fun G : Matrix (Fin N) (Fin T) ℝ ↦ (1 / 2 : ℝ) * matInner (G - F_hat) (G - F_hat))
      (matInnerCLM (F - F_hat)) F := by
  let projNJ : Fin N → Fin T → Matrix (Fin N) (Fin T) ℝ →L[ℝ] ℝ := fun n j ↦
    LinearMap.mkContinuous
      { toFun := fun G ↦ G n j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1 fun G ↦ by
      rw [one_mul]
      exact Matrix.norm_apply_le_norm G
  have hterm : ∀ n j,
      HasFDerivAt (fun G : Matrix (Fin N) (Fin T) ℝ ↦ (G n j - F_hat n j) * (G n j - F_hat n j))
        ((2 * (F n j - F_hat n j)) • projNJ n j) F := fun n j ↦ by
    have hp : HasFDerivAt (fun G : Matrix (Fin N) (Fin T) ℝ ↦ G n j - F_hat n j)
        (projNJ n j) F :=
      (projNJ n j).hasFDerivAt.sub_const _
    have hm := hp.mul hp
    change HasFDerivAt
      (fun G : Matrix (Fin N) (Fin T) ℝ ↦ (G n j - F_hat n j) * (G n j - F_hat n j))
      ((F n j - F_hat n j) • projNJ n j + (F n j - F_hat n j) • projNJ n j) F at hm
    have hcoeff : (F n j - F_hat n j) • projNJ n j + (F n j - F_hat n j) • projNJ n j =
        (2 * (F n j - F_hat n j)) • projNJ n j := by
      ext dG
      simp [two_mul, add_mul]
    rwa [hcoeff] at hm
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun n _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm n j).const_mul (1 / 2 : ℝ)
  have hclm :
      (1 / 2 : ℝ) • ∑ n : Fin N, ∑ j : Fin T, (2 * (F n j - F_hat n j)) • projNJ n j =
      matInnerCLM (F - F_hat) := by
    ext dG
    conv_lhs => rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply]
    have hrow : ∀ n : Fin N,
        (∑ j : Fin T, (2 * (F n j - F_hat n j)) • projNJ n j) dG =
          ∑ j : Fin T, (2 * (F n j - F_hat n j)) * dG n j := fun n ↦ by
      rw [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rfl
    simp_rw [hrow]
    change (1 / 2 : ℝ) * ∑ n : Fin N, ∑ j : Fin T, (2 * (F n j - F_hat n j)) * dG n j =
      ∑ n : Fin N, ∑ j : Fin T, (F - F_hat) n j * dG n j
    simp only [Matrix.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact hsum.congr_fderiv hclm

/-- **Fréchet derivative and gradient formula for `f_α`**: when `Φ_vec` has Fréchet derivative
represented by Jacobian `J` at `vecFracEquiv N T F`, `prgnSmoothTerm Φ_vec y α F_hat` has Fréchet
derivative `dF ↦ matInner (prgnGrad J r_vec α F_hat F) dF`. -/
theorem hasFDerivAt_prgnSmoothTerm {N T K_m : ℕ}
    {Φ_vec : (Fin (T * N) → ℝ) → (Fin K_m → ℝ)} (y : Fin K_m → ℝ) (α : ℝ)
    (F_hat F : Matrix (Fin N) (Fin T) ℝ) (J : Matrix (Fin K_m) (Fin (T * N)) ℝ)
    (hΦ : HasFDerivAt Φ_vec (mulVecCLM J) (vecFracEquiv N T F)) :
    HasFDerivAt (prgnSmoothTerm Φ_vec y α F_hat)
      (matInnerCLM (prgnGrad J (Φ_vec (vecFracEquiv N T F) - y) α F_hat F)) F := by
  have hcomp : HasFDerivAt (fun G : Matrix (Fin N) (Fin T) ℝ ↦ Φ_vec (vecFracEquiv N T G) - y)
      ((mulVecCLM J).comp (vecFracCLM N T)) F :=
    (hΦ.comp F (vecFracCLM N T).hasFDerivAt).sub_const y
  have hres := (hasFDerivAt_half_dotProduct (Φ_vec (vecFracEquiv N T F) - y)).comp F hcomp
  have hpen := (hasFDerivAt_half_matInner_sub F_hat F).const_mul α
  have htot := hres.add hpen
  have hfun :
      (fun G : Matrix (Fin N) (Fin T) ℝ ↦
        (1 / 2 : ℝ) *
          dotProduct (Φ_vec (vecFracEquiv N T G) - y) (Φ_vec (vecFracEquiv N T G) - y)) +
      (fun G : Matrix (Fin N) (Fin T) ℝ ↦
        α * ((1 / 2 : ℝ) * matInner (G - F_hat) (G - F_hat))) =
      prgnSmoothTerm Φ_vec y α F_hat := by
    ext G
    simp only [Pi.add_apply, prgnSmoothTerm_apply]
    ring
  rw [← hfun]
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun dF ↦ ?_)
  change ((∑ i : Fin K_m,
      (Φ_vec (vecFracEquiv N T F) - y) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K_m ↦ ℝ) i)
      (J *ᵥ vecFracEquiv N T dF)) +
    α * matInner (F - F_hat) dF =
    matInner (prgnGrad J (Φ_vec (vecFracEquiv N T F) - y) α F_hat F) dF
  conv_lhs =>
    rw [FunLike.coe_sum, Finset.sum_apply]
  conv_rhs =>
    rw [prgnGrad_apply, matInner_add_left, matInner_smul_left, matInner_vecFracEquiv_symm_left]
  congr 1
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun col _ ↦ Finset.sum_congr rfl fun row _ ↦ by ring

/-- Fréchet differentiability of `cemVecForwardMap` on `posConductivityCone` with derivative
`mulVecCLM (cemFullJacobianMatrix ...)`. -/
theorem hasFDerivAt_cemVecForwardMap {d P N T M H : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (E : ElectrodeFamily (Ω : Set (EuclideanSpace ℝ (Fin d))) P)
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsMeasurablePartition (Ω : Set (EuclideanSpace ℝ (Fin d))) part)
    (W : Submodule ℝ (W1p volume Ω 2)) (hW : IsClosed (W : Set (W1p volume Ω 2)))
    (z : Fin P → ℝ) (I : Fin H → Fin P → ℝ) (E_mat : Matrix (Fin T) (Fin M) ℝ)
    (ε₀ : Fin T → ℝ) (hP : 1 ≤ P)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hz : ∀ p, 0 < z p) {F : Matrix (Fin N) (Fin T) ℝ}
    (hF : matrixEquivCols N T F ∈ posConductivityCone N T M E_mat ε₀) :
    HasFDerivAt (cemVecForwardMap hd hΩ E hpart W hW z I E_mat ε₀ hP)
      (mulVecCLM (cemFullJacobianMatrix hd hΩ E hpart W hW z I E_mat ε₀ hP
        (matrixEquivCols N T F)))
      (vecFracEquiv N T F) := by
  have hflat := hasFDerivAt_cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP hconn hz hF
  have hlin : HasFDerivAt
      (fun v : Fin (T * N) → ℝ ↦ matrixEquivCols N T ((vecFracEquiv N T).symm v))
      ((matrixEquivColsCLM N T).comp (vecFracSymmCLM N T)) (vecFracEquiv N T F) :=
    ((matrixEquivColsCLM N T).comp (vecFracSymmCLM N T)).hasFDerivAt
  have hflat' : HasFDerivAt (cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP)
      (cemDiffForwardMapFlatFDeriv hd hΩ E hpart W hW z I E_mat ε₀ hP (matrixEquivCols N T F))
      (matrixEquivCols N T ((vecFracEquiv N T).symm (vecFracEquiv N T F))) := by
    simpa using hflat
  have hcomp := (vecMeasCLM M H P).hasFDerivAt.comp (vecFracEquiv N T F)
    (hflat'.comp (vecFracEquiv N T F) hlin)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun dv ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, vecMeasCLM_apply, matrixEquivColsCLM_apply,
    vecFracSymmCLM_apply, mulVecCLM_apply]
  rw [vecMeasEquiv_cemDiffForwardMapFlatFDeriv, LinearEquiv.apply_symm_apply]

end FDerivSmooth

end VariationalObjective

/-! ### 2. Gauss–Newton Metric, Scaled Proximal Operator, and FR-PRGN / EMDA Loop -/

section ProximalGaussNewton

/-- Regularized Gauss–Newton Hessian matrix `H = Jᵀ * J + α • 1`. -/
def prgnHessian {K_m M_dim : ℕ} (J : Matrix (Fin K_m) (Fin M_dim) ℝ) (α : ℝ) :
    Matrix (Fin M_dim) (Fin M_dim) ℝ :=
  Jᵀ * J + α • 1

lemma prgnHessian_def {K_m M_dim : ℕ} (J : Matrix (Fin K_m) (Fin M_dim) ℝ) (α : ℝ) :
    prgnHessian J α = Jᵀ * J + α • 1 := rfl

@[simp, grind =]
lemma prgnHessian_apply {K_m M_dim : ℕ} (J : Matrix (Fin K_m) (Fin M_dim) ℝ) (α : ℝ)
    (p q : Fin M_dim) :
    prgnHessian J α p q = (Jᵀ * J) p q + (α • (1 : Matrix (Fin M_dim) (Fin M_dim) ℝ)) p q := rfl

/-- Augmented Jacobian Gram identity: for `0 ≤ α`,
`(prgnAugJacobian J α)ᵀ * prgnAugJacobian J α = prgnHessian J α`. -/
theorem prgnAugJacobian_transpose_mul_self {N T K_m : ℕ}
    (J : Matrix (Fin K_m) (Fin (T * N)) ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (prgnAugJacobian J α)ᵀ * prgnAugJacobian J α = prgnHessian J α := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    prgnAugJacobian_inl, prgnAugJacobian_inr, prgnHessian_apply]
  congr 1
  by_cases hpq : p = q
  · subst hpq
    rw [Finset.sum_eq_single p]
    · simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
      exact Real.mul_self_sqrt hα
    · intro k _ hk
      simp [hk]
    · intro hm
      exact (hm (Finset.mem_univ p)).elim
  · have hzero :
        (∑ k : Fin (T * N),
          (Real.sqrt α • (1 : Matrix (Fin (T * N)) (Fin (T * N)) ℝ)) k p *
            (Real.sqrt α • (1 : Matrix (Fin (T * N)) (Fin (T * N)) ℝ)) k q) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkp : k = p
      · subst hkp
        simp [hpq]
      · simp [Matrix.one_apply, hkp]
    rw [hzero]
    simp [hpq]

/-- For every `α > 0`, `prgnHessian J α = Jᵀ * J + α • 1` is strictly positive definite. -/
theorem posDef_prgnHessian {K_m M_dim : ℕ} (J : Matrix (Fin K_m) (Fin M_dim) ℝ)
    {α : ℝ} (hα : 0 < α) : (prgnHessian J α).PosDef := by
  simpa [prgnHessian_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posDef_conjTranspose_mul_self_add_smul_one J hα

/-- For every `α > 0`, `prgnHessian J α` is invertible (`IsUnit`). -/
theorem isUnit_prgnHessian {K_m M_dim : ℕ} (J : Matrix (Fin K_m) (Fin M_dim) ℝ)
    {α : ℝ} (hα : 0 < α) : IsUnit (prgnHessian J α) :=
  (posDef_prgnHessian J hα).isUnit

/-- Symmetry of `prgnHessian J α` for all `α : ℝ`. -/
theorem prgnHessian_isSymm {K_m M_dim : ℕ} (J : Matrix (Fin K_m) (Fin M_dim) ℝ) (α : ℝ) :
    (prgnHessian J α).IsSymm := by
  ext p q
  simp [prgnHessian_def, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm]

/-- Weighted quadratic norm squared `‖v‖_H² = dotProduct v (H *ᵥ v)`. -/
def quadNormSq {M_dim : ℕ} (H : Matrix (Fin M_dim) (Fin M_dim) ℝ) (v : Fin M_dim → ℝ) : ℝ :=
  dotProduct v (H *ᵥ v)

lemma quadNormSq_def {M_dim : ℕ} (H : Matrix (Fin M_dim) (Fin M_dim) ℝ) (v : Fin M_dim → ℝ) :
    quadNormSq H v = dotProduct v (H *ᵥ v) := rfl

@[simp, grind =]
lemma quadNormSq_apply {M_dim : ℕ} (H : Matrix (Fin M_dim) (Fin M_dim) ℝ) (v : Fin M_dim → ℝ) :
    quadNormSq H v = dotProduct v (H *ᵥ v) := rfl

/-- Nonnegativity of `quadNormSq H v` for positive semidefinite `H`. -/
theorem quadNormSq_nonneg_of_posSemidef {M_dim : ℕ} {H : Matrix (Fin M_dim) (Fin M_dim) ℝ}
    (hH : H.PosSemidef) (v : Fin M_dim → ℝ) : 0 ≤ quadNormSq H v := by
  simpa [quadNormSq_apply] using hH.dotProduct_mulVec_nonneg v

/-- Strict positivity of `quadNormSq H v` for positive definite `H` and `v ≠ 0`. -/
theorem quadNormSq_pos_of_posDef {M_dim : ℕ} {H : Matrix (Fin M_dim) (Fin M_dim) ℝ}
    (hH : H.PosDef) {v : Fin M_dim → ℝ} (hv : v ≠ 0) : 0 < quadNormSq H v := by
  simpa [quadNormSq_apply] using hH.dotProduct_mulVec_pos hv

/-- Exact identity `quadNormSq (prgnHessian J α) v = ‖J v‖₂² + α ‖v‖₂²`. -/
theorem quadNormSq_prgnHessian_eq {K_m M_dim : ℕ} (J : Matrix (Fin K_m) (Fin M_dim) ℝ)
    (α : ℝ) (v : Fin M_dim → ℝ) :
    quadNormSq (prgnHessian J α) v = dotProduct (J *ᵥ v) (J *ᵥ v) + α * dotProduct v v := by
  simp only [quadNormSq_apply, prgnHessian_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Coercivity lower bound `α * ‖v‖₂² ≤ ‖v‖_{H}^2` for `0 ≤ α`. -/
theorem alpha_mul_dotProduct_le_quadNormSq_prgnHessian {K_m M_dim : ℕ}
    (J : Matrix (Fin K_m) (Fin M_dim) ℝ) {α : ℝ} (hα : 0 ≤ α) (v : Fin M_dim → ℝ) :
    α * dotProduct v v ≤ quadNormSq (prgnHessian J α) v := by
  rw [quadNormSq_prgnHessian_eq]
  have hnonneg : (0 : ℝ) ≤ dotProduct (J *ᵥ v) (J *ᵥ v) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hv_nn : (0 : ℝ) ≤ α * dotProduct v v :=
    mul_nonneg hα (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  linarith

/-- Frobenius upper bound `‖v‖_H² ≤ (tr(Jᵀ J) + α) * ‖v‖₂²`. -/
theorem quadNormSq_prgnHessian_le {K_m M_dim : ℕ} (J : Matrix (Fin K_m) (Fin M_dim) ℝ)
    (α : ℝ) (v : Fin M_dim → ℝ) :
    quadNormSq (prgnHessian J α) v ≤ (Matrix.trace (Jᵀ * J) + α) * dotProduct v v := by
  rw [quadNormSq_prgnHessian_eq, add_mul]
  gcongr
  have hcs : dotProduct (J *ᵥ v) (J *ᵥ v) ≤
      (∑ i : Fin K_m, ∑ col : Fin M_dim, J i col ^ 2) * dotProduct v v := by
    calc dotProduct (J *ᵥ v) (J *ᵥ v)
        = ∑ i : Fin K_m, (∑ col : Fin M_dim, J i col * v col) ^ 2 := by
            simp only [dotProduct, Matrix.mulVec, sq]
      _ ≤ ∑ i : Fin K_m, (∑ col : Fin M_dim, J i col ^ 2) * (∑ col : Fin M_dim, v col ^ 2) :=
            Finset.sum_le_sum fun i _ ↦
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun col ↦ J i col) v
      _ = (∑ i : Fin K_m, ∑ col : Fin M_dim, J i col ^ 2) * dotProduct v v := by
            simp only [dotProduct, Finset.sum_mul, sq]
  have htr : Matrix.trace (Jᵀ * J) = ∑ i : Fin K_m, ∑ col : Fin M_dim, J i col ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
    rw [Finset.sum_comm]
  rwa [htr]

/-- Inexact Gauss–Newton step `z = F - β H⁻¹ ∇f_α(F)`. -/
def prgnGradStep {N T K_m : ℕ} (J : Matrix (Fin K_m) (Fin (T * N)) ℝ) (r_vec : Fin K_m → ℝ)
    (α β : ℝ) (F_hat F : Matrix (Fin N) (Fin T) ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  F - β • (vecFracEquiv N T).symm
    ((prgnHessian J α)⁻¹ *ᵥ vecFracEquiv N T (prgnGrad J r_vec α F_hat F))

lemma prgnGradStep_def {N T K_m : ℕ} (J : Matrix (Fin K_m) (Fin (T * N)) ℝ) (r_vec : Fin K_m → ℝ)
    (α β : ℝ) (F_hat F : Matrix (Fin N) (Fin T) ℝ) :
    prgnGradStep J r_vec α β F_hat F =
      F - β • (vecFracEquiv N T).symm
        ((prgnHessian J α)⁻¹ *ᵥ vecFracEquiv N T (prgnGrad J r_vec α F_hat F)) := rfl

@[simp, grind =]
lemma prgnGradStep_apply {N T K_m : ℕ} (J : Matrix (Fin K_m) (Fin (T * N)) ℝ) (r_vec : Fin K_m → ℝ)
    (α β : ℝ) (F_hat F : Matrix (Fin N) (Fin T) ℝ) :
    prgnGradStep J r_vec α β F_hat F =
      F - β • (vecFracEquiv N T).symm
        ((prgnHessian J α)⁻¹ *ᵥ vecFracEquiv N T (prgnGrad J r_vec α F_hat F)) := rfl

/-- Linear system characterization of `prgnGradStep`: for `0 < α`,
`H *ᵥ vec(F - z) = β • vec(∇f_α(F))`. -/
theorem prgnGradStep_normal_eq {N T K_m : ℕ} (J : Matrix (Fin K_m) (Fin (T * N)) ℝ)
    (r_vec : Fin K_m → ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) (F_hat F : Matrix (Fin N) (Fin T) ℝ) :
    prgnHessian J α *ᵥ vecFracEquiv N T (F - prgnGradStep J r_vec α β F_hat F) =
      β • vecFracEquiv N T (prgnGrad J r_vec α F_hat F) := by
  have hdiff : F - prgnGradStep J r_vec α β F_hat F =
      β • (vecFracEquiv N T).symm
        ((prgnHessian J α)⁻¹ *ᵥ vecFracEquiv N T (prgnGrad J r_vec α F_hat F)) := by
    simp [prgnGradStep_apply]
  rw [hdiff, map_smul, LinearEquiv.apply_symm_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_prgnHessian J hα)),
    Matrix.one_mulVec]

/-- Scaled proximal subproblem objective
`𝒥̃(F) = (1 / 2) * ‖F - z‖_H² + R(F)`. -/
def prgnSubproblemObj {N T : ℕ} (H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ)
    (z : Matrix (Fin N) (Fin T) ℝ) (R : Matrix (Fin N) (Fin T) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin T) ℝ) : ℝ :=
  (1 / 2 : ℝ) * quadNormSq H (vecFracEquiv N T (F - z)) + R F

lemma prgnSubproblemObj_def {N T : ℕ} (H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ)
    (z : Matrix (Fin N) (Fin T) ℝ) (R : Matrix (Fin N) (Fin T) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin T) ℝ) :
    prgnSubproblemObj H z R F =
      (1 / 2 : ℝ) * quadNormSq H (vecFracEquiv N T (F - z)) + R F := rfl

@[simp, grind =]
lemma prgnSubproblemObj_apply {N T : ℕ} (H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ)
    (z : Matrix (Fin N) (Fin T) ℝ) (R : Matrix (Fin N) (Fin T) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin T) ℝ) :
    prgnSubproblemObj H z R F =
      (1 / 2 : ℝ) * quadNormSq H (vecFracEquiv N T (F - z)) + R F := rfl

/-- Unconstrained extended-real scaled proximal objective `(1 / 2) * ‖F - z‖_H² + g(F)`. -/
def prgnProxUnconstrainedObj {N T : ℕ} (H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ)
    (z : Matrix (Fin N) (Fin T) ℝ) (R : Matrix (Fin N) (Fin T) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin T) ℝ) : EReal :=
  prgnUnconstrainedObj (fun G ↦ (1 / 2 : ℝ) * quadNormSq H (vecFracEquiv N T (G - z))) R F

lemma prgnProxUnconstrainedObj_def {N T : ℕ} (H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ)
    (z : Matrix (Fin N) (Fin T) ℝ) (R : Matrix (Fin N) (Fin T) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin T) ℝ) :
    prgnProxUnconstrainedObj H z R F =
      prgnUnconstrainedObj
        (fun G ↦ (1 / 2 : ℝ) * quadNormSq H (vecFracEquiv N T (G - z))) R F := rfl

@[simp, grind =]
lemma prgnProxUnconstrainedObj_apply {N T : ℕ} (H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ)
    (z : Matrix (Fin N) (Fin T) ℝ) (R : Matrix (Fin N) (Fin T) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin T) ℝ) :
    prgnProxUnconstrainedObj H z R F =
      prgnUnconstrainedObj
        (fun G ↦ (1 / 2 : ℝ) * quadNormSq H (vecFracEquiv N T (G - z))) R F := rfl

end ProximalGaussNewton

end Papers.arxiv_2507_16678
end
