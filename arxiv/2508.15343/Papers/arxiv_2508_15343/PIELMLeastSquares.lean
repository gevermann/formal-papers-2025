/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishi Mishra, Smriti, Ganapathy
   Krishnamurthi, Balaji Srinivasan, Sundararajan Natarajan, "Eig-PIELM: A Mesh-Free Approach
   for Efficient Eigen-Analysis with Physics-Informed Extreme Learning Machines",
   arXiv:2508.15343 (v1), https://arxiv.org/abs/2508.15343, DOI:
   https://doi.org/10.1016/j.cma.2025.118674. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2508_15343.BernsteinBasis
public import Papers.arxiv_2508_15343.GoverningOperators

import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm

/-!
# Physics-Informed Extreme Learning Machine Least-Squares Collocation

This module formalizes Section 3.1 of `arXiv:2508.15343v1`
(*Eig-PIELM: A Mesh-Free Approach for Efficient Eigen-Analysis with Physics-Informed Extreme
Learning Machines*): frozen ridge extreme learning machine feature maps, linear PIELM expansions,
stacked interior and boundary collocation matrices, the quadratic least-squares loss, normal
equations, nonsingular and Moore–Penrose minimum-norm solves, and Tikhonov regularization with
zero-damping convergence.

## Main declarations

- **Features, ansatz & collocation**:
  `Papers.arxiv_2508_15343.ridgeFeature`,
  `Papers.arxiv_2508_15343.contDiff_ridgeFeature`,
  `Papers.arxiv_2508_15343.pielmAnsatz`,
  `Papers.arxiv_2508_15343.contDiff_pielmAnsatz`,
  `Papers.arxiv_2508_15343.collocationEvalMatrix`,
  `Papers.arxiv_2508_15343.operatorCollocationMatrix`,
  `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp_pielmAnsatz_eq_mulVec`,
  `Papers.arxiv_2508_15343.pdeResidual`,
  `Papers.arxiv_2508_15343.bcResidual`,
  `Papers.arxiv_2508_15343.stackedCollocationMatrix`,
  `Papers.arxiv_2508_15343.stackedTargetVec`.
- **Standard PIELM least squares**:
  `Papers.arxiv_2508_15343.pielmLoss`,
  `Papers.arxiv_2508_15343.pielmGramMatrix`,
  `Papers.arxiv_2508_15343.pielmRhsVec`,
  `Papers.arxiv_2508_15343.pielmLoss_add`,
  `Papers.arxiv_2508_15343.hasFDerivAt_pielmLoss`,
  `Papers.arxiv_2508_15343.pielmLoss_minimizer_tfae`,
  `Papers.arxiv_2508_15343.existsUnique_pielmLoss_minimizer_of_isUnit`,
  `Papers.arxiv_2508_15343.pielmGramMatrix_pinv_mulVec_eq_pinv_mulVec`,
  `Papers.arxiv_2508_15343.existsUnique_pielmLoss_minNorm_sol`,
  `Papers.arxiv_2508_15343.existsUnique_pielmTikhonov_minimizer`,
  `Papers.arxiv_2508_15343.tendsto_pielmTikhonovSol_nhdsWithin_zero`.

## Source correspondence

- `\label{sec:pielmtheory}` (Section 3.1, lines 684–728):
  `Papers.arxiv_2508_15343.ridgeFeature`, `Papers.arxiv_2508_15343.pielmAnsatz`,
  `Papers.arxiv_2508_15343.collocationEvalMatrix`,
  `Papers.arxiv_2508_15343.operatorCollocationMatrix`,
  `Papers.arxiv_2508_15343.pdeResidual`, `Papers.arxiv_2508_15343.bcResidual`,
  `Papers.arxiv_2508_15343.stackedCollocationMatrix`,
  `Papers.arxiv_2508_15343.stackedTargetVec`, `Papers.arxiv_2508_15343.pielmLoss`,
  `Papers.arxiv_2508_15343.pielmGramMatrix`, `Papers.arxiv_2508_15343.pielmRhsVec`,
  `Papers.arxiv_2508_15343.pielmLoss_minimizer_tfae`,
  `Papers.arxiv_2508_15343.existsUnique_pielmLoss_minimizer_of_isUnit`,
  `Papers.arxiv_2508_15343.existsUnique_pielmTikhonov_minimizer`,
  `Papers.arxiv_2508_15343.existsUnique_pielmLoss_minNorm_sol`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_15343

open Filter Set
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Ridge ELM Features, Feature-Map Ansatz, and Collocation Matrices -/

section FeaturesAndCollocation

/-- Single hidden-layer ridge feature `x ↦ σ (⟪w, x⟫_ℝ + b)`. -/
def ridgeFeature {d : ℕ} (σ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := σ (⟪w, x⟫_ℝ + b)

/-- Definitional expansion of `Papers.arxiv_2508_15343.ridgeFeature`. -/
theorem ridgeFeature_def {d : ℕ} (σ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ridgeFeature σ w b x = σ (⟪w, x⟫_ℝ + b) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2508_15343.ridgeFeature`. -/
@[simp, grind =] theorem ridgeFeature_apply {d : ℕ} (σ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ridgeFeature σ w b x = σ (⟪w, x⟫_ℝ + b) := by rfl

/-- `C^m`-smoothness of `ridgeFeature σ w b` when `σ` is `C^m`. -/
theorem contDiff_ridgeFeature {d : ℕ} {m : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ m σ)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) : ContDiff ℝ m (ridgeFeature σ w b) :=
  hσ.comp ((contDiff_const.inner ℝ contDiff_id).add contDiff_const)

/-- Linear frozen-feature PIELM expansion `x ↦ ∑ k, β k * ϕ k x`. -/
def pielmAnsatz {X κ : Type*} [Fintype κ] (ϕ : κ → X → ℝ) (β : κ → ℝ) (x : X) : ℝ :=
  ∑ k : κ, β k * ϕ k x

/-- Definitional expansion of `Papers.arxiv_2508_15343.pielmAnsatz`. -/
theorem pielmAnsatz_def {X κ : Type*} [Fintype κ] (ϕ : κ → X → ℝ) (β : κ → ℝ) (x : X) :
    pielmAnsatz ϕ β x = ∑ k : κ, β k * ϕ k x := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2508_15343.pielmAnsatz`. -/
@[simp, grind =] theorem pielmAnsatz_apply {X κ : Type*} [Fintype κ] (ϕ : κ → X → ℝ)
    (β : κ → ℝ) (x : X) : pielmAnsatz ϕ β x = ∑ k : κ, β k * ϕ k x := by rfl

/-- Dot-product form `ϕ(x)ᵀ β` of `Papers.arxiv_2508_15343.pielmAnsatz`. -/
theorem pielmAnsatz_eq_dotProduct {X κ : Type*} [Fintype κ] (ϕ : κ → X → ℝ) (β : κ → ℝ) (x : X) :
    pielmAnsatz ϕ β x = (fun k ↦ ϕ k x) ⬝ᵥ β := by simp only [pielmAnsatz_def, dotProduct, mul_comm]

/-- Function-space linear combination form `∑ k, β k • ϕ k` of
`Papers.arxiv_2508_15343.pielmAnsatz`. -/
theorem pielmAnsatz_eq_sum_smul {X κ : Type*} [Fintype κ] (ϕ : κ → X → ℝ) (β : κ → ℝ) :
    pielmAnsatz ϕ β = ∑ k : κ, β k • ϕ k := by ext x; simp

/-- `C^m`-smoothness of `pielmAnsatz ϕ β` for `C^m` features `ϕ`. -/
theorem contDiff_pielmAnsatz {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    {m : WithTop ℕ∞} {ϕ : κ → E → ℝ} (hϕ : ∀ k : κ, ContDiff ℝ m (ϕ k)) (β : κ → ℝ) :
    ContDiff ℝ m (pielmAnsatz ϕ β) := by
  rw [show pielmAnsatz ϕ β = fun x ↦ ∑ k : κ, β k • ϕ k x by ext x; simp]
  exact ContDiff.sum fun k _ ↦ (contDiff_const (c := β k)).smul (hϕ k)

/-- Pointwise expansion of a PIELM ansatz built from `ridgeFeature`. -/
theorem pielmAnsatz_ridgeFeature_apply {d : ℕ} {κ : Type*} [Fintype κ] (σ : ℝ → ℝ)
    (w : κ → EuclideanSpace ℝ (Fin d)) (b β : κ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pielmAnsatz (fun k ↦ ridgeFeature σ (w k) (b k)) β x =
      ∑ k : κ, β k * σ (⟪w k, x⟫_ℝ + b k) := by rfl

/-- `C^m`-smoothness of a ridge-feature PIELM expansion when `σ` is `C^m`. -/
theorem contDiff_pielmAnsatz_ridgeFeature {d : ℕ} {κ : Type*} [Fintype κ] {m : WithTop ℕ∞}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ m σ) (w : κ → EuclideanSpace ℝ (Fin d)) (b β : κ → ℝ) :
    ContDiff ℝ m (pielmAnsatz (fun k ↦ ridgeFeature σ (w k) (b k)) β) :=
  contDiff_pielmAnsatz (fun k ↦ contDiff_ridgeFeature hσ (w k) (b k)) β

/-- Collocation feature evaluation matrix `Φ` with entries `Φ i k = ϕ k (pts i)`. -/
def collocationEvalMatrix {X ι κ : Type*} (ϕ : κ → X → ℝ) (pts : ι → X) : Matrix ι κ ℝ :=
  Matrix.of fun i k ↦ ϕ k (pts i)

/-- Definitional expansion of `Papers.arxiv_2508_15343.collocationEvalMatrix`. -/
theorem collocationEvalMatrix_def {X ι κ : Type*} (ϕ : κ → X → ℝ) (pts : ι → X) :
    collocationEvalMatrix ϕ pts = Matrix.of fun i k ↦ ϕ k (pts i) := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2508_15343.collocationEvalMatrix`. -/
@[simp, grind =] theorem collocationEvalMatrix_apply {X ι κ : Type*} (ϕ : κ → X → ℝ)
    (pts : ι → X) (i : ι) (k : κ) : collocationEvalMatrix ϕ pts i k = ϕ k (pts i) := by rfl

/-- Evaluation of `collocationEvalMatrix ϕ pts *ᵥ β` at row `i` equals
`pielmAnsatz ϕ β (pts i)`. -/
@[simp] theorem collocationEvalMatrix_mulVec_apply {X ι κ : Type*} [Fintype κ] (ϕ : κ → X → ℝ)
    (pts : ι → X) (β : κ → ℝ) (i : ι) :
    (collocationEvalMatrix ϕ pts *ᵥ β) i = pielmAnsatz ϕ β (pts i) := by
  simp only [Matrix.mulVec, dotProduct, collocationEvalMatrix_apply, pielmAnsatz_apply, mul_comm]

/-- Specialization of `collocationEvalMatrix` to `scaledBernsteinPoly L n`. -/
theorem collocationEvalMatrix_scaledBernsteinPoly (L : ℝ) (n : ℕ) {Nx : ℕ} (xInt : Fin Nx → ℝ) :
    collocationEvalMatrix (fun (k : Fin (n + 1)) x ↦ (scaledBernsteinPoly L n k).eval x) xInt =
      bernsteinCollocationMatrix L n xInt := by ext i k; simp

/-- Operator collocation matrix `Ψ` / `B_bc` with entries `L (ϕ k) (pts i)`. -/
def operatorCollocationMatrix {X ι κ : Type*} (L : (X → ℝ) → (X → ℝ)) (ϕ : κ → X → ℝ)
    (pts : ι → X) : Matrix ι κ ℝ := Matrix.of fun i k ↦ L (ϕ k) (pts i)

/-- Definitional expansion of `Papers.arxiv_2508_15343.operatorCollocationMatrix`. -/
theorem operatorCollocationMatrix_def {X ι κ : Type*} (L : (X → ℝ) → (X → ℝ)) (ϕ : κ → X → ℝ)
    (pts : ι → X) : operatorCollocationMatrix L ϕ pts = Matrix.of fun i k ↦ L (ϕ k) (pts i) := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2508_15343.operatorCollocationMatrix`. -/
@[simp, grind =] theorem operatorCollocationMatrix_apply {X ι κ : Type*} (L : (X → ℝ) → (X → ℝ))
    (ϕ : κ → X → ℝ) (pts : ι → X) (i : ι) (k : κ) :
    operatorCollocationMatrix L ϕ pts i k = L (ϕ k) (pts i) := by rfl

/-- Action of a linear operator `L` on `pielmAnsatz ϕ β` at `pts i` via
`operatorCollocationMatrix`. -/
theorem linOp_pielmAnsatz_eq_operatorCollocationMatrix_mulVec {X ι κ : Type*} [Fintype κ]
    (L : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (ϕ : κ → X → ℝ) (pts : ι → X) (β : κ → ℝ) (i : ι) :
    L (pielmAnsatz ϕ β) (pts i) = (operatorCollocationMatrix L ϕ pts *ᵥ β) i := by
  rw [pielmAnsatz_eq_sum_smul, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    operatorCollocationMatrix_apply, mul_comm]

/-- Action of `eulerBernoulliSpatialOp EI` on `pielmAnsatz ϕ β` via
`operatorCollocationMatrix`. -/
theorem eulerBernoulliSpatialOp_pielmAnsatz_eq_mulVec {ι κ : Type*} [Fintype κ] {EI : ℝ → ℝ}
    {ϕ : κ → ℝ → ℝ} (hEI : ContDiff ℝ 2 EI) (hϕ : ∀ k : κ, ContDiff ℝ 4 (ϕ k))
    (pts : ι → ℝ) (β : κ → ℝ) (i : ι) :
    eulerBernoulliSpatialOp EI (pielmAnsatz ϕ β) (pts i) =
      (operatorCollocationMatrix (eulerBernoulliSpatialOp EI) ϕ pts *ᵥ β) i := by
  classical
  rw [pielmAnsatz_eq_sum_smul, Matrix.mulVec, dotProduct]
  have hsum : ∀ s : Finset κ, ContDiff ℝ 4 (∑ k ∈ s, β k • ϕ k) ∧
      eulerBernoulliSpatialOp EI (∑ k ∈ s, β k • ϕ k) (pts i) =
        ∑ k ∈ s, eulerBernoulliSpatialOp EI (ϕ k) (pts i) * β k := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact ⟨contDiff_const, eulerBernoulliSpatialOp_zero EI (pts i)⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha4 : ContDiff ℝ 4 (β a • ϕ a) := (contDiff_const (c := β a)).smul (hϕ a)
      exact ⟨ha4.add ih.1, by rw [eulerBernoulliSpatialOp_add hEI.contDiffAt ha4.contDiffAt
        ih.1.contDiffAt, eulerBernoulliSpatialOp_smul, smul_eq_mul, mul_comm (β a), ih.2]⟩
  simpa only [operatorCollocationMatrix_apply] using (hsum Finset.univ).2

/-- Pointwise interior PDE residual `L (pielmAnsatz ϕ β) (xInt i) - f (xInt i)`. -/
def pdeResidual {X ιx κ : Type*} [Fintype κ] (L : (X → ℝ) → (X → ℝ)) (ϕ : κ → X → ℝ) (f : X → ℝ)
    (xInt : ιx → X) (β : κ → ℝ) (i : ιx) : ℝ := L (pielmAnsatz ϕ β) (xInt i) - f (xInt i)

/-- Definitional expansion of `Papers.arxiv_2508_15343.pdeResidual`. -/
theorem pdeResidual_def {X ιx κ : Type*} [Fintype κ] (L : (X → ℝ) → (X → ℝ)) (ϕ : κ → X → ℝ)
    (f : X → ℝ) (xInt : ιx → X) (β : κ → ℝ) (i : ιx) :
    pdeResidual L ϕ f xInt β i = L (pielmAnsatz ϕ β) (xInt i) - f (xInt i) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2508_15343.pdeResidual`. -/
@[simp, grind =] theorem pdeResidual_apply {X ιx κ : Type*} [Fintype κ] (L : (X → ℝ) → (X → ℝ))
    (ϕ : κ → X → ℝ) (f : X → ℝ) (xInt : ιx → X) (β : κ → ℝ) (i : ιx) :
    pdeResidual L ϕ f xInt β i = L (pielmAnsatz ϕ β) (xInt i) - f (xInt i) := by rfl

/-- Matrix-vector form `Ψ *ᵥ β - f` of `Papers.arxiv_2508_15343.pdeResidual` for linear `L`. -/
theorem pdeResidual_linOp_eq {X ιx κ : Type*} [Fintype κ] (L : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (ϕ : κ → X → ℝ) (f : X → ℝ) (xInt : ιx → X) (β : κ → ℝ) :
    pdeResidual L ϕ f xInt β = operatorCollocationMatrix L ϕ xInt *ᵥ β - fun i ↦ f (xInt i) := by
  ext i; rw [pdeResidual_apply, Pi.sub_apply, linOp_pielmAnsatz_eq_operatorCollocationMatrix_mulVec]

/-- Pointwise boundary residual `B (pielmAnsatz ϕ β) (xBdry j) - g (xBdry j)`. -/
def bcResidual {X ιb κ : Type*} [Fintype κ] (B : (X → ℝ) → (X → ℝ)) (ϕ : κ → X → ℝ) (g : X → ℝ)
    (xBdry : ιb → X) (β : κ → ℝ) (j : ιb) : ℝ := B (pielmAnsatz ϕ β) (xBdry j) - g (xBdry j)

/-- Definitional expansion of `Papers.arxiv_2508_15343.bcResidual`. -/
theorem bcResidual_def {X ιb κ : Type*} [Fintype κ] (B : (X → ℝ) → (X → ℝ)) (ϕ : κ → X → ℝ)
    (g : X → ℝ) (xBdry : ιb → X) (β : κ → ℝ) (j : ιb) :
    bcResidual B ϕ g xBdry β j = B (pielmAnsatz ϕ β) (xBdry j) - g (xBdry j) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2508_15343.bcResidual`. -/
@[simp, grind =] theorem bcResidual_apply {X ιb κ : Type*} [Fintype κ] (B : (X → ℝ) → (X → ℝ))
    (ϕ : κ → X → ℝ) (g : X → ℝ) (xBdry : ιb → X) (β : κ → ℝ) (j : ιb) :
    bcResidual B ϕ g xBdry β j = B (pielmAnsatz ϕ β) (xBdry j) - g (xBdry j) := by rfl

/-- Matrix-vector form `B_bc *ᵥ β - g` of `Papers.arxiv_2508_15343.bcResidual` for linear `B`. -/
theorem bcResidual_linOp_eq {X ιb κ : Type*} [Fintype κ] (B : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (ϕ : κ → X → ℝ) (g : X → ℝ) (xBdry : ιb → X) (β : κ → ℝ) :
    bcResidual B ϕ g xBdry β =
      operatorCollocationMatrix B ϕ xBdry *ᵥ β - fun j ↦ g (xBdry j) := by
  ext j; rw [bcResidual_apply, Pi.sub_apply, linOp_pielmAnsatz_eq_operatorCollocationMatrix_mulVec]

/-- Row-stacked collocation matrix `𝒳 = [Ψ; B_bc]`. -/
def stackedCollocationMatrix {ιx ιb κ : Type*} (Ψ : Matrix ιx κ ℝ) (Bbc : Matrix ιb κ ℝ) :
    Matrix (ιx ⊕ ιb) κ ℝ := Matrix.of (Sum.elim (fun i k ↦ Ψ i k) (fun j k ↦ Bbc j k))

/-- Definitional expansion of `Papers.arxiv_2508_15343.stackedCollocationMatrix`. -/
theorem stackedCollocationMatrix_def {ιx ιb κ : Type*} (Ψ : Matrix ιx κ ℝ) (Bbc : Matrix ιb κ ℝ) :
    stackedCollocationMatrix Ψ Bbc =
      Matrix.of (Sum.elim (fun i k ↦ Ψ i k) (fun j k ↦ Bbc j k)) := by rfl

/-- Left-block row evaluation of `Papers.arxiv_2508_15343.stackedCollocationMatrix`. -/
@[simp, grind =] theorem stackedCollocationMatrix_inl {ιx ιb κ : Type*} (Ψ : Matrix ιx κ ℝ)
    (Bbc : Matrix ιb κ ℝ) (i : ιx) (k : κ) :
    stackedCollocationMatrix Ψ Bbc (Sum.inl i) k = Ψ i k := by rfl

/-- Right-block row evaluation of `Papers.arxiv_2508_15343.stackedCollocationMatrix`. -/
@[simp, grind =] theorem stackedCollocationMatrix_inr {ιx ιb κ : Type*} (Ψ : Matrix ιx κ ℝ)
    (Bbc : Matrix ιb κ ℝ) (j : ιb) (k : κ) :
    stackedCollocationMatrix Ψ Bbc (Sum.inr j) k = Bbc j k := by rfl

/-- Block matrix-vector multiplication identity for
`Papers.arxiv_2508_15343.stackedCollocationMatrix`. -/
@[simp] theorem stackedCollocationMatrix_mulVec {ιx ιb κ : Type*} [Fintype κ] (Ψ : Matrix ιx κ ℝ)
    (Bbc : Matrix ιb κ ℝ) (β : κ → ℝ) :
    stackedCollocationMatrix Ψ Bbc *ᵥ β = Sum.elim (Ψ *ᵥ β) (Bbc *ᵥ β) := by
  ext (i | j) <;> simp [Matrix.mulVec, dotProduct]

/-- Stacked interior-and-boundary target vector `𝒴 = [f; g]`. -/
def stackedTargetVec {ιx ιb : Type*} (fVec : ιx → ℝ) (gVec : ιb → ℝ) : ιx ⊕ ιb → ℝ :=
  Sum.elim fVec gVec

/-- Definitional expansion of `Papers.arxiv_2508_15343.stackedTargetVec`. -/
theorem stackedTargetVec_def {ιx ιb : Type*} (fVec : ιx → ℝ) (gVec : ιb → ℝ) :
    stackedTargetVec fVec gVec = Sum.elim fVec gVec := by rfl

/-- Left-block evaluation of `Papers.arxiv_2508_15343.stackedTargetVec`. -/
@[simp, grind =] theorem stackedTargetVec_inl {ιx ιb : Type*} (fVec : ιx → ℝ) (gVec : ιb → ℝ)
    (i : ιx) : stackedTargetVec fVec gVec (Sum.inl i) = fVec i := by rfl

/-- Right-block evaluation of `Papers.arxiv_2508_15343.stackedTargetVec`. -/
@[simp, grind =] theorem stackedTargetVec_inr {ιx ιb : Type*} (fVec : ιx → ℝ) (gVec : ιb → ℝ)
    (j : ιb) : stackedTargetVec fVec gVec (Sum.inr j) = gVec j := by rfl

end FeaturesAndCollocation

/-! ### 2. Physics-Informed Least-Squares Loss, Normal Equations, and Linear Solves -/

private lemma dotProduct_self_nonneg {α : Type*} [Fintype α] (v : α → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

/-- Exact Fréchet derivative of the quadratic residual `b ↦ (1/2) ‖M b - y‖₂²` at `β`. -/
theorem hasFDerivAt_half_mulVec_sub_sq {α κ : Type*} [Fintype α] [Fintype κ]
    (M : Matrix α κ ℝ) (y : α → ℝ) (β : κ → ℝ) :
    HasFDerivAt (fun b : κ → ℝ ↦ (1 / 2 : ℝ) * ((M *ᵥ b - y) ⬝ᵥ (M *ᵥ b - y)))
      (∑ k : κ, (Mᵀ *ᵥ (M *ᵥ β - y)) k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k) β := by
  have hrow : ∀ i : α, HasFDerivAt (fun b : κ → ℝ ↦ ((M *ᵥ b) i - y i) ^ 2)
      ((2 • ((M *ᵥ β) i - y i) ^ (2 - 1)) •
        ∑ k : κ, M i k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k) β := fun i ↦ by
    let L : (κ → ℝ) →L[ℝ] ℝ :=
      ∑ k : κ, M i k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k
    have hL : (L : (κ → ℝ) → ℝ) = fun b : κ → ℝ ↦ (M *ᵥ b) i := by
      ext b; simp [L, sum_apply, smul_apply, Matrix.mulVec, dotProduct]
    exact ((hL ▸ L.hasFDerivAt (x := β)).sub_const (y i)).pow 2
  have hfn : (fun b : κ → ℝ ↦ (1 / 2 : ℝ) * ∑ i : α, ((M *ᵥ b) i - y i) ^ 2) =
      fun b : κ → ℝ ↦ (1 / 2 : ℝ) * ((M *ᵥ b - y) ⬝ᵥ (M *ᵥ b - y)) := by
    ext b; simp [dotProduct, sq]
  refine (hfn ▸ (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hrow i).const_mul
    (1 / 2 : ℝ)).congr_fderiv ?_
  ext δ; simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul]
  have h1 : (1 / 2 : ℝ) * ∑ i : α, 2 * ((M *ᵥ β) i - y i) ^ (2 - 1) * ∑ k : κ, M i k * δ k =
      (M *ᵥ δ) ⬝ᵥ (M *ᵥ β - y) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]; norm_num; ring
  rw [h1, dotProduct_comm, Matrix.dotProduct_mulVec]
  simp only [Matrix.mulVec_transpose, dotProduct, mul_comm]

/-- A finite linear combination of coordinate projections vanishes iff its coefficient vector is
zero. -/
theorem clm_sum_proj_eq_zero_iff {κ : Type*} [Fintype κ] (g : κ → ℝ) :
    (∑ k : κ, g k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k) = 0 ↔ g = 0 := by
  classical
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ by simp [h]⟩
  simpa [sum_apply, smul_apply, Pi.single_apply] using DFunLike.congr_fun h (Pi.single j 1)

section StandardPIELM

variable {ιx ιb κ : Type*} [Fintype ιx] [Fintype ιb]

/-- Physics-informed least-squares objective `J(β) = (1/2) ‖𝒳 β - 𝒴‖₂²`. -/
def pielmLoss [Fintype κ] (Ψ : Matrix ιx κ ℝ) (Bbc : Matrix ιb κ ℝ) (fVec : ιx → ℝ)
    (gVec : ιb → ℝ) (β : κ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((stackedCollocationMatrix Ψ Bbc *ᵥ β - stackedTargetVec fVec gVec) ⬝ᵥ
    (stackedCollocationMatrix Ψ Bbc *ᵥ β - stackedTargetVec fVec gVec))

/-- Definitional expansion of `Papers.arxiv_2508_15343.pielmLoss`. -/
theorem pielmLoss_def [Fintype κ] (Ψ : Matrix ιx κ ℝ) (Bbc : Matrix ιb κ ℝ) (fVec : ιx → ℝ)
    (gVec : ιb → ℝ) (β : κ → ℝ) :
    pielmLoss Ψ Bbc fVec gVec β = (1 / 2 : ℝ) *
      ((stackedCollocationMatrix Ψ Bbc *ᵥ β - stackedTargetVec fVec gVec) ⬝ᵥ
        (stackedCollocationMatrix Ψ Bbc *ᵥ β - stackedTargetVec fVec gVec)) := by rfl

/-- Euclidean norm-squared form `J(β) = (1/2) ‖𝒳 β - 𝒴‖₂²`. -/
theorem pielmLoss_eq_half_norm_sq [Fintype κ] (Ψ : Matrix ιx κ ℝ) (Bbc : Matrix ιb κ ℝ)
    (fVec : ιx → ℝ) (gVec : ιb → ℝ) (β : κ → ℝ) :
    pielmLoss Ψ Bbc fVec gVec β = (1 / 2 : ℝ) *
      ‖WithLp.toLp 2 (stackedCollocationMatrix Ψ Bbc *ᵥ β - stackedTargetVec fVec gVec)‖ ^ 2 := by
  rw [pielmLoss_def, EuclideanSpace.norm_sq_eq]; congr 1; simp [dotProduct, sq]

/-- Interior-plus-boundary splitting of `Papers.arxiv_2508_15343.pielmLoss`. -/
theorem pielmLoss_eq_add_interior_boundary [Fintype κ] (Ψ : Matrix ιx κ ℝ) (Bbc : Matrix ιb κ ℝ)
    (fVec : ιx → ℝ) (gVec : ιb → ℝ) (β : κ → ℝ) :
    pielmLoss Ψ Bbc fVec gVec β =
      (1 / 2 : ℝ) * ((Ψ *ᵥ β - fVec) ⬝ᵥ (Ψ *ᵥ β - fVec)) +
        (1 / 2 : ℝ) * ((Bbc *ᵥ β - gVec) ⬝ᵥ (Bbc *ᵥ β - gVec)) := by
  rw [pielmLoss_def]; simp only [dotProduct, Fintype.sum_sum_type, stackedCollocationMatrix_mulVec,
    stackedTargetVec_def, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr]; ring

/-- Normal-equation Gram matrix `H := Ψᵀ Ψ + B_bcᵀ B_bc`. -/
def pielmGramMatrix (Ψ : Matrix ιx κ ℝ) (Bbc : Matrix ιb κ ℝ) : Matrix κ κ ℝ :=
  Ψᵀ * Ψ + Bbcᵀ * Bbc

/-- Definitional expansion of `Papers.arxiv_2508_15343.pielmGramMatrix`. -/
theorem pielmGramMatrix_def (Ψ : Matrix ιx κ ℝ) (Bbc : Matrix ιb κ ℝ) :
    pielmGramMatrix Ψ Bbc = Ψᵀ * Ψ + Bbcᵀ * Bbc := by rfl

/-- Normal-equation right-hand side vector `q := Ψᵀ f + B_bcᵀ g`. -/
def pielmRhsVec (Ψ : Matrix ιx κ ℝ) (Bbc : Matrix ιb κ ℝ) (fVec : ιx → ℝ) (gVec : ιb → ℝ) :
    κ → ℝ := Ψᵀ *ᵥ fVec + Bbcᵀ *ᵥ gVec

/-- Definitional expansion of `Papers.arxiv_2508_15343.pielmRhsVec`. -/
theorem pielmRhsVec_def (Ψ : Matrix ιx κ ℝ) (Bbc : Matrix ιb κ ℝ) (fVec : ιx → ℝ)
    (gVec : ιb → ℝ) : pielmRhsVec Ψ Bbc fVec gVec = Ψᵀ *ᵥ fVec + Bbcᵀ *ᵥ gVec := by rfl

/-- Block Gram identity `𝒳ᵀ * 𝒳 = pielmGramMatrix Ψ Bbc`. -/
theorem transpose_mul_self_stackedCollocationMatrix (Ψ : Matrix ιx κ ℝ) (Bbc : Matrix ιb κ ℝ) :
    (stackedCollocationMatrix Ψ Bbc)ᵀ * stackedCollocationMatrix Ψ Bbc =
      pielmGramMatrix Ψ Bbc := by
  ext p q; simp [Matrix.mul_apply, pielmGramMatrix_def, Fintype.sum_sum_type]

/-- Block right-hand side identity `𝒳ᵀ *ᵥ 𝒴 = pielmRhsVec Ψ Bbc fVec gVec`. -/
theorem transpose_stackedCollocationMatrix_mulVec_stackedTargetVec (Ψ : Matrix ιx κ ℝ)
    (Bbc : Matrix ιb κ ℝ) (fVec : ιx → ℝ) (gVec : ιb → ℝ) :
    (stackedCollocationMatrix Ψ Bbc)ᵀ *ᵥ stackedTargetVec fVec gVec =
      pielmRhsVec Ψ Bbc fVec gVec := by
  ext k; simp [Matrix.mulVec, dotProduct, pielmRhsVec_def, Fintype.sum_sum_type]

/-- Symmetry of `Papers.arxiv_2508_15343.pielmGramMatrix`. -/
theorem isSymm_pielmGramMatrix (Ψ : Matrix ιx κ ℝ) (Bbc : Matrix ιb κ ℝ) :
    (pielmGramMatrix Ψ Bbc).IsSymm := by
  rw [← transpose_mul_self_stackedCollocationMatrix, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Positive semidefiniteness of `Papers.arxiv_2508_15343.pielmGramMatrix`. -/
theorem posSemidef_pielmGramMatrix [Finite κ] (Ψ : Matrix ιx κ ℝ) (Bbc : Matrix ιb κ ℝ) :
    (pielmGramMatrix Ψ Bbc).PosSemidef := by
  rw [← transpose_mul_self_stackedCollocationMatrix]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (stackedCollocationMatrix Ψ Bbc)

/-- Exact quadratic expansion `J(β + δ) = J(β) + δᵀ (H β - q) + (1/2) ‖𝒳 δ‖₂²`. -/
theorem pielmLoss_add [Fintype κ] (Ψ : Matrix ιx κ ℝ) (Bbc : Matrix ιb κ ℝ) (fVec : ιx → ℝ)
    (gVec : ιb → ℝ) (β δ : κ → ℝ) :
    pielmLoss Ψ Bbc fVec gVec (β + δ) = pielmLoss Ψ Bbc fVec gVec β +
      δ ⬝ᵥ (pielmGramMatrix Ψ Bbc *ᵥ β - pielmRhsVec Ψ Bbc fVec gVec) +
      (1 / 2 : ℝ) *
        ((stackedCollocationMatrix Ψ Bbc *ᵥ δ) ⬝ᵥ (stackedCollocationMatrix Ψ Bbc *ᵥ δ)) := by
  let X := stackedCollocationMatrix Ψ Bbc; let Y := stackedTargetVec fVec gVec
  have hgrad : Xᵀ *ᵥ (X *ᵥ β - Y) = pielmGramMatrix Ψ Bbc *ᵥ β - pielmRhsVec Ψ Bbc fVec gVec := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, transpose_mul_self_stackedCollocationMatrix,
      transpose_stackedCollocationMatrix_mulVec_stackedTargetVec]
  have hcross : (X *ᵥ δ) ⬝ᵥ (X *ᵥ β - Y) =
      δ ⬝ᵥ (pielmGramMatrix Ψ Bbc *ᵥ β - pielmRhsVec Ψ Bbc fVec gVec) := by
    rw [← hgrad, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [pielmLoss_def, pielmLoss_def]
  change (1 / 2 : ℝ) * ((X *ᵥ (β + δ) - Y) ⬝ᵥ (X *ᵥ (β + δ) - Y)) =
    (1 / 2 : ℝ) * ((X *ᵥ β - Y) ⬝ᵥ (X *ᵥ β - Y)) + _ + (1 / 2 : ℝ) * ((X *ᵥ δ) ⬝ᵥ (X *ᵥ δ))
  rw [show X *ᵥ (β + δ) - Y = (X *ᵥ β - Y) + X *ᵥ δ by rw [Matrix.mulVec_add]; abel,
    add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (X *ᵥ β - Y) (X *ᵥ δ), hcross]
  ring

/-- Exact Fréchet derivative of `pielmLoss Ψ Bbc fVec gVec` at `β`. -/
theorem hasFDerivAt_pielmLoss [Fintype κ] (Ψ : Matrix ιx κ ℝ) (Bbc : Matrix ιb κ ℝ)
    (fVec : ιx → ℝ) (gVec : ιb → ℝ) (β : κ → ℝ) :
    HasFDerivAt (pielmLoss Ψ Bbc fVec gVec)
      (∑ k : κ, (pielmGramMatrix Ψ Bbc *ᵥ β - pielmRhsVec Ψ Bbc fVec gVec) k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k) β := by
  have hd := hasFDerivAt_half_mulVec_sub_sq (stackedCollocationMatrix Ψ Bbc)
    (stackedTargetVec fVec gVec) β
  have hfn : (fun b : κ → ℝ ↦
      (1 / 2 : ℝ) * ((stackedCollocationMatrix Ψ Bbc *ᵥ b - stackedTargetVec fVec gVec) ⬝ᵥ
        (stackedCollocationMatrix Ψ Bbc *ᵥ b - stackedTargetVec fVec gVec))) =
      pielmLoss Ψ Bbc fVec gVec := funext (pielmLoss_def Ψ Bbc fVec gVec)
  have hgrad : (stackedCollocationMatrix Ψ Bbc)ᵀ *ᵥ
      (stackedCollocationMatrix Ψ Bbc *ᵥ β - stackedTargetVec fVec gVec) =
      pielmGramMatrix Ψ Bbc *ᵥ β - pielmRhsVec Ψ Bbc fVec gVec := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, transpose_mul_self_stackedCollocationMatrix,
      transpose_stackedCollocationMatrix_mulVec_stackedTargetVec]
  rwa [hfn, hgrad] at hd

/-- First-order stationarity of `pielmLoss` coincides with the normal equations `H *ᵥ β = q`. -/
theorem fderiv_pielmLoss_eq_zero_iff [Fintype κ] (Ψ : Matrix ιx κ ℝ) (Bbc : Matrix ιb κ ℝ)
    (fVec : ιx → ℝ) (gVec : ιb → ℝ) (β : κ → ℝ) :
    fderiv ℝ (pielmLoss Ψ Bbc fVec gVec) β = 0 ↔
      pielmGramMatrix Ψ Bbc *ᵥ β = pielmRhsVec Ψ Bbc fVec gVec := by
  rw [(hasFDerivAt_pielmLoss Ψ Bbc fVec gVec β).fderiv, clm_sum_proj_eq_zero_iff, sub_eq_zero]

/-- Global minimization of `pielmLoss` is equivalent to the normal equations `H *ᵥ β = q`. -/
theorem pielmLoss_le_forall_iff_normal_eq [Fintype κ] (Ψ : Matrix ιx κ ℝ) (Bbc : Matrix ιb κ ℝ)
    (fVec : ιx → ℝ) (gVec : ιb → ℝ) (β : κ → ℝ) :
    (∀ γ : κ → ℝ, pielmLoss Ψ Bbc fVec gVec β ≤ pielmLoss Ψ Bbc fVec gVec γ) ↔
      pielmGramMatrix Ψ Bbc *ᵥ β = pielmRhsVec Ψ Bbc fVec gVec := by
  let g := pielmGramMatrix Ψ Bbc *ᵥ β - pielmRhsVec Ψ Bbc fVec gVec
  refine ⟨fun hmin ↦ by_contra fun hne ↦ ?_, fun hnorm γ ↦ ?_⟩
  · have hgg : 0 < g ⬝ᵥ g := lt_of_le_of_ne (dotProduct_self_nonneg g)
      (Ne.symm (dotProduct_self_eq_zero.not.mpr (sub_ne_zero.mpr hne)))
    let Xg := stackedCollocationMatrix Ψ Bbc *ᵥ g; let t := (g ⬝ᵥ g) / (Xg ⬝ᵥ Xg + 1)
    have hstep := hmin (β + (-t) • g); rw [pielmLoss_add] at hstep
    have hle : t * (Xg ⬝ᵥ Xg) < g ⬝ᵥ g := by
      dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀
        (add_pos_of_nonneg_of_pos (dotProduct_self_nonneg Xg) zero_lt_one)]
      nlinarith [dotProduct_self_nonneg Xg]
    have ht_pos : 0 < t := div_pos hgg (add_pos_of_nonneg_of_pos (dotProduct_self_nonneg Xg)
      zero_lt_one)
    have hquad : (-t • g) ⬝ᵥ g + (1 / 2 : ℝ) * ((stackedCollocationMatrix Ψ Bbc *ᵥ (-t • g)) ⬝ᵥ
        (stackedCollocationMatrix Ψ Bbc *ᵥ (-t • g))) < 0 := by
      simp only [neg_smul, neg_dotProduct, smul_dotProduct, Matrix.mulVec_neg, Matrix.mulVec_smul,
        dotProduct_neg, dotProduct_smul, smul_eq_mul]
      change -(t * (g ⬝ᵥ g)) + (1 / 2 : ℝ) * -(t * -(t * (Xg ⬝ᵥ Xg))) < 0
      rw [show -(t * (g ⬝ᵥ g)) + (1 / 2 : ℝ) * -(t * -(t * (Xg ⬝ᵥ Xg))) =
        -(t * (g ⬝ᵥ g)) + (1 / 2 : ℝ) * (t * (t * (Xg ⬝ᵥ Xg))) by ring]; nlinarith
    linarith
  · rw [show γ = β + (γ - β) from (add_sub_cancel β γ).symm, pielmLoss_add, hnorm, sub_self,
      dotProduct_zero, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (dotProduct_self_nonneg _))

/-- **Five-way equivalence (`List.TFAE`) for standard PIELM least-squares minimizers.** -/
theorem pielmLoss_minimizer_tfae [Fintype κ] [DecidableEq κ] (Ψ : Matrix ιx κ ℝ)
    (Bbc : Matrix ιb κ ℝ) (fVec : ιx → ℝ) (gVec : ιb → ℝ) (β : κ → ℝ) :
    List.TFAE
      [∀ γ : κ → ℝ, pielmLoss Ψ Bbc fVec gVec β ≤ pielmLoss Ψ Bbc fVec gVec γ,
        (stackedCollocationMatrix Ψ Bbc).IsLeastSquaresSol
          (WithLp.toLp 2 (stackedTargetVec fVec gVec)) (WithLp.toLp 2 β),
        ((stackedCollocationMatrix Ψ Bbc)ᵀ * stackedCollocationMatrix Ψ Bbc) *ᵥ β =
          (stackedCollocationMatrix Ψ Bbc)ᵀ *ᵥ stackedTargetVec fVec gVec,
        pielmGramMatrix Ψ Bbc *ᵥ β = pielmRhsVec Ψ Bbc fVec gVec,
        fderiv ℝ (pielmLoss Ψ Bbc fVec gVec) β = 0] := by
  tfae_have 1 ↔ 4 := pielmLoss_le_forall_iff_normal_eq Ψ Bbc fVec gVec β
  tfae_have 2 ↔ 3 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isLeastSquaresSol_iff_normal_mulVec (A := stackedCollocationMatrix Ψ Bbc)
        (b := WithLp.toLp 2 (stackedTargetVec fVec gVec)) (x := WithLp.toLp 2 β))
  tfae_have 3 ↔ 4 := by
    rw [transpose_mul_self_stackedCollocationMatrix,
      transpose_stackedCollocationMatrix_mulVec_stackedTargetVec]
  tfae_have 5 ↔ 4 := fderiv_pielmLoss_eq_zero_iff Ψ Bbc fVec gVec β; tfae_finish

/-- Invertibility of `pielmGramMatrix Ψ Bbc` is equivalent to full column rank of
`stackedCollocationMatrix Ψ Bbc`. -/
theorem isUnit_pielmGramMatrix_iff_injective [Fintype κ] [DecidableEq κ] (Ψ : Matrix ιx κ ℝ)
    (Bbc : Matrix ιb κ ℝ) : IsUnit (pielmGramMatrix Ψ Bbc) ↔
      Function.Injective (stackedCollocationMatrix Ψ Bbc).mulVec := by
  rw [← transpose_mul_self_stackedCollocationMatrix]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective (stackedCollocationMatrix Ψ Bbc)

/-- **Nonsingular PIELM solve.** When `H` is a unit, `H⁻¹ *ᵥ q` uniquely minimizes `pielmLoss`. -/
theorem existsUnique_pielmLoss_minimizer_of_isUnit [Fintype κ] [DecidableEq κ]
    {Ψ : Matrix ιx κ ℝ} {Bbc : Matrix ιb κ ℝ} (hH : IsUnit (pielmGramMatrix Ψ Bbc))
    (fVec : ιx → ℝ) (gVec : ιb → ℝ) :
    (∀ γ : κ → ℝ, pielmLoss Ψ Bbc fVec gVec
        ((pielmGramMatrix Ψ Bbc)⁻¹ *ᵥ pielmRhsVec Ψ Bbc fVec gVec) ≤
        pielmLoss Ψ Bbc fVec gVec γ) ∧
      ∀ β : κ → ℝ, (∀ γ : κ → ℝ, pielmLoss Ψ Bbc fVec gVec β ≤ pielmLoss Ψ Bbc fVec gVec γ) →
        β = (pielmGramMatrix Ψ Bbc)⁻¹ *ᵥ pielmRhsVec Ψ Bbc fVec gVec := by
  have hdet : IsUnit (pielmGramMatrix Ψ Bbc).det := (Matrix.isUnit_iff_isUnit_det _).mp hH
  refine ⟨(pielmLoss_le_forall_iff_normal_eq Ψ Bbc fVec gVec _).mpr ?_, fun β hβ ↦ ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · have hmul := congrArg ((pielmGramMatrix Ψ Bbc)⁻¹ *ᵥ ·)
      ((pielmLoss_le_forall_iff_normal_eq Ψ Bbc fVec gVec β).mp hβ)
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul

/-- **Gram pseudoinverse identity:** `H⁺ *ᵥ q = 𝒳⁺ *ᵥ 𝒴`. -/
theorem pielmGramMatrix_pinv_mulVec_eq_pinv_mulVec [Fintype κ] (Ψ : Matrix ιx κ ℝ)
    (Bbc : Matrix ιb κ ℝ) (fVec : ιx → ℝ) (gVec : ιb → ℝ) :
    (pielmGramMatrix Ψ Bbc).pinv *ᵥ pielmRhsVec Ψ Bbc fVec gVec =
      (stackedCollocationMatrix Ψ Bbc).pinv *ᵥ stackedTargetVec fVec gVec := by
  rw [← transpose_mul_self_stackedCollocationMatrix,
    ← transpose_stackedCollocationMatrix_mulVec_stackedTargetVec, Matrix.mulVec_mulVec,
    Matrix.pinv_transpose_mul_self_mul_transpose]

/-- **Moore–Penrose minimum-norm PIELM solve.** `H⁺ *ᵥ q` globally minimizes `pielmLoss` and
uniquely minimizes `β ⬝ᵥ β` among all normal-equation solutions. -/
theorem existsUnique_pielmLoss_minNorm_sol [Fintype κ] (Ψ : Matrix ιx κ ℝ) (Bbc : Matrix ιb κ ℝ)
    (fVec : ιx → ℝ) (gVec : ιb → ℝ) :
    let βPinv := (pielmGramMatrix Ψ Bbc).pinv *ᵥ pielmRhsVec Ψ Bbc fVec gVec
    (∀ γ : κ → ℝ, pielmLoss Ψ Bbc fVec gVec βPinv ≤ pielmLoss Ψ Bbc fVec gVec γ) ∧
      pielmGramMatrix Ψ Bbc *ᵥ βPinv = pielmRhsVec Ψ Bbc fVec gVec ∧
      (∀ β : κ → ℝ, pielmGramMatrix Ψ Bbc *ᵥ β = pielmRhsVec Ψ Bbc fVec gVec →
        βPinv ⬝ᵥ βPinv ≤ β ⬝ᵥ β) ∧
      (∀ β : κ → ℝ, pielmGramMatrix Ψ Bbc *ᵥ β = pielmRhsVec Ψ Bbc fVec gVec →
        (β ⬝ᵥ β = βPinv ⬝ᵥ βPinv ↔ β = βPinv)) := by
  classical
  intro βPinv
  let X := stackedCollocationMatrix Ψ Bbc; let Y := stackedTargetVec fVec gVec
  have hβ_eq : WithLp.toLp 2 βPinv = X.pinv.toEuclideanLin (WithLp.toLp 2 Y) := by
    apply (WithLp.ofLp_injective 2); rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    exact pielmGramMatrix_pinv_mulVec_eq_pinv_mulVec Ψ Bbc fVec gVec
  have hls_of : ∀ β : κ → ℝ, pielmGramMatrix Ψ Bbc *ᵥ β = pielmRhsVec Ψ Bbc fVec gVec →
      X.IsLeastSquaresSol (WithLp.toLp 2 Y) (WithLp.toLp 2 β) := fun β hβ ↦ by
    rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
    simpa only [X, Y, Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_mul_self_stackedCollocationMatrix,
      transpose_stackedCollocationMatrix_mulVec_stackedTargetVec] using hβ
  have hnorm_pinv : pielmGramMatrix Ψ Bbc *ᵥ βPinv = pielmRhsVec Ψ Bbc fVec gVec := by
    have hmul := Matrix.isLeastSquaresSol_iff_normal_mulVec.mp
      (hβ_eq ▸ Matrix.isLeastSquaresSol_pinv X (WithLp.toLp 2 Y))
    simpa only [X, Y, Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_mul_self_stackedCollocationMatrix,
      transpose_stackedCollocationMatrix_mulVec_stackedTargetVec] using hmul
  have hdot : ∀ v : κ → ℝ, v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  refine ⟨(pielmLoss_le_forall_iff_normal_eq Ψ Bbc fVec gVec βPinv).mpr hnorm_pinv, hnorm_pinv,
    fun β hβ ↦ ?_, fun β hβ ↦ ?_⟩
  · rw [hdot βPinv, hdot β, hβ_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_pinv_toEuclideanLin_le (hls_of β hβ)) 2
  · rw [hdot β, hdot βPinv, hβ_eq, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      Matrix.norm_eq_norm_pinv_iff_eq (hls_of β hβ), ← hβ_eq, (WithLp.toLp_injective 2).eq_iff]

/-- Strict positive definiteness of the Tikhonov-shifted Gram matrix `H + ε • 1` for `0 < ε`. -/
theorem posDef_pielmGramMatrix_add_smul_one [Finite κ] [DecidableEq κ] (Ψ : Matrix ιx κ ℝ)
    (Bbc : Matrix ιb κ ℝ) {ε : ℝ} (hε : 0 < ε) : (pielmGramMatrix Ψ Bbc + ε • 1).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_pielmGramMatrix Ψ Bbc) (Matrix.PosDef.one.smul hε)

/-- Bridge between `(H + ε • 1)⁻¹ *ᵥ q` and `(𝒳.tikhonovMatrix ε) *ᵥ 𝒴`. -/
theorem pielmTikhonovSol_eq_tikhonovMatrix_mulVec [Fintype κ] [DecidableEq κ] (Ψ : Matrix ιx κ ℝ)
    (Bbc : Matrix ιb κ ℝ) (fVec : ιx → ℝ) (gVec : ιb → ℝ) (ε : ℝ) :
    (pielmGramMatrix Ψ Bbc + ε • 1)⁻¹ *ᵥ pielmRhsVec Ψ Bbc fVec gVec =
      (stackedCollocationMatrix Ψ Bbc).tikhonovMatrix ε *ᵥ stackedTargetVec fVec gVec := by
  rw [Matrix.tikhonovMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, id_eq, transpose_mul_self_stackedCollocationMatrix,
    ← Matrix.mulVec_mulVec, transpose_stackedCollocationMatrix_mulVec_stackedTargetVec]

/-- **Tikhonov regularized PIELM solve.** For `0 < ε`, `(H + ε • 1)⁻¹ *ᵥ q` uniquely minimizes
`J(β) + (ε / 2) * (β ⬝ᵥ β)`. -/
theorem existsUnique_pielmTikhonov_minimizer [Fintype κ] [DecidableEq κ] (Ψ : Matrix ιx κ ℝ)
    (Bbc : Matrix ιb κ ℝ) (fVec : ιx → ℝ) (gVec : ιb → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let βReg := (pielmGramMatrix Ψ Bbc + ε • 1)⁻¹ *ᵥ pielmRhsVec Ψ Bbc fVec gVec
    (∀ γ : κ → ℝ, pielmLoss Ψ Bbc fVec gVec βReg + (ε / 2) * (βReg ⬝ᵥ βReg) ≤
        pielmLoss Ψ Bbc fVec gVec γ + (ε / 2) * (γ ⬝ᵥ γ)) ∧
      ∀ β : κ → ℝ, (∀ γ : κ → ℝ, pielmLoss Ψ Bbc fVec gVec β + (ε / 2) * (β ⬝ᵥ β) ≤
          pielmLoss Ψ Bbc fVec gVec γ + (ε / 2) * (γ ⬝ᵥ γ)) → β = βReg := by
  classical
  intro βReg
  let X := stackedCollocationMatrix Ψ Bbc; let Y := stackedTargetVec fVec gVec
  have hobj : ∀ v : κ → ℝ, pielmLoss Ψ Bbc fVec gVec v + (ε / 2) * (v ⬝ᵥ v) =
      (1 / 2 : ℝ) * X.tikhonovObjective (WithLp.toLp 2 Y) ε (WithLp.toLp 2 v) := fun v ↦ by
    rw [pielmLoss_eq_half_norm_sq, Matrix.tikhonovObjective_def]
    have hv : v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    have hXv : WithLp.toLp 2 (X *ᵥ v - Y) =
        X.toEuclideanLin (WithLp.toLp 2 v) - WithLp.toLp 2 Y := by
      apply (WithLp.ofLp_injective 2)
      rw [WithLp.ofLp_sub, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hv, hXv]; ring
  have hβ_eq : WithLp.toLp 2 βReg = (X.tikhonovMatrix ε).toEuclideanLin (WithLp.toLp 2 Y) := by
    apply (WithLp.ofLp_injective 2); rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    exact pielmTikhonovSol_eq_tikhonovMatrix_mulVec Ψ Bbc fVec gVec ε
  have hleast := Matrix.isLeast_tikhonovObjective X (WithLp.toLp 2 Y) hε
  refine ⟨fun γ ↦ ?_, fun β hβ ↦ ?_⟩
  · rw [hobj βReg, hobj γ, hβ_eq]
    exact mul_le_mul_of_nonneg_left (hleast.2 ⟨WithLp.toLp 2 γ, rfl⟩) (by positivity)
  · have hle1 := hβ βReg; have hle2 : X.tikhonovObjective (WithLp.toLp 2 Y) ε (WithLp.toLp 2 βReg) ≤
        X.tikhonovObjective (WithLp.toLp 2 Y) ε (WithLp.toLp 2 β) :=
      hβ_eq ▸ hleast.2 ⟨WithLp.toLp 2 β, rfl⟩
    rw [hobj β, hobj βReg] at hle1
    have heq : X.tikhonovObjective (WithLp.toLp 2 Y) ε (WithLp.toLp 2 β) =
        X.tikhonovObjective (WithLp.toLp 2 Y) ε
          ((X.tikhonovMatrix ε).toEuclideanLin (WithLp.toLp 2 Y)) := by rw [← hβ_eq]; linarith
    exact (WithLp.toLp_injective 2)
      (((Matrix.tikhonovObjective_eq_iff X (WithLp.toLp 2 Y) hε _).mp heq).trans hβ_eq.symm)

/-- **Zero-damping limit:** as `ε → 0⁺`, `(H + ε • 1)⁻¹ *ᵥ q → H⁺ *ᵥ q`. -/
theorem tendsto_pielmTikhonovSol_nhdsWithin_zero [Fintype κ] [DecidableEq κ] (Ψ : Matrix ιx κ ℝ)
    (Bbc : Matrix ιb κ ℝ) (fVec : ιx → ℝ) (gVec : ιb → ℝ) :
    Tendsto (fun ε : ℝ ↦ (pielmGramMatrix Ψ Bbc + ε • 1)⁻¹ *ᵥ pielmRhsVec Ψ Bbc fVec gVec)
      (𝓝[>] 0) (𝓝 ((pielmGramMatrix Ψ Bbc).pinv *ᵥ pielmRhsVec Ψ Bbc fVec gVec)) := by
  let X := stackedCollocationMatrix Ψ Bbc; let Y := stackedTargetVec fVec gVec
  simp_rw [pielmTikhonovSol_eq_tikhonovMatrix_mulVec, pielmGramMatrix_pinv_mulVec_eq_pinv_mulVec]
  have hM := Matrix.tendsto_tikhonovMatrix_nhdsWithin_zero X
  refine tendsto_pi_nhds.mpr fun k ↦ ?_; simp only [Matrix.mulVec, dotProduct]
  have hs : ∀ s : Finset (ιx ⊕ ιb), Tendsto (fun ε : ℝ ↦ ∑ idx ∈ s, X.tikhonovMatrix ε k idx *
      Y idx) (𝓝[>] 0) (𝓝 (∑ idx ∈ s, X.pinv k idx * Y idx)) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM k)) a).mul_const (Y a)).add ih
  exact hs Finset.univ

end StandardPIELM

end Papers.arxiv_2508_15343
