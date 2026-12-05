/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Xu, "Effective approximations for
   Hartree-Fock exchange potential", arXiv:2509.00733 (v1), https://arxiv.org/abs/2509.00733v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Definitions for Approximate Fock Exchange Operators

Core operator, block-matrix, and spatial integral definitions for the generalized low-rank
approximate Fock exchange framework of Xu (`arXiv:2509.00733v1`).

## Main declarations

* `Papers.arxiv_2509_00733.densityMatrixOp`: finite-rank density operator
  `P[φ] = ∑ l, rankOne 𝕜 (φ l) (φ l)` on a Hilbert space.
* `Papers.arxiv_2509_00733.orbitAction`: vector of exact exchange actions `w_l = V_x φ_l`.
* `Papers.arxiv_2509_00733.exchangeGramMatrix`: `N_e × N_e` interaction matrix
  `M_{ij} = ⟪V_x φ_i, φ_j⟫_𝕜`.
* `Papers.arxiv_2509_00733.ansatzBlockMatrix`,
  `Papers.arxiv_2509_00733.canonicalBlockMatrix`: `2N_e × 2N_e` Hermitian block matrix `A`
  parameterized by an `N_e × N_e` matrix `A₁₁`.
* `Papers.arxiv_2509_00733.approxExchangeOp`: rank-`≤ 2N_e` approximate exchange operator
  `∑ α β, A α β • rankOne 𝕜 (u α) (u β)` for `u = Sum.elim W φ`.
* `Papers.arxiv_2509_00733.approxExchangeKernel`,
  `Papers.arxiv_2509_00733.spatialDensity`,
  `Papers.arxiv_2509_00733.spatialDensityMatrix`,
  `Papers.arxiv_2509_00733.hartreePotential`,
  `Papers.arxiv_2509_00733.fockExchangeIntegral`: three-dimensional spatial kernel and
  potential integrals.

## Source correspondence

* `Hartree-Fock-Projecct-arxiv2.tex` (`arXiv:2509.00733v1`),
  Section 2.1 and Section 2.2.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2509_00733

section HilbertDefinitions

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The finite-rank density operator `P[φ] = ∑ l, |φ_l⟩⟨φ_l|` associated with an occupied
orbital family `φ : ι → H`. -/
def densityMatrixOp [Fintype ι] (φ : ι → H) : H →L[𝕜] H :=
  ∑ l : ι, InnerProductSpace.rankOne 𝕜 (φ l) (φ l)

/-- Definitional unfolding of `densityMatrixOp`. -/
theorem densityMatrixOp_def [Fintype ι] (φ : ι → H) :
    densityMatrixOp (𝕜 := 𝕜) φ = ∑ l : ι, InnerProductSpace.rankOne 𝕜 (φ l) (φ l) := by
  rw [densityMatrixOp]

/-- Pointwise evaluation of `densityMatrixOp` on a vector `ψ : H`. -/
@[simp]
theorem densityMatrixOp_apply [Fintype ι] (φ : ι → H) (ψ : H) :
    densityMatrixOp (𝕜 := 𝕜) φ ψ = ∑ l : ι, ⟪φ l, ψ⟫_𝕜 • φ l := by
  simp [densityMatrixOp, sum_apply, InnerProductSpace.rankOne_apply]

/-- The finite-rank density operator `densityMatrixOp φ` is self-adjoint when `H` is complete. -/
theorem isSelfAdjoint_densityMatrixOp [CompleteSpace H] [Fintype ι] (φ : ι → H) :
    IsSelfAdjoint (densityMatrixOp (𝕜 := 𝕜) φ) := by
  rw [isSelfAdjoint_iff, densityMatrixOp, ContinuousLinearMap.star_eq_adjoint, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact InnerProductSpace.adjoint_rankOne (φ l) (φ l)

/-- The occupied exchange image family `w_l = V_x φ_l` for an exchange operator `V_x` and
occupied orbitals `φ : ι → H`. -/
def orbitAction (V_x : H →L[𝕜] H) (φ : ι → H) (l : ι) : H :=
  V_x (φ l)

/-- Definitional unfolding of `orbitAction`. -/
theorem orbitAction_def (V_x : H →L[𝕜] H) (φ : ι → H) :
    orbitAction V_x φ = fun l ↦ V_x (φ l) := by
  ext l
  rw [orbitAction]

/-- Pointwise evaluation of `orbitAction`. -/
@[simp]
theorem orbitAction_apply (V_x : H →L[𝕜] H) (φ : ι → H) (l : ι) :
    orbitAction V_x φ l = V_x (φ l) := by
  rw [orbitAction]

/-- The `ι × ι` exchange interaction matrix `M_{ij} = ⟪V_x φ_i, φ_j⟫_𝕜`. -/
def exchangeGramMatrix (V_x : H →L[𝕜] H) (φ : ι → H) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j ↦ ⟪V_x (φ i), φ j⟫_𝕜

/-- Definitional unfolding of `exchangeGramMatrix`. -/
theorem exchangeGramMatrix_def (V_x : H →L[𝕜] H) (φ : ι → H) :
    exchangeGramMatrix V_x φ = Matrix.of fun i j ↦ ⟪V_x (φ i), φ j⟫_𝕜 := by
  rw [exchangeGramMatrix]

/-- Entry evaluation of `exchangeGramMatrix`. -/
@[simp]
theorem exchangeGramMatrix_apply (V_x : H →L[𝕜] H) (φ : ι → H) (i j : ι) :
    exchangeGramMatrix V_x φ i j = ⟪V_x (φ i), φ j⟫_𝕜 := by
  rw [exchangeGramMatrix, Matrix.of_apply]

/-- When `V_x` is self-adjoint, the exchange Gram matrix `exchangeGramMatrix V_x φ` is
Hermitian. -/
theorem isHermitian_exchangeGramMatrix [CompleteSpace H] {V_x : H →L[𝕜] H}
    (hV : IsSelfAdjoint V_x) (φ : ι → H) :
    (exchangeGramMatrix V_x φ).IsHermitian := by
  have hadj : ContinuousLinearMap.adjoint V_x = V_x := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact isSelfAdjoint_iff.mp hV
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  simp only [exchangeGramMatrix_apply, RCLike.star_def]
  calc
    starRingEnd 𝕜 ⟪V_x (φ j), φ i⟫_𝕜 = ⟪φ i, V_x (φ j)⟫_𝕜 := inner_conj_symm _ _
    _ = ⟪φ i, ContinuousLinearMap.adjoint V_x (φ j)⟫_𝕜 := by rw [hadj]
    _ = ⟪V_x (φ i), φ j⟫_𝕜 := ContinuousLinearMap.adjoint_inner_right V_x (φ i) (φ j)

/-- The general symmetric `2 × 2` block matrix `fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂` on `ι ⊕ ι`. -/
def ansatzBlockMatrix (A₁₁ A₁₂ A₂₂ : Matrix ι ι 𝕜) : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝕜 :=
  Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂

/-- Definitional unfolding of `ansatzBlockMatrix`. -/
theorem ansatzBlockMatrix_def (A₁₁ A₁₂ A₂₂ : Matrix ι ι 𝕜) :
    ansatzBlockMatrix A₁₁ A₁₂ A₂₂ = Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂ := by
  rw [ansatzBlockMatrix]

/-- The canonical block matrix parameterized by a free `ι × ι` matrix `A₁₁` and the exchange
Gram matrix `M`, given by `A₁₂ = 1 - A₁₁ * M` and `A₂₂ = M * A₁₁ * M - M`. -/
def canonicalBlockMatrix [Fintype ι] [DecidableEq ι] (M A₁₁ : Matrix ι ι 𝕜) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) 𝕜 :=
  ansatzBlockMatrix A₁₁ (1 - A₁₁ * M) (M * A₁₁ * M - M)

/-- Definitional unfolding of `canonicalBlockMatrix`. -/
theorem canonicalBlockMatrix_def [Fintype ι] [DecidableEq ι] (M A₁₁ : Matrix ι ι 𝕜) :
    canonicalBlockMatrix M A₁₁ = ansatzBlockMatrix A₁₁ (1 - A₁₁ * M) (M * A₁₁ * M - M) := by
  rw [canonicalBlockMatrix]

/-- The rank-`≤ 2N_e` approximate Fock exchange operator
`∑ α β : ι ⊕ ι, A α β • rankOne 𝕜 (u α) (u β)` where `u = Sum.elim W φ`. -/
def approxExchangeOp [Fintype ι] (W φ : ι → H) (A : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝕜) : H →L[𝕜] H :=
  let u : ι ⊕ ι → H := Sum.elim W φ
  ∑ α : ι ⊕ ι, ∑ β : ι ⊕ ι, A α β • InnerProductSpace.rankOne 𝕜 (u α) (u β)

/-- Definitional unfolding of `approxExchangeOp`. -/
theorem approxExchangeOp_def [Fintype ι] (W φ : ι → H) (A : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝕜) :
    approxExchangeOp (𝕜 := 𝕜) W φ A =
      ∑ α : ι ⊕ ι, ∑ β : ι ⊕ ι, A α β • InnerProductSpace.rankOne 𝕜 (Sum.elim W φ α)
        (Sum.elim W φ β) := by
  rw [approxExchangeOp]

/-- Pointwise evaluation of `approxExchangeOp` on a vector `ψ : H`. -/
@[simp]
theorem approxExchangeOp_apply [Fintype ι] (W φ : ι → H) (A : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝕜)
    (ψ : H) :
    approxExchangeOp (𝕜 := 𝕜) W φ A ψ =
      ∑ α : ι ⊕ ι, ∑ β : ι ⊕ ι,
        A α β • (⟪Sum.elim W φ β, ψ⟫_𝕜 • Sum.elim W φ α) := by
  simp [approxExchangeOp, sum_apply, smul_apply, InnerProductSpace.rankOne_apply]

/-- Four-block operator expansion of `approxExchangeOp` for a `2 × 2` block matrix
`fromBlocks B₁₁ B₁₂ B₂₁ B₂₂`. -/
theorem approxExchangeOp_fromBlocks [Fintype ι] (W φ : ι → H)
    (B₁₁ B₁₂ B₂₁ B₂₂ : Matrix ι ι 𝕜) :
    approxExchangeOp (𝕜 := 𝕜) W φ (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) =
      (∑ i : ι, ∑ j : ι, B₁₁ i j • InnerProductSpace.rankOne 𝕜 (W i) (W j)) +
      (∑ i : ι, ∑ j : ι, B₁₂ i j • InnerProductSpace.rankOne 𝕜 (W i) (φ j)) +
      (∑ i : ι, ∑ j : ι, B₂₁ i j • InnerProductSpace.rankOne 𝕜 (φ i) (W j)) +
      (∑ i : ι, ∑ j : ι, B₂₂ i j • InnerProductSpace.rankOne 𝕜 (φ i) (φ j)) := by
  rw [approxExchangeOp_def]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Finset.sum_add_distrib]
  abel

end HilbertDefinitions

section SpatialDefinitions

open MeasureTheory

/-- Three-dimensional spatial position vector `r ∈ ℝ³`. -/
abbrev SpatialPoint := EuclideanSpace ℝ (Fin 3)

/-- Electron density `ρ(r) = ∑ l, ‖φ_l(r)‖²` for occupied orbitals `φ : ι → SpatialPoint → ℂ`. -/
def spatialDensity {ι : Type*} [Fintype ι] (φ : ι → SpatialPoint → ℂ) (r : SpatialPoint) : ℝ :=
  ∑ l : ι, ‖φ l r‖ ^ 2

/-- Definitional unfolding of `spatialDensity`. -/
theorem spatialDensity_def {ι : Type*} [Fintype ι] (φ : ι → SpatialPoint → ℂ)
    (r : SpatialPoint) :
    spatialDensity φ r = ∑ l : ι, ‖φ l r‖ ^ 2 := by
  rw [spatialDensity]

/-- Two-point electron density matrix `P(r, r') = ∑ l, φ_l(r) * conj (φ_l(r'))`. -/
def spatialDensityMatrix {ι : Type*} [Fintype ι] (φ : ι → SpatialPoint → ℂ)
    (r r' : SpatialPoint) : ℂ :=
  ∑ l : ι, φ l r * starRingEnd ℂ (φ l r')

/-- Definitional unfolding of `spatialDensityMatrix`. -/
theorem spatialDensityMatrix_def {ι : Type*} [Fintype ι] (φ : ι → SpatialPoint → ℂ)
    (r r' : SpatialPoint) :
    spatialDensityMatrix φ r r' = ∑ l : ι, φ l r * starRingEnd ℂ (φ l r') := by
  rw [spatialDensityMatrix]

/-- Hartree electrostatic potential `V_Har[ρ](r) = ∫ r', ρ(r') / ‖r - r'‖` over `Ω`. -/
def hartreePotential {Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Ω]
    (μ : Measure Ω) (ρ : Ω → ℝ) (r : Ω) : ℝ :=
  ∫ r', ρ r' / ‖r - r'‖ ∂μ

/-- Definitional unfolding of `hartreePotential`. -/
theorem hartreePotential_def {Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Ω]
    (μ : Measure Ω) (ρ : Ω → ℝ) (r : Ω) :
    hartreePotential μ ρ r = ∫ r', ρ r' / ‖r - r'‖ ∂μ := by
  rw [hartreePotential]

/-- Exact Fock exchange integral `(V_x[P] ψ)(r) = - ∫ r', (P(r, r') / ‖r - r'‖) * ψ(r')`. -/
def fockExchangeIntegral {Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Ω]
    (μ : Measure Ω) (P : Ω → Ω → ℂ) (ψ : Ω → ℂ) (r : Ω) : ℂ :=
  -∫ r', ((P r r' / (‖r - r'‖ : ℂ)) * ψ r') ∂μ

/-- Definitional unfolding of `fockExchangeIntegral`. -/
theorem fockExchangeIntegral_def {Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Ω]
    (μ : Measure Ω) (P : Ω → Ω → ℂ) (ψ : Ω → ℂ) (r : Ω) :
    fockExchangeIntegral μ P ψ r = -∫ r', ((P r r' / (‖r - r'‖ : ℂ)) * ψ r') ∂μ := by
  rw [fockExchangeIntegral]

/-- Spatial integral kernel `Ṽ_x(r, r') = ∑ α β, A α β * u_α(r) * conj (u_β(r'))` of the
approximate Fock exchange operator. -/
def approxExchangeKernel {Ω ι : Type*} [Fintype ι] (W φ : ι → Ω → ℂ)
    (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (r r' : Ω) : ℂ :=
  let u : ι ⊕ ι → Ω → ℂ := Sum.elim W φ
  ∑ α : ι ⊕ ι, ∑ β : ι ⊕ ι, A α β * u α r * starRingEnd ℂ (u β r')

/-- Definitional unfolding of `approxExchangeKernel`. -/
theorem approxExchangeKernel_def {Ω ι : Type*} [Fintype ι] (W φ : ι → Ω → ℂ)
    (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (r r' : Ω) :
    approxExchangeKernel W φ A r r' =
      ∑ α : ι ⊕ ι, ∑ β : ι ⊕ ι,
        A α β * Sum.elim W φ α r * starRingEnd ℂ (Sum.elim W φ β r') := by
  rw [approxExchangeKernel]

end SpatialDefinitions

end Papers.arxiv_2509_00733
