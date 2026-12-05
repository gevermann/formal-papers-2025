module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Charles, Deep Ray, Yue Yu, Joost
   Prins, Hugo Melchers, Michael R. A. Abdelmalik, Jeffrey Cochran, Assad A. Oberai, Thomas J.
   R. Hughes, Mats G. Larson, "An optimal Petrov-Galerkin framework for operator networks",
   arXiv:2503.04024, https://arxiv.org/abs/2503.04024. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Papers.arxiv_2503_04024.VariationalPG

import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Petrov–Galerkin VarMiON Architecture, Error Analysis, and Projection Scaling

This module formalizes Section 3, Section 3.1 (Training),
Section 3.2 (`\label{sec:error}`, Lemma `\ref{lem:M}`, Theorem `\ref{thm:error}`, and Remarks 3.1
and 3.2), and the algebraic operator-network comparisons of Section 4.2 (`\label{sec:net_arch}`,
lines 578–580 and 602–617) of Charles et al., *An optimal Petrov-Galerkin framework for operator
networks* (`arXiv:2503.04024v1`) under standard Lean axioms:

1. **Exact and Discretized Load Vectors and PG-VarMiON Architecture** (`\eqref{eqn:l_bups}`,
   `\eqref{eqn:l_bupsh}`, `\eqref{eqn:prop_ell}`, `\eqref{eqn:pgform_sys}`, `\eqref{eqn:NN}`,
   `\eqref{eqn:branch}`, `\eqref{eqn:varmion}`, `\eqref{eqn:beta_form}`,
   `\eqref{eqn:compact_soln}`):
   defines `exactLoadVec` and `quadLoadVec` with matrix-mixing equivariance
   (`exactLoadVec_matrixMul`, `quadLoadVec_matrixMul`), `sensorMatrix`, `pgVarmionBranch`,
   `pgVarmionEval` (with shared-domain single-network specializations `pgVarmionSingleBranch` and
   `pgVarmionSingleEval`), `approxWeightingFun`, and `pgVarmionEval_eq_inv_gramMass_quadLoadVec`.
2. **Orthonormal Trial Bases and Gram–Schmidt Orthonormalization** (Section 3, line 307;
   Section 4.4, line 951):
   proves `gramMass_eq_one_of_orthonormal` and `approxWeightingFun_one`, and constructs
   `gramSchmidtTrialBasis` transporting `InnerProductSpace.gramSchmidtNormed` back into
   `Submodule.span ℝ (Set.range Φ)` while preserving the trial subspace (hence `IsBestApprox`),
   `ι`-orthonormality, and unit Gram mass matrix `M = 1`.
3. **L-DeepONet, BNet, FNO, and Supervised Training Objectives** (`\eqref{eqn:disc_L2}`,
   `\eqref{eqn:loss}`, Remark 4.1 lines 578–580, Section 4.2 lines 602–617, `\eqref{eqn:no}`,
   `\eqref{eq:fno}`):
   defines `lDeepONetEval` and `bnetEval`, proves `bnetEval_eq_lDeepONetEval` and
   `pgVarmionEval_zero_bdry_eq_bnetEval`, defines the discrete `L`-layer neural operator
   `neuralOperatorEval` and Fourier Neural Operator layer `fnoLayer` using `ZMod.dft`, and defines
   `discreteNormSq`, `pgVarmionLoss`, and `pgVarmionSubsampledLoss`.
4. **Generalization Error Analysis** (`\label{lem:M}`, `\eqref{eqn:error}`,
   `\eqref{eqn:decomposeE}`, `\eqref{eqn:rqe}`, `\eqref{eqn:err_estimate}`):
   proves Lemma 3.1 (`norm_sq_sum_inv_gramMass`, `norm_sq_sum_inv_gramMass_of_posDef`), Rayleigh
   bounds (`inv_gramMass_rayleigh_bounds`, `pgVarmion_proj_diff_rayleigh_bounds`), the Pythagorean
   split `pgVarmion_pythagorean_error_sq` and lower bound `projError_le_pgVarmionError`, trace
   compatibility `partialBoundaryTraceL_ae_eq_approxWeightingFun`, and the end-to-end Lipschitz
   error bound `pgVarmion_generalization_error_bound` (plus Dirichlet specialization
   `pgVarmion_generalization_error_bound_dirichlet`).
5. **Finite Element Projection Rates and Domain-Length Trace Scaling** (Remarks 3.1 and 3.2,
   `\eqref{eqn:proju_l2}`, `\eqref{eqn:proju_H1}`):
   proves $O(h^4)$ $L^2$ best-approximation and $O(h^2)$ $H^1$ interpolation bounds on uniform
   $P_1$ finite element spaces (`homogP1_bestApprox_l2_sq_le`, `globalP1Interp_h1_seminorm_sq_le`)
   and explicit $O(1 / L)$ squared boundary-trace scaling on $(0, L)$
   (`trace_sq_endpoints_le_inv_length`, `inv_length_le_trace_const_sq`).

## Main declarations

* `Papers.arxiv_2503_04024.exactLoadVec`, `Papers.arxiv_2503_04024.quadLoadVec`,
  `Papers.arxiv_2503_04024.sensorMatrix`, `Papers.arxiv_2503_04024.pgVarmionBranch`,
  `Papers.arxiv_2503_04024.pgVarmionEval`, `Papers.arxiv_2503_04024.approxWeightingFun`.
* `Papers.arxiv_2503_04024.gramSchmidtTrialBasis`,
  `Papers.arxiv_2503_04024.span_gramSchmidtTrialBasis`,
  `Papers.arxiv_2503_04024.orthonormal_gramSchmidtTrialBasis`,
  `Papers.arxiv_2503_04024.gramMass_gramSchmidtTrialBasis`.
* `Papers.arxiv_2503_04024.lDeepONetEval`, `Papers.arxiv_2503_04024.bnetEval`,
  `Papers.arxiv_2503_04024.pgVarmionEval_zero_bdry_eq_bnetEval`,
  `Papers.arxiv_2503_04024.neuralOperatorEval`, `Papers.arxiv_2503_04024.fnoLayer`,
  `Papers.arxiv_2503_04024.discreteNormSq`, `Papers.arxiv_2503_04024.pgVarmionLoss`,
  `Papers.arxiv_2503_04024.pgVarmionSubsampledLoss`.
* `Papers.arxiv_2503_04024.norm_sq_sum_inv_gramMass`,
  `Papers.arxiv_2503_04024.inv_gramMass_rayleigh_bounds`,
  `Papers.arxiv_2503_04024.pgVarmion_proj_diff_rayleigh_bounds`,
  `Papers.arxiv_2503_04024.pgVarmion_pythagorean_error_sq`,
  `Papers.arxiv_2503_04024.projError_le_pgVarmionError`,
  `Papers.arxiv_2503_04024.partialBoundaryTraceL_ae_eq_approxWeightingFun`,
  `Papers.arxiv_2503_04024.pgVarmion_generalization_error_bound`,
  `Papers.arxiv_2503_04024.pgVarmion_generalization_error_bound_dirichlet`.
* `Papers.arxiv_2503_04024.homogP1_bestApprox_l2_sq_le`,
  `Papers.arxiv_2503_04024.globalP1Interp_h1_seminorm_sq_le`,
  `Papers.arxiv_2503_04024.trace_sq_endpoints_le_inv_length`,
  `Papers.arxiv_2503_04024.inv_length_le_trace_const_sq`.

## Source correspondence

From `manuscript_arxiv_v1.tex` (`arXiv:2503.04024v1`):

* `\label{sec:PGVARMION}`, `\eqref{eqn:l_bups}`–`\eqref{eqn:compact_soln}`: `exactLoadVec`,
  `exactLoadVec_matrixMul`, `quadLoadVec`, `quadLoadVec_matrixMul`, `sensorMatrix`,
  `pgVarmionBranch`, `pgVarmionBranch_eq_quadLoadVec`, `pgVarmionEval`, `pgVarmionSingleBranch`,
  `pgVarmionSingleEval`, `approxWeightingFun`, `gramMass_mulVec_pgVarmionBranch`,
  `pgVarmionEval_eq_inv_gramMass_quadLoadVec`.
* Section 3 (line 307) & Section 4.4 (line 951): `gramMass_eq_one_of_orthonormal`,
  `approxWeightingFun_one`, `gramSchmidtTrialBasis`, `span_gramSchmidtTrialBasis`,
  `orthonormal_gramSchmidtTrialBasis`, `gramMass_gramSchmidtTrialBasis`.
* Section 3.1 (`\eqref{eqn:disc_L2}`, `\eqref{eqn:loss}`), Remark 4.1 (lines 578–580), and
  Section 4.2 (lines 602–617, `\eqref{eqn:no}`, `\eqref{eq:fno}`): `lDeepONetEval`, `bnetEval`,
  `bnetEval_eq_lDeepONetEval`, `pgVarmionEval_zero_bdry_eq_bnetEval`, `neuralOperatorEval`,
  `fnoLayer`, `discreteNormSq`, `pgVarmionLoss`, `pgVarmionSubsampledLoss`.
* `\label{sec:error}`, Lemma 3.1, Theorem 3.1 (`\label{thm:error}`,
  `\eqref{eqn:error}`–`\eqref{eqn:err_estimate}`): `norm_sq_sum_inv_gramMass`,
  `norm_sq_sum_inv_gramMass_of_posDef`, `inv_gramMass_rayleigh_bounds`,
  `pgVarmion_proj_diff_rayleigh_bounds`, `pgVarmion_pythagorean_error_sq`,
  `projError_le_pgVarmionError`, `partialBoundaryTraceL_ae_eq_approxWeightingFun`,
  `pgVarmion_generalization_error_bound`, `pgVarmion_generalization_error_bound_dirichlet`.
* Remark 3.1 (`\eqref{eqn:proju_l2}`, `\eqref{eqn:proju_H1}`) and Remark 3.2 (lines 538–540):
  `homogP1_bestApprox_l2_sq_le`, `globalP1Interp_h1_seminorm_sq_le`,
  `trace_sq_left_le_inv_length`, `trace_sq_right_le_inv_length`,
  `trace_sq_endpoints_le_inv_length`, `inv_length_le_trace_const_sq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_04024

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

/-! ### Section 1: Load Vectors, PG-VarMiON Architecture, Orthonormalization, and Training Loss -/

section Architecture

variable {V H_dag X B : Type*}
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H_dag] [InnerProductSpace ℝ H_dag]

/-- Exact functional load vector `ℓ_Υ(f, η) ∈ ℝ^N` with entries
`⟪f, ι_f (Υ i)⟫_ℝ + ⟪η, ι_b (Υ i)⟫_ℝ`. -/
def exactLoadVec {N : ℕ} {Hf Hb : Type*} [NormedAddCommGroup Hf] [InnerProductSpace ℝ Hf]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    (ιf : V →L[ℝ] Hf) (ιb : V →L[ℝ] Hb) (f : Hf) (η : Hb) (Υ : Fin N → V) : Fin N → ℝ :=
  fun i ↦ ⟪f, ιf (Υ i)⟫_ℝ + ⟪η, ιb (Υ i)⟫_ℝ

/-- Definitional unfolding of `exactLoadVec`. -/
theorem exactLoadVec_def {N : ℕ} {Hf Hb : Type*} [NormedAddCommGroup Hf] [InnerProductSpace ℝ Hf]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    (ιf : V →L[ℝ] Hf) (ιb : V →L[ℝ] Hb) (f : Hf) (η : Hb) (Υ : Fin N → V) :
    exactLoadVec ιf ιb f η Υ = fun i ↦ ⟪f, ιf (Υ i)⟫_ℝ + ⟪η, ιb (Υ i)⟫_ℝ := by rfl

/-- Entrywise evaluation of `exactLoadVec`. -/
@[simp, grind =]
theorem exactLoadVec_apply {N : ℕ} {Hf Hb : Type*} [NormedAddCommGroup Hf] [InnerProductSpace ℝ Hf]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    (ιf : V →L[ℝ] Hf) (ιb : V →L[ℝ] Hb) (f : Hf) (η : Hb) (Υ : Fin N → V) (i : Fin N) :
    exactLoadVec ιf ιb f η Υ i = ⟪f, ιf (Υ i)⟫_ℝ + ⟪η, ιb (Υ i)⟫_ℝ := by rfl

/-- Matrix mixing equivariance of `exactLoadVec`: `ℓ_{B Υ}(f, η) = B *ᵥ ℓ_Υ(f, η)`. -/
theorem exactLoadVec_matrixMul {N : ℕ} {Hf Hb : Type*} [NormedAddCommGroup Hf]
    [InnerProductSpace ℝ Hf] [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    (ιf : V →L[ℝ] Hf) (ιb : V →L[ℝ] Hb) (f : Hf) (η : Hb) (Bmat : Matrix (Fin N) (Fin N) ℝ)
    (Υ : Fin N → V) :
    exactLoadVec ιf ιb f η (fun i ↦ ∑ j : Fin N, Bmat i j • Υ j) =
      Bmat *ᵥ exactLoadVec ιf ιb f η Υ := by
  ext i
  simp only [exactLoadVec_apply, map_sum, map_smul, inner_sum, real_inner_smul_right,
    Matrix.mulVec, dotProduct, Finset.sum_add_distrib, mul_add]

/-- Discretized quadrature load vector `ℓ_{Υ, h}(f, η) ∈ ℝ^N` evaluated at interior quadrature
nodes `(x_k, γ_k)` and boundary quadrature nodes `(x^b_k, γ^b_k)`. -/
def quadLoadVec {N Ns Nb : ℕ} (x : Fin Ns → X) (γ : Fin Ns → ℝ) (xb : Fin Nb → B) (γb : Fin Nb → ℝ)
    (f : X → ℝ) (η : B → ℝ) (Υ : Fin N → X → ℝ) (Υb : Fin N → B → ℝ) : Fin N → ℝ :=
  fun i ↦ (∑ k : Fin Ns, γ k * Υ i (x k) * f (x k)) + ∑ k : Fin Nb, γb k * Υb i (xb k) * η (xb k)

/-- Definitional unfolding of `quadLoadVec`. -/
theorem quadLoadVec_def {N Ns Nb : ℕ} (x : Fin Ns → X) (γ : Fin Ns → ℝ) (xb : Fin Nb → B)
    (γb : Fin Nb → ℝ) (f : X → ℝ) (η : B → ℝ) (Υ : Fin N → X → ℝ) (Υb : Fin N → B → ℝ) :
    quadLoadVec x γ xb γb f η Υ Υb = fun i ↦ (∑ k : Fin Ns, γ k * Υ i (x k) * f (x k)) +
      ∑ k : Fin Nb, γb k * Υb i (xb k) * η (xb k) := by rfl

/-- Entrywise evaluation of `quadLoadVec`. -/
@[simp, grind =]
theorem quadLoadVec_apply {N Ns Nb : ℕ} (x : Fin Ns → X) (γ : Fin Ns → ℝ) (xb : Fin Nb → B)
    (γb : Fin Nb → ℝ) (f : X → ℝ) (η : B → ℝ) (Υ : Fin N → X → ℝ) (Υb : Fin N → B → ℝ)
    (i : Fin N) :
    quadLoadVec x γ xb γb f η Υ Υb i = (∑ k : Fin Ns, γ k * Υ i (x k) * f (x k)) +
      ∑ k : Fin Nb, γb k * Υb i (xb k) * η (xb k) := by rfl

/-- Matrix mixing equivariance of `quadLoadVec`: `ℓ_{B Υ, h}(f, η) = B *ᵥ ℓ_{Υ, h}(f, η)`. -/
theorem quadLoadVec_matrixMul {N Ns Nb : ℕ} (x : Fin Ns → X) (γ : Fin Ns → ℝ) (xb : Fin Nb → B)
    (γb : Fin Nb → ℝ) (f : X → ℝ) (η : B → ℝ) (Bmat : Matrix (Fin N) (Fin N) ℝ)
    (Υ : Fin N → X → ℝ) (Υb : Fin N → B → ℝ) :
    quadLoadVec x γ xb γb f η (fun i z ↦ ∑ j : Fin N, Bmat i j * Υ j z)
        (fun i z ↦ ∑ j : Fin N, Bmat i j * Υb j z) =
      Bmat *ᵥ quadLoadVec x γ xb γb f η Υ Υb := by
  ext i
  simp only [quadLoadVec_apply, Matrix.mulVec, dotProduct, mul_add]
  have h1 : (∑ k : Fin Ns, γ k * (∑ j : Fin N, Bmat i j * Υ j (x k)) * f (x k)) =
      ∑ j : Fin N, Bmat i j * ∑ k : Fin Ns, γ k * Υ j (x k) * f (x k) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : (∑ k : Fin Nb, γb k * (∑ j : Fin N, Bmat i j * Υb j (xb k)) * η (xb k)) =
      ∑ j : Fin N, Bmat i j * ∑ k : Fin Nb, γb k * Υb j (xb k) * η (xb k) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2, ← Finset.sum_add_distrib]

/-- Sensor evaluation matrix `A_{ij} = 𝒩_i(x_j)` of shape `N × N_s`. -/
def sensorMatrix {N Ns : ℕ} (net : Fin N → X → ℝ) (x : Fin Ns → X) : Matrix (Fin N) (Fin Ns) ℝ :=
  Matrix.of fun i j ↦ net i (x j)

/-- Definitional unfolding of `sensorMatrix`. -/
theorem sensorMatrix_def {N Ns : ℕ} (net : Fin N → X → ℝ) (x : Fin Ns → X) :
    sensorMatrix net x = Matrix.of fun i j ↦ net i (x j) := by rfl

/-- Entrywise evaluation of `sensorMatrix`. -/
@[simp, grind =]
theorem sensorMatrix_apply {N Ns : ℕ} (net : Fin N → X → ℝ) (x : Fin Ns → X)
    (i : Fin N) (j : Fin Ns) :
    sensorMatrix net x i j = net i (x j) := by rfl

/-- PG-VarMiON branch output vector `β = A G F + A^b G^b N = ℓ_{𝒩, h}(f, η) ∈ ℝ^N`. -/
def pgVarmionBranch {N Ns Nb : ℕ} (net : Fin N → X → ℝ) (netB : Fin N → B → ℝ)
    (x : Fin Ns → X) (γ : Fin Ns → ℝ) (xb : Fin Nb → B) (γb : Fin Nb → ℝ)
    (f : X → ℝ) (η : B → ℝ) : Fin N → ℝ :=
  (sensorMatrix net x * Matrix.diagonal γ) *ᵥ (fun j ↦ f (x j)) +
    (sensorMatrix netB xb * Matrix.diagonal γb) *ᵥ (fun j ↦ η (xb j))

/-- Definitional unfolding of `pgVarmionBranch`. -/
theorem pgVarmionBranch_def {N Ns Nb : ℕ} (net : Fin N → X → ℝ) (netB : Fin N → B → ℝ)
    (x : Fin Ns → X) (γ : Fin Ns → ℝ) (xb : Fin Nb → B) (γb : Fin Nb → ℝ)
    (f : X → ℝ) (η : B → ℝ) :
    pgVarmionBranch net netB x γ xb γb f η =
      (sensorMatrix net x * Matrix.diagonal γ) *ᵥ (fun j ↦ f (x j)) +
        (sensorMatrix netB xb * Matrix.diagonal γb) *ᵥ (fun j ↦ η (xb j)) := by rfl

/-- The branch output `β` equals the discretized load vector `quadLoadVec` applied to `net`. -/
theorem pgVarmionBranch_eq_quadLoadVec {N Ns Nb : ℕ} (net : Fin N → X → ℝ) (netB : Fin N → B → ℝ)
    (x : Fin Ns → X) (γ : Fin Ns → ℝ) (xb : Fin Nb → B) (γb : Fin Nb → ℝ)
    (f : X → ℝ) (η : B → ℝ) :
    pgVarmionBranch net netB x γ xb γb f η = quadLoadVec x γ xb γb f η net netB := by
  ext i
  simp only [pgVarmionBranch_def, quadLoadVec_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_diagonal, sensorMatrix_apply]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- PG-VarMiON approximate solution `û = ∑ i, β_i • Φ_i ∈ span Φ`. -/
def pgVarmionEval {N Ns Nb : ℕ} (net : Fin N → X → ℝ) (netB : Fin N → B → ℝ)
    (x : Fin Ns → X) (γ : Fin Ns → ℝ) (xb : Fin Nb → B) (γb : Fin Nb → ℝ)
    (f : X → ℝ) (η : B → ℝ) (Φ : Fin N → V) : V :=
  ∑ i : Fin N, pgVarmionBranch net netB x γ xb γb f η i • Φ i

/-- Definitional unfolding of `pgVarmionEval`. -/
theorem pgVarmionEval_def {N Ns Nb : ℕ} (net : Fin N → X → ℝ) (netB : Fin N → B → ℝ)
    (x : Fin Ns → X) (γ : Fin Ns → ℝ) (xb : Fin Nb → B) (γb : Fin Nb → ℝ)
    (f : X → ℝ) (η : B → ℝ) (Φ : Fin N → V) :
    pgVarmionEval net netB x γ xb γb f η Φ =
      ∑ i : Fin N, pgVarmionBranch net netB x γ xb γb f η i • Φ i := by rfl

/-- `pgVarmionEval` always lies in the finite-dimensional trial space `span Φ`. -/
theorem pgVarmionEval_mem_span {N Ns Nb : ℕ} (net : Fin N → X → ℝ) (netB : Fin N → B → ℝ)
    (x : Fin Ns → X) (γ : Fin Ns → ℝ) (xb : Fin Nb → B) (γb : Fin Nb → ℝ)
    (f : X → ℝ) (η : B → ℝ) (Φ : Fin N → V) :
    pgVarmionEval net netB x γ xb γb f η Φ ∈ Submodule.span ℝ (Set.range Φ) := by
  rw [pgVarmionEval_def]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Single-network specialization of `pgVarmionBranch` when interior sensor nodes `x` and boundary
sensor nodes `xb` share an ambient space `X` and evaluate a single network `net`. -/
def pgVarmionSingleBranch {N Ns Nb : ℕ} (net : Fin N → X → ℝ) (x : Fin Ns → X) (γ : Fin Ns → ℝ)
    (xb : Fin Nb → X) (γb : Fin Nb → ℝ) (f η : X → ℝ) : Fin N → ℝ :=
  pgVarmionBranch net net x γ xb γb f η

/-- Definitional unfolding of `pgVarmionSingleBranch`. -/
theorem pgVarmionSingleBranch_def {N Ns Nb : ℕ} (net : Fin N → X → ℝ) (x : Fin Ns → X)
    (γ : Fin Ns → ℝ) (xb : Fin Nb → X) (γb : Fin Nb → ℝ) (f η : X → ℝ) :
    pgVarmionSingleBranch net x γ xb γb f η = pgVarmionBranch net net x γ xb γb f η := by rfl

/-- Matrix-vector form `A G F + A^b G^b N` for `pgVarmionSingleBranch`. -/
theorem pgVarmionSingleBranch_eq_mulVec {N Ns Nb : ℕ} (net : Fin N → X → ℝ) (x : Fin Ns → X)
    (γ : Fin Ns → ℝ) (xb : Fin Nb → X) (γb : Fin Nb → ℝ) (f η : X → ℝ) :
    pgVarmionSingleBranch net x γ xb γb f η =
      (sensorMatrix net x * Matrix.diagonal γ) *ᵥ (fun j ↦ f (x j)) +
        (sensorMatrix net xb * Matrix.diagonal γb) *ᵥ (fun j ↦ η (xb j)) := by rfl

/-- Single-network specialization of `pgVarmionEval` on a shared ambient space `X`. -/
def pgVarmionSingleEval {N Ns Nb : ℕ} (net : Fin N → X → ℝ) (x : Fin Ns → X) (γ : Fin Ns → ℝ)
    (xb : Fin Nb → X) (γb : Fin Nb → ℝ) (f η : X → ℝ) (Φ : Fin N → V) : V :=
  pgVarmionEval net net x γ xb γb f η Φ

/-- Definitional unfolding of `pgVarmionSingleEval`. -/
theorem pgVarmionSingleEval_def {N Ns Nb : ℕ} (net : Fin N → X → ℝ) (x : Fin Ns → X)
    (γ : Fin Ns → ℝ) (xb : Fin Nb → X) (γb : Fin Nb → ℝ) (f η : X → ℝ) (Φ : Fin N → V) :
    pgVarmionSingleEval net x γ xb γb f η Φ = pgVarmionEval net net x γ xb γb f η Φ := by rfl

/-- Membership of `pgVarmionSingleEval` in `span Φ`. -/
theorem pgVarmionSingleEval_mem_span {N Ns Nb : ℕ} (net : Fin N → X → ℝ) (x : Fin Ns → X)
    (γ : Fin Ns → ℝ) (xb : Fin Nb → X) (γb : Fin Nb → ℝ) (f η : X → ℝ) (Φ : Fin N → V) :
    pgVarmionSingleEval net x γ xb γb f η Φ ∈ Submodule.span ℝ (Set.range Φ) := by
  rw [pgVarmionSingleEval_def]
  exact pgVarmionEval_mem_span net net x γ xb γb f η Φ

/-- Reconstructed approximate weighting functions `ψ̂ = M 𝒩` obtained by transforming the network
output by the Gram mass matrix `M`. -/
def approxWeightingFun {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (net : Fin N → X → ℝ) :
    Fin N → X → ℝ :=
  fun i z ↦ ∑ j : Fin N, M i j * net j z

/-- Definitional unfolding of `approxWeightingFun`. -/
theorem approxWeightingFun_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (net : Fin N → X → ℝ) :
    approxWeightingFun M net = fun i z ↦ ∑ j : Fin N, M i j * net j z := by rfl

/-- Pointwise evaluation of `approxWeightingFun`. -/
@[simp, grind =]
theorem approxWeightingFun_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (net : Fin N → X → ℝ)
    (i : Fin N) (z : X) :
    approxWeightingFun M net i z = ∑ j : Fin N, M i j * net j z := by rfl

/-- Matrix-vector evaluation of `approxWeightingFun` at `z`: `ψ̂(z) = M *ᵥ 𝒩(z)`. -/
theorem approxWeightingFun_eq_mulVec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (net : Fin N → X → ℝ) (z : X) :
    (fun i ↦ approxWeightingFun M net i z) = M *ᵥ (fun j ↦ net j z) := by rfl

/-- Fundamental PG-VarMiON algebraic identity: `M β = ℓ_{ψ̂, h}(f, η)`. -/
theorem gramMass_mulVec_pgVarmionBranch {N Ns Nb : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (net : Fin N → X → ℝ) (netB : Fin N → B → ℝ) (x : Fin Ns → X) (γ : Fin Ns → ℝ)
    (xb : Fin Nb → B) (γb : Fin Nb → ℝ) (f : X → ℝ) (η : B → ℝ) :
    M *ᵥ pgVarmionBranch net netB x γ xb γb f η =
      quadLoadVec x γ xb γb f η (approxWeightingFun M net) (approxWeightingFun M netB) := by
  rw [pgVarmionBranch_eq_quadLoadVec, approxWeightingFun_def, approxWeightingFun_def]
  exact (quadLoadVec_matrixMul x γ xb γb f η M net netB).symm

/-- Compact representation of `pgVarmionEval` when `M = Matrix.gramMass ι.toLinearMap Φ` is
positive definite: `û = ∑ i, (M⁻¹ ℓ_{ψ̂, h}(f, η))_i • Φ_i`. -/
theorem pgVarmionEval_eq_inv_gramMass_quadLoadVec {N Ns Nb : ℕ}
    (ι : V →L[ℝ] H_dag) (Φ : Fin N → V) (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))))
    (net : Fin N → X → ℝ) (netB : Fin N → B → ℝ) (x : Fin Ns → X) (γ : Fin Ns → ℝ)
    (xb : Fin Nb → B) (γb : Fin Nb → ℝ) (f : X → ℝ) (η : B → ℝ) :
    pgVarmionEval net netB x γ xb γb f η Φ =
      ∑ i : Fin N, ((Matrix.gramMass ι.toLinearMap Φ)⁻¹ *ᵥ quadLoadVec x γ xb γb f η
        (approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net)
        (approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) netB)) i • Φ i := by
  let M := Matrix.gramMass ι.toLinearMap Φ
  have hM : M.PosDef := Matrix.posDef_gramMass hli hinj
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  have hinv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ hdet
  have hbranch : pgVarmionBranch net netB x γ xb γb f η =
      M⁻¹ *ᵥ quadLoadVec x γ xb γb f η (approxWeightingFun M net) (approxWeightingFun M netB) := by
    rw [← gramMass_mulVec_pgVarmionBranch M net netB x γ xb γb f η, Matrix.mulVec_mulVec,
      hinv_mul, Matrix.one_mulVec]
  rw [pgVarmionEval_def, hbranch]

/-! ### Orthonormal Trial Bases and Gram–Schmidt Trial-Basis Orthonormalization -/

/-- When `Φ` is `ι`-orthonormal, the Gram mass matrix `Matrix.gramMass ι.toLinearMap Φ` is `1`. -/
theorem gramMass_eq_one_of_orthonormal {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ : Fin N → V)
    (horth : Orthonormal ℝ (fun i ↦ ι (Φ i))) :
    Matrix.gramMass ι.toLinearMap Φ = 1 := by
  ext i j
  simp [Matrix.gramMass_apply, orthonormal_iff_ite.mp horth j i, Matrix.one_apply, eq_comm]

/-- For the identity Gram mass matrix `M = 1`, `approxWeightingFun 1 net = net`. -/
@[simp]
theorem approxWeightingFun_one {N : ℕ} (net : Fin N → X → ℝ) :
    approxWeightingFun (1 : Matrix (Fin N) (Fin N) ℝ) net = net := by
  ext i z
  simp [approxWeightingFun_apply, Matrix.one_apply]

/-- When `Φ` is `ι`-orthonormal,
`approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net = net`. -/
theorem approxWeightingFun_gramMass_of_orthonormal {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ : Fin N → V)
    (horth : Orthonormal ℝ (fun i ↦ ι (Φ i))) (net : Fin N → X → ℝ) :
    approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net = net := by
  rw [gramMass_eq_one_of_orthonormal ι Φ horth, approxWeightingFun_one]

/-- Each vector of `InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ ι (Φ i))` lies in the range of
`ι` restricted to `Submodule.span ℝ (Set.range Φ)`. -/
theorem gramSchmidtNormed_mem_range_domRestrict {N : ℕ} (ι : V →L[ℝ] H_dag)
    (Φ : Fin N → V) (j : Fin N) :
    InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ ι (Φ i)) j ∈
      LinearMap.range (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))) := by
  have hmem : InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ ι (Φ i)) j ∈
      Submodule.span ℝ (Set.range (fun i ↦ ι (Φ i))) := by
    rw [← InnerProductSpace.span_gramSchmidt, ← InnerProductSpace.span_gramSchmidtNormed_range]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hspan_eq : Submodule.span ℝ (Set.range (fun i ↦ ι (Φ i))) =
      Submodule.map ι.toLinearMap (Submodule.span ℝ (Set.range Φ)) := by
    rw [LinearMap.map_span]; congr 1; ext y; simp
  rw [hspan_eq, Submodule.mem_map] at hmem
  rcases hmem with ⟨w, hw, hw_eq⟩
  exact ⟨⟨w, hw⟩, hw_eq⟩

/-- **Gram–Schmidt orthonormalized trial basis** in `V`: transports
`InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ ι (Φ i))` back into `Submodule.span ℝ (Set.range Φ)`
via `(LinearEquiv.ofInjective ... hinj).symm`. -/
def gramSchmidtTrialBasis {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ : Fin N → V)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ)))) :
    Fin N → V :=
  fun j ↦ ((LinearEquiv.ofInjective
    (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))) hinj).symm
      ⟨InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ ι (Φ i)) j,
        gramSchmidtNormed_mem_range_domRestrict ι Φ j⟩ :
      Submodule.span ℝ (Set.range Φ))

/-- Definitional unfolding of `gramSchmidtTrialBasis`. -/
theorem gramSchmidtTrialBasis_def {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ : Fin N → V)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))))
    (j : Fin N) :
    gramSchmidtTrialBasis ι Φ hinj j =
      ((LinearEquiv.ofInjective
        (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))) hinj).symm
          ⟨InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ ι (Φ i)) j,
            gramSchmidtNormed_mem_range_domRestrict ι Φ j⟩ :
          Submodule.span ℝ (Set.range Φ)) := by rfl

/-- Each vector of `gramSchmidtTrialBasis ι Φ hinj` belongs to `Submodule.span ℝ (Set.range Φ)`. -/
theorem gramSchmidtTrialBasis_mem_span {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ : Fin N → V)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))))
    (j : Fin N) :
    gramSchmidtTrialBasis ι Φ hinj j ∈ Submodule.span ℝ (Set.range Φ) := by
  rw [gramSchmidtTrialBasis_def]
  exact Subtype.prop _

/-- Applying `ι` to `gramSchmidtTrialBasis ι Φ hinj` recovers
`InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ ι (Φ i))`. -/
@[simp, grind =]
theorem map_gramSchmidtTrialBasis {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ : Fin N → V)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))))
    (j : Fin N) :
    ι (gramSchmidtTrialBasis ι Φ hinj j) =
      InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ ι (Φ i)) j := by
  let f := ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))
  let e := LinearEquiv.ofInjective f hinj
  let y : LinearMap.range f :=
    ⟨InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ ι (Φ i)) j,
      gramSchmidtNormed_mem_range_domRestrict ι Φ j⟩
  exact congrArg Subtype.val (e.apply_symm_apply y)

/-- **Subspace invariance under Gram–Schmidt orthonormalization**: `gramSchmidtTrialBasis ι Φ hinj`
spans the exact same trial subspace as `Φ`. -/
theorem span_gramSchmidtTrialBasis {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ : Fin N → V)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ)))) :
    Submodule.span ℝ (Set.range (gramSchmidtTrialBasis ι Φ hinj)) =
      Submodule.span ℝ (Set.range Φ) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv ↦ ?_
  · rintro _ ⟨j, rfl⟩; exact gramSchmidtTrialBasis_mem_span ι Φ hinj j
  · have hmap_eq : Submodule.map ι.toLinearMap
          (Submodule.span ℝ (Set.range (gramSchmidtTrialBasis ι Φ hinj))) =
        Submodule.map ι.toLinearMap (Submodule.span ℝ (Set.range Φ)) := by
      have h1 : Submodule.map ι.toLinearMap
            (Submodule.span ℝ (Set.range (gramSchmidtTrialBasis ι Φ hinj))) =
          Submodule.span ℝ
            (Set.range (InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ ι (Φ i)))) := by
        rw [LinearMap.map_span]; congr 1; ext y; simp
      have h2 : Submodule.map ι.toLinearMap (Submodule.span ℝ (Set.range Φ)) =
          Submodule.span ℝ (Set.range (fun i ↦ ι (Φ i))) := by
        rw [LinearMap.map_span]; congr 1; ext y; simp
      rw [h1, h2, InnerProductSpace.span_gramSchmidtNormed_range,
        InnerProductSpace.span_gramSchmidt]
    have hmem_map : ι v ∈ Submodule.map ι.toLinearMap
        (Submodule.span ℝ (Set.range (gramSchmidtTrialBasis ι Φ hinj))) := by
      rw [hmap_eq]; exact Submodule.mem_map_of_mem hv
    rcases Submodule.mem_map.mp hmem_map with ⟨w, hw, hw_eq⟩
    have hw_span : w ∈ Submodule.span ℝ (Set.range Φ) :=
      Submodule.span_le.mpr
        (by rintro _ ⟨j, rfl⟩; exact gramSchmidtTrialBasis_mem_span ι Φ hinj j) hw
    have hsub_eq : (⟨w, hw_span⟩ : Submodule.span ℝ (Set.range Φ)) = ⟨v, hv⟩ := hinj hw_eq
    have hsub : w = v := congrArg Subtype.val hsub_eq
    exact hsub ▸ hw

/-- Invariance of `IsBestApprox` under Gram–Schmidt trial-basis orthonormalization. -/
theorem isBestApprox_gramSchmidtTrialBasis_iff {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ : Fin N → V)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))))
    (u u_bar : V) :
    IsBestApprox ι (Submodule.span ℝ (Set.range (gramSchmidtTrialBasis ι Φ hinj))) u u_bar ↔
      IsBestApprox ι (Submodule.span ℝ (Set.range Φ)) u u_bar := by
  rw [span_gramSchmidtTrialBasis]

/-- **Orthonormality of `gramSchmidtTrialBasis`**: when `Φ` is linearly independent and `ι` is
injective on `span Φ`, `fun i ↦ ι (gramSchmidtTrialBasis ι Φ hinj i)` is orthonormal in `H_dag`. -/
theorem orthonormal_gramSchmidtTrialBasis {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ : Fin N → V)
    (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ)))) :
    Orthonormal ℝ (fun i ↦ ι (gramSchmidtTrialBasis ι Φ hinj i)) := by
  have hli_map : LinearIndependent ℝ (fun i ↦ ι (Φ i)) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    have hmem : ∑ i : Fin N, c i • Φ i ∈ Submodule.span ℝ (Set.range Φ) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hzero_map : ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))
        ⟨∑ i : Fin N, c i • Φ i, hmem⟩ = 0 := by simpa [map_sum, map_smul] using hc
    exact hli c (congrArg Subtype.val (hinj (hzero_map.trans (map_zero _).symm)))
  simpa only [map_gramSchmidtTrialBasis] using
    InnerProductSpace.gramSchmidtNormed_orthonormal (𝕜 := ℝ) hli_map

/-- Linear independence of `gramSchmidtTrialBasis ι Φ hinj`. -/
theorem linearIndependent_gramSchmidtTrialBasis {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ : Fin N → V)
    (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ)))) :
    LinearIndependent ℝ (gramSchmidtTrialBasis ι Φ hinj) :=
  (orthonormal_gramSchmidtTrialBasis ι Φ hli hinj).linearIndependent.of_comp ι.toLinearMap

/-- **Unit Gram mass matrix after Gram–Schmidt orthonormalization**:
`Matrix.gramMass ι.toLinearMap (gramSchmidtTrialBasis ι Φ hinj) = 1`. -/
theorem gramMass_gramSchmidtTrialBasis {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ : Fin N → V)
    (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ)))) :
    Matrix.gramMass ι.toLinearMap (gramSchmidtTrialBasis ι Φ hinj) = 1 :=
  gramMass_eq_one_of_orthonormal ι (gramSchmidtTrialBasis ι Φ hinj)
    (orthonormal_gramSchmidtTrialBasis ι Φ hli hinj)

/-! ### L-DeepONet, BNet, and Training Loss Objectives -/

/-- Linear-branch DeepONet (`L-DeepONet`) evaluation `û = ∑ i, (B F)_i • τ_i`. -/
def lDeepONetEval {q Ns : ℕ} (Bmat : Matrix (Fin q) (Fin Ns) ℝ) (Fvec : Fin Ns → ℝ)
    (τ : Fin q → V) : V :=
  ∑ i : Fin q, (Bmat *ᵥ Fvec) i • τ i

/-- Definitional unfolding of `lDeepONetEval`. -/
theorem lDeepONetEval_def {q Ns : ℕ} (Bmat : Matrix (Fin q) (Fin Ns) ℝ) (Fvec : Fin Ns → ℝ)
    (τ : Fin q → V) :
    lDeepONetEval Bmat Fvec τ = ∑ i : Fin q, (Bmat *ᵥ Fvec) i • τ i := by rfl

/-- `BNet` operator evaluation `û = ∑ i, (B F)_i • Φ_i` with fixed trial basis `Φ`. -/
def bnetEval {N Ns : ℕ} (Bmat : Matrix (Fin N) (Fin Ns) ℝ) (x : Fin Ns → X) (f : X → ℝ)
    (Φ : Fin N → V) : V :=
  lDeepONetEval Bmat (fun j ↦ f (x j)) Φ

/-- Definitional unfolding of `bnetEval`. -/
theorem bnetEval_def {N Ns : ℕ} (Bmat : Matrix (Fin N) (Fin Ns) ℝ) (x : Fin Ns → X) (f : X → ℝ)
    (Φ : Fin N → V) :
    bnetEval Bmat x f Φ = lDeepONetEval Bmat (fun j ↦ f (x j)) Φ := by rfl

/-- `BNet` equals `L-DeepONet` with latent dimension `q = N`, sensor vector `j ↦ f (x j)`, and
fixed trunk `τ = Φ`. -/
theorem bnetEval_eq_lDeepONetEval {N Ns : ℕ} (Bmat : Matrix (Fin N) (Fin Ns) ℝ)
    (x : Fin Ns → X) (f : X → ℝ) (Φ : Fin N → V) :
    bnetEval Bmat x f Φ = ∑ i : Fin N, (Bmat *ᵥ (fun j ↦ f (x j))) i • Φ i := by rfl

/-- For homogeneous boundary conditions (`η = 0`), `pgVarmionEval` specializes algebraically to
`bnetEval` with factored branch matrix `Bmat = sensorMatrix net x * Matrix.diagonal γ`. -/
theorem pgVarmionEval_zero_bdry_eq_bnetEval {N Ns Nb : ℕ}
    (net : Fin N → X → ℝ) (netB : Fin N → B → ℝ) (x : Fin Ns → X) (γ : Fin Ns → ℝ)
    (xb : Fin Nb → B) (γb : Fin Nb → ℝ) (f : X → ℝ) (Φ : Fin N → V) :
    pgVarmionEval net netB x γ xb γb f 0 Φ =
      bnetEval (sensorMatrix net x * Matrix.diagonal γ) x f Φ := by
  rw [pgVarmionEval_def, pgVarmionBranch_def, bnetEval_eq_lDeepONetEval]
  have hzero : (fun j : Fin Nb ↦ (0 : B → ℝ) (xb j)) = 0 := rfl
  rw [hzero, Matrix.mulVec_zero, add_zero]

/-- `L`-layer Neural Operator (`NO`) evaluation `Q ∘ J_L ∘ ⋯ ∘ J_1 ∘ P` (`\eqref{eqn:no}`). -/
def neuralOperatorEval {α β γ : Type*} (P : α → β) (layers : List (β → β)) (Q : β → γ)
    (f : α) : γ :=
  Q (layers.foldl (fun acc J ↦ J acc) (P f))

/-- Definitional unfolding of `neuralOperatorEval`. -/
theorem neuralOperatorEval_def {α β γ : Type*} (P : α → β) (layers : List (β → β))
    (Q : β → γ) (f : α) :
    neuralOperatorEval P layers Q f = Q (layers.foldl (fun acc J ↦ J acc) (P f)) := by rfl

/-- Evaluating a zero-layer Neural Operator reduces to `Q (P f)`. -/
@[simp]
theorem neuralOperatorEval_nil {α β γ : Type*} (P : α → β) (Q : β → γ) (f : α) :
    neuralOperatorEval P [] Q f = Q (P f) := by rfl

/-- Peeling off the first Neural Operator layer `J₁` shifts the lifting map to `J₁ ∘ P`. -/
theorem neuralOperatorEval_cons {α β γ : Type*} (P : α → β) (J₁ : β → β)
    (layers : List (β → β)) (Q : β → γ) (f : α) :
    neuralOperatorEval P (J₁ :: layers) Q f =
      neuralOperatorEval (fun a ↦ J₁ (P a)) layers Q f := by rfl

/-- Single Fourier Neural Operator (`FNO`) layer `\mathcal{J}^l` on a discrete periodic mesh
`ZMod M` (`M ≠ 0`) with `dh` hidden channels (`\eqref{eq:fno}`), applying activation `σ` to the sum
of the local affine transform `W *ᵥ h x + b` and the componentwise inverse DFT of the
frequency-domain tensor-kernel product. -/
def fnoLayer {M dh : ℕ} [NeZero M] (σ : ℝ → ℝ) (W : Matrix (Fin dh) (Fin dh) ℝ)
    (b : Fin dh → ℝ) (k : ZMod M → Matrix (Fin dh) (Fin dh) ℝ)
    (h : ZMod M → Fin dh → ℝ) (x : ZMod M) (i : Fin dh) : ℝ :=
  σ ((W *ᵥ h x + b) i +
    (ZMod.dft.symm (fun ξ : ZMod M ↦
      ∑ j : Fin dh,
        ZMod.dft (fun y : ZMod M ↦ (k y i j : ℂ)) ξ *
          ZMod.dft (fun y : ZMod M ↦ (h y j : ℂ)) ξ) x).re)

/-- Definitional unfolding of `fnoLayer`. -/
theorem fnoLayer_def {M dh : ℕ} [NeZero M] (σ : ℝ → ℝ) (W : Matrix (Fin dh) (Fin dh) ℝ)
    (b : Fin dh → ℝ) (k : ZMod M → Matrix (Fin dh) (Fin dh) ℝ) :
    fnoLayer σ W b k = fun h x i ↦ σ ((W *ᵥ h x + b) i + (ZMod.dft.symm (fun ξ : ZMod M ↦
      ∑ j : Fin dh, ZMod.dft (fun y : ZMod M ↦ (k y i j : ℂ)) ξ *
        ZMod.dft (fun y : ZMod M ↦ (h y j : ℂ)) ξ) x).re) := by rfl

/-- Pointwise evaluation of `fnoLayer`. -/
@[simp, grind =]
theorem fnoLayer_apply {M dh : ℕ} [NeZero M] (σ : ℝ → ℝ) (W : Matrix (Fin dh) (Fin dh) ℝ)
    (b : Fin dh → ℝ) (k : ZMod M → Matrix (Fin dh) (Fin dh) ℝ) (h : ZMod M → Fin dh → ℝ)
    (x : ZMod M) (i : Fin dh) :
    fnoLayer σ W b k h x i = σ ((W *ᵥ h x + b) i + (ZMod.dft.symm (fun ξ : ZMod M ↦
      ∑ j : Fin dh, ZMod.dft (fun y : ZMod M ↦ (k y i j : ℂ)) ξ *
        ZMod.dft (fun y : ZMod M ↦ (h y j : ℂ)) ξ) x).re) := by rfl

/-- When the nonlocal integral kernel `k` vanishes, `fnoLayer` reduces to the pointwise local
affine layer `σ ((W *ᵥ h x + b) i)`. -/
theorem fnoLayer_zero_kernel {M dh : ℕ} [NeZero M] (σ : ℝ → ℝ) (W : Matrix (Fin dh) (Fin dh) ℝ)
    (b : Fin dh → ℝ) (h : ZMod M → Fin dh → ℝ) (x : ZMod M) (i : Fin dh) :
    fnoLayer σ W b 0 h x i = σ ((W *ᵥ h x + b) i) := by
  have hdft0 : ZMod.dft (fun _ : ZMod M ↦ (0 : ℂ)) = 0 := map_zero ZMod.dft
  have hdft_symm0 : ZMod.dft.symm (fun _ : ZMod M ↦ (0 : ℂ)) = 0 := map_zero ZMod.dft.symm
  simp [fnoLayer_apply, hdft0, hdft_symm0]

/-- For a discrete Dirac spatial kernel `y ↦ if y = 0 then K else 0`, the Fourier convolution
term in `fnoLayer` equals `(K *ᵥ h x) i`, collapsing the layer to `σ (((W + K) *ᵥ h x + b) i)`. -/
theorem fnoLayer_dirac_kernel {M dh : ℕ} [NeZero M] (σ : ℝ → ℝ)
    (W K : Matrix (Fin dh) (Fin dh) ℝ) (b : Fin dh → ℝ) (h : ZMod M → Fin dh → ℝ)
    (x : ZMod M) (i : Fin dh) :
    fnoLayer σ W b (fun y ↦ if y = 0 then K else 0) h x i = σ (((W + K) *ᵥ h x + b) i) := by
  have hdft_dirac : ∀ j : Fin dh, ∀ ξ : ZMod M,
      ZMod.dft (fun y : ZMod M ↦ ((if y = 0 then K else 0) i j : ℂ)) ξ = (K i j : ℂ) := by
    intro j ξ; rw [ZMod.dft_apply]
    have hterm : ∀ y : ZMod M, ZMod.stdAddChar (-(y * ξ)) •
        ((if y = 0 then K else 0) i j : ℂ) = if y = 0 then (K i j : ℂ) else 0 := fun y ↦ by
      split_ifs with hy <;> simp [hy]
    simp_rw [hterm]; simp
  have hfreq : (fun ξ : ZMod M ↦ ∑ j : Fin dh,
        ZMod.dft (fun y : ZMod M ↦ ((if y = 0 then K else 0) i j : ℂ)) ξ *
          ZMod.dft (fun y : ZMod M ↦ (h y j : ℂ)) ξ) =
      ∑ j : Fin dh, (K i j : ℂ) • ZMod.dft (fun y : ZMod M ↦ (h y j : ℂ)) := by
    ext ξ; simp [hdft_dirac]
  rw [fnoLayer_apply, hfreq, map_sum]
  simp only [map_smul, LinearEquiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  have hmat : ((W + K) *ᵥ h x + b) i = (W *ᵥ h x + b) i + ∑ j : Fin dh, K i j * h x j := by
    simp only [Pi.add_apply, Matrix.add_mulVec, Matrix.mulVec, dotProduct]; ring
  rw [hmat]

/-- Discrete quadrature optimal norm squared `‖u‖²_{†, h} = ∑ l, γ̂_l (u x̂_l)²`. -/
def discreteNormSq {No : ℕ} (xh : Fin No → X) (γh : Fin No → ℝ) (u : X → ℝ) : ℝ :=
  ∑ l : Fin No, γh l * (u (xh l)) ^ 2

/-- Definitional unfolding of `discreteNormSq`. -/
theorem discreteNormSq_def {No : ℕ} (xh : Fin No → X) (γh : Fin No → ℝ) (u : X → ℝ) :
    discreteNormSq xh γh u = ∑ l : Fin No, γh l * (u (xh l)) ^ 2 := by rfl

/-- Nonnegativity of `discreteNormSq` when all quadrature weights `γh l` are nonnegative. -/
theorem discreteNormSq_nonneg {No : ℕ} (xh : Fin No → X) {γh : Fin No → ℝ}
    (hγ : ∀ l : Fin No, 0 ≤ γh l) (u : X → ℝ) :
    0 ≤ discreteNormSq xh γh u := by
  rw [discreteNormSq_def]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hγ l) (sq_nonneg _)

/-- Empirical PG-VarMiON training objective
`Π_h(θ) = (1 / N_f) ∑ j, ‖u^{(j)} - û^{(j)}‖²_{†, h}`. -/
def pgVarmionLoss {Nf No : ℕ} (xh : Fin No → X) (γh : Fin No → ℝ) (uRef uHat : Fin Nf → X → ℝ) :
    ℝ :=
  (∑ j : Fin Nf, discreteNormSq xh γh (fun z ↦ uRef j z - uHat j z)) / (Nf : ℝ)

/-- Definitional unfolding of `pgVarmionLoss`. -/
theorem pgVarmionLoss_def {Nf No : ℕ} (xh : Fin No → X) (γh : Fin No → ℝ)
    (uRef uHat : Fin Nf → X → ℝ) :
    pgVarmionLoss xh γh uRef uHat =
      (∑ j : Fin Nf, discreteNormSq xh γh (fun z ↦ uRef j z - uHat j z)) / (Nf : ℝ) := by rfl

/-- Nonnegativity of `pgVarmionLoss` for nonnegative output quadrature weights. -/
theorem pgVarmionLoss_nonneg {Nf No : ℕ} (xh : Fin No → X) {γh : Fin No → ℝ}
    (hγ : ∀ l : Fin No, 0 ≤ γh l) (uRef uHat : Fin Nf → X → ℝ) :
    0 ≤ pgVarmionLoss xh γh uRef uHat := by
  rw [pgVarmionLoss_def]
  exact div_nonneg (Finset.sum_nonneg fun j _ ↦ discreteNormSq_nonneg xh hγ _) (Nat.cast_nonneg Nf)

/-- Subsampled PG-VarMiON training loss evaluating `Nr` selected output nodes
`sel j : Fin Nr → Fin No` per training sample `j : Fin Nf`. -/
def pgVarmionSubsampledLoss {Nf No Nr : ℕ} (xh : Fin No → X) (γr : Fin Nr → ℝ)
    (sel : Fin Nf → Fin Nr → Fin No) (uRef uHat : Fin Nf → X → ℝ) : ℝ :=
  (∑ j : Fin Nf, discreteNormSq (xh ∘ sel j) γr (fun z ↦ uRef j z - uHat j z)) / (Nf : ℝ)

/-- Definitional unfolding of `pgVarmionSubsampledLoss`. -/
theorem pgVarmionSubsampledLoss_def {Nf No Nr : ℕ} (xh : Fin No → X) (γr : Fin Nr → ℝ)
    (sel : Fin Nf → Fin Nr → Fin No) (uRef uHat : Fin Nf → X → ℝ) :
    pgVarmionSubsampledLoss xh γr sel uRef uHat =
      (∑ j : Fin Nf, discreteNormSq (xh ∘ sel j) γr (fun z ↦ uRef j z - uHat j z)) /
        (Nf : ℝ) := by rfl

/-- Selecting all `No` output nodes (`sel j = id`) recovers `pgVarmionLoss`. -/
@[simp]
theorem pgVarmionSubsampledLoss_id {Nf No : ℕ} (xh : Fin No → X) (γh : Fin No → ℝ)
    (uRef uHat : Fin Nf → X → ℝ) :
    pgVarmionSubsampledLoss xh γh (fun _ ↦ id) uRef uHat = pgVarmionLoss xh γh uRef uHat := by rfl

/-- Nonnegativity of `pgVarmionSubsampledLoss` for nonnegative subsampled quadrature weights. -/
theorem pgVarmionSubsampledLoss_nonneg {Nf No Nr : ℕ} (xh : Fin No → X) {γr : Fin Nr → ℝ}
    (hγ : ∀ r : Fin Nr, 0 ≤ γr r) (sel : Fin Nf → Fin Nr → Fin No)
    (uRef uHat : Fin Nf → X → ℝ) :
    0 ≤ pgVarmionSubsampledLoss xh γr sel uRef uHat := by
  rw [pgVarmionSubsampledLoss_def]
  exact div_nonneg (Finset.sum_nonneg fun j _ ↦ discreteNormSq_nonneg _ hγ _) (Nat.cast_nonneg Nf)

end Architecture

/-! ### Section 2: Gram Mass Norm Identity, Rayleigh Quotient Bounds, and Error Estimate -/

section ErrorAnalysis

section MassMatrixNorm

variable {V H_dag : Type*}
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H_dag] [InnerProductSpace ℝ H_dag]

/-- Smallest eigenvalue `λ_min` of the positive definite Gram mass matrix
`Matrix.gramMass ι.toLinearMap Φ`. -/
def gramMassMinEigenvalue {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ : Fin N → V) (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ)))) : ℝ :=
  (Matrix.posDef_gramMass hli hinj).isHermitian.isSymm.minEigenvalue

/-- Definitional unfolding of `gramMassMinEigenvalue`. -/
theorem gramMassMinEigenvalue_def {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ : Fin N → V)
    (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ)))) :
    gramMassMinEigenvalue ι Φ hli hinj =
      (Matrix.posDef_gramMass hli hinj).isHermitian.isSymm.minEigenvalue := by rfl

/-- Largest eigenvalue `λ_max` of the positive definite Gram mass matrix
`Matrix.gramMass ι.toLinearMap Φ`. -/
def gramMassMaxEigenvalue {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ : Fin N → V) (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ)))) : ℝ :=
  (Matrix.posDef_gramMass hli hinj).isHermitian.isSymm.maxEigenvalue

/-- Definitional unfolding of `gramMassMaxEigenvalue`. -/
theorem gramMassMaxEigenvalue_def {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ : Fin N → V)
    (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ)))) :
    gramMassMaxEigenvalue ι Φ hli hinj =
      (Matrix.posDef_gramMass hli hinj).isHermitian.isSymm.maxEigenvalue := by rfl

/-- Strict positivity of `gramMassMinEigenvalue` when `N > 0`. -/
theorem gramMassMinEigenvalue_pos {N : ℕ} [NeZero N] (ι : V →L[ℝ] H_dag) (Φ : Fin N → V)
    (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ)))) :
    0 < gramMassMinEigenvalue ι Φ hli hinj :=
  (Matrix.posDef_gramMass hli hinj).isSymm_minEigenvalue_pos

/-- For any `v ∈ ℝ^N`, if `M = Matrix.gramMass ι.toLinearMap Φ` is nonsingular (`IsUnit M.det`),
then `‖ι (∑ i, (M⁻¹ *ᵥ v) i • Φ i)‖ ^ 2 = v ⬝ᵥ (M⁻¹ *ᵥ v)`. -/
theorem norm_sq_sum_inv_gramMass {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ : Fin N → V)
    (hdet : IsUnit (Matrix.gramMass ι.toLinearMap Φ).det) (v : Fin N → ℝ) :
    ‖ι (∑ i : Fin N, ((Matrix.gramMass ι.toLinearMap Φ)⁻¹ *ᵥ v) i • Φ i)‖ ^ 2 =
      dotProduct v ((Matrix.gramMass ι.toLinearMap Φ)⁻¹ *ᵥ v) := by
  let M := Matrix.gramMass ι.toLinearMap Φ
  have hM_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hquad : ‖ι (∑ i : Fin N, (M⁻¹ *ᵥ v) i • Φ i)‖ ^ 2 =
      dotProduct (M⁻¹ *ᵥ v) (M *ᵥ (M⁻¹ *ᵥ v)) :=
    (Matrix.dotProduct_mulVec_gramMass_self ι.toLinearMap Φ (M⁻¹ *ᵥ v)).symm
  rw [hquad, Matrix.mulVec_mulVec, hM_inv, Matrix.one_mulVec, dotProduct_comm]

/-- Variant of `norm_sq_sum_inv_gramMass` assuming linear independence of `Φ` and injectivity of
`ι` on `span Φ`. -/
theorem norm_sq_sum_inv_gramMass_of_posDef {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ : Fin N → V)
    (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))))
    (v : Fin N → ℝ) :
    ‖ι (∑ i : Fin N, ((Matrix.gramMass ι.toLinearMap Φ)⁻¹ *ᵥ v) i • Φ i)‖ ^ 2 =
      dotProduct v ((Matrix.gramMass ι.toLinearMap Φ)⁻¹ *ᵥ v) :=
  norm_sq_sum_inv_gramMass ι Φ
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.posDef_gramMass hli hinj).isUnit) v

/-- **Inverse mass-matrix Rayleigh quotient bounds**: for symmetric positive definite `M` (`N > 0`),
`0 < λ_min ≤ λ_max` and `(v ⬝ᵥ v) / λ_max ≤ v ⬝ᵥ (M⁻¹ *ᵥ v) ≤ (v ⬝ᵥ v) / λ_min`. -/
theorem inv_gramMass_rayleigh_bounds {N : ℕ} [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.PosDef) (v : Fin N → ℝ) :
    0 < hM.isHermitian.isSymm.minEigenvalue ∧
      hM.isHermitian.isSymm.minEigenvalue ≤ hM.isHermitian.isSymm.maxEigenvalue ∧
      dotProduct v v / hM.isHermitian.isSymm.maxEigenvalue ≤ dotProduct v (M⁻¹ *ᵥ v) ∧
      dotProduct v (M⁻¹ *ᵥ v) ≤ dotProduct v v / hM.isHermitian.isSymm.minEigenvalue := by
  have hMinv_symm : M⁻¹.IsSymm := hM.inv.isHermitian.isSymm
  have hlo : dotProduct v v / hM.isHermitian.isSymm.maxEigenvalue ≤ dotProduct v (M⁻¹ *ᵥ v) := by
    have h1 := hMinv_symm.minEigenvalue_mul_dotProduct_le v
    rwa [Matrix.PosDef.minEigenvalue_inv hM, inv_mul_eq_div] at h1
  have hhi : dotProduct v (M⁻¹ *ᵥ v) ≤ dotProduct v v / hM.isHermitian.isSymm.minEigenvalue := by
    have h1 := hMinv_symm.dotProduct_mulVec_le_maxEigenvalue_mul v
    rwa [Matrix.PosDef.maxEigenvalue_inv hM, inv_mul_eq_div] at h1
  exact ⟨hM.isSymm_minEigenvalue_pos, hM.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue,
    hlo, hhi⟩

/-- **Rayleigh quotient sandwich for `ℰ_Ψ² = ‖ι (u_bar - u_hat)‖ ^ 2`**: for any two load vectors
`v₁, v₂ : Fin N → ℝ` (`N > 0`), the trial-space reconstructions
`u_bar = ∑ i, (M⁻¹ *ᵥ v₁) i • Φ i` and `u_hat = ∑ i, (M⁻¹ *ᵥ v₂) i • Φ i` satisfy
`‖WithLp.toLp 2 (v₁ - v₂)‖ ^ 2 / λ_max ≤ ‖ι (u_bar - u_hat)‖ ^ 2 ≤
‖WithLp.toLp 2 (v₁ - v₂)‖ ^ 2 / λ_min`. -/
theorem pgVarmion_proj_diff_rayleigh_bounds {N : ℕ} [NeZero N]
    (ι : V →L[ℝ] H_dag) (Φ : Fin N → V) (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))))
    {u_bar u_hat : V} (v₁ v₂ : Fin N → ℝ)
    (hu_bar : u_bar = ∑ i : Fin N, ((Matrix.gramMass ι.toLinearMap Φ)⁻¹ *ᵥ v₁) i • Φ i)
    (hu_hat : u_hat = ∑ i : Fin N, ((Matrix.gramMass ι.toLinearMap Φ)⁻¹ *ᵥ v₂) i • Φ i) :
    ‖WithLp.toLp 2 (v₁ - v₂)‖ ^ 2 / gramMassMaxEigenvalue ι Φ hli hinj ≤
        ‖ι (u_bar - u_hat)‖ ^ 2 ∧
      ‖ι (u_bar - u_hat)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (v₁ - v₂)‖ ^ 2 / gramMassMinEigenvalue ι Φ hli hinj := by
  let M := Matrix.gramMass ι.toLinearMap Φ
  have hdiff : u_bar - u_hat = ∑ i : Fin N, (M⁻¹ *ᵥ (v₁ - v₂)) i • Φ i := by
    rw [hu_bar, hu_hat, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_sub, Pi.sub_apply, sub_smul]
  have hnorm_sq : ‖ι (u_bar - u_hat)‖ ^ 2 = dotProduct (v₁ - v₂) (M⁻¹ *ᵥ (v₁ - v₂)) := by
    rw [hdiff]; exact norm_sq_sum_inv_gramMass_of_posDef ι Φ hli hinj (v₁ - v₂)
  have hdot_eq : dotProduct (v₁ - v₂) (v₁ - v₂) = ‖WithLp.toLp 2 (v₁ - v₂)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  have hray := inv_gramMass_rayleigh_bounds (Matrix.posDef_gramMass hli hinj) (v₁ - v₂)
  rw [hnorm_sq, ← hdot_eq, gramMassMaxEigenvalue_def, gramMassMinEigenvalue_def]
  exact ⟨hray.2.2.1, hray.2.2.2⟩

end MassMatrixNorm

section GeneralizationError

variable {V H_dag : Type*}
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H_dag] [InnerProductSpace ℝ H_dag]

/-- **Pythagorean error decomposition**: if `u_bar` satisfies
`IsOrthogonalCondition ι V_bar u u_bar` and `u_hat ∈ V_bar`, then
`‖ι (u - u_hat)‖ ^ 2 = ‖ι (u - u_bar)‖ ^ 2 + ‖ι (u_bar - u_hat)‖ ^ 2`. -/
theorem pgVarmion_pythagorean_error_sq (ι : V →L[ℝ] H_dag) (V_bar : Submodule ℝ V)
    {u u_bar u_hat : V} (horth : IsOrthogonalCondition ι V_bar u u_bar) (hu_hat : u_hat ∈ V_bar) :
    ‖ι (u - u_hat)‖ ^ 2 = ‖ι (u - u_bar)‖ ^ 2 + ‖ι (u_bar - u_hat)‖ ^ 2 := by
  obtain ⟨hu_bar, horth_eq⟩ := (isOrthogonalCondition_iff ι V_bar u u_bar).mp horth
  have hsum : ι (u - u_hat) = ι (u - u_bar) + ι (u_bar - u_hat) := by
    rw [← map_add]; congr 1; abel
  rw [hsum, norm_add_sq_real, horth_eq (u_bar - u_hat) (V_bar.sub_mem hu_bar hu_hat),
    mul_zero, add_zero]

/-- **Irreducible trial-projection lower bound**: for any `u_hat ∈ V_bar`,
`‖ι (u - u_bar)‖ ≤ ‖ι (u - u_hat)‖`. -/
theorem projError_le_pgVarmionError (ι : V →L[ℝ] H_dag) (V_bar : Submodule ℝ V)
    {u u_bar u_hat : V} (horth : IsOrthogonalCondition ι V_bar u u_bar) (hu_hat : u_hat ∈ V_bar) :
    ‖ι (u - u_bar)‖ ≤ ‖ι (u - u_hat)‖ := by
  have hpyth := pgVarmion_pythagorean_error_sq ι V_bar horth hu_hat
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖ι (u_bar - u_hat)‖]) (norm_nonneg _)

private lemma norm_toLp_le_sum_abs {N : ℕ} (v : Fin N → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ ∑ i : Fin N, |v i| := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ (∑ i : Fin N, |v i|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin N, (WithLp.toLp 2 v i) ^ 2
        = ∑ i : Fin N, |v i| ^ 2 := Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs]
      _ ≤ (∑ i : Fin N, |v i|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (v i)
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i))

private lemma abs_sum_inv_gramMass_sub_le {N : ℕ} [NeZero N]
    {ι : V →L[ℝ] H_dag} {Φ : Fin N → V} (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))))
    (v₁ v₂ : Fin N → ℝ) :
    ‖ι (∑ i : Fin N, ((Matrix.gramMass ι.toLinearMap Φ)⁻¹ *ᵥ v₁) i • Φ i -
        ∑ i : Fin N, ((Matrix.gramMass ι.toLinearMap Φ)⁻¹ *ᵥ v₂) i • Φ i)‖ ≤
      (∑ i : Fin N, |v₁ i - v₂ i|) / Real.sqrt (gramMassMinEigenvalue ι Φ hli hinj) := by
  have hmin_pos := gramMassMinEigenvalue_pos ι Φ hli hinj
  have hray := (pgVarmion_proj_diff_rayleigh_bounds ι Φ hli hinj v₁ v₂ rfl rfl).2
  have hsqrt_le :
      ‖ι (∑ i : Fin N, ((Matrix.gramMass ι.toLinearMap Φ)⁻¹ *ᵥ v₁) i • Φ i -
          ∑ i : Fin N, ((Matrix.gramMass ι.toLinearMap Φ)⁻¹ *ᵥ v₂) i • Φ i)‖ ≤
        ‖WithLp.toLp 2 (v₁ - v₂)‖ / Real.sqrt (gramMassMinEigenvalue ι Φ hli hinj) := by
    refine le_of_sq_le_sq ?_ (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    rwa [div_pow, Real.sq_sqrt hmin_pos.le]
  refine hsqrt_le.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  simpa only [Pi.sub_apply] using norm_toLp_le_sum_abs (v₁ - v₂)

/-- Abstract functional-analytic PG-VarMiON error estimate free of domain geometry, isolating the
algebraic, spectral, and Cauchy–Schwarz steps for fast elaboration. -/
private lemma pgVarmion_error_abstract {N Ns Nb : ℕ} [NeZero N]
    {W Hf Hb X : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Hf] [InnerProductSpace ℝ Hf]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (j : V → W) (ι : V →L[ℝ] H_dag)
    (ιf : W →L[ℝ] Hf) (γb_op : W →L[ℝ] Hb) (ℓ : StrongDual ℝ V)
    {f : Hf} {η : Hb}
    (hℓ : ∀ v : V, ℓ v = ⟪f, ιf (j v)⟫_ℝ + ⟪η, γb_op (j v)⟫_ℝ)
    (fEval ηEval : X → ℝ) (Φ Ψ : Fin N → V)
    (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))))
    (hadj : ∀ (i : Fin N) (w : V), a w (Ψ i) = ⟪ι w, ι (Φ i)⟫_ℝ)
    {u : V} (hu : IsWeakSolution a ℓ u)
    (net : Fin N → X → ℝ) (Ψhat : Fin N → W)
    (x : Fin Ns → X) (γ : Fin Ns → ℝ) (xb : Fin Nb → X) (γb : Fin Nb → ℝ)
    {C_Ω : ℝ} (htr : ∀ i : Fin N, ‖γb_op (j (Ψ i) - Ψhat i)‖ ≤ C_Ω * ‖j (Ψ i) - Ψhat i‖)
    {E_dom E_bdry : Fin N → ℝ}
    (hq_dom : ∀ i : Fin N,
      |(∑ k : Fin Ns,
          γ k * approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i (x k) * fEval (x k)) -
        ⟪f, ιf (Ψhat i)⟫_ℝ| ≤ E_dom i)
    (hq_bdry : ∀ i : Fin N,
      |(∑ k : Fin Nb,
          γb k * approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i (xb k) *
            ηEval (xb k)) -
        ⟪η, γb_op (Ψhat i)⟫_ℝ| ≤ E_bdry i) :
    IsBestApprox ι (Submodule.span ℝ (Set.range Φ)) u (pgSolution ι Φ Ψ ℓ) ∧
      ‖ι (u - pgVarmionEval net net x γ xb γb fEval ηEval Φ)‖ ≤
        ‖ι (u - pgSolution ι Φ Ψ ℓ)‖ +
          (1 / Real.sqrt (gramMassMinEigenvalue ι Φ hli hinj)) *
            (‖f‖ * ∑ i : Fin N, ‖ιf (j (Ψ i) - Ψhat i)‖ +
              C_Ω * ‖η‖ * ∑ i : Fin N, ‖j (Ψ i) - Ψhat i‖ +
              (∑ i : Fin N, E_dom i) + (∑ i : Fin N, E_bdry i)) := by
  obtain ⟨horth, hbest⟩ := pgSolution_isBestApprox a ι ℓ Φ Ψ hu hli hinj hadj
  refine ⟨hbest, ?_⟩
  let v₁ : Fin N → ℝ := fun i ↦ ℓ (Ψ i)
  let v₂ : Fin N → ℝ :=
    quadLoadVec x γ xb γb fEval ηEval
      (approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net)
      (approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net)
  have hu_bar_eq : pgSolution ι Φ Ψ ℓ =
      ∑ i : Fin N, ((Matrix.gramMass ι.toLinearMap Φ)⁻¹ *ᵥ v₁) i • Φ i := by
    rw [pgSolution_def, pgSolutionCoeff_def]
  have hu_hat_eq : pgVarmionEval net net x γ xb γb fEval ηEval Φ =
      ∑ i : Fin N, ((Matrix.gramMass ι.toLinearMap Φ)⁻¹ *ᵥ v₂) i • Φ i :=
    pgVarmionEval_eq_inv_gramMass_quadLoadVec ι Φ hli hinj net net x γ xb γb fEval ηEval
  have hpyth := pgVarmion_pythagorean_error_sq ι (Submodule.span ℝ (Set.range Φ)) horth
    (pgVarmionEval_mem_span net net x γ xb γb fEval ηEval Φ)
  have h_ep_le :
      ‖ι (pgSolution ι Φ Ψ ℓ - pgVarmionEval net net x γ xb γb fEval ηEval Φ)‖ ≤
        (∑ i : Fin N, |v₁ i - v₂ i|) / Real.sqrt (gramMassMinEigenvalue ι Φ hli hinj) := by
    rw [hu_bar_eq, hu_hat_eq]; exact abs_sum_inv_gramMass_sub_le hli hinj v₁ v₂
  have hcomp : ∀ i : Fin N, |v₁ i - v₂ i| ≤
      ‖f‖ * ‖ιf (j (Ψ i) - Ψhat i)‖ + C_Ω * ‖η‖ * ‖j (Ψ i) - Ψhat i‖ + E_dom i + E_bdry i := by
    intro i
    have hv₁_eq : v₁ i = ⟪f, ιf (j (Ψ i))⟫_ℝ + ⟪η, γb_op (j (Ψ i))⟫_ℝ := hℓ (Ψ i)
    have hv₂_eq : v₂ i =
        (∑ k : Fin Ns,
          γ k * approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i (x k) * fEval (x k)) +
        ∑ k : Fin Nb,
          γb k * approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i (xb k) *
            ηEval (xb k) := quadLoadVec_apply _ _ _ _ _ _ _ _ i
    have hsplit : v₁ i - v₂ i =
        (⟪f, ιf (j (Ψ i) - Ψhat i)⟫_ℝ + ⟪η, γb_op (j (Ψ i) - Ψhat i)⟫_ℝ) -
          ((∑ k : Fin Ns,
              γ k * approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i (x k) *
                fEval (x k)) - ⟪f, ιf (Ψhat i)⟫_ℝ) -
          ((∑ k : Fin Nb,
              γb k * approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i (xb k) *
                ηEval (xb k)) - ⟪η, γb_op (Ψhat i)⟫_ℝ) := by
      rw [hv₁_eq, hv₂_eq, map_sub, map_sub, inner_sub_right, inner_sub_right]; ring
    have hcs1 : |⟪f, ιf (j (Ψ i) - Ψhat i)⟫_ℝ| ≤ ‖f‖ * ‖ιf (j (Ψ i) - Ψhat i)‖ :=
      abs_real_inner_le_norm f _
    have hcs2 : |⟪η, γb_op (j (Ψ i) - Ψhat i)⟫_ℝ| ≤ C_Ω * ‖η‖ * ‖j (Ψ i) - Ψhat i‖ := by
      calc |⟪η, γb_op (j (Ψ i) - Ψhat i)⟫_ℝ|
          ≤ ‖η‖ * ‖γb_op (j (Ψ i) - Ψhat i)‖ := abs_real_inner_le_norm η _
        _ ≤ ‖η‖ * (C_Ω * ‖j (Ψ i) - Ψhat i‖) := mul_le_mul_of_nonneg_left (htr i) (norm_nonneg η)
        _ = C_Ω * ‖η‖ * ‖j (Ψ i) - Ψhat i‖ := by ring
    have h1 := abs_sub
      (⟪f, ιf (j (Ψ i) - Ψhat i)⟫_ℝ + ⟪η, γb_op (j (Ψ i) - Ψhat i)⟫_ℝ -
        ((∑ k : Fin Ns,
            γ k * approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i (x k) * fEval (x k)) -
          ⟪f, ιf (Ψhat i)⟫_ℝ))
      ((∑ k : Fin Nb,
          γb k * approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i (xb k) *
            ηEval (xb k)) - ⟪η, γb_op (Ψhat i)⟫_ℝ)
    have h2 := abs_sub
      (⟪f, ιf (j (Ψ i) - Ψhat i)⟫_ℝ + ⟪η, γb_op (j (Ψ i) - Ψhat i)⟫_ℝ)
      ((∑ k : Fin Ns,
          γ k * approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i (x k) * fEval (x k)) -
        ⟪f, ιf (Ψhat i)⟫_ℝ)
    have h3 := abs_add_le ⟪f, ιf (j (Ψ i) - Ψhat i)⟫_ℝ ⟪η, γb_op (j (Ψ i) - Ψhat i)⟫_ℝ
    rw [hsplit]
    linarith [hq_dom i, hq_bdry i]
  have hsum : ∑ i : Fin N, |v₁ i - v₂ i| ≤
      ‖f‖ * ∑ i : Fin N, ‖ιf (j (Ψ i) - Ψhat i)‖ + C_Ω * ‖η‖ * ∑ i : Fin N, ‖j (Ψ i) - Ψhat i‖ +
        (∑ i : Fin N, E_dom i) + (∑ i : Fin N, E_bdry i) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcomp i
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using h1
  have hsqrt_pyth : ‖ι (u - pgVarmionEval net net x γ xb γb fEval ηEval Φ)‖ ≤
      ‖ι (u - pgSolution ι Φ Ψ ℓ)‖ +
        ‖ι (pgSolution ι Φ Ψ ℓ - pgVarmionEval net net x γ xb γb fEval ηEval Φ)‖ := by
    refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [hpyth]
    nlinarith [norm_nonneg (ι (u - pgSolution ι Φ Ψ ℓ)),
      norm_nonneg (ι (pgSolution ι Φ Ψ ℓ - pgVarmionEval net net x γ xb γb fEval ηEval Φ))]
  have h_ep_final :
      ‖ι (pgSolution ι Φ Ψ ℓ - pgVarmionEval net net x γ xb γb fEval ηEval Φ)‖ ≤
        (1 / Real.sqrt (gramMassMinEigenvalue ι Φ hli hinj)) *
          (‖f‖ * ∑ i : Fin N, ‖ιf (j (Ψ i) - Ψhat i)‖ +
            C_Ω * ‖η‖ * ∑ i : Fin N, ‖j (Ψ i) - Ψhat i‖ +
            (∑ i : Fin N, E_dom i) + (∑ i : Fin N, E_bdry i)) := by
    calc ‖ι (pgSolution ι Φ Ψ ℓ - pgVarmionEval net net x γ xb γb fEval ηEval Φ)‖
        ≤ (∑ i : Fin N, |v₁ i - v₂ i|) / Real.sqrt (gramMassMinEigenvalue ι Φ hli hinj) := h_ep_le
      _ = (1 / Real.sqrt (gramMassMinEigenvalue ι Φ hli hinj)) * ∑ i : Fin N, |v₁ i - v₂ i| := by
          rw [one_div, mul_comm, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr (Real.sqrt_nonneg _))
  linarith

/-- **Boundary-trace compatibility for reconstructed network weighting functions**: on a bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), if each `net k` is continuous on `closure Ω` and
`Ψhat i ∈ W^{1,2}(Ω)` agrees a.e. on `Ω` with `approxWeightingFun M net i`, then
`partialBoundaryTraceL hd hΩ Γη (Ψhat i)` agrees `σ_∂ ⌞ Γη`-a.e. with `approxWeightingFun M net i`.
-/
theorem partialBoundaryTraceL_ae_eq_approxWeightingFun {d N : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γη : Set (EuclideanSpace ℝ (Fin d))) (M : Matrix (Fin N) (Fin N) ℝ)
    (net : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (hnet_cont : ∀ k : Fin N, ContinuousOn (net k) (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (Ψhat : Fin N → TauCeti.W1p volume Ω 2)
    (hΨhat : ∀ i : Fin N, (TauCeti.W1p.value (Ψhat i) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] approxWeightingFun M net i)
    (i : Fin N) :
    (TauCeti.PDE.partialBoundaryTraceL hd hΩ Γη (Ψhat i) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γη]
        approxWeightingFun M net i := by
  have hcont_sum : ∀ s : Finset (Fin N),
      ContinuousOn (fun z ↦ ∑ k ∈ s, M i k * net k z)
        (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using continuousOn_const
    | insert k s hk ih =>
      have hstep : (fun z ↦ ∑ j ∈ insert k s, M i j * net j z) =
          fun z ↦ M i k * net k z + ∑ j ∈ s, M i j * net j z := by
        ext z; exact Finset.sum_insert hk
      rw [hstep]
      exact (continuousOn_const.mul (hnet_cont k)).add ih
  have hcont_approx :
      ContinuousOn (approxWeightingFun M net i) (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [approxWeightingFun_def]; exact hcont_sum Finset.univ
  have hfront :=
    TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ hcont_approx (hΨhat i)
  exact (TauCeti.PDE.partialBoundaryTraceL_ae_eq hd hΩ Γη (Ψhat i)).trans
    (ae_restrict_of_ae hfront)

private lemma inner_valueL_eq_setIntegral {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {fEval gEval : EuclideanSpace ℝ (Fin d) → ℝ} {w : TauCeti.W1p volume Ω 2}
    (hf : (f : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fEval)
    (hw : (TauCeti.W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] gEval) :
    ⟪f, TauCeti.W1p.valueL w⟫_ℝ =
      ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin d))), gEval z * fEval z := by
  rw [TauCeti.W1p.valueL_apply, MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hf, hw] with z hfz hwz
  simp [hfz, hwz, mul_comm]

private lemma inner_partialBoundaryTraceL_eq_setIntegral {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γη : Set (EuclideanSpace ℝ (Fin d)))
    {η : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γη)}
    {ηEval gEval : EuclideanSpace ℝ (Fin d) → ℝ} {w : TauCeti.W1p volume Ω 2}
    (hη : (η : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γη]
        ηEval)
    (hw : (TauCeti.PDE.partialBoundaryTraceL hd hΩ Γη w : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γη]
        gEval) :
    ⟪η, TauCeti.PDE.partialBoundaryTraceL hd hΩ Γη w⟫_ℝ =
      ∫ z in Γη, gEval z * ηEval z
        ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hη, hw] with z hηz hwz
  simp [hηz, hwz, mul_comm]

/-- **End-to-end PG-VarMiON generalization error theorem on a bounded Lipschitz domain**:
for a weak solution `u ∈ V` of `a u w = ((pdeForcingFunctional hd hΩ Γη f η).comp j) w`,
adjoint-optimal weighting functions `Ψ : Fin N → V`, a single continuous network `net` on
`closure Ω` whose mass-transformed outputs `approxWeightingFun M net i` represent
`Ψhat i ∈ W^{1,2}(Ω)` a.e., and interior/boundary quadrature rules `(x, γ)` (`0 < Ns`) and
`(xb, γb)` (`0 < Nb`) with rates `α` and `αb`, `pgSolution ι Φ Ψ ℓ` is a best `ι`-approximation to
`u` in `span Φ` and `pgVarmionEval net net x γ xb γb fEval ηEval Φ` satisfies the full error bound.
-/
theorem pgVarmion_generalization_error_bound {d N Ns Nb : ℕ} [NeZero N]
    (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γη : Set (EuclideanSpace ℝ (Fin d)))
    (a : V →L[ℝ] V →L[ℝ] ℝ) (j : V →L[ℝ] TauCeti.W1p volume Ω 2) (ι : V →L[ℝ] H_dag)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (η : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γη))
    (fEval ηEval : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : (f : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fEval)
    (hη : (η : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γη]
        ηEval)
    (Φ Ψ : Fin N → V) (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))))
    (hadj : ∀ (i : Fin N) (w : V), a w (Ψ i) = ⟪ι w, ι (Φ i)⟫_ℝ)
    {u : V} (hu : IsWeakSolution a ((pdeForcingFunctional hd hΩ Γη f η).comp j) u)
    (net : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (hnet_cont : ∀ k : Fin N, ContinuousOn (net k) (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (Ψhat : Fin N → TauCeti.W1p volume Ω 2)
    (hΨhat : ∀ i : Fin N, (TauCeti.W1p.value (Ψhat i) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i)
    (hNs : 0 < Ns) (hNb : 0 < Nb)
    (x : Fin Ns → EuclideanSpace ℝ (Fin d)) (γ : Fin Ns → ℝ)
    (xb : Fin Nb → EuclideanSpace ℝ (Fin d)) (γb : Fin Nb → ℝ)
    (Cf Cη : Fin N → ℝ) {α αb : ℝ}
    (hquad_dom : ∀ i : Fin N,
      |(∑ k : Fin Ns,
          γ k * approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i (x k) * fEval (x k)) -
        ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i z * fEval z| ≤
        Cf i * ((Ns : ℝ) ^ (-α)))
    (hquad_bdry : ∀ i : Fin N,
      |(∑ k : Fin Nb,
          γb k * approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i (xb k) *
            ηEval (xb k)) -
        ∫ z in Γη,
          approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i z * ηEval z
          ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))| ≤
        Cη i * ((Nb : ℝ) ^ (-αb))) :
    IsBestApprox ι (Submodule.span ℝ (Set.range Φ)) u
        (pgSolution ι Φ Ψ ((pdeForcingFunctional hd hΩ Γη f η).comp j)) ∧
      ‖ι (u - pgVarmionEval net net x γ xb γb fEval ηEval Φ)‖ ≤
        ‖ι (u - pgSolution ι Φ Ψ ((pdeForcingFunctional hd hΩ Γη f η).comp j))‖ +
          (1 / Real.sqrt (gramMassMinEigenvalue ι Φ hli hinj)) *
            (‖f‖ * ∑ i : Fin N, ‖TauCeti.W1p.valueL (j (Ψ i) - Ψhat i)‖ +
              ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ‖ * ‖η‖ *
                ∑ i : Fin N, ‖j (Ψ i) - Ψhat i‖ +
              max (∑ i : Fin N, |Cf i|) (∑ i : Fin N, |Cη i|) *
                ((Ns : ℝ) ^ (-α) + (Nb : ℝ) ^ (-αb))) := by
  have hns_pos : 0 < (Ns : ℝ) ^ (-α) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hNs) (-α)
  have hnb_pos : 0 < (Nb : ℝ) ^ (-αb) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hNb) (-αb)
  have hq_dom' : ∀ i : Fin N,
      |(∑ k : Fin Ns,
          γ k * approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i (x k) * fEval (x k)) -
        ⟪f, TauCeti.W1p.valueL (Ψhat i)⟫_ℝ| ≤ |Cf i| * ((Ns : ℝ) ^ (-α)) := fun i ↦ by
    rw [inner_valueL_eq_setIntegral hf (hΨhat i)]
    exact (hquad_dom i).trans (mul_le_mul_of_nonneg_right (le_abs_self (Cf i)) hns_pos.le)
  have hq_bdry' : ∀ i : Fin N,
      |(∑ k : Fin Nb,
          γb k * approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i (xb k) *
            ηEval (xb k)) -
        ⟪η, TauCeti.PDE.partialBoundaryTraceL hd hΩ Γη (Ψhat i)⟫_ℝ| ≤
        |Cη i| * ((Nb : ℝ) ^ (-αb)) := fun i ↦ by
    have htr_ae := partialBoundaryTraceL_ae_eq_approxWeightingFun hd hΩ Γη
      (Matrix.gramMass ι.toLinearMap Φ) net hnet_cont Ψhat hΨhat i
    rw [inner_partialBoundaryTraceL_eq_setIntegral hd hΩ Γη hη htr_ae]
    exact (hquad_bdry i).trans (mul_le_mul_of_nonneg_right (le_abs_self (Cη i)) hnb_pos.le)
  have htr : ∀ i : Fin N,
      ‖TauCeti.PDE.partialBoundaryTraceL hd hΩ Γη (j (Ψ i) - Ψhat i)‖ ≤
        ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ‖ * ‖j (Ψ i) - Ψhat i‖ := fun i ↦
    (TauCeti.PDE.norm_partialBoundaryTraceL_le hd hΩ Γη (j (Ψ i) - Ψhat i)).trans
      ((TauCeti.PDE.frontierTraceEuclidL hd hΩ).le_opNorm (j (Ψ i) - Ψhat i))
  obtain ⟨hbest, herr⟩ := pgVarmion_error_abstract a j ι TauCeti.W1p.valueL
    (TauCeti.PDE.partialBoundaryTraceL hd hΩ Γη) ((pdeForcingFunctional hd hΩ Γη f η).comp j)
    (fun v ↦ pdeForcingFunctional_apply hd hΩ Γη f η (j v)) fEval ηEval Φ Ψ hli hinj hadj hu
    net Ψhat x γ xb γb htr hq_dom' hq_bdry'
  refine ⟨hbest, herr.trans (add_le_add le_rfl ?_)⟩
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Real.sqrt_nonneg _))
  have hquad_le :
      (∑ i : Fin N, |Cf i| * ((Ns : ℝ) ^ (-α))) + (∑ i : Fin N, |Cη i| * ((Nb : ℝ) ^ (-αb))) ≤
        max (∑ i : Fin N, |Cf i|) (∑ i : Fin N, |Cη i|) * ((Ns : ℝ) ^ (-α) + (Nb : ℝ) ^ (-αb)) := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hns_pos.le)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hnb_pos.le)
  rw [add_assoc (_ + _)]
  exact add_le_add le_rfl hquad_le

private lemma pgVarmion_dirichlet_abstract {d N Ns : ℕ} [NeZero N]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (a : V →L[ℝ] V →L[ℝ] ℝ) (val : V → TauCeti.W1p volume Ω 2) (ι : V →L[ℝ] H_dag)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (fEval : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : (f : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fEval)
    (Φ Ψ : Fin N → V) (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))))
    (hadj : ∀ (i : Fin N) (w : V), a w (Ψ i) = ⟪ι w, ι (Φ i)⟫_ℝ)
    (ℓ : StrongDual ℝ V) (hℓ_eq : ∀ v : V, ℓ v = ⟪f, TauCeti.W1p.value (val v)⟫_ℝ)
    {u : V} (hu : IsWeakSolution a ℓ u)
    (net : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψhat : Fin N → TauCeti.W1p volume Ω 2)
    (hΨhat : ∀ i : Fin N, (TauCeti.W1p.value (Ψhat i) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i)
    (hNs : 0 < Ns) (x : Fin Ns → EuclideanSpace ℝ (Fin d)) (γ : Fin Ns → ℝ)
    (Cf : Fin N → ℝ) {α : ℝ}
    (hquad_dom : ∀ i : Fin N,
      |(∑ k : Fin Ns,
          γ k * approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i (x k) * fEval (x k)) -
        ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i z * fEval z| ≤
        Cf i * ((Ns : ℝ) ^ (-α))) :
    IsBestApprox ι (Submodule.span ℝ (Set.range Φ)) u (pgSolution ι Φ Ψ ℓ) ∧
      ‖ι (u - bnetEval (sensorMatrix net x * Matrix.diagonal γ) x fEval Φ)‖ ≤
        ‖ι (u - pgSolution ι Φ Ψ ℓ)‖ +
          (1 / Real.sqrt (gramMassMinEigenvalue ι Φ hli hinj)) *
            (‖f‖ * ∑ i : Fin N, ‖TauCeti.W1p.valueL (val (Ψ i) - Ψhat i)‖ +
              (∑ i : Fin N, |Cf i|) * ((Ns : ℝ) ^ (-α))) := by
  let LpΩ := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  have hns_pos : 0 < (Ns : ℝ) ^ (-α) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hNs) (-α)
  have hq_dom' : ∀ i : Fin N,
      |(∑ k : Fin Ns,
          γ k * approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i (x k) * fEval (x k)) -
        ⟪f, (ContinuousLinearMap.id ℝ LpΩ) (TauCeti.W1p.value (Ψhat i))⟫_ℝ| ≤
        |Cf i| * ((Ns : ℝ) ^ (-α)) := fun i ↦ by
    rw [ContinuousLinearMap.id_apply, ← TauCeti.W1p.valueL_apply,
      inner_valueL_eq_setIntegral hf (hΨhat i)]
    exact (hquad_dom i).trans (mul_le_mul_of_nonneg_right (le_abs_self (Cf i)) hns_pos.le)
  have hℓ : ∀ v : V,
      ℓ v = ⟪f, (ContinuousLinearMap.id ℝ LpΩ) (TauCeti.W1p.value (val v))⟫_ℝ +
        ⟪(0 : ℝ), (0 : LpΩ →L[ℝ] ℝ) (TauCeti.W1p.value (val v))⟫_ℝ := fun v ↦ by
    rw [hℓ_eq v, ContinuousLinearMap.id_apply, zero_apply, inner_zero_left, add_zero]
  have htr : ∀ i : Fin N,
      ‖(0 : LpΩ →L[ℝ] ℝ) (TauCeti.W1p.value (val (Ψ i)) - TauCeti.W1p.value (Ψhat i))‖ ≤
        0 * ‖TauCeti.W1p.value (val (Ψ i)) - TauCeti.W1p.value (Ψhat i)‖ := fun _ ↦ by
    rw [zero_apply, norm_zero, zero_mul]
  have hq_bdry' : ∀ i : Fin N,
      |(∑ k : Fin 0,
          (Fin.elim0 k : ℝ) *
            approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i (Fin.elim0 k) *
            (0 : EuclideanSpace ℝ (Fin d) → ℝ) (Fin.elim0 k)) -
        ⟪(0 : ℝ), (0 : LpΩ →L[ℝ] ℝ) (TauCeti.W1p.value (Ψhat i))⟫_ℝ| ≤ 0 := fun _ ↦ by
    rw [Finset.univ_eq_empty, Finset.sum_empty, zero_apply, inner_zero_left, sub_zero, abs_zero]
  obtain ⟨hbest, herr⟩ := pgVarmion_error_abstract (Nb := 0) (W := LpΩ) (Hf := LpΩ) (Hb := ℝ)
    a (fun v ↦ TauCeti.W1p.value (val v)) ι (ContinuousLinearMap.id ℝ LpΩ) 0 ℓ
    (f := f) (η := (0 : ℝ)) hℓ fEval 0 Φ Ψ hli hinj hadj hu net
    (fun i ↦ TauCeti.W1p.value (Ψhat i)) x γ Fin.elim0 Fin.elim0 (C_Ω := 0) htr hq_dom' hq_bdry'
  rw [pgVarmionEval_zero_bdry_eq_bnetEval net net x γ Fin.elim0 Fin.elim0 fEval Φ] at herr
  have hval_sub : ∀ i : Fin N,
      (ContinuousLinearMap.id ℝ LpΩ) (TauCeti.W1p.value (val (Ψ i)) - TauCeti.W1p.value (Ψhat i)) =
        TauCeti.W1p.valueL (val (Ψ i) - Ψhat i) := fun i ↦ by
    rw [ContinuousLinearMap.id_apply, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply,
      ← map_sub]
  refine ⟨hbest, herr.trans_eq ?_⟩
  simp_rw [hval_sub]
  rw [zero_mul, zero_mul, add_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_mul]

/-- **Homogeneous-Dirichlet PG-VarMiON generalization error bound** on `V = W^{1,2}_0(Ω)`
(`η = 0`, `γb = 0`): eliminates the boundary trace and boundary quadrature error terms. -/
theorem pgVarmion_generalization_error_bound_dirichlet {d N Ns : ℕ} [NeZero N]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (a : TauCeti.W1p0 volume Ω 2 →L[ℝ] TauCeti.W1p0 volume Ω 2 →L[ℝ] ℝ)
    (ι : TauCeti.W1p0 volume Ω 2 →L[ℝ] H_dag)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (fEval : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : (f : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fEval)
    (Φ Ψ : Fin N → TauCeti.W1p0 volume Ω 2) (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))))
    (hadj : ∀ (i : Fin N) (w : TauCeti.W1p0 volume Ω 2), a w (Ψ i) = ⟪ι w, ι (Φ i)⟫_ℝ)
    {u : TauCeti.W1p0 volume Ω 2} (hu : IsWeakSolution a (TauCeti.PDE.dirichletForcing f) u)
    (net : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψhat : Fin N → TauCeti.W1p volume Ω 2)
    (hΨhat : ∀ i : Fin N, (TauCeti.W1p.value (Ψhat i) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i)
    (hNs : 0 < Ns) (x : Fin Ns → EuclideanSpace ℝ (Fin d)) (γ : Fin Ns → ℝ)
    (Cf : Fin N → ℝ) {α : ℝ}
    (hquad_dom : ∀ i : Fin N,
      |(∑ k : Fin Ns,
          γ k * approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i (x k) * fEval (x k)) -
        ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) net i z * fEval z| ≤
        Cf i * ((Ns : ℝ) ^ (-α))) :
    IsBestApprox ι (Submodule.span ℝ (Set.range Φ)) u
        (pgSolution ι Φ Ψ (TauCeti.PDE.dirichletForcing f)) ∧
      ‖ι (u - bnetEval (sensorMatrix net x * Matrix.diagonal γ) x fEval Φ)‖ ≤
        ‖ι (u - pgSolution ι Φ Ψ (TauCeti.PDE.dirichletForcing f))‖ +
          (1 / Real.sqrt (gramMassMinEigenvalue ι Φ hli hinj)) *
            (‖f‖ * ∑ i : Fin N, ‖TauCeti.W1p.valueL ((Ψ i : TauCeti.W1p volume Ω 2) - Ψhat i)‖ +
              (∑ i : Fin N, |Cf i|) * ((Ns : ℝ) ^ (-α))) :=
  pgVarmion_dirichlet_abstract a Subtype.val ι f fEval hf Φ Ψ hli hinj hadj
    (TauCeti.PDE.dirichletForcing f) (TauCeti.PDE.dirichletForcing_apply f) hu net Ψhat hΨhat
    hNs x γ Cf hquad_dom

end GeneralizationError

end ErrorAnalysis

/-! ### Section 3: Finite Element Projection Scaling and Explicit Domain-Length Trace Scaling -/

section ProjectionAndTraceScaling

/-- **Uniform $P_1$ finite element $L^2$ best-approximation rate**: for any `u ∈ C²(ℝ)` vanishing
at `a` and `b` (`a < b`, `1 ≤ N_mesh`), any best $L^2(a, b)$ approximation `u_bar` in
`Real.homogP1Submodule a b N_mesh` satisfies
`∫ x in Icc a b, (u x - u_bar x) ^ 2 ≤ h ^ 4 * ∫ x in a..b, (deriv (deriv u) x) ^ 2`
with `h = Real.uniformMeshStep a b N_mesh`. -/
theorem homogP1_bestApprox_l2_sq_le {a b : ℝ} (hab : a < b) {N_mesh : ℕ} (hN : 1 ≤ N_mesh)
    {u u_bar : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hua : u a = 0) (hub : u b = 0)
    (hbest : u_bar ∈ Real.homogP1Submodule a b N_mesh ∧
      ∀ w ∈ Real.homogP1Submodule a b N_mesh,
        ∫ x in Icc a b, (u x - u_bar x) ^ 2 ≤ ∫ x in Icc a b, (u x - w x) ^ 2) :
    ∫ x in Icc a b, (u x - u_bar x) ^ 2 ≤
      (Real.uniformMeshStep a b N_mesh) ^ 4 * ∫ x in a..b, (deriv (deriv u) x) ^ 2 := by
  have hle_interp := hbest.2 (Real.globalP1Interp a b N_mesh u)
    (Real.globalP1Interp_mem_homogP1Submodule a b N_mesh u)
  have hp1 := Real.setIntegral_sub_globalP1Interp_sq_le hab hN hu hua hub
  have heq_int :
      ∫ x in Icc a b, (deriv (deriv u) x) ^ 2 = ∫ x in a..b, (deriv (deriv u) x) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact hle_interp.trans (hp1.trans_eq (by rw [heq_int]))

/-- **Uniform $P_1$ finite element $H^1$ seminorm interpolation rate**: for `u ∈ C²(ℝ)` vanishing
at `a` and `b` (`a < b`, `1 ≤ N_mesh`), `Real.globalP1Interp a b N_mesh u` satisfies
`∫ x in a..b, (deriv u x - deriv (Real.globalP1Interp a b N_mesh u) x) ^ 2 ≤
h ^ 2 * ∫ x in a..b, (deriv (deriv u) x) ^ 2`. -/
theorem globalP1Interp_h1_seminorm_sq_le {a b : ℝ} (hab : a < b) {N_mesh : ℕ} (hN : 1 ≤ N_mesh)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hua : u a = 0) (hub : u b = 0) :
    ∫ x in a..b, (deriv u x - deriv (Real.globalP1Interp a b N_mesh u) x) ^ 2 ≤
      (Real.uniformMeshStep a b N_mesh) ^ 2 * ∫ x in a..b, (deriv (deriv u) x) ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ (deriv u x - deriv (Real.globalP1Interp a b N_mesh u) x) ^ 2
  have hu'_cont : Continuous (deriv u) := hu.continuous_deriv one_le_two
  have hcell : ∀ k < N_mesh,
      IntervalIntegrable f volume
          (Real.uniformMeshNode a b N_mesh k) (Real.uniformMeshNode a b N_mesh (k + 1)) ∧
        ∫ x in Real.uniformMeshNode a b N_mesh k..Real.uniformMeshNode a b N_mesh (k + 1), f x =
          ∫ x in Real.uniformMeshNode a b N_mesh k..Real.uniformMeshNode a b N_mesh (k + 1),
            (deriv u x -
              (u (Real.uniformMeshNode a b N_mesh (k + 1)) -
                u (Real.uniformMeshNode a b N_mesh k)) /
                Real.uniformMeshStep a b N_mesh) ^ 2 := by
    intro k hk
    let xL := Real.uniformMeshNode a b N_mesh k
    let xR := Real.uniformMeshNode a b N_mesh (k + 1)
    let slope := (u xR - u xL) / Real.uniformMeshStep a b N_mesh
    have hlt : xL < xR := Real.uniformMeshNode_strictMono hab hN (Nat.lt_succ_self k)
    have hint_rhs : IntervalIntegrable (fun x ↦ (deriv u x - slope) ^ 2) volume xL xR :=
      ((hu'_cont.sub continuous_const).pow 2).intervalIntegrable xL xR
    have hae : (fun x ↦ (deriv u x - slope) ^ 2) =ᵐ[volume.restrict (uIoc xL xR)] f := by
      rw [uIoc_of_le hlt.le]
      have hIoo_ae : ∀ᵐ x ∂volume.restrict (Ioc xL xR), x ∈ Ioo xL xR := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hnot_xR : ∀ᵐ x ∂volume, x ≠ xR :=
          ae_iff.mpr (by simp [measure_singleton (μ := volume) xR])
        filter_upwards [hnot_xR] with x hne hxIoc
        exact ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hne⟩
      filter_upwards [hIoo_ae] with x hx
      have hd := Real.deriv_globalP1Interp_of_mem_Ioo hab hN hua hub (j := k + 1)
        (Nat.succ_le_succ (Nat.zero_le k)) (Nat.succ_le_of_lt hk) (by simpa [xL, xR] using hx)
      rw [Nat.add_sub_cancel] at hd
      dsimp only [f, slope, xL, xR]
      rw [hd]
    exact ⟨hint_rhs.congr_ae hae,
      (intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae)).symm⟩
  have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals
    (a := Real.uniformMeshNode a b N_mesh) (n := N_mesh) fun k hk ↦ (hcell k hk).1
  rw [Real.uniformMeshNode_zero, Real.uniformMeshNode_self a b (by omega)] at hsum_adj
  rw [← hsum_adj]
  have hsum_eq :
      (∑ k ∈ Finset.range N_mesh,
          ∫ x in Real.uniformMeshNode a b N_mesh k..Real.uniformMeshNode a b N_mesh (k + 1), f x) =
        ∑ j ∈ Finset.Icc 1 N_mesh,
          ∫ x in Real.uniformMeshNode a b N_mesh (j - 1)..Real.uniformMeshNode a b N_mesh j,
            (deriv u x -
              (u (Real.uniformMeshNode a b N_mesh j) -
                u (Real.uniformMeshNode a b N_mesh (j - 1))) /
                Real.uniformMeshStep a b N_mesh) ^ 2 := by
    rw [Finset.sum_congr rfl fun k hk ↦ (hcell k (Finset.mem_range.mp hk)).2]
    change _ = ∑ j ∈ Finset.Ico 1 (N_mesh + 1), _
    rw [← Finset.sum_Ico_add' _ 0 N_mesh 1, Finset.range_eq_Ico]
    simp only [Nat.add_sub_cancel]
  rw [hsum_eq]
  exact Real.sum_intervalIntegral_deriv_sub_globalP1Interp_sq_le hab hN hu

private lemma trace_sq_affine_ftc {a c L : ℝ} (hL : 0 < L)
    (hbd : ∀ x ∈ Icc (0 : ℝ) L, (a * x + c) ^ 2 ≤ L ^ 2)
    {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) :
    (a * L + c) * (v L) ^ 2 - c * (v 0) ^ 2 ≤
      (a + 1) * (∫ x in (0 : ℝ)..L, (v x) ^ 2) +
        L ^ 2 * (∫ x in (0 : ℝ)..L, (deriv v x) ^ 2) := by
  have hv_cont : Continuous v := hv.continuous
  have hv'_cont : Continuous (deriv v) := hv.continuous_deriv le_rfl
  let g : ℝ → ℝ := fun x ↦ (a * x + c) * (v x) ^ 2
  let dg : ℝ → ℝ := fun x ↦ a * (v x) ^ 2 + (a * x + c) * (2 * v x * deriv v x)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) L, HasDerivAt g (dg x) x := fun x _ ↦ by
    have hvx : HasDerivAt v (deriv v x) x :=
      (hv.contDiffAt.differentiableAt one_ne_zero).hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ ↦ a * t + c) a x := by
      simpa using ((hasDerivAt_id x).const_mul a).add_const c
    have h2 := hvx.mul hvx
    have hprod := h1.mul h2
    convert hprod using 1
    · ext t; simp [g, sq]
    · dsimp only [dg, Pi.mul_apply]; ring
  have hdg_cont : Continuous dg :=
    (continuous_const.mul (hv_cont.pow 2)).add
      (((continuous_const.mul continuous_id).add continuous_const).mul
        ((continuous_const.mul hv_cont).mul hv'_cont))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hdg_cont.intervalIntegrable 0 L)
  have hint_v : IntervalIntegrable (fun x ↦ (v x) ^ 2) volume 0 L :=
    (hv_cont.pow 2).intervalIntegrable 0 L
  have hint_dv : IntervalIntegrable (fun x ↦ (deriv v x) ^ 2) volume 0 L :=
    (hv'_cont.pow 2).intervalIntegrable 0 L
  have hmono : ∫ x in (0 : ℝ)..L, dg x ≤
      ∫ x in (0 : ℝ)..L, ((a + 1) * (v x) ^ 2 + L ^ 2 * (deriv v x) ^ 2) := by
    refine intervalIntegral.integral_mono_on hL.le (hdg_cont.intervalIntegrable 0 L)
      ((hint_v.const_mul (a + 1)).add (hint_dv.const_mul (L ^ 2))) fun x hx ↦ ?_
    have hsq0 : 0 ≤ (v x - (a * x + c) * deriv v x) ^ 2 := sq_nonneg _
    have hprod : (a * x + c) ^ 2 * (deriv v x) ^ 2 ≤ L ^ 2 * (deriv v x) ^ 2 :=
      mul_le_mul_of_nonneg_right (hbd x hx) (sq_nonneg _)
    dsimp only [dg]
    nlinarith
  rw [intervalIntegral.integral_add (hint_v.const_mul (a + 1)) (hint_dv.const_mul (L ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hsub : g L - g 0 = (a * L + c) * (v L) ^ 2 - c * (v 0) ^ 2 := by simp [g]
  linarith

/-- **Explicit left-endpoint 1D trace inequality on `(0, L)` (`0 < L`)**: for every `v ∈ C¹(ℝ)`,
`(v 0) ^ 2 ≤ (2 / L) * ∫_0^L (v x) ^ 2 dx + L * ∫_0^L (deriv v x) ^ 2 dx`. -/
theorem trace_sq_left_le_inv_length {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) :
    (v 0) ^ 2 ≤
      (2 / L) * (∫ x in (0 : ℝ)..L, (v x) ^ 2) + L * (∫ x in (0 : ℝ)..L, (deriv v x) ^ 2) := by
  have hftc := trace_sq_affine_ftc (a := 1) (c := -L) hL
    (fun x hx ↦ by nlinarith [hx.1, hx.2]) hv
  have hdiv := (div_le_div_iff_of_pos_right hL).mpr (by linarith : L * (v 0) ^ 2 ≤
    2 * (∫ x in (0 : ℝ)..L, (v x) ^ 2) + L ^ 2 * (∫ x in (0 : ℝ)..L, (deriv v x) ^ 2))
  calc (v 0) ^ 2 = (L * (v 0) ^ 2) / L := by field_simp [hL.ne']
    _ ≤ (2 * (∫ x in (0 : ℝ)..L, (v x) ^ 2) + L ^ 2 * (∫ x in (0 : ℝ)..L, (deriv v x) ^ 2)) /
        L := hdiv
    _ = (2 / L) * (∫ x in (0 : ℝ)..L, (v x) ^ 2) +
        L * (∫ x in (0 : ℝ)..L, (deriv v x) ^ 2) := by field_simp [hL.ne']

/-- **Explicit right-endpoint 1D trace inequality on `(0, L)` (`0 < L`)**: for every `v ∈ C¹(ℝ)`,
`(v L) ^ 2 ≤ (2 / L) * ∫_0^L (v x) ^ 2 dx + L * ∫_0^L (deriv v x) ^ 2 dx`. -/
theorem trace_sq_right_le_inv_length {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) :
    (v L) ^ 2 ≤
      (2 / L) * (∫ x in (0 : ℝ)..L, (v x) ^ 2) + L * (∫ x in (0 : ℝ)..L, (deriv v x) ^ 2) := by
  let w : ℝ → ℝ := fun x ↦ v (L - x)
  have hw : ContDiff ℝ 1 w := hv.comp (contDiff_const.sub contDiff_id)
  have h0 := trace_sq_left_le_inv_length hL hw
  have hint_v : ∫ x in (0 : ℝ)..L, (w x) ^ 2 = ∫ x in (0 : ℝ)..L, (v x) ^ 2 := by
    simpa [w] using intervalIntegral.integral_comp_sub_left (fun t ↦ (v t) ^ 2) L
      (a := (0 : ℝ)) (b := L)
  have hderiv_w : ∀ x : ℝ, (deriv w x) ^ 2 = (deriv v (L - x)) ^ 2 := fun x ↦ by
    have hvx := (hv.contDiffAt.differentiableAt one_ne_zero).hasDerivAt (x := L - x)
    have hsub : HasDerivAt (fun t : ℝ ↦ L - t) (-1) x := by
      convert (hasDerivAt_const x L).sub (hasDerivAt_id x) using 2 <;> simp
    rw [show w = v ∘ fun t : ℝ ↦ L - t from rfl, (hvx.comp x hsub).deriv]; ring
  have hint_dv : ∫ x in (0 : ℝ)..L, (deriv w x) ^ 2 = ∫ x in (0 : ℝ)..L, (deriv v x) ^ 2 := by
    simp_rw [hderiv_w]
    simpa using intervalIntegral.integral_comp_sub_left (fun t ↦ (deriv v t) ^ 2) L
      (a := (0 : ℝ)) (b := L)
  simpa [w, hint_v, hint_dv] using h0

/-- **Explicit two-endpoint 1D trace inequality on `(0, L)` (`0 < L`)**: for every `v ∈ C¹(ℝ)`,
`(v 0) ^ 2 + (v L) ^ 2 ≤ (3 / L) * ∫_0^L (v x) ^ 2 dx + L * ∫_0^L (deriv v x) ^ 2 dx`, showing
that the squared trace constant on `(0, L)` scales as `O(1 / L)` as `L → 0⁺`. -/
theorem trace_sq_endpoints_le_inv_length {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) :
    (v 0) ^ 2 + (v L) ^ 2 ≤
      (3 / L) * (∫ x in (0 : ℝ)..L, (v x) ^ 2) + L * (∫ x in (0 : ℝ)..L, (deriv v x) ^ 2) := by
  have hftc := trace_sq_affine_ftc (a := 2) (c := -L) hL
    (fun x hx ↦ by nlinarith [hx.1, hx.2]) hv
  have hdiv := (div_le_div_iff_of_pos_right hL).mpr (by linarith : L * ((v 0) ^ 2 + (v L) ^ 2) ≤
    3 * (∫ x in (0 : ℝ)..L, (v x) ^ 2) + L ^ 2 * (∫ x in (0 : ℝ)..L, (deriv v x) ^ 2))
  calc (v 0) ^ 2 + (v L) ^ 2 = (L * ((v 0) ^ 2 + (v L) ^ 2)) / L := by field_simp [hL.ne']
    _ ≤ (3 * (∫ x in (0 : ℝ)..L, (v x) ^ 2) + L ^ 2 * (∫ x in (0 : ℝ)..L, (deriv v x) ^ 2)) /
        L := hdiv
    _ = (3 / L) * (∫ x in (0 : ℝ)..L, (v x) ^ 2) +
        L * (∫ x in (0 : ℝ)..L, (deriv v x) ^ 2) := by field_simp [hL.ne']

/-- **Sharp inverse-length lower bound on the 1D $H^1 \to L^2(\partial\Omega)$ trace constant**:
any constant `C` satisfying `(v 0) ^ 2 + (v L) ^ 2 ≤ C ^ 2 * (∫_0^L v^2 + ∫_0^L (v')^2)` for all
`v ∈ C¹(ℝ)` on `(0, L)` (`0 < L`) necessarily satisfies `2 / L ≤ C ^ 2`. -/
theorem inv_length_le_trace_const_sq {L C : ℝ} (hL : 0 < L)
    (htr : ∀ v : ℝ → ℝ, ContDiff ℝ 1 v →
      (v 0) ^ 2 + (v L) ^ 2 ≤
        C ^ 2 * ((∫ x in (0 : ℝ)..L, (v x) ^ 2) + ∫ x in (0 : ℝ)..L, (deriv v x) ^ 2)) :
    2 / L ≤ C ^ 2 := by
  have h1 := htr (fun _ ↦ 1) contDiff_const
  simp only [one_pow, deriv_const', zero_pow two_ne_zero, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one, mul_zero, add_zero] at h1
  rw [div_le_iff₀ hL]
  linarith

end ProjectionAndTraceScaling

end Papers.arxiv_2503_04024
