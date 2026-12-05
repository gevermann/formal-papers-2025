module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks Kinch, Benjamin Shaffer, Elizabeth
   Armstrong, Michael Meehan, John Hewson, Nathaniel Trask, "Structure-Preserving Digital Twins
   via Conditional Neural Whitney Forms", arXiv:2508.06981 (v1),
   https://arxiv.org/abs/2508.06981. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06981.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Learning Problem, Conditional Transformers, and Benchmark Identities (`arXiv:2508.06981v1`)

Formalization of the constrained physics-learning problem, conditional cross-attention transformer
properties, and analytical benchmark identities for Kinch, Shaffer, Armstrong, Meehan, Hewson, and
Trask (`arXiv:2508.06981v1`), proved under standard Lean axioms.

## Main declarations

- **Discrete conservation and flux elimination**:
  - `Papers.arxiv_2508_06981.vecMul_one_transpose_orientedGraphGradMat`,
    `vecMul_one_transpose_graphGradMat`: constant vectors lie in the kernel of $\delta_0$, so
    $\mathbf{1}^\top \delta_0^\top = 0$.
  - `discreteMixedBalanceEq_total_conservation`,
    `discreteMixedBalanceEq_total_conservation_zero_rhs`,
    `discreteMixedBalanceEq_total_conservation_graphGradMat`: exact global discrete conservation
    independently of the flux degrees of freedom $\hat{F}$.
  - `discreteMixedFluxEq_mulVec_eq_neg_steadyOp`, `discreteMixed_semidiscrete_eliminates_flux`,
    `discreteMixed_steady_eq_neg_rhs`, `discreteMixed_eliminates_flux`,
    `discreteMultiFieldBalanceEq_total_conservation`,
    `discreteMultiField_semidiscrete_eliminates_flux`,
    `discreteMultiField_steady_eq_neg_rhs`: scalar and coupled $N$-component conservation and
    elimination of $\hat{F}$ with and without invertibility of $\mathbf{M}_1$.
- **Constrained QP KKT system and reduced-space adjoint identity**:
  - `qpDataLoss`, `hasFDerivAt_constrainedQPLagrangian_lam`, `kkt_lam_iff_forward_eq`:
    multiplier stationarity $\delta_\lambda \mathcal{L} = 0$ recovers the forward PDE constraint.
  - `hasFDerivAt_constrainedQPLagrangian_uHat`, `kkt_uHat_iff_adjoint_eq`,
    `kkt_uHat_and_lam_iff_forwardAdjoint`: state stationarity $\delta_{\hat{u}} \mathcal{L} = 0$
    yields the discrete adjoint equation with basis-evaluation vectors $\psi_0(x_d)$.
  - `constrainedQPLagrangianThetaDeriv`, `hasFDerivAt_constrainedQPLagrangian_theta`,
    `hasFDerivAt_reducedQPLoss_eq_theta_lagrangian`,
    `fderiv_reducedQPLoss_eq_fderiv_constrainedQPLagrangian_theta`: parameter derivative
    $\delta_\theta \mathcal{L}$ and equivalence of reduced-space sensitivity with the adjoint-state
    Lagrangian gradient.
- **Conditional cross-attention transformer guarantees**:
  - `CrossAttnBlock.eval_row_congr`, `CrossAttnBlock.evalStack_row_congr`,
    `CrossAttnTransformer.evalBatch_eq_evalPoint`: absence of query self-attention decouples query
    tokens and identifies batch mesh evaluation with pointwise neural-field evaluation.
  - `CrossAttnBlock.contDiff_evalStack`, `CrossAttnTransformer.contDiff_evalBatch`,
    `ShapeFunctionModel.contDiff_eval`, `PairwiseFluxModel.contDiff_evalAntisymm`: $C^r$
    smoothness of all conditional neural architectures.
  - `ShapeFunctionModel.isStrictlyPositivePOUOn_eval`,
    `ShapeFunctionModel.isPartitionOfUnityOn_eval`,
    `ShapeFunctionModel.isPositiveColStochastic_weightMatrix`,
    `ShapeFunctionModel.isNonnegColStochastic_weightMatrix`: partition-of-unity and
    column-stochasticity guarantees by construction.
  - `PairwiseFluxModel.evalAntisymm_swap`, `PairwiseFluxModel.evalAntisymm_self`,
    `PairwiseFluxModel.sum_evalAntisymm_eq_zero`,
    `PairwiseFluxModel.discreteMultiFieldSteadyOp_edgeFluxOp_conservation`,
    `PairwiseFluxModel.discreteMultiField_semidiscrete_edgeFluxOp`: exact antisymmetry, global
    interface flux cancellation, and coupled $N$-field discrete steady/semidiscrete wiring.
- **Analytical identities for computational benchmarks**:
  - `advectionDiffusion1DExact`, `advectionDiffusion1DExact_zero`, `advectionDiffusion1DExact_one`,
    `advectionDiffusion1DExact_ode`, `tendsto_advectionDiffusion1DExact_nhdsGT_zero`: exact
    solution and $\mathcal{O}(\varepsilon)$ outflow boundary-layer limit for 1D steady
    advection-diffusion.
  - `euclideanDiv`, `augmentedSpacetimeFlux`, `spacetimeDiv_augmentedFlux_eq`,
    `spacetimeDiv_augmentedFlux_eq_zero_iff`, `spacetimeDiv_augmentedFlux_vec_eq_zero_iff`:
    spacetime divergence reformulation $\widetilde{\nabla} \cdot [u; F] = \partial_t u + \nabla_x
    \cdot F$.

## Source correspondence

- `method.tex` lines 4–42 (`eq:strongforma`–`eq:discrete3`):
  discrete global conservation and elimination of flux degrees of freedom $\hat{F}$.
- `method.tex` lines 44–68 (`eq:forwardadjoint` and Remark on
  reduced-space sensitivity): constrained quadratic program Lagrangian, KKT forward-adjoint system,
  and implicit adjoint-state gradient formula.
- `method.tex` lines 104–162 (`fig:diagrams_grouped`,
  `fig:architecture_diagrams`): tokenwise query independence, smoothness, partition-of-unity
  guarantee of `ShapeFunctionModel`, and antisymmetric conservation of `PairwiseFluxModel`.
- `main.tex` lines 139–150 (`exp:1dad`, `eqn:1dADexact`) and
  lines 340–392 (`exp:shocks`): 1D advection-diffusion exact solution and $(d+1)$-dimensional
  spacetime divergence reformulation of unsteady conservation laws.

## Formalization Notes

See `README.md#formalization-notes` for documented source statement discrepancies in
`arXiv:2508.06981v1`, including the sign relation $\delta_0^\top \mathbf{M}_1 \hat{F} =
-\mathcal{F}(\hat{u})$ when combining `method.tex` lines 30–31 with line 41 (`eq:discrete3`), and
the omitted basis-evaluation vector factor $\psi_0(x_d)$ on the right-hand side of `method.tex`
line 59 (`eq:forwardadjoint2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_06981

open Matrix
open scoped BigOperators InnerProductSpace

/-! ### 1. Discrete Mixed Weak Form, Flux Elimination, and Global Conservation -/

section DiscreteConservationAndElimination

private lemma orientedGraphGradMat_mulVec_one {κ E : Type*} [Fintype κ] [DecidableEq κ]
    (endpoints : E → κ × κ) :
    orientedGraphGradMat endpoints *ᵥ (1 : κ → ℝ) = 0 := by
  ext e
  simp [Matrix.mulVec, dotProduct, orientedGraphGradMat_apply]

private lemma graphGradMat_mulVec_one (κ : Type*) [Fintype κ] [DecidableEq κ] :
    graphGradMat κ *ᵥ (1 : κ → ℝ) = 0 := by
  ext e
  simp [Matrix.mulVec, dotProduct, graphGradMat_apply]

/-- The constant vector `1` lies in the left kernel of `(orientedGraphGradMat endpoints)ᵀ`. -/
theorem vecMul_one_transpose_orientedGraphGradMat {κ E : Type*} [Fintype κ] [DecidableEq κ]
    (endpoints : E → κ × κ) :
    (1 : κ → ℝ) ᵥ* (orientedGraphGradMat endpoints)ᵀ = 0 := by
  rw [Matrix.vecMul_transpose, orientedGraphGradMat_mulVec_one]

/-- The constant vector `1` lies in the left kernel of `(graphGradMat κ)ᵀ`. -/
theorem vecMul_one_transpose_graphGradMat (κ : Type*) [Fintype κ] [DecidableEq κ] :
    (1 : κ → ℝ) ᵥ* (graphGradMat κ)ᵀ = 0 := by
  rw [Matrix.vecMul_transpose, graphGradMat_mulVec_one]

/-- Whenever `delta0 *ᵥ 1 = 0`, summing `discreteMixedBalanceEq` against `1` annihilates the
internal flux term `(delta0ᵀ * M1) *ᵥ FHat` for every flux vector `FHat`. -/
theorem discreteMixedBalanceEq_total_conservation_of_mulVec_one {κ E : Type*}
    [Fintype κ] [Fintype E] {M0 : Matrix κ κ ℝ} {delta0 : Matrix E κ ℝ} {M1 : Matrix E E ℝ}
    {duDt : κ → ℝ} {FHat : E → ℝ} {fTheta : κ → ℝ}
    (hker : delta0 *ᵥ (1 : κ → ℝ) = 0)
    (hBal : discreteMixedBalanceEq M0 delta0 M1 duDt FHat fTheta) :
    (1 : κ → ℝ) ⬝ᵥ (M0 *ᵥ duDt) = (1 : κ → ℝ) ⬝ᵥ fTheta := by
  have h := congrArg ((1 : κ → ℝ) ⬝ᵥ ·) (discreteMixedBalanceEq_iff.mp hBal)
  have hflux : (1 : κ → ℝ) ⬝ᵥ ((delta0ᵀ * M1) *ᵥ FHat) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose, hker,
      Matrix.zero_vecMul, zero_dotProduct]
  rw [dotProduct_add, hflux, add_zero] at h
  exact h

/-- Global discrete conservation for `orientedGraphGradMat endpoints` and arbitrary `FHat`. -/
theorem discreteMixedBalanceEq_total_conservation {κ E : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype E] {M0 : Matrix κ κ ℝ} (endpoints : E → κ × κ)
    {M1 : Matrix E E ℝ} {duDt : κ → ℝ} {FHat : E → ℝ} {fTheta : κ → ℝ}
    (hBal : discreteMixedBalanceEq M0 (orientedGraphGradMat endpoints) M1 duDt FHat fTheta) :
    (1 : κ → ℝ) ⬝ᵥ (M0 *ᵥ duDt) = (1 : κ → ℝ) ⬝ᵥ fTheta :=
  discreteMixedBalanceEq_total_conservation_of_mulVec_one
    (orientedGraphGradMat_mulVec_one endpoints) hBal

/-- Under zero external forcing (`fTheta = 0`), the semidiscrete balance law conserves total mass
`(1 : κ → ℝ) ⬝ᵥ (M0 *ᵥ duDt) = 0` for arbitrary `FHat`. -/
theorem discreteMixedBalanceEq_total_conservation_zero_rhs {κ E : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype E] {M0 : Matrix κ κ ℝ} (endpoints : E → κ × κ)
    {M1 : Matrix E E ℝ} {duDt : κ → ℝ} {FHat : E → ℝ}
    (hBal : discreteMixedBalanceEq M0 (orientedGraphGradMat endpoints) M1 duDt FHat 0) :
    (1 : κ → ℝ) ⬝ᵥ (M0 *ᵥ duDt) = 0 := by
  simpa using discreteMixedBalanceEq_total_conservation endpoints hBal

/-- Global discrete conservation for the full ordered-pair graph gradient `graphGradMat κ`. -/
theorem discreteMixedBalanceEq_total_conservation_graphGradMat {κ : Type*}
    [Fintype κ] [DecidableEq κ] {M0 : Matrix κ κ ℝ} {M1 : Matrix (κ × κ) (κ × κ) ℝ}
    {duDt : κ → ℝ} {FHat : κ × κ → ℝ} {fTheta : κ → ℝ}
    (hBal : discreteMixedBalanceEq M0 (graphGradMat κ) M1 duDt FHat fTheta) :
    (1 : κ → ℝ) ⬝ᵥ (M0 *ᵥ duDt) = (1 : κ → ℝ) ⬝ᵥ fTheta :=
  discreteMixedBalanceEq_total_conservation_of_mulVec_one (graphGradMat_mulVec_one κ) hBal

/-- Without assuming invertibility of `M1`, the constitutive flux equation implies
`(delta0ᵀ * M1) *ᵥ FHat = -discreteSteadyOp delta0 M1 nnOp uHat`. -/
theorem discreteMixedFluxEq_mulVec_eq_neg_steadyOp {κ E : Type*} [Fintype κ] [Fintype E]
    {delta0 : Matrix E κ ℝ} {M1 : Matrix E E ℝ}
    {nnOp : (κ → ℝ) → (E → ℝ)} {uHat : κ → ℝ} {FHat : E → ℝ}
    (hFlux : discreteMixedFluxEq delta0 M1 nnOp uHat FHat) :
    (delta0ᵀ * M1) *ᵥ FHat = -discreteSteadyOp delta0 M1 nnOp uHat := by
  have hM1 : M1 *ᵥ FHat = -(M1 *ᵥ (delta0 *ᵥ uHat) + M1 *ᵥ nnOp uHat) := by
    have h0 := discreteMixedFluxEq_iff.mp hFlux
    ext e
    have he := congrFun h0 e
    simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at he ⊢
    linarith
  rw [← Matrix.mulVec_mulVec, hM1, Matrix.mulVec_neg, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, discreteSteadyOp_def]

/-- Eliminating `FHat` between `discreteMixedBalanceEq` and `discreteMixedFluxEq` without
invertibility of `M1` yields `M0 *ᵥ duDt - discreteSteadyOp delta0 M1 nnOp uHat = fTheta`. -/
theorem discreteMixed_semidiscrete_eliminates_flux {κ E : Type*} [Fintype κ] [Fintype E]
    {M0 : Matrix κ κ ℝ} {delta0 : Matrix E κ ℝ} {M1 : Matrix E E ℝ}
    {nnOp : (κ → ℝ) → (E → ℝ)} {duDt uHat : κ → ℝ} {FHat : E → ℝ} {fTheta : κ → ℝ}
    (hBal : discreteMixedBalanceEq M0 delta0 M1 duDt FHat fTheta)
    (hFlux : discreteMixedFluxEq delta0 M1 nnOp uHat FHat) :
    M0 *ᵥ duDt - discreteSteadyOp delta0 M1 nnOp uHat = fTheta := by
  have hb := discreteMixedBalanceEq_iff.mp hBal
  rw [discreteMixedFluxEq_mulVec_eq_neg_steadyOp hFlux, ← sub_eq_add_neg] at hb
  exact hb

/-- At steady state (`duDt = 0`), `discreteMixedBalanceEq` and `discreteMixedFluxEq` imply
`discreteSteadyOp delta0 M1 nnOp uHat = -fTheta`. -/
theorem discreteMixed_steady_eq_neg_rhs {κ E : Type*} [Fintype κ] [Fintype E]
    {M0 : Matrix κ κ ℝ} {delta0 : Matrix E κ ℝ} {M1 : Matrix E E ℝ}
    {nnOp : (κ → ℝ) → (E → ℝ)} {uHat : κ → ℝ} {FHat : E → ℝ} {fTheta : κ → ℝ}
    (hBal : discreteMixedBalanceEq M0 delta0 M1 0 FHat fTheta)
    (hFlux : discreteMixedFluxEq delta0 M1 nnOp uHat FHat) :
    discreteSteadyOp delta0 M1 nnOp uHat = -fTheta := by
  have h := discreteMixed_semidiscrete_eliminates_flux hBal hFlux
  rw [Matrix.mulVec_zero, zero_sub] at h
  exact neg_eq_iff_eq_neg.mp h

/-- When `M1` is invertible (`IsUnit M1`), `discreteMixedFluxEq delta0 M1 nnOp uHat FHat` holds if
and only if `FHat = -(delta0 *ᵥ uHat + nnOp uHat)`. -/
theorem discreteMixed_eliminates_flux {κ E : Type*} [Fintype κ] [Fintype E] [DecidableEq E]
    {delta0 : Matrix E κ ℝ} {M1 : Matrix E E ℝ} (hM1 : IsUnit M1)
    {nnOp : (κ → ℝ) → (E → ℝ)} {uHat : κ → ℝ} {FHat : E → ℝ} :
    discreteMixedFluxEq delta0 M1 nnOp uHat FHat ↔
      FHat = -(delta0 *ᵥ uHat + nnOp uHat) := by
  rw [discreteMixedFluxEq_iff]
  constructor
  · intro h
    have hsum : M1 *ᵥ (FHat + (delta0 *ᵥ uHat + nnOp uHat)) = 0 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_add, ← add_assoc]
      exact h
    have hdet : IsUnit M1.det := (Matrix.isUnit_iff_isUnit_det M1).mp hM1
    have hinv := congrArg (M1⁻¹ *ᵥ ·) hsum
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M1 hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    exact eq_neg_of_add_eq_zero_left hinv
  · intro h
    rw [h, Matrix.mulVec_neg, Matrix.mulVec_add]
    abel

/-- Coupled $N$-field global discrete conservation (`method.tex` lines 8–12 & 30): for any
coupled multi-field flux $\hat{F} \in \mathbb{R}^{E \times N}$, every conserved component
$f \in \mathrm{Fin}\,N$ satisfies $\mathbf{1}^\top \mathbf{M}_0 \dot{\hat{u}}_{(\cdot, f)} =
\mathbf{1}^\top \mathbf{f}_{\theta, (\cdot, f)}$. -/
theorem discreteMultiFieldBalanceEq_total_conservation {κ E : Type*} {N : ℕ}
    [Fintype κ] [DecidableEq κ] [Fintype E] {M0 : Matrix κ κ ℝ} (endpoints : E → κ × κ)
    {M1 : Matrix E E ℝ} {duDt : κ → Fin N → ℝ} {FHat : E → Fin N → ℝ}
    {fTheta : κ → Fin N → ℝ}
    (hBal : discreteMultiFieldBalanceEq M0 (orientedGraphGradMat endpoints) M1 duDt FHat fTheta)
    (f : Fin N) :
    (1 : κ → ℝ) ⬝ᵥ (M0 *ᵥ fun i ↦ duDt i f) =
      (1 : κ → ℝ) ⬝ᵥ fun i ↦ fTheta i f :=
  discreteMixedBalanceEq_total_conservation endpoints
    ((discreteMultiFieldBalanceEq_iff.mp hBal) f)

/-- Coupled $N$-field semidiscrete flux elimination (`method.tex` lines 30–41, `nonlinearity` and
`eq:discrete3`): for any coupled neural operator
$\mathcal{NN} : (\kappa \to \mathrm{Fin}\,N \to \mathbb{R}) \to (E \to \mathrm{Fin}\,N \to
\mathbb{R})$ without assuming invertibility of $\mathbf{M}_1$, `discreteMultiFieldBalanceEq` and
`discreteMultiFieldFluxEq` imply
$\mathbf{M}_0 \dot{\hat{u}}_{(\cdot, f)} - \mathcal{F}(\hat{u})_{(\cdot, f)} =
\mathbf{f}_{\theta, (\cdot, f)}$ for every component $f \in \mathrm{Fin}\,N$. -/
theorem discreteMultiField_semidiscrete_eliminates_flux {κ E : Type*} {N : ℕ}
    [Fintype κ] [Fintype E] {M0 : Matrix κ κ ℝ} {delta0 : Matrix E κ ℝ} {M1 : Matrix E E ℝ}
    {nnOp : (κ → Fin N → ℝ) → (E → Fin N → ℝ)}
    {duDt uHat : κ → Fin N → ℝ} {FHat : E → Fin N → ℝ} {fTheta : κ → Fin N → ℝ}
    (hBal : discreteMultiFieldBalanceEq M0 delta0 M1 duDt FHat fTheta)
    (hFlux : discreteMultiFieldFluxEq delta0 M1 nnOp uHat FHat) (f : Fin N) :
    M0 *ᵥ (fun i ↦ duDt i f) -
      (fun i ↦ discreteMultiFieldSteadyOp delta0 M1 nnOp uHat i f) =
        fun i ↦ fTheta i f := by
  let nnComp : (κ → ℝ) → (E → ℝ) := fun _ ↦ fun e ↦ nnOp uHat e f
  have hFlux_f : discreteMixedFluxEq delta0 M1 nnComp (fun i ↦ uHat i f) (fun e ↦ FHat e f) :=
    discreteMixedFluxEq_iff.mpr ((discreteMultiFieldFluxEq_iff.mp hFlux) f)
  have hElim := discreteMixed_semidiscrete_eliminates_flux
    ((discreteMultiFieldBalanceEq_iff.mp hBal) f) hFlux_f
  have hOp : discreteSteadyOp delta0 M1 nnComp (fun i ↦ uHat i f) =
      fun i ↦ discreteMultiFieldSteadyOp delta0 M1 nnOp uHat i f := by
    ext i
    simp [nnComp, discreteSteadyOp_apply, discreteMultiFieldSteadyOp_apply]
  rwa [hOp] at hElim

/-- At steady state (`duDt = 0`), the coupled $N$-field balance and constitutive flux equations
yield `discreteMultiFieldSteadyOp delta0 M1 nnOp uHat = -fTheta`. -/
theorem discreteMultiField_steady_eq_neg_rhs {κ E : Type*} {N : ℕ}
    [Fintype κ] [Fintype E] {M0 : Matrix κ κ ℝ} {delta0 : Matrix E κ ℝ} {M1 : Matrix E E ℝ}
    {nnOp : (κ → Fin N → ℝ) → (E → Fin N → ℝ)}
    {uHat : κ → Fin N → ℝ} {FHat : E → Fin N → ℝ} {fTheta : κ → Fin N → ℝ}
    (hBal : discreteMultiFieldBalanceEq M0 delta0 M1 0 FHat fTheta)
    (hFlux : discreteMultiFieldFluxEq delta0 M1 nnOp uHat FHat) :
    discreteMultiFieldSteadyOp delta0 M1 nnOp uHat = -fTheta := by
  ext i f
  have h := discreteMultiField_semidiscrete_eliminates_flux hBal hFlux f
  have hz : (fun j : κ ↦ (0 : κ → Fin N → ℝ) j f) = (0 : κ → ℝ) := rfl
  rw [hz, Matrix.mulVec_zero, zero_sub] at h
  have hi := congrFun h i
  simp only [Pi.neg_apply] at hi ⊢
  linarith

/-- When `IsUnit M1`, the coupled $N$-field constitutive equation holds if and only if
$\hat{F}_{e, f} = -((\delta_0 \hat{u}_{(\cdot, f)})_e + (\mathcal{NN}[\hat{u}])_{e, f})$ for all
$(e, f)$. -/
theorem discreteMultiField_eliminates_flux {κ E : Type*} {N : ℕ}
    [Fintype κ] [Fintype E] [DecidableEq E]
    {delta0 : Matrix E κ ℝ} {M1 : Matrix E E ℝ} (hM1 : IsUnit M1)
    {nnOp : (κ → Fin N → ℝ) → (E → Fin N → ℝ)}
    {uHat : κ → Fin N → ℝ} {FHat : E → Fin N → ℝ} :
    discreteMultiFieldFluxEq delta0 M1 nnOp uHat FHat ↔
      ∀ f : Fin N, (fun e ↦ FHat e f) =
        -((delta0 *ᵥ fun i ↦ uHat i f) + fun e ↦ nnOp uHat e f) := by
  rw [discreteMultiFieldFluxEq_iff]
  refine forall_congr' fun f ↦ ?_
  let nnComp : (κ → ℝ) → (E → ℝ) := fun _ ↦ fun e ↦ nnOp uHat e f
  simpa [nnComp, discreteMixedFluxEq_iff] using
    (discreteMixed_eliminates_flux (κ := κ) (E := E) hM1 (delta0 := delta0) (nnOp := nnComp)
      (uHat := fun i ↦ uHat i f) (FHat := fun e ↦ FHat e f))

end DiscreteConservationAndElimination

/-! ### 2. Equality-Constrained QP Lagrangian, KKT Stationarity, and Adjoint Sensitivity -/

section ConstrainedQPKKT

/-- Quadratic point-cloud reconstruction loss
$J(\hat{u}, \theta) = \frac{1}{2} \sum_{d \in D} (\langle \hat{u}, \psi_0(\theta, d) \rangle -
u^{\mathrm{target}}(d))^2$. -/
def qpDataLoss {κ D Θ : Type*} [Fintype κ] [Fintype D]
    (psi0 : Θ → D → EuclideanSpace ℝ κ) (uTarget : D → ℝ)
    (uHat : EuclideanSpace ℝ κ) (theta : Θ) : ℝ :=
  (1 / 2 : ℝ) * ∑ d : D, (⟪uHat, psi0 theta d⟫_ℝ - uTarget d) ^ 2

@[simp, grind =]
lemma qpDataLoss_apply {κ D Θ : Type*} [Fintype κ] [Fintype D]
    (psi0 : Θ → D → EuclideanSpace ℝ κ) (uTarget : D → ℝ)
    (uHat : EuclideanSpace ℝ κ) (theta : Θ) :
    qpDataLoss psi0 uTarget uHat theta =
      (1 / 2 : ℝ) * ∑ d : D, (⟪uHat, psi0 theta d⟫_ℝ - uTarget d) ^ 2 := by
  rw [qpDataLoss]

lemma qpDataLoss_def {κ D Θ : Type*} [Fintype κ] [Fintype D]
    (psi0 : Θ → D → EuclideanSpace ℝ κ) (uTarget : D → ℝ) :
    qpDataLoss psi0 uTarget =
      fun uHat theta ↦ (1 / 2 : ℝ) * ∑ d : D, (⟪uHat, psi0 theta d⟫_ℝ - uTarget d) ^ 2 := by
  ext uHat theta
  rw [qpDataLoss]

private lemma hasFDerivAt_half_sum_sq_sub {E D : Type*} [Fintype D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : D → E → ℝ} {dg : D → (E →L[ℝ] ℝ)} (uTarget : D → ℝ) {z : E}
    (hg : ∀ d : D, HasFDerivAt (g d) (dg d) z) :
    HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * ∑ d : D, (g d w - uTarget d) ^ 2)
      (∑ d : D, (g d z - uTarget d) • dg d) z := by
  have hsum : HasFDerivAt (fun w ↦ ∑ d : D, (g d w - uTarget d) ^ 2)
      (∑ d : D, ((2 : ℕ) • (g d z - uTarget d) ^ (2 - 1)) • dg d) z :=
    (HasFDerivAt.sum fun d _ ↦ ((hg d).sub_const (uTarget d)).pow 2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦
        (Finset.sum_apply w Finset.univ fun d y ↦ (g d y - uTarget d) ^ 2).symm)
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

/-- Fréchet derivative of `constrainedQPLagrangian` with respect to `lam`, represented via
`InnerProductSpace.toDual` by the forward residual `FOp theta uHat - fTheta theta`. -/
theorem hasFDerivAt_constrainedQPLagrangian_lam {κ D Θ : Type*} [Fintype κ] [Fintype D]
    (psi0 : Θ → D → EuclideanSpace ℝ κ) (uTarget : D → ℝ)
    (FOp : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (fTheta : Θ → EuclideanSpace ℝ κ)
    (uHat lam : EuclideanSpace ℝ κ) (theta : Θ) :
    HasFDerivAt
      (fun l ↦ constrainedQPLagrangian psi0 uTarget FOp fTheta uHat l theta)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (FOp theta uHat - fTheta theta)) lam := by
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (FOp theta uHat - fTheta theta)
  have hlin : HasFDerivAt (fun l : EuclideanSpace ℝ κ ↦ ⟪l, FOp theta uHat - fTheta theta⟫_ℝ) L
      lam := by
    have heq : (fun l : EuclideanSpace ℝ κ ↦ ⟪l, FOp theta uHat - fTheta theta⟫_ℝ) = L := by
      ext l
      rw [real_inner_comm]
      rfl
    rw [heq]
    exact L.hasFDerivAt
  have hsum := ((hasFDerivAt_const _ lam).add hlin).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun l ↦
      constrainedQPLagrangian_apply psi0 uTarget FOp fTheta uHat l theta)
  rw [zero_add] at hsum
  exact hsum

/-- Multiplier stationarity `fderiv ... lam = 0` holds if and only if the forward PDE constraint
`FOp theta uHat = fTheta theta` is satisfied. -/
theorem kkt_lam_iff_forward_eq {κ D Θ : Type*} [Fintype κ] [Fintype D]
    (psi0 : Θ → D → EuclideanSpace ℝ κ) (uTarget : D → ℝ)
    (FOp : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (fTheta : Θ → EuclideanSpace ℝ κ)
    (uHat lam : EuclideanSpace ℝ κ) (theta : Θ) :
    fderiv ℝ (fun l ↦ constrainedQPLagrangian psi0 uTarget FOp fTheta uHat l theta) lam = 0 ↔
      FOp theta uHat = fTheta theta := by
  rw [(hasFDerivAt_constrainedQPLagrangian_lam psi0 uTarget FOp fTheta uHat lam theta).fderiv,
    map_eq_zero_iff _ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)).injective, sub_eq_zero]

/-- Fréchet derivative of `qpDataLoss` with respect to `uHat`. -/
theorem hasFDerivAt_qpDataLoss_uHat {κ D Θ : Type*} [Fintype κ] [Fintype D]
    (psi0 : Θ → D → EuclideanSpace ℝ κ) (uTarget : D → ℝ)
    (uHat : EuclideanSpace ℝ κ) (theta : Θ) :
    HasFDerivAt (fun u ↦ qpDataLoss psi0 uTarget u theta)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)
        (∑ d : D, (⟪uHat, psi0 theta d⟫_ℝ - uTarget d) • psi0 theta d)) uHat := by
  have hd : ∀ d : D, HasFDerivAt (fun u : EuclideanSpace ℝ κ ↦ ⟪u, psi0 theta d⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (psi0 theta d)) uHat := by
    intro d
    have heq : (fun u : EuclideanSpace ℝ κ ↦ ⟪u, psi0 theta d⟫_ℝ) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (psi0 theta d) := by
      ext u
      rw [real_inner_comm]
      rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (psi0 theta d)).hasFDerivAt
  refine ((hasFDerivAt_half_sum_sq_sub uTarget hd).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ qpDataLoss_apply psi0 uTarget u theta)).congr_fderiv ?_
  ext v
  simp [map_sum, map_smul]

/-- Fréchet derivative of `constrainedQPLagrangian` with respect to `uHat`, represented via
`InnerProductSpace.toDual` by `(∑ d, (⟪uHat, psi0 theta d⟫_ℝ - uTarget d) • psi0 theta d) +
DF.adjoint lam`. -/
theorem hasFDerivAt_constrainedQPLagrangian_uHat {κ D Θ : Type*} [Fintype κ] [Fintype D]
    (psi0 : Θ → D → EuclideanSpace ℝ κ) (uTarget : D → ℝ)
    {FOp : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    (fTheta : Θ → EuclideanSpace ℝ κ)
    {uHat : EuclideanSpace ℝ κ} (lam : EuclideanSpace ℝ κ) {theta : Θ}
    {DF : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ}
    (hDF : HasFDerivAt (FOp theta) DF uHat) :
    HasFDerivAt
      (fun u ↦ constrainedQPLagrangian psi0 uTarget FOp fTheta u lam theta)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)
        ((∑ d : D, (⟪uHat, psi0 theta d⟫_ℝ - uTarget d) • psi0 theta d) + DF.adjoint lam))
      uHat := by
  have hdata := hasFDerivAt_qpDataLoss_uHat psi0 uTarget uHat theta
  let Llam := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) lam
  have hpen : HasFDerivAt
      (fun u : EuclideanSpace ℝ κ ↦ ⟪lam, FOp theta u - fTheta theta⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (DF.adjoint lam)) uHat := by
    refine (Llam.hasFDerivAt.comp uHat (hDF.sub_const (fTheta theta))).congr_fderiv ?_
    ext v
    change ⟪lam, DF v⟫_ℝ = ⟪DF.adjoint lam, v⟫_ℝ
    exact (ContinuousLinearMap.adjoint_inner_left DF v lam).symm
  have htot : HasFDerivAt
      (fun u ↦ constrainedQPLagrangian psi0 uTarget FOp fTheta u lam theta)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)
          (∑ d : D, (⟪uHat, psi0 theta d⟫_ℝ - uTarget d) • psi0 theta d) +
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (DF.adjoint lam)) uHat :=
    (hdata.add hpen).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by
        change constrainedQPLagrangian psi0 uTarget FOp fTheta u lam theta =
          qpDataLoss psi0 uTarget u theta + ⟪lam, FOp theta u - fTheta theta⟫_ℝ
        rw [constrainedQPLagrangian_apply, qpDataLoss_apply])
  exact htot.congr_fderiv (map_add _ _ _).symm

/-- State stationarity `fderiv ... uHat = 0` holds if and only if `lam` satisfies the discrete
adjoint equation
`DF.adjoint lam = -∑ d : D, (⟪uHat, psi0 theta d⟫_ℝ - uTarget d) • psi0 theta d`. -/
theorem kkt_uHat_iff_adjoint_eq {κ D Θ : Type*} [Fintype κ] [Fintype D]
    (psi0 : Θ → D → EuclideanSpace ℝ κ) (uTarget : D → ℝ)
    {FOp : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    (fTheta : Θ → EuclideanSpace ℝ κ)
    {uHat : EuclideanSpace ℝ κ} (lam : EuclideanSpace ℝ κ) {theta : Θ}
    {DF : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ}
    (hDF : HasFDerivAt (FOp theta) DF uHat) :
    fderiv ℝ (fun u ↦ constrainedQPLagrangian psi0 uTarget FOp fTheta u lam theta) uHat = 0 ↔
      DF.adjoint lam = -∑ d : D, (⟪uHat, psi0 theta d⟫_ℝ - uTarget d) • psi0 theta d := by
  rw [(hasFDerivAt_constrainedQPLagrangian_uHat psi0 uTarget fTheta lam hDF).fderiv,
    map_eq_zero_iff _ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)).injective,
    add_comm, add_eq_zero_iff_eq_neg]

/-- Joint KKT stationarity in `(lam, uHat)` is equivalent to the coupled forward-adjoint system. -/
theorem kkt_uHat_and_lam_iff_forwardAdjoint {κ D Θ : Type*} [Fintype κ] [Fintype D]
    (psi0 : Θ → D → EuclideanSpace ℝ κ) (uTarget : D → ℝ)
    {FOp : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    (fTheta : Θ → EuclideanSpace ℝ κ)
    {uHat : EuclideanSpace ℝ κ} (lam : EuclideanSpace ℝ κ) {theta : Θ}
    {DF : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ}
    (hDF : HasFDerivAt (FOp theta) DF uHat) :
    (fderiv ℝ (fun l ↦ constrainedQPLagrangian psi0 uTarget FOp fTheta uHat l theta) lam = 0 ∧
      fderiv ℝ (fun u ↦ constrainedQPLagrangian psi0 uTarget FOp fTheta u lam theta) uHat = 0) ↔
      (FOp theta uHat = fTheta theta ∧
        DF.adjoint lam = -∑ d : D, (⟪uHat, psi0 theta d⟫_ℝ - uTarget d) • psi0 theta d) :=
  and_congr (kkt_lam_iff_forward_eq psi0 uTarget FOp fTheta uHat lam theta)
    (kkt_uHat_iff_adjoint_eq psi0 uTarget fTheta lam hDF)

/-- Partial Fréchet derivative functional $\partial_\theta \mathcal{L}(\hat{u}, \lambda, \theta)$
of `constrainedQPLagrangian` with respect to `theta : Θ`. -/
def constrainedQPLagrangianThetaDeriv {κ D Θ : Type*} [Fintype κ] [Fintype D]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (psi0 : Θ → D → EuclideanSpace ℝ κ) (uTarget : D → ℝ)
    (uHat lam : EuclideanSpace ℝ κ) (theta : Θ)
    (Dpsi0 : D → (Θ →L[ℝ] EuclideanSpace ℝ κ))
    (DF_theta Df_theta : Θ →L[ℝ] EuclideanSpace ℝ κ) : Θ →L[ℝ] ℝ :=
  (∑ d : D, (⟪uHat, psi0 theta d⟫_ℝ - uTarget d) •
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) uHat).comp (Dpsi0 d))) +
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) lam).comp (DF_theta - Df_theta)

@[simp, grind =]
lemma constrainedQPLagrangianThetaDeriv_apply {κ D Θ : Type*} [Fintype κ] [Fintype D]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (psi0 : Θ → D → EuclideanSpace ℝ κ) (uTarget : D → ℝ)
    (uHat lam : EuclideanSpace ℝ κ) (theta : Θ)
    (Dpsi0 : D → (Θ →L[ℝ] EuclideanSpace ℝ κ))
    (DF_theta Df_theta : Θ →L[ℝ] EuclideanSpace ℝ κ) (dtheta : Θ) :
    constrainedQPLagrangianThetaDeriv psi0 uTarget uHat lam theta Dpsi0 DF_theta Df_theta dtheta =
      (∑ d : D, (⟪uHat, psi0 theta d⟫_ℝ - uTarget d) * ⟪uHat, Dpsi0 d dtheta⟫_ℝ) +
        ⟪lam, (DF_theta - Df_theta) dtheta⟫_ℝ := by
  simp [constrainedQPLagrangianThetaDeriv, inner_sub_right]

lemma constrainedQPLagrangianThetaDeriv_def {κ D Θ : Type*} [Fintype κ] [Fintype D]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (psi0 : Θ → D → EuclideanSpace ℝ κ) (uTarget : D → ℝ)
    (uHat lam : EuclideanSpace ℝ κ) (theta : Θ)
    (Dpsi0 : D → (Θ →L[ℝ] EuclideanSpace ℝ κ))
    (DF_theta Df_theta : Θ →L[ℝ] EuclideanSpace ℝ κ) :
    constrainedQPLagrangianThetaDeriv psi0 uTarget uHat lam theta Dpsi0 DF_theta Df_theta =
      (∑ d : D, (⟪uHat, psi0 theta d⟫_ℝ - uTarget d) •
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) uHat).comp (Dpsi0 d))) +
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) lam).comp (DF_theta - Df_theta) := by
  rw [constrainedQPLagrangianThetaDeriv]

/-- Partial Fréchet derivative of `constrainedQPLagrangian` with respect to `theta : Θ`. -/
theorem hasFDerivAt_constrainedQPLagrangian_theta {κ D Θ : Type*} [Fintype κ] [Fintype D]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {psi0 : Θ → D → EuclideanSpace ℝ κ} (uTarget : D → ℝ)
    {FOp : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {fTheta : Θ → EuclideanSpace ℝ κ}
    (uHat lam : EuclideanSpace ℝ κ) {theta : Θ}
    {Dpsi0 : D → (Θ →L[ℝ] EuclideanSpace ℝ κ)}
    {DF_theta Df_theta : Θ →L[ℝ] EuclideanSpace ℝ κ}
    (hPsi : ∀ d : D, HasFDerivAt (fun t ↦ psi0 t d) (Dpsi0 d) theta)
    (hFOp : HasFDerivAt (fun t ↦ FOp t uHat) DF_theta theta)
    (hf : HasFDerivAt fTheta Df_theta theta) :
    HasFDerivAt
      (fun t ↦ constrainedQPLagrangian psi0 uTarget FOp fTheta uHat lam t)
      (constrainedQPLagrangianThetaDeriv psi0 uTarget uHat lam theta Dpsi0 DF_theta Df_theta)
      theta := by
  let Lu := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) uHat
  let Llam := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) lam
  have hdata := hasFDerivAt_half_sum_sq_sub uTarget (fun d ↦ Lu.hasFDerivAt.comp theta (hPsi d))
  have hpen : HasFDerivAt (fun t : Θ ↦ ⟪lam, FOp t uHat - fTheta t⟫_ℝ)
      (Llam.comp (DF_theta - Df_theta)) theta :=
    Llam.hasFDerivAt.comp theta (hFOp.sub hf)
  rw [constrainedQPLagrangianThetaDeriv_def]
  exact (hdata.add hpen).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦
      constrainedQPLagrangian_apply psi0 uTarget FOp fTheta uHat lam t)

/-- Adjoint-state sensitivity theorem: if `uSol : Θ → EuclideanSpace ℝ κ` locally satisfies
`FOp t (uSol t) = fTheta t` near `theta` and `lam` solves the discrete adjoint equation at
`uSol theta`, then the total Fréchet derivative of the reduced objective
`t ↦ qpDataLoss psi0 uTarget (uSol t) t` at `theta` equals `constrainedQPLagrangianThetaDeriv`
without requiring `Du`. -/
theorem hasFDerivAt_reducedQPLoss_eq_theta_lagrangian {κ D Θ : Type*} [Fintype κ] [Fintype D]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {psi0 : Θ → D → EuclideanSpace ℝ κ} (uTarget : D → ℝ)
    {FOp : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {fTheta : Θ → EuclideanSpace ℝ κ}
    {uSol : Θ → EuclideanSpace ℝ κ} {lam : EuclideanSpace ℝ κ} {theta : Θ}
    {Du : Θ →L[ℝ] EuclideanSpace ℝ κ}
    {Dpsi0 : D → (Θ →L[ℝ] EuclideanSpace ℝ κ)}
    {DF_theta Df_theta : Θ →L[ℝ] EuclideanSpace ℝ κ}
    {DF_u : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ}
    (hSol : (fun t ↦ FOp t (uSol t)) =ᶠ[nhds theta] fTheta)
    (hu : HasFDerivAt uSol Du theta)
    (hPsi : ∀ d : D, HasFDerivAt (fun t ↦ psi0 t d) (Dpsi0 d) theta)
    (hFOp : HasFDerivAt (fun p : Θ × EuclideanSpace ℝ κ ↦ FOp p.1 p.2)
      (DF_theta.coprod DF_u) (theta, uSol theta))
    (hf : HasFDerivAt fTheta Df_theta theta)
    (hadj : DF_u.adjoint lam =
      -∑ d : D, (⟪uSol theta, psi0 theta d⟫_ℝ - uTarget d) • psi0 theta d) :
    HasFDerivAt (fun t ↦ qpDataLoss psi0 uTarget (uSol t) t)
      (constrainedQPLagrangianThetaDeriv psi0 uTarget (uSol theta) lam theta
        Dpsi0 DF_theta Df_theta) theta := by
  have hp := hFOp.comp theta ((hasFDerivAt_id theta).prodMk hu)
  have hFcomp : HasFDerivAt (fun t : Θ ↦ FOp t (uSol t)) (DF_theta + DF_u.comp Du) theta :=
    hp.congr_fderiv (by ext v i; simp)
  have hlinEq : DF_theta + DF_u.comp Du = Df_theta :=
    hFcomp.unique (hf.congr_of_eventuallyEq hSol)
  have hinner : ∀ d : D, HasFDerivAt (fun t : Θ ↦ ⟪uSol t, psi0 t d⟫_ℝ)
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (psi0 theta d)).comp Du) +
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (uSol theta)).comp (Dpsi0 d))) theta := by
    intro d
    refine (hu.inner ℝ (hPsi d)).congr_fderiv ?_
    ext v
    simp [fderivInnerCLM, real_inner_comm, add_comm]
  have hred := (hasFDerivAt_half_sum_sq_sub uTarget hinner).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ qpDataLoss_apply psi0 uTarget (uSol t) t)
  refine hred.congr_fderiv ?_
  ext v
  have hDu : DF_u (Du v) = (Df_theta - DF_theta) v := by
    have hv := congrArg (fun L : Θ →L[ℝ] EuclideanSpace ℝ κ ↦ L v) hlinEq
    simp only [FunLike.coe_add, ContinuousLinearMap.coe_comp, Pi.add_apply,
      Function.comp_apply] at hv
    rw [FunLike.coe_sub, Pi.sub_apply, ← hv, add_sub_cancel_left]
  have hadj_inner :
      ∑ d : D, (⟪uSol theta, psi0 theta d⟫_ℝ - uTarget d) * ⟪psi0 theta d, Du v⟫_ℝ =
        ⟪lam, (DF_theta - Df_theta) v⟫_ℝ := by
    calc
      ∑ d : D, (⟪uSol theta, psi0 theta d⟫_ℝ - uTarget d) * ⟪psi0 theta d, Du v⟫_ℝ
        = ⟪∑ d : D, (⟪uSol theta, psi0 theta d⟫_ℝ - uTarget d) • psi0 theta d, Du v⟫_ℝ := by
          rw [sum_inner]
          exact Finset.sum_congr rfl fun d _ ↦ (real_inner_smul_left _ _ _).symm
      _ = ⟪-DF_u.adjoint lam, Du v⟫_ℝ := by rw [hadj, neg_neg]
      _ = -⟪lam, DF_u (Du v)⟫_ℝ := by
          rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪lam, (DF_theta - Df_theta) v⟫_ℝ := by
          rw [hDu, ← inner_neg_right]
          congr 1
          simp only [FunLike.coe_sub, Pi.sub_apply, neg_sub]
  simp only [constrainedQPLagrangianThetaDeriv_apply, FunLike.coe_sum,
    FunLike.coe_smul, FunLike.coe_add, ContinuousLinearMap.coe_comp,
    Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Function.comp_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  rw [← hadj_inner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

/-- Equality of `fderiv` between the reduced objective `t ↦ qpDataLoss psi0 uTarget (uSol t) t`
and the partial `Θ`-derivative of `constrainedQPLagrangian` at `(uSol theta, lam, theta)`. -/
theorem fderiv_reducedQPLoss_eq_fderiv_constrainedQPLagrangian_theta {κ D Θ : Type*}
    [Fintype κ] [Fintype D] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {psi0 : Θ → D → EuclideanSpace ℝ κ} (uTarget : D → ℝ)
    {FOp : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {fTheta : Θ → EuclideanSpace ℝ κ}
    {uSol : Θ → EuclideanSpace ℝ κ} {lam : EuclideanSpace ℝ κ} {theta : Θ}
    {Du : Θ →L[ℝ] EuclideanSpace ℝ κ}
    {Dpsi0 : D → (Θ →L[ℝ] EuclideanSpace ℝ κ)}
    {DF_theta Df_theta : Θ →L[ℝ] EuclideanSpace ℝ κ}
    {DF_u : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ}
    (hSol : ∀ t : Θ, FOp t (uSol t) = fTheta t)
    (hu : HasFDerivAt uSol Du theta)
    (hPsi : ∀ d : D, HasFDerivAt (fun t ↦ psi0 t d) (Dpsi0 d) theta)
    (hFOp : HasFDerivAt (fun p : Θ × EuclideanSpace ℝ κ ↦ FOp p.1 p.2)
      (DF_theta.coprod DF_u) (theta, uSol theta))
    (hf : HasFDerivAt fTheta Df_theta theta)
    (hadj : DF_u.adjoint lam =
      -∑ d : D, (⟪uSol theta, psi0 theta d⟫_ℝ - uTarget d) • psi0 theta d) :
    fderiv ℝ (fun t ↦ qpDataLoss psi0 uTarget (uSol t) t) theta =
      fderiv ℝ
        (fun t ↦ constrainedQPLagrangian psi0 uTarget FOp fTheta (uSol theta) lam t) theta := by
  have hid : HasFDerivAt (fun t : Θ ↦ t) (ContinuousLinearMap.id ℝ Θ) theta :=
    hasFDerivAt_id theta
  have hp := hFOp.comp theta (hid.prodMk (hasFDerivAt_const (uSol theta) theta))
  have hF_theta : HasFDerivAt (fun t : Θ ↦ FOp t (uSol theta)) DF_theta theta :=
    hp.congr_fderiv (by ext v i; simp)
  rw [(hasFDerivAt_reducedQPLoss_eq_theta_lagrangian uTarget
      (Filter.Eventually.of_forall hSol) hu hPsi hFOp hf hadj).fderiv,
    (hasFDerivAt_constrainedQPLagrangian_theta uTarget (uSol theta) lam hPsi hF_theta hf).fderiv]

end ConstrainedQPKKT

/-! ### 3. Conditional Transformer Architecture Properties -/

section ConditionalTransformerProperties

private lemma multiHeadAttention_fullMask_hetero_congr {h d_model d_k d_v m₁ m₂ n_z : ℕ}
    (M : NeuralNetwork.MultiHeadAttention h d_model d_k d_v)
    (Z : Fin n_z → Fin d_model → ℝ)
    {Q₁ : Fin m₁ → Fin d_model → ℝ} {Q₂ : Fin m₂ → Fin d_model → ℝ}
    {i₁ : Fin m₁} {i₂ : Fin m₂} (hQ : Q₁ i₁ = Q₂ i₂) :
    M.eval (NeuralNetwork.fullMask m₁ n_z) Q₁ Z i₁ =
      M.eval (NeuralNetwork.fullMask m₂ n_z) Q₂ Z i₂ := by
  rw [NeuralNetwork.MultiHeadAttention.eval_def, NeuralNetwork.MultiHeadAttention.eval_def]
  dsimp only
  congr 1
  ext r
  rw [NeuralNetwork.MultiHeadAttention.concatHeads_apply,
    NeuralNetwork.MultiHeadAttention.concatHeads_apply,
    NeuralNetwork.AttentionHead.eval_apply, NeuralNetwork.AttentionHead.eval_apply,
    NeuralNetwork.scaledDotProductAttention_apply, NeuralNetwork.scaledDotProductAttention_apply,
    NeuralNetwork.fullMask_def, NeuralNetwork.fullMask_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [NeuralNetwork.attentionWeights_def, NeuralNetwork.attentionWeights_def,
    NeuralNetwork.fullMask_def, NeuralNetwork.fullMask_def, hQ]

namespace CrossAttnBlock

variable {h d_model d_k d_v d_ff : ℕ}

/-- Heterogeneous batch-size token locality of `B.eval`: query token `i₁` in batch size `m₁` and
query token `i₂` in batch size `m₂` produce identical outputs whenever `Q₁ i₁ = Q₂ i₂`. -/
theorem eval_hetero_row_congr (B : CrossAttnBlock h d_model d_k d_v d_ff)
    (act : ℝ → ℝ) (eps : ℝ) {m₁ m₂ n_z : ℕ} (Z : Fin n_z → Fin d_model → ℝ)
    {Q₁ : Fin m₁ → Fin d_model → ℝ} {Q₂ : Fin m₂ → Fin d_model → ℝ}
    {i₁ : Fin m₁} {i₂ : Fin m₂} (hQ : Q₁ i₁ = Q₂ i₂) :
    B.eval act eps Z Q₁ i₁ = B.eval act eps Z Q₂ i₂ := by
  have hsub : B.attnSublayer eps Z Q₁ i₁ = B.attnSublayer eps Z Q₂ i₂ := by
    rw [B.attnSublayer_apply, B.attnSublayer_apply, hQ,
      multiHeadAttention_fullMask_hetero_congr B.crossAttn Z hQ]
  rw [B.eval_apply, B.eval_apply, hsub]

/-- Because `CrossAttnBlock` has no self-attention sublayer, output row `i` depends on `Q` only
through `Q i`. -/
theorem eval_row_congr (B : CrossAttnBlock h d_model d_k d_v d_ff)
    (act : ℝ → ℝ) (eps : ℝ) {m n_z : ℕ} (Z : Fin n_z → Fin d_model → ℝ)
    {Q₁ Q₂ : Fin m → Fin d_model → ℝ} {i : Fin m} (hQ : Q₁ i = Q₂ i) :
    B.eval act eps Z Q₁ i = B.eval act eps Z Q₂ i :=
  B.eval_hetero_row_congr act eps Z hQ

/-- Heterogeneous batch-size token locality of `evalStack`. -/
theorem evalStack_hetero_row_congr (blocks : List (CrossAttnBlock h d_model d_k d_v d_ff))
    (act : ℝ → ℝ) (eps : ℝ) {m₁ m₂ n_z : ℕ} (Z : Fin n_z → Fin d_model → ℝ)
    {Q₁ : Fin m₁ → Fin d_model → ℝ} {Q₂ : Fin m₂ → Fin d_model → ℝ}
    {i₁ : Fin m₁} {i₂ : Fin m₂} (hQ : Q₁ i₁ = Q₂ i₂) :
    evalStack blocks act eps Z Q₁ i₁ = evalStack blocks act eps Z Q₂ i₂ := by
  induction blocks generalizing Q₁ Q₂ with
  | nil => rw [evalStack_nil, evalStack_nil, hQ]
  | cons B rest ih =>
      rw [evalStack_cons, evalStack_cons]
      exact ih (B.eval_hetero_row_congr act eps Z hQ)

/-- Tokenwise query decoupling for stacked `CrossAttnBlock` layers: row `i` depends on `Q` only
through `Q i`. -/
theorem evalStack_row_congr (blocks : List (CrossAttnBlock h d_model d_k d_v d_ff))
    (act : ℝ → ℝ) (eps : ℝ) {m n_z : ℕ} (Z : Fin n_z → Fin d_model → ℝ)
    {Q₁ Q₂ : Fin m → Fin d_model → ℝ} {i : Fin m} (hQ : Q₁ i = Q₂ i) :
    evalStack blocks act eps Z Q₁ i = evalStack blocks act eps Z Q₂ i :=
  evalStack_hetero_row_congr blocks act eps Z hQ

/-- Joint `ContDiff ℝ r` smoothness of `B.attnSublayer eps` in `(Z, Q)` whenever `0 < eps` and
`0 < n_z`. -/
theorem contDiff_attnSublayer (B : CrossAttnBlock h d_model d_k d_v d_ff)
    {m n_z : ℕ} {eps : ℝ} (heps : 0 < eps) (hn_z : 0 < n_z) {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun p : (Fin n_z → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦
      B.attnSublayer eps p.1 p.2) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have heq : (fun p : (Fin n_z → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦
      B.attnSublayer eps p.1 p.2 i) =
    fun p ↦ NeuralNetwork.residualSublayer B.norm1 eps (p.2 i)
      (B.crossAttn.eval (NeuralNetwork.fullMask m n_z) p.2 p.1 i) :=
    funext fun p ↦ B.attnSublayer_apply eps p.1 p.2 i
  rw [heq]
  have hq : ContDiff ℝ r
      (fun p : (Fin n_z → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦ p.2 i) :=
    (contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) i).comp contDiff_snd
  have hswap : ContDiff ℝ r
      (fun p : (Fin n_z → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦ (p.2, p.1)) :=
    contDiff_snd.prodMk contDiff_fst
  have hattn : ContDiff ℝ r
      (fun p : (Fin n_z → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦
        B.crossAttn.eval (NeuralNetwork.fullMask m n_z) p.2 p.1 i) :=
    (B.crossAttn.contDiff_eval_row (NeuralNetwork.fullMask_nonempty hn_z i)).comp
      (f := fun p : (Fin n_z → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦ (p.2, p.1)) hswap
  exact (NeuralNetwork.contDiff_residualSublayer B.norm1 heps).comp
    (f := fun p : (Fin n_z → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦
      (p.2 i, B.crossAttn.eval (NeuralNetwork.fullMask m n_z) p.2 p.1 i))
    (hq.prodMk hattn)

/-- Joint `ContDiff ℝ r` smoothness of `B.eval act eps` in `(Z, Q)` whenever `act` is `C^r`,
`0 < eps`, and `0 < n_z`. -/
theorem contDiff_eval (B : CrossAttnBlock h d_model d_k d_v d_ff)
    {m n_z : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hn_z : 0 < n_z) :
    ContDiff ℝ r (fun p : (Fin n_z → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦
      B.eval act eps p.1 p.2) := by
  have hsub := B.contDiff_attnSublayer (m := m) (r := r) heps hn_z
  refine contDiff_pi.mpr fun i ↦ ?_
  have heq : (fun p : (Fin n_z → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦
      B.eval act eps p.1 p.2 i) =
    fun p ↦ NeuralNetwork.residualSublayer B.norm2 eps (B.attnSublayer eps p.1 p.2 i)
      (B.ffn.eval act (B.attnSublayer eps p.1 p.2 i)) :=
    funext fun p ↦ B.eval_apply act eps p.1 p.2 i
  rw [heq]
  have hsub_i : ContDiff ℝ r
      (fun p : (Fin n_z → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦
        B.attnSublayer eps p.1 p.2 i) :=
    (contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) i).comp hsub
  have hffn_i : ContDiff ℝ r
      (fun p : (Fin n_z → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦
        B.ffn.eval act (B.attnSublayer eps p.1 p.2 i)) :=
    (B.ffn.contDiff_eval ha).comp hsub_i
  exact (NeuralNetwork.contDiff_residualSublayer B.norm2 heps).comp
    (f := fun p : (Fin n_z → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦
      (B.attnSublayer eps p.1 p.2 i, B.ffn.eval act (B.attnSublayer eps p.1 p.2 i)))
    (hsub_i.prodMk hffn_i)

/-- Joint `ContDiff ℝ r` smoothness of `evalStack blocks act eps` in `(Z, Q)` whenever `act` is
`C^r`, `0 < eps`, and `0 < n_z`. -/
theorem contDiff_evalStack (blocks : List (CrossAttnBlock h d_model d_k d_v d_ff))
    {m n_z : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hn_z : 0 < n_z) :
    ContDiff ℝ r (fun p : (Fin n_z → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦
      evalStack blocks act eps p.1 p.2) := by
  induction blocks with
  | nil =>
      have heq : (fun p : (Fin n_z → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦
          evalStack ([] : List (CrossAttnBlock h d_model d_k d_v d_ff)) act eps p.1 p.2) =
        Prod.snd := funext fun p ↦ evalStack_nil act eps p.1 p.2
      rw [heq]
      exact contDiff_snd
  | cons B rest ih =>
      have heq : (fun p : (Fin n_z → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦
          evalStack (B :: rest) act eps p.1 p.2) =
        fun p ↦ evalStack rest act eps p.1 (B.eval act eps p.1 p.2) :=
        funext fun p ↦ evalStack_cons B rest act eps p.1 p.2
      rw [heq]
      exact ih.comp (contDiff_fst.prodMk (B.contDiff_eval ha heps hn_z))

end CrossAttnBlock

namespace CrossAttnTransformer

variable {d_in d_z d_out d_model h d_k d_v d_ff : ℕ}

/-- Discretization/mesh independence of `CrossAttnTransformer`: evaluating a batch of `m` query
points `X` at index `i` coincides identically with evaluating `evalPoint` at `X i`. -/
theorem evalBatch_eq_evalPoint
    (T : CrossAttnTransformer d_in d_z d_out d_model h d_k d_v d_ff)
    (act : ℝ → ℝ) (eps : ℝ) {m n_z : ℕ}
    (Z : Fin n_z → Fin d_z → ℝ) (X : Fin m → Fin d_in → ℝ) (i : Fin m) :
    T.evalBatch act eps Z X i = T.evalPoint act eps Z (X i) := by
  rw [T.evalPoint_def, T.evalBatch_def, T.evalBatch_def]
  dsimp only
  congr 1
  exact CrossAttnBlock.evalStack_hetero_row_congr T.blocks act eps
    (fun j ↦ T.condEmbed.eval (Z j)) rfl

/-- Joint `ContDiff ℝ r` smoothness of `T.evalBatch act eps` in `(Z, X)` whenever `act` is `C^r`,
`0 < eps`, and `0 < n_z`. -/
theorem contDiff_evalBatch
    (T : CrossAttnTransformer d_in d_z d_out d_model h d_k d_v d_ff)
    {m n_z : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hn_z : 0 < n_z) :
    ContDiff ℝ r (fun p : (Fin n_z → Fin d_z → ℝ) × (Fin m → Fin d_in → ℝ) ↦
      T.evalBatch act eps p.1 p.2) := by
  have heq : (fun p : (Fin n_z → Fin d_z → ℝ) × (Fin m → Fin d_in → ℝ) ↦
      T.evalBatch act eps p.1 p.2) =
    fun p i ↦ T.outProj.eval
      (CrossAttnBlock.evalStack T.blocks act eps
        (fun j ↦ T.condEmbed.eval (p.1 j)) (fun k ↦ T.queryEmbed.eval (p.2 k)) i) :=
    funext fun p ↦ T.evalBatch_def act eps p.1 p.2
  rw [heq]
  have hZ : ContDiff ℝ r
      (fun p : (Fin n_z → Fin d_z → ℝ) × (Fin m → Fin d_in → ℝ) ↦
        fun j : Fin n_z ↦ T.condEmbed.eval (p.1 j)) :=
    contDiff_pi.mpr fun j ↦
      T.condEmbed.contDiff_eval.comp
        ((contDiff_apply ℝ (fun _ : Fin n_z ↦ Fin d_z → ℝ) j).comp contDiff_fst)
  have hQ : ContDiff ℝ r
      (fun p : (Fin n_z → Fin d_z → ℝ) × (Fin m → Fin d_in → ℝ) ↦
        fun k : Fin m ↦ T.queryEmbed.eval (p.2 k)) :=
    contDiff_pi.mpr fun k ↦
      T.queryEmbed.contDiff_eval.comp
        ((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_in → ℝ) k).comp contDiff_snd)
  have hStack := (CrossAttnBlock.contDiff_evalStack T.blocks ha heps hn_z).comp (hZ.prodMk hQ)
  exact contDiff_pi.mpr fun i ↦
    T.outProj.contDiff_eval.comp
      ((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) i).comp hStack)

/-- Joint `ContDiff ℝ r` smoothness of `T.evalPoint act eps` in `(Z, x)` whenever `act` is `C^r`,
`0 < eps`, and `0 < n_z`. -/
theorem contDiff_evalPoint
    (T : CrossAttnTransformer d_in d_z d_out d_model h d_k d_v d_ff)
    {n_z : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hn_z : 0 < n_z) :
    ContDiff ℝ r (fun p : (Fin n_z → Fin d_z → ℝ) × (Fin d_in → ℝ) ↦
      T.evalPoint act eps p.1 p.2) := by
  have heq : (fun p : (Fin n_z → Fin d_z → ℝ) × (Fin d_in → ℝ) ↦
      T.evalPoint act eps p.1 p.2) =
    fun p ↦ T.evalBatch act eps p.1 (fun _ : Fin 1 ↦ p.2) 0 :=
    funext fun p ↦ T.evalPoint_def act eps p.1 p.2
  rw [heq]
  have hBatch := (T.contDiff_evalBatch (m := 1) ha heps hn_z).comp
    (contDiff_fst.prodMk (contDiff_pi.mpr fun _ : Fin 1 ↦ contDiff_snd))
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ Fin d_out → ℝ) 0).comp hBatch

end CrossAttnTransformer

namespace ShapeFunctionModel

variable {d_x d_z n_pou d_model h d_k d_v : ℕ}

/-- `ShapeFunctionModel` forms a strictly positive partition of unity on every spatial subset `s`
for arbitrary network weights and conditioning tokens `Z` whenever `[NeZero n_pou]`. -/
theorem isStrictlyPositivePOUOn_eval
    (M : ShapeFunctionModel d_x d_z n_pou d_model h d_k d_v) [NeZero n_pou]
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ}
    (Z : Fin n_z → Fin d_z → ℝ) (s : Set (Fin d_x → ℝ)) :
    IsStrictlyPositivePOUOn s (fun i x ↦ M.eval act eps Z x i) := by
  rw [isStrictlyPositivePOUOn_iff]
  refine ⟨fun i x _ ↦ ?_, fun x _ ↦ ?_⟩
  · rw [M.eval_apply]
    exact Finset.softmax_pos Finset.univ_nonempty _ i
  · simp_rw [M.eval_apply]
    exact Finset.sum_softmax Finset.univ_nonempty _

/-- `ShapeFunctionModel` forms a non-negative partition of unity on every spatial subset `s`
whenever `[NeZero n_pou]`. -/
theorem isPartitionOfUnityOn_eval
    (M : ShapeFunctionModel d_x d_z n_pou d_model h d_k d_v) [NeZero n_pou]
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ}
    (Z : Fin n_z → Fin d_z → ℝ) (s : Set (Fin d_x → ℝ)) :
    IsPartitionOfUnityOn s (fun i x ↦ M.eval act eps Z x i) := by
  have hpos := (isStrictlyPositivePOUOn_iff.mp (M.isStrictlyPositivePOUOn_eval act eps Z s))
  exact isPartitionOfUnityOn_iff.mpr ⟨fun i x hx ↦ (hpos.1 i x hx).le, hpos.2⟩

/-- Evaluating `ShapeFunctionModel` on any fine-mesh node family `nodes : ι → (Fin d_x → ℝ)`
produces a strictly positive column-stochastic convex-combination matrix `W`. -/
theorem isPositiveColStochastic_weightMatrix
    (M : ShapeFunctionModel d_x d_z n_pou d_model h d_k d_v) [NeZero n_pou]
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ} {ι : Type*}
    (Z : Fin n_z → Fin d_z → ℝ) (nodes : ι → (Fin d_x → ℝ)) :
    IsPositiveColStochastic (M.weightMatrix act eps Z nodes) := by
  have hpos := (isStrictlyPositivePOUOn_iff.mp
    (M.isStrictlyPositivePOUOn_eval act eps Z Set.univ))
  rw [isPositiveColStochastic_iff]
  refine ⟨fun i a ↦ ?_, fun a ↦ ?_⟩
  · rw [M.weightMatrix_apply]
    exact hpos.1 i (nodes a) trivial
  · simp_rw [M.weightMatrix_apply]
    exact hpos.2 (nodes a) trivial

/-- Evaluating `ShapeFunctionModel` on any fine-mesh node family `nodes : ι → (Fin d_x → ℝ)`
produces a non-negative column-stochastic matrix `W`. -/
theorem isNonnegColStochastic_weightMatrix
    (M : ShapeFunctionModel d_x d_z n_pou d_model h d_k d_v) [NeZero n_pou]
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ} {ι : Type*}
    (Z : Fin n_z → Fin d_z → ℝ) (nodes : ι → (Fin d_x → ℝ)) :
    IsNonnegColStochastic (M.weightMatrix act eps Z nodes) := by
  have hpos := (isPositiveColStochastic_iff.mp
    (M.isPositiveColStochastic_weightMatrix act eps Z nodes))
  exact isNonnegColStochastic_iff.mpr ⟨fun i a ↦ (hpos.1 i a).le, hpos.2⟩

/-- Joint `ContDiff ℝ r` smoothness of `ShapeFunctionModel.eval` in `(Z, x)` whenever `act` is
`C^r`, `0 < eps`, `0 < n_z`, and `0 < n_pou`. -/
theorem contDiff_eval
    (M : ShapeFunctionModel d_x d_z n_pou d_model h d_k d_v)
    {n_z : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hn_z : 0 < n_z) (hn_pou : 0 < n_pou) :
    ContDiff ℝ r (fun p : (Fin n_z → Fin d_z → ℝ) × (Fin d_x → ℝ) ↦
      fun i : Fin n_pou ↦ M.eval act eps p.1 p.2 i) := by
  have hne : (Finset.univ : Finset (Fin n_pou)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn_pou⟩⟩
  have hbb := M.backbone.contDiff_evalPoint (r := r) ha heps hn_z
  have hden : ContDiff ℝ r (fun p : (Fin n_z → Fin d_z → ℝ) × (Fin d_x → ℝ) ↦
      ∑ j : Fin n_pou, Real.exp (M.backbone.evalPoint act eps p.1 p.2 j)) :=
    ContDiff.sum fun j _ ↦ ((contDiff_apply ℝ (fun _ : Fin n_pou ↦ ℝ) j).comp hbb).exp
  refine contDiff_pi.mpr fun i ↦ ?_
  have heq : (fun p : (Fin n_z → Fin d_z → ℝ) × (Fin d_x → ℝ) ↦ M.eval act eps p.1 p.2 i) =
    fun p ↦ Real.exp (M.backbone.evalPoint act eps p.1 p.2 i) /
      ∑ j : Fin n_pou, Real.exp (M.backbone.evalPoint act eps p.1 p.2 j) :=
    funext fun p ↦ by rw [M.eval_apply, Finset.softmax_apply]
  rw [heq]
  exact (((contDiff_apply ℝ (fun _ : Fin n_pou ↦ ℝ) i).comp hbb).exp).div hden
    fun p ↦ (Finset.sum_exp_pos hne _).ne'

end ShapeFunctionModel

private lemma contDiff_finAppend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℕ} {f : E → Fin a → ℝ} {g : E → Fin b → ℝ} {r : WithTop ℕ∞}
    (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) :
    ContDiff ℝ r (fun z ↦ Fin.append (f z) (g z)) := by
  refine contDiff_pi.mpr fun k ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · have heq : (fun z ↦ Fin.append (f z) (g z) (Fin.castAdd b i)) = fun z ↦ f z i :=
      funext fun z ↦ Fin.append_left (f z) (g z) i
    rw [heq]
    exact (contDiff_apply ℝ (fun _ : Fin a ↦ ℝ) i).comp hf
  · have heq : (fun z ↦ Fin.append (f z) (g z) (Fin.natAdd a j)) = fun z ↦ g z j :=
      funext fun z ↦ Fin.append_right (f z) (g z) j
    rw [heq]
    exact (contDiff_apply ℝ (fun _ : Fin b ↦ ℝ) j).comp hg

namespace PairwiseFluxModel

variable {n_fields d_lat d_area d_z d_model h d_k d_v : ℕ}

/-- Exact skew-symmetry of `PairwiseFluxModel.evalAntisymm` upon swapping `i` and `j`. -/
theorem evalAntisymm_swap (P : PairwiseFluxModel n_fields d_lat d_area d_z d_model h d_k d_v)
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ} {κ : Type*}
    (Z : Fin n_z → Fin d_z → ℝ) (uHat : κ → Fin n_fields → ℝ)
    (dirArea : κ → κ → Fin d_area → ℝ) (i j : κ) :
    P.evalAntisymm act eps Z uHat dirArea j i =
      -P.evalAntisymm act eps Z uHat dirArea i j := by
  ext f
  simp only [P.evalAntisymm_apply, Pi.neg_apply]
  ring

/-- Vanishing self-interaction flux `P.evalAntisymm act eps Z uHat dirArea i i = 0`. -/
@[simp]
theorem evalAntisymm_self (P : PairwiseFluxModel n_fields d_lat d_area d_z d_model h d_k d_v)
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ} {κ : Type*}
    (Z : Fin n_z → Fin d_z → ℝ) (uHat : κ → Fin n_fields → ℝ)
    (dirArea : κ → κ → Fin d_area → ℝ) (i : κ) :
    P.evalAntisymm act eps Z uHat dirArea i i = 0 := by
  ext f
  simp only [P.evalAntisymm_apply, Pi.zero_apply]
  ring

/-- Global discrete conservation of `PairwiseFluxModel`: summing `evalAntisymm` over all pairs
`(i, j)` in any finite partition set `κ` yields `0` in every conserved field component. -/
theorem sum_evalAntisymm_eq_zero
    (P : PairwiseFluxModel n_fields d_lat d_area d_z d_model h d_k d_v)
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ} {κ : Type*} [Fintype κ]
    (Z : Fin n_z → Fin d_z → ℝ) (uHat : κ → Fin n_fields → ℝ)
    (dirArea : κ → κ → Fin d_area → ℝ) :
    ∑ i : κ, ∑ j : κ, P.evalAntisymm act eps Z uHat dirArea i j = 0 := by
  let s := ∑ i : κ, ∑ j : κ, P.evalAntisymm act eps Z uHat dirArea i j
  have hswap : s = -s := by
    calc
      s = ∑ j : κ, ∑ i : κ, P.evalAntisymm act eps Z uHat dirArea i j := Finset.sum_comm
      _ = ∑ j : κ, ∑ i : κ, -P.evalAntisymm act eps Z uHat dirArea j i := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            exact P.evalAntisymm_swap act eps Z uHat dirArea j i
      _ = -s := by simp [s, Finset.sum_neg_distrib]
  ext f
  have hf := congrFun hswap f
  simp only [Pi.neg_apply] at hf
  change s f = 0
  linarith

/-- Joint `ContDiff ℝ r` smoothness of `P.pairToken` in `(ui, uj, area)`. -/
theorem contDiff_pairToken (P : PairwiseFluxModel n_fields d_lat d_area d_z d_model h d_k d_v)
    {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun p : (Fin n_fields → ℝ) × (Fin n_fields → ℝ) × (Fin d_area → ℝ) ↦
      P.pairToken p.1 p.2.1 p.2.2) := by
  have heq : (fun p : (Fin n_fields → ℝ) × (Fin n_fields → ℝ) × (Fin d_area → ℝ) ↦
      P.pairToken p.1 p.2.1 p.2.2) =
    fun p ↦ Fin.append
      (Fin.append (P.stateEncoder.eval p.1) (P.stateEncoder.eval p.2.1)) p.2.2 :=
    funext fun p ↦ P.pairToken_def p.1 p.2.1 p.2.2
  rw [heq]
  have hui : ContDiff ℝ r
      (fun p : (Fin n_fields → ℝ) × (Fin n_fields → ℝ) × (Fin d_area → ℝ) ↦
        P.stateEncoder.eval p.1) :=
    P.stateEncoder.contDiff_eval.comp contDiff_fst
  have huj : ContDiff ℝ r
      (fun p : (Fin n_fields → ℝ) × (Fin n_fields → ℝ) × (Fin d_area → ℝ) ↦
        P.stateEncoder.eval p.2.1) :=
    P.stateEncoder.contDiff_eval.comp (contDiff_fst.comp contDiff_snd)
  have ha : ContDiff ℝ r
      (fun p : (Fin n_fields → ℝ) × (Fin n_fields → ℝ) × (Fin d_area → ℝ) ↦ p.2.2) :=
    contDiff_snd.comp contDiff_snd
  exact contDiff_finAppend (contDiff_finAppend hui huj) ha

/-- Joint `ContDiff ℝ r` smoothness of `P.rawFlux act eps` in `(Z, ui, uj, area)` whenever `act`
is `C^r`, `0 < eps`, and `0 < n_z`. -/
theorem contDiff_rawFlux (P : PairwiseFluxModel n_fields d_lat d_area d_z d_model h d_k d_v)
    {n_z : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hn_z : 0 < n_z) :
    ContDiff ℝ r (fun p : (Fin n_z → Fin d_z → ℝ) ×
        (Fin n_fields → ℝ) × (Fin n_fields → ℝ) × (Fin d_area → ℝ) ↦
      P.rawFlux act eps p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have heq : (fun p : (Fin n_z → Fin d_z → ℝ) ×
        (Fin n_fields → ℝ) × (Fin n_fields → ℝ) × (Fin d_area → ℝ) ↦
      P.rawFlux act eps p.1 p.2.1 p.2.2.1 p.2.2.2) =
    fun p ↦ P.backbone.evalPoint act eps p.1 (P.pairToken p.2.1 p.2.2.1 p.2.2.2) :=
    funext fun p ↦ P.rawFlux_def act eps p.1 p.2.1 p.2.2.1 p.2.2.2
  rw [heq]
  exact (P.backbone.contDiff_evalPoint ha heps hn_z).comp
    (contDiff_fst.prodMk ((P.contDiff_pairToken (r := r)).comp contDiff_snd))

/-- Smoothness (`ContDiff ℝ r`) of `P.evalAntisymm act eps Z · dirArea i j` in `uHat`. -/
theorem contDiff_evalAntisymm (P : PairwiseFluxModel n_fields d_lat d_area d_z d_model h d_k d_v)
    {n_z : ℕ} {κ : Type*} [Fintype κ]
    (Z : Fin n_z → Fin d_z → ℝ) (dirArea : κ → κ → Fin d_area → ℝ) (i j : κ)
    {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hn_z : 0 < n_z) :
    ContDiff ℝ r (fun uHat : κ → Fin n_fields → ℝ ↦
      P.evalAntisymm act eps Z uHat dirArea i j) := by
  have hraw := P.contDiff_rawFlux (n_z := n_z) (r := r) ha heps hn_z
  have hfwd : ContDiff ℝ r (fun uHat : κ → Fin n_fields → ℝ ↦
      P.rawFlux act eps Z (uHat i) (uHat j) (dirArea i j)) :=
    hraw.comp ((contDiff_const (c := Z)).prodMk
      ((contDiff_apply ℝ (fun _ : κ ↦ Fin n_fields → ℝ) i).prodMk
        ((contDiff_apply ℝ (fun _ : κ ↦ Fin n_fields → ℝ) j).prodMk
          (contDiff_const (c := dirArea i j)))))
  have hrev : ContDiff ℝ r (fun uHat : κ → Fin n_fields → ℝ ↦
      P.rawFlux act eps Z (uHat j) (uHat i) (dirArea j i)) :=
    hraw.comp ((contDiff_const (c := Z)).prodMk
      ((contDiff_apply ℝ (fun _ : κ ↦ Fin n_fields → ℝ) j).prodMk
        ((contDiff_apply ℝ (fun _ : κ ↦ Fin n_fields → ℝ) i).prodMk
          (contDiff_const (c := dirArea j i)))))
  refine contDiff_pi.mpr fun f ↦ ?_
  have heq : (fun uHat : κ → Fin n_fields → ℝ ↦
      P.evalAntisymm act eps Z uHat dirArea i j f) =
    fun uHat ↦ (1 / 2 : ℝ) * (P.rawFlux act eps Z (uHat i) (uHat j) (dirArea i j) f -
      P.rawFlux act eps Z (uHat j) (uHat i) (dirArea j i) f) :=
    funext fun uHat ↦ P.evalAntisymm_apply act eps Z uHat dirArea i j f
  rw [heq]
  exact contDiff_const.mul
    (((contDiff_apply ℝ (fun _ : Fin n_fields ↦ ℝ) f).comp hfwd).sub
      ((contDiff_apply ℝ (fun _ : Fin n_fields ↦ ℝ) f).comp hrev))

/-- Global conservation of the coupled $N$-field discrete steady operator induced by
`PairwiseFluxModel.edgeFluxOp` (`method.tex` lines 37, 41 & 161): summing
`discreteMultiFieldSteadyOp` over all partitions `i : κ` yields `0` in every conserved field
component `f : Fin n_fields`. -/
theorem discreteMultiFieldSteadyOp_edgeFluxOp_conservation
    (P : PairwiseFluxModel n_fields d_lat d_area d_z d_model h d_k d_v)
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ} {κ E : Type*} [Fintype κ] [DecidableEq κ] [Fintype E]
    (Z : Fin n_z → Fin d_z → ℝ) (dirArea : κ → κ → Fin d_area → ℝ)
    (endpoints : E → κ × κ) (M1 : Matrix E E ℝ)
    (uHat : κ → Fin n_fields → ℝ) (f : Fin n_fields) :
    (1 : κ → ℝ) ⬝ᵥ
      (fun i ↦ discreteMultiFieldSteadyOp (orientedGraphGradMat endpoints) M1
        (P.edgeFluxOp act eps Z dirArea endpoints) uHat i f) = 0 := by
  have hdef : (fun i ↦ discreteMultiFieldSteadyOp (orientedGraphGradMat endpoints) M1
      (P.edgeFluxOp act eps Z dirArea endpoints) uHat i f) =
    ((orientedGraphGradMat endpoints)ᵀ * M1 * orientedGraphGradMat endpoints) *ᵥ
        (fun j ↦ uHat j f) +
      ((orientedGraphGradMat endpoints)ᵀ * M1) *ᵥ
        (fun e ↦ P.edgeFluxOp act eps Z dirArea endpoints uHat e f) := by
    ext i; simp [discreteMultiFieldSteadyOp_apply]
  rw [hdef, dotProduct_add]
  have h1 : (1 : κ → ℝ) ⬝ᵥ
      (((orientedGraphGradMat endpoints)ᵀ * M1 * orientedGraphGradMat endpoints) *ᵥ
        fun j ↦ uHat j f) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      vecMul_one_transpose_orientedGraphGradMat, Matrix.zero_vecMul, Matrix.zero_vecMul,
      zero_dotProduct]
  have h2 : (1 : κ → ℝ) ⬝ᵥ
      (((orientedGraphGradMat endpoints)ᵀ * M1) *ᵥ
        fun e ↦ P.edgeFluxOp act eps Z dirArea endpoints uHat e f) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul,
      vecMul_one_transpose_orientedGraphGradMat, Matrix.zero_vecMul, zero_dotProduct]
  linarith

/-- Semidiscrete coupled $N$-field elimination and global conservation when the neural 1-form
operator is realized by `PairwiseFluxModel.edgeFluxOp` (`method.tex` lines 30–41 & 161). -/
theorem discreteMultiField_semidiscrete_edgeFluxOp
    (P : PairwiseFluxModel n_fields d_lat d_area d_z d_model h d_k d_v)
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ} {κ E : Type*} [Fintype κ] [DecidableEq κ] [Fintype E]
    (Z : Fin n_z → Fin d_z → ℝ) (dirArea : κ → κ → Fin d_area → ℝ)
    (endpoints : E → κ × κ) {M0 : Matrix κ κ ℝ} {M1 : Matrix E E ℝ}
    {duDt uHat : κ → Fin n_fields → ℝ} {FHat : E → Fin n_fields → ℝ}
    {fTheta : κ → Fin n_fields → ℝ}
    (hBal : discreteMultiFieldBalanceEq M0 (orientedGraphGradMat endpoints) M1 duDt FHat fTheta)
    (hFlux : discreteMultiFieldFluxEq (orientedGraphGradMat endpoints) M1
      (P.edgeFluxOp act eps Z dirArea endpoints) uHat FHat)
    (f : Fin n_fields) :
    M0 *ᵥ (fun i ↦ duDt i f) -
      (fun i ↦ discreteMultiFieldSteadyOp (orientedGraphGradMat endpoints) M1
        (P.edgeFluxOp act eps Z dirArea endpoints) uHat i f) =
        (fun i ↦ fTheta i f) ∧
      (1 : κ → ℝ) ⬝ᵥ (M0 *ᵥ fun i ↦ duDt i f) =
        (1 : κ → ℝ) ⬝ᵥ fun i ↦ fTheta i f :=
  ⟨discreteMultiField_semidiscrete_eliminates_flux hBal hFlux f,
    discreteMultiFieldBalanceEq_total_conservation endpoints hBal f⟩

end PairwiseFluxModel

end ConditionalTransformerProperties

/-! ### 4. Analytical Identities for Computational Benchmarks -/

section BenchmarkIdentities

/-- Exact solution $u(x) = 1 - \frac{1 - e^{x/\varepsilon}}{1 - e^{1/\varepsilon}}$ of the
one-dimensional steady advection-diffusion boundary-value problem $u' - \varepsilon u'' = 0$ on
$[0, 1]$ with $u(0) = 1$ and $u(1) = 0$. -/
def advectionDiffusion1DExact (eps x : ℝ) : ℝ :=
  1 - (1 - Real.exp (x / eps)) / (1 - Real.exp (1 / eps))

@[simp, grind =]
lemma advectionDiffusion1DExact_apply (eps x : ℝ) :
    advectionDiffusion1DExact eps x =
      1 - (1 - Real.exp (x / eps)) / (1 - Real.exp (1 / eps)) := by
  rw [advectionDiffusion1DExact]

lemma advectionDiffusion1DExact_def (eps : ℝ) :
    advectionDiffusion1DExact eps =
      fun x ↦ 1 - (1 - Real.exp (x / eps)) / (1 - Real.exp (1 / eps)) := by
  ext x
  rw [advectionDiffusion1DExact]

private lemma one_sub_exp_one_div_ne_zero {eps : ℝ} (heps : eps ≠ 0) :
    1 - Real.exp (1 / eps) ≠ 0 := by
  intro h
  have hexp : Real.exp (1 / eps) = Real.exp 0 := by
    rw [Real.exp_zero]
    exact (sub_eq_zero.mp h).symm
  exact one_div_ne_zero heps (Real.exp_injective hexp)

/-- Left Dirichlet boundary condition `advectionDiffusion1DExact eps 0 = 1`. -/
theorem advectionDiffusion1DExact_zero (eps : ℝ) :
    advectionDiffusion1DExact eps 0 = 1 := by
  simp [advectionDiffusion1DExact_apply]

/-- Right Dirichlet boundary condition `advectionDiffusion1DExact eps 1 = 0` for `eps ≠ 0`. -/
theorem advectionDiffusion1DExact_one {eps : ℝ} (heps : eps ≠ 0) :
    advectionDiffusion1DExact eps 1 = 0 := by
  rw [advectionDiffusion1DExact_apply, div_self (one_sub_exp_one_div_ne_zero heps), sub_self]

/-- First spatial derivative formula for `advectionDiffusion1DExact eps`. -/
theorem deriv_advectionDiffusion1DExact (eps x : ℝ) :
    deriv (advectionDiffusion1DExact eps) x =
      Real.exp (x / eps) / (eps * (1 - Real.exp (1 / eps))) := by
  have hx : HasDerivAt (fun y : ℝ ↦ y / eps) (1 / eps) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const eps⁻¹
  have hd := (((hx.exp.const_sub 1).div_const
    (1 - Real.exp (1 / eps))).const_sub 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ advectionDiffusion1DExact_apply eps y) |>.deriv
  rw [hd, neg_div, neg_neg, ← div_eq_mul_one_div, div_div]

/-- Second spatial derivative formula for `advectionDiffusion1DExact eps`. -/
theorem deriv2_advectionDiffusion1DExact (eps x : ℝ) :
    deriv (deriv (advectionDiffusion1DExact eps)) x =
      Real.exp (x / eps) / (eps ^ 2 * (1 - Real.exp (1 / eps))) := by
  rw [funext fun y ↦ deriv_advectionDiffusion1DExact eps y]
  have hx : HasDerivAt (fun y : ℝ ↦ y / eps) (1 / eps) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const eps⁻¹
  rw [(hx.exp.div_const (eps * (1 - Real.exp (1 / eps)))).deriv,
    ← div_eq_mul_one_div, div_div, sq, mul_assoc]

/-- For `eps ≠ 0`, `advectionDiffusion1DExact eps` solves the steady advection-diffusion
equation `u'(x) - eps * u''(x) = 0` at every `x : ℝ`. -/
theorem advectionDiffusion1DExact_ode {eps : ℝ} (heps : eps ≠ 0) (x : ℝ) :
    deriv (advectionDiffusion1DExact eps) x -
      eps * deriv (deriv (advectionDiffusion1DExact eps)) x = 0 := by
  rw [deriv_advectionDiffusion1DExact, deriv2_advectionDiffusion1DExact]
  have hden : 1 - Real.exp (1 / eps) ≠ 0 := one_sub_exp_one_div_ne_zero heps
  field_simp [heps, hden]
  ring

/-- Singular perturbation boundary-layer limit: for every `x < 1`, as `eps → 0⁺`,
`advectionDiffusion1DExact eps x → 1` (while `advectionDiffusion1DExact eps 1 = 0`). -/
theorem tendsto_advectionDiffusion1DExact_nhdsGT_zero {x : ℝ} (hx : x < 1) :
    Filter.Tendsto (fun eps : ℝ ↦ advectionDiffusion1DExact eps x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h_inv : Filter.Tendsto (fun eps : ℝ ↦ eps⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := tendsto_inv_nhdsGT_zero
  have h_num := Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (sub_neg.mpr hx) h_inv)
  have h_den := Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0) h_inv)
  have h_lim := (h_num.sub (tendsto_const_nhds (x := (1 : ℝ)))).div
    (h_den.sub (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num : (0 : ℝ) - 1 ≠ 0)
  rw [show ((0 : ℝ) - 1) / ((0 : ℝ) - 1) = (1 : ℝ) by norm_num] at h_lim
  refine h_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
  have hden := one_sub_exp_one_div_ne_zero heps.ne'
  rw [advectionDiffusion1DExact_apply]
  change (Real.exp ((x - 1) * eps⁻¹) - 1) / (Real.exp ((-1 : ℝ) * eps⁻¹) - 1) = _
  rw [show (x - 1) * eps⁻¹ = x / eps - 1 / eps by ring,
    show (-1 : ℝ) * eps⁻¹ = -(1 / eps) by ring, Real.exp_sub, Real.exp_neg]
  field_simp [hden, (Real.exp_pos (1 / eps)).ne']
  ring

/-- Classical divergence $(\nabla \cdot G)(z) = \sum_{c=0}^{d-1} \partial_c G_c(z)$ on
`EuclideanSpace ℝ (Fin d)`. -/
def euclideanDiv {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ c : Fin d, fderiv ℝ (fun y ↦ G y c) z (EuclideanSpace.single c 1)

@[simp, grind =]
lemma euclideanDiv_apply {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (z : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv G z = ∑ c : Fin d, fderiv ℝ (fun y ↦ G y c) z (EuclideanSpace.single c 1) := by
  rw [euclideanDiv]

lemma euclideanDiv_def {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) :
    euclideanDiv G =
      fun z ↦ ∑ c : Fin d, fderiv ℝ (fun y ↦ G y c) z (EuclideanSpace.single c 1) := by
  ext z
  rw [euclideanDiv]

/-- In dimension `d = 3`, `euclideanDiv` coincides identically with `div3`. -/
theorem euclideanDiv_three_eq_div3
    (G : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanDiv G x = div3 G x := by
  simp [euclideanDiv_apply, div3_apply, partialDeriv3_apply]

/-- Temporal coordinate $t = z_0$ of a spacetime point $z \in \mathbb{R}^{d+1}$. -/
def spacetimeTime {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ := z 0

@[simp, grind =]
lemma spacetimeTime_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    spacetimeTime z = z 0 := by rw [spacetimeTime]

/-- Spatial coordinate vector $(z_1, \dots, z_d) \in \mathbb{R}^d$ of $z \in \mathbb{R}^{d+1}$. -/
def spacetimeSpace {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ z i.succ)

@[simp, grind =]
lemma spacetimeSpace_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    spacetimeSpace z i = z i.succ := by simp [spacetimeSpace]

/-- Assemble $(t, x) \in \mathbb{R} \times \mathbb{R}^d$ into `EuclideanSpace ℝ (Fin (d + 1))`. -/
def spacetimePoint {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cons t (fun i : Fin d ↦ x i))

/-- Extracting `spacetimeTime` from `spacetimePoint t x` recovers `t`. -/
lemma spacetimeTime_spacetimePoint {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spacetimeTime (spacetimePoint t x) = t := by simp [spacetimePoint]

@[simp]
lemma spacetimeSpace_spacetimePoint {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spacetimeSpace (spacetimePoint t x) = x := by
  ext i
  simp [spacetimePoint]

/-- Augmented $(d + 1)$-dimensional spacetime flux $\widetilde{F}(t, x) = [u(t, x); F(t, x)]$
concatenating $u$ in coordinate `0` and $F$ in coordinates `Fin.succ i`. -/
def augmentedSpacetimeFlux {d : ℕ}
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (z : EuclideanSpace ℝ (Fin (d + 1))) : Fin (d + 1) → ℝ :=
  Fin.cons (u (spacetimeTime z, spacetimeSpace z)) (F (spacetimeTime z, spacetimeSpace z))

@[simp, grind =]
lemma augmentedSpacetimeFlux_zero {d : ℕ}
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    augmentedSpacetimeFlux u F z 0 = u (spacetimeTime z, spacetimeSpace z) := by
  simp [augmentedSpacetimeFlux]

@[simp, grind =]
lemma augmentedSpacetimeFlux_succ {d : ℕ}
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (z : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    augmentedSpacetimeFlux u F z i.succ = F (spacetimeTime z, spacetimeSpace z) i := by
  simp [augmentedSpacetimeFlux]

lemma augmentedSpacetimeFlux_def {d : ℕ}
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) :
    augmentedSpacetimeFlux u F =
      fun z ↦ Fin.cons (u (spacetimeTime z, spacetimeSpace z))
        (F (spacetimeTime z, spacetimeSpace z)) := by
  ext z c
  rw [augmentedSpacetimeFlux]

private def spacetimeSplitCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.proj (0 : Fin (d + 1))).prod
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin d ↦ EuclideanSpace.proj i.succ))

private lemma spacetimeSplitCLM_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    spacetimeSplitCLM d z = (spacetimeTime z, spacetimeSpace z) := by
  ext <;> simp [spacetimeSplitCLM]

private lemma spacetimeSplitCLM_single_zero (d : ℕ) :
    spacetimeSplitCLM d (EuclideanSpace.single 0 1) = (1, 0) := by
  rw [spacetimeSplitCLM_apply]
  ext <;> simp

private lemma spacetimeSplitCLM_single_succ {d : ℕ} (i : Fin d) :
    spacetimeSplitCLM d (EuclideanSpace.single i.succ 1) = (0, EuclideanSpace.single i 1) := by
  rw [spacetimeSplitCLM_apply]
  ext
  · simp
  · rename_i j
    simp [Fin.succ_inj]

/-- Spacetime divergence identity: for differentiable `u` and `F` at `(t, x)`, the $(d + 1)$-D
divergence of `augmentedSpacetimeFlux u F` at `spacetimePoint t x` equals
$\partial_t u(t, x) + (\nabla_x \cdot F(t, \cdot))(x)$. -/
theorem spacetimeDiv_augmentedFlux_eq {d : ℕ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {F : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u (t, x))
    (hF : ∀ i : Fin d, DifferentiableAt ℝ (fun p ↦ F p i) (t, x)) :
    euclideanDiv (augmentedSpacetimeFlux u F) (spacetimePoint t x) =
      deriv (fun τ ↦ u (τ, x)) t + euclideanDiv (fun y ↦ F (t, y)) x := by
  rw [euclideanDiv_apply, euclideanDiv_apply, Fin.sum_univ_succ]
  have hpt : spacetimeSplitCLM d (spacetimePoint t x) = (t, x) := by
    rw [spacetimeSplitCLM_apply, spacetimeTime_spacetimePoint, spacetimeSpace_spacetimePoint]
  congr 1
  · have heq0 : (fun y ↦ augmentedSpacetimeFlux u F y 0) = u ∘ spacetimeSplitCLM d := by
      ext y; simp [spacetimeSplitCLM_apply]
    rw [heq0]
    have hu' : HasFDerivAt u (fderiv ℝ u (t, x)) (spacetimeSplitCLM d (spacetimePoint t x)) :=
      hpt.symm ▸ hu.hasFDerivAt
    have hf0 := hu'.comp (spacetimePoint t x) (spacetimeSplitCLM d).hasFDerivAt
    have hinjt : HasDerivAt (fun τ : ℝ ↦ (τ, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hdt : HasDerivAt (fun τ : ℝ ↦ u (τ, x)) (fderiv ℝ u (t, x) (1, 0)) t :=
      hu.hasFDerivAt.comp_hasDerivAt t hinjt
    rw [hf0.fderiv, hdt.deriv, ContinuousLinearMap.comp_apply, spacetimeSplitCLM_single_zero]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heqi : (fun y ↦ augmentedSpacetimeFlux u F y i.succ) =
        (fun p ↦ F p i) ∘ spacetimeSplitCLM d := by
      ext y; simp [spacetimeSplitCLM_apply]
    rw [heqi]
    have hFi' : HasFDerivAt (fun p ↦ F p i) (fderiv ℝ (fun p ↦ F p i) (t, x))
        (spacetimeSplitCLM d (spacetimePoint t x)) :=
      hpt.symm ▸ (hF i).hasFDerivAt
    have hfi := hFi'.comp (spacetimePoint t x) (spacetimeSplitCLM d).hasFDerivAt
    have hinjx : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y))
        ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hfx : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ F (t, y) i)
        ((fderiv ℝ (fun p ↦ F p i) (t, x)).comp
          ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) x :=
      (hF i).hasFDerivAt.comp x hinjx
    rw [hfi.fderiv, hfx.fderiv, ContinuousLinearMap.comp_apply, spacetimeSplitCLM_single_succ]
    simp

/-- Equivalence between steady $(d + 1)$-dimensional spacetime divergence-freeness
$\widetilde{\nabla} \cdot \widetilde{F} = 0$ and the unsteady conservation law
$\partial_t u + \nabla_x \cdot F = 0$. -/
theorem spacetimeDiv_augmentedFlux_eq_zero_iff {d : ℕ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {F : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u (t, x))
    (hF : ∀ i : Fin d, DifferentiableAt ℝ (fun p ↦ F p i) (t, x)) :
    euclideanDiv (augmentedSpacetimeFlux u F) (spacetimePoint t x) = 0 ↔
      deriv (fun τ ↦ u (τ, x)) t + euclideanDiv (fun y ↦ F (t, y)) x = 0 := by
  rw [spacetimeDiv_augmentedFlux_eq hu hF]

/-- Componentwise spacetime divergence reformulation for an `N`-component system of unsteady
conservation laws $\partial_t u_a + \nabla_x \cdot F_a = 0$. -/
theorem spacetimeDiv_augmentedFlux_vec_eq_zero_iff {d N : ℕ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → (Fin N → ℝ)}
    {F : ℝ × EuclideanSpace ℝ (Fin d) → (Fin N → Fin d → ℝ)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ a : Fin N, DifferentiableAt ℝ (fun p ↦ u p a) (t, x))
    (hF : ∀ a : Fin N, ∀ i : Fin d, DifferentiableAt ℝ (fun p ↦ F p a i) (t, x)) :
    (∀ a : Fin N,
      euclideanDiv (augmentedSpacetimeFlux (fun p ↦ u p a) (fun p ↦ F p a))
        (spacetimePoint t x) = 0) ↔
      ∀ a : Fin N,
        deriv (fun τ ↦ u (τ, x) a) t + euclideanDiv (fun y ↦ F (t, y) a) x = 0 :=
  forall_congr' fun a ↦ spacetimeDiv_augmentedFlux_eq_zero_iff (hu a) (hF a)

end BenchmarkIdentities

end Papers.arxiv_2508_06981
