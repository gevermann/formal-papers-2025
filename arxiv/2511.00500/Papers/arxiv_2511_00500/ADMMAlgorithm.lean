module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Karl Henrik Johansson, Johan
   Karlsson, "Optimization of continuous-flow over traffic networks with fundamental diagram
   constraints", arXiv:2511.00500, https://arxiv.org/abs/2511.00500. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Basic
public import PaperLib.Optimization.ADMM.Convergence
public import PaperLib.Optimization.DynamicNetworkTransport.KineticAction
public import PaperLib.Optimization.DynamicNetworkTransport.NetworkIncidence
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2511_00500.DiscreteFormulation

import PaperLib.Optimization.AugmentedLagrangian.SlackFormulation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 4.1: ADMM Splitting Algorithm, Subproblems, and Convergence

Formalization of Section 4.1 (`\label{sec:optimization}`, lines 402–472) of Anqi Dong, Karl
Henrik Johansson, and Johan Karlsson, *"Optimization of continuous-flow over traffic networks with
fundamental diagram constraints"* (`arXiv:2511.00500`):

1. **Augmented Lagrangian and `ADMM` bridge**: `paperLagrangian`, `paperAugLagrangian`,
   `paperAugLagrangianEReal`, continuous linear splitting operators `admmSplitOpA`,
   `admmSplitOpB`, `admmSplitRhs`, `admmSplitDual`, and the exact bridge
   `paperAugLagrangianEReal_eq_admmAugLagrangian` to `ADMM.admmAugLagrangian`.
2. **Momentum $\mathbf{m}$-update (`\label{eq:update-m}`)**: sparse SPD system operator
   `admmMomentumMatrix`, `admmMomentumApply`, right-hand side `admmMomentumRHS`, closed-form
   inverse update `admmMomentumUpdate`, symmetry `isHermitian_admmMomentumMatrix`, positive
   definiteness `posDef_admmMomentumMatrix`, and global optimality equivalences
   `isMinOn_paperAugLagrangian_m_iff_eq` and `isMinOn_paperAugLagrangian_m_iff_update`.
3. **Capacity slack $\mathbf{q}$-update (`\label{eq:update-q}`)**: elementwise Greenshields box
   clamping `fdClamp`, feasibility `fdClamp_mem_admissibleFDSet`, optimality equivalence
   `isMinOn_paperAugLagrangian_q_iff_eq_fdClamp`, and Euclidean projection identity
   `nearestPointProj_admissibleFDSet_eq_fdClamp` bridging to `Metric.nearestPointProj` and
   `ADMM.isAdmmZMin_charIndicator_iff_nearestPointProj`.
4. **Density $\boldsymbol{\rho}$-update (`\label{eq:update-rho}`)**: real objective
   `rhoSubproblemObj` and extended-real guarded objective `ennRhoSubproblemObj`, strict convexity
   `strictConvexOn_rhoSubproblemObj`, uniqueness `unique_isMinOn_rhoSubproblemObj_pos`,
   existence and uniqueness on nonnegative trajectories
   `existsUnique_isMinOn_ennRhoSubproblemObj_nonneg`, and block-tridiagonal first-order optimality
   `isMinOn_rhoSubproblemObj_pos_iff_blockTridiagonal`.
5. **Dual updates, Algorithm 1 (`\label{alg:admm}`), KKT optimality, and ergodic convergence**:
   `admmLambdaUpdate`, `admmPhiUpdate`, `IsPaperADMMIter`, joint convexity
   `jointConvexOn_discreteKineticEnergy` and `convex_discreteFDSlackFeasibleSet`, fixed-point
   saddle-point and global optimality theorems (`fixedPoint_primal_feasible_and_saddle`,
   `isMinOn_discreteFDPosFeasibleSet_of_fixedPoint`, `isDiscreteFDOpt_of_fixedPoint`,
   `isDiscreteFDSlackOpt_of_fixedPoint`), ergodic $O(1/N)$ convergence
   `admm_fixedDensity_ergodic_rate`, and a connected 3-vertex path witness
   `path3_admm_fixedPoint_nonvacuity`.

## Main declarations

- `Papers.«arxiv-2511.00500».paperAugLagrangian`, `paperAugLagrangianEReal`,
  `paperAugLagrangianEReal_eq_admmAugLagrangian`.
- `Papers.«arxiv-2511.00500».admmMomentumMatrix`, `admmMomentumApply`, `admmMomentumRHS`,
  `admmMomentumUpdate`, `isHermitian_admmMomentumMatrix`, `posDef_admmMomentumMatrix`,
  `isMinOn_paperAugLagrangian_m_iff_eq`, `isMinOn_paperAugLagrangian_m_iff_update`.
- `Papers.«arxiv-2511.00500».fdClamp`, `fdClamp_mem_admissibleFDSet`,
  `isMinOn_paperAugLagrangian_q_iff_eq_fdClamp`, `nearestPointProj_admissibleFDSet_eq_fdClamp`.
- `Papers.«arxiv-2511.00500».rhoSubproblemObj`, `ennRhoSubproblemObj`,
  `strictConvexOn_rhoSubproblemObj`, `unique_isMinOn_rhoSubproblemObj_pos`,
  `existsUnique_isMinOn_ennRhoSubproblemObj_nonneg`,
  `isMinOn_rhoSubproblemObj_pos_iff_blockTridiagonal`.
- `Papers.«arxiv-2511.00500».admmLambdaUpdate`, `admmPhiUpdate`, `IsPaperADMMIter`,
  `jointConvexOn_discreteKineticEnergy`, `convex_discreteFDSlackFeasibleSet`,
  `fixedPoint_primal_feasible_and_saddle`, `isDiscreteFDOpt_of_fixedPoint`,
  `isDiscreteFDSlackOpt_of_fixedPoint`, `admm_fixedDensity_ergodic_rate`,
  `path3_admm_fixedPoint_nonvacuity`.

## Source correspondence

- `main.tex`, Section 4.1 (`\label{sec:optimization}`,
  lines 402–472): augmented Lagrangian (lines 411–420), momentum update `\label{eq:update-m}`
  (lines 425–433), capacity slack projection `\label{eq:update-q}` (lines 435–440), density
  subproblem `\label{eq:update-rho}` (lines 442–452), dual ascent `\label{eq:update-dual}`
  (lines 453–458), and Algorithm 1 `\label{alg:admm}` (lines 460–471).
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2511_00500

/-! ### 1. Augmented Lagrangian and `ADMM` Bridge -/

section AugmentedLagrangian

/-- Real-valued augmented Lagrangian for the discrete FD-constrained optimal transport splitting
$\mathcal{L}(\boldsymbol{\rho}, \mathbf{m}, \mathbf{q}; \lambda, \phi)$ without the indicator term
$\iota_{\mathcal{K}_{\mathrm{FD}}(\boldsymbol{\rho})}(\mathbf{q})$. -/
def paperAugLagrangian {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) (β γ : ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (m q : Fin k → E → ℝ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) : ℝ :=
  discreteKineticEnergy k tail head ρ₀ ρK ρ m +
    (∑ i : Fin k, dotProduct (lam i)
      (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ i)) +
    (β / 2) * (∑ i : Fin k, dotProduct
      (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ i)
      (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ i)) +
    (∑ i : Fin k, dotProduct (phi i) (m i - q i)) +
    (γ / 2) * (∑ i : Fin k, dotProduct (m i - q i) (m i - q i))

/-- Definitional unfolding of `paperAugLagrangian`. -/
theorem paperAugLagrangian_def {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) (β γ : ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (m q : Fin k → E → ℝ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    paperAugLagrangian k tail head ρ₀ ρK β γ ρ m q lam phi =
      discreteKineticEnergy k tail head ρ₀ ρK ρ m +
        (∑ i : Fin k, dotProduct (lam i)
          (Optimization.blockDivergence k tail head m i -
            Optimization.timeStepDiff k ρ₀ ρK ρ i)) +
        (β / 2) * (∑ i : Fin k, dotProduct
          (Optimization.blockDivergence k tail head m i -
            Optimization.timeStepDiff k ρ₀ ρK ρ i)
          (Optimization.blockDivergence k tail head m i -
            Optimization.timeStepDiff k ρ₀ ρK ρ i)) +
        (∑ i : Fin k, dotProduct (phi i) (m i - q i)) +
        (γ / 2) * (∑ i : Fin k, dotProduct (m i - q i) (m i - q i)) :=
  rfl

/-- Extended-real augmented Lagrangian
$\mathcal{L}(\boldsymbol{\rho}, \mathbf{m}, \mathbf{q}; \lambda, \phi) +
\iota_{\mathcal{K}_{\mathrm{FD}}(\boldsymbol{\rho})}(\mathbf{q})$ including the characteristic
indicator of `admissibleFDSet`. -/
def paperAugLagrangianEReal {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ) (β γ : ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (m q : Fin k → E → ℝ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) : EReal :=
  (paperAugLagrangian k tail head ρ₀ ρK β γ ρ m q lam phi : EReal) +
    VariationalAnalysis.charIndicator (admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ) q

/-- Definitional unfolding of `paperAugLagrangianEReal`. -/
theorem paperAugLagrangianEReal_def {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ)
    (β γ : ℝ) (ρ : Fin (k - 1) → V → ℝ) (m q : Fin k → E → ℝ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    paperAugLagrangianEReal k tail head v₀ rhoHat ρ₀ ρK β γ ρ m q lam phi =
      (paperAugLagrangian k tail head ρ₀ ρK β γ ρ m q lam phi : EReal) +
        VariationalAnalysis.charIndicator (admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ) q :=
  rfl

/-- On any admissible slack variable `q ∈ admissibleFDSet`, `paperAugLagrangianEReal` reduces to
the real-valued `paperAugLagrangian`. -/
theorem paperAugLagrangianEReal_of_mem {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (k : ℕ) (tail head : E → V) {v₀ rhoHat : E → ℝ} {ρ₀ ρK : V → ℝ}
    (β γ : ℝ) {ρ : Fin (k - 1) → V → ℝ} (m : Fin k → E → ℝ) {q : Fin k → E → ℝ}
    (hq : q ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    paperAugLagrangianEReal k tail head v₀ rhoHat ρ₀ ρK β γ ρ m q lam phi =
      (paperAugLagrangian k tail head ρ₀ ρK β γ ρ m q lam phi : EReal) := by
  rw [paperAugLagrangianEReal_def, VariationalAnalysis.charIndicator_of_mem hq, add_zero]

/-- Outside `admissibleFDSet`, `paperAugLagrangianEReal` equals `⊤`. -/
theorem paperAugLagrangianEReal_of_notMem {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (k : ℕ) (tail head : E → V) {v₀ rhoHat : E → ℝ} {ρ₀ ρK : V → ℝ}
    (β γ : ℝ) {ρ : Fin (k - 1) → V → ℝ} (m : Fin k → E → ℝ) {q : Fin k → E → ℝ}
    (hq : q ∉ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    paperAugLagrangianEReal k tail head v₀ rhoHat ρ₀ ρK β γ ρ m q lam phi = ⊤ := by
  rw [paperAugLagrangianEReal_def, VariationalAnalysis.charIndicator_of_notMem hq,
    EReal.coe_add_top]

/-- Rescaled momentum block operator
$A(\mathbf{m}) = (\sqrt{\beta}\,\mathbf{D}\mathbf{m},\; \sqrt{\gamma}\,\mathbf{m})$
mapping `EuclideanSpace ℝ (Fin k × E)` to
`EuclideanSpace ℝ ((Fin k × V) ⊕ (Fin k × E))`. -/
def admmSplitOpA {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (k : ℕ) (tail head : E → V) (β γ : ℝ) :
    EuclideanSpace ℝ (Fin k × E) →L[ℝ] EuclideanSpace ℝ ((Fin k × V) ⊕ (Fin k × E)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun m ↦ WithLp.toLp 2 (Sum.elim
        (fun iv ↦ √β * Optimization.blockDivergence k tail head (Function.curry (WithLp.ofLp m))
          iv.1 iv.2)
        (fun ie ↦ √γ * m ie))
      map_add' := fun m₁ m₂ ↦ by
        ext x
        rcases x with ⟨i, v⟩ | ⟨i, e⟩
        · have hcurry : Function.curry (WithLp.ofLp (m₁ + m₂)) =
              Function.curry (WithLp.ofLp m₁) + Function.curry (WithLp.ofLp m₂) := rfl
          simp only [PiLp.add_apply, Sum.elim_inl, hcurry, map_add, Pi.add_apply]
          ring
        · simp only [PiLp.add_apply, Sum.elim_inr]
          ring
      map_smul' := fun c m ↦ by
        ext x
        rcases x with ⟨i, v⟩ | ⟨i, e⟩
        · have hcurry : Function.curry (WithLp.ofLp (c • m)) =
              c • Function.curry (WithLp.ofLp m) := rfl
          simp only [PiLp.smul_apply, smul_eq_mul, Sum.elim_inl, hcurry, map_smul, Pi.smul_apply,
            RingHom.id_apply]
          ring
        · simp only [PiLp.smul_apply, smul_eq_mul, Sum.elim_inr, RingHom.id_apply]
          ring }

/-- Pointwise evaluation of `admmSplitOpA`. -/
@[simp, grind =]
theorem admmSplitOpA_apply {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (k : ℕ) (tail head : E → V) (β γ : ℝ) (m : EuclideanSpace ℝ (Fin k × E)) :
    admmSplitOpA k tail head β γ m = WithLp.toLp 2 (Sum.elim
      (fun iv ↦ √β * Optimization.blockDivergence k tail head (Function.curry (WithLp.ofLp m))
        iv.1 iv.2)
      (fun ie ↦ √γ * m ie)) :=
  rfl

/-- Rescaled consensus block operator
$B(\mathbf{q}) = (0,\; -\sqrt{\gamma}\,\mathbf{q})$
mapping `EuclideanSpace ℝ (Fin k × E)` to
`EuclideanSpace ℝ ((Fin k × V) ⊕ (Fin k × E))`. -/
def admmSplitOpB {V E : Type*} [Fintype V] [Fintype E] (k : ℕ) (γ : ℝ) :
    EuclideanSpace ℝ (Fin k × E) →L[ℝ] EuclideanSpace ℝ ((Fin k × V) ⊕ (Fin k × E)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ WithLp.toLp 2 (Sum.elim (fun _ : Fin k × V ↦ (0 : ℝ))
        (fun ie : Fin k × E ↦ -(√γ * q ie)))
      map_add' := fun q₁ q₂ ↦ by
        ext x
        rcases x with ⟨i, v⟩ | ⟨i, e⟩
        · simp
        · simp only [PiLp.add_apply, Sum.elim_inr]; ring
      map_smul' := fun c q ↦ by
        ext x
        rcases x with ⟨i, v⟩ | ⟨i, e⟩
        · simp
        · simp only [PiLp.smul_apply, smul_eq_mul, Sum.elim_inr, RingHom.id_apply]; ring }

/-- Pointwise evaluation of `admmSplitOpB`. -/
@[simp, grind =]
theorem admmSplitOpB_apply {V E : Type*} [Fintype V] [Fintype E] (k : ℕ) (γ : ℝ)
    (q : EuclideanSpace ℝ (Fin k × E)) :
    admmSplitOpB (V := V) k γ q = WithLp.toLp 2 (Sum.elim (fun _ : Fin k × V ↦ (0 : ℝ))
      (fun ie : Fin k × E ↦ -(√γ * q ie))) :=
  rfl

/-- Rescaled right-hand side vector
$c(\boldsymbol{\rho}) = (\sqrt{\beta}\,\Delta\boldsymbol{\rho}, 0)$
in `EuclideanSpace ℝ ((Fin k × V) ⊕ (Fin k × E))`. -/
def admmSplitRhs {V E : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (β : ℝ) :
    EuclideanSpace ℝ ((Fin k × V) ⊕ (Fin k × E)) :=
  WithLp.toLp 2 (Sum.elim
    (fun iv : Fin k × V ↦ √β * Optimization.timeStepDiff k ρ₀ ρK ρ iv.1 iv.2)
    (fun _ : Fin k × E ↦ (0 : ℝ)))

/-- Pointwise evaluation of `admmSplitRhs`. -/
@[simp, grind =]
theorem admmSplitRhs_apply {V E : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (β : ℝ) :
    admmSplitRhs (E := E) k ρ₀ ρK ρ β = WithLp.toLp 2 (Sum.elim
      (fun iv : Fin k × V ↦ √β * Optimization.timeStepDiff k ρ₀ ρK ρ iv.1 iv.2)
      (fun _ : Fin k × E ↦ (0 : ℝ))) :=
  rfl

/-- Rescaled dual multiplier vector
$\Lambda = ((\sqrt{\beta})^{-1}\lambda,\; (\sqrt{\gamma})^{-1}\phi)$
in `EuclideanSpace ℝ ((Fin k × V) ⊕ (Fin k × E))`. -/
def admmSplitDual {V E : Type*} (k : ℕ) (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ)
    (β γ : ℝ) : EuclideanSpace ℝ ((Fin k × V) ⊕ (Fin k × E)) :=
  WithLp.toLp 2 (Sum.elim
    (fun iv : Fin k × V ↦ (√β)⁻¹ * lam iv.1 iv.2)
    (fun ie : Fin k × E ↦ (√γ)⁻¹ * phi ie.1 ie.2))

/-- Pointwise evaluation of `admmSplitDual`. -/
@[simp, grind =]
theorem admmSplitDual_apply {V E : Type*} (k : ℕ) (lam : Fin k → V → ℝ)
    (phi : Fin k → E → ℝ) (β γ : ℝ) :
    admmSplitDual k lam phi β γ = WithLp.toLp 2 (Sum.elim
      (fun iv : Fin k × V ↦ (√β)⁻¹ * lam iv.1 iv.2)
      (fun ie : Fin k × E ↦ (√γ)⁻¹ * phi ie.1 ie.2)) :=
  rfl

private lemma euclideanSpace_sum_inner {α β : Type*} [Fintype α] [Fintype β]
    (u v : EuclideanSpace ℝ (α ⊕ β)) :
    ⟪u, v⟫_ℝ = (∑ a : α, u (.inl a) * v (.inl a)) + (∑ b : β, u (.inr b) * v (.inr b)) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp [RCLike.inner_apply, mul_comm]

private lemma euclideanSpace_sum_norm_sq {α β : Type*} [Fintype α] [Fintype β]
    (u : EuclideanSpace ℝ (α ⊕ β)) :
    ‖u‖ ^ 2 = (∑ a : α, u (.inl a) ^ 2) + (∑ b : β, u (.inr b) ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  simp [Real.norm_eq_abs, sq_abs]

private lemma paperAugLagrangian_eq_admmSplitQuad_real {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (k : ℕ) (tail head : E → V)
    (ρ₀ ρK : V → ℝ) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (ρ : Fin (k - 1) → V → ℝ) (m q : Fin k → E → ℝ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    let r : EuclideanSpace ℝ ((Fin k × V) ⊕ (Fin k × E)) :=
      admmSplitOpA k tail head β γ (WithLp.toLp 2 (Function.uncurry m)) +
        admmSplitOpB k γ (WithLp.toLp 2 (Function.uncurry q)) -
        admmSplitRhs k ρ₀ ρK ρ β
    paperAugLagrangian k tail head ρ₀ ρK β γ ρ m q lam phi =
      discreteKineticEnergy k tail head ρ₀ ρK ρ m +
        (⟪admmSplitDual k lam phi β γ, r⟫_ℝ + (1 / 2 : ℝ) * ‖r‖ ^ 2) := by
  intro r
  have hsβ : √β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hsγ : √γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have hcurry_m : Function.curry (WithLp.ofLp (WithLp.toLp 2 (Function.uncurry m))) = m :=
    Function.curry_uncurry m
  have hr_inl (iv : Fin k × V) : r (.inl iv) =
      √β * (Optimization.blockDivergence k tail head m iv.1 iv.2 -
        Optimization.timeStepDiff k ρ₀ ρK ρ iv.1 iv.2) := by
    simp only [r, PiLp.sub_apply, PiLp.add_apply, admmSplitOpA_apply, admmSplitOpB_apply,
      admmSplitRhs_apply, Sum.elim_inl, hcurry_m]
    ring
  have hr_inr (ie : Fin k × E) : r (.inr ie) = √γ * (m ie.1 ie.2 - q ie.1 ie.2) := by
    simp only [r, PiLp.sub_apply, PiLp.add_apply, admmSplitOpA_apply, admmSplitOpB_apply,
      admmSplitRhs_apply, Sum.elim_inr]
    change √γ * m ie.1 ie.2 + -(√γ * q ie.1 ie.2) - 0 = √γ * (m ie.1 ie.2 - q ie.1 ie.2)
    ring
  have hinner : ⟪admmSplitDual k lam phi β γ, r⟫_ℝ =
      (∑ i : Fin k, dotProduct (lam i)
        (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ i)) +
      (∑ i : Fin k, dotProduct (phi i) (m i - q i)) := by
    rw [euclideanSpace_sum_inner]
    simp only [admmSplitDual_apply, Sum.elim_inl, Sum.elim_inr, hr_inl, hr_inr,
      Fintype.sum_prod_type, dotProduct, Pi.sub_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      field_simp [hsβ]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      field_simp [hsγ]
  have hnorm : (1 / 2 : ℝ) * ‖r‖ ^ 2 =
      (β / 2) * (∑ i : Fin k, dotProduct
        (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ i)
        (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ i)) +
      (γ / 2) * (∑ i : Fin k, dotProduct (m i - q i) (m i - q i)) := by
    rw [euclideanSpace_sum_norm_sq]
    simp only [hr_inl, hr_inr, mul_pow, Real.sq_sqrt hβ.le, Real.sq_sqrt hγ.le,
      Fintype.sum_prod_type, dotProduct, Pi.sub_apply]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
  rw [paperAugLagrangian_def, hinner, hnorm]
  ring

/-- Exact equivalence between `paperAugLagrangianEReal` and `ADMM.admmAugLagrangian` on
`EuclideanSpace ℝ (Fin k × E)` for all positive penalty parameters `0 < β` and `0 < γ`. -/
theorem paperAugLagrangianEReal_eq_admmAugLagrangian {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ)
    (ρ₀ ρK : V → ℝ) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (ρ : Fin (k - 1) → V → ℝ) (m q : Fin k → E → ℝ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    paperAugLagrangianEReal k tail head v₀ rhoHat ρ₀ ρK β γ ρ m q lam phi =
      ADMM.admmAugLagrangian
        (fun u : EuclideanSpace ℝ (Fin k × E) ↦
          (discreteKineticEnergy k tail head ρ₀ ρK ρ (Function.curry (WithLp.ofLp u)) : EReal))
        (fun w : EuclideanSpace ℝ (Fin k × E) ↦
          VariationalAnalysis.charIndicator
            (admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ) (Function.curry (WithLp.ofLp w)))
        (admmSplitOpA k tail head β γ)
        (admmSplitOpB k γ)
        (admmSplitRhs k ρ₀ ρK ρ β)
        1
        (WithLp.toLp 2 (Function.uncurry m))
        (WithLp.toLp 2 (Function.uncurry q))
        (admmSplitDual k lam phi β γ) := by
  have hcurry_m : Function.curry (WithLp.ofLp (WithLp.toLp 2 (Function.uncurry m))) = m :=
    Function.curry_uncurry m
  have hcurry_q : Function.curry (WithLp.ofLp (WithLp.toLp 2 (Function.uncurry q))) = q :=
    Function.curry_uncurry q
  rw [ADMM.admmAugLagrangian_eq, hcurry_m, hcurry_q, paperAugLagrangianEReal_def,
    paperAugLagrangian_eq_admmSplitQuad_real k tail head ρ₀ ρK hβ hγ ρ m q lam phi,
    EReal.coe_add, add_right_comm]

end AugmentedLagrangian

/-! ### 2. Momentum $\mathbf{m}$-Update (`\label{eq:update-m}`) -/

section MomentumUpdate

/-- Vertex–edge directed incidence matrix $D_{\mathrm{step}} \in \mathbb{R}^{V \times E}$
mapping edge momentum $m \in \mathbb{R}^E$ to vertex divergence
$(\nabla \cdot m)_v = \sum_{\mathrm{head}(e) = v} m_e - \sum_{\mathrm{tail}(e) = v} m_e$. -/
def stepIncidenceMatrix {V E : Type*} [DecidableEq V] (tail head : E → V) : Matrix V E ℝ :=
  Matrix.of fun v e ↦ (if head e = v then (1 : ℝ) else 0) - (if tail e = v then (1 : ℝ) else 0)

/-- Entrywise evaluation of `stepIncidenceMatrix`. -/
@[simp, grind =]
theorem stepIncidenceMatrix_apply {V E : Type*} [DecidableEq V] (tail head : E → V)
    (v : V) (e : E) :
    stepIncidenceMatrix tail head v e =
      (if head e = v then (1 : ℝ) else 0) - (if tail e = v then (1 : ℝ) else 0) :=
  rfl

/-- Matrix-vector product `stepIncidenceMatrix tail head *ᵥ m` equals
`Optimization.networkDivergence tail head m`. -/
theorem stepIncidenceMatrix_mulVec {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (m : E → ℝ) :
    stepIncidenceMatrix tail head *ᵥ m = Optimization.networkDivergence tail head m := by
  ext v
  simp only [Matrix.mulVec, dotProduct, stepIncidenceMatrix_apply,
    Optimization.networkDivergence_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_filter,
    ite_mul, one_mul, zero_mul]

/-- Transpose matrix-vector product `(stepIncidenceMatrix tail head)ᵀ *ᵥ x` equals
`Optimization.networkGradient tail head x`. -/
theorem stepIncidenceMatrix_transpose_mulVec {V E : Type*} [Fintype V] [DecidableEq V]
    (tail head : E → V) (x : V → ℝ) :
    (stepIncidenceMatrix tail head)ᵀ *ᵥ x = Optimization.networkGradient tail head x := by
  ext e
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, stepIncidenceMatrix_apply,
    Optimization.networkGradient_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Block-diagonal directed incidence matrix
$\mathbf{D} \in \mathbb{R}^{(k \times V) \times (k \times E)}$ across `k` time steps. -/
def blockIncidenceMatrix {V E : Type*} [DecidableEq V] (k : ℕ) (tail head : E → V) :
    Matrix (Fin k × V) (Fin k × E) ℝ :=
  Matrix.of fun iv je ↦ if iv.1 = je.1 then stepIncidenceMatrix tail head iv.2 je.2 else 0

/-- Entrywise evaluation of `blockIncidenceMatrix`. -/
@[simp, grind =]
theorem blockIncidenceMatrix_apply {V E : Type*} [DecidableEq V] (k : ℕ) (tail head : E → V)
    (iv : Fin k × V) (je : Fin k × E) :
    blockIncidenceMatrix k tail head iv je =
      if iv.1 = je.1 then stepIncidenceMatrix tail head iv.2 je.2 else 0 :=
  rfl

/-- Matrix-vector product `blockIncidenceMatrix k tail head *ᵥ Function.uncurry m` equals
`Function.uncurry (Optimization.blockDivergence k tail head m)`. -/
theorem blockIncidenceMatrix_mulVec {V E : Type*} [Fintype E] [DecidableEq V]
    (k : ℕ) (tail head : E → V) (m : Fin k → E → ℝ) :
    blockIncidenceMatrix k tail head *ᵥ Function.uncurry m =
      Function.uncurry (Optimization.blockDivergence k tail head m) := by
  ext ⟨i, v⟩
  simp only [Matrix.mulVec, dotProduct, blockIncidenceMatrix_apply, Fintype.sum_prod_type,
    Function.uncurry_apply_pair, Optimization.blockDivergence_apply, ite_mul, zero_mul]
  have hsum : (∑ x : Fin k, ∑ x_1 : E,
      (if i = x then stepIncidenceMatrix tail head v x_1 * m x x_1 else 0)) =
      ∑ e : E, stepIncidenceMatrix tail head v e * m i e := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [ite_eq_right hji.symm]
    · intro hi_abs
      exact absurd (Finset.mem_univ i) hi_abs
  rw [hsum]
  exact congrFun (stepIncidenceMatrix_mulVec tail head (m i)) v

/-- Transpose matrix-vector product `(blockIncidenceMatrix k tail head)ᵀ *ᵥ Function.uncurry u`
equals `Function.uncurry (fun i ↦ Optimization.networkGradient tail head (u i))`. -/
theorem blockIncidenceMatrix_transpose_mulVec {V E : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (tail head : E → V) (u : Fin k → V → ℝ) :
    (blockIncidenceMatrix k tail head)ᵀ *ᵥ Function.uncurry u =
      Function.uncurry (fun i ↦ Optimization.networkGradient tail head (u i)) := by
  ext ⟨i, e⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, blockIncidenceMatrix_apply,
    Fintype.sum_prod_type, Function.uncurry_apply_pair, ite_mul, zero_mul]
  have hsum : (∑ x : Fin k, ∑ x_1 : V,
      (if x = i then stepIncidenceMatrix tail head x_1 e * u x x_1 else 0)) =
      ∑ v : V, stepIncidenceMatrix tail head v e * u i v := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [ite_eq_right hji]
    · intro hi_abs
      exact absurd (Finset.mem_univ i) hi_abs
  rw [hsum]
  exact congrFun (stepIncidenceMatrix_transpose_mulVec tail head (u i)) e

/-- Sparse symmetric positive definite operator for the momentum $\mathbf{m}$-subproblem:
$H(\boldsymbol{\rho}, \beta, \gamma) := W(\boldsymbol{\rho}) + \beta \mathbf{D}^\top \mathbf{D}
+ \gamma I$. -/
def admmMomentumMatrix {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ)
    (β γ : ℝ) : Matrix (Fin k × E) (Fin k × E) ℝ :=
  fullKineticWeight k tail head ρ₀ ρK ρ +
    β • ((blockIncidenceMatrix k tail head)ᵀ * blockIncidenceMatrix k tail head) +
    γ • (1 : Matrix (Fin k × E) (Fin k × E) ℝ)

/-- Definitional unfolding of `admmMomentumMatrix`. -/
theorem admmMomentumMatrix_def {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ)
    (β γ : ℝ) :
    admmMomentumMatrix k tail head ρ₀ ρK ρ β γ =
      fullKineticWeight k tail head ρ₀ ρK ρ +
        β • ((blockIncidenceMatrix k tail head)ᵀ * blockIncidenceMatrix k tail head) +
        γ • (1 : Matrix (Fin k × E) (Fin k × E) ℝ) :=
  rfl

/-- Linear operator action $m \mapsto (W(\boldsymbol{\rho}) + \beta \mathbf{D}^\top \mathbf{D} +
\gamma I) m$ for the momentum subproblem. -/
def admmMomentumApply {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ)
    (β γ : ℝ) (m : Fin k → E → ℝ) : Fin k → E → ℝ :=
  Function.curry (admmMomentumMatrix k tail head ρ₀ ρK ρ β γ *ᵥ Function.uncurry m)

/-- Definitional unfolding of `admmMomentumApply`. -/
theorem admmMomentumApply_def {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ)
    (β γ : ℝ) (m : Fin k → E → ℝ) :
    admmMomentumApply k tail head ρ₀ ρK ρ β γ m =
      Function.curry (admmMomentumMatrix k tail head ρ₀ ρK ρ β γ *ᵥ Function.uncurry m) :=
  rfl

/-- Explicit step-by-step evaluation of `admmMomentumApply`:
$(H(\boldsymbol{\rho}, \beta, \gamma) \mathbf{m})_{i, e} = (W_i(\boldsymbol{\rho}) m_i)_e +
\beta (\nabla (\nabla \cdot m_i))_e + \gamma m_i(e)$. -/
theorem admmMomentumApply_apply {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (β γ : ℝ) (m : Fin k → E → ℝ) (i : Fin k) (e : E) :
    admmMomentumApply k tail head ρ₀ ρK ρ β γ m i e =
      (stepKineticWeight k tail head ρ₀ ρK ρ i *ᵥ m i) e +
        β * Optimization.networkGradient tail head
          (Optimization.blockDivergence k tail head m i) e +
        γ * m i e := by
  rw [admmMomentumApply_def, Function.curry_apply, admmMomentumMatrix_def]
  simp only [add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have hW : (fullKineticWeight k tail head ρ₀ ρK ρ *ᵥ Function.uncurry m) (i, e) =
      (stepKineticWeight k tail head ρ₀ ρK ρ i *ᵥ m i) e := by
    simp only [Matrix.mulVec, dotProduct, fullKineticWeight_apply, Fintype.sum_prod_type,
      Function.uncurry_apply_pair, ite_mul, zero_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [ite_eq_right hji.symm]
    · intro hi_abs
      exact absurd (Finset.mem_univ i) hi_abs
  have hD : (((blockIncidenceMatrix k tail head)ᵀ * blockIncidenceMatrix k tail head) *ᵥ
      Function.uncurry m) (i, e) =
      Optimization.networkGradient tail head (Optimization.blockDivergence k tail head m i) e := by
    rw [← Matrix.mulVec_mulVec, blockIncidenceMatrix_mulVec, blockIncidenceMatrix_transpose_mulVec,
      Function.uncurry_apply_pair]
  rw [hW, hD]
  rfl

/-- Right-hand side of the momentum subproblem normal equation `\label{eq:update-m}`:
$\beta \mathbf{D}^\top \Delta\boldsymbol{\rho} - \mathbf{D}^\top \lambda + \gamma \mathbf{q}
- \phi$. -/
def admmMomentumRHS {V E : Type*} (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (β γ : ℝ) (q : Fin k → E → ℝ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) : Fin k → E → ℝ :=
  fun i e ↦
    β * Optimization.networkGradient tail head (Optimization.timeStepDiff k ρ₀ ρK ρ i) e -
      Optimization.networkGradient tail head (lam i) e + γ * q i e - phi i e

/-- Definitional unfolding of `admmMomentumRHS`. -/
theorem admmMomentumRHS_def {V E : Type*} (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (β γ : ℝ) (q : Fin k → E → ℝ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    admmMomentumRHS k tail head ρ₀ ρK ρ β γ q lam phi = fun i e ↦
      β * Optimization.networkGradient tail head (Optimization.timeStepDiff k ρ₀ ρK ρ i) e -
        Optimization.networkGradient tail head (lam i) e + γ * q i e - phi i e :=
  rfl

/-- Pointwise evaluation of `admmMomentumRHS`. -/
@[simp, grind =]
theorem admmMomentumRHS_apply {V E : Type*} (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (β γ : ℝ) (q : Fin k → E → ℝ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) (i : Fin k) (e : E) :
    admmMomentumRHS k tail head ρ₀ ρK ρ β γ q lam phi i e =
      β * Optimization.networkGradient tail head (Optimization.timeStepDiff k ρ₀ ρK ρ i) e -
        Optimization.networkGradient tail head (lam i) e + γ * q i e - phi i e :=
  rfl

/-- Closed-form inverse update for the momentum subproblem:
$\mathbf{m}^{t+1} = H(\boldsymbol{\rho}^t, \beta, \gamma)^{-1}
(\beta \mathbf{D}^\top \Delta\boldsymbol{\rho}^t - \mathbf{D}^\top \lambda^t +
\gamma \mathbf{q}^t - \phi^t)$. -/
def admmMomentumUpdate {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ)
    (β γ : ℝ) (q : Fin k → E → ℝ) (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    Fin k → E → ℝ :=
  Function.curry ((admmMomentumMatrix k tail head ρ₀ ρK ρ β γ)⁻¹ *ᵥ
    Function.uncurry (admmMomentumRHS k tail head ρ₀ ρK ρ β γ q lam phi))

/-- Definitional unfolding of `admmMomentumUpdate`. -/
theorem admmMomentumUpdate_def {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ)
    (β γ : ℝ) (q : Fin k → E → ℝ) (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    admmMomentumUpdate k tail head ρ₀ ρK ρ β γ q lam phi =
      Function.curry ((admmMomentumMatrix k tail head ρ₀ ρK ρ β γ)⁻¹ *ᵥ
        Function.uncurry (admmMomentumRHS k tail head ρ₀ ρK ρ β γ q lam phi)) :=
  rfl

/-- `admmMomentumMatrix` is Hermitian (real symmetric) for all parameters. -/
theorem isHermitian_admmMomentumMatrix {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (β γ : ℝ) :
    (admmMomentumMatrix k tail head ρ₀ ρK ρ β γ).IsHermitian := by
  ext a b
  have hW := congr_fun (congr_fun (isHermitian_fullKineticWeight k tail head ρ₀ ρK ρ).eq a) b
  rw [admmMomentumMatrix_def]
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hW ⊢
  rw [hW]
  have hD : (∑ x : Fin k × V, blockIncidenceMatrix k tail head x b *
      blockIncidenceMatrix k tail head x a) =
      ∑ x : Fin k × V, blockIncidenceMatrix k tail head x a *
        blockIncidenceMatrix k tail head x b :=
    Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  rw [hD]
  congr 1
  congr 1
  by_cases hab : b = a
  · subst hab; simp
  · simp [ite_eq_right hab, ite_eq_right (Ne.symm hab)]

/-- `admmMomentumMatrix` is strictly positive definite whenever all trajectory densities are
nonnegative, `0 ≤ β`, and `0 < γ`. -/
theorem posDef_admmMomentumMatrix {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (k : ℕ) (tail head : E → V) {ρ₀ ρK : V → ℝ}
    {ρ : Fin (k - 1) → V → ℝ} (hρ : ∀ s v, 0 ≤ Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    (admmMomentumMatrix k tail head ρ₀ ρK ρ β γ).PosDef := by
  refine ⟨isHermitian_admmMomentumMatrix k tail head ρ₀ ρK ρ β γ, fun x hx ↦ ?_⟩
  have hW_psd := posSemidef_fullKineticWeight k tail head hρ
  have hW_nn : 0 ≤ x.sum fun a xa ↦ x.sum fun b xb ↦
      star xa * fullKineticWeight k tail head ρ₀ ρK ρ a b * xb :=
    hW_psd.2 x
  have hD_nn : 0 ≤ x.sum fun a xa ↦ x.sum fun b xb ↦
      star xa * (((blockIncidenceMatrix k tail head)ᵀ *
        blockIncidenceMatrix k tail head) a b) * xb := by
    have heq : (x.sum fun a xa ↦ x.sum fun b xb ↦
        star xa * (((blockIncidenceMatrix k tail head)ᵀ *
          blockIncidenceMatrix k tail head) a b) * xb) =
        ∑ iv : Fin k × V, (∑ a ∈ x.support, x a * blockIncidenceMatrix k tail head iv a) ^ 2 := by
      simp only [Finsupp.sum, star_trivial, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]
      calc
        (∑ a ∈ x.support, ∑ b ∈ x.support,
            ∑ iv : Fin k × V, x a * (blockIncidenceMatrix k tail head iv a *
              blockIncidenceMatrix k tail head iv b) * x b)
          = ∑ a ∈ x.support, ∑ iv : Fin k × V, ∑ b ∈ x.support,
              (x a * blockIncidenceMatrix k tail head iv a) *
                (x b * blockIncidenceMatrix k tail head iv b) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun iv _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        _ = ∑ iv : Fin k × V, ∑ a ∈ x.support, ∑ b ∈ x.support,
              (x a * blockIncidenceMatrix k tail head iv a) *
                (x b * blockIncidenceMatrix k tail head iv b) :=
            Finset.sum_comm
        _ = ∑ iv : Fin k × V,
              (∑ a ∈ x.support, x a * blockIncidenceMatrix k tail head iv a) ^ 2 := by
            refine Finset.sum_congr rfl fun iv _ ↦ ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    rw [heq]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨a₀, ha₀⟩ := Finsupp.ne_iff.mp hx
  have ha₀_mem : a₀ ∈ x.support := Finsupp.mem_support_iff.mpr ha₀
  have hI_pos : 0 < x.sum fun a xa ↦ x.sum fun b xb ↦
      star xa * (γ • (1 : Matrix (Fin k × E) (Fin k × E) ℝ) a b) * xb := by
    have heq : (x.sum fun a xa ↦ x.sum fun b xb ↦
        star xa * (γ • (1 : Matrix (Fin k × E) (Fin k × E) ℝ) a b) * xb) =
        ∑ a ∈ x.support, γ * (x a * x a) := by
      simp only [Finsupp.sum, star_trivial, smul_eq_mul, Matrix.one_apply]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp; ring
      · intro b _ hba
        rw [ite_eq_right hba.symm]
        ring
      · intro ha_abs
        exact absurd ha ha_abs
    rw [heq]
    have ha₀_pos : 0 < γ * (x a₀ * x a₀) := mul_pos hγ (mul_self_pos.mpr ha₀)
    exact lt_of_lt_of_le ha₀_pos
      (Finset.single_le_sum (fun a _ ↦ mul_nonneg hγ.le (mul_self_nonneg (x a))) ha₀_mem)
  have hsplit : (x.sum fun a xa ↦ x.sum fun b xb ↦
      star xa * admmMomentumMatrix k tail head ρ₀ ρK ρ β γ a b * xb) =
      (x.sum fun a xa ↦ x.sum fun b xb ↦
        star xa * fullKineticWeight k tail head ρ₀ ρK ρ a b * xb) +
      β * (x.sum fun a xa ↦ x.sum fun b xb ↦
        star xa * (((blockIncidenceMatrix k tail head)ᵀ *
          blockIncidenceMatrix k tail head) a b) * xb) +
      (x.sum fun a xa ↦ x.sum fun b xb ↦
        star xa * (γ • (1 : Matrix (Fin k × E) (Fin k × E) ℝ) a b) * xb) := by
    rw [admmMomentumMatrix_def]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, add_mul,
      Finsupp.sum_add, Finsupp.mul_sum]
    congr 1
    congr 1
    refine Finsupp.sum_congr fun a _ ↦ Finsupp.sum_congr fun b _ ↦ by ring
  rw [hsplit]
  nlinarith

/-- Quadratic program representation of `m ↦ paperAugLagrangian ... ρ m q lam phi` in terms of
`Optimization.qpObj` and `admmMomentumMatrix`. -/
theorem paperAugLagrangian_eq_qpObj {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) (β γ : ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (m q : Fin k → E → ℝ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    paperAugLagrangian k tail head ρ₀ ρK β γ ρ m q lam phi =
      Optimization.qpObj
        (admmMomentumMatrix k tail head ρ₀ ρK ρ β γ)
        (-Function.uncurry (admmMomentumRHS k tail head ρ₀ ρK ρ β γ q lam phi))
        (Function.uncurry m) +
      (-(∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiff k ρ₀ ρK ρ i)) +
        (β / 2) * (∑ i : Fin k, dotProduct
          (Optimization.timeStepDiff k ρ₀ ρK ρ i) (Optimization.timeStepDiff k ρ₀ ρK ρ i)) -
        (∑ i : Fin k, dotProduct (phi i) (q i)) +
        (γ / 2) * (∑ i : Fin k, dotProduct (q i) (q i))) := by
  rw [paperAugLagrangian_def, Optimization.qpObj_def, discreteKineticEnergy_eq_fullQuadForm,
    admmMomentumMatrix_def]
  have huHu : Function.uncurry m ⬝ᵥ ((fullKineticWeight k tail head ρ₀ ρK ρ +
      β • ((blockIncidenceMatrix k tail head)ᵀ * blockIncidenceMatrix k tail head) +
      γ • (1 : Matrix (Fin k × E) (Fin k × E) ℝ)) *ᵥ Function.uncurry m) =
      Function.uncurry m ⬝ᵥ (fullKineticWeight k tail head ρ₀ ρK ρ *ᵥ Function.uncurry m) +
      β * (∑ i : Fin k, dotProduct (Optimization.blockDivergence k tail head m i)
        (Optimization.blockDivergence k tail head m i)) +
      γ * (∑ i : Fin k, dotProduct (m i) (m i)) := by
    simp only [add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.one_mulVec]
    congr 1
    · congr 1
      rw [← Matrix.mulVec_mulVec, blockIncidenceMatrix_mulVec,
        blockIncidenceMatrix_transpose_mulVec]
      simp only [dotProduct, Fintype.sum_prod_type, Function.uncurry_apply_pair]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change dotProduct (m i)
          (Optimization.networkGradient tail head (Optimization.blockDivergence k tail head m i)) =
        dotProduct (Optimization.blockDivergence k tail head m i)
          (Optimization.blockDivergence k tail head m i)
      rw [← Optimization.dotProduct_networkDivergence]
      rfl
    · simp only [dotProduct, Fintype.sum_prod_type, Function.uncurry_apply_pair]
  have hbu : (-Function.uncurry (admmMomentumRHS k tail head ρ₀ ρK ρ β γ q lam phi)) ⬝ᵥ
      Function.uncurry m =
      (∑ i : Fin k, dotProduct (lam i) (Optimization.blockDivergence k tail head m i)) -
      β * (∑ i : Fin k, dotProduct (Optimization.blockDivergence k tail head m i)
        (Optimization.timeStepDiff k ρ₀ ρK ρ i)) -
      γ * (∑ i : Fin k, dotProduct (m i) (q i)) +
      (∑ i : Fin k, dotProduct (phi i) (m i)) := by
    have h1 : (∑ i : Fin k, ∑ e : E,
        Optimization.networkGradient tail head (Optimization.timeStepDiff k ρ₀ ρK ρ i) e * m i e) =
        ∑ i : Fin k, dotProduct (Optimization.blockDivergence k tail head m i)
          (Optimization.timeStepDiff k ρ₀ ρK ρ i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change dotProduct
          (Optimization.networkGradient tail head (Optimization.timeStepDiff k ρ₀ ρK ρ i)) (m i) =
        dotProduct (Optimization.blockDivergence k tail head m i)
          (Optimization.timeStepDiff k ρ₀ ρK ρ i)
      rw [dotProduct_comm, ← Optimization.dotProduct_networkDivergence]
      rfl
    have h2 : (∑ i : Fin k, ∑ e : E,
        Optimization.networkGradient tail head (lam i) e * m i e) =
        ∑ i : Fin k, dotProduct (lam i) (Optimization.blockDivergence k tail head m i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change dotProduct (Optimization.networkGradient tail head (lam i)) (m i) =
        dotProduct (lam i) (Optimization.blockDivergence k tail head m i)
      rw [dotProduct_comm, ← Optimization.dotProduct_networkDivergence, dotProduct_comm]
      rfl
    have h3 : (-Function.uncurry (admmMomentumRHS k tail head ρ₀ ρK ρ β γ q lam phi)) ⬝ᵥ
        Function.uncurry m =
        ∑ i : Fin k, ∑ e : E,
          (Optimization.networkGradient tail head (lam i) e * m i e -
            β * (Optimization.networkGradient tail head
              (Optimization.timeStepDiff k ρ₀ ρK ρ i) e * m i e) -
            γ * (m i e * q i e) + phi i e * m i e) := by
      simp only [dotProduct, Fintype.sum_prod_type, Pi.neg_apply, Function.uncurry_apply_pair,
        admmMomentumRHS_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
    rw [h3]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, h2]
    rfl
  have hres : (∑ i : Fin k, dotProduct
      (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ i)
      (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ i)) =
      (∑ i : Fin k, dotProduct (Optimization.blockDivergence k tail head m i)
        (Optimization.blockDivergence k tail head m i)) -
      2 * (∑ i : Fin k, dotProduct (Optimization.blockDivergence k tail head m i)
        (Optimization.timeStepDiff k ρ₀ ρK ρ i)) +
      (∑ i : Fin k, dotProduct (Optimization.timeStepDiff k ρ₀ ρK ρ i)
        (Optimization.timeStepDiff k ρ₀ ρK ρ i)) := by
    simp only [dotProduct, Pi.sub_apply]
    have hpt (i : Fin k) (v : V) :
        (Optimization.blockDivergence k tail head m i v -
            Optimization.timeStepDiff k ρ₀ ρK ρ i v) *
          (Optimization.blockDivergence k tail head m i v -
            Optimization.timeStepDiff k ρ₀ ρK ρ i v) =
        Optimization.blockDivergence k tail head m i v *
          Optimization.blockDivergence k tail head m i v -
        2 * (Optimization.blockDivergence k tail head m i v *
          Optimization.timeStepDiff k ρ₀ ρK ρ i v) +
        Optimization.timeStepDiff k ρ₀ ρK ρ i v * Optimization.timeStepDiff k ρ₀ ρK ρ i v := by
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcons : (∑ i : Fin k, dotProduct (m i - q i) (m i - q i)) =
      (∑ i : Fin k, dotProduct (m i) (m i)) -
      2 * (∑ i : Fin k, dotProduct (m i) (q i)) +
      (∑ i : Fin k, dotProduct (q i) (q i)) := by
    simp only [dotProduct, Pi.sub_apply]
    have hpt (i : Fin k) (e : E) :
        (m i e - q i e) * (m i e - q i e) =
        m i e * m i e - 2 * (m i e * q i e) + q i e * q i e := by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hlin1 : (∑ i : Fin k, dotProduct (lam i)
      (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ i)) =
      (∑ i : Fin k, dotProduct (lam i) (Optimization.blockDivergence k tail head m i)) -
      (∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiff k ρ₀ ρK ρ i)) := by
    simp only [dotProduct_sub, Finset.sum_sub_distrib]
  have hlin2 : (∑ i : Fin k, dotProduct (phi i) (m i - q i)) =
      (∑ i : Fin k, dotProduct (phi i) (m i)) - (∑ i : Fin k, dotProduct (phi i) (q i)) := by
    simp only [dotProduct_sub, Finset.sum_sub_distrib]
  rw [huHu, hbu, hres, hcons, hlin1, hlin2]
  ring

/-- Global optimality characterization for the momentum $\mathbf{m}$-subproblem:
`m` minimizes `paperAugLagrangian` over `Set.univ` if and only if
`m = admmMomentumUpdate ... q lam phi`. -/
theorem isMinOn_paperAugLagrangian_m_iff_update {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (k : ℕ) (tail head : E → V) {ρ₀ ρK : V → ℝ}
    {ρ : Fin (k - 1) → V → ℝ} (hρ : ∀ s v, 0 ≤ Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (m q : Fin k → E → ℝ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    IsMinOn (fun m' ↦ paperAugLagrangian k tail head ρ₀ ρK β γ ρ m' q lam phi) Set.univ m ↔
      m = admmMomentumUpdate k tail head ρ₀ ρK ρ β γ q lam phi := by
  have hH : (admmMomentumMatrix k tail head ρ₀ ρK ρ β γ).PosDef :=
    posDef_admmMomentumMatrix k tail head hρ hβ hγ
  set b := Function.uncurry (admmMomentumRHS k tail head ρ₀ ρK ρ β γ q lam phi)
  have hmin_eq :
      IsMinOn (fun m' ↦ paperAugLagrangian k tail head ρ₀ ρK β γ ρ m' q lam phi) Set.univ m ↔
        IsMinOn (Optimization.qpObj (admmMomentumMatrix k tail head ρ₀ ρK ρ β γ) (-b)) Set.univ
          (Function.uncurry m) := by
    constructor
    · intro hm u _
      have hm' := hm (Set.mem_univ (Function.curry u))
      change paperAugLagrangian k tail head ρ₀ ρK β γ ρ m q lam phi ≤
        paperAugLagrangian k tail head ρ₀ ρK β γ ρ (Function.curry u) q lam phi at hm'
      change Optimization.qpObj (admmMomentumMatrix k tail head ρ₀ ρK ρ β γ) (-b)
          (Function.uncurry m) ≤
        Optimization.qpObj (admmMomentumMatrix k tail head ρ₀ ρK ρ β γ) (-b) u
      rw [paperAugLagrangian_eq_qpObj, paperAugLagrangian_eq_qpObj, Function.uncurry_curry] at hm'
      linarith
    · intro hu m' _
      have hu' := hu (Set.mem_univ (Function.uncurry m'))
      change Optimization.qpObj (admmMomentumMatrix k tail head ρ₀ ρK ρ β γ) (-b)
          (Function.uncurry m) ≤
        Optimization.qpObj (admmMomentumMatrix k tail head ρ₀ ρK ρ β γ) (-b)
          (Function.uncurry m') at hu'
      change paperAugLagrangian k tail head ρ₀ ρK β γ ρ m q lam phi ≤
        paperAugLagrangian k tail head ρ₀ ρK β γ ρ m' q lam phi
      rw [paperAugLagrangian_eq_qpObj, paperAugLagrangian_eq_qpObj]
      linarith
  rw [hmin_eq]
  constructor
  · intro hm
    have heq := Optimization.eq_qpUnconstrainedMin_of_isMin hH hm
    rw [Optimization.qpUnconstrainedMin_def, mulVec_neg, neg_neg] at heq
    rw [admmMomentumUpdate_def, ← heq, Function.curry_uncurry]
  · rintro rfl
    have heq : Function.uncurry (admmMomentumUpdate k tail head ρ₀ ρK ρ β γ q lam phi) =
        Optimization.qpUnconstrainedMin (admmMomentumMatrix k tail head ρ₀ ρK ρ β γ) (-b) := by
      rw [admmMomentumUpdate_def, Function.uncurry_curry, Optimization.qpUnconstrainedMin_def,
        mulVec_neg, neg_neg]
    rw [heq]
    exact Optimization.isMin_qpUnconstrainedMin hH (-b)

/-- Normal-equation optimality characterization for the momentum $\mathbf{m}$-subproblem
(`\label{eq:update-m}`): `m` minimizes `paperAugLagrangian` over `Set.univ` if and only if
`admmMomentumApply ... m = admmMomentumRHS ... q lam phi`. -/
theorem isMinOn_paperAugLagrangian_m_iff_eq {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (k : ℕ) (tail head : E → V) {ρ₀ ρK : V → ℝ}
    {ρ : Fin (k - 1) → V → ℝ} (hρ : ∀ s v, 0 ≤ Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (m q : Fin k → E → ℝ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    IsMinOn (fun m' ↦ paperAugLagrangian k tail head ρ₀ ρK β γ ρ m' q lam phi) Set.univ m ↔
      admmMomentumApply k tail head ρ₀ ρK ρ β γ m =
        admmMomentumRHS k tail head ρ₀ ρK ρ β γ q lam phi := by
  rw [isMinOn_paperAugLagrangian_m_iff_update k tail head hρ hβ hγ]
  have hH : (admmMomentumMatrix k tail head ρ₀ ρK ρ β γ).PosDef :=
    posDef_admmMomentumMatrix k tail head hρ hβ hγ
  have hdet : IsUnit (admmMomentumMatrix k tail head ρ₀ ρK ρ β γ).det :=
    (admmMomentumMatrix k tail head ρ₀ ρK ρ β γ).isUnit_iff_isUnit_det.mp hH.isUnit
  constructor
  · rintro rfl
    rw [admmMomentumApply_def, admmMomentumUpdate_def, Function.uncurry_curry, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, one_mulVec, Function.curry_uncurry]
  · intro heq
    have hmul := congrArg
      (fun f ↦ Function.curry
        ((admmMomentumMatrix k tail head ρ₀ ρK ρ β γ)⁻¹ *ᵥ Function.uncurry f))
      heq
    rw [admmMomentumApply_def, Function.uncurry_curry, mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, one_mulVec, Function.curry_uncurry] at hmul
    exact hmul

/-- Existence and uniqueness of the momentum $\mathbf{m}$-subproblem minimizer. -/
theorem existsUnique_isMinOn_paperAugLagrangian_m {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (k : ℕ) (tail head : E → V) {ρ₀ ρK : V → ℝ}
    {ρ : Fin (k - 1) → V → ℝ} (hρ : ∀ s v, 0 ≤ Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (q : Fin k → E → ℝ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    ∃! m : Fin k → E → ℝ,
      IsMinOn (fun m' ↦ paperAugLagrangian k tail head ρ₀ ρK β γ ρ m' q lam phi) Set.univ m := by
  refine ⟨admmMomentumUpdate k tail head ρ₀ ρK ρ β γ q lam phi, ?_, fun m hm ↦ ?_⟩
  · exact (isMinOn_paperAugLagrangian_m_iff_update k tail head hρ hβ hγ _ q lam phi).2 rfl
  · exact (isMinOn_paperAugLagrangian_m_iff_update k tail head hρ hβ hγ m q lam phi).1 hm

/-- Bridge between `ADMM.IsAdmmXMin` on `EuclideanSpace ℝ (Fin k × E)` and optimality of `m` in
`paperAugLagrangian`. -/
theorem isAdmmXMin_iff_isMinOn_paperAugLagrangian_m {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (ρ : Fin (k - 1) → V → ℝ) (m q : Fin k → E → ℝ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    ADMM.IsAdmmXMin
        (fun u : EuclideanSpace ℝ (Fin k × E) ↦
          discreteKineticEnergy k tail head ρ₀ ρK ρ (Function.curry (WithLp.ofLp u)))
        (admmSplitOpA k tail head β γ)
        (admmSplitOpB k γ)
        (admmSplitRhs k ρ₀ ρK ρ β)
        1
        (WithLp.toLp 2 (Function.uncurry q))
        (admmSplitDual k lam phi β γ)
        (WithLp.toLp 2 (Function.uncurry m)) ↔
      IsMinOn (fun m' ↦ paperAugLagrangian k tail head ρ₀ ρK β γ ρ m' q lam phi) Set.univ m := by
  have haug := ADMM.isAdmmXMin_iff_augLagrangian
    (f := fun u : EuclideanSpace ℝ (Fin k × E) ↦
      discreteKineticEnergy k tail head ρ₀ ρK ρ (Function.curry (WithLp.ofLp u)))
    (g := fun _ : EuclideanSpace ℝ (Fin k × E) ↦ (0 : EReal))
    (A := admmSplitOpA k tail head β γ)
    (B := admmSplitOpB k γ)
    (c := admmSplitRhs k ρ₀ ρK ρ β)
    (ρ := 1)
    (z := WithLp.toLp 2 (Function.uncurry q))
    (lam := admmSplitDual k lam phi β γ)
    (x := WithLp.toLp 2 (Function.uncurry m))
    (EReal.coe_ne_bot 0) (EReal.coe_ne_top 0)
  rw [haug]
  have hbridge (m' : Fin k → E → ℝ) :
      ADMM.admmAugLagrangian
        (fun u : EuclideanSpace ℝ (Fin k × E) ↦
          (discreteKineticEnergy k tail head ρ₀ ρK ρ (Function.curry (WithLp.ofLp u)) : EReal))
        (fun _ : EuclideanSpace ℝ (Fin k × E) ↦ (0 : EReal))
        (admmSplitOpA k tail head β γ)
        (admmSplitOpB k γ)
        (admmSplitRhs k ρ₀ ρK ρ β)
        1
        (WithLp.toLp 2 (Function.uncurry m'))
        (WithLp.toLp 2 (Function.uncurry q))
        (admmSplitDual k lam phi β γ) =
      (paperAugLagrangian k tail head ρ₀ ρK β γ ρ m' q lam phi : EReal) := by
    have hcurry_m' : Function.curry (WithLp.ofLp (WithLp.toLp 2 (Function.uncurry m'))) = m' :=
      Function.curry_uncurry m'
    rw [ADMM.admmAugLagrangian_eq, hcurry_m', add_zero, ← EReal.coe_add,
      ← paperAugLagrangian_eq_admmSplitQuad_real k tail head ρ₀ ρK hβ hγ ρ m' q lam phi]
  constructor
  · intro hm m' _
    have hle := hm (WithLp.toLp 2 (Function.uncurry m'))
    rw [hbridge m, hbridge m', EReal.coe_le_coe_iff] at hle
    exact hle
  · intro hm u
    have hle := hm (Set.mem_univ (Function.curry (WithLp.ofLp u)))
    change paperAugLagrangian k tail head ρ₀ ρK β γ ρ m q lam phi ≤
      paperAugLagrangian k tail head ρ₀ ρK β γ ρ (Function.curry (WithLp.ofLp u)) q lam phi at hle
    have hu : WithLp.toLp 2 (Function.uncurry (Function.curry (WithLp.ofLp u))) = u := by
      ext x
      rfl
    rw [← EReal.coe_le_coe_iff, ← hbridge m, ← hbridge (Function.curry (WithLp.ofLp u)), hu] at hle
    exact hle

end MomentumUpdate

/-! ### 3. Capacity Slack $\mathbf{q}$-Update (`\label{eq:update-q}`) -/

section CapacitySlackUpdate

/-- Elementwise Euclidean projection onto the Fundamental Diagram box
$\mathcal{K}_{\mathrm{FD}}(\boldsymbol{\rho})$:
$q_{i,e} \mapsto \max\big(0, \min(Q_e(\bar{\rho}_{i,e}), z_{i,e})\big)$. -/
def fdClamp {V E : Type*} (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (z : Fin k → E → ℝ) : Fin k → E → ℝ :=
  fun i e ↦ max 0 (min (edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e) (z i e))

/-- Definitional unfolding of `fdClamp`. -/
theorem fdClamp_def {V E : Type*} (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (z : Fin k → E → ℝ) :
    fdClamp k tail head v₀ rhoHat ρ₀ ρK ρ z =
      fun i e ↦ max 0 (min (edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e) (z i e)) :=
  rfl

/-- Pointwise evaluation of `fdClamp`. -/
@[simp, grind =]
theorem fdClamp_apply {V E : Type*} (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (z : Fin k → E → ℝ) (i : Fin k) (e : E) :
    fdClamp k tail head v₀ rhoHat ρ₀ ρK ρ z i e =
      max 0 (min (edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e) (z i e)) :=
  rfl

/-- `fdClamp` maps any array into `admissibleFDSet` whenever all edge capacities are nonnegative. -/
theorem fdClamp_mem_admissibleFDSet {V E : Type*} (k : ℕ) (tail head : E → V)
    {v₀ rhoHat : E → ℝ} {ρ₀ ρK : V → ℝ} {ρ : Fin (k - 1) → V → ℝ}
    (hcap : ∀ i e, 0 ≤ edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e) (z : Fin k → E → ℝ) :
    fdClamp k tail head v₀ rhoHat ρ₀ ρK ρ z ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ :=
  fun i e ↦ ⟨le_max_left _ _, max_le (hcap i e) (min_le_left _ _)⟩

/-- `fdClamp` acts as the identity on `admissibleFDSet`. -/
theorem fdClamp_eq_self {V E : Type*} (k : ℕ) (tail head : E → V)
    {v₀ rhoHat : E → ℝ} {ρ₀ ρK : V → ℝ} {ρ : Fin (k - 1) → V → ℝ} {q : Fin k → E → ℝ}
    (hq : q ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ) :
    fdClamp k tail head v₀ rhoHat ρ₀ ρK ρ q = q := by
  ext i e
  rw [fdClamp_apply, min_eq_right (hq i e).2, max_eq_right (hq i e).1]

private lemma scalar_box_proj_ineq {a b z y : ℝ} (ha : a ≤ y) (hy : y ≤ b) :
    (max a (min b z) - z) * (y - max a (min b z)) ≥ 0 := by
  rcases le_total z a with hza | haz
  · rw [min_eq_right (hza.trans (ha.trans hy)), max_eq_left hza]
    nlinarith
  · rcases le_total z b with hzb | hbz
    · rw [min_eq_right hzb, max_eq_right haz]
      ring_nf; norm_num
    · rw [min_eq_left hbz, max_eq_right (ha.trans hy)]
      nlinarith

private lemma scalar_box_sq_diff {a b z y : ℝ} (ha : a ≤ y) (hy : y ≤ b) :
    (y - max a (min b z)) ^ 2 ≤ (y - z) ^ 2 - (max a (min b z) - z) ^ 2 := by
  have hineq := scalar_box_proj_ineq (z := z) ha hy
  nlinarith

/-- Complementarity of `fdClamp` on slack upper bounds: if `q = fdClamp ... (m + phi / γ)` and
`m = q` with `q i e < cap`, then `0 < q i e → phi i e = 0` and `q i e = 0 → phi i e ≤ 0`. -/
theorem fdClamp_complementarity {V E : Type*} (k : ℕ) (tail head : E → V)
    {v₀ rhoHat : E → ℝ} {ρ₀ ρK : V → ℝ} {ρ : Fin (k - 1) → V → ℝ}
    {γ : ℝ} (hγ : 0 < γ) {m q phi : Fin k → E → ℝ} (hmq : m = q)
    (hq : q = fdClamp k tail head v₀ rhoHat ρ₀ ρK ρ (fun i e ↦ m i e + phi i e / γ))
    (i : Fin k) (e : E) (hslack : q i e < edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e) :
    (0 < q i e → phi i e = 0) ∧ (q i e = 0 → phi i e ≤ 0) := by
  set cap := edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e
  have hpt : q i e = max 0 (min cap (q i e + phi i e / γ)) := by
    have h0 := congr_fun (congr_fun hq i) e
    simpa [fdClamp_apply, hmq, cap] using h0
  constructor
  · intro hpos
    have hmin_nn : 0 ≤ min cap (q i e + phi i e / γ) := by
      by_contra hneg
      rw [max_eq_left (lt_of_not_ge hneg).le] at hpt
      linarith
    rw [max_eq_right hmin_nn] at hpt
    have hz_lt : q i e + phi i e / γ < cap := by
      by_contra hge
      rw [min_eq_left (le_of_not_gt hge)] at hpt
      linarith
    rw [min_eq_right hz_lt.le] at hpt
    exact (div_eq_zero_iff.mp (by linarith)).resolve_right hγ.ne'
  · intro hzero
    rw [hzero, zero_add] at hpt
    have hmin_le : min cap (phi i e / γ) ≤ 0 := by
      by_contra hpos
      rw [max_eq_right (lt_of_not_ge hpos).le] at hpt
      linarith
    by_contra hpos
    have hdiv_pos : 0 < phi i e / γ := div_pos (lt_of_not_ge hpos) hγ
    have hmin_pos : 0 < min cap (phi i e / γ) := lt_min (by linarith [hslack]) hdiv_pos
    linarith

/-- Global optimality characterization for the capacity slack $\mathbf{q}$-subproblem in
`paperAugLagrangian` (`\label{eq:update-q}`): for `q ∈ admissibleFDSet`, `q` minimizes
`paperAugLagrangian` over `admissibleFDSet` if and only if
`q = fdClamp ... (fun i e ↦ m i e + phi i e / γ)`. -/
theorem isMinOn_paperAugLagrangian_q_iff_eq_fdClamp {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (k : ℕ) (tail head : E → V) {v₀ rhoHat : E → ℝ}
    {ρ₀ ρK : V → ℝ} {ρ : Fin (k - 1) → V → ℝ}
    (hcap : ∀ i e, 0 ≤ edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e)
    (β : ℝ) {γ : ℝ} (hγ : 0 < γ) (m : Fin k → E → ℝ) {q : Fin k → E → ℝ}
    (hq : q ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    IsMinOn (fun q' ↦ paperAugLagrangian k tail head ρ₀ ρK β γ ρ m q' lam phi)
        (admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ) q ↔
      q = fdClamp k tail head v₀ rhoHat ρ₀ ρK ρ (fun i e ↦ m i e + phi i e / γ) := by
  let z : Fin k → E → ℝ := fun i e ↦ m i e + phi i e / γ
  let p : Fin k → E → ℝ := fdClamp k tail head v₀ rhoHat ρ₀ ρK ρ z
  have hp_mem : p ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ :=
    fdClamp_mem_admissibleFDSet k tail head hcap z
  have hlower {q' : Fin k → E → ℝ} (hq' : q' ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ) :
      (γ / 2) * ∑ i : Fin k, ∑ e : E, (q' i e - p i e) ^ 2 ≤
        paperAugLagrangian k tail head ρ₀ ρK β γ ρ m q' lam phi -
          paperAugLagrangian k tail head ρ₀ ρK β γ ρ m p lam phi := by
    have hdiff :
        paperAugLagrangian k tail head ρ₀ ρK β γ ρ m q' lam phi -
          paperAugLagrangian k tail head ρ₀ ρK β γ ρ m p lam phi =
        (γ / 2) * ∑ i : Fin k, ∑ e : E, ((q' i e - z i e) ^ 2 - (p i e - z i e) ^ 2) := by
      rw [paperAugLagrangian_def, paperAugLagrangian_def]
      simp only [dotProduct, Pi.sub_apply]
      have hpt (i : Fin k) (e : E) :
          phi i e * (m i e - q' i e) + (γ / 2) * ((m i e - q' i e) * (m i e - q' i e)) -
            (phi i e * (m i e - p i e) + (γ / 2) * ((m i e - p i e) * (m i e - p i e))) =
          (γ / 2) * ((q' i e - z i e) ^ 2 - (p i e - z i e) ^ 2) := by
        dsimp only [z]
        field_simp [hγ.ne']
        ring
      have hsum :
          (∑ i : Fin k, ∑ e : E, phi i e * (m i e - q' i e)) +
            (γ / 2) * (∑ i : Fin k, ∑ e : E, (m i e - q' i e) * (m i e - q' i e)) -
          ((∑ i : Fin k, ∑ e : E, phi i e * (m i e - p i e)) +
            (γ / 2) * (∑ i : Fin k, ∑ e : E, (m i e - p i e) * (m i e - p i e))) =
          (γ / 2) * ∑ i : Fin k, ∑ e : E, ((q' i e - z i e) ^ 2 - (p i e - z i e) ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ hpt i e
      linarith
    rw [hdiff]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun e _ ↦
      scalar_box_sq_diff (hq' i e).1 (hq' i e).2
  constructor
  · intro hmin
    have hle_p := hmin hp_mem
    change paperAugLagrangian k tail head ρ₀ ρK β γ ρ m q lam phi ≤
      paperAugLagrangian k tail head ρ₀ ρK β γ ρ m p lam phi at hle_p
    have hsum_le : (γ / 2) * ∑ i : Fin k, ∑ e : E, (q i e - p i e) ^ 2 ≤ 0 := by
      linarith [hlower hq]
    have hsum_zero : ∑ i : Fin k, ∑ e : E, (q i e - p i e) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsum_le (by positivity))
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    ext i e
    have hi : ∑ e' : E, (q i e' - p i e') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).1 hsum_zero i (Finset.mem_univ i)
    have he : (q i e - p i e) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hi e (Finset.mem_univ e)
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 he)
  · rintro rfl q' hq'
    change paperAugLagrangian k tail head ρ₀ ρK β γ ρ m p lam phi ≤
      paperAugLagrangian k tail head ρ₀ ρK β γ ρ m q' lam phi
    have hsq_nn : 0 ≤ (γ / 2) * ∑ i : Fin k, ∑ e : E, (q' i e - p i e) ^ 2 :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith [hlower hq']

/-- Unconstrained extended-real optimality of `paperAugLagrangianEReal` in `q` over `Set.univ`
is equivalent to `q = fdClamp ... (fun i e ↦ m i e + phi i e / γ)`. -/
theorem isMinOn_paperAugLagrangianEReal_q_iff_eq_fdClamp {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (k : ℕ) (tail head : E → V) {v₀ rhoHat : E → ℝ}
    {ρ₀ ρK : V → ℝ} {ρ : Fin (k - 1) → V → ℝ}
    (hcap : ∀ i e, 0 ≤ edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e)
    (β : ℝ) {γ : ℝ} (hγ : 0 < γ) (m q : Fin k → E → ℝ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    IsMinOn (fun q' ↦ paperAugLagrangianEReal k tail head v₀ rhoHat ρ₀ ρK β γ ρ m q' lam phi)
        Set.univ q ↔
      q = fdClamp k tail head v₀ rhoHat ρ₀ ρK ρ (fun i e ↦ m i e + phi i e / γ) := by
  constructor
  · intro hmin
    have hq_mem : q ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ := by
      by_contra hnot
      have hp_mem := fdClamp_mem_admissibleFDSet k tail head hcap (fun i e ↦ m i e + phi i e / γ)
      have hle := hmin (Set.mem_univ (fdClamp k tail head v₀ rhoHat ρ₀ ρK ρ
        (fun i e ↦ m i e + phi i e / γ)))
      change paperAugLagrangianEReal k tail head v₀ rhoHat ρ₀ ρK β γ ρ m q lam phi ≤
        paperAugLagrangianEReal k tail head v₀ rhoHat ρ₀ ρK β γ ρ m
          (fdClamp k tail head v₀ rhoHat ρ₀ ρK ρ (fun i e ↦ m i e + phi i e / γ)) lam phi at hle
      rw [paperAugLagrangianEReal_of_notMem k tail head β γ m hnot lam phi,
        paperAugLagrangianEReal_of_mem k tail head β γ m hp_mem lam phi] at hle
      simp at hle
    refine (isMinOn_paperAugLagrangian_q_iff_eq_fdClamp k tail head hcap β hγ m hq_mem
      lam phi).1 fun q' hq' ↦ ?_
    have hle := hmin (Set.mem_univ q')
    change paperAugLagrangianEReal k tail head v₀ rhoHat ρ₀ ρK β γ ρ m q lam phi ≤
      paperAugLagrangianEReal k tail head v₀ rhoHat ρ₀ ρK β γ ρ m q' lam phi at hle
    rw [paperAugLagrangianEReal_of_mem k tail head β γ m hq_mem lam phi,
      paperAugLagrangianEReal_of_mem k tail head β γ m hq' lam phi, EReal.coe_le_coe_iff] at hle
    exact hle
  · rintro rfl
    have hp_mem := fdClamp_mem_admissibleFDSet k tail head hcap (fun i e ↦ m i e + phi i e / γ)
    have hmin := (isMinOn_paperAugLagrangian_q_iff_eq_fdClamp k tail head hcap β hγ m hp_mem
      lam phi).2 rfl
    intro q' _
    change paperAugLagrangianEReal k tail head v₀ rhoHat ρ₀ ρK β γ ρ m
        (fdClamp k tail head v₀ rhoHat ρ₀ ρK ρ (fun i e ↦ m i e + phi i e / γ)) lam phi ≤
      paperAugLagrangianEReal k tail head v₀ rhoHat ρ₀ ρK β γ ρ m q' lam phi
    by_cases hq' : q' ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ
    · rw [paperAugLagrangianEReal_of_mem k tail head β γ m hp_mem lam phi,
        paperAugLagrangianEReal_of_mem k tail head β γ m hq' lam phi, EReal.coe_le_coe_iff]
      exact hmin hq'
    · rw [paperAugLagrangianEReal_of_notMem k tail head β γ m hq' lam phi]
      exact le_top

/-- Euclidean-space image of `admissibleFDSet` in `EuclideanSpace ℝ (Fin k × E)`. -/
def euclideanAdmissibleFDSet {V E : Type*} (k : ℕ) (tail head : E → V)
    (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) :
    Set (EuclideanSpace ℝ (Fin k × E)) :=
  {w | Function.curry (WithLp.ofLp w) ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ}

/-- Membership characterization of `euclideanAdmissibleFDSet`. -/
@[simp, grind =]
theorem mem_euclideanAdmissibleFDSet_iff {V E : Type*} (k : ℕ) (tail head : E → V)
    (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ)
    (w : EuclideanSpace ℝ (Fin k × E)) :
    w ∈ euclideanAdmissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ ↔
      Function.curry (WithLp.ofLp w) ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ :=
  Iff.rfl

/-- `euclideanAdmissibleFDSet` is convex in `EuclideanSpace ℝ (Fin k × E)`. -/
theorem convex_euclideanAdmissibleFDSet {V E : Type*} (k : ℕ) (tail head : E → V)
    (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) :
    Convex ℝ (euclideanAdmissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_euclideanAdmissibleFDSet_iff] at hw₁ hw₂ ⊢
  exact convex_admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ hw₁ hw₂ ha hb hab

/-- `euclideanAdmissibleFDSet` is closed in `EuclideanSpace ℝ (Fin k × E)`. -/
theorem isClosed_euclideanAdmissibleFDSet {V E : Type*} (k : ℕ) (tail head : E → V)
    (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) :
    IsClosed (euclideanAdmissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ) := by
  have heq : euclideanAdmissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ =
      ⋂ i : Fin k, ⋂ e : E,
        (fun w : EuclideanSpace ℝ (Fin k × E) ↦ w (i, e)) ⁻¹'
          Set.Icc 0 (edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e) := by
    ext w
    simp [mem_euclideanAdmissibleFDSet_iff, admissibleFDSet_def]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun e ↦ IsClosed.preimage ?_ isClosed_Icc
  exact PiLp.continuous_apply 2 (fun _ : Fin k × E ↦ ℝ) (i, e)

/-- The nearest-point Euclidean projection onto `euclideanAdmissibleFDSet` equals `fdClamp`. -/
theorem nearestPointProj_admissibleFDSet_eq_fdClamp {V E : Type*} [Fintype E]
    (k : ℕ) (tail head : E → V) {v₀ rhoHat : E → ℝ} {ρ₀ ρK : V → ℝ} {ρ : Fin (k - 1) → V → ℝ}
    (hcap : ∀ i e, 0 ≤ edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e)
    (z : EuclideanSpace ℝ (Fin k × E)) :
    Metric.nearestPointProj (euclideanAdmissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ) z =
      WithLp.toLp 2 (Function.uncurry
        (fdClamp k tail head v₀ rhoHat ρ₀ ρK ρ (Function.curry (WithLp.ofLp z)))) := by
  set C := euclideanAdmissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ
  have hC_ne : C.Nonempty := ⟨0, fun i e ↦ ⟨le_rfl, hcap i e⟩⟩
  have hC_closed : IsClosed C := isClosed_euclideanAdmissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ
  have hC_conv : Convex ℝ C := convex_euclideanAdmissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ
  have hunp : Metric.unpSet C = Set.univ :=
    Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv
  have hz_unp : z ∈ Metric.unpSet C := hunp ▸ Set.mem_univ z
  let p : EuclideanSpace ℝ (Fin k × E) :=
    WithLp.toLp 2 (Function.uncurry
      (fdClamp k tail head v₀ rhoHat ρ₀ ρK ρ (Function.curry (WithLp.ofLp z))))
  have hp_mem : p ∈ C := by
    rw [mem_euclideanAdmissibleFDSet_iff, Function.curry_uncurry]
    exact fdClamp_mem_admissibleFDSet k tail head hcap _
  have hproj_mem : p ∈ Metric.metricProjSet C z := by
    rw [Metric.mem_metricProjSet_iff_norm]
    refine ⟨hp_mem, fun w hw ↦ ?_⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun ie _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hw' := hw ie.1 ie.2
    have hsq := scalar_box_sq_diff hw'.1 hw'.2 (z := z ie)
    change (z ie - max 0 (min (edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ ie.1 ie.2) (z ie))) ^ 2 ≤
      (z ie - w ie) ^ 2
    have hcomm1 : (z ie - max 0
        (min (edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ ie.1 ie.2) (z ie))) ^ 2 =
        (max 0 (min (edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ ie.1 ie.2) (z ie)) - z ie) ^ 2 := by
      ring
    have hcomm2 : (z ie - w ie) ^ 2 = (w ie - z ie) ^ 2 := by ring
    have hsq_nn : 0 ≤ (w ie -
        max 0 (min (edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ ie.1 ie.2) (z ie))) ^ 2 :=
      sq_nonneg _
    change (Function.curry (WithLp.ofLp w) ie.1 ie.2 -
        max 0 (min (edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ ie.1 ie.2) (z ie))) ^ 2 ≤
      (Function.curry (WithLp.ofLp w) ie.1 ie.2 - z ie) ^ 2 -
        (max 0 (min (edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ ie.1 ie.2) (z ie)) - z ie) ^ 2
      at hsq
    have hw_ie : Function.curry (WithLp.ofLp w) ie.1 ie.2 = w ie := rfl
    rw [hw_ie] at hsq
    linarith
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hz_unp hproj_mem).symm

/-- Bridge between `ADMM.IsAdmmZMin` on `EuclideanSpace ℝ (Fin k × E)` and the explicit
`fdClamp` update (`\label{eq:update-q}`). -/
theorem isAdmmZMin_admissibleFDSet_iff_eq_fdClamp {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (k : ℕ) (tail head : E → V) {v₀ rhoHat : E → ℝ}
    {ρ₀ ρK : V → ℝ} {ρ : Fin (k - 1) → V → ℝ}
    (hcap : ∀ i e, 0 ≤ edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (m q : Fin k → E → ℝ) (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    ADMM.IsAdmmZMin
        (fun w : EuclideanSpace ℝ (Fin k × E) ↦
          VariationalAnalysis.charIndicator
            (admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ) (Function.curry (WithLp.ofLp w)))
        (admmSplitOpA k tail head β γ)
        (admmSplitOpB k γ)
        (admmSplitRhs k ρ₀ ρK ρ β)
        1
        (WithLp.toLp 2 (Function.uncurry m))
        (admmSplitDual k lam phi β γ)
        (WithLp.toLp 2 (Function.uncurry q)) ↔
      q = fdClamp k tail head v₀ rhoHat ρ₀ ρK ρ (fun i e ↦ m i e + phi i e / γ) := by
  classical
  let f : EuclideanSpace ℝ (Fin k × E) → EReal := fun u ↦
    (discreteKineticEnergy k tail head ρ₀ ρK ρ (Function.curry (WithLp.ofLp u)) : EReal)
  let g : EuclideanSpace ℝ (Fin k × E) → EReal := fun w ↦
    VariationalAnalysis.charIndicator
      (admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ) (Function.curry (WithLp.ofLp w))
  have haug := ADMM.isAdmmZMin_iff_augLagrangian
    (f := f)
    (g := g)
    (A := admmSplitOpA k tail head β γ)
    (B := admmSplitOpB k γ)
    (c := admmSplitRhs k ρ₀ ρK ρ β)
    (ρ := 1)
    (x := WithLp.toLp 2 (Function.uncurry m))
    (lam := admmSplitDual k lam phi β γ)
    (z := WithLp.toLp 2 (Function.uncurry q))
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
  rw [haug, ← isMinOn_paperAugLagrangianEReal_q_iff_eq_fdClamp k tail head hcap β hγ m q lam phi]
  constructor
  · intro hmin q' _
    change paperAugLagrangianEReal k tail head v₀ rhoHat ρ₀ ρK β γ ρ m q lam phi ≤
      paperAugLagrangianEReal k tail head v₀ rhoHat ρ₀ ρK β γ ρ m q' lam phi
    rw [paperAugLagrangianEReal_eq_admmAugLagrangian k tail head v₀ rhoHat ρ₀ ρK hβ hγ
        ρ m q lam phi,
      paperAugLagrangianEReal_eq_admmAugLagrangian k tail head v₀ rhoHat ρ₀ ρK hβ hγ
        ρ m q' lam phi]
    exact hmin (WithLp.toLp 2 (Function.uncurry q'))
  · intro hmin w
    have hle := hmin (Set.mem_univ (Function.curry (WithLp.ofLp w)))
    change paperAugLagrangianEReal k tail head v₀ rhoHat ρ₀ ρK β γ ρ m q lam phi ≤
      paperAugLagrangianEReal k tail head v₀ rhoHat ρ₀ ρK β γ ρ m
        (Function.curry (WithLp.ofLp w)) lam phi at hle
    have hw : WithLp.toLp 2 (Function.uncurry (Function.curry (WithLp.ofLp w))) = w := by
      ext x
      rfl
    rw [paperAugLagrangianEReal_eq_admmAugLagrangian k tail head v₀ rhoHat ρ₀ ρK hβ hγ
        ρ m q lam phi,
      paperAugLagrangianEReal_eq_admmAugLagrangian k tail head v₀ rhoHat ρ₀ ρK hβ hγ
        ρ m (Function.curry (WithLp.ofLp w)) lam phi, hw] at hle
    exact hle

end CapacitySlackUpdate

end Papers.arxiv_2511_00500
