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
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2511_00500.ADMMAlgorithm
public import Papers.arxiv_2511_00500.DiscreteFormulation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Section 4.1 (Continued): Density Subproblem (`\label{eq:update-rho}`)

Formalization of the density $\boldsymbol{\rho}$-update subproblem (`\label{eq:update-rho}`,
lines 442–452) of Anqi Dong, Karl Henrik Johansson, and Johan Karlsson, *"Optimization of
continuous-flow over traffic networks with fundamental diagram constraints"* (`arXiv:2511.00500`):

- Real subproblem objective `rhoSubproblemObj` and extended-real guarded objective
  `ennRhoSubproblemObj`.
- Equivalence `isMinOn_paperAugLagrangian_rho_iff` between minimizing `paperAugLagrangian` in
  $\boldsymbol{\rho}$ and minimizing `rhoSubproblemObj`.
- Strict convexity `strictConvexOn_rhoSubproblemObj`, interior uniqueness
  `unique_isMinOn_rhoSubproblemObj_pos`, and existence and uniqueness on nonnegative trajectories
  `existsUnique_isMinOn_ennRhoSubproblemObj_nonneg`.
- Kinetic gradient `kineticRhoGrad`, block-tridiagonal gradient `blockTridiagonalRhoGrad`,
  explicit 3-point stencil expansion `blockTridiagonalRhoGrad_eq_tridiagonal`, and first-order
  optimality equivalence `isMinOn_rhoSubproblemObj_pos_iff_blockTridiagonal`.

## Main declarations

- `Papers.«arxiv-2511.00500».rhoSubproblemObj`, `ennRhoSubproblemObj`,
  `isMinOn_paperAugLagrangian_rho_iff`, `strictConvexOn_rhoSubproblemObj`,
  `unique_isMinOn_rhoSubproblemObj_pos`, `existsUnique_isMinOn_ennRhoSubproblemObj_nonneg`,
  `kineticRhoGrad`, `blockTridiagonalRhoGrad`, `blockTridiagonalRhoGrad_eq_tridiagonal`,
  `isMinOn_rhoSubproblemObj_pos_iff_blockTridiagonal`.

## Source correspondence

- `main.tex`, Section 4.1 (`\label{sec:optimization}`,
  lines 442–452): density subproblem `\label{eq:update-rho}`.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2511_00500

/-! ### 1. Density $\boldsymbol{\rho}$-Update Subproblem (`\label{eq:update-rho}`) -/

section DensitySubproblem

/-- Real-valued density $\boldsymbol{\rho}$-subproblem objective (`\label{eq:update-rho}`):
$\frac{1}{2} \mathbf{m}^\top W(\boldsymbol{\rho}) \mathbf{m} - \lambda^\top \Delta\boldsymbol{\rho}
+ \frac{\beta}{2} \|\mathbf{D}\mathbf{m} - \Delta\boldsymbol{\rho}\|_2^2$. -/
def rhoSubproblemObj {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) (β : ℝ)
    (m : Fin k → E → ℝ) (lam : Fin k → V → ℝ) (ρ : Fin (k - 1) → V → ℝ) : ℝ :=
  discreteKineticEnergy k tail head ρ₀ ρK ρ m -
    (∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiff k ρ₀ ρK ρ i)) +
    (β / 2) * (∑ i : Fin k, dotProduct
      (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ i)
      (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ i))

/-- Definitional unfolding of `rhoSubproblemObj`. -/
theorem rhoSubproblemObj_def {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) (β : ℝ)
    (m : Fin k → E → ℝ) (lam : Fin k → V → ℝ) (ρ : Fin (k - 1) → V → ℝ) :
    rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ =
      discreteKineticEnergy k tail head ρ₀ ρK ρ m -
        (∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiff k ρ₀ ρK ρ i)) +
        (β / 2) * (∑ i : Fin k, dotProduct
          (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ i)
          (Optimization.blockDivergence k tail head m i -
            Optimization.timeStepDiff k ρ₀ ρK ρ i)) :=
  rfl

/-- Exact decomposition relating `paperAugLagrangian` in `ρ` to `rhoSubproblemObj`. -/
theorem paperAugLagrangian_eq_rhoSubproblemObj_add {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) (β γ : ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (m q : Fin k → E → ℝ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    paperAugLagrangian k tail head ρ₀ ρK β γ ρ m q lam phi =
      rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ +
        (∑ i : Fin k, dotProduct (lam i) (Optimization.blockDivergence k tail head m i)) +
        (∑ i : Fin k, dotProduct (phi i) (m i - q i)) +
        (γ / 2) * (∑ i : Fin k, dotProduct (m i - q i) (m i - q i)) := by
  rw [paperAugLagrangian_def, rhoSubproblemObj_def]
  have hlin : (∑ i : Fin k, dotProduct (lam i)
      (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ i)) =
      (∑ i : Fin k, dotProduct (lam i) (Optimization.blockDivergence k tail head m i)) -
      (∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiff k ρ₀ ρK ρ i)) := by
    simp only [dotProduct_sub, Finset.sum_sub_distrib]
  rw [hlin]
  ring

/-- Minimizing `paperAugLagrangian` over `ρ ∈ S` is equivalent to minimizing `rhoSubproblemObj`
over `ρ ∈ S`. -/
theorem isMinOn_paperAugLagrangian_rho_iff {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) (β γ : ℝ)
    (S : Set (Fin (k - 1) → V → ℝ)) (ρ : Fin (k - 1) → V → ℝ) (m q : Fin k → E → ℝ)
    (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    IsMinOn (fun r ↦ paperAugLagrangian k tail head ρ₀ ρK β γ r m q lam phi) S ρ ↔
      IsMinOn (fun r ↦ rhoSubproblemObj k tail head ρ₀ ρK β m lam r) S ρ := by
  constructor <;> intro hmin r hr <;> have hle := hmin hr
  · change paperAugLagrangian k tail head ρ₀ ρK β γ ρ m q lam phi ≤
      paperAugLagrangian k tail head ρ₀ ρK β γ r m q lam phi at hle
    change rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ ≤
      rhoSubproblemObj k tail head ρ₀ ρK β m lam r
    rw [paperAugLagrangian_eq_rhoSubproblemObj_add,
      paperAugLagrangian_eq_rhoSubproblemObj_add] at hle
    linarith
  · change rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ ≤
      rhoSubproblemObj k tail head ρ₀ ρK β m lam r at hle
    change paperAugLagrangian k tail head ρ₀ ρK β γ ρ m q lam phi ≤
      paperAugLagrangian k tail head ρ₀ ρK β γ r m q lam phi
    rw [paperAugLagrangian_eq_rhoSubproblemObj_add, paperAugLagrangian_eq_rhoSubproblemObj_add]
    linarith

/-- Extended-real density $\boldsymbol{\rho}$-subproblem objective guarding boundary and zero
densities via `ennDiscreteMidpointAction` and the nonnegativity indicator. -/
def ennRhoSubproblemObj {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) (β : ℝ)
    (m : Fin k → E → ℝ) (lam : Fin k → V → ℝ) (ρ : Fin (k - 1) → V → ℝ) : EReal :=
  (ennDiscreteMidpointAction k tail head ρ₀ ρK ρ m : EReal) +
    VariationalAnalysis.charIndicator {ρ' : Fin (k - 1) → V → ℝ | ∀ j v, 0 ≤ ρ' j v} ρ +
    ((-(∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiff k ρ₀ ρK ρ i)) +
      (β / 2) * (∑ i : Fin k, dotProduct
        (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ i)
        (Optimization.blockDivergence k tail head m i -
          Optimization.timeStepDiff k ρ₀ ρK ρ i)) : ℝ) : EReal)

/-- Definitional unfolding of `ennRhoSubproblemObj`. -/
theorem ennRhoSubproblemObj_def {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) (β : ℝ)
    (m : Fin k → E → ℝ) (lam : Fin k → V → ℝ) (ρ : Fin (k - 1) → V → ℝ) :
    ennRhoSubproblemObj k tail head ρ₀ ρK β m lam ρ =
      (ennDiscreteMidpointAction k tail head ρ₀ ρK ρ m : EReal) +
        VariationalAnalysis.charIndicator {ρ' : Fin (k - 1) → V → ℝ | ∀ j v, 0 ≤ ρ' j v} ρ +
        ((-(∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiff k ρ₀ ρK ρ i)) +
          (β / 2) * (∑ i : Fin k, dotProduct
            (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ i)
            (Optimization.blockDivergence k tail head m i -
              Optimization.timeStepDiff k ρ₀ ρK ρ i)) : ℝ) : EReal) :=
  rfl

/-- `ennRhoSubproblemObj` never takes the value `⊥`. -/
theorem ennRhoSubproblemObj_ne_bot {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) (β : ℝ)
    (m : Fin k → E → ℝ) (lam : Fin k → V → ℝ) (ρ : Fin (k - 1) → V → ℝ) :
    ennRhoSubproblemObj k tail head ρ₀ ρK β m lam ρ ≠ ⊥ := by
  rw [ennRhoSubproblemObj_def]
  exact EReal.add_ne_bot_iff.mpr
    ⟨EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ennreal_ne_bot _,
      VariationalAnalysis.charIndicator_ne_bot _ _⟩, EReal.coe_ne_bot _⟩

private lemma fullDensityTrajectory_combo {V : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ)
    (ρ₁ ρ₂ : Fin (k - 1) → V → ℝ) {a b : ℝ} (hab : a + b = 1) (s : Fin (k + 1)) (v : V) :
    Optimization.fullDensityTrajectory k ρ₀ ρK (a • ρ₁ + b • ρ₂) s v =
      a * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₁ s v +
        b * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₂ s v := by
  simp only [Optimization.fullDensityTrajectory_def]
  split_ifs with h0 hk
  · calc ρ₀ v = (a + b) * ρ₀ v := by rw [hab, one_mul]
      _ = a * ρ₀ v + b * ρ₀ v := by ring
  · calc ρK v = (a + b) * ρK v := by rw [hab, one_mul]
      _ = a * ρK v + b * ρK v := by ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma timeStepDiff_combo {V : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ)
    (ρ₁ ρ₂ : Fin (k - 1) → V → ℝ) {a b : ℝ} (hab : a + b = 1) :
    Optimization.timeStepDiff k ρ₀ ρK (a • ρ₁ + b • ρ₂) =
      a • Optimization.timeStepDiff k ρ₀ ρK ρ₁ +
        b • Optimization.timeStepDiff k ρ₀ ρK ρ₂ := by
  ext i v
  simp only [Optimization.timeStepDiff_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [fullDensityTrajectory_combo k ρ₀ ρK ρ₁ ρ₂ hab,
    fullDensityTrajectory_combo k ρ₀ ρK ρ₁ ρ₂ hab]
  ring

private lemma timeStepDiff_sub_eq_linear {V : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ)
    (ρ₁ ρ₂ : Fin (k - 1) → V → ℝ) :
    Optimization.timeStepDiff k ρ₀ ρK ρ₁ - Optimization.timeStepDiff k ρ₀ ρK ρ₂ =
      Optimization.timeStepDiffLinear k (ρ₁ - ρ₂) := by
  rw [Optimization.timeStepDiff_eq_linear_add, Optimization.timeStepDiff_eq_linear_add, map_sub]
  abel

private lemma quadResidual_convex_identity {V : Type*} [Fintype V] (k : ℕ)
    (d y₁ y₂ : Fin k → V → ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * (∑ i : Fin k, dotProduct (d i - y₁ i) (d i - y₁ i)) +
      b * (∑ i : Fin k, dotProduct (d i - y₂ i) (d i - y₂ i)) -
    (∑ i : Fin k, dotProduct (d i - (a • y₁ + b • y₂) i) (d i - (a • y₁ + b • y₂) i)) =
      a * b * (∑ i : Fin k, dotProduct (y₁ i - y₂ i) (y₁ i - y₂ i)) := by
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  ring

private lemma quadResidual_strict_comb {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) {β : ℝ} (hβ : 0 < β)
    (m : Fin k → E → ℝ) {ρ₁ ρ₂ : Fin (k - 1) → V → ℝ} (hne : ρ₁ ≠ ρ₂)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (β / 2) * (∑ i : Fin k, dotProduct
      (Optimization.blockDivergence k tail head m i -
        Optimization.timeStepDiff k ρ₀ ρK (a • ρ₁ + b • ρ₂) i)
      (Optimization.blockDivergence k tail head m i -
        Optimization.timeStepDiff k ρ₀ ρK (a • ρ₁ + b • ρ₂) i)) <
    a * ((β / 2) * (∑ i : Fin k, dotProduct
      (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ₁ i)
      (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ₁ i))) +
    b * ((β / 2) * (∑ i : Fin k, dotProduct
      (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ₂ i)
      (Optimization.blockDivergence k tail head m i -
        Optimization.timeStepDiff k ρ₀ ρK ρ₂ i))) := by
  have hquad_id := quadResidual_convex_identity k (Optimization.blockDivergence k tail head m)
    (Optimization.timeStepDiff k ρ₀ ρK ρ₁) (Optimization.timeStepDiff k ρ₀ ρK ρ₂) hab
  rw [← timeStepDiff_combo k ρ₀ ρK ρ₁ ρ₂ hab] at hquad_id
  have hdiff_sub :
      (∑ i : Fin k, dotProduct
        (Optimization.timeStepDiff k ρ₀ ρK ρ₁ i - Optimization.timeStepDiff k ρ₀ ρK ρ₂ i)
        (Optimization.timeStepDiff k ρ₀ ρK ρ₁ i - Optimization.timeStepDiff k ρ₀ ρK ρ₂ i)) =
      ∑ i : Fin k, dotProduct
        (Optimization.timeStepDiffLinear k (ρ₁ - ρ₂) i)
        (Optimization.timeStepDiffLinear k (ρ₁ - ρ₂) i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrFun (timeStepDiff_sub_eq_linear k ρ₀ ρK ρ₁ ρ₂) i
    simp only [Pi.sub_apply] at hi
    rw [hi]
  rw [hdiff_sub] at hquad_id
  have hpos_lin := Optimization.sum_dotProduct_timeStepDiffLinear_pos k (ρ₁ - ρ₂)
    (sub_ne_zero.mpr hne)
  have hscaled :
      (β / 2) * (a * b * ∑ i : Fin k, dotProduct
        (Optimization.timeStepDiffLinear k (ρ₁ - ρ₂) i)
        (Optimization.timeStepDiffLinear k (ρ₁ - ρ₂) i)) =
      a * ((β / 2) * (∑ i : Fin k, dotProduct
        (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ₁ i)
        (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ₁ i))) +
      b * ((β / 2) * (∑ i : Fin k, dotProduct
        (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ₂ i)
        (Optimization.blockDivergence k tail head m i -
          Optimization.timeStepDiff k ρ₀ ρK ρ₂ i))) -
      (β / 2) * (∑ i : Fin k, dotProduct
        (Optimization.blockDivergence k tail head m i -
          Optimization.timeStepDiff k ρ₀ ρK (a • ρ₁ + b • ρ₂) i)
        (Optimization.blockDivergence k tail head m i -
          Optimization.timeStepDiff k ρ₀ ρK (a • ρ₁ + b • ρ₂) i)) := by
    rw [← hquad_id]
    ring
  have hmul_pos : 0 < (β / 2) * (a * b * ∑ i : Fin k, dotProduct
      (Optimization.timeStepDiffLinear k (ρ₁ - ρ₂) i)
      (Optimization.timeStepDiffLinear k (ρ₁ - ρ₂) i)) :=
    mul_pos (half_pos hβ) (mul_pos (mul_pos ha hb) hpos_lin)
  rw [hscaled] at hmul_pos
  exact sub_pos.mp hmul_pos

/-- Strict convexity of `rhoSubproblemObj` on the open cone of strictly positive trajectories
whenever `0 < β`. -/
theorem strictConvexOn_rhoSubproblemObj {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) {β : ℝ} (hβ : 0 < β)
    (m : Fin k → E → ℝ) (lam : Fin k → V → ℝ) :
    StrictConvexOn ℝ
      {ρ : Fin (k - 1) → V → ℝ |
        ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v}
      (rhoSubproblemObj k tail head ρ₀ ρK β m lam) := by
  refine ⟨(convexOn_discreteKineticEnergy_rho k tail head ρ₀ ρK m).1, ?_⟩
  intro ρ₁ h₁ ρ₂ h₂ hne a b ha hb hab
  have hkin := (convexOn_discreteKineticEnergy_rho k tail head ρ₀ ρK m).2 h₁ h₂ ha.le hb.le hab
  have hlin :
      (∑ i : Fin k, dotProduct (lam i)
        (Optimization.timeStepDiff k ρ₀ ρK (a • ρ₁ + b • ρ₂) i)) =
      a * (∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiff k ρ₀ ρK ρ₁ i)) +
        b * (∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiff k ρ₀ ρK ρ₂ i)) := by
    rw [timeStepDiff_combo k ρ₀ ρK ρ₁ ρ₂ hab]
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  have hquad := quadResidual_strict_comb k tail head ρ₀ ρK hβ m hne ha hb hab
  simp only [rhoSubproblemObj_def, smul_eq_mul] at hkin ⊢
  linarith

/-- Uniqueness of the interior minimizer of `rhoSubproblemObj` when `0 < β`. -/
theorem unique_isMinOn_rhoSubproblemObj_pos {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) {β : ℝ} (hβ : 0 < β)
    (m : Fin k → E → ℝ) (lam : Fin k → V → ℝ) {ρ₁ ρ₂ : Fin (k - 1) → V → ℝ}
    (hpos₁ : ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ₁ s v)
    (hpos₂ : ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ₂ s v)
    (hmin₁ : IsMinOn (rhoSubproblemObj k tail head ρ₀ ρK β m lam)
      {ρ | ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v} ρ₁)
    (hmin₂ : IsMinOn (rhoSubproblemObj k tail head ρ₀ ρK β m lam)
      {ρ | ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v} ρ₂) :
    ρ₁ = ρ₂ := by
  by_contra hne
  have hsc := strictConvexOn_rhoSubproblemObj k tail head ρ₀ ρK hβ m lam
  have hmem_mid : ((1 / 2 : ℝ) • ρ₁ + (1 / 2 : ℝ) • ρ₂) ∈
      {ρ : Fin (k - 1) → V → ℝ |
        ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v} :=
    hsc.1 hpos₁ hpos₂ (by positivity) (by positivity) (by norm_num)
  have hlt := hsc.2 hpos₁ hpos₂ hne (by positivity : (0 : ℝ) < 1 / 2)
    (by positivity : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle₁ : rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ₁ ≤
      rhoSubproblemObj k tail head ρ₀ ρK β m lam ((1 / 2 : ℝ) • ρ₁ + (1 / 2 : ℝ) • ρ₂) :=
    hmin₁ hmem_mid
  have hle₂ : rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ₂ ≤
      rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ₁ :=
    hmin₂ hpos₁
  simp only [smul_eq_mul] at hlt
  linarith

private lemma ennDiscreteMidpointAction_eq_ennKineticTerm {V E : Type*} [Fintype E]
    {k : ℕ} (hk : 1 ≤ k) (tail head : E → V) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (m : Fin k → E → ℝ) :
    ennDiscreteMidpointAction k tail head ρ₀ ρK ρ m =
      ∑ i : Fin k, ∑ e : E,
        Optimization.ennKineticTerm
          (midpointStepDensity k tail head ρ₀ ρK ρ i e) (√(k : ℝ) * m i e) := by
  rw [ennDiscreteMidpointAction_def]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsk_ne : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Optimization.ennKineticTerm_def]
  have hsq : (√(k : ℝ) * m i e) ^ 2 = (k : ℝ) * (m i e) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hk_pos.le]
  by_cases hm : m i e = 0
  · simp [hm]
  · have hm' : √(k : ℝ) * m i e ≠ 0 := mul_ne_zero hsk_ne hm
    rw [ite_eq_right hm, ite_eq_right hm', hsq]

private lemma isClosed_sublevel_ennRhoSubproblemObj {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) (tail head : E → V) (ρ₀ ρK : V → ℝ) (β : ℝ)
    (m : Fin k → E → ℝ) (lam : Fin k → V → ℝ) (M : ℝ) :
    IsClosed {ρ : Fin (k - 1) → V → ℝ |
      ennRhoSubproblemObj k tail head ρ₀ ρK β m lam ρ ≤ (M : EReal)} := by
  let C : Set (Fin (k - 1) → V → ℝ) := {ρ' | ∀ j v, 0 ≤ ρ' j v}
  have hC_closed : IsClosed C := by
    have heq : C = ⋂ j : Fin (k - 1), ⋂ v : V,
        (fun ρ : Fin (k - 1) → V → ℝ ↦ ρ j v) ⁻¹' Ici 0 := by
      ext ρ; simp [C]
    rw [heq]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun v ↦ isClosed_Ici.preimage (by fun_prop)
  have h_lsc_act : LowerSemicontinuous
      (fun ρ : Fin (k - 1) → V → ℝ ↦ ennDiscreteMidpointAction k tail head ρ₀ ρK ρ m) := by
    have heq : (fun ρ : Fin (k - 1) → V → ℝ ↦
        ennDiscreteMidpointAction k tail head ρ₀ ρK ρ m) =
        fun ρ ↦ ∑ i : Fin k, ∑ e : E,
          Optimization.ennKineticTerm
            (midpointStepDensity k tail head ρ₀ ρK ρ i e) (√(k : ℝ) * m i e) :=
      funext fun ρ ↦ ennDiscreteMidpointAction_eq_ennKineticTerm hk tail head ρ₀ ρK ρ m
    rw [heq]
    refine lowerSemicontinuous_sum (a := Finset.univ) fun i _ ↦
      lowerSemicontinuous_sum (a := Finset.univ) fun e _ ↦ ?_
    have hcont_mid : Continuous (fun ρ : Fin (k - 1) → V → ℝ ↦
        (midpointStepDensity k tail head ρ₀ ρK ρ i e, √(k : ℝ) * m i e)) := by
      simp only [midpointStepDensity_def, Optimization.fullDensityTrajectory_def]
      refine Continuous.prodMk (Continuous.div_const (Continuous.add ?_ ?_) 2) continuous_const
      · split_ifs <;> fun_prop
      · split_ifs <;> fun_prop
    exact Optimization.lowerSemicontinuous_ennKineticTerm.comp hcont_mid
  let Q : (Fin (k - 1) → V → ℝ) → ℝ := fun ρ ↦
    -(∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiff k ρ₀ ρK ρ i)) +
      (β / 2) * (∑ i : Fin k, dotProduct
        (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ i)
        (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ i))
  have hcont_traj (s : Fin (k + 1)) (v : V) :
      Continuous (fun ρ : Fin (k - 1) → V → ℝ ↦
        Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v) := by
    simp only [Optimization.fullDensityTrajectory_def]
    split_ifs <;> fun_prop
  have hcont_Q : Continuous Q := by
    dsimp only [Q, dotProduct, Optimization.timeStepDiff_apply]
    have hdiff_c : ∀ (i : Fin k) (v : V),
        Continuous (fun ρ : Fin (k - 1) → V → ℝ ↦
          (Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ -
            Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc) v) := fun i v ↦
      (hcont_traj i.succ v).sub (hcont_traj i.castSucc v)
    fun_prop
  have hsplit : {ρ : Fin (k - 1) → V → ℝ |
      ennRhoSubproblemObj k tail head ρ₀ ρK β m lam ρ ≤ (M : EReal)} =
      C ∩ {ρ | Q ρ ≤ M} ∩
        {ρ | ennDiscreteMidpointAction k tail head ρ₀ ρK ρ m ≤ ENNReal.ofReal (M - Q ρ)} := by
    ext ρ
    simp only [Set.mem_inter_iff]
    constructor
    · intro hle
      change ennRhoSubproblemObj k tail head ρ₀ ρK β m lam ρ ≤ (M : EReal) at hle
      have hρC : ρ ∈ C := by
        by_contra hnot
        have htop : ennRhoSubproblemObj k tail head ρ₀ ρK β m lam ρ = ⊤ := by
          rw [ennRhoSubproblemObj_def, VariationalAnalysis.charIndicator_of_notMem hnot,
            EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _),
            EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        rw [htop] at hle
        exact EReal.coe_ne_top M (top_le_iff.mp hle)
      have hle' : (ennDiscreteMidpointAction k tail head ρ₀ ρK ρ m : EReal) + (Q ρ : EReal) ≤
          (M : EReal) := by
        dsimp only [Q]
        rwa [ennRhoSubproblemObj_def, VariationalAnalysis.charIndicator_of_mem hρC, add_zero] at hle
      have hQM : Q ρ ≤ M := EReal.coe_le_coe_iff.mp
        ((le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)).trans hle')
      have hact_ne_top : ennDiscreteMidpointAction k tail head ρ₀ ρK ρ m ≠ ⊤ := by
        intro htop
        rw [htop, EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hle'
        exact EReal.coe_ne_top M (top_le_iff.mp hle')
      rw [← EReal.coe_ennreal_toReal hact_ne_top, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle'
      refine ⟨⟨hρC, hQM⟩, ?_⟩
      change ennDiscreteMidpointAction k tail head ρ₀ ρK ρ m ≤ ENNReal.ofReal (M - Q ρ)
      rw [← ENNReal.ofReal_toReal hact_ne_top]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rintro ⟨⟨hρC, hQM⟩, hact_le⟩
      have hact_ne_top : ennDiscreteMidpointAction k tail head ρ₀ ρK ρ m ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hact_le
      have htoReal : (ennDiscreteMidpointAction k tail head ρ₀ ρK ρ m).toReal ≤ M - Q ρ := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hact_le
        rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hQM)] at h
      change ennRhoSubproblemObj k tail head ρ₀ ρK β m lam ρ ≤ (M : EReal)
      rw [ennRhoSubproblemObj_def, VariationalAnalysis.charIndicator_of_mem hρC, add_zero,
        ← EReal.coe_ennreal_toReal hact_ne_top]
      change ((ennDiscreteMidpointAction k tail head ρ₀ ρK ρ m).toReal : EReal) + (Q ρ : EReal) ≤
        (M : EReal)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  rw [hsplit]
  refine (hC_closed.inter (isClosed_le hcont_Q continuous_const)).inter ?_
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_mem_nhds]
  intro ρ₀' hnot
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hnot
  obtain ⟨y, hy1, hy2⟩ := exists_between hnot
  have hcont_rhs : Continuous (fun ρ : Fin (k - 1) → V → ℝ ↦ ENNReal.ofReal (M - Q ρ)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.sub hcont_Q)
  have hopen1 : IsOpen {ρ : Fin (k - 1) → V → ℝ | ENNReal.ofReal (M - Q ρ) < y} :=
    isOpen_gt' y |>.preimage hcont_rhs
  have hopen2 :
      IsOpen {ρ : Fin (k - 1) → V → ℝ | y < ennDiscreteMidpointAction k tail head ρ₀ ρK ρ m} :=
    h_lsc_act.isOpen_preimage y
  filter_upwards [(hopen1.inter hopen2).mem_nhds ⟨hy1, hy2⟩] with ρ' ⟨h1, h2⟩
  change ENNReal.ofReal (M - Q ρ') < y at h1
  change y < ennDiscreteMidpointAction k tail head ρ₀ ρK ρ' m at h2
  exact not_le.mpr (h1.trans h2)

private lemma timeStepDiffLinear_coercive {V : Type*} [Fintype V] [Nonempty V]
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ρ : Fin (k - 1) → V → ℝ,
      c₀ * ‖ρ‖ ^ 2 ≤ ∑ i : Fin k,
        dotProduct (Optimization.timeStepDiffLinear k ρ i)
          (Optimization.timeStepDiffLinear k ρ i) := by
  classical
  let Q₀ : (Fin (k - 1) → V → ℝ) → ℝ := fun ρ ↦
    ∑ i : Fin k, dotProduct (Optimization.timeStepDiffLinear k ρ i)
      (Optimization.timeStepDiffLinear k ρ i)
  have hcont_traj (s : Fin (k + 1)) (v : V) :
      Continuous (fun ρ : Fin (k - 1) → V → ℝ ↦
        Optimization.fullDensityTrajectory k 0 0 ρ s v) := by
    simp only [Optimization.fullDensityTrajectory_def]
    split_ifs <;> fun_prop
  have hcont_Q₀ : Continuous Q₀ := by
    dsimp only [Q₀, dotProduct, Optimization.timeStepDiffLinear_apply]
    have hdiff_c : ∀ (i : Fin k) (v : V),
        Continuous (fun ρ : Fin (k - 1) → V → ℝ ↦
          (Optimization.fullDensityTrajectory k 0 0 ρ i.succ -
            Optimization.fullDensityTrajectory k 0 0 ρ i.castSucc) v) := fun i v ↦
      (hcont_traj i.succ v).sub (hcont_traj i.castSucc v)
    fun_prop
  have hne_sphere : (Metric.sphere (0 : Fin (k - 1) → V → ℝ) 1).Nonempty := by
    let j₀ : Fin (k - 1) := ⟨0, by omega⟩
    let v₀ : V := Classical.arbitrary V
    let e₀ : Fin (k - 1) → V → ℝ := fun j v ↦ if j = j₀ ∧ v = v₀ then 1 else 0
    have he₀ : ‖e₀‖ = 1 := by
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro j
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro v
        dsimp only [e₀]
        split_ifs <;> norm_num
      · have h1 : ‖e₀ j₀ v₀‖ ≤ ‖e₀‖ :=
          (norm_le_pi_norm (e₀ j₀) v₀).trans (norm_le_pi_norm e₀ j₀)
        simpa [e₀] using h1
    exact ⟨e₀, by simp [he₀]⟩
  obtain ⟨ρ_min, hρ_min_mem, hρ_min_isMin⟩ :=
    (isCompact_sphere (0 : Fin (k - 1) → V → ℝ) 1).exists_isMinOn hne_sphere hcont_Q₀.continuousOn
  have hρ_min_norm : ‖ρ_min‖ = 1 := by simpa using hρ_min_mem
  have hρ_min_ne : ρ_min ≠ 0 := fun h ↦ by simp [h] at hρ_min_norm
  refine ⟨Q₀ ρ_min, Optimization.sum_dotProduct_timeStepDiffLinear_pos k ρ_min hρ_min_ne,
    fun ρ ↦ ?_⟩
  by_cases hρ : ρ = 0
  · subst hρ
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      map_zero, Pi.zero_apply, dotProduct_zero, Finset.sum_const_zero, le_rfl]
  · have hnorm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
    have hunit_mem : (‖ρ‖⁻¹ • ρ) ∈ Metric.sphere (0 : Fin (k - 1) → V → ℝ) 1 := by
      simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hle : Q₀ ρ_min ≤ Q₀ (‖ρ‖⁻¹ • ρ) := hρ_min_isMin hunit_mem
    have hhom : Q₀ (‖ρ‖⁻¹ • ρ) = (‖ρ‖⁻¹) ^ 2 * Q₀ ρ := by
      simp only [Q₀, map_smul, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hhom] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖ρ‖)
    have hcancel : ‖ρ‖ ^ 2 * ((‖ρ‖⁻¹) ^ 2 * Q₀ ρ) = Q₀ ρ := by
      field_simp [hnorm_pos.ne']
    linarith

/-- Existence and uniqueness of the global minimizer of `ennRhoSubproblemObj` over nonnegative
interior density trajectories when `1 ≤ k` and `0 < β`. -/
theorem existsUnique_isMinOn_ennRhoSubproblemObj_nonneg {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) (tail head : E → V) {ρ₀ ρK : V → ℝ}
    (hρ₀ : ∀ v, 0 ≤ ρ₀ v) (hρK : ∀ v, 0 ≤ ρK v) {β : ℝ} (hβ : 0 < β)
    (m : Fin k → E → ℝ) (lam : Fin k → V → ℝ) :
    ∃! ρ : Fin (k - 1) → V → ℝ,
      IsMinOn (ennRhoSubproblemObj k tail head ρ₀ ρK β m lam) Set.univ ρ := by
  by_cases hsub : Subsingleton (Fin (k - 1) → V → ℝ)
  · refine ⟨0, fun r _ ↦ ?_, fun r _ ↦ Subsingleton.elim r 0⟩
    change ennRhoSubproblemObj k tail head ρ₀ ρK β m lam 0 ≤
      ennRhoSubproblemObj k tail head ρ₀ ρK β m lam r
    rw [Subsingleton.elim r 0]
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k - 1 = 0 := by omega
    apply hsub
    refine ⟨fun a b ↦ ?_⟩
    ext j
    exact Fin.elim0 (hk1 ▸ j)
  have hneV : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    apply hsub
    refine ⟨fun a b ↦ ?_⟩
    ext j v
    exact False.elim (hemp.false v)
  let F := ennRhoSubproblemObj k tail head ρ₀ ρK β m lam
  let ρ_init : Fin (k - 1) → V → ℝ := fun _ _ ↦ 1
  have hinit_nonneg : ρ_init ∈ {ρ' : Fin (k - 1) → V → ℝ | ∀ j v, 0 ≤ ρ' j v} :=
    fun _ _ ↦ zero_le_one
  have hinit_mid_pos : ∀ i e, 0 < midpointStepDensity k tail head ρ₀ ρK ρ_init i e := by
    intro i e
    rw [midpointStepDensity_apply]
    have htraj_nn (s : Fin (k + 1)) (v : V) :
        0 ≤ Optimization.fullDensityTrajectory k ρ₀ ρK ρ_init s v := by
      simp only [Optimization.fullDensityTrajectory_def]
      split_ifs
      · exact hρ₀ v
      · exact hρK v
      · exact zero_le_one
    by_cases hi0 : i.1 = 0
    · have hs1 : (i.succ : Fin (k + 1)) = ⟨(⟨0, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ := by
        ext; simp [hi0]
      have hpos1 : 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ_init i.succ (head e) := by
        rw [hs1, Optimization.fullDensityTrajectory_succ_cast]; exact zero_lt_one
      linarith [htraj_nn i.castSucc (tail e)]
    · have hs0 : (i.castSucc : Fin (k + 1)) =
          ⟨(⟨i.1 - 1, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ := by
        ext; simp; omega
      have hpos0 : 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ_init i.castSucc (tail e) := by
        rw [hs0, Optimization.fullDensityTrajectory_succ_cast]; exact zero_lt_one
      linarith [htraj_nn i.succ (head e)]
  have hinit_ne_top : F ρ_init ≠ ⊤ := by
    dsimp only [F]
    rw [ennRhoSubproblemObj_def,
      ennDiscreteMidpointAction_eq_ofReal k tail head hinit_mid_pos m,
      VariationalAnalysis.charIndicator_of_mem hinit_nonneg, add_zero,
      EReal.coe_ennreal_ofReal, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  let M : ℝ := (F ρ_init).toReal
  have hinit_le_M : F ρ_init ≤ (M : EReal) :=
    (EReal.coe_toReal hinit_ne_top
      (ennRhoSubproblemObj_ne_bot k tail head ρ₀ ρK β m lam ρ_init)).ge
  let S : Set (Fin (k - 1) → V → ℝ) := {ρ | F ρ ≤ (M : EReal)}
  have hS_closed : IsClosed S :=
    isClosed_sublevel_ennRhoSubproblemObj hk tail head ρ₀ ρK β m lam M
  obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ := timeStepDiffLinear_coercive (V := V) hk2
  let d : Fin k → V → ℝ :=
    Optimization.blockDivergence k tail head m - Optimization.timeStepDiffOffset k ρ₀ ρK
  let w : Fin (k - 1) → V → ℝ :=
    Optimization.timeStepDiffAdjoint k lam + β • Optimization.timeStepDiffAdjoint k d
  let C₁ : ℝ := ∑ j : Fin (k - 1), ∑ v : V, |w j v|
  let C₂ : ℝ := |(∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiffOffset k ρ₀ ρK i)) -
    (β / 2) * (∑ i : Fin k, dotProduct (d i) (d i))|
  let A : ℝ := β * c₀ / 2
  have hA_pos : 0 < A := by positivity
  have hS_bounded : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin (k - 1) → V → ℝ)]
    refine ⟨√(max 0 ((M + C₂ + C₁ ^ 2 / (2 * A)) / (A / 2))), fun ρ hρ ↦ ?_⟩
    change F ρ ≤ (M : EReal) at hρ
    rw [Metric.mem_closedBall, dist_zero_right]
    have hρ_mem : ρ ∈ {ρ' : Fin (k - 1) → V → ℝ | ∀ j v, 0 ≤ ρ' j v} := by
      by_contra hnot
      have htop : F ρ = ⊤ := by
        dsimp only [F]
        rw [ennRhoSubproblemObj_def, VariationalAnalysis.charIndicator_of_notMem hnot,
          EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _),
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      rw [htop] at hρ
      exact EReal.coe_ne_top M (top_le_iff.mp hρ)
    let Q : ℝ := -(∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiff k ρ₀ ρK ρ i)) +
      (β / 2) * (∑ i : Fin k, dotProduct
        (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ i)
        (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK ρ i))
    have hQ_le : Q ≤ M := by
      have hF : F ρ = (ennDiscreteMidpointAction k tail head ρ₀ ρK ρ m : EReal) + (Q : EReal) := by
        dsimp only [F, Q]
        rw [ennRhoSubproblemObj_def, VariationalAnalysis.charIndicator_of_mem hρ_mem, add_zero]
      rw [hF] at hρ
      exact EReal.coe_le_coe_iff.mp
        ((le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)).trans hρ)
    have hQ_expand : Q = (β / 2) * (∑ i : Fin k,
        dotProduct (Optimization.timeStepDiffLinear k ρ i)
          (Optimization.timeStepDiffLinear k ρ i)) -
        (∑ j : Fin (k - 1), dotProduct (w j) (ρ j)) -
        ((∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiffOffset k ρ₀ ρK i)) -
          (β / 2) * (∑ i : Fin k, dotProduct (d i) (d i))) := by
      dsimp only [Q, w, d]
      rw [Optimization.timeStepDiff_eq_linear_add]
      have hsum1 :
          (∑ i : Fin k, dotProduct (lam i)
            ((Optimization.timeStepDiffLinear k ρ + Optimization.timeStepDiffOffset k ρ₀ ρK) i)) =
          (∑ j : Fin (k - 1), dotProduct (Optimization.timeStepDiffAdjoint k lam j) (ρ j)) +
          (∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiffOffset k ρ₀ ρK i)) := by
        have h1 :
            (∑ i : Fin k, dotProduct (lam i)
              ((Optimization.timeStepDiffLinear k ρ + Optimization.timeStepDiffOffset k ρ₀ ρK) i)) =
            (∑ i : Fin k, dotProduct (Optimization.timeStepDiffLinear k ρ i) (lam i)) +
            (∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiffOffset k ρ₀ ρK i)) := by
          simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
        rw [h1, Optimization.sum_dotProduct_timeStepDiffLinear]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ dotProduct_comm _ _
      have hsum2 :
          (∑ i : Fin k, dotProduct
            (Optimization.blockDivergence k tail head m i -
              (Optimization.timeStepDiffLinear k ρ + Optimization.timeStepDiffOffset k ρ₀ ρK) i)
            (Optimization.blockDivergence k tail head m i -
              (Optimization.timeStepDiffLinear k ρ + Optimization.timeStepDiffOffset k ρ₀ ρK) i)) =
          (∑ i : Fin k, dotProduct
            (Optimization.blockDivergence k tail head m i -
              Optimization.timeStepDiffOffset k ρ₀ ρK i)
            (Optimization.blockDivergence k tail head m i -
              Optimization.timeStepDiffOffset k ρ₀ ρK i)) -
          2 * (∑ j : Fin (k - 1), dotProduct
            (Optimization.timeStepDiffAdjoint k
              (Optimization.blockDivergence k tail head m -
                Optimization.timeStepDiffOffset k ρ₀ ρK) j) (ρ j)) +
          (∑ i : Fin k, dotProduct
            (Optimization.timeStepDiffLinear k ρ i)
            (Optimization.timeStepDiffLinear k ρ i)) := by
        have hcross :
            (∑ i : Fin k, dotProduct
              (Optimization.timeStepDiffLinear k ρ i)
              ((Optimization.blockDivergence k tail head m -
                Optimization.timeStepDiffOffset k ρ₀ ρK) i)) =
            ∑ j : Fin (k - 1), dotProduct
              (Optimization.timeStepDiffAdjoint k
                (Optimization.blockDivergence k tail head m -
                  Optimization.timeStepDiffOffset k ρ₀ ρK) j) (ρ j) := by
          rw [Optimization.sum_dotProduct_timeStepDiffLinear]
          exact Finset.sum_congr rfl fun j _ ↦ dotProduct_comm _ _
        rw [← hcross]
        simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hsum1, hsum2]
      simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        sub_mul, mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    have hlin_bound : (∑ j : Fin (k - 1), dotProduct (w j) (ρ j)) ≤ C₁ * ‖ρ‖ := by
      calc ∑ j : Fin (k - 1), dotProduct (w j) (ρ j)
          ≤ ∑ j : Fin (k - 1), ∑ v : V, |w j v| * ‖ρ‖ :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun v _ ↦ by
              calc w j v * ρ j v ≤ |w j v * ρ j v| := le_abs_self _
                _ = |w j v| * |ρ j v| := abs_mul _ _
                _ ≤ |w j v| * ‖ρ‖ := mul_le_mul_of_nonneg_left
                    ((norm_le_pi_norm (ρ j) v).trans (norm_le_pi_norm ρ j)) (abs_nonneg _)
        _ = C₁ * ‖ρ‖ := by dsimp only [C₁]; simp_rw [← Finset.sum_mul]
    have hconst_bound :
        ((∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiffOffset k ρ₀ ρK i)) -
          (β / 2) * (∑ i : Fin k, dotProduct (d i) (d i))) ≤ C₂ := le_abs_self _
    have hquad_ge : A * ‖ρ‖ ^ 2 ≤ (β / 2) * (∑ i : Fin k,
        dotProduct (Optimization.timeStepDiffLinear k ρ i)
          (Optimization.timeStepDiffLinear k ρ i)) := by
      dsimp only [A]; nlinarith [hc₀_bound ρ]
    have hsq_comp : 0 ≤ (A / 2) * (‖ρ‖ - C₁ / A) ^ 2 := by positivity
    have hsq_expand : (A / 2) * (‖ρ‖ - C₁ / A) ^ 2 =
        (A / 2) * ‖ρ‖ ^ 2 - C₁ * ‖ρ‖ + C₁ ^ 2 / (2 * A) := by
      field_simp [hA_pos.ne']; ring
    have hnorm_sq_le : ‖ρ‖ ^ 2 ≤ (M + C₂ + C₁ ^ 2 / (2 * A)) / (A / 2) := by
      rw [le_div_iff₀ (half_pos hA_pos)]; nlinarith
    calc ‖ρ‖ = √(‖ρ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ρ)).symm
      _ ≤ √(max 0 ((M + C₂ + C₁ ^ 2 / (2 * A)) / (A / 2))) :=
          Real.sqrt_le_sqrt (hnorm_sq_le.trans (le_max_right _ _))
  have hS_compact : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bounded⟩
  have hF_lsc : LowerSemicontinuous F := by
    refine lowerSemicontinuous_iff_isClosed_preimage.mpr fun a ↦ ?_
    by_cases hbot : a = ⊥
    · subst hbot
      have hemp : F ⁻¹' Set.Iic (⊥ : EReal) = ∅ := by
        ext r
        simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, Set.mem_empty_iff_false, iff_false]
        exact ennRhoSubproblemObj_ne_bot k tail head ρ₀ ρK β m lam r
      rw [hemp]
      exact isClosed_empty
    · by_cases htop : a = ⊤
      · subst htop
        have huniv : F ⁻¹' Set.Iic (⊤ : EReal) = Set.univ := by ext r; simp
        rw [huniv]
        exact isClosed_univ
      · have ha : a = (a.toReal : EReal) := (EReal.coe_toReal htop hbot).symm
        rw [ha]
        exact isClosed_sublevel_ennRhoSubproblemObj hk tail head ρ₀ ρK β m lam a.toReal
  obtain ⟨ρStar, hρStar_mem, hρStar_min⟩ :=
    (hF_lsc.lowerSemicontinuousOn S).exists_isMinOn ⟨ρ_init, hinit_le_M⟩ hS_compact
  have hρStar_global : IsMinOn F Set.univ ρStar := by
    intro r _
    by_cases hr : r ∈ S
    · exact hρStar_min hr
    · exact hρStar_mem.trans (not_le.mp (show ¬ F r ≤ (M : EReal) from hr)).le
  refine ⟨ρStar, hρStar_global, fun ρ' hρ'_min ↦ ?_⟩
  by_contra hne
  have hρStar_le_init : F ρStar ≤ F ρ_init := hρStar_global (Set.mem_univ ρ_init)
  have hρ'_eq : F ρ' = F ρStar :=
    le_antisymm (hρ'_min (Set.mem_univ ρStar)) (hρStar_global (Set.mem_univ ρ'))
  have hρStar_ne_top : F ρStar ≠ ⊤ := fun htop ↦
    hinit_ne_top (top_le_iff.mp (htop ▸ hρStar_le_init))
  have hρ'_ne_top : F ρ' ≠ ⊤ := hρ'_eq ▸ hρStar_ne_top
  have hnonneg_of_ne_top {r : Fin (k - 1) → V → ℝ} (hr : F r ≠ ⊤) :
      (∀ j v, 0 ≤ r j v) ∧ ennDiscreteMidpointAction k tail head ρ₀ ρK r m ≠ ⊤ := by
    have hr1 : ∀ j v, 0 ≤ r j v := by
      by_contra hnot
      apply hr; dsimp only [F]
      rw [ennRhoSubproblemObj_def, VariationalAnalysis.charIndicator_of_notMem hnot,
        EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    refine ⟨hr1, fun htop ↦ hr ?_⟩
    dsimp only [F]
    rw [ennRhoSubproblemObj_def, htop, EReal.coe_ennreal_top,
      VariationalAnalysis.charIndicator_of_mem hr1, add_zero,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  obtain ⟨hρStar_nonneg, hactStar_ne_top⟩ := hnonneg_of_ne_top hρStar_ne_top
  obtain ⟨hρ'_nonneg, hact'_ne_top⟩ := hnonneg_of_ne_top hρ'_ne_top
  let ρMid : Fin (k - 1) → V → ℝ := (1 / 2 : ℝ) • ρStar + (1 / 2 : ℝ) • ρ'
  have hρMid_nonneg : ∀ j v, 0 ≤ ρMid j v := fun j v ↦ by
    simp only [ρMid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hρStar_nonneg j v, hρ'_nonneg j v]
  have hmid_nn (r : Fin (k - 1) → V → ℝ) (hr : ∀ j v, 0 ≤ r j v) (i : Fin k) (e : E) :
      0 ≤ midpointStepDensity k tail head ρ₀ ρK r i e := by
    refine midpointStepDensity_nonneg_of_nonneg k tail head (fun s v ↦ ?_) i e
    simp only [Optimization.fullDensityTrajectory_def]
    split_ifs
    · exact hρ₀ v
    · exact hρK v
    · exact hr _ v
  have hact_conv :
      ennDiscreteMidpointAction k tail head ρ₀ ρK ρMid m ≤
        ENNReal.ofReal (1 / 2 : ℝ) * ennDiscreteMidpointAction k tail head ρ₀ ρK ρStar m +
          ENNReal.ofReal (1 / 2 : ℝ) * ennDiscreteMidpointAction k tail head ρ₀ ρK ρ' m := by
    rw [ennDiscreteMidpointAction_eq_ennKineticTerm hk,
      ennDiscreteMidpointAction_eq_ennKineticTerm hk,
      ennDiscreteMidpointAction_eq_ennKineticTerm hk,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hmid_comb :
        midpointStepDensity k tail head ρ₀ ρK ρMid i e =
          (1 / 2 : ℝ) * midpointStepDensity k tail head ρ₀ ρK ρStar i e +
            (1 / 2 : ℝ) * midpointStepDensity k tail head ρ₀ ρK ρ' i e := by
      dsimp only [ρMid]
      simp only [midpointStepDensity_apply,
        fullDensityTrajectory_combo k ρ₀ ρK ρStar ρ' (a := 1 / 2) (b := 1 / 2) (by norm_num)]
      ring
    rw [hmid_comb]
    conv_lhs =>
      rw [show √(k : ℝ) * m i e =
        (1 / 2 : ℝ) * (√(k : ℝ) * m i e) + (1 / 2 : ℝ) * (√(k : ℝ) * m i e) by ring]
    exact Optimization.ennKineticTerm_convex_comb_le
      (hmid_nn ρStar hρStar_nonneg i e) (hmid_nn ρ' hρ'_nonneg i e)
      (by norm_num) (by norm_num) (by norm_num) _ _
  have hne_top_rhs :
      ENNReal.ofReal (1 / 2 : ℝ) * ennDiscreteMidpointAction k tail head ρ₀ ρK ρStar m +
        ENNReal.ofReal (1 / 2 : ℝ) * ennDiscreteMidpointAction k tail head ρ₀ ρK ρ' m ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hactStar_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hact'_ne_top⟩
  have hactMid_ne_top : ennDiscreteMidpointAction k tail head ρ₀ ρK ρMid m ≠ ⊤ :=
    ne_top_of_le_ne_top hne_top_rhs hact_conv
  have hact_real :
      (ennDiscreteMidpointAction k tail head ρ₀ ρK ρMid m).toReal ≤
        (1 / 2 : ℝ) * (ennDiscreteMidpointAction k tail head ρ₀ ρK ρStar m).toReal +
          (1 / 2 : ℝ) * (ennDiscreteMidpointAction k tail head ρ₀ ρK ρ' m).toReal := by
    have htoReal := ENNReal.toReal_mono hne_top_rhs hact_conv
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hactStar_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hact'_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at htoReal
    exact htoReal
  let Q : (Fin (k - 1) → V → ℝ) → ℝ := fun r ↦
    -(∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiff k ρ₀ ρK r i)) +
      (β / 2) * (∑ i : Fin k, dotProduct
        (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK r i)
        (Optimization.blockDivergence k tail head m i - Optimization.timeStepDiff k ρ₀ ρK r i))
  have hQ_strict : Q ρMid < (1 / 2 : ℝ) * Q ρStar + (1 / 2 : ℝ) * Q ρ' := by
    have hlin :
        (∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiff k ρ₀ ρK ρMid i)) =
        (1 / 2 : ℝ) *
            (∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiff k ρ₀ ρK ρStar i)) +
          (1 / 2 : ℝ) *
            (∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiff k ρ₀ ρK ρ' i)) := by
      dsimp only [ρMid]
      rw [timeStepDiff_combo k ρ₀ ρK ρStar ρ' (by norm_num)]
      simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    have hquad := quadResidual_strict_comb k tail head ρ₀ ρK hβ m (Ne.symm hne)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    dsimp only [Q, ρMid] at hlin ⊢
    linarith
  have hF_eq {r : Fin (k - 1) → V → ℝ} (hr_nn : ∀ j v, 0 ≤ r j v)
      (hact_nt : ennDiscreteMidpointAction k tail head ρ₀ ρK r m ≠ ⊤) :
      F r = (((ennDiscreteMidpointAction k tail head ρ₀ ρK r m).toReal + Q r : ℝ) : EReal) := by
    dsimp only [F, Q]
    rw [ennRhoSubproblemObj_def, VariationalAnalysis.charIndicator_of_mem hr_nn, add_zero,
      ← EReal.coe_ennreal_toReal hact_nt, ← EReal.coe_add]
  have heq_real :
      (ennDiscreteMidpointAction k tail head ρ₀ ρK ρ' m).toReal + Q ρ' =
        (ennDiscreteMidpointAction k tail head ρ₀ ρK ρStar m).toReal + Q ρStar := by
    have h := hρ'_eq
    rw [hF_eq hρ'_nonneg hact'_ne_top, hF_eq hρStar_nonneg hactStar_ne_top,
      EReal.coe_eq_coe_iff] at h
    exact h
  have hlt_F : F ρMid < F ρStar := by
    rw [hF_eq hρMid_nonneg hactMid_ne_top, hF_eq hρStar_nonneg hactStar_ne_top,
      EReal.coe_lt_coe_iff]
    linarith
  exact not_lt_of_ge (hρStar_global (Set.mem_univ ρMid)) hlt_F

/-- Kinetic energy partial derivative with respect to interior density $\rho_j(v)$:
$-\frac{k}{4 \rho_j(v)^2}\left(\sum_{\mathrm{tail}(e)=v} m_{j+1}(e)^2 +
\sum_{\mathrm{head}(e)=v} m_j(e)^2\right)$. -/
def kineticRhoGrad {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (m : Fin k → E → ℝ) (ρ : Fin (k - 1) → V → ℝ)
    (j : Fin (k - 1)) (v : V) : ℝ :=
  -((k : ℝ) / 4) *
    ((∑ e : E with tail e = v, m ⟨j.1 + 1, by omega⟩ e ^ 2) +
      (∑ e : E with head e = v, m ⟨j.1, by omega⟩ e ^ 2)) / (ρ j v) ^ 2

/-- Definitional unfolding of `kineticRhoGrad`. -/
theorem kineticRhoGrad_def {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (m : Fin k → E → ℝ) (ρ : Fin (k - 1) → V → ℝ) :
    kineticRhoGrad k tail head m ρ = fun j v ↦
      -((k : ℝ) / 4) *
        ((∑ e : E with tail e = v, m ⟨j.1 + 1, by omega⟩ e ^ 2) +
          (∑ e : E with head e = v, m ⟨j.1, by omega⟩ e ^ 2)) / (ρ j v) ^ 2 :=
  rfl

/-- Pointwise evaluation of `kineticRhoGrad`. -/
@[simp, grind =]
theorem kineticRhoGrad_apply {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (m : Fin k → E → ℝ) (ρ : Fin (k - 1) → V → ℝ)
    (j : Fin (k - 1)) (v : V) :
    kineticRhoGrad k tail head m ρ j v =
      -((k : ℝ) / 4) *
        ((∑ e : E with tail e = v, m ⟨j.1 + 1, by omega⟩ e ^ 2) +
          (∑ e : E with head e = v, m ⟨j.1, by omega⟩ e ^ 2)) / (ρ j v) ^ 2 :=
  rfl

/-- Block-tridiagonal gradient of `rhoSubproblemObj` at an interior density trajectory `ρ`:
$\nabla_{\boldsymbol{\rho}} \mathcal{L}_{\boldsymbol{\rho}}(\boldsymbol{\rho}) =
\beta D_k^\top (\Delta\boldsymbol{\rho} - \mathbf{D}\mathbf{m}) - D_k^\top \lambda
+ \nabla_{\boldsymbol{\rho}} \mathcal{J}(\boldsymbol{\rho}, \mathbf{m})$. -/
def blockTridiagonalRhoGrad {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) (β : ℝ)
    (m : Fin k → E → ℝ) (lam : Fin k → V → ℝ) (ρ : Fin (k - 1) → V → ℝ) :
    Fin (k - 1) → V → ℝ :=
  fun j v ↦
    β * Optimization.timeStepDiffAdjoint k (Optimization.timeStepDiff k ρ₀ ρK ρ) j v -
      β * Optimization.timeStepDiffAdjoint k (Optimization.blockDivergence k tail head m) j v -
      Optimization.timeStepDiffAdjoint k lam j v +
      kineticRhoGrad k tail head m ρ j v

/-- Definitional unfolding of `blockTridiagonalRhoGrad`. -/
theorem blockTridiagonalRhoGrad_def {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) (β : ℝ)
    (m : Fin k → E → ℝ) (lam : Fin k → V → ℝ) (ρ : Fin (k - 1) → V → ℝ) :
    blockTridiagonalRhoGrad k tail head ρ₀ ρK β m lam ρ = fun j v ↦
      β * Optimization.timeStepDiffAdjoint k (Optimization.timeStepDiff k ρ₀ ρK ρ) j v -
        β * Optimization.timeStepDiffAdjoint k (Optimization.blockDivergence k tail head m) j v -
        Optimization.timeStepDiffAdjoint k lam j v +
        kineticRhoGrad k tail head m ρ j v :=
  rfl

/-- Pointwise evaluation of `blockTridiagonalRhoGrad`. -/
@[simp, grind =]
theorem blockTridiagonalRhoGrad_apply {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) (β : ℝ)
    (m : Fin k → E → ℝ) (lam : Fin k → V → ℝ) (ρ : Fin (k - 1) → V → ℝ)
    (j : Fin (k - 1)) (v : V) :
    blockTridiagonalRhoGrad k tail head ρ₀ ρK β m lam ρ j v =
      β * Optimization.timeStepDiffAdjoint k (Optimization.timeStepDiff k ρ₀ ρK ρ) j v -
        β * Optimization.timeStepDiffAdjoint k (Optimization.blockDivergence k tail head m) j v -
        Optimization.timeStepDiffAdjoint k lam j v +
        kineticRhoGrad k tail head m ρ j v :=
  rfl

/-- Explicit block-tridiagonal three-point time-stencil expansion of `blockTridiagonalRhoGrad`
using `Optimization.timeStepDiffAdjoint_timeStepDiffLinear_apply`. -/
theorem blockTridiagonalRhoGrad_eq_tridiagonal {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) (β : ℝ)
    (m : Fin k → E → ℝ) (lam : Fin k → V → ℝ) (ρ : Fin (k - 1) → V → ℝ)
    (j : Fin (k - 1)) (v : V) :
    blockTridiagonalRhoGrad k tail head ρ₀ ρK β m lam ρ j v =
      β * (2 * ρ j v - (if h1 : 0 < j.1 then ρ ⟨j.1 - 1, by omega⟩ v else 0) -
          (if h2 : j.1 + 1 < k - 1 then ρ ⟨j.1 + 1, by omega⟩ v else 0) +
          Optimization.timeStepDiffAdjoint k (Optimization.timeStepDiffOffset k ρ₀ ρK) j v) -
        β * Optimization.timeStepDiffAdjoint k (Optimization.blockDivergence k tail head m) j v -
        Optimization.timeStepDiffAdjoint k lam j v -
        ((k : ℝ) / 4) *
          ((∑ e : E with tail e = v, m ⟨j.1 + 1, by omega⟩ e ^ 2) +
            (∑ e : E with head e = v, m ⟨j.1, by omega⟩ e ^ 2)) / (ρ j v) ^ 2 := by
  rw [blockTridiagonalRhoGrad_apply, Optimization.timeStepDiff_eq_linear_add, map_add,
    Pi.add_apply, Optimization.timeStepDiffAdjoint_timeStepDiffLinear_apply, kineticRhoGrad_apply]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply, dite_apply,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma fullDensityTrajectory_add_smul {V : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ)
    (ρ dρ : Fin (k - 1) → V → ℝ) (t : ℝ) (s : Fin (k + 1)) (v : V) :
    Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) s v =
      Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v +
        t * Optimization.fullDensityTrajectory k 0 0 dρ s v := by
  simp only [Optimization.fullDensityTrajectory_def]
  split_ifs
  · simp
  · simp
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma sum_kineticRhoGrad_eq {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ)
    (m : Fin k → E → ℝ) (ρ dρ : Fin (k - 1) → V → ℝ) :
    (∑ j : Fin (k - 1), dotProduct (kineticRhoGrad k tail head m ρ j) (dρ j)) =
      -(1 / 2 : ℝ) * ∑ i : Fin k, ∑ e : E,
        (k : ℝ) * (m i e) ^ 2 *
          (Optimization.fullDensityTrajectory k 0 0 dρ i.castSucc (tail e) /
              (2 * (Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e)) ^ 2) +
            Optimization.fullDensityTrajectory k 0 0 dρ i.succ (head e) /
              (2 * (Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e)) ^ 2)) := by
  rcases k with _ | _ | n
  · simp
  · rw [Fin.sum_univ_one]
    simp [Optimization.fullDensityTrajectory_def]
  · have hcast :
        (∑ i : Fin (n + 2), ∑ e : E,
          ((n + 2 : ℕ) : ℝ) * (m i e) ^ 2 *
            (Optimization.fullDensityTrajectory (n + 2) 0 0 dρ i.castSucc (tail e) /
              (2 * (Optimization.fullDensityTrajectory (n + 2) ρ₀ ρK ρ
                i.castSucc (tail e)) ^ 2))) =
        ∑ j : Fin (n + 1), ∑ v : V,
          ((n + 2 : ℕ) : ℝ) * (∑ e : E with tail e = v, m ⟨j.1 + 1, by omega⟩ e ^ 2) *
            (dρ j v / (2 * (ρ j v) ^ 2)) := by
      rw [Fin.sum_univ_succ]
      have h0 :
          (∑ e : E, ((n + 2 : ℕ) : ℝ) * (m 0 e) ^ 2 *
            (Optimization.fullDensityTrajectory (n + 2) 0 0 dρ (0 : Fin (n + 2)).castSucc (tail e) /
              (2 * (Optimization.fullDensityTrajectory (n + 2) ρ₀ ρK ρ
                (0 : Fin (n + 2)).castSucc (tail e)) ^ 2))) = 0 := by
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        rw [show (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) from rfl,
          Optimization.fullDensityTrajectory_zero]
        simp
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : (j.succ.castSucc : Fin (n + 3)) = ⟨j.1 + 1, by omega⟩ := rfl
      simp_rw [hidx, Optimization.fullDensityTrajectory_succ_cast]
      rw [← Finset.sum_fiberwise_of_maps_to (g := tail) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hterm :
          (∑ e : E with tail e = v, ((n + 2 : ℕ) : ℝ) * (m j.succ e) ^ 2 *
            (dρ j (tail e) / (2 * (ρ j (tail e)) ^ 2))) =
          ∑ e : E with tail e = v,
            (((n + 2 : ℕ) : ℝ) * (dρ j v / (2 * (ρ j v) ^ 2))) * (m ⟨j.1 + 1, by omega⟩ e ^ 2) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [(Finset.mem_filter.mp he).2, show j.succ = ⟨j.1 + 1, by omega⟩ from rfl]
        ring
      rw [hterm, ← Finset.mul_sum]
      ring
    have hsucc :
        (∑ i : Fin (n + 2), ∑ e : E,
          ((n + 2 : ℕ) : ℝ) * (m i e) ^ 2 *
            (Optimization.fullDensityTrajectory (n + 2) 0 0 dρ i.succ (head e) /
              (2 * (Optimization.fullDensityTrajectory (n + 2) ρ₀ ρK ρ
                i.succ (head e)) ^ 2))) =
        ∑ j : Fin (n + 1), ∑ v : V,
          ((n + 2 : ℕ) : ℝ) * (∑ e : E with head e = v, m ⟨j.1, by omega⟩ e ^ 2) *
            (dρ j v / (2 * (ρ j v) ^ 2)) := by
      rw [Fin.sum_univ_castSucc]
      have hlast :
          (∑ e : E, ((n + 2 : ℕ) : ℝ) * (m (Fin.last (n + 1)) e) ^ 2 *
            (Optimization.fullDensityTrajectory (n + 2) 0 0 dρ
              (Fin.last (n + 1)).succ (head e) /
              (2 * (Optimization.fullDensityTrajectory (n + 2) ρ₀ ρK ρ
                (Fin.last (n + 1)).succ (head e)) ^ 2))) = 0 := by
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        rw [show (Fin.last (n + 1)).succ = Fin.last (n + 2) from rfl,
          Optimization.fullDensityTrajectory_last]
        simp
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : (j.castSucc.succ : Fin (n + 3)) = ⟨j.1 + 1, by omega⟩ := rfl
      simp_rw [hidx, Optimization.fullDensityTrajectory_succ_cast]
      rw [← Finset.sum_fiberwise_of_maps_to (g := head) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hterm :
          (∑ e : E with head e = v, ((n + 2 : ℕ) : ℝ) * (m j.castSucc e) ^ 2 *
            (dρ j (head e) / (2 * (ρ j (head e)) ^ 2))) =
          ∑ e : E with head e = v,
            (((n + 2 : ℕ) : ℝ) * (dρ j v / (2 * (ρ j v) ^ 2))) * (m ⟨j.1, by omega⟩ e ^ 2) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [(Finset.mem_filter.mp he).2, show j.castSucc = ⟨j.1, by omega⟩ from rfl]
        ring
      rw [hterm, ← Finset.mul_sum]
      ring
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hcast, hsucc, ← Finset.sum_add_distrib]
    simp only [dotProduct, kineticRhoGrad_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hρjv : ρ j v = 0
    · simp [hρjv]
    · field_simp [hρjv]
      simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      refine congrArg Neg.neg ?_
      congr 1
      · exact Finset.sum_congr rfl fun e _ ↦ by ring
      · exact Finset.sum_congr rfl fun e _ ↦ by ring

private lemma hasDerivAt_sq_affine (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (x + t * y) ^ 2) (2 * x * y) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ x + t * y) y 0 :=
    ((hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).mul_const y)).congr_deriv
      (by simp)
  have hmul : HasDerivAt (fun t : ℝ ↦ (x + t * y) * (x + t * y))
      (y * (x + 0 * y) + (x + 0 * y) * y) 0 := hlin.mul hlin
  have heq : (fun t : ℝ ↦ (x + t * y) ^ 2) = fun t ↦ (x + t * y) * (x + t * y) :=
    funext fun t ↦ sq (x + t * y)
  rw [heq]
  exact hmul.congr_deriv (by ring)

private lemma hasDerivAt_inv_two_affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (2 * (a + t * b))⁻¹) (-(2 * b) / (2 * a) ^ 2) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * a + 2 * b * t) (2 * b) 0 :=
    ((hasDerivAt_const (0 : ℝ) (2 * a)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * b))).congr_deriv (by simp)
  have hinv := hlin.inv (by simpa using mul_ne_zero two_ne_zero ha)
  have heq : (fun t : ℝ ↦ (2 * (a + t * b))⁻¹) = fun t ↦ (2 * a + 2 * b * t)⁻¹ :=
    funext fun t ↦ by ring
  rw [heq]
  exact hinv.congr_deriv (by simp)

private lemma hasDerivAt_discreteKineticEnergy_joint {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (k : ℕ) (tail head : E → V) {ρ₀ ρK : V → ℝ}
    {ρ : Fin (k - 1) → V → ℝ} (hρ : ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v)
    (dρ : Fin (k - 1) → V → ℝ) (m dm : Fin k → E → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ discreteKineticEnergy k tail head ρ₀ ρK (ρ + t • dρ) (m + t • dm))
      ((∑ i : Fin k, dotProduct (stepKineticWeight k tail head ρ₀ ρK ρ i *ᵥ m i) (dm i)) +
        (∑ j : Fin (k - 1), dotProduct (kineticRhoGrad k tail head m ρ j) (dρ j)))
      0 := by
  have hterm (i : Fin k) (e : E) :
      HasDerivAt
        (fun t : ℝ ↦
          (1 / 2 : ℝ) * ((k : ℝ) * (((m + t • dm) i e) ^ 2 *
            ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.castSucc (tail e))⁻¹ +
              (2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.succ (head e))⁻¹))))
        ((1 / 2 : ℝ) * ((k : ℝ) * (2 * m i e * dm i e *
            ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
              (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹) +
          (m i e) ^ 2 *
            (-(2 * Optimization.fullDensityTrajectory k 0 0 dρ i.castSucc (tail e)) /
                (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e)) ^ 2 +
              -(2 * Optimization.fullDensityTrajectory k 0 0 dρ i.succ (head e)) /
                (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e)) ^ 2))))
        0 := by
    have hm_sq : HasDerivAt (fun t : ℝ ↦ ((m + t • dm) i e) ^ 2) (2 * m i e * dm i e) 0 := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        hasDerivAt_sq_affine (m i e) (dm i e)
    have hinv₁ : HasDerivAt
        (fun t : ℝ ↦
          (2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.castSucc (tail e))⁻¹)
        (-(2 * Optimization.fullDensityTrajectory k 0 0 dρ i.castSucc (tail e)) /
          (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e)) ^ 2) 0 := by
      have heq :
          (fun t : ℝ ↦
            (2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.castSucc (tail e))⁻¹) =
          fun t : ℝ ↦
            (2 * (Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e) +
              t * Optimization.fullDensityTrajectory k 0 0 dρ i.castSucc (tail e)))⁻¹ :=
        funext fun t ↦ by rw [fullDensityTrajectory_add_smul]
      rw [heq]
      exact hasDerivAt_inv_two_affine (hρ i.castSucc (tail e)).ne' _
    have hinv₂ : HasDerivAt
        (fun t : ℝ ↦
          (2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.succ (head e))⁻¹)
        (-(2 * Optimization.fullDensityTrajectory k 0 0 dρ i.succ (head e)) /
          (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e)) ^ 2) 0 := by
      have heq :
          (fun t : ℝ ↦
            (2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.succ (head e))⁻¹) =
          fun t : ℝ ↦
            (2 * (Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e) +
              t * Optimization.fullDensityTrajectory k 0 0 dρ i.succ (head e)))⁻¹ :=
        funext fun t ↦ by rw [fullDensityTrajectory_add_smul]
      rw [heq]
      exact hasDerivAt_inv_two_affine (hρ i.succ (head e)).ne' _
    have hsum_inv := hinv₁.fun_add hinv₂
    have hmul_prod := hm_sq.fun_mul hsum_inv
    have hprod := (hmul_prod.const_mul (k : ℝ)).const_mul (1 / 2 : ℝ)
    exact hprod.congr_deriv (by simp only [zero_smul, add_zero])
  have hsum_i (i : Fin k) :
      HasDerivAt
        (fun t : ℝ ↦ ∑ e : E,
          (1 / 2 : ℝ) * ((k : ℝ) * (((m + t • dm) i e) ^ 2 *
            ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.castSucc (tail e))⁻¹ +
              (2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.succ (head e))⁻¹))))
        (∑ e : E,
          (1 / 2 : ℝ) * ((k : ℝ) * (2 * m i e * dm i e *
              ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
                (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹) +
            (m i e) ^ 2 *
              (-(2 * Optimization.fullDensityTrajectory k 0 0 dρ i.castSucc (tail e)) /
                  (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e)) ^ 2 +
                -(2 * Optimization.fullDensityTrajectory k 0 0 dρ i.succ (head e)) /
                  (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e)) ^ 2))))
        0 := HasDerivAt.fun_sum (u := Finset.univ) fun e _ ↦ hterm i e
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hsum_i i
  have hfun_eq :
      (fun t : ℝ ↦ discreteKineticEnergy k tail head ρ₀ ρK (ρ + t • dρ) (m + t • dm)) =
      fun t : ℝ ↦ ∑ i : Fin k, ∑ e : E,
        (1 / 2 : ℝ) * ((k : ℝ) * (((m + t • dm) i e) ^ 2 *
          ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.castSucc (tail e))⁻¹ +
            (2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.succ (head e))⁻¹))) := by
    ext t
    rw [discreteKineticEnergy_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hfun_eq]
  refine hsum.congr_deriv ?_
  have hsplit :
      (∑ i : Fin k, ∑ e : E,
        (1 / 2 : ℝ) * ((k : ℝ) * (2 * m i e * dm i e *
            ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
              (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹) +
          (m i e) ^ 2 *
            (-(2 * Optimization.fullDensityTrajectory k 0 0 dρ i.castSucc (tail e)) /
                (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e)) ^ 2 +
              -(2 * Optimization.fullDensityTrajectory k 0 0 dρ i.succ (head e)) /
                (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e)) ^ 2)))) =
      (∑ i : Fin k, dotProduct (stepKineticWeight k tail head ρ₀ ρK ρ i *ᵥ m i) (dm i)) +
        (-(1 / 2 : ℝ) * ∑ i : Fin k, ∑ e : E,
          (k : ℝ) * (m i e) ^ 2 *
            (Optimization.fullDensityTrajectory k 0 0 dρ i.castSucc (tail e) /
                (2 * (Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e)) ^ 2) +
              Optimization.fullDensityTrajectory k 0 0 dρ i.succ (head e) /
                (2 * (Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e)) ^ 2))) := by
    simp only [dotProduct, Matrix.mulVec, stepKineticWeight_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hsplit, sum_kineticRhoGrad_eq]

private lemma hasDerivAt_quad_poly (A₀ A₁ A₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ A₀ + A₁ * t + A₂ * t ^ 2) A₁ 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ A₀ + A₁ * t) A₁ 0 :=
    ((hasDerivAt_const (0 : ℝ) A₀).add ((hasDerivAt_id (0 : ℝ)).const_mul A₁)).congr_deriv
      (by simp)
  have h2 : HasDerivAt (fun t : ℝ ↦ A₂ * t ^ 2) 0 0 :=
    (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul A₂).congr_deriv (by simp)
  exact (h1.add h2).congr_deriv (by simp)

private lemma hasDerivAt_rhoSubproblemObj {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (k : ℕ) (tail head : E → V) {ρ₀ ρK : V → ℝ} (β : ℝ)
    (m : Fin k → E → ℝ) (lam : Fin k → V → ℝ) {ρ : Fin (k - 1) → V → ℝ}
    (hρ : ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v)
    (dρ : Fin (k - 1) → V → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ rhoSubproblemObj k tail head ρ₀ ρK β m lam (ρ + t • dρ))
      (∑ j : Fin (k - 1), dotProduct (blockTridiagonalRhoGrad k tail head ρ₀ ρK β m lam ρ j) (dρ j))
      0 := by
  have hkin := hasDerivAt_discreteKineticEnergy_joint k tail head hρ dρ m 0
  simp only [smul_zero, add_zero, Pi.zero_apply, dotProduct_zero, Finset.sum_const_zero] at hkin
  let r₀ : Fin k → V → ℝ :=
    Optimization.blockDivergence k tail head m - Optimization.timeStepDiff k ρ₀ ρK ρ
  let L : Fin k → V → ℝ := Optimization.timeStepDiffLinear k dρ
  have hdiff_t (t : ℝ) :
      Optimization.timeStepDiff k ρ₀ ρK (ρ + t • dρ) =
        Optimization.timeStepDiff k ρ₀ ρK ρ + t • L := by
    ext i v
    simp only [Optimization.timeStepDiff_apply, Optimization.timeStepDiffLinear_apply,
      fullDensityTrajectory_add_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, L]
    ring
  let A₀ : ℝ := -(∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiff k ρ₀ ρK ρ i)) +
    (β / 2) * (∑ i : Fin k, dotProduct (r₀ i) (r₀ i))
  let A₁ : ℝ := -(∑ i : Fin k, dotProduct (lam i) (L i)) -
    β * (∑ i : Fin k, dotProduct (r₀ i) (L i))
  let A₂ : ℝ := (β / 2) * (∑ i : Fin k, dotProduct (L i) (L i))
  have htot :
      HasDerivAt (fun t : ℝ ↦ rhoSubproblemObj k tail head ρ₀ ρK β m lam (ρ + t • dρ))
        ((∑ j : Fin (k - 1), dotProduct (kineticRhoGrad k tail head m ρ j) (dρ j)) + A₁) 0 := by
    have hfun : (fun t : ℝ ↦ rhoSubproblemObj k tail head ρ₀ ρK β m lam (ρ + t • dρ)) =
        fun t : ℝ ↦ discreteKineticEnergy k tail head ρ₀ ρK (ρ + t • dρ) m +
          (A₀ + A₁ * t + A₂ * t ^ 2) := by
      ext t
      rw [rhoSubproblemObj_def, hdiff_t t]
      dsimp only [A₀, A₁, A₂, r₀]
      have hlam_t :
          (∑ i : Fin k, dotProduct (lam i) ((Optimization.timeStepDiff k ρ₀ ρK ρ + t • L) i)) =
          (∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiff k ρ₀ ρK ρ i)) +
            t * (∑ i : Fin k, dotProduct (lam i) (L i)) := by
        simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
      have hr_t :
          (∑ i : Fin k, dotProduct
            (Optimization.blockDivergence k tail head m i -
              (Optimization.timeStepDiff k ρ₀ ρK ρ + t • L) i)
            (Optimization.blockDivergence k tail head m i -
              (Optimization.timeStepDiff k ρ₀ ρK ρ + t • L) i)) =
          (∑ i : Fin k, dotProduct (r₀ i) (r₀ i)) -
            2 * t * (∑ i : Fin k, dotProduct (r₀ i) (L i)) +
            t ^ 2 * (∑ i : Fin k, dotProduct (L i) (L i)) := by
        have hstep : ∀ i : Fin k,
            dotProduct
              (Optimization.blockDivergence k tail head m i -
                (Optimization.timeStepDiff k ρ₀ ρK ρ + t • L) i)
              (Optimization.blockDivergence k tail head m i -
                (Optimization.timeStepDiff k ρ₀ ρK ρ + t • L) i) =
            dotProduct (r₀ i) (r₀ i) - 2 * t * dotProduct (r₀ i) (L i) +
              t ^ 2 * dotProduct (L i) (L i) := fun i ↦ by
          dsimp only [r₀]
          simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hlam_t, hr_t]
      ring
    rw [hfun]
    exact (hkin.add (hasDerivAt_quad_poly A₀ A₁ A₂)).congr_deriv (by simp)
  refine htot.congr_deriv ?_
  have hadj_dot (y : Fin k → V → ℝ) :
      (∑ i : Fin k, dotProduct (y i) (L i)) =
        ∑ j : Fin (k - 1), dotProduct (Optimization.timeStepDiffAdjoint k y j) (dρ j) := by
    have hc : (∑ i : Fin k, dotProduct (y i) (L i)) = ∑ i : Fin k, dotProduct (L i) (y i) :=
      Finset.sum_congr rfl fun i _ ↦ dotProduct_comm _ _
    rw [hc, Optimization.sum_dotProduct_timeStepDiffLinear]
    exact Finset.sum_congr rfl fun j _ ↦ dotProduct_comm _ _
  dsimp only [A₁]
  rw [hadj_dot lam, hadj_dot r₀]
  simp only [blockTridiagonalRhoGrad_apply, dotProduct, sub_eq_add_neg,
    Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [r₀]
  simp only [map_sub, Pi.sub_apply]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- First-order block-tridiagonal optimality equivalence (`\label{eq:update-rho}`):
for `0 < β` and an interior trajectory `ρ` with strictly positive densities, `ρ` minimizes
`rhoSubproblemObj` over positive trajectories if and only if `blockTridiagonalRhoGrad ... ρ = 0`. -/
theorem isMinOn_rhoSubproblemObj_pos_iff_blockTridiagonal {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) {β : ℝ}
    (hβ : 0 < β) (m : Fin k → E → ℝ) (lam : Fin k → V → ℝ) {ρ : Fin (k - 1) → V → ℝ}
    (hρ : ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v) :
    IsMinOn (rhoSubproblemObj k tail head ρ₀ ρK β m lam)
        {r | ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK r s v} ρ ↔
      blockTridiagonalRhoGrad k tail head ρ₀ ρK β m lam ρ = 0 := by
  let S : Set (Fin (k - 1) → V → ℝ) :=
    {r | ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK r s v}
  have hS_open : IsOpen S := by
    have heq : S = ⋂ s : Fin (k + 1), ⋂ v : V,
        {r : Fin (k - 1) → V → ℝ | 0 < Optimization.fullDensityTrajectory k ρ₀ ρK r s v} := by
      ext r; simp [S]
    rw [heq]
    refine isOpen_iInter_of_finite fun s ↦ isOpen_iInter_of_finite fun v ↦
      isOpen_lt continuous_const ?_
    simp only [Optimization.fullDensityTrajectory_def]
    split_ifs <;> fun_prop
  constructor
  · intro hmin
    have hzero_dir (dρ : Fin (k - 1) → V → ℝ) :
        ∑ j : Fin (k - 1),
          dotProduct (blockTridiagonalRhoGrad k tail head ρ₀ ρK β m lam ρ j) (dρ j) = 0 := by
      have hcont_line : Continuous (fun t : ℝ ↦ ρ + t • dρ) := by fun_prop
      have hnhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ρ + t • dρ ∈ S :=
        hcont_line.continuousAt.preimage_mem_nhds (by simpa using hS_open.mem_nhds hρ)
      have hloc : IsLocalMin
          (fun t : ℝ ↦ rhoSubproblemObj k tail head ρ₀ ρK β m lam (ρ + t • dρ)) 0 := by
        filter_upwards [hnhds] with t ht
        simpa using hmin ht
      exact hloc.hasDerivAt_eq_zero (hasDerivAt_rhoSubproblemObj k tail head β m lam hρ dρ)
    have hself := hzero_dir (blockTridiagonalRhoGrad k tail head ρ₀ ρK β m lam ρ)
    ext j v
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      Finset.sum_nonneg fun v' _ ↦ mul_self_nonneg _).1 hself j (Finset.mem_univ j)
    have hv := (Finset.sum_eq_zero_iff_of_nonneg fun v' _ ↦ mul_self_nonneg _).1
      hj v (Finset.mem_univ v)
    exact mul_self_eq_zero.1 hv
  · intro hgrad r hr
    by_cases hrr : ρ = r
    · subst hrr; exact le_rfl
    let dρ : Fin (k - 1) → V → ℝ := r - ρ
    have hsc := strictConvexOn_rhoSubproblemObj k tail head ρ₀ ρK hβ m lam
    have hd_zero :
        ∑ j : Fin (k - 1),
          dotProduct (blockTridiagonalRhoGrad k tail head ρ₀ ρK β m lam ρ j) (dρ j) = 0 := by
      simp [hgrad]
    have hderiv := hasDerivAt_rhoSubproblemObj k tail head β m lam hρ dρ
    rw [hd_zero] at hderiv
    have htend0 :=
      (hasDerivAt_iff_tendsto.mp hderiv).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simp only [sub_zero, zero_smul, add_zero, smul_eq_mul, mul_zero] at htend0
    have htend :
        Tendsto
          (fun t : ℝ ↦ -(t⁻¹ * |rhoSubproblemObj k tail head ρ₀ ρK β m lam (ρ + t • dρ) -
            rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ|))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [neg_zero] using (htend0.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht])).neg
    have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        -(t⁻¹ * |rhoSubproblemObj k tail head ρ₀ ρK β m lam (ρ + t • dρ) -
          rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ|) ≤
        rhoSubproblemObj k tail head ρ₀ ρK β m lam r -
          rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have hconv := (hsc.2 hρ hr hrr (by linarith [ht.2] : 0 < 1 - t) ht.1
        (by ring : (1 - t) + t = 1)).le
      have hcomb : (1 - t) • ρ + t • r = ρ + t • dρ := by
        ext j v
        simp only [dρ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hcomb] at hconv
      simp only [smul_eq_mul] at hconv
      have hslope :
          t⁻¹ * (rhoSubproblemObj k tail head ρ₀ ρK β m lam (ρ + t • dρ) -
            rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ) ≤
          rhoSubproblemObj k tail head ρ₀ ρK β m lam r -
            rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ := by
        rw [inv_mul_le_iff₀ ht.1]
        linarith
      have habs :
          -(t⁻¹ * |rhoSubproblemObj k tail head ρ₀ ρK β m lam (ρ + t • dρ) -
            rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ|) ≤
          t⁻¹ * (rhoSubproblemObj k tail head ρ₀ ρK β m lam (ρ + t • dρ) -
            rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ) := by
        have := neg_abs_le (rhoSubproblemObj k tail head ρ₀ ρK β m lam (ρ + t • dρ) -
          rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ)
        nlinarith [inv_pos.mpr ht.1]
      exact habs.trans hslope
    have hnonneg : (0 : ℝ) ≤ rhoSubproblemObj k tail head ρ₀ ρK β m lam r -
        rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ := by
      have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          -(t⁻¹ * |rhoSubproblemObj k tail head ρ₀ ρK β m lam (ρ + t • dρ) -
            rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ|) ≤
          rhoSubproblemObj k tail head ρ₀ ρK β m lam r -
            rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ := hle_ev
      exact le_of_tendsto htend hmem
    change rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ ≤
      rhoSubproblemObj k tail head ρ₀ ρK β m lam r
    linarith

end DensitySubproblem

end Papers.arxiv_2511_00500
