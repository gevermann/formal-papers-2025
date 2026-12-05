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

public import PaperLib.Optimization.AugmentedLagrangian.SlackFormulation
public import PaperLib.Optimization.DynamicNetworkTransport.NetworkIncidence
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2511_00500.Preliminaries

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Time Discretization and Matrix/Vector Optimization Formulation

Formalization of the discrete midpoint time discretization in Section 3
(`\label{sec:graph-trans}`, lines 214–226) and the discrete matrix/vector optimization formulation
in Section 4 (`\label{sec:optimization}`, lines 350–410, eq. `\label{eq:fd-set}`) of Anqi Dong,
Karl Henrik Johansson, and Johan Karlsson, *"Optimization of continuous-flow over traffic networks
with fundamental diagram constraints"* (`arXiv:2511.00500`):

1. **Section 3 midpoint time discretization**:
   - Midpoint edge density `midpointStepDensity` (`\bar{\rho}_{e, i}`), `[0, 1]` simplex bounds,
     and affine combination identity.
   - Discrete midpoint kinetic action `discreteMidpointAction` and extended-real guarded version
     `ennDiscreteMidpointAction` with agreement lemma
     `discreteMidpointAction_eq_ennDiscreteMidpointAction_toReal`.
   - Discrete continuity equation `IsDiscreteContinuity`, equivalence
     `isDiscreteContinuity_iff_blockDivergence` ($\mathbf{D}\mathbf{m} = \Delta\boldsymbol{\rho}$),
     and joint convexity `convexOn_discreteMidpointAction` on positive midpoint densities.
2. **Section 4 discrete matrix/vector formulation and weight matrix $W(\boldsymbol{\rho})$**:
   - Step diagonal weight matrix `stepKineticWeight` ($W_i(\boldsymbol{\rho})$) and block-diagonal
     weight matrix `fullKineticWeight` ($W(\boldsymbol{\rho}) = \mathrm{blkdiag}(W_1, \dots, W_k)$),
     Hermitian symmetry `isHermitian_fullKineticWeight`, positive semidefiniteness
     `posSemidef_fullKineticWeight`, and positive definiteness `posDef_fullKineticWeight`.
   - Discrete kinetic energy `discreteKineticEnergy` ($\mathcal{J}(\boldsymbol{\rho}, \mathbf{m})$),
     block quadratic form identity `discreteKineticEnergy_eq_fullQuadForm`, convexity in
     $\boldsymbol{\rho}$ (`convexOn_discreteKineticEnergy_rho`), and convexity in $\mathbf{m}$
     (`convexOn_discreteKineticEnergy_m`).
   - AM–HM comparison `discreteMidpointAction_le_discreteKineticEnergy` and equality condition
     `discreteMidpointAction_eq_discreteKineticEnergy_of_eq`.
3. **Section 4 admissible fundamental diagram set $\mathcal{K}_{\mathrm{FD}}(\boldsymbol{\rho})$ and
   slack equivalence**:
   - Edge step capacity `edgeStepCap`, admissible FD set `admissibleFDSet` (`\label{eq:fd-set}`),
     convexity `convex_admissibleFDSet`, closedness `isClosed_admissibleFDSet`, and joint convexity
     `jointConvex_admissibleFDPairs`.
   - Eliminated optimization predicate `IsDiscreteFDOpt`, consensus slack optimization predicate
     `IsDiscreteFDSlackOpt`, fiber bridge to `AugmentedLagrangian.isMinOn_twoSidedFeasibleSet_iff`,
     and global optimality equivalence `isDiscreteFDOpt_iff_isDiscreteFDSlackOpt`.

## Main declarations

- `Papers.«arxiv-2511.00500».midpointStepDensity`, `discreteMidpointAction`,
  `ennDiscreteMidpointAction`, `discreteMidpointAction_eq_ennDiscreteMidpointAction_toReal`,
  `IsDiscreteContinuity`, `isDiscreteContinuity_iff_blockDivergence`,
  `convexOn_discreteMidpointAction`.
- `Papers.«arxiv-2511.00500».stepKineticWeight`, `fullKineticWeight`,
  `isHermitian_fullKineticWeight`, `posSemidef_fullKineticWeight`, `posDef_fullKineticWeight`,
  `discreteKineticEnergy`, `discreteKineticEnergy_eq_fullQuadForm`,
  `convexOn_discreteKineticEnergy_rho`, `convexOn_discreteKineticEnergy_m`,
  `discreteMidpointAction_le_discreteKineticEnergy`,
  `discreteMidpointAction_eq_discreteKineticEnergy_of_eq`.
- `Papers.«arxiv-2511.00500».edgeStepCap`, `admissibleFDSet`, `mem_admissibleFDSet_iff`,
  `convex_admissibleFDSet`, `isClosed_admissibleFDSet`, `jointConvex_admissibleFDPairs`,
  `IsDiscreteFDOpt`, `IsDiscreteFDSlackOpt`, `isDiscreteFDOpt_iff_isDiscreteFDSlackOpt`.

## Source correspondence

- `main.tex`:
  - Section 3 (`\label{sec:graph-trans}`, lines 214–226): midpoint density, discrete action, and
    discrete continuity constraints.
  - Section 4 (`\label{sec:optimization}`, lines 350–410, eq. `\label{eq:fd-set}`): matrix/vector
    operators, block-diagonal kinetic weight matrix $W(\boldsymbol{\rho})$, admissible FD set
    $\mathcal{K}_{\mathrm{FD}}(\boldsymbol{\rho})$, and consensus slack reformulation.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped ENNReal

namespace Papers.arxiv_2511_00500

/-! ### Section 3: Midpoint Time Discretization -/

section MidpointDiscretization

/-- Midpoint edge density
$\bar{\rho}_{e, i} = \frac{1}{2}(\rho_{i-1}(\mathrm{tail}(e)) + \rho_i(\mathrm{head}(e)))$
at time step `i : Fin k` along directed edge `e : E`. -/
def midpointStepDensity {V E : Type*} (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (i : Fin k) (e : E) : ℝ :=
  (Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e) +
    Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e)) / 2

/-- Definitional unfolding of `midpointStepDensity`. -/
theorem midpointStepDensity_def {V E : Type*} (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) :
    midpointStepDensity k tail head ρ₀ ρK ρ = fun i e ↦
      (Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e) +
        Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e)) / 2 :=
  rfl

/-- Pointwise evaluation of `midpointStepDensity`. -/
@[simp, grind =]
theorem midpointStepDensity_apply {V E : Type*} (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (i : Fin k) (e : E) :
    midpointStepDensity k tail head ρ₀ ρK ρ i e =
      (Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e) +
        Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e)) / 2 :=
  rfl

/-- Midpoint edge densities are nonnegative whenever all trajectory slices are nonnegative. -/
theorem midpointStepDensity_nonneg_of_nonneg {V E : Type*} (k : ℕ) (tail head : E → V)
    {ρ₀ ρK : V → ℝ} {ρ : Fin (k - 1) → V → ℝ}
    (hρ : ∀ s v, 0 ≤ Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v)
    (i : Fin k) (e : E) :
    0 ≤ midpointStepDensity k tail head ρ₀ ρK ρ i e := by
  rw [midpointStepDensity_apply]
  linarith [hρ i.castSucc (tail e), hρ i.succ (head e)]

/-- Midpoint edge densities are strictly positive whenever all trajectory slices are strictly
positive. -/
theorem midpointStepDensity_pos_of_pos {V E : Type*} (k : ℕ) (tail head : E → V)
    {ρ₀ ρK : V → ℝ} {ρ : Fin (k - 1) → V → ℝ}
    (hρ : ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v)
    (i : Fin k) (e : E) :
    0 < midpointStepDensity k tail head ρ₀ ρK ρ i e := by
  rw [midpointStepDensity_apply]
  linarith [hρ i.castSucc (tail e), hρ i.succ (head e)]

/-- Midpoint edge density is nonnegative when endpoints and interior slices lie in
`Optimization.networkSimplex V`. -/
theorem midpointStepDensity_nonneg {V E : Type*} [Fintype V] (k : ℕ) (tail head : E → V)
    {ρ₀ ρK : V → ℝ} (h₀ : ρ₀ ∈ Optimization.networkSimplex V)
    (hK : ρK ∈ Optimization.networkSimplex V) {ρ : Fin (k - 1) → V → ℝ}
    (hρ : ∀ j, ρ j ∈ Optimization.networkSimplex V) (i : Fin k) (e : E) :
    0 ≤ midpointStepDensity k tail head ρ₀ ρK ρ i e := by
  rw [midpointStepDensity_apply]
  have h1 := Optimization.nonneg_of_mem_networkSimplex
    (Optimization.fullDensityTrajectory_mem_networkSimplex k h₀ hK hρ i.castSucc) (tail e)
  have h2 := Optimization.nonneg_of_mem_networkSimplex
    (Optimization.fullDensityTrajectory_mem_networkSimplex k h₀ hK hρ i.succ) (head e)
  linarith

/-- Midpoint edge density is at most `1` when endpoints and interior slices lie in
`Optimization.networkSimplex V`. -/
theorem midpointStepDensity_le_one {V E : Type*} [Fintype V] (k : ℕ) (tail head : E → V)
    {ρ₀ ρK : V → ℝ} (h₀ : ρ₀ ∈ Optimization.networkSimplex V)
    (hK : ρK ∈ Optimization.networkSimplex V) {ρ : Fin (k - 1) → V → ℝ}
    (hρ : ∀ j, ρ j ∈ Optimization.networkSimplex V) (i : Fin k) (e : E) :
    midpointStepDensity k tail head ρ₀ ρK ρ i e ≤ 1 := by
  rw [midpointStepDensity_apply]
  have h1 := Optimization.apply_le_one_of_mem_networkSimplex
    (Optimization.fullDensityTrajectory_mem_networkSimplex k h₀ hK hρ i.castSucc) (tail e)
  have h2 := Optimization.apply_le_one_of_mem_networkSimplex
    (Optimization.fullDensityTrajectory_mem_networkSimplex k h₀ hK hρ i.succ) (head e)
  linarith

/-- Midpoint edge density lies in `[0, 1]` when endpoints and interior slices lie in
`Optimization.networkSimplex V`. -/
theorem midpointStepDensity_mem_Icc {V E : Type*} [Fintype V] (k : ℕ) (tail head : E → V)
    {ρ₀ ρK : V → ℝ} (h₀ : ρ₀ ∈ Optimization.networkSimplex V)
    (hK : ρK ∈ Optimization.networkSimplex V) {ρ : Fin (k - 1) → V → ℝ}
    (hρ : ∀ j, ρ j ∈ Optimization.networkSimplex V) (i : Fin k) (e : E) :
    midpointStepDensity k tail head ρ₀ ρK ρ i e ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨midpointStepDensity_nonneg k tail head h₀ hK hρ i e,
    midpointStepDensity_le_one k tail head h₀ hK hρ i e⟩

private lemma fullDensityTrajectory_convex_combo {V : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ)
    (ρ₁ ρ₂ : Fin (k - 1) → V → ℝ) {a b : ℝ} (hab : a + b = 1) (s : Fin (k + 1)) (v : V) :
    Optimization.fullDensityTrajectory k ρ₀ ρK (a • ρ₁ + b • ρ₂) s v =
      a * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₁ s v +
        b * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₂ s v := by
  simp only [Optimization.fullDensityTrajectory_def]
  split_ifs with h0 hk
  · calc
      ρ₀ v = (a + b) * ρ₀ v := by rw [hab, one_mul]
      _ = a * ρ₀ v + b * ρ₀ v := by ring
  · calc
      ρK v = (a + b) * ρK v := by rw [hab, one_mul]
      _ = a * ρK v + b * ρK v := by ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma midpointStepDensity_convex_combo {V E : Type*} (k : ℕ) (tail head : E → V)
    (ρ₀ ρK : V → ℝ) (ρ₁ ρ₂ : Fin (k - 1) → V → ℝ) {a b : ℝ} (hab : a + b = 1)
    (i : Fin k) (e : E) :
    midpointStepDensity k tail head ρ₀ ρK (a • ρ₁ + b • ρ₂) i e =
      a * midpointStepDensity k tail head ρ₀ ρK ρ₁ i e +
        b * midpointStepDensity k tail head ρ₀ ρK ρ₂ i e := by
  simp only [midpointStepDensity_apply,
    fullDensityTrajectory_convex_combo k ρ₀ ρK ρ₁ ρ₂ hab]
  ring

/-- Discrete midpoint kinetic action
$\mathcal{J}(\rho, m) = \sum_{i=1}^k \sum_{e \in \mathcal{E}}
\frac{k \, m_i(e)^2}{2 \, \bar{\rho}_{e, i}}$. -/
def discreteMidpointAction {V E : Type*} [Fintype E] (k : ℕ) (tail head : E → V)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (m : Fin k → E → ℝ) : ℝ :=
  ∑ i : Fin k, ∑ e : E,
    (k : ℝ) * (m i e) ^ 2 / (2 * midpointStepDensity k tail head ρ₀ ρK ρ i e)

/-- Definitional unfolding of `discreteMidpointAction`. -/
theorem discreteMidpointAction_def {V E : Type*} [Fintype E] (k : ℕ) (tail head : E → V)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (m : Fin k → E → ℝ) :
    discreteMidpointAction k tail head ρ₀ ρK ρ m =
      ∑ i : Fin k, ∑ e : E,
        (k : ℝ) * (m i e) ^ 2 / (2 * midpointStepDensity k tail head ρ₀ ρK ρ i e) :=
  rfl

/-- Extended-real discrete midpoint kinetic action, guarded against zero or negative midpoint
densities. -/
def ennDiscreteMidpointAction {V E : Type*} [Fintype E] (k : ℕ) (tail head : E → V)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (m : Fin k → E → ℝ) : ℝ≥0∞ :=
  ∑ i : Fin k, ∑ e : E,
    if m i e = 0 then 0
    else if midpointStepDensity k tail head ρ₀ ρK ρ i e ≤ 0 then ⊤
    else ENNReal.ofReal
      ((k : ℝ) * (m i e) ^ 2 / (2 * midpointStepDensity k tail head ρ₀ ρK ρ i e))

/-- Definitional unfolding of `ennDiscreteMidpointAction`. -/
theorem ennDiscreteMidpointAction_def {V E : Type*} [Fintype E] (k : ℕ) (tail head : E → V)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (m : Fin k → E → ℝ) :
    ennDiscreteMidpointAction k tail head ρ₀ ρK ρ m =
      ∑ i : Fin k, ∑ e : E,
        if m i e = 0 then 0
        else if midpointStepDensity k tail head ρ₀ ρK ρ i e ≤ 0 then ⊤
        else ENNReal.ofReal
          ((k : ℝ) * (m i e) ^ 2 / (2 * midpointStepDensity k tail head ρ₀ ρK ρ i e)) :=
  rfl

/-- Nonnegativity of `discreteMidpointAction` whenever all midpoint edge densities are
nonnegative. -/
theorem discreteMidpointAction_nonneg {V E : Type*} [Fintype E] (k : ℕ) (tail head : E → V)
    {ρ₀ ρK : V → ℝ} {ρ : Fin (k - 1) → V → ℝ}
    (hρ : ∀ i e, 0 ≤ midpointStepDensity k tail head ρ₀ ρK ρ i e) (m : Fin k → E → ℝ) :
    0 ≤ discreteMidpointAction k tail head ρ₀ ρK ρ m := by
  rw [discreteMidpointAction_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun e _ ↦
    div_nonneg (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg (m i e))) (by linarith [hρ i e])

/-- Exact `ENNReal.ofReal` representation of `ennDiscreteMidpointAction` when all midpoint edge
densities are strictly positive. -/
theorem ennDiscreteMidpointAction_eq_ofReal {V E : Type*} [Fintype E] (k : ℕ)
    (tail head : E → V) {ρ₀ ρK : V → ℝ} {ρ : Fin (k - 1) → V → ℝ}
    (hρ : ∀ i e, 0 < midpointStepDensity k tail head ρ₀ ρK ρ i e) (m : Fin k → E → ℝ) :
    ennDiscreteMidpointAction k tail head ρ₀ ρK ρ m =
      ENNReal.ofReal (discreteMidpointAction k tail head ρ₀ ρK ρ m) := by
  classical
  rw [ennDiscreteMidpointAction_def, discreteMidpointAction_def]
  have hterm (i : Fin k) (e : E) :
      (if m i e = 0 then (0 : ℝ≥0∞)
        else if midpointStepDensity k tail head ρ₀ ρK ρ i e ≤ 0 then ⊤
        else ENNReal.ofReal
          ((k : ℝ) * (m i e) ^ 2 / (2 * midpointStepDensity k tail head ρ₀ ρK ρ i e))) =
      ENNReal.ofReal
        ((k : ℝ) * (m i e) ^ 2 / (2 * midpointStepDensity k tail head ρ₀ ρK ρ i e)) := by
    split_ifs with hm hle
    · simp [hm]
    · exact absurd hle (not_le.mpr (hρ i e))
    · rfl
  simp_rw [hterm]
  have hnonneg_e (i : Fin k) (e : E) :
      0 ≤ (k : ℝ) * (m i e) ^ 2 / (2 * midpointStepDensity k tail head ρ₀ ρK ρ i e) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg (m i e))) (by linarith [hρ i e])
  have hnonneg_i (i : Fin k) :
      0 ≤ ∑ e : E, (k : ℝ) * (m i e) ^ 2 / (2 * midpointStepDensity k tail head ρ₀ ρK ρ i e) :=
    Finset.sum_nonneg fun e _ ↦ hnonneg_e i e
  have hsum_e (i : Fin k) :
      (∑ e : E, ENNReal.ofReal
        ((k : ℝ) * (m i e) ^ 2 / (2 * midpointStepDensity k tail head ρ₀ ρK ρ i e))) =
      ENNReal.ofReal
        (∑ e : E, (k : ℝ) * (m i e) ^ 2 / (2 * midpointStepDensity k tail head ρ₀ ρK ρ i e)) :=
    (ENNReal.ofReal_sum_of_nonneg fun e _ ↦ hnonneg_e i e).symm
  simp_rw [hsum_e]
  exact (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnonneg_i i).symm

/-- On strictly positive midpoint edge densities, `discreteMidpointAction` equals the `.toReal`
of `ennDiscreteMidpointAction`. -/
theorem discreteMidpointAction_eq_ennDiscreteMidpointAction_toReal {V E : Type*} [Fintype E]
    (k : ℕ) (tail head : E → V) {ρ₀ ρK : V → ℝ} {ρ : Fin (k - 1) → V → ℝ}
    (hρ : ∀ i e, 0 < midpointStepDensity k tail head ρ₀ ρK ρ i e) (m : Fin k → E → ℝ) :
    discreteMidpointAction k tail head ρ₀ ρK ρ m =
      (ennDiscreteMidpointAction k tail head ρ₀ ρK ρ m).toReal := by
  rw [ennDiscreteMidpointAction_eq_ofReal k tail head hρ m,
    ENNReal.toReal_ofReal (discreteMidpointAction_nonneg k tail head (fun i e ↦ (hρ i e).le) m)]

/-- Discrete continuity equation $\rho_i - \rho_{i-1} = D^\top m_i$ for all steps
`i : Fin k`. -/
def IsDiscreteContinuity {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (m : Fin k → E → ℝ) : Prop :=
  ∀ i : Fin k,
    Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ -
      Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc =
    Optimization.networkDivergence tail head (m i)

/-- Definitional unfolding of `IsDiscreteContinuity`. -/
theorem isDiscreteContinuity_def {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (m : Fin k → E → ℝ) :
    IsDiscreteContinuity k tail head ρ₀ ρK ρ m ↔
      ∀ i : Fin k,
        Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ -
          Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc =
        Optimization.networkDivergence tail head (m i) :=
  Iff.rfl

/-- Equivalence between step-by-step discrete continuity `IsDiscreteContinuity` and the block
operator equation $\mathbf{D}\mathbf{m} = \Delta\boldsymbol{\rho}$ (`Optimization.blockDivergence`
and `Optimization.timeStepDiff`). -/
theorem isDiscreteContinuity_iff_blockDivergence {V E : Type*} [Fintype E] [DecidableEq V]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ)
    (m : Fin k → E → ℝ) :
    IsDiscreteContinuity k tail head ρ₀ ρK ρ m ↔
      Optimization.blockDivergence k tail head m = Optimization.timeStepDiff k ρ₀ ρK ρ := by
  rw [isDiscreteContinuity_def, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Optimization.blockDivergence_apply, Optimization.timeStepDiff_apply, eq_comm]

/-- Discrete continuity preserves total vertex mass across all `k + 1` time slices. -/
theorem IsDiscreteContinuity.sum_fullDensityTrajectory_eq_one {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] {k : ℕ} {tail head : E → V}
    {ρ₀ ρK : V → ℝ} (hsum₀ : ∑ v : V, ρ₀ v = 1) {ρ : Fin (k - 1) → V → ℝ}
    {m : Fin k → E → ℝ} (hcont : IsDiscreteContinuity k tail head ρ₀ ρK ρ m)
    (i : Fin (k + 1)) :
    ∑ v : V, Optimization.fullDensityTrajectory k ρ₀ ρK ρ i v = 1 :=
  Optimization.sum_fullDensityTrajectory_eq_one_of_continuity k tail head hsum₀ ρ m
    ((isDiscreteContinuity_iff_blockDivergence k tail head ρ₀ ρK ρ m).1 hcont).symm i

private lemma perspective_quad_le {x₁ x₂ y₁ y₂ a b : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x₁ + b * x₂) ^ 2 / (a * y₁ + b * y₂) ≤ a * (x₁ ^ 2 / y₁) + b * (x₂ ^ 2 / y₂) := by
  have hy_pos : 0 < a * y₁ + b * y₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact hy₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hy₁) (mul_nonneg hb hy₂.le)
  rw [← sub_nonneg]
  have hdiff :
      (a * (x₁ ^ 2 / y₁) + b * (x₂ ^ 2 / y₂)) - (a * x₁ + b * x₂) ^ 2 / (a * y₁ + b * y₂) =
        a * b * (x₁ * y₂ - x₂ * y₁) ^ 2 / (y₁ * y₂ * (a * y₁ + b * y₂)) := by
    obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
    field_simp [hy₁.ne', hy₂.ne', hy_pos.ne']
    ring
  rw [hdiff]
  positivity

/-- Joint convexity of `discreteMidpointAction` in `(ρ, m)` on the open cone where all midpoint
edge densities are strictly positive. -/
theorem convexOn_discreteMidpointAction {V E : Type*} [Fintype E] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) :
    ConvexOn ℝ
      {p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) |
        ∀ i e, 0 < midpointStepDensity k tail head ρ₀ ρK p.1 i e}
      (fun p ↦ discreteMidpointAction k tail head ρ₀ ρK p.1 p.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ρ₁, m₁⟩ h₁ ⟨ρ₂, m₂⟩ h₂ a b ha hb hab
    rw [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    intro i e
    have hcomb :
        midpointStepDensity k tail head ρ₀ ρK ((a • (ρ₁, m₁) + b • (ρ₂, m₂)).1) i e =
          a * midpointStepDensity k tail head ρ₀ ρK ρ₁ i e +
            b * midpointStepDensity k tail head ρ₀ ρK ρ₂ i e :=
      midpointStepDensity_convex_combo k tail head ρ₀ ρK ρ₁ ρ₂ hab i e
    rw [hcomb]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact h₂ i e
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (h₁ i e)) (mul_nonneg hb (h₂ i e).le)
  · rintro ⟨ρ₁, m₁⟩ h₁ ⟨ρ₂, m₂⟩ h₂ a b ha hb hab
    rw [Set.mem_ofPred_eq] at h₁ h₂
    simp only [smul_eq_mul, discreteMidpointAction_def]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hcomb_rho :
        midpointStepDensity k tail head ρ₀ ρK ((a • (ρ₁, m₁) + b • (ρ₂, m₂)).1) i e =
          a * midpointStepDensity k tail head ρ₀ ρK ρ₁ i e +
            b * midpointStepDensity k tail head ρ₀ ρK ρ₂ i e :=
      midpointStepDensity_convex_combo k tail head ρ₀ ρK ρ₁ ρ₂ hab i e
    have hcomb_m :
        (a • (ρ₁, m₁) + b • (ρ₂, m₂)).2 i e = a * m₁ i e + b * m₂ i e := rfl
    rw [hcomb_rho, hcomb_m]
    have hpersp := perspective_quad_le (x₁ := m₁ i e) (x₂ := m₂ i e)
      (mul_pos two_pos (h₁ i e)) (mul_pos two_pos (h₂ i e)) ha hb hab
    have h2 :
        a * (2 * midpointStepDensity k tail head ρ₀ ρK ρ₁ i e) +
          b * (2 * midpointStepDensity k tail head ρ₀ ρK ρ₂ i e) =
        2 * (a * midpointStepDensity k tail head ρ₀ ρK ρ₁ i e +
          b * midpointStepDensity k tail head ρ₀ ρK ρ₂ i e) := by
      ring
    rw [h2] at hpersp
    have hmul := mul_le_mul_of_nonneg_left hpersp (Nat.cast_nonneg k)
    calc
      (k : ℝ) * (a * m₁ i e + b * m₂ i e) ^ 2 /
          (2 * (a * midpointStepDensity k tail head ρ₀ ρK ρ₁ i e +
            b * midpointStepDensity k tail head ρ₀ ρK ρ₂ i e))
        = (k : ℝ) * ((a * m₁ i e + b * m₂ i e) ^ 2 /
            (2 * (a * midpointStepDensity k tail head ρ₀ ρK ρ₁ i e +
              b * midpointStepDensity k tail head ρ₀ ρK ρ₂ i e))) := by ring
      _ ≤ (k : ℝ) * (a * (m₁ i e ^ 2 / (2 * midpointStepDensity k tail head ρ₀ ρK ρ₁ i e)) +
            b * (m₂ i e ^ 2 / (2 * midpointStepDensity k tail head ρ₀ ρK ρ₂ i e))) := hmul
      _ = a * ((k : ℝ) * m₁ i e ^ 2 / (2 * midpointStepDensity k tail head ρ₀ ρK ρ₁ i e)) +
            b * ((k : ℝ) * m₂ i e ^ 2 / (2 * midpointStepDensity k tail head ρ₀ ρK ρ₂ i e)) := by
          ring

end MidpointDiscretization

/-! ### Section 4: Discrete Kinetic Weight Matrix and Quadratic Energy -/

section KineticWeightsAndEnergy

/-- Diagonal step kinetic weight matrix $W_i(\boldsymbol{\rho}) \in \mathbb{R}^{E \times E}$
with diagonal entry
$[W_i(\boldsymbol{\rho})]_{e, e} = k \left(\frac{1}{2\rho_{i-1}(\mathrm{tail}(e))} +
\frac{1}{2\rho_i(\mathrm{head}(e))}\right)$. -/
def stepKineticWeight {V E : Type*} [DecidableEq E] (k : ℕ) (tail head : E → V)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (i : Fin k) : Matrix E E ℝ :=
  Matrix.diagonal fun e ↦
    (k : ℝ) *
      ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
        (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹)

/-- Definitional unfolding of `stepKineticWeight`. -/
theorem stepKineticWeight_def {V E : Type*} [DecidableEq E] (k : ℕ) (tail head : E → V)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (i : Fin k) :
    stepKineticWeight k tail head ρ₀ ρK ρ i =
      Matrix.diagonal fun e ↦
        (k : ℝ) *
          ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
            (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹) :=
  rfl

/-- Entrywise evaluation of `stepKineticWeight`. -/
@[simp, grind =]
theorem stepKineticWeight_apply {V E : Type*} [DecidableEq E] (k : ℕ) (tail head : E → V)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (i : Fin k) (e₁ e₂ : E) :
    stepKineticWeight k tail head ρ₀ ρK ρ i e₁ e₂ =
      if e₁ = e₂ then
        (k : ℝ) *
          ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e₁))⁻¹ +
            (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e₁))⁻¹)
      else 0 :=
  rfl

/-- Diagonal entry formula for `stepKineticWeight`. -/
theorem stepKineticWeight_diag {V E : Type*} [DecidableEq E] (k : ℕ) (tail head : E → V)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (i : Fin k) (e : E) :
    stepKineticWeight k tail head ρ₀ ρK ρ i e e =
      (k : ℝ) *
        ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
          (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹) :=
  ite_eq_left rfl

/-- Full block-diagonal kinetic weight matrix
$W(\boldsymbol{\rho}) = \mathrm{blkdiag}(W_1(\boldsymbol{\rho}), \dots,
W_k(\boldsymbol{\rho})) \in \mathbb{R}^{(k \times E) \times (k \times E)}$. -/
def fullKineticWeight {V E : Type*} [DecidableEq E] (k : ℕ) (tail head : E → V)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) : Matrix (Fin k × E) (Fin k × E) ℝ :=
  Matrix.of fun a b ↦
    if a.1 = b.1 then stepKineticWeight k tail head ρ₀ ρK ρ a.1 a.2 b.2 else 0

/-- Definitional unfolding of `fullKineticWeight`. -/
theorem fullKineticWeight_def {V E : Type*} [DecidableEq E] (k : ℕ) (tail head : E → V)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) :
    fullKineticWeight k tail head ρ₀ ρK ρ =
      Matrix.of fun a b ↦
        if a.1 = b.1 then stepKineticWeight k tail head ρ₀ ρK ρ a.1 a.2 b.2 else 0 :=
  rfl

/-- Entrywise evaluation of `fullKineticWeight`. -/
@[simp, grind =]
theorem fullKineticWeight_apply {V E : Type*} [DecidableEq E] (k : ℕ) (tail head : E → V)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (a b : Fin k × E) :
    fullKineticWeight k tail head ρ₀ ρK ρ a b =
      if a.1 = b.1 then stepKineticWeight k tail head ρ₀ ρK ρ a.1 a.2 b.2 else 0 :=
  rfl

/-- `fullKineticWeight` agrees with `Matrix.blockDiagonal (stepKineticWeight ...)` up to
reindexing `Fin k × E` via `Prod.swap`. -/
theorem fullKineticWeight_eq_blockDiagonal_submatrix {V E : Type*} [DecidableEq E] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) :
    fullKineticWeight k tail head ρ₀ ρK ρ =
      (Matrix.blockDiagonal (stepKineticWeight k tail head ρ₀ ρK ρ)).submatrix
        Prod.swap Prod.swap :=
  rfl

/-- Diagonal matrix representation of `fullKineticWeight` over `Fin k × E`. -/
theorem fullKineticWeight_eq_diagonal {V E : Type*} [DecidableEq E] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) :
    fullKineticWeight k tail head ρ₀ ρK ρ =
      Matrix.diagonal (fun p : Fin k × E ↦
        (k : ℝ) *
          ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ p.1.castSucc (tail p.2))⁻¹ +
            (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ p.1.succ (head p.2))⁻¹)) := by
  ext ⟨i, e₁⟩ ⟨j, e₂⟩
  simp only [fullKineticWeight_apply, stepKineticWeight_apply, Matrix.diagonal_apply,
    Prod.mk.injEq]
  by_cases hij : i = j <;> by_cases he : e₁ = e₂ <;> simp [hij, he]

private lemma posSemidef_diagonal_real {n : Type*} [DecidableEq n] {d : n → ℝ}
    (hd : ∀ i, 0 ≤ d i) : (Matrix.diagonal d).PosSemidef := by
  refine ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ star_trivial _),
    fun x ↦ ?_⟩
  refine Finsupp.sum_nonneg fun i _ ↦ Finsupp.sum_nonneg fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, star_trivial]
    rw [show x i * d i * x i = (x i * x i) * d i by ring]
    exact mul_nonneg (mul_self_nonneg (x i)) (hd i)
  · simp [Matrix.diagonal_apply_ne _ hij]

private lemma posDef_diagonal_real {n : Type*} [DecidableEq n] {d : n → ℝ}
    (hd : ∀ i, 0 < d i) : (Matrix.diagonal d).PosDef := by
  refine ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ star_trivial _),
    fun x hx ↦ ?_⟩
  obtain ⟨i, hxi⟩ := Finsupp.ne_iff.mp hx
  have hi_mem : i ∈ x.support := Finsupp.mem_support_iff.mpr hxi
  have hterm : ∀ a ∈ x.support, ∀ b ∈ x.support,
      0 ≤ star (x a) * Matrix.diagonal d a b * x b := by
    intro a _ b _
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq, star_trivial]
      rw [show x a * d a * x a = (x a * x a) * d a by ring]
      exact mul_nonneg (mul_self_nonneg (x a)) (hd a).le
    · simp [Matrix.diagonal_apply_ne _ hab]
  have hi_pos : 0 < star (x i) * Matrix.diagonal d i i * x i := by
    simp only [Matrix.diagonal_apply_eq, star_trivial]
    rw [show x i * d i * x i = (x i * x i) * d i by ring]
    exact mul_pos (mul_self_pos.mpr hxi) (hd i)
  have hle1 : star (x i) * Matrix.diagonal d i i * x i ≤
      ∑ b ∈ x.support, star (x i) * Matrix.diagonal d i b * x b :=
    Finset.single_le_sum (hterm i hi_mem) hi_mem
  have hle2 : (∑ b ∈ x.support, star (x i) * Matrix.diagonal d i b * x b) ≤
      ∑ a ∈ x.support, ∑ b ∈ x.support, star (x a) * Matrix.diagonal d a b * x b :=
    Finset.single_le_sum (fun a ha ↦ Finset.sum_nonneg (hterm a ha)) hi_mem
  exact lt_of_lt_of_le hi_pos (hle1.trans hle2)

/-- `stepKineticWeight` is Hermitian (symmetric) for every step `i : Fin k`. -/
theorem isHermitian_stepKineticWeight {V E : Type*} [DecidableEq E] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (i : Fin k) :
    (stepKineticWeight k tail head ρ₀ ρK ρ i).IsHermitian := by
  rw [stepKineticWeight_def]
  exact Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ star_trivial _)

/-- `stepKineticWeight` is positive semidefinite whenever all trajectory densities are
nonnegative. -/
theorem posSemidef_stepKineticWeight {V E : Type*} [DecidableEq E] (k : ℕ)
    (tail head : E → V) {ρ₀ ρK : V → ℝ} {ρ : Fin (k - 1) → V → ℝ}
    (hρ : ∀ s v, 0 ≤ Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v) (i : Fin k) :
    (stepKineticWeight k tail head ρ₀ ρK ρ i).PosSemidef := by
  rw [stepKineticWeight_def]
  refine posSemidef_diagonal_real fun e ↦ ?_
  have h1 := hρ i.castSucc (tail e)
  have h2 := hρ i.succ (head e)
  positivity

/-- `stepKineticWeight` is strictly positive definite when `0 < k` and all trajectory densities
are strictly positive. -/
theorem posDef_stepKineticWeight {V E : Type*} [DecidableEq E] {k : ℕ} (hk : 0 < k)
    (tail head : E → V) {ρ₀ ρK : V → ℝ} {ρ : Fin (k - 1) → V → ℝ}
    (hρ : ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v) (i : Fin k) :
    (stepKineticWeight k tail head ρ₀ ρK ρ i).PosDef := by
  rw [stepKineticWeight_def]
  refine posDef_diagonal_real fun e ↦ ?_
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 := hρ i.castSucc (tail e)
  have h2 := hρ i.succ (head e)
  positivity

/-- `fullKineticWeight` is Hermitian (symmetric) for every trajectory. -/
theorem isHermitian_fullKineticWeight {V E : Type*} [DecidableEq E] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) :
    (fullKineticWeight k tail head ρ₀ ρK ρ).IsHermitian := by
  rw [fullKineticWeight_eq_diagonal]
  exact Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ star_trivial _)

/-- `fullKineticWeight` is positive semidefinite whenever all trajectory densities are
nonnegative. -/
theorem posSemidef_fullKineticWeight {V E : Type*} [DecidableEq E] (k : ℕ)
    (tail head : E → V) {ρ₀ ρK : V → ℝ} {ρ : Fin (k - 1) → V → ℝ}
    (hρ : ∀ s v, 0 ≤ Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v) :
    (fullKineticWeight k tail head ρ₀ ρK ρ).PosSemidef := by
  rw [fullKineticWeight_eq_diagonal]
  refine posSemidef_diagonal_real fun p ↦ ?_
  have h1 := hρ p.1.castSucc (tail p.2)
  have h2 := hρ p.1.succ (head p.2)
  positivity

/-- `fullKineticWeight` is strictly positive definite when `0 < k` and all trajectory densities
are strictly positive. -/
theorem posDef_fullKineticWeight {V E : Type*} [DecidableEq E] {k : ℕ} (hk : 0 < k)
    (tail head : E → V) {ρ₀ ρK : V → ℝ} {ρ : Fin (k - 1) → V → ℝ}
    (hρ : ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v) :
    (fullKineticWeight k tail head ρ₀ ρK ρ).PosDef := by
  rw [fullKineticWeight_eq_diagonal]
  refine posDef_diagonal_real fun p ↦ ?_
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 := hρ p.1.castSucc (tail p.2)
  have h2 := hρ p.1.succ (head p.2)
  positivity

/-- Discrete kinetic energy
$\mathcal{J}(\boldsymbol{\rho}, \mathbf{m}) = \frac{1}{2} \sum_{i=1}^k m_i^\top
W_i(\boldsymbol{\rho}) m_i$. -/
def discreteKineticEnergy {V E : Type*} [Fintype E] [DecidableEq E] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ)
    (m : Fin k → E → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin k, dotProduct (m i) (stepKineticWeight k tail head ρ₀ ρK ρ i *ᵥ m i)

/-- Definitional unfolding of `discreteKineticEnergy`. -/
theorem discreteKineticEnergy_def {V E : Type*} [Fintype E] [DecidableEq E] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ)
    (m : Fin k → E → ℝ) :
    discreteKineticEnergy k tail head ρ₀ ρK ρ m =
      (1 / 2 : ℝ) * ∑ i : Fin k,
        dotProduct (m i) (stepKineticWeight k tail head ρ₀ ρK ρ i *ᵥ m i) :=
  rfl

/-- Explicit double-sum formula for `discreteKineticEnergy`. -/
theorem discreteKineticEnergy_eq_sum {V E : Type*} [Fintype E] [DecidableEq E] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ)
    (m : Fin k → E → ℝ) :
    discreteKineticEnergy k tail head ρ₀ ρK ρ m =
      (1 / 2 : ℝ) * ∑ i : Fin k, ∑ e : E,
        (k : ℝ) * (m i e) ^ 2 *
          ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
            (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹) := by
  rw [discreteKineticEnergy_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec, stepKineticWeight_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-- Block quadratic form identity
$\mathcal{J}(\boldsymbol{\rho}, \mathbf{m}) = \frac{1}{2} \mathbf{m}^\top
W(\boldsymbol{\rho}) \mathbf{m}$ using `fullKineticWeight`. -/
theorem discreteKineticEnergy_eq_fullQuadForm {V E : Type*} [Fintype E] [DecidableEq E]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ)
    (m : Fin k → E → ℝ) :
    discreteKineticEnergy k tail head ρ₀ ρK ρ m =
      (1 / 2 : ℝ) * dotProduct (Function.uncurry m)
        (fullKineticWeight k tail head ρ₀ ρK ρ *ᵥ Function.uncurry m) := by
  rw [discreteKineticEnergy_eq_sum, fullKineticWeight_eq_diagonal]
  congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal, Function.uncurry_apply_pair,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-- Convexity of `ρ ↦ discreteKineticEnergy k tail head ρ₀ ρK ρ m` on the open cone of strictly
positive trajectories for any fixed edge momentum `m`. -/
theorem convexOn_discreteKineticEnergy_rho {V E : Type*} [Fintype E] [DecidableEq E] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) (m : Fin k → E → ℝ) :
    ConvexOn ℝ
      {ρ : Fin (k - 1) → V → ℝ |
        ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v}
      (fun ρ ↦ discreteKineticEnergy k tail head ρ₀ ρK ρ m) := by
  refine ⟨?_, ?_⟩
  · intro ρ₁ h₁ ρ₂ h₂ a b ha hb hab
    rw [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    intro s v
    rw [fullDensityTrajectory_convex_combo k ρ₀ ρK ρ₁ ρ₂ hab s v]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact h₂ s v
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (h₁ s v)) (mul_nonneg hb (h₂ s v).le)
  · intro ρ₁ h₁ ρ₂ h₂ a b ha hb hab
    rw [Set.mem_ofPred_eq] at h₁ h₂
    simp only [smul_eq_mul, discreteKineticEnergy_eq_sum]
    have hinv (y₁ y₂ : ℝ) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
        (a * y₁ + b * y₂)⁻¹ ≤ a * y₁⁻¹ + b * y₂⁻¹ := by
      have hp := perspective_quad_le (x₁ := 1) (x₂ := 1) hy₁ hy₂ ha hb hab
      simpa [hab, one_div] using hp
    have hsum :
        (∑ i : Fin k, ∑ e : E, (k : ℝ) * (m i e) ^ 2 *
          ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK (a • ρ₁ + b • ρ₂)
              i.castSucc (tail e))⁻¹ +
            (2 * Optimization.fullDensityTrajectory k ρ₀ ρK (a • ρ₁ + b • ρ₂)
              i.succ (head e))⁻¹)) ≤
        a * (∑ i : Fin k, ∑ e : E, (k : ℝ) * (m i e) ^ 2 *
          ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₁ i.castSucc (tail e))⁻¹ +
            (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₁ i.succ (head e))⁻¹)) +
        b * (∑ i : Fin k, ∑ e : E, (k : ℝ) * (m i e) ^ 2 *
          ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₂ i.castSucc (tail e))⁻¹ +
            (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₂ i.succ (head e))⁻¹)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      have h1 := hinv
        (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₁ i.castSucc (tail e))
        (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₂ i.castSucc (tail e))
        (mul_pos two_pos (h₁ i.castSucc (tail e)))
        (mul_pos two_pos (h₂ i.castSucc (tail e)))
      have h2 := hinv
        (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₁ i.succ (head e))
        (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₂ i.succ (head e))
        (mul_pos two_pos (h₁ i.succ (head e)))
        (mul_pos two_pos (h₂ i.succ (head e)))
      have hc1 :
          2 * Optimization.fullDensityTrajectory k ρ₀ ρK (a • ρ₁ + b • ρ₂)
              i.castSucc (tail e) =
            a * (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₁ i.castSucc (tail e)) +
              b * (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₂ i.castSucc (tail e)) := by
        rw [fullDensityTrajectory_convex_combo k ρ₀ ρK ρ₁ ρ₂ hab]; ring
      have hc2 :
          2 * Optimization.fullDensityTrajectory k ρ₀ ρK (a • ρ₁ + b • ρ₂)
              i.succ (head e) =
            a * (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₁ i.succ (head e)) +
              b * (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₂ i.succ (head e)) := by
        rw [fullDensityTrajectory_convex_combo k ρ₀ ρK ρ₁ ρ₂ hab]; ring
      rw [hc1, hc2]
      have hmul := mul_le_mul_of_nonneg_left (add_le_add h1 h2)
        (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg (m i e)))
      linarith
    linarith

/-- Convexity of `m ↦ discreteKineticEnergy k tail head ρ₀ ρK ρ m` on `Set.univ` for any fixed
nonnegative trajectory `ρ`. -/
theorem convexOn_discreteKineticEnergy_m {V E : Type*} [Fintype E] [DecidableEq E] (k : ℕ)
    (tail head : E → V) {ρ₀ ρK : V → ℝ} {ρ : Fin (k - 1) → V → ℝ}
    (hρ : ∀ s v, 0 ≤ Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v) :
    ConvexOn ℝ Set.univ (fun m ↦ discreteKineticEnergy k tail head ρ₀ ρK ρ m) := by
  let traj := Optimization.fullDensityTrajectory k ρ₀ ρK ρ
  refine ⟨convex_univ, fun m₁ _ m₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, discreteKineticEnergy_eq_sum]
  have hsq (x₁ x₂ : ℝ) : (a * x₁ + b * x₂) ^ 2 ≤ a * x₁ ^ 2 + b * x₂ ^ 2 := by
    rw [← sub_nonneg]
    have hdiff : a * x₁ ^ 2 + b * x₂ ^ 2 - (a * x₁ + b * x₂) ^ 2 =
        a * b * (x₁ - x₂) ^ 2 := by
      obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
      ring
    rw [hdiff]
    positivity
  have hsum :
      (∑ i : Fin k, ∑ e : E, (k : ℝ) * ((a • m₁ + b • m₂) i e) ^ 2 *
        ((2 * traj i.castSucc (tail e))⁻¹ + (2 * traj i.succ (head e))⁻¹)) ≤
      a * (∑ i : Fin k, ∑ e : E, (k : ℝ) * (m₁ i e) ^ 2 *
        ((2 * traj i.castSucc (tail e))⁻¹ + (2 * traj i.succ (head e))⁻¹)) +
      b * (∑ i : Fin k, ∑ e : E, (k : ℝ) * (m₂ i e) ^ 2 *
        ((2 * traj i.castSucc (tail e))⁻¹ + (2 * traj i.succ (head e))⁻¹)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have h1 := hρ i.castSucc (tail e)
    have h2 := hρ i.succ (head e)
    have hw :
        0 ≤ (k : ℝ) * ((2 * traj i.castSucc (tail e))⁻¹ + (2 * traj i.succ (head e))⁻¹) := by
      positivity
    have hm : (a • m₁ + b • m₂) i e = a * m₁ i e + b * m₂ i e := rfl
    rw [hm]
    have hmul := mul_le_mul_of_nonneg_left (hsq (m₁ i e) (m₂ i e)) hw
    linarith
  linarith

end KineticWeightsAndEnergy

/-! ### Section 4 (Continued): Comparison of Discrete Actions -/

section ActionComparison

/-- AM–HM comparison between `discreteMidpointAction` and `discreteKineticEnergy` on strictly
positive trajectories: $\frac{4}{a + b} \le \frac{1}{a} + \frac{1}{b}$. -/
theorem discreteMidpointAction_le_discreteKineticEnergy {V E : Type*} [Fintype E] [DecidableEq E]
    (k : ℕ) (tail head : E → V) {ρ₀ ρK : V → ℝ} {ρ : Fin (k - 1) → V → ℝ}
    (hρ : ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v)
    (m : Fin k → E → ℝ) :
    discreteMidpointAction k tail head ρ₀ ρK ρ m ≤
      discreteKineticEnergy k tail head ρ₀ ρK ρ m := by
  rw [discreteMidpointAction_def, discreteKineticEnergy_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [midpointStepDensity_apply]
  set a := Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e)
  set b := Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e)
  have ha : 0 < a := hρ i.castSucc (tail e)
  have hb : 0 < b := hρ i.succ (head e)
  have hab : 0 < a + b := add_pos ha hb
  rw [← sub_nonneg]
  have hdiff :
      (1 / 2 : ℝ) * ((k : ℝ) * (m i e) ^ 2 * ((2 * a)⁻¹ + (2 * b)⁻¹)) -
        (k : ℝ) * (m i e) ^ 2 / (2 * ((a + b) / 2)) =
      (k : ℝ) * (m i e) ^ 2 * (a - b) ^ 2 / (4 * a * b * (a + b)) := by
    field_simp [ha.ne', hb.ne', hab.ne']
    ring
  rw [hdiff]
  positivity

/-- Exact equality between `discreteMidpointAction` and `discreteKineticEnergy` when endpoint
densities match along every directed edge and time step. -/
theorem discreteMidpointAction_eq_discreteKineticEnergy_of_eq {V E : Type*} [Fintype E]
    [DecidableEq E] (k : ℕ) (tail head : E → V) {ρ₀ ρK : V → ℝ}
    {ρ : Fin (k - 1) → V → ℝ}
    (heq : ∀ (i : Fin k) e,
      Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e) =
        Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))
    (m : Fin k → E → ℝ) :
    discreteMidpointAction k tail head ρ₀ ρK ρ m =
      discreteKineticEnergy k tail head ρ₀ ρK ρ m := by
  rw [discreteMidpointAction_def, discreteKineticEnergy_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun (i : Fin k) _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [midpointStepDensity_apply, heq i e]
  set b := Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e)
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [hb]
    ring

end ActionComparison

/-! ### Section 4 (Continued): Admissible FD Set $\mathcal{K}_{\mathrm{FD}}(\boldsymbol{\rho})$
and Slack Equivalence -/

section AdmissibleFDSetAndSlack

/-- Per-edge Greenshields fundamental-diagram flux capacity
$\mathcal{Q}_e(\bar{\rho}_{e, i})$ evaluated at the midpoint edge density
`midpointStepDensity k tail head ρ₀ ρK ρ i e`. -/
def edgeStepCap {V E : Type*} (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (i : Fin k) (e : E) : ℝ :=
  greenshieldsFlux (v₀ e) (rhoHat e) (midpointStepDensity k tail head ρ₀ ρK ρ i e)

/-- Definitional unfolding of `edgeStepCap`. -/
theorem edgeStepCap_def {V E : Type*} (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (i : Fin k) (e : E) :
    edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e =
      greenshieldsFlux (v₀ e) (rhoHat e) (midpointStepDensity k tail head ρ₀ ρK ρ i e) :=
  rfl

/-- Pointwise evaluation of `edgeStepCap`. -/
@[simp, grind =]
theorem edgeStepCap_apply {V E : Type*} (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (i : Fin k) (e : E) :
    edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e =
      greenshieldsFlux (v₀ e) (rhoHat e) (midpointStepDensity k tail head ρ₀ ρK ρ i e) :=
  rfl

/-- Nonnegativity of `edgeStepCap` when `0 < v₀ e`, `0 < rhoHat e`, and the midpoint edge
density lies in `[0, rhoHat e]`. -/
theorem edgeStepCap_nonneg {V E : Type*} (k : ℕ) (tail head : E → V) {v₀ rhoHat : E → ℝ}
    (hv₀ : ∀ e, 0 < v₀ e) (hrhoHat : ∀ e, 0 < rhoHat e) {ρ₀ ρK : V → ℝ}
    {ρ : Fin (k - 1) → V → ℝ} (i : Fin k) (e : E)
    (h0 : 0 ≤ midpointStepDensity k tail head ρ₀ ρK ρ i e)
    (h1 : midpointStepDensity k tail head ρ₀ ρK ρ i e ≤ rhoHat e) :
    0 ≤ edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e := by
  rw [edgeStepCap_apply, greenshieldsFlux_nonneg_iff (hv₀ e) (hrhoHat e)]
  exact ⟨h0, h1⟩

/-- Peak capacity bound `edgeStepCap ... i e ≤ v₀ e * rhoHat e / 4` when `0 ≤ v₀ e` and
`0 < rhoHat e`. -/
theorem edgeStepCap_le_max {V E : Type*} (k : ℕ) (tail head : E → V) {v₀ rhoHat : E → ℝ}
    (hv₀ : ∀ e, 0 ≤ v₀ e) (hrhoHat : ∀ e, 0 < rhoHat e) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (i : Fin k) (e : E) :
    edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e ≤ v₀ e * rhoHat e / 4 := by
  rw [edgeStepCap_apply]
  exact greenshieldsFlux_le_max (hv₀ e) (hrhoHat e) _

/-- Admissible fundamental-diagram slack set
$\mathcal{K}_{\mathrm{FD}}(\boldsymbol{\rho}) =
\{\mathbf{q} \mid 0 \le q_i(e) \le \mathcal{Q}_e(\bar{\rho}_{e, i}) \ \forall i, e\}$. -/
def admissibleFDSet {V E : Type*} (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) : Set (Fin k → E → ℝ) :=
  {q | ∀ i e, 0 ≤ q i e ∧ q i e ≤ edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e}

/-- Definitional unfolding of `admissibleFDSet`. -/
theorem admissibleFDSet_def {V E : Type*} (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) :
    admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ =
      {q | ∀ i e, 0 ≤ q i e ∧ q i e ≤ edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e} :=
  rfl

/-- Membership characterization for `admissibleFDSet`. -/
@[simp, grind =]
theorem mem_admissibleFDSet_iff {V E : Type*} (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (q : Fin k → E → ℝ) :
    q ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ ↔
      ∀ i e, 0 ≤ q i e ∧ q i e ≤ edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e :=
  Iff.rfl

/-- `admissibleFDSet` as the coordinatewise closed box `Set.Icc 0 (edgeStepCap ...)`. -/
theorem admissibleFDSet_eq_Icc {V E : Type*} (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) :
    admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ =
      Set.Icc (0 : Fin k → E → ℝ) (edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ) := by
  ext q
  simp only [mem_admissibleFDSet_iff, Set.mem_Icc, Pi.le_def, Pi.zero_apply]
  exact ⟨fun h ↦ ⟨fun i e ↦ (h i e).1, fun i e ↦ (h i e).2⟩,
    fun ⟨h1, h2⟩ i e ↦ ⟨h1 i e, h2 i e⟩⟩

/-- For each fixed `ρ`, `admissibleFDSet` is convex over `ℝ`. -/
theorem convex_admissibleFDSet {V E : Type*} (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) :
    Convex ℝ (admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ) := by
  rw [admissibleFDSet_eq_Icc]
  exact convex_Icc _ _

/-- For each fixed `ρ`, `admissibleFDSet` is closed in `Fin k → E → ℝ`. -/
theorem isClosed_admissibleFDSet {V E : Type*} (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) :
    IsClosed (admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ) := by
  rw [admissibleFDSet_eq_Icc]
  exact isClosed_Icc

/-- Joint convexity of `{(ρ, q) | q ∈ admissibleFDSet ... ρ}` when `0 ≤ v₀ e` and `0 < rhoHat e`
for all `e : E`, following from concavity of `greenshieldsFlux`. -/
theorem jointConvex_admissibleFDPairs {V E : Type*} (k : ℕ) (tail head : E → V)
    {v₀ rhoHat : E → ℝ} (hv₀ : ∀ e, 0 ≤ v₀ e) (hrhoHat : ∀ e, 0 < rhoHat e)
    (ρ₀ ρK : V → ℝ) :
    Convex ℝ
      {p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) |
        p.2 ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK p.1} := by
  rintro ⟨ρ₁, q₁⟩ h₁ ⟨ρ₂, q₂⟩ h₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, mem_admissibleFDSet_iff] at h₁ h₂ ⊢
  intro i e
  have hcomb_q : (a • (ρ₁, q₁) + b • (ρ₂, q₂)).2 i e = a * q₁ i e + b * q₂ i e := rfl
  have hcomb_rho :
      midpointStepDensity k tail head ρ₀ ρK ((a • (ρ₁, q₁) + b • (ρ₂, q₂)).1) i e =
        a * midpointStepDensity k tail head ρ₀ ρK ρ₁ i e +
          b * midpointStepDensity k tail head ρ₀ ρK ρ₂ i e :=
    midpointStepDensity_convex_combo k tail head ρ₀ ρK ρ₁ ρ₂ hab i e
  refine ⟨add_nonneg (mul_nonneg ha (h₁ i e).1) (mul_nonneg hb (h₂ i e).1), ?_⟩
  rw [hcomb_q, edgeStepCap_apply, hcomb_rho]
  calc
    a * q₁ i e + b * q₂ i e
      ≤ a * edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ₁ i e +
          b * edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ₂ i e :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁ i e).2 ha)
          (mul_le_mul_of_nonneg_left (h₂ i e).2 hb)
    _ ≤ greenshieldsFlux (v₀ e) (rhoHat e)
          (a * midpointStepDensity k tail head ρ₀ ρK ρ₁ i e +
            b * midpointStepDensity k tail head ρ₀ ρK ρ₂ i e) := by
        simpa [edgeStepCap_apply, smul_eq_mul] using
          (concaveOn_greenshieldsFlux (hv₀ e) (hrhoHat e)).2 (Set.mem_univ _)
            (Set.mem_univ _) ha hb hab

/-- Feasible set for the eliminated discrete FD-constrained optimal transport program:
`(ρ, m)` satisfying $\mathbf{D}\mathbf{m} = \Delta\boldsymbol{\rho}$ and
$\mathbf{m} \in \mathcal{K}_{\mathrm{FD}}(\boldsymbol{\rho})$. -/
def discreteFDFeasibleSet {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ) :
    Set ((Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ)) :=
  {p | Optimization.blockDivergence k tail head p.2 = Optimization.timeStepDiff k ρ₀ ρK p.1 ∧
    p.2 ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK p.1}

/-- Definitional unfolding of `discreteFDFeasibleSet`. -/
theorem discreteFDFeasibleSet_def {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ) :
    discreteFDFeasibleSet k tail head v₀ rhoHat ρ₀ ρK =
      {p | Optimization.blockDivergence k tail head p.2 = Optimization.timeStepDiff k ρ₀ ρK p.1 ∧
        p.2 ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK p.1} :=
  rfl

/-- Membership characterization for `discreteFDFeasibleSet`. -/
@[simp, grind =]
theorem mem_discreteFDFeasibleSet_iff {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ)
    (p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ)) :
    p ∈ discreteFDFeasibleSet k tail head v₀ rhoHat ρ₀ ρK ↔
      Optimization.blockDivergence k tail head p.2 = Optimization.timeStepDiff k ρ₀ ρK p.1 ∧
        p.2 ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK p.1 :=
  Iff.rfl

/-- Feasible set for the consensus slack discrete FD-constrained optimal transport program:
`(ρ, m, q)` satisfying $\mathbf{D}\mathbf{m} - \Delta\boldsymbol{\rho} = 0$,
$\mathbf{m} - \mathbf{q} = 0$, and $\mathbf{q} \in \mathcal{K}_{\mathrm{FD}}(\boldsymbol{\rho})$. -/
def discreteFDSlackFeasibleSet {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ) :
    Set ((Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) × (Fin k → E → ℝ)) :=
  {p | Optimization.blockDivergence k tail head p.2.1 -
      Optimization.timeStepDiff k ρ₀ ρK p.1 = 0 ∧
    p.2.1 - p.2.2 = 0 ∧
    p.2.2 ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK p.1}

/-- Definitional unfolding of `discreteFDSlackFeasibleSet`. -/
theorem discreteFDSlackFeasibleSet_def {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ) :
    discreteFDSlackFeasibleSet k tail head v₀ rhoHat ρ₀ ρK =
      {p | Optimization.blockDivergence k tail head p.2.1 -
          Optimization.timeStepDiff k ρ₀ ρK p.1 = 0 ∧
        p.2.1 - p.2.2 = 0 ∧
        p.2.2 ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK p.1} :=
  rfl

/-- Membership characterization for `discreteFDSlackFeasibleSet`. -/
@[simp, grind =]
theorem mem_discreteFDSlackFeasibleSet_iff {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ)
    (p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) × (Fin k → E → ℝ)) :
    p ∈ discreteFDSlackFeasibleSet k tail head v₀ rhoHat ρ₀ ρK ↔
      Optimization.blockDivergence k tail head p.2.1 -
          Optimization.timeStepDiff k ρ₀ ρK p.1 = 0 ∧
        p.2.1 - p.2.2 = 0 ∧
        p.2.2 ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK p.1 :=
  Iff.rfl

/-- Characterization of membership in `discreteFDSlackFeasibleSet` in terms of `m = q` and
membership of `(ρ, m)` in `discreteFDFeasibleSet`. -/
theorem mem_discreteFDSlackFeasibleSet_iff_mem_discreteFDFeasibleSet {V E : Type*} [Fintype E]
    [DecidableEq V] (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (m q : Fin k → E → ℝ) :
    (ρ, m, q) ∈ discreteFDSlackFeasibleSet k tail head v₀ rhoHat ρ₀ ρK ↔
      m = q ∧ (ρ, m) ∈ discreteFDFeasibleSet k tail head v₀ rhoHat ρ₀ ρK := by
  simp only [mem_discreteFDSlackFeasibleSet_iff, mem_discreteFDFeasibleSet_iff, sub_eq_zero]
  constructor
  · rintro ⟨hcont, rfl, hfd⟩
    exact ⟨rfl, hcont, hfd⟩
  · rintro ⟨rfl, hcont, hfd⟩
    exact ⟨hcont, rfl, hfd⟩

/-- Projection of `discreteFDSlackFeasibleSet` onto `(ρ, m)` equals `discreteFDFeasibleSet`. -/
theorem image_discreteFDSlackFeasibleSet_eq {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ) :
    (fun p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) × (Fin k → E → ℝ) ↦ (p.1, p.2.1)) ''
        discreteFDSlackFeasibleSet k tail head v₀ rhoHat ρ₀ ρK =
      discreteFDFeasibleSet k tail head v₀ rhoHat ρ₀ ρK := by
  ext ⟨ρ, m⟩
  simp only [Set.mem_image, Prod.exists]
  constructor
  · rintro ⟨ρ', m', q, hmem, hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ((mem_discreteFDSlackFeasibleSet_iff_mem_discreteFDFeasibleSet
      k tail head v₀ rhoHat ρ₀ ρK ρ' m' q).1 hmem).2
  · intro hmem
    exact ⟨ρ, m, m, (mem_discreteFDSlackFeasibleSet_iff_mem_discreteFDFeasibleSet
      k tail head v₀ rhoHat ρ₀ ρK ρ m m).2 ⟨rfl, hmem⟩, rfl⟩

/-- Convexity of `discreteFDFeasibleSet` when `0 ≤ v₀ e` and `0 < rhoHat e` for all `e`. -/
theorem convex_discreteFDFeasibleSet {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) {v₀ rhoHat : E → ℝ} (hv₀ : ∀ e, 0 ≤ v₀ e)
    (hrhoHat : ∀ e, 0 < rhoHat e) (ρ₀ ρK : V → ℝ) :
    Convex ℝ (discreteFDFeasibleSet k tail head v₀ rhoHat ρ₀ ρK) := by
  rintro ⟨ρ₁, m₁⟩ h₁ ⟨ρ₂, m₂⟩ h₂ a b ha hb hab
  rw [discreteFDFeasibleSet_def, Set.mem_ofPred_eq] at h₁ h₂ ⊢
  refine ⟨?_, ?_⟩
  · have hlin :
        Optimization.blockDivergence k tail head (a • m₁ + b • m₂) =
          a • Optimization.blockDivergence k tail head m₁ +
            b • Optimization.blockDivergence k tail head m₂ := by
      rw [map_add, map_smul, map_smul]
    have haff :
        Optimization.timeStepDiff k ρ₀ ρK (a • ρ₁ + b • ρ₂) =
          a • Optimization.timeStepDiff k ρ₀ ρK ρ₁ +
            b • Optimization.timeStepDiff k ρ₀ ρK ρ₂ := by
      ext i v
      simp only [Optimization.timeStepDiff_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [fullDensityTrajectory_convex_combo k ρ₀ ρK ρ₁ ρ₂ hab,
        fullDensityTrajectory_convex_combo k ρ₀ ρK ρ₁ ρ₂ hab]
      ring
    change Optimization.blockDivergence k tail head (a • m₁ + b • m₂) =
      Optimization.timeStepDiff k ρ₀ ρK (a • ρ₁ + b • ρ₂)
    rw [hlin, haff, h₁.1, h₂.1]
  · exact jointConvex_admissibleFDPairs k tail head hv₀ hrhoHat ρ₀ ρK h₁.2 h₂.2 ha hb hab

/-- Global optimality predicate for the eliminated discrete FD-constrained optimization problem
(minimizing `discreteKineticEnergy` over `discreteFDFeasibleSet`). -/
def IsDiscreteFDOpt {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (k : ℕ)
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (m : Fin k → E → ℝ) : Prop :=
  (ρ, m) ∈ discreteFDFeasibleSet k tail head v₀ rhoHat ρ₀ ρK ∧
    IsMinOn (fun p ↦ discreteKineticEnergy k tail head ρ₀ ρK p.1 p.2)
      (discreteFDFeasibleSet k tail head v₀ rhoHat ρ₀ ρK) (ρ, m)

/-- Definitional unfolding of `IsDiscreteFDOpt`. -/
theorem isDiscreteFDOpt_def {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (k : ℕ)
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (m : Fin k → E → ℝ) :
    IsDiscreteFDOpt k tail head v₀ rhoHat ρ₀ ρK ρ m ↔
      (ρ, m) ∈ discreteFDFeasibleSet k tail head v₀ rhoHat ρ₀ ρK ∧
        IsMinOn (fun p ↦ discreteKineticEnergy k tail head ρ₀ ρK p.1 p.2)
          (discreteFDFeasibleSet k tail head v₀ rhoHat ρ₀ ρK) (ρ, m) :=
  Iff.rfl

/-- Global optimality predicate for the consensus slack discrete FD-constrained optimization
problem (minimizing `discreteKineticEnergy` over `discreteFDSlackFeasibleSet`). -/
def IsDiscreteFDSlackOpt {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (k : ℕ)
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (m q : Fin k → E → ℝ) : Prop :=
  (ρ, m, q) ∈ discreteFDSlackFeasibleSet k tail head v₀ rhoHat ρ₀ ρK ∧
    IsMinOn (fun p ↦ discreteKineticEnergy k tail head ρ₀ ρK p.1 p.2.1)
      (discreteFDSlackFeasibleSet k tail head v₀ rhoHat ρ₀ ρK) (ρ, m, q)

/-- Definitional unfolding of `IsDiscreteFDSlackOpt`. -/
theorem isDiscreteFDSlackOpt_def {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (m q : Fin k → E → ℝ) :
    IsDiscreteFDSlackOpt k tail head v₀ rhoHat ρ₀ ρK ρ m q ↔
      (ρ, m, q) ∈ discreteFDSlackFeasibleSet k tail head v₀ rhoHat ρ₀ ρK ∧
        IsMinOn (fun p ↦ discreteKineticEnergy k tail head ρ₀ ρK p.1 p.2.1)
          (discreteFDSlackFeasibleSet k tail head v₀ rhoHat ρ₀ ρK) (ρ, m, q) :=
  Iff.rfl

/-- Bridge to `AugmentedLagrangian.isMinOn_twoSidedFeasibleSet_iff` on each fixed-density fiber
`ρ`: minimizing `discreteKineticEnergy ... ρ` over `{m' | (ρ, m') ∈ discreteFDFeasibleSet ...}`
is equivalent to minimizing over `AugmentedLagrangian.slackFeasibleSet`. -/
theorem isMinOn_discreteFD_fiber_iff_slackFeasibleSet {V E : Type*} [Fintype E]
    [DecidableEq V] [DecidableEq E] (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (m : Fin k → E → ℝ) :
    let c : (Fin k × E → ℝ) → ((Fin k × V) ⊕ (Fin k × E) → ℝ) :=
      fun u ↦ Sum.elim
        (fun iv ↦ Optimization.blockDivergence k tail head (Function.curry u) iv.1 iv.2 -
          Optimization.timeStepDiff k ρ₀ ρK ρ iv.1 iv.2)
        u
    let uMax : Fin k × E → ℝ := Function.uncurry (edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ)
    IsMinOn (fun m' ↦ discreteKineticEnergy k tail head ρ₀ ρK ρ m')
        {m' | (ρ, m') ∈ discreteFDFeasibleSet k tail head v₀ rhoHat ρ₀ ρK} m ↔
      IsMinOn
        (fun p : (Fin k × E → ℝ) × ((Fin k × V) ⊕ (Fin k × E) → ℝ) ↦
          discreteKineticEnergy k tail head ρ₀ ρK ρ (Function.curry p.1))
        (AugmentedLagrangian.slackFeasibleSet c 0 uMax (Sum.elim 0 0) (Sum.elim 0 uMax))
        (Function.uncurry m, c (Function.uncurry m)) := by
  intro c uMax
  have hmem (u : Fin k × E → ℝ) :
      u ∈ AugmentedLagrangian.twoSidedFeasibleSet c 0 uMax
          (Sum.elim 0 0) (Sum.elim 0 uMax) ↔
        (ρ, Function.curry u) ∈ discreteFDFeasibleSet k tail head v₀ rhoHat ρ₀ ρK := by
    rw [AugmentedLagrangian.mem_twoSidedFeasibleSet_iff, mem_discreteFDFeasibleSet_iff,
      mem_admissibleFDSet_iff]
    simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      Prod.forall, Function.curry_apply, Function.uncurry_apply_pair, uMax, c]
    constructor
    · rintro ⟨⟨hu0, huMax⟩, ⟨hcont0, _⟩, ⟨hcont1, _⟩⟩
      refine ⟨?_, fun i e ↦ ⟨hu0 i e, huMax i e⟩⟩
      ext i v
      exact sub_eq_zero.mp (le_antisymm (hcont1 i v) (hcont0 i v))
    · rintro ⟨hcont, hfd⟩
      refine ⟨⟨fun i e ↦ (hfd i e).1, fun i e ↦ (hfd i e).2⟩,
        ⟨fun i v ↦ ?_, fun i e ↦ (hfd i e).1⟩,
        ⟨fun i v ↦ ?_, fun i e ↦ (hfd i e).2⟩⟩
      · rw [hcont, sub_self]
      · rw [hcont, sub_self]
  have hfib :
      IsMinOn (fun m' ↦ discreteKineticEnergy k tail head ρ₀ ρK ρ m')
          {m' | (ρ, m') ∈ discreteFDFeasibleSet k tail head v₀ rhoHat ρ₀ ρK} m ↔
        IsMinOn (fun u ↦ discreteKineticEnergy k tail head ρ₀ ρK ρ (Function.curry u))
          (AugmentedLagrangian.twoSidedFeasibleSet c 0 uMax (Sum.elim 0 0) (Sum.elim 0 uMax))
          (Function.uncurry m) := by
    constructor
    · intro hmin u hu
      exact hmin ((hmem u).1 hu)
    · intro hmin m' hm'
      have hu : Function.uncurry m' ∈
          AugmentedLagrangian.twoSidedFeasibleSet c 0 uMax (Sum.elim 0 0) (Sum.elim 0 uMax) :=
        (hmem (Function.uncurry m')).2 (by simpa using hm')
      simpa using hmin hu
  exact hfib.trans (AugmentedLagrangian.isMinOn_twoSidedFeasibleSet_iff
    (fun u ↦ discreteKineticEnergy k tail head ρ₀ ρK ρ (Function.curry u))
    c 0 uMax (Sum.elim 0 0) (Sum.elim 0 uMax) (u := Function.uncurry m))

/-- Global optimality equivalence between the eliminated formulation `IsDiscreteFDOpt` and the
consensus slack formulation `IsDiscreteFDSlackOpt`. -/
theorem isDiscreteFDOpt_iff_isDiscreteFDSlackOpt {V E : Type*} [Fintype E]
    [DecidableEq V] [DecidableEq E] (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (m : Fin k → E → ℝ) :
    IsDiscreteFDOpt k tail head v₀ rhoHat ρ₀ ρK ρ m ↔
      IsDiscreteFDSlackOpt k tail head v₀ rhoHat ρ₀ ρK ρ m m := by
  rw [isDiscreteFDOpt_def, isDiscreteFDSlackOpt_def]
  have hmem_self :
      (ρ, m, m) ∈ discreteFDSlackFeasibleSet k tail head v₀ rhoHat ρ₀ ρK ↔
        (ρ, m) ∈ discreteFDFeasibleSet k tail head v₀ rhoHat ρ₀ ρK := by
    rw [mem_discreteFDSlackFeasibleSet_iff_mem_discreteFDFeasibleSet]
    exact and_iff_right rfl
  rw [hmem_self]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hmin ⟨ρ', m', q'⟩ hmem'
    exact hmin ((mem_discreteFDSlackFeasibleSet_iff_mem_discreteFDFeasibleSet
      k tail head v₀ rhoHat ρ₀ ρK ρ' m' q').1 hmem').2
  · intro hmin ⟨ρ', m'⟩ hmem'
    exact hmin (a := (ρ', m', m'))
      ((mem_discreteFDSlackFeasibleSet_iff_mem_discreteFDFeasibleSet
        k tail head v₀ rhoHat ρ₀ ρK ρ' m' m').2 ⟨rfl, hmem'⟩)

/-- Existential slack-variable equivalence: `(ρ, m)` solves `IsDiscreteFDOpt` if and only if
there exists a consensus variable `q` such that `(ρ, m, q)` solves `IsDiscreteFDSlackOpt`. -/
theorem isDiscreteFDOpt_iff_exists_isDiscreteFDSlackOpt {V E : Type*} [Fintype E]
    [DecidableEq V] [DecidableEq E] (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ)
    (ρ₀ ρK : V → ℝ) (ρ : Fin (k - 1) → V → ℝ) (m : Fin k → E → ℝ) :
    IsDiscreteFDOpt k tail head v₀ rhoHat ρ₀ ρK ρ m ↔
      ∃ q, IsDiscreteFDSlackOpt k tail head v₀ rhoHat ρ₀ ρK ρ m q := by
  constructor
  · intro h
    exact ⟨m, (isDiscreteFDOpt_iff_isDiscreteFDSlackOpt
      k tail head v₀ rhoHat ρ₀ ρK ρ m).1 h⟩
  · rintro ⟨q, hq⟩
    have hmq : m = q :=
      ((mem_discreteFDSlackFeasibleSet_iff_mem_discreteFDFeasibleSet
        k tail head v₀ rhoHat ρ₀ ρK ρ m q).1 hq.1).1
    subst hmq
    exact (isDiscreteFDOpt_iff_isDiscreteFDSlackOpt
      k tail head v₀ rhoHat ρ₀ ρK ρ m).2 hq

end AdmissibleFDSetAndSlack

/-! ### Non-Vacuity Witness on Bidirectional 3-Vertex Path Graph -/

section NonVacuity

/-- Joint non-vacuity witness on the connected 3-vertex bidirectional path graph (`k = 2`),
exhibiting a strictly positive probability trajectory and edge momentum satisfying discrete
continuity, positive definiteness of `fullKineticWeight`, and membership in both
`discreteFDFeasibleSet` and `discreteFDSlackFeasibleSet`. -/
theorem path3_discreteFD_nonvacuity :
    let ρ₀ : Fin 3 → ℝ := fun v ↦ match v with | 0 => 2 / 5 | 1 => 2 / 5 | 2 => 1 / 5
    let ρMid : Fin 1 → Fin 3 → ℝ :=
      fun _ v ↦ match v with | 0 => 1 / 5 | 1 => 3 / 5 | 2 => 1 / 5
    let ρK : Fin 3 → ℝ := fun v ↦ match v with | 0 => 1 / 5 | 1 => 2 / 5 | 2 => 2 / 5
    let m : Fin 2 → Fin 4 → ℝ :=
      fun i e ↦ match i, e with | 0, 0 => 1 / 5 | 1, 1 => 1 / 5 | _, _ => 0
    let v₀ : Fin 4 → ℝ := fun _ ↦ 2
    let rhoHat : Fin 4 → ℝ := fun _ ↦ 1
    (∀ s v, 0 < Optimization.fullDensityTrajectory 2 ρ₀ ρK ρMid s v) ∧
      IsDiscreteContinuity 2 Optimization.path3Tail Optimization.path3Head ρ₀ ρK ρMid m ∧
      (fullKineticWeight 2 Optimization.path3Tail Optimization.path3Head ρ₀ ρK ρMid).PosDef ∧
      (ρMid, m) ∈
        discreteFDFeasibleSet 2 Optimization.path3Tail Optimization.path3Head v₀ rhoHat ρ₀ ρK ∧
      (ρMid, m, m) ∈
        discreteFDSlackFeasibleSet 2 Optimization.path3Tail Optimization.path3Head
          v₀ rhoHat ρ₀ ρK := by
  intro ρ₀ ρMid ρK m v₀ rhoHat
  have hpos : ∀ (s : Fin 3) (v : Fin 3),
      0 < Optimization.fullDensityTrajectory 2 ρ₀ ρK ρMid s v := by
    intro s v
    fin_cases s <;> fin_cases v <;>
      norm_num [Optimization.fullDensityTrajectory_def, ρ₀, ρMid, ρK]
  have hcont :
      IsDiscreteContinuity 2 Optimization.path3Tail Optimization.path3Head ρ₀ ρK ρMid m := by
    rw [isDiscreteContinuity_def]
    intro i
    ext v
    have hi0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have hi1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    have hv0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have hv1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have hv2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    fin_cases i <;> fin_cases v <;> simp only [Pi.sub_apply, hi0, hi1, hv0, hv1, hv2] <;> first
      | (rw [(Optimization.networkDivergence_path3_apply _).1]
         norm_num [Optimization.fullDensityTrajectory_def, ρ₀, ρMid, ρK, m])
      | (rw [(Optimization.networkDivergence_path3_apply _).2.1]
         norm_num [Optimization.fullDensityTrajectory_def, ρ₀, ρMid, ρK, m])
      | (rw [(Optimization.networkDivergence_path3_apply _).2.2]
         norm_num [Optimization.fullDensityTrajectory_def, ρ₀, ρMid, ρK, m])
  have hpd :
      (fullKineticWeight 2 Optimization.path3Tail Optimization.path3Head ρ₀ ρK ρMid).PosDef :=
    posDef_fullKineticWeight (by decide : 0 < 2) Optimization.path3Tail Optimization.path3Head hpos
  have hfd : (ρMid, m) ∈
      discreteFDFeasibleSet 2 Optimization.path3Tail Optimization.path3Head v₀ rhoHat ρ₀ ρK := by
    rw [mem_discreteFDFeasibleSet_iff, mem_admissibleFDSet_iff]
    refine ⟨((isDiscreteContinuity_iff_blockDivergence 2 Optimization.path3Tail
      Optimization.path3Head ρ₀ ρK ρMid m).1 hcont), ?_⟩
    intro i e
    rw [edgeStepCap_apply, greenshieldsFlux_def, midpointStepDensity_apply]
    have hi0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have hi1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    fin_cases i <;> fin_cases e <;> simp only [hi0, hi1] <;>
      norm_num [v₀, rhoHat, Optimization.fullDensityTrajectory_def, Optimization.path3Tail_apply,
        Optimization.path3Head_apply, ρ₀, ρMid, ρK, m]
  have hslack : (ρMid, m, m) ∈
      discreteFDSlackFeasibleSet 2 Optimization.path3Tail Optimization.path3Head
        v₀ rhoHat ρ₀ ρK :=
    (mem_discreteFDSlackFeasibleSet_iff_mem_discreteFDFeasibleSet 2 Optimization.path3Tail
      Optimization.path3Head v₀ rhoHat ρ₀ ρK ρMid m m).2 ⟨rfl, hfd⟩
  exact ⟨hpos, hcont, hpd, hfd, hslack⟩

end NonVacuity

end Papers.arxiv_2511_00500
