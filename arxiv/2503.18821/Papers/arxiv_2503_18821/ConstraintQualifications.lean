module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chenyi Li, Shengyang Xu, Chumin Sun, Li Zhou,
and Zaiwen Wen, "Formalization of Optimality Conditions for Smooth Constrained Optimization
Problems", arXiv:2503.18821 (v1), https://arxiv.org/abs/2503.18821. Original paper copyright (c)
2025 Chenyi Li, Shengyang Xu, Chumin Sun, Li Zhou, and Zaiwen Wen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2503.18821/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2503_18821.Problem

import PaperLib.Optimization.NonlinearProgramming.MFCQ
import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Constraint Qualifications: LICQ and Linear Constraint Qualification

This module formalizes Section 4 of Chenyi Li, Shengyang Xu, Chumin Sun, Li Zhou, and Zaiwen Wen,
*"Formalization of Optimality Conditions for Smooth Constrained Optimization Problems"*
(`arXiv:2503.18821v1`):

1. **Active set and linearized feasible directions**: the active constraint index set
   `ConstrainedOptimizationProblem.activeSet` ($\mathcal{A}(x) = \mathcal{E} \cup
   \{i \in \mathcal{I} \mid c_i(x) = 0\}$), set-algebra characterizations of active and inactive
   indices, the linearized feasible direction cone
   `ConstrainedOptimizationProblem.linearizedFeasibleDirections`, and its identification with
   `NonlinearProgram.linearizedFeasibleCone`.
2. **Linear Independence Constraint Qualification (LICQ)**: `ConstrainedOptimizationProblem.licq`,
   its equivalence with `NonlinearProgram.HasLICQ`, inclusion of `posTangentConeAt p.feasSet x` in
   `p.linearizedFeasibleDirections x` for differentiable constraints, reverse inclusion and
   equality under $C^1$ constraints and LICQ on complete real inner product spaces, the Euclidean
   active Jacobian matrix `ConstrainedOptimizationProblem.activeJacobianMatrix` together with its
   full-row-rank, active-cardinality, nullspace-basis matrix, and stacked-system bijectivity
   properties, and emptiness of strict descent linearized directions at a local minimizer.
3. **Linear Constraint Qualification (`linearCQ`)**: inner-product affine functions `isLinearFun`
   and their calculus rules, `ConstrainedOptimizationProblem.linearCQ`, local persistence of strict
   positivity of continuous inactive inequality constraints along rays, equality
   `p.linearizedFeasibleDirections x = posTangentConeAt p.feasSet x` under `linearCQ`, and
   emptiness of strict descent linearized directions at a local minimizer.

## Main declarations

- `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.activeSet`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.mem_activeSet_iff`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.subset_activeSet_eq`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.mem_inter_activeSet_ineq_iff`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.mem_activeSet_inter_eq_iff`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.mem_activeSet_inter_ineq_iff`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.mem_sdiff_activeSet_iff`.
- `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.linearizedFeasibleDirections`,
  `ConstrainedOptimizationProblem.linearizedFeasibleDirections_eq_linearizedFeasibleCone`.
- `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.licq`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.licq_iff_toNonlinearProgram_hasLICQ`,
  `Papers.arxiv_2503_18821.linearizedFeasibleDirections_contain_tangentCone`,
  `Papers.arxiv_2503_18821.licq_linearizedFeasibleDirections_subset_posTangentCone_of_mem_nhds`,
  `Papers.arxiv_2503_18821.licq_linearizedFeasibleDirections_subset_posTangentCone`,
  `Papers.arxiv_2503_18821.licq_linearizedFeasibleDirections_eq_posTangentCone_of_mem_nhds`,
  `Papers.arxiv_2503_18821.licq_linearizedFeasibleDirections_eq_posTangentCone`.
- `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.activeJacobianMatrix`,
  `Papers.arxiv_2503_18821.licq_activeJacobianMatrix_rank`,
  `Papers.arxiv_2503_18821.licq_card_activeSet_le`,
  `Papers.arxiv_2503_18821.licq_exists_nullspace_matrix`,
  `Papers.arxiv_2503_18821.licq_stacked_bijective`.
- `Papers.arxiv_2503_18821.local_minima_linearizedFeasibleDirections_licq_inter_empty`,
  `Papers.arxiv_2503_18821.local_minima_linearizedFeasibleDirections_licq`.
- `Papers.arxiv_2503_18821.isLinearFun`,
  `Papers.arxiv_2503_18821.isLinearFun.differentiable`,
  `Papers.arxiv_2503_18821.isLinearFun.contDiff`,
  `Papers.arxiv_2503_18821.gradient_inner_add_const`,
  `Papers.arxiv_2503_18821.isLinearFun.apply_add_smul`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.linearCQ`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.linearCQ_iff_active`,
  `Papers.arxiv_2503_18821.exists_pos_forall_inactive_pos`,
  `Papers.arxiv_2503_18821.linearCQ_linearizedFeasibleDirections_eq_posTangentCone_of_continuousAt`,
  `Papers.arxiv_2503_18821.linear_linearizedFeasibleDirections_eq_posTangentCone`,
  `Papers.arxiv_2503_18821.local_minima_linearizedFeasibleDirections_linearCQ_inter_empty`,
  `Papers.arxiv_2503_18821.local_minima_linearizedFeasibleDirections_linearCQ`.

## Source correspondence

Anchored to `KKT-formalization.tex` (`arXiv:2503.18821v1`):

- Section 4 (`\label{sec: CQ}`), Definition 3 (`active_set`) and Definition 4
  (`\label{linearized feasible}`, `linearized_feasible_directions`):
  `ConstrainedOptimizationProblem.activeSet`,
  `ConstrainedOptimizationProblem.mem_activeSet_iff`,
  `ConstrainedOptimizationProblem.subset_activeSet_eq`,
  `ConstrainedOptimizationProblem.mem_inter_activeSet_ineq_iff`,
  `ConstrainedOptimizationProblem.mem_activeSet_inter_eq_iff`,
  `ConstrainedOptimizationProblem.mem_activeSet_inter_ineq_iff`,
  `ConstrainedOptimizationProblem.mem_sdiff_activeSet_iff`,
  `ConstrainedOptimizationProblem.linearizedFeasibleDirections`,
  `ConstrainedOptimizationProblem.linearizedFeasibleDirections_eq_linearizedFeasibleCone`.
- Section 4.1, Definition 5 (`LICQ`) and Theorem 6 (`\label{thm: LICQ}`,
  `linearized_feasible_directions_contain_tagent_cone`,
  `LICQ_linearized_feasible_directions_sub_posTangentCone`):
  `ConstrainedOptimizationProblem.licq`,
  `ConstrainedOptimizationProblem.licq_iff_toNonlinearProgram_hasLICQ`,
  `linearizedFeasibleDirections_contain_tangentCone`,
  `licq_linearizedFeasibleDirections_subset_posTangentCone_of_mem_nhds`,
  `licq_linearizedFeasibleDirections_subset_posTangentCone`,
  `licq_linearizedFeasibleDirections_eq_posTangentCone_of_mem_nhds`,
  `licq_linearizedFeasibleDirections_eq_posTangentCone`.
- Section 4.1 proof-outline matrix system (`\eqref{eq: R system}`, `LICQ_Axfullrank`,
  `LICQ_mlen`, `LICQ_existZ`, `LICQ_injM`):
  `ConstrainedOptimizationProblem.activeJacobianMatrix`,
  `licq_activeJacobianMatrix_rank`,
  `licq_card_activeSet_le`,
  `licq_exists_nullspace_matrix`,
  `licq_stacked_bijective`.
- Section 4.1, Theorem 7 (`\eqref{eq: geometric LICQ}`,
  `local_minima_linearized_feasible_directions_LICQ''`):
  `local_minima_linearizedFeasibleDirections_licq_inter_empty`,
  `local_minima_linearizedFeasibleDirections_licq`.
- Section 4.2 (`\label{sec: Linear}`), Definition 8 (`IsLinear`, `LinearCQ`) and Theorem 9
  (`\label{thm: Linear CQ}`, `Linear_linearized_feasible_directions_eq_posTangentCone`):
  `isLinearFun`, `isLinearFun.differentiable`, `isLinearFun.contDiff`,
  `gradient_inner_add_const`, `isLinearFun.apply_add_smul`,
  `ConstrainedOptimizationProblem.linearCQ`,
  `ConstrainedOptimizationProblem.linearCQ_iff_active`,
  `exists_pos_forall_inactive_pos`,
  `linearCQ_linearizedFeasibleDirections_eq_posTangentCone_of_continuousAt`,
  `linear_linearizedFeasibleDirections_eq_posTangentCone`,
  `local_minima_linearizedFeasibleDirections_linearCQ_inter_empty`,
  `local_minima_linearizedFeasibleDirections_linearCQ`.

-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators InnerProductSpace ContDiff NNReal

namespace Papers.arxiv_2503_18821

open Optimization

/-! ### 1. Active Set and Linearized Feasible Directions -/

namespace ConstrainedOptimizationProblem

section ActiveSet

variable {E : Type*} {τ σ : Finset ℕ}

/-- The active constraint index set $\mathcal{A}(x) = \tau \cup \{i \in \sigma \mid c_i(x) = 0\}$
at `x : E`, consisting of all equality constraint indices together with all inequality constraint
indices whose constraint function vanishes at `x`. -/
noncomputable def activeSet (p : ConstrainedOptimizationProblem E τ σ) (x : E) : Finset ℕ :=
  τ ∪ @Finset.filter ℕ (fun i ↦ p.ineqConstraints i x = 0) (fun _ ↦ Classical.propDecidable _) σ

/-- Definitional unfolding of `ConstrainedOptimizationProblem.activeSet`. -/
theorem activeSet_def (p : ConstrainedOptimizationProblem E τ σ) (x : E) :
    p.activeSet x =
      τ ∪ @Finset.filter ℕ (fun i ↦ p.ineqConstraints i x = 0)
        (fun _ ↦ Classical.propDecidable _) σ :=
  rfl

@[simp, grind =]
theorem mem_activeSet_iff (p : ConstrainedOptimizationProblem E τ σ) {x : E} {i : ℕ} :
    i ∈ p.activeSet x ↔ i ∈ τ ∨ (i ∈ σ ∧ p.ineqConstraints i x = 0) := by
  rw [p.activeSet_def, Finset.mem_union, @Finset.mem_filter]

/-- Every equality constraint index `i ∈ τ` belongs to `p.activeSet x`. -/
theorem subset_activeSet_eq (p : ConstrainedOptimizationProblem E τ σ) (x : E) :
    τ ⊆ p.activeSet x :=
  fun _ hi ↦ p.mem_activeSet_iff.mpr (Or.inl hi)

/-- An index `j` belongs to `σ ∩ p.activeSet x` if and only if `j ∈ σ` and
`p.ineqConstraints j x = 0`. -/
theorem mem_inter_activeSet_ineq_iff (p : ConstrainedOptimizationProblem E τ σ) {x : E} {j : ℕ} :
    j ∈ σ ∩ p.activeSet x ↔ j ∈ σ ∧ p.ineqConstraints j x = 0 := by
  rw [Finset.mem_inter, p.mem_activeSet_iff]
  exact ⟨fun ⟨hjσ, hact⟩ ↦ ⟨hjσ, (hact.resolve_left (p.notMem_eq_of_mem_ineq hjσ)).2⟩,
    fun ⟨hjσ, hj0⟩ ↦ ⟨hjσ, Or.inr ⟨hjσ, hj0⟩⟩⟩

/-- An index `i` belongs to `p.activeSet x ∩ τ` if and only if `i ∈ τ`. -/
theorem mem_activeSet_inter_eq_iff (p : ConstrainedOptimizationProblem E τ σ) {x : E} {i : ℕ} :
    i ∈ p.activeSet x ∩ τ ↔ i ∈ τ := by
  rw [Finset.mem_inter, p.mem_activeSet_iff]
  exact ⟨fun ⟨_, hiτ⟩ ↦ hiτ, fun hiτ ↦ ⟨Or.inl hiτ, hiτ⟩⟩

/-- An index `j` belongs to `p.activeSet x ∩ σ` if and only if `j ∈ σ` and
`p.ineqConstraints j x = 0`. -/
theorem mem_activeSet_inter_ineq_iff (p : ConstrainedOptimizationProblem E τ σ) {x : E} {j : ℕ} :
    j ∈ p.activeSet x ∩ σ ↔ j ∈ σ ∧ p.ineqConstraints j x = 0 := by
  rw [Finset.inter_comm, p.mem_inter_activeSet_ineq_iff]

/-- An index `j` belongs to the inactive inequality index set `σ \ p.activeSet x` if and only if
`j ∈ σ` and `p.ineqConstraints j x ≠ 0`. -/
theorem mem_sdiff_activeSet_iff (p : ConstrainedOptimizationProblem E τ σ) {x : E} {j : ℕ} :
    j ∈ σ \ p.activeSet x ↔ j ∈ σ ∧ p.ineqConstraints j x ≠ 0 := by
  rw [Finset.mem_sdiff, p.mem_activeSet_iff]
  refine ⟨fun ⟨hjσ, hnot⟩ ↦ ⟨hjσ, fun hj0 ↦ hnot (Or.inr ⟨hjσ, hj0⟩)⟩,
    fun ⟨hjσ, hjne⟩ ↦ ⟨hjσ, ?_⟩⟩
  rintro (hjτ | ⟨_, hj0⟩)
  · exact p.notMem_eq_of_mem_ineq hjσ hjτ
  · exact hjne hj0

end ActiveSet

section LinearizedFeasibleAndLICQ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {τ σ : Finset ℕ}

/-- The set of linearized feasible directions $\mathcal{F}(x)$ of `p` at `x`: vectors `v : E`
orthogonal to `gradient (p.eqConstraints i) x` for all `i ∈ τ` and having nonnegative inner product
with `gradient (p.ineqConstraints j) x` for all active inequality indices `j ∈ σ ∩ p.activeSet x`.
-/
def linearizedFeasibleDirections (p : ConstrainedOptimizationProblem E τ σ) (x : E) : Set E :=
  {v | (∀ i ∈ τ, ⟪gradient (p.eqConstraints i) x, v⟫_ℝ = 0) ∧
    (∀ j ∈ σ ∩ p.activeSet x, 0 ≤ ⟪gradient (p.ineqConstraints j) x, v⟫_ℝ)}

/-- Definitional unfolding of `ConstrainedOptimizationProblem.linearizedFeasibleDirections`. -/
theorem linearizedFeasibleDirections_def (p : ConstrainedOptimizationProblem E τ σ) (x : E) :
    p.linearizedFeasibleDirections x =
      {v | (∀ i ∈ τ, ⟪gradient (p.eqConstraints i) x, v⟫_ℝ = 0) ∧
        (∀ j ∈ σ ∩ p.activeSet x, 0 ≤ ⟪gradient (p.ineqConstraints j) x, v⟫_ℝ)} :=
  rfl

@[simp, grind =]
theorem mem_linearizedFeasibleDirections_iff (p : ConstrainedOptimizationProblem E τ σ)
    {x v : E} :
    v ∈ p.linearizedFeasibleDirections x ↔
      (∀ i ∈ τ, ⟪gradient (p.eqConstraints i) x, v⟫_ℝ = 0) ∧
        (∀ j ∈ σ ∩ p.activeSet x, 0 ≤ ⟪gradient (p.ineqConstraints j) x, v⟫_ℝ) :=
  Iff.rfl

/-- `p.linearizedFeasibleDirections x` coincides with `p.toNonlinearProgram.linearizedFeasibleCone`
at `x`. -/
theorem linearizedFeasibleDirections_eq_linearizedFeasibleCone
    (p : ConstrainedOptimizationProblem E τ σ) (x : E) :
    p.linearizedFeasibleDirections x = p.toNonlinearProgram.linearizedFeasibleCone x := by
  ext v
  rw [p.mem_linearizedFeasibleDirections_iff, NonlinearProgram.mem_linearizedFeasibleCone_iff]
  have hgrad : ∀ (f : E → ℝ), ⟪gradient f x, v⟫_ℝ = fderiv ℝ f x v := fun f ↦ by
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
  refine ⟨fun ⟨hEq, hIneq⟩ ↦ ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩,
    fun ⟨hEq, hIneq⟩ ↦ ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩⟩
  · rw [p.toNonlinearProgram_eqCon, ← hgrad]
    exact hEq i.1 i.2
  · rw [NonlinearProgram.mem_activeSet_iff, p.toNonlinearProgram_ineqCon] at hj
    rw [p.toNonlinearProgram_ineqCon, ← hgrad]
    exact hIneq j.1 (p.mem_inter_activeSet_ineq_iff.mpr ⟨j.2, hj⟩)
  · rw [hgrad]
    exact hEq ⟨i, hi⟩
  · rcases p.mem_inter_activeSet_ineq_iff.mp hj with ⟨hjσ, hj0⟩
    rw [hgrad]
    exact hIneq ⟨j, hjσ⟩ (by simpa [NonlinearProgram.mem_activeSet_iff] using hj0)

/-! ### 2. Linear Independence Constraint Qualification (LICQ) -/

/-- The Linear Independence Constraint Qualification (LICQ) at `x : E`: the family of active
constraint gradients (`gradient (p.eqConstraints i) x` for `i ∈ τ` and
`gradient (p.ineqConstraints i) x` for active inequality indices in `p.activeSet x`) is linearly
independent over `ℝ`. -/
def licq (p : ConstrainedOptimizationProblem E τ σ) (x : E) : Prop :=
  LinearIndependent ℝ (fun i : p.activeSet x ↦
    if i.1 ∈ τ then gradient (p.eqConstraints i.1) x else gradient (p.ineqConstraints i.1) x)

/-- Definitional unfolding of `ConstrainedOptimizationProblem.licq`. -/
theorem licq_def (p : ConstrainedOptimizationProblem E τ σ) (x : E) :
    p.licq x = LinearIndependent ℝ (fun i : p.activeSet x ↦
      if i.1 ∈ τ then gradient (p.eqConstraints i.1) x else gradient (p.ineqConstraints i.1) x) :=
  rfl

@[simp, grind =]
theorem licq_iff (p : ConstrainedOptimizationProblem E τ σ) (x : E) :
    p.licq x ↔ LinearIndependent ℝ (fun i : p.activeSet x ↦
      if i.1 ∈ τ then gradient (p.eqConstraints i.1) x else gradient (p.ineqConstraints i.1) x) :=
  Iff.rfl

/-- `p.licq x` is equivalent to `p.toNonlinearProgram.HasLICQ x`. -/
theorem licq_iff_toNonlinearProgram_hasLICQ (p : ConstrainedOptimizationProblem E τ σ) (x : E) :
    p.licq x ↔ p.toNonlinearProgram.HasLICQ x := by
  classical
  let A := {j : σ // p.toNonlinearProgram.ineqCon j x = 0}
  let e : τ ⊕ A ≃ p.activeSet x :=
    { toFun := Sum.elim
        (fun i ↦ ⟨i.1, p.mem_activeSet_iff.mpr (Or.inl i.2)⟩)
        (fun j ↦ ⟨j.1.1, p.mem_activeSet_iff.mpr
          (Or.inr ⟨j.1.2, (p.toNonlinearProgram_ineqCon j.1) ▸ j.2⟩)⟩)
      invFun := fun k ↦
        if hk : k.1 ∈ τ then Sum.inl ⟨k.1, hk⟩
        else
          let hact := (p.mem_activeSet_iff.mp k.2).resolve_left hk
          Sum.inr ⟨⟨k.1, hact.1⟩, (p.toNonlinearProgram_ineqCon ⟨k.1, hact.1⟩).symm ▸ hact.2⟩
      left_inv := fun s ↦ by
        cases s with
        | inl i => simp [i.2]
        | inr j =>
          simp only [Sum.elim_inr, p.notMem_eq_of_mem_ineq j.1.2, ↓reduceDIte]
          rfl
      right_inv := fun k ↦ by
        by_cases hk : k.1 ∈ τ
        · simp [hk]
        · simp only [hk, ↓reduceDIte, Sum.elim_inr] }
  let g : p.activeSet x → E := fun i ↦
    if i.1 ∈ τ then gradient (p.eqConstraints i.1) x else gradient (p.ineqConstraints i.1) x
  have hcomp : g ∘ e = Sum.elim (fun i : τ ↦ gradient (p.toNonlinearProgram.eqCon i) x)
      (fun j : A ↦ gradient (p.toNonlinearProgram.ineqCon j.1) x) := by
    funext s
    cases s with
    | inl i => simp [g, e, i.2]
    | inr j => simp [g, e, p.notMem_eq_of_mem_ineq j.1.2]
  rw [p.licq_iff, p.toNonlinearProgram.hasLICQ_iff_gradient, ← hcomp]
  exact (linearIndependent_equiv e).symm

end LinearizedFeasibleAndLICQ

section ActiveJacobian

variable {τ σ : Finset ℕ}

/-- Active constraint Jacobian matrix $A \in \mathbb{R}^{|\mathcal{A}(x)| \times n}$ of `p` at
`x : EuclideanSpace ℝ (Fin n)`, whose rows are the coordinate vectors of the active constraint
gradients indexed by `p.activeSet x`. -/
noncomputable def activeJacobianMatrix {n : ℕ}
    (p : ConstrainedOptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (p.activeSet x) (Fin n) ℝ :=
  Matrix.of fun (i : p.activeSet x) (k : Fin n) ↦
    (if i.1 ∈ τ then gradient (p.eqConstraints i.1) x else gradient (p.ineqConstraints i.1) x) k

/-- Definitional unfolding of `ConstrainedOptimizationProblem.activeJacobianMatrix`. -/
theorem activeJacobianMatrix_def {n : ℕ}
    (p : ConstrainedOptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ)
    (x : EuclideanSpace ℝ (Fin n)) :
    p.activeJacobianMatrix x = Matrix.of fun (i : p.activeSet x) (k : Fin n) ↦
      (if i.1 ∈ τ then gradient (p.eqConstraints i.1) x
      else gradient (p.ineqConstraints i.1) x) k :=
  rfl

@[simp, grind =]
theorem activeJacobianMatrix_apply {n : ℕ}
    (p : ConstrainedOptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ)
    (x : EuclideanSpace ℝ (Fin n)) (i : p.activeSet x) (k : Fin n) :
    p.activeJacobianMatrix x i k =
      (if i.1 ∈ τ then gradient (p.eqConstraints i.1) x
      else gradient (p.ineqConstraints i.1) x) k :=
  rfl

end ActiveJacobian

end ConstrainedOptimizationProblem

section LICQTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {τ σ : Finset ℕ}

/-- At any feasible point `x ∈ p.feasSet` where all equality constraints on `τ` and inequality
constraints on `σ` are differentiable at `x`, `posTangentConeAt p.feasSet x` is contained in
`p.linearizedFeasibleDirections x`. -/
theorem linearizedFeasibleDirections_contain_tangentCone
    {p : ConstrainedOptimizationProblem E τ σ} {x : E} (xf : x ∈ p.feasSet)
    (hEq : ∀ i ∈ τ, DifferentiableAt ℝ (p.eqConstraints i) x)
    (hIneq : ∀ j ∈ σ, DifferentiableAt ℝ (p.ineqConstraints j) x) :
    posTangentConeAt p.feasSet x ⊆ p.linearizedFeasibleDirections x := by
  have hx : p.toNonlinearProgram.IsFeasible x :=
    (p.feasPoint_iff_mem_domain_and_isFeasible.mp (p.mem_feasSet_iff.mp xf)).2
  have hsub : p.feasSet ⊆ p.toNonlinearProgram.feasibleSet := by
    rw [p.feasSet_eq_domain_inter_feasibleSet]
    exact inter_subset_right
  rw [p.linearizedFeasibleDirections_eq_linearizedFeasibleCone]
  exact (tangentConeAt_mono hsub).trans
    (p.toNonlinearProgram.tangentConeAt_feasibleSet_subset_linearizedFeasibleCone hx
      (fun i ↦ hEq i.1 i.2) (fun j ↦ hIneq j.1 j.2))

/-- Under $C^1$ regularity of all equality and inequality constraints at a feasible point `x`,
`p.licq x`, and `p.domain ∈ 𝓝 x`, every linearized feasible direction belongs to the positive
tangent cone `posTangentConeAt p.feasSet x`. -/
theorem licq_linearizedFeasibleDirections_subset_posTangentCone_of_mem_nhds
    {p : ConstrainedOptimizationProblem E τ σ} {x : E} (xf : x ∈ p.feasSet)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (p.eqConstraints i) x)
    (conti : ∀ j ∈ σ, ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints j) x)
    (hlicq : p.licq x) (hdomain : p.domain ∈ 𝓝 x) :
    p.linearizedFeasibleDirections x ⊆ posTangentConeAt p.feasSet x := by
  intro v hv
  have hx : p.toNonlinearProgram.IsFeasible x :=
    (p.feasPoint_iff_mem_domain_and_isFeasible.mp (p.mem_feasSet_iff.mp xf)).2
  have hv' : v ∈ p.toNonlinearProgram.linearizedFeasibleCone x := by
    rwa [← p.linearizedFeasibleDirections_eq_linearizedFeasibleCone]
  obtain ⟨γ, hγ0, hγ_deriv, hfeas⟩ := p.toNonlinearProgram.exists_feasible_curve_of_hasLICQ hx
    (fun i ↦ (conte i.1 i.2).hasStrictFDerivAt_fderiv one_ne_zero)
    (fun j ↦ (conti j.1 j.2).hasStrictFDerivAt_fderiv one_ne_zero)
    ((p.licq_iff_toNonlinearProgram_hasLICQ x).mp hlicq) hv'
  have hcont : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa only [hγ0] using hγ_deriv.continuousAt.tendsto
  have hdom_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), γ t ∈ p.domain :=
    nhdsWithin_le_nhds (hcont.eventually hdomain)
  have hfeas_Ioi : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), γ t ∈ p.feasSet := by
    filter_upwards [hdom_ev, hfeas.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)] with t
      htdom htfeas
    rw [p.feasSet_eq_domain_inter_feasibleSet]
    exact ⟨htdom, htfeas⟩
  have hsec : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t - x)) (𝓝[>] (0 : ℝ)) (𝓝 v) :=
    ((hasDerivAt_iff_tendsto_slope.mp hγ_deriv).mono_left
      (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))).congr'
      (Eventually.of_forall fun _ ↦ by simp [slope_def_module, hγ0])
  exact VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi hfeas_Ioi hsec

/-- Under $C^1$ regularity of all constraints at a feasible point `x`, `p.licq x`, and
`p.domain = Set.univ`, `p.linearizedFeasibleDirections x` is contained in
`posTangentConeAt p.feasSet x`. -/
theorem licq_linearizedFeasibleDirections_subset_posTangentCone
    {p : ConstrainedOptimizationProblem E τ σ} {x : E} (xf : x ∈ p.feasSet)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (p.eqConstraints i) x)
    (conti : ∀ j ∈ σ, ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints j) x)
    (hlicq : p.licq x) (hdomain : p.domain = univ) :
    p.linearizedFeasibleDirections x ⊆ posTangentConeAt p.feasSet x :=
  licq_linearizedFeasibleDirections_subset_posTangentCone_of_mem_nhds xf conte conti hlicq
    (hdomain.symm ▸ univ_mem)

/-- Under $C^1$ regularity of all constraints at a feasible point `x`, `p.licq x`, and
`p.domain ∈ 𝓝 x`, the linearized feasible cone coincides with `posTangentConeAt p.feasSet x`. -/
theorem licq_linearizedFeasibleDirections_eq_posTangentCone_of_mem_nhds
    {p : ConstrainedOptimizationProblem E τ σ} {x : E} (xf : x ∈ p.feasSet)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (p.eqConstraints i) x)
    (conti : ∀ j ∈ σ, ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints j) x)
    (hlicq : p.licq x) (hdomain : p.domain ∈ 𝓝 x) :
    p.linearizedFeasibleDirections x = posTangentConeAt p.feasSet x :=
  Subset.antisymm
    (licq_linearizedFeasibleDirections_subset_posTangentCone_of_mem_nhds xf conte conti hlicq
      hdomain)
    (linearizedFeasibleDirections_contain_tangentCone xf
      (fun i hi ↦ (conte i hi).differentiableAt one_ne_zero)
      (fun j hj ↦ (conti j hj).differentiableAt one_ne_zero))

/-- Under $C^1$ regularity of all constraints at a feasible point `x`, `p.licq x`, and
`p.domain = Set.univ`, `p.linearizedFeasibleDirections x` equals `posTangentConeAt p.feasSet x`. -/
theorem licq_linearizedFeasibleDirections_eq_posTangentCone
    {p : ConstrainedOptimizationProblem E τ σ} {x : E} (xf : x ∈ p.feasSet)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (p.eqConstraints i) x)
    (conti : ∀ j ∈ σ, ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints j) x)
    (hlicq : p.licq x) (hdomain : p.domain = univ) :
    p.linearizedFeasibleDirections x = posTangentConeAt p.feasSet x :=
  licq_linearizedFeasibleDirections_eq_posTangentCone_of_mem_nhds xf conte conti hlicq
    (hdomain.symm ▸ univ_mem)

end LICQTheorems

/-! ### 3. Euclidean Active Jacobian Matrix and Nullspace System under LICQ -/

section ActiveJacobianLemmas

variable {n : ℕ} {τ σ : Finset ℕ}

private lemma linearIndependent_rows_activeJacobianMatrix
    {p : ConstrainedOptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ}
    {x : EuclideanSpace ℝ (Fin n)} (hlicq : p.licq x) :
    LinearIndependent ℝ (fun i : p.activeSet x ↦ p.activeJacobianMatrix x i) := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
  have hcomp : (fun i : p.activeSet x ↦ p.activeJacobianMatrix x i) =
      e.toLinearMap ∘ (fun i : p.activeSet x ↦
        if i.1 ∈ τ then gradient (p.eqConstraints i.1) x
        else gradient (p.ineqConstraints i.1) x) := by
    funext i k
    rfl
  rw [hcomp]
  exact hlicq.map' e.toLinearMap e.ker

/-- Under `p.licq x` on `EuclideanSpace ℝ (Fin n)`, the active Jacobian matrix
`p.activeJacobianMatrix x` has full row rank $\mathrm{rank}(A) = |\mathcal{A}(x)|$. -/
theorem licq_activeJacobianMatrix_rank
    {p : ConstrainedOptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ}
    {x : EuclideanSpace ℝ (Fin n)} (hlicq : p.licq x) :
    (p.activeJacobianMatrix x).rank = (p.activeSet x).card := by
  have hli := linearIndependent_rows_activeJacobianMatrix hlicq
  let A := p.activeJacobianMatrix x
  have hinj : Function.Injective Aᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hsum : ∑ i : p.activeSet x, c i • A i = 0 := by
      rwa [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul_eq_sum] at hc
    exact funext (Fintype.linearIndependent_iff.mp hli c hsum)
  rw [← Matrix.rank_transpose]
  change Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin) = (p.activeSet x).card
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_coe]

/-- Under `p.licq x` on `EuclideanSpace ℝ (Fin n)`, the number of active constraints satisfies
`(p.activeSet x).card ≤ n`. -/
theorem licq_card_activeSet_le
    {p : ConstrainedOptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ}
    {x : EuclideanSpace ℝ (Fin n)} (hlicq : p.licq x) :
    (p.activeSet x).card ≤ n := by
  let A := p.activeJacobianMatrix x
  rw [← licq_activeJacobianMatrix_rank hlicq, ← Matrix.rank_transpose]
  have hle := Submodule.finrank_le (LinearMap.range Aᵀ.mulVecLin)
  rwa [Module.finrank_pi, Fintype.card_fin] at hle

/-- Under `p.licq x` on `EuclideanSpace ℝ (Fin n)`, there exists a full-column-rank matrix
$Z \in \mathbb{R}^{n \times (n - |\mathcal{A}(x)|)}$ whose columns span the nullspace of
`p.activeJacobianMatrix x`: `Z.mulVec` is injective, `p.activeJacobianMatrix x * Z = 0`, and
`p.activeJacobianMatrix x *ᵥ v = 0 ↔ ∃ u, Z *ᵥ u = v`. -/
theorem licq_exists_nullspace_matrix
    {p : ConstrainedOptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ}
    {x : EuclideanSpace ℝ (Fin n)} (hlicq : p.licq x) :
    ∃ Z : Matrix (Fin n) (Fin (n - (p.activeSet x).card)) ℝ,
      Function.Injective Z.mulVec ∧
      p.activeJacobianMatrix x * Z = 0 ∧
      (∀ v : Fin n → ℝ, p.activeJacobianMatrix x *ᵥ v = 0 ↔ ∃ u, Z *ᵥ u = v) := by
  let A := p.activeJacobianMatrix x
  let K : Submodule ℝ (Fin n → ℝ) := LinearMap.ker A.mulVecLin
  have hrank : A.rank = (p.activeSet x).card := licq_activeJacobianMatrix_rank hlicq
  have hdim : Module.finrank ℝ K = n - (p.activeSet x).card := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    change A.rank + Module.finrank ℝ K = Module.finrank ℝ (Fin n → ℝ) at hrn
    rw [hrank, Module.finrank_pi, Fintype.card_fin] at hrn
    omega
  let b : Module.Basis (Fin (n - (p.activeSet x).card)) ℝ K :=
    (Module.finBasis ℝ K).reindex (finCongr hdim)
  let Z : Matrix (Fin n) (Fin (n - (p.activeSet x).card)) ℝ :=
    Matrix.of fun k j ↦ (b j : Fin n → ℝ) k
  have hZ_mulVec : ∀ u : Fin (n - (p.activeSet x).card) → ℝ,
      Z *ᵥ u = (b.equivFun.symm u : Fin n → ℝ) := fun u ↦ by
    ext k
    rw [b.equivFun_symm_apply]
    simp [Z, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hZ_inj : Function.Injective Z.mulVec := by
    intro u₁ u₂ hu
    have hsub : b.equivFun.symm u₁ = b.equivFun.symm u₂ :=
      Subtype.ext (by simpa [hZ_mulVec] using hu)
    exact b.equivFun.symm.injective hsub
  have hAZ : A * Z = 0 := by
    ext i j
    have hbj : A *ᵥ (b j : Fin n → ℝ) = 0 := LinearMap.mem_ker.mp (b j).2
    simpa [Z, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun hbj i
  refine ⟨Z, hZ_inj, hAZ, fun v ↦ ⟨fun hv ↦ ?_, ?_⟩⟩
  · have hvK : v ∈ K := LinearMap.mem_ker.mpr hv
    refine ⟨b.equivFun ⟨v, hvK⟩, ?_⟩
    rw [hZ_mulVec, LinearEquiv.symm_apply_apply]
  · rintro ⟨u, rfl⟩
    rw [Matrix.mulVec_mulVec, hAZ, Matrix.zero_mulVec]

/-- Under `p.licq x` on `EuclideanSpace ℝ (Fin n)` and any full-column-rank nullspace matrix
`Z : Matrix (Fin n) (Fin (n - (p.activeSet x).card)) ℝ` satisfying `Function.Injective Z.mulVec` and
`p.activeJacobianMatrix x * Z = 0`, the stacked linear operator
`v ↦ (p.activeJacobianMatrix x *ᵥ v, Zᵀ *ᵥ v)` is bijective. -/
theorem licq_stacked_bijective
    {p : ConstrainedOptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ}
    {x : EuclideanSpace ℝ (Fin n)} (hlicq : p.licq x)
    (Z : Matrix (Fin n) (Fin (n - (p.activeSet x).card)) ℝ)
    (hZ_inj : Function.Injective Z.mulVec)
    (hAZ : p.activeJacobianMatrix x * Z = 0) :
    Function.Bijective ((p.activeJacobianMatrix x).mulVecLin.prod Zᵀ.mulVecLin) := by
  let A := p.activeJacobianMatrix x
  let K : Submodule ℝ (Fin n → ℝ) := LinearMap.ker A.mulVecLin
  let R : Submodule ℝ (Fin n → ℝ) := LinearMap.range Z.mulVecLin
  have hcard_le : (p.activeSet x).card ≤ n := licq_card_activeSet_le hlicq
  have hrank : A.rank = (p.activeSet x).card := licq_activeJacobianMatrix_rank hlicq
  have hdimK : Module.finrank ℝ K = n - (p.activeSet x).card := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    change A.rank + Module.finrank ℝ K = Module.finrank ℝ (Fin n → ℝ) at hrn
    rw [hrank, Module.finrank_pi, Fintype.card_fin] at hrn
    omega
  have hRK_le : R ≤ K := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, hAZ, Matrix.zero_mulVec]
  have hdimR : Module.finrank ℝ R = n - (p.activeSet x).card := by
    rw [LinearMap.finrank_range_of_inj hZ_inj, Module.finrank_pi, Fintype.card_fin]
  have hRK_eq : R = K := Submodule.eq_of_le_of_finrank_eq hRK_le (hdimR.trans hdimK.symm)
  let L := A.mulVecLin.prod Zᵀ.mulVecLin
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hvA : A *ᵥ v = 0 := congr_arg Prod.fst hv
    have hvZ : Zᵀ *ᵥ v = 0 := congr_arg Prod.snd hv
    have hvR : v ∈ R := by
      rw [hRK_eq]
      exact LinearMap.mem_ker.mpr hvA
    rcases hvR with ⟨u, hu⟩
    rw [Matrix.mulVecLin_apply] at hu
    have hdot : v ⬝ᵥ v = 0 := calc
      v ⬝ᵥ v = (Z *ᵥ u) ⬝ᵥ v := by rw [hu]
      _ = u ⬝ᵥ (Zᵀ *ᵥ v) := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = 0 := by rw [hvZ, dotProduct_zero]
    ext k
    have hsum0 : ∑ i : Fin n, v i * v i = 0 := hdot
    have hk0 : v k * v k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)).mp hsum0 k
        (Finset.mem_univ k)
    exact mul_self_eq_zero.mp hk0
  have hfinrank : Module.finrank ℝ (Fin n → ℝ) =
      Module.finrank ℝ ((p.activeSet x → ℝ) × (Fin (n - (p.activeSet x).card) → ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_coe, Fintype.card_fin]
    omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj⟩

end ActiveJacobianLemmas

/-! ### 4. First-Order Geometric Optimality under LICQ -/

section GeometricLICQ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {τ σ : Finset ℕ}

/-- At a local minimizer `loc` of `p` with `p.domain = Set.univ`, differentiable objective, $C^1$
constraints, and `p.licq loc`, `p.linearizedFeasibleDirections loc` has empty intersection with the
open halfspace `{d | ⟪gradient p.objective loc, d⟫_ℝ < 0}` of strict descent directions. -/
theorem local_minima_linearizedFeasibleDirections_licq_inter_empty
    {p : ConstrainedOptimizationProblem E τ σ} {loc : E} (hl : p.localMinima loc)
    (hf : DifferentiableAt ℝ p.objective loc)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (p.eqConstraints i) loc)
    (conti : ∀ j ∈ σ, ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints j) loc)
    (hlicq : p.licq loc) (hdomain : p.domain = univ) :
    p.linearizedFeasibleDirections loc ∩ {d | ⟪gradient p.objective loc, d⟫_ℝ < 0} = ∅ := by
  rw [licq_linearizedFeasibleDirections_eq_posTangentCone (p.mem_feasSet_iff.mpr hl.1) conte conti
    hlicq hdomain]
  exact local_minima_tangentCone_inter_empty p hl hf

/-- At a local minimizer `loc` of `p` with `p.domain = Set.univ`, differentiable objective, $C^1$
constraints, and `p.licq loc`, there exists no direction `d : E` satisfying all linearized equality
and active inequality constraints together with `⟪gradient p.objective loc, d⟫_ℝ < 0`. -/
theorem local_minima_linearizedFeasibleDirections_licq
    {p : ConstrainedOptimizationProblem E τ σ} {loc : E} (hl : p.localMinima loc)
    (hf : DifferentiableAt ℝ p.objective loc)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (p.eqConstraints i) loc)
    (conti : ∀ j ∈ σ, ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints j) loc)
    (hlicq : p.licq loc) (hdomain : p.domain = univ) :
    ¬ ∃ d : E, (∀ i ∈ τ, ⟪gradient (p.eqConstraints i) loc, d⟫_ℝ = 0) ∧
      (∀ j ∈ σ ∩ p.activeSet loc, 0 ≤ ⟪gradient (p.ineqConstraints j) loc, d⟫_ℝ) ∧
      ⟪gradient p.objective loc, d⟫_ℝ < 0 := by
  have hempty := local_minima_linearizedFeasibleDirections_licq_inter_empty hl hf conte conti hlicq
    hdomain
  rw [Set.eq_empty_iff_forall_notMem] at hempty
  rintro ⟨d, hdEq, hdIneq, hdObj⟩
  exact hempty d ⟨p.mem_linearizedFeasibleDirections_iff.mpr ⟨hdEq, hdIneq⟩, hdObj⟩

end GeometricLICQ

/-! ### 5. Linear Constraint Qualification (`linearCQ`) -/

section IsLinearFun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product affine (commonly termed linear in optimization) scalar function predicate on `E`:
`f` has the form `x ↦ ⟪x, a⟫_ℝ + b` for some `a : E` and `b : ℝ`. -/
def isLinearFun (f : E → ℝ) : Prop :=
  ∃ (a : E) (b : ℝ), f = fun x ↦ ⟪x, a⟫_ℝ + b

/-- Definitional unfolding of `Optimization.isLinearFun`. -/
theorem isLinearFun_def (f : E → ℝ) :
    isLinearFun f = (∃ (a : E) (b : ℝ), f = fun x ↦ ⟪x, a⟫_ℝ + b) :=
  rfl

@[simp, grind =]
theorem isLinearFun_iff {f : E → ℝ} :
    isLinearFun f ↔ ∃ (a : E) (b : ℝ), f = fun x ↦ ⟪x, a⟫_ℝ + b :=
  Iff.rfl

/-- Every function satisfying `isLinearFun` is smooth (`ContDiff ℝ n`) of every order `n`. -/
theorem isLinearFun.contDiff {f : E → ℝ} {n : WithTop ℕ∞} (hf : isLinearFun f) :
    ContDiff ℝ n f := by
  rcases hf with ⟨a, b, rfl⟩
  have hlin : ContDiff ℝ n (fun x : E ↦ ⟪x, a⟫_ℝ) := ((innerSL ℝ).flip a).contDiff
  exact hlin.add contDiff_const

/-- Every function satisfying `isLinearFun` is everywhere Fréchet differentiable over `ℝ`. -/
theorem isLinearFun.differentiable {f : E → ℝ} (hf : isLinearFun f) :
    Differentiable ℝ f :=
  (hf.contDiff (n := (1 : ℕ))).differentiable one_ne_zero

end IsLinearFun

section IsLinearFunGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a complete real inner product space, the gradient of `y ↦ ⟪y, a⟫_ℝ + b` at any `x` is `a`. -/
theorem gradient_inner_add_const (a : E) (b : ℝ) (x : E) :
    gradient (fun y : E ↦ ⟪y, a⟫_ℝ + b) x = a := by
  have hfun : (fun y : E ↦ ⟪y, a⟫_ℝ + b) = fun y ↦ ⟪a, y⟫_ℝ + b :=
    funext fun y ↦ by rw [real_inner_comm]
  rw [hfun]
  have hfd : HasFDerivAt (fun y : E ↦ ⟪a, y⟫_ℝ + b) (InnerProductSpace.toDual ℝ E a) x :=
    (InnerProductSpace.toDual ℝ E a).hasFDerivAt.add_const b
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

/-- Exact first-order expansion of a function satisfying `isLinearFun` along any ray `x + t • v`. -/
theorem isLinearFun.apply_add_smul {f : E → ℝ} (hf : isLinearFun f) (x v : E) (t : ℝ) :
    f (x + t • v) = f x + t * ⟪gradient f x, v⟫_ℝ := by
  rcases hf with ⟨a, b, rfl⟩
  rw [gradient_inner_add_const]
  dsimp only
  rw [inner_add_left, real_inner_smul_left, real_inner_comm v a]
  ring

end IsLinearFunGradient

namespace ConstrainedOptimizationProblem

section LinearCQDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {τ σ : Finset ℕ}

/-- Linear Constraint Qualification (`linearCQ`) at `x : E`: all active equality constraints
(`i ∈ p.activeSet x ∩ τ`) and all active inequality constraints (`j ∈ p.activeSet x ∩ σ`) satisfy
`isLinearFun`. -/
def linearCQ (p : ConstrainedOptimizationProblem E τ σ) (x : E) : Prop :=
  (∀ i ∈ p.activeSet x ∩ τ, isLinearFun (p.eqConstraints i)) ∧
    (∀ j ∈ p.activeSet x ∩ σ, isLinearFun (p.ineqConstraints j))

/-- Definitional unfolding of `ConstrainedOptimizationProblem.linearCQ`. -/
theorem linearCQ_def (p : ConstrainedOptimizationProblem E τ σ) (x : E) :
    p.linearCQ x = ((∀ i ∈ p.activeSet x ∩ τ, isLinearFun (p.eqConstraints i)) ∧
      (∀ j ∈ p.activeSet x ∩ σ, isLinearFun (p.ineqConstraints j))) :=
  rfl

@[simp, grind =]
theorem linearCQ_iff (p : ConstrainedOptimizationProblem E τ σ) (x : E) :
    p.linearCQ x ↔ (∀ i ∈ p.activeSet x ∩ τ, isLinearFun (p.eqConstraints i)) ∧
      (∀ j ∈ p.activeSet x ∩ σ, isLinearFun (p.ineqConstraints j)) :=
  Iff.rfl

/-- Equivalent active-constraint characterization of `p.linearCQ x`: every equality constraint on
`τ` and every inequality constraint on `σ` vanishing at `x` satisfies `isLinearFun`. -/
theorem linearCQ_iff_active (p : ConstrainedOptimizationProblem E τ σ) (x : E) :
    p.linearCQ x ↔ (∀ i ∈ τ, isLinearFun (p.eqConstraints i)) ∧
      (∀ j ∈ σ, p.ineqConstraints j x = 0 → isLinearFun (p.ineqConstraints j)) := by
  rw [p.linearCQ_iff]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j ↦ ?_)
  · rw [p.mem_activeSet_inter_eq_iff]
  · rw [p.mem_activeSet_inter_ineq_iff]
    exact ⟨fun h hjσ hj0 ↦ h ⟨hjσ, hj0⟩, fun h ⟨hjσ, hj0⟩ ↦ h hjσ hj0⟩

end LinearCQDef

end ConstrainedOptimizationProblem

section InactivePersistence

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {τ σ : Finset ℕ}

/-- If `x ∈ p.feasSet` and all inactive inequality constraints `i ∈ σ \ p.activeSet x` are
continuous at `x`, then for any direction `v : E` there exists `tBar > 0` such that every inactive
inequality constraint remains strictly positive at `x + t • v` for all `0 ≤ t < tBar`. -/
theorem exists_pos_forall_inactive_pos {p : ConstrainedOptimizationProblem E τ σ} {x : E}
    (xf : x ∈ p.feasSet) (hcont : ∀ i ∈ σ \ p.activeSet x, ContinuousAt (p.ineqConstraints i) x)
    (v : E) :
    ∃ tBar : ℝ, 0 < tBar ∧
      ∀ t : ℝ, 0 ≤ t → t < tBar → ∀ i ∈ σ \ p.activeSet x, 0 < p.ineqConstraints i (x + t • v) := by
  have hray : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := by
    have h1 : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    simpa only [zero_smul, add_zero] using h1
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ σ \ p.activeSet x, 0 < p.ineqConstraints i (x + t • v) := by
    rw [Filter.eventually_all_finset]
    intro i hi
    rcases p.mem_sdiff_activeSet_iff.mp hi with ⟨hiσ, hine⟩
    have hnonneg : 0 ≤ p.ineqConstraints i x := (p.mem_feasSet_iff.mp xf).2.2 i hiσ
    have hpos : 0 < p.ineqConstraints i x := lt_of_le_of_ne hnonneg (Ne.symm hine)
    have hci : Tendsto (fun t : ℝ ↦ p.ineqConstraints i (x + t • v)) (𝓝 0)
        (𝓝 (p.ineqConstraints i x)) :=
      (hcont i hi).tendsto.comp (by simpa only [zero_smul, add_zero] using hray.tendsto)
    exact hci.eventually (Ioi_mem_nhds hpos)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨tBar, htBar_pos, htBar⟩
  refine ⟨tBar, htBar_pos, fun t ht0 htlt i hi ↦ htBar ?_ i hi⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]
  exact htlt

end InactivePersistence

section LinearCQTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {τ σ : Finset ℕ}

/-- Under `p.linearCQ x`, continuity at `x` of all inactive inequality constraints
`i ∈ σ \ p.activeSet x`, and `p.domain ∈ 𝓝 x` at a feasible point `x ∈ p.feasSet`, the linearized
feasible direction cone `p.linearizedFeasibleDirections x` equals `posTangentConeAt p.feasSet x`. -/
theorem linearCQ_linearizedFeasibleDirections_eq_posTangentCone_of_continuousAt
    {p : ConstrainedOptimizationProblem E τ σ} {x : E} (xf : x ∈ p.feasSet)
    (hcont : ∀ i ∈ σ \ p.activeSet x, ContinuousAt (p.ineqConstraints i) x)
    (hlin : p.linearCQ x) (hdomain : p.domain ∈ 𝓝 x) :
    p.linearizedFeasibleDirections x = posTangentConeAt p.feasSet x := by
  rcases (p.linearCQ_iff_active x).mp hlin with ⟨hlinEq, hlinIneq⟩
  rcases p.mem_feasSet_iff.mp xf with ⟨_, hxEq, _⟩
  refine Subset.antisymm (fun v hv ↦ ?_) ?_
  · rcases p.mem_linearizedFeasibleDirections_iff.mp hv with ⟨hvEq, hvIneq⟩
    obtain ⟨tBar, htBar_pos, hinact⟩ := exists_pos_forall_inactive_pos xf hcont v
    have hray_cont : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by
      have hray : Continuous (fun t : ℝ ↦ x + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa only [zero_smul, add_zero] using hray.tendsto 0
    have hdom_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • v ∈ p.domain :=
      nhdsWithin_le_nhds (hray_cont.eventually hdomain)
    have hfeas_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • v ∈ p.feasSet := by
      filter_upwards [hdom_ev, Ioo_mem_nhdsGT htBar_pos] with t htdom ⟨ht0, htlt⟩
      rw [p.mem_feasSet_iff, p.feasPoint_iff]
      refine ⟨htdom, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · rw [(hlinEq i hi).apply_add_smul, hxEq i hi, hvEq i hi, mul_zero, add_zero]
      · by_cases hj0 : p.ineqConstraints j x = 0
        · rw [(hlinIneq j hj hj0).apply_add_smul, hj0, zero_add]
          exact mul_nonneg ht0.le (hvIneq j (p.mem_inter_activeSet_ineq_iff.mpr ⟨hj, hj0⟩))
        · exact (hinact t ht0.le htlt j (p.mem_sdiff_activeSet_iff.mpr ⟨hj, hj0⟩)).le
    have hsec : Tendsto (fun t : ℝ ↦ t⁻¹ • ((x + t • v) - x)) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : 0 < t)
      rw [add_sub_cancel_left, inv_smul_smul₀ ht.ne']
    exact VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi hfeas_ev hsec
  · let σ₀ : Finset ℕ := σ ∩ p.activeSet x
    have hdisj₀ : τ ∩ σ₀ = ∅ :=
      Finset.subset_empty.mp
        (p.eq_ineq_disjoint ▸ Finset.inter_subset_inter_left Finset.inter_subset_left)
    let p₀ : ConstrainedOptimizationProblem E τ σ₀ :=
      { domain := p.domain
        objective := p.objective
        eqConstraints := p.eqConstraints
        ineqConstraints := p.ineqConstraints
        eq_ineq_disjoint := hdisj₀ }
    have hsub : p.feasSet ⊆ p₀.feasSet := fun y hy ↦ by
      rcases p.mem_feasSet_iff.mp hy with ⟨hydom, hyEq, hyIneq⟩
      exact p₀.mem_feasSet_iff.mpr
        ⟨hydom, hyEq, fun j hj ↦ hyIneq j (Finset.mem_of_mem_inter_left hj)⟩
    have heq_lin : p₀.linearizedFeasibleDirections x = p.linearizedFeasibleDirections x := by
      have hinter : σ₀ ∩ p₀.activeSet x = σ ∩ p.activeSet x := by
        ext j
        rw [p₀.mem_inter_activeSet_ineq_iff, p.mem_inter_activeSet_ineq_iff]
        dsimp only [p₀]
        exact ⟨fun ⟨⟨hjσ, hj0⟩, _⟩ ↦ ⟨hjσ, hj0⟩, fun ⟨hjσ, hj0⟩ ↦ ⟨⟨hjσ, hj0⟩, hj0⟩⟩
      simp only [ConstrainedOptimizationProblem.linearizedFeasibleDirections_def, hinter, p₀]
    rw [← heq_lin]
    exact (tangentConeAt_mono hsub).trans
      (linearizedFeasibleDirections_contain_tangentCone (hsub xf)
        (fun i hi ↦ (hlinEq i hi).differentiable x)
        (fun j hj ↦
          let ⟨hjσ, hj0⟩ := p.mem_inter_activeSet_ineq_iff.mp hj
          (hlinIneq j hjσ hj0).differentiable x))

/-- Under `p.linearCQ x`, $C^1$ regularity at `x` of all inactive inequality constraints
`i ∈ σ \ p.activeSet x`, and `p.domain = Set.univ` at a feasible point `x ∈ p.feasSet`, the
linearized feasible direction cone `p.linearizedFeasibleDirections x` equals
`posTangentConeAt p.feasSet x`. -/
theorem linear_linearizedFeasibleDirections_eq_posTangentCone
    {p : ConstrainedOptimizationProblem E τ σ} {x : E} (xf : x ∈ p.feasSet)
    (conti : ∀ i ∈ σ \ p.activeSet x, ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints i) x)
    (hlin : p.linearCQ x) (hdomain : p.domain = univ) :
    p.linearizedFeasibleDirections x = posTangentConeAt p.feasSet x :=
  linearCQ_linearizedFeasibleDirections_eq_posTangentCone_of_continuousAt xf
    (fun i hi ↦ (conti i hi).continuousAt) hlin (hdomain.symm ▸ univ_mem)

/-- At a local minimizer `loc` of `p` with `p.domain = Set.univ`, differentiable objective, $C^1$
inactive inequality constraints, and `p.linearCQ loc`, `p.linearizedFeasibleDirections loc` has
empty intersection with `{d | ⟪gradient p.objective loc, d⟫_ℝ < 0}`. -/
theorem local_minima_linearizedFeasibleDirections_linearCQ_inter_empty
    {p : ConstrainedOptimizationProblem E τ σ} {loc : E} (hl : p.localMinima loc)
    (hf : DifferentiableAt ℝ p.objective loc)
    (conti : ∀ i ∈ σ \ p.activeSet loc, ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints i) loc)
    (hlin : p.linearCQ loc) (hdomain : p.domain = univ) :
    p.linearizedFeasibleDirections loc ∩ {d | ⟪gradient p.objective loc, d⟫_ℝ < 0} = ∅ := by
  rw [linear_linearizedFeasibleDirections_eq_posTangentCone (p.mem_feasSet_iff.mpr hl.1) conti hlin
    hdomain]
  exact local_minima_tangentCone_inter_empty p hl hf

/-- At a local minimizer `loc` of `p` with `p.domain = Set.univ`, differentiable objective, $C^1$
inactive inequality constraints, and `p.linearCQ loc`, there exists no linearized feasible direction
`d : E` satisfying `⟪gradient p.objective loc, d⟫_ℝ < 0`. -/
theorem local_minima_linearizedFeasibleDirections_linearCQ
    {p : ConstrainedOptimizationProblem E τ σ} {loc : E} (hl : p.localMinima loc)
    (hf : DifferentiableAt ℝ p.objective loc)
    (conti : ∀ i ∈ σ \ p.activeSet loc, ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints i) loc)
    (hlin : p.linearCQ loc) (hdomain : p.domain = univ) :
    ¬ ∃ d : E, (∀ i ∈ τ, ⟪gradient (p.eqConstraints i) loc, d⟫_ℝ = 0) ∧
      (∀ j ∈ σ ∩ p.activeSet loc, 0 ≤ ⟪gradient (p.ineqConstraints j) loc, d⟫_ℝ) ∧
      ⟪gradient p.objective loc, d⟫_ℝ < 0 := by
  have hempty := local_minima_linearizedFeasibleDirections_linearCQ_inter_empty hl hf conti hlin
    hdomain
  rw [Set.eq_empty_iff_forall_notMem] at hempty
  rintro ⟨d, hdEq, hdIneq, hdObj⟩
  exact hempty d ⟨p.mem_linearizedFeasibleDirections_iff.mpr ⟨hdEq, hdIneq⟩, hdObj⟩

end LinearCQTheorems

end Papers.arxiv_2503_18821
