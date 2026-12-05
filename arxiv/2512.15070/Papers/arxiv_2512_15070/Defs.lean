module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander While, Chen Chen, "QUBO
   Formulations for MIP Symmetry Detection", arXiv:2512.15070 (v1),
   https://arxiv.org/abs/2512.15070v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.IntegerProgramming.FormulationSymmetry
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Tactic.Linarith

/-!
# Mixed-Integer Programming Formulation Symmetry and Reasonable Equivalence Classes

Core definitions and foundational properties for mixed-integer linear programming (MIP) symmetry,
formulation symmetry, variable orbits, and reasonable variable/constraint permutation classes.

## Main declarations

- **MIP carrier, feasibility, and optimality**:
  `Papers.arxiv_2512_15070.MipProblem`,
  `Papers.arxiv_2512_15070.MipProblem.intCoordSet`,
  `Papers.arxiv_2512_15070.MipProblem.toLinearMIP`,
  `Papers.arxiv_2512_15070.MipProblem.feasibleSet`,
  `Papers.arxiv_2512_15070.MipProblem.feasibleSet_eq_inter`,
  `Papers.arxiv_2512_15070.MipProblem.IsFeasible`,
  `Papers.arxiv_2512_15070.MipProblem.objVal`,
  `Papers.arxiv_2512_15070.MipProblem.IsOptimal`.
- **MIP symmetry, formulation symmetry, and variable orbits**:
  `Papers.arxiv_2512_15070.MipProblem.IsMipSymmetry`,
  `Papers.arxiv_2512_15070.MipProblem.toLinearMIP_isMipSymmetry`,
  `Papers.arxiv_2512_15070.MipProblem.IsMipSymmetry.isOptimal_iff`,
  `Papers.arxiv_2512_15070.MipProblem.mipSymmetrySubgroup`,
  `Papers.arxiv_2512_15070.MipProblem.IsFormulationSymmetryPair`,
  `Papers.arxiv_2512_15070.MipProblem.image_intCoordSet_eq_iff`,
  `Papers.arxiv_2512_15070.MipProblem.isFormulationSymmetryPair_iff_matrix`,
  `Papers.arxiv_2512_15070.MipProblem.IsFormulationSymmetry`,
  `Papers.arxiv_2512_15070.MipProblem.formulationSymmetryPairSubgroup`,
  `Papers.arxiv_2512_15070.MipProblem.formulationSymmetrySubgroup`,
  `Papers.arxiv_2512_15070.MipProblem.IsFormulationSymmetryPair.isMipSymmetry`,
  `Papers.arxiv_2512_15070.MipProblem.IsFormulationSymmetry.isMipSymmetry`,
  `Papers.arxiv_2512_15070.MipProblem.isClassPermInvariant_of_forall_isFormulationSymmetry`,
  `Papers.arxiv_2512_15070.MipProblem.varOrbit`,
  `Papers.arxiv_2512_15070.MipProblem.varOrbit_subset_rVar`,
  `Papers.arxiv_2512_15070.MipProblem.mem_varOrbit_comm`,
  `Papers.arxiv_2512_15070.MipProblem.varOrbit_eq_of_mem`,
  `Papers.arxiv_2512_15070.MipProblem.coe_varOrbit_eq_mulAction_orbit`,
  `Papers.arxiv_2512_15070.exists_mixedInt_nontrivial_formulationSymmetry`.
- **Reasonable permutations and sparsity refinement**:
  `Papers.arxiv_2512_15070.MipProblem.rVarWith`,
  `Papers.arxiv_2512_15070.MipProblem.rVar`,
  `Papers.arxiv_2512_15070.MipProblem.rCon`,
  `Papers.arxiv_2512_15070.MipProblem.nu`,
  `Papers.arxiv_2512_15070.MipProblem.mu`,
  `Papers.arxiv_2512_15070.MipProblem.le_nu`,
  `Papers.arxiv_2512_15070.MipProblem.nu_le_sq`,
  `Papers.arxiv_2512_15070.MipProblem.le_mu`,
  `Papers.arxiv_2512_15070.MipProblem.mu_le_sq`,
  `Papers.arxiv_2512_15070.MipProblem.varSupportCard`,
  `Papers.arxiv_2512_15070.MipProblem.conSupportCard`,
  `Papers.arxiv_2512_15070.MipProblem.rVarRefined`,
  `Papers.arxiv_2512_15070.MipProblem.rConRefined`,
  `Papers.arxiv_2512_15070.MipProblem.rConRefined_subset_rCon`,
  `Papers.arxiv_2512_15070.MipProblem.IsFormulationSymmetryPair.mem_rConRefined`,
  `Papers.arxiv_2512_15070.exists_refined_rVar_rCon_nontrivial_symmetry`.

## Source correspondence

Formalizes Section 1, Section 1.2 (`\label{sec:symmetry}`, lines 86–102),
Section 2.1 (lines 106–134), and the bounds $n \le \nu \le n^2$ and $m \le \mu \le m^2$ of Section
2.2 (line 182) of `00ipco.tex` (`arXiv:2512.15070v1`).

## Formalization notes

- Section 1 (`00ipco.tex`, line 58) describes $A$ as an $n \times m$ matrix for $A x \le b$ with
  $x \in \mathbb{R}^n$ and $b \in \mathbb{R}^m$; `MipProblem.coeff` uses the dimensionally
  consistent type `Matrix (Fin m) (Fin n) ℝ`.
- Section 2.2 (`00ipco.tex`, line 182) writes $\nu = \sum_{j=1}^n |r(i)|$ and
  $\mu = \sum_{i=1}^m |r(j)|$ with swapped summation/argument indices; `MipProblem.nu` and
  `MipProblem.mu` sum `(P.rVar j).card` over `j` and `(P.rCon i).card` over `i`.
-/

public section

namespace Papers.arxiv_2512_15070

open scoped Matrix

/-! ### 1. Generic MIP carrier, feasible region, and optimality -/

/-- A mixed-integer linear programming problem
$\max \{c^T x : A x \le b, \; x \in \mathbb{Z}^p \times \mathbb{R}^{n-p}\}$ with `m` linear
constraints, `n` decision variables, and the first `numInt ≤ n` variables constrained to take
integer values. -/
@[ext]
structure MipProblem (m n : ℕ) where
  /-- Number `p ≤ n` of integer-constrained leading variables. -/
  numInt : ℕ
  /-- Upper bound ensuring `numInt ≤ n`. -/
  numInt_le : numInt ≤ n
  /-- Linear objective coefficient vector `c : Fin n → ℝ`. -/
  obj : Fin n → ℝ
  /-- Constraint coefficient matrix `A : Matrix (Fin m) (Fin n) ℝ`. -/
  coeff : Matrix (Fin m) (Fin n) ℝ
  /-- Constraint right-hand side vector `b : Fin m → ℝ`. -/
  rhs : Fin m → ℝ

namespace MipProblem

variable {m n : ℕ} (P : MipProblem m n)

/-- The set of variable indices constrained to take integer values: `{j : Fin n | j.1 < P.numInt}`.
-/
def intCoordSet : Set (Fin n) := {j : Fin n | j.1 < P.numInt}

lemma intCoordSet_def : P.intCoordSet = {j : Fin n | j.1 < P.numInt} := by rfl

@[simp, grind =]
lemma mem_intCoordSet_iff {j : Fin n} : j ∈ P.intCoordSet ↔ j.1 < P.numInt := Iff.rfl

/-- Canonical `Optimization.LinearMIP (Fin m) (Fin n)` view of `P`. -/
def toLinearMIP : Optimization.LinearMIP (Fin m) (Fin n) :=
  { c := P.obj, A := P.coeff, b := P.rhs, intVars := P.intCoordSet }

lemma toLinearMIP_def :
    P.toLinearMIP = { c := P.obj, A := P.coeff, b := P.rhs, intVars := P.intCoordSet } := by rfl

@[simp]
lemma toLinearMIP_c : P.toLinearMIP.c = P.obj := by rfl

@[simp]
lemma toLinearMIP_A : P.toLinearMIP.A = P.coeff := by rfl

@[simp]
lemma toLinearMIP_b : P.toLinearMIP.b = P.rhs := by rfl

@[simp]
lemma toLinearMIP_intVars : P.toLinearMIP.intVars = P.intCoordSet := by rfl

/-- The feasible region `{x : Fin n → ℝ | P.coeff *ᵥ x ≤ P.rhs ∧ ∀ j ∈ P.intCoordSet, x j ∈ ℤ}`,
defined as `P.toLinearMIP.feasibleSet`. -/
def feasibleSet : Set (Fin n → ℝ) := P.toLinearMIP.feasibleSet

lemma feasibleSet_def : P.feasibleSet = P.toLinearMIP.feasibleSet := by rfl

/-- `P.feasibleSet` is the intersection of the half-space polyhedron `{x | P.coeff *ᵥ x ≤ P.rhs}`
with `mixedIntPoints P.intCoordSet`. -/
theorem feasibleSet_eq_inter :
    P.feasibleSet = P.coeff.halfspacePolyhedron P.rhs ∩ mixedIntPoints P.intCoordSet :=
  P.toLinearMIP.feasibleSet_eq_inter

@[simp, grind =]
lemma mem_feasibleSet_iff {x : Fin n → ℝ} :
    x ∈ P.feasibleSet ↔
      P.coeff *ᵥ x ≤ P.rhs ∧ ∀ j : Fin n, j.1 < P.numInt → ∃ z : ℤ, (z : ℝ) = x j :=
  Iff.rfl

/-- Feasibility predicate `x ∈ P.feasibleSet`. -/
def IsFeasible (x : Fin n → ℝ) : Prop := x ∈ P.feasibleSet

lemma isFeasible_def (x : Fin n → ℝ) : P.IsFeasible x = (x ∈ P.feasibleSet) := by rfl

@[simp, grind =]
lemma isFeasible_iff {x : Fin n → ℝ} : P.IsFeasible x ↔ x ∈ P.feasibleSet := Iff.rfl

/-- Linear objective value $c^T x = \mathrm{P.obj} \cdot x$. -/
def objVal (x : Fin n → ℝ) : ℝ := P.obj ⬝ᵥ x

lemma objVal_def (x : Fin n → ℝ) : P.objVal x = P.obj ⬝ᵥ x := by rfl

@[simp, grind =]
lemma objVal_apply (x : Fin n → ℝ) : P.objVal x = P.obj ⬝ᵥ x := by rfl

/-- Global maximization optimality predicate for `P`: `x` is feasible and attains at least the
objective value of every feasible point. -/
def IsOptimal (x : Fin n → ℝ) : Prop :=
  x ∈ P.feasibleSet ∧ ∀ y ∈ P.feasibleSet, P.objVal y ≤ P.objVal x

lemma isOptimal_def (x : Fin n → ℝ) :
    P.IsOptimal x = (x ∈ P.feasibleSet ∧ ∀ y ∈ P.feasibleSet, P.objVal y ≤ P.objVal x) := by rfl

@[simp, grind =]
lemma isOptimal_iff {x : Fin n → ℝ} :
    P.IsOptimal x ↔ x ∈ P.feasibleSet ∧ ∀ y ∈ P.feasibleSet, P.objVal y ≤ P.objVal x := Iff.rfl

/-! ### 2. MIP symmetry and formulation symmetry -/

/-- A variable permutation `π` is a MIP symmetry if it preserves the feasible region and leaves
the objective value unchanged on all feasible points. -/
def IsMipSymmetry (π : Equiv.Perm (Fin n)) : Prop :=
  (∀ x : Fin n → ℝ, x ∘ π ∈ P.feasibleSet ↔ x ∈ P.feasibleSet) ∧
    ∀ x : Fin n → ℝ, x ∈ P.feasibleSet → P.objVal (x ∘ π) = P.objVal x

lemma isMipSymmetry_def (π : Equiv.Perm (Fin n)) :
    P.IsMipSymmetry π =
      ((∀ x : Fin n → ℝ, x ∘ π ∈ P.feasibleSet ↔ x ∈ P.feasibleSet) ∧
        ∀ x : Fin n → ℝ, x ∈ P.feasibleSet → P.objVal (x ∘ π) = P.objVal x) := by rfl

@[simp, grind =]
lemma isMipSymmetry_iff {π : Equiv.Perm (Fin n)} :
    P.IsMipSymmetry π ↔
      (∀ x : Fin n → ℝ, x ∘ π ∈ P.feasibleSet ↔ x ∈ P.feasibleSet) ∧
        ∀ x : Fin n → ℝ, x ∈ P.feasibleSet → P.objVal (x ∘ π) = P.objVal x := Iff.rfl

/-- Every MIP symmetry preserves optimal solutions of `P`. -/
theorem IsMipSymmetry.isOptimal_iff {P : MipProblem m n} {π : Equiv.Perm (Fin n)}
    (h : P.IsMipSymmetry π) (x : Fin n → ℝ) :
    P.IsOptimal (x ∘ π) ↔ P.IsOptimal x := by
  rw [MipProblem.isOptimal_iff, MipProblem.isOptimal_iff]
  refine ⟨fun ⟨hxπ, hmax⟩ ↦ ?_, fun ⟨hx, hmax⟩ ↦ ?_⟩
  · have hx : x ∈ P.feasibleSet := (h.1 x).mp hxπ
    exact ⟨hx, fun y hy ↦ (hmax y hy).trans_eq (h.2 x hx)⟩
  · exact ⟨(h.1 x).mpr hx, fun y hy ↦ (hmax y hy).trans_eq (h.2 x hx).symm⟩

/-- The subgroup of MIP variable symmetries of `P`. -/
def mipSymmetrySubgroup : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {π | P.IsMipSymmetry π}
  one_mem' := ⟨fun _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩
  mul_mem' {π₁ π₂} h₁ h₂ := by
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · calc x ∘ ⇑(π₁ * π₂) ∈ P.feasibleSet
          ↔ (x ∘ ⇑π₁) ∘ ⇑π₂ ∈ P.feasibleSet := Iff.rfl
        _ ↔ x ∘ ⇑π₁ ∈ P.feasibleSet := h₂.1 (x ∘ ⇑π₁)
        _ ↔ x ∈ P.feasibleSet := h₁.1 x
    · have hx₁ : x ∘ ⇑π₁ ∈ P.feasibleSet := (h₁.1 x).mpr hx
      calc P.objVal (x ∘ ⇑(π₁ * π₂)) = P.objVal ((x ∘ ⇑π₁) ∘ ⇑π₂) := rfl
        _ = P.objVal (x ∘ ⇑π₁) := h₂.2 (x ∘ ⇑π₁) hx₁
        _ = P.objVal x := h₁.2 x hx
  inv_mem' {π} h := by
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · have hback : (x ∘ ⇑π⁻¹) ∘ ⇑π ∈ P.feasibleSet ↔ x ∘ ⇑π⁻¹ ∈ P.feasibleSet := h.1 (x ∘ ⇑π⁻¹)
      have hcomp : (x ∘ ⇑π⁻¹) ∘ ⇑π = x := by ext j; simp
      rwa [hcomp, iff_comm] at hback
    · have hxinv : x ∘ ⇑π⁻¹ ∈ P.feasibleSet := by
        have hback := (h.1 (x ∘ ⇑π⁻¹)).mp
        have hcomp : (x ∘ ⇑π⁻¹) ∘ ⇑π = x := by ext j; simp
        exact hback (by rwa [hcomp])
      have heq := h.2 (x ∘ ⇑π⁻¹) hxinv
      have hcomp : (x ∘ ⇑π⁻¹) ∘ ⇑π = x := by ext j; simp
      rw [hcomp] at heq
      exact heq.symm

@[simp, grind =]
lemma mem_mipSymmetrySubgroup_iff {π : Equiv.Perm (Fin n)} :
    π ∈ P.mipSymmetrySubgroup ↔ P.IsMipSymmetry π := Iff.rfl

/-- Every `Optimization.LinearMIP.IsSymmetry` of `P.toLinearMIP` restricts to a `MipProblem`
MIP symmetry of `P` on `P.feasibleSet`. -/
theorem toLinearMIP_isMipSymmetry {P : MipProblem m n} {π : Equiv.Perm (Fin n)}
    (h : P.toLinearMIP.IsSymmetry π) : P.IsMipSymmetry π := by
  have hcomp : ∀ x : Fin n → ℝ, Optimization.vecPerm π (x ∘ π) = x := fun x ↦ by
    ext j; simp
  refine (P.isMipSymmetry_iff).mpr ⟨fun x ↦ ?_, fun x _ ↦ ?_⟩
  · have hfeas := (Optimization.LinearMIP.isSymmetry_iff.mp h).2 (x ∘ π)
    rw [hcomp x, ← Optimization.LinearMIP.mem_feasibleSet_iff,
      ← Optimization.LinearMIP.mem_feasibleSet_iff, ← P.feasibleSet_def] at hfeas
    exact hfeas
  · have hobj := (Optimization.LinearMIP.isSymmetry_iff.mp h).1 (x ∘ π)
    rw [hcomp x, P.toLinearMIP_c, ← P.objVal_apply, ← P.objVal_apply] at hobj
    exact hobj

/-- A pair `(π, σ)` of variable and constraint permutations is a formulation symmetry pair of `P`
when `π` preserves the integer variable index set, `P.obj ∘ π = P.obj`, `P.rhs ∘ σ = P.rhs`, and
`P.coeff (σ i) (π j) = P.coeff i j` for all `i, j`. -/
def IsFormulationSymmetryPair (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)) : Prop :=
  (∀ j : Fin n, (π j).1 < P.numInt ↔ j.1 < P.numInt) ∧
    (P.obj ∘ π = P.obj) ∧
    (P.rhs ∘ σ = P.rhs) ∧
    ∀ i j, P.coeff (σ i) (π j) = P.coeff i j

lemma isFormulationSymmetryPair_def (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)) :
    P.IsFormulationSymmetryPair π σ =
      ((∀ j : Fin n, (π j).1 < P.numInt ↔ j.1 < P.numInt) ∧
        (P.obj ∘ π = P.obj) ∧
        (P.rhs ∘ σ = P.rhs) ∧
        ∀ i j, P.coeff (σ i) (π j) = P.coeff i j) := by rfl

@[simp, grind =]
lemma isFormulationSymmetryPair_iff {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin m)} :
    P.IsFormulationSymmetryPair π σ ↔
      (∀ j : Fin n, (π j).1 < P.numInt ↔ j.1 < P.numInt) ∧
        (P.obj ∘ π = P.obj) ∧
        (P.rhs ∘ σ = P.rhs) ∧
        ∀ i j, P.coeff (σ i) (π j) = P.coeff i j := Iff.rfl

/-- Set-image characterization `⇑π '' P.intCoordSet = P.intCoordSet` of integer-coordinate
invariance. -/
theorem image_intCoordSet_eq_iff (π : Equiv.Perm (Fin n)) :
    ⇑π '' P.intCoordSet = P.intCoordSet ↔
      ∀ j : Fin n, (π j).1 < P.numInt ↔ j.1 < P.numInt := by
  constructor
  · intro h j; refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
    · have hmem : π j ∈ ⇑π '' P.intCoordSet := by rw [h]; simpa using hj
      rcases hmem with ⟨k, hk, hkj⟩
      exact (π.injective hkj) ▸ hk
    · have hmem : π j ∈ ⇑π '' P.intCoordSet := ⟨j, hj, rfl⟩
      rw [h] at hmem; exact hmem
  · intro h; ext j; simp only [Set.mem_image, mem_intCoordSet_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact (h k).mpr hk
    · intro hj; exact ⟨π.symm j, (h (π.symm j)).mp (by simpa using hj), by simp⟩

private lemma permMatrix_mul_coeff_mul_transpose_permMatrix
    (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) (i : Fin m) (j : Fin n) :
    (σ.permMatrix ℝ * P.coeff * (π.permMatrix ℝ)ᵀ) i j = P.coeff (σ i) (π j) := by
  have hL : (σ.permMatrix ℝ * P.coeff) i (π j) = P.coeff (σ i) (π j) := by
    rw [Matrix.mul_apply]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin n,
      (σ.permMatrix ℝ * P.coeff) i k * (π.permMatrix ℝ)ᵀ k j =
        if k = π j then (σ.permMatrix ℝ * P.coeff) i k else 0 := fun k ↦ by
    simp [Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, eq_comm]
  simp_rw [hterm]
  simp [Finset.sum_ite_eq', Finset.mem_univ, hL]

/-- Matrix form of `IsFormulationSymmetryPair`: equivalence with the permutation-matrix equations
`π.permMatrix ℝ *ᵥ P.obj = P.obj`, `σ.permMatrix ℝ *ᵥ P.rhs = P.rhs`,
`σ.permMatrix ℝ * P.coeff * (π.permMatrix ℝ)ᵀ = P.coeff`, and
`⇑π '' P.intCoordSet = P.intCoordSet`. -/
theorem isFormulationSymmetryPair_iff_matrix
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)) :
    P.IsFormulationSymmetryPair π σ ↔
      ⇑π '' P.intCoordSet = P.intCoordSet ∧
        π.permMatrix ℝ *ᵥ P.obj = P.obj ∧
        σ.permMatrix ℝ *ᵥ P.rhs = P.rhs ∧
        σ.permMatrix ℝ * P.coeff * (π.permMatrix ℝ)ᵀ = P.coeff := by
  rw [isFormulationSymmetryPair_iff, ← image_intCoordSet_eq_iff,
    Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [P.permMatrix_mul_coeff_mul_transpose_permMatrix σ π i j]

/-- A variable permutation `π` is a formulation symmetry of `P` if it is a formulation symmetry of
`P.toLinearMIP`. -/
def IsFormulationSymmetry (π : Equiv.Perm (Fin n)) : Prop :=
  P.toLinearMIP.IsFormulationSymmetry π

lemma isFormulationSymmetry_def (π : Equiv.Perm (Fin n)) :
    P.IsFormulationSymmetry π = P.toLinearMIP.IsFormulationSymmetry π := by rfl

@[simp, grind =]
lemma isFormulationSymmetry_iff {π : Equiv.Perm (Fin n)} :
    P.IsFormulationSymmetry π ↔ ∃ σ : Equiv.Perm (Fin m), P.IsFormulationSymmetryPair π σ := by
  rw [isFormulationSymmetry_def, Optimization.LinearMIP.isFormulationSymmetry_iff]
  simp only [toLinearMIP_intVars, toLinearMIP_c, toLinearMIP_b, toLinearMIP_A,
    mem_intCoordSet_iff, Optimization.vecPerm_comp_eq, isFormulationSymmetryPair_iff]
  have hObjEq : (P.obj ∘ ⇑(π⁻¹ : Equiv.Perm (Fin n)).symm) = (P.obj ∘ ⇑π) := by
    rw [Equiv.Perm.inv_def, Equiv.symm_symm]
  rw [hObjEq]
  constructor
  · rintro ⟨hInt, ρ, hc', hb', hA'⟩
    refine ⟨ρ.symm, fun j ↦ (hInt j).symm, hc', hb', fun i j ↦ ?_⟩
    have hm := hA' (ρ.symm i) (π j)
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hm
    exact hm.symm
  · rintro ⟨σ, hInt, hObj, hRhs, hMat⟩
    refine ⟨fun j ↦ (hInt j).symm, σ.symm, hObj, hRhs, fun i j ↦ ?_⟩
    have hm := hMat (σ.symm i) (π.symm j)
    simp only [Equiv.apply_symm_apply] at hm
    exact hm.symm

/-- The subgroup of formulation symmetry pairs `(π, σ)` of `P`. -/
def formulationSymmetryPairSubgroup : Subgroup (Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) where
  carrier := {p | P.IsFormulationSymmetryPair p.1 p.2}
  one_mem' := ⟨fun _ ↦ Iff.rfl, rfl, rfl, fun _ _ ↦ rfl⟩
  mul_mem' {p₁ p₂} h₁ h₂ := by
    rcases h₁ with ⟨hInt₁, hObj₁, hRhs₁, hMat₁⟩
    rcases h₂ with ⟨hInt₂, hObj₂, hRhs₂, hMat₂⟩
    refine ⟨fun j ↦ (hInt₁ (p₂.1 j)).trans (hInt₂ j), ?_, ?_, fun i j ↦ ?_⟩
    · ext j
      have hO₁ : ∀ k, P.obj (p₁.1 k) = P.obj k := congrFun hObj₁
      have hO₂ : ∀ k, P.obj (p₂.1 k) = P.obj k := congrFun hObj₂
      simp only [Function.comp_apply, Prod.fst_mul, Equiv.Perm.mul_apply, hO₁, hO₂]
    · ext i
      have hR₁ : ∀ k, P.rhs (p₁.2 k) = P.rhs k := congrFun hRhs₁
      have hR₂ : ∀ k, P.rhs (p₂.2 k) = P.rhs k := congrFun hRhs₂
      simp only [Function.comp_apply, Prod.snd_mul, Equiv.Perm.mul_apply, hR₁, hR₂]
    · change P.coeff ((p₁.2 * p₂.2) i) ((p₁.1 * p₂.1) j) = P.coeff i j
      simp only [Equiv.Perm.mul_apply]
      rw [hMat₁ (p₂.2 i) (p₂.1 j), hMat₂ i j]
  inv_mem' {p} h := by
    rcases h with ⟨hInt, hObj, hRhs, hMat⟩
    refine ⟨fun j ↦ (hInt (p.1⁻¹ j)).symm.trans (by simp), ?_, ?_, fun i j ↦ ?_⟩
    · ext j; simp only [Function.comp_apply]
      exact (congrFun hObj (p.1⁻¹ j)).symm.trans (by simp)
    · ext i; simp only [Function.comp_apply]
      exact (congrFun hRhs (p.2⁻¹ i)).symm.trans (by simp)
    · have hm := hMat (p.2⁻¹ i) (p.1⁻¹ j)
      simpa using hm.symm

@[simp, grind =]
lemma mem_formulationSymmetryPairSubgroup_iff {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin m)} :
    p ∈ P.formulationSymmetryPairSubgroup ↔ P.IsFormulationSymmetryPair p.1 p.2 := Iff.rfl

/-- The subgroup of variable formulation symmetries of `P`, defined directly as
`P.toLinearMIP.formulationSymmetrySubgroup`. -/
def formulationSymmetrySubgroup : Subgroup (Equiv.Perm (Fin n)) :=
  P.toLinearMIP.formulationSymmetrySubgroup

@[simp, grind =]
lemma mem_formulationSymmetrySubgroup_iff {π : Equiv.Perm (Fin n)} :
    π ∈ P.formulationSymmetrySubgroup ↔ P.IsFormulationSymmetry π :=
  Iff.rfl

/-- Every formulation symmetry of `P` is a MIP symmetry of `P`. -/
theorem IsFormulationSymmetry.isMipSymmetry {P : MipProblem m n} {π : Equiv.Perm (Fin n)}
    (h : P.IsFormulationSymmetry π) : P.IsMipSymmetry π :=
  toLinearMIP_isMipSymmetry (Optimization.LinearMIP.IsFormulationSymmetry.isSymmetry h)

/-- Every formulation symmetry pair preserves linear constraint satisfaction, mixed-integer
feasibility, and the linear objective value everywhere, and hence induces a MIP symmetry. -/
theorem IsFormulationSymmetryPair.isMipSymmetry {P : MipProblem m n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin m)}
    (h : P.IsFormulationSymmetryPair π σ) : P.IsMipSymmetry π :=
  IsFormulationSymmetry.isMipSymmetry (P.isFormulationSymmetry_iff.mpr ⟨σ, h⟩)

/-- Formulation symmetries induce `Optimization.IsClassPermInvariant` whenever every
class-preserving permutation is a formulation symmetry, enabling orbit symmetry-breaking. -/
theorem isClassPermInvariant_of_forall_isFormulationSymmetry {κ : Type*} (cls : Fin n → κ)
    (hCls : ∀ π : Equiv.Perm (Fin n), Optimization.IsClassPreservingPerm cls π →
      P.IsFormulationSymmetry π) :
    Optimization.IsClassPermInvariant cls (· ∈ P.feasibleSet) P.objVal := by
  intro u π hπ
  have hm := (hCls π hπ).isMipSymmetry
  refine ⟨hm.1 u, ?_⟩
  obtain ⟨_, _, hObj, _, _⟩ := P.isFormulationSymmetry_iff.mp (hCls π hπ)
  have hO : ∀ j, P.obj (π j) = P.obj j := congrFun hObj
  simp only [objVal_apply, dotProduct, Function.comp_apply]
  calc ∑ j, P.obj j * u (π j)
      = ∑ j, P.obj (π j) * u (π j) := Finset.sum_congr rfl fun j _ ↦ by rw [hO j]
    _ = ∑ j, P.obj j * u j := Equiv.sum_comp π fun j ↦ P.obj j * u j

/-! ### 3. Reasonable permutations, variable orbits, and sparsity refinement -/

/-- Equivalence class of variable indices matching `j` under a general attribute map
`key : Fin n → κ`. -/
noncomputable def rVarWith {κ : Type*} (key : Fin n → κ) (j : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j' ↦ key j' = key j) (Classical.decPred _) Finset.univ

lemma rVarWith_def {κ : Type*} (key : Fin n → κ) (j : Fin n) :
    rVarWith key j = @Finset.filter (Fin n) (fun j' ↦ key j' = key j)
      (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_rVarWith_iff {κ : Type*} {key : Fin n → κ} {j j' : Fin n} :
    j' ∈ rVarWith key j ↔ key j' = key j := by
  simp [rVarWith]

/-- Base variable attribute key `(decide (j.1 < P.numInt), P.obj j)` classifying integrality domain
and objective coefficient. -/
def varClassKey (j : Fin n) : Bool × ℝ := (decide (j.1 < P.numInt), P.obj j)

lemma varClassKey_def (j : Fin n) :
    P.varClassKey j = (decide (j.1 < P.numInt), P.obj j) := by rfl

@[simp, grind =]
lemma varClassKey_apply (j : Fin n) :
    P.varClassKey j = (decide (j.1 < P.numInt), P.obj j) := by rfl

/-- The set `r(j)` of variables that can be reasonably permuted with variable `x_j` (matching
integrality domain and objective coefficient). -/
noncomputable def rVar (j : Fin n) : Finset (Fin n) := rVarWith P.varClassKey j

lemma rVar_def (j : Fin n) : P.rVar j = rVarWith P.varClassKey j := by rfl

@[simp, grind =]
lemma mem_rVar_iff {j j' : Fin n} :
    j' ∈ P.rVar j ↔ ((j'.1 < P.numInt ↔ j.1 < P.numInt) ∧ P.obj j' = P.obj j) := by
  simp [rVar, varClassKey]

lemma mem_rVar_self (j : Fin n) : j ∈ P.rVar j := by simp

lemma mem_rVar_comm {j j' : Fin n} : j' ∈ P.rVar j ↔ j ∈ P.rVar j' := by
  simp only [mem_rVar_iff, eq_comm, iff_comm]

lemma rVar_eq_of_mem {j j' : Fin n} (h : j' ∈ P.rVar j) : P.rVar j' = P.rVar j := by
  ext k; rw [mem_rVar_iff] at h; simp only [mem_rVar_iff, h]

/-- Base constraint attribute key `P.rhs i` classifying right-hand constants. -/
def conClassKey (i : Fin m) : ℝ := P.rhs i

lemma conClassKey_def (i : Fin m) : P.conClassKey i = P.rhs i := by rfl

@[simp, grind =]
lemma conClassKey_apply (i : Fin m) : P.conClassKey i = P.rhs i := by rfl

/-- The set `r(i)` of constraints that can be reasonably permuted with constraint `i` (matching
right-hand constant `P.rhs`). -/
noncomputable def rCon (i : Fin m) : Finset (Fin m) := rVarWith P.conClassKey i

lemma rCon_def (i : Fin m) : P.rCon i = rVarWith P.conClassKey i := by rfl

@[simp, grind =]
lemma mem_rCon_iff {i i' : Fin m} : i' ∈ P.rCon i ↔ P.rhs i' = P.rhs i := by
  simp [rCon, conClassKey]

lemma mem_rCon_self (i : Fin m) : i ∈ P.rCon i := by simp

lemma mem_rCon_comm {i i' : Fin m} : i' ∈ P.rCon i ↔ i ∈ P.rCon i' := by
  simp only [mem_rCon_iff, eq_comm]

lemma rCon_eq_of_mem {i i' : Fin m} (h : i' ∈ P.rCon i) : P.rCon i' = P.rCon i := by
  ext k; rw [mem_rCon_iff] at h; simp only [mem_rCon_iff, h]

/-- Formulation symmetries map every variable `j` inside `P.rVar j`. -/
theorem IsFormulationSymmetryPair.mem_rVar {P : MipProblem m n} {π : Equiv.Perm (Fin n)}
    {σ : Equiv.Perm (Fin m)} (h : P.IsFormulationSymmetryPair π σ) (j : Fin n) :
    π j ∈ P.rVar j := by
  rw [MipProblem.mem_rVar_iff]
  exact ⟨h.1 j, congrFun h.2.1 j⟩

/-- Formulation symmetries map every constraint `i` inside `P.rCon i`. -/
theorem IsFormulationSymmetryPair.mem_rCon {P : MipProblem m n} {π : Equiv.Perm (Fin n)}
    {σ : Equiv.Perm (Fin m)} (h : P.IsFormulationSymmetryPair π σ) (i : Fin m) :
    σ i ∈ P.rCon i := by
  rw [MipProblem.mem_rCon_iff]
  exact congrFun h.2.2.1 i

/-- Orbit of variable `j` under the formulation symmetry group `P.formulationSymmetrySubgroup`. -/
noncomputable def varOrbit (j : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j' ↦ ∃ π : Equiv.Perm (Fin n), P.IsFormulationSymmetry π ∧ π j = j')
    (Classical.decPred _) Finset.univ

lemma varOrbit_def (j : Fin n) : P.varOrbit j =
    @Finset.filter (Fin n)
      (fun j' ↦ ∃ π : Equiv.Perm (Fin n), P.IsFormulationSymmetry π ∧ π j = j')
      (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_varOrbit_iff {j j' : Fin n} :
    j' ∈ P.varOrbit j ↔ ∃ π : Equiv.Perm (Fin n), P.IsFormulationSymmetry π ∧ π j = j' := by
  simp [varOrbit]

/-- Every variable belongs to its own formulation symmetry orbit. -/
theorem self_mem_varOrbit (j : Fin n) : j ∈ P.varOrbit j :=
  P.mem_varOrbit_iff.mpr ⟨1, Optimization.LinearMIP.isFormulationSymmetry_one P.toLinearMIP, rfl⟩

/-- Every formulation symmetry orbit `P.varOrbit j` is contained in the reasonable variable class
`P.rVar j`. -/
theorem varOrbit_subset_rVar (j : Fin n) : P.varOrbit j ⊆ P.rVar j := by
  intro j' hj'
  obtain ⟨π, hSym, rfl⟩ := P.mem_varOrbit_iff.mp hj'
  obtain ⟨σ, hPair⟩ := P.isFormulationSymmetry_iff.mp hSym
  exact hPair.mem_rVar j

/-- Membership in formulation symmetry variable orbits is symmetric. -/
theorem mem_varOrbit_comm {j j' : Fin n} : j' ∈ P.varOrbit j ↔ j ∈ P.varOrbit j' := by
  suffices hsub : ∀ a b : Fin n, b ∈ P.varOrbit a → a ∈ P.varOrbit b from
    ⟨hsub j j', hsub j' j⟩
  intro a b hab
  obtain ⟨π, hπ, rfl⟩ := P.mem_varOrbit_iff.mp hab
  have hinv : P.IsFormulationSymmetry π⁻¹ :=
    P.mem_formulationSymmetrySubgroup_iff.mp
      (P.formulationSymmetrySubgroup.inv_mem (P.mem_formulationSymmetrySubgroup_iff.mpr hπ))
  exact P.mem_varOrbit_iff.mpr ⟨π⁻¹, hinv, by simp⟩

/-- Any two variables in the same formulation symmetry orbit have the same orbit. -/
theorem varOrbit_eq_of_mem {j j' : Fin n} (h : j' ∈ P.varOrbit j) :
    P.varOrbit j' = P.varOrbit j := by
  suffices hsub : ∀ a b : Fin n, b ∈ P.varOrbit a → P.varOrbit b ⊆ P.varOrbit a from
    Finset.Subset.antisymm (hsub j j' h) (hsub j' j (P.mem_varOrbit_comm.mp h))
  intro a b hab k hbk
  obtain ⟨π₁, hπ₁, rfl⟩ := P.mem_varOrbit_iff.mp hab
  obtain ⟨π₂, hπ₂, rfl⟩ := P.mem_varOrbit_iff.mp hbk
  have hmul : P.IsFormulationSymmetry (π₂ * π₁) :=
    P.mem_formulationSymmetrySubgroup_iff.mp
      (P.formulationSymmetrySubgroup.mul_mem
        (P.mem_formulationSymmetrySubgroup_iff.mpr hπ₂)
        (P.mem_formulationSymmetrySubgroup_iff.mpr hπ₁))
  exact P.mem_varOrbit_iff.mpr ⟨π₂ * π₁, hmul, rfl⟩

/-- The finite orbit `P.varOrbit j` coincides as a set with the `MulAction.orbit` of
`P.formulationSymmetrySubgroup` on `Fin n`. -/
theorem coe_varOrbit_eq_mulAction_orbit (j : Fin n) :
    (P.varOrbit j : Set (Fin n)) = MulAction.orbit P.formulationSymmetrySubgroup j := by
  ext j'
  rw [Finset.mem_coe, P.mem_varOrbit_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨π, hπ, rfl⟩
    exact ⟨⟨π, P.mem_formulationSymmetrySubgroup_iff.mpr hπ⟩, rfl⟩
  · rintro ⟨⟨π, hπ⟩, rfl⟩
    exact ⟨π, P.mem_formulationSymmetrySubgroup_iff.mp hπ, rfl⟩

/-- Total number `ν = ∑ j, |rVar P j|` of entries in the reasonable variable set `Π`. -/
noncomputable def nu : ℕ := ∑ j : Fin n, (P.rVar j).card

lemma nu_def : P.nu = ∑ j : Fin n, (P.rVar j).card := by rfl

/-- Total number `μ = ∑ i, |rCon P i|` of entries in the reasonable constraint set `Σ`. -/
noncomputable def mu : ℕ := ∑ i : Fin m, (P.rCon i).card

lemma mu_def : P.mu = ∑ i : Fin m, (P.rCon i).card := by rfl

/-- Lower bound `n ≤ ν` on the size of the reasonable variable set `Π`. -/
theorem le_nu : n ≤ P.nu := by
  calc n = ∑ _ : Fin n, 1 := by simp
    _ ≤ ∑ j : Fin n, (P.rVar j).card :=
      Finset.sum_le_sum fun j _ ↦ Finset.card_pos.mpr ⟨j, P.mem_rVar_self j⟩

/-- Upper bound `ν ≤ n^2` on the size of the reasonable variable set `Π`. -/
theorem nu_le_sq : P.nu ≤ n * n := by
  calc ∑ j : Fin n, (P.rVar j).card ≤ ∑ _ : Fin n, n :=
        Finset.sum_le_sum fun j _ ↦ by simpa using (P.rVar j).card_le_univ
    _ = n * n := by simp

/-- Lower bound `m ≤ μ` on the size of the reasonable constraint set `Σ`. -/
theorem le_mu : m ≤ P.mu := by
  calc m = ∑ _ : Fin m, 1 := by simp
    _ ≤ ∑ i : Fin m, (P.rCon i).card :=
      Finset.sum_le_sum fun i _ ↦ Finset.card_pos.mpr ⟨i, P.mem_rCon_self i⟩

/-- Upper bound `μ ≤ m^2` on the size of the reasonable constraint set `Σ`. -/
theorem mu_le_sq : P.mu ≤ m * m := by
  calc ∑ i : Fin m, (P.rCon i).card ≤ ∑ _ : Fin m, m :=
        Finset.sum_le_sum fun i _ ↦ by simpa using (P.rCon i).card_le_univ
    _ = m * m := by simp

/-- Number of constraints in which variable `x_j` appears with a nonzero coefficient. -/
noncomputable def varSupportCard (j : Fin n) : ℕ :=
  (@Finset.filter (Fin m) (fun i : Fin m ↦ P.coeff i j ≠ 0)
    (Classical.decPred _) Finset.univ).card

lemma varSupportCard_def (j : Fin n) : P.varSupportCard j =
    (@Finset.filter (Fin m) (fun i : Fin m ↦ P.coeff i j ≠ 0)
      (Classical.decPred _) Finset.univ).card := by rfl

/-- Number of variables appearing in constraint `i` with a nonzero coefficient. -/
noncomputable def conSupportCard (i : Fin m) : ℕ :=
  (@Finset.filter (Fin n) (fun j : Fin n ↦ P.coeff i j ≠ 0)
    (Classical.decPred _) Finset.univ).card

lemma conSupportCard_def (i : Fin m) : P.conSupportCard i =
    (@Finset.filter (Fin n) (fun j : Fin n ↦ P.coeff i j ≠ 0)
      (Classical.decPred _) Finset.univ).card := by rfl

/-- Every formulation symmetry preserves the variable nonzero count `P.varSupportCard`. -/
theorem IsFormulationSymmetryPair.varSupportCard_perm {P : MipProblem m n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin m)}
    (h : P.IsFormulationSymmetryPair π σ) (j : Fin n) :
    P.varSupportCard (π j) = P.varSupportCard j := by
  rw [eq_comm]
  simp only [varSupportCard]
  refine Finset.card_bij (fun i _ ↦ σ i) ?_ (fun a _ b _ hab ↦ σ.injective hab) ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rwa [h.2.2.2 i j]
  · intro i' hi'
    refine ⟨σ.symm i', ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
    rw [← h.2.2.2 (σ.symm i') j, Equiv.apply_symm_apply]
    exact hi'

/-- Every formulation symmetry preserves the constraint nonzero count `P.conSupportCard`. -/
theorem IsFormulationSymmetryPair.conSupportCard_perm {P : MipProblem m n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin m)}
    (h : P.IsFormulationSymmetryPair π σ) (i : Fin m) :
    P.conSupportCard (σ i) = P.conSupportCard i := by
  rw [eq_comm]
  simp only [conSupportCard]
  refine Finset.card_bij (fun j _ ↦ π j) ?_ (fun a _ b _ hab ↦ π.injective hab) ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rwa [h.2.2.2 i j]
  · intro j' hj'
    refine ⟨π.symm j', ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
    rw [← h.2.2.2 i (π.symm j'), Equiv.apply_symm_apply]
    exact hj'

/-- Sparsity-refined variable reasonable set incorporating `P.varSupportCard` and optional extra
variable metadata `attr` (such as variable bounds or column weights). -/
noncomputable def rVarRefined {κ : Type*} (attr : Fin n → κ) (j : Fin n) : Finset (Fin n) :=
  rVarWith (fun t ↦ (P.varClassKey t, P.varSupportCard t, attr t)) j

lemma rVarRefined_def {κ : Type*} (attr : Fin n → κ) (j : Fin n) :
    P.rVarRefined attr j =
      rVarWith (fun t ↦ (P.varClassKey t, P.varSupportCard t, attr t)) j := by rfl

@[simp, grind =]
lemma mem_rVarRefined_iff {κ : Type*} {attr : Fin n → κ} {j j' : Fin n} :
    j' ∈ P.rVarRefined attr j ↔
      P.varClassKey j' = P.varClassKey j ∧
        P.varSupportCard j' = P.varSupportCard j ∧
        attr j' = attr j := by
  simp [rVarRefined, Prod.ext_iff]

/-- Sparsity-refined constraint reasonable set incorporating `P.conSupportCard` and optional
extra constraint metadata `attr` (such as constraint sense). -/
noncomputable def rConRefined {κ : Type*} (attr : Fin m → κ) (i : Fin m) : Finset (Fin m) :=
  rVarWith (fun t ↦ (P.conClassKey t, P.conSupportCard t, attr t)) i

lemma rConRefined_def {κ : Type*} (attr : Fin m → κ) (i : Fin m) :
    P.rConRefined attr i =
      rVarWith (fun t ↦ (P.conClassKey t, P.conSupportCard t, attr t)) i := by rfl

@[simp, grind =]
lemma mem_rConRefined_iff {κ : Type*} {attr : Fin m → κ} {i i' : Fin m} :
    i' ∈ P.rConRefined attr i ↔
      P.conClassKey i' = P.conClassKey i ∧
        P.conSupportCard i' = P.conSupportCard i ∧
        attr i' = attr i := by
  simp [rConRefined, Prod.ext_iff]

/-- Sparsity refinement shrinks reasonable variable equivalence classes while retaining all
attribute-preserving formulation symmetries. -/
theorem rVarRefined_subset_rVar {κ : Type*} (attr : Fin n → κ) (j : Fin n) :
    P.rVarRefined attr j ⊆ P.rVar j := fun j' hj' ↦ by
  rw [mem_rVarRefined_iff] at hj'
  rw [rVar, mem_rVarWith_iff]
  exact hj'.1

/-- Formulation symmetries that preserve variable attributes `attr` also preserve sparsity-refined
reasonable variable classes `P.rVarRefined attr j`. -/
theorem IsFormulationSymmetryPair.mem_rVarRefined {P : MipProblem m n} {κ : Type*}
    {attr : Fin n → κ} {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin m)}
    (h : P.IsFormulationSymmetryPair π σ) (hattr : ∀ j, attr (π j) = attr j) (j : Fin n) :
    π j ∈ P.rVarRefined attr j := by
  rw [MipProblem.mem_rVarRefined_iff]
  refine ⟨Prod.ext (decide_eq_decide.mpr (h.1 j)) (congrFun h.2.1 j),
    h.varSupportCard_perm j, hattr j⟩

/-- Sparsity refinement shrinks reasonable constraint equivalence classes while retaining all
attribute-preserving formulation symmetries. -/
theorem rConRefined_subset_rCon {κ : Type*} (attr : Fin m → κ) (i : Fin m) :
    P.rConRefined attr i ⊆ P.rCon i := fun i' hi' ↦ by
  rw [mem_rConRefined_iff] at hi'
  rw [rCon, mem_rVarWith_iff]
  exact hi'.1

/-- Formulation symmetries that preserve constraint attributes `attr` also preserve
sparsity-refined reasonable constraint classes `P.rConRefined attr i`. -/
theorem IsFormulationSymmetryPair.mem_rConRefined {P : MipProblem m n} {κ : Type*}
    {attr : Fin m → κ} {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin m)}
    (h : P.IsFormulationSymmetryPair π σ) (hattr : ∀ i, attr (σ i) = attr i) (i : Fin m) :
    σ i ∈ P.rConRefined attr i := by
  rw [MipProblem.mem_rConRefined_iff]
  exact ⟨congrFun h.2.2.1 i, h.conSupportCard_perm i, hattr i⟩

end MipProblem

/-- Non-vacuity witness: there exists a genuine mixed-integer linear program (`0 < P.numInt < 3`)
with a nonempty feasible set and a nontrivial variable permutation `π ≠ 1` that is both a
formulation symmetry and a MIP symmetry. -/
theorem exists_mixedInt_nontrivial_formulationSymmetry :
    ∃ (P : MipProblem 1 3) (π : Equiv.Perm (Fin 3)),
      0 < P.numInt ∧ P.numInt < 3 ∧ P.feasibleSet.Nonempty ∧ π ≠ 1 ∧
        P.IsFormulationSymmetry π ∧ P.IsMipSymmetry π := by
  let P : MipProblem 1 3 :=
    { numInt := 2
      numInt_le := by decide
      obj := ![1, 1, 2]
      coeff := Matrix.of ![![1, 1, 1]]
      rhs := ![5] }
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hForm : P.IsFormulationSymmetry π := by
    refine P.isFormulationSymmetry_iff.mpr ⟨1, ?_, ?_, rfl, ?_⟩
    · intro j
      fin_cases j <;> decide
    · ext j
      fin_cases j <;> rfl
    · intro i j
      fin_cases i
      fin_cases j <;> rfl
  refine ⟨P, π, by decide, by decide, ⟨0, P.mem_feasibleSet_iff.mpr ⟨?_, ?_⟩⟩, ?_, hForm,
    hForm.isMipSymmetry⟩
  · rw [Matrix.mulVec_zero]
    intro i
    fin_cases i
    norm_num [P]
  · intro j _
    exact ⟨0, Int.cast_zero⟩
  · intro h1
    have h0 : π 0 = (1 : Equiv.Perm (Fin 3)) 0 := DFunLike.congr_fun h1 0
    revert h0
    decide

/-- Non-vacuity witness for sparsity and attribute refinement of reasonable variable and
constraint classes: there exists a mixed-integer linear program `P : MipProblem 4 5` (`m = 4 > 1`,
`0 < P.numInt < 5`) with nonempty feasible set, nontrivial variable bounds
`varAttr : Fin 5 → ℝ × ℝ`, nontrivial constraint sense `conAttr : Fin 4 → Bool`, and a nontrivial
formulation symmetry pair `(π, σ)` (`π ≠ 1`, `σ ≠ 1`) such that `P.varSupportCard`,
`P.conSupportCard`, `varAttr`, and `conAttr` strictly shrink `P.rVar` and `P.rCon` while
preserving `π` and `σ` inside the refined classes. -/
theorem exists_refined_rVar_rCon_nontrivial_symmetry :
    ∃ (m n : ℕ) (P : MipProblem m n) (varAttr : Fin n → ℝ × ℝ) (conAttr : Fin m → Bool)
      (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)),
      1 < m ∧
      0 < P.numInt ∧ P.numInt < n ∧
      P.feasibleSet.Nonempty ∧
      (∃ j₁ j₂, varAttr j₁ ≠ varAttr j₂) ∧
      (∃ i₁ i₂, conAttr i₁ ≠ conAttr i₂) ∧
      π ≠ 1 ∧ σ ≠ 1 ∧
      P.IsFormulationSymmetryPair π σ ∧
      (∃ j : Fin n, P.rVarRefined varAttr j ⊂ P.rVarRefined (fun _ ↦ ()) j ∧
        P.rVarRefined (fun _ ↦ ()) j ⊂ P.rVar j ∧
        P.rVarRefined varAttr j ⊂ P.rVar j) ∧
      (∃ i : Fin m, P.rConRefined conAttr i ⊂ P.rConRefined (fun _ ↦ ()) i ∧
        P.rConRefined (fun _ ↦ ()) i ⊂ P.rCon i ∧
        P.rConRefined conAttr i ⊂ P.rCon i) ∧
      (∀ j : Fin n, π j ∈ P.rVarRefined varAttr j) ∧
      (∀ i : Fin m, σ i ∈ P.rConRefined conAttr i) := by
  let P : MipProblem 4 5 :=
    { numInt := 4
      numInt_le := by decide
      obj := ![1, 1, 1, 1, 1]
      coeff := Matrix.of
        ![![1, 0, 1, 1, 0],
          ![0, 1, 1, 1, 0],
          ![1, 1, 1, 1, 1],
          ![1, 1, 1, 1, 1]]
      rhs := ![4, 4, 4, 4] }
  let varAttr : Fin 5 → ℝ × ℝ := ![(0, 10), (0, 10), (0, 5), (0, 8), (0, 12)]
  let conAttr : Fin 4 → Bool := ![true, true, true, false]
  let π : Equiv.Perm (Fin 5) := Equiv.swap 0 1
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have hFeas : P.feasibleSet.Nonempty := by
    refine ⟨0, P.mem_feasibleSet_iff.mpr ⟨?_, fun j _ ↦ ⟨0, Int.cast_zero⟩⟩⟩
    rw [Matrix.mulVec_zero]
    intro i
    fin_cases i <;> norm_num [P]
  have hPair : P.IsFormulationSymmetryPair π σ := by
    refine P.isFormulationSymmetryPair_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> decide
    · ext j; fin_cases j <;> rfl
    · ext i; fin_cases i <;> rfl
    · intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hVarAttr : ∀ j, varAttr (π j) = varAttr j := fun j ↦ by
    fin_cases j <;> rfl
  have hConAttr : ∀ i, conAttr (σ i) = conAttr i := fun i ↦ by
    fin_cases i <;> rfl
  have hVarSupp0 : P.varSupportCard 0 = 3 := by
    have hSet : (@Finset.filter (Fin 4) (fun i : Fin 4 ↦ P.coeff i 0 ≠ 0)
        (Classical.decPred _) Finset.univ) = ({0, 2, 3} : Finset (Fin 4)) := by
      ext i; fin_cases i <;> simp [P]
    rw [P.varSupportCard_def, hSet]; decide
  have hVarSupp2 : P.varSupportCard 2 = 4 := by
    have hSet : (@Finset.filter (Fin 4) (fun i : Fin 4 ↦ P.coeff i 2 ≠ 0)
        (Classical.decPred _) Finset.univ) = ({0, 1, 2, 3} : Finset (Fin 4)) := by
      ext i; fin_cases i <;> simp [P]
    rw [P.varSupportCard_def, hSet]; decide
  have hVarSupp3 : P.varSupportCard 3 = 4 := by
    have hSet : (@Finset.filter (Fin 4) (fun i : Fin 4 ↦ P.coeff i 3 ≠ 0)
        (Classical.decPred _) Finset.univ) = ({0, 1, 2, 3} : Finset (Fin 4)) := by
      ext i; fin_cases i <;> simp [P]
    rw [P.varSupportCard_def, hSet]; decide
  have hConSupp0 : P.conSupportCard 0 = 3 := by
    have hSet : (@Finset.filter (Fin 5) (fun j : Fin 5 ↦ P.coeff 0 j ≠ 0)
        (Classical.decPred _) Finset.univ) = ({0, 2, 3} : Finset (Fin 5)) := by
      ext j; fin_cases j <;> simp [P]
    rw [P.conSupportCard_def, hSet]; decide
  have hConSupp2 : P.conSupportCard 2 = 5 := by
    have hSet : (@Finset.filter (Fin 5) (fun j : Fin 5 ↦ P.coeff 2 j ≠ 0)
        (Classical.decPred _) Finset.univ) = ({0, 1, 2, 3, 4} : Finset (Fin 5)) := by
      ext j; fin_cases j <;> simp [P]
    rw [P.conSupportCard_def, hSet]; decide
  have hConSupp3 : P.conSupportCard 3 = 5 := by
    have hSet : (@Finset.filter (Fin 5) (fun j : Fin 5 ↦ P.coeff 3 j ≠ 0)
        (Classical.decPred _) Finset.univ) = ({0, 1, 2, 3, 4} : Finset (Fin 5)) := by
      ext j; fin_cases j <;> simp [P]
    rw [P.conSupportCard_def, hSet]; decide
  have hVarSub1 : P.rVarRefined varAttr 2 ⊂ P.rVarRefined (fun _ ↦ ()) 2 := by
    have hSub : P.rVarRefined varAttr 2 ⊆ P.rVarRefined (fun _ ↦ ()) 2 := fun k hk ↦ by
      rw [P.mem_rVarRefined_iff] at hk ⊢
      exact ⟨hk.1, hk.2.1, rfl⟩
    refine (Finset.ssubset_iff_of_subset hSub).mpr ⟨3, ?_, ?_⟩
    · rw [P.mem_rVarRefined_iff]
      refine ⟨?_, hVarSupp3.trans hVarSupp2.symm, rfl⟩
      simp [P]
    · rw [P.mem_rVarRefined_iff]
      rintro ⟨_, _, hAttr⟩
      simp [varAttr] at hAttr
  have hVarSub2 : P.rVarRefined (fun _ ↦ ()) 2 ⊂ P.rVar 2 := by
    refine (Finset.ssubset_iff_of_subset (P.rVarRefined_subset_rVar _ 2)).mpr ⟨0, ?_, ?_⟩
    · rw [P.mem_rVar_iff]; simp [P]
    · rw [P.mem_rVarRefined_iff]
      rintro ⟨_, hSupp, _⟩
      omega
  have hConSub1 : P.rConRefined conAttr 2 ⊂ P.rConRefined (fun _ ↦ ()) 2 := by
    have hSub : P.rConRefined conAttr 2 ⊆ P.rConRefined (fun _ ↦ ()) 2 := fun k hk ↦ by
      rw [P.mem_rConRefined_iff] at hk ⊢
      exact ⟨hk.1, hk.2.1, rfl⟩
    refine (Finset.ssubset_iff_of_subset hSub).mpr ⟨3, ?_, ?_⟩
    · rw [P.mem_rConRefined_iff]
      refine ⟨?_, hConSupp3.trans hConSupp2.symm, rfl⟩
      simp [P]
    · rw [P.mem_rConRefined_iff]
      rintro ⟨_, _, hAttr⟩
      simp [conAttr] at hAttr
  have hConSub2 : P.rConRefined (fun _ ↦ ()) 2 ⊂ P.rCon 2 := by
    refine (Finset.ssubset_iff_of_subset (P.rConRefined_subset_rCon _ 2)).mpr ⟨0, ?_, ?_⟩
    · rw [P.mem_rCon_iff]; simp [P]
    · rw [P.mem_rConRefined_iff]
      rintro ⟨_, hSupp, _⟩
      omega
  refine ⟨4, 5, P, varAttr, conAttr, π, σ, by decide, by decide, by decide, hFeas,
    ⟨2, 3, fun h ↦ by simp [varAttr] at h⟩,
    ⟨2, 3, fun h ↦ by simp [conAttr] at h⟩,
    fun h ↦ absurd (DFunLike.congr_fun h 0) (by decide),
    fun h ↦ absurd (DFunLike.congr_fun h 0) (by decide),
    hPair,
    ⟨2, hVarSub1, hVarSub2, hVarSub1.trans hVarSub2⟩,
    ⟨2, hConSub1, hConSub2, hConSub1.trans hConSub2⟩,
    hPair.mem_rVarRefined hVarAttr,
    hPair.mem_rConRefined hConAttr⟩

end Papers.arxiv_2512_15070
end
