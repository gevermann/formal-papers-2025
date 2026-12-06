module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Münch, Stephen Raach, "An Exact
   Solver for Submodular Knapsack Problems", arXiv:2507.16149v1, https://arxiv.org/abs/2507.16149.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Relation
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style

/-!
# Core Definitions for Submodular Knapsack-Constrained Maximization

This module formalizes the foundational definitions from Sections 1 and 2 of
Sabine Münch and Stephen Raach, *An Exact Solver for Maximizing a Submodular Function
Subject to a Knapsack Constraint* (`arXiv:2507.16149v1`, `main.tex:79-184`).

## Main definitions

- `SKMInstance`: an instance `(I, f, w, B)` of Submodular Knapsack-Constrained Maximization
  (`main.tex:79-95`), built directly on `Cslib.Algorithms.Lean.Submodular.IsSubmodular`,
  `Monotone`, and `Cslib.Algorithms.Lean.Submodular.modularSum`.
- `SKMInstance.optValue`, `SKMInstance.IsOptimalSolution`: the optimal objective value
  (`prob1`, `main.tex:86-88`) and optimal solutions (`main.tex:94`).
- `SKMInstance.setMarginalGain`, `SKMInstance.elemMarginalGain`,
  `SKMInstance.relMarginalGain`: marginal gain `f(Y | X)`, singleton marginal gain `f(i | X)`
  (via `Cslib.Algorithms.Lean.Submodular.marginalGain`), and relative marginal gain
  `f(i | X) / w_i` (`main.tex:176-178`).
- `BasicSearchTree`: a basic search tree `T = (V, A)` of an instance, its candidate sets
  `C(S)`, parent nodes `S^P`, descendants, and the iterative construction from per-node
  candidate orderings (`main.tex:144-161`).

## Main results

- `isSubmodular_iff_tauCeti`: equivalence between `Cslib.Algorithms.Lean.Submodular.IsSubmodular`
  and `TauCeti.IsSubmodular` on `Finset ι`.
- `SKMInstance.exists_optimalSolution`: every instance admits an optimal feasible solution.
- `SKMInstance.val_union_le_add_sum_marginalGain`: submodular upper bound (Inequality `(3)`,
  `in3`, `main.tex:182-184`).
- `BasicSearchTree.candidateSet_subset_parent` and `BasicSearchTree.isDescendant_spec`:
  monotonicity of candidate sets along tree edges and characterization of descendants.
- `buildSearchTree`: every choice of candidate orderings yields a valid `BasicSearchTree`.
-/

public section

namespace Papers.arxiv_2507_16149

open Cslib.Algorithms.Lean.Submodular

/-- On `Finset ι`, `Cslib.Algorithms.Lean.Submodular.IsSubmodular` coincides with
`TauCeti.IsSubmodular`. -/
theorem isSubmodular_iff_tauCeti {ι : Type*} [DecidableEq ι] (f : Finset ι → ℝ) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular f ↔ TauCeti.IsSubmodular f := by
  rw [TauCeti.isSubmodular_def]
  rfl

/-- Equivalence between `Cslib.Algorithms.Lean.Submodular.IsSubmodular` and the diminishing
marginal returns inequality in Definition 1 (`main.tex:80`). -/
theorem diminishing_returns_iff {ι : Type*} [DecidableEq ι] {f : Finset ι → ℝ} :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular f ↔
      ∀ ⦃X Y : Finset ι⦄ (i : ι), X ⊆ Y → i ∉ Y →
        f (insert i Y) - f Y ≤ f (insert i X) - f X :=
  isSubmodular_iff_marginalGain_le

/-- An instance `(I, f, w, B) ∈ ℐ` of Submodular Knapsack-Constrained Maximization
(`main.tex:79-95`), over a finite ground set `ι` with submodular, monotone increasing,
normalized objective `val : Finset ι → ℝ`, positive item weights `weight : ι → ℝ`, and
nonnegative knapsack capacity `budget : ℝ`. -/
@[ext]
structure SKMInstance (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Objective function `f : 2^I → ℝ`. -/
  val : Finset ι → ℝ
  /-- Weight vector `w : I → ℝ`. -/
  weight : ι → ℝ
  /-- Knapsack capacity `B : ℝ`. -/
  budget : ℝ
  /-- Submodularity of `f`. -/
  submodular : Cslib.Algorithms.Lean.Submodular.IsSubmodular val
  /-- Monotonicity of `f`. -/
  monotone : Monotone val
  /-- Normalization `f(∅) = 0`. -/
  normalized : val ∅ = 0
  /-- Positivity of item weights `w_i > 0`. -/
  weight_pos : ∀ i : ι, 0 < weight i
  /-- Nonnegativity of knapsack capacity `B ≥ 0`. -/
  budget_nonneg : 0 ≤ budget

namespace SKMInstance

section Basic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (inst : SKMInstance ι)

/-- The weight `w(X) = ∑ i ∈ X, w_i` of a subset `X ⊆ I` (`main.tex:81`), using
`Cslib.Algorithms.Lean.Submodular.modularSum`. -/
def setWeight (X : Finset ι) : ℝ :=
  modularSum inst.weight X

theorem setWeight_eq_sum (X : Finset ι) :
    inst.setWeight X = ∑ i ∈ X, inst.weight i := by
  rfl

@[simp]
theorem setWeight_empty : inst.setWeight ∅ = 0 :=
  modularSum_empty inst.weight

theorem setWeight_singleton (i : ι) : inst.setWeight {i} = inst.weight i := by
  simp [setWeight, modularSum]

theorem setWeight_insert {i : ι} {X : Finset ι} (hi : i ∉ X) :
    inst.setWeight (insert i X) = inst.weight i + inst.setWeight X := by
  simp [setWeight, modularSum, Finset.sum_insert hi]

theorem setWeight_union_of_disjoint {X Y : Finset ι} (h : Disjoint X Y) :
    inst.setWeight (X ∪ Y) = inst.setWeight X + inst.setWeight Y := by
  simp [setWeight, modularSum, Finset.sum_union h]

theorem setWeight_nonneg (X : Finset ι) : 0 ≤ inst.setWeight X :=
  Finset.sum_nonneg fun i _ ↦ (inst.weight_pos i).le

theorem setWeight_pos_of_nonempty {X : Finset ι} (hX : X.Nonempty) : 0 < inst.setWeight X :=
  Finset.sum_pos (fun i _ ↦ inst.weight_pos i) hX

theorem setWeight_mono : Monotone inst.setWeight :=
  monotone_modularSum fun i ↦ (inst.weight_pos i).le

theorem setWeight_sdiff_add {X Y : Finset ι} (h : X ⊆ Y) :
    inst.setWeight (Y \ X) + inst.setWeight X = inst.setWeight Y := by
  rw [← inst.setWeight_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h]

theorem val_nonneg (X : Finset ι) : 0 ≤ inst.val X :=
  nonneg_of_empty_nonneg_of_monotone inst.normalized.symm.le inst.monotone X

/-- Feasibility of a subset `X ⊆ I` under the knapsack constraint `w(X) ≤ B` (`main.tex:87`). -/
def IsFeasible (X : Finset ι) : Prop :=
  inst.setWeight X ≤ inst.budget

theorem isFeasible_iff {X : Finset ι} :
    inst.IsFeasible X ↔ inst.setWeight X ≤ inst.budget :=
  Iff.rfl

theorem budget_sub_setWeight_nonneg {X : Finset ι} (hX : inst.IsFeasible X) :
    0 ≤ inst.budget - inst.setWeight X :=
  sub_nonneg.mpr hX

theorem isFeasible_empty : inst.IsFeasible ∅ := by
  simpa [IsFeasible, setWeight_empty] using inst.budget_nonneg

theorem isFeasible_of_subset {X Y : Finset ι} (hXY : X ⊆ Y) (hY : inst.IsFeasible Y) :
    inst.IsFeasible X :=
  (inst.setWeight_mono hXY).trans hY

/-- The finite set `V = {S ⊆ I | w(S) ≤ B}` of all feasible subsets (`main.tex:145`). -/
noncomputable def feasibleSets : Finset (Finset ι) :=
  let _ := Classical.decPred inst.IsFeasible
  Finset.univ.filter inst.IsFeasible

theorem mem_feasibleSets_iff {X : Finset ι} :
    X ∈ inst.feasibleSets ↔ inst.IsFeasible X := by
  classical
  simp [feasibleSets]

theorem feasibleSets_nonempty : inst.feasibleSets.Nonempty :=
  ⟨∅, inst.mem_feasibleSets_iff.mpr inst.isFeasible_empty⟩

/-- The optimal objective value `max { f(X) | w(X) ≤ B, X ⊆ I }` of Problem `(1)`
(`prob1`, `main.tex:86-88`). -/
noncomputable def optValue : ℝ :=
  inst.feasibleSets.sup' inst.feasibleSets_nonempty inst.val

theorem val_le_optValue {X : Finset ι} (hX : inst.IsFeasible X) :
    inst.val X ≤ inst.optValue :=
  Finset.le_sup' inst.val (inst.mem_feasibleSets_iff.mpr hX)

theorem optValue_le_iff {r : ℝ} :
    inst.optValue ≤ r ↔ ∀ X : Finset ι, inst.IsFeasible X → inst.val X ≤ r := by
  simp only [optValue, Finset.sup'_le_iff, inst.mem_feasibleSets_iff]

theorem optValue_nonneg : 0 ≤ inst.optValue := by
  have h := inst.val_le_optValue inst.isFeasible_empty
  rwa [inst.normalized] at h

/-- Existence of a feasible subset attaining `optValue` (`main.tex:86-95`). -/
theorem exists_val_eq_optValue :
    ∃ X : Finset ι, inst.IsFeasible X ∧ inst.val X = inst.optValue := by
  obtain ⟨X, hXmem, hXmax⟩ := Finset.exists_mem_eq_sup' inst.feasibleSets_nonempty inst.val
  exact ⟨X, inst.mem_feasibleSets_iff.mp hXmem, hXmax.symm⟩

/-- A subset `X ⊆ I` is an optimal solution if `w(X) ≤ B` and `f(X)` attains `optValue`
(`main.tex:94`). -/
def IsOptimalSolution (X : Finset ι) : Prop :=
  inst.IsFeasible X ∧ inst.val X = inst.optValue

theorem isOptimalSolution_iff {X : Finset ι} :
    inst.IsOptimalSolution X ↔
      inst.IsFeasible X ∧ ∀ Y : Finset ι, inst.IsFeasible Y → inst.val Y ≤ inst.val X := by
  constructor
  · rintro ⟨hX, hval⟩
    exact ⟨hX, fun Y hY ↦ hval ▸ inst.val_le_optValue hY⟩
  · rintro ⟨hX, hmax⟩
    exact ⟨hX, le_antisymm (inst.val_le_optValue hX) (inst.optValue_le_iff.mpr hmax)⟩

theorem exists_optimalSolution : ∃ X : Finset ι, inst.IsOptimalSolution X :=
  inst.exists_val_eq_optValue

/-! ### Marginal gains (Definition 4, `main.tex:176-178`) -/

/-- Marginal gain `f(Y | X) := f(Y ∪ X) - f(X)` of a set `Y` with respect to `X`
(`main.tex:176-178`). -/
def setMarginalGain (Y X : Finset ι) : ℝ :=
  inst.val (Y ∪ X) - inst.val X

theorem setMarginalGain_eq_sub (Y X : Finset ι) :
    inst.setMarginalGain Y X = inst.val (Y ∪ X) - inst.val X := by
  rfl

/-- Singleton marginal gain `f(i | X) := f(X ∪ {i}) - f(X)` (`main.tex:177`), directly
reusing `Cslib.Algorithms.Lean.Submodular.marginalGain`. -/
def elemMarginalGain (i : ι) (X : Finset ι) : ℝ :=
  marginalGain inst.val X i

theorem elemMarginalGain_eq_setMarginalGain (i : ι) (X : Finset ι) :
    inst.elemMarginalGain i X = inst.setMarginalGain {i} X := by
  simp [elemMarginalGain, setMarginalGain, marginalGain]

theorem elemMarginalGain_eq_sub (i : ι) (X : Finset ι) :
    inst.elemMarginalGain i X = inst.val (insert i X) - inst.val X := by
  rfl

theorem elemMarginalGain_empty (i : ι) : inst.elemMarginalGain i ∅ = inst.val {i} :=
  marginalGain_empty_of_map_empty inst.normalized i

theorem elemMarginalGain_nonneg (i : ι) (X : Finset ι) : 0 ≤ inst.elemMarginalGain i X :=
  marginalGain_nonneg_of_monotone inst.monotone X i

theorem elemMarginalGain_of_mem {i : ι} {X : Finset ι} (hi : i ∈ X) :
    inst.elemMarginalGain i X = 0 :=
  marginalGain_of_mem hi

/-- Diminishing marginal returns (`main.tex:80`): `X ⊆ Y → f(i | Y) ≤ f(i | X)`. -/
theorem elemMarginalGain_le_of_subset {X Y : Finset ι} (hXY : X ⊆ Y) (i : ι) :
    inst.elemMarginalGain i Y ≤ inst.elemMarginalGain i X :=
  inst.submodular.marginalGain_le_of_monotone inst.monotone i hXY

/-- Relative marginal gain `f(i | X) / w_i` of `i ∈ I` with respect to `X ⊆ I`
(`main.tex:177-178`). -/
noncomputable def relMarginalGain (i : ι) (X : Finset ι) : ℝ :=
  inst.elemMarginalGain i X / inst.weight i

theorem relMarginalGain_eq_div (i : ι) (X : Finset ι) :
    inst.relMarginalGain i X = inst.elemMarginalGain i X / inst.weight i := by
  rfl

theorem relMarginalGain_nonneg (i : ι) (X : Finset ι) : 0 ≤ inst.relMarginalGain i X :=
  div_nonneg (inst.elemMarginalGain_nonneg i X) (inst.weight_pos i).le

theorem relMarginalGain_le_of_subset {X Y : Finset ι} (hXY : X ⊆ Y) (i : ι) :
    inst.relMarginalGain i Y ≤ inst.relMarginalGain i X :=
  div_le_div_of_nonneg_right (inst.elemMarginalGain_le_of_subset hXY i) (inst.weight_pos i).le

/-- Submodular union upper bound (Inequality `(3)`, `in3`, `main.tex:182-184`):
`f(S ∪ X) ≤ f(S) + ∑ x ∈ X, f(x | S)` for any `S, X ⊆ I`. -/
theorem val_union_le_add_sum_marginalGain (S X : Finset ι) :
    inst.val (S ∪ X) ≤ inst.val S + ∑ x ∈ X, inst.elemMarginalGain x S := by
  have h1 := inst.submodular.sub_le_sum_marginalGain_sdiff S X
  have h2 : ∑ x ∈ X \ S, marginalGain inst.val S x ≤ ∑ x ∈ X, marginalGain inst.val S x :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      fun x _ _ ↦ inst.elemMarginalGain_nonneg x S
  simp only [elemMarginalGain]
  linarith [h1.trans h2]

end Basic

end SKMInstance

/-! ## Basic Search Trees (Definition 3, `main.tex:144-161`) -/

/-- A basic search tree `T = (V, A)` of an instance `(I, f, w, B) ∈ ℐ` (`main.tex:144-149`).
The vertex set is `V = {S ⊆ I | w(S) ≤ B}` (`inst.feasibleSets`), and the directed arc set
`arcs` forms a rooted tree on `V` (every nonempty feasible set has a unique parent `P` with
`S = insert x P` and `x ∉ P`) satisfying the closure property: if `(S, S ∪ {x}) ∈ A` and
`(S ∪ {x}, S ∪ {x, y}) ∈ A`, then `(S, S ∪ {y}) ∈ A`. -/
@[ext]
structure BasicSearchTree {ι : Type*} [Fintype ι] [DecidableEq ι] (inst : SKMInstance ι) where
  /-- The directed arc set `A` of the search tree. -/
  arcs : Finset (Finset ι × Finset ι)
  /-- Every arc goes from a feasible set `S` to a feasible set `S ∪ {x}` with `x ∉ S`. -/
  arcs_subset : ∀ ⦃S S' : Finset ι⦄, (S, S') ∈ arcs →
    inst.IsFeasible S ∧ inst.IsFeasible S' ∧ ∃ x : ι, x ∉ S ∧ S' = insert x S
  /-- Every nonempty feasible node has a unique parent in `T`. -/
  unique_parent : ∀ ⦃S : Finset ι⦄, inst.IsFeasible S → S.Nonempty →
    ∃! P : Finset ι, (P, S) ∈ arcs
  /-- Closure property (`main.tex:145`): if `(S, S ∪ {x})` and `(S ∪ {x}, S ∪ {x, y})` are arcs,
  then `(S, S ∪ {y})` is an arc. -/
  closure : ∀ ⦃S : Finset ι⦄ ⦃x y : ι⦄,
    (S, insert x S) ∈ arcs → (insert x S, insert y (insert x S)) ∈ arcs →
    (S, insert y S) ∈ arcs

namespace BasicSearchTree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {inst : SKMInstance ι} (T : BasicSearchTree inst)

/-- The candidate set `C(S) := {x | (S, S ∪ {x}) ∈ A}` of a node `S` (`main.tex:148`). -/
def candidateSet (S : Finset ι) : Finset ι :=
  Finset.univ.filter fun x ↦ (S, insert x S) ∈ T.arcs

theorem mem_candidateSet_iff {S : Finset ι} {x : ι} :
    x ∈ T.candidateSet S ↔ (S, insert x S) ∈ T.arcs := by
  simp [candidateSet]

theorem notMem_of_mem_candidateSet {S : Finset ι} {x : ι} (hx : x ∈ T.candidateSet S) :
    x ∉ S := by
  obtain ⟨_, _, y, hy, hEq⟩ := T.arcs_subset (T.mem_candidateSet_iff.mp hx)
  intro hxS
  have hcard := congrArg Finset.card hEq
  rw [Finset.insert_eq_of_mem hxS, Finset.card_insert_of_notMem hy] at hcard
  omega

theorem disjoint_candidateSet (S : Finset ι) : Disjoint S (T.candidateSet S) :=
  Finset.disjoint_right.mpr fun _ hx ↦ T.notMem_of_mem_candidateSet hx

theorem feasible_insert_of_mem_candidateSet {S : Finset ι} {x : ι} (hx : x ∈ T.candidateSet S) :
    inst.IsFeasible (insert x S) :=
  (T.arcs_subset (T.mem_candidateSet_iff.mp hx)).2.1

theorem weight_le_budget_sub_of_mem_candidateSet {S : Finset ι} {x : ι}
    (hx : x ∈ T.candidateSet S) :
    inst.weight x ≤ inst.budget - inst.setWeight S := by
  have hfeas := T.feasible_insert_of_mem_candidateSet hx
  have hnot := T.notMem_of_mem_candidateSet hx
  rw [SKMInstance.IsFeasible, inst.setWeight_insert hnot] at hfeas
  linarith

theorem budget_sub_pos_of_candidateSet_nonempty {S : Finset ι}
    (hC : (T.candidateSet S).Nonempty) :
    0 < inst.budget - inst.setWeight S := by
  obtain ⟨x, hx⟩ := hC
  exact (inst.weight_pos x).trans_le (T.weight_le_budget_sub_of_mem_candidateSet hx)

/-- The unique parent node `S^P` of a nonempty feasible node `S` (`main.tex:148`). -/
noncomputable def parent (S : Finset ι) (hS : inst.IsFeasible S) (hne : S.Nonempty) : Finset ι :=
  (T.unique_parent hS hne).choose

theorem parent_arc {S : Finset ι} (hS : inst.IsFeasible S) (hne : S.Nonempty) :
    (T.parent S hS hne, S) ∈ T.arcs :=
  (T.unique_parent hS hne).choose_spec.1

theorem eq_parent_of_arc {P S : Finset ι} (hS : inst.IsFeasible S) (hne : S.Nonempty)
    (harc : (P, S) ∈ T.arcs) :
    P = T.parent S hS hne :=
  (T.unique_parent hS hne).choose_spec.2 P harc

theorem parent_feasible {S : Finset ι} (hS : inst.IsFeasible S) (hne : S.Nonempty) :
    inst.IsFeasible (T.parent S hS hne) :=
  (T.arcs_subset (T.parent_arc hS hne)).1

theorem exists_step_from_parent {S : Finset ι} (hS : inst.IsFeasible S) (hne : S.Nonempty) :
    ∃ x : ι, x ∉ T.parent S hS hne ∧ S = insert x (T.parent S hS hne) :=
  (T.arcs_subset (T.parent_arc hS hne)).2.2

theorem parent_subset {S : Finset ι} (hS : inst.IsFeasible S) (hne : S.Nonempty) :
    T.parent S hS hne ⊆ S := by
  obtain ⟨x, _, hEq⟩ := T.exists_step_from_parent hS hne
  exact (Finset.subset_insert x _).trans hEq.symm.subset

theorem parent_card_add_one {S : Finset ι} (hS : inst.IsFeasible S) (hne : S.Nonempty) :
    (T.parent S hS hne).card + 1 = S.card := by
  obtain ⟨x, hx, hEq⟩ := T.exists_step_from_parent hS hne
  have hcard := congrArg Finset.card hEq
  rw [Finset.card_insert_of_notMem hx] at hcard
  exact hcard.symm

theorem parent_card_lt {S : Finset ι} (hS : inst.IsFeasible S) (hne : S.Nonempty) :
    (T.parent S hS hne).card < S.card := by
  have := T.parent_card_add_one hS hne
  omega

/-- Candidate sets shrink along any tree arc: if `(S, S') ∈ A`, then `C(S') ⊆ C(S)`. -/
theorem candidateSet_subset_of_arc {S S' : Finset ι} (harc : (S, S') ∈ T.arcs) :
    T.candidateSet S' ⊆ T.candidateSet S := by
  obtain ⟨_, _, x, _, rfl⟩ := T.arcs_subset harc
  intro y hy
  rw [T.mem_candidateSet_iff] at hy ⊢
  exact T.closure harc hy

/-- For any nonempty feasible node `S`, `C(S) ⊆ C(S^P)`. -/
theorem candidateSet_subset_parent {S : Finset ι} (hS : inst.IsFeasible S) (hne : S.Nonempty) :
    T.candidateSet S ⊆ T.candidateSet (T.parent S hS hne) :=
  T.candidateSet_subset_of_arc (T.parent_arc hS hne)

/-- If `(S, insert x S) ∈ A`, then `C(insert x S) ⊆ (C(S)).erase x`. -/
theorem candidateSet_insert_subset_erase {S : Finset ι} {x : ι}
    (harc : (S, insert x S) ∈ T.arcs) :
    T.candidateSet (insert x S) ⊆ (T.candidateSet S).erase x := by
  intro y hy
  refine Finset.mem_erase.mpr ⟨?_, T.candidateSet_subset_of_arc harc hy⟩
  intro hyx
  subst hyx
  exact T.notMem_of_mem_candidateSet hy (Finset.mem_insert_self y S)

/-- Descendant relation in `T`: `D` is reachable from `S` by a directed path in `T`. -/
def IsDescendant (S D : Finset ι) : Prop :=
  Relation.ReflTransGen (fun u v ↦ (u, v) ∈ T.arcs) S D

theorem isDescendant_refl (S : Finset ι) : T.IsDescendant S S :=
  Relation.ReflTransGen.refl

theorem isDescendant_trans {S₁ S₂ S₃ : Finset ι}
    (h12 : T.IsDescendant S₁ S₂) (h23 : T.IsDescendant S₂ S₃) :
    T.IsDescendant S₁ S₃ :=
  Relation.ReflTransGen.trans h12 h23

theorem isDescendant_of_arc {S S' : Finset ι} (h : (S, S') ∈ T.arcs) :
    T.IsDescendant S S' :=
  Relation.ReflTransGen.single h

theorem candidateSet_subset_of_isDescendant {S D : Finset ι} (hdesc : T.IsDescendant S D) :
    T.candidateSet D ⊆ T.candidateSet S := by
  induction hdesc with
  | refl => exact Finset.Subset.refl _
  | @tail _ _ _ hbc ih => exact (T.candidateSet_subset_of_arc hbc).trans ih

/-- Every feasible subset `S ∈ V` is a descendant of the root `∅` (`main.tex:161`). -/
theorem isDescendant_empty {S : Finset ι} (hS : inst.IsFeasible S) :
    T.IsDescendant ∅ S := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hne : S.Nonempty
    · have hP_feas := T.parent_feasible hS hne
      have hP_lt : (T.parent S hS hne).card < n := hn ▸ T.parent_card_lt hS hne
      have hP_desc := ih (T.parent S hS hne).card hP_lt hP_feas rfl
      exact hP_desc.tail (T.parent_arc hS hne)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact Relation.ReflTransGen.refl

/-- Every descendant `D` of a feasible node `S` in `T` is of the form `D = S ∪ X` for some
`X ⊆ C(S)` with `w(X) ≤ B - w(S)` (`main.tex:168-171`). -/
theorem isDescendant_spec {S D : Finset ι} (hS : inst.IsFeasible S) (hdesc : T.IsDescendant S D) :
    ∃ X : Finset ι, X ⊆ T.candidateSet S ∧
      inst.setWeight X ≤ inst.budget - inst.setWeight S ∧ D = S ∪ X := by
  induction hdesc with
  | refl =>
    refine ⟨∅, Finset.empty_subset _, ?_, by simp⟩
    rw [SKMInstance.setWeight_empty]
    exact sub_nonneg.mpr hS
  | @tail B C hSB hBC ih =>
    obtain ⟨X, hXsub, _, rfl⟩ := ih
    obtain ⟨_, hCfeas, x, _, rfl⟩ := T.arcs_subset hBC
    have hxC : x ∈ T.candidateSet S :=
      T.candidateSet_subset_of_isDescendant hSB (T.mem_candidateSet_iff.mpr hBC)
    refine ⟨insert x X, Finset.insert_subset hxC hXsub, ?_, ?_⟩
    · have hdisj : Disjoint S (insert x X) :=
        Finset.disjoint_of_subset_right (Finset.insert_subset hxC hXsub) (T.disjoint_candidateSet S)
      have hEq : insert x (S ∪ X) = S ∪ insert x X := by simp
      rw [hEq, SKMInstance.IsFeasible, inst.setWeight_union_of_disjoint hdisj] at hCfeas
      linarith
    · simp

end BasicSearchTree

/-! ## Iterative Construction of a Basic Search Tree (`main.tex:151-156`) -/

section TreeConstruction

/-- A candidate ordering policy assigns to every node `S` and candidate set `C` a duplicate-free
list containing exactly the elements of `C` (`main.tex:152-156`). -/
structure CandidateOrderPolicy (ι : Type*) [DecidableEq ι] where
  /-- Ordering of `C` at node `S`. -/
  order : Finset ι → Finset ι → List ι
  /-- The ordered list has no duplicate elements. -/
  nodup : ∀ S C, (order S C).Nodup
  /-- The ordered list contains exactly the elements of `C`. -/
  toFinset_eq : ∀ S C, (order S C).toFinset = C

private lemma CandidateOrderPolicy.getElem_mem {ι : Type*} [DecidableEq ι]
    (policy : CandidateOrderPolicy ι) (S C : Finset ι) {i : ℕ}
    (hi : i < (policy.order S C).length) :
    (policy.order S C)[i] ∈ C := by
  have h : (policy.order S C)[i] ∈ (policy.order S C).toFinset :=
    List.mem_toFinset.mpr (List.getElem_mem hi)
  rwa [policy.toFinset_eq S C] at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One step of the iterative basic search tree construction (`main.tex:151-154`): from `(S, C)`
with ordered candidate list `l = policy.order S C`, pick index `i < l.length` such that
`insert l[i] S` is feasible, and transition to `(insert l[i] S, (l.drop (i + 1)).toFinset)`. -/
private def IterTreeStep (inst : SKMInstance ι) (policy : CandidateOrderPolicy ι)
    (p q : Finset ι × Finset ι) : Prop :=
  ∃ (i : ℕ) (hi : i < (policy.order p.1 p.2).length),
    inst.IsFeasible (insert (policy.order p.1 p.2)[i] p.1) ∧
    q = (insert (policy.order p.1 p.2)[i] p.1,
         ((policy.order p.1 p.2).drop (i + 1)).toFinset)

private lemma iterTreeStep_subset {inst : SKMInstance ι} {policy : CandidateOrderPolicy ι}
    {p q : Finset ι × Finset ι} (h : IterTreeStep inst policy p q) :
    p.1 ⊆ q.1 ∧ q.2 ⊆ p.2 ∧ q.1 ∪ q.2 ⊆ p.1 ∪ p.2 := by
  obtain ⟨i, hi, _, rfl⟩ := h
  have hmem : (policy.order p.1 p.2)[i] ∈ p.2 := policy.getElem_mem p.1 p.2 hi
  have hdrop : ((policy.order p.1 p.2).drop (i + 1)).toFinset ⊆ p.2 := by
    intro y hy
    rw [← policy.toFinset_eq p.1 p.2]
    exact List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hy))
  refine ⟨Finset.subset_insert _ _, hdrop, ?_⟩
  intro y hy
  rcases Finset.mem_union.mp hy with hy1 | hy2
  · rcases Finset.mem_insert.mp hy1 with rfl | hy1'
    · exact Finset.mem_union_right _ hmem
    · exact Finset.mem_union_left _ hy1'
  · exact Finset.mem_union_right _ (hdrop hy2)

private lemma iterTreeStep_rt_subset {inst : SKMInstance ι} {policy : CandidateOrderPolicy ι}
    {p q : Finset ι × Finset ι} (h : Relation.ReflTransGen (IterTreeStep inst policy) p q) :
    p.1 ⊆ q.1 ∧ q.2 ⊆ p.2 ∧ q.1 ∪ q.2 ⊆ p.1 ∪ p.2 := by
  induction h with
  | refl => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _⟩
  | @tail b c _ hbc ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨h1', h2', h3'⟩ := iterTreeStep_subset hbc
    exact ⟨h1.trans h1', h2'.trans h2, h3'.trans h3⟩

private lemma iterTreeStep_disjoint {inst : SKMInstance ι} {policy : CandidateOrderPolicy ι}
    {p q : Finset ι × Finset ι} (hd : Disjoint p.1 p.2) (h : IterTreeStep inst policy p q) :
    Disjoint q.1 q.2 := by
  obtain ⟨i, _, _, rfl⟩ := h
  refine Finset.disjoint_insert_left.mpr ⟨?_, ?_⟩
  · intro hmem
    obtain ⟨j, _, hEq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hmem)
    rw [List.getElem_drop] at hEq
    have := (List.Nodup.getElem_inj_iff (policy.nodup p.1 p.2)).mp hEq
    omega
  · refine Finset.disjoint_of_subset_right ?_ hd
    intro y hy
    rw [← policy.toFinset_eq p.1 p.2]
    exact List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hy))

private lemma iterTreeStep_rt_disjoint {inst : SKMInstance ι} {policy : CandidateOrderPolicy ι}
    {p q : Finset ι × Finset ι} (hd : Disjoint p.1 p.2)
    (h : Relation.ReflTransGen (IterTreeStep inst policy) p q) :
    Disjoint q.1 q.2 := by
  induction h with
  | refl => exact hd
  | @tail _ _ _ hbc ih => exact iterTreeStep_disjoint ih hbc

private lemma iterTreeStep_card {inst : SKMInstance ι} {policy : CandidateOrderPolicy ι}
    {p q : Finset ι × Finset ι} (hd : Disjoint p.1 p.2) (h : IterTreeStep inst policy p q) :
    q.1.card = p.1.card + 1 := by
  obtain ⟨i, hi, _, rfl⟩ := h
  exact Finset.card_insert_of_notMem (Finset.disjoint_right.mp hd (policy.getElem_mem p.1 p.2 hi))

private lemma iterTreeStep_rt_feasible {inst : SKMInstance ι} {policy : CandidateOrderPolicy ι}
    {p q : Finset ι × Finset ι} (hp : inst.IsFeasible p.1)
    (h : Relation.ReflTransGen (IterTreeStep inst policy) p q) :
    inst.IsFeasible q.1 := by
  induction h with
  | refl => exact hp
  | @tail _ _ _ hbc _ =>
    obtain ⟨_, _, hfeas, rfl⟩ := hbc
    exact hfeas

/-- From a given node `p` with `Disjoint p.1 p.2`, the first step along any path to a target set
`X` is uniquely determined (it must be the earliest element of `X \ p.1` in `policy.order p.1 p.2`).
Consequently, both the candidate set `C` and the incoming arc to any reachable node `X` are
unique. -/
private lemma iterTreeStep_first_unique {inst : SKMInstance ι} {policy : CandidateOrderPolicy ι}
    {p q₁ q₂ r₁ r₂ : Finset ι × Finset ι} (hd : Disjoint p.1 p.2)
    (hs1 : IterTreeStep inst policy p q₁)
    (h1 : Relation.ReflTransGen (IterTreeStep inst policy) q₁ r₁)
    (hs2 : IterTreeStep inst policy p q₂)
    (h2 : Relation.ReflTransGen (IterTreeStep inst policy) q₂ r₂)
    (hEq : r₁.1 = r₂.1) : q₁ = q₂ := by
  obtain ⟨i₁, hi₁, _, rfl⟩ := hs1
  obtain ⟨i₂, hi₂, _, rfl⟩ := hs2
  have hnot_lt : ∀ (a b : ℕ) (ha : a < (policy.order p.1 p.2).length)
      (hb : b < (policy.order p.1 p.2).length) (u v : Finset ι × Finset ι),
      Relation.ReflTransGen (IterTreeStep inst policy)
        (insert (policy.order p.1 p.2)[a] p.1, ((policy.order p.1 p.2).drop (a + 1)).toFinset) u →
      Relation.ReflTransGen (IterTreeStep inst policy)
        (insert (policy.order p.1 p.2)[b] p.1, ((policy.order p.1 p.2).drop (b + 1)).toFinset) v →
      u.1 = v.1 → a < b → False := by
    intro a b ha hb u v hu hv huv hab
    have hmem_u : (policy.order p.1 p.2)[a] ∈ u.1 :=
      (iterTreeStep_rt_subset hu).1 (Finset.mem_insert_self _ _)
    rw [huv] at hmem_u
    have hmem_v : (policy.order p.1 p.2)[a] ∈
        insert (policy.order p.1 p.2)[b] p.1 ∪ ((policy.order p.1 p.2).drop (b + 1)).toFinset :=
      (iterTreeStep_rt_subset hv).2.2 (Finset.mem_union_left _ hmem_u)
    rcases Finset.mem_union.mp hmem_v with hleft | hright
    · rcases Finset.mem_insert.mp hleft with hba | hp1
      · have := (List.Nodup.getElem_inj_iff (policy.nodup p.1 p.2)).mp hba
        omega
      · exact Finset.disjoint_left.mp hd hp1 (policy.getElem_mem p.1 p.2 ha)
    · obtain ⟨j, _, hEqj⟩ := List.getElem_of_mem (List.mem_toFinset.mp hright)
      rw [List.getElem_drop] at hEqj
      have := (List.Nodup.getElem_inj_iff (policy.nodup p.1 p.2)).mp hEqj
      omega
  have hi_eq : i₁ = i₂ := by
    rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
    · exact absurd hlt (hnot_lt i₁ i₂ hi₁ hi₂ r₁ r₂ h1 h2 hEq)
    · exact heq
    · exact absurd hgt (hnot_lt i₂ i₁ hi₂ hi₁ r₂ r₁ h2 h1 hEq.symm)
  subst hi_eq
  rfl

private lemma iterTreeStep_rt_unique_from {inst : SKMInstance ι} {policy : CandidateOrderPolicy ι} :
    ∀ (d : ℕ) {p r₁ r₂ : Finset ι × Finset ι},
      Disjoint p.1 p.2 →
      Relation.ReflTransGen (IterTreeStep inst policy) p r₁ →
      Relation.ReflTransGen (IterTreeStep inst policy) p r₂ →
      r₁.1 = r₂.1 → r₁.1.card - p.1.card = d → r₁ = r₂ := by
  intro d
  induction d with
  | zero =>
    intro p r₁ r₂ hd h1 h2 hEq hcard
    cases h1 using Relation.ReflTransGen.head_induction_on with
    | refl =>
      cases h2 using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | @head a b hab hbr2 =>
        have hc1 := iterTreeStep_card hd hab
        have hc2 := Finset.card_le_card (iterTreeStep_rt_subset hbr2).1
        rw [← hEq] at hc2
        omega
    | @head a b hab hbr1 =>
      have hc1 := iterTreeStep_card hd hab
      have hc2 := Finset.card_le_card (iterTreeStep_rt_subset hbr1).1
      omega
  | succ d ih =>
    intro p r₁ r₂ hd h1 h2 hEq hcard
    cases h1 using Relation.ReflTransGen.head_induction_on with
    | refl => omega
    | @head a b₁ hab₁ hb₁r₁ =>
      cases h2 using Relation.ReflTransGen.head_induction_on with
      | refl =>
        rw [hEq] at hcard
        omega
      | @head a' b₂ hab₂ hb₂r₂ =>
        have hb_eq : b₁ = b₂ := iterTreeStep_first_unique hd hab₁ hb₁r₁ hab₂ hb₂r₂ hEq
        subst hb_eq
        have hdb : Disjoint b₁.1 b₁.2 := iterTreeStep_disjoint hd hab₁
        have hcb : b₁.1.card = p.1.card + 1 := iterTreeStep_card hd hab₁
        have hsub : b₁.1.card ≤ r₁.1.card := Finset.card_le_card (iterTreeStep_rt_subset hb₁r₁).1
        exact ih hdb hb₁r₁ hb₂r₂ hEq (by omega)

private lemma iterTreeStep_exists_reach {inst : SKMInstance ι}
    (policy : CandidateOrderPolicy ι) {X : Finset ι} (hX : inst.IsFeasible X) :
    ∃ C : Finset ι, Relation.ReflTransGen (IterTreeStep inst policy) (∅, Finset.univ) (X, C) := by
  have hgen : ∀ (n : ℕ) (S C D : Finset ι),
      D.card = n →
      Relation.ReflTransGen (IterTreeStep inst policy) (∅, Finset.univ) (S, C) →
      inst.IsFeasible (S ∪ D) → D ⊆ C →
      ∃ C', Relation.ReflTransGen (IterTreeStep inst policy) (∅, Finset.univ) (S ∪ D, C') := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S C D hn hreach hfeas hDsub
      by_cases hne : D.Nonempty
      · set l := policy.order S C
        classical
        let P : ℕ → Prop := fun i ↦ ∃ hi : i < l.length, l[i] ∈ D
        have hP : ∃ i, P i := by
          obtain ⟨d, hd⟩ := hne
          have hdl : d ∈ l := List.mem_toFinset.mp (by rw [policy.toFinset_eq]; exact hDsub hd)
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hdl
          exact ⟨i, hi, hd⟩
        let i0 := Nat.find hP
        obtain ⟨hi0, hli0_mem⟩ := Nat.find_spec hP
        let x := l[i0]
        have hS'feas : inst.IsFeasible (insert x S) :=
          inst.isFeasible_of_subset
            (Finset.insert_subset (Finset.mem_union_right S hli0_mem) Finset.subset_union_left)
            hfeas
        have hstep : IterTreeStep inst policy (S, C) (insert x S, (l.drop (i0 + 1)).toFinset) :=
          ⟨i0, hi0, hS'feas, rfl⟩
        have hreach' := hreach.tail hstep
        let D' := D.erase x
        have hD'card : D'.card < n := by
          rw [← hn]
          exact Finset.card_erase_lt_of_mem hli0_mem
        have hUnion : insert x S ∪ D' = S ∪ D := by
          ext y
          simp only [D', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hyx : y = x
          · subst hyx; exact iff_of_true (Or.inl (Or.inl rfl)) (Or.inr hli0_mem)
          · simp [hyx]
        have hD'sub : D' ⊆ (l.drop (i0 + 1)).toFinset := by
          intro y hy
          have hyD : y ∈ D := (Finset.mem_erase.mp hy).2
          have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
          have hyl : y ∈ l := List.mem_toFinset.mp (by rw [policy.toFinset_eq]; exact hDsub hyD)
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyl
          have hj_ge : i0 ≤ j := Nat.find_min' hP ⟨hj, hyD⟩
          have hj_ne : j ≠ i0 := fun hEq ↦ hyne (by simp [x, hEq])
          have hidx : j - (i0 + 1) < (l.drop (i0 + 1)).length := by
            rw [List.length_drop]; omega
          have hget : (l.drop (i0 + 1))[j - (i0 + 1)] = l[j] := by
            rw [List.getElem_drop]; congr 1; omega
          refine List.mem_toFinset.mpr ?_
          rw [← hget]
          exact List.getElem_mem hidx
        rw [← hUnion]
        exact ih D'.card hD'card (insert x S) (l.drop (i0 + 1)).toFinset D' rfl hreach'
          (hUnion.symm ▸ hfeas) hD'sub
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.union_empty]
        exact ⟨C, hreach⟩
  have h := hgen X.card ∅ Finset.univ X rfl Relation.ReflTransGen.refl (by simpa using hX)
    (Finset.subset_univ X)
  simpa using h

/-- Construct a `BasicSearchTree inst` from any candidate ordering policy via the iterative
procedure of Section 2 (`main.tex:151-156`). -/
noncomputable def buildSearchTree (inst : SKMInstance ι) (policy : CandidateOrderPolicy ι) :
    BasicSearchTree inst where
  arcs :=
    let _ := Classical.decPred fun e : Finset ι × Finset ι ↦
      ∃ C C' : Finset ι,
        Relation.ReflTransGen (IterTreeStep inst policy) (∅, Finset.univ) (e.1, C) ∧
        IterTreeStep inst policy (e.1, C) (e.2, C')
    Finset.univ.filter fun e ↦
      ∃ C C' : Finset ι,
        Relation.ReflTransGen (IterTreeStep inst policy) (∅, Finset.univ) (e.1, C) ∧
        IterTreeStep inst policy (e.1, C) (e.2, C')
  arcs_subset := by
    intro S S' hmem
    classical
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨C, C', hreach, hstep⟩ := hmem
    have hSfeas := iterTreeStep_rt_feasible inst.isFeasible_empty hreach
    have hdisj := iterTreeStep_rt_disjoint (Finset.disjoint_empty_left _) hreach
    obtain ⟨i, hi, hS'feas, hEq⟩ := hstep
    have hS'eq : S' = insert (policy.order S C)[i] S := congrArg Prod.fst hEq
    have hxC : (policy.order S C)[i] ∈ C := policy.getElem_mem S C hi
    exact ⟨hSfeas, hS'eq ▸ hS'feas, (policy.order S C)[i],
      Finset.disjoint_right.mp hdisj hxC, hS'eq⟩
  unique_parent := by
    intro S hS hne
    classical
    obtain ⟨C, hreach⟩ := iterTreeStep_exists_reach policy hS
    cases hreach with
    | refl => exact absurd rfl hne.ne_empty
    | @tail p b hroot hpb =>
      refine ⟨p.1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨p.2, C, hroot, hpb⟩
      · intro P hP
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
        obtain ⟨CP, CS', hrootP, hstepP⟩ := hP
        have hEq_last : (S, CS') = (S, C) :=
          iterTreeStep_rt_unique_from S.card (Finset.disjoint_empty_left _)
            (hrootP.tail hstepP) (hroot.tail hpb) rfl (by simp)
        have hpenult : ∀ (k : ℕ) (a p₁ p₂ q : Finset ι × Finset ι),
            Disjoint a.1 a.2 →
            Relation.ReflTransGen (IterTreeStep inst policy) a p₁ →
            IterTreeStep inst policy p₁ q →
            Relation.ReflTransGen (IterTreeStep inst policy) a p₂ →
            IterTreeStep inst policy p₂ q →
            q.1.card - a.1.card = k → p₁ = p₂ := by
          intro k
          induction k with
          | zero =>
            intro a p₁ p₂ q hda hap₁ hp₁q _ _ _
            have hdp₁ := iterTreeStep_rt_disjoint hda hap₁
            have hc1 := Finset.card_le_card (iterTreeStep_rt_subset hap₁).1
            have hc2 := iterTreeStep_card hdp₁ hp₁q
            omega
          | succ k ih =>
            intro a p₁ p₂ q hda hap₁ hp₁q hap₂ hp₂q hk
            cases hap₁ using Relation.ReflTransGen.head_induction_on with
            | refl =>
              cases hap₂ using Relation.ReflTransGen.head_induction_on with
              | refl => rfl
              | @head x y hxy hyp₂ =>
                have hdp₂ := iterTreeStep_rt_disjoint hda (Relation.ReflTransGen.head hxy hyp₂)
                have hc1 := iterTreeStep_card hda hp₁q
                have hc2 := iterTreeStep_card hda hxy
                have hc3 := Finset.card_le_card (iterTreeStep_rt_subset hyp₂).1
                have hc4 := iterTreeStep_card hdp₂ hp₂q
                omega
            | @head x₁ y₁ hxy₁ hy₁p₁ =>
              cases hap₂ using Relation.ReflTransGen.head_induction_on with
              | refl =>
                have hdp₁ := iterTreeStep_rt_disjoint hda (Relation.ReflTransGen.head hxy₁ hy₁p₁)
                have hc1 := iterTreeStep_card hda hp₂q
                have hc2 := iterTreeStep_card hda hxy₁
                have hc3 := Finset.card_le_card (iterTreeStep_rt_subset hy₁p₁).1
                have hc4 := iterTreeStep_card hdp₁ hp₁q
                omega
              | @head x₂ y₂ hxy₂ hy₂p₂ =>
                have hy_eq : y₁ = y₂ :=
                  iterTreeStep_first_unique hda hxy₁ (hy₁p₁.tail hp₁q) hxy₂ (hy₂p₂.tail hp₂q) rfl
                subst hy_eq
                have hdy := iterTreeStep_disjoint hda hxy₁
                have hcy := iterTreeStep_card hda hxy₁
                have hsub := Finset.card_le_card (iterTreeStep_rt_subset (hy₁p₁.tail hp₁q)).1
                exact ih y₁ p₁ p₂ q hdy hy₁p₁ hp₁q hy₂p₂ hp₂q (by omega)
        have hPEq : (P, CP) = p :=
          hpenult S.card (∅, Finset.univ) (P, CP) p (S, C)
            (Finset.disjoint_empty_left _) hrootP (hEq_last ▸ hstepP) hroot hpb (by simp)
        exact congrArg Prod.fst hPEq
  closure := by
    intro S x y h1 h2
    classical
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
    obtain ⟨C₁, Cx, hrootS, hstep1⟩ := h1
    obtain ⟨Cx', Cxy, hrootSx, hstep2⟩ := h2
    have hCxEq : (insert x S, Cx') = (insert x S, Cx) :=
      iterTreeStep_rt_unique_from (insert x S).card (Finset.disjoint_empty_left _)
        hrootSx (hrootS.tail hstep1) rfl (by simp)
    have hCx : Cx' = Cx := congrArg Prod.snd hCxEq
    subst hCx
    have hdisjSx : Disjoint (insert x S) Cx' :=
      iterTreeStep_rt_disjoint (Finset.disjoint_empty_left _) hrootSx
    obtain ⟨i, _, _, hEq1⟩ := hstep1
    obtain ⟨j, hj, hfeas2, hEq2⟩ := hstep2
    have hCxDef : Cx' = ((policy.order S C₁).drop (i + 1)).toFinset := congrArg Prod.snd hEq1
    have hfst2 : insert y (insert x S) =
        insert (policy.order (insert x S) Cx')[j] (insert x S) := congrArg Prod.fst hEq2
    have hy_eq : (policy.order (insert x S) Cx')[j] = y := by
      have hmem1 : (policy.order (insert x S) Cx')[j] ∈ Cx' :=
        policy.getElem_mem (insert x S) Cx' hj
      have hnotmem : (policy.order (insert x S) Cx')[j] ∉ insert x S :=
        Finset.disjoint_right.mp hdisjSx hmem1
      have hmem2 : (policy.order (insert x S) Cx')[j] ∈ insert y (insert x S) := by
        rw [hfst2]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem2 with hEq | hIn
      · exact hEq
      · exact absurd hIn hnotmem
    have hy_mem_Cx : y ∈ Cx' := hy_eq ▸ policy.getElem_mem (insert x S) Cx' hj
    rw [hCxDef] at hy_mem_Cx
    have hy_in_l : y ∈ policy.order S C₁ :=
      List.mem_of_mem_drop (List.mem_toFinset.mp hy_mem_Cx)
    obtain ⟨k, hk, hlk⟩ := List.getElem_of_mem hy_in_l
    have hfeas_y : inst.IsFeasible (insert y S) := by
      refine inst.isFeasible_of_subset ?_ (hfst2.symm ▸ hfeas2)
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzS
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzS)
    refine ⟨C₁, ((policy.order S C₁).drop (k + 1)).toFinset, hrootS, k, hk, ?_, ?_⟩
    · rwa [hlk]
    · simp [hlk]

/-- Canonical lexicographic basic search tree on a linearly ordered ground set `ι`:
arcs go from `S` to `insert x S` whenever `insert x S` is feasible and `∀ y ∈ S, y < x`. -/
noncomputable def lexSearchTree [LinearOrder ι] (inst : SKMInstance ι) :
    BasicSearchTree inst where
  arcs := by
    classical
    exact Finset.univ.filter fun e : Finset ι × Finset ι ↦
      inst.IsFeasible e.1 ∧ inst.IsFeasible e.2 ∧
        ∃ x : ι, (∀ y ∈ e.1, y < x) ∧ e.2 = insert x e.1
  arcs_subset := by
    intro S S' hmem
    classical
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨hS, hS', x, hlt, rfl⟩ := hmem
    exact ⟨hS, hS', x, fun hxS ↦ lt_irrefl x (hlt x hxS), rfl⟩
  unique_parent := by
    intro S hS hne
    classical
    set m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    refine ⟨S.erase m, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨inst.isFeasible_of_subset (Finset.erase_subset m S) hS, hS, m, ?_, ?_⟩
      · intro y hy
        obtain ⟨hne_y, hyS⟩ := Finset.mem_erase.mp hy
        exact lt_of_le_of_ne (Finset.le_max' S y hyS) hne_y
      · exact (Finset.insert_erase hm_mem).symm
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
      obtain ⟨_, _, x, hlt, hEq⟩ := hP
      have hx_eq_m : x = m := by
        apply le_antisymm
        · exact Finset.le_max' S x (hEq ▸ Finset.mem_insert_self x P)
        · have hm_in : m ∈ insert x P := hEq ▸ hm_mem
          rcases Finset.mem_insert.mp hm_in with rfl | hmP
          · exact le_rfl
          · exact (hlt m hmP).le
      subst hx_eq_m
      ext y
      simp only [Finset.mem_erase]
      constructor
      · intro hyP
        exact ⟨(hlt y hyP).ne, hEq ▸ Finset.mem_insert_of_mem hyP⟩
      · rintro ⟨hym, hyS⟩
        rw [hEq] at hyS
        rcases Finset.mem_insert.mp hyS with rfl | hyP
        · exact absurd rfl hym
        · exact hyP
  closure := by
    intro S x y h1 h2
    classical
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
    obtain ⟨hS, _, _, _, _⟩ := h1
    obtain ⟨_, hSxy, z, hltz, hEqz⟩ := h2
    have hzx : z = y := by
      have hz_mem : z ∈ insert y (insert x S) := hEqz ▸ Finset.mem_insert_self z (insert x S)
      rcases Finset.mem_insert.mp hz_mem with rfl | hz_in
      · rfl
      · exact absurd (hltz z hz_in) (lt_irrefl z)
    subst hzx
    have hSy_feas : inst.IsFeasible (insert z S) :=
      inst.isFeasible_of_subset
        (Finset.insert_subset (Finset.mem_insert_self z _)
          ((Finset.subset_insert x S).trans (Finset.subset_insert z _)))
        hSxy
    exact ⟨hS, hSy_feas, z, fun u hu ↦ hltz u (Finset.mem_insert_of_mem hu), rfl⟩

theorem mem_lexSearchTree_arcs_iff [LinearOrder ι] (inst : SKMInstance ι) {S S' : Finset ι} :
    (S, S') ∈ (lexSearchTree inst).arcs ↔
      inst.IsFeasible S ∧ inst.IsFeasible S' ∧
        ∃ x : ι, (∀ y ∈ S, y < x) ∧ S' = insert x S := by
  classical
  change (S, S') ∈ (Finset.univ.filter fun e : Finset ι × Finset ι ↦
    inst.IsFeasible e.1 ∧ inst.IsFeasible e.2 ∧
      ∃ x : ι, (∀ y ∈ e.1, y < x) ∧ e.2 = insert x e.1) ↔ _
  simp

theorem mem_lexSearchTree_candidateSet_iff [LinearOrder ι] (inst : SKMInstance ι)
    {S : Finset ι} {x : ι} :
    x ∈ (lexSearchTree inst).candidateSet S ↔
      inst.IsFeasible S ∧ inst.IsFeasible (insert x S) ∧ ∀ y ∈ S, y < x := by
  rw [(lexSearchTree inst).mem_candidateSet_iff, mem_lexSearchTree_arcs_iff]
  constructor
  · rintro ⟨hS, hxS, z, hlt, hEq⟩
    have hzx : z = x := by
      have hz_mem : z ∈ insert x S := hEq ▸ Finset.mem_insert_self z S
      rcases Finset.mem_insert.mp hz_mem with rfl | hzS
      · rfl
      · exact absurd (hlt z hzS) (lt_irrefl z)
    subst hzx
    exact ⟨hS, hxS, hlt⟩
  · rintro ⟨hS, hxS, hlt⟩
    exact ⟨hS, hxS, x, hlt, rfl⟩

end TreeConstruction

attribute [nolint defsWithUnderscore]
  SKMInstance.val SKMInstance.weight SKMInstance.budget
  SKMInstance.setWeight SKMInstance.IsFeasible SKMInstance.feasibleSets SKMInstance.optValue
  SKMInstance.IsOptimalSolution SKMInstance.setMarginalGain SKMInstance.elemMarginalGain
  SKMInstance.relMarginalGain BasicSearchTree.arcs BasicSearchTree.candidateSet
  BasicSearchTree.parent BasicSearchTree.IsDescendant CandidateOrderPolicy.order
  buildSearchTree lexSearchTree

end Papers.arxiv_2507_16149
