module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Concepción Domínguez, Juan de Dios
   Jaime-Alcántara, "Stable formulations for the Capacitated Facility Location Problem with
   Customer Preferences", arXiv:2507.21944 (arXiv:2507.21944v1),
   https://arxiv.org/abs/2507.21944. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.DiscreteAllocation.PartitionAssignment
public import PaperLib.Optimization.IntegerProgramming.BlockFixing

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Capacitated Facility Location with Customer Preferences

This module formalizes the foundational problem data, Calvete et al. (2020) bilevel formulation,
and the three stability notions (customer stable, pairwise stable, and cyclic-coalition stable
allocations) from Sections 2 and 3 of Domínguez and Jaime-Alcántara, *Stable formulations for the
Capacitated Facility Location Problem with Customer Preferences* (`arXiv:2507.21944v1`).

## Main declarations

- `Papers.arxiv_2507_21944.IsFeasibleAlloc`,
  `Papers.arxiv_2507_21944.IsBinaryLocAlloc`,
  `Papers.arxiv_2507_21944.isBinaryLocAlloc_assignIndicator_iff`,
  `Papers.arxiv_2507_21944.existsUnique_assign_of_isBinaryLocAlloc`: combinatorial and binary
  location-allocation feasibility and their exact correspondence via
  `Optimization.assignIndicator`.
- `Papers.arxiv_2507_21944.cflcpObj`, `Papers.arxiv_2507_21944.cflcpAllocObj`: CFLCP
  location-plus-allocation cost objective.
- `Papers.arxiv_2507_21944.IsPrefMatrix`,
  `Papers.arxiv_2507_21944.IsCalveteFirstLevelFeasible`,
  `Papers.arxiv_2507_21944.IsCalveteSecondLevelFeasible`,
  `Papers.arxiv_2507_21944.calveteSecondLevelObj`,
  `Papers.arxiv_2507_21944.IsCalveteSecondLevelOptimal`,
  `Papers.arxiv_2507_21944.IsCalveteFeasible`,
  `Papers.arxiv_2507_21944.IsCalveteBilevelOptimal`,
  `Papers.arxiv_2507_21944.exists_calveteSecondLevelFeasible_iff`: bilevel formulation of
  Calvete et al. (2020), feasibility cut necessity/sufficiency, and valid inequalities.
- `Papers.arxiv_2507_21944.IsBlockingCustomer`, `Papers.arxiv_2507_21944.IsCustomerStable`,
  `Papers.arxiv_2507_21944.IsBlockingPair`, `Papers.arxiv_2507_21944.IsPairwiseStable`,
  `Papers.arxiv_2507_21944.IsBlockingSet`,
  `Papers.arxiv_2507_21944.IsDistinctPlantBlockingSet`,
  `Papers.arxiv_2507_21944.IsSetBijectionBlockingSet`,
  `Papers.arxiv_2507_21944.IsCyclicCoalitionStable`: three stability definitions and their
  binary-matrix counterparts.

## Source correspondence

Corresponds to `CFLP_with_preferences-FINAL.tex`:

- Section 2, `\eqref{BMCalvete}`, `\eqref{BMCalvete_VI}`:
  `IsPrefMatrix`, `IsCalveteFirstLevelFeasible`, `IsCalveteSecondLevelFeasible`,
  `IsCalveteSecondLevelOptimal`, `IsCalveteFeasible`, `IsCalveteBilevelOptimal`,
  `exists_calveteSecondLevelFeasible_iff`, `IsCalveteSecondLevelFeasible.le_y`.
- Section 3, Definition 1,
  Definition 2, Definition 3: `IsBlockingCustomer`, `IsCustomerStable`, `IsBlockingPair`,
  `IsPairwiseStable`, `IsBlockingSet`, `IsDistinctPlantBlockingSet`,
  `IsSetBijectionBlockingSet`, `IsCyclicCoalitionStable`, `IsCustomerStableSol`,
  `IsPairwiseStableSol`, `IsCyclicCoalitionStableSol`.

## Formalization notes

None in this module (the cardinality vs. multiset note on Definition 3 and Lemma 2 is recorded in
`Papers/arxiv_2507_21944/README.md` under `## Formalization Notes` and in `CyclicCoalition.lean`).
-/

public section

namespace Papers.arxiv_2507_21944

open Optimization

/-! ### Location-allocation feasibility and objectives -/

section Feasibility

section FeasibleAlloc

variable {I J : Type*} [Fintype I] [DecidableEq J]

/-- Combinatorial feasibility of an allocation `assign : I → J` under open plants `openPlants` and
facility capacities `c : J → ℕ`: every customer is assigned to an open plant and each plant `j`
serves at most `c j` customers. -/
def IsFeasibleAlloc (c : J → ℕ) (openPlants : J → Prop) (assign : I → J) : Prop :=
  (∀ i, openPlants (assign i)) ∧
    ∀ j, (Finset.univ.filter fun i ↦ assign i = j).card ≤ c j

lemma isFeasibleAlloc_def (c : J → ℕ) (openPlants : J → Prop) (assign : I → J) :
    IsFeasibleAlloc c openPlants assign =
      ((∀ i, openPlants (assign i)) ∧
        ∀ j, (Finset.univ.filter fun i ↦ assign i = j).card ≤ c j) := by
  rfl

@[simp, grind =]
lemma isFeasibleAlloc_iff {c : J → ℕ} {openPlants : J → Prop} {assign : I → J} :
    IsFeasibleAlloc c openPlants assign ↔
      (∀ i, openPlants (assign i)) ∧
        ∀ j, (Finset.univ.filter fun i ↦ assign i = j).card ≤ c j :=
  Iff.rfl

/-- Total open capacity covers the customer set whenever a feasible allocation exists. -/
theorem sum_c_ge_card_of_isFeasibleAlloc [Fintype J] {c : J → ℕ} {openPlants : J → Prop}
    {assign : I → J} [DecidablePred openPlants] (h : IsFeasibleAlloc c openPlants assign) :
    Fintype.card I ≤ ∑ j ∈ Finset.univ.filter openPlants, c j := by
  calc
    Fintype.card I = (Finset.univ : Finset I).card := rfl
    _ = ∑ j : J, (Finset.univ.filter fun i : I ↦ assign i = j).card :=
      Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
    _ = ∑ j ∈ Finset.univ.filter openPlants,
          (Finset.univ.filter fun i : I ↦ assign i = j).card := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ openPlants]
      have hzero :
          ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ openPlants j),
            (Finset.univ.filter fun i : I ↦ assign i = j).card = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnot : ¬ openPlants j := (Finset.mem_filter.mp hj).2
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ heq
        exact hnot (heq ▸ h.1 i)
      rw [hzero, add_zero]
    _ ≤ ∑ j ∈ Finset.univ.filter openPlants, c j :=
      Finset.sum_le_sum fun j _ ↦ h.2 j

end FeasibleAlloc

section BinaryLocAlloc

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Binary MIP location-allocation feasibility for `(y, x)`: `y` and `x` are binary, every customer
is assigned to exactly one plant, each plant load respects capacity `c j * y j`, and customers are
only assigned to open plants (`x i j ≤ y j`). -/
def IsBinaryLocAlloc (c : J → ℕ) (y : J → ℝ) (x : I → J → ℝ) : Prop :=
  IsBinaryVec y ∧ (∀ i, IsBinaryVec (x i)) ∧
    (∀ i, ∑ j, x i j = 1) ∧ (∀ j, ∑ i, x i j ≤ (c j : ℝ) * y j) ∧ ∀ i j, x i j ≤ y j

lemma isBinaryLocAlloc_def (c : J → ℕ) (y : J → ℝ) (x : I → J → ℝ) :
    IsBinaryLocAlloc c y x =
      (IsBinaryVec y ∧ (∀ i, IsBinaryVec (x i)) ∧
        (∀ i, ∑ j, x i j = 1) ∧ (∀ j, ∑ i, x i j ≤ (c j : ℝ) * y j) ∧ ∀ i j, x i j ≤ y j) := by
  rfl

@[simp, grind =]
lemma isBinaryLocAlloc_iff {c : J → ℕ} {y : J → ℝ} {x : I → J → ℝ} :
    IsBinaryLocAlloc c y x ↔
      IsBinaryVec y ∧ (∀ i, IsBinaryVec (x i)) ∧
        (∀ i, ∑ j, x i j = 1) ∧ (∀ j, ∑ i, x i j ≤ (c j : ℝ) * y j) ∧ ∀ i j, x i j ≤ y j :=
  Iff.rfl

/-- Indicator matrix `assignIndicator (R := ℝ) assign` satisfies `IsBinaryLocAlloc` if and only
if `y` is binary and `assign` is feasible for `{j | y j = 1}`. -/
theorem isBinaryLocAlloc_assignIndicator_iff [DecidableEq J] {c : J → ℕ} {y : J → ℝ}
    (assign : I → J) :
    IsBinaryLocAlloc c y (assignIndicator (R := ℝ) assign) ↔
      IsBinaryVec y ∧ IsFeasibleAlloc c (fun j ↦ y j = 1) assign := by
  constructor
  · rintro ⟨hy, -, -, hcap, hopen⟩
    refine ⟨hy, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hle : (1 : ℝ) ≤ y (assign i) := by
        simpa [assignIndicator_apply] using hopen i (assign i)
      rcases hy (assign i) with h0 | h1
      · linarith
      · exact h1
    · have hle := hcap j
      have hcol : ∑ i : I, assignIndicator (R := ℝ) assign i j =
          ((Finset.univ.filter fun i ↦ assign i = j).card : ℝ) := by
        simp
      rw [hcol] at hle
      rcases hy j with h0 | h1
      · rw [h0, mul_zero] at hle
        have hcard : (Finset.univ.filter fun i : I ↦ assign i = j).card = 0 := by
          have : ((Finset.univ.filter fun i : I ↦ assign i = j).card : ℝ) ≤ 0 := hle
          exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
        rw [hcard]
        exact Nat.zero_le _
      · rw [h1, mul_one] at hle
        exact_mod_cast hle
  · rintro ⟨hy, hopen, hcard⟩
    refine ⟨hy, ?_, ?_, ?_, ?_⟩
    · intro i j
      by_cases hij : assign i = j <;> simp [assignIndicator_apply, hij]
    · intro i
      simp
    · intro j
      have hcol : ∑ i : I, assignIndicator (R := ℝ) assign i j =
          ((Finset.univ.filter fun i ↦ assign i = j).card : ℝ) := by
        simp
      rw [hcol]
      by_cases hj : y j = 1
      · rw [hj, mul_one]
        exact_mod_cast hcard j
      · have hy0 : y j = 0 := (hy j).resolve_right hj
        rw [hy0, mul_zero]
        have hempty : Finset.univ.filter (fun i : I ↦ assign i = j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _ heq
          exact hj (heq ▸ hopen i)
        simp [hempty]
    · intro i j
      rw [assignIndicator_apply]
      split_ifs with hij
      · rw [← hij, hopen i]
      · exact (hy j).nonneg

/-- Every `(y, x)` satisfying `IsBinaryLocAlloc` comes from a unique assignment function
`assign : I → J` feasible for `{j | y j = 1}`. -/
theorem existsUnique_assign_of_isBinaryLocAlloc [DecidableEq J] {c : J → ℕ} {y : J → ℝ}
    {x : I → J → ℝ} (h : IsBinaryLocAlloc c y x) :
    ∃! assign : I → J,
      assignIndicator (R := ℝ) assign = x ∧ IsFeasibleAlloc c (fun j ↦ y j = 1) assign := by
  classical
  have hxbin : PaperLib.UnitCommitment.IsBinaryMatrix (x : Matrix I J ℝ) :=
    (PaperLib.UnitCommitment.isBinaryMatrix_iff _).mpr h.2.1
  have hrow : ∀ i, PaperLib.UnitCommitment.rowSum (x : Matrix I J ℝ) i = 1 := fun i ↦
    (PaperLib.UnitCommitment.rowSum_apply (Matrix.of x) i).trans (h.2.2.1 i)
  obtain ⟨assign, hassign, huniq⟩ := existsUnique_assign_of_isBinaryMatrix_rowSum_eq_one hxbin hrow
  have hfeas : IsFeasibleAlloc c (fun j ↦ y j = 1) assign :=
    ((isBinaryLocAlloc_assignIndicator_iff assign).mp (hassign.symm ▸ h)).2
  exact ⟨assign, ⟨hassign, hfeas⟩, fun a' ha' ↦ huniq a' ha'.1⟩

/-- Total location-plus-allocation cost objective `∑ j, f j * y j + ∑ i, ∑ j, g i j * x i j`. -/
def cflcpObj (f : J → ℝ) (g : I → J → ℝ) (y : J → ℝ) (x : I → J → ℝ) : ℝ :=
  (∑ j, f j * y j) + ∑ i, ∑ j, g i j * x i j

lemma cflcpObj_def (f : J → ℝ) (g : I → J → ℝ) (y : J → ℝ) (x : I → J → ℝ) :
    cflcpObj f g y x = (∑ j, f j * y j) + ∑ i, ∑ j, g i j * x i j := by
  rfl

omit [Fintype J] in
/-- Combinatorial location-plus-allocation cost for open plant set `openPlants` and assignment
`assign`. -/
def cflcpAllocObj (f : J → ℝ) (g : I → J → ℝ) (openPlants : Finset J) (assign : I → J) : ℝ :=
  (∑ j ∈ openPlants, f j) + ∑ i, g i (assign i)

omit [Fintype J] in
lemma cflcpAllocObj_def (f : J → ℝ) (g : I → J → ℝ) (openPlants : Finset J) (assign : I → J) :
    cflcpAllocObj f g openPlants assign = (∑ j ∈ openPlants, f j) + ∑ i, g i (assign i) := by
  rfl

/-- Objective evaluation on `assignIndicator` coincides with `cflcpAllocObj`. -/
theorem cflcpObj_assignIndicator [DecidableEq J] (f : J → ℝ) (g : I → J → ℝ) (y : J → ℝ)
    (hy : IsBinaryVec y) (assign : I → J) [DecidablePred (fun j ↦ y j = 1)] :
    cflcpObj f g y (assignIndicator (R := ℝ) assign) =
      cflcpAllocObj f g (Finset.univ.filter fun j ↦ y j = 1) assign := by
  have hobj := cflcpObj_def f g y (assignIndicator (R := ℝ) assign)
  rw [hobj, cflcpAllocObj_def]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ y j = 1)]
    have h1 : ∑ j ∈ Finset.univ.filter (fun j ↦ y j = 1), f j * y j =
        ∑ j ∈ Finset.univ.filter (fun j ↦ y j = 1), f j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2, mul_one]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ y j = 1), f j * y j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [(hy j).resolve_right (Finset.mem_filter.mp hj).2, mul_zero]
    rw [h1, h0, add_zero]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [assignIndicator_apply]

end BinaryLocAlloc

end Feasibility

/-! ### Calvete et al. (2020) bilevel formulation -/

section CalveteBilevel

section PrefMatrix

variable {I J : Type*}

/-- A numeric preference matrix `p : I → J → ℝ` faithfully represents customer rankings `pref` when
strictly smaller values correspond to strictly preferred facilities:
`p i j < p i j' ↔ (pref i).lt j j'`. -/
def IsPrefMatrix (pref : I → LinearOrder J) (p : I → J → ℝ) : Prop :=
  ∀ i j j', p i j < p i j' ↔ (pref i).lt j j'

lemma isPrefMatrix_def (pref : I → LinearOrder J) (p : I → J → ℝ) :
    IsPrefMatrix pref p = (∀ i j j', p i j < p i j' ↔ (pref i).lt j j') := by
  rfl

@[simp, grind =]
lemma isPrefMatrix_iff {pref : I → LinearOrder J} {p : I → J → ℝ} :
    IsPrefMatrix pref p ↔ ∀ i j j', p i j < p i j' ↔ (pref i).lt j j' :=
  Iff.rfl

end PrefMatrix

section FirstLevel

variable {J : Type*} [Fintype J]

/-- First-level feasibility in Calvete et al. (2020) `\eqref{BMCalvete}`: `y` is binary and
satisfies the global feasibility cut `∑ j, c j * y j ≥ |I|`. -/
def IsCalveteFirstLevelFeasible (I : Type*) [Fintype I] (c : J → ℕ) (y : J → ℝ) : Prop :=
  IsBinaryVec y ∧ (Fintype.card I : ℝ) ≤ ∑ j, (c j : ℝ) * y j

lemma isCalveteFirstLevelFeasible_def (I : Type*) [Fintype I] (c : J → ℕ) (y : J → ℝ) :
    IsCalveteFirstLevelFeasible I c y =
      (IsBinaryVec y ∧ (Fintype.card I : ℝ) ≤ ∑ j, (c j : ℝ) * y j) := by
  rfl

@[simp, grind =]
lemma isCalveteFirstLevelFeasible_iff (I : Type*) [Fintype I] {c : J → ℕ} {y : J → ℝ} :
    IsCalveteFirstLevelFeasible I c y ↔
      IsBinaryVec y ∧ (Fintype.card I : ℝ) ≤ ∑ j, (c j : ℝ) * y j :=
  Iff.rfl

end FirstLevel

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Second-level feasibility in `\eqref{BMCalvete}` for fixed location vector `y`: `x` is binary,
every customer is assigned to one facility, and capacity `∑ i, x i j ≤ c j * y j` holds. -/
def IsCalveteSecondLevelFeasible (c : J → ℕ) (y : J → ℝ) (x : I → J → ℝ) : Prop :=
  (∀ i, IsBinaryVec (x i)) ∧ (∀ i, ∑ j, x i j = 1) ∧ ∀ j, ∑ i, x i j ≤ (c j : ℝ) * y j

lemma isCalveteSecondLevelFeasible_def (c : J → ℕ) (y : J → ℝ) (x : I → J → ℝ) :
    IsCalveteSecondLevelFeasible c y x =
      ((∀ i, IsBinaryVec (x i)) ∧ (∀ i, ∑ j, x i j = 1) ∧ ∀ j, ∑ i, x i j ≤ (c j : ℝ) * y j) := by
  rfl

@[simp, grind =]
lemma isCalveteSecondLevelFeasible_iff {c : J → ℕ} {y : J → ℝ} {x : I → J → ℝ} :
    IsCalveteSecondLevelFeasible c y x ↔
      (∀ i, IsBinaryVec (x i)) ∧ (∀ i, ∑ j, x i j = 1) ∧ ∀ j, ∑ i, x i j ≤ (c j : ℝ) * y j :=
  Iff.rfl

/-- Second-level objective `∑ i, ∑ j, p i j * x i j` in `\eqref{BMCalvete_OF2}`. -/
def calveteSecondLevelObj (p : I → J → ℝ) (x : I → J → ℝ) : ℝ :=
  ∑ i, ∑ j, p i j * x i j

lemma calveteSecondLevelObj_def (p : I → J → ℝ) (x : I → J → ℝ) :
    calveteSecondLevelObj p x = ∑ i, ∑ j, p i j * x i j := by
  rfl

/-- Second-level optimality in `\eqref{BMCalvete}`: `x` is second-level feasible for `y` and
minimizes `calveteSecondLevelObj p`. -/
def IsCalveteSecondLevelOptimal (c : J → ℕ) (p : I → J → ℝ) (y : J → ℝ) (x : I → J → ℝ) : Prop :=
  IsCalveteSecondLevelFeasible c y x ∧
    ∀ x', IsCalveteSecondLevelFeasible c y x' →
      calveteSecondLevelObj p x ≤ calveteSecondLevelObj p x'

lemma isCalveteSecondLevelOptimal_def (c : J → ℕ) (p : I → J → ℝ) (y : J → ℝ) (x : I → J → ℝ) :
    IsCalveteSecondLevelOptimal c p y x =
      (IsCalveteSecondLevelFeasible c y x ∧
        ∀ x', IsCalveteSecondLevelFeasible c y x' →
          calveteSecondLevelObj p x ≤ calveteSecondLevelObj p x') := by
  rfl

@[simp, grind =]
lemma isCalveteSecondLevelOptimal_iff {c : J → ℕ} {p : I → J → ℝ} {y : J → ℝ} {x : I → J → ℝ} :
    IsCalveteSecondLevelOptimal c p y x ↔
      IsCalveteSecondLevelFeasible c y x ∧
        ∀ x', IsCalveteSecondLevelFeasible c y x' →
          calveteSecondLevelObj p x ≤ calveteSecondLevelObj p x' :=
  Iff.rfl

/-- Full bilevel feasibility in `\eqref{BMCalvete}`: `y` is first-level feasible and `x` is an
optimal second-level response for `y`. -/
def IsCalveteFeasible (c : J → ℕ) (p : I → J → ℝ) (y : J → ℝ) (x : I → J → ℝ) : Prop :=
  IsCalveteFirstLevelFeasible I c y ∧ IsCalveteSecondLevelOptimal c p y x

lemma isCalveteFeasible_def (c : J → ℕ) (p : I → J → ℝ) (y : J → ℝ) (x : I → J → ℝ) :
    IsCalveteFeasible c p y x =
      (IsCalveteFirstLevelFeasible I c y ∧ IsCalveteSecondLevelOptimal c p y x) := by
  rfl

@[simp, grind =]
lemma isCalveteFeasible_iff {c : J → ℕ} {p : I → J → ℝ} {y : J → ℝ} {x : I → J → ℝ} :
    IsCalveteFeasible c p y x ↔
      IsCalveteFirstLevelFeasible I c y ∧ IsCalveteSecondLevelOptimal c p y x :=
  Iff.rfl

/-- Full bilevel optimality in `\eqref{BMCalvete_OF1}`–`\eqref{BMCalvete_Xbinarias}`: `(y, x)` is
bilevel feasible and minimizes the first-level location-plus-allocation cost `cflcpObj f g` among
all bilevel feasible pairs `(y', x')`. -/
def IsCalveteBilevelOptimal (c : J → ℕ) (f : J → ℝ) (g : I → J → ℝ) (p : I → J → ℝ)
    (y : J → ℝ) (x : I → J → ℝ) : Prop :=
  IsCalveteFeasible c p y x ∧
    ∀ y' x', IsCalveteFeasible c p y' x' → cflcpObj f g y x ≤ cflcpObj f g y' x'

lemma isCalveteBilevelOptimal_def (c : J → ℕ) (f : J → ℝ) (g : I → J → ℝ) (p : I → J → ℝ)
    (y : J → ℝ) (x : I → J → ℝ) :
    IsCalveteBilevelOptimal c f g p y x =
      (IsCalveteFeasible c p y x ∧
        ∀ y' x', IsCalveteFeasible c p y' x' → cflcpObj f g y x ≤ cflcpObj f g y' x') := by
  rfl

@[simp, grind =]
lemma isCalveteBilevelOptimal_iff {c : J → ℕ} {f : J → ℝ} {g : I → J → ℝ} {p : I → J → ℝ}
    {y : J → ℝ} {x : I → J → ℝ} :
    IsCalveteBilevelOptimal c f g p y x ↔
      IsCalveteFeasible c p y x ∧
        ∀ y' x', IsCalveteFeasible c p y' x' → cflcpObj f g y x ≤ cflcpObj f g y' x' :=
  Iff.rfl

/-- Redundant valid inequalities `\eqref{BMCalvete_VI}`: whenever `y` is binary, any second-level
feasible allocation `x` automatically satisfies `x i j ≤ y j` for all `i, j`. -/
theorem IsCalveteSecondLevelFeasible.le_y {c : J → ℕ} {y : J → ℝ} {x : I → J → ℝ}
    (hy : IsBinaryVec y) (hx : IsCalveteSecondLevelFeasible c y x) (i : I) (j : J) :
    x i j ≤ y j := by
  rcases hy j with h0 | h1
  · have hsum : ∑ i' : I, x i' j ≤ 0 := by simpa [h0] using hx.2.2 j
    have hnonneg : ∀ i' ∈ Finset.univ, 0 ≤ x i' j := fun i' _ ↦ (hx.1 i' j).nonneg
    have hle0 : x i j ≤ 0 :=
      (Finset.single_le_sum hnonneg (Finset.mem_univ i)).trans hsum
    exact hle0.trans (le_of_eq h0.symm)
  · exact (hx.1 i j).le_one.trans (le_of_eq h1.symm)

/-- Second-level feasibility implies `IsBinaryLocAlloc` when `y` is binary. -/
theorem IsCalveteSecondLevelFeasible.isBinaryLocAlloc {c : J → ℕ} {y : J → ℝ} {x : I → J → ℝ}
    (hy : IsBinaryVec y) (hx : IsCalveteSecondLevelFeasible c y x) :
    IsBinaryLocAlloc c y x :=
  ⟨hy, hx.1, hx.2.1, hx.2.2, hx.le_y hy⟩

private lemma exists_fin_slot_of_sum_ge {n : ℕ} (cap : Fin n → ℕ) (k : ℕ)
    (hk : k < ∑ j : Fin n, cap j) :
    ∃ (j : Fin n) (s : ℕ), s < cap j ∧ (∑ j' : Fin n with j' < j, cap j') + s = k := by
  induction n with
  | zero => simp at hk
  | succ n ih =>
    rw [Fin.sum_univ_castSucc] at hk
    by_cases hk_lt : k < ∑ j : Fin n, cap j.castSucc
    · obtain ⟨j, s, hs, hsum⟩ := ih (fun j ↦ cap j.castSucc) hk_lt
      refine ⟨j.castSucc, s, hs, ?_⟩
      have hfilt : (Finset.univ.filter fun j' : Fin (n + 1) ↦ j' < j.castSucc) =
          (Finset.univ.filter fun j' : Fin n ↦ j' < j).map Fin.castSuccEmb := by
        ext a
        cases a using Fin.lastCases with
        | last => simp [not_lt.mpr (Fin.le_last j.castSucc), Fin.castSucc_ne_last]
        | cast a => simp
      rw [hfilt, Finset.sum_map]
      exact hsum
    · have hk_ge : ∑ j : Fin n, cap j.castSucc ≤ k := not_lt.mp hk_lt
      refine ⟨Fin.last n, k - ∑ j : Fin n, cap j.castSucc, by omega, ?_⟩
      have hfilt : (Finset.univ.filter fun j' : Fin (n + 1) ↦ j' < Fin.last n) =
          Finset.univ.map Fin.castSuccEmb := by
        ext a
        cases a using Fin.lastCases with
        | last => simp [Fin.castSucc_ne_last]
        | cast a => simp [Fin.castSucc_lt_last]
      rw [hfilt, Finset.sum_map]
      exact Nat.add_sub_cancel' hk_ge

/-- Necessity and sufficiency of the global feasibility cut `\eqref{BMCalvete_FeasibilityCut}`:
for any binary `y`, a second-level feasible allocation `x` exists if and only if
`∑ j, c j * y j ≥ |I|`. -/
theorem exists_calveteSecondLevelFeasible_iff (c : J → ℕ) {y : J → ℝ} (hy : IsBinaryVec y) :
    (∃ x : I → J → ℝ, IsCalveteSecondLevelFeasible c y x) ↔
      IsCalveteFirstLevelFeasible I c y := by
  classical
  let cap : J → ℕ := fun j ↦ if y j = 1 then c j else 0
  have hcap_sum : ∑ j : J, (c j : ℝ) * y j = ((∑ j : J, cap j : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hy j with h0 | h1
    · simp [cap, h0]
    · simp [cap, h1]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨hy, ?_⟩
    have hI : (Fintype.card I : ℝ) = ∑ j : J, ∑ i : I, x i j := by
      rw [Finset.sum_comm]
      simp [hx.2.1]
    rw [hI]
    exact Finset.sum_le_sum fun j _ ↦ hx.2.2 j
  · rintro ⟨-, hcut⟩
    rw [hcap_sum] at hcut
    have hnat : Fintype.card I ≤ ∑ j : J, cap j := by exact_mod_cast hcut
    let eI := Fintype.equivFin I
    let eJ := Fintype.equivFin J
    let capFin : Fin (Fintype.card J) → ℕ := fun j ↦ cap (eJ.symm j)
    have hcapFin : Fintype.card I ≤ ∑ j : Fin (Fintype.card J), capFin j := by
      simpa [capFin, Fintype.sum_equiv eJ.symm] using hnat
    have hslot : ∀ k : Fin (Fintype.card I), ∃ p : Fin (Fintype.card J) × ℕ,
        p.2 < capFin p.1 ∧ (∑ j' : Fin (Fintype.card J) with j' < p.1, capFin j') + p.2 = k.1 :=
      fun k ↦ by
        obtain ⟨j, s, hs, hsum⟩ := exists_fin_slot_of_sum_ge capFin k.1 (lt_of_lt_of_le k.2 hcapFin)
        exact ⟨(j, s), hs, hsum⟩
    choose slot hslot_lt hslot_eq using hslot
    have hslot_inj : Function.Injective slot := by
      intro k₁ k₂ heq
      apply Fin.ext
      rw [← hslot_eq k₁, ← hslot_eq k₂, heq]
    let assign : I → J := fun i ↦ eJ.symm (slot (eI i)).1
    refine ⟨assignIndicator (R := ℝ) assign, ?_⟩
    have hfeas : IsFeasibleAlloc c (fun j ↦ y j = 1) assign := by
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hpos : 0 < cap (assign i) := by
          change 0 < capFin (slot (eI i)).1
          exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hslot_lt (eI i))
        by_contra hyne
        simp [cap, hyne] at hpos
      · let j' : Fin (Fintype.card J) := eJ j
        have hinj : Set.InjOn (fun i : I ↦ (slot (eI i)).2)
            (Finset.univ.filter fun i : I ↦ assign i = j : Set I) := by
          intro i₁ hi₁ i₂ hi₂ heq
          have ha₁ : (slot (eI i₁)).1 = j' := by
            have h := congrArg eJ (Finset.mem_filter.mp hi₁).2
            simpa [assign, j'] using h
          have ha₂ : (slot (eI i₂)).1 = j' := by
            have h := congrArg eJ (Finset.mem_filter.mp hi₂).2
            simpa [assign, j'] using h
          have hpair : slot (eI i₁) = slot (eI i₂) := Prod.ext (ha₁.trans ha₂.symm) heq
          exact eI.injective (hslot_inj hpair)
        have himg : (Finset.univ.filter fun i : I ↦ assign i = j).image
            (fun i : I ↦ (slot (eI i)).2) ⊆ Finset.range (cap j) := by
          intro s hs
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
          rw [Finset.mem_range]
          have ha : (slot (eI i)).1 = j' := by
            have h := congrArg eJ (Finset.mem_filter.mp hi).2
            simpa [assign, j'] using h
          have hlt := hslot_lt (eI i)
          have hcap_eq : capFin (slot (eI i)).1 = cap j := by
            simp [capFin, ha, j']
          exact hcap_eq ▸ hlt
        calc
          (Finset.univ.filter fun i : I ↦ assign i = j).card
              = ((Finset.univ.filter fun i : I ↦ assign i = j).image
                  (fun i : I ↦ (slot (eI i)).2)).card :=
            (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (cap j)).card := Finset.card_le_card himg
          _ = cap j := Finset.card_range _
          _ ≤ c j := by
            by_cases hj : y j = 1 <;> simp [cap, hj]
    have hloc := (isBinaryLocAlloc_assignIndicator_iff assign).mpr ⟨hy, hfeas⟩
    exact ⟨hloc.2.1, hloc.2.2.1, hloc.2.2.2.1⟩

end CalveteBilevel

/-! ### Three stability concepts (Definitions 1, 2, 3) -/

section Stability

section PredsNoFintype

variable {I J : Type*}

/-- **Definition 2:** A pair `(i, i')` of customers assigned to distinct plants is a *blocking pair*
if `i` prefers `assign i'` over `assign i` and `i'` prefers `assign i` over `assign i'`. -/
def IsBlockingPair (pref : I → LinearOrder J) (assign : I → J) (i i' : I) : Prop :=
  assign i ≠ assign i' ∧ (pref i).lt (assign i') (assign i) ∧ (pref i').lt (assign i) (assign i')

lemma isBlockingPair_def (pref : I → LinearOrder J) (assign : I → J) (i i' : I) :
    IsBlockingPair pref assign i i' =
      (assign i ≠ assign i' ∧
        (pref i).lt (assign i') (assign i) ∧ (pref i').lt (assign i) (assign i')) := by
  rfl

@[simp, grind =]
lemma isBlockingPair_iff {pref : I → LinearOrder J} {assign : I → J} {i i' : I} :
    IsBlockingPair pref assign i i' ↔
      assign i ≠ assign i' ∧
        (pref i).lt (assign i') (assign i) ∧ (pref i').lt (assign i) (assign i') :=
  Iff.rfl

/-- **Definition 3 (customer-permutation form):** A subset `S : Finset I` of size `|S| ≥ 3` is a
*blocking set* if there exists a permutation `γ : Equiv.Perm S` such that every `i ∈ S` strictly
prefers `assign (γ i)` to `assign i`. -/
def IsBlockingSet (pref : I → LinearOrder J) (assign : I → J) (S : Finset I) : Prop :=
  3 ≤ S.card ∧ ∃ γ : Equiv.Perm S, ∀ i : S, (pref i.1).lt (assign (γ i).1) (assign i.1)

lemma isBlockingSet_def (pref : I → LinearOrder J) (assign : I → J) (S : Finset I) :
    IsBlockingSet pref assign S =
      (3 ≤ S.card ∧ ∃ γ : Equiv.Perm S, ∀ i : S, (pref i.1).lt (assign (γ i).1) (assign i.1)) := by
  rfl

@[simp, grind =]
lemma isBlockingSet_iff {pref : I → LinearOrder J} {assign : I → J} {S : Finset I} :
    IsBlockingSet pref assign S ↔
      3 ≤ S.card ∧ ∃ γ : Equiv.Perm S, ∀ i : S, (pref i.1).lt (assign (γ i).1) (assign i.1) :=
  Iff.rfl

/-- Distinct-plant blocking set: a blocking set `S` whose assigned plants `assign i` (`i ∈ S`) are
all pairwise distinct. -/
def IsDistinctPlantBlockingSet (pref : I → LinearOrder J) (assign : I → J) (S : Finset I) : Prop :=
  IsBlockingSet pref assign S ∧ Set.InjOn assign (S : Set I)

lemma isDistinctPlantBlockingSet_def (pref : I → LinearOrder J) (assign : I → J) (S : Finset I) :
    IsDistinctPlantBlockingSet pref assign S =
      (IsBlockingSet pref assign S ∧ Set.InjOn assign (S : Set I)) := by
  rfl

@[simp, grind =]
lemma isDistinctPlantBlockingSet_iff {pref : I → LinearOrder J} {assign : I → J} {S : Finset I} :
    IsDistinctPlantBlockingSet pref assign S ↔
      IsBlockingSet pref assign S ∧ Set.InjOn assign (S : Set I) :=
  Iff.rfl

/-- **Definition 3 (set-bijection reading):** A subset `S : Finset I` (`|S| ≥ 3`) admits a
bijection `γ : S ≃ S.image assign` onto the image set of assigned plants such that every `i ∈ S`
strictly prefers `γ i` to `assign i`. Because `S` and `S.image assign` are finite sets of equal
cardinality, such a bijection exists if and only if `S` is a distinct-plant blocking set. -/
def IsSetBijectionBlockingSet [DecidableEq J] (pref : I → LinearOrder J) (assign : I → J)
    (S : Finset I) : Prop :=
  3 ≤ S.card ∧ ∃ γ : S ≃ S.image assign, ∀ i : S, (pref i.1).lt (γ i).1 (assign i.1)

lemma isSetBijectionBlockingSet_def [DecidableEq J] (pref : I → LinearOrder J)
    (assign : I → J) (S : Finset I) :
    IsSetBijectionBlockingSet pref assign S =
      (3 ≤ S.card ∧ ∃ γ : S ≃ S.image assign, ∀ i : S, (pref i.1).lt (γ i).1 (assign i.1)) := by
  rfl

@[simp, grind =]
lemma isSetBijectionBlockingSet_iff [DecidableEq J] {pref : I → LinearOrder J}
    {assign : I → J} {S : Finset I} :
    IsSetBijectionBlockingSet pref assign S ↔
      3 ≤ S.card ∧ ∃ γ : S ≃ S.image assign, ∀ i : S, (pref i.1).lt (γ i).1 (assign i.1) :=
  Iff.rfl

/-- A set `S` admits a set-bijection blocking assignment onto `S.image assign` if and only if
`S` is a distinct-plant blocking set (`IsDistinctPlantBlockingSet`). -/
theorem isSetBijectionBlockingSet_iff_isDistinctPlantBlockingSet [DecidableEq J]
    (pref : I → LinearOrder J) (assign : I → J) (S : Finset I) :
    IsSetBijectionBlockingSet pref assign S ↔ IsDistinctPlantBlockingSet pref assign S := by
  rw [isSetBijectionBlockingSet_iff, isDistinctPlantBlockingSet_iff, isBlockingSet_iff]
  constructor
  · rintro ⟨hcard, γ, hγ⟩
    have hcard_eq : (S.image assign).card = S.card := by
      simpa using (Fintype.card_congr γ).symm
    have hinj : Set.InjOn assign (S : Set I) := Finset.card_image_iff.mp hcard_eq
    let e : S ≃ S.image assign := Equiv.ofBijective
      (fun i ↦ ⟨assign i.1, Finset.mem_image_of_mem assign i.2⟩)
      ⟨fun a b hab ↦ Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab)),
       fun ⟨j, hj⟩ ↦ by
         obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
         exact ⟨⟨i, hi⟩, rfl⟩⟩
    refine ⟨⟨hcard, γ.trans e.symm, fun i ↦ ?_⟩, hinj⟩
    have heq : assign ((γ.trans e.symm) i).1 = (γ i).1 :=
      congrArg Subtype.val (e.apply_symm_apply (γ i))
    exact heq ▸ hγ i
  · rintro ⟨⟨hcard, γ, hγ⟩, hinj⟩
    let e : S ≃ S.image assign := Equiv.ofBijective
      (fun i ↦ ⟨assign i.1, Finset.mem_image_of_mem assign i.2⟩)
      ⟨fun a b hab ↦ Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab)),
       fun ⟨j, hj⟩ ↦ by
         obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
         exact ⟨⟨i, hi⟩, rfl⟩⟩
    exact ⟨hcard, γ.trans e, fun i ↦ hγ i⟩

end PredsNoFintype

section StabilityPreds

variable {I J : Type*} [Fintype I] [DecidableEq J]

/-- **Definition 1:** Customer `i` is a *blocking customer* for
`assign` if there exists an open undersubscribed plant `j'` that `i` strictly prefers to
`assign i`. -/
def IsBlockingCustomer (c : J → ℕ) (pref : I → LinearOrder J)
    (openPlants : J → Prop) (assign : I → J) (i : I) : Prop :=
  ∃ j' : J, (pref i).lt j' (assign i) ∧ openPlants j' ∧
    (Finset.univ.filter fun i' ↦ assign i' = j').card < c j'

lemma isBlockingCustomer_def (c : J → ℕ) (pref : I → LinearOrder J)
    (openPlants : J → Prop) (assign : I → J) (i : I) :
    IsBlockingCustomer c pref openPlants assign i =
      (∃ j' : J, (pref i).lt j' (assign i) ∧ openPlants j' ∧
        (Finset.univ.filter fun i' ↦ assign i' = j').card < c j') := by
  rfl

@[simp, grind =]
lemma isBlockingCustomer_iff {c : J → ℕ} {pref : I → LinearOrder J}
    {openPlants : J → Prop} {assign : I → J} {i : I} :
    IsBlockingCustomer c pref openPlants assign i ↔
      ∃ j' : J, (pref i).lt j' (assign i) ∧ openPlants j' ∧
        (Finset.univ.filter fun i' ↦ assign i' = j').card < c j' :=
  Iff.rfl

/-- **Definition 1:** A feasible allocation `(openPlants, assign)`
is *customer stable* if it admits no blocking customers. -/
def IsCustomerStable (c : J → ℕ) (pref : I → LinearOrder J)
    (openPlants : J → Prop) (assign : I → J) : Prop :=
  IsFeasibleAlloc c openPlants assign ∧ ∀ i, ¬ IsBlockingCustomer c pref openPlants assign i

lemma isCustomerStable_def (c : J → ℕ) (pref : I → LinearOrder J)
    (openPlants : J → Prop) (assign : I → J) :
    IsCustomerStable c pref openPlants assign =
      (IsFeasibleAlloc c openPlants assign ∧
        ∀ i, ¬ IsBlockingCustomer c pref openPlants assign i) := by
  rfl

@[simp, grind =]
lemma isCustomerStable_iff {c : J → ℕ} {pref : I → LinearOrder J}
    {openPlants : J → Prop} {assign : I → J} :
    IsCustomerStable c pref openPlants assign ↔
      IsFeasibleAlloc c openPlants assign ∧
        ∀ i, ¬ IsBlockingCustomer c pref openPlants assign i :=
  Iff.rfl

/-- **Definition 2:** A feasible allocation `(openPlants, assign)` is *pairwise stable* if it is
customer stable and admits no blocking pairs. -/
def IsPairwiseStable (c : J → ℕ) (pref : I → LinearOrder J)
    (openPlants : J → Prop) (assign : I → J) : Prop :=
  IsCustomerStable c pref openPlants assign ∧ ∀ i i', ¬ IsBlockingPair pref assign i i'

lemma isPairwiseStable_def (c : J → ℕ) (pref : I → LinearOrder J)
    (openPlants : J → Prop) (assign : I → J) :
    IsPairwiseStable c pref openPlants assign =
      (IsCustomerStable c pref openPlants assign ∧ ∀ i i', ¬ IsBlockingPair pref assign i i') := by
  rfl

@[simp, grind =]
lemma isPairwiseStable_iff {c : J → ℕ} {pref : I → LinearOrder J}
    {openPlants : J → Prop} {assign : I → J} :
    IsPairwiseStable c pref openPlants assign ↔
      IsCustomerStable c pref openPlants assign ∧ ∀ i i', ¬ IsBlockingPair pref assign i i' :=
  Iff.rfl

/-- **Definition 3:** A feasible allocation `(openPlants, assign)` is *cyclic-coalition stable* if
it admits no blocking customers, no blocking pairs, and no blocking sets. -/
def IsCyclicCoalitionStable (c : J → ℕ) (pref : I → LinearOrder J)
    (openPlants : J → Prop) (assign : I → J) : Prop :=
  IsPairwiseStable c pref openPlants assign ∧ ∀ S : Finset I, ¬ IsBlockingSet pref assign S

lemma isCyclicCoalitionStable_def (c : J → ℕ) (pref : I → LinearOrder J)
    (openPlants : J → Prop) (assign : I → J) :
    IsCyclicCoalitionStable c pref openPlants assign =
      (IsPairwiseStable c pref openPlants assign ∧
        ∀ S : Finset I, ¬ IsBlockingSet pref assign S) := by
  rfl

@[simp, grind =]
lemma isCyclicCoalitionStable_iff {c : J → ℕ} {pref : I → LinearOrder J}
    {openPlants : J → Prop} {assign : I → J} :
    IsCyclicCoalitionStable c pref openPlants assign ↔
      IsPairwiseStable c pref openPlants assign ∧ ∀ S : Finset I, ¬ IsBlockingSet pref assign S :=
  Iff.rfl

theorem IsPairwiseStable.isCustomerStable {c : J → ℕ} {pref : I → LinearOrder J}
    {openPlants : J → Prop} {assign : I → J}
    (h : IsPairwiseStable c pref openPlants assign) :
    IsCustomerStable c pref openPlants assign :=
  h.1

theorem IsCyclicCoalitionStable.isPairwiseStable {c : J → ℕ} {pref : I → LinearOrder J}
    {openPlants : J → Prop} {assign : I → J}
    (h : IsCyclicCoalitionStable c pref openPlants assign) :
    IsPairwiseStable c pref openPlants assign :=
  h.1

theorem IsCyclicCoalitionStable.isCustomerStable {c : J → ℕ} {pref : I → LinearOrder J}
    {openPlants : J → Prop} {assign : I → J}
    (h : IsCyclicCoalitionStable c pref openPlants assign) :
    IsCustomerStable c pref openPlants assign :=
  h.1.1

end StabilityPreds

section StabilitySols

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Binary-matrix `(y, x)` counterpart of `IsCustomerStable`. -/
def IsCustomerStableSol (c : J → ℕ) (pref : I → LinearOrder J)
    (y : J → ℝ) (x : I → J → ℝ) : Prop :=
  ∃ assign : I → J,
    assignIndicator (R := ℝ) assign = x ∧ IsBinaryLocAlloc c y x ∧
      IsCustomerStable c pref (fun j ↦ y j = 1) assign

/-- Binary-matrix `(y, x)` counterpart of `IsPairwiseStable`. -/
def IsPairwiseStableSol (c : J → ℕ) (pref : I → LinearOrder J)
    (y : J → ℝ) (x : I → J → ℝ) : Prop :=
  ∃ assign : I → J,
    assignIndicator (R := ℝ) assign = x ∧ IsBinaryLocAlloc c y x ∧
      IsPairwiseStable c pref (fun j ↦ y j = 1) assign

/-- Binary-matrix `(y, x)` counterpart of `IsCyclicCoalitionStable`. -/
def IsCyclicCoalitionStableSol (c : J → ℕ) (pref : I → LinearOrder J)
    (y : J → ℝ) (x : I → J → ℝ) : Prop :=
  ∃ assign : I → J,
    assignIndicator (R := ℝ) assign = x ∧ IsBinaryLocAlloc c y x ∧
      IsCyclicCoalitionStable c pref (fun j ↦ y j = 1) assign

lemma isCustomerStableSol_def (c : J → ℕ) (pref : I → LinearOrder J)
    (y : J → ℝ) (x : I → J → ℝ) :
    IsCustomerStableSol c pref y x =
      (∃ assign : I → J, assignIndicator (R := ℝ) assign = x ∧ IsBinaryLocAlloc c y x ∧
        IsCustomerStable c pref (fun j ↦ y j = 1) assign) := by
  rfl

@[simp, grind =]
lemma isCustomerStableSol_iff {c : J → ℕ} {pref : I → LinearOrder J}
    {y : J → ℝ} {x : I → J → ℝ} :
    IsCustomerStableSol c pref y x ↔
      ∃ assign : I → J, assignIndicator (R := ℝ) assign = x ∧ IsBinaryLocAlloc c y x ∧
        IsCustomerStable c pref (fun j ↦ y j = 1) assign :=
  Iff.rfl

lemma isPairwiseStableSol_def (c : J → ℕ) (pref : I → LinearOrder J)
    (y : J → ℝ) (x : I → J → ℝ) :
    IsPairwiseStableSol c pref y x =
      (∃ assign : I → J, assignIndicator (R := ℝ) assign = x ∧ IsBinaryLocAlloc c y x ∧
        IsPairwiseStable c pref (fun j ↦ y j = 1) assign) := by
  rfl

@[simp, grind =]
lemma isPairwiseStableSol_iff {c : J → ℕ} {pref : I → LinearOrder J}
    {y : J → ℝ} {x : I → J → ℝ} :
    IsPairwiseStableSol c pref y x ↔
      ∃ assign : I → J, assignIndicator (R := ℝ) assign = x ∧ IsBinaryLocAlloc c y x ∧
        IsPairwiseStable c pref (fun j ↦ y j = 1) assign :=
  Iff.rfl

lemma isCyclicCoalitionStableSol_def (c : J → ℕ) (pref : I → LinearOrder J)
    (y : J → ℝ) (x : I → J → ℝ) :
    IsCyclicCoalitionStableSol c pref y x =
      (∃ assign : I → J, assignIndicator (R := ℝ) assign = x ∧ IsBinaryLocAlloc c y x ∧
        IsCyclicCoalitionStable c pref (fun j ↦ y j = 1) assign) := by
  rfl

@[simp, grind =]
lemma isCyclicCoalitionStableSol_iff {c : J → ℕ} {pref : I → LinearOrder J}
    {y : J → ℝ} {x : I → J → ℝ} :
    IsCyclicCoalitionStableSol c pref y x ↔
      ∃ assign : I → J, assignIndicator (R := ℝ) assign = x ∧ IsBinaryLocAlloc c y x ∧
        IsCyclicCoalitionStable c pref (fun j ↦ y j = 1) assign :=
  Iff.rfl

end StabilitySols

end Stability

end Papers.arxiv_2507_21944
