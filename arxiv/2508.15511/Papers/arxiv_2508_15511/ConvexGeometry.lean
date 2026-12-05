module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Mata, "Infinite convex geometries with
   lower semi-modularity and join semi-distributivity", arXiv:2508.15511,
   https://arxiv.org/abs/2508.15511. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphConvexity.Basic
public import PaperLib.ModelTheory.Algebra.Lattice
public import PaperLib.Order.Closure.ImplicationalBase.ClosureSystem
public import Mathlib.Order.Closure
public import Mathlib.Order.Irreducible
public import Mathlib.Order.ModularLattice
public import Mathlib.Order.Sublattice
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Mathlib.Order.Atoms.Finite
import Mathlib.Tactic.FinCases

/-!
# Convex Geometries, Generating Chains, and Lattice Representation

This module formalizes convex geometries via grounded ("algebraic") closure operators with the
anti-exchange property, intersection-closed set families with Marti's separation property,
generation by downsets of linear-order chains with convex dimension, and the finite lattice
representation theorem equating finite nontrivial convex geometries with finite nontrivial
join-semidistributive lower-semimodular lattices under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_15511.IsGroundedClosureOperator`,
  `Papers.arxiv_2508_15511.HasClosureAntiExchange`,
  `Papers.arxiv_2508_15511.IsOperatorConvexGeometry`,
  `Papers.arxiv_2508_15511.OperatorConvexGeometry`: grounded closure operators and operator
  convex geometries on `Set X`.
- `Papers.arxiv_2508_15511.IsSetConvexGeometry`,
  `Papers.arxiv_2508_15511.SetConvexGeometry`,
  `Papers.arxiv_2508_15511.operatorEquivSetConvexGeometry`: set-system convex geometries and
  their canonical bijection with operator convex geometries.
- `Papers.arxiv_2508_15511.ClosedSet`: the complete lattice of closed sets of an intersection-
  closed set family, equipped with `FirstOrder.Lattice.CompatibleLattice`.
- `Papers.arxiv_2508_15511.chainDownsets`,
  `Papers.arxiv_2508_15511.chainsGeneratedFamily`,
  `Papers.arxiv_2508_15511.isSetConvexGeometry_chainsGeneratedFamily`,
  `Papers.arxiv_2508_15511.isSetConvexGeometry_iff_exists_chainsGeneratedFamily`,
  `Papers.arxiv_2508_15511.convexDim`: chain downset generation, Edelman–Jamison finite chain
  representation, and convex dimension.
- `Papers.arxiv_2508_15511.IsJoinSemidistributive`,
  `Papers.arxiv_2508_15511.isJoinSemidistributive_closedSet`,
  `Papers.arxiv_2508_15511.isLowerModularLattice_closedSet`,
  `Papers.arxiv_2508_15511.exists_finite_setConvexGeometry_orderIso`,
  `Papers.arxiv_2508_15511.finite_lattice_isomorphic_convexGeometry_iff`: join-semidistributivity
  and the Adaricheva–Gorbunov–Tumanov / Edelman finite lattice representation theorem.

## Source correspondence

Corresponds to
`Infinite-convex-geometries-with-lower-semi-modularity-and-join-semi-distributivity.tex`:
- Section 2 (`Preliminaries`, lines 58–117): grounded closure operators, operator and set-system
  convex geometries, generating chains of downsets, and convex dimension `cdim`.
- Section 4 (`Defining finite Convex Geometries by Formulas`, lines 204–223): lattice
  characterization of finite convex geometries via join-semidistributivity `(JSD)` and lower
  semimodularity `(LSM)`.

## Formalization Notes

- In Section 2, the set-system definition of a convex geometry (lines 85–95) states anti-exchange
  separation for all `x, y ∈ X` with `x ≠ y` without requiring `x, y ∉ A`, and omits `∅ ∈ α`.
  Taking `A = X = ⋂ ∅ ∈ α` refutes the literal separation clause on every ground set with at least
  two elements (`not_isLiteralDef23`), and omitting `∅ ∈ α` admits non-grounded closure systems
  (`nonGroundedExampleFin2`) violating `α(∅) = ∅`. Restoring `x ∉ A`, `y ∉ A`, and `∅ ∈ α`
  recovers exact equivalence (`operatorEquivSetConvexGeometry`).
-/

@[expose] public section

namespace Papers.arxiv_2508_15511

/-! ### 1. Grounded Closure Operators and Operator Convex Geometries -/

section OperatorConvexGeometry

variable {X : Type*}

/-- A closure operator `c : ClosureOperator (Set X)` is *grounded* (called an *algebraic closure
operator* in the source paper) if `c ∅ = ∅`. -/
def IsGroundedClosureOperator (c : ClosureOperator (Set X)) : Prop := c ∅ = ∅

/-- Definitional equality for `IsGroundedClosureOperator`. -/
theorem isGroundedClosureOperator_def (c : ClosureOperator (Set X)) :
    IsGroundedClosureOperator c = (c ∅ = ∅) := rfl

/-- Logical characterization of `IsGroundedClosureOperator`. -/
@[simp, grind =] theorem isGroundedClosureOperator_iff {c : ClosureOperator (Set X)} :
    IsGroundedClosureOperator c ↔ c ∅ = ∅ := Iff.rfl

/-- The empty set is closed under every grounded closure operator. -/
theorem IsGroundedClosureOperator.isClosed_empty {c : ClosureOperator (Set X)}
    (hc : IsGroundedClosureOperator c) : c.IsClosed ∅ := c.isClosed_iff.mpr hc

/-- Equivalence between a grounded `ClosureOperator (Set X)` and the four explicit map axioms
(extensivity, monotonicity, idempotence, and groundedness `α(∅) = ∅`). -/
theorem exists_groundedClosureOperator_iff (α : Set X → Set X) :
    (∃ c : ClosureOperator (Set X), (⇑c = α) ∧ IsGroundedClosureOperator c) ↔
      (∀ A : Set X, A ⊆ α A) ∧ (∀ A B : Set X, A ⊆ B → α A ⊆ α B) ∧
      (∀ A : Set X, α (α A) = α A) ∧ α ∅ = ∅ :=
  ⟨fun ⟨c, h, hc⟩ ↦ h ▸ ⟨c.le_closure, fun _ _ ↦ (c.monotone ·), c.idempotent, hc⟩,
   fun ⟨hext, hmono, hidem, hemp⟩ ↦
     ⟨{ toFun := α, monotone' := fun _ _ ↦ (hmono _ _ ·), le_closure' := hext,
        idempotent' := hidem }, rfl, hemp⟩⟩

/-- Equivalence between `IsGroundedClosureOperator c` and the four closure axioms on `c`. -/
theorem isGroundedClosureOperator_iff_four_axioms (c : ClosureOperator (Set X)) :
    IsGroundedClosureOperator c ↔
      (∀ A : Set X, A ⊆ c A) ∧ (∀ A B : Set X, A ⊆ B → c A ⊆ c B) ∧
      (∀ A : Set X, c (c A) = c A) ∧ c ∅ = ∅ :=
  ⟨fun hc ↦ ⟨c.le_closure, fun _ _ ↦ (c.monotone ·), c.idempotent, hc⟩, fun h ↦ h.2.2.2⟩

/-- The *anti-exchange property* for `c : ClosureOperator (Set X)`: for every `c`-closed set `K`
and distinct points `p, q ∉ K`, `q ∈ c (K ∪ {p})` implies `p ∉ c (K ∪ {q})`. -/
def HasClosureAntiExchange (c : ClosureOperator (Set X)) : Prop :=
  ∀ ⦃K : Set X⦄, c.IsClosed K → ∀ ⦃p q : X⦄, p ∉ K → q ∉ K → p ≠ q →
    q ∈ c (K ∪ {p}) → p ∉ c (K ∪ {q})

/-- Definitional equality for `HasClosureAntiExchange`. -/
theorem hasClosureAntiExchange_def (c : ClosureOperator (Set X)) :
    HasClosureAntiExchange c =
      (∀ ⦃K : Set X⦄, c.IsClosed K → ∀ ⦃p q : X⦄, p ∉ K → q ∉ K → p ≠ q →
        q ∈ c (K ∪ {p}) → p ∉ c (K ∪ {q})) := rfl

/-- Logical characterization of `HasClosureAntiExchange`. -/
@[grind =] theorem hasClosureAntiExchange_iff {c : ClosureOperator (Set X)} :
    HasClosureAntiExchange c ↔
      ∀ ⦃K : Set X⦄, c.IsClosed K → ∀ ⦃p q : X⦄, p ∉ K → q ∉ K → p ≠ q →
        q ∈ c (K ∪ {p}) → p ∉ c (K ∪ {q}) := Iff.rfl

/-- Omitting distinctness (`p ≠ q`) in the anti-exchange implication refutes it for every grounded
closure operator on a nonempty ground type `X` (evaluating at `K = ∅` and `p = q`). -/
theorem not_forall_eq_antiExchange_of_nonempty [Nonempty X] (c : ClosureOperator (Set X))
    (hc : IsGroundedClosureOperator c) :
    ¬ ∀ ⦃K : Set X⦄, c.IsClosed K → ∀ ⦃p q : X⦄, p ∉ K → q ∉ K →
        q ∈ c (K ∪ {p}) → p ∉ c (K ∪ {q}) := fun h ↦ by
  obtain ⟨p⟩ := ‹Nonempty X›
  have hp : p ∈ c (∅ ∪ {p}) := c.le_closure (∅ ∪ {p}) (Set.mem_union_right ∅ rfl)
  exact h hc.isClosed_empty (Set.notMem_empty p) (Set.notMem_empty p) hp hp

/-- A closure operator `c : ClosureOperator (Set X)` defines an *operator convex geometry* if `c`
is grounded (`c ∅ = ∅`) and satisfies `HasClosureAntiExchange c`. -/
def IsOperatorConvexGeometry (c : ClosureOperator (Set X)) : Prop :=
  IsGroundedClosureOperator c ∧ HasClosureAntiExchange c

/-- Definitional equality for `IsOperatorConvexGeometry`. -/
theorem isOperatorConvexGeometry_def (c : ClosureOperator (Set X)) :
    IsOperatorConvexGeometry c = (IsGroundedClosureOperator c ∧ HasClosureAntiExchange c) := rfl

/-- Logical characterization of `IsOperatorConvexGeometry`. -/
@[grind =] theorem isOperatorConvexGeometry_iff {c : ClosureOperator (Set X)} :
    IsOperatorConvexGeometry c ↔ IsGroundedClosureOperator c ∧ HasClosureAntiExchange c := Iff.rfl

/-- Every operator convex geometry is grounded. -/
theorem IsOperatorConvexGeometry.isGrounded {c : ClosureOperator (Set X)}
    (hc : IsOperatorConvexGeometry c) : IsGroundedClosureOperator c := hc.1

/-- Every operator convex geometry satisfies the closure anti-exchange property. -/
theorem IsOperatorConvexGeometry.hasClosureAntiExchange {c : ClosureOperator (Set X)}
    (hc : IsOperatorConvexGeometry c) : HasClosureAntiExchange c := hc.2

/-- Bundled type of operator convex geometries on `X`. -/
abbrev OperatorConvexGeometry (X : Type*) : Type _ :=
  {c : ClosureOperator (Set X) // IsOperatorConvexGeometry c}

end OperatorConvexGeometry

/-! ### 2. Set-System Convex Geometries, Bijection, Source Discrepancies, and Closed-Set Lattice -/

section SetConvexGeometry

variable {X : Type*}

/-- A family `C : Set (Set X)` is a *set-system convex geometry* if `∅ ∈ C`, `C` is closed under
arbitrary intersections `⋂₀ B` (`Set.univ = ⋂₀ ∅ ∈ C`), and `C` satisfies Marti's separation
property for distinct points `x, y ∉ A`. -/
def IsSetConvexGeometry (C : Set (Set X)) : Prop :=
  ∅ ∈ C ∧ (∀ ⦃B : Set (Set X)⦄, B ⊆ C → ⋂₀ B ∈ C) ∧
    (∀ ⦃A : Set X⦄, A ∈ C → ∀ ⦃x y : X⦄, x ∉ A → y ∉ A → x ≠ y →
      ∃ B ∈ C, A ⊆ B ∧ ((x ∈ B ∧ y ∉ B) ∨ (x ∉ B ∧ y ∈ B)))

/-- Definitional equality for `IsSetConvexGeometry`. -/
theorem isSetConvexGeometry_def (C : Set (Set X)) :
    IsSetConvexGeometry C =
      (∅ ∈ C ∧ (∀ ⦃B : Set (Set X)⦄, B ⊆ C → ⋂₀ B ∈ C) ∧
        (∀ ⦃A : Set X⦄, A ∈ C → ∀ ⦃x y : X⦄, x ∉ A → y ∉ A → x ≠ y →
          ∃ B ∈ C, A ⊆ B ∧ ((x ∈ B ∧ y ∉ B) ∨ (x ∉ B ∧ y ∈ B)))) := rfl

/-- Logical characterization of `IsSetConvexGeometry`. -/
@[grind =] theorem isSetConvexGeometry_iff {C : Set (Set X)} :
    IsSetConvexGeometry C ↔
      ∅ ∈ C ∧ (∀ ⦃B : Set (Set X)⦄, B ⊆ C → ⋂₀ B ∈ C) ∧
        (∀ ⦃A : Set X⦄, A ∈ C → ∀ ⦃x y : X⦄, x ∉ A → y ∉ A → x ≠ y →
          ∃ B ∈ C, A ⊆ B ∧ ((x ∈ B ∧ y ∉ B) ∨ (x ∉ B ∧ y ∈ B))) := Iff.rfl

/-- Bundled type of set-system convex geometries on `X`. -/
abbrev SetConvexGeometry (X : Type*) : Type _ := {C : Set (Set X) // IsSetConvexGeometry C}

/-- The empty set belongs to every set-system convex geometry. -/
theorem IsSetConvexGeometry.empty_mem {C : Set (Set X)} (hC : IsSetConvexGeometry C) : ∅ ∈ C := hC.1

/-- Every set-system convex geometry is closed under arbitrary intersections. -/
theorem IsSetConvexGeometry.sInter_mem {C : Set (Set X)} (hC : IsSetConvexGeometry C)
    ⦃B : Set (Set X)⦄ (hBC : B ⊆ C) : ⋂₀ B ∈ C := hC.2.1 hBC

/-- The full ground set `Set.univ` belongs to every set-system convex geometry (`⋂₀ ∅`). -/
theorem IsSetConvexGeometry.univ_mem {C : Set (Set X)} (hC : IsSetConvexGeometry C) :
    Set.univ ∈ C := Set.sInter_empty ▸ hC.sInter_mem (Set.empty_subset C)

/-- Every set-system convex geometry is a `PaperLib.Set.IsClosureSystem`. -/
theorem IsSetConvexGeometry.isClosureSystem {C : Set (Set X)} (hC : IsSetConvexGeometry C) :
    PaperLib.Set.IsClosureSystem C := ⟨hC.univ_mem, hC.sInter_mem⟩

/-- Every set-system convex geometry is closed under binary intersections. -/
theorem IsSetConvexGeometry.inter_mem {C : Set (Set X)} (hC : IsSetConvexGeometry C)
    {A B : Set X} (hA : A ∈ C) (hB : B ∈ C) : A ∩ B ∈ C := hC.isClosureSystem.inter_mem hA hB

/-- Marti anti-exchange separation in a set-system convex geometry. -/
theorem IsSetConvexGeometry.exists_separating {C : Set (Set X)} (hC : IsSetConvexGeometry C)
    {A : Set X} (hA : A ∈ C) {x y : X} (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y) :
    ∃ B ∈ C, A ⊆ B ∧ ((x ∈ B ∧ y ∉ B) ∨ (x ∉ B ∧ y ∈ B)) := hC.2.2 hA hx hy hxy

/-- For any closure system `C`, Marti's separation condition is equivalent to
`Set.HasAntiExchange C`. -/
theorem isClosureSystem_separation_iff_hasAntiExchange {C : Set (Set X)}
    (hC : PaperLib.Set.IsClosureSystem C) :
    (∀ ⦃A : Set X⦄, A ∈ C → ∀ ⦃x y : X⦄, x ∉ A → y ∉ A → x ≠ y →
      ∃ B ∈ C, A ⊆ B ∧ ((x ∈ B ∧ y ∉ B) ∨ (x ∉ B ∧ y ∈ B))) ↔
      Set.HasAntiExchange C := by
  refine ⟨fun hsep A hA x y hx hy hxy hxIn hyIn ↦ ?_, fun hAE A hA x y hx hy hxy ↦ ?_⟩
  · obtain ⟨B, hBC, hAB, ⟨hxB, hyB⟩ | ⟨hxB, hyB⟩⟩ := hsep hA hx hy hxy
    · exact hyB (Set.convexityHull_min (Set.insert_subset hxB hAB) hBC hyIn)
    · exact hxB (Set.convexityHull_min (Set.insert_subset hyB hAB) hBC hxIn)
  · by_cases hxIn : x ∈ Set.convexityHull C (insert y A)
    · exact ⟨Set.convexityHull C (insert x A), hC.convexityHull_mem _,
        (Set.subset_insert x A).trans (Set.subset_convexityHull C _), Or.inl
        ⟨Set.subset_convexityHull C (insert x A) (Set.mem_insert x A), hAE hA hx hy hxy hxIn⟩⟩
    · exact ⟨Set.convexityHull C (insert y A), hC.convexityHull_mem _,
        (Set.subset_insert y A).trans (Set.subset_convexityHull C _), Or.inr
        ⟨hxIn, Set.subset_convexityHull C (insert y A) (Set.mem_insert y A)⟩⟩

/-- Characterization of `IsSetConvexGeometry C` via `PaperLib.Set.IsClosureSystem C`, `∅ ∈ C`,
and `Set.HasAntiExchange C`. -/
theorem isSetConvexGeometry_iff_isClosureSystem_and_hasAntiExchange {C : Set (Set X)} :
    IsSetConvexGeometry C ↔ PaperLib.Set.IsClosureSystem C ∧ ∅ ∈ C ∧ Set.HasAntiExchange C :=
  ⟨fun hC ↦ ⟨hC.isClosureSystem, hC.empty_mem,
    (isClosureSystem_separation_iff_hasAntiExchange hC.isClosureSystem).mp hC.2.2⟩,
   fun ⟨hCS, hemp, hAE⟩ ↦ ⟨hemp, hCS.sInter_mem,
    (isClosureSystem_separation_iff_hasAntiExchange hCS).mpr hAE⟩⟩

/-- Every set-system convex geometry satisfies `Set.HasAntiExchange`. -/
theorem IsSetConvexGeometry.hasAntiExchange {C : Set (Set X)} (hC : IsSetConvexGeometry C) :
    Set.HasAntiExchange C :=
  (isSetConvexGeometry_iff_isClosureSystem_and_hasAntiExchange.mp hC).2.2

/-- On a finite ground type `X`, `IsSetConvexGeometry C` is equivalent to
`Set.IsConvexGeometryFamily C`. -/
theorem isSetConvexGeometry_iff_isConvexGeometryFamily [Finite X] {C : Set (Set X)} :
    IsSetConvexGeometry C ↔ Set.IsConvexGeometryFamily C := by
  rw [isSetConvexGeometry_iff_isClosureSystem_and_hasAntiExchange]
  exact ⟨fun ⟨hCS, hemp, hAE⟩ ↦ (Set.isConvexGeometryFamily_iff_hasAntiExchange
    (PaperLib.Set.isConvexityFamily_iff_isClosureSystem_and_empty_mem.mpr ⟨hCS, hemp⟩)).mpr hAE,
    fun hCG ↦ ⟨PaperLib.Set.IsConvexGeometryFamily.isClosureSystem hCG,
      hCG.isConvexityFamily.empty_mem, hCG.hasAntiExchange⟩⟩

/-- The family of closed sets `{A : Set X | c.IsClosed A}` associated to a closure operator `c`. -/
def closedSetsOfOperator (c : ClosureOperator (Set X)) : Set (Set X) := {A : Set X | c.IsClosed A}

/-- Membership in `closedSetsOfOperator c` holds iff `c.IsClosed A`. -/
@[simp, grind =] theorem mem_closedSetsOfOperator_iff {c : ClosureOperator (Set X)} {A : Set X} :
    A ∈ closedSetsOfOperator c ↔ c.IsClosed A := Iff.rfl

/-- `closedSetsOfOperator c` equals `Set.range c`. -/
theorem closedSetsOfOperator_eq_range (c : ClosureOperator (Set X)) :
    closedSetsOfOperator c = Set.range c := c.setOfPred_isClosed_eq_range_closure

/-- `closedSetsOfOperator c` is always a `PaperLib.Set.IsClosureSystem`. -/
theorem isClosureSystem_closedSetsOfOperator (c : ClosureOperator (Set X)) :
    PaperLib.Set.IsClosureSystem (closedSetsOfOperator c) :=
  ⟨c.isClosed_top, fun _ hB ↦ ClosureOperator.sInf_isClosed hB⟩

/-- Evaluating `Set.convexityHull (closedSetsOfOperator c)` recovers `c`. -/
@[simp] theorem convexityHull_closedSetsOfOperator (c : ClosureOperator (Set X)) (S : Set X) :
    Set.convexityHull (closedSetsOfOperator c) S = c S :=
  Set.Subset.antisymm (Set.convexityHull_min (c.le_closure S) (c.isClosed_closure S))
    fun _ hx ↦ Set.mem_convexityHull_iff.mpr fun _ hT hST ↦ c.closure_min hST hT hx

/-- The `ClosureOperator (Set X)` induced by a set-system convex geometry `C`. -/
def operatorOfClosedSets {C : Set (Set X)} (hC : IsSetConvexGeometry C) :
    ClosureOperator (Set X) := hC.isClosureSystem.closureOperator

/-- Applying `operatorOfClosedSets hC` evaluates `Set.convexityHull C`. -/
@[simp] theorem coe_operatorOfClosedSets {C : Set (Set X)} (hC : IsSetConvexGeometry C) :
    ⇑(operatorOfClosedSets hC) = Set.convexityHull C := rfl

/-- A set `S` is closed under `operatorOfClosedSets hC` iff `S ∈ C`. -/
@[simp] theorem isClosed_operatorOfClosedSets_iff {C : Set (Set X)} (hC : IsSetConvexGeometry C)
    {S : Set X} : (operatorOfClosedSets hC).IsClosed S ↔ S ∈ C := Iff.rfl

/-- `closedSetsOfOperator c` is a set-system convex geometry iff `c` is an operator convex
geometry. -/
theorem isSetConvexGeometry_closedSetsOfOperator_iff {c : ClosureOperator (Set X)} :
    IsSetConvexGeometry (closedSetsOfOperator c) ↔ IsOperatorConvexGeometry c := by
  rw [isSetConvexGeometry_iff_isClosureSystem_and_hasAntiExchange]
  refine ⟨fun ⟨_, hemp, hAE⟩ ↦ ⟨c.isClosed_iff.mp hemp, fun K hK p q hp hq hpq hqIn ↦ ?_⟩,
    fun ⟨hemp, hAE⟩ ↦ ⟨isClosureSystem_closedSetsOfOperator c, hemp.isClosed_empty,
      fun K hK p q hp hq hpq hpIn ↦ ?_⟩⟩
  · have hqHull : q ∈ Set.convexityHull (closedSetsOfOperator c) (insert p K) := by
      rwa [convexityHull_closedSetsOfOperator, Set.insert_eq, Set.union_comm]
    have hpNot := hAE hK hq hp hpq.symm hqHull
    rwa [convexityHull_closedSetsOfOperator, Set.insert_eq, Set.union_comm] at hpNot
  · rw [convexityHull_closedSetsOfOperator, Set.insert_eq, Set.union_comm] at hpIn ⊢
    exact hAE hK hq hp hpq.symm hpIn

/-- `Set.range c` is a set-system convex geometry iff `c` is an operator convex geometry. -/
theorem isSetConvexGeometry_range_iff {c : ClosureOperator (Set X)} :
    IsSetConvexGeometry (Set.range c) ↔ IsOperatorConvexGeometry c :=
  closedSetsOfOperator_eq_range c ▸ isSetConvexGeometry_closedSetsOfOperator_iff

/-- For `hC : IsSetConvexGeometry C`, `operatorOfClosedSets hC` is an operator convex geometry. -/
theorem isOperatorConvexGeometry_operatorOfClosedSets {C : Set (Set X)}
    (hC : IsSetConvexGeometry C) : IsOperatorConvexGeometry (operatorOfClosedSets hC) := by
  rw [← isSetConvexGeometry_closedSetsOfOperator_iff]
  have hEq : closedSetsOfOperator (operatorOfClosedSets hC) = C := Set.ext fun _ ↦ Iff.rfl
  rwa [hEq]

/-- Canonical bijection between operator convex geometries (`OperatorConvexGeometry X`) and
set-system convex geometries (`SetConvexGeometry X`). -/
def operatorEquivSetConvexGeometry (X : Type*) :
    OperatorConvexGeometry X ≃ SetConvexGeometry X where
  toFun c := ⟨closedSetsOfOperator c.1, isSetConvexGeometry_closedSetsOfOperator_iff.mpr c.2⟩
  invFun C := ⟨operatorOfClosedSets C.2, isOperatorConvexGeometry_operatorOfClosedSets C.2⟩
  left_inv _ := Subtype.ext <| ClosureOperator.ext_isClosed _ _ fun _ ↦ Iff.rfl
  right_inv _ := Subtype.ext <| Set.ext fun _ ↦ Iff.rfl

/-- Forward evaluation of `operatorEquivSetConvexGeometry`. -/
@[simp] theorem operatorEquivSetConvexGeometry_apply (c : OperatorConvexGeometry X) :
    (operatorEquivSetConvexGeometry X c).1 = closedSetsOfOperator c.1 := rfl

/-- Inverse evaluation of `operatorEquivSetConvexGeometry`. -/
@[simp] theorem operatorEquivSetConvexGeometry_symm_apply (C : SetConvexGeometry X) :
    ((operatorEquivSetConvexGeometry X).symm C).1 = operatorOfClosedSets C.2 := rfl

/-! #### Source Discrepancy Counterexamples for the Literal Set-System Definition -/

/-- Literal transcription of the unguarded set-system separation definition, omitting `∅ ∈ C` and
omitting `x ∉ A`, `y ∉ A` from the separation clause. -/
def IsLiteralDef23 (C : Set (Set X)) : Prop :=
  (∀ ⦃B : Set (Set X)⦄, B ⊆ C → ⋂₀ B ∈ C) ∧
    (∀ ⦃A : Set X⦄, A ∈ C → ∀ ⦃x y : X⦄, x ≠ y →
      ∃ B ∈ C, A ⊆ B ∧ ((x ∈ B ∧ y ∉ B) ∨ (x ∉ B ∧ y ∈ B)))

/-- Definitional equality for `IsLiteralDef23`. -/
theorem isLiteralDef23_def (C : Set (Set X)) :
    IsLiteralDef23 C =
      ((∀ ⦃B : Set (Set X)⦄, B ⊆ C → ⋂₀ B ∈ C) ∧
        (∀ ⦃A : Set X⦄, A ∈ C → ∀ ⦃x y : X⦄, x ≠ y →
          ∃ B ∈ C, A ⊆ B ∧ ((x ∈ B ∧ y ∉ B) ∨ (x ∉ B ∧ y ∈ B)))) := rfl

/-- **Erratum counterexample 1**: on every `[Nontrivial X]`, no family `C : Set (Set X)` satisfies
`IsLiteralDef23 C`, because `Set.univ = ⋂₀ ∅ ∈ C` admits no superset excluding `x` or `y`. -/
theorem not_isLiteralDef23 [Nontrivial X] (C : Set (Set X)) : ¬ IsLiteralDef23 C := by
  rintro ⟨hsInter, hsep⟩
  have huniv : (Set.univ : Set X) ∈ C := Set.sInter_empty ▸ hsInter (Set.empty_subset C)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨B, _, hUnivSub, ⟨_, hyB⟩ | ⟨hxB, _⟩⟩ := hsep huniv hxy
  · exact hyB (hUnivSub (Set.mem_univ y))
  · exact hxB (hUnivSub (Set.mem_univ x))

/-- Concrete non-grounded family `{{0}, Set.univ}` on `Fin 2` witnessing the omission of `∅ ∈ C`. -/
def nonGroundedExampleFin2 : Set (Set (Fin 2)) := {{0}, Set.univ}

/-- Membership characterization for `nonGroundedExampleFin2`. -/
@[simp, grind =] theorem mem_nonGroundedExampleFin2_iff {A : Set (Fin 2)} :
    A ∈ nonGroundedExampleFin2 ↔ A = {0} ∨ A = Set.univ := Iff.rfl

/-- **Erratum counterexample 2**: `nonGroundedExampleFin2` on `Fin 2` is closed under arbitrary
intersections and satisfies Marti's separation condition for `x, y ∉ A`, yet
`∅ ∉ nonGroundedExampleFin2` and its hull operator maps `∅` to `{0} ≠ ∅`, violating `α(∅) = ∅`. -/
theorem nonGroundedExampleFin2_counterexample :
    (∀ ⦃B : Set (Set (Fin 2))⦄, B ⊆ nonGroundedExampleFin2 → ⋂₀ B ∈ nonGroundedExampleFin2) ∧
    (∀ ⦃A : Set (Fin 2)⦄, A ∈ nonGroundedExampleFin2 → ∀ ⦃x y : Fin 2⦄,
      x ∉ A → y ∉ A → x ≠ y →
      ∃ B ∈ nonGroundedExampleFin2, A ⊆ B ∧ ((x ∈ B ∧ y ∉ B) ∨ (x ∉ B ∧ y ∈ B))) ∧
    ∅ ∉ nonGroundedExampleFin2 ∧ Set.convexityHull nonGroundedExampleFin2 ∅ = {0} ∧
    ¬ IsGroundedClosureOperator
      (PaperLib.Set.isClosureSystem_of_finite (C := nonGroundedExampleFin2) (Or.inr rfl) (by
        rintro S T (rfl | rfl) (rfl | rfl) <;> simp)).closureOperator := by
  have hCS : PaperLib.Set.IsClosureSystem nonGroundedExampleFin2 :=
    PaperLib.Set.isClosureSystem_of_finite (Or.inr rfl) (by
      rintro S T (rfl | rfl) (rfl | rfl) <;> simp)
  refine ⟨hCS.sInter_mem, ?_, ?_, ?_, ?_⟩
  · rintro A (rfl | rfl) x y hx hy hxy
    · fin_cases x <;> fin_cases y <;> simp_all
    · exact absurd (Set.mem_univ x) hx
  · simp only [mem_nonGroundedExampleFin2_iff, not_or]
    exact ⟨fun h ↦ absurd (Set.ext_iff.mp h 0) (by simp),
      fun h ↦ absurd (Set.ext_iff.mp h 0) (by simp)⟩
  · refine Set.Subset.antisymm (Set.convexityHull_min (Set.empty_subset _) (Or.inl rfl)) ?_
    intro z hz; rw [Set.mem_singleton_iff.mp hz, Set.mem_convexityHull_iff]
    rintro T (rfl | rfl) _ <;> simp
  · rw [isGroundedClosureOperator_iff, PaperLib.Set.IsClosureSystem.coe_closureOperator]
    intro h
    have h0 : (0 : Fin 2) ∈ Set.convexityHull nonGroundedExampleFin2 ∅ := by
      rw [Set.mem_convexityHull_iff]; rintro T (rfl | rfl) _ <;> simp
    rw [h] at h0; exact h0

/-! #### Complete Lattice of Closed Sets -/

/-- The type of closed sets of a set family `C : Set (Set X)`, ordered by subset inclusion. -/
@[ext] structure ClosedSet (C : Set (Set X)) : Type _ where
  /-- The underlying subset of `X`. -/
  carrier : Set X
  /-- Proof that `carrier` belongs to `C`. -/
  mem' : carrier ∈ C

namespace ClosedSet
variable {C : Set (Set X)}

/-- Coercion from `ClosedSet C` to `Set X`. -/
instance instSetLike : SetLike (ClosedSet C) X where
  coe A := A.carrier
  coe_injective := fun A B h ↦ by cases A; cases B; congr

/-- Every `(A : ClosedSet C)` belongs to `C` as a subset of `X`. -/
theorem coe_mem (A : ClosedSet C) : (A : Set X) ∈ C := A.mem'

/-- Partial order on `ClosedSet C` by subset inclusion. -/
instance instPartialOrder : PartialOrder (ClosedSet C) :=
  PartialOrder.lift (fun A : ClosedSet C ↦ (A : Set X)) SetLike.coe_injective

/-- Order comparison on `ClosedSet C` coincides with subset inclusion. -/
@[simp, grind =] theorem le_iff_subset {A B : ClosedSet C} : A ≤ B ↔ (A : Set X) ⊆ B := Iff.rfl

/-- Strict order comparison on `ClosedSet C` coincides with proper subset inclusion. -/
@[simp, grind =] theorem lt_iff_ssubset {A B : ClosedSet C} : A < B ↔ (A : Set X) ⊂ B := Iff.rfl

/-- Membership on `ClosedSet C` coincides with membership in `carrier`. -/
@[simp] theorem mem_mk {A : Set X} (hA : A ∈ C) {x : X} :
    x ∈ (⟨A, hA⟩ : ClosedSet C) ↔ x ∈ A := Iff.rfl

/-- Coercion of `⟨A, hA⟩ : ClosedSet C` is `A`. -/
@[simp] theorem coe_mk (A : Set X) (hA : A ∈ C) : ((⟨A, hA⟩ : ClosedSet C) : Set X) = A := rfl

/-- Equivalence between `ClosedSet C` and `{A : Set X // A ∈ C}`. -/
def equivSubtype (C : Set (Set X)) : ClosedSet C ≃ {A : Set X // A ∈ C} where
  toFun A := ⟨A.carrier, A.mem'⟩; invFun A := ⟨A.1, A.2⟩
  left_inv A := by cases A; rfl
  right_inv A := by cases A; rfl

/-- Finiteness of `ClosedSet C` on a finite ground type `X`. -/
instance instFinite [Finite X] : Finite (ClosedSet C) :=
  Finite.of_equiv {A : Set X // A ∈ C} (equivSubtype C).symm

/-- Noncomputable `Fintype` on `ClosedSet C` when `[Fintype X]`. -/
noncomputable instance instFintype [Fintype X] : Fintype (ClosedSet C) :=
  Fintype.ofFinite (ClosedSet C)

/-- Canonical `CompleteLattice` on `ClosedSet C` for any grounded closure system `C`. -/
@[instance_reducible]
def completeLatticeOfClosureSystem (hC : PaperLib.Set.IsClosureSystem C) (hemp : ∅ ∈ C) :
    CompleteLattice (ClosedSet C) where
  __ := instPartialOrder
  sup A B := ⟨Set.convexityHull C ((A : Set X) ∪ B), hC.convexityHull_mem _⟩
  le_sup_left _ _ := Set.subset_union_left.trans (Set.subset_convexityHull C _)
  le_sup_right _ _ := Set.subset_union_right.trans (Set.subset_convexityHull C _)
  sup_le _ _ D hAD hBD := Set.convexityHull_min (Set.union_subset hAD hBD) D.coe_mem
  inf A B := ⟨(A : Set X) ∩ B, hC.inter_mem A.coe_mem B.coe_mem⟩
  inf_le_left _ _ := Set.inter_subset_left; inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h1 h2 := Set.subset_inter h1 h2
  sSup S := ⟨Set.convexityHull C (⋃ A ∈ S, (A : Set X)), hC.convexityHull_mem _⟩
  isLUB_sSup _ := ⟨fun _ hAS ↦ (Set.subset_biUnion_of_mem hAS).trans (Set.subset_convexityHull C _),
    fun D hSD ↦ Set.convexityHull_min (Set.iUnion₂_subset fun _ hAS ↦ hSD hAS) D.coe_mem⟩
  sInf S := ⟨⋂ A ∈ S, (A : Set X), hC.iInter_mem fun A ↦ hC.iInter_mem fun _ ↦ A.coe_mem⟩
  isGLB_sInf _ := ⟨fun _ hAS ↦ Set.biInter_subset_of_mem hAS,
    fun _ hDS ↦ Set.subset_iInter₂ fun _ hAS ↦ hDS hAS⟩
  top := ⟨Set.univ, hC.univ_mem⟩; le_top A := Set.subset_univ (A : Set X)
  bot := ⟨∅, hemp⟩; bot_le A := Set.empty_subset (A : Set X)

/-- Construct the canonical `CompleteLattice` on `ClosedSet C` from `hC : IsSetConvexGeometry C`. -/
@[instance_reducible]
def completeLattice (hC : IsSetConvexGeometry C) : CompleteLattice (ClosedSet C) :=
  completeLatticeOfClosureSystem hC.isClosureSystem hC.empty_mem

end ClosedSet

/-- Typeclass witnessing that `C : Set (Set X)` is a grounded closure system (`Set.IsClosureSystem`
and `∅ ∈ C`), enabling automatic `CompleteLattice` and `CompatibleLattice` synthesis on
`ClosedSet C` (including for `(G : SetConvexGeometry X).1`). -/
class IsGroundedClosureSystem (C : Set (Set X)) : Prop where
  /-- The full ground set `Set.univ` belongs to `C`. -/
  univ_mem : Set.univ ∈ C
  /-- `C` is closed under arbitrary set intersections `⋂₀ B`. -/
  sInter_mem : ∀ ⦃B : Set (Set X)⦄, B ⊆ C → ⋂₀ B ∈ C
  /-- The empty set `∅` belongs to `C`. -/
  empty_mem : ∅ ∈ C

/-- Construct `IsGroundedClosureSystem C` from `IsSetConvexGeometry C`. -/
theorem IsSetConvexGeometry.isGroundedClosureSystem {C : Set (Set X)}
    (hC : IsSetConvexGeometry C) : IsGroundedClosureSystem C :=
  ⟨hC.univ_mem, hC.sInter_mem, hC.empty_mem⟩

/-- Every `G : SetConvexGeometry X` automatically equips `G.1` with `IsGroundedClosureSystem`. -/
instance instIsGroundedClosureSystemSetConvexGeometry (G : SetConvexGeometry X) :
    IsGroundedClosureSystem G.1 := G.2.isGroundedClosureSystem

/-- Underlying `PaperLib.Set.IsClosureSystem` of `[IsGroundedClosureSystem C]`. -/
theorem IsGroundedClosureSystem.isClosureSystem (C : Set (Set X))
    [h : IsGroundedClosureSystem C] : PaperLib.Set.IsClosureSystem C := ⟨h.univ_mem, h.sInter_mem⟩

namespace ClosedSet
variable {C : Set (Set X)} [IsGroundedClosureSystem C]

/-- Automatic `CompleteLattice` instance on `ClosedSet C` for any `[IsGroundedClosureSystem C]`. -/
instance instCompleteLattice : CompleteLattice (ClosedSet C) :=
  completeLatticeOfClosureSystem (IsGroundedClosureSystem.isClosureSystem C)
    IsGroundedClosureSystem.empty_mem

/-- Automatic `FirstOrder.Language.lattice` structure on `ClosedSet C`. -/
instance instLatticeStructure : FirstOrder.Language.lattice.Structure (ClosedSet C) :=
  FirstOrder.Lattice.structureOfLattice (ClosedSet C)

/-- Automatic `FirstOrder.Lattice.CompatibleLattice` instance on `ClosedSet C`. -/
instance instCompatibleLattice : FirstOrder.Lattice.CompatibleLattice (ClosedSet C) :=
  FirstOrder.Lattice.compatibleLatticeOfOps (ClosedSet C)

/-- Coercion of `⊥ : ClosedSet C` is `∅`. -/
@[simp] theorem coe_bot : ((⊥ : ClosedSet C) : Set X) = ∅ := rfl
/-- Coercion of `⊤ : ClosedSet C` is `Set.univ`. -/
@[simp] theorem coe_top : ((⊤ : ClosedSet C) : Set X) = Set.univ := rfl
/-- Coercion of `A ⊓ B : ClosedSet C` is `(A : Set X) ∩ B`. -/
@[simp, grind =]
theorem coe_inf (A B : ClosedSet C) : ((A ⊓ B : ClosedSet C) : Set X) = (A : Set X) ∩ B := rfl
/-- Coercion of `A ⊔ B : ClosedSet C` is `Set.convexityHull C (A ∪ B)`. -/
@[simp, grind =] theorem coe_sup (A B : ClosedSet C) :
    ((A ⊔ B : ClosedSet C) : Set X) = Set.convexityHull C ((A : Set X) ∪ B) := rfl
/-- Coercion of `sInf S : ClosedSet C` is `⋂ A ∈ S, (A : Set X)`. -/
@[simp, grind =] theorem coe_sInf (S : Set (ClosedSet C)) :
    ((sInf S : ClosedSet C) : Set X) = ⋂ A ∈ S, (A : Set X) := rfl
/-- Coercion of `sSup S : ClosedSet C` is `Set.convexityHull C (⋃ A ∈ S, (A : Set X))`. -/
@[simp, grind =] theorem coe_sSup (S : Set (ClosedSet C)) :
    ((sSup S : ClosedSet C) : Set X) = Set.convexityHull C (⋃ A ∈ S, (A : Set X)) := rfl

/-- On a nonempty ground type `X`, `ClosedSet C` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial [Nonempty X] : Nontrivial (ClosedSet C) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  have hx : x ∈ ((⊤ : ClosedSet C) : Set X) := Set.mem_univ x
  rw [← h, coe_bot] at hx; exact hx

end ClosedSet

/-- Convenience abbreviation for the lattice of closed sets of `G : SetConvexGeometry X`. -/
abbrev SetConvexGeometry.ClosedSet (G : SetConvexGeometry X) : Type _ :=
  Papers.arxiv_2508_15511.ClosedSet G.1

end SetConvexGeometry

/-! ### 3. Chain Downset Generation, Edelman–Jamison Theorem, and Convex Dimension -/

section ChainGeneration

variable {X : Type*}

/-- The family `𝔇(l)` of downsets `{S : Set X | @IsLowerSet X l.toLE S}` of `l : LinearOrder X`. -/
def chainDownsets (l : LinearOrder X) : Set (Set X) := {S : Set X | @IsLowerSet X l.toLE S}

/-- Definitional equality for `chainDownsets`. -/
theorem chainDownsets_def (l : LinearOrder X) :
    chainDownsets l = {S : Set X | @IsLowerSet X l.toLE S} := rfl

/-- Membership characterization for `chainDownsets l`. -/
@[simp, grind =] theorem mem_chainDownsets_iff {l : LinearOrder X} {S : Set X} :
    S ∈ chainDownsets l ↔ ∀ ⦃a b : X⦄, l.le b a → a ∈ S → b ∈ S := Iff.rfl

/-- The empty set is a downset of every linear order `l`. -/
theorem empty_mem_chainDownsets (l : LinearOrder X) : ∅ ∈ chainDownsets l := fun _ _ _ ha ↦ ha

/-- The full set `Set.univ` is a downset of every linear order `l`. -/
theorem univ_mem_chainDownsets (l : LinearOrder X) : Set.univ ∈ chainDownsets l :=
  fun _ _ _ _ ↦ Set.mem_univ _

/-- The open principal ideal `{z : X | l.lt z x}` belongs to `chainDownsets l`. -/
theorem iio_mem_chainDownsets (l : LinearOrder X) (x : X) :
    {z : X | l.lt z x} ∈ chainDownsets l := by
  let _ : LinearOrder X := l; exact fun _ _ hba ha ↦ lt_of_le_of_lt hba ha

/-- The closed principal ideal `{z : X | l.le z x}` belongs to `chainDownsets l`. -/
theorem iic_mem_chainDownsets (l : LinearOrder X) (x : X) :
    {z : X | l.le z x} ∈ chainDownsets l := by
  let _ : LinearOrder X := l; exact fun _ _ hba ha ↦ le_trans hba ha

/-- The intersection-closed family `𝔇^∩` generated by the downsets of `L : ι → LinearOrder X`. -/
def chainsGeneratedFamily {ι : Sort*} (L : ι → LinearOrder X) : Set (Set X) :=
  {A : Set X | ∃ B ⊆ ⋃ i, chainDownsets (L i), A = ⋂₀ B}

/-- Definitional equality for `chainsGeneratedFamily`. -/
theorem chainsGeneratedFamily_def {ι : Sort*} (L : ι → LinearOrder X) :
    chainsGeneratedFamily L = {A : Set X | ∃ B ⊆ ⋃ i, chainDownsets (L i), A = ⋂₀ B} := rfl

/-- Membership characterization for `chainsGeneratedFamily`. -/
@[grind =] theorem mem_chainsGeneratedFamily_iff {ι : Sort*} {L : ι → LinearOrder X} {A : Set X} :
    A ∈ chainsGeneratedFamily L ↔ ∃ B ⊆ ⋃ i, chainDownsets (L i), A = ⋂₀ B := Iff.rfl

/-- Every downset of `L i` belongs to `chainsGeneratedFamily L`. -/
theorem chainDownsets_subset_chainsGeneratedFamily {ι : Sort*} (L : ι → LinearOrder X) (i : ι) :
    chainDownsets (L i) ⊆ chainsGeneratedFamily L :=
  fun S hS ↦ ⟨{S}, Set.singleton_subset_iff.mpr (Set.mem_iUnion.mpr ⟨i, hS⟩),
    (Set.sInter_singleton S).symm⟩

/-- `Set.univ` belongs to `chainsGeneratedFamily L` for every family `L`. -/
theorem univ_mem_chainsGeneratedFamily {ι : Sort*} (L : ι → LinearOrder X) :
    Set.univ ∈ chainsGeneratedFamily L := ⟨∅, Set.empty_subset _, Set.sInter_empty.symm⟩

/-- `chainsGeneratedFamily L` is closed under arbitrary intersections `⋂₀ D` for any family `L`. -/
theorem sInter_mem_chainsGeneratedFamily {ι : Sort*} (L : ι → LinearOrder X)
    ⦃D : Set (Set X)⦄ (hD : D ⊆ chainsGeneratedFamily L) :
    ⋂₀ D ∈ chainsGeneratedFamily L := by
  refine ⟨{S ∈ ⋃ i, chainDownsets (L i) | ∃ A ∈ D, A ⊆ S}, fun _ hS ↦ hS.1,
    Set.Subset.antisymm (fun x hx S ⟨_, A, hAD, hAS⟩ ↦ hAS (hx A hAD)) fun x hx A hAD ↦ ?_⟩
  obtain ⟨BA, hBA, rfl⟩ := hD hAD
  exact fun S hSBA ↦ hx S ⟨hBA hSBA, ⋂₀ BA, hAD, Set.sInter_subset_of_mem hSBA⟩

/-- `chainsGeneratedFamily L` is always a `PaperLib.Set.IsClosureSystem`. -/
theorem isClosureSystem_chainsGeneratedFamily {ι : Sort*} (L : ι → LinearOrder X) :
    PaperLib.Set.IsClosureSystem (chainsGeneratedFamily L) :=
  ⟨univ_mem_chainsGeneratedFamily L, sInter_mem_chainsGeneratedFamily L⟩

/-- When `ι` is empty, `chainsGeneratedFamily L = {Set.univ}`, lacking `∅` when `[Nonempty X]`. -/
theorem chainsGeneratedFamily_of_isEmpty {ι : Sort*} [IsEmpty ι] (L : ι → LinearOrder X) :
    chainsGeneratedFamily L = {Set.univ} := by
  ext A; simp [chainsGeneratedFamily, Set.iUnion_of_empty, Set.subset_empty_iff]

/-- **Unconditional chain-generation theorem** (finite or infinite ground set `X`): for any
nonempty family `L : ι → LinearOrder X` of linear orders on `X`, `chainsGeneratedFamily L` is a
set-system convex geometry. -/
theorem isSetConvexGeometry_chainsGeneratedFamily {ι : Sort*} [Nonempty ι]
    (L : ι → LinearOrder X) : IsSetConvexGeometry (chainsGeneratedFamily L) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨chainDownsets_subset_chainsGeneratedFamily L i₀ (empty_mem_chainDownsets (L i₀)),
    sInter_mem_chainsGeneratedFamily L, fun A ⟨BA, hBA, hAeq⟩ x y hxA hyA hxy ↦ ?_⟩
  subst hAeq
  have hxNot : ¬ ∀ S ∈ BA, x ∈ S := fun hall ↦ hxA (Set.mem_sInter.mpr hall)
  push Not at hxNot; obtain ⟨Sx, hSxBA, hxSx⟩ := hxNot
  obtain ⟨ix, hSxDown⟩ := Set.mem_iUnion.mp (hBA hSxBA)
  have hyNot : ¬ ∀ S ∈ BA, y ∈ S := fun hall ↦ hyA (Set.mem_sInter.mpr hall)
  push Not at hyNot; obtain ⟨Sy, hSyBA, hySy⟩ := hyNot
  obtain ⟨iy, hSyDown⟩ := Set.mem_iUnion.mp (hBA hSyBA)
  by_cases hySx : y ∈ Sx
  · exact ⟨Sx, chainDownsets_subset_chainsGeneratedFamily L ix hSxDown,
      Set.sInter_subset_of_mem hSxBA, Or.inr ⟨hxSx, hySx⟩⟩
  · by_cases hxSy : x ∈ Sy
    · exact ⟨Sy, chainDownsets_subset_chainsGeneratedFamily L iy hSyDown,
        Set.sInter_subset_of_mem hSyBA, Or.inl ⟨hxSy, hySy⟩⟩
    · let l : LinearOrder X := L ix
      rcases lt_or_gt_of_ne (α := X) hxy with hltxy | hltyx
      · refine ⟨{z : X | l.lt z y},
          chainDownsets_subset_chainsGeneratedFamily L ix (iio_mem_chainDownsets l y),
          (Set.sInter_subset_of_mem hSxBA).trans fun z hz ↦ ?_,
          Or.inl ⟨hltxy, lt_irrefl (α := X) y⟩⟩
        change l.lt z y; by_contra hnotlt
        exact hySx (hSxDown (le_of_not_gt (α := X) hnotlt) hz)
      · refine ⟨{z : X | l.lt z x},
          chainDownsets_subset_chainsGeneratedFamily L ix (iio_mem_chainDownsets l x),
          (Set.sInter_subset_of_mem hSxBA).trans fun z hz ↦ ?_,
          Or.inr ⟨lt_irrefl (α := X) x, hltyx⟩⟩
        change l.lt z x; by_contra hnotlt
        exact hxSx (hSxDown (le_of_not_gt (α := X) hnotlt) hz)

/-- Canonical `IsGroundedClosureSystem` instance on `chainsGeneratedFamily L` for `[Nonempty ι]`. -/
instance instIsGroundedClosureSystemChainsGeneratedFamily {ι : Sort*} [Nonempty ι]
    (L : ι → LinearOrder X) : IsGroundedClosureSystem (chainsGeneratedFamily L) :=
  (isSetConvexGeometry_chainsGeneratedFamily L).isGroundedClosureSystem

/-- Relativized upward shelling in a finite convex geometry: for `U ⊂ V` in `C`, there exists
`x ∈ V \ U` with `insert x U ∈ C`. -/
private lemma exists_insert_mem_of_ssubset [Finite X] {C : Set (Set X)}
    (hC : IsSetConvexGeometry C) {U V : Set X} (hU : U ∈ C) (hV : V ∈ C) (hUV : U ⊂ V) :
    ∃ x ∈ V \ U, insert x U ∈ C := by
  have hCG := isSetConvexGeometry_iff_isConvexGeometryFamily.mp hC
  let F : Set (Set X) := {W ∈ C | U ⊂ W ∧ W ⊆ V}
  obtain ⟨W, ⟨hWC, hUW, hWV⟩, hWmin⟩ := F.toFinite.exists_minimal ⟨V, hV, hUV, Set.Subset.rfl⟩
  have hNotSub : ¬ Set.convexityExt C W ⊆ U := fun hsub ↦ hUW.not_subset <| by
    calc
      W = Set.convexityHull C (Set.convexityExt C W) := (hCG.convexityHull_convexityExt hWC).symm
      _ ⊆ Set.convexityHull C U := Set.convexityHull_mono hsub
      _ = U := Set.convexityHull_eq_self hU
  obtain ⟨x, hxExt, hxU⟩ := Set.not_subset.mp hNotSub
  rw [Set.mem_convexityExt_iff] at hxExt
  have hEq : U = W \ {x} := eq_of_le_of_not_lt (Set.subset_sdiff_singleton hUW.subset hxU)
    fun hss ↦ (hWmin ⟨hxExt.2, hss, Set.sdiff_subset.trans hWV⟩ Set.sdiff_subset hxExt.1).2 rfl
  refine ⟨x, ⟨hWV hxExt.1, hxU⟩, ?_⟩
  rwa [hEq, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hxExt.1]

/-- Every closed set `M` of a finite convex geometry `C` occurs as a downset of some linear order
`l` on `X` whose downsets all belong to `C`. -/
private lemma exists_linearOrder_downset_of_mem [Finite X] {C : Set (Set X)}
    (hC : IsSetConvexGeometry C) {M : Set X} (hM : M ∈ C) :
    ∃ l : LinearOrder X, M ∈ chainDownsets l ∧ chainDownsets l ⊆ C := by
  classical
  let Chains : Set (Set (Set X)) := {D : Set (Set X) | D ⊆ C ∧ M ∈ D ∧ IsChain (· ⊆ ·) D}
  obtain ⟨D, ⟨hDC, hMD, hDch⟩, hDmax⟩ := Chains.toFinite.exists_maximal
    ⟨{M}, Set.singleton_subset_iff.mpr hM, rfl, fun _ ha _ hb hne ↦ absurd (ha.trans hb.symm) hne⟩
  have hMemDOfComp : ∀ {S : Set X}, S ∈ C → (∀ T ∈ D, S ⊆ T ∨ T ⊆ S) → S ∈ D := fun hSC hcomp ↦
    hDmax ⟨Set.insert_subset hSC hDC, Set.mem_insert_of_mem _ hMD,
      hDch.insert fun T hTD _ ↦ hcomp T hTD⟩ (Set.subset_insert _ D) (Set.mem_insert _ D)
  have hempD : ∅ ∈ D := hMemDOfComp hC.empty_mem fun T _ ↦ Or.inl (Set.empty_subset T)
  have hsInterD : ∀ ⦃E : Set (Set X)⦄, E ⊆ D → ⋂₀ E ∈ D := fun E hED ↦
    hMemDOfComp (hC.sInter_mem (hED.trans hDC)) fun T hTD ↦ by
      by_cases hAllSup : ∀ U ∈ E, T ⊆ U
      · exact Or.inr (Set.subset_sInter hAllSup)
      · push Not at hAllSup; obtain ⟨U, hUE, hNotTU⟩ := hAllSup
        exact Or.inl ((Set.sInter_subset_of_mem hUE).trans
          ((hDch.total (hED hUE) hTD).resolve_right hNotTU))
  let hullD (x : X) : Set X := ⋂₀ {T ∈ D | x ∈ T}
  let rank (x : X) : ℕ := (hullD x).ncard
  have hHullInD : ∀ x : X, hullD x ∈ D := fun _ ↦ hsInterD fun _ hT ↦ hT.1
  have hMemHullSelf : ∀ x : X, x ∈ hullD x := fun _ ↦ Set.mem_sInter.mpr fun _ hT ↦ hT.2
  have hHullInj : Function.Injective hullD := by
    intro x y hEq; by_contra hxy
    have hVD : hullD x ∈ D := hHullInD x
    have hxV : x ∈ hullD x := hMemHullSelf x
    have hyV : y ∈ hullD x := hEq ▸ hMemHullSelf y
    let E : Set (Set X) := {T ∈ D | T ⊂ hullD x}
    obtain ⟨P, ⟨hPD, hPV⟩, hPmax⟩ := E.toFinite.exists_maximal
      ⟨∅, hempD, Set.ssubset_iff_subset_ne.mpr ⟨Set.empty_subset _,
        fun h0 ↦ absurd (h0 ▸ hxV) (Set.notMem_empty x)⟩⟩
    have hxNotP : x ∉ P := fun hxP ↦ hPV.not_subset (Set.sInter_subset_of_mem ⟨hPD, hxP⟩)
    have hyNotP : y ∉ P := fun hyP ↦ by
      have hSub : hullD y ⊆ P := Set.sInter_subset_of_mem ⟨hPD, hyP⟩
      rw [← hEq] at hSub; exact hPV.not_subset hSub
    obtain ⟨z, ⟨hzV, hzNotP⟩, hinsC⟩ := exists_insert_mem_of_ssubset hC (hDC hPD) (hDC hVD) hPV
    have hinsD : insert z P ∈ D := hMemDOfComp hinsC fun T hTD ↦ by
      rcases hDch.total hTD hVD with hTV | hVT
      · by_cases hEqTV : T = hullD x
        · exact hEqTV ▸ Or.inl (Set.insert_subset hzV hPV.subset)
        · have hTP : T ⊆ P := (hDch.total hTD hPD).elim id
            fun hPT ↦ hPmax ⟨hTD, ssubset_of_subset_of_ne hTV hEqTV⟩ hPT
          exact Or.inr (hTP.trans (Set.subset_insert z P))
      · exact Or.inl ((Set.insert_subset hzV hPV.subset).trans hVT)
    have hInsEqV : insert z P = hullD x :=
      eq_of_le_of_not_lt (Set.insert_subset hzV hPV.subset) fun hss ↦
        hzNotP (hPmax ⟨hinsD, hss⟩ (Set.subset_insert z P) (Set.mem_insert z P))
    rcases (hInsEqV ▸ hxV : x ∈ insert z P) with rfl | hxP
    · rcases (hInsEqV ▸ hyV : y ∈ insert x P) with hyx | hyP
      · exact hxy hyx.symm
      · exact hyNotP hyP
    · exact hxNotP hxP
  have hRankInj : Function.Injective rank := fun x y hncard ↦ hHullInj <| by
    rcases hDch.total (hHullInD x) (hHullInD y) with hsub | hsub
    · exact Set.eq_of_subset_of_ncard_le hsub hncard.ge (Set.toFinite _)
    · exact (Set.eq_of_subset_of_ncard_le hsub hncard.le (Set.toFinite _)).symm
  let l : LinearOrder X := LinearOrder.lift' rank hRankInj
  have hMemDown : ∀ {T : Set X}, T ∈ D → T ∈ chainDownsets l := by
    intro T hTD a b hba haT
    have hRankBA : rank b ≤ rank a := hba
    have hChainBA : hullD b ⊆ hullD a := by
      rcases hDch.total (hHullInD b) (hHullInD a) with hsub | hsub
      · exact hsub
      · exact (Set.eq_of_subset_of_ncard_le hsub hRankBA (Set.toFinite _)).symm.subset
    have hSubHull : hullD a ⊆ T := Set.sInter_subset_of_mem ⟨hTD, haT⟩
    exact hSubHull (hChainBA (hMemHullSelf b))
  refine ⟨l, hMemDown hMD, fun S hSDown ↦ hDC ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact hempD
  · obtain ⟨m, ⟨u, huS, hranku⟩, hmMax⟩ := (rank '' S).toFinite.exists_maximal (hSne.image rank)
    suffices S = hullD u from this ▸ hHullInD u
    refine Set.Subset.antisymm (fun x hxS ↦ ?_) fun x hxHull ↦ ?_
    · have hle : rank x ≤ rank u := by
        rw [hranku]; by_contra! hgt; exact hgt.not_ge (hmMax ⟨x, hxS, rfl⟩ hgt.le)
      rcases hDch.total (hHullInD x) (hHullInD u) with hsub | hsub
      · exact hsub (hMemHullSelf x)
      · exact Set.eq_of_subset_of_ncard_le hsub hle (Set.toFinite _) ▸ hMemHullSelf x
    · exact hSDown (Set.ncard_le_ncard (Set.sInter_subset_of_mem ⟨hHullInD u, hxHull⟩)
        (Set.toFinite _)) huS

/-- **Edelman–Jamison finite chain generation theorem**: on a finite nonempty ground set `X`, a
family `C : Set (Set X)` is a convex geometry (`IsSetConvexGeometry C`) if and only if `C` is
generated by the downsets of `k ≥ 1` linear orders on `X`. -/
theorem isSetConvexGeometry_iff_exists_chainsGeneratedFamily [Finite X]
    {C : Set (Set X)} :
    IsSetConvexGeometry C ↔
      ∃ (k : ℕ) (_ : NeZero k) (L : Fin k → LinearOrder X), C = chainsGeneratedFamily L := by
  classical
  refine ⟨fun hC ↦ ?_, ?_⟩
  · have _ : Fintype X := Fintype.ofFinite X
    let idx := {A : Set X // A ∈ C}
    have _ : Nonempty idx := ⟨⟨∅, hC.empty_mem⟩⟩
    have hChoice : ∀ a : idx, ∃ l : LinearOrder X, a.1 ∈ chainDownsets l ∧ chainDownsets l ⊆ C :=
      fun a ↦ exists_linearOrder_downset_of_mem hC a.2
    let L₀ : idx → LinearOrder X := fun a ↦ (hChoice a).choose
    let e : idx ≃ Fin (Fintype.card idx) := Fintype.equivFin idx
    refine ⟨Fintype.card idx, ⟨Fintype.card_ne_zero⟩, fun i ↦ L₀ (e.symm i),
      Set.Subset.antisymm (fun A hA ↦ ?_) ?_⟩
    · exact chainDownsets_subset_chainsGeneratedFamily (fun i ↦ L₀ (e.symm i)) (e ⟨A, hA⟩)
        (by simpa [L₀] using (hChoice ⟨A, hA⟩).choose_spec.1)
    · rintro A ⟨B, hB, rfl⟩
      refine hC.sInter_mem fun S hSB ↦ ?_
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hB hSB)
      exact (hChoice (e.symm i)).choose_spec.2 hi
  · rintro ⟨k, hk, L, rfl⟩
    have _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (NeZero.pos k)
    exact isSetConvexGeometry_chainsGeneratedFamily L

/-- Predicate asserting that `C` can be generated by `k` linear-order chains on `X`. -/
def HasChainsGenerationOfCard (C : Set (Set X)) (k : ℕ) : Prop :=
  ∃ L : Fin k → LinearOrder X, C = chainsGeneratedFamily L

/-- The *convex dimension* `cdim(G)` of `C : Set (Set X)`, defined as the minimal `k : ℕ` for
which `k` linear-order chains on `X` generate `C` (and `0` if no finite family generates `C`). -/
noncomputable def convexDim (C : Set (Set X)) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, HasChainsGenerationOfCard C k then Nat.find h else 0

/-- Specification of `convexDim C`: whenever `C` is generated by finitely many chains,
`convexDim C` chains generate `C`. -/
theorem convexDim_spec {C : Set (Set X)} (h : ∃ k : ℕ, HasChainsGenerationOfCard C k) :
    HasChainsGenerationOfCard C (convexDim C) := by
  classical
  change HasChainsGenerationOfCard C
    (if h : ∃ k, HasChainsGenerationOfCard C k then Nat.find h else 0)
  split_ifs; exact Nat.find_spec h

/-- Every finite convex geometry `C` on `[Finite X]` is generated by `convexDim C`
linear orders. -/
theorem IsSetConvexGeometry.exists_chains_of_convexDim [Finite X] {C : Set (Set X)}
    (hC : IsSetConvexGeometry C) :
    ∃ L : Fin (convexDim C) → LinearOrder X, C = chainsGeneratedFamily L := by
  obtain ⟨k, _, L, hL⟩ := isSetConvexGeometry_iff_exists_chainsGeneratedFamily.mp hC
  exact convexDim_spec ⟨k, L, hL⟩

/-- Minimality of `convexDim C`: if `k` linear orders generate `C`, then `convexDim C ≤ k`. -/
theorem convexDim_le_of_eq_chainsGeneratedFamily {C : Set (Set X)} {k : ℕ}
    (L : Fin k → LinearOrder X) (hL : C = chainsGeneratedFamily L) : convexDim C ≤ k := by
  classical
  have hex : ∃ m : ℕ, HasChainsGenerationOfCard C m := ⟨k, L, hL⟩
  change (if h : ∃ m, HasChainsGenerationOfCard C m then Nat.find h else 0) ≤ k
  split_ifs; exact Nat.find_min' hex ⟨L, hL⟩

/-- Every convex geometry `C` on `[Finite X] [Nonempty X]` satisfies `1 ≤ convexDim C`. -/
theorem one_le_convexDim [Finite X] [Nonempty X] {C : Set (Set X)}
    (hC : IsSetConvexGeometry C) : 1 ≤ convexDim C := by
  obtain ⟨L, hL⟩ := hC.exists_chains_of_convexDim
  by_contra! hlt
  have _ : IsEmpty (Fin (convexDim C)) := Nat.lt_one_iff.mp hlt ▸ inferInstance
  rw [chainsGeneratedFamily_of_isEmpty L] at hL
  have hemp : (∅ : Set X) = Set.univ := Set.mem_singleton_iff.mp (hL ▸ hC.empty_mem)
  obtain ⟨x⟩ := ‹Nonempty X›
  exact Set.notMem_empty x (hemp.symm ▸ Set.mem_univ x)

/-- `NeZero (convexDim C)` for any convex geometry `C` on `[Finite X] [Nonempty X]`. -/
theorem IsSetConvexGeometry.neZero_convexDim [Finite X] [Nonempty X] {C : Set (Set X)}
    (hC : IsSetConvexGeometry C) : NeZero (convexDim C) :=
  ⟨Nat.ne_of_gt (one_le_convexDim hC)⟩

end ChainGeneration

/-! ### 4. Join-Semidistributivity, Lower Semimodularity, and Lattice Representation -/

section LatticeRepresentation

/-- A lattice `L` is *join-semidistributive* (`(JSD)`) if for all `x, y, z : L`,
`x ⊔ y = x ⊔ z` implies `x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z)`. -/
def IsJoinSemidistributive (L : Type*) [Lattice L] : Prop :=
  ∀ ⦃x y z : L⦄, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z)

/-- Definitional equality for `IsJoinSemidistributive`. -/
theorem isJoinSemidistributive_def (L : Type*) [Lattice L] :
    IsJoinSemidistributive L =
      (∀ ⦃x y z : L⦄, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z)) := rfl

/-- Logical characterization of `IsJoinSemidistributive`. -/
@[grind =] theorem isJoinSemidistributive_iff {L : Type*} [Lattice L] :
    IsJoinSemidistributive L ↔
      ∀ ⦃x y z : L⦄, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z) := Iff.rfl

/-- Equivalent simplified form of join-semidistributivity: `x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y`. -/
theorem isJoinSemidistributive_iff_sup_inf_eq {L : Type*} [Lattice L] :
    IsJoinSemidistributive L ↔ ∀ ⦃x y z : L⦄, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y :=
  ⟨fun h _ _ _ hxyz ↦ by rw [h hxyz, ← hxyz, inf_idem],
   fun h _ _ _ hxyz ↦ by rw [h hxyz, ← hxyz, inf_idem]⟩

/-- Applying `IsJoinSemidistributive` in simplified form `x ⊔ (y ⊓ z) = x ⊔ y`. -/
theorem IsJoinSemidistributive.sup_inf_eq {L : Type*} [Lattice L]
    (hL : IsJoinSemidistributive L) {x y z : L} (h : x ⊔ y = x ⊔ z) : x ⊔ (y ⊓ z) = x ⊔ y :=
  isJoinSemidistributive_iff_sup_inf_eq.mp hL h

/-- Every distributive lattice is join-semidistributive. -/
theorem isJoinSemidistributive_of_distribLattice (L : Type*) [DistribLattice L] :
    IsJoinSemidistributive L := fun x y z _ ↦ sup_inf_left x y z

/-- Join-semidistributivity is preserved along any injective `LatticeHom`. -/
theorem IsJoinSemidistributive.of_injective_latticeHom {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (hL₂ : IsJoinSemidistributive L₂) (f : LatticeHom L₁ L₂) (hf : Function.Injective f) :
    IsJoinSemidistributive L₁ := fun _ _ _ hxyz ↦ hf <| by
  simp only [map_sup, map_inf]; exact hL₂ (by simpa only [map_sup] using congrArg f hxyz)

/-- Every sublattice `S : Sublattice L` of a join-semidistributive lattice is
join-semidistributive. -/
theorem IsJoinSemidistributive.sublattice {L : Type*} [Lattice L]
    (hL : IsJoinSemidistributive L) (S : Sublattice L) : IsJoinSemidistributive S :=
  hL.of_injective_latticeHom S.subtype Subtype.val_injective

/-- Join-semidistributivity is invariant under `OrderIso`. -/
theorem isJoinSemidistributive_iff_of_orderIso {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (e : L₁ ≃o L₂) : IsJoinSemidistributive L₁ ↔ IsJoinSemidistributive L₂ :=
  ⟨fun h₁ ↦ h₁.of_injective_latticeHom
      { toFun := e.symm, map_sup' := map_sup e.symm, map_inf' := map_inf e.symm } e.symm.injective,
   fun h₂ ↦ h₂.of_injective_latticeHom
      { toFun := e, map_sup' := map_sup e, map_inf' := map_inf e } e.injective⟩

/-- Covering relation `a ⋖ b` is preserved and reflected by any `OrderIso`. -/
private lemma covBy_iff_of_orderIso {P₁ P₂ : Type*} [Preorder P₁] [Preorder P₂]
    (e : P₁ ≃o P₂) {a b : P₁} : e a ⋖ e b ↔ a ⋖ b :=
  ⟨fun h ↦ ⟨e.lt_iff_lt.mp h.lt, fun _ hac hcb ↦ h.2 (e.lt_iff_lt.mpr hac) (e.lt_iff_lt.mpr hcb)⟩,
   fun h ↦ ⟨e.lt_iff_lt.mpr h.lt, fun c hac hcb ↦ h.2
      (by simpa using e.symm.lt_iff_lt.mpr hac) (by simpa using e.symm.lt_iff_lt.mpr hcb)⟩⟩

/-- Lower semimodularity (`IsLowerModularLattice`) is invariant under `OrderIso`. -/
theorem isLowerModularLattice_iff_of_orderIso {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (e : L₁ ≃o L₂) : IsLowerModularLattice L₁ ↔ IsLowerModularLattice L₂ := by
  refine ⟨fun h₁ ↦ ⟨fun {a b} hcov ↦ ?_⟩, fun h₂ ↦ ⟨fun {a b} hcov ↦ ?_⟩⟩
  · have hcov' : e.symm a ⋖ e.symm a ⊔ e.symm b := by
      rw [← map_sup]; exact (covBy_iff_of_orderIso e.symm).mpr hcov
    have hres := @IsLowerModularLattice.inf_covBy_of_covBy_sup L₁ _ h₁ _ _ hcov'
    rw [← map_inf] at hres; exact (covBy_iff_of_orderIso e.symm).mp hres
  · have hcov' : e a ⋖ e a ⊔ e b := by rw [← map_sup]; exact (covBy_iff_of_orderIso e).mpr hcov
    have hres := @IsLowerModularLattice.inf_covBy_of_covBy_sup L₂ _ h₂ _ _ hcov'
    rw [← map_inf] at hres; exact (covBy_iff_of_orderIso e).mp hres

/-! #### Forward Direction: Finite Convex Geometries are `(JSD)` and `(LSM)` -/

/-- Cover characterization in the closed-set poset `ClosedSet C` of a finite convex geometry:
`A ⋖ B` if and only if there exists `x ∉ A` with `(B : Set X) = insert x (A : Set X)`. -/
theorem ClosedSet.covBy_iff_exists_insert {X : Type*} [Finite X] {C : Set (Set X)}
    (hC : IsSetConvexGeometry C) {A B : ClosedSet C} :
    A ⋖ B ↔ ∃ x : X, x ∉ (A : Set X) ∧ (B : Set X) = insert x (A : Set X) := by
  refine ⟨fun hcov ↦ ?_, fun ⟨x, hxA, hBeq⟩ ↦ ?_⟩
  · obtain ⟨x, ⟨hxB, hxA⟩, hinsC⟩ := exists_insert_mem_of_ssubset hC A.coe_mem B.coe_mem hcov.lt
    let M : ClosedSet C := ⟨insert x (A : Set X), hinsC⟩
    have hEq : M = B := eq_of_le_of_not_lt (Set.insert_subset hxB hcov.le)
      (hcov.2 (Set.ssubset_insert hxA))
    exact ⟨x, hxA, (congrArg SetLike.coe hEq).symm⟩
  · refine ⟨ClosedSet.lt_iff_ssubset.mpr (hBeq ▸ Set.ssubset_insert hxA), fun D hAD hDB ↦ ?_⟩
    obtain ⟨y, hyD, hyA⟩ := Set.exists_of_ssubset hAD
    have hyIns : y ∈ insert x (A : Set X) := hBeq ▸ hDB.le hyD
    rcases Set.mem_insert_iff.mp hyIns with rfl | hyA'
    · have hBD : (B : Set X) ⊆ D := by rw [hBeq]; exact Set.insert_subset hyD hAD.le
      exact hDB.not_ge hBD
    · exact hyA hyA'

/-- **Forward `(JSD)` for finite convex geometries**: for any finite convex geometry `C` on `X`,
`ClosedSet C` is join-semidistributive. -/
theorem isJoinSemidistributive_closedSet {X : Type*} [Finite X] {C : Set (Set X)}
    [IsGroundedClosureSystem C] (hC : IsSetConvexGeometry C) :
    IsJoinSemidistributive (ClosedSet C) := by
  have hCG := isSetConvexGeometry_iff_isConvexGeometryFamily.mp hC
  rw [isJoinSemidistributive_iff_sup_inf_eq]
  intro A B D hABD
  refine le_antisymm (sup_le le_sup_left (inf_le_left.trans le_sup_right)) ?_
  rw [ClosedSet.le_iff_subset]
  set K := A ⊔ B
  have hExtAB : Set.convexityExt C K ⊆ (A : Set X) ∪ B :=
    Set.convexityExt_convexityHull_subset C ((A : Set X) ∪ B)
  have hExtAD : Set.convexityExt C K ⊆ (A : Set X) ∪ D := by
    rw [congrArg SetLike.coe hABD]; exact Set.convexityExt_convexityHull_subset C ((A : Set X) ∪ D)
  have hExtSub : Set.convexityExt C K ⊆ (A : Set X) ∪ ((B : Set X) ∩ D) := fun u hu ↦
    (hExtAB hu).elim Or.inl fun huB ↦ (hExtAD hu).elim Or.inl fun huD ↦ Or.inr ⟨huB, huD⟩
  exact (hCG.convexityHull_convexityExt K.coe_mem).symm ▸ Set.convexityHull_mono hExtSub

/-- **Forward `(LSM)` for finite convex geometries**: for any finite convex geometry `C` on `X`,
`ClosedSet C` is a lower modular (lower semimodular) lattice. -/
theorem isLowerModularLattice_closedSet {X : Type*} [Finite X] {C : Set (Set X)}
    [IsGroundedClosureSystem C] (hC : IsSetConvexGeometry C) :
    IsLowerModularLattice (ClosedSet C) where
  inf_covBy_of_covBy_sup {A B} hcov := by
    rw [ClosedSet.covBy_iff_exists_insert hC] at hcov ⊢
    obtain ⟨p, hpA, hSupEq⟩ := hcov
    refine ⟨p, fun hpAB ↦ hpA hpAB.1, ?_⟩
    have hBSubIns : (B : Set X) ⊆ insert p (A : Set X) := hSupEq ▸ (le_sup_right : B ≤ A ⊔ B)
    have hpB : p ∈ (B : Set X) := by
      by_contra hpNotB
      have hBSubA : (B : Set X) ⊆ A := fun z hzB ↦
        (Set.mem_insert_iff.mp (hBSubIns hzB)).resolve_left fun hzp ↦ hpNotB (hzp ▸ hzB)
      have hInsSubA : insert p (A : Set X) ⊆ A := hSupEq ▸ (sup_le le_rfl hBSubA : A ⊔ B ≤ A)
      exact hpA (hInsSubA (Set.mem_insert p (A : Set X)))
    ext z; simp only [ClosedSet.coe_inf, Set.mem_insert_iff, Set.mem_inter_iff]
    exact ⟨fun hzB ↦ (Set.mem_insert_iff.mp (hBSubIns hzB)).elim Or.inl
        fun hzA ↦ Or.inr ⟨hzA, hzB⟩, fun h ↦ h.elim (· ▸ hpB) And.right⟩

/-! #### Converse Direction: Finite `(JSD)` + `(LSM)` Lattices are Convex Geometries (AGT 1.9) -/

/-- In a finite nontrivial lattice `L`, `{j : L // SupIrred j}` is nonempty. -/
theorem nonempty_supIrred_of_finite_nontrivial (L : Type*) [Lattice L] [Finite L] [Nontrivial L] :
    Nonempty {j : L // SupIrred j} := by
  classical
  have _ : Fintype L := Fintype.ofFinite L
  let _ : OrderBot L := Fintype.toOrderBot L
  obtain ⟨a, b, hab⟩ := exists_pair_ne L
  have hne : a ≠ ⊥ ∨ b ≠ ⊥ := by by_contra! h; exact hab (h.1.trans h.2.symm)
  obtain ⟨x, hxbot⟩ : ∃ x : L, x ≠ ⊥ := hne.elim (⟨a, ·⟩) (⟨b, ·⟩)
  obtain ⟨s, hsSup, hsIrred⟩ := exists_supIrred_decomposition x
  have hsNe : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
    hxbot (by simpa [h0] using hsSup.symm)
  exact ⟨⟨hsNe.choose, hsIrred hsNe.choose_spec⟩⟩

/-- Join-irreducible ideal family `{φ x | x : L}` on `{j : L // SupIrred j}` for a lattice `L`. -/
def supIrredIdealFamily (L : Type*) [Lattice L] : Set (Set {j : L // SupIrred j}) :=
  Set.range fun x : L ↦ {j : {j : L // SupIrred j} | j.1 ≤ x}

/-- **Adaricheva–Gorbunov–Tumanov / Edelman finite lattice representation theorem** (converse):
every finite nontrivial lattice `L` with `IsJoinSemidistributive L` and `IsLowerModularLattice L`
is order-isomorphic to `ClosedSet (supIrredIdealFamily L)` for the convex geometry
`supIrredIdealFamily L` on `{j : L // SupIrred j}`. -/
theorem isSetConvexGeometry_supIrredIdealFamily_and_orderIso
    (L : Type*) [Lattice L] [Finite L] [Nontrivial L]
    (hJSD : IsJoinSemidistributive L) [IsLowerModularLattice L] :
    IsSetConvexGeometry (supIrredIdealFamily L) ∧
      Nonempty (L ≃o ClosedSet (supIrredIdealFamily L)) := by
  classical
  have _ : Fintype L := Fintype.ofFinite L
  let _ : BoundedOrder L := Fintype.toBoundedOrder L
  let J := {j : L // SupIrred j}
  let φ : L → Set J := fun x ↦ {j : J | j.1 ≤ x}
  have hLeIffSub : ∀ x y : L, x ≤ y ↔ φ x ⊆ φ y := fun x y ↦
    ⟨fun hxy _ hj ↦ hj.trans hxy, fun hsub ↦ by
      obtain ⟨s, rfl, hs⟩ := exists_supIrred_decomposition x
      exact Finset.sup_le fun j hj ↦ hsub (a := ⟨j, hs hj⟩) (Finset.le_sup (f := id) hj)⟩
  have hφInj : Function.Injective φ :=
    fun x y h ↦ le_antisymm ((hLeIffSub x y).mpr h.subset) ((hLeIffSub y x).mpr h.symm.subset)
  have hφBot : φ ⊥ = ∅ := Set.ext fun j ↦ by
    simp only [φ, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, le_bot_iff]
    exact j.2.ne_bot
  have hCS : PaperLib.Set.IsClosureSystem (supIrredIdealFamily L) :=
    PaperLib.Set.isClosureSystem_of_finite ⟨⊤, by ext j; simp⟩ <| by
      rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x ⊓ y, by ext j; simp⟩
  have hHullIns : ∀ (k : L) (p : J),
      Set.convexityHull (supIrredIdealFamily L) (insert p (φ k)) = φ (k ⊔ p.1) := fun k p ↦
    Set.Subset.antisymm
      (Set.convexityHull_min (Set.insert_subset le_sup_right fun _ hj ↦ hj.trans le_sup_left)
        ⟨k ⊔ p.1, rfl⟩)
      fun _ hj ↦ Set.mem_convexityHull_iff.mpr <| by
        rintro _ ⟨w, rfl⟩ hSub
        exact hj.trans (sup_le ((hLeIffSub k w).mpr ((Set.subset_insert p (φ k)).trans hSub))
          (hSub (Set.mem_insert p (φ k))))
  have hAE : Set.HasAntiExchange (supIrredIdealFamily L) := by
    rintro _ ⟨k, rfl⟩ p q hpNot hqNot hpq hpIn hqIn
    rw [hHullIns k q] at hpIn; rw [hHullIns k p] at hqIn
    have hmEq : k ⊔ p.1 = k ⊔ q.1 := le_antisymm (sup_le le_sup_left hpIn) (sup_le le_sup_left hqIn)
    set m := k ⊔ p.1
    have hkm : k < m := lt_of_le_of_ne le_sup_left fun hEq ↦ hpNot (le_sup_right.trans hEq.symm.le)
    obtain ⟨u, hku, huCov⟩ := exists_le_covBy_of_lt hkm
    have hpuNot : ¬ p.1 ≤ u := fun hpu ↦ huCov.ne (le_antisymm huCov.le (sup_le hku hpu))
    have hquNot : ¬ q.1 ≤ u := fun hqu ↦ huCov.ne (le_antisymm huCov.le (hmEq ▸ sup_le hku hqu))
    have hupEq : u ⊔ p.1 = m := eq_of_le_of_not_lt (sup_le huCov.le le_sup_right) fun hlt ↦
      hpuNot (le_sup_right.trans (huCov.eq_or_eq le_sup_left hlt.le |>.resolve_right hlt.ne).le)
    have huqEq : u ⊔ q.1 = m := eq_of_le_of_not_lt (sup_le huCov.le (hmEq ▸ le_sup_right)) fun hlt ↦
      hquNot (le_sup_right.trans (huCov.eq_or_eq le_sup_left hlt.le |>.resolve_right hlt.ne).le)
    have hJSDu : u ⊔ (p.1 ⊓ q.1) = m := (hJSD.sup_inf_eq (hupEq.trans huqEq.symm)).trans hupEq
    have hpqNotLeU : ¬ p.1 ⊓ q.1 ≤ u := fun hle ↦
      huCov.ne (le_antisymm huCov.le (hJSDu ▸ sup_le le_rfl hle))
    obtain ⟨s, hsSup, _⟩ := exists_supIrred_decomposition (p.1 ⊓ q.1)
    have hExR : ∃ r ∈ s, ¬ r ≤ u := by
      by_contra! hall; exact hpqNotLeU (hsSup ▸ Finset.sup_le hall)
    obtain ⟨r, hrs, hrNotU⟩ := hExR
    have hrLePQ : r ≤ p.1 ⊓ q.1 := hsSup ▸ Finset.le_sup (f := id) hrs
    have hDeriveFalse : ∀ (a : J), u ⊔ a.1 = m → ¬ a.1 ≤ u → p.1 ⊓ q.1 < a.1 → False := by
      intro a huaEq hauNot hltA
      have hrLtA : r < a.1 := lt_of_le_of_lt hrLePQ hltA
      have hLSM : u ⊓ a.1 ⋖ a.1 := IsLowerModularLattice.inf_covBy_of_covBy_sup (huaEq.symm ▸ huCov)
      let w := (u ⊓ a.1) ⊔ r
      have hwGtInf : u ⊓ a.1 < w := lt_of_le_of_ne le_sup_left fun hEq ↦
        hrNotU ((le_sup_right.trans hEq.symm.le).trans inf_le_left)
      have hwEqA : w = a.1 := eq_of_le_of_not_lt (sup_le inf_le_right hrLtA.le) (hLSM.2 hwGtInf)
      exact (a.2.2 hwEqA).elim (fun hInfEq ↦ hauNot (hInfEq ▸ inf_le_left)) hrLtA.ne
    by_cases hpLeQ : p.1 ≤ q.1
    · have hpLtQ : p.1 < q.1 := lt_of_le_of_ne hpLeQ fun hEq ↦ hpq (Subtype.ext hEq)
      exact hDeriveFalse q huqEq hquNot ((inf_eq_left.mpr hpLeQ).symm ▸ hpLtQ)
    · exact hDeriveFalse p hupEq hpuNot
        (lt_of_le_of_ne inf_le_left fun hEq ↦ hpLeQ (inf_eq_left.mp hEq))
  have hCG : IsSetConvexGeometry (supIrredIdealFamily L) :=
    isSetConvexGeometry_iff_isClosureSystem_and_hasAntiExchange.mpr ⟨hCS, ⟨⊥, hφBot⟩, hAE⟩
  have hMemEx : ∀ A : ClosedSet (supIrredIdealFamily L), ∃ x : L, φ x = A.carrier := fun A ↦ A.mem'
  exact ⟨hCG, ⟨{ toFun := fun x ↦ ⟨φ x, ⟨x, rfl⟩⟩
                 invFun := fun A ↦ (hMemEx A).choose
                 left_inv := fun x ↦ hφInj (hMemEx ⟨φ x, ⟨x, rfl⟩⟩).choose_spec
                 right_inv := fun A ↦ ClosedSet.ext (hMemEx A).choose_spec
                 map_rel_iff' := fun {x y} ↦ (hLeIffSub x y).symm }⟩⟩

/-- Packaging of the converse representation theorem on `Type u`. -/
theorem exists_finite_setConvexGeometry_orderIso.{u}
    (L : Type u) [Lattice L] [Finite L] [Nontrivial L]
    (hJSD : IsJoinSemidistributive L) [IsLowerModularLattice L] :
    ∃ (X : Type u) (_ : Finite X) (_ : Nonempty X) (G : SetConvexGeometry X),
      Nonempty (L ≃o G.ClosedSet) := by
  obtain ⟨hCG, ⟨iso⟩⟩ := isSetConvexGeometry_supIrredIdealFamily_and_orderIso L hJSD
  exact ⟨{j : L // SupIrred j}, inferInstance, nonempty_supIrred_of_finite_nontrivial L,
    ⟨supIrredIdealFamily L, hCG⟩, ⟨iso⟩⟩

/-- **Full Adaricheva–Gorbunov–Tumanov / Edelman equivalence**:
a finite nontrivial lattice `L : Type u` is isomorphic to the closed-set lattice of a finite
nonempty convex geometry iff `L` satisfies `(JSD)` and `(LSM)`. -/
theorem finite_lattice_isomorphic_convexGeometry_iff.{u}
    (L : Type u) [Lattice L] [Finite L] [Nontrivial L] :
    (IsJoinSemidistributive L ∧ IsLowerModularLattice L) ↔
      ∃ (X : Type u) (_ : Finite X) (_ : Nonempty X) (G : SetConvexGeometry X),
        Nonempty (L ≃o G.ClosedSet) :=
  ⟨fun ⟨hJSD, hLSM⟩ ↦ @exists_finite_setConvexGeometry_orderIso L _ _ _ hJSD hLSM,
   fun ⟨_, _, _, G, ⟨iso⟩⟩ ↦
     ⟨(isJoinSemidistributive_iff_of_orderIso iso).mpr (isJoinSemidistributive_closedSet G.2),
      (isLowerModularLattice_iff_of_orderIso iso).mpr (isLowerModularLattice_closedSet G.2)⟩⟩

end LatticeRepresentation

end Papers.arxiv_2508_15511
