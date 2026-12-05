module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrik Jansson, Nicola Botta, Tim Richter,
   "Optimization under uncertainty: understanding orders and testing programs with
   specifications", arXiv:2503.18561, https://arxiv.org/abs/2503.18561. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperLib.Optimization.Multiobjective.Basic
public import Papers.arxiv_2503_18561.ParetoOptimality

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Multi-Objective Optimization, Single-Objective Reductions, and Benchmark Applications

This module formalizes componentwise Pareto dominance, generic finite multi-objective solvers,
relationships and counterexamples connecting multi-objective and single-objective optimization,
continuous two-objective benchmark problems with safety partitioning, and the evolutionary
Pareto-partition invariant from Patrik Jansson, Nicola Botta, and Tim Richter, *Optimization under
uncertainty: understanding orders and testing programs with specifications* (`arXiv:2503.18561`),
under standard Lean axioms.

## Main declarations

- **Componentwise Pareto dominance**: `paretoDom`, `paretoDom_iff`, `paretoDom_iff_lt`,
  `paretoDom_fin_two`, `instDecidableRelParetoDom`, `paretoDom_irrefl`, `instIrreflParetoDom`,
  `paretoDom_trans`, `instIsTransParetoDom`, `paretoDom_asymm`,
  `not_total_paretoDom_of_nontrivial`, `not_total_paretoDom_int2`, `not_stdTotal_paretoDom_int2`,
  `not_trichotomous_paretoDom_int2`.
- **Generic multi-objective solvers**: `paretoMin`, `argparetoMin`, `mem_paretoMin_iff`,
  `mem_argparetoMin_iff`, `paretoMin_subset_image`, `argparetoMin_subset`, `paretoMin_nonempty`,
  `argparetoMin_nonempty`, `image_argparetoMin_eq_paretoMin`, `mem_argparetoMin_iff_isEfficient`,
  `paretoMin_isParetoOptOf_image`, `mem_paretoMin_of_mem_argparetoMin`,
  `mem_argparetoMin_of_mem_paretoMin`, `eq_paretoMin_and_argparetoMin_of_spec`, `listParetoMin`,
  `listArgparetoMin`, `listParetoMin_toFinset`, `listArgparetoMin_toFinset`.
- **Multi-objective vs. single-objective optimization**: `coord1`, `paretoMin_coord1`,
  `argparetoMin_coord1`, `argparetoMin_unique`, `testfun`, `finMin_mem_image_argparetoMin`,
  `singleton_finMin_subset_image_argparetoMin`, `image_argmin_subset_image_argparetoMin`,
  `CandidateProp213`, `candidateProp213_iff_coord1`, `argparetoMin_coord1_const`,
  `argparetoMin_zero_id`, `argparetoMin_zero_id_eq_singleton`, `card_argparetoMin_zero_id`,
  `not_candidateProp213_zero_id`, `testfun3`, `not_candidateProp213_testfun3_pair`,
  `not_forall_candidateProp213_testfun3`.
- **Continuous two-objective benchmark and safety partition**: `benchmarkF1`, `benchmarkF2`,
  `benchmarkMO`, `benchmarkDomain`, `benchmarkF1_pi_pi`, `benchmarkF1_ge`, `benchmarkF1_eq_min_iff`,
  `benchmarkF2_nonneg`, `benchmarkF2_three_two`, `benchmarkF2_eq_zero_first_quadrant_iff`,
  `exists_zero_benchmarkF2_quadrant1`, `exists_zero_benchmarkF2_quadrant2`,
  `exists_zero_benchmarkF2_quadrant3`, `exists_zero_benchmarkF2_quadrant4`,
  `benchmarkF2_has_zero_in_all_four_quadrants`, `isEfficient_benchmarkMO_pi_pi`,
  `benchmarkF1_three_two_lt`, `benchmarkF1_three_two_lt_of_benchmarkF2_eq_zero`,
  `isWeaklyEfficient_benchmarkMO_three_two`, `isEfficient_benchmarkMO_three_two`, `IsSafeOutcome`,
  `IsSafeControl`, `isSafeControl_benchmarkMO_three_two`, `benchmarkF2_pi_pi_gt_safety_threshold`,
  `not_isSafeControl_benchmarkMO_pi_pi`.
- **Evolutionary Pareto-partition invariant**: `IsParetoPartition`, `isParetoPartition_empty`,
  `isParetoPartition_seed`, `sdiff_union_argparetoMin`, `stepParetoPartition`,
  `stepParetoPartition_preserves`, `stepParetoPartition_union`, `evolveParetoPartition`,
  `evolveParetoPartition_preserves`, `evolveParetoPartition_union`,
  `evolveParetoPartition_empty_fst`.

## Source correspondence

- Section 2.2:
  - Componentwise dominance `(≺)` via `comps all (<=)` and `comps any (<)` (lines 1417–1445):
    `paretoDom`, `paretoDom_def`, `paretoDom_iff`, `paretoDom_iff_lt`, `instDecidableRelParetoDom`.
  - Order tests `testAntiReflexive`, `testTransitive`, `testNotTotal` (lines 1448–1466):
    `paretoDom_irrefl`, `instIrreflParetoDom`, `paretoDom_trans`, `instIsTransParetoDom`,
    `not_total_paretoDom_of_nontrivial`, `not_total_paretoDom_int2`, `not_stdTotal_paretoDom_int2`,
    `not_trichotomous_paretoDom_int2`.
  - Generic multi-objective solvers and specifications 2.7–2.9 (lines 1468–1583): `paretoMin`,
    `argparetoMin`, `listParetoMin`, `listArgparetoMin`, `mem_argparetoMin_iff_isEfficient`,
    `paretoMin_isParetoOptOf_image` (2.7), `mem_paretoMin_of_mem_argparetoMin` (2.8),
    `mem_argparetoMin_of_mem_paretoMin` (2.9), `eq_paretoMin_and_argparetoMin_of_spec`,
    `paretoMin_id`, `argparetoMin_id`.
- Section 2.3:
  - Single-objective specialization 2.10 and 2.11 via `C₁` (lines 1592–1628): `coord1`,
    `paretoMin_coord1` (2.10), `argparetoMin_coord1` (2.11), `argparetoMin_unique`, `testfun`.
  - Coordinate minimum inclusion 2.12 and equivalence chain (lines 1629–1689):
    `finMin_mem_image_argparetoMin` (2.12), `singleton_finMin_subset_image_argparetoMin_iff`,
    `singleton_finMin_subset_image_argparetoMin`,
    `finMin_mem_image_argparetoMin_iff_image_argmin_subset`,
    `image_argmin_subset_image_argparetoMin`.
  - Refutation of candidate property 2.13 and `testfun3` counterexample (lines 1690–1733):
    `CandidateProp213`, `candidateProp213_iff_coord1`, `argparetoMin_coord1_const`,
    `argparetoMin_zero_id`, `argparetoMin_zero_id_eq_singleton`, `card_argparetoMin_zero_id`,
    `not_candidateProp213_zero_id`, `testfun3`, `not_candidateProp213_testfun3_pair`,
    `not_forall_candidateProp213_testfun3`.
- Section 2.4:
  - Benchmark MOO problem on `[-5, 5] × [-5, 5]` and ground-truth extrema (lines 1817–1959):
    `benchmarkF1`, `benchmarkF2`, `benchmarkMO`, `benchmarkDomain`, `benchmarkF1_pi_pi`,
    `benchmarkF1_ge`, `benchmarkF1_eq_min_iff`, `benchmarkF2_nonneg`, `benchmarkF2_three_two`,
    `benchmarkF2_has_zero_in_all_four_quadrants`, `isEfficient_benchmarkMO_pi_pi`,
    `benchmarkF1_three_two_lt`, `benchmarkF1_three_two_lt_of_benchmarkF2_eq_zero`,
    `isWeaklyEfficient_benchmarkMO_three_two`, `isEfficient_benchmarkMO_three_two`.
  - Operational safety predicate `x₂ ≤ 0.15` and safe/unsafe Pareto controls (lines 1960–1964):
    `IsSafeOutcome`, `IsSafeControl`, `isSafeControl_benchmarkMO_three_two`,
    `benchmarkF2_pi_pi_gt_safety_threshold`, `not_isSafeControl_benchmarkMO_pi_pi`.
  - Evolutionary Pareto-partition invariant `(*)` and modified `bump` update (lines 2048–2104):
    `IsParetoPartition`, `isParetoPartition_empty`, `isParetoPartition_seed`,
    `stepParetoPartition`, `stepParetoPartition_preserves`, `stepParetoPartition_union`,
    `evolveParetoPartition`, `evolveParetoPartition_preserves`, `evolveParetoPartition_empty_fst`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_18561

/-! ### Componentwise Pareto dominance -/

section ParetoDominance

/-- Componentwise strict Pareto dominance on tuples `x, x' : ι → B`: `x` is less than or equal to
`x'` in every coordinate and strictly less in at least one coordinate. -/
def paretoDom {ι B : Type*} [Preorder B] (x x' : ι → B) : Prop :=
  (∀ i, x i ≤ x' i) ∧ ∃ i, x i < x' i

/-- Definitional expansion of `paretoDom`. -/
theorem paretoDom_def {ι B : Type*} [Preorder B] (x x' : ι → B) :
    paretoDom x x' = ((∀ i, x i ≤ x' i) ∧ ∃ i, x i < x' i) := rfl

/-- Logical characterization of `paretoDom`. -/
@[simp, grind =]
theorem paretoDom_iff {ι B : Type*} [Preorder B] {x x' : ι → B} :
    paretoDom x x' ↔ (∀ i, x i ≤ x' i) ∧ ∃ i, x i < x' i := Iff.rfl

/-- Componentwise dominance `paretoDom x x'` coincides with strict inequality `x < x'` in the
product order on `ι → B`. -/
theorem paretoDom_iff_lt {ι B : Type*} [Preorder B] {x x' : ι → B} :
    paretoDom x x' ↔ x < x' := by rw [paretoDom_iff, Pi.lt_def, Pi.le_def]

/-- Two-coordinate expansion of `paretoDom` on `Fin 2 → B`. -/
theorem paretoDom_fin_two {B : Type*} [Preorder B] {x x' : Fin 2 → B} :
    paretoDom x x' ↔ x 0 ≤ x' 0 ∧ x 1 ≤ x' 1 ∧ (x 0 < x' 0 ∨ x 1 < x' 1) := by
  rw [paretoDom_iff]; simp only [Fin.forall_fin_two, Fin.exists_fin_two]; tauto

/-- Decidability of `paretoDom` over a finite index type `ι` with decidable `≤` and `<` on `B`. -/
instance instDecidableRelParetoDom {ι B : Type*} [Fintype ι] [Preorder B]
    [DecidableLE B] [DecidableLT B] : DecidableRel (@paretoDom ι B _) :=
  fun x x' ↦ decidable_of_iff ((∀ i, x i ≤ x' i) ∧ ∃ i, x i < x' i) paretoDom_iff.symm

/-- Anti-reflexivity (irreflexivity) of componentwise Pareto dominance `paretoDom`. -/
theorem paretoDom_irrefl {ι B : Type*} [Preorder B] (x : ι → B) : ¬ paretoDom x x := by
  rw [paretoDom_iff_lt]; exact lt_irrefl x

/-- Irreflexivity typeclass instance for `paretoDom`. -/
instance instIrreflParetoDom {ι B : Type*} [Preorder B] : Std.Irrefl (@paretoDom ι B _) :=
  ⟨paretoDom_irrefl⟩

/-- Transitivity of componentwise Pareto dominance `paretoDom`. -/
theorem paretoDom_trans {ι B : Type*} [Preorder B] {x y z : ι → B}
    (hxy : paretoDom x y) (hyz : paretoDom y z) : paretoDom x z := by
  rw [paretoDom_iff_lt] at hxy hyz ⊢; exact hxy.trans hyz

/-- Transitivity typeclass instance for `paretoDom`. -/
instance instIsTransParetoDom {ι B : Type*} [Preorder B] : IsTrans (ι → B) (@paretoDom ι B _) :=
  ⟨fun _ _ _ ↦ paretoDom_trans⟩

/-- Asymmetry of componentwise Pareto dominance `paretoDom`. -/
theorem paretoDom_asymm {ι B : Type*} [Preorder B] {x y : ι → B}
    (hxy : paretoDom x y) : ¬ paretoDom y x :=
  fun hyx ↦ paretoDom_irrefl x (paretoDom_trans hxy hyx)

/-- Strong dominance in every coordinate implies `paretoDom` whenever `[Nonempty ι]`. -/
theorem paretoDom_of_stronglyDominates {ι B : Type*} [Nonempty ι] [Preorder B] {x y : ι → B}
    (h : Multiobjective.StronglyDominates x y) : paretoDom x y :=
  paretoDom_iff_lt.mpr h.lt

/-- Whenever `ι` has at least two distinct coordinates and `B` contains a strict inequality
`b₁ < b₂`, there exist distinct tuples `x ≠ y` in `ι → B` neither of which dominates the other. -/
theorem not_total_paretoDom_of_nontrivial {ι B : Type*} [Preorder B]
    (hι : ∃ i j : ι, i ≠ j) (hB : ∃ b₁ b₂ : B, b₁ < b₂) :
    ∃ x y : ι → B, x ≠ y ∧ ¬ paretoDom x y ∧ ¬ paretoDom y x := by
  classical
  obtain ⟨i, j, hij⟩ := hι
  obtain ⟨b₁, b₂, hlt⟩ := hB
  let x : ι → B := fun k ↦ if k = i then b₁ else b₂
  let y : ι → B := fun k ↦ if k = i then b₂ else b₁
  refine ⟨x, y, fun hxy ↦ ?_, ?_, ?_⟩
  · have hi : x i = y i := congr_fun hxy i
    simp only [x, y, ↓reduceIte] at hi; exact hlt.ne hi
  · rw [paretoDom_iff]; rintro ⟨hle, _⟩
    have hj : x j ≤ y j := hle j
    simp only [x, y, hij.symm, ↓reduceIte] at hj; exact not_le_of_gt hlt hj
  · rw [paretoDom_iff]; rintro ⟨hle, _⟩
    have hi : y i ≤ x i := hle i
    simp only [x, y, ↓reduceIte] at hi; exact not_le_of_gt hlt hi

/-- Concrete non-totality witness on `Fin 2 → ℤ`: there exist distinct integer pairs `x ≠ y`
neither of which dominates the other under `paretoDom`. -/
theorem not_total_paretoDom_int2 :
    ∃ x y : Fin 2 → ℤ, x ≠ y ∧ ¬ paretoDom x y ∧ ¬ paretoDom y x :=
  not_total_paretoDom_of_nontrivial ⟨0, 1, by decide⟩ ⟨0, 1, by decide⟩

/-- Componentwise dominance `paretoDom` on `Fin 2 → ℤ` does not satisfy `Std.Total`. -/
theorem not_stdTotal_paretoDom_int2 : ¬ Std.Total (@paretoDom (Fin 2) ℤ _) := by
  intro h; obtain ⟨x, y, _, hnxy, hnyx⟩ := not_total_paretoDom_int2
  exact (h.total x y).elim hnxy hnyx

/-- Componentwise dominance `paretoDom` on `Fin 2 → ℤ` does not satisfy `Std.Trichotomous`. -/
theorem not_trichotomous_paretoDom_int2 : ¬ Std.Trichotomous (@paretoDom (Fin 2) ℤ _) := by
  intro h; obtain ⟨x, y, hne, hnxy, hnyx⟩ := not_total_paretoDom_int2
  exact hne (h.trichotomous x y hnxy hnyx)

end ParetoDominance

/-! ### Generic multi-objective solvers `paretoMin` and `argparetoMin` -/

section MultiObjectiveSolvers

variable {A ι B : Type*} [Fintype ι] [LinearOrder B]

/-- Multi-objective Pareto minimum front `paretoOpt paretoDom (as.image fs)` attained by
`fs : A → ι → B` over a finite set `as : Finset A`. -/
def paretoMin (fs : A → ι → B) (as : Finset A) : Finset (ι → B) :=
  paretoOpt paretoDom (as.image fs)

theorem paretoMin_def (fs : A → ι → B) (as : Finset A) :
    paretoMin fs as = paretoOpt paretoDom (as.image fs) := rfl

/-- Subset of Pareto optimal controls in `as : Finset A` whose objective vector `fs a` belongs to
`paretoMin fs as`. -/
def argparetoMin (fs : A → ι → B) (as : Finset A) : Finset A :=
  as.filter (fun a ↦ fs a ∈ paretoMin fs as)

theorem argparetoMin_def (fs : A → ι → B) (as : Finset A) :
    argparetoMin fs as = as.filter (fun a ↦ fs a ∈ paretoMin fs as) := rfl

/-- Membership characterization for `paretoMin fs as`. -/
@[simp, grind =]
theorem mem_paretoMin_iff {fs : A → ι → B} {as : Finset A} {x : ι → B} :
    x ∈ paretoMin fs as ↔ (∃ a ∈ as, fs a = x) ∧ ∀ a' ∈ as, ¬ paretoDom (fs a') x := by
  rw [paretoMin_def, mem_paretoOpt_iff]; simp

/-- For `a ∈ as`, `fs a` lies in `paretoMin fs as` if and only if no `a' ∈ as` dominates `fs a`. -/
theorem fs_mem_paretoMin_iff_of_mem {fs : A → ι → B} {as : Finset A} {a : A} (ha : a ∈ as) :
    fs a ∈ paretoMin fs as ↔ ∀ a' ∈ as, ¬ paretoDom (fs a') (fs a) := by
  rw [mem_paretoMin_iff]; exact ⟨And.right, fun hnd ↦ ⟨⟨a, ha, rfl⟩, hnd⟩⟩

/-- Membership characterization for `argparetoMin fs as`. -/
@[simp, grind =]
theorem mem_argparetoMin_iff {fs : A → ι → B} {as : Finset A} {a : A} :
    a ∈ argparetoMin fs as ↔ a ∈ as ∧ ∀ a' ∈ as, ¬ paretoDom (fs a') (fs a) := by
  rw [argparetoMin_def, Finset.mem_filter, mem_paretoMin_iff]
  exact ⟨fun ⟨ha, _, hnd⟩ ↦ ⟨ha, hnd⟩, fun ⟨ha, hnd⟩ ↦ ⟨ha, ⟨a, ha, rfl⟩, hnd⟩⟩

@[simp] theorem paretoMin_empty (fs : A → ι → B) : paretoMin fs ∅ = ∅ := by
  rw [paretoMin_def, Finset.image_empty, paretoOpt_empty]

@[simp] theorem argparetoMin_empty (fs : A → ι → B) : argparetoMin fs ∅ = ∅ := by
  rw [argparetoMin_def, Finset.filter_empty]

@[simp] theorem paretoMin_singleton (fs : A → ι → B) (a : A) : paretoMin fs {a} = {fs a} := by
  rw [paretoMin_def, Finset.image_singleton, paretoOpt_singleton]

@[simp] theorem argparetoMin_singleton (fs : A → ι → B) (a : A) : argparetoMin fs {a} = {a} := by
  ext x; simp only [mem_argparetoMin_iff, Finset.mem_singleton]
  exact ⟨And.left, fun h ↦ h ▸ ⟨rfl, fun _ hb ↦ hb ▸ paretoDom_irrefl (fs x)⟩⟩

/-- The Pareto minimum front `paretoMin fs as` is a subset of `as.image fs`. -/
theorem paretoMin_subset_image (fs : A → ι → B) (as : Finset A) :
    paretoMin fs as ⊆ as.image fs := paretoOpt_subset paretoDom (as.image fs)

/-- The Pareto optimal control set `argparetoMin fs as` is a subset of `as`. -/
theorem argparetoMin_subset (fs : A → ι → B) (as : Finset A) :
    argparetoMin fs as ⊆ as := Finset.filter_subset _ as

/-- Over any nonempty finite set `as`, `paretoMin fs as` is nonempty. -/
theorem paretoMin_nonempty (fs : A → ι → B) {as : Finset A} (hne : as.Nonempty) :
    (paretoMin fs as).Nonempty := paretoOpt_nonempty (hne.image fs)

@[simp] theorem paretoMin_nonempty_iff {fs : A → ι → B} {as : Finset A} :
    (paretoMin fs as).Nonempty ↔ as.Nonempty := by
  rw [paretoMin_def, paretoOpt_nonempty_iff, Finset.image_nonempty]

/-- The image of `argparetoMin fs as` under `fs` equals `paretoMin fs as`. -/
theorem image_argparetoMin_eq_paretoMin (fs : A → ι → B) (as : Finset A) :
    (argparetoMin fs as).image fs = paretoMin fs as := by
  ext x; simp only [Finset.mem_image, mem_argparetoMin_iff, mem_paretoMin_iff]
  exact ⟨fun ⟨a, ⟨ha, hnd⟩, hfa⟩ ↦ ⟨⟨a, ha, hfa⟩, hfa ▸ hnd⟩,
    fun ⟨⟨a, ha, hfa⟩, hnd⟩ ↦ ⟨a, ⟨ha, hfa.symm ▸ hnd⟩, hfa⟩⟩

/-- Over any nonempty finite set `as`, `argparetoMin fs as` is nonempty. -/
theorem argparetoMin_nonempty (fs : A → ι → B) {as : Finset A} (hne : as.Nonempty) :
    (argparetoMin fs as).Nonempty :=
  Finset.image_nonempty.mp
    ((image_argparetoMin_eq_paretoMin fs as).symm ▸ paretoMin_nonempty fs hne)

@[simp] theorem argparetoMin_nonempty_iff {fs : A → ι → B} {as : Finset A} :
    (argparetoMin fs as).Nonempty ↔ as.Nonempty :=
  ⟨fun h ↦ h.mono (argparetoMin_subset fs as), argparetoMin_nonempty fs⟩

/-- Idempotence of `argparetoMin`: re-filtering `argparetoMin fs as` yields `argparetoMin fs as`. -/
@[simp] theorem argparetoMin_idem (fs : A → ι → B) (as : Finset A) :
    argparetoMin fs (argparetoMin fs as) = argparetoMin fs as := by
  ext a; simp only [mem_argparetoMin_iff]
  exact ⟨fun ⟨⟨ha, hnd⟩, _⟩ ↦ ⟨ha, hnd⟩,
    fun ⟨ha, hnd⟩ ↦ ⟨⟨ha, hnd⟩, fun a' ⟨ha', _⟩ ↦ hnd a' ha'⟩⟩

/-- Bridge to `Multiobjective.IsEfficient`: an element `a` belongs to `argparetoMin fs as` if and
only if `a` is Pareto efficient on `(as : Set A)` with respect to `fs`. -/
theorem mem_argparetoMin_iff_isEfficient {fs : A → ι → B} {as : Finset A} {a : A} :
    a ∈ argparetoMin fs as ↔ Multiobjective.IsEfficient (as : Set A) fs a := by
  rw [mem_argparetoMin_iff, Multiobjective.isEfficient_iff]
  simp only [Finset.mem_coe, paretoDom_iff_lt]

/-- Set coercion characterization of `argparetoMin fs as` as the set of Pareto efficient points on
`(as : Set A)` for `fs`. -/
theorem coe_argparetoMin_eq_setOf_isEfficient (fs : A → ι → B) (as : Finset A) :
    (argparetoMin fs as : Set A) = {a | Multiobjective.IsEfficient (as : Set A) fs a} := by
  ext a; exact mem_argparetoMin_iff_isEfficient

/-- Front specification of `paretoMin`: `paretoMin fs as` is the Pareto optimal subset of
`as.image fs` with respect to `paretoDom`. -/
theorem paretoMin_isParetoOptOf_image (fs : A → ι → B) (as : Finset A) :
    IsParetoOptOf paretoDom (paretoMin fs as) (as.image fs) :=
  paretoOpt_isParetoOptOf paretoDom (as.image fs)

/-- Soundness of `argparetoMin` relative to `paretoMin`: every `a ∈ as` in `argparetoMin fs as`
maps under `fs` into `paretoMin fs as`. -/
theorem mem_paretoMin_of_mem_argparetoMin (fs : A → ι → B) (as : Finset A) :
    ∀ a ∈ as, a ∈ argparetoMin fs as → fs a ∈ paretoMin fs as :=
  fun _ _ ha ↦ (Finset.mem_filter.mp ha).2

/-- Completeness of `argparetoMin` relative to `paretoMin`: every `a ∈ as` whose image `fs a` lies
in `paretoMin fs as` belongs to `argparetoMin fs as`. -/
theorem mem_argparetoMin_of_mem_paretoMin (fs : A → ι → B) (as : Finset A) :
    ∀ a ∈ as, fs a ∈ paretoMin fs as → a ∈ argparetoMin fs as :=
  fun _ ha hfs ↦ Finset.mem_filter.mpr ⟨ha, hfs⟩

/-- Uniqueness of `(paretoMin fs as, argparetoMin fs as)`: any front `ps` and control subset
`aps ⊆ as` satisfying `IsParetoOptOf paretoDom ps (as.image fs)` and the two-way image
correspondence on `as` must equal `(paretoMin fs as, argparetoMin fs as)`. -/
theorem eq_paretoMin_and_argparetoMin_of_spec (fs : A → ι → B) (as : Finset A)
    {ps : Finset (ι → B)} {aps : Finset A}
    (hps : IsParetoOptOf paretoDom ps (as.image fs)) (haps : aps ⊆ as)
    (h1 : ∀ a ∈ as, a ∈ aps → fs a ∈ ps) (h2 : ∀ a ∈ as, fs a ∈ ps → a ∈ aps) :
    ps = paretoMin fs as ∧ aps = argparetoMin fs as := by
  have hps_eq : ps = paretoMin fs as := isParetoOptOf_iff_eq_paretoOpt.mp hps
  refine ⟨hps_eq, ?_⟩
  ext a; rw [argparetoMin_def, Finset.mem_filter, ← hps_eq]
  exact ⟨fun ha ↦ ⟨haps ha, h1 a (haps ha) ha⟩, fun ⟨ha, hfs⟩ ↦ h2 a ha hfs⟩

/-- Identity objective specialization of `paretoMin`: on objective tuples directly,
`paretoMin id xs` reduces to `paretoOpt paretoDom xs`. -/
@[simp] theorem paretoMin_id (xs : Finset (ι → B)) :
    paretoMin (id : (ι → B) → ι → B) xs = paretoOpt paretoDom xs := by
  rw [paretoMin_def, Finset.image_id]

/-- Identity objective specialization of `argparetoMin`: on objective tuples directly,
`argparetoMin id xs` reduces to `paretoOpt paretoDom xs`. -/
@[simp] theorem argparetoMin_id (xs : Finset (ι → B)) :
    argparetoMin (id : (ι → B) → ι → B) xs = paretoOpt paretoDom xs := by ext x; simp

/-- List-based Pareto minimum front `listParetoOpt paretoDom (as.map fs)` of `fs : A → ι → B` over
`as : List A`. -/
def listParetoMin (fs : A → ι → B) (as : List A) : List (ι → B) :=
  listParetoOpt paretoDom (as.map fs)

theorem listParetoMin_def (fs : A → ι → B) (as : List A) :
    listParetoMin fs as = listParetoOpt paretoDom (as.map fs) := rfl

/-- List-based Pareto optimal control filter over `as : List A`. -/
def listArgparetoMin (fs : A → ι → B) (as : List A) : List A :=
  as.filter (fun a ↦ decide (fs a ∈ listParetoMin fs as))

theorem listArgparetoMin_def (fs : A → ι → B) (as : List A) :
    listArgparetoMin fs as = as.filter (fun a ↦ decide (fs a ∈ listParetoMin fs as)) := rfl

@[simp, grind =]
theorem mem_listParetoMin_iff {fs : A → ι → B} {as : List A} {x : ι → B} :
    x ∈ listParetoMin fs as ↔ (∃ a ∈ as, fs a = x) ∧ ∀ a' ∈ as, ¬ paretoDom (fs a') x := by
  rw [listParetoMin_def, mem_listParetoOpt_iff]; simp

@[simp, grind =]
theorem mem_listArgparetoMin_iff {fs : A → ι → B} {as : List A} {a : A} :
    a ∈ listArgparetoMin fs as ↔ a ∈ as ∧ ∀ a' ∈ as, ¬ paretoDom (fs a') (fs a) := by
  rw [listArgparetoMin_def, List.mem_filter, decide_eq_true_eq, mem_listParetoMin_iff]
  exact ⟨fun ⟨ha, _, hnd⟩ ↦ ⟨ha, hnd⟩, fun ⟨ha, hnd⟩ ↦ ⟨ha, ⟨a, ha, rfl⟩, hnd⟩⟩

/-- Front specification on lists: `listParetoMin fs as` is a Pareto optimal subset of
`as.map fs`. -/
theorem listParetoMin_isParetoOptOfList_map (fs : A → ι → B) (as : List A) :
    IsParetoOptOfList paretoDom (listParetoMin fs as) (as.map fs) :=
  listParetoOpt_isParetoOptOfList paretoDom (as.map fs)

/-- Soundness of `listArgparetoMin` relative to `listParetoMin`. -/
theorem mem_listParetoMin_of_mem_listArgparetoMin (fs : A → ι → B) (as : List A) :
    ∀ a ∈ as, a ∈ listArgparetoMin fs as → fs a ∈ listParetoMin fs as := by
  intro a _ ha; rw [listArgparetoMin_def, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2

/-- Completeness of `listArgparetoMin` relative to `listParetoMin`. -/
theorem mem_listArgparetoMin_of_mem_listParetoMin (fs : A → ι → B) (as : List A) :
    ∀ a ∈ as, fs a ∈ listParetoMin fs as → a ∈ listArgparetoMin fs as := by
  intro a ha hfs; rw [listArgparetoMin_def, List.mem_filter, decide_eq_true_eq]; exact ⟨ha, hfs⟩

/-- Extensional agreement between `(listParetoMin fs as).toFinset` and
`paretoMin fs as.toFinset`. -/
@[simp] theorem listParetoMin_toFinset [DecidableEq A] (fs : A → ι → B) (as : List A) :
    (listParetoMin fs as).toFinset = paretoMin fs as.toFinset := by ext x; simp

/-- Extensional agreement between `(listArgparetoMin fs as).toFinset` and
`argparetoMin fs as.toFinset`. -/
@[simp] theorem listArgparetoMin_toFinset [DecidableEq A] (fs : A → ι → B) (as : List A) :
    (listArgparetoMin fs as).toFinset = argparetoMin fs as.toFinset := by ext a; simp

end MultiObjectiveSolvers

/-! ### Multi-objective vs. single-objective optimization -/

section SingleVsMultiObjective

/-- One-dimensional coordinate wrapper mapping `b : B` to the single-component tuple
`fun _ : Fin 1 ↦ b`. -/
def coord1 {B : Type*} (b : B) : Fin 1 → B := fun _ ↦ b

theorem coord1_def {B : Type*} (b : B) : coord1 b = fun _ ↦ b := rfl

@[simp, grind =]
theorem coord1_apply {B : Type*} (b : B) (i : Fin 1) : coord1 b i = b := rfl

/-- Injectivity of `coord1`. -/
theorem coord1_injective {B : Type*} : Function.Injective (@coord1 B) :=
  fun _ _ h ↦ congr_fun h 0

@[simp] theorem coord1_inj {B : Type*} {b₁ b₂ : B} : coord1 b₁ = coord1 b₂ ↔ b₁ = b₂ :=
  coord1_injective.eq_iff

/-- Over a unique index type `[Unique ι]`, `paretoDom x y` collapses to `x default < y default`. -/
theorem paretoDom_iff_lt_unique {ι B : Type*} [Unique ι] [Preorder B] {x y : ι → B} :
    paretoDom x y ↔ x default < y default := by
  rw [paretoDom_iff]
  exact ⟨fun ⟨_, i, hi⟩ ↦ Subsingleton.elim i default ▸ hi,
    fun h ↦ ⟨fun i ↦ Subsingleton.elim i default ▸ h.le, default, h⟩⟩

/-- On `coord1` singletons, `paretoDom` reduces to strict inequality `<` on `B`. -/
theorem paretoDom_coord1_iff {B : Type*} [Preorder B] {b₁ b₂ : B} :
    paretoDom (coord1 b₁) (coord1 b₂) ↔ b₁ < b₂ := paretoDom_iff_lt_unique

/-- Over a unique criterion index `[Fintype ι] [Unique ι]`, `argparetoMin fs as` collapses to the
scalar minimizer set `argmin (fun a ↦ fs a default) as`. -/
theorem argparetoMin_unique {A ι B : Type*} [Fintype ι] [Unique ι] [LinearOrder B]
    (fs : A → ι → B) (as : Finset A) :
    argparetoMin fs as = argmin (fun a ↦ fs a default) as := by
  ext a; simp only [mem_argparetoMin_iff, paretoDom_iff_lt_unique, not_lt, mem_argmin_iff]

/-- Single-objective reduction of `argparetoMin`: composing `f : A → B` with `coord1` recovers
`argmin f as` for every finite set `as : Finset A`. -/
theorem argparetoMin_coord1 {A B : Type*} [LinearOrder B] (f : A → B) (as : Finset A) :
    argparetoMin (coord1 ∘ f) as = argmin f as := by
  ext a
  simp only [mem_argparetoMin_iff, Function.comp_apply, paretoDom_coord1_iff, not_lt,
    mem_argmin_iff]

/-- Single-objective reduction of `paretoMin`: on any nonempty finite set `as`, composing
`f : A → B` with `coord1` yields the singleton `{coord1 (finMin f as hne)}`. -/
theorem paretoMin_coord1 {A B : Type*} [LinearOrder B] (f : A → B) {as : Finset A}
    (hne : as.Nonempty) :
    paretoMin (coord1 ∘ f) as = {coord1 (finMin f as hne)} := by
  rw [← image_argparetoMin_eq_paretoMin, argparetoMin_coord1, ← Finset.image_image,
    image_argmin_eq_singleton f hne, Finset.image_singleton]

/-- Scalar integer test objective `(x, y) ↦ x + y * x` on `ℤ × ℤ`. -/
def testfun (p : ℤ × ℤ) : ℤ := p.1 + p.2 * p.1

theorem testfun_def (p : ℤ × ℤ) : testfun p = p.1 + p.2 * p.1 := rfl

/-- Single-objective `paretoMin` specialization on `testfun`. -/
theorem paretoMin_coord1_testfun {as : Finset (ℤ × ℤ)} (hne : as.Nonempty) :
    paretoMin (coord1 ∘ testfun) as = {coord1 (finMin testfun as hne)} :=
  paretoMin_coord1 testfun hne

/-- Single-objective `argparetoMin` specialization on `testfun`. -/
theorem argparetoMin_coord1_testfun (as : Finset (ℤ × ℤ)) :
    argparetoMin (coord1 ∘ testfun) as = argmin testfun as :=
  argparetoMin_coord1 testfun as

/-- For every coordinate index `i : ι` and nonempty finite set `as`, there exists a Pareto optimal
control `a ∈ argparetoMin fs as` attaining the scalar minimum `finMin (fun b ↦ fs b i) as hne`. -/
theorem exists_mem_argparetoMin_eq_finMin {A ι B : Type*} [Fintype ι] [LinearOrder B]
    (fs : A → ι → B) {as : Finset A} (hne : as.Nonempty) (i : ι) :
    ∃ a ∈ argparetoMin fs as, fs a i = finMin (fun b ↦ fs b i) as hne := by
  let f : A → B := fun b ↦ fs b i
  obtain ⟨aStar, haStar⟩ := argparetoMin_nonempty fs (argmin_nonempty f hne)
  rcases mem_argparetoMin_iff.mp haStar with ⟨haStar_min, haStar_nd⟩
  have haStar_as : aStar ∈ as := argmin_subset f as haStar_min
  refine ⟨aStar, mem_argparetoMin_iff.mpr ⟨haStar_as, fun b hb hdom ↦ ?_⟩,
    eq_finMin_of_mem_argmin f hne aStar haStar_as haStar_min⟩
  have hfb_le : f b ≤ f aStar := (paretoDom_iff.mp hdom).1 i
  exact haStar_nd b
    (mem_argmin_iff.mpr ⟨hb, fun c hc ↦ hfb_le.trans ((mem_argmin_iff.mp haStar_min).2 c hc)⟩)
    hdom

/-- Coordinate minimum inclusion: for every coordinate objective `fun a ↦ fs a i` and nonempty
finite set `as`, `finMin (fun a ↦ fs a i) as hne` belongs to the image of `argparetoMin fs as`
under `fun a ↦ fs a i`. -/
theorem finMin_mem_image_argparetoMin {A ι B : Type*} [Fintype ι] [LinearOrder B]
    (fs : A → ι → B) {as : Finset A} (hne : as.Nonempty) (i : ι) :
    finMin (fun a ↦ fs a i) as hne ∈ (argparetoMin fs as).image (fun a ↦ fs a i) := by
  obtain ⟨a, ha, hfa⟩ := exists_mem_argparetoMin_eq_finMin fs hne i
  exact Finset.mem_image.mpr ⟨a, ha, hfa⟩

/-- Equivalence between membership of `finMin (fun a ↦ fs a i) as hne` and singleton subset
inclusion in `(argparetoMin fs as).image (fun a ↦ fs a i)`. -/
theorem singleton_finMin_subset_image_argparetoMin_iff {A ι B : Type*} [Fintype ι] [LinearOrder B]
    (fs : A → ι → B) {as : Finset A} (hne : as.Nonempty) (i : ι) :
    finMin (fun a ↦ fs a i) as hne ∈ (argparetoMin fs as).image (fun a ↦ fs a i) ↔
      {finMin (fun a ↦ fs a i) as hne} ⊆ (argparetoMin fs as).image (fun a ↦ fs a i) :=
  Finset.singleton_subset_iff.symm

/-- Singleton inclusion `{finMin (fun a ↦ fs a i) as hne} ⊆ (argparetoMin fs as).image (fs · i)`. -/
theorem singleton_finMin_subset_image_argparetoMin {A ι B : Type*} [Fintype ι] [LinearOrder B]
    (fs : A → ι → B) {as : Finset A} (hne : as.Nonempty) (i : ι) :
    {finMin (fun a ↦ fs a i) as hne} ⊆ (argparetoMin fs as).image (fun a ↦ fs a i) :=
  (singleton_finMin_subset_image_argparetoMin_iff fs hne i).mp
    (finMin_mem_image_argparetoMin fs hne i)

/-- Equivalence between membership of `finMin (fun a ↦ fs a i) as hne` in
`(argparetoMin fs as).image (fun a ↦ fs a i)` and image inclusion of `argmin (fun a ↦ fs a i) as`.
-/
theorem finMin_mem_image_argparetoMin_iff_image_argmin_subset
    {A ι B : Type*} [Fintype ι] [LinearOrder B]
    (fs : A → ι → B) {as : Finset A} (hne : as.Nonempty) (i : ι) :
    finMin (fun a ↦ fs a i) as hne ∈ (argparetoMin fs as).image (fun a ↦ fs a i) ↔
      (argmin (fun a ↦ fs a i) as).image (fun a ↦ fs a i) ⊆
        (argparetoMin fs as).image (fun a ↦ fs a i) := by
  rw [singleton_finMin_subset_image_argparetoMin_iff, image_argmin_eq_singleton _ hne]

/-- For every finite set `as : Finset A` (including `∅`) and coordinate `i : ι`, the image of
`argmin (fun a ↦ fs a i) as` under `fun a ↦ fs a i` is contained in the image of
`argparetoMin fs as` under `fun a ↦ fs a i`. -/
theorem image_argmin_subset_image_argparetoMin {A ι B : Type*} [Fintype ι] [LinearOrder B]
    (fs : A → ι → B) (as : Finset A) (i : ι) :
    (argmin (fun a ↦ fs a i) as).image (fun a ↦ fs a i) ⊆
      (argparetoMin fs as).image (fun a ↦ fs a i) := by
  by_cases hne : as.Nonempty
  · exact (finMin_mem_image_argparetoMin_iff_image_argmin_subset fs hne i).mp
      (finMin_mem_image_argparetoMin fs hne i)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Candidate coordinate-minimizer inclusion property asserting that for every index `i : ι`, all
scalar minimizers of `fun a ↦ fs a i` over `as` belong to `argparetoMin fs as`. -/
def CandidateProp213 {A ι B : Type*} [Fintype ι] [LinearOrder B]
    (fs : A → ι → B) (as : Finset A) : Prop :=
  ∀ i : ι, argmin (fun a ↦ fs a i) as ⊆ argparetoMin fs as

theorem candidateProp213_def {A ι B : Type*} [Fintype ι] [LinearOrder B]
    (fs : A → ι → B) (as : Finset A) :
    CandidateProp213 fs as = ∀ i : ι, argmin (fun a ↦ fs a i) as ⊆ argparetoMin fs as := rfl

/-- Equivalence of `CandidateProp213 fs as` with the `coord1` formulation
`∀ i, argparetoMin (coord1 ∘ fun a ↦ fs a i) as ⊆ argparetoMin fs as`. -/
theorem candidateProp213_iff_coord1 {A ι B : Type*} [Fintype ι] [LinearOrder B]
    {fs : A → ι → B} {as : Finset A} :
    CandidateProp213 fs as ↔
      ∀ i : ι, argparetoMin (coord1 ∘ fun a ↦ fs a i) as ⊆ argparetoMin fs as := by
  simp only [candidateProp213_def, argparetoMin_coord1]

/-- Minimizing the constant zero single-objective function `coord1 ∘ const A 0` returns `as`. -/
theorem argparetoMin_coord1_const {A B : Type*} [LinearOrder B] [Zero B] (as : Finset A) :
    argparetoMin (coord1 ∘ Function.const A (0 : B)) as = as := by
  rw [argparetoMin_coord1]; exact argmin_const (0 : B) as

/-- Pairing a constant zero objective with the identity objective `x ↦ ![0, x]` reduces
`argparetoMin` to `argmin id as`. -/
theorem argparetoMin_zero_id {A : Type*} [LinearOrder A] [Zero A] (as : Finset A) :
    argparetoMin (fun x : A ↦ ![0, x]) as = argmin id as := by
  ext x
  simp only [mem_argparetoMin_iff, paretoDom_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    le_refl, lt_irrefl, false_or, true_and, mem_argmin_iff, id_eq]
  exact and_congr_right fun _ ↦ forall₂_congr fun y _ ↦
    ⟨fun h ↦ not_lt.mp fun hyx ↦ h ⟨hyx.le, hyx⟩, fun h ⟨_, hyx⟩ ↦ not_lt_of_ge h hyx⟩

/-- On any nonempty finite set `as : Finset A`, `argparetoMin (fun x ↦ ![0, x]) as` is the
singleton `{finMin id as hne}`. -/
theorem argparetoMin_zero_id_eq_singleton {A : Type*} [LinearOrder A] [Zero A]
    {as : Finset A} (hne : as.Nonempty) :
    argparetoMin (fun x : A ↦ ![0, x]) as = {finMin id as hne} := by
  rw [argparetoMin_zero_id]; ext x
  rw [mem_argmin_iff_eq_finMin id hne, Finset.mem_singleton, id_eq]
  refine ⟨And.right, ?_⟩
  rintro rfl; obtain ⟨a, ha, hfa⟩ := exists_mem_eq_finMin id hne; exact ⟨hfa ▸ ha, rfl⟩

/-- On any nonempty finite set `as : Finset A`, `argparetoMin (fun x ↦ ![0, x]) as` has
cardinality `1`. -/
theorem card_argparetoMin_zero_id {A : Type*} [LinearOrder A] [Zero A]
    {as : Finset A} (hne : as.Nonempty) :
    (argparetoMin (fun x : A ↦ ![0, x]) as).card = 1 := by
  rw [argparetoMin_zero_id_eq_singleton hne, Finset.card_singleton]

/-- Refutation of `CandidateProp213` for `x ↦ ![0, x]` on every finite set `as` with
`1 < as.card`. -/
theorem not_candidateProp213_zero_id {A : Type*} [LinearOrder A] [Zero A]
    {as : Finset A} (hcard : 1 < as.card) :
    ¬ CandidateProp213 (fun x : A ↦ ![0, x]) as := by
  intro h
  have hne : as.Nonempty := Finset.card_pos.mp (by omega)
  have h0 := h 0
  simp only [Matrix.cons_val_zero, argmin_const] at h0
  have hle := Finset.card_le_card h0
  rw [card_argparetoMin_zero_id hne] at hle; omega

/-- Three-objective integer test map `(x, y) ↦ ![0, x, y]` on `ℤ × ℤ`. -/
def testfun3 (p : ℤ × ℤ) : Fin 3 → ℤ := ![0, p.1, p.2]

theorem testfun3_def (p : ℤ × ℤ) : testfun3 p = ![0, p.1, p.2] := rfl

@[simp] theorem testfun3_zero (p : ℤ × ℤ) : testfun3 p 0 = 0 := rfl
@[simp] theorem testfun3_one (p : ℤ × ℤ) : testfun3 p 1 = p.1 := rfl
@[simp] theorem testfun3_two (p : ℤ × ℤ) : testfun3 p 2 = p.2 := rfl

/-- Coordinate minimum inclusion holds for `testfun3` on every nonempty finite set
`as : Finset (ℤ × ℤ)`. -/
theorem testfun3_finMin_mem_image_argparetoMin {as : Finset (ℤ × ℤ)} (hne : as.Nonempty)
    (i : Fin 3) :
    finMin (fun p ↦ testfun3 p i) as hne ∈
      (argparetoMin testfun3 as).image (fun p ↦ testfun3 p i) :=
  finMin_mem_image_argparetoMin testfun3 hne i

/-- Explicit two-point counterexample `{(0, 0), (0, 1)}` refuting `CandidateProp213` for `testfun3`:
`(0, 1)` minimizes the first coordinate `testfun3 · 0 = 0`, yet `testfun3 (0, 0) = ![0, 0, 0]`
strictly dominates `testfun3 (0, 1) = ![0, 0, 1]`. -/
theorem not_candidateProp213_testfun3_pair :
    ¬ CandidateProp213 testfun3 ({(0, 0), (0, 1)} : Finset (ℤ × ℤ)) := by
  intro h
  have hp := mem_argparetoMin_iff.mp
    (h 0 (by simp : ((0 : ℤ), (1 : ℤ)) ∈ argmin (fun p ↦ testfun3 p 0) {(0, 0), (0, 1)}))
  exact hp.2 (0, 0) (by simp) (by decide : paretoDom (testfun3 (0, 0)) (testfun3 (0, 1)))

/-- Falsification of universal `CandidateProp213` on `testfun3`. -/
theorem not_forall_candidateProp213_testfun3 :
    ¬ ∀ as : Finset (ℤ × ℤ), CandidateProp213 testfun3 as :=
  fun h ↦ not_candidateProp213_testfun3_pair (h {(0, 0), (0, 1)})

end SingleVsMultiObjective

/-! ### Continuous two-objective benchmark problem and safety partitioning -/

section BenchmarkMOO

/-- First benchmark objective `f₁(x, y) = 26/5 - cos x · cos y · exp(-((x - π)² + (y - π)²))` on
`ℝ × ℝ`. -/
noncomputable def benchmarkF1 (p : ℝ × ℝ) : ℝ :=
  (26 : ℝ) / 5 -
    Real.cos p.1 * Real.cos p.2 * Real.exp (-((p.1 - Real.pi) ^ 2 + (p.2 - Real.pi) ^ 2))

theorem benchmarkF1_def (p : ℝ × ℝ) :
    benchmarkF1 p =
      (26 : ℝ) / 5 -
        Real.cos p.1 * Real.cos p.2 * Real.exp (-((p.1 - Real.pi) ^ 2 + (p.2 - Real.pi) ^ 2)) := rfl

/-- Second benchmark objective `f₂(x, y) = ((x² + y - 11)² + (x + y² - 7)²) / 100` (scaled
Himmelblau function) on `ℝ × ℝ`. -/
noncomputable def benchmarkF2 (p : ℝ × ℝ) : ℝ :=
  ((p.1 ^ 2 + p.2 - 11) ^ 2 + (p.1 + p.2 ^ 2 - 7) ^ 2) / 100

theorem benchmarkF2_def (p : ℝ × ℝ) :
    benchmarkF2 p = ((p.1 ^ 2 + p.2 - 11) ^ 2 + (p.1 + p.2 ^ 2 - 7) ^ 2) / 100 := rfl

/-- Two-objective benchmark map `p ↦ ![benchmarkF1 p, benchmarkF2 p]` from `ℝ × ℝ` to
`Fin 2 → ℝ`. -/
noncomputable def benchmarkMO (p : ℝ × ℝ) : Fin 2 → ℝ := ![benchmarkF1 p, benchmarkF2 p]

theorem benchmarkMO_def (p : ℝ × ℝ) : benchmarkMO p = ![benchmarkF1 p, benchmarkF2 p] := rfl

@[simp] theorem benchmarkMO_zero (p : ℝ × ℝ) : benchmarkMO p 0 = benchmarkF1 p := rfl
@[simp] theorem benchmarkMO_one (p : ℝ × ℝ) : benchmarkMO p 1 = benchmarkF2 p := rfl

/-- Square control domain `[-5, 5] × [-5, 5] ⊆ ℝ × ℝ` for the benchmark MOO problem. -/
def benchmarkDomain : Set (ℝ × ℝ) := Set.Icc (-5) 5 ×ˢ Set.Icc (-5) 5

theorem benchmarkDomain_def : benchmarkDomain = Set.Icc (-5) 5 ×ˢ Set.Icc (-5) 5 := rfl

@[simp, grind =]
theorem mem_benchmarkDomain_iff {p : ℝ × ℝ} :
    p ∈ benchmarkDomain ↔ (-5 ≤ p.1 ∧ p.1 ≤ 5) ∧ (-5 ≤ p.2 ∧ p.2 ≤ 5) := by
  rw [benchmarkDomain_def, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]

/-- The point `(π, π)` lies inside the control domain `benchmarkDomain = [-5, 5] × [-5, 5]`. -/
theorem pi_pi_mem_benchmarkDomain : (Real.pi, Real.pi) ∈ benchmarkDomain := by
  rw [mem_benchmarkDomain_iff]
  have h1 := Real.pi_gt_three; have h2 := Real.pi_lt_four
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Exact value of `benchmarkF1` at `(π, π)`: `benchmarkF1 (π, π) = 21 / 5` (`= 4.2`). -/
theorem benchmarkF1_pi_pi : benchmarkF1 (Real.pi, Real.pi) = 21 / 5 := by
  rw [benchmarkF1_def]; norm_num [Real.cos_pi]

private theorem abs_cos_mul_cos_le_one (p : ℝ × ℝ) :
    |Real.cos p.1 * Real.cos p.2| ≤ 1 := by
  rw [abs_mul]
  nlinarith [Real.abs_cos_le_one p.1, Real.abs_cos_le_one p.2,
    abs_nonneg (Real.cos p.1), abs_nonneg (Real.cos p.2)]

private theorem cos_mul_cos_mul_exp_le (p : ℝ × ℝ) (t : ℝ) :
    Real.cos p.1 * Real.cos p.2 * Real.exp t ≤ Real.exp t := by
  have hexp : 0 ≤ Real.exp t := (Real.exp_pos t).le
  calc Real.cos p.1 * Real.cos p.2 * Real.exp t
    _ ≤ |Real.cos p.1 * Real.cos p.2| * Real.exp t :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hexp
    _ ≤ 1 * Real.exp t := mul_le_mul_of_nonneg_right (abs_cos_mul_cos_le_one p) hexp
    _ = Real.exp t := one_mul _

/-- Global lower bound on `benchmarkF1`: `21 / 5 ≤ benchmarkF1 p` for all `p ∈ ℝ × ℝ`. -/
theorem benchmarkF1_ge (p : ℝ × ℝ) : 21 / 5 ≤ benchmarkF1 p := by
  rw [benchmarkF1_def]
  let r : ℝ := (p.1 - Real.pi) ^ 2 + (p.2 - Real.pi) ^ 2
  have hr : 0 ≤ r := by positivity
  have hexp_le : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith [cos_mul_cos_mul_exp_le p (-r)]

/-- Unique global minimizer characterization of `benchmarkF1`: `benchmarkF1 p = 21 / 5` if and only
if `p = (π, π)`. -/
theorem benchmarkF1_eq_min_iff {p : ℝ × ℝ} :
    benchmarkF1 p = 21 / 5 ↔ p = (Real.pi, Real.pi) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ benchmarkF1_pi_pi⟩
  rw [benchmarkF1_def] at heq
  let r : ℝ := (p.1 - Real.pi) ^ 2 + (p.2 - Real.pi) ^ 2
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne)
    have hexp_lt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith [cos_mul_cos_mul_exp_le p (-r)]
  have hsq1 : (p.1 - Real.pi) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (p.2 - Real.pi)]) (sq_nonneg _)
  have hsq2 : (p.2 - Real.pi) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (p.1 - Real.pi)]) (sq_nonneg _)
  exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq1))
    (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq2))

/-- Strict global minimum of `benchmarkF1` at `(π, π)`: `21 / 5 < benchmarkF1 p` whenever
`p ≠ (π, π)`. -/
theorem benchmarkF1_gt_of_ne {p : ℝ × ℝ} (hne : p ≠ (Real.pi, Real.pi)) :
    21 / 5 < benchmarkF1 p :=
  lt_of_le_of_ne (benchmarkF1_ge p) fun h ↦ hne (benchmarkF1_eq_min_iff.mp h.symm)

/-- `(π, π)` minimizes `benchmarkF1` globally on `Set.univ`. -/
theorem isMinOn_benchmarkF1_univ : IsMinOn benchmarkF1 Set.univ (Real.pi, Real.pi) :=
  fun p _ ↦ benchmarkF1_pi_pi.le.trans (benchmarkF1_ge p)

/-- `(π, π)` minimizes `benchmarkF1` on `benchmarkDomain`. -/
theorem isMinOn_benchmarkF1_benchmarkDomain :
    IsMinOn benchmarkF1 benchmarkDomain (Real.pi, Real.pi) :=
  isMinOn_benchmarkF1_univ.of_subset (Set.subset_univ _)

/-- The point `(3, 2)` lies inside `benchmarkDomain = [-5, 5] × [-5, 5]`. -/
theorem three_two_mem_benchmarkDomain : ((3 : ℝ), (2 : ℝ)) ∈ benchmarkDomain := by
  rw [mem_benchmarkDomain_iff]; norm_num

/-- Nonnegativity of `benchmarkF2` across all of `ℝ × ℝ`. -/
theorem benchmarkF2_nonneg (p : ℝ × ℝ) : 0 ≤ benchmarkF2 p := by rw [benchmarkF2_def]; positivity

/-- Exact zero of `benchmarkF2` at `(3, 2)`. -/
theorem benchmarkF2_three_two : benchmarkF2 (3, 2) = 0 := by rw [benchmarkF2_def]; norm_num

/-- Zero-locus characterization of `benchmarkF2`. -/
theorem benchmarkF2_eq_zero_iff {p : ℝ × ℝ} :
    benchmarkF2 p = 0 ↔ p.1 ^ 2 + p.2 - 11 = 0 ∧ p.1 + p.2 ^ 2 - 7 = 0 := by
  rw [benchmarkF2_def]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; norm_num⟩
  have hsq1 : (p.1 ^ 2 + p.2 - 11) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (p.1 + p.2 ^ 2 - 7)]) (sq_nonneg _)
  have hsq2 : (p.1 + p.2 ^ 2 - 7) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (p.1 ^ 2 + p.2 - 11)]) (sq_nonneg _)
  exact ⟨sq_eq_zero_iff.mp hsq1, sq_eq_zero_iff.mp hsq2⟩

/-- `(3, 2)` minimizes `benchmarkF2` globally on `Set.univ`. -/
theorem isMinOn_benchmarkF2_univ : IsMinOn benchmarkF2 Set.univ (3, 2) :=
  fun p _ ↦ benchmarkF2_three_two.le.trans (benchmarkF2_nonneg p)

/-- `(3, 2)` minimizes `benchmarkF2` on `benchmarkDomain`. -/
theorem isMinOn_benchmarkF2_benchmarkDomain :
    IsMinOn benchmarkF2 benchmarkDomain (3, 2) :=
  isMinOn_benchmarkF2_univ.of_subset (Set.subset_univ _)

/-- Unique zero of `benchmarkF2` in the closed first quadrant `0 ≤ p.1`, `0 ≤ p.2`. -/
theorem benchmarkF2_eq_zero_first_quadrant_iff {p : ℝ × ℝ} (hx : 0 ≤ p.1) (hy : 0 ≤ p.2) :
    benchmarkF2 p = 0 ↔ p = (3, 2) := by
  refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ benchmarkF2_three_two⟩
  rcases benchmarkF2_eq_zero_iff.mp hz with ⟨h1, h2⟩
  have hy_eq : p.2 = 11 - p.1 ^ 2 := by linarith
  have hpoly : (p.1 - 3) * (p.1 ^ 3 + 3 * p.1 ^ 2 - 13 * p.1 - 38) = 0 := by
    have hsub : p.1 + (11 - p.1 ^ 2) ^ 2 - 7 = 0 := by rw [← hy_eq]; exact h2
    linarith [show (p.1 - 3) * (p.1 ^ 3 + 3 * p.1 ^ 2 - 13 * p.1 - 38) =
      p.1 + (11 - p.1 ^ 2) ^ 2 - 7 by ring]
  rcases mul_eq_zero.mp hpoly with hx3 | hcub
  · exact Prod.ext (by linarith) (by rw [hy_eq, show p.1 = 3 by linarith]; norm_num)
  · exfalso; nlinarith [mul_nonneg hx (hy_eq ▸ hy)]

private def himmelblauPoly (x : ℝ) : ℝ := x + (11 - x ^ 2) ^ 2 - 7

private theorem continuous_himmelblauPoly : Continuous himmelblauPoly := by
  unfold himmelblauPoly; fun_prop

private theorem benchmarkF2_parabola (x : ℝ) :
    benchmarkF2 (x, 11 - x ^ 2) = (himmelblauPoly x) ^ 2 / 100 := by
  rw [benchmarkF2_def, himmelblauPoly]; ring

/-- Quadrant I zero of `benchmarkF2` inside `benchmarkDomain` (`(3, 2)`). -/
theorem exists_zero_benchmarkF2_quadrant1 :
    ∃ p ∈ benchmarkDomain, 0 < p.1 ∧ 0 < p.2 ∧ benchmarkF2 p = 0 :=
  ⟨(3, 2), three_two_mem_benchmarkDomain, by norm_num, by norm_num, benchmarkF2_three_two⟩

/-- Quadrant II zero of `benchmarkF2` inside `benchmarkDomain` with `x ∈ [-281/100, -280/100]` and
`y = 11 - x² > 0`. -/
theorem exists_zero_benchmarkF2_quadrant2 :
    ∃ p ∈ benchmarkDomain, p.1 < 0 ∧ 0 < p.2 ∧
      p.1 ∈ Set.Icc (-281 / 100) (-280 / 100) ∧ benchmarkF2 p = 0 := by
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (by norm_num : (-281 / 100 : ℝ) ≤ -280 / 100)
    continuous_himmelblauPoly.continuousOn
    (by rw [Set.mem_Icc, himmelblauPoly, himmelblauPoly]; norm_num : (0 : ℝ) ∈ Set.Icc _ _)
  rw [Set.mem_Icc] at hx
  refine ⟨(x, 11 - x ^ 2), ?_, by linarith, by nlinarith, hx, ?_⟩
  · rw [mem_benchmarkDomain_iff]; exact ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · rw [benchmarkF2_parabola, hx0]; norm_num

/-- Quadrant III zero of `benchmarkF2` inside `benchmarkDomain` with `x ∈ [-378/100, -377/100]` and
`y = 11 - x² < 0`. -/
theorem exists_zero_benchmarkF2_quadrant3 :
    ∃ p ∈ benchmarkDomain, p.1 < 0 ∧ p.2 < 0 ∧
      p.1 ∈ Set.Icc (-378 / 100) (-377 / 100) ∧ benchmarkF2 p = 0 := by
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' (by norm_num : (-378 / 100 : ℝ) ≤ -377 / 100)
    continuous_himmelblauPoly.continuousOn
    (by rw [Set.mem_Icc, himmelblauPoly, himmelblauPoly]; norm_num : (0 : ℝ) ∈ Set.Icc _ _)
  rw [Set.mem_Icc] at hx
  refine ⟨(x, 11 - x ^ 2), ?_, by linarith, by nlinarith, hx, ?_⟩
  · rw [mem_benchmarkDomain_iff]; exact ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · rw [benchmarkF2_parabola, hx0]; norm_num

/-- Quadrant IV zero of `benchmarkF2` inside `benchmarkDomain` with `x ∈ [358/100, 359/100]` and
`y = 11 - x² < 0`. -/
theorem exists_zero_benchmarkF2_quadrant4 :
    ∃ p ∈ benchmarkDomain, 0 < p.1 ∧ p.2 < 0 ∧
      p.1 ∈ Set.Icc (358 / 100) (359 / 100) ∧ benchmarkF2 p = 0 := by
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (by norm_num : (358 / 100 : ℝ) ≤ 359 / 100)
    continuous_himmelblauPoly.continuousOn
    (by rw [Set.mem_Icc, himmelblauPoly, himmelblauPoly]; norm_num : (0 : ℝ) ∈ Set.Icc _ _)
  rw [Set.mem_Icc] at hx
  refine ⟨(x, 11 - x ^ 2), ?_, by linarith, by nlinarith, hx, ?_⟩
  · rw [mem_benchmarkDomain_iff]; exact ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · rw [benchmarkF2_parabola, hx0]; norm_num

/-- `benchmarkF2` attains its minimum value `0` inside `benchmarkDomain` in all four open
quadrants. -/
theorem benchmarkF2_has_zero_in_all_four_quadrants :
    (∃ p ∈ benchmarkDomain, 0 < p.1 ∧ 0 < p.2 ∧ benchmarkF2 p = 0) ∧
    (∃ p ∈ benchmarkDomain, p.1 < 0 ∧ 0 < p.2 ∧ benchmarkF2 p = 0) ∧
    (∃ p ∈ benchmarkDomain, p.1 < 0 ∧ p.2 < 0 ∧ benchmarkF2 p = 0) ∧
    (∃ p ∈ benchmarkDomain, 0 < p.1 ∧ p.2 < 0 ∧ benchmarkF2 p = 0) := by
  obtain ⟨p2, hp2_dom, hp2_x, hp2_y, _, hp2_z⟩ := exists_zero_benchmarkF2_quadrant2
  obtain ⟨p3, hp3_dom, hp3_x, hp3_y, _, hp3_z⟩ := exists_zero_benchmarkF2_quadrant3
  obtain ⟨p4, hp4_dom, hp4_x, hp4_y, _, hp4_z⟩ := exists_zero_benchmarkF2_quadrant4
  exact ⟨exists_zero_benchmarkF2_quadrant1, ⟨p2, hp2_dom, hp2_x, hp2_y, hp2_z⟩,
    ⟨p3, hp3_dom, hp3_x, hp3_y, hp3_z⟩, ⟨p4, hp4_dom, hp4_x, hp4_y, hp4_z⟩⟩

/-- Global Pareto efficiency of `(π, π)` on `Set.univ` for `benchmarkMO`. -/
theorem isEfficient_benchmarkMO_univ_pi_pi :
    Multiobjective.IsEfficient Set.univ benchmarkMO (Real.pi, Real.pi) := by
  rw [Multiobjective.isEfficient_iff_forall_lt]
  refine ⟨Set.mem_univ _, fun p _ hle ↦ ?_⟩
  have h0 := hle 0; simp only [benchmarkMO_zero, benchmarkF1_pi_pi] at h0
  rcases benchmarkF1_eq_min_iff.mp (le_antisymm h0 (benchmarkF1_ge p)) with rfl
  exact fun _ ↦ lt_irrefl _

/-- Pareto efficiency of `(π, π)` on `benchmarkDomain` for `benchmarkMO`. -/
theorem isEfficient_benchmarkMO_pi_pi :
    Multiobjective.IsEfficient benchmarkDomain benchmarkMO (Real.pi, Real.pi) :=
  isEfficient_benchmarkMO_univ_pi_pi.of_subset (Set.subset_univ _) pi_pi_mem_benchmarkDomain

private theorem benchmarkF1_bump_three_two_gt :
    (1 : ℝ) / 50 <
      Real.cos 3 * Real.cos 2 * Real.exp (-((3 - Real.pi) ^ 2 + (2 - Real.pi) ^ 2)) := by
  have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hcos3 : Real.cos 3 < -4 / 5 := by
    have habs := Real.abs_cos_sub_cos_le 3 Real.pi
    rw [Real.cos_pi, abs_le] at habs
    have hdiff : |3 - Real.pi| < 3 / 20 := by rw [abs_lt]; constructor <;> linarith
    linarith [habs.2]
  have hcos2 : Real.cos 2 < -2 / 5 := by
    have h2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
    have habs := Real.abs_cos_sub_cos_le 2 (2 * Real.pi / 3)
    rw [h2pi3, abs_le] at habs
    have hdiff : |2 - 2 * Real.pi / 3| < 1 / 10 := by rw [abs_lt]; constructor <;> linarith
    linarith [habs.2]
  have hcos_prod : 8 / 25 < Real.cos 3 * Real.cos 2 := by nlinarith
  have hr_lt : (3 - Real.pi) ^ 2 + (2 - Real.pi) ^ 2 < 2 := by nlinarith
  have hexp_gt : Real.exp (-2) < Real.exp (-((3 - Real.pi) ^ 2 + (2 - Real.pi) ^ 2)) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
  have hexp_one : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    rw [show (-1 : ℝ) = -1 / 2 + -1 / 2 by norm_num, Real.exp_add]; nlinarith
  have hexp_two : (1 / 16 : ℝ) ≤ Real.exp (-2) := by
    rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]; nlinarith
  nlinarith [Real.exp_pos (-((3 - Real.pi) ^ 2 + (2 - Real.pi) ^ 2))]

/-- At `(3, 2)`, both `cos 3` and `cos 2` are negative, so `benchmarkF1 (3, 2) < 26 / 5`. -/
theorem benchmarkF1_three_two_lt : benchmarkF1 (3, 2) < 26 / 5 := by
  rw [benchmarkF1_def]; linarith [benchmarkF1_bump_three_two_gt]

/-- Among all zeros of `benchmarkF2`, `(3, 2)` achieves the strictly smallest value of
`benchmarkF1`. -/
theorem benchmarkF1_three_two_lt_of_benchmarkF2_eq_zero {p : ℝ × ℝ}
    (hz : benchmarkF2 p = 0) (hne : p ≠ (3, 2)) :
    benchmarkF1 (3, 2) < benchmarkF1 p := by
  have hnot_q1 : ¬ (0 ≤ p.1 ∧ 0 ≤ p.2) :=
    fun ⟨hx, hy⟩ ↦ hne ((benchmarkF2_eq_zero_first_quadrant_iff hx hy).mp hz)
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  let r : ℝ := (p.1 - Real.pi) ^ 2 + (p.2 - Real.pi) ^ 2
  have hr_gt9 : 9 < r := by
    by_cases hx : 0 ≤ p.1
    · have hy : p.2 < 0 := lt_of_not_ge fun hy ↦ hnot_q1 ⟨hx, hy⟩
      nlinarith [sq_nonneg (p.1 - Real.pi), show 3 < Real.pi - p.2 by linarith]
    · have hx' : p.1 < 0 := lt_of_not_ge hx
      nlinarith [sq_nonneg (p.2 - Real.pi), show 3 < Real.pi - p.1 by linarith]
  have hexp3 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
  have hexp9 : (64 : ℝ) ≤ Real.exp 9 := by
    rw [show (9 : ℝ) = 3 + 3 + 3 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith [(Real.exp_pos 3).le]
  have hexp_neg9 : Real.exp (-9) ≤ 1 / 64 := by
    have hmul : Real.exp (-9) * Real.exp 9 = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-9)]
  have hexp_r : Real.exp (-r) < Real.exp (-9) := Real.exp_lt_exp.mpr (by linarith)
  rw [benchmarkF1_def, benchmarkF1_def]
  linarith [cos_mul_cos_mul_exp_le p (-r), benchmarkF1_bump_three_two_gt]

/-- `(3, 2)` strictly Pareto-dominates every other zero of `benchmarkF2` on `ℝ × ℝ`. -/
theorem paretoDom_benchmarkMO_three_two_of_benchmarkF2_eq_zero {p : ℝ × ℝ}
    (hz : benchmarkF2 p = 0) (hne : p ≠ (3, 2)) :
    paretoDom (benchmarkMO (3, 2)) (benchmarkMO p) := by
  rw [paretoDom_fin_two]
  simp only [benchmarkMO_zero, benchmarkMO_one, benchmarkF2_three_two, hz]
  have hlt := benchmarkF1_three_two_lt_of_benchmarkF2_eq_zero hz hne
  exact ⟨hlt.le, le_rfl, Or.inl hlt⟩

/-- Weak Pareto efficiency of `(3, 2)` on `benchmarkDomain` for `benchmarkMO`. -/
theorem isWeaklyEfficient_benchmarkMO_three_two :
    Multiobjective.IsWeaklyEfficient benchmarkDomain benchmarkMO (3, 2) :=
  Multiobjective.isWeaklyEfficient_of_isMinOn_coord 1
    three_two_mem_benchmarkDomain isMinOn_benchmarkF2_benchmarkDomain

/-- Global Pareto efficiency of `(3, 2)` on `Set.univ` for `benchmarkMO`. -/
theorem isEfficient_benchmarkMO_univ_three_two :
    Multiobjective.IsEfficient Set.univ benchmarkMO (3, 2) := by
  rw [Multiobjective.isEfficient_iff_forall_lt]
  refine ⟨Set.mem_univ _, fun p _ hle ↦ ?_⟩
  have h1 := hle 1; simp only [benchmarkMO_one, benchmarkF2_three_two] at h1
  have hf2 : benchmarkF2 p = 0 := le_antisymm h1 (benchmarkF2_nonneg p)
  by_cases heq : p = (3, 2)
  · subst heq; exact fun _ ↦ lt_irrefl _
  · exfalso; have h0 := hle 0; simp only [benchmarkMO_zero] at h0
    exact not_lt_of_ge h0 (benchmarkF1_three_two_lt_of_benchmarkF2_eq_zero hf2 heq)

/-- Full Pareto efficiency of `(3, 2)` on `benchmarkDomain` for `benchmarkMO`. -/
theorem isEfficient_benchmarkMO_three_two :
    Multiobjective.IsEfficient benchmarkDomain benchmarkMO (3, 2) :=
  isEfficient_benchmarkMO_univ_three_two.of_subset (Set.subset_univ _) three_two_mem_benchmarkDomain

/-- Operational safety predicate on `Fin 2 → ℝ`: an outcome `x` is safe if `x 1 ≤ 3 / 20`
(`x₂ ≤ 0.15`). -/
def IsSafeOutcome (x : Fin 2 → ℝ) : Prop := x 1 ≤ 3 / 20

theorem isSafeOutcome_def (x : Fin 2 → ℝ) : IsSafeOutcome x = (x 1 ≤ 3 / 20) := rfl

@[simp, grind =]
theorem isSafeOutcome_iff {x : Fin 2 → ℝ} : IsSafeOutcome x ↔ x 1 ≤ 3 / 20 := Iff.rfl

/-- Control safety predicate induced by pulling back `IsSafeOutcome` along `fs : Y → Fin 2 → ℝ`. -/
def IsSafeControl {Y : Type*} (fs : Y → Fin 2 → ℝ) (y : Y) : Prop := IsSafeOutcome (fs y)

theorem isSafeControl_def {Y : Type*} (fs : Y → Fin 2 → ℝ) (y : Y) :
    IsSafeControl fs y = IsSafeOutcome (fs y) := rfl

@[simp, grind =]
theorem isSafeControl_iff {Y : Type*} {fs : Y → Fin 2 → ℝ} {y : Y} :
    IsSafeControl fs y ↔ fs y 1 ≤ 3 / 20 := Iff.rfl

/-- The Pareto-optimal control `(3, 2)` is safe for `benchmarkMO`
(`benchmarkF2 (3, 2) = 0 ≤ 3 / 20`). -/
theorem isSafeControl_benchmarkMO_three_two : IsSafeControl benchmarkMO (3, 2) := by
  rw [isSafeControl_iff, benchmarkMO_one, benchmarkF2_three_two]; norm_num

/-- At `(π, π)`, `benchmarkF2 (π, π)` strictly exceeds the safety threshold `3 / 20`. -/
theorem benchmarkF2_pi_pi_gt_safety_threshold :
    (3 : ℝ) / 20 < benchmarkF2 (Real.pi, Real.pi) := by
  rw [benchmarkF2_def]; nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi ^ 2 + Real.pi - 11)]

/-- The Pareto-optimal control `(π, π)` is unsafe for `benchmarkMO`. -/
theorem not_isSafeControl_benchmarkMO_pi_pi : ¬ IsSafeControl benchmarkMO (Real.pi, Real.pi) := by
  rw [isSafeControl_iff, benchmarkMO_one, not_le]; exact benchmarkF2_pi_pi_gt_safety_threshold

/-- `benchmarkDomain` contains both safe Pareto-optimal controls (`(3, 2)`) and unsafe
Pareto-optimal controls (`(π, π)`) for `benchmarkMO`. -/
theorem exists_safe_and_unsafe_efficient_benchmarkMO :
    (∃ p, Multiobjective.IsEfficient benchmarkDomain benchmarkMO p ∧
      IsSafeControl benchmarkMO p) ∧
    (∃ q, Multiobjective.IsEfficient benchmarkDomain benchmarkMO q ∧
      ¬ IsSafeControl benchmarkMO q) :=
  ⟨⟨(3, 2), isEfficient_benchmarkMO_three_two, isSafeControl_benchmarkMO_three_two⟩,
   ⟨(Real.pi, Real.pi), isEfficient_benchmarkMO_pi_pi, not_isSafeControl_benchmarkMO_pi_pi⟩⟩

end BenchmarkMOO

/-! ### Evolutionary Pareto-partition invariant and incremental step -/

section EvolutionaryParetoPartition

variable {A ι B : Type*} [DecidableEq A] [Fintype ι] [LinearOrder B]

/-- Evolutionary partitioning invariant: `pys` and `npys` are disjoint finite sets of controls such
that `pys = argparetoMin fs (npys ∪ pys)`. -/
def IsParetoPartition (fs : A → ι → B) (pys npys : Finset A) : Prop :=
  Disjoint pys npys ∧ pys = argparetoMin fs (npys ∪ pys)

theorem isParetoPartition_def (fs : A → ι → B) (pys npys : Finset A) :
    IsParetoPartition fs pys npys =
      (Disjoint pys npys ∧ pys = argparetoMin fs (npys ∪ pys)) := rfl

@[simp, grind =]
theorem isParetoPartition_iff {fs : A → ι → B} {pys npys : Finset A} :
    IsParetoPartition fs pys npys ↔
      Disjoint pys npys ∧ pys = argparetoMin fs (npys ∪ pys) := Iff.rfl

/-- Empty seed initialization: `(∅, ∅)` satisfies `IsParetoPartition fs ∅ ∅`. -/
theorem isParetoPartition_empty (fs : A → ι → B) : IsParetoPartition fs ∅ ∅ := by
  simp [isParetoPartition_iff]

/-- Set-difference reconstruction of any finite sample `ys` from `argparetoMin fs ys` and
`ys \ argparetoMin fs ys`. -/
theorem sdiff_union_argparetoMin (fs : A → ι → B) (ys : Finset A) :
    (ys \ argparetoMin fs ys) ∪ argparetoMin fs ys = ys :=
  Finset.sdiff_union_of_subset (argparetoMin_subset fs ys)

/-- Seed initialization from any finite sample `ys`: partitioning `ys` into
`pys = argparetoMin fs ys` and `npys = ys \ pys` satisfies `IsParetoPartition fs pys npys`. -/
theorem isParetoPartition_seed (fs : A → ι → B) (ys : Finset A) :
    IsParetoPartition fs (argparetoMin fs ys) (ys \ argparetoMin fs ys) :=
  ⟨Finset.disjoint_sdiff, by rw [sdiff_union_argparetoMin]⟩

/-- Under `IsParetoPartition fs pys npys`, every non-Pareto control `z ∈ npys` is strictly
dominated under `fs` by some Pareto-optimal control `p ∈ pys`. -/
theorem exists_mem_pys_paretoDom_of_mem_npys {fs : A → ι → B} {pys npys : Finset A}
    (h : IsParetoPartition fs pys npys) {z : A} (hz : z ∈ npys) :
    ∃ p ∈ pys, paretoDom (fs p) (fs z) := by
  rcases h with ⟨hdisj, hpys⟩
  have hz_not_pys : z ∉ pys := Finset.disjoint_right.mp hdisj hz
  have hz_union : z ∈ npys ∪ pys := Finset.mem_union_left _ hz
  have hfs_not_min : fs z ∉ paretoMin fs (npys ∪ pys) := fun hmem ↦ hz_not_pys
    (hpys.symm ▸ mem_argparetoMin_of_mem_paretoMin fs (npys ∪ pys) z hz_union hmem)
  obtain ⟨x, hx_min, hxz⟩ := paretoOpt_dominates_compl paretoDom ((npys ∪ pys).image fs) (fs z)
    (Finset.mem_image_of_mem fs hz_union) hfs_not_min
  have hx_pys : x ∈ pys.image fs := by
    rw [hpys, image_argparetoMin_eq_paretoMin, paretoMin_def]; exact hx_min
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx_pys
  exact ⟨p, hp, hxz⟩

/-- Incremental evolutionary partition update adding a candidate control `y : A` by comparing `fs y`
solely against the current Pareto-optimal control set `pys` (without re-evaluating `npys`). -/
def stepParetoPartition (fs : A → ι → B) (pys npys : Finset A) (y : A) :
    Finset A × Finset A :=
  if y ∈ pys then (pys, npys)
  else if ∃ p ∈ pys, paretoDom (fs p) (fs y) then (pys, insert y npys)
  else
    let killed := pys.filter (fun p ↦ paretoDom (fs y) (fs p))
    (insert y (pys \ killed), npys ∪ killed)

theorem stepParetoPartition_def (fs : A → ι → B) (pys npys : Finset A) (y : A) :
    stepParetoPartition fs pys npys y =
      if y ∈ pys then (pys, npys)
      else if ∃ p ∈ pys, paretoDom (fs p) (fs y) then (pys, insert y npys)
      else
        let killed := pys.filter (fun p ↦ paretoDom (fs y) (fs p))
        (insert y (pys \ killed), npys ∪ killed) := rfl

/-- Union accounting for `stepParetoPartition`: the union of the updated partition equals
`insert y (pys ∪ npys)`. -/
theorem stepParetoPartition_union (fs : A → ι → B) (pys npys : Finset A) (y : A) :
    (stepParetoPartition fs pys npys y).1 ∪ (stepParetoPartition fs pys npys y).2 =
      insert y (pys ∪ npys) := by
  rw [stepParetoPartition_def]; split_ifs with hy hdom
  · symm; exact Finset.insert_eq_of_mem (Finset.mem_union_left _ hy)
  · ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  · ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_filter]
    tauto

/-- Reversed union accounting for `stepParetoPartition`: the union `(npys' ∪ pys')` equals
`insert y (npys ∪ pys)`. -/
theorem stepParetoPartition_union_rev (fs : A → ι → B) (pys npys : Finset A) (y : A) :
    (stepParetoPartition fs pys npys y).2 ∪ (stepParetoPartition fs pys npys y).1 =
      insert y (npys ∪ pys) := by
  rw [Finset.union_comm, stepParetoPartition_union, Finset.union_comm]

/-- Invariant preservation of `stepParetoPartition`: if `(pys, npys)` satisfies
`IsParetoPartition fs pys npys`, then `stepParetoPartition fs pys npys y` preserves
`IsParetoPartition`. -/
theorem stepParetoPartition_preserves {fs : A → ι → B} {pys npys : Finset A} (y : A)
    (h : IsParetoPartition fs pys npys) :
    IsParetoPartition fs
      (stepParetoPartition fs pys npys y).1 (stepParetoPartition fs pys npys y).2 := by
  have hdom_npys : ∀ z ∈ npys, ∃ p ∈ pys, paretoDom (fs p) (fs z) :=
    fun _ hz ↦ exists_mem_pys_paretoDom_of_mem_npys h hz
  rcases h with ⟨hdisj, hpys⟩
  rw [stepParetoPartition_def]; split_ifs with hy hdom
  · exact ⟨hdisj, hpys⟩
  · refine ⟨Finset.disjoint_insert_right.mpr ⟨hy, hdisj⟩, ?_⟩
    obtain ⟨p₀, hp₀, hp₀y⟩ := hdom
    have hp₀_S : p₀ ∈ npys ∪ pys := Finset.mem_union_right _ hp₀
    rw [Finset.insert_union]; ext z; rw [mem_argparetoMin_iff]
    refine ⟨fun hz ↦ ?_, fun ⟨hz_mem, hnd⟩ ↦ ?_⟩
    · rcases mem_argparetoMin_iff.mp (hpys ▸ hz) with ⟨hz_S, hz_nd⟩
      refine ⟨Finset.mem_insert_of_mem hz_S, fun w hw ↦ ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hw_S
      · exact fun hyz ↦ hz_nd p₀ hp₀_S (paretoDom_trans hp₀y hyz)
      · exact hz_nd w hw_S
    · rcases Finset.mem_insert.mp hz_mem with rfl | hz_S
      · exact (hnd p₀ (Finset.mem_insert_of_mem hp₀_S) hp₀y).elim
      · rw [hpys, mem_argparetoMin_iff]
        exact ⟨hz_S, fun w hw ↦ hnd w (Finset.mem_insert_of_mem hw)⟩
  · push Not at hdom
    let killed := pys.filter (fun p ↦ paretoDom (fs y) (fs p))
    have hy_not_npys : y ∉ npys := fun hyn ↦
      let ⟨p, hp, hpy⟩ := hdom_npys y hyn; hdom p hp hpy
    have hdisj_new : Disjoint (insert y (pys \ killed)) (npys ∪ killed) := by
      rw [Finset.disjoint_insert_left, Finset.mem_union, not_or]
      exact ⟨⟨hy_not_npys, fun hk ↦ hy (Finset.filter_subset _ pys hk)⟩,
        Finset.disjoint_union_right.mpr ⟨hdisj.mono_left Finset.sdiff_subset,
          Finset.sdiff_disjoint⟩⟩
    refine ⟨hdisj_new, ?_⟩
    have hunion_eq : (npys ∪ killed) ∪ insert y (pys \ killed) = insert y (npys ∪ pys) := by
      ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_filter,
        killed]; tauto
    rw [hunion_eq]
    have hnd_y : ∀ w ∈ npys ∪ pys, ¬ paretoDom (fs w) (fs y) := by
      intro w hw hwy; rcases Finset.mem_union.mp hw with hwn | hwp
      · obtain ⟨p, hp, hpw⟩ := hdom_npys w hwn
        exact hdom p hp (paretoDom_trans hpw hwy)
      · exact hdom w hwp hwy
    ext z; rw [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_filter, mem_argparetoMin_iff]
    by_cases hzy : z = y
    · subst hzy; simp only [true_or, Finset.mem_insert_self, true_and, true_iff]
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw_S
      · exact paretoDom_irrefl _
      · exact hnd_y w hw_S
    · simp only [hzy, false_or, Finset.mem_insert]
      refine ⟨fun ⟨hzp, hnk⟩ ↦ ?_, fun ⟨hz_S, hnd⟩ ↦ ?_⟩
      · rcases mem_argparetoMin_iff.mp (hpys ▸ hzp) with ⟨hz_S, hz_nd⟩
        refine ⟨hz_S, fun w hw ↦ ?_⟩
        rcases hw with rfl | hw_S
        · exact fun hyz ↦ hnk ⟨hzp, hyz⟩
        · exact hz_nd w hw_S
      · have hzp : z ∈ pys := hpys.symm ▸
          mem_argparetoMin_iff.mpr ⟨hz_S, fun w hw ↦ hnd w (Or.inr hw)⟩
        exact ⟨hzp, fun ⟨_, hyz⟩ ↦ hnd y (Or.inl rfl) hyz⟩

/-- Iterated evolutionary partition loop folding `stepParetoPartition` over a stream of sampled
controls `ys : List A`. -/
def evolveParetoPartition (fs : A → ι → B) (pys npys : Finset A) (ys : List A) :
    Finset A × Finset A :=
  ys.foldl (fun acc y ↦ stepParetoPartition fs acc.1 acc.2 y) (pys, npys)

theorem evolveParetoPartition_def (fs : A → ι → B) (pys npys : Finset A) (ys : List A) :
    evolveParetoPartition fs pys npys ys =
      ys.foldl (fun acc y ↦ stepParetoPartition fs acc.1 acc.2 y) (pys, npys) := rfl

@[simp] theorem evolveParetoPartition_nil (fs : A → ι → B) (pys npys : Finset A) :
    evolveParetoPartition fs pys npys [] = (pys, npys) := rfl

@[simp] theorem evolveParetoPartition_cons (fs : A → ι → B) (pys npys : Finset A) (y : A)
    (ys : List A) :
    evolveParetoPartition fs pys npys (y :: ys) =
      evolveParetoPartition fs
        (stepParetoPartition fs pys npys y).1 (stepParetoPartition fs pys npys y).2 ys := rfl

/-- Invariant preservation of `evolveParetoPartition` across any finite sequence of new controls. -/
theorem evolveParetoPartition_preserves {fs : A → ι → B} {pys npys : Finset A} (ys : List A)
    (h : IsParetoPartition fs pys npys) :
    IsParetoPartition fs
      (evolveParetoPartition fs pys npys ys).1 (evolveParetoPartition fs pys npys ys).2 := by
  induction ys generalizing pys npys with
  | nil => exact h
  | cons y ys ih => exact ih (stepParetoPartition_preserves y h)

/-- Total evaluated control set of `evolveParetoPartition`: the union of the resulting partition
equals `pys ∪ npys ∪ ys.toFinset`. -/
theorem evolveParetoPartition_union (fs : A → ι → B) (pys npys : Finset A) (ys : List A) :
    (evolveParetoPartition fs pys npys ys).1 ∪ (evolveParetoPartition fs pys npys ys).2 =
      pys ∪ npys ∪ ys.toFinset := by
  induction ys generalizing pys npys with
  | nil => simp
  | cons y ys ih =>
    rw [evolveParetoPartition_cons, ih, stepParetoPartition_union, List.toFinset_cons]
    ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto

/-- Starting from the empty seed `(∅, ∅)`, `evolveParetoPartition` computes the exact Pareto-optimal
control set `argparetoMin fs ys.toFinset`. -/
theorem evolveParetoPartition_empty_fst (fs : A → ι → B) (ys : List A) :
    (evolveParetoPartition fs ∅ ∅ ys).1 = argparetoMin fs ys.toFinset := by
  have hinv := evolveParetoPartition_preserves ys (isParetoPartition_empty fs)
  have hunion := evolveParetoPartition_union fs ∅ ∅ ys
  simp only [Finset.empty_union] at hunion
  rw [hinv.2, Finset.union_comm, hunion]

end EvolutionaryParetoPartition

end Papers.arxiv_2503_18561
