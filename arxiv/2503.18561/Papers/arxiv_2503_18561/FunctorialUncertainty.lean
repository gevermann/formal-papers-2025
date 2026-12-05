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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Functor
public import Papers.arxiv_2503_18561.ParetoOptimality

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Functorial Uncertainty, Monotonicity Conditions, and Generic Uncertainty Functors

This module formalizes optimization under functorial uncertainty, pointwise and structural
monotonicity conditions for uncertainty measures, the exact equivalence between structural
monotonicity and the soundness specification of functorial minimization, list-based uncertainty
testing and standard list measures, and generic uncertainty functor operations from
equality-preserving and zippable functors, following Patrik Jansson, Nicola Botta, and Tim Richter,
*Optimization under uncertainty: understanding orders and testing programs with specifications*
(`arXiv:2503.18561`), under standard Lean axioms.

## Main declarations

- **Uncertainty functors and structural comparisons**:
  `UncertaintyFunctor`, `notStrictlyDom`, `indiff_strictDom_iff_notStrictlyDom`.
- **Functorial minimization (`Finset` and `List`) and baseline specifications**:
  `minU`, `argminU`, `argminU_eq_argmin_comp`, `image_argminU_eq_minU`, `minU_eq_filter_finMin`,
  `minU_const`, `argminU_const`, `listMinU`, `listArgminU`, `listMinU_toFinset`,
  `listArgminU_toFinset`, `minU_nonempty_and_subset`, `MinUSpec31`, `mem_minU_of_mem_argminU`,
  `mem_argminU_of_mem_minU`.
- **Monotonicity conditions and exact soundness characterization**:
  `PointwiseMonotoneM1`, `StrictlyMonotoneM2`, `StrictlyMonotoneM2On`,
  `minUSpec31_of_strictlyMonotoneM2`, `strictlyMonotoneM2_iff_forall_minUSpec31_bool`,
  `strictlyMonotoneM2_iff_forall_minUSpec31`, `minUSpec31_of_strictlyMonotoneM2On`,
  `strictlyMonotoneM2On_iff_forall_minUSpec31_bool`, `pointwiseMonotoneM1_const`,
  `not_strictlyMonotoneM2_const`.
- **Container uncertainty functors (`Set`, `Option`, `Fin n → ·`, `List`)**:
  `instUncertaintyFunctorSet`, `instUncertaintyFunctorOption`, `instUncertaintyFunctorPiFin`,
  `instUncertaintyFunctorList`, `pointwiseLe_list_iff_length_and_zip`, `not_strictDom_list_self`,
  `strictDom_list_trans`, `strictDom_ofFn_iff`, `pointwiseLe_ofFn_iff`,
  `strictlyMonotoneM2_piFin_sum`.
- **List counterexamples, shift tests, and standard list measures**:
  `fList`, `pointwiseMonotoneM1_list_length`, `strictDom_list_shift`,
  `not_strictlyMonotoneM2On_list_length`, `minU_const_fList`, `not_minUSpec31_const_fList`,
  `minU_length_fList`, `not_minUSpec31_length_fList`, `listHead`, `listBest`, `listWorst`,
  `listAverage`, `strictDom_list_iff_listWorst_lt_listBest`,
  `strictlyMonotoneM2On_listHead`, `strictlyMonotoneM2On_listBest`,
  `strictlyMonotoneM2On_listWorst`, `strictlyMonotoneM2On_listAverage`,
  `not_strictlyMonotoneM2On_list_sum_pos`, `not_minUSpec31_list_sum_pos`,
  `list_sum_lt_of_strictDom_of_sameShape`, `strictlyMonotoneM2On_list_sum_fixedLength`,
  `list_sum_lt_of_strictDom_of_length_le_of_nonneg`.
- **Generic constructions from equality-preserving and zippable functors**:
  `PresDecEq`, `ZippableFunctor`, `genericShape`, `genericSameShape`, `genericElem`,
  `genericAll`, `genericAny`, `genericStrictDom`, `genericPointwiseLe`,
  `genericElem_eq_genericAny_map`, `genericAny_eq_not_genericAll_map_not`,
  `genericSameShape_list_iff`, `genericElem_list_iff`, `genericAll_list_iff`,
  `genericAny_list_iff`, `genericStrictDom_list_iff`, `genericPointwiseLe_list_iff`,
  `genericStrictDom_option_iff`, `genericPointwiseLe_option_iff`,
  `genericStrictDom_piFin_iff`, `genericPointwiseLe_piFin_iff`.

## Source correspondence

- Section 3.0 (`\label{section:monadic}`, lines 2119–2349):
  - Functorial minimization `min_u` and `argmin_u` (lines 2161–2204): `minU`, `argminU`,
    `listMinU`, `listArgminU`, `argminU_eq_argmin_comp`, `image_argminU_eq_minU`,
    `minU_eq_filter_finMin`, `minU_const`, `minU_id_eq_singleton_finMin`.
  - Universal strict dominance `≺_u` and non-strict dominance `≾_u` (lines 2235–2271):
    `UncertaintyFunctor.strictDom`, `notStrictlyDom`, `instUncertaintyFunctorSet`,
    `instUncertaintyFunctorOption`, `instUncertaintyFunctorPiFin`.
  - Specifications `\label{eq3.0}`, `\label{eq3.3}`
    (lines 2283, 2313–2315): `minU_nonempty_and_subset`, `MinUSpec31`,
    `mem_minU_of_mem_argminU`, `mem_argminU_of_mem_minU`.
- Section 3.1 (`\label{subsection:monotonicity}`, lines 2350–2478):
  - Pointwise monotonicity `\label{eqM1}` and structural monotonicity `\label{eqM2}`
    (lines 2373, 2423): `PointwiseMonotoneM1`, `StrictlyMonotoneM2`, `StrictlyMonotoneM2On`.
  - Necessity and sufficiency of `(M2)` for specification `(3.1)` (lines 2462–2463, posed in the
    paper as a conjecture supported by property-based testing and proved unconditionally here for
    every `UncertaintyFunctor`): `minUSpec31_of_strictlyMonotoneM2`,
    `strictlyMonotoneM2_iff_forall_minUSpec31_bool`, `strictlyMonotoneM2_iff_forall_minUSpec31`,
    `minUSpec31_of_strictlyMonotoneM2On`, `strictlyMonotoneM2On_iff_forall_minUSpec31_bool`.
- Section 3.2 (`\label{subsection:testing}`, lines 2479–2631):
  - List uncertainty functor, `testM1_{[]}`, `testM2_{[]}`, and counterexample `f_{[]}`
    (lines 2483–2605): `instUncertaintyFunctorList`, `fList`, `pointwiseMonotoneM1_list_length`,
    `pointwiseMonotoneM1_list_const`, `strictDom_list_shift`,
    `not_strictlyMonotoneM2On_list_length`, `strictDom_fList_one_zero`, `minU_const_fList`,
    `not_minUSpec31_const_fList`, `minU_length_fList`, `not_minUSpec31_length_fList`.
  - Standard list measures (lines 2606–2607): `listHead`, `listBest`, `listWorst`, `listAverage`,
    `List.sum`, and their `(M1)` and `(M2)` properties.
- Section 3.5 (`\label{subsection:ufgeneral}`, lines 2995–3160):
  - Typeclass `UncertaintyFunctor` (lines 3017–3034): `UncertaintyFunctor`.
  - Equality-preserving functors `PresDec≡`, `zip`, and generic `shape`, `sameShape`, `elem`,
    `all`, `any`, `≺_u`, and `≤·` (lines 3063–3148): `PresDecEq`, `ZippableFunctor`,
    `genericShape`, `genericSameShape`, `genericElem`, `genericAll`, `genericAny`,
    `genericStrictDom`, `genericPointwiseLe`, and equivalence theorems for `List`, `Option`, and
    `Fin n → ·`.

## Formalization Notes

On line 2606 of `arXiv:2503.18561`, `sum_{[]}` is listed alongside `average_{[]}`, `head_{[]}`,
`best_{[]}`, and `worst_{[]}` as satisfying structural monotonicity `(M2)` and specification
`(3.1)` on non-empty lists (the QuickCheck property `testM2_{[]}` on lines 2542–2558 tests only
equal-length shifted lists `ub₂ = fmap (shift +) ub₁`). On non-empty lists of varying length,
`List.sum` does not satisfy `(M2)` or `(3.1)` even when all outcomes are strictly positive: for
`ub₁ = [2, 2]` and `ub₂ = [3]`, every element of `ub₁` is strictly less than every element of
`ub₂` (`[2, 2] ≺_u [3]`), yet `List.sum [2, 2] = 4 > 3 = List.sum [3]` (and similarly for negative
outcomes, `[-2] ≺_u [-1, -1]` has `List.sum [-2] = -2 = List.sum [-1, -1]`). We formalize both
counterexamples (`not_strictlyMonotoneM2On_list_sum_pos`, `not_minUSpec31_list_sum_pos`,
`not_strictlyMonotoneM2On_list_sum_neg`) together with the sharp repaired statements holding for
equal-length non-empty lists (`list_sum_lt_of_strictDom_of_sameShape`,
`strictlyMonotoneM2On_list_sum_fixedLength`, and `strictlyMonotoneM2_piFin_sum` on
`Fin (n + 1) → ℝ`) and for non-negative outcomes with non-decreasing list length
(`list_sum_lt_of_strictDom_of_length_le_of_nonneg`).
-/

@[expose] public section

namespace Papers.arxiv_2503_18561

universe u w

/-! ### Uncertainty functors and structural comparisons -/

section UncertaintyFunctorCore

/-- A functor `U : Type u → Type u` equipped with a shape equivalence comparison `sameShape`,
a universal strict structural dominance relation `strictDom`, and a same-shape pointwise order
`pointwiseLe`. -/
class UncertaintyFunctor (U : Type u → Type u) extends Functor U where
  /-- Shape comparison on `U B`. -/
  sameShape : ∀ {B : Type u}, U B → U B → Prop
  /-- Universal strict structural dominance on `U B`. -/
  strictDom : ∀ {B : Type u} [Preorder B], U B → U B → Prop
  /-- Same-shape pointwise order on `U B`. -/
  pointwiseLe : ∀ {B : Type u} [Preorder B], U B → U B → Prop

variable {U : Type u → Type u} [UncertaintyFunctor U] {B : Type u} [Preorder B]

/-- Derived non-strict structural comparison on uncertain outcomes: `ub₁` is not strictly
dominated by `ub₂`. -/
def notStrictlyDom (ub₁ ub₂ : U B) : Prop := ¬ UncertaintyFunctor.strictDom ub₂ ub₁

theorem notStrictlyDom_def (ub₁ ub₂ : U B) :
    notStrictlyDom ub₁ ub₂ = ¬ UncertaintyFunctor.strictDom ub₂ ub₁ := rfl

@[simp, grind =] theorem notStrictlyDom_iff {ub₁ ub₂ : U B} :
    notStrictlyDom ub₁ ub₂ ↔ ¬ UncertaintyFunctor.strictDom ub₂ ub₁ := Iff.rfl

/-- Reflexivity of `notStrictlyDom` whenever `UncertaintyFunctor.strictDom` is irreflexive. -/
theorem notStrictlyDom_refl [Std.Irrefl (UncertaintyFunctor.strictDom (U := U) (B := B))]
    (ub : U B) : notStrictlyDom ub ub :=
  irrefl_of (UncertaintyFunctor.strictDom (U := U) (B := B)) ub

/-- Mutual indifference under `UncertaintyFunctor.strictDom` is equivalent to mutual
`notStrictlyDom`. -/
theorem indiff_strictDom_iff_notStrictlyDom {ub₁ ub₂ : U B} :
    Indiff UncertaintyFunctor.strictDom ub₁ ub₂ ↔
      notStrictlyDom ub₁ ub₂ ∧ notStrictlyDom ub₂ ub₁ := by
  rw [indiff_iff, notStrictlyDom_iff, notStrictlyDom_iff, and_comm]

end UncertaintyFunctorCore

/-! ### Functorial minimization on finite sets and lists -/

section FunctorialMinimization

variable {A : Type*} {U : Type u → Type u} {B : Type u} {C : Type*} [LinearOrder C]

section FinsetMinU

variable [DecidableEq (U B)]

/-- Functorial minimum outcome set `minU μ f as`: the subset of reachable uncertain outcomes in
`as.image f` attaining the minimum value of the measure `μ : U B → C`. -/
def minU (μ : U B → C) (f : A → U B) (as : Finset A) : Finset (U B) := argmin μ (as.image f)
theorem minU_def (μ : U B → C) (f : A → U B) (as : Finset A) :
    minU μ f as = argmin μ (as.image f) := rfl

/-- Functorial minimizer set `argminU μ f as`: the subset of decisions `a ∈ as` whose outcome `f a`
belongs to `minU μ f as`. -/
def argminU (μ : U B → C) (f : A → U B) (as : Finset A) : Finset A :=
  as.filter (fun a ↦ f a ∈ minU μ f as)
theorem argminU_def (μ : U B → C) (f : A → U B) (as : Finset A) :
    argminU μ f as = as.filter (fun a ↦ f a ∈ minU μ f as) := rfl

@[simp, grind =] theorem mem_minU_iff {μ : U B → C} {f : A → U B} {as : Finset A} {ub : U B} :
    ub ∈ minU μ f as ↔ ub ∈ as.image f ∧ ∀ a ∈ as, μ ub ≤ μ (f a) := by
  rw [minU_def, mem_argmin_iff, Finset.forall_mem_image]

@[simp, grind =] theorem mem_argminU_iff {μ : U B → C} {f : A → U B} {as : Finset A} {a : A} :
    a ∈ argminU μ f as ↔ a ∈ as ∧ ∀ a' ∈ as, μ (f a) ≤ μ (f a') := by
  rw [argminU_def, Finset.mem_filter, mem_minU_iff]
  exact ⟨fun ⟨ha, _, hle⟩ ↦ ⟨ha, hle⟩, fun ⟨ha, hle⟩ ↦ ⟨ha, Finset.mem_image_of_mem f ha, hle⟩⟩

/-- Reduction of `argminU μ f as` to `argmin (μ ∘ f) as`. -/
theorem argminU_eq_argmin_comp (μ : U B → C) (f : A → U B) (as : Finset A) :
    argminU μ f as = argmin (μ ∘ f) as := by ext a; simp

@[simp] theorem minU_empty (μ : U B → C) (f : A → U B) : minU μ f ∅ = ∅ := by
  rw [minU_def, Finset.image_empty, argmin_empty]
@[simp] theorem argminU_empty (μ : U B → C) (f : A → U B) : argminU μ f ∅ = ∅ := by
  rw [argminU_eq_argmin_comp, argmin_empty]
@[simp] theorem minU_singleton (μ : U B → C) (f : A → U B) (a : A) : minU μ f {a} = {f a} := by
  rw [minU_def, Finset.image_singleton, argmin_singleton]
@[simp] theorem argminU_singleton (μ : U B → C) (f : A → U B) (a : A) : argminU μ f {a} = {a} := by
  rw [argminU_eq_argmin_comp, argmin_singleton]

/-- Every outcome in `minU μ f as` lies in `as.image f`. -/
theorem minU_subset_image (μ : U B → C) (f : A → U B) (as : Finset A) :
    minU μ f as ⊆ as.image f := by rw [minU_def]; exact argmin_subset μ (as.image f)

/-- Every decision in `argminU μ f as` lies in `as`. -/
theorem argminU_subset (μ : U B → C) (f : A → U B) (as : Finset A) : argminU μ f as ⊆ as := by
  rw [argminU_def]; exact Finset.filter_subset _ as

/-- On a nonempty finite set `as`, `minU μ f as` is nonempty. -/
theorem minU_nonempty (μ : U B → C) (f : A → U B) {as : Finset A} (hne : as.Nonempty) :
    (minU μ f as).Nonempty := by rw [minU_def]; exact argmin_nonempty μ (hne.image f)

/-- On a nonempty finite set `as`, `argminU μ f as` is nonempty. -/
theorem argminU_nonempty (μ : U B → C) (f : A → U B) {as : Finset A} (hne : as.Nonempty) :
    (argminU μ f as).Nonempty := by rw [argminU_eq_argmin_comp]; exact argmin_nonempty (μ ∘ f) hne

@[simp] theorem minU_nonempty_iff {μ : U B → C} {f : A → U B} {as : Finset A} :
    (minU μ f as).Nonempty ↔ as.Nonempty := by
  rw [minU_def, argmin_nonempty_iff, Finset.image_nonempty]
@[simp] theorem argminU_nonempty_iff {μ : U B → C} {f : A → U B} {as : Finset A} :
    (argminU μ f as).Nonempty ↔ as.Nonempty := by rw [argminU_eq_argmin_comp, argmin_nonempty_iff]

/-- The image of `argminU μ f as` under `f` equals `minU μ f as`. -/
theorem image_argminU_eq_minU (μ : U B → C) (f : A → U B) (as : Finset A) :
    (argminU μ f as).image f = minU μ f as := by
  ext ub
  simp only [Finset.mem_image, mem_argminU_iff, mem_minU_iff]
  exact ⟨fun ⟨a, ⟨ha, hle⟩, hfa⟩ ↦ ⟨⟨a, ha, hfa⟩, hfa ▸ hle⟩,
    fun ⟨⟨a, ha, hfa⟩, hle⟩ ↦ ⟨a, ⟨ha, hfa ▸ hle⟩, hfa⟩⟩

/-- Preimage characterization of `minU`: on a nonempty finite set `as`, `minU μ f as` consists of
all outcomes in `as.image f` whose measure equals `finMin (μ ∘ f) as hne`. -/
theorem minU_eq_filter_finMin (μ : U B → C) (f : A → U B) {as : Finset A} (hne : as.Nonempty) :
    minU μ f as = (as.image f).filter (fun ub ↦ μ ub = finMin (μ ∘ f) as hne) := by
  have hmin : finMin μ (as.image f) (hne.image f) = finMin (μ ∘ f) as hne := by
    rw [finMin_eq_iff (hne.image f)]
    refine ⟨?_, fun ub hub ↦ ?_⟩
    · rw [Finset.image_image]; exact finMin_mem_image (μ ∘ f) hne
    · rcases Finset.mem_image.mp hub with ⟨a, ha, rfl⟩; exact finMin_le (μ ∘ f) hne a ha
  rw [minU_def, argmin_eq_filter_finMin μ (hne.image f), hmin]

/-- Under a constant measure `Function.const (U B) c`, `minU` returns the entire image
`as.image f`. -/
@[simp] theorem minU_const (c : C) (f : A → U B) (as : Finset A) :
    minU (Function.const (U B) c) f as = as.image f := by
  rw [minU_def]; exact argmin_const c (as.image f)

/-- Under a constant measure `Function.const (U B) c`, `argminU` returns the entire input set `as`.
-/
@[simp] theorem argminU_const (c : C) (f : A → U B) (as : Finset A) :
    argminU (Function.const (U B) c) f as = as := by ext a; simp [Function.const_apply]

/-- Nonemptiness and image-inclusion specification of `minU` on nonempty inputs. -/
theorem minU_nonempty_and_subset (μ : U B → C) (f : A → U B) {as : Finset A} (hne : as.Nonempty) :
    (minU μ f as).Nonempty ∧ minU μ f as ⊆ as.image f :=
  ⟨minU_nonempty μ f hne, minU_subset_image μ f as⟩

/-- Soundness of `argminU` relative to `minU`: every `a ∈ argminU μ f as` maps into `minU μ f as`
for any measure `μ`. -/
theorem mem_minU_of_mem_argminU (μ : U B → C) (f : A → U B) (as : Finset A) :
    ∀ a ∈ as, a ∈ argminU μ f as → f a ∈ minU μ f as := by
  intro a _ ha; rw [argminU_def, Finset.mem_filter] at ha; exact ha.2

/-- Completeness of `argminU` relative to `minU`: every `a ∈ as` with `f a ∈ minU μ f as` belongs
to `argminU μ f as` for any measure `μ`. -/
theorem mem_argminU_of_mem_minU (μ : U B → C) (f : A → U B) (as : Finset A) :
    ∀ a ∈ as, f a ∈ minU μ f as → a ∈ argminU μ f as := by
  intro a ha hfa; rw [argminU_def, Finset.mem_filter]; exact ⟨ha, hfa⟩

/-- Structural soundness specification of functorial minimization: for every reachable input
`a ∈ as` and every returned outcome `ub ∈ minU μ f as`, `ub` is not strictly dominated by `f a`. -/
def MinUSpec31 [UncertaintyFunctor U] [Preorder B]
    (μ : U B → C) (f : A → U B) (as : Finset A) : Prop :=
  ∀ a ∈ as, ∀ ub ∈ minU μ f as, notStrictlyDom ub (f a)

theorem minUSpec31_def [UncertaintyFunctor U] [Preorder B]
    (μ : U B → C) (f : A → U B) (as : Finset A) :
    MinUSpec31 μ f as = ∀ a ∈ as, ∀ ub ∈ minU μ f as, notStrictlyDom ub (f a) := rfl

@[simp, grind =] theorem minUSpec31_iff [UncertaintyFunctor U] [Preorder B]
    {μ : U B → C} {f : A → U B} {as : Finset A} :
    MinUSpec31 μ f as ↔ ∀ a ∈ as, ∀ ub ∈ minU μ f as, ¬ UncertaintyFunctor.strictDom (f a) ub :=
  Iff.rfl

/-- On the empty finite set, `MinUSpec31` holds vacuously for every measure `μ`. -/
theorem minUSpec31_empty [UncertaintyFunctor U] [Preorder B] (μ : U B → C) (f : A → U B) :
    MinUSpec31 μ f ∅ := by simp

end FinsetMinU

/-- For the trivial identity type constructor `fun X ↦ X` and `μ = id`, `minU` on a nonempty finite
set `as` returns the singleton `{finMin f as hne}`. -/
theorem minU_id_eq_singleton_finMin {D : Type u} [LinearOrder D]
    (f : A → D) {as : Finset A} (hne : as.Nonempty) :
    minU (U := fun X ↦ X) id f as = {finMin f as hne} := by
  rw [← image_argminU_eq_minU (U := fun X ↦ X) id f as, argminU_eq_argmin_comp]
  exact image_argmin_eq_singleton f hne

/-- For the trivial identity type constructor `fun X ↦ X` and `μ = id`, `argminU` coincides with
`argmin`. -/
@[simp] theorem argminU_id_eq_argmin {D : Type u} [LinearOrder D] (f : A → D) (as : Finset A) :
    argminU (U := fun X ↦ X) id f as = argmin f as :=
  argminU_eq_argmin_comp (U := fun X ↦ X) id f as

/-- List-level functorial minimum outcome list `listMinU μ f as`. -/
def listMinU (μ : U B → C) (f : A → U B) (as : List A) : List (U B) := listArgmin μ (as.map f)

theorem listMinU_def (μ : U B → C) (f : A → U B) (as : List A) :
    listMinU μ f as = listArgmin μ (as.map f) := rfl

/-- List-level functorial minimizer list `listArgminU μ f as`. -/
def listArgminU [DecidableEq (U B)] (μ : U B → C) (f : A → U B) (as : List A) : List A :=
  let ms := listMinU μ f as
  as.filter (fun a ↦ decide (f a ∈ ms))

theorem listArgminU_def [DecidableEq (U B)] (μ : U B → C) (f : A → U B) (as : List A) :
    listArgminU μ f as = as.filter (fun a ↦ decide (f a ∈ listMinU μ f as)) := rfl

@[simp] theorem listMinU_nil (μ : U B → C) (f : A → U B) : listMinU μ f [] = [] := by
  rw [listMinU_def, List.map_nil, listArgmin_nil]

@[simp] theorem listArgminU_nil [DecidableEq (U B)] (μ : U B → C) (f : A → U B) :
    listArgminU μ f [] = [] := rfl

@[simp, grind =] theorem mem_listMinU_iff {μ : U B → C} {f : A → U B} {as : List A} {ub : U B} :
    ub ∈ listMinU μ f as ↔ ub ∈ as.map f ∧ ∀ a ∈ as, μ ub ≤ μ (f a) := by
  rw [listMinU_def, mem_listArgmin_iff, List.forall_mem_map]

@[simp, grind =] theorem mem_listArgminU_iff [DecidableEq (U B)]
    {μ : U B → C} {f : A → U B} {as : List A} {a : A} :
    a ∈ listArgminU μ f as ↔ a ∈ as ∧ ∀ a' ∈ as, μ (f a) ≤ μ (f a') := by
  rw [listArgminU_def, List.mem_filter, decide_eq_true_eq, mem_listMinU_iff]
  exact ⟨fun ⟨ha, _, hle⟩ ↦ ⟨ha, hle⟩, fun ⟨ha, hle⟩ ↦ ⟨ha, List.mem_map_of_mem ha, hle⟩⟩

/-- Reduction of `listArgminU μ f as` to `listArgmin (μ ∘ f) as`. -/
theorem listArgminU_eq_listArgmin_comp [DecidableEq (U B)]
    (μ : U B → C) (f : A → U B) (as : List A) :
    listArgminU μ f as = listArgmin (μ ∘ f) as := by
  cases as with
  | nil => simp
  | cons a tl =>
    have hne : a :: tl ≠ [] := List.cons_ne_nil a tl
    rw [listArgminU_def, listArgmin_of_ne_nil (μ ∘ f) hne]
    apply List.filter_congr
    intro x hx
    apply decide_eq_decide.mpr
    rw [mem_listMinU_iff]
    refine ⟨fun ⟨_, hle⟩ ↦ le_antisymm ((le_listMin_iff hne).mpr hle) (listMin_le (μ ∘ f) hne x hx),
      fun hfx ↦ ⟨List.mem_map_of_mem hx, fun a' ha' ↦ hfx.le.trans (listMin_le (μ ∘ f) hne a' ha')⟩⟩

/-- List-level nonemptiness and subset specification of `listMinU`. -/
theorem listMinU_ne_nil_and_subset (μ : U B → C) (f : A → U B) {as : List A} (hne : as ≠ []) :
    listMinU μ f as ≠ [] ∧ listMinU μ f as ⊆ as.map f := by
  rw [listMinU_def]
  exact ⟨listArgmin_ne_nil μ (by simpa using hne), listArgmin_subset μ (as.map f)⟩

/-- List-level soundness of `listArgminU` relative to `listMinU`. -/
theorem mem_listMinU_of_mem_listArgminU [DecidableEq (U B)]
    (μ : U B → C) (f : A → U B) (as : List A) :
    ∀ a ∈ as, a ∈ listArgminU μ f as → f a ∈ listMinU μ f as := by
  intro a _ ha; rw [listArgminU_def, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2

/-- List-level completeness of `listArgminU` relative to `listMinU`. -/
theorem mem_listArgminU_of_mem_listMinU [DecidableEq (U B)]
    (μ : U B → C) (f : A → U B) (as : List A) :
    ∀ a ∈ as, f a ∈ listMinU μ f as → a ∈ listArgminU μ f as := by
  intro a ha hfa; rw [listArgminU_def, List.mem_filter, decide_eq_true_eq]; exact ⟨ha, hfa⟩

/-- Extensional agreement between `(listMinU μ f as).toFinset` and `minU μ f as.toFinset`. -/
@[simp] theorem listMinU_toFinset [DecidableEq A] [DecidableEq (U B)]
    (μ : U B → C) (f : A → U B) (as : List A) :
    (listMinU μ f as).toFinset = minU μ f as.toFinset := by ext ub; simp

/-- Extensional agreement between `(listArgminU μ f as).toFinset` and `argminU μ f as.toFinset`. -/
@[simp] theorem listArgminU_toFinset [DecidableEq A] [DecidableEq (U B)]
    (μ : U B → C) (f : A → U B) (as : List A) :
    (listArgminU μ f as).toFinset = argminU μ f as.toFinset := by ext a; simp

end FunctorialMinimization

/-! ### Monotonicity conditions and exact characterization of structural soundness -/

section Monotonicity

variable {U : Type u → Type u} [UncertaintyFunctor U] {B : Type u} [Preorder B]

/-- Pointwise monotonicity of an uncertainty measure `μ : U B → C` with respect to
`UncertaintyFunctor.pointwiseLe`. -/
def PointwiseMonotoneM1 {C : Type*} [Preorder C] (μ : U B → C) : Prop :=
  ∀ ub₁ ub₂ : U B, UncertaintyFunctor.pointwiseLe ub₁ ub₂ → μ ub₁ ≤ μ ub₂

theorem pointwiseMonotoneM1_def {C : Type*} [Preorder C] (μ : U B → C) :
    PointwiseMonotoneM1 μ =
      ∀ ub₁ ub₂ : U B, UncertaintyFunctor.pointwiseLe ub₁ ub₂ → μ ub₁ ≤ μ ub₂ := rfl

@[simp, grind =] theorem pointwiseMonotoneM1_iff {C : Type*} [Preorder C] {μ : U B → C} :
    PointwiseMonotoneM1 μ ↔
      ∀ ub₁ ub₂ : U B, UncertaintyFunctor.pointwiseLe ub₁ ub₂ → μ ub₁ ≤ μ ub₂ := Iff.rfl

/-- Structural strict monotonicity of an uncertainty measure `μ : U B → C` with respect to
`UncertaintyFunctor.strictDom`. -/
def StrictlyMonotoneM2 {C : Type*} [Preorder C] (μ : U B → C) : Prop :=
  ∀ ub₁ ub₂ : U B, UncertaintyFunctor.strictDom ub₁ ub₂ → μ ub₁ < μ ub₂

theorem strictlyMonotoneM2_def {C : Type*} [Preorder C] (μ : U B → C) :
    StrictlyMonotoneM2 μ =
      ∀ ub₁ ub₂ : U B, UncertaintyFunctor.strictDom ub₁ ub₂ → μ ub₁ < μ ub₂ := rfl

@[simp, grind =] theorem strictlyMonotoneM2_iff {C : Type*} [Preorder C] {μ : U B → C} :
    StrictlyMonotoneM2 μ ↔
      ∀ ub₁ ub₂ : U B, UncertaintyFunctor.strictDom ub₁ ub₂ → μ ub₁ < μ ub₂ := Iff.rfl

/-- Structural strict monotonicity of `μ : U B → C` restricted to a domain predicate
`P : Set (U B)` of valid uncertain outcomes. -/
def StrictlyMonotoneM2On {C : Type*} [Preorder C] (P : Set (U B)) (μ : U B → C) : Prop :=
  ∀ ub₁ ∈ P, ∀ ub₂ ∈ P, UncertaintyFunctor.strictDom ub₁ ub₂ → μ ub₁ < μ ub₂

theorem strictlyMonotoneM2On_def {C : Type*} [Preorder C] (P : Set (U B)) (μ : U B → C) :
    StrictlyMonotoneM2On P μ =
      ∀ ub₁ ∈ P, ∀ ub₂ ∈ P, UncertaintyFunctor.strictDom ub₁ ub₂ → μ ub₁ < μ ub₂ := rfl

@[simp, grind =] theorem strictlyMonotoneM2On_iff {C : Type*} [Preorder C]
    {P : Set (U B)} {μ : U B → C} :
    StrictlyMonotoneM2On P μ ↔
      ∀ ub₁ ∈ P, ∀ ub₂ ∈ P, UncertaintyFunctor.strictDom ub₁ ub₂ → μ ub₁ < μ ub₂ := Iff.rfl

/-- On `Set.univ`, `StrictlyMonotoneM2On` coincides with global `StrictlyMonotoneM2`. -/
theorem strictlyMonotoneM2On_univ_iff {C : Type*} [Preorder C] {μ : U B → C} :
    StrictlyMonotoneM2On Set.univ μ ↔ StrictlyMonotoneM2 μ := by simp

/-- Every constant measure `Function.const (U B) c` satisfies `PointwiseMonotoneM1`. -/
theorem pointwiseMonotoneM1_const {C : Type*} [Preorder C] (c : C) :
    PointwiseMonotoneM1 (Function.const (U B) c) := fun _ _ _ ↦ le_rfl

/-- No constant measure `Function.const (U B) c` can satisfy `StrictlyMonotoneM2On P` whenever `P`
admits at least one pair `ub₁, ub₂ ∈ P` with `UncertaintyFunctor.strictDom ub₁ ub₂`. -/
theorem not_strictlyMonotoneM2On_const {C : Type*} [Preorder C] {P : Set (U B)} (c : C)
    {ub₁ ub₂ : U B} (h₁ : ub₁ ∈ P) (h₂ : ub₂ ∈ P) (hdom : UncertaintyFunctor.strictDom ub₁ ub₂) :
    ¬ StrictlyMonotoneM2On P (Function.const (U B) c) :=
  fun hm2 ↦ lt_irrefl c (hm2 ub₁ h₁ ub₂ h₂ hdom)

/-- No constant measure `Function.const (U B) c` can satisfy `StrictlyMonotoneM2` whenever there
exist `ub₁, ub₂ : U B` with `UncertaintyFunctor.strictDom ub₁ ub₂`. -/
theorem not_strictlyMonotoneM2_const {C : Type*} [Preorder C] (c : C)
    {ub₁ ub₂ : U B} (hdom : UncertaintyFunctor.strictDom ub₁ ub₂) :
    ¬ StrictlyMonotoneM2 (Function.const (U B) c) :=
  fun hm2 ↦ lt_irrefl c (hm2 ub₁ ub₂ hdom)

/-- Sufficiency of domain-restricted structural strict monotonicity: if `StrictlyMonotoneM2On P μ`
holds, then `MinUSpec31 μ f as` holds whenever every reachable outcome `f a` (`a ∈ as`) lies in
`P`. -/
theorem minUSpec31_of_strictlyMonotoneM2On {A C : Type*} [LinearOrder C] [DecidableEq (U B)]
    {P : Set (U B)} {μ : U B → C} (hm2 : StrictlyMonotoneM2On P μ)
    {f : A → U B} {as : Finset A} (hf : ∀ a ∈ as, f a ∈ P) :
    MinUSpec31 μ f as := by
  intro a ha ub hub hdom
  rcases mem_minU_iff.mp hub with ⟨hub_im, hle⟩
  rcases Finset.mem_image.mp hub_im with ⟨a₀, ha₀, rfl⟩
  exact not_lt_of_ge (hle a ha) (hm2 (f a) (hf a ha) (f a₀) (hf a₀ ha₀) hdom)

/-- Sufficiency of `StrictlyMonotoneM2`: if `μ` satisfies `StrictlyMonotoneM2`, then `minU μ f as`
satisfies `MinUSpec31` for every input type `A`, objective `f : A → U B`, and `as : Finset A`. -/
theorem minUSpec31_of_strictlyMonotoneM2 {A C : Type*} [LinearOrder C] [DecidableEq (U B)]
    {μ : U B → C} (hm2 : StrictlyMonotoneM2 μ) (f : A → U B) (as : Finset A) :
    MinUSpec31 μ f as :=
  minUSpec31_of_strictlyMonotoneM2On (P := Set.univ) (strictlyMonotoneM2On_univ_iff.mpr hm2)
    (fun _ _ ↦ Set.mem_univ _)

/-- Exact characterization of `StrictlyMonotoneM2On P μ` via two-point `Bool` test problems:
`StrictlyMonotoneM2On P μ` holds if and only if `MinUSpec31 μ f as` holds for every `f : Bool → U B`
and `as : Finset Bool` whose values on `as` belong to `P`. -/
theorem strictlyMonotoneM2On_iff_forall_minUSpec31_bool {C : Type*}
    [LinearOrder C] [DecidableEq (U B)] {P : Set (U B)} {μ : U B → C} :
    StrictlyMonotoneM2On P μ ↔
      ∀ (f : Bool → U B) (as : Finset Bool), (∀ a ∈ as, f a ∈ P) → MinUSpec31 μ f as := by
  refine ⟨fun hm2 _ _ hf ↦ minUSpec31_of_strictlyMonotoneM2On hm2 hf,
    fun hspec ub₁ h₁ ub₂ h₂ hdom ↦ ?_⟩
  by_contra hnot_lt
  have hle : μ ub₂ ≤ μ ub₁ := le_of_not_gt hnot_lt
  let f : Bool → U B := fun b ↦ if b then ub₁ else ub₂
  let as : Finset Bool := {true, false}
  have hf : ∀ a ∈ as, f a ∈ P := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact h₁
    · rw [Finset.mem_singleton.mp ha']; exact h₂
  have hub₂_mem : ub₂ ∈ minU μ f as := by
    rw [mem_minU_iff]
    refine ⟨Finset.mem_image.mpr ⟨false, by simp [as], rfl⟩, fun a ha ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hle
    · rw [Finset.mem_singleton.mp ha']; exact le_rfl
  exact hspec f as hf true (by simp [as]) ub₂ hub₂_mem hdom

/-- Exact characterization of `StrictlyMonotoneM2 μ` via two-point `Bool` test problems:
`StrictlyMonotoneM2 μ` is both necessary and sufficient for `MinUSpec31 μ f as` to hold across all
`f : Bool → U B` and `as : Finset Bool`. -/
theorem strictlyMonotoneM2_iff_forall_minUSpec31_bool {C : Type*}
    [LinearOrder C] [DecidableEq (U B)] {μ : U B → C} :
    StrictlyMonotoneM2 μ ↔ ∀ (f : Bool → U B) (as : Finset Bool), MinUSpec31 μ f as := by
  rw [← strictlyMonotoneM2On_univ_iff, strictlyMonotoneM2On_iff_forall_minUSpec31_bool]; simp

/-- Universe-polymorphic necessity and sufficiency of `StrictlyMonotoneM2 μ` for `MinUSpec31`:
`StrictlyMonotoneM2 μ` holds if and only if `MinUSpec31 μ f as` holds for every type `A : Type w`,
every `f : A → U B`, and every `as : Finset A`. -/
theorem strictlyMonotoneM2_iff_forall_minUSpec31 {C : Type*}
    [LinearOrder C] [DecidableEq (U B)] {μ : U B → C} :
    StrictlyMonotoneM2 μ ↔ ∀ {A : Type w} (f : A → U B) (as : Finset A), MinUSpec31 μ f as := by
  refine ⟨fun hm2 _ f as ↦ minUSpec31_of_strictlyMonotoneM2 hm2 f as, fun hspec ↦ ?_⟩
  rw [strictlyMonotoneM2_iff_forall_minUSpec31_bool]
  intro f as a ha ub hub
  let emb : Bool ↪ ULift.{w} Bool := ⟨ULift.up, fun _ _ h ↦ congrArg ULift.down h⟩
  have hub' : ub ∈ minU μ (fun x : ULift.{w} Bool ↦ f x.down) (as.map emb) := by
    rw [mem_minU_iff] at hub ⊢
    rcases hub with ⟨hub_im, hle⟩
    rcases Finset.mem_image.mp hub_im with ⟨a₀, ha₀, rfl⟩
    refine ⟨Finset.mem_image.mpr ⟨emb a₀, Finset.mem_map.mpr ⟨a₀, ha₀, rfl⟩, rfl⟩, fun x hx ↦ ?_⟩
    rcases Finset.mem_map.mp hx with ⟨b, hb, rfl⟩
    exact hle b hb
  exact hspec (fun x : ULift.{w} Bool ↦ f x.down) (as.map emb)
    (emb a) (Finset.mem_map.mpr ⟨a, ha, rfl⟩) ub hub'

end Monotonicity

/-! ### Container uncertainty functors: `Set`, `Option`, `Fin n → ·`, and `List` -/

section ContainerInstances

/-- `UncertaintyFunctor` instance for `Set`: sets have the same shape iff both are empty or both
are nonempty, `strictDom` requires every element on the left to be strictly less than every element
on the right, and `pointwiseLe` is the Egli-Milner order lifting `≤`. -/
instance instUncertaintyFunctorSet : UncertaintyFunctor Set where
  toFunctor := inferInstance
  sameShape s₁ s₂ := s₁.Nonempty ↔ s₂.Nonempty
  strictDom s₁ s₂ := ∀ x ∈ s₁, ∀ y ∈ s₂, x < y
  pointwiseLe s₁ s₂ := (∀ x ∈ s₁, ∃ y ∈ s₂, x ≤ y) ∧ (∀ y ∈ s₂, ∃ x ∈ s₁, x ≤ y)

@[simp, grind =] theorem sameShape_set_iff {B : Type u} {s₁ s₂ : Set B} :
    UncertaintyFunctor.sameShape s₁ s₂ ↔ (s₁.Nonempty ↔ s₂.Nonempty) := Iff.rfl
@[simp, grind =] theorem strictDom_set_iff {B : Type u} [Preorder B] {s₁ s₂ : Set B} :
    UncertaintyFunctor.strictDom s₁ s₂ ↔ ∀ x ∈ s₁, ∀ y ∈ s₂, x < y := Iff.rfl
@[simp, grind =] theorem pointwiseLe_set_iff {B : Type u} [Preorder B] {s₁ s₂ : Set B} :
    UncertaintyFunctor.pointwiseLe s₁ s₂ ↔
      (∀ x ∈ s₁, ∃ y ∈ s₂, x ≤ y) ∧ (∀ y ∈ s₂, ∃ x ∈ s₁, x ≤ y) := Iff.rfl

/-- Irreflexivity of `UncertaintyFunctor.strictDom` on nonempty sets. -/
theorem not_strictDom_set_self {B : Type u} [Preorder B] {s : Set B} (hs : s.Nonempty) :
    ¬ UncertaintyFunctor.strictDom s s := by
  rcases hs with ⟨x, hx⟩; exact fun h ↦ lt_irrefl x (h x hx x hx)

/-- Transitivity of `UncertaintyFunctor.strictDom` across nonempty intermediate sets. -/
theorem strictDom_set_trans {B : Type u} [Preorder B] {s₁ s₂ s₃ : Set B} (hs₂ : s₂.Nonempty)
    (h₁₂ : UncertaintyFunctor.strictDom s₁ s₂) (h₂₃ : UncertaintyFunctor.strictDom s₂ s₃) :
    UncertaintyFunctor.strictDom s₁ s₃ := by
  rcases hs₂ with ⟨y, hy⟩; exact fun x hx z hz ↦ lt_trans (h₁₂ x hx y hy) (h₂₃ y hy z hz)

/-- Coarseness of `UncertaintyFunctor.strictDom` on `Set`: any nonempty intersection makes two sets
mutually indifferent. -/
theorem indiff_strictDom_set_of_inter_nonempty {B : Type u} [Preorder B] {s₁ s₂ : Set B}
    (hinter : (s₁ ∩ s₂).Nonempty) : Indiff UncertaintyFunctor.strictDom s₁ s₂ := by
  rcases hinter with ⟨x, hx₁, hx₂⟩
  exact indiff_iff.mpr ⟨fun h ↦ lt_irrefl x (h x hx₁ x hx₂), fun h ↦ lt_irrefl x (h x hx₂ x hx₁)⟩

/-- `UncertaintyFunctor` instance for `Option`: values have the same shape iff they have the same
`Option.isSome` tag, `strictDom` compares present outcomes by `<`, and `pointwiseLe` requires equal
shape together with `≤` on present outcomes. -/
instance instUncertaintyFunctorOption : UncertaintyFunctor Option where
  toFunctor := inferInstance
  sameShape o₁ o₂ := o₁.isSome = o₂.isSome
  strictDom o₁ o₂ := ∀ x ∈ o₁, ∀ y ∈ o₂, x < y
  pointwiseLe o₁ o₂ := o₁.isSome = o₂.isSome ∧ ∀ x ∈ o₁, ∀ y ∈ o₂, x ≤ y

@[simp, grind =] theorem sameShape_option_iff {B : Type u} {o₁ o₂ : Option B} :
    UncertaintyFunctor.sameShape o₁ o₂ ↔ o₁.isSome = o₂.isSome := Iff.rfl
@[simp, grind =] theorem strictDom_option_iff {B : Type u} [Preorder B] {o₁ o₂ : Option B} :
    UncertaintyFunctor.strictDom o₁ o₂ ↔ ∀ x ∈ o₁, ∀ y ∈ o₂, x < y := Iff.rfl
@[simp, grind =] theorem pointwiseLe_option_iff {B : Type u} [Preorder B] {o₁ o₂ : Option B} :
    UncertaintyFunctor.pointwiseLe o₁ o₂ ↔
      o₁.isSome = o₂.isSome ∧ ∀ x ∈ o₁, ∀ y ∈ o₂, x ≤ y := Iff.rfl
/-- Strict dominance on `some`-wrapped values reduces to `<` on the underlying elements. -/
theorem strictDom_some_iff {B : Type u} [Preorder B] {x y : B} :
    UncertaintyFunctor.strictDom (some x) (some y) ↔ x < y := by simp

/-- Pointwise order on `some`-wrapped values reduces to `≤` on the underlying elements. -/
theorem pointwiseLe_some_iff {B : Type u} [Preorder B] {x y : B} :
    UncertaintyFunctor.pointwiseLe (some x) (some y) ↔ x ≤ y := by simp

/-- Irreflexivity of `UncertaintyFunctor.strictDom` on `some`-valued `Option` outcomes. -/
theorem not_strictDom_option_self {B : Type u} [Preorder B] {o : Option B}
    (ho : o.isSome = true) : ¬ UncertaintyFunctor.strictDom o o := by
  rcases Option.isSome_iff_exists.mp ho with ⟨x, rfl⟩
  rw [strictDom_some_iff]; exact lt_irrefl x

/-- Transitivity of `UncertaintyFunctor.strictDom` across `some`-valued `Option` outcomes. -/
theorem strictDom_option_trans {B : Type u} [Preorder B] {o₁ o₂ o₃ : Option B}
    (ho₂ : o₂.isSome = true)
    (h₁₂ : UncertaintyFunctor.strictDom o₁ o₂) (h₂₃ : UncertaintyFunctor.strictDom o₂ o₃) :
    UncertaintyFunctor.strictDom o₁ o₃ := by
  rcases Option.isSome_iff_exists.mp ho₂ with ⟨y, rfl⟩
  exact fun x hx z hz ↦ lt_trans (h₁₂ x hx y (Option.mem_def.mpr rfl))
    (h₂₃ y (Option.mem_def.mpr rfl) z hz)

/-- `UncertaintyFunctor` instance for fixed-length vectors `Fin n → B`: all `n`-tuples share a
single shape, `strictDom` requires every entry of `v₁` to be strictly less than every entry of
`v₂`, and `pointwiseLe` compares coordinates indexwise by `≤`. -/
instance instUncertaintyFunctorPiFin (n : ℕ) :
    UncertaintyFunctor (fun B : Type u ↦ Fin n → B) where
  map g v i := g (v i)
  sameShape _ _ := True
  strictDom v₁ v₂ := ∀ i j : Fin n, v₁ i < v₂ j
  pointwiseLe v₁ v₂ := ∀ i : Fin n, v₁ i ≤ v₂ i

@[simp, grind =] theorem sameShape_piFin_iff {n : ℕ} {B : Type u} {v₁ v₂ : Fin n → B} :
    UncertaintyFunctor.sameShape (U := fun B ↦ Fin n → B) v₁ v₂ ↔ True := Iff.rfl
@[simp, grind =] theorem strictDom_piFin_iff {n : ℕ} {B : Type u} [Preorder B]
    {v₁ v₂ : Fin n → B} :
    UncertaintyFunctor.strictDom (U := fun B ↦ Fin n → B) v₁ v₂ ↔ ∀ i j : Fin n, v₁ i < v₂ j :=
  Iff.rfl
@[simp, grind =] theorem pointwiseLe_piFin_iff {n : ℕ} {B : Type u} [Preorder B]
    {v₁ v₂ : Fin n → B} :
    UncertaintyFunctor.pointwiseLe (U := fun B ↦ Fin n → B) v₁ v₂ ↔ ∀ i : Fin n, v₁ i ≤ v₂ i :=
  Iff.rfl

/-- Irreflexivity of `UncertaintyFunctor.strictDom` on `Fin (n + 1) → B`. -/
theorem not_strictDom_piFin_self {n : ℕ} {B : Type u} [Preorder B] (v : Fin (n + 1) → B) :
    ¬ UncertaintyFunctor.strictDom (U := fun B ↦ Fin (n + 1) → B) v v :=
  fun h ↦ lt_irrefl (v 0) (h 0 0)

/-- Transitivity of `UncertaintyFunctor.strictDom` on `Fin (n + 1) → B`. -/
theorem strictDom_piFin_trans {n : ℕ} {B : Type u} [Preorder B] {v₁ v₂ v₃ : Fin (n + 1) → B}
    (h₁₂ : UncertaintyFunctor.strictDom (U := fun B ↦ Fin (n + 1) → B) v₁ v₂)
    (h₂₃ : UncertaintyFunctor.strictDom (U := fun B ↦ Fin (n + 1) → B) v₂ v₃) :
    UncertaintyFunctor.strictDom (U := fun B ↦ Fin (n + 1) → B) v₁ v₃ :=
  fun i k ↦ lt_trans (h₁₂ i 0) (h₂₃ 0 k)

/-- On positive-dimension tuples `Fin (n + 1) → ℝ`, the coordinate sum satisfies
`StrictlyMonotoneM2` unconditionally. -/
theorem strictlyMonotoneM2_piFin_sum (n : ℕ) :
    StrictlyMonotoneM2 (U := fun B ↦ Fin (n + 1) → B) (fun v : Fin (n + 1) → ℝ ↦ ∑ i, v i) :=
  fun _ _ hdom ↦ Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ hdom i i)

/-- `UncertaintyFunctor` instance for `List`: two lists have the same shape iff their lengths are
equal, `strictDom` requires every element of `xs` to be strictly less than every element of `ys`,
and `pointwiseLe` is `List.Forall₂ (· ≤ ·)`. -/
instance instUncertaintyFunctorList : UncertaintyFunctor List where
  toFunctor := inferInstance
  sameShape xs ys := xs.length = ys.length
  strictDom xs ys := ∀ x ∈ xs, ∀ y ∈ ys, x < y
  pointwiseLe xs ys := List.Forall₂ (· ≤ ·) xs ys

@[simp, grind =] theorem sameShape_list_iff {B : Type u} {xs ys : List B} :
    UncertaintyFunctor.sameShape xs ys ↔ xs.length = ys.length := Iff.rfl
@[simp, grind =] theorem strictDom_list_iff {B : Type u} [Preorder B] {xs ys : List B} :
    UncertaintyFunctor.strictDom xs ys ↔ ∀ x ∈ xs, ∀ y ∈ ys, x < y := Iff.rfl
@[simp, grind =] theorem pointwiseLe_list_iff {B : Type u} [Preorder B] {xs ys : List B} :
    UncertaintyFunctor.pointwiseLe xs ys ↔ List.Forall₂ (· ≤ ·) xs ys := Iff.rfl

/-- Characterization of `UncertaintyFunctor.pointwiseLe` on `List` via equal length and `List.zip`.
-/
theorem pointwiseLe_list_iff_length_and_zip {B : Type u} [Preorder B] {xs ys : List B} :
    UncertaintyFunctor.pointwiseLe xs ys ↔
      xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, p.1 ≤ p.2 := by
  rw [pointwiseLe_list_iff]
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.forall₂_cons, List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons,
        List.mem_cons, forall_eq_or_imp, ih]
      tauto

/-- Pointwise dominance `UncertaintyFunctor.pointwiseLe` on `List` implies equal shape. -/
theorem sameShape_of_pointwiseLe_list {B : Type u} [Preorder B] {xs ys : List B}
    (h : UncertaintyFunctor.pointwiseLe xs ys) : UncertaintyFunctor.sameShape xs ys :=
  h.length_eq

/-- Reflexivity of `UncertaintyFunctor.pointwiseLe` on `List`. -/
theorem pointwiseLe_list_refl {B : Type u} [Preorder B] (xs : List B) :
    UncertaintyFunctor.pointwiseLe xs xs := List.forall₂_refl xs

/-- Transitivity of `UncertaintyFunctor.pointwiseLe` on `List`. -/
theorem pointwiseLe_list_trans {B : Type u} [Preorder B] {xs ys zs : List B}
    (h₁₂ : UncertaintyFunctor.pointwiseLe xs ys) (h₂₃ : UncertaintyFunctor.pointwiseLe ys zs) :
    UncertaintyFunctor.pointwiseLe xs zs := by
  rw [pointwiseLe_list_iff] at h₁₂ h₂₃ ⊢
  induction h₁₂ generalizing zs with
  | nil => exact h₂₃
  | cons hxy _ ih =>
    cases h₂₃ with
    | cons hyz htl => exact List.Forall₂.cons (le_trans hxy hyz) (ih htl)

/-- Adding a nonnegative offset to every element of an integer list yields a pointwise-larger list.
-/
theorem pointwiseLe_list_map_add_nonneg {xs : List ℤ} {c : ℤ} (hc : 0 ≤ c) :
    UncertaintyFunctor.pointwiseLe xs (xs.map (c + ·)) := by
  rw [pointwiseLe_list_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr (fun _ _ ↦ le_add_of_nonneg_left hc)

/-- Irreflexivity of `UncertaintyFunctor.strictDom` on nonempty lists (`xs ≠ []`). -/
theorem not_strictDom_list_self {B : Type u} [Preorder B] {xs : List B} (hxs : xs ≠ []) :
    ¬ UncertaintyFunctor.strictDom xs xs := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs hxs
  exact fun h ↦ lt_irrefl x (h x hx x hx)

/-- Transitivity of `UncertaintyFunctor.strictDom` across nonempty intermediate lists (`ys ≠ []`).
-/
theorem strictDom_list_trans {B : Type u} [Preorder B] {xs ys zs : List B} (hys : ys ≠ [])
    (h₁₂ : UncertaintyFunctor.strictDom xs ys) (h₂₃ : UncertaintyFunctor.strictDom ys zs) :
    UncertaintyFunctor.strictDom xs zs := by
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil ys hys
  exact fun x hx z hz ↦ lt_trans (h₁₂ x hx y hy) (h₂₃ y hy z hz)

/-- Order-embedding compatibility of `List.ofFn` for `UncertaintyFunctor.strictDom`. -/
theorem strictDom_ofFn_iff {n : ℕ} {B : Type u} [Preorder B] {v₁ v₂ : Fin n → B} :
    UncertaintyFunctor.strictDom (List.ofFn v₁) (List.ofFn v₂) ↔
      UncertaintyFunctor.strictDom (U := fun B ↦ Fin n → B) v₁ v₂ := by simp

/-- Order-embedding compatibility of `List.ofFn` for `UncertaintyFunctor.pointwiseLe`. -/
theorem pointwiseLe_ofFn_iff {n : ℕ} {B : Type u} [Preorder B] {v₁ v₂ : Fin n → B} :
    UncertaintyFunctor.pointwiseLe (List.ofFn v₁) (List.ofFn v₂) ↔
      UncertaintyFunctor.pointwiseLe (U := fun B ↦ Fin n → B) v₁ v₂ := by
  rw [pointwiseLe_list_iff_length_and_zip, pointwiseLe_piFin_iff]
  simp only [List.length_ofFn, true_and]
  refine ⟨fun h i ↦ h (v₁ i, v₂ i) (List.mem_iff_getElem.mpr ⟨i.1, by simp, by simp⟩),
    fun h p hp ↦ ?_⟩
  rcases List.mem_iff_getElem.mp hp with ⟨k, hk, hget⟩
  simp only [List.length_zip, List.length_ofFn, min_self] at hk
  simp only [List.getElem_zip, List.getElem_ofFn] at hget
  rw [← hget]; exact h ⟨k, hk⟩

end ContainerInstances

/-! ### List measures, counterexample `fList`, shift tests, and variable-length sum analysis -/

section ListTestingAndMeasures

/-- Head outcome of a list, returning the fallback `d` on the empty list. -/
def listHead {B : Type u} (d : B) : List B → B
  | [] => d
  | x :: _ => x

theorem listHead_def {B : Type u} (d : B) (xs : List B) :
    listHead d xs = match xs with | [] => d | x :: _ => x := rfl

@[simp, grind =] theorem listHead_nil {B : Type u} (d : B) : listHead d [] = d := rfl
@[simp, grind =] theorem listHead_cons {B : Type u} (d x : B) (xs : List B) :
    listHead d (x :: xs) = x := rfl

/-- On any nonempty list, `listHead d xs` belongs to `xs`. -/
theorem listHead_mem {B : Type u} (d : B) {xs : List B} (hxs : xs ≠ []) :
    listHead d xs ∈ xs := by
  cases xs with | nil => contradiction | cons _ _ => exact List.mem_cons_self

/-- Best (minimum) outcome of a list over a linear order, returning `d` on `[]`. -/
def listBest {B : Type u} [LinearOrder B] (d : B) : List B → B
  | [] => d
  | x :: xs => xs.foldl min x

theorem listBest_def {B : Type u} [LinearOrder B] (d : B) (xs : List B) :
    listBest d xs = match xs with | [] => d | x :: tl => tl.foldl min x := rfl

@[simp, grind =] theorem listBest_nil {B : Type u} [LinearOrder B] (d : B) :
    listBest d [] = d := rfl
@[simp, grind =] theorem listBest_cons {B : Type u} [LinearOrder B] (d x : B) (xs : List B) :
    listBest d (x :: xs) = xs.foldl min x := rfl

private theorem foldl_min_mem_and_le {B : Type u} [LinearOrder B] (x : B) (xs : List B) :
    xs.foldl min x ∈ x :: xs ∧ ∀ y ∈ x :: xs, xs.foldl min x ≤ y := by
  induction xs generalizing x with
  | nil => simp
  | cons z zs ih =>
    simp only [List.foldl_cons]
    rcases ih (min x z) with ⟨hmem, hle⟩
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rcases List.mem_cons.mp hmem with hmin | hzs
      · rw [hmin]
        rcases min_choice x z with hxz | hzx
        · rw [hxz]; exact List.mem_cons_self
        · rw [hzx]; exact List.mem_cons_of_mem x List.mem_cons_self
      · exact List.mem_cons_of_mem x (List.mem_cons_of_mem z hzs)
    · rcases List.mem_cons.mp hy with hyx | hy'
      · rw [hyx]; exact (hle (min x z) List.mem_cons_self).trans (min_le_left x z)
      · rcases List.mem_cons.mp hy' with hyz | hy''
        · rw [hyz]; exact (hle (min x z) List.mem_cons_self).trans (min_le_right x z)
        · exact hle y (List.mem_cons_of_mem (min x z) hy'')

/-- On any nonempty list, `listBest d xs` belongs to `xs`. -/
theorem listBest_mem {B : Type u} [LinearOrder B] (d : B) {xs : List B} (hxs : xs ≠ []) :
    listBest d xs ∈ xs := by
  cases xs with | nil => contradiction | cons x tl => exact (foldl_min_mem_and_le x tl).1

/-- On any nonempty list, `listBest d xs` is less than or equal to every element of `xs`. -/
theorem listBest_le {B : Type u} [LinearOrder B] (d : B) {xs : List B} :
    ∀ y ∈ xs, listBest d xs ≤ y := by
  cases xs with | nil => simp | cons x tl => exact (foldl_min_mem_and_le x tl).2

/-- Worst (maximum) outcome of a list over a linear order, returning `d` on `[]`. -/
def listWorst {B : Type u} [LinearOrder B] (d : B) : List B → B
  | [] => d
  | x :: xs => xs.foldl max x

theorem listWorst_def {B : Type u} [LinearOrder B] (d : B) (xs : List B) :
    listWorst d xs = match xs with | [] => d | x :: tl => tl.foldl max x := rfl

@[simp, grind =] theorem listWorst_nil {B : Type u} [LinearOrder B] (d : B) :
    listWorst d [] = d := rfl
@[simp, grind =] theorem listWorst_cons {B : Type u} [LinearOrder B] (d x : B) (xs : List B) :
    listWorst d (x :: xs) = xs.foldl max x := rfl

/-- On any nonempty list, `listWorst d xs` belongs to `xs`. -/
theorem listWorst_mem {B : Type u} [LinearOrder B] (d : B) {xs : List B} (hxs : xs ≠ []) :
    listWorst d xs ∈ xs := @listBest_mem Bᵒᵈ _ d xs hxs

/-- On any nonempty list, every element of `xs` is less than or equal to `listWorst d xs`. -/
theorem le_listWorst {B : Type u} [LinearOrder B] (d : B) {xs : List B} :
    ∀ y ∈ xs, y ≤ listWorst d xs := @listBest_le Bᵒᵈ _ d xs

/-- On nonempty lists over a linear order, `UncertaintyFunctor.strictDom xs ys` holds if and only
if the worst outcome of `xs` is strictly less than the best outcome of `ys`. -/
theorem strictDom_list_iff_listWorst_lt_listBest {B : Type u} [LinearOrder B] (d₁ d₂ : B)
    {xs ys : List B} (hxs : xs ≠ []) (hys : ys ≠ []) :
    UncertaintyFunctor.strictDom xs ys ↔ listWorst d₁ xs < listBest d₂ ys := by
  rw [strictDom_list_iff]
  refine ⟨fun h ↦ h _ (listWorst_mem d₁ hxs) _ (listBest_mem d₂ hys), fun hlt x hx y hy ↦ ?_⟩
  exact (le_listWorst d₁ x hx).trans_lt (hlt.trans_le (listBest_le d₂ y hy))

/-- Arithmetic mean measure `listAverage xs = xs.sum / xs.length` on `List ℝ` (taking value `0` on
the empty list and intended for nonempty lists `xs ≠ []`). -/
noncomputable def listAverage (xs : List ℝ) : ℝ := xs.sum / (xs.length : ℝ)

theorem listAverage_def (xs : List ℝ) : listAverage xs = xs.sum / (xs.length : ℝ) := rfl

@[simp, grind =] theorem listAverage_apply (xs : List ℝ) :
    listAverage xs = xs.sum / (xs.length : ℝ) := rfl

/-- On any nonempty list `xs : List ℝ`, `listBest 0 xs ≤ listAverage xs`. -/
theorem listBest_le_listAverage {xs : List ℝ} (hxs : xs ≠ []) :
    listBest 0 xs ≤ listAverage xs := by
  have hpos : (0 : ℝ) < (xs.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr hxs)
  rw [listAverage_def, le_div_iff₀ hpos]
  simpa [nsmul_eq_mul, mul_comm] using List.length_nsmul_le_sum xs (listBest 0 xs) (listBest_le 0)

/-- On any nonempty list `xs : List ℝ`, `listAverage xs ≤ listWorst 0 xs`. -/
theorem listAverage_le_listWorst {xs : List ℝ} (hxs : xs ≠ []) :
    listAverage xs ≤ listWorst 0 xs := by
  have hpos : (0 : ℝ) < (xs.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr hxs)
  rw [listAverage_def, div_le_iff₀ hpos]
  simpa [nsmul_eq_mul, mul_comm] using List.sum_le_length_nsmul xs (listWorst 0 xs) (le_listWorst 0)

/-- Counterexample uncertain objective `fList : ℤ → List ℤ` mapping `0 ↦ [3, 2, 2]`,
`1 ↦ [1, 1, 0]`, and all other integers to `[3, 1, 0]`. -/
def fList (n : ℤ) : List ℤ :=
  if n = 0 then [3, 2, 2] else if n = 1 then [1, 1, 0] else [3, 1, 0]

theorem fList_def (n : ℤ) :
    fList n = if n = 0 then [3, 2, 2] else if n = 1 then [1, 1, 0] else [3, 1, 0] := rfl

@[simp, grind =] theorem fList_zero : fList 0 = [3, 2, 2] := rfl
@[simp, grind =] theorem fList_one : fList 1 = [1, 1, 0] := rfl

theorem fList_of_ne {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) : fList n = [3, 1, 0] := by
  simp [fList, h0, h1]

theorem fList_ne_nil (n : ℤ) : fList n ≠ [] := by unfold fList; split_ifs <;> simp

/-- `List.length` satisfies `PointwiseMonotoneM1` on `List B`. -/
theorem pointwiseMonotoneM1_list_length {B : Type u} [Preorder B] :
    PointwiseMonotoneM1 (List.length : List B → ℕ) := fun _ _ h ↦ le_of_eq h.length_eq

/-- Constant functions on `List B` satisfy `PointwiseMonotoneM1`. -/
theorem pointwiseMonotoneM1_list_const {B : Type u} [Preorder B] {C : Type*} [Preorder C] (c : C) :
    PointwiseMonotoneM1 (Function.const (List B) c) := pointwiseMonotoneM1_const c

/-- Shift lemma for integer lists: shifting every element of `ub₁` by
`1 + (listWorst 0 ub₁ - listBest 0 ub₁)` yields an equal-length list strictly dominated by `ub₁`.
-/
theorem strictDom_list_shift (ub₁ : List ℤ) :
    let shift := 1 + (listWorst 0 ub₁ - listBest 0 ub₁)
    UncertaintyFunctor.strictDom ub₁ (ub₁.map (shift + ·)) := by
  intro shift
  rw [strictDom_list_iff]
  intro x hx z hz
  rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
  have hx_le : x ≤ listWorst 0 ub₁ := le_listWorst 0 x hx
  have hy_ge : listBest 0 ub₁ ≤ y := listBest_le 0 y hy
  dsimp [shift]; omega

/-- `List.length` fails `StrictlyMonotoneM2On` on nonempty lists (`{xs : List ℤ | xs ≠ []}`),
falsified by the spread-shift construction on any nonempty list (such as `[0]`). -/
theorem not_strictlyMonotoneM2On_list_length :
    ¬ StrictlyMonotoneM2On {xs : List ℤ | xs ≠ []} (List.length : List ℤ → ℕ) := by
  intro hm2
  let shift := 1 + (listWorst 0 [0] - listBest 0 [0])
  have hlt := hm2 [0] (List.cons_ne_nil 0 []) ([0].map (shift + ·)) (by simp)
    (strictDom_list_shift [0])
  simp at hlt

/-- `fList 1 = [1, 1, 0]` strictly dominates `fList 0 = [3, 2, 2]`. -/
theorem strictDom_fList_one_zero : UncertaintyFunctor.strictDom (fList 1) (fList 0) := by
  rw [fList_one, fList_zero, strictDom_list_iff]; decide

/-- Under `Function.const (List ℤ) 3`, `minU` on `{0, 1}` returns both `[3, 2, 2]` and
`[1, 1, 0]`. -/
theorem minU_const_fList :
    minU (Function.const (List ℤ) 3) fList ({0, 1} : Finset ℤ) = {[3, 2, 2], [1, 1, 0]} := by
  rw [minU_const]; decide

/-- Constant measure `Function.const (List ℤ) 3` violates `MinUSpec31` on `fList` and `{0, 1}`. -/
theorem not_minUSpec31_const_fList :
    ¬ MinUSpec31 (Function.const (List ℤ) 3) fList ({0, 1} : Finset ℤ) := by
  rw [minUSpec31_iff]
  intro h
  have hmem : ([3, 2, 2] : List ℤ) ∈
      minU (Function.const (List ℤ) 3) fList ({0, 1} : Finset ℤ) := by
    rw [minU_const_fList]; simp
  exact h 1 (by simp) [3, 2, 2] hmem strictDom_fList_one_zero

/-- Under `List.length`, `minU` on `{0, 1}` returns both `[3, 2, 2]` and `[1, 1, 0]` because both
lists have length `3`. -/
theorem minU_length_fList :
    minU List.length fList ({0, 1} : Finset ℤ) = {[3, 2, 2], [1, 1, 0]} := by decide

/-- `List.length` violates `MinUSpec31` on `fList` and `{0, 1}`. -/
theorem not_minUSpec31_length_fList :
    ¬ MinUSpec31 List.length fList ({0, 1} : Finset ℤ) := by
  rw [minUSpec31_iff]
  intro h
  have hmem : ([3, 2, 2] : List ℤ) ∈ minU List.length fList ({0, 1} : Finset ℤ) := by
    rw [minU_length_fList]; simp
  exact h 1 (by simp) [3, 2, 2] hmem strictDom_fList_one_zero

private theorem forall₂_exists_left {B : Type u} {r : B → B → Prop} {xs ys : List B}
    (h : List.Forall₂ r xs ys) {y : B} (hy : y ∈ ys) : ∃ x ∈ xs, r x y := by
  induction h with
  | nil => contradiction
  | @cons a _ _ _ hab _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨a, List.mem_cons_self, hab⟩
    · rcases ih hy' with ⟨x, hx, hxy⟩; exact ⟨x, List.mem_cons_of_mem a hx, hxy⟩

/-- `listHead d` satisfies `PointwiseMonotoneM1`. -/
theorem pointwiseMonotoneM1_listHead {B : Type u} [Preorder B] (d : B) :
    PointwiseMonotoneM1 (listHead d) := by
  intro _ _ h; cases h with | nil => exact le_rfl | cons hxy _ => exact hxy

/-- `listHead d` satisfies `StrictlyMonotoneM2On` on nonempty lists (`{xs : List B | xs ≠ []}`). -/
theorem strictlyMonotoneM2On_listHead {B : Type u} [Preorder B] (d : B) :
    StrictlyMonotoneM2On {xs : List B | xs ≠ []} (listHead d) :=
  fun _ hxs _ hys hdom ↦ hdom _ (listHead_mem d hxs) _ (listHead_mem d hys)

/-- Soundness of `minU (listHead d)` whenever all reachable lists are nonempty. -/
theorem minUSpec31_listHead {A : Type*} {B : Type u} [LinearOrder B] (d : B)
    {f : A → List B} {as : Finset A} (hf : ∀ a ∈ as, f a ≠ []) :
    MinUSpec31 (listHead d) f as :=
  minUSpec31_of_strictlyMonotoneM2On (strictlyMonotoneM2On_listHead d) hf

/-- `listBest d` satisfies `PointwiseMonotoneM1`. -/
theorem pointwiseMonotoneM1_listBest {B : Type u} [LinearOrder B] (d : B) :
    PointwiseMonotoneM1 (listBest d) := by
  intro _ _ h
  cases h with
  | nil => exact le_rfl
  | @cons x y xs' ys' hxy htl =>
    have hmem : listBest d (y :: ys') ∈ y :: ys' := listBest_mem d (List.cons_ne_nil y ys')
    rcases forall₂_exists_left (List.Forall₂.cons hxy htl) hmem with ⟨z, hz, hzy⟩
    exact (listBest_le d z hz).trans hzy

/-- `listBest d` satisfies `StrictlyMonotoneM2On` on nonempty lists (`{xs : List B | xs ≠ []}`). -/
theorem strictlyMonotoneM2On_listBest {B : Type u} [LinearOrder B] (d : B) :
    StrictlyMonotoneM2On {xs : List B | xs ≠ []} (listBest d) :=
  fun _ hxs _ hys hdom ↦ hdom _ (listBest_mem d hxs) _ (listBest_mem d hys)

/-- Soundness of `minU (listBest d)` whenever all reachable lists are nonempty. -/
theorem minUSpec31_listBest {A : Type*} {B : Type u} [LinearOrder B] (d : B)
    {f : A → List B} {as : Finset A} (hf : ∀ a ∈ as, f a ≠ []) :
    MinUSpec31 (listBest d) f as :=
  minUSpec31_of_strictlyMonotoneM2On (strictlyMonotoneM2On_listBest d) hf

/-- `listWorst d` satisfies `PointwiseMonotoneM1`. -/
theorem pointwiseMonotoneM1_listWorst {B : Type u} [LinearOrder B] (d : B) :
    PointwiseMonotoneM1 (listWorst d) := by
  intro _ _ h
  cases h with
  | nil => exact le_rfl
  | @cons x y xs' ys' hxy htl =>
    have hmem : listWorst d (x :: xs') ∈ x :: xs' := listWorst_mem d (List.cons_ne_nil x xs')
    rcases forall₂_exists_left (List.Forall₂.cons hxy htl).flip hmem with ⟨z, hz, hxz⟩
    exact hxz.trans (le_listWorst d z hz)

/-- `listWorst d` satisfies `StrictlyMonotoneM2On` on nonempty lists (`{xs : List B | xs ≠ []}`). -/
theorem strictlyMonotoneM2On_listWorst {B : Type u} [LinearOrder B] (d : B) :
    StrictlyMonotoneM2On {xs : List B | xs ≠ []} (listWorst d) :=
  fun _ hxs _ hys hdom ↦ hdom _ (listWorst_mem d hxs) _ (listWorst_mem d hys)

/-- Soundness of `minU (listWorst d)` whenever all reachable lists are nonempty. -/
theorem minUSpec31_listWorst {A : Type*} {B : Type u} [LinearOrder B] (d : B)
    {f : A → List B} {as : Finset A} (hf : ∀ a ∈ as, f a ≠ []) :
    MinUSpec31 (listWorst d) f as :=
  minUSpec31_of_strictlyMonotoneM2On (strictlyMonotoneM2On_listWorst d) hf

/-- `listAverage` satisfies `PointwiseMonotoneM1` on `List ℝ`. -/
theorem pointwiseMonotoneM1_listAverage : PointwiseMonotoneM1 listAverage := by
  intro xs ys h
  rw [listAverage_def, listAverage_def, h.length_eq]
  exact div_le_div_of_nonneg_right h.sum_le_sum (Nat.cast_nonneg ys.length)

/-- `listAverage` satisfies `StrictlyMonotoneM2On` on nonempty lists (`{xs : List ℝ | xs ≠ []}`). -/
theorem strictlyMonotoneM2On_listAverage :
    StrictlyMonotoneM2On {xs : List ℝ | xs ≠ []} listAverage := by
  intro xs hxs ys hys hdom
  have hwb := (strictDom_list_iff_listWorst_lt_listBest 0 0 hxs hys).mp hdom
  exact (listAverage_le_listWorst hxs).trans_lt (hwb.trans_le (listBest_le_listAverage hys))

/-- Soundness of `minU listAverage` whenever all reachable lists are nonempty. -/
theorem minUSpec31_listAverage {A : Type*} [DecidableEq (List ℝ)]
    {f : A → List ℝ} {as : Finset A} (hf : ∀ a ∈ as, f a ≠ []) :
    MinUSpec31 listAverage f as :=
  minUSpec31_of_strictlyMonotoneM2On strictlyMonotoneM2On_listAverage hf

/-- `List.sum` satisfies `PointwiseMonotoneM1` on `List ℝ`. -/
theorem pointwiseMonotoneM1_list_sum_real : PointwiseMonotoneM1 (List.sum : List ℝ → ℝ) :=
  fun _ _ h ↦ h.sum_le_sum

/-- `List.sum` satisfies `PointwiseMonotoneM1` on `List ℤ`. -/
theorem pointwiseMonotoneM1_list_sum_int : PointwiseMonotoneM1 (List.sum : List ℤ → ℤ) :=
  fun _ _ h ↦ h.sum_le_sum

/-- Positive variable-length counterexample for `List.sum`: on nonempty lists with strictly
positive entries, `[2, 2]` strictly dominates `[3]`, yet `([2, 2] : List ℤ).sum = 4 > 3 = [3].sum`,
so `List.sum` fails `StrictlyMonotoneM2On` even on nonempty strictly positive lists. -/
theorem not_strictlyMonotoneM2On_list_sum_pos :
    ¬ StrictlyMonotoneM2On {xs : List ℤ | xs ≠ [] ∧ ∀ x ∈ xs, 0 < x}
        (List.sum : List ℤ → ℤ) := by
  intro hm2
  have h1 : ([2, 2] : List ℤ) ∈ {xs : List ℤ | xs ≠ [] ∧ ∀ x ∈ xs, 0 < x} := by decide
  have h2 : ([3] : List ℤ) ∈ {xs : List ℤ | xs ≠ [] ∧ ∀ x ∈ xs, 0 < x} := by decide
  have hdom : UncertaintyFunctor.strictDom ([2, 2] : List ℤ) [3] := by
    rw [strictDom_list_iff]; decide
  have hlt := hm2 [2, 2] h1 [3] h2 hdom
  norm_num at hlt

/-- Explicit violation of `MinUSpec31` by `List.sum` on nonempty strictly positive variable-length
lists: for `f 0 = [2, 2]` and `f 1 = [3]`, `minU List.sum f {0, 1} = {[3]}` even though
`[2, 2]` strictly dominates `[3]`. -/
theorem not_minUSpec31_list_sum_pos :
    let f : ℤ → List ℤ := fun n ↦ if n = 0 then [2, 2] else [3]
    (∀ a ∈ ({0, 1} : Finset ℤ), f a ≠ [] ∧ ∀ x ∈ f a, 0 < x) ∧
      minU List.sum f ({0, 1} : Finset ℤ) = {[3]} ∧
      ¬ MinUSpec31 List.sum f ({0, 1} : Finset ℤ) := by
  intro f
  have hf : ∀ a ∈ ({0, 1} : Finset ℤ), f a ≠ [] ∧ ∀ x ∈ f a, 0 < x := by decide
  have hmin : minU List.sum f ({0, 1} : Finset ℤ) = {[3]} := by decide
  refine ⟨hf, hmin, ?_⟩
  rw [minUSpec31_iff]
  intro hspec
  have hdom : UncertaintyFunctor.strictDom (f 0) [3] := by
    change UncertaintyFunctor.strictDom ([2, 2] : List ℤ) [3]
    rw [strictDom_list_iff]; decide
  exact hspec 0 (by simp) [3] (by rw [hmin]; simp) hdom

/-- Negative variable-length counterexample for `List.sum`: `[-2]` strictly dominates `[-1, -1]`,
yet `([-2] : List ℤ).sum = -2 = ([-1, -1] : List ℤ).sum`. -/
theorem not_strictlyMonotoneM2On_list_sum_neg :
    UncertaintyFunctor.strictDom ([-2] : List ℤ) [-1, -1] ∧
      ([-2] : List ℤ).sum = ([-1, -1] : List ℤ).sum ∧
      ¬ StrictlyMonotoneM2On {xs : List ℤ | xs ≠ []} (List.sum : List ℤ → ℤ) := by
  refine ⟨by rw [strictDom_list_iff]; decide, by decide, fun hm2 ↦ ?_⟩
  have hdom : UncertaintyFunctor.strictDom ([-2] : List ℤ) [-1, -1] := by
    rw [strictDom_list_iff]; decide
  have hlt := hm2 [-2] (by simp) [-1, -1] (by simp) hdom
  norm_num at hlt

/-- Repaired strict monotonicity of `List.sum` on equal-length (same-shape) nonempty lists. -/
theorem list_sum_lt_of_strictDom_of_sameShape {B : Type u} [AddCommMonoid B] [LinearOrder B]
    [IsOrderedCancelAddMonoid B] {xs ys : List B} (hxs : xs ≠ [])
    (hshape : UncertaintyFunctor.sameShape xs ys) (hdom : UncertaintyFunctor.strictDom xs ys) :
    xs.sum < ys.sum := by
  rw [sameShape_list_iff] at hshape
  rw [strictDom_list_iff] at hdom
  induction xs generalizing ys with
  | nil => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => simp at hshape
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hshape
      simp only [List.sum_cons]
      have hxy : x < y := hdom x List.mem_cons_self y List.mem_cons_self
      cases xs with
      | nil =>
        have hys : ys = [] := List.eq_nil_of_length_eq_zero hshape.symm
        subst hys; simpa using hxy
      | cons x' xs' =>
        exact add_lt_add hxy (ih (List.cons_ne_nil x' xs') hshape
          (fun a ha b hb ↦ hdom a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem y hb)))

/-- On fixed-length nonempty lists `{xs : List B | xs.length = n + 1}`, `List.sum` satisfies
`StrictlyMonotoneM2On`. -/
theorem strictlyMonotoneM2On_list_sum_fixedLength {B : Type u} [AddCommMonoid B] [LinearOrder B]
    [IsOrderedCancelAddMonoid B] (n : ℕ) :
    StrictlyMonotoneM2On {xs : List B | xs.length = n + 1} (List.sum : List B → B) := by
  intro xs hxs ys hys hdom
  rw [Set.mem_ofPred_eq] at hxs hys
  have hne : xs ≠ [] := List.ne_nil_of_length_pos (by omega)
  exact list_sum_lt_of_strictDom_of_sameShape hne (hxs.trans hys.symm) hdom

/-- Repaired strict monotonicity of `List.sum` on variable-length nonempty lists when outcomes are
nonnegative and list length does not decrease (`xs.length ≤ ys.length`). -/
theorem list_sum_lt_of_strictDom_of_length_le_of_nonneg {B : Type u} [AddCommMonoid B]
    [LinearOrder B] [IsOrderedCancelAddMonoid B] {xs ys : List B} (hxs : xs ≠ [])
    (hlen : xs.length ≤ ys.length) (hnonneg : ∀ y ∈ ys, 0 ≤ y)
    (hdom : UncertaintyFunctor.strictDom xs ys) :
    xs.sum < ys.sum := by
  have htake_len : (ys.take xs.length).length = xs.length := List.length_take_of_le hlen
  have hdom_take : UncertaintyFunctor.strictDom xs (ys.take xs.length) := by
    rw [strictDom_list_iff] at hdom ⊢
    exact fun x hx y hy ↦ hdom x hx y (List.mem_of_mem_take hy)
  have hlt_take : xs.sum < (ys.take xs.length).sum :=
    list_sum_lt_of_strictDom_of_sameShape hxs htake_len.symm hdom_take
  have hdrop_nonneg : 0 ≤ (ys.drop xs.length).sum :=
    List.sum_nonneg (fun y hy ↦ hnonneg y (List.mem_of_mem_drop hy))
  calc
    xs.sum < (ys.take xs.length).sum + 0 := by simpa using hlt_take
    _ ≤ (ys.take xs.length).sum + (ys.drop xs.length).sum := add_le_add_right hdrop_nonneg _
    _ = ys.sum := by rw [← List.sum_append, List.take_append_drop]

end ListTestingAndMeasures

/-! ### Generic uncertainty functor operations from equality-preserving and zippable functors -/

section GenericUncertaintyFunctors

/-- Constructive preservation of decidable equality by a type constructor `F : Type u → Type u`:
whenever `A` has decidable equality, `F A` has decidable equality. -/
class PresDecEq (F : Type u → Type u) where
  /-- Witness that decidable equality on `A` lifts to `F A`. -/
  presDecEq : ∀ (A : Type u) [DecidableEq A], DecidableEq (F A)

/-- `Id` preserves decidable equality. -/
instance instPresDecEqId : PresDecEq Id where presDecEq _ inst := inst

/-- `Option` preserves decidable equality. -/
instance instPresDecEqOption : PresDecEq Option where presDecEq _ _ := inferInstance

/-- `List` preserves decidable equality. -/
instance instPresDecEqList : PresDecEq List where presDecEq _ _ := inferInstance

/-- Fixed-length vector functors `Fin n → ·` preserve decidable equality. -/
instance instPresDecEqPiFin (n : ℕ) : PresDecEq (fun A : Type u ↦ Fin n → A) where
  presDecEq _ _ := inferInstance

/-- A functor `F : Type u → Type u` equipped with a polymorphic `fzip` combinator pairing two
structures `F A` and `F B` into `F (A × B)`. -/
class ZippableFunctor (F : Type u → Type u) extends Functor F where
  /-- Polymorphic zipping combinator on `F`. -/
  fzip : ∀ {A B : Type u}, F A → F B → F (A × B)

/-- `ZippableFunctor` instance for `Id`. -/
instance instZippableFunctorId : ZippableFunctor Id where
  toFunctor := inferInstance
  fzip a b := (a, b)

/-- `ZippableFunctor` instance for `Option`. -/
instance instZippableFunctorOption : ZippableFunctor Option where
  toFunctor := inferInstance
  fzip | some a, some b => some (a, b) | _, _ => none

/-- `ZippableFunctor` instance for `List` via `List.zip`. -/
instance instZippableFunctorList : ZippableFunctor List where
  toFunctor := inferInstance
  fzip := List.zip

/-- `ZippableFunctor` instance for fixed-length vector functors `Fin n → ·`. -/
instance instZippableFunctorPiFin (n : ℕ) : ZippableFunctor (fun A : Type u ↦ Fin n → A) where
  map g v i := g (v i)
  fzip v₁ v₂ i := (v₁ i, v₂ i)

/-- Generic shape projection mapping every element of `fa : F A` to `PUnit.unit`. -/
def genericShape {F : Type u → Type u} [Functor F] {A : Type u} (fa : F A) : F PUnit :=
  Function.const A PUnit.unit <$> fa

theorem genericShape_def {F : Type u → Type u} [Functor F] {A : Type u} (fa : F A) :
    genericShape fa = (Function.const A PUnit.unit <$> fa) := rfl

/-- Generic `Bool`-valued shape-equality test on `F` induced by `PresDecEq F`. -/
def genericSameShape {F : Type u → Type u} [Functor F] [PresDecEq F] {A : Type u}
    (fa fb : F A) : Bool :=
  @decide (genericShape fa = genericShape fb)
    (PresDecEq.presDecEq PUnit (genericShape fa) (genericShape fb))

theorem genericSameShape_def {F : Type u → Type u} [Functor F] [PresDecEq F] {A : Type u}
    (fa fb : F A) :
    genericSameShape fa fb =
      @decide (genericShape fa = genericShape fb)
        (PresDecEq.presDecEq PUnit (genericShape fa) (genericShape fb)) := rfl

@[simp, grind =] theorem genericSameShape_eq_true_iff {F : Type u → Type u} [Functor F]
    [PresDecEq F] {A : Type u} {fa fb : F A} :
    genericSameShape fa fb = true ↔ genericShape fa = genericShape fb :=
  @decide_eq_true_iff _ (PresDecEq.presDecEq PUnit (genericShape fa) (genericShape fb))

/-- For any lawful functor `F`, `genericShape` is invariant under `Functor.map`. -/
@[simp] theorem genericShape_map {F : Type u → Type u} [Functor F] [LawfulFunctor F] {A B : Type u}
    (g : A → B) (fa : F A) : genericShape (g <$> fa) = genericShape fa := by
  rw [genericShape_def, genericShape_def, ← LawfulFunctor.comp_map]; rfl

/-- Generic membership test on `F : Type → Type` induced by `Functor F` and `PresDecEq F`. -/
def genericElem {F : Type → Type} [Functor F] [PresDecEq F] {A : Type} [DecidableEq A]
    (a : A) (fa : F A) : Bool :=
  !@decide (((a == ·) <$> fa) = (Function.const A false <$> fa))
    (PresDecEq.presDecEq Bool ((a == ·) <$> fa) (Function.const A false <$> fa))

theorem genericElem_def {F : Type → Type} [Functor F] [PresDecEq F] {A : Type} [DecidableEq A]
    (a : A) (fa : F A) :
    genericElem a fa =
      !@decide (((a == ·) <$> fa) = (Function.const A false <$> fa))
        (PresDecEq.presDecEq Bool ((a == ·) <$> fa) (Function.const A false <$> fa)) := rfl

@[simp, grind =] theorem genericElem_eq_true_iff {F : Type → Type} [Functor F] [PresDecEq F]
    {A : Type} [DecidableEq A] {a : A} {fa : F A} :
    genericElem a fa = true ↔ ((a == ·) <$> fa) ≠ (Function.const A false <$> fa) := by
  rw [genericElem_def, Bool.not_eq_true',
    @decide_eq_false_iff_not _ (PresDecEq.presDecEq Bool _ _)]

/-- Generic universal quantifier on `F Bool` induced by `Functor F` and `PresDecEq F`. -/
def genericAll {F : Type → Type} [Functor F] [PresDecEq F] (fb : F Bool) : Bool :=
  @decide (fb = (Function.const Bool true <$> fb))
    (PresDecEq.presDecEq Bool fb (Function.const Bool true <$> fb))

theorem genericAll_def {F : Type → Type} [Functor F] [PresDecEq F] (fb : F Bool) :
    genericAll fb =
      @decide (fb = (Function.const Bool true <$> fb))
        (PresDecEq.presDecEq Bool fb (Function.const Bool true <$> fb)) := rfl

@[simp, grind =] theorem genericAll_eq_true_iff {F : Type → Type} [Functor F] [PresDecEq F]
    {fb : F Bool} : genericAll fb = true ↔ fb = (Function.const Bool true <$> fb) :=
  @decide_eq_true_iff _ (PresDecEq.presDecEq Bool fb (Function.const Bool true <$> fb))

/-- Generic existential quantifier on `F Bool` induced by `Functor F` and `PresDecEq F`. -/
def genericAny {F : Type → Type} [Functor F] [PresDecEq F] (fb : F Bool) : Bool :=
  !@decide (fb = (Function.const Bool false <$> fb))
    (PresDecEq.presDecEq Bool fb (Function.const Bool false <$> fb))

theorem genericAny_def {F : Type → Type} [Functor F] [PresDecEq F] (fb : F Bool) :
    genericAny fb =
      !@decide (fb = (Function.const Bool false <$> fb))
        (PresDecEq.presDecEq Bool fb (Function.const Bool false <$> fb)) := rfl

@[simp, grind =] theorem genericAny_eq_true_iff {F : Type → Type} [Functor F] [PresDecEq F]
    {fb : F Bool} : genericAny fb = true ↔ fb ≠ (Function.const Bool false <$> fb) := by
  rw [genericAny_def, Bool.not_eq_true',
    @decide_eq_false_iff_not _ (PresDecEq.presDecEq Bool _ _)]

/-- For every lawful functor `F` preserving decidable equality, `genericElem a fa` equals
`genericAny ((a == ·) <$> fa)`. -/
theorem genericElem_eq_genericAny_map {F : Type → Type} [Functor F] [LawfulFunctor F] [PresDecEq F]
    {A : Type} [DecidableEq A] (a : A) (fa : F A) :
    genericElem a fa = genericAny ((a == ·) <$> fa) := by
  apply Bool.eq_iff_iff.mpr
  rw [genericElem_eq_true_iff, genericAny_eq_true_iff, ← LawfulFunctor.comp_map]; rfl

/-- De Morgan duality between `genericAny` and `genericAll` for any lawful functor `F` preserving
decidable equality. -/
theorem genericAny_eq_not_genericAll_map_not {F : Type → Type} [Functor F] [LawfulFunctor F]
    [PresDecEq F] (fb : F Bool) :
    genericAny fb = !genericAll ((! ·) <$> fb) := by
  apply Bool.eq_iff_iff.mpr
  rw [genericAny_eq_true_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ne_eq,
    genericAll_eq_true_iff, ← LawfulFunctor.comp_map]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, ← LawfulFunctor.comp_map, ← LawfulFunctor.comp_map]; rfl
  · have hmap := congrArg (fun x : F Bool ↦ (! ·) <$> x) h
    rw [← LawfulFunctor.comp_map, ← LawfulFunctor.comp_map] at hmap
    have hnot : ((fun x : Bool ↦ !x) ∘ fun x : Bool ↦ !x) = id := by funext b; cases b <;> rfl
    have hconst :
        ((fun x : Bool ↦ !x) ∘ (Function.const Bool true ∘ fun x : Bool ↦ !x)) =
          Function.const Bool false := rfl
    rw [hnot, LawfulFunctor.id_map, hconst] at hmap
    exact hmap

/-- Generic `Bool`-valued strict dominance test induced by `genericAll` and `Functor.map`. -/
def genericStrictDom {F : Type → Type} [Functor F] [PresDecEq F] {B : Type} [Preorder B]
    [DecidableLT B] (ub₁ ub₂ : F B) : Bool :=
  genericAll ((fun x ↦ genericAll ((fun y ↦ decide (x < y)) <$> ub₂)) <$> ub₁)

theorem genericStrictDom_def {F : Type → Type} [Functor F] [PresDecEq F] {B : Type} [Preorder B]
    [DecidableLT B] (ub₁ ub₂ : F B) :
    genericStrictDom ub₁ ub₂ =
      genericAll ((fun x ↦ genericAll ((fun y ↦ decide (x < y)) <$> ub₂)) <$> ub₁) := rfl

/-- Generic `Bool`-valued pointwise order test induced by `genericSameShape`, `fzip`, and
`genericAll`. -/
def genericPointwiseLe {F : Type → Type} [ZippableFunctor F] [PresDecEq F] {B : Type} [Preorder B]
    [DecidableLE B] (ub₁ ub₂ : F B) : Bool :=
  genericSameShape ub₁ ub₂ &&
    genericAll ((fun p : B × B ↦ decide (p.1 ≤ p.2)) <$> ZippableFunctor.fzip ub₁ ub₂)

theorem genericPointwiseLe_def {F : Type → Type} [ZippableFunctor F] [PresDecEq F] {B : Type}
    [Preorder B] [DecidableLE B] (ub₁ ub₂ : F B) :
    genericPointwiseLe ub₁ ub₂ =
      (genericSameShape ub₁ ub₂ &&
        genericAll ((fun p : B × B ↦ decide (p.1 ≤ p.2)) <$> ZippableFunctor.fzip ub₁ ub₂)) := rfl

/-! #### Equivalence of generic operations with concrete `List`, `Option`, and `Fin n → ·` APIs -/

/-- On `List`, `genericSameShape xs ys = true` holds iff `xs.length = ys.length`. -/
theorem genericSameShape_list_iff {A : Type u} {xs ys : List A} :
    genericSameShape xs ys = true ↔ UncertaintyFunctor.sameShape xs ys := by
  rw [genericSameShape_eq_true_iff, sameShape_list_iff, genericShape_def, genericShape_def]
  change xs.map (Function.const A PUnit.unit) = ys.map (Function.const A PUnit.unit) ↔
    xs.length = ys.length
  rw [List.map_const, List.map_const, List.replicate_inj]; simp

/-- On `List`, `genericAll bs = true` holds iff every element of `bs` equals `true`. -/
theorem genericAll_list_iff {bs : List Bool} : genericAll bs = true ↔ ∀ b ∈ bs, b = true := by
  rw [genericAll_eq_true_iff]
  change bs = bs.map (Function.const Bool true) ↔ ∀ b ∈ bs, b = true
  induction bs with
  | nil => simp
  | cons b tl ih =>
    simp only [List.map_cons, Function.const_apply, List.cons.injEq, List.mem_cons,
      forall_eq_or_imp, ih]

/-- On `List`, `genericAll bs` coincides with `bs.all id`. -/
theorem genericAll_list_eq_all (bs : List Bool) : genericAll bs = bs.all id := by
  apply Bool.eq_iff_iff.mpr; rw [genericAll_list_iff, List.all_eq_true]; rfl

/-- On `List`, `genericAny bs = true` holds iff `true ∈ bs`. -/
theorem genericAny_list_iff {bs : List Bool} : genericAny bs = true ↔ ∃ b ∈ bs, b = true := by
  rw [genericAny_eq_not_genericAll_map_not]
  change (!genericAll (bs.map (! ·))) = true ↔ ∃ b ∈ bs, b = true
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, genericAll_list_iff]; simp

/-- On `List`, `genericAny bs` coincides with `bs.any id`. -/
theorem genericAny_list_eq_any (bs : List Bool) : genericAny bs = bs.any id := by
  apply Bool.eq_iff_iff.mpr; rw [genericAny_list_iff, List.any_eq_true]; rfl

/-- On `List`, `genericElem a xs = true` holds iff `a ∈ xs`. -/
theorem genericElem_list_iff {A : Type} [DecidableEq A] {a : A} {xs : List A} :
    genericElem a xs = true ↔ a ∈ xs := by
  rw [genericElem_eq_genericAny_map, genericAny_list_iff]
  change (∃ b ∈ xs.map (a == ·), b = true) ↔ a ∈ xs
  simp only [List.mem_map, beq_iff_eq, exists_eq_right]
  exact ⟨fun ⟨x, hx, hax⟩ ↦ hax ▸ hx, fun ha ↦ ⟨a, ha, rfl⟩⟩

/-- On `List`, `genericStrictDom xs ys = true` decides `UncertaintyFunctor.strictDom xs ys`. -/
theorem genericStrictDom_list_iff {B : Type} [Preorder B] [DecidableLT B] {xs ys : List B} :
    genericStrictDom xs ys = true ↔ UncertaintyFunctor.strictDom xs ys := by
  rw [genericStrictDom_def, genericAll_list_iff, strictDom_list_iff]
  change (∀ b ∈ xs.map (fun x ↦ genericAll (ys.map (fun y ↦ decide (x < y)))), b = true) ↔
    ∀ x ∈ xs, ∀ y ∈ ys, x < y
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    genericAll_list_iff, decide_eq_true_eq]

/-- On `List`, `genericPointwiseLe xs ys = true` decides `UncertaintyFunctor.pointwiseLe xs ys`. -/
theorem genericPointwiseLe_list_iff {B : Type} [Preorder B] [DecidableLE B] {xs ys : List B} :
    genericPointwiseLe xs ys = true ↔ UncertaintyFunctor.pointwiseLe xs ys := by
  rw [genericPointwiseLe_def, Bool.and_eq_true, genericSameShape_list_iff, sameShape_list_iff,
    genericAll_list_iff, pointwiseLe_list_iff_length_and_zip]
  change (xs.length = ys.length ∧
      ∀ b ∈ (xs.zip ys).map (fun p : B × B ↦ decide (p.1 ≤ p.2)), b = true) ↔
    xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, p.1 ≤ p.2
  simp

/-- On `Option`, `genericSameShape o₁ o₂ = true` decides `UncertaintyFunctor.sameShape o₁ o₂`. -/
theorem genericSameShape_option_iff {A : Type u} {o₁ o₂ : Option A} :
    genericSameShape o₁ o₂ = true ↔ UncertaintyFunctor.sameShape o₁ o₂ := by
  cases o₁ <;> cases o₂ <;> simp [genericShape]

/-- On `Option`, `genericAll ob = true` holds iff every element in `ob` equals `true`. -/
theorem genericAll_option_iff {ob : Option Bool} :
    genericAll ob = true ↔ ∀ b ∈ ob, b = true := by cases ob <;> simp

/-- On `Option`, `genericAny ob = true` holds iff `ob` contains `true`. -/
theorem genericAny_option_iff {ob : Option Bool} :
    genericAny ob = true ↔ ∃ b ∈ ob, b = true := by cases ob <;> simp

/-- On `Option`, `genericElem a o = true` holds iff `a ∈ o`. -/
theorem genericElem_option_iff {A : Type} [DecidableEq A] {a : A} {o : Option A} :
    genericElem a o = true ↔ a ∈ o := by
  cases o with
  | none => simp
  | some x =>
    simp only [genericElem_eq_true_iff, Option.map_eq_map, Option.map_some, Function.const_apply,
      ne_eq, Option.some.injEq, Bool.not_eq_false, beq_iff_eq, Option.mem_def]
    exact eq_comm

/-- On `Option`, `genericStrictDom o₁ o₂ = true` decides `UncertaintyFunctor.strictDom o₁ o₂`. -/
theorem genericStrictDom_option_iff {B : Type} [Preorder B] [DecidableLT B] {o₁ o₂ : Option B} :
    genericStrictDom o₁ o₂ = true ↔ UncertaintyFunctor.strictDom o₁ o₂ := by
  cases o₁ <;> cases o₂ <;> simp [genericStrictDom]

/-- On `Option`, `genericPointwiseLe o₁ o₂ = true` decides `UncertaintyFunctor.pointwiseLe o₁ o₂`.
-/
theorem genericPointwiseLe_option_iff {B : Type} [Preorder B] [DecidableLE B] {o₁ o₂ : Option B} :
    genericPointwiseLe o₁ o₂ = true ↔ UncertaintyFunctor.pointwiseLe o₁ o₂ := by
  cases o₁ <;> cases o₂ <;> simp [genericPointwiseLe, ZippableFunctor.fzip, genericShape]

/-- On `Fin n → ·`, `genericSameShape v₁ v₂` always evaluates to `true`. -/
@[simp] theorem genericSameShape_piFin {n : ℕ} {A : Type u} (v₁ v₂ : Fin n → A) :
    genericSameShape (F := fun A ↦ Fin n → A) v₁ v₂ = true := by
  rw [genericSameShape_eq_true_iff]; rfl

/-- On `Fin n → ·`, `genericAll vb = true` holds iff `∀ i, vb i = true`. -/
theorem genericAll_piFin_iff {n : ℕ} {vb : Fin n → Bool} :
    genericAll (F := fun A ↦ Fin n → A) vb = true ↔ ∀ i : Fin n, vb i = true := by
  rw [genericAll_eq_true_iff]; exact funext_iff

/-- On `Fin n → ·`, `genericAny vb = true` holds iff `∃ i, vb i = true`. -/
theorem genericAny_piFin_iff {n : ℕ} {vb : Fin n → Bool} :
    genericAny (F := fun A ↦ Fin n → A) vb = true ↔ ∃ i : Fin n, vb i = true := by
  rw [genericAny_eq_true_iff, ne_eq, funext_iff]
  push Not
  change (∃ i : Fin n, vb i ≠ false) ↔ ∃ i : Fin n, vb i = true
  simp

/-- On `Fin n → ·`, `genericElem a v = true` holds iff `∃ i, v i = a`. -/
theorem genericElem_piFin_iff {n : ℕ} {A : Type} [DecidableEq A] {a : A} {v : Fin n → A} :
    genericElem (F := fun A ↦ Fin n → A) a v = true ↔ ∃ i : Fin n, v i = a := by
  rw [genericElem_eq_true_iff, ne_eq, funext_iff]
  push Not
  change (∃ i : Fin n, (a == v i) ≠ false) ↔ ∃ i : Fin n, v i = a
  simp only [ne_eq, Bool.not_eq_false, beq_iff_eq]
  exact exists_congr fun _ ↦ eq_comm

/-- On `Fin n → ·`, `genericStrictDom v₁ v₂ = true` decides `UncertaintyFunctor.strictDom v₁ v₂`.
-/
theorem genericStrictDom_piFin_iff {n : ℕ} {B : Type} [Preorder B] [DecidableLT B]
    {v₁ v₂ : Fin n → B} :
    genericStrictDom (F := fun A ↦ Fin n → A) v₁ v₂ = true ↔
      UncertaintyFunctor.strictDom (U := fun A ↦ Fin n → A) v₁ v₂ := by
  rw [genericStrictDom_def, genericAll_piFin_iff, strictDom_piFin_iff]
  change (∀ i : Fin n, genericAll (F := fun A ↦ Fin n → A) (fun j ↦ decide (v₁ i < v₂ j)) = true) ↔
    ∀ i j : Fin n, v₁ i < v₂ j
  simp only [genericAll_piFin_iff, decide_eq_true_eq]

/-- On `Fin n → ·`, `genericPointwiseLe v₁ v₂ = true` decides
`UncertaintyFunctor.pointwiseLe v₁ v₂`. -/
theorem genericPointwiseLe_piFin_iff {n : ℕ} {B : Type} [Preorder B] [DecidableLE B]
    {v₁ v₂ : Fin n → B} :
    genericPointwiseLe (F := fun A ↦ Fin n → A) v₁ v₂ = true ↔
      UncertaintyFunctor.pointwiseLe (U := fun A ↦ Fin n → A) v₁ v₂ := by
  rw [genericPointwiseLe_def, genericSameShape_piFin, Bool.true_and, genericAll_piFin_iff,
    pointwiseLe_piFin_iff]
  change (∀ i : Fin n, decide (v₁ i ≤ v₂ i) = true) ↔ ∀ i : Fin n, v₁ i ≤ v₂ i
  simp

end GenericUncertaintyFunctors

end Papers.arxiv_2503_18561
