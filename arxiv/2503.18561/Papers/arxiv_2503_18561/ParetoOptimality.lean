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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Antichain

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/-!
# Totally Ordered Minimization Baseline and Abstract Pareto Optimality

This module formalizes the totally ordered finite minimization baseline and the abstract theory and
incremental thinning algorithms of Pareto optimality from Patrik Jansson, Nicola Botta, and Tim
Richter, *Optimization under uncertainty: understanding orders and testing programs with
specifications* (`arXiv:2503.18561`), under standard Lean axioms.

## Main declarations

- **Totally ordered baseline (`Finset` and `List`)**:
  `finMin`, `argmin`, `argmin_eq_filter_finMin`, `image_argmin_eq_singleton`, `finMin_le`,
  `eq_finMin_of_mem_argmin`, `mem_argmin_of_eq_finMin`, `eq_finMin_and_argmin_of_spec`, `listMin`,
  `listArgmin`, `listMin_le`, `eq_listMin_of_mem_listArgmin`, `mem_listArgmin_of_eq_listMin`,
  `listMin_eq_finMin`, `listArgmin_toFinset`.
- **Dominance, indifference, lifted dominance, and Pareto optimality**:
  `Indiff`, `IsIndiffSet`, `IsIndiff`, `IsIndiffList`, `isIndiffSet_iff_isAntichain`,
  `indiff_refl_iff`, `SetDominatesElemSet`, `SetDominatesSet`, `SetDominatesElem`, `SetDominates`,
  `ListDominatesElem`, `ListDominates`, `IsParetoOptOfSet`, `IsParetoOptOf`, `IsParetoOptOfList`.
- **Uniqueness, minimal-elements characterization, and `paretoOpt`**:
  `eq_minimalSet_of_isParetoOptOfSet`, `isParetoOptOfSet_unique`,
  `not_exists_isParetoOptOfSet_int_univ`, `paretoOpt`, `paretoOpt_isParetoOptOf`,
  `isParetoOptOf_iff_eq_paretoOpt`, `paretoOpt_nonempty`.
- **Incremental thinning fold (`bump`, `listParetoOpt`, `merge`)**:
  `bump`, `bump_subset_cons`, `bump_isIndiffList`, `bump_dominates`, `bump_nodup`, `bump_toFinset`,
  `mem_bump_iff`, `listParetoOpt`, `listParetoOpt_isParetoOptOfList`, `listParetoOpt_toFinset`,
  `mem_listParetoOpt_iff`, `merge`, `merge_isParetoOptOfList`,
  `listParetoOpt_append_toFinset_eq_merge`, `listParetoOpt_append_perm_merge`, `paretoOpt_union`.
- **Planar configuration and non-transitivity of indifference**:
  `figP1`–`figQ3`, `figFront`, `figAll`, `figFront_isParetoOptOf_figAll`,
  `not_isTrans_indiff_real2`, `not_isTrans_indiff_int2`.

## Source correspondence

- Section 1:
  - Baseline declarations and image/subset conditions (lines 575–584, 607, 1677): `finMin`,
    `argmin`, `finMin_mem_image`, `argmin_subset`, `argmin_nonempty`, `image_argmin_eq_singleton`.
  - Specification clauses `\label{eq1.1}`, `\label{eq1.3}` and uniqueness
    (lines 586–600): `finMin_le`, `eq_finMin_of_mem_argmin`, `mem_argmin_of_eq_finMin`,
    `eq_finMin_and_argmin_of_spec`.
  - List implementations and executable properties `prop_{1.1}`–`prop_{1.3}` (lines 652–715):
    `listMin`, `listArgmin`, `argmin_eq_filter_finMin`, `listMin_le`,
    `eq_listMin_of_mem_listArgmin`, `mem_listArgmin_of_eq_listMin`, `listMin_eq_finMin`,
    `listArgmin_toFinset`.
- Section 2.1:
  - Indifference, tolerance, and antichains (lines 1002–1012, 1386–1397): `Indiff`, `IsIndiffSet`,
    `IsIndiff`, `IsIndiffList`, `isIndiffSet_iff_isAntichain`, `indiff_refl`, `Indiff.symm`,
    `indiff_refl_iff`, `not_isTrans_indiff_int2` (`testNotTransitive`), `not_isTrans_indiff_real2`.
  - Figure 1 (`\label{fig:Front}`, lines 1006–1008, 1028–1076): `figP1`–`figP4`, `figQ1`–`figQ3`,
    pairwise dominance and indifference theorems, `figFront_isParetoOptOf_figAll`.
  - Lifted dominance `(≺̇)`, `(≺̈)` and Pareto optimal subsets (lines 1080–1148, 1164–1197):
    `SetDominatesElemSet`, `SetDominatesSet`, `SetDominatesElem`, `SetDominates`,
    `ListDominatesElem`, `ListDominates`, `IsParetoOptOfSet`, `IsParetoOptOf`, `IsParetoOptOfList`,
    `eq_minimalSet_of_isParetoOptOfSet`, `isParetoOptOfSet_unique`, `paretoOpt`,
    `paretoOpt_subset` (2.1), `paretoOpt_isIndiff` (2.2), `paretoOpt_dominates_sdiff` (2.3),
    `paretoOpt_isParetoOptOf`, `isParetoOptOf_iff_eq_paretoOpt`.
  - Incremental thinning `bump`, `listParetoOpt`, and `merge` (lines 1205–1385): `bump`,
    `bump_subset_cons` (`prop_{2.4}`), `bump_isIndiffList` (`prop_{2.5}`),
    `bump_dominates` (`prop_{2.6}`), `listParetoOpt`, `listParetoOpt_isParetoOptOfList`
    (`propParetoOpt`), `listParetoOpt_toFinset`, `merge`, `merge_isParetoOptOfList`,
    `listParetoOpt_append_toFinset_eq_merge`, `paretoOpt_union`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_18561

/-! ### Totally ordered baseline on finite sets -/

section FinsetBaseline

variable {A B : Type*} [LinearOrder B]

/-- Minimum objective value attained by `f : A → B` over a nonempty finite set `as : Finset A`. -/
def finMin (f : A → B) (as : Finset A) (hne : as.Nonempty) : B :=
  (as.image f).min' (hne.image f)

theorem finMin_def (f : A → B) (as : Finset A) (hne : as.Nonempty) :
    finMin f as hne = (as.image f).min' (hne.image f) := rfl

/-- Subset of elements in `as : Finset A` at which `f : A → B` attains a minimum over `as`. -/
def argmin (f : A → B) (as : Finset A) : Finset A :=
  as.filter (fun a ↦ ∀ a' ∈ as, f a ≤ f a')

theorem argmin_def (f : A → B) (as : Finset A) :
    argmin f as = as.filter (fun a ↦ ∀ a' ∈ as, f a ≤ f a') := rfl

@[simp, grind =]
theorem mem_argmin_iff {f : A → B} {as : Finset A} {a : A} :
    a ∈ argmin f as ↔ a ∈ as ∧ ∀ a' ∈ as, f a ≤ f a' := Finset.mem_filter

/-- The minimum value `finMin f as hne` belongs to the image `as.image f`. -/
theorem finMin_mem_image (f : A → B) {as : Finset A} (hne : as.Nonempty) :
    finMin f as hne ∈ as.image f := Finset.min'_mem (as.image f) (hne.image f)

/-- There exists an element in `as` at which `f` attains `finMin f as hne`. -/
theorem exists_mem_eq_finMin (f : A → B) {as : Finset A} (hne : as.Nonempty) :
    ∃ a ∈ as, f a = finMin f as hne := Finset.mem_image.mp (finMin_mem_image f hne)

/-- The minimizer set `argmin f as` is a subset of `as`. -/
theorem argmin_subset (f : A → B) (as : Finset A) : argmin f as ⊆ as := Finset.filter_subset _ as

/-- Lower-bound specification: `finMin f as hne` is less than or equal to `f a` for all `a ∈ as`. -/
theorem finMin_le (f : A → B) {as : Finset A} (hne : as.Nonempty) :
    ∀ a ∈ as, finMin f as hne ≤ f a :=
  fun a ha ↦ Finset.min'_le (as.image f) (f a) (Finset.mem_image_of_mem f ha)

@[simp]
theorem le_finMin_iff {f : A → B} {as : Finset A} (hne : as.Nonempty) {b : B} :
    b ≤ finMin f as hne ↔ ∀ a ∈ as, b ≤ f a := by
  rw [finMin_def, Finset.le_min'_iff]; simp

/-- Exact equality characterization of `finMin f as hne`. -/
theorem finMin_eq_iff {f : A → B} {as : Finset A} (hne : as.Nonempty) {m : B} :
    finMin f as hne = m ↔ m ∈ as.image f ∧ ∀ a ∈ as, m ≤ f a := by
  refine ⟨?_, fun ⟨hm, hle⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨finMin_mem_image f hne, finMin_le f hne⟩
  · rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
    exact le_antisymm (finMin_le f hne a ha) ((le_finMin_iff hne).mpr hle)

/-- Soundness of `argmin`: every `a ∈ argmin f as` attains the minimum value `finMin f as hne`. -/
theorem eq_finMin_of_mem_argmin (f : A → B) {as : Finset A} (hne : as.Nonempty) :
    ∀ a ∈ as, a ∈ argmin f as → f a = finMin f as hne := by
  intro a _ ha; rw [mem_argmin_iff] at ha
  exact le_antisymm ((le_finMin_iff hne).mpr ha.2) (finMin_le f hne a ha.1)

/-- Completeness of `argmin`: every `a ∈ as` with `f a = finMin f as hne` belongs to `argmin f as`.
-/
theorem mem_argmin_of_eq_finMin (f : A → B) {as : Finset A} (hne : as.Nonempty) :
    ∀ a ∈ as, f a = finMin f as hne → a ∈ argmin f as := by
  intro a ha hfa; rw [mem_argmin_iff]
  exact ⟨ha, fun a' ha' ↦ hfa.le.trans (finMin_le f hne a' ha')⟩

/-- On a nonempty finite set `as`, membership in `argmin f as` is equivalent to `a ∈ as` and
`f a = finMin f as hne`. -/
theorem mem_argmin_iff_eq_finMin (f : A → B) {as : Finset A} (hne : as.Nonempty) {a : A} :
    a ∈ argmin f as ↔ a ∈ as ∧ f a = finMin f as hne :=
  ⟨fun ha ↦ ⟨argmin_subset f as ha, eq_finMin_of_mem_argmin f hne a (argmin_subset f as ha) ha⟩,
    fun ⟨ha, hfa⟩ ↦ mem_argmin_of_eq_finMin f hne a ha hfa⟩

/-- Filter representation of `argmin f as` via equality with `finMin f as hne`. -/
theorem argmin_eq_filter_finMin (f : A → B) {as : Finset A} (hne : as.Nonempty) :
    argmin f as = as.filter (fun a ↦ f a = finMin f as hne) := by
  ext a; rw [mem_argmin_iff_eq_finMin f hne, Finset.mem_filter]

@[simp] theorem argmin_empty (f : A → B) : argmin f ∅ = ∅ := by simp [argmin_def]

@[simp] theorem argmin_singleton (f : A → B) (a : A) : argmin f {a} = {a} := by
  ext x; simp +contextual

@[simp] theorem finMin_singleton (f : A → B) (a : A) :
    finMin f {a} (Finset.singleton_nonempty a) = f a := by simp [finMin_def]

@[simp] theorem argmin_const (b : B) (as : Finset A) : argmin (fun _ ↦ b) as = as := by ext a; simp

/-- Over any nonempty finite set `as`, `argmin f as` is nonempty. -/
theorem argmin_nonempty (f : A → B) {as : Finset A} (hne : as.Nonempty) :
    (argmin f as).Nonempty := by
  obtain ⟨a, ha, hfa⟩ := exists_mem_eq_finMin f hne
  exact ⟨a, mem_argmin_of_eq_finMin f hne a ha hfa⟩

@[simp] theorem argmin_nonempty_iff {f : A → B} {as : Finset A} :
    (argmin f as).Nonempty ↔ as.Nonempty :=
  ⟨fun h ↦ h.mono (argmin_subset f as), argmin_nonempty f⟩

/-- The image of `argmin f as` under `f` is the singleton `{finMin f as hne}`. -/
theorem image_argmin_eq_singleton (f : A → B) {as : Finset A} (hne : as.Nonempty) :
    (argmin f as).image f = {finMin f as hne} := by
  ext b
  simp only [Finset.mem_image, mem_argmin_iff_eq_finMin f hne, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ⟨_, hfa⟩, rfl⟩; exact hfa
  · rintro rfl
    obtain ⟨a, ha, hfa⟩ := exists_mem_eq_finMin f hne
    exact ⟨a, ⟨ha, hfa⟩, hfa⟩

/-- Uniqueness of the minimum value and minimizer set: any pair `(m, s)` satisfying
`m ∈ as.image f`, `s ⊆ as`, and the three minimization clauses equals
`(finMin f as hne, argmin f as)`. -/
theorem eq_finMin_and_argmin_of_spec (f : A → B) {as : Finset A} (hne : as.Nonempty)
    {m : B} {s : Finset A} (hm : m ∈ as.image f) (hs : s ⊆ as)
    (h1 : ∀ a ∈ as, m ≤ f a) (h2 : ∀ a ∈ as, a ∈ s → f a = m)
    (h3 : ∀ a ∈ as, f a = m → a ∈ s) :
    m = finMin f as hne ∧ s = argmin f as := by
  have hm_eq : m = finMin f as hne := ((finMin_eq_iff hne).mpr ⟨hm, h1⟩).symm
  refine ⟨hm_eq, ?_⟩
  ext a; rw [mem_argmin_iff_eq_finMin f hne, ← hm_eq]
  exact ⟨fun ha ↦ ⟨hs ha, h2 a (hs ha) ha⟩, fun ⟨ha, hfa⟩ ↦ h3 a ha hfa⟩

end FinsetBaseline

/-! ### Totally ordered baseline on lists -/

section ListBaseline

variable {A B : Type*} [LinearOrder B]

/-- Minimum objective value attained by `f : A → B` over a nonempty list `as : List A`. -/
def listMin (f : A → B) (as : List A) (hne : as ≠ []) : B :=
  (as.map f).min (by simpa using hne)

theorem listMin_def (f : A → B) (as : List A) (hne : as ≠ []) :
    listMin f as hne = (as.map f).min (by simpa using hne) := rfl

/-- List of elements in `as : List A` at which `f : A → B` attains its minimum over `as`. -/
def listArgmin (f : A → B) (as : List A) : List A :=
  if h : as = [] then [] else as.filter (fun a ↦ decide (f a = listMin f as h))

theorem listArgmin_def (f : A → B) (as : List A) :
    listArgmin f as =
      if h : as = [] then [] else as.filter (fun a ↦ decide (f a = listMin f as h)) := rfl

@[simp] theorem listArgmin_nil (f : A → B) : listArgmin f [] = [] := rfl

theorem listArgmin_of_ne_nil (f : A → B) {as : List A} (hne : as ≠ []) :
    listArgmin f as = as.filter (fun a ↦ decide (f a = listMin f as hne)) := dite_eq_right hne

/-- The minimum value `listMin f as hne` belongs to `as.map f`. -/
theorem listMin_mem_map (f : A → B) {as : List A} (hne : as ≠ []) :
    listMin f as hne ∈ as.map f := List.min_mem (by simpa using hne)

/-- Lower-bound specification on lists: `listMin f as hne ≤ f a` for every `a ∈ as`. -/
theorem listMin_le (f : A → B) {as : List A} (hne : as ≠ []) :
    ∀ a ∈ as, listMin f as hne ≤ f a :=
  fun _ ha ↦ List.min_le_of_mem (List.mem_map_of_mem ha)

@[simp]
theorem le_listMin_iff {f : A → B} {as : List A} (hne : as ≠ []) {b : B} :
    b ≤ listMin f as hne ↔ ∀ a ∈ as, b ≤ f a := by
  rw [listMin_def, List.le_min_iff]; simp

/-- The minimizer list `listArgmin f as` is a sublist of `as`. -/
theorem listArgmin_sublist (f : A → B) (as : List A) : (listArgmin f as).Sublist as := by
  rw [listArgmin_def]; split_ifs
  · exact List.nil_sublist as
  · exact List.filter_sublist

/-- Every element of `listArgmin f as` belongs to `as`. -/
theorem listArgmin_subset (f : A → B) (as : List A) : listArgmin f as ⊆ as :=
  (listArgmin_sublist f as).subset

theorem mem_listArgmin_iff_eq_listMin (f : A → B) {as : List A} (hne : as ≠ []) {a : A} :
    a ∈ listArgmin f as ↔ a ∈ as ∧ f a = listMin f as hne := by
  rw [listArgmin_of_ne_nil f hne, List.mem_filter, decide_eq_true_eq]

@[simp, grind =]
theorem mem_listArgmin_iff {f : A → B} {as : List A} {a : A} :
    a ∈ listArgmin f as ↔ a ∈ as ∧ ∀ a' ∈ as, f a ≤ f a' := by
  by_cases hne : as = []
  · subst hne; simp
  · rw [mem_listArgmin_iff_eq_listMin f hne]
    refine and_congr_right fun ha ↦ ⟨fun hfa a' ha' ↦ hfa.le.trans (listMin_le f hne a' ha'),
      fun hle ↦ le_antisymm ((le_listMin_iff hne).mpr hle) (listMin_le f hne a ha)⟩

/-- Soundness of `listArgmin`: every `a ∈ listArgmin f as` attains `listMin f as hne`. -/
theorem eq_listMin_of_mem_listArgmin (f : A → B) {as : List A} (hne : as ≠ []) :
    ∀ a ∈ as, a ∈ listArgmin f as → f a = listMin f as hne :=
  fun _ _ ha ↦ ((mem_listArgmin_iff_eq_listMin f hne).mp ha).2

/-- Completeness of `listArgmin`: every `a ∈ as` with `f a = listMin f as hne` lies in
`listArgmin f as`. -/
theorem mem_listArgmin_of_eq_listMin (f : A → B) {as : List A} (hne : as ≠ []) :
    ∀ a ∈ as, f a = listMin f as hne → a ∈ listArgmin f as :=
  fun _ ha hfa ↦ (mem_listArgmin_iff_eq_listMin f hne).mpr ⟨ha, hfa⟩

/-- On any nonempty list `as`, `listArgmin f as` is nonempty. -/
theorem listArgmin_ne_nil (f : A → B) {as : List A} (hne : as ≠ []) :
    listArgmin f as ≠ [] := by
  obtain ⟨a, ha, hfa⟩ := List.mem_map.mp (listMin_mem_map f hne)
  exact List.ne_nil_of_mem (mem_listArgmin_of_eq_listMin f hne a ha hfa)

/-- Extensional agreement between `listMin` and `finMin` on `as.toFinset`. -/
theorem listMin_eq_finMin [DecidableEq A] (f : A → B) {as : List A} (hne : as ≠ []) :
    listMin f as hne = finMin f as.toFinset ((List.toFinset_nonempty_iff as).mpr hne) := by
  symm; rw [finMin_eq_iff]
  refine ⟨?_, fun a ha ↦ listMin_le f hne a (List.mem_toFinset.mp ha)⟩
  obtain ⟨a, ha, hfa⟩ := List.mem_map.mp (listMin_mem_map f hne)
  exact Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ha, hfa⟩

/-- Extensional agreement between `(listArgmin f as).toFinset` and `argmin f as.toFinset`. -/
@[simp]
theorem listArgmin_toFinset [DecidableEq A] (f : A → B) (as : List A) :
    (listArgmin f as).toFinset = argmin f as.toFinset := by ext a; simp

end ListBaseline

/-! ### Dominance, indifference, and antichains -/

section Indifference

variable {X : Type*}

/-- Mutual indifference between two elements `x` and `x'` with respect to `prec`: neither
`prec x x'` nor `prec x' x` holds. -/
def Indiff (prec : X → X → Prop) (x x' : X) : Prop := ¬ prec x x' ∧ ¬ prec x' x

theorem indiff_def (prec : X → X → Prop) (x x' : X) :
    Indiff prec x x' = (¬ prec x x' ∧ ¬ prec x' x) := rfl

@[simp, grind =]
theorem indiff_iff {prec : X → X → Prop} {x x' : X} :
    Indiff prec x x' ↔ ¬ prec x x' ∧ ¬ prec x' x := Iff.rfl

/-- Symmetry of mutual indifference `Indiff prec`. -/
theorem Indiff.symm {prec : X → X → Prop} {x x' : X} (h : Indiff prec x x') :
    Indiff prec x' x := ⟨h.2, h.1⟩

theorem indiff_comm {prec : X → X → Prop} {x x' : X} :
    Indiff prec x x' ↔ Indiff prec x' x := ⟨Indiff.symm, Indiff.symm⟩

/-- Symmetry instance for `Indiff prec`. -/
instance instSymmIndiff (prec : X → X → Prop) : Std.Symm (Indiff prec) := ⟨fun _ _ h ↦ h.symm⟩

/-- Reflexivity of `Indiff prec` when `prec` is irreflexive (`Std.Irrefl prec`). -/
theorem indiff_refl (prec : X → X → Prop) [Std.Irrefl prec] (x : X) :
    Indiff prec x x := ⟨irrefl_of prec x, irrefl_of prec x⟩

/-- Reflexivity instance for `Indiff prec` when `prec` is irreflexive. -/
instance instReflIndiff (prec : X → X → Prop) [Std.Irrefl prec] : Std.Refl (Indiff prec) :=
  ⟨indiff_refl prec⟩

/-- Global reflexivity of `Indiff prec` is equivalent to irreflexivity of `prec`. -/
theorem indiff_refl_iff (prec : X → X → Prop) :
    (∀ x, Indiff prec x x) ↔ Std.Irrefl prec :=
  ⟨fun h ↦ ⟨fun x ↦ (h x).1⟩, fun _ ↦ indiff_refl prec⟩

/-- If `prec x x'`, then `x` and `x'` are not mutually indifferent. -/
theorem not_indiff_of_left {prec : X → X → Prop} {x x' : X} (h : prec x x') :
    ¬ Indiff prec x x' := fun hi ↦ hi.1 h

/-- If `prec x' x`, then `x` and `x'` are not mutually indifferent. -/
theorem not_indiff_of_right {prec : X → X → Prop} {x x' : X} (h : prec x' x) :
    ¬ Indiff prec x x' := fun hi ↦ hi.2 h

/-- A set `S : Set X` is mutually indifferent with respect to `prec` if every pair of distinct
elements in `S` is mutually indifferent. -/
def IsIndiffSet (prec : X → X → Prop) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → Indiff prec x x'

theorem isIndiffSet_def (prec : X → X → Prop) (S : Set X) :
    IsIndiffSet prec S = ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → Indiff prec x x' := rfl

/-- Mutual indifference of `S : Set X` with respect to `prec` is equivalent to `IsAntichain prec S`.
-/
theorem isIndiffSet_iff_isAntichain {prec : X → X → Prop} {S : Set X} :
    IsIndiffSet prec S ↔ IsAntichain prec S :=
  ⟨fun h x hx x' hx' hne ↦ (h x hx x' hx' hne).1,
    fun h _ hx _ hx' hne ↦ ⟨h hx hx' hne, h hx' hx hne.symm⟩⟩

/-- When `prec` is irreflexive, `IsIndiffSet prec S` holds if and only if no element of `S`
dominates any element of `S`. -/
theorem isIndiffSet_iff_forall_not {prec : X → X → Prop} [Std.Irrefl prec] {S : Set X} :
    IsIndiffSet prec S ↔ ∀ x ∈ S, ∀ x' ∈ S, ¬ prec x x' := by
  refine ⟨fun h x hx x' hx' ↦ ?_, fun h x hx x' hx' _ ↦ ⟨h x hx x' hx', h x' hx' x hx⟩⟩
  by_cases hne : x = x'
  · subst hne; exact irrefl_of prec x
  · exact (h x hx x' hx' hne).1

@[simp] theorem isIndiffSet_empty (prec : X → X → Prop) : IsIndiffSet prec ∅ := by
  simp [IsIndiffSet]

@[simp] theorem isIndiffSet_singleton (prec : X → X → Prop) (x : X) : IsIndiffSet prec {x} := by
  simp [IsIndiffSet]

/-- Subsets of mutually indifferent sets remain mutually indifferent. -/
theorem IsIndiffSet.subset {prec : X → X → Prop} {S T : Set X}
    (hT : IsIndiffSet prec T) (hST : S ⊆ T) : IsIndiffSet prec S :=
  fun x hx x' hx' hne ↦ hT x (hST hx) x' (hST hx') hne

/-- A finite set `xs : Finset X` is mutually indifferent with respect to `prec` if every pair of
distinct elements in `xs` is mutually indifferent. -/
def IsIndiff (prec : X → X → Prop) (xs : Finset X) : Prop :=
  ∀ x ∈ xs, ∀ x' ∈ xs, x ≠ x' → Indiff prec x x'

theorem isIndiff_def (prec : X → X → Prop) (xs : Finset X) :
    IsIndiff prec xs = ∀ x ∈ xs, ∀ x' ∈ xs, x ≠ x' → Indiff prec x x' := rfl

@[simp] theorem isIndiff_coe_iff {prec : X → X → Prop} {xs : Finset X} :
    IsIndiffSet prec (xs : Set X) ↔ IsIndiff prec xs := Iff.rfl

/-- When `prec` is irreflexive, `IsIndiff prec xs` holds if and only if no element of `xs`
dominates any element of `xs`. -/
theorem isIndiff_iff_forall_not {prec : X → X → Prop} [Std.Irrefl prec] {xs : Finset X} :
    IsIndiff prec xs ↔ ∀ x ∈ xs, ∀ x' ∈ xs, ¬ prec x x' := by
  rw [← isIndiff_coe_iff, isIndiffSet_iff_forall_not]; rfl

@[simp] theorem isIndiff_empty (prec : X → X → Prop) : IsIndiff prec ∅ := by simp [IsIndiff]

@[simp] theorem isIndiff_singleton (prec : X → X → Prop) (x : X) : IsIndiff prec {x} := by
  simp [IsIndiff]

/-- Subsets of mutually indifferent finite sets remain mutually indifferent. -/
theorem IsIndiff.subset {prec : X → X → Prop} {xs ys : Finset X}
    (hys : IsIndiff prec ys) (hxy : xs ⊆ ys) : IsIndiff prec xs :=
  fun x hx x' hx' hne ↦ hys x (hxy hx) x' (hxy hx') hne

/-- A list `xs : List X` is mutually indifferent with respect to `prec` if every pair of distinct
elements in `xs` is mutually indifferent. -/
def IsIndiffList (prec : X → X → Prop) (xs : List X) : Prop :=
  ∀ x ∈ xs, ∀ x' ∈ xs, x ≠ x' → Indiff prec x x'

theorem isIndiffList_def (prec : X → X → Prop) (xs : List X) :
    IsIndiffList prec xs = ∀ x ∈ xs, ∀ x' ∈ xs, x ≠ x' → Indiff prec x x' := rfl

/-- When `prec` is irreflexive, `IsIndiffList prec xs` holds if and only if no element of `xs`
dominates any element of `xs`. -/
theorem isIndiffList_iff_forall_not {prec : X → X → Prop} [Std.Irrefl prec] {xs : List X} :
    IsIndiffList prec xs ↔ ∀ x ∈ xs, ∀ x' ∈ xs, ¬ prec x x' := by
  refine ⟨fun h x hx x' hx' ↦ ?_, fun h x hx x' hx' _ ↦ ⟨h x hx x' hx', h x' hx' x hx⟩⟩
  by_cases hne : x = x'
  · subst hne; exact irrefl_of prec x
  · exact (h x hx x' hx' hne).1

@[simp] theorem isIndiffList_nil (prec : X → X → Prop) : IsIndiffList prec [] := by
  simp [IsIndiffList]

@[simp] theorem isIndiffList_singleton (prec : X → X → Prop) (x : X) : IsIndiffList prec [x] := by
  simp [IsIndiffList]

/-- Sublists/subsets of mutually indifferent lists remain mutually indifferent. -/
theorem IsIndiffList.subset {prec : X → X → Prop} {xs ys : List X}
    (hys : IsIndiffList prec ys) (hxy : xs ⊆ ys) : IsIndiffList prec xs :=
  fun x hx x' hx' hne ↦ hys x (hxy hx) x' (hxy hx') hne

@[simp] theorem isIndiff_toFinset_iff [DecidableEq X] {prec : X → X → Prop} {xs : List X} :
    IsIndiff prec xs.toFinset ↔ IsIndiffList prec xs := by simp [IsIndiff, IsIndiffList]

end Indifference

/-! ### Lifted set dominance and Pareto optimal subset specifications -/

section LiftedDominanceAndParetoSpec

variable {X : Type*}

/-- Set-to-element lifted dominance (`S ≺̇ x'`): `S : Set X` contains an element dominating `x'`. -/
def SetDominatesElemSet (prec : X → X → Prop) (S : Set X) (x' : X) : Prop := ∃ x ∈ S, prec x x'

theorem setDominatesElemSet_def (prec : X → X → Prop) (S : Set X) (x' : X) :
    SetDominatesElemSet prec S x' = ∃ x ∈ S, prec x x' := rfl

@[simp, grind =]
theorem setDominatesElemSet_iff {prec : X → X → Prop} {S : Set X} {x' : X} :
    SetDominatesElemSet prec S x' ↔ ∃ x ∈ S, prec x x' := Iff.rfl

/-- Set-to-set lifted dominance (`S ≺̈ S'`): `S` dominates every element of `S'`. -/
def SetDominatesSet (prec : X → X → Prop) (S S' : Set X) : Prop :=
  ∀ x' ∈ S', SetDominatesElemSet prec S x'

theorem setDominatesSet_def (prec : X → X → Prop) (S S' : Set X) :
    SetDominatesSet prec S S' = ∀ x' ∈ S', SetDominatesElemSet prec S x' := rfl

@[simp, grind =]
theorem setDominatesSet_iff {prec : X → X → Prop} {S S' : Set X} :
    SetDominatesSet prec S S' ↔ ∀ x' ∈ S', ∃ x ∈ S, prec x x' := Iff.rfl

/-- Finite-set-to-element lifted dominance (`xs ≺̇ x'`): `xs : Finset X` contains an element
dominating `x'`. -/
def SetDominatesElem (prec : X → X → Prop) (xs : Finset X) (x' : X) : Prop := ∃ x ∈ xs, prec x x'

theorem setDominatesElem_def (prec : X → X → Prop) (xs : Finset X) (x' : X) :
    SetDominatesElem prec xs x' = ∃ x ∈ xs, prec x x' := rfl

@[simp, grind =]
theorem setDominatesElem_iff {prec : X → X → Prop} {xs : Finset X} {x' : X} :
    SetDominatesElem prec xs x' ↔ ∃ x ∈ xs, prec x x' := Iff.rfl

/-- Finite-set-to-finite-set lifted dominance (`xs ≺̈ xs'`): `xs` dominates every element of `xs'`.
-/
def SetDominates (prec : X → X → Prop) (xs xs' : Finset X) : Prop :=
  ∀ x' ∈ xs', SetDominatesElem prec xs x'

theorem setDominates_def (prec : X → X → Prop) (xs xs' : Finset X) :
    SetDominates prec xs xs' = ∀ x' ∈ xs', SetDominatesElem prec xs x' := rfl

@[simp, grind =]
theorem setDominates_iff {prec : X → X → Prop} {xs xs' : Finset X} :
    SetDominates prec xs xs' ↔ ∀ x' ∈ xs', ∃ x ∈ xs, prec x x' := Iff.rfl

/-- Equivalence of set-to-element dominance on `(xs : Set X)` and `Finset` dominance on `xs`. -/
theorem setDominatesElemSet_coe_iff {prec : X → X → Prop} {xs : Finset X} {x' : X} :
    SetDominatesElemSet prec (xs : Set X) x' ↔ SetDominatesElem prec xs x' := Iff.rfl

/-- Equivalence of set-to-set dominance on `(xs : Set X)` and `Finset` dominance on `xs`. -/
theorem setDominatesSet_coe_iff {prec : X → X → Prop} {xs xs' : Finset X} :
    SetDominatesSet prec (xs : Set X) (xs' : Set X) ↔ SetDominates prec xs xs' := Iff.rfl

/-- List-to-element lifted dominance (`xs ≺̇ x'`): `xs : List X` contains an element dominating
`x'`. -/
def ListDominatesElem (prec : X → X → Prop) (xs : List X) (x' : X) : Prop := ∃ x ∈ xs, prec x x'

theorem listDominatesElem_def (prec : X → X → Prop) (xs : List X) (x' : X) :
    ListDominatesElem prec xs x' = ∃ x ∈ xs, prec x x' := rfl

@[simp, grind =]
theorem listDominatesElem_iff {prec : X → X → Prop} {xs : List X} {x' : X} :
    ListDominatesElem prec xs x' ↔ ∃ x ∈ xs, prec x x' := Iff.rfl

/-- List-to-list lifted dominance (`xs ≺̈ xs'`): `xs` dominates every element of `xs'`. -/
def ListDominates (prec : X → X → Prop) (xs xs' : List X) : Prop :=
  ∀ x' ∈ xs', ListDominatesElem prec xs x'

theorem listDominates_def (prec : X → X → Prop) (xs xs' : List X) :
    ListDominates prec xs xs' = ∀ x' ∈ xs', ListDominatesElem prec xs x' := rfl

@[simp, grind =]
theorem listDominates_iff {prec : X → X → Prop} {xs xs' : List X} :
    ListDominates prec xs xs' ↔ ∀ x' ∈ xs', ∃ x ∈ xs, prec x x' := Iff.rfl

/-- Equivalence of `Finset` dominance on `xs.toFinset` and list dominance on `xs`. -/
theorem setDominatesElem_toFinset_iff [DecidableEq X] {prec : X → X → Prop}
    {xs : List X} {x' : X} :
    SetDominatesElem prec xs.toFinset x' ↔ ListDominatesElem prec xs x' := by simp

/-- Equivalence of `Finset` set dominance on `toFinset` and list set dominance. -/
theorem setDominates_toFinset_iff [DecidableEq X] {prec : X → X → Prop}
    {xs xs' : List X} :
    SetDominates prec xs.toFinset xs'.toFinset ↔ ListDominates prec xs xs' := by simp

/-- Set-level Pareto optimal subset predicate: `xp` is a subset of `x`, mutually indifferent with
respect to `prec`, and dominates `x \ xp`. -/
def IsParetoOptOfSet (prec : X → X → Prop) (xp x : Set X) : Prop :=
  xp ⊆ x ∧ IsIndiffSet prec xp ∧ SetDominatesSet prec xp (x \ xp)

theorem isParetoOptOfSet_def (prec : X → X → Prop) (xp x : Set X) :
    IsParetoOptOfSet prec xp x =
      (xp ⊆ x ∧ IsIndiffSet prec xp ∧ SetDominatesSet prec xp (x \ xp)) := rfl

theorem isParetoOptOfSet_iff {prec : X → X → Prop} {xp x : Set X} :
    IsParetoOptOfSet prec xp x ↔
      xp ⊆ x ∧ IsIndiffSet prec xp ∧ ∀ x' ∈ x, x' ∉ xp → SetDominatesElemSet prec xp x' :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun x' hx' hnx' ↦ h3 x' ⟨hx', hnx'⟩⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun x' hx' ↦ h3 x' hx'.1 hx'.2⟩⟩

/-- Finite-set Pareto optimal subset predicate: `pxs` is a subset of `xs`, mutually indifferent
with respect to `prec`, and dominates every element of `xs` outside `pxs`. -/
def IsParetoOptOf (prec : X → X → Prop) (pxs xs : Finset X) : Prop :=
  pxs ⊆ xs ∧ IsIndiff prec pxs ∧ ∀ x' ∈ xs, x' ∉ pxs → SetDominatesElem prec pxs x'

theorem isParetoOptOf_def (prec : X → X → Prop) (pxs xs : Finset X) :
    IsParetoOptOf prec pxs xs =
      (pxs ⊆ xs ∧ IsIndiff prec pxs ∧ ∀ x' ∈ xs, x' ∉ pxs → SetDominatesElem prec pxs x') := rfl

/-- Set-difference formulation of `IsParetoOptOf` using `SetDominates prec pxs (xs \ pxs)`. -/
theorem isParetoOptOf_iff_sdiff [DecidableEq X] {prec : X → X → Prop} {pxs xs : Finset X} :
    IsParetoOptOf prec pxs xs ↔
      pxs ⊆ xs ∧ IsIndiff prec pxs ∧ SetDominates prec pxs (xs \ pxs) := by simp [IsParetoOptOf]

@[simp] theorem isParetoOptOfSet_coe_iff {prec : X → X → Prop} {pxs xs : Finset X} :
    IsParetoOptOfSet prec (pxs : Set X) (xs : Set X) ↔ IsParetoOptOf prec pxs xs := by
  rw [isParetoOptOfSet_iff]; simp [IsParetoOptOf]

/-- List-level Pareto optimal subset predicate: every element of `pxs` lies in `xs`, `pxs` is
mutually indifferent with respect to `prec`, and `pxs` dominates every element of `xs` not in `pxs`.
-/
def IsParetoOptOfList (prec : X → X → Prop) (pxs xs : List X) : Prop :=
  (∀ x ∈ pxs, x ∈ xs) ∧ IsIndiffList prec pxs ∧
    ∀ x' ∈ xs, x' ∉ pxs → ListDominatesElem prec pxs x'

theorem isParetoOptOfList_def (prec : X → X → Prop) (pxs xs : List X) :
    IsParetoOptOfList prec pxs xs =
      ((∀ x ∈ pxs, x ∈ xs) ∧ IsIndiffList prec pxs ∧
        ∀ x' ∈ xs, x' ∉ pxs → ListDominatesElem prec pxs x') := rfl

@[simp] theorem isParetoOptOf_toFinset_iff [DecidableEq X] {prec : X → X → Prop}
    {pxs xs : List X} :
    IsParetoOptOf prec pxs.toFinset xs.toFinset ↔ IsParetoOptOfList prec pxs xs := by
  simp [IsParetoOptOf, IsParetoOptOfList, Finset.subset_iff]

end LiftedDominanceAndParetoSpec

/-! ### Minimal-elements characterization, uniqueness, and finite `paretoOpt` -/

section UniquenessAndParetoOpt

variable {X : Type*}

/-- For any irreflexive transitive relation `prec` and any (possibly infinite) set `x : Set X`, any
Pareto optimal subset `xp` of `x` coincides with the set of minimal elements of `x` under `prec`. -/
theorem eq_minimalSet_of_isParetoOptOfSet {prec : X → X → Prop} [Std.Irrefl prec] [IsTrans X prec]
    {xp x : Set X} (h : IsParetoOptOfSet prec xp x) :
    xp = {z ∈ x | ∀ y ∈ x, ¬ prec y z} := by
  rcases isParetoOptOfSet_iff.mp h with ⟨hsub, hind, hdom⟩
  have hno := (isIndiffSet_iff_forall_not (prec := prec)).mp hind
  ext z; simp only [Set.mem_sep_iff]
  refine ⟨fun hz ↦ ⟨hsub hz, fun y hy hyz ↦ ?_⟩, fun ⟨hz, hmin⟩ ↦ ?_⟩
  · by_cases hyp : y ∈ xp
    · exact hno y hyp z hz hyz
    · obtain ⟨w, hwp, hwy⟩ := hdom y hy hyp
      exact hno w hwp z hz (trans_of prec hwy hyz)
  · by_contra hnz
    obtain ⟨w, hwp, hwz⟩ := hdom z hz hnz
    exact hmin w (hsub hwp) hwz

/-- Uniqueness of the Pareto optimal subset on arbitrary sets under an irreflexive transitive
dominance relation `prec`. -/
theorem isParetoOptOfSet_unique {prec : X → X → Prop} [Std.Irrefl prec] [IsTrans X prec]
    {xp₁ xp₂ x : Set X} (h₁ : IsParetoOptOfSet prec xp₁ x) (h₂ : IsParetoOptOfSet prec xp₂ x) :
    xp₁ = xp₂ :=
  (eq_minimalSet_of_isParetoOptOfSet h₁).trans (eq_minimalSet_of_isParetoOptOfSet h₂).symm

/-- Sharpness witness for infinite sets: without finiteness or well-foundedness, `Set.univ : Set ℤ`
under `<` has no Pareto optimal subset. -/
theorem not_exists_isParetoOptOfSet_int_univ :
    ¬ ∃ xp : Set ℤ, IsParetoOptOfSet (· < ·) xp Set.univ := by
  rintro ⟨xp, hxp⟩
  have hno_mem : ∀ w : ℤ, w ∉ xp := by
    intro w hw
    rw [eq_minimalSet_of_isParetoOptOfSet hxp] at hw
    exact hw.2 (w - 1) (Set.mem_univ _) (sub_one_lt w)
  obtain ⟨w, hw, _⟩ := (isParetoOptOfSet_iff.mp hxp).2.2 0 (Set.mem_univ 0) (hno_mem 0)
  exact hno_mem w hw

/-- Finite Pareto front `paretoOpt prec xs`, consisting of the minimal elements of `xs : Finset X`
with respect to `prec`. -/
def paretoOpt (prec : X → X → Prop) [DecidableRel prec] (xs : Finset X) : Finset X :=
  xs.filter (fun x ↦ ∀ y ∈ xs, ¬ prec y x)

theorem paretoOpt_def (prec : X → X → Prop) [DecidableRel prec] (xs : Finset X) :
    paretoOpt prec xs = xs.filter (fun x ↦ ∀ y ∈ xs, ¬ prec y x) := rfl

@[simp, grind =]
theorem mem_paretoOpt_iff {prec : X → X → Prop} [DecidableRel prec] {xs : Finset X} {x : X} :
    x ∈ paretoOpt prec xs ↔ x ∈ xs ∧ ∀ y ∈ xs, ¬ prec y x := Finset.mem_filter

@[simp] theorem paretoOpt_empty (prec : X → X → Prop) [DecidableRel prec] : paretoOpt prec ∅ = ∅ :=
  by simp [paretoOpt_def]

@[simp] theorem paretoOpt_singleton (prec : X → X → Prop) [Std.Irrefl prec] [DecidableRel prec]
    (x : X) : paretoOpt prec {x} = {x} := by
  ext y; simp only [mem_paretoOpt_iff, Finset.mem_singleton]
  refine ⟨And.left, ?_⟩
  rintro rfl; exact ⟨rfl, fun _ hz ↦ hz ▸ irrefl_of prec y⟩

/-- Subset property of `paretoOpt`: `paretoOpt prec xs ⊆ xs`. -/
theorem paretoOpt_subset (prec : X → X → Prop) [DecidableRel prec] (xs : Finset X) :
    paretoOpt prec xs ⊆ xs := Finset.filter_subset _ xs

/-- Indifference property of `paretoOpt`: `paretoOpt prec xs` is mutually indifferent. -/
theorem paretoOpt_isIndiff (prec : X → X → Prop) [DecidableRel prec] (xs : Finset X) :
    IsIndiff prec (paretoOpt prec xs) := by
  intro x hx x' hx' _; rw [mem_paretoOpt_iff] at hx hx'; exact ⟨hx'.2 x hx.1, hx.2 x' hx'.1⟩

/-- External stability on finite sets: every `x' ∈ xs` either belongs to `paretoOpt prec xs` or is
dominated by an element of `paretoOpt prec xs`. -/
theorem mem_paretoOpt_or_dominatesElem {prec : X → X → Prop}
    [Std.Irrefl prec] [IsTrans X prec] [DecidableRel prec]
    {xs : Finset X} {x' : X} (hx' : x' ∈ xs) :
    x' ∈ paretoOpt prec xs ∨ SetDominatesElem prec (paretoOpt prec xs) x' := by
  have key : ∀ n : ℕ, ∀ z ∈ xs, (xs.filter (fun y ↦ prec y z)).card = n →
      z ∈ paretoOpt prec xs ∨ SetDominatesElem prec (paretoOpt prec xs) z := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z hz hcard
      by_cases hmin : ∀ y ∈ xs, ¬ prec y z
      · exact Or.inl (mem_paretoOpt_iff.mpr ⟨hz, hmin⟩)
      · push Not at hmin
        obtain ⟨y, hy, hyz⟩ := hmin
        have hss : xs.filter (fun w ↦ prec w y) ⊂ xs.filter (fun w ↦ prec w z) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
          · rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, trans_of prec hw.2 hyz⟩
          · have hy_in : y ∈ xs.filter (fun w ↦ prec w z) := Finset.mem_filter.mpr ⟨hy, hyz⟩
            rw [← heq, Finset.mem_filter] at hy_in; exact irrefl_of prec y hy_in.2
        have hlt : (xs.filter (fun w ↦ prec w y)).card < n := hcard ▸ Finset.card_lt_card hss
        rcases ih _ hlt y hy rfl with hyp | ⟨w, hwp, hwy⟩
        · exact Or.inr ⟨y, hyp, hyz⟩
        · exact Or.inr ⟨w, hwp, trans_of prec hwy hyz⟩
  exact key _ x' hx' rfl

/-- Dominance property of `paretoOpt`: every element of `xs` outside `paretoOpt prec xs` is
dominated by `paretoOpt prec xs`. -/
theorem paretoOpt_dominates_compl (prec : X → X → Prop)
    [Std.Irrefl prec] [IsTrans X prec] [DecidableRel prec] (xs : Finset X) :
    ∀ x' ∈ xs, x' ∉ paretoOpt prec xs → SetDominatesElem prec (paretoOpt prec xs) x' :=
  fun _ hx' hnx' ↦ (mem_paretoOpt_or_dominatesElem hx').resolve_left hnx'

/-- Set-difference dominance property of `paretoOpt`: `paretoOpt prec xs` dominates
`xs \ paretoOpt prec xs`. -/
theorem paretoOpt_dominates_sdiff (prec : X → X → Prop)
    [Std.Irrefl prec] [IsTrans X prec] [DecidableEq X] [DecidableRel prec] (xs : Finset X) :
    SetDominates prec (paretoOpt prec xs) (xs \ paretoOpt prec xs) := by
  intro x' hx'; rw [Finset.mem_sdiff] at hx'; exact paretoOpt_dominates_compl prec xs x' hx'.1 hx'.2

/-- Soundness of `paretoOpt`: `paretoOpt prec xs` satisfies `IsParetoOptOf prec · xs`. -/
theorem paretoOpt_isParetoOptOf (prec : X → X → Prop)
    [Std.Irrefl prec] [IsTrans X prec] [DecidableRel prec] (xs : Finset X) :
    IsParetoOptOf prec (paretoOpt prec xs) xs :=
  ⟨paretoOpt_subset prec xs, paretoOpt_isIndiff prec xs, paretoOpt_dominates_compl prec xs⟩

/-- Existence and uniqueness on finite sets: `IsParetoOptOf prec pxs xs` holds if and only if
`pxs = paretoOpt prec xs`. -/
theorem isParetoOptOf_iff_eq_paretoOpt {prec : X → X → Prop}
    [Std.Irrefl prec] [IsTrans X prec] [DecidableRel prec] {pxs xs : Finset X} :
    IsParetoOptOf prec pxs xs ↔ pxs = paretoOpt prec xs := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ paretoOpt_isParetoOptOf prec xs⟩
  rw [← Finset.coe_inj]
  exact isParetoOptOfSet_unique (isParetoOptOfSet_coe_iff.mpr h)
    (isParetoOptOfSet_coe_iff.mpr (paretoOpt_isParetoOptOf prec xs))

/-- Every nonempty finite set admits a nonempty Pareto front under an irreflexive transitive
dominance relation. -/
theorem paretoOpt_nonempty {prec : X → X → Prop}
    [Std.Irrefl prec] [IsTrans X prec] [DecidableRel prec] {xs : Finset X} (hne : xs.Nonempty) :
    (paretoOpt prec xs).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  rcases mem_paretoOpt_or_dominatesElem (prec := prec) hx with hxp | ⟨w, hwp, _⟩
  · exact ⟨x, hxp⟩
  · exact ⟨w, hwp⟩

@[simp] theorem paretoOpt_nonempty_iff {prec : X → X → Prop}
    [Std.Irrefl prec] [IsTrans X prec] [DecidableRel prec] {xs : Finset X} :
    (paretoOpt prec xs).Nonempty ↔ xs.Nonempty :=
  ⟨fun h ↦ h.mono (paretoOpt_subset prec xs), paretoOpt_nonempty⟩

@[simp] theorem paretoOpt_idem (prec : X → X → Prop)
    [Std.Irrefl prec] [IsTrans X prec] [DecidableRel prec] (xs : Finset X) :
    paretoOpt prec (paretoOpt prec xs) = paretoOpt prec xs := by
  symm; rw [← isParetoOptOf_iff_eq_paretoOpt]
  exact ⟨Finset.Subset.rfl, paretoOpt_isIndiff prec xs, fun _ hx hnx ↦ (hnx hx).elim⟩

end UniquenessAndParetoOpt

/-! ### Incremental thinning fold: `bump`, `listParetoOpt`, and `merge` -/

section IncrementalThinning

variable {X : Type*}

/-- Incremental front-updating step `bump prec x xs` inserting candidate `x` into a front `xs`. -/
def bump (prec : X → X → Prop) [DecidableEq X] [DecidableRel prec]
    (x : X) : List X → List X
  | [] => [x]
  | p :: ps =>
    if p = x ∨ prec p x then p :: ps
    else if prec x p then x :: ps.filter (fun q ↦ !decide (prec x q))
    else p :: bump prec x ps

@[simp] theorem bump_nil (prec : X → X → Prop) [DecidableEq X] [DecidableRel prec] (x : X) :
    bump prec x [] = [x] := rfl

theorem bump_cons (prec : X → X → Prop) [DecidableEq X] [DecidableRel prec]
    (x p : X) (ps : List X) :
    bump prec x (p :: ps) =
      if p = x ∨ prec p x then p :: ps
      else if prec x p then x :: ps.filter (fun q ↦ !decide (prec x q))
      else p :: bump prec x ps := rfl

/-- Subset invariant of `bump`: every element of `bump prec x xs` belongs to `x :: xs`. -/
theorem bump_subset_cons (prec : X → X → Prop) [DecidableEq X] [DecidableRel prec]
    (x : X) (xs : List X) :
    ∀ z ∈ bump prec x xs, z ∈ x :: xs := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    intro z hz; rw [bump_cons] at hz
    split_ifs at hz with h1 h2
    · exact List.mem_cons_of_mem x hz
    · simp only [List.mem_cons, List.mem_filter] at hz
      rcases hz with rfl | ⟨hz, _⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (List.mem_cons_of_mem p hz)
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact List.mem_cons_of_mem x List.mem_cons_self
      · rcases List.mem_cons.mp (ih z hz) with rfl | hz'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (List.mem_cons_of_mem p hz')

/-- Indifference preservation of `bump`: if `xs` is mutually indifferent, then `bump prec x xs` is
mutually indifferent. -/
theorem bump_isIndiffList (prec : X → X → Prop) [Std.Irrefl prec] [IsTrans X prec]
    [DecidableEq X] [DecidableRel prec] (x : X) {xs : List X} (h : IsIndiffList prec xs) :
    IsIndiffList prec (bump prec x xs) := by
  rw [isIndiffList_iff_forall_not] at h ⊢
  induction xs with
  | nil =>
    intro u hu v hv; simp only [bump_nil, List.mem_singleton] at hu hv
    rw [hu, hv]; exact irrefl_of prec x
  | cons p ps ih =>
    have hps : ∀ u ∈ ps, ∀ v ∈ ps, ¬ prec u v :=
      fun u hu v hv ↦ h u (List.mem_cons_of_mem p hu) v (List.mem_cons_of_mem p hv)
    rw [bump_cons]
    split_ifs with h1 h2
    · exact h
    · intro u hu v hv
      simp only [List.mem_cons, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
        at hu hv
      rcases hu with rfl | ⟨hu, _⟩ <;> rcases hv with rfl | ⟨hv, hnv⟩
      · exact irrefl_of prec _
      · exact hnv
      · exact fun hux ↦ h u (List.mem_cons_of_mem p hu) p List.mem_cons_self (trans_of prec hux h2)
      · exact hps u hu v hv
    · push Not at h1
      have hih := ih hps
      intro u hu v hv; simp only [List.mem_cons] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact irrefl_of prec _
      · rcases List.mem_cons.mp (bump_subset_cons prec x ps v hv) with rfl | hv'
        · exact h1.2
        · exact h u List.mem_cons_self v (List.mem_cons_of_mem u hv')
      · rcases List.mem_cons.mp (bump_subset_cons prec x ps u hu) with rfl | hu'
        · exact h2
        · exact h u (List.mem_cons_of_mem v hu') v List.mem_cons_self
      · exact hih u hu v hv

private theorem mem_or_listDominatesElem_bump_of_mem {prec : X → X → Prop}
    [DecidableEq X] [DecidableRel prec] (x : X) {xs : List X} {w : X} (hw : w ∈ xs) :
    w ∈ bump prec x xs ∨ ListDominatesElem prec (bump prec x xs) w := by
  induction xs with
  | nil => cases hw
  | cons p ps ih =>
    rw [bump_cons]; split_ifs with h1 h2
    · exact Or.inl hw
    · rcases List.mem_cons.mp hw with rfl | hw'
      · exact Or.inr ⟨x, List.mem_cons_self, h2⟩
      · by_cases hxw : prec x w
        · exact Or.inr ⟨x, List.mem_cons_self, hxw⟩
        · refine Or.inl (List.mem_cons_of_mem x (List.mem_filter.mpr ⟨hw', ?_⟩)); simpa using hxw
    · rcases List.mem_cons.mp hw with rfl | hw'
      · exact Or.inl List.mem_cons_self
      · rcases ih hw' with hw_in | ⟨u, hu, huw⟩
        · exact Or.inl (List.mem_cons_of_mem p hw_in)
        · exact Or.inr ⟨u, List.mem_cons_of_mem p hu, huw⟩

private theorem mem_or_listDominatesElem_bump_self {prec : X → X → Prop}
    [DecidableEq X] [DecidableRel prec] (x : X) (xs : List X) :
    x ∈ bump prec x xs ∨ ListDominatesElem prec (bump prec x xs) x := by
  induction xs with
  | nil => exact Or.inl List.mem_cons_self
  | cons p ps ih =>
    rw [bump_cons]; split_ifs with h1 h2
    · rcases h1 with rfl | hpx
      · exact Or.inl List.mem_cons_self
      · exact Or.inr ⟨p, List.mem_cons_self, hpx⟩
    · exact Or.inl List.mem_cons_self
    · rcases ih with hx_in | ⟨u, hu, hux⟩
      · exact Or.inl (List.mem_cons_of_mem p hx_in)
      · exact Or.inr ⟨u, List.mem_cons_of_mem p hu, hux⟩

/-- Dominance preservation of `bump`: if `xs` dominates `ys`, then `bump prec x xs` dominates `ys`.
-/
theorem bump_dominates (prec : X → X → Prop) [IsTrans X prec]
    [DecidableEq X] [DecidableRel prec] (x : X) {xs ys : List X} (h : ListDominates prec xs ys) :
    ListDominates prec (bump prec x xs) ys := by
  intro y hy
  obtain ⟨w, hw, hwy⟩ := h y hy
  rcases mem_or_listDominatesElem_bump_of_mem (prec := prec) x hw with hw_in | ⟨u, hu, huw⟩
  · exact ⟨w, hw_in, hwy⟩
  · exact ⟨u, hu, trans_of prec huw hwy⟩

/-- Duplicate-freeness preservation of `bump`: if `xs` is mutually indifferent and `Nodup`, then
`bump prec x xs` is `Nodup`. -/
theorem bump_nodup (prec : X → X → Prop) [Std.Irrefl prec]
    [DecidableEq X] [DecidableRel prec] (x : X) {xs : List X}
    (hind : IsIndiffList prec xs) (hnodup : xs.Nodup) :
    (bump prec x xs).Nodup := by
  rw [isIndiffList_iff_forall_not] at hind
  induction xs with
  | nil => simp
  | cons p ps ih =>
    rw [List.nodup_cons] at hnodup; rcases hnodup with ⟨hp_not_mem, hps_nodup⟩
    have hps_ind : ∀ u ∈ ps, ∀ v ∈ ps, ¬ prec u v :=
      fun u hu v hv ↦ hind u (List.mem_cons_of_mem p hu) v (List.mem_cons_of_mem p hv)
    rw [bump_cons]; split_ifs with h1 h2
    · exact List.nodup_cons.mpr ⟨hp_not_mem, hps_nodup⟩
    · refine List.nodup_cons.mpr ⟨fun hx_mem ↦ ?_, hps_nodup.filter _⟩
      exact hind x (List.mem_cons_of_mem p (List.mem_filter.mp hx_mem).1) p List.mem_cons_self h2
    · push Not at h1
      refine List.nodup_cons.mpr ⟨fun hp_mem ↦ ?_, ih hps_ind hps_nodup⟩
      rcases List.mem_cons.mp (bump_subset_cons prec x ps p hp_mem) with hpx | hp_ps
      · exact h1.1 hpx
      · exact hp_not_mem hp_ps

/-- Step invariant for `bump`: if `pxs` is a Pareto optimal subset of `xs`, then `bump prec x pxs`
is a Pareto optimal subset of `x :: xs`. -/
theorem bump_isParetoOptOfList (prec : X → X → Prop) [Std.Irrefl prec] [IsTrans X prec]
    [DecidableEq X] [DecidableRel prec] (x : X) {pxs xs : List X}
    (h : IsParetoOptOfList prec pxs xs) :
    IsParetoOptOfList prec (bump prec x pxs) (x :: xs) := by
  rcases h with ⟨hsub, hind, hdom⟩
  refine ⟨?_, bump_isIndiffList prec x hind, ?_⟩
  · intro z hz
    rcases List.mem_cons.mp (bump_subset_cons prec x pxs z hz) with rfl | hz_pxs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (hsub z hz_pxs)
  · intro y hy hny
    rcases List.mem_cons.mp hy with rfl | hy_xs
    · exact (mem_or_listDominatesElem_bump_self (prec := prec) y pxs).resolve_left hny
    · by_cases hy_pxs : y ∈ pxs
      · exact (mem_or_listDominatesElem_bump_of_mem (prec := prec) x hy_pxs).resolve_left hny
      · have hsingleton : ListDominates prec pxs [y] := by
          intro z hz; rw [List.mem_singleton] at hz; rw [hz]; exact hdom y hy_xs hy_pxs
        exact bump_dominates prec x hsingleton y List.mem_cons_self

/-- When `pxs` is mutually indifferent, `(bump prec x pxs).toFinset` equals
`paretoOpt prec (insert x pxs.toFinset)`. -/
theorem bump_toFinset (prec : X → X → Prop) [Std.Irrefl prec] [IsTrans X prec]
    [DecidableEq X] [DecidableRel prec] (x : X) {pxs : List X} (hind : IsIndiffList prec pxs) :
    (bump prec x pxs).toFinset = paretoOpt prec (insert x pxs.toFinset) := by
  have hself : IsParetoOptOfList prec pxs pxs :=
    ⟨fun _ hz ↦ hz, hind, fun _ hz hnz ↦ (hnz hz).elim⟩
  have hbump := bump_isParetoOptOfList prec x hself
  rw [← isParetoOptOf_toFinset_iff, List.toFinset_cons, isParetoOptOf_iff_eq_paretoOpt] at hbump
  exact hbump

/-- Membership characterization of `bump prec x pxs` when `pxs` is mutually indifferent. -/
theorem mem_bump_iff (prec : X → X → Prop) [Std.Irrefl prec] [IsTrans X prec]
    [DecidableEq X] [DecidableRel prec] {x z : X} {pxs : List X} (hind : IsIndiffList prec pxs) :
    z ∈ bump prec x pxs ↔ (z = x ∨ z ∈ pxs) ∧ ¬ prec x z ∧ ∀ y ∈ pxs, ¬ prec y z := by
  rw [← List.mem_toFinset, bump_toFinset prec x hind, mem_paretoOpt_iff]
  simp

/-- Fold-based Pareto front computation `xs.foldr (bump prec) []` over a list `xs : List X`. -/
def listParetoOpt (prec : X → X → Prop) [DecidableEq X] [DecidableRel prec]
    (xs : List X) : List X :=
  xs.foldr (bump prec) []

theorem listParetoOpt_def (prec : X → X → Prop) [DecidableEq X] [DecidableRel prec]
    (xs : List X) :
    listParetoOpt prec xs = xs.foldr (bump prec) [] := rfl

@[simp] theorem listParetoOpt_nil (prec : X → X → Prop) [DecidableEq X] [DecidableRel prec] :
    listParetoOpt prec [] = [] := rfl

@[simp] theorem listParetoOpt_cons (prec : X → X → Prop) [DecidableEq X] [DecidableRel prec]
    (x : X) (xs : List X) :
    listParetoOpt prec (x :: xs) = bump prec x (listParetoOpt prec xs) := rfl

/-- Soundness of the fold implementation: `listParetoOpt prec xs` computes a Pareto optimal subset
of `xs` (`IsParetoOptOfList prec (listParetoOpt prec xs) xs`). -/
theorem listParetoOpt_isParetoOptOfList (prec : X → X → Prop)
    [Std.Irrefl prec] [IsTrans X prec] [DecidableEq X] [DecidableRel prec] (xs : List X) :
    IsParetoOptOfList prec (listParetoOpt prec xs) xs := by
  induction xs with
  | nil => simp [IsParetoOptOfList]
  | cons x xs ih => exact bump_isParetoOptOfList prec x ih

/-- Duplicate-freeness of `listParetoOpt prec xs`. -/
theorem listParetoOpt_nodup (prec : X → X → Prop)
    [Std.Irrefl prec] [IsTrans X prec] [DecidableEq X] [DecidableRel prec] (xs : List X) :
    (listParetoOpt prec xs).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih => exact bump_nodup prec x (listParetoOpt_isParetoOptOfList prec xs).2.1 ih

/-- Extensional agreement between `(listParetoOpt prec xs).toFinset` and
`paretoOpt prec xs.toFinset`. -/
@[simp]
theorem listParetoOpt_toFinset (prec : X → X → Prop)
    [Std.Irrefl prec] [IsTrans X prec] [DecidableEq X] [DecidableRel prec] (xs : List X) :
    (listParetoOpt prec xs).toFinset = paretoOpt prec xs.toFinset := by
  rw [← isParetoOptOf_iff_eq_paretoOpt, isParetoOptOf_toFinset_iff]
  exact listParetoOpt_isParetoOptOfList prec xs

/-- Membership in `listParetoOpt prec xs` holds if and only if `z ∈ xs` is undominated in `xs`. -/
@[simp, grind =]
theorem mem_listParetoOpt_iff {prec : X → X → Prop}
    [Std.Irrefl prec] [IsTrans X prec] [DecidableEq X] [DecidableRel prec]
    {xs : List X} {z : X} :
    z ∈ listParetoOpt prec xs ↔ z ∈ xs ∧ ∀ y ∈ xs, ¬ prec y z := by
  rw [← List.mem_toFinset, listParetoOpt_toFinset]; simp

/-- Divide-and-conquer front-merging operation `merge prec ps qs`, folding `bump prec` over `ps`
starting from `qs`. -/
def merge (prec : X → X → Prop) [DecidableEq X] [DecidableRel prec] (ps qs : List X) : List X :=
  ps.foldr (bump prec) qs

theorem merge_def (prec : X → X → Prop) [DecidableEq X] [DecidableRel prec] (ps qs : List X) :
    merge prec ps qs = ps.foldr (bump prec) qs := rfl

@[simp] theorem merge_nil_left (prec : X → X → Prop) [DecidableEq X] [DecidableRel prec]
    (qs : List X) : merge prec [] qs = qs := rfl

@[simp] theorem merge_cons_left (prec : X → X → Prop) [DecidableEq X] [DecidableRel prec]
    (p : X) (ps qs : List X) :
    merge prec (p :: ps) qs = bump prec p (merge prec ps qs) := rfl

@[simp] theorem merge_nil_right (prec : X → X → Prop) [DecidableEq X] [DecidableRel prec]
    (ps : List X) : merge prec ps [] = listParetoOpt prec ps := rfl

theorem listParetoOpt_append_eq_merge_left (prec : X → X → Prop)
    [DecidableEq X] [DecidableRel prec] (xs ys : List X) :
    listParetoOpt prec (xs ++ ys) = merge prec xs (listParetoOpt prec ys) := List.foldr_append

/-- Soundness of `merge`: if `ps` is a Pareto optimal subset of `xs` and `qs` is a Pareto optimal
subset of `ys`, then `merge prec ps qs` is a Pareto optimal subset of `xs ++ ys`. -/
theorem merge_isParetoOptOfList (prec : X → X → Prop)
    [Std.Irrefl prec] [IsTrans X prec] [DecidableEq X] [DecidableRel prec]
    {ps xs qs ys : List X}
    (hps : IsParetoOptOfList prec ps xs) (hqs : IsParetoOptOfList prec qs ys) :
    IsParetoOptOfList prec (merge prec ps qs) (xs ++ ys) := by
  have hstep : ∀ l : List X, IsParetoOptOfList prec (merge prec l qs) (l ++ ys) := by
    intro l; induction l with
    | nil => simpa using hqs
    | cons p ps' ih => exact bump_isParetoOptOfList prec p ih
  rcases hps with ⟨hps_sub, _, hps_dom⟩
  rcases hstep ps with ⟨hm_sub, hm_ind, hm_dom⟩
  refine ⟨?_, hm_ind, ?_⟩
  · intro z hz
    rcases List.mem_append.mp (hm_sub z hz) with hz_ps | hz_ys
    · exact List.mem_append_left ys (hps_sub z hz_ps)
    · exact List.mem_append_right xs hz_ys
  · intro z hz hnz
    by_cases hz_py : z ∈ ps ++ ys
    · exact hm_dom z hz_py hnz
    · have hz_xs : z ∈ xs :=
        (List.mem_append.mp hz).resolve_right (fun hzy ↦ hz_py (List.mem_append_right ps hzy))
      have hz_nps : z ∉ ps := fun hzp ↦ hz_py (List.mem_append_left ys hzp)
      obtain ⟨p, hp_ps, hpz⟩ := hps_dom z hz_xs hz_nps
      by_cases hp_m : p ∈ merge prec ps qs
      · exact ⟨p, hp_m, hpz⟩
      · obtain ⟨u, hu_m, hup⟩ := hm_dom p (List.mem_append_left ys hp_ps) hp_m
        exact ⟨u, hu_m, trans_of prec hup hpz⟩

/-- Duplicate-freeness preservation of `merge` when `qs` is mutually indifferent and `Nodup`. -/
theorem merge_nodup (prec : X → X → Prop)
    [Std.Irrefl prec] [IsTrans X prec] [DecidableEq X] [DecidableRel prec]
    (ps : List X) {qs : List X} (hind : IsIndiffList prec qs) (hnodup : qs.Nodup) :
    (merge prec ps qs).Nodup := by
  have hboth : IsIndiffList prec (merge prec ps qs) ∧ (merge prec ps qs).Nodup := by
    induction ps with
    | nil => exact ⟨hind, hnodup⟩
    | cons p ps' ih => exact ⟨bump_isIndiffList prec p ih.1, bump_nodup prec p ih.1 ih.2⟩
  exact hboth.2

/-- Divide-and-conquer correctness on finite sets of list fronts:
`(listParetoOpt prec (xs ++ ys)).toFinset` equals
`(merge prec (listParetoOpt prec xs) (listParetoOpt prec ys)).toFinset`. -/
theorem listParetoOpt_append_toFinset_eq_merge (prec : X → X → Prop)
    [Std.Irrefl prec] [IsTrans X prec] [DecidableEq X] [DecidableRel prec] (xs ys : List X) :
    (listParetoOpt prec (xs ++ ys)).toFinset =
      (merge prec (listParetoOpt prec xs) (listParetoOpt prec ys)).toFinset := by
  have hm := merge_isParetoOptOfList prec
    (listParetoOpt_isParetoOptOfList prec xs) (listParetoOpt_isParetoOptOfList prec ys)
  rw [listParetoOpt_toFinset, eq_comm, ← isParetoOptOf_iff_eq_paretoOpt, isParetoOptOf_toFinset_iff]
  exact hm

/-- Permutation equivalence between `listParetoOpt prec (xs ++ ys)` and
`merge prec (listParetoOpt prec xs) (listParetoOpt prec ys)` as duplicate-free lists. -/
theorem listParetoOpt_append_perm_merge (prec : X → X → Prop)
    [Std.Irrefl prec] [IsTrans X prec] [DecidableEq X] [DecidableRel prec] (xs ys : List X) :
    (listParetoOpt prec (xs ++ ys)).Perm
      (merge prec (listParetoOpt prec xs) (listParetoOpt prec ys)) := by
  refine (List.perm_ext_iff_of_nodup (listParetoOpt_nodup prec (xs ++ ys))
    (merge_nodup prec (listParetoOpt prec xs)
      (listParetoOpt_isParetoOptOfList prec ys).2.1 (listParetoOpt_nodup prec ys))).mpr ?_
  intro z; rw [← List.mem_toFinset, ← List.mem_toFinset, listParetoOpt_append_toFinset_eq_merge]

/-- Divide-and-conquer union identity for `paretoOpt` on `Finset X`. -/
theorem paretoOpt_union (prec : X → X → Prop)
    [Std.Irrefl prec] [IsTrans X prec] [DecidableEq X] [DecidableRel prec]
    (xs ys : Finset X) :
    paretoOpt prec (xs ∪ ys) = paretoOpt prec (paretoOpt prec xs ∪ paretoOpt prec ys) := by
  symm; rw [← isParetoOptOf_iff_eq_paretoOpt]
  refine ⟨(paretoOpt_subset prec _).trans
    (Finset.union_subset_union (paretoOpt_subset prec xs) (paretoOpt_subset prec ys)),
    paretoOpt_isIndiff prec _, ?_⟩
  intro z hz hnz
  by_cases hz_u : z ∈ paretoOpt prec xs ∪ paretoOpt prec ys
  · exact paretoOpt_dominates_compl prec _ z hz_u hnz
  · rw [Finset.mem_union, not_or] at hz_u
    rcases Finset.mem_union.mp hz with hzx | hzy
    · obtain ⟨p, hp, hpz⟩ := paretoOpt_dominates_compl prec xs z hzx hz_u.1
      have hp_u : p ∈ paretoOpt prec xs ∪ paretoOpt prec ys := Finset.mem_union_left _ hp
      rcases mem_paretoOpt_or_dominatesElem (prec := prec) hp_u with hp_opt | ⟨u, hu, hup⟩
      · exact ⟨p, hp_opt, hpz⟩
      · exact ⟨u, hu, trans_of prec hup hpz⟩
    · obtain ⟨q, hq, hqz⟩ := paretoOpt_dominates_compl prec ys z hzy hz_u.2
      have hq_u : q ∈ paretoOpt prec xs ∪ paretoOpt prec ys := Finset.mem_union_right _ hq
      rcases mem_paretoOpt_or_dominatesElem (prec := prec) hq_u with hq_opt | ⟨u, hu, huq⟩
      · exact ⟨q, hq_opt, hqz⟩
      · exact ⟨u, hu, trans_of prec huq hqz⟩

end IncrementalThinning

/-! ### Planar seven-point configuration and non-transitivity of indifference -/

section PlanarConfigurationAndNonTransitivity

private theorem fin2_lt_iff {B : Type*} [Preorder B] {x y : Fin 2 → B} :
    x < y ↔ x 0 ≤ y 0 ∧ x 1 ≤ y 1 ∧ (x 0 < y 0 ∨ x 1 < y 1) := by
  rw [Pi.lt_def, Pi.le_def]; simp only [Fin.forall_fin_two, Fin.exists_fin_two]; tauto

/-- First front point `(-1, 5/2)` in `Fin 2 → ℝ`. -/
noncomputable def figP1 : Fin 2 → ℝ := ![-1, 5 / 2]

/-- Second front point `(1, 3/4)` in `Fin 2 → ℝ`. -/
noncomputable def figP2 : Fin 2 → ℝ := ![1, 3 / 4]

/-- Third front point `(3/2, -1/2)` in `Fin 2 → ℝ`. -/
noncomputable def figP3 : Fin 2 → ℝ := ![3 / 2, -1 / 2]

/-- Fourth front point `(7/2, -1)` in `Fin 2 → ℝ`. -/
noncomputable def figP4 : Fin 2 → ℝ := ![7 / 2, -1]

/-- First dominated point `(1, 3/2)` in `Fin 2 → ℝ`. -/
noncomputable def figQ1 : Fin 2 → ℝ := ![1, 3 / 2]

/-- Second dominated point `(2, 1/2)` in `Fin 2 → ℝ`. -/
noncomputable def figQ2 : Fin 2 → ℝ := ![2, 1 / 2]

/-- Third dominated point `(5/2, 2)` in `Fin 2 → ℝ`. -/
noncomputable def figQ3 : Fin 2 → ℝ := ![5 / 2, 2]

theorem figP1_def : figP1 = ![-1, 5 / 2] := rfl
theorem figP2_def : figP2 = ![1, 3 / 4] := rfl
theorem figP3_def : figP3 = ![3 / 2, -1 / 2] := rfl
theorem figP4_def : figP4 = ![7 / 2, -1] := rfl
theorem figQ1_def : figQ1 = ![1, 3 / 2] := rfl
theorem figQ2_def : figQ2 = ![2, 1 / 2] := rfl
theorem figQ3_def : figQ3 = ![5 / 2, 2] := rfl

/-- Four-element Pareto front `{figP1, figP2, figP3, figP4}` in `Fin 2 → ℝ`. -/
noncomputable def figFront : Finset (Fin 2 → ℝ) := {figP1, figP2, figP3, figP4}

theorem figFront_def : figFront = {figP1, figP2, figP3, figP4} := rfl

/-- Full seven-point planar configuration `{figP1, figP2, figP3, figP4, figQ1, figQ2, figQ3}`. -/
noncomputable def figAll : Finset (Fin 2 → ℝ) :=
  {figP1, figP2, figP3, figP4, figQ1, figQ2, figQ3}

theorem figAll_def : figAll = {figP1, figP2, figP3, figP4, figQ1, figQ2, figQ3} := rfl

/-- Point `figQ1` strictly dominates `figQ3` in the product order on `Fin 2 → ℝ`. -/
theorem figQ1_lt_figQ3 : figQ1 < figQ3 := by rw [fin2_lt_iff, figQ1_def, figQ3_def]; norm_num

/-- Point `figQ2` strictly dominates `figQ3` in the product order on `Fin 2 → ℝ`. -/
theorem figQ2_lt_figQ3 : figQ2 < figQ3 := by rw [fin2_lt_iff, figQ2_def, figQ3_def]; norm_num

/-- Points `figQ1` and `figQ2` are mutually indifferent under `<` on `Fin 2 → ℝ`. -/
theorem indiff_figQ1_figQ2 : Indiff (· < ·) figQ1 figQ2 := by
  rw [indiff_iff, fin2_lt_iff, fin2_lt_iff, figQ1_def, figQ2_def]; norm_num

/-- Point `figP2` strictly dominates `figQ1` in the product order on `Fin 2 → ℝ`. -/
theorem figP2_lt_figQ1 : figP2 < figQ1 := by rw [fin2_lt_iff, figP2_def, figQ1_def]; norm_num

/-- Point `figP2` strictly dominates `figQ3` in the product order on `Fin 2 → ℝ`. -/
theorem figP2_lt_figQ3 : figP2 < figQ3 := by rw [fin2_lt_iff, figP2_def, figQ3_def]; norm_num

/-- Point `figP3` strictly dominates `figQ2` in the product order on `Fin 2 → ℝ`. -/
theorem figP3_lt_figQ2 : figP3 < figQ2 := by rw [fin2_lt_iff, figP3_def, figQ2_def]; norm_num

/-- Point `figP3` strictly dominates `figQ3` in the product order on `Fin 2 → ℝ`. -/
theorem figP3_lt_figQ3 : figP3 < figQ3 := by rw [fin2_lt_iff, figP3_def, figQ3_def]; norm_num

/-- Points `figQ1` and `figP1` are mutually indifferent under `<` on `Fin 2 → ℝ`. -/
theorem indiff_figQ1_figP1 : Indiff (· < ·) figQ1 figP1 := by
  rw [indiff_iff, fin2_lt_iff, fin2_lt_iff, figQ1_def, figP1_def]; norm_num

/-- Points `figP1` and `figQ3` are mutually indifferent under `<` on `Fin 2 → ℝ`. -/
theorem indiff_figP1_figQ3 : Indiff (· < ·) figP1 figQ3 := by
  rw [indiff_iff, fin2_lt_iff, fin2_lt_iff, figP1_def, figQ3_def]; norm_num

/-- Witness of non-transitivity of `Indiff (· < ·)` on `Fin 2 → ℝ` via `figQ1`, `figP1`, and
`figQ3`: `figQ1` is indifferent to `figP1` and `figP1` is indifferent to `figQ3`, while
`figQ1 < figQ3` so `figQ1` and `figQ3` are not indifferent. -/
theorem figQ1_figP1_figQ3_not_indiff_trans :
    Indiff (· < ·) figQ1 figP1 ∧ Indiff (· < ·) figP1 figQ3 ∧ ¬ Indiff (· < ·) figQ1 figQ3 :=
  ⟨indiff_figQ1_figP1, indiff_figP1_figQ3, not_indiff_of_left figQ1_lt_figQ3⟩

/-- Mutual indifference `Indiff (· < ·)` on `Fin 2 → ℝ` is not transitive. -/
theorem not_isTrans_indiff_real2 : ¬ IsTrans (Fin 2 → ℝ) (Indiff (· < ·)) := fun h ↦
  figQ1_figP1_figQ3_not_indiff_trans.2.2
    (h.trans figQ1 figP1 figQ3 indiff_figQ1_figP1 indiff_figP1_figQ3)

/-- Mutual indifference `Indiff (· < ·)` on `Fin 2 → ℤ` is not transitive. -/
theorem not_isTrans_indiff_int2 : ¬ IsTrans (Fin 2 → ℤ) (Indiff (· < ·)) := by
  intro h
  let x : Fin 2 → ℤ := ![1, 2]
  let y : Fin 2 → ℤ := ![0, 3]
  let z : Fin 2 → ℤ := ![2, 2]
  have hxy : Indiff (· < ·) x y := by rw [indiff_iff, fin2_lt_iff, fin2_lt_iff]; decide
  have hyz : Indiff (· < ·) y z := by rw [indiff_iff, fin2_lt_iff, fin2_lt_iff]; decide
  have hxz : x < z := by rw [fin2_lt_iff]; decide
  exact not_indiff_of_left hxz (h.trans x y z hxy hyz)

/-- The four-point set `figFront = {figP1, figP2, figP3, figP4}` is the Pareto optimal subset of
the seven-point configuration `figAll = {figP1, figP2, figP3, figP4, figQ1, figQ2, figQ3}` in
`Fin 2 → ℝ`. -/
theorem figFront_isParetoOptOf_figAll : IsParetoOptOf (· < ·) figFront figAll := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; rw [figFront_def] at hx; rw [figAll_def]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  · rw [isIndiff_iff_forall_not, figFront_def]
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      · rw [fin2_lt_iff]; norm_num [figP1_def, figP2_def, figP3_def, figP4_def]
  · intro x hx hnx
    rw [figAll_def] at hx; rw [figFront_def] at hnx ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hnx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hnx (Or.inl rfl)).elim
    · exact (hnx (Or.inr (Or.inl rfl))).elim
    · exact (hnx (Or.inr (Or.inr (Or.inl rfl)))).elim
    · exact (hnx (Or.inr (Or.inr (Or.inr rfl)))).elim
    · exact ⟨figP2, by simp, figP2_lt_figQ1⟩
    · exact ⟨figP3, by simp, figP3_lt_figQ2⟩
    · exact ⟨figP2, by simp, figP2_lt_figQ3⟩

/-- Evaluating `paretoOpt` on `figAll` under any decidability witness for `<` on `Fin 2 → ℝ`
yields `figFront`. -/
theorem paretoOpt_figAll_eq_figFront
    [DecidableRel ((· < ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop)] :
    paretoOpt (· < ·) figAll = figFront :=
  (isParetoOptOf_iff_eq_paretoOpt.mp figFront_isParetoOptOf_figAll).symm

end PlanarConfigurationAndNonTransitivity

end Papers.arxiv_2503_18561
