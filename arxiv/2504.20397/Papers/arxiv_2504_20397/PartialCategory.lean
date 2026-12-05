module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Stokes, "On DR-semigroups satisfying
   the ample conditions", arXiv:2504.20397, https://arxiv.org/abs/2504.20397. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Image
public import Mathlib.Order.Basic

/-!
# Partial Semigroups and Partial Categories

Object-free partial semigroups, partial categories, small categories, saturated subsets of
partial categories, and concrete examples (preordered posetal categories, bounded integer
intervals, and bounded-length paths in a quiver) from Section 1.1 of Tim Stokes,
*On DR-semigroups satisfying the ample conditions* (`arXiv:2504.20397`).

## Main declarations

- `PartialSemigroup`, `PartialSemigroup.Comp`, `PartialSemigroup.comp?_assoc_iff`,
  `PartialSemigroup.comp_of_comp?_bind_left`, `PartialSemigroup.comp_of_comp?_bind_right`.
- `PartialCategory`, `PartialCategory.projections`, `PartialCategory.ran_dom`,
  `PartialCategory.dom_ran`, `PartialCategory.dom_eq_of_comp?_eq_some`,
  `PartialCategory.ran_eq_of_comp?_eq_some`, `PartialCategory.IsCategory`.
- `PartialCategory.IsSaturated`, `PartialCategory.saturatedPartialCategory`.
- `PartialCategory.preorderCategory`, `PartialCategory.isCategory_preorderCategory`,
  `PartialCategory.isSaturated_preorderCategory_iff`, `PartialCategory.boundedIntSet`,
  `PartialCategory.isSaturated_boundedIntSet`, `PartialCategory.boundedIntPartialCategory`,
  `PartialCategory.not_isCategory_boundedIntPartialCategory_three`.
- `PartialCategory.QuiverPathObj`, `PartialCategory.quiverPathCategory`,
  `PartialCategory.isCategory_quiverPathCategory`, `PartialCategory.boundedQuiverPaths`,
  `PartialCategory.isSaturated_boundedQuiverPaths`,
  `PartialCategory.boundedQuiverPathPartialCategory`.

## Source correspondence

- `DRampleRev.tex` Section 1.1:
  - Partial semigroups and partial categories (`(PC1)`–`(PC3)`): `PartialSemigroup`,
    `PartialCategory`, `PartialCategory.IsCategory`, `PartialCategory.ran_dom`,
    `PartialCategory.dom_ran`, `PartialCategory.dom_eq_of_comp?_eq_some`,
    `PartialCategory.ran_eq_of_comp?_eq_some`.
  - Example `\ref{eg:sat}` and Proposition 1.1: `PartialCategory.IsSaturated`,
    `PartialCategory.saturatedPartialCategory`.
  - Posetal category of a preordered set and bounded integer interval partial category `P_n`:
    `PartialCategory.preorderCategory`, `PartialCategory.isCategory_preorderCategory`,
    `PartialCategory.isSaturated_preorderCategory_iff`,
    `PartialCategory.boundedIntPartialCategory`,
    `PartialCategory.not_isCategory_boundedIntPartialCategory_three`.
  - Path category of a directed graph and bounded-length paths `C_n`:
    `PartialCategory.quiverPathCategory`, `PartialCategory.isCategory_quiverPathCategory`,
    `PartialCategory.isSaturated_boundedQuiverPaths`,
    `PartialCategory.boundedQuiverPathPartialCategory`.
-/

public section

namespace Papers.arxiv_2504_20397

universe u v

/-! ### Partial Semigroups -/

/-- A partial semigroup `(S, ∘)` whose partial binary operation `comp? : S → S → Option S`
satisfies `x ∘ (y ∘ z) = (x ∘ y) ∘ z` in the Kleisli sense (one side is defined if and only
if the other is, and then they are equal). -/
@[ext] structure PartialSemigroup (S : Type u) where
  /-- Partial binary operation returning `none` when undefined. -/
  comp? : S → S → Option S
  /-- Associativity of partial composition: `x ∘ (y ∘ z)` equals `(x ∘ y) ∘ z`. -/
  comp?_assoc : ∀ x y z : S, (comp? y z).bind (comp? x ·) = (comp? x y).bind (comp? · z)

namespace PartialSemigroup

variable {S : Type u} (P : PartialSemigroup S)

/-- Composability predicate asserting that `x ∘ y` is defined. -/
def Comp (x y : S) : Prop := (P.comp? x y).isSome

lemma comp_def (x y : S) : P.Comp x y = ((P.comp? x y).isSome = true) := by rfl

@[simp, grind =]
lemma comp_iff_isSome {x y : S} : P.Comp x y ↔ (P.comp? x y).isSome := by rfl

lemma comp_iff_exists {x y : S} : P.Comp x y ↔ ∃ z, P.comp? x y = some z := by
  exact Option.isSome_iff_exists

lemma comp_of_comp?_eq_some {x y z : S} (h : P.comp? x y = some z) : P.Comp x y := by
  simp [Comp, h]

/-- Kleisli associativity holds if and only if `x ∘ (y ∘ z)` and `(x ∘ y) ∘ z` are defined
simultaneously and agree whenever defined. -/
theorem comp?_assoc_iff (comp? : S → S → Option S) (x y z : S) :
    (comp? y z).bind (comp? x ·) = (comp? x y).bind (comp? · z) ↔
      (((comp? y z).bind (comp? x ·)).isSome ↔ ((comp? x y).bind (comp? · z)).isSome) ∧
        ∀ (h1 : ((comp? y z).bind (comp? x ·)).isSome)
          (h2 : ((comp? x y).bind (comp? · z)).isSome),
          ((comp? y z).bind (comp? x ·)).get h1 = ((comp? x y).bind (comp? · z)).get h2 := by
  refine ⟨fun h ↦ ⟨by rw [h], fun h1 h2 ↦ by grind⟩, fun ⟨hiff, hval⟩ ↦ ?_⟩
  cases ha : (comp? y z).bind (comp? x ·) <;> cases hb : (comp? x y).bind (comp? · z) <;>
    simp_all

/-- If `(x ∘ y) ∘ z` is defined, then `x ∘ y` and `y ∘ z` are both defined. -/
lemma comp_of_comp?_bind_left {x y z w : S}
    (h : (P.comp? x y).bind (P.comp? · z) = some w) : P.Comp x y ∧ P.Comp y z := by
  have h1 : P.Comp x y := by
    cases hxy : P.comp? x y <;> simp_all [Comp]
  have h2 : P.Comp y z := by
    rw [← P.comp?_assoc] at h
    cases hyz : P.comp? y z <;> simp_all [Comp]
  exact ⟨h1, h2⟩

/-- If `x ∘ (y ∘ z)` is defined, then `x ∘ y` and `y ∘ z` are both defined. -/
lemma comp_of_comp?_bind_right {x y z w : S}
    (h : (P.comp? y z).bind (P.comp? x ·) = some w) : P.Comp x y ∧ P.Comp y z := by
  rw [P.comp?_assoc] at h
  exact P.comp_of_comp?_bind_left h

end PartialSemigroup

/-! ### Partial Categories -/

/-- An object-free small partial category `(C, ∘, D, R)` satisfying `(PC1)`–`(PC3)`. -/
@[ext] structure PartialCategory (C : Type u) extends PartialSemigroup C where
  /-- Domain operation `D : C → C`. -/
  dom : C → C
  /-- Range operation `R : C → C`. -/
  ran : C → C
  /-- `(PC1)` left identity: `D(x) ∘ x = x`. -/
  dom_comp? : ∀ x : C, comp? (dom x) x = some x
  /-- `(PC1)` right identity: `x ∘ R(x) = x`. -/
  comp?_ran : ∀ x : C, comp? x (ran x) = some x
  /-- `(PC2)`: if `x ∘ y` is defined then `R(x) = D(y)`. -/
  ran_eq_dom_of_comp : ∀ {x y : C}, (comp? x y).isSome → ran x = dom y

namespace PartialCategory

variable {C : Type u} (P : PartialCategory C)

attribute [local simp] dom_comp? comp?_ran

/-- The set of identity elements (projections) `D(C) = {D(x) | x ∈ C}` of a partial category. -/
def projections : Set C := Set.range P.dom

lemma projections_def : P.projections = Set.range P.dom := by rfl

@[grind =]
lemma mem_projections_iff {e : C} : e ∈ P.projections ↔ ∃ x : C, P.dom x = e := by rfl

@[simp]
lemma dom_mem_projections (x : C) : P.dom x ∈ P.projections := ⟨x, rfl⟩

/-- `(PC1)` left composability: `D(x) ∘ x` is defined. -/
lemma comp_dom_self (x : C) : P.Comp (P.dom x) x := by
  simp [PartialSemigroup.Comp]

/-- `(PC1)` right composability: `x ∘ R(x)` is defined. -/
lemma comp_self_ran (x : C) : P.Comp x (P.ran x) := by
  simp [PartialSemigroup.Comp]

/-- `R(D(x)) = D(x)` in any partial category. -/
@[simp]
theorem ran_dom (x : C) : P.ran (P.dom x) = P.dom x :=
  P.ran_eq_dom_of_comp (P.comp_dom_self x)

/-- `D(R(x)) = R(x)` in any partial category. -/
@[simp]
theorem dom_ran (x : C) : P.dom (P.ran x) = P.ran x :=
  (P.ran_eq_dom_of_comp (P.comp_self_ran x)).symm

/-- `D(D(x)) = D(x)` in any partial category. -/
@[simp]
theorem dom_dom (x : C) : P.dom (P.dom x) = P.dom x := by
  rw [← P.ran_dom x, P.dom_ran]

/-- `R(R(x)) = R(x)` in any partial category. -/
@[simp]
theorem ran_ran (x : C) : P.ran (P.ran x) = P.ran x := by
  rw [← P.dom_ran x, P.ran_dom]

@[simp]
lemma ran_mem_projections (x : C) : P.ran x ∈ P.projections := ⟨P.ran x, P.dom_ran x⟩

lemma dom_eq_self_of_mem_projections {e : C} (he : e ∈ P.projections) : P.dom e = e := by
  rcases he with ⟨x, rfl⟩
  exact P.dom_dom x

lemma ran_eq_self_of_mem_projections {e : C} (he : e ∈ P.projections) : P.ran e = e := by
  rcases he with ⟨x, rfl⟩
  exact P.ran_dom x

/-- `D(x) ∘ D(x) = D(x)` in any partial category. -/
@[simp]
theorem dom_comp?_dom (x : C) : P.comp? (P.dom x) (P.dom x) = some (P.dom x) := by
  calc
    P.comp? (P.dom x) (P.dom x) = P.comp? (P.dom x) (P.ran (P.dom x)) := by rw [P.ran_dom]
    _ = some (P.dom x) := P.comp?_ran (P.dom x)

/-- `R(x) ∘ R(x) = R(x)` in any partial category. -/
@[simp]
theorem ran_comp?_ran (x : C) : P.comp? (P.ran x) (P.ran x) = some (P.ran x) := by
  calc
    P.comp? (P.ran x) (P.ran x) = P.comp? (P.dom (P.ran x)) (P.ran x) := by rw [P.dom_ran]
    _ = some (P.ran x) := P.dom_comp? (P.ran x)

/-- If `e ∈ D(C)`, then `e ∘ e = e`. -/
lemma comp?_self_of_mem_projections {e : C} (he : e ∈ P.projections) :
    P.comp? e e = some e := by
  rcases he with ⟨x, rfl⟩
  exact P.dom_comp?_dom x

/-- If `x ∘ y = some z` in a partial category, then `D(z) = D(x)`. -/
theorem dom_eq_of_comp?_eq_some {x y z : C} (h : P.comp? x y = some z) :
    P.dom z = P.dom x := by
  have h1 : (P.comp? (P.dom z) x).bind (P.comp? · y) = some z := by
    rw [← P.comp?_assoc, h, Option.bind_some, P.dom_comp?]
  have hcomp : P.Comp (P.dom z) x := (P.comp_of_comp?_bind_left h1).1
  calc
    P.dom z = P.ran (P.dom z) := (P.ran_dom z).symm
    _ = P.dom x := P.ran_eq_dom_of_comp hcomp

/-- If `x ∘ y = some z` in a partial category, then `R(z) = R(y)`. -/
theorem ran_eq_of_comp?_eq_some {x y z : C} (h : P.comp? x y = some z) :
    P.ran z = P.ran y := by
  have h1 : (P.comp? y (P.ran z)).bind (P.comp? x ·) = some z := by
    rw [P.comp?_assoc, h, Option.bind_some, P.comp?_ran]
  have hcomp : P.Comp y (P.ran z) := (P.comp_of_comp?_bind_right h1).2
  calc
    P.ran z = P.dom (P.ran z) := (P.dom_ran z).symm
    _ = P.ran y := (P.ran_eq_dom_of_comp hcomp).symm

/-- A partial category is an object-free *category* when `x ∘ y` is defined if and only
if `R(x) = D(y)`. -/
def IsCategory : Prop := ∀ x y : C, P.Comp x y ↔ P.ran x = P.dom y

lemma isCategory_def : P.IsCategory = (∀ x y : C, P.Comp x y ↔ P.ran x = P.dom y) := by rfl

@[simp, grind =]
lemma isCategory_iff : P.IsCategory ↔ ∀ x y : C, P.Comp x y ↔ P.ran x = P.dom y := by rfl

/-! ### Saturated Subsets and Proposition 1.1 -/

/-- A subset `S ⊆ C` of a partial category is *saturated* if `a ∘ b ∈ S` implies `a, b ∈ S`. -/
def IsSaturated (S : Set C) : Prop :=
  ∀ {a b c : C}, P.comp? a b = some c → c ∈ S → a ∈ S ∧ b ∈ S

lemma isSaturated_def (S : Set C) :
    P.IsSaturated S = (∀ {a b c : C}, P.comp? a b = some c → c ∈ S → a ∈ S ∧ b ∈ S) := by rfl

@[simp, grind =]
lemma isSaturated_iff {S : Set C} :
    P.IsSaturated S ↔ ∀ {a b c : C}, P.comp? a b = some c → c ∈ S → a ∈ S ∧ b ∈ S := by rfl

lemma dom_mem_of_isSaturated {S : Set C} (hS : P.IsSaturated S) {x : C} (hx : x ∈ S) :
    P.dom x ∈ S :=
  (hS (P.dom_comp? x) hx).1

lemma ran_mem_of_isSaturated {S : Set C} (hS : P.IsSaturated S) {x : C} (hx : x ∈ S) :
    P.ran x ∈ S :=
  (hS (P.comp?_ran x) hx).2

private noncomputable def saturComp? {S : Set C} (s t : S) : Option S := by
  classical
  exact (P.comp? s.1 t.1).bind (fun c ↦ if hc : c ∈ S then some ⟨c, hc⟩ else none)

private lemma saturComp?_of_none {S : Set C} {s t : S} (h : P.comp? s.1 t.1 = none) :
    P.saturComp? s t = none := by
  unfold saturComp?
  simp [h]

private lemma saturComp?_of_some_mem {S : Set C} {s t : S} {c : C}
    (h : P.comp? s.1 t.1 = some c) (hc : c ∈ S) :
    P.saturComp? s t = some ⟨c, hc⟩ := by
  unfold saturComp?
  simp [h, hc]

private lemma saturComp?_of_some_notMem {S : Set C} {s t : S} {c : C}
    (h : P.comp? s.1 t.1 = some c) (hc : c ∉ S) :
    P.saturComp? s t = none := by
  unfold saturComp?
  simp [h, hc]

/-- A saturated subset `S` of a partial category (in particular, of a small category) carries
a partial category structure under restricted composition `s · t = s ∘ t` (defined iff
`s ∘ t ∈ S`) and induced domain and range operations. -/
noncomputable def saturatedPartialCategory {S : Set C} (hS : P.IsSaturated S) :
    PartialCategory S where
  comp? := P.saturComp?
  comp?_assoc x y z := by
    cases hyz : P.comp? y.1 z.1 with
    | none =>
      rw [P.saturComp?_of_none hyz, Option.bind_none]
      have h1 : (P.comp? y.1 z.1).bind (P.comp? x.1 ·) = none := by simp [hyz]
      rw [P.comp?_assoc] at h1
      cases hxy : P.comp? x.1 y.1 with
      | none => rw [P.saturComp?_of_none hxy, Option.bind_none]
      | some u =>
        rw [hxy, Option.bind_some] at h1
        by_cases hu : u ∈ S
        · rw [P.saturComp?_of_some_mem hxy hu, Option.bind_some, P.saturComp?_of_none h1]
        · rw [P.saturComp?_of_some_notMem hxy hu, Option.bind_none]
    | some v =>
      have h1 : (P.comp? y.1 z.1).bind (P.comp? x.1 ·) = P.comp? x.1 v := by simp [hyz]
      rw [P.comp?_assoc] at h1
      cases hxy : P.comp? x.1 y.1 with
      | none =>
        rw [hxy, Option.bind_none] at h1
        rw [P.saturComp?_of_none hxy, Option.bind_none]
        by_cases hv : v ∈ S
        · rw [P.saturComp?_of_some_mem hyz hv, Option.bind_some, P.saturComp?_of_none h1.symm]
        · rw [P.saturComp?_of_some_notMem hyz hv, Option.bind_none]
      | some u =>
        rw [hxy, Option.bind_some] at h1
        cases hxv : P.comp? x.1 v with
        | none =>
          rw [hxv] at h1
          have h1' : P.comp? u z.1 = none := h1
          by_cases hv : v ∈ S
          · rw [P.saturComp?_of_some_mem hyz hv, Option.bind_some, P.saturComp?_of_none hxv]
            by_cases hu : u ∈ S
            · rw [P.saturComp?_of_some_mem hxy hu, Option.bind_some, P.saturComp?_of_none h1']
            · rw [P.saturComp?_of_some_notMem hxy hu, Option.bind_none]
          · rw [P.saturComp?_of_some_notMem hyz hv, Option.bind_none]
            by_cases hu : u ∈ S
            · rw [P.saturComp?_of_some_mem hxy hu, Option.bind_some, P.saturComp?_of_none h1']
            · rw [P.saturComp?_of_some_notMem hxy hu, Option.bind_none]
        | some w =>
          rw [hxv] at h1
          have h1' : P.comp? u z.1 = some w := h1
          by_cases hw : w ∈ S
          · have hv : v ∈ S := (hS hxv hw).2
            have hu : u ∈ S := (hS h1' hw).1
            rw [P.saturComp?_of_some_mem hyz hv, Option.bind_some,
              P.saturComp?_of_some_mem hxv hw,
              P.saturComp?_of_some_mem hxy hu, Option.bind_some,
              P.saturComp?_of_some_mem h1' hw]
          · by_cases hv : v ∈ S
            · rw [P.saturComp?_of_some_mem hyz hv, Option.bind_some,
                P.saturComp?_of_some_notMem hxv hw]
              by_cases hu : u ∈ S
              · rw [P.saturComp?_of_some_mem hxy hu, Option.bind_some,
                  P.saturComp?_of_some_notMem h1' hw]
              · rw [P.saturComp?_of_some_notMem hxy hu, Option.bind_none]
            · rw [P.saturComp?_of_some_notMem hyz hv, Option.bind_none]
              by_cases hu : u ∈ S
              · rw [P.saturComp?_of_some_mem hxy hu, Option.bind_some,
                  P.saturComp?_of_some_notMem h1' hw]
              · rw [P.saturComp?_of_some_notMem hxy hu, Option.bind_none]
  dom s := ⟨P.dom s.1, P.dom_mem_of_isSaturated hS s.2⟩
  ran s := ⟨P.ran s.1, P.ran_mem_of_isSaturated hS s.2⟩
  dom_comp? x := P.saturComp?_of_some_mem (P.dom_comp? x.1) x.2
  comp?_ran x := P.saturComp?_of_some_mem (P.comp?_ran x.1) x.2
  ran_eq_dom_of_comp {x y} hxy := by
    have hcomp : P.Comp x.1 y.1 := by
      cases h : P.comp? x.1 y.1 with
      | none => rw [P.saturComp?_of_none h] at hxy; simp at hxy
      | some c => simp [PartialSemigroup.Comp, h]
    exact Subtype.ext (P.ran_eq_dom_of_comp hcomp)

@[simp]
lemma saturatedPartialCategory_dom {S : Set C} (hS : P.IsSaturated S) (x : S) :
    ((P.saturatedPartialCategory hS).dom x).1 = P.dom x.1 := by rfl

@[simp]
lemma saturatedPartialCategory_ran {S : Set C} (hS : P.IsSaturated S) (x : S) :
    ((P.saturatedPartialCategory hS).ran x).1 = P.ran x.1 := by rfl

lemma saturatedPartialCategory_comp?_eq_some_iff {P : PartialCategory C} {S : Set C}
    (hS : P.IsSaturated S) {x y z : S} :
    (P.saturatedPartialCategory hS).comp? x y = some z ↔ P.comp? x.1 y.1 = some z.1 := by
  change P.saturComp? x y = some z ↔ _
  cases h : P.comp? x.1 y.1 with
  | none => rw [P.saturComp?_of_none h]; simp
  | some c =>
    by_cases hc : c ∈ S
    · rw [P.saturComp?_of_some_mem h hc]
      simp [Subtype.ext_iff]
    · rw [P.saturComp?_of_some_notMem h hc]
      simp only [reduceCtorEq, Option.some.injEq, false_iff]
      intro hcz
      exact hc (hcz ▸ z.2)

/-! ### Posetal Categories and Bounded Integer Intervals -/

/-- The small posetal category `{(x, y) ∈ X × X | x ≤ y}` of a preordered set `(X, ≤)`. -/
noncomputable def preorderCategory (X : Type u) [Preorder X] :
    PartialCategory {p : X × X // p.1 ≤ p.2} where
  comp? a b := by
    classical
    exact if h : a.1.2 = b.1.1 then
      some ⟨(a.1.1, b.1.2), le_trans a.2 (h ▸ b.2)⟩
    else
      none
  comp?_assoc a b c := by
    classical
    by_cases hbc : b.1.2 = c.1.1 <;> by_cases hab : a.1.2 = b.1.1 <;> simp [hab, hbc]
  dom a := ⟨(a.1.1, a.1.1), le_rfl⟩
  ran a := ⟨(a.1.2, a.1.2), le_rfl⟩
  dom_comp? a := by
    classical
    simp
  comp?_ran a := by
    classical
    simp
  ran_eq_dom_of_comp {a b} hab := by
    classical
    by_cases h : a.1.2 = b.1.1
    · exact Subtype.ext (Prod.ext h h)
    · simp [h] at hab

@[simp]
lemma preorderCategory_dom {X : Type u} [Preorder X] (a : {p : X × X // p.1 ≤ p.2}) :
    ((preorderCategory X).dom a).1 = (a.1.1, a.1.1) := by rfl

@[simp]
lemma preorderCategory_ran {X : Type u} [Preorder X] (a : {p : X × X // p.1 ≤ p.2}) :
    ((preorderCategory X).ran a).1 = (a.1.2, a.1.2) := by rfl

lemma preorderCategory_comp?_eq_some_iff {X : Type u} [Preorder X]
    {a b c : {p : X × X // p.1 ≤ p.2}} :
    (preorderCategory X).comp? a b = some c ↔
      a.1.2 = b.1.1 ∧ c.1 = (a.1.1, b.1.2) := by
  classical
  change (if h : a.1.2 = b.1.1 then
    some ⟨(a.1.1, b.1.2), le_trans a.2 (h ▸ b.2)⟩ else none) = some c ↔ _
  by_cases h : a.1.2 = b.1.1
  · simp [h, Subtype.ext_iff, eq_comm]
  · simp [h]

/-- The posetal partial category of a preordered set is a category. -/
theorem isCategory_preorderCategory (X : Type u) [Preorder X] :
    (preorderCategory X).IsCategory := by
  classical
  intro a b
  constructor
  · intro hab
    exact (preorderCategory X).ran_eq_dom_of_comp hab
  · intro h
    have h1 : a.1.2 = b.1.1 := congrArg (fun p ↦ p.1.1) h
    rw [PartialSemigroup.comp_iff_exists]
    exact ⟨⟨(a.1.1, b.1.2), le_trans a.2 (h1 ▸ b.2)⟩,
      preorderCategory_comp?_eq_some_iff.mpr ⟨h1, rfl⟩⟩

/-- Characterization of saturated subsets of `preorderCategory X`: `S` is saturated iff
whenever `(x, z) ∈ S` and `x ≤ y ≤ z`, both `(x, y)` and `(y, z)` belong to `S`. -/
theorem isSaturated_preorderCategory_iff {X : Type u} [Preorder X]
    {S : Set {p : X × X // p.1 ≤ p.2}} :
    (preorderCategory X).IsSaturated S ↔
      ∀ {x y z : X} (hxy : x ≤ y) (hyz : y ≤ z),
        (⟨(x, z), le_trans hxy hyz⟩ : {p : X × X // p.1 ≤ p.2}) ∈ S →
          (⟨(x, y), hxy⟩ : {p : X × X // p.1 ≤ p.2}) ∈ S ∧
          (⟨(y, z), hyz⟩ : {p : X × X // p.1 ≤ p.2}) ∈ S := by
  constructor
  · intro hS x y z hxy hyz hxz
    have hcomp :
        (preorderCategory X).comp? ⟨(x, y), hxy⟩ ⟨(y, z), hyz⟩ =
          some ⟨(x, z), le_trans hxy hyz⟩ :=
      preorderCategory_comp?_eq_some_iff.mpr ⟨rfl, rfl⟩
    exact hS hcomp hxz
  · intro h a b c hab hc
    rcases preorderCategory_comp?_eq_some_iff.mp hab with ⟨heq, hc_eq⟩
    have hc_eq' : (⟨(a.1.1, b.1.2), le_trans a.2 (heq ▸ b.2)⟩ : {p : X × X // p.1 ≤ p.2}) = c :=
      Subtype.ext hc_eq.symm
    have hres := h a.2 (heq ▸ b.2) (hc_eq'.symm ▸ hc)
    have ha_eq : (⟨(a.1.1, a.1.2), a.2⟩ : {p : X × X // p.1 ≤ p.2}) = a :=
      Subtype.ext (Prod.ext rfl rfl)
    have hb_eq : (⟨(a.1.2, b.1.2), heq ▸ b.2⟩ : {p : X × X // p.1 ≤ p.2}) = b :=
      Subtype.ext (Prod.ext heq rfl)
    exact ⟨ha_eq ▸ hres.1, hb_eq ▸ hres.2⟩

/-- For `n : ℕ`, the set `P_n = {(x, y) ∈ ℤ × ℤ | x ≤ y ∧ y - x < n}` of bounded integer
intervals. -/
def boundedIntSet (n : ℕ) : Set {p : ℤ × ℤ // p.1 ≤ p.2} :=
  {p | p.1.2 - p.1.1 < (n : ℤ)}

lemma boundedIntSet_def (n : ℕ) :
    boundedIntSet n = {p : {p : ℤ × ℤ // p.1 ≤ p.2} | p.1.2 - p.1.1 < (n : ℤ)} := by rfl

@[simp, grind =]
lemma mem_boundedIntSet_iff {n : ℕ} {p : {p : ℤ × ℤ // p.1 ≤ p.2}} :
    p ∈ boundedIntSet n ↔ p.1.2 - p.1.1 < (n : ℤ) := by rfl

/-- `boundedIntSet n` is saturated in `preorderCategory ℤ`. -/
theorem isSaturated_boundedIntSet (n : ℕ) :
    (preorderCategory ℤ).IsSaturated (boundedIntSet n) := by
  rw [isSaturated_preorderCategory_iff]
  intro x y z hxy hyz hxz
  rw [mem_boundedIntSet_iff] at hxz ⊢
  rw [mem_boundedIntSet_iff]
  change z - x < (n : ℤ) at hxz
  change y - x < (n : ℤ) ∧ z - y < (n : ℤ)
  constructor <;> omega

/-- The partial category `P_n` on bounded integer intervals `y - x < n`. -/
noncomputable def boundedIntPartialCategory (n : ℕ) : PartialCategory (boundedIntSet n) :=
  (preorderCategory ℤ).saturatedPartialCategory (isSaturated_boundedIntSet n)

@[simp]
lemma boundedIntPartialCategory_dom (n : ℕ) (a : boundedIntSet n) :
    (((boundedIntPartialCategory n).dom a).1).1 = (a.1.1.1, a.1.1.1) := by rfl

@[simp]
lemma boundedIntPartialCategory_ran (n : ℕ) (a : boundedIntSet n) :
    (((boundedIntPartialCategory n).ran a).1).1 = (a.1.1.2, a.1.1.2) := by rfl

lemma boundedIntPartialCategory_comp?_eq_some_iff (n : ℕ) {a b c : boundedIntSet n} :
    (boundedIntPartialCategory n).comp? a b = some c ↔
      a.1.1.2 = b.1.1.1 ∧ c.1.1 = (a.1.1.1, b.1.1.2) :=
  (saturatedPartialCategory_comp?_eq_some_iff (isSaturated_boundedIntSet n)).trans
    preorderCategory_comp?_eq_some_iff

/-- `boundedIntPartialCategory 3` is not a category: `(2, 4)` and `(4, 6)` have matching
range/domain `(4, 4)` yet their partial product is undefined since `6 - 2 = 4 ≥ 3`. -/
theorem not_isCategory_boundedIntPartialCategory_three :
    ¬ (boundedIntPartialCategory 3).IsCategory := by
  intro hcat
  let a : boundedIntSet 3 := ⟨⟨(2, 4), by decide⟩, by rw [mem_boundedIntSet_iff]; decide⟩
  let b : boundedIntSet 3 := ⟨⟨(4, 6), by decide⟩, by rw [mem_boundedIntSet_iff]; decide⟩
  have hrd : (boundedIntPartialCategory 3).ran a = (boundedIntPartialCategory 3).dom b := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  have hcomp := (hcat a b).mpr hrd
  rcases Option.isSome_iff_exists.mp hcomp with ⟨c, hc⟩
  have hcb := (boundedIntPartialCategory_comp?_eq_some_iff 3).mp hc
  have hlt : c.1.1.2 - c.1.1.1 < (3 : ℤ) := c.2
  have hc_val : c.1.1 = ((2 : ℤ), (6 : ℤ)) := hcb.2
  rw [hc_val] at hlt
  exact absurd hlt (by decide)

/-! ### Path Categories of Quivers and Bounded-Length Paths -/

/-- A bundled path in a directed graph (quiver) `V`, packaging source, target, and path. -/
abbrev QuiverPathObj (V : Type u) [Quiver.{v} V] : Type max u v :=
  Σ a b : V, Quiver.Path a b

private def pathCompEq {V : Type u} [Quiver.{v} V] {a b c d : V}
    (p : Quiver.Path a b) (h : b = c) (q : Quiver.Path c d) : Quiver.Path a d := by
  subst h
  exact p.comp q

private lemma pathCompEq_rfl {V : Type u} [Quiver.{v} V] {a b d : V}
    (p : Quiver.Path a b) (q : Quiver.Path b d) :
    pathCompEq p rfl q = p.comp q := rfl

/-- The object-free path category (free category) of a directed graph (`Quiver`). -/
noncomputable def quiverPathCategory (V : Type u) [Quiver.{v} V] :
    PartialCategory (QuiverPathObj V) where
  comp? p q := by
    classical
    exact if h : p.2.1 = q.1 then
      some ⟨p.1, q.2.1, pathCompEq p.2.2 h q.2.2⟩
    else
      none
  comp?_assoc p q r := by
    classical
    rcases p with ⟨a₁, b₁, p⟩
    rcases q with ⟨a₂, b₂, q⟩
    rcases r with ⟨a₃, b₃, r⟩
    by_cases h2 : b₂ = a₃
    · subst h2
      by_cases h1 : b₁ = a₂
      · subst h1
        simp [pathCompEq_rfl, Quiver.Path.comp_assoc]
      · simp [h1]
    · by_cases h1 : b₁ = a₂
      · subst h1
        simp [h2]
      · simp [h1, h2]
  dom p := ⟨p.1, p.1, Quiver.Path.nil⟩
  ran p := ⟨p.2.1, p.2.1, Quiver.Path.nil⟩
  dom_comp? p := by
    classical
    rcases p with ⟨a, b, p⟩
    simp [pathCompEq_rfl, Quiver.Path.nil_comp]
  comp?_ran p := by
    classical
    rcases p with ⟨a, b, p⟩
    simp [pathCompEq_rfl, Quiver.Path.comp_nil]
  ran_eq_dom_of_comp {p q} hpq := by
    classical
    by_cases h : p.2.1 = q.1
    · rcases p with ⟨a₁, b₁, p⟩
      rcases q with ⟨a₂, b₂, q⟩
      dsimp at h
      subst h
      rfl
    · simp [h] at hpq

lemma quiverPathCategory_comp?_eq_some_iff {V : Type u} [Quiver.{v} V]
    {p q r : QuiverPathObj V} :
    (quiverPathCategory V).comp? p q = some r ↔
      ∃ (a b c : V) (p' : Quiver.Path a b) (q' : Quiver.Path b c),
        p = ⟨a, b, p'⟩ ∧ q = ⟨b, c, q'⟩ ∧ r = ⟨a, c, p'.comp q'⟩ := by
  classical
  rcases p with ⟨a₁, b₁, p⟩
  rcases q with ⟨a₂, b₂, q⟩
  change (if h : b₁ = a₂ then
    some ⟨a₁, b₂, pathCompEq p h q⟩ else none) = some r ↔ _
  constructor
  · intro h
    by_cases h1 : b₁ = a₂
    · subst h1
      simp only [↓reduceDIte, Option.some.injEq, pathCompEq_rfl] at h
      exact ⟨a₁, b₁, b₂, p, q, rfl, rfl, h.symm⟩
    · simp [h1] at h
  · rintro ⟨a, b, c, p', q', hp, hq, hr⟩
    cases hp
    cases hq
    simp [pathCompEq_rfl, hr]

/-- The path category of a quiver is a category. -/
theorem isCategory_quiverPathCategory (V : Type u) [Quiver.{v} V] :
    (quiverPathCategory V).IsCategory := by
  intro p q
  constructor
  · intro hpq
    exact (quiverPathCategory V).ran_eq_dom_of_comp hpq
  · intro h
    rcases p with ⟨a₁, b₁, p⟩
    rcases q with ⟨a₂, b₂, q⟩
    have h1 : b₁ = a₂ := congrArg Sigma.fst h
    subst h1
    rw [PartialSemigroup.comp_iff_exists]
    exact ⟨⟨a₁, b₂, p.comp q⟩,
      quiverPathCategory_comp?_eq_some_iff.mpr ⟨a₁, b₁, b₂, p, q, rfl, rfl, rfl⟩⟩

/-- Paths of length at most `n` in a quiver `V`. -/
def boundedQuiverPaths (V : Type u) [Quiver.{v} V] (n : ℕ) : Set (QuiverPathObj V) :=
  {p | p.2.2.length ≤ n}

lemma boundedQuiverPaths_def (V : Type u) [Quiver.{v} V] (n : ℕ) :
    boundedQuiverPaths V n = {p : QuiverPathObj V | p.2.2.length ≤ n} := by rfl

@[simp, grind =]
lemma mem_boundedQuiverPaths_iff {V : Type u} [Quiver.{v} V] {n : ℕ} {p : QuiverPathObj V} :
    p ∈ boundedQuiverPaths V n ↔ p.2.2.length ≤ n := by rfl

/-- The set of paths of length at most `n` is saturated in the path category of a quiver. -/
theorem isSaturated_boundedQuiverPaths (V : Type u) [Quiver.{v} V] (n : ℕ) :
    (quiverPathCategory V).IsSaturated (boundedQuiverPaths V n) := by
  intro p q r hcomp hr
  rcases quiverPathCategory_comp?_eq_some_iff.mp hcomp with ⟨a, b, c, p', q', rfl, rfl, rfl⟩
  rw [mem_boundedQuiverPaths_iff] at hr ⊢
  dsimp only at hr ⊢
  rw [Quiver.Path.length_comp] at hr
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) hr, Nat.le_trans (Nat.le_add_left _ _) hr⟩

/-- The partial category `C_n` of quiver paths of length at most `n`. -/
noncomputable def boundedQuiverPathPartialCategory (V : Type u) [Quiver.{v} V] (n : ℕ) :
    PartialCategory (boundedQuiverPaths V n) :=
  (quiverPathCategory V).saturatedPartialCategory (isSaturated_boundedQuiverPaths V n)

lemma boundedQuiverPathPartialCategory_def (V : Type u) [Quiver.{v} V] (n : ℕ) :
    boundedQuiverPathPartialCategory V n =
      (quiverPathCategory V).saturatedPartialCategory (isSaturated_boundedQuiverPaths V n) := by
  rfl

@[simp]
lemma boundedQuiverPathPartialCategory_dom (V : Type u) [Quiver.{v} V] (n : ℕ)
    (p : boundedQuiverPaths V n) :
    ((boundedQuiverPathPartialCategory V n).dom p).1 = (quiverPathCategory V).dom p.1 := by
  rfl

@[simp]
lemma boundedQuiverPathPartialCategory_ran (V : Type u) [Quiver.{v} V] (n : ℕ)
    (p : boundedQuiverPaths V n) :
    ((boundedQuiverPathPartialCategory V n).ran p).1 = (quiverPathCategory V).ran p.1 := by
  rfl

lemma boundedQuiverPathPartialCategory_comp?_eq_some_iff (V : Type u) [Quiver.{v} V] (n : ℕ)
    {p q r : boundedQuiverPaths V n} :
    (boundedQuiverPathPartialCategory V n).comp? p q = some r ↔
      (quiverPathCategory V).comp? p.1 q.1 = some r.1 :=
  saturatedPartialCategory_comp?_eq_some_iff (isSaturated_boundedQuiverPaths V n)

end PartialCategory

end Papers.arxiv_2504_20397
