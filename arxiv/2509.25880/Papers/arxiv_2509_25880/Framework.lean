module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luke Bayzid, Alexandre Madeira, and Manuel A. Martins, "A Function-Set Framework: General
Properties and Applications to Modal Logic", arXiv:2509.25880 (v1; EPTCS 430, 2025, pp. 1-7;
DOI: 10.4204/EPTCS.430.1), https://arxiv.org/abs/2509.25880v1. Original paper copyright (c) 2025
L. Bayzid, A. Madeira, & M. A. Martins, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2509_25880/README.md. -/

public import Mathlib.Data.Set.CoeSort
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Data.Set.Basic

/-!
# Function-Set Contexts, Currying, Consistency Contexts, and Future Restrictions

This file formalizes Section 2 of Luke Bayzid, Alexandre Madeira, and
Manuel A. Martins, *A Function-Set Framework: General Properties and Applications to Modal Logic*
(arXiv:2509.25880, EPTCS 430, 2025, pp. 1–7).

Given a type `E` of entities, a type `T` of time points, and a type `S` of states, a *context* is a
set `Ω : Set (E × T → S)` of *instances* (timelines `ω : E × T → S`). We formalize:

- The canonical time-currying (`timeCurry`, `timeUncurry`, `timeCurryEquiv`) and entity-currying
  (`entityCurry`, `entityUncurry`, `entityCurryEquiv`) equivalences between `E × T → S`,
  `T → E → S`, and `E → T → S`.
- The *consistency context* `consistencyContext Ω ω₀ t`, collecting all instances in `Ω` that agree
  with `ω₀` at every entity and every time `t' ≤ t`.
- The upper-ray *future restriction* `futureRestrict t ω` of an instance to `Set.Ici t`, together
  with the induced set of consistent futures `futureSet Ω ω t`.
- The Alice-and-Bob illustrative example (`PersonState`, `PersonEntity`, `aliceBobContext`,
  `aliceBobOddContext`), including nonemptiness and the property that Alice is at home at every
  positive even hour in the restricted context.

## Main declarations

- `Papers.arxiv_2509_25880.timeCurry`, `Papers.arxiv_2509_25880.timeUncurry`,
  `Papers.arxiv_2509_25880.timeCurryEquiv`: time-indexed currying $\omega^* : T \to (E \to S)$,
  its inverse $\omega_*$, and the equivalence `(E × T → S) ≃ (T → E → S)`.
- `Papers.arxiv_2509_25880.entityCurry`, `Papers.arxiv_2509_25880.entityUncurry`,
  `Papers.arxiv_2509_25880.entityCurryEquiv`: entity-indexed currying
  $\omega^@ : E \to (T \to S)$, its inverse $\omega_@$, and the equivalence
  `(E × T → S) ≃ (E → T → S)`.
- `Papers.arxiv_2509_25880.consistencyContext`: the consistency context
  $\mathrm{C}^{\omega_0, t}(\Omega)$ of instances in `Ω` agreeing with `ω₀` up to `t`, with
  monotonicity and invariance lemmas.
- `Papers.arxiv_2509_25880.futureRestrict`, `Papers.arxiv_2509_25880.futureSet`: restriction
  of $\omega^*$ to the upper ray `Set.Ici t` and the image of `consistencyContext Ω ω t` under
  `futureRestrict t`.
- `Papers.arxiv_2509_25880.PersonState`, `Papers.arxiv_2509_25880.PersonEntity`,
  `Papers.arxiv_2509_25880.aliceBobContext`, `Papers.arxiv_2509_25880.aliceBobOddContext`,
  `Papers.arxiv_2509_25880.alice_home_at_pos_even_of_mem_aliceBobOddContext`: the Alice-and-Bob
  example.

## Source correspondence

- Section 2 (`\label{Framework}`, lines 66–70): `Papers.arxiv_2509_25880.timeCurry`,
  `Papers.arxiv_2509_25880.timeUncurry`, `Papers.arxiv_2509_25880.timeCurryEquiv`,
  `Papers.arxiv_2509_25880.entityCurry`, `Papers.arxiv_2509_25880.entityUncurry`,
  `Papers.arxiv_2509_25880.entityCurryEquiv`.
- Section 2, Example 1 (lines 71–81): `Papers.arxiv_2509_25880.PersonState`,
  `Papers.arxiv_2509_25880.PersonEntity`, `Papers.arxiv_2509_25880.aliceBobContext`,
  `Papers.arxiv_2509_25880.aliceBobOddContext`.
- Section 2, Definition 1 (lines 82–88): `Papers.arxiv_2509_25880.consistencyContext`.
- Section 2.1, Definition 2 notation (lines 94–96): `Papers.arxiv_2509_25880.futureRestrict`,
  `Papers.arxiv_2509_25880.futureSet`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_25880

universe u v w

/-! ### Currying operations on instances -/

section Currying

variable {E : Type u} {T : Type v} {S : Type w}

/-- Curries an instance `ω : E × T → S` by time, yielding the function `t ↦ (e ↦ ω (e, t))`. -/
@[expose] def timeCurry (ω : E × T → S) : T → E → S :=
  fun t e ↦ ω (e, t)

theorem timeCurry_def (ω : E × T → S) : timeCurry ω = fun t e ↦ ω (e, t) :=
  rfl

@[simp, grind =]
theorem timeCurry_apply (ω : E × T → S) (t : T) (e : E) : timeCurry ω t e = ω (e, t) :=
  rfl

/-- Uncurries a time-indexed family `f : T → E → S` into an instance `E × T → S`. -/
@[expose] def timeUncurry (f : T → E → S) : E × T → S :=
  fun p ↦ f p.2 p.1

theorem timeUncurry_def (f : T → E → S) : timeUncurry f = fun p ↦ f p.2 p.1 :=
  rfl

@[simp, grind =]
theorem timeUncurry_apply (f : T → E → S) (p : E × T) : timeUncurry f p = f p.2 p.1 :=
  rfl

@[simp, grind =]
theorem timeUncurry_timeCurry (ω : E × T → S) : timeUncurry (timeCurry ω) = ω :=
  rfl

@[simp, grind =]
theorem timeCurry_timeUncurry (f : T → E → S) : timeCurry (timeUncurry f) = f :=
  rfl

/-- Time-currying is injective on instances `E × T → S`. -/
theorem timeCurry_injective : Function.Injective (timeCurry (E := E) (T := T) (S := S)) :=
  fun _ _ h ↦ by
    have := congrArg timeUncurry h
    exact this

/-- Time-uncurrying is injective on time-indexed families `T → E → S`. -/
theorem timeUncurry_injective : Function.Injective (timeUncurry (E := E) (T := T) (S := S)) :=
  fun _ _ h ↦ by
    have := congrArg timeCurry h
    exact this

/-- Canonical equivalence `(E × T → S) ≃ (T → E → S)` given by time-currying and
time-uncurrying. -/
@[expose] def timeCurryEquiv (E : Type u) (T : Type v) (S : Type w) :
    (E × T → S) ≃ (T → E → S) where
  toFun := timeCurry
  invFun := timeUncurry
  left_inv := timeUncurry_timeCurry
  right_inv := timeCurry_timeUncurry

@[simp, grind =]
theorem timeCurryEquiv_apply (ω : E × T → S) : timeCurryEquiv E T S ω = timeCurry ω :=
  rfl

@[simp, grind =]
theorem timeCurryEquiv_symm_apply (f : T → E → S) :
    (timeCurryEquiv E T S).symm f = timeUncurry f :=
  rfl

/-- Curries an instance `ω : E × T → S` by entity, yielding the function `e ↦ (t ↦ ω (e, t))`. -/
@[expose] def entityCurry (ω : E × T → S) : E → T → S :=
  fun e t ↦ ω (e, t)

theorem entityCurry_def (ω : E × T → S) : entityCurry ω = fun e t ↦ ω (e, t) :=
  rfl

@[simp, grind =]
theorem entityCurry_apply (ω : E × T → S) (e : E) (t : T) : entityCurry ω e t = ω (e, t) :=
  rfl

/-- Uncurries an entity-indexed family `g : E → T → S` into an instance `E × T → S`. -/
@[expose] def entityUncurry (g : E → T → S) : E × T → S :=
  fun p ↦ g p.1 p.2

theorem entityUncurry_def (g : E → T → S) : entityUncurry g = fun p ↦ g p.1 p.2 :=
  rfl

@[simp, grind =]
theorem entityUncurry_apply (g : E → T → S) (p : E × T) : entityUncurry g p = g p.1 p.2 :=
  rfl

@[simp, grind =]
theorem entityUncurry_entityCurry (ω : E × T → S) : entityUncurry (entityCurry ω) = ω :=
  rfl

@[simp, grind =]
theorem entityCurry_entityUncurry (g : E → T → S) : entityCurry (entityUncurry g) = g :=
  rfl

/-- Canonical equivalence `(E × T → S) ≃ (E → T → S)` given by entity-currying and
entity-uncurrying. -/
@[expose] def entityCurryEquiv (E : Type u) (T : Type v) (S : Type w) :
    (E × T → S) ≃ (E → T → S) where
  toFun := entityCurry
  invFun := entityUncurry
  left_inv := entityUncurry_entityCurry
  right_inv := entityCurry_entityUncurry

@[simp, grind =]
theorem entityCurryEquiv_apply (ω : E × T → S) : entityCurryEquiv E T S ω = entityCurry ω :=
  rfl

@[simp, grind =]
theorem entityCurryEquiv_symm_apply (g : E → T → S) :
    (entityCurryEquiv E T S).symm g = entityUncurry g :=
  rfl

end Currying

/-! ### Consistency contexts -/

section ConsistencyLE

variable {E : Type u} {T : Type v} {S : Type w} [LE T]

/-- The consistency context of an instance `ω₀` up to time `t` within `Ω`: all instances in `Ω`
that agree with `ω₀` at every entity `e` and every time `t' ≤ t`. -/
@[expose] def consistencyContext (Ω : Set (E × T → S)) (ω₀ : E × T → S) (t : T) :
    Set (E × T → S) :=
  {ω ∈ Ω | ∀ (e : E) (t' : T), t' ≤ t → ω (e, t') = ω₀ (e, t')}

theorem consistencyContext_def (Ω : Set (E × T → S)) (ω₀ : E × T → S) (t : T) :
    consistencyContext Ω ω₀ t =
      {ω ∈ Ω | ∀ (e : E) (t' : T), t' ≤ t → ω (e, t') = ω₀ (e, t')} :=
  rfl

@[simp, grind =]
theorem mem_consistencyContext {Ω : Set (E × T → S)} {ω₀ ω : E × T → S} {t : T} :
    ω ∈ consistencyContext Ω ω₀ t ↔
      ω ∈ Ω ∧ ∀ (e : E) (t' : T), t' ≤ t → ω (e, t') = ω₀ (e, t') :=
  Iff.rfl

/-- Membership in a consistency context expressed in terms of time-curried instances. -/
theorem mem_consistencyContext_iff_timeCurry {Ω : Set (E × T → S)} {ω₀ ω : E × T → S} {t : T} :
    ω ∈ consistencyContext Ω ω₀ t ↔
      ω ∈ Ω ∧ ∀ t' : T, t' ≤ t → timeCurry ω t' = timeCurry ω₀ t' := by
  simp only [mem_consistencyContext, and_congr_right_iff]
  intro _
  constructor
  · intro h t' ht'
    funext e
    exact h e t' ht'
  · intro h e t' ht'
    exact congrFun (h t' ht') e

/-- Every consistency context of `Ω` is a subset of `Ω`. -/
theorem consistencyContext_subset (Ω : Set (E × T → S)) (ω₀ : E × T → S) (t : T) :
    consistencyContext Ω ω₀ t ⊆ Ω :=
  fun _ h ↦ h.1

/-- Any instance belonging to `Ω` belongs to its own consistency context at every time `t`. -/
theorem mem_consistencyContext_self {Ω : Set (E × T → S)} {ω₀ : E × T → S} (hω₀ : ω₀ ∈ Ω)
    (t : T) : ω₀ ∈ consistencyContext Ω ω₀ t :=
  ⟨hω₀, fun _ _ _ ↦ rfl⟩

/-- The consistency context of the empty context is empty. -/
@[simp, grind =]
theorem consistencyContext_empty (ω₀ : E × T → S) (t : T) :
    consistencyContext (∅ : Set (E × T → S)) ω₀ t = ∅ := by
  ext ω
  simp

end ConsistencyLE

section ConsistencyPreorder

variable {E : Type u} {T : Type v} {S : Type w} [Preorder T]

/-- Consistency contexts are antitone in the cutoff time `t`: requiring agreement up to a later
time `t₂ ≥ t₁` shrinks the consistency context. -/
theorem consistencyContext_antitone (Ω : Set (E × T → S)) (ω₀ : E × T → S) {t₁ t₂ : T}
    (h : t₁ ≤ t₂) : consistencyContext Ω ω₀ t₂ ⊆ consistencyContext Ω ω₀ t₁ :=
  fun _ hω ↦ ⟨hω.1, fun e t' ht' ↦ hω.2 e t' (le_trans ht' h)⟩

/-- If `ω₁` is consistent with `ω₀` up to `t` and `t ≤ t'`, then every instance consistent with
`ω₁` up to `t'` is also consistent with `ω₀` up to `t`. -/
theorem consistencyContext_subset_of_mem {Ω : Set (E × T → S)} {ω₀ ω₁ : E × T → S} {t t' : T}
    (hω₁ : ω₁ ∈ consistencyContext Ω ω₀ t) (ht : t ≤ t') :
    consistencyContext Ω ω₁ t' ⊆ consistencyContext Ω ω₀ t :=
  fun _ hω ↦ ⟨hω.1, fun e s hs ↦ (hω.2 e s (le_trans hs ht)).trans (hω₁.2 e s hs)⟩

/-- Two instances that are consistent up to time `t` determine the same consistency context at
time `t`. -/
theorem consistencyContext_eq_of_mem {Ω : Set (E × T → S)} {ω₀ ω₁ : E × T → S} {t : T}
    (hω₁ : ω₁ ∈ consistencyContext Ω ω₀ t) :
    consistencyContext Ω ω₁ t = consistencyContext Ω ω₀ t := by
  ext ω
  simp only [mem_consistencyContext, and_congr_right_iff]
  intro _
  constructor
  · intro h e s hs
    exact (h e s hs).trans (hω₁.2 e s hs)
  · intro h e s hs
    exact (h e s hs).trans (hω₁.2 e s hs).symm

end ConsistencyPreorder

/-! ### Future restrictions and future sets -/

section Future

variable {E : Type u} {T : Type v} {S : Type w} [Preorder T]

/-- The restriction of a time-curried instance `timeCurry ω` to the upper ray `Set.Ici t`. -/
@[expose] def futureRestrict (t : T) (ω : E × T → S) : Set.Ici t → (E → S) :=
  fun x ↦ timeCurry ω x.1

theorem futureRestrict_def (t : T) (ω : E × T → S) :
    futureRestrict t ω = fun x ↦ timeCurry ω x.1 :=
  rfl

@[simp, grind =]
theorem futureRestrict_apply (t : T) (ω : E × T → S) (x : Set.Ici t) :
    futureRestrict t ω x = timeCurry ω x.1 :=
  rfl

/-- The set of future restrictions (from time `t` onward) of all instances in `Ω` consistent with
`ω` up to time `t`. -/
@[expose] def futureSet (Ω : Set (E × T → S)) (ω : E × T → S) (t : T) :
    Set (Set.Ici t → (E → S)) :=
  futureRestrict t '' consistencyContext Ω ω t

theorem futureSet_def (Ω : Set (E × T → S)) (ω : E × T → S) (t : T) :
    futureSet Ω ω t = futureRestrict t '' consistencyContext Ω ω t :=
  rfl

@[simp, grind =]
theorem mem_futureSet {Ω : Set (E × T → S)} {ω : E × T → S} {t : T}
    {f : Set.Ici t → (E → S)} :
    f ∈ futureSet Ω ω t ↔ ∃ ω' ∈ consistencyContext Ω ω t, futureRestrict t ω' = f :=
  Iff.rfl

/-- The future restriction of an instance `ω ∈ Ω` belongs to its own future set at time `t`. -/
theorem futureRestrict_mem_futureSet {Ω : Set (E × T → S)} {ω : E × T → S} (hω : ω ∈ Ω) (t : T) :
    futureRestrict t ω ∈ futureSet Ω ω t :=
  ⟨ω, mem_consistencyContext_self hω t, rfl⟩

end Future

/-! ### Alice and Bob example -/

section AliceBob

/-- States for the Alice-and-Bob example: either at home or out. -/
inductive PersonState : Type
  | home
  | out
  deriving DecidableEq

/-- `PersonState` is inhabited by `PersonState.home`. -/
instance instNonemptyPersonState : Nonempty PersonState :=
  ⟨.home⟩

/-- `PersonState` has two distinct states, `home` and `out`. -/
instance instNontrivialPersonState : Nontrivial PersonState :=
  ⟨⟨.home, .out, by decide⟩⟩

/-- Entities for the Alice-and-Bob example: Alice and Bob. -/
inductive PersonEntity : Type
  | alice
  | bob
  deriving DecidableEq

/-- `PersonEntity` is inhabited by `PersonEntity.alice`. -/
instance instNonemptyPersonEntity : Nonempty PersonEntity :=
  ⟨.alice⟩

/-- `PersonEntity` has two distinct entities, `alice` and `bob`. -/
instance instNontrivialPersonEntity : Nontrivial PersonEntity :=
  ⟨⟨.alice, .bob, by decide⟩⟩

/-- The Alice-and-Bob context: whenever Bob is at home at hour `t`, Alice is at home at hour
`t + 1`. -/
@[expose] def aliceBobContext : Set (PersonEntity × ℕ → PersonState) :=
  {ω | ∀ t : ℕ, ω (.bob, t) = .home → ω (.alice, t + 1) = .home}

theorem aliceBobContext_def :
    aliceBobContext = {ω | ∀ t : ℕ, ω (.bob, t) = .home → ω (.alice, t + 1) = .home} :=
  rfl

@[simp, grind =]
theorem mem_aliceBobContext {ω : PersonEntity × ℕ → PersonState} :
    ω ∈ aliceBobContext ↔ ∀ t : ℕ, ω (.bob, t) = .home → ω (.alice, t + 1) = .home :=
  Iff.rfl

/-- The restricted Alice-and-Bob context in which, additionally, Bob is at home during every odd
hour. -/
@[expose] def aliceBobOddContext : Set (PersonEntity × ℕ → PersonState) :=
  {ω ∈ aliceBobContext | ∀ t : ℕ, t % 2 = 1 → ω (.bob, t) = .home}

theorem aliceBobOddContext_def :
    aliceBobOddContext = {ω ∈ aliceBobContext | ∀ t : ℕ, t % 2 = 1 → ω (.bob, t) = .home} :=
  rfl

@[simp, grind =]
theorem mem_aliceBobOddContext {ω : PersonEntity × ℕ → PersonState} :
    ω ∈ aliceBobOddContext ↔ ω ∈ aliceBobContext ∧ ∀ t : ℕ, t % 2 = 1 → ω (.bob, t) = .home :=
  Iff.rfl

/-- The odd-hours Alice-and-Bob context is a subset of the unrestricted Alice-and-Bob context. -/
theorem aliceBobOddContext_subset_aliceBobContext : aliceBobOddContext ⊆ aliceBobContext :=
  fun _ h ↦ h.1

/-- The odd-hours Alice-and-Bob context is nonempty (witnessed by the constant-home timeline). -/
theorem aliceBobOddContext_nonempty : aliceBobOddContext.Nonempty :=
  ⟨fun _ ↦ .home, ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

/-- The Alice-and-Bob context is nonempty. -/
theorem aliceBobContext_nonempty : aliceBobContext.Nonempty :=
  aliceBobOddContext_nonempty.mono aliceBobOddContext_subset_aliceBobContext

/-- In the odd-hours Alice-and-Bob context, Alice is at home at every positive even hour
`2 * k + 2`. -/
theorem alice_home_at_pos_even_of_mem_aliceBobOddContext {ω : PersonEntity × ℕ → PersonState}
    (hω : ω ∈ aliceBobOddContext) (k : ℕ) : ω (.alice, 2 * k + 2) = .home := by
  have hbob : ω (.bob, 2 * k + 1) = .home := hω.2 (2 * k + 1) (by omega)
  exact hω.1 (2 * k + 1) hbob

end AliceBob

end Papers.arxiv_2509_25880
