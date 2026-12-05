module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chih-Cheng Rex Yuan, Bow-Yaw Wang,
   "SAT-Solving the Poset Cover Problem", arXiv:2505.04013, https://arxiv.org/abs/2505.04013.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_04013/README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Cover
public import Mathlib.Order.Defs.Unbundled

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Extension.Linear

/-!
# Posets, Linear Extensions, and the Poset Cover Problem

This module formalizes Section 2 (Preliminaries) and the Szpilrajn intersection property from
Section 4 of Chih-Cheng Rex Yuan and Bow-Yaw Wang, *"SAT-Solving the Poset Cover Problem"*
(`arXiv:2505.04013`).

## Main definitions

- `Papers.arxiv_2505_04013.Poset`: a partially ordered set on a universe `Ω` as an extensional
  binary relation satisfying reflexivity, transitivity, and antisymmetry.
- `Papers.arxiv_2505_04013.LinearPoset`: a linear poset on `Ω` extending `Poset` with totality.
- `Papers.arxiv_2505_04013.Poset.covered`: the covering (Hasse diagram) relation `x ≺_P y`.
- `Papers.arxiv_2505_04013.Poset.incomp`: the incomparability relation `x ∥_P y`.
- `Papers.arxiv_2505_04013.LinearExt`: the linear extension relation `P ⊑ L`.
- `Papers.arxiv_2505_04013.lang`: the language `L(P)` of all linear extensions of `P`.
- `Papers.arxiv_2505_04013.interPoset`: the intersection poset `⋂ L ∈ Υ, ≤_L` for nonempty `Υ`.
- `Papers.arxiv_2505_04013.IsPosetCover`, `Papers.arxiv_2505_04013.IsMinPosetCover`: poset
  covers and minimum poset covers (Definition 1, `definition:pcp`).

## Main results

- `Papers.arxiv_2505_04013.lang_nonempty`: every poset admits a linear extension (Szpilrajn).
- `Papers.arxiv_2505_04013.le_iff_forall_mem_lang`: every poset equals the intersection of all
  its linear extensions (Section 4, `main.tex:429`).
- `Papers.arxiv_2505_04013.Poset.ext_lang`: two posets have the same language iff they are equal.
-/

public section

universe u

namespace Papers.arxiv_2505_04013

/-- A partially ordered set (poset) `P = (Ω, ≤_P)` on a universe `Ω` (Section 2, `main.tex:96`).
Represented extensionally by its underlying order relation so two posets are equal iff their
order relations coincide. -/
@[ext]
structure Poset (Ω : Type u) where
  /-- The partial order relation `x ≤_P y`. -/
  le : Ω → Ω → Prop
  /-- Reflexivity of `≤_P`. -/
  le_refl : ∀ x, le x x
  /-- Transitivity of `≤_P`. -/
  le_trans : ∀ ⦃x y z⦄, le x y → le y z → le x z
  /-- Antisymmetry of `≤_P`. -/
  le_antisymm : ∀ ⦃x y⦄, le x y → le y x → x = y

/-- A linear poset `L = (Ω, ≤_L)` on a universe `Ω` (Section 2, `main.tex:160`). -/
@[ext]
structure LinearPoset (Ω : Type u) extends Poset Ω where
  /-- Totality (comparability of every pair of elements). -/
  le_total : ∀ x y, le x y ∨ le y x

namespace Poset

variable {Ω : Type u}

/-- The strict order relation `x <_P y` associated with a poset `P`. -/
def lt (P : Poset Ω) (x y : Ω) : Prop :=
  P.le x y ∧ x ≠ y

/-- Characterization of strict order `P.lt x y`. -/
theorem lt_iff (P : Poset Ω) {x y : Ω} : P.lt x y ↔ P.le x y ∧ x ≠ y :=
  Iff.rfl

/-- Constructor for `P.lt x y`. -/
theorem lt.mk {P : Poset Ω} {x y : Ω} (hle : P.le x y) (hne : x ≠ y) : P.lt x y :=
  ⟨hle, hne⟩

/-- Extract `P.le x y` from `P.lt x y`. -/
theorem lt.le {P : Poset Ω} {x y : Ω} (h : P.lt x y) : P.le x y :=
  h.1

/-- Extract `x ≠ y` from `P.lt x y`. -/
theorem lt.ne {P : Poset Ω} {x y : Ω} (h : P.lt x y) : x ≠ y :=
  h.2

/-- Strict order equivalently expressed as `x ≤_P y` and `¬(y ≤_P x)`. -/
theorem lt_iff_le_not_ge (P : Poset Ω) {x y : Ω} : P.lt x y ↔ P.le x y ∧ ¬ P.le y x :=
  ⟨fun ⟨hxy, hne⟩ ↦ ⟨hxy, fun hyx ↦ hne (P.le_antisymm hxy hyx)⟩,
   fun ⟨hxy, hnyx⟩ ↦ ⟨hxy, fun h ↦ hnyx (h ▸ P.le_refl x)⟩⟩

/-- Strict order is irreflexive. -/
theorem lt_irrefl (P : Poset Ω) (x : Ω) : ¬ P.lt x x :=
  fun h ↦ h.2 rfl

/-- Strict order is asymmetric. -/
theorem lt_asymm (P : Poset Ω) {x y : Ω} (h : P.lt x y) : ¬ P.lt y x :=
  fun h' ↦ h.2 (P.le_antisymm h.1 h'.1)

/-- Strict order is transitive. -/
theorem lt_trans (P : Poset Ω) {x y z : Ω} (hxy : P.lt x y) (hyz : P.lt y z) : P.lt x z :=
  ⟨P.le_trans hxy.1 hyz.1, fun hxz ↦ hxy.2 (P.le_antisymm hxy.1 (hxz ▸ hyz.1))⟩

/-- Strict order composed on the right with non-strict order. -/
theorem lt_of_lt_of_le (P : Poset Ω) {x y z : Ω} (hxy : P.lt x y) (hyz : P.le y z) : P.lt x z :=
  ⟨P.le_trans hxy.1 hyz, fun hxz ↦ hxy.2 (P.le_antisymm hxy.1 (hxz ▸ hyz))⟩

/-- Non-strict order composed on the right with strict order. -/
theorem lt_of_le_of_lt (P : Poset Ω) {x y z : Ω} (hxy : P.le x y) (hyz : P.lt y z) : P.lt x z :=
  ⟨P.le_trans hxy hyz.1, fun hxz ↦ hyz.2 (P.le_antisymm hyz.1 (hxz ▸ hxy))⟩

/-- Every `Poset Ω` satisfies Mathlib's unbundled `IsPartialOrder Ω P.le`. -/
instance instIsPartialOrder (P : Poset Ω) : IsPartialOrder Ω P.le where
  refl := P.le_refl
  trans := fun _ _ _ h1 h2 ↦ P.le_trans h1 h2
  antisymm := fun _ _ h1 h2 ↦ P.le_antisymm h1 h2

/-- Construct a `Poset Ω` from an unbundled `IsPartialOrder Ω r`. -/
def ofIsPartialOrder (r : Ω → Ω → Prop) [IsPartialOrder Ω r] : Poset Ω where
  le := r
  le_refl := refl
  le_trans := fun _ _ _ h1 h2 ↦ _root_.trans h1 h2
  le_antisymm := fun _ _ h1 h2 ↦ antisymm h1 h2

@[simp]
theorem ofIsPartialOrder_le (r : Ω → Ω → Prop) [IsPartialOrder Ω r] (x y : Ω) :
    (ofIsPartialOrder r).le x y ↔ r x y :=
  Iff.rfl

/-- Convert a `Poset Ω` into a Mathlib `PartialOrder Ω`. -/
@[instance_reducible]
def toPartialOrder (P : Poset Ω) : PartialOrder Ω where
  le := P.le
  lt := P.lt
  le_refl := P.le_refl
  le_trans := fun _ _ _ h1 h2 ↦ P.le_trans h1 h2
  lt_iff_le_not_ge := fun _ _ ↦ P.lt_iff_le_not_ge
  le_antisymm := fun _ _ h1 h2 ↦ P.le_antisymm h1 h2

/-- Convert a Mathlib `PartialOrder Ω` into a `Poset Ω`. -/
def ofPartialOrder (inst : PartialOrder Ω) : Poset Ω where
  le := inst.le
  le_refl := inst.le_refl
  le_trans := fun _ _ _ ↦ inst.le_trans _ _ _
  le_antisymm := fun _ _ ↦ inst.le_antisymm _ _

@[simp]
theorem ofPartialOrder_le (inst : PartialOrder Ω) (x y : Ω) :
    (ofPartialOrder inst).le x y ↔ inst.le x y :=
  Iff.rfl

/-- The covering (immediate successor / Hasse diagram) relation `x ≺_P y` (Section 2,
`main.tex:105`): `x <_P y` and there is no `z` strictly between `x` and `y`. -/
def covered (P : Poset Ω) (x y : Ω) : Prop :=
  P.lt x y ∧ ∀ z, P.lt x z → ¬ P.lt z y

/-- Characterization of `P.covered x y`. -/
theorem covered_iff (P : Poset Ω) {x y : Ω} :
    P.covered x y ↔ P.lt x y ∧ ∀ z, P.lt x z → ¬ P.lt z y :=
  Iff.rfl

/-- Constructor for `P.covered x y`. -/
theorem covered.mk {P : Poset Ω} {x y : Ω} (hlt : P.lt x y)
    (hnb : ∀ z, P.lt x z → ¬ P.lt z y) : P.covered x y :=
  ⟨hlt, hnb⟩

/-- Extract `P.lt x y` from `P.covered x y`. -/
theorem covered.lt {P : Poset Ω} {x y : Ω} (h : P.covered x y) : P.lt x y :=
  h.1

/-- No element lies strictly between a covered pair. -/
theorem covered.not_between {P : Poset Ω} {x y : Ω} (h : P.covered x y) {z : Ω}
    (hxz : P.lt x z) (hzy : P.lt z y) : False :=
  h.2 z hxz hzy

/-- `P.covered` coincides with Mathlib's `CovBy` for `P.toPartialOrder`. -/
theorem covered_iff_covBy (P : Poset Ω) {x y : Ω} :
    P.covered x y ↔ @CovBy Ω P.toPartialOrder.toLT x y :=
  Iff.rfl

/-- The incomparability relation `x ∥_P y` (Appendix A, `main.tex:486`): `¬(x ≤_P y)` and
`¬(y ≤_P x)`. -/
def incomp (P : Poset Ω) (x y : Ω) : Prop :=
  ¬ P.le x y ∧ ¬ P.le y x

/-- Characterization of `P.incomp x y`. -/
theorem incomp_iff (P : Poset Ω) {x y : Ω} : P.incomp x y ↔ ¬ P.le x y ∧ ¬ P.le y x :=
  Iff.rfl

/-- Constructor for `P.incomp x y`. -/
theorem incomp.mk {P : Poset Ω} {x y : Ω} (h1 : ¬ P.le x y) (h2 : ¬ P.le y x) : P.incomp x y :=
  ⟨h1, h2⟩

/-- Extract `¬ P.le x y` from `P.incomp x y`. -/
theorem incomp.not_le {P : Poset Ω} {x y : Ω} (h : P.incomp x y) : ¬ P.le x y :=
  h.1

/-- Extract `¬ P.le y x` from `P.incomp x y`. -/
theorem incomp.not_ge {P : Poset Ω} {x y : Ω} (h : P.incomp x y) : ¬ P.le y x :=
  h.2

/-- Incomparability is irreflexive. -/
theorem incomp_irrefl (P : Poset Ω) (x : Ω) : ¬ P.incomp x x :=
  fun h ↦ h.1 (P.le_refl x)

/-- Incomparable elements are distinct. -/
theorem incomp_ne (P : Poset Ω) {x y : Ω} (h : P.incomp x y) : x ≠ y :=
  fun heq ↦ P.incomp_irrefl x (heq ▸ h)

/-- Incomparability is symmetric. -/
theorem incomp_symm (P : Poset Ω) {x y : Ω} (h : P.incomp x y) : P.incomp y x :=
  ⟨h.2, h.1⟩

/-- Symmetry equivalence for incomparability. -/
theorem incomp_comm (P : Poset Ω) {x y : Ω} : P.incomp x y ↔ P.incomp y x :=
  ⟨P.incomp_symm, P.incomp_symm⟩

/-- `Poset Ω` is finite whenever `Ω` is finite. -/
instance instFinite [Finite Ω] : Finite (Poset Ω) := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω
  refine Finite.of_injective (fun (P : Poset Ω) x y ↦ decide (P.le x y)) ?_
  intro P Q h
  apply Poset.ext
  funext x y
  have hxy := congrFun (congrFun h x) y
  exact propext (by simpa only [decide_eq_decide] using hxy)

/-- `Poset Ω` carries a `Fintype` instance when `Ω` is a `Fintype` (noncomputable via classical
decidability of relations). -/
noncomputable instance instFintype [Fintype Ω] : Fintype (Poset Ω) :=
  Fintype.ofFinite (Poset Ω)

end Poset

namespace LinearPoset

variable {Ω : Type u}

/-- Every `LinearPoset Ω` satisfies Mathlib's unbundled `IsLinearOrder Ω L.le`. -/
instance instIsLinearOrder (L : LinearPoset Ω) : IsLinearOrder Ω L.le where
  refl := L.le_refl
  trans := fun _ _ _ h1 h2 ↦ L.le_trans h1 h2
  antisymm := fun _ _ h1 h2 ↦ L.le_antisymm h1 h2
  total := L.le_total

/-- Construct a `LinearPoset Ω` from an unbundled `IsLinearOrder Ω r`. -/
def ofIsLinearOrder (r : Ω → Ω → Prop) [IsLinearOrder Ω r] : LinearPoset Ω where
  le := r
  le_refl := refl
  le_trans := fun _ _ _ h1 h2 ↦ _root_.trans h1 h2
  le_antisymm := fun _ _ h1 h2 ↦ antisymm h1 h2
  le_total := total_of r

@[simp]
theorem ofIsLinearOrder_le (r : Ω → Ω → Prop) [IsLinearOrder Ω r] (x y : Ω) :
    (ofIsLinearOrder r).le x y ↔ r x y :=
  Iff.rfl

/-- Convert a Mathlib `LinearOrder Ω` into a `LinearPoset Ω`. -/
def ofLinearOrder (inst : LinearOrder Ω) : LinearPoset Ω where
  le := inst.le
  le_refl := inst.le_refl
  le_trans := fun _ _ _ ↦ inst.le_trans _ _ _
  le_antisymm := fun _ _ ↦ inst.le_antisymm _ _
  le_total := inst.le_total

@[simp]
theorem ofLinearOrder_le (inst : LinearOrder Ω) (x y : Ω) :
    (ofLinearOrder inst).le x y ↔ inst.le x y :=
  Iff.rfl

/-- Pull back a `LinearPoset β` along an injective map `f : Ω → β`. -/
def comap {β : Type*} (L : LinearPoset β) {f : Ω → β} (hf : Function.Injective f) :
    LinearPoset Ω where
  le x y := L.le (f x) (f y)
  le_refl x := L.le_refl (f x)
  le_trans _ _ _ h1 h2 := L.le_trans h1 h2
  le_antisymm _ _ h1 h2 := hf (L.le_antisymm h1 h2)
  le_total x y := L.le_total (f x) (f y)

@[simp]
theorem comap_le {β : Type*} (L : LinearPoset β) {f : Ω → β} (hf : Function.Injective f)
    (x y : Ω) : (L.comap hf).le x y ↔ L.le (f x) (f y) :=
  Iff.rfl

/-- Construct a `LinearPoset Ω` from an equivalence `e : Ω ≃ β` to a linearly ordered type `β`. -/
def ofEquiv {β : Type*} [LinearOrder β] (e : Ω ≃ β) : LinearPoset Ω :=
  (ofLinearOrder ‹LinearOrder β›).comap e.injective

@[simp]
theorem ofEquiv_le {β : Type*} [LinearOrder β] (e : Ω ≃ β) (x y : Ω) :
    (ofEquiv e).le x y ↔ e x ≤ e y :=
  Iff.rfl

/-- Strict order on a `LinearPoset`. -/
theorem lt_iff_not_ge (L : LinearPoset Ω) {x y : Ω} : L.lt x y ↔ ¬ L.le y x := by
  constructor
  · exact fun h ↦ (L.lt_iff_le_not_ge.mp h).2
  · intro hnyx
    rcases L.le_total x y with hxy | hyx
    · exact L.lt_iff_le_not_ge.mpr ⟨hxy, hnyx⟩
    · exact (hnyx hyx).elim

/-- Negated non-strict order in a linear poset is strict reverse order. -/
theorem not_le_iff_lt (L : LinearPoset Ω) {x y : Ω} : ¬ L.le x y ↔ L.lt y x :=
  L.lt_iff_not_ge.symm

/-- Trichotomy in a linear poset. -/
theorem lt_or_eq_or_gt (L : LinearPoset Ω) (x y : Ω) : L.lt x y ∨ x = y ∨ L.lt y x := by
  by_cases hxy : x = y
  · exact Or.inr (Or.inl hxy)
  · rcases L.le_total x y with h | h
    · exact Or.inl ⟨h, hxy⟩
    · exact Or.inr (Or.inr ⟨h, Ne.symm hxy⟩)

/-- No two elements are incomparable in a linear poset. -/
theorem not_incomp (L : LinearPoset Ω) (x y : Ω) : ¬ L.incomp x y := by
  intro ⟨h1, h2⟩
  rcases L.le_total x y with h | h
  · exact h1 h
  · exact h2 h

/-- Two linear posets are equal iff their strict orders agree. -/
theorem ext_lt {L₁ L₂ : LinearPoset Ω} (h : ∀ x y, L₁.lt x y ↔ L₂.lt x y) : L₁ = L₂ := by
  apply LinearPoset.ext
  funext x y
  apply propext
  by_cases hxy : x = y
  · subst hxy
    simp only [L₁.le_refl, L₂.le_refl]
  · constructor
    · intro h1
      exact ((h x y).mp ⟨h1, hxy⟩).1
    · intro h2
      exact ((h x y).mpr ⟨h2, hxy⟩).1

/-- `toPoset` is injective on `LinearPoset Ω`. -/
theorem toPoset_injective : Function.Injective (LinearPoset.toPoset (Ω := Ω)) := by
  intro L₁ L₂ h
  apply LinearPoset.ext
  exact congrArg Poset.le h

/-- `LinearPoset Ω` is finite whenever `Ω` is finite. -/
instance instFinite [Finite Ω] : Finite (LinearPoset Ω) :=
  Finite.of_injective LinearPoset.toPoset toPoset_injective

/-- `LinearPoset Ω` carries a `Fintype` instance when `Ω` is a `Fintype`. -/
noncomputable instance instFintype [Fintype Ω] : Fintype (LinearPoset Ω) :=
  Fintype.ofFinite (LinearPoset Ω)

end LinearPoset

section LinearExtensions

variable {Ω : Type u}

/-- `LinearExt P L` (`P ⊑ L`) holds when the linear poset `L` extends the poset `P`, i.e.,
`≤_P ⊆ ≤_L` (Section 2, `main.tex:162`). -/
def LinearExt (P : Poset Ω) (L : LinearPoset Ω) : Prop :=
  ∀ ⦃x y : Ω⦄, P.le x y → L.le x y

/-- Characterization of `LinearExt P L`. -/
theorem linearExt_iff (P : Poset Ω) (L : LinearPoset Ω) :
    LinearExt P L ↔ ∀ x y, P.le x y → L.le x y :=
  Iff.rfl

/-- Constructor for `LinearExt P L`. -/
theorem LinearExt.mk {P : Poset Ω} {L : LinearPoset Ω} (h : ∀ ⦃x y : Ω⦄, P.le x y → L.le x y) :
    LinearExt P L :=
  h

/-- Order preservation for `LinearExt P L`. -/
theorem LinearExt.le {P : Poset Ω} {L : LinearPoset Ω} (h : LinearExt P L) {x y : Ω}
    (hxy : P.le x y) : L.le x y :=
  h hxy

/-- Strict order is preserved by linear extensions. -/
theorem LinearExt.lt {P : Poset Ω} {L : LinearPoset Ω} (h : LinearExt P L) {x y : Ω}
    (hxy : P.lt x y) : L.lt x y :=
  ⟨h hxy.1, hxy.2⟩

/-- Every linear poset extends itself. -/
theorem linearExt_self (L : LinearPoset Ω) : LinearExt L.toPoset L :=
  fun _ _ h ↦ h

/-- The only linear extension of a linear poset is itself. -/
theorem linearExt_linearPoset_iff (L₁ L₂ : LinearPoset Ω) :
    LinearExt L₁.toPoset L₂ ↔ L₁ = L₂ := by
  constructor
  · intro h
    apply LinearPoset.ext
    funext x y
    apply propext
    refine ⟨fun h1 ↦ h h1, fun h2 ↦ ?_⟩
    by_contra h1
    have hlt : L₁.lt y x := L₁.not_le_iff_lt.mp h1
    exact hlt.2 (L₂.le_antisymm (h hlt.1) h2)
  · rintro rfl
    exact linearExt_self L₁

/-- The language `L(P)` of all linearizations (linear extensions) of a poset `P` (Section 2,
`main.tex:164`). -/
def lang (P : Poset Ω) : Set (LinearPoset Ω) :=
  { L | LinearExt P L }

@[simp]
theorem mem_lang_iff (P : Poset Ω) (L : LinearPoset Ω) : L ∈ lang P ↔ LinearExt P L :=
  Iff.rfl

/-- The language of a linear poset `L` is the singleton `{L}` (Section 2, `main.tex:164`). -/
theorem lang_linearPoset (L : LinearPoset Ω) : lang L.toPoset = {L} := by
  ext L'
  simp only [mem_lang_iff, Set.mem_singleton_iff, linearExt_linearPoset_iff, eq_comm]

/-- **Szpilrajn extension theorem** for `Poset Ω`: every poset admits at least one linear
extension, so `lang P` is nonempty (Section 1, `main.tex:83`). -/
theorem lang_nonempty (P : Poset Ω) : (lang P).Nonempty := by
  obtain ⟨s, hs, hPs⟩ := extend_partialOrder P.le
  exact ⟨LinearPoset.ofIsLinearOrder s, fun x y hxy ↦ hPs x y hxy⟩

/-- The intersection poset `⋂ L ∈ Υ, ≤_L` of a nonempty set of linear posets `Υ` (Section 4 and
Appendix Corollary 2, `main.tex:429, 523`). -/
def interPoset (Υ : Set (LinearPoset Ω)) (hΥ : Υ.Nonempty) : Poset Ω where
  le x y := ∀ L ∈ Υ, L.le x y
  le_refl x L _ := L.le_refl x
  le_trans _ _ _ h1 h2 L hL := L.le_trans (h1 L hL) (h2 L hL)
  le_antisymm _ _ h1 h2 := by
    obtain ⟨L₀, hL₀⟩ := hΥ
    exact L₀.le_antisymm (h1 L₀ hL₀) (h2 L₀ hL₀)

/-- Characterization of the order relation of `interPoset Υ hΥ`. -/
theorem interPoset_le_iff {Υ : Set (LinearPoset Ω)} (hΥ : Υ.Nonempty) {x y : Ω} :
    (interPoset Υ hΥ).le x y ↔ ∀ L ∈ Υ, L.le x y :=
  Iff.rfl

/-- Every linear poset in `Υ` extends `interPoset Υ hΥ`. -/
theorem subset_lang_interPoset {Υ : Set (LinearPoset Ω)} (hΥ : Υ.Nonempty) :
    Υ ⊆ lang (interPoset Υ hΥ) :=
  fun L hL _ _ h ↦ h L hL

/-- `interPoset Υ hΥ` is the largest poset whose language contains `Υ`. -/
theorem le_interPoset_of_subset_lang {P : Poset Ω} {Υ : Set (LinearPoset Ω)} (hΥ : Υ.Nonempty)
    (hsub : Υ ⊆ lang P) {x y : Ω} (h : P.le x y) : (interPoset Υ hΥ).le x y :=
  fun _ hL ↦ hsub hL h

/-- **Szpilrajn intersection theorem** (Section 4, `main.tex:429`): every poset is the intersection
of all its linear extensions, i.e. `≤_P = ⋂_{L ∈ L(P)} ≤_L`. -/
theorem le_iff_forall_mem_lang (P : Poset Ω) (x y : Ω) :
    P.le x y ↔ ∀ L ∈ lang P, L.le x y := by
  constructor
  · intro hxy L hL
    exact hL hxy
  · intro hall
    by_contra hnot
    -- Extend `P.le` by adding `y ≤ x` and taking transitive closure.
    let r : Ω → Ω → Prop := fun u v ↦ P.le u v ∨ (P.le u y ∧ P.le x v)
    have hr : IsPartialOrder Ω r :=
      { refl := fun u ↦ Or.inl (P.le_refl u)
        trans := by
          rintro u v w (huv | ⟨huy, hxv⟩) (hvw | ⟨hvy, hxw⟩)
          · exact Or.inl (P.le_trans huv hvw)
          · exact Or.inr ⟨P.le_trans huv hvy, hxw⟩
          · exact Or.inr ⟨huy, P.le_trans hxv hvw⟩
          · exact (hnot (P.le_trans hxv hvy)).elim
        antisymm := by
          rintro u v (huv | ⟨huy, hxv⟩) (hvu | ⟨hvy, hxu⟩)
          · exact P.le_antisymm huv hvu
          · exact (hnot (P.le_trans (P.le_trans hxu huv) hvy)).elim
          · exact (hnot (P.le_trans (P.le_trans hxv hvu) huy)).elim
          · exact (hnot (P.le_trans hxv hvy)).elim }
    obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
    let L : LinearPoset Ω := LinearPoset.ofIsLinearOrder s
    have hPL : L ∈ lang P := fun u v huv ↦ hrs u v (Or.inl huv)
    have hyx : L.le y x := hrs y x (Or.inr ⟨P.le_refl y, P.le_refl x⟩)
    have hxy : L.le x y := hall L hPL
    have heq : x = y := L.le_antisymm hxy hyx
    exact hnot (heq ▸ P.le_refl x)

/-- `interPoset (lang P) (lang_nonempty P) = P` (Section 4, `main.tex:429`). -/
theorem interPoset_lang (P : Poset Ω) : interPoset (lang P) (lang_nonempty P) = P := by
  apply Poset.ext
  funext x y
  exact propext (le_iff_forall_mem_lang P x y).symm

/-- Two posets have the same language if and only if they are equal. -/
theorem Poset.ext_lang (P Q : Poset Ω) : lang P = lang Q ↔ P = Q := by
  constructor
  · intro h
    have h1 := interPoset_lang P
    have h2 := interPoset_lang Q
    apply Poset.ext
    funext x y
    rw [← h1, ← h2]
    exact propext ⟨fun hx L hL ↦ hx L (h ▸ hL), fun hx L hL ↦ hx L (h.symm ▸ hL)⟩
  · rintro rfl
    rfl

end LinearExtensions

section PosetCover

variable {Ω : Type u}

/-- A set of posets `C` is a *poset cover* of a set of linear posets `Υ` if
`Υ = ⋃_{P ∈ C} L(P)` (Definition 1, `definition:pcp`, `main.tex:169-174`). -/
def IsPosetCover (Υ : Set (LinearPoset Ω)) (C : Set (Poset Ω)) : Prop :=
  (⋃ P ∈ C, lang P) = Υ

/-- Characterization of `IsPosetCover Υ C`. -/
theorem isPosetCover_iff (Υ : Set (LinearPoset Ω)) (C : Set (Poset Ω)) :
    IsPosetCover Υ C ↔ (⋃ P ∈ C, lang P) = Υ :=
  Iff.rfl

/-- Elementwise characterization of `IsPosetCover Υ C`: inclusion in both directions
(matching Section 3.2, `main.tex:318`). -/
theorem isPosetCover_iff_subset_and_superset (Υ : Set (LinearPoset Ω)) (C : Set (Poset Ω)) :
    IsPosetCover Υ C ↔
      (∀ L ∈ Υ, ∃ P ∈ C, LinearExt P L) ∧ (∀ L, L ∉ Υ → ∀ P ∈ C, ¬ LinearExt P L) := by
  constructor
  · intro h
    refine ⟨fun L hL ↦ ?_, fun L hL P hP hPL ↦ hL ?_⟩
    · have hmem : L ∈ ⋃ P ∈ C, lang P := h.symm ▸ hL
      simpa only [Set.mem_iUnion, mem_lang_iff, exists_prop] using hmem
    · rw [← h]
      exact Set.mem_biUnion hP hPL
  · rintro ⟨hsub, hsup⟩
    ext L
    simp only [Set.mem_iUnion, mem_lang_iff, exists_prop]
    constructor
    · rintro ⟨P, hP, hPL⟩
      by_contra hnot
      exact hsup L hnot P hP hPL
    · exact hsub L

/-- A finite set of posets `C` is a *minimum poset cover* of `Υ` if `C` is a poset cover of `Υ`
and every finite poset cover `C'` of `Υ` satisfies `C.card ≤ C'.card`
(Definition 1, `definition:pcp`, `main.tex:169-174`). -/
def IsMinPosetCover (Υ : Set (LinearPoset Ω)) (C : Finset (Poset Ω)) : Prop :=
  IsPosetCover Υ (C : Set (Poset Ω)) ∧
    ∀ C' : Finset (Poset Ω), IsPosetCover Υ (C' : Set (Poset Ω)) → C.card ≤ C'.card

/-- Characterization of `IsMinPosetCover Υ C`. -/
theorem isMinPosetCover_iff (Υ : Set (LinearPoset Ω)) (C : Finset (Poset Ω)) :
    IsMinPosetCover Υ C ↔
      IsPosetCover Υ (C : Set (Poset Ω)) ∧
        ∀ C' : Finset (Poset Ω), IsPosetCover Υ (C' : Set (Poset Ω)) → C.card ≤ C'.card :=
  Iff.rfl

/-- Every finite set `Υ` of linear posets has a finite poset cover (each linear poset covers
itself). -/
theorem exists_finset_posetCover (Υ : Finset (LinearPoset Ω)) :
    ∃ C : Finset (Poset Ω), IsPosetCover (Υ : Set (LinearPoset Ω)) (C : Set (Poset Ω)) := by
  classical
  refine ⟨Υ.image LinearPoset.toPoset, ?_⟩
  ext L
  simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, mem_lang_iff, exists_prop]
  constructor
  · rintro ⟨P, ⟨L', hL', rfl⟩, hext⟩
    rw [linearExt_linearPoset_iff] at hext
    exact hext ▸ hL'
  · intro hL
    exact ⟨L.toPoset, ⟨L, hL, rfl⟩, linearExt_self L⟩

/-- On a finite universe, every set `Υ` of linear posets admits a minimum poset cover. -/
theorem exists_isMinPosetCover [Finite Ω] (Υ : Set (LinearPoset Ω)) :
    ∃ C : Finset (Poset Ω), IsMinPosetCover Υ C := by
  classical
  have hfin : Υ.Finite := Set.toFinite Υ
  obtain ⟨C₀, hC₀⟩ := exists_finset_posetCover hfin.toFinset
  have hcov₀ : IsPosetCover Υ (C₀ : Set (Poset Ω)) := by
    simpa only [Set.Finite.coe_toFinset] using hC₀
  let P : ℕ → Prop := fun n ↦
    ∃ C : Finset (Poset Ω), C.card = n ∧ IsPosetCover Υ (C : Set (Poset Ω))
  have hex : ∃ n, P n := ⟨C₀.card, C₀, rfl, hcov₀⟩
  obtain ⟨C, hcard, hcov⟩ := Nat.find_spec hex
  refine ⟨C, hcov, fun C' hcov' ↦ ?_⟩
  rw [hcard]
  exact Nat.find_min' hex ⟨C', rfl, hcov'⟩

/-- The minimum cardinality of a poset cover of `Υ` (for a finite universe `Ω`). -/
noncomputable def minCoverCard [Finite Ω] (Υ : Set (LinearPoset Ω)) : ℕ :=
  (exists_isMinPosetCover Υ).choose.card

/-- Any minimum poset cover has cardinality equal to `minCoverCard Υ`. -/
theorem IsMinPosetCover.card_eq [Finite Ω] {Υ : Set (LinearPoset Ω)} {C : Finset (Poset Ω)}
    (hC : IsMinPosetCover Υ C) : C.card = minCoverCard Υ := by
  have hspec := (exists_isMinPosetCover Υ).choose_spec
  exact le_antisymm (hC.2 _ hspec.1) (hspec.2 _ hC.1)

/-- Any finite poset cover has cardinality at least `minCoverCard Υ`. -/
theorem minCoverCard_le_card [Finite Ω] {Υ : Set (LinearPoset Ω)} {C : Finset (Poset Ω)}
    (hC : IsPosetCover Υ (C : Set (Poset Ω))) : minCoverCard Υ ≤ C.card :=
  (exists_isMinPosetCover Υ).choose_spec.2 C hC

/-- There exists a finite poset cover of cardinality `minCoverCard Υ`. -/
theorem exists_posetCover_card_eq_minCoverCard [Finite Ω] (Υ : Set (LinearPoset Ω)) :
    ∃ C : Finset (Poset Ω), C.card = minCoverCard Υ ∧ IsPosetCover Υ (C : Set (Poset Ω)) :=
  ⟨_, rfl, (exists_isMinPosetCover Υ).choose_spec.1⟩

/-- The empty set of linear posets has minimum cover cardinality `0`. -/
theorem minCoverCard_empty [Finite Ω] : minCoverCard (∅ : Set (LinearPoset Ω)) = 0 := by
  have hcov : IsPosetCover (∅ : Set (LinearPoset Ω)) ((∅ : Finset (Poset Ω)) : Set (Poset Ω)) := by
    simp [IsPosetCover]
  exact Nat.eq_zero_of_le_zero (minCoverCard_le_card hcov)

/-- A nonempty set of linear posets has positive minimum cover cardinality. -/
theorem minCoverCard_pos_of_nonempty [Finite Ω] {Υ : Set (LinearPoset Ω)} (hΥ : Υ.Nonempty) :
    0 < minCoverCard Υ := by
  obtain ⟨C, hcard, hcov⟩ := exists_posetCover_card_eq_minCoverCard Υ
  rw [← hcard, Finset.card_pos]
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  subst hempty
  obtain ⟨L, hL⟩ := hΥ
  have hmem : L ∈ ⋃ P ∈ ((∅ : Finset (Poset Ω)) : Set (Poset Ω)), lang P := hcov.symm ▸ hL
  simp at hmem

/-- No poset has empty language (immediate from Szpilrajn's extension theorem). -/
theorem not_exists_poset_lang_eq_empty : ¬ ∃ P : Poset Ω, lang P = ∅ := by
  rintro ⟨P, hP⟩
  obtain ⟨L, hL⟩ := lang_nonempty P
  rw [hP] at hL
  exact hL

end PosetCover

end Papers.arxiv_2505_04013
