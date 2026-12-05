module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Campanini, Laura Cossu, Salvatore
   Tringali, "The Category of Atomic Monoids: Universal Constructions and Arithmetic
   Properties", arXiv:2502.06610 (v1), https://arxiv.org/abs/2502.06610v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.MonoidFactorization.Noncommutative
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Category.MonCat.Basic

/-!
# The Category `AtoMon` of Atomic Monoids

This module defines the bundled category `AtoMon` of atomic multiplicative monoids and
atom-preserving monoid homomorphisms (`arXiv:2502.06610v1`, Section 3), together with its basic
morphism API, unit/atom preservation and reflection lemmas (`\label{rem: AtoMon basics}`(ii)),
and the faithful, isomorphism-reflecting inclusion functor `AtoMon.incl : AtoMon ⥤ MonCat`.

## Main declarations

- `Papers.arxiv_2502_06610.AtoMon`, `AtoMon.of`, `AtoMon.Hom`, `AtoMon.ofHom`: bundled atomic
  monoids and atom-preserving monoid homomorphisms.
- `AtoMon.Hom.not_isUnit_map`, `AtoMon.Hom.isLocalHom`, `AtoMon.Hom.isUnit_map_iff`,
  `AtoMon.Hom.irreducible_map_iff`, `AtoMon.Hom.not_isUnit_not_irreducible_map`: preservation and
  reflection of units, atoms, and non-atom non-units.
- `AtoMon.isoOfMulEquiv`, `AtoMon.incl`, `AtoMon.hasForget₂MonCat`, `AtoMon.incl_faithful`,
  `AtoMon.incl_reflectsIsomorphisms`: isomorphism builder and inclusion into `MonCat`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.06610v1`):
- `\label{sec:basics-on-atomon}`: `AtoMon`, `AtoMon.Hom`, `AtoMon.incl`, `AtoMon.incl_faithful`,
  `AtoMon.incl_reflectsIsomorphisms`.
- `\label{rem: AtoMon basics}` (ii): `AtoMon.Hom.not_isUnit_map`, `AtoMon.Hom.isLocalHom`,
  `AtoMon.Hom.isUnit_map_iff`, `AtoMon.Hom.irreducible_map_iff`,
  `AtoMon.Hom.not_isUnit_not_irreducible_map`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_06610

universe u

open CategoryTheory Monoid

/-- The category of atomic multiplicative monoids and atom-preserving monoid homomorphisms. -/
structure AtoMon : Type (u + 1) where
  /-- The underlying monoid carrier. -/
  carrier : Type u
  [monoid : Monoid carrier]
  [atomic : IsAtomicMulMonoid carrier]

attribute [instance] AtoMon.monoid AtoMon.atomic

initialize_simps_projections AtoMon (carrier → coe, -monoid, -atomic)

namespace AtoMon

/-- Coercion of `AtoMon` objects to their underlying carrier type. -/
instance : CoeSort AtoMon (Type u) := ⟨AtoMon.carrier⟩

attribute [coe] AtoMon.carrier

/-- Construct a bundled `AtoMon` from an underlying type equipped with `Monoid` and
`IsAtomicMulMonoid` instances. -/
abbrev of (M : Type u) [Monoid M] [IsAtomicMulMonoid M] : AtoMon.{u} := ⟨M⟩

/-- The underlying type of `AtoMon.of M` is `M`. -/
theorem coe_of (M : Type u) [Monoid M] [IsAtomicMulMonoid M] : (AtoMon.of M : Type u) = M := rfl

/-- Morphisms in `AtoMon`: monoid homomorphisms sending irreducible elements to irreducible
elements. -/
@[ext]
structure Hom (A B : AtoMon.{u}) where
  _mkInternal ::
  /-- The underlying monoid homomorphism. -/
  hom' : A →* B
  /-- Every irreducible element of `A` maps to an irreducible element of `B`. -/
  map_irreducible' : ∀ {a : A}, Irreducible a → Irreducible (hom' a)

/-- The subtype of atom-preserving monoid homomorphisms, used as the `FunLike` morphism layer for
`ConcreteCategory AtoMon`. -/
abbrev HomSubtype (A B : AtoMon.{u}) : Type u :=
  { f : A →* B // ∀ a : A, Irreducible a → Irreducible (f a) }

/-- `FunLike` instance for `AtoMon.HomSubtype`. -/
@[macro_inline]
instance instFunLikeHomSubtype (A B : AtoMon.{u}) : FunLike (HomSubtype A B) A B where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- `MonoidHomClass` instance for `AtoMon.HomSubtype`. -/
instance instMonoidHomClassHomSubtype (A B : AtoMon.{u}) :
    MonoidHomClass (HomSubtype A B) A B where
  map_mul f := map_mul f.1
  map_one f := map_one f.1

/-- Category structure on `AtoMon`. -/
instance : Category AtoMon.{u} where
  Hom := Hom
  id X := ⟨MonoidHom.id X, fun ha ↦ ha⟩
  comp f g := ⟨g.hom'.comp f.hom', fun ha ↦ g.map_irreducible' (f.map_irreducible' ha)⟩

/-- Concrete category structure on `AtoMon` over `AtoMon.HomSubtype`. -/
instance : ConcreteCategory AtoMon.{u} HomSubtype where
  hom f := ⟨f.hom', fun _ ha ↦ f.map_irreducible' ha⟩
  ofHom f := ⟨f.1, fun ha ↦ f.2 _ ha⟩
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

/-- Extract the underlying `MonoidHom` of a morphism in `AtoMon`. -/
def Hom.hom {A B : AtoMon.{u}} (f : Hom A B) : A →* B := f.hom'

/-- Promote an atom-preserving `MonoidHom` to a morphism in `AtoMon`. -/
def ofHom {X Y : Type u} [Monoid X] [IsAtomicMulMonoid X] [Monoid Y] [IsAtomicMulMonoid Y]
    (f : X →* Y) (hf : ∀ {a : X}, Irreducible a → Irreducible (f a)) : of X ⟶ of Y := ⟨f, hf⟩

/-- Helper projection for `@[simps]` lemmas on `AtoMon.Hom`. -/
def Hom.Simps.hom (A B : AtoMon.{u}) (f : Hom A B) : A →* B := f.hom

initialize_simps_projections Hom (hom' → hom)

@[simp] lemma coe_id {X : AtoMon} : (𝟙 X : X → X) = id := rfl

@[simp] lemma coe_comp {X Y Z : AtoMon} {f : X ⟶ Y} {g : Y ⟶ Z} :
    (f ≫ g : X → Z) = g ∘ f := rfl

@[ext] lemma ext {X Y : AtoMon} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

@[simp] lemma hom_id {M : AtoMon} : (𝟙 M : M ⟶ M).hom = MonoidHom.id M := rfl

lemma id_apply (M : AtoMon) (x : M) : (𝟙 M : M ⟶ M) x = x := rfl

@[simp] lemma hom_comp {M N T : AtoMon} (f : M ⟶ N) (g : N ⟶ T) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

lemma comp_apply {M N T : AtoMon} (f : M ⟶ N) (g : N ⟶ T) (x : M) : (f ≫ g) x = g (f x) := rfl

@[ext] lemma hom_ext {M N : AtoMon} {f g : M ⟶ N} (hf : f.hom = g.hom) : f = g := Hom.ext hf

@[simp] lemma hom_ofHom {M N : Type u} [Monoid M] [IsAtomicMulMonoid M] [Monoid N]
    [IsAtomicMulMonoid N] (f : M →* N) (hf : ∀ {a : M}, Irreducible a → Irreducible (f a)) :
    (ofHom f hf).hom = f := rfl

@[simp] lemma ofHom_hom {M N : AtoMon} (f : M ⟶ N)
    {hf : ∀ {a : M}, Irreducible a → Irreducible (f.hom a)} : ofHom f.hom hf = f := rfl

@[simp] lemma ofHom_id {M : Type u} [Monoid M] [IsAtomicMulMonoid M] :
    ofHom (MonoidHom.id M) (fun ha ↦ ha) = 𝟙 (of M) := rfl

@[simp] lemma ofHom_comp {M N P : Type u} [Monoid M] [IsAtomicMulMonoid M] [Monoid N]
    [IsAtomicMulMonoid N] [Monoid P] [IsAtomicMulMonoid P] (f : M →* N) (g : N →* P)
    (hf : ∀ {a : M}, Irreducible a → Irreducible (f a))
    (hg : ∀ {b : N}, Irreducible b → Irreducible (g b)) :
    ofHom (g.comp f) (fun ha ↦ hg (hf ha)) = ofHom f hf ≫ ofHom g hg := rfl

@[simp] lemma ofHom_apply {X Y : Type u} [Monoid X] [IsAtomicMulMonoid X] [Monoid Y]
    [IsAtomicMulMonoid Y] (f : X →* Y) (hf : ∀ {a : X}, Irreducible a → Irreducible (f a))
    (x : X) : (ofHom f hf) x = f x := rfl

@[simp] lemma hom_apply {X Y : AtoMon} (f : X ⟶ Y) (x : X) : f.hom x = f x := rfl

@[simp]
lemma Hom.map_one {X Y : AtoMon} (f : X ⟶ Y) : f 1 = 1 :=
  f.hom.map_one

@[simp]
lemma Hom.map_mul {X Y : AtoMon} (f : X ⟶ Y) (x y : X) : f (x * y) = f x * f y :=
  f.hom.map_mul x y

@[simp]
lemma Hom.map_pow {X Y : AtoMon} (f : X ⟶ Y) (x : X) (n : ℕ) : f (x ^ n) = f x ^ n :=
  f.hom.map_pow x n

@[simp]
lemma Hom.map_list_prod {X Y : AtoMon} (f : X ⟶ Y) (l : List X) : f l.prod = (l.map f).prod :=
  f.hom.map_list_prod l

/-- An `AtoMon` morphism maps irreducible elements to irreducible elements. -/
lemma Hom.map_irreducible {A B : AtoMon.{u}} (f : A ⟶ B) {a : A} (ha : Irreducible a) :
    Irreducible (f a) :=
  f.map_irreducible' ha

/-- An `AtoMon` morphism maps non-units to non-units. -/
theorem Hom.not_isUnit_map {A B : AtoMon.{u}} (f : A ⟶ B) {a : A} (ha : ¬IsUnit a) :
    ¬IsUnit (f a) := by
  obtain ⟨l, hl_ne, hl_irr, rfl⟩ :=
    (isAtomicMulMonoid_iff_exists_list A).mp inferInstance a ha
  intro hu
  rw [Hom.map_list_prod] at hu
  have hl_map_ne : l.map f ≠ [] := mt List.map_eq_nil_iff.mp hl_ne
  rw [IsDedekindFiniteMonoid.isUnit_list_prod_iff hl_map_ne] at hu
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl_ne
  exact (f.map_irreducible (hl_irr x hx)).not_isUnit (hu (f x) (List.mem_map_of_mem hx))

/-- Every `AtoMon` morphism is a local monoid homomorphism. -/
instance Hom.isLocalHom {A B : AtoMon.{u}} (f : A ⟶ B) : IsLocalHom f.hom where
  map_nonunit a hfa := by
    by_contra ha
    exact f.not_isUnit_map ha hfa

/-- Local monoid homomorphism instance on the bundled subtype of an `AtoMon` morphism. -/
instance instIsLocalHomConcrete {A B : AtoMon.{u}} (f : A ⟶ B) :
    IsLocalHom (ConcreteCategory.hom f) where
  map_nonunit a hfa := by
    by_contra ha
    exact f.not_isUnit_map ha hfa

/-- An `AtoMon` morphism both preserves and reflects units. -/
theorem Hom.isUnit_map_iff {A B : AtoMon.{u}} (f : A ⟶ B) {a : A} :
    IsUnit (f a) ↔ IsUnit a :=
  _root_.isUnit_map_iff (ConcreteCategory.hom f) a

/-- An `AtoMon` morphism both preserves and reflects irreducibility. -/
@[simp]
theorem Hom.irreducible_map_iff {A B : AtoMon.{u}} (f : A ⟶ B) {a : A} :
    Irreducible (f a) ↔ Irreducible a :=
  ⟨fun hfa ↦ Irreducible.of_map hfa, fun ha ↦ f.map_irreducible ha⟩

/-- An `AtoMon` morphism maps non-unit non-atoms to non-unit non-atoms. -/
theorem Hom.not_isUnit_not_irreducible_map {A B : AtoMon.{u}} (f : A ⟶ B) {a : A}
    (hu : ¬IsUnit a) (hi : ¬Irreducible a) : ¬IsUnit (f a) ∧ ¬Irreducible (f a) :=
  ⟨f.not_isUnit_map hu, fun h ↦ hi (f.irreducible_map_iff.mp h)⟩

/-- Build an isomorphism in `AtoMon` from a `MulEquiv` between atomic monoids. -/
def isoOfMulEquiv {X Y : Type u} [Monoid X] [IsAtomicMulMonoid X] [Monoid Y]
    [IsAtomicMulMonoid Y] (e : X ≃* Y) : of X ≅ of Y where
  hom := ofHom e.toMonoidHom (fun ha ↦ ha.map e)
  inv := ofHom e.symm.toMonoidHom (fun hb ↦ hb.map e.symm)
  hom_inv_id := ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := ext fun y ↦ e.apply_symm_apply y

/-- The inclusion functor from `AtoMon` to `MonCat`. -/
def incl : AtoMon.{u} ⥤ MonCat.{u} where
  obj H := MonCat.of H
  map f := MonCat.ofHom f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
lemma incl_map_hom {A B : AtoMon.{u}} (f : A ⟶ B) : (incl.map f).hom = f.hom := rfl

/-- `AtoMon` forgets to `MonCat` via `AtoMon.incl`. -/
instance hasForget₂MonCat : HasForget₂ AtoMon.{u} MonCat.{u} where
  forget₂ := incl
  forget_comp := rfl

/-- The inclusion functor `AtoMon.incl` is faithful. -/
instance incl_faithful : incl.{u}.Faithful where
  map_injective h := hom_ext (congrArg MonCat.Hom.hom h)

/-- The inclusion functor `AtoMon.incl` reflects isomorphisms. -/
instance incl_reflectsIsomorphisms : incl.{u}.ReflectsIsomorphisms where
  reflects {A B} f _ := by
    let e : A ≃* B := (asIso (incl.map f)).monCatIsoToMulEquiv
    have hg : ∀ {b : B}, Irreducible b → Irreducible (e.symm.toMonoidHom b) :=
      fun hb ↦ hb.map e.symm
    refine ⟨⟨ofHom e.symm.toMonoidHom hg, ?_, ?_⟩⟩
    · ext x
      exact e.symm_apply_apply x
    · ext y
      exact e.apply_symm_apply y

end AtoMon

end Papers.arxiv_2502_06610
