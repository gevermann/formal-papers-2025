module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengming Bai, Li Guo, Yunhe Sheng, You
   Wang, "Braided dynamical groups, the dynamical Yang-Baxter equation and related structures",
   arXiv:2509.21708 (v1), https://arxiv.org/abs/2509.21708v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Dynamical Sets, the Dynamical Yang-Baxter Equation, and Dynamical Groups

This module formalizes the foundational objects of Section 2.1 and the first part of Section 2.2
of Bai, Guo, Sheng, and Wang (`arXiv:2509.21708v1`): the monoidal category `DynSet Λ` of dynamical
sets over a parameter set `Λ`, solutions of the dynamical Yang-Baxter equation (DYBE) and the
category `BraidedDynSet Λ`, dynamical semigroups, dynamical groups, dynamical subgroups,
homomorphisms of dynamical groups, constant and trivial dynamical groups, and dynamical group
factorizations.

## Main declarations

- `DynSet`, `DynSetHom`, `DynSet.instCategory`, `DynSet.instMonoidalCategory`,
  `DynSet.terminal`, `DynSet.isTerminal`: the monoidal category of dynamical sets and its terminal
  object.
- `dybeMap12`, `dybeMap23`, `SatisfiesDYBE`, `IsDYBESolution`, `IsLeftNondegenerateDYBE`,
  `IsNondegenerateDYBE`, `BraidedDynSet`: solutions of the dynamical Yang-Baxter equation and the
  category of braided dynamical sets.
- `DynSemigroup`, `DynGroup`, `DynSubgroup`, `DynGroupHom`, `ConstDynGroup`,
  `ConstDynGroup.IsTrivial`, `DynGroup.IsFactorization`: dynamical groups and basic algebraic
  properties (unit uniqueness, inverse uniqueness, left cancellation, conditional right
  cancellation, and fiberwise group structure of constant dynamical groups).

## Source correspondence

- `DynGpYBE-final.tex` (`arXiv:2509.21708v1`): Section 2.1 (lines 451–522, `defi:dYBE`, `DYBE`,
  `weight-zero`, `morphism-d-set`, `phi-tensor`, `composition-maps`) and Section 2.2 (lines
  524–675, `dynamical-group`, `product`, `unit`, `phi-asso`, `homo-d-group`, `r:constsyngp`).

## Formalization Notes

None in this module (counterexamples to examples and downstream statements are collected in
`FiniteExamplesAndErrata.lean` and documented in `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2509_21708

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits

universe u v w

/-! ### Dynamical sets and their monoidal category -/

/-- A dynamical set over a parameter type `Λ` consists of a carrier type `carrier` together with a
structure map `phi : Λ → carrier → Λ`. -/
@[ext]
structure DynSet (Λ : Type w) : Type (max u w + 1) where
  /-- The underlying set of elements. -/
  carrier : Type u
  /-- The dynamical structure map `φ : Λ × X → Λ`. -/
  phi : Λ → carrier → Λ

namespace DynSet

/-- A dynamical set is constant if `phi λ x = λ` for all `λ` and `x`. -/
def IsConstant {Λ : Type w} (X : DynSet.{u} Λ) : Prop :=
  ∀ (l : Λ) (x : X.carrier), X.phi l x = l

lemma isConstant_def {Λ : Type w} (X : DynSet.{u} Λ) :
    X.IsConstant = (∀ (l : Λ) (x : X.carrier), X.phi l x = l) := rfl

@[simp]
lemma isConstant_iff {Λ : Type w} (X : DynSet.{u} Λ) :
    X.IsConstant ↔ ∀ (l : Λ) (x : X.carrier), X.phi l x = l := Iff.rfl

/-- A dynamical subset of a dynamical set `X` is a subset of `X.carrier` equipped with the
restricted structure map. -/
def subset {Λ : Type w} (X : DynSet.{u} Λ) (S : Set X.carrier) : DynSet.{u} Λ where
  carrier := S
  phi l a := X.phi l a.1

@[simp]
lemma subset_phi {Λ : Type w} (X : DynSet.{u} Λ) (S : Set X.carrier) (l : Λ) (a : S) :
    (X.subset S).phi l a = X.phi l a.1 := rfl

/-- The constant dynamical set on a carrier type `X`. -/
def const (Λ : Type w) (X : Type u) : DynSet.{u} Λ where
  carrier := X
  phi l _ := l

@[simp]
lemma const_phi (Λ : Type w) (X : Type u) (l : Λ) (x : X) :
    (const Λ X).phi l x = l := rfl

lemma isConstant_const (Λ : Type w) (X : Type u) : (const Λ X).IsConstant :=
  fun _ _ ↦ rfl

end DynSet

/-- A morphism of dynamical sets from `X` to `Y` over `Λ` is a map `f : Λ → X.carrier → Y.carrier`
compatible with the structure maps: `Y.phi λ (f λ x) = X.phi λ x`. -/
@[ext]
structure DynSetHom {Λ : Type w} (X Y : DynSet.{u} Λ) : Type (max u w) where
  /-- The family of component maps `f_λ : X → Y`. -/
  toFun : Λ → X.carrier → Y.carrier
  /-- Compatibility with the dynamical structure maps. -/
  map_phi : ∀ (l : Λ) (x : X.carrier), Y.phi l (toFun l x) = X.phi l x

namespace DynSetHom

variable {Λ : Type w} {X Y Z W : DynSet.{u} Λ}

/-- The identity morphism on a dynamical set. -/
def id (X : DynSet.{u} Λ) : DynSetHom X X where
  toFun _ x := x
  map_phi _ _ := rfl

@[simp]
lemma id_toFun (X : DynSet.{u} Λ) (l : Λ) (x : X.carrier) :
    (id X).toFun l x = x := rfl

/-- Composition of morphisms of dynamical sets: `(g ∘ f)_λ = g_λ ∘ f_λ`. -/
def comp (g : DynSetHom Y Z) (f : DynSetHom X Y) : DynSetHom X Z where
  toFun l x := g.toFun l (f.toFun l x)
  map_phi l x := by rw [g.map_phi, f.map_phi]

@[simp]
lemma comp_toFun (g : DynSetHom Y Z) (f : DynSetHom X Y) (l : Λ) (x : X.carrier) :
    (comp g f).toFun l x = g.toFun l (f.toFun l x) := rfl

end DynSetHom

/-- The category `DSet_Λ` of dynamical sets over `Λ`. -/
instance instCategoryDynSet (Λ : Type w) : Category.{max u w} (DynSet.{u} Λ) where
  Hom X Y := DynSetHom X Y
  id X := DynSetHom.id X
  comp f g := DynSetHom.comp g f
  id_comp _ := by ext l x; rfl
  comp_id _ := by ext l x; rfl
  assoc _ _ _ := by ext l x; rfl

@[simp]
lemma dynSet_id_toFun {Λ : Type w} (X : DynSet.{u} Λ) (l : Λ) (x : X.carrier) :
    (𝟙 X : DynSetHom X X).toFun l x = x := rfl

@[simp]
lemma dynSet_comp_toFun {Λ : Type w} {X Y Z : DynSet.{u} Λ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (l : Λ) (x : X.carrier) :
    (f ≫ g).toFun l x = g.toFun l (f.toFun l x) := rfl

@[ext]
theorem dynSet_hom_ext {Λ : Type w} {X Y : DynSet.{u} Λ} {f g : X ⟶ Y}
    (h : ∀ (l : Λ) (x : X.carrier), f.toFun l x = g.toFun l x) : f = g := by
  exact DynSetHom.ext (funext fun l ↦ funext (h l))

/-- A morphism of dynamical sets is a categorical isomorphism if and only if each component map
`f_λ : X → Y` is bijective. -/
theorem dynSet_isIso_iff_bijective {Λ : Type w} {X Y : DynSet.{u} Λ} (f : X ⟶ Y) :
    IsIso f ↔ ∀ l : Λ, Function.Bijective (f.toFun l) := by
  classical
  constructor
  · intro hf l
    refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
    · have hinv₁ := congrArg (fun k : X ⟶ X ↦ k.toFun l x₁) (IsIso.hom_inv_id f)
      have hinv₂ := congrArg (fun k : X ⟶ X ↦ k.toFun l x₂) (IsIso.hom_inv_id f)
      simp only [dynSet_comp_toFun, dynSet_id_toFun] at hinv₁ hinv₂
      rw [← hinv₁, ← hinv₂, h]
    · refine ⟨(inv f).toFun l y, ?_⟩
      have hinv := congrArg (fun k : Y ⟶ Y ↦ k.toFun l y) (IsIso.inv_hom_id f)
      simpa only [dynSet_comp_toFun, dynSet_id_toFun] using hinv
  · intro hbij
    choose g hgL hgR using fun l ↦ Function.bijective_iff_has_inverse.mp (hbij l)
    refine ⟨⟨⟨g, fun l y ↦ ?_⟩, ?_, ?_⟩⟩
    · rw [← hgR l y]
      simpa [hgL l (g l y)] using (f.map_phi l (g l y)).symm
    · ext l x
      exact hgL l x
    · ext l y
      exact hgR l y

namespace DynSet

/-- The terminal object `(Λ, pr₂)` in the category `DSet_Λ`. -/
def terminal (Λ : Type w) : DynSet.{w} Λ where
  carrier := Λ
  phi _ μ := μ

@[simp]
lemma terminal_phi (Λ : Type w) (l μ : Λ) : (terminal Λ).phi l μ = μ := rfl

/-- `(Λ, pr₂)` is a terminal object in `DSet_Λ`. -/
def isTerminal (Λ : Type w) : IsTerminal (terminal Λ) :=
  IsTerminal.ofUniqueHom
    (fun X ↦ ⟨X.phi, fun _ _ ↦ rfl⟩)
    (fun X f ↦ by
      ext l x
      exact f.map_phi l x)

/-- Tensor product of two dynamical sets: `φ_{X×Y}(λ, x, y) = φ_Y(φ_X(λ, x), y)`. -/
def tensor {Λ : Type w} (X Y : DynSet.{u} Λ) : DynSet.{u} Λ where
  carrier := X.carrier × Y.carrier
  phi l p := Y.phi (X.phi l p.1) p.2

@[simp]
lemma tensor_phi {Λ : Type w} (X Y : DynSet.{u} Λ) (l : Λ) (x : X.carrier) (y : Y.carrier) :
    (tensor X Y).phi l (x, y) = Y.phi (X.phi l x) y := rfl

/-- Tensor product of morphisms in `DSet_Λ`:
`(f ⊗ g)(λ, x, y) = (f(λ, x), g(φ_X(λ, x), y))`. -/
def tensorHom {Λ : Type w} {X₁ Y₁ X₂ Y₂ : DynSet.{u} Λ}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : tensor X₁ X₂ ⟶ tensor Y₁ Y₂ where
  toFun l p := (f.toFun l p.1, g.toFun (X₁.phi l p.1) p.2)
  map_phi l p := by
    change Y₂.phi (Y₁.phi l (f.toFun l p.1)) (g.toFun (X₁.phi l p.1) p.2) =
      X₂.phi (X₁.phi l p.1) p.2
    rw [f.map_phi, g.map_phi]

@[simp]
lemma tensorHom_toFun {Λ : Type w} {X₁ Y₁ X₂ Y₂ : DynSet.{u} Λ}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (l : Λ) (x : X₁.carrier) (y : X₂.carrier) :
    (tensorHom f g).toFun l (x, y) = (f.toFun l x, g.toFun (X₁.phi l x) y) := rfl

/-- The monoidal unit object `1 = {1}` with `φ_1(λ, 1) = λ`. -/
def unit (Λ : Type w) : DynSet.{u} Λ where
  carrier := PUnit.{u + 1}
  phi l _ := l

@[simp]
lemma unit_phi (Λ : Type w) (l : Λ) (u : PUnit.{u + 1}) : (unit.{u} Λ).phi l u = l := rfl

/-- The associator isomorphism `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` in `DSet_Λ`. -/
def associatorIso {Λ : Type w} (X Y Z : DynSet.{u} Λ) :
    tensor (tensor X Y) Z ≅ tensor X (tensor Y Z) where
  hom := ⟨fun _ p ↦ (p.1.1, (p.1.2, p.2)), fun _ _ ↦ rfl⟩
  inv := ⟨fun _ p ↦ ((p.1, p.2.1), p.2.2), fun _ _ ↦ rfl⟩
  hom_inv_id := by ext l p; rfl
  inv_hom_id := by ext l p; rfl

/-- The left unitor isomorphism `1 ⊗ X ≅ X` in `DSet_Λ`. -/
def leftUnitorIso {Λ : Type w} (X : DynSet.{u} Λ) :
    tensor (unit.{u} Λ) X ≅ X where
  hom := ⟨fun _ p ↦ p.2, fun _ _ ↦ rfl⟩
  inv := ⟨fun _ x ↦ (PUnit.unit, x), fun _ _ ↦ rfl⟩
  hom_inv_id := by ext l p; cases p.1; rfl
  inv_hom_id := by ext l x; rfl

/-- The right unitor isomorphism `X ⊗ 1 ≅ X` in `DSet_Λ`. -/
def rightUnitorIso {Λ : Type w} (X : DynSet.{u} Λ) :
    tensor X (unit.{u} Λ) ≅ X where
  hom := ⟨fun _ p ↦ p.1, fun _ _ ↦ rfl⟩
  inv := ⟨fun _ x ↦ (x, PUnit.unit), fun _ _ ↦ rfl⟩
  hom_inv_id := by ext l p; cases p.2; rfl
  inv_hom_id := by ext l x; rfl

/-- The monoidal category structure on `DynSet Λ`. -/
instance instMonoidalCategory (Λ : Type w) : MonoidalCategory (DynSet.{u} Λ) where
  tensorObj := tensor
  whiskerLeft X _ _ g := tensorHom (𝟙 X) g
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom f g := tensorHom f g
  tensorUnit := unit.{u} Λ
  associator := associatorIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := by
    ext l ⟨x, y⟩
    change (f.toFun l x, g.toFun (X₁.phi l x) y) = (f.toFun l x, g.toFun (Y₁.phi l (f.toFun l x)) y)
    rw [f.map_phi]
  id_tensorHom_id _ _ := by ext l p; rfl
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := by
    ext l ⟨x, y⟩
    change (g₁.toFun l (f₁.toFun l x),
      g₂.toFun (Y₁.phi l (f₁.toFun l x)) (f₂.toFun (X₁.phi l x) y)) =
      (g₁.toFun l (f₁.toFun l x), g₂.toFun (X₁.phi l x) (f₂.toFun (X₁.phi l x) y))
    rw [f₁.map_phi]
  whiskerLeft_id _ _ := by ext l p; rfl
  id_whiskerRight _ _ := by ext l p; rfl
  associator_naturality _ _ _ := by
    ext l p
    rfl
  leftUnitor_naturality _ := by ext l p; rfl
  rightUnitor_naturality _ := by ext l p; rfl
  pentagon _ _ _ _ := by ext l p; rfl
  triangle _ _ := by ext l p; rfl

end DynSet

/-! ### The dynamical Yang-Baxter equation and braided dynamical sets -/

/-- The map `R(λ)_{12}(x, y, z) = (R(λ, x, y).1, R(λ, x, y).2, z)` for a dynamical map `R`. -/
def dybeMap12 {Λ : Type w} {X : Type u} (R : Λ → X × X → X × X) (l : Λ)
    (t : X × X × X) : X × X × X :=
  ((R l (t.1, t.2.1)).1, (R l (t.1, t.2.1)).2, t.2.2)

lemma dybeMap12_def {Λ : Type w} {X : Type u} (R : Λ → X × X → X × X) (l : Λ)
    (t : X × X × X) :
    dybeMap12 R l t = ((R l (t.1, t.2.1)).1, (R l (t.1, t.2.1)).2, t.2.2) := rfl

@[simp]
lemma dybeMap12_apply {Λ : Type w} {X : Type u} (R : Λ → X × X → X × X) (l : Λ)
    (x y z : X) :
    dybeMap12 R l (x, y, z) = ((R l (x, y)).1, (R l (x, y)).2, z) := rfl

/-- The map `R(φ_X(λ, X¹))_{23}(x, y, z) = (x, R(φ_X(λ, x), y, z))`. -/
def dybeMap23 {Λ : Type w} (X : DynSet.{u} Λ)
    (R : Λ → X.carrier × X.carrier → X.carrier × X.carrier)
    (l : Λ) (t : X.carrier × X.carrier × X.carrier) :
    X.carrier × X.carrier × X.carrier :=
  (t.1, R (X.phi l t.1) t.2)

lemma dybeMap23_def {Λ : Type w} (X : DynSet.{u} Λ)
    (R : Λ → X.carrier × X.carrier → X.carrier × X.carrier) (l : Λ)
    (t : X.carrier × X.carrier × X.carrier) :
    dybeMap23 X R l t = (t.1, R (X.phi l t.1) t.2) := rfl

@[simp]
lemma dybeMap23_apply {Λ : Type w} (X : DynSet.{u} Λ)
    (R : Λ → X.carrier × X.carrier → X.carrier × X.carrier) (l : Λ) (x y z : X.carrier) :
    dybeMap23 X R l (x, y, z) = (x, (R (X.phi l x) (y, z)).1, (R (X.phi l x) (y, z)).2) := rfl

/-- The left component `φ^λ_x(y) = (R(λ, x, y)).1` of a dynamical Yang-Baxter map. -/
def dybeLeft {Λ : Type w} {X : Type u} (R : Λ → X × X → X × X) (l : Λ) (x y : X) : X :=
  (R l (x, y)).1

lemma dybeLeft_def {Λ : Type w} {X : Type u} (R : Λ → X × X → X × X) (l : Λ) (x : X) :
    dybeLeft R l x = fun y ↦ (R l (x, y)).1 := rfl

@[simp]
lemma dybeLeft_apply {Λ : Type w} {X : Type u} (R : Λ → X × X → X × X) (l : Λ) (x y : X) :
    dybeLeft R l x y = (R l (x, y)).1 := rfl

/-- The right component `ψ^λ_y(x) = (R(λ, x, y)).2` of a dynamical Yang-Baxter map. -/
def dybeRight {Λ : Type w} {X : Type u} (R : Λ → X × X → X × X) (l : Λ) (y x : X) : X :=
  (R l (x, y)).2

lemma dybeRight_def {Λ : Type w} {X : Type u} (R : Λ → X × X → X × X) (l : Λ) (y : X) :
    dybeRight R l y = fun x ↦ (R l (x, y)).2 := rfl

@[simp]
lemma dybeRight_apply {Λ : Type w} {X : Type u} (R : Λ → X × X → X × X) (l : Λ) (y x : X) :
    dybeRight R l y x = (R l (x, y)).2 := rfl

/-- The weight-zero (or invariance) condition characterizing when a family of maps
`R : Λ → X × X → X × X` defines a morphism `X ⊗ X ⟶ X ⊗ X` in `DynSet Λ`. -/
def WeightZero {Λ : Type w} (X : DynSet.{u} Λ)
    (R : Λ → X.carrier × X.carrier → X.carrier × X.carrier) : Prop :=
  ∀ (l : Λ) (x y : X.carrier),
    X.phi (X.phi l (R l (x, y)).1) (R l (x, y)).2 = X.phi (X.phi l x) y

lemma weightZero_def {Λ : Type w} (X : DynSet.{u} Λ)
    (R : Λ → X.carrier × X.carrier → X.carrier × X.carrier) :
    WeightZero X R =
      (∀ (l : Λ) (x y : X.carrier),
        X.phi (X.phi l (R l (x, y)).1) (R l (x, y)).2 = X.phi (X.phi l x) y) := rfl

@[simp]
lemma weightZero_iff {Λ : Type w} (X : DynSet.{u} Λ)
    (R : Λ → X.carrier × X.carrier → X.carrier × X.carrier) :
    WeightZero X R ↔
      ∀ (l : Λ) (x y : X.carrier),
        X.phi (X.phi l (R l (x, y)).1) (R l (x, y)).2 = X.phi (X.phi l x) y := Iff.rfl

/-- The dynamical Yang-Baxter equation (braid relation) on a dynamical set `X`. -/
def SatisfiesDYBE {Λ : Type w} (X : DynSet.{u} Λ)
    (R : Λ → X.carrier × X.carrier → X.carrier × X.carrier) : Prop :=
  ∀ (l : Λ) (x y z : X.carrier),
    dybeMap12 R l (dybeMap23 X R l (dybeMap12 R l (x, y, z))) =
      dybeMap23 X R l (dybeMap12 R l (dybeMap23 X R l (x, y, z)))

lemma satisfiesDYBE_def {Λ : Type w} (X : DynSet.{u} Λ)
    (R : Λ → X.carrier × X.carrier → X.carrier × X.carrier) :
    SatisfiesDYBE X R =
      (∀ (l : Λ) (x y z : X.carrier),
        dybeMap12 R l (dybeMap23 X R l (dybeMap12 R l (x, y, z))) =
          dybeMap23 X R l (dybeMap12 R l (dybeMap23 X R l (x, y, z)))) := rfl

@[simp]
lemma satisfiesDYBE_iff {Λ : Type w} (X : DynSet.{u} Λ)
    (R : Λ → X.carrier × X.carrier → X.carrier × X.carrier) :
    SatisfiesDYBE X R ↔
      ∀ (l : Λ) (x y z : X.carrier),
        dybeMap12 R l (dybeMap23 X R l (dybeMap12 R l (x, y, z))) =
          dybeMap23 X R l (dybeMap12 R l (dybeMap23 X R l (x, y, z))) := Iff.rfl

/-- A solution of the dynamical Yang-Baxter equation on `X` is an isomorphism of dynamical sets
`R : X ⊗ X ⟶ X ⊗ X` (weight-zero and componentwise bijective) satisfying the DYBE. -/
def IsDYBESolution {Λ : Type w} (X : DynSet.{u} Λ)
    (R : Λ → X.carrier × X.carrier → X.carrier × X.carrier) : Prop :=
  WeightZero X R ∧ (∀ l : Λ, Function.Bijective (R l)) ∧ SatisfiesDYBE X R

lemma isDYBESolution_def {Λ : Type w} (X : DynSet.{u} Λ)
    (R : Λ → X.carrier × X.carrier → X.carrier × X.carrier) :
    IsDYBESolution X R =
      (WeightZero X R ∧ (∀ l : Λ, Function.Bijective (R l)) ∧ SatisfiesDYBE X R) := rfl

@[simp]
lemma isDYBESolution_iff {Λ : Type w} (X : DynSet.{u} Λ)
    (R : Λ → X.carrier × X.carrier → X.carrier × X.carrier) :
    IsDYBESolution X R ↔
      WeightZero X R ∧ (∀ l : Λ, Function.Bijective (R l)) ∧ SatisfiesDYBE X R := Iff.rfl

/-- A solution of the DYBE is left non-degenerate if each left map `φ^λ_x` is bijective. -/
def IsLeftNondegenerateDYBE {Λ : Type w} (X : DynSet.{u} Λ)
    (R : Λ → X.carrier × X.carrier → X.carrier × X.carrier) : Prop :=
  IsDYBESolution X R ∧ ∀ (l : Λ) (x : X.carrier), Function.Bijective (dybeLeft R l x)

lemma isLeftNondegenerateDYBE_def {Λ : Type w} (X : DynSet.{u} Λ)
    (R : Λ → X.carrier × X.carrier → X.carrier × X.carrier) :
    IsLeftNondegenerateDYBE X R =
      (IsDYBESolution X R ∧ ∀ (l : Λ) (x : X.carrier), Function.Bijective (dybeLeft R l x)) := rfl

@[simp]
lemma isLeftNondegenerateDYBE_iff {Λ : Type w} (X : DynSet.{u} Λ)
    (R : Λ → X.carrier × X.carrier → X.carrier × X.carrier) :
    IsLeftNondegenerateDYBE X R ↔
      IsDYBESolution X R ∧ ∀ (l : Λ) (x : X.carrier), Function.Bijective (dybeLeft R l x) :=
  Iff.rfl

/-- A solution of the DYBE is non-degenerate if both `φ^λ_x` and `ψ^λ_y` are bijective for all
`λ ∈ Λ` and `x, y ∈ X`. -/
def IsNondegenerateDYBE {Λ : Type w} (X : DynSet.{u} Λ)
    (R : Λ → X.carrier × X.carrier → X.carrier × X.carrier) : Prop :=
  IsDYBESolution X R ∧
    (∀ (l : Λ) (x : X.carrier), Function.Bijective (dybeLeft R l x)) ∧
    (∀ (l : Λ) (y : X.carrier), Function.Bijective (dybeRight R l y))

lemma isNondegenerateDYBE_def {Λ : Type w} (X : DynSet.{u} Λ)
    (R : Λ → X.carrier × X.carrier → X.carrier × X.carrier) :
    IsNondegenerateDYBE X R =
      (IsDYBESolution X R ∧
        (∀ (l : Λ) (x : X.carrier), Function.Bijective (dybeLeft R l x)) ∧
        (∀ (l : Λ) (y : X.carrier), Function.Bijective (dybeRight R l y))) := rfl

@[simp]
lemma isNondegenerateDYBE_iff {Λ : Type w} (X : DynSet.{u} Λ)
    (R : Λ → X.carrier × X.carrier → X.carrier × X.carrier) :
    IsNondegenerateDYBE X R ↔
      IsDYBESolution X R ∧
        (∀ (l : Λ) (x : X.carrier), Function.Bijective (dybeLeft R l x)) ∧
        (∀ (l : Λ) (y : X.carrier), Function.Bijective (dybeRight R l y)) := Iff.rfl

/-- A braided dynamical set `(X, R)` consists of a dynamical set `X` equipped with a solution `R`
of the dynamical Yang-Baxter equation. -/
@[ext]
structure BraidedDynSet (Λ : Type w) : Type (max u w + 1) where
  /-- The underlying dynamical set. -/
  toDynSet : DynSet.{u} Λ
  /-- The dynamical Yang-Baxter map `R : Λ → X × X → X × X`. -/
  sol : Λ → toDynSet.carrier × toDynSet.carrier → toDynSet.carrier × toDynSet.carrier
  /-- Proof that `sol` is a solution of the DYBE. -/
  isSol : IsDYBESolution toDynSet sol

/-- The isomorphism `X ⊗ X ⟶ X ⊗ X` in `DynSet Λ` associated to a braided dynamical set. -/
def BraidedDynSet.solHom {Λ : Type w} (X : BraidedDynSet.{u} Λ) :
    X.toDynSet.tensor X.toDynSet ⟶ X.toDynSet.tensor X.toDynSet where
  toFun := X.sol
  map_phi l p := X.isSol.1 l p.1 p.2

/-- A morphism of braided dynamical sets is a morphism of dynamical sets intertwining the
dynamical Yang-Baxter maps: `(f ⊗ f) ∘ R_X = R_Y ∘ (f ⊗ f)`. -/
@[ext]
structure BraidedDynSetHom {Λ : Type w} (X Y : BraidedDynSet.{u} Λ) : Type (max u w)
    extends DynSetHom X.toDynSet Y.toDynSet where
  /-- Intertwining condition `(f ⊗ f) ∘ R_X = R_Y ∘ (f ⊗ f)`. -/
  map_sol : ∀ (l : Λ) (x y : X.toDynSet.carrier),
    (toFun l (X.sol l (x, y)).1,
      toFun (X.toDynSet.phi l (X.sol l (x, y)).1) (X.sol l (x, y)).2) =
    Y.sol l (toFun l x, toFun (X.toDynSet.phi l x) y)

/-- The identity morphism of a braided dynamical set. -/
def BraidedDynSetHom.id {Λ : Type w} (X : BraidedDynSet.{u} Λ) : BraidedDynSetHom X X where
  toDynSetHom := DynSetHom.id X.toDynSet
  map_sol _ _ _ := rfl

/-- Composition of morphisms of braided dynamical sets. -/
def BraidedDynSetHom.comp {Λ : Type w} {X Y Z : BraidedDynSet.{u} Λ}
    (g : BraidedDynSetHom Y Z) (f : BraidedDynSetHom X Y) : BraidedDynSetHom X Z where
  toDynSetHom := DynSetHom.comp g.toDynSetHom f.toDynSetHom
  map_sol l x y := by
    have h1 := f.map_sol l x y
    have h1₁ : f.toFun l (X.sol l (x, y)).1 =
        (Y.sol l (f.toFun l x, f.toFun (X.toDynSet.phi l x) y)).1 := congrArg Prod.fst h1
    have h1₂ : f.toFun (X.toDynSet.phi l (X.sol l (x, y)).1) (X.sol l (x, y)).2 =
        (Y.sol l (f.toFun l x, f.toFun (X.toDynSet.phi l x) y)).2 := congrArg Prod.snd h1
    have h2 := g.map_sol l (f.toFun l x) (f.toFun (X.toDynSet.phi l x) y)
    rw [f.map_phi] at h2
    simp only [DynSetHom.comp_toFun]
    rw [← h2, ← h1₁, ← h1₂, f.map_phi]

/-- The category `Br(DSet_Λ)` of braided dynamical sets over `Λ`. -/
instance instCategoryBraidedDynSet (Λ : Type w) :
    Category.{max u w} (BraidedDynSet.{u} Λ) where
  Hom X Y := BraidedDynSetHom X Y
  id X := BraidedDynSetHom.id X
  comp f g := BraidedDynSetHom.comp g f
  id_comp _ := BraidedDynSetHom.ext (funext fun _ ↦ funext fun _ ↦ rfl)
  comp_id _ := BraidedDynSetHom.ext (funext fun _ ↦ funext fun _ ↦ rfl)
  assoc _ _ _ := BraidedDynSetHom.ext (funext fun _ ↦ funext fun _ ↦ rfl)

@[ext]
theorem braidedDynSet_hom_ext {Λ : Type w} {X Y : BraidedDynSet.{u} Λ} {f g : X ⟶ Y}
    (h : ∀ (l : Λ) (x : X.toDynSet.carrier),
      (f : BraidedDynSetHom X Y).toFun l x = (g : BraidedDynSetHom X Y).toFun l x) : f = g :=
  BraidedDynSetHom.ext (funext fun l ↦ funext (h l))

/-! ### Dynamical semigroups and dynamical groups -/

/-- A dynamical semigroup over `Λ` is a dynamical set equipped with a morphism
`mul : G ⊗ G ⟶ G` satisfying the dynamical associative law. -/
@[ext]
structure DynSemigroup (Λ : Type w) : Type (max u w + 1) extends DynSet.{u} Λ where
  /-- The dynamical product `∘_λ : G × G → G`. -/
  mul : Λ → carrier → carrier → carrier
  /-- Morphism condition `φ_G(λ, a ∘_λ b) = φ_G(φ_G(λ, a), b)`. -/
  phi_mul : ∀ (l : Λ) (a b : carrier), phi l (mul l a b) = phi (phi l a) b
  /-- Dynamical associativity `a ∘_λ (b ∘_{φ(λ, a)} c) = (a ∘_λ b) ∘_λ c`. -/
  mul_assoc : ∀ (l : Λ) (a b c : carrier),
    mul l a (mul (phi l a) b c) = mul l (mul l a b) c

/-- A dynamical group over `Λ` is a dynamical semigroup equipped with a unit `one` and
parameter-dependent inverses `inv`. -/
@[ext]
structure DynGroup (Λ : Type w) : Type (max u w + 1) extends DynSemigroup.{u} Λ where
  /-- The unit element `e_G`. -/
  one : carrier
  /-- Left unit law `e_G ∘_λ a = a`. -/
  one_mul : ∀ (l : Λ) (a : carrier), mul l one a = a
  /-- Right unit law `a ∘_λ e_G = a`. -/
  mul_one : ∀ (l : Λ) (a : carrier), mul l a one = a
  /-- Unit compatibility with `φ`: `φ_G(λ, e_G) = λ`. -/
  phi_one : ∀ l : Λ, phi l one = l
  /-- The dynamical inverse map `a ↦ ā^λ`. -/
  inv : Λ → carrier → carrier
  /-- Right inverse law `a ∘_λ ā^λ = e_G`. -/
  mul_inv : ∀ (l : Λ) (a : carrier), mul l a (inv l a) = one
  /-- Left inverse law `ā^λ ∘_{φ(λ, a)} a = e_G`. -/
  inv_mul : ∀ (l : Λ) (a : carrier), mul (phi l a) (inv l a) a = one

namespace DynGroup

variable {Λ : Type w} (G : DynGroup.{u} Λ)

attribute [simp] one_mul mul_one phi_one mul_inv inv_mul

/-- Applying `φ` to an inverse returns to the original parameter: `φ(φ(λ, a), ā^λ) = λ`. -/
@[simp]
theorem phi_inv (l : Λ) (a : G.carrier) : G.phi (G.phi l a) (G.inv l a) = l := by
  rw [← G.phi_mul, G.mul_inv, G.phi_one]

/-- `G.mul (φ(λ, a)) (G.inv l a) (G.mul l a b) = b`. -/
@[simp]
theorem inv_mul_cancel_left (l : Λ) (a b : G.carrier) :
    G.mul (G.phi l a) (G.inv l a) (G.mul l a b) = b := by
  have h := G.mul_assoc (G.phi l a) (G.inv l a) a b
  rw [G.phi_inv, G.inv_mul, G.one_mul] at h
  exact h

/-- `G.mul l a (G.mul (φ(λ, a)) (G.inv l a) b) = b`. -/
@[simp]
theorem mul_inv_cancel_left (l : Λ) (a b : G.carrier) :
    G.mul l a (G.mul (G.phi l a) (G.inv l a) b) = b := by
  have h := G.mul_assoc l a (G.inv l a) b
  rw [G.mul_inv, G.one_mul] at h
  exact h

/-- Left cancellation holds unconditionally in every dynamical group. -/
theorem left_cancel {l : Λ} {a b c : G.carrier} (h : G.mul l a b = G.mul l a c) : b = c := by
  have h1 := congrArg (G.mul (G.phi l a) (G.inv l a)) h
  simpa only [G.inv_mul_cancel_left] using h1

/-- Conditional right cancellation: `b ∘_λ a = c ∘_λ a` implies `b = c` provided
`φ(λ, b) = φ(λ, c)`. -/
theorem right_cancel_of_phi_eq {l : Λ} {a b c : G.carrier}
    (h : G.mul l b a = G.mul l c a) (hphi : G.phi l b = G.phi l c) : b = c := by
  have h1 := congrArg (fun x ↦ G.mul l x (G.inv (G.phi l b) a)) h
  rw [← G.mul_assoc, G.mul_inv, G.mul_one] at h1
  rw [hphi, ← G.mul_assoc, G.mul_inv, G.mul_one] at h1
  exact h1

/-- Uniqueness of the unit element in a dynamical group (given any parameter `l : Λ`). -/
theorem one_unique {e : G.carrier} (l : Λ) (he : ∀ a : G.carrier, G.mul l e a = a) :
    e = G.one := by
  have h := he G.one
  rwa [G.mul_one] at h

/-- Any right inverse of `a` at parameter `l` equals `G.inv l a`. -/
theorem eq_inv_of_mul_eq_one {l : Λ} {a b : G.carrier} (h : G.mul l a b = G.one) :
    b = G.inv l a :=
  G.left_cancel (h.trans (G.mul_inv l a).symm)

/-- Any left inverse of `a` at `φ(λ, a)` with `φ(φ(λ, a), b) = λ` equals `G.inv l a`. -/
theorem eq_inv_of_mul_eq_one_left {l : Λ} {a b : G.carrier}
    (h : G.mul (G.phi l a) b a = G.one) (hphi : G.phi (G.phi l a) b = l) :
    b = G.inv l a :=
  G.right_cancel_of_phi_eq (h.trans (G.inv_mul l a).symm) (hphi.trans (G.phi_inv l a).symm)

/-- The inverse of the unit is the unit: `ē^λ = e_G`. -/
@[simp]
theorem inv_one (l : Λ) : G.inv l G.one = G.one :=
  (G.eq_inv_of_mul_eq_one (G.mul_one l G.one)).symm

/-- Involution of dynamical inverses: `inv (φ(λ, a)) (inv λ a) = a`. -/
@[simp]
theorem inv_inv (l : Λ) (a : G.carrier) : G.inv (G.phi l a) (G.inv l a) = a :=
  (G.eq_inv_of_mul_eq_one (G.inv_mul l a)).symm

/-- Product-inverse reversal formula:
`inv λ (a ∘_λ b) = inv (φ(λ, a)) b ∘_{φ(λ, a ∘_λ b)} inv λ a`. -/
theorem inv_mul_rev (l : Λ) (a b : G.carrier) :
    G.inv l (G.mul l a b) =
      G.mul (G.phi l (G.mul l a b)) (G.inv (G.phi l a) b) (G.inv l a) := by
  symm
  apply G.eq_inv_of_mul_eq_one
  rw [← G.mul_assoc, G.phi_mul, G.mul_assoc (G.phi l a), G.mul_inv, G.one_mul, G.mul_inv]

/-- Left multiplication `b ↦ a ∘_λ b` is bijective with inverse `c ↦ ā^λ ∘_{φ(λ, a)} c`. -/
theorem mul_left_bijective (l : Λ) (a : G.carrier) :
    Function.Bijective (fun b ↦ G.mul l a b) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun c ↦ G.mul (G.phi l a) (G.inv l a) c, ?_, ?_⟩
  · intro b
    exact G.inv_mul_cancel_left l a b
  · intro c
    exact G.mul_inv_cancel_left l a c

/-- An idempotent in a dynamical group must be the unit. -/
theorem mul_self_eq_self_iff (l : Λ) (a : G.carrier) :
    G.mul l a a = a ↔ a = G.one := by
  constructor
  · intro h
    exact G.left_cancel (h.trans (G.mul_one l a).symm)
  · rintro rfl
    exact G.mul_one l G.one

/-- A dynamical group is constant if its underlying dynamical set is constant. -/
def IsConstant : Prop := G.toDynSet.IsConstant

lemma isConstant_def : G.IsConstant = G.toDynSet.IsConstant := rfl

@[simp]
lemma isConstant_iff : G.IsConstant ↔ ∀ (l : Λ) (a : G.carrier), G.phi l a = l := Iff.rfl

end DynGroup

/-- A dynamical subgroup of a dynamical group `G` is a subset closed under the dynamical products,
containing the unit, and closed under dynamical inverses. -/
@[ext]
structure DynSubgroup {Λ : Type w} (G : DynGroup.{u} Λ) : Type (max u w) where
  /-- The underlying subset of `G.carrier`. -/
  carrier : Set G.carrier
  /-- Closure under dynamical multiplication. -/
  mul_mem' : ∀ {l : Λ} {a b : G.carrier}, a ∈ carrier → b ∈ carrier → G.mul l a b ∈ carrier
  /-- Containment of the unit element. -/
  one_mem' : G.one ∈ carrier
  /-- Closure under dynamical inversion. -/
  inv_mem' : ∀ {l : Λ} {a : G.carrier}, a ∈ carrier → G.inv l a ∈ carrier

/-- The dynamical group induced on a dynamical subgroup. -/
def DynSubgroup.toDynGroup {Λ : Type w} {G : DynGroup.{u} Λ} (S : DynSubgroup G) :
    DynGroup.{u} Λ where
  carrier := S.carrier
  phi l a := G.phi l a.1
  mul l a b := ⟨G.mul l a.1 b.1, S.mul_mem' a.2 b.2⟩
  phi_mul l a b := G.phi_mul l a.1 b.1
  mul_assoc l a b c := Subtype.ext (G.mul_assoc l a.1 b.1 c.1)
  one := ⟨G.one, S.one_mem'⟩
  one_mul l a := Subtype.ext (G.one_mul l a.1)
  mul_one l a := Subtype.ext (G.mul_one l a.1)
  phi_one l := G.phi_one l
  inv l a := ⟨G.inv l a.1, S.inv_mem' a.2⟩
  mul_inv l a := Subtype.ext (G.mul_inv l a.1)
  inv_mul l a := Subtype.ext (G.inv_mul l a.1)

/-- Predicate stating that a subset `S ⊆ G.carrier` is a dynamical subgroup of `G`. -/
def IsDynSubgroup {Λ : Type w} (G : DynGroup.{u} Λ) (S : Set G.carrier) : Prop :=
  (∀ (l : Λ) {a b : G.carrier}, a ∈ S → b ∈ S → G.mul l a b ∈ S) ∧
    G.one ∈ S ∧
    (∀ (l : Λ) {a : G.carrier}, a ∈ S → G.inv l a ∈ S)

lemma isDynSubgroup_def {Λ : Type w} (G : DynGroup.{u} Λ) (S : Set G.carrier) :
    IsDynSubgroup G S =
      ((∀ (l : Λ) {a b : G.carrier}, a ∈ S → b ∈ S → G.mul l a b ∈ S) ∧
        G.one ∈ S ∧
        (∀ (l : Λ) {a : G.carrier}, a ∈ S → G.inv l a ∈ S)) := rfl

@[simp]
lemma isDynSubgroup_iff {Λ : Type w} (G : DynGroup.{u} Λ) (S : Set G.carrier) :
    IsDynSubgroup G S ↔
      (∀ (l : Λ) {a b : G.carrier}, a ∈ S → b ∈ S → G.mul l a b ∈ S) ∧
        G.one ∈ S ∧
        (∀ (l : Λ) {a : G.carrier}, a ∈ S → G.inv l a ∈ S) := Iff.rfl

/-- A dynamical group `G` factors into dynamical subgroups `S₁` and `S₂` if `S₁` and `S₂` are
dynamical subgroups with `S₁ ∩ S₂ = {e_G}` and every element `g ∈ G` decomposes as `s₁ ∘_λ s₂`
with `s₁ ∈ S₁`, `s₂ ∈ S₂` for each `λ ∈ Λ`. -/
def DynGroup.IsFactorization {Λ : Type w} (G : DynGroup.{u} Λ)
    (S₁ S₂ : Set G.carrier) : Prop :=
  IsDynSubgroup G S₁ ∧ IsDynSubgroup G S₂ ∧
    S₁ ∩ S₂ = {G.one} ∧
    ∀ (l : Λ) (g : G.carrier), ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, G.mul l s₁ s₂ = g

lemma DynGroup.isFactorization_def {Λ : Type w} (G : DynGroup.{u} Λ)
    (S₁ S₂ : Set G.carrier) :
    G.IsFactorization S₁ S₂ =
      (IsDynSubgroup G S₁ ∧ IsDynSubgroup G S₂ ∧
        S₁ ∩ S₂ = {G.one} ∧
        ∀ (l : Λ) (g : G.carrier), ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, G.mul l s₁ s₂ = g) := rfl

/-- A homomorphism of dynamical groups is a morphism of dynamical sets preserving the dynamical
multiplication: `Ψ_λ(a ∘_λ b) = Ψ_λ(a) ∘'_λ Ψ_{φ_G(λ, a)}(b)`. -/
@[ext]
structure DynGroupHom {Λ : Type w} (G H : DynGroup.{u} Λ) : Type (max u w)
    extends DynSetHom G.toDynSet H.toDynSet where
  /-- Compatibility with dynamical multiplication. -/
  map_mul : ∀ (l : Λ) (a b : G.carrier),
    toFun l (G.mul l a b) = H.mul l (toFun l a) (toFun (G.phi l a) b)

namespace DynGroupHom

variable {Λ : Type w} {G H K : DynGroup.{u} Λ}

/-- Every homomorphism of dynamical groups preserves the unit element. -/
@[simp]
theorem map_one (f : DynGroupHom G H) (l : Λ) : f.toFun l G.one = H.one := by
  have h := f.map_mul l G.one G.one
  rw [G.mul_one, G.phi_one] at h
  exact (H.mul_self_eq_self_iff l (f.toFun l G.one)).mp h.symm

/-- Every homomorphism of dynamical groups preserves dynamical inverses:
`Ψ_{φ_G(λ, a)}(ā^λ) = (Ψ_λ(a))⁻^λ`. -/
@[simp]
theorem map_inv (f : DynGroupHom G H) (l : Λ) (a : G.carrier) :
    f.toFun (G.phi l a) (G.inv l a) = H.inv l (f.toFun l a) := by
  apply H.eq_inv_of_mul_eq_one
  rw [← f.map_mul, G.mul_inv, f.map_one]

/-- The identity homomorphism of a dynamical group. -/
def id (G : DynGroup.{u} Λ) : DynGroupHom G G where
  toDynSetHom := DynSetHom.id G.toDynSet
  map_mul _ _ _ := rfl

/-- Composition of homomorphisms of dynamical groups. -/
def comp (g : DynGroupHom H K) (f : DynGroupHom G H) : DynGroupHom G K where
  toDynSetHom := DynSetHom.comp g.toDynSetHom f.toDynSetHom
  map_mul l a b := by
    simp only [DynSetHom.comp_toFun, f.map_mul, g.map_mul, f.map_phi]

end DynGroupHom

/-- The category of dynamical groups over `Λ`. -/
instance instCategoryDynGroup (Λ : Type w) : Category.{max u w} (DynGroup.{u} Λ) where
  Hom G H := DynGroupHom G H
  id G := DynGroupHom.id G
  comp f g := DynGroupHom.comp g f
  id_comp _ := by apply DynGroupHom.ext; rfl
  comp_id _ := by apply DynGroupHom.ext; rfl
  assoc _ _ _ := by apply DynGroupHom.ext; rfl

@[ext]
theorem dynGroup_hom_ext {Λ : Type w} {G H : DynGroup.{u} Λ} {f g : G ⟶ H}
    (h : ∀ (l : Λ) (x : G.carrier),
      (f : DynGroupHom G H).toFun l x = (g : DynGroupHom G H).toFun l x) : f = g :=
  DynGroupHom.ext (funext fun l ↦ funext (h l))

/-! ### Constant and trivial dynamical groups -/

/-- A constant dynamical group over `Λ` is a dynamical group with `φ_H(λ, x) = λ` for all
`λ ∈ Λ` and `x ∈ H`. Equivalently, it is a family of groups on the same carrier sharing a common
unit element. -/
@[ext]
structure ConstDynGroup (Λ : Type w) : Type (max u w + 1) where
  /-- The underlying set `H`. -/
  carrier : Type u
  /-- The family of binary operations `·_λ : H × H → H`. -/
  mul : Λ → carrier → carrier → carrier
  /-- Associativity of `·_λ` for each `λ`. -/
  mul_assoc : ∀ (l : Λ) (x y z : carrier), mul l x (mul l y z) = mul l (mul l x y) z
  /-- The shared unit element `e_H`. -/
  one : carrier
  /-- Left unit law. -/
  one_mul : ∀ (l : Λ) (x : carrier), mul l one x = x
  /-- Right unit law. -/
  mul_one : ∀ (l : Λ) (x : carrier), mul l x one = x
  /-- The family of inverses `x ↦ x^λ`. -/
  inv : Λ → carrier → carrier
  /-- Right inverse law. -/
  mul_inv : ∀ (l : Λ) (x : carrier), mul l x (inv l x) = one
  /-- Left inverse law. -/
  inv_mul : ∀ (l : Λ) (x : carrier), mul l (inv l x) x = one

namespace ConstDynGroup

variable {Λ : Type w} (H : ConstDynGroup.{u} Λ)

attribute [simp] one_mul mul_one mul_inv inv_mul

/-- View a constant dynamical group as a dynamical group with `φ_H(λ, x) = λ`. -/
def toDynGroup : DynGroup.{u} Λ where
  carrier := H.carrier
  phi l _ := l
  mul := H.mul
  phi_mul _ _ _ := rfl
  mul_assoc := H.mul_assoc
  one := H.one
  one_mul := H.one_mul
  mul_one := H.mul_one
  phi_one _ := rfl
  inv := H.inv
  mul_inv := H.mul_inv
  inv_mul := H.inv_mul

@[simp]
lemma toDynGroup_phi (l : Λ) (x : H.carrier) : H.toDynGroup.phi l x = l := rfl

lemma toDynGroup_isConstant : H.toDynGroup.IsConstant := fun _ _ ↦ rfl

/-- Construct a `ConstDynGroup` from a dynamical group satisfying `IsConstant`. -/
def ofDynGroup (G : DynGroup.{u} Λ) (hG : G.IsConstant) : ConstDynGroup.{u} Λ where
  carrier := G.carrier
  mul := G.mul
  mul_assoc l x y z := by
    have h := G.mul_assoc l x y z
    rwa [hG l x] at h
  one := G.one
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv := G.inv
  mul_inv := G.mul_inv
  inv_mul l x := by
    have h := G.inv_mul l x
    rwa [hG l x] at h

/-- The group structure on `H.carrier` at a fixed parameter `l : Λ` (Remark `r:constsyngp`). -/
@[instance_reducible]
def fiberGroup (l : Λ) : Group H.carrier where
  mul := H.mul l
  mul_assoc x y z := (H.mul_assoc l x y z).symm
  one := H.one
  one_mul := H.one_mul l
  mul_one := H.mul_one l
  inv := H.inv l
  inv_mul_cancel := H.inv_mul l

/-- `H.mul l (H.inv l x) (H.mul l x y) = y`. -/
@[simp]
theorem inv_mul_cancel_left (l : Λ) (x y : H.carrier) :
    H.mul l (H.inv l x) (H.mul l x y) = y := by
  rw [H.mul_assoc, H.inv_mul, H.one_mul]

/-- `H.mul l x (H.mul l (H.inv l x) y) = y`. -/
@[simp]
theorem mul_inv_cancel_left (l : Λ) (x y : H.carrier) :
    H.mul l x (H.mul l (H.inv l x) y) = y := by
  rw [H.mul_assoc, H.mul_inv, H.one_mul]

/-- Left cancellation in a constant dynamical group. -/
theorem left_cancel {l : Λ} {a b c : H.carrier} (h : H.mul l a b = H.mul l a c) : b = c := by
  have h1 := congrArg (H.mul l (H.inv l a)) h
  simpa only [H.inv_mul_cancel_left] using h1

/-- Right cancellation in a constant dynamical group. -/
theorem right_cancel {l : Λ} {a b c : H.carrier} (h : H.mul l b a = H.mul l c a) : b = c := by
  have h1 := congrArg (fun x ↦ H.mul l x (H.inv l a)) h
  simpa only [← H.mul_assoc, H.mul_inv, H.mul_one] using h1

/-- The inverse of the unit in a constant dynamical group is the unit. -/
@[simp]
theorem inv_one (l : Λ) : H.inv l H.one = H.one :=
  H.left_cancel (by rw [H.mul_inv, H.mul_one])

/-- Double inverse in a constant dynamical group. -/
@[simp]
theorem inv_inv (l : Λ) (x : H.carrier) : H.inv l (H.inv l x) = x :=
  H.left_cancel (by rw [H.mul_inv, H.inv_mul])

/-- `H.mul l (H.mul l x y) (H.inv l y) = x`. -/
@[simp]
theorem mul_inv_cancel_right (l : Λ) (x y : H.carrier) :
    H.mul l (H.mul l x y) (H.inv l y) = x := by
  rw [← H.mul_assoc, H.mul_inv, H.mul_one]

/-- `H.mul l (H.mul l x (H.inv l y)) y = x`. -/
@[simp]
theorem inv_mul_cancel_right (l : Λ) (x y : H.carrier) :
    H.mul l (H.mul l x (H.inv l y)) y = x := by
  rw [← H.mul_assoc, H.inv_mul, H.mul_one]

/-- Construct a constant dynamical group from a family of `Group` structures on `H` whose identity
elements all coincide. -/
def ofGroupFamily {H : Type u} (inst : Λ → Group H) (e : H)
    (he : ∀ l : Λ, (inst l).one = e) : ConstDynGroup.{u} Λ where
  carrier := H
  mul l := (inst l).mul
  mul_assoc l x y z := ((inst l).mul_assoc x y z).symm
  one := e
  one_mul l x := by rw [← he l]; exact (inst l).one_mul x
  mul_one l x := by rw [← he l]; exact (inst l).mul_one x
  inv l := (inst l).inv
  mul_inv l x := by rw [← he l]; exact @mul_inv_cancel _ (inst l) x
  inv_mul l x := by rw [← he l]; exact (inst l).inv_mul_cancel x

/-- A constant dynamical group is trivial if the fiber groups `(H, ·_λ)` are mutually isomorphic
for all `λ₁, λ₂ ∈ Λ`. -/
def IsTrivial : Prop :=
  ∀ l₁ l₂ : Λ, Nonempty (@MulEquiv H.carrier H.carrier (H.fiberGroup l₁).toMul
    (H.fiberGroup l₂).toMul)

lemma isTrivial_def :
    H.IsTrivial =
      (∀ l₁ l₂ : Λ, Nonempty (@MulEquiv H.carrier H.carrier (H.fiberGroup l₁).toMul
        (H.fiberGroup l₂).toMul)) := rfl

/-- A constant dynamical group is abelian if all fiber groups `(H, ·_λ)` are commutative. -/
def IsAbelian : Prop :=
  ∀ (l : Λ) (x y : H.carrier), H.mul l x y = H.mul l y x

lemma isAbelian_def :
    H.IsAbelian = (∀ (l : Λ) (x y : H.carrier), H.mul l x y = H.mul l y x) := rfl

end ConstDynGroup

end Papers.arxiv_2509_21708
