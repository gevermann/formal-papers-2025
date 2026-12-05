module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Reizi Higuchi, "The Strict
   2-Category Structure of Distorted Monoidal Categories", arXiv:2511.17544,
   https://arxiv.org/abs/2511.17544. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.CategoryTheory.Monoidal.Discrete
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Distorted Monoidal Categories, Lax Distorted Functors, and Monoidal 2-Cells

This module formalizes Section 2 (`Preliminaries and Notation`) and the bundled `0`-cell carrier
of Section 4 of Joaquim Reizi Higuchi, *The Strict 2-Category Structure of Distorted Monoidal
Categories* (`arXiv:2511.17544`), over standard Lean axioms.

A distorted monoidal category enriches a (not necessarily strict) monoidal category `C` with a
unit distortion endo-natural transformation `Λ : 𝟭 C ⟶ 𝟭 C` and a binary distortion family
`σ_{X,Y} : X ⊗ Y ⟶ Y ⊗ X` satisfying binaturality `(D1)`, unit normalization `(D2)`, the two
typed hexagon identities `(D3)`, and multiplicativity `(D4)` of `Λ` on tensor products, without
requiring invertibility or symmetry of `σ`.

## Main declarations

* `Papers.arxiv_2511_17544.DistortedMonoidalCategory`: typeclass of distorted monoidal
  categories (`(D1)`–`(D4)`), with natural-transformation packagings `distortionLeftNatTrans`,
  `distortionRightNatTrans`, and `curriedDistortionNatTrans`.
* `Papers.arxiv_2511_17544.DistortedMonoidalCategory.distortion_unitDistortion_comm`,
  `Papers.arxiv_2511_17544.DistortedMonoidalCategory.distortion_unitDistortion_tensor_comm`:
  commutation of `Λ` with `σ` derived purely from `(D1)` and combined with `(D4)`.
* `Papers.arxiv_2511_17544.DistortedMonoidalCategory.oriented_yang_baxter`: oriented
  Yang–Baxter equation derived from the typed right hexagon and right naturality without
  invertibility of `σ`.
* `Papers.arxiv_2511_17544.IsLaxDistorted`,
  `Papers.arxiv_2511_17544.LaxDistortedFunctor`: unbundled predicate and bundled `1`-cell
  structure for `σ`-lax monoidal functors satisfying `(SΛ)` and `(Sσ)`, with diamond-free
  projections `ε`, `μ`, and extensionality lemmas `ext` and `ext_of_toFunctor_eq`.
* `Papers.arxiv_2511_17544.LaxDistortedFunctor.Hom`,
  `Papers.arxiv_2511_17544.LaxDistortedFunctor.instCategory`,
  `Papers.arxiv_2511_17544.unitDistortion_naturality_of_isLaxDistorted`: monoidal natural
  transformations (`2`-cells), category structure, bridge to `CategoryTheory.NatTrans.IsMonoidal`,
  and derived `Λ`-compatibility.
* `Papers.arxiv_2511_17544.DistMon`: bundled `0`-cells of `DistMon_σ`, with sanity instance on
  `Discrete PUnit`.

## Source correspondence

`T1.tex`:

* Section 1 (`T1.tex:105-106`) and Section 6 (`T1.tex:1152`):
  `DistortedMonoidalCategory.oriented_yang_baxter`.
* Section 2 (`\label{sec:preliminaries}`, `T1.tex:145-249`):
  * `\label{def:distmoncat}` (`T1.tex:150-179`): `DistortedMonoidalCategory`,
    `DistortedMonoidalCategory.hexagon_left_tensorHom`,
    `DistortedMonoidalCategory.hexagon_right_tensorHom`.
  * `\label{rem:D4-redundancy}` (`T1.tex:185-191`):
    `DistortedMonoidalCategory.distortion_unitDistortion_comm`,
    `DistortedMonoidalCategory.distortion_unitDistortion_tensor_comm`.
  * `\label{def:s-lax-functor}`, `\label{eq:Ssigma}` (`T1.tex:193-204`):
    `IsLaxDistorted`, `LaxDistortedFunctor`.
  * `\label{def:mon-nat}`, `\label{eq:mon-nat-unit}`
    (`T1.tex:224-235`): `LaxDistortedFunctor.Hom`, `LaxDistortedFunctor.instCategory`,
    `unitDistortion_naturality_of_isLaxDistorted`,
    `LaxDistortedFunctor.Hom.unitDistortion_naturality`.
* Section 4 (`\label{sec:main}`, `T1.tex:658-661`): `DistMon`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_17544

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal

universe v v₁ v₂ u u₁ u₂

/-! ### Distorted Monoidal Categories -/

/-- A distorted monoidal category enriches a monoidal category `C` with a unit distortion
`unitDistortion C : 𝟭 C ⟶ 𝟭 C` and a binary distortion `distortion X Y : X ⊗ Y ⟶ Y ⊗ X`
satisfying binaturality `(D1)`, unit normalization `(D2)`, the two typed hexagon axioms `(D3)`,
and multiplicativity `(D4)` of `unitDistortion` on tensor products, without assuming
invertibility or symmetry of `distortion`. -/
@[ext]
class DistortedMonoidalCategory (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] where
  /-- The unit distortion endo-natural transformation `Λ : 𝟭 C ⟶ 𝟭 C`. -/
  unitDistortion (C) : 𝟭 C ⟶ 𝟭 C
  /-- The binary distortion morphism `σ_{X,Y} : X ⊗ Y ⟶ Y ⊗ X`. -/
  distortion (X Y : C) : X ⊗ Y ⟶ Y ⊗ X
  /-- `(D1)` Binaturality of the binary distortion `σ`. -/
  distortion_naturality : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (f ⊗ₘ g) ≫ distortion X' Y' = distortion X Y ≫ (g ⊗ₘ f) := by cat_disch
  /-- `(D2)` Right unit normalization `σ_{X, 𝟙_ C} = ρ_X ≫ λ_X⁻¹`. -/
  distortion_tensorUnit_right :
      ∀ X : C, distortion X (𝟙_ C) = (ρ_ X).hom ≫ (λ_ X).inv := by cat_disch
  /-- `(D2)` Left unit normalization `σ_{𝟙_ C, X} = λ_X ≫ ρ_X⁻¹`. -/
  distortion_tensorUnit_left :
      ∀ X : C, distortion (𝟙_ C) X = (λ_ X).hom ≫ (ρ_ X).inv := by cat_disch
  /-- `(D2)` Unit normalization `Λ_{𝟙_ C} = 𝟙 (𝟙_ C)` of the unit distortion. -/
  unitDistortion_tensorUnit : unitDistortion.app (𝟙_ C) = 𝟙 (𝟙_ C) := by cat_disch
  /-- `(D3)` First typed hexagon identity for `σ_{X ⊗ Y, Z}`. -/
  hexagon_left : ∀ X Y Z : C, distortion (X ⊗ Y) Z =
      (α_ X Y Z).hom ≫ (X ◁ distortion Y Z) ≫ (α_ X Z Y).inv ≫
        (distortion X Z ▷ Y) ≫ (α_ Z X Y).hom := by cat_disch
  /-- `(D3)` Second typed hexagon identity for `σ_{X, Y ⊗ Z}`. -/
  hexagon_right : ∀ X Y Z : C, distortion X (Y ⊗ Z) =
      (α_ X Y Z).inv ≫ (distortion X Y ▷ Z) ≫ (α_ Y X Z).hom ≫
        (Y ◁ distortion X Z) ≫ (α_ Y Z X).inv := by cat_disch
  /-- `(D4)` Monoidality `Λ_{X ⊗ Y} = Λ_X ⊗ₘ Λ_Y` of the unit distortion. -/
  unitDistortion_tensor : ∀ X Y : C,
      unitDistortion.app (X ⊗ Y) = unitDistortion.app X ⊗ₘ unitDistortion.app Y := by cat_disch

attribute [reassoc] DistortedMonoidalCategory.distortion_naturality
  DistortedMonoidalCategory.distortion_tensorUnit_right
  DistortedMonoidalCategory.distortion_tensorUnit_left
  DistortedMonoidalCategory.unitDistortion_tensor
  DistortedMonoidalCategory.hexagon_left
  DistortedMonoidalCategory.hexagon_right
attribute [scoped simp] DistortedMonoidalCategory.distortion_naturality
  DistortedMonoidalCategory.distortion_naturality_assoc
  DistortedMonoidalCategory.distortion_tensorUnit_right
  DistortedMonoidalCategory.distortion_tensorUnit_right_assoc
  DistortedMonoidalCategory.distortion_tensorUnit_left
  DistortedMonoidalCategory.distortion_tensorUnit_left_assoc
  DistortedMonoidalCategory.unitDistortion_tensor
  DistortedMonoidalCategory.unitDistortion_tensor_assoc
  DistortedMonoidalCategory.unitDistortion_tensorUnit

namespace DistortedMonoidalCategory

-- `(D2)` Unit normalization, `Λ_{𝟙_ C} = 𝟙 (𝟙_ C)`, and `(D1)/(D2)` unit/associator APIs.
section BasicAPI

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [DistortedMonoidalCategory.{v} C]

omit [DistortedMonoidalCategory.{v} C] in
/-- Componentwise extensionality for `DistortedMonoidalCategory` structures on `C`. -/
theorem ext' {d₁ d₂ : DistortedMonoidalCategory.{v} C}
    (hΛ : ∀ X : C, d₁.unitDistortion.app X = d₂.unitDistortion.app X)
    (hσ : ∀ X Y : C, @distortion C _ _ d₁ X Y = @distortion C _ _ d₂ X Y) : d₁ = d₂ := by
  ext X Y
  · exact hΛ X
  · exact hσ X Y

/-- Left-whiskered naturality of `distortion` (`(D1)` with `g = 𝟙 Y`). -/
@[reassoc (attr := simp)]
theorem distortion_naturality_left {X X' : C} (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ distortion X' Y = distortion X Y ≫ Y ◁ f := by
  simpa only [tensorHom_id, id_tensorHom] using distortion_naturality f (𝟙 Y)

/-- Right-whiskered naturality of `distortion` (`(D1)` with `f = 𝟙 X`). -/
@[reassoc (attr := simp)]
theorem distortion_naturality_right (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    X ◁ g ≫ distortion X Y' = distortion X Y ≫ g ▷ X := by
  simpa only [id_tensorHom, tensorHom_id] using distortion_naturality (𝟙 X) g

/-- Naturality of the unit distortion `Λ : 𝟭 C ⟶ 𝟭 C` on any morphism `f : X ⟶ Y`. -/
@[reassoc]
theorem unitDistortion_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (unitDistortion C).app Y = (unitDistortion C).app X ≫ f :=
  (unitDistortion C).naturality f

/-- Postcomposing `distortion X (𝟙_ C)` with `(λ_ X).hom` yields `(ρ_ X).hom`. -/
@[reassoc]
theorem distortion_comp_leftUnitor_hom (X : C) :
    distortion X (𝟙_ C) ≫ (λ_ X).hom = (ρ_ X).hom := by simp

/-- Postcomposing `distortion (𝟙_ C) X` with `(ρ_ X).hom` yields `(λ_ X).hom`. -/
@[reassoc]
theorem distortion_comp_rightUnitor_hom (X : C) :
    distortion (𝟙_ C) X ≫ (ρ_ X).hom = (λ_ X).hom := by simp

/-- Precomposing `distortion X (𝟙_ C)` with `(ρ_ X).inv` yields `(λ_ X).inv`. -/
@[reassoc]
theorem rightUnitor_inv_comp_distortion (X : C) :
    (ρ_ X).inv ≫ distortion X (𝟙_ C) = (λ_ X).inv := by simp

/-- Precomposing `distortion (𝟙_ C) X` with `(λ_ X).inv` yields `(ρ_ X).inv`. -/
@[reassoc]
theorem leftUnitor_inv_comp_distortion (X : C) :
    (λ_ X).inv ≫ distortion (𝟙_ C) X = (ρ_ X).inv := by simp

/-- First typed hexagon `(D3)` written explicitly with `⊗ₘ` and identity morphisms. -/
@[reassoc]
theorem hexagon_left_tensorHom (X Y Z : C) :
    distortion (X ⊗ Y) Z =
      (α_ X Y Z).hom ≫ (𝟙 X ⊗ₘ distortion Y Z) ≫ (α_ X Z Y).inv ≫
        (distortion X Z ⊗ₘ 𝟙 Y) ≫ (α_ Z X Y).hom := by
  simpa only [id_tensorHom, tensorHom_id] using hexagon_left X Y Z

/-- Second typed hexagon `(D3)` written explicitly with `⊗ₘ` and identity morphisms. -/
@[reassoc]
theorem hexagon_right_tensorHom (X Y Z : C) :
    distortion X (Y ⊗ Z) =
      (α_ X Y Z).inv ≫ (distortion X Y ⊗ₘ 𝟙 Z) ≫ (α_ Y X Z).hom ≫
        (𝟙 Y ⊗ₘ distortion X Z) ≫ (α_ Y Z X).inv := by
  simpa only [tensorHom_id, id_tensorHom] using hexagon_right X Y Z

/-- Associator-cleared form of the first typed hexagon `(D3)`. -/
@[reassoc]
theorem associator_inv_distortion_left (X Y Z : C) :
    (α_ X Y Z).inv ≫ distortion (X ⊗ Y) Z ≫ (α_ Z X Y).inv =
      (X ◁ distortion Y Z) ≫ (α_ X Z Y).inv ≫ (distortion X Z ▷ Y) := by
  rw [hexagon_left]
  simp only [assoc, Iso.hom_inv_id, comp_id, Iso.inv_hom_id_assoc]

/-- Associator-cleared form of the second typed hexagon `(D3)`. -/
@[reassoc]
theorem associator_hom_distortion_right (X Y Z : C) :
    (α_ X Y Z).hom ≫ distortion X (Y ⊗ Z) ≫ (α_ Y Z X).hom =
      (distortion X Y ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ distortion X Z) := by
  rw [hexagon_right]
  simp only [assoc, Iso.inv_hom_id, comp_id, Iso.hom_inv_id_assoc]

/-- Binary distortion `distortion X _` packaged as `tensorLeft X ⟶ tensorRight X`. -/
def distortionLeftNatTrans (X : C) : tensorLeft X ⟶ tensorRight X where
  app Y := distortion X Y
  naturality _ _ g := distortion_naturality_right X g

@[simp]
theorem distortionLeftNatTrans_app (X Y : C) :
    (distortionLeftNatTrans X).app Y = distortion X Y := by
  have h : (distortionLeftNatTrans X).app Y = distortion X Y := by
    change distortion X Y = distortion X Y; rfl
  exact h

/-- Binary distortion `distortion _ Y` packaged as `tensorRight Y ⟶ tensorLeft Y`. -/
def distortionRightNatTrans (Y : C) : tensorRight Y ⟶ tensorLeft Y where
  app X := distortion X Y
  naturality _ _ f := distortion_naturality_left f Y

@[simp]
theorem distortionRightNatTrans_app (Y X : C) :
    (distortionRightNatTrans Y).app X = distortion X Y := by
  have h : (distortionRightNatTrans Y).app X = distortion X Y := by
    change distortion X Y = distortion X Y; rfl
  exact h

variable (C) in
/-- Binary distortion packaged as `curriedTensor C ⟶ (curriedTensor C).flip`. -/
def curriedDistortionNatTrans : curriedTensor C ⟶ (curriedTensor C).flip where
  app X := distortionLeftNatTrans X
  naturality _ _ f := by ext Y; exact distortion_naturality_left f Y

@[simp]
theorem curriedDistortionNatTrans_app (X : C) :
    (curriedDistortionNatTrans C).app X = distortionLeftNatTrans X := by
  have h : (curriedDistortionNatTrans C).app X = distortionLeftNatTrans X := by
    change distortionLeftNatTrans X = distortionLeftNatTrans X; rfl
  exact h

theorem curriedDistortionNatTrans_app_app (X Y : C) :
    ((curriedDistortionNatTrans C).app X).app Y = distortion X Y := by
  rw [curriedDistortionNatTrans_app, distortionLeftNatTrans_app]

/-- Commutation of `unitDistortion` tensor products with `distortion`, proved purely from
binaturality `(D1)` without invoking `(D4)` (`Remark 2.3`). -/
@[reassoc]
theorem distortion_unitDistortion_comm (X Y : C) :
    distortion X Y ≫ ((unitDistortion C).app Y ⊗ₘ (unitDistortion C).app X) =
      ((unitDistortion C).app X ⊗ₘ (unitDistortion C).app Y) ≫ distortion X Y :=
  (distortion_naturality ((unitDistortion C).app X) ((unitDistortion C).app Y)).symm

/-- Commutation of `(unitDistortion C).app` on tensor products with `distortion`. -/
@[reassoc]
theorem distortion_unitDistortion_tensor_comm (X Y : C) :
    distortion X Y ≫ (unitDistortion C).app (Y ⊗ X) =
      (unitDistortion C).app (X ⊗ Y) ≫ distortion X Y := by
  rw [unitDistortion_tensor, unitDistortion_tensor, distortion_unitDistortion_comm]

/-- Oriented Yang–Baxter equation in any distorted monoidal category, proved from `hexagon_right`
and `distortion_naturality_right` without any invertibility hypothesis on `distortion`. -/
@[reassoc]
theorem oriented_yang_baxter (X Y Z : C) :
    (α_ X Y Z).inv ≫ (distortion X Y ▷ Z) ≫ (α_ Y X Z).hom ≫
        (Y ◁ distortion X Z) ≫ (α_ Y Z X).inv ≫ (distortion Y Z ▷ X) ≫ (α_ Z Y X).hom =
      (X ◁ distortion Y Z) ≫ (α_ X Z Y).inv ≫ (distortion X Z ▷ Y) ≫
        (α_ Z X Y).hom ≫ (Z ◁ distortion X Y) := by
  rw [← hexagon_right_assoc X Y Z, ← cancel_mono (α_ Z Y X).inv]
  simp only [assoc, Iso.hom_inv_id, comp_id]
  rw [← distortion_naturality_right, hexagon_right]

end BasicAPI

end DistortedMonoidalCategory

open DistortedMonoidalCategory

/-! ### `σ`-Lax Monoidal Functors (`1`-Cells) -/

/-- A lax monoidal functor `F : C ⥤ D` between distorted monoidal categories is `σ`-lax
distorted if it strictly preserves unit distortions `(SΛ)` and intertwines binary distortions
via its tensorator `(Sσ)`. -/
class IsLaxDistorted {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    [DistortedMonoidalCategory.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [MonoidalCategory.{v₂} D] [DistortedMonoidalCategory.{v₂} D]
    (F : C ⥤ D) [F.LaxMonoidal] : Prop where
  /-- `(SΛ)` Strict preservation of unit distortions: `F(Λ_Z) = Λ'_{F(Z)}`. -/
  map_unitDistortion :
    ∀ Z : C, F.map ((unitDistortion C).app Z) = (unitDistortion D).app (F.obj Z) := by cat_disch
  /-- `(Sσ)` Compatibility of `μ F` with the binary distortions. -/
  map_distortion : ∀ X Y : C,
      μ F X Y ≫ F.map (distortion X Y) = distortion (F.obj X) (F.obj Y) ≫ μ F Y X := by cat_disch

attribute [reassoc] IsLaxDistorted.map_unitDistortion IsLaxDistorted.map_distortion
attribute [scoped simp] IsLaxDistorted.map_unitDistortion IsLaxDistorted.map_unitDistortion_assoc

/-- Characterization of `IsLaxDistorted F` by `(SΛ)` and `(Sσ)`. -/
@[simp]
theorem isLaxDistorted_iff {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    [DistortedMonoidalCategory.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [MonoidalCategory.{v₂} D] [DistortedMonoidalCategory.{v₂} D] (F : C ⥤ D) [F.LaxMonoidal] :
    IsLaxDistorted F ↔
      (∀ Z : C, F.map ((unitDistortion C).app Z) = (unitDistortion D).app (F.obj Z)) ∧
        ∀ X Y : C,
          μ F X Y ≫ F.map (distortion X Y) = distortion (F.obj X) (F.obj Y) ≫ μ F Y X :=
  ⟨fun h ↦ ⟨h.map_unitDistortion, h.map_distortion⟩, fun ⟨hΛ, hσ⟩ ↦ ⟨hΛ, hσ⟩⟩

/-- Bundled `σ`-lax monoidal functors (`1`-cells between distorted monoidal categories). -/
structure LaxDistortedFunctor (C : Type u₁) [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    [DistortedMonoidalCategory.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    [MonoidalCategory.{v₂} D] [DistortedMonoidalCategory.{v₂} D] extends
    LaxMonoidalFunctor C D where
  /-- Compatibility of the underlying lax monoidal functor with unit and binary distortions. -/
  isLaxDistorted : @IsLaxDistorted C _ _ _ D _ _ _ toFunctor laxMonoidal := by infer_instance

attribute [scoped instance] LaxDistortedFunctor.isLaxDistorted

namespace LaxDistortedFunctor

section Projections

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  [DistortedMonoidalCategory.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory.{v₂} D] [DistortedMonoidalCategory.{v₂} D]

/-- Unit laxator `ε : 𝟙_ D ⟶ F.obj (𝟙_ C)` projected directly from `F.laxMonoidal`. -/
abbrev ε (F : LaxDistortedFunctor C D) : 𝟙_ D ⟶ F.obj (𝟙_ C) :=
  @Functor.LaxMonoidal.ε _ _ _ _ _ _ F.toFunctor F.laxMonoidal

/-- Binary tensorator `μ X Y : F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y)` projected directly from
`F.laxMonoidal`. -/
abbrev μ (F : LaxDistortedFunctor C D) (X Y : C) : F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y) :=
  @Functor.LaxMonoidal.μ _ _ _ _ _ _ F.toFunctor F.laxMonoidal X Y

/-- Left-whiskered naturality of `F.μ` projected directly from `F.laxMonoidal`. -/
@[reassoc]
theorem μ_natural_left (F : LaxDistortedFunctor C D) {X Y : C} (f : X ⟶ Y) (Z : C) :
    F.map f ▷ F.obj Z ≫ F.μ Y Z = F.μ X Z ≫ F.map (f ▷ Z) :=
  @Functor.LaxMonoidal.μ_natural_left _ _ _ _ _ _ F.toFunctor F.laxMonoidal _ _ f Z

/-- Right-whiskered naturality of `F.μ` projected directly from `F.laxMonoidal`. -/
@[reassoc]
theorem μ_natural_right (F : LaxDistortedFunctor C D) (X : C) {Y Z : C} (g : Y ⟶ Z) :
    F.obj X ◁ F.map g ≫ F.μ X Z = F.μ X Y ≫ F.map (X ◁ g) :=
  @Functor.LaxMonoidal.μ_natural_right _ _ _ _ _ _ F.toFunctor F.laxMonoidal _ _ X g

/-- Binaturality of `F.μ` projected directly from `F.laxMonoidal`. -/
@[reassoc]
theorem μ_natural (F : LaxDistortedFunctor C D) {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ F.μ Y Y' = F.μ X X' ≫ F.map (f ⊗ₘ g) :=
  @Functor.LaxMonoidal.μ_natural _ _ _ _ _ _ F.toFunctor F.laxMonoidal _ _ _ _ f g

/-- Lax associativity of `F.μ` projected directly from `F.laxMonoidal`. -/
@[reassoc]
theorem associativity (F : LaxDistortedFunctor C D) (X Y Z : C) :
    F.μ X Y ▷ F.obj Z ≫ F.μ (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ F.μ Y Z ≫ F.μ X (Y ⊗ Z) :=
  @Functor.LaxMonoidal.associativity _ _ _ _ _ _ F.toFunctor F.laxMonoidal X Y Z

/-- Inverse-associator form of lax associativity for `F.μ`. -/
@[reassoc]
theorem associativity_inv (F : LaxDistortedFunctor C D) (X Y Z : C) :
    F.obj X ◁ F.μ Y Z ≫ F.μ X (Y ⊗ Z) ≫ F.map (α_ X Y Z).inv =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫ F.μ X Y ▷ F.obj Z ≫ F.μ (X ⊗ Y) Z :=
  @Functor.LaxMonoidal.associativity_inv _ _ _ _ _ _ F.toFunctor F.laxMonoidal X Y Z

/-- Lax left unitality of `F` projected directly from `F.laxMonoidal`. -/
@[reassoc]
theorem left_unitality (F : LaxDistortedFunctor C D) (X : C) :
    (λ_ (F.obj X)).hom = F.ε ▷ F.obj X ≫ F.μ (𝟙_ C) X ≫ F.map (λ_ X).hom :=
  @Functor.LaxMonoidal.left_unitality _ _ _ _ _ _ F.toFunctor F.laxMonoidal X

/-- Lax right unitality of `F` projected directly from `F.laxMonoidal`. -/
@[reassoc]
theorem right_unitality (F : LaxDistortedFunctor C D) (X : C) :
    (ρ_ (F.obj X)).hom = F.obj X ◁ F.ε ≫ F.μ X (𝟙_ C) ≫ F.map (ρ_ X).hom :=
  @Functor.LaxMonoidal.right_unitality _ _ _ _ _ _ F.toFunctor F.laxMonoidal X

/-- Strict unit-distortion compatibility `(SΛ)` projected directly from `F.isLaxDistorted`. -/
@[reassoc]
theorem map_unitDistortion (F : LaxDistortedFunctor C D) (Z : C) :
    F.map ((unitDistortion C).app Z) = (unitDistortion D).app (F.obj Z) :=
  @IsLaxDistorted.map_unitDistortion _ _ _ _ _ _ _ _ F.toFunctor F.laxMonoidal F.isLaxDistorted Z

/-- Binary-distortion compatibility `(Sσ)` projected directly from `F.isLaxDistorted`. -/
@[reassoc]
theorem map_distortion (F : LaxDistortedFunctor C D) (X Y : C) :
    F.μ X Y ≫ F.map (distortion X Y) = distortion (F.obj X) (F.obj Y) ≫ F.μ Y X :=
  @IsLaxDistorted.map_distortion _ _ _ _ _ _ _ _ F.toFunctor F.laxMonoidal F.isLaxDistorted X Y

/-- Bundle an unbundled `σ`-lax monoidal functor `F : C ⥤ D` into `LaxDistortedFunctor C D`. -/
@[expose]
def of (F : C ⥤ D) [F.LaxMonoidal] [IsLaxDistorted F] : LaxDistortedFunctor C D where
  toFunctor := F

@[simp]
theorem of_toLaxMonoidalFunctor (F : C ⥤ D) [F.LaxMonoidal] [IsLaxDistorted F] :
    (of F).toLaxMonoidalFunctor = LaxMonoidalFunctor.of F := rfl

theorem of_toFunctor (F : C ⥤ D) [F.LaxMonoidal] [IsLaxDistorted F] : (of F).toFunctor = F := rfl

theorem of_obj (F : C ⥤ D) [F.LaxMonoidal] [IsLaxDistorted F] (X : C) :
    (of F).obj X = F.obj X := rfl

theorem of_map (F : C ⥤ D) [F.LaxMonoidal] [IsLaxDistorted F] {X Y : C} (f : X ⟶ Y) :
    (of F).map f = F.map f := rfl

@[simp]
theorem of_ε (F : C ⥤ D) [F.LaxMonoidal] [IsLaxDistorted F] :
    (of F).ε = Functor.LaxMonoidal.ε F := rfl

@[simp]
theorem of_μ (F : C ⥤ D) [F.LaxMonoidal] [IsLaxDistorted F] (X Y : C) :
    (of F).μ X Y = Functor.LaxMonoidal.μ F X Y := rfl

/-- Forgetful projection `toLaxMonoidalFunctor` is injective since `IsLaxDistorted` is `Prop`. -/
theorem toLaxMonoidalFunctor_injective :
    Function.Injective (LaxDistortedFunctor.toLaxMonoidalFunctor (C := C) (D := D)) := by
  rintro ⟨F, _⟩ ⟨G, _⟩ h; subst h; rfl

@[simp]
theorem toLaxMonoidalFunctor_inj {F G : LaxDistortedFunctor C D} :
    F.toLaxMonoidalFunctor = G.toLaxMonoidalFunctor ↔ F = G :=
  ⟨fun h ↦ toLaxMonoidalFunctor_injective h, congrArg _⟩

/-- Extensionality for bundled `σ`-lax monoidal functors via `eqToHom` transport along
`hF : F.toFunctor = G.toFunctor`. -/
theorem ext {F G : LaxDistortedFunctor C D} (hF : F.toFunctor = G.toFunctor)
    (hε : F.ε ≫ eqToHom (congrArg (fun H : C ⥤ D ↦ H.obj (𝟙_ C)) hF) = G.ε)
    (hμ : ∀ X Y : C,
      F.μ X Y ≫ eqToHom (congrArg (fun H : C ⥤ D ↦ H.obj (X ⊗ Y)) hF) =
        (eqToHom (congrArg (fun H : C ⥤ D ↦ H.obj X) hF) ⊗ₘ
          eqToHom (congrArg (fun H : C ⥤ D ↦ H.obj Y) hF)) ≫ G.μ X Y) : F = G := by
  rcases F with ⟨⟨F₀, F_lax⟩, _⟩; rcases G with ⟨⟨G₀, G_lax⟩, _⟩
  change F₀ = G₀ at hF; subst hF
  congr 2; ext X Y
  · simpa using hε
  · simpa using hμ X Y

/-- Extensionality for bundled `σ`-lax monoidal functors when `hF : F.toFunctor = G.toFunctor`,
phrased via `HEq` on `ε` and `μ` so definitionally equal object maps avoid `eqToHom`. -/
theorem ext_of_toFunctor_eq {F G : LaxDistortedFunctor C D} (hF : F.toFunctor = G.toFunctor)
    (hε : HEq F.ε G.ε) (hμ : ∀ X Y : C, HEq (F.μ X Y) (G.μ X Y)) : F = G := by
  rcases F with ⟨⟨F₀, F_lax⟩, _⟩; rcases G with ⟨⟨G₀, G_lax⟩, _⟩
  change F₀ = G₀ at hF; subst hF
  congr 2; ext X Y
  · exact eq_of_heq hε
  · exact eq_of_heq (hμ X Y)

end Projections

/-! ### Monoidal Natural Transformations (`2`-Cells) -/

section MonoidalNatTrans

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  [DistortedMonoidalCategory.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory.{v₂} D] [DistortedMonoidalCategory.{v₂} D]

/-- A monoidal natural transformation `θ : F ⟹ G` between bundled `σ`-lax monoidal functors,
storing its unit and tensor coherence laws directly against `F.ε`, `G.ε`, `F.μ`, and `G.μ`. -/
@[ext]
structure Hom (F G : LaxDistortedFunctor C D) where
  /-- The underlying natural transformation `F.toFunctor ⟶ G.toFunctor`. -/
  hom : F.toFunctor ⟶ G.toFunctor
  /-- Compatibility with unit laxators: `F.ε ≫ θ_{𝟙_ C} = G.ε`. -/
  unit : F.ε ≫ hom.app (𝟙_ C) = G.ε := by cat_disch
  /-- Compatibility with binary tensorators: `F.μ X Y ≫ θ_{X ⊗ Y} = (θ_X ⊗ₘ θ_Y) ≫ G.μ X Y`. -/
  tensor : ∀ X Y : C,
      F.μ X Y ≫ hom.app (X ⊗ Y) = (hom.app X ⊗ₘ hom.app Y) ≫ G.μ X Y := by cat_disch

attribute [reassoc] Hom.unit Hom.tensor

/-- Equivalence between `NatTrans.IsMonoidal` (for `F.laxMonoidal` and `G.laxMonoidal`) and the
explicit unit and tensor coherence equations for `f`. -/
theorem hom_isMonoidal_iff {F G : LaxDistortedFunctor C D} (f : F.toFunctor ⟶ G.toFunctor) :
    @NatTrans.IsMonoidal _ _ _ _ _ _ F.toFunctor G.toFunctor f F.laxMonoidal G.laxMonoidal ↔
      (F.ε ≫ f.app (𝟙_ C) = G.ε) ∧
        ∀ X Y : C, F.μ X Y ≫ f.app (X ⊗ Y) = (f.app X ⊗ₘ f.app Y) ≫ G.μ X Y :=
  ⟨fun h ↦ ⟨h.unit, h.tensor⟩, fun ⟨hu, ht⟩ ↦ ⟨hu, ht⟩⟩

/-- Every `θ : Hom F G` satisfies `NatTrans.IsMonoidal` for `F.laxMonoidal` and
`G.laxMonoidal`. -/
theorem Hom.isMonoidal {F G : LaxDistortedFunctor C D} (θ : Hom F G) :
    @NatTrans.IsMonoidal _ _ _ _ _ _ F.toFunctor G.toFunctor θ.hom F.laxMonoidal G.laxMonoidal :=
  ⟨θ.unit, θ.tensor⟩

/-- Category structure on `LaxDistortedFunctor C D` under vertical composition. -/
instance instCategory : Category (LaxDistortedFunctor C D) where
  Hom := Hom
  id F := { hom := 𝟙 F.toFunctor, unit := by simp, tensor := fun _ _ ↦ by simp }
  comp θ φ :=
    { hom := θ.hom ≫ φ.hom
      unit := by rw [NatTrans.comp_app, Hom.unit_assoc, Hom.unit]
      tensor := fun X Y ↦ by
        simp only [NatTrans.comp_app, Hom.tensor_assoc, Hom.tensor,
          tensorHom_comp_tensorHom_assoc] }
  id_comp θ := by ext1; exact id_comp θ.hom
  comp_id θ := by ext1; exact comp_id θ.hom
  assoc θ φ ψ := by ext1; exact assoc θ.hom φ.hom ψ.hom

@[ext]
theorem hom_ext {F G : LaxDistortedFunctor C D} {θ φ : F ⟶ G} (h : θ.hom = φ.hom) : θ = φ :=
  Hom.ext h

/-- Componentwise extensionality for morphisms in `LaxDistortedFunctor C D`. -/
theorem hom_ext_app {F G : LaxDistortedFunctor C D} {θ φ : F ⟶ G}
    (h : ∀ X : C, θ.hom.app X = φ.hom.app X) : θ = φ := by
  ext1; ext X; exact h X

@[simp]
theorem id_hom (F : LaxDistortedFunctor C D) : Hom.hom (𝟙 F) = 𝟙 F.toFunctor := by
  have h : Hom.hom (𝟙 F) = 𝟙 F.toFunctor := by
    change 𝟙 F.toFunctor = 𝟙 F.toFunctor; rfl
  exact h

theorem id_hom_app (F : LaxDistortedFunctor C D) (X : C) :
    (𝟙 F : F ⟶ F).hom.app X = 𝟙 (F.obj X) := by
  rw [id_hom, NatTrans.id_app]

@[simp, reassoc]
theorem comp_hom {F G H : LaxDistortedFunctor C D} (θ : F ⟶ G) (φ : G ⟶ H) :
    (θ ≫ φ).hom = θ.hom ≫ φ.hom := by
  have h : (θ ≫ φ).hom = θ.hom ≫ φ.hom := by
    change θ.hom ≫ φ.hom = θ.hom ≫ φ.hom; rfl
  exact h

@[reassoc]
theorem comp_hom_app {F G H : LaxDistortedFunctor C D} (θ : F ⟶ G) (φ : G ⟶ H) (X : C) :
    (θ ≫ φ).hom.app X = θ.hom.app X ≫ φ.hom.app X := by
  rw [comp_hom, NatTrans.comp_app]

@[simp]
theorem eqToHom_hom {F G : LaxDistortedFunctor C D} (h : F = G) :
    (eqToHom h).hom = eqToHom (congrArg (fun H : LaxDistortedFunctor C D ↦ H.toFunctor) h) := by
  subst h; simp

theorem eqToHom_hom_app {F G : LaxDistortedFunctor C D} (h : F = G) (X : C) :
    (eqToHom h).hom.app X = eqToHom (congrArg (fun H : LaxDistortedFunctor C D ↦ H.obj X) h) := by
  subst h; simp

/-- Construct a morphism `F ⟶ G` in `LaxDistortedFunctor C D` from a monoidal natural
transformation between the underlying functors. -/
@[expose]
def homMk {F G : LaxDistortedFunctor C D} (f : F.toFunctor ⟶ G.toFunctor)
    [h : @NatTrans.IsMonoidal _ _ _ _ _ _ F.toFunctor G.toFunctor f F.laxMonoidal G.laxMonoidal] :
    F ⟶ G := ⟨f, h.unit, h.tensor⟩

@[simp]
theorem homMk_hom {F G : LaxDistortedFunctor C D} (f : F.toFunctor ⟶ G.toFunctor)
    [h : @NatTrans.IsMonoidal _ _ _ _ _ _ F.toFunctor G.toFunctor f F.laxMonoidal G.laxMonoidal] :
    (homMk f).hom = f := rfl

/-- Forgetful functor from `LaxDistortedFunctor C D` to `LaxMonoidalFunctor C D`. -/
@[expose]
def forget : LaxDistortedFunctor C D ⥤ LaxMonoidalFunctor C D where
  obj F := F.toLaxMonoidalFunctor
  map θ := ⟨θ.hom, θ.isMonoidal⟩

@[simp]
theorem forget_obj (F : LaxDistortedFunctor C D) :
    (forget (C := C) (D := D)).obj F = F.toLaxMonoidalFunctor := rfl

@[simp]
theorem forget_map_hom {F G : LaxDistortedFunctor C D} (θ : F ⟶ G) :
    ((forget (C := C) (D := D)).map θ).hom = θ.hom := rfl

/-- Derived `Λ`-compatibility of any morphism `θ : F ⟶ G` in `LaxDistortedFunctor C D` via
`(SΛ)` for `F` and `G` and naturality of `unitDistortion D`. -/
@[reassoc]
theorem Hom.unitDistortion_naturality {F G : LaxDistortedFunctor C D} (θ : F ⟶ G) (Z : C) :
    F.map ((unitDistortion C).app Z) ≫ θ.hom.app Z =
      θ.hom.app Z ≫ G.map ((unitDistortion C).app Z) := by
  rw [F.map_unitDistortion, G.map_unitDistortion,
    (DistortedMonoidalCategory.unitDistortion_naturality (θ.hom.app Z)).symm]

end MonoidalNatTrans

end LaxDistortedFunctor

attribute [scoped simp] LaxDistortedFunctor.Hom.unit LaxDistortedFunctor.Hom.tensor

/-- Derived `Λ`-compatibility of a natural transformation `θ : F ⟶ G` between `σ`-lax
distorted functors (`Definition 2.6`), deduced from `(SΛ)` for `F` and `G` and naturality of
`unitDistortion D`. -/
@[reassoc]
theorem unitDistortion_naturality_of_isLaxDistorted {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory.{v₁} C] [DistortedMonoidalCategory.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] [MonoidalCategory.{v₂} D] [DistortedMonoidalCategory.{v₂} D]
    {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] [IsLaxDistorted F] [IsLaxDistorted G]
    (θ : F ⟶ G) (Z : C) :
    F.map ((unitDistortion C).app Z) ≫ θ.app Z = θ.app Z ≫ G.map ((unitDistortion C).app Z) := by
  rw [IsLaxDistorted.map_unitDistortion, IsLaxDistorted.map_unitDistortion,
    (DistortedMonoidalCategory.unitDistortion_naturality (θ.app Z)).symm]

/-! ### Bundled `0`-Cells `DistMon` and Sanity Witness -/

/-- Bundled distorted monoidal categories (`0`-cells of the strict `2`-category `DistMon_σ`). -/
structure DistMon : Type (max (v + 1) (u + 1)) where
  /-- The underlying object type of the distorted monoidal category. -/
  carrier : Type u
  /-- The category structure on `carrier`. -/
  [str : Category.{v} carrier]
  /-- The monoidal category structure on `carrier`. -/
  [monoidal : MonoidalCategory.{v} carrier]
  /-- The distorted monoidal category structure on `carrier`. -/
  [distorted : DistortedMonoidalCategory.{v} carrier]

attribute [scoped instance] DistMon.str DistMon.monoidal DistMon.distorted

namespace DistMon

instance instCoeSort : CoeSort DistMon.{v, u} (Type u) := ⟨DistMon.carrier⟩

/-- Bundle a distorted monoidal category `C` into an object of `DistMon.{v, u}`. -/
@[expose]
def of (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [DistortedMonoidalCategory.{v} C] : DistMon.{v, u} := ⟨C⟩

@[simp]
theorem coe_of (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [DistortedMonoidalCategory.{v} C] : (of C : Type u) = C := rfl

@[simp]
theorem carrier_of (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [DistortedMonoidalCategory.{v} C] : (of C).carrier = C := rfl

end DistMon

/-- Trivial sanity instance equipping the one-object discrete monoidal category
`Discrete PUnit` with a distorted monoidal structure. -/
instance instDistortedMonoidalCategoryDiscretePUnit :
    DistortedMonoidalCategory (Discrete PUnit.{u + 1}) where
  unitDistortion := 𝟙 (𝟭 (Discrete PUnit.{u + 1}))
  distortion _ _ := 𝟙 _
  distortion_naturality _ _ := Subsingleton.elim _ _
  distortion_tensorUnit_right _ := Subsingleton.elim _ _
  distortion_tensorUnit_left _ := Subsingleton.elim _ _
  unitDistortion_tensorUnit := Subsingleton.elim _ _
  hexagon_left _ _ _ := Subsingleton.elim _ _
  hexagon_right _ _ _ := Subsingleton.elim _ _
  unitDistortion_tensor _ _ := Subsingleton.elim _ _

instance instInhabitedDistMon : Inhabited DistMon.{u, u} :=
  ⟨DistMon.of (Discrete PUnit.{u + 1})⟩

end Papers.arxiv_2511_17544
