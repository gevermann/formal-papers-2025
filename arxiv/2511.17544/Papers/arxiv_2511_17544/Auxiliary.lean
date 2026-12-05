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

public import Papers.arxiv_2511_17544.Defs

/-!
# Auxiliary Lemmas for Composition, Identity Cells, and Monoidal 2-Cells

This module formalizes Section 3 (`Auxiliary Lemmas`) of Joaquim Reizi Higuchi, *The Strict
2-Category Structure of Distorted Monoidal Categories* (`arXiv:2511.17544`), over standard Lean
axioms, building on `Papers.arxiv_2511_17544.Defs` and Mathlib's `Functor.LaxMonoidal.{id,comp}`
and `NatTrans.IsMonoidal.{id,comp,hcomp}`.

Note on composition order: the paper writes `G ∘ F` and `φ * θ` in function-application order,
whereas Lean's `CategoryTheory` writes `F ⋙ G` (`F.comp G`) and `θ ◫ φ` (`Hom.hcomp θ φ`) in
diagrammatic order. Every statement below translates the paper's equations faithfully into
diagrammatic order.

## Main declarations

* `Papers.arxiv_2511_17544.isLaxDistorted_comp`,
  `Papers.arxiv_2511_17544.LaxDistortedFunctor.comp`: composite `σ`-lax monoidal functors
  with `@[simp]` projection API `comp_toFunctor`, `comp_map`, `comp_ε`, `comp_μ`.
* `Papers.arxiv_2511_17544.isLaxDistorted_id`,
  `Papers.arxiv_2511_17544.LaxDistortedFunctor.id`: identity `σ`-lax monoidal functors with
  `@[simp]` projection API `id_toFunctor`, `id_obj`, `id_map`, `id_ε`, `id_μ`.
* `Papers.arxiv_2511_17544.LaxDistortedFunctor.Hom.hcomp`,
  `Papers.arxiv_2511_17544.LaxDistortedFunctor.Hom.whiskerLeft`,
  `Papers.arxiv_2511_17544.LaxDistortedFunctor.Hom.whiskerRight`: horizontal composition and
  whiskerings on monoidal natural transformations (`2`-cells), with `@[simp, reassoc]` API.
* Standalone auxiliary lemmas matching all 13 lemmas of Section 3 (`comp_associativity`,
  `comp_left_unitality`, `comp_right_unitality`, `comp_map_unitDistortion`, `comp_map_distortion`,
  `isMonoidal_comp`, `isMonoidal_hcomp`, `naturality_sigma`, `naturality_mu`, `nat_phi`,
  `mon_theta`, `isLaxDistorted_id`, `isMonoidal_id`).

## Source correspondence

`T1.tex`, Section 3 (`\label{sec:auxiliary}`, `T1.tex:251-650`):

* `\label{lem:comp-def}` (`T1.tex:256-364`): `isLaxDistorted_comp`, `LaxDistortedFunctor.comp`.
* `\label{lem:assoc}`, `\label{eq:assoc-GF}` (`T1.tex:272-275`, `366-368`):
  `comp_associativity`, `comp_associativity_tensorHom`.
* `\label{lem:unit}`, `\label{eq:left-unit-GF}` (`T1.tex:302-304`, `374-376`):
  `comp_left_unitality`, `comp_right_unitality`, `comp_left_unitality_tensorHom`,
  `comp_right_unitality_tensorHom`.
* `\label{lem:Lambda-comp}` (`T1.tex:382-406`): `comp_map_unitDistortion`.
* `\label{lem:sigma-comp}` (`T1.tex:409-456`): `comp_map_distortion`.
* `\label{lem:vertical}` (`T1.tex:458-504`): `isMonoidal_comp`, `vertical_comp_unit`,
  `vertical_comp_tensor`.
* `\label{lem:horizontal}` (`T1.tex:506-589`): `isMonoidal_hcomp`, `hcomp_app_eq_whisker`,
  `LaxDistortedFunctor.Hom.hcomp`.
* `\label{lem:naturality-sigma}` (`T1.tex:591-601`): `naturality_sigma`,
  `naturality_sigma_natTrans`, `naturality_sigma_whisker`.
* `\label{lem:naturality-mu}` (`T1.tex:603-612`): `naturality_mu`.
* `\label{lem:nat-phi}` (`T1.tex:614-623`): `nat_phi`.
* `\label{lem:mon-theta}` (`T1.tex:625-634`): `mon_theta`.
* `\label{lem:id-lax}` (`T1.tex:636-642`): `isLaxDistorted_id`, `LaxDistortedFunctor.id`.
* `\label{lem:id-monoidal}` (`T1.tex:644-650`): `isMonoidal_id`,
  `LaxDistortedFunctor.Hom.id_isMonoidal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_17544

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal DistortedMonoidalCategory

universe v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

/-! ### Auxiliary Naturality and Monoidality Lemmas -/

section BasicAuxiliary

/-- Binaturality of the target distortion `σ'` (`Lemma 3.8`). -/
@[reassoc]
theorem naturality_sigma {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    [DistortedMonoidalCategory.{v₂} D] {X X' Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ distortion X' Y' = distortion X Y ≫ (g ⊗ₘ f) :=
  distortion_naturality f g

/-- Specialization of binaturality of `σ'` to components `θ.app X` and `θ.app Y` of a natural
transformation `θ : F₁ ⟶ F₂` (`Lemma 3.8`). -/
@[reassoc]
theorem naturality_sigma_natTrans {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D] [DistortedMonoidalCategory.{v₂} D]
    {F₁ F₂ : C ⥤ D} (θ : F₁ ⟶ F₂) (X Y : C) :
    (θ.app X ⊗ₘ θ.app Y) ≫ distortion (F₂.obj X) (F₂.obj Y) =
      distortion (F₁.obj X) (F₁.obj Y) ≫ (θ.app Y ⊗ₘ θ.app X) :=
  distortion_naturality (θ.app X) (θ.app Y)

/-- Specialization of binaturality of `σ''` to components `φ.app (F.obj X)` and
`φ.app (F.obj Y)` (`Lemma 3.8`). -/
@[reassoc]
theorem naturality_sigma_whisker {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] [MonoidalCategory.{v₃} E] [DistortedMonoidalCategory.{v₃} E]
    (F : C ⥤ D) {G₁ G₂ : D ⥤ E} (φ : G₁ ⟶ G₂) (X Y : C) :
    (φ.app (F.obj X) ⊗ₘ φ.app (F.obj Y)) ≫ distortion (G₂.obj (F.obj X)) (G₂.obj (F.obj Y)) =
      distortion (G₁.obj (F.obj X)) (G₁.obj (F.obj Y)) ≫
        (φ.app (F.obj Y) ⊗ₘ φ.app (F.obj X)) :=
  distortion_naturality (φ.app (F.obj X)) (φ.app (F.obj Y))

/-- Binaturality of the tensorator `μ^G` of a lax monoidal functor `G : D ⥤ E` (`Lemma 3.9`). -/
@[reassoc]
theorem naturality_mu {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] [MonoidalCategory.{v₃} E]
    (G : D ⥤ E) [G.LaxMonoidal] {A A' B B' : D} (u : A ⟶ A') (v : B ⟶ B') :
    (G.map u ⊗ₘ G.map v) ≫ Functor.LaxMonoidal.μ G A' B' =
      Functor.LaxMonoidal.μ G A B ≫ G.map (u ⊗ₘ v) :=
  Functor.LaxMonoidal.μ_natural G u v

/-- Naturality of `φ : G₁ ⟶ G₂` on any morphism `m : U ⟶ V` in `D` (`Lemma 3.10`). -/
@[reassoc]
theorem nat_phi {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E]
    {G₁ G₂ : D ⥤ E} (φ : G₁ ⟶ G₂) {U V : D} (m : U ⟶ V) :
    G₁.map m ≫ φ.app V = φ.app U ≫ G₂.map m :=
  φ.naturality m

/-- Tensor monoidality of `θ : F₁ ⟶ F₂` (`Lemma 3.11`). -/
@[reassoc]
theorem mon_theta {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    {F₁ F₂ : C ⥤ D} [F₁.LaxMonoidal] [F₂.LaxMonoidal] (θ : F₁ ⟶ F₂)
    [NatTrans.IsMonoidal θ] (X Y : C) :
    Functor.LaxMonoidal.μ F₁ X Y ≫ θ.app (X ⊗ Y) =
      (θ.app X ⊗ₘ θ.app Y) ≫ Functor.LaxMonoidal.μ F₂ X Y :=
  NatTrans.IsMonoidal.tensor X Y

end BasicAuxiliary

/-! ### Composition of `σ`-Lax Monoidal Functors (`1`-Cells) -/

section Composition

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory.{v₃} E]

/-- Associativity pentagon for the composite tensorator `μ^{GF}` (`Lemma 3.2`), proved using
Mathlib's `Functor.LaxMonoidal.comp` via binaturality of
`μ^G` and associativity for `F` and `G`. -/
@[reassoc]
theorem comp_associativity (F : C ⥤ D) (G : D ⥤ E) [F.LaxMonoidal] [G.LaxMonoidal] (X Y Z : C) :
    Functor.LaxMonoidal.μ (F ⋙ G) X Y ▷ (F ⋙ G).obj Z ≫
        Functor.LaxMonoidal.μ (F ⋙ G) (X ⊗ Y) Z ≫ (F ⋙ G).map (α_ X Y Z).hom =
      (α_ ((F ⋙ G).obj X) ((F ⋙ G).obj Y) ((F ⋙ G).obj Z)).hom ≫
        (F ⋙ G).obj X ◁ Functor.LaxMonoidal.μ (F ⋙ G) Y Z ≫
          Functor.LaxMonoidal.μ (F ⋙ G) X (Y ⊗ Z) :=
  Functor.LaxMonoidal.associativity (F ⋙ G) X Y Z

/-- Associativity pentagon for `(F ⋙ G)` written explicitly with `⊗ₘ`. -/
@[reassoc]
theorem comp_associativity_tensorHom (F : C ⥤ D) (G : D ⥤ E) [F.LaxMonoidal] [G.LaxMonoidal]
    (X Y Z : C) :
    (Functor.LaxMonoidal.μ (F ⋙ G) X Y ⊗ₘ 𝟙 ((F ⋙ G).obj Z)) ≫
        Functor.LaxMonoidal.μ (F ⋙ G) (X ⊗ Y) Z ≫ (F ⋙ G).map (α_ X Y Z).hom =
      (α_ ((F ⋙ G).obj X) ((F ⋙ G).obj Y) ((F ⋙ G).obj Z)).hom ≫
        (𝟙 ((F ⋙ G).obj X) ⊗ₘ Functor.LaxMonoidal.μ (F ⋙ G) Y Z) ≫
          Functor.LaxMonoidal.μ (F ⋙ G) X (Y ⊗ Z) := by
  simpa only [tensorHom_id, id_tensorHom] using comp_associativity F G X Y Z

/-- Left unit triangle for `(F ⋙ G)` (`Lemma 3.3`). -/
@[reassoc]
theorem comp_left_unitality (F : C ⥤ D) (G : D ⥤ E) [F.LaxMonoidal] [G.LaxMonoidal] (X : C) :
    (λ_ ((F ⋙ G).obj X)).hom =
      Functor.LaxMonoidal.ε (F ⋙ G) ▷ (F ⋙ G).obj X ≫
        Functor.LaxMonoidal.μ (F ⋙ G) (𝟙_ C) X ≫ (F ⋙ G).map (λ_ X).hom :=
  Functor.LaxMonoidal.left_unitality (F ⋙ G) X

/-- Left unit triangle for `(F ⋙ G)` written explicitly with `⊗ₘ`. -/
@[reassoc]
theorem comp_left_unitality_tensorHom (F : C ⥤ D) (G : D ⥤ E) [F.LaxMonoidal] [G.LaxMonoidal]
    (X : C) :
    (λ_ ((F ⋙ G).obj X)).hom =
      (Functor.LaxMonoidal.ε (F ⋙ G) ⊗ₘ 𝟙 ((F ⋙ G).obj X)) ≫
        Functor.LaxMonoidal.μ (F ⋙ G) (𝟙_ C) X ≫ (F ⋙ G).map (λ_ X).hom := by
  simpa only [tensorHom_id] using comp_left_unitality F G X

/-- Right unit triangle for `(F ⋙ G)` (`Lemma 3.3`). -/
@[reassoc]
theorem comp_right_unitality (F : C ⥤ D) (G : D ⥤ E) [F.LaxMonoidal] [G.LaxMonoidal] (X : C) :
    (ρ_ ((F ⋙ G).obj X)).hom =
      (F ⋙ G).obj X ◁ Functor.LaxMonoidal.ε (F ⋙ G) ≫
        Functor.LaxMonoidal.μ (F ⋙ G) X (𝟙_ C) ≫ (F ⋙ G).map (ρ_ X).hom :=
  Functor.LaxMonoidal.right_unitality (F ⋙ G) X

/-- Right unit triangle for `(F ⋙ G)` written explicitly with `⊗ₘ` (`Lemma 3.3`). -/
@[reassoc]
theorem comp_right_unitality_tensorHom (F : C ⥤ D) (G : D ⥤ E) [F.LaxMonoidal] [G.LaxMonoidal]
    (X : C) :
    (ρ_ ((F ⋙ G).obj X)).hom =
      (𝟙 ((F ⋙ G).obj X) ⊗ₘ Functor.LaxMonoidal.ε (F ⋙ G)) ≫
        Functor.LaxMonoidal.μ (F ⋙ G) X (𝟙_ C) ≫ (F ⋙ G).map (ρ_ X).hom := by
  simpa only [id_tensorHom] using comp_right_unitality F G X

section DistortedComp

variable [DistortedMonoidalCategory.{v₁} C] [DistortedMonoidalCategory.{v₂} D]
  [DistortedMonoidalCategory.{v₃} E]

/-- Strict `Λ`-compatibility `(SΛ)` is preserved under functor composition (`Lemma 3.4`). -/
theorem comp_map_unitDistortion (F : C ⥤ D) (G : D ⥤ E)
    (hF : ∀ Z : C, F.map ((unitDistortion C).app Z) = (unitDistortion D).app (F.obj Z))
    (hG : ∀ Y : D, G.map ((unitDistortion D).app Y) = (unitDistortion E).app (G.obj Y)) (Z : C) :
    (F ⋙ G).map ((unitDistortion C).app Z) = (unitDistortion E).app ((F ⋙ G).obj Z) := by
  change G.map (F.map ((unitDistortion C).app Z)) = (unitDistortion E).app (G.obj (F.obj Z))
  rw [hF Z, hG (F.obj Z)]

/-- Binary-distortion compatibility `(Sσ)` is preserved under functor composition (`Lemma 3.5`). -/
@[reassoc]
theorem comp_map_distortion (F : C ⥤ D) (G : D ⥤ E) [F.LaxMonoidal] [G.LaxMonoidal]
    (hF : ∀ X Y : C,
      Functor.LaxMonoidal.μ F X Y ≫ F.map (distortion X Y) =
        distortion (F.obj X) (F.obj Y) ≫ Functor.LaxMonoidal.μ F Y X)
    (hG : ∀ A B : D,
      Functor.LaxMonoidal.μ G A B ≫ G.map (distortion A B) =
        distortion (G.obj A) (G.obj B) ≫ Functor.LaxMonoidal.μ G B A)
    (X Y : C) :
    Functor.LaxMonoidal.μ (F ⋙ G) X Y ≫ (F ⋙ G).map (distortion X Y) =
      distortion ((F ⋙ G).obj X) ((F ⋙ G).obj Y) ≫ Functor.LaxMonoidal.μ (F ⋙ G) Y X := by
  simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_obj, Functor.comp_map, assoc]
  rw [← G.map_comp, hF X Y, G.map_comp, ← assoc, hG (F.obj X) (F.obj Y), assoc]

/-- Composite of two unbundled `σ`-lax monoidal functors is `σ`-lax monoidal (`Lemma 3.1`). -/
instance isLaxDistorted_comp (F : C ⥤ D) (G : D ⥤ E) [F.LaxMonoidal] [G.LaxMonoidal]
    [IsLaxDistorted F] [IsLaxDistorted G] : IsLaxDistorted (F ⋙ G) where
  map_unitDistortion Z :=
    comp_map_unitDistortion F G
      IsLaxDistorted.map_unitDistortion IsLaxDistorted.map_unitDistortion Z
  map_distortion X Y :=
    comp_map_distortion F G IsLaxDistorted.map_distortion IsLaxDistorted.map_distortion X Y

/-- Identity functor on a distorted monoidal category is `σ`-lax monoidal (`Lemma 3.12`). -/
instance isLaxDistorted_id (C : Type u₁) [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    [DistortedMonoidalCategory.{v₁} C] : IsLaxDistorted (𝟭 C) where
  map_unitDistortion _ := rfl
  map_distortion _ _ := by simp

end DistortedComp

end Composition

namespace LaxDistortedFunctor

section IdAndComp

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  [DistortedMonoidalCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
  [DistortedMonoidalCategory.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory.{v₃} E]
  [DistortedMonoidalCategory.{v₃} E]

/-- The identity `σ`-lax monoidal functor on a distorted monoidal category `C` (`Lemma 3.12`). -/
@[expose]
def id (C : Type u₁) [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    [DistortedMonoidalCategory.{v₁} C] : LaxDistortedFunctor C C where
  toFunctor := 𝟭 C
  laxMonoidal := Functor.LaxMonoidal.id
  isLaxDistorted := isLaxDistorted_id C

@[simp]
theorem id_toFunctor : (id C).toFunctor = 𝟭 C := rfl

theorem id_toLaxMonoidalFunctor :
    (id C).toLaxMonoidalFunctor = LaxMonoidalFunctor.of (𝟭 C) := rfl

@[simp]
theorem id_obj (X : C) : (id C).obj X = X := rfl

@[simp]
theorem id_map {X Y : C} (f : X ⟶ Y) : (id C).map f = f := rfl

@[simp]
theorem id_ε : (id C).ε = 𝟙 (𝟙_ C) := rfl

@[simp]
theorem id_μ (X Y : C) : (id C).μ X Y = 𝟙 (X ⊗ Y) := rfl

/-- Composition of bundled `σ`-lax monoidal functors (`Lemma 3.1`). -/
@[expose]
def comp (F : LaxDistortedFunctor C D) (G : LaxDistortedFunctor D E) :
    LaxDistortedFunctor C E where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  laxMonoidal := Functor.LaxMonoidal.comp F.toFunctor G.toFunctor
  isLaxDistorted := isLaxDistorted_comp F.toFunctor G.toFunctor

@[simp]
theorem comp_toFunctor (F : LaxDistortedFunctor C D) (G : LaxDistortedFunctor D E) :
    (F.comp G).toFunctor = F.toFunctor ⋙ G.toFunctor := rfl

theorem comp_toLaxMonoidalFunctor (F : LaxDistortedFunctor C D) (G : LaxDistortedFunctor D E) :
    (F.comp G).toLaxMonoidalFunctor = LaxMonoidalFunctor.of (F.toFunctor ⋙ G.toFunctor) := rfl

theorem comp_obj (F : LaxDistortedFunctor C D) (G : LaxDistortedFunctor D E) (X : C) :
    (F.comp G).obj X = G.obj (F.obj X) := rfl

@[simp]
theorem comp_map (F : LaxDistortedFunctor C D) (G : LaxDistortedFunctor D E)
    {X Y : C} (f : X ⟶ Y) : (F.comp G).map f = G.map (F.map f) := rfl

@[simp]
theorem comp_ε (F : LaxDistortedFunctor C D) (G : LaxDistortedFunctor D E) :
    (F.comp G).ε = G.ε ≫ G.map F.ε := rfl

@[simp]
theorem comp_μ (F : LaxDistortedFunctor C D) (G : LaxDistortedFunctor D E) (X Y : C) :
    (F.comp G).μ X Y = G.μ (F.obj X) (F.obj Y) ≫ G.map (F.μ X Y) := rfl

/-- Bundled `(SΛ)` compatibility for `F.comp G` (`Lemma 3.4`). -/
theorem comp_map_unitDistortion_bundled (F : LaxDistortedFunctor C D)
    (G : LaxDistortedFunctor D E) (Z : C) :
    (F.comp G).map ((unitDistortion C).app Z) = (unitDistortion E).app ((F.comp G).obj Z) :=
  (F.comp G).map_unitDistortion Z

/-- Bundled `(Sσ)` compatibility for `F.comp G` (`Lemma 3.5`). -/
@[reassoc]
theorem comp_map_distortion_bundled (F : LaxDistortedFunctor C D)
    (G : LaxDistortedFunctor D E) (X Y : C) :
    (F.comp G).μ X Y ≫ (F.comp G).map (distortion X Y) =
      distortion ((F.comp G).obj X) ((F.comp G).obj Y) ≫ (F.comp G).μ Y X :=
  (F.comp G).map_distortion X Y

end IdAndComp

end LaxDistortedFunctor

/-! ### Monoidal `2`-Cells: Vertical, Horizontal, and Whiskering Compositions -/

section TwoCellsUnbundled

/-- Vertical composition of monoidal natural transformations is monoidal (`Lemma 3.6`). -/
theorem isMonoidal_comp {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    {F G H : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal]
    (θ : F ⟶ G) (φ : G ⟶ H) [NatTrans.IsMonoidal θ] [NatTrans.IsMonoidal φ] :
    NatTrans.IsMonoidal (θ ≫ φ) :=
  NatTrans.IsMonoidal.comp θ φ

/-- Unit coherence for vertical composition (`Lemma 3.6`). -/
@[reassoc]
theorem vertical_comp_unit {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    {F G H : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal]
    (θ : F ⟶ G) (φ : G ⟶ H) [NatTrans.IsMonoidal θ] [NatTrans.IsMonoidal φ] :
    Functor.LaxMonoidal.ε F ≫ (θ ≫ φ).app (𝟙_ C) = Functor.LaxMonoidal.ε H := by
  rw [NatTrans.comp_app, NatTrans.IsMonoidal.unit_assoc, NatTrans.IsMonoidal.unit]

/-- Tensor coherence for vertical composition (`Lemma 3.6`). -/
@[reassoc]
theorem vertical_comp_tensor {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    {F G H : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal]
    (θ : F ⟶ G) (φ : G ⟶ H) [NatTrans.IsMonoidal θ] [NatTrans.IsMonoidal φ] (X Y : C) :
    Functor.LaxMonoidal.μ F X Y ≫ (θ ≫ φ).app (X ⊗ Y) =
      ((θ ≫ φ).app X ⊗ₘ (θ ≫ φ).app Y) ≫ Functor.LaxMonoidal.μ H X Y := by
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.IsMonoidal.tensor_assoc,
    NatTrans.IsMonoidal.tensor, tensorHom_comp_tensorHom_assoc]

/-- Identity natural transformation on any lax monoidal functor is monoidal (`Lemma 3.13`). -/
theorem isMonoidal_id {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    (F : C ⥤ D) [F.LaxMonoidal] : NatTrans.IsMonoidal (𝟙 F) :=
  NatTrans.IsMonoidal.id

/-- Well-definedness of horizontal composition: the two equivalent component formulas
`(θ ◫ φ).app X = φ.app (F₁.obj X) ≫ G₂.map (θ.app X)` and `G₁.map (θ.app X) ≫ φ.app (F₂.obj X)`
agree by naturality of `φ` (`Lemma 3.7`). -/
@[reassoc]
theorem hcomp_app_eq_whisker {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {F₁ F₂ : C ⥤ D} {G₁ G₂ : D ⥤ E}
    (θ : F₁ ⟶ F₂) (φ : G₁ ⟶ G₂) (X : C) :
    φ.app (F₁.obj X) ≫ G₂.map (θ.app X) = G₁.map (θ.app X) ≫ φ.app (F₂.obj X) :=
  (φ.naturality (θ.app X)).symm

/-- Horizontal composition of monoidal natural transformations is monoidal (`Lemma 3.7`). -/
theorem isMonoidal_hcomp {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] [MonoidalCategory.{v₃} E]
    {F₁ F₂ : C ⥤ D} {G₁ G₂ : D ⥤ E}
    [F₁.LaxMonoidal] [F₂.LaxMonoidal] [G₁.LaxMonoidal] [G₂.LaxMonoidal]
    (θ : F₁ ⟶ F₂) (φ : G₁ ⟶ G₂) [NatTrans.IsMonoidal θ] [NatTrans.IsMonoidal φ] :
    NatTrans.IsMonoidal (θ ◫ φ) :=
  NatTrans.IsMonoidal.hcomp θ φ

end TwoCellsUnbundled

namespace LaxDistortedFunctor.Hom

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  [DistortedMonoidalCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
  [DistortedMonoidalCategory.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory.{v₃} E]
  [DistortedMonoidalCategory.{v₃} E]

/-- The identity `2`-cell `𝟙 F : F ⟶ F` is monoidal (`Lemma 3.13`). -/
theorem id_isMonoidal (F : LaxDistortedFunctor C D) :
    @NatTrans.IsMonoidal _ _ _ _ _ _ F.toFunctor F.toFunctor (𝟙 F : F ⟶ F).hom
      F.laxMonoidal F.laxMonoidal :=
  (𝟙 F : F ⟶ F).isMonoidal

/-- Horizontal composition of monoidal natural transformations (`2`-cells) in diagrammatic order
(`Lemma 3.7`): for `θ : F₁ ⟶ F₂` (`C ⟶ D`) and `φ : G₁ ⟶ G₂`
(`D ⟶ E`), `hcomp θ φ : F₁.comp G₁ ⟶ F₂.comp G₂` has components
`φ.hom.app (F₁.obj X) ≫ G₂.map (θ.hom.app X) = G₁.map (θ.hom.app X) ≫ φ.hom.app (F₂.obj X)`. -/
def hcomp {F₁ F₂ : LaxDistortedFunctor C D} {G₁ G₂ : LaxDistortedFunctor D E}
    (θ : F₁ ⟶ F₂) (φ : G₁ ⟶ G₂) : F₁.comp G₁ ⟶ F₂.comp G₂ where
  hom := θ.hom ◫ φ.hom
  unit := by
    have : NatTrans.IsMonoidal θ.hom := θ.isMonoidal
    have : NatTrans.IsMonoidal φ.hom := φ.isMonoidal
    exact (NatTrans.IsMonoidal.hcomp θ.hom φ.hom).unit
  tensor X Y := by
    have : NatTrans.IsMonoidal θ.hom := θ.isMonoidal
    have : NatTrans.IsMonoidal φ.hom := φ.isMonoidal
    exact (NatTrans.IsMonoidal.hcomp θ.hom φ.hom).tensor X Y

@[simp, reassoc]
theorem hcomp_hom {F₁ F₂ : LaxDistortedFunctor C D} {G₁ G₂ : LaxDistortedFunctor D E}
    (θ : F₁ ⟶ F₂) (φ : G₁ ⟶ G₂) : (hcomp θ φ).hom = θ.hom ◫ φ.hom := by
  have h : (hcomp θ φ).hom = θ.hom ◫ φ.hom := by
    change θ.hom ◫ φ.hom = θ.hom ◫ φ.hom; rfl
  exact h

@[reassoc]
theorem hcomp_hom_app {F₁ F₂ : LaxDistortedFunctor C D} {G₁ G₂ : LaxDistortedFunctor D E}
    (θ : F₁ ⟶ F₂) (φ : G₁ ⟶ G₂) (X : C) :
    (hcomp θ φ).hom.app X = φ.hom.app (F₁.obj X) ≫ G₂.map (θ.hom.app X) := by
  rw [hcomp_hom, NatTrans.hcomp_app]

@[reassoc]
theorem hcomp_hom_app' {F₁ F₂ : LaxDistortedFunctor C D} {G₁ G₂ : LaxDistortedFunctor D E}
    (θ : F₁ ⟶ F₂) (φ : G₁ ⟶ G₂) (X : C) :
    (hcomp θ φ).hom.app X = G₁.map (θ.hom.app X) ≫ φ.hom.app (F₂.obj X) := by
  rw [hcomp_hom_app, φ.hom.naturality]

/-- Left whiskering of a `2`-cell `φ : G₁ ⟶ G₂` by a `1`-cell `F : C ⟶ D`. -/
def whiskerLeft (F : LaxDistortedFunctor C D) {G₁ G₂ : LaxDistortedFunctor D E}
    (φ : G₁ ⟶ G₂) : F.comp G₁ ⟶ F.comp G₂ where
  hom := Functor.whiskerLeft F.toFunctor φ.hom
  unit := by
    have : NatTrans.IsMonoidal φ.hom := φ.isMonoidal
    exact (NatTrans.IsMonoidal.whiskerLeft (F₁ := F.toFunctor) φ.hom).unit
  tensor X Y := by
    have : NatTrans.IsMonoidal φ.hom := φ.isMonoidal
    exact (NatTrans.IsMonoidal.whiskerLeft (F₁ := F.toFunctor) φ.hom).tensor X Y

@[simp, reassoc]
theorem whiskerLeft_hom (F : LaxDistortedFunctor C D) {G₁ G₂ : LaxDistortedFunctor D E}
    (φ : G₁ ⟶ G₂) : (whiskerLeft F φ).hom = Functor.whiskerLeft F.toFunctor φ.hom := by
  have h : (whiskerLeft F φ).hom = Functor.whiskerLeft F.toFunctor φ.hom := by
    change Functor.whiskerLeft F.toFunctor φ.hom = Functor.whiskerLeft F.toFunctor φ.hom; rfl
  exact h

@[reassoc]
theorem whiskerLeft_hom_app (F : LaxDistortedFunctor C D) {G₁ G₂ : LaxDistortedFunctor D E}
    (φ : G₁ ⟶ G₂) (X : C) : (whiskerLeft F φ).hom.app X = φ.hom.app (F.obj X) := by
  rw [whiskerLeft_hom, Functor.whiskerLeft_app]

/-- Right whiskering of a `2`-cell `θ : F₁ ⟶ F₂` by a `1`-cell `G : D ⟶ E`. -/
def whiskerRight {F₁ F₂ : LaxDistortedFunctor C D} (θ : F₁ ⟶ F₂)
    (G : LaxDistortedFunctor D E) : F₁.comp G ⟶ F₂.comp G where
  hom := Functor.whiskerRight θ.hom G.toFunctor
  unit := by
    have : NatTrans.IsMonoidal θ.hom := θ.isMonoidal
    exact (NatTrans.IsMonoidal.whiskerRight (G₁ := G.toFunctor) θ.hom).unit
  tensor X Y := by
    have : NatTrans.IsMonoidal θ.hom := θ.isMonoidal
    exact (NatTrans.IsMonoidal.whiskerRight (G₁ := G.toFunctor) θ.hom).tensor X Y

@[simp, reassoc]
theorem whiskerRight_hom {F₁ F₂ : LaxDistortedFunctor C D} (θ : F₁ ⟶ F₂)
    (G : LaxDistortedFunctor D E) :
    (whiskerRight θ G).hom = Functor.whiskerRight θ.hom G.toFunctor := by
  have h : (whiskerRight θ G).hom = Functor.whiskerRight θ.hom G.toFunctor := by
    change Functor.whiskerRight θ.hom G.toFunctor = Functor.whiskerRight θ.hom G.toFunctor; rfl
  exact h

@[reassoc]
theorem whiskerRight_hom_app {F₁ F₂ : LaxDistortedFunctor C D} (θ : F₁ ⟶ F₂)
    (G : LaxDistortedFunctor D E) (X : C) :
    (whiskerRight θ G).hom.app X = G.map (θ.hom.app X) := by
  rw [whiskerRight_hom, Functor.whiskerRight_app]

@[simp]
theorem whiskerLeft_id (F : LaxDistortedFunctor C D) (G : LaxDistortedFunctor D E) :
    whiskerLeft F (𝟙 G) = 𝟙 (F.comp G) := by
  apply hom_ext_app; intro X; simp

@[simp, reassoc]
theorem whiskerLeft_comp (F : LaxDistortedFunctor C D) {G₁ G₂ G₃ : LaxDistortedFunctor D E}
    (φ : G₁ ⟶ G₂) (ψ : G₂ ⟶ G₃) :
    whiskerLeft F (φ ≫ ψ) = whiskerLeft F φ ≫ whiskerLeft F ψ := by
  apply hom_ext_app; intro X; simp

@[simp]
theorem id_whiskerRight (F : LaxDistortedFunctor C D) (G : LaxDistortedFunctor D E) :
    whiskerRight (𝟙 F) G = 𝟙 (F.comp G) := by
  apply hom_ext_app; intro X; simp

@[simp, reassoc]
theorem comp_whiskerRight {F₁ F₂ F₃ : LaxDistortedFunctor C D} (θ : F₁ ⟶ F₂) (η : F₂ ⟶ F₃)
    (G : LaxDistortedFunctor D E) :
    whiskerRight (θ ≫ η) G = whiskerRight θ G ≫ whiskerRight η G := by
  apply hom_ext_app; intro X; simp

@[simp]
theorem hcomp_id_left (F : LaxDistortedFunctor C D) {G₁ G₂ : LaxDistortedFunctor D E}
    (φ : G₁ ⟶ G₂) : hcomp (𝟙 F) φ = whiskerLeft F φ := by
  apply hom_ext_app; intro X; simp

@[simp]
theorem hcomp_id_right {F₁ F₂ : LaxDistortedFunctor C D} (θ : F₁ ⟶ F₂)
    (G : LaxDistortedFunctor D E) : hcomp θ (𝟙 G) = whiskerRight θ G := by
  apply hom_ext_app; intro X; simp

theorem whiskerLeft_eq_id_hcomp (F : LaxDistortedFunctor C D) {G₁ G₂ : LaxDistortedFunctor D E}
    (φ : G₁ ⟶ G₂) : whiskerLeft F φ = hcomp (𝟙 F) φ :=
  (hcomp_id_left F φ).symm

theorem whiskerRight_eq_hcomp_id {F₁ F₂ : LaxDistortedFunctor C D} (θ : F₁ ⟶ F₂)
    (G : LaxDistortedFunctor D E) : whiskerRight θ G = hcomp θ (𝟙 G) :=
  (hcomp_id_right θ G).symm

theorem id_hcomp_id (F : LaxDistortedFunctor C D) (G : LaxDistortedFunctor D E) :
    hcomp (𝟙 F) (𝟙 G) = 𝟙 (F.comp G) := by
  simp

@[reassoc]
theorem whisker_exchange {F₁ F₂ : LaxDistortedFunctor C D} {G₁ G₂ : LaxDistortedFunctor D E}
    (θ : F₁ ⟶ F₂) (φ : G₁ ⟶ G₂) :
    whiskerLeft F₁ φ ≫ whiskerRight θ G₂ = whiskerRight θ G₁ ≫ whiskerLeft F₂ φ := by
  apply hom_ext_app; intro X
  simp only [comp_hom_app, whiskerLeft_hom_app, whiskerRight_hom_app]
  exact (φ.hom.naturality (θ.hom.app X)).symm

theorem hcomp_eq_whiskerLeft_comp_whiskerRight {F₁ F₂ : LaxDistortedFunctor C D}
    {G₁ G₂ : LaxDistortedFunctor D E} (θ : F₁ ⟶ F₂) (φ : G₁ ⟶ G₂) :
    hcomp θ φ = whiskerLeft F₁ φ ≫ whiskerRight θ G₂ := by
  apply hom_ext_app; intro X; simp

theorem hcomp_eq_whiskerRight_comp_whiskerLeft {F₁ F₂ : LaxDistortedFunctor C D}
    {G₁ G₂ : LaxDistortedFunctor D E} (θ : F₁ ⟶ F₂) (φ : G₁ ⟶ G₂) :
    hcomp θ φ = whiskerRight θ G₁ ≫ whiskerLeft F₂ φ := by
  rw [hcomp_eq_whiskerLeft_comp_whiskerRight, whisker_exchange]

/-- Underlying natural-transformation horizontal left-unit identity for `id C` (`C ⟶ C`). -/
theorem hcomp_id_id_left_hom {F₀ F₁ : LaxDistortedFunctor C D} (θ : F₀ ⟶ F₁) :
    (hcomp (𝟙 (LaxDistortedFunctor.id C)) θ).hom = θ.hom := by
  ext X; simp

/-- Underlying natural-transformation horizontal right-unit identity for `id D` (`D ⟶ D`). -/
theorem hcomp_id_id_right_hom {F₀ F₁ : LaxDistortedFunctor C D} (θ : F₀ ⟶ F₁) :
    (hcomp θ (𝟙 (LaxDistortedFunctor.id D))).hom = θ.hom := by
  ext X; simp

end LaxDistortedFunctor.Hom

end Papers.arxiv_2511_17544
