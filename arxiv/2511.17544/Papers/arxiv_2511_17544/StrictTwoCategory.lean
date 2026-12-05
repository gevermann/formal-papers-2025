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

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Papers.arxiv_2511_17544.Auxiliary

/-!
# Strict 2-Category Structure on `DistMon` and Counterexample for Unqualified Horizontal Units

This module formalizes Section 4 (`Main Theorem: Strict 2-Category Structure`) of Joaquim Reizi
Higuchi, *The Strict 2-Category Structure of Distorted Monoidal Categories* (`arXiv:2511.17544`),
over standard Lean axioms, building on `Papers.arxiv_2511_17544.Auxiliary` and Mathlib's
`Bicategory` / `Bicategory.Strict`.

## Main declarations

* `Papers.arxiv_2511_17544.strict_lax_assoc_tensor`,
  `Papers.arxiv_2511_17544.strict_lax_assoc_unit`: literal equalities for triple composite
  tensorators and unit laxators.
* `Papers.arxiv_2511_17544.laxDistortedFunctor_id_comp`,
  `Papers.arxiv_2511_17544.laxDistortedFunctor_comp_id`,
  `Papers.arxiv_2511_17544.laxDistortedFunctor_comp_assoc`: strict identity and associativity
  laws for `1`-cell composition.
* `Papers.arxiv_2511_17544.instBicategoryDistMon`,
  `Papers.arxiv_2511_17544.instStrictBicategoryDistMon`: `Bicategory` and `Bicategory.Strict`
  instances on `DistMon.{v, u}`.
* `Papers.arxiv_2511_17544.strictTwoCat_clause1_comp`,
  `Papers.arxiv_2511_17544.strictTwoCat_clause2_vcomp`,
  `Papers.arxiv_2511_17544.strictTwoCat_clause2_hcomp`,
  `Papers.arxiv_2511_17544.strictTwoCat_clause3_id`,
  `Papers.arxiv_2511_17544.strictTwoCat_clause4_assoc_three`,
  `Papers.arxiv_2511_17544.strictTwoCat_clause4_assoc_four`,
  `Papers.arxiv_2511_17544.strictTwoCat_clause4_unit_left`,
  `Papers.arxiv_2511_17544.strictTwoCat_clause4_unit_right`,
  `Papers.arxiv_2511_17544.strictTwoCat_clause5_interchange`,
  `Papers.arxiv_2511_17544.strictTwoCat_clause6_assoc`: all 6 clauses of `Theorem 4.1`.
* `Papers.arxiv_2511_17544.NatAddIntCat`,
  `Papers.arxiv_2511_17544.exists_hcomp_id_left_ne`,
  `Papers.arxiv_2511_17544.exists_hcomp_id_right_ne`: constructive counterexamples on a
  non-degenerate distorted monoidal category refuting the literal unqualified horizontal unit
  claim at `T1.tex:676`.

## Source correspondence

`T1.tex`, Section 4 (`\label{sec:main}`, `T1.tex:652-798`):

* `\label{thm:T1-2cat}` clauses (1)–(6) (`T1.tex:657-688`, `690-794`):
  `strictTwoCat_clause1_comp`, `strictTwoCat_clause2_vcomp`, `strictTwoCat_clause2_hcomp`,
  `strictTwoCat_clause3_id`, `strictTwoCat_clause4_assoc_three`, `strictTwoCat_clause4_assoc_four`,
  `strictTwoCat_clause4_unit_left`, `strictTwoCat_clause4_unit_right`,
  `strictTwoCat_clause4_whisker_left_app`, `strictTwoCat_clause4_whisker_right_app`,
  `strictTwoCat_clause5_interchange`, `strictTwoCat_clause6_assoc`.
* `\label{eq:strict-lax-assoc}`, `\label{eq:strict-unit-assoc}` (`T1.tex:684-685`):
  `strict_lax_assoc_tensor`, `strict_lax_assoc_unit`.

## Formalization Notes

In `Theorem 4.1(4)` (`T1.tex:676`), the compiled statement claims literally
`Id_G * θ = θ = θ * Id_F` without restricting `G` and `F` to identity `1`-morphisms, whereas
the proof (`T1.tex:729, 733`) computes the whiskering formulas `(Id_G * θ)_X = G(θ_X)` and
`(φ * Id_F)_X = φ_{FX}`. Even when `G ∘ F₀ = F₀` and `G ∘ F₁ = F₁` (or `G₀ ∘ F = G₀` and
`G₁ ∘ F = G₁`) hold strictly as equalities of `σ`-lax monoidal functors, both `Id_G * θ = θ` and
`φ * Id_F = φ` fail in general (`exists_hcomp_id_left_ne`, `exists_hcomp_id_right_ne` on
`NatAddIntCat`). Restricting to `G = Id_D` and `F = Id_C` (`strictTwoCat_clause4_unit_right`,
`strictTwoCat_clause4_unit_left`) gives the sharp horizontal unit law.
-/

public section

namespace Papers.arxiv_2511_17544

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal DistortedMonoidalCategory

universe v v₁ v₂ v₃ v₄ v₅ u u₁ u₂ u₃ u₄ u₅

/-! ### Strict Associativity and Unitality of `1`-Cell Composition -/

section StrictLaws

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  [DistortedMonoidalCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
  [DistortedMonoidalCategory.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory.{v₃} E]
  [DistortedMonoidalCategory.{v₃} E]
  {K : Type u₄} [Category.{v₄} K] [MonoidalCategory.{v₄} K]
  [DistortedMonoidalCategory.{v₄} K]

/-- Strict associativity of composite tensorators (`\label{eq:strict-lax-assoc}`,
`T1.tex:684`, `771-778`): `μ^{(F ⋙ G) ⋙ H}_{X, Y} = μ^{F ⋙ (G ⋙ H)}_{X, Y}`. -/
@[reassoc]
theorem strict_lax_assoc_tensor (F : LaxDistortedFunctor C D) (G : LaxDistortedFunctor D E)
    (H : LaxDistortedFunctor E K) (X Y : C) :
    ((F.comp G).comp H).μ X Y = (F.comp (G.comp H)).μ X Y := by
  simp only [LaxDistortedFunctor.comp_μ, LaxDistortedFunctor.comp_toFunctor, Functor.comp_obj,
    Functor.comp_map, Functor.map_comp, Category.assoc]

/-- Strict associativity of composite unit laxators (`\label{eq:strict-unit-assoc}`,
`T1.tex:685`, `782-787`): `ε_{(F ⋙ G) ⋙ H} = ε_{F ⋙ (G ⋙ H)}`. -/
@[reassoc]
theorem strict_lax_assoc_unit (F : LaxDistortedFunctor C D) (G : LaxDistortedFunctor D E)
    (H : LaxDistortedFunctor E K) :
    ((F.comp G).comp H).ε = (F.comp (G.comp H)).ε := by
  simp only [LaxDistortedFunctor.comp_ε, LaxDistortedFunctor.comp_toFunctor, Functor.comp_map,
    Functor.map_comp, Category.assoc]

/-- Left unit law `(LaxDistortedFunctor.id C).comp F = F` on the nose. -/
theorem laxDistortedFunctor_id_comp (F : LaxDistortedFunctor C D) :
    (LaxDistortedFunctor.id C).comp F = F := by
  apply LaxDistortedFunctor.ext_of_toFunctor_eq
  · exact Functor.id_comp F.toFunctor
  · refine heq_of_eq ?_
    simp
  · intro X Y
    refine heq_of_eq ?_
    simp

/-- Right unit law `F.comp (LaxDistortedFunctor.id D) = F` on the nose. -/
theorem laxDistortedFunctor_comp_id (F : LaxDistortedFunctor C D) :
    F.comp (LaxDistortedFunctor.id D) = F := by
  apply LaxDistortedFunctor.ext_of_toFunctor_eq
  · exact Functor.comp_id F.toFunctor
  · refine heq_of_eq ?_
    simp
  · intro X Y
    refine heq_of_eq ?_
    simp

/-- Strict associativity `(F.comp G).comp H = F.comp (G.comp H)` on the nose. -/
theorem laxDistortedFunctor_comp_assoc (F : LaxDistortedFunctor C D)
    (G : LaxDistortedFunctor D E) (H : LaxDistortedFunctor E K) :
    (F.comp G).comp H = F.comp (G.comp H) := by
  apply LaxDistortedFunctor.ext_of_toFunctor_eq
  · rfl
  · exact heq_of_eq (strict_lax_assoc_unit F G H)
  · intro X Y
    exact heq_of_eq (strict_lax_assoc_tensor F G H X Y)

private theorem eqToHom_id_comp_app (F : LaxDistortedFunctor C D) (X : C) :
    (eqToHom (laxDistortedFunctor_id_comp F)).hom.app X = 𝟙 (F.toFunctor.obj X) := by
  rw [LaxDistortedFunctor.eqToHom_hom_app]; exact eqToHom_refl _ _

private theorem eqToHom_id_comp_symm_app (F : LaxDistortedFunctor C D) (X : C) :
    (eqToHom (laxDistortedFunctor_id_comp F).symm).hom.app X = 𝟙 (F.toFunctor.obj X) := by
  rw [LaxDistortedFunctor.eqToHom_hom_app]; exact eqToHom_refl _ _

private theorem eqToHom_comp_id_app (F : LaxDistortedFunctor C D) (X : C) :
    (eqToHom (laxDistortedFunctor_comp_id F)).hom.app X = 𝟙 (F.toFunctor.obj X) := by
  rw [LaxDistortedFunctor.eqToHom_hom_app]; exact eqToHom_refl _ _

private theorem eqToHom_comp_id_symm_app (F : LaxDistortedFunctor C D) (X : C) :
    (eqToHom (laxDistortedFunctor_comp_id F).symm).hom.app X = 𝟙 (F.toFunctor.obj X) := by
  rw [LaxDistortedFunctor.eqToHom_hom_app]; exact eqToHom_refl _ _

private theorem eqToHom_comp_assoc_app (F : LaxDistortedFunctor C D)
    (G : LaxDistortedFunctor D E) (H : LaxDistortedFunctor E K) (X : C) :
    (eqToHom (laxDistortedFunctor_comp_assoc F G H)).hom.app X =
      𝟙 (H.toFunctor.obj (G.toFunctor.obj (F.toFunctor.obj X))) := by
  rw [LaxDistortedFunctor.eqToHom_hom_app]; exact eqToHom_refl _ _

private theorem eqToHom_comp_assoc_symm_app (F : LaxDistortedFunctor C D)
    (G : LaxDistortedFunctor D E) (H : LaxDistortedFunctor E K) (X : C) :
    (eqToHom (laxDistortedFunctor_comp_assoc F G H).symm).hom.app X =
      𝟙 (H.toFunctor.obj (G.toFunctor.obj (F.toFunctor.obj X))) := by
  rw [LaxDistortedFunctor.eqToHom_hom_app]; exact eqToHom_refl _ _

end StrictLaws

/-! ### `Bicategory` and `Bicategory.Strict` Instances on `DistMon` -/

section BicategoryStructure

/-- The bicategory structure on `DistMon.{v, u}` whose `0`-cells are distorted monoidal
categories, `1`-cells are `σ`-lax monoidal functors, and `2`-cells are monoidal natural
transformations. -/
instance instBicategoryDistMon : Bicategory.{max v u, max v u} DistMon.{v, u} where
  Hom C D := LaxDistortedFunctor C D
  id C := LaxDistortedFunctor.id C
  comp F G := LaxDistortedFunctor.comp F G
  homCategory _ _ := LaxDistortedFunctor.instCategory
  whiskerLeft F _ _ φ := LaxDistortedFunctor.Hom.whiskerLeft F φ
  whiskerRight θ G := LaxDistortedFunctor.Hom.whiskerRight θ G
  associator F G H := eqToIso (laxDistortedFunctor_comp_assoc F G H)
  leftUnitor F := eqToIso (laxDistortedFunctor_id_comp F)
  rightUnitor F := eqToIso (laxDistortedFunctor_comp_id F)
  whiskerLeft_id f g := by simp
  whiskerLeft_comp f η θ := by simp
  id_whiskerLeft {a b} {f g} η := by
    apply LaxDistortedFunctor.hom_ext_app; intro X
    simp only [LaxDistortedFunctor.Hom.whiskerLeft_hom_app]
    rw [LaxDistortedFunctor.comp_hom_app, LaxDistortedFunctor.comp_hom_app, eqToIso.hom,
      eqToIso.inv, eqToHom_id_comp_app, eqToHom_id_comp_symm_app]
    simp
  comp_whiskerLeft {a b c d} f g {h h'} η := by
    apply LaxDistortedFunctor.hom_ext_app; intro X
    simp only [LaxDistortedFunctor.Hom.whiskerLeft_hom_app]
    rw [LaxDistortedFunctor.comp_hom_app, LaxDistortedFunctor.comp_hom_app, eqToIso.hom,
      eqToIso.inv, eqToHom_comp_assoc_app, eqToHom_comp_assoc_symm_app]
    simp
  id_whiskerRight f g := by simp
  comp_whiskerRight η θ i := by simp
  whiskerRight_id {a b} {f g} η := by
    apply LaxDistortedFunctor.hom_ext_app; intro X
    simp only [LaxDistortedFunctor.Hom.whiskerRight_hom_app]
    rw [LaxDistortedFunctor.comp_hom_app, LaxDistortedFunctor.comp_hom_app, eqToIso.hom,
      eqToIso.inv, eqToHom_comp_id_app, eqToHom_comp_id_symm_app]
    simp
  whiskerRight_comp {a b c d} {f f'} η g h := by
    apply LaxDistortedFunctor.hom_ext_app; intro X
    simp only [LaxDistortedFunctor.Hom.whiskerRight_hom_app]
    rw [LaxDistortedFunctor.comp_hom_app, LaxDistortedFunctor.comp_hom_app, eqToIso.hom,
      eqToIso.inv, eqToHom_comp_assoc_app, eqToHom_comp_assoc_symm_app]
    simp
  whisker_assoc {a b c d} f {g g'} η h := by
    apply LaxDistortedFunctor.hom_ext_app; intro X
    simp only [LaxDistortedFunctor.Hom.whiskerRight_hom_app,
      LaxDistortedFunctor.Hom.whiskerLeft_hom_app]
    rw [LaxDistortedFunctor.comp_hom_app, LaxDistortedFunctor.comp_hom_app, eqToIso.hom,
      eqToIso.inv, eqToHom_comp_assoc_app, eqToHom_comp_assoc_symm_app]
    simp
  whisker_exchange η θ := LaxDistortedFunctor.Hom.whisker_exchange η θ
  pentagon f g h i := by
    apply LaxDistortedFunctor.hom_ext_app; intro X
    simp only [LaxDistortedFunctor.comp_hom_app, LaxDistortedFunctor.Hom.whiskerRight_hom_app,
      LaxDistortedFunctor.Hom.whiskerLeft_hom_app, eqToIso.hom, eqToHom_comp_assoc_app]
    simp
  triangle f g := by
    apply LaxDistortedFunctor.hom_ext_app; intro X
    simp only [LaxDistortedFunctor.comp_hom_app, LaxDistortedFunctor.Hom.whiskerLeft_hom_app,
      LaxDistortedFunctor.Hom.whiskerRight_hom_app, eqToIso.hom, eqToHom_comp_assoc_app,
      eqToHom_id_comp_app, eqToHom_comp_id_app]
    simp

/-- `DistMon.{v, u}` is a strict `2`-category (`Bicategory.Strict`, `Theorem 4.1`). -/
instance instStrictBicategoryDistMon : Bicategory.Strict DistMon.{v, u} where
  id_comp := laxDistortedFunctor_id_comp
  comp_id := laxDistortedFunctor_comp_id
  assoc := laxDistortedFunctor_comp_assoc
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

end BicategoryStructure

/-! ### Explicit Clauses (1)–(6) of Theorem 4.1 -/

section MainTheoremClauses

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  [DistortedMonoidalCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
  [DistortedMonoidalCategory.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory.{v₃} E]
  [DistortedMonoidalCategory.{v₃} E]
  {K : Type u₄} [Category.{v₄} K] [MonoidalCategory.{v₄} K]
  [DistortedMonoidalCategory.{v₄} K]
  {L : Type u₅} [Category.{v₅} L] [MonoidalCategory.{v₅} L]
  [DistortedMonoidalCategory.{v₅} L]

/-- **Theorem 4.1, Clause (1)**: `1`-morphisms (`σ`-lax monoidal functors) are closed under
composition, preserving `(SΛ)` and `(Sσ)`. -/
theorem strictTwoCat_clause1_comp (F : LaxDistortedFunctor C D)
    (G : LaxDistortedFunctor D E) :
    IsLaxDistorted (F.comp G).toFunctor ∧
      (∀ Z : C,
        (F.comp G).map ((unitDistortion C).app Z) =
          (unitDistortion E).app ((F.comp G).obj Z)) ∧
      (∀ X Y : C,
        (F.comp G).μ X Y ≫ (F.comp G).map (distortion X Y) =
          distortion ((F.comp G).obj X) ((F.comp G).obj Y) ≫ (F.comp G).μ Y X) :=
  ⟨(F.comp G).isLaxDistorted,
    fun Z ↦ (F.comp G).map_unitDistortion Z,
    fun X Y ↦ (F.comp G).map_distortion X Y⟩

/-- **Theorem 4.1, Clause (2a)**: vertical composition `θ ≫ φ` of monoidal `2`-cells is a
monoidal natural transformation. -/
theorem strictTwoCat_clause2_vcomp {F G H : LaxDistortedFunctor C D} (θ : F ⟶ G) (φ : G ⟶ H) :
    @NatTrans.IsMonoidal _ _ _ _ _ _ F.toFunctor H.toFunctor (θ ≫ φ).hom
      F.laxMonoidal H.laxMonoidal :=
  (θ ≫ φ).isMonoidal

/-- **Theorem 4.1, Clause (2b)**: horizontal composition `Hom.hcomp θ φ` of monoidal `2`-cells
is a monoidal natural transformation. -/
theorem strictTwoCat_clause2_hcomp {F₁ F₂ : LaxDistortedFunctor C D}
    {G₁ G₂ : LaxDistortedFunctor D E} (θ : F₁ ⟶ F₂) (φ : G₁ ⟶ G₂) :
    @NatTrans.IsMonoidal _ _ _ _ _ _ (F₁.comp G₁).toFunctor (F₂.comp G₂).toFunctor
      (LaxDistortedFunctor.Hom.hcomp θ φ).hom
      (F₁.comp G₁).laxMonoidal (F₂.comp G₂).laxMonoidal :=
  (LaxDistortedFunctor.Hom.hcomp θ φ).isMonoidal

/-- **Theorem 4.1, Clause (3)**: identity `1`-morphisms `LaxDistortedFunctor.id C` are `σ`-lax
monoidal and identity `2`-morphisms `𝟙 F` are monoidal natural transformations. -/
theorem strictTwoCat_clause3_id (F : LaxDistortedFunctor C D) :
    IsLaxDistorted (LaxDistortedFunctor.id C).toFunctor ∧
      @NatTrans.IsMonoidal _ _ _ _ _ _ F.toFunctor F.toFunctor (𝟙 F : F ⟶ F).hom
        F.laxMonoidal F.laxMonoidal :=
  ⟨(LaxDistortedFunctor.id C).isLaxDistorted, (𝟙 F : F ⟶ F).isMonoidal⟩

/-- **Theorem 4.1, Clause (4a, 3-fold horizontal associativity)**: underlying natural
transformations satisfy strict 3-fold horizontal associativity. -/
theorem strictTwoCat_clause4_assoc_three_hom {F₀ F₁ : LaxDistortedFunctor C D}
    {G₀ G₁ : LaxDistortedFunctor D E} {H₀ H₁ : LaxDistortedFunctor E K}
    (θ : F₀ ⟶ F₁) (φ : G₀ ⟶ G₁) (ψ : H₀ ⟶ H₁) :
    (LaxDistortedFunctor.Hom.hcomp (LaxDistortedFunctor.Hom.hcomp θ φ) ψ).hom =
      (LaxDistortedFunctor.Hom.hcomp θ (LaxDistortedFunctor.Hom.hcomp φ ψ)).hom := by
  ext X
  simp [Category.assoc]

/-- **Theorem 4.1, Clause (4a, 3-fold horizontal associativity)**: strict 3-fold associativity of
horizontal composition in `LaxDistortedFunctor C K` along `laxDistortedFunctor_comp_assoc`. -/
theorem strictTwoCat_clause4_assoc_three {F₀ F₁ : LaxDistortedFunctor C D}
    {G₀ G₁ : LaxDistortedFunctor D E} {H₀ H₁ : LaxDistortedFunctor E K}
    (θ : F₀ ⟶ F₁) (φ : G₀ ⟶ G₁) (ψ : H₀ ⟶ H₁) :
    eqToHom (laxDistortedFunctor_comp_assoc F₀ G₀ H₀).symm ≫
        LaxDistortedFunctor.Hom.hcomp (LaxDistortedFunctor.Hom.hcomp θ φ) ψ ≫
        eqToHom (laxDistortedFunctor_comp_assoc F₁ G₁ H₁) =
      LaxDistortedFunctor.Hom.hcomp θ (LaxDistortedFunctor.Hom.hcomp φ ψ) := by
  apply LaxDistortedFunctor.hom_ext_app; intro X
  rw [LaxDistortedFunctor.comp_hom_app, LaxDistortedFunctor.comp_hom_app,
    eqToHom_comp_assoc_symm_app, eqToHom_comp_assoc_app]
  simp [Category.assoc]

/-- **Theorem 4.1, Clause (4b, 4-fold horizontal associativity)**: underlying natural
transformations satisfy `(ψ * φ) * (η * θ) = (ψ * (φ * η)) * θ` (`T1.tex:672`, written in
diagrammatic order). -/
theorem strictTwoCat_clause4_assoc_four_hom {F₀ F₁ : LaxDistortedFunctor C D}
    {G₀ G₁ : LaxDistortedFunctor D E} {H₀ H₁ : LaxDistortedFunctor E K}
    {J₀ J₁ : LaxDistortedFunctor K L}
    (θ : F₀ ⟶ F₁) (η : G₀ ⟶ G₁) (φ : H₀ ⟶ H₁) (ψ : J₀ ⟶ J₁) :
    (LaxDistortedFunctor.Hom.hcomp
        (LaxDistortedFunctor.Hom.hcomp θ η)
        (LaxDistortedFunctor.Hom.hcomp φ ψ)).hom =
      (LaxDistortedFunctor.Hom.hcomp θ
        (LaxDistortedFunctor.Hom.hcomp (LaxDistortedFunctor.Hom.hcomp η φ) ψ)).hom := by
  ext X
  simp [Category.assoc]

/-- Helper equality for 4-fold `1`-cell reassociation matching `T1.tex:672`. -/
theorem laxDistortedFunctor_comp_assoc_four (F : LaxDistortedFunctor C D)
    (G : LaxDistortedFunctor D E) (H : LaxDistortedFunctor E K)
    (J : LaxDistortedFunctor K L) :
    (F.comp G).comp (H.comp J) = F.comp ((G.comp H).comp J) := by
  rw [laxDistortedFunctor_comp_assoc, ← laxDistortedFunctor_comp_assoc G H J]

private theorem eqToHom_comp_assoc_four_app (F : LaxDistortedFunctor C D)
    (G : LaxDistortedFunctor D E) (H : LaxDistortedFunctor E K)
    (J : LaxDistortedFunctor K L) (X : C) :
    (eqToHom (laxDistortedFunctor_comp_assoc_four F G H J)).hom.app X =
      𝟙 (J.toFunctor.obj (H.toFunctor.obj (G.toFunctor.obj (F.toFunctor.obj X)))) := by
  rw [LaxDistortedFunctor.eqToHom_hom_app]; exact eqToHom_refl _ _

private theorem eqToHom_comp_assoc_four_symm_app (F : LaxDistortedFunctor C D)
    (G : LaxDistortedFunctor D E) (H : LaxDistortedFunctor E K)
    (J : LaxDistortedFunctor K L) (X : C) :
    (eqToHom (laxDistortedFunctor_comp_assoc_four F G H J).symm).hom.app X =
      𝟙 (J.toFunctor.obj (H.toFunctor.obj (G.toFunctor.obj (F.toFunctor.obj X)))) := by
  rw [LaxDistortedFunctor.eqToHom_hom_app]; exact eqToHom_refl _ _

/-- **Theorem 4.1, Clause (4b, 4-fold horizontal associativity)**: paper's 4-fold horizontal
associativity `(ψ * φ) * (η * θ) = (ψ * (φ * η)) * θ` (`T1.tex:672`) in diagrammatic order,
transported along `laxDistortedFunctor_comp_assoc_four`. -/
theorem strictTwoCat_clause4_assoc_four {F₀ F₁ : LaxDistortedFunctor C D}
    {G₀ G₁ : LaxDistortedFunctor D E} {H₀ H₁ : LaxDistortedFunctor E K}
    {J₀ J₁ : LaxDistortedFunctor K L}
    (θ : F₀ ⟶ F₁) (η : G₀ ⟶ G₁) (φ : H₀ ⟶ H₁) (ψ : J₀ ⟶ J₁) :
    eqToHom (laxDistortedFunctor_comp_assoc_four F₀ G₀ H₀ J₀).symm ≫
        LaxDistortedFunctor.Hom.hcomp
          (LaxDistortedFunctor.Hom.hcomp θ η)
          (LaxDistortedFunctor.Hom.hcomp φ ψ) ≫
        eqToHom (laxDistortedFunctor_comp_assoc_four F₁ G₁ H₁ J₁) =
      LaxDistortedFunctor.Hom.hcomp θ
        (LaxDistortedFunctor.Hom.hcomp (LaxDistortedFunctor.Hom.hcomp η φ) ψ) := by
  apply LaxDistortedFunctor.hom_ext_app; intro X
  rw [LaxDistortedFunctor.comp_hom_app, LaxDistortedFunctor.comp_hom_app,
    eqToHom_comp_assoc_four_symm_app, eqToHom_comp_assoc_four_app]
  simp [Category.assoc]

/-- **Theorem 4.1, Clause (4c, corrected strict horizontal left unitality)**: horizontal
composition on the left with `𝟙 (LaxDistortedFunctor.id C)` (paper's `θ * Id_{Id_C}`) equals `θ`
along `laxDistortedFunctor_id_comp`. -/
theorem strictTwoCat_clause4_unit_left {F₀ F₁ : LaxDistortedFunctor C D} (θ : F₀ ⟶ F₁) :
    eqToHom (laxDistortedFunctor_id_comp F₀).symm ≫
        LaxDistortedFunctor.Hom.hcomp (𝟙 (LaxDistortedFunctor.id C)) θ ≫
        eqToHom (laxDistortedFunctor_id_comp F₁) =
      θ := by
  apply LaxDistortedFunctor.hom_ext_app; intro X
  rw [LaxDistortedFunctor.comp_hom_app, LaxDistortedFunctor.comp_hom_app,
    eqToHom_id_comp_symm_app, eqToHom_id_comp_app]
  simp

/-- **Theorem 4.1, Clause (4d, corrected strict horizontal right unitality)**: horizontal
composition on the right with `𝟙 (LaxDistortedFunctor.id D)` (paper's `Id_{Id_D} * θ`) equals `θ`
along `laxDistortedFunctor_comp_id`. -/
theorem strictTwoCat_clause4_unit_right {F₀ F₁ : LaxDistortedFunctor C D} (θ : F₀ ⟶ F₁) :
    eqToHom (laxDistortedFunctor_comp_id F₀).symm ≫
        LaxDistortedFunctor.Hom.hcomp θ (𝟙 (LaxDistortedFunctor.id D)) ≫
        eqToHom (laxDistortedFunctor_comp_id F₁) =
      θ := by
  apply LaxDistortedFunctor.hom_ext_app; intro X
  rw [LaxDistortedFunctor.comp_hom_app, LaxDistortedFunctor.comp_hom_app,
    eqToHom_comp_id_symm_app, eqToHom_comp_id_app]
  simp

/-- **Theorem 4.1, Clause (4e, whiskering component formula, `T1.tex:729`)**:
`(Id_G * θ)_X = G(θ_X)` (diagrammatically `hcomp θ (𝟙 G)` at `X`). -/
theorem strictTwoCat_clause4_whisker_left_app {F₀ F₁ : LaxDistortedFunctor C D}
    (θ : F₀ ⟶ F₁) (G : LaxDistortedFunctor D E) (X : C) :
    (LaxDistortedFunctor.Hom.hcomp θ (𝟙 G)).hom.app X = G.map (θ.hom.app X) := by
  simp

/-- **Theorem 4.1, Clause (4f, whiskering component formula, `T1.tex:733`)**:
`(φ * Id_F)_X = φ_{FX}` (diagrammatically `hcomp (𝟙 F) φ` at `X`). -/
theorem strictTwoCat_clause4_whisker_right_app (F : LaxDistortedFunctor C D)
    {G₀ G₁ : LaxDistortedFunctor D E} (φ : G₀ ⟶ G₁) (X : C) :
    (LaxDistortedFunctor.Hom.hcomp (𝟙 F) φ).hom.app X = φ.hom.app (F.obj X) := by
  simp

/-- **Theorem 4.1, Clause (5, strict interchange law, `T1.tex:680`)**:
for composable `2`-cells `η : F₀ ⟶ F₁`, `θ : F₁ ⟶ F₂`, `φ : G₀ ⟶ G₁`, `ψ : G₁ ⟶ G₂`,
`hcomp (η ≫ θ) (φ ≫ ψ) = hcomp η φ ≫ hcomp θ ψ` holds strictly. -/
@[reassoc]
theorem strictTwoCat_clause5_interchange {F₀ F₁ F₂ : LaxDistortedFunctor C D}
    {G₀ G₁ G₂ : LaxDistortedFunctor D E}
    (η : F₀ ⟶ F₁) (θ : F₁ ⟶ F₂) (φ : G₀ ⟶ G₁) (ψ : G₁ ⟶ G₂) :
    LaxDistortedFunctor.Hom.hcomp (η ≫ θ) (φ ≫ ψ) =
      LaxDistortedFunctor.Hom.hcomp η φ ≫ LaxDistortedFunctor.Hom.hcomp θ ψ := by
  apply LaxDistortedFunctor.hom_ext_app; intro X
  simp only [LaxDistortedFunctor.Hom.hcomp_hom_app, LaxDistortedFunctor.comp_hom_app,
    Functor.map_comp, Category.assoc]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  congr 1
  exact (ψ.hom.naturality_assoc (η.hom.app X) (G₂.map (θ.hom.app X))).symm

/-- **Theorem 4.1, Clause (6, strictness of triple composition, `T1.tex:682-686`)**:
composite tensorators, composite unit laxators, and bundled `1`-cells satisfy strict
associativity on the nose. -/
theorem strictTwoCat_clause6_assoc (F : LaxDistortedFunctor C D)
    (G : LaxDistortedFunctor D E) (H : LaxDistortedFunctor E K) :
    (∀ X Y : C, ((F.comp G).comp H).μ X Y = (F.comp (G.comp H)).μ X Y) ∧
      ((F.comp G).comp H).ε = (F.comp (G.comp H)).ε ∧
      (F.comp G).comp H = F.comp (G.comp H) :=
  ⟨fun X Y ↦ strict_lax_assoc_tensor F G H X Y,
    strict_lax_assoc_unit F G H,
    laxDistortedFunctor_comp_assoc F G H⟩

end MainTheoremClauses

/-! ### Constructive Counterexample to `T1.tex:676` (`\Id_G * \theta = \theta = \theta * \Id_F`) -/

section HorizontalUnitErratum

/-- Object type of `NatAddIntCat`: objects are natural numbers `n : ℕ`, with additive monoidal
product `m + n` and integer-weighted endomorphisms on each `n`. -/
structure NatAddIntCat where
  /-- Underlying natural number grading. -/
  val : ℕ
  deriving DecidableEq

/-- Morphisms in `NatAddIntCat`: nonzero only when `m.val = n.val`, carrying an integer value
composed by addition. -/
@[ext]
structure NatAddIntHom (m n : NatAddIntCat) where
  /-- Equality of the source and target natural numbers. -/
  eq : m.val = n.val
  /-- Integer weight of the morphism. -/
  val : ℤ

instance instCategoryNatAddIntCat : Category.{0, 0} NatAddIntCat where
  Hom := NatAddIntHom
  id _ := ⟨rfl, 0⟩
  comp f g := ⟨f.eq.trans g.eq, f.val + g.val⟩
  id_comp f := NatAddIntHom.ext (by simp)
  comp_id f := NatAddIntHom.ext (by simp)
  assoc f g h := NatAddIntHom.ext (Int.add_assoc f.val g.val h.val)

@[ext]
private theorem natAddInt_hom_ext {m n : NatAddIntCat} {f g : m ⟶ n} (h : f.val = g.val) :
    f = g :=
  NatAddIntHom.ext h

@[simp]
private theorem natAddIntHom_id_val (m : NatAddIntCat) : (𝟙 m : m ⟶ m).val = 0 := rfl

@[simp]
private theorem natAddIntHom_comp_val {m n k : NatAddIntCat} (f : m ⟶ n) (g : n ⟶ k) :
    (f ≫ g).val = f.val + g.val := rfl

instance instMonoidalCategoryNatAddIntCat : MonoidalCategory.{0} NatAddIntCat where
  tensorObj m n := ⟨m.val + n.val⟩
  whiskerLeft m {_ _} f := ⟨congrArg (m.val + ·) f.eq, f.val⟩
  whiskerRight {_ _} f n := ⟨congrArg (· + n.val) f.eq, f.val⟩
  tensorHom f g := ⟨congrArg₂ (· + ·) f.eq g.eq, f.val + g.val⟩
  tensorUnit := ⟨0⟩
  associator m n k :=
    { hom := ⟨Nat.add_assoc m.val n.val k.val, 0⟩
      inv := ⟨(Nat.add_assoc m.val n.val k.val).symm, 0⟩
      hom_inv_id := by ext1; simp
      inv_hom_id := by ext1; simp }
  leftUnitor m :=
    { hom := ⟨Nat.zero_add m.val, 0⟩
      inv := ⟨(Nat.zero_add m.val).symm, 0⟩
      hom_inv_id := by ext1; simp
      inv_hom_id := by ext1; simp }
  rightUnitor m :=
    { hom := ⟨Nat.add_zero m.val, 0⟩
      inv := ⟨(Nat.add_zero m.val).symm, 0⟩
      hom_inv_id := by ext1; simp
      inv_hom_id := by ext1; simp }
  tensorHom_def _ _ := by ext1; rfl
  id_tensorHom_id _ _ := by ext1; simp
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    ext1; dsimp; omega
  whiskerLeft_id _ _ := by ext1; rfl
  id_whiskerRight _ _ := by ext1; rfl
  associator_naturality _ _ _ := by ext1; simp [Int.add_assoc]
  leftUnitor_naturality _ := by ext1; simp
  rightUnitor_naturality _ := by ext1; simp
  pentagon _ _ _ _ := by ext1; simp
  triangle _ _ := by ext1; simp

@[simp]
private theorem natAddInt_tensorHom_val {m₁ n₁ m₂ n₂ : NatAddIntCat} (f : m₁ ⟶ n₁)
    (g : m₂ ⟶ n₂) : (f ⊗ₘ g).val = f.val + g.val := rfl

@[simp]
private theorem natAddInt_whiskerLeft_val (m : NatAddIntCat) {n₁ n₂ : NatAddIntCat}
    (f : n₁ ⟶ n₂) : (m ◁ f).val = f.val := rfl

@[simp]
private theorem natAddInt_whiskerRight_val {m₁ m₂ : NatAddIntCat} (f : m₁ ⟶ m₂)
    (n : NatAddIntCat) : (f ▷ n).val = f.val := rfl

@[simp]
private theorem natAddInt_associator_hom_val (m n k : NatAddIntCat) :
    (α_ m n k).hom.val = 0 := rfl

@[simp]
private theorem natAddInt_associator_inv_val (m n k : NatAddIntCat) :
    (α_ m n k).inv.val = 0 := rfl

@[simp]
private theorem natAddInt_leftUnitor_hom_val (m : NatAddIntCat) :
    (λ_ m).hom.val = 0 := rfl

@[simp]
private theorem natAddInt_leftUnitor_inv_val (m : NatAddIntCat) :
    (λ_ m).inv.val = 0 := rfl

@[simp]
private theorem natAddInt_rightUnitor_hom_val (m : NatAddIntCat) :
    (ρ_ m).hom.val = 0 := rfl

@[simp]
private theorem natAddInt_rightUnitor_inv_val (m : NatAddIntCat) :
    (ρ_ m).inv.val = 0 := rfl

instance instDistortedMonoidalCategoryNatAddIntCat :
    DistortedMonoidalCategory.{0} NatAddIntCat where
  unitDistortion := 𝟙 (𝟭 NatAddIntCat)
  distortion m n := ⟨Nat.add_comm m.val n.val, 0⟩
  distortion_naturality f g := by ext1; simp [Int.add_comm]
  distortion_tensorUnit_right _ := by ext1; simp
  distortion_tensorUnit_left _ := by ext1; simp
  unitDistortion_tensorUnit := by ext1; simp
  hexagon_left _ _ _ := by ext1; simp
  hexagon_right _ _ _ := by ext1; simp
  unitDistortion_tensor _ _ := by ext1; simp

@[simp]
private theorem natAddInt_unitDistortion_app_val (m : NatAddIntCat) :
    ((unitDistortion NatAddIntCat).app m).val = 0 := rfl

@[simp]
private theorem natAddInt_distortion_val (m n : NatAddIntCat) :
    (distortion m n).val = 0 := rfl

/-- Bundled `0`-cell `DistMon.of NatAddIntCat`. -/
@[expose]
def natAddIntDistMon : DistMon.{0, 0} := DistMon.of NatAddIntCat

private def natAddIntConstZeroFunctor : NatAddIntCat ⥤ NatAddIntCat where
  obj _ := ⟨0⟩
  map _ := 𝟙 (⟨0⟩ : NatAddIntCat)

private instance instLaxMonoidalNatAddIntConstZero : natAddIntConstZeroFunctor.LaxMonoidal where
  ε := 𝟙 (⟨0⟩ : NatAddIntCat)
  μ _ _ := 𝟙 (⟨0⟩ : NatAddIntCat)
  μ_natural_left _ _ := by ext1; simp [natAddIntConstZeroFunctor]
  μ_natural_right _ _ := by ext1; simp [natAddIntConstZeroFunctor]
  associativity _ _ _ := by ext1; simp [natAddIntConstZeroFunctor]
  left_unitality _ := by ext1; simp [natAddIntConstZeroFunctor]
  right_unitality _ := by ext1; simp [natAddIntConstZeroFunctor]

@[simp]
private theorem natAddIntConstZeroFunctor_ε :
    Functor.LaxMonoidal.ε natAddIntConstZeroFunctor = 𝟙 (⟨0⟩ : NatAddIntCat) := rfl

@[simp]
private theorem natAddIntConstZeroFunctor_μ (m n : NatAddIntCat) :
    Functor.LaxMonoidal.μ natAddIntConstZeroFunctor m n = 𝟙 (⟨0⟩ : NatAddIntCat) := rfl

private instance : IsLaxDistorted natAddIntConstZeroFunctor where
  map_unitDistortion _ := by ext1; rfl
  map_distortion _ _ := by ext1; rfl

/-- Constant `σ`-lax endofunctor at `⟨0⟩` on `NatAddIntCat`. -/
def natAddIntConstZero : LaxDistortedFunctor NatAddIntCat NatAddIntCat :=
  LaxDistortedFunctor.of natAddIntConstZeroFunctor

private def natAddIntScaleTwoFunctor : NatAddIntCat ⥤ NatAddIntCat where
  obj n := n
  map f := ⟨f.eq, 2 * f.val⟩
  map_id _ := by ext1; simp
  map_comp f g := by ext1; simp [Int.mul_add]

private instance instLaxMonoidalNatAddIntScaleTwo : natAddIntScaleTwoFunctor.LaxMonoidal where
  ε := 𝟙 (⟨0⟩ : NatAddIntCat)
  μ m n := 𝟙 (⟨m.val + n.val⟩ : NatAddIntCat)
  μ_natural_left _ _ := by ext1; simp [natAddIntScaleTwoFunctor]
  μ_natural_right _ _ := by ext1; simp [natAddIntScaleTwoFunctor]
  associativity _ _ _ := by ext1; simp [natAddIntScaleTwoFunctor]
  left_unitality _ := by ext1; simp [natAddIntScaleTwoFunctor]
  right_unitality _ := by ext1; simp [natAddIntScaleTwoFunctor]

@[simp]
private theorem natAddIntScaleTwoFunctor_ε :
    Functor.LaxMonoidal.ε natAddIntScaleTwoFunctor = 𝟙 (⟨0⟩ : NatAddIntCat) := rfl

@[simp]
private theorem natAddIntScaleTwoFunctor_μ (m n : NatAddIntCat) :
    Functor.LaxMonoidal.μ natAddIntScaleTwoFunctor m n = 𝟙 (⟨m.val + n.val⟩ : NatAddIntCat) := rfl

private instance : IsLaxDistorted natAddIntScaleTwoFunctor where
  map_unitDistortion _ := by ext1; rfl
  map_distortion _ _ := by ext1; rfl

/-- Identity-on-objects `σ`-lax endofunctor scaling morphism weights by `2` on `NatAddIntCat`. -/
def natAddIntScaleTwo : LaxDistortedFunctor NatAddIntCat NatAddIntCat :=
  LaxDistortedFunctor.of natAddIntScaleTwoFunctor

private def natAddIntDoubleObjFunctor : NatAddIntCat ⥤ NatAddIntCat where
  obj n := ⟨2 * n.val⟩
  map f := ⟨congrArg (2 * ·) f.eq, f.val⟩

private instance instLaxMonoidalNatAddIntDoubleObj : natAddIntDoubleObjFunctor.LaxMonoidal where
  ε := 𝟙 (⟨0⟩ : NatAddIntCat)
  μ m n := ⟨(Nat.mul_add 2 m.val n.val).symm, 0⟩
  μ_natural_left _ _ := by ext1; simp [natAddIntDoubleObjFunctor]
  μ_natural_right _ _ := by ext1; simp [natAddIntDoubleObjFunctor]
  associativity _ _ _ := by ext1; simp [natAddIntDoubleObjFunctor]
  left_unitality _ := by ext1; simp [natAddIntDoubleObjFunctor]
  right_unitality _ := by ext1; simp [natAddIntDoubleObjFunctor]

@[simp]
private theorem natAddIntDoubleObjFunctor_ε :
    Functor.LaxMonoidal.ε natAddIntDoubleObjFunctor = 𝟙 (⟨0⟩ : NatAddIntCat) := rfl

@[simp]
private theorem natAddIntDoubleObjFunctor_μ (m n : NatAddIntCat) :
    Functor.LaxMonoidal.μ natAddIntDoubleObjFunctor m n =
      ⟨(Nat.mul_add 2 m.val n.val).symm, 0⟩ := rfl

private instance : IsLaxDistorted natAddIntDoubleObjFunctor where
  map_unitDistortion _ := by ext1; rfl
  map_distortion _ _ := by ext1; rfl

/-- Degree-doubling `σ`-lax endofunctor `n ↦ 2 * n` on `NatAddIntCat`. -/
def natAddIntDoubleObj : LaxDistortedFunctor NatAddIntCat NatAddIntCat :=
  LaxDistortedFunctor.of natAddIntDoubleObjFunctor

/-- Monoidal endo-`2`-cell on `natAddIntConstZero` whose component at `n` has integer weight
`(n.val : ℤ)`. -/
def natAddIntGradeNatTrans : natAddIntConstZero ⟶ natAddIntConstZero where
  hom :=
    { app := fun n ↦ ⟨rfl, (n.val : ℤ)⟩
      naturality := fun {_ _} f ↦ by
        ext1
        rw [natAddIntHom_comp_val, natAddIntHom_comp_val, f.eq, Int.add_comm] }
  unit := by
    ext1
    rfl
  tensor m n := by
    ext1
    change (0 : ℤ) + ((m.val + n.val : ℕ) : ℤ) = ((m.val : ℤ) + (n.val : ℤ)) + 0
    omega

/-- Strict functor equality `natAddIntConstZero.comp natAddIntScaleTwo = natAddIntConstZero`. -/
theorem natAddIntConstZero_comp_scaleTwo :
    natAddIntConstZero.comp natAddIntScaleTwo = natAddIntConstZero := by
  apply LaxDistortedFunctor.ext_of_toFunctor_eq
  · refine Functor.ext (fun _ ↦ rfl) fun m n f ↦ ?_
    ext1
    rfl
  · refine heq_of_eq ?_; ext1; rfl
  · intro m n; refine heq_of_eq ?_; ext1; rfl

/-- Strict functor equality `natAddIntDoubleObj.comp natAddIntConstZero = natAddIntConstZero`. -/
theorem natAddIntDoubleObj_comp_constZero :
    natAddIntDoubleObj.comp natAddIntConstZero = natAddIntConstZero := by
  apply LaxDistortedFunctor.ext_of_toFunctor_eq
  · refine Functor.ext (fun _ ↦ rfl) fun m n f ↦ ?_
    ext1; rfl
  · refine heq_of_eq ?_; ext1; rfl
  · intro m n; refine heq_of_eq ?_; ext1; rfl

private theorem natAddInt_eqToHom_val
    {F G : LaxDistortedFunctor NatAddIntCat NatAddIntCat}
    (h : F = G) (X : NatAddIntCat) :
    ((eqToHom h).hom.app X).val = 0 := by
  subst h; rfl

/-- Refutation of the literal unqualified left-unit equation `Id_G * θ = θ` (`T1.tex:676`,
diagrammatically `hcomp θ (𝟙 G) = θ`): even when `F₀.comp G = F₀` and `F₁.comp G = F₁` strictly,
the transported horizontal composite `eqToHom h₀.symm ≫ hcomp θ (𝟙 G) ≫ eqToHom h₁` need not
equal `θ` (and `hcomp θ (𝟙 G)` is not `HEq` to `θ`). -/
theorem exists_hcomp_id_left_ne :
    ∃ (C D : DistMon.{0, 0}) (F₀ F₁ : LaxDistortedFunctor C D) (G : LaxDistortedFunctor D D)
      (θ : F₀ ⟶ F₁) (h₀ : F₀.comp G = F₀) (h₁ : F₁.comp G = F₁),
      eqToHom h₀.symm ≫ LaxDistortedFunctor.Hom.hcomp θ (𝟙 G) ≫ eqToHom h₁ ≠ θ ∧
        ¬ HEq (LaxDistortedFunctor.Hom.hcomp θ (𝟙 G)) θ := by
  refine ⟨⟨NatAddIntCat⟩, ⟨NatAddIntCat⟩, natAddIntConstZero, natAddIntConstZero,
    natAddIntScaleTwo, natAddIntGradeNatTrans, natAddIntConstZero_comp_scaleTwo,
    natAddIntConstZero_comp_scaleTwo, ?_, ?_⟩
  · intro hEq
    let x₁ : NatAddIntCat := ⟨1⟩
    have hVal : ((eqToHom natAddIntConstZero_comp_scaleTwo.symm ≫
        LaxDistortedFunctor.Hom.hcomp natAddIntGradeNatTrans (𝟙 natAddIntScaleTwo) ≫
        eqToHom natAddIntConstZero_comp_scaleTwo).hom.app x₁).val =
        (natAddIntGradeNatTrans.hom.app x₁).val :=
      congrArg (fun α ↦ (α.hom.app x₁).val) hEq
    rw [LaxDistortedFunctor.comp_hom_app, LaxDistortedFunctor.comp_hom_app,
      natAddIntHom_comp_val, natAddIntHom_comp_val,
      natAddInt_eqToHom_val, natAddInt_eqToHom_val,
      LaxDistortedFunctor.Hom.hcomp_hom_app, natAddIntHom_comp_val] at hVal
    change 0 + ((0 + 2 * (1 : ℤ)) + 0) = (1 : ℤ) at hVal
    omega
  · intro hHeq
    let x₁ : NatAddIntCat := ⟨1⟩
    have hEq : eqToHom natAddIntConstZero_comp_scaleTwo.symm ≫
        LaxDistortedFunctor.Hom.hcomp natAddIntGradeNatTrans (𝟙 natAddIntScaleTwo) ≫
        eqToHom natAddIntConstZero_comp_scaleTwo = natAddIntGradeNatTrans := by
      have : ∀ {A : LaxDistortedFunctor NatAddIntCat NatAddIntCat}
          (h : A = natAddIntConstZero) (α : A ⟶ A),
          HEq α natAddIntGradeNatTrans →
          eqToHom h.symm ≫ α ≫ eqToHom h = natAddIntGradeNatTrans := by
        intro A h α hA
        subst h
        simpa using eq_of_heq hA
      exact this natAddIntConstZero_comp_scaleTwo _ hHeq
    have hVal : ((eqToHom natAddIntConstZero_comp_scaleTwo.symm ≫
        LaxDistortedFunctor.Hom.hcomp natAddIntGradeNatTrans (𝟙 natAddIntScaleTwo) ≫
        eqToHom natAddIntConstZero_comp_scaleTwo).hom.app x₁).val =
        (natAddIntGradeNatTrans.hom.app x₁).val :=
      congrArg (fun α ↦ (α.hom.app x₁).val) hEq
    rw [LaxDistortedFunctor.comp_hom_app, LaxDistortedFunctor.comp_hom_app,
      natAddIntHom_comp_val, natAddIntHom_comp_val,
      natAddInt_eqToHom_val, natAddInt_eqToHom_val,
      LaxDistortedFunctor.Hom.hcomp_hom_app, natAddIntHom_comp_val] at hVal
    change 0 + ((0 + 2 * (1 : ℤ)) + 0) = (1 : ℤ) at hVal
    omega

/-- Refutation of the literal unqualified right-unit equation `φ * Id_F = φ` (`T1.tex:676`,
diagrammatically `hcomp (𝟙 F) φ = φ`): even when `F.comp G₀ = G₀` and `F.comp G₁ = G₁` strictly,
the transported horizontal composite `eqToHom h₀.symm ≫ hcomp (𝟙 F) φ ≫ eqToHom h₁` need not
equal `φ` (and `hcomp (𝟙 F) φ` is not `HEq` to `φ`). -/
theorem exists_hcomp_id_right_ne :
    ∃ (C D : DistMon.{0, 0}) (F : LaxDistortedFunctor C C) (G₀ G₁ : LaxDistortedFunctor C D)
      (φ : G₀ ⟶ G₁) (h₀ : F.comp G₀ = G₀) (h₁ : F.comp G₁ = G₁),
      eqToHom h₀.symm ≫ LaxDistortedFunctor.Hom.hcomp (𝟙 F) φ ≫ eqToHom h₁ ≠ φ ∧
        ¬ HEq (LaxDistortedFunctor.Hom.hcomp (𝟙 F) φ) φ := by
  refine ⟨⟨NatAddIntCat⟩, ⟨NatAddIntCat⟩, natAddIntDoubleObj, natAddIntConstZero,
    natAddIntConstZero, natAddIntGradeNatTrans, natAddIntDoubleObj_comp_constZero,
    natAddIntDoubleObj_comp_constZero, ?_, ?_⟩
  · intro hEq
    let x₁ : NatAddIntCat := ⟨1⟩
    have hVal : ((eqToHom natAddIntDoubleObj_comp_constZero.symm ≫
        LaxDistortedFunctor.Hom.hcomp (𝟙 natAddIntDoubleObj) natAddIntGradeNatTrans ≫
        eqToHom natAddIntDoubleObj_comp_constZero).hom.app x₁).val =
        (natAddIntGradeNatTrans.hom.app x₁).val :=
      congrArg (fun α ↦ (α.hom.app x₁).val) hEq
    rw [LaxDistortedFunctor.comp_hom_app, LaxDistortedFunctor.comp_hom_app,
      natAddIntHom_comp_val, natAddIntHom_comp_val,
      natAddInt_eqToHom_val, natAddInt_eqToHom_val,
      LaxDistortedFunctor.Hom.hcomp_hom_app, natAddIntHom_comp_val] at hVal
    change 0 + ((((2 * 1 : ℕ) : ℤ) + 0) + 0) = (1 : ℤ) at hVal
    omega
  · intro hHeq
    let x₁ : NatAddIntCat := ⟨1⟩
    have hEq : eqToHom natAddIntDoubleObj_comp_constZero.symm ≫
        LaxDistortedFunctor.Hom.hcomp (𝟙 natAddIntDoubleObj) natAddIntGradeNatTrans ≫
        eqToHom natAddIntDoubleObj_comp_constZero = natAddIntGradeNatTrans := by
      have : ∀ {A : LaxDistortedFunctor NatAddIntCat NatAddIntCat}
          (h : A = natAddIntConstZero) (α : A ⟶ A),
          HEq α natAddIntGradeNatTrans →
          eqToHom h.symm ≫ α ≫ eqToHom h = natAddIntGradeNatTrans := by
        intro A h α hA
        subst h
        simpa using eq_of_heq hA
      exact this natAddIntDoubleObj_comp_constZero _ hHeq
    have hVal : ((eqToHom natAddIntDoubleObj_comp_constZero.symm ≫
        LaxDistortedFunctor.Hom.hcomp (𝟙 natAddIntDoubleObj) natAddIntGradeNatTrans ≫
        eqToHom natAddIntDoubleObj_comp_constZero).hom.app x₁).val =
        (natAddIntGradeNatTrans.hom.app x₁).val :=
      congrArg (fun α ↦ (α.hom.app x₁).val) hEq
    rw [LaxDistortedFunctor.comp_hom_app, LaxDistortedFunctor.comp_hom_app,
      natAddIntHom_comp_val, natAddIntHom_comp_val,
      natAddInt_eqToHom_val, natAddInt_eqToHom_val,
      LaxDistortedFunctor.Hom.hcomp_hom_app, natAddIntHom_comp_val] at hVal
    change 0 + ((((2 * 1 : ℕ) : ℤ) + 0) + 0) = (1 : ℤ) at hVal
    omega

end HorizontalUnitErratum

end Papers.arxiv_2511_17544
