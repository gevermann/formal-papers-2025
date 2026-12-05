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

public import Papers.arxiv_2511_17544.TwoMonadFunctor

/-!
# Coherence Slices for `T_σ`-Pseudo-Algebras

This module extracts componentwise coherence equations from the unit triangle axioms
(`unit_left_coherence`, `unit_right_coherence`) and associativity pentagon (`assoc_coherence`) of
an arbitrary `T_σ`-pseudo-algebra `A : tsigmaTwoMonad.{u}.PseudoAlgebra`. These slices provide
the algebraic identities used in `Papers.arxiv_2511_17544.TwoMonadPresentation` to unpack a
distorted monoidal category on `A.carrier` and construct the roundtrip natural isomorphism
(`Proposition 6.1`, `T1.tex:1077-1092`).

## Main declarations

* `Papers.arxiv_2511_17544.actFunctor`,
  `Papers.arxiv_2511_17544.ηIso`,
  `Papers.arxiv_2511_17544.μIso`: typed functor and natural-isomorphism projections of
  `A.act`, `A.unit`, and `A.mul`.
* `Papers.arxiv_2511_17544.unit_left_app`,
  `Papers.arxiv_2511_17544.μIso_hom_of`,
  `Papers.arxiv_2511_17544.μIso_inv_of`: componentwise left unit triangle slices.
* `Papers.arxiv_2511_17544.unit_right_tensorUnit`,
  `Papers.arxiv_2511_17544.unit_right_of_tensor_of`: componentwise right unit triangle slices.
* `Papers.arxiv_2511_17544.assoc_mul_tensor`: componentwise associativity pentagon slice on
  binary tensors.

## Source correspondence

`T1.tex`, Section 6.1 (`\label{sec:2monad-presentation}`,
`T1.tex:1077-1092`), Proposition 6.1: algebraic triangle and
pentagon slices for unpacking a `T_σ`-pseudo-algebra into a distorted monoidal category.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_17544

open CategoryTheory Category MonoidalCategory

universe u

section CoherenceSlices

private lemma eq_inv_of_hom_comp_eq_id {C : Type*} [Category C] {X Y : C} (e : X ≅ Y)
    {f : Y ⟶ X} (h : e.hom ≫ f = 𝟙 X) : f = e.inv := by
  rw [← Category.id_comp f, ← e.inv_hom_id, Category.assoc, h, Category.comp_id]

/-- Underlying action functor `FreeDistorted A.carrier ⥤ A.carrier` of `A`. -/
@[expose]
noncomputable def actFunctor (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    FreeDistorted A.carrier ⥤ A.carrier :=
  A.act.toFunctor

/-- Unit natural isomorphism `𝟭 A.carrier ≅ etaFunctor A.carrier ⋙ actFunctor A`. -/
@[expose]
noncomputable def ηIso (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    𝟭 A.carrier ≅ etaFunctor A.carrier ⋙ actFunctor A :=
  Cat.Hom.toNatIso A.unit

/-- Multiplication natural isomorphism
`mapFunctor (actFunctor A) ⋙ actFunctor A ≅ muFunctor A.carrier ⋙ actFunctor A`. -/
@[expose]
noncomputable def μIso (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    mapFunctor (actFunctor A) ⋙ actFunctor A ≅ muFunctor A.carrier ⋙ actFunctor A :=
  Cat.Hom.toNatIso A.mul

private lemma heq_comp_eqToHom_comp {E : Type*} [Category E] {a b c d : E}
    {f : a ⟶ b} (p : b = c) {g : c ⟶ d} {a' b' c' : E} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (ha : a = a') (hb : b = b') (hd : d = c') (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ eqToHom p ≫ g) (f' ≫ g') := by
  subst p ha hb hd; rw [eqToHom_refl, Category.id_comp, eq_of_heq hf, eq_of_heq hg]

private lemma heq_comp_eqToHom_id_left {E : Type*} [Category E] {a b c d : E}
    {f : a ⟶ b} (p : b = c) {g : c ⟶ d} {x y : E} {g' : x ⟶ y}
    (hab : a = b) (hx : a = x) (hd : d = y)
    (hf : HEq f (𝟙 a)) (hg : HEq g g') : HEq (f ≫ eqToHom p ≫ g) g' := by
  subst p hab hx hd
  rw [eq_of_heq hf, eq_of_heq hg, eqToHom_refl, Category.id_comp, Category.id_comp]

private lemma cat_hom₂_strip5_app {C D : Cat.{u, u}}
    {F₀ F₁ F₂ F₃ F₄ : C ⟶ D}
    (p₁ : F₀ = F₁) (α : F₁ ⟶ F₂) (p₂ : F₂ = F₃) (β : F₃ ⟶ F₄) (p₃ : F₄ = F₀) (X : C)
    (hcomp : eqToHom p₁ ≫ α ≫ eqToHom p₂ ≫ β ≫ eqToHom p₃ = 𝟙 F₀)
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (ha : F₁.toFunctor.obj X = a) (hb : F₂.toFunctor.obj X = b) (hc : F₄.toFunctor.obj X = c)
    (hf : HEq (α.toNatTrans.app X) f) (hg : HEq (β.toNatTrans.app X) g) :
    HEq (f ≫ g) (𝟙 (F₀.toFunctor.obj X)) := by
  subst p₁ p₂ p₃ ha hb hc
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hcomp
  have happ := congrArg (fun (η : F₄ ⟶ F₄) ↦ η.toNatTrans.app X) hcomp
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.id_app] at happ
  rw [← eq_of_heq hf, ← eq_of_heq hg]
  exact heq_of_eq happ

private lemma cat_hom₂_strip5_mid_app {C D : Cat.{u, u}}
    {F₀ F₁ F₂ F₃ F₄ : C ⟶ D}
    (p₁ : F₀ = F₁) (α : F₁ ⟶ F₂) (p₂ : F₂ = F₃) (β : F₃ ⟶ F₄) (p₃ : F₄ = F₀) (X : C)
    (hcomp : eqToHom p₁ ≫ α ≫ eqToHom p₂ ≫ β ≫ eqToHom p₃ = 𝟙 F₀)
    {a b₁ b₂ c : D} {f : a ⟶ b₁} (p : b₁ = b₂) {g : b₂ ⟶ c}
    (ha : F₁.toFunctor.obj X = a) (hb₁ : F₂.toFunctor.obj X = b₁)
    (hb₂ : F₃.toFunctor.obj X = b₂) (hc : F₄.toFunctor.obj X = c)
    (hf : HEq (α.toNatTrans.app X) f) (hg : HEq (β.toNatTrans.app X) g) :
    HEq (f ≫ eqToHom p ≫ g) (𝟙 (F₀.toFunctor.obj X)) := by
  subst p₁ p₂ p₃ ha hb₁ hb₂ hc
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hcomp
  have happ := congrArg (fun (η : F₄ ⟶ F₄) ↦ η.toNatTrans.app X) hcomp
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.id_app] at happ
  rw [eqToHom_refl, Category.id_comp, ← eq_of_heq hf, ← eq_of_heq hg]
  exact heq_of_eq happ

private lemma cat_hom₂_assoc_strip_app {C D : Cat.{u, u}}
    {L₀ L₁ L₂ L₃ G₁ G₂ G₃ G₄ : C ⟶ D}
    (α₁ : L₀ ⟶ L₁) (q₁ : L₁ = L₂) (α₂ : L₂ ⟶ L₃)
    (r₁ : L₀ = G₁) (β₁ : G₁ ⟶ G₂) (r₂ : G₂ = G₃) (β₂ : G₃ ⟶ G₄) (r₃ : G₄ = L₃) (X : C)
    (hcomp : α₁ ≫ eqToHom q₁ ≫ α₂ = eqToHom r₁ ≫ β₁ ≫ eqToHom r₂ ≫ β₂ ≫ eqToHom r₃)
    {a₁ m₁ m₂ c₁ : D} {f₁ : a₁ ⟶ m₁} (pL : m₁ = m₂) {f₂ : m₂ ⟶ c₁}
    {a₂ n₁ n₂ c₂ : D} {g₁ : a₂ ⟶ n₁} (pR : n₁ = n₂) {g₂ : n₂ ⟶ c₂}
    (ha₁ : L₀.toFunctor.obj X = a₁) (hm₁ : L₁.toFunctor.obj X = m₁)
    (hm₂ : L₂.toFunctor.obj X = m₂) (hc₁ : L₃.toFunctor.obj X = c₁)
    (ha₂ : G₁.toFunctor.obj X = a₂) (hn₁ : G₂.toFunctor.obj X = n₁)
    (hn₂ : G₃.toFunctor.obj X = n₂) (hc₂ : G₄.toFunctor.obj X = c₂)
    (hf₁ : HEq (α₁.toNatTrans.app X) f₁) (hf₂ : HEq (α₂.toNatTrans.app X) f₂)
    (hg₁ : HEq (β₁.toNatTrans.app X) g₁) (hg₂ : HEq (β₂.toNatTrans.app X) g₂) :
    HEq (f₁ ≫ eqToHom pL ≫ f₂) (g₁ ≫ eqToHom pR ≫ g₂) := by
  subst q₁ r₁ r₂ r₃ ha₁ hm₁ hm₂ hc₁ ha₂ hn₁ hn₂ hc₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hcomp
  have happ := congrArg (fun (η : L₀ ⟶ G₄) ↦ η.toNatTrans.app X) hcomp
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app] at happ
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp,
    ← eq_of_heq hf₁, ← eq_of_heq hf₂, ← eq_of_heq hg₁, ← eq_of_heq hg₂]
  exact heq_of_eq happ

private lemma unit_left_app_aux (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (W : FreeDistorted A.carrier) :
    HEq ((ηIso A).hom.app ((actFunctor A).obj W) ≫ (μIso A).hom.app (FreeDistorted.of W))
      (𝟙 ((actFunctor A).obj W)) := by
  refine cat_hom₂_strip5_app _ _ _ _ _ W A.unit_left_coherence rfl rfl rfl ?_ ?_
  · erw [Cat.whiskerLeft_app]
  · erw [Cat.whiskerLeft_app]; rfl

/-- Left unit triangle slice `(ηIso A).hom.app (act W) ≫ (μIso A).hom.app (of W) = 𝟙 (act W)`. -/
theorem unit_left_app (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (W : FreeDistorted A.carrier) :
    (ηIso A).hom.app ((actFunctor A).obj W) ≫ (μIso A).hom.app (FreeDistorted.of W) =
      𝟙 ((actFunctor A).obj W) :=
  eq_of_heq (unit_left_app_aux A W)

/-- Componentwise identification `(μIso A).hom.app (of W) = (ηIso A).inv.app (act W)`. -/
theorem μIso_hom_of (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (W : FreeDistorted A.carrier) :
    (μIso A).hom.app (FreeDistorted.of W) = (ηIso A).inv.app ((actFunctor A).obj W) :=
  eq_inv_of_hom_comp_eq_id ((ηIso A).app ((actFunctor A).obj W)) (unit_left_app A W)

/-- Componentwise identification `(μIso A).inv.app (of W) = (ηIso A).hom.app (act W)`. -/
theorem μIso_inv_of (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (W : FreeDistorted A.carrier) :
    (μIso A).inv.app (FreeDistorted.of W) = (ηIso A).hom.app ((actFunctor A).obj W) := by
  have h1 := congrArg (· ≫ (μIso A).inv.app (FreeDistorted.of W)) (unit_left_app A W)
  erw [Category.assoc, (μIso A).hom_inv_id_app (FreeDistorted.of W), Category.comp_id,
    Category.id_comp] at h1
  exact h1.symm

private lemma unit_right_app_aux (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (W : FreeDistorted A.carrier)
    (p : (actFunctor A).obj ((mapFunctor (etaFunctor A.carrier ⋙ actFunctor A)).obj W) =
      (actFunctor A).obj
        ((mapFunctor (actFunctor A)).obj ((mapFunctor (etaFunctor A.carrier)).obj W))) :
    HEq ((actFunctor A).map ((mapNatTrans (ηIso A).hom).app W) ≫
          eqToHom p ≫
          (μIso A).hom.app ((mapFunctor (etaFunctor A.carrier)).obj W))
      (𝟙 ((actFunctor A).obj W)) := by
  refine cat_hom₂_strip5_mid_app _ _ _ _ _ W A.unit_right_coherence p rfl rfl rfl rfl ?_ ?_
  · erw [Cat.whiskerRight_app]; rfl
  · erw [Cat.whiskerLeft_app]; rfl

/-- Right unit triangle slice at the formal tensor unit `𝟙_ (FreeDistorted A.carrier)`. -/
theorem unit_right_tensorUnit (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    (μIso A).hom.app (𝟙_ (FreeDistorted (FreeDistorted A.carrier))) =
      𝟙 ((actFunctor A).obj (𝟙_ (FreeDistorted A.carrier))) := by
  have h := unit_right_app_aux A (𝟙_ (FreeDistorted A.carrier)) rfl
  have hL :
      HEq ((actFunctor A).map ((mapNatTrans (ηIso A).hom).app (𝟙_ (FreeDistorted A.carrier))) ≫
            eqToHom (rfl :
              (actFunctor A).obj ((mapFunctor (etaFunctor A.carrier ⋙ actFunctor A)).obj
                (𝟙_ (FreeDistorted A.carrier))) = _) ≫
            (μIso A).hom.app
              ((mapFunctor (etaFunctor A.carrier)).obj (𝟙_ (FreeDistorted A.carrier))))
        ((μIso A).hom.app (𝟙_ (FreeDistorted (FreeDistorted A.carrier)))) := by
    refine heq_comp_eqToHom_id_left _ rfl rfl rfl ?_ HEq.rfl
    erw [mapNatTrans_app_tensorUnit, (actFunctor A).map_id]
    rfl
  exact eq_of_heq (hL.symm.trans h)

/-- Right unit triangle slice at a tensor of generators `of X ⊗ of Y`. -/
theorem unit_right_of_tensor_of (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (X Y : A.carrier) :
    (actFunctor A).map
        (FreeDistorted.homMk (FreeDistorted.HomRaw.ofHom ((ηIso A).hom.app X)) ⊗ₘ
          FreeDistorted.homMk (FreeDistorted.HomRaw.ofHom ((ηIso A).hom.app Y))) ≫
      (μIso A).hom.app (FreeDistorted.of (FreeDistorted.of X) ⊗
        FreeDistorted.of (FreeDistorted.of Y)) =
      𝟙 ((actFunctor A).obj (FreeDistorted.of X ⊗ FreeDistorted.of Y)) := by
  have h := unit_right_app_aux A (FreeDistorted.of X ⊗ FreeDistorted.of Y) rfl
  have hL :
      HEq ((actFunctor A).map
              ((mapNatTrans (ηIso A).hom).app (FreeDistorted.of X ⊗ FreeDistorted.of Y)) ≫
            eqToHom (rfl :
              (actFunctor A).obj ((mapFunctor (etaFunctor A.carrier ⋙ actFunctor A)).obj
                (FreeDistorted.of X ⊗ FreeDistorted.of Y)) = _) ≫
            (μIso A).hom.app
              ((mapFunctor (etaFunctor A.carrier)).obj
                (FreeDistorted.of X ⊗ FreeDistorted.of Y)))
        ((actFunctor A).map
            (FreeDistorted.homMk (FreeDistorted.HomRaw.ofHom ((ηIso A).hom.app X)) ⊗ₘ
              FreeDistorted.homMk (FreeDistorted.HomRaw.ofHom ((ηIso A).hom.app Y))) ≫
          (μIso A).hom.app (FreeDistorted.of (FreeDistorted.of X) ⊗
            FreeDistorted.of (FreeDistorted.of Y))) := by
    refine heq_comp_eqToHom_comp _ rfl rfl rfl ?_ HEq.rfl
    erw [mapNatTrans_app_tensor, mapNatTrans_app_of, mapNatTrans_app_of]
    rfl
  exact eq_of_heq (hL.symm.trans h)

private lemma assoc_mul_aux (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (Z : FreeDistorted (FreeDistorted (FreeDistorted A.carrier)))
    (pL : (actFunctor A).obj ((muFunctor A.carrier).obj
        ((mapFunctor (mapFunctor (actFunctor A))).obj Z)) =
      (actFunctor A).obj ((mapFunctor (actFunctor A)).obj
        ((muFunctor (FreeDistorted A.carrier)).obj Z)))
    (pR : (actFunctor A).obj ((mapFunctor (muFunctor A.carrier ⋙ actFunctor A)).obj Z) =
      (actFunctor A).obj ((mapFunctor (actFunctor A)).obj
        ((mapFunctor (muFunctor A.carrier)).obj Z))) :
    HEq ((μIso A).hom.app ((mapFunctor (mapFunctor (actFunctor A))).obj Z) ≫
          eqToHom pL ≫
          (μIso A).hom.app ((muFunctor (FreeDistorted A.carrier)).obj Z))
      ((actFunctor A).map ((mapNatTrans (μIso A).hom).app Z) ≫
        eqToHom pR ≫
        (μIso A).hom.app ((mapFunctor (muFunctor A.carrier)).obj Z)) := by
  refine cat_hom₂_assoc_strip_app _ _ _ _ _ _ _ _ Z A.assoc_coherence pL pR
    rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · erw [Cat.whiskerLeft_app]; rfl
  · erw [Cat.whiskerLeft_app]; rfl
  · erw [Cat.whiskerRight_app]; rfl
  · erw [Cat.whiskerLeft_app]; rfl

/-- Associativity pentagon slice on a binary formal tensor `of Z₁ ⊗ of Z₂`. -/
theorem assoc_mul_tensor (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (Z₁ Z₂ : FreeDistorted (FreeDistorted A.carrier)) :
    (μIso A).hom.app
        (FreeDistorted.of ((mapFunctor (actFunctor A)).obj Z₁) ⊗
          FreeDistorted.of ((mapFunctor (actFunctor A)).obj Z₂)) ≫
      (μIso A).hom.app (Z₁ ⊗ Z₂) =
    (actFunctor A).map
        (FreeDistorted.homMk (FreeDistorted.HomRaw.ofHom ((μIso A).hom.app Z₁)) ⊗ₘ
          FreeDistorted.homMk (FreeDistorted.HomRaw.ofHom ((μIso A).hom.app Z₂))) ≫
      (μIso A).hom.app
        (FreeDistorted.of ((muFunctor A.carrier).obj Z₁) ⊗
          FreeDistorted.of ((muFunctor A.carrier).obj Z₂)) := by
  have h := assoc_mul_aux A (FreeDistorted.of Z₁ ⊗ FreeDistorted.of Z₂) rfl rfl
  have hL :
      HEq ((μIso A).hom.app ((mapFunctor (mapFunctor (actFunctor A))).obj
              (FreeDistorted.of Z₁ ⊗ FreeDistorted.of Z₂)) ≫
            eqToHom (rfl :
              (actFunctor A).obj ((muFunctor A.carrier).obj
                ((mapFunctor (mapFunctor (actFunctor A))).obj
                  (FreeDistorted.of Z₁ ⊗ FreeDistorted.of Z₂))) = _) ≫
            (μIso A).hom.app ((muFunctor (FreeDistorted A.carrier)).obj
              (FreeDistorted.of Z₁ ⊗ FreeDistorted.of Z₂)))
        ((μIso A).hom.app
            (FreeDistorted.of ((mapFunctor (actFunctor A)).obj Z₁) ⊗
              FreeDistorted.of ((mapFunctor (actFunctor A)).obj Z₂)) ≫
          (μIso A).hom.app (Z₁ ⊗ Z₂)) :=
    heq_comp_eqToHom_comp _ rfl rfl rfl HEq.rfl HEq.rfl
  have hR :
      HEq ((actFunctor A).map
              ((mapNatTrans (μIso A).hom).app (FreeDistorted.of Z₁ ⊗ FreeDistorted.of Z₂)) ≫
            eqToHom (rfl :
              (actFunctor A).obj ((mapFunctor (muFunctor A.carrier ⋙ actFunctor A)).obj
                (FreeDistorted.of Z₁ ⊗ FreeDistorted.of Z₂)) = _) ≫
            (μIso A).hom.app
              ((mapFunctor (muFunctor A.carrier)).obj
                (FreeDistorted.of Z₁ ⊗ FreeDistorted.of Z₂)))
        ((actFunctor A).map
            (FreeDistorted.homMk (FreeDistorted.HomRaw.ofHom ((μIso A).hom.app Z₁)) ⊗ₘ
              FreeDistorted.homMk (FreeDistorted.HomRaw.ofHom ((μIso A).hom.app Z₂))) ≫
          (μIso A).hom.app
            (FreeDistorted.of ((muFunctor A.carrier).obj Z₁) ⊗
              FreeDistorted.of ((muFunctor A.carrier).obj Z₂))) := by
    refine heq_comp_eqToHom_comp _ rfl rfl rfl ?_ HEq.rfl
    erw [mapNatTrans_app_tensor, mapNatTrans_app_of, mapNatTrans_app_of]
    rfl
  exact eq_of_heq (hL.symm.trans (h.trans hR))

end CoherenceSlices

end Papers.arxiv_2511_17544
