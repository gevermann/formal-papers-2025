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

public import PaperLib.CategoryTheory.HigherDimensional.InternalEquivalence
public import Papers.arxiv_2511_17544.TwoMonadFunctor

/-!
# Local Equivalence of Hom-Categories for `distMonToPseudoAlgebra`

This module completes the local-equivalence half of Proposition 6.1
(`\label{prop:Tsigmaalgebras}`, `T1.tex:1077-1092`) of Joaquim Reizi Higuchi, *The Strict
2-Category Structure of Distorted Monoidal Categories* (`arXiv:2511.17544`), over standard Lean
axioms. It proves that for all `C D : DistMon.{u, u}`, the hom-functor induced by
`distMonToPseudoAlgebra` is an equivalence of categories between `LaxDistortedFunctor C D` and
`TwoMonad.LaxHom (distMonToPseudoAlgebraObj C) (distMonToPseudoAlgebraObj D)`.

## Main declarations

* `Papers.arxiv_2511_17544.laxHomToFunctor`,
  `Papers.arxiv_2511_17544.laxHomApp`: typed carrier projections for lax `T_σ`-morphisms
  between embedded distorted monoidal categories.
* `Papers.arxiv_2511_17544.pseudoAlgebraHomToDistMon`: extracts a `σ`-lax monoidal functor
  `C ⟶ D` from any lax `T_σ`-morphism
  `distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D`.
* `Papers.arxiv_2511_17544.laxHom₂ToDistMon`: extracts a monoidal `2`-cell from any
  `T_σ`-algebra `2`-cell.
* `Papers.arxiv_2511_17544.pseudoAlgebraHomCatEquiv`: equivalence of hom-categories
  `(C ⟶ D) ≌ (distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D)`.
* `Papers.arxiv_2511_17544.instIsLocalEquivalenceDistMonToPseudoAlgebra`:
  `Pseudofunctor.IsLocalEquivalence` instance for `distMonToPseudoAlgebra.{u}.toPseudofunctor`.

## Source correspondence

`T1.tex`, Section 6.1:

* Proposition 6.1 (`\label{prop:Tsigmaalgebras}`, `T1.tex:1077-1092`), equivalence of
  hom-categories (`1`-cells and `2`-cells): `pseudoAlgebraHomToDistMon`, `laxHom₂ToDistMon`,
  `pseudoAlgebraHomCatEquiv`, `instIsLocalEquivalenceDistMonToPseudoAlgebra`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_17544

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal DistortedMonoidalCategory
open CategoryTheory.Bicategory

universe u

section LocalEquivalence

variable {C D : DistMon.{u, u}}

/-- Underlying functor `C.carrier ⥤ D.carrier` of a lax `T_σ`-morphism between embedded
distorted monoidal categories. -/
@[expose]
def laxHomToFunctor
    (g : distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D) :
    C.carrier ⥤ D.carrier :=
  g.hom.toFunctor

/-- Component of the lax natural transformation `g.lax` evaluated on `W : FreeDistorted C`. -/
@[expose]
def laxHomApp
    (g : distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D)
    (W : FreeDistorted C.carrier) :
    (mapFunctor (laxHomToFunctor g) ⋙ FreeDistorted.lift (𝟭 D.carrier)).obj W ⟶
      (FreeDistorted.lift (𝟭 C.carrier) ⋙ laxHomToFunctor g).obj W :=
  g.lax.toNatTrans.app W

private theorem laxHom_app_of
    (g : distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D) (X : C.carrier) :
    HEq (laxHomApp g (FreeDistorted.of X)) (𝟙 ((laxHomToFunctor g).obj X)) :=
  (strict_unit_coh_iff (distMonToPseudoAlgebraObj C) (distMonToPseudoAlgebraObj D)
    g.hom g.lax (distMonToPseudoAlgebraObj_unit_eq_raw C)
    (distMonToPseudoAlgebraObj_unit_eq_raw D)
    (distMonToPseudoAlgebraObj_unit_eq C) (distMonToPseudoAlgebraObj_unit_eq D)).mp g.unit_coh X

private theorem laxHom_app_of_eq
    (g : distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D) (X : C.carrier) :
    laxHomApp g (FreeDistorted.of X) = 𝟙 ((laxHomToFunctor g).obj X) :=
  eq_of_heq (laxHom_app_of g X)

private theorem heq_comp_eqToHom_left {E : Type u} [Category.{u} E]
    {a b c d x y z : E} {f : a ⟶ b} (p : b = c) {k : c ⟶ d}
    {f' : x ⟶ y} {k' : y ⟶ z}
    (ha : a = x) (hb : b = y) (hc : c = y) (hd : d = z)
    (hf : HEq f f') (hk : HEq k k') :
    HEq (f ≫ eqToHom p ≫ k) (f' ≫ k') := by
  subst p ha hb hd
  rw [eqToHom_refl, Category.id_comp, eq_of_heq hf, eq_of_heq hk]

private theorem laxHom_app_tensor_eq
    (g : distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D)
    (U V : FreeDistorted C.carrier) :
    laxHomApp g (U ⊗ V) =
      (laxHomApp g U ⊗ₘ laxHomApp g V) ≫
        laxHomApp g
          (FreeDistorted.of ((FreeDistorted.lift (𝟭 C.carrier)).obj U) ⊗
            FreeDistorted.of ((FreeDistorted.lift (𝟭 C.carrier)).obj V)) := by
  let WUV : FreeDistorted (FreeDistorted C.carrier) := FreeDistorted.of U ⊗ FreeDistorted.of V
  have h := (strict_mul_coh_iff (distMonToPseudoAlgebraObj C) (distMonToPseudoAlgebraObj D)
    g.hom g.lax (distMonToPseudoAlgebraObj_mul_eq_raw C)
    (distMonToPseudoAlgebraObj_mul_eq_raw D)
    (distMonToPseudoAlgebraObj_mul_eq C) (distMonToPseudoAlgebraObj_mul_eq D)).mp
    g.mul_coh WUV
  have hmap :
      ((distMonToPseudoAlgebraObj D).act.toFunctor.map
          ((tsigmaTwoMonad.{u}.map₂ g.lax).toNatTrans.app WUV)) =
        (laxHomApp g U ⊗ₘ laxHomApp g V) := by
    change (FreeDistorted.lift (𝟭 D.carrier)).map
        ((mapNatTrans g.lax.toNatTrans).app WUV) =
      laxHomApp g U ⊗ₘ laxHomApp g V
    erw [mapNatTrans_app_tensor, mapNatTrans_app_of, mapNatTrans_app_of,
      FreeDistorted.lift_map_tensor, FreeDistorted.lift_map_ofHom, FreeDistorted.lift_map_ofHom]
    rfl
  have hlhs :
      g.lax.toNatTrans.app
          ((tsigmaTwoMonad.{u}.μ.app (distMonToPseudoAlgebraObj C).carrier).toFunctor.obj WUV) =
        laxHomApp g (U ⊗ V) := rfl
  have hrhs :
      HEq
        ((distMonToPseudoAlgebraObj D).act.toFunctor.map
            ((tsigmaTwoMonad.{u}.map₂ g.lax).toNatTrans.app WUV) ≫
          eqToHom (congrArg
            (fun H : tsigmaTwoMonad.{u}.obj
                (tsigmaTwoMonad.{u}.obj (distMonToPseudoAlgebraObj C).carrier) ⟶
                (distMonToPseudoAlgebraObj D).carrier ↦
              H.toFunctor.obj WUV)
            ((congrArg (· ≫ (distMonToPseudoAlgebraObj D).act)
              (tsigmaTwoMonad.{u}.map_comp (distMonToPseudoAlgebraObj C).act g.hom)).trans
              (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.map (distMonToPseudoAlgebraObj C).act)
                (tsigmaTwoMonad.{u}.map g.hom) (distMonToPseudoAlgebraObj D).act))) ≫
          g.lax.toNatTrans.app
            ((tsigmaTwoMonad.{u}.map (distMonToPseudoAlgebraObj C).act).toFunctor.obj WUV))
        ((laxHomApp g U ⊗ₘ laxHomApp g V) ≫
          laxHomApp g
            (FreeDistorted.of ((FreeDistorted.lift (𝟭 C.carrier)).obj U) ⊗
              FreeDistorted.of ((FreeDistorted.lift (𝟭 C.carrier)).obj V))) :=
    heq_comp_eqToHom_left _ rfl rfl rfl rfl (heq_of_eq hmap) HEq.rfl
  exact eq_of_heq ((heq_of_eq hlhs.symm).trans (h.trans hrhs))

private theorem laxHom_nat
    (g : distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D)
    {U V : FreeDistorted C.carrier} (k : U ⟶ V) :
    (FreeDistorted.lift (𝟭 D.carrier)).map ((mapFunctor (laxHomToFunctor g)).map k) ≫
        laxHomApp g V =
      laxHomApp g U ≫ (laxHomToFunctor g).map ((FreeDistorted.lift (𝟭 C.carrier)).map k) :=
  g.lax.toNatTrans.naturality k

private theorem nat_trans_step {E : Type u} [Category.{u} E]
    {a b c d a' b' c' d' : E}
    {f : a ⟶ b} {g : b ⟶ d} {h : a ⟶ c} {k : c ⟶ d}
    {f' : a' ⟶ b'} {g' : b' ⟶ d'} {h' : a' ⟶ c'} {k' : c' ⟶ d'}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (hnat : f ≫ g = h ≫ k)
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') (hk : HEq k k') :
    f' ≫ g' = h' ≫ k' := by
  subst ha hb hc hd
  rw [← eq_of_heq hf, ← eq_of_heq hg, ← eq_of_heq hh, ← eq_of_heq hk]
  exact hnat

private theorem heq_id_tensorHom {E : Type u} [Category.{u} E] [MonoidalCategory.{u} E]
    {a a' b₁ b₂ : E} {f : a ⟶ a'} {g : b₁ ⟶ b₂}
    (ha : a = a') (hf : HEq f (𝟙 a')) :
    HEq (f ⊗ₘ g) (a' ◁ g) := by
  subst ha
  rw [eq_of_heq hf, MonoidalCategory.id_tensorHom]

private theorem heq_tensorHom_id {E : Type u} [Category.{u} E] [MonoidalCategory.{u} E]
    {a₁ a₂ b b' : E} {f : a₁ ⟶ a₂} {g : b ⟶ b'}
    (hb : b = b') (hg : HEq g (𝟙 b')) :
    HEq (f ⊗ₘ g) (f ▷ b') := by
  subst hb
  rw [eq_of_heq hg, MonoidalCategory.tensorHom_id]

/-- Lax monoidal structure induced on `laxHomToFunctor g` from `g.lax` and `g.mul_coh`. -/
@[expose, instance_reducible]
def pseudoAlgebraHomLaxMonoidal
    (g : distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D) :
    (laxHomToFunctor g).LaxMonoidal where
  ε := laxHomApp g (𝟙_ (FreeDistorted C.carrier))
  μ X Y := laxHomApp g (FreeDistorted.of X ⊗ FreeDistorted.of Y)
  μ_natural_left {X Y} f X' := by
    refine nat_trans_step rfl rfl rfl rfl
      (laxHom_nat g (FreeDistorted.homMk (FreeDistorted.HomRaw.ofHom f) ▷ FreeDistorted.of X'))
      ?_ HEq.rfl HEq.rfl ?_
    · exact heq_of_eq
        (((congrArg (FreeDistorted.lift (𝟭 D.carrier)).map
            ((mapFunctor_map_whiskerRight (laxHomToFunctor g) _ _).trans
              (congrArg
                (fun k ↦ MonoidalCategory.whiskerRight k
                  (FreeDistorted.of ((laxHomToFunctor g).obj X')))
                (mapFunctor_map_ofHom (laxHomToFunctor g) f)))).trans
          (FreeDistorted.lift_map_whiskerRight (𝟭 D.carrier) _ _)).trans
          (congrArg
            (fun k ↦ MonoidalCategory.whiskerRight k ((laxHomToFunctor g).obj X'))
            (FreeDistorted.lift_map_ofHom (𝟭 D.carrier) ((laxHomToFunctor g).map f))))
    · exact heq_of_eq (congrArg (laxHomToFunctor g).map
        ((FreeDistorted.lift_map_whiskerRight (𝟭 C.carrier) _ _).trans
          (congrArg (fun k ↦ MonoidalCategory.whiskerRight k X')
            (FreeDistorted.lift_map_ofHom (𝟭 C.carrier) f))))
  μ_natural_right {X Y} X' f := by
    refine nat_trans_step rfl rfl rfl rfl
      (laxHom_nat g (FreeDistorted.of X' ◁ FreeDistorted.homMk (FreeDistorted.HomRaw.ofHom f)))
      ?_ HEq.rfl HEq.rfl ?_
    · exact heq_of_eq
        (((congrArg (FreeDistorted.lift (𝟭 D.carrier)).map
            ((mapFunctor_map_whiskerLeft (laxHomToFunctor g) _ _).trans
              (congrArg
                (fun k ↦ MonoidalCategory.whiskerLeft
                  (FreeDistorted.of ((laxHomToFunctor g).obj X')) k)
                (mapFunctor_map_ofHom (laxHomToFunctor g) f)))).trans
          (FreeDistorted.lift_map_whiskerLeft (𝟭 D.carrier) _ _)).trans
          (congrArg
            (fun k ↦ MonoidalCategory.whiskerLeft ((laxHomToFunctor g).obj X') k)
            (FreeDistorted.lift_map_ofHom (𝟭 D.carrier) ((laxHomToFunctor g).map f))))
    · exact heq_of_eq (congrArg (laxHomToFunctor g).map
        ((FreeDistorted.lift_map_whiskerLeft (𝟭 C.carrier) _ _).trans
          (congrArg (fun k ↦ MonoidalCategory.whiskerLeft X' k)
            (FreeDistorted.lift_map_ofHom (𝟭 C.carrier) f))))
  associativity X Y Z := by
    have nat := laxHom_nat g
      (α_ (FreeDistorted.of X) (FreeDistorted.of Y) (FreeDistorted.of Z)).hom
    have hL :
        HEq (laxHomApp g ((FreeDistorted.of X ⊗ FreeDistorted.of Y) ⊗ FreeDistorted.of Z))
          (laxHomApp g (FreeDistorted.of X ⊗ FreeDistorted.of Y) ▷ (laxHomToFunctor g).obj Z ≫
            laxHomApp g (FreeDistorted.of (X ⊗ Y) ⊗ FreeDistorted.of Z)) := by
      rw [laxHom_app_tensor_eq g (FreeDistorted.of X ⊗ FreeDistorted.of Y) (FreeDistorted.of Z)]
      exact heq_comp rfl rfl rfl (heq_tensorHom_id rfl (laxHom_app_of g Z)) HEq.rfl
    have hR :
        HEq (laxHomApp g (FreeDistorted.of X ⊗ (FreeDistorted.of Y ⊗ FreeDistorted.of Z)))
          ((laxHomToFunctor g).obj X ◁ laxHomApp g (FreeDistorted.of Y ⊗ FreeDistorted.of Z) ≫
            laxHomApp g (FreeDistorted.of X ⊗ FreeDistorted.of (Y ⊗ Z))) := by
      rw [laxHom_app_tensor_eq g (FreeDistorted.of X) (FreeDistorted.of Y ⊗ FreeDistorted.of Z)]
      exact heq_comp rfl rfl rfl (heq_id_tensorHom rfl (laxHom_app_of g X)) HEq.rfl
    have hnat' :
        (α_ ((laxHomToFunctor g).obj X) ((laxHomToFunctor g).obj Y)
            ((laxHomToFunctor g).obj Z)).hom ≫
          ((laxHomToFunctor g).obj X ◁ laxHomApp g (FreeDistorted.of Y ⊗ FreeDistorted.of Z) ≫
            laxHomApp g (FreeDistorted.of X ⊗ FreeDistorted.of (Y ⊗ Z))) =
        (laxHomApp g (FreeDistorted.of X ⊗ FreeDistorted.of Y) ▷ (laxHomToFunctor g).obj Z ≫
            laxHomApp g (FreeDistorted.of (X ⊗ Y) ⊗ FreeDistorted.of Z)) ≫
          (laxHomToFunctor g).map (α_ X Y Z).hom :=
      nat_trans_step rfl rfl rfl rfl nat
        (heq_of_eq (by erw [mapFunctor_map_α_hom, FreeDistorted.lift_map_α_hom]; rfl))
        hR hL
        (heq_of_eq (by erw [FreeDistorted.lift_map_α_hom]; rfl))
    exact (Category.assoc _ _ _).symm.trans hnat'.symm
  left_unitality X := by
    have nat := laxHom_nat g (λ_ (FreeDistorted.of X)).hom
    have hL :
        HEq (laxHomApp g (𝟙_ (FreeDistorted C.carrier) ⊗ FreeDistorted.of X))
          (laxHomApp g (𝟙_ (FreeDistorted C.carrier)) ▷ (laxHomToFunctor g).obj X ≫
            laxHomApp g (FreeDistorted.of (𝟙_ C.carrier) ⊗ FreeDistorted.of X)) := by
      rw [laxHom_app_tensor_eq g (𝟙_ (FreeDistorted C.carrier)) (FreeDistorted.of X)]
      exact heq_comp rfl rfl rfl (heq_tensorHom_id rfl (laxHom_app_of g X)) HEq.rfl
    have hnat' :
        (λ_ ((laxHomToFunctor g).obj X)).hom ≫ 𝟙 ((laxHomToFunctor g).obj X) =
          (laxHomApp g (𝟙_ (FreeDistorted C.carrier)) ▷ (laxHomToFunctor g).obj X ≫
              laxHomApp g (FreeDistorted.of (𝟙_ C.carrier) ⊗ FreeDistorted.of X)) ≫
            (laxHomToFunctor g).map (λ_ X).hom :=
      nat_trans_step rfl rfl rfl rfl nat
        (heq_of_eq (by erw [mapFunctor_map_l_hom, FreeDistorted.lift_map_l_hom]; rfl))
        (laxHom_app_of g X) hL
        (heq_of_eq (by erw [FreeDistorted.lift_map_l_hom]; rfl))
    exact (Category.comp_id _).symm.trans (hnat'.trans (Category.assoc _ _ _))
  right_unitality X := by
    have nat := laxHom_nat g (ρ_ (FreeDistorted.of X)).hom
    have hL :
        HEq (laxHomApp g (FreeDistorted.of X ⊗ 𝟙_ (FreeDistorted C.carrier)))
          ((laxHomToFunctor g).obj X ◁ laxHomApp g (𝟙_ (FreeDistorted C.carrier)) ≫
            laxHomApp g (FreeDistorted.of X ⊗ FreeDistorted.of (𝟙_ C.carrier))) := by
      rw [laxHom_app_tensor_eq g (FreeDistorted.of X) (𝟙_ (FreeDistorted C.carrier))]
      exact heq_comp rfl rfl rfl (heq_id_tensorHom rfl (laxHom_app_of g X)) HEq.rfl
    have hnat' :
        (ρ_ ((laxHomToFunctor g).obj X)).hom ≫ 𝟙 ((laxHomToFunctor g).obj X) =
          ((laxHomToFunctor g).obj X ◁ laxHomApp g (𝟙_ (FreeDistorted C.carrier)) ≫
              laxHomApp g (FreeDistorted.of X ⊗ FreeDistorted.of (𝟙_ C.carrier))) ≫
            (laxHomToFunctor g).map (ρ_ X).hom :=
      nat_trans_step rfl rfl rfl rfl nat
        (heq_of_eq (by erw [mapFunctor_map_ρ_hom, FreeDistorted.lift_map_ρ_hom]; rfl))
        (laxHom_app_of g X) hL
        (heq_of_eq (by erw [FreeDistorted.lift_map_ρ_hom]; rfl))
    exact (Category.comp_id _).symm.trans (hnat'.trans (Category.assoc _ _ _))

private theorem pseudoAlgebraHomIsLaxDistorted
    (g : distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D) :
    @IsLaxDistorted C.carrier C.str C.monoidal C.distorted
      D.carrier D.str D.monoidal D.distorted
      (laxHomToFunctor g) (pseudoAlgebraHomLaxMonoidal g) := by
  refine @IsLaxDistorted.mk C.carrier C.str C.monoidal C.distorted
      D.carrier D.str D.monoidal D.distorted (laxHomToFunctor g) (pseudoAlgebraHomLaxMonoidal g)
      (fun Z ↦ ?_) (fun X Y ↦ ?_)
  · have hnat :
        (unitDistortion D.carrier).app ((laxHomToFunctor g).obj Z) ≫
            𝟙 ((laxHomToFunctor g).obj Z) =
          𝟙 ((laxHomToFunctor g).obj Z) ≫
            (laxHomToFunctor g).map ((unitDistortion C.carrier).app Z) :=
      nat_trans_step rfl rfl rfl rfl
        (laxHom_nat g ((unitDistortion (FreeDistorted C.carrier)).app (FreeDistorted.of Z)))
        (heq_of_eq
          ((congrArg (FreeDistorted.lift (𝟭 D.carrier)).map
              (mapFunctor_map_unitDistortion (laxHomToFunctor g) (FreeDistorted.of Z))).trans
            (FreeDistorted.lift_map_unitDistortion (𝟭 D.carrier) _)))
        (laxHom_app_of g Z) (laxHom_app_of g Z)
        (heq_of_eq (congrArg (laxHomToFunctor g).map
          (FreeDistorted.lift_map_unitDistortion (𝟭 C.carrier) (FreeDistorted.of Z))))
    simpa using hnat.symm
  · have hnat :
        distortion ((laxHomToFunctor g).obj X) ((laxHomToFunctor g).obj Y) ≫
            laxHomApp g (FreeDistorted.of Y ⊗ FreeDistorted.of X) =
          laxHomApp g (FreeDistorted.of X ⊗ FreeDistorted.of Y) ≫
            (laxHomToFunctor g).map (distortion X Y) :=
      nat_trans_step rfl rfl rfl rfl
        (laxHom_nat g (distortion (FreeDistorted.of X) (FreeDistorted.of Y)))
        (heq_of_eq
          ((congrArg (FreeDistorted.lift (𝟭 D.carrier)).map
              (mapFunctor_map_distortion (laxHomToFunctor g) _ _)).trans
            (FreeDistorted.lift_map_distortion (𝟭 D.carrier) _ _)))
        HEq.rfl HEq.rfl
        (heq_of_eq (congrArg (laxHomToFunctor g).map
          (FreeDistorted.lift_map_distortion (𝟭 C.carrier) (FreeDistorted.of X)
            (FreeDistorted.of Y))))
    exact hnat.symm

/-- Extract a `σ`-lax monoidal functor `C ⟶ D` from any lax `T_σ`-morphism
`distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D` (`T1.tex:1090`). -/
@[expose]
noncomputable def pseudoAlgebraHomToDistMon
    (g : distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D) : C ⟶ D :=
  { toFunctor := laxHomToFunctor g
    laxMonoidal := pseudoAlgebraHomLaxMonoidal g
    isLaxDistorted := by exact pseudoAlgebraHomIsLaxDistorted g }

@[simp]
theorem pseudoAlgebraHomToDistMon_toFunctor
    (g : distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D) :
    (pseudoAlgebraHomToDistMon g).toFunctor = g.hom.toFunctor := rfl

@[simp]
theorem pseudoAlgebraHomToDistMon_ε
    (g : distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D) :
    (pseudoAlgebraHomToDistMon g).ε = laxHomApp g (𝟙_ (FreeDistorted C.carrier)) := rfl

@[simp]
theorem pseudoAlgebraHomToDistMon_μ
    (g : distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D) (X Y : C.carrier) :
    (pseudoAlgebraHomToDistMon g).μ X Y =
      laxHomApp g (FreeDistorted.of X ⊗ FreeDistorted.of Y) := rfl

private theorem laxHom₂_comm_app
    {g₁ g₂ : distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D} (α : g₁ ⟶ g₂)
    (W : FreeDistorted C.carrier) :
    (FreeDistorted.lift (𝟭 D.carrier)).map ((mapNatTrans α.cell₂.toNatTrans).app W) ≫
        laxHomApp g₂ W =
      laxHomApp g₁ W ≫ α.cell₂.toNatTrans.app ((FreeDistorted.lift (𝟭 C.carrier)).obj W) := by
  let c₁ :
      tsigmaTwoMonad.{u}.map g₁.hom ≫ (distMonToPseudoAlgebraObj D).act ⟶
        tsigmaTwoMonad.{u}.map g₂.hom ≫ (distMonToPseudoAlgebraObj D).act :=
    tsigmaTwoMonad.{u}.map₂ α.cell₂ ▷ (distMonToPseudoAlgebraObj D).act
  let c₂ :
      (distMonToPseudoAlgebraObj C).act ≫ g₁.hom ⟶
        (distMonToPseudoAlgebraObj C).act ≫ g₂.hom :=
    (distMonToPseudoAlgebraObj C).act ◁ α.cell₂
  have hcomp : c₁ ≫ g₂.lax = g₁.lax ≫ c₂ := α.comm
  have happ := congrArg
    (fun (η : tsigmaTwoMonad.{u}.map g₁.hom ≫ (distMonToPseudoAlgebraObj D).act ⟶
        (distMonToPseudoAlgebraObj C).act ≫ g₂.hom) ↦
      η.toNatTrans.app W) hcomp
  have hl1 : (c₁ ≫ g₂.lax).toNatTrans.app W =
      c₁.toNatTrans.app W ≫ g₂.lax.toNatTrans.app W :=
    Cat.Hom₂.comp_app c₁ g₂.lax W
  have hl2 : (g₁.lax ≫ c₂).toNatTrans.app W =
      g₁.lax.toNatTrans.app W ≫ c₂.toNatTrans.app W :=
    Cat.Hom₂.comp_app g₁.lax c₂ W
  have hwR : c₁.toNatTrans.app W =
      (distMonToPseudoAlgebraObj D).act.toFunctor.map
        ((tsigmaTwoMonad.{u}.map₂ α.cell₂).toNatTrans.app W) :=
    Cat.whiskerRight_app (distMonToPseudoAlgebraObj D).act (tsigmaTwoMonad.{u}.map₂ α.cell₂) W
  have hwL : c₂.toNatTrans.app W =
      α.cell₂.toNatTrans.app ((distMonToPseudoAlgebraObj C).act.toFunctor.obj W) :=
    Cat.whiskerLeft_app (distMonToPseudoAlgebraObj C).act α.cell₂ W
  rw [hl1, hl2, hwR, hwL] at happ
  exact happ

private def laxHom₂App
    {g₁ g₂ : distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D} (α : g₁ ⟶ g₂)
    (X : C.carrier) :
    (laxHomToFunctor g₁).obj X ⟶ (laxHomToFunctor g₂).obj X :=
  α.cell₂.toNatTrans.app X

/-- Extract a monoidal `2`-cell in `DistMon` from any `T_σ`-algebra `2`-cell between lax
`T_σ`-morphisms (`T1.tex:1091`). -/
@[expose]
noncomputable def laxHom₂ToDistMon
    {g₁ g₂ : distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D} (α : g₁ ⟶ g₂) :
    pseudoAlgebraHomToDistMon g₁ ⟶ pseudoAlgebraHomToDistMon g₂ where
  hom := α.cell₂.toNatTrans
  unit := by
    have h :
        𝟙 (𝟙_ D.carrier) ≫ (pseudoAlgebraHomToDistMon g₂).ε =
          (pseudoAlgebraHomToDistMon g₁).ε ≫ laxHom₂App α (𝟙_ C.carrier) :=
      nat_trans_step rfl rfl rfl rfl (laxHom₂_comm_app α (𝟙_ (FreeDistorted C.carrier)))
        (heq_of_eq (by
          erw [mapNatTrans_app_tensorUnit, (FreeDistorted.lift (𝟭 D.carrier)).map_id]
          rfl))
        HEq.rfl HEq.rfl HEq.rfl
    rw [Category.id_comp] at h
    exact h.symm
  tensor X Y := by
    have h :
        (laxHom₂App α X ⊗ₘ laxHom₂App α Y) ≫ (pseudoAlgebraHomToDistMon g₂).μ X Y =
          (pseudoAlgebraHomToDistMon g₁).μ X Y ≫ laxHom₂App α (X ⊗ Y) :=
      nat_trans_step rfl rfl rfl rfl (laxHom₂_comm_app α (FreeDistorted.of X ⊗ FreeDistorted.of Y))
        (heq_of_eq (by
          erw [mapNatTrans_app_tensor, mapNatTrans_app_of, mapNatTrans_app_of,
            FreeDistorted.lift_map_tensor, FreeDistorted.lift_map_ofHom,
            FreeDistorted.lift_map_ofHom]
          rfl))
        HEq.rfl HEq.rfl HEq.rfl
    exact h.symm

@[simp]
theorem laxHom₂ToDistMon_hom
    {g₁ g₂ : distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D} (α : g₁ ⟶ g₂) :
    (laxHom₂ToDistMon α).hom = α.cell₂.toNatTrans := rfl

/-- Inverse functor on hom-categories `(distMonToPseudoAlgebraObj C ⟶
distMonToPseudoAlgebraObj D) ⥤ (C ⟶ D)` (`T1.tex:1083-1091`). -/
@[expose]
noncomputable def pseudoAlgebraHomInverse (C D : DistMon.{u, u}) :
    (distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D) ⥤ (C ⟶ D) where
  obj := pseudoAlgebraHomToDistMon
  map := laxHom₂ToDistMon
  map_id _ := LaxDistortedFunctor.hom_ext rfl
  map_comp _ _ := LaxDistortedFunctor.hom_ext rfl

theorem pseudoAlgebraHomToDistMon_distMonToPseudoAlgebraMap (F : C ⟶ D) :
    pseudoAlgebraHomToDistMon (distMonToPseudoAlgebraMap F) = F := by
  refine LaxDistortedFunctor.ext_of_toFunctor_eq rfl HEq.rfl fun X Y ↦ ?_
  refine heq_of_eq ?_
  change toPseudoAlgebraLaxApp F (FreeDistorted.of X ⊗ FreeDistorted.of Y) = F.μ X Y
  have h1 :
      toPseudoAlgebraLaxApp F (FreeDistorted.of X ⊗ FreeDistorted.of Y) =
        (𝟙 (F.obj X) ⊗ₘ 𝟙 (F.obj Y)) ≫ F.μ X Y := rfl
  rw [h1, MonoidalCategory.id_tensorHom_id, Category.id_comp]

private theorem toPseudoAlgebraLaxApp_pseudoAlgebraHomToDistMon
    (g : distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D)
    (W : FreeDistorted C.carrier) :
    toPseudoAlgebraLaxApp (pseudoAlgebraHomToDistMon g) W = laxHomApp g W := by
  induction W using FreeDistorted.induction with
  | of X => exact (laxHom_app_of_eq g X).symm
  | unit =>
      rw [FreeDistorted.unit_eq_unit, toPseudoAlgebraLaxApp_tensorUnit]
      rfl
  | tensor U V hU hV =>
      rw [FreeDistorted.tensor_eq_tensor, toPseudoAlgebraLaxApp_tensor, hU, hV]
      exact (laxHom_app_tensor_eq g U V).symm

theorem distMonToPseudoAlgebraMap_pseudoAlgebraHomToDistMon
    (g : distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D) :
    distMonToPseudoAlgebraMap (pseudoAlgebraHomToDistMon g) = g := by
  refine TwoMonad.LaxHom.ext rfl ?_
  refine heq_of_eq (Cat.Hom₂.ext (NatTrans.ext (funext fun W ↦ ?_)))
  exact toPseudoAlgebraLaxApp_pseudoAlgebraHomToDistMon g W

private theorem distMon_unit_nat_aux {F₁ F₂ G₁ G₂ : C ⟶ D} (θ : F₁ ⟶ F₂) (θ' : G₁ ⟶ G₂)
    (p₁ : F₁ = G₁) (p₂ : F₂ = G₂)
    (h : ∀ X : C.carrier, HEq (θ'.hom.app X) (θ.hom.app X)) :
    θ ≫ (eqToIso p₂).hom = (eqToIso p₁).hom ≫ θ' := by
  subst p₁ p₂
  apply LaxDistortedFunctor.hom_ext
  ext X
  simp [eq_of_heq (h X)]

private theorem pseudoAlgebra_counit_nat_aux
    {A B : tsigmaTwoMonad.{u}.PseudoAlgebra} {g₁ g₂ h₁ h₂ : A ⟶ B}
    (α : g₁ ⟶ g₂) (α' : h₁ ⟶ h₂) (p₁ : h₁ = g₁) (p₂ : h₂ = g₂)
    (h : ∀ W : A.carrier, HEq (α'.cell₂.toNatTrans.app W) (α.cell₂.toNatTrans.app W)) :
    α' ≫ (eqToIso p₂).hom = (eqToIso p₁).hom ≫ α := by
  subst p₁ p₂
  apply TwoMonad.LaxHom.Hom₂.ext
  apply Cat.Hom₂.ext
  ext W
  simp [eq_of_heq (h W)]

private theorem pseudoAlgebra_functor_unit_comp_aux
    {A B : tsigmaTwoMonad.{u}.PseudoAlgebra}
    (H : (C ⟶ D) ⥤ (A ⟶ B)) {X X' : C ⟶ D} (p : X = X') (q : H.obj X' = H.obj X) :
    H.map (eqToIso p).hom ≫ (eqToIso q).hom = 𝟙 (H.obj X) := by
  subst p
  rw [eqToIso_refl, Iso.refl_hom, H.map_id, Category.id_comp]
  rfl

/-- Equivalence of hom-categories
`(C ⟶ D) ≌ (distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D)` (`T1.tex:1083`). -/
noncomputable def pseudoAlgebraHomCatEquiv (C D : DistMon.{u, u}) :
    (C ⟶ D) ≌ (distMonToPseudoAlgebraObj C ⟶ distMonToPseudoAlgebraObj D) where
  functor := (distMonToPseudoAlgebra.{u}.toPseudofunctor).mapFunctor C D
  inverse := pseudoAlgebraHomInverse C D
  unitIso :=
    NatIso.ofComponents
      (fun F ↦ eqToIso (pseudoAlgebraHomToDistMon_distMonToPseudoAlgebraMap F).symm)
      fun {_ _} θ ↦
        distMon_unit_nat_aux θ
          (((distMonToPseudoAlgebra.{u}.toPseudofunctor).mapFunctor C D ⋙
            pseudoAlgebraHomInverse C D).map θ)
          _ _ (fun _ ↦ HEq.rfl)
  counitIso :=
    NatIso.ofComponents
      (fun g ↦ eqToIso (distMonToPseudoAlgebraMap_pseudoAlgebraHomToDistMon g))
      fun {_ _} α ↦
        pseudoAlgebra_counit_nat_aux α
          ((pseudoAlgebraHomInverse C D ⋙
            (distMonToPseudoAlgebra.{u}.toPseudofunctor).mapFunctor C D).map α)
          _ _ (fun _ ↦ HEq.rfl)
  functor_unitIso_comp F :=
    pseudoAlgebra_functor_unit_comp_aux
      ((distMonToPseudoAlgebra.{u}.toPseudofunctor).mapFunctor C D)
      (pseudoAlgebraHomToDistMon_distMonToPseudoAlgebraMap F).symm
      (distMonToPseudoAlgebraMap_pseudoAlgebraHomToDistMon
        (((distMonToPseudoAlgebra.{u}.toPseudofunctor).mapFunctor C D).obj F))

theorem pseudoAlgebraHomCatEquiv_functor (C D : DistMon.{u, u}) :
    (pseudoAlgebraHomCatEquiv C D).functor =
      (distMonToPseudoAlgebra.{u}.toPseudofunctor).mapFunctor C D := by
  rw [pseudoAlgebraHomCatEquiv]

instance instIsLocalEquivalenceDistMonToPseudoAlgebra :
    (distMonToPseudoAlgebra.{u}.toPseudofunctor).IsLocalEquivalence where
  isEquivalence_mapFunctor C D := by
    rw [← pseudoAlgebraHomCatEquiv_functor C D]
    exact (pseudoAlgebraHomCatEquiv C D).isEquivalence_functor

end LocalEquivalence

end Papers.arxiv_2511_17544
