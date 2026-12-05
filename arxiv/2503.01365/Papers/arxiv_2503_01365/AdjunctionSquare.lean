module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Lachman, "Tensor Product in the
   Category of Effect Algebras", arXiv:2503.01365 (v1), https://arxiv.org/abs/2503.01365v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01365.ConnectedColimits
public import Papers.arxiv_2503_01365.UnitalPOGroups
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Adjunction Square and Tensor-Universal Group Isomorphism (Section 5, Part 1 of Lachman)

This module formalizes the first part of Section 5 of Dominik Lachman's *Tensor Product in the
Category of Effect Algebras* (`diag:underAdj`, `diag:com1`, `eq:isoGr`, `eq:iso`,
`thm:thereIsIso`, and `eq:adjNat`) on canonical `Mathlib` and `PaperLib` carriers under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Declarations

* **Coslice universal group adjunction (`diag:underAdj`)**: `underGrFunctor`,
  `underMundiciFunctor`, and `underGrAdjunction : underGrFunctor E ⊣ underMundiciFunctor E`,
  together with unit, counit, and `homEquiv` triangle characterizations.
* **Square of adjunctions (`diag:com1`)**: `adjSquareLeft₁`, `adjSquareLeft₂`,
  `adjSquareRight₁`, `adjSquareRight₂`, `adjSquareAdj₁`, `adjSquareAdj₂`, and elementwise
  unit evaluation lemmas `adjSquareAdj₁_unit_app_apply` and `adjSquareAdj₂_unit_app_apply`.
* **Right-adjoint natural isomorphism (`eq:iso`, `eq:adjNat`)**: `betaNatIso` identifying
  `[Gr(E), -]_- ⋙ Γ` with `Γ_under ⋙ [E, -]_-` via `Order.intervalUniversalHomIso`, together
  with `betaNatIso_hom_app_apply_val` and `adj_cutting_correspondence`.
* **Left-adjoint commutativity (`eq:isoGr`, `thm:thereIsIso`)**: `leftAdjointSquareIso` via
  `CategoryTheory.conjugateIsoEquiv`, `grTensorIsoNatRight`, `grTensorIso`, and `thm_thereIsIso`.
-/

public section

namespace Papers.arxiv_2503_01365

open Order GeneralizedEffectAlgebra CategoryTheory MonoidalCategory

universe u

/-! ### 1. Under-Category Adjunction `Gr ⊣ Γ` (`diag:underAdj`) -/

section UnderGrAdjunction

/-- The induced universal-group functor `Gr : Under E ⥤ Under (Gr E)` sending `g : E ⟶ F` to
`Gr(g) : Gr(E) ⟶ Gr(F)`. -/
@[expose] noncomputable def underGrFunctor (E : EffectCat.{u}) :
    Under E ⥤ Under (Order.universalGroupFunctor.{u}.obj E) :=
  Under.post Order.universalGroupFunctor.{u}

/-- Definitional formula for `underGrFunctor`. -/
theorem underGrFunctor_def (E : EffectCat.{u}) :
    underGrFunctor E = Under.post Order.universalGroupFunctor.{u} := rfl

/-- Object action of `underGrFunctor E`. -/
theorem underGrFunctor_obj (E : EffectCat.{u}) (g : Under E) :
    (underGrFunctor E).obj g = Under.mk (Order.universalGroupFunctor.{u}.map g.hom) := rfl

/-- The induced Mundici functor `Γ : Under (Gr E) ⥤ Under E` sending `h : Gr(E) ⟶ B` to
`h̄ = η_E ≫ Γ(h) : E ⟶ Γ(B)`. -/
@[expose] noncomputable def underMundiciFunctor (E : EffectCat.{u}) :
    Under (Order.universalGroupFunctor.{u}.obj E) ⥤ Under E :=
  Under.post Order.mundiciFunctor.{u} ⋙ Under.map (grMundiciAdjunction.{u}.unit.app E)

/-- Definitional formula for `underMundiciFunctor`. -/
theorem underMundiciFunctor_def (E : EffectCat.{u}) :
    underMundiciFunctor E =
      Under.post Order.mundiciFunctor.{u} ⋙ Under.map (grMundiciAdjunction.{u}.unit.app E) :=
  rfl

/-- Object action of `underMundiciFunctor E`: sends `h : Gr(E) ⟶ B` to `h̄ : E ⟶ Γ(B)`. -/
theorem underMundiciFunctor_obj (E : EffectCat.{u})
    (X : Under (Order.universalGroupFunctor.{u}.obj E)) :
    (underMundiciFunctor E).obj X =
      Under.mk (grMundiciAdjunction.{u}.unit.app E ≫ Order.mundiciFunctor.{u}.map X.hom) :=
  rfl

/-- The structural morphism `h̄ : E ⟶ Γ(X.right)` of `(underMundiciFunctor E).obj X`. -/
theorem underMundiciFunctor_obj_hom (E : EffectCat.{u})
    (X : Under (Order.universalGroupFunctor.{u}.obj E)) :
    ((underMundiciFunctor E).obj X).hom =
      grMundiciAdjunction.{u}.unit.app E ≫ Order.mundiciFunctor.{u}.map X.hom :=
  rfl

/-- Elementwise value of the structural morphism `h̄` at `a : E`:
`h̄(a).val = X.hom (ofGr E a)`. -/
@[simp] theorem underMundiciFunctor_obj_hom_val (E : EffectCat.{u})
    (X : Under (Order.universalGroupFunctor.{u}.obj E)) (a : E) :
    POInterval.val (dsimp% ((underMundiciFunctor E).obj X).hom a) =
      X.hom (Order.universalGroup.ofGr E a) := by
  have hcomp : ((underMundiciFunctor E).obj X).hom a =
      Order.mundiciFunctor.{u}.map X.hom (grMundiciAdjunction.{u}.unit.app E a) :=
    EffectCat.comp_apply (grMundiciAdjunction.{u}.unit.app E)
      (Order.mundiciFunctor.{u}.map X.hom) a
  have hmap : POInterval.val
      (Order.mundiciFunctor.{u}.map X.hom (grMundiciAdjunction.{u}.unit.app E a)) =
      X.hom (POInterval.val (grMundiciAdjunction.{u}.unit.app E a)) := by
    have h1 := congrArg (fun m : Order.mundiciFunctor.{u}.obj
          (Order.universalGroupFunctor.{u}.obj E) ⟶ Order.mundiciFunctor.{u}.obj X.right ↦
        POInterval.val (m (grMundiciAdjunction.{u}.unit.app E a)))
      (Order.mundiciFunctor_map X.hom)
    exact h1.trans (POInterval.mapHom_coe X.hom.hom.toPointedPOGroupHom _)
  have hunit : POInterval.val (grMundiciAdjunction.{u}.unit.app E a) =
      Order.universalGroup.ofGr E a := by
    have h1 := congrArg (fun k : E ⟶ Order.mundiciFunctor.{u}.obj
          (Order.universalGroupFunctor.{u}.obj E) ↦ POInterval.val (k a))
      (grMundiciAdjunction_unit_app E)
    exact h1.trans (Order.universalGroup.unitHom_coe E a)
  exact (congrArg POInterval.val hcomp).trans (hmap.trans (congrArg X.hom hunit))

/-- Identification of the structural morphism of `(underMundiciFunctor E).obj X` with
`Order.mundiciAdjunctionBar E X.hom.hom`. -/
theorem underMundiciFunctor_obj_hom_toGEAHom_eq (E : EffectCat.{u})
    (X : Under (Order.universalGroupFunctor.{u}.obj E)) :
    ((underMundiciFunctor E).obj X).hom.hom.toGEAHom =
      Order.mundiciAdjunctionBar E X.hom.hom := by
  apply GEAHom.ext; intro a
  apply POInterval.ext
  exact (underMundiciFunctor_obj_hom_val E X a).trans
    (Order.mundiciAdjunctionBar_coe (E := E) (h := X.hom.hom) a).symm

/-- The induced under-category adjunction `underGrFunctor E ⊣ underMundiciFunctor E`
(`diag:underAdj`). -/
noncomputable def underGrAdjunction (E : EffectCat.{u}) :
    underGrFunctor E ⊣ underMundiciFunctor E :=
  Under.postAdjunctionLeft (X := E) grMundiciAdjunction.{u}

/-- Definitional formula for `underGrAdjunction`. -/
theorem underGrAdjunction_def (E : EffectCat.{u}) :
    underGrAdjunction E = Under.postAdjunctionLeft (X := E) grMundiciAdjunction.{u} := by
  dsimp only [underGrAdjunction]

/-- Right component of the unit of `underGrAdjunction E`. -/
@[simp] theorem underGrAdjunction_unit_app_right (E : EffectCat.{u}) (g : Under E) :
    ((underGrAdjunction E).unit.app g).right = grMundiciAdjunction.{u}.unit.app g.right := by
  dsimp only [underGrAdjunction]
  rw [Under.postAdjunctionLeft_unit_app]
  rfl

/-- Right component of the counit of `underGrAdjunction E`. -/
@[simp] theorem underGrAdjunction_counit_app_right (E : EffectCat.{u})
    (X : Under (Order.universalGroupFunctor.{u}.obj E)) :
    ((underGrAdjunction E).counit.app X).right =
      grMundiciAdjunction.{u}.counit.app X.right := by
  dsimp only [underGrAdjunction]
  rw [Under.postAdjunctionLeft_counit_app]
  rfl

/-- Right component of the forward hom-equivalence of `underGrAdjunction E`. -/
@[simp] theorem underGrAdjunction_homEquiv_apply_right (E : EffectCat.{u}) (g : Under E)
    (X : Under (Order.universalGroupFunctor.{u}.obj E)) (k : (underGrFunctor E).obj g ⟶ X) :
    ((underGrAdjunction E).homEquiv g X k).right =
      grMundiciAdjunction.{u}.homEquiv g.right X.right k.right := by
  have h1 : ((underGrAdjunction E).homEquiv g X k).right =
      grMundiciAdjunction.{u}.unit.app g.right ≫ Order.mundiciFunctor.{u}.map k.right := by
    have h0 := congrArg Under.Hom.right ((underGrAdjunction E).homEquiv_unit g X k)
    refine h0.trans ?_
    change ((underGrAdjunction E).unit.app g).right ≫ ((underMundiciFunctor E).map k).right = _
    rw [underGrAdjunction_unit_app_right]
    rfl
  exact h1.trans (grMundiciAdjunction.{u}.homEquiv_unit g.right X.right k.right).symm

/-- Right component of the inverse hom-equivalence of `underGrAdjunction E`. -/
@[simp] theorem underGrAdjunction_homEquiv_symm_apply_right (E : EffectCat.{u}) (g : Under E)
    (X : Under (Order.universalGroupFunctor.{u}.obj E))
    (l : g ⟶ (underMundiciFunctor E).obj X) :
    (((underGrAdjunction E).homEquiv g X).symm l).right =
      (grMundiciAdjunction.{u}.homEquiv g.right X.right).symm l.right := by
  have h1 : (((underGrAdjunction E).homEquiv g X).symm l).right =
      Order.universalGroupFunctor.{u}.map l.right ≫
        grMundiciAdjunction.{u}.counit.app X.right := by
    have h0 := congrArg Under.Hom.right ((underGrAdjunction E).homEquiv_counit g X l)
    refine h0.trans ?_
    change ((underGrFunctor E).map l).right ≫ ((underGrAdjunction E).counit.app X).right = _
    rw [underGrAdjunction_counit_app_right]
    rfl
  exact h1.trans (grMundiciAdjunction.{u}.homEquiv_counit g.right X.right l.right).symm

/-- Triangle correspondence (`diag:underAdj`): the adjunction `underGrAdjunction E` matches
triangles `Gr(g) ≫ k.right = X.hom` under `Gr(E)` with triangles `g.hom ≫ l.right = h̄` under `E`.
-/
theorem underGrAdjunction_triangle_comm (E : EffectCat.{u}) (g : Under E)
    (X : Under (Order.universalGroupFunctor.{u}.obj E)) (k : (underGrFunctor E).obj g ⟶ X) :
    Order.universalGroupFunctor.{u}.map g.hom ≫ k.right = X.hom ∧
      g.hom ≫ ((underGrAdjunction E).homEquiv g X k).right =
        ((underMundiciFunctor E).obj X).hom :=
  ⟨Under.w k, Under.w ((underGrAdjunction E).homEquiv g X k)⟩

end UnderGrAdjunction

/-! ### 2. Square of Adjunctions (`diag:com1`) -/

section AdjunctionSquareDefs

/-- Clockwise composite left adjoint `L₁ : EffectCat ⥤ Under (Gr E)` sending `F` to
`Gr(ι_{E, F}) : Gr(E) ⟶ Gr(E ⊗ F)`. -/
@[expose] noncomputable def adjSquareLeft₁ (E : EffectCat.{u}) :
    EffectCat.{u} ⥤ Under (Order.universalGroupFunctor.{u}.obj E) :=
  eaTensorUnderFunctor E ⋙ underGrFunctor E

/-- Counterclockwise composite left adjoint `L₂ : EffectCat ⥤ Under (Gr E)` sending `F` to
`ι'_{Gr E, Gr F} : Gr(E) ⟶ Gr(E) ⊗ Gr(F)`. -/
@[expose] noncomputable def adjSquareLeft₂ (E : EffectCat.{u}) :
    EffectCat.{u} ⥤ Under (Order.universalGroupFunctor.{u}.obj E) :=
  Order.universalGroupFunctor.{u} ⋙ upogTensorUnderFunctor (Order.universalGroupFunctor.{u}.obj E)

/-- Clockwise composite right adjoint `R₁ : Under (Gr E) ⥤ EffectCat` sending `h : Gr(E) ⟶ B`
to `[E, Γ(B)]_{h̄}`. -/
@[expose] noncomputable def adjSquareRight₁ (E : EffectCat.{u}) :
    Under (Order.universalGroupFunctor.{u}.obj E) ⥤ EffectCat.{u} :=
  underMundiciFunctor E ⋙ eaInternalHomUnderFunctor E

/-- Counterclockwise composite right adjoint `R₂ : Under (Gr E) ⥤ EffectCat` sending
`h : Gr(E) ⟶ B` to `Γ([Gr(E), B]_h)`. -/
@[expose] noncomputable def adjSquareRight₂ (E : EffectCat.{u}) :
    Under (Order.universalGroupFunctor.{u}.obj E) ⥤ EffectCat.{u} :=
  upogInternalHomUnderFunctor (Order.universalGroupFunctor.{u}.obj E) ⋙ Order.mundiciFunctor.{u}

/-- Composite adjunction `adjSquareLeft₁ E ⊣ adjSquareRight₁ E` along the upper-left path of
`diag:com1`. -/
noncomputable def adjSquareAdj₁ (E : EffectCat.{u}) :
    adjSquareLeft₁ E ⊣ adjSquareRight₁ E :=
  (eaTensorUnderAdjunction E).comp (underGrAdjunction E)

/-- Definitional formula for `adjSquareAdj₁`. -/
theorem adjSquareAdj₁_def (E : EffectCat.{u}) :
    adjSquareAdj₁ E = (eaTensorUnderAdjunction E).comp (underGrAdjunction E) := by
  dsimp only [adjSquareAdj₁]

/-- Composite adjunction `adjSquareLeft₂ E ⊣ adjSquareRight₂ E` along the lower-right path of
`diag:com1`. -/
noncomputable def adjSquareAdj₂ (E : EffectCat.{u}) :
    adjSquareLeft₂ E ⊣ adjSquareRight₂ E :=
  grMundiciAdjunction.{u}.comp
    (upogTensorUnderAdjunction (Order.universalGroupFunctor.{u}.obj E))

/-- Definitional formula for `adjSquareAdj₂`. -/
theorem adjSquareAdj₂_def (E : EffectCat.{u}) :
    adjSquareAdj₂ E =
      grMundiciAdjunction.{u}.comp
        (upogTensorUnderAdjunction (Order.universalGroupFunctor.{u}.obj E)) := by
  dsimp only [adjSquareAdj₂]

/-- Elementwise action of the unit of `adjSquareAdj₁ E` at `F : EffectCat.{u}`: evaluating
`(η₁.app F y) x` yields `η_{E ⊗ F} (x ⊗ y)` in `Γ(Gr(E ⊗ F))`. -/
@[simp] theorem adjSquareAdj₁_unit_app_apply (E F : EffectCat.{u}) (y : F) (x : E) :
    Interval.val (dsimp% (adjSquareAdj₁ E).unit.app F y) x =
      Order.universalGroup.unitHom (E ⊗ F : EffectCat.{u}) (Order.EATensor.tmul x y) := by
  have h0 : (adjSquareAdj₁ E).unit.app F y =
      (eaInternalHomUnderFunctor E).map
        ((underGrAdjunction E).unit.app ((eaTensorUnderFunctor E).obj F))
        ((eaTensorUnderAdjunction E).unit.app F y) := by
    dsimp only [adjSquareAdj₁]
    exact (congrArg (fun k : F ⟶ _ ↦ k y) (Adjunction.comp_unit_app _ _ F)).trans
      (EffectCat.comp_apply ((eaTensorUnderAdjunction E).unit.app F) _ y)
  have h1 : Interval.val ((adjSquareAdj₁ E).unit.app F y) x =
      ((underGrAdjunction E).unit.app ((eaTensorUnderFunctor E).obj F)).right
        (Interval.val ((eaTensorUnderAdjunction E).unit.app F y) x) :=
    (congrArg (fun u : (adjSquareRight₁ E).obj ((adjSquareLeft₁ E).obj F) ↦
        Interval.val u x) h0).trans
      (eaInternalHomUnderFunctor_map_apply_val
        ((underGrAdjunction E).unit.app ((eaTensorUnderFunctor E).obj F))
        ((eaTensorUnderAdjunction E).unit.app F y) x)
  have h2 := congrArg (fun m : (E ⊗ F : EffectCat.{u}) ⟶
        Order.mundiciFunctor.{u}.obj (Order.universalGroupFunctor.{u}.obj (E ⊗ F)) ↦
        m (Interval.val ((eaTensorUnderAdjunction E).unit.app F y) x))
    (underGrAdjunction_unit_app_right E ((eaTensorUnderFunctor E).obj F))
  have h3 := congrArg (grMundiciAdjunction.{u}.unit.app (E ⊗ F : EffectCat.{u}))
    (eaTensorUnderAdjunction_unit_app_apply E F y x)
  have h4 := congrArg (fun m : (E ⊗ F : EffectCat.{u}) ⟶
        Order.mundiciFunctor.{u}.obj (Order.universalGroupFunctor.{u}.obj (E ⊗ F)) ↦
        m (Order.EATensor.tmul x y))
    (grMundiciAdjunction_unit_app (E ⊗ F : EffectCat.{u}))
  exact h1.trans (h2.trans (h3.trans h4))

/-- Ambient universal-group value of the unit of `adjSquareAdj₁ E`:
`((η₁.app F y) x).val = [x ⊗ y]`. -/
theorem adjSquareAdj₁_unit_app_apply_val (E F : EffectCat.{u}) (y : F) (x : E) :
    POInterval.val (Interval.val ((adjSquareAdj₁ E).unit.app F y) x) =
      Order.universalGroup.ofGr (E ⊗ F : EffectCat.{u}) (Order.EATensor.tmul x y) :=
  (congrArg POInterval.val (adjSquareAdj₁_unit_app_apply E F y x)).trans
    (Order.universalGroup.unitHom_coe (E ⊗ F : EffectCat.{u}) (Order.EATensor.tmul x y))

/-- Elementwise action of the unit of `adjSquareAdj₂ E` at `F : EffectCat.{u}`: evaluating
`((η₂.app F y).val) z` yields `z ⊗ [y]` in `Gr(E) ⊗ Gr(F)`. -/
@[simp] theorem adjSquareAdj₂_unit_app_apply (E F : EffectCat.{u}) (y : F)
    (z : Order.universalGroup E) :
    dsimp% (POInterval.val ((adjSquareAdj₂ E).unit.app F y)).val z =
      Order.POGTensor.tmul z (Order.universalGroup.ofGr F y) := by
  have h0 : (adjSquareAdj₂ E).unit.app F y =
      Order.mundiciFunctor.{u}.map
        ((upogTensorUnderAdjunction (Order.universalGroupFunctor.{u}.obj E)).unit.app
          (Order.universalGroupFunctor.{u}.obj F))
        (grMundiciAdjunction.{u}.unit.app F y) := by
    dsimp only [adjSquareAdj₂]
    exact (congrArg (fun k : F ⟶ _ ↦ k y) (Adjunction.comp_unit_app _ _ F)).trans
      (EffectCat.comp_apply (grMundiciAdjunction.{u}.unit.app F) _ y)
  have hm : POInterval.val ((adjSquareAdj₂ E).unit.app F y) =
      ((upogTensorUnderAdjunction (Order.universalGroupFunctor.{u}.obj E)).unit.app
        (Order.universalGroupFunctor.{u}.obj F))
        (POInterval.val (grMundiciAdjunction.{u}.unit.app F y)) := by
    let f := (upogTensorUnderAdjunction (Order.universalGroupFunctor.{u}.obj E)).unit.app
      (Order.universalGroupFunctor.{u}.obj F)
    have hmap := congrArg (fun m : Order.mundiciFunctor.{u}.obj _ ⟶
          Order.mundiciFunctor.{u}.obj _ ↦
          POInterval.val (m (grMundiciAdjunction.{u}.unit.app F y)))
      (Order.mundiciFunctor_map f)
    exact (congrArg POInterval.val h0).trans
      (hmap.trans (POInterval.mapHom_coe f.hom.toPointedPOGroupHom _))
  have hy : POInterval.val (grMundiciAdjunction.{u}.unit.app F y) =
      Order.universalGroup.ofGr F y := by
    have h1 := congrArg (fun k : F ⟶ Order.mundiciFunctor.{u}.obj
          (Order.universalGroupFunctor.{u}.obj F) ↦ POInterval.val (k y))
      (grMundiciAdjunction_unit_app F)
    exact h1.trans (Order.universalGroup.unitHom_coe F y)
  have hval := congrArg (fun u ↦ u.val z) (hm.trans (congrArg _ hy))
  exact hval.trans
    (upogTensorUnderAdjunction_unit_app_apply (Order.universalGroupFunctor.{u}.obj E)
      (Order.universalGroupFunctor.{u}.obj F) (Order.universalGroup.ofGr F y) z)

/-- Specialization of `adjSquareAdj₂_unit_app_apply` at generator `z = [x]` for `x : E`. -/
theorem adjSquareAdj₂_unit_app_apply_ofGr (E F : EffectCat.{u}) (y : F) (x : E) :
    (POInterval.val ((adjSquareAdj₂ E).unit.app F y)).val (Order.universalGroup.ofGr E x) =
      Order.POGTensor.tmul (Order.universalGroup.ofGr E x) (Order.universalGroup.ofGr F y) :=
  adjSquareAdj₂_unit_app_apply E F y (Order.universalGroup.ofGr E x)

end AdjunctionSquareDefs

/-! ### 3. Right-Adjoint Natural Isomorphism (`eq:iso`, `eq:adjNat`) -/

section RightAdjointIso

private noncomputable def intervalCast {E : Type*} [GeneralizedEffectAlgebra E] {a b : E}
    (hab : a = b) : EffectAlgebraIso (Interval a) (Interval b) := by
  subst hab; exact EffectAlgebraIso.refl (Interval a)

private lemma intervalCast_val {E : Type*} [GeneralizedEffectAlgebra E] {a b : E}
    (hab : a = b) (u : Interval a) : (intervalCast hab u).val = u.val := by
  subst hab; exact congrArg Interval.val (EffectAlgebraIso.refl_apply u)

private noncomputable def betaComponentIso (E : EffectCat.{u})
    (X : Under (Order.universalGroupFunctor.{u}.obj E)) :
    (adjSquareRight₂ E).obj X ≅ (adjSquareRight₁ E).obj X :=
  EffectCat.isoMk
    ((Order.intervalUniversalHomIso (E := E) X.hom.hom).symm.trans
      (intervalCast (underMundiciFunctor_obj_hom_toGEAHom_eq E X).symm))

private lemma betaComponentIso_hom_apply_val (E : EffectCat.{u})
    (X : Under (Order.universalGroupFunctor.{u}.obj E))
    (u : (adjSquareRight₂ E).obj X) (a : E) :
    POInterval.val (Interval.val ((betaComponentIso E X).hom u) a) =
      (POInterval.val u).val (Order.universalGroup.ofGr E a) := by
  let e1 : EffectAlgebraIso ((adjSquareRight₂ E).obj X)
      (Interval (Order.mundiciAdjunctionBar E X.hom.hom)) :=
    (Order.intervalUniversalHomIso (E := E) X.hom.hom).symm
  let e2 : EffectAlgebraIso (Interval (Order.mundiciAdjunctionBar E X.hom.hom))
      ((adjSquareRight₁ E).obj X) :=
    intervalCast (underMundiciFunctor_obj_hom_toGEAHom_eq E X).symm
  have h0a : (betaComponentIso E X).hom u = (e1.trans e2) u :=
    EffectCat.isoMk_hom_apply (E := (adjSquareRight₂ E).obj X)
      (F := (adjSquareRight₁ E).obj X) (e1.trans e2) u
  have h0b : (e1.trans e2) u = e2 (e1 u) := EffectAlgebraIso.trans_apply e1 e2 u
  have h1 : POInterval.val (Interval.val (e2 (e1 u)) a) =
      POInterval.val (Interval.val (e1 u) a) :=
    congrArg (fun g ↦ POInterval.val (g a))
      (intervalCast_val (underMundiciFunctor_obj_hom_toGEAHom_eq E X).symm (e1 u))
  exact (congrArg (fun y : (adjSquareRight₁ E).obj X ↦ POInterval.val (Interval.val y a))
      (h0a.trans h0b)).trans
    (h1.trans (Order.intervalUniversalHomIso_symm_coe (E := E) X.hom.hom u a))

/-- Natural isomorphism `β : adjSquareRight₂ E ≅ adjSquareRight₁ E` (`eq:iso`), identifying
`Γ([Gr(E), B]_h)` with `[E, Γ(B)]_{h̄}` via `Order.intervalUniversalHomIso`. -/
noncomputable def betaNatIso (E : EffectCat.{u}) :
    adjSquareRight₂ E ≅ adjSquareRight₁ E :=
  NatIso.ofComponents (betaComponentIso E) fun {X Y} k ↦ by
    apply EffectCat.ext; intro u
    apply Interval.ext; apply GEAHom.ext; intro a
    apply POInterval.ext
    rw [EffectCat.comp_apply, EffectCat.comp_apply]
    have hL : POInterval.val
        (Interval.val ((betaComponentIso E Y).hom ((adjSquareRight₂ E).map k u)) a) =
        k.right ((POInterval.val u).val (Order.universalGroup.ofGr E a)) := by
      have hb := betaComponentIso_hom_apply_val E Y ((adjSquareRight₂ E).map k u) a
      let f := (upogInternalHomUnderFunctor (Order.universalGroupFunctor.{u}.obj E)).map k
      have hm : POInterval.val ((adjSquareRight₂ E).map k u) = f (POInterval.val u) := by
        have hmap := congrArg (fun m : Order.mundiciFunctor.{u}.obj _ ⟶
              Order.mundiciFunctor.{u}.obj _ ↦ POInterval.val (m u))
          (Order.mundiciFunctor_map f)
        exact hmap.trans (POInterval.mapHom_coe f.hom.toPointedPOGroupHom u)
      have hfu := upogInternalHomUnderFunctor_map_apply
        (Order.universalGroupFunctor.{u}.obj E) k (POInterval.val u)
        (Order.universalGroup.ofGr E a)
      exact hb.trans ((congrArg (fun w ↦ w.val (Order.universalGroup.ofGr E a)) hm).trans hfu)
    have hR : POInterval.val
        (Interval.val ((adjSquareRight₁ E).map k ((betaComponentIso E X).hom u)) a) =
        k.right ((POInterval.val u).val (Order.universalGroup.ofGr E a)) := by
      have hm1 : Interval.val ((adjSquareRight₁ E).map k ((betaComponentIso E X).hom u)) a =
          ((underMundiciFunctor E).map k).right
            (Interval.val ((betaComponentIso E X).hom u) a) :=
        eaInternalHomUnderFunctor_map_apply_val ((underMundiciFunctor E).map k)
          ((betaComponentIso E X).hom u) a
      have hm2 : POInterval.val
          (((underMundiciFunctor E).map k).right
            (Interval.val ((betaComponentIso E X).hom u) a)) =
          k.right (POInterval.val (Interval.val ((betaComponentIso E X).hom u) a)) := by
        let x := Interval.val ((betaComponentIso E X).hom u) a
        have hmap := congrArg (fun m : Order.mundiciFunctor.{u}.obj X.right ⟶
              Order.mundiciFunctor.{u}.obj Y.right ↦ POInterval.val (m x))
          (Order.mundiciFunctor_map k.right)
        exact hmap.trans (POInterval.mapHom_coe k.right.hom.toPointedPOGroupHom x)
      exact (congrArg POInterval.val hm1).trans
        (hm2.trans (congrArg k.right (betaComponentIso_hom_apply_val E X u a)))
    exact hL.trans hR.symm

/-- Elementwise action of `(betaNatIso E).hom.app X` (`eq:adjNat`): for
`u ∈ Γ([Gr(E), X.right]_h)` and `a : E`, `((betaNatIso E).hom.app X u a).val = u.val ([a])`. -/
@[simp] theorem betaNatIso_hom_app_apply_val (E : EffectCat.{u})
    (X : Under (Order.universalGroupFunctor.{u}.obj E))
    (u : (adjSquareRight₂ E).obj X) (a : E) :
    POInterval.val (Interval.val (dsimp% (betaNatIso E).hom.app X u) a) =
      (POInterval.val u).val (Order.universalGroup.ofGr E a) :=
  betaComponentIso_hom_apply_val E X u a

/-- Elementwise action of `(betaNatIso E).inv.app X` on generators `[a]` for `a : E`. -/
@[simp] theorem betaNatIso_inv_app_apply_ofGr (E : EffectCat.{u})
    (X : Under (Order.universalGroupFunctor.{u}.obj E))
    (v : (adjSquareRight₁ E).obj X) (a : E) :
    dsimp% (POInterval.val ((betaNatIso E).inv.app X v)).val (Order.universalGroup.ofGr E a) =
      POInterval.val (Interval.val v a) := by
  have h := congrArg (fun y : (adjSquareRight₁ E).obj X ↦ POInterval.val (Interval.val y a))
    (congrArg (fun m : (adjSquareRight₁ E).obj X ⟶ (adjSquareRight₁ E).obj X ↦ m v)
      ((betaNatIso E).inv_hom_id_app X))
  rw [EffectCat.comp_apply, EffectCat.id_apply] at h
  exact (betaNatIso_hom_app_apply_val E X ((betaNatIso E).inv.app X v) a).symm.trans h

/-- Cutting correspondence (`eq:adjNat`): the effect algebra isomorphism `(betaNatIso E).app X`
identifies positive group homomorphisms `g : Gr(E) →+o X.right` with `0 ≤ g ≤ X.hom` (elements of
`Γ([Gr(E), X.right]_h)`) with generalized effect algebra homomorphisms `f : E → Γ(X.right)` with
`f ≤ h̄` via restriction `f(a).val = g([a])`. -/
theorem adj_cutting_correspondence (E : EffectCat.{u})
    (X : Under (Order.universalGroupFunctor.{u}.obj E)) :
    ∃ e : EffectAlgebraIso ((adjSquareRight₂ E).obj X) ((adjSquareRight₁ E).obj X),
      ∀ (u : (adjSquareRight₂ E).obj X) (a : E),
        POInterval.val (Interval.val (e u) a) =
          (POInterval.val u).val (Order.universalGroup.ofGr E a) :=
  ⟨EffectAlgebraIso.ofEffectAlgebraHom
      ((betaNatIso E).app X).hom.hom ((betaNatIso E).app X).inv.hom
      (fun u ↦ (EffectCat.comp_apply
        ((betaNatIso E).app X).hom ((betaNatIso E).app X).inv u).symm.trans
        ((congrArg
          (fun m : (adjSquareRight₂ E).obj X ⟶ (adjSquareRight₂ E).obj X ↦ m u)
          ((betaNatIso E).app X).hom_inv_id).trans (EffectCat.id_apply _ u)))
      (fun v ↦ (EffectCat.comp_apply
        ((betaNatIso E).app X).inv ((betaNatIso E).app X).hom v).symm.trans
        ((congrArg
          (fun m : (adjSquareRight₁ E).obj X ⟶ (adjSquareRight₁ E).obj X ↦ m v)
          ((betaNatIso E).app X).inv_hom_id).trans (EffectCat.id_apply _ v))),
    fun u a ↦ by
      rw [EffectAlgebraIso.ofEffectAlgebraHom_apply]
      exact betaNatIso_hom_app_apply_val E X u a⟩

end RightAdjointIso

/-! ### 4. Left-Adjoint Commutativity and `thm:thereIsIso` (`eq:isoGr`) -/

section LeftAdjointIso

/-- Conjugate natural isomorphism `adjSquareLeft₁ E ≅ adjSquareLeft₂ E` of `betaNatIso E` under
the adjunctions `adjSquareAdj₂ E` and `adjSquareAdj₁ E`. -/
noncomputable def leftAdjointSquareIso (E : EffectCat.{u}) :
    adjSquareLeft₁ E ≅ adjSquareLeft₂ E :=
  (CategoryTheory.conjugateIsoEquiv (adjSquareAdj₂ E) (adjSquareAdj₁ E)).symm (betaNatIso E)

/-- Definitional formula for `leftAdjointSquareIso`. -/
theorem leftAdjointSquareIso_def (E : EffectCat.{u}) :
    leftAdjointSquareIso E =
      (CategoryTheory.conjugateIsoEquiv (adjSquareAdj₂ E) (adjSquareAdj₁ E)).symm
        (betaNatIso E) := by
  dsimp only [leftAdjointSquareIso]

/-- Natural isomorphism `(E ⊗ -) ⋙ Gr ≅ Gr ⋙ (Gr(E) ⊗ -)` (`eq:isoGr`, natural in the second
argument), obtained by whiskering `leftAdjointSquareIso E` with `Under.forget (Gr E)`. -/
noncomputable def grTensorIsoNatRight (E : EffectCat.{u}) :
    eaTensorLeftFunctor E ⋙ Order.universalGroupFunctor.{u} ≅
      Order.universalGroupFunctor.{u} ⋙
        upogTensorLeftFunctor (Order.universalGroupFunctor.{u}.obj E) :=
  Functor.isoWhiskerRight (leftAdjointSquareIso E)
    (Under.forget (Order.universalGroupFunctor.{u}.obj E))

/-- Definitional formula for `grTensorIsoNatRight`. -/
theorem grTensorIsoNatRight_def (E : EffectCat.{u}) :
    grTensorIsoNatRight E =
      Functor.isoWhiskerRight (leftAdjointSquareIso E)
        (Under.forget (Order.universalGroupFunctor.{u}.obj E)) := by
  dsimp only [grTensorIsoNatRight]

/-- Explicit isomorphism `Gr(E ⊗ F) ≅ Gr(E) ⊗ Gr(F)` in `POGUnitCat.{u}` (`eq:isoGr`). -/
noncomputable def grTensorIso (E F : EffectCat.{u}) :
    Order.universalGroupFunctor.{u}.obj (E ⊗ F) ≅
      Order.universalGroupFunctor.{u}.obj E ⊗ Order.universalGroupFunctor.{u}.obj F :=
  (grTensorIsoNatRight E).app F

/-- Definitional formula for `grTensorIso`. -/
theorem grTensorIso_def (E F : EffectCat.{u}) :
    grTensorIso E F = (grTensorIsoNatRight E).app F := by
  dsimp only [grTensorIso]

/-- Forward morphism of `grTensorIso E F` equals the underlying morphism of
`(leftAdjointSquareIso E).hom.app F`. -/
@[simp] theorem grTensorIso_hom (E F : EffectCat.{u}) :
    (grTensorIso E F).hom = ((leftAdjointSquareIso E).hom.app F).right := by
  dsimp only [grTensorIso, grTensorIsoNatRight]
  rfl

/-- Inverse morphism of `grTensorIso E F` equals the underlying morphism of
`(leftAdjointSquareIso E).inv.app F`. -/
@[simp] theorem grTensorIso_inv (E F : EffectCat.{u}) :
    (grTensorIso E F).inv = ((leftAdjointSquareIso E).inv.app F).right := by
  dsimp only [grTensorIso, grTensorIsoNatRight]
  rfl

/-- Theorem `thm:thereIsIso`: for every `E : EffectCat.{u}`, there exist natural isomorphisms
`[Gr(E), -]_- ⋙ Γ ≅ Γ_under ⋙ [E, -]_-` (`eq:iso`) and
`(E ⊗ -) ⋙ Gr ≅ Gr ⋙ (Gr(E) ⊗ -)` (`eq:isoGr`). -/
theorem thm_thereIsIso (E : EffectCat.{u}) :
    Nonempty (adjSquareRight₂ E ≅ adjSquareRight₁ E) ∧
      Nonempty (eaTensorLeftFunctor E ⋙ Order.universalGroupFunctor.{u} ≅
        Order.universalGroupFunctor.{u} ⋙
          upogTensorLeftFunctor (Order.universalGroupFunctor.{u}.obj E)) :=
  ⟨⟨betaNatIso E⟩, ⟨grTensorIsoNatRight E⟩⟩

end LeftAdjointIso

end Papers.arxiv_2503_01365
