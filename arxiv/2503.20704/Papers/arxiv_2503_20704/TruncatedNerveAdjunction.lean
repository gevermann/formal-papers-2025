module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Carneiro, Emily Riehl, "Formalizing
   colimits in Cat", arXiv:2503.20704, https://arxiv.org/abs/2503.20704. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.CategoryTheory.Category.ReflQuiv

import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

/-!
# The 2-truncated nerve adjunction

This module formalizes the 2-truncated nerve adjunction $\mathrm{ho}_2 \dashv \mathrm{nerve}_2$
and the full faithfulness of the 2-truncated nerve functor $\mathrm{nerve}_2$ from Mario Carneiro
and Emily Riehl's paper *Formalizing colimits in Cat* (`arXiv:2503.20704`), in Lean with standard
axioms.

## Main declarations

- 1-truncation simplicial identities:
  `simplex_δ_zero_comp_σ_zero`, `simplex_δ_one_comp_σ_zero`,
  `sSet_δ_zero_σ_zero`, `sSet_δ_one_σ_zero`,
  `truncated_δ_zero_σ_zero`, `truncated_δ_one_σ_zero`.
- Free category on a quiver and reflexive quiver adjunctions:
  `freeQuivAdjunction`, `forgetReflQuivCompForgetToQuiv`,
  `freeRefl_quotient_respects_id`, `freeRefl_universal_equiv`,
  `freeReflAdjunction`, `freeReflAdjunction_counit_square`, `freeReflAdjunction_unit_square`,
  `freeReflAdjunction_right_triangle_via_forgetToQuiv`,
  `freeReflAdjunction_left_triangle_via_quotient`.
- Underlying reflexive quiver and 2-truncated homotopy category:
  `oneTruncation₂_id_edge`, `hoQuotientNatTrans`,
  `hoFunctor₂_quotient_respects_twoSimplex`, `hoFunctor₂_universal_equiv`.
- Naturality reduction and lifting into the 2-truncated nerve:
  `truncated₂_naturality_of_faces_degeneracies`,
  `toNerve₂Mk`, `oneTruncation₂_map_toNerve₂Mk`,
  `toNerve₂MkOfOneTruncation`, `oneTruncation₂_map_toNerve₂MkOfOneTruncation`, `toNerve₂_ext`.
- The 2-truncated nerve adjunction and full faithfulness:
  `nerve₂Adjunction`, `nerve₂Adjunction_counit_square`, `nerve₂Adjunction_unit_square`,
  `nerve₂Adjunction_right_triangle_via_oneTruncation`,
  `nerve₂Adjunction_left_triangle_via_quotient`,
  `nerveFunctor₂_faithful`, `functorOfNerve₂Map`, `nerveFunctor₂_map_functorOfNerve₂Map`,
  `nerveFunctor₂Full`, `nerveFunctor₂FullyFaithful`.

## Source correspondence

- Subsection 2.2 (The 2-truncated nerve adjunction):
  1-truncation simplicial identities, free-forgetful adjunctions for quivers and reflexive quivers,
  the universal property of `Cat.FreeRefl`, the explicit unit/counit squares and triangle
  identities for `ReflQuiv.adj`, the underlying reflexive quiver of a 2-truncated simplicial set,
  the universal property of `SSet.Truncated.hoFunctor₂`, the lifting and extensionality criteria
  into `Nerve.nerveFunctor₂`, the construction and triangle identities of `nerve₂Adjunction`, and
  the faithfulness and fullness of `Nerve.nerveFunctor₂`.
- Subsections 3.3–3.4 (Proving functoriality and naturality):
  naturality reduction on 2-truncated simplicial sets via faces and degeneracies, and explicit
  functor reconstruction `functorOfNerve₂Map` witnessing fullness of `Nerve.nerveFunctor₂`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_20704

open CategoryTheory Nerve SimplicialObject.Truncated
  SimplexCategory.Truncated Opposite

open scoped Simplicial

universe u v u₂ v₂

private lemma mk₁_homOfEq {C : Type*} [Category* C] {X Y X' Y' : C}
    (f : X ⟶ Y) (hX : X = X') (hY : Y = Y') :
    ComposableArrows.mk₁ (Quiver.homOfEq f hX hY) = ComposableArrows.mk₁ f := by
  subst hX hY
  rfl

private lemma eqToHom_comp_eq_self {C : Type*} [Category* C] {X Y : C}
    (hX : X = X) (hY : Y = Y) (f : X ⟶ Y) :
    eqToHom hX ≫ f ≫ eqToHom hY = f := by
  simp

private lemma nerveHomEquiv_symm_eqToHom_edge {D : Type*} [Category* D]
    {x₀ x₁ : (nerve D) _⦋0⦌} {X' Y' : D}
    (hX : nerveEquiv x₀ = X') (f : X' ⟶ Y') (hY : Y' = nerveEquiv x₁) :
    (nerve.homEquiv.symm (eqToHom hX ≫ f ≫ eqToHom hY)).edge =
      ComposableArrows.mk₁ f := by
  subst hX hY
  simp
  rfl

/-! ### 1-truncation simplicial identities -/

/-- In diagrammatic composition order, the 0th face map `[0] ⟶ [1]` followed by the 0th
degeneracy map `[1] ⟶ [0]` is the identity on `[0]`. -/
theorem simplex_δ_zero_comp_σ_zero :
    SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ :=
  SimplexCategory.δ_comp_σ_self

/-- In diagrammatic composition order, the 1st face map `[0] ⟶ [1]` followed by the 0th
degeneracy map `[1] ⟶ [0]` is the identity on `[0]`. -/
theorem simplex_δ_one_comp_σ_zero :
    SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ :=
  SimplexCategory.δ_comp_σ_succ

/-- In any simplicial set `X`, applying the 0th face map to a degenerate 1-simplex `σ₀ x`
returns `x`. -/
theorem sSet_δ_zero_σ_zero (X : SSet.{u}) (x : X _⦋0⦌) :
    X.δ (0 : Fin 2) (X.σ (0 : Fin 1) x) = x := by
  change X.map (SimplexCategory.δ (0 : Fin 2)).op
    (X.map (SimplexCategory.σ (0 : Fin 1)).op x) = x
  rw [← Functor.map_comp_apply, ← op_comp, simplex_δ_zero_comp_σ_zero]
  simp

/-- In any simplicial set `X`, applying the 1st face map to a degenerate 1-simplex `σ₀ x`
returns `x`. -/
theorem sSet_δ_one_σ_zero (X : SSet.{u}) (x : X _⦋0⦌) :
    X.δ (1 : Fin 2) (X.σ (0 : Fin 1) x) = x := by
  change X.map (SimplexCategory.δ (1 : Fin 2)).op
    (X.map (SimplexCategory.σ (0 : Fin 1)).op x) = x
  rw [← Functor.map_comp_apply, ← op_comp, simplex_δ_one_comp_σ_zero]
  simp

/-- In any 2-truncated simplicial set `X`, applying the 0th face map to the 0th degeneracy of a
0-simplex `x` returns `x`. -/
theorem truncated_δ_zero_σ_zero (X : SSet.Truncated.{u} 2) (x : X _⦋0⦌₂) :
    X.map (SimplexCategory.Truncated.δ₂ (n := 0) 0).op
      (X.map (SimplexCategory.Truncated.σ₂ (n := 0) 0).op x) = x := by
  rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.Truncated.δ₂_zero_comp_σ₂_zero]
  simp

/-- In any 2-truncated simplicial set `X`, applying the 1st face map to the 0th degeneracy of a
0-simplex `x` returns `x`. -/
theorem truncated_δ_one_σ_zero (X : SSet.Truncated.{u} 2) (x : X _⦋0⦌₂) :
    X.map (SimplexCategory.Truncated.δ₂ (n := 0) 1).op
      (X.map (SimplexCategory.Truncated.σ₂ (n := 0) 0).op x) = x := by
  rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.Truncated.δ₂_one_comp_σ₂_zero]
  simp

/-! ### Free categories on quivers and reflexive quivers -/

/-- The free category on a quiver is left adjoint to the forgetful functor from categories to
quivers. -/
def freeQuivAdjunction : Cat.free.{max u v, u} ⊣ Quiv.forget :=
  Quiv.adj

/-- Forgetting a category to a reflexive quiver and then to its underlying quiver agrees
definitionally with forgetting directly to its underlying quiver. -/
theorem forgetReflQuivCompForgetToQuiv :
    ReflQuiv.forget.{v, u} ⋙ ReflQuiv.forgetToQuiv = Quiv.forget :=
  rfl

/-- The quotient functor from the path category `Paths V` to `Cat.FreeRefl V` sends each specified
reflexivity arrow `𝟙rq x` to the identity morphism at `x`. -/
theorem freeRefl_quotient_respects_id (V : Type u) [ReflQuiver.{v} V] (x : V) :
    (Cat.FreeRefl.quotientFunctor V).map (Quiver.Hom.toPath (𝟙rq x)) = 𝟙 _ :=
  Cat.FreeRefl.quotientFunctor_map_id V x

/-- Universal property of the free category `Cat.FreeRefl V` on a reflexive quiver `V`: functors
out of `Cat.FreeRefl V` correspond bijectively to functors out of the path category `Paths V` that
send every specified reflexivity arrow `𝟙rq x` to an identity morphism. -/
def freeRefl_universal_equiv (V : Type u) [ReflQuiver.{v} V]
    (D : Type u₂) [Category.{v₂} D] :
    (Cat.FreeRefl V ⥤ D) ≃
      { F : Paths V ⥤ D //
        ∀ x : V, F.map (Quiver.Hom.toPath (𝟙rq x)) = 𝟙 (F.obj x) } where
  toFun G :=
    ⟨Cat.FreeRefl.quotientFunctor V ⋙ G, fun x ↦ by
      change G.map ((Cat.FreeRefl.quotientFunctor V).map (Quiver.Hom.toPath (𝟙rq x))) =
        𝟙 (G.obj ((Cat.FreeRefl.quotientFunctor V).obj x))
      rw [freeRefl_quotient_respects_id]
      exact G.map_id _⟩
  invFun F :=
    CategoryTheory.Quotient.lift _ F.1 (by
      rintro _ _ _ _ ⟨⟩
      exact (F.2 _).trans (F.1.map_id _).symm)
  left_inv G := Cat.FreeRefl.lift_unique' _ _ rfl
  right_inv F :=
    Subtype.ext (CategoryTheory.Quotient.lift_spec _ F.1 (by
      rintro _ _ _ _ ⟨⟩
      exact (F.2 _).trans (F.1.map_id _).symm))

@[simp]
theorem freeRefl_universal_equiv_apply (V : Type u) [ReflQuiver.{v} V]
    (D : Type u₂) [Category.{v₂} D] (G : Cat.FreeRefl V ⥤ D) :
    (freeRefl_universal_equiv V D G).1 = Cat.FreeRefl.quotientFunctor V ⋙ G :=
  rfl

@[simp]
theorem freeRefl_universal_equiv_symm_comp (V : Type u) [ReflQuiver.{v} V]
    (D : Type u₂) [Category.{v₂} D]
    (F : { F : Paths V ⥤ D // ∀ x : V, F.map (Quiver.Hom.toPath (𝟙rq x)) = 𝟙 (F.obj x) }) :
    Cat.FreeRefl.quotientFunctor V ⋙ (freeRefl_universal_equiv V D).symm F = F.1 :=
  CategoryTheory.Quotient.lift_spec _ F.1 (by
    rintro _ _ _ _ ⟨⟩
    exact (F.2 _).trans (F.1.map_id _).symm)

@[simp]
theorem freeRefl_universal_equiv_symm_obj (V : Type u) [ReflQuiver.{v} V]
    (D : Type u₂) [Category.{v₂} D]
    (F : { F : Paths V ⥤ D // ∀ x : V, F.map (Quiver.Hom.toPath (𝟙rq x)) = 𝟙 (F.obj x) })
    (x : Paths V) :
    ((freeRefl_universal_equiv V D).symm F).obj ((Cat.FreeRefl.quotientFunctor V).obj x) =
      F.1.obj x :=
  CategoryTheory.Quotient.lift_obj_functor_obj _ F.1 (by
    rintro _ _ _ _ ⟨⟩
    exact (F.2 _).trans (F.1.map_id _).symm) x

@[simp]
theorem freeRefl_universal_equiv_symm_map (V : Type u) [ReflQuiver.{v} V]
    (D : Type u₂) [Category.{v₂} D]
    (F : { F : Paths V ⥤ D // ∀ x : V, F.map (Quiver.Hom.toPath (𝟙rq x)) = 𝟙 (F.obj x) })
    {x y : Paths V} (p : x ⟶ y) :
    ((freeRefl_universal_equiv V D).symm F).map ((Cat.FreeRefl.quotientFunctor V).map p) =
      F.1.map p :=
  CategoryTheory.Quotient.lift_map_functor_map _ F.1 (by
    rintro _ _ _ _ ⟨⟩
    exact (F.2 _).trans (F.1.map_id _).symm) p

/-- The free category on a reflexive quiver is left adjoint to the forgetful functor from
categories to reflexive quivers. -/
def freeReflAdjunction : Cat.freeRefl.{max u v, u} ⊣ ReflQuiv.forget :=
  ReflQuiv.adj

/-- Defining commutative square for the counit of `Cat.freeRefl ⊣ ReflQuiv.forget` in terms of
the counit of `Cat.free ⊣ Quiv.forget` and the quotient natural transformation
`Cat.freeReflNatTrans`. -/
theorem freeReflAdjunction_counit_square (C : Type u) [Category.{max u v} C] :
    Cat.freeReflNatTrans.app (ReflQuiv.forget.obj (Cat.of C)) ≫
      ReflQuiv.adj.counit.app (Cat.of C) = Quiv.adj.counit.app (Cat.of C) :=
  Cat.ext (ReflQuiv.adj.counit.comp_app_eq C)

/-- Defining commutative square for the unit of `Cat.freeRefl ⊣ ReflQuiv.forget` in terms of
the unit of `Cat.free ⊣ Quiv.forget` and `Cat.freeReflNatTrans`. -/
theorem freeReflAdjunction_unit_square (Q : ReflQuiv.{max u v, u}) :
    ReflQuiv.forgetToQuiv.map (ReflQuiv.adj.unit.app Q) =
      Quiv.adj.unit.app (ReflQuiv.forgetToQuiv.obj Q) ≫
        Quiv.forget.map (Cat.freeReflNatTrans.app Q) :=
  ReflQuiv.adj.unit.map_app_eq Q

/-- Right triangle identity for `Cat.freeRefl ⊣ ReflQuiv.forget`, deduced by applying the
faithful functor `ReflQuiv.forgetToQuiv` and chasing the unit and counit squares into the right
triangle identity for `Cat.free ⊣ Quiv.forget`. -/
theorem freeReflAdjunction_right_triangle_via_forgetToQuiv (C : Cat.{max u v, u}) :
    ReflQuiv.adj.unit.app (ReflQuiv.forget.obj C) ≫
      ReflQuiv.forget.map (ReflQuiv.adj.counit.app C) = 𝟙 (ReflQuiv.forget.obj C) := by
  rcases C with ⟨C, _⟩
  apply ReflQuiv.forgetToQuiv.{max u v, u}.map_injective
  have s1 :
      ReflQuiv.forgetToQuiv.{max u v, u}.map
          (ReflQuiv.adj.{max u v, u}.unit.app (ReflQuiv.forget.{max u v, u}.obj (Cat.of C)) ≫
            ReflQuiv.forget.{max u v, u}.map (ReflQuiv.adj.{max u v, u}.counit.app (Cat.of C))) =
        Quiv.adj.{max u v, u}.unit.app (Quiv.forget.{max u v, u}.obj (Cat.of C)) ≫
          (Quiv.forget.{max u v, u}.map
            (Cat.freeReflNatTrans.app (ReflQuiv.forget.{max u v, u}.obj (Cat.of C))) ≫
            Quiv.forget.{max u v, u}.map (ReflQuiv.adj.{max u v, u}.counit.app (Cat.of C))) :=
    (ReflQuiv.forgetToQuiv.{max u v, u}.map_comp _ _).trans
      ((congrArg (· ≫ ReflQuiv.forgetToQuiv.{max u v, u}.map
          (ReflQuiv.forget.{max u v, u}.map (ReflQuiv.adj.{max u v, u}.counit.app (Cat.of C))))
        (freeReflAdjunction_unit_square (ReflQuiv.forget.{max u v, u}.obj (Cat.of C)))).trans
        (Category.assoc _ _ _))
  have s2 :
      Quiv.adj.{max u v, u}.unit.app (Quiv.forget.{max u v, u}.obj (Cat.of C)) ≫
          (Quiv.forget.{max u v, u}.map
            (Cat.freeReflNatTrans.app (ReflQuiv.forget.{max u v, u}.obj (Cat.of C))) ≫
            Quiv.forget.{max u v, u}.map (ReflQuiv.adj.{max u v, u}.counit.app (Cat.of C))) =
        Quiv.adj.{max u v, u}.unit.app (Quiv.forget.{max u v, u}.obj (Cat.of C)) ≫
          Quiv.forget.{max u v, u}.map (Quiv.adj.{max u v, u}.counit.app (Cat.of C)) :=
    congrArg (Quiv.adj.{max u v, u}.unit.app (Quiv.forget.{max u v, u}.obj (Cat.of C)) ≫ ·)
      ((Quiv.forget.{max u v, u}.map_comp _ _).symm.trans
        (congrArg Quiv.forget.{max u v, u}.map (freeReflAdjunction_counit_square C)))
  have htri :
      Quiv.adj.{max u v, u}.unit.app (Quiv.forget.{max u v, u}.obj (Cat.of C)) ≫
          Quiv.forget.{max u v, u}.map (Quiv.adj.{max u v, u}.counit.app (Cat.of C)) =
        𝟙 (Quiv.forget.{max u v, u}.obj (Cat.of C)) :=
    Quiv.adj.{max u v, u}.right_triangle_components (Cat.of C)
  have s3 :
      Quiv.adj.{max u v, u}.unit.app (Quiv.forget.{max u v, u}.obj (Cat.of C)) ≫
          Quiv.forget.{max u v, u}.map (Quiv.adj.{max u v, u}.counit.app (Cat.of C)) =
        ReflQuiv.forgetToQuiv.{max u v, u}.map
          (𝟙 (ReflQuiv.forget.{max u v, u}.obj (Cat.of C))) :=
    htri.trans
      (ReflQuiv.forgetToQuiv.{max u v, u}.map_id
        (ReflQuiv.forget.{max u v, u}.obj (Cat.of C))).symm
  exact s1.trans (s2.trans s3)

/-- Left triangle identity for `Cat.freeRefl ⊣ ReflQuiv.forget`, deduced by precomposing with the
quotient functor `Cat.freeReflNatTrans.app Q` and chasing naturality and the unit/counit squares
into the left triangle identity for `Cat.free ⊣ Quiv.forget`. -/
theorem freeReflAdjunction_left_triangle_via_quotient (Q : ReflQuiv.{max u v, u}) :
    Cat.freeRefl.map (ReflQuiv.adj.unit.app Q) ≫
      ReflQuiv.adj.counit.app (Cat.freeRefl.obj Q) = 𝟙 (Cat.freeRefl.obj Q) := by
  rcases Q with ⟨Q, _⟩
  apply Cat.ext
  apply Cat.FreeRefl.lift_unique'
  change (Cat.freeReflNatTrans.app (ReflQuiv.of Q) ≫
    (Cat.freeRefl.map (ReflQuiv.adj.unit.app (ReflQuiv.of Q)) ≫
      ReflQuiv.adj.counit.app (Cat.freeRefl.obj (ReflQuiv.of Q)))).toFunctor =
    (Cat.freeReflNatTrans.app (ReflQuiv.of Q) ≫
      𝟙 (Cat.freeRefl.obj (ReflQuiv.of Q))).toFunctor
  congr 1
  have s1 :
      Cat.freeReflNatTrans.app (ReflQuiv.of Q) ≫
          (Cat.freeRefl.{max u v, u}.map (ReflQuiv.adj.{max u v, u}.unit.app (ReflQuiv.of Q)) ≫
            ReflQuiv.adj.{max u v, u}.counit.app (Cat.freeRefl.{max u v, u}.obj (ReflQuiv.of Q))) =
        Cat.free.{max u v, u}.map
            (ReflQuiv.forgetToQuiv.{max u v, u}.map
              (ReflQuiv.adj.{max u v, u}.unit.app (ReflQuiv.of Q))) ≫
          (Cat.freeReflNatTrans.app
              (ReflQuiv.forget.{max u v, u}.obj (Cat.freeRefl.{max u v, u}.obj (ReflQuiv.of Q))) ≫
            ReflQuiv.adj.{max u v, u}.counit.app
              (Cat.freeRefl.{max u v, u}.obj (ReflQuiv.of Q))) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ReflQuiv.adj.{max u v, u}.counit.app
          (Cat.freeRefl.{max u v, u}.obj (ReflQuiv.of Q)))
        (Cat.freeReflNatTrans.naturality
          (ReflQuiv.adj.{max u v, u}.unit.app (ReflQuiv.of Q))).symm).trans
        (Category.assoc _ _ _))
  have s2 :
      Cat.free.{max u v, u}.map
            (ReflQuiv.forgetToQuiv.{max u v, u}.map
              (ReflQuiv.adj.{max u v, u}.unit.app (ReflQuiv.of Q))) ≫
          (Cat.freeReflNatTrans.app
              (ReflQuiv.forget.{max u v, u}.obj (Cat.freeRefl.{max u v, u}.obj (ReflQuiv.of Q))) ≫
            ReflQuiv.adj.{max u v, u}.counit.app
              (Cat.freeRefl.{max u v, u}.obj (ReflQuiv.of Q))) =
        (Cat.free.{max u v, u}.map (Quiv.adj.{max u v, u}.unit.app (Quiv.of Q)) ≫
          Cat.free.{max u v, u}.map
            (Quiv.forget.{max u v, u}.map (Cat.freeReflNatTrans.app (ReflQuiv.of Q)))) ≫
          Quiv.adj.{max u v, u}.counit.app (Cat.freeRefl.{max u v, u}.obj (ReflQuiv.of Q)) :=
    congrArg₂ (· ≫ ·)
      ((congrArg Cat.free.{max u v, u}.map
          (freeReflAdjunction_unit_square (ReflQuiv.of Q))).trans
        (Cat.free.{max u v, u}.map_comp _ _))
      (freeReflAdjunction_counit_square (Cat.FreeRefl Q))
  have hnat :
      Cat.free.{max u v, u}.map
          (Quiv.forget.{max u v, u}.map (Cat.freeReflNatTrans.app (ReflQuiv.of Q))) ≫
          Quiv.adj.{max u v, u}.counit.app (Cat.freeRefl.{max u v, u}.obj (ReflQuiv.of Q)) =
        Quiv.adj.{max u v, u}.counit.app (Cat.free.{max u v, u}.obj (Quiv.of Q)) ≫
          Cat.freeReflNatTrans.app (ReflQuiv.of Q) :=
    Quiv.adj.{max u v, u}.counit.naturality (Cat.freeReflNatTrans.app (ReflQuiv.of Q))
  have s3 :
      (Cat.free.{max u v, u}.map (Quiv.adj.{max u v, u}.unit.app (Quiv.of Q)) ≫
          Cat.free.{max u v, u}.map
            (Quiv.forget.{max u v, u}.map (Cat.freeReflNatTrans.app (ReflQuiv.of Q)))) ≫
          Quiv.adj.{max u v, u}.counit.app (Cat.freeRefl.{max u v, u}.obj (ReflQuiv.of Q)) =
        (Cat.free.{max u v, u}.map (Quiv.adj.{max u v, u}.unit.app (Quiv.of Q)) ≫
          Quiv.adj.{max u v, u}.counit.app (Cat.free.{max u v, u}.obj (Quiv.of Q))) ≫
          Cat.freeReflNatTrans.app (ReflQuiv.of Q) :=
    (Category.assoc _ _ _).trans
      ((congrArg (Cat.free.{max u v, u}.map (Quiv.adj.{max u v, u}.unit.app (Quiv.of Q)) ≫ ·)
        hnat).trans (Category.assoc _ _ _).symm)
  have s4 :
      (Cat.free.{max u v, u}.map (Quiv.adj.{max u v, u}.unit.app (Quiv.of Q)) ≫
          Quiv.adj.{max u v, u}.counit.app (Cat.free.{max u v, u}.obj (Quiv.of Q))) ≫
          Cat.freeReflNatTrans.app (ReflQuiv.of Q) =
        Cat.freeReflNatTrans.app (ReflQuiv.of Q) ≫
          𝟙 (Cat.freeRefl.{max u v, u}.obj (ReflQuiv.of Q)) :=
    (congrArg (· ≫ Cat.freeReflNatTrans.app (ReflQuiv.of Q))
      (Quiv.adj.{max u v, u}.left_triangle_components (Quiv.of Q))).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  exact s1.trans (s2.trans (s3.trans s4))

/-! ### Underlying reflexive quiver and 2-truncated homotopy category -/

/-- In the underlying reflexive quiver `SSet.OneTruncation₂ X` of a 2-truncated simplicial set
`X`, the underlying 1-simplex of the identity arrow `𝟙rq x` is the 0th degeneracy `σ₀ x`. -/
theorem oneTruncation₂_id_edge (X : SSet.Truncated.{u} 2) (x : SSet.OneTruncation₂ X) :
    (𝟙rq x : SSet.Truncated.Edge x x).edge =
      X.map (SimplexCategory.Truncated.σ₂ (n := 0) 0).op x :=
  rfl

/-- The quotient natural transformation
`SSet.oneTruncation₂ ⋙ Cat.freeRefl ⟶ SSet.Truncated.hoFunctor₂`
carrying the free category on the 1-truncation of `X` to the 2-truncated homotopy category of
`X`. -/
def hoQuotientNatTrans :
    SSet.oneTruncation₂.{u} ⋙ Cat.freeRefl ⟶ SSet.Truncated.hoFunctor₂.{u} where
  app X := (SSet.Truncated.HomotopyCategory.quotientFunctor X).toCatHom
  naturality _ _ f := Cat.ext (SSet.Truncated.hoFunctor₂_naturality f)

@[simp]
theorem hoQuotientNatTrans_app (X : SSet.Truncated.{u} 2) :
    hoQuotientNatTrans.app X =
      (SSet.Truncated.HomotopyCategory.quotientFunctor X).toCatHom :=
  rfl

/-- For every 2-simplex `σ` of a 2-truncated simplicial set `X`, the quotient functor into
`X.HomotopyCategory` identifies the composite of the spine edges `ev01₂ σ` and `ev12₂ σ` with
the diagonal edge `ev02₂ σ`. -/
theorem hoFunctor₂_quotient_respects_twoSimplex (X : SSet.Truncated.{u} 2) (σ : X _⦋2⦌₂) :
    (SSet.Truncated.HomotopyCategory.quotientFunctor X).map
        (Cat.FreeRefl.homMk (SSet.Truncated.ev01₂ σ) ≫
          Cat.FreeRefl.homMk (SSet.Truncated.ev12₂ σ)) =
      (SSet.Truncated.HomotopyCategory.quotientFunctor X).map
        (Cat.FreeRefl.homMk (SSet.Truncated.ev02₂ σ)) := by
  rw [Functor.map_comp]
  exact SSet.Truncated.HomotopyCategory.homMk_comp_homMk
    { simplex := σ, d₂ := rfl, d₀ := rfl, d₁ := rfl }

/-- Universal property of the 2-truncated homotopy category `X.HomotopyCategory`: functors out
of `X.HomotopyCategory` correspond bijectively to functors out of
`Cat.FreeRefl (SSet.OneTruncation₂ X)` that send the diagonal edge `ev02₂ σ` of every 2-simplex
`σ` to the composite of its spine edges `ev01₂ σ` and `ev12₂ σ`. -/
def hoFunctor₂_universal_equiv (X : SSet.Truncated.{u} 2)
    (D : Type u₂) [Category.{v₂} D] :
    (X.HomotopyCategory ⥤ D) ≃
      { F : Cat.FreeRefl (SSet.OneTruncation₂ X) ⥤ D //
        ∀ σ : X _⦋2⦌₂,
          F.map (Cat.FreeRefl.homMk (SSet.Truncated.ev02₂ σ)) =
            F.map (Cat.FreeRefl.homMk (SSet.Truncated.ev01₂ σ)) ≫
              F.map (Cat.FreeRefl.homMk (SSet.Truncated.ev12₂ σ)) } where
  toFun G :=
    ⟨SSet.Truncated.HomotopyCategory.quotientFunctor X ⋙ G, fun σ ↦ by
      dsimp
      rw [← G.map_comp, ← Functor.map_comp, hoFunctor₂_quotient_respects_twoSimplex X σ]⟩
  invFun F :=
    CategoryTheory.Quotient.lift (SSet.OneTruncation₂.HoRel₂ X) F.1 (by
      rintro z₀ z₂ f g h
      cases h with
      | @of_compStruct x₀ x₁ x₂ e₀₁ e₁₂ e₀₂ hc =>
        rcases hc with ⟨σ, hd₂, hd₀, hd₁⟩
        have hx₀ : x₀ = SSet.Truncated.ev0₂ σ := by
          change x₀ = X.map (SimplexCategory.Truncated.δ₂ (n := 0) 1 ≫
            SimplexCategory.Truncated.δ₂ (n := 1) 1).op σ
          rw [op_comp, Functor.map_comp_apply, hd₁, e₀₂.src_eq]
        have hx₁ : x₁ = SSet.Truncated.ev1₂ σ := by
          change x₁ = X.map (SimplexCategory.Truncated.δ₂ (n := 0) 0 ≫
            SimplexCategory.Truncated.δ₂ (n := 1) 2).op σ
          rw [op_comp, Functor.map_comp_apply, hd₂, e₀₁.tgt_eq]
        have hx₂ : x₂ = SSet.Truncated.ev2₂ σ := by
          change x₂ = X.map (SimplexCategory.Truncated.δ₂ (n := 0) 0 ≫
            SimplexCategory.Truncated.δ₂ (n := 1) 1).op σ
          rw [op_comp, Functor.map_comp_apply, hd₁, e₀₂.tgt_eq]
        obtain rfl := hx₀
        obtain rfl := hx₁
        obtain rfl := hx₂
        obtain rfl : e₀₁ = SSet.Truncated.ev01₂ σ := SSet.Truncated.Edge.ext hd₂.symm
        obtain rfl : e₁₂ = SSet.Truncated.ev12₂ σ := SSet.Truncated.Edge.ext hd₀.symm
        obtain rfl : e₀₂ = SSet.Truncated.ev02₂ σ := SSet.Truncated.Edge.ext hd₁.symm
        have hq :
            (Cat.FreeRefl.quotientFunctor (SSet.OneTruncation₂ X)).map
                (Quiver.Hom.toPath (SSet.Truncated.ev01₂ σ) ≫
                  Quiver.Hom.toPath (SSet.Truncated.ev12₂ σ)) =
              Cat.FreeRefl.homMk (SSet.Truncated.ev01₂ σ) ≫
                Cat.FreeRefl.homMk (SSet.Truncated.ev12₂ σ) :=
          Functor.map_comp _ _ _
        exact ((congrArg F.1.map hq).trans (F.1.map_comp _ _)).trans (F.2 σ).symm)
  left_inv G := SSet.Truncated.HomotopyCategory.lift_unique' X _ G rfl
  right_inv F :=
    Subtype.ext (CategoryTheory.Quotient.lift_spec (SSet.OneTruncation₂.HoRel₂ X) F.1 (by
      rintro z₀ z₂ f g h
      cases h with
      | @of_compStruct x₀ x₁ x₂ e₀₁ e₁₂ e₀₂ hc =>
        rcases hc with ⟨σ, hd₂, hd₀, hd₁⟩
        have hx₀ : x₀ = SSet.Truncated.ev0₂ σ := by
          change x₀ = X.map (SimplexCategory.Truncated.δ₂ (n := 0) 1 ≫
            SimplexCategory.Truncated.δ₂ (n := 1) 1).op σ
          rw [op_comp, Functor.map_comp_apply, hd₁, e₀₂.src_eq]
        have hx₁ : x₁ = SSet.Truncated.ev1₂ σ := by
          change x₁ = X.map (SimplexCategory.Truncated.δ₂ (n := 0) 0 ≫
            SimplexCategory.Truncated.δ₂ (n := 1) 2).op σ
          rw [op_comp, Functor.map_comp_apply, hd₂, e₀₁.tgt_eq]
        have hx₂ : x₂ = SSet.Truncated.ev2₂ σ := by
          change x₂ = X.map (SimplexCategory.Truncated.δ₂ (n := 0) 0 ≫
            SimplexCategory.Truncated.δ₂ (n := 1) 1).op σ
          rw [op_comp, Functor.map_comp_apply, hd₁, e₀₂.tgt_eq]
        obtain rfl := hx₀
        obtain rfl := hx₁
        obtain rfl := hx₂
        obtain rfl : e₀₁ = SSet.Truncated.ev01₂ σ := SSet.Truncated.Edge.ext hd₂.symm
        obtain rfl : e₁₂ = SSet.Truncated.ev12₂ σ := SSet.Truncated.Edge.ext hd₀.symm
        obtain rfl : e₀₂ = SSet.Truncated.ev02₂ σ := SSet.Truncated.Edge.ext hd₁.symm
        have hq :
            (Cat.FreeRefl.quotientFunctor (SSet.OneTruncation₂ X)).map
                (Quiver.Hom.toPath (SSet.Truncated.ev01₂ σ) ≫
                  Quiver.Hom.toPath (SSet.Truncated.ev12₂ σ)) =
              Cat.FreeRefl.homMk (SSet.Truncated.ev01₂ σ) ≫
                Cat.FreeRefl.homMk (SSet.Truncated.ev12₂ σ) :=
          Functor.map_comp _ _ _
        exact ((congrArg F.1.map hq).trans (F.1.map_comp _ _)).trans (F.2 σ).symm))

@[simp]
theorem hoFunctor₂_universal_equiv_apply (X : SSet.Truncated.{u} 2)
    (D : Type u₂) [Category.{v₂} D] (G : X.HomotopyCategory ⥤ D) :
    (hoFunctor₂_universal_equiv X D G).1 =
      SSet.Truncated.HomotopyCategory.quotientFunctor X ⋙ G :=
  rfl

@[simp]
theorem hoFunctor₂_universal_equiv_symm_comp (X : SSet.Truncated.{u} 2)
    (D : Type u₂) [Category.{v₂} D]
    (F : { F : Cat.FreeRefl (SSet.OneTruncation₂ X) ⥤ D //
      ∀ σ : X _⦋2⦌₂,
        F.map (Cat.FreeRefl.homMk (SSet.Truncated.ev02₂ σ)) =
          F.map (Cat.FreeRefl.homMk (SSet.Truncated.ev01₂ σ)) ≫
            F.map (Cat.FreeRefl.homMk (SSet.Truncated.ev12₂ σ)) }) :
    SSet.Truncated.HomotopyCategory.quotientFunctor X ⋙
      (hoFunctor₂_universal_equiv X D).symm F = F.1 :=
  congrArg Subtype.val ((hoFunctor₂_universal_equiv X D).right_inv F)

@[simp]
theorem hoFunctor₂_universal_equiv_symm_obj (X : SSet.Truncated.{u} 2)
    (D : Type u₂) [Category.{v₂} D]
    (F : { F : Cat.FreeRefl (SSet.OneTruncation₂ X) ⥤ D //
      ∀ σ : X _⦋2⦌₂,
        F.map (Cat.FreeRefl.homMk (SSet.Truncated.ev02₂ σ)) =
          F.map (Cat.FreeRefl.homMk (SSet.Truncated.ev01₂ σ)) ≫
            F.map (Cat.FreeRefl.homMk (SSet.Truncated.ev12₂ σ)) })
    (x : Cat.FreeRefl (SSet.OneTruncation₂ X)) :
    ((hoFunctor₂_universal_equiv X D).symm F).obj
        ((SSet.Truncated.HomotopyCategory.quotientFunctor X).obj x) = F.1.obj x :=
  CategoryTheory.Functor.congr_obj (hoFunctor₂_universal_equiv_symm_comp X D F) x

@[simp]
theorem hoFunctor₂_universal_equiv_symm_map (X : SSet.Truncated.{u} 2)
    (D : Type u₂) [Category.{v₂} D]
    (F : { F : Cat.FreeRefl (SSet.OneTruncation₂ X) ⥤ D //
      ∀ σ : X _⦋2⦌₂,
        F.map (Cat.FreeRefl.homMk (SSet.Truncated.ev02₂ σ)) =
          F.map (Cat.FreeRefl.homMk (SSet.Truncated.ev01₂ σ)) ≫
            F.map (Cat.FreeRefl.homMk (SSet.Truncated.ev12₂ σ)) })
    {x y : Cat.FreeRefl (SSet.OneTruncation₂ X)} (f : x ⟶ y) :
    ((hoFunctor₂_universal_equiv X D).symm F).map
        ((SSet.Truncated.HomotopyCategory.quotientFunctor X).map f) = F.1.map f := by
  have h := CategoryTheory.Functor.congr_hom (hoFunctor₂_universal_equiv_symm_comp X D F) f
  exact h.trans (eqToHom_comp_eq_self _ _ (F.1.map f))

/-! ### Naturality reduction and lifting into the 2-truncated nerve -/

/-- Naturality of a family of maps between 2-truncated simplicial sets reduces to checking
naturality on the generating face maps `δ₂ i` and degeneracy maps `σ₂ i` for `n < 2`. -/
theorem truncated₂_naturality_of_faces_degeneracies {X Y : SSet.Truncated.{u} 2}
    (app : ∀ Δ : (SimplexCategory.Truncated 2)ᵒᵖ, X.obj Δ ⟶ Y.obj Δ)
    (hδ₀ : ∀ (n : ℕ) (hn : (⦋n + 1⦌ : SimplexCategory).len ≤ 2) (i : Fin (n + 2)),
      app (op ⟨⦋n + 1⦌, hn⟩) ≫
        Y.map (SimplexCategory.Truncated.δ₂ i (by dsimp; lia) hn).op =
        X.map (SimplexCategory.Truncated.δ₂ i (by dsimp; lia) hn).op ≫
          app (op ⟨⦋n⦌, by dsimp at hn ⊢; lia⟩))
    (hσ₀ : ∀ (n : ℕ) (hn : (⦋n + 1⦌ : SimplexCategory).len ≤ 2) (i : Fin (n + 1)),
      app (op ⟨⦋n⦌, by dsimp at hn ⊢; lia⟩) ≫
        Y.map (SimplexCategory.Truncated.σ₂ i hn (by dsimp; lia)).op =
        X.map (SimplexCategory.Truncated.σ₂ i hn (by dsimp; lia)).op ≫
          app (op ⟨⦋n + 1⦌, hn⟩)) :
    ∀ {Δ Δ' : (SimplexCategory.Truncated 2)ᵒᵖ} (α : Δ ⟶ Δ'),
      app Δ ≫ Y.map α = X.map α ≫ app Δ' := by
  let W : MorphismProperty (SimplexCategory.Truncated 2) :=
    (MorphismProperty.naturalityProperty app).unop
  have hW : W = ⊤ := by
    refine SimplexCategory.Truncated.morphismProperty_eq_top W ?_ ?_
    · intro n hn i
      exact (hδ₀ n (by dsimp; lia) i).symm
    · intro n hn i
      exact (hσ₀ n (by dsimp; lia) i).symm
  intro Δ Δ' α
  induction Δ using Opposite.rec
  induction Δ' using Opposite.rec
  have hα : W α.unop := by
    rw [hW]
    trivial
  exact hα.symm

/-- Lifting a reflexive prefunctor `F : SSet.OneTruncation₂ X ⥤rq C` that respects 2-simplices
to a morphism of 2-truncated simplicial sets `X ⟶ Nerve.nerveFunctor₂.obj (Cat.of C)`. -/
def toNerve₂Mk {X : SSet.Truncated.{u} 2} {C : Type u} [SmallCategory C]
    (F : SSet.OneTruncation₂ X ⥤rq C)
    (hF : ∀ σ : X _⦋2⦌₂,
      F.map (SSet.Truncated.ev02₂ σ) =
        F.map (SSet.Truncated.ev01₂ σ) ≫ F.map (SSet.Truncated.ev12₂ σ)) :
    X ⟶ Nerve.nerveFunctor₂.obj (Cat.of C) :=
  SSet.Truncated.HomotopyCategory.homToNerveMk
    ((hoFunctor₂_universal_equiv X C).symm
      ⟨Cat.FreeRefl.lift F, fun σ ↦ by
        simp only [Cat.FreeRefl.lift_map]
        exact hF σ⟩)

/-- The 1-truncation of `toNerve₂Mk F hF`, composed with the isomorphism
`(SSet.OneTruncation₂.ofNerve₂ C).hom`, recovers the original reflexive prefunctor `F`. -/
theorem oneTruncation₂_map_toNerve₂Mk {X : SSet.Truncated.{u} 2} {C : Type u} [SmallCategory C]
    (F : SSet.OneTruncation₂ X ⥤rq C)
    (hF : ∀ σ : X _⦋2⦌₂,
      F.map (SSet.Truncated.ev02₂ σ) =
        F.map (SSet.Truncated.ev01₂ σ) ≫ F.map (SSet.Truncated.ev12₂ σ)) :
    SSet.oneTruncation₂.map (toNerve₂Mk F hF) ≫ (SSet.OneTruncation₂.ofNerve₂ C).hom = F := by
  have hobj : ∀ x : SSet.OneTruncation₂ X,
      (SSet.oneTruncation₂.map (toNerve₂Mk F hF) ≫
        (SSet.OneTruncation₂.ofNerve₂ C).hom).obj x = F.obj x := fun x ↦ by
    change nerveEquiv ((toNerve₂Mk F hF).app (op ⦋0⦌₂) x) = F.obj x
    exact nerveEquiv.apply_symm_apply (F.obj x)
  refine ReflPrefunctor.ext hobj (fun x y e ↦ ?_)
  rcases e with ⟨edge, rfl, rfl⟩
  dsimp [SSet.OneTruncation₂.ofNerve₂, ReflQuiv.isoOfEquiv, ReflQuiv.isoOfQuivIso,
    Quiv.isoOfEquiv]
  apply SSet.OneTruncation₂.nerveHomEquiv.symm.injective
  apply SSet.Truncated.Edge.ext
  have h0 :
      (SSet.OneTruncation₂.nerveHomEquiv.symm
          (SSet.OneTruncation₂.nerveHomEquiv
            ((⟨edge, rfl, rfl⟩ : SSet.Truncated.Edge _ _).map (toNerve₂Mk F hF)))).edge =
        ((⟨edge, rfl, rfl⟩ : SSet.Truncated.Edge _ _).map (toNerve₂Mk F hF)).edge :=
    congrArg SSet.Truncated.Edge.edge
      (SSet.OneTruncation₂.nerveHomEquiv.symm_apply_apply
        ((⟨edge, rfl, rfl⟩ : SSet.Truncated.Edge _ _).map (toNerve₂Mk F hF)))
  have hmap :
      ((hoFunctor₂_universal_equiv X C).symm ⟨Cat.FreeRefl.lift F, fun σ ↦ by
          simp only [Cat.FreeRefl.lift_map]
          exact hF σ⟩).map
          (SSet.Truncated.HomotopyCategory.homMk
            (⟨edge, rfl, rfl⟩ : SSet.Truncated.Edge _ _)) =
        F.map (⟨edge, rfl, rfl⟩ : SSet.Truncated.Edge _ _) :=
    (hoFunctor₂_universal_equiv_symm_map X C _
        (Cat.FreeRefl.homMk (⟨edge, rfl, rfl⟩ : SSet.Truncated.Edge _ _))).trans
      (Cat.FreeRefl.lift_map F (⟨edge, rfl, rfl⟩ : SSet.Truncated.Edge _ _))
  have h1 :
      ((⟨edge, rfl, rfl⟩ : SSet.Truncated.Edge _ _).map (toNerve₂Mk F hF)).edge =
        ComposableArrows.mk₁ (F.map (⟨edge, rfl, rfl⟩ : SSet.Truncated.Edge _ _)) :=
    congrArg ComposableArrows.mk₁ hmap
  exact (h0.trans h1).trans
    (mk₁_homOfEq (F.map (⟨edge, rfl, rfl⟩ : SSet.Truncated.Edge _ _))
      (hobj _).symm (hobj _).symm).symm

/-- Lifting a reflexive prefunctor
`F : SSet.OneTruncation₂ X ⥤rq SSet.OneTruncation₂ (Nerve.nerveFunctor₂.obj (Cat.of C))`
that respects 2-simplices to a morphism `X ⟶ Nerve.nerveFunctor₂.obj (Cat.of C)`. -/
def toNerve₂MkOfOneTruncation {X : SSet.Truncated.{u} 2} {C : Type u} [SmallCategory C]
    (F : SSet.OneTruncation₂ X ⥤rq SSet.OneTruncation₂ (Nerve.nerveFunctor₂.obj (Cat.of C)))
    (hF : ∀ σ : X _⦋2⦌₂,
      SSet.OneTruncation₂.nerveHomEquiv (F.map (SSet.Truncated.ev02₂ σ)) =
        SSet.OneTruncation₂.nerveHomEquiv (F.map (SSet.Truncated.ev01₂ σ)) ≫
          SSet.OneTruncation₂.nerveHomEquiv (F.map (SSet.Truncated.ev12₂ σ))) :
    X ⟶ Nerve.nerveFunctor₂.obj (Cat.of C) :=
  toNerve₂Mk
    { obj := fun x ↦ SSet.OneTruncation₂.nerveEquiv (F.obj x)
      map := fun f ↦ SSet.OneTruncation₂.nerveHomEquiv (F.map f)
      map_id := fun x ↦
        (congrArg SSet.OneTruncation₂.nerveHomEquiv (F.map_id x)).trans
          ((SSet.OneTruncation₂.ofNerve₂ C).hom.map_id (F.obj x)) }
    hF

/-- Applying `SSet.oneTruncation₂.map` to `toNerve₂MkOfOneTruncation F hF` recovers `F`. -/
theorem oneTruncation₂_map_toNerve₂MkOfOneTruncation
    {X : SSet.Truncated.{u} 2} {C : Type u} [SmallCategory C]
    (F : SSet.OneTruncation₂ X ⥤rq SSet.OneTruncation₂ (Nerve.nerveFunctor₂.obj (Cat.of C)))
    (hF : ∀ σ : X _⦋2⦌₂,
      SSet.OneTruncation₂.nerveHomEquiv (F.map (SSet.Truncated.ev02₂ σ)) =
        SSet.OneTruncation₂.nerveHomEquiv (F.map (SSet.Truncated.ev01₂ σ)) ≫
          SSet.OneTruncation₂.nerveHomEquiv (F.map (SSet.Truncated.ev12₂ σ))) :
    SSet.oneTruncation₂.map (toNerve₂MkOfOneTruncation F hF) = F :=
  (cancel_mono (SSet.OneTruncation₂.ofNerve₂ C).hom).mp
    (oneTruncation₂_map_toNerve₂Mk _ hF)

/-- Extensionality for morphisms into the 2-truncated nerve: two morphisms
`F, G : X ⟶ Nerve.nerveFunctor₂.obj (Cat.of C)` are equal whenever their 1-truncations agree. -/
theorem toNerve₂_ext {X : SSet.Truncated.{u} 2} {C : Type u} [SmallCategory C]
    {F G : X ⟶ Nerve.nerveFunctor₂.obj (Cat.of C)}
    (h : SSet.oneTruncation₂.map F = SSet.oneTruncation₂.map G) : F = G :=
  SSet.OneTruncation₂.nerve_hom_ext h

/-! ### The 2-truncated nerve adjunction and full faithfulness -/

/-- The 2-truncated homotopy category functor `SSet.Truncated.hoFunctor₂` is left adjoint to
the 2-truncated nerve functor `Nerve.nerveFunctor₂`. -/
def nerve₂Adjunction : SSet.Truncated.hoFunctor₂.{u} ⊣ Nerve.nerveFunctor₂.{u, u} :=
  SSet.Truncated.nerve₂Adj

/-- Defining commutative square for the counit of
`SSet.Truncated.hoFunctor₂ ⊣ Nerve.nerveFunctor₂` in terms of the counit of
`Cat.freeRefl ⊣ ReflQuiv.forget`, the quotient natural transformation `hoQuotientNatTrans`, and
the comparison isomorphism `SSet.OneTruncation₂.ofNerve₂`. -/
theorem nerve₂Adjunction_counit_square (C : Type u) [SmallCategory C] :
    hoQuotientNatTrans.app (Nerve.nerveFunctor₂.obj (Cat.of C)) ≫
      nerve₂Adjunction.counit.app (Cat.of C) =
      Cat.freeRefl.map (SSet.OneTruncation₂.ofNerve₂ C).hom ≫
        ReflQuiv.adj.{u, u}.counit.app (Cat.of C) := by
  apply Cat.ext
  refine Cat.FreeRefl.functor_ext (fun _ ↦ rfl) (fun _ ↦ ?_)
  exact (eqToHom_comp_eq_self _ _ _).symm

/-- Defining commutative square for the unit of
`SSet.Truncated.hoFunctor₂ ⊣ Nerve.nerveFunctor₂` in terms of the unit of
`Cat.freeRefl ⊣ ReflQuiv.forget`, the quotient natural transformation `hoQuotientNatTrans`, and
the comparison isomorphism `SSet.OneTruncation₂.ofNerve₂`. -/
theorem nerve₂Adjunction_unit_square (X : SSet.Truncated.{u} 2) :
    SSet.oneTruncation₂.map (nerve₂Adjunction.unit.app X) ≫
      (SSet.OneTruncation₂.ofNerve₂ X.HomotopyCategory).hom =
      ReflQuiv.adj.{u, u}.unit.app (SSet.oneTruncation₂.obj X) ≫
        ReflQuiv.forget.{u, u}.map (hoQuotientNatTrans.app X) := by
  have hobj : ∀ x : SSet.OneTruncation₂ X,
      (SSet.oneTruncation₂.map (nerve₂Adjunction.unit.app X) ≫
        (SSet.OneTruncation₂.ofNerve₂ X.HomotopyCategory).hom).obj x =
      (ReflQuiv.adj.{u, u}.unit.app (SSet.oneTruncation₂.obj X) ≫
        ReflQuiv.forget.{u, u}.map (hoQuotientNatTrans.app X)).obj x := fun x ↦ by
    change nerveEquiv ((nerve₂Adjunction.unit.app X).app (op ⦋0⦌₂) x) =
      SSet.Truncated.HomotopyCategory.mk x
    exact nerveEquiv.apply_symm_apply (SSet.Truncated.HomotopyCategory.mk x)
  refine ReflPrefunctor.ext hobj (fun x y e ↦ ?_)
  rcases e with ⟨edge, rfl, rfl⟩
  dsimp [SSet.OneTruncation₂.ofNerve₂, ReflQuiv.isoOfEquiv, ReflQuiv.isoOfQuivIso,
    Quiv.isoOfEquiv]
  apply SSet.OneTruncation₂.nerveHomEquiv.symm.injective
  apply SSet.Truncated.Edge.ext
  have h0 :
      (SSet.OneTruncation₂.nerveHomEquiv.symm
          (SSet.OneTruncation₂.nerveHomEquiv
            ((⟨edge, rfl, rfl⟩ : SSet.Truncated.Edge _ _).map
              (nerve₂Adjunction.unit.app X)))).edge =
        ((⟨edge, rfl, rfl⟩ : SSet.Truncated.Edge _ _).map
          (nerve₂Adjunction.unit.app X)).edge :=
    congrArg SSet.Truncated.Edge.edge
      (SSet.OneTruncation₂.nerveHomEquiv.symm_apply_apply
        ((⟨edge, rfl, rfl⟩ : SSet.Truncated.Edge _ _).map
          (nerve₂Adjunction.unit.app X)))
  have h1 :
      ((⟨edge, rfl, rfl⟩ : SSet.Truncated.Edge _ _).map
          (nerve₂Adjunction.unit.app X)).edge =
        ComposableArrows.mk₁
          (SSet.Truncated.HomotopyCategory.homMk
            (⟨edge, rfl, rfl⟩ : SSet.Truncated.Edge _ _)) :=
    rfl
  exact (h0.trans h1).trans
    (mk₁_homOfEq
      (SSet.Truncated.HomotopyCategory.homMk
        (⟨edge, rfl, rfl⟩ : SSet.Truncated.Edge _ _))
      (hobj _).symm (hobj _).symm).symm

/-- Right triangle identity for `SSet.Truncated.hoFunctor₂ ⊣ Nerve.nerveFunctor₂`, deduced via
`toNerve₂_ext` by chasing the unit and counit squares and naturality of
`SSet.OneTruncation₂.ofNerve₂.natIso` into the right triangle identity for
`Cat.freeRefl ⊣ ReflQuiv.forget`. -/
theorem nerve₂Adjunction_right_triangle_via_oneTruncation (C : Cat.{u, u}) :
    nerve₂Adjunction.unit.app (Nerve.nerveFunctor₂.obj C) ≫
      Nerve.nerveFunctor₂.map (nerve₂Adjunction.counit.app C) =
      𝟙 (Nerve.nerveFunctor₂.obj C) := by
  rcases C with ⟨C, _⟩
  apply toNerve₂_ext
  apply (cancel_mono (SSet.OneTruncation₂.ofNerve₂ C).hom).mp
  have s1 :
      SSet.oneTruncation₂.map
          (nerve₂Adjunction.unit.app (Nerve.nerveFunctor₂.obj (Cat.of C)) ≫
            Nerve.nerveFunctor₂.map (nerve₂Adjunction.counit.app (Cat.of C))) ≫
          (SSet.OneTruncation₂.ofNerve₂ C).hom =
        SSet.oneTruncation₂.map
            (nerve₂Adjunction.unit.app (Nerve.nerveFunctor₂.obj (Cat.of C))) ≫
          (SSet.oneTruncation₂.map
              (Nerve.nerveFunctor₂.map (nerve₂Adjunction.counit.app (Cat.of C))) ≫
            (SSet.OneTruncation₂.ofNerve₂ C).hom) :=
    (congrArg (· ≫ (SSet.OneTruncation₂.ofNerve₂ C).hom)
      (SSet.oneTruncation₂.map_comp _ _)).trans (Category.assoc _ _ _)
  have s2 :
      SSet.oneTruncation₂.map
            (nerve₂Adjunction.unit.app (Nerve.nerveFunctor₂.obj (Cat.of C))) ≫
          (SSet.oneTruncation₂.map
              (Nerve.nerveFunctor₂.map (nerve₂Adjunction.counit.app (Cat.of C))) ≫
            (SSet.OneTruncation₂.ofNerve₂ C).hom) =
        (SSet.oneTruncation₂.map
            (nerve₂Adjunction.unit.app (Nerve.nerveFunctor₂.obj (Cat.of C))) ≫
          (SSet.OneTruncation₂.ofNerve₂
            (Nerve.nerveFunctor₂.obj (Cat.of C)).HomotopyCategory).hom) ≫
          ReflQuiv.forget.{u, u}.map (nerve₂Adjunction.counit.app (Cat.of C)) :=
    (congrArg (SSet.oneTruncation₂.map
        (nerve₂Adjunction.unit.app (Nerve.nerveFunctor₂.obj (Cat.of C))) ≫ ·)
      (SSet.OneTruncation₂.ofNerve₂.natIso.hom.naturality
        (nerve₂Adjunction.counit.app (Cat.of C)))).trans
      (Category.assoc _ _ _).symm
  have s3 :
      (SSet.oneTruncation₂.map
            (nerve₂Adjunction.unit.app (Nerve.nerveFunctor₂.obj (Cat.of C))) ≫
          (SSet.OneTruncation₂.ofNerve₂
            (Nerve.nerveFunctor₂.obj (Cat.of C)).HomotopyCategory).hom) ≫
          ReflQuiv.forget.{u, u}.map (nerve₂Adjunction.counit.app (Cat.of C)) =
        ReflQuiv.adj.{u, u}.unit.app
            (SSet.oneTruncation₂.obj (Nerve.nerveFunctor₂.obj (Cat.of C))) ≫
          ReflQuiv.forget.{u, u}.map
            (hoQuotientNatTrans.app (Nerve.nerveFunctor₂.obj (Cat.of C)) ≫
              nerve₂Adjunction.counit.app (Cat.of C)) :=
    (congrArg (· ≫ ReflQuiv.forget.{u, u}.map (nerve₂Adjunction.counit.app (Cat.of C)))
      (nerve₂Adjunction_unit_square (Nerve.nerveFunctor₂.obj (Cat.of C)))).trans
      ((Category.assoc _ _ _).trans
        (congrArg (ReflQuiv.adj.{u, u}.unit.app
          (SSet.oneTruncation₂.obj (Nerve.nerveFunctor₂.obj (Cat.of C))) ≫ ·)
          (ReflQuiv.forget.{u, u}.map_comp _ _).symm))
  have s4 :
      ReflQuiv.adj.{u, u}.unit.app
            (SSet.oneTruncation₂.obj (Nerve.nerveFunctor₂.obj (Cat.of C))) ≫
          ReflQuiv.forget.{u, u}.map
            (hoQuotientNatTrans.app (Nerve.nerveFunctor₂.obj (Cat.of C)) ≫
              nerve₂Adjunction.counit.app (Cat.of C)) =
        (ReflQuiv.adj.{u, u}.unit.app
            (SSet.oneTruncation₂.obj (Nerve.nerveFunctor₂.obj (Cat.of C))) ≫
          ReflQuiv.forget.{u, u}.map
            (Cat.freeRefl.{u, u}.map (SSet.OneTruncation₂.ofNerve₂ C).hom)) ≫
          ReflQuiv.forget.{u, u}.map (ReflQuiv.adj.{u, u}.counit.app (Cat.of C)) :=
    (congrArg (ReflQuiv.adj.{u, u}.unit.app
        (SSet.oneTruncation₂.obj (Nerve.nerveFunctor₂.obj (Cat.of C))) ≫ ·)
      ((congrArg ReflQuiv.forget.{u, u}.map (nerve₂Adjunction_counit_square C)).trans
        (ReflQuiv.forget.{u, u}.map_comp _ _))).trans
      (Category.assoc _ _ _).symm
  have s5 :
      (ReflQuiv.adj.{u, u}.unit.app
            (SSet.oneTruncation₂.obj (Nerve.nerveFunctor₂.obj (Cat.of C))) ≫
          ReflQuiv.forget.{u, u}.map
            (Cat.freeRefl.{u, u}.map (SSet.OneTruncation₂.ofNerve₂ C).hom)) ≫
          ReflQuiv.forget.{u, u}.map (ReflQuiv.adj.{u, u}.counit.app (Cat.of C)) =
        (SSet.OneTruncation₂.ofNerve₂ C).hom ≫
          (ReflQuiv.adj.{u, u}.unit.app (ReflQuiv.forget.{u, u}.obj (Cat.of C)) ≫
            ReflQuiv.forget.{u, u}.map (ReflQuiv.adj.{u, u}.counit.app (Cat.of C))) :=
    (congrArg (· ≫ ReflQuiv.forget.{u, u}.map (ReflQuiv.adj.{u, u}.counit.app (Cat.of C)))
      (ReflQuiv.adj.{u, u}.unit.naturality (SSet.OneTruncation₂.ofNerve₂ C).hom)).trans
      (Category.assoc _ _ _)
  have s6 :
      (SSet.OneTruncation₂.ofNerve₂ C).hom ≫
          (ReflQuiv.adj.{u, u}.unit.app (ReflQuiv.forget.{u, u}.obj (Cat.of C)) ≫
            ReflQuiv.forget.{u, u}.map (ReflQuiv.adj.{u, u}.counit.app (Cat.of C))) =
        SSet.oneTruncation₂.map (𝟙 (Nerve.nerveFunctor₂.obj (Cat.of C))) ≫
          (SSet.OneTruncation₂.ofNerve₂ C).hom :=
    (congrArg ((SSet.OneTruncation₂.ofNerve₂ C).hom ≫ ·)
      (freeReflAdjunction_right_triangle_via_forgetToQuiv.{u, u} (Cat.of C))).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))

/-- Left triangle identity for `SSet.Truncated.hoFunctor₂ ⊣ Nerve.nerveFunctor₂`, deduced by
precomposing with `hoQuotientNatTrans.app X` and chasing naturality and the unit and counit
squares into the left triangle identity for `Cat.freeRefl ⊣ ReflQuiv.forget`. -/
theorem nerve₂Adjunction_left_triangle_via_quotient (X : SSet.Truncated.{u} 2) :
    SSet.Truncated.hoFunctor₂.map (nerve₂Adjunction.unit.app X) ≫
      nerve₂Adjunction.counit.app (SSet.Truncated.hoFunctor₂.obj X) =
      𝟙 (SSet.Truncated.hoFunctor₂.obj X) := by
  apply Cat.ext
  apply SSet.Truncated.HomotopyCategory.lift_unique' X
  change (hoQuotientNatTrans.app X ≫
    (SSet.Truncated.hoFunctor₂.map (nerve₂Adjunction.unit.app X) ≫
      nerve₂Adjunction.counit.app (SSet.Truncated.hoFunctor₂.obj X))).toFunctor =
    (hoQuotientNatTrans.app X ≫ 𝟙 (SSet.Truncated.hoFunctor₂.obj X)).toFunctor
  congr 1
  have s1 :
      hoQuotientNatTrans.app X ≫
          (SSet.Truncated.hoFunctor₂.map (nerve₂Adjunction.unit.app X) ≫
            nerve₂Adjunction.counit.app (SSet.Truncated.hoFunctor₂.obj X)) =
        Cat.freeRefl.{u, u}.map (SSet.oneTruncation₂.map (nerve₂Adjunction.unit.app X)) ≫
          (hoQuotientNatTrans.app (Nerve.nerveFunctor₂.obj (Cat.of X.HomotopyCategory)) ≫
            nerve₂Adjunction.counit.app (Cat.of X.HomotopyCategory)) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ nerve₂Adjunction.counit.app (SSet.Truncated.hoFunctor₂.obj X))
        (hoQuotientNatTrans.naturality (nerve₂Adjunction.unit.app X)).symm).trans
        (Category.assoc _ _ _))
  have s2 :
      Cat.freeRefl.{u, u}.map (SSet.oneTruncation₂.map (nerve₂Adjunction.unit.app X)) ≫
          (hoQuotientNatTrans.app (Nerve.nerveFunctor₂.obj (Cat.of X.HomotopyCategory)) ≫
            nerve₂Adjunction.counit.app (Cat.of X.HomotopyCategory)) =
        Cat.freeRefl.{u, u}.map
            (SSet.oneTruncation₂.map (nerve₂Adjunction.unit.app X) ≫
              (SSet.OneTruncation₂.ofNerve₂ X.HomotopyCategory).hom) ≫
          ReflQuiv.adj.{u, u}.counit.app (Cat.of X.HomotopyCategory) :=
    (congrArg (Cat.freeRefl.{u, u}.map (SSet.oneTruncation₂.map (nerve₂Adjunction.unit.app X)) ≫ ·)
      (nerve₂Adjunction_counit_square X.HomotopyCategory)).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ ReflQuiv.adj.{u, u}.counit.app (Cat.of X.HomotopyCategory))
          (Functor.map_comp Cat.freeRefl.{u, u} _ _).symm))
  have s3 :
      Cat.freeRefl.{u, u}.map
            (SSet.oneTruncation₂.map (nerve₂Adjunction.unit.app X) ≫
              (SSet.OneTruncation₂.ofNerve₂ X.HomotopyCategory).hom) ≫
          ReflQuiv.adj.{u, u}.counit.app (Cat.of X.HomotopyCategory) =
        (Cat.freeRefl.{u, u}.map (ReflQuiv.adj.{u, u}.unit.app (SSet.oneTruncation₂.obj X)) ≫
          Cat.freeRefl.{u, u}.map (ReflQuiv.forget.{u, u}.map (hoQuotientNatTrans.app X))) ≫
          ReflQuiv.adj.{u, u}.counit.app (SSet.Truncated.hoFunctor₂.obj X) :=
    (congrArg (fun f ↦ Cat.freeRefl.{u, u}.map f ≫
        ReflQuiv.adj.{u, u}.counit.app (Cat.of X.HomotopyCategory))
      (nerve₂Adjunction_unit_square X)).trans
      (congrArg (· ≫ ReflQuiv.adj.{u, u}.counit.app (Cat.of X.HomotopyCategory))
        (Functor.map_comp Cat.freeRefl.{u, u} _ _))
  have hnat :
      Cat.freeRefl.{u, u}.map (ReflQuiv.forget.{u, u}.map (hoQuotientNatTrans.app X)) ≫
          ReflQuiv.adj.{u, u}.counit.app (SSet.Truncated.hoFunctor₂.obj X) =
        ReflQuiv.adj.{u, u}.counit.app (Cat.freeRefl.{u, u}.obj (SSet.oneTruncation₂.obj X)) ≫
          hoQuotientNatTrans.app X :=
    ReflQuiv.adj.{u, u}.counit.naturality (hoQuotientNatTrans.app X)
  have s4 :
      (Cat.freeRefl.{u, u}.map (ReflQuiv.adj.{u, u}.unit.app (SSet.oneTruncation₂.obj X)) ≫
          Cat.freeRefl.{u, u}.map (ReflQuiv.forget.{u, u}.map (hoQuotientNatTrans.app X))) ≫
          ReflQuiv.adj.{u, u}.counit.app (SSet.Truncated.hoFunctor₂.obj X) =
        (Cat.freeRefl.{u, u}.map (ReflQuiv.adj.{u, u}.unit.app (SSet.oneTruncation₂.obj X)) ≫
          ReflQuiv.adj.{u, u}.counit.app (Cat.freeRefl.{u, u}.obj (SSet.oneTruncation₂.obj X))) ≫
          hoQuotientNatTrans.app X :=
    (Category.assoc _ _ _).trans
      ((congrArg (Cat.freeRefl.{u, u}.map
          (ReflQuiv.adj.{u, u}.unit.app (SSet.oneTruncation₂.obj X)) ≫ ·) hnat).trans
        (Category.assoc _ _ _).symm)
  have s5 :
      (Cat.freeRefl.{u, u}.map (ReflQuiv.adj.{u, u}.unit.app (SSet.oneTruncation₂.obj X)) ≫
          ReflQuiv.adj.{u, u}.counit.app (Cat.freeRefl.{u, u}.obj (SSet.oneTruncation₂.obj X))) ≫
          hoQuotientNatTrans.app X =
        hoQuotientNatTrans.app X ≫ 𝟙 (SSet.Truncated.hoFunctor₂.obj X) :=
    (congrArg (· ≫ hoQuotientNatTrans.app X)
      (freeReflAdjunction_left_triangle_via_quotient.{u, u} (SSet.oneTruncation₂.obj X))).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-- The 2-truncated nerve functor `Nerve.nerveFunctor₂` is faithful because its composite with
`SSet.oneTruncation₂` is naturally isomorphic to the faithful forgetful functor
`ReflQuiv.forget`. -/
theorem nerveFunctor₂_faithful : Nerve.nerveFunctor₂.{u, u}.Faithful :=
  Functor.Faithful.of_comp_iso
    (G := SSet.oneTruncation₂) (H := ReflQuiv.forget) SSet.OneTruncation₂.ofNerve₂.natIso

/-- Reconstructs a functor `C ⥤ D` from a morphism between the 2-truncated nerves
`Nerve.nerveFunctor₂.obj (Cat.of C) ⟶ Nerve.nerveFunctor₂.obj (Cat.of D)`. -/
def functorOfNerve₂Map {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : Nerve.nerveFunctor₂.obj (Cat.of C) ⟶ Nerve.nerveFunctor₂.obj (Cat.of D)) :
    C ⥤ D where
  obj x := nerveEquiv (F.app (op ⦋0⦌₂) (nerveEquiv.symm x))
  map f := nerve.homEquiv ((nerve.edgeMk f).toTruncated.map F)
  map_id x := by
    have h : (nerve.edgeMk (𝟙 x)).toTruncated.map F =
        SSet.Truncated.Edge.id (F.app (op ⦋0⦌₂) (nerveEquiv.symm x)) := by
      rw [nerve.edgeMk_id]
      exact SSet.Truncated.Edge.map_id _ F
    rw [h]
    exact nerve.homEquiv_id _
  map_comp f g := by
    obtain ⟨h⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
    exact (nerve.homEquiv_comp (h.toTruncated.map F)).symm

@[simp]
theorem functorOfNerve₂Map_obj {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : Nerve.nerveFunctor₂.obj (Cat.of C) ⟶ Nerve.nerveFunctor₂.obj (Cat.of D)) (x : C) :
    (functorOfNerve₂Map F).obj x =
      nerveEquiv (F.app (op ⦋0⦌₂) (nerveEquiv.symm x)) :=
  rfl

@[simp]
theorem functorOfNerve₂Map_map {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : Nerve.nerveFunctor₂.obj (Cat.of C) ⟶ Nerve.nerveFunctor₂.obj (Cat.of D))
    {x y : C} (f : x ⟶ y) :
    (functorOfNerve₂Map F).map f =
      nerve.homEquiv ((nerve.edgeMk f).toTruncated.map F) :=
  rfl

/-- Applying `Nerve.nerveFunctor₂` to the reconstructed functor `(functorOfNerve₂Map F).toCatHom`
recovers the original morphism `F` of 2-truncated nerves. -/
theorem nerveFunctor₂_map_functorOfNerve₂Map {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : Nerve.nerveFunctor₂.obj (Cat.of C) ⟶ Nerve.nerveFunctor₂.obj (Cat.of D)) :
    Nerve.nerveFunctor₂.map (functorOfNerve₂Map F).toCatHom = F :=
  SSet.Truncated.IsStrictSegal.hom_ext (fun f ↦ by
    obtain ⟨x, y, f, rfl⟩ := @ComposableArrows.mk₁_surjective C _ f
    exact (nerveMap_app_mk₁ (functorOfNerve₂Map F) f).trans
      ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)))

/-- The 2-truncated nerve functor `Nerve.nerveFunctor₂` is full. -/
theorem nerveFunctor₂Full : Nerve.nerveFunctor₂.{u, u}.Full where
  map_surjective F :=
    ⟨(functorOfNerve₂Map F).toCatHom, nerveFunctor₂_map_functorOfNerve₂Map F⟩

/-- The 2-truncated nerve functor `Nerve.nerveFunctor₂` is fully faithful. -/
def nerveFunctor₂FullyFaithful : Nerve.nerveFunctor₂.{u, u}.FullyFaithful where
  preimage F := (functorOfNerve₂Map F).toCatHom
  map_preimage F := nerveFunctor₂_map_functorOfNerve₂Map F
  preimage_map G := by
    apply Cat.ext
    apply CategoryTheory.Functor.ext
    · intro x y f
      dsimp [functorOfNerve₂Map]
      apply nerve.homEquiv.symm.injective
      apply SSet.Edge.ext
      have h1 :
          (nerve.homEquiv.symm
              (nerve.homEquiv
                ((nerve.edgeMk f).toTruncated.map (Nerve.nerveFunctor₂.map G)))).edge =
            ComposableArrows.mk₁ (G.toFunctor.map f) :=
        (congrArg SSet.Edge.edge (nerve.homEquiv.symm_apply_apply _)).trans
          (nerveMap_app_mk₁ G.toFunctor f)
      exact h1.trans (nerveHomEquiv_symm_eqToHom_edge _ (G.toFunctor.map f) _).symm
    · intro x
      exact nerveEquiv.apply_symm_apply (G.toFunctor.obj x)

end Papers.arxiv_2503_20704

end
