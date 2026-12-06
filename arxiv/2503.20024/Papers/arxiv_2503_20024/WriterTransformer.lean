module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Manzyuk, "Calculating monad
   transformers with category theory", arXiv:2503.20024 (v1), https://arxiv.org/abs/2503.20024v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monad.DistributiveLaw
public import PaperLib.CategoryTheory.Monad.Strong
public import PaperLib.CategoryTheory.Monad.TypeDistributiveLaw
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Opposite
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Monad.EquivMon
public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.Control.Monad.Writer
public import Papers.arxiv_2503_20024.AdjunctionTranslation

/-!
# Writer Monad Transformer

This module formalizes Section 4 of Oleksandr Manzyuk, *Calculating monad transformers with
category theory* (`arXiv:2503.20024v1`), under standard Lean axioms.

Because the paper writes right `M`-actions `(x, m) ↦ x^m` satisfying `(x^{m₁})^{m₂} = x^{m₁ · m₂}`,
we model `M-Set` canonically via `Action (Type u) Mᵐᵒᵖ`. We construct the free–forgetful adjunction
`freeForgetRightMSetAdj M : freeRightMSetFunctor M ⊣ Action.forget (Type u) Mᵐᵒᵖ`, give the
diagrammatic characterization of right `M`-actions, lift any strong monad `(T, τ)` on `Type u`
to `liftMonadToRightMSet M τ` on `Action (Type u) Mᵐᵒᵖ` by chasing all diagrams in Section 4,
translate along `freeForgetRightMSetAdj M` to obtain `writerTMonad`, carry out the step-by-step
Haskell `join` / `monadBind` calculation, prove `writerTMonadOpIso` (for arbitrary `[Monoid M]`
via `Mᵐᵒᵖ`) and `writerTMonadIso` (for `[CommMonoid M]`) against Mathlib's `WriterT`, contrast
left and right multiplication on `FreeMonoid Bool`, and formalize Remarks 4.1–4.3.

## Main declarations

- `Papers.arxiv_2503_20024.freeRightMSetFunctor`,
  `Papers.arxiv_2503_20024.freeForgetRightMSetAdj`,
  `Papers.arxiv_2503_20024.rightWriterMonad`: free right `M`-set functor, free–forgetful
  adjunction to `Action (Type u) Mᵐᵒᵖ`, and induced writer monad `X ↦ X × M`.
- `Papers.arxiv_2503_20024.IsRightActionDiagram`,
  `Papers.arxiv_2503_20024.rightActionEquivDiagram`: diagrammatic identity and associativity
  axioms for right `M`-actions and equivalence with `Action (Type u) Mᵐᵒᵖ` structures.
- `Papers.arxiv_2503_20024.liftedActionMor`,
  `Papers.arxiv_2503_20024.liftFunctorToRightMSet`,
  `Papers.arxiv_2503_20024.liftMonadToRightMSet`: lifting a strong monad `T` on `Type u` to
  `Action (Type u) Mᵐᵒᵖ` with diagrammatic proofs of the induced action and equivariance of `T.η`
  and `T.μ`.
- `Papers.arxiv_2503_20024.writerTMonad`,
  `Papers.arxiv_2503_20024.writerTMonad_μ_bind_calc`,
  `Papers.arxiv_2503_20024.writerTMonadOpIso`,
  `Papers.arxiv_2503_20024.writerTMonadIso`,
  `Papers.arxiv_2503_20024.writerT_freeMonoid_bool_ne_left`: writer monad transformer,
  step-by-step `monadBind` derivation, monad isomorphisms with `WriterT M m` (on `Mᵐᵒᵖ` in
  general and on `M` under `[CommMonoid M]`), and noncommutative right-vs-left multiplication
  contrast on `FreeMonoid Bool`.
- `Papers.arxiv_2503_20024.monoidalRightWriterMonad`,
  `Papers.arxiv_2503_20024.monoidalRightWriterMonadTypeIso`: Remark 4.1 monoidal functor
  `tensoringRight C` applied to internal monoids and comparison with `rightWriterMonad`.
- `Papers.arxiv_2503_20024.rightMSetEquivAlgebra`,
  `Papers.arxiv_2503_20024.rightMSetFreeForgetIsoAdj`: Remark 4.2 equivalence
  `Action (Type u) Mᵐᵒᵖ ≌ (rightWriterMonad M).Algebra` commuting strictly with forgetful functors.
- `Papers.arxiv_2503_20024.writerDistributiveLaw`,
  `Papers.arxiv_2503_20024.writerDistributiveLaw_liftedMonad_comp`: Remark 4.3 Beck distributive
  law of the right writer monad over any right-strong monad `T` and correspondence with
  `liftMonadToRightMSet`.

## Source correspondence

All references point to `calc-mts-with-cat-th.tex`
(`arXiv:2503.20024v1`):
- Section 4, Definition & adjunction (L327–345): `freeRightMSetFunctor`,
  `freeForgetRightMSetAdj`, `rightWriterMonad`, `rightWriterMonad_η_apply`,
  `rightWriterMonad_μ_apply`.
- Section 4, Diagrammatic action axioms (L361–389): `IsRightActionDiagram`,
  `rightActionEquivDiagram`.
- Section 4, Lifting `T` to `M-Set` (L352–530), Eq. (4.1) (L357–360),
  identity diagram (L391–409), associativity diagram (L416–445), functoriality diagram (L454–491),
  and `T.μ` equivariance diagram (L502–529): `liftedActionMor`,
  `liftedAction_dia_id_topSq`, `liftedAction_dia_id_botSq`, `liftedAction_dia_id_leftTri`,
  `liftedAction_id`, `liftedAction_dia_assoc_leftPent`, `liftedAction_dia_assoc_rightPent`,
  `liftedAction_assoc`, `liftFunctorToRightMSet`, `liftMonadToRightMSet`.
- Section 4, Translated monad & Haskell `WriterT` calculation (L531–600): `writerTMonad`,
  `writerTMonad_η_apply`, `writerTMonad_μ_apply`, `writerTMonad_μ_step_eta_id`,
  `writerTMonad_μ_step_strength_action`, `writerTMonad_μ_bind_calc`, `writerTMonadOpIso`,
  `writerTMonadIso`, `writerT_freeMonoid_bool_ne_left`, `writerT_freeMonoid_bool_μ_ne_writerT`.
- Section 4, Remark 1 (L602–619): `monoidalRightWriterMonad`,
  `monoidalRightWriterMonadTypeIso`.
- Section 4, Remark 2 (L621–627): `rightMSetEquivAlgebra`,
  `rightMSetEquivAlgebra_functor_forget`, `rightMSetFreeForgetIsoAdj`.
- Section 4, Remark 3 (L629–642): `rightWriterMonoidalMonad`, `writerDistributiveLaw`,
  `writerDistributiveLawStrictLifting`, `writerDistributiveLaw_liftedMonad_comp`.

## Formalization Notes

- Section 4, Action codomain typo (L363): the prose prints `a : X × M → M` instead of
  `a : X × M → X` (`IsRightActionDiagram` and `rightActionMap` use codomain `X`).
- Section 4, Strength subscript typo (L542): the formula omits the second subscript `, M` in
  `t_{X × M}` (`liftedActionMor` evaluates `τ.app (X × M) M`).
- Section 4, Haskell `WriterT` identification (L588–600): In Haskell's `mtl` `WriterT w m` (and
  Mathlib's `WriterT.monad 1 (· * ·)`), `(cmd >>= f).run` computes `(w₁ * w₂)` with outer tag
  `w₁` on the left and inner tag `w₂` on the right (`w₁ <> w₂`), matching a *left* `M`-set action
  or right action by `Mᵐᵒᵖ` (`writerTMonadOpIso`), whereas the right `M`-set action
  `((x, n), m) ↦ (x, n * m)` in L588 gives `n * m` (inner tag on the left, outer tag on the
  right; witnessed for `FreeMonoid Bool` by `writerT_freeMonoid_bool_ne_left` and
  `writerT_freeMonoid_bool_μ_ne_writerT`), agreeing with `WriterT M m` directly when `M` is
  commutative (`writerTMonadIso`) and in general with `Mᵐᵒᵖ`.
-/

public section

namespace Papers.arxiv_2503_20024

open CategoryTheory Category MonoidalCategory MulOpposite

universe v u

section RightMSets

/-- The right-action structure map `X × M ⟶ X` associated with an object `A : Action (Type u) Mᵐᵒᵖ`,
sending `(x, m)` to `A.ρ (op m) x`. -/
@[expose] def rightActionMap {M : Type u} [Monoid M] (A : Action (Type u) Mᵐᵒᵖ) :
    A.V ⊗ M ⟶ A.V :=
  ↾fun p ↦ (A.ρ (op p.2)).asHom p.1

@[simp]
lemma rightActionMap_apply {M : Type u} [Monoid M] (A : Action (Type u) Mᵐᵒᵖ) (x : A.V) (m : M) :
    (dsimp% rightActionMap A (x, m)) = (A.ρ (op m)).asHom x :=
  rfl

/-- Constructs an object of `Action (Type u) Mᵐᵒᵖ` directly from a type `X : Type u` and a right
action map `a : X → M → X` satisfying `a x 1 = x` and `a (a x m₁) m₂ = a x (m₁ * m₂)`. -/
@[expose] def mkRightAction {M : Type u} [Monoid M] (X : Type u) (a : X → M → X)
    (h_one : ∀ x : X, a x 1 = x) (h_mul : ∀ x : X, ∀ m₁ m₂ : M, a (a x m₁) m₂ = a x (m₁ * m₂)) :
    Action (Type u) Mᵐᵒᵖ where
  V := X
  ρ :=
    { toFun := fun m ↦ End.of (↾fun x ↦ a x m.unop)
      map_one' := by
        apply End.ext
        ext x
        exact h_one x
      map_mul' := fun m₂ m₁ ↦ by
        apply End.ext
        ext x
        change a x (m₁.unop * m₂.unop) = a (a x m₁.unop) m₂.unop
        exact (h_mul x m₁.unop m₂.unop).symm }

@[simp]
lemma mkRightAction_V {M : Type u} [Monoid M] (X : Type u) (a : X → M → X)
    (h_one : ∀ x : X, a x 1 = x) (h_mul : ∀ x : X, ∀ m₁ m₂ : M, a (a x m₁) m₂ = a x (m₁ * m₂)) :
    (mkRightAction X a h_one h_mul).V = X :=
  rfl

lemma mkRightAction_ρ_apply {M : Type u} [Monoid M] (X : Type u) (a : X → M → X)
    (h_one : ∀ x : X, a x 1 = x) (h_mul : ∀ x : X, ∀ m₁ m₂ : M, a (a x m₁) m₂ = a x (m₁ * m₂))
    (m : Mᵐᵒᵖ) (x : X) :
    ((mkRightAction X a h_one h_mul).ρ m).asHom x = a x m.unop :=
  rfl

variable (M : Type u) [Monoid M]

/-- Free right `M`-set on a type `X : Type u`, with carrier `X × M` and right action
`(x, m) ^ n = (x, m * n)`. -/
@[expose] def freeRightAction (X : Type u) : Action (Type u) Mᵐᵒᵖ :=
  mkRightAction (X × M) (fun p n ↦ (p.1, p.2 * n))
    (fun p ↦ by simp) (fun p m₁ m₂ ↦ by simp [mul_assoc])

@[simp]
lemma freeRightAction_V (X : Type u) : (freeRightAction M X).V = (X × M) :=
  rfl

lemma freeRightAction_ρ_apply (X : Type u) (n : Mᵐᵒᵖ) (x : X) (m : M) :
    ((freeRightAction M X).ρ n).asHom (x, m) = (x, m * n.unop) :=
  rfl

/-- The free right `M`-set functor `Type u ⥤ Action (Type u) Mᵐᵒᵖ`, sending `X` to
`(X × M, (x, m)^n = (x, m * n))` and `f : X ⟶ Y` to `f × id_M`. -/
@[expose] def freeRightMSetFunctor : Type u ⥤ Action (Type u) Mᵐᵒᵖ where
  obj X := freeRightAction M X
  map f :=
    { hom := ↾fun p : _ × M ↦ (f p.1, p.2)
      comm := fun _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
lemma freeRightMSetFunctor_obj (X : Type u) :
    (freeRightMSetFunctor M).obj X = freeRightAction M X :=
  rfl

@[simp]
lemma freeRightMSetFunctor_map_hom_apply {X Y : Type u} (f : X ⟶ Y) (x : X) (m : M) :
    (dsimp% ((freeRightMSetFunctor M).map f).hom (x, m)) = (f x, m) :=
  rfl

/-- Unit natural transformation `η_X(x) = (x, 1)` for the free–forgetful adjunction of right
`M`-sets. -/
@[expose] def freeForgetRightMSetUnit :
    𝟭 (Type u) ⟶ freeRightMSetFunctor M ⋙ Action.forget (Type u) Mᵐᵒᵖ where
  app _ := ↾fun x ↦ (x, (1 : M))
  naturality _ _ _ := rfl

@[simp]
lemma freeForgetRightMSetUnit_app_apply (X : Type u) (x : X) :
    (dsimp% (freeForgetRightMSetUnit M).app X x) = (x, (1 : M)) :=
  rfl

/-- Counit natural transformation `ε_{(X, a)}(x, m) = x^m` for the free–forgetful adjunction of
right `M`-sets. -/
@[expose] def freeForgetRightMSetCounit :
    Action.forget (Type u) Mᵐᵒᵖ ⋙ freeRightMSetFunctor M ⟶ 𝟭 (Action (Type u) Mᵐᵒᵖ) where
  app A :=
    { hom := rightActionMap A
      comm := fun n ↦ by
        ext ⟨x, m⟩
        change (A.ρ (op (m * n.unop))).asHom x = (A.ρ n).asHom ((A.ρ (op m)).asHom x)
        have hmul : op (m * n.unop) = n * op m := rfl
        rw [hmul, map_mul]
        rfl }
  naturality _ _ φ := by
    ext ⟨x, m⟩
    exact (ConcreteCategory.congr_hom (φ.comm (op m)) x).symm

@[simp]
lemma freeForgetRightMSetCounit_app_hom (A : Action (Type u) Mᵐᵒᵖ) :
    ((freeForgetRightMSetCounit M).app A).hom = rightActionMap A :=
  rfl

/-- The free–forgetful adjunction `freeRightMSetFunctor M ⊣ Action.forget (Type u) Mᵐᵒᵖ` between
`Type u` and the category of right `M`-sets `Action (Type u) Mᵐᵒᵖ`. -/
@[expose] def freeForgetRightMSetAdj :
    freeRightMSetFunctor M ⊣ Action.forget (Type u) Mᵐᵒᵖ where
  unit := freeForgetRightMSetUnit M
  counit := freeForgetRightMSetCounit M
  left_triangle_components X := by
    ext ⟨x, m⟩
    change ((freeRightAction M X).ρ (op m)).asHom (x, (1 : M)) = (x, m)
    rw [freeRightAction_ρ_apply]
    simp
  right_triangle_components A := by
    ext x
    change (A.ρ (op (1 : M))).asHom x = x
    simp [op_one]

@[simp]
lemma freeForgetRightMSetAdj_unit :
    (freeForgetRightMSetAdj M).unit = freeForgetRightMSetUnit M :=
  rfl

@[simp]
lemma freeForgetRightMSetAdj_counit :
    (freeForgetRightMSetAdj M).counit = freeForgetRightMSetCounit M :=
  rfl

/-- The writer monad on `Type u` associated to `freeForgetRightMSetAdj M`, with carrier `X × M`,
unit `x ↦ (x, 1)`, and multiplication `((x, m₁), m₂) ↦ (x, m₁ * m₂)`. -/
@[expose] def rightWriterMonad : Monad (Type u) :=
  (freeForgetRightMSetAdj M).toMonad

@[simp]
lemma rightWriterMonad_obj (X : Type u) : (rightWriterMonad M).obj X = (X × M) :=
  rfl

@[simp]
lemma rightWriterMonad_map_apply {X Y : Type u} (f : X ⟶ Y) (p : X × M) :
    (dsimp% (rightWriterMonad M).map f p) = (f p.1, p.2) :=
  rfl

@[simp]
lemma rightWriterMonad_η_apply (X : Type u) (x : X) :
    (dsimp% (rightWriterMonad M).η.app X x) = (x, (1 : M)) :=
  rfl

@[simp]
lemma rightWriterMonad_μ_apply (X : Type u) (p : (X × M) × M) :
    (dsimp% (rightWriterMonad M).μ.app X p) = (p.1.1, p.1.2 * p.2) :=
  rfl

end RightMSets

section DiagrammaticRightActions

/-- The constant morphism `1_M : 𝟙_ (Type u) ⟶ M` selecting `1 : M`. -/
@[expose] def unitOneHom (M : Type u) [Monoid M] : 𝟙_ (Type u) ⟶ M :=
  ↾fun _ ↦ (1 : M)

@[simp]
lemma unitOneHom_apply (M : Type u) [Monoid M] (u : 𝟙_ (Type u)) :
    (dsimp% unitOneHom M u) = (1 : M) :=
  rfl

/-- The monoid multiplication morphism `M ⊗ M ⟶ M` in `Type u`. -/
@[expose] def mulPairHom (M : Type u) [Monoid M] : M ⊗ M ⟶ M :=
  ↾fun p ↦ p.1 * p.2

@[simp]
lemma mulPairHom_apply (M : Type u) [Monoid M] (p : M ⊗ M) :
    (dsimp% mulPairHom M p) = p.1 * p.2 :=
  rfl

/-- Manzyuk's diagrammatic axioms for a right `M`-action morphism `a : X ⊗ M ⟶ X` in `Type u`:
the identity axiom `(ρ_ X).inv ≫ (X ◁ unitOneHom M) ≫ a = 𝟙 X` and the associativity axiom
`(a ▷ M) ≫ a = (α_ X M M).hom ≫ (X ◁ mulPairHom M) ≫ a`. -/
structure IsRightActionDiagram {X : Type u} (M : Type u) [Monoid M] (a : X ⊗ M ⟶ X) : Prop where
  /-- Diagrammatic right-action identity axiom:
  `X --(ρ_ X).inv--> X × 1 --(id × 1_M)--> X × M --a--> X` equals `id_X`. -/
  id_diagram : (ρ_ X).inv ≫ (X ◁ unitOneHom M) ≫ a = 𝟙 X
  /-- Diagrammatic right-action associativity axiom:
  `(a × id_M) ≫ a = α_{X, M, M} ≫ (id_X × ·) ≫ a`. -/
  assoc_diagram : (a ▷ M) ≫ a = (α_ X M M).hom ≫ (X ◁ mulPairHom M) ≫ a

/-- Every `A : Action (Type u) Mᵐᵒᵖ` satisfies the diagrammatic identity and associativity axioms
for `rightActionMap A`. -/
theorem rightActionMap_isRightActionDiagram {M : Type u} [Monoid M]
    (A : Action (Type u) Mᵐᵒᵖ) :
    IsRightActionDiagram M (rightActionMap A) where
  id_diagram := by
    ext x
    change (A.ρ (op (1 : M))).asHom x = x
    simp [op_one]
  assoc_diagram := by
    ext ⟨⟨x, m₁⟩, m₂⟩
    change (A.ρ (op m₂)).asHom ((A.ρ (op m₁)).asHom x) = (A.ρ (op (m₁ * m₂))).asHom x
    have hmul : op (m₁ * m₂) = op m₂ * op m₁ := rfl
    rw [hmul, map_mul]
    rfl

/-- Characterization of `rightActionMap` equivalence with diagrammatic right `M`-actions:
structures `A : Action (Type u) Mᵐᵒᵖ` with underlying type `A.V = X` correspond bijectively to
morphisms `a : X ⊗ M ⟶ X` satisfying `IsRightActionDiagram M a`. -/
@[expose] def rightActionEquivDiagram (M : Type u) [Monoid M] (X : Type u) :
    { A : Action (Type u) Mᵐᵒᵖ // A.V = X } ≃ { a : X ⊗ M ⟶ X // IsRightActionDiagram M a } where
  toFun A :=
    ⟨eqToHom A.2.symm ▷ M ≫ rightActionMap A.1 ≫ eqToHom A.2,
      { id_diagram := by
          cases A with
          | mk A hV =>
            subst hV
            simpa using (rightActionMap_isRightActionDiagram A).id_diagram
        assoc_diagram := by
          cases A with
          | mk A hV =>
            subst hV
            simpa using (rightActionMap_isRightActionDiagram A).assoc_diagram }⟩
  invFun a :=
    ⟨mkRightAction X (fun x m ↦ a.1 (x, m))
      (fun x ↦ ConcreteCategory.congr_hom a.2.id_diagram x)
      (fun x m₁ m₂ ↦ ConcreteCategory.congr_hom a.2.assoc_diagram (((x, m₁), m₂) : (X ⊗ M) ⊗ M)),
      rfl⟩
  left_inv A := by
    cases A with
    | mk A hV =>
      subst hV
      apply Subtype.ext
      cases A with
      | mk V ρ =>
        dsimp at *
        congr 1
  right_inv a := by
    apply Subtype.ext
    ext ⟨x, m⟩
    rfl

@[simp]
lemma rightActionEquivDiagram_apply_val {M : Type u} [Monoid M] {X : Type u}
    (A : Action (Type u) Mᵐᵒᵖ) (hV : A.V = X) :
    (rightActionEquivDiagram M X ⟨A, hV⟩).1 =
      (eqToHom hV.symm ▷ M) ≫ rightActionMap A ≫ eqToHom hV :=
  rfl

@[simp]
lemma rightActionEquivDiagram_symm_apply_V {M : Type u} [Monoid M] {X : Type u}
    (a : { a : X ⊗ M ⟶ X // IsRightActionDiagram M a }) :
    (rightActionEquivDiagram M X).symm a =
      ⟨mkRightAction X (fun x m ↦ a.1 (x, m))
        (fun x ↦ ConcreteCategory.congr_hom a.2.id_diagram x)
        (fun x m₁ m₂ ↦ ConcreteCategory.congr_hom a.2.assoc_diagram (((x, m₁), m₂) : (X ⊗ M) ⊗ M)),
        rfl⟩ :=
  rfl

end DiagrammaticRightActions

section LiftStrongMonad

variable {M : Type u} [Monoid M] {T : Monad (Type u)} (τ : T.RightStrength)

/-- Induced right `M`-action morphism `b = t_{X, M} ≫ T(a) : T X × M ⟶ T X` for a strong monad
`(T, τ)` and `A : Action (Type u) Mᵐᵒᵖ` (Eq. (4.1)). -/
@[expose] def liftedActionMor (A : Action (Type u) Mᵐᵒᵖ) :
    T.obj A.V ⊗ M ⟶ T.obj A.V :=
  τ.app A.V M ≫ T.map (rightActionMap A)

@[simp]
lemma liftedActionMor_def (A : Action (Type u) Mᵐᵒᵖ) :
    liftedActionMor τ A = τ.app A.V M ≫ T.map (rightActionMap A) :=
  rfl

/-- Top square of the identity-axiom diagram for `liftedActionMor`: naturality of `τ` in `1_M`. -/
theorem liftedAction_dia_id_topSq (A : Action (Type u) Mᵐᵒᵖ) :
    (T.obj A.V ◁ unitOneHom M) ≫ τ.app A.V M =
      τ.app A.V (𝟙_ (Type u)) ≫ T.map (A.V ◁ unitOneHom M) :=
  τ.naturality_right A.V (unitOneHom M)

/-- Bottom square of the identity-axiom diagram for `liftedActionMor`: image under `T` of the
identity axiom for `rightActionMap A`. -/
theorem liftedAction_dia_id_botSq (A : Action (Type u) Mᵐᵒᵖ) :
    T.map (ρ_ A.V).inv ≫ T.map (A.V ◁ unitOneHom M) ≫ T.map (rightActionMap A) =
      𝟙 (T.obj A.V) := by
  rw [← T.map_comp, ← T.map_comp, (rightActionMap_isRightActionDiagram A).id_diagram, T.map_id]

/-- Left triangle of the identity-axiom diagram for `liftedActionMor`: the `rightUnitor` axiom
for `τ` rewritten with `.inv` on the left. -/
theorem liftedAction_dia_id_leftTri (A : Action (Type u) Mᵐᵒᵖ) :
    (ρ_ (T.obj A.V)).inv ≫ τ.app A.V (𝟙_ (Type u)) = T.map (ρ_ A.V).inv := by
  rw [Iso.inv_comp_eq, ← τ.rightUnitor_assoc A.V, ← T.map_comp, Iso.hom_inv_id, T.map_id,
    Category.comp_id]

/-- Diagrammatic identity axiom `(ρ_{TX}).inv ≫ (TX ◁ 1_M) ≫ b = 𝟙 (TX)` for `liftedActionMor`,
chasing Manzyuk's identity diagram cell-by-cell. -/
theorem liftedAction_id (A : Action (Type u) Mᵐᵒᵖ) :
    (ρ_ (T.obj A.V)).inv ≫ (T.obj A.V ◁ unitOneHom M) ≫ liftedActionMor τ A =
      𝟙 (T.obj A.V) := by
  calc
    (ρ_ (T.obj A.V)).inv ≫ (T.obj A.V ◁ unitOneHom M) ≫ (τ.app A.V M ≫ T.map (rightActionMap A))
      = (ρ_ (T.obj A.V)).inv ≫ ((T.obj A.V ◁ unitOneHom M) ≫ τ.app A.V M) ≫
          T.map (rightActionMap A) := by simp only [Category.assoc]
    _ = ((ρ_ (T.obj A.V)).inv ≫ τ.app A.V (𝟙_ (Type u))) ≫
          T.map (A.V ◁ unitOneHom M) ≫ T.map (rightActionMap A) := by
          rw [liftedAction_dia_id_topSq τ A]
          simp only [Category.assoc]
    _ = T.map (ρ_ A.V).inv ≫ T.map (A.V ◁ unitOneHom M) ≫ T.map (rightActionMap A) := by
          rw [liftedAction_dia_id_leftTri τ A]
    _ = 𝟙 (T.obj A.V) := liftedAction_dia_id_botSq A

/-- Left pentagon of the associativity-axiom diagram for `liftedActionMor`: the strength associator
axiom for `τ`. -/
theorem liftedAction_dia_assoc_leftPent (A : Action (Type u) Mᵐᵒᵖ) :
    (τ.app A.V M ▷ M) ≫ τ.app (A.V ⊗ M) M ≫ T.map (α_ A.V M M).hom =
      (α_ (T.obj A.V) M M).hom ≫ τ.app A.V (M ⊗ M) :=
  τ.associator A.V M M

/-- Right pentagon of the associativity-axiom diagram for `liftedActionMor`: image under `T` of the
associativity diagram for `rightActionMap A`. -/
theorem liftedAction_dia_assoc_rightPent (A : Action (Type u) Mᵐᵒᵖ) :
    T.map (rightActionMap A ▷ M) ≫ T.map (rightActionMap A) =
      T.map (α_ A.V M M).hom ≫ T.map (A.V ◁ mulPairHom M) ≫ T.map (rightActionMap A) := by
  rw [← T.map_comp, ← T.map_comp, ← T.map_comp,
    (rightActionMap_isRightActionDiagram A).assoc_diagram]

/-- Diagrammatic associativity axiom `(b ▷ M) ≫ b = α_{TX, M, M} ≫ (TX ◁ ·) ≫ b` for
`liftedActionMor`, chasing Manzyuk's associativity pentagon/square diagram. -/
theorem liftedAction_assoc (A : Action (Type u) Mᵐᵒᵖ) :
    (liftedActionMor τ A ▷ M) ≫ liftedActionMor τ A =
      (α_ (T.obj A.V) M M).hom ≫ (T.obj A.V ◁ mulPairHom M) ≫ liftedActionMor τ A := by
  dsimp only [liftedActionMor]
  calc
    ((τ.app A.V M ≫ T.map (rightActionMap A)) ▷ M) ≫
        (τ.app A.V M ≫ T.map (rightActionMap A))
      = (τ.app A.V M ▷ M) ≫ ((T.map (rightActionMap A) ▷ M) ≫ τ.app A.V M) ≫
          T.map (rightActionMap A) := by
          simp only [comp_whiskerRight, Category.assoc]
    _ = (τ.app A.V M ▷ M) ≫ (τ.app (A.V ⊗ M) M ≫ T.map (rightActionMap A ▷ M)) ≫
          T.map (rightActionMap A) := by
          rw [τ.naturality_left (rightActionMap A) M]
    _ = (τ.app A.V M ▷ M) ≫ τ.app (A.V ⊗ M) M ≫
          (T.map (rightActionMap A ▷ M) ≫ T.map (rightActionMap A)) := by
          simp only [Category.assoc]
    _ = (τ.app A.V M ▷ M) ≫ τ.app (A.V ⊗ M) M ≫
          T.map (α_ A.V M M).hom ≫ T.map (A.V ◁ mulPairHom M) ≫ T.map (rightActionMap A) := by
          rw [liftedAction_dia_assoc_rightPent A]
    _ = ((τ.app A.V M ▷ M) ≫ τ.app (A.V ⊗ M) M ≫ T.map (α_ A.V M M).hom) ≫
          T.map (A.V ◁ mulPairHom M) ≫ T.map (rightActionMap A) := by
          simp only [Category.assoc]
    _ = (α_ (T.obj A.V) M M).hom ≫ (τ.app A.V (M ⊗ M) ≫ T.map (A.V ◁ mulPairHom M)) ≫
          T.map (rightActionMap A) := by
          rw [liftedAction_dia_assoc_leftPent τ A]
          simp only [Category.assoc]
    _ = (α_ (T.obj A.V) M M).hom ≫ ((T.obj A.V ◁ mulPairHom M) ≫ τ.app A.V M) ≫
          T.map (rightActionMap A) := by
          rw [← τ.naturality_right A.V (mulPairHom M)]
    _ = (α_ (T.obj A.V) M M).hom ≫ (T.obj A.V ◁ mulPairHom M) ≫
          τ.app A.V M ≫ T.map (rightActionMap A) := by
          simp only [Category.assoc]

/-- The lifted right action `liftedActionMor τ A` satisfies Manzyuk's diagrammatic axioms. -/
theorem liftedActionMor_isRightActionDiagram (A : Action (Type u) Mᵐᵒᵖ) :
    IsRightActionDiagram M (liftedActionMor τ A) :=
  ⟨liftedAction_id τ A, liftedAction_assoc τ A⟩

/-- Constructs the lifted right `M`-set `(T X, b)` on `Action (Type u) Mᵐᵒᵖ` for any
`A : Action (Type u) Mᵐᵒᵖ`. -/
@[expose] def liftedRightAction (A : Action (Type u) Mᵐᵒᵖ) : Action (Type u) Mᵐᵒᵖ :=
  mkRightAction (T.obj A.V) (fun x m ↦ liftedActionMor τ A (x, m))
    (fun x ↦ ConcreteCategory.congr_hom (liftedAction_id τ A) x)
    (fun x m₁ m₂ ↦
      ConcreteCategory.congr_hom (liftedAction_assoc τ A) (((x, m₁), m₂) : (T.obj A.V ⊗ M) ⊗ M))

@[simp]
lemma liftedRightAction_V (A : Action (Type u) Mᵐᵒᵖ) :
    (liftedRightAction τ A).V = T.obj A.V :=
  rfl

lemma liftedRightAction_ρ_apply (A : Action (Type u) Mᵐᵒᵖ) (m : Mᵐᵒᵖ) (x : T.obj A.V) :
    ((liftedRightAction τ A).ρ m).asHom x = liftedActionMor τ A (x, m.unop) :=
  rfl

@[simp]
lemma liftedRightAction_rightActionMap (A : Action (Type u) Mᵐᵒᵖ) :
    rightActionMap (liftedRightAction τ A) = liftedActionMor τ A :=
  rfl

/-- Diagrammatic equivariance of `T.map φ.hom` for any morphism `φ : A ⟶ A'` of right
`M`-sets: `(T(φ) ▷ M) ≫ b' = b ≫ T(φ)`. -/
theorem liftedAction_map_equivariant {A A' : Action (Type u) Mᵐᵒᵖ} (φ : A ⟶ A') :
    (T.map φ.hom ▷ M) ≫ liftedActionMor τ A' = liftedActionMor τ A ≫ T.map φ.hom := by
  have hφ_diag : (φ.hom ▷ M) ≫ rightActionMap A' = rightActionMap A ≫ φ.hom := by
    ext ⟨x, m⟩
    exact (ConcreteCategory.congr_hom (φ.comm (op m)) x).symm
  dsimp only [liftedActionMor]
  calc
    (T.map φ.hom ▷ M) ≫ τ.app A'.V M ≫ T.map (rightActionMap A')
      = ((T.map φ.hom ▷ M) ≫ τ.app A'.V M) ≫ T.map (rightActionMap A') := by
          simp only [Category.assoc]
    _ = (τ.app A.V M ≫ T.map (φ.hom ▷ M)) ≫ T.map (rightActionMap A') := by
          rw [τ.naturality_left φ.hom M]
    _ = τ.app A.V M ≫ T.map ((φ.hom ▷ M) ≫ rightActionMap A') := by
          rw [Category.assoc, ← T.map_comp]
    _ = τ.app A.V M ≫ T.map (rightActionMap A ≫ φ.hom) := by
          rw [hφ_diag]
    _ = (τ.app A.V M ≫ T.map (rightActionMap A)) ≫ T.map φ.hom := by
          rw [T.map_comp, Category.assoc]

/-- Lifting of the endofunctor `T` along a right tensorial strength `τ` to an endofunctor on
`Action (Type u) Mᵐᵒᵖ`. -/
@[expose] def liftFunctorToRightMSet :
    Action (Type u) Mᵐᵒᵖ ⥤ Action (Type u) Mᵐᵒᵖ where
  obj A := liftedRightAction τ A
  map {A A'} φ :=
    { hom := T.map φ.hom
      comm := fun m ↦ by
        ext (x : T.obj A.V)
        have h := ConcreteCategory.congr_hom (liftedAction_map_equivariant τ φ)
          ((x, m.unop) : T.obj A.V ⊗ M)
        exact h.symm }
  map_id A := by
    ext (x : T.obj A.V)
    exact ConcreteCategory.congr_hom (T.map_id A.V) x
  map_comp φ ψ := by
    ext (x : T.obj _)
    exact ConcreteCategory.congr_hom (T.map_comp φ.hom ψ.hom) x

@[simp]
lemma liftFunctorToRightMSet_obj (A : Action (Type u) Mᵐᵒᵖ) :
    (liftFunctorToRightMSet τ).obj A = liftedRightAction τ A :=
  rfl

@[simp]
lemma liftFunctorToRightMSet_map_hom {A A' : Action (Type u) Mᵐᵒᵖ} (φ : A ⟶ A') :
    ((liftFunctorToRightMSet τ).map φ).hom = T.map φ.hom :=
  rfl

/-- Diagrammatic equivariance of `T.η.app A.V`: `(T.η_X ▷ M) ≫ b = a ≫ T.η_X`. -/
theorem liftedAction_η_equivariant (A : Action (Type u) Mᵐᵒᵖ) :
    (T.η.app A.V ▷ M) ≫ liftedActionMor τ A = rightActionMap A ≫ T.η.app A.V := by
  dsimp only [liftedActionMor]
  rw [← Category.assoc, τ.unit A.V M, ← CategoryTheory.Monad.unit_naturality (Type u) T]

/-- Diagrammatic equivariance of `T.μ.app A.V` (Manzyuk L503–519):
`(T.μ_X ▷ M) ≫ b = b_{T X} ≫ T.μ_X`. -/
theorem liftedAction_μ_equivariant (A : Action (Type u) Mᵐᵒᵖ) :
    (T.μ.app A.V ▷ M) ≫ liftedActionMor τ A =
      liftedActionMor τ (liftedRightAction τ A) ≫ T.μ.app A.V := by
  dsimp only [liftedActionMor]
  rw [liftedRightAction_rightActionMap]
  calc
    (T.μ.app A.V ▷ M) ≫ τ.app A.V M ≫ T.map (rightActionMap A)
      = ((T.μ.app A.V ▷ M) ≫ τ.app A.V M) ≫ T.map (rightActionMap A) := by
          simp only [Category.assoc]
    _ = (τ.app (T.obj A.V) M ≫ T.map (τ.app A.V M) ≫ T.μ.app (A.V ⊗ M)) ≫
          T.map (rightActionMap A) := by
          rw [τ.mul A.V M]
    _ = τ.app (T.obj A.V) M ≫ T.map (τ.app A.V M) ≫
          (T.μ.app (A.V ⊗ M) ≫ T.map (rightActionMap A)) := by
          simp only [Category.assoc]
    _ = τ.app (T.obj A.V) M ≫ T.map (τ.app A.V M) ≫
          (T.map (T.map (rightActionMap A)) ≫ T.μ.app A.V) := by
          rw [← CategoryTheory.Monad.mu_naturality (Type u) T (rightActionMap A)]
    _ = (τ.app (T.obj A.V) M ≫ T.map (τ.app A.V M ≫ T.map (rightActionMap A))) ≫
          T.μ.app A.V := by
          rw [T.map_comp]
          simp only [Category.assoc]

variable (M)

/-- Lifting of a strong monad `(T, τ)` on `Type u` to a monad on `Action (Type u) Mᵐᵒᵖ`
(Manzyuk Section 4, L352–530). -/
@[expose] def liftMonadToRightMSet : Monad (Action (Type u) Mᵐᵒᵖ) where
  toFunctor := liftFunctorToRightMSet τ
  η :=
    { app := fun A ↦
        { hom := T.η.app A.V
          comm := fun m ↦ by
            ext (x : A.V)
            have h := ConcreteCategory.congr_hom (liftedAction_η_equivariant τ A)
              ((x, m.unop) : A.V ⊗ M)
            exact h.symm }
      naturality := fun A _ φ ↦ by
        ext (x : A.V)
        exact ConcreteCategory.congr_hom (T.η.naturality φ.hom) x }
  μ :=
    { app := fun A ↦
        { hom := T.μ.app A.V
          comm := fun m ↦ by
            ext (x : T.obj (T.obj A.V))
            have h := ConcreteCategory.congr_hom (liftedAction_μ_equivariant τ A)
              ((x, m.unop) : T.obj (T.obj A.V) ⊗ M)
            exact h.symm }
      naturality := fun A _ φ ↦ by
        ext (x : T.obj (T.obj A.V))
        exact ConcreteCategory.congr_hom (T.μ.naturality φ.hom) x }
  assoc A := by
    ext (x : T.obj (T.obj (T.obj A.V)))
    exact ConcreteCategory.congr_hom (T.assoc A.V) x
  left_unit A := by
    ext (x : T.obj A.V)
    exact ConcreteCategory.congr_hom (T.left_unit A.V) x
  right_unit A := by
    ext (x : T.obj A.V)
    exact ConcreteCategory.congr_hom (T.right_unit A.V) x

@[simp]
lemma liftMonadToRightMSet_obj (A : Action (Type u) Mᵐᵒᵖ) :
    (liftMonadToRightMSet M τ).obj A = liftedRightAction τ A :=
  rfl

@[simp]
lemma liftMonadToRightMSet_map_hom {A A' : Action (Type u) Mᵐᵒᵖ} (φ : A ⟶ A') :
    ((liftMonadToRightMSet M τ).map φ).hom = T.map φ.hom :=
  rfl

@[simp]
lemma liftMonadToRightMSet_η_app_hom (A : Action (Type u) Mᵐᵒᵖ) :
    ((liftMonadToRightMSet M τ).η.app A).hom = T.η.app A.V :=
  rfl

@[simp]
lemma liftMonadToRightMSet_μ_app_hom (A : Action (Type u) Mᵐᵒᵖ) :
    ((liftMonadToRightMSet M τ).μ.app A).hom = T.μ.app A.V :=
  rfl

end LiftStrongMonad

section WriterMonadTransformer

variable (M : Type u) [Monoid M]

/-- The writer monad transformer on `Monad (Type u)`, defined by translating the lifted monad
`liftMonadToRightMSet M (typeRightStrength T)` along `freeForgetRightMSetAdj M`. -/
@[expose] def writerTMonad (T : Monad (Type u)) : Monad (Type u) :=
  translateMonad (freeForgetRightMSetAdj M) (liftMonadToRightMSet M (typeRightStrength T))

@[simp]
lemma writerTMonad_obj (T : Monad (Type u)) (X : Type u) :
    (writerTMonad M T).obj X = T.obj (X × M) :=
  rfl

@[simp]
lemma writerTMonad_map_apply (T : Monad (Type u)) {X Y : Type u} (f : X ⟶ Y) (c : T.obj (X × M)) :
    (dsimp% (writerTMonad M T).map f c) = T.map (↾fun p : X × M ↦ (f p.1, p.2)) c :=
  rfl

@[simp]
lemma writerTMonad_η_apply (T : Monad (Type u)) (X : Type u) (x : X) :
    (dsimp% (writerTMonad M T).η.app X x) = T.η.app (X × M) (x, (1 : M)) :=
  rfl

@[simp]
lemma writerTMonad_μ_apply (T : Monad (Type u)) (X : Type u) (z : T.obj (T.obj (X × M) × M)) :
    (dsimp% (writerTMonad M T).μ.app X z) =
      T.μ.app (X × M) (T.map (liftedActionMor (typeRightStrength T) (freeRightAction M X)) z) :=
  rfl

/-- Any right tensorial strength `τ` on `T : Monad (Type u)` produces `writerTMonad M T` when
lifted to right `M`-sets and translated along `freeForgetRightMSetAdj M`. -/
theorem translateMonad_liftMonadToRightMSet_eq_writerTMonad (T : Monad (Type u))
    (τ : T.RightStrength) :
    translateMonad (freeForgetRightMSetAdj M) (liftMonadToRightMSet M τ) = writerTMonad M T := by
  rw [eq_typeRightStrength T τ]
  rfl

/-- First Haskell calculation block (Manzyuk L556–572): `join z` equals
`z >>= (fun (c, m) ↦ strength (c, m) >>= (return ∘ a))` where `a ((x, n), m) = (x, n * m)`. -/
theorem writerTMonad_μ_step_eta_id (T : Monad (Type u)) (X : Type u)
    (z : T.obj (T.obj (X × M) × M)) :
    (writerTMonad M T).μ.app X z =
      monadBind T z (fun p ↦
        monadBind T ((typeRightStrength T).app (X × M) M p)
          (fun q ↦ T.η.app (X × M) (q.1.1, q.1.2 * q.2))) := by
  let act : (X × M) ⊗ M ⟶ (X × M) := rightActionMap (freeRightAction M X)
  have hμ : (writerTMonad M T).μ.app X z =
      T.μ.app (X × M) (T.map ((typeRightStrength T).app (X × M) M ≫ T.map act) z) := rfl
  rw [hμ, μ_app_eq_monadBind_id, map_eq_monadBind_pure, monadBind_assoc]
  refine congrArg (monadBind T z) (funext fun ⟨c, m⟩ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [monadBind_pure_left]
  change T.map act ((typeRightStrength T).app (X × M) M (c, m)) = _
  rw [map_eq_monadBind_pure]
  rfl

/-- Second Haskell calculation block (Manzyuk L576–588):
`strength (c, m) >>= (return ∘ a) = c >>= (fun (x, n) ↦ return (x, n * m))`. -/
theorem writerTMonad_μ_step_strength_action (T : Monad (Type u)) (X : Type u)
    (c : T.obj (X × M)) (m : M) :
    monadBind T ((typeRightStrength T).app (X × M) M (c, m))
        (fun q ↦ T.η.app (X × M) (q.1.1, q.1.2 * q.2)) =
      monadBind T c (fun p ↦ T.η.app (X × M) (p.1, p.2 * m)) := by
  rw [typeRightStrength_eq_monadBind, monadBind_assoc]
  refine congrArg (monadBind T c) (funext fun ⟨x, n⟩ ↦ ?_)
  exact monadBind_pure_left T ((x, n), m) (fun q ↦ T.η.app (X × M) (q.1.1, q.1.2 * q.2))

/-- Complete Haskell `join` formula for `writerTMonad M T` (Manzyuk L592–598):
`join z = z >>= (fun (c, m) ↦ c >>= (fun (x, n) ↦ return (x, n * m)))`. -/
theorem writerTMonad_μ_bind_calc (T : Monad (Type u)) (X : Type u)
    (z : T.obj (T.obj (X × M) × M)) :
    (writerTMonad M T).μ.app X z =
      monadBind T z
        (fun cm ↦ monadBind T cm.1 (fun xn ↦ T.η.app (X × M) (xn.1, xn.2 * cm.2))) := by
  rw [writerTMonad_μ_step_eta_id]
  refine congrArg (monadBind T z) (funext fun ⟨c, m⟩ ↦ ?_)
  exact writerTMonad_μ_step_strength_action M T X c m

/-- Canonical `MonadIso` between `writerTMonad Mᵐᵒᵖ (ofTypeMonad m)` and Mathlib's
`ofTypeMonad (WriterT M m)`. In Mathlib's `WriterT.monad 1 (· * ·)`, the outer layer's tag `w₁`
is multiplied on the left of the inner computation's tag `w₂` (`w₁ * w₂`), whereas Manzyuk's
right `M`-action `(x, n) ^ m = (x, n * m)` multiplies the inner tag `n` by the outer tag `m`
(`n * m`), matching `WriterT` on `Mᵐᵒᵖ` (and identically on `M` when `[CommMonoid M]`). -/
@[expose] def writerTMonadOpIso (m : Type u → Type u) [_root_.Monad m] [LawfulMonad m] :
    writerTMonad Mᵐᵒᵖ (ofTypeMonad m) ≅ ofTypeMonad (WriterT M m) :=
  MonadIso.mk
    (NatIso.ofComponents
      (fun X ↦
        let e : (writerTMonad Mᵐᵒᵖ (ofTypeMonad m)).obj X ≃ (ofTypeMonad (WriterT M m)).obj X :=
          { toFun := fun (c : m (X × Mᵐᵒᵖ)) ↦
              WriterT.mk ((fun (p : X × Mᵐᵒᵖ) ↦ (p.1, p.2.unop)) <$> c)
            invFun := fun (c : WriterT M m X) ↦
              let raw : m (X × M) := WriterT.run c
              let res : m (X × Mᵐᵒᵖ) := (fun (p : X × M) ↦ (p.1, op p.2)) <$> raw
              res
            left_inv := fun (c : m (X × Mᵐᵒᵖ)) ↦ by
              dsimp only []
              rw [WriterT.run_mk, Functor.map_map]
              exact id_map c
            right_inv := fun (c : WriterT M m X) ↦ by
              apply WriterT.ext
              dsimp only []
              rw [WriterT.run_mk, Functor.map_map]
              exact id_map c.run }
        Equiv.toIso e)
      fun {X Y} f ↦ by
        ext (cmd : m (X × Mᵐᵒᵖ))
        change ((fun p : Y × Mᵐᵒᵖ ↦ (p.1, p.2.unop)) <$>
            ((fun p : X × Mᵐᵒᵖ ↦ (f p.1, p.2)) <$> cmd)) =
          WriterT.run (f <$> WriterT.mk ((fun p : X × Mᵐᵒᵖ ↦ (p.1, p.2.unop)) <$> cmd))
        have hrhs :
            WriterT.run (f <$> WriterT.mk ((fun p : X × Mᵐᵒᵖ ↦ (p.1, p.2.unop)) <$> cmd)) =
              (fun p : X × M ↦ (f p.1, p.2)) <$>
                ((fun p : X × Mᵐᵒᵖ ↦ (p.1, p.2.unop)) <$> cmd) :=
          rfl
        rw [hrhs, Functor.map_map, Functor.map_map])
    (fun X ↦ by
      ext (x : X)
      change (fun p : X × Mᵐᵒᵖ ↦ (p.1, p.2.unop)) <$>
          (pure (x, (1 : Mᵐᵒᵖ)) : m (X × Mᵐᵒᵖ)) =
        WriterT.run (pure x : WriterT M m X)
      simp only [map_pure]
      rfl)
    (fun X ↦ by
      ext (z : m (m (X × Mᵐᵒᵖ) × Mᵐᵒᵖ))
      let toW : ∀ Y, m (Y × Mᵐᵒᵖ) → WriterT M m Y := fun _ c ↦
        WriterT.mk ((fun p ↦ (p.1, p.2.unop)) <$> c)
      have hz : (writerTMonad Mᵐᵒᵖ (ofTypeMonad m)).μ.app X z =
          z >>= fun cm ↦ cm.1 >>= fun xn ↦ pure (xn.1, xn.2 * cm.2) := by
        have h0 := writerTMonad_μ_bind_calc Mᵐᵒᵖ (ofTypeMonad m) X z
        have h1 :
            monadBind (ofTypeMonad m)
              (z : (ofTypeMonad m).obj ((ofTypeMonad m).obj (X × Mᵐᵒᵖ) × Mᵐᵒᵖ))
              (fun cm ↦ monadBind (ofTypeMonad m) cm.1
                (fun xn ↦ (ofTypeMonad m).η.app (X × Mᵐᵒᵖ) (xn.1, xn.2 * cm.2))) =
              z >>= fun cm ↦ monadBind (ofTypeMonad m) cm.1
                (fun xn ↦ (ofTypeMonad m).η.app (X × Mᵐᵒᵖ) (xn.1, xn.2 * cm.2)) :=
          ofTypeMonad_monadBind m z _
        have h2 :
            (z >>= fun cm ↦ monadBind (ofTypeMonad m) cm.1
              (fun xn ↦ (ofTypeMonad m).η.app (X × Mᵐᵒᵖ) (xn.1, xn.2 * cm.2))) =
              (z >>= fun cm ↦ cm.1 >>= fun xn ↦ pure (xn.1, xn.2 * cm.2)) := by
          refine congrArg (z >>= ·) (funext fun cm ↦ ?_)
          exact ofTypeMonad_monadBind m cm.1 _
        exact h0.trans (h1.trans h2)
      change toW X ((writerTMonad Mᵐᵒᵖ (ofTypeMonad m)).μ.app X z) =
        WriterT.run (joinM (toW (WriterT M m X) ((fun p : m (X × Mᵐᵒᵖ) × Mᵐᵒᵖ ↦
          (toW X p.1, p.2)) <$> z)))
      rw [hz]
      have hlhs :
          WriterT.run (toW X (z >>= fun cm ↦ cm.1 >>= fun xn ↦ pure (xn.1, xn.2 * cm.2))) =
            z >>= fun cm ↦ cm.1 >>= fun xn ↦ pure (xn.1, cm.2.unop * xn.2.unop) := by
        change (fun p : X × Mᵐᵒᵖ ↦ (p.1, p.2.unop)) <$>
            (z >>= fun cm ↦ cm.1 >>= fun xn ↦ pure (xn.1, xn.2 * cm.2)) = _
        rw [map_eq_pure_bind, bind_assoc]
        refine congrArg (z >>= ·) (funext fun ⟨c, m₁⟩ ↦ ?_)
        rw [bind_assoc]
        refine congrArg (c >>= ·) (funext fun ⟨x, n⟩ ↦ ?_)
        rw [pure_bind]
        rfl
      have hrhs :
          WriterT.run (joinM (toW (WriterT M m X) ((fun p : m (X × Mᵐᵒᵖ) × Mᵐᵒᵖ ↦
            (toW X p.1, p.2)) <$> z))) =
            z >>= fun cm ↦ cm.1 >>= fun xn ↦ pure (xn.1, cm.2.unop * xn.2.unop) := by
        have hjoin :
            WriterT.run (joinM (toW (WriterT M m X) ((fun p : m (X × Mᵐᵒᵖ) × Mᵐᵒᵖ ↦
              (toW X p.1, p.2)) <$> z))) =
              WriterT.run (toW (WriterT M m X) ((fun p : m (X × Mᵐᵒᵖ) × Mᵐᵒᵖ ↦
                (toW X p.1, p.2)) <$> z)) >>=
                  fun (a, w₁) ↦ (fun (b, w₂) ↦ (b, w₁ * w₂)) <$> WriterT.run a := by
          simp [joinM]
        rw [hjoin]
        change ((fun p : WriterT M m X × Mᵐᵒᵖ ↦ (p.1, p.2.unop)) <$>
            ((fun p : m (X × Mᵐᵒᵖ) × Mᵐᵒᵖ ↦ (toW X p.1, p.2)) <$> z)) >>= _ = _
        rw [Functor.map_map, map_eq_pure_bind, bind_assoc]
        refine congrArg (z >>= ·) (funext fun ⟨c, m₁⟩ ↦ ?_)
        rw [pure_bind]
        change (fun (b, w₂) ↦ (b, m₁.unop * w₂)) <$>
            ((fun p : X × Mᵐᵒᵖ ↦ (p.1, p.2.unop)) <$> c) = _
        rw [Functor.map_map, map_eq_pure_bind]
      exact hlhs.trans hrhs.symm)

/-- When `[CommMonoid M]`, `writerTMonad M (ofTypeMonad m)` is directly isomorphic to Mathlib's
`ofTypeMonad (WriterT M m)`. -/
@[expose] def writerTMonadIso (M : Type u) [CommMonoid M] (m : Type u → Type u)
    [_root_.Monad m] [LawfulMonad m] :
    writerTMonad M (ofTypeMonad m) ≅ ofTypeMonad (WriterT M m) :=
  MonadIso.mk
    (NatIso.ofComponents
      (fun X ↦
        let e : (writerTMonad M (ofTypeMonad m)).obj X ≃ (ofTypeMonad (WriterT M m)).obj X :=
          { toFun := fun (c : m (X × M)) ↦ WriterT.mk c
            invFun := fun (c : WriterT M m X) ↦ WriterT.run c
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        Equiv.toIso e)
      fun {X Y} f ↦ by
        ext (cmd : m (X × M))
        change (fun p : X × M ↦ (f p.1, p.2)) <$> cmd =
          WriterT.run (f <$> (WriterT.mk cmd : WriterT M m X))
        rfl)
    (fun X ↦ by
      ext (x : X)
      change (pure (x, (1 : M)) : m (X × M)) = WriterT.run (pure x : WriterT M m X)
      rfl)
    (fun X ↦ by
      ext (z : m (m (X × M) × M))
      have hz : (writerTMonad M (ofTypeMonad m)).μ.app X z =
          z >>= fun cm ↦ cm.1 >>= fun xn ↦ pure (xn.1, xn.2 * cm.2) := by
        have h0 := writerTMonad_μ_bind_calc M (ofTypeMonad m) X z
        have h1 :
            monadBind (ofTypeMonad m) (z : (ofTypeMonad m).obj ((ofTypeMonad m).obj (X × M) × M))
              (fun cm ↦ monadBind (ofTypeMonad m) cm.1
                (fun xn ↦ (ofTypeMonad m).η.app (X × M) (xn.1, xn.2 * cm.2))) =
              z >>= fun cm ↦ monadBind (ofTypeMonad m) cm.1
                (fun xn ↦ (ofTypeMonad m).η.app (X × M) (xn.1, xn.2 * cm.2)) :=
          ofTypeMonad_monadBind m z _
        have h2 :
            (z >>= fun cm ↦ monadBind (ofTypeMonad m) cm.1
              (fun xn ↦ (ofTypeMonad m).η.app (X × M) (xn.1, xn.2 * cm.2))) =
              (z >>= fun cm ↦ cm.1 >>= fun xn ↦ pure (xn.1, xn.2 * cm.2)) := by
          refine congrArg (z >>= ·) (funext fun cm ↦ ?_)
          exact ofTypeMonad_monadBind m cm.1 _
        exact h0.trans (h1.trans h2)
      change (writerTMonad M (ofTypeMonad m)).μ.app X z =
        WriterT.run (joinM (WriterT.mk
          ((fun p : m (X × M) × M ↦ (WriterT.mk p.1, p.2)) <$> z)))
      have hjoin :
          WriterT.run (joinM (WriterT.mk
            ((fun p : m (X × M) × M ↦ (WriterT.mk p.1, p.2)) <$> z))) =
            ((fun p : m (X × M) × M ↦ (WriterT.mk p.1, p.2)) <$> z) >>=
              fun (a, w₁) ↦ (fun (b, w₂) ↦ (b, w₁ * w₂)) <$> WriterT.run a := by
        simp [joinM]
      rw [hjoin, map_eq_pure_bind, bind_assoc, hz]
      refine congrArg (z >>= ·) (funext fun ⟨c, m₁⟩ ↦ ?_)
      rw [pure_bind]
      change (c >>= fun xn ↦ pure (xn.1, xn.2 * m₁)) =
        (fun (b, w₂) ↦ (b, m₁ * w₂)) <$> c
      rw [map_eq_pure_bind]
      refine congrArg (c >>= ·) (funext fun ⟨x, n⟩ ↦ ?_)
      rw [mul_comm n m₁])

/-- Concrete noncommutative witness on `FreeMonoid Bool`: `writerTMonad (FreeMonoid Bool)` applied
to `ofTypeMonad Id` multiplies `((x, n), m)` on the right as `(x, n * m)` (`L588`), which
differs from left multiplication `(x, m * n)`. -/
theorem writerT_freeMonoid_bool_ne_left :
    let z : Id (Id (PUnit × FreeMonoid Bool) × FreeMonoid Bool) :=
      ((PUnit.unit, FreeMonoid.of true), FreeMonoid.of false)
    ((writerTMonad (FreeMonoid Bool) (ofTypeMonad Id)).μ.app PUnit z).2 =
        FreeMonoid.of true * FreeMonoid.of false ∧
      ((writerTMonad (FreeMonoid Bool) (ofTypeMonad Id)).μ.app PUnit z).2 ≠
        FreeMonoid.of false * FreeMonoid.of true := by
  let z0 : Id (Id (PUnit × FreeMonoid Bool) × FreeMonoid Bool) :=
    ((PUnit.unit, FreeMonoid.of true), FreeMonoid.of false)
  have hz := writerTMonad_μ_bind_calc (FreeMonoid Bool) (ofTypeMonad Id) PUnit z0
  have heq :
      ((writerTMonad (FreeMonoid Bool) (ofTypeMonad Id)).μ.app PUnit z0).2 =
        FreeMonoid.of true * FreeMonoid.of false := by
    rw [hz]
    rfl
  refine ⟨heq, ?_⟩
  rw [heq]
  intro h
  have hlist := congrArg FreeMonoid.toList h
  have hne : ([true, false] : List Bool) = [false, true] := hlist
  cases hne

/-- Direct disproof of the Section 4 identification (`L599–600`) with `WriterT w m` for
noncommutative monoids: on `FreeMonoid Bool`, wrapping `(writerTMonad (FreeMonoid Bool)
(ofTypeMonad Id)).μ.app ℕ z` in `WriterT.mk` differs from `(ofTypeMonad (WriterT (FreeMonoid Bool)
Id)).μ.app ℕ z'` (whose log component is `FreeMonoid.of false * FreeMonoid.of true`). -/
theorem writerT_freeMonoid_bool_μ_ne_writerT :
    let z : Id (Id (ℕ × FreeMonoid Bool) × FreeMonoid Bool) :=
      ((7, FreeMonoid.of true), FreeMonoid.of false)
    let z' : WriterT (FreeMonoid Bool) Id (WriterT (FreeMonoid Bool) Id ℕ) :=
      WriterT.mk (WriterT.mk z.1, z.2)
    WriterT.mk (show Id (ℕ × FreeMonoid Bool) from
          (writerTMonad (FreeMonoid Bool) (ofTypeMonad Id)).μ.app ℕ z) ≠
        (show WriterT (FreeMonoid Bool) Id ℕ from
          (ofTypeMonad (WriterT (FreeMonoid Bool) Id)).μ.app ℕ z') ∧
      (show WriterT (FreeMonoid Bool) Id ℕ from
          (ofTypeMonad (WriterT (FreeMonoid Bool) Id)).μ.app ℕ z').run.2 =
        FreeMonoid.of false * FreeMonoid.of true := by
  let z0 : Id (Id (ℕ × FreeMonoid Bool) × FreeMonoid Bool) :=
    ((7, FreeMonoid.of true), FreeMonoid.of false)
  let z0' : WriterT (FreeMonoid Bool) Id (WriterT (FreeMonoid Bool) Id ℕ) :=
    WriterT.mk (WriterT.mk z0.1, z0.2)
  have hlhs :
      (WriterT.mk (show Id (ℕ × FreeMonoid Bool) from
          (writerTMonad (FreeMonoid Bool) (ofTypeMonad Id)).μ.app ℕ z0)).run.2 =
        FreeMonoid.of true * FreeMonoid.of false := by
    have hz := writerTMonad_μ_bind_calc (FreeMonoid Bool) (ofTypeMonad Id) ℕ z0
    change ((writerTMonad (FreeMonoid Bool) (ofTypeMonad Id)).μ.app ℕ z0).2 = _
    rw [hz]
    rfl
  have hrhs :
      (show WriterT (FreeMonoid Bool) Id ℕ from
          (ofTypeMonad (WriterT (FreeMonoid Bool) Id)).μ.app ℕ z0').run.2 =
        FreeMonoid.of false * FreeMonoid.of true :=
    rfl
  refine ⟨?_, hrhs⟩
  intro h
  have h2 := congrArg (fun c : WriterT (FreeMonoid Bool) Id ℕ ↦ c.run.2) h
  rw [hlhs, hrhs] at h2
  have hlist := congrArg FreeMonoid.toList h2
  have hne : ([true, false] : List Bool) = [false, true] := hlist
  cases hne

end WriterMonadTransformer

section Remarks

section Remark41

attribute [local instance] endofunctorMonoidalCategory

/-- Remark 4.1 (`L602–619`): In any monoidal category `C` (in particular any
`[CartesianMonoidalCategory C]`), the right-tensoring functor `tensoringRight C : C ⥤ (C ⥤ C)` is
monoidal, so any internal monoid object `M : Mon C` maps to a monoid in `C ⥤ C` and hence via
`(Monad.monadMonEquiv C).inverse` to a monad `monoidalRightWriterMonad C M : Monad C` with
underlying functor `X ↦ X ⊗ M`. -/
@[expose] def monoidalRightWriterMonad (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    (M : Mon C) : Monad C :=
  ((Monad.monadMonEquiv C).inverse).obj ((tensoringRight C).mapMon.obj M)

@[simp]
lemma monoidalRightWriterMonad_obj {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    (M : Mon C) (X : C) :
    (monoidalRightWriterMonad C M).obj X = X ⊗ M.X :=
  rfl

@[simp]
lemma monoidalRightWriterMonad_map {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    (M : Mon C) {X Y : C} (f : X ⟶ Y) :
    (monoidalRightWriterMonad C M).map f = f ▷ M.X :=
  rfl

@[simp]
lemma monoidalRightWriterMonad_η_app {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    (M : Mon C) (X : C) :
    (monoidalRightWriterMonad C M).η.app X = (ρ_ X).inv ≫ (X ◁ MonObj.one (X := M.X)) :=
  rfl

@[simp]
lemma monoidalRightWriterMonad_μ_app {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    (M : Mon C) (X : C) :
    (monoidalRightWriterMonad C M).μ.app X =
      (α_ X M.X M.X).hom ≫ (X ◁ MonObj.mul (X := M.X)) :=
  rfl

/-- Canonical `Mon (Type u)` object associated to a type-level monoid `(M : Type u) [Monoid M]`. -/
@[expose] def monOfTypeMonoid (M : Type u) [Monoid M] : Mon (Type u) :=
  @Mon.mk (Type u) _ _ M
    { one := unitOneHom M
      mul := mulPairHom M
      one_mul := by ext ⟨⟨⟩, m⟩; exact _root_.one_mul m
      mul_one := by ext ⟨m, ⟨⟩⟩; exact _root_.mul_one m
      mul_assoc := by ext ⟨⟨m₁, m₂⟩, m₃⟩; exact _root_.mul_assoc m₁ m₂ m₃ }

@[simp]
lemma monOfTypeMonoid_X (M : Type u) [Monoid M] : (monOfTypeMonoid M).X = M :=
  rfl

/-- Specialization of Remark 4.1 to `Type u`: `monoidalRightWriterMonad` applied to
`monOfTypeMonoid M` coincides canonically with
`rightWriterMonad M = (freeForgetRightMSetAdj M).toMonad`. -/
@[expose] def monoidalRightWriterMonadTypeIso (M : Type u) [Monoid M] :
    monoidalRightWriterMonad (Type u) (monOfTypeMonoid M) ≅ rightWriterMonad M :=
  MonadIso.mk
    (NatIso.ofComponents (fun X ↦ Iso.refl (X × M)) fun _ ↦ rfl)
    (fun X ↦ by ext x; rfl)
    (fun X ↦ by ext ⟨⟨x, m₁⟩, m₂⟩; rfl)

end Remark41

section Remark42

variable (M : Type u) [Monoid M]

/-- Forward comparison functor `Action (Type u) Mᵐᵒᵖ ⥤ (rightWriterMonad M).Algebra` for
Remark 4.2 (`L621–627`), sending `(X, a)` to the Eilenberg–Moore algebra `rightActionMap A`. -/
@[expose] def rightMSetToAlgebra : Action (Type u) Mᵐᵒᵖ ⥤ (rightWriterMonad M).Algebra :=
  Monad.comparison (freeForgetRightMSetAdj M)

/-- Right `M`-set extracted from an Eilenberg–Moore algebra `E : (rightWriterMonad M).Algebra`. -/
@[expose] def algebraRightAction (E : (rightWriterMonad M).Algebra) : Action (Type u) Mᵐᵒᵖ :=
  mkRightAction E.A
    (fun x m ↦ E.a ((x, m) : E.A × M))
    (fun x ↦ ConcreteCategory.congr_hom E.unit x)
    (fun x m₁ m₂ ↦ (ConcreteCategory.congr_hom E.assoc (((x, m₁), m₂) : (E.A × M) × M)).symm)

@[simp]
lemma algebraRightAction_V (E : (rightWriterMonad M).Algebra) :
    (algebraRightAction M E).V = E.A :=
  rfl

lemma algebraRightAction_ρ_apply (E : (rightWriterMonad M).Algebra) (m : Mᵐᵒᵖ) (x : E.A) :
    ((algebraRightAction M E).ρ m).asHom x = E.a ((x, m.unop) : E.A × M) :=
  rfl

/-- Inverse functor `(rightWriterMonad M).Algebra ⥤ Action (Type u) Mᵐᵒᵖ` for Remark 4.2,
reconstructing a right `M`-action from the algebra structure morphism `X × M ⟶ X`. -/
@[expose] def algebraToRightMSet : (rightWriterMonad M).Algebra ⥤ Action (Type u) Mᵐᵒᵖ where
  obj E := algebraRightAction M E
  map {E E'} φ :=
    { hom := φ.f
      comm := fun m ↦ by
        ext (x : E.A)
        have h := ConcreteCategory.congr_hom φ.h ((x, m.unop) : E.A × M)
        exact h.symm }
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
lemma rightMSetToAlgebra_obj_A (A : Action (Type u) Mᵐᵒᵖ) :
    ((rightMSetToAlgebra M).obj A).A = A.V :=
  rfl

@[simp]
lemma rightMSetToAlgebra_obj_a (A : Action (Type u) Mᵐᵒᵖ) :
    ((rightMSetToAlgebra M).obj A).a = rightActionMap A :=
  rfl

@[simp]
lemma algebraToRightMSet_obj_V (E : (rightWriterMonad M).Algebra) :
    ((algebraToRightMSet M).obj E).V = E.A :=
  rfl

lemma algebraToRightMSet_obj_ρ_apply (E : (rightWriterMonad M).Algebra) (m : Mᵐᵒᵖ) (x : E.A) :
    (((algebraToRightMSet M).obj E).ρ m).asHom x = E.a ((x, m.unop) : E.A × M) :=
  rfl

/-- Remark 4.2 (`L621–627`): The category `Action (Type u) Mᵐᵒᵖ` of right `M`-sets is canonically
equivalent to the Eilenberg–Moore category `(rightWriterMonad M).Algebra` of algebras over
`rightWriterMonad M`. -/
@[expose] def rightMSetEquivAlgebra : Action (Type u) Mᵐᵒᵖ ≌ (rightWriterMonad M).Algebra where
  functor := rightMSetToAlgebra M
  inverse := algebraToRightMSet M
  unitIso :=
    NatIso.ofComponents
      (fun A ↦ Action.mkIso (Iso.refl A.V) fun m ↦ by
        ext (x : A.V)
        rfl)
      fun φ ↦ by
        ext (x : _)
        change φ.hom x = φ.hom x
        rfl
  counitIso :=
    NatIso.ofComponents
      (fun E ↦ Monad.Algebra.isoMk (Iso.refl E.A) (by
        ext (p : E.A × M)
        rfl))
      fun φ ↦ by
        ext (x : _)
        change φ.f x = φ.f x
        rfl
  functor_unitIso_comp A := by
    ext (x : A.V)
    rfl

/-- Remark 4.2 commutation with forgetful functors:
`rightMSetToAlgebra M ⋙ (rightWriterMonad M).forget = Action.forget (Type u) Mᵐᵒᵖ`. -/
theorem rightMSetEquivAlgebra_functor_forget :
    rightMSetToAlgebra M ⋙ (rightWriterMonad M).forget = Action.forget (Type u) Mᵐᵒᵖ :=
  rfl

/-- Remark 4.2 commutation of the inverse functor with forgetful functors:
`algebraToRightMSet M ⋙ Action.forget (Type u) Mᵐᵒᵖ = (rightWriterMonad M).forget`. -/
theorem rightMSetEquivAlgebra_inverse_forget :
    algebraToRightMSet M ⋙ Action.forget (Type u) Mᵐᵒᵖ = (rightWriterMonad M).forget :=
  rfl

/-- Remark 4.2 comparison with the free functor:
`freeRightMSetFunctor M ⋙ rightMSetToAlgebra M = (rightWriterMonad M).free`. -/
theorem rightMSetFreeForgetIsoAdj_left :
    freeRightMSetFunctor M ⋙ rightMSetToAlgebra M = (rightWriterMonad M).free :=
  Monad.left_comparison (freeForgetRightMSetAdj M)

/-- Canonical natural isomorphism showing `freeRightMSetFunctor M` corresponds under
`algebraToRightMSet M` to `(rightWriterMonad M).free`. -/
@[expose] def rightMSetFreeForgetIsoAdj :
    (rightWriterMonad M).free ⋙ algebraToRightMSet M ≅ freeRightMSetFunctor M :=
  NatIso.ofComponents
    (fun X ↦ Action.mkIso (Iso.refl (X × M)) fun m ↦ by
      ext (p : X × M)
      rfl)
    fun {X Y} f ↦ by
      ext (p : X × M)
      rfl

end Remark42

section Remark43

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/-- Remark 4.3 (`L629–642`): Given any monoid object `(M : C) [MonObj M]` in a monoidal category
`C`, the right-writer monad `W = - ⊗ M` on `C` with unit `(ρ_ X).inv ≫ (X ◁ η[M])` and
multiplication `(α_ X M M).hom ≫ (X ◁ μ[M])`. -/
@[expose] def rightWriterMonoidalMonad (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    (M : C) [MonObj M] : Monad C :=
  monoidalRightWriterMonad C (Mon.mk M)

@[simp]
lemma rightWriterMonoidalMonad_obj (M : C) [MonObj M] (X : C) :
    (rightWriterMonoidalMonad C M).obj X = X ⊗ M :=
  rfl

@[simp]
lemma rightWriterMonoidalMonad_map (M : C) [MonObj M] {X Y : C} (f : X ⟶ Y) :
    (rightWriterMonoidalMonad C M).map f = f ▷ M :=
  rfl

@[simp]
lemma rightWriterMonoidalMonad_η_app (M : C) [MonObj M] (X : C) :
    (rightWriterMonoidalMonad C M).η.app X = (ρ_ X).inv ≫ (X ◁ MonObj.one (X := M)) :=
  rfl

@[simp]
lemma rightWriterMonoidalMonad_μ_app (M : C) [MonObj M] (X : C) :
    (rightWriterMonoidalMonad C M).μ.app X = (α_ X M M).hom ≫ (X ◁ MonObj.mul (X := M)) :=
  rfl

/-- Remark 4.3 (`L631–636`): For any monoid object `M` in `C` and any monad `T : Monad C` with
right strength `τ : T.RightStrength`, the components `τ.app X M : T X ⊗ M ⟶ T (X ⊗ M)` form a
Beck distributive law `DistributiveLaw (rightWriterMonoidalMonad C M) T`, whose four axioms reduce
directly to the four strength axioms (`unit_left` ↔ `rightUnitor` + `naturality`,
`unit_right` ↔ `unit`, `mul_left` ↔ `associator` + `naturality`, `mul_right` ↔ `mul`). -/
@[expose] def writerDistributiveLaw (M : C) [MonObj M] {T : Monad C} (τ : T.RightStrength) :
    Monad.DistributiveLaw (rightWriterMonoidalMonad C M) T where
  app X := τ.app X M
  naturality _ _ f := τ.naturality_left f M
  unit_left X := by
    change ((ρ_ (T.obj X)).inv ≫ (T.obj X ◁ MonObj.one (X := M))) ≫ τ.app X M =
      T.map ((ρ_ X).inv ≫ (X ◁ MonObj.one (X := M)))
    rw [Category.assoc, τ.naturality_right X (MonObj.one (X := M)), T.map_comp,
      ← Category.assoc]
    have hinv : (ρ_ (T.obj X)).inv ≫ τ.app X (𝟙_ C) = T.map (ρ_ X).inv := by
      rw [Iso.inv_comp_eq, ← τ.rightUnitor_assoc X, ← T.map_comp, Iso.hom_inv_id, T.map_id,
        Category.comp_id]
    rw [hinv]
  unit_right X := by
    change (T.η.app X ▷ M) ≫ τ.app X M = T.η.app (X ⊗ M)
    exact τ.unit X M
  mul_left X := by
    change ((α_ (T.obj X) M M).hom ≫ (T.obj X ◁ MonObj.mul (X := M))) ≫ τ.app X M =
      (τ.app X M ▷ M) ≫ τ.app (X ⊗ M) M ≫ T.map ((α_ X M M).hom ≫ (X ◁ MonObj.mul (X := M)))
    rw [Category.assoc, τ.naturality_right X (MonObj.mul (X := M)), ← Category.assoc,
      ← τ.associator X M M, T.map_comp, Category.assoc, Category.assoc]
  mul_right X := by
    change (T.μ.app X ▷ M) ≫ τ.app X M =
      τ.app (T.obj X) M ≫ T.map (τ.app X M) ≫ T.μ.app (X ⊗ M)
    exact τ.mul X M

@[simp]
lemma writerDistributiveLaw_app (M : C) [MonObj M] {T : Monad C} (τ : T.RightStrength) (X : C) :
    (writerDistributiveLaw M τ).app X = τ.app X M :=
  rfl

/-- The strict lifting on `(rightWriterMonoidalMonad C M).Algebra` induced by
`writerDistributiveLaw M τ` via Beck's equivalence `DistributiveLaw.equivStrictLifting`
(`PaperLib.CategoryTheory.Monad.DistributiveLaw`), corresponding to Manzyuk's Remark 4.3
(`L638–642`). -/
@[expose] def writerDistributiveLawStrictLifting (M : C) [MonObj M]
    {T : Monad C} (τ : T.RightStrength) :
    Monad.StrictLifting (rightWriterMonoidalMonad C M) T :=
  Monad.DistributiveLaw.equivStrictLifting (writerDistributiveLaw M τ)

/-- Remark 4.3 (`L638–642`) specialization to `Type u`: under the equivalence
`rightMSetEquivAlgebra M : Action (Type u) Mᵐᵒᵖ ≌ (rightWriterMonad M).Algebra`, the strict
lifting `(writerDistributiveLaw M τ).liftedMonad` acts on `rightActionMap A` via
`τ.app A.V M ≫ T.map (rightActionMap A) = liftedActionMor τ A`, matching `liftMonadToRightMSet`. -/
theorem writerDistributiveLaw_liftedMonad_comp (M : Type u) [Monoid M]
    {T : Monad (Type u)} (τ : T.RightStrength) (A : Action (Type u) Mᵐᵒᵖ) :
    let _ : MonObj M := (monOfTypeMonoid M).mon
    let l := writerDistributiveLaw (C := Type u) M τ
    (l.liftedMonad.obj ((rightMSetToAlgebra M).obj A)).a = liftedActionMor τ A :=
  rfl

end Remark43

end Remarks

end Papers.arxiv_2503_20024
