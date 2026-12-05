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

public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.Control.Monad.Basic
public import Papers.arxiv_2503_20024.AdjunctionTranslation

/-!
# State Monad Transformer

This module formalizes Section 3 of Oleksandr Manzyuk, *Calculating monad transformers with
category theory* (`arXiv:2503.20024v1`), under standard Lean axioms.

Given a closed object `S : C` in a monoidal closed category `C`, the internal-hom adjunction
`ihom.adjunction S : tensorLeft S ⊣ ihom S` produces the state monad `cccStateMonad S` and, via
`translateMonad`, the categorical state monad transformer `cccStateTransformer S T`. Specializing
to `Type u`, we construct the paper's explicit adjunction
`typeStateAdj S : typeProdRight S ⊣ coyoneda.obj (Opposite.op S)` (transported from
`Types.tensorProductAdjunction S`) with unit `x ↦ (fun s ↦ (x, s))` and counit
`(f, s) ↦ f s`, evaluate the induced state monad `stateMonad S` (`S ⟶ X × S`, matching
`ofTypeMonad (StateM S)` up to isomorphism) and the translated state monad transformer
`stateTMonad S T` (`S ⟶ T.obj (X × S)`), prove the paper's four-step Haskell `join`/bind
derivation, and construct the canonical monad isomorphism
`stateTMonadIso S m : stateTMonad S (ofTypeMonad m) ≅ ofTypeMonad (StateT S m)` together with a
concrete witness on `StateT ℕ Option`.

## Main declarations

- `Papers.arxiv_2503_20024.cccStateMonad`,
  `Papers.arxiv_2503_20024.cccStateTransformer`: general monoidal-closed state monad and
  state monad transformer built from `ihom.adjunction S`.
- `Papers.arxiv_2503_20024.typeStateAdj`,
  `Papers.arxiv_2503_20024.typeStateAdj_unit_apply`,
  `Papers.arxiv_2503_20024.typeStateAdj_counit_apply`: the `Type u` state adjunction
  `- × S ⊣ (-)^S` and explicit formulas for its unit and counit.
- `Papers.arxiv_2503_20024.stateMonad`,
  `Papers.arxiv_2503_20024.stateMonadIsoStateM`: the categorical state monad on `Type u` and
  its monad isomorphism with `ofTypeMonad (StateM S)`.
- `Papers.arxiv_2503_20024.stateTMonad`,
  `Papers.arxiv_2503_20024.stateTMonad_η_apply`,
  `Papers.arxiv_2503_20024.stateTMonad_μ_apply`: the state monad transformer
  `translateMonad (typeStateAdj S) T` and explicit component formulas.
- `Papers.arxiv_2503_20024.stateTMonad_μ_eq_join_fmap_ev`,
  `Papers.arxiv_2503_20024.stateTMonad_μ_eq_bind_pure_bind_id`,
  `Papers.arxiv_2503_20024.stateTMonad_μ_eq_bind_assoc`,
  `Papers.arxiv_2503_20024.stateTMonad_μ_eq_monadBind`,
  `Papers.arxiv_2503_20024.stateTMonad_monadBind`: step-by-step categorical verification of
  the paper's Haskell `join`/bind derivation for `StateT`.
- `Papers.arxiv_2503_20024.stateTMonadIso`,
  `Papers.arxiv_2503_20024.stateTMonad_nat_option_witness`: canonical monad isomorphism
  `stateTMonad S (ofTypeMonad m) ≅ ofTypeMonad (StateT S m)` and concrete witness on
  `StateT ℕ Option`.

## Source correspondence

All references point to `calc-mts-with-cat-th.tex`
(`arXiv:2503.20024v1`):
- Section 3 (L284–294): `cccStateMonad`, `typeStateAdj`, `typeStateAdj_unit_apply`,
  `typeStateAdj_counit_apply`, `stateMonad`, `stateMonad_obj`, `stateMonad_η_apply`,
  `stateMonad_μ_apply`, `stateMonadIsoStateM`.
- Section 3 (L295–300): `cccStateTransformer`, `stateTMonad`, `stateTMonad_obj`,
  `stateTMonad_map_apply`, `stateTMonad_η_apply`, `stateTMonad_μ_apply`.
- Section 3 (L300–321): `typeEval`, `stateTMonad_μ_eq_join_fmap_ev`,
  `stateTMonad_μ_eq_bind_pure_bind_id`, `stateTMonad_μ_eq_bind_assoc`,
  `stateTMonad_μ_eq_monadBind`, `stateTMonad_monadBind`.
- Section 3 (L322–323): `stateTMonadIso`, `stateTMonad_nat_option_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_20024

open CategoryTheory Category MonoidalCategory

universe v u

section CCCState

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- State monad on a monoidal category `C` associated with a closed object `S : C`, induced by
the tensor-hom adjunction `ihom.adjunction S : tensorLeft S ⊣ ihom S`. -/
@[expose] def cccStateMonad (S : C) [Closed S] : Monad C :=
  (ihom.adjunction S).toMonad

/-- State monad transformer on a monoidal category `C` at a closed object `S : C`, translating
`T : Monad C` along `ihom.adjunction S : tensorLeft S ⊣ ihom S`. -/
@[expose] def cccStateTransformer (S : C) [Closed S] (T : Monad C) : Monad C :=
  translateMonad (ihom.adjunction S) T

@[simp]
lemma cccStateMonad_obj (S : C) [Closed S] (X : C) :
    (cccStateMonad S).obj X = (S ⟶[C] (S ⊗ X)) :=
  rfl

@[simp]
lemma cccStateTransformer_obj (S : C) [Closed S] (T : Monad C) (X : C) :
    (cccStateTransformer S T).obj X = (S ⟶[C] (T.obj (S ⊗ X))) :=
  rfl

/-- Translating the identity monad via `cccStateTransformer S (Monad.id C)` recovers
`cccStateMonad S`. -/
@[simp]
theorem cccStateTransformer_id (S : C) [Closed S] :
    cccStateTransformer S (Monad.id C) = cccStateMonad S :=
  translateMonad_id (ihom.adjunction S)

end CCCState

section TypeStateAdjunction

/-- Functor `- × S : Type u ⥤ Type u` sending `X` to `X × S` (matching `F = - × S` in the paper),
naturally isomorphic to `tensorLeft S`. -/
@[expose] def typeProdRight (S : Type u) : Type u ⥤ Type u where
  obj X := X × S
  map f := ↾fun p ↦ (f p.1, p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
lemma typeProdRight_obj (S X : Type u) : (typeProdRight S).obj X = (X × S) :=
  rfl

@[simp]
lemma typeProdRight_map_apply (S : Type u) {X Y : Type u} (f : X ⟶ Y) (p : X × S) :
    (dsimp% (typeProdRight S).map f p) = (f p.1, p.2) :=
  rfl

/-- Natural isomorphism `typeProdRight S ≅ tensorLeft S` given on components by swapping pairs
`(x, s) ↔ (s, x)`. -/
@[expose] def typeProdRightIsoTensorLeft (S : Type u) :
    typeProdRight S ≅ tensorLeft S where
  hom := { app _ := ↾fun p ↦ (p.2, p.1), naturality _ _ _ := rfl }
  inv := { app _ := ↾fun p ↦ (p.2, p.1), naturality _ _ _ := rfl }
  hom_inv_id := by ext X ⟨x, s⟩; rfl
  inv_hom_id := by ext X ⟨s, x⟩; rfl

@[simp]
lemma typeProdRightIsoTensorLeft_hom_apply (S X : Type u) (p : X × S) :
    (dsimp% (typeProdRightIsoTensorLeft S).hom.app X p) = (p.2, p.1) :=
  rfl

@[simp]
lemma typeProdRightIsoTensorLeft_inv_apply (S X : Type u) (p : S × X) :
    (dsimp% (typeProdRightIsoTensorLeft S).inv.app X p) = (p.2, p.1) :=
  rfl

/-- Explicit state adjunction `F ⊣ U` on `Type u` from Section 3 of the paper, where `F X = X × S`
and `U Y = (S ⟶ Y)` (`coyoneda.obj (Opposite.op S)`), constructed by transporting Mathlib's
`Types.tensorProductAdjunction S` along `typeProdRightIsoTensorLeft S`. -/
@[expose] def typeStateAdj (S : Type u) :
    typeProdRight S ⊣ coyoneda.obj (Opposite.op S) :=
  (Types.tensorProductAdjunction S).ofNatIsoLeft (typeProdRightIsoTensorLeft S).symm

@[simp]
lemma typeStateAdj_unit_apply (S X : Type u) (x : X) (s : S) :
    ((dsimp% (typeStateAdj S).unit.app X x) : S ⟶ (X × S)) s = (x, s) :=
  rfl

@[simp]
lemma typeStateAdj_counit_apply (S X : Type u) (p : (S ⟶ X) × S) :
    (dsimp% (typeStateAdj S).counit.app X p) = p.1 p.2 :=
  rfl

lemma typeStateAdj_unit_eq_curry (S X : Type u) (x : X) :
    (typeStateAdj S).unit.app X x = ↾fun s ↦ (x, s) :=
  rfl

/-- Hom-set bijection `(X × S ⟶ Y) ≃ (X ⟶ (S ⟶ Y))` induced by `typeStateAdj S` is currying. -/
@[simp]
lemma typeStateAdj_homEquiv_apply (S X Y : Type u) (f : X × S ⟶ Y) (x : X) (s : S) :
    ((dsimp% (typeStateAdj S).homEquiv X Y f x) : S ⟶ Y) s = f (x, s) :=
  rfl

/-- Inverse hom-set bijection `(X ⟶ (S ⟶ Y)) ≃ (X × S ⟶ Y)` induced by `typeStateAdj S` is
uncurrying. -/
@[simp]
lemma typeStateAdj_homEquiv_symm_apply (S X Y : Type u) (g : X ⟶ (S ⟶ Y)) (p : X × S) :
    (dsimp% ((typeStateAdj S).homEquiv X Y).symm g p) = g p.1 p.2 :=
  rfl

end TypeStateAdjunction

section StateMonadSection

/-- State monad `stateMonad S := (typeStateAdj S).toMonad` on `Type u` associated with the state
adjunction `typeStateAdj S`, matching `(P, e^P, m^P)` in Section 3. -/
@[expose] def stateMonad (S : Type u) : Monad (Type u) :=
  (typeStateAdj S).toMonad

@[simp]
lemma stateMonad_obj (S X : Type u) :
    (stateMonad S).obj X = (S ⟶ (X × S)) :=
  rfl

@[simp]
lemma stateMonad_map_apply (S : Type u) {X Y : Type u} (f : X ⟶ Y)
    (c : S ⟶ (X × S)) (s : S) :
    ((dsimp% (stateMonad S).map f c) : S ⟶ (Y × S)) s = (f (c s).1, (c s).2) :=
  rfl

@[simp]
lemma stateMonad_η_apply (S X : Type u) (x : X) (s : S) :
    ((dsimp% (stateMonad S).η.app X x) : S ⟶ (X × S)) s = (x, s) :=
  rfl

@[simp]
lemma stateMonad_μ_apply (S X : Type u) (g : S ⟶ ((S ⟶ (X × S)) × S)) (s : S) :
    ((dsimp% (stateMonad S).μ.app X g) : S ⟶ (X × S)) s = (g s).1 (g s).2 :=
  rfl

/-- Canonical monad isomorphism `stateMonad S ≅ ofTypeMonad (StateM S)` identifying the
categorical state monad on `Type u` with Lean's `StateM S` (`StateT S Id`). -/
@[expose] def stateMonadIsoStateM (S : Type u) :
    stateMonad S ≅ ofTypeMonad (StateM S) := by
  refine MonadIso.mk
    (NatIso.ofComponents
      (fun X ↦
        { hom := ↾fun (c : S ⟶ (X × S)) ↦ StateT.mk (fun s ↦ c s)
          inv := ↾fun (c : StateM S X) ↦ ↾fun s ↦ StateT.run c s
          hom_inv_id := rfl
          inv_hom_id := rfl })
      (fun {X Y} f ↦ ?_))
    (fun X ↦ ?_)
    (fun X ↦ ?_)
  · ext (c : S ⟶ (X × S))
    apply StateT.ext
    intro s
    change (f (c s).1, (c s).2) = (f <$> (StateT.mk (fun s' ↦ c s') : StateM S X)).run s
    rw [StateT.run_map, StateT.run_mk]
    rfl
  · ext x
    apply StateT.ext
    intro s
    rfl
  · ext (g : S ⟶ ((S ⟶ (X × S)) × S))
    apply StateT.ext
    intro s
    rfl

@[simp]
lemma stateMonadIsoStateM_hom_apply (S X : Type u) (c : S ⟶ (X × S)) (s : S) :
    (StateT.run ((dsimp% (stateMonadIsoStateM S).hom.app X c) : StateM S X) s : X × S) = c s :=
  rfl

@[simp]
lemma stateMonadIsoStateM_inv_apply (S X : Type u) (c : StateM S X) (s : S) :
    ((dsimp% (stateMonadIsoStateM S).inv.app X c) : S ⟶ (X × S)) s = c.run s :=
  rfl

end StateMonadSection

section StateTransformerSection

/-- The categorical state monad transformer on `Type u`, obtained by translating
`T : Monad (Type u)` along `typeStateAdj S`. -/
@[expose] def stateTMonad (S : Type u) (T : Monad (Type u)) : Monad (Type u) :=
  translateMonad (typeStateAdj S) T

@[simp]
lemma stateTMonad_obj (S : Type u) (T : Monad (Type u)) (X : Type u) :
    (stateTMonad S T).obj X = (S ⟶ T.obj (X × S)) :=
  rfl

@[simp]
lemma stateTMonad_map_apply (S : Type u) (T : Monad (Type u)) {X Y : Type u}
    (f : X ⟶ Y) (c : S ⟶ T.obj (X × S)) (s : S) :
    ((dsimp% (stateTMonad S T).map f c) : S ⟶ T.obj (Y × S)) s =
      T.map (↾fun p : X × S ↦ (f p.1, p.2)) (c s) :=
  rfl

@[simp]
lemma stateTMonad_η_apply (S : Type u) (T : Monad (Type u)) (X : Type u) (x : X) (s : S) :
    ((dsimp% (stateTMonad S T).η.app X x) : S ⟶ T.obj (X × S)) s = T.η.app (X × S) (x, s) :=
  rfl

/-- Evaluation morphism `ev (f, s') := f s'` in `Type u`, equal to
`(typeStateAdj S).counit.app A`. -/
@[expose] def typeEval (S A : Type u) : (S ⟶ A) × S ⟶ A :=
  ↾fun p ↦ p.1 p.2

@[simp]
lemma typeEval_apply (S A : Type u) (p : (S ⟶ A) × S) :
    typeEval S A p = p.1 p.2 :=
  rfl

lemma typeStateAdj_counit_eq_typeEval (S A : Type u) :
    (typeStateAdj S).counit.app A = typeEval S A :=
  rfl

@[simp]
lemma stateTMonad_μ_apply (S : Type u) (T : Monad (Type u)) (X : Type u)
    (g : S ⟶ T.obj ((S ⟶ T.obj (X × S)) × S)) (s : S) :
    ((dsimp% (stateTMonad S T).μ.app X g) : S ⟶ T.obj (X × S)) s =
      T.μ.app (X × S) (T.map (↾fun p : (S ⟶ T.obj (X × S)) × S ↦ p.1 p.2) (g s)) :=
  rfl

/-- Translating the identity monad `Monad.id (Type u)` with `stateTMonad S` yields `stateMonad S`.
-/
@[simp]
theorem stateTMonad_id (S : Type u) :
    stateTMonad S (Monad.id (Type u)) = stateMonad S :=
  translateMonad_id (typeStateAdj S)

/-- Step 0 of the paper's `join` calculation:
`((stateTMonad S T).μ.app X g) s = T.μ.app (X × S) (T.map (typeEval S (T.obj (X × S))) (g s))`. -/
theorem stateTMonad_μ_eq_join_fmap_ev (S : Type u) (T : Monad (Type u)) (X : Type u)
    (g : S ⟶ T.obj ((S ⟶ T.obj (X × S)) × S)) (s : S) :
    ((dsimp% (stateTMonad S T).μ.app X g) : S ⟶ T.obj (X × S)) s =
      T.μ.app (X × S) (T.map (typeEval S (T.obj (X × S))) (g s)) :=
  rfl

/-- Step 1 of the paper's `join` calculation (definitions of `fmap` and `join`):
`((stateTMonad S T).μ.app X g) s = monadBind T (monadBind T (g s) (fun p ↦ T.η.app _ (ev p))) id`.
-/
theorem stateTMonad_μ_eq_bind_pure_bind_id (S : Type u) (T : Monad (Type u)) (X : Type u)
    (g : S ⟶ T.obj ((S ⟶ T.obj (X × S)) × S)) (s : S) :
    ((dsimp% (stateTMonad S T).μ.app X g) : S ⟶ T.obj (X × S)) s =
      monadBind T
        (monadBind T (g s)
          (fun p ↦ T.η.app (T.obj (X × S)) (typeEval S (T.obj (X × S)) p)))
        _root_.id := by
  rw [stateTMonad_μ_eq_join_fmap_ev, μ_app_eq_monadBind_id, map_eq_monadBind_pure]

/-- Step 2 of the paper's `join` calculation (associativity axiom for `T`):
`monadBind T (g s) (fun p ↦ monadBind T (T.η.app _ (ev p)) id)`. -/
theorem stateTMonad_μ_eq_bind_assoc (S : Type u) (T : Monad (Type u)) (X : Type u)
    (g : S ⟶ T.obj ((S ⟶ T.obj (X × S)) × S)) (s : S) :
    ((dsimp% (stateTMonad S T).μ.app X g) : S ⟶ T.obj (X × S)) s =
      monadBind T (g s)
        (fun p ↦
          monadBind T (T.η.app (T.obj (X × S)) (typeEval S (T.obj (X × S)) p)) _root_.id) := by
  rw [stateTMonad_μ_eq_bind_pure_bind_id, monadBind_assoc]

/-- Step 3 of the paper's `join` calculation (left identity axiom for `T`):
`((stateTMonad S T).μ.app X g) s = monadBind T (g s) (fun p ↦ p.1 p.2)`. -/
theorem stateTMonad_μ_eq_monadBind (S : Type u) (T : Monad (Type u)) (X : Type u)
    (g : S ⟶ T.obj ((S ⟶ T.obj (X × S)) × S)) (s : S) :
    ((dsimp% (stateTMonad S T).μ.app X g) : S ⟶ T.obj (X × S)) s =
      monadBind T (g s) (fun p : (S ⟶ T.obj (X × S)) × S ↦ p.1 p.2) := by
  rw [stateTMonad_μ_eq_bind_assoc]
  congr 1
  funext p
  rw [monadBind_pure_left, typeEval_apply]
  rfl

/-- Explicit Kleisli bind formula for the translated state monad `stateTMonad S T`:
`(c >>= k) s = monadBind T (c s) (fun xs ↦ k xs.1 xs.2)`. -/
theorem stateTMonad_monadBind (S : Type u) (T : Monad (Type u)) {X Y : Type u}
    (c : S ⟶ T.obj (X × S)) (k : X → (S ⟶ T.obj (Y × S))) (s : S) :
    (show S ⟶ T.obj (Y × S) from monadBind (stateTMonad S T) c k) s =
      monadBind T (c s) (fun xs ↦ k xs.1 xs.2) := by
  change ((dsimp% (stateTMonad S T).μ.app Y ((stateTMonad S T).map (↾k) c)) :
      S ⟶ T.obj (Y × S)) s =
    monadBind T (c s) (fun xs ↦ k xs.1 xs.2)
  rw [stateTMonad_μ_eq_monadBind]
  change monadBind T (T.map (↾fun p : X × S ↦ (k p.1, p.2)) (c s))
      (fun p : (S ⟶ T.obj (Y × S)) × S ↦ p.1 p.2) =
    monadBind T (c s) (fun xs ↦ k xs.1 xs.2)
  rw [map_eq_monadBind_pure, monadBind_assoc]
  congr 1
  funext xs
  rw [monadBind_pure_left]
  rfl

/-- Canonical monad isomorphism `stateTMonad S (ofTypeMonad m) ≅ ofTypeMonad (StateT S m)`
wrapping and unwrapping the `TypeCat.Hom` function wrapper `S ⟶ m (X × S)` and Lean's
`StateT S m X`. -/
@[expose] def stateTMonadIso (S : Type u) (m : Type u → Type u)
    [_root_.Monad m] [LawfulMonad m] :
    stateTMonad S (ofTypeMonad m) ≅ ofTypeMonad (StateT S m) := by
  refine MonadIso.mk
    (NatIso.ofComponents
      (fun X ↦
        { hom := ↾fun (c : S ⟶ m (X × S)) ↦ StateT.mk (fun s ↦ c s)
          inv := ↾fun (c : StateT S m X) ↦ ↾fun s ↦ StateT.run c s
          hom_inv_id := rfl
          inv_hom_id := rfl })
      (fun {X Y} f ↦ ?_))
    (fun X ↦ ?_)
    (fun X ↦ ?_)
  · ext (c : S ⟶ m (X × S))
    apply StateT.ext
    intro s
    change (StateT.mk (fun s' ↦
        ((fun p : X × S ↦ (f p.1, p.2)) <$> (c s' : m (X × S))))).run s =
      (f <$> StateT.mk (fun s' ↦ c s')).run s
    rw [StateT.run_map, StateT.run_mk, StateT.run_mk]
  · ext x
    apply StateT.ext
    intro s
    change (pure (x, s) : m (X × S)) = (pure x : StateT S m X).run s
    rw [StateT.run_pure]
  · ext (g : S ⟶ m ((S ⟶ m (X × S)) × S))
    apply StateT.ext
    intro s
    have hμ : ((dsimp% (stateTMonad S (ofTypeMonad m)).μ.app X g) : S ⟶ m (X × S)) s =
        monadBind (ofTypeMonad m) (g s) (fun p : (S ⟶ m (X × S)) × S ↦ p.1 p.2) :=
      stateTMonad_μ_eq_monadBind S (ofTypeMonad m) X g s
    rw [ofTypeMonad_monadBind] at hμ
    change ((dsimp% (stateTMonad S (ofTypeMonad m)).μ.app X g) : S ⟶ m (X × S)) s =
      (joinM (StateT.mk (fun s' ↦
        (fun p : (S ⟶ m (X × S)) × S ↦ (StateT.mk (fun s'' ↦ p.1 s''), p.2)) <$> g s'))).run s
    rw [hμ]
    simp only [joinM, StateT.run_bind, StateT.run_mk, bind_map_left]
    rfl

@[simp]
lemma stateTMonadIso_hom_apply (S : Type u) (m : Type u → Type u)
    [_root_.Monad m] [LawfulMonad m] (X : Type u) (c : S ⟶ m (X × S)) (s : S) :
    ((dsimp% (stateTMonadIso S m).hom.app X c) : StateT S m X).run s = c s :=
  rfl

@[simp]
lemma stateTMonadIso_inv_apply (S : Type u) (m : Type u → Type u)
    [_root_.Monad m] [LawfulMonad m] (X : Type u) (c : StateT S m X) (s : S) :
    ((dsimp% (stateTMonadIso S m).inv.app X c) : S ⟶ m (X × S)) s = c.run s :=
  rfl

/-- Functoriality specialization: any monad isomorphism `e : T₁ ≅ T₂` on `Type u` lifts along
`stateTMonad S` to `stateTMonad S T₁ ≅ stateTMonad S T₂`. -/
@[expose] def stateTMonadMapIso (S : Type u) {T₁ T₂ : Monad (Type u)} (e : T₁ ≅ T₂) :
    stateTMonad S T₁ ≅ stateTMonad S T₂ :=
  translateMonadIso (typeStateAdj S) e

/-- Concrete non-vacuity witness on `StateT ℕ Option`: running the categorical state monad
transformer `stateTMonad ℕ (ofTypeMonad Option)` on two chained stateful computations matches
`StateT ℕ Option` bind via `stateTMonadIso ℕ Option`. -/
theorem stateTMonad_nat_option_witness :
    let step : ℕ ⟶ (ofTypeMonad Option).obj (ℕ × ℕ) :=
      ↾fun s ↦ if s = 0 then none else some (s + 1, s * 2)
    let cont : ℕ → (ℕ ⟶ (ofTypeMonad Option).obj (Bool × ℕ)) :=
      fun a ↦ ↾fun s ↦ some (decide (a < s), s + 3)
    ((stateTMonadIso ℕ Option).hom.app Bool
          (monadBind (stateTMonad ℕ (ofTypeMonad Option)) step cont)).run 0 = none ∧
      ((stateTMonadIso ℕ Option).hom.app Bool
          (monadBind (stateTMonad ℕ (ofTypeMonad Option)) step cont)).run 5 = some (true, 13) ∧
      ((stateTMonadIso ℕ Option).hom.app Bool
          (monadBind (stateTMonad ℕ (ofTypeMonad Option)) step cont)).run 5 =
        (((stateTMonadIso ℕ Option).hom.app ℕ step >>=
          fun a ↦ (stateTMonadIso ℕ Option).hom.app Bool (cont a)) :
          StateT ℕ Option Bool).run 5 := by
  intro step cont
  have h0 :
      (show ℕ ⟶ Option (Bool × ℕ) from
        monadBind (stateTMonad ℕ (ofTypeMonad Option)) step cont) 0 = none :=
    rfl
  have h5 :
      (show ℕ ⟶ Option (Bool × ℕ) from
        monadBind (stateTMonad ℕ (ofTypeMonad Option)) step cont) 5 = some (true, 13) :=
    rfl
  refine ⟨h0, h5, ?_⟩
  change (show ℕ ⟶ Option (Bool × ℕ) from
    monadBind (stateTMonad ℕ (ofTypeMonad Option)) step cont) 5 = _
  rw [h5]
  rfl

end StateTransformerSection

end Papers.arxiv_2503_20024
