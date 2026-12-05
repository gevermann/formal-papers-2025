module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Baković, "Comma 2-comonad I:
   Eilenberg-Moore 2-category of colax coalgebras", arXiv:2505.00682,
   https://arxiv.org/abs/2505.00682v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Sums.Basic
public import Papers.arxiv_2505_00682.CatColaxSq

/-!
# The Fibered Strict 2-Monad Ar on Cat × Cat and Disjoint-Sum Obstructions

This module formalizes the second part of Section 3 (`TACCO2.tex`, lines 2269–2323) of Igor
Baković, *"Comma 2-comonad I: Eilenberg-Moore 2-category of colax coalgebras"* (`arXiv:2505.00682`):

1. Strict 2-monads (`StrictTwoMonad`) and the fibered strict 2-monad $(\mathrm{Ar}, M, N)$ on
   $\mathscr{Cat} \times \mathscr{Cat}$ over $\mathrm{Pr}_1$ (`arTwoFunctor`, `arUnit`, `arMul`,
   `arTwoMonad`).
2. The canonical bijection between strict $\mathrm{Ar}$-algebras and functors
   (`arAlgebraEquivCatColaxSq`).
3. The involutive 2-natural swap automorphism `arSwap` on $\mathrm{Ar}^2$ intertwining
   $\mathrm{Ar}(N)$ and $N_{\mathrm{Ar}}$ while preserving $M$.
4. Disjoint-sum obstructions and sharp characterizations for the claimed adjoint string
   $\mathrm{Ar}(N) \dashv M \dashv N_{\mathrm{Ar}}$ and 2-cell
   $\Phi : \mathrm{Ar}(N) \Rightarrow N_{\mathrm{Ar}}$ (`arMapUnit_hom_unitAr_iff`,
   `unitAr_hom_arMapUnit_iff`, `arMapUnit_leftAdj_iff`, `arMul_leftAdj_unitAr_iff`,
   `frobenius2monad_counterexample`).

## Main declarations

- `Papers.arxiv_2505_00682.StrictTwoMonad`, `Papers.arxiv_2505_00682.arTwoFunctor`,
  `Papers.arxiv_2505_00682.arUnit`, `Papers.arxiv_2505_00682.arMul`,
  `Papers.arxiv_2505_00682.arTwoMonad`.
- `Papers.arxiv_2505_00682.arAlgebraEquivCatColaxSq`, `Papers.arxiv_2505_00682.arSwap`,
  `Papers.arxiv_2505_00682.arSwap_involutive`.
- `Papers.arxiv_2505_00682.arMapUnit_hom_unitAr_iff`,
  `Papers.arxiv_2505_00682.arMapUnit_leftAdj_iff`,
  `Papers.arxiv_2505_00682.arMul_leftAdj_unitAr_iff`,
  `Papers.arxiv_2505_00682.frobenius2monad_counterexample`.

## Source correspondence

- Section 3 (`TACCO2.tex`, lines 2269–2323):
  - `\label{Arr2fibered}`, `\label{Arr2fibered2}`:
    `arTwoFunctor`, `arUnit`, `arMul`, `arTwoMonad`, `arAlgebraEquivCatColaxSq`
  - `\label{Str2alg}`, `\label{Frobenius2monad}`:
    `arMapUnit`, `unitAr`, `arSwap`, `arMapUnit_hom_unitAr_iff`, `arMapUnit_leftAdj_iff`,
    `arMul_leftAdj_unitAr_iff`, `frobenius2monad_counterexample`

## Formalization Notes

Equations `\label{adjointstring}` and `\label{Phi}` and Theorem `\label{Frobenius2monad}`
(`TACCO2.tex`, lines 2290–2323) claim an adjoint string
$\mathrm{Ar}(N) \dashv M \dashv N_{\mathrm{Ar}}$ and an iso-modification
$\Phi : \mathrm{Ar}(N) \Rightarrow N_{\mathrm{Ar}}$. Because the two copies of $\mathscr{X}$ in
$\mathscr{X} + (\mathscr{X} + \mathscr{Y})$ lie in disjoint summands with empty cross-hom sets, no
such 2-cell or adjunction exists whenever $\mathscr{X}$ is nonempty (`arMapUnit_hom_unitAr_iff`,
`arMapUnit_leftAdj_iff`, `arMul_leftAdj_unitAr_iff`); what exists globally is the involutive
2-natural automorphism `arSwap : Ar² ⇒ Ar²` satisfying `arMapUnit P ≫ arSwap.app P = unitAr P` and
`arSwap.app P ≫ arMul.app P = arMul.app P`.

All proofs in this module use only standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2505_00682

open CategoryTheory CategoryTheory.Bicategory CatColaxSq

universe w₁ v₁ u₁ u

/-! ### Part B: The Fibered Strict 2-Monad `Ar` on `Cat × Cat` -/

/-- A strict 2-monad $(T, \eta, \mu)$ on a strict 2-category `C`. -/
structure StrictTwoMonad
    {C : Type u₁} [Bicategory.{w₁, v₁} C] [Bicategory.Strict C]
    (T : StrictPseudofunctor C C) where
  /-- Unit 2-natural transformation $\mathbf{1}_C \Rightarrow T$. -/
  unit : StrictTwoNatTrans (strictId C) T
  /-- Multiplication 2-natural transformation $T^2 \Rightarrow T$. -/
  mul : StrictTwoNatTrans (strictComp T T) T
  /-- Left unit law $\mu \cdot \eta T = \mathbf{1}_T$. -/
  mul_unit_left (c : C) : unit.app (T.obj c) ≫ mul.app c = 𝟙 (T.obj c)
  /-- Right unit law $\mu \cdot T\eta = \mathbf{1}_T$. -/
  mul_unit_right (c : C) : T.map (unit.app c) ≫ mul.app c = 𝟙 (T.obj c)
  /-- Associativity law $\mu \cdot T\mu = \mu \cdot \mu T$. -/
  mul_assoc (c : C) : T.map (mul.app c) ≫ mul.app c = mul.app (T.obj c) ≫ mul.app c

/-- Underlying 1-categorical monad induced by a strict 2-monad. -/
noncomputable def StrictTwoMonad.toMonad
    {C : Type u₁} [Bicategory.{w₁, v₁} C] [Bicategory.Strict C]
    {T : StrictPseudofunctor C C} (M : StrictTwoMonad T) :
    CategoryTheory.Monad C where
  toFunctor := T.toFunctor
  η := { app := M.unit.app, naturality := fun _ _ f ↦ M.unit.naturality f }
  μ := { app := M.mul.app, naturality := fun _ _ f ↦ M.mul.naturality f }
  left_unit := M.mul_unit_left
  right_unit := M.mul_unit_right
  assoc := M.mul_assoc

/-- Extensionality for 2-cells in `Cat × Cat`. -/
lemma prodHom₂Ext {P Q : Cat.{u, u} × Cat.{u, u}} {f g : P ⟶ Q} {α β : f ⟶ g}
    (h1 : α.1 = β.1)
    (h2 : ∀ x : P.2, α.2.toNatTrans.app x = β.2.toNatTrans.app x) : α = β :=
  Prod.ext h1 (Cat.Hom₂.ext (NatTrans.ext (funext h2)))

private lemma eq_conj_defeq {C : Type*} [Category* C] {x y : C}
    (p : x = x) (q : y = y) {f g : x ⟶ y} (h : f = g) :
    f = eqToHom p ≫ g ≫ eqToHom q := by
  subst h; simp

private lemma comp_eqToHom_eq_eqToHom_comp_defeq {C : Type*} [Category* C] {x y : C}
    (p : y = y) (q : x = x) {f g : x ⟶ y} (h : f = g) :
    f ≫ eqToHom p = eqToHom q ≫ g := by
  subst h; simp

private lemma prodHom₂_comp_fst {P Q : Cat.{u, u} × Cat.{u, u}} {f g h : P ⟶ Q}
    (α : f ⟶ g) (β : g ⟶ h) : (α ≫ β).1 = α.1 ≫ β.1 := rfl

private lemma prodHom₂_comp_snd {P Q : Cat.{u, u} × Cat.{u, u}} {f g h : P ⟶ Q}
    (α : f ⟶ g) (β : g ⟶ h) : (α ≫ β).2 = α.2 ≫ β.2 := rfl

private lemma prodHom₂_eqToHom_fst {P Q : Cat.{u, u} × Cat.{u, u}} {f g : P ⟶ Q} (h : f = g) :
    (eqToHom h : f ⟶ g).1 = eqToHom congr(($h).1) := by
  cases h; rfl

private lemma prodHom₂_eqToHom_snd {P Q : Cat.{u, u} × Cat.{u, u}} {f g : P ⟶ Q} (h : f = g) :
    (eqToHom h : f ⟶ g).2 = eqToHom congr(($h).2) := by
  cases h; rfl

private lemma prodHom₂_whiskerLeft_fst {P Q R : Cat.{u, u} × Cat.{u, u}}
    (f : P ⟶ Q) {g h : Q ⟶ R} (η : g ⟶ h) : (f ◁ η).1 = f.1 ◁ η.1 := rfl

private lemma prodHom₂_whiskerLeft_snd {P Q R : Cat.{u, u} × Cat.{u, u}}
    (f : P ⟶ Q) {g h : Q ⟶ R} (η : g ⟶ h) : (f ◁ η).2 = f.2 ◁ η.2 := rfl

private lemma prodHom₂_whiskerRight_fst {P Q R : Cat.{u, u} × Cat.{u, u}}
    {f g : P ⟶ Q} (η : f ⟶ g) (h : Q ⟶ R) : (η ▷ h).1 = η.1 ▷ h.1 := rfl

private lemma prodHom₂_whiskerRight_snd {P Q R : Cat.{u, u} × Cat.{u, u}}
    {f g : P ⟶ Q} (η : f ⟶ g) (h : Q ⟶ R) : (η ▷ h).2 = η.2 ▷ h.2 := rfl

private lemma cat_whisker_id_comm {A B : Cat.{u, u}} {f g : A ⟶ B} (η : f ⟶ g)
    (h₁ : f ≫ 𝟙 B = 𝟙 A ≫ f) (h₂ : g ≫ 𝟙 B = 𝟙 A ≫ g) :
    η ▷ 𝟙 B ≫ eqToHom h₂ = eqToHom h₁ ≫ 𝟙 A ◁ η := by
  apply Cat.Hom₂.ext
  ext x
  simp only [Cat.Hom₂.comp_app, catHom₂_eqToHom_toNatTrans_app, Cat.whiskerRight_app,
    Cat.whiskerLeft_app]
  exact comp_eqToHom_eq_eqToHom_comp_defeq _ _ rfl

/-- Object action of the fibered 2-functor $\mathrm{Ar}(\mathscr{X}, \mathscr{Y}) :=
(\mathscr{X}, \mathscr{X} + \mathscr{Y})$. -/
abbrev arObj (P : Cat.{u, u} × Cat.{u, u}) : Cat.{u, u} × Cat.{u, u} :=
  (P.1, Cat.of (P.1 ⊕ P.2))

/-- 1-cell action $\mathrm{Ar}(F, G) := (F, F + G)$. -/
def arMap {P Q : Cat.{u, u} × Cat.{u, u}} (f : P ⟶ Q) : arObj P ⟶ arObj Q :=
  (f.1, (Functor.sum f.1.toFunctor f.2.toFunctor).toCatHom)

@[simp] lemma arMap_fst {P Q : Cat.{u, u} × Cat.{u, u}} (f : P ⟶ Q) : (arMap f).1 = f.1 := rfl
@[simp] lemma arMap_snd_toFunctor {P Q : Cat.{u, u} × Cat.{u, u}} (f : P ⟶ Q) :
    (arMap f).2.toFunctor = Functor.sum f.1.toFunctor f.2.toFunctor := rfl

/-- 2-cell action $\mathrm{Ar}(\alpha, \beta) := (\alpha, \alpha + \beta)$. -/
def arMap₂ {P Q : Cat.{u, u} × Cat.{u, u}} {f g : P ⟶ Q} (η : f ⟶ g) : arMap f ⟶ arMap g :=
  (η.1, (NatTrans.sum η.1.toNatTrans η.2.toNatTrans).toCatHom₂)

@[simp] lemma arMap₂_fst {P Q : Cat.{u, u} × Cat.{u, u}} {f g : P ⟶ Q} (η : f ⟶ g) :
    (arMap₂ η).1 = η.1 := rfl

@[simp] lemma arMap₂_snd_toNatTrans {P Q : Cat.{u, u} × Cat.{u, u}} {f g : P ⟶ Q} (η : f ⟶ g) :
    (arMap₂ η).2.toNatTrans = NatTrans.sum η.1.toNatTrans η.2.toNatTrans := rfl

lemma arCore_map_id (P : Cat.{u, u} × Cat.{u, u}) : arMap (𝟙 P) = 𝟙 (arObj P) := by
  refine Prod.ext rfl (Cat.ext (Functor.ext (fun x ↦ by cases x <;> rfl) (fun _ _ m ↦ ?_)))
  cases m <;> exact eq_conj_defeq _ _ rfl

lemma arCore_map_comp {P Q R : Cat.{u, u} × Cat.{u, u}} (f : P ⟶ Q) (g : Q ⟶ R) :
    arMap (f ≫ g) = arMap f ≫ arMap g := by
  refine Prod.ext rfl (Cat.ext (Functor.ext (fun x ↦ by cases x <;> rfl) (fun _ _ m ↦ ?_)))
  cases m <;> exact eq_conj_defeq _ _ rfl

/-- Core data for `arTwoFunctor`. -/
def arCore :
    StrictPseudofunctorPreCore (Cat.{u, u} × Cat.{u, u}) (Cat.{u, u} × Cat.{u, u}) where
  obj := arObj
  map := arMap
  map_id := arCore_map_id
  map_comp := arCore_map_comp
  map₂ := arMap₂
  map₂_id _ := prodHom₂Ext rfl (fun x ↦ by cases x <;> rfl)
  map₂_comp _ _ := prodHom₂Ext rfl (fun x ↦ by cases x <;> rfl)
  map₂_whisker_left {P Q R} f {g h} η :=
    prodHom₂Ext
      (by
        simp only [prodHom₂_comp_fst, prodHom₂_eqToHom_fst, prodHom₂_whiskerLeft_fst,
          arMap₂_fst, arMap_fst]
        exact eq_conj_defeq _ _ rfl)
      (fun x ↦ by
        simp only [prodHom₂_comp_snd, prodHom₂_eqToHom_snd, prodHom₂_whiskerLeft_snd,
          Cat.Hom₂.comp_app, catHom₂_eqToHom_toNatTrans_app, Cat.whiskerLeft_app,
          arMap₂_snd_toNatTrans, arMap_snd_toFunctor]
        cases x <;> exact eq_conj_defeq _ _ rfl)
  map₂_whisker_right {P Q R} {f g} η h :=
    prodHom₂Ext
      (by
        simp only [prodHom₂_comp_fst, prodHom₂_eqToHom_fst, prodHom₂_whiskerRight_fst,
          arMap₂_fst, arMap_fst]
        exact eq_conj_defeq _ _ rfl)
      (fun x ↦ by
        simp only [prodHom₂_comp_snd, prodHom₂_eqToHom_snd, prodHom₂_whiskerRight_snd,
          Cat.Hom₂.comp_app, catHom₂_eqToHom_toNatTrans_app, Cat.whiskerRight_app,
          arMap₂_snd_toNatTrans, arMap_snd_toFunctor]
        cases x <;> exact eq_conj_defeq _ _ rfl)

/-- The strict fibered 2-functor $\mathrm{Ar} : \mathscr{Cat} \times \mathscr{Cat} \to
\mathscr{Cat} \times \mathscr{Cat}$. -/
noncomputable abbrev arTwoFunctor :
    StrictPseudofunctor (Cat.{u, u} × Cat.{u, u}) (Cat.{u, u} × Cat.{u, u}) :=
  { StrictPseudofunctor.mk'' arCore.{u} with
    obj := arObj
    map := arMap
    map₂ := arMap₂ }

/-- Second component of the unit $N_{(\mathscr{X},\mathscr{Y})} = (I_{\mathscr{X}},
\iota_{\mathscr{Y}})$. -/
def arUnit₂ (X Y : Cat.{u, u}) : Y ⥤ X ⊕ Y := Sum.inr_ X Y

@[simp] lemma arUnit₂_obj (X Y : Cat.{u, u}) (y : Y) : (arUnit₂ X Y).obj y = Sum.inr y := rfl

/-- Unit 2-natural transformation $N : \mathbf{1}_{\mathscr{Cat} \times \mathscr{Cat}} \Rightarrow
\mathrm{Ar}$. -/
noncomputable def arUnit :
    StrictTwoNatTrans (strictId (Cat.{u, u} × Cat.{u, u})) arTwoFunctor.{u} where
  app P := (𝟙 P.1, (arUnit₂ P.1 P.2).toCatHom)
  naturality {P Q} f := by
    refine Prod.ext (by simp) (Cat.ext (Functor.ext (fun _ ↦ rfl) (fun _ _ m ↦ ?_)))
    exact eq_conj_defeq _ _ rfl
  naturality₂ {P Q} {f g} η :=
    prodHom₂Ext
      (by
        simp only [prodHom₂_comp_fst, prodHom₂_eqToHom_fst, prodHom₂_whiskerRight_fst,
          prodHom₂_whiskerLeft_fst]
        exact cat_whisker_id_comm η.1 _ _)
      (fun y ↦ by
        simp only [prodHom₂_comp_snd, prodHom₂_eqToHom_snd, prodHom₂_whiskerRight_snd,
          prodHom₂_whiskerLeft_snd, Cat.Hom₂.comp_app, catHom₂_eqToHom_toNatTrans_app,
          Cat.whiskerRight_app, Cat.whiskerLeft_app]
        exact comp_eqToHom_eq_eqToHom_comp_defeq _ _ rfl)

@[simp] lemma arUnit_app_fst (P : Cat.{u, u} × Cat.{u, u}) : (arUnit.app P).1 = 𝟙 P.1 := rfl
@[simp] lemma arUnit_app_snd_toFunctor (P : Cat.{u, u} × Cat.{u, u}) :
    (arUnit.app P).2.toFunctor = arUnit₂ P.1 P.2 := rfl

/-- Second component of the multiplication $M_{(\mathscr{X},\mathscr{Y})} :
\mathscr{X} + (\mathscr{X} + \mathscr{Y}) \to \mathscr{X} + \mathscr{Y}$. -/
def arMul₂ (X Y : Cat.{u, u}) : X ⊕ (X ⊕ Y) ⥤ X ⊕ Y :=
  (Sum.inl_ X Y).sum' (𝟭 (X ⊕ Y))

@[simp] lemma arMul₂_obj_inl (X Y : Cat.{u, u}) (x : X) :
    (arMul₂ X Y).obj (Sum.inl x) = Sum.inl x := rfl
@[simp] lemma arMul₂_obj_inr (X Y : Cat.{u, u}) (z : X ⊕ Y) :
    (arMul₂ X Y).obj (Sum.inr z) = z := rfl

/-- Multiplication 2-natural transformation $M : \mathrm{Ar}^2 \Rightarrow \mathrm{Ar}$. -/
noncomputable def arMul :
    StrictTwoNatTrans (strictComp arTwoFunctor.{u} arTwoFunctor.{u}) arTwoFunctor.{u} where
  app P := (𝟙 P.1, (arMul₂ P.1 P.2).toCatHom)
  naturality {P Q} f := by
    refine Prod.ext (by simp) (Cat.ext (Functor.ext (fun z ↦ ?_) (fun _ _ m ↦ ?_)))
    · rcases z with x | (x | y) <;> rfl
    · cases m with
      | inl _ _ m => exact eq_conj_defeq _ _ rfl
      | inr _ _ m => cases m <;> exact eq_conj_defeq _ _ rfl
  naturality₂ {P Q} {f g} η :=
    prodHom₂Ext
      (by
        simp only [prodHom₂_comp_fst, prodHom₂_eqToHom_fst, prodHom₂_whiskerRight_fst,
          prodHom₂_whiskerLeft_fst]
        exact cat_whisker_id_comm η.1 _ _)
      (fun z ↦ by
        simp only [prodHom₂_comp_snd, prodHom₂_eqToHom_snd, prodHom₂_whiskerRight_snd,
          prodHom₂_whiskerLeft_snd, Cat.Hom₂.comp_app, catHom₂_eqToHom_toNatTrans_app,
          Cat.whiskerRight_app, Cat.whiskerLeft_app]
        rcases z with x | (x | y) <;> exact comp_eqToHom_eq_eqToHom_comp_defeq _ _ rfl)

@[simp] lemma arMul_app_fst (P : Cat.{u, u} × Cat.{u, u}) : (arMul.app P).1 = 𝟙 P.1 := rfl
@[simp] lemma arMul_app_snd_toFunctor (P : Cat.{u, u} × Cat.{u, u}) :
    (arMul.app P).2.toFunctor = arMul₂ P.1 P.2 := rfl

/-- Strict 2-monad structure $(\mathrm{Ar}, M, N)$ on $\mathscr{Cat} \times \mathscr{Cat}$. -/
noncomputable def arTwoMonad : StrictTwoMonad arTwoFunctor.{u} where
  unit := arUnit
  mul := arMul
  mul_unit_left P := by
    refine Prod.ext (by simp) (Cat.ext (Functor.ext (fun z ↦ by cases z <;> rfl) (fun _ _ m ↦ ?_)))
    cases m <;> exact eq_conj_defeq _ _ rfl
  mul_unit_right P := by
    refine Prod.ext (by simp) (Cat.ext (Functor.ext (fun z ↦ by cases z <;> rfl) (fun _ _ m ↦ ?_)))
    cases m <;> exact eq_conj_defeq _ _ rfl
  mul_assoc P := by
    refine Prod.ext (by simp) (Cat.ext (Functor.ext (fun z ↦ ?_) (fun _ _ m ↦ ?_)))
    · rcases z with x | (x | (x | y)) <;> rfl
    · cases m with
      | inl _ _ m => exact eq_conj_defeq _ _ rfl
      | inr _ _ m =>
        cases m with
        | inl _ _ m => exact eq_conj_defeq _ _ rfl
        | inr _ _ m => cases m <;> exact eq_conj_defeq _ _ rfl

@[simp] lemma arTwoMonad_unit : arTwoMonad.{u}.unit = arUnit := rfl
@[simp] lemma arTwoMonad_mul : arTwoMonad.{u}.mul = arMul := rfl

/-- `arTwoFunctor` is strictly fibered over $\mathrm{Pr}_1$ on objects. -/
lemma arTwoFunctor_fibered_obj (P : Cat.{u, u} × Cat.{u, u}) :
    (Bicategory.Prod.fst Cat.{u, u} Cat.{u, u}).obj (arTwoFunctor.obj P) =
      (Bicategory.Prod.fst Cat.{u, u} Cat.{u, u}).obj P := rfl

/-- `arTwoFunctor` is strictly fibered over $\mathrm{Pr}_1$ on 1-cells. -/
lemma arTwoFunctor_fibered_map {P Q : Cat.{u, u} × Cat.{u, u}} (f : P ⟶ Q) :
    (Bicategory.Prod.fst Cat.{u, u} Cat.{u, u}).map (arTwoFunctor.map f) =
      (Bicategory.Prod.fst Cat.{u, u} Cat.{u, u}).map f := rfl

/-- `arTwoFunctor` is strictly fibered over $\mathrm{Pr}_1$ on 2-cells. -/
lemma arTwoFunctor_fibered_map₂ {P Q : Cat.{u, u} × Cat.{u, u}} {f g : P ⟶ Q} (η : f ⟶ g) :
    (Bicategory.Prod.fst Cat.{u, u} Cat.{u, u}).map₂ (arTwoFunctor.map₂ η) =
      (Bicategory.Prod.fst Cat.{u, u} Cat.{u, u}).map₂ η := rfl

/-- The unit $N$ is vertical over $\mathrm{Pr}_1$. -/
lemma arUnit_fibered (P : Cat.{u, u} × Cat.{u, u}) :
    (Bicategory.Prod.fst Cat.{u, u} Cat.{u, u}).map (arUnit.app P) = 𝟙 P.1 := rfl

/-- The multiplication $M$ is vertical over $\mathrm{Pr}_1$. -/
lemma arMul_fibered (P : Cat.{u, u} × Cat.{u, u}) :
    (Bicategory.Prod.fst Cat.{u, u} Cat.{u, u}).map (arMul.app P) = 𝟙 P.1 := rfl

/-- Strict algebras of the fibered 2-monad $\mathrm{Ar}$ on $\mathscr{Cat} \times \mathscr{Cat}$
are in canonical bijection with functors. -/
noncomputable def arAlgebraEquivCatColaxSq :
    arTwoMonad.{u}.toMonad.Algebra ≃ CatColaxSq.{u} where
  toFun X :=
    { dom := X.A.1
      cod := X.A.2
      functor := Sum.inl_ X.A.1 X.A.2 ⋙ X.a.2.toFunctor }
  invFun G :=
    { A := (G.dom, G.cod)
      a := ((𝟙 G.dom : G.dom ⟶ G.dom), (G.functor.sum' (𝟭 G.cod)).toCatHom)
      unit := by
        refine Prod.ext (Category.id_comp _)
          (Cat.ext (Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ eq_conj_defeq _ _ rfl)))
      assoc := by
        refine Prod.ext rfl
          (Cat.ext (Functor.ext (fun z ↦ ?_) (fun _ _ m ↦ ?_)))
        · rcases z with x | (x | y) <;> rfl
        · cases m with
          | inl _ _ m => exact eq_conj_defeq _ _ rfl
          | inr _ _ m => cases m <;> exact eq_conj_defeq _ _ rfl }
  left_inv X := by
    rcases X with ⟨⟨dom, cod⟩, ⟨a₁, a₂⟩, hunit, hassoc⟩
    have hunit' : arUnit.app (dom, cod) ≫ (a₁, a₂) = 𝟙 (dom, cod) := hunit
    have ha₁ : a₁ = 𝟙 dom :=
      (Category.id_comp (a₁ : dom ⟶ dom)).symm.trans (congrArg Prod.fst hunit')
    have hunit₂ : Sum.inr_ dom cod ⋙ a₂.toFunctor = 𝟭 cod := by
      have h2 : (arUnit.app (dom, cod)).2 ≫ a₂ = 𝟙 cod := congrArg Prod.snd hunit'
      exact congrArg Cat.Hom.toFunctor h2
    have ha₂ : ((Sum.inl_ dom cod ⋙ a₂.toFunctor).sum' (𝟭 cod)).toCatHom = a₂ := by
      apply Cat.ext
      refine Functor.ext (fun z ↦ ?_) (fun _ _ m ↦ ?_)
      · cases z with
        | inl x => rfl
        | inr y => exact (congrArg (fun F : cod ⥤ cod ↦ F.obj y) hunit₂).symm
      · cases m with
        | inl _ _ _ => exact eq_conj_defeq _ _ rfl
        | inr _ _ m => exact functor_map_eq_of_eq hunit₂.symm m
    have ha : ((𝟙 dom : dom ⟶ dom),
        ((Sum.inl_ dom cod ⋙ a₂.toFunctor).sum' (𝟭 cod)).toCatHom) = (a₁, a₂) :=
      Prod.ext ha₁.symm ha₂
    dsimp only
    congr 1
  right_inv G := by
    cases G
    rfl

@[simp] lemma arAlgebraEquivCatColaxSq_toFun_dom (X : arTwoMonad.{u}.toMonad.Algebra) :
    (arAlgebraEquivCatColaxSq X).dom = X.A.1 := rfl

@[simp] lemma arAlgebraEquivCatColaxSq_toFun_cod (X : arTwoMonad.{u}.toMonad.Algebra) :
    (arAlgebraEquivCatColaxSq X).cod = X.A.2 := rfl

@[simp] lemma arAlgebraEquivCatColaxSq_toFun_functor (X : arTwoMonad.{u}.toMonad.Algebra) :
    (arAlgebraEquivCatColaxSq X).functor = Sum.inl_ X.A.1 X.A.2 ⋙ X.a.2.toFunctor := rfl

/-! ### Involutive swap on `Ar²` and disjoint-sum obstructions for `Frobenius2monad` -/

/-- Second component of the involutive endofunctor swapping the two copies of $\mathscr{X}$ in
$\mathscr{X} + (\mathscr{X} + \mathscr{Y})$. -/
def arSwap₂ (X Y : Cat.{u, u}) : X ⊕ (X ⊕ Y) ⥤ X ⊕ (X ⊕ Y) :=
  (Sum.inl_ X Y ⋙ Sum.inr_ X (X ⊕ Y)).sum'
    ((Sum.inl_ X (X ⊕ Y)).sum' (Sum.inr_ X Y ⋙ Sum.inr_ X (X ⊕ Y)))

@[simp] lemma arSwap₂_obj_inl (X Y : Cat.{u, u}) (x : X) :
    (arSwap₂ X Y).obj (Sum.inl x) = Sum.inr (Sum.inl x) := rfl
@[simp] lemma arSwap₂_obj_inr_inl (X Y : Cat.{u, u}) (x : X) :
    (arSwap₂ X Y).obj (Sum.inr (Sum.inl x)) = Sum.inl x := rfl
@[simp] lemma arSwap₂_obj_inr_inr (X Y : Cat.{u, u}) (y : Y) :
    (arSwap₂ X Y).obj (Sum.inr (Sum.inr y)) = Sum.inr (Sum.inr y) := rfl

/-- The involutive 2-natural automorphism $\sigma : \mathrm{Ar}^2 \Rightarrow \mathrm{Ar}^2$
exchanging the two copies of $\mathscr{X}$ in $\mathscr{X} + (\mathscr{X} + \mathscr{Y})$. -/
noncomputable def arSwap :
    StrictTwoNatTrans (strictComp arTwoFunctor.{u} arTwoFunctor.{u})
      (strictComp arTwoFunctor.{u} arTwoFunctor.{u}) where
  app P := (𝟙 P.1, (arSwap₂ P.1 P.2).toCatHom)
  naturality {P Q} f := by
    refine Prod.ext (by simp) (Cat.ext (Functor.ext (fun z ↦ ?_) (fun _ _ m ↦ ?_)))
    · rcases z with x | (x | y) <;> rfl
    · cases m with
      | inl _ _ m => exact eq_conj_defeq _ _ rfl
      | inr _ _ m => cases m <;> exact eq_conj_defeq _ _ rfl
  naturality₂ {P Q} {f g} η :=
    prodHom₂Ext
      (by
        simp only [prodHom₂_comp_fst, prodHom₂_eqToHom_fst, prodHom₂_whiskerRight_fst,
          prodHom₂_whiskerLeft_fst]
        exact cat_whisker_id_comm η.1 _ _)
      (fun z ↦ by
        simp only [prodHom₂_comp_snd, prodHom₂_eqToHom_snd, prodHom₂_whiskerRight_snd,
          prodHom₂_whiskerLeft_snd, Cat.Hom₂.comp_app, catHom₂_eqToHom_toNatTrans_app,
          Cat.whiskerRight_app, Cat.whiskerLeft_app]
        rcases z with x | (x | y) <;> exact comp_eqToHom_eq_eqToHom_comp_defeq _ _ rfl)

@[simp] lemma arSwap_app_fst (P : Cat.{u, u} × Cat.{u, u}) : (arSwap.app P).1 = 𝟙 P.1 := rfl
@[simp] lemma arSwap_app_snd_toFunctor (P : Cat.{u, u} × Cat.{u, u}) :
    (arSwap.app P).2.toFunctor = arSwap₂ P.1 P.2 := rfl

/-- $\sigma$ is strictly involutive: $\sigma \circ \sigma = \mathbf{1}_{\mathrm{Ar}^2}$. -/
lemma arSwap_involutive (P : Cat.{u, u} × Cat.{u, u}) :
    arSwap.app P ≫ arSwap.app P = 𝟙 (arObj (arObj P)) := by
  refine Prod.ext (by simp) (Cat.ext (Functor.ext (fun z ↦ ?_) (fun _ _ m ↦ ?_)))
  · rcases z with x | (x | y) <;> rfl
  · cases m with
    | inl _ _ m => exact eq_conj_defeq _ _ rfl
    | inr _ _ m => cases m <;> exact eq_conj_defeq _ _ rfl

/-- Component $\mathrm{Ar}(N_{(\mathscr{X},\mathscr{Y})}) = (I_{\mathscr{X}},
I_{\mathscr{X}} + \iota_{\mathscr{Y}})$. -/
noncomputable abbrev arMapUnit (P : Cat.{u, u} × Cat.{u, u}) : arObj P ⟶ arObj (arObj P) :=
  arTwoFunctor.map (arUnit.app P)

/-- Component $N_{\mathrm{Ar}(\mathscr{X},\mathscr{Y})} = (I_{\mathscr{X}},
\iota_{\mathscr{X} + \mathscr{Y}})$. -/
noncomputable abbrev unitAr (P : Cat.{u, u} × Cat.{u, u}) : arObj P ⟶ arObj (arObj P) :=
  arUnit.app (arObj P)

/-- Second functor component of $\mathrm{Ar}(N_{(\mathscr{X},\mathscr{Y})})$. -/
noncomputable abbrev arMapUnit₂ (P : Cat.{u, u} × Cat.{u, u}) :
    P.1 ⊕ P.2 ⥤ P.1 ⊕ (P.1 ⊕ P.2) :=
  (arMapUnit P).2.toFunctor

/-- Second functor component of $N_{\mathrm{Ar}(\mathscr{X},\mathscr{Y})}$. -/
noncomputable abbrev unitAr₂ (P : Cat.{u, u} × Cat.{u, u}) :
    P.1 ⊕ P.2 ⥤ P.1 ⊕ (P.1 ⊕ P.2) :=
  (unitAr P).2.toFunctor

/-- The involutive swap intertwines the two unit inclusions:
$\mathrm{Ar}(N) \gg \sigma = N_{\mathrm{Ar}}$. -/
lemma arMapUnit_comp_arSwap (P : Cat.{u, u} × Cat.{u, u}) :
    arMapUnit P ≫ arSwap.app P = unitAr P := by
  refine Prod.ext (by simp [arMapUnit, unitAr])
    (Cat.ext (Functor.ext (fun z ↦ by cases z <;> rfl) (fun _ _ m ↦ ?_)))
  cases m <;> exact eq_conj_defeq _ _ rfl

/-- Symmetrically, $N_{\mathrm{Ar}} \gg \sigma = \mathrm{Ar}(N)$. -/
lemma unitAr_comp_arSwap (P : Cat.{u, u} × Cat.{u, u}) :
    unitAr P ≫ arSwap.app P = arMapUnit P := by
  rw [← arMapUnit_comp_arSwap P, Category.assoc, arSwap_involutive P, Category.comp_id]

/-- The multiplication $M$ is invariant under the swap $\sigma$: $\sigma \gg M = M$. -/
lemma arSwap_comp_arMul (P : Cat.{u, u} × Cat.{u, u}) :
    arSwap.app P ≫ arMul.app P = arMul.app P := by
  refine Prod.ext (by simp) (Cat.ext (Functor.ext (fun z ↦ ?_) (fun _ _ m ↦ ?_)))
  · rcases z with x | (x | y) <;> rfl
  · cases m with
    | inl _ _ m => exact eq_conj_defeq _ _ rfl
    | inr _ _ m => cases m <;> exact eq_conj_defeq _ _ rfl

/-- $\mathrm{Ar}(N_{(\mathscr{X},\mathscr{Y})})$ is fully faithful on its second factor. -/
noncomputable def arMapUnit₂_fullyFaithful (P : Cat.{u, u} × Cat.{u, u}) :
    (arMapUnit₂ P).FullyFaithful where
  preimage {z₁ z₂} f :=
    match z₁, z₂, f with
    | .inl _, .inl _, f => f
    | .inr _, .inr _, f => ULift.down f
  map_preimage {z₁ z₂} f := by
    cases z₁ <;> cases z₂
    · rfl
    · exact False.elim (hom_inl_inr_false P.1 (P.1 ⊕ P.2) f)
    · exact False.elim (hom_inr_inl_false (P.1 ⊕ P.2) P.1 f)
    · rfl
  preimage_map f := by cases f <;> rfl

/-- $N_{\mathrm{Ar}(\mathscr{X},\mathscr{Y})}$ is fully faithful on its second factor. -/
noncomputable def unitAr₂_fullyFaithful (P : Cat.{u, u} × Cat.{u, u}) :
    (unitAr₂ P).FullyFaithful where
  preimage f := ULift.down f
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Whenever $\mathscr{X}$ is nonempty, no 2-cell
$\mathrm{Ar}(N_{(\mathscr{X},\mathscr{Y})}) \Rightarrow N_{\mathrm{Ar}(\mathscr{X},\mathscr{Y})}$
exists. -/
theorem arMapUnit_hom_unitAr_isEmpty (P : Cat.{u, u} × Cat.{u, u}) [hX : Nonempty P.1] :
    IsEmpty (arMapUnit P ⟶ unitAr P) := by
  refine ⟨fun Φ ↦ ?_⟩
  rcases hX with ⟨x⟩
  exact hom_inl_inr_false P.1 (P.1 ⊕ P.2) (Φ.2.toNatTrans.app (Sum.inl x))

/-- Whenever $\mathscr{X}$ is nonempty, no 2-cell
$N_{\mathrm{Ar}(\mathscr{X},\mathscr{Y})} \Rightarrow \mathrm{Ar}(N_{(\mathscr{X},\mathscr{Y})})$
exists either. -/
theorem unitAr_hom_arMapUnit_isEmpty (P : Cat.{u, u} × Cat.{u, u}) [hX : Nonempty P.1] :
    IsEmpty (unitAr P ⟶ arMapUnit P) := by
  refine ⟨fun Φ ↦ ?_⟩
  rcases hX with ⟨x⟩
  exact hom_inr_inl_false (P.1 ⊕ P.2) P.1 (Φ.2.toNatTrans.app (Sum.inl x))

/-- Whenever $\mathscr{X}$ is nonempty, no adjunction $\mathrm{Ar}(N) \dashv M$ exists on the
second factor. -/
theorem arMapUnit_leftAdj_isEmpty (P : Cat.{u, u} × Cat.{u, u}) [hX : Nonempty P.1] :
    IsEmpty (arMapUnit₂ P ⊣ arMul₂ P.1 P.2) := by
  refine ⟨fun adj ↦ ?_⟩
  rcases hX with ⟨x⟩
  exact hom_inl_inr_false P.1 (P.1 ⊕ P.2) (adj.counit.app (Sum.inr (Sum.inl x)))

/-- Whenever $\mathscr{X}$ is nonempty, no adjunction $M \dashv N_{\mathrm{Ar}}$ exists on the
second factor. -/
theorem arMul_leftAdj_unitAr_isEmpty (P : Cat.{u, u} × Cat.{u, u}) [hX : Nonempty P.1] :
    IsEmpty (arMul₂ P.1 P.2 ⊣ unitAr₂ P) := by
  refine ⟨fun adj ↦ ?_⟩
  rcases hX with ⟨x⟩
  exact hom_inl_inr_false P.1 (P.1 ⊕ P.2) (adj.unit.app (Sum.inl x))

private lemma arMapUnit_eq_unitAr_of_isEmpty (P : Cat.{u, u} × Cat.{u, u}) [hX : IsEmpty P.1] :
    arMapUnit P = unitAr P := by
  refine Prod.ext (by simp [arMapUnit, unitAr])
    (Cat.ext (Functor.ext (fun z ↦ ?_) (fun _ _ m ↦ ?_)))
  · cases z with | inl x => exact (hX.false x).elim | inr _ => rfl
  · cases m with
    | inl x _ _ => exact (hX.false x).elim
    | inr _ _ _ => exact eq_conj_defeq _ _ rfl

/-- Exact sharp characterization of 2-cells $\mathrm{Ar}(N) \Rightarrow N_{\mathrm{Ar}}$:
one exists if and only if $\mathscr{X}$ is empty. -/
theorem arMapUnit_hom_unitAr_iff (P : Cat.{u, u} × Cat.{u, u}) :
    Nonempty (arMapUnit P ⟶ unitAr P) ↔ IsEmpty P.1 :=
  ⟨fun h ↦ by
      by_contra hne; rw [not_isEmpty_iff] at hne
      exact (arMapUnit_hom_unitAr_isEmpty P).false (Classical.choice h),
    fun _ ↦ ⟨eqToHom (arMapUnit_eq_unitAr_of_isEmpty P)⟩⟩

/-- Exact sharp characterization of 2-cells $N_{\mathrm{Ar}} \Rightarrow \mathrm{Ar}(N)$:
one exists if and only if $\mathscr{X}$ is empty. -/
theorem unitAr_hom_arMapUnit_iff (P : Cat.{u, u} × Cat.{u, u}) :
    Nonempty (unitAr P ⟶ arMapUnit P) ↔ IsEmpty P.1 :=
  ⟨fun h ↦ by
      by_contra hne; rw [not_isEmpty_iff] at hne
      exact (unitAr_hom_arMapUnit_isEmpty P).false (Classical.choice h),
    fun _ ↦ ⟨eqToHom (arMapUnit_eq_unitAr_of_isEmpty P).symm⟩⟩

private noncomputable def emptyArEquiv (P : Cat.{u, u} × Cat.{u, u}) [hX : IsEmpty P.1] :
    P.1 ⊕ (P.1 ⊕ P.2) ≌ P.1 ⊕ P.2 where
  functor := arMul₂ P.1 P.2
  inverse := unitAr₂ P
  unitIso := NatIso.ofComponents
    (fun z ↦ match z with | .inl x => hX.elim x | .inr w => Iso.refl (Sum.inr w))
    (fun {_ _} m ↦ by
      cases m with
      | inl x _ _ => exact (hX.false x).elim
      | inr _ _ f =>
        change (Sum.inr_ P.1 (P.1 ⊕ P.2)).map f ≫ 𝟙 _ = 𝟙 _ ≫ (Sum.inr_ P.1 (P.1 ⊕ P.2)).map f
        simp)
  counitIso := NatIso.ofComponents (fun w ↦ Iso.refl w)
    (fun {_ _} m ↦ by
      change m ≫ 𝟙 _ = 𝟙 _ ≫ m
      simp)
  functor_unitIso_comp z := by
    cases z with
    | inl x => exact (hX.false x).elim
    | inr w =>
      change (arMul₂ P.1 P.2).map (𝟙 (Sum.inr w)) ≫ 𝟙 w = 𝟙 w
      simp

/-- Exact sharp characterization of $\mathrm{Ar}(N) \dashv M$: it exists if and only if
$\mathscr{X}$ is empty. -/
theorem arMapUnit_leftAdj_iff (P : Cat.{u, u} × Cat.{u, u}) :
    Nonempty (arMapUnit₂ P ⊣ arMul₂ P.1 P.2) ↔ IsEmpty P.1 := by
  constructor
  · intro h; by_contra hne; rw [not_isEmpty_iff] at hne
    exact (arMapUnit_leftAdj_isEmpty P).false (Classical.choice h)
  · intro hX
    have heq : arMapUnit₂ P = unitAr₂ P :=
      congrArg (fun f : arObj P ⟶ arObj (arObj P) ↦ f.2.toFunctor)
        (arMapUnit_eq_unitAr_of_isEmpty P)
    rw [heq]; exact ⟨(emptyArEquiv P).symm.toAdjunction⟩

/-- Exact sharp characterization of $M \dashv N_{\mathrm{Ar}}$: it exists if and only if
$\mathscr{X}$ is empty. -/
theorem arMul_leftAdj_unitAr_iff (P : Cat.{u, u} × Cat.{u, u}) :
    Nonempty (arMul₂ P.1 P.2 ⊣ unitAr₂ P) ↔ IsEmpty P.1 := by
  constructor
  · intro h; by_contra hne; rw [not_isEmpty_iff] at hne
    exact (arMul_leftAdj_unitAr_isEmpty P).false (Classical.choice h)
  · intro _; exact ⟨(emptyArEquiv P).toAdjunction⟩

/-- Concrete counterexample at $(\mathbf{1}, \mathbf{1}) \in \mathscr{Cat} \times \mathscr{Cat}$:
neither a 2-cell $\mathrm{Ar}(N) \Rightarrow N_{\mathrm{Ar}}$ nor either adjunction
$\mathrm{Ar}(N) \dashv M$ or $M \dashv N_{\mathrm{Ar}}$ exists. -/
theorem frobenius2monad_counterexample :
    let P : Cat.{0, 0} × Cat.{0, 0} := (Cat.of (Discrete PUnit), Cat.of (Discrete PUnit))
    IsEmpty (arMapUnit P ⟶ unitAr P) ∧
      IsEmpty (arMapUnit₂ P ⊣ arMul₂ P.1 P.2) ∧
      IsEmpty (arMul₂ P.1 P.2 ⊣ unitAr₂ P) := by
  intro P
  have : Nonempty P.1 := ⟨⟨PUnit.unit⟩⟩
  exact ⟨arMapUnit_hom_unitAr_isEmpty P, arMapUnit_leftAdj_isEmpty P,
    arMul_leftAdj_unitAr_isEmpty P⟩

end Papers.arxiv_2505_00682
