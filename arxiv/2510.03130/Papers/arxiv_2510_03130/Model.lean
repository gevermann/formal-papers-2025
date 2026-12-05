module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Adams, Jean-Philippe Bernardy,
   Lorenzo Perticone, Jeremy Pope, "A Graded Modal Type Theory for Pulse Schedules",
   arXiv:2510.03130, https://arxiv.org/abs/2510.03130. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03130.CommutingSubstPair
public import Papers.arxiv_2510_03130.CommutingSubstBox
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Data.List.OfFn

/-!
# Categorical Models and Homomorphisms for PSTT (Definitions 6–7 and Proposition 8)

This module formalizes Definition 6 (models of PSTT and quantum-chip models, `main.tex:328-354`),
Definition 7 (strong and strict model homomorphisms and the category of models,
`main.tex:356-362`), type and context interpretations (`interpTy`, `interpCtx`, `main.tex:364-378`),
Proposition 8 (`interpCtxAppendIso`, `main.tex:429-431`), and graded context-shift isomorphisms
(`ctxShiftIso`).

In Definition 6 (`main.tex:328-354`), the informal text describes `⊙` as a symmetric monoidal
action and then lists bullet conditions asking only that each `d ⊙ -` be strong monoidal;
as witnessed by `soundness_fails_without_monoidal_actUnit` in `Semantics.lean`, Soundness
(Proposition 10) requires each `d ⊙ -` to be braided (`Functor.Braided`) and `λ`, `μ` to be
monoidal natural isomorphisms (`NatTrans.IsMonoidal`), which are included here in `Model`.

## Main definitions

- `Model`, `Model.IsStrict`, `ChipModel`: Definition 6 (`main.tex:328-354`).
- `ModelHom`, `StrictModelHom`, `Category (ChipModel chip)`: Definition 7 (`main.tex:356-362`).
- `interpTy`, `interpCtx`: type and context interpretations (`main.tex:364-378`).
- `interpCtxAppendIso`: Proposition 8 (`main.tex:429-431`).
- `ctxShiftIso`: canonical isomorphism `[[d + Γ]] ≅ d ⊙ [[Γ]]`.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u w₁ w₂ w₃ w₄ w₅ w₆

/-! ### Right-associated finite tensor products -/

/-- Right-associated tensor product of a list of objects, matching `tensorTyList`
(`[] ↦ 𝟙_ C`, `[X] ↦ X`, `X :: Y :: rest ↦ X ⊗ tensorObjList (Y :: rest)`). -/
@[expose] public def tensorObjList {C : Type*} [Category C] [MonoidalCategory C] : List C → C
  | [] => 𝟙_ C
  | [X] => X
  | X :: Y :: rest => X ⊗ tensorObjList (Y :: rest)

/-- Right-associated tensor product of a `Fin n`-indexed family of objects, matching
`tensorObjList (List.ofFn Xs)` propositionally and reducing definitionally on `0`, `1`, `n + 2`. -/
@[reducible, expose] public def tensorObjFn {C : Type*} [Category C] [MonoidalCategory C] :
    {n : ℕ} → (Fin n → C) → C
  | 0, _ => 𝟙_ C
  | 1, Xs => Xs 0
  | _ + 2, Xs => Xs 0 ⊗ tensorObjFn (fun i ↦ Xs i.succ)

lemma tensorObjFn_zero {C : Type*} [Category C] [MonoidalCategory C] (Xs : Fin 0 → C) :
    tensorObjFn Xs = 𝟙_ C := rfl

lemma tensorObjFn_one {C : Type*} [Category C] [MonoidalCategory C] (Xs : Fin 1 → C) :
    tensorObjFn Xs = Xs 0 := rfl

lemma tensorObjFn_succ₂ {C : Type*} [Category C] [MonoidalCategory C] {n : ℕ}
    (Xs : Fin (n + 2) → C) :
    tensorObjFn Xs = Xs 0 ⊗ tensorObjFn (fun i ↦ Xs i.succ) := rfl

lemma tensorObjFn_eq_tensorObjList {C : Type*} [Category C] [MonoidalCategory C] :
    ∀ {n : ℕ} (Xs : Fin n → C), tensorObjFn Xs = tensorObjList (List.ofFn Xs)
  | 0, _ => rfl
  | 1, Xs => by simp [tensorObjFn, tensorObjList]
  | _ + 2, Xs => by
    simp only [tensorObjFn, List.ofFn_succ, tensorObjList]
    rw [tensorObjFn_eq_tensorObjList (fun i ↦ Xs i.succ), List.ofFn_succ]

lemma tensorObjFn_obj_eq {C D : Type*} [Category C] [MonoidalCategory C]
    [Category D] [MonoidalCategory D] (F : C ⥤ D)
    (hunit : F.obj (𝟙_ C) = 𝟙_ D) (htens : ∀ X Y, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y) :
    ∀ {n : ℕ} (Xs : Fin n → C), F.obj (tensorObjFn Xs) = tensorObjFn (fun i ↦ F.obj (Xs i))
  | 0, _ => hunit
  | 1, _ => rfl
  | _ + 2, Xs => by
    simp only [tensorObjFn, htens]
    rw [tensorObjFn_obj_eq F hunit htens (fun i ↦ Xs i.succ)]

/-- Tensor product of a family of morphisms `fs : ∀ i : Fin n, Xs i ⟶ Ys i`. -/
def tensorHomFn {C : Type*} [Category C] [MonoidalCategory C] :
    {n : ℕ} → {Xs Ys : Fin n → C} → ((i : Fin n) → Xs i ⟶ Ys i) →
      (tensorObjFn Xs ⟶ tensorObjFn Ys)
  | 0, _, _, _ => 𝟙 (𝟙_ C)
  | 1, _, _, fs => fs 0
  | _ + 2, _, _, fs => fs 0 ⊗ₘ tensorHomFn (fun i ↦ fs i.succ)

lemma tensorHomFn_zero {C : Type*} [Category C] [MonoidalCategory C]
    {Xs Ys : Fin 0 → C} (fs : ∀ i, Xs i ⟶ Ys i) :
    tensorHomFn fs = 𝟙 (𝟙_ C) := by rfl

lemma tensorHomFn_one {C : Type*} [Category C] [MonoidalCategory C]
    {Xs Ys : Fin 1 → C} (fs : ∀ i, Xs i ⟶ Ys i) :
    tensorHomFn fs = fs 0 := by rfl

lemma tensorHomFn_succ₂ {C : Type*} [Category C] [MonoidalCategory C]
    {n : ℕ} {Xs Ys : Fin (n + 2) → C} (fs : ∀ i, Xs i ⟶ Ys i) :
    tensorHomFn fs = fs 0 ⊗ₘ tensorHomFn (fun i ↦ fs i.succ) := by rfl

lemma tensorHomFn_id {C : Type*} [Category C] [MonoidalCategory C] :
    ∀ {n : ℕ} (Xs : Fin n → C),
      tensorHomFn (fun i ↦ 𝟙 (Xs i)) = 𝟙 (tensorObjFn Xs)
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, Xs => by
    simp only [tensorHomFn, tensorObjFn]
    rw [tensorHomFn_id (fun i ↦ Xs i.succ), id_tensorHom_id]

lemma tensorHomFn_comp {C : Type*} [Category C] [MonoidalCategory C] :
    ∀ {n : ℕ} {Xs Ys Zs : Fin n → C} (fs : ∀ i, Xs i ⟶ Ys i) (gs : ∀ i, Ys i ⟶ Zs i),
      tensorHomFn (fun i ↦ fs i ≫ gs i) = tensorHomFn fs ≫ tensorHomFn gs
  | 0, _, _, _, _, _ => (Category.comp_id (𝟙 (𝟙_ C))).symm
  | 1, _, _, _, _, _ => rfl
  | _ + 2, _, _, _, fs, gs => by
    dsimp only [tensorHomFn, tensorObjFn]
    rw [tensorHomFn_comp (fun i ↦ fs i.succ) (fun i ↦ gs i.succ)]
    exact (tensorHom_comp_tensorHom (fs 0) (tensorHomFn fun i ↦ fs i.succ)
      (gs 0) (tensorHomFn fun i ↦ gs i.succ)).symm

/-- Strong monoidal comparison isomorphism for `tensorObjFn`. -/
def tensorObjFnIso {C D : Type*} [Category C] [MonoidalCategory C]
    [Category D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] :
    {n : ℕ} → {Xs : Fin n → C} → {Ys : Fin n → D} → ((i : Fin n) → F.obj (Xs i) ≅ Ys i) →
      (F.obj (tensorObjFn Xs) ≅ tensorObjFn Ys)
  | 0, _, _, _ => (Functor.Monoidal.εIso F).symm
  | 1, _, _, φ => φ 0
  | _ + 2, Xs, _, φ =>
    (Functor.Monoidal.μIso F (Xs 0) (tensorObjFn (fun i ↦ Xs i.succ))).symm ≪≫
      (φ 0 ⊗ᵢ tensorObjFnIso F (fun i ↦ φ i.succ))

lemma tensorObjFnIso_zero_inv {C D : Type*} [Category C] [MonoidalCategory C]
    [Category D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    {Xs : Fin 0 → C} {Ys : Fin 0 → D} (φ : ∀ i, F.obj (Xs i) ≅ Ys i) :
    (tensorObjFnIso F φ).inv = Functor.LaxMonoidal.ε F := by rfl

lemma tensorObjFnIso_one_inv {C D : Type*} [Category C] [MonoidalCategory C]
    [Category D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    {Xs : Fin 1 → C} {Ys : Fin 1 → D} (φ : ∀ i, F.obj (Xs i) ≅ Ys i) :
    (tensorObjFnIso F φ).inv = (φ 0).inv := by rfl

lemma tensorObjFnIso_succ₂_inv {C D : Type*} [Category C] [MonoidalCategory C]
    [Category D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    {n : ℕ} {Xs : Fin (n + 2) → C} {Ys : Fin (n + 2) → D} (φ : ∀ i, F.obj (Xs i) ≅ Ys i) :
    (tensorObjFnIso F φ).inv =
      ((φ 0).inv ⊗ₘ (tensorObjFnIso F (fun i ↦ φ i.succ)).inv) ≫
        Functor.LaxMonoidal.μ F (Xs 0) (tensorObjFn (fun i ↦ Xs i.succ)) := by rfl

lemma oplax_δ_natural {C D : Type*} [Category C] [MonoidalCategory C]
    [Category D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    F.map (f ⊗ₘ g) ≫ Functor.OplaxMonoidal.δ F Y₁ Y₂ =
      Functor.OplaxMonoidal.δ F X₁ X₂ ≫ (F.map f ⊗ₘ F.map g) := by
  calc F.map (f ⊗ₘ g) ≫ Functor.OplaxMonoidal.δ F Y₁ Y₂
      = (Functor.OplaxMonoidal.δ F X₁ X₂ ≫ Functor.LaxMonoidal.μ F X₁ X₂) ≫
          F.map (f ⊗ₘ g) ≫ Functor.OplaxMonoidal.δ F Y₁ Y₂ := by
        rw [Functor.Monoidal.δ_μ, Category.id_comp]
    _ = Functor.OplaxMonoidal.δ F X₁ X₂ ≫
          (Functor.LaxMonoidal.μ F X₁ X₂ ≫ F.map (f ⊗ₘ g)) ≫ Functor.OplaxMonoidal.δ F Y₁ Y₂ := by
        simp only [Category.assoc]
    _ = Functor.OplaxMonoidal.δ F X₁ X₂ ≫ (F.map f ⊗ₘ F.map g) ≫
          (Functor.LaxMonoidal.μ F Y₁ Y₂ ≫ Functor.OplaxMonoidal.δ F Y₁ Y₂) := by
        rw [← Functor.LaxMonoidal.μ_natural]; simp only [Category.assoc]
    _ = Functor.OplaxMonoidal.δ F X₁ X₂ ≫ (F.map f ⊗ₘ F.map g) := by
        rw [Functor.Monoidal.μ_δ, Category.comp_id]

lemma tensorObjFnIso_natural {C D : Type*} [Category C] [MonoidalCategory C]
    [Category D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] :
    ∀ {n : ℕ} {Xs Xs' : Fin n → C} {Ys Ys' : Fin n → D}
      (fs : ∀ i, Xs i ⟶ Xs' i) (gs : ∀ i, Ys i ⟶ Ys' i)
      (φ : ∀ i, F.obj (Xs i) ≅ Ys i) (ψ : ∀ i, F.obj (Xs' i) ≅ Ys' i),
      (∀ i, F.map (fs i) ≫ (ψ i).hom = (φ i).hom ≫ gs i) →
      F.map (tensorHomFn fs) ≫ (tensorObjFnIso F ψ).hom =
        (tensorObjFnIso F φ).hom ≫ tensorHomFn gs
  | 0, _, _, _, _, _, _, _, _, _ => by
    change F.map (𝟙 (𝟙_ C)) ≫ Functor.OplaxMonoidal.η F = Functor.OplaxMonoidal.η F ≫ 𝟙 (𝟙_ D)
    rw [F.map_id, Category.id_comp, Category.comp_id]
  | 1, _, _, _, _, _, _, _, _, h => h 0
  | _ + 2, _, _, _, _, fs, gs, φ, ψ, h => by
    have ih := tensorObjFnIso_natural F (fun i ↦ fs i.succ) (fun i ↦ gs i.succ)
      (fun i ↦ φ i.succ) (fun i ↦ ψ i.succ) (fun i ↦ h i.succ)
    change F.map (fs 0 ⊗ₘ tensorHomFn fun i ↦ fs i.succ) ≫
        (Functor.OplaxMonoidal.δ F _ _ ≫ ((ψ 0).hom ⊗ₘ (tensorObjFnIso F fun i ↦ ψ i.succ).hom)) =
      (Functor.OplaxMonoidal.δ F _ _ ≫ ((φ 0).hom ⊗ₘ (tensorObjFnIso F fun i ↦ φ i.succ).hom)) ≫
        (gs 0 ⊗ₘ tensorHomFn fun i ↦ gs i.succ)
    rw [← Category.assoc, oplax_δ_natural, Category.assoc, tensorHom_comp_tensorHom, h 0, ih,
      ← tensorHom_comp_tensorHom, ← Category.assoc]

lemma eqToHom_tensorHom_eqToHom {C : Type*} [Category C] [MonoidalCategory C]
    {X₁ Y₁ X₂ Y₂ : C} (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂) :
    eqToHom h₁ ⊗ₘ eqToHom h₂ = eqToHom (congrArg₂ (· ⊗ ·) h₁ h₂) := by
  subst h₁; subst h₂; simp

lemma eqToHom_whiskerRight {C : Type*} [Category C] [MonoidalCategory C]
    {X Y : C} (h : X = Y) (Z : C) :
    eqToHom h ▷ Z = eqToHom (congrArg (· ⊗ Z) h) := by
  subst h; simp

lemma whiskerLeft_eqToHom {C : Type*} [Category C] [MonoidalCategory C]
    (X : C) {Y Z : C} (h : Y = Z) :
    X ◁ eqToHom h = eqToHom (congrArg (X ⊗ ·) h) := by
  subst h; simp

/-! ### Definition 6: Models of PSTT and quantum-chip models (`main.tex:328-354`) -/

/-- Definition 6 (`main.tex:328-346`): a model of PSTT consists of a symmetric monoidal category
`Obj` equipped with a symmetric monoidal `ℤ`-action `act : ℤ → (Obj ⥤ Obj)` with braided strong
monoidal endofunctors and coherent monoidal natural isomorphisms `actUnit : 𝟭 ≅ act 0` and
`actMul c d : act d ⋙ act c ≅ act (c + d)`. -/
structure Model : Type (max (w₁ + 1) (w₂ + 1)) where
  /-- Carrier type of objects. -/
  Obj : Type w₁
  /-- Category structure on `Obj`. -/
  [instCat : Category.{w₂} Obj]
  /-- Monoidal structure on `Obj`. -/
  [instMon : MonoidalCategory Obj]
  /-- Symmetric braiding on `Obj`. -/
  [instSym : SymmetricCategory Obj]
  /-- Graded endofunctor `d ⊙ -` for each `d : ℤ`. -/
  act : ℤ → (Obj ⥤ Obj)
  /-- Each `d ⊙ -` is a braided strong monoidal functor. -/
  [instBraided : ∀ d : ℤ, (act d).Braided]
  /-- Unitor natural isomorphism `λ_A : A ≅ 0 ⊙ A`. -/
  actUnit : 𝟭 Obj ≅ act 0
  /-- `λ` is a monoidal natural isomorphism. -/
  [instUnitMon : NatTrans.IsMonoidal actUnit.hom]
  /-- Multiplicator natural isomorphism `μ_{c,d,A} : c ⊙ (d ⊙ A) ≅ (c + d) ⊙ A`. -/
  actMul : ∀ c d : ℤ, act d ⋙ act c ≅ act (c + d)
  /-- Each `μ_{c,d}` is a monoidal natural isomorphism. -/
  [instMulMon : ∀ c d : ℤ, NatTrans.IsMonoidal (actMul c d).hom]
  /-- Left unitor law `μ_{0,d,A} = λ_{d ⊙ A}⁻¹` (`main.tex:337`). -/
  actMul_zero_left : ∀ (d : ℤ) (A : Obj),
    (actMul 0 d).hom.app A =
      actUnit.inv.app ((act d).obj A) ≫ eqToHom (by simp [zero_add])
  /-- Right unitor law `μ_{c,0,A} = c ⊙ λ_A⁻¹` (`main.tex:337`). -/
  actMul_zero_right : ∀ (c : ℤ) (A : Obj),
    (actMul c 0).hom.app A =
      (act c).map (actUnit.inv.app A) ≫ eqToHom (by simp [add_zero])
  /-- Associativity diagram for `μ` (`main.tex:341-344`). -/
  actMul_assoc : ∀ (m n p : ℤ) (A : Obj),
    (act m).map ((actMul n p).hom.app A) ≫ (actMul m (n + p)).hom.app A ≫
        eqToHom (by rw [add_assoc]) =
      (actMul m n).hom.app ((act p).obj A) ≫ (actMul (m + n) p).hom.app A

/-- Category instance on the object type of a model. -/
instance instModelCat (M : Model.{w₁, w₂}) : Category.{w₂} M.Obj := M.instCat

/-- Monoidal category instance on the object type of a model. -/
instance instModelMon (M : Model.{w₁, w₂}) : MonoidalCategory M.Obj := M.instMon

/-- Symmetric monoidal category instance on the object type of a model. -/
instance instModelSym (M : Model.{w₁, w₂}) : SymmetricCategory M.Obj := M.instSym

/-- Braided monoidal functor instance on each time-shift action `M.act d`. -/
instance instModelBraided (M : Model.{w₁, w₂}) (d : ℤ) : (M.act d).Braided :=
  M.instBraided d

/-- Monoidal naturality instance for the action unitor `M.actUnit`. -/
instance instModelUnitMon (M : Model.{w₁, w₂}) : NatTrans.IsMonoidal M.actUnit.hom :=
  M.instUnitMon

/-- Monoidal naturality instance for the action multiplicator `M.actMul c d`. -/
instance instModelMulMon (M : Model.{w₁, w₂}) (c d : ℤ) :
    NatTrans.IsMonoidal (M.actMul c d).hom := M.instMulMon c d

/-- Strictness of a model (`main.tex:346`): each `λ_A` and `μ_{c,d,A}` is an identity. -/
structure Model.IsStrict (M : Model.{w₁, w₂}) : Prop where
  /-- `0 ⊙ -` is the identity functor. -/
  act_zero : M.act 0 = 𝟭 M.Obj
  /-- `(c + d) ⊙ -` is strictly `d ⊙ -` followed by `c ⊙ -`. -/
  act_add : ∀ c d : ℤ, M.act d ⋙ M.act c = M.act (c + d)
  /-- Each unitor component `λ_A` is an identity. -/
  actUnit_eq : ∀ A : M.Obj, M.actUnit.hom.app A = eqToHom (by rw [act_zero])
  /-- Each multiplicator component `μ_{c,d,A}` is an identity. -/
  actMul_eq : ∀ (c d : ℤ) (A : M.Obj),
    (M.actMul c d).hom.app A = eqToHom (by rw [act_add])

/-- Definition 6 (`main.tex:348-354`): a model of a quantum chip `chip` extends a `Model` with
an object `[[q]]` for every qubit `q` and a morphism
`[[G]] : -d ⊙ ([[q₁]] ⊗ ⋯ ⊗ [[qₙ]]) ⟶ [[q₁]] ⊗ ⋯ ⊗ [[qₙ]]` for every gate `G`. -/
structure ChipModel (chip : QuantumChip.{u}) extends Model.{w₁, w₂} where
  /-- Interpretation of each qubit `q : chip.Q`. -/
  interpQubit : chip.Q → Obj
  /-- Interpretation of each native gate `g : chip.G`. -/
  interpGate : ∀ g : chip.G,
    (act (-(chip.duration g : ℤ))).obj
      (tensorObjFn fun i : Fin (chip.arity g) ↦ interpQubit (chip.qubits g i)) ⟶
    tensorObjFn fun i : Fin (chip.arity g) ↦ interpQubit (chip.qubits g i)

namespace Model

variable (M : Model.{w₁, w₂})

/-- Transported multiplicator isomorphism `c ⊙ (d ⊙ -) ≅ k ⊙ -` along `h : c + d = k`. -/
def actMulEq {c d k : ℤ} (h : c + d = k) : M.act d ⋙ M.act c ≅ M.act k :=
  M.actMul c d ≪≫ eqToIso (congrArg M.act h)

lemma actMulEq_rfl (c d : ℤ) :
    M.actMulEq (rfl : c + d = c + d) = M.actMul c d := by
  simp [actMulEq]

lemma actMulEq_hom_app {c d k : ℤ} (h : c + d = k) (A : M.Obj) :
    (M.actMulEq h).hom.app A =
      (M.actMul c d).hom.app A ≫ eqToHom (congrArg (fun n ↦ (M.act n).obj A) h) := by
  subst h; simp [actMulEq]

lemma actMulEq_inv_app {c d k : ℤ} (h : c + d = k) (A : M.Obj) :
    (M.actMulEq h).inv.app A =
      eqToHom (congrArg (fun n ↦ (M.act n).obj A) h.symm) ≫ (M.actMul c d).inv.app A := by
  subst h; simp [actMulEq]

lemma actMulEq_zero_left (d : ℤ) (A : M.Obj) :
    (M.actMulEq (zero_add d)).hom.app A = M.actUnit.inv.app ((M.act d).obj A) := by
  simp [actMulEq, M.actMul_zero_left]

lemma actMulEq_zero_right (c : ℤ) (A : M.Obj) :
    (M.actMulEq (add_zero c)).hom.app A = (M.act c).map (M.actUnit.inv.app A) := by
  simp [actMulEq, M.actMul_zero_right]

lemma actMulEq_inv_zero_left (d : ℤ) (A : M.Obj) :
    (M.actMulEq (zero_add d)).inv.app A = M.actUnit.hom.app ((M.act d).obj A) := by
  have h1 : (M.actMulEq (zero_add d)).inv.app A ≫
      M.actUnit.inv.app ((M.act d).obj A) = 𝟙 ((M.act d).obj A) := by
    simpa [actMulEq_zero_left] using (M.actMulEq (zero_add d)).inv_hom_id_app A
  calc (M.actMulEq (zero_add d)).inv.app A
      = (M.actMulEq (zero_add d)).inv.app A ≫
          (M.actUnit.inv.app ((M.act d).obj A) ≫ M.actUnit.hom.app ((M.act d).obj A)) := by
        rw [Iso.inv_hom_id_app]; symm; exact Category.comp_id _
    _ = ((M.actMulEq (zero_add d)).inv.app A ≫ M.actUnit.inv.app ((M.act d).obj A)) ≫
          M.actUnit.hom.app ((M.act d).obj A) := by rw [Category.assoc]
    _ = M.actUnit.hom.app ((M.act d).obj A) := by rw [h1, Category.id_comp]

lemma actMulEq_inv_zero_right (c : ℤ) (A : M.Obj) :
    (M.actMulEq (add_zero c)).inv.app A = (M.act c).map (M.actUnit.hom.app A) := by
  have h1 : (M.actMulEq (add_zero c)).inv.app A ≫
      (M.act c).map (M.actUnit.inv.app A) = 𝟙 ((M.act c).obj A) := by
    simpa [actMulEq_zero_right] using (M.actMulEq (add_zero c)).inv_hom_id_app A
  calc (M.actMulEq (add_zero c)).inv.app A
      = (M.actMulEq (add_zero c)).inv.app A ≫
          ((M.act c).map (M.actUnit.inv.app A) ≫ (M.act c).map (M.actUnit.hom.app A)) := by
        rw [← (M.act c).map_comp, Iso.inv_hom_id_app, (M.act c).map_id]
        symm; exact Category.comp_id _
    _ = ((M.actMulEq (add_zero c)).inv.app A ≫ (M.act c).map (M.actUnit.inv.app A)) ≫
          (M.act c).map (M.actUnit.hom.app A) := by rw [Category.assoc]
    _ = (M.act c).map (M.actUnit.hom.app A) := by rw [h1, Category.id_comp]

lemma actMulEq_assoc {m n p mn np mnp : ℤ} (hmn : m + n = mn) (hnp : n + p = np)
    (hmnp₁ : m + np = mnp) (hmnp₂ : mn + p = mnp) (A : M.Obj) :
    (M.act m).map ((M.actMulEq hnp).hom.app A) ≫ (M.actMulEq hmnp₁).hom.app A =
      (M.actMulEq hmn).hom.app ((M.act p).obj A) ≫ (M.actMulEq hmnp₂).hom.app A := by
  subst hmn; subst hnp; subst hmnp₂
  simpa [actMulEq, Category.assoc] using M.actMul_assoc m n p A

lemma actMulEq_inv_assoc {m n p mn np mnp : ℤ} (hmn : m + n = mn) (hnp : n + p = np)
    (hmnp₁ : m + np = mnp) (hmnp₂ : mn + p = mnp) (A : M.Obj) :
    (M.actMulEq hmnp₁).inv.app A ≫ (M.act m).map ((M.actMulEq hnp).inv.app A) =
      (M.actMulEq hmnp₂).inv.app A ≫ (M.actMulEq hmn).inv.app ((M.act p).obj A) := by
  have hhom := M.actMulEq_assoc hmn hnp hmnp₁ hmnp₂ A
  have hL : (M.act m).map ((M.actMulEq hnp).hom.app A) ≫ (M.actMulEq hmnp₁).hom.app A ≫
      (M.actMulEq hmnp₁).inv.app A ≫ (M.act m).map ((M.actMulEq hnp).inv.app A) = 𝟙 _ := by
    rw [← Category.assoc ((M.actMulEq hmnp₁).hom.app A), Iso.hom_inv_id_app, Category.id_comp,
      ← (M.act m).map_comp, Iso.hom_inv_id_app, (M.act m).map_id]
  have hR : (M.actMulEq hmnp₂).inv.app A ≫ (M.actMulEq hmn).inv.app ((M.act p).obj A) ≫
      (M.actMulEq hmn).hom.app ((M.act p).obj A) ≫ (M.actMulEq hmnp₂).hom.app A = 𝟙 _ := by
    rw [← Category.assoc ((M.actMulEq hmn).inv.app _), Iso.inv_hom_id_app, Category.id_comp,
      Iso.inv_hom_id_app]
  calc (M.actMulEq hmnp₁).inv.app A ≫ (M.act m).map ((M.actMulEq hnp).inv.app A)
      = ((M.actMulEq hmnp₂).inv.app A ≫ (M.actMulEq hmn).inv.app ((M.act p).obj A) ≫
          (M.actMulEq hmn).hom.app ((M.act p).obj A) ≫ (M.actMulEq hmnp₂).hom.app A) ≫
          (M.actMulEq hmnp₁).inv.app A ≫ (M.act m).map ((M.actMulEq hnp).inv.app A) := by
        rw [hR, Category.id_comp]
    _ = (M.actMulEq hmnp₂).inv.app A ≫ (M.actMulEq hmn).inv.app ((M.act p).obj A) ≫
          ((M.actMulEq hmn).hom.app ((M.act p).obj A) ≫ (M.actMulEq hmnp₂).hom.app A) ≫
          (M.actMulEq hmnp₁).inv.app A ≫ (M.act m).map ((M.actMulEq hnp).inv.app A) := by
        simp only [Category.assoc]
    _ = (M.actMulEq hmnp₂).inv.app A ≫ (M.actMulEq hmn).inv.app ((M.act p).obj A) ≫
          ((M.act m).map ((M.actMulEq hnp).hom.app A) ≫ (M.actMulEq hmnp₁).hom.app A ≫
            (M.actMulEq hmnp₁).inv.app A ≫ (M.act m).map ((M.actMulEq hnp).inv.app A)) := by
        rw [← hhom]; simp only [Category.assoc]
    _ = (M.actMulEq hmnp₂).inv.app A ≫ (M.actMulEq hmn).inv.app ((M.act p).obj A) := by
        rw [hL]; exact congrArg _ (Category.comp_id _)

lemma actUnit_hom_unit : M.actUnit.hom.app (𝟙_ M.Obj) = Functor.LaxMonoidal.ε (M.act 0) := by
  have h := NatTrans.IsMonoidal.unit (τ := M.actUnit.hom)
  simpa [Functor.LaxMonoidal.id_ε] using h

lemma actUnit_inv_unit : M.actUnit.inv.app (𝟙_ M.Obj) = Functor.OplaxMonoidal.η (M.act 0) := by
  calc M.actUnit.inv.app (𝟙_ M.Obj)
      = M.actUnit.inv.app (𝟙_ M.Obj) ≫
          (Functor.LaxMonoidal.ε (M.act 0) ≫ Functor.OplaxMonoidal.η (M.act 0)) := by
        rw [Functor.Monoidal.ε_η]; symm; exact Category.comp_id _
    _ = (M.actUnit.inv.app (𝟙_ M.Obj) ≫ M.actUnit.hom.app (𝟙_ M.Obj)) ≫
          Functor.OplaxMonoidal.η (M.act 0) := by
        rw [← M.actUnit_hom_unit, Category.assoc]
    _ = Functor.OplaxMonoidal.η (M.act 0) := by rw [Iso.inv_hom_id_app, Category.id_comp]

lemma actUnit_hom_tensor (X Y : M.Obj) :
    M.actUnit.hom.app (X ⊗ Y) =
      (M.actUnit.hom.app X ⊗ₘ M.actUnit.hom.app Y) ≫ Functor.LaxMonoidal.μ (M.act 0) X Y := by
  have h := NatTrans.IsMonoidal.tensor (τ := M.actUnit.hom) X Y
  simpa [Functor.LaxMonoidal.id_μ] using h

lemma actUnit_inv_tensor (X Y : M.Obj) :
    Functor.OplaxMonoidal.δ (M.act 0) X Y ≫ (M.actUnit.inv.app X ⊗ₘ M.actUnit.inv.app Y) =
      M.actUnit.inv.app (X ⊗ Y) := by
  calc Functor.OplaxMonoidal.δ (M.act 0) X Y ≫ (M.actUnit.inv.app X ⊗ₘ M.actUnit.inv.app Y)
      = (M.actUnit.inv.app (X ⊗ Y) ≫ M.actUnit.hom.app (X ⊗ Y)) ≫
          Functor.OplaxMonoidal.δ (M.act 0) X Y ≫ (M.actUnit.inv.app X ⊗ₘ M.actUnit.inv.app Y) := by
        rw [Iso.inv_hom_id_app, Category.id_comp]
    _ = M.actUnit.inv.app (X ⊗ Y) ≫ (M.actUnit.hom.app X ⊗ₘ M.actUnit.hom.app Y) ≫
          (Functor.LaxMonoidal.μ (M.act 0) X Y ≫ Functor.OplaxMonoidal.δ (M.act 0) X Y) ≫
          (M.actUnit.inv.app X ⊗ₘ M.actUnit.inv.app Y) := by
        rw [M.actUnit_hom_tensor X Y]; simp only [Category.assoc]
    _ = M.actUnit.inv.app (X ⊗ Y) := by
        rw [Functor.Monoidal.μ_δ, Category.id_comp, tensorHom_comp_tensorHom,
          Iso.hom_inv_id_app, Iso.hom_inv_id_app]
        simp only [Functor.id_obj, id_tensorHom_id, Category.comp_id]

lemma actMul_hom_unit (c d : ℤ) :
    Functor.LaxMonoidal.ε (M.act c) ≫ (M.act c).map (Functor.LaxMonoidal.ε (M.act d)) ≫
      (M.actMul c d).hom.app (𝟙_ M.Obj) = Functor.LaxMonoidal.ε (M.act (c + d)) := by
  have h := NatTrans.IsMonoidal.unit (τ := (M.actMul c d).hom)
  simpa [Functor.LaxMonoidal.comp_ε, Category.assoc] using h

lemma actMul_inv_unit (c d : ℤ) :
    (M.actMul c d).inv.app (𝟙_ M.Obj) ≫ (M.act c).map (Functor.OplaxMonoidal.η (M.act d)) ≫
      Functor.OplaxMonoidal.η (M.act c) = Functor.OplaxMonoidal.η (M.act (c + d)) := by
  have hR : Functor.LaxMonoidal.ε (M.act c) ≫ (M.act c).map (Functor.LaxMonoidal.ε (M.act d)) ≫
      (M.actMul c d).hom.app (𝟙_ M.Obj) ≫ (M.actMul c d).inv.app (𝟙_ M.Obj) ≫
      (M.act c).map (Functor.OplaxMonoidal.η (M.act d)) ≫ Functor.OplaxMonoidal.η (M.act c) =
      𝟙 (𝟙_ M.Obj) := by
    rw [← Category.assoc ((M.actMul c d).hom.app _), Iso.hom_inv_id_app, Category.id_comp,
      ← Category.assoc ((M.act c).map _), ← (M.act c).map_comp, Functor.Monoidal.ε_η,
      (M.act c).map_id, Category.id_comp, Functor.Monoidal.ε_η]
  calc (M.actMul c d).inv.app (𝟙_ M.Obj) ≫ (M.act c).map (Functor.OplaxMonoidal.η (M.act d)) ≫
        Functor.OplaxMonoidal.η (M.act c)
      = (Functor.OplaxMonoidal.η (M.act (c + d)) ≫ Functor.LaxMonoidal.ε (M.act (c + d))) ≫
          (M.actMul c d).inv.app (𝟙_ M.Obj) ≫ (M.act c).map (Functor.OplaxMonoidal.η (M.act d)) ≫
          Functor.OplaxMonoidal.η (M.act c) := by
        rw [Functor.Monoidal.η_ε, Category.id_comp]
    _ = Functor.OplaxMonoidal.η (M.act (c + d)) ≫
          (Functor.LaxMonoidal.ε (M.act c) ≫ (M.act c).map (Functor.LaxMonoidal.ε (M.act d)) ≫
            (M.actMul c d).hom.app (𝟙_ M.Obj) ≫ (M.actMul c d).inv.app (𝟙_ M.Obj) ≫
            (M.act c).map (Functor.OplaxMonoidal.η (M.act d)) ≫
            Functor.OplaxMonoidal.η (M.act c)) := by
        rw [← M.actMul_hom_unit c d]; simp only [Category.assoc]
    _ = Functor.OplaxMonoidal.η (M.act (c + d)) := by rw [hR, Category.comp_id]

lemma actMul_hom_tensor (c d : ℤ) (X Y : M.Obj) :
    Functor.LaxMonoidal.μ (M.act c) ((M.act d).obj X) ((M.act d).obj Y) ≫
      (M.act c).map (Functor.LaxMonoidal.μ (M.act d) X Y) ≫ (M.actMul c d).hom.app (X ⊗ Y) =
    ((M.actMul c d).hom.app X ⊗ₘ (M.actMul c d).hom.app Y) ≫
      Functor.LaxMonoidal.μ (M.act (c + d)) X Y := by
  have h := NatTrans.IsMonoidal.tensor (τ := (M.actMul c d).hom) X Y
  simpa [Functor.LaxMonoidal.comp_μ, Category.assoc] using h

lemma actMul_inv_tensor (c d : ℤ) (X Y : M.Obj) :
    (M.actMul c d).inv.app (X ⊗ Y) ≫
      (M.act c).map (Functor.OplaxMonoidal.δ (M.act d) X Y) ≫
      Functor.OplaxMonoidal.δ (M.act c) ((M.act d).obj X) ((M.act d).obj Y) =
    Functor.OplaxMonoidal.δ (M.act (c + d)) X Y ≫
      ((M.actMul c d).inv.app X ⊗ₘ (M.actMul c d).inv.app Y) := by
  have hL : Functor.OplaxMonoidal.δ (M.act (c + d)) X Y ≫
      ((M.actMul c d).inv.app X ⊗ₘ (M.actMul c d).inv.app Y) ≫
      ((M.actMul c d).hom.app X ⊗ₘ (M.actMul c d).hom.app Y) ≫
      Functor.LaxMonoidal.μ (M.act (c + d)) X Y = 𝟙 _ := by
    rw [← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom, Iso.inv_hom_id_app,
      Iso.inv_hom_id_app, id_tensorHom_id, Category.id_comp, Functor.Monoidal.δ_μ]
  have hR : Functor.LaxMonoidal.μ (M.act c) ((M.act d).obj X) ((M.act d).obj Y) ≫
      (M.act c).map (Functor.LaxMonoidal.μ (M.act d) X Y) ≫
      (M.actMul c d).hom.app (X ⊗ Y) ≫ (M.actMul c d).inv.app (X ⊗ Y) ≫
      (M.act c).map (Functor.OplaxMonoidal.δ (M.act d) X Y) ≫
      Functor.OplaxMonoidal.δ (M.act c) ((M.act d).obj X) ((M.act d).obj Y) = 𝟙 _ := by
    rw [← Category.assoc ((M.actMul c d).hom.app _), Iso.hom_inv_id_app, Category.id_comp,
      ← Category.assoc ((M.act c).map _), ← (M.act c).map_comp, Functor.Monoidal.μ_δ,
      (M.act c).map_id, Category.id_comp, Functor.Monoidal.μ_δ]
  calc (M.actMul c d).inv.app (X ⊗ Y) ≫ (M.act c).map (Functor.OplaxMonoidal.δ (M.act d) X Y) ≫
        Functor.OplaxMonoidal.δ (M.act c) ((M.act d).obj X) ((M.act d).obj Y)
      = (Functor.OplaxMonoidal.δ (M.act (c + d)) X Y ≫
          ((M.actMul c d).inv.app X ⊗ₘ (M.actMul c d).inv.app Y) ≫
          ((M.actMul c d).hom.app X ⊗ₘ (M.actMul c d).hom.app Y) ≫
          Functor.LaxMonoidal.μ (M.act (c + d)) X Y) ≫
          (M.actMul c d).inv.app (X ⊗ Y) ≫
          (M.act c).map (Functor.OplaxMonoidal.δ (M.act d) X Y) ≫
          Functor.OplaxMonoidal.δ (M.act c) ((M.act d).obj X) ((M.act d).obj Y) := by
        rw [hL, Category.id_comp]
    _ = Functor.OplaxMonoidal.δ (M.act (c + d)) X Y ≫
          ((M.actMul c d).inv.app X ⊗ₘ (M.actMul c d).inv.app Y) ≫
          (((M.actMul c d).hom.app X ⊗ₘ (M.actMul c d).hom.app Y) ≫
            Functor.LaxMonoidal.μ (M.act (c + d)) X Y) ≫
          (M.actMul c d).inv.app (X ⊗ Y) ≫
          (M.act c).map (Functor.OplaxMonoidal.δ (M.act d) X Y) ≫
          Functor.OplaxMonoidal.δ (M.act c) ((M.act d).obj X) ((M.act d).obj Y) := by
        simp only [Category.assoc]
    _ = Functor.OplaxMonoidal.δ (M.act (c + d)) X Y ≫
          ((M.actMul c d).inv.app X ⊗ₘ (M.actMul c d).inv.app Y) ≫
          (Functor.LaxMonoidal.μ (M.act c) ((M.act d).obj X) ((M.act d).obj Y) ≫
            (M.act c).map (Functor.LaxMonoidal.μ (M.act d) X Y) ≫
            (M.actMul c d).hom.app (X ⊗ Y) ≫ (M.actMul c d).inv.app (X ⊗ Y) ≫
            (M.act c).map (Functor.OplaxMonoidal.δ (M.act d) X Y) ≫
            Functor.OplaxMonoidal.δ (M.act c) ((M.act d).obj X) ((M.act d).obj Y)) := by
        rw [← M.actMul_hom_tensor c d X Y]; simp only [Category.assoc]
    _ = Functor.OplaxMonoidal.δ (M.act (c + d)) X Y ≫
          ((M.actMul c d).inv.app X ⊗ₘ (M.actMul c d).inv.app Y) := by
        rw [hR]; exact congrArg _ (Category.comp_id _)

lemma actMulEq_hom_unit {c d k : ℤ} (h : c + d = k) :
    Functor.LaxMonoidal.ε (M.act c) ≫ (M.act c).map (Functor.LaxMonoidal.ε (M.act d)) ≫
      (M.actMulEq h).hom.app (𝟙_ M.Obj) = Functor.LaxMonoidal.ε (M.act k) := by
  subst h; simpa [actMulEq] using M.actMul_hom_unit c d

lemma actMulEq_inv_unit {c d k : ℤ} (h : c + d = k) :
    (M.actMulEq h).inv.app (𝟙_ M.Obj) ≫ (M.act c).map (Functor.OplaxMonoidal.η (M.act d)) ≫
      Functor.OplaxMonoidal.η (M.act c) = Functor.OplaxMonoidal.η (M.act k) := by
  subst h; simpa [actMulEq] using M.actMul_inv_unit c d

lemma actMulEq_hom_tensor {c d k : ℤ} (h : c + d = k) (X Y : M.Obj) :
    Functor.LaxMonoidal.μ (M.act c) ((M.act d).obj X) ((M.act d).obj Y) ≫
      (M.act c).map (Functor.LaxMonoidal.μ (M.act d) X Y) ≫ (M.actMulEq h).hom.app (X ⊗ Y) =
    ((M.actMulEq h).hom.app X ⊗ₘ (M.actMulEq h).hom.app Y) ≫
      Functor.LaxMonoidal.μ (M.act k) X Y := by
  subst h; simpa [actMulEq] using M.actMul_hom_tensor c d X Y

lemma actMulEq_inv_tensor {c d k : ℤ} (h : c + d = k) (X Y : M.Obj) :
    (M.actMulEq h).inv.app (X ⊗ Y) ≫
      (M.act c).map (Functor.OplaxMonoidal.δ (M.act d) X Y) ≫
      Functor.OplaxMonoidal.δ (M.act c) ((M.act d).obj X) ((M.act d).obj Y) =
    Functor.OplaxMonoidal.δ (M.act k) X Y ≫
      ((M.actMulEq h).inv.app X ⊗ₘ (M.actMulEq h).inv.app Y) := by
  subst h; simpa [actMulEq] using M.actMul_inv_tensor c d X Y

end Model

/-! ### Definition 7: Strong and strict homomorphisms of chip models (`main.tex:356-362`) -/

variable {chip : QuantumChip.{u}}

/-- Definition 7 (`main.tex:361`): a (strong) homomorphism between models of a quantum chip `chip`
is a braided strong monoidal functor commuting up to coherent monoidal natural isomorphism with
the `ℤ`-action and preserving qubit and gate interpretations. -/
structure ModelHom (M : ChipModel.{u, w₁, w₂} chip) (N : ChipModel.{u, w₃, w₄} chip) where
  /-- Underlying functor. -/
  F : M.Obj ⥤ N.Obj
  /-- Strong symmetric monoidal structure on `F`. -/
  [instBraided : F.Braided]
  /-- Action-preservation natural isomorphisms `F (d ⊙ -) ≅ d ⊙ F -`. -/
  actIso : ∀ d : ℤ, M.act d ⋙ F ≅ F ⋙ N.act d
  /-- Each `actIso d` is a monoidal natural isomorphism. -/
  [instActIsoMon : ∀ d : ℤ, NatTrans.IsMonoidal (actIso d).hom]
  /-- Compatibility with the unitor `λ`. -/
  actUnit_compat : ∀ A : M.Obj,
    F.map (M.actUnit.hom.app A) ≫ (actIso 0).hom.app A = N.actUnit.hom.app (F.obj A)
  /-- Compatibility with the multiplicator `μ`. -/
  actMul_compat : ∀ (c d : ℤ) (A : M.Obj),
    (actIso c).hom.app ((M.act d).obj A) ≫ (N.act c).map ((actIso d).hom.app A) ≫
      (N.actMul c d).hom.app (F.obj A) =
    F.map ((M.actMul c d).hom.app A) ≫ (actIso (c + d)).hom.app A
  /-- Qubit-interpretation isomorphisms `F [[q]]_M ≅ [[q]]_N`. -/
  qubitIso : ∀ q : chip.Q, F.obj (M.interpQubit q) ≅ N.interpQubit q
  /-- Gate-interpretation compatibility. -/
  gate_compat : ∀ g : chip.G,
    F.map (M.interpGate g) ≫
      (tensorObjFnIso F (fun i ↦ qubitIso (chip.qubits g i))).hom =
    (actIso (-(chip.duration g : ℤ))).hom.app _ ≫
      (N.act (-(chip.duration g : ℤ))).map
        (tensorObjFnIso F (fun i ↦ qubitIso (chip.qubits g i))).hom ≫
      N.interpGate g

/-- Braided monoidal functor instance on the underlying functor of a `ModelHom`. -/
instance instModelHomBraided {M : ChipModel.{u, w₁, w₂} chip}
    {N : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M N) : H.F.Braided := H.instBraided

/-- Monoidal naturality instance for the action-compatibility isomorphism of a `ModelHom`. -/
instance instModelHomActIsoMon {M : ChipModel.{u, w₁, w₂} chip}
    {N : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M N) (d : ℤ) :
    NatTrans.IsMonoidal (H.actIso d).hom := H.instActIsoMon d

/-- Helper object equality for gate qubit tuples under strict object-preserving functors. -/
lemma gate_qubits_obj_eq {M : ChipModel.{u, w₁, w₂} chip} {N : ChipModel.{u, w₃, w₄} chip}
    (F : M.Obj ⥤ N.Obj)
    (hunit : F.obj (𝟙_ M.Obj) = 𝟙_ N.Obj)
    (htens : ∀ X Y, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y)
    (hqubit : ∀ q, F.obj (M.interpQubit q) = N.interpQubit q) (g : chip.G) :
    F.obj (tensorObjFn fun i : Fin (chip.arity g) ↦ M.interpQubit (chip.qubits g i)) =
      tensorObjFn fun i : Fin (chip.arity g) ↦ N.interpQubit (chip.qubits g i) := by
  rw [tensorObjFn_obj_eq F hunit htens]
  congr 1; funext i; exact hqubit (chip.qubits g i)

/-- Definition 7 (`main.tex:359`): a strict homomorphism between chip models is a strict symmetric
monoidal functor strictly preserving the `ℤ`-action, unitor, multiplicator, qubits, and gates. -/
structure StrictModelHom (M : ChipModel.{u, w₁, w₂} chip) (N : ChipModel.{u, w₃, w₄} chip) where
  /-- Underlying functor. -/
  F : M.Obj ⥤ N.Obj
  /-- Strict preservation of the tensor unit. -/
  map_unit : F.obj (𝟙_ M.Obj) = 𝟙_ N.Obj
  /-- Strict preservation of the tensor product on objects. -/
  map_tensor : ∀ X Y : M.Obj, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y
  /-- Strict preservation of the tensor product on morphisms. -/
  map_tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : M.Obj} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
    F.map (f ⊗ₘ g) =
      eqToHom (map_tensor X₁ X₂) ≫ (F.map f ⊗ₘ F.map g) ≫ eqToHom (map_tensor Y₁ Y₂).symm
  /-- Strict preservation of the associator. -/
  map_associator : ∀ X Y Z : M.Obj,
    F.map (α_ X Y Z).hom =
      eqToHom (by rw [map_tensor, map_tensor]) ≫
        (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        eqToHom (by rw [map_tensor, map_tensor])
  /-- Strict preservation of the left unitor. -/
  map_leftUnitor : ∀ X : M.Obj,
    F.map (λ_ X).hom = eqToHom (by rw [map_tensor, map_unit]) ≫ (λ_ (F.obj X)).hom
  /-- Strict preservation of the right unitor. -/
  map_rightUnitor : ∀ X : M.Obj,
    F.map (ρ_ X).hom = eqToHom (by rw [map_tensor, map_unit]) ≫ (ρ_ (F.obj X)).hom
  /-- Strict preservation of the braiding. -/
  map_braiding : ∀ X Y : M.Obj,
    F.map (β_ X Y).hom =
      eqToHom (map_tensor X Y) ≫ (β_ (F.obj X) (F.obj Y)).hom ≫ eqToHom (map_tensor Y X).symm
  /-- Strict preservation of the `ℤ`-action on objects. -/
  map_act_obj : ∀ (d : ℤ) (X : M.Obj), F.obj ((M.act d).obj X) = (N.act d).obj (F.obj X)
  /-- Strict preservation of the `ℤ`-action on morphisms. -/
  map_act_map : ∀ (d : ℤ) {X Y : M.Obj} (f : X ⟶ Y),
    F.map ((M.act d).map f) =
      eqToHom (map_act_obj d X) ≫ (N.act d).map (F.map f) ≫ eqToHom (map_act_obj d Y).symm
  /-- Strict preservation of `ε` of `d ⊙ -`. -/
  map_act_ε : ∀ d : ℤ,
    F.map (Functor.LaxMonoidal.ε (M.act d)) =
      eqToHom map_unit ≫ Functor.LaxMonoidal.ε (N.act d) ≫
        (N.act d).map (eqToHom map_unit.symm) ≫ eqToHom (map_act_obj d (𝟙_ M.Obj)).symm
  /-- Strict preservation of `μ` of `d ⊙ -`. -/
  map_act_μ : ∀ (d : ℤ) (X Y : M.Obj),
    F.map (Functor.LaxMonoidal.μ (M.act d) X Y) =
      eqToHom (map_tensor _ _) ≫ (eqToHom (map_act_obj d X) ⊗ₘ eqToHom (map_act_obj d Y)) ≫
        Functor.LaxMonoidal.μ (N.act d) (F.obj X) (F.obj Y) ≫
        (N.act d).map (eqToHom (map_tensor X Y).symm) ≫ eqToHom (map_act_obj d (X ⊗ Y)).symm
  /-- Strict preservation of the action unitor `λ`. -/
  map_actUnit : ∀ X : M.Obj,
    F.map (M.actUnit.hom.app X) = N.actUnit.hom.app (F.obj X) ≫ eqToHom (map_act_obj 0 X).symm
  /-- Strict preservation of the action multiplicator `μ`. -/
  map_actMul : ∀ (c d : ℤ) (X : M.Obj),
    F.map ((M.actMul c d).hom.app X) =
      eqToHom (map_act_obj c _) ≫ (N.act c).map (eqToHom (map_act_obj d X)) ≫
        (N.actMul c d).hom.app (F.obj X) ≫ eqToHom (map_act_obj (c + d) X).symm
  /-- Strict preservation of qubit objects. -/
  map_qubit : ∀ q : chip.Q, F.obj (M.interpQubit q) = N.interpQubit q
  /-- Strict preservation of gate morphisms. -/
  map_gate : ∀ g : chip.G,
    F.map (M.interpGate g) =
      eqToHom (by rw [map_act_obj, gate_qubits_obj_eq F map_unit map_tensor map_qubit g]) ≫
        N.interpGate g ≫ eqToHom (gate_qubits_obj_eq F map_unit map_tensor map_qubit g).symm

namespace StrictModelHom

@[ext]
lemma ext {M : ChipModel.{u, w₁, w₂} chip} {N : ChipModel.{u, w₃, w₄} chip}
    {H₁ H₂ : StrictModelHom M N} (h : H₁.F = H₂.F) : H₁ = H₂ := by
  cases H₁; cases H₂; simp only [mk.injEq]; exact h

/-- Identity strict homomorphism of chip models. -/
@[expose] public def id (M : ChipModel.{u, w₁, w₂} chip) : StrictModelHom M M where
  F := 𝟭 M.Obj
  map_unit := rfl
  map_tensor _ _ := rfl
  map_tensorHom _ _ := by simp
  map_associator _ _ _ := by simp
  map_leftUnitor _ := by simp
  map_rightUnitor _ := by simp
  map_braiding _ _ := by simp
  map_act_obj _ _ := rfl
  map_act_map _ _ := by simp
  map_act_ε _ := by simp
  map_act_μ _ _ _ := by simp
  map_actUnit _ := by simp
  map_actMul _ _ _ := by simp
  map_qubit _ := rfl
  map_gate _ := by simp

/-- Composition of strict homomorphisms of chip models. -/
@[expose] public def comp {M : ChipModel.{u, w₁, w₂} chip} {N : ChipModel.{u, w₃, w₄} chip}
    {P : ChipModel.{u, w₅, w₆} chip}
    (H₁ : StrictModelHom M N) (H₂ : StrictModelHom N P) : StrictModelHom M P where
  F := H₁.F ⋙ H₂.F
  map_unit := by dsimp; rw [H₁.map_unit, H₂.map_unit]
  map_tensor X Y := by dsimp; rw [H₁.map_tensor, H₂.map_tensor]
  map_tensorHom f g := by
    dsimp
    rw [H₁.map_tensorHom, H₂.F.map_comp, H₂.F.map_comp, H₂.map_tensorHom,
      eqToHom_map, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans]
    rw [← Category.assoc (eqToHom _), eqToHom_trans]
  map_associator X Y Z := by
    dsimp
    rw [H₁.map_associator, H₂.F.map_comp, H₂.F.map_comp, H₂.map_associator,
      eqToHom_map, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans]
    rw [← Category.assoc (eqToHom _), eqToHom_trans]
  map_leftUnitor X := by
    dsimp
    rw [H₁.map_leftUnitor, H₂.F.map_comp, H₂.map_leftUnitor, eqToHom_map,
      ← Category.assoc, eqToHom_trans]
  map_rightUnitor X := by
    dsimp
    rw [H₁.map_rightUnitor, H₂.F.map_comp, H₂.map_rightUnitor, eqToHom_map,
      ← Category.assoc, eqToHom_trans]
  map_braiding X Y := by
    dsimp
    rw [H₁.map_braiding, H₂.F.map_comp, H₂.F.map_comp, H₂.map_braiding,
      eqToHom_map, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans]
    rw [← Category.assoc (eqToHom _), eqToHom_trans]
  map_act_obj d X := by dsimp; rw [H₁.map_act_obj, H₂.map_act_obj]
  map_act_map d {_ _} f := by
    dsimp
    rw [H₁.map_act_map, H₂.F.map_comp, H₂.F.map_comp, H₂.map_act_map,
      eqToHom_map, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans]
    rw [← Category.assoc (eqToHom _), eqToHom_trans]
  map_act_ε d := by
    dsimp
    rw [H₁.map_act_ε, H₂.F.map_comp, H₂.F.map_comp, H₂.F.map_comp, H₂.map_act_ε,
      H₂.map_act_map, eqToHom_map, eqToHom_map, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans, eqToHom_map]
    rw [← Category.assoc (eqToHom _), eqToHom_trans]
  map_act_μ d X Y := by
    dsimp
    rw [H₁.map_act_μ, H₂.F.map_comp, H₂.F.map_comp, H₂.F.map_comp, H₂.F.map_comp,
      H₂.map_tensorHom, H₂.map_act_μ, H₂.map_act_map]
    simp only [eqToHom_map, eqToHom_tensorHom_eqToHom, Category.assoc,
      eqToHom_trans, eqToHom_trans_assoc]
  map_actUnit X := by
    dsimp
    rw [H₁.map_actUnit, H₂.F.map_comp, H₂.map_actUnit, eqToHom_map, Category.assoc, eqToHom_trans]
  map_actMul c d X := by
    dsimp
    rw [H₁.map_actMul, H₂.F.map_comp, H₂.F.map_comp, H₂.F.map_comp, H₂.map_act_map, H₂.map_actMul]
    simp only [eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  map_qubit q := by dsimp; rw [H₁.map_qubit, H₂.map_qubit]
  map_gate g := by
    dsimp
    rw [H₁.map_gate, H₂.F.map_comp, H₂.F.map_comp, H₂.map_gate, eqToHom_map, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans]
    rw [← Category.assoc (eqToHom _), eqToHom_trans]

/-- Category structure on `ChipModel chip` with strict homomorphisms (`main.tex:560`). -/
instance instCategoryChipModel : Category.{max w₁ w₂} (ChipModel.{u, w₁, w₂} chip) where
  Hom M N := StrictModelHom M N
  id := StrictModelHom.id
  comp := StrictModelHom.comp
  id_comp _ := StrictModelHom.ext (Functor.id_comp _)
  comp_id _ := StrictModelHom.ext (Functor.comp_id _)
  assoc _ _ _ := StrictModelHom.ext (Functor.assoc _ _ _)

/-- Every strict homomorphism induces a strong `ModelHom`. -/
def toModelHom {M : ChipModel.{u, w₁, w₂} chip} {N : ChipModel.{u, w₃, w₄} chip}
    (H : StrictModelHom M N) : ModelHom M N :=
  let _ : H.F.LaxMonoidal :=
    { ε := eqToHom H.map_unit.symm
      μ := fun X Y ↦ eqToHom (H.map_tensor X Y).symm
      μ_natural_left := fun f X' ↦ by
        rw [← tensorHom_id, ← tensorHom_id, H.map_tensorHom]; simp
      μ_natural_right := fun X' f ↦ by
        rw [← id_tensorHom, ← id_tensorHom, H.map_tensorHom]; simp
      associativity := fun X Y Z ↦ by
        rw [H.map_associator, eqToHom_whiskerRight, whiskerLeft_eqToHom]
        simp only [eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      left_unitality := fun X ↦ by
        rw [H.map_leftUnitor, eqToHom_whiskerRight]; simp
      right_unitality := fun X ↦ by
        rw [H.map_rightUnitor, whiskerLeft_eqToHom]; simp }
  let _ : H.F.OplaxMonoidal :=
    { η := eqToHom H.map_unit
      δ := fun X Y ↦ eqToHom (H.map_tensor X Y)
      δ_natural_left := fun f X' ↦ by
        rw [← tensorHom_id, ← tensorHom_id, H.map_tensorHom]; simp
      δ_natural_right := fun X' f ↦ by
        rw [← id_tensorHom, ← id_tensorHom, H.map_tensorHom]; simp
      oplax_associativity := fun X Y Z ↦ by
        rw [H.map_associator, eqToHom_whiskerRight, whiskerLeft_eqToHom]
        simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
          Category.comp_id]
      oplax_left_unitality := fun X ↦ by
        have hinv : H.F.map (λ_ X).inv =
            (λ_ (H.F.obj X)).inv ≫ eqToHom (by rw [H.map_tensor, H.map_unit]) := by
          apply (cancel_mono (H.F.map (λ_ X).hom)).mp
          rw [← H.F.map_comp, Iso.inv_hom_id, H.F.map_id, H.map_leftUnitor, Category.assoc,
            ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp,
            Iso.inv_hom_id]
        rw [hinv, eqToHom_whiskerRight]; simp [Category.assoc]
      oplax_right_unitality := fun X ↦ by
        have hinv : H.F.map (ρ_ X).inv =
            (ρ_ (H.F.obj X)).inv ≫ eqToHom (by rw [H.map_tensor, H.map_unit]) := by
          apply (cancel_mono (H.F.map (ρ_ X).hom)).mp
          rw [← H.F.map_comp, Iso.inv_hom_id, H.F.map_id, H.map_rightUnitor, Category.assoc,
            ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp,
            Iso.inv_hom_id]
        rw [hinv, whiskerLeft_eqToHom]; simp [Category.assoc] }
  let _ : H.F.Monoidal :=
    { ε_η := by change eqToHom H.map_unit.symm ≫ eqToHom H.map_unit = 𝟙 _; simp
      η_ε := by change eqToHom H.map_unit ≫ eqToHom H.map_unit.symm = 𝟙 _; simp
      μ_δ := fun X Y ↦ by
        change eqToHom (H.map_tensor X Y).symm ≫ eqToHom (H.map_tensor X Y) = 𝟙 _; simp
      δ_μ := fun X Y ↦ by
        change eqToHom (H.map_tensor X Y) ≫ eqToHom (H.map_tensor X Y).symm = 𝟙 _; simp }
  let _ : H.F.Braided :=
    { braided := fun X Y ↦ by
        change eqToHom (H.map_tensor X Y).symm ≫ H.F.map (β_ X Y).hom =
          (β_ (H.F.obj X) (H.F.obj Y)).hom ≫ eqToHom (H.map_tensor Y X).symm
        rw [H.map_braiding, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] }
  let actIso (d : ℤ) : M.act d ⋙ H.F ≅ H.F ⋙ N.act d :=
    NatIso.ofComponents (fun X ↦ eqToIso (H.map_act_obj d X)) fun f ↦ by
      dsimp; rw [H.map_act_map]; simp
  have _ : ∀ d : ℤ, NatTrans.IsMonoidal (actIso d).hom := fun d ↦
    { unit := by
        simp only [Functor.LaxMonoidal.comp_ε, actIso, NatIso.ofComponents_hom_app, eqToIso.hom]
        change (eqToHom H.map_unit.symm ≫ H.F.map (Functor.LaxMonoidal.ε (M.act d))) ≫
            eqToHom (H.map_act_obj d (𝟙_ M.Obj)) =
          Functor.LaxMonoidal.ε (N.act d) ≫ (N.act d).map (eqToHom H.map_unit.symm)
        rw [H.map_act_ε]; simp [Category.assoc]
      tensor := fun X Y ↦ by
        simp only [Functor.LaxMonoidal.comp_μ, actIso, NatIso.ofComponents_hom_app, eqToIso.hom]
        change (eqToHom (H.map_tensor _ _).symm ≫ H.F.map (Functor.LaxMonoidal.μ (M.act d) X Y)) ≫
            eqToHom (H.map_act_obj d (X ⊗ Y)) =
          (eqToHom (H.map_act_obj d X) ⊗ₘ eqToHom (H.map_act_obj d Y)) ≫
            (Functor.LaxMonoidal.μ (N.act d) (H.F.obj X) (H.F.obj Y) ≫
              (N.act d).map (eqToHom (H.map_tensor X Y).symm))
        rw [H.map_act_μ]; simp [Category.assoc] }
  have htensorIso : ∀ (n : ℕ) (Xs : Fin n → M.Obj) (Ys : Fin n → N.Obj)
      (hXY : ∀ i, H.F.obj (Xs i) = Ys i),
      (tensorObjFnIso H.F (fun i ↦ eqToIso (hXY i))).hom =
        eqToHom (by
          rw [tensorObjFn_obj_eq H.F H.map_unit H.map_tensor]
          congr 1; funext i; exact hXY i) := by
    intro n
    induction n with
    | zero =>
      intro _ _ _
      simp only [tensorObjFnIso, Iso.symm_hom]; rfl
    | succ m ih =>
      cases m with
      | zero =>
        intro _ _ _
        simp only [tensorObjFnIso, eqToIso.hom]
      | succ k =>
        intro Xs Ys hXY
        change Functor.OplaxMonoidal.δ H.F (Xs 0) (tensorObjFn (fun i ↦ Xs i.succ)) ≫
            (eqToHom (hXY 0) ⊗ₘ
              (tensorObjFnIso H.F (fun i ↦ eqToIso (hXY i.succ))).hom) = eqToHom _
        rw [ih (fun i ↦ Xs i.succ) (fun i ↦ Ys i.succ) (fun i ↦ hXY i.succ)]
        change eqToHom (H.map_tensor _ _) ≫ (eqToHom _ ⊗ₘ eqToHom _) = eqToHom _
        rw [eqToHom_tensorHom_eqToHom, eqToHom_trans]
  { F := H.F
    actIso := actIso
    actUnit_compat := fun A ↦ by
      simp only [actIso, NatIso.ofComponents_hom_app, eqToIso.hom, H.map_actUnit, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
    actMul_compat := fun c d A ↦ by
      simp only [actIso, NatIso.ofComponents_hom_app, eqToIso.hom, H.map_actMul, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
    qubitIso := fun q ↦ eqToIso (H.map_qubit q)
    gate_compat := fun g ↦ by
      simp only [actIso, NatIso.ofComponents_hom_app, eqToIso.hom]
      rw [htensorIso _ _ _ (fun i ↦ H.map_qubit (chip.qubits g i)), H.map_gate]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_map]
      rw [← Category.assoc (eqToHom _), eqToHom_trans] }

end StrictModelHom

/-! ### Type & Context Interpretations, Proposition 8, and Graded Context Shifts -/

/-- Interpretation of PSTT types in a quantum-chip model (`main.tex:366-373`). -/
@[reducible, expose] public def interpTy (M : ChipModel.{u, w₁, w₂} chip) : Ty chip → M.Obj
  | .unit => 𝟙_ M.Obj
  | .qubit q => M.interpQubit q
  | .tensor A B => interpTy M A ⊗ interpTy M B
  | .box d A => (M.act d).obj (interpTy M A)

lemma interpTy_unit (M : ChipModel.{u, w₁, w₂} chip) :
    interpTy M .unit = 𝟙_ M.Obj := rfl

lemma interpTy_qubit (M : ChipModel.{u, w₁, w₂} chip) (q : chip.Q) :
    interpTy M (.qubit q) = M.interpQubit q := rfl

lemma interpTy_tensor (M : ChipModel.{u, w₁, w₂} chip) (A B : Ty chip) :
    interpTy M (.tensor A B) = interpTy M A ⊗ interpTy M B := rfl

lemma interpTy_box (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ) (A : Ty chip) :
    interpTy M (.box d A) = (M.act d).obj (interpTy M A) := rfl

lemma interpTy_tensorTyList (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ (ts : List (Ty chip)),
      interpTy M (tensorTyList ts) = tensorObjList (ts.map (interpTy M))
  | [] => rfl
  | [_] => rfl
  | A :: B :: rest => by
    simp only [tensorTyList, interpTy, List.map_cons, tensorObjList]
    rw [interpTy_tensorTyList M (B :: rest)]
    rfl

lemma interpTy_gateOutTy (M : ChipModel.{u, w₁, w₂} chip) (g : chip.G) :
    interpTy M (gateOutTy g) =
      tensorObjFn fun i : Fin (chip.arity g) ↦ M.interpQubit (chip.qubits g i) := by
  rw [gateOutTy_eq_tensorTyList, interpTy_tensorTyList, List.map_ofFn,
    ← tensorObjFn_eq_tensorObjList]
  rfl

/-- Interpretation of a single context entry `(x, d, A)` as `d ⊙ [[A]]`. -/
@[reducible, expose] public def interpEntry (M : ChipModel.{u, w₁, w₂} chip) (e : CtxEntry chip) :
    M.Obj :=
  (M.act e.2.1).obj (interpTy M e.2.2)

@[simp] lemma interpEntry_mk (M : ChipModel.{u, w₁, w₂} chip) (x : Var) (d : ℤ) (A : Ty chip) :
    interpEntry M (x, d, A) = (M.act d).obj (interpTy M A) := rfl

/-- Interpretation of PSTT contexts in a quantum-chip model (`main.tex:374-378`),
associating along list `cons`: `[[ [] ]] = I`, `[[ (x, d, A) :: Γ ]] = (d ⊙ [[A]]) ⊗ [[Γ]]`. -/
@[reducible, expose] public def interpCtx (M : ChipModel.{u, w₁, w₂} chip) : Ctx chip → M.Obj
  | [] => 𝟙_ M.Obj
  | e :: Γ => interpEntry M e ⊗ interpCtx M Γ

lemma interpCtx_nil (M : ChipModel.{u, w₁, w₂} chip) :
    interpCtx M [] = 𝟙_ M.Obj := rfl

lemma interpCtx_cons (M : ChipModel.{u, w₁, w₂} chip) (e : CtxEntry chip) (Γ : Ctx chip) :
    interpCtx M (e :: Γ) = interpEntry M e ⊗ interpCtx M Γ := rfl

lemma interpCtx_renameCtx (M : ChipModel.{u, w₁, w₂} chip) (σ : Var → Var) :
    ∀ (Γ : Ctx chip), interpCtx M (renameCtx σ Γ) = interpCtx M Γ
  | [] => rfl
  | (_, _, _) :: Γ => by
    simp only [renameCtx_cons, interpCtx, interpEntry, interpCtx_renameCtx M σ Γ]

lemma eqToHom_interpCtx_cons (M : ChipModel.{u, w₁, w₂} chip) (e : CtxEntry chip)
    {Γ₁ Γ₂ : Ctx chip} (h : Γ₁ = Γ₂)
    (h' : interpCtx M (e :: Γ₁) = interpCtx M (e :: Γ₂)) :
    eqToHom h' = interpEntry M e ◁ eqToHom (congrArg (interpCtx M) h) := by
  subst h; simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id]

lemma eqToHom_interpCtx_cons₂ (M : ChipModel.{u, w₁, w₂} chip)
    {e₁ e₂ : CtxEntry chip} {Γ₁ Γ₂ : Ctx chip} (he : e₁ = e₂) (hΓ : Γ₁ = Γ₂)
    (h' : interpCtx M (e₁ :: Γ₁) = interpCtx M (e₂ :: Γ₂)) :
    eqToHom h' =
      eqToHom (congrArg (interpEntry M) he) ⊗ₘ eqToHom (congrArg (interpCtx M) hΓ) := by
  subst he; subst hΓ; simp only [eqToHom_refl, id_tensorHom_id]

/-- Proposition 8 (`main.tex:429-431`): canonical isomorphism
`[[Γ, Δ]] ≅ [[Γ]] ⊗ [[Δ]]`. -/
def interpCtxAppendIso (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ (Γ Δ : Ctx chip), interpCtx M (Γ ++ Δ) ≅ interpCtx M Γ ⊗ interpCtx M Δ
  | [], Δ => (λ_ (interpCtx M Δ)).symm
  | e :: Γ, Δ =>
    (Iso.refl (interpEntry M e) ⊗ᵢ interpCtxAppendIso M Γ Δ) ≪≫
      (α_ (interpEntry M e) (interpCtx M Γ) (interpCtx M Δ)).symm

lemma interpCtxAppendIso_nil_hom (M : ChipModel.{u, w₁, w₂} chip) (Δ : Ctx chip) :
    (interpCtxAppendIso M [] Δ).hom = (λ_ (interpCtx M Δ)).inv := by rfl

lemma interpCtxAppendIso_nil_inv (M : ChipModel.{u, w₁, w₂} chip) (Δ : Ctx chip) :
    (interpCtxAppendIso M [] Δ).inv = (λ_ (interpCtx M Δ)).hom := by rfl

lemma interpCtxAppendIso_cons_hom (M : ChipModel.{u, w₁, w₂} chip)
    (e : CtxEntry chip) (Γ Δ : Ctx chip) :
    (interpCtxAppendIso M (e :: Γ) Δ).hom =
      (interpEntry M e ◁ (interpCtxAppendIso M Γ Δ).hom) ≫
        (α_ (interpEntry M e) (interpCtx M Γ) (interpCtx M Δ)).inv := by
  rw [← id_tensorHom]; rfl

lemma interpCtxAppendIso_cons_inv (M : ChipModel.{u, w₁, w₂} chip)
    (e : CtxEntry chip) (Γ Δ : Ctx chip) :
    (interpCtxAppendIso M (e :: Γ) Δ).inv =
      (α_ (interpEntry M e) (interpCtx M Γ) (interpCtx M Δ)).hom ≫
        (interpEntry M e ◁ (interpCtxAppendIso M Γ Δ).inv) := by
  rw [← id_tensorHom]; rfl

lemma interpCtxAppendIso_nil_right (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ (Γ : Ctx chip),
      (interpCtxAppendIso M Γ []).hom ≫ (ρ_ (interpCtx M Γ)).hom =
        eqToHom (congrArg (interpCtx M) (List.append_nil Γ))
  | [] => by
    change (λ_ (𝟙_ M.Obj)).inv ≫ (ρ_ (𝟙_ M.Obj)).hom = 𝟙 (𝟙_ M.Obj)
    rw [← MonoidalCategory.unitors_equal, Iso.inv_hom_id]
  | e :: Γ => by
    have ih := interpCtxAppendIso_nil_right M Γ
    have htri : (α_ (interpEntry M e) (interpCtx M Γ) (𝟙_ M.Obj)).inv ≫
        (ρ_ (interpEntry M e ⊗ interpCtx M Γ)).hom =
        interpEntry M e ◁ (ρ_ (interpCtx M Γ)).hom := by
      rw [← Iso.eq_comp_inv, MonoidalCategory.rightUnitor_tensor_inv, ← Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
    let f : interpCtx M (Γ ++ []) ⟶ interpCtx M Γ ⊗ 𝟙_ M.Obj :=
      (interpCtxAppendIso M Γ []).hom
    have hf : f ≫ (ρ_ (interpCtx M Γ)).hom =
        eqToHom (congrArg (interpCtx M) (List.append_nil Γ)) := ih
    rw [eqToHom_interpCtx_cons M e (List.append_nil Γ)]
    calc ((𝟙 (interpEntry M e) ⊗ₘ f) ≫
            (α_ (interpEntry M e) (interpCtx M Γ) (𝟙_ M.Obj)).inv) ≫
          (ρ_ (interpEntry M e ⊗ interpCtx M Γ)).hom
        = (interpEntry M e ◁ f) ≫
            (α_ (interpEntry M e) (interpCtx M Γ) (𝟙_ M.Obj)).inv ≫
            (ρ_ (interpEntry M e ⊗ interpCtx M Γ)).hom := by
          rw [id_tensorHom, Category.assoc]
      _ = interpEntry M e ◁ (f ≫ (ρ_ (interpCtx M Γ)).hom) := by
          rw [htri, ← MonoidalCategory.whiskerLeft_comp]
      _ = interpEntry M e ◁ eqToHom (congrArg (interpCtx M) (List.append_nil Γ)) := by
          rw [hf]

lemma interpCtxAppendIso_assoc (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ (Γ Δ Θ : Ctx chip),
      eqToHom (congrArg (interpCtx M) (List.append_assoc Γ Δ Θ)) ≫
        (interpCtxAppendIso M Γ (Δ ++ Θ)).hom ≫
        (interpCtx M Γ ◁ (interpCtxAppendIso M Δ Θ).hom) =
      (interpCtxAppendIso M (Γ ++ Δ) Θ).hom ≫
        ((interpCtxAppendIso M Γ Δ).hom ▷ interpCtx M Θ) ≫
        (α_ (interpCtx M Γ) (interpCtx M Δ) (interpCtx M Θ)).hom
  | [], Δ, Θ => by
    change 𝟙 (interpCtx M (Δ ++ Θ)) ≫ (λ_ (interpCtx M (Δ ++ Θ))).inv ≫
        (𝟙_ M.Obj ◁ (interpCtxAppendIso M Δ Θ).hom) =
      (interpCtxAppendIso M Δ Θ).hom ≫ ((λ_ (interpCtx M Δ)).inv ▷ interpCtx M Θ) ≫
        (α_ (𝟙_ M.Obj) (interpCtx M Δ) (interpCtx M Θ)).hom
    rw [Category.id_comp, ← MonoidalCategory.leftUnitor_inv_naturality,
      MonoidalCategory.leftUnitor_tensor_inv]
  | e :: Γ, Δ, Θ => by
    have ih := interpCtxAppendIso_assoc M Γ Δ Θ
    rw [eqToHom_interpCtx_cons M e (List.append_assoc Γ Δ Θ)]
    dsimp only [interpCtxAppendIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      List.cons_append, interpCtx]
    rw [id_tensorHom, id_tensorHom, id_tensorHom]
    have hnat : (α_ (interpEntry M e) (interpCtx M Γ) (interpCtx M (Δ ++ Θ))).inv ≫
        ((interpEntry M e ⊗ interpCtx M Γ) ◁ (interpCtxAppendIso M Δ Θ).hom) =
        (interpEntry M e ◁ (interpCtx M Γ ◁ (interpCtxAppendIso M Δ Θ).hom)) ≫
          (α_ (interpEntry M e) (interpCtx M Γ) (interpCtx M Δ ⊗ interpCtx M Θ)).inv := by
      rw [MonoidalCategory.associator_inv_naturality_right]
    rw [Category.assoc (interpEntry M e ◁ (interpCtxAppendIso M Γ (Δ ++ Θ)).hom), hnat,
      ← Category.assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, Category.assoc, ih]
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc]
    have hmid : (α_ (interpEntry M e) (interpCtx M (Γ ++ Δ)) (interpCtx M Θ)).inv ≫
        ((interpEntry M e ◁ (interpCtxAppendIso M Γ Δ).hom) ▷ interpCtx M Θ) =
        (interpEntry M e ◁ ((interpCtxAppendIso M Γ Δ).hom ▷ interpCtx M Θ)) ≫
          (α_ (interpEntry M e) (interpCtx M Γ ⊗ interpCtx M Δ) (interpCtx M Θ)).inv := by
      rw [MonoidalCategory.associator_inv_naturality_middle]
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc, Category.assoc,
      ← Category.assoc (α_ _ _ _).inv, hmid, Category.assoc]
    congr 1; congr 1
    rw [Iso.eq_inv_comp]
    have hpent := MonoidalCategory.pentagon (interpEntry M e) (interpCtx M Γ)
      (interpCtx M Δ) (interpCtx M Θ)
    rw [← Iso.comp_inv_eq] at hpent
    have hpent' := congrArg (((α_ (interpEntry M e) (interpCtx M Γ) (interpCtx M Δ)).inv ▷
      interpCtx M Θ) ≫ ·) hpent
    simp only [Category.assoc] at hpent'
    rw [← Category.assoc ((α_ _ _ _).inv ▷ _), ← MonoidalCategory.comp_whiskerRight,
      Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp] at hpent'
    exact hpent'

/-- Canonical isomorphism `[[d + Γ]] ≅ d ⊙ [[Γ]]` for graded context shifting. -/
def ctxShiftIso (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ) :
    ∀ (Γ : Ctx chip), interpCtx M (shiftCtx d Γ) ≅ (M.act d).obj (interpCtx M Γ)
  | [] => Functor.Monoidal.εIso (M.act d)
  | (_, c, A) :: Γ =>
    ((M.actMul d c).symm.app (interpTy M A) ⊗ᵢ ctxShiftIso M d Γ) ≪≫
      Functor.Monoidal.μIso (M.act d) ((M.act c).obj (interpTy M A)) (interpCtx M Γ)

lemma ctxShiftIso_nil_hom (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ) :
    (ctxShiftIso M d []).hom = Functor.LaxMonoidal.ε (M.act d) := by rfl

lemma ctxShiftIso_cons_hom (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ)
    (x : Var) (c : ℤ) (A : Ty chip) (Γ : Ctx chip) :
    (ctxShiftIso M d ((x, c, A) :: Γ)).hom =
      ((M.actMul d c).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M d Γ).hom) ≫
        Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A)) (interpCtx M Γ) := by rfl

lemma ctxShiftIso_zero (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ (Γ : Ctx chip),
      eqToHom (congrArg (interpCtx M) (shiftCtx_zero Γ)) ≫ M.actUnit.hom.app (interpCtx M Γ) =
        (ctxShiftIso M 0 Γ).hom
  | [] => by
    change 𝟙 (𝟙_ M.Obj) ≫ M.actUnit.hom.app (𝟙_ M.Obj) = Functor.LaxMonoidal.ε (M.act 0)
    rw [Category.id_comp]; exact M.actUnit_hom_unit
  | (x, c, A) :: Γ => by
    have ih := ctxShiftIso_zero M Γ
    have he : (x, (0 : ℤ) + c, A) = (x, c, A) := by simp
    have hEq : eqToHom (congrArg (interpCtx M) (shiftCtx_zero ((x, c, A) :: Γ))) =
        eqToHom (congrArg (fun k ↦ (M.act k).obj (interpTy M A)) (zero_add c)) ⊗ₘ
          eqToHom (congrArg (interpCtx M) (shiftCtx_zero Γ)) :=
      eqToHom_interpCtx_cons₂ M he (shiftCtx_zero Γ) _
    rw [hEq]
    calc (eqToHom (congrArg (fun k ↦ (M.act k).obj (interpTy M A)) (zero_add c)) ⊗ₘ
            eqToHom (congrArg (interpCtx M) (shiftCtx_zero Γ))) ≫
          M.actUnit.hom.app ((M.act c).obj (interpTy M A) ⊗ interpCtx M Γ)
        = ((eqToHom (congrArg (fun k ↦ (M.act k).obj (interpTy M A)) (zero_add c)) ≫
              M.actUnit.hom.app ((M.act c).obj (interpTy M A))) ⊗ₘ
            (eqToHom (congrArg (interpCtx M) (shiftCtx_zero Γ)) ≫
              M.actUnit.hom.app (interpCtx M Γ))) ≫
          Functor.LaxMonoidal.μ (M.act 0) ((M.act c).obj (interpTy M A)) (interpCtx M Γ) := by
          rw [M.actUnit_hom_tensor, ← Category.assoc, tensorHom_comp_tensorHom]
      _ = ((M.actMul 0 c).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M 0 Γ).hom) ≫
          Functor.LaxMonoidal.μ (M.act 0) ((M.act c).obj (interpTy M A)) (interpCtx M Γ) := by
          rw [ih]
          congr 1; congr 1
          have hinv := M.actMulEq_inv_zero_left c (interpTy M A)
          simp only [Model.actMulEq, Iso.trans_inv, eqToIso.inv, NatTrans.comp_app,
            eqToHom_app] at hinv
          rw [← hinv, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

lemma ctxShiftIso_add (M : ChipModel.{u, w₁, w₂} chip) (c d : ℤ) :
    ∀ (Γ : Ctx chip),
      eqToHom (congrArg (interpCtx M) (shiftCtx_add c d Γ).symm) ≫
        (ctxShiftIso M c (shiftCtx d Γ)).hom ≫
        (M.act c).map (ctxShiftIso M d Γ).hom ≫ (M.actMul c d).hom.app (interpCtx M Γ) =
        (ctxShiftIso M (c + d) Γ).hom
  | [] => by
    change 𝟙 (𝟙_ M.Obj) ≫ Functor.LaxMonoidal.ε (M.act c) ≫
        (M.act c).map (Functor.LaxMonoidal.ε (M.act d)) ≫ (M.actMul c d).hom.app (𝟙_ M.Obj) =
      Functor.LaxMonoidal.ε (M.act (c + d))
    rw [Category.id_comp]; exact M.actMul_hom_unit c d
  | (x, e, A) :: Γ => by
    have ih := ctxShiftIso_add M c d Γ
    have he : (x, c + d + e, A) = (x, c + (d + e), A) := by simp [add_assoc]
    have hEq : eqToHom (congrArg (interpCtx M) (shiftCtx_add c d ((x, e, A) :: Γ)).symm) =
        eqToHom (congrArg (fun k ↦ (M.act k).obj (interpTy M A)) (add_assoc c d e)) ⊗ₘ
          eqToHom (congrArg (interpCtx M) (shiftCtx_add c d Γ).symm) :=
      eqToHom_interpCtx_cons₂ M he (shiftCtx_add c d Γ).symm _
    have hnat : Functor.LaxMonoidal.μ (M.act c) ((M.act (d + e)).obj (interpTy M A))
        (interpCtx M (shiftCtx d Γ)) ≫
        (M.act c).map (((M.actMul d e).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M d Γ).hom) ≫
          Functor.LaxMonoidal.μ (M.act d) ((M.act e).obj (interpTy M A)) (interpCtx M Γ)) =
        ((M.act c).map ((M.actMul d e).inv.app (interpTy M A)) ⊗ₘ
          (M.act c).map (ctxShiftIso M d Γ).hom) ≫
          Functor.LaxMonoidal.μ (M.act c) ((M.act d).obj ((M.act e).obj (interpTy M A)))
            ((M.act d).obj (interpCtx M Γ)) ≫
          (M.act c).map (Functor.LaxMonoidal.μ (M.act d) ((M.act e).obj (interpTy M A))
            (interpCtx M Γ)) := by
      rw [(M.act c).map_comp, ← Category.assoc, ← Functor.LaxMonoidal.μ_natural, Category.assoc]
      rfl
    have hL1 : eqToHom (congrArg (fun k ↦ (M.act k).obj (interpTy M A)) (add_assoc c d e)) ≫
        (M.actMul c (d + e)).inv.app (interpTy M A) ≫
        (M.act c).map ((M.actMul d e).inv.app (interpTy M A)) ≫
        (M.actMul c d).hom.app ((M.act e).obj (interpTy M A)) =
        (M.actMul (c + d) e).inv.app (interpTy M A) := by
      have hassoc := M.actMulEq_inv_assoc (m := c) (n := d) (p := e) rfl rfl
        (add_assoc c d e).symm rfl (interpTy M A)
      simp only [Model.actMulEq, Iso.trans_inv, eqToIso.inv, NatTrans.comp_app, eqToHom_app,
        eqToHom_refl, Category.id_comp] at hassoc
      rw [← Category.assoc, ← Category.assoc, hassoc, Category.assoc, Iso.inv_hom_id_app]
      exact Category.comp_id _
    rw [hEq]
    calc (eqToHom (congrArg (fun k ↦ (M.act k).obj (interpTy M A)) (add_assoc c d e)) ⊗ₘ
            eqToHom (congrArg (interpCtx M) (shiftCtx_add c d Γ).symm)) ≫
          (((M.actMul c (d + e)).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M c (shiftCtx d Γ)).hom) ≫
            Functor.LaxMonoidal.μ (M.act c) ((M.act (d + e)).obj (interpTy M A))
              (interpCtx M (shiftCtx d Γ))) ≫
          (M.act c).map (((M.actMul d e).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M d Γ).hom) ≫
            Functor.LaxMonoidal.μ (M.act d) ((M.act e).obj (interpTy M A)) (interpCtx M Γ)) ≫
          (M.actMul c d).hom.app ((M.act e).obj (interpTy M A) ⊗ interpCtx M Γ)
        = (eqToHom (congrArg (fun k ↦ (M.act k).obj (interpTy M A)) (add_assoc c d e)) ⊗ₘ
            eqToHom (congrArg (interpCtx M) (shiftCtx_add c d Γ).symm)) ≫
          ((M.actMul c (d + e)).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M c (shiftCtx d Γ)).hom) ≫
          ((M.act c).map ((M.actMul d e).inv.app (interpTy M A)) ⊗ₘ
            (M.act c).map (ctxShiftIso M d Γ).hom) ≫
          ((M.actMul c d).hom.app ((M.act e).obj (interpTy M A)) ⊗ₘ
            (M.actMul c d).hom.app (interpCtx M Γ)) ≫
          Functor.LaxMonoidal.μ (M.act (c + d)) ((M.act e).obj (interpTy M A)) (interpCtx M Γ) := by
          rw [Category.assoc (_ ⊗ₘ _),
            ← Category.assoc (Functor.LaxMonoidal.μ _ _ _) ((M.act c).map _), hnat]
          simp only [Category.assoc, M.actMul_hom_tensor]
      _ = ((eqToHom (congrArg (fun k ↦ (M.act k).obj (interpTy M A)) (add_assoc c d e)) ≫
              (M.actMul c (d + e)).inv.app (interpTy M A) ≫
              (M.act c).map ((M.actMul d e).inv.app (interpTy M A)) ≫
              (M.actMul c d).hom.app ((M.act e).obj (interpTy M A))) ⊗ₘ
            (eqToHom (congrArg (interpCtx M) (shiftCtx_add c d Γ).symm) ≫
              (ctxShiftIso M c (shiftCtx d Γ)).hom ≫
              (M.act c).map (ctxShiftIso M d Γ).hom ≫
              (M.actMul c d).hom.app (interpCtx M Γ))) ≫
          Functor.LaxMonoidal.μ (M.act (c + d)) ((M.act e).obj (interpTy M A)) (interpCtx M Γ) := by
          rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
            tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
          simp only [Category.assoc]
      _ = ((M.actMul (c + d) e).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M (c + d) Γ).hom) ≫
          Functor.LaxMonoidal.μ (M.act (c + d)) ((M.act e).obj (interpTy M A)) (interpCtx M Γ) := by
          rw [hL1, ih]

lemma ctxShiftIso_append (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ) :
    ∀ (Γ Δ : Ctx chip),
      eqToHom (congrArg (interpCtx M) (shiftCtx_append d Γ Δ)) ≫
        (interpCtxAppendIso M (shiftCtx d Γ) (shiftCtx d Δ)).hom ≫
        ((ctxShiftIso M d Γ).hom ⊗ₘ (ctxShiftIso M d Δ).hom) ≫
        Functor.LaxMonoidal.μ (M.act d) (interpCtx M Γ) (interpCtx M Δ) =
      (ctxShiftIso M d (Γ ++ Δ)).hom ≫ (M.act d).map (interpCtxAppendIso M Γ Δ).hom
  | [], Δ => by
    change 𝟙 (interpCtx M (shiftCtx d Δ)) ≫ (λ_ (interpCtx M (shiftCtx d Δ))).inv ≫
        (Functor.LaxMonoidal.ε (M.act d) ⊗ₘ (ctxShiftIso M d Δ).hom) ≫
        Functor.LaxMonoidal.μ (M.act d) (𝟙_ M.Obj) (interpCtx M Δ) =
      (ctxShiftIso M d Δ).hom ≫ (M.act d).map (λ_ (interpCtx M Δ)).inv
    rw [Category.id_comp]
    have hlu := Functor.LaxMonoidal.left_unitality (M.act d) (interpCtx M Δ)
    have hlu' : (λ_ ((M.act d).obj (interpCtx M Δ))).inv ≫
        (Functor.LaxMonoidal.ε (M.act d) ⊗ₘ 𝟙 ((M.act d).obj (interpCtx M Δ))) ≫
        Functor.LaxMonoidal.μ (M.act d) (𝟙_ M.Obj) (interpCtx M Δ) =
        (M.act d).map (λ_ (interpCtx M Δ)).inv := by
      have h := congrArg (fun f ↦ (λ_ ((M.act d).obj (interpCtx M Δ))).inv ≫ f ≫
        (M.act d).map (λ_ (interpCtx M Δ)).inv) hlu
      rw [← Category.assoc ((λ_ _).inv), Iso.inv_hom_id, Category.id_comp] at h
      rw [Category.assoc, Category.assoc, ← (M.act d).map_comp, Iso.hom_inv_id,
        (M.act d).map_id, Category.comp_id, ← tensorHom_id] at h
      exact h.symm
    have hcomp : (Functor.LaxMonoidal.ε (M.act d) ⊗ₘ (ctxShiftIso M d Δ).hom) =
        (𝟙 (𝟙_ M.Obj) ⊗ₘ (ctxShiftIso M d Δ).hom) ≫
          (Functor.LaxMonoidal.ε (M.act d) ⊗ₘ 𝟙 ((M.act d).obj (interpCtx M Δ))) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    rw [hcomp, ← Category.assoc, ← Category.assoc, id_tensorHom,
      ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc, Category.assoc, hlu']
  | (x, c, A) :: Γ, Δ => by
    have ih := ctxShiftIso_append M d Γ Δ
    have hEq : eqToHom (congrArg (interpCtx M) (shiftCtx_append d ((x, c, A) :: Γ) Δ)) =
        𝟙 ((M.act (d + c)).obj (interpTy M A)) ⊗ₘ
          eqToHom (congrArg (interpCtx M) (shiftCtx_append d Γ Δ)) := by
      rw [id_tensorHom]
      exact eqToHom_interpCtx_cons M (x, d + c, A) (shiftCtx_append d Γ Δ) _
    have hassoc_inv := Functor.LaxMonoidal.associativity (M.act d)
      ((M.act c).obj (interpTy M A)) (interpCtx M Γ) (interpCtx M Δ)
    have hassoc' : (α_ _ _ _).inv ≫
        (Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A)) (interpCtx M Γ) ▷
          (M.act d).obj (interpCtx M Δ)) ≫
        Functor.LaxMonoidal.μ (M.act d) (((M.act c).obj (interpTy M A)) ⊗ interpCtx M Γ)
          (interpCtx M Δ) =
        ((M.act d).obj ((M.act c).obj (interpTy M A)) ◁
          Functor.LaxMonoidal.μ (M.act d) (interpCtx M Γ) (interpCtx M Δ)) ≫
        Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A))
          (interpCtx M Γ ⊗ interpCtx M Δ) ≫
        (M.act d).map (α_ ((M.act c).obj (interpTy M A)) (interpCtx M Γ) (interpCtx M Δ)).inv := by
      have h := congrArg (fun f ↦ (α_ _ _ _).inv ≫ f ≫
        (M.act d).map (α_ ((M.act c).obj (interpTy M A)) (interpCtx M Γ) (interpCtx M Δ)).inv)
        hassoc_inv
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← (M.act d).map_comp, Iso.hom_inv_id,
        (M.act d).map_id, Category.comp_id] at h
      exact h
    have hpush : (α_ ((M.act (d + c)).obj (interpTy M A)) (interpCtx M (shiftCtx d Γ))
        (interpCtx M (shiftCtx d Δ))).inv ≫
        ((((M.actMul d c).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M d Γ).hom) ≫
          Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A)) (interpCtx M Γ)) ⊗ₘ
          (ctxShiftIso M d Δ).hom) =
        ((M.actMul d c).inv.app (interpTy M A) ⊗ₘ
          ((ctxShiftIso M d Γ).hom ⊗ₘ (ctxShiftIso M d Δ).hom)) ≫
        (α_ ((M.act d).obj ((M.act c).obj (interpTy M A))) ((M.act d).obj (interpCtx M Γ))
          ((M.act d).obj (interpCtx M Δ))).inv ≫
        (Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A)) (interpCtx M Γ) ▷
          (M.act d).obj (interpCtx M Δ)) := by
      rw [← Category.comp_id (ctxShiftIso M d Δ).hom, ← tensorHom_comp_tensorHom,
        ← Category.assoc, ← MonoidalCategory.associator_inv_naturality, Category.assoc,
        tensorHom_id]
      simp only [Category.comp_id]; rfl
    rw [hEq]
    calc (𝟙 ((M.act (d + c)).obj (interpTy M A)) ⊗ₘ
            eqToHom (congrArg (interpCtx M) (shiftCtx_append d Γ Δ))) ≫
          ((𝟙 ((M.act (d + c)).obj (interpTy M A)) ⊗ₘ
              (interpCtxAppendIso M (shiftCtx d Γ) (shiftCtx d Δ)).hom) ≫
            (α_ ((M.act (d + c)).obj (interpTy M A)) (interpCtx M (shiftCtx d Γ))
              (interpCtx M (shiftCtx d Δ))).inv) ≫
          ((((M.actMul d c).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M d Γ).hom) ≫
              Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A)) (interpCtx M Γ)) ⊗ₘ
            (ctxShiftIso M d Δ).hom) ≫
          Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A) ⊗ interpCtx M Γ)
            (interpCtx M Δ)
        = ((M.actMul d c).inv.app (interpTy M A) ⊗ₘ
            ((eqToHom (congrArg (interpCtx M) (shiftCtx_append d Γ Δ)) ≫
              (interpCtxAppendIso M (shiftCtx d Γ) (shiftCtx d Δ)).hom) ≫
              ((ctxShiftIso M d Γ).hom ⊗ₘ (ctxShiftIso M d Δ).hom))) ≫
          ((α_ ((M.act d).obj ((M.act c).obj (interpTy M A))) ((M.act d).obj (interpCtx M Γ))
              ((M.act d).obj (interpCtx M Δ))).inv ≫
            (Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A)) (interpCtx M Γ) ▷
              (M.act d).obj (interpCtx M Δ)) ≫
            Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A) ⊗ interpCtx M Γ)
              (interpCtx M Δ)) := by
          simp only [Category.assoc]
          rw [← Category.assoc (α_ _ _ _).inv, hpush]
          simp only [Category.assoc]
          rw [← Category.assoc (𝟙 _ ⊗ₘ eqToHom _), tensorHom_comp_tensorHom, Category.id_comp,
            ← Category.assoc (𝟙 _ ⊗ₘ _), tensorHom_comp_tensorHom, Category.id_comp]
          simp only [Category.assoc]
      _ = ((M.actMul d c).inv.app (interpTy M A) ⊗ₘ
            (eqToHom (congrArg (interpCtx M) (shiftCtx_append d Γ Δ)) ≫
              (interpCtxAppendIso M (shiftCtx d Γ) (shiftCtx d Δ)).hom ≫
              ((ctxShiftIso M d Γ).hom ⊗ₘ (ctxShiftIso M d Δ).hom) ≫
              Functor.LaxMonoidal.μ (M.act d) (interpCtx M Γ) (interpCtx M Δ))) ≫
          Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A))
            (interpCtx M Γ ⊗ interpCtx M Δ) ≫
          (M.act d).map
            (α_ ((M.act c).obj (interpTy M A)) (interpCtx M Γ) (interpCtx M Δ)).inv := by
          rw [hassoc', ← Category.assoc (_ ⊗ₘ _), ← id_tensorHom, tensorHom_comp_tensorHom]
          simp only [Functor.comp_obj, Category.comp_id, Category.assoc]
      _ = (((M.actMul d c).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M d (Γ ++ Δ)).hom) ≫
            Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A))
              (interpCtx M (Γ ++ Δ))) ≫
          (M.act d).map
            ((𝟙 ((M.act c).obj (interpTy M A)) ⊗ₘ (interpCtxAppendIso M Γ Δ).hom) ≫
              (α_ ((M.act c).obj (interpTy M A)) (interpCtx M Γ) (interpCtx M Δ)).inv) := by
          rw [ih, ← Category.comp_id ((M.actMul d c).inv.app (interpTy M A)),
            ← tensorHom_comp_tensorHom]
          simp only [Category.assoc, Category.comp_id, (M.act d).map_comp, id_tensorHom,
            Functor.comp_obj]
          congr 1
          rw [← Category.assoc (_ ◁ _), Functor.LaxMonoidal.μ_natural_right, Category.assoc]

end Papers.arxiv_2510_03130
