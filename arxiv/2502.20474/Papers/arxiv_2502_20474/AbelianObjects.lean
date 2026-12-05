module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Hoefnagel, Zurab Janelidze,
   "Abelian objects in categories with normal projections", arXiv:2502.20474,
   https://arxiv.org/abs/2502.20474. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
public import Mathlib.CategoryTheory.Monoidal.Grp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Papers.arxiv_2502_20474.NormalProjections

/-!
# Abelian Objects in Categories with Normal Projections

Formalizes the main theorem and internal-subtraction characterization of Michael Hoefnagel and
Zurab Janelidze, *Abelian objects in categories with normal projections* (`arXiv:2502.20474`):
any pointed category with finite products and normal projections has a subtractive theory of
abelian objects, i.e., satisfies properties `(A1)`, `(A2)`, and `(A3)`.

## Main declarations
- `Papers.arxiv_2502_20474.IsSubtraction`: internal subtraction `s : X ⊗ X ⟶ X` satisfying
  `s(x, x) = 0` and `s(x, 0) = x`.
- `Papers.arxiv_2502_20474.IsSubtractionHom`: subtraction-preserving morphism.
- `Papers.arxiv_2502_20474.PropertyA1`, `Papers.arxiv_2502_20474.PropertyA2`,
  `Papers.arxiv_2502_20474.PropertyA3`,
  `Papers.arxiv_2502_20474.HasSubtractiveAbelianTheory`: the three properties of simply behaved
  internal subtractions and internal abelian groups.
- `Papers.arxiv_2502_20474.addGrpObjOfSubtractionEq`,
  `Papers.arxiv_2502_20474.isSubtraction_of_group_iff`: equivalence between the group
  subtraction law `s(s(x, z), s(y, z)) = s(x, y)` and being the subtraction of an internal group.
- `Papers.arxiv_2502_20474.PropertyA1.hasSubtractiveAbelianTheory`: `(A1)` implies `(A2)` and
  `(A3)`.
- `Papers.arxiv_2502_20474.HasNormalProjections.hasSubtractiveAbelianTheory`,
  `Papers.arxiv_2502_20474.hasSubtractiveAbelianTheory_of_hasFiniteProducts`,
  `Papers.arxiv_2502_20474.hasSubtractiveAbelianTheory_of_hasBinaryProducts`: every pointed
  category with finite products (or binary products) and normal projections has a subtractive theory
  of abelian objects.
- `Papers.arxiv_2502_20474.IsAbelianObject`,
  `Papers.arxiv_2502_20474.isAbelianObject_iff_exists_isSubtraction`: equivalence between objects
  admitting an internal abelian group structure and objects admitting an internal subtraction.

## Source correspondence
- Introduction & Section 2 (`main.tex`, lines 59-70, 149-157) ↔
  `IsSubtraction`, `IsSubtractionHom`, `PropertyA1`, `PropertyA2`, `PropertyA3`,
  `HasSubtractiveAbelianTheory`, `PropertyA1.hasSubtractiveAbelianTheory`, `IsAbelianObject`.
- Subtraction-group law (`main.tex`, lines 163-168, citing Janelidze 2006) ↔
  `addGrpObjOfSubtractionEq`, `isSubtraction_of_group_iff`.
- Theorem 2.1 (`main.tex`, lines 158-178) ↔
  `HasNormalProjections.subtraction_law`, `HasNormalProjections.propertyA1`,
  `HasNormalProjections.hasSubtractiveAbelianTheory`,
  `hasSubtractiveAbelianTheory_of_hasFiniteProducts`.

## Formalization Notes
None for Section 2.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

namespace Papers.arxiv_2502_20474

universe v u

section CartesianZero

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [CartesianMonoidalCategory.{v} C]

/-- In a category with zero morphisms and a cartesian monoidal structure, the terminal tensor unit
`𝟙_ C` is a zero object. -/
theorem isZero_tensorUnit : IsZero (𝟙_ C) where
  unique_to X := ⟨{ default := 0, uniq := fun f ↦ (by
    have h0 : 𝟙 (𝟙_ C) = (0 : 𝟙_ C ⟶ 𝟙_ C) := toUnit_unique _ _
    rw [← Category.id_comp f, h0, Limits.zero_comp]) }⟩
  unique_from X := ⟨{ default := toUnit X, uniq := fun f ↦ toUnit_unique _ _ }⟩

/-- In a category with zero morphisms and a cartesian monoidal structure, `AddMonObj.zero` equals
the zero morphism `0 : 𝟙_ C ⟶ X`. -/
theorem addMonObj_zero_eq_zero (X : C) [AddMonObj X] : AddMonObj.zero (X := X) = 0 :=
  isZero_tensorUnit.eq_of_src _ _

/-- Composing `toUnit A` with `AddMonObj.zero` yields `0 : A ⟶ X`. -/
private theorem comp_addMonObj_zero {A X : C} [AddMonObj X] :
    toUnit A ≫ AddMonObj.zero = (0 : A ⟶ X) := by
  rw [addMonObj_zero_eq_zero, Limits.comp_zero]

end CartesianZero

section CartesianSubtractions

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory.{v} C]

private noncomputable def tensorIsoProd (A B : C) : A ⊗ B ≅ A ⨯ B :=
  (tensorProductIsBinaryProduct A B).conePointUniqueUpToIso (limit.isLimit (Limits.pair A B))

private theorem tensorIsoProd_hom_fst (A B : C) :
    (tensorIsoProd A B).hom ≫ prod.fst = fst A B :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk WalkingPair.left)

private theorem tensorIsoProd_hom_snd (A B : C) :
    (tensorIsoProd A B).hom ≫ prod.snd = snd A B :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk WalkingPair.right)

private theorem tensorIsoProd_inv_fst (A B : C) :
    (tensorIsoProd A B).inv ≫ fst A B = prod.fst := by
  rw [← tensorIsoProd_hom_fst, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private theorem tensorIsoProd_inv_snd (A B : C) :
    (tensorIsoProd A B).inv ≫ snd A B = prod.snd := by
  rw [← tensorIsoProd_hom_snd, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private theorem lift_comp_tensorIsoProd_hom {U A B : C} (a : U ⟶ A) (b : U ⟶ B) :
    lift a b ≫ (tensorIsoProd A B).hom = prod.lift a b := by
  apply prod.hom_ext
  · rw [Category.assoc, tensorIsoProd_hom_fst, lift_fst, prod.lift_fst]
  · rw [Category.assoc, tensorIsoProd_hom_snd, lift_snd, prod.lift_snd]

private theorem prodLift_comp_tensorIsoProd_inv {U A B : C} (a : U ⟶ A) (b : U ⟶ B) :
    prod.lift a b ≫ (tensorIsoProd A B).inv = lift a b := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, tensorIsoProd_inv_fst, prod.lift_fst, lift_fst]
  · rw [Category.assoc, tensorIsoProd_inv_snd, prod.lift_snd, lift_snd]

/-- Equivalence between `HasNormalProjections C` and the cartesian-product generalized-element
implication `lift a 0 ≫ f = 0 → lift a b ≫ f = lift 0 b ≫ f`. -/
theorem hasNormalProjections_iff_cartesian_eqnC [HasZeroMorphisms C] :
    HasNormalProjections C ↔
      ∀ ⦃A B Z U : C⦄ (f : A ⊗ B ⟶ Z) (a : U ⟶ A) (b : U ⟶ B),
        lift a 0 ≫ f = 0 → lift a b ≫ f = lift 0 b ≫ f := by
  rw [hasNormalProjections_iff_eqnC]
  constructor
  · intro h A B Z U f a b hf
    have hf' : prod.lift a 0 ≫ ((tensorIsoProd A B).inv ≫ f) = 0 := by
      rw [← Category.assoc, prodLift_comp_tensorIsoProd_inv, hf]
    have hc := h ((tensorIsoProd A B).inv ≫ f) a b hf'
    simpa [← Category.assoc, prodLift_comp_tensorIsoProd_inv] using hc
  · intro h A B Z U f a b hf
    have hf' : lift a 0 ≫ ((tensorIsoProd A B).hom ≫ f) = 0 := by
      rw [← Category.assoc, lift_comp_tensorIsoProd_hom, hf]
    have hc := h ((tensorIsoProd A B).hom ≫ f) a b hf'
    simpa [← Category.assoc, lift_comp_tensorIsoProd_hom] using hc

/-- A morphism `f : X ⟶ X'` is homomorphic with respect to binary operations `s` on `X` and `s'`
on `X'` if `s ≫ f = (f ⊗ₘ f) ≫ s'`. -/
def IsSubtractionHom {X X' : C} (s : X ⊗ X ⟶ X) (s' : X' ⊗ X' ⟶ X') (f : X ⟶ X') : Prop :=
  s ≫ f = (f ⊗ₘ f) ≫ s'

/-- Definitional unfolding of `IsSubtractionHom`. -/
@[simp, grind =]
theorem isSubtractionHom_iff {X X' : C} (s : X ⊗ X ⟶ X) (s' : X' ⊗ X' ⟶ X') (f : X ⟶ X') :
    IsSubtractionHom s s' f ↔ s ≫ f = (f ⊗ₘ f) ≫ s' :=
  Iff.rfl

/-- Generalized-element characterization of `IsSubtractionHom`. -/
theorem isSubtractionHom_iff_elem {X X' : C} (s : X ⊗ X ⟶ X) (s' : X' ⊗ X' ⟶ X') (f : X ⟶ X') :
    IsSubtractionHom s s' f ↔
      ∀ ⦃U : C⦄ (x y : U ⟶ X), lift x y ≫ s ≫ f = lift (x ≫ f) (y ≫ f) ≫ s' := by
  constructor
  · intro h U x y
    rw [h, ← Category.assoc, lift_map]
  · intro h
    simpa using h (fst X X) (snd X X)

/-- Product operation `(x₁, y₁), (x₂, y₂) ↦ (s(x₁, x₂), s'(y₁, y₂))` on `X ⊗ Y`. -/
@[expose] noncomputable def prodSubtraction {X Y : C} (s : X ⊗ X ⟶ X) (s' : Y ⊗ Y ⟶ Y) :
    (X ⊗ Y) ⊗ (X ⊗ Y) ⟶ X ⊗ Y :=
  lift (lift (fst _ _ ≫ fst X Y) (snd _ _ ≫ fst X Y) ≫ s)
    (lift (fst _ _ ≫ snd X Y) (snd _ _ ≫ snd X Y) ≫ s')

/-- Definitional unfolding of `prodSubtraction`. -/
theorem prodSubtraction_def {X Y : C} (s : X ⊗ X ⟶ X) (s' : Y ⊗ Y ⟶ Y) :
    prodSubtraction s s' =
      lift (lift (fst _ _ ≫ fst X Y) (snd _ _ ≫ fst X Y) ≫ s)
        (lift (fst _ _ ≫ snd X Y) (snd _ _ ≫ snd X Y) ≫ s') :=
  rfl

/-- Evaluation of `prodSubtraction` on generalized elements of `X ⊗ Y`. -/
@[simp, grind =]
theorem lift_prodSubtraction {U X Y : C} (s : X ⊗ X ⟶ X) (s' : Y ⊗ Y ⟶ Y)
    (x₁ x₂ : U ⟶ X) (y₁ y₂ : U ⟶ Y) :
    lift (lift x₁ y₁) (lift x₂ y₂) ≫ prodSubtraction s s' =
      lift (lift x₁ x₂ ≫ s) (lift y₁ y₂ ≫ s') := by
  rw [prodSubtraction_def, comp_lift]
  congr 1 <;> simp only [← Category.assoc, comp_lift, lift_fst, lift_snd]

/-- The canonical internal subtraction `(x, y) ↦ x + (-y)` induced by an `AddGrpObj X`. -/
@[expose] noncomputable def addGrpSubtraction (X : C) [AddGrpObj X] : X ⊗ X ⟶ X :=
  lift (fst X X) (snd X X ≫ AddGrpObj.neg) ≫ AddMonObj.add

/-- Definitional unfolding of `addGrpSubtraction`. -/
theorem addGrpSubtraction_def (X : C) [AddGrpObj X] :
    addGrpSubtraction X = lift (fst X X) (snd X X ≫ AddGrpObj.neg) ≫ AddMonObj.add :=
  rfl

/-- Evaluation of `addGrpSubtraction` on generalized elements. -/
@[simp, grind =]
theorem lift_addGrpSubtraction {U X : C} [AddGrpObj X] (x y : U ⟶ X) :
    lift x y ≫ addGrpSubtraction X = lift x (y ≫ AddGrpObj.neg) ≫ AddMonObj.add := by
  simp [addGrpSubtraction_def, ← Category.assoc]

/-- Every internal group subtraction satisfies the law `s(s(x, z), s(y, z)) = s(x, y)`. -/
theorem lift_addGrpSubtraction_cancel {U X : C} [AddGrpObj X] (x y z : U ⟶ X) :
    lift (lift x z ≫ addGrpSubtraction X) (lift y z ≫ addGrpSubtraction X) ≫
        addGrpSubtraction X =
      lift x y ≫ addGrpSubtraction X := by
  let _ : AddGroup (U ⟶ X) := CategoryTheory.Hom.addGroup
  simp only [lift_addGrpSubtraction]
  change (x + (-z)) + (-(y + (-z))) = x + (-y)
  rw [neg_add_rev, neg_neg, add_assoc, ← add_assoc (-z) z (-y), neg_add_cancel, zero_add]

private theorem isCommAddMonObj_of_neg_isAddMonHom [BraidedCategory.{v} C]
    {X : C} [AddGrpObj X] (hneg : IsAddMonHom (AddGrpObj.neg : X ⟶ X)) :
    IsCommAddMonObj X where
  add_comm := by
    have hmul :
        (AddGrpObj.neg ⊗ₘ AddGrpObj.neg) ≫ AddMonObj.add =
          (β_ X X).hom ≫ AddMonObj.add ≫ AddGrpObj.neg :=
      AddGrpObj.tensorHom_neg_neg_add X
    have hhom : AddMonObj.add ≫ AddGrpObj.neg = (AddGrpObj.neg ⊗ₘ AddGrpObj.neg) ≫ AddMonObj.add :=
      IsAddMonHom.add_hom (AddGrpObj.neg : X ⟶ X)
    have hcomm_neg :
        (AddGrpObj.neg ⊗ₘ AddGrpObj.neg) ≫ (β_ X X).hom ≫ AddMonObj.add =
          (AddGrpObj.neg ⊗ₘ AddGrpObj.neg) ≫ AddMonObj.add := by
      calc (AddGrpObj.neg ⊗ₘ AddGrpObj.neg) ≫ (β_ X X).hom ≫ AddMonObj.add
          = (β_ X X).hom ≫ (AddGrpObj.neg ⊗ₘ AddGrpObj.neg) ≫ AddMonObj.add := by
              rw [← BraidedCategory.braiding_naturality_assoc]
        _ = (β_ X X).hom ≫ AddMonObj.add ≫ AddGrpObj.neg := by rw [hhom]
        _ = (AddGrpObj.neg ⊗ₘ AddGrpObj.neg) ≫ AddMonObj.add := hmul.symm
    have hepi : IsIso ((AddGrpObj.neg : X ⟶ X) ⊗ₘ (AddGrpObj.neg : X ⟶ X)) := by
      have : IsIso (AddGrpObj.neg (X := X)) := inferInstance
      infer_instance
    exact (cancel_epi ((AddGrpObj.neg : X ⟶ X) ⊗ₘ (AddGrpObj.neg : X ⟶ X))).mp hcomm_neg

end CartesianSubtractions

section Subtractions

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [CartesianMonoidalCategory.{v} C]

/-- A morphism `s : X ⊗ X ⟶ X` is an internal *subtraction* on `X` if `s(x, x) = 0` and
`s(x, 0) = x`. -/
def IsSubtraction {X : C} (s : X ⊗ X ⟶ X) : Prop :=
  lift (𝟙 X) (𝟙 X) ≫ s = 0 ∧ lift (𝟙 X) 0 ≫ s = 𝟙 X

/-- Definitional unfolding of `IsSubtraction`. -/
@[simp, grind =]
theorem isSubtraction_iff {X : C} (s : X ⊗ X ⟶ X) :
    IsSubtraction s ↔ lift (𝟙 X) (𝟙 X) ≫ s = 0 ∧ lift (𝟙 X) 0 ≫ s = 𝟙 X :=
  Iff.rfl

/-- Generalized-element characterization of `IsSubtraction`: `s(x, x) = 0` and `s(x, 0) = x` for
all generalized elements `x : U ⟶ X`. -/
theorem isSubtraction_iff_elem {X : C} (s : X ⊗ X ⟶ X) :
    IsSubtraction s ↔ ∀ ⦃U : C⦄ (x : U ⟶ X), lift x x ≫ s = 0 ∧ lift x 0 ≫ s = x := by
  constructor
  · intro h U x
    constructor
    · calc lift x x ≫ s = x ≫ lift (𝟙 X) (𝟙 X) ≫ s := by simp [← Category.assoc]
        _ = 0 := by rw [h.1, Limits.comp_zero]
    · calc lift x 0 ≫ s = x ≫ lift (𝟙 X) 0 ≫ s := by simp [← Category.assoc]
        _ = x := by rw [h.2, Category.comp_id]
  · intro h
    simpa using h (𝟙 X)

/-- For an internal subtraction `s`, `lift x x ≫ s = 0`. -/
theorem IsSubtraction.self_sub {X U : C} {s : X ⊗ X ⟶ X} (hs : IsSubtraction s) (x : U ⟶ X) :
    lift x x ≫ s = 0 :=
  ((isSubtraction_iff_elem s).mp hs x).1

/-- For an internal subtraction `s`, `lift x 0 ≫ s = x`. -/
theorem IsSubtraction.sub_zero {X U : C} {s : X ⊗ X ⟶ X} (hs : IsSubtraction s) (x : U ⟶ X) :
    lift x 0 ≫ s = x :=
  ((isSubtraction_iff_elem s).mp hs x).2

/-- The product of two internal subtractions is an internal subtraction. -/
theorem IsSubtraction.prod {X Y : C} {s : X ⊗ X ⟶ X} {s' : Y ⊗ Y ⟶ Y}
    (hs : IsSubtraction s) (hs' : IsSubtraction s') :
    IsSubtraction (prodSubtraction s s') := by
  rw [isSubtraction_iff_elem]
  intro U xy
  let x := xy ≫ fst X Y
  let y := xy ≫ snd X Y
  have hxy : xy = lift x y := by simp [x, y]
  rw [hxy]
  constructor
  · rw [lift_prodSubtraction, hs.self_sub x, hs'.self_sub y]
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · have hzero : (0 : U ⟶ X ⊗ Y) = lift 0 0 := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hzero, lift_prodSubtraction, hs.sub_zero x, hs'.sub_zero y]

/-- The subtraction associated to any `AddGrpObj X` is an internal subtraction. -/
theorem isSubtraction_addGrpSubtraction (X : C) [AddGrpObj X] :
    IsSubtraction (addGrpSubtraction X) := by
  rw [isSubtraction_iff_elem]
  intro U x
  constructor
  · rw [lift_addGrpSubtraction, AddGrpObj.lift_comp_neg_right, comp_addMonObj_zero]
  · rw [lift_addGrpSubtraction, Limits.zero_comp, ← comp_addMonObj_zero (A := U) (X := X),
      AddMonObj.lift_comp_zero_right]

private theorem addGrpSubtraction_eq_iff_add {U X : C} [AddGrpObj X] (x y : U ⟶ X) :
    lift (lift x y ≫ addGrpSubtraction X) y ≫ AddMonObj.add = x := by
  rw [lift_addGrpSubtraction, AddMonObj.lift_lift_assoc, AddGrpObj.lift_comp_neg_left,
    comp_addMonObj_zero, ← comp_addMonObj_zero (A := U) (X := X), AddMonObj.lift_comp_zero_right]

/-- In any `AddGrpObj`, the induced subtraction satisfies `s(u, v) = 0 → u = v`. -/
theorem eq_of_lift_addGrpSubtraction_eq_zero {U X : C} [AddGrpObj X] {u v : U ⟶ X}
    (h : lift u v ≫ addGrpSubtraction X = 0) : u = v := by
  calc u = lift (lift u v ≫ addGrpSubtraction X) v ≫ AddMonObj.add :=
        (addGrpSubtraction_eq_iff_add u v).symm
    _ = lift 0 v ≫ AddMonObj.add := by rw [h]
    _ = v := by
        rw [← comp_addMonObj_zero (A := U) (X := X), AddMonObj.lift_comp_zero_left]

/-- A morphism `f : X ⟶ X'` between `AddGrpObj` structures is a homomorphism of additive monoid
objects if and only if it is homomorphic with respect to their induced subtractions. -/
theorem isAddMonHom_iff_isSubtractionHom {X X' : C} [AddGrpObj X] [AddGrpObj X'] (f : X ⟶ X') :
    IsAddMonHom f ↔ IsSubtractionHom (addGrpSubtraction X) (addGrpSubtraction X') f := by
  constructor
  · intro hf
    rw [isSubtractionHom_iff_elem]
    intro U x y
    calc lift x y ≫ addGrpSubtraction X ≫ f
        = (lift x (y ≫ AddGrpObj.neg) ≫ AddMonObj.add) ≫ f := by
            rw [← Category.assoc, lift_addGrpSubtraction]
      _ = lift x (y ≫ AddGrpObj.neg) ≫ (f ⊗ₘ f) ≫ AddMonObj.add := by
            rw [Category.assoc, IsAddMonHom.add_hom]
      _ = lift (x ≫ f) (y ≫ AddGrpObj.neg ≫ f) ≫ AddMonObj.add := by
            simp only [← Category.assoc, lift_map]
      _ = lift (x ≫ f) ((y ≫ f) ≫ AddGrpObj.neg) ≫ AddMonObj.add := by
            rw [AddGrpObj.neg_hom, Category.assoc]
      _ = lift (x ≫ f) (y ≫ f) ≫ addGrpSubtraction X' := by
            rw [lift_addGrpSubtraction]
  · intro hf
    have hzero : AddMonObj.zero ≫ f = (AddMonObj.zero : 𝟙_ C ⟶ X') := by
      rw [addMonObj_zero_eq_zero, addMonObj_zero_eq_zero, Limits.zero_comp]
    have hneg : AddGrpObj.neg ≫ f = f ≫ AddGrpObj.neg := by
      have h0 : AddGrpObj.neg (X := X) = lift 0 (𝟙 X) ≫ addGrpSubtraction X := by
        rw [lift_addGrpSubtraction, Category.id_comp,
          ← comp_addMonObj_zero (A := X) (X := X), AddMonObj.lift_comp_zero_left]
      have h0' : f ≫ AddGrpObj.neg (X := X') = lift 0 f ≫ addGrpSubtraction X' := by
        rw [lift_addGrpSubtraction, ← comp_addMonObj_zero (A := X) (X := X'),
          AddMonObj.lift_comp_zero_left]
      rw [h0, Category.assoc, (isSubtractionHom_iff_elem _ _ _).mp hf 0 (𝟙 X),
        Limits.zero_comp, Category.id_comp, ← h0']
    refine ⟨hzero, ?_⟩
    have hadd_eq :
        AddMonObj.add (X := X) =
          lift (fst X X) (snd X X ≫ AddGrpObj.neg) ≫ addGrpSubtraction X := by
      rw [lift_addGrpSubtraction, Category.assoc, AddGrpObj.neg_comp_neg, Category.comp_id,
        lift_fst_snd, Category.id_comp]
    have hadd_eq' :
        AddMonObj.add (X := X') =
          lift (fst X' X') (snd X' X' ≫ AddGrpObj.neg) ≫ addGrpSubtraction X' := by
      rw [lift_addGrpSubtraction, Category.assoc, AddGrpObj.neg_comp_neg, Category.comp_id,
        lift_fst_snd, Category.id_comp]
    calc AddMonObj.add ≫ f
        = lift (fst X X) (snd X X ≫ AddGrpObj.neg) ≫ addGrpSubtraction X ≫ f := by
            rw [hadd_eq, Category.assoc]
      _ = lift (fst X X ≫ f) ((snd X X ≫ AddGrpObj.neg) ≫ f) ≫ addGrpSubtraction X' :=
            (isSubtractionHom_iff_elem _ _ _).mp hf _ _
      _ = lift (fst X X ≫ f) ((snd X X ≫ f) ≫ AddGrpObj.neg) ≫ addGrpSubtraction X' := by
            rw [Category.assoc, hneg, Category.assoc]
      _ = (f ⊗ₘ f) ≫ lift (fst X' X') (snd X' X' ≫ AddGrpObj.neg) ≫ addGrpSubtraction X' := by
            simp only [← Category.assoc, comp_lift, tensorHom_fst, tensorHom_snd]
      _ = (f ⊗ₘ f) ≫ AddMonObj.add := by rw [← hadd_eq']

end Subtractions

section SubtractionGroups

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [CartesianMonoidalCategory.{v} C]

private theorem neg_neg_of_law {X U : C} {s : X ⊗ X ⟶ X} (hs : IsSubtraction s)
    (hlaw : ∀ ⦃W : C⦄ (x y z : W ⟶ X),
      lift (lift x z ≫ s) (lift y z ≫ s) ≫ s = lift x y ≫ s)
    (y : U ⟶ X) :
    lift 0 (lift 0 y ≫ s) ≫ s = y := by
  calc lift 0 (lift 0 y ≫ s) ≫ s
      = lift (lift y y ≫ s) (lift 0 y ≫ s) ≫ s := by rw [hs.self_sub y]
    _ = lift y 0 ≫ s := hlaw y 0 y
    _ = y := hs.sub_zero y

private theorem add_cancel_of_law {X U : C} {s : X ⊗ X ⟶ X} (hs : IsSubtraction s)
    (hlaw : ∀ ⦃W : C⦄ (x y z : W ⟶ X),
      lift (lift x z ≫ s) (lift y z ≫ s) ≫ s = lift x y ≫ s)
    (x y : U ⟶ X) :
    lift (lift x (lift 0 y ≫ s) ≫ s) y ≫ s = x := by
  calc lift (lift x (lift 0 y ≫ s) ≫ s) y ≫ s
      = lift (lift x (lift 0 y ≫ s) ≫ s) (lift 0 (lift 0 y ≫ s) ≫ s) ≫ s := by
          rw [neg_neg_of_law hs hlaw y]
    _ = lift x 0 ≫ s := hlaw x 0 (lift 0 y ≫ s)
    _ = x := hs.sub_zero x

private theorem neg_add_rev_of_law {X U : C} {s : X ⊗ X ⟶ X} (hs : IsSubtraction s)
    (hlaw : ∀ ⦃W : C⦄ (x y z : W ⟶ X),
      lift (lift x z ≫ s) (lift y z ≫ s) ≫ s = lift x y ≫ s)
    (x y : U ⟶ X) :
    lift 0 (lift x (lift 0 y ≫ s) ≫ s) ≫ s = lift (lift 0 y ≫ s) x ≫ s := by
  let a := lift x (lift 0 y ≫ s) ≫ s
  calc lift 0 a ≫ s
      = lift (lift 0 y ≫ s) (lift a y ≫ s) ≫ s := (hlaw 0 a y).symm
    _ = lift (lift 0 y ≫ s) x ≫ s := by rw [add_cancel_of_law hs hlaw x y]

private theorem add_assoc_of_law {X U : C} {s : X ⊗ X ⟶ X} (hs : IsSubtraction s)
    (hlaw : ∀ ⦃W : C⦄ (x y z : W ⟶ X),
      lift (lift x z ≫ s) (lift y z ≫ s) ≫ s = lift x y ≫ s)
    (x y z : U ⟶ X) :
    lift (lift x (lift 0 y ≫ s) ≫ s) (lift 0 z ≫ s) ≫ s =
      lift x (lift 0 (lift y (lift 0 z ≫ s) ≫ s) ≫ s) ≫ s := by
  have hmid :
      lift (lift (lift 0 z ≫ s) y ≫ s) (lift 0 y ≫ s) ≫ s = lift 0 z ≫ s := by
    have h1 := add_cancel_of_law hs hlaw (lift 0 z ≫ s) (lift 0 y ≫ s)
    rwa [neg_neg_of_law hs hlaw y] at h1
  calc lift (lift x (lift 0 y ≫ s) ≫ s) (lift 0 z ≫ s) ≫ s
      = lift (lift x (lift 0 y ≫ s) ≫ s)
          (lift (lift (lift 0 z ≫ s) y ≫ s) (lift 0 y ≫ s) ≫ s) ≫ s := by rw [hmid]
    _ = lift x (lift (lift 0 z ≫ s) y ≫ s) ≫ s := hlaw x _ (lift 0 y ≫ s)
    _ = lift x (lift 0 (lift y (lift 0 z ≫ s) ≫ s) ≫ s) ≫ s := by
        rw [neg_add_rev_of_law hs hlaw y z]

/-- An internal subtraction satisfying `s(s(x, z), s(y, z)) = s(x, y)` defines an internal
additive group structure `AddGrpObj X` with `neg = s(0, -)` and `add = s(-, s(0, -))`. -/
@[instance_reducible]
noncomputable def addGrpObjOfSubtractionEq {X : C} (s : X ⊗ X ⟶ X) (hs : IsSubtraction s)
    (hlaw : ∀ ⦃W : C⦄ (x y z : W ⟶ X),
      lift (lift x z ≫ s) (lift y z ≫ s) ≫ s = lift x y ≫ s) :
    AddGrpObj X where
  zero := 0
  add := lift (fst X X) (lift 0 (snd X X) ≫ s) ≫ s
  neg := lift 0 (𝟙 X) ≫ s
  zero_add := by
    rw [leftUnitor_hom]
    have hfst : (0 : 𝟙_ C ⟶ X) ▷ X ≫ fst X X = 0 := by
      rw [whiskerRight_fst, Limits.comp_zero]
    have hsnd : (0 : 𝟙_ C ⟶ X) ▷ X ≫ snd X X = snd (𝟙_ C) X := whiskerRight_snd _ _
    calc (0 : 𝟙_ C ⟶ X) ▷ X ≫ lift (fst X X) (lift 0 (snd X X) ≫ s) ≫ s
        = lift 0 (lift 0 (snd (𝟙_ C) X) ≫ s) ≫ s := by
            simp only [← Category.assoc, comp_lift, hfst, hsnd, Limits.comp_zero]
      _ = snd (𝟙_ C) X := neg_neg_of_law hs hlaw (snd (𝟙_ C) X)
  add_zero := by
    rw [rightUnitor_hom]
    have hfst : X ◁ (0 : 𝟙_ C ⟶ X) ≫ fst X X = fst X (𝟙_ C) := whiskerLeft_fst _ _
    have hsnd : X ◁ (0 : 𝟙_ C ⟶ X) ≫ snd X X = 0 := by
      rw [whiskerLeft_snd, Limits.comp_zero]
    have h00 : lift (0 : X ⊗ 𝟙_ C ⟶ X) 0 ≫ s = 0 := hs.self_sub 0
    calc X ◁ (0 : 𝟙_ C ⟶ X) ≫ lift (fst X X) (lift 0 (snd X X) ≫ s) ≫ s
        = lift (fst X (𝟙_ C)) 0 ≫ s := by
            simp only [← Category.assoc, comp_lift, hfst, hsnd, Limits.comp_zero, h00]
      _ = fst X (𝟙_ C) := hs.sub_zero (fst X (𝟙_ C))
  add_assoc := by
    let x₁ := fst (X ⊗ X) X ≫ fst X X
    let x₂ := fst (X ⊗ X) X ≫ snd X X
    let x₃ := snd (X ⊗ X) X
    have hleft_fst : (lift (fst X X) (lift 0 (snd X X) ≫ s) ≫ s) ▷ X ≫ fst X X =
        lift x₁ (lift 0 x₂ ≫ s) ≫ s := by
      simp only [whiskerRight_fst, ← Category.assoc, comp_lift, Limits.comp_zero, x₁, x₂]
    have hleft_snd : (lift (fst X X) (lift 0 (snd X X) ≫ s) ≫ s) ▷ X ≫ snd X X = x₃ := by
      simp [x₃]
    have hright_fst : (α_ X X X).hom ≫ X ◁ (lift (fst X X) (lift 0 (snd X X) ≫ s) ≫ s) ≫
        fst X X = x₁ := by
      simp [x₁]
    have hright_snd : (α_ X X X).hom ≫ X ◁ (lift (fst X X) (lift 0 (snd X X) ≫ s) ≫ s) ≫
        snd X X = lift x₂ (lift 0 x₃ ≫ s) ≫ s := by
      rw [whiskerLeft_snd, ← Category.assoc]
      simp only [← Category.assoc, comp_lift, Limits.comp_zero, x₂, x₃]
      simp only [Category.assoc, associator_hom_snd_fst, associator_hom_snd_snd]
    have hL : (lift (fst X X) (lift 0 (snd X X) ≫ s) ≫ s) ▷ X ≫
        lift (fst X X) (lift 0 (snd X X) ≫ s) ≫ s =
        lift (lift x₁ (lift 0 x₂ ≫ s) ≫ s) (lift 0 x₃ ≫ s) ≫ s := by
      rw [← Category.assoc, comp_lift, hleft_fst, ← Category.assoc, comp_lift, Limits.comp_zero,
        hleft_snd]
    have hR : (α_ X X X).hom ≫ X ◁ (lift (fst X X) (lift 0 (snd X X) ≫ s) ≫ s) ≫
        lift (fst X X) (lift 0 (snd X X) ≫ s) ≫ s =
        lift x₁ (lift 0 (lift x₂ (lift 0 x₃ ≫ s) ≫ s) ≫ s) ≫ s := by
      calc (α_ X X X).hom ≫ X ◁ (lift (fst X X) (lift 0 (snd X X) ≫ s) ≫ s) ≫
            lift (fst X X) (lift 0 (snd X X) ≫ s) ≫ s
          = ((α_ X X X).hom ≫ X ◁ (lift (fst X X) (lift 0 (snd X X) ≫ s) ≫ s)) ≫
              lift (fst X X) (lift 0 (snd X X) ≫ s) ≫ s := by rw [← Category.assoc]
        _ = lift x₁ (((α_ X X X).hom ≫ X ◁ (lift (fst X X) (lift 0 (snd X X) ≫ s) ≫ s)) ≫
              lift 0 (snd X X) ≫ s) ≫ s := by
            rw [← Category.assoc, comp_lift, Category.assoc, hright_fst]
        _ = lift x₁ (lift 0 (lift x₂ (lift 0 x₃ ≫ s) ≫ s) ≫ s) ≫ s := by
            rw [← Category.assoc _ (lift 0 (snd X X)) s, comp_lift, Limits.comp_zero,
              Category.assoc, hright_snd]
    rw [hL, hR]
    exact add_assoc_of_law hs hlaw x₁ x₂ x₃
  left_neg := by
    rw [toUnit_unique (toUnit X) 0, Limits.zero_comp]
    have hstep : lift (lift 0 (𝟙 X) ≫ s) (𝟙 X) ≫
        lift (fst X X) (lift 0 (snd X X) ≫ s) ≫ s =
        lift (lift 0 (𝟙 X) ≫ s) (lift 0 (𝟙 X) ≫ s) ≫ s := by
      simp only [← Category.assoc, comp_lift, lift_fst, lift_snd, Limits.comp_zero]
    rw [hstep, hs.self_sub _]
  right_neg := by
    rw [toUnit_unique (toUnit X) 0, Limits.zero_comp]
    have hneg_neg : (lift 0 (𝟙 X) ≫ s) ≫ lift 0 (𝟙 X) ≫ s = 𝟙 X := by
      simpa only [← Category.assoc, comp_lift, Limits.comp_zero, Category.comp_id] using
        neg_neg_of_law hs hlaw (𝟙 X)
    calc lift (𝟙 X) (lift 0 (𝟙 X) ≫ s) ≫
            lift (fst X X) (lift 0 (snd X X) ≫ s) ≫ s
        = lift (𝟙 X) ((lift 0 (𝟙 X) ≫ s) ≫ lift 0 (𝟙 X) ≫ s) ≫ s := by
            simp only [← Category.assoc, comp_lift, lift_fst, lift_snd, Limits.comp_zero,
              Category.comp_id]
      _ = lift (𝟙 X) (𝟙 X) ≫ s := by rw [hneg_neg]
      _ = 0 := hs.1

/-- The subtraction associated to `addGrpObjOfSubtractionEq` recovers `s`. -/
@[simp]
theorem addGrpSubtraction_addGrpObjOfSubtractionEq {X : C} (s : X ⊗ X ⟶ X)
    (hs : IsSubtraction s)
    (hlaw : ∀ ⦃W : C⦄ (x y z : W ⟶ X),
      lift (lift x z ≫ s) (lift y z ≫ s) ≫ s = lift x y ≫ s) :
    @addGrpSubtraction _ _ _ X (addGrpObjOfSubtractionEq s hs hlaw) = s := by
  let G := addGrpObjOfSubtractionEq s hs hlaw
  let _ := G
  change lift (fst X X) (snd X X ≫ G.neg) ≫ G.add = s
  have hneg_neg : G.neg ≫ G.neg = 𝟙 X := AddGrpObj.neg_comp_neg X
  have hsub : (snd X X ≫ G.neg) ≫ G.neg = lift 0 (snd X X ≫ G.neg) ≫ s := by
    change (snd X X ≫ G.neg) ≫ lift 0 (𝟙 X) ≫ s = _
    simp only [← Category.assoc, comp_lift, Limits.comp_zero, Category.comp_id]
  have hcomp : lift (fst X X) (snd X X ≫ G.neg) ≫ G.add =
      lift (fst X X) (snd X X ≫ G.neg ≫ G.neg) ≫ s := by
    change lift (fst X X) (snd X X ≫ G.neg) ≫
        lift (fst X X) (lift 0 (snd X X) ≫ s) ≫ s = _
    simp only [← Category.assoc, comp_lift, lift_fst, lift_snd, Limits.comp_zero, ← hsub]
  rw [hcomp, hneg_neg, Category.comp_id, lift_fst_snd, Category.id_comp]

/-- An internal subtraction `s : X ⊗ X ⟶ X` is the subtraction of an `AddGrpObj X` if and only
if it satisfies `s(s(x, z), s(y, z)) = s(x, y)`. -/
theorem isSubtraction_of_group_iff {X : C} (s : X ⊗ X ⟶ X) :
    (IsSubtraction s ∧ ∀ ⦃W : C⦄ (x y z : W ⟶ X),
      lift (lift x z ≫ s) (lift y z ≫ s) ≫ s = lift x y ≫ s) ↔
      ∃ G : AddGrpObj X, @addGrpSubtraction _ _ _ X G = s := by
  constructor
  · rintro ⟨hs, hlaw⟩
    exact ⟨addGrpObjOfSubtractionEq s hs hlaw, addGrpSubtraction_addGrpObjOfSubtractionEq s hs hlaw⟩
  · rintro ⟨G, rfl⟩
    exact ⟨isSubtraction_addGrpSubtraction X, fun _ x y z ↦ lift_addGrpSubtraction_cancel x y z⟩

end SubtractionGroups

section AbelianObjectDef

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory.{v} C]

/-- An object `X : C` is an *abelian object* if it admits an internal commutative additive group
structure (under the canonical braided structure on `C`). -/
def IsAbelianObject (X : C) : Prop :=
  let _ := BraidedCategory.ofCartesianMonoidalCategory (C := C)
  ∃ (G : AddGrpObj X), Nonempty (@IsCommAddMonObj C _ _ _ X G.toAddMonObj)

/-- Equivalence between `IsAbelianObject X` and existence of a commutative additive group
structure relative to any given `BraidedCategory C` instance. -/
theorem isAbelianObject_iff_of_braided [hB : BraidedCategory.{v} C] (X : C) :
    IsAbelianObject X ↔
      ∃ (G : AddGrpObj X), Nonempty (@IsCommAddMonObj C _ _ hB X G.toAddMonObj) := by
  have hsub : BraidedCategory.ofCartesianMonoidalCategory (C := C) = hB := Subsingleton.elim _ _
  simp only [IsAbelianObject]
  exact iff_of_eq (congrArg (fun (b : BraidedCategory C) ↦
    ∃ (G : AddGrpObj X), Nonempty (@IsCommAddMonObj C _ _ b X G.toAddMonObj)) hsub)

end AbelianObjectDef

section AbelianTheoryProperties

/-- Property `(A1)`: every morphism between objects admitting internal subtractions is homomorphic
with respect to those subtractions. -/
def PropertyA1 (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [CartesianMonoidalCategory.{v} C] : Prop :=
  ∀ ⦃X X' : C⦄ (s : X ⊗ X ⟶ X) (s' : X' ⊗ X' ⟶ X'),
    IsSubtraction s → IsSubtraction s' → ∀ (f : X ⟶ X'), IsSubtractionHom s s' f

/-- Definitional unfolding of `PropertyA1`. -/
@[simp, grind =]
theorem propertyA1_iff (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [CartesianMonoidalCategory.{v} C] :
    PropertyA1 C ↔
      ∀ ⦃X X' : C⦄ (s : X ⊗ X ⟶ X) (s' : X' ⊗ X' ⟶ X'),
        IsSubtraction s → IsSubtraction s' → ∀ (f : X ⟶ X'), IsSubtractionHom s s' f :=
  Iff.rfl

/-- Property `(A2)`: internal subtractions on an object are unique when they exist, every internal
subtraction is the subtraction of an internal abelian group structure, and internal additive group
structures on an object are unique. -/
def PropertyA2 (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [CartesianMonoidalCategory.{v} C] : Prop :=
  (∀ ⦃X : C⦄ (s₁ s₂ : X ⊗ X ⟶ X), IsSubtraction s₁ → IsSubtraction s₂ → s₁ = s₂) ∧
  (∀ ⦃X : C⦄ (s : X ⊗ X ⟶ X), IsSubtraction s →
    let _ := BraidedCategory.ofCartesianMonoidalCategory (C := C)
    ∃ (G : AddGrpObj X) (_ : @IsCommAddMonObj C _ _ _ X G.toAddMonObj),
      @addGrpSubtraction C _ _ X G = s) ∧
  (∀ ⦃X : C⦄ (G₁ G₂ : AddGrpObj X), G₁ = G₂)

/-- Definitional unfolding of `PropertyA2`. -/
@[simp, grind =]
theorem propertyA2_iff (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [CartesianMonoidalCategory.{v} C] :
    PropertyA2 C ↔
      (∀ ⦃X : C⦄ (s₁ s₂ : X ⊗ X ⟶ X), IsSubtraction s₁ → IsSubtraction s₂ → s₁ = s₂) ∧
      (∀ ⦃X : C⦄ (s : X ⊗ X ⟶ X), IsSubtraction s →
        let _ := BraidedCategory.ofCartesianMonoidalCategory (C := C)
        ∃ (G : AddGrpObj X) (_ : @IsCommAddMonObj C _ _ _ X G.toAddMonObj),
          @addGrpSubtraction C _ _ X G = s) ∧
      (∀ ⦃X : C⦄ (G₁ G₂ : AddGrpObj X), G₁ = G₂) :=
  Iff.rfl

/-- Property `(A3)`: every morphism between objects equipped with internal additive group
structures is an internal additive group homomorphism. -/
def PropertyA3 (C : Type u) [Category.{v} C] [CartesianMonoidalCategory.{v} C] : Prop :=
  ∀ ⦃X X' : C⦄ [AddGrpObj X] [AddGrpObj X'] (f : X ⟶ X'), IsAddMonHom f

/-- Definitional unfolding of `PropertyA3`. -/
@[simp, grind =]
theorem propertyA3_iff (C : Type u) [Category.{v} C] [CartesianMonoidalCategory.{v} C] :
    PropertyA3 C ↔ ∀ ⦃X X' : C⦄ [AddGrpObj X] [AddGrpObj X'] (f : X ⟶ X'), IsAddMonHom f :=
  Iff.rfl

/-- A pointed category with finite products has a *subtractive theory of abelian objects* when
properties `(A1)`, `(A2)`, and `(A3)` hold. -/
def HasSubtractiveAbelianTheory (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [CartesianMonoidalCategory.{v} C] : Prop :=
  PropertyA1 C ∧ PropertyA2 C ∧ PropertyA3 C

/-- Definitional unfolding of `HasSubtractiveAbelianTheory`. -/
@[simp, grind =]
theorem hasSubtractiveAbelianTheory_iff (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [CartesianMonoidalCategory.{v} C] :
    HasSubtractiveAbelianTheory C ↔ PropertyA1 C ∧ PropertyA2 C ∧ PropertyA3 C :=
  Iff.rfl

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [CartesianMonoidalCategory.{v} C]

/-- Property `(A1)` implies `(A2)` and `(A3)`, hence a subtractive theory of abelian objects. -/
theorem PropertyA1.hasSubtractiveAbelianTheory (hA1 : PropertyA1 C) :
    HasSubtractiveAbelianTheory C := by
  have huniq_sub : ∀ ⦃X : C⦄ (s₁ s₂ : X ⊗ X ⟶ X),
      IsSubtraction s₁ → IsSubtraction s₂ → s₁ = s₂ := by
    intro X s₁ s₂ hs₁ hs₂
    have h := hA1 s₁ s₂ hs₁ hs₂ (𝟙 X)
    simpa [IsSubtractionHom] using h
  have hA3 : PropertyA3 C := by
    intro X X' G G' f
    let _ := G
    let _ := G'
    exact (@isAddMonHom_iff_isSubtractionHom C _ _ _ X X' G G' f).mpr
      (hA1 _ _ (@isSubtraction_addGrpSubtraction C _ _ _ X G)
        (@isSubtraction_addGrpSubtraction C _ _ _ X' G') f)
  have hgrp : ∀ ⦃X : C⦄ (s : X ⊗ X ⟶ X), IsSubtraction s →
      let _ := BraidedCategory.ofCartesianMonoidalCategory (C := C)
      ∃ (G : AddGrpObj X) (_ : @IsCommAddMonObj C _ _ _ X G.toAddMonObj),
        @addGrpSubtraction C _ _ X G = s := by
    intro X s hs
    let _ := BraidedCategory.ofCartesianMonoidalCategory (C := C)
    have hlaw : ∀ ⦃W : C⦄ (x y z : W ⟶ X),
        lift (lift x z ≫ s) (lift y z ≫ s) ≫ s = lift x y ≫ s := by
      intro W x y z
      have hs_hom : IsSubtractionHom (prodSubtraction s s) s s :=
        hA1 (prodSubtraction s s) s (hs.prod hs) hs s
      have hmed :
          lift (lift x z ≫ s) (lift y z ≫ s) ≫ s =
            lift (lift x y ≫ s) (lift z z ≫ s) ≫ s := by
        calc lift (lift x z ≫ s) (lift y z ≫ s) ≫ s
            = lift (lift x y) (lift z z) ≫ prodSubtraction s s ≫ s := by
                rw [← Category.assoc, lift_prodSubtraction]
          _ = lift (lift x y ≫ s) (lift z z ≫ s) ≫ s := by
                rw [(isSubtractionHom_iff_elem _ _ _).mp hs_hom (lift x y) (lift z z)]
      rw [hmed, hs.self_sub z, hs.sub_zero (lift x y ≫ s)]
    let G := addGrpObjOfSubtractionEq s hs hlaw
    let _ := G
    have hneg_hom : IsAddMonHom (AddGrpObj.neg : X ⟶ X) := hA3 (AddGrpObj.neg : X ⟶ X)
    have hcomm : IsCommAddMonObj X := isCommAddMonObj_of_neg_isAddMonHom hneg_hom
    exact ⟨G, hcomm, addGrpSubtraction_addGrpObjOfSubtractionEq s hs hlaw⟩
  have huniq_grp : ∀ ⦃X : C⦄ (G₁ G₂ : AddGrpObj X), G₁ = G₂ := by
    intro X G₁ G₂
    have hs_eq : @addGrpSubtraction C _ _ X G₁ = @addGrpSubtraction C _ _ X G₂ :=
      huniq_sub _ _ (@isSubtraction_addGrpSubtraction C _ _ _ X G₁)
        (@isSubtraction_addGrpSubtraction C _ _ _ X G₂)
    have hhom_id : @IsAddMonHom C _ _ X X G₁.toAddMonObj G₂.toAddMonObj (𝟙 X) :=
      (@isAddMonHom_iff_isSubtractionHom C _ _ _ X X G₁ G₂ (𝟙 X)).mpr
        (by simpa [IsSubtractionHom] using hs_eq)
    apply AddGrpObj.ext
    apply AddMonObj.ext
    simpa using hhom_id.add_hom
  exact ⟨hA1, ⟨huniq_sub, hgrp, huniq_grp⟩, hA3⟩

/-- In a category with a subtractive theory of abelian objects, an object is abelian if and only if
it admits an internal subtraction. -/
theorem isAbelianObject_iff_exists_isSubtraction (h : HasSubtractiveAbelianTheory C) (X : C) :
    IsAbelianObject X ↔ ∃ s : X ⊗ X ⟶ X, IsSubtraction s := by
  let _ := BraidedCategory.ofCartesianMonoidalCategory (C := C)
  constructor
  · rintro ⟨G, _⟩
    let _ := G
    exact ⟨addGrpSubtraction X, isSubtraction_addGrpSubtraction X⟩
  · rintro ⟨s, hs⟩
    obtain ⟨G, hcomm, _⟩ := h.2.1.2.1 s hs
    exact ⟨G, ⟨hcomm⟩⟩

end AbelianTheoryProperties

section MainTheorem

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [CartesianMonoidalCategory.{v} C]

/-- In a category with normal projections, every internal subtraction satisfies
`s(s(x, z), s(y, z)) = s(x, y)`. -/
theorem HasNormalProjections.subtraction_law (hnp : HasNormalProjections C)
    {X : C} {s : X ⊗ X ⟶ X} (hs : IsSubtraction s) :
    ∀ ⦃U : C⦄ (x y z : U ⟶ X),
      lift (lift x z ≫ s) (lift y z ≫ s) ≫ s = lift x y ≫ s := by
  intro U x y z
  let f : X ⊗ (X ⊗ X) ⟶ X :=
    lift (lift (snd _ _ ≫ fst X X) (fst _ _) ≫ s)
      (lift (snd _ _ ≫ snd X X) (fst _ _) ≫ s) ≫ s
  have hf0 : lift z (0 : U ⟶ X ⊗ X) ≫ f = 0 := by
    have hzero : (0 : U ⟶ X ⊗ X) = lift 0 0 := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    calc lift z (0 : U ⟶ X ⊗ X) ≫ f
        = lift (lift 0 z ≫ s) (lift 0 z ≫ s) ≫ s := by
            simp only [f, ← Category.assoc, comp_lift, lift_fst, lift_snd, hzero]
      _ = 0 := hs.self_sub _
  have hc := (hasNormalProjections_iff_cartesian_eqnC.mp hnp) f z (lift x y) hf0
  calc lift (lift x z ≫ s) (lift y z ≫ s) ≫ s
      = lift z (lift x y) ≫ f := by
          simp only [f, ← Category.assoc, comp_lift, lift_fst, lift_snd]
    _ = lift 0 (lift x y) ≫ f := hc
    _ = lift (lift x 0 ≫ s) (lift y 0 ≫ s) ≫ s := by
          simp only [f, ← Category.assoc, comp_lift, lift_fst, lift_snd]
    _ = lift x y ≫ s := by rw [hs.sub_zero x, hs.sub_zero y]

/-- In a category with normal projections, every morphism between objects admitting internal
subtractions is homomorphic with respect to those subtractions (`(A1)`). -/
theorem HasNormalProjections.propertyA1 (hnp : HasNormalProjections C) : PropertyA1 C := by
  intro X X' s s' hs hs' g
  let G : AddGrpObj X := addGrpObjOfSubtractionEq s hs (hnp.subtraction_law hs)
  let G' : AddGrpObj X' := addGrpObjOfSubtractionEq s' hs' (hnp.subtraction_law hs')
  let _ := G
  let _ := G'
  have hs_eq : addGrpSubtraction X = s := addGrpSubtraction_addGrpObjOfSubtractionEq s hs _
  have hs'_eq : addGrpSubtraction X' = s' := addGrpSubtraction_addGrpObjOfSubtractionEq s' hs' _
  rw [← hs_eq, ← hs'_eq, ← isAddMonHom_iff_isSubtractionHom]
  have hzero : AddMonObj.zero ≫ g = (AddMonObj.zero : 𝟙_ C ⟶ X') := by
    rw [addMonObj_zero_eq_zero, addMonObj_zero_eq_zero, Limits.zero_comp]
  refine ⟨hzero, ?_⟩
  let f : X ⊗ X ⟶ X' :=
    lift (AddMonObj.add ≫ g) ((g ⊗ₘ g) ≫ AddMonObj.add) ≫ addGrpSubtraction X'
  have hf0 : lift (𝟙 X) (0 : X ⟶ X) ≫ f = 0 := by
    have hL : lift (𝟙 X) 0 ≫ AddMonObj.add ≫ g = g := by
      rw [← Category.assoc, ← comp_addMonObj_zero (A := X) (X := X),
        AddMonObj.lift_comp_zero_right, Category.id_comp]
    have hR : lift (𝟙 X) 0 ≫ (g ⊗ₘ g) ≫ AddMonObj.add = g := by
      rw [← Category.assoc, lift_map, Category.id_comp, Limits.zero_comp,
        ← comp_addMonObj_zero (A := X) (X := X'), AddMonObj.lift_comp_zero_right]
    calc lift (𝟙 X) 0 ≫ f
        = lift g g ≫ addGrpSubtraction X' := by
            simp only [f, ← Category.assoc, comp_lift, hL, hR]
      _ = 0 := (isSubtraction_addGrpSubtraction X').self_sub g
  have hf0' : lift (fst X X) (0 : X ⊗ X ⟶ X) ≫ f = 0 := by
    calc lift (fst X X) (0 : X ⊗ X ⟶ X) ≫ f
        = fst X X ≫ lift (𝟙 X) 0 ≫ f := by
            simp only [← Category.assoc, comp_lift, Category.comp_id, Limits.comp_zero]
      _ = 0 := by rw [hf0, Limits.comp_zero]
  have hfc := (hasNormalProjections_iff_cartesian_eqnC.mp hnp) f (fst X X) (snd X X) hf0'
  have hid : lift (fst X X) (snd X X) ≫ f = f := by simp
  have h0_eq : lift (0 : X ⊗ X ⟶ X) (snd X X) ≫ f = 0 := by
    have hL : lift 0 (snd X X) ≫ AddMonObj.add ≫ g = snd X X ≫ g := by
      rw [← Category.assoc, ← comp_addMonObj_zero (A := X ⊗ X) (X := X),
        AddMonObj.lift_comp_zero_left]
    have hR : lift 0 (snd X X) ≫ (g ⊗ₘ g) ≫ AddMonObj.add = snd X X ≫ g := by
      rw [← Category.assoc, lift_map, Limits.zero_comp,
        ← comp_addMonObj_zero (A := X ⊗ X) (X := X'), AddMonObj.lift_comp_zero_left]
    calc lift 0 (snd X X) ≫ f
        = lift (snd X X ≫ g) (snd X X ≫ g) ≫ addGrpSubtraction X' := by
            simp only [f, ← Category.assoc, comp_lift, hL, hR]
      _ = 0 := (isSubtraction_addGrpSubtraction X').self_sub (snd X X ≫ g)
  have hf_zero : f = 0 := by rwa [hid, h0_eq] at hfc
  exact eq_of_lift_addGrpSubtraction_eq_zero hf_zero

/-- Any category with zero morphisms, a cartesian monoidal structure, and normal projections has a
subtractive theory of abelian objects. -/
theorem HasNormalProjections.hasSubtractiveAbelianTheory (hnp : HasNormalProjections C) :
    HasSubtractiveAbelianTheory C :=
  hnp.propertyA1.hasSubtractiveAbelianTheory

end MainTheorem

section FiniteProductsBridge

/-- Any pointed category with finite products (`[HasZeroMorphisms C] [HasFiniteProducts C]`)
and normal projections has a subtractive theory of abelian objects (relative to
`CartesianMonoidalCategory.ofHasFiniteProducts`). -/
theorem hasSubtractiveAbelianTheory_of_hasFiniteProducts (C : Type u) [Category.{v} C]
    [HasZeroMorphisms C] [HasFiniteProducts C]
    (hnp : HasNormalProjections C) :
    @HasSubtractiveAbelianTheory C _ _ CartesianMonoidalCategory.ofHasFiniteProducts := by
  let _ := CartesianMonoidalCategory.ofHasFiniteProducts (C := C)
  exact HasNormalProjections.hasSubtractiveAbelianTheory hnp

/-- Any pointed category with binary products (`[HasZeroObject C] [HasZeroMorphisms C]
[HasBinaryProducts C]`) and normal projections has a subtractive theory of abelian objects. -/
theorem hasSubtractiveAbelianTheory_of_hasBinaryProducts (C : Type u) [Category.{v} C]
    [HasZeroObject C] [HasZeroMorphisms C] [HasBinaryProducts C]
    (hnp : HasNormalProjections C) :
    let _ : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
    @HasSubtractiveAbelianTheory C _ _ CartesianMonoidalCategory.ofHasFiniteProducts := by
  let _ : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  exact hasSubtractiveAbelianTheory_of_hasFiniteProducts C hnp

end FiniteProductsBridge

end Papers.arxiv_2502_20474
