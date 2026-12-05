module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Pugh, Jo Grundy, Corina Cirstea, and
   Nick Harris, "Learning Is a Kan Extension", arXiv:2502.13810,
   https://arxiv.org/abs/2502.13810. Original paper copyright (c) 2025 Matthew Pugh, Jo Grundy,
   Corina Cirstea, and Nick Harris, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.KanExtension.LocalKanPreorder.TriangleAdjunction
public import Mathlib.Basic.NNReal.Defs

/-!
# Background: Adjunctions, Local Kan Extensions, and the `ℝ_∧` Monoidal Preorder

Formalization of the categorical preliminaries from Section 2 (`sections/background.tex`) and
the nonnegative-real monoidal preorder example (`sections/error.tex`) of Matthew Pugh, Jo Grundy,
Corina Cirstea, and Nick Harris, *Learning Is a Kan Extension* (`arXiv:2502.13810`).

## Imported categorical preliminaries

The general categorical preliminaries from Section 2 are imported from
`PaperLib.CategoryTheory.KanExtension.LocalKanPreorder.TriangleAdjunction`:
* `CategoryTheory.IsTriangleAdjunction`,
  `CategoryTheory.isTriangleAdjunction_iff_triangle_identities`,
  `CategoryTheory.Adjunction.mkOfTriangle`, `CategoryTheory.Adjunction.isTriangleAdjunction`, and
  `CategoryTheory.intCastAdjunction`;
* `CategoryTheory.Bicategory.LeftExtension.IsWeakKan` and
  `CategoryTheory.Bicategory.LeftExtension.isKan_iff_isWeakKan_of_isThin`;
* `CategoryTheory.Bicategory.HomLe`, `CategoryTheory.Bicategory.IsBottomIdentity`,
  `CategoryTheory.LaxFunctor.homLe_mapComp`, and `CategoryTheory.OrderedMonoidSingleObj`.

## Main declarations

This module formalizes the paper's `ℝ_∧` monoidal preorder example in
`namespace Papers.arxiv_2502_13810`:
* `Papers.arxiv_2502_13810.MaxNNReal`: nonnegative real numbers equipped with unit `0`,
  multiplication `max`, and the standard linear order.
* `Papers.arxiv_2502_13810.NNRealMaxCat`: single-object strict locally thin bicategory
  `OrderedMonoidSingleObj MaxNNReal` realizing `ℝ_∧` with `Bicategory.IsBottomIdentity`.
* `Papers.arxiv_2502_13810.nnrealMaxCat_id_toNNReal`,
  `Papers.arxiv_2502_13810.nnrealMaxCat_comp_toNNReal`,
  `Papers.arxiv_2502_13810.nnrealMaxCat_homLe_iff`,
  `Papers.arxiv_2502_13810.nnrealMaxCat_laxFunctor_max_le`, and
  `Papers.arxiv_2502_13810.nnrealMaxCat_nontrivial_witness`.

## Source correspondence

* `sections/background.tex`, Definition 2.5 (Adjoint Functors (triangle)),
  Definition 2.6 (Left Kan Extension (local)), Definition 2.11 (Monoidal Preorder), and
  Proposition 2.13: imported from
  `PaperLib.CategoryTheory.KanExtension.LocalKanPreorder.TriangleAdjunction`.
* `sections/error.tex` (`ℝ_∧` example): `Papers.arxiv_2502_13810.MaxNNReal`,
  `Papers.arxiv_2502_13810.NNRealMaxCat`, and their helper and witness theorems.
-/

@[expose] public section

namespace Papers.arxiv_2502_13810

open CategoryTheory CategoryTheory.Bicategory
open scoped NNReal

/-- Nonnegative real numbers equipped with unit `0`, multiplication `max`, and the standard
ordering, modeling the monoidal preorder `ℝ_∧`. -/
@[ext]
structure MaxNNReal : Type where
  /-- The underlying nonnegative real number. -/
  toNNReal : ℝ≥0

namespace MaxNNReal

/-- Equivalence between `MaxNNReal` and `ℝ≥0`. -/
@[simps]
def equiv : MaxNNReal ≃ ℝ≥0 where
  toFun := toNNReal
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- `MaxNNReal.toNNReal` is injective. -/
theorem toNNReal_injective : Function.Injective toNNReal :=
  equiv.injective

/-- Projecting `MaxNNReal.mk r` recovers `r`. -/
@[simp]
theorem toNNReal_mk (r : ℝ≥0) : (mk r).toNNReal = r :=
  rfl

/-- Reconstructing a `MaxNNReal` from its underlying nonnegative real recovers it. -/
@[simp]
theorem mk_toNNReal (a : MaxNNReal) : mk a.toNNReal = a :=
  rfl

/-- Linear order on `MaxNNReal` lifted from the standard order on `ℝ≥0`. -/
noncomputable instance instLinearOrder : LinearOrder MaxNNReal :=
  LinearOrder.lift' toNNReal toNNReal_injective

/-- Order characterization on `MaxNNReal` in terms of `ℝ≥0`. -/
@[simp, grind =]
theorem toNNReal_le_iff {a b : MaxNNReal} : a ≤ b ↔ a.toNNReal ≤ b.toNNReal :=
  Iff.rfl

/-- Strict order characterization on `MaxNNReal` in terms of `ℝ≥0`. -/
@[simp, grind =]
theorem toNNReal_lt_iff {a b : MaxNNReal} : a < b ↔ a.toNNReal < b.toNNReal :=
  Iff.rfl

/-- Commutative monoid structure on `MaxNNReal` with unit `0` and multiplication `max`. -/
noncomputable instance instCommMonoid : CommMonoid MaxNNReal where
  one := ⟨0⟩
  mul a b := ⟨max a.toNNReal b.toNNReal⟩
  mul_assoc a b c := by
    apply MaxNNReal.ext
    exact max_assoc a.toNNReal b.toNNReal c.toNNReal
  one_mul a := by
    apply MaxNNReal.ext
    exact max_eq_right (NNReal.coe_nonneg a.toNNReal)
  mul_one a := by
    apply MaxNNReal.ext
    exact max_eq_left (NNReal.coe_nonneg a.toNNReal)
  mul_comm a b := by
    apply MaxNNReal.ext
    exact max_comm a.toNNReal b.toNNReal

/-- `MaxNNReal` is inhabited by its unit `1` (corresponding to `0 : ℝ≥0`). -/
noncomputable instance instInhabited : Inhabited MaxNNReal :=
  ⟨1⟩

/-- `MaxNNReal` is nontrivial (`mk 0 ≠ mk 1`). -/
instance instNontrivial : Nontrivial MaxNNReal :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg toNNReal h)⟩⟩

/-- The monoid unit of `MaxNNReal` is `0 : ℝ≥0`. -/
@[simp]
theorem toNNReal_one : (1 : MaxNNReal).toNNReal = 0 :=
  rfl

/-- Monoid multiplication in `MaxNNReal` is `max` on `ℝ≥0`. -/
@[simp]
theorem toNNReal_mul (a b : MaxNNReal) : (a * b).toNNReal = max a.toNNReal b.toNNReal :=
  rfl

/-- Left multiplication by `max` is monotone on `MaxNNReal`. -/
instance instMulLeftMono : MulLeftMono MaxNNReal where
  elim a b c h := by
    change a * b ≤ a * c
    rw [toNNReal_le_iff, toNNReal_mul, toNNReal_mul]
    exact max_le_max_left a.toNNReal h

/-- Right multiplication by `max` is monotone on `MaxNNReal`. -/
instance instMulRightMono : MulRightMono MaxNNReal where
  elim a b c h := by
    change b * a ≤ c * a
    rw [toNNReal_le_iff, toNNReal_mul, toNNReal_mul]
    exact max_le_max_right a.toNNReal h

/-- The unit `1` (representing `0 : ℝ≥0`) is the bottom element of `MaxNNReal`. -/
instance instIsBotOneClass : IsBotOneClass MaxNNReal where
  isBot_one a := by
    rw [toNNReal_le_iff, toNNReal_one]
    exact NNReal.coe_nonneg a.toNNReal

end MaxNNReal

/-- The strict monoidal preorder `ℝ_∧` of nonnegative real numbers with identity `0` and
composition `max`, modeled as a single-object strict locally thin bicategory. -/
abbrev NNRealMaxCat : Type := OrderedMonoidSingleObj MaxNNReal

section NNRealMaxCat

/-- The identity 1-morphism in `NNRealMaxCat` has underlying nonnegative real `0`. -/
theorem nnrealMaxCat_id_toNNReal (x : NNRealMaxCat) : (𝟙 x : MaxNNReal).toNNReal = 0 :=
  rfl

/-- Composition of 1-morphisms in `NNRealMaxCat` takes the maximum of underlying nonnegative
reals. -/
theorem nnrealMaxCat_comp_toNNReal {x y z : NNRealMaxCat} (u : x ⟶ y) (v : y ⟶ z) :
    (u ≫ v : MaxNNReal).toNNReal = max u.toNNReal v.toNNReal :=
  rfl

/-- `Bicategory.HomLe` in `NNRealMaxCat` coincides with `≤` on `ℝ≥0`. -/
theorem nnrealMaxCat_homLe_iff {a b c d : NNRealMaxCat} (u : a ⟶ b) (v : c ⟶ d) :
    Bicategory.HomLe u v ↔ u.toNNReal ≤ v.toNNReal :=
  OrderedMonoidSingleObj.homLe_iff_le u v

/-- For a lax functor `F : LocallyDiscrete P ⥤ᴸ NNRealMaxCat`, the error of a composite satisfies
`max (F.map f.toLoc).toNNReal (F.map g.toLoc).toNNReal ≤ (F.map (f ≫ g).toLoc).toNNReal`. -/
theorem nnrealMaxCat_laxFunctor_max_le {P : Type*} [Category P]
    (F : LocallyDiscrete P ⥤ᴸ NNRealMaxCat) {x y z : P} (f : x ⟶ y) (g : y ⟶ z) :
    max (F.map f.toLoc).toNNReal (F.map g.toLoc).toNNReal ≤ (F.map (f ≫ g).toLoc).toNNReal :=
  OrderedMonoidSingleObj.map_comp_mul_le F f g

/-- Non-vacuity and nontrivial ordering check on `NNRealMaxCat`: verifies `Bicategory`,
`Bicategory.Strict`, `Unique`, `Quiver.IsThin`, `Bicategory.IsBottomIdentity`, strict
inequalities `0 < 1 < 2`, `u ≫ v = v`, and a non-constant lax functor
`LocallyDiscrete ℕ ⥤ᴸ NNRealMaxCat`. -/
theorem nnrealMaxCat_nontrivial_witness :
    Bicategory.Strict NNRealMaxCat ∧
      Nonempty (Unique NNRealMaxCat) ∧
      (∀ x y : NNRealMaxCat, Quiver.IsThin (x ⟶ y)) ∧
      Bicategory.IsBottomIdentity NNRealMaxCat ∧
      let u : (default : NNRealMaxCat) ⟶ default := MaxNNReal.mk 1
      let v : (default : NNRealMaxCat) ⟶ default := MaxNNReal.mk 2
      Bicategory.HomLe (𝟙 (default : NNRealMaxCat)) u ∧
        Bicategory.HomLe u v ∧
        ¬ Bicategory.HomLe v u ∧
        u ≫ v = v ∧
        ∃ F : LocallyDiscrete ℕ ⥤ᴸ NNRealMaxCat,
          (F.map (homOfLE (by decide : (0 : ℕ) ≤ 2)).toLoc).toNNReal = 2 ∧
          (F.map (homOfLE (by decide : (0 : ℕ) ≤ 1)).toLoc).toNNReal = 1 := by
  refine ⟨inferInstance, ⟨inferInstance⟩, inferInstance, inferInstance, ?_⟩
  let u : (default : NNRealMaxCat) ⟶ default := MaxNNReal.mk 1
  let v : (default : NNRealMaxCat) ⟶ default := MaxNNReal.mk 2
  refine ⟨Bicategory.IsBottomIdentity.id_homLe u, ?_, ?_, ?_, ?_⟩
  · rw [nnrealMaxCat_homLe_iff]
    norm_num
  · rw [nnrealMaxCat_homLe_iff]
    norm_num
  · apply MaxNNReal.ext
    rw [nnrealMaxCat_comp_toNNReal]
    norm_num
  · refine ⟨{
      obj := fun _ ↦ default
      map := fun {i j} _ ↦ MaxNNReal.mk ((j.as - i.as : ℕ) : ℝ≥0)
      map₂ := fun {i j f g} η ↦ eqToHom (by obtain rfl := LocallyDiscrete.eq_of_hom η; rfl)
      mapId := fun _ ↦ OrderedMonoidSingleObj.homOfLE (by
        rw [OrderedMonoidSingleObj.id_eq_one, MaxNNReal.toNNReal_le_iff,
          MaxNNReal.toNNReal_one, MaxNNReal.toNNReal_mk]
        simp)
      mapComp := fun {i j k} f g ↦ OrderedMonoidSingleObj.homOfLE (by
        have hij : i.as ≤ j.as := f.as.le
        have hjk : j.as ≤ k.as := g.as.le
        rw [OrderedMonoidSingleObj.comp_eq_mul, MaxNNReal.toNNReal_le_iff,
          MaxNNReal.toNNReal_mul, MaxNNReal.toNNReal_mk, MaxNNReal.toNNReal_mk,
          MaxNNReal.toNNReal_mk]
        refine max_le ?_ ?_ <;> exact Nat.cast_le.mpr (by omega))
      map₂_id := fun _ ↦ by subsingleton
      map₂_comp := fun _ _ ↦ by subsingleton
      mapComp_naturality_left := fun _ _ ↦ by subsingleton
      mapComp_naturality_right := fun _ _ ↦ by subsingleton
      map₂_associator := fun _ _ _ ↦ by subsingleton
      map₂_leftUnitor := fun _ ↦ by subsingleton
      map₂_rightUnitor := fun _ ↦ by subsingleton }, ?_, ?_⟩ <;> simp

end NNRealMaxCat

end Papers.arxiv_2502_13810
