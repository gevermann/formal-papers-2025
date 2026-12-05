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

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.GradedObject.Braiding
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Papers.arxiv_2511_17544.Defs
public import TauCeti.CategoryTheory.GradedObject
public import TauCeti.CategoryTheory.GradedObject.Scalar

import PaperLib.CategoryTheory.Monoidal.GradedObject.SingleMonoidal

/-!
# Braided Categories, Idempotent 2-Cocycle Twists, Collapse, and Non-Collapsing Cocycle

This module formalizes Section 5 Part 1a (`ex:braided` and `prop:twist-by-e`) of Joaquim Reizi
Higuchi, *The Strict 2-Category Structure of Distorted Monoidal Categories* (`arXiv:2511.17544`),
over standard Lean axioms, together with the collapse lemma and a non-collapsing braided twisting
cocycle on `GradedObject ℕ (ModuleCat.{u} k)`. The super-parity obstruction (`ex:super-e`) is in
`Papers.arxiv_2511_17544.SuperParityObstruction`.

## Main declarations

* `Papers.arxiv_2511_17544.distortedOfBraided`,
  `Papers.arxiv_2511_17544.DistMon.ofBraided`: embeds any braided monoidal category as a
  distorted monoidal category with `Λ = 𝟙 (𝟭 C)` and `σ = (β_ _ _).hom` (`Example 5.1`).
* `Papers.arxiv_2511_17544.IsEquivariantIdempotentCocycle`,
  `Papers.arxiv_2511_17544.twistByIdempotent`,
  `Papers.arxiv_2511_17544.isIso_twistByIdempotent_iff`: twisting a braiding by an equivariant
  idempotent 2-cocycle satisfying `(E0)`–`(B^α_R)` (`Proposition 5.2`).
* `Papers.arxiv_2511_17544.idempotent_eq_id_of_left_axioms`,
  `Papers.arxiv_2511_17544.idempotent_eq_id_of_right_axioms`: proof that either unbalanced
  multiplicativity law `(E2^α_L)` or `(E2^α_R)` combined with binaturality and unit normalization
  forces `e X Y = 𝟙 (X ⊗ Y)`.
* `Papers.arxiv_2511_17544.IsBraidedTwistingCocycle`,
  `Papers.arxiv_2511_17544.twistByBraidedCocycle`,
  `Papers.arxiv_2511_17544.degZeroGuardProjector`,
  `Papers.arxiv_2511_17544.not_isIso_degZeroGuard_distortion`: non-collapsing braided-cocycle
  generalization under `(E0)+(E1)+(E_hex_L)+(E_hex_R)`, realized with a genuinely
  non-invertible distortion on `GradedObject ℕ (ModuleCat.{u} k)`.

## Source correspondence

`T1.tex`, Section 5 (`\label{sec:examples}`, lines 800–952):

* `\label{ex:braided}` (`T1.tex:805-807`): `distortedOfBraided`, `DistMon.ofBraided`.
* `\label{prop:twist-by-e}` (`T1.tex:809-951`): `IsEquivariantIdempotentCocycle`,
  `twistByIdempotent`, `isIso_twistByIdempotent_iff`.

## Formalization Notes

In `Proposition 5.2` (`T1.tex:822-835`) and `Example 5.3` (`T1.tex:989, 1014`), the unbalanced
multiplicativity axioms `(E2^α_L)` and `(E2^α_R)` together with `(E0)`–`(E1)` collapse any
solution to `e = 𝟙` (`idempotent_eq_id_of_left_axioms`, `idempotent_eq_id_of_right_axioms`).
Replacing `(E2^α_L)+(B^α_L)` and `(E2^α_R)+(B^α_R)` by `(E_hex_L)` and `(E_hex_R)` yields the
non-collapsing theorem `twistByBraidedCocycle` with genuine non-invertible witness
`degZeroGuardProjector`.
-/

public section

namespace Papers.arxiv_2511_17544

open CategoryTheory Category MonoidalCategory BraidedCategory

universe v u

/-! ### 1. Braided Monoidal Categories (`Example 5.1`) -/

section Braided

/-- Every braided monoidal category `C` carries a canonical distorted monoidal structure with
trivial unit distortion `Λ = 𝟙 (𝟭 C)` and binary distortion `σ = β` (`Example 5.1`). -/
@[instance_reducible]
def distortedOfBraided (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] : DistortedMonoidalCategory.{v} C where
  unitDistortion := 𝟙 (𝟭 C)
  distortion X Y := (β_ X Y).hom
  distortion_naturality f g := BraidedCategory.braiding_naturality f g
  distortion_tensorUnit_right X := braiding_tensorUnit_right X
  distortion_tensorUnit_left X := braiding_tensorUnit_left X
  unitDistortion_tensorUnit := rfl
  hexagon_left X Y Z := BraidedCategory.braiding_tensor_left_hom X Y Z
  hexagon_right X Y Z := BraidedCategory.braiding_tensor_right_hom X Y Z
  unitDistortion_tensor X Y := by simp

@[simp]
theorem distortedOfBraided_unitDistortion (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] :
    @DistortedMonoidalCategory.unitDistortion C _ _ (distortedOfBraided C) = 𝟙 (𝟭 C) := by
  have h : @DistortedMonoidalCategory.unitDistortion C _ _ (distortedOfBraided C) = 𝟙 (𝟭 C) := by
    change 𝟙 (𝟭 C) = 𝟙 (𝟭 C); rfl
  exact h

@[simp]
theorem distortedOfBraided_distortion (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] (X Y : C) :
    @DistortedMonoidalCategory.distortion C _ _ (distortedOfBraided C) X Y = (β_ X Y).hom := by
  have h :
      @DistortedMonoidalCategory.distortion C _ _ (distortedOfBraided C) X Y =
        (β_ X Y).hom := by
    change (β_ X Y).hom = (β_ X Y).hom; rfl
  exact h

/-- In `distortedOfBraided C`, every binary distortion morphism `(β_ X Y).hom` is an
isomorphism. -/
theorem isIso_distortedOfBraided_distortion (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] (X Y : C) :
    IsIso (@DistortedMonoidalCategory.distortion C _ _ (distortedOfBraided C) X Y) := by
  rw [distortedOfBraided_distortion]
  infer_instance

/-- Bundle a braided monoidal category `C` into a `0`-cell `DistMon.ofBraided C : DistMon`
(`Example 5.1`). -/
@[expose]
def DistMon.ofBraided (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] : DistMon.{v, u} where
  carrier := C
  distorted := distortedOfBraided C

@[simp]
theorem DistMon.ofBraided_carrier (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] : (DistMon.ofBraided C).carrier = C := rfl

end Braided

/-! ### 2. Twisting a Braiding by an Equivariant Idempotent 2-Cocycle (`Proposition 5.2`) -/

section TwistByIdempotent

/-- `Prop`-valued mixin recording the printed axioms `(E0)`, `(E1)`, `(E2^α_L)`, `(E2^α_R)`,
`(B^α_L)`, and `(B^α_R)` for an equivariant idempotent 2-cocycle `e` on a braided monoidal
category (`Proposition 5.2`). -/
class IsEquivariantIdempotentCocycle {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] (e : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y) : Prop where
  /-- `(E0)` Idempotence `e_{X,Y} ≫ e_{X,Y} = e_{X,Y}`. -/
  idempotent : ∀ X Y : C, e X Y ≫ e X Y = e X Y
  /-- `(E0)` Binaturality `(f ⊗ₘ g) ≫ e_{X',Y'} = e_{X,Y} ≫ (f ⊗ₘ g)`. -/
  naturality : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (f ⊗ₘ g) ≫ e X' Y' = e X Y ≫ (f ⊗ₘ g)
  /-- `(E1)` Right unit normalization `e_{X, 𝟙_ C} = 𝟙 (X ⊗ 𝟙_ C)`. -/
  tensorUnit_right : ∀ X : C, e X (𝟙_ C) = 𝟙 (X ⊗ 𝟙_ C)
  /-- `(E1)` Left unit normalization `e_{𝟙_ C, X} = 𝟙 (𝟙_ C ⊗ X)`. -/
  tensorUnit_left : ∀ X : C, e (𝟙_ C) X = 𝟙 (𝟙_ C ⊗ X)
  /-- `(E2^α_L)` Typed multiplicativity (left form). -/
  leftUnbalancedMult : ∀ X Y Z : C,
      e (X ⊗ Y) Z ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ e X (Y ⊗ Z) ≫ (X ◁ e Y Z)
  /-- `(E2^α_R)` Typed multiplicativity (right form). -/
  rightUnbalancedMult : ∀ X Y Z : C,
      e X (Y ⊗ Z) ≫ (α_ X Y Z).inv = (α_ X Y Z).inv ≫ e (X ⊗ Y) Z ≫ (e X Y ▷ Z)
  /-- `(B^α_L)` Typed `β`-equivariant left sliding. -/
  leftSliding : ∀ X Y Z : C,
      e X (Y ⊗ Z) ≫ (X ◁ e Y Z) ≫ (X ◁ (β_ Y Z).hom) ≫ (α_ X Z Y).inv =
        (X ◁ e Y Z) ≫ (X ◁ (β_ Y Z).hom) ≫ (α_ X Z Y).inv ≫ (e X Z ▷ Y)
  /-- `(B^α_R)` Typed `β`-equivariant right sliding. -/
  rightSliding : ∀ X Y Z : C,
      e (X ⊗ Y) Z ≫ (e X Y ▷ Z) ≫ ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom =
        (e X Y ▷ Z) ≫ ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ e X Z)

namespace IsEquivariantIdempotentCocycle

attribute [reassoc] idempotent naturality leftUnbalancedMult rightUnbalancedMult
  leftSliding rightSliding

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]
  (e : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y) [IsEquivariantIdempotentCocycle e]

@[reassoc]
theorem naturality_left {X X' : C} (f : X ⟶ X') (Y : C) :
    (f ▷ Y) ≫ e X' Y = e X Y ≫ (f ▷ Y) := by
  simpa only [tensorHom_id] using naturality (e := e) f (𝟙 Y)

@[reassoc]
theorem naturality_right (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    (X ◁ g) ≫ e X Y' = e X Y ≫ (X ◁ g) := by
  simpa only [id_tensorHom] using naturality (e := e) (𝟙 X) g

end IsEquivariantIdempotentCocycle

/-- Twist a braided monoidal category `C` by an equivariant idempotent 2-cocycle `e`, setting
`Λ = 𝟙 (𝟭 C)` and `σ_{X,Y} = e_{X,Y} ≫ (β_ X Y).hom` (`Proposition 5.2`). -/
@[instance_reducible]
def twistByIdempotent {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] (e : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    [IsEquivariantIdempotentCocycle e] : DistortedMonoidalCategory.{v} C where
  unitDistortion := 𝟙 (𝟭 C)
  distortion X Y := e X Y ≫ (β_ X Y).hom
  distortion_naturality {X X' Y Y'} f g := by
    rw [IsEquivariantIdempotentCocycle.naturality_assoc, BraidedCategory.braiding_naturality]
    simp only [assoc]
  distortion_tensorUnit_right X := by
    rw [IsEquivariantIdempotentCocycle.tensorUnit_right (e := e), id_comp,
      braiding_tensorUnit_right]
  distortion_tensorUnit_left X := by
    rw [IsEquivariantIdempotentCocycle.tensorUnit_left (e := e), id_comp,
      braiding_tensorUnit_left]
  unitDistortion_tensorUnit := rfl
  hexagon_left X Y Z := by
    rw [BraidedCategory.braiding_tensor_left_hom,
      IsEquivariantIdempotentCocycle.leftUnbalancedMult_assoc,
      IsEquivariantIdempotentCocycle.leftSliding_assoc]
    simp only [comp_whiskerRight_assoc, whiskerLeft_comp_assoc]
  hexagon_right X Y Z := by
    rw [BraidedCategory.braiding_tensor_right_hom,
      IsEquivariantIdempotentCocycle.rightUnbalancedMult_assoc,
      IsEquivariantIdempotentCocycle.rightSliding_assoc]
    simp only [comp_whiskerRight_assoc, whiskerLeft_comp_assoc]
  unitDistortion_tensor X Y := by simp

@[simp]
theorem twistByIdempotent_unitDistortion {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] (e : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    [IsEquivariantIdempotentCocycle e] :
    @DistortedMonoidalCategory.unitDistortion C _ _ (twistByIdempotent e) = 𝟙 (𝟭 C) := by
  have h : @DistortedMonoidalCategory.unitDistortion C _ _ (twistByIdempotent e) = 𝟙 (𝟭 C) := by
    change 𝟙 (𝟭 C) = 𝟙 (𝟭 C); rfl
  exact h

@[simp]
theorem twistByIdempotent_distortion {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] (e : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    [IsEquivariantIdempotentCocycle e] (X Y : C) :
    @DistortedMonoidalCategory.distortion C _ _ (twistByIdempotent e) X Y =
      e X Y ≫ (β_ X Y).hom := by
  have h :
      @DistortedMonoidalCategory.distortion C _ _ (twistByIdempotent e) X Y =
        e X Y ≫ (β_ X Y).hom := by
    change e X Y ≫ (β_ X Y).hom = e X Y ≫ (β_ X Y).hom; rfl
  exact h

/-- Bundle `C` twisted by `e` into a `0`-cell `DistMon.twistByIdempotent e : DistMon`. -/
@[expose]
def DistMon.twistByIdempotent {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] (e : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    [IsEquivariantIdempotentCocycle e] : DistMon.{v, u} where
  carrier := C
  distorted := Papers.arxiv_2511_17544.twistByIdempotent e

@[simp]
theorem DistMon.twistByIdempotent_carrier {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] (e : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    [IsEquivariantIdempotentCocycle e] :
    (DistMon.twistByIdempotent e).carrier = C := rfl

/-- Any invertible idempotent morphism equals the identity. -/
private lemma eq_id_of_isIso_of_idempotent {C : Type u} [Category.{v} C] {X : C}
    (p : X ⟶ X) (hp : p ≫ p = p) [IsIso p] : p = 𝟙 X := by
  rw [← cancel_mono p, id_comp, hp]

/-- Componentwise invertibility equivalence and idempotent rigidity for `twistByIdempotent`:
`e X Y ≫ (β_ X Y).hom` is an isomorphism iff `e X Y` is an isomorphism, and any invertible
idempotent equals the identity (`Proposition 5.2`). -/
theorem isIso_twistByIdempotent_iff {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] (e : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    [IsEquivariantIdempotentCocycle e] :
    ((∀ X Y : C, IsIso (e X Y ≫ (β_ X Y).hom)) ↔ (∀ X Y : C, IsIso (e X Y))) ∧
      (∀ X Y : C, IsIso (e X Y) → e X Y = 𝟙 (X ⊗ Y)) := by
  refine ⟨⟨fun h X Y ↦ ?_, fun h X Y ↦ ?_⟩, fun X Y h ↦ ?_⟩
  · have _ : IsIso (e X Y ≫ (β_ X Y).hom) := h X Y
    exact IsIso.of_isIso_comp_right (e X Y) (β_ X Y).hom
  · have _ : IsIso (e X Y) := h X Y
    infer_instance
  · have _ : IsIso (e X Y) := h
    exact eq_id_of_isIso_of_idempotent (e X Y) (IsEquivariantIdempotentCocycle.idempotent X Y)

end TwistByIdempotent

/-! ### 3. Collapse Lemma, Braided-Cocycle Generalization, and Graded Witness -/

section CollapseAndBraidedCocycle

/-- **Collapse lemma (left form)**: right-whiskered naturality, right unit normalization
`e_{X, 𝟙_ C} = 𝟙`, and `(E2^α_L)` at `Z = 𝟙_ C` already force `e X Y = 𝟙 (X ⊗ Y)` for all
`X, Y : C`. -/
theorem idempotent_eq_id_of_left_axioms {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    (e : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    (hnat : ∀ {X Y Y' : C} (g : Y ⟶ Y'), (X ◁ g) ≫ e X Y' = e X Y ≫ (X ◁ g))
    (hunit : ∀ X : C, e X (𝟙_ C) = 𝟙 (X ⊗ 𝟙_ C))
    (hL : ∀ X Y : C,
      e (X ⊗ Y) (𝟙_ C) ≫ (α_ X Y (𝟙_ C)).hom =
        (α_ X Y (𝟙_ C)).hom ≫ e X (Y ⊗ 𝟙_ C) ≫ (X ◁ e Y (𝟙_ C)))
    (X Y : C) : e X Y = 𝟙 (X ⊗ Y) := by
  have hL0 := hL X Y
  rw [hunit (X ⊗ Y), hunit Y, whiskerLeft_id, id_comp, comp_id] at hL0
  have hL1 : 𝟙 (X ⊗ (Y ⊗ 𝟙_ C)) = e X (Y ⊗ 𝟙_ C) :=
    (cancel_epi (α_ X Y (𝟙_ C)).hom).mp (by simpa only [comp_id] using hL0)
  have hn := hnat (X := X) (ρ_ Y).hom
  rw [← hL1, id_comp] at hn
  exact (cancel_epi (X ◁ (ρ_ Y).hom)).mp (by simpa only [comp_id] using hn)

/-- **Collapse lemma (right form)**: left-whiskered naturality, left unit normalization
`e_{𝟙_ C, Y} = 𝟙`, and `(E2^α_R)` at `X = 𝟙_ C` already force `e X Y = 𝟙 (X ⊗ Y)` for all
`X, Y : C`. -/
theorem idempotent_eq_id_of_right_axioms {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    (e : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    (hnat : ∀ {X X' Y : C} (f : X ⟶ X'), (f ▷ Y) ≫ e X' Y = e X Y ≫ (f ▷ Y))
    (hunit : ∀ Y : C, e (𝟙_ C) Y = 𝟙 (𝟙_ C ⊗ Y))
    (hR : ∀ Y Z : C,
      e (𝟙_ C) (Y ⊗ Z) ≫ (α_ (𝟙_ C) Y Z).inv =
        (α_ (𝟙_ C) Y Z).inv ≫ e (𝟙_ C ⊗ Y) Z ≫ (e (𝟙_ C) Y ▷ Z))
    (X Y : C) : e X Y = 𝟙 (X ⊗ Y) := by
  have hR0 := hR X Y
  rw [hunit (X ⊗ Y), hunit X, id_whiskerRight, id_comp, comp_id] at hR0
  have hR1 : 𝟙 ((𝟙_ C ⊗ X) ⊗ Y) = e (𝟙_ C ⊗ X) Y :=
    (cancel_epi (α_ (𝟙_ C) X Y).inv).mp (by simpa only [comp_id] using hR0)
  have hn := hnat (Y := Y) (λ_ X).hom
  rw [← hR1, id_comp] at hn
  exact (cancel_epi ((λ_ X).hom ▷ Y)).mp (by simpa only [comp_id] using hn)

/-- Every `IsEquivariantIdempotentCocycle` collapses identically to `e X Y = 𝟙 (X ⊗ Y)`. -/
theorem IsEquivariantIdempotentCocycle.eq_id {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] (e : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    [IsEquivariantIdempotentCocycle e] (X Y : C) : e X Y = 𝟙 (X ⊗ Y) :=
  idempotent_eq_id_of_left_axioms e
    (fun g ↦ IsEquivariantIdempotentCocycle.naturality_right e _ g)
    IsEquivariantIdempotentCocycle.tensorUnit_right
    (fun X' Y' ↦ IsEquivariantIdempotentCocycle.leftUnbalancedMult X' Y' (𝟙_ C))
    X Y

/-- `Prop`-valued mixin for a non-collapsing braided twisting cocycle `(E0)`, `(E1)`,
`(E_hex_L)`, and `(E_hex_R)`, obtained by replacing `(E2^α_L)+(B^α_L)` and `(E2^α_R)+(B^α_R)`
with the direct hexagon twisting laws. -/
class IsBraidedTwistingCocycle {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] (e : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y) : Prop where
  /-- `(E0)` Idempotence `e_{X,Y} ≫ e_{X,Y} = e_{X,Y}`. -/
  idempotent : ∀ X Y : C, e X Y ≫ e X Y = e X Y
  /-- `(E0)` Binaturality `(f ⊗ₘ g) ≫ e_{X',Y'} = e_{X,Y} ≫ (f ⊗ₘ g)`. -/
  naturality : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (f ⊗ₘ g) ≫ e X' Y' = e X Y ≫ (f ⊗ₘ g)
  /-- `(E1)` Right unit normalization `e_{X, 𝟙_ C} = 𝟙 (X ⊗ 𝟙_ C)`. -/
  tensorUnit_right : ∀ X : C, e X (𝟙_ C) = 𝟙 (X ⊗ 𝟙_ C)
  /-- `(E1)` Left unit normalization `e_{𝟙_ C, X} = 𝟙 (𝟙_ C ⊗ X)`. -/
  tensorUnit_left : ∀ X : C, e (𝟙_ C) X = 𝟙 (𝟙_ C ⊗ X)
  /-- `(E_hex_L)` Left braided-cocycle hexagon law. -/
  hexagonLeft : ∀ X Y Z : C,
      e (X ⊗ Y) Z ≫ (α_ X Y Z).hom ≫ (X ◁ (β_ Y Z).hom) ≫ (α_ X Z Y).inv =
        (α_ X Y Z).hom ≫ (X ◁ e Y Z) ≫ (X ◁ (β_ Y Z).hom) ≫ (α_ X Z Y).inv ≫
          (e X Z ▷ Y)
  /-- `(E_hex_R)` Right braided-cocycle hexagon law. -/
  hexagonRight : ∀ X Y Z : C,
      e X (Y ⊗ Z) ≫ (α_ X Y Z).inv ≫ ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom =
        (α_ X Y Z).inv ≫ (e X Y ▷ Z) ≫ ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫
          (Y ◁ e X Z)

attribute [reassoc] IsBraidedTwistingCocycle.idempotent IsBraidedTwistingCocycle.naturality
  IsBraidedTwistingCocycle.hexagonLeft IsBraidedTwistingCocycle.hexagonRight

/-- Any `IsEquivariantIdempotentCocycle` satisfies `IsBraidedTwistingCocycle`. -/
theorem isBraidedTwistingCocycle_of_equivariant {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [BraidedCategory.{v} C] (e : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    [IsEquivariantIdempotentCocycle e] : IsBraidedTwistingCocycle e where
  idempotent := IsEquivariantIdempotentCocycle.idempotent
  naturality := IsEquivariantIdempotentCocycle.naturality
  tensorUnit_right := IsEquivariantIdempotentCocycle.tensorUnit_right
  tensorUnit_left := IsEquivariantIdempotentCocycle.tensorUnit_left
  hexagonLeft X Y Z := by
    rw [IsEquivariantIdempotentCocycle.leftUnbalancedMult_assoc,
      IsEquivariantIdempotentCocycle.leftSliding]
  hexagonRight X Y Z := by
    rw [IsEquivariantIdempotentCocycle.rightUnbalancedMult_assoc,
      IsEquivariantIdempotentCocycle.rightSliding]

/-- Twist a braided monoidal category `C` by a braided twisting cocycle `e` (`(E0)`, `(E1)`,
`(E_hex_L)`, `(E_hex_R)`), setting `Λ = 𝟙 (𝟭 C)` and `σ_{X,Y} = e_{X,Y} ≫ (β_ X Y).hom`. -/
@[instance_reducible]
def twistByBraidedCocycle {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] (e : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    [IsBraidedTwistingCocycle e] : DistortedMonoidalCategory.{v} C where
  unitDistortion := 𝟙 (𝟭 C)
  distortion X Y := e X Y ≫ (β_ X Y).hom
  distortion_naturality {X X' Y Y'} f g := by
    rw [IsBraidedTwistingCocycle.naturality_assoc, BraidedCategory.braiding_naturality]
    simp only [assoc]
  distortion_tensorUnit_right X := by
    rw [IsBraidedTwistingCocycle.tensorUnit_right (e := e), id_comp, braiding_tensorUnit_right]
  distortion_tensorUnit_left X := by
    rw [IsBraidedTwistingCocycle.tensorUnit_left (e := e), id_comp, braiding_tensorUnit_left]
  unitDistortion_tensorUnit := rfl
  hexagon_left X Y Z := by
    rw [BraidedCategory.braiding_tensor_left_hom, IsBraidedTwistingCocycle.hexagonLeft_assoc]
    simp only [comp_whiskerRight_assoc, whiskerLeft_comp_assoc]
  hexagon_right X Y Z := by
    rw [BraidedCategory.braiding_tensor_right_hom, IsBraidedTwistingCocycle.hexagonRight_assoc]
    simp only [comp_whiskerRight_assoc, whiskerLeft_comp_assoc]
  unitDistortion_tensor X Y := by simp

@[simp]
theorem twistByBraidedCocycle_unitDistortion {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] (e : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    [IsBraidedTwistingCocycle e] :
    @DistortedMonoidalCategory.unitDistortion C _ _ (twistByBraidedCocycle e) = 𝟙 (𝟭 C) := by
  have h :
      @DistortedMonoidalCategory.unitDistortion C _ _ (twistByBraidedCocycle e) = 𝟙 (𝟭 C) := by
    change 𝟙 (𝟭 C) = 𝟙 (𝟭 C); rfl
  exact h

@[simp]
theorem twistByBraidedCocycle_distortion {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] (e : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    [IsBraidedTwistingCocycle e] (X Y : C) :
    @DistortedMonoidalCategory.distortion C _ _ (twistByBraidedCocycle e) X Y =
      e X Y ≫ (β_ X Y).hom := by
  have h :
      @DistortedMonoidalCategory.distortion C _ _ (twistByBraidedCocycle e) X Y =
        e X Y ≫ (β_ X Y).hom := by
    change e X Y ≫ (β_ X Y).hom = e X Y ≫ (β_ X Y).hom; rfl
  exact h

/-- Bundle `C` twisted by a braided twisting cocycle `e` into a `0`-cell in `DistMon`. -/
@[expose]
def DistMon.twistByBraidedCocycle {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] (e : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    [IsBraidedTwistingCocycle e] : DistMon.{v, u} where
  carrier := C
  distorted := Papers.arxiv_2511_17544.twistByBraidedCocycle e

section GradedWitness

open GradedObject GradedObject.Monoidal

/-- Scalar mask on `ℕ × ℕ` equal to `1` iff at least one degree is `0`, and `0` otherwise. -/
@[expose]
noncomputable def degZeroGuardScalar (k : Type u) [Semiring k] (i j : ℕ) : k :=
  if i = 0 ∨ j = 0 then 1 else 0

theorem degZeroGuardScalar_def (k : Type u) [Semiring k] :
    degZeroGuardScalar k = fun i j : ℕ ↦ if i = 0 ∨ j = 0 then (1 : k) else 0 := rfl

@[simp]
theorem degZeroGuardScalar_apply (k : Type u) [Semiring k] (i j : ℕ) :
    degZeroGuardScalar k i j = if i = 0 ∨ j = 0 then (1 : k) else 0 := rfl

private lemma degZeroGuardScalar_mul_self (k : Type u) [Semiring k] (i j : ℕ) :
    degZeroGuardScalar k i j * degZeroGuardScalar k i j = degZeroGuardScalar k i j := by
  by_cases h : i = 0 ∨ j = 0 <;> simp [h]

private lemma degZeroGuardScalar_left_hex (k : Type u) [Semiring k] (i j l : ℕ) :
    degZeroGuardScalar k (i + j) l =
      degZeroGuardScalar k j l * degZeroGuardScalar k i l := by
  by_cases hl : l = 0 <;> by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [hl, hi, hj, Nat.add_eq_zero_iff]

private lemma degZeroGuardScalar_right_hex (k : Type u) [Semiring k] (i j l : ℕ) :
    degZeroGuardScalar k i (j + l) =
      degZeroGuardScalar k i j * degZeroGuardScalar k i l := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hl : l = 0 <;>
    simp [hi, hj, hl, Nat.add_eq_zero_iff]

@[reassoc]
private lemma ιTensorObj₃_whiskerLeft_braiding {I C : Type*} [AddCommMonoid I] [Category* C]
    [MonoidalCategory C] [BraidedCategory C] (X Y Z : GradedObject I C)
    [HasTensor Y Z] [HasTensor Z Y] [HasTensor X (Monoidal.tensorObj Y Z)]
    [HasTensor X (Monoidal.tensorObj Z Y)] (i j l n : I) (h : i + j + l = n) :
    ιTensorObj₃ X Y Z i j l n h ≫
        Monoidal.whiskerLeft X (Monoidal.braiding Y Z).hom n =
      (X i ◁ (β_ (Y j) (Z l)).hom) ≫
        ιTensorObj₃ X Z Y i l j n (by rw [add_assoc, add_comm l j, ← add_assoc, h]) := by
  rw [ιTensorObj₃_eq X Y Z i j l n h (j + l) rfl, assoc, Monoidal.whiskerLeft, ι_tensorHom,
    categoryOfGradedObjects_id, ← MonoidalCategory.id_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, id_comp]
  dsimp only [Monoidal.braiding]
  rw [ι_tensorObjDesc, MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_comp, assoc,
    ← ιTensorObj₃_eq X Z Y i l j n (by rw [add_assoc, add_comm l j, ← add_assoc, h])
      (j + l) (add_comm l j)]

@[reassoc]
private lemma ιTensorObj₃'_whiskerRight_braiding {I C : Type*} [AddCommMonoid I] [Category* C]
    [MonoidalCategory C] [BraidedCategory C] (X Y Z : GradedObject I C)
    [HasTensor X Y] [HasTensor Y X] [HasTensor (Monoidal.tensorObj X Y) Z]
    [HasTensor (Monoidal.tensorObj Y X) Z] (i j l n : I) (h : i + j + l = n) :
    ιTensorObj₃' X Y Z i j l n h ≫
        Monoidal.whiskerRight (Monoidal.braiding X Y).hom Z n =
      ((β_ (X i) (Y j)).hom ▷ Z l) ≫
        ιTensorObj₃' Y X Z j i l n (by rw [add_comm j i, h]) := by
  rw [ιTensorObj₃'_eq X Y Z i j l n h (i + j) rfl, assoc, Monoidal.whiskerRight, ι_tensorHom,
    categoryOfGradedObjects_id, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, id_comp]
  dsimp only [Monoidal.braiding]
  rw [ι_tensorObjDesc, MonoidalCategory.tensorHom_id, MonoidalCategory.comp_whiskerRight, assoc,
    ← ιTensorObj₃'_eq Y X Z j i l n (by rw [add_comm j i, h]) (i + j) (add_comm j i)]

open PaperLib.CategoryTheory.GradedObject in
private lemma ιTensorObj_single_isIso {I C : Type*} [AddMonoid I] [DecidableEq I]
    [Category* C] [MonoidalCategory C] [Limits.HasInitial C]
    [∀ X : C, Limits.PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
    [∀ X : C, Limits.PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
    (i j n : I) (h : i + j = n) (A B : C) [HasTensor ((single i).obj A) ((single j).obj B)] :
    IsIso (ιTensorObj ((single i).obj A) ((single j).obj B) i j n h) := by
  have hcomp :
      ιTensorObj ((single i).obj A) ((single j).obj B) i j n h ≫
          (singleTensorSingleIsoOfEq i j n h A B).hom n =
        ((singleObjApplyIso i A).hom ⊗ₘ (singleObjApplyIso j B).hom) ≫
          (singleObjApplyIso n (A ⊗ B)).inv :=
    ιTensorObj_singleTensorSingleIsoOfEq_hom i j n h A B
  have hR : IsIso ((singleTensorSingleIsoOfEq i j n h A B).hom n) :=
    ((eval n).mapIso (singleTensorSingleIsoOfEq i j n h A B)).isIso_hom
  have hRHS :
      IsIso (((singleObjApplyIso i A).hom ⊗ₘ (singleObjApplyIso j B).hom) ≫
        (singleObjApplyIso n (A ⊗ B)).inv) := by
    infer_instance
  rw [← hcomp] at hRHS
  exact IsIso.of_isIso_comp_right _ ((singleTensorSingleIsoOfEq i j n h A B).hom n)

private lemma false_of_isIso_zero_moduleCat {k : Type u} [CommRing k] [Nontrivial k]
    {X Y : ModuleCat.{u} k} (e : ModuleCat.of k k ≅ X) (h : IsIso (0 : X ⟶ Y)) : False := by
  have hid : 𝟙 X = 0 := by
    have hinv : (0 : X ⟶ Y) ≫ inv (0 : X ⟶ Y) = 𝟙 X := IsIso.hom_inv_id _
    simpa only [Limits.zero_comp] using hinv.symm
  have hidk : 𝟙 (ModuleCat.of k k) = 0 := by
    calc 𝟙 (ModuleCat.of k k) = e.hom ≫ 𝟙 X ≫ e.inv := by simp
      _ = e.hom ≫ 0 ≫ e.inv := by rw [hid]
      _ = 0 := by simp
  have h1 :
      (𝟙 (ModuleCat.of k k) : ModuleCat.of k k ⟶ ModuleCat.of k k).hom (1 : k) =
        (0 : ModuleCat.of k k ⟶ ModuleCat.of k k).hom (1 : k) :=
    congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k ↦ f.hom (1 : k)) hidk
  simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h1
  exact one_ne_zero h1

private noncomputable def singlePairIsoBase {I : Type*} {k : Type u} [CommRing k] [DecidableEq I]
    (i j : I) :
    ModuleCat.of k k ≅
      ((single i).obj (ModuleCat.of k k) i) ⊗ ((single j).obj (ModuleCat.of k k) j) :=
  (λ_ (ModuleCat.of k k)).symm ≪≫
    (((singleObjApplyIso i (ModuleCat.of k k)).symm) ⊗ᵢ
      ((singleObjApplyIso j (ModuleCat.of k k)).symm))

section DegZeroGuardDefs

variable {k : Type u} [CommRing k]

/-- Degree-zero guard projector `e_{V,W}` on `GradedObject ℕ (ModuleCat.{u} k)`: acts as the
identity on summands `V_i ⊗ W_j` with `i = 0 ∨ j = 0`, and as `0` whenever `i ≠ 0` and `j ≠ 0`. -/
noncomputable def degZeroGuardProjector (V W : GradedObject ℕ (ModuleCat.{u} k)) :
    V ⊗ W ⟶ V ⊗ W :=
  scaleTensorObj V W (degZeroGuardScalar k)

theorem degZeroGuardProjector_def (V W : GradedObject ℕ (ModuleCat.{u} k)) :
    degZeroGuardProjector V W = scaleTensorObj V W (degZeroGuardScalar k) := by
  have h : degZeroGuardProjector V W = scaleTensorObj V W (degZeroGuardScalar k) := by
    change scaleTensorObj V W (degZeroGuardScalar k) = scaleTensorObj V W (degZeroGuardScalar k)
    rfl
  exact h

@[simp]
theorem degZeroGuardProjector_apply (V W : GradedObject ℕ (ModuleCat.{u} k)) (n : ℕ) :
    degZeroGuardProjector V W n = scaleTensorObj V W (degZeroGuardScalar k) n := by
  have h : degZeroGuardProjector V W n = scaleTensorObj V W (degZeroGuardScalar k) n := by
    change scaleTensorObj V W (degZeroGuardScalar k) n =
      scaleTensorObj V W (degZeroGuardScalar k) n
    rfl
  exact h

/-- `(E0)` Idempotence of `degZeroGuardProjector`. -/
theorem degZeroGuardProjector_comp_self (V W : GradedObject ℕ (ModuleCat.{u} k)) :
    degZeroGuardProjector V W ≫ degZeroGuardProjector V W = degZeroGuardProjector V W := by
  rw [degZeroGuardProjector_def, scaleTensorObj_comp]
  congr 1
  funext i j
  exact degZeroGuardScalar_mul_self k i j

/-- `(E0)` Binaturality of `degZeroGuardProjector`. -/
@[reassoc]
theorem degZeroGuardProjector_naturality {V V' W W' : GradedObject ℕ (ModuleCat.{u} k)}
    (f : V ⟶ V') (g : W ⟶ W') :
    (f ⊗ₘ g) ≫ degZeroGuardProjector V' W' = degZeroGuardProjector V W ≫ (f ⊗ₘ g) :=
  tensorHom_scaleTensorObj f g (degZeroGuardScalar k)

/-- `(E1)` Right unit normalization of `degZeroGuardProjector`. -/
theorem degZeroGuardProjector_tensorUnit_right (V : GradedObject ℕ (ModuleCat.{u} k)) :
    degZeroGuardProjector V (𝟙_ (GradedObject ℕ (ModuleCat.{u} k))) =
      𝟙 (V ⊗ 𝟙_ (GradedObject ℕ (ModuleCat.{u} k))) := by
  change scaleTensorObj V (Monoidal.tensorUnit : GradedObject ℕ (ModuleCat.{u} k))
      (degZeroGuardScalar k) = 𝟙 (Monoidal.tensorObj V Monoidal.tensorUnit)
  exact scaleTensorObj_tensorUnit_right V (degZeroGuardScalar k) (fun i ↦ by simp)

/-- `(E1)` Left unit normalization of `degZeroGuardProjector`. -/
theorem degZeroGuardProjector_tensorUnit_left (V : GradedObject ℕ (ModuleCat.{u} k)) :
    degZeroGuardProjector (𝟙_ (GradedObject ℕ (ModuleCat.{u} k))) V =
      𝟙 (𝟙_ (GradedObject ℕ (ModuleCat.{u} k)) ⊗ V) := by
  change scaleTensorObj (Monoidal.tensorUnit : GradedObject ℕ (ModuleCat.{u} k)) V
      (degZeroGuardScalar k) = 𝟙 (Monoidal.tensorObj Monoidal.tensorUnit V)
  exact scaleTensorObj_tensorUnit_left V (degZeroGuardScalar k) (fun i ↦ by simp)

/-- `(E_hex_L)` Left braided-cocycle hexagon law for `degZeroGuardProjector`. -/
theorem degZeroGuardProjector_hexagonLeft (V W Z : GradedObject ℕ (ModuleCat.{u} k)) :
    degZeroGuardProjector (V ⊗ W) Z ≫ (α_ V W Z).hom ≫ (V ◁ (β_ W Z).hom) ≫
        (α_ V Z W).inv =
      (α_ V W Z).hom ≫ (V ◁ degZeroGuardProjector W Z) ≫ (V ◁ (β_ W Z).hom) ≫
        (α_ V Z W).inv ≫ (degZeroGuardProjector V Z ▷ W) := by
  funext n
  apply tensorObj₃'_ext
  intro i j l h
  dsimp only [degZeroGuardProjector]
  change ιTensorObj₃' V W Z i j l n h ≫
      scaleTensorObj (Monoidal.tensorObj V W) Z (degZeroGuardScalar k) n ≫
      (Monoidal.associator V W Z).hom n ≫
      Monoidal.whiskerLeft V (Monoidal.braiding W Z).hom n ≫
      (Monoidal.associator V Z W).inv n =
    ιTensorObj₃' V W Z i j l n h ≫
      (Monoidal.associator V W Z).hom n ≫
      Monoidal.tensorHom (𝟙 V) (scaleTensorObj W Z (degZeroGuardScalar k)) n ≫
      Monoidal.whiskerLeft V (Monoidal.braiding W Z).hom n ≫
      (Monoidal.associator V Z W).inv n ≫
      Monoidal.tensorHom (scaleTensorObj V Z (degZeroGuardScalar k)) (𝟙 W) n
  rw [ιTensorObj₃'_scaleTensorObj_assoc, Linear.smul_comp, ιTensorObj₃'_associator_hom_assoc,
    ιTensorObj₃_whiskerLeft_braiding_assoc, ιTensorObj₃_associator_inv]
  rw [ιTensorObj₃'_associator_hom_assoc, ιTensorObj₃_tensorHom_scaleTensorObj_assoc,
    Linear.smul_comp, ιTensorObj₃_whiskerLeft_braiding_assoc, ιTensorObj₃_associator_inv_assoc,
    ιTensorObj₃'_tensorHom_scaleTensorObj]
  simp only [Linear.comp_smul, smul_smul, degZeroGuardScalar_left_hex]

/-- `(E_hex_R)` Right braided-cocycle hexagon law for `degZeroGuardProjector`. -/
theorem degZeroGuardProjector_hexagonRight (V W Z : GradedObject ℕ (ModuleCat.{u} k)) :
    degZeroGuardProjector V (W ⊗ Z) ≫ (α_ V W Z).inv ≫ ((β_ V W).hom ▷ Z) ≫
        (α_ W V Z).hom =
      (α_ V W Z).inv ≫ (degZeroGuardProjector V W ▷ Z) ≫ ((β_ V W).hom ▷ Z) ≫
        (α_ W V Z).hom ≫ (W ◁ degZeroGuardProjector V Z) := by
  funext n
  apply tensorObj₃_ext
  intro i j l h
  dsimp only [degZeroGuardProjector]
  change ιTensorObj₃ V W Z i j l n h ≫
      scaleTensorObj V (Monoidal.tensorObj W Z) (degZeroGuardScalar k) n ≫
      (Monoidal.associator V W Z).inv n ≫
      Monoidal.whiskerRight (Monoidal.braiding V W).hom Z n ≫
      (Monoidal.associator W V Z).hom n =
    ιTensorObj₃ V W Z i j l n h ≫
      (Monoidal.associator V W Z).inv n ≫
      Monoidal.tensorHom (scaleTensorObj V W (degZeroGuardScalar k)) (𝟙 Z) n ≫
      Monoidal.whiskerRight (Monoidal.braiding V W).hom Z n ≫
      (Monoidal.associator W V Z).hom n ≫
      Monoidal.tensorHom (𝟙 W) (scaleTensorObj V Z (degZeroGuardScalar k)) n
  rw [ιTensorObj₃_scaleTensorObj_assoc, Linear.smul_comp, ιTensorObj₃_associator_inv_assoc,
    ιTensorObj₃'_whiskerRight_braiding_assoc, ιTensorObj₃'_associator_hom]
  rw [ιTensorObj₃_associator_inv_assoc, ιTensorObj₃'_tensorHom_scaleTensorObj_assoc,
    Linear.smul_comp, ιTensorObj₃'_whiskerRight_braiding_assoc, ιTensorObj₃'_associator_hom_assoc,
    ιTensorObj₃_tensorHom_scaleTensorObj]
  simp only [Linear.comp_smul, smul_smul, degZeroGuardScalar_right_hex]

/-- `degZeroGuardProjector` is a braided twisting cocycle on `GradedObject ℕ (ModuleCat.{u} k)`
satisfying `(E0)`, `(E1)`, `(E_hex_L)`, and `(E_hex_R)`. -/
theorem isBraidedTwistingCocycle_degZeroGuardProjector :
    IsBraidedTwistingCocycle (degZeroGuardProjector (k := k)) where
  idempotent := degZeroGuardProjector_comp_self
  naturality := degZeroGuardProjector_naturality
  tensorUnit_right := degZeroGuardProjector_tensorUnit_right
  tensorUnit_left := degZeroGuardProjector_tensorUnit_left
  hexagonLeft := degZeroGuardProjector_hexagonLeft
  hexagonRight := degZeroGuardProjector_hexagonRight

end DegZeroGuardDefs

/-- Explicit distorted monoidal category on `GradedObject ℕ (ModuleCat.{u} k)` twisted by
`degZeroGuardProjector` (not registered as a global instance). -/
@[instance_reducible]
noncomputable def degZeroGuardDistorted (k : Type u) [CommRing k] :
    DistortedMonoidalCategory.{u} (GradedObject ℕ (ModuleCat.{u} k)) :=
  let _ : IsBraidedTwistingCocycle (degZeroGuardProjector (k := k)) :=
    isBraidedTwistingCocycle_degZeroGuardProjector
  twistByBraidedCocycle (degZeroGuardProjector (k := k))

@[simp]
theorem degZeroGuardDistorted_distortion (k : Type u) [CommRing k]
    (V W : GradedObject ℕ (ModuleCat.{u} k)) :
    @DistortedMonoidalCategory.distortion (GradedObject ℕ (ModuleCat.{u} k)) _ _
        (degZeroGuardDistorted k) V W =
      degZeroGuardProjector V W ≫ (β_ V W).hom := by
  have h :
      @DistortedMonoidalCategory.distortion (GradedObject ℕ (ModuleCat.{u} k)) _ _
          (degZeroGuardDistorted k) V W =
        degZeroGuardProjector V W ≫ (β_ V W).hom := by
    change degZeroGuardProjector V W ≫ (β_ V W).hom =
      degZeroGuardProjector V W ≫ (β_ V W).hom
    rfl
  exact h

/-- Bundled `0`-cell `DistMon` carrying the non-invertible `degZeroGuardProjector` twist on
`GradedObject ℕ (ModuleCat.{u} k)`. -/
@[expose]
noncomputable def degZeroGuardDistMon (k : Type u) [CommRing k] : DistMon.{u, u + 1} where
  carrier := GradedObject ℕ (ModuleCat.{u} k)
  distorted := degZeroGuardDistorted k

/-- On `V = (single 1).obj (ModuleCat.of k k)` over any nontrivial commutative ring `k`, the
binary distortion of `degZeroGuardDistorted k` on `V ⊗ V` is genuinely non-invertible. -/
theorem not_isIso_degZeroGuard_distortion {k : Type u} [CommRing k] [Nontrivial k] :
    let V : GradedObject ℕ (ModuleCat.{u} k) := (single (1 : ℕ)).obj (ModuleCat.of k k)
    ¬ IsIso (@DistortedMonoidalCategory.distortion (GradedObject ℕ (ModuleCat.{u} k)) _ _
      (degZeroGuardDistorted k) V V) := by
  intro V hiso
  have hiso2 :
      IsIso ((@DistortedMonoidalCategory.distortion (GradedObject ℕ (ModuleCat.{u} k)) _ _
        (degZeroGuardDistorted k) V V) 2) :=
    ((eval 2).mapIso (asIso (@DistortedMonoidalCategory.distortion
      (GradedObject ℕ (ModuleCat.{u} k)) _ _ (degZeroGuardDistorted k) V V))).isIso_hom
  have hzero :
      ιTensorObj V V 1 1 2 rfl ≫
        (@DistortedMonoidalCategory.distortion (GradedObject ℕ (ModuleCat.{u} k)) _ _
          (degZeroGuardDistorted k) V V) 2 = 0 := by
    rw [degZeroGuardDistorted_distortion]
    change ιTensorObj V V 1 1 2 rfl ≫ degZeroGuardProjector V V 2 ≫ (β_ V V).hom 2 = 0
    rw [degZeroGuardProjector_apply, ι_scaleTensorObj_assoc]
    have hs : degZeroGuardScalar k 1 1 = (0 : k) := by simp
    rw [hs, zero_smul, Limits.zero_comp]
  have _ : IsIso (ιTensorObj V V 1 1 2 rfl) := ιTensorObj_single_isIso 1 1 2 rfl _ _
  have hisoZero :
      IsIso (0 : V 1 ⊗ V 1 ⟶ (V ⊗ V) 2) := by
    rw [← hzero]
    infer_instance
  exact false_of_isIso_zero_moduleCat (singlePairIsoBase 1 1) hisoZero

end GradedWitness

end CollapseAndBraidedCocycle

end Papers.arxiv_2511_17544
