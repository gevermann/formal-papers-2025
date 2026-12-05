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

public import PaperLib.Algebra.Superalgebra.CategoricalSupergeometry.KoszulBraiding
public import Mathlib.CategoryTheory.GradedObject.Braiding
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Papers.arxiv_2511_17544.Defs
public import Papers.arxiv_2511_17544.IdempotentTwist

import PaperLib.CategoryTheory.Monoidal.GradedObject.SingleMonoidal
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# Super-Parity Projector and Erratum Counterexamples (`Example 5.3`)

This module formalizes Example 5.3 of Joaquim Reizi Higuchi, *The Strict
2-Category Structure of Distorted Monoidal Categories* (`arXiv:2511.17544`), over standard Lean
axioms, continuing `Papers.arxiv_2511_17544.IdempotentTwist`.

## Main declarations

* `Papers.arxiv_2511_17544.superParityProjector`,
  `Papers.arxiv_2511_17544.super_triple_vanish_iff`,
  `Papers.arxiv_2511_17544.superParityProjector_balanced_assoc`,
  `Papers.arxiv_2511_17544.superParityProjector_balanced_assoc_inv`: the parity projector on
  `CategoryTheory.GradedObject.SuperGradedObject (ModuleCat.{u} k)` (`Example 5.3`), satisfying
  `(E0)`, `(E1)`, and the balanced associativity law `(E2_bal)`.
* `Papers.arxiv_2511_17544.not_leftSliding_superParityProjector`,
  `Papers.arxiv_2511_17544.not_rightSliding_superParityProjector`,
  `Papers.arxiv_2511_17544.not_hexagonLeft_superParityDistortion`,
  `Papers.arxiv_2511_17544.not_hexagonRight_superParityDistortion`,
  `Papers.arxiv_2511_17544.not_exists_distorted_superParityDistortion`: refutations showing that
  `superParityProjector` violates `(B^α_L)`, `(B^α_R)`, and `(D3)`.
* `Papers.arxiv_2511_17544.not_leftUnbalancedMult_superParityProjector`,
  `Papers.arxiv_2511_17544.not_rightUnbalancedMult_superParityProjector`,
  `Papers.arxiv_2511_17544.not_isEquivariantIdempotentCocycle_superParityProjector`: source
  erratum counterexamples refuting `(E2^α_L)` and `(E2^α_R)` on `superParityProjector`.

## Source correspondence

`T1.tex`, Section 5 (`\label{ex:super-e}`, lines 954–1017).

## Formalization Notes

In `Example 5.3` (`T1.tex:989, 1014`), the paper states that `(E2^α_L)` and `(E2^α_R)` hold
for `superParityProjector` after inserting associators. In fact, `T1.tex:979-988` verifies the
balanced associativity law `(E2_bal)` (`superParityProjector_balanced_assoc`), whereas both
unbalanced laws `(E2^α_L)` and `(E2^α_R)` fail on `superParityProjector`
(`not_leftUnbalancedMult_superParityProjector`,
`not_rightUnbalancedMult_superParityProjector`).
-/

public section

namespace Papers.arxiv_2511_17544

open CategoryTheory Category MonoidalCategory BraidedCategory GradedObject GradedObject.Monoidal
open PaperLib.CategoryTheory.GradedObject PaperLib.CategoryTheory.GradedObject.Monoidal

universe u

section SingleHelpers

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

private lemma ιTensorObj₃_single_isIso {I C : Type*} [AddMonoid I] [DecidableEq I]
    [Category* C] [MonoidalCategory C] [Limits.HasInitial C]
    [∀ X : C, Limits.PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
    [∀ X : C, Limits.PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
    (i j l n : I) (h : i + j + l = n) (A B D : C)
    [HasTensor ((single j).obj B) ((single l).obj D)]
    [HasTensor ((single i).obj A) (Monoidal.tensorObj ((single j).obj B) ((single l).obj D))]
    [HasTensor ((single i).obj A) ((single (j + l)).obj (B ⊗ D))] :
    IsIso (ιTensorObj₃ ((single i).obj A) ((single j).obj B) ((single l).obj D) i j l n h) := by
  rw [ιTensorObj₃_eq _ _ _ i j l n h (j + l) rfl]
  have _ : IsIso (ιTensorObj ((single j).obj B) ((single l).obj D) j l (j + l) rfl) :=
    ιTensorObj_single_isIso j l (j + l) rfl B D
  have hnat := ι_tensorHom (𝟙 ((single i).obj A)) (singleTensorSingleIso j l B D).hom
    i (j + l) n (by rw [← add_assoc, h])
  rw [categoryOfGradedObjects_id] at hnat
  have hR :
      IsIso (Monoidal.tensorHom (𝟙 ((single i).obj A)) (singleTensorSingleIso j l B D).hom n) := by
    have heq :
        Monoidal.tensorHom (𝟙 ((single i).obj A)) (singleTensorSingleIso j l B D).hom =
          (Monoidal.tensorIso (Iso.refl ((single i).obj A))
            (singleTensorSingleIso j l B D)).hom := rfl
    rw [heq]
    exact ((eval n).mapIso
      (Monoidal.tensorIso (Iso.refl ((single i).obj A))
        (singleTensorSingleIso j l B D))).isIso_hom
  have hS :
      IsIso (((single i).obj A i ◁ (singleTensorSingleIso j l B D).hom (j + l)) ≫
        ιTensorObj ((single i).obj A) ((single (j + l)).obj (B ⊗ D)) i (j + l) n
          (by rw [← add_assoc, h])) := by
    have _ : IsIso ((singleTensorSingleIso j l B D).hom (j + l)) :=
      ((eval (j + l)).mapIso (singleTensorSingleIso j l B D)).isIso_hom
    have _ : IsIso (ιTensorObj ((single i).obj A) ((single (j + l)).obj (B ⊗ D)) i (j + l) n
        (by rw [← add_assoc, h])) :=
      ιTensorObj_single_isIso i (j + l) n (by rw [← add_assoc, h]) A (B ⊗ D)
    infer_instance
  rw [← id_tensorHom, ← hnat] at hS
  have _ :
      IsIso (ιTensorObj ((single i).obj A)
        (Monoidal.tensorObj ((single j).obj B) ((single l).obj D))
        i (j + l) n (by rw [← add_assoc, h])) :=
    IsIso.of_isIso_comp_right _
      (Monoidal.tensorHom (𝟙 ((single i).obj A)) (singleTensorSingleIso j l B D).hom n)
  infer_instance

private lemma ιTensorObj₃'_single_isIso {I C : Type*} [AddMonoid I] [DecidableEq I]
    [Category* C] [MonoidalCategory C] [Limits.HasInitial C]
    [∀ X : C, Limits.PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
    [∀ X : C, Limits.PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
    (i j l n : I) (h : i + j + l = n) (A B D : C)
    [HasTensor ((single i).obj A) ((single j).obj B)]
    [HasTensor (Monoidal.tensorObj ((single i).obj A) ((single j).obj B)) ((single l).obj D)]
    [HasTensor ((single (i + j)).obj (A ⊗ B)) ((single l).obj D)] :
    IsIso (ιTensorObj₃' ((single i).obj A) ((single j).obj B) ((single l).obj D) i j l n h) := by
  rw [ιTensorObj₃'_eq _ _ _ i j l n h (i + j) rfl]
  have _ : IsIso (ιTensorObj ((single i).obj A) ((single j).obj B) i j (i + j) rfl) :=
    ιTensorObj_single_isIso i j (i + j) rfl A B
  have hnat := ι_tensorHom (singleTensorSingleIso i j A B).hom (𝟙 ((single l).obj D))
    (i + j) l n h
  rw [categoryOfGradedObjects_id] at hnat
  have hR :
      IsIso (Monoidal.tensorHom (singleTensorSingleIso i j A B).hom (𝟙 ((single l).obj D)) n) := by
    have heq :
        Monoidal.tensorHom (singleTensorSingleIso i j A B).hom (𝟙 ((single l).obj D)) =
          (Monoidal.tensorIso (singleTensorSingleIso i j A B)
            (Iso.refl ((single l).obj D))).hom := rfl
    rw [heq]
    exact ((eval n).mapIso
      (Monoidal.tensorIso (singleTensorSingleIso i j A B)
        (Iso.refl ((single l).obj D)))).isIso_hom
  have hS :
      IsIso ((((singleTensorSingleIso i j A B).hom (i + j)) ▷ (single l).obj D l) ≫
        ιTensorObj ((single (i + j)).obj (A ⊗ B)) ((single l).obj D) (i + j) l n h) := by
    have _ : IsIso ((singleTensorSingleIso i j A B).hom (i + j)) :=
      ((eval (i + j)).mapIso (singleTensorSingleIso i j A B)).isIso_hom
    have _ : IsIso (ιTensorObj ((single (i + j)).obj (A ⊗ B)) ((single l).obj D) (i + j) l n h) :=
      ιTensorObj_single_isIso (i + j) l n h (A ⊗ B) D
    infer_instance
  rw [← tensorHom_id, ← hnat] at hS
  have _ :
      IsIso (ιTensorObj (Monoidal.tensorObj ((single i).obj A) ((single j).obj B))
        ((single l).obj D) (i + j) l n h) :=
    IsIso.of_isIso_comp_right _
      (Monoidal.tensorHom (singleTensorSingleIso i j A B).hom (𝟙 ((single l).obj D)) n)
  infer_instance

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

private noncomputable def singleTripleIsoLeftBase {I : Type*} {k : Type u} [CommRing k]
    [DecidableEq I] (i j l : I) :
    ModuleCat.of k k ≅
      (((single i).obj (ModuleCat.of k k) i) ⊗ ((single j).obj (ModuleCat.of k k) j)) ⊗
        ((single l).obj (ModuleCat.of k k) l) :=
  (λ_ (ModuleCat.of k k)).symm ≪≫ (singlePairIsoBase i j ⊗ᵢ (singleObjApplyIso l _).symm)

private noncomputable def singleTripleIsoRightBase {I : Type*} {k : Type u} [CommRing k]
    [DecidableEq I] (i j l : I) :
    ModuleCat.of k k ≅
      ((single i).obj (ModuleCat.of k k) i) ⊗
        (((single j).obj (ModuleCat.of k k) j) ⊗ ((single l).obj (ModuleCat.of k k) l)) :=
  singleTripleIsoLeftBase i j l ≪≫ (α_ _ _ _)

end SingleHelpers

section SuperParityExample

/-- Scalar mask on `ZMod 2 × ZMod 2` equal to `0` on `(1, 1)` and `1` on `(0, 0)`, `(0, 1)`,
`(1, 0)`. -/
@[expose]
noncomputable def superParityScalar (k : Type u) [Semiring k] (i j : ZMod 2) : k :=
  if i = 1 ∧ j = 1 then 0 else 1

theorem superParityScalar_def (k : Type u) [Semiring k] :
    superParityScalar k = fun i j : ZMod 2 ↦ if i = 1 ∧ j = 1 then (0 : k) else 1 := rfl

@[simp]
theorem superParityScalar_apply (k : Type u) [Semiring k] (i j : ZMod 2) :
    superParityScalar k i j = if i = 1 ∧ j = 1 then 0 else 1 := rfl

variable {k : Type u} [CommRing k]

private lemma superParityScalar_eq_one {i j : ZMod 2} (h : ¬ (i = 1 ∧ j = 1)) :
    superParityScalar k i j = 1 := by
  simp [h]

private lemma superParityScalar_one_one : superParityScalar k 1 1 = 0 := by
  simp

private lemma superParityScalar_mul_self (i j : ZMod 2) :
    superParityScalar k i j * superParityScalar k i j = superParityScalar k i j := by
  by_cases h : i = 1 ∧ j = 1 <;> simp [h]

/-- Parity projector `e_{V,W} : V ⊗ W ⟶ V ⊗ W` in `SuperGradedObject (ModuleCat.{u} k)`
acting as the identity on `(0, 0)`, `(0, 1)`, `(1, 0)` and zero on `V₁ ⊗ W₁` (`Example 5.3`). -/
noncomputable def superParityProjector (V W : SuperGradedObject (ModuleCat.{u} k)) :
    V ⊗ W ⟶ V ⊗ W :=
  scaleTensorObj V.toBicharacter.toGraded W.toBicharacter.toGraded (superParityScalar k)

theorem superParityProjector_def (V W : SuperGradedObject (ModuleCat.{u} k)) :
    superParityProjector V W =
      scaleTensorObj V.toBicharacter.toGraded W.toBicharacter.toGraded (superParityScalar k) := by
  have h :
      superParityProjector V W =
        scaleTensorObj V.toBicharacter.toGraded W.toBicharacter.toGraded
          (superParityScalar k) := by
    change scaleTensorObj V.toBicharacter.toGraded W.toBicharacter.toGraded
        (superParityScalar k) =
      scaleTensorObj V.toBicharacter.toGraded W.toBicharacter.toGraded (superParityScalar k)
    rfl
  exact h

@[simp]
theorem superParityProjector_apply (V W : SuperGradedObject (ModuleCat.{u} k)) (n : ZMod 2) :
    superParityProjector V W n =
      scaleTensorObj V.toBicharacter.toGraded W.toBicharacter.toGraded (superParityScalar k) n := by
  have h :
      superParityProjector V W n =
        scaleTensorObj V.toBicharacter.toGraded W.toBicharacter.toGraded
          (superParityScalar k) n := by
    change scaleTensorObj V.toBicharacter.toGraded W.toBicharacter.toGraded
        (superParityScalar k) n =
      scaleTensorObj V.toBicharacter.toGraded W.toBicharacter.toGraded (superParityScalar k) n
    rfl
  exact h

/-- `(E0)` Idempotence of `superParityProjector`. -/
theorem superParityProjector_comp_self (V W : SuperGradedObject (ModuleCat.{u} k)) :
    superParityProjector V W ≫ superParityProjector V W = superParityProjector V W := by
  change scaleTensorObj V.toBicharacter.toGraded W.toBicharacter.toGraded (superParityScalar k) ≫
      scaleTensorObj V.toBicharacter.toGraded W.toBicharacter.toGraded (superParityScalar k) =
    scaleTensorObj V.toBicharacter.toGraded W.toBicharacter.toGraded (superParityScalar k)
  rw [scaleTensorObj_comp]
  congr 1
  funext i j
  exact superParityScalar_mul_self i j

/-- `(E0)` Binaturality of `superParityProjector`. -/
@[reassoc]
theorem superParityProjector_naturality {V V' W W' : SuperGradedObject (ModuleCat.{u} k)}
    (f : V ⟶ V') (g : W ⟶ W') :
    (f ⊗ₘ g) ≫ superParityProjector V' W' = superParityProjector V W ≫ (f ⊗ₘ g) :=
  tensorHom_scaleTensorObj f g (superParityScalar k)

/-- `(E1)` Right unit normalization of `superParityProjector`. -/
theorem superParityProjector_tensorUnit_right (V : SuperGradedObject (ModuleCat.{u} k)) :
    superParityProjector V (𝟙_ (SuperGradedObject (ModuleCat.{u} k))) =
      𝟙 (V ⊗ 𝟙_ (SuperGradedObject (ModuleCat.{u} k))) := by
  change scaleTensorObj V.toBicharacter.toGraded
      (Monoidal.tensorUnit : GradedObject (ZMod 2) (ModuleCat.{u} k)) (superParityScalar k) =
    𝟙 (Monoidal.tensorObj V.toBicharacter.toGraded Monoidal.tensorUnit)
  exact scaleTensorObj_tensorUnit_right V.toBicharacter.toGraded (superParityScalar k)
    (fun _ ↦ superParityScalar_eq_one (fun ⟨_, h⟩ ↦ absurd h (by decide)))

/-- `(E1)` Left unit normalization of `superParityProjector`. -/
theorem superParityProjector_tensorUnit_left (V : SuperGradedObject (ModuleCat.{u} k)) :
    superParityProjector (𝟙_ (SuperGradedObject (ModuleCat.{u} k))) V =
      𝟙 (𝟙_ (SuperGradedObject (ModuleCat.{u} k)) ⊗ V) := by
  change scaleTensorObj (Monoidal.tensorUnit : GradedObject (ZMod 2) (ModuleCat.{u} k))
      V.toBicharacter.toGraded (superParityScalar k) =
    𝟙 (Monoidal.tensorObj Monoidal.tensorUnit V.toBicharacter.toGraded)
  exact scaleTensorObj_tensorUnit_left V.toBicharacter.toGraded (superParityScalar k)
    (fun _ ↦ superParityScalar_eq_one (fun ⟨h, _⟩ ↦ absurd h (by decide)))

/-- Boolean parity characterization (`T1.tex:977-989`): both the left-associated vanishing
condition `(a = 1 ∧ b = 1) ∨ (a + b = 1 ∧ c = 1)` and the right-associated vanishing condition
`(b = 1 ∧ c = 1) ∨ (a = 1 ∧ b + c = 1)` hold iff at least two of `a, b, c : ZMod 2` equal `1`.
-/
theorem super_triple_vanish_iff (a b c : ZMod 2) :
    (((a = 1 ∧ b = 1) ∨ (a + b = 1 ∧ c = 1)) ↔
        ((a = 1 ∧ b = 1) ∨ (a = 1 ∧ c = 1) ∨ (b = 1 ∧ c = 1))) ∧
      (((b = 1 ∧ c = 1) ∨ (a = 1 ∧ b + c = 1)) ↔
        ((a = 1 ∧ b = 1) ∨ (a = 1 ∧ c = 1) ∨ (b = 1 ∧ c = 1))) := by
  revert a b c
  decide

private lemma superParityScalar_balanced_triple (a b c : ZMod 2) :
    superParityScalar k a b * superParityScalar k (a + b) c =
      superParityScalar k a (b + c) * superParityScalar k b c := by
  rcases (by revert a; decide : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by revert b; decide : b = 0 ∨ b = 1) with rfl | rfl <;>
    rcases (by revert c; decide : c = 0 ∨ c = 1) with rfl | rfl <;>
    simp [superParityScalar_apply]

/-- `(E2_bal)` Balanced associativity law for `superParityProjector` (`T1.tex:979-989`). -/
theorem superParityProjector_balanced_assoc (V W Z : SuperGradedObject (ModuleCat.{u} k)) :
    (superParityProjector V W ▷ Z) ≫ superParityProjector (V ⊗ W) Z ≫ (α_ V W Z).hom =
      (α_ V W Z).hom ≫ superParityProjector V (W ⊗ Z) ≫ (V ◁ superParityProjector W Z) := by
  let Vg : GradedObject (ZMod 2) (ModuleCat.{u} k) := V.toBicharacter.toGraded
  let Wg : GradedObject (ZMod 2) (ModuleCat.{u} k) := W.toBicharacter.toGraded
  let Zg : GradedObject (ZMod 2) (ModuleCat.{u} k) := Z.toBicharacter.toGraded
  have h :
      Monoidal.tensorHom (scaleTensorObj Vg Wg (superParityScalar k)) (𝟙 Zg) ≫
          scaleTensorObj (Monoidal.tensorObj Vg Wg) Zg (superParityScalar k) ≫
          (Monoidal.associator Vg Wg Zg).hom =
        (Monoidal.associator Vg Wg Zg).hom ≫
          scaleTensorObj Vg (Monoidal.tensorObj Wg Zg) (superParityScalar k) ≫
          Monoidal.tensorHom (𝟙 Vg) (scaleTensorObj Wg Zg (superParityScalar k)) := by
    funext n
    apply tensorObj₃'_ext
    intro a b c hdeg
    change ιTensorObj₃' Vg Wg Zg a b c n hdeg ≫
        Monoidal.tensorHom (scaleTensorObj Vg Wg (superParityScalar k)) (𝟙 Zg) n ≫
        scaleTensorObj (Monoidal.tensorObj Vg Wg) Zg (superParityScalar k) n ≫
        (Monoidal.associator Vg Wg Zg).hom n =
      ιTensorObj₃' Vg Wg Zg a b c n hdeg ≫
        (Monoidal.associator Vg Wg Zg).hom n ≫
        scaleTensorObj Vg (Monoidal.tensorObj Wg Zg) (superParityScalar k) n ≫
        Monoidal.tensorHom (𝟙 Vg) (scaleTensorObj Wg Zg (superParityScalar k)) n
    rw [ιTensorObj₃'_tensorHom_scaleTensorObj_assoc, Linear.smul_comp,
      ιTensorObj₃'_scaleTensorObj_assoc, Linear.smul_comp, ιTensorObj₃'_associator_hom]
    rw [ιTensorObj₃'_associator_hom_assoc, ιTensorObj₃_scaleTensorObj_assoc,
      Linear.smul_comp, Linear.comp_smul, ιTensorObj₃_tensorHom_scaleTensorObj]
    simp only [Linear.comp_smul, smul_smul, superParityScalar_balanced_triple]
  exact h

/-- `(E2_bal)` Inverse-associator form of balanced associativity for `superParityProjector`. -/
theorem superParityProjector_balanced_assoc_inv (V W Z : SuperGradedObject (ModuleCat.{u} k)) :
    (V ◁ superParityProjector W Z) ≫ superParityProjector V (W ⊗ Z) ≫ (α_ V W Z).inv =
      (α_ V W Z).inv ≫ superParityProjector (V ⊗ W) Z ≫ (superParityProjector V W ▷ Z) := by
  have hcomm1 :
      (V ◁ superParityProjector W Z) ≫ superParityProjector V (W ⊗ Z) =
        superParityProjector V (W ⊗ Z) ≫ (V ◁ superParityProjector W Z) := by
    simpa only [id_tensorHom] using
      superParityProjector_naturality (𝟙 V) (superParityProjector W Z)
  have hcomm2 :
      superParityProjector (V ⊗ W) Z ≫ (superParityProjector V W ▷ Z) =
        (superParityProjector V W ▷ Z) ≫ superParityProjector (V ⊗ W) Z := by
    simpa only [tensorHom_id] using
      (superParityProjector_naturality (superParityProjector V W) (𝟙 Z)).symm
  rw [← assoc, hcomm1, assoc, hcomm2, ← cancel_epi (α_ V W Z).hom]
  have hbal := (superParityProjector_balanced_assoc V W Z).symm
  calc
    (α_ V W Z).hom ≫ superParityProjector V (W ⊗ Z) ≫
        (V ◁ superParityProjector W Z) ≫ (α_ V W Z).inv
      = ((α_ V W Z).hom ≫ superParityProjector V (W ⊗ Z) ≫
          (V ◁ superParityProjector W Z)) ≫ (α_ V W Z).inv := by
        simp only [assoc]
    _ = ((superParityProjector V W ▷ Z) ≫ superParityProjector (V ⊗ W) Z ≫
          (α_ V W Z).hom) ≫ (α_ V W Z).inv := by
        rw [hbal, assoc]
    _ = (superParityProjector V W ▷ Z) ≫ superParityProjector (V ⊗ W) Z := by
        simp only [assoc, Iso.hom_inv_id, comp_id]
    _ = (α_ V W Z).hom ≫ (α_ V W Z).inv ≫ (superParityProjector V W ▷ Z) ≫
          superParityProjector (V ⊗ W) Z := by
        simp only [Iso.hom_inv_id_assoc]

private def superHom {X Y : SuperGradedObject (ModuleCat.{u} k)} (f : X ⟶ Y) :
    X.toBicharacter.toGraded ⟶ Y.toBicharacter.toGraded := f

private lemma superHom_comp {X Y Z : SuperGradedObject (ModuleCat.{u} k)}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    superHom (f ≫ g) = superHom f ≫ superHom g := rfl

private lemma superHom_projector (X Y : SuperGradedObject (ModuleCat.{u} k)) :
    superHom (superParityProjector X Y) =
      scaleTensorObj X.toBicharacter.toGraded Y.toBicharacter.toGraded
        (superParityScalar k) := rfl

private lemma superHom_whiskerLeft {X Y₁ Y₂ : SuperGradedObject (ModuleCat.{u} k)}
    (f : Y₁ ⟶ Y₂) :
    superHom (X ◁ f) = Monoidal.tensorHom (𝟙 X.toBicharacter.toGraded) (superHom f) := rfl

private lemma superHom_whiskerRight {X₁ X₂ : SuperGradedObject (ModuleCat.{u} k)}
    (f : X₁ ⟶ X₂) {Y : SuperGradedObject (ModuleCat.{u} k)} :
    superHom (f ▷ Y) = Monoidal.tensorHom (superHom f) (𝟙 Y.toBicharacter.toGraded) := rfl

private lemma superHom_assoc_hom (X Y Z : SuperGradedObject (ModuleCat.{u} k)) :
    superHom (α_ X Y Z).hom =
      (Monoidal.associator X.toBicharacter.toGraded Y.toBicharacter.toGraded
        Z.toBicharacter.toGraded).hom := rfl

private lemma superHom_assoc_inv (X Y Z : SuperGradedObject (ModuleCat.{u} k)) :
    superHom (α_ X Y Z).inv =
      (Monoidal.associator X.toBicharacter.toGraded Y.toBicharacter.toGraded
        Z.toBicharacter.toGraded).inv := rfl

private noncomputable def gradedKoszulBraiding
    (X Y : GradedObject (ZMod 2) (ModuleCat.{u} k)) :
    Monoidal.tensorObj X Y ⟶ Monoidal.tensorObj Y X :=
  (twistedBraiding Superalgebra.koszulSign X Y).hom

private lemma superHom_braiding (V W : SuperGradedObject (ModuleCat.{u} k)) :
    superHom (β_ V W).hom =
      gradedKoszulBraiding V.toBicharacter.toGraded W.toBicharacter.toGraded := rfl

@[reassoc]
private lemma ιTensorObj_gradedKoszulBraiding
    (X Y : GradedObject (ZMod 2) (ModuleCat.{u} k)) (i j n : ZMod 2) (h : i + j = n) :
    ιTensorObj X Y i j n h ≫ gradedKoszulBraiding X Y n =
      (Superalgebra.koszulSign i j : ℤ) •
        ((β_ (X i) (Y j)).hom ≫ ιTensorObj Y X j i n (by rw [add_comm, h])) :=
  ιTensorObj_twistedBraiding_hom Superalgebra.koszulSign X Y i j n h

@[reassoc]
private lemma ιTensorObj₃_super_whiskerLeft_braiding (V W Z : SuperGradedObject (ModuleCat.{u} k))
    (i j l n : ZMod 2) (h : i + j + l = n) :
    ιTensorObj₃ V.toBicharacter.toGraded W.toBicharacter.toGraded Z.toBicharacter.toGraded
        i j l n h ≫
        (Monoidal.tensorHom (𝟙 V.toBicharacter.toGraded)
          (gradedKoszulBraiding W.toBicharacter.toGraded Z.toBicharacter.toGraded)) n =
      (Superalgebra.koszulSign j l : ℤ) •
        ((V.toBicharacter.toGraded i ◁
            (β_ (W.toBicharacter.toGraded j) (Z.toBicharacter.toGraded l)).hom) ≫
          ιTensorObj₃ V.toBicharacter.toGraded Z.toBicharacter.toGraded W.toBicharacter.toGraded
            i l j n (by rw [add_assoc, add_comm l j, ← add_assoc, h])) := by
  rw [ιTensorObj₃_eq _ _ _ i j l n h (j + l) rfl, assoc, ι_tensorHom,
    categoryOfGradedObjects_id, ← MonoidalCategory.id_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, id_comp,
    ιTensorObj_gradedKoszulBraiding W.toBicharacter.toGraded
      Z.toBicharacter.toGraded j l (j + l) rfl,
    MonoidalCategory.id_tensorHom, CategoryTheory.whiskerLeft_zsmul, Linear.smul_comp,
    MonoidalCategory.whiskerLeft_comp, assoc]
  congr 2
  rw [← ιTensorObj₃_eq _ _ _ i l j n (by rw [add_assoc, add_comm l j, ← add_assoc, h])
    (j + l) (add_comm l j)]

@[reassoc]
private lemma ιTensorObj₃'_super_whiskerRight_braiding
    (V W Z : SuperGradedObject (ModuleCat.{u} k)) (i j l n : ZMod 2) (h : i + j + l = n) :
    ιTensorObj₃' V.toBicharacter.toGraded W.toBicharacter.toGraded Z.toBicharacter.toGraded
        i j l n h ≫
        (Monoidal.tensorHom
          (gradedKoszulBraiding V.toBicharacter.toGraded W.toBicharacter.toGraded)
          (𝟙 Z.toBicharacter.toGraded)) n =
      (Superalgebra.koszulSign i j : ℤ) •
        (((β_ (V.toBicharacter.toGraded i) (W.toBicharacter.toGraded j)).hom ▷
            Z.toBicharacter.toGraded l) ≫
          ιTensorObj₃' W.toBicharacter.toGraded V.toBicharacter.toGraded Z.toBicharacter.toGraded
            j i l n (by rw [add_comm j i, h])) := by
  rw [ιTensorObj₃'_eq _ _ _ i j l n h (i + j) rfl, assoc, ι_tensorHom,
    categoryOfGradedObjects_id, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, id_comp,
    ιTensorObj_gradedKoszulBraiding V.toBicharacter.toGraded
      W.toBicharacter.toGraded i j (i + j) rfl,
    MonoidalCategory.tensorHom_id, CategoryTheory.zsmul_whiskerRight, Linear.smul_comp,
    MonoidalCategory.comp_whiskerRight, assoc]
  congr 2
  rw [← ιTensorObj₃'_eq _ _ _ j i l n (by rw [add_comm j i, h]) (i + j) (add_comm j i)]

@[reassoc]
private lemma ιTensorObj₃'_gradedBraiding_left
    (X Y Z : GradedObject (ZMod 2) (ModuleCat.{u} k)) (i j l m n : ZMod 2)
    (hm : i + j = m) (h : i + j + l = n) :
    ιTensorObj₃' X Y Z i j l n h ≫
      (scaleTensorObj (Monoidal.tensorObj X Y) Z (superParityScalar k) ≫
        gradedKoszulBraiding (Monoidal.tensorObj X Y) Z) n =
      superParityScalar k (i + j) l • ((Superalgebra.koszulSign m l : ℤ) •
        ((β_ (X i ⊗ Y j) (Z l)).hom ≫
          (Z l ◁ ιTensorObj X Y i j m hm) ≫
          ιTensorObj Z (Monoidal.tensorObj X Y) l m n (by rw [add_comm, ← hm, h]))) := by
  rw [categoryOfGradedObjects_comp, ιTensorObj₃'_scaleTensorObj_assoc, Linear.smul_comp,
    ιTensorObj₃'_eq X Y Z i j l n h m hm, assoc, ιTensorObj_gradedKoszulBraiding,
    Linear.comp_smul, BraidedCategory.braiding_naturality_left_assoc]

@[reassoc]
private lemma ιTensorObj₃_gradedBraiding_right
    (X Y Z : GradedObject (ZMod 2) (ModuleCat.{u} k)) (i j l m n : ZMod 2)
    (hm : j + l = m) (h : i + j + l = n) :
    ιTensorObj₃ X Y Z i j l n h ≫
      (scaleTensorObj X (Monoidal.tensorObj Y Z) (superParityScalar k) ≫
        gradedKoszulBraiding X (Monoidal.tensorObj Y Z)) n =
      superParityScalar k i (j + l) • ((Superalgebra.koszulSign i m : ℤ) •
        ((β_ (X i) (Y j ⊗ Z l)).hom ≫
          (ιTensorObj Y Z j l m hm ▷ X i) ≫
          ιTensorObj (Monoidal.tensorObj Y Z) X m i n
            (by rw [add_comm, ← hm, ← add_assoc, h]))) := by
  rw [categoryOfGradedObjects_comp, ιTensorObj₃_scaleTensorObj_assoc, Linear.smul_comp,
    ιTensorObj₃_eq X Y Z i j l n h m hm, assoc, ιTensorObj_gradedKoszulBraiding,
    Linear.comp_smul, BraidedCategory.braiding_naturality_right_assoc]

/-- Failure of `(B^α_L)` for `superParityProjector` on `V = W = single 1`, `Z = single 0`
(`Example 5.3`). -/
theorem not_leftSliding_superParityProjector [Nontrivial k] :
    let V : SuperGradedObject (ModuleCat.{u} k) :=
      (single (1 : ZMod 2)).obj (ModuleCat.of k k)
    let Z : SuperGradedObject (ModuleCat.{u} k) :=
      (single (0 : ZMod 2)).obj (ModuleCat.of k k)
    superParityProjector V (V ⊗ Z) ≫ (V ◁ superParityProjector V Z) ≫
        (V ◁ (β_ V Z).hom) ≫ (α_ V Z V).inv ≠
      (V ◁ superParityProjector V Z) ≫ (V ◁ (β_ V Z).hom) ≫ (α_ V Z V).inv ≫
        (superParityProjector V Z ▷ V) := by
  intro V Z heq
  let Vg : GradedObject (ZMod 2) (ModuleCat.{u} k) := V.toBicharacter.toGraded
  let Zg : GradedObject (ZMod 2) (ModuleCat.{u} k) := Z.toBicharacter.toGraded
  have h110 : (1 : ZMod 2) + 1 + 0 = 0 := by decide
  have h101 : (1 : ZMod 2) + 0 + 1 = 0 := by decide
  have h0 := congrArg (fun φ : V ⊗ (V ⊗ Z) ⟶ (V ⊗ Z) ⊗ V ↦
    ιTensorObj₃ Vg Vg Zg 1 1 0 0 h110 ≫ (superHom φ) 0) heq
  rw [superHom_comp, superHom_comp, superHom_comp, superHom_comp, superHom_comp, superHom_comp,
    superHom_projector V (V ⊗ Z),
    superHom_whiskerLeft (superParityProjector V Z),
    superHom_projector V Z, superHom_whiskerLeft (β_ V Z).hom, superHom_braiding V Z,
    superHom_assoc_inv,
    superHom_whiskerRight (superParityProjector V Z),
    superHom_projector V Z] at h0
  change ιTensorObj₃ Vg Vg Zg 1 1 0 0 h110 ≫
      scaleTensorObj Vg (Monoidal.tensorObj Vg Zg) (superParityScalar k) 0 ≫
      Monoidal.tensorHom (𝟙 Vg) (scaleTensorObj Vg Zg (superParityScalar k)) 0 ≫
      (Monoidal.tensorHom (𝟙 Vg) (gradedKoszulBraiding Vg Zg)) 0 ≫
      (Monoidal.associator Vg Zg Vg).inv 0 =
    ιTensorObj₃ Vg Vg Zg 1 1 0 0 h110 ≫
      Monoidal.tensorHom (𝟙 Vg) (scaleTensorObj Vg Zg (superParityScalar k)) 0 ≫
      (Monoidal.tensorHom (𝟙 Vg) (gradedKoszulBraiding Vg Zg)) 0 ≫
      (Monoidal.associator Vg Zg Vg).inv 0 ≫
      Monoidal.tensorHom (scaleTensorObj Vg Zg (superParityScalar k)) (𝟙 Vg) 0 at h0
  rw [ιTensorObj₃_scaleTensorObj_assoc,
    show superParityScalar k 1 ((1 : ZMod 2) + 0) = (0 : k) from superParityScalar_one_one,
    zero_smul, Limits.zero_comp,
    ιTensorObj₃_tensorHom_scaleTensorObj_assoc,
    show superParityScalar k 1 0 = (1 : k) from
      superParityScalar_eq_one (fun ⟨_, h⟩ ↦ absurd h (by decide)),
    one_smul,
    ιTensorObj₃_super_whiskerLeft_braiding_assoc,
    show Superalgebra.koszulSign 1 0 = 1 by decide, Units.val_one, one_smul, assoc] at h0
  dsimp only [Vg, Zg] at h0
  rw [ιTensorObj₃_associator_inv_assoc, ιTensorObj₃'_tensorHom_scaleTensorObj,
    show superParityScalar k 1 0 = (1 : k) from
      superParityScalar_eq_one (fun ⟨_, h⟩ ↦ absurd h (by decide)),
    one_smul] at h0
  have _ :
      IsIso (ιTensorObj₃' V.toBicharacter.toGraded Z.toBicharacter.toGraded
        V.toBicharacter.toGraded 1 0 1 0 h101) :=
    ιTensorObj₃'_single_isIso 1 0 1 0 h101 _ _ _
  have hiso' :
      IsIso ((V.toBicharacter.toGraded 1 ◁
          (β_ (V.toBicharacter.toGraded 1) (Z.toBicharacter.toGraded 0)).hom) ≫
        (α_ (V.toBicharacter.toGraded 1) (Z.toBicharacter.toGraded 0)
          (V.toBicharacter.toGraded 1)).inv ≫
        ιTensorObj₃' V.toBicharacter.toGraded Z.toBicharacter.toGraded
          V.toBicharacter.toGraded 1 0 1 0
          (by rw [add_assoc, add_comm 0 1, ← add_assoc, h110])) := by
    infer_instance
  exact false_of_isIso_zero_moduleCat (singleTripleIsoRightBase 1 1 0)
    ((congrArg IsIso h0).mpr hiso')

/-- Failure of `(B^α_R)` for `superParityProjector` on `V = single 0`, `W = Z = single 1`
(`Example 5.3`). -/
theorem not_rightSliding_superParityProjector [Nontrivial k] :
    let V : SuperGradedObject (ModuleCat.{u} k) :=
      (single (0 : ZMod 2)).obj (ModuleCat.of k k)
    let W : SuperGradedObject (ModuleCat.{u} k) :=
      (single (1 : ZMod 2)).obj (ModuleCat.of k k)
    superParityProjector (V ⊗ W) W ≫ (superParityProjector V W ▷ W) ≫
        ((β_ V W).hom ▷ W) ≫ (α_ W V W).hom ≠
      (superParityProjector V W ▷ W) ≫ ((β_ V W).hom ▷ W) ≫ (α_ W V W).hom ≫
        (W ◁ superParityProjector V W) := by
  intro V W heq
  let Vg : GradedObject (ZMod 2) (ModuleCat.{u} k) := V.toBicharacter.toGraded
  let Wg : GradedObject (ZMod 2) (ModuleCat.{u} k) := W.toBicharacter.toGraded
  have h011 : (0 : ZMod 2) + 1 + 1 = 0 := by decide
  have h101 : (1 : ZMod 2) + 0 + 1 = 0 := by decide
  have h0 := congrArg (fun φ : (V ⊗ W) ⊗ W ⟶ W ⊗ (V ⊗ W) ↦
    ιTensorObj₃' Vg Wg Wg 0 1 1 0 h011 ≫ (superHom φ) 0) heq
  rw [superHom_comp, superHom_comp, superHom_comp, superHom_comp, superHom_comp, superHom_comp,
    superHom_projector (V ⊗ W) W,
    superHom_whiskerRight (superParityProjector V W),
    superHom_projector V W, superHom_whiskerRight (β_ V W).hom, superHom_braiding V W,
    superHom_assoc_hom,
    superHom_whiskerLeft (superParityProjector V W),
    superHom_projector V W] at h0
  change ιTensorObj₃' Vg Wg Wg 0 1 1 0 h011 ≫
      scaleTensorObj (Monoidal.tensorObj Vg Wg) Wg (superParityScalar k) 0 ≫
      Monoidal.tensorHom (scaleTensorObj Vg Wg (superParityScalar k)) (𝟙 Wg) 0 ≫
      (Monoidal.tensorHom (gradedKoszulBraiding Vg Wg) (𝟙 Wg)) 0 ≫
      (Monoidal.associator Wg Vg Wg).hom 0 =
    ιTensorObj₃' Vg Wg Wg 0 1 1 0 h011 ≫
      Monoidal.tensorHom (scaleTensorObj Vg Wg (superParityScalar k)) (𝟙 Wg) 0 ≫
      (Monoidal.tensorHom (gradedKoszulBraiding Vg Wg) (𝟙 Wg)) 0 ≫
      (Monoidal.associator Wg Vg Wg).hom 0 ≫
      Monoidal.tensorHom (𝟙 Wg) (scaleTensorObj Vg Wg (superParityScalar k)) 0 at h0
  rw [ιTensorObj₃'_scaleTensorObj_assoc,
    show superParityScalar k ((0 : ZMod 2) + 1) 1 = (0 : k) from superParityScalar_one_one,
    zero_smul, Limits.zero_comp,
    ιTensorObj₃'_tensorHom_scaleTensorObj_assoc,
    show superParityScalar k 0 1 = (1 : k) from
      superParityScalar_eq_one (fun ⟨h, _⟩ ↦ absurd h (by decide)),
    one_smul,
    ιTensorObj₃'_super_whiskerRight_braiding_assoc,
    show Superalgebra.koszulSign 0 1 = 1 by decide, Units.val_one, one_smul, assoc] at h0
  dsimp only [Vg, Wg] at h0
  rw [ιTensorObj₃'_associator_hom_assoc, ιTensorObj₃_tensorHom_scaleTensorObj,
    show superParityScalar k 0 1 = (1 : k) from
      superParityScalar_eq_one (fun ⟨h, _⟩ ↦ absurd h (by decide)),
    one_smul] at h0
  have _ :
      IsIso (ιTensorObj₃ W.toBicharacter.toGraded V.toBicharacter.toGraded
        W.toBicharacter.toGraded 1 0 1 0 h101) :=
    ιTensorObj₃_single_isIso 1 0 1 0 h101 _ _ _
  have hiso' :
      IsIso (((β_ (V.toBicharacter.toGraded 0) (W.toBicharacter.toGraded 1)).hom ▷
          W.toBicharacter.toGraded 1) ≫
        (α_ (W.toBicharacter.toGraded 1) (V.toBicharacter.toGraded 0)
          (W.toBicharacter.toGraded 1)).hom ≫
        ιTensorObj₃ W.toBicharacter.toGraded V.toBicharacter.toGraded
          W.toBicharacter.toGraded 1 0 1 0 (by rw [add_comm 1 0, h011])) := by
    infer_instance
  exact false_of_isIso_zero_moduleCat (singleTripleIsoLeftBase 0 1 1)
    ((congrArg IsIso h0).mpr hiso')

/-- Failure of `(D3)` left hexagon for `σ_{V,W} = superParityProjector V W ≫ (β_ V W).hom` on
`V = W = Z = single 1` (`Example 5.3`). -/
theorem not_hexagonLeft_superParityDistortion [Nontrivial k] :
    let V : SuperGradedObject (ModuleCat.{u} k) :=
      (single (1 : ZMod 2)).obj (ModuleCat.of k k)
    let σ : ∀ X Y : SuperGradedObject (ModuleCat.{u} k), X ⊗ Y ⟶ Y ⊗ X :=
      fun X Y ↦ superParityProjector X Y ≫ (β_ X Y).hom
    σ (V ⊗ V) V ≠
      (α_ V V V).hom ≫ (V ◁ σ V V) ≫ (α_ V V V).inv ≫ (σ V V ▷ V) ≫ (α_ V V V).hom := by
  intro V σ heq
  let Vg : GradedObject (ZMod 2) (ModuleCat.{u} k) := V.toBicharacter.toGraded
  have h111 : (1 : ZMod 2) + 1 + 1 = 1 := by decide
  have h110 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) + 0 = 1 := by decide
  let tail :
      Monoidal.tensorObj Vg (Monoidal.tensorObj Vg Vg) ⟶
        Monoidal.tensorObj Vg (Monoidal.tensorObj Vg Vg) :=
    superHom ((α_ V V V).inv ≫ (σ V V ▷ V) ≫ (α_ V V V).hom)
  have h1 := congrArg (fun φ : (V ⊗ V) ⊗ V ⟶ V ⊗ (V ⊗ V) ↦
    ιTensorObj₃' Vg Vg Vg 1 1 1 1 h111 ≫ (superHom φ) 1) heq
  dsimp only [σ] at h1
  rw [superHom_comp, superHom_projector (V ⊗ V) V, superHom_braiding (V ⊗ V) V,
    superHom_comp, superHom_assoc_hom, superHom_comp, superHom_whiskerLeft, superHom_comp,
    superHom_projector V V, superHom_braiding V V] at h1
  change ιTensorObj₃' Vg Vg Vg 1 1 1 1 h111 ≫
      (scaleTensorObj (Monoidal.tensorObj Vg Vg) Vg (superParityScalar k) ≫
        gradedKoszulBraiding (Monoidal.tensorObj Vg Vg) Vg) 1 =
    ιTensorObj₃' Vg Vg Vg 1 1 1 1 h111 ≫
      ((Monoidal.associator Vg Vg Vg).hom ≫
        Monoidal.tensorHom (𝟙 Vg)
          (scaleTensorObj Vg Vg (superParityScalar k) ≫ gradedKoszulBraiding Vg Vg) ≫
        tail) 1 at h1
  have hL :
      ιTensorObj₃' Vg Vg Vg 1 1 1 1 h111 ≫
          (scaleTensorObj (Monoidal.tensorObj Vg Vg) Vg (superParityScalar k) ≫
            gradedKoszulBraiding (Monoidal.tensorObj Vg Vg) Vg) 1 =
        (β_ (Vg 1 ⊗ Vg 1) (Vg 1)).hom ≫
          (Vg 1 ◁ ιTensorObj Vg Vg 1 1 0 h110) ≫
          ιTensorObj Vg (Monoidal.tensorObj Vg Vg) 1 0 1 h10 := by
    rw [ιTensorObj₃'_gradedBraiding_left Vg Vg Vg 1 1 1 0 1 h110 h111,
      show superParityScalar k ((1 : ZMod 2) + 1) 1 = (1 : k) from
        superParityScalar_eq_one (fun ⟨h, _⟩ ↦ absurd h (by decide)),
      show Superalgebra.koszulSign 0 1 = 1 by decide,
      Units.val_one, one_zsmul, one_smul]
  have hR :
      ιTensorObj₃' Vg Vg Vg 1 1 1 1 h111 ≫
          ((Monoidal.associator Vg Vg Vg).hom ≫
            Monoidal.tensorHom (𝟙 Vg)
              (scaleTensorObj Vg Vg (superParityScalar k) ≫ gradedKoszulBraiding Vg Vg) ≫
            tail) 1 = 0 := by
    have hsplit :
        Monoidal.tensorHom (𝟙 Vg)
            (scaleTensorObj Vg Vg (superParityScalar k) ≫ gradedKoszulBraiding Vg Vg) =
          Monoidal.tensorHom (𝟙 Vg) (scaleTensorObj Vg Vg (superParityScalar k)) ≫
            Monoidal.tensorHom (𝟙 Vg) (gradedKoszulBraiding Vg Vg) := by
      rw [Monoidal.tensorHom_comp_tensorHom, id_comp]
    rw [categoryOfGradedObjects_comp, ιTensorObj₃'_associator_hom_assoc, hsplit,
      categoryOfGradedObjects_comp, categoryOfGradedObjects_comp, assoc,
      ιTensorObj₃_tensorHom_scaleTensorObj_assoc,
      show superParityScalar k 1 1 = (0 : k) from superParityScalar_one_one,
      zero_smul, Limits.zero_comp, Limits.comp_zero]
  rw [hL, hR] at h1
  have hIsoA : IsIso (β_ (Vg 1 ⊗ Vg 1) (Vg 1)).hom := inferInstance
  have hIsoB : IsIso (Vg 1 ◁ ιTensorObj Vg Vg 1 1 0 h110) := by
    have _ : IsIso (ιTensorObj Vg Vg 1 1 0 h110) := ιTensorObj_single_isIso 1 1 0 h110 _ _
    infer_instance
  have hIsoC : IsIso (ιTensorObj Vg (Monoidal.tensorObj Vg Vg) 1 0 1 h10) := by
    let e0 := singleTensorSingleIsoOfEq (1 : ZMod 2) 1 (0 : ZMod 2) h110
      (ModuleCat.of k k) (ModuleCat.of k k)
    have hnat := ι_tensorHom (𝟙 Vg) e0.hom 1 0 1 h10
    rw [categoryOfGradedObjects_id] at hnat
    have heq2 : Monoidal.tensorHom (𝟙 Vg) e0.hom = (Monoidal.tensorIso (Iso.refl Vg) e0).hom :=
      rfl
    have hR2 : IsIso (Monoidal.tensorHom (𝟙 Vg) e0.hom 1) := by
      rw [heq2]
      exact ((eval 1).mapIso (Monoidal.tensorIso (Iso.refl Vg) e0)).isIso_hom
    have hS2 :
        IsIso ((Vg 1 ◁ e0.hom 0) ≫
          ιTensorObj Vg ((single (0 : ZMod 2)).obj (ModuleCat.of k k ⊗ ModuleCat.of k k))
            1 0 1 h10) := by
      have _ : IsIso (e0.hom 0) := ((eval 0).mapIso e0).isIso_hom
      have _ :
          IsIso (ιTensorObj Vg ((single (0 : ZMod 2)).obj (ModuleCat.of k k ⊗ ModuleCat.of k k))
            1 0 1 h10) :=
        ιTensorObj_single_isIso 1 0 1 h10 _ _
      infer_instance
    rw [← id_tensorHom, ← hnat] at hS2
    exact IsIso.of_isIso_comp_right _ (Monoidal.tensorHom (𝟙 Vg) e0.hom 1)
  have hiso' :
      IsIso ((β_ (Vg 1 ⊗ Vg 1) (Vg 1)).hom ≫
        (Vg 1 ◁ ιTensorObj Vg Vg 1 1 0 h110) ≫
        ιTensorObj Vg (Monoidal.tensorObj Vg Vg) 1 0 1 h10) :=
    inferInstance
  have hiso :
      IsIso (0 : (Vg 1 ⊗ Vg 1) ⊗ Vg 1 ⟶
        (Monoidal.tensorObj Vg (Monoidal.tensorObj Vg Vg)) 1) :=
    (congrArg IsIso h1).mp hiso'
  dsimp only [Vg] at hiso
  exact false_of_isIso_zero_moduleCat (singleTripleIsoLeftBase 1 1 1) hiso

/-- Failure of `(D3)` right hexagon for `σ_{V,W} = superParityProjector V W ≫ (β_ V W).hom` on
`V = W = Z = single 1` (`Example 5.3`). -/
theorem not_hexagonRight_superParityDistortion [Nontrivial k] :
    let V : SuperGradedObject (ModuleCat.{u} k) :=
      (single (1 : ZMod 2)).obj (ModuleCat.of k k)
    let σ : ∀ X Y : SuperGradedObject (ModuleCat.{u} k), X ⊗ Y ⟶ Y ⊗ X :=
      fun X Y ↦ superParityProjector X Y ≫ (β_ X Y).hom
    σ V (V ⊗ V) ≠
      (α_ V V V).inv ≫ (σ V V ▷ V) ≫ (α_ V V V).hom ≫ (V ◁ σ V V) ≫ (α_ V V V).inv := by
  intro V σ heq
  let Vg : GradedObject (ZMod 2) (ModuleCat.{u} k) := V.toBicharacter.toGraded
  have h111 : (1 : ZMod 2) + 1 + 1 = 1 := by decide
  have h110 : (1 : ZMod 2) + 1 = 0 := by decide
  have h01 : (0 : ZMod 2) + 1 = 1 := by decide
  let tail :
      Monoidal.tensorObj (Monoidal.tensorObj Vg Vg) Vg ⟶
        Monoidal.tensorObj (Monoidal.tensorObj Vg Vg) Vg :=
    superHom ((α_ V V V).hom ≫ (V ◁ σ V V) ≫ (α_ V V V).inv)
  have h1 := congrArg (fun φ : V ⊗ (V ⊗ V) ⟶ (V ⊗ V) ⊗ V ↦
    ιTensorObj₃ Vg Vg Vg 1 1 1 1 h111 ≫ (superHom φ) 1) heq
  dsimp only [σ] at h1
  rw [superHom_comp, superHom_projector V (V ⊗ V), superHom_braiding V (V ⊗ V),
    superHom_comp, superHom_assoc_inv, superHom_comp, superHom_whiskerRight, superHom_comp,
    superHom_projector V V, superHom_braiding V V] at h1
  change ιTensorObj₃ Vg Vg Vg 1 1 1 1 h111 ≫
      (scaleTensorObj Vg (Monoidal.tensorObj Vg Vg) (superParityScalar k) ≫
        gradedKoszulBraiding Vg (Monoidal.tensorObj Vg Vg)) 1 =
    ιTensorObj₃ Vg Vg Vg 1 1 1 1 h111 ≫
      ((Monoidal.associator Vg Vg Vg).inv ≫
        Monoidal.tensorHom
          (scaleTensorObj Vg Vg (superParityScalar k) ≫ gradedKoszulBraiding Vg Vg)
          (𝟙 Vg) ≫
        tail) 1 at h1
  have hL :
      ιTensorObj₃ Vg Vg Vg 1 1 1 1 h111 ≫
          (scaleTensorObj Vg (Monoidal.tensorObj Vg Vg) (superParityScalar k) ≫
            gradedKoszulBraiding Vg (Monoidal.tensorObj Vg Vg)) 1 =
        (β_ (Vg 1) (Vg 1 ⊗ Vg 1)).hom ≫
          (ιTensorObj Vg Vg 1 1 0 h110 ▷ Vg 1) ≫
          ιTensorObj (Monoidal.tensorObj Vg Vg) Vg 0 1 1 h01 := by
    rw [ιTensorObj₃_gradedBraiding_right Vg Vg Vg 1 1 1 0 1 h110 h111,
      show superParityScalar k 1 ((1 : ZMod 2) + 1) = (1 : k) from
        superParityScalar_eq_one (fun ⟨_, h⟩ ↦ absurd h (by decide)),
      show Superalgebra.koszulSign 1 0 = 1 by decide,
      Units.val_one, one_zsmul, one_smul]
  have hR :
      ιTensorObj₃ Vg Vg Vg 1 1 1 1 h111 ≫
          ((Monoidal.associator Vg Vg Vg).inv ≫
            Monoidal.tensorHom
              (scaleTensorObj Vg Vg (superParityScalar k) ≫ gradedKoszulBraiding Vg Vg)
              (𝟙 Vg) ≫
            tail) 1 = 0 := by
    have hsplit :
        Monoidal.tensorHom
            (scaleTensorObj Vg Vg (superParityScalar k) ≫ gradedKoszulBraiding Vg Vg) (𝟙 Vg) =
          Monoidal.tensorHom (scaleTensorObj Vg Vg (superParityScalar k)) (𝟙 Vg) ≫
            Monoidal.tensorHom (gradedKoszulBraiding Vg Vg) (𝟙 Vg) := by
      rw [Monoidal.tensorHom_comp_tensorHom, id_comp]
    rw [categoryOfGradedObjects_comp, ιTensorObj₃_associator_inv_assoc, hsplit,
      categoryOfGradedObjects_comp, categoryOfGradedObjects_comp, assoc,
      ιTensorObj₃'_tensorHom_scaleTensorObj_assoc,
      show superParityScalar k 1 1 = (0 : k) from superParityScalar_one_one,
      zero_smul, Limits.zero_comp, Limits.comp_zero]
  rw [hL, hR] at h1
  have hIsoA : IsIso (β_ (Vg 1) (Vg 1 ⊗ Vg 1)).hom := inferInstance
  have hIsoB : IsIso (ιTensorObj Vg Vg 1 1 0 h110 ▷ Vg 1) := by
    have _ : IsIso (ιTensorObj Vg Vg 1 1 0 h110) := ιTensorObj_single_isIso 1 1 0 h110 _ _
    infer_instance
  have hIsoC : IsIso (ιTensorObj (Monoidal.tensorObj Vg Vg) Vg 0 1 1 h01) := by
    let e0 := singleTensorSingleIsoOfEq (1 : ZMod 2) 1 (0 : ZMod 2) h110
      (ModuleCat.of k k) (ModuleCat.of k k)
    have hnat := ι_tensorHom e0.hom (𝟙 Vg) 0 1 1 h01
    rw [categoryOfGradedObjects_id] at hnat
    have heq2 : Monoidal.tensorHom e0.hom (𝟙 Vg) = (Monoidal.tensorIso e0 (Iso.refl Vg)).hom :=
      rfl
    have hR2 : IsIso (Monoidal.tensorHom e0.hom (𝟙 Vg) 1) := by
      rw [heq2]
      exact ((eval 1).mapIso (Monoidal.tensorIso e0 (Iso.refl Vg))).isIso_hom
    have hS2 :
        IsIso ((e0.hom 0 ▷ Vg 1) ≫
          ιTensorObj ((single (0 : ZMod 2)).obj (ModuleCat.of k k ⊗ ModuleCat.of k k))
            Vg 0 1 1 h01) := by
      have _ : IsIso (e0.hom 0) := ((eval 0).mapIso e0).isIso_hom
      have _ :
          IsIso (ιTensorObj ((single (0 : ZMod 2)).obj (ModuleCat.of k k ⊗ ModuleCat.of k k))
            Vg 0 1 1 h01) :=
        ιTensorObj_single_isIso 0 1 1 h01 _ _
      infer_instance
    rw [← tensorHom_id, ← hnat] at hS2
    exact IsIso.of_isIso_comp_right _ (Monoidal.tensorHom e0.hom (𝟙 Vg) 1)
  have hiso' :
      IsIso ((β_ (Vg 1) (Vg 1 ⊗ Vg 1)).hom ≫
        (ιTensorObj Vg Vg 1 1 0 h110 ▷ Vg 1) ≫
        ιTensorObj (Monoidal.tensorObj Vg Vg) Vg 0 1 1 h01) :=
    inferInstance
  have hiso :
      IsIso (0 : Vg 1 ⊗ (Vg 1 ⊗ Vg 1) ⟶
        (Monoidal.tensorObj (Monoidal.tensorObj Vg Vg) Vg) 1) :=
    (congrArg IsIso h1).mp hiso'
  dsimp only [Vg] at hiso
  exact false_of_isIso_zero_moduleCat (singleTripleIsoRightBase 1 1 1) hiso

/-- No `DistortedMonoidalCategory` structure on `SuperGradedObject (ModuleCat.{u} k)` can have
binary distortion `superParityProjector V W ≫ (β_ V W).hom` (`T1.tex:1033`). -/
theorem not_exists_distorted_superParityDistortion [Nontrivial k] :
    ¬ ∃ d : DistortedMonoidalCategory.{u} (SuperGradedObject (ModuleCat.{u} k)),
      ∀ V W : SuperGradedObject (ModuleCat.{u} k),
        @DistortedMonoidalCategory.distortion (SuperGradedObject (ModuleCat.{u} k)) _ _ d V W =
          superParityProjector V W ≫ (β_ V W).hom := by
  rintro ⟨d, hd⟩
  let V : SuperGradedObject (ModuleCat.{u} k) :=
    (single (1 : ZMod 2)).obj (ModuleCat.of k k)
  have hhex :
      superParityProjector (V ⊗ V) V ≫ (β_ (V ⊗ V) V).hom =
        (α_ V V V).hom ≫ (V ◁ (superParityProjector V V ≫ (β_ V V).hom)) ≫
          (α_ V V V).inv ≫ ((superParityProjector V V ≫ (β_ V V).hom) ▷ V) ≫
          (α_ V V V).hom := by
    have h0 := @DistortedMonoidalCategory.hexagon_left
      (SuperGradedObject (ModuleCat.{u} k)) _ _ d V V V
    simpa only [hd] using h0
  exact not_hexagonLeft_superParityDistortion hhex

/-- **Source erratum counterexample (`T1.tex:989, 1014`)**: the unbalanced left multiplicativity
axiom `(E2^α_L)` fails for `superParityProjector` on `V = W = single 1`, `Z = single 0`. -/
theorem not_leftUnbalancedMult_superParityProjector [Nontrivial k] :
    let V : SuperGradedObject (ModuleCat.{u} k) :=
      (single (1 : ZMod 2)).obj (ModuleCat.of k k)
    let Z : SuperGradedObject (ModuleCat.{u} k) :=
      (single (0 : ZMod 2)).obj (ModuleCat.of k k)
    superParityProjector (V ⊗ V) Z ≫ (α_ V V Z).hom ≠
      (α_ V V Z).hom ≫ superParityProjector V (V ⊗ Z) ≫ (V ◁ superParityProjector V Z) := by
  intro V Z heq
  let Vg : GradedObject (ZMod 2) (ModuleCat.{u} k) := V.toBicharacter.toGraded
  let Zg : GradedObject (ZMod 2) (ModuleCat.{u} k) := Z.toBicharacter.toGraded
  have h110 : (1 : ZMod 2) + 1 + 0 = 0 := by decide
  have h0 := congrArg (fun φ : (V ⊗ V) ⊗ Z ⟶ V ⊗ (V ⊗ Z) ↦
    ιTensorObj₃' Vg Vg Zg 1 1 0 0 h110 ≫ (superHom φ) 0) heq
  rw [superHom_comp, superHom_comp, superHom_comp,
    superHom_projector (V ⊗ V) Z, superHom_assoc_hom,
    superHom_projector V (V ⊗ Z), superHom_whiskerLeft, superHom_projector V Z] at h0
  change ιTensorObj₃' Vg Vg Zg 1 1 0 0 h110 ≫
      scaleTensorObj (Monoidal.tensorObj Vg Vg) Zg (superParityScalar k) 0 ≫
      (Monoidal.associator Vg Vg Zg).hom 0 =
    ιTensorObj₃' Vg Vg Zg 1 1 0 0 h110 ≫
      (Monoidal.associator Vg Vg Zg).hom 0 ≫
      scaleTensorObj Vg (Monoidal.tensorObj Vg Zg) (superParityScalar k) 0 ≫
      Monoidal.tensorHom (𝟙 Vg) (scaleTensorObj Vg Zg (superParityScalar k)) 0 at h0
  rw [ιTensorObj₃'_scaleTensorObj_assoc,
    show superParityScalar k ((1 : ZMod 2) + 1) 0 = (1 : k) from
      superParityScalar_eq_one (fun ⟨_, h⟩ ↦ absurd h (by decide)),
    one_smul, ιTensorObj₃'_associator_hom, ιTensorObj₃'_associator_hom_assoc,
    ιTensorObj₃_scaleTensorObj_assoc,
    show superParityScalar k 1 ((1 : ZMod 2) + 0) = (0 : k) from superParityScalar_one_one,
    zero_smul, Limits.zero_comp] at h0
  have h0' := congrArg ((α_ (Vg 1) (Vg 1) (Zg 0)).inv ≫ ·) h0
  simp only [Iso.inv_hom_id_assoc, Limits.comp_zero] at h0'
  have hiso' : IsIso (ιTensorObj₃ Vg Vg Zg 1 1 0 0 h110) :=
    ιTensorObj₃_single_isIso 1 1 0 0 h110 _ _ _
  have hiso :
      IsIso (0 : Vg 1 ⊗ (Vg 1 ⊗ Zg 0) ⟶
        (Monoidal.tensorObj Vg (Monoidal.tensorObj Vg Zg)) 0) :=
    (congrArg IsIso h0').mp hiso'
  dsimp only [Vg, Zg] at hiso
  exact false_of_isIso_zero_moduleCat (singleTripleIsoRightBase 1 1 0) hiso

/-- **Source erratum counterexample (`T1.tex:989, 1014`)**: the unbalanced right multiplicativity
axiom `(E2^α_R)` fails for `superParityProjector` on `V = single 0`, `W = Z = single 1`. -/
theorem not_rightUnbalancedMult_superParityProjector [Nontrivial k] :
    let V : SuperGradedObject (ModuleCat.{u} k) :=
      (single (0 : ZMod 2)).obj (ModuleCat.of k k)
    let W : SuperGradedObject (ModuleCat.{u} k) :=
      (single (1 : ZMod 2)).obj (ModuleCat.of k k)
    superParityProjector V (W ⊗ W) ≫ (α_ V W W).inv ≠
      (α_ V W W).inv ≫ superParityProjector (V ⊗ W) W ≫ (superParityProjector V W ▷ W) := by
  intro V W heq
  let Vg : GradedObject (ZMod 2) (ModuleCat.{u} k) := V.toBicharacter.toGraded
  let Wg : GradedObject (ZMod 2) (ModuleCat.{u} k) := W.toBicharacter.toGraded
  have h011 : (0 : ZMod 2) + 1 + 1 = 0 := by decide
  have h0 := congrArg (fun φ : V ⊗ (W ⊗ W) ⟶ (V ⊗ W) ⊗ W ↦
    ιTensorObj₃ Vg Wg Wg 0 1 1 0 h011 ≫ (superHom φ) 0) heq
  rw [superHom_comp, superHom_comp, superHom_comp,
    superHom_projector V (W ⊗ W), superHom_assoc_inv,
    superHom_projector (V ⊗ W) W, superHom_whiskerRight, superHom_projector V W] at h0
  change ιTensorObj₃ Vg Wg Wg 0 1 1 0 h011 ≫
      scaleTensorObj Vg (Monoidal.tensorObj Wg Wg) (superParityScalar k) 0 ≫
      (Monoidal.associator Vg Wg Wg).inv 0 =
    ιTensorObj₃ Vg Wg Wg 0 1 1 0 h011 ≫
      (Monoidal.associator Vg Wg Wg).inv 0 ≫
      scaleTensorObj (Monoidal.tensorObj Vg Wg) Wg (superParityScalar k) 0 ≫
      Monoidal.tensorHom (scaleTensorObj Vg Wg (superParityScalar k)) (𝟙 Wg) 0 at h0
  rw [ιTensorObj₃_scaleTensorObj_assoc,
    show superParityScalar k 0 ((1 : ZMod 2) + 1) = (1 : k) from
      superParityScalar_eq_one (fun ⟨h, _⟩ ↦ absurd h (by decide)),
    one_smul, ιTensorObj₃_associator_inv, ιTensorObj₃_associator_inv_assoc,
    ιTensorObj₃'_scaleTensorObj_assoc,
    show superParityScalar k ((0 : ZMod 2) + 1) 1 = (0 : k) from superParityScalar_one_one,
    zero_smul, Limits.zero_comp] at h0
  have h0' := congrArg ((α_ (Vg 0) (Wg 1) (Wg 1)).hom ≫ ·) h0
  simp only [Iso.hom_inv_id_assoc, Limits.comp_zero] at h0'
  have hiso' : IsIso (ιTensorObj₃' Vg Wg Wg 0 1 1 0 h011) :=
    ιTensorObj₃'_single_isIso 0 1 1 0 h011 _ _ _
  have hiso :
      IsIso (0 : (Vg 0 ⊗ Wg 1) ⊗ Wg 1 ⟶
        (Monoidal.tensorObj (Monoidal.tensorObj Vg Wg) Wg) 0) :=
    (congrArg IsIso h0').mp hiso'
  dsimp only [Vg, Wg] at hiso
  exact false_of_isIso_zero_moduleCat (singleTripleIsoLeftBase 0 1 1) hiso

/-- In particular, `superParityProjector` is not an `IsEquivariantIdempotentCocycle`. -/
theorem not_isEquivariantIdempotentCocycle_superParityProjector [Nontrivial k] :
    ¬ IsEquivariantIdempotentCocycle (superParityProjector (k := k)) := by
  intro h
  exact not_leftSliding_superParityProjector
    (@IsEquivariantIdempotentCocycle.leftSliding _ _ _ _ _ h _ _ _)

end SuperParityExample

end Papers.arxiv_2511_17544
