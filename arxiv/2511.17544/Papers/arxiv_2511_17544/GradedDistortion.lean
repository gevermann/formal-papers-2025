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
public import PaperLib.CategoryTheory.Monoidal.GradedObject.SingleMonoidal
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.GradedObject.Braiding
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Papers.arxiv_2511_17544.Defs
public import Papers.arxiv_2511_17544.IdempotentTwist
public import TauCeti.CategoryTheory.GradedObject

import TauCeti.CategoryTheory.GradedObject.Total

/-!
# Graded Unit Distortions, `(D4)` Independence, `(SΛ)` Scope, and `Vect_k` Rigidity

This module formalizes the graded character existence principle (`Proposition 6.5`), the
`ℕ`-graded power unit distortions (`Example 5.4`), the `(D4)` independence counterexample
(`Example 5.5`), the scope analysis of `(SΛ)` (`Remark 2.5`), the triviality of monoidal
endomorphisms of `𝟭 (ModuleCat.{u} k)` (`Proposition 6.4`), and the non-vacuity identity
witness for `IsEquivariantIdempotentCocycle` (`Proposition 5.2`) from Joaquim Reizi Higuchi,
*The Strict 2-Category Structure of Distorted Monoidal Categories* (`arXiv:2511.17544`), over
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_17544.isEquivariantIdempotentCocycle_id`,
  `Papers.arxiv_2511_17544.twistByIdempotent_id_eq_distortedOfBraided`: identity cocycle
  non-vacuity witness for `IsEquivariantIdempotentCocycle`.
* `Papers.arxiv_2511_17544.gradedCharEndo`,
  `Papers.arxiv_2511_17544.gradedCharEndo_tensorUnit`,
  `Papers.arxiv_2511_17544.gradedCharEndo_tensor`: monoid-character unit distortions on
  `GradedObject M C` (`Proposition 6.5`).
* `Papers.arxiv_2511_17544.gradedPowEndo`,
  `Papers.arxiv_2511_17544.gradedPowDistorted`,
  `Papers.arxiv_2511_17544.gradedPowGuardDistorted`,
  `Papers.arxiv_2511_17544.gradedPowEndo_ne_id`,
  `Papers.arxiv_2511_17544.not_isIso_gradedPowEndo_zero`: `ℕ`-graded power distortions paired
  with both the symmetric braiding and the non-invertible `degZeroGuardProjector` twist
  (`Example 5.4`).
* `Papers.arxiv_2511_17544.gradedSeqEndo`,
  `Papers.arxiv_2511_17544.aCounter`,
  `Papers.arxiv_2511_17544.gradedSeqEndo_aCounter_tensor_ne`,
  `Papers.arxiv_2511_17544.not_exists_distorted_aCounter`: independence of `(D4)` from
  `(D1)`–`(D3)` (`Example 5.5`).
* `Papers.arxiv_2511_17544.not_isLaxDistorted_total_gradedPowDistorted`,
  `Papers.arxiv_2511_17544.superSignEndo`,
  `Papers.arxiv_2511_17544.superSignDistorted`,
  `Papers.arxiv_2511_17544.superTotal`,
  `Papers.arxiv_2511_17544.not_isLaxDistorted_superTotal_iff`: failure of `(SΛ)` on
  totalization functors (`Remark 2.5`).
* `Papers.arxiv_2511_17544.nat_id_moduleCat_eq_smul`,
  `Papers.arxiv_2511_17544.nat_id_moduleCat_smul_eq_zero_or_one`,
  `Papers.arxiv_2511_17544.nat_id_moduleCat_eq_id_of_tensorUnit`,
  `Papers.arxiv_2511_17544.prop_Lambda_vect_commRing`,
  `Papers.arxiv_2511_17544.prop_Lambda_vect`: rigidity of unit distortions on
  `ModuleCat.{u} k` (`Proposition 6.4`).

## Source correspondence

`T1.tex`:

* `\label{rem:scope-SLambda}` (`T1.tex:206-221`):
  `not_isLaxDistorted_total_gradedPowDistorted`, `superSignEndo`, `superSignDistorted`,
  `superTotal`, `not_isLaxDistorted_superTotal_iff`.
* `\label{prop:twist-by-e}` (`T1.tex:809-951`):
  `isEquivariantIdempotentCocycle_id`, `twistByIdempotent_id_eq_distortedOfBraided`.
* `\label{ex:N-graded-Lambda}` (`T1.tex:1020-1035`):
  `gradedPowEndo`, `gradedPowDistorted`, `gradedPowGuardDistorted`, `gradedPowEndo_ne_id`,
  `not_isIso_gradedPowEndo_zero`, `gradedPowEndo_neg_one_apply`.
* `\label{ex:D4-counter}` (`T1.tex:1038-1051`):
  `gradedSeqEndo`, `gradedSeq_D1_to_D3`, `aCounter`, `gradedSeqEndo_aCounter_tensor_ne`,
  `not_exists_distorted_aCounter`.
* `\label{prop:Lambda-vect}` (`T1.tex:1122-1132`):
  `nat_id_moduleCat_eq_smul`, `nat_id_moduleCat_smul_eq_zero_or_one`,
  `nat_id_moduleCat_eq_id_of_tensorUnit`, `prop_Lambda_vect_commRing`, `prop_Lambda_vect`.
* `\label{prop:Lambda-graded}` (`T1.tex:1136-1144`):
  `gradedCharEndo`, `gradedCharEndo_tensorUnit`, `gradedCharEndo_tensor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_17544

open CategoryTheory Category MonoidalCategory BraidedCategory GradedObject GradedObject.Monoidal

universe w t v u

/-! ### 1. Non-Vacuity Witness for `IsEquivariantIdempotentCocycle` -/

section IdempotentIdWitness

/-- The identity family `fun X Y : C ↦ 𝟙 (X ⊗ Y)` on any braided monoidal category satisfies
`IsEquivariantIdempotentCocycle` (`Proposition 5.2`). -/
theorem isEquivariantIdempotentCocycle_id (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] :
    IsEquivariantIdempotentCocycle (fun X Y : C ↦ 𝟙 (X ⊗ Y)) where
  idempotent _ _ := by simp
  naturality _ _ := by simp
  tensorUnit_right _ := rfl
  tensorUnit_left _ := rfl
  leftUnbalancedMult _ _ _ := by simp
  rightUnbalancedMult _ _ _ := by simp
  leftSliding _ _ _ := by simp
  rightSliding _ _ _ := by simp

/-- Twisting a braided monoidal category `C` by the identity cocycle recovers
`distortedOfBraided C`. -/
theorem twistByIdempotent_id_eq_distortedOfBraided (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [BraidedCategory.{v} C] :
    @twistByIdempotent C _ _ _ (fun X Y : C ↦ 𝟙 (X ⊗ Y))
        (isEquivariantIdempotentCocycle_id C) =
      distortedOfBraided C := by
  refine DistortedMonoidalCategory.ext' (fun X ↦ ?_) (fun X Y ↦ ?_)
  · simp [twistByIdempotent_unitDistortion, distortedOfBraided_unitDistortion]
  · simp [twistByIdempotent_distortion, distortedOfBraided_distortion]

/-- The bundled `0`-cell `DistMon.twistByIdempotent` at the identity cocycle equals
`DistMon.ofBraided C`. -/
theorem distMon_twistByIdempotent_id_eq_ofBraided (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [BraidedCategory.{v} C] :
    @DistMon.twistByIdempotent C _ _ _ (fun X Y : C ↦ 𝟙 (X ⊗ Y))
        (isEquivariantIdempotentCocycle_id C) =
      DistMon.ofBraided C :=
  congrArg (fun d ↦ @DistMon.of C _ _ d) (twistByIdempotent_id_eq_distortedOfBraided C)

end IdempotentIdWitness

/-! ### 2. Unit Distortions from Graded Characters (`Proposition 6.5`) -/

section GradedChar

/-- Unit distortion `Λ^(χ)` on `GradedObject M C` induced by a monoid homomorphism
`χ : Multiplicative M →* R`, acting on `V m` by `χ (Multiplicative.ofAdd m) • 𝟙 (V m)`
(`Proposition 6.5`). -/
noncomputable def gradedCharEndo {M : Type w} {R : Type t} {C : Type u} [AddCommMonoid M]
    [CommRing R] [Category.{v} C] [Preadditive C] [Linear R C]
    (χ : Multiplicative M →* R) : 𝟭 (GradedObject M C) ⟶ 𝟭 (GradedObject M C) where
  app V m := χ (Multiplicative.ofAdd m) • 𝟙 (V m)
  naturality _ _ f := by
    ext m
    simp [Linear.comp_smul, Linear.smul_comp]

theorem gradedCharEndo_app_def {M : Type w} {R : Type t} {C : Type u} [AddCommMonoid M]
    [CommRing R] [Category.{v} C] [Preadditive C] [Linear R C]
    (χ : Multiplicative M →* R) (V : GradedObject M C) :
    (gradedCharEndo (C := C) χ).app V = fun m ↦ χ (Multiplicative.ofAdd m) • 𝟙 (V m) := by rfl

@[simp]
theorem gradedCharEndo_app_apply {M : Type w} {R : Type t} {C : Type u} [AddCommMonoid M]
    [CommRing R] [Category.{v} C] [Preadditive C] [Linear R C]
    (χ : Multiplicative M →* R) (V : GradedObject M C) (m : M) :
    (gradedCharEndo (C := C) χ).app V m = χ (Multiplicative.ofAdd m) • 𝟙 (V m) := by rfl

/-- Unit normalization `(D2)` for `gradedCharEndo χ`: `(gradedCharEndo χ).app (𝟙_ _) = 𝟙 _`. -/
@[simp]
theorem gradedCharEndo_tensorUnit {M : Type w} {R : Type t} {C : Type u} [AddCommMonoid M]
    [CommRing R] [Category.{v} C] [Preadditive C] [MonoidalCategory.{v} C] [Linear R C]
    [∀ (X₁ X₂ : GradedObject M C), HasTensor X₁ X₂]
    [∀ (X₁ X₂ X₃ : GradedObject M C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
    [∀ (X₁ X₂ X₃ : GradedObject M C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
    [DecidableEq M] [Limits.HasInitial C]
    [∀ X₁ : C, Limits.PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
    [∀ X₂ : C, Limits.PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
    [∀ (X₁ X₂ X₃ X₄ : GradedObject M C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]
    (χ : Multiplicative M →* R) :
    (gradedCharEndo (C := C) χ).app (𝟙_ (GradedObject M C)) = 𝟙 (𝟙_ (GradedObject M C)) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp [ofAdd_zero, map_one]
  · exact (Monoidal.isInitialTensorUnitApply m hm).hom_ext _ _

/-- Monoidality `(D4)` for `gradedCharEndo χ`:
`Λ^(χ)_{V ⊗ W} = Λ^(χ)_V ⊗ₘ Λ^(χ)_W` (`Proposition 6.5`). -/
theorem gradedCharEndo_tensor {M : Type w} {R : Type t} {C : Type u} [AddCommMonoid M]
    [CommRing R] [Category.{v} C] [Preadditive C] [MonoidalCategory.{v} C]
    [MonoidalPreadditive C] [Linear R C] [MonoidalLinear R C]
    [∀ (X₁ X₂ : GradedObject M C), HasTensor X₁ X₂]
    [∀ (X₁ X₂ X₃ : GradedObject M C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
    [∀ (X₁ X₂ X₃ : GradedObject M C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
    [DecidableEq M] [Limits.HasInitial C]
    [∀ X₁ : C, Limits.PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
    [∀ X₂ : C, Limits.PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
    [∀ (X₁ X₂ X₃ X₄ : GradedObject M C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]
    (χ : Multiplicative M →* R) (V W : GradedObject M C) :
    (gradedCharEndo (C := C) χ).app (V ⊗ W) =
      (gradedCharEndo (C := C) χ).app V ⊗ₘ (gradedCharEndo (C := C) χ).app W := by
  ext n
  refine Monoidal.tensorObj_ext _ _ fun i j hij ↦ ?_
  subst hij
  change ιTensorObj V W i j (i + j) rfl ≫ (gradedCharEndo (C := C) χ).app
      (Monoidal.tensorObj V W) (i + j) = ιTensorObj V W i j (i + j) rfl ≫
    Monoidal.tensorHom ((gradedCharEndo (C := C) χ).app V) ((gradedCharEndo (C := C) χ).app W)
      (i + j)
  dsimp only [Functor.id_obj]
  rw [gradedCharEndo_app_apply, Linear.comp_smul, comp_id, ι_tensorHom,
    gradedCharEndo_app_apply, gradedCharEndo_app_apply, MonoidalCategory.tensorHom_def,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul, ← MonoidalCategory.tensorHom_def,
    MonoidalCategory.id_tensorHom_id, Linear.smul_comp, id_comp, ofAdd_add, map_mul]

/-- Replace the unit distortion of a distorted monoidal category `d` on `C` with any
endo-transformation `Λ : 𝟭 C ⟶ 𝟭 C` satisfying `(D2)` and `(D4)` (`Remark 2.3`). -/
@[instance_reducible]
private def withUnitDistortion {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    (d : DistortedMonoidalCategory.{v} C) (Λ : 𝟭 C ⟶ 𝟭 C)
    (hunit : Λ.app (𝟙_ C) = 𝟙 (𝟙_ C))
    (htensor : ∀ X Y : C, Λ.app (X ⊗ Y) = Λ.app X ⊗ₘ Λ.app Y) :
    DistortedMonoidalCategory.{v} C where
  unitDistortion := Λ
  distortion := d.distortion
  distortion_naturality := d.distortion_naturality
  distortion_tensorUnit_right := d.distortion_tensorUnit_right
  distortion_tensorUnit_left := d.distortion_tensorUnit_left
  unitDistortion_tensorUnit := hunit
  hexagon_left := d.hexagon_left
  hexagon_right := d.hexagon_right
  unitDistortion_tensor := htensor

end GradedChar

/-! ### 3. Module-Category Helpers (Private) -/

section ModuleCatHelpers

private lemma smul_id_eq_id_of_iso_moduleCat {k : Type u} [CommRing k] {X : ModuleCat.{u} k}
    (e : X ≅ ModuleCat.of k k) {c : k} (h : c • 𝟙 X = 𝟙 X) : c = 1 := by
  have h0 : e.inv ≫ (c • 𝟙 X) ≫ e.hom = e.inv ≫ 𝟙 X ≫ e.hom := by rw [h]
  rw [Linear.smul_comp, id_comp, Linear.comp_smul, Iso.inv_hom_id] at h0
  have h1 := congrArg (fun φ : ModuleCat.of k k ⟶ ModuleCat.of k k ↦ φ.hom (1 : k)) h0
  simpa only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply,
    smul_eq_mul, mul_one] using h1

private lemma false_of_isIso_zero_moduleCat {k : Type u} [CommRing k] [Nontrivial k]
    {X Y : ModuleCat.{u} k} (e : ModuleCat.of k k ≅ X) (h : IsIso (0 : X ⟶ Y)) : False := by
  have hid : 𝟙 X = 0 := by
    simpa only [Limits.zero_comp] using (IsIso.hom_inv_id (0 : X ⟶ Y)).symm
  have hidk : (𝟙 (ModuleCat.of k k) : ModuleCat.of k k ⟶ ModuleCat.of k k) = 0 := by
    calc 𝟙 (ModuleCat.of k k) = e.hom ≫ 𝟙 X ≫ e.inv := by simp
      _ = 0 := by simp [hid]
  have h1 := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k ↦ f.hom (1 : k)) hidk
  simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at h1
  exact one_ne_zero h1

open PaperLib.CategoryTheory.GradedObject in
private lemma ιTensorObj_single_isIso {I C : Type*} [AddMonoid I] [DecidableEq I]
    [Category* C] [MonoidalCategory C] [Limits.HasInitial C]
    [∀ X : C, Limits.PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
    [∀ X : C, Limits.PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
    (i j n : I) (h : i + j = n) (A B : C) [HasTensor ((single i).obj A) ((single j).obj B)] :
    IsIso (ιTensorObj ((single i).obj A) ((single j).obj B) i j n h) := by
  have hcomp := ιTensorObj_singleTensorSingleIsoOfEq_hom i j n h A B
  have _ : IsIso ((singleTensorSingleIsoOfEq i j n h A B).hom n) :=
    ((eval n).mapIso (singleTensorSingleIsoOfEq i j n h A B)).isIso_hom
  have hRHS : IsIso (ιTensorObj ((single i).obj A) ((single j).obj B) i j n h ≫
      (singleTensorSingleIsoOfEq i j n h A B).hom n) := by
    rw [hcomp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((singleTensorSingleIsoOfEq i j n h A B).hom n)

private noncomputable def singlePairIsoBase {I : Type*} {k : Type u} [CommRing k] [DecidableEq I]
    (i j : I) :
    ModuleCat.of k k ≅
      ((single i).obj (ModuleCat.of k k) i) ⊗ ((single j).obj (ModuleCat.of k k) j) :=
  (λ_ (ModuleCat.of k k)).symm ≪≫
    (((singleObjApplyIso i (ModuleCat.of k k)).symm) ⊗ᵢ
      ((singleObjApplyIso j (ModuleCat.of k k)).symm))

end ModuleCatHelpers

/-! ### 4. `ℕ`-Graded Power Unit Distortions (`Example 5.4`) -/

section NGradedLambda

/-- Monoid homomorphism `Multiplicative ℕ →* k` sending `n` to `t ^ n`. -/
@[expose]
def gradedPowChar (k : Type u) [CommRing k] (t : k) : Multiplicative ℕ →* k where
  toFun n := t ^ n.toAdd
  map_one' := pow_zero t
  map_mul' m n := pow_add t m.toAdd n.toAdd

@[simp]
theorem gradedPowChar_apply (k : Type u) [CommRing k] (t : k) (n : Multiplicative ℕ) :
    gradedPowChar k t n = t ^ n.toAdd := rfl

/-- Unit distortion `Λ^(t)` on `GradedObject ℕ (ModuleCat.{u} k)`, acting in degree `n` by
`t ^ n • 𝟙 (V n)` (`Example 5.4`). -/
noncomputable def gradedPowEndo (k : Type u) [CommRing k] (t : k) :
    𝟭 (GradedObject ℕ (ModuleCat.{u} k)) ⟶ 𝟭 (GradedObject ℕ (ModuleCat.{u} k)) :=
  gradedCharEndo (gradedPowChar k t)

theorem gradedPowEndo_def (k : Type u) [CommRing k] (t : k) :
    gradedPowEndo k t = gradedCharEndo (gradedPowChar k t) := by rfl

@[simp]
theorem gradedPowEndo_app_apply (k : Type u) [CommRing k] (t : k)
    (V : GradedObject ℕ (ModuleCat.{u} k)) (n : ℕ) :
    (gradedPowEndo k t).app V n = t ^ n • 𝟙 (V n) := by rfl

@[simp]
theorem gradedPowEndo_tensorUnit (k : Type u) [CommRing k] (t : k) :
    (gradedPowEndo k t).app (𝟙_ (GradedObject ℕ (ModuleCat.{u} k))) =
      𝟙 (𝟙_ (GradedObject ℕ (ModuleCat.{u} k))) :=
  gradedCharEndo_tensorUnit (gradedPowChar k t)

theorem gradedPowEndo_tensor (k : Type u) [CommRing k] (t : k)
    (V W : GradedObject ℕ (ModuleCat.{u} k)) :
    (gradedPowEndo k t).app (V ⊗ W) = (gradedPowEndo k t).app V ⊗ₘ (gradedPowEndo k t).app W :=
  gradedCharEndo_tensor (gradedPowChar k t) V W

/-- Distorted monoidal category on `GradedObject ℕ (ModuleCat.{u} k)` pairing `Λ^(t)` with
the symmetric braiding (`Example 5.4`). -/
@[instance_reducible]
noncomputable def gradedPowDistorted (k : Type u) [CommRing k] (t : k) :
    DistortedMonoidalCategory.{u} (GradedObject ℕ (ModuleCat.{u} k)) :=
  withUnitDistortion (distortedOfBraided (GradedObject ℕ (ModuleCat.{u} k)))
    (gradedPowEndo k t) (gradedPowEndo_tensorUnit k t) (gradedPowEndo_tensor k t)

@[simp]
theorem gradedPowDistorted_unitDistortion (k : Type u) [CommRing k] (t : k) :
    @DistortedMonoidalCategory.unitDistortion (GradedObject ℕ (ModuleCat.{u} k)) _ _
        (gradedPowDistorted k t) = gradedPowEndo k t := by rfl

@[simp]
theorem gradedPowDistorted_distortion (k : Type u) [CommRing k] (t : k)
    (V W : GradedObject ℕ (ModuleCat.{u} k)) :
    @DistortedMonoidalCategory.distortion (GradedObject ℕ (ModuleCat.{u} k)) _ _
        (gradedPowDistorted k t) V W = (β_ V W).hom :=
  distortedOfBraided_distortion (GradedObject ℕ (ModuleCat.{u} k)) V W

/-- Distorted monoidal category on `GradedObject ℕ (ModuleCat.{u} k)` pairing `Λ^(t)` with the
non-invertible `degZeroGuardProjector` twist (`Example 5.4`). -/
@[instance_reducible]
noncomputable def gradedPowGuardDistorted (k : Type u) [CommRing k] (t : k) :
    DistortedMonoidalCategory.{u} (GradedObject ℕ (ModuleCat.{u} k)) :=
  withUnitDistortion (degZeroGuardDistorted k) (gradedPowEndo k t)
    (gradedPowEndo_tensorUnit k t) (gradedPowEndo_tensor k t)

@[simp]
theorem gradedPowGuardDistorted_unitDistortion (k : Type u) [CommRing k] (t : k) :
    @DistortedMonoidalCategory.unitDistortion (GradedObject ℕ (ModuleCat.{u} k)) _ _
        (gradedPowGuardDistorted k t) = gradedPowEndo k t := by rfl

@[simp]
theorem gradedPowGuardDistorted_distortion (k : Type u) [CommRing k] (t : k)
    (V W : GradedObject ℕ (ModuleCat.{u} k)) :
    @DistortedMonoidalCategory.distortion (GradedObject ℕ (ModuleCat.{u} k)) _ _
        (gradedPowGuardDistorted k t) V W = degZeroGuardProjector V W ≫ (β_ V W).hom :=
  degZeroGuardDistorted_distortion k V W

/-- Whenever `t ≠ 1` in a commutative ring `k`, `(gradedPowEndo k t).app V ≠ 𝟙 V` on
`V = (single 1).obj (ModuleCat.of k k)`. -/
theorem gradedPowEndo_single_one_ne_id {k : Type u} [CommRing k] {t : k} (ht : t ≠ 1) :
    let V : GradedObject ℕ (ModuleCat.{u} k) := (single (1 : ℕ)).obj (ModuleCat.of k k)
    (gradedPowEndo k t).app V ≠ 𝟙 V := by
  intro V h
  have h1 := congrFun h 1
  rw [gradedPowEndo_app_apply, pow_one] at h1
  exact ht (smul_id_eq_id_of_iso_moduleCat (singleObjApplyIso 1 (ModuleCat.of k k)) h1)

/-- Whenever `t ≠ 1`, `gradedPowEndo k t ≠ 𝟙 _` (`Example 5.4`). -/
theorem gradedPowEndo_ne_id {k : Type u} [CommRing k] {t : k} (ht : t ≠ 1) :
    gradedPowEndo k t ≠ 𝟙 (𝟭 (GradedObject ℕ (ModuleCat.{u} k))) :=
  fun h ↦ gradedPowEndo_single_one_ne_id ht
    (congrArg (fun θ : 𝟭 (GradedObject ℕ (ModuleCat.{u} k)) ⟶ _ ↦
      θ.app ((single (1 : ℕ)).obj (ModuleCat.of k k))) h)

/-- At `t = 0`, `(gradedPowEndo k 0).app ((single 1).obj (ModuleCat.of k k))` is not invertible
(`Example 5.4`). -/
theorem not_isIso_gradedPowEndo_zero {k : Type u} [CommRing k] [Nontrivial k] :
    ¬ IsIso ((gradedPowEndo k 0).app ((single (1 : ℕ)).obj (ModuleCat.of k k))) := by
  intro hiso
  let V : GradedObject ℕ (ModuleCat.{u} k) := (single (1 : ℕ)).obj (ModuleCat.of k k)
  have hiso1 : IsIso (((gradedPowEndo k 0).app V) 1) :=
    ((eval 1).mapIso (asIso ((gradedPowEndo k 0).app V))).isIso_hom
  rw [gradedPowEndo_app_apply, pow_one, zero_smul] at hiso1
  exact false_of_isIso_zero_moduleCat (singleObjApplyIso 1 (ModuleCat.of k k)).symm hiso1

/-- At `t = -1`, `gradedPowEndo k (-1)` acts by `((-1 : k) ^ n) • 𝟙 (V n)` (`Example 5.4`). -/
theorem gradedPowEndo_neg_one_apply (k : Type u) [CommRing k]
    (V : GradedObject ℕ (ModuleCat.{u} k)) (n : ℕ) :
    (gradedPowEndo k (-1)).app V n = ((-1 : k) ^ n) • 𝟙 (V n) :=
  gradedPowEndo_app_apply k (-1) V n

/-- Whenever `(2 : k) ≠ 0`, `((-1 : k) ^ 1) • 𝟙 _ ≠ 𝟙 _` on degree `1` of
`(single 1).obj (ModuleCat.of k k)`. -/
theorem gradedPowEndo_neg_one_deg_one_ne_id {k : Type u} [CommRing k] (h2 : (2 : k) ≠ 0) :
    let V : GradedObject ℕ (ModuleCat.{u} k) := (single (1 : ℕ)).obj (ModuleCat.of k k)
    ((-1 : k) ^ 1) • 𝟙 (V 1) ≠ 𝟙 (V 1) := by
  intro V heq
  have hpow := smul_id_eq_id_of_iso_moduleCat (singleObjApplyIso 1 (ModuleCat.of k k)) heq
  rw [pow_one] at hpow
  have hadd : (-1 : k) + 1 = 1 + 1 := congrArg (· + (1 : k)) hpow
  exact h2 (by rw [← one_add_one_eq_two, ← hadd, neg_add_cancel])

end NGradedLambda

/-! ### 5. Independence of `(D4)` from `(D1)`–`(D3)` (`Example 5.5`) -/

section D4Counter

/-- Arbitrary degree-wise scalar endo-natural transformation on `GradedObject ℕ (ModuleCat.{u} k)`
associated with a sequence `a : ℕ → k` (`Example 5.5`). -/
noncomputable def gradedSeqEndo (k : Type u) [CommRing k] (a : ℕ → k) :
    𝟭 (GradedObject ℕ (ModuleCat.{u} k)) ⟶ 𝟭 (GradedObject ℕ (ModuleCat.{u} k)) where
  app V n := a n • 𝟙 (V n)
  naturality _ _ f := by ext n; simp [Linear.comp_smul, Linear.smul_comp]

theorem gradedSeqEndo_app_def (k : Type u) [CommRing k] (a : ℕ → k)
    (V : GradedObject ℕ (ModuleCat.{u} k)) :
    (gradedSeqEndo k a).app V = fun n ↦ a n • 𝟙 (V n) := by rfl

@[simp]
theorem gradedSeqEndo_app_apply (k : Type u) [CommRing k] (a : ℕ → k)
    (V : GradedObject ℕ (ModuleCat.{u} k)) (n : ℕ) :
    (gradedSeqEndo k a).app V n = a n • 𝟙 (V n) := by rfl

/-- When `a 0 = 1`, `gradedSeqEndo k a` satisfies `(D2)` unit normalization `Λ_{𝟙} = 𝟙`. -/
theorem gradedSeqEndo_tensorUnit {k : Type u} [CommRing k] {a : ℕ → k} (ha0 : a 0 = 1) :
    (gradedSeqEndo k a).app (𝟙_ (GradedObject ℕ (ModuleCat.{u} k))) =
      𝟙 (𝟙_ (GradedObject ℕ (ModuleCat.{u} k))) := by
  refine GradedObject.hom_ext _ _ fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp [ha0]
  · exact (Monoidal.isInitialTensorUnitApply (C := ModuleCat.{u} k) n hn).hom_ext _ _

/-- When `a 0 = 1`, `Λ := gradedSeqEndo k a` and `σ X Y := (β_ X Y).hom` satisfy all axioms
`(D1)`–`(D3)` (`Example 5.5`). -/
theorem gradedSeq_D1_to_D3 {k : Type u} [CommRing k] {a : ℕ → k} (ha0 : a 0 = 1) :
    (∀ {X X' Y Y' : GradedObject ℕ (ModuleCat.{u} k)} (f : X ⟶ X') (g : Y ⟶ Y'),
        (f ⊗ₘ g) ≫ (β_ X' Y').hom = (β_ X Y).hom ≫ (g ⊗ₘ f)) ∧
      (∀ X : GradedObject ℕ (ModuleCat.{u} k),
        (β_ X (𝟙_ (GradedObject ℕ (ModuleCat.{u} k)))).hom = (ρ_ X).hom ≫ (λ_ X).inv) ∧
      (∀ X : GradedObject ℕ (ModuleCat.{u} k),
        (β_ (𝟙_ (GradedObject ℕ (ModuleCat.{u} k))) X).hom = (λ_ X).hom ≫ (ρ_ X).inv) ∧
      ((gradedSeqEndo k a).app (𝟙_ (GradedObject ℕ (ModuleCat.{u} k))) = 𝟙 _) ∧
      (∀ X Y Z : GradedObject ℕ (ModuleCat.{u} k),
        (β_ (X ⊗ Y) Z).hom = (α_ X Y Z).hom ≫ (X ◁ (β_ Y Z).hom) ≫
          (α_ X Z Y).inv ≫ ((β_ X Z).hom ▷ Y) ≫ (α_ Z X Y).hom) ∧
      (∀ X Y Z : GradedObject ℕ (ModuleCat.{u} k),
        (β_ X (Y ⊗ Z)).hom = (α_ X Y Z).inv ≫ ((β_ X Y).hom ▷ Z) ≫
          (α_ Y X Z).hom ≫ (Y ◁ (β_ X Z).hom) ≫ (α_ Y Z X).inv) :=
  ⟨fun f g ↦ BraidedCategory.braiding_naturality f g,
    fun X ↦ braiding_tensorUnit_right X,
    fun X ↦ braiding_tensorUnit_left X,
    gradedSeqEndo_tensorUnit ha0,
    fun X Y Z ↦ BraidedCategory.braiding_tensor_left_hom X Y Z,
    fun X Y Z ↦ BraidedCategory.braiding_tensor_right_hom X Y Z⟩

/-- Counterexample scalar sequence `(1, 1, 0, 0, ...)` refuting `(D4)` (`Example 5.5`). -/
@[expose]
def aCounter (k : Type u) [CommRing k] : ℕ → k
  | 0 => 1
  | 1 => 1
  | _ => 0

@[simp]
theorem aCounter_zero (k : Type u) [CommRing k] : aCounter k 0 = 1 := rfl

@[simp]
theorem aCounter_one (k : Type u) [CommRing k] : aCounter k 1 = 1 := rfl

@[simp]
theorem aCounter_add_two (k : Type u) [CommRing k] (n : ℕ) : aCounter k (n + 2) = 0 := rfl

/-- Failure of `(D4)` on `V ⊗ V` for `V = (single 1).obj (ModuleCat.of k k)` under
`aCounter k` (`Example 5.5`). -/
theorem gradedSeqEndo_aCounter_tensor_ne {k : Type u} [CommRing k] [Nontrivial k] :
    let V : GradedObject ℕ (ModuleCat.{u} k) := (single (1 : ℕ)).obj (ModuleCat.of k k)
    (gradedSeqEndo k (aCounter k)).app (V ⊗ V) ≠
      (gradedSeqEndo k (aCounter k)).app V ⊗ₘ (gradedSeqEndo k (aCounter k)).app V := by
  intro V heq
  have h2 := congrArg (fun φ : V ⊗ V ⟶ V ⊗ V ↦ ιTensorObj V V 1 1 2 rfl ≫ φ 2) heq
  change ιTensorObj V V 1 1 2 rfl ≫
      ((gradedSeqEndo k (aCounter k)).app (Monoidal.tensorObj V V) 2) =
    ιTensorObj V V 1 1 2 rfl ≫ Monoidal.tensorHom ((gradedSeqEndo k (aCounter k)).app V)
      ((gradedSeqEndo k (aCounter k)).app V) 2 at h2
  dsimp only [Functor.id_obj] at h2
  rw [gradedSeqEndo_app_apply, aCounter_add_two k 0, zero_smul, Limits.comp_zero, ι_tensorHom,
    gradedSeqEndo_app_apply, aCounter_one, one_smul,
    MonoidalCategory.id_tensorHom_id, id_comp] at h2
  have hiso : IsIso (ιTensorObj V V 1 1 2 rfl) := ιTensorObj_single_isIso 1 1 2 rfl _ _
  have hisoZero : IsIso (0 : V 1 ⊗ V 1 ⟶ (V ⊗ V) 2) := by rw [h2]; exact hiso
  exact false_of_isIso_zero_moduleCat (singlePairIsoBase 1 1) hisoZero

/-- No `DistortedMonoidalCategory` structure on `GradedObject ℕ (ModuleCat.{u} k)` can have
`unitDistortion = gradedSeqEndo k (aCounter k)` (`Example 5.5`). -/
theorem not_exists_distorted_aCounter {k : Type u} [CommRing k] [Nontrivial k] :
    ¬ ∃ d : DistortedMonoidalCategory.{u} (GradedObject ℕ (ModuleCat.{u} k)),
      d.unitDistortion = gradedSeqEndo k (aCounter k) := by
  rintro ⟨d, hd⟩
  let V : GradedObject ℕ (ModuleCat.{u} k) := (single (1 : ℕ)).obj (ModuleCat.of k k)
  have hD4 := @DistortedMonoidalCategory.unitDistortion_tensor
    (GradedObject ℕ (ModuleCat.{u} k)) _ _ d V V
  rw [hd] at hD4
  exact gradedSeqEndo_aCounter_tensor_ne hD4

end D4Counter

/-! ### 6. Scope of `(SΛ)` on Totalization Functors (`Remark 2.5`) -/

section ScopeSLambda

open PaperLib.CategoryTheory.GradedObject (SuperGradedObject)

/-- For `t ≠ 1`, the forgetful totalization functor `total ℕ (ModuleCat.{u} k)` violates `(SΛ)`
at `V = (single 1).obj (ModuleCat.of k k)` (`Remark 2.5`). -/
theorem total_gradedPowEndo_single_one_ne_id {k : Type u} [CommRing k] {t : k} (ht : t ≠ 1) :
    let V : GradedObject ℕ (ModuleCat.{u} k) := (single (1 : ℕ)).obj (ModuleCat.of k k)
    (GradedObject.total ℕ (ModuleCat.{u} k)).map ((gradedPowEndo k t).app V) ≠
      𝟙 ((GradedObject.total ℕ (ModuleCat.{u} k)).obj V) := by
  intro V heq
  let e : (GradedObject.total ℕ (ModuleCat.{u} k)).obj V ≅ ModuleCat.of k k :=
    TauCeti.gradedObjectTotalSingleIso (ModuleCat.{u} k) (1 : ℕ) (ModuleCat.of k k)
  have h1 := congrArg (fun φ ↦ (singleObjApplyIso (1 : ℕ) (ModuleCat.of k k)).inv ≫
    ιTotal V 1 ≫ φ ≫ e.hom) heq
  dsimp only [Functor.id_obj] at h1
  simp only [ιTotal_total_map_assoc, gradedPowEndo_app_apply, pow_one, Linear.smul_comp,
    id_comp, Linear.comp_smul] at h1
  have heι : ιTotal V 1 ≫ e.hom = (singleObjApplyIso (1 : ℕ) (ModuleCat.of k k)).hom :=
    TauCeti.ι_gradedObjectTotalSingleIso_hom (ModuleCat.{u} k) 1 (ModuleCat.of k k)
  rw [heι, Iso.inv_hom_id] at h1
  have hval := congrArg (fun φ : ModuleCat.of k k ⟶ ModuleCat.of k k ↦ φ.hom (1 : k)) h1
  simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply,
    smul_eq_mul, mul_one] at hval
  exact ht hval

/-- When `t ≠ 1`, `GradedObject.total ℕ (ModuleCat.{u} k)` is not `σ`-lax distorted from
`gradedPowDistorted k t` to `distortedOfBraided (ModuleCat.{u} k)` (`Remark 2.5`). -/
theorem not_isLaxDistorted_total_gradedPowDistorted {k : Type u} [CommRing k] {t : k}
    (ht : t ≠ 1) :
    ¬ @IsLaxDistorted _ _ _ (gradedPowDistorted k t) _ _ _
        (distortedOfBraided (ModuleCat.{u} k)) (GradedObject.total ℕ (ModuleCat.{u} k)) _ := by
  intro h
  have hunit := @IsLaxDistorted.map_unitDistortion _ _ _ (gradedPowDistorted k t) _ _ _
    (distortedOfBraided (ModuleCat.{u} k)) (GradedObject.total ℕ (ModuleCat.{u} k)) _ h
    ((single (1 : ℕ)).obj (ModuleCat.of k k))
  simp only [gradedPowDistorted_unitDistortion, distortedOfBraided_unitDistortion,
    NatTrans.id_app] at hunit
  exact total_gradedPowEndo_single_one_ne_id ht hunit

/-- Parity sign character `Multiplicative (ZMod 2) →* k` sending `0 ↦ 1` and `1 ↦ -1`. -/
@[expose]
def superSignChar (k : Type u) [CommRing k] : Multiplicative (ZMod 2) →* k where
  toFun m := if m.toAdd = 0 then 1 else -1
  map_one' := by simp
  map_mul' m n := by
    have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz m.toAdd with hm | hm <;> rcases hz n.toAdd with hn | hn <;>
      simp [hm, hn, show (1 : ZMod 2) + 1 = 0 by decide]

theorem superSignChar_ofAdd_zero (k : Type u) [CommRing k] :
    superSignChar k (Multiplicative.ofAdd (0 : ZMod 2)) = 1 := by simp

@[simp]
theorem superSignChar_ofAdd_one (k : Type u) [CommRing k] :
    superSignChar k (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by simp [superSignChar]

/-- Parity sign unit distortion `Λ_V = 𝟙_{V₀} ⊕ (-𝟙_{V₁})` on
`SuperGradedObject (ModuleCat.{u} k)` (`Remark 2.5`). -/
noncomputable def superSignEndo (k : Type u) [CommRing k] :
    𝟭 (SuperGradedObject (ModuleCat.{u} k)) ⟶ 𝟭 (SuperGradedObject (ModuleCat.{u} k)) :=
  gradedCharEndo (C := ModuleCat.{u} k) (superSignChar k)

@[simp]
theorem superSignEndo_app_apply (k : Type u) [CommRing k]
    (V : SuperGradedObject (ModuleCat.{u} k)) (m : ZMod 2) :
    (superSignEndo k).app V m = superSignChar k (Multiplicative.ofAdd m) • 𝟙 (V m) :=
  gradedCharEndo_app_apply (C := ModuleCat.{u} k) (superSignChar k) V.toBicharacter.toGraded m

theorem superSignEndo_app_zero (k : Type u) [CommRing k]
    (V : SuperGradedObject (ModuleCat.{u} k)) : (superSignEndo k).app V 0 = 𝟙 (V 0) := by simp

theorem superSignEndo_app_one (k : Type u) [CommRing k]
    (V : SuperGradedObject (ModuleCat.{u} k)) : (superSignEndo k).app V 1 = -(𝟙 (V 1)) := by simp

@[simp]
theorem superSignEndo_tensorUnit (k : Type u) [CommRing k] :
    (superSignEndo k).app (𝟙_ (SuperGradedObject (ModuleCat.{u} k))) =
      𝟙 (𝟙_ (SuperGradedObject (ModuleCat.{u} k))) :=
  gradedCharEndo_tensorUnit (C := ModuleCat.{u} k) (superSignChar k)

theorem superSignEndo_tensor (k : Type u) [CommRing k]
    (V W : SuperGradedObject (ModuleCat.{u} k)) :
    (superSignEndo k).app (V ⊗ W) = (superSignEndo k).app V ⊗ₘ (superSignEndo k).app W :=
  gradedCharEndo_tensor (C := ModuleCat.{u} k) (superSignChar k)
    V.toBicharacter.toGraded W.toBicharacter.toGraded

/-- Distorted monoidal category on `SuperGradedObject (ModuleCat.{u} k)` combining the parity
sign unit distortion `superSignEndo k` with the Koszul braiding `(β_ X Y).hom` (`Remark 2.5`).
-/
@[instance_reducible]
noncomputable def superSignDistorted (k : Type u) [CommRing k] :
    DistortedMonoidalCategory.{u} (SuperGradedObject (ModuleCat.{u} k)) :=
  withUnitDistortion (distortedOfBraided (SuperGradedObject (ModuleCat.{u} k)))
    (superSignEndo k) (superSignEndo_tensorUnit k) (superSignEndo_tensor k)

@[simp]
theorem superSignDistorted_unitDistortion (k : Type u) [CommRing k] :
    @DistortedMonoidalCategory.unitDistortion (SuperGradedObject (ModuleCat.{u} k)) _ _
        (superSignDistorted k) = superSignEndo k := by rfl

@[simp]
theorem superSignDistorted_distortion (k : Type u) [CommRing k]
    (V W : SuperGradedObject (ModuleCat.{u} k)) :
    @DistortedMonoidalCategory.distortion (SuperGradedObject (ModuleCat.{u} k)) _ _
        (superSignDistorted k) V W = (β_ V W).hom :=
  distortedOfBraided_distortion (SuperGradedObject (ModuleCat.{u} k)) V W

/-- Forgetful totalization functor `SuperGradedObject (ModuleCat.{u} k) ⥤ ModuleCat.{u} k`
sending a super-graded `k`-module `V` to `∐ i : ZMod 2, V i` (`Remark 2.5`). -/
@[expose]
noncomputable def superTotal (k : Type u) [CommRing k] :
    SuperGradedObject (ModuleCat.{u} k) ⥤ ModuleCat.{u} k where
  obj V := (GradedObject.total (ZMod 2) (ModuleCat.{u} k)).obj V.toBicharacter.toGraded
  map f := (GradedObject.total (ZMod 2) (ModuleCat.{u} k)).map f
  map_id X := (GradedObject.total (ZMod 2) (ModuleCat.{u} k)).map_id X.toBicharacter.toGraded
  map_comp f g := (GradedObject.total (ZMod 2) (ModuleCat.{u} k)).map_comp f g

@[simp]
theorem superTotal_obj (k : Type u) [CommRing k] (V : SuperGradedObject (ModuleCat.{u} k)) :
    (superTotal k).obj V =
      (GradedObject.total (ZMod 2) (ModuleCat.{u} k)).obj V.toBicharacter.toGraded := rfl

@[simp]
theorem superTotal_map (k : Type u) [CommRing k]
    {V W : SuperGradedObject (ModuleCat.{u} k)} (f : V ⟶ W) :
    (superTotal k).map f = (GradedObject.total (ZMod 2) (ModuleCat.{u} k)).map f := rfl

/-- Lax monoidal structure on `superTotal k` inherited from `totalLaxMonoidal`. -/
@[instance_reducible]
noncomputable instance instLaxMonoidalSuperTotal (k : Type u) [CommRing k] :
    (superTotal k).LaxMonoidal :=
  let _ : ∀ (X₁ X₂ X₃ X₄ : GradedObject (ZMod 2) (ModuleCat.{u} k)),
      HasTensor₄ObjExt X₁ X₂ X₃ X₄ := fun _ _ _ _ ↦ inferInstance
  let _ : MonoidalCategory (GradedObject (ZMod 2) (ModuleCat.{u} k)) := inferInstance
  let _ : (GradedObject.total (ZMod 2) (ModuleCat.{u} k)).LaxMonoidal := totalLaxMonoidal
  { ε := Functor.LaxMonoidal.ε (GradedObject.total (ZMod 2) (ModuleCat.{u} k))
    μ := fun X Y ↦ Functor.LaxMonoidal.μ (GradedObject.total (ZMod 2) (ModuleCat.{u} k))
      X.toBicharacter.toGraded Y.toBicharacter.toGraded
    μ_natural_left := fun f Z ↦ Functor.LaxMonoidal.μ_natural_left
      (F := GradedObject.total (ZMod 2) (ModuleCat.{u} k)) f Z.toBicharacter.toGraded
    μ_natural_right := fun X g ↦ Functor.LaxMonoidal.μ_natural_right
      (F := GradedObject.total (ZMod 2) (ModuleCat.{u} k)) X.toBicharacter.toGraded g
    associativity := fun X Y Z ↦ Functor.LaxMonoidal.associativity
      (F := GradedObject.total (ZMod 2) (ModuleCat.{u} k))
      X.toBicharacter.toGraded Y.toBicharacter.toGraded Z.toBicharacter.toGraded
    left_unitality := fun X ↦ Functor.LaxMonoidal.left_unitality
      (F := GradedObject.total (ZMod 2) (ModuleCat.{u} k)) X.toBicharacter.toGraded
    right_unitality := fun X ↦ Functor.LaxMonoidal.right_unitality
      (F := GradedObject.total (ZMod 2) (ModuleCat.{u} k)) X.toBicharacter.toGraded }

/-- Whenever `(2 : k) ≠ 0`, `superTotal k` violates `(SΛ)` for `superSignEndo k` on
`V = (single 1).obj (ModuleCat.of k k)` (`Remark 2.5`). -/
theorem not_superTotal_map_superSignEndo {k : Type u} [CommRing k] (h2 : (2 : k) ≠ 0) :
    let V : SuperGradedObject (ModuleCat.{u} k) :=
      (single (1 : ZMod 2)).obj (ModuleCat.of k k)
    (superTotal k).map ((superSignEndo k).app V) ≠ 𝟙 ((superTotal k).obj V) := by
  intro V heq
  let Vg : GradedObject (ZMod 2) (ModuleCat.{u} k) := V.toBicharacter.toGraded
  let φ : Vg ⟶ Vg := (superSignEndo k).app V
  have heq' : (GradedObject.total (ZMod 2) (ModuleCat.{u} k)).map φ =
      𝟙 ((GradedObject.total (ZMod 2) (ModuleCat.{u} k)).obj Vg) := heq
  let e : (GradedObject.total (ZMod 2) (ModuleCat.{u} k)).obj Vg ≅ ModuleCat.of k k :=
    TauCeti.gradedObjectTotalSingleIso (ModuleCat.{u} k) (1 : ZMod 2) (ModuleCat.of k k)
  have h1 := congrArg (fun ψ ↦ (singleObjApplyIso (1 : ZMod 2) (ModuleCat.of k k)).inv ≫
    ιTotal Vg 1 ≫ ψ ≫ e.hom) heq'
  rw [ιTotal_total_map_assoc] at h1
  have hφ1 : φ 1 = -(𝟙 (Vg 1)) := superSignEndo_app_one k V
  rw [hφ1, Preadditive.neg_comp, Preadditive.comp_neg, id_comp, id_comp] at h1
  have heι : ιTotal Vg 1 ≫ e.hom = (singleObjApplyIso (1 : ZMod 2) (ModuleCat.of k k)).hom :=
    TauCeti.ι_gradedObjectTotalSingleIso_hom (ModuleCat.{u} k) 1 (ModuleCat.of k k)
  rw [heι, Iso.inv_hom_id] at h1
  have hval := congrArg (fun ψ : ModuleCat.of k k ⟶ ModuleCat.of k k ↦ ψ.hom (1 : k)) h1
  simp only [ModuleCat.hom_neg, ModuleCat.hom_id, LinearMap.neg_apply,
    LinearMap.id_apply] at hval
  have hadd : (-1 : k) + 1 = 1 + 1 := congrArg (· + (1 : k)) hval
  exact h2 (by rw [← one_add_one_eq_two, ← hadd, neg_add_cancel])

private lemma neg_eq_self_of_two_eq_zero {k : Type u} [CommRing k] (h2 : (2 : k) = 0) :
    (-1 : k) = 1 :=
  (eq_neg_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two, h2])).symm

private lemma neg_hom_eq_self_of_two_eq_zero {k : Type u} [CommRing k] (h2 : (2 : k) = 0)
    {A B : ModuleCat.{u} k} (f : A ⟶ B) : -f = f :=
  neg_eq_of_add_eq_zero_left
    (by rw [← one_smul k f, ← add_smul, one_add_one_eq_two, h2, zero_smul])

/-- When `(2 : k) = 0`, `superSignEndo k = 𝟙 _` (`Remark 2.5`). -/
theorem superSignEndo_eq_id_of_two_eq_zero {k : Type u} [CommRing k] (h2 : (2 : k) = 0) :
    superSignEndo k = 𝟙 (𝟭 (SuperGradedObject (ModuleCat.{u} k))) := by
  ext V
  refine GradedObject.hom_ext _ _ fun m ↦ ?_
  rw [NatTrans.id_app, superSignEndo_app_apply]
  change superSignChar k (Multiplicative.ofAdd m) • 𝟙 (V m) = 𝟙 (V m)
  rcases (by revert m; decide : m = 0 ∨ m = 1) with rfl | rfl
  · simp
  · simp [neg_eq_self_of_two_eq_zero h2]

/-- When `(2 : k) = 0`, `superTotal k` is `σ`-lax distorted from `superSignDistorted k` to
`distortedOfBraided (ModuleCat.{u} k)` (`Remark 2.5`). -/
theorem isLaxDistorted_superTotal_of_two_eq_zero {k : Type u} [CommRing k] (h2 : (2 : k) = 0) :
    @IsLaxDistorted _ _ _ (superSignDistorted k) _ _ _
      (distortedOfBraided (ModuleCat.{u} k)) (superTotal k) _ := by
  let : ∀ (X₁ X₂ X₃ X₄ : GradedObject (ZMod 2) (ModuleCat.{u} k)),
      HasTensor₄ObjExt X₁ X₂ X₃ X₄ := fun _ _ _ _ ↦ inferInstance
  let : MonoidalCategory (GradedObject (ZMod 2) (ModuleCat.{u} k)) := inferInstance
  let : (GradedObject.total (ZMod 2) (ModuleCat.{u} k)).LaxMonoidal := totalLaxMonoidal
  refine @IsLaxDistorted.mk _ _ _ (superSignDistorted k) _ _ _
      (distortedOfBraided (ModuleCat.{u} k)) (superTotal k) _ (fun Z ↦ ?_) (fun X Y ↦ ?_)
  · rw [superSignDistorted_unitDistortion, distortedOfBraided_unitDistortion,
      NatTrans.id_app, superSignEndo_eq_id_of_two_eq_zero h2, NatTrans.id_app,
      CategoryTheory.Functor.map_id]
    rfl
  · rw [superSignDistorted_distortion, distortedOfBraided_distortion]
    let βXY : Monoidal.tensorObj X.toBicharacter.toGraded Y.toBicharacter.toGraded ⟶
        Monoidal.tensorObj Y.toBicharacter.toGraded X.toBicharacter.toGraded :=
      (PaperLib.CategoryTheory.GradedObject.Monoidal.twistedBraiding Superalgebra.koszulSign
        X.toBicharacter.toGraded Y.toBicharacter.toGraded).hom
    refine total_tensor_hom_ext fun i j ↦ ?_
    change (ιTotal X.toBicharacter.toGraded i ⊗ₘ ιTotal Y.toBicharacter.toGraded j) ≫
        Functor.LaxMonoidal.μ (GradedObject.total (ZMod 2) (ModuleCat.{u} k))
          X.toBicharacter.toGraded Y.toBicharacter.toGraded ≫
        (GradedObject.total (ZMod 2) (ModuleCat.{u} k)).map βXY =
      (ιTotal X.toBicharacter.toGraded i ⊗ₘ ιTotal Y.toBicharacter.toGraded j) ≫
        (β_ ((GradedObject.total (ZMod 2) (ModuleCat.{u} k)).obj X.toBicharacter.toGraded)
          ((GradedObject.total (ZMod 2) (ModuleCat.{u} k)).obj Y.toBicharacter.toGraded)).hom ≫
        Functor.LaxMonoidal.μ (GradedObject.total (ZMod 2) (ModuleCat.{u} k))
          Y.toBicharacter.toGraded X.toBicharacter.toGraded
    rw [ιTotal_tensorHom_ιTotal_total_μ_assoc _ _ i j (i + j) rfl, ιTotal_total_map]
    dsimp only [βXY]
    rw [PaperLib.CategoryTheory.GradedObject.Monoidal.ιTensorObj_twistedBraiding_hom_assoc,
      BraidedCategory.braiding_naturality_assoc,
      ιTotal_tensorHom_ιTotal_total_μ _ _ j i (i + j) (add_comm j i)]
    rcases (by revert i; decide : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by revert j; decide : j = 0 ∨ j = 1) with rfl | rfl
    · simp; rfl
    · simp; rfl
    · simp; rfl
    · have hsign : (Superalgebra.koszulSign (1 : ZMod 2) 1 : ℤ) = -1 := by decide
      rw [hsign, neg_one_smul, Preadditive.neg_comp]
      exact (neg_hom_eq_self_of_two_eq_zero h2 _).trans (by rfl)

/-- Failure of `(SΛ)` for `superTotal k` holds iff `(2 : k) ≠ 0` (`Remark 2.5`). -/
theorem not_SLambda_superTotal_iff {k : Type u} [CommRing k] :
    (¬ ∀ Z : SuperGradedObject (ModuleCat.{u} k),
        (superTotal k).map ((superSignEndo k).app Z) = 𝟙 ((superTotal k).obj Z)) ↔
      (2 : k) ≠ 0 := by
  refine ⟨fun h h2 ↦ h fun Z ↦ ?_, fun h2 h ↦ not_superTotal_map_superSignEndo h2 (h _)⟩
  rw [superSignEndo_eq_id_of_two_eq_zero h2, NatTrans.id_app, CategoryTheory.Functor.map_id]
  rfl

/-- Failure of `IsLaxDistorted (superTotal k)` holds iff `(2 : k) ≠ 0` (`Remark 2.5`). -/
theorem not_isLaxDistorted_superTotal_iff {k : Type u} [CommRing k] :
    (¬ @IsLaxDistorted _ _ _ (superSignDistorted k) _ _ _
        (distortedOfBraided (ModuleCat.{u} k)) (superTotal k) _) ↔
      (2 : k) ≠ 0 := by
  refine ⟨fun h h2 ↦ h (isLaxDistorted_superTotal_of_two_eq_zero h2), fun h2 h ↦ ?_⟩
  have hunit := @IsLaxDistorted.map_unitDistortion _ _ _ (superSignDistorted k) _ _ _
    (distortedOfBraided (ModuleCat.{u} k)) (superTotal k) _ h
    ((single (1 : ZMod 2)).obj (ModuleCat.of k k))
  simp only [superSignDistorted_unitDistortion, distortedOfBraided_unitDistortion,
    NatTrans.id_app] at hunit
  exact not_superTotal_map_superSignEndo h2 hunit

end ScopeSLambda

/-! ### 7. Rigidity of Monoidal Endomorphisms of `Id` on `ModuleCat k` (`Proposition 6.4`) -/

section LambdaVect

/-- Every natural transformation `Λ : 𝟭 (ModuleCat.{u} k) ⟶ 𝟭 (ModuleCat.{u} k)` acts on each
module `V` by scalar multiplication by `c = (Λ.app (ModuleCat.of k k)).hom 1`
(`Proposition 6.4`). -/
theorem nat_id_moduleCat_eq_smul {k : Type u} [CommRing k]
    (Λ : 𝟭 (ModuleCat.{u} k) ⟶ 𝟭 (ModuleCat.{u} k)) (V : ModuleCat.{u} k) :
    Λ.app V =
      ModuleCat.Hom.hom (A := ModuleCat.of k k) (B := ModuleCat.of k k)
        (Λ.app (ModuleCat.of k k)) (1 : k) • 𝟙 V := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v : V ↦ ?_)
  let f : ModuleCat.of k k ⟶ V := ModuleCat.ofHom
    { toFun := fun r ↦ r • v
      map_add' := fun r s ↦ add_smul r s v
      map_smul' := fun r s ↦ by simp [mul_smul] }
  have hnat := congrArg (fun φ : ModuleCat.of k k ⟶ V ↦ φ.hom (1 : k)) (Λ.naturality f)
  simp only [Functor.id_obj, Functor.id_map, ModuleCat.hom_comp, LinearMap.comp_apply,
    show f.hom (1 : k) = v from one_smul k v] at hnat
  dsimp only [f, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk, Functor.id_obj] at hnat ⊢
  rw [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply]
  exact hnat

/-- Over an integral domain `k`, a monoidal endo-transformation `Λ` satisfying `(D4)` has scalar
`c = 0 ∨ c = 1` (`Proposition 6.4`). -/
theorem nat_id_moduleCat_smul_eq_zero_or_one {k : Type u} [CommRing k] [IsDomain k]
    (Λ : 𝟭 (ModuleCat.{u} k) ⟶ 𝟭 (ModuleCat.{u} k))
    (hD4 : ∀ V W : ModuleCat.{u} k, Λ.app (V ⊗ W) = Λ.app V ⊗ₘ Λ.app W) :
    ModuleCat.Hom.hom (A := ModuleCat.of k k) (B := ModuleCat.of k k)
        (Λ.app (ModuleCat.of k k)) (1 : k) = 0 ∨
      ModuleCat.Hom.hom (A := ModuleCat.of k k) (B := ModuleCat.of k k)
        (Λ.app (ModuleCat.of k k)) (1 : k) = 1 := by
  let c : k := ModuleCat.Hom.hom (A := ModuleCat.of k k) (B := ModuleCat.of k k)
    (Λ.app (ModuleCat.of k k)) (1 : k)
  let I : ModuleCat.{u} k := ModuleCat.of k k
  have hI : Λ.app I = c • 𝟙 I := nat_id_moduleCat_eq_smul Λ I
  have hII0 : Λ.app (I ⊗ I) = c • 𝟙 (I ⊗ I) := nat_id_moduleCat_eq_smul Λ (I ⊗ I)
  have hII := hD4 I I
  rw [hII0, hI] at hII
  have hRHS : (c • 𝟙 I) ⊗ₘ (c • 𝟙 I) = (c * c) • 𝟙 (I ⊗ I) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      ← MonoidalCategory.tensorHom_def, MonoidalCategory.id_tensorHom_id]
  rw [hRHS] at hII
  have hunit := congrArg (· ≫ (λ_ I).hom) hII
  have heval := congrArg (fun φ : 𝟙_ (ModuleCat.{u} k) ⊗ I ⟶ I ↦ φ.hom ((1 : k) ⊗ₜ[k] (1 : k)))
    hunit
  simp only [Linear.smul_comp, id_comp, ModuleCat.hom_smul, LinearMap.smul_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply, smul_eq_mul, mul_one] at heval
  have hfac : c * (c - 1) = 0 := by rw [mul_sub_one, ← heval, sub_self]
  exact (mul_eq_zero.mp hfac).imp id sub_eq_zero.mp

/-- Over any commutative ring `k`, unit normalization `Λ_{𝟙} = 𝟙` forces
`Λ = 𝟙 (𝟭 (ModuleCat k))`. -/
theorem nat_id_moduleCat_eq_id_of_tensorUnit {k : Type u} [CommRing k]
    (Λ : 𝟭 (ModuleCat.{u} k) ⟶ 𝟭 (ModuleCat.{u} k))
    (hunit : Λ.app (𝟙_ (ModuleCat.{u} k)) = 𝟙 (𝟙_ (ModuleCat.{u} k))) :
    Λ = 𝟙 (𝟭 (ModuleCat.{u} k)) := by
  have hunit' :
      (Λ.app (ModuleCat.of k k) : ModuleCat.of k k ⟶ ModuleCat.of k k) = 𝟙 (ModuleCat.of k k) :=
    hunit
  have hc : ModuleCat.Hom.hom (A := ModuleCat.of k k) (B := ModuleCat.of k k)
      (Λ.app (ModuleCat.of k k)) (1 : k) = 1 := by
    have h1 := congrArg (fun φ : ModuleCat.of k k ⟶ ModuleCat.of k k ↦ φ.hom (1 : k)) hunit'
    simpa only [ModuleCat.hom_id, LinearMap.id_apply] using h1
  ext V
  dsimp only [Functor.id_obj]
  rw [nat_id_moduleCat_eq_smul Λ V, hc, one_smul]
  rfl

/-- Over any commutative ring `k`, every `DistortedMonoidalCategory` structure on
`ModuleCat.{u} k` has trivial unit distortion `Λ = 𝟙 (𝟭 (ModuleCat.{u} k))`
(`Proposition 6.4`). -/
theorem prop_Lambda_vect_commRing (k : Type u) [CommRing k]
    [DistortedMonoidalCategory.{u} (ModuleCat.{u} k)] :
    DistortedMonoidalCategory.unitDistortion (ModuleCat.{u} k) =
      𝟙 (𝟭 (ModuleCat.{u} k)) :=
  nat_id_moduleCat_eq_id_of_tensorUnit
    (DistortedMonoidalCategory.unitDistortion (ModuleCat.{u} k))
    (DistortedMonoidalCategory.unitDistortion_tensorUnit (C := ModuleCat.{u} k))

/-- Over any field `k`, every `DistortedMonoidalCategory` structure on `ModuleCat.{u} k` has
trivial unit distortion `Λ = 𝟙 (𝟭 (ModuleCat.{u} k))` (`Proposition 6.4`). -/
theorem prop_Lambda_vect (k : Type u) [Field k]
    [DistortedMonoidalCategory.{u} (ModuleCat.{u} k)] :
    DistortedMonoidalCategory.unitDistortion (ModuleCat.{u} k) =
      𝟙 (𝟭 (ModuleCat.{u} k)) := by
  let Λ := DistortedMonoidalCategory.unitDistortion (ModuleCat.{u} k)
  rcases nat_id_moduleCat_smul_eq_zero_or_one Λ
      (DistortedMonoidalCategory.unitDistortion_tensor (C := ModuleCat.{u} k)) with hc0 | hc1
  · have hunit' :
        (Λ.app (ModuleCat.of k k) : ModuleCat.of k k ⟶ ModuleCat.of k k) = 𝟙 (ModuleCat.of k k) :=
      DistortedMonoidalCategory.unitDistortion_tensorUnit (C := ModuleCat.{u} k)
    have hunit := congrArg (fun φ : ModuleCat.of k k ⟶ ModuleCat.of k k ↦ φ.hom (1 : k)) hunit'
    simp only [ModuleCat.hom_id, LinearMap.id_apply] at hunit
    exact False.elim (zero_ne_one (hc0.symm.trans hunit))
  · ext V
    dsimp only [Functor.id_obj]
    rw [nat_id_moduleCat_eq_smul Λ V, hc1, one_smul]
    rfl

end LambdaVect

end Papers.arxiv_2511_17544
