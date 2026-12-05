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

public import Papers.arxiv_2510_03130.InterpHom
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Initiality of the Syntactic Model (Theorem 13, `main.tex:559-567`)

This module completes the proof of Theorem 13 (`main.tex:559-567`):

1. For any two chip models `M₁, M₂` and any strong homomorphism `H : ModelHom M₁ M₂`, we construct
   canonical type and context comparison isomorphisms `modelHomTyIso H` and `modelHomCtxIso H`,
   and prove that `H` preserves the denotational semantics of every typing derivation
   (`modelHom_preserves_interpDeriv`, `modelHom_preserves_interp`).
2. Specializing to `M₁ = syntaxModel chip` and applying Proposition 12 (`syntax_interprets_itself`),
   every strong homomorphism `H : ModelHom (syntaxModel chip) M` is canonically naturally
   isomorphic to `interpFunctor M` via a monoidal, action-compatible, and qubit-compatible natural
   isomorphism `modelHomNatIso H` (`modelHomNatIso_unit`, `modelHomNatIso_tensor`,
   `modelHomNatIso_act`, `modelHomNatIso_qubit`, `modelHomNatIso_unique`).
3. Every strict homomorphism `K : StrictModelHom (syntaxModel chip) M` is strictly equal to
   `interpStrictHom M` (`interpStrictHom_unique`), proving that `syntaxModel chip` is an initial
   object in the category `ChipModel chip` of models and strict homomorphisms (`syntax_isInitial`).

## Main definitions

- `modelHomTyIso`, `modelHomCtxIso`: canonical comparison isomorphisms for any `ModelHom M₁ M₂`.
- `modelHomObjIso`: canonical object isomorphism `H.F.obj A ≅ (interpFunctor M).obj A` for
  `H : ModelHom (syntaxModel chip) M`.
- `modelHomNatIso`: canonical natural isomorphism `H.F ≅ interpFunctor M`.
- `syntax_isInitial`: witness `Limits.IsInitial (syntaxModel chip)` in `ChipModel chip`.

## Main results

- `modelHom_preserves_interpDeriv`, `modelHom_preserves_interp`: preservation of denotational
  semantics by arbitrary strong chip-model homomorphisms.
- `modelHomNatIso_unit`, `modelHomNatIso_tensor`, `modelHomNatIso_act`, `modelHomNatIso_qubit`,
  `modelHomNatIso_unique`: Theorem 13 (uniqueness up to canonical natural isomorphism).
- `interpStrictHom_unique`: Theorem 13 (strict uniqueness of `interpStrictHom M`).
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u w₁ w₂ w₃ w₄

variable {chip : QuantumChip.{u}}

attribute [local instance] syntaxCat syntaxMon syntaxSym syntaxActMon syntaxActBraided

/-! ### Helper lemmas for `tensorObjFnIso.hom` -/

private lemma tensorObjFnIso_zero_hom {C D : Type*} [Category C] [MonoidalCategory C]
    [Category D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    {Xs : Fin 0 → C} {Ys : Fin 0 → D} (φ : ∀ i, F.obj (Xs i) ≅ Ys i) :
    (tensorObjFnIso F φ).hom = Functor.OplaxMonoidal.η F := by
  apply (cancel_mono (tensorObjFnIso F φ).inv).mp
  rw [Iso.hom_inv_id, tensorObjFnIso_zero_inv, Functor.Monoidal.η_ε]

private lemma tensorObjFnIso_one_hom {C D : Type*} [Category C] [MonoidalCategory C]
    [Category D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    {Xs : Fin 1 → C} {Ys : Fin 1 → D} (φ : ∀ i, F.obj (Xs i) ≅ Ys i) :
    (tensorObjFnIso F φ).hom = (φ 0).hom := by
  apply (cancel_mono (tensorObjFnIso F φ).inv).mp
  rw [Iso.hom_inv_id, tensorObjFnIso_one_inv, Iso.hom_inv_id]

private lemma tensorObjFnIso_succ₂_hom {C D : Type*} [Category C] [MonoidalCategory C]
    [Category D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    {n : ℕ} {Xs : Fin (n + 2) → C} {Ys : Fin (n + 2) → D} (φ : ∀ i, F.obj (Xs i) ≅ Ys i) :
    (tensorObjFnIso F φ).hom =
      Functor.OplaxMonoidal.δ F (Xs 0) (tensorObjFn fun i ↦ Xs i.succ) ≫
        ((φ 0).hom ⊗ₘ (tensorObjFnIso F fun i ↦ φ i.succ).hom) := by
  apply (cancel_mono (tensorObjFnIso F φ).inv).mp
  rw [Iso.hom_inv_id, tensorObjFnIso_succ₂_inv, Category.assoc, ← Category.assoc (_ ⊗ₘ _),
    tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id, Category.id_comp,
    Functor.Monoidal.δ_μ]

/-! ### Canonical type and context comparison isomorphisms for `ModelHom M₁ M₂` -/

/-- Canonical type comparison isomorphism `H.F.obj [[A]]_{M₁} ≅ [[A]]_{M₂}` induced by a strong
homomorphism `H : ModelHom M₁ M₂` (`main.tex:566`). -/
def modelHomTyIso {M₁ : ChipModel.{u, w₁, w₂} chip} {M₂ : ChipModel.{u, w₃, w₄} chip}
    (H : ModelHom M₁ M₂) : ∀ A : Ty chip, H.F.obj (interpTy M₁ A) ≅ interpTy M₂ A
  | .unit => (Functor.Monoidal.εIso H.F).symm
  | .qubit q => H.qubitIso q
  | .tensor A B =>
      (Functor.Monoidal.μIso H.F (interpTy M₁ A) (interpTy M₁ B)).symm ≪≫
        (modelHomTyIso H A ⊗ᵢ modelHomTyIso H B)
  | .box d A => (H.actIso d).app (interpTy M₁ A) ≪≫ (M₂.act d).mapIso (modelHomTyIso H A)

/-- Canonical entry comparison isomorphism `H.F.obj [[(x, d, A)]]_{M₁} ≅ [[(x, d, A)]]_{M₂}`. -/
def modelHomEntryIso {M₁ : ChipModel.{u, w₁, w₂} chip} {M₂ : ChipModel.{u, w₃, w₄} chip}
    (H : ModelHom M₁ M₂) (e : CtxEntry chip) :
    H.F.obj (interpEntry M₁ e) ≅ interpEntry M₂ e :=
  (H.actIso e.2.1).app (interpTy M₁ e.2.2) ≪≫ (M₂.act e.2.1).mapIso (modelHomTyIso H e.2.2)

/-- Canonical context comparison isomorphism `H.F.obj [[Γ]]_{M₁} ≅ [[Γ]]_{M₂}`. -/
def modelHomCtxIso {M₁ : ChipModel.{u, w₁, w₂} chip} {M₂ : ChipModel.{u, w₃, w₄} chip}
    (H : ModelHom M₁ M₂) : ∀ Γ : Ctx chip, H.F.obj (interpCtx M₁ Γ) ≅ interpCtx M₂ Γ
  | [] => (Functor.Monoidal.εIso H.F).symm
  | e :: Γ =>
      (Functor.Monoidal.μIso H.F (interpEntry M₁ e) (interpCtx M₁ Γ)).symm ≪≫
        (modelHomEntryIso H e ⊗ᵢ modelHomCtxIso H Γ)

lemma modelHomTyIso_unit_hom {M₁ : ChipModel.{u, w₁, w₂} chip} {M₂ : ChipModel.{u, w₃, w₄} chip}
    (H : ModelHom M₁ M₂) :
    (modelHomTyIso H .unit).hom = Functor.OplaxMonoidal.η H.F := by rfl

lemma modelHomTyIso_qubit_hom {M₁ : ChipModel.{u, w₁, w₂} chip} {M₂ : ChipModel.{u, w₃, w₄} chip}
    (H : ModelHom M₁ M₂) (q : chip.Q) :
    (modelHomTyIso H (.qubit q)).hom = (H.qubitIso q).hom := by rfl

lemma modelHomTyIso_tensor_hom {M₁ : ChipModel.{u, w₁, w₂} chip} {M₂ : ChipModel.{u, w₃, w₄} chip}
    (H : ModelHom M₁ M₂) (A B : Ty chip) :
    (modelHomTyIso H (.tensor A B)).hom =
      Functor.OplaxMonoidal.δ H.F (interpTy M₁ A) (interpTy M₁ B) ≫
        ((modelHomTyIso H A).hom ⊗ₘ (modelHomTyIso H B).hom) := by rfl

lemma modelHomTyIso_box_hom {M₁ : ChipModel.{u, w₁, w₂} chip} {M₂ : ChipModel.{u, w₃, w₄} chip}
    (H : ModelHom M₁ M₂) (d : ℤ) (A : Ty chip) :
    (modelHomTyIso H (.box d A)).hom =
      (H.actIso d).hom.app (interpTy M₁ A) ≫ (M₂.act d).map (modelHomTyIso H A).hom := by rfl

lemma modelHomEntryIso_hom {M₁ : ChipModel.{u, w₁, w₂} chip} {M₂ : ChipModel.{u, w₃, w₄} chip}
    (H : ModelHom M₁ M₂) (e : CtxEntry chip) :
    (modelHomEntryIso H e).hom =
      (H.actIso e.2.1).hom.app (interpTy M₁ e.2.2) ≫
        (M₂.act e.2.1).map (modelHomTyIso H e.2.2).hom := by rfl

lemma modelHomCtxIso_nil_hom {M₁ : ChipModel.{u, w₁, w₂} chip} {M₂ : ChipModel.{u, w₃, w₄} chip}
    (H : ModelHom M₁ M₂) :
    (modelHomCtxIso H []).hom = Functor.OplaxMonoidal.η H.F := by rfl

lemma modelHomCtxIso_cons_hom {M₁ : ChipModel.{u, w₁, w₂} chip} {M₂ : ChipModel.{u, w₃, w₄} chip}
    (H : ModelHom M₁ M₂) (e : CtxEntry chip) (Γ : Ctx chip) :
    (modelHomCtxIso H (e :: Γ)).hom =
      Functor.OplaxMonoidal.δ H.F (interpEntry M₁ e) (interpCtx M₁ Γ) ≫
        ((modelHomEntryIso H e).hom ⊗ₘ (modelHomCtxIso H Γ).hom) := by rfl

private lemma modelHomTyIso_eqToHom {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) {A B : Ty chip} (h : A = B) :
    H.F.map (eqToHom (congrArg (interpTy M₁) h)) ≫ (modelHomTyIso H B).hom =
      (modelHomTyIso H A).hom ≫ eqToHom (congrArg (interpTy M₂) h) := by
  subst h; simp

private lemma modelHomCtxIso_eqToHom {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) {Γ Δ : Ctx chip} (h : Γ = Δ) :
    H.F.map (eqToHom (congrArg (interpCtx M₁) h)) ≫ (modelHomCtxIso H Δ).hom =
      (modelHomCtxIso H Γ).hom ≫ eqToHom (congrArg (interpCtx M₂) h) := by
  subst h; simp

/-! ### Monoidal, braided, and action coherence lemmas for `ModelHom` -/

private lemma modelHom_actUnit_inv {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (X : M₁.Obj) :
    (H.actIso 0).hom.app X ≫ M₂.actUnit.inv.app (H.F.obj X) =
      H.F.map (M₁.actUnit.inv.app X) := by
  apply (cancel_epi (H.F.map (M₁.actUnit.hom.app X))).mp
  rw [← Category.assoc, H.actUnit_compat X, Iso.hom_inv_id_app, ← H.F.map_comp,
    Iso.hom_inv_id_app]
  dsimp only [Functor.id_obj]
  rw [H.F.map_id]

private lemma modelHom_actMul_inv {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (c d : ℤ) (X : M₁.Obj) :
    H.F.map ((M₁.actMul c d).inv.app X) ≫ (H.actIso c).hom.app ((M₁.act d).obj X) ≫
        (M₂.act c).map ((H.actIso d).hom.app X) =
      (H.actIso (c + d)).hom.app X ≫ (M₂.actMul c d).inv.app (H.F.obj X) := by
  apply (cancel_mono ((M₂.actMul c d).hom.app (H.F.obj X))).mp
  simp only [Category.assoc, Iso.inv_hom_id_app]
  rw [H.actMul_compat c d X, ← Category.assoc, ← H.F.map_comp, Iso.inv_hom_id_app,
    H.F.map_id, Category.id_comp]
  dsimp only [Functor.comp_obj]
  exact (Category.comp_id _).symm

private lemma modelHom_actMulEq_hom {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) {c d e : ℤ} (h : c + d = e)
    (X : M₁.Obj) :
    (H.actIso c).hom.app ((M₁.act d).obj X) ≫ (M₂.act c).map ((H.actIso d).hom.app X) ≫
        (M₂.actMulEq h).hom.app (H.F.obj X) =
      H.F.map ((M₁.actMulEq h).hom.app X) ≫ (H.actIso e).hom.app X := by
  subst h
  simpa only [Model.actMulEq_rfl] using H.actMul_compat c d X

private lemma modelHom_act_ε {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (d : ℤ) :
    Functor.LaxMonoidal.ε H.F ≫ H.F.map (Functor.LaxMonoidal.ε (M₁.act d)) ≫
        (H.actIso d).hom.app (𝟙_ M₁.Obj) =
      Functor.LaxMonoidal.ε (M₂.act d) ≫ (M₂.act d).map (Functor.LaxMonoidal.ε H.F) := by
  have h := NatTrans.IsMonoidal.unit (τ := (H.actIso d).hom)
  simpa only [Functor.LaxMonoidal.comp_ε, Category.assoc] using h

private lemma modelHom_act_ε_η {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (d : ℤ) :
    H.F.map (Functor.LaxMonoidal.ε (M₁.act d)) ≫ (H.actIso d).hom.app (𝟙_ M₁.Obj) ≫
        (M₂.act d).map (Functor.OplaxMonoidal.η H.F) =
      Functor.OplaxMonoidal.η H.F ≫ Functor.LaxMonoidal.ε (M₂.act d) := by
  apply (cancel_epi (Functor.LaxMonoidal.ε H.F)).mp
  rw [← Category.assoc, ← Category.assoc, Category.assoc (Functor.LaxMonoidal.ε H.F),
    modelHom_act_ε H d, Category.assoc, ← (M₂.act d).map_comp, Functor.Monoidal.ε_η,
    (M₂.act d).map_id, Category.comp_id, ← Category.assoc, Functor.Monoidal.ε_η, Category.id_comp]

private lemma modelHom_act_η {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (d : ℤ) :
    H.F.map (Functor.OplaxMonoidal.η (M₁.act d)) ≫ Functor.OplaxMonoidal.η H.F =
      (H.actIso d).hom.app (𝟙_ M₁.Obj) ≫ (M₂.act d).map (Functor.OplaxMonoidal.η H.F) ≫
        Functor.OplaxMonoidal.η (M₂.act d) := by
  have h1 : (Functor.LaxMonoidal.ε H.F ≫ H.F.map (Functor.LaxMonoidal.ε (M₁.act d))) ≫
      H.F.map (Functor.OplaxMonoidal.η (M₁.act d)) ≫ Functor.OplaxMonoidal.η H.F =
      𝟙 (𝟙_ M₂.Obj) := by
    simp only [Category.assoc]
    rw [← Category.assoc (H.F.map _), ← H.F.map_comp, Functor.Monoidal.ε_η, H.F.map_id,
      Category.id_comp, Functor.Monoidal.ε_η]
  have h2 : (Functor.LaxMonoidal.ε H.F ≫ H.F.map (Functor.LaxMonoidal.ε (M₁.act d))) ≫
      (H.actIso d).hom.app (𝟙_ M₁.Obj) ≫ (M₂.act d).map (Functor.OplaxMonoidal.η H.F) ≫
      Functor.OplaxMonoidal.η (M₂.act d) = 𝟙 (𝟙_ M₂.Obj) := by
    have hε := congrArg (· ≫ (M₂.act d).map (Functor.OplaxMonoidal.η H.F) ≫
      Functor.OplaxMonoidal.η (M₂.act d)) (modelHom_act_ε H d)
    simp only [Category.assoc] at hε ⊢
    rw [hε, ← Category.assoc ((M₂.act d).map _), ← (M₂.act d).map_comp, Functor.Monoidal.ε_η,
      (M₂.act d).map_id, Category.id_comp, Functor.Monoidal.ε_η]
  have : IsIso (Functor.LaxMonoidal.ε H.F ≫ H.F.map (Functor.LaxMonoidal.ε (M₁.act d))) :=
    inferInstance
  exact (cancel_epi (Functor.LaxMonoidal.ε H.F ≫ H.F.map (Functor.LaxMonoidal.ε (M₁.act d)))).mp
    (h1.trans h2.symm)

private lemma modelHom_act_μ {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (d : ℤ) (X Y : M₁.Obj) :
    Functor.LaxMonoidal.μ H.F ((M₁.act d).obj X) ((M₁.act d).obj Y) ≫
        H.F.map (Functor.LaxMonoidal.μ (M₁.act d) X Y) ≫ (H.actIso d).hom.app (X ⊗ Y) =
      ((H.actIso d).hom.app X ⊗ₘ (H.actIso d).hom.app Y) ≫
        Functor.LaxMonoidal.μ (M₂.act d) (H.F.obj X) (H.F.obj Y) ≫
        (M₂.act d).map (Functor.LaxMonoidal.μ H.F X Y) := by
  have h := NatTrans.IsMonoidal.tensor (τ := (H.actIso d).hom) X Y
  simpa only [Functor.LaxMonoidal.comp_μ, Category.assoc] using h

private lemma modelHom_act_μ_δ {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (d : ℤ) (X Y : M₁.Obj) :
    H.F.map (Functor.LaxMonoidal.μ (M₁.act d) X Y) ≫ (H.actIso d).hom.app (X ⊗ Y) ≫
        (M₂.act d).map (Functor.OplaxMonoidal.δ H.F X Y) =
      Functor.OplaxMonoidal.δ H.F ((M₁.act d).obj X) ((M₁.act d).obj Y) ≫
        ((H.actIso d).hom.app X ⊗ₘ (H.actIso d).hom.app Y) ≫
        Functor.LaxMonoidal.μ (M₂.act d) (H.F.obj X) (H.F.obj Y) := by
  apply (cancel_epi (Functor.LaxMonoidal.μ H.F ((M₁.act d).obj X) ((M₁.act d).obj Y))).mp
  rw [← Category.assoc, ← Category.assoc, Category.assoc (Functor.LaxMonoidal.μ H.F _ _),
    modelHom_act_μ H d X Y, Category.assoc, Category.assoc, ← (M₂.act d).map_comp,
    Functor.Monoidal.μ_δ, (M₂.act d).map_id, Category.comp_id, ← Category.assoc,
    Functor.Monoidal.μ_δ, Category.id_comp]

private lemma modelHom_act_μ_δ_assoc {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (d : ℤ) (X Y : M₁.Obj)
    {Z : M₂.Obj} (f : (M₂.act d).obj (H.F.obj X ⊗ H.F.obj Y) ⟶ Z) :
    H.F.map (Functor.LaxMonoidal.μ (M₁.act d) X Y) ≫ (H.actIso d).hom.app (X ⊗ Y) ≫
        (M₂.act d).map (Functor.OplaxMonoidal.δ H.F X Y) ≫ f =
      Functor.OplaxMonoidal.δ H.F ((M₁.act d).obj X) ((M₁.act d).obj Y) ≫
        ((H.actIso d).hom.app X ⊗ₘ (H.actIso d).hom.app Y) ≫
        Functor.LaxMonoidal.μ (M₂.act d) (H.F.obj X) (H.F.obj Y) ≫ f := by
  simpa only [Category.assoc] using congrArg (· ≫ f) (modelHom_act_μ_δ H d X Y)

private lemma modelHom_act_δ {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (d : ℤ) (X Y : M₁.Obj) :
    H.F.map (Functor.OplaxMonoidal.δ (M₁.act d) X Y) ≫
        Functor.OplaxMonoidal.δ H.F ((M₁.act d).obj X) ((M₁.act d).obj Y) ≫
        ((H.actIso d).hom.app X ⊗ₘ (H.actIso d).hom.app Y) =
      (H.actIso d).hom.app (X ⊗ Y) ≫ (M₂.act d).map (Functor.OplaxMonoidal.δ H.F X Y) ≫
        Functor.OplaxMonoidal.δ (M₂.act d) (H.F.obj X) (H.F.obj Y) := by
  have : IsIso (Functor.LaxMonoidal.μ (M₂.act d) (H.F.obj X) (H.F.obj Y) ≫
      (M₂.act d).map (Functor.LaxMonoidal.μ H.F X Y)) := inferInstance
  apply (cancel_mono (Functor.LaxMonoidal.μ (M₂.act d) (H.F.obj X) (H.F.obj Y) ≫
    (M₂.act d).map (Functor.LaxMonoidal.μ H.F X Y))).mp
  simp only [Category.assoc]
  rw [← modelHom_act_μ H d X Y]
  rw [← Category.assoc (Functor.OplaxMonoidal.δ H.F _ _), Functor.Monoidal.δ_μ, Category.id_comp,
    ← Category.assoc (H.F.map _), ← H.F.map_comp, Functor.Monoidal.δ_μ, H.F.map_id,
    Category.id_comp]
  rw [← Category.assoc (Functor.OplaxMonoidal.δ (M₂.act d) _ _), Functor.Monoidal.δ_μ,
    Category.id_comp, ← (M₂.act d).map_comp, Functor.Monoidal.δ_μ, (M₂.act d).map_id]
  dsimp only [Functor.comp_obj]
  exact (Category.comp_id _).symm

private lemma modelHom_oplax_leftUnitor {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (X : M₁.Obj) :
    H.F.map (λ_ X).hom =
      Functor.OplaxMonoidal.δ H.F (𝟙_ M₁.Obj) X ≫ (Functor.OplaxMonoidal.η H.F ▷ H.F.obj X) ≫
        (λ_ (H.F.obj X)).hom := by
  have h := congrArg (· ≫ (λ_ (H.F.obj X)).hom) (Functor.OplaxMonoidal.oplax_left_unitality H.F X)
  rw [Iso.inv_hom_id] at h
  apply (cancel_epi (H.F.map (λ_ X).inv)).mp
  rw [← H.F.map_comp, Iso.inv_hom_id, H.F.map_id]
  simpa only [Category.assoc] using h

private lemma modelHom_oplax_leftUnitor_inv {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (X : M₁.Obj) :
    H.F.map (λ_ X).inv ≫ Functor.OplaxMonoidal.δ H.F (𝟙_ M₁.Obj) X ≫
        (Functor.OplaxMonoidal.η H.F ▷ H.F.obj X) =
      (λ_ (H.F.obj X)).inv :=
  (Functor.OplaxMonoidal.oplax_left_unitality H.F X).symm

private lemma modelHom_oplax_rightUnitor {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (X : M₁.Obj) :
    H.F.map (ρ_ X).hom =
      Functor.OplaxMonoidal.δ H.F X (𝟙_ M₁.Obj) ≫ (H.F.obj X ◁ Functor.OplaxMonoidal.η H.F) ≫
        (ρ_ (H.F.obj X)).hom := by
  have h := congrArg (· ≫ (ρ_ (H.F.obj X)).hom) (Functor.OplaxMonoidal.oplax_right_unitality H.F X)
  rw [Iso.inv_hom_id] at h
  apply (cancel_epi (H.F.map (ρ_ X).inv)).mp
  rw [← H.F.map_comp, Iso.inv_hom_id, H.F.map_id]
  simpa only [Category.assoc] using h

private lemma modelHom_oplax_rightUnitor_inv {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (X : M₁.Obj) :
    H.F.map (ρ_ X).inv ≫ Functor.OplaxMonoidal.δ H.F X (𝟙_ M₁.Obj) ≫
        (H.F.obj X ◁ Functor.OplaxMonoidal.η H.F) =
      (ρ_ (H.F.obj X)).inv :=
  (Functor.OplaxMonoidal.oplax_right_unitality H.F X).symm

private lemma modelHom_oplax_rightUnitor_inv_assoc {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (X : M₁.Obj)
    {Y : M₂.Obj} (f : H.F.obj X ⊗ 𝟙_ M₂.Obj ⟶ Y) :
    H.F.map (ρ_ X).inv ≫ Functor.OplaxMonoidal.δ H.F X (𝟙_ M₁.Obj) ≫
        (H.F.obj X ◁ Functor.OplaxMonoidal.η H.F) ≫ f =
      (ρ_ (H.F.obj X)).inv ≫ f := by
  simpa only [Category.assoc] using congrArg (· ≫ f) (modelHom_oplax_rightUnitor_inv H X)

private lemma modelHom_oplax_assoc {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (X Y Z : M₁.Obj) :
    H.F.map (α_ X Y Z).hom ≫ Functor.OplaxMonoidal.δ H.F X (Y ⊗ Z) ≫
        (H.F.obj X ◁ Functor.OplaxMonoidal.δ H.F Y Z) =
      Functor.OplaxMonoidal.δ H.F (X ⊗ Y) Z ≫ (Functor.OplaxMonoidal.δ H.F X Y ▷ H.F.obj Z) ≫
        (α_ (H.F.obj X) (H.F.obj Y) (H.F.obj Z)).hom := by
  simpa only [Category.assoc] using (Functor.OplaxMonoidal.oplax_associativity H.F X Y Z).symm

private lemma modelHom_oplax_assoc_assoc {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (X Y Z : M₁.Obj)
    {W : M₂.Obj} (f : H.F.obj X ⊗ (H.F.obj Y ⊗ H.F.obj Z) ⟶ W) :
    H.F.map (α_ X Y Z).hom ≫ Functor.OplaxMonoidal.δ H.F X (Y ⊗ Z) ≫
        (H.F.obj X ◁ Functor.OplaxMonoidal.δ H.F Y Z) ≫ f =
      Functor.OplaxMonoidal.δ H.F (X ⊗ Y) Z ≫ (Functor.OplaxMonoidal.δ H.F X Y ▷ H.F.obj Z) ≫
        (α_ (H.F.obj X) (H.F.obj Y) (H.F.obj Z)).hom ≫ f := by
  simpa only [Category.assoc] using congrArg (· ≫ f) (modelHom_oplax_assoc H X Y Z)

private lemma modelHom_oplax_assoc_inv {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (X Y Z : M₁.Obj) :
    H.F.map (α_ X Y Z).inv ≫ Functor.OplaxMonoidal.δ H.F (X ⊗ Y) Z ≫
        (Functor.OplaxMonoidal.δ H.F X Y ▷ H.F.obj Z) =
      Functor.OplaxMonoidal.δ H.F X (Y ⊗ Z) ≫ (H.F.obj X ◁ Functor.OplaxMonoidal.δ H.F Y Z) ≫
        (α_ (H.F.obj X) (H.F.obj Y) (H.F.obj Z)).inv := by
  apply (cancel_epi (H.F.map (α_ X Y Z).hom)).mp
  rw [← Category.assoc, ← H.F.map_comp, Iso.hom_inv_id, H.F.map_id, Category.id_comp]
  apply (cancel_mono (α_ (H.F.obj X) (H.F.obj Y) (H.F.obj Z)).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (modelHom_oplax_assoc H X Y Z).symm

private lemma modelHom_oplax_assoc_inv_assoc {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (X Y Z : M₁.Obj)
    {W : M₂.Obj} (f : (H.F.obj X ⊗ H.F.obj Y) ⊗ H.F.obj Z ⟶ W) :
    H.F.map (α_ X Y Z).inv ≫ Functor.OplaxMonoidal.δ H.F (X ⊗ Y) Z ≫
        (Functor.OplaxMonoidal.δ H.F X Y ▷ H.F.obj Z) ≫ f =
      Functor.OplaxMonoidal.δ H.F X (Y ⊗ Z) ≫ (H.F.obj X ◁ Functor.OplaxMonoidal.δ H.F Y Z) ≫
        (α_ (H.F.obj X) (H.F.obj Y) (H.F.obj Z)).inv ≫ f := by
  simpa only [Category.assoc] using congrArg (· ≫ f) (modelHom_oplax_assoc_inv H X Y Z)

private lemma modelHom_oplax_braiding {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (X Y : M₁.Obj) :
    H.F.map (β_ X Y).hom ≫ Functor.OplaxMonoidal.δ H.F Y X =
      Functor.OplaxMonoidal.δ H.F X Y ≫ (β_ (H.F.obj X) (H.F.obj Y)).hom := by
  apply (cancel_epi (Functor.LaxMonoidal.μ H.F X Y)).mp
  rw [← Category.assoc, Functor.Braided.braided (F := H.F) X Y, Category.assoc,
    Functor.Monoidal.μ_δ, Category.comp_id, ← Category.assoc, Functor.Monoidal.μ_δ,
    Category.id_comp]

private lemma modelHom_swapHeadIso {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (X Y Z : M₁.Obj) :
    H.F.map (swapHeadIso X Y Z).hom ≫ Functor.OplaxMonoidal.δ H.F Y (X ⊗ Z) ≫
        (H.F.obj Y ◁ Functor.OplaxMonoidal.δ H.F X Z) =
      Functor.OplaxMonoidal.δ H.F X (Y ⊗ Z) ≫ (H.F.obj X ◁ Functor.OplaxMonoidal.δ H.F Y Z) ≫
        (swapHeadIso (H.F.obj X) (H.F.obj Y) (H.F.obj Z)).hom := by
  rw [swapHeadIso_hom_def, swapHeadIso_hom_def, H.F.map_comp, H.F.map_comp]
  simp only [Category.assoc]
  rw [modelHom_oplax_assoc H Y X Z]
  rw [← Category.assoc (H.F.map ((β_ X Y).hom ▷ Z)), ← tensorHom_id,
    oplax_δ_natural H.F (β_ X Y).hom (𝟙 Z)]
  simp only [Category.assoc, H.F.map_id, tensorHom_id]
  rw [← Category.assoc (_ ▷ _), ← MonoidalCategory.comp_whiskerRight, modelHom_oplax_braiding H X Y,
    MonoidalCategory.comp_whiskerRight, Category.assoc, modelHom_oplax_assoc_inv_assoc H X Y Z]

/-! ### Preservation of structural context and tuple isomorphisms by `ModelHom` -/

private lemma modelHom_interpCtxAppendIso {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) :
    ∀ (Γ Δ : Ctx chip),
      H.F.map (interpCtxAppendIso M₁ Γ Δ).hom ≫
          Functor.OplaxMonoidal.δ H.F (interpCtx M₁ Γ) (interpCtx M₁ Δ) ≫
          ((modelHomCtxIso H Γ).hom ⊗ₘ (modelHomCtxIso H Δ).hom) =
        (modelHomCtxIso H (Γ ++ Δ)).hom ≫ (interpCtxAppendIso M₂ Γ Δ).hom
  | [], Δ => by
    dsimp only [List.nil_append]
    rw [interpCtxAppendIso_nil_hom, interpCtxAppendIso_nil_hom, modelHomCtxIso_nil_hom,
      MonoidalCategory.tensorHom_def, ← Category.assoc, ← Category.assoc,
      Category.assoc (H.F.map _), modelHom_oplax_leftUnitor_inv H (interpCtx M₁ Δ)]
    exact (MonoidalCategory.leftUnitor_inv_naturality (modelHomCtxIso H Δ).hom).symm
  | e :: Γ, Δ => by
    have ih := modelHom_interpCtxAppendIso H Γ Δ
    dsimp only [List.cons_append]
    rw [interpCtxAppendIso_cons_hom, interpCtxAppendIso_cons_hom,
      modelHomCtxIso_cons_hom, modelHomCtxIso_cons_hom, H.F.map_comp]
    have hsplit : (Functor.OplaxMonoidal.δ H.F (interpEntry M₁ e) (interpCtx M₁ Γ) ≫
          ((modelHomEntryIso H e).hom ⊗ₘ (modelHomCtxIso H Γ).hom)) ⊗ₘ
          (modelHomCtxIso H Δ).hom =
        (Functor.OplaxMonoidal.δ H.F (interpEntry M₁ e) (interpCtx M₁ Γ) ▷
          H.F.obj (interpCtx M₁ Δ)) ≫
          (((modelHomEntryIso H e).hom ⊗ₘ (modelHomCtxIso H Γ).hom) ⊗ₘ
            (modelHomCtxIso H Δ).hom) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    rw [hsplit]
    simp only [Category.assoc]
    rw [modelHom_oplax_assoc_inv_assoc H (interpEntry M₁ e) (interpCtx M₁ Γ) (interpCtx M₁ Δ)]
    rw [← Category.assoc (H.F.map _), ← id_tensorHom,
      oplax_δ_natural H.F (𝟙 (interpEntry M₁ e)) (interpCtxAppendIso M₁ Γ Δ).hom, H.F.map_id,
      id_tensorHom]
    simp only [Category.assoc]
    rw [← MonoidalCategory.associator_inv_naturality (modelHomEntryIso H e).hom
        (modelHomCtxIso H Γ).hom (modelHomCtxIso H Δ).hom]
    have hmid : (H.F.obj (interpEntry M₁ e) ◁ H.F.map (interpCtxAppendIso M₁ Γ Δ).hom) ≫
        (H.F.obj (interpEntry M₁ e) ◁
          Functor.OplaxMonoidal.δ H.F (interpCtx M₁ Γ) (interpCtx M₁ Δ)) ≫
        ((modelHomEntryIso H e).hom ⊗ₘ
          ((modelHomCtxIso H Γ).hom ⊗ₘ (modelHomCtxIso H Δ).hom)) =
        ((modelHomEntryIso H e).hom ⊗ₘ (modelHomCtxIso H (Γ ++ Δ)).hom) ≫
          (interpEntry M₂ e ◁ (interpCtxAppendIso M₂ Γ Δ).hom) := by
      rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← id_tensorHom,
        tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, ih, ← id_tensorHom,
        tensorHom_comp_tensorHom, Category.comp_id]
    have hmid' := congrArg (· ≫ (α_ (interpEntry M₂ e) (interpCtx M₂ Γ) (interpCtx M₂ Δ)).inv) hmid
    simp only [Category.assoc] at hmid'
    rw [hmid']

private lemma modelHom_interpCtxAppendIso_inv {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (Γ Δ : Ctx chip) :
    H.F.map (interpCtxAppendIso M₁ Γ Δ).inv ≫ (modelHomCtxIso H (Γ ++ Δ)).hom =
      Functor.OplaxMonoidal.δ H.F (interpCtx M₁ Γ) (interpCtx M₁ Δ) ≫
        ((modelHomCtxIso H Γ).hom ⊗ₘ (modelHomCtxIso H Δ).hom) ≫
        (interpCtxAppendIso M₂ Γ Δ).inv := by
  apply (cancel_epi (H.F.map (interpCtxAppendIso M₁ Γ Δ).hom)).mp
  rw [← Category.assoc, ← H.F.map_comp, Iso.hom_inv_id, H.F.map_id, Category.id_comp]
  apply (cancel_mono (interpCtxAppendIso M₂ Γ Δ).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (modelHom_interpCtxAppendIso H Γ Δ).symm

private lemma modelHom_ctxPermIso_swap_adjacent {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (Γ₁ : Ctx chip)
    {e₁ e₂ : CtxEntry chip} (hne : e₁ ≠ e₂) (Γ₂ : Ctx chip) :
    H.F.map (ctxPermIso M₁ ((List.Perm.swap e₂ e₁ Γ₂).append_left Γ₁)).hom ≫
        (modelHomCtxIso H (Γ₁ ++ e₂ :: e₁ :: Γ₂)).hom =
      (modelHomCtxIso H (Γ₁ ++ e₁ :: e₂ :: Γ₂)).hom ≫
        (ctxPermIso M₂ ((List.Perm.swap e₂ e₁ Γ₂).append_left Γ₁)).hom := by
  rw [ctxPermIso_swap_adjacent M₁ Γ₁ hne Γ₂, ctxPermIso_swap_adjacent M₂ Γ₁ hne Γ₂,
    H.F.map_comp, H.F.map_comp]
  simp only [Category.assoc]
  rw [modelHom_interpCtxAppendIso_inv H Γ₁ (e₂ :: e₁ :: Γ₂)]
  rw [← Category.assoc (H.F.map (_ ◁ _)), ← id_tensorHom,
    oplax_δ_natural H.F (𝟙 (interpCtx M₁ Γ₁))
      (swapHeadIso (interpEntry M₁ e₁) (interpEntry M₁ e₂) (interpCtx M₁ Γ₂)).hom,
    H.F.map_id, id_tensorHom]
  have hswap : H.F.map (swapHeadIso (interpEntry M₁ e₁) (interpEntry M₁ e₂)
        (interpCtx M₁ Γ₂)).hom ≫ (modelHomCtxIso H (e₂ :: e₁ :: Γ₂)).hom =
      (modelHomCtxIso H (e₁ :: e₂ :: Γ₂)).hom ≫
        (swapHeadIso (interpEntry M₂ e₁) (interpEntry M₂ e₂) (interpCtx M₂ Γ₂)).hom := by
    rw [modelHomCtxIso_cons_hom, modelHomCtxIso_cons_hom, modelHomCtxIso_cons_hom,
      modelHomCtxIso_cons_hom]
    have hsplit : ∀ a b : CtxEntry chip,
        ((modelHomEntryIso H a).hom ⊗ₘ
            (Functor.OplaxMonoidal.δ H.F (interpEntry M₁ b) (interpCtx M₁ Γ₂) ≫
              ((modelHomEntryIso H b).hom ⊗ₘ (modelHomCtxIso H Γ₂).hom))) =
          (H.F.obj (interpEntry M₁ a) ◁
            Functor.OplaxMonoidal.δ H.F (interpEntry M₁ b) (interpCtx M₁ Γ₂)) ≫
          ((modelHomEntryIso H a).hom ⊗ₘ
            ((modelHomEntryIso H b).hom ⊗ₘ (modelHomCtxIso H Γ₂).hom)) := fun a b ↦ by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    rw [hsplit e₂ e₁, hsplit e₁ e₂]
    simp only [← Category.assoc]
    rw [Category.assoc (H.F.map _), modelHom_swapHeadIso H (interpEntry M₁ e₁)
      (interpEntry M₁ e₂) (interpCtx M₁ Γ₂)]
    simp only [Category.assoc]
    rw [swapHeadIso_natural (modelHomEntryIso H e₁).hom (modelHomEntryIso H e₂).hom
      (modelHomCtxIso H Γ₂).hom]
  have hmid : (H.F.obj (interpCtx M₁ Γ₁) ◁ H.F.map (swapHeadIso (interpEntry M₁ e₁)
        (interpEntry M₁ e₂) (interpCtx M₁ Γ₂)).hom) ≫
      ((modelHomCtxIso H Γ₁).hom ⊗ₘ (modelHomCtxIso H (e₂ :: e₁ :: Γ₂)).hom) =
      ((modelHomCtxIso H Γ₁).hom ⊗ₘ (modelHomCtxIso H (e₁ :: e₂ :: Γ₂)).hom) ≫
      (interpCtx M₂ Γ₁ ◁ (swapHeadIso (interpEntry M₂ e₁) (interpEntry M₂ e₂)
        (interpCtx M₂ Γ₂)).hom) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, hswap,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  simp only [Category.assoc]
  rw [← Category.assoc (H.F.obj _ ◁ H.F.map _), hmid]
  simp only [← Category.assoc]
  rw [Category.assoc (H.F.map _), modelHom_interpCtxAppendIso H Γ₁ (e₁ :: e₂ :: Γ₂)]

private lemma modelHom_ctxShiftIso {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (d : ℤ) :
    ∀ (Γ : Ctx chip),
      H.F.map (ctxShiftIso M₁ d Γ).hom ≫ (H.actIso d).hom.app (interpCtx M₁ Γ) ≫
          (M₂.act d).map (modelHomCtxIso H Γ).hom =
        (modelHomCtxIso H (shiftCtx d Γ)).hom ≫ (ctxShiftIso M₂ d Γ).hom
  | [] => by
    dsimp only [shiftCtx]
    rw [ctxShiftIso_nil_hom, ctxShiftIso_nil_hom, modelHomCtxIso_nil_hom]
    exact modelHom_act_ε_η H d
  | (x, c, A) :: Γ => by
    have ih := modelHom_ctxShiftIso H d Γ
    rw [ctxShiftIso_cons_hom, ctxShiftIso_cons_hom]
    have hshift : (modelHomCtxIso H (shiftCtx d ((x, c, A) :: Γ))).hom =
        Functor.OplaxMonoidal.δ H.F (interpEntry M₁ (x, d + c, A)) (interpCtx M₁ (shiftCtx d Γ)) ≫
          ((modelHomEntryIso H (x, d + c, A)).hom ⊗ₘ (modelHomCtxIso H (shiftCtx d Γ)).hom) := rfl
    rw [modelHomCtxIso_cons_hom, hshift]
    exact (show H.F.map (((M₁.actMul d c).inv.app (interpTy M₁ A) ⊗ₘ (ctxShiftIso M₁ d Γ).hom) ≫
          Functor.LaxMonoidal.μ (M₁.act d) ((M₁.act c).obj (interpTy M₁ A)) (interpCtx M₁ Γ)) ≫
        (H.actIso d).hom.app (interpCtx M₁ ((x, c, A) :: Γ)) ≫
        (M₂.act d).map (Functor.OplaxMonoidal.δ H.F (interpEntry M₁ (x, c, A)) (interpCtx M₁ Γ) ≫
          ((modelHomEntryIso H (x, c, A)).hom ⊗ₘ (modelHomCtxIso H Γ).hom)) =
      (Functor.OplaxMonoidal.δ H.F (interpEntry M₁ (x, d + c, A)) (interpCtx M₁ (shiftCtx d Γ)) ≫
          ((modelHomEntryIso H (x, d + c, A)).hom ⊗ₘ (modelHomCtxIso H (shiftCtx d Γ)).hom)) ≫
        ((M₂.actMul d c).inv.app (interpTy M₂ A) ⊗ₘ (ctxShiftIso M₂ d Γ).hom) ≫
        Functor.LaxMonoidal.μ (M₂.act d) ((M₂.act c).obj (interpTy M₂ A)) (interpCtx M₂ Γ) from by
      rw [H.F.map_comp, (M₂.act d).map_comp]
      simp only [Category.assoc]
      rw [modelHom_act_μ_δ_assoc H d (interpEntry M₁ (x, c, A)) (interpCtx M₁ Γ)]
      have hnatδ := oplax_δ_natural H.F ((M₁.actMul d c).inv.app (interpTy M₁ A))
        (ctxShiftIso M₁ d Γ).hom
      dsimp only [Functor.comp_obj] at hnatδ
      rw [← Category.assoc (H.F.map (_ ⊗ₘ _)), hnatδ]
      simp only [Category.assoc]
      rw [← Functor.LaxMonoidal.μ_natural (M₂.act d) (modelHomEntryIso H (x, c, A)).hom
        (modelHomCtxIso H Γ).hom]
      rw [← Category.assoc (H.F.map _ ⊗ₘ _), tensorHom_comp_tensorHom,
        ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom]
      have hhead : (H.F.map ((M₁.actMul d c).inv.app (interpTy M₁ A)) ≫
            (H.actIso d).hom.app ((M₁.act c).obj (interpTy M₁ A))) ≫
            (M₂.act d).map (modelHomEntryIso H (x, c, A)).hom =
          (modelHomEntryIso H (x, d + c, A)).hom ≫ (M₂.actMul d c).inv.app (interpTy M₂ A) := by
        rw [modelHomEntryIso_hom, modelHomEntryIso_hom, (M₂.act d).map_comp]
        simp only [Category.assoc]
        have hmul := congrArg (· ≫ (M₂.act d).map ((M₂.act c).map (modelHomTyIso H A).hom))
          (modelHom_actMul_inv H d c (interpTy M₁ A))
        simp only [Category.assoc] at hmul
        rw [hmul]
        have hnat := (M₂.actMul d c).inv.naturality (modelHomTyIso H A).hom
        dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
        rw [← hnat]
      have htail : (H.F.map (ctxShiftIso M₁ d Γ).hom ≫ (H.actIso d).hom.app (interpCtx M₁ Γ)) ≫
            (M₂.act d).map (modelHomCtxIso H Γ).hom =
          (modelHomCtxIso H (shiftCtx d Γ)).hom ≫ (ctxShiftIso M₂ d Γ).hom := by
        simpa only [Category.assoc] using ih
      rw [hhead, htail, ← tensorHom_comp_tensorHom, Category.assoc])

private lemma modelHom_ctxConcatIso {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) :
    ∀ {n : ℕ} (Γs : Fin n → Ctx chip),
      H.F.map (ctxConcatIso M₁ Γs).hom ≫
          (tensorObjFnIso H.F (fun i ↦ modelHomCtxIso H (Γs i))).hom =
        (modelHomCtxIso H (concatCtx Γs)).hom ≫ (ctxConcatIso M₂ Γs).hom
  | 0, Γs => by
    rw [ctxConcatIso_zero_hom, ctxConcatIso_zero_hom, tensorObjFnIso_zero_hom]
    have hnil : (modelHomCtxIso H (concatCtx Γs)).hom = Functor.OplaxMonoidal.η H.F := rfl
    rw [hnil]
    exact (show H.F.map (𝟙 (𝟙_ M₁.Obj)) ≫ Functor.OplaxMonoidal.η H.F =
        Functor.OplaxMonoidal.η H.F ≫ 𝟙 (𝟙_ M₂.Obj) from by
      rw [H.F.map_id, Category.id_comp, Category.comp_id])
  | 1, Γs => by
    have h1 : concatCtx Γs = Γs 0 := concatCtx_one Γs
    rw [ctxConcatIso_one_hom, ctxConcatIso_one_hom, tensorObjFnIso_one_hom]
    exact modelHomCtxIso_eqToHom H h1
  | _ + 2, Γs => by
    have ih := modelHom_ctxConcatIso H (fun i ↦ Γs i.succ)
    rw [ctxConcatIso_succ₂_hom, ctxConcatIso_succ₂_hom, tensorObjFnIso_succ₂_hom,
      H.F.map_comp, H.F.map_comp]
    simp only [Category.assoc]
    rw [← Category.assoc (H.F.map (_ ◁ _)), ← id_tensorHom,
      oplax_δ_natural H.F (𝟙 (interpCtx M₁ (Γs 0))) (ctxConcatIso M₁ fun i ↦ Γs i.succ).hom,
      H.F.map_id, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, ih,
      ← id_tensorHom, ← Category.comp_id (modelHomCtxIso H (Γs 0)).hom,
      ← tensorHom_comp_tensorHom]
    have happ := congrArg (· ≫ (𝟙 (interpCtx M₂ (Γs 0)) ⊗ₘ (ctxConcatIso M₂ fun i ↦ Γs i.succ).hom))
      (modelHom_interpCtxAppendIso H (Γs 0) (concatCtx fun i ↦ Γs i.succ))
    simp only [Category.assoc] at happ
    rw [happ, ← Category.assoc (H.F.map (eqToHom _)), modelHomCtxIso_eqToHom H (concatCtx_succ Γs),
      Category.assoc]

private lemma modelHom_tensorObjFnIso_act_inv {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (d : ℤ) :
    ∀ {n : ℕ} {Xs : Fin n → M₁.Obj} {Ys : Fin n → M₂.Obj}
      (φ : ∀ i, H.F.obj (Xs i) ≅ Ys i),
      H.F.map (tensorObjFnIso (M₁.act d) (fun i ↦ Iso.refl ((M₁.act d).obj (Xs i)))).inv ≫
          (H.actIso d).hom.app (tensorObjFn Xs) ≫
          (M₂.act d).map (tensorObjFnIso H.F φ).hom =
        (tensorObjFnIso H.F (fun i ↦ (H.actIso d).app (Xs i) ≪≫ (M₂.act d).mapIso (φ i))).hom ≫
          (tensorObjFnIso (M₂.act d) (fun i ↦ Iso.refl ((M₂.act d).obj (Ys i)))).inv
  | 0, _, _, _ => by
    rw [tensorObjFnIso_zero_inv, tensorObjFnIso_zero_inv, tensorObjFnIso_zero_hom,
      tensorObjFnIso_zero_hom]
    exact modelHom_act_ε_η H d
  | 1, Xs, Ys, φ => by
    rw [tensorObjFnIso_one_inv, tensorObjFnIso_one_inv, tensorObjFnIso_one_hom,
      tensorObjFnIso_one_hom]
    simp only [Iso.refl_inv, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
      H.F.map_id, Category.id_comp, Category.comp_id]
  | _ + 2, Xs, Ys, φ => by
    have ih := modelHom_tensorObjFnIso_act_inv H d (fun i ↦ φ i.succ)
    rw [tensorObjFnIso_succ₂_inv, tensorObjFnIso_succ₂_inv, tensorObjFnIso_succ₂_hom,
      tensorObjFnIso_succ₂_hom, H.F.map_comp, (M₂.act d).map_comp]
    simp only [Iso.refl_inv, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
    rw [modelHom_act_μ_δ_assoc H d (Xs 0) (tensorObjFn fun i ↦ Xs i.succ)]
    rw [← Category.assoc (H.F.map (_ ⊗ₘ _)),
      oplax_δ_natural H.F (𝟙 ((M₁.act d).obj (Xs 0)))
        (tensorObjFnIso (M₁.act d) (fun i ↦ Iso.refl ((M₁.act d).obj (Xs i.succ)))).inv,
      H.F.map_id]
    simp only [Category.assoc]
    rw [← Functor.LaxMonoidal.μ_natural (M₂.act d) (φ 0).hom
      (tensorObjFnIso H.F fun i ↦ φ i.succ).hom]
    rw [← Category.assoc (𝟙 _ ⊗ₘ _), tensorHom_comp_tensorHom,
      ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom]
    simp only [Category.id_comp, Category.assoc]
    rw [ih, ← Category.comp_id ((H.actIso d).hom.app (Xs 0) ≫ (M₂.act d).map (φ 0).hom),
      ← tensorHom_comp_tensorHom, Category.assoc, Category.comp_id]

private lemma modelHom_tensorObjFnIso_act_inv_assoc {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (d : ℤ)
    {n : ℕ} {Xs : Fin n → M₁.Obj} {Ys : Fin n → M₂.Obj}
    (φ : ∀ i, H.F.obj (Xs i) ≅ Ys i) {Z : M₂.Obj} (f : (M₂.act d).obj (tensorObjFn Ys) ⟶ Z) :
    H.F.map (tensorObjFnIso (M₁.act d) (fun i ↦ Iso.refl ((M₁.act d).obj (Xs i)))).inv ≫
        (H.actIso d).hom.app (tensorObjFn Xs) ≫
        (M₂.act d).map (tensorObjFnIso H.F φ).hom ≫ f =
      (tensorObjFnIso H.F (fun i ↦ (H.actIso d).app (Xs i) ≪≫ (M₂.act d).mapIso (φ i))).hom ≫
        (tensorObjFnIso (M₂.act d) (fun i ↦ Iso.refl ((M₂.act d).obj (Ys i)))).inv ≫ f := by
  simpa only [Category.assoc] using congrArg (· ≫ f) (modelHom_tensorObjFnIso_act_inv H d φ)

private lemma modelHomTyIso_tensorObjFn {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) :
    ∀ {n : ℕ} (As : Fin n → Ty chip),
      H.F.map (eqToHom (interpTy_tensorObjFn M₁ As)) ≫
          (tensorObjFnIso H.F (fun i ↦ modelHomTyIso H (As i))).hom =
        (modelHomTyIso H (tensorObjFn As)).hom ≫ eqToHom (interpTy_tensorObjFn M₂ As)
  | 0, As => by
    change H.F.map (𝟙 (𝟙_ M₁.Obj)) ≫ (tensorObjFnIso H.F (fun i ↦ modelHomTyIso H (As i))).hom =
      (modelHomTyIso H .unit).hom ≫ 𝟙 (𝟙_ M₂.Obj)
    rw [tensorObjFnIso_zero_hom, modelHomTyIso_unit_hom, H.F.map_id, Category.id_comp,
      Category.comp_id]
  | 1, As => by
    rw [tensorObjFnIso_one_hom, eqToHom_refl, eqToHom_refl, H.F.map_id, Category.id_comp,
      Category.comp_id]
  | _ + 2, As => by
    have ih := modelHomTyIso_tensorObjFn H (fun i ↦ As i.succ)
    have h1 : eqToHom (interpTy_tensorObjFn M₁ As) =
        𝟙 (interpTy M₁ (As 0)) ⊗ₘ eqToHom (interpTy_tensorObjFn M₁ fun i ↦ As i.succ) := by
      rw [id_tensorHom, whiskerLeft_eqToHom]
    have h2 : eqToHom (interpTy_tensorObjFn M₂ As) =
        𝟙 (interpTy M₂ (As 0)) ⊗ₘ eqToHom (interpTy_tensorObjFn M₂ fun i ↦ As i.succ) := by
      rw [id_tensorHom, whiskerLeft_eqToHom]
    change H.F.map (eqToHom (interpTy_tensorObjFn M₁ As)) ≫
        (tensorObjFnIso H.F (fun i ↦ modelHomTyIso H (As i))).hom =
      (modelHomTyIso H (.tensor (As 0) (tensorObjFn fun i ↦ As i.succ))).hom ≫
        eqToHom (interpTy_tensorObjFn M₂ As)
    rw [tensorObjFnIso_succ₂_hom, modelHomTyIso_tensor_hom, h1, h2, ← Category.assoc,
      oplax_δ_natural, H.F.map_id, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, ih,
      Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]

private lemma modelHom_gateOutTy {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) (g : chip.G) :
    H.F.map (eqToHom (interpTy_gateOutTy M₁ g).symm) ≫ (modelHomTyIso H (gateOutTy g)).hom =
      (tensorObjFnIso H.F (fun i ↦ H.qubitIso (chip.qubits g i))).hom ≫
        eqToHom (interpTy_gateOutTy M₂ g).symm := by
  let As : Fin (chip.arity g) → Ty chip := fun i ↦ .qubit (chip.qubits g i)
  have hgate : tensorObjFn As = gateOutTy g := tensorObjFn_eq_gateOutTy g
  have h1 : H.F.map (eqToHom (interpTy_tensorObjFn M₁ As)) ≫
      (tensorObjFnIso H.F (fun i ↦ H.qubitIso (chip.qubits g i))).hom =
      (modelHomTyIso H (tensorObjFn As)).hom ≫ eqToHom (interpTy_tensorObjFn M₂ As) :=
    modelHomTyIso_tensorObjFn H As
  have h2 := modelHomTyIso_eqToHom H hgate
  apply (cancel_epi (H.F.map (eqToHom (interpTy_tensorObjFn M₁ As)))).mp
  apply (cancel_mono (eqToHom (interpTy_gateOutTy M₂ g))).mp
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [← Category.assoc (H.F.map _), ← H.F.map_comp, eqToHom_trans, ← Category.assoc,
    h2, Category.assoc, eqToHom_trans, h1]

/-! ### Preservation of denotational semantics by `ModelHom` -/

/-- Any strong homomorphism `H : ModelHom M₁ M₂` preserves the denotational semantics of every
typing derivation `D : Deriv chip Γ t A` (`main.tex:566`). -/
theorem modelHom_preserves_interpDeriv {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂) :
    ∀ {Γ : Ctx chip} {t : Term chip} {A : Ty chip} (D : Deriv chip Γ t A),
      H.F.map (interpDeriv M₁ D) ≫ (modelHomTyIso H A).hom =
        (modelHomCtxIso H Γ).hom ≫ interpDeriv M₂ D
  | _, _, _, @Deriv.exchange _ Γ₁ Γ₂ x y d e A B _ _ D => by
    have hxy : x ≠ y := by
      have hv := D.ctxValid
      rw [ctxValid_iff_nodup, ctxVars_append, List.nodup_append] at hv
      have hnd := hv.2.1
      simp only [ctxVars_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      exact hnd.1.1
    have hne : (y, e, B) ≠ (x, d, A) := fun h ↦ hxy (by cases h; rfl)
    rw [interpDeriv_exchange, interpDeriv_exchange, H.F.map_comp, Category.assoc,
      modelHom_preserves_interpDeriv H D, ← Category.assoc,
      modelHom_ctxPermIso_swap_adjacent H Γ₁ hne Γ₂, Category.assoc]
  | _, _, _, .var x A => by
    rw [interpDeriv_var, interpDeriv_var, H.F.map_comp, Category.assoc,
      ← modelHom_actUnit_inv H (interpTy M₁ A), modelHomCtxIso_cons_hom, modelHomCtxIso_nil_hom,
      modelHom_oplax_rightUnitor H ((M₁.act 0).obj (interpTy M₁ A))]
    simp only [Category.assoc]
    have hnat := M₂.actUnit.inv.naturality (modelHomTyIso H A).hom
    dsimp only [Functor.id_obj, Functor.id_map] at hnat
    rw [← hnat]
    have hpush : (ρ_ (H.F.obj ((M₁.act 0).obj (interpTy M₁ A)))).hom ≫
        (H.actIso 0).hom.app (interpTy M₁ A) ≫ (M₂.act 0).map (modelHomTyIso H A).hom ≫
        M₂.actUnit.inv.app (interpTy M₂ A) =
        (((H.actIso 0).hom.app (interpTy M₁ A) ≫ (M₂.act 0).map (modelHomTyIso H A).hom) ▷
          𝟙_ M₂.Obj) ≫ (ρ_ ((M₂.act 0).obj (interpTy M₂ A))).hom ≫
          M₂.actUnit.inv.app (interpTy M₂ A) := by
      have hru := MonoidalCategory.rightUnitor_naturality
        ((H.actIso 0).hom.app (interpTy M₁ A) ≫ (M₂.act 0).map (modelHomTyIso H A).hom)
      simpa only [Category.assoc, Functor.comp_obj] using
        congrArg (· ≫ M₂.actUnit.inv.app (interpTy M₂ A)) hru.symm
    rw [hpush, ← Category.assoc (_ ◁ _), ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
    rfl
  | _, _, _, .unit => by
    rw [interpDeriv_unit, interpDeriv_unit, modelHomTyIso_unit_hom, modelHomCtxIso_nil_hom,
      H.F.map_id, Category.id_comp, Category.comp_id]
  | _, _, _, @Deriv.letUnit _ Γ Δ _ _ _ d Ds Dt _ => by
    have ihs := modelHom_preserves_interpDeriv H Ds
    have iht := modelHom_preserves_interpDeriv H Dt
    rw [interpDeriv_letUnit, interpDeriv_letUnit, H.F.map_comp, H.F.map_comp, H.F.map_comp]
    simp only [Category.assoc]
    rw [iht, ← Category.assoc (H.F.map (λ_ _).hom),
      modelHom_oplax_leftUnitor H (interpCtx M₁ Δ)]
    simp only [Category.assoc]
    rw [← Category.assoc (λ_ _).hom,
      ← MonoidalCategory.leftUnitor_naturality (modelHomCtxIso H Δ).hom]
    simp only [Category.assoc]
    rw [← Category.assoc (Functor.OplaxMonoidal.η H.F ▷ _),
      ← tensorHom_id (Functor.OplaxMonoidal.η H.F), ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    rw [← Category.assoc (H.F.map (_ ▷ _)),
      ← tensorHom_id, oplax_δ_natural H.F _ (𝟙 (interpCtx M₁ Δ)), H.F.map_id]
    simp only [Category.assoc]
    rw [← Category.assoc (H.F.map _ ⊗ₘ _), tensorHom_comp_tensorHom, Category.id_comp]
    have hleft : H.F.map ((ctxShiftIso M₁ d Γ).hom ≫ (M₁.act d).map (interpDeriv M₁ Ds) ≫
          Functor.OplaxMonoidal.η (M₁.act d)) ≫ Functor.OplaxMonoidal.η H.F =
        (modelHomCtxIso H (shiftCtx d Γ)).hom ≫
          ((ctxShiftIso M₂ d Γ).hom ≫ (M₂.act d).map (interpDeriv M₂ Ds) ≫
            Functor.OplaxMonoidal.η (M₂.act d)) := by
      rw [H.F.map_comp, H.F.map_comp]
      simp only [Category.assoc]
      rw [modelHom_act_η H d]
      have hnat := (H.actIso d).hom.naturality (interpDeriv M₁ Ds)
      dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
      rw [← Category.assoc (H.F.map ((M₁.act d).map _)), hnat, Category.assoc,
        ← Category.assoc ((M₂.act d).map _), ← (M₂.act d).map_comp]
      rw [show H.F.map (interpDeriv M₁ Ds) ≫ Functor.OplaxMonoidal.η H.F =
          (modelHomCtxIso H Γ).hom ≫ interpDeriv M₂ Ds from ihs]
      rw [(M₂.act d).map_comp]
      simp only [← Category.assoc]
      rw [Category.assoc (H.F.map (ctxShiftIso M₁ d Γ).hom), modelHom_ctxShiftIso H d Γ]
    rw [hleft, ← Category.comp_id (modelHomCtxIso H Δ).hom, ← tensorHom_comp_tensorHom,
      tensorHom_id]
    simp only [← Category.assoc]
    rw [Category.assoc (H.F.map (interpCtxAppendIso M₁ _ _).hom),
      modelHom_interpCtxAppendIso H (shiftCtx d Γ) Δ]
  | _, _, _, .gate g Γs ts Ds hv => by
    let d : ℤ := -(chip.duration g : ℤ)
    rw [interpDeriv_gate, interpDeriv_gate, H.F.map_comp, H.F.map_comp, H.F.map_comp, H.F.map_comp]
    simp only [Category.assoc]
    rw [modelHom_gateOutTy H g, ← Category.assoc (H.F.map (M₁.interpGate g)), H.gate_compat g]
    simp only [Category.assoc]
    let φq : ∀ i : Fin (chip.arity g),
        H.F.obj (M₁.interpQubit (chip.qubits g i)) ≅ M₂.interpQubit (chip.qubits g i) :=
      fun i ↦ H.qubitIso (chip.qubits g i)
    let ψ : ∀ i : Fin (chip.arity g),
        H.F.obj ((M₁.act d).obj (M₁.interpQubit (chip.qubits g i))) ≅
          (M₂.act d).obj (M₂.interpQubit (chip.qubits g i)) :=
      fun i ↦ (H.actIso d).app (M₁.interpQubit (chip.qubits g i)) ≪≫ (M₂.act d).mapIso (φq i)
    rw [modelHom_tensorObjFnIso_act_inv_assoc H d φq]
    have hslot : ∀ i : Fin (chip.arity g),
        H.F.map ((ctxShiftIso M₁ d (Γs i)).hom ≫ (M₁.act d).map (interpDeriv M₁ (Ds i))) ≫
            (ψ i).hom =
          (modelHomCtxIso H (shiftCtx d (Γs i))).hom ≫
            ((ctxShiftIso M₂ d (Γs i)).hom ≫ (M₂.act d).map (interpDeriv M₂ (Ds i))) := by
      intro i
      have ih := modelHom_preserves_interpDeriv H (Ds i)
      dsimp only [ψ, φq, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
      rw [H.F.map_comp, Category.assoc]
      have hnat := (H.actIso d).hom.naturality (interpDeriv M₁ (Ds i))
      dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
      rw [← Category.assoc (H.F.map ((M₁.act d).map _)), hnat, Category.assoc,
        ← (M₂.act d).map_comp]
      rw [show H.F.map (interpDeriv M₁ (Ds i)) ≫ (H.qubitIso (chip.qubits g i)).hom =
          (modelHomCtxIso H (Γs i)).hom ≫ interpDeriv M₂ (Ds i) from ih]
      rw [(M₂.act d).map_comp, ← Category.assoc, ← Category.assoc,
        Category.assoc (H.F.map (ctxShiftIso M₁ d (Γs i)).hom), modelHom_ctxShiftIso H d (Γs i),
        Category.assoc]
    rw [← Category.assoc (H.F.map (tensorHomFn _)),
      tensorObjFnIso_natural H.F _ _ (fun i ↦ modelHomCtxIso H (shiftCtx d (Γs i))) ψ hslot]
    simp only [← Category.assoc]
    rw [modelHom_ctxConcatIso H (fun i ↦ shiftCtx d (Γs i))]
  | _, _, _, @Deriv.pair _ Γ Δ _ _ _ _ Ds Dt _ => by
    have ihs := modelHom_preserves_interpDeriv H Ds
    have iht := modelHom_preserves_interpDeriv H Dt
    rw [interpDeriv_pair, interpDeriv_pair, modelHomTyIso_tensor_hom, H.F.map_comp]
    simp only [Category.assoc]
    rw [← Category.assoc (H.F.map (_ ⊗ₘ _)), oplax_δ_natural, Category.assoc,
      tensorHom_comp_tensorHom, ihs, iht, ← tensorHom_comp_tensorHom, ← Category.assoc,
      ← Category.assoc, Category.assoc (H.F.map _), modelHom_interpCtxAppendIso H Γ Δ,
      Category.assoc]
  | _, _, _, @Deriv.letPair _ Γ Δ _ _ A B _ d x y _ _ _ _ _ Ds Dt _ => by
    have ihs := modelHom_preserves_interpDeriv H Ds
    have iht := modelHom_preserves_interpDeriv H Dt
    rw [interpDeriv_letPair, interpDeriv_letPair, H.F.map_comp, H.F.map_comp, H.F.map_comp]
    simp only [Category.assoc]
    rw [iht]
    have hmCons : (modelHomCtxIso H ((x, d, A) :: (y, d, B) :: Δ)).hom =
        Functor.OplaxMonoidal.δ H.F (interpEntry M₁ (x, d, A))
            (interpEntry M₁ (y, d, B) ⊗ interpCtx M₁ Δ) ≫
          (H.F.obj (interpEntry M₁ (x, d, A)) ◁
            Functor.OplaxMonoidal.δ H.F (interpEntry M₁ (y, d, B)) (interpCtx M₁ Δ)) ≫
          ((modelHomEntryIso H (x, d, A)).hom ⊗ₘ
            ((modelHomEntryIso H (y, d, B)).hom ⊗ₘ (modelHomCtxIso H Δ).hom)) := by
      rw [modelHomCtxIso_cons_hom, modelHomCtxIso_cons_hom, ← id_tensorHom,
        tensorHom_comp_tensorHom, Category.id_comp]
    rw [hmCons]
    simp only [Category.assoc]
    rw [modelHom_oplax_assoc_assoc H (interpEntry M₁ (x, d, A))
      (interpEntry M₁ (y, d, B)) (interpCtx M₁ Δ)]
    rw [← Category.assoc (α_ _ _ _).hom,
      ← MonoidalCategory.associator_naturality (modelHomEntryIso H (x, d, A)).hom
        (modelHomEntryIso H (y, d, B)).hom (modelHomCtxIso H Δ).hom]
    simp only [Category.assoc]
    rw [← Category.assoc (Functor.OplaxMonoidal.δ H.F _ _ ▷ _),
      ← tensorHom_id (Functor.OplaxMonoidal.δ H.F (interpEntry M₁ (x, d, A))
        (interpEntry M₁ (y, d, B))),
      tensorHom_comp_tensorHom, Category.id_comp]
    rw [← Category.assoc (H.F.map (_ ▷ _)),
      ← tensorHom_id, oplax_δ_natural H.F _ (𝟙 (interpCtx M₁ Δ)), H.F.map_id]
    simp only [Category.assoc]
    rw [← Category.assoc (H.F.map _ ⊗ₘ _), tensorHom_comp_tensorHom, Category.id_comp]
    have hleft : H.F.map ((ctxShiftIso M₁ d Γ).hom ≫ (M₁.act d).map (interpDeriv M₁ Ds) ≫
          Functor.OplaxMonoidal.δ (M₁.act d) (interpTy M₁ A) (interpTy M₁ B)) ≫
          Functor.OplaxMonoidal.δ H.F ((M₁.act d).obj (interpTy M₁ A))
            ((M₁.act d).obj (interpTy M₁ B)) ≫
          ((modelHomEntryIso H (x, d, A)).hom ⊗ₘ (modelHomEntryIso H (y, d, B)).hom) =
        (modelHomCtxIso H (shiftCtx d Γ)).hom ≫
          ((ctxShiftIso M₂ d Γ).hom ≫ (M₂.act d).map (interpDeriv M₂ Ds) ≫
            Functor.OplaxMonoidal.δ (M₂.act d) (interpTy M₂ A) (interpTy M₂ B)) := by
      rw [H.F.map_comp, H.F.map_comp]
      have hme : ((modelHomEntryIso H (x, d, A)).hom ⊗ₘ (modelHomEntryIso H (y, d, B)).hom) =
          ((H.actIso d).hom.app (interpTy M₁ A) ⊗ₘ (H.actIso d).hom.app (interpTy M₁ B)) ≫
          ((M₂.act d).map (modelHomTyIso H A).hom ⊗ₘ (M₂.act d).map (modelHomTyIso H B).hom) := by
        rw [modelHomEntryIso_hom, modelHomEntryIso_hom, ← tensorHom_comp_tensorHom]
      rw [hme]
      simp only [Category.assoc]
      have hδ := congrArg (· ≫ ((M₂.act d).map (modelHomTyIso H A).hom ⊗ₘ
          (M₂.act d).map (modelHomTyIso H B).hom))
        (modelHom_act_δ H d (interpTy M₁ A) (interpTy M₁ B))
      simp only [Category.assoc] at hδ
      rw [hδ]
      rw [← oplax_δ_natural (M₂.act d) (modelHomTyIso H A).hom (modelHomTyIso H B).hom,
        ← Category.assoc ((M₂.act d).map _), ← (M₂.act d).map_comp]
      have hnat := (H.actIso d).hom.naturality (interpDeriv M₁ Ds)
      dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
      rw [← Category.assoc (H.F.map ((M₁.act d).map _)),
        hnat, Category.assoc, ← Category.assoc ((M₂.act d).map _), ← (M₂.act d).map_comp]
      rw [show H.F.map (interpDeriv M₁ Ds) ≫
            (Functor.OplaxMonoidal.δ H.F (interpTy M₁ A) (interpTy M₁ B) ≫
              ((modelHomTyIso H A).hom ⊗ₘ (modelHomTyIso H B).hom)) =
          (modelHomCtxIso H Γ).hom ≫ interpDeriv M₂ Ds from ihs]
      rw [(M₂.act d).map_comp]
      simp only [← Category.assoc]
      rw [Category.assoc (H.F.map (ctxShiftIso M₁ d Γ).hom), modelHom_ctxShiftIso H d Γ]
    rw [hleft, ← Category.comp_id (modelHomCtxIso H Δ).hom, ← tensorHom_comp_tensorHom,
      tensorHom_id]
    simp only [← Category.assoc]
    rw [Category.assoc (H.F.map (interpCtxAppendIso M₁ _ _).hom),
      modelHom_interpCtxAppendIso H (shiftCtx d Γ) Δ]
  | _, _, _, @Deriv.box _ Γ _ _ d Dt => by
    have iht := modelHom_preserves_interpDeriv H Dt
    rw [interpDeriv_box, interpDeriv_box, modelHomTyIso_box_hom, H.F.map_comp, Category.assoc]
    have hnat := (H.actIso d).hom.naturality (interpDeriv M₁ Dt)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
    rw [← Category.assoc (H.F.map ((M₁.act d).map _)), hnat, Category.assoc,
      ← (M₂.act d).map_comp, iht, (M₂.act d).map_comp, ← Category.assoc, ← Category.assoc,
      Category.assoc (H.F.map (ctxShiftIso M₁ d Γ).hom), modelHom_ctxShiftIso H d Γ,
      Category.assoc]
  | _, _, _, @Deriv.letBox _ Γ Δ _ _ A _ d e x _ _ Ds Dt _ => by
    have ihs := modelHom_preserves_interpDeriv H Ds
    have iht := modelHom_preserves_interpDeriv H Dt
    rw [interpDeriv_letBox, interpDeriv_letBox, H.F.map_comp, H.F.map_comp]
    simp only [Category.assoc]
    rw [iht, modelHomCtxIso_cons_hom, ← Category.assoc (H.F.map (_ ▷ _)),
      ← Category.assoc (H.F.map (_ ▷ _)), ← tensorHom_id,
      oplax_δ_natural H.F _ (𝟙 (interpCtx M₁ Δ)), H.F.map_id]
    simp only [Category.assoc]
    rw [← Category.assoc (H.F.map _ ⊗ₘ _), tensorHom_comp_tensorHom, Category.id_comp]
    have hleft : H.F.map ((ctxShiftIso M₁ (e - d) Γ).hom ≫
          (M₁.act (e - d)).map (interpDeriv M₁ Ds) ≫
          (M₁.actMulEq (sub_add_cancel e d)).hom.app (interpTy M₁ A)) ≫
          (modelHomEntryIso H (x, e, A)).hom =
        (modelHomCtxIso H (shiftCtx (e - d) Γ)).hom ≫
          ((ctxShiftIso M₂ (e - d) Γ).hom ≫ (M₂.act (e - d)).map (interpDeriv M₂ Ds) ≫
            (M₂.actMulEq (sub_add_cancel e d)).hom.app (interpTy M₂ A)) := by
      rw [H.F.map_comp, H.F.map_comp, modelHomEntryIso_hom]
      simp only [Category.assoc]
      rw [← Category.assoc (H.F.map ((M₁.actMulEq _).hom.app _)),
        ← modelHom_actMulEq_hom H (sub_add_cancel e d) (interpTy M₁ A)]
      simp only [Category.assoc]
      have hmulNat := (M₂.actMulEq (sub_add_cancel e d)).hom.naturality (modelHomTyIso H A).hom
      dsimp only [Functor.comp_obj, Functor.comp_map] at hmulNat
      rw [← hmulNat, ← Category.assoc ((M₂.act (e - d)).map _), ← (M₂.act (e - d)).map_comp]
      have hnat := (H.actIso (e - d)).hom.naturality (interpDeriv M₁ Ds)
      dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
      rw [← Category.assoc (H.F.map ((M₁.act (e - d)).map _)),
        hnat, Category.assoc, ← Category.assoc ((M₂.act (e - d)).map _),
        ← (M₂.act (e - d)).map_comp]
      rw [show H.F.map (interpDeriv M₁ Ds) ≫
            ((H.actIso d).hom.app (interpTy M₁ A) ≫ (M₂.act d).map (modelHomTyIso H A).hom) =
          (modelHomCtxIso H Γ).hom ≫ interpDeriv M₂ Ds from ihs]
      rw [(M₂.act (e - d)).map_comp]
      simp only [← Category.assoc]
      rw [Category.assoc (H.F.map (ctxShiftIso M₁ (e - d) Γ).hom),
        modelHom_ctxShiftIso H (e - d) Γ]
    rw [hleft, ← Category.comp_id (modelHomCtxIso H Δ).hom, ← tensorHom_comp_tensorHom,
      tensorHom_id]
    simp only [← Category.assoc]
    rw [Category.assoc (H.F.map (interpCtxAppendIso M₁ _ _).hom),
      modelHom_interpCtxAppendIso H (shiftCtx (e - d) Γ) Δ]

/-- Any strong homomorphism `H : ModelHom M₁ M₂` preserves the denotational semantics `interp` of
every typing judgement `Γ ⊢ t : A` (`main.tex:566`). -/
theorem modelHom_preserves_interp {M₁ : ChipModel.{u, w₁, w₂} chip}
    {M₂ : ChipModel.{u, w₃, w₄} chip} (H : ModelHom M₁ M₂)
    {Γ : Ctx chip} {t : Term chip} {A : Ty chip} (ht : HasType chip Γ t A) :
    H.F.map (interp M₁ ht) ≫ (modelHomTyIso H A).hom =
      (modelHomCtxIso H Γ).hom ≫ interp M₂ ht := by
  obtain ⟨D⟩ := ht
  rw [interp_eq_of_deriv M₁ D ⟨D⟩, interp_eq_of_deriv M₂ D ⟨D⟩]
  exact modelHom_preserves_interpDeriv H D

/-! ### Theorem 13: Uniqueness up to natural isomorphism for strong homomorphisms -/

private def toSyntaxObj (A : Ty chip) : (syntaxModel chip).Obj := A

private def ofSyntaxObj (A : (syntaxModel chip).Obj) : Ty chip := A

private lemma interpTy_syntaxModel_obj (A : Ty chip) :
    interpTy (syntaxModel chip) A = toSyntaxObj A :=
  interpTy_syntaxModel A

private lemma toSyntaxObj_unit :
    toSyntaxObj (.unit : Ty chip) = 𝟙_ (syntaxModel chip).Obj := rfl

private lemma toSyntaxObj_qubit (q : chip.Q) :
    toSyntaxObj (.qubit q : Ty chip) = (syntaxModel chip).interpQubit q := rfl

private lemma toSyntaxObj_tensor (A B : Ty chip) :
    toSyntaxObj (.tensor A B) = toSyntaxObj A ⊗ toSyntaxObj B := rfl

private lemma toSyntaxObj_box (d : ℤ) (A : Ty chip) :
    toSyntaxObj (.box d A) = ((syntaxModel chip).act d).obj (toSyntaxObj A) := rfl

private def modelHomObjIsoTy {M : ChipModel.{u, w₁, w₂} chip}
    (H : ModelHom (syntaxModel chip) M) (A : Ty chip) :
    H.F.obj (toSyntaxObj A) ≅ interpTy M A :=
  eqToIso (congrArg H.F.obj (interpTy_syntaxModel_obj A).symm) ≪≫ modelHomTyIso H A

/-- Canonical object isomorphism `H.F.obj A ≅ (interpFunctor M).obj A` for any strong homomorphism
`H : ModelHom (syntaxModel chip) M` (`main.tex:566`). -/
noncomputable def modelHomObjIso {M : ChipModel.{u, w₁, w₂} chip}
    (H : ModelHom (syntaxModel chip) M) (A : (syntaxModel chip).Obj) :
    H.F.obj A ≅ (interpFunctor M).obj A :=
  modelHomObjIsoTy H (ofSyntaxObj A)

private lemma modelHomObjIsoTy_unit_hom {M : ChipModel.{u, w₁, w₂} chip}
    (H : ModelHom (syntaxModel chip) M) :
    (modelHomObjIsoTy H .unit).hom =
      eqToHom (congrArg H.F.obj toSyntaxObj_unit) ≫ Functor.OplaxMonoidal.η H.F := by
  have h : (modelHomObjIsoTy H .unit).hom =
      eqToHom (congrArg H.F.obj toSyntaxObj_unit) ≫ Functor.OplaxMonoidal.η H.F := rfl
  exact h

private lemma modelHomObjIsoTy_qubit_hom {M : ChipModel.{u, w₁, w₂} chip}
    (H : ModelHom (syntaxModel chip) M) (q : chip.Q) :
    (modelHomObjIsoTy H (.qubit q)).hom =
      eqToHom (congrArg H.F.obj (toSyntaxObj_qubit q)) ≫ (H.qubitIso q).hom := by
  have h : (modelHomObjIsoTy H (.qubit q)).hom =
      eqToHom (congrArg H.F.obj (toSyntaxObj_qubit q)) ≫ (H.qubitIso q).hom := rfl
  exact h

private lemma modelHomObjIsoTy_tensor_hom {M : ChipModel.{u, w₁, w₂} chip}
    (H : ModelHom (syntaxModel chip) M) (A B : Ty chip) :
    (modelHomObjIsoTy H (.tensor A B)).hom =
      eqToHom (congrArg H.F.obj (toSyntaxObj_tensor A B)) ≫
        Functor.OplaxMonoidal.δ H.F (toSyntaxObj A) (toSyntaxObj B) ≫
        ((modelHomObjIsoTy H A).hom ⊗ₘ (modelHomObjIsoTy H B).hom) := by
  have hdef : ∀ X : Ty chip,
      (modelHomObjIsoTy H X).hom =
        eqToHom (congrArg H.F.obj (interpTy_syntaxModel_obj X).symm) ≫
          (modelHomTyIso H X).hom := fun _ ↦ rfl
  rw [hdef (.tensor A B), hdef A, hdef B, modelHomTyIso_tensor_hom]
  have hEq : eqToHom (congrArg H.F.obj (interpTy_syntaxModel_obj (.tensor A B)).symm) =
      eqToHom (congrArg H.F.obj (toSyntaxObj_tensor A B)) ≫
        H.F.map (eqToHom (interpTy_syntaxModel_obj A).symm ⊗ₘ
          eqToHom (interpTy_syntaxModel_obj B).symm) := by
    rw [eqToHom_tensorHom_eqToHom, eqToHom_map, eqToHom_trans]
  rw [hEq, Category.assoc, ← Category.assoc (H.F.map _), oplax_δ_natural, Category.assoc,
    tensorHom_comp_tensorHom, eqToHom_map, eqToHom_map]

private lemma modelHomObjIsoTy_box_hom {M : ChipModel.{u, w₁, w₂} chip}
    (H : ModelHom (syntaxModel chip) M) (d : ℤ) (A : Ty chip) :
    (modelHomObjIsoTy H (.box d A)).hom =
      eqToHom (congrArg H.F.obj (toSyntaxObj_box d A)) ≫
        (H.actIso d).hom.app (toSyntaxObj A) ≫ (M.act d).map (modelHomObjIsoTy H A).hom := by
  have hdef : ∀ X : Ty chip,
      (modelHomObjIsoTy H X).hom =
        eqToHom (congrArg H.F.obj (interpTy_syntaxModel_obj X).symm) ≫
          (modelHomTyIso H X).hom := fun _ ↦ rfl
  rw [hdef (.box d A), hdef A, modelHomTyIso_box_hom, (M.act d).map_comp]
  have hEq : eqToHom (congrArg H.F.obj (interpTy_syntaxModel_obj (.box d A)).symm) =
      eqToHom (congrArg H.F.obj (toSyntaxObj_box d A)) ≫
        H.F.map (((syntaxModel chip).act d).map (eqToHom (interpTy_syntaxModel_obj A).symm)) := by
    rw [eqToHom_map, eqToHom_map, eqToHom_trans]
  rw [hEq, Category.assoc, ← Category.assoc (H.F.map _)]
  have hnat := (H.actIso d).hom.naturality (eqToHom (interpTy_syntaxModel_obj A).symm)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  rw [hnat, Category.assoc, eqToHom_map]

private lemma modelHomObjIsoTy_natural {M : ChipModel.{u, w₁, w₂} chip}
    (H : ModelHom (syntaxModel chip) M) {A B : Ty chip} {t : Term chip}
    (ht : HasType chip [(0, 0, A)] t B) :
    H.F.map (SyntaxHom.mk t ht : toSyntaxObj A ⟶ toSyntaxObj B) ≫
        (modelHomObjIsoTy H B).hom =
      (modelHomObjIsoTy H A).hom ≫ interpSingle M ht := by
  have hself : (eqToHom (interpTy_syntaxModel_obj A).symm :
        toSyntaxObj A ⟶ interpTy (syntaxModel chip) A) ≫
      (syntaxModel chip).actUnit.hom.app (interpTy (syntaxModel chip) A) ≫
      (ρ_ (((syntaxModel chip).act 0).obj (interpTy (syntaxModel chip) A))).inv ≫
      interp (syntaxModel chip) ht ≫
      (eqToHom (interpTy_syntaxModel_obj B) :
        interpTy (syntaxModel chip) B ⟶ toSyntaxObj B) =
      (SyntaxHom.mk t ht : toSyntaxObj A ⟶ toSyntaxObj B) := by
    have h0 := syntax_interprets_itself ht
    have hpair : SyntaxHom.mkPair 0 t ht = SyntaxHom.mk t ht := SyntaxHom.mkPair_zero t ht
    rw [hpair] at h0
    exact h0
  rw [← hself]
  simp only [H.F.map_comp, Category.assoc]
  have hdef : ∀ X : Ty chip,
      (modelHomObjIsoTy H X).hom =
        eqToHom (congrArg H.F.obj (interpTy_syntaxModel_obj X).symm) ≫
          (modelHomTyIso H X).hom := fun _ ↦ rfl
  rw [hdef B, hdef A, eqToHom_map, eqToHom_map,
    ← Category.assoc (eqToHom (congrArg H.F.obj (interpTy_syntaxModel_obj B))),
    eqToHom_trans, eqToHom_refl, Category.id_comp, modelHom_preserves_interp H ht]
  rw [modelHomCtxIso_cons_hom, modelHomCtxIso_nil_hom]
  have hsplit : (modelHomEntryIso H (0, 0, A)).hom ⊗ₘ Functor.OplaxMonoidal.η H.F =
      (H.F.obj (((syntaxModel chip).act 0).obj (interpTy (syntaxModel chip) A)) ◁
        Functor.OplaxMonoidal.η H.F) ≫
      ((modelHomEntryIso H (0, 0, A)).hom ▷ 𝟙_ M.Obj) := by
    rw [MonoidalCategory.tensorHom_def']
  rw [hsplit]
  simp only [Category.assoc]
  rw [modelHom_oplax_rightUnitor_inv_assoc H (((syntaxModel chip).act 0).obj
      (interpTy (syntaxModel chip) A))]
  rw [← Category.assoc (ρ_ _).inv, ← MonoidalCategory.rightUnitor_inv_naturality,
    modelHomEntryIso_hom]
  simp only [Category.assoc]
  rw [← Category.assoc (H.F.map ((syntaxModel chip).actUnit.hom.app _)),
    H.actUnit_compat (interpTy (syntaxModel chip) A)]
  have hnat := M.actUnit.hom.naturality (modelHomTyIso H A).hom
  dsimp only [Functor.id_obj, Functor.id_map] at hnat
  rw [← Category.assoc (M.actUnit.hom.app _), ← hnat]
  simp only [Category.assoc, interpSingle_eq]

private lemma modelHomObjIso_natural {M : ChipModel.{u, w₁, w₂} chip}
    (H : ModelHom (syntaxModel chip) M) {A B : (syntaxModel chip).Obj} (f : A ⟶ B) :
    H.F.map f ≫ (modelHomObjIso H B).hom =
      (modelHomObjIso H A).hom ≫ (interpFunctor M).map f := by
  refine Quotient.inductionOn (s := syntaxSetoid chip (ofSyntaxObj A) (ofSyntaxObj B)) f
    fun ⟨t, ht⟩ ↦ ?_
  have h := modelHomObjIsoTy_natural H ht
  exact h

/-- **Theorem 13 (uniqueness up to natural isomorphism, `main.tex:562`)**: for every strong
homomorphism `H : ModelHom (syntaxModel chip) M`, the object isomorphisms `modelHomObjIso H`
assemble into a natural isomorphism `H.F ≅ interpFunctor M`. -/
noncomputable def modelHomNatIso {M : ChipModel.{u, w₁, w₂} chip}
    (H : ModelHom (syntaxModel chip) M) : H.F ≅ interpFunctor M :=
  NatIso.ofComponents (modelHomObjIso H) (fun f ↦ modelHomObjIso_natural H f)

/-- `modelHomNatIso H` preserves the tensor unit (unit coherence of a monoidal natural
isomorphism). -/
theorem modelHomNatIso_unit {M : ChipModel.{u, w₁, w₂} chip}
    (H : ModelHom (syntaxModel chip) M) :
    Functor.LaxMonoidal.ε H.F ≫ (modelHomNatIso H).hom.app (𝟙_ (syntaxModel chip).Obj) =
      𝟙 (𝟙_ M.Obj) := by
  have h1 : Functor.LaxMonoidal.ε H.F ≫ eqToHom (congrArg H.F.obj toSyntaxObj_unit).symm ≫
      (modelHomObjIsoTy H .unit).hom = 𝟙 (𝟙_ M.Obj) := by
    rw [modelHomObjIsoTy_unit_hom, ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl,
      Category.id_comp, Functor.Monoidal.ε_η]
  have h2 : eqToHom (congrArg H.F.obj toSyntaxObj_unit).symm ≫ (modelHomObjIsoTy H .unit).hom =
      (modelHomObjIsoTy H .unit).hom :=
    Category.id_comp (modelHomObjIsoTy H .unit).hom
  rw [h2] at h1
  exact h1

/-- `modelHomNatIso H` preserves tensor products (tensor coherence of a monoidal natural
isomorphism). -/
theorem modelHomNatIso_tensor {M : ChipModel.{u, w₁, w₂} chip}
    (H : ModelHom (syntaxModel chip) M) (A B : (syntaxModel chip).Obj) :
    Functor.LaxMonoidal.μ H.F A B ≫ (modelHomNatIso H).hom.app (A ⊗ B) =
      ((modelHomNatIso H).hom.app A ⊗ₘ (modelHomNatIso H).hom.app B) := by
  have h1 : Functor.LaxMonoidal.μ H.F (toSyntaxObj (ofSyntaxObj A)) (toSyntaxObj (ofSyntaxObj B)) ≫
      eqToHom (congrArg H.F.obj (toSyntaxObj_tensor (ofSyntaxObj A) (ofSyntaxObj B))).symm ≫
      (modelHomObjIsoTy H (.tensor (ofSyntaxObj A) (ofSyntaxObj B))).hom =
      ((modelHomObjIsoTy H (ofSyntaxObj A)).hom ⊗ₘ (modelHomObjIsoTy H (ofSyntaxObj B)).hom) := by
    rw [modelHomObjIsoTy_tensor_hom, ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl,
      Category.id_comp, ← Category.assoc, Functor.Monoidal.μ_δ, Category.id_comp]
  have h2 : eqToHom (congrArg H.F.obj (toSyntaxObj_tensor (ofSyntaxObj A) (ofSyntaxObj B))).symm ≫
      (modelHomObjIsoTy H (.tensor (ofSyntaxObj A) (ofSyntaxObj B))).hom =
      (modelHomObjIsoTy H (.tensor (ofSyntaxObj A) (ofSyntaxObj B))).hom :=
    Category.id_comp (modelHomObjIsoTy H (.tensor (ofSyntaxObj A) (ofSyntaxObj B))).hom
  rw [h2] at h1
  exact h1

/-- `modelHomNatIso H` commutes with the `ℤ`-action isomorphisms `H.actIso`. -/
theorem modelHomNatIso_act {M : ChipModel.{u, w₁, w₂} chip}
    (H : ModelHom (syntaxModel chip) M) (d : ℤ) (A : (syntaxModel chip).Obj) :
    (modelHomNatIso H).hom.app (((syntaxModel chip).act d).obj A) =
      (H.actIso d).hom.app A ≫ (M.act d).map ((modelHomNatIso H).hom.app A) := by
  have h1 : eqToHom (congrArg H.F.obj (toSyntaxObj_box d (ofSyntaxObj A))).symm ≫
      (modelHomObjIsoTy H (.box d (ofSyntaxObj A))).hom =
      (H.actIso d).hom.app (toSyntaxObj (ofSyntaxObj A)) ≫
        (M.act d).map (modelHomObjIsoTy H (ofSyntaxObj A)).hom := by
    rw [modelHomObjIsoTy_box_hom, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have h2 : eqToHom (congrArg H.F.obj (toSyntaxObj_box d (ofSyntaxObj A))).symm ≫
      (modelHomObjIsoTy H (.box d (ofSyntaxObj A))).hom =
      (modelHomObjIsoTy H (.box d (ofSyntaxObj A))).hom :=
    Category.id_comp (modelHomObjIsoTy H (.box d (ofSyntaxObj A))).hom
  rw [h2] at h1
  exact h1

/-- `modelHomNatIso H` coincides with `H.qubitIso` on every qubit object. -/
theorem modelHomNatIso_qubit {M : ChipModel.{u, w₁, w₂} chip}
    (H : ModelHom (syntaxModel chip) M) (q : chip.Q) :
    (modelHomNatIso H).hom.app ((syntaxModel chip).interpQubit q) = (H.qubitIso q).hom := by
  have h1 : eqToHom (congrArg H.F.obj (toSyntaxObj_qubit q)).symm ≫
      (modelHomObjIsoTy H (.qubit q)).hom = (H.qubitIso q).hom := by
    rw [modelHomObjIsoTy_qubit_hom, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have h2 : eqToHom (congrArg H.F.obj (toSyntaxObj_qubit q)).symm ≫
      (modelHomObjIsoTy H (.qubit q)).hom = (modelHomObjIsoTy H (.qubit q)).hom :=
    Category.id_comp (modelHomObjIsoTy H (.qubit q)).hom
  rw [h2] at h1
  exact h1

/-- Uniqueness of the comparison natural isomorphism: any natural isomorphism
`α : H.F ≅ interpFunctor M` respecting the unit, tensor, `ℤ`-action, and qubits equals
`modelHomNatIso H`. -/
theorem modelHomNatIso_unique {M : ChipModel.{u, w₁, w₂} chip}
    (H : ModelHom (syntaxModel chip) M) (α : H.F ≅ interpFunctor M)
    (hunit : Functor.LaxMonoidal.ε H.F ≫ α.hom.app (𝟙_ (syntaxModel chip).Obj) = 𝟙 (𝟙_ M.Obj))
    (htensor : ∀ A B : (syntaxModel chip).Obj,
      Functor.LaxMonoidal.μ H.F A B ≫ α.hom.app (A ⊗ B) = (α.hom.app A ⊗ₘ α.hom.app B))
    (hact : ∀ (d : ℤ) (A : (syntaxModel chip).Obj),
      α.hom.app (((syntaxModel chip).act d).obj A) =
        (H.actIso d).hom.app A ≫ (M.act d).map (α.hom.app A))
    (hqubit : ∀ q : chip.Q, α.hom.app ((syntaxModel chip).interpQubit q) = (H.qubitIso q).hom) :
    α = modelHomNatIso H := by
  have hall : ∀ A : Ty chip,
      α.hom.app (toSyntaxObj A) = (modelHomNatIso H).hom.app (toSyntaxObj A) := by
    intro A
    induction A with
    | unit =>
      rw [toSyntaxObj_unit]
      apply (cancel_epi (Functor.LaxMonoidal.ε H.F)).mp
      rw [hunit, modelHomNatIso_unit]
    | qubit q =>
      rw [toSyntaxObj_qubit, hqubit q, modelHomNatIso_qubit]
    | tensor A B ihA ihB =>
      rw [toSyntaxObj_tensor]
      apply (cancel_epi (Functor.LaxMonoidal.μ H.F (toSyntaxObj A) (toSyntaxObj B))).mp
      rw [htensor (toSyntaxObj A) (toSyntaxObj B), modelHomNatIso_tensor, ihA, ihB]
    | box d A ihA =>
      rw [toSyntaxObj_box, hact d (toSyntaxObj A), modelHomNatIso_act, ihA]
  ext A
  exact hall (ofSyntaxObj A)

/-! ### Theorem 13: Strict uniqueness and categorical initiality of `syntaxModel chip` -/

private def strictToModelHom {M : ChipModel.{u, w₁, w₂} chip}
    (K : StrictModelHom (syntaxModel chip) M) : ModelHom (syntaxModel chip) M :=
  let _ : K.F.LaxMonoidal :=
    { ε := eqToHom K.map_unit.symm
      μ := fun X Y ↦ eqToHom (K.map_tensor X Y).symm
      μ_natural_left := fun f X' ↦ by
        rw [← tensorHom_id, ← tensorHom_id, K.map_tensorHom]; simp
      μ_natural_right := fun X' f ↦ by
        rw [← id_tensorHom, ← id_tensorHom, K.map_tensorHom]; simp
      associativity := fun X Y Z ↦ by
        rw [K.map_associator, eqToHom_whiskerRight, whiskerLeft_eqToHom]
        simp only [eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      left_unitality := fun X ↦ by
        rw [K.map_leftUnitor, eqToHom_whiskerRight]; simp
      right_unitality := fun X ↦ by
        rw [K.map_rightUnitor, whiskerLeft_eqToHom]; simp }
  let _ : K.F.OplaxMonoidal :=
    { η := eqToHom K.map_unit
      δ := fun X Y ↦ eqToHom (K.map_tensor X Y)
      δ_natural_left := fun f X' ↦ by
        rw [← tensorHom_id, ← tensorHom_id, K.map_tensorHom]; simp
      δ_natural_right := fun X' f ↦ by
        rw [← id_tensorHom, ← id_tensorHom, K.map_tensorHom]; simp
      oplax_associativity := fun X Y Z ↦ by
        rw [K.map_associator, eqToHom_whiskerRight, whiskerLeft_eqToHom]
        simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
          Category.comp_id]
      oplax_left_unitality := fun X ↦ by
        have hinv : K.F.map (λ_ X).inv =
            (λ_ (K.F.obj X)).inv ≫ eqToHom (by rw [K.map_tensor, K.map_unit]) := by
          apply (cancel_mono (K.F.map (λ_ X).hom)).mp
          rw [← K.F.map_comp, Iso.inv_hom_id, K.F.map_id, K.map_leftUnitor, Category.assoc,
            ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp,
            Iso.inv_hom_id]
        rw [hinv, eqToHom_whiskerRight]; simp [Category.assoc]
      oplax_right_unitality := fun X ↦ by
        have hinv : K.F.map (ρ_ X).inv =
            (ρ_ (K.F.obj X)).inv ≫ eqToHom (by rw [K.map_tensor, K.map_unit]) := by
          apply (cancel_mono (K.F.map (ρ_ X).hom)).mp
          rw [← K.F.map_comp, Iso.inv_hom_id, K.F.map_id, K.map_rightUnitor, Category.assoc,
            ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp,
            Iso.inv_hom_id]
        rw [hinv, whiskerLeft_eqToHom]; simp [Category.assoc] }
  let _ : K.F.Monoidal :=
    { ε_η := by change eqToHom K.map_unit.symm ≫ eqToHom K.map_unit = 𝟙 _; simp
      η_ε := by change eqToHom K.map_unit ≫ eqToHom K.map_unit.symm = 𝟙 _; simp
      μ_δ := fun X Y ↦ by
        change eqToHom (K.map_tensor X Y).symm ≫ eqToHom (K.map_tensor X Y) = 𝟙 _; simp
      δ_μ := fun X Y ↦ by
        change eqToHom (K.map_tensor X Y) ≫ eqToHom (K.map_tensor X Y).symm = 𝟙 _; simp }
  let _ : K.F.Braided :=
    { braided := fun X Y ↦ by
        change eqToHom (K.map_tensor X Y).symm ≫ K.F.map (β_ X Y).hom =
          (β_ (K.F.obj X) (K.F.obj Y)).hom ≫ eqToHom (K.map_tensor Y X).symm
        rw [K.map_braiding, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] }
  let actIso (d : ℤ) : (syntaxModel chip).act d ⋙ K.F ≅ K.F ⋙ M.act d :=
    NatIso.ofComponents (fun X ↦ eqToIso (K.map_act_obj d X)) fun f ↦ by
      dsimp; rw [K.map_act_map]; simp
  have _ : ∀ d : ℤ, NatTrans.IsMonoidal (actIso d).hom := fun d ↦
    { unit := by
        simp only [Functor.LaxMonoidal.comp_ε, actIso, NatIso.ofComponents_hom_app, eqToIso.hom]
        change (eqToHom K.map_unit.symm ≫
            K.F.map (Functor.LaxMonoidal.ε ((syntaxModel chip).act d))) ≫
            eqToHom (K.map_act_obj d (𝟙_ (syntaxModel chip).Obj)) =
          Functor.LaxMonoidal.ε (M.act d) ≫ (M.act d).map (eqToHom K.map_unit.symm)
        rw [K.map_act_ε]; simp [Category.assoc]
      tensor := fun X Y ↦ by
        simp only [Functor.LaxMonoidal.comp_μ, actIso, NatIso.ofComponents_hom_app, eqToIso.hom]
        change (eqToHom (K.map_tensor _ _).symm ≫
            K.F.map (Functor.LaxMonoidal.μ ((syntaxModel chip).act d) X Y)) ≫
            eqToHom (K.map_act_obj d (X ⊗ Y)) =
          (eqToHom (K.map_act_obj d X) ⊗ₘ eqToHom (K.map_act_obj d Y)) ≫
            (Functor.LaxMonoidal.μ (M.act d) (K.F.obj X) (K.F.obj Y) ≫
              (M.act d).map (eqToHom (K.map_tensor X Y).symm))
        rw [K.map_act_μ]; simp [Category.assoc] }
  have htensorIso : ∀ (n : ℕ) (Xs : Fin n → (syntaxModel chip).Obj) (Ys : Fin n → M.Obj)
      (hXY : ∀ i, K.F.obj (Xs i) = Ys i),
      (tensorObjFnIso K.F (fun i ↦ eqToIso (hXY i))).hom =
        eqToHom (by
          rw [tensorObjFn_obj_eq K.F K.map_unit K.map_tensor]
          congr 1; funext i; exact hXY i) := by
    intro n
    induction n with
    | zero =>
      intro _ _ _
      rw [tensorObjFnIso_zero_hom]; rfl
    | succ m ih =>
      cases m with
      | zero =>
        intro _ _ _
        rw [tensorObjFnIso_one_hom]; rfl
      | succ k =>
        intro Xs Ys hXY
        rw [tensorObjFnIso_succ₂_hom,
          ih (fun i ↦ Xs i.succ) (fun i ↦ Ys i.succ) (fun i ↦ hXY i.succ)]
        change eqToHom (K.map_tensor _ _) ≫ (eqToHom (hXY 0) ⊗ₘ eqToHom _) = eqToHom _
        rw [eqToHom_tensorHom_eqToHom, eqToHom_trans]
  { F := K.F
    actIso := actIso
    actUnit_compat := fun A ↦ by
      simp only [actIso, NatIso.ofComponents_hom_app, eqToIso.hom, K.map_actUnit, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
    actMul_compat := fun c d A ↦ by
      simp only [actIso, NatIso.ofComponents_hom_app, eqToIso.hom, K.map_actMul, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
    qubitIso := fun q ↦ eqToIso (K.map_qubit q)
    gate_compat := fun g ↦ by
      simp only [actIso, NatIso.ofComponents_hom_app, eqToIso.hom]
      rw [htensorIso _ _ _ (fun i ↦ K.map_qubit (chip.qubits g i)), K.map_gate]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_map]
      rw [← Category.assoc (eqToHom _), eqToHom_trans] }

private lemma strictModelHom_obj_eq_ty {M : ChipModel.{u, w₁, w₂} chip}
    (K : StrictModelHom (syntaxModel chip) M) :
    ∀ A : Ty chip, K.F.obj (toSyntaxObj A) = interpTy M A
  | .unit => by
      rw [toSyntaxObj_unit]
      exact K.map_unit
  | .qubit q => by
      rw [toSyntaxObj_qubit]
      exact K.map_qubit q
  | .tensor A B => by
      rw [toSyntaxObj_tensor, K.map_tensor, strictModelHom_obj_eq_ty K A,
        strictModelHom_obj_eq_ty K B]
  | .box d A => by
      rw [toSyntaxObj_box, K.map_act_obj, strictModelHom_obj_eq_ty K A]

private lemma strictModelHom_obj_eq {M : ChipModel.{u, w₁, w₂} chip}
    (K : StrictModelHom (syntaxModel chip) M) (A : (syntaxModel chip).Obj) :
    K.F.obj A = (interpFunctor M).obj A :=
  strictModelHom_obj_eq_ty K (ofSyntaxObj A)

private lemma modelHomObjIsoTy_strictToModelHom {M : ChipModel.{u, w₁, w₂} chip}
    (K : StrictModelHom (syntaxModel chip) M) :
    ∀ A : Ty chip,
      (modelHomObjIsoTy (strictToModelHom K) A).hom = eqToHom (strictModelHom_obj_eq_ty K A)
  | .unit => by
    rw [modelHomObjIsoTy_unit_hom]
    change eqToHom (congrArg K.F.obj toSyntaxObj_unit) ≫ eqToHom K.map_unit = eqToHom _
    rw [eqToHom_trans]
  | .qubit q => by
    rw [modelHomObjIsoTy_qubit_hom]
    change eqToHom (congrArg K.F.obj (toSyntaxObj_qubit q)) ≫ eqToHom (K.map_qubit q) = eqToHom _
    rw [eqToHom_trans]
  | .tensor A B => by
    rw [modelHomObjIsoTy_tensor_hom, modelHomObjIsoTy_strictToModelHom K A,
      modelHomObjIsoTy_strictToModelHom K B]
    change eqToHom (congrArg K.F.obj (toSyntaxObj_tensor A B)) ≫
        eqToHom (K.map_tensor _ _) ≫ (eqToHom _ ⊗ₘ eqToHom _) = eqToHom _
    rw [eqToHom_tensorHom_eqToHom, eqToHom_trans, eqToHom_trans]
  | .box d A => by
    rw [modelHomObjIsoTy_box_hom, modelHomObjIsoTy_strictToModelHom K A]
    change eqToHom (congrArg K.F.obj (toSyntaxObj_box d A)) ≫
        eqToHom (K.map_act_obj d _) ≫ (M.act d).map (eqToHom _) = eqToHom _
    rw [eqToHom_map, eqToHom_trans, eqToHom_trans]

/-- **Theorem 13 (strict uniqueness, `main.tex:559-560`)**: `interpStrictHom M` is the unique
strict homomorphism from `syntaxModel chip` to any chip model `M`. -/
theorem interpStrictHom_unique {M : ChipModel.{u, w₁, w₂} chip}
    (K : StrictModelHom (syntaxModel chip) M) : K = interpStrictHom M := by
  apply StrictModelHom.ext
  rw [interpStrictHom_F]
  refine CategoryTheory.Functor.ext (strictModelHom_obj_eq K) fun A B f ↦ ?_
  have hnat : K.F.map f ≫ (modelHomObjIso (strictToModelHom K) B).hom =
      (modelHomObjIso (strictToModelHom K) A).hom ≫ (interpFunctor M).map f :=
    modelHomObjIso_natural (strictToModelHom K) f
  have hA : (modelHomObjIso (strictToModelHom K) A).hom = eqToHom (strictModelHom_obj_eq K A) :=
    modelHomObjIsoTy_strictToModelHom K (ofSyntaxObj A)
  have hB : (modelHomObjIso (strictToModelHom K) B).hom = eqToHom (strictModelHom_obj_eq K B) :=
    modelHomObjIsoTy_strictToModelHom K (ofSyntaxObj B)
  have hnat' : K.F.map f ≫ eqToHom (strictModelHom_obj_eq K B) =
      eqToHom (strictModelHom_obj_eq K A) ≫ (interpFunctor M).map f := by
    rw [← hA, ← hB]
    exact hnat
  have h := congrArg (· ≫ eqToHom (strictModelHom_obj_eq K B).symm) hnat'
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h

/-- **Theorem 13 (initiality, `main.tex:559-560`)**: `syntaxModel chip` is an initial object in
the category `ChipModel chip` of quantum-chip models and strict homomorphisms. -/
noncomputable def syntax_isInitial (chip : QuantumChip.{u}) :
    Limits.IsInitial (syntaxModel chip) :=
  Limits.IsInitial.ofUniqueHom (fun M ↦ interpStrictHom M) (fun _ K ↦ interpStrictHom_unique K)

end Papers.arxiv_2510_03130
