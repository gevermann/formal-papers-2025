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

public import Papers.arxiv_2510_03130.Model

/-!
# Symmetric Monoidal Context Permutation Isomorphisms

This module builds the canonical structural isomorphisms on interpreted PSTT contexts
`interpCtx M Γ` in any `ChipModel chip`:

- `swapHeadIso`: symmetric head-swap isomorphism `X ⊗ (Y ⊗ Z) ≅ Y ⊗ (X ⊗ Z)` and its
  Yang–Baxter, reassociation, and braided-functor compatibility laws.
- `extractIso`: canonical extraction `interpCtx M Γ ≅ interpEntry M e ⊗ interpCtx M (Γ.erase e)`
  and its commutation law `extractIso_comm`.
- `ctxPermIso`: canonical context permutation isomorphism `interpCtx M Γ ≅ interpCtx M Δ`
  for `Γ.Perm Δ`, functorial on duplicate-free contexts (`ctxPermIso_refl`, `ctxPermIso_trans`,
  `ctxPermIso_symm`) and compatible with `cons`, adjacent swaps, `interpCtxAppendIso`,
  `ctxShiftIso`, and `renameCtx`.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u w₁ w₂

variable {chip : QuantumChip.{u}}

/-! ### Head-swap isomorphism in a symmetric monoidal category -/

/-- Canonical head-swap isomorphism `X ⊗ (Y ⊗ Z) ≅ Y ⊗ (X ⊗ Z)` in a symmetric monoidal
category. -/
def swapHeadIso {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    (X Y Z : C) : X ⊗ (Y ⊗ Z) ≅ Y ⊗ (X ⊗ Z) :=
  (α_ X Y Z).symm ≪≫ ((β_ X Y) ⊗ᵢ Iso.refl Z) ≪≫ α_ Y X Z

lemma swapHeadIso_hom_def {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    (X Y Z : C) :
    (swapHeadIso X Y Z).hom = (α_ X Y Z).inv ≫ ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom := by
  simp only [swapHeadIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id]

lemma swapHeadIso_self {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    (X Y Z : C) :
    (swapHeadIso X Y Z).hom ≫ (swapHeadIso Y X Z).hom = 𝟙 (X ⊗ (Y ⊗ Z)) := by
  rw [swapHeadIso_hom_def, swapHeadIso_hom_def]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc ((β_ X Y).hom ▷ Z), ← MonoidalCategory.comp_whiskerRight,
    SymmetricCategory.symmetry, MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

lemma swapHeadIso_inv_eq {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    (X Y Z : C) :
    (swapHeadIso X Y Z).inv = (swapHeadIso Y X Z).hom := by
  apply (cancel_epi (swapHeadIso X Y Z).hom).mp
  rw [Iso.hom_inv_id, swapHeadIso_self]

lemma swapHeadIso_natural {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ (swapHeadIso X' Y' Z').hom =
      (swapHeadIso X Y Z).hom ≫ (g ⊗ₘ (f ⊗ₘ h)) := by
  rw [swapHeadIso_hom_def, swapHeadIso_hom_def]
  calc (f ⊗ₘ (g ⊗ₘ h)) ≫ (α_ X' Y' Z').inv ≫ ((β_ X' Y').hom ▷ Z') ≫ (α_ Y' X' Z').hom
      = (α_ X Y Z).inv ≫ (((f ⊗ₘ g) ⊗ₘ h) ≫ ((β_ X' Y').hom ⊗ₘ 𝟙 Z')) ≫ (α_ Y' X' Z').hom := by
        rw [← Category.assoc, ← Category.assoc, MonoidalCategory.associator_inv_naturality,
          tensorHom_id]
        simp only [Category.assoc]
    _ = (α_ X Y Z).inv ≫ ((((β_ X Y).hom ≫ (g ⊗ₘ f)) ⊗ₘ (𝟙 Z ≫ h)) ≫ (α_ Y' X' Z').hom) := by
        rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
          BraidedCategory.braiding_naturality]
    _ = ((α_ X Y Z).inv ≫ ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom) ≫ (g ⊗ₘ (f ⊗ₘ h)) := by
        rw [← tensorHom_comp_tensorHom, Category.assoc, MonoidalCategory.associator_naturality,
          tensorHom_id]
        simp only [Category.assoc]

lemma swapHeadIso_whisker {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    (X Y : C) {Z Z' : C} (h : Z ⟶ Z') :
    (X ◁ (Y ◁ h)) ≫ (swapHeadIso X Y Z').hom = (swapHeadIso X Y Z).hom ≫ (Y ◁ (X ◁ h)) := by
  simpa only [id_tensorHom] using swapHeadIso_natural (𝟙 X) (𝟙 Y) h

/-- Reassociation isomorphism `(X ⊗ (Y ⊗ Z)) ⊗ W ≅ X ⊗ (Y ⊗ (Z ⊗ W))`. -/
private def reassocIso {C : Type*} [Category C] [MonoidalCategory C] (X Y Z W : C) :
    (X ⊗ (Y ⊗ Z)) ⊗ W ≅ X ⊗ (Y ⊗ (Z ⊗ W)) :=
  α_ X (Y ⊗ Z) W ≪≫ (Iso.refl X ⊗ᵢ α_ Y Z W)

private lemma reassocIso_hom_def {C : Type*} [Category C] [MonoidalCategory C] (X Y Z W : C) :
    (reassocIso X Y Z W).hom = (α_ X (Y ⊗ Z) W).hom ≫ (X ◁ (α_ Y Z W).hom) := by
  simp only [reassocIso, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom]

private lemma reassocIso_inv_def {C : Type*} [Category C] [MonoidalCategory C] (X Y Z W : C) :
    (reassocIso X Y Z W).inv = (X ◁ (α_ Y Z W).inv) ≫ (α_ X (Y ⊗ Z) W).inv := by
  simp only [reassocIso, Iso.trans_inv, tensorIso_inv, Iso.refl_inv, id_tensorHom]

private lemma swapHeadIso_reassoc {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] (X Y Z W : C) :
    ((swapHeadIso X Y Z).hom ▷ W) ≫ (reassocIso Y X Z W).hom =
      (reassocIso X Y Z W).hom ≫ (swapHeadIso X Y (Z ⊗ W)).hom := by
  rw [swapHeadIso_hom_def, swapHeadIso_hom_def, reassocIso_hom_def, reassocIso_hom_def]
  have hp1 := MonoidalCategory.pentagon Y X Z W
  have hp2 : (α_ X Y Z).inv ▷ W ≫ (α_ (X ⊗ Y) Z W).hom =
      (α_ X (Y ⊗ Z) W).hom ≫ (X ◁ (α_ Y Z W).hom) ≫ (α_ X Y (Z ⊗ W)).inv := by
    have h := MonoidalCategory.pentagon X Y Z W
    have h' := congrArg (fun f ↦ (α_ X Y Z).inv ▷ W ≫ f ≫ (α_ X Y (Z ⊗ W)).inv) h
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
    rw [← Category.assoc ((α_ X Y Z).inv ▷ W), ← MonoidalCategory.comp_whiskerRight,
      Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp] at h'
    exact h'.symm
  calc ((α_ X Y Z).inv ≫ ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom) ▷ W ≫
        (α_ Y (X ⊗ Z) W).hom ≫ (Y ◁ (α_ X Z W).hom)
      = ((α_ X Y Z).inv ▷ W) ≫ (((β_ X Y).hom ▷ Z) ▷ W) ≫
          (((α_ Y X Z).hom ▷ W) ≫ (α_ Y (X ⊗ Z) W).hom ≫ (Y ◁ (α_ X Z W).hom)) := by
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = ((α_ X Y Z).inv ▷ W) ≫ ((((β_ X Y).hom ▷ Z) ▷ W) ≫ (α_ (Y ⊗ X) Z W).hom) ≫
          (α_ Y X (Z ⊗ W)).hom := by
        rw [hp1]; simp only [Category.assoc]
    _ = (((α_ X Y Z).inv ▷ W) ≫ (α_ (X ⊗ Y) Z W).hom) ≫
          ((β_ X Y).hom ▷ (Z ⊗ W)) ≫ (α_ Y X (Z ⊗ W)).hom := by
        rw [MonoidalCategory.associator_naturality_left]; simp only [Category.assoc]
    _ = ((α_ X (Y ⊗ Z) W).hom ≫ (X ◁ (α_ Y Z W).hom)) ≫
          (α_ X Y (Z ⊗ W)).inv ≫ ((β_ X Y).hom ▷ (Z ⊗ W)) ≫ (α_ Y X (Z ⊗ W)).hom := by
        rw [hp2]; simp only [Category.assoc]

lemma swapHeadIso_reassoc_inv {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    (X Y Z W : C) :
    (swapHeadIso X Y (Z ⊗ W)).hom ≫ (Y ◁ (α_ X Z W).inv) ≫ (α_ Y (X ⊗ Z) W).inv =
      (X ◁ (α_ Y Z W).inv) ≫ (α_ X (Y ⊗ Z) W).inv ≫ ((swapHeadIso X Y Z).hom ▷ W) := by
  have h := congrArg (fun f ↦ (reassocIso X Y Z W).inv ≫ f ≫ (reassocIso Y X Z W).inv)
    (swapHeadIso_reassoc X Y Z W)
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at h
  rw [reassocIso_inv_def, reassocIso_inv_def] at h
  simpa only [Category.assoc] using h.symm

private lemma braid_right_reassoc {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] (X Y Z W : C) :
    ((X ◁ (β_ Y Z).hom) ▷ W) ≫ (reassocIso X Z Y W).hom =
      (reassocIso X Y Z W).hom ≫ (X ◁ (swapHeadIso Y Z W).hom) := by
  rw [reassocIso_hom_def, reassocIso_hom_def, swapHeadIso_hom_def]
  calc ((X ◁ (β_ Y Z).hom) ▷ W) ≫ (α_ X (Z ⊗ Y) W).hom ≫ (X ◁ (α_ Z Y W).hom)
      = (α_ X (Y ⊗ Z) W).hom ≫ (X ◁ (((β_ Y Z).hom ▷ W) ≫ (α_ Z Y W).hom)) := by
        rw [← Category.assoc, MonoidalCategory.associator_naturality_middle, Category.assoc,
          MonoidalCategory.whiskerLeft_comp]
    _ = ((α_ X (Y ⊗ Z) W).hom ≫ (X ◁ (α_ Y Z W).hom)) ≫
          (X ◁ ((α_ Y Z W).inv ≫ ((β_ Y Z).hom ▷ W) ≫ (α_ Z Y W).hom)) := by
        rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_assoc]

lemma swapHeadIso_yang_baxter {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    (X Y Z W : C) :
    (X ◁ (swapHeadIso Y Z W).hom) ≫ (swapHeadIso X Z (Y ⊗ W)).hom ≫
        (Z ◁ (swapHeadIso X Y W).hom) =
      (swapHeadIso X Y (Z ⊗ W)).hom ≫ (Y ◁ (swapHeadIso X Z W).hom) ≫
        (swapHeadIso Y Z (X ⊗ W)).hom := by
  apply (cancel_epi (reassocIso X Y Z W).hom).mp
  have hyb := congrArg (· ▷ W) (BraidedCategory.yang_baxter X Y Z)
  have hL : (reassocIso X Y Z W).hom ≫ (swapHeadIso X Y (Z ⊗ W)).hom ≫
      (Y ◁ (swapHeadIso X Z W).hom) ≫ (swapHeadIso Y Z (X ⊗ W)).hom =
      (((swapHeadIso X Y Z).hom ≫ (Y ◁ (β_ X Z).hom) ≫ (swapHeadIso Y Z X).hom) ▷ W) ≫
        (reassocIso Z Y X W).hom := by
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [swapHeadIso_reassoc Y Z X W, ← Category.assoc ((Y ◁ (β_ X Z).hom) ▷ W),
      braid_right_reassoc Y X Z W, Category.assoc, ← Category.assoc ((swapHeadIso X Y Z).hom ▷ W),
      swapHeadIso_reassoc X Y Z W]
    simp only [Category.assoc]
  have hR : (reassocIso X Y Z W).hom ≫ (X ◁ (swapHeadIso Y Z W).hom) ≫
      (swapHeadIso X Z (Y ⊗ W)).hom ≫ (Z ◁ (swapHeadIso X Y W).hom) =
      (((X ◁ (β_ Y Z).hom) ≫ (swapHeadIso X Z Y).hom ≫ (Z ◁ (β_ X Y).hom)) ▷ W) ≫
        (reassocIso Z Y X W).hom := by
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [braid_right_reassoc Z X Y W, ← Category.assoc ((swapHeadIso X Z Y).hom ▷ W),
      swapHeadIso_reassoc X Z Y W, Category.assoc, ← Category.assoc ((X ◁ (β_ Y Z).hom) ▷ W),
      braid_right_reassoc X Y Z W]
    simp only [Category.assoc]
  rw [hR, hL]
  congr 1
  simpa only [swapHeadIso_hom_def, Category.assoc] using hyb.symm

lemma swapHeadIso_map {C D : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    [Category D] [MonoidalCategory D] [SymmetricCategory D]
    (F : C ⥤ D) [F.Braided] (X Y Z : C) :
    (F.obj X ◁ Functor.LaxMonoidal.μ F Y Z) ≫ Functor.LaxMonoidal.μ F X (Y ⊗ Z) ≫
        F.map (swapHeadIso X Y Z).hom =
      (swapHeadIso (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        (F.obj Y ◁ Functor.LaxMonoidal.μ F X Z) ≫ Functor.LaxMonoidal.μ F Y (X ⊗ Z) := by
  rw [swapHeadIso_hom_def, swapHeadIso_hom_def, F.map_comp, F.map_comp]
  have hassoc1 : (F.obj X ◁ Functor.LaxMonoidal.μ F Y Z) ≫ Functor.LaxMonoidal.μ F X (Y ⊗ Z) ≫
      F.map (α_ X Y Z).inv =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫
        (Functor.LaxMonoidal.μ F X Y ▷ F.obj Z) ≫ Functor.LaxMonoidal.μ F (X ⊗ Y) Z := by
    have h := Functor.LaxMonoidal.associativity F X Y Z
    have h' := congrArg (fun f ↦ (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫ f ≫ F.map (α_ X Y Z).inv)
      h
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id,
      Category.comp_id] at h'
    exact h'.symm
  have hassoc2 := Functor.LaxMonoidal.associativity F Y X Z
  calc (F.obj X ◁ Functor.LaxMonoidal.μ F Y Z) ≫ Functor.LaxMonoidal.μ F X (Y ⊗ Z) ≫
        F.map (α_ X Y Z).inv ≫ F.map ((β_ X Y).hom ▷ Z) ≫ F.map (α_ Y X Z).hom
      = ((F.obj X ◁ Functor.LaxMonoidal.μ F Y Z) ≫ Functor.LaxMonoidal.μ F X (Y ⊗ Z) ≫
          F.map (α_ X Y Z).inv) ≫ F.map ((β_ X Y).hom ▷ Z) ≫ F.map (α_ Y X Z).hom := by
        simp only [Category.assoc]
    _ = (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫
          (Functor.LaxMonoidal.μ F X Y ▷ F.obj Z) ≫
          (Functor.LaxMonoidal.μ F (X ⊗ Y) Z ≫ F.map ((β_ X Y).hom ▷ Z)) ≫
          F.map (α_ Y X Z).hom := by
        rw [hassoc1]; simp only [Category.assoc]
    _ = (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫
          ((Functor.LaxMonoidal.μ F X Y ≫ F.map (β_ X Y).hom) ▷ F.obj Z) ≫
          Functor.LaxMonoidal.μ F (Y ⊗ X) Z ≫ F.map (α_ Y X Z).hom := by
        rw [← Functor.LaxMonoidal.μ_natural_left,
          ← Category.assoc (Functor.LaxMonoidal.μ F X Y ▷ _),
          ← Category.assoc (Functor.LaxMonoidal.μ F X Y ▷ _),
          ← MonoidalCategory.comp_whiskerRight]
        simp only [Category.assoc]
    _ = (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫
          ((β_ (F.obj X) (F.obj Y)).hom ▷ F.obj Z) ≫
          ((Functor.LaxMonoidal.μ F Y X ▷ F.obj Z) ≫
            Functor.LaxMonoidal.μ F (Y ⊗ X) Z ≫ F.map (α_ Y X Z).hom) := by
        rw [Functor.Braided.braided, MonoidalCategory.comp_whiskerRight]
        simp only [Category.assoc]
    _ = ((α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫
          ((β_ (F.obj X) (F.obj Y)).hom ▷ F.obj Z) ≫
          (α_ (F.obj Y) (F.obj X) (F.obj Z)).hom) ≫
          (F.obj Y ◁ Functor.LaxMonoidal.μ F X Z) ≫ Functor.LaxMonoidal.μ F Y (X ⊗ Z) := by
        rw [hassoc2]; simp only [Category.assoc]

/-! ### Element extraction isomorphism `extractIso` -/

/-- Canonical isomorphism pulling a member `e ∈ Γ` to the front of `interpCtx M Γ`. -/
def extractIso (M : ChipModel.{u, w₁, w₂} chip) (e : CtxEntry chip) :
    ∀ (Γ : Ctx chip), e ∈ Γ → (interpCtx M Γ ≅ interpEntry M e ⊗ interpCtx M (Γ.erase e))
  | [], h => absurd h List.not_mem_nil
  | a :: Γ, h =>
    if hEq : a = e then
      eqToIso (by subst hEq; simp [interpCtx])
    else
      (Iso.refl (interpEntry M a) ⊗ᵢ
          extractIso M e Γ ((List.mem_cons.mp h).resolve_left (Ne.symm hEq))) ≪≫
        swapHeadIso (interpEntry M a) (interpEntry M e) (interpCtx M (Γ.erase e)) ≪≫
        eqToIso (by simp [hEq, interpCtx])

lemma extractIso_congr (M : ChipModel.{u, w₁, w₂} chip) (e : CtxEntry chip)
    {Γ Δ : Ctx chip} (h : Γ = Δ) (hΓ : e ∈ Γ) :
    (extractIso M e Γ hΓ).hom =
      eqToHom (congrArg (interpCtx M) h) ≫
        (extractIso M e Δ (h ▸ hΓ)).hom ≫
        (interpEntry M e ◁ eqToHom (congrArg (fun L ↦ interpCtx M (L.erase e)) h.symm)) := by
  subst h; simp

lemma extractIso_cons_self (M : ChipModel.{u, w₁, w₂} chip) (e : CtxEntry chip) (Γ : Ctx chip) :
    (extractIso M e (e :: Γ) List.mem_cons_self).hom =
      eqToHom (show interpCtx M (e :: Γ) =
          interpEntry M e ⊗ interpCtx M ((e :: Γ).erase e) from by simp [interpCtx]) := by
  conv_lhs => unfold extractIso
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  rfl

lemma extractIso_cons_self_inv (M : ChipModel.{u, w₁, w₂} chip) (e : CtxEntry chip) (Γ : Ctx chip) :
    (extractIso M e (e :: Γ) List.mem_cons_self).inv =
      eqToHom (show interpEntry M e ⊗ interpCtx M ((e :: Γ).erase e) =
          interpCtx M (e :: Γ) from by simp [interpCtx]) := by
  conv_lhs => unfold extractIso
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  rfl

lemma extractIso_cons_ne (M : ChipModel.{u, w₁, w₂} chip) {a e : CtxEntry chip} (h : a ≠ e)
    (Γ : Ctx chip) (hmem : e ∈ Γ) :
    (extractIso M e (a :: Γ) (List.mem_cons_of_mem a hmem)).hom =
      (interpEntry M a ◁ (extractIso M e Γ hmem).hom) ≫
        (swapHeadIso (interpEntry M a) (interpEntry M e) (interpCtx M (Γ.erase e))).hom ≫
        eqToHom (by simp [h, interpCtx]) := by
  have hdef : extractIso M e (a :: Γ) (List.mem_cons_of_mem a hmem) =
      (Iso.refl (interpEntry M a) ⊗ᵢ extractIso M e Γ hmem) ≪≫
        swapHeadIso (interpEntry M a) (interpEntry M e) (interpCtx M (Γ.erase e)) ≪≫
        eqToIso (by simp [h]) := by
    conv_lhs => unfold extractIso
    rw [dite_eq_right_of_eq_false (eq_false h)]
  rw [hdef, ← id_tensorHom]
  rfl

private lemma swapHeadIso_eqToHom {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] (X Y : C) {Z₁ Z₂ : C} (h : Z₁ = Z₂) :
    eqToHom (congrArg (fun Z ↦ X ⊗ (Y ⊗ Z)) h) ≫ (swapHeadIso X Y Z₂).hom =
      (swapHeadIso X Y Z₁).hom ≫ eqToHom (congrArg (fun Z ↦ Y ⊗ (X ⊗ Z)) h) := by
  subst h; simp

private lemma extractIso_eq_cons_self (M : ChipModel.{u, w₁, w₂} chip) (e : CtxEntry chip)
    {Γ Δ : Ctx chip} (hEq : Γ = e :: Δ) (hΓ : e ∈ Γ) :
    (extractIso M e Γ hΓ).hom =
      eqToHom (show interpCtx M Γ = interpEntry M e ⊗ interpCtx M (Γ.erase e) from by
        subst hEq; simp [interpCtx]) := by
  subst hEq; exact extractIso_cons_self M e Δ

private lemma extractIso_eq_cons_ne (M : ChipModel.{u, w₁, w₂} chip) {a e : CtxEntry chip}
    (h : a ≠ e) {Γ Δ : Ctx chip} (hEq : Γ = a :: Δ) (hmem : e ∈ Δ) (hΓ : e ∈ Γ) :
    (extractIso M e Γ hΓ).hom =
      eqToHom (show interpCtx M Γ = interpEntry M a ⊗ interpCtx M Δ from
        congrArg (interpCtx M) hEq) ≫
      (interpEntry M a ◁ (extractIso M e Δ hmem).hom) ≫
      (swapHeadIso (interpEntry M a) (interpEntry M e) (interpCtx M (Δ.erase e))).hom ≫
      eqToHom (show interpEntry M e ⊗ (interpEntry M a ⊗ interpCtx M (Δ.erase e)) =
        interpEntry M e ⊗ interpCtx M (Γ.erase e) from by subst hEq; simp [h, interpCtx]) := by
  subst hEq; rw [eqToHom_refl, Category.id_comp]; exact extractIso_cons_ne M h Δ hmem

lemma extractIso_comm (M : ChipModel.{u, w₁, w₂} chip) {e₁ e₂ : CtxEntry chip} (hne : e₁ ≠ e₂) :
    ∀ (Γ : Ctx chip) (h₁ : e₁ ∈ Γ) (h₂ : e₂ ∈ Γ)
      (h₂' : e₂ ∈ Γ.erase e₁) (h₁' : e₁ ∈ Γ.erase e₂),
      (extractIso M e₁ Γ h₁).hom ≫
        (interpEntry M e₁ ◁ (extractIso M e₂ (Γ.erase e₁) h₂').hom) =
      (extractIso M e₂ Γ h₂).hom ≫
        (interpEntry M e₂ ◁ (extractIso M e₁ (Γ.erase e₂) h₁').hom) ≫
        (swapHeadIso (interpEntry M e₂) (interpEntry M e₁)
          (interpCtx M ((Γ.erase e₂).erase e₁))).hom ≫
        (interpEntry M e₁ ◁ (interpEntry M e₂ ◁
          eqToHom (congrArg (interpCtx M) (List.erase_comm e₂ e₁ (l := Γ)))))
  | [], h₁, _, _, _ => absurd h₁ List.not_mem_nil
  | a :: Γ, h₁, h₂, h₂', h₁' => by
    by_cases ha₁ : a = e₁
    · subst ha₁
      have h₂Γ : e₂ ∈ Γ := (List.mem_cons.mp h₂).resolve_left (Ne.symm hne)
      have her₁ : (a :: Γ).erase a = Γ := List.erase_cons_head a Γ
      have her₂ : (a :: Γ).erase e₂ = a :: Γ.erase e₂ := by simp [hne]
      rw [extractIso_cons_self, extractIso_congr M e₂ her₁ h₂',
        extractIso_cons_ne M hne Γ h₂Γ, extractIso_eq_cons_self M a her₂ h₁']
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_eqToHom,
        eqToHom_trans_assoc]
      have hL : eqToHom (show interpCtx M (a :: Γ) = interpEntry M a ⊗ interpCtx M Γ from rfl) =
          𝟙 (interpEntry M a ⊗ interpCtx M Γ) := eqToHom_refl _ _
      change eqToHom (show interpCtx M (a :: Γ) = interpEntry M a ⊗ interpCtx M Γ from rfl) ≫
          (interpEntry M a ◁ (extractIso M e₂ Γ h₂Γ).hom) ≫
          eqToHom (show interpEntry M a ⊗ (interpEntry M e₂ ⊗ interpCtx M (Γ.erase e₂)) =
            interpEntry M a ⊗ (interpEntry M e₂ ⊗ interpCtx M (((a :: Γ).erase a).erase e₂)) from
            by simp [her₁]) =
        (interpEntry M a ◁ (extractIso M e₂ Γ h₂Γ).hom) ≫
        (swapHeadIso (interpEntry M a) (interpEntry M e₂) (interpCtx M (Γ.erase e₂))).hom ≫
        eqToHom (show interpEntry M e₂ ⊗ (interpEntry M a ⊗ interpCtx M (Γ.erase e₂)) =
          interpEntry M e₂ ⊗ (interpEntry M a ⊗ interpCtx M (((a :: Γ).erase e₂).erase a)) from
          by simp [her₂]) ≫
        (swapHeadIso (interpEntry M e₂) (interpEntry M a)
          (interpCtx M (((a :: Γ).erase e₂).erase a))).hom ≫
        eqToHom (show interpEntry M a ⊗ (interpEntry M e₂ ⊗
            interpCtx M (((a :: Γ).erase e₂).erase a)) =
          interpEntry M a ⊗ (interpEntry M e₂ ⊗
            interpCtx M (((a :: Γ).erase a).erase e₂)) from
          by simp [her₁, her₂])
      rw [hL, Category.id_comp]
      have hpush := swapHeadIso_eqToHom (interpEntry M e₂) (interpEntry M a)
        (congrArg (interpCtx M) (by simp [her₂] : Γ.erase e₂ = ((a :: Γ).erase e₂).erase a))
      rw [← Category.assoc (eqToHom _) (swapHeadIso _ _ _).hom, hpush]
      simp only [Category.assoc, eqToHom_trans, ← Category.assoc (swapHeadIso _ _ _).hom,
        swapHeadIso_self, Category.id_comp]
    · by_cases ha₂ : a = e₂
      · subst ha₂
        have h₁Γ : e₁ ∈ Γ := (List.mem_cons.mp h₁).resolve_left hne
        have her₂ : (a :: Γ).erase a = Γ := List.erase_cons_head a Γ
        have her₁ : (a :: Γ).erase e₁ = a :: Γ.erase e₁ := by simp [Ne.symm hne]
        rw [extractIso_cons_self, extractIso_cons_ne M (Ne.symm hne) Γ h₁Γ,
          extractIso_eq_cons_self M a her₁ h₂', extractIso_congr M e₁ her₂ h₁']
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_eqToHom,
          eqToHom_trans_assoc, eqToHom_trans]
        have hR : eqToHom (show interpCtx M (a :: Γ) = interpEntry M a ⊗ interpCtx M Γ from rfl) =
            𝟙 (interpEntry M a ⊗ interpCtx M Γ) := eqToHom_refl _ _
        change (interpEntry M a ◁ (extractIso M e₁ Γ h₁Γ).hom) ≫
            (swapHeadIso (interpEntry M a) (interpEntry M e₁) (interpCtx M (Γ.erase e₁))).hom ≫
            eqToHom (show interpEntry M e₁ ⊗ (interpEntry M a ⊗ interpCtx M (Γ.erase e₁)) =
              interpEntry M e₁ ⊗ (interpEntry M a ⊗ interpCtx M (((a :: Γ).erase e₁).erase a)) from
              by simp [her₁]) =
          eqToHom (show interpCtx M (a :: Γ) = interpEntry M a ⊗ interpCtx M Γ from rfl) ≫
          (interpEntry M a ◁ (extractIso M e₁ Γ h₁Γ).hom) ≫
          eqToHom (show interpEntry M a ⊗ (interpEntry M e₁ ⊗ interpCtx M (Γ.erase e₁)) =
            interpEntry M a ⊗ (interpEntry M e₁ ⊗ interpCtx M (((a :: Γ).erase a).erase e₁)) from
            by simp [her₂]) ≫
          (swapHeadIso (interpEntry M a) (interpEntry M e₁)
            (interpCtx M (((a :: Γ).erase a).erase e₁))).hom ≫
          eqToHom (show interpEntry M e₁ ⊗ (interpEntry M a ⊗
              interpCtx M (((a :: Γ).erase a).erase e₁)) =
            interpEntry M e₁ ⊗ (interpEntry M a ⊗
              interpCtx M (((a :: Γ).erase e₁).erase a)) from
            by simp [her₁, her₂])
        rw [hR, Category.id_comp]
        have hpush := swapHeadIso_eqToHom (interpEntry M a) (interpEntry M e₁)
          (congrArg (interpCtx M) (by simp [her₂] : Γ.erase e₁ = ((a :: Γ).erase a).erase e₁))
        rw [← Category.assoc (eqToHom _) (swapHeadIso _ _ _).hom, hpush]
        simp only [Category.assoc, eqToHom_trans]
      · have h₁Γ : e₁ ∈ Γ := (List.mem_cons.mp h₁).resolve_left (Ne.symm ha₁)
        have h₂Γ : e₂ ∈ Γ := (List.mem_cons.mp h₂).resolve_left (Ne.symm ha₂)
        have her₁ : (a :: Γ).erase e₁ = a :: Γ.erase e₁ := by simp [ha₁]
        have her₂ : (a :: Γ).erase e₂ = a :: Γ.erase e₂ := by simp [ha₂]
        have h₂Γ' : e₂ ∈ Γ.erase e₁ := by
          rw [her₁] at h₂'
          exact (List.mem_cons.mp h₂').resolve_left (Ne.symm ha₂)
        have h₁Γ' : e₁ ∈ Γ.erase e₂ := by
          rw [her₂] at h₁'
          exact (List.mem_cons.mp h₁').resolve_left (Ne.symm ha₁)
        have ih := extractIso_comm M hne Γ h₁Γ h₂Γ h₂Γ' h₁Γ'
        rw [extractIso_cons_ne M ha₁ Γ h₁Γ, extractIso_cons_ne M ha₂ Γ h₂Γ,
          extractIso_eq_cons_ne M ha₂ her₁ h₂Γ' h₂', extractIso_eq_cons_ne M ha₁ her₂ h₁Γ' h₁']
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_eqToHom,
          eqToHom_trans_assoc]
        have htail : eqToHom (show interpEntry M e₂ ⊗ (interpEntry M e₁ ⊗
              (interpEntry M a ⊗ interpCtx M ((Γ.erase e₂).erase e₁))) =
              interpEntry M e₂ ⊗ (interpEntry M e₁ ⊗
                interpCtx M (((a :: Γ).erase e₂).erase e₁)) from by simp [her₂, ha₁]) ≫
            (swapHeadIso (interpEntry M e₂) (interpEntry M e₁)
              (interpCtx M (((a :: Γ).erase e₂).erase e₁))).hom ≫
            eqToHom (show interpEntry M e₁ ⊗ (interpEntry M e₂ ⊗
                interpCtx M (((a :: Γ).erase e₂).erase e₁)) =
              interpEntry M e₁ ⊗ (interpEntry M e₂ ⊗
                interpCtx M (((a :: Γ).erase e₁).erase e₂)) from by simp [List.erase_comm]) =
            (swapHeadIso (interpEntry M e₂) (interpEntry M e₁)
              (interpEntry M a ⊗ interpCtx M ((Γ.erase e₂).erase e₁))).hom ≫
            (interpEntry M e₁ ◁ (interpEntry M e₂ ◁ (interpEntry M a ◁
              eqToHom (congrArg (interpCtx M) (List.erase_comm e₂ e₁ (l := Γ)))))) ≫
            eqToHom (show interpEntry M e₁ ⊗ (interpEntry M e₂ ⊗
                (interpEntry M a ⊗ interpCtx M ((Γ.erase e₁).erase e₂))) =
              interpEntry M e₁ ⊗ (interpEntry M e₂ ⊗
                interpCtx M (((a :: Γ).erase e₁).erase e₂)) from by simp [her₁, ha₂]) :=
          by
            have h1 := swapHeadIso_eqToHom (interpEntry M e₂) (interpEntry M e₁)
              (show interpEntry M a ⊗ interpCtx M ((Γ.erase e₂).erase e₁) =
                interpCtx M (((a :: Γ).erase e₂).erase e₁) from by simp [her₂, ha₁])
            rw [← Category.assoc, h1, Category.assoc]
            congr 1
            simp only [whiskerLeft_eqToHom, eqToHom_trans]
        have hL0 : eqToHom (show interpEntry M e₁ ⊗ (interpEntry M a ⊗ interpCtx M (Γ.erase e₁)) =
            interpEntry M e₁ ⊗ (interpEntry M a ⊗ interpCtx M (Γ.erase e₁)) from rfl) =
            𝟙 _ := eqToHom_refl _ _
        have hR0 : eqToHom (show interpEntry M e₂ ⊗ (interpEntry M a ⊗ interpCtx M (Γ.erase e₂)) =
            interpEntry M e₂ ⊗ (interpEntry M a ⊗ interpCtx M (Γ.erase e₂)) from rfl) =
            𝟙 _ := eqToHom_refl _ _
        rw [hL0, hR0, Category.id_comp, Category.id_comp, htail]
        calc (interpEntry M a ◁ (extractIso M e₁ Γ h₁Γ).hom) ≫
              (swapHeadIso (interpEntry M a) (interpEntry M e₁) (interpCtx M (Γ.erase e₁))).hom ≫
              (interpEntry M e₁ ◁ (interpEntry M a ◁ (extractIso M e₂ (Γ.erase e₁) h₂Γ').hom)) ≫
              (interpEntry M e₁ ◁ (swapHeadIso (interpEntry M a) (interpEntry M e₂)
                (interpCtx M ((Γ.erase e₁).erase e₂))).hom) ≫
              eqToHom _
            = (interpEntry M a ◁
                ((extractIso M e₁ Γ h₁Γ).hom ≫
                  (interpEntry M e₁ ◁ (extractIso M e₂ (Γ.erase e₁) h₂Γ').hom))) ≫
              (swapHeadIso (interpEntry M a) (interpEntry M e₁)
                (interpEntry M e₂ ⊗ interpCtx M ((Γ.erase e₁).erase e₂))).hom ≫
              (interpEntry M e₁ ◁ (swapHeadIso (interpEntry M a) (interpEntry M e₂)
                (interpCtx M ((Γ.erase e₁).erase e₂))).hom) ≫
              eqToHom _ := by
              rw [← Category.assoc (swapHeadIso _ _ _).hom, ← swapHeadIso_whisker,
                MonoidalCategory.whiskerLeft_comp]
              simp only [Category.assoc]
          _ = (interpEntry M a ◁ (extractIso M e₂ Γ h₂Γ).hom) ≫
              (interpEntry M a ◁ (interpEntry M e₂ ◁ (extractIso M e₁ (Γ.erase e₂) h₁Γ').hom)) ≫
              ((interpEntry M a ◁ (swapHeadIso (interpEntry M e₂) (interpEntry M e₁)
                (interpCtx M ((Γ.erase e₂).erase e₁))).hom) ≫
                (swapHeadIso (interpEntry M a) (interpEntry M e₁)
                  (interpEntry M e₂ ⊗ interpCtx M ((Γ.erase e₂).erase e₁))).hom ≫
                (interpEntry M e₁ ◁ (swapHeadIso (interpEntry M a) (interpEntry M e₂)
                  (interpCtx M ((Γ.erase e₂).erase e₁))).hom)) ≫
              (interpEntry M e₁ ◁ (interpEntry M e₂ ◁ (interpEntry M a ◁
                eqToHom (congrArg (interpCtx M) (List.erase_comm e₂ e₁ (l := Γ)))))) ≫
              eqToHom _ := by
              rw [ih]
              simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
              congr 1; congr 1; congr 1
              rw [← Category.assoc (interpEntry M a ◁ (interpEntry M e₁ ◁ _)),
                swapHeadIso_whisker, Category.assoc]
              congr 1
              rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
                swapHeadIso_whisker, MonoidalCategory.whiskerLeft_comp, Category.assoc]
          _ = (interpEntry M a ◁ (extractIso M e₂ Γ h₂Γ).hom) ≫
              (swapHeadIso (interpEntry M a) (interpEntry M e₂) (interpCtx M (Γ.erase e₂))).hom ≫
              (interpEntry M e₂ ◁ (interpEntry M a ◁ (extractIso M e₁ (Γ.erase e₂) h₁Γ').hom)) ≫
              (interpEntry M e₂ ◁ (swapHeadIso (interpEntry M a) (interpEntry M e₁)
                (interpCtx M ((Γ.erase e₂).erase e₁))).hom) ≫
              (swapHeadIso (interpEntry M e₂) (interpEntry M e₁)
                (interpEntry M a ⊗ interpCtx M ((Γ.erase e₂).erase e₁))).hom ≫
              (interpEntry M e₁ ◁ (interpEntry M e₂ ◁ (interpEntry M a ◁
                eqToHom (congrArg (interpCtx M) (List.erase_comm e₂ e₁ (l := Γ)))))) ≫
              eqToHom _ := by
              rw [swapHeadIso_yang_baxter]
              simp only [Category.assoc]
              congr 1
              rw [← Category.assoc (interpEntry M a ◁ (interpEntry M e₂ ◁ _)),
                swapHeadIso_whisker, Category.assoc]

/-! ### Canonical context permutation isomorphism `ctxPermIso` -/

/-- Canonical symmetric monoidal isomorphism `interpCtx M Γ ≅ interpCtx M Δ` induced by a
context permutation `Γ.Perm Δ`. -/
def ctxPermIso (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ {Γ Δ : Ctx chip}, Γ.Perm Δ → (interpCtx M Γ ≅ interpCtx M Δ)
  | [], _, hp => eqToIso (congrArg (interpCtx M) hp.nil_eq)
  | e :: Γ, Δ, hp =>
    let hpTail : Γ.Perm (Δ.erase e) := by
      simpa only [List.erase_cons_head] using hp.erase e
    (Iso.refl (interpEntry M e) ⊗ᵢ ctxPermIso M hpTail) ≪≫
      (extractIso M e Δ (hp.mem_iff.mp List.mem_cons_self)).symm

lemma ctxPermIso_nil_hom (M : ChipModel.{u, w₁, w₂} chip) {Δ : Ctx chip}
    (hp : ([] : Ctx chip).Perm Δ) :
    (ctxPermIso M hp).hom = eqToHom (congrArg (interpCtx M) hp.nil_eq) := by rfl

lemma ctxPermIso_cons_hom (M : ChipModel.{u, w₁, w₂} chip) (e : CtxEntry chip)
    {Γ Δ : Ctx chip} (hp : (e :: Γ).Perm Δ) :
    (ctxPermIso M hp).hom =
      (interpEntry M e ◁ (ctxPermIso M (show Γ.Perm (Δ.erase e) from by
        simpa only [List.erase_cons_head] using hp.erase e)).hom) ≫
      (extractIso M e Δ (hp.mem_iff.mp List.mem_cons_self)).inv := by
  rw [← id_tensorHom]; rfl

lemma ctxPermIso_congr (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Γ' Δ Δ' : Ctx chip} (h₁ : Γ = Γ') (h₂ : Δ = Δ') (hp : Γ.Perm Δ) :
    (ctxPermIso M hp).hom =
      eqToHom (congrArg (interpCtx M) h₁) ≫
        (ctxPermIso M (h₁ ▸ h₂ ▸ hp)).hom ≫
        eqToHom (congrArg (interpCtx M) h₂.symm) := by
  subst h₁; subst h₂; simp

private lemma ctxPermIso_eq_cons_hom (M : ChipModel.{u, w₁, w₂} chip) (a : CtxEntry chip)
    {Γ Γ' Δ : Ctx chip} (hEq : Γ = a :: Γ') (hp : Γ.Perm Δ) :
    (ctxPermIso M hp).hom =
      eqToHom (show interpCtx M Γ = interpEntry M a ⊗ interpCtx M Γ' from
        congrArg (interpCtx M) hEq) ≫
      (interpEntry M a ◁ (ctxPermIso M (show Γ'.Perm (Δ.erase a) from by
        subst hEq; simpa only [List.erase_cons_head] using hp.erase a)).hom) ≫
      (extractIso M a Δ (hp.mem_iff.mp (hEq ▸ List.mem_cons_self))).inv := by
  subst hEq; rw [eqToHom_refl, Category.id_comp]; exact ctxPermIso_cons_hom M a hp

lemma ctxPermIso_refl (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ (Γ : Ctx chip) (hp : Γ.Perm Γ), (ctxPermIso M hp).hom = 𝟙 (interpCtx M Γ)
  | [], hp => by rw [ctxPermIso_nil_hom, eqToHom_refl]
  | e :: Γ, hp => by
    rw [ctxPermIso_cons_hom, extractIso_cons_self_inv]
    rw [ctxPermIso_congr M rfl (List.erase_cons_head e Γ)]
    rw [ctxPermIso_refl M Γ _]
    simp only [eqToHom_refl, Category.id_comp, whiskerLeft_eqToHom, eqToHom_trans]

lemma ctxPermIso_cons (M : ChipModel.{u, w₁, w₂} chip) (e : CtxEntry chip)
    {Γ Δ : Ctx chip} (hp : (e :: Γ).Perm (e :: Δ)) :
    (ctxPermIso M hp).hom = interpEntry M e ◁ (ctxPermIso M ((List.perm_cons e).mp hp)).hom := by
  rw [ctxPermIso_cons_hom, extractIso_cons_self_inv]
  rw [ctxPermIso_congr M rfl (List.erase_cons_head e Δ)]
  simp only [eqToHom_refl, Category.id_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_eqToHom, eqToHom_trans, Category.comp_id]

lemma ctxPermIso_swap_head (M : ChipModel.{u, w₁, w₂} chip) {e₁ e₂ : CtxEntry chip}
    (hne : e₁ ≠ e₂) (Γ : Ctx chip) (hp : (e₁ :: e₂ :: Γ).Perm (e₂ :: e₁ :: Γ)) :
    (ctxPermIso M hp).hom =
      (swapHeadIso (interpEntry M e₁) (interpEntry M e₂) (interpCtx M Γ)).hom := by
  have her : (e₂ :: e₁ :: Γ).erase e₁ = e₂ :: Γ := by simp [Ne.symm hne]
  have hEx : (extractIso M e₁ (e₂ :: e₁ :: Γ)
      (List.mem_cons_of_mem e₂ List.mem_cons_self)).hom =
      (swapHeadIso (interpEntry M e₂) (interpEntry M e₁) (interpCtx M Γ)).hom ≫
        eqToHom (show interpEntry M e₁ ⊗ (interpEntry M e₂ ⊗ interpCtx M Γ) =
          interpEntry M e₁ ⊗ interpCtx M ((e₂ :: e₁ :: Γ).erase e₁) from
          by simp [her]) :=
    by
      rw [extractIso_cons_ne M (Ne.symm hne) (e₁ :: Γ) List.mem_cons_self, extractIso_cons_self]
      rw [whiskerLeft_eqToHom, ← Category.assoc]
      have hsw := swapHeadIso_eqToHom (interpEntry M e₂) (interpEntry M e₁)
        (congrArg (interpCtx M) (List.erase_cons_head e₁ Γ).symm)
      rw [hsw, Category.assoc, eqToHom_trans]
  have hExInv : (extractIso M e₁ (e₂ :: e₁ :: Γ)
      (List.mem_cons_of_mem e₂ List.mem_cons_self)).inv =
      eqToHom (show interpEntry M e₁ ⊗ interpCtx M ((e₂ :: e₁ :: Γ).erase e₁) =
          interpEntry M e₁ ⊗ (interpEntry M e₂ ⊗ interpCtx M Γ) from by simp [her]) ≫
        (swapHeadIso (interpEntry M e₁) (interpEntry M e₂) (interpCtx M Γ)).hom := by
    apply (cancel_epi (extractIso M e₁ (e₂ :: e₁ :: Γ)
      (List.mem_cons_of_mem e₂ List.mem_cons_self)).hom).mp
    rw [Iso.hom_inv_id, hEx]
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp,
      swapHeadIso_self]
  rw [ctxPermIso_cons_hom, hExInv, ctxPermIso_congr M rfl her, ctxPermIso_refl M (e₂ :: Γ) _]
  change (interpEntry M e₁ ◁ (eqToHom (rfl : interpCtx M (e₂ :: Γ) = interpCtx M (e₂ :: Γ)) ≫
      𝟙 (interpCtx M (e₂ :: Γ)) ≫ eqToHom (congrArg (interpCtx M) her.symm))) ≫
    eqToHom (show interpEntry M e₁ ⊗ interpCtx M ((e₂ :: e₁ :: Γ).erase e₁) =
      interpEntry M e₁ ⊗ interpCtx M (e₂ :: Γ) from by simp [her]) ≫
    (swapHeadIso (interpEntry M e₁) (interpEntry M e₂) (interpCtx M Γ)).hom =
    (swapHeadIso (interpEntry M e₁) (interpEntry M e₂) (interpCtx M Γ)).hom
  simp only [eqToHom_refl, Category.id_comp, whiskerLeft_eqToHom, eqToHom_trans_assoc]

lemma ctxPermIso_extract (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ {Γ Δ : Ctx chip} (hp : Γ.Perm Δ), Γ.Nodup →
      ∀ (e : CtxEntry chip) (hΓ : e ∈ Γ) (hΔ : e ∈ Δ),
        (ctxPermIso M hp).hom ≫ (extractIso M e Δ hΔ).hom =
          (extractIso M e Γ hΓ).hom ≫ (interpEntry M e ◁ (ctxPermIso M (hp.erase e)).hom)
  | [], _, _, _, _, hΓ, _ => absurd hΓ List.not_mem_nil
  | a :: Γ, Δ, hp, hnd, e, hΓ, hΔ => by
    by_cases hae : a = e
    · subst hae
      have her : (a :: Γ).erase a = Γ := List.erase_cons_head a Γ
      rw [ctxPermIso_cons_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        extractIso_cons_self, ctxPermIso_congr M her rfl (hp.erase a)]
      simp only [eqToHom_refl, Category.comp_id, MonoidalCategory.whiskerLeft_comp,
        whiskerLeft_eqToHom, ← Category.assoc, eqToHom_trans, Category.id_comp]
    · have hnd_Γ : Γ.Nodup := (List.nodup_cons.mp hnd).2
      have heΓ : e ∈ Γ := (List.mem_cons.mp hΓ).resolve_left (Ne.symm hae)
      have haΔ : a ∈ Δ := hp.mem_iff.mp List.mem_cons_self
      have hpTail : Γ.Perm (Δ.erase a) := by
        simpa only [List.erase_cons_head] using hp.erase a
      have heΔa : e ∈ Δ.erase a := hpTail.mem_iff.mp heΓ
      have haΔe : a ∈ Δ.erase e := (hp.erase e).mem_iff.mp (by simp [hae])
      have ih := ctxPermIso_extract M hpTail hnd_Γ e heΓ heΔa
      have hcomm := extractIso_comm M hae Δ haΔ hΔ heΔa haΔe
      have hcomm' : (extractIso M a Δ haΔ).inv ≫ (extractIso M e Δ hΔ).hom =
          (interpEntry M a ◁ (extractIso M e (Δ.erase a) heΔa).hom) ≫
          (interpEntry M a ◁ (interpEntry M e ◁
            eqToHom (congrArg (interpCtx M) (List.erase_comm a e (l := Δ))))) ≫
          (swapHeadIso (interpEntry M a) (interpEntry M e)
            (interpCtx M ((Δ.erase e).erase a))).hom ≫
          (interpEntry M e ◁ (extractIso M a (Δ.erase e) haΔe).inv) := by
        apply (cancel_epi (extractIso M a Δ haΔ).hom).mp
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, ← Category.assoc, hcomm]
        simp only [Category.assoc]
        apply (cancel_mono (interpEntry M e ◁ (extractIso M a (Δ.erase e) haΔe).hom)).mp
        simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
          MonoidalCategory.whiskerLeft_id, Category.comp_id]
        rw [whiskerLeft_eqToHom, whiskerLeft_eqToHom, whiskerLeft_eqToHom, whiskerLeft_eqToHom]
        rw [← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp,
          swapHeadIso_self, Category.comp_id]
      have hL : (ctxPermIso M hp).hom ≫ (extractIso M e Δ hΔ).hom =
          (interpEntry M a ◁ ((ctxPermIso M hpTail).hom ≫
            (extractIso M e (Δ.erase a) heΔa).hom)) ≫
          (interpEntry M a ◁ (interpEntry M e ◁
            eqToHom (congrArg (interpCtx M) (List.erase_comm a e (l := Δ))))) ≫
          (swapHeadIso (interpEntry M a) (interpEntry M e)
            (interpCtx M ((Δ.erase e).erase a))).hom ≫
          (interpEntry M e ◁ (extractIso M a (Δ.erase e) haΔe).inv) := by
        rw [ctxPermIso_cons_hom, Category.assoc, hcomm']
        simp only [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
      rw [hL, ih]
      have her : (a :: Γ).erase e = a :: Γ.erase e := by simp [hae]
      have hPermR : (ctxPermIso M (hp.erase e)).hom =
          eqToHom (show interpCtx M ((a :: Γ).erase e) =
              interpEntry M a ⊗ interpCtx M (Γ.erase e) from congrArg (interpCtx M) her) ≫
          (interpEntry M a ◁
            (ctxPermIso M (show (Γ.erase e).Perm ((Δ.erase e).erase a) from
              (hpTail.erase e).trans (by rw [List.erase_comm]))).hom) ≫
          (extractIso M a (Δ.erase e) haΔe).inv :=
        ctxPermIso_eq_cons_hom M a her (hp.erase e)
      rw [extractIso_cons_ne M hae Γ heΓ, hPermR]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_eqToHom,
        eqToHom_trans_assoc]
      have hEqTail : (ctxPermIso M (hpTail.erase e)).hom ≫
          eqToHom (congrArg (interpCtx M) (List.erase_comm a e (l := Δ))) =
          (ctxPermIso M (show (Γ.erase e).Perm ((Δ.erase e).erase a) from
            (hpTail.erase e).trans (by rw [List.erase_comm]))).hom := by
        rw [ctxPermIso_congr M rfl (List.erase_comm a e (l := Δ)) (hpTail.erase e)]
        simp only [eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans, Category.comp_id]
      have hMid : eqToHom (show interpEntry M e ⊗ (interpEntry M a ⊗ interpCtx M (Γ.erase e)) =
          interpEntry M e ⊗ (interpEntry M a ⊗ interpCtx M (Γ.erase e)) from rfl) = 𝟙 _ :=
        eqToHom_refl _ _
      rw [hMid, Category.id_comp]
      congr 1
      have hEqTail' : (interpEntry M a ◁ (interpEntry M e ◁ (ctxPermIso M (hpTail.erase e)).hom)) ≫
          eqToHom (show interpEntry M a ⊗ (interpEntry M e ⊗
              interpCtx M ((Δ.erase a).erase e)) =
            interpEntry M a ⊗ (interpEntry M e ⊗
              interpCtx M ((Δ.erase e).erase a)) from by simp [List.erase_comm]) =
          interpEntry M a ◁ (interpEntry M e ◁
            (ctxPermIso M (show (Γ.erase e).Perm ((Δ.erase e).erase a) from
              (hpTail.erase e).trans (by rw [List.erase_comm]))).hom) := by
        have h1 : eqToHom (show interpEntry M a ⊗ (interpEntry M e ⊗
              interpCtx M ((Δ.erase a).erase e)) =
            interpEntry M a ⊗ (interpEntry M e ⊗
              interpCtx M ((Δ.erase e).erase a)) from by simp [List.erase_comm]) =
            interpEntry M a ◁ (interpEntry M e ◁
              eqToHom (congrArg (interpCtx M) (List.erase_comm a e (l := Δ)))) := by
          simp only [whiskerLeft_eqToHom]
        rw [h1, ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, hEqTail]
      rw [← Category.assoc (interpEntry M a ◁ (interpEntry M e ◁ (ctxPermIso M _).hom)),
        hEqTail', ← Category.assoc (interpEntry M a ◁ _), swapHeadIso_whisker, Category.assoc]

lemma ctxPermIso_trans (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ {Γ Δ Θ : Ctx chip} (hp₁ : Γ.Perm Δ) (hp₂ : Δ.Perm Θ), Γ.Nodup →
      (ctxPermIso M hp₁).hom ≫ (ctxPermIso M hp₂).hom = (ctxPermIso M (hp₁.trans hp₂)).hom
  | [], Δ, Θ, hp₁, hp₂, _ => by
    have hΔ : Δ = [] := hp₁.nil_eq.symm
    subst hΔ
    have hΘ : Θ = [] := hp₂.nil_eq.symm
    subst hΘ
    rw [ctxPermIso_nil_hom]
    simp
  | e :: Γ, Δ, Θ, hp₁, hp₂, hnd => by
    have hndΓ : Γ.Nodup := (List.nodup_cons.mp hnd).2
    have hndΔ : Δ.Nodup := hp₁.nodup_iff.mp hnd
    have heΔ : e ∈ Δ := hp₁.subset List.mem_cons_self
    have heΘ : e ∈ Θ := hp₂.subset heΔ
    have hEx := ctxPermIso_extract M hp₂ hndΔ e heΔ heΘ
    have hEx' : (extractIso M e Δ heΔ).inv ≫ (ctxPermIso M hp₂).hom =
        (interpEntry M e ◁ (ctxPermIso M (hp₂.erase e)).hom) ≫ (extractIso M e Θ heΘ).inv := by
      apply (cancel_epi (extractIso M e Δ heΔ).hom).mp
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      apply (cancel_mono (extractIso M e Θ heΘ).hom).mp
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact hEx
    rw [ctxPermIso_cons_hom M e hp₁, ctxPermIso_cons_hom M e (hp₁.trans hp₂)]
    rw [Category.assoc, hEx', ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      ctxPermIso_trans M _ (hp₂.erase e) hndΓ]

lemma ctxPermIso_symm (M : ChipModel.{u, w₁, w₂} chip) {Γ Δ : Ctx chip}
    (hp : Γ.Perm Δ) (hnd : Γ.Nodup) :
    (ctxPermIso M hp.symm).hom = (ctxPermIso M hp).inv := by
  apply (cancel_epi (ctxPermIso M hp).hom).mp
  rw [Iso.hom_inv_id, ctxPermIso_trans M hp hp.symm hnd, ctxPermIso_refl]

lemma ctxPermIso_swap_adjacent (M : ChipModel.{u, w₁, w₂} chip) (Γ₁ : Ctx chip)
    {e₁ e₂ : CtxEntry chip} (hne : e₁ ≠ e₂) (Γ₂ : Ctx chip) :
    (ctxPermIso M ((List.Perm.swap e₂ e₁ Γ₂).append_left Γ₁)).hom =
      (interpCtxAppendIso M Γ₁ (e₁ :: e₂ :: Γ₂)).hom ≫
        (interpCtx M Γ₁ ◁ (swapHeadIso (interpEntry M e₁) (interpEntry M e₂)
          (interpCtx M Γ₂)).hom) ≫
        (interpCtxAppendIso M Γ₁ (e₂ :: e₁ :: Γ₂)).inv := by
  induction Γ₁ with
  | nil =>
    rw [interpCtxAppendIso_nil_hom, interpCtxAppendIso_nil_inv]
    change (ctxPermIso M (List.Perm.swap e₂ e₁ Γ₂)).hom =
      (λ_ (interpEntry M e₁ ⊗ (interpEntry M e₂ ⊗ interpCtx M Γ₂))).inv ≫
      (𝟙_ M.Obj ◁ (swapHeadIso (interpEntry M e₁) (interpEntry M e₂) (interpCtx M Γ₂)).hom) ≫
      (λ_ (interpEntry M e₂ ⊗ (interpEntry M e₁ ⊗ interpCtx M Γ₂))).hom
    rw [← Category.assoc, ← MonoidalCategory.leftUnitor_inv_naturality,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact ctxPermIso_swap_head M hne Γ₂ _
  | cons a Γ₁ ih =>
    dsimp only [List.cons_append]
    rw [ctxPermIso_cons M a, ih, interpCtxAppendIso_cons_hom, interpCtxAppendIso_cons_inv]
    let f := (interpCtxAppendIso M Γ₁ (e₁ :: e₂ :: Γ₂)).hom
    let g := (swapHeadIso (interpEntry M e₁) (interpEntry M e₂) (interpCtx M Γ₂)).hom
    let h := (interpCtxAppendIso M Γ₁ (e₂ :: e₁ :: Γ₂)).inv
    change interpEntry M a ◁ (f ≫ (interpCtx M Γ₁ ◁ g) ≫ h) =
      ((interpEntry M a ◁ f) ≫ (α_ (interpEntry M a) (interpCtx M Γ₁) _).inv) ≫
      ((interpEntry M a ⊗ interpCtx M Γ₁) ◁ g) ≫
      (α_ (interpEntry M a) (interpCtx M Γ₁) _).hom ≫ (interpEntry M a ◁ h)
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    congr 1
    rw [← Category.assoc (α_ _ _ _).inv, ← MonoidalCategory.associator_inv_naturality_right,
      Category.assoc, Iso.inv_hom_id_assoc]

lemma ctxPermIso_append_right (M : ChipModel.{u, w₁, w₂} chip) (Γ₁ : Ctx chip)
    {Γ₂ Δ₂ : Ctx chip} (hp : Γ₂.Perm Δ₂) :
    (ctxPermIso M (hp.append_left Γ₁)).hom ≫ (interpCtxAppendIso M Γ₁ Δ₂).hom =
      (interpCtxAppendIso M Γ₁ Γ₂).hom ≫ (interpCtx M Γ₁ ◁ (ctxPermIso M hp).hom) := by
  induction Γ₁ with
  | nil =>
    dsimp only [List.nil_append]
    rw [interpCtxAppendIso_nil_hom, interpCtxAppendIso_nil_hom]
    exact MonoidalCategory.leftUnitor_inv_naturality (ctxPermIso M hp).hom
  | cons a Γ₁ ih =>
    dsimp only [List.cons_append]
    rw [ctxPermIso_cons M a, interpCtxAppendIso_cons_hom, interpCtxAppendIso_cons_hom]
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ih,
      MonoidalCategory.whiskerLeft_comp, Category.assoc,
      MonoidalCategory.associator_inv_naturality_right, Category.assoc]

lemma ctxPermIso_append_left (M : ChipModel.{u, w₁, w₂} chip)
    {Γ₁ Δ₁ : Ctx chip} (hp : Γ₁.Perm Δ₁) (Γ₂ : Ctx chip) (hnd : (Γ₁ ++ Γ₂).Nodup) :
    (ctxPermIso M (hp.append_right Γ₂)).hom ≫ (interpCtxAppendIso M Δ₁ Γ₂).hom =
      (interpCtxAppendIso M Γ₁ Γ₂).hom ≫ ((ctxPermIso M hp).hom ▷ interpCtx M Γ₂) := by
  induction hp with
  | nil =>
    dsimp only [List.nil_append]
    rw [ctxPermIso_refl M Γ₂, ctxPermIso_refl M [], interpCtxAppendIso_nil_hom]
    change 𝟙 (interpCtx M Γ₂) ≫ (λ_ (interpCtx M Γ₂)).inv =
      (λ_ (interpCtx M Γ₂)).inv ≫ (𝟙 (𝟙_ M.Obj) ▷ interpCtx M Γ₂)
    simp
  | @cons a Γ₁ Δ₁ hp ih =>
    have hnd' : (Γ₁ ++ Γ₂).Nodup := (List.nodup_cons.mp hnd).2
    dsimp only [List.cons_append]
    rw [ctxPermIso_cons M a, ctxPermIso_cons M a,
      interpCtxAppendIso_cons_hom, interpCtxAppendIso_cons_hom]
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ih hnd',
      MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      ← MonoidalCategory.associator_inv_naturality_middle]
  | @swap b a Γ₁ =>
    have hne : a ≠ b := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
    dsimp only [List.cons_append]
    rw [ctxPermIso_swap_head M hne, ctxPermIso_swap_head M hne,
      interpCtxAppendIso_cons_hom, interpCtxAppendIso_cons_hom,
      interpCtxAppendIso_cons_hom, interpCtxAppendIso_cons_hom]
    let f := (interpCtxAppendIso M Γ₁ Γ₂).hom
    let X := interpEntry M a
    let Y := interpEntry M b
    let Z := interpCtx M Γ₁
    let W := interpCtx M Γ₂
    change (swapHeadIso X Y (interpCtx M (Γ₁ ++ Γ₂))).hom ≫
        (Y ◁ ((X ◁ f) ≫ (α_ X Z W).inv)) ≫ (α_ Y (X ⊗ Z) W).inv =
      ((X ◁ ((Y ◁ f) ≫ (α_ Y Z W).inv)) ≫ (α_ X (Y ⊗ Z) W).inv) ≫
        ((swapHeadIso X Y Z).hom ▷ W)
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← Category.assoc (swapHeadIso X Y _).hom, ← swapHeadIso_whisker, Category.assoc,
      swapHeadIso_reassoc_inv]
  | @trans Γ₁ Θ₁ Δ₁ hp₁ hp₂ ih₁ ih₂ =>
    have hndΘ : (Θ₁ ++ Γ₂).Nodup := (hp₁.append_right Γ₂).nodup_iff.mp hnd
    have hndΓ₁ : Γ₁.Nodup := (List.nodup_append.mp hnd).1
    rw [← ctxPermIso_trans M (hp₁.append_right Γ₂) (hp₂.append_right Γ₂) hnd,
      Category.assoc, ih₂ hndΘ, ← Category.assoc, ih₁ hnd, Category.assoc,
      ← MonoidalCategory.comp_whiskerRight, ctxPermIso_trans M hp₁ hp₂ hndΓ₁]

lemma ctxPermIso_append (M : ChipModel.{u, w₁, w₂} chip)
    {Γ₁ Δ₁ Γ₂ Δ₂ : Ctx chip} (hp₁ : Γ₁.Perm Δ₁) (hp₂ : Γ₂.Perm Δ₂) (hnd : (Γ₁ ++ Γ₂).Nodup) :
    (ctxPermIso M (hp₁.append hp₂)).hom ≫ (interpCtxAppendIso M Δ₁ Δ₂).hom =
      (interpCtxAppendIso M Γ₁ Γ₂).hom ≫ ((ctxPermIso M hp₁).hom ⊗ₘ (ctxPermIso M hp₂).hom) := by
  have hsplit : (hp₁.append_right Γ₂).trans (hp₂.append_left Δ₁) = hp₁.append hp₂ := rfl
  rw [← hsplit, ← ctxPermIso_trans M (hp₁.append_right Γ₂) (hp₂.append_left Δ₁) hnd,
    Category.assoc, ctxPermIso_append_right M Δ₁ hp₂, ← Category.assoc,
    ctxPermIso_append_left M hp₁ Γ₂ hnd, Category.assoc,
    ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]

private lemma swapHeadIso_tensor_middle {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] (A B C' D : C) :
    (A ◁ (α_ B C' D).inv) ≫ (swapHeadIso A (B ⊗ C') D).hom =
      (swapHeadIso A B (C' ⊗ D)).hom ≫ (B ◁ (swapHeadIso A C' D).hom) ≫
        (α_ B C' (A ⊗ D)).inv := by
  apply (cancel_epi (reassocIso A B C' D).hom).mp
  apply (cancel_mono (α_ B C' (A ⊗ D)).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hL : (reassocIso A B C' D).hom ≫ (A ◁ (α_ B C' D).inv) ≫
      (swapHeadIso A (B ⊗ C') D).hom ≫ (α_ B C' (A ⊗ D)).hom =
      (((β_ A (B ⊗ C')).hom ≫ (α_ B C' A).hom) ▷ D) ≫ (reassocIso B C' A D).hom := by
    rw [reassocIso_hom_def, reassocIso_hom_def, swapHeadIso_hom_def]
    calc ((α_ A (B ⊗ C') D).hom ≫ (A ◁ (α_ B C' D).hom)) ≫
          (A ◁ (α_ B C' D).inv) ≫
          ((α_ A (B ⊗ C') D).inv ≫ ((β_ A (B ⊗ C')).hom ▷ D) ≫ (α_ (B ⊗ C') A D).hom) ≫
          (α_ B C' (A ⊗ D)).hom
        = ((β_ A (B ⊗ C')).hom ▷ D) ≫ (α_ (B ⊗ C') A D).hom ≫ (α_ B C' (A ⊗ D)).hom := by
          simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
            MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc]
      _ = ((β_ A (B ⊗ C')).hom ▷ D) ≫ ((α_ B C' A).hom ▷ D) ≫
            (α_ B (C' ⊗ A) D).hom ≫ (B ◁ (α_ C' A D).hom) := by
          rw [← MonoidalCategory.pentagon B C' A D]
      _ = (((β_ A (B ⊗ C')).hom ≫ (α_ B C' A).hom) ▷ D) ≫
            (α_ B (C' ⊗ A) D).hom ≫ (B ◁ (α_ C' A D).hom) := by
          rw [MonoidalCategory.comp_whiskerRight]; simp only [Category.assoc]
  have hR : (reassocIso A B C' D).hom ≫ (swapHeadIso A B (C' ⊗ D)).hom ≫
      (B ◁ (swapHeadIso A C' D).hom) =
      (((swapHeadIso A B C').hom ≫ (B ◁ (β_ A C').hom)) ▷ D) ≫ (reassocIso B C' A D).hom := by
    rw [← Category.assoc, ← swapHeadIso_reassoc A B C' D, Category.assoc,
      ← braid_right_reassoc B A C' D, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight]
  rw [hL, hR]
  congr 1; congr 1
  rw [swapHeadIso_hom_def, Category.assoc, Category.assoc, ← BraidedCategory.hexagon_forward A B C',
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

lemma ctxPermIso_perm_middle_symm (M : ChipModel.{u, w₁, w₂} chip)
    (a : CtxEntry chip) :
    ∀ (Θ Γ : Ctx chip), (a :: (Θ ++ Γ)).Nodup →
      (ctxPermIso M (List.perm_middle (a := a) (l₁ := Θ) (l₂ := Γ)).symm).hom ≫
        (interpCtxAppendIso M Θ (a :: Γ)).hom =
      (interpEntry M a ◁ (interpCtxAppendIso M Θ Γ).hom) ≫
        (swapHeadIso (interpEntry M a) (interpCtx M Θ) (interpCtx M Γ)).hom
  | [], Γ, _ => by
    dsimp only [List.nil_append]
    rw [ctxPermIso_refl M (a :: Γ), interpCtxAppendIso_nil_hom, interpCtxAppendIso_nil_hom,
      swapHeadIso_hom_def]
    change 𝟙 (interpEntry M a ⊗ interpCtx M Γ) ≫ (λ_ (interpEntry M a ⊗ interpCtx M Γ)).inv =
      (interpEntry M a ◁ (λ_ (interpCtx M Γ)).inv) ≫
      (α_ (interpEntry M a) (𝟙_ M.Obj) (interpCtx M Γ)).inv ≫
      ((β_ (interpEntry M a) (𝟙_ M.Obj)).hom ▷ interpCtx M Γ) ≫
      (α_ (𝟙_ M.Obj) (interpEntry M a) (interpCtx M Γ)).hom
    rw [Category.id_comp]
    have hbr : (β_ (interpEntry M a) (𝟙_ M.Obj)).hom =
        (ρ_ (interpEntry M a)).hom ≫ (λ_ (interpEntry M a)).inv :=
      (Iso.eq_comp_inv _).mpr (braiding_leftUnitor (interpEntry M a))
    have htri : (interpEntry M a ◁ (λ_ (interpCtx M Γ)).inv) ≫
        (α_ (interpEntry M a) (𝟙_ M.Obj) (interpCtx M Γ)).inv ≫
        ((ρ_ (interpEntry M a)).hom ▷ interpCtx M Γ) =
        𝟙 (interpEntry M a ⊗ interpCtx M Γ) := by
      rw [← MonoidalCategory.triangle (interpEntry M a) (interpCtx M Γ), ← Category.assoc,
        ← Category.assoc, Category.assoc (interpEntry M a ◁ _), Iso.inv_hom_id, Category.comp_id,
        ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
    rw [hbr, MonoidalCategory.comp_whiskerRight]
    calc (λ_ (interpEntry M a ⊗ interpCtx M Γ)).inv
        = ((λ_ (interpEntry M a)).inv ▷ interpCtx M Γ) ≫
            (α_ (𝟙_ M.Obj) (interpEntry M a) (interpCtx M Γ)).hom := by
          rw [MonoidalCategory.leftUnitor_tensor_inv]
      _ = ((interpEntry M a ◁ (λ_ (interpCtx M Γ)).inv) ≫
            (α_ (interpEntry M a) (𝟙_ M.Obj) (interpCtx M Γ)).inv ≫
            ((ρ_ (interpEntry M a)).hom ▷ interpCtx M Γ)) ≫
          ((λ_ (interpEntry M a)).inv ▷ interpCtx M Γ) ≫
          (α_ (𝟙_ M.Obj) (interpEntry M a) (interpCtx M Γ)).hom := by
          rw [htri, Category.id_comp]
      _ = (interpEntry M a ◁ (λ_ (interpCtx M Γ)).inv) ≫
            (α_ (interpEntry M a) (𝟙_ M.Obj) (interpCtx M Γ)).inv ≫
            (((ρ_ (interpEntry M a)).hom ▷ interpCtx M Γ) ≫
              ((λ_ (interpEntry M a)).inv ▷ interpCtx M Γ)) ≫
            (α_ (𝟙_ M.Obj) (interpEntry M a) (interpCtx M Γ)).hom := by
          simp only [Category.assoc]
  | b :: Θ, Γ, hnd => by
    have hne : a ≠ b := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
    have hnd' : (a :: (Θ ++ Γ)).Nodup := by
      rcases List.nodup_cons.mp hnd with ⟨ha, hb⟩
      exact List.nodup_cons.mpr ⟨fun h ↦ ha (List.mem_cons_of_mem b h), (List.nodup_cons.mp hb).2⟩
    have ih := ctxPermIso_perm_middle_symm M a Θ Γ hnd'
    have hp1 : (a :: b :: (Θ ++ Γ)).Perm (b :: a :: (Θ ++ Γ)) := List.Perm.swap b a (Θ ++ Γ)
    have hp2 : (b :: a :: (Θ ++ Γ)).Perm (b :: (Θ ++ a :: Γ)) :=
      (List.perm_middle (a := a) (l₁ := Θ) (l₂ := Γ)).symm.cons b
    have hfac : (ctxPermIso M (List.perm_middle (a := a) (l₁ := b :: Θ) (l₂ := Γ)).symm).hom =
        (swapHeadIso (interpEntry M a) (interpEntry M b) (interpCtx M (Θ ++ Γ))).hom ≫
        (interpEntry M b ◁
          (ctxPermIso M (List.perm_middle (a := a) (l₁ := Θ) (l₂ := Γ)).symm).hom) := by
      have ht := ctxPermIso_trans M hp1 hp2 hnd
      rw [ctxPermIso_swap_head M hne (Θ ++ Γ) hp1, ctxPermIso_cons M b hp2] at ht
      exact ht.symm
    rw [hfac, interpCtxAppendIso_cons_hom, interpCtxAppendIso_cons_hom]
    let pMid : interpEntry M a ⊗ interpCtx M (Θ ++ Γ) ⟶ interpCtx M (Θ ++ a :: Γ) :=
      (ctxPermIso M (List.perm_middle (a := a) (l₁ := Θ) (l₂ := Γ)).symm).hom
    let appA : interpCtx M (Θ ++ a :: Γ) ⟶ interpCtx M Θ ⊗ (interpEntry M a ⊗ interpCtx M Γ) :=
      (interpCtxAppendIso M Θ (a :: Γ)).hom
    let app0 : interpCtx M (Θ ++ Γ) ⟶ interpCtx M Θ ⊗ interpCtx M Γ :=
      (interpCtxAppendIso M Θ Γ).hom
    have hih : pMid ≫ appA =
        (interpEntry M a ◁ app0) ≫
          (swapHeadIso (interpEntry M a) (interpCtx M Θ) (interpCtx M Γ)).hom := ih
    change ((swapHeadIso (interpEntry M a) (interpEntry M b) (interpCtx M (Θ ++ Γ))).hom ≫
        (interpEntry M b ◁ pMid)) ≫
      (interpEntry M b ◁ appA) ≫
      (α_ (interpEntry M b) (interpCtx M Θ) (interpEntry M a ⊗ interpCtx M Γ)).inv =
      (interpEntry M a ◁ ((interpEntry M b ◁ app0) ≫
        (α_ (interpEntry M b) (interpCtx M Θ) (interpCtx M Γ)).inv)) ≫
      (swapHeadIso (interpEntry M a) (interpEntry M b ⊗ interpCtx M Θ) (interpCtx M Γ)).hom
    rw [MonoidalCategory.whiskerLeft_comp]
    calc ((swapHeadIso (interpEntry M a) (interpEntry M b) (interpCtx M (Θ ++ Γ))).hom ≫
            (interpEntry M b ◁ pMid)) ≫
          (interpEntry M b ◁ appA) ≫
          (α_ (interpEntry M b) (interpCtx M Θ) (interpEntry M a ⊗ interpCtx M Γ)).inv
        = (swapHeadIso (interpEntry M a) (interpEntry M b) (interpCtx M (Θ ++ Γ))).hom ≫
          (interpEntry M b ◁ (interpEntry M a ◁ app0)) ≫
          (interpEntry M b ◁
            (swapHeadIso (interpEntry M a) (interpCtx M Θ) (interpCtx M Γ)).hom) ≫
          (α_ (interpEntry M b) (interpCtx M Θ) (interpEntry M a ⊗ interpCtx M Γ)).inv := by
          simp only [Category.assoc]
          rw [← Category.assoc (interpEntry M b ◁ _), ← MonoidalCategory.whiskerLeft_comp, hih,
            MonoidalCategory.whiskerLeft_comp]
          simp only [Category.assoc]
      _ = (interpEntry M a ◁ (interpEntry M b ◁ app0)) ≫
          (swapHeadIso (interpEntry M a) (interpEntry M b)
            (interpCtx M Θ ⊗ interpCtx M Γ)).hom ≫
          (interpEntry M b ◁
            (swapHeadIso (interpEntry M a) (interpCtx M Θ) (interpCtx M Γ)).hom) ≫
          (α_ (interpEntry M b) (interpCtx M Θ) (interpEntry M a ⊗ interpCtx M Γ)).inv := by
          rw [← Category.assoc, ← swapHeadIso_whisker, Category.assoc]
      _ = (interpEntry M a ◁ (interpEntry M b ◁ app0)) ≫
          (interpEntry M a ◁ (α_ (interpEntry M b) (interpCtx M Θ) (interpCtx M Γ)).inv) ≫
          (swapHeadIso (interpEntry M a) (interpEntry M b ⊗ interpCtx M Θ)
            (interpCtx M Γ)).hom := by
          rw [← swapHeadIso_tensor_middle]
      _ = ((interpEntry M a ◁ (interpEntry M b ◁ app0)) ≫
            (interpEntry M a ◁ (α_ (interpEntry M b) (interpCtx M Θ) (interpCtx M Γ)).inv)) ≫
          (swapHeadIso (interpEntry M a) (interpEntry M b ⊗ interpCtx M Θ)
            (interpCtx M Γ)).hom := by
          simp only [Category.assoc]

lemma ctxPermIso_comm_append (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ (Γ Δ : Ctx chip), (Γ ++ Δ).Nodup →
      (ctxPermIso M (List.perm_append_comm (l₁ := Γ) (l₂ := Δ))).hom ≫
        (interpCtxAppendIso M Δ Γ).hom =
      (interpCtxAppendIso M Γ Δ).hom ≫ (β_ (interpCtx M Γ) (interpCtx M Δ)).hom
  | [], Δ, _ => by
    dsimp only [List.nil_append]
    rw [ctxPermIso_congr M rfl (List.append_nil Δ), ctxPermIso_refl M Δ,
      interpCtxAppendIso_nil_hom]
    let g : interpCtx M (Δ ++ []) ⟶ interpCtx M Δ ⊗ 𝟙_ M.Obj := (interpCtxAppendIso M Δ []).hom
    have hg : g ≫ (ρ_ (interpCtx M Δ)).hom =
        eqToHom (congrArg (interpCtx M) (List.append_nil Δ)) :=
      interpCtxAppendIso_nil_right M Δ
    change (eqToHom (rfl : interpCtx M Δ = interpCtx M Δ) ≫ 𝟙 (interpCtx M Δ) ≫
        eqToHom (congrArg (interpCtx M) (List.append_nil Δ).symm)) ≫ g =
      (λ_ (interpCtx M Δ)).inv ≫ (β_ (𝟙_ M.Obj) (interpCtx M Δ)).hom
    simp only [eqToHom_refl, Category.id_comp]
    calc eqToHom (congrArg (interpCtx M) (List.append_nil Δ).symm) ≫ g
        = (ρ_ (interpCtx M Δ)).inv := by
          apply (cancel_mono (ρ_ (interpCtx M Δ)).hom).mp
          rw [Category.assoc, hg, Iso.inv_hom_id, eqToHom_trans, eqToHom_refl]
      _ = (λ_ (interpCtx M Δ)).inv ≫ (β_ (𝟙_ M.Obj) (interpCtx M Δ)).hom :=
          (leftUnitor_inv_braiding (interpCtx M Δ)).symm
  | a :: Γ, Δ, hnd => by
    have hnd' : (Γ ++ Δ).Nodup := (List.nodup_cons.mp hnd).2
    have hndMid : (a :: (Δ ++ Γ)).Nodup :=
      ((List.perm_append_comm (l₁ := Γ) (l₂ := Δ)).cons a).nodup_iff.mp hnd
    have ih := ctxPermIso_comm_append M Γ Δ hnd'
    have hstep1 : ((a :: Γ) ++ Δ).Perm (a :: (Δ ++ Γ)) :=
      (List.perm_append_comm (l₁ := Γ) (l₂ := Δ)).cons a
    have hstep2 : (a :: (Δ ++ Γ)).Perm (Δ ++ (a :: Γ)) :=
      List.perm_middle.symm
    have hfac : (ctxPermIso M (List.perm_append_comm (l₁ := a :: Γ) (l₂ := Δ))).hom =
        (interpEntry M a ◁ (ctxPermIso M (List.perm_append_comm (l₁ := Γ) (l₂ := Δ))).hom) ≫
        (ctxPermIso M hstep2).hom := by
      have ht := ctxPermIso_trans M hstep1 hstep2 hnd
      dsimp only [List.cons_append] at ht
      rw [ctxPermIso_cons M a hstep1] at ht
      exact ht.symm
    let p2 : interpEntry M a ⊗ interpCtx M (Δ ++ Γ) ⟶ interpCtx M (Δ ++ a :: Γ) :=
      (ctxPermIso M hstep2).hom
    let appR : interpCtx M (Δ ++ a :: Γ) ⟶ interpCtx M Δ ⊗ (interpEntry M a ⊗ interpCtx M Γ) :=
      (interpCtxAppendIso M Δ (a :: Γ)).hom
    have hp2 : p2 ≫ appR =
        (interpEntry M a ◁ (interpCtxAppendIso M Δ Γ).hom) ≫
          (swapHeadIso (interpEntry M a) (interpCtx M Δ) (interpCtx M Γ)).hom :=
      ctxPermIso_perm_middle_symm M a Δ Γ hndMid
    rw [hfac, interpCtxAppendIso_cons_hom]
    change ((interpEntry M a ◁ (ctxPermIso M (List.perm_append_comm (l₁ := Γ) (l₂ := Δ))).hom) ≫
        p2) ≫ appR =
      ((interpEntry M a ◁ (interpCtxAppendIso M Γ Δ).hom) ≫
        (α_ (interpEntry M a) (interpCtx M Γ) (interpCtx M Δ)).inv) ≫
      (β_ (interpEntry M a ⊗ interpCtx M Γ) (interpCtx M Δ)).hom
    rw [Category.assoc, hp2, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ih,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]
    congr 1
    rw [swapHeadIso_hom_def]
    have hhex := BraidedCategory.hexagon_reverse (interpEntry M a) (interpCtx M Γ) (interpCtx M Δ)
    have hhex' := congrArg (· ≫ (α_ (interpCtx M Δ) (interpEntry M a) (interpCtx M Γ)).hom) hhex
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hhex'
    exact hhex'.symm

/-! ### Compatibility of `ctxPermIso` with shifting and renaming -/

lemma shiftCtx_perm (d : ℤ) {Γ Δ : Ctx chip} (hp : Γ.Perm Δ) :
    (shiftCtx d Γ).Perm (shiftCtx d Δ) :=
  hp.map _

lemma renameCtx_perm (σ : Var → Var) {Γ Δ : Ctx chip} (hp : Γ.Perm Δ) :
    (renameCtx σ Γ).Perm (renameCtx σ Δ) :=
  hp.map _

lemma ctxPermIso_shift (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ)
    {Γ Δ : Ctx chip} (hp : Γ.Perm Δ) (hnd : Γ.Nodup) :
    (ctxPermIso M (shiftCtx_perm d hp)).hom ≫ (ctxShiftIso M d Δ).hom =
      (ctxShiftIso M d Γ).hom ≫ (M.act d).map (ctxPermIso M hp).hom := by
  induction hp with
  | nil =>
    change (ctxPermIso M (List.Perm.nil : ([] : Ctx chip).Perm [])).hom ≫
        (ctxShiftIso M d []).hom =
      (ctxShiftIso M d []).hom ≫ (M.act d).map (ctxPermIso M List.Perm.nil).hom
    rw [ctxPermIso_refl M [], ctxShiftIso_nil_hom]
    simp
  | @cons a Γ Δ hp ih =>
    rcases a with ⟨x, c, A⟩
    have hndΓ : Γ.Nodup := (List.nodup_cons.mp hnd).2
    have hp' : ((x, d + c, A) :: shiftCtx d Γ).Perm ((x, d + c, A) :: shiftCtx d Δ) :=
      List.Perm.cons (x, d + c, A) (shiftCtx_perm d hp)
    change (ctxPermIso M hp').hom ≫ (ctxShiftIso M d ((x, c, A) :: Δ)).hom =
      (ctxShiftIso M d ((x, c, A) :: Γ)).hom ≫
        (M.act d).map (ctxPermIso M (List.Perm.cons (x, c, A) hp)).hom
    rw [ctxPermIso_cons M (x, d + c, A) hp', ctxPermIso_cons M (x, c, A),
      ctxShiftIso_cons_hom, ctxShiftIso_cons_hom]
    calc ((M.act (d + c)).obj (interpTy M A) ◁
            (ctxPermIso M (shiftCtx_perm d hp)).hom) ≫
          ((M.actMul d c).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M d Δ).hom) ≫
          Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A)) (interpCtx M Δ)
        = ((M.actMul d c).inv.app (interpTy M A) ⊗ₘ
            ((ctxPermIso M (shiftCtx_perm d hp)).hom ≫
              (ctxShiftIso M d Δ).hom)) ≫
          Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A)) (interpCtx M Δ) := by
          rw [← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      _ = ((M.actMul d c).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M d Γ).hom) ≫
          ((M.act d).obj ((M.act c).obj (interpTy M A)) ◁
            (M.act d).map (ctxPermIso M hp).hom) ≫
          Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A)) (interpCtx M Δ) := by
          rw [ih hndΓ, ← Category.comp_id ((M.actMul d c).inv.app (interpTy M A)),
            ← tensorHom_comp_tensorHom, id_tensorHom, Category.assoc]
          simp only [Functor.comp_obj, Category.comp_id]
      _ = (((M.actMul d c).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M d Γ).hom) ≫
            Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A)) (interpCtx M Γ)) ≫
          (M.act d).map ((M.act c).obj (interpTy M A) ◁ (ctxPermIso M hp).hom) := by
          rw [Functor.LaxMonoidal.μ_natural_right, Category.assoc]
  | @swap b a Γ =>
    rcases a with ⟨x₁, c₁, A₁⟩
    rcases b with ⟨x₂, c₂, A₂⟩
    have hne : (x₁, c₁, A₁) ≠ (x₂, c₂, A₂) :=
      fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
    have hne' : (x₁, d + c₁, A₁) ≠ (x₂, d + c₂, A₂) := by
      intro h; apply hne
      rcases Prod.mk.inj h with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨hc, rfl⟩
      exact congrArg (fun k ↦ (x₁, k, A₁)) (add_left_cancel hc)
    have hp' : ((x₁, d + c₁, A₁) :: (x₂, d + c₂, A₂) :: shiftCtx d Γ).Perm
        ((x₂, d + c₂, A₂) :: (x₁, d + c₁, A₁) :: shiftCtx d Γ) :=
      List.Perm.swap (x₂, d + c₂, A₂) (x₁, d + c₁, A₁) (shiftCtx d Γ)
    change (ctxPermIso M hp').hom ≫
        (ctxShiftIso M d ((x₂, c₂, A₂) :: (x₁, c₁, A₁) :: Γ)).hom =
      (ctxShiftIso M d ((x₁, c₁, A₁) :: (x₂, c₂, A₂) :: Γ)).hom ≫
        (M.act d).map
          (ctxPermIso M (List.Perm.swap (x₂, c₂, A₂) (x₁, c₁, A₁) Γ)).hom
    rw [ctxPermIso_swap_head M hne' _ hp', ctxPermIso_swap_head M hne,
      ctxShiftIso_cons_hom, ctxShiftIso_cons_hom, ctxShiftIso_cons_hom, ctxShiftIso_cons_hom]
    have hpush : (swapHeadIso ((M.act (d + c₁)).obj (interpTy M A₁))
          ((M.act (d + c₂)).obj (interpTy M A₂)) (interpCtx M (shiftCtx d Γ))).hom ≫
        ((M.actMul d c₂).inv.app (interpTy M A₂) ⊗ₘ
          (((M.actMul d c₁).inv.app (interpTy M A₁) ⊗ₘ (ctxShiftIso M d Γ).hom) ≫
            Functor.LaxMonoidal.μ (M.act d) ((M.act c₁).obj (interpTy M A₁)) (interpCtx M Γ))) =
        ((M.actMul d c₁).inv.app (interpTy M A₁) ⊗ₘ
          ((M.actMul d c₂).inv.app (interpTy M A₂) ⊗ₘ (ctxShiftIso M d Γ).hom)) ≫
        (swapHeadIso ((M.act d).obj ((M.act c₁).obj (interpTy M A₁)))
          ((M.act d).obj ((M.act c₂).obj (interpTy M A₂))) ((M.act d).obj (interpCtx M Γ))).hom ≫
        ((M.act d).obj ((M.act c₂).obj (interpTy M A₂)) ◁
          Functor.LaxMonoidal.μ (M.act d) ((M.act c₁).obj (interpTy M A₁)) (interpCtx M Γ)) := by
      rw [← Category.comp_id ((M.actMul d c₂).inv.app (interpTy M A₂)),
        ← tensorHom_comp_tensorHom, ← Category.assoc, ← swapHeadIso_natural, Category.assoc,
        id_tensorHom]
      simp only [Functor.comp_obj, Category.comp_id]
    calc (swapHeadIso ((M.act (d + c₁)).obj (interpTy M A₁))
            ((M.act (d + c₂)).obj (interpTy M A₂)) (interpCtx M (shiftCtx d Γ))).hom ≫
          (((M.actMul d c₂).inv.app (interpTy M A₂) ⊗ₘ
              (((M.actMul d c₁).inv.app (interpTy M A₁) ⊗ₘ (ctxShiftIso M d Γ).hom) ≫
                Functor.LaxMonoidal.μ (M.act d) ((M.act c₁).obj (interpTy M A₁))
                  (interpCtx M Γ))) ≫
            Functor.LaxMonoidal.μ (M.act d) ((M.act c₂).obj (interpTy M A₂))
              ((M.act c₁).obj (interpTy M A₁) ⊗ interpCtx M Γ))
        = ((M.actMul d c₁).inv.app (interpTy M A₁) ⊗ₘ
            ((M.actMul d c₂).inv.app (interpTy M A₂) ⊗ₘ (ctxShiftIso M d Γ).hom)) ≫
          ((swapHeadIso ((M.act d).obj ((M.act c₁).obj (interpTy M A₁)))
              ((M.act d).obj ((M.act c₂).obj (interpTy M A₂)))
              ((M.act d).obj (interpCtx M Γ))).hom ≫
            ((M.act d).obj ((M.act c₂).obj (interpTy M A₂)) ◁
              Functor.LaxMonoidal.μ (M.act d) ((M.act c₁).obj (interpTy M A₁))
                (interpCtx M Γ)) ≫
            Functor.LaxMonoidal.μ (M.act d) ((M.act c₂).obj (interpTy M A₂))
              ((M.act c₁).obj (interpTy M A₁) ⊗ interpCtx M Γ)) := by
          rw [← Category.assoc, hpush]; simp only [Category.assoc]
      _ = ((M.actMul d c₁).inv.app (interpTy M A₁) ⊗ₘ
            ((M.actMul d c₂).inv.app (interpTy M A₂) ⊗ₘ (ctxShiftIso M d Γ).hom)) ≫
          ((M.act d).obj ((M.act c₁).obj (interpTy M A₁)) ◁
            Functor.LaxMonoidal.μ (M.act d) ((M.act c₂).obj (interpTy M A₂)) (interpCtx M Γ)) ≫
          Functor.LaxMonoidal.μ (M.act d) ((M.act c₁).obj (interpTy M A₁))
            ((M.act c₂).obj (interpTy M A₂) ⊗ interpCtx M Γ) ≫
          (M.act d).map (swapHeadIso ((M.act c₁).obj (interpTy M A₁))
            ((M.act c₂).obj (interpTy M A₂)) (interpCtx M Γ)).hom := by
          rw [← swapHeadIso_map (M.act d)]
      _ = (((M.actMul d c₁).inv.app (interpTy M A₁) ⊗ₘ
              (((M.actMul d c₂).inv.app (interpTy M A₂) ⊗ₘ (ctxShiftIso M d Γ).hom) ≫
                Functor.LaxMonoidal.μ (M.act d) ((M.act c₂).obj (interpTy M A₂))
                  (interpCtx M Γ))) ≫
            Functor.LaxMonoidal.μ (M.act d) ((M.act c₁).obj (interpTy M A₁))
              ((M.act c₂).obj (interpTy M A₂) ⊗ interpCtx M Γ)) ≫
          (M.act d).map (swapHeadIso ((M.act c₁).obj (interpTy M A₁))
            ((M.act c₂).obj (interpTy M A₂)) (interpCtx M Γ)).hom := by
          rw [← Category.assoc, ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom]
          simp only [Functor.comp_obj, Category.comp_id, Category.assoc]
  | @trans Γ Θ Δ hp₁ hp₂ ih₁ ih₂ =>
    have hndΘ : Θ.Nodup := hp₁.nodup_iff.mp hnd
    have hndShift : (shiftCtx d Γ).Nodup := nodup_shiftCtx hnd
    rw [← ctxPermIso_trans M (shiftCtx_perm d hp₁) (shiftCtx_perm d hp₂) hndShift,
      Category.assoc, ih₂ hndΘ, ← Category.assoc, ih₁ hnd, Category.assoc,
      ← (M.act d).map_comp, ctxPermIso_trans M hp₁ hp₂ hnd]

lemma ctxPermIso_renameCtx (M : ChipModel.{u, w₁, w₂} chip) (σ : Equiv.Perm Var)
    {Γ Δ : Ctx chip} (hp : Γ.Perm Δ) (hnd : Γ.Nodup) :
    eqToHom (interpCtx_renameCtx M σ Γ) ≫ (ctxPermIso M hp).hom =
      (ctxPermIso M (renameCtx_perm σ hp)).hom ≫ eqToHom (interpCtx_renameCtx M σ Δ) := by
  induction hp with
  | nil =>
    change eqToHom (rfl : interpCtx M [] = interpCtx M []) ≫
        (ctxPermIso M List.Perm.nil).hom =
      (ctxPermIso M List.Perm.nil).hom ≫ eqToHom (rfl : interpCtx M [] = interpCtx M [])
    rw [ctxPermIso_refl M []]
    simp
  | @cons a Γ Δ hp ih =>
    rcases a with ⟨x, c, A⟩
    have hndΓ : Γ.Nodup := (List.nodup_cons.mp hnd).2
    have hp' : ((σ x, c, A) :: renameCtx σ Γ).Perm ((σ x, c, A) :: renameCtx σ Δ) :=
      List.Perm.cons (σ x, c, A) (renameCtx_perm σ hp)
    change eqToHom (show interpCtx M ((σ x, c, A) :: renameCtx σ Γ) =
          interpCtx M ((x, c, A) :: Γ) from interpCtx_renameCtx M σ ((x, c, A) :: Γ)) ≫
        (ctxPermIso M (List.Perm.cons (x, c, A) hp)).hom =
      (ctxPermIso M hp').hom ≫
        eqToHom (show interpCtx M ((σ x, c, A) :: renameCtx σ Δ) =
          interpCtx M ((x, c, A) :: Δ) from interpCtx_renameCtx M σ ((x, c, A) :: Δ))
    rw [ctxPermIso_cons M (σ x, c, A) hp', ctxPermIso_cons M (x, c, A)]
    have hEqΓ : eqToHom (show interpCtx M ((σ x, c, A) :: renameCtx σ Γ) =
          interpCtx M ((x, c, A) :: Γ) from interpCtx_renameCtx M σ ((x, c, A) :: Γ)) =
        (M.act c).obj (interpTy M A) ◁ eqToHom (interpCtx_renameCtx M σ Γ) := by
      rw [whiskerLeft_eqToHom]
    have hEqΔ : eqToHom (show interpCtx M ((σ x, c, A) :: renameCtx σ Δ) =
          interpCtx M ((x, c, A) :: Δ) from interpCtx_renameCtx M σ ((x, c, A) :: Δ)) =
        (M.act c).obj (interpTy M A) ◁ eqToHom (interpCtx_renameCtx M σ Δ) := by
      rw [whiskerLeft_eqToHom]
    rw [hEqΓ, hEqΔ, ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ih hndΓ]
  | @swap b a Γ =>
    rcases a with ⟨x₁, c₁, A₁⟩
    rcases b with ⟨x₂, c₂, A₂⟩
    have hne : (x₁, c₁, A₁) ≠ (x₂, c₂, A₂) :=
      fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
    have hne' : (σ x₁, c₁, A₁) ≠ (σ x₂, c₂, A₂) := by
      intro h; apply hne
      rcases Prod.mk.inj h with ⟨hx, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact congrArg (fun y ↦ (y, c₁, A₁)) (σ.injective hx)
    have hp' : ((σ x₁, c₁, A₁) :: (σ x₂, c₂, A₂) :: renameCtx σ Γ).Perm
        ((σ x₂, c₂, A₂) :: (σ x₁, c₁, A₁) :: renameCtx σ Γ) :=
      List.Perm.swap (σ x₂, c₂, A₂) (σ x₁, c₁, A₁) (renameCtx σ Γ)
    change eqToHom (show interpCtx M ((σ x₁, c₁, A₁) :: (σ x₂, c₂, A₂) :: renameCtx σ Γ) =
          interpCtx M ((x₁, c₁, A₁) :: (x₂, c₂, A₂) :: Γ) from
          interpCtx_renameCtx M σ ((x₁, c₁, A₁) :: (x₂, c₂, A₂) :: Γ)) ≫
        (ctxPermIso M (List.Perm.swap (x₂, c₂, A₂) (x₁, c₁, A₁) Γ)).hom =
      (ctxPermIso M hp').hom ≫
        eqToHom (show interpCtx M ((σ x₂, c₂, A₂) :: (σ x₁, c₁, A₁) :: renameCtx σ Γ) =
          interpCtx M ((x₂, c₂, A₂) :: (x₁, c₁, A₁) :: Γ) from
          interpCtx_renameCtx M σ ((x₂, c₂, A₂) :: (x₁, c₁, A₁) :: Γ))
    rw [ctxPermIso_swap_head M hne' _ hp', ctxPermIso_swap_head M hne]
    change eqToHom (congrArg (fun Z ↦ (M.act c₁).obj (interpTy M A₁) ⊗
          ((M.act c₂).obj (interpTy M A₂) ⊗ Z)) (interpCtx_renameCtx M σ Γ)) ≫
        (swapHeadIso ((M.act c₁).obj (interpTy M A₁)) ((M.act c₂).obj (interpTy M A₂))
          (interpCtx M Γ)).hom =
      (swapHeadIso ((M.act c₁).obj (interpTy M A₁)) ((M.act c₂).obj (interpTy M A₂))
        (interpCtx M (renameCtx σ Γ))).hom ≫
      eqToHom (congrArg (fun Z ↦ (M.act c₂).obj (interpTy M A₂) ⊗
        ((M.act c₁).obj (interpTy M A₁) ⊗ Z)) (interpCtx_renameCtx M σ Γ))
    exact swapHeadIso_eqToHom _ _ (interpCtx_renameCtx M σ Γ)
  | @trans Γ Θ Δ hp₁ hp₂ ih₁ ih₂ =>
    have hndΘ : Θ.Nodup := hp₁.nodup_iff.mp hnd
    have hndRen : (renameCtx σ Γ).Nodup := nodup_renameCtx σ.injective hnd
    rw [← ctxPermIso_trans M hp₁ hp₂ hnd, ← Category.assoc, ih₁ hnd, Category.assoc, ih₂ hndΘ,
      ← Category.assoc, ctxPermIso_trans M (renameCtx_perm σ hp₁) (renameCtx_perm σ hp₂) hndRen]

end Papers.arxiv_2510_03130
