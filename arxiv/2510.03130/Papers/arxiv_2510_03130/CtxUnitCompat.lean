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

public import Papers.arxiv_2510_03130.UnitGrade

/-!
# Canonical Context Compatibility Isomorphisms for Unit-Like Regrading

This module constructs the canonical isomorphism `ctxUnitCompatIso : [[Γ₁]] ≅ [[Γ₂]]` for any two
valid contexts satisfying `CtxUnitRel Γ₁ Γ₂`, factored as entrywise unit-like grade alignment
(`ctxUnitAlignIso`) followed by context permutation (`ctxPermIso`), and proves its functoriality
and compatibility with `cons`, `append`, `shiftCtx`, `concatCtx`, and `ctxUnitIso`.

## Main definitions

- `EntryUnitCompat`: entrywise compatibility agreeing on variable name, type, and grade when the
  type is not unit-like.
- `entryUnitIso`, `ctxUnitAlignIso`, `regradeCtx`, `ctxUnitCompatIso`: canonical context
  compatibility isomorphisms for `CtxUnitRel`.

## Main results

- `ctxUnitCompatIso_of_perm`, `ctxUnitCompatIso_refl`, `ctxUnitCompatIso_trans`,
  `ctxUnitCompatIso_cons`, `ctxUnitCompatIso_append`, `ctxUnitCompatIso_shift`,
  `ctxUnitCompatIso_concat`, `ctxUnitCompatIso_unit_hom`.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u w₁ w₂

variable {chip : QuantumChip.{u}}

/-! ### Entrywise unit-like grade alignment -/

/-- Two context entries have the same variable name, the same type, and the same grade whenever
their type is not unit-like. -/
@[expose] public def EntryUnitCompat (e₁ e₂ : CtxEntry chip) : Prop :=
  e₁.1 = e₂.1 ∧ e₁.2.2 = e₂.2.2 ∧ (¬ IsUnitLike e₁.2.2 → e₁.2.1 = e₂.2.1)

/-- Canonical isomorphism `interpEntry M e₁ ≅ interpEntry M e₂` for `EntryUnitCompat e₁ e₂`. -/
noncomputable def entryUnitIso (M : ChipModel.{u, w₁, w₂} chip)
    {e₁ e₂ : CtxEntry chip} (h : EntryUnitCompat e₁ e₂) :
    interpEntry M e₁ ≅ interpEntry M e₂ := by
  classical
  exact if hc : e₁.2.1 = e₂.2.1 then
    eqToIso (by
      rcases e₁ with ⟨x₁, c₁, A₁⟩; rcases e₂ with ⟨x₂, c₂, A₂⟩
      rcases h with ⟨rfl, rfl, _⟩; dsimp at hc; subst hc; rfl)
  else
    let hU : IsUnitLike e₁.2.2 := Classical.byContradiction fun hnu ↦ hc (h.2.2 hnu)
    (((M.act e₁.2.1).mapIso (unitIso M e₁.2.2 hU) ≪≫
      (Functor.Monoidal.εIso (M.act e₁.2.1)).symm) ≪≫
      (Functor.Monoidal.εIso (M.act e₂.2.1) ≪≫
        (M.act e₂.2.1).mapIso (unitIso M e₂.2.2 (h.2.1 ▸ hU)).symm))

lemma entryUnitIso_of_eq (M : ChipModel.{u, w₁, w₂} chip)
    {e₁ e₂ : CtxEntry chip} (h : EntryUnitCompat e₁ e₂) (hc : e₁.2.1 = e₂.2.1) :
    (entryUnitIso M h).hom = eqToHom (by
      rcases e₁ with ⟨x₁, c₁, A₁⟩; rcases e₂ with ⟨x₂, c₂, A₂⟩
      rcases h with ⟨rfl, rfl, _⟩; dsimp at hc; subst hc; rfl) := by
  classical
  simp [entryUnitIso, hc]

lemma entryUnitIso_refl (M : ChipModel.{u, w₁, w₂} chip) (e : CtxEntry chip)
    (h : EntryUnitCompat e e) :
    (entryUnitIso M h).hom = 𝟙 (interpEntry M e) := by
  rw [entryUnitIso_of_eq M h rfl]; simp

lemma entryUnitIso_of_unitLike (M : ChipModel.{u, w₁, w₂} chip)
    {x : Var} {c₁ c₂ : ℤ} {A : Ty chip}
    (h : EntryUnitCompat (x, c₁, A) (x, c₂, A)) (hU : IsUnitLike A) :
    (entryUnitIso M h).hom =
      ((M.act c₁).map (unitIso M A hU).hom ≫ Functor.OplaxMonoidal.η (M.act c₁)) ≫
      (Functor.LaxMonoidal.ε (M.act c₂) ≫ (M.act c₂).map (unitIso M A hU).inv) := by
  classical
  by_cases hc : c₁ = c₂
  · subst hc
    rw [entryUnitIso_refl]
    simp only [Category.assoc]
    rw [← Category.assoc (Functor.OplaxMonoidal.η _), Functor.Monoidal.η_ε, Category.id_comp,
      ← (M.act c₁).map_comp, Iso.hom_inv_id, (M.act c₁).map_id]
  · simp [entryUnitIso, hc]

private lemma entryUnitIso_trans (M : ChipModel.{u, w₁, w₂} chip)
    {e₁ e₂ e₃ : CtxEntry chip}
    (h₁₂ : EntryUnitCompat e₁ e₂) (h₂₃ : EntryUnitCompat e₂ e₃)
    (h₁₃ : EntryUnitCompat e₁ e₃) :
    (entryUnitIso M h₁₂).hom ≫ (entryUnitIso M h₂₃).hom = (entryUnitIso M h₁₃).hom := by
  rcases e₁ with ⟨x₁, c₁, A₁⟩; rcases e₂ with ⟨x₂, c₂, A₂⟩; rcases e₃ with ⟨x₃, c₃, A₃⟩
  have hx12 : x₁ = x₂ := h₁₂.1; have hA12 : A₁ = A₂ := h₁₂.2.1
  have hx23 : x₂ = x₃ := h₂₃.1; have hA23 : A₂ = A₃ := h₂₃.2.1
  subst hx12; subst hA12; subst hx23; subst hA23
  by_cases hU : IsUnitLike A₁
  · rw [entryUnitIso_of_unitLike M h₁₂ hU, entryUnitIso_of_unitLike M h₂₃ hU,
      entryUnitIso_of_unitLike M h₁₃ hU]
    simp only [Category.assoc]
    rw [← Category.assoc ((M.act c₂).map (unitIso M A₁ hU).inv), ← (M.act c₂).map_comp,
      Iso.inv_hom_id, (M.act c₂).map_id, Category.id_comp,
      ← Category.assoc (Functor.LaxMonoidal.ε _), Functor.Monoidal.ε_η, Category.id_comp]
  · have h1 : c₁ = c₂ := h₁₂.2.2 hU
    have h2 : c₂ = c₃ := h₂₃.2.2 hU
    subst h1; subst h2
    rw [entryUnitIso_refl, Category.id_comp]

private lemma entryUnitIso_shift (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ)
    {x : Var} {c₁ c₂ : ℤ} {A : Ty chip}
    (h : EntryUnitCompat (x, c₁, A) (x, c₂, A))
    (h' : EntryUnitCompat (x, d + c₁, A) (x, d + c₂, A)) :
    (entryUnitIso M h').hom ≫ (M.actMul d c₂).inv.app (interpTy M A) =
      (M.actMul d c₁).inv.app (interpTy M A) ≫ (M.act d).map (entryUnitIso M h).hom := by
  by_cases hU : IsUnitLike A
  · rw [entryUnitIso_of_unitLike M h' hU, entryUnitIso_of_unitLike M h hU, (M.act d).map_comp,
      Category.assoc]
    have hHead1 : (M.actMul d c₁).inv.app (interpTy M A) ≫
        (M.act d).map ((M.act c₁).map (unitIso M A hU).hom ≫ Functor.OplaxMonoidal.η (M.act c₁)) ≫
        Functor.OplaxMonoidal.η (M.act d) =
        (M.act (d + c₁)).map (unitIso M A hU).hom ≫ Functor.OplaxMonoidal.η (M.act (d + c₁)) := by
      rw [(M.act d).map_comp, ← Category.assoc, ← Category.assoc]
      have hnat := (M.actMul d c₁).inv.naturality (unitIso M A hU).hom
      dsimp only [Functor.comp_map] at hnat
      rw [← hnat, Category.assoc, Category.assoc, M.actMul_inv_unit d c₁]
    have hTail2 : Functor.LaxMonoidal.ε (M.act (d + c₂)) ≫
        (M.act (d + c₂)).map (unitIso M A hU).inv ≫ (M.actMul d c₂).inv.app (interpTy M A) =
        Functor.LaxMonoidal.ε (M.act d) ≫
        (M.act d).map (Functor.LaxMonoidal.ε (M.act c₂) ≫ (M.act c₂).map (unitIso M A hU).inv) := by
      have hnat := (M.actMul d c₂).inv.naturality (unitIso M A hU).inv
      dsimp only [Functor.comp_map] at hnat
      have hε : Functor.LaxMonoidal.ε (M.act (d + c₂)) ≫ (M.actMul d c₂).inv.app (𝟙_ M.Obj) =
          Functor.LaxMonoidal.ε (M.act d) ≫ (M.act d).map (Functor.LaxMonoidal.ε (M.act c₂)) := by
        rw [← M.actMul_hom_unit d c₂, Category.assoc, Category.assoc, Iso.hom_inv_id_app]
        dsimp only [Functor.comp_obj]
        rw [Category.comp_id]
      rw [hnat, ← Category.assoc, hε, (M.act d).map_comp, Category.assoc]
    calc ((M.act (d + c₁)).map (unitIso M A hU).hom ≫ Functor.OplaxMonoidal.η (M.act (d + c₁))) ≫
          (Functor.LaxMonoidal.ε (M.act (d + c₂)) ≫ (M.act (d + c₂)).map (unitIso M A hU).inv) ≫
          (M.actMul d c₂).inv.app (interpTy M A)
        = ((M.actMul d c₁).inv.app (interpTy M A) ≫
            (M.act d).map ((M.act c₁).map (unitIso M A hU).hom ≫
              Functor.OplaxMonoidal.η (M.act c₁)) ≫ Functor.OplaxMonoidal.η (M.act d)) ≫
          Functor.LaxMonoidal.ε (M.act d) ≫
          (M.act d).map (Functor.LaxMonoidal.ε (M.act c₂) ≫
            (M.act c₂).map (unitIso M A hU).inv) := by
          rw [Category.assoc (Functor.LaxMonoidal.ε _), hTail2, hHead1]
      _ = (M.actMul d c₁).inv.app (interpTy M A) ≫
          (M.act d).map ((M.act c₁).map (unitIso M A hU).hom ≫
            Functor.OplaxMonoidal.η (M.act c₁)) ≫
          (M.act d).map (Functor.LaxMonoidal.ε (M.act c₂) ≫
            (M.act c₂).map (unitIso M A hU).inv) := by
          simp only [Category.assoc]
          rw [← Category.assoc (Functor.OplaxMonoidal.η _), Functor.Monoidal.η_ε, Category.id_comp]
  · have hc : c₁ = c₂ := h.2.2 hU
    subst hc
    rw [entryUnitIso_refl, entryUnitIso_refl, (M.act d).map_id, Category.id_comp]
    change (M.actMul d c₁).inv.app (interpTy M A) =
      (M.actMul d c₁).inv.app (interpTy M A) ≫ 𝟙 ((M.act c₁ ⋙ M.act d).obj (interpTy M A))
    rw [Category.comp_id]

/-! ### Same-order alignment isomorphism `ctxUnitAlignIso` -/

/-- Entrywise alignment isomorphism for two same-order contexts whose entries satisfy
`EntryUnitCompat`. -/
noncomputable def ctxUnitAlignIso (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ {Γ₁ Γ₂ : Ctx chip}, List.Forall₂ EntryUnitCompat Γ₁ Γ₂ → (interpCtx M Γ₁ ≅ interpCtx M Γ₂)
  | [], [], _ => Iso.refl (𝟙_ M.Obj)
  | _ :: _, _ :: _, h =>
    entryUnitIso M (List.forall₂_cons.mp h).1 ⊗ᵢ ctxUnitAlignIso M (List.forall₂_cons.mp h).2
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)

private lemma ctxUnitAlignIso_nil_hom (M : ChipModel.{u, w₁, w₂} chip)
    (h : List.Forall₂ (EntryUnitCompat (chip := chip)) [] []) :
    (ctxUnitAlignIso M h).hom = 𝟙 (𝟙_ M.Obj) := by
  rfl

private lemma ctxUnitAlignIso_cons_hom (M : ChipModel.{u, w₁, w₂} chip)
    {a₁ a₂ : CtxEntry chip} {Γ₁ Γ₂ : Ctx chip}
    (h : List.Forall₂ EntryUnitCompat (a₁ :: Γ₁) (a₂ :: Γ₂)) :
    (ctxUnitAlignIso M h).hom =
      (entryUnitIso M (List.forall₂_cons.mp h).1).hom ⊗ₘ
        (ctxUnitAlignIso M (List.forall₂_cons.mp h).2).hom := by
  rfl

private lemma ctxUnitAlignIso_refl (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ (Γ : Ctx chip) (h : List.Forall₂ EntryUnitCompat Γ Γ),
      (ctxUnitAlignIso M h).hom = 𝟙 (interpCtx M Γ)
  | [], h => ctxUnitAlignIso_nil_hom M h
  | _ :: Γ, h => by
    rw [ctxUnitAlignIso_cons_hom, entryUnitIso_refl, ctxUnitAlignIso_refl M Γ, id_tensorHom_id]

private lemma ctxUnitAlignIso_trans (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ {Γ₁ Γ₂ Γ₃ : Ctx chip}
      (h₁₂ : List.Forall₂ EntryUnitCompat Γ₁ Γ₂)
      (h₂₃ : List.Forall₂ EntryUnitCompat Γ₂ Γ₃)
      (h₁₃ : List.Forall₂ EntryUnitCompat Γ₁ Γ₃),
      (ctxUnitAlignIso M h₁₂).hom ≫ (ctxUnitAlignIso M h₂₃).hom = (ctxUnitAlignIso M h₁₃).hom
  | [], [], [], h₁₂, _, _ => by
    rw [ctxUnitAlignIso_nil_hom, Category.id_comp]
  | _ :: _, _ :: _, _ :: _, h₁₂, h₂₃, h₁₃ => by
    rw [ctxUnitAlignIso_cons_hom, ctxUnitAlignIso_cons_hom, ctxUnitAlignIso_cons_hom,
      tensorHom_comp_tensorHom,
      entryUnitIso_trans M (List.forall₂_cons.mp h₁₂).1 (List.forall₂_cons.mp h₂₃).1
        (List.forall₂_cons.mp h₁₃).1,
      ctxUnitAlignIso_trans M (List.forall₂_cons.mp h₁₂).2 (List.forall₂_cons.mp h₂₃).2
        (List.forall₂_cons.mp h₁₃).2]
  | [], _ :: _, _, h₁₂, _, _ => absurd h₁₂ (by simp)
  | _ :: _, [], _, h₁₂, _, _ => absurd h₁₂ (by simp)
  | _ :: _, _ :: _, [], _, h₂₃, _ => absurd h₂₃ (by simp)

private lemma forall₂_append_of {Γ₁ Γ₂ Δ₁ Δ₂ : Ctx chip}
    (hΓ : List.Forall₂ EntryUnitCompat Γ₁ Γ₂) (hΔ : List.Forall₂ EntryUnitCompat Δ₁ Δ₂) :
    List.Forall₂ EntryUnitCompat (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂) := by
  induction hΓ with
  | nil => exact hΔ
  | cons h _ ih => exact .cons h ih

private lemma ctxUnitAlignIso_append (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ {Γ₁ Γ₂ Δ₁ Δ₂ : Ctx chip}
      (hΓ : List.Forall₂ EntryUnitCompat Γ₁ Γ₂)
      (hΔ : List.Forall₂ EntryUnitCompat Δ₁ Δ₂),
      (ctxUnitAlignIso M (forall₂_append_of hΓ hΔ)).hom ≫ (interpCtxAppendIso M Γ₂ Δ₂).hom =
        (interpCtxAppendIso M Γ₁ Δ₁).hom ≫
          ((ctxUnitAlignIso M hΓ).hom ⊗ₘ (ctxUnitAlignIso M hΔ).hom)
  | [], [], Δ₁, Δ₂, hΓ, hΔ => by
    rw [ctxUnitAlignIso_nil_hom, interpCtxAppendIso_nil_hom, interpCtxAppendIso_nil_hom]
    change (ctxUnitAlignIso M hΔ).hom ≫ (λ_ (interpCtx M Δ₂)).inv =
      (λ_ (interpCtx M Δ₁)).inv ≫ (𝟙 (𝟙_ M.Obj) ⊗ₘ (ctxUnitAlignIso M hΔ).hom)
    rw [id_tensorHom, MonoidalCategory.leftUnitor_inv_naturality]
  | a₁ :: Γ₁, a₂ :: Γ₂, Δ₁, Δ₂, hΓ, hΔ => by
    have ha := (List.forall₂_cons.mp hΓ).1
    have hΓ' := (List.forall₂_cons.mp hΓ).2
    have ih := ctxUnitAlignIso_append M hΓ' hΔ
    rw [ctxUnitAlignIso_cons_hom, ctxUnitAlignIso_cons_hom,
      interpCtxAppendIso_cons_hom, interpCtxAppendIso_cons_hom]
    calc ((entryUnitIso M ha).hom ⊗ₘ (ctxUnitAlignIso M (forall₂_append_of hΓ' hΔ)).hom) ≫
          (interpEntry M a₂ ◁ (interpCtxAppendIso M Γ₂ Δ₂).hom) ≫
          (α_ (interpEntry M a₂) (interpCtx M Γ₂) (interpCtx M Δ₂)).inv
        = ((entryUnitIso M ha).hom ⊗ₘ
            ((ctxUnitAlignIso M (forall₂_append_of hΓ' hΔ)).hom ≫
              (interpCtxAppendIso M Γ₂ Δ₂).hom)) ≫
          (α_ (interpEntry M a₂) (interpCtx M Γ₂) (interpCtx M Δ₂)).inv := by
          rw [← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      _ = ((interpEntry M a₁ ◁ (interpCtxAppendIso M Γ₁ Δ₁).hom) ≫
            ((entryUnitIso M ha).hom ⊗ₘ
              ((ctxUnitAlignIso M hΓ').hom ⊗ₘ (ctxUnitAlignIso M hΔ).hom))) ≫
          (α_ (interpEntry M a₂) (interpCtx M Γ₂) (interpCtx M Δ₂)).inv := by
          rw [ih, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      _ = ((interpEntry M a₁ ◁ (interpCtxAppendIso M Γ₁ Δ₁).hom) ≫
            (α_ (interpEntry M a₁) (interpCtx M Γ₁) (interpCtx M Δ₁)).inv) ≫
          (((entryUnitIso M ha).hom ⊗ₘ (ctxUnitAlignIso M hΓ').hom) ⊗ₘ
            (ctxUnitAlignIso M hΔ).hom) := by
          rw [Category.assoc, MonoidalCategory.associator_inv_naturality, Category.assoc]
  | [], _ :: _, _, _, hΓ, _ => absurd hΓ (by simp)
  | _ :: _, [], _, _, hΓ, _ => absurd hΓ (by simp)

private lemma forall₂_shiftCtx (d : ℤ) :
    ∀ {Γ₁ Γ₂ : Ctx chip}, List.Forall₂ EntryUnitCompat Γ₁ Γ₂ →
      List.Forall₂ EntryUnitCompat (shiftCtx d Γ₁) (shiftCtx d Γ₂)
  | [], [], .nil => .nil
  | (_, _, _) :: _, (_, _, _) :: _, .cons h hs =>
    .cons ⟨h.1, h.2.1, fun hnu ↦ congrArg (d + ·) (h.2.2 hnu)⟩ (forall₂_shiftCtx d hs)

private lemma ctxUnitAlignIso_shift (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ) :
    ∀ {Γ₁ Γ₂ : Ctx chip} (h : List.Forall₂ EntryUnitCompat Γ₁ Γ₂),
      (ctxUnitAlignIso M (forall₂_shiftCtx d h)).hom ≫ (ctxShiftIso M d Γ₂).hom =
        (ctxShiftIso M d Γ₁).hom ≫ (M.act d).map (ctxUnitAlignIso M h).hom
  | [], [], h => by
    rw [ctxShiftIso_nil_hom, ctxUnitAlignIso_nil_hom]
    change (ctxUnitAlignIso M (List.Forall₂.nil (R := EntryUnitCompat))).hom ≫
        Functor.LaxMonoidal.ε (M.act d) =
      Functor.LaxMonoidal.ε (M.act d) ≫ (M.act d).map (𝟙 (𝟙_ M.Obj))
    rw [ctxUnitAlignIso_nil_hom, (M.act d).map_id, Category.id_comp, Category.comp_id]
  | (x₁, c₁, A₁) :: Γ₁, (x₂, c₂, A₂) :: Γ₂, h => by
    have ha := (List.forall₂_cons.mp h).1
    have hΓ := (List.forall₂_cons.mp h).2
    have hx : x₁ = x₂ := ha.1; have hA : A₁ = A₂ := ha.2.1
    subst hx; subst hA
    have haS : EntryUnitCompat (x₁, d + c₁, A₁) (x₁, d + c₂, A₁) :=
      ⟨rfl, rfl, fun hnu ↦ congrArg (d + ·) (ha.2.2 hnu)⟩
    have ih := ctxUnitAlignIso_shift M d hΓ
    rw [ctxShiftIso_cons_hom, ctxShiftIso_cons_hom, ctxUnitAlignIso_cons_hom]
    change ((entryUnitIso M haS).hom ⊗ₘ (ctxUnitAlignIso M (forall₂_shiftCtx d hΓ)).hom) ≫
        ((M.actMul d c₂).inv.app (interpTy M A₁) ⊗ₘ (ctxShiftIso M d Γ₂).hom) ≫
        Functor.LaxMonoidal.μ (M.act d) ((M.act c₂).obj (interpTy M A₁)) (interpCtx M Γ₂) =
      (((M.actMul d c₁).inv.app (interpTy M A₁) ⊗ₘ (ctxShiftIso M d Γ₁).hom) ≫
        Functor.LaxMonoidal.μ (M.act d) ((M.act c₁).obj (interpTy M A₁)) (interpCtx M Γ₁)) ≫
      (M.act d).map ((entryUnitIso M ha).hom ⊗ₘ (ctxUnitAlignIso M hΓ).hom)
    rw [← Category.assoc, tensorHom_comp_tensorHom, entryUnitIso_shift M d ha haS, ih,
      ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
      Functor.LaxMonoidal.μ_natural]
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)

private lemma ctxUnitAlignIso_unit_hom (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ {Γ₁ Γ₂ : Ctx chip} (h : List.Forall₂ EntryUnitCompat Γ₁ Γ₂)
      (h₁ : ∀ e ∈ Γ₁, IsUnitLike e.2.2) (h₂ : ∀ e ∈ Γ₂, IsUnitLike e.2.2),
      (ctxUnitAlignIso M h).hom ≫ (ctxUnitIso M Γ₂ h₂).hom = (ctxUnitIso M Γ₁ h₁).hom
  | [], [], h, h₁, h₂ => by
    rw [ctxUnitAlignIso_nil_hom, ctxUnitIso_nil_hom, Category.id_comp]
  | (x₁, c₁, A₁) :: Γ₁, (x₂, c₂, A₂) :: Γ₂, h, h₁, h₂ => by
    have ha := (List.forall₂_cons.mp h).1
    have hΓ := (List.forall₂_cons.mp h).2
    have hx : x₁ = x₂ := ha.1; have hAeq : A₁ = A₂ := ha.2.1
    subst hx; subst hAeq
    have hA : IsUnitLike A₁ := h₁ _ List.mem_cons_self
    have h₁' : ∀ e ∈ Γ₁, IsUnitLike e.2.2 := fun e he ↦ h₁ e (List.mem_cons_of_mem _ he)
    have h₂' : ∀ e ∈ Γ₂, IsUnitLike e.2.2 := fun e he ↦ h₂ e (List.mem_cons_of_mem _ he)
    rw [ctxUnitAlignIso_cons_hom, ctxUnitIso_cons_hom, ctxUnitIso_cons_hom,
      ← Category.assoc, tensorHom_comp_tensorHom,
      entryUnitIso_of_unitLike M ha hA, ctxUnitAlignIso_unit_hom M hΓ h₁' h₂']
    congr 2
    simp only [Category.assoc]
    rw [← Category.assoc ((M.act c₂).map (unitIso M A₁ hA).inv), ← (M.act c₂).map_comp,
      Iso.inv_hom_id, (M.act c₂).map_id, Category.id_comp, Functor.Monoidal.ε_η, Category.comp_id]
  | [], _ :: _, h, _, _ => absurd h (by simp)
  | _ :: _, [], h, _, _ => absurd h (by simp)

/-! ### Regrading and `ctxUnitCompatIso` -/

private noncomputable def regradeEntry (Γ₂ : Ctx chip) (e : CtxEntry chip) : CtxEntry chip := by
  classical
  exact if h : ∃ c', (e.1, c', e.2.2) ∈ Γ₂ then (e.1, Classical.choose h, e.2.2) else e

private lemma regradeEntry_fst (Γ₂ : Ctx chip) (e : CtxEntry chip) :
    (regradeEntry Γ₂ e).1 = e.1 := by
  classical
  unfold regradeEntry
  split <;> rfl

private lemma regradeEntry_of_mem {Γ₂ : Ctx chip} {x : Var} {c c' : ℤ} {A : Ty chip}
    (hv₂ : CtxValid Γ₂) (hm : (x, c', A) ∈ Γ₂) :
    regradeEntry Γ₂ (x, c, A) = (x, c', A) := by
  classical
  have hex : ∃ k, (x, k, A) ∈ Γ₂ := ⟨c', hm⟩
  have hc : Classical.choose hex = c' :=
    (ctxValid_unique_entry hv₂ (Classical.choose_spec hex) hm).1
  simp [regradeEntry, hex, hc]

/-- Regrade every entry `(x, c, A)` of `Γ₁` to match the grade of `x` in `Γ₂` (when present). -/
noncomputable def regradeCtx (Γ₁ Γ₂ : Ctx chip) : Ctx chip :=
  Γ₁.map (regradeEntry Γ₂)

private lemma ctxVars_regradeCtx (Γ₁ Γ₂ : Ctx chip) :
    ctxVars (regradeCtx Γ₁ Γ₂) = ctxVars Γ₁ := by
  simp only [ctxVars_eq_map, regradeCtx, List.map_map]
  congr 1; funext e; exact regradeEntry_fst Γ₂ e

private lemma regradeCtx_forall₂ {Γ₁ Γ₂ : Ctx chip} (_ : CtxValid Γ₁) (hv₂ : CtxValid Γ₂)
    (hr : CtxUnitRel Γ₁ Γ₂) : List.Forall₂ EntryUnitCompat Γ₁ (regradeCtx Γ₁ Γ₂) := by
  have hmem : ∀ e ∈ Γ₁, EntryUnitCompat e (regradeEntry Γ₂ e) := by
    rintro ⟨x, c, A⟩ hm
    rcases (hr.1 x).mp ⟨c, A, hm⟩ with ⟨c', A', hm'⟩
    have ⟨hA, hc⟩ := hr.2 x c c' A A' hm hm'
    subst hA
    rw [regradeEntry_of_mem hv₂ hm']
    exact ⟨rfl, rfl, hc⟩
  clear ‹CtxValid Γ₁› hv₂ hr
  induction Γ₁ with
  | nil => exact .nil
  | cons a Γ ih =>
    exact .cons (hmem a List.mem_cons_self) (ih fun e he ↦ hmem e (List.mem_cons_of_mem _ he))

private lemma regradeCtx_perm {Γ₁ Γ₂ : Ctx chip} (hv₁ : CtxValid Γ₁) (hv₂ : CtxValid Γ₂)
    (hr : CtxUnitRel Γ₁ Γ₂) : (regradeCtx Γ₁ Γ₂).Perm Γ₂ := by
  have hvR : CtxValid (regradeCtx Γ₁ Γ₂) := by
    rw [ctxValid_iff_nodup, ctxVars_regradeCtx]; exact hv₁
  refine (List.perm_ext_iff_of_nodup hvR.of_map hv₂.of_map).mpr ?_
  rintro ⟨x, c, A⟩
  constructor
  · intro hm
    rcases List.mem_map.mp hm with ⟨⟨y, k, B⟩, hy, hEq⟩
    rcases (hr.1 y).mp ⟨k, B, hy⟩ with ⟨c', A', hm'⟩
    have hB := (hr.2 y k c' B A' hy hm').1
    subst hB
    rw [regradeEntry_of_mem hv₂ hm'] at hEq
    rcases Prod.mk.inj hEq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact hm'
  · intro hm
    rcases (hr.1 x).mpr ⟨c, A, hm⟩ with ⟨k, B, hy⟩
    have hB := (hr.2 x k c B A hy hm).1
    subst hB
    exact List.mem_map.mpr ⟨(x, k, B), hy, regradeEntry_of_mem hv₂ hm⟩

private lemma regradeCtx_eq_of_perm {Γ₁ Γ₂ : Ctx chip} (hv₂ : CtxValid Γ₂) (hp : Γ₁.Perm Γ₂) :
    regradeCtx Γ₁ Γ₂ = Γ₁ := by
  have hmap : ∀ e ∈ Γ₁, regradeEntry Γ₂ e = id e := by
    rintro ⟨x, c, A⟩ hm
    exact regradeEntry_of_mem hv₂ (hp.mem_iff.mp hm)
  exact (List.map_congr_left hmap).trans (List.map_id Γ₁)

private lemma ctxUnitRel_of_forall₂ :
    ∀ {Γ₁ Γ₂ : Ctx chip}, CtxValid Γ₁ → CtxValid Γ₂ →
      List.Forall₂ EntryUnitCompat Γ₁ Γ₂ → CtxUnitRel Γ₁ Γ₂
  | [], [], hv₁, _, .nil => ctxUnitRel_refl [] hv₁
  | (xa, ca, Aa) :: xs, (xb, cb, Ab) :: ys, hv₁, hv₂, .cons hab hxs => by
    rcases hab with ⟨rfl, rfl, hcab⟩
    have hrRest := ctxUnitRel_of_forall₂ (ctxValid_cons_iff.mp hv₁).2
      (ctxValid_cons_iff.mp hv₂).2 hxs
    have h1e : CtxUnitRel [(xa, ca, Aa)] [(xa, cb, Aa)] :=
      ⟨fun _ ↦ by simp, fun _ _ _ _ _ m₁ m₂ ↦ by
        simp only [List.mem_singleton, Prod.mk.injEq] at m₁ m₂
        rcases m₁ with ⟨rfl, rfl, rfl⟩; rcases m₂ with ⟨_, rfl, rfl⟩
        exact ⟨rfl, hcab⟩⟩
    exact ctxUnitRel_append h1e hrRest hv₂

private lemma forall₂_entryUnitCompat_eq_of_perm :
    ∀ {Γ₁ Γ₂ Δ₂ : Ctx chip}, CtxValid Γ₁ → CtxValid Γ₂ →
      List.Forall₂ EntryUnitCompat Γ₁ Γ₂ → List.Forall₂ EntryUnitCompat Γ₁ Δ₂ →
      Γ₂.Perm Δ₂ → Γ₂ = Δ₂
  | [], [], [], _, _, .nil, .nil, _ => rfl
  | _ :: _, y :: _, z :: _, hv₁, hv₂, .cons hxy hxs, .cons hxz hzs, hp => by
    have hEqy : y = z := by
      rcases y with ⟨vx, cy, Ay⟩; rcases z with ⟨vz, cz, Az⟩
      have hvx : vx = vz := hxy.1.symm.trans hxz.1
      subst hvx
      have huniq := ctxValid_unique_entry hv₂ List.mem_cons_self
        (hp.symm.mem_iff.mp List.mem_cons_self)
      exact Prod.ext rfl (Prod.ext huniq.1 huniq.2)
    subst hEqy
    exact congrArg (y :: ·)
      (forall₂_entryUnitCompat_eq_of_perm (ctxValid_cons_iff.mp hv₁).2
        (ctxValid_cons_iff.mp hv₂).2 hxs hzs ((List.perm_cons y).mp hp))

private lemma forall₂_entryUnitCompat_trans_left :
    ∀ {Γ₁ Γ₂ Γ₃ : Ctx chip},
      List.Forall₂ EntryUnitCompat Γ₁ Γ₂ → List.Forall₂ EntryUnitCompat Γ₁ Γ₃ →
      List.Forall₂ EntryUnitCompat Γ₂ Γ₃
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 hs1, .cons h2 hs2 =>
    .cons ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, fun hnu ↦
      (h1.2.2 (h1.2.1 ▸ hnu)).symm.trans (h2.2.2 (h1.2.1 ▸ hnu))⟩
      (forall₂_entryUnitCompat_trans_left hs1 hs2)

private lemma ctxUnitAlignIso_perm_comm (M : ChipModel.{u, w₁, w₂} chip)
    {Γ₁ Δ₁ : Ctx chip} (hp₁ : Γ₁.Perm Δ₁) :
    ∀ {Γ₂ Δ₂ : Ctx chip},
      CtxValid Γ₁ → CtxValid Γ₂ →
      ∀ (h₁ : List.Forall₂ EntryUnitCompat Γ₁ Γ₂)
        (h₂ : List.Forall₂ EntryUnitCompat Δ₁ Δ₂)
        (hp₂ : Γ₂.Perm Δ₂),
        (ctxPermIso M hp₁).hom ≫ (ctxUnitAlignIso M h₂).hom =
          (ctxUnitAlignIso M h₁).hom ≫ (ctxPermIso M hp₂).hom := by
  induction hp₁ with
  | nil =>
    intro Γ₂ Δ₂ _ _ h₁ h₂ hp₂
    cases h₁; cases h₂
    rw [ctxPermIso_refl, ctxUnitAlignIso_nil_hom]
  | @cons a Γ₁ Δ₁ hp ih =>
    intro Γ₂ Δ₂ hv₁ hv₂ h₁ h₂ hp₂
    cases h₁ with | cons ha₁ hΓ₁ =>
    cases h₂ with | cons ha₂ hΔ₁ =>
    rename_i b₁ Γ₂' b₂ Δ₂'
    have hEqb : b₁ = b₂ := by
      rcases b₁ with ⟨x₁, c₁, A₁⟩; rcases b₂ with ⟨x₂, c₂, A₂⟩
      have hx : x₁ = x₂ := ha₁.1.symm.trans ha₂.1
      subst hx
      have huniq := ctxValid_unique_entry hv₂ List.mem_cons_self
        (hp₂.symm.mem_iff.mp List.mem_cons_self)
      exact Prod.ext rfl (Prod.ext huniq.1 huniq.2)
    subst hEqb
    have hp₂' : Γ₂'.Perm Δ₂' := (List.perm_cons b₁).mp hp₂
    rw [ctxPermIso_cons M a (hp.cons a), ctxPermIso_cons M b₁ hp₂,
      ctxUnitAlignIso_cons_hom, ctxUnitAlignIso_cons_hom,
      ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id,
      ih (ctxValid_cons_iff.mp hv₁).2 (ctxValid_cons_iff.mp hv₂).2 hΓ₁ hΔ₁ hp₂']
  | @swap b a Γ₁ =>
    intro Γ₂ Δ₂ hv₁ hv₂ h₁ h₂ hp₂
    cases h₁ with | cons ha₁ h₁' => cases h₁' with | cons hb₁ hΓ₁ =>
    cases h₂ with | cons hb₂ h₂' => cases h₂' with | cons ha₂ hΔ₁ =>
    rename_i a₂ b₂ Γ₂' b₂' a₂' Δ₂'
    have hEqa : a₂ = a₂' := by
      rcases a₂ with ⟨x₁, c₁, A₁⟩; rcases a₂' with ⟨x₂, c₂, A₂⟩
      have hx : x₁ = x₂ := ha₁.1.symm.trans ha₂.1
      subst hx
      have huniq := ctxValid_unique_entry hv₂ List.mem_cons_self
        (hp₂.symm.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self))
      exact Prod.ext rfl (Prod.ext huniq.1 huniq.2)
    have hEqb : b₂ = b₂' := by
      rcases b₂ with ⟨x₁, c₁, A₁⟩; rcases b₂' with ⟨x₂, c₂, A₂⟩
      have hx : x₁ = x₂ := hb₁.1.symm.trans hb₂.1
      subst hx
      have huniq := ctxValid_unique_entry hv₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        (hp₂.symm.mem_iff.mp List.mem_cons_self)
      exact Prod.ext rfl (Prod.ext huniq.1 huniq.2)
    subst hEqa; subst hEqb
    have hne1 : a ≠ b := fun h ↦
      (ctxValid_cons_iff.mp hv₁).1 (List.mem_map.mpr ⟨b, List.mem_cons_self, by rw [h]⟩)
    have hne2 : a₂ ≠ b₂ := fun h ↦
      (ctxValid_cons_iff.mp hv₂).1 (List.mem_map.mpr ⟨b₂, List.mem_cons_self, by rw [h]⟩)
    have hpTail : Γ₂'.Perm Δ₂' := by
      have hp' : (b₂ :: a₂ :: Γ₂').Perm (b₂ :: a₂ :: Δ₂') :=
        (List.Perm.swap b₂ a₂ Γ₂').symm.trans hp₂
      exact (List.perm_cons a₂).mp ((List.perm_cons b₂).mp hp')
    have hTailEq : Γ₂' = Δ₂' :=
      forall₂_entryUnitCompat_eq_of_perm
        (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hv₁).2).2
        (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hv₂).2).2 hΓ₁ hΔ₁ hpTail
    subst hTailEq
    rw [ctxPermIso_swap_head M hne1, ctxPermIso_swap_head M hne2,
      ctxUnitAlignIso_cons_hom, ctxUnitAlignIso_cons_hom,
      ctxUnitAlignIso_cons_hom, ctxUnitAlignIso_cons_hom]
    exact (swapHeadIso_natural (entryUnitIso M ha₁).hom (entryUnitIso M hb₁).hom
      (ctxUnitAlignIso M hΓ₁).hom).symm
  | @trans Γ₁ Θ₁ Δ₁ hp₁ hp₁' ih₁ ih₂ =>
    intro Γ₂ Δ₂ hv₁ hv₂ h₁ h₂ hp₂
    have hvΘ₁ : CtxValid Θ₁ := ctxValid_of_perm hp₁ hv₁
    have hrΘ : CtxUnitRel Θ₁ Γ₂ :=
      ctxUnitRel_trans (ctxUnitRel_of_perm hp₁.symm hvΘ₁) (ctxUnitRel_of_forall₂ hv₁ hv₂ h₁)
    let Θ₂ := regradeCtx Θ₁ Γ₂
    have hΘ : List.Forall₂ EntryUnitCompat Θ₁ Θ₂ := regradeCtx_forall₂ hvΘ₁ hv₂ hrΘ
    have hpΘ₁ : Γ₂.Perm Θ₂ := (regradeCtx_perm hvΘ₁ hv₂ hrΘ).symm
    have hpΘ₂ : Θ₂.Perm Δ₂ := hpΘ₁.symm.trans hp₂
    have hvΘ₂ : CtxValid Θ₂ := ctxValid_of_perm hpΘ₁ hv₂
    rw [← ctxPermIso_trans M hp₁ hp₁' hv₁.of_map, Category.assoc,
      ih₂ hvΘ₁ hvΘ₂ hΘ h₂ hpΘ₂, ← Category.assoc,
      ih₁ hv₁ hv₂ h₁ hΘ hpΘ₁, Category.assoc,
      ctxPermIso_trans M hpΘ₁ hpΘ₂ hv₂.of_map]

/-- Canonical compatibility isomorphism `interpCtx M Γ₁ ≅ interpCtx M Γ₂` for any two valid
contexts satisfying `CtxUnitRel Γ₁ Γ₂`, factored as entrywise unit-like regrading followed by
context permutation. -/
noncomputable def ctxUnitCompatIso (M : ChipModel.{u, w₁, w₂} chip)
    {Γ₁ Γ₂ : Ctx chip} (hv₁ : CtxValid Γ₁) (hv₂ : CtxValid Γ₂) (hr : CtxUnitRel Γ₁ Γ₂) :
    interpCtx M Γ₁ ≅ interpCtx M Γ₂ :=
  ctxUnitAlignIso M (regradeCtx_forall₂ hv₁ hv₂ hr) ≪≫
    ctxPermIso M (regradeCtx_perm hv₁ hv₂ hr)

lemma ctxUnitCompatIso_of_perm (M : ChipModel.{u, w₁, w₂} chip)
    {Γ₁ Γ₂ : Ctx chip} (hv₁ : CtxValid Γ₁) (hv₂ : CtxValid Γ₂) (hp : Γ₁.Perm Γ₂) :
    (ctxUnitCompatIso M hv₁ hv₂ (ctxUnitRel_of_perm hp hv₁)).hom = (ctxPermIso M hp).hom := by
  have hEq : regradeCtx Γ₁ Γ₂ = Γ₁ := regradeCtx_eq_of_perm hv₂ hp
  have hGen : ∀ (R : Ctx chip) (hR : R = Γ₁)
      (hfa : List.Forall₂ EntryUnitCompat Γ₁ R) (hpR : R.Perm Γ₂),
      (ctxUnitAlignIso M hfa).hom ≫ (ctxPermIso M hpR).hom = (ctxPermIso M hp).hom := by
    rintro _ rfl hfa hpR
    rw [ctxUnitAlignIso_refl, Category.id_comp]
  exact hGen (regradeCtx Γ₁ Γ₂) hEq _ _

lemma ctxUnitCompatIso_refl (M : ChipModel.{u, w₁, w₂} chip)
    {Γ : Ctx chip} (hv : CtxValid Γ) :
    (ctxUnitCompatIso M hv hv (ctxUnitRel_refl Γ hv)).hom = 𝟙 (interpCtx M Γ) := by
  have h : ctxUnitRel_refl Γ hv = ctxUnitRel_of_perm (List.Perm.refl Γ) hv := rfl
  rw [h, ctxUnitCompatIso_of_perm M hv hv (List.Perm.refl Γ), ctxPermIso_refl]

lemma ctxUnitCompatIso_trans (M : ChipModel.{u, w₁, w₂} chip)
    {Γ₁ Γ₂ Γ₃ : Ctx chip} (hv₁ : CtxValid Γ₁) (hv₂ : CtxValid Γ₂) (hv₃ : CtxValid Γ₃)
    (h₁₂ : CtxUnitRel Γ₁ Γ₂) (h₂₃ : CtxUnitRel Γ₂ Γ₃) :
    (ctxUnitCompatIso M hv₁ hv₂ h₁₂).hom ≫ (ctxUnitCompatIso M hv₂ hv₃ h₂₃).hom =
      (ctxUnitCompatIso M hv₁ hv₃ (ctxUnitRel_trans h₁₂ h₂₃)).hom := by
  dsimp only [ctxUnitCompatIso, Iso.trans_hom]
  have hR12v : CtxValid (regradeCtx Γ₁ Γ₂) := by
    rw [ctxValid_iff_nodup, ctxVars_regradeCtx]; exact hv₁
  have hR13v : CtxValid (regradeCtx Γ₁ Γ₃) := by
    rw [ctxValid_iff_nodup, ctxVars_regradeCtx]; exact hv₁
  have hfa123 : List.Forall₂ EntryUnitCompat (regradeCtx Γ₁ Γ₂) (regradeCtx Γ₁ Γ₃) :=
    forall₂_entryUnitCompat_trans_left (regradeCtx_forall₂ hv₁ hv₂ h₁₂)
      (regradeCtx_forall₂ hv₁ hv₃ (ctxUnitRel_trans h₁₂ h₂₃))
  have hp1323 : (regradeCtx Γ₁ Γ₃).Perm (regradeCtx Γ₂ Γ₃) :=
    (regradeCtx_perm hv₁ hv₃ (ctxUnitRel_trans h₁₂ h₂₃)).trans
      (regradeCtx_perm hv₂ hv₃ h₂₃).symm
  rw [Category.assoc, ← Category.assoc (ctxPermIso M (regradeCtx_perm hv₁ hv₂ h₁₂)).hom,
    ctxUnitAlignIso_perm_comm M (regradeCtx_perm hv₁ hv₂ h₁₂) hR12v hR13v hfa123
      (regradeCtx_forall₂ hv₂ hv₃ h₂₃) hp1323,
    ← Category.assoc, ← Category.assoc (ctxUnitAlignIso M _).hom,
    ctxUnitAlignIso_trans M (regradeCtx_forall₂ hv₁ hv₂ h₁₂) hfa123
      (regradeCtx_forall₂ hv₁ hv₃ (ctxUnitRel_trans h₁₂ h₂₃)),
    Category.assoc, ctxPermIso_trans M hp1323 (regradeCtx_perm hv₂ hv₃ h₂₃) hR13v.of_map]

lemma ctxUnitRel_head_compat {x : Var} {c₁ c₂ : ℤ} {A : Ty chip} {Γ₁ Γ₂ : Ctx chip}
    (hr : CtxUnitRel ((x, c₁, A) :: Γ₁) ((x, c₂, A) :: Γ₂)) :
    EntryUnitCompat (x, c₁, A) (x, c₂, A) :=
  ⟨rfl, rfl, (hr.2 x c₁ c₂ A A List.mem_cons_self List.mem_cons_self).2⟩

lemma ctxUnitCompatIso_cons (M : ChipModel.{u, w₁, w₂} chip)
    {x : Var} {c₁ c₂ : ℤ} {A : Ty chip} {Γ₁ Γ₂ : Ctx chip}
    (hv₁ : CtxValid ((x, c₁, A) :: Γ₁)) (hv₂ : CtxValid ((x, c₂, A) :: Γ₂))
    (hr : CtxUnitRel ((x, c₁, A) :: Γ₁) ((x, c₂, A) :: Γ₂)) :
    (ctxUnitCompatIso M hv₁ hv₂ hr).hom =
      (entryUnitIso M (ctxUnitRel_head_compat hr)).hom ⊗ₘ
      (ctxUnitCompatIso M (ctxValid_cons_iff.mp hv₁).2 (ctxValid_cons_iff.mp hv₂).2
        (ctxUnitRel_of_cons hr (ctxValid_cons_iff.mp hv₁).1 (ctxValid_cons_iff.mp hv₂).1)).hom := by
  have hx₁ := (ctxValid_cons_iff.mp hv₁).1
  have hx₂ := (ctxValid_cons_iff.mp hv₂).1
  have hv₁' := (ctxValid_cons_iff.mp hv₁).2
  have hv₂' := (ctxValid_cons_iff.mp hv₂).2
  have hr' := ctxUnitRel_of_cons hr hx₁ hx₂
  have hRegrade : regradeCtx ((x, c₁, A) :: Γ₁) ((x, c₂, A) :: Γ₂) =
      (x, c₂, A) :: regradeCtx Γ₁ Γ₂ := by
    simp only [regradeCtx, List.map_cons, regradeEntry_of_mem hv₂ List.mem_cons_self]
    congr 1
    apply List.map_congr_left
    rintro ⟨y, k, B⟩ hm
    rcases (hr'.1 y).mp ⟨k, B, hm⟩ with ⟨k', B', hm'⟩
    have hB : B = B' := (hr'.2 y k k' B B' hm hm').1
    subst hB
    rw [regradeEntry_of_mem hv₂ (List.mem_cons_of_mem _ hm'), regradeEntry_of_mem hv₂' hm']
  have hGen : ∀ (R : Ctx chip) (hR : R = (x, c₂, A) :: regradeCtx Γ₁ Γ₂)
      (hfa : List.Forall₂ EntryUnitCompat ((x, c₁, A) :: Γ₁) R)
      (hpR : R.Perm ((x, c₂, A) :: Γ₂)),
      (ctxUnitAlignIso M hfa).hom ≫ (ctxPermIso M hpR).hom =
        (entryUnitIso M (ctxUnitRel_head_compat hr)).hom ⊗ₘ
        ((ctxUnitAlignIso M (regradeCtx_forall₂ hv₁' hv₂' hr')).hom ≫
          (ctxPermIso M (regradeCtx_perm hv₁' hv₂' hr')).hom) := by
    rintro _ rfl hfa hpR
    rw [ctxUnitAlignIso_cons_hom, ctxPermIso_cons M (x, c₂, A) hpR,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  exact hGen (regradeCtx ((x, c₁, A) :: Γ₁) ((x, c₂, A) :: Γ₂)) hRegrade _ _

lemma ctxUnitCompatIso_append (M : ChipModel.{u, w₁, w₂} chip)
    {Γ₁ Δ₁ Γ₂ Δ₂ : Ctx chip}
    (hv₁ : CtxValid (Γ₁ ++ Δ₁)) (hv₂ : CtxValid (Γ₂ ++ Δ₂))
    (hrΓ : CtxUnitRel Γ₁ Γ₂) (hrΔ : CtxUnitRel Δ₁ Δ₂) :
    (ctxUnitCompatIso M hv₁ hv₂ (ctxUnitRel_append hrΓ hrΔ hv₂)).hom ≫
        (interpCtxAppendIso M Γ₂ Δ₂).hom =
      (interpCtxAppendIso M Γ₁ Δ₁).hom ≫
        ((ctxUnitCompatIso M (ctxValid_append_iff.mp hv₁).1
            (ctxValid_append_iff.mp hv₂).1 hrΓ).hom ⊗ₘ
          (ctxUnitCompatIso M (ctxValid_append_iff.mp hv₁).2.1
            (ctxValid_append_iff.mp hv₂).2.1 hrΔ).hom) := by
  have hvΓ₁ := (ctxValid_append_iff.mp hv₁).1
  have hvΔ₁ := (ctxValid_append_iff.mp hv₁).2.1
  have hvΓ₂ := (ctxValid_append_iff.mp hv₂).1
  have hvΔ₂ := (ctxValid_append_iff.mp hv₂).2.1
  have hRegrade : regradeCtx (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂) =
      regradeCtx Γ₁ Γ₂ ++ regradeCtx Δ₁ Δ₂ := by
    simp only [regradeCtx, List.map_append]
    congr 1
    · apply List.map_congr_left
      rintro ⟨y, k, B⟩ hm
      rcases (hrΓ.1 y).mp ⟨k, B, hm⟩ with ⟨k', B', hm'⟩
      have hB := (hrΓ.2 y k k' B B' hm hm').1; subst hB
      rw [regradeEntry_of_mem hv₂ (List.mem_append_left _ hm'), regradeEntry_of_mem hvΓ₂ hm']
    · apply List.map_congr_left
      rintro ⟨y, k, B⟩ hm
      rcases (hrΔ.1 y).mp ⟨k, B, hm⟩ with ⟨k', B', hm'⟩
      have hB := (hrΔ.2 y k k' B B' hm hm').1; subst hB
      rw [regradeEntry_of_mem hv₂ (List.mem_append_right _ hm'), regradeEntry_of_mem hvΔ₂ hm']
  have hnd : (regradeCtx Γ₁ Γ₂ ++ regradeCtx Δ₁ Δ₂).Nodup := by
    have hvR : CtxValid (regradeCtx (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂)) := by
      rw [ctxValid_iff_nodup, ctxVars_regradeCtx]; exact hv₁
    rw [hRegrade] at hvR; exact hvR.of_map
  have hGen : ∀ (R : Ctx chip) (hR : R = regradeCtx Γ₁ Γ₂ ++ regradeCtx Δ₁ Δ₂)
      (hfa : List.Forall₂ EntryUnitCompat (Γ₁ ++ Δ₁) R)
      (hpR : R.Perm (Γ₂ ++ Δ₂)),
      ((ctxUnitAlignIso M hfa).hom ≫ (ctxPermIso M hpR).hom) ≫ (interpCtxAppendIso M Γ₂ Δ₂).hom =
        (interpCtxAppendIso M Γ₁ Δ₁).hom ≫
          (((ctxUnitAlignIso M (regradeCtx_forall₂ hvΓ₁ hvΓ₂ hrΓ)).hom ≫
              (ctxPermIso M (regradeCtx_perm hvΓ₁ hvΓ₂ hrΓ)).hom) ⊗ₘ
            ((ctxUnitAlignIso M (regradeCtx_forall₂ hvΔ₁ hvΔ₂ hrΔ)).hom ≫
              (ctxPermIso M (regradeCtx_perm hvΔ₁ hvΔ₂ hrΔ)).hom)) := by
    rintro _ rfl hfa hpR
    rw [Category.assoc,
      ctxPermIso_append M (regradeCtx_perm hvΓ₁ hvΓ₂ hrΓ) (regradeCtx_perm hvΔ₁ hvΔ₂ hrΔ) hnd,
      ← Category.assoc,
      ctxUnitAlignIso_append M (regradeCtx_forall₂ hvΓ₁ hvΓ₂ hrΓ)
        (regradeCtx_forall₂ hvΔ₁ hvΔ₂ hrΔ),
      Category.assoc, tensorHom_comp_tensorHom]
  exact hGen (regradeCtx (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂)) hRegrade _ _

lemma ctxUnitCompatIso_shift (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ)
    {Γ₁ Γ₂ : Ctx chip} (hv₁ : CtxValid Γ₁) (hv₂ : CtxValid Γ₂) (hr : CtxUnitRel Γ₁ Γ₂) :
    (ctxUnitCompatIso M ((ctxValid_shiftCtx_iff d Γ₁).mpr hv₁)
        ((ctxValid_shiftCtx_iff d Γ₂).mpr hv₂) (ctxUnitRel_shift d hr)).hom ≫
        (ctxShiftIso M d Γ₂).hom =
      (ctxShiftIso M d Γ₁).hom ≫ (M.act d).map (ctxUnitCompatIso M hv₁ hv₂ hr).hom := by
  have hv₂' : CtxValid (shiftCtx d Γ₂) := (ctxValid_shiftCtx_iff d Γ₂).mpr hv₂
  have hRegrade : regradeCtx (shiftCtx d Γ₁) (shiftCtx d Γ₂) = shiftCtx d (regradeCtx Γ₁ Γ₂) := by
    have hstep : ∀ (Γ : Ctx chip), (∀ e ∈ Γ, e ∈ Γ₁) →
        regradeCtx (shiftCtx d Γ) (shiftCtx d Γ₂) = shiftCtx d (regradeCtx Γ Γ₂) := by
      intro Γ hsub
      induction Γ with
      | nil => rfl
      | cons e Γ ih =>
        rcases e with ⟨y, k, B⟩
        have hm : (y, k, B) ∈ Γ₁ := hsub _ List.mem_cons_self
        rcases (hr.1 y).mp ⟨k, B, hm⟩ with ⟨k', B', hm'⟩
        have hB := (hr.2 y k k' B B' hm hm').1; subst hB
        simp only [shiftCtx_cons, regradeCtx, List.map_cons]
        rw [regradeEntry_of_mem hv₂' (List.mem_map.mpr ⟨(y, k', B), hm', rfl⟩),
          regradeEntry_of_mem hv₂ hm', shiftCtx_cons]
        exact congrArg _ (ih fun e' he' ↦ hsub e' (List.mem_cons_of_mem _ he'))
    exact hstep Γ₁ fun _ h ↦ h
  have hnd : (regradeCtx Γ₁ Γ₂).Nodup := by
    have hvR : CtxValid (regradeCtx Γ₁ Γ₂) := by
      rw [ctxValid_iff_nodup, ctxVars_regradeCtx]; exact hv₁
    exact hvR.of_map
  have hGen : ∀ (R : Ctx chip) (hR : R = shiftCtx d (regradeCtx Γ₁ Γ₂))
      (hfa : List.Forall₂ EntryUnitCompat (shiftCtx d Γ₁) R)
      (hpR : R.Perm (shiftCtx d Γ₂)),
      ((ctxUnitAlignIso M hfa).hom ≫ (ctxPermIso M hpR).hom) ≫ (ctxShiftIso M d Γ₂).hom =
        (ctxShiftIso M d Γ₁).hom ≫
          (M.act d).map ((ctxUnitAlignIso M (regradeCtx_forall₂ hv₁ hv₂ hr)).hom ≫
            (ctxPermIso M (regradeCtx_perm hv₁ hv₂ hr)).hom) := by
    rintro _ rfl hfa hpR
    rw [Category.assoc, ctxPermIso_shift M d (regradeCtx_perm hv₁ hv₂ hr) hnd,
      ← Category.assoc, ctxUnitAlignIso_shift M d (regradeCtx_forall₂ hv₁ hv₂ hr),
      Category.assoc, ← (M.act d).map_comp]
  exact hGen (regradeCtx (shiftCtx d Γ₁) (shiftCtx d Γ₂)) hRegrade _ _

lemma ctxUnitCompatIso_concat (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ {n : ℕ} {Γs₁ Γs₂ : Fin n → Ctx chip}
      (hv₁ : CtxValid (concatCtx Γs₁)) (hv₂ : CtxValid (concatCtx Γs₂))
      (hvs₁ : ∀ i, CtxValid (Γs₁ i)) (hvs₂ : ∀ i, CtxValid (Γs₂ i))
      (hrs : ∀ i, CtxUnitRel (Γs₁ i) (Γs₂ i)),
      (ctxUnitCompatIso M hv₁ hv₂ (ctxUnitRel_concatCtx hrs hv₂)).hom ≫
          (ctxConcatIso M Γs₂).hom =
        (ctxConcatIso M Γs₁).hom ≫
          tensorHomFn (fun i ↦ (ctxUnitCompatIso M (hvs₁ i) (hvs₂ i) (hrs i)).hom)
  | 0, _, _, hv₁, _, _, _, _ => by
    rw [ctxConcatIso_zero_hom, ctxConcatIso_zero_hom, tensorHomFn_zero]
    change (ctxUnitCompatIso M hv₁ hv₁ (ctxUnitRel_refl [] hv₁)).hom ≫ 𝟙 (𝟙_ M.Obj) =
      𝟙 (𝟙_ M.Obj) ≫ 𝟙 (𝟙_ M.Obj)
    rw [ctxUnitCompatIso_refl]
    rfl
  | 1, Γs₁, Γs₂, hv₁, hv₂, hvs₁, hvs₂, hrs => by
    have hΓ₁ : concatCtx Γs₁ = Γs₁ 0 := concatCtx_one Γs₁
    have hΓ₂ : concatCtx Γs₂ = Γs₂ 0 := concatCtx_one Γs₂
    rw [ctxConcatIso_one_hom, ctxConcatIso_one_hom, tensorHomFn_one]
    have hGen : ∀ (X₁ X₂ : Ctx chip) (h₁ : X₁ = Γs₁ 0) (h₂ : X₂ = Γs₂ 0)
        (hvX₁ : CtxValid X₁) (hvX₂ : CtxValid X₂) (hrX : CtxUnitRel X₁ X₂),
        (ctxUnitCompatIso M hvX₁ hvX₂ hrX).hom ≫ eqToHom (congrArg (interpCtx M) h₂) =
          eqToHom (congrArg (interpCtx M) h₁) ≫
            (ctxUnitCompatIso M (hvs₁ 0) (hvs₂ 0) (hrs 0)).hom := by
      rintro _ _ rfl rfl _ _ _; simp
    exact hGen _ _ hΓ₁ hΓ₂ hv₁ hv₂ _
  | _ + 2, Γs₁, Γs₂, hv₁, hv₂, hvs₁, hvs₂, hrs => by
    have hv₁' : CtxValid (Γs₁ 0 ++ concatCtx fun i ↦ Γs₁ i.succ) := by
      rwa [← concatCtx_succ]
    have hv₂' : CtxValid (Γs₂ 0 ++ concatCtx fun i ↦ Γs₂ i.succ) := by
      rwa [← concatCtx_succ]
    have ih := ctxUnitCompatIso_concat M
      (ctxValid_append_iff.mp hv₁').2.1 (ctxValid_append_iff.mp hv₂').2.1
      (fun i ↦ hvs₁ i.succ) (fun i ↦ hvs₂ i.succ) (fun i ↦ hrs i.succ)
    rw [ctxConcatIso_succ₂_hom, ctxConcatIso_succ₂_hom, tensorHomFn_succ₂]
    have hrApp : CtxUnitRel (Γs₁ 0 ++ concatCtx fun i ↦ Γs₁ i.succ)
        (Γs₂ 0 ++ concatCtx fun i ↦ Γs₂ i.succ) :=
      ctxUnitRel_append (hrs 0)
        (ctxUnitRel_concatCtx (fun i ↦ hrs i.succ) (ctxValid_append_iff.mp hv₂').2.1) hv₂'
    have hEq : (ctxUnitCompatIso M hv₁ hv₂ (ctxUnitRel_concatCtx hrs hv₂)).hom ≫
        eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs₂)) =
        eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs₁)) ≫
        (ctxUnitCompatIso M hv₁' hv₂' hrApp).hom := by
      have hGen : ∀ (X₁ X₂ : Ctx chip) (h₁ : X₁ = Γs₁ 0 ++ concatCtx fun i ↦ Γs₁ i.succ)
          (h₂ : X₂ = Γs₂ 0 ++ concatCtx fun i ↦ Γs₂ i.succ)
          (hvX₁ : CtxValid X₁) (hvX₂ : CtxValid X₂) (hrX : CtxUnitRel X₁ X₂),
          (ctxUnitCompatIso M hvX₁ hvX₂ hrX).hom ≫ eqToHom (congrArg (interpCtx M) h₂) =
            eqToHom (congrArg (interpCtx M) h₁) ≫
              (ctxUnitCompatIso M hv₁' hv₂' hrApp).hom := by
        rintro _ _ rfl rfl _ _ _; simp
      exact hGen _ _ (concatCtx_succ Γs₁) (concatCtx_succ Γs₂) hv₁ hv₂ _
    calc (ctxUnitCompatIso M hv₁ hv₂ (ctxUnitRel_concatCtx hrs hv₂)).hom ≫
          eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs₂)) ≫
          (interpCtxAppendIso M (Γs₂ 0) (concatCtx fun i ↦ Γs₂ i.succ)).hom ≫
          (interpCtx M (Γs₂ 0) ◁ (ctxConcatIso M fun i ↦ Γs₂ i.succ).hom)
        = eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs₁)) ≫
          ((ctxUnitCompatIso M hv₁' hv₂' _).hom ≫
            (interpCtxAppendIso M (Γs₂ 0) (concatCtx fun i ↦ Γs₂ i.succ)).hom) ≫
          (interpCtx M (Γs₂ 0) ◁ (ctxConcatIso M fun i ↦ Γs₂ i.succ).hom) := by
          rw [← Category.assoc, hEq]; simp only [Category.assoc]
      _ = eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs₁)) ≫
          (interpCtxAppendIso M (Γs₁ 0) (concatCtx fun i ↦ Γs₁ i.succ)).hom ≫
          ((ctxUnitCompatIso M (hvs₁ 0) (hvs₂ 0) (hrs 0)).hom ⊗ₘ
            ((ctxUnitCompatIso M (ctxValid_append_iff.mp hv₁').2.1
                (ctxValid_append_iff.mp hv₂').2.1 _).hom ≫
              (ctxConcatIso M fun i ↦ Γs₂ i.succ).hom)) := by
          rw [ctxUnitCompatIso_append M hv₁' hv₂' (hrs 0) _, Category.assoc, ← id_tensorHom,
            tensorHom_comp_tensorHom, Category.comp_id]
      _ = (eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs₁)) ≫
            (interpCtxAppendIso M (Γs₁ 0) (concatCtx fun i ↦ Γs₁ i.succ)).hom ≫
            (interpCtx M (Γs₁ 0) ◁ (ctxConcatIso M fun i ↦ Γs₁ i.succ).hom)) ≫
          ((ctxUnitCompatIso M (hvs₁ 0) (hvs₂ 0) (hrs 0)).hom ⊗ₘ
            tensorHomFn fun i ↦
              (ctxUnitCompatIso M (hvs₁ i.succ) (hvs₂ i.succ) (hrs i.succ)).hom) := by
          rw [ih, ← Category.id_comp (ctxUnitCompatIso M (hvs₁ 0) (hvs₂ 0) (hrs 0)).hom,
            ← tensorHom_comp_tensorHom, id_tensorHom]
          simp only [Category.assoc, Category.id_comp]

lemma ctxUnitCompatIso_unit_hom (M : ChipModel.{u, w₁, w₂} chip)
    {Γ₁ Γ₂ : Ctx chip} (hv₁ : CtxValid Γ₁) (hv₂ : CtxValid Γ₂) (hr : CtxUnitRel Γ₁ Γ₂)
    (h₁ : ∀ e ∈ Γ₁, IsUnitLike e.2.2) (h₂ : ∀ e ∈ Γ₂, IsUnitLike e.2.2) :
    (ctxUnitCompatIso M hv₁ hv₂ hr).hom ≫ (ctxUnitIso M Γ₂ h₂).hom = (ctxUnitIso M Γ₁ h₁).hom := by
  have hvR : CtxValid (regradeCtx Γ₁ Γ₂) := by
    rw [ctxValid_iff_nodup, ctxVars_regradeCtx]; exact hv₁
  have hR : ∀ e ∈ regradeCtx Γ₁ Γ₂, IsUnitLike e.2.2 := fun e he ↦
    h₂ e ((regradeCtx_perm hv₁ hv₂ hr).mem_iff.mp he)
  dsimp only [ctxUnitCompatIso, Iso.trans_hom]
  rw [Category.assoc, ctxUnitIso_perm M (regradeCtx_perm hv₁ hv₂ hr) hvR.of_map hR h₂,
    ctxUnitAlignIso_unit_hom M (regradeCtx_forall₂ hv₁ hv₂ hr) h₁ hR]

end Papers.arxiv_2510_03130
