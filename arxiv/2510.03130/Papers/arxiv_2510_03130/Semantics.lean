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

public import Papers.arxiv_2510_03130.SemanticsCoherence
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Denotational Semantics of Typing Judgements and Routing Lemmas

This module defines the derivation-independent denotational interpretation `interp` of typing
judgements `HasType chip Γ t A` in any quantum-chip model `M : ChipModel chip`, establishes its
constructor equations (`main.tex:380-423`) and equivariance under context permutations and variable
renamings, and proves reusable monoidal routing lemmas used by substitution soundness
(`SubstSoundness.lean`) and judgemental-equality soundness (`Soundness.lean`).

## Main definitions

- `interp`: derivation-independent morphism `interpCtx M Γ ⟶ interpTy M A` for `HasType chip Γ t A`.

## Main results

- `interp_eq_of_deriv`: `interp M h = interpDeriv M D` for any derivation `D`.
- `interp_perm`, `interp_rename`: equivariance of `interp` under context permutations and renamings.
- `interp_var`, `interp_unit`, `interp_letUnit`, `interp_gate`, `interp_pair`, `interp_letPair`,
  `interp_box`, `interp_letBox`: denotational equations for all typing rules (`main.tex:380-423`).
- `subst_shift_prefix_hom`, `subst_append_left_hom`, `subst_append_right_hom`, `subst_cons_hom`,
  `subst_shift_left_step`, `subst_append_right_step`: monoidal prefix-routing lemmas.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u w₁ w₂

variable {chip : QuantumChip.{u}}

/-- Every valid context has no duplicate entries. -/
lemma ctxValid_nodup {Γ : Ctx chip} (hv : CtxValid Γ) : Γ.Nodup :=
  List.Nodup.of_map Prod.fst hv

/-! ### Derivation-independent interpretation `[[Γ ⊢ t : A]]` -/

/-- Denotational interpretation `[[Γ ⊢ t : A]] : [[Γ]] ⟶ [[A]]` of a typing judgement in a
quantum-chip model `M`, independent of the choice of derivation (`main.tex:380-423`). -/
noncomputable def interp (M : ChipModel.{u, w₁, w₂} chip)
    {Γ : Ctx chip} {t : Term chip} {A : Ty chip}
    (h : HasType chip Γ t A) : interpCtx M Γ ⟶ interpTy M A :=
  interpDeriv M (Classical.choice h)

/-- `interp` agrees with `interpDeriv` on any concrete derivation `D`. -/
theorem interp_eq_of_deriv (M : ChipModel.{u, w₁, w₂} chip)
    {Γ : Ctx chip} {t : Term chip} {A : Ty chip}
    (D : Deriv chip Γ t A) (h : HasType chip Γ t A) :
    interp M h = interpDeriv M D :=
  interpDeriv_coherence M (Classical.choice h) D

/-- Transport of `interp` along context and term equalities. -/
lemma interp_cast (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Γ' : Ctx chip} {t t' : Term chip} {A : Ty chip}
    (hΓ : Γ = Γ') (ht : t = t') (h : HasType chip Γ t A) (h' : HasType chip Γ' t' A) :
    interp M h' = eqToHom (congrArg (interpCtx M) hΓ.symm) ≫ interp M h := by
  subst hΓ; subst ht; simp

/-- Equivariance of `interp` under arbitrary context permutations. -/
theorem interp_perm (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Δ : Ctx chip} {t : Term chip} {A : Ty chip}
    (hp : Γ.Perm Δ) (hΓ : HasType chip Γ t A) (hΔ : HasType chip Δ t A) :
    interp M hΓ = (ctxPermIso M hp).hom ≫ interp M hΔ := by
  rcases hΓ with ⟨DΓ⟩
  rcases hΔ with ⟨DΔ⟩
  rw [interp_eq_of_deriv M DΓ ⟨DΓ⟩, interp_eq_of_deriv M DΔ ⟨DΔ⟩,
    interpDeriv_coherence_general M DΓ DΔ (ctxUnitRel_of_perm hp DΓ.ctxValid),
    ctxUnitCompatIso_of_perm M DΓ.ctxValid DΔ.ctxValid hp]

/-- Equivariance of `interp` under bijective variable renamings. -/
theorem interp_rename (M : ChipModel.{u, w₁, w₂} chip) (σ : Equiv.Perm Var)
    {Γ : Ctx chip} {t : Term chip} {A : Ty chip}
    (h : HasType chip Γ t A) (h' : HasType chip (renameCtx σ Γ) (Term.rename σ t) A) :
    interp M h' = eqToHom (interpCtx_renameCtx M σ Γ) ≫ interp M h := by
  rcases h with ⟨D⟩
  rw [interp_eq_of_deriv M (renameDeriv σ D) h', interp_eq_of_deriv M D ⟨D⟩,
    interpDeriv_renameDeriv]

/-- Every well-typed term of a unit-like type denotes the canonical unit isomorphism. -/
theorem interp_unitLike (M : ChipModel.{u, w₁, w₂} chip)
    {Γ : Ctx chip} {t : Term chip} {A : Ty chip}
    (h : HasType chip Γ t A) (hU : IsUnitLike A) :
    interp M h =
      (ctxUnitIso M Γ (h.elim fun D ↦ D.ctxUnitLike hU)).hom ≫ (unitIso M A hU).inv := by
  rcases h with ⟨D⟩
  rw [interp_eq_of_deriv M D ⟨D⟩]
  exact unitLike_interpDeriv M D hU

/-! ### Denotational equations for typing rules (`main.tex:380-423`) -/

theorem interp_var (M : ChipModel.{u, w₁, w₂} chip) (x : Var) (A : Ty chip)
    (h : HasType chip [(x, 0, A)] (.fvar x) A) :
    interp M h = (ρ_ ((M.act 0).obj (interpTy M A))).hom ≫ M.actUnit.inv.app (interpTy M A) := by
  rw [interp_eq_of_deriv M (Deriv.var x A) h, interpDeriv_var]

theorem interp_unit (M : ChipModel.{u, w₁, w₂} chip) (h : HasType chip [] .unit .unit) :
    interp M h = 𝟙 (𝟙_ M.Obj) := by
  rw [interp_eq_of_deriv M Deriv.unit h, interpDeriv_unit]

theorem interp_letUnit (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Δ : Ctx chip} {s t : Term chip} {A : Ty chip} (d : ℤ)
    (hs : HasType chip Γ s .unit) (ht : HasType chip Δ t A)
    (hv : CtxValid (shiftCtx d Γ ++ Δ))
    (h : HasType chip (shiftCtx d Γ ++ Δ) (.letUnit s t) A) :
    interp M h =
      (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom ≫
        (((ctxShiftIso M d Γ).hom ≫ (M.act d).map (interp M hs) ≫
          Functor.OplaxMonoidal.η (M.act d)) ▷ interpCtx M Δ) ≫
        (λ_ (interpCtx M Δ)).hom ≫ interp M ht := by
  rcases hs with ⟨Ds⟩
  rcases ht with ⟨Dt⟩
  rw [interp_eq_of_deriv M (Deriv.letUnit d Ds Dt hv) h, interpDeriv_letUnit,
    interp_eq_of_deriv M Ds ⟨Ds⟩, interp_eq_of_deriv M Dt ⟨Dt⟩]

theorem interp_gate (M : ChipModel.{u, w₁, w₂} chip) (g : chip.G)
    (Γs : Fin (chip.arity g) → Ctx chip) (ts : Fin (chip.arity g) → Term chip)
    (hs : ∀ i, HasType chip (Γs i) (ts i) (.qubit (chip.qubits g i)))
    (hv : CtxValid (concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Γs i)))
    (h : HasType chip (concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Γs i))
      (.gate g ts) (gateOutTy g)) :
    interp M h =
      let d : ℤ := -(chip.duration g : ℤ)
      (ctxConcatIso M (fun i ↦ shiftCtx d (Γs i))).hom ≫
        tensorHomFn (fun i ↦ (ctxShiftIso M d (Γs i)).hom ≫
          (M.act d).map (interp M (hs i))) ≫
        (tensorObjFnIso (M.act d)
          (fun i ↦ Iso.refl ((M.act d).obj (M.interpQubit (chip.qubits g i))))).inv ≫
        M.interpGate g ≫
        eqToHom (interpTy_gateOutTy M g).symm := by
  let Ds : ∀ i, Deriv chip (Γs i) (ts i) (.qubit (chip.qubits g i)) :=
    fun i ↦ Classical.choice (hs i)
  rw [interp_eq_of_deriv M (Deriv.gate g Γs ts Ds hv) h, interpDeriv_gate]
  have hDs : (fun i ↦ (ctxShiftIso M (-(chip.duration g : ℤ)) (Γs i)).hom ≫
        (M.act (-(chip.duration g : ℤ))).map (interpDeriv M (Ds i))) =
      (fun i ↦ (ctxShiftIso M (-(chip.duration g : ℤ)) (Γs i)).hom ≫
        (M.act (-(chip.duration g : ℤ))).map (interp M (hs i))) := by
    funext i; rw [interp_eq_of_deriv M (Ds i) (hs i)]
  dsimp only
  rw [hDs]

theorem interp_pair (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Δ : Ctx chip} {s t : Term chip} {A B : Ty chip}
    (hs : HasType chip Γ s A) (ht : HasType chip Δ t B) (hv : CtxValid (Γ ++ Δ))
    (h : HasType chip (Γ ++ Δ) (.pair s t) (.tensor A B)) :
    interp M h =
      (interpCtxAppendIso M Γ Δ).hom ≫ (interp M hs ⊗ₘ interp M ht) := by
  rcases hs with ⟨Ds⟩
  rcases ht with ⟨Dt⟩
  rw [interp_eq_of_deriv M (Deriv.pair Ds Dt hv) h, interpDeriv_pair,
    interp_eq_of_deriv M Ds ⟨Ds⟩, interp_eq_of_deriv M Dt ⟨Dt⟩]

theorem interp_letPair (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Δ : Ctx chip} {s t : Term chip} {A B C : Ty chip}
    (d : ℤ) (x y : Var) (hxy : x ≠ y) (hx : x ∉ Term.fvSet t) (hy : y ∉ Term.fvSet t)
    (hxΔ : x ∉ ctxVars Δ) (hyΔ : y ∉ ctxVars Δ)
    (hs : HasType chip Γ s (.tensor A B))
    (ht : HasType chip ((x, d, A) :: (y, d, B) :: Δ) (Term.open2 t (.fvar x) (.fvar y)) C)
    (hv : CtxValid (shiftCtx d Γ ++ Δ))
    (h : HasType chip (shiftCtx d Γ ++ Δ) (.letPair s t) C) :
    interp M h =
      (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom ≫
        (((ctxShiftIso M d Γ).hom ≫ (M.act d).map (interp M hs) ≫
          Functor.OplaxMonoidal.δ (M.act d) (interpTy M A) (interpTy M B)) ▷ interpCtx M Δ) ≫
        (α_ ((M.act d).obj (interpTy M A)) ((M.act d).obj (interpTy M B)) (interpCtx M Δ)).hom ≫
        interp M ht := by
  rcases hs with ⟨Ds⟩
  rcases ht with ⟨Dt⟩
  rw [interp_eq_of_deriv M (Deriv.letPair d x y hxy hx hy hxΔ hyΔ Ds Dt hv) h, interpDeriv_letPair,
    interp_eq_of_deriv M Ds ⟨Ds⟩, interp_eq_of_deriv M Dt ⟨Dt⟩]

theorem interp_box (M : ChipModel.{u, w₁, w₂} chip)
    {Γ : Ctx chip} {t : Term chip} {A : Ty chip} (d : ℤ)
    (ht : HasType chip Γ t A) (h : HasType chip (shiftCtx d Γ) (.box d t) (.box d A)) :
    interp M h = (ctxShiftIso M d Γ).hom ≫ (M.act d).map (interp M ht) := by
  rcases ht with ⟨Dt⟩
  rw [interp_eq_of_deriv M (Deriv.box d Dt) h, interpDeriv_box, interp_eq_of_deriv M Dt ⟨Dt⟩]

theorem interp_letBox (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Δ : Ctx chip} {s t : Term chip} {A B : Ty chip}
    (d e : ℤ) (x : Var) (hx : x ∉ Term.fvSet t) (hxΔ : x ∉ ctxVars Δ)
    (hs : HasType chip Γ s (.box d A))
    (ht : HasType chip ((x, e, A) :: Δ) (Term.open1 t (.fvar x)) B)
    (hv : CtxValid (shiftCtx (e - d) Γ ++ Δ))
    (h : HasType chip (shiftCtx (e - d) Γ ++ Δ) (.letBox d s t) B) :
    interp M h =
      (interpCtxAppendIso M (shiftCtx (e - d) Γ) Δ).hom ≫
        (((ctxShiftIso M (e - d) Γ).hom ≫ (M.act (e - d)).map (interp M hs) ≫
          (M.actMulEq (sub_add_cancel e d)).hom.app (interpTy M A)) ▷ interpCtx M Δ) ≫
        interp M ht := by
  rcases hs with ⟨Ds⟩
  rcases ht with ⟨Dt⟩
  rw [interp_eq_of_deriv M (Deriv.letBox d e x hx hxΔ Ds Dt hv) h, interpDeriv_letBox,
    interp_eq_of_deriv M Ds ⟨Ds⟩, interp_eq_of_deriv M Dt ⟨Dt⟩]

/-! ### Monoidal routing lemmas for substitution and commuting conversions -/

/-- For a singleton prefix `[(x, d, A)]`, `interpCtxAppendIso.inv` reduces to the right unitor. -/
lemma interpCtxAppendIso_singleton_inv (M : ChipModel.{u, w₁, w₂} chip)
    (x : Var) (d : ℤ) (A : Ty chip) (Δ : Ctx chip) :
    (interpCtxAppendIso M [(x, d, A)] Δ).inv =
      (ρ_ ((M.act d).obj (interpTy M A))).hom ▷ interpCtx M Δ := by
  apply (cancel_epi (interpCtxAppendIso M [(x, d, A)] Δ).hom).mp
  rw [Iso.hom_inv_id, interpCtxAppendIso_cons_hom, interpCtxAppendIso_nil_hom]
  symm
  change (((M.act d).obj (interpTy M A) ◁ (λ_ (interpCtx M Δ)).inv) ≫
      (α_ ((M.act d).obj (interpTy M A)) (𝟙_ M.Obj) (interpCtx M Δ)).inv) ≫
    ((ρ_ ((M.act d).obj (interpTy M A))).hom ▷ interpCtx M Δ) =
    𝟙 ((M.act d).obj (interpTy M A) ⊗ interpCtx M Δ)
  rw [Category.assoc, ← MonoidalCategory.triangle_assoc_comp_right_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight,
    Iso.inv_hom_id, MonoidalCategory.id_whiskerRight]

/-- Pushing a shifted substitution morphism past `ctxShiftIso M d'`. -/
lemma subst_shift_prefix_hom (M : ChipModel.{u, w₁, w₂} chip)
    (d' e : ℤ) (x : Var) (A : Ty chip)
    (Γ Δ' : Ctx chip) (f : interpCtx M Γ ⟶ interpTy M A) :
    eqToHom (show interpCtx M (shiftCtx (d' + e) Γ ++ shiftCtx d' Δ') =
        interpCtx M (shiftCtx d' (shiftCtx e Γ ++ Δ')) from by
          rw [shiftCtx_append, shiftCtx_add]) ≫
      (ctxShiftIso M d' (shiftCtx e Γ ++ Δ')).hom ≫
      (M.act d').map ((interpCtxAppendIso M (shiftCtx e Γ) Δ').hom ≫
        (((ctxShiftIso M e Γ).hom ≫ (M.act e).map f) ▷ interpCtx M Δ')) =
    (interpCtxAppendIso M (shiftCtx (d' + e) Γ) (shiftCtx d' Δ')).hom ≫
      (((ctxShiftIso M (d' + e) Γ).hom ≫ (M.act (d' + e)).map f) ▷ interpCtx M (shiftCtx d' Δ')) ≫
      eqToHom (congrArg (interpCtx M) (shiftCtx_cons d' x e A Δ').symm) ≫
      (ctxShiftIso M d' ((x, e, A) :: Δ')).hom := by
  have hShift : eqToHom (congrArg (interpCtx M) (shiftCtx_add d' e Γ).symm) ≫
      (ctxShiftIso M d' (shiftCtx e Γ)).hom ≫
      (M.act d').map (ctxShiftIso M e Γ).hom ≫
      (M.act d').map ((M.act e).map f) =
      (ctxShiftIso M (d' + e) Γ).hom ≫ (M.act (d' + e)).map f ≫
      (M.actMul d' e).inv.app (interpTy M A) := by
    have hnat : (M.act d').map ((M.act e).map f) ≫ (M.actMul d' e).hom.app (interpTy M A) =
        (M.actMul d' e).hom.app (interpCtx M Γ) ≫ (M.act (d' + e)).map f :=
      (M.actMul d' e).hom.naturality f
    have hnat' : (M.act d').map ((M.act e).map f) =
        (M.actMul d' e).hom.app (interpCtx M Γ) ≫ (M.act (d' + e)).map f ≫
          (M.actMul d' e).inv.app (interpTy M A) := by
      apply (cancel_mono ((M.actMul d' e).hom.app (interpTy M A))).mp
      simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, hnat]
    rw [hnat']
    calc eqToHom (congrArg (interpCtx M) (shiftCtx_add d' e Γ).symm) ≫
          (ctxShiftIso M d' (shiftCtx e Γ)).hom ≫
          (M.act d').map (ctxShiftIso M e Γ).hom ≫
          (M.actMul d' e).hom.app (interpCtx M Γ) ≫ (M.act (d' + e)).map f ≫
          (M.actMul d' e).inv.app (interpTy M A)
        = (eqToHom (congrArg (interpCtx M) (shiftCtx_add d' e Γ).symm) ≫
            (ctxShiftIso M d' (shiftCtx e Γ)).hom ≫
            (M.act d').map (ctxShiftIso M e Γ).hom ≫
            (M.actMul d' e).hom.app (interpCtx M Γ)) ≫
          (M.act (d' + e)).map f ≫ (M.actMul d' e).inv.app (interpTy M A) := by
          simp only [Category.assoc]
      _ = (ctxShiftIso M (d' + e) Γ).hom ≫ (M.act (d' + e)).map f ≫
          (M.actMul d' e).inv.app (interpTy M A) := by
          rw [ctxShiftIso_add]
  have hApp : eqToHom (show interpCtx M (shiftCtx (d' + e) Γ ++ shiftCtx d' Δ') =
        interpCtx M (shiftCtx d' (shiftCtx e Γ) ++ shiftCtx d' Δ') from by rw [shiftCtx_add]) ≫
      (interpCtxAppendIso M (shiftCtx d' (shiftCtx e Γ)) (shiftCtx d' Δ')).hom =
      (interpCtxAppendIso M (shiftCtx (d' + e) Γ) (shiftCtx d' Δ')).hom ≫
      (eqToHom (congrArg (interpCtx M) (shiftCtx_add d' e Γ).symm) ▷
        interpCtx M (shiftCtx d' Δ')) := by
    have hGen : ∀ (X : Ctx chip) (hX : X = shiftCtx d' (shiftCtx e Γ)),
        eqToHom (show interpCtx M (X ++ shiftCtx d' Δ') =
            interpCtx M (shiftCtx d' (shiftCtx e Γ) ++ shiftCtx d' Δ') from by rw [hX]) ≫
          (interpCtxAppendIso M (shiftCtx d' (shiftCtx e Γ)) (shiftCtx d' Δ')).hom =
        (interpCtxAppendIso M X (shiftCtx d' Δ')).hom ≫
          (eqToHom (congrArg (interpCtx M) hX) ▷ interpCtx M (shiftCtx d' Δ')) := by
      rintro _ rfl; simp
    exact hGen _ (shiftCtx_add d' e Γ).symm
  rw [(M.act d').map_comp, ← Category.assoc (ctxShiftIso M d' _).hom,
    ← ctxShiftIso_append M d' (shiftCtx e Γ) Δ']
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [← Functor.LaxMonoidal.μ_natural_left, ← Category.assoc, ← Category.assoc, hApp]
  have hCons : eqToHom (congrArg (interpCtx M) (shiftCtx_cons d' x e A Δ').symm) ≫
      (ctxShiftIso M d' ((x, e, A) :: Δ')).hom =
      ((M.actMul d' e).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M d' Δ').hom) ≫
      Functor.LaxMonoidal.μ (M.act d') ((M.act e).obj (interpTy M A)) (interpCtx M Δ') := by
    rw [ctxShiftIso_cons_hom]; exact Category.id_comp _
  rw [hCons]
  simp only [Category.assoc]
  congr 1
  rw [← Category.assoc, ← Category.assoc, ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
    (M.act d').map_comp, Category.assoc (eqToHom _), hShift]
  rw [← Category.assoc (_ ▷ _), ← tensorHom_id, tensorHom_comp_tensorHom,
    Category.id_comp, Category.assoc]

/-- Routing a prefix morphism `ψ` into the left factor of an appended context. -/
lemma subst_append_left_hom (M : ChipModel.{u, w₁, w₂} chip)
    (Θ Γ₁' Δ₁ : Ctx chip) (x : Var) (d : ℤ) (A : Ty chip)
    (ψ : interpCtx M Θ ⟶ (M.act d).obj (interpTy M A)) :
    eqToHom (congrArg (interpCtx M) (List.append_assoc Θ Γ₁' Δ₁).symm) ≫
      (interpCtxAppendIso M (Θ ++ Γ₁') Δ₁).hom ≫
      (((interpCtxAppendIso M Θ Γ₁').hom ≫ (ψ ▷ interpCtx M Γ₁')) ▷ interpCtx M Δ₁) =
    (interpCtxAppendIso M Θ (Γ₁' ++ Δ₁)).hom ≫
      (ψ ▷ interpCtx M (Γ₁' ++ Δ₁)) ≫
      (interpCtxAppendIso M ((x, d, A) :: Γ₁') Δ₁).hom := by
  have hass : eqToHom (congrArg (interpCtx M) (List.append_assoc Θ Γ₁' Δ₁).symm) ≫
      (interpCtxAppendIso M (Θ ++ Γ₁') Δ₁).hom ≫
      ((interpCtxAppendIso M Θ Γ₁').hom ▷ interpCtx M Δ₁) =
      (interpCtxAppendIso M Θ (Γ₁' ++ Δ₁)).hom ≫
      (interpCtx M Θ ◁ (interpCtxAppendIso M Γ₁' Δ₁).hom) ≫
      (α_ (interpCtx M Θ) (interpCtx M Γ₁') (interpCtx M Δ₁)).inv := by
    have h := congrArg (fun f ↦
      eqToHom (congrArg (interpCtx M) (List.append_assoc Θ Γ₁' Δ₁).symm) ≫ f ≫
        (α_ (interpCtx M Θ) (interpCtx M Γ₁') (interpCtx M Δ₁)).inv)
      (interpCtxAppendIso_assoc M Θ Γ₁' Δ₁)
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.hom_inv_id, Category.comp_id] at h
    exact h.symm
  have hSwap : (interpCtx M Θ ◁ (interpCtxAppendIso M Γ₁' Δ₁).hom) ≫
      (ψ ▷ (interpCtx M Γ₁' ⊗ interpCtx M Δ₁)) =
      (ψ ▷ interpCtx M (Γ₁' ++ Δ₁)) ≫
      (interpEntry M (x, d, A) ◁ (interpCtxAppendIso M Γ₁' Δ₁).hom) := by
    rw [← id_tensorHom, ← tensorHom_id, ← tensorHom_id, ← id_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp]
  rw [MonoidalCategory.comp_whiskerRight, ← Category.assoc (interpCtxAppendIso M (Θ ++ Γ₁') Δ₁).hom,
    ← Category.assoc (eqToHom _), hass, Category.assoc, Category.assoc,
    ← MonoidalCategory.associator_inv_naturality_left, ← Category.assoc _ (ψ ▷ _), hSwap,
    Category.assoc, interpCtxAppendIso_cons_hom]

/-- Routing a prefix morphism `ψ` into the right factor of an appended context. -/
lemma subst_append_right_hom (M : ChipModel.{u, w₁, w₂} chip)
    (Θ Γ₁ Δ₁' : Ctx chip) (x : Var) (d : ℤ) (A : Ty chip)
    (ψ : interpCtx M Θ ⟶ (M.act d).obj (interpTy M A))
    (hndΘ : (Θ ++ Γ₁ ++ Δ₁').Nodup)
    (hndA : ((x, d, A) :: (Γ₁ ++ Δ₁')).Nodup)
    (hpΘ : (Θ ++ (Γ₁ ++ Δ₁')).Perm (Γ₁ ++ (Θ ++ Δ₁')))
    (hpA : ((x, d, A) :: (Γ₁ ++ Δ₁')).Perm (Γ₁ ++ (x, d, A) :: Δ₁')) :
    (ctxPermIso M hpΘ).hom ≫ (interpCtxAppendIso M Γ₁ (Θ ++ Δ₁')).hom ≫
      (interpCtx M Γ₁ ◁ ((interpCtxAppendIso M Θ Δ₁').hom ≫ (ψ ▷ interpCtx M Δ₁'))) =
    (interpCtxAppendIso M Θ (Γ₁ ++ Δ₁')).hom ≫ (ψ ▷ interpCtx M (Γ₁ ++ Δ₁')) ≫
      (ctxPermIso M hpA).hom ≫ (interpCtxAppendIso M Γ₁ ((x, d, A) :: Δ₁')).hom := by
  have hswΘ := ctxPermIso_swap_prefix M Θ Γ₁ Δ₁' hndΘ
  have hswA : (ctxPermIso M hpA).hom ≫ (interpCtxAppendIso M Γ₁ ((x, d, A) :: Δ₁')).hom =
      ((M.act d).obj (interpTy M A) ◁ (interpCtxAppendIso M Γ₁ Δ₁').hom) ≫
      (swapHeadIso ((M.act d).obj (interpTy M A)) (interpCtx M Γ₁) (interpCtx M Δ₁')).hom :=
    ctxPermIso_perm_middle_symm M (x, d, A) Γ₁ Δ₁' hndA
  have hnat1 : (interpCtx M Θ ◁ (interpCtxAppendIso M Γ₁ Δ₁').hom) ≫
      (ψ ▷ (interpCtx M Γ₁ ⊗ interpCtx M Δ₁')) =
      (ψ ▷ interpCtx M (Γ₁ ++ Δ₁')) ≫
      ((M.act d).obj (interpTy M A) ◁ (interpCtxAppendIso M Γ₁ Δ₁').hom) := by
    rw [← id_tensorHom, ← tensorHom_id, ← tensorHom_id, ← id_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp]
  have hnat2 : (swapHeadIso (interpCtx M Θ) (interpCtx M Γ₁) (interpCtx M Δ₁')).hom ≫
      (interpCtx M Γ₁ ◁ (ψ ▷ interpCtx M Δ₁')) =
      (ψ ▷ (interpCtx M Γ₁ ⊗ interpCtx M Δ₁')) ≫
      (swapHeadIso ((M.act d).obj (interpTy M A)) (interpCtx M Γ₁) (interpCtx M Δ₁')).hom := by
    have h := swapHeadIso_natural (Z := interpCtx M Δ₁')
      ψ (𝟙 (interpCtx M Γ₁)) (𝟙 (interpCtx M Δ₁'))
    rw [id_tensorHom_id, tensorHom_id, tensorHom_id, id_tensorHom] at h
    exact h.symm
  rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc (interpCtxAppendIso M Γ₁ _).hom,
    ← Category.assoc (ctxPermIso M hpΘ).hom, hswΘ, Category.assoc, Category.assoc, hnat2,
    ← Category.assoc _ (ψ ▷ _), hnat1, Category.assoc, ← hswA]

/-- Routing a prefix morphism `ψ` past a single binder entry `e`. -/
lemma subst_cons_hom (M : ChipModel.{u, w₁, w₂} chip)
    (e : CtxEntry chip) (Θ Δ' : Ctx chip) (x : Var) (d : ℤ) (A : Ty chip)
    (ψ : interpCtx M Θ ⟶ (M.act d).obj (interpTy M A))
    (hndΘ : (e :: (Θ ++ Δ')).Nodup)
    (hne : (x, d, A) ≠ e)
    (hpΘ : (e :: (Θ ++ Δ')).Perm (Θ ++ e :: Δ'))
    (hpA : ((x, d, A) :: e :: Δ').Perm (e :: (x, d, A) :: Δ')) :
    (interpEntry M e ◁ ((interpCtxAppendIso M Θ Δ').hom ≫ (ψ ▷ interpCtx M Δ'))) =
    (ctxPermIso M hpΘ).hom ≫ (interpCtxAppendIso M Θ (e :: Δ')).hom ≫
      (ψ ▷ interpCtx M (e :: Δ')) ≫ (ctxPermIso M hpA).hom := by
  have hmid := ctxPermIso_perm_middle_symm M e Θ Δ' hndΘ
  have hsw := ctxPermIso_swap_head M hne Δ' hpA
  have hnat : (swapHeadIso (interpEntry M e) (interpCtx M Θ) (interpCtx M Δ')).hom ≫
      (ψ ▷ (interpEntry M e ⊗ interpCtx M Δ')) =
      (interpEntry M e ◁ (ψ ▷ interpCtx M Δ')) ≫
      (swapHeadIso (interpEntry M e) ((M.act d).obj (interpTy M A)) (interpCtx M Δ')).hom := by
    have h := swapHeadIso_natural (Z := interpCtx M Δ')
      (𝟙 (interpEntry M e)) ψ (𝟙 (interpCtx M Δ'))
    rw [id_tensorHom_id, tensorHom_id, tensorHom_id, id_tensorHom] at h
    exact h.symm
  rw [hsw, ← Category.assoc (ctxPermIso M hpΘ).hom, hmid, Category.assoc,
    ← Category.assoc (swapHeadIso _ _ _).hom]
  change (interpEntry M e ◁ ((interpCtxAppendIso M Θ Δ').hom ≫ (ψ ▷ interpCtx M Δ'))) =
    (interpEntry M e ◁ (interpCtxAppendIso M Θ Δ').hom) ≫
    ((swapHeadIso (interpEntry M e) (interpCtx M Θ) (interpCtx M Δ')).hom ≫
      (ψ ▷ (interpEntry M e ⊗ interpCtx M Δ'))) ≫
    (swapHeadIso ((M.act d).obj (interpTy M A)) (interpEntry M e) (interpCtx M Δ')).hom
  rw [hnat, Category.assoc, swapHeadIso_self, Category.comp_id, MonoidalCategory.whiskerLeft_comp]

/-- Unified shifted left-branch step for `letUnit`, `letPair`, and `letBox` in `interp_subst`. -/
lemma subst_shift_left_step (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Γs Γs' Δ Δt : Ctx chip} {x : Var} {d' e : ℤ} {A : Ty chip} {Y Z : M.Obj}
    (f_s : interpCtx M Γ ⟶ interpTy M A)
    (g_s : interpCtx M Γs ⟶ Y)
    (k : (M.act d').obj Y ⟶ Z)
    (hp_s : Γs.Perm ((x, e, A) :: Γs'))
    (hp_Δ : Δ.Perm (shiftCtx d' Γs' ++ Δt))
    (hp : (shiftCtx d' Γs ++ Δt).Perm ((x, d' + e, A) :: Δ))
    (hp_top : (shiftCtx (d' + e) Γ ++ Δ).Perm (shiftCtx d' (shiftCtx e Γ ++ Γs') ++ Δt))
    (hnd_xΓs' : ((x, e, A) :: Γs').Nodup)
    (hnd_xΔ : ((x, d' + e, A) :: Δ).Nodup) :
    (ctxPermIso M hp_top).hom ≫
      (interpCtxAppendIso M (shiftCtx d' (shiftCtx e Γ ++ Γs')) Δt).hom ≫
      (((ctxShiftIso M d' (shiftCtx e Γ ++ Γs')).hom ≫
        (M.act d').map ((interpCtxAppendIso M (shiftCtx e Γ) Γs').hom ≫
          (((ctxShiftIso M e Γ).hom ≫ (M.act e).map f_s) ▷ interpCtx M Γs') ≫
          (ctxPermIso M hp_s.symm).hom ≫ g_s) ≫ k) ▷ interpCtx M Δt) =
    (interpCtxAppendIso M (shiftCtx (d' + e) Γ) Δ).hom ≫
      (((ctxShiftIso M (d' + e) Γ).hom ≫ (M.act (d' + e)).map f_s) ▷ interpCtx M Δ) ≫
      (ctxPermIso M hp.symm).hom ≫
      (interpCtxAppendIso M (shiftCtx d' Γs) Δt).hom ≫
      (((ctxShiftIso M d' Γs).hom ≫ (M.act d').map g_s ≫ k) ▷ interpCtx M Δt) := by
  let ψ : interpCtx M (shiftCtx (d' + e) Γ) ⟶ (M.act (d' + e)).obj (interpTy M A) :=
    (ctxShiftIso M (d' + e) Γ).hom ≫ (M.act (d' + e)).map f_s
  have hp_sh : (shiftCtx d' Γs).Perm ((x, d' + e, A) :: shiftCtx d' Γs') := shiftCtx_perm d' hp_s
  have hEqShift : shiftCtx d' (shiftCtx e Γ ++ Γs') ++ Δt =
      shiftCtx (d' + e) Γ ++ (shiftCtx d' Γs' ++ Δt) := by
    rw [shiftCtx_append, shiftCtx_add, List.append_assoc]
  have hP_top : (ctxPermIso M hp_top).hom ≫
      (interpCtxAppendIso M (shiftCtx d' (shiftCtx e Γ ++ Γs')) Δt).hom =
      (interpCtxAppendIso M (shiftCtx (d' + e) Γ) Δ).hom ≫
      (interpCtx M (shiftCtx (d' + e) Γ) ◁ (ctxPermIso M hp_Δ).hom) ≫
      (interpCtxAppendIso M (shiftCtx (d' + e) Γ) (shiftCtx d' Γs' ++ Δt)).inv ≫
      eqToHom (congrArg (interpCtx M) (List.append_assoc _ _ _).symm) ≫
      (interpCtxAppendIso M (shiftCtx (d' + e) Γ ++ shiftCtx d' Γs') Δt).hom ≫
      (eqToHom (show interpCtx M (shiftCtx (d' + e) Γ ++ shiftCtx d' Γs') =
          interpCtx M (shiftCtx d' (shiftCtx e Γ ++ Γs')) from by
            rw [shiftCtx_append, shiftCtx_add]) ▷ interpCtx M Δt) := by
    rw [ctxPermIso_congr M rfl hEqShift (hp := hp_top)]
    have hApp : (ctxPermIso M (hp_Δ.append_left (shiftCtx (d' + e) Γ))).hom =
        (interpCtxAppendIso M (shiftCtx (d' + e) Γ) Δ).hom ≫
        (interpCtx M (shiftCtx (d' + e) Γ) ◁ (ctxPermIso M hp_Δ).hom) ≫
        (interpCtxAppendIso M (shiftCtx (d' + e) Γ) (shiftCtx d' Γs' ++ Δt)).inv := by
      apply (cancel_mono
        (interpCtxAppendIso M (shiftCtx (d' + e) Γ) (shiftCtx d' Γs' ++ Δt)).hom).mp
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        ctxPermIso_append_right M (shiftCtx (d' + e) Γ) hp_Δ]
    have hEqApp : eqToHom (congrArg (interpCtx M) hEqShift.symm) ≫
        (interpCtxAppendIso M (shiftCtx d' (shiftCtx e Γ ++ Γs')) Δt).hom =
        eqToHom (congrArg (interpCtx M) (List.append_assoc _ _ _).symm) ≫
        (interpCtxAppendIso M (shiftCtx (d' + e) Γ ++ shiftCtx d' Γs') Δt).hom ≫
        (eqToHom (show interpCtx M (shiftCtx (d' + e) Γ ++ shiftCtx d' Γs') =
            interpCtx M (shiftCtx d' (shiftCtx e Γ ++ Γs')) from by
              rw [shiftCtx_append, shiftCtx_add]) ▷ interpCtx M Δt) := by
      have hGen : ∀ (X : Ctx chip) (hX : shiftCtx (d' + e) Γ ++ shiftCtx d' Γs' = X),
          eqToHom (show interpCtx M (shiftCtx (d' + e) Γ ++ (shiftCtx d' Γs' ++ Δt)) =
              interpCtx M (X ++ Δt) from by rw [← hX, List.append_assoc]) ≫
            (interpCtxAppendIso M X Δt).hom =
          eqToHom (congrArg (interpCtx M) (List.append_assoc _ _ _).symm) ≫
            (interpCtxAppendIso M (shiftCtx (d' + e) Γ ++ shiftCtx d' Γs') Δt).hom ≫
            (eqToHom (congrArg (interpCtx M) hX) ▷ interpCtx M Δt) := by
        rintro _ rfl; simp
      exact hGen _ (by rw [shiftCtx_append, shiftCtx_add])
    rw [hApp]; simp only [Category.assoc, eqToHom_refl, Category.id_comp, hEqApp]
  have hP_symm : (ctxPermIso M hp.symm).hom ≫
      (interpCtxAppendIso M (shiftCtx d' Γs) Δt).hom =
      ((M.act (d' + e)).obj (interpTy M A) ◁ (ctxPermIso M hp_Δ).hom) ≫
      (interpCtxAppendIso M ((x, d' + e, A) :: shiftCtx d' Γs') Δt).hom ≫
      ((ctxPermIso M hp_sh.symm).hom ▷ interpCtx M Δt) := by
    have hp1 : ((x, d' + e, A) :: Δ).Perm ((x, d' + e, A) :: (shiftCtx d' Γs' ++ Δt)) :=
      hp_Δ.cons (x, d' + e, A)
    have hp2 : ((x, d' + e, A) :: (shiftCtx d' Γs' ++ Δt)).Perm (shiftCtx d' Γs ++ Δt) :=
      hp_sh.symm.append_right Δt
    rw [← ctxPermIso_trans M hp1 hp2 hnd_xΔ, ctxPermIso_cons M (x, d' + e, A) hp1,
      Category.assoc, ctxPermIso_append_left M hp_sh.symm Δt (hp1.nodup_iff.mp hnd_xΔ)]
  have hL_inner : eqToHom (show interpCtx M (shiftCtx (d' + e) Γ ++ shiftCtx d' Γs') =
        interpCtx M (shiftCtx d' (shiftCtx e Γ ++ Γs')) from by
          rw [shiftCtx_append, shiftCtx_add]) ≫
      (ctxShiftIso M d' (shiftCtx e Γ ++ Γs')).hom ≫
      (M.act d').map ((interpCtxAppendIso M (shiftCtx e Γ) Γs').hom ≫
        (((ctxShiftIso M e Γ).hom ≫ (M.act e).map f_s) ▷ interpCtx M Γs') ≫
        (ctxPermIso M hp_s.symm).hom ≫ g_s) =
      (interpCtxAppendIso M (shiftCtx (d' + e) Γ) (shiftCtx d' Γs')).hom ≫
      (ψ ▷ interpCtx M (shiftCtx d' Γs')) ≫
      (ctxPermIso M hp_sh.symm).hom ≫
      (ctxShiftIso M d' Γs).hom ≫ (M.act d').map g_s := by
    have hShift := subst_shift_prefix_hom M d' e x A Γ Γs' f_s
    have hshPerm := ctxPermIso_shift M d' hp_s.symm hnd_xΓs'
    have hGrp : (interpCtxAppendIso M (shiftCtx e Γ) Γs').hom ≫
        (((ctxShiftIso M e Γ).hom ≫ (M.act e).map f_s) ▷ interpCtx M Γs') ≫
        (ctxPermIso M hp_s.symm).hom ≫ g_s =
        ((interpCtxAppendIso M (shiftCtx e Γ) Γs').hom ≫
          (((ctxShiftIso M e Γ).hom ≫ (M.act e).map f_s) ▷ interpCtx M Γs')) ≫
        (ctxPermIso M hp_s.symm).hom ≫ g_s := by
      simp only [Category.assoc]
    have hPermEq : eqToHom (congrArg (interpCtx M) (shiftCtx_cons d' x e A Γs').symm) ≫
        (ctxPermIso M (shiftCtx_perm d' hp_s.symm)).hom =
        (ctxPermIso M hp_sh.symm).hom := by
      rw [ctxPermIso_congr M (shiftCtx_cons d' x e A Γs') rfl (hp := shiftCtx_perm d' hp_s.symm)]
      simp only [eqToHom_refl, Category.comp_id, eqToHom_trans_assoc, Category.id_comp]
    rw [hGrp, (M.act d').map_comp,
      ← Category.assoc (ctxShiftIso M d' _).hom, ← Category.assoc (eqToHom _), hShift]
    simp only [Category.assoc, (M.act d').map_comp]
    rw [← Category.assoc (ctxShiftIso M d' ((x, e, A) :: Γs')).hom, ← hshPerm,
      ← Category.assoc (eqToHom _), ← Category.assoc (eqToHom _), hPermEq]
    simp only [Category.assoc]; rfl
  have hLeft := subst_append_left_hom M (shiftCtx (d' + e) Γ) (shiftCtx d' Γs') Δt
    x (d' + e) A ψ
  rw [← Category.assoc (ctxPermIso M hp_top).hom, hP_top]
  simp only [Category.assoc]
  congr 1
  have hWhisk : (eqToHom (show interpCtx M (shiftCtx (d' + e) Γ ++ shiftCtx d' Γs') =
          interpCtx M (shiftCtx d' (shiftCtx e Γ ++ Γs')) from by
            rw [shiftCtx_append, shiftCtx_add]) ▷ interpCtx M Δt) ≫
      (((ctxShiftIso M d' (shiftCtx e Γ ++ Γs')).hom ≫
        (M.act d').map ((interpCtxAppendIso M (shiftCtx e Γ) Γs').hom ≫
          (((ctxShiftIso M e Γ).hom ≫ (M.act e).map f_s) ▷ interpCtx M Γs') ≫
          (ctxPermIso M hp_s.symm).hom ≫ g_s) ≫ k) ▷ interpCtx M Δt) =
      (((interpCtxAppendIso M (shiftCtx (d' + e) Γ) (shiftCtx d' Γs')).hom ≫
        (ψ ▷ interpCtx M (shiftCtx d' Γs'))) ▷ interpCtx M Δt) ≫
      ((ctxPermIso M hp_sh.symm).hom ▷ interpCtx M Δt) ≫
      (((ctxShiftIso M d' Γs).hom ≫ (M.act d').map g_s ≫ k) ▷ interpCtx M Δt) := by
    rw [← MonoidalCategory.comp_whiskerRight, ← Category.assoc (ctxShiftIso M d' _).hom,
      ← Category.assoc (eqToHom _), hL_inner]
    simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
  rw [hWhisk, ← Category.assoc (interpCtxAppendIso M _ Δt).hom,
    ← Category.assoc (eqToHom (congrArg (interpCtx M) (List.append_assoc _ _ _).symm)), hLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (interpCtx M _ ◁ _), ← id_tensorHom, ← tensorHom_id,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
    ← Category.comp_id ψ, ← Category.id_comp (ctxPermIso M hp_Δ).hom,
    ← tensorHom_comp_tensorHom, tensorHom_id, id_tensorHom]
  simp only [Category.assoc]
  congr 1
  rw [← Category.assoc (ctxPermIso M hp.symm).hom, hP_symm]
  simp only [Category.assoc]

/-- Unified right-branch step for `letUnit`, `pair`, `letPair`, and `letBox` in `interp_subst`. -/
lemma subst_append_right_step (M : ChipModel.{u, w₁, w₂} chip)
    {Θ Γ₁ Δ Δt Δt' : Ctx chip} {x : Var} {d : ℤ} {A : Ty chip} {Y : M.Obj}
    (ψ : interpCtx M Θ ⟶ (M.act d).obj (interpTy M A))
    (f_s : interpCtx M Γ₁ ⟶ Y)
    (hp_t : Δt.Perm ((x, d, A) :: Δt'))
    (hp_Δ : Δ.Perm (Γ₁ ++ Δt'))
    (hp : (Γ₁ ++ Δt).Perm ((x, d, A) :: Δ))
    (hp_top : (Θ ++ Δ).Perm (Γ₁ ++ (Θ ++ Δt')))
    (hnd_sub : (Θ ++ Δ).Nodup)
    (hnd_xΔ : ((x, d, A) :: Δ).Nodup) :
    (ctxPermIso M hp_top).hom ≫
      (interpCtxAppendIso M Γ₁ (Θ ++ Δt')).hom ≫
      (f_s ▷ interpCtx M (Θ ++ Δt')) ≫
      (Y ◁ ((interpCtxAppendIso M Θ Δt').hom ≫ (ψ ▷ interpCtx M Δt') ≫
        (ctxPermIso M hp_t.symm).hom)) =
    (interpCtxAppendIso M Θ Δ).hom ≫
      (ψ ▷ interpCtx M Δ) ≫
      (ctxPermIso M hp.symm).hom ≫
      (interpCtxAppendIso M Γ₁ Δt).hom ≫
      (f_s ▷ interpCtx M Δt) := by
  have hp_sw : (Θ ++ (Γ₁ ++ Δt')).Perm (Γ₁ ++ (Θ ++ Δt')) := by
    simpa [List.append_assoc] using
      (List.perm_append_comm (l₁ := Θ) (l₂ := Γ₁)).append_right Δt'
  have hnd_sw : (Θ ++ Γ₁ ++ Δt').Nodup := by
    simpa [List.append_assoc] using (hp_Δ.append_left Θ).nodup_iff.mp hnd_sub
  have hpA_mid : ((x, d, A) :: (Γ₁ ++ Δt')).Perm (Γ₁ ++ (x, d, A) :: Δt') :=
    (List.perm_middle (a := (x, d, A)) (l₁ := Γ₁) (l₂ := Δt')).symm
  have hndA_mid : ((x, d, A) :: (Γ₁ ++ Δt')).Nodup :=
    (hp_Δ.cons (x, d, A)).nodup_iff.mp hnd_xΔ
  have hRight := subst_append_right_hom M Θ Γ₁ Δt' x d A ψ hnd_sw hndA_mid hp_sw hpA_mid
  have hP_top : (ctxPermIso M hp_top).hom =
      (interpCtxAppendIso M Θ Δ).hom ≫
      (interpCtx M Θ ◁ (ctxPermIso M hp_Δ).hom) ≫
      (interpCtxAppendIso M Θ (Γ₁ ++ Δt')).inv ≫
      (ctxPermIso M hp_sw).hom := by
    have hApp : (ctxPermIso M (hp_Δ.append_left Θ)).hom =
        (interpCtxAppendIso M Θ Δ).hom ≫
        (interpCtx M Θ ◁ (ctxPermIso M hp_Δ).hom) ≫
        (interpCtxAppendIso M Θ (Γ₁ ++ Δt')).inv := by
      apply (cancel_mono (interpCtxAppendIso M Θ (Γ₁ ++ Δt')).hom).mp
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        ctxPermIso_append_right M Θ hp_Δ]
    rw [← ctxPermIso_trans M (hp_Δ.append_left Θ) hp_sw hnd_sub, hApp]
    simp only [Category.assoc]
  have hP_symm : (ctxPermIso M hp.symm).hom ≫ (interpCtxAppendIso M Γ₁ Δt).hom =
      ((M.act d).obj (interpTy M A) ◁ (ctxPermIso M hp_Δ).hom) ≫
      (ctxPermIso M hpA_mid).hom ≫
      (interpCtxAppendIso M Γ₁ ((x, d, A) :: Δt')).hom ≫
      (interpCtx M Γ₁ ◁ (ctxPermIso M hp_t.symm).hom) := by
    have hp1 : ((x, d, A) :: Δ).Perm ((x, d, A) :: (Γ₁ ++ Δt')) := hp_Δ.cons (x, d, A)
    have hp2 : ((x, d, A) :: (Γ₁ ++ Δt')).Perm (Γ₁ ++ Δt) :=
      hpA_mid.trans (hp_t.symm.append_left Γ₁)
    rw [← ctxPermIso_trans M hp1 hp2 hnd_xΔ, ctxPermIso_cons M (x, d, A) hp1,
      ← ctxPermIso_trans M hpA_mid (hp_t.symm.append_left Γ₁) hndA_mid,
      Category.assoc, Category.assoc, ctxPermIso_append_right M Γ₁ hp_t.symm]
  have hSwap : ∀ {X₁ X₂ : M.Obj} (g : X₁ ⟶ X₂),
      (f_s ▷ X₁) ≫ (Y ◁ g) = (interpCtx M Γ₁ ◁ g) ≫ (f_s ▷ X₂) := by
    intro X₁ X₂ g
    rw [← tensorHom_id, ← id_tensorHom, ← id_tensorHom, ← tensorHom_id,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
  have hMid : (f_s ▷ interpCtx M (Θ ++ Δt')) ≫
      (Y ◁ ((interpCtxAppendIso M Θ Δt').hom ≫ (ψ ▷ interpCtx M Δt') ≫
        (ctxPermIso M hp_t.symm).hom)) =
      (interpCtx M Γ₁ ◁ ((interpCtxAppendIso M Θ Δt').hom ≫ (ψ ▷ interpCtx M Δt'))) ≫
      (interpCtx M Γ₁ ◁ (ctxPermIso M hp_t.symm).hom) ≫
      (f_s ▷ interpCtx M Δt) := by
    rw [hSwap, ← Category.assoc (interpCtxAppendIso M Θ Δt').hom,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hP_top, hMid]
  simp only [Category.assoc]
  rw [← Category.assoc (ctxPermIso M hp_sw).hom, ← Category.assoc _ (interpCtx M Γ₁ ◁ _),
    Category.assoc (ctxPermIso M hp_sw).hom, hRight]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  rw [← Category.assoc (interpCtx M _ ◁ _), ← id_tensorHom, ← tensorHom_id,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
    ← Category.comp_id ψ, ← Category.id_comp (ctxPermIso M hp_Δ).hom,
    ← tensorHom_comp_tensorHom, tensorHom_id, id_tensorHom]
  simp only [Category.assoc, Category.comp_id]
  congr 1
  rw [← Category.assoc (ctxPermIso M hp.symm).hom, hP_symm]
  simp only [Category.assoc]

end Papers.arxiv_2510_03130
