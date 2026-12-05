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

public import Papers.arxiv_2510_03130.ContextConcat
public import Papers.arxiv_2510_03130.Typing
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Denotational Semantics of Derivations and Unit-Like Uniqueness

This module defines the denotational interpretation of typing derivations `Deriv chip Γ t A`
in any quantum-chip model `M : ChipModel chip` (`main.tex:380-423`), proves equivariance under
variable renaming (`interpDeriv_renameDeriv`), establishes that every derivation of a unit-like type
denotes the canonical unit isomorphism (`unitLike_interpDeriv`), and sets up the context
compatibility relation `CtxUnitRel` used to prove derivation coherence in `SemanticsCoherence.lean`.

## Main definitions

- `interpDeriv`: morphism `interpCtx M Γ ⟶ interpTy M A` defined by recursion on a derivation
  `Deriv chip Γ t A`.
- `unitIso`, `ctxUnitIso`: canonical isomorphisms to `𝟙_ M.Obj` for unit-like types and contexts.
- `CtxUnitRel`: context compatibility relation agreeing on variables, types, and grades of
  non-unit-like entries.

## Main results

- `interpDeriv_renameDeriv`: equivariance of `interpDeriv` under variable permutations.
- `unitLike_interpDeriv`: every derivation of a unit-like type denotes the canonical isomorphism
  `ctxUnitIso ≫ unitIso.inv`.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u w₁ w₂

variable {chip : QuantumChip.{u}}

/-! ### Interpretation of typing derivations (`main.tex:380-423`) -/

/-- Denotational interpretation `[[D]] : [[Γ]] ⟶ [[A]]` of a typing derivation `D` in a
quantum-chip model `M` (`main.tex:380-423`). -/
def interpDeriv (M : ChipModel.{u, w₁, w₂} chip) :
    {Γ : Ctx chip} → {t : Term chip} → {A : Ty chip} →
    Deriv chip Γ t A → (interpCtx M Γ ⟶ interpTy M A)
  | _, _, _, @Deriv.exchange _ Γ₁ Γ₂ x y d e A B _ _ D =>
    (ctxPermIso M ((List.Perm.swap (x, d, A) (y, e, B) Γ₂).append_left Γ₁)).hom ≫
      interpDeriv M D
  | _, _, _, .var _ A =>
    (ρ_ ((M.act 0).obj (interpTy M A))).hom ≫ M.actUnit.inv.app (interpTy M A)
  | _, _, _, .unit =>
    𝟙 (𝟙_ M.Obj)
  | _, _, _, @Deriv.letUnit _ Γ Δ _ _ _ d Ds Dt _ =>
    (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom ≫
      (((ctxShiftIso M d Γ).hom ≫ (M.act d).map (interpDeriv M Ds) ≫
        Functor.OplaxMonoidal.η (M.act d)) ▷ interpCtx M Δ) ≫
      (λ_ (interpCtx M Δ)).hom ≫ interpDeriv M Dt
  | _, _, _, .gate g Γs _ Ds _ =>
    let d : ℤ := -(chip.duration g : ℤ)
    (ctxConcatIso M (fun i ↦ shiftCtx d (Γs i))).hom ≫
      tensorHomFn (fun i ↦ (ctxShiftIso M d (Γs i)).hom ≫ (M.act d).map (interpDeriv M (Ds i))) ≫
      (tensorObjFnIso (M.act d)
        (fun i ↦ Iso.refl ((M.act d).obj (M.interpQubit (chip.qubits g i))))).inv ≫
      M.interpGate g ≫
      eqToHom (interpTy_gateOutTy M g).symm
  | _, _, _, @Deriv.pair _ Γ Δ _ _ _ _ Ds Dt _ =>
    (interpCtxAppendIso M Γ Δ).hom ≫ (interpDeriv M Ds ⊗ₘ interpDeriv M Dt)
  | _, _, _, @Deriv.letPair _ Γ Δ _ _ A B _ d _ _ _ _ _ _ _ Ds Dt _ =>
    (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom ≫
      (((ctxShiftIso M d Γ).hom ≫ (M.act d).map (interpDeriv M Ds) ≫
        Functor.OplaxMonoidal.δ (M.act d) (interpTy M A) (interpTy M B)) ▷ interpCtx M Δ) ≫
      (α_ ((M.act d).obj (interpTy M A)) ((M.act d).obj (interpTy M B)) (interpCtx M Δ)).hom ≫
      interpDeriv M Dt
  | _, _, _, @Deriv.box _ Γ _ _ d Dt =>
    (ctxShiftIso M d Γ).hom ≫ (M.act d).map (interpDeriv M Dt)
  | _, _, _, @Deriv.letBox _ Γ Δ _ _ A _ d e _ _ _ Ds Dt _ =>
    (interpCtxAppendIso M (shiftCtx (e - d) Γ) Δ).hom ≫
      (((ctxShiftIso M (e - d) Γ).hom ≫ (M.act (e - d)).map (interpDeriv M Ds) ≫
        (M.actMulEq (sub_add_cancel e d)).hom.app (interpTy M A)) ▷ interpCtx M Δ) ≫
      interpDeriv M Dt

lemma interpDeriv_exchange (M : ChipModel.{u, w₁, w₂} chip)
    {Γ₁ Γ₂ : Ctx chip} {x y : Var} {d e : ℤ} {A B C : Ty chip} {t : Term chip}
    (D : Deriv chip (Γ₁ ++ (x, d, A) :: (y, e, B) :: Γ₂) t C) :
    interpDeriv M (Deriv.exchange D) =
      (ctxPermIso M ((List.Perm.swap (x, d, A) (y, e, B) Γ₂).append_left Γ₁)).hom ≫
        interpDeriv M D := by
  rfl

lemma interpDeriv_var (M : ChipModel.{u, w₁, w₂} chip) (x : Var) (A : Ty chip) :
    interpDeriv M (Deriv.var x A) =
      (ρ_ ((M.act 0).obj (interpTy M A))).hom ≫ M.actUnit.inv.app (interpTy M A) := by
  rfl

lemma interpDeriv_unit (M : ChipModel.{u, w₁, w₂} chip) :
    interpDeriv M (Deriv.unit (chip := chip)) = 𝟙 (𝟙_ M.Obj) := by
  rfl

lemma interpDeriv_letUnit (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Δ : Ctx chip} {s t : Term chip} {A : Ty chip} (d : ℤ)
    (Ds : Deriv chip Γ s .unit) (Dt : Deriv chip Δ t A) (hv : CtxValid (shiftCtx d Γ ++ Δ)) :
    interpDeriv M (Deriv.letUnit d Ds Dt hv) =
      (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom ≫
        (((ctxShiftIso M d Γ).hom ≫ (M.act d).map (interpDeriv M Ds) ≫
          Functor.OplaxMonoidal.η (M.act d)) ▷ interpCtx M Δ) ≫
        (λ_ (interpCtx M Δ)).hom ≫ interpDeriv M Dt := by
  rfl

lemma interpDeriv_gate (M : ChipModel.{u, w₁, w₂} chip) (g : chip.G)
    (Γs : Fin (chip.arity g) → Ctx chip) (ts : Fin (chip.arity g) → Term chip)
    (Ds : ∀ i, Deriv chip (Γs i) (ts i) (.qubit (chip.qubits g i)))
    (hv : CtxValid (concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Γs i))) :
    interpDeriv M (Deriv.gate g Γs ts Ds hv) =
      let d : ℤ := -(chip.duration g : ℤ)
      (ctxConcatIso M (fun i ↦ shiftCtx d (Γs i))).hom ≫
        tensorHomFn (fun i ↦ (ctxShiftIso M d (Γs i)).hom ≫
          (M.act d).map (interpDeriv M (Ds i))) ≫
        (tensorObjFnIso (M.act d)
          (fun i ↦ Iso.refl ((M.act d).obj (M.interpQubit (chip.qubits g i))))).inv ≫
        M.interpGate g ≫
        eqToHom (interpTy_gateOutTy M g).symm := by
  rfl

lemma interpDeriv_pair (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Δ : Ctx chip} {s t : Term chip} {A B : Ty chip}
    (Ds : Deriv chip Γ s A) (Dt : Deriv chip Δ t B) (hv : CtxValid (Γ ++ Δ)) :
    interpDeriv M (Deriv.pair Ds Dt hv) =
      (interpCtxAppendIso M Γ Δ).hom ≫ (interpDeriv M Ds ⊗ₘ interpDeriv M Dt) := by
  rfl

lemma interpDeriv_letPair (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Δ : Ctx chip} {s t : Term chip} {A B C : Ty chip}
    (d : ℤ) (x y : Var) (hxy : x ≠ y) (hx : x ∉ Term.fvSet t) (hy : y ∉ Term.fvSet t)
    (hxΔ : x ∉ ctxVars Δ) (hyΔ : y ∉ ctxVars Δ)
    (Ds : Deriv chip Γ s (.tensor A B))
    (Dt : Deriv chip ((x, d, A) :: (y, d, B) :: Δ) (Term.open2 t (.fvar x) (.fvar y)) C)
    (hv : CtxValid (shiftCtx d Γ ++ Δ)) :
    interpDeriv M (Deriv.letPair d x y hxy hx hy hxΔ hyΔ Ds Dt hv) =
      (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom ≫
        (((ctxShiftIso M d Γ).hom ≫ (M.act d).map (interpDeriv M Ds) ≫
          Functor.OplaxMonoidal.δ (M.act d) (interpTy M A) (interpTy M B)) ▷ interpCtx M Δ) ≫
        (α_ ((M.act d).obj (interpTy M A)) ((M.act d).obj (interpTy M B)) (interpCtx M Δ)).hom ≫
        interpDeriv M Dt := by
  rfl

lemma interpDeriv_box (M : ChipModel.{u, w₁, w₂} chip)
    {Γ : Ctx chip} {t : Term chip} {A : Ty chip} (d : ℤ) (Dt : Deriv chip Γ t A) :
    interpDeriv M (Deriv.box d Dt) =
      (ctxShiftIso M d Γ).hom ≫ (M.act d).map (interpDeriv M Dt) := by
  rfl

lemma interpDeriv_letBox (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Δ : Ctx chip} {s t : Term chip} {A B : Ty chip}
    (d e : ℤ) (x : Var) (hx : x ∉ Term.fvSet t) (hxΔ : x ∉ ctxVars Δ)
    (Ds : Deriv chip Γ s (.box d A))
    (Dt : Deriv chip ((x, e, A) :: Δ) (Term.open1 t (.fvar x)) B)
    (hv : CtxValid (shiftCtx (e - d) Γ ++ Δ)) :
    interpDeriv M (Deriv.letBox d e x hx hxΔ Ds Dt hv) =
      (interpCtxAppendIso M (shiftCtx (e - d) Γ) Δ).hom ≫
        (((ctxShiftIso M (e - d) Γ).hom ≫ (M.act (e - d)).map (interpDeriv M Ds) ≫
          (M.actMulEq (sub_add_cancel e d)).hom.app (interpTy M A)) ▷ interpCtx M Δ) ≫
        interpDeriv M Dt := by
  rfl

/-! ### Equivariance of `interpDeriv` under variable renaming -/

private lemma interpCtxAppendIso_renameCtx (M : ChipModel.{u, w₁, w₂} chip) (σ : Var → Var)
    (Γ Δ : Ctx chip) :
    eqToHom (show interpCtx M (renameCtx σ Γ ++ renameCtx σ Δ) =
        interpCtx M (Γ ++ Δ) from by
          rw [← renameCtx_append]; exact interpCtx_renameCtx M σ (Γ ++ Δ)) ≫
      (interpCtxAppendIso M Γ Δ).hom =
    (interpCtxAppendIso M (renameCtx σ Γ) (renameCtx σ Δ)).hom ≫
      (eqToHom (interpCtx_renameCtx M σ Γ) ⊗ₘ eqToHom (interpCtx_renameCtx M σ Δ)) := by
  induction Γ with
  | nil =>
    change eqToHom (interpCtx_renameCtx M σ Δ) ≫ (interpCtxAppendIso M [] Δ).hom =
      (interpCtxAppendIso M [] (renameCtx σ Δ)).hom ≫
        (eqToHom (rfl : 𝟙_ M.Obj = 𝟙_ M.Obj) ⊗ₘ eqToHom (interpCtx_renameCtx M σ Δ))
    rw [interpCtxAppendIso_nil_hom, interpCtxAppendIso_nil_hom, eqToHom_refl, id_tensorHom]
    exact MonoidalCategory.leftUnitor_inv_naturality (eqToHom (interpCtx_renameCtx M σ Δ))
  | cons a Γ ih =>
    rcases a with ⟨x, c, A⟩
    have hEq : eqToHom (show interpCtx M (renameCtx σ ((x, c, A) :: Γ) ++ renameCtx σ Δ) =
          interpCtx M (((x, c, A) :: Γ) ++ Δ) from by
            rw [← renameCtx_append]; exact interpCtx_renameCtx M σ _) =
        (M.act c).obj (interpTy M A) ◁
          eqToHom (show interpCtx M (renameCtx σ Γ ++ renameCtx σ Δ) =
            interpCtx M (Γ ++ Δ) from by
              rw [← renameCtx_append]; exact interpCtx_renameCtx M σ (Γ ++ Δ)) := by
      simp only [renameCtx_cons, List.cons_append, whiskerLeft_eqToHom]
    have hEqΓ : eqToHom (interpCtx_renameCtx M σ ((x, c, A) :: Γ)) =
        (M.act c).obj (interpTy M A) ◁ eqToHom (interpCtx_renameCtx M σ Γ) := by
      simp only [renameCtx_cons, whiskerLeft_eqToHom]
    rw [hEq, hEqΓ, interpCtxAppendIso_cons_hom]
    change ((M.act c).obj (interpTy M A) ◁ eqToHom _) ≫
        ((M.act c).obj (interpTy M A) ◁ (interpCtxAppendIso M Γ Δ).hom) ≫
        (α_ ((M.act c).obj (interpTy M A)) (interpCtx M Γ) (interpCtx M Δ)).inv =
      (interpCtxAppendIso M ((σ x, c, A) :: renameCtx σ Γ) (renameCtx σ Δ)).hom ≫
      (((M.act c).obj (interpTy M A) ◁ eqToHom (interpCtx_renameCtx M σ Γ)) ⊗ₘ
        eqToHom (interpCtx_renameCtx M σ Δ))
    rw [interpCtxAppendIso_cons_hom, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ih,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]
    congr 1
    have hnat := MonoidalCategory.associator_inv_naturality
      (𝟙 ((M.act c).obj (interpTy M A)))
      (eqToHom (interpCtx_renameCtx M σ Γ)) (eqToHom (interpCtx_renameCtx M σ Δ))
    simpa only [id_tensorHom] using hnat

private lemma ctxShiftIso_renameCtx (M : ChipModel.{u, w₁, w₂} chip) (σ : Var → Var) (d : ℤ)
    (Γ : Ctx chip) :
    eqToHom (show interpCtx M (shiftCtx d (renameCtx σ Γ)) =
        interpCtx M (shiftCtx d Γ) from by
          rw [← renameCtx_shiftCtx]; exact interpCtx_renameCtx M σ (shiftCtx d Γ)) ≫
      (ctxShiftIso M d Γ).hom =
    (ctxShiftIso M d (renameCtx σ Γ)).hom ≫
      (M.act d).map (eqToHom (interpCtx_renameCtx M σ Γ)) := by
  induction Γ with
  | nil =>
    change eqToHom (rfl : interpCtx M [] = interpCtx M []) ≫ (ctxShiftIso M d []).hom =
      (ctxShiftIso M d []).hom ≫ (M.act d).map (eqToHom (rfl : interpCtx M [] = interpCtx M []))
    rw [ctxShiftIso_nil_hom]
    simp
  | cons a Γ ih =>
    rcases a with ⟨x, c, A⟩
    have hEqS : eqToHom (show interpCtx M (shiftCtx d (renameCtx σ ((x, c, A) :: Γ))) =
          interpCtx M (shiftCtx d ((x, c, A) :: Γ)) from by
            rw [← renameCtx_shiftCtx]; exact interpCtx_renameCtx M σ _) =
        (M.act (d + c)).obj (interpTy M A) ◁
          eqToHom (show interpCtx M (shiftCtx d (renameCtx σ Γ)) =
            interpCtx M (shiftCtx d Γ) from by
              rw [← renameCtx_shiftCtx]; exact interpCtx_renameCtx M σ (shiftCtx d Γ)) := by
      simp only [renameCtx_cons, shiftCtx_cons, whiskerLeft_eqToHom]
    have hEqΓ : eqToHom (interpCtx_renameCtx M σ ((x, c, A) :: Γ)) =
        (M.act c).obj (interpTy M A) ◁ eqToHom (interpCtx_renameCtx M σ Γ) := by
      simp only [renameCtx_cons, whiskerLeft_eqToHom]
    rw [hEqS, hEqΓ, ctxShiftIso_cons_hom]
    change ((M.act (d + c)).obj (interpTy M A) ◁ eqToHom _) ≫
        ((M.actMul d c).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M d Γ).hom) ≫
        Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A)) (interpCtx M Γ) =
      (ctxShiftIso M d ((σ x, c, A) :: renameCtx σ Γ)).hom ≫
      (M.act d).map ((M.act c).obj (interpTy M A) ◁ eqToHom (interpCtx_renameCtx M σ Γ))
    rw [ctxShiftIso_cons_hom]
    calc ((M.act (d + c)).obj (interpTy M A) ◁ eqToHom _) ≫
          ((M.actMul d c).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M d Γ).hom) ≫
          Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A)) (interpCtx M Γ)
        = ((M.actMul d c).inv.app (interpTy M A) ⊗ₘ
            (eqToHom _ ≫ (ctxShiftIso M d Γ).hom)) ≫
          Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A)) (interpCtx M Γ) := by
          rw [← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      _ = ((M.actMul d c).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M d (renameCtx σ Γ)).hom) ≫
          ((M.act d).obj ((M.act c).obj (interpTy M A)) ◁
            (M.act d).map (eqToHom (interpCtx_renameCtx M σ Γ))) ≫
          Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A)) (interpCtx M Γ) := by
          rw [ih, ← Category.comp_id ((M.actMul d c).inv.app (interpTy M A)),
            ← tensorHom_comp_tensorHom, id_tensorHom, Category.assoc]
          simp only [Functor.comp_obj, Category.comp_id]
      _ = (((M.actMul d c).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M d (renameCtx σ Γ)).hom) ≫
            Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A))
              (interpCtx M (renameCtx σ Γ))) ≫
          (M.act d).map ((M.act c).obj (interpTy M A) ◁ eqToHom (interpCtx_renameCtx M σ Γ)) := by
          rw [Functor.LaxMonoidal.μ_natural_right, Category.assoc]

private lemma ctxConcatIso_renameCtx (M : ChipModel.{u, w₁, w₂} chip) (σ : Var → Var) :
    ∀ {n : ℕ} (Γs : Fin n → Ctx chip),
      eqToHom (show interpCtx M (concatCtx fun i ↦ renameCtx σ (Γs i)) =
          interpCtx M (concatCtx Γs) from by
            rw [← renameCtx_concatCtx]; exact interpCtx_renameCtx M σ (concatCtx Γs)) ≫
        (ctxConcatIso M Γs).hom =
      (ctxConcatIso M (fun i ↦ renameCtx σ (Γs i))).hom ≫
        tensorHomFn (fun i ↦ eqToHom (interpCtx_renameCtx M σ (Γs i)))
  | 0, _ => by
    rw [ctxConcatIso_zero_hom, ctxConcatIso_zero_hom, tensorHomFn_zero]
    change eqToHom (rfl : 𝟙_ M.Obj = 𝟙_ M.Obj) ≫ 𝟙 (𝟙_ M.Obj) = 𝟙 (𝟙_ M.Obj) ≫ 𝟙 (𝟙_ M.Obj)
    simp
  | 1, Γs => by
    rw [ctxConcatIso_one_hom, ctxConcatIso_one_hom, tensorHomFn_one]
    simp only [eqToHom_trans]
  | m + 2, Γs => by
    have ih := ctxConcatIso_renameCtx M σ (fun i ↦ Γs i.succ)
    rw [ctxConcatIso_succ₂_hom, ctxConcatIso_succ₂_hom, tensorHomFn_succ₂]
    have hEq : eqToHom (show interpCtx M (concatCtx fun i ↦ renameCtx σ (Γs i)) =
          interpCtx M (concatCtx Γs) from by
            rw [← renameCtx_concatCtx]; exact interpCtx_renameCtx M σ (concatCtx Γs)) ≫
        eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs)) =
        eqToHom (congrArg (interpCtx M) (concatCtx_succ fun i ↦ renameCtx σ (Γs i))) ≫
        eqToHom (show interpCtx M (renameCtx σ (Γs 0) ++
            concatCtx fun i ↦ renameCtx σ (Γs i.succ)) =
          interpCtx M (Γs 0 ++ concatCtx fun i ↦ Γs i.succ) from by
            rw [← renameCtx_concatCtx, ← renameCtx_append]
            exact interpCtx_renameCtx M σ _) := by
      simp only [eqToHom_trans]
    have hApp := interpCtxAppendIso_renameCtx M σ (Γs 0) (concatCtx fun i ↦ Γs i.succ)
    have hGen : ∀ (X : Ctx chip) (hX : X = renameCtx σ (concatCtx fun i ↦ Γs i.succ)),
        eqToHom (show interpCtx M (renameCtx σ (Γs 0) ++ X) =
            interpCtx M (Γs 0 ++ concatCtx fun i ↦ Γs i.succ) from by
              rw [hX, ← renameCtx_append]; exact interpCtx_renameCtx M σ _) ≫
          (interpCtxAppendIso M (Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom =
        (interpCtxAppendIso M (renameCtx σ (Γs 0)) X).hom ≫
          (eqToHom (interpCtx_renameCtx M σ (Γs 0)) ⊗ₘ
            eqToHom (show interpCtx M X = interpCtx M (concatCtx fun i ↦ Γs i.succ) from by
              rw [hX]; exact interpCtx_renameCtx M σ _)) := by
      rintro _ rfl; exact hApp
    have hApp' := hGen (concatCtx fun i ↦ renameCtx σ (Γs i.succ)) (renameCtx_concatCtx σ _).symm
    calc eqToHom _ ≫ eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs)) ≫
          (interpCtxAppendIso M (Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom ≫
          (interpCtx M (Γs 0) ◁ (ctxConcatIso M fun i ↦ Γs i.succ).hom)
        = eqToHom (congrArg (interpCtx M) (concatCtx_succ fun i ↦ renameCtx σ (Γs i))) ≫
          (eqToHom _ ≫ (interpCtxAppendIso M (Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom) ≫
          (interpCtx M (Γs 0) ◁ (ctxConcatIso M fun i ↦ Γs i.succ).hom) := by
          rw [← Category.assoc, hEq, Category.assoc, Category.assoc]
      _ = eqToHom (congrArg (interpCtx M) (concatCtx_succ fun i ↦ renameCtx σ (Γs i))) ≫
          (interpCtxAppendIso M (renameCtx σ (Γs 0))
            (concatCtx fun i ↦ renameCtx σ (Γs i.succ))).hom ≫
          (eqToHom (interpCtx_renameCtx M σ (Γs 0)) ⊗ₘ
            (eqToHom _ ≫ (ctxConcatIso M fun i ↦ Γs i.succ).hom)) := by
          rw [hApp', Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      _ = (eqToHom (congrArg (interpCtx M) (concatCtx_succ fun i ↦ renameCtx σ (Γs i))) ≫
            (interpCtxAppendIso M (renameCtx σ (Γs 0))
              (concatCtx fun i ↦ renameCtx σ (Γs i.succ))).hom ≫
            (interpCtx M (renameCtx σ (Γs 0)) ◁
              (ctxConcatIso M fun i ↦ renameCtx σ (Γs i.succ)).hom)) ≫
          (eqToHom (interpCtx_renameCtx M σ (Γs 0)) ⊗ₘ
            tensorHomFn fun i ↦ eqToHom (interpCtx_renameCtx M σ (Γs i.succ))) := by
          rw [ih, ← Category.id_comp (eqToHom (interpCtx_renameCtx M σ (Γs 0))),
            ← tensorHom_comp_tensorHom, id_tensorHom]
          simp only [Category.assoc, Category.id_comp]

/-- Transport a typing derivation along equalities of its context and term. -/
def castDeriv {Γ Γ' : Ctx chip} {t t' : Term chip} {A : Ty chip}
    (hΓ : Γ = Γ') (ht : t = t') (D : Deriv chip Γ t A) : Deriv chip Γ' t' A :=
  hΓ ▸ ht ▸ D

lemma size_castDeriv {Γ Γ' : Ctx chip} {t t' : Term chip} {A : Ty chip}
    (hΓ : Γ = Γ') (ht : t = t') (D : Deriv chip Γ t A) :
    (castDeriv hΓ ht D).size = D.size := by
  subst hΓ; subst ht; rfl

lemma interpDeriv_castDeriv (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Γ' : Ctx chip} {t t' : Term chip} {A : Ty chip}
    (hΓ : Γ = Γ') (ht : t = t') (D : Deriv chip Γ t A) :
    interpDeriv M (castDeriv hΓ ht D) =
      eqToHom (congrArg (interpCtx M) hΓ.symm) ≫ interpDeriv M D := by
  subst hΓ; subst ht; simp [castDeriv]

private lemma rename_open1_fvar (σ : Var → Var) (t : Term chip) (x : Var) :
    Term.rename σ (Term.open1 t (.fvar x)) = Term.open1 (Term.rename σ t) (.fvar (σ x)) :=
  Term.rename_open1 σ t (.fvar x)

private lemma rename_open2_fvar (σ : Var → Var) (t : Term chip) (x y : Var) :
    Term.rename σ (Term.open2 t (.fvar x) (.fvar y)) =
      Term.open2 (Term.rename σ t) (.fvar (σ x)) (.fvar (σ y)) :=
  Term.rename_open2 σ t (.fvar x) (.fvar y)

/-- Explicit equivariant renaming on `Deriv` (matching `Deriv.rename` with transparent equations
for `interpDeriv_renameDeriv` and `size_renameDeriv`). -/
def renameDeriv (σ : Equiv.Perm Var) :
    {Γ : Ctx chip} → {t : Term chip} → {A : Ty chip} →
    Deriv chip Γ t A → Deriv chip (renameCtx σ Γ) (Term.rename σ t) A
  | _, _, _, @Deriv.exchange _ Γ₁ Γ₂ x y d e A B _ _ D =>
    have h1 : renameCtx σ (Γ₁ ++ (x, d, A) :: (y, e, B) :: Γ₂) =
        renameCtx σ Γ₁ ++ (σ x, d, A) :: (σ y, e, B) :: renameCtx σ Γ₂ := by
      simp [renameCtx_append, renameCtx_cons]
    have h2 : renameCtx σ Γ₁ ++ (σ y, e, B) :: (σ x, d, A) :: renameCtx σ Γ₂ =
        renameCtx σ (Γ₁ ++ (y, e, B) :: (x, d, A) :: Γ₂) := by
      simp [renameCtx_append, renameCtx_cons]
    castDeriv h2 rfl (Deriv.exchange (castDeriv h1 rfl (renameDeriv σ D)))
  | _, _, _, .var x A =>
    castDeriv (show [(σ x, 0, A)] = renameCtx σ [(x, 0, A)] from rfl)
      (show Term.fvar (σ x) = Term.rename σ (.fvar x) from rfl)
      (Deriv.var (σ x) A)
  | _, _, _, .unit =>
    castDeriv (show [] = renameCtx σ [] from rfl)
      (show Term.unit = Term.rename σ Term.unit from rfl)
      .unit
  | _, _, _, @Deriv.letUnit _ Γ Δ s t _ d Ds Dt hv =>
    have hEq : shiftCtx d (renameCtx σ Γ) ++ renameCtx σ Δ =
        renameCtx σ (shiftCtx d Γ ++ Δ) := by
      rw [renameCtx_append, renameCtx_shiftCtx]
    have hv' : CtxValid (shiftCtx d (renameCtx σ Γ) ++ renameCtx σ Δ) := by
      rw [hEq]; exact ctxValid_renameCtx_of_injective σ.injective hv
    castDeriv hEq
      (show (Term.rename σ s).letUnit (Term.rename σ t) = Term.rename σ (s.letUnit t) from rfl)
      (Deriv.letUnit d (renameDeriv σ Ds) (renameDeriv σ Dt) hv')
  | _, _, _, .gate g Γs ts Ds hv =>
    have hEq : (concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (renameCtx σ (Γs i))) =
        renameCtx σ (concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Γs i)) := by
      rw [renameCtx_concatCtx]; congr 1; funext i; exact (renameCtx_shiftCtx _ _ _).symm
    have hv' : CtxValid (concatCtx fun i ↦
        shiftCtx (-(chip.duration g : ℤ)) (renameCtx σ (Γs i))) := by
      rw [hEq]; exact ctxValid_renameCtx_of_injective σ.injective hv
    castDeriv hEq
      (show Term.gate g (fun i ↦ Term.rename σ (ts i)) = Term.rename σ (.gate g ts) from rfl)
      (Deriv.gate g (fun i ↦ renameCtx σ (Γs i)) _ (fun i ↦ renameDeriv σ (Ds i)) hv')
  | _, _, _, @Deriv.pair _ Γ Δ s t _ _ Ds Dt hv =>
    have hEq : renameCtx σ Γ ++ renameCtx σ Δ = renameCtx σ (Γ ++ Δ) :=
      (renameCtx_append σ Γ Δ).symm
    have hv' : CtxValid (renameCtx σ Γ ++ renameCtx σ Δ) := by
      rw [hEq]; exact ctxValid_renameCtx_of_injective σ.injective hv
    castDeriv hEq
      (show (Term.rename σ s).pair (Term.rename σ t) = Term.rename σ (s.pair t) from rfl)
      (Deriv.pair (renameDeriv σ Ds) (renameDeriv σ Dt) hv')
  | _, _, _, @Deriv.letPair _ Γ Δ s t A B _ d x y hxy hx hy hxΔ hyΔ Ds Dt hv =>
    have hEq : shiftCtx d (renameCtx σ Γ) ++ renameCtx σ Δ =
        renameCtx σ (shiftCtx d Γ ++ Δ) := by
      rw [renameCtx_append, renameCtx_shiftCtx]
    have hv' : CtxValid (shiftCtx d (renameCtx σ Γ) ++ renameCtx σ Δ) := by
      rw [hEq]; exact ctxValid_renameCtx_of_injective σ.injective hv
    have hCtxDt : renameCtx σ ((x, d, A) :: (y, d, B) :: Δ) =
        (σ x, d, A) :: (σ y, d, B) :: renameCtx σ Δ :=
      (renameCtx_cons σ x d A _).trans
        (congrArg ((σ x, d, A) :: ·) (renameCtx_cons σ y d B Δ))
    have hopen := rename_open2_fvar σ t x y
    have hxy' : σ x ≠ σ y := fun h ↦ hxy (σ.injective h)
    have hx' : σ x ∉ Term.fvSet (Term.rename σ t) := by
      rw [Term.fvSet_rename]; simp [hx, σ.injective.eq_iff]
    have hy' : σ y ∉ Term.fvSet (Term.rename σ t) := by
      rw [Term.fvSet_rename]; simp [hy, σ.injective.eq_iff]
    have hxΔ' : σ x ∉ ctxVars (renameCtx σ Δ) := by
      rw [ctxVars_renameCtx]; simp [hxΔ, σ.injective.eq_iff]
    have hyΔ' : σ y ∉ ctxVars (renameCtx σ Δ) := by
      rw [ctxVars_renameCtx]; simp [hyΔ, σ.injective.eq_iff]
    castDeriv hEq
      (show (Term.rename σ s).letPair (Term.rename σ t) = Term.rename σ (s.letPair t) from rfl)
      (Deriv.letPair d (σ x) (σ y) hxy' hx' hy' hxΔ' hyΔ'
        (renameDeriv σ Ds) (castDeriv hCtxDt hopen (renameDeriv σ Dt)) hv')
  | _, _, _, @Deriv.box _ Γ t _ d Dt =>
    have hEq : shiftCtx d (renameCtx σ Γ) = renameCtx σ (shiftCtx d Γ) :=
      (renameCtx_shiftCtx σ d Γ).symm
    castDeriv hEq
      (show Term.box d (Term.rename σ t) = Term.rename σ (.box d t) from rfl)
      (Deriv.box d (renameDeriv σ Dt))
  | _, _, _, @Deriv.letBox _ Γ Δ s t A _ d e x hx hxΔ Ds Dt hv =>
    have hEq : shiftCtx (e - d) (renameCtx σ Γ) ++ renameCtx σ Δ =
        renameCtx σ (shiftCtx (e - d) Γ ++ Δ) := by
      rw [renameCtx_append, renameCtx_shiftCtx]
    have hv' : CtxValid (shiftCtx (e - d) (renameCtx σ Γ) ++ renameCtx σ Δ) := by
      rw [hEq]; exact ctxValid_renameCtx_of_injective σ.injective hv
    have hCtxDt : renameCtx σ ((x, e, A) :: Δ) = (σ x, e, A) :: renameCtx σ Δ :=
      renameCtx_cons σ x e A Δ
    have hopen := rename_open1_fvar σ t x
    have hx' : σ x ∉ Term.fvSet (Term.rename σ t) := by
      rw [Term.fvSet_rename]; simp [hx, σ.injective.eq_iff]
    have hxΔ' : σ x ∉ ctxVars (renameCtx σ Δ) := by
      rw [ctxVars_renameCtx]; simp [hxΔ, σ.injective.eq_iff]
    castDeriv hEq
      (show Term.letBox d (Term.rename σ s) (Term.rename σ t) =
          Term.rename σ (.letBox d s t) from rfl)
      (Deriv.letBox d e (σ x) hx' hxΔ'
        (renameDeriv σ Ds) (castDeriv hCtxDt hopen (renameDeriv σ Dt)) hv')

lemma size_renameDeriv (σ : Equiv.Perm Var) :
    ∀ {Γ : Ctx chip} {t : Term chip} {A : Ty chip} (D : Deriv chip Γ t A),
      (renameDeriv σ D).size = D.size
  | _, _, _, .exchange D => by
    simp only [renameDeriv, size_castDeriv, Deriv.size, size_renameDeriv σ D]
  | _, _, _, .var _ _ => by simp only [renameDeriv, size_castDeriv, Deriv.size]
  | _, _, _, .unit => by simp only [renameDeriv, size_castDeriv, Deriv.size]
  | _, _, _, .letUnit _ Ds Dt _ => by
    simp only [renameDeriv, size_castDeriv, Deriv.size, size_renameDeriv σ Ds,
      size_renameDeriv σ Dt]
  | _, _, _, .gate _ _ _ Ds _ => by
    simp only [renameDeriv, size_castDeriv, Deriv.size]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ size_renameDeriv σ (Ds i)
  | _, _, _, .pair Ds Dt _ => by
    simp only [renameDeriv, size_castDeriv, Deriv.size, size_renameDeriv σ Ds,
      size_renameDeriv σ Dt]
  | _, _, _, .letPair _ _ _ _ _ _ _ _ Ds Dt _ => by
    simp only [renameDeriv, size_castDeriv, Deriv.size, size_renameDeriv σ Ds,
      size_renameDeriv σ Dt]
  | _, _, _, .box _ Dt => by
    simp only [renameDeriv, size_castDeriv, Deriv.size, size_renameDeriv σ Dt]
  | _, _, _, .letBox _ _ _ _ _ Ds Dt _ => by
    simp only [renameDeriv, size_castDeriv, Deriv.size, size_renameDeriv σ Ds,
      size_renameDeriv σ Dt]

/-- Equivariance of `interpDeriv` under variable permutations (`σ : Equiv.Perm Var`). -/
lemma interpDeriv_renameDeriv (M : ChipModel.{u, w₁, w₂} chip) (σ : Equiv.Perm Var) :
    ∀ {Γ : Ctx chip} {t : Term chip} {A : Ty chip} (D : Deriv chip Γ t A),
      interpDeriv M (renameDeriv σ D) =
        eqToHom (interpCtx_renameCtx M σ Γ) ≫ interpDeriv M D
  | _, _, _, @Deriv.exchange _ Γ₁ Γ₂ x y d e A B C t D => by
    have hnd : (Γ₁ ++ (y, e, B) :: (x, d, A) :: Γ₂).Nodup :=
      (Deriv.exchange D).ctxValid.of_map
    have hp : (Γ₁ ++ (y, e, B) :: (x, d, A) :: Γ₂).Perm
        (Γ₁ ++ (x, d, A) :: (y, e, B) :: Γ₂) :=
      (List.Perm.swap (x, d, A) (y, e, B) Γ₂).append_left Γ₁
    have hren := ctxPermIso_renameCtx M σ hp hnd
    have h1 : renameCtx σ (Γ₁ ++ (y, e, B) :: (x, d, A) :: Γ₂) =
        renameCtx σ Γ₁ ++ (σ y, e, B) :: (σ x, d, A) :: renameCtx σ Γ₂ := by
      simp [renameCtx_append, renameCtx_cons]
    have h2 : renameCtx σ (Γ₁ ++ (x, d, A) :: (y, e, B) :: Γ₂) =
        renameCtx σ Γ₁ ++ (σ x, d, A) :: (σ y, e, B) :: renameCtx σ Γ₂ := by
      simp [renameCtx_append, renameCtx_cons]
    dsimp only [renameDeriv]
    rw [interpDeriv_castDeriv, interpDeriv, interpDeriv_castDeriv, interpDeriv_renameDeriv M σ D,
      interpDeriv]
    have hP : eqToHom (congrArg (interpCtx M) h1) ≫
        (ctxPermIso M ((List.Perm.swap (σ x, d, A) (σ y, e, B) (renameCtx σ Γ₂)).append_left
          (renameCtx σ Γ₁))).hom ≫
        eqToHom (congrArg (interpCtx M) h2.symm) =
        (ctxPermIso M (renameCtx_perm σ hp)).hom := by
      rw [ctxPermIso_congr M h1 h2 (renameCtx_perm σ hp)]
    calc eqToHom (congrArg (interpCtx M) h1) ≫
          (ctxPermIso M _).hom ≫
          eqToHom (congrArg (interpCtx M) h2.symm) ≫
          eqToHom (interpCtx_renameCtx M σ _) ≫ interpDeriv M D
        = ((eqToHom (congrArg (interpCtx M) h1) ≫
            (ctxPermIso M _).hom ≫
            eqToHom (congrArg (interpCtx M) h2.symm)) ≫
            eqToHom (interpCtx_renameCtx M σ _)) ≫ interpDeriv M D := by
          simp only [Category.assoc]
      _ = (eqToHom (interpCtx_renameCtx M σ _) ≫ (ctxPermIso M hp).hom) ≫ interpDeriv M D := by
          rw [hP, ← hren]
      _ = eqToHom (interpCtx_renameCtx M σ _) ≫ (ctxPermIso M hp).hom ≫ interpDeriv M D := by
          simp only [Category.assoc]
  | _, _, _, .var x A => by
    dsimp only [renameDeriv]
    rw [interpDeriv_castDeriv, interpDeriv, interpDeriv]
  | _, _, _, .unit => by
    dsimp only [renameDeriv]
    rw [interpDeriv_castDeriv, interpDeriv]
  | _, _, _, @Deriv.letUnit _ Γ Δ s t A d Ds Dt hv => by
    have hEq : renameCtx σ (shiftCtx d Γ ++ Δ) = shiftCtx d (renameCtx σ Γ) ++ renameCtx σ Δ := by
      rw [renameCtx_append, renameCtx_shiftCtx]
    dsimp only [renameDeriv]
    rw [interpDeriv_castDeriv, interpDeriv, interpDeriv_renameDeriv M σ Ds,
      interpDeriv_renameDeriv M σ Dt, interpDeriv]
    have hApp := interpCtxAppendIso_renameCtx M σ (shiftCtx d Γ) Δ
    have hSh := ctxShiftIso_renameCtx M σ d Γ
    have hEqA : eqToHom (congrArg (interpCtx M) hEq) ≫
        (interpCtxAppendIso M (shiftCtx d (renameCtx σ Γ)) (renameCtx σ Δ)).hom ≫
        (eqToHom (show interpCtx M (shiftCtx d (renameCtx σ Γ)) =
          interpCtx M (shiftCtx d Γ) from by
            rw [← renameCtx_shiftCtx]; exact interpCtx_renameCtx M σ _) ⊗ₘ
          eqToHom (interpCtx_renameCtx M σ Δ)) =
        eqToHom (interpCtx_renameCtx M σ (shiftCtx d Γ ++ Δ)) ≫
          (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom := by
      have hGen : ∀ (X : Ctx chip) (hX : X = renameCtx σ (shiftCtx d Γ)),
          eqToHom (show interpCtx M (renameCtx σ (shiftCtx d Γ ++ Δ)) =
            interpCtx M (X ++ renameCtx σ Δ) from by rw [hX, renameCtx_append]) ≫
          (interpCtxAppendIso M X (renameCtx σ Δ)).hom ≫
          (eqToHom (show interpCtx M X = interpCtx M (shiftCtx d Γ) from by
            rw [hX]; exact interpCtx_renameCtx M σ _) ⊗ₘ
            eqToHom (interpCtx_renameCtx M σ Δ)) =
          eqToHom (interpCtx_renameCtx M σ (shiftCtx d Γ ++ Δ)) ≫
            (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom := by
        rintro _ rfl
        rw [← hApp, ← Category.assoc, eqToHom_trans]
      exact hGen (shiftCtx d (renameCtx σ Γ)) (renameCtx_shiftCtx σ d Γ).symm
    have hL : ((ctxShiftIso M d (renameCtx σ Γ)).hom ≫
          (M.act d).map (eqToHom (interpCtx_renameCtx M σ Γ) ≫ interpDeriv M Ds) ≫
          Functor.OplaxMonoidal.η (M.act d)) =
        eqToHom (show interpCtx M (shiftCtx d (renameCtx σ Γ)) =
          interpCtx M (shiftCtx d Γ) from by
            rw [← renameCtx_shiftCtx]; exact interpCtx_renameCtx M σ _) ≫
        (ctxShiftIso M d Γ).hom ≫ (M.act d).map (interpDeriv M Ds) ≫
        Functor.OplaxMonoidal.η (M.act d) := by
      rw [(M.act d).map_comp, ← Category.assoc, ← Category.assoc, ← hSh]
      simp only [Category.assoc]
    rw [hL, ← MonoidalCategory.leftUnitor_naturality_assoc (eqToHom (interpCtx_renameCtx M σ Δ)),
      ← Category.assoc (_ ▷ _), ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, ← Category.comp_id (eqToHom (interpCtx_renameCtx M σ Δ)),
      ← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    rw [← Category.assoc (interpCtxAppendIso _ _ _).hom,
      ← Category.assoc (eqToHom (congrArg (interpCtx M) hEq)), hEqA]
    simp only [Category.assoc, tensorHom_id]
  | _, _, _, .gate g Γs ts Ds hv => by
    let d : ℤ := -(chip.duration g : ℤ)
    have hEq : renameCtx σ (concatCtx fun i ↦ shiftCtx d (Γs i)) =
        concatCtx fun i ↦ shiftCtx d (renameCtx σ (Γs i)) := by
      rw [renameCtx_concatCtx]
      congr 1; funext i; exact renameCtx_shiftCtx σ d (Γs i)
    dsimp only [renameDeriv]
    rw [interpDeriv_castDeriv, interpDeriv, interpDeriv]
    have hC := ctxConcatIso_renameCtx M σ (fun i ↦ shiftCtx d (Γs i))
    have hC' : eqToHom (congrArg (interpCtx M) hEq) ≫
        (ctxConcatIso M (fun i ↦ shiftCtx d (renameCtx σ (Γs i)))).hom ≫
        tensorHomFn (fun i ↦ eqToHom (show interpCtx M (shiftCtx d (renameCtx σ (Γs i))) =
          interpCtx M (shiftCtx d (Γs i)) from by
            rw [← renameCtx_shiftCtx]; exact interpCtx_renameCtx M σ _)) =
        eqToHom (interpCtx_renameCtx M σ (concatCtx fun i ↦ shiftCtx d (Γs i))) ≫
          (ctxConcatIso M (fun i ↦ shiftCtx d (Γs i))).hom := by
      have hGen : ∀ (Fs : Fin (chip.arity g) → Ctx chip)
          (hF : Fs = fun i ↦ renameCtx σ (shiftCtx d (Γs i))),
          eqToHom (show interpCtx M (renameCtx σ (concatCtx fun i ↦ shiftCtx d (Γs i))) =
            interpCtx M (concatCtx Fs) from by rw [hF, ← renameCtx_concatCtx]) ≫
          (ctxConcatIso M Fs).hom ≫
          tensorHomFn (fun i ↦ eqToHom (show interpCtx M (Fs i) =
            interpCtx M (shiftCtx d (Γs i)) from by
              rw [hF]; exact interpCtx_renameCtx M σ _)) =
          eqToHom (interpCtx_renameCtx M σ (concatCtx fun i ↦ shiftCtx d (Γs i))) ≫
            (ctxConcatIso M (fun i ↦ shiftCtx d (Γs i))).hom := by
        rintro _ rfl
        rw [← hC, ← Category.assoc, eqToHom_trans]
      exact hGen (fun i ↦ shiftCtx d (renameCtx σ (Γs i)))
        (funext fun i ↦ (renameCtx_shiftCtx σ d (Γs i)).symm)
    have hFun : tensorHomFn (fun i ↦ (ctxShiftIso M d (renameCtx σ (Γs i))).hom ≫
          (M.act d).map (interpDeriv M (renameDeriv σ (Ds i)))) =
        tensorHomFn (fun i ↦ eqToHom (show interpCtx M (shiftCtx d (renameCtx σ (Γs i))) =
          interpCtx M (shiftCtx d (Γs i)) from by
            rw [← renameCtx_shiftCtx]; exact interpCtx_renameCtx M σ _)) ≫
        tensorHomFn (fun i ↦ (ctxShiftIso M d (Γs i)).hom ≫
          (M.act d).map (interpDeriv M (Ds i))) := by
      rw [← tensorHomFn_comp]
      congr 1; funext i
      rw [interpDeriv_renameDeriv M σ (Ds i), (M.act d).map_comp, ← Category.assoc,
        ← ctxShiftIso_renameCtx M σ d (Γs i), Category.assoc]
    dsimp only [d] at hC' hFun
    rw [hFun]
    calc eqToHom (congrArg (interpCtx M) hEq) ≫
          (ctxConcatIso M (fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (renameCtx σ (Γs i)))).hom ≫
          ((tensorHomFn fun i ↦ eqToHom (show interpCtx M (shiftCtx (-(chip.duration g : ℤ))
              (renameCtx σ (Γs i))) = interpCtx M (shiftCtx (-(chip.duration g : ℤ)) (Γs i)) from by
              rw [← renameCtx_shiftCtx]; exact interpCtx_renameCtx M σ _)) ≫
            tensorHomFn fun i ↦ (ctxShiftIso M (-(chip.duration g : ℤ)) (Γs i)).hom ≫
              (M.act (-(chip.duration g : ℤ))).map (interpDeriv M (Ds i))) ≫
          (tensorObjFnIso (M.act (-(chip.duration g : ℤ)))
            (fun i ↦ Iso.refl ((M.act (-(chip.duration g : ℤ))).obj
              (M.interpQubit (chip.qubits g i))))).inv ≫
          M.interpGate g ≫ eqToHom (interpTy_gateOutTy M g).symm
        = (eqToHom (congrArg (interpCtx M) hEq) ≫
            (ctxConcatIso M (fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (renameCtx σ (Γs i)))).hom ≫
            tensorHomFn fun i ↦ eqToHom (show interpCtx M (shiftCtx (-(chip.duration g : ℤ))
              (renameCtx σ (Γs i))) = interpCtx M (shiftCtx (-(chip.duration g : ℤ)) (Γs i)) from by
              rw [← renameCtx_shiftCtx]; exact interpCtx_renameCtx M σ _)) ≫
          (tensorHomFn fun i ↦ (ctxShiftIso M (-(chip.duration g : ℤ)) (Γs i)).hom ≫
              (M.act (-(chip.duration g : ℤ))).map (interpDeriv M (Ds i))) ≫
          (tensorObjFnIso (M.act (-(chip.duration g : ℤ)))
            (fun i ↦ Iso.refl ((M.act (-(chip.duration g : ℤ))).obj
              (M.interpQubit (chip.qubits g i))))).inv ≫
          M.interpGate g ≫ eqToHom (interpTy_gateOutTy M g).symm := by
          simp only [Category.assoc]
      _ = eqToHom (interpCtx_renameCtx M σ _) ≫
          (ctxConcatIso M (fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Γs i))).hom ≫
          (tensorHomFn fun i ↦ (ctxShiftIso M (-(chip.duration g : ℤ)) (Γs i)).hom ≫
              (M.act (-(chip.duration g : ℤ))).map (interpDeriv M (Ds i))) ≫
          (tensorObjFnIso (M.act (-(chip.duration g : ℤ)))
            (fun i ↦ Iso.refl ((M.act (-(chip.duration g : ℤ))).obj
              (M.interpQubit (chip.qubits g i))))).inv ≫
          M.interpGate g ≫ eqToHom (interpTy_gateOutTy M g).symm := by
          rw [hC', Category.assoc]
  | _, _, _, @Deriv.pair _ Γ Δ s t A B Ds Dt hv => by
    have hEq : renameCtx σ (Γ ++ Δ) = renameCtx σ Γ ++ renameCtx σ Δ := renameCtx_append σ Γ Δ
    dsimp only [renameDeriv]
    rw [interpDeriv_castDeriv, interpDeriv, interpDeriv_renameDeriv M σ Ds,
      interpDeriv_renameDeriv M σ Dt, interpDeriv]
    rw [← tensorHom_comp_tensorHom, ← Category.assoc (interpCtxAppendIso _ _ _).hom,
      ← interpCtxAppendIso_renameCtx M σ Γ Δ]
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom _), eqToHom_trans]
  | _, _, _, @Deriv.letPair _ Γ Δ s t A B C d x y hxy hx hy hxΔ hyΔ Ds Dt hv => by
    have hEq : renameCtx σ (shiftCtx d Γ ++ Δ) = shiftCtx d (renameCtx σ Γ) ++ renameCtx σ Δ := by
      rw [renameCtx_append, renameCtx_shiftCtx]
    dsimp only [renameDeriv]
    rw [interpDeriv_castDeriv, interpDeriv, interpDeriv_castDeriv,
      interpDeriv_renameDeriv M σ Ds, interpDeriv_renameDeriv M σ Dt, interpDeriv,
      eqToHom_trans_assoc]
    have hApp := interpCtxAppendIso_renameCtx M σ (shiftCtx d Γ) Δ
    have hSh := ctxShiftIso_renameCtx M σ d Γ
    have hEqA : eqToHom (congrArg (interpCtx M) hEq) ≫
        (interpCtxAppendIso M (shiftCtx d (renameCtx σ Γ)) (renameCtx σ Δ)).hom ≫
        (eqToHom (show interpCtx M (shiftCtx d (renameCtx σ Γ)) =
          interpCtx M (shiftCtx d Γ) from by
            rw [← renameCtx_shiftCtx]; exact interpCtx_renameCtx M σ _) ⊗ₘ
          eqToHom (interpCtx_renameCtx M σ Δ)) =
        eqToHom (interpCtx_renameCtx M σ (shiftCtx d Γ ++ Δ)) ≫
          (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom := by
      have hGen : ∀ (X : Ctx chip) (hX : X = renameCtx σ (shiftCtx d Γ)),
          eqToHom (show interpCtx M (renameCtx σ (shiftCtx d Γ ++ Δ)) =
            interpCtx M (X ++ renameCtx σ Δ) from by rw [hX, renameCtx_append]) ≫
          (interpCtxAppendIso M X (renameCtx σ Δ)).hom ≫
          (eqToHom (show interpCtx M X = interpCtx M (shiftCtx d Γ) from by
            rw [hX]; exact interpCtx_renameCtx M σ _) ⊗ₘ
            eqToHom (interpCtx_renameCtx M σ Δ)) =
          eqToHom (interpCtx_renameCtx M σ (shiftCtx d Γ ++ Δ)) ≫
            (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom := by
        rintro _ rfl
        rw [← hApp, ← Category.assoc, eqToHom_trans]
      exact hGen (shiftCtx d (renameCtx σ Γ)) (renameCtx_shiftCtx σ d Γ).symm
    have hL : (ctxShiftIso M d (renameCtx σ Γ)).hom ≫
          (M.act d).map (eqToHom (interpCtx_renameCtx M σ Γ) ≫ interpDeriv M Ds) ≫
          Functor.OplaxMonoidal.δ (M.act d) (interpTy M A) (interpTy M B) =
        eqToHom (show interpCtx M (shiftCtx d (renameCtx σ Γ)) =
          interpCtx M (shiftCtx d Γ) from by
            rw [← renameCtx_shiftCtx]; exact interpCtx_renameCtx M σ _) ≫
        (ctxShiftIso M d Γ).hom ≫ (M.act d).map (interpDeriv M Ds) ≫
        Functor.OplaxMonoidal.δ (M.act d) (interpTy M A) (interpTy M B) := by
      rw [(M.act d).map_comp, ← Category.assoc, ← Category.assoc, ← hSh]
      simp only [Category.assoc]
    have hEqDt : eqToHom (show interpCtx M ((σ x, d, A) :: (σ y, d, B) :: renameCtx σ Δ) =
          interpCtx M ((x, d, A) :: (y, d, B) :: Δ) from by
            have := interpCtx_renameCtx M σ ((x, d, A) :: (y, d, B) :: Δ)
            simpa only [renameCtx_cons] using this) =
        (M.act d).obj (interpTy M A) ◁
          ((M.act d).obj (interpTy M B) ◁ eqToHom (interpCtx_renameCtx M σ Δ)) := by
      simp only [whiskerLeft_eqToHom]
    rw [hL, hEqDt, ← Category.assoc (α_ _ _ _).hom,
      ← MonoidalCategory.associator_naturality_right, ← Category.assoc (_ ▷ _),
      ← tensorHom_id, ← id_tensorHom, ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id,
      ← Category.comp_id (eqToHom (interpCtx_renameCtx M σ Δ)), ← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    rw [← Category.assoc (interpCtxAppendIso _ _ _).hom,
      ← Category.assoc (eqToHom (congrArg (interpCtx M) hEq)), hEqA]
    simp only [Category.assoc, tensorHom_id]
  | _, _, _, @Deriv.box _ Γ t A d Dt => by
    have hEq : renameCtx σ (shiftCtx d Γ) = shiftCtx d (renameCtx σ Γ) :=
      renameCtx_shiftCtx σ d Γ
    dsimp only [renameDeriv]
    rw [interpDeriv_castDeriv, interpDeriv, interpDeriv_renameDeriv M σ Dt, interpDeriv,
      (M.act d).map_comp, ← Category.assoc (ctxShiftIso _ _ _).hom,
      ← ctxShiftIso_renameCtx M σ d Γ]
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom _), eqToHom_trans]
  | _, _, _, @Deriv.letBox _ Γ Δ s t A B d e x hx hxΔ Ds Dt hv => by
    have hEq : renameCtx σ (shiftCtx (e - d) Γ ++ Δ) =
        shiftCtx (e - d) (renameCtx σ Γ) ++ renameCtx σ Δ := by
      rw [renameCtx_append, renameCtx_shiftCtx]
    dsimp only [renameDeriv]
    rw [interpDeriv_castDeriv, interpDeriv, interpDeriv_castDeriv,
      interpDeriv_renameDeriv M σ Ds, interpDeriv_renameDeriv M σ Dt, interpDeriv,
      eqToHom_trans_assoc]
    have hApp := interpCtxAppendIso_renameCtx M σ (shiftCtx (e - d) Γ) Δ
    have hSh := ctxShiftIso_renameCtx M σ (e - d) Γ
    have hEqA : eqToHom (congrArg (interpCtx M) hEq) ≫
        (interpCtxAppendIso M (shiftCtx (e - d) (renameCtx σ Γ)) (renameCtx σ Δ)).hom ≫
        (eqToHom (show interpCtx M (shiftCtx (e - d) (renameCtx σ Γ)) =
          interpCtx M (shiftCtx (e - d) Γ) from by
            rw [← renameCtx_shiftCtx]; exact interpCtx_renameCtx M σ _) ⊗ₘ
          eqToHom (interpCtx_renameCtx M σ Δ)) =
        eqToHom (interpCtx_renameCtx M σ (shiftCtx (e - d) Γ ++ Δ)) ≫
          (interpCtxAppendIso M (shiftCtx (e - d) Γ) Δ).hom := by
      have hGen : ∀ (X : Ctx chip) (hX : X = renameCtx σ (shiftCtx (e - d) Γ)),
          eqToHom (show interpCtx M (renameCtx σ (shiftCtx (e - d) Γ ++ Δ)) =
            interpCtx M (X ++ renameCtx σ Δ) from by rw [hX, renameCtx_append]) ≫
          (interpCtxAppendIso M X (renameCtx σ Δ)).hom ≫
          (eqToHom (show interpCtx M X = interpCtx M (shiftCtx (e - d) Γ) from by
            rw [hX]; exact interpCtx_renameCtx M σ _) ⊗ₘ
            eqToHom (interpCtx_renameCtx M σ Δ)) =
          eqToHom (interpCtx_renameCtx M σ (shiftCtx (e - d) Γ ++ Δ)) ≫
            (interpCtxAppendIso M (shiftCtx (e - d) Γ) Δ).hom := by
        rintro _ rfl
        rw [← hApp, ← Category.assoc, eqToHom_trans]
      exact hGen (shiftCtx (e - d) (renameCtx σ Γ)) (renameCtx_shiftCtx σ (e - d) Γ).symm
    have hL : (ctxShiftIso M (e - d) (renameCtx σ Γ)).hom ≫
          (M.act (e - d)).map (eqToHom (interpCtx_renameCtx M σ Γ) ≫ interpDeriv M Ds) ≫
          (M.actMulEq (sub_add_cancel e d)).hom.app (interpTy M A) =
        eqToHom (show interpCtx M (shiftCtx (e - d) (renameCtx σ Γ)) =
          interpCtx M (shiftCtx (e - d) Γ) from by
            rw [← renameCtx_shiftCtx]; exact interpCtx_renameCtx M σ _) ≫
        (ctxShiftIso M (e - d) Γ).hom ≫ (M.act (e - d)).map (interpDeriv M Ds) ≫
        (M.actMulEq (sub_add_cancel e d)).hom.app (interpTy M A) := by
      rw [(M.act (e - d)).map_comp, ← Category.assoc, ← Category.assoc, ← hSh]
      simp only [Category.assoc]
    have hEqDt : eqToHom (show interpCtx M ((σ x, e, A) :: renameCtx σ Δ) =
          interpCtx M ((x, e, A) :: Δ) from by
            have := interpCtx_renameCtx M σ ((x, e, A) :: Δ)
            simpa only [renameCtx_cons] using this) =
        (M.act e).obj (interpTy M A) ◁ eqToHom (interpCtx_renameCtx M σ Δ) := by
      simp only [whiskerLeft_eqToHom]
    rw [hL, hEqDt, ← Category.assoc (_ ▷ _), ← tensorHom_id, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
      ← Category.comp_id (eqToHom (interpCtx_renameCtx M σ Δ)), ← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    rw [← Category.assoc (interpCtxAppendIso _ _ _).hom,
      ← Category.assoc (eqToHom (congrArg (interpCtx M) hEq)), hEqA]
    simp only [Category.assoc, tensorHom_id]

/-! ### Unit-like types, contexts, and derivation uniqueness -/

/-- Canonical isomorphism `[[A]] ≅ I` for a unit-like type `A`. -/
def unitIso (M : ChipModel.{u, w₁, w₂} chip) :
    (A : Ty chip) → IsUnitLike A → (interpTy M A ≅ 𝟙_ M.Obj)
  | .unit, _ => Iso.refl (𝟙_ M.Obj)
  | .qubit q, h => absurd h (not_isUnitLike_qubit q)
  | .tensor A B, h =>
    (unitIso M A (isUnitLike_tensor_iff.mp h).1 ⊗ᵢ unitIso M B (isUnitLike_tensor_iff.mp h).2) ≪≫
      λ_ (𝟙_ M.Obj)
  | .box d A, h =>
    (M.act d).mapIso (unitIso M A (isUnitLike_box_iff.mp h)) ≪≫
      (Functor.Monoidal.εIso (M.act d)).symm

/-- Canonical isomorphism `[[Γ]] ≅ I` for a context whose entries are all unit-like. -/
def ctxUnitIso (M : ChipModel.{u, w₁, w₂} chip) :
    (Γ : Ctx chip) → (∀ e ∈ Γ, IsUnitLike e.2.2) → (interpCtx M Γ ≅ 𝟙_ M.Obj)
  | [], _ => Iso.refl (𝟙_ M.Obj)
  | (_, c, A) :: Γ, h =>
    (((M.act c).mapIso (unitIso M A (h _ List.mem_cons_self)) ≪≫
      (Functor.Monoidal.εIso (M.act c)).symm) ⊗ᵢ
      ctxUnitIso M Γ (fun e he ↦ h e (List.mem_cons_of_mem _ he))) ≪≫
      λ_ (𝟙_ M.Obj)

lemma unitIso_unit_inv (M : ChipModel.{u, w₁, w₂} chip)
    (h : IsUnitLike (Ty.unit (chip := chip))) :
    (unitIso M .unit h).inv = 𝟙 (𝟙_ M.Obj) := by
  rfl

lemma unitIso_tensor_inv (M : ChipModel.{u, w₁, w₂} chip) {A B : Ty chip}
    (h : IsUnitLike (.tensor A B)) :
    (unitIso M (.tensor A B) h).inv =
      (λ_ (𝟙_ M.Obj)).inv ≫
        ((unitIso M A (isUnitLike_tensor_iff.mp h).1).inv ⊗ₘ
          (unitIso M B (isUnitLike_tensor_iff.mp h).2).inv) := by
  rfl

lemma unitIso_box_inv (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ) {A : Ty chip}
    (h : IsUnitLike (.box d A)) :
    (unitIso M (.box d A) h).inv =
      Functor.LaxMonoidal.ε (M.act d) ≫
        (M.act d).map (unitIso M A (isUnitLike_box_iff.mp h)).inv := by
  rfl

lemma ctxUnitIso_nil_hom (M : ChipModel.{u, w₁, w₂} chip)
    (h : ∀ e ∈ ([] : Ctx chip), IsUnitLike e.2.2) :
    (ctxUnitIso M [] h).hom = 𝟙 (𝟙_ M.Obj) := by
  rfl

lemma ctxUnitIso_cons_hom (M : ChipModel.{u, w₁, w₂} chip) (x : Var) (c : ℤ)
    (A : Ty chip) (Γ : Ctx chip) (h : ∀ e ∈ (x, c, A) :: Γ, IsUnitLike e.2.2) :
    (ctxUnitIso M ((x, c, A) :: Γ) h).hom =
      (((M.act c).map (unitIso M A (h _ List.mem_cons_self)).hom ≫
        Functor.OplaxMonoidal.η (M.act c)) ⊗ₘ
        (ctxUnitIso M Γ (fun e he ↦ h e (List.mem_cons_of_mem _ he))).hom) ≫
        (λ_ (𝟙_ M.Obj)).hom := by
  rfl

private lemma multiset_add_eq_zero_iff {α : Type*} {s t : Multiset α} :
    s + t = 0 ↔ s = 0 ∧ t = 0 := by
  simp [Multiset.eq_zero_iff_forall_notMem, forall_and]

lemma ctxQubits_eq_zero_iff {Γ : Ctx chip} :
    ctxQubits Γ = 0 ↔ ∀ e ∈ Γ, IsUnitLike e.2.2 := by
  induction Γ with
  | nil => simp
  | cons a Γ ih =>
    rcases a with ⟨x, c, A⟩
    simp only [ctxQubits_cons, multiset_add_eq_zero_iff, ih, List.mem_cons, forall_eq_or_imp,
      isUnitLike_iff]

lemma Deriv.ctxUnitLike {Γ : Ctx chip} {t : Term chip} {A : Ty chip}
    (D : Deriv chip Γ t A) (hA : IsUnitLike A) : ∀ e ∈ Γ, IsUnitLike e.2.2 :=
  ctxQubits_eq_zero_iff.mp (D.ctxQubits_eq_tyQubits.trans hA)

private lemma monoidal_braiding_unit_unit {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] :
    (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
  apply (cancel_mono (λ_ (𝟙_ C)).hom).mp
  rw [braiding_leftUnitor, Category.id_comp, MonoidalCategory.unitors_equal]

lemma monoidal_μ_leftUnitor_η {C D : Type*} [Category C] [MonoidalCategory C]
    [Category D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] :
    Functor.LaxMonoidal.μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom ≫
        Functor.OplaxMonoidal.η F =
      (Functor.OplaxMonoidal.η F ⊗ₘ Functor.OplaxMonoidal.η F) ≫ (λ_ (𝟙_ D)).hom := by
  have hL : (Functor.LaxMonoidal.ε F ⊗ₘ Functor.LaxMonoidal.ε F) ≫
      Functor.LaxMonoidal.μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom ≫
      Functor.OplaxMonoidal.η F = (λ_ (𝟙_ D)).hom := by
    have hlu := Functor.LaxMonoidal.left_unitality F (𝟙_ C)
    calc (Functor.LaxMonoidal.ε F ⊗ₘ Functor.LaxMonoidal.ε F) ≫
          Functor.LaxMonoidal.μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom ≫
          Functor.OplaxMonoidal.η F
        = ((𝟙 (𝟙_ D) ⊗ₘ Functor.LaxMonoidal.ε F) ≫
            (Functor.LaxMonoidal.ε F ▷ F.obj (𝟙_ C)) ≫
            Functor.LaxMonoidal.μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom) ≫
          Functor.OplaxMonoidal.η F := by
          rw [← tensorHom_id, ← Category.assoc, ← Category.assoc, ← Category.assoc,
            tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
          simp only [Category.assoc]
      _ = ((𝟙_ D ◁ Functor.LaxMonoidal.ε F) ≫ (λ_ (F.obj (𝟙_ C))).hom) ≫
          Functor.OplaxMonoidal.η F := by
          rw [id_tensorHom, ← hlu]
      _ = (λ_ (𝟙_ D)).hom ≫ Functor.LaxMonoidal.ε F ≫ Functor.OplaxMonoidal.η F := by
          rw [MonoidalCategory.leftUnitor_naturality, Category.assoc]
      _ = (λ_ (𝟙_ D)).hom := by rw [Functor.Monoidal.ε_η, Category.comp_id]
  have hinv : (Functor.OplaxMonoidal.η F ⊗ₘ Functor.OplaxMonoidal.η F) ≫
      (Functor.LaxMonoidal.ε F ⊗ₘ Functor.LaxMonoidal.ε F) = 𝟙 _ := by
    rw [tensorHom_comp_tensorHom, Functor.Monoidal.η_ε, id_tensorHom_id]
  calc Functor.LaxMonoidal.μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom ≫
        Functor.OplaxMonoidal.η F
      = ((Functor.OplaxMonoidal.η F ⊗ₘ Functor.OplaxMonoidal.η F) ≫
          (Functor.LaxMonoidal.ε F ⊗ₘ Functor.LaxMonoidal.ε F)) ≫
        Functor.LaxMonoidal.μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom ≫
        Functor.OplaxMonoidal.η F := by rw [hinv, Category.id_comp]
    _ = (Functor.OplaxMonoidal.η F ⊗ₘ Functor.OplaxMonoidal.η F) ≫ (λ_ (𝟙_ D)).hom := by
        rw [Category.assoc, hL]

private lemma monoidal_leftUnitor_assoc_unit {C : Type*} [Category C] [MonoidalCategory C] :
    (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).hom ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom =
      (𝟙_ C ◁ (λ_ (𝟙_ C)).hom) ≫ (λ_ (𝟙_ C)).hom := by
  have htri : (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).hom ▷ 𝟙_ C) =
      𝟙_ C ◁ (λ_ (𝟙_ C)).hom := by
    rw [show (λ_ (𝟙_ C)).hom ▷ 𝟙_ C = (ρ_ (𝟙_ C)).hom ▷ 𝟙_ C by rw [MonoidalCategory.unitors_equal],
      ← MonoidalCategory.triangle, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, htri]

lemma ctxUnitIso_append (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ (Γ Δ : Ctx chip) (hΓ : ∀ e ∈ Γ, IsUnitLike e.2.2) (hΔ : ∀ e ∈ Δ, IsUnitLike e.2.2),
      (interpCtxAppendIso M Γ Δ).hom ≫
        ((ctxUnitIso M Γ hΓ).hom ⊗ₘ (ctxUnitIso M Δ hΔ).hom) ≫ (λ_ (𝟙_ M.Obj)).hom =
      (ctxUnitIso M (Γ ++ Δ) (fun e he ↦ (List.mem_append.mp he).elim (hΓ e) (hΔ e))).hom
  | [], Δ, _, hΔ => by
    rw [interpCtxAppendIso_nil_hom]
    change (λ_ (interpCtx M Δ)).inv ≫ (𝟙 (𝟙_ M.Obj) ⊗ₘ (ctxUnitIso M Δ hΔ).hom) ≫
        (λ_ (𝟙_ M.Obj)).hom = (ctxUnitIso M Δ hΔ).hom
    rw [id_tensorHom, MonoidalCategory.leftUnitor_naturality, Iso.inv_hom_id_assoc]
  | (x, c, A) :: Γ, Δ, hΓ, hΔ => by
    have hΓ' : ∀ e ∈ Γ, IsUnitLike e.2.2 := fun e he ↦ hΓ e (List.mem_cons_of_mem _ he)
    have ih := ctxUnitIso_append M Γ Δ hΓ' hΔ
    let f : (M.act c).obj (interpTy M A) ⟶ 𝟙_ M.Obj :=
      (M.act c).map (unitIso M A (hΓ _ List.mem_cons_self)).hom ≫
        Functor.OplaxMonoidal.η (M.act c)
    rw [interpCtxAppendIso_cons_hom]
    change (((M.act c).obj (interpTy M A) ◁ (interpCtxAppendIso M Γ Δ).hom) ≫
        (α_ ((M.act c).obj (interpTy M A)) (interpCtx M Γ) (interpCtx M Δ)).inv) ≫
        (((f ⊗ₘ (ctxUnitIso M Γ hΓ').hom) ≫ (λ_ (𝟙_ M.Obj)).hom) ⊗ₘ (ctxUnitIso M Δ hΔ).hom) ≫
        (λ_ (𝟙_ M.Obj)).hom =
      (f ⊗ₘ (ctxUnitIso M (Γ ++ Δ) _).hom) ≫ (λ_ (𝟙_ M.Obj)).hom
    calc (((M.act c).obj (interpTy M A) ◁ (interpCtxAppendIso M Γ Δ).hom) ≫
            (α_ ((M.act c).obj (interpTy M A)) (interpCtx M Γ) (interpCtx M Δ)).inv) ≫
          (((f ⊗ₘ (ctxUnitIso M Γ hΓ').hom) ≫ (λ_ (𝟙_ M.Obj)).hom) ⊗ₘ (ctxUnitIso M Δ hΔ).hom) ≫
          (λ_ (𝟙_ M.Obj)).hom
        = ((M.act c).obj (interpTy M A) ◁ (interpCtxAppendIso M Γ Δ).hom) ≫
          ((α_ ((M.act c).obj (interpTy M A)) (interpCtx M Γ) (interpCtx M Δ)).inv ≫
            ((f ⊗ₘ (ctxUnitIso M Γ hΓ').hom) ⊗ₘ (ctxUnitIso M Δ hΔ).hom)) ≫
          ((λ_ (𝟙_ M.Obj)).hom ▷ 𝟙_ M.Obj) ≫ (λ_ (𝟙_ M.Obj)).hom := by
          have hSplit :
              ((f ⊗ₘ (ctxUnitIso M Γ hΓ').hom) ≫ (λ_ (𝟙_ M.Obj)).hom) ⊗ₘ (ctxUnitIso M Δ hΔ).hom =
              ((f ⊗ₘ (ctxUnitIso M Γ hΓ').hom) ⊗ₘ (ctxUnitIso M Δ hΔ).hom) ≫
                ((λ_ (𝟙_ M.Obj)).hom ▷ 𝟙_ M.Obj) := by
            rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
          rw [hSplit]
          simp only [Category.assoc]
      _ = ((M.act c).obj (interpTy M A) ◁ (interpCtxAppendIso M Γ Δ).hom) ≫
          (f ⊗ₘ ((ctxUnitIso M Γ hΓ').hom ⊗ₘ (ctxUnitIso M Δ hΔ).hom)) ≫
          (α_ (𝟙_ M.Obj) (𝟙_ M.Obj) (𝟙_ M.Obj)).inv ≫
          ((λ_ (𝟙_ M.Obj)).hom ▷ 𝟙_ M.Obj) ≫ (λ_ (𝟙_ M.Obj)).hom := by
          rw [← MonoidalCategory.associator_inv_naturality]; simp only [Category.assoc]
      _ = (f ⊗ₘ ((interpCtxAppendIso M Γ Δ).hom ≫
            ((ctxUnitIso M Γ hΓ').hom ⊗ₘ (ctxUnitIso M Δ hΔ).hom) ≫ (λ_ (𝟙_ M.Obj)).hom)) ≫
          (λ_ (𝟙_ M.Obj)).hom := by
          rw [monoidal_leftUnitor_assoc_unit, ← id_tensorHom, ← id_tensorHom,
            ← Category.assoc (f ⊗ₘ _), tensorHom_comp_tensorHom, Category.comp_id,
            ← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]
          simp only [Category.assoc]
      _ = (f ⊗ₘ (ctxUnitIso M (Γ ++ Δ) _).hom) ≫ (λ_ (𝟙_ M.Obj)).hom := by rw [ih]

lemma ctxUnitIso_shift (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ) :
    ∀ (Γ : Ctx chip) (hΓ : ∀ e ∈ Γ, IsUnitLike e.2.2),
      (ctxShiftIso M d Γ).hom ≫ (M.act d).map (ctxUnitIso M Γ hΓ).hom ≫
          Functor.OplaxMonoidal.η (M.act d) =
        (ctxUnitIso M (shiftCtx d Γ) (fun e he ↦ by
          rcases List.mem_map.mp he with ⟨⟨x, c, A⟩, hm, rfl⟩
          exact hΓ (x, c, A) hm)).hom
  | [], _ => by
    rw [ctxShiftIso_nil_hom]
    change Functor.LaxMonoidal.ε (M.act d) ≫ (M.act d).map (𝟙 (𝟙_ M.Obj)) ≫
        Functor.OplaxMonoidal.η (M.act d) = 𝟙 (𝟙_ M.Obj)
    rw [(M.act d).map_id, Category.id_comp, Functor.Monoidal.ε_η]
  | (x, c, A) :: Γ, hΓ => by
    have hΓ' : ∀ e ∈ Γ, IsUnitLike e.2.2 := fun e he ↦ hΓ e (List.mem_cons_of_mem _ he)
    have ih := ctxUnitIso_shift M d Γ hΓ'
    have hA : IsUnitLike A := hΓ _ List.mem_cons_self
    have hHead : (M.actMul d c).inv.app (interpTy M A) ≫
        (M.act d).map ((M.act c).map (unitIso M A hA).hom ≫
          Functor.OplaxMonoidal.η (M.act c)) ≫ Functor.OplaxMonoidal.η (M.act d) =
        (M.act (d + c)).map (unitIso M A hA).hom ≫ Functor.OplaxMonoidal.η (M.act (d + c)) := by
      rw [(M.act d).map_comp, ← Category.assoc, ← Category.assoc]
      have hnat := (M.actMul d c).inv.naturality (unitIso M A hA).hom
      dsimp only [Functor.comp_map] at hnat
      rw [← hnat, Category.assoc, Category.assoc, M.actMul_inv_unit d c]
    have hShΓ' : ∀ e ∈ shiftCtx d Γ, IsUnitLike e.2.2 := by
      intro e he; rcases List.mem_map.mp he with ⟨⟨y, k, B⟩, hm, rfl⟩; exact hΓ' (y, k, B) hm
    rw [ctxShiftIso_cons_hom, ctxUnitIso_cons_hom]
    change (((M.actMul d c).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M d Γ).hom) ≫
        Functor.LaxMonoidal.μ (M.act d) ((M.act c).obj (interpTy M A)) (interpCtx M Γ)) ≫
        (M.act d).map ((((M.act c).map (unitIso M A hA).hom ≫
            Functor.OplaxMonoidal.η (M.act c)) ⊗ₘ (ctxUnitIso M Γ hΓ').hom) ≫
          (λ_ (𝟙_ M.Obj)).hom) ≫
        Functor.OplaxMonoidal.η (M.act d) =
      (((M.act (d + c)).map (unitIso M A hA).hom ≫ Functor.OplaxMonoidal.η (M.act (d + c))) ⊗ₘ
        (ctxUnitIso M (shiftCtx d Γ) hShΓ').hom) ≫ (λ_ (𝟙_ M.Obj)).hom
    rw [(M.act d).map_comp, Category.assoc, Category.assoc,
      ← Category.assoc (Functor.LaxMonoidal.μ _ _ _),
      ← Functor.LaxMonoidal.μ_natural, Category.assoc,
      monoidal_μ_leftUnitor_η (M.act d), ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom,
      ← Category.assoc, tensorHom_comp_tensorHom, Category.assoc, Category.assoc, hHead, ih]

private lemma ctxUnitIso_swapHead (M : ChipModel.{u, w₁, w₂} chip)
    {e₁ e₂ : CtxEntry chip} {Γ : Ctx chip}
    (h₁ : ∀ e ∈ e₁ :: e₂ :: Γ, IsUnitLike e.2.2)
    (h₂ : ∀ e ∈ e₂ :: e₁ :: Γ, IsUnitLike e.2.2) :
    (swapHeadIso (interpEntry M e₁) (interpEntry M e₂) (interpCtx M Γ)).hom ≫
        (ctxUnitIso M (e₂ :: e₁ :: Γ) h₂).hom =
      (ctxUnitIso M (e₁ :: e₂ :: Γ) h₁).hom := by
  rcases e₁ with ⟨x₁, c₁, A₁⟩
  rcases e₂ with ⟨x₂, c₂, A₂⟩
  have hΓ : ∀ e ∈ Γ, IsUnitLike e.2.2 :=
    fun e he ↦ h₁ e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
  let f₁ : (M.act c₁).obj (interpTy M A₁) ⟶ 𝟙_ M.Obj :=
    (M.act c₁).map (unitIso M A₁ (h₁ _ List.mem_cons_self)).hom ≫
      Functor.OplaxMonoidal.η (M.act c₁)
  let f₂ : (M.act c₂).obj (interpTy M A₂) ⟶ 𝟙_ M.Obj :=
    (M.act c₂).map (unitIso M A₂ (h₂ _ List.mem_cons_self)).hom ≫
      Functor.OplaxMonoidal.η (M.act c₂)
  let g : interpCtx M Γ ⟶ 𝟙_ M.Obj := (ctxUnitIso M Γ hΓ).hom
  change (swapHeadIso ((M.act c₁).obj (interpTy M A₁)) ((M.act c₂).obj (interpTy M A₂))
      (interpCtx M Γ)).hom ≫
      (f₂ ⊗ₘ ((f₁ ⊗ₘ g) ≫ (λ_ (𝟙_ M.Obj)).hom)) ≫ (λ_ (𝟙_ M.Obj)).hom =
    (f₁ ⊗ₘ ((f₂ ⊗ₘ g) ≫ (λ_ (𝟙_ M.Obj)).hom)) ≫ (λ_ (𝟙_ M.Obj)).hom
  have hunit : (swapHeadIso (𝟙_ M.Obj) (𝟙_ M.Obj) (𝟙_ M.Obj)).hom = 𝟙 _ := by
    rw [swapHeadIso_hom_def, monoidal_braiding_unit_unit, MonoidalCategory.id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id]
  calc (swapHeadIso ((M.act c₁).obj (interpTy M A₁)) ((M.act c₂).obj (interpTy M A₂))
          (interpCtx M Γ)).hom ≫
        (f₂ ⊗ₘ ((f₁ ⊗ₘ g) ≫ (λ_ (𝟙_ M.Obj)).hom)) ≫ (λ_ (𝟙_ M.Obj)).hom
      = ((swapHeadIso ((M.act c₁).obj (interpTy M A₁)) ((M.act c₂).obj (interpTy M A₂))
          (interpCtx M Γ)).hom ≫ (f₂ ⊗ₘ (f₁ ⊗ₘ g))) ≫
        (𝟙_ M.Obj ◁ (λ_ (𝟙_ M.Obj)).hom) ≫ (λ_ (𝟙_ M.Obj)).hom := by
        rw [← Category.comp_id f₂, ← tensorHom_comp_tensorHom, id_tensorHom]
        simp only [Category.assoc, Category.comp_id]
    _ = (f₁ ⊗ₘ (f₂ ⊗ₘ g)) ≫
        ((swapHeadIso (𝟙_ M.Obj) (𝟙_ M.Obj) (𝟙_ M.Obj)).hom ≫
          (𝟙_ M.Obj ◁ (λ_ (𝟙_ M.Obj)).hom) ≫ (λ_ (𝟙_ M.Obj)).hom) := by
        rw [← swapHeadIso_natural]; simp only [Category.assoc]
    _ = (f₁ ⊗ₘ ((f₂ ⊗ₘ g) ≫ (λ_ (𝟙_ M.Obj)).hom)) ≫ (λ_ (𝟙_ M.Obj)).hom := by
        rw [hunit, Category.id_comp, ← id_tensorHom, ← Category.assoc, tensorHom_comp_tensorHom,
          Category.comp_id]

lemma ctxUnitIso_perm (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Δ : Ctx chip} (hp : Γ.Perm Δ) (hnd : Γ.Nodup)
    (hΓ : ∀ e ∈ Γ, IsUnitLike e.2.2) (hΔ : ∀ e ∈ Δ, IsUnitLike e.2.2) :
    (ctxPermIso M hp).hom ≫ (ctxUnitIso M Δ hΔ).hom = (ctxUnitIso M Γ hΓ).hom := by
  induction hp with
  | nil => rw [ctxPermIso_refl]; simp
  | @cons a Γ Δ hp ih =>
    rcases a with ⟨x, c, A⟩
    have hndΓ : Γ.Nodup := (List.nodup_cons.mp hnd).2
    have hΓ' : ∀ e ∈ Γ, IsUnitLike e.2.2 := fun e he ↦ hΓ e (List.mem_cons_of_mem _ he)
    have hΔ' : ∀ e ∈ Δ, IsUnitLike e.2.2 := fun e he ↦ hΔ e (List.mem_cons_of_mem _ he)
    rw [ctxPermIso_cons M (x, c, A)]
    change ((M.act c).obj (interpTy M A) ◁ (ctxPermIso M hp).hom) ≫
        ((((M.act c).map (unitIso M A (hΔ _ List.mem_cons_self)).hom ≫
            Functor.OplaxMonoidal.η (M.act c)) ⊗ₘ (ctxUnitIso M Δ hΔ').hom) ≫
          (λ_ (𝟙_ M.Obj)).hom) =
      ((((M.act c).map (unitIso M A (hΓ _ List.mem_cons_self)).hom ≫
          Functor.OplaxMonoidal.η (M.act c)) ⊗ₘ (ctxUnitIso M Γ hΓ').hom) ≫
        (λ_ (𝟙_ M.Obj)).hom)
    rw [← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      ih hndΓ hΓ' hΔ']
  | @swap b a Γ =>
    have hne : a ≠ b := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
    rw [ctxPermIso_swap_head M hne]
    exact ctxUnitIso_swapHead M hΓ hΔ
  | @trans Γ Θ Δ hp₁ hp₂ ih₁ ih₂ =>
    have hndΘ : Θ.Nodup := hp₁.nodup_iff.mp hnd
    have hΘ : ∀ e ∈ Θ, IsUnitLike e.2.2 := fun e he ↦ hΓ e (hp₁.mem_iff.mpr he)
    rw [← ctxPermIso_trans M hp₁ hp₂ hnd, Category.assoc, ih₂ hndΘ hΘ hΔ, ih₁ hnd hΓ hΘ]

/-- Any derivation of a unit-like type denotes the canonical isomorphism
`ctxUnitIso ≫ unitIso.inv`. -/
theorem unitLike_interpDeriv (M : ChipModel.{u, w₁, w₂} chip)
    {Γ : Ctx chip} {t : Term chip} {A : Ty chip}
    (D : Deriv chip Γ t A) (hA : IsUnitLike A) :
    interpDeriv M D = (ctxUnitIso M Γ (D.ctxUnitLike hA)).hom ≫ (unitIso M A hA).inv := by
  induction D with
  | @exchange Γ₁ Γ₂ x y d e A B C t D ih =>
    have hnd : (Γ₁ ++ (y, e, B) :: (x, d, A) :: Γ₂).Nodup :=
      (Deriv.exchange D).ctxValid.of_map
    dsimp only [interpDeriv]
    rw [ih hA, ← Category.assoc, ctxUnitIso_perm M _ hnd]
  | var x A =>
    dsimp only [interpDeriv]
    have hU : (M.act 0).map (unitIso M A hA).hom ≫ Functor.OplaxMonoidal.η (M.act 0) =
        M.actUnit.inv.app (interpTy M A) ≫ (unitIso M A hA).hom := by
      have hnat := M.actUnit.inv.naturality (unitIso M A hA).hom
      dsimp only [Functor.id_map] at hnat
      rw [← M.actUnit_inv_unit]
      exact hnat
    change (ρ_ ((M.act 0).obj (interpTy M A))).hom ≫ M.actUnit.inv.app (interpTy M A) =
      ((((M.act 0).map (unitIso M A hA).hom ≫ Functor.OplaxMonoidal.η (M.act 0)) ⊗ₘ 𝟙 (𝟙_ M.Obj)) ≫
        (λ_ (𝟙_ M.Obj)).hom) ≫ (unitIso M A hA).inv
    rw [hU, tensorHom_id, MonoidalCategory.unitors_equal,
      MonoidalCategory.rightUnitor_naturality, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  | unit =>
    change 𝟙 (𝟙_ M.Obj) = 𝟙 (𝟙_ M.Obj) ≫ 𝟙 (𝟙_ M.Obj)
    simp
  | @letUnit Γ Δ s t A d Ds Dt hv ihs iht =>
    dsimp only [interpDeriv]
    rw [ihs isUnitLike_unit, iht hA]
    have hΓu : ∀ e ∈ Γ, IsUnitLike e.2.2 := Ds.ctxUnitLike isUnitLike_unit
    have hΔu : ∀ e ∈ Δ, IsUnitLike e.2.2 := Dt.ctxUnitLike hA
    have hShΓu : ∀ e ∈ shiftCtx d Γ, IsUnitLike e.2.2 := by
      intro e he; rcases List.mem_map.mp he with ⟨⟨y, k, B⟩, hm, rfl⟩; exact hΓu (y, k, B) hm
    change (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom ≫
        (((ctxShiftIso M d Γ).hom ≫
          (M.act d).map ((ctxUnitIso M Γ hΓu).hom ≫ 𝟙 (𝟙_ M.Obj)) ≫
          Functor.OplaxMonoidal.η (M.act d)) ▷ interpCtx M Δ) ≫
        (λ_ (interpCtx M Δ)).hom ≫ (ctxUnitIso M Δ hΔu).hom ≫ (unitIso M A hA).inv =
      (ctxUnitIso M (shiftCtx d Γ ++ Δ) ((Deriv.letUnit d Ds Dt hv).ctxUnitLike hA)).hom ≫
        (unitIso M A hA).inv
    rw [Category.comp_id, ctxUnitIso_shift M d Γ hΓu, ← Category.assoc (λ_ _).hom,
      ← MonoidalCategory.leftUnitor_naturality, ← Category.assoc (_ ▷ _), ← tensorHom_id,
      ← id_tensorHom, ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp, ← Category.assoc (interpCtxAppendIso _ _ _).hom,
      ctxUnitIso_append M (shiftCtx d Γ) Δ hShΓu hΔu]
  | gate g _ _ _ _ =>
    exact absurd hA (gateOutTy_not_isUnitLike g)
  | @pair Γ Δ s t A B Ds Dt hv ihs iht =>
    have hAB := isUnitLike_tensor_iff.mp hA
    dsimp only [interpDeriv]
    rw [ihs hAB.1, iht hAB.2]
    change (interpCtxAppendIso M Γ Δ).hom ≫
        (((ctxUnitIso M Γ (Ds.ctxUnitLike hAB.1)).hom ≫ (unitIso M A hAB.1).inv) ⊗ₘ
          ((ctxUnitIso M Δ (Dt.ctxUnitLike hAB.2)).hom ≫ (unitIso M B hAB.2).inv)) =
      (ctxUnitIso M (Γ ++ Δ) ((Deriv.pair Ds Dt hv).ctxUnitLike hA)).hom ≫ (λ_ (𝟙_ M.Obj)).inv ≫
        ((unitIso M A hAB.1).inv ⊗ₘ (unitIso M B hAB.2).inv)
    rw [← tensorHom_comp_tensorHom, ← Category.assoc,
      ← ctxUnitIso_append M Γ Δ (Ds.ctxUnitLike hAB.1) (Dt.ctxUnitLike hAB.2)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  | @letPair Γ Δ s t A B C d x y hxy hx hy hxΔ hyΔ Ds Dt hv ihs iht =>
    have hqC : ctxQubits (shiftCtx d Γ ++ Δ) = 0 :=
      (Deriv.letPair d x y hxy hx hy hxΔ hyΔ Ds Dt hv).ctxQubits_eq_tyQubits.trans hA
    rw [ctxQubits_append, ctxQubits_shiftCtx, multiset_add_eq_zero_iff] at hqC
    have hAB : IsUnitLike (.tensor A B) := by
      rw [isUnitLike_iff, ← Ds.ctxQubits_eq_tyQubits]; exact hqC.1
    have hAB' := isUnitLike_tensor_iff.mp hAB
    dsimp only [interpDeriv]
    rw [ihs hAB, iht hA]
    have hδ : (M.act d).map ((unitIso M A hAB'.1).inv ⊗ₘ (unitIso M B hAB'.2).inv) ≫
        Functor.OplaxMonoidal.δ (M.act d) (interpTy M A) (interpTy M B) ≫
        (((M.act d).map (unitIso M A hAB'.1).hom ≫ Functor.OplaxMonoidal.η (M.act d)) ⊗ₘ
          ((M.act d).map (unitIso M B hAB'.2).hom ≫ Functor.OplaxMonoidal.η (M.act d))) =
        Functor.OplaxMonoidal.δ (M.act d) (𝟙_ M.Obj) (𝟙_ M.Obj) ≫
          (Functor.OplaxMonoidal.η (M.act d) ⊗ₘ Functor.OplaxMonoidal.η (M.act d)) := by
      rw [← Category.assoc, oplax_δ_natural, Category.assoc, tensorHom_comp_tensorHom,
        ← Category.assoc ((M.act d).map _), ← (M.act d).map_comp, Iso.inv_hom_id,
        (M.act d).map_id, Category.id_comp, ← Category.assoc ((M.act d).map _),
        ← (M.act d).map_comp, Iso.inv_hom_id, (M.act d).map_id, Category.id_comp]
    have hluδ : (M.act d).map (λ_ (𝟙_ M.Obj)).inv ≫
        Functor.OplaxMonoidal.δ (M.act d) (𝟙_ M.Obj) (𝟙_ M.Obj) ≫
        (Functor.OplaxMonoidal.η (M.act d) ⊗ₘ Functor.OplaxMonoidal.η (M.act d)) ≫
        (λ_ (𝟙_ M.Obj)).hom = Functor.OplaxMonoidal.η (M.act d) := by
      rw [← monoidal_μ_leftUnitor_η (M.act d), ← Category.assoc (Functor.OplaxMonoidal.δ _ _ _),
        Functor.Monoidal.δ_μ, Category.id_comp, ← Category.assoc, ← (M.act d).map_comp,
        Iso.inv_hom_id, (M.act d).map_id, Category.id_comp]
    let uA : (M.act d).obj (interpTy M A) ⟶ 𝟙_ M.Obj :=
      (M.act d).map (unitIso M A hAB'.1).hom ≫ Functor.OplaxMonoidal.η (M.act d)
    let uB : (M.act d).obj (interpTy M B) ⟶ 𝟙_ M.Obj :=
      (M.act d).map (unitIso M B hAB'.2).hom ≫ Functor.OplaxMonoidal.η (M.act d)
    have hΔu : ∀ entry ∈ Δ, IsUnitLike entry.2.2 := ctxQubits_eq_zero_iff.mp hqC.2
    have hShΓu : ∀ entry ∈ shiftCtx d Γ, IsUnitLike entry.2.2 := by
      intro entry he'
      rcases List.mem_map.mp he' with ⟨⟨w, k, Dty⟩, hm, rfl⟩
      exact Ds.ctxUnitLike hAB (w, k, Dty) hm
    change (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom ≫
        (((ctxShiftIso M d Γ).hom ≫
          (M.act d).map ((ctxUnitIso M Γ (Ds.ctxUnitLike hAB)).hom ≫ (λ_ (𝟙_ M.Obj)).inv ≫
            ((unitIso M A hAB'.1).inv ⊗ₘ (unitIso M B hAB'.2).inv)) ≫
          Functor.OplaxMonoidal.δ (M.act d) (interpTy M A) (interpTy M B)) ▷ interpCtx M Δ) ≫
        (α_ ((M.act d).obj (interpTy M A)) ((M.act d).obj (interpTy M B)) (interpCtx M Δ)).hom ≫
        ((uA ⊗ₘ ((uB ⊗ₘ (ctxUnitIso M Δ hΔu).hom) ≫ (λ_ (𝟙_ M.Obj)).hom)) ≫
          (λ_ (𝟙_ M.Obj)).hom) ≫ (unitIso M C hA).inv =
      (ctxUnitIso M (shiftCtx d Γ ++ Δ)
          ((Deriv.letPair d x y hxy hx hy hxΔ hyΔ Ds Dt hv).ctxUnitLike hA)).hom ≫
        (unitIso M C hA).inv
    have hAssoc : (α_ ((M.act d).obj (interpTy M A)) ((M.act d).obj (interpTy M B))
          (interpCtx M Δ)).hom ≫
        (uA ⊗ₘ ((uB ⊗ₘ (ctxUnitIso M Δ hΔu).hom) ≫ (λ_ (𝟙_ M.Obj)).hom)) ≫
        (λ_ (𝟙_ M.Obj)).hom =
        (((uA ⊗ₘ uB) ≫ (λ_ (𝟙_ M.Obj)).hom) ⊗ₘ (ctxUnitIso M Δ hΔu).hom) ≫
          (λ_ (𝟙_ M.Obj)).hom := by
      calc (α_ ((M.act d).obj (interpTy M A)) ((M.act d).obj (interpTy M B))
              (interpCtx M Δ)).hom ≫
            (uA ⊗ₘ ((uB ⊗ₘ (ctxUnitIso M Δ hΔu).hom) ≫ (λ_ (𝟙_ M.Obj)).hom)) ≫
            (λ_ (𝟙_ M.Obj)).hom
          = ((α_ ((M.act d).obj (interpTy M A)) ((M.act d).obj (interpTy M B))
              (interpCtx M Δ)).hom ≫ (uA ⊗ₘ (uB ⊗ₘ (ctxUnitIso M Δ hΔu).hom))) ≫
            (𝟙_ M.Obj ◁ (λ_ (𝟙_ M.Obj)).hom) ≫ (λ_ (𝟙_ M.Obj)).hom := by
            rw [← Category.comp_id uA, ← tensorHom_comp_tensorHom, id_tensorHom]
            simp only [Category.assoc, Category.comp_id]
        _ = ((uA ⊗ₘ uB) ⊗ₘ (ctxUnitIso M Δ hΔu).hom) ≫
            ((α_ (𝟙_ M.Obj) (𝟙_ M.Obj) (𝟙_ M.Obj)).hom ≫
              (𝟙_ M.Obj ◁ (λ_ (𝟙_ M.Obj)).hom) ≫ (λ_ (𝟙_ M.Obj)).hom) := by
            rw [← MonoidalCategory.associator_naturality]; simp only [Category.assoc]
        _ = ((uA ⊗ₘ uB) ⊗ₘ (ctxUnitIso M Δ hΔu).hom) ≫
            ((λ_ (𝟙_ M.Obj)).hom ▷ 𝟙_ M.Obj) ≫ (λ_ (𝟙_ M.Obj)).hom := by
            rw [← monoidal_leftUnitor_assoc_unit, Iso.hom_inv_id_assoc]
        _ = (((uA ⊗ₘ uB) ≫ (λ_ (𝟙_ M.Obj)).hom) ⊗ₘ (ctxUnitIso M Δ hΔu).hom) ≫
            (λ_ (𝟙_ M.Obj)).hom := by
            rw [← tensorHom_id, ← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]
    rw [← Category.assoc (α_ _ _ _).hom, hAssoc,
      ← Category.assoc (_ ▷ _), ← tensorHom_id, ← Category.assoc (_ ⊗ₘ _),
      tensorHom_comp_tensorHom, Category.id_comp,
      ← Category.assoc (interpCtxAppendIso _ _ _).hom]
    congr 1
    rw [← ctxUnitIso_append M (shiftCtx d Γ) Δ hShΓu hΔu]
    congr 1; congr 1; congr 1
    simp only [(M.act d).map_comp, Category.assoc]
    dsimp only [uA, uB]
    rw [← Category.assoc (Functor.OplaxMonoidal.δ _ _ _),
      ← Category.assoc ((M.act d).map (_ ⊗ₘ _)), hδ, Category.assoc, hluδ]
    exact ctxUnitIso_shift M d Γ (Ds.ctxUnitLike hAB)
  | @box Γ t A d Dt ih =>
    have hA' : IsUnitLike A := isUnitLike_box_iff.mp hA
    dsimp only [interpDeriv]
    rw [ih hA']
    change (ctxShiftIso M d Γ).hom ≫
        (M.act d).map ((ctxUnitIso M Γ (Dt.ctxUnitLike hA')).hom ≫ (unitIso M A hA').inv) =
      (ctxUnitIso M (shiftCtx d Γ) ((Deriv.box d Dt).ctxUnitLike hA)).hom ≫
        Functor.LaxMonoidal.ε (M.act d) ≫ (M.act d).map (unitIso M A hA').inv
    rw [← ctxUnitIso_shift M d Γ (Dt.ctxUnitLike hA'), (M.act d).map_comp]
    simp only [Category.assoc]
    rw [← Category.assoc (Functor.OplaxMonoidal.η _), Functor.Monoidal.η_ε, Category.id_comp]
  | @letBox Γ Δ s t A B d e x hx hxΔ Ds Dt hv ihs iht =>
    have hqB : ctxQubits (shiftCtx (e - d) Γ ++ Δ) = 0 :=
      (Deriv.letBox d e x hx hxΔ Ds Dt hv).ctxQubits_eq_tyQubits.trans hA
    rw [ctxQubits_append, ctxQubits_shiftCtx, multiset_add_eq_zero_iff] at hqB
    have hBoxA : IsUnitLike (.box d A) := by
      rw [isUnitLike_iff, ← Ds.ctxQubits_eq_tyQubits]; exact hqB.1
    have hA' : IsUnitLike A := isUnitLike_box_iff.mp hBoxA
    dsimp only [interpDeriv]
    rw [ihs hBoxA, iht hA]
    have hShΓu : ∀ entry ∈ shiftCtx (e - d) Γ, IsUnitLike entry.2.2 := by
      intro entry he'
      rcases List.mem_map.mp he' with ⟨⟨y, k, C⟩, hm, rfl⟩
      exact Ds.ctxUnitLike hBoxA (y, k, C) hm
    have hΔu : ∀ entry ∈ Δ, IsUnitLike entry.2.2 := ctxQubits_eq_zero_iff.mp hqB.2
    change (interpCtxAppendIso M (shiftCtx (e - d) Γ) Δ).hom ≫
        (((ctxShiftIso M (e - d) Γ).hom ≫
          (M.act (e - d)).map ((ctxUnitIso M Γ (Ds.ctxUnitLike hBoxA)).hom ≫
            Functor.LaxMonoidal.ε (M.act d) ≫
            (M.act d).map (unitIso M A hA').inv) ≫
          (M.actMulEq (sub_add_cancel e d)).hom.app (interpTy M A)) ▷ interpCtx M Δ) ≫
        ((((M.act e).map (unitIso M A hA').hom ≫ Functor.OplaxMonoidal.η (M.act e)) ⊗ₘ
          (ctxUnitIso M Δ hΔu).hom) ≫ (λ_ (𝟙_ M.Obj)).hom) ≫ (unitIso M B hA).inv =
      (ctxUnitIso M (shiftCtx (e - d) Γ ++ Δ)
          ((Deriv.letBox d e x hx hxΔ Ds Dt hv).ctxUnitLike hA)).hom ≫ (unitIso M B hA).inv
    rw [← Category.assoc (_ ▷ _), ← Category.assoc (_ ▷ _), ← tensorHom_id,
      tensorHom_comp_tensorHom, Category.id_comp, ← Category.assoc (interpCtxAppendIso _ _ _).hom]
    congr 1
    rw [← ctxUnitIso_append M (shiftCtx (e - d) Γ) Δ hShΓu hΔu]
    congr 1; congr 1; congr 1
    have hnat := (M.actMulEq (sub_add_cancel e d)).hom.naturality (unitIso M A hA').hom
    dsimp only [Functor.comp_map] at hnat
    have hε : (M.act (e - d)).map (Functor.LaxMonoidal.ε (M.act d)) ≫
        (M.actMulEq (sub_add_cancel e d)).hom.app (𝟙_ M.Obj) ≫
        Functor.OplaxMonoidal.η (M.act e) = Functor.OplaxMonoidal.η (M.act (e - d)) := by
      apply (cancel_epi (Functor.LaxMonoidal.ε (M.act (e - d)))).mp
      rw [Functor.Monoidal.ε_η, ← Category.assoc, ← Category.assoc,
        Category.assoc (Functor.LaxMonoidal.ε _),
        M.actMulEq_hom_unit (sub_add_cancel e d), Functor.Monoidal.ε_η]
    simp only [(M.act (e - d)).map_comp, Category.assoc]
    rw [← Category.assoc ((M.actMulEq _).hom.app _), ← hnat, Category.assoc,
      ← Category.assoc ((M.act (e - d)).map ((M.act d).map _)),
      ← (M.act (e - d)).map_comp, ← (M.act d).map_comp, Iso.inv_hom_id, (M.act d).map_id,
      (M.act (e - d)).map_id, Category.id_comp, hε]
    exact ctxUnitIso_shift M (e - d) Γ (Ds.ctxUnitLike hBoxA)

/-! ### Uniqueness of non-unit-like grades and generalized derivation coherence -/

lemma ctxValid_unique_entry {Γ : Ctx chip} (hv : CtxValid Γ)
    {x : Var} {c₁ c₂ : ℤ} {A₁ A₂ : Ty chip}
    (h₁ : (x, c₁, A₁) ∈ Γ) (h₂ : (x, c₂, A₂) ∈ Γ) : c₁ = c₂ ∧ A₁ = A₂ := by
  induction Γ with
  | nil => cases h₁
  | cons a Γ ih =>
    rcases a with ⟨y, c, A⟩
    rcases ctxValid_cons_iff.mp hv with ⟨hy, hvΓ⟩
    rcases List.mem_cons.mp h₁ with h₁eq | h₁Γ
    · rcases Prod.mk.inj h₁eq with ⟨rfl, h1'⟩; rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
      rcases List.mem_cons.mp h₂ with h₂eq | h₂Γ
      · rcases Prod.mk.inj h₂eq with ⟨_, h2'⟩; rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      · exact False.elim (hy (List.mem_map.mpr ⟨(x, c₂, A₂), h₂Γ, rfl⟩))
    · rcases List.mem_cons.mp h₂ with h₂eq | h₂Γ
      · rcases Prod.mk.inj h₂eq with ⟨rfl, _⟩
        exact False.elim (hy (List.mem_map.mpr ⟨(x, c₁, A₁), h₁Γ, rfl⟩))
      · exact ih hvΓ h₁Γ h₂Γ

/-- Two contexts agree on all variable names, types, and grades of non-unit-like entries. -/
@[expose] public def CtxUnitRel (Γ₁ Γ₂ : Ctx chip) : Prop :=
  (∀ x, (∃ c A, (x, c, A) ∈ Γ₁) ↔ (∃ c A, (x, c, A) ∈ Γ₂)) ∧
  ∀ x c₁ c₂ A₁ A₂, (x, c₁, A₁) ∈ Γ₁ → (x, c₂, A₂) ∈ Γ₂ →
    A₁ = A₂ ∧ (¬ IsUnitLike A₁ → c₁ = c₂)

lemma ctxUnitRel_refl (Γ : Ctx chip) (hv : CtxValid Γ) : CtxUnitRel Γ Γ := by
  refine ⟨fun _ ↦ Iff.rfl, fun x c₁ c₂ A₁ A₂ h₁ h₂ ↦ ?_⟩
  have heq := ctxValid_unique_entry hv h₁ h₂
  exact ⟨heq.2, fun _ ↦ heq.1⟩

lemma ctxUnitRel_of_perm {Γ Δ : Ctx chip} (hp : Γ.Perm Δ) (hv : CtxValid Γ) :
    CtxUnitRel Γ Δ := by
  refine ⟨fun x ↦ exists_congr fun c ↦ exists_congr fun A ↦ hp.mem_iff,
    fun x c₁ c₂ A₁ A₂ h₁ h₂ ↦ ?_⟩
  have heq := ctxValid_unique_entry hv h₁ (hp.mem_iff.mpr h₂)
  exact ⟨heq.2, fun _ ↦ heq.1⟩

lemma ctxUnitRel_symm {Γ Δ : Ctx chip} (h : CtxUnitRel Γ Δ) : CtxUnitRel Δ Γ :=
  ⟨fun x ↦ (h.1 x).symm, fun x c₁ c₂ A₁ A₂ h₁ h₂ ↦ by
    have ⟨hA, hc⟩ := h.2 x c₂ c₁ A₂ A₁ h₂ h₁
    exact ⟨hA.symm, fun hnu ↦ (hc (hA ▸ hnu)).symm⟩⟩

lemma ctxUnitRel_trans {Γ Δ Θ : Ctx chip}
    (h₁ : CtxUnitRel Γ Δ) (h₂ : CtxUnitRel Δ Θ) : CtxUnitRel Γ Θ :=
  ⟨fun x ↦ (h₁.1 x).trans (h₂.1 x), fun x c₁ c₃ A₁ A₃ hm₁ hm₃ ↦ by
    rcases (h₁.1 x).mp ⟨c₁, A₁, hm₁⟩ with ⟨c₂, A₂, hm₂⟩
    have ⟨hA₁₂, hc₁₂⟩ := h₁.2 x c₁ c₂ A₁ A₂ hm₁ hm₂
    have ⟨hA₂₃, hc₂₃⟩ := h₂.2 x c₂ c₃ A₂ A₃ hm₂ hm₃
    exact ⟨hA₁₂.trans hA₂₃, fun hnu ↦ (hc₁₂ hnu).trans (hc₂₃ (hA₁₂ ▸ hnu))⟩⟩

lemma ctxUnitRel_shift (d : ℤ) {Γ Δ : Ctx chip} (h : CtxUnitRel Γ Δ) :
    CtxUnitRel (shiftCtx d Γ) (shiftCtx d Δ) := by
  refine ⟨fun x ↦ ?_, fun x c₁ c₂ A₁ A₂ h₁ h₂ ↦ ?_⟩
  · constructor
    · rintro ⟨c, A, hm⟩
      rcases List.mem_map.mp hm with ⟨⟨y, c', B⟩, hm', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      rcases (h.1 y).mp ⟨c', B, hm'⟩ with ⟨c₂, A₂, hm₂⟩
      exact ⟨d + c₂, A₂, List.mem_map.mpr ⟨(y, c₂, A₂), hm₂, rfl⟩⟩
    · rintro ⟨c, A, hm⟩
      rcases List.mem_map.mp hm with ⟨⟨y, c', B⟩, hm', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      rcases (h.1 y).mpr ⟨c', B, hm'⟩ with ⟨c₁, A₁, hm₁⟩
      exact ⟨d + c₁, A₁, List.mem_map.mpr ⟨(y, c₁, A₁), hm₁, rfl⟩⟩
  · rcases List.mem_map.mp h₁ with ⟨⟨y₁, k₁, B₁⟩, hm₁, heq₁⟩
    rcases Prod.mk.inj heq₁ with ⟨rfl, h1'⟩; rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
    rcases List.mem_map.mp h₂ with ⟨⟨y₂, k₂, B₂⟩, hm₂, heq₂⟩
    rcases Prod.mk.inj heq₂ with ⟨hxy, h2'⟩; rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
    subst hxy
    have ⟨hA, hk⟩ := h.2 y₂ k₁ k₂ B₁ B₂ hm₁ hm₂
    exact ⟨hA, fun hnu ↦ congrArg (d + ·) (hk hnu)⟩

lemma ctxUnitRel_sameTypes {Γ Δ : Ctx chip} (h : CtxUnitRel Γ Δ) :
    HasType.CtxSameTypes Γ Δ := by
  intro x A
  constructor
  · rintro ⟨c₁, hm₁⟩
    rcases (h.1 x).mp ⟨c₁, A, hm₁⟩ with ⟨c₂, A₂, hm₂⟩
    have ⟨hA, _⟩ := h.2 x c₁ c₂ A A₂ hm₁ hm₂
    exact ⟨c₂, hA ▸ hm₂⟩
  · rintro ⟨c₂, hm₂⟩
    rcases (h.1 x).mpr ⟨c₂, A, hm₂⟩ with ⟨c₁, A₁, hm₁⟩
    have ⟨hA, _⟩ := h.2 x c₁ c₂ A₁ A hm₁ hm₂
    exact ⟨c₁, hA.symm ▸ hm₁⟩

lemma ctxUnitRel_unitLike {Γ Δ : Ctx chip}
    (hv : CtxValid Γ) (hsame : HasType.CtxSameTypes Γ Δ)
    (hΓ : ∀ e ∈ Γ, IsUnitLike e.2.2) : CtxUnitRel Γ Δ := by
  refine ⟨fun x ↦ ?_, fun x c₁ c₂ A₁ A₂ h₁ h₂ ↦ ?_⟩
  · constructor
    · rintro ⟨c, A, hm⟩
      rcases (hsame x A).mp ⟨c, hm⟩ with ⟨c', hm'⟩
      exact ⟨c', A, hm'⟩
    · rintro ⟨c, A, hm⟩
      rcases (hsame x A).mpr ⟨c, hm⟩ with ⟨c', hm'⟩
      exact ⟨c', A, hm'⟩
  · have hA1 : IsUnitLike A₁ := hΓ (x, c₁, A₁) h₁
    rcases (hsame x A₂).mpr ⟨c₂, h₂⟩ with ⟨c₁', h₁'⟩
    have hA : A₁ = A₂ := (ctxValid_unique_entry hv h₁ h₁').2
    exact ⟨hA, fun hnu ↦ absurd hA1 hnu⟩

end Papers.arxiv_2510_03130
