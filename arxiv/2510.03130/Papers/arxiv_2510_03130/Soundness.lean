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

public import Papers.arxiv_2510_03130.SoundnessHelpers
import Mathlib.Tactic.Linarith

/-!
# Soundness of Judgemental Equality (Proposition 10)

This module proves Proposition 10 (`main.tex:451-453`): if `Γ ⊢ s = t : A` (`DefEq chip Γ s t A`),
then `[[s]] = [[t]] : [[Γ]] ⟶ [[A]]` in every chip model `M : ChipModel chip`.

## Main results

- `interp_eq_of_defEq`: Proposition 10 (`main.tex:451-453`) — soundness of judgemental equality.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u w₁ w₂

variable {chip : QuantumChip.{u}}

/-- Proposition 10 (`main.tex:451-453`): judgementally equal terms have equal interpretations in
every model `M : ChipModel chip`. -/
theorem interp_eq_of_defEq (M : ChipModel.{u, w₁, w₂} chip)
    {Γ : Ctx chip} {s t : Term chip} {A : Ty chip}
    (h : DefEq chip Γ s t A)
    (hs : HasType chip Γ s A := h.hasType_left)
    (ht : HasType chip Γ t A := h.hasType_right) :
    interp M hs = interp M ht := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact (ih ht hs).symm
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ hs h₁.hasType_right).trans (ih₂ h₂.hasType_left ht)
  | @exchange Γ₁ Γ₂ x y d e A B C s t h ih =>
    have hp : (Γ₁ ++ (y, e, B) :: (x, d, A) :: Γ₂).Perm
        (Γ₁ ++ (x, d, A) :: (y, e, B) :: Γ₂) :=
      (List.Perm.swap (x, d, A) (y, e, B) Γ₂).append_left Γ₁
    rw [interp_perm M hp hs h.hasType_left, interp_perm M hp ht h.hasType_right,
      ih h.hasType_left h.hasType_right]
  | letUnit_cong d h₁ h₂ hv ih₁ ih₂ =>
    rw [interp_letUnit M d h₁.hasType_left h₂.hasType_left hv hs,
      interp_letUnit M d h₁.hasType_right h₂.hasType_right hv ht,
      ih₁ h₁.hasType_left h₁.hasType_right, ih₂ h₂.hasType_left h₂.hasType_right]
  | gate_cong g Γs ts₁ ts₂ hts hv ih =>
    rw [interp_gate M g Γs ts₁ (fun i ↦ (hts i).hasType_left) hv hs,
      interp_gate M g Γs ts₂ (fun i ↦ (hts i).hasType_right) hv ht]
    dsimp only
    congr 1; congr 1; congr 1; funext i
    rw [ih i (hts i).hasType_left (hts i).hasType_right]
  | pair_cong h₁ h₂ hv ih₁ ih₂ =>
    rw [interp_pair M h₁.hasType_left h₂.hasType_left hv hs,
      interp_pair M h₁.hasType_right h₂.hasType_right hv ht,
      ih₁ h₁.hasType_left h₁.hasType_right, ih₂ h₂.hasType_left h₂.hasType_right]
  | letPair_cong d x y hxy hx₁ hy₁ hx₂ hy₂ hxΔ hyΔ h₁ h₂ hv ih₁ ih₂ =>
    rw [interp_letPair M d x y hxy hx₁ hy₁ hxΔ hyΔ h₁.hasType_left h₂.hasType_left hv hs,
      interp_letPair M d x y hxy hx₂ hy₂ hxΔ hyΔ h₁.hasType_right h₂.hasType_right hv ht,
      ih₁ h₁.hasType_left h₁.hasType_right, ih₂ h₂.hasType_left h₂.hasType_right]
  | box_cong d h₁ ih =>
    rw [interp_box M d h₁.hasType_left hs, interp_box M d h₁.hasType_right ht,
      ih h₁.hasType_left h₁.hasType_right]
  | letBox_cong d e x hx₁ hx₂ hxΔ h₁ h₂ hv ih₁ ih₂ =>
    rw [interp_letBox M d e x hx₁ hxΔ h₁.hasType_left h₂.hasType_left hv hs,
      interp_letBox M d e x hx₂ hxΔ h₁.hasType_right h₂.hasType_right hv ht,
      ih₁ h₁.hasType_left h₁.hasType_right, ih₂ h₂.hasType_left h₂.hasType_right]
  | beta_unit h₁ => exact sound_beta_unit M h₁ hs
  | beta_pair d x y hxy hyΓ h₁ h₂ h₃ hv =>
    exact sound_beta_pair M d x y hxy hyΓ h₁ h₂ h₃ hv hs ht
  | beta_box d e x h₁ h₂ hv => exact sound_beta_box M d e x h₁ h₂ hv hs ht
  | eta_unit h₁ => exact sound_eta_unit M h₁ hs
  | eta_pair h₁ => exact sound_eta_pair M h₁ hs
  | eta_box d h₁ => exact sound_eta_box M d h₁ hs
  -- Commuting conversions, Group 1: `let *` outer
  | @comm_unit_letUnit_l Γ Δ Θ s t u A c d h₁ h₂ h₃ hv =>
    have hv_tu : CtxValid (shiftCtx d Δ ++ Θ) := ctxValid_drop_left3 hv
    have h_tu : HasType chip (shiftCtx d Δ ++ Θ) (.letUnit t u) A := HasType.letUnit d h₂ h₃ hv_tu
    have hv_st : CtxValid (shiftCtx (c - d) Γ ++ Δ) := ctxValid_shift_sub3 hv
    have h_st : HasType chip (shiftCtx (c - d) Γ ++ Δ) (.letUnit s t) .unit :=
      HasType.letUnit (c - d) h₁ h₂ hv_st
    have hS : shiftCtx c Γ = shiftCtx d (shiftCtx (c - d) Γ) := by
      rw [shiftCtx_add]; congr 1; omega
    have hSh : shiftCtx c Γ ++ shiftCtx d Δ ++ Θ =
        shiftCtx d (shiftCtx (c - d) Γ ++ Δ) ++ Θ := by rw [hS, shiftCtx_append]
    have h_lhs' : HasType chip (shiftCtx c Γ ++ (shiftCtx d Δ ++ Θ))
        (.letUnit s (.letUnit t u)) A := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (shiftCtx d (shiftCtx (c - d) Γ ++ Δ) ++ Θ)
        (.letUnit (.letUnit s t) u) A := hSh ▸ ht
    have hEl := elimAction_elim_l M d (Q := []) hS (shiftCtx_nil d).symm
      (elimUnitHom M (c - d) h₁) (elimUnitHom M c h₁)
      (elimShiftCompat_unit_eq M (by omega : d + (c - d) = c) h₁) (interp M h₂)
      (Functor.OplaxMonoidal.η (M.act d)) (interp M h₃)
    have hL_tu : elimUnitHom M d h₂ =
        (ctxShiftIso M d Δ).hom ≫ (M.act d).map (interp M h₂) ≫
          Functor.OplaxMonoidal.η (M.act d) := rfl
    have hR_st : elimUnitHom M d h_st =
        (ctxShiftIso M d (shiftCtx (c - d) Γ ++ Δ)).hom ≫
          (M.act d).map (elimAction M (elimUnitHom M (c - d) h₁) (interp M h₂)) ≫
          Functor.OplaxMonoidal.η (M.act d) := by
      rw [elimUnitHom_eq, interp_letUnit_eq_elimAction M (c - d) h₁ h₂ hv_st h_st]
    rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
      interp_letUnit_eq_elimAction M c h₁ h_tu (by simpa [List.append_assoc] using hv) h_lhs',
      interp_letUnit_eq_elimAction M d h₂ h₃ hv_tu h_tu, hL_tu,
      interp_cast M hSh.symm rfl h_rhs' ht,
      interp_letUnit_eq_elimAction M d h_st h₃ (hSh ▸ hv) h_rhs', hR_st]
    simpa only [eqToHom_refl, Category.id_comp, List.nil_append] using hEl
  | @comm_unit_letUnit_r Γ Δ Θ s t u A c d h₁ h₂ h₃ hv =>
    have hv_tu : CtxValid (shiftCtx d Δ ++ Θ) := ctxValid_drop_left3 hv
    have h_tu : HasType chip (shiftCtx d Δ ++ Θ) (.letUnit t u) A := HasType.letUnit d h₂ h₃ hv_tu
    have hv_su : CtxValid (shiftCtx c Γ ++ Θ) := ctxValid_drop_mid3 hv
    have h_su : HasType chip (shiftCtx c Γ ++ Θ) (.letUnit s u) A := HasType.letUnit c h₁ h₃ hv_su
    have hp_ST : (shiftCtx c Γ ++ shiftCtx d Δ ++ Θ).Perm
        (shiftCtx d Δ ++ (shiftCtx c Γ ++ Θ)) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := shiftCtx c Γ) (l₂ := shiftCtx d Δ)).append_right Θ
    have h_lhs' : HasType chip (shiftCtx c Γ ++ (shiftCtx d Δ ++ Θ))
        (.letUnit s (.letUnit t u)) A := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (shiftCtx d Δ ++ (shiftCtx c Γ ++ Θ))
        (.letUnit t (.letUnit s u)) A := HasType.perm hp_ST ht
    have hEl := elimAction_elim_r M (S := shiftCtx c Γ) (P := []) (T := shiftCtx d Δ) (Q := [])
      (Θ := Θ) (elimUnitHom M c h₁) (elimUnitHom M d h₂) (interp M h₃)
      (ctxValid_nodup hv) (ctxValid_nodup hv_tu) (ctxValid_nodup hv_su) (ctxValid_nodup h₃.ctxValid)
      hp_ST (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
    rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
      interp_letUnit_eq_elimAction M c h₁ h_tu (by simpa [List.append_assoc] using hv) h_lhs',
      interp_letUnit_eq_elimAction M d h₂ h₃ hv_tu h_tu,
      interp_perm M hp_ST ht h_rhs',
      interp_letUnit_eq_elimAction M d h₂ h_su (ctxValid_of_perm hp_ST hv) h_rhs',
      interp_letUnit_eq_elimAction M c h₁ h₃ hv_su h_su]
    simpa only [ctxPermIso_refl, Iso.refl_hom, eqToHom_refl, Category.id_comp,
      List.nil_append] using hEl
  | @comm_unit_gate g i₀ Γ Δs s ts c h₁ hts hv =>
    let dg : ℤ := -(chip.duration g : ℤ)
    have hv_g : CtxValid (concatCtx fun i ↦ shiftCtx dg (Δs i)) := ctxValid_append_right hv
    have h_g : HasType chip (concatCtx fun i ↦ shiftCtx dg (Δs i)) (.gate g ts) (gateOutTy g) :=
      HasType.gate g Δs ts hts hv_g
    have hS : shiftCtx c Γ = shiftCtx dg (shiftCtx (c - dg) Γ) := by
      rw [shiftCtx_add]; congr 1; omega
    have hEqS : Function.update (fun i ↦ shiftCtx dg (Δs i)) i₀
        (shiftCtx c Γ ++ shiftCtx dg (Δs i₀)) =
        fun i ↦ shiftCtx dg (Function.update Δs i₀ (shiftCtx (c - dg) Γ ++ Δs i₀) i) := by
      funext i; by_cases hi : i = i₀
      · subst hi; simp [hS, shiftCtx_append]
      · simp [Function.update_of_ne hi]
    have hp_S : (shiftCtx c Γ ++ concatCtx fun i ↦ shiftCtx dg (Δs i)).Perm
        (concatCtx fun i ↦ shiftCtx dg
          (Function.update Δs i₀ (shiftCtx (c - dg) Γ ++ Δs i₀) i)) :=
      (concatCtx_update_perm (fun i ↦ shiftCtx dg (Δs i)) i₀ (shiftCtx c Γ)).trans (by rw [hEqS])
    have hv_i₀ : CtxValid (shiftCtx (c - dg) Γ ++ Δs i₀) := by
      have h1 := ctxValid_of_concat_elem' (ctxValid_of_perm hp_S hv) i₀
      rw [ctxValid_shiftCtx_iff] at h1; simpa using h1
    have he_i₀ : HasType chip (shiftCtx (c - dg) Γ ++ Δs i₀)
        (.letUnit s (ts i₀)) (.qubit (chip.qubits g i₀)) :=
      HasType.letUnit (c - dg) h₁ (hts i₀) hv_i₀
    exact sound_comm_gate M g i₀ Δs ts (.letUnit s (ts i₀)) hS (shiftCtx_nil dg).symm
      (elimUnitHom M (c - dg) h₁) (elimUnitHom M c h₁)
      (elimShiftCompat_unit_eq M (by omega : dg + (c - dg) = c) h₁)
      (hts i₀) (fun i _ ↦ hts i) he_i₀
      (interp_letUnit_eq_elimAction M (c - dg) h₁ (hts i₀) hv_i₀ he_i₀)
      h_g hs ht (interp_letUnit_eq_elimAction M c h₁ h_g hv hs)
  | @comm_unit_pair_l Γ Δ Θ s t u A B d h₁ h₂ h₃ hv =>
    have hv_tu : CtxValid (Δ ++ Θ) := ctxValid_drop_left3 hv
    have h_tu : HasType chip (Δ ++ Θ) (.pair t u) (.tensor A B) := HasType.pair h₂ h₃ hv_tu
    have hv_st : CtxValid (shiftCtx d Γ ++ Δ) := ctxValid_append_left hv
    have h_st : HasType chip (shiftCtx d Γ ++ Δ) (.letUnit s t) A :=
      HasType.letUnit d h₁ h₂ hv_st
    have h_lhs' : HasType chip (shiftCtx d Γ ++ (Δ ++ Θ)) (.letUnit s (.pair t u)) (.tensor A B) :=
      by simpa [List.append_assoc] using hs
    exact sound_comm_pair_l M (S := shiftCtx d Γ) (P := []) (elimUnitHom M d h₁) h₂ h₃ h_tu hs ht
      (by rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
        interp_letUnit_eq_elimAction M d h₁ h_tu (by simpa [List.append_assoc] using hv) h_lhs'])
      (by rw [interp_pair M h_st h₃ hv ht, interp_letUnit_eq_elimAction M d h₁ h₂ hv_st h_st])
  | @comm_unit_pair_r Γ Δ Θ s t u A B d h₁ h₂ h₃ hv =>
    have hv_tu : CtxValid (Δ ++ Θ) := ctxValid_drop_left3 hv
    have h_tu : HasType chip (Δ ++ Θ) (.pair t u) (.tensor A B) := HasType.pair h₂ h₃ hv_tu
    have hv_su : CtxValid (shiftCtx d Γ ++ Θ) := ctxValid_drop_mid3 hv
    have h_su : HasType chip (shiftCtx d Γ ++ Θ) (.letUnit s u) B :=
      HasType.letUnit d h₁ h₃ hv_su
    have hpS : (shiftCtx d Γ ++ Δ ++ Θ).Perm (Δ ++ (shiftCtx d Γ ++ Θ)) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := shiftCtx d Γ) (l₂ := Δ)).append_right Θ
    have h_lhs' : HasType chip (shiftCtx d Γ ++ (Δ ++ Θ)) (.letUnit s (.pair t u)) (.tensor A B) :=
      by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (Δ ++ (shiftCtx d Γ ++ Θ)) (.pair t (.letUnit s u)) (.tensor A B) :=
      HasType.perm hpS ht
    exact sound_comm_pair_r M (S := shiftCtx d Γ) (P := []) (elimUnitHom M d h₁) h₂ h₃ h_tu hs ht
      hpS (List.Perm.refl _)
      (by rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
        interp_letUnit_eq_elimAction M d h₁ h_tu (by simpa [List.append_assoc] using hv) h_lhs'])
      (by rw [interp_perm M hpS ht h_rhs', interp_pair M h₂ h_su (ctxValid_of_perm hpS hv) h_rhs',
        interp_letUnit_eq_elimAction M d h₁ h₃ hv_su h_su])
  | @comm_unit_letPair_l Γ Δ Θ s t u A B C c d x y hxy h₁ h₂ h₃ hv =>
    have hv_tu : CtxValid (shiftCtx d Δ ++ Θ) := ctxValid_drop_left3 hv
    have h_tu : HasType chip (shiftCtx d Δ ++ Θ) (Term.mkLetPair x y t u) C :=
      HasType.mkLetPair d hxy h₂ h₃ hv_tu
    have hv_st : CtxValid (shiftCtx (c - d) Γ ++ Δ) := ctxValid_shift_sub3 hv
    have h_st : HasType chip (shiftCtx (c - d) Γ ++ Δ) (.letUnit s t) (.tensor A B) :=
      HasType.letUnit (c - d) h₁ h₂ hv_st
    have hS : shiftCtx c Γ = shiftCtx d (shiftCtx (c - d) Γ) := by
      rw [shiftCtx_add]; congr 1; omega
    have hSh : shiftCtx c Γ ++ shiftCtx d Δ ++ Θ =
        shiftCtx d (shiftCtx (c - d) Γ ++ Δ) ++ Θ := by rw [hS, shiftCtx_append]
    have h_lhs' : HasType chip (shiftCtx c Γ ++ (shiftCtx d Δ ++ Θ))
        (.letUnit s (Term.mkLetPair x y t u)) C := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (shiftCtx d (shiftCtx (c - d) Γ ++ Δ) ++ Θ)
        (Term.mkLetPair x y (.letUnit s t) u) C := hSh ▸ ht
    have hEl := elimAction_elim_l M d (Q := [(x, d, A), (y, d, B)]) hS (shiftCtx_nil d).symm
      (elimUnitHom M (c - d) h₁) (elimUnitHom M c h₁)
      (elimShiftCompat_unit_eq M (by omega : d + (c - d) = c) h₁) (interp M h₂)
      (Functor.OplaxMonoidal.δ (M.act d) (interpTy M A) (interpTy M B) ≫
        ((M.act d).obj (interpTy M A) ◁ (ρ_ ((M.act d).obj (interpTy M B))).inv))
      (interp M h₃)
    rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
      interp_letUnit_eq_elimAction M c h₁ h_tu (by simpa [List.append_assoc] using hv) h_lhs',
      interp_mkLetPair_eq_elimAction M d x y hxy h₂ h₃ hv_tu h_tu, elimPairHom_eq,
      interp_cast M hSh.symm rfl h_rhs' ht,
      interp_mkLetPair_eq_elimAction M d x y hxy h_st h₃ (hSh ▸ hv) h_rhs', elimPairHom_eq,
      interp_letUnit_eq_elimAction M (c - d) h₁ h₂ hv_st h_st]
    simpa only [eqToHom_refl, Category.id_comp, List.nil_append, Category.assoc] using hEl
  | @comm_unit_letPair_r Γ Δ Θ s t u A B C c d x y hxy h₁ h₂ h₃ hxΓ hyΓ hv =>
    have hv_tu : CtxValid (shiftCtx d Δ ++ Θ) := ctxValid_drop_left3 hv
    have h_tu : HasType chip (shiftCtx d Δ ++ Θ) (Term.mkLetPair x y t u) C :=
      HasType.mkLetPair d hxy h₂ h₃ hv_tu
    have hp_QS : ((x, d, A) :: (y, d, B) :: (shiftCtx c Γ ++ Θ)).Perm
        (shiftCtx c Γ ++ (x, d, A) :: (y, d, B) :: Θ) :=
      ((List.perm_middle (a := (y, d, B))).symm.cons _).trans
        (List.perm_middle (a := (x, d, A))).symm
    have hv_su : CtxValid (shiftCtx c Γ ++ (x, d, A) :: (y, d, B) :: Θ) := by
      have hxΘ : x ∉ ctxVars Θ := fun hmem ↦
        (ctxValid_cons_iff.mp h₃.ctxValid).1 (by simp [ctxVars_cons, hmem])
      have hyΘ : y ∉ ctxVars Θ :=
        (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp h₃.ctxValid).2).1
      have h1 : CtxValid ((x, d, A) :: (y, d, B) :: (shiftCtx c Γ ++ Θ)) := by
        rw [ctxValid_cons_iff, ctxValid_cons_iff]
        refine ⟨by simp [ctxVars_cons, ctxVars_append, ctxVars_shiftCtx, hxy, hxΓ, hxΘ],
          by simp [ctxVars_append, ctxVars_shiftCtx, hyΓ, hyΘ], ctxValid_drop_mid3 hv⟩
      exact ctxValid_of_perm hp_QS h1
    have h_su : HasType chip ((x, d, A) :: (y, d, B) :: (shiftCtx c Γ ++ Θ)) (.letUnit s u) C :=
      (HasType.letUnit c h₁ h₃ hv_su).perm hp_QS.symm
    have hp_ST : (shiftCtx c Γ ++ shiftCtx d Δ ++ Θ).Perm
        (shiftCtx d Δ ++ (shiftCtx c Γ ++ Θ)) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := shiftCtx c Γ) (l₂ := shiftCtx d Δ)).append_right Θ
    have h_lhs' : HasType chip (shiftCtx c Γ ++ (shiftCtx d Δ ++ Θ))
        (.letUnit s (Term.mkLetPair x y t u)) C := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (shiftCtx d Δ ++ (shiftCtx c Γ ++ Θ))
        (Term.mkLetPair x y t (.letUnit s u)) C := HasType.perm hp_ST ht
    have hEl := elimAction_elim_r M (S := shiftCtx c Γ) (P := []) (T := shiftCtx d Δ)
      (Q := [(x, d, A), (y, d, B)]) (Θ := Θ)
      (elimUnitHom M c h₁) (elimPairHom M d x y h₂) (interp M h₃)
      (ctxValid_nodup hv) (ctxValid_nodup hv_tu) (ctxValid_nodup h_su.ctxValid)
      (ctxValid_nodup h₃.ctxValid) hp_ST (List.Perm.refl _) hp_QS (List.Perm.refl _)
    rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
      interp_letUnit_eq_elimAction M c h₁ h_tu (by simpa [List.append_assoc] using hv) h_lhs',
      interp_mkLetPair_eq_elimAction M d x y hxy h₂ h₃ hv_tu h_tu,
      interp_perm M hp_ST ht h_rhs',
      interp_mkLetPair_eq_elimAction M d x y hxy h₂ h_su (ctxValid_of_perm hp_ST hv) h_rhs',
      interp_perm M hp_QS h_su (HasType.letUnit c h₁ h₃ hv_su),
      interp_letUnit_eq_elimAction M c h₁ h₃ hv_su (HasType.letUnit c h₁ h₃ hv_su)]
    simpa only [ctxPermIso_refl, Iso.refl_hom, eqToHom_refl, Category.id_comp,
      List.nil_append] using hEl
  | @comm_unit_box Γ Δ s t A c d h₁ h₂ hv =>
    have h_bt : HasType chip (shiftCtx d Δ) (.box d t) (.box d A) := HasType.box d h₂
    have hv_st : CtxValid (shiftCtx c Γ ++ Δ) := by
      have heq : shiftCtx d (shiftCtx c Γ ++ Δ) = shiftCtx (d + c) Γ ++ shiftCtx d Δ := by
        simp [shiftCtx_append, shiftCtx_add]
      exact (ctxValid_shiftCtx_iff d _).mp (heq ▸ hv)
    have h_st : HasType chip (shiftCtx c Γ ++ Δ) (.letUnit s t) A :=
      HasType.letUnit c h₁ h₂ hv_st
    have h_rhs' : HasType chip (shiftCtx d (shiftCtx c Γ ++ Δ)) (.box d (.letUnit s t))
        (.box d A) := HasType.box d h_st
    have hEq : shiftCtx (d + c) Γ ++ shiftCtx d Δ = shiftCtx d (shiftCtx c Γ ++ Δ) := by
      simp [shiftCtx_append, shiftCtx_add]
    exact sound_comm_box M d (shiftCtx_add d c Γ).symm (shiftCtx_nil d).symm
      (elimUnitHom M c h₁) (elimUnitHom M (d + c) h₁)
      (elimShiftCompat_unit M d c h₁) h₂ h_bt hs ht
      (interp_letUnit_eq_elimAction M (d + c) h₁ h_bt hv hs)
      (by rw [interp_cast M hEq.symm rfl h_rhs' ht, interp_box M d h_st h_rhs',
        interp_letUnit_eq_elimAction M c h₁ h₂ hv_st h_st])
  | @comm_unit_letBox_l Γ Δ Θ s t u A B c d e x h₁ h₂ h₃ hv =>
    have hv_tu : CtxValid (shiftCtx (e - d) Δ ++ Θ) := ctxValid_drop_left3 hv
    have h_tu : HasType chip (shiftCtx (e - d) Δ ++ Θ) (Term.mkLetBox d x t u) B :=
      HasType.mkLetBox d e h₂ h₃ hv_tu
    have hv_st : CtxValid (shiftCtx (c - (e - d)) Γ ++ Δ) := ctxValid_shift_sub3 hv
    have h_st : HasType chip (shiftCtx (c - (e - d)) Γ ++ Δ) (.letUnit s t) (.box d A) :=
      HasType.letUnit (c - (e - d)) h₁ h₂ hv_st
    have hS : shiftCtx c Γ = shiftCtx (e - d) (shiftCtx (c - (e - d)) Γ) := by
      rw [shiftCtx_add]; congr 1; omega
    have hSh : shiftCtx c Γ ++ shiftCtx (e - d) Δ ++ Θ =
        shiftCtx (e - d) (shiftCtx (c - (e - d)) Γ ++ Δ) ++ Θ := by rw [hS, shiftCtx_append]
    have h_lhs' : HasType chip (shiftCtx c Γ ++ (shiftCtx (e - d) Δ ++ Θ))
        (.letUnit s (Term.mkLetBox d x t u)) B := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (shiftCtx (e - d) (shiftCtx (c - (e - d)) Γ ++ Δ) ++ Θ)
        (Term.mkLetBox d x (.letUnit s t) u) B := hSh ▸ ht
    have hEl := elimAction_elim_l M (e - d) (Q := [(x, e, A)]) hS (shiftCtx_nil (e - d)).symm
      (elimUnitHom M (c - (e - d)) h₁) (elimUnitHom M c h₁)
      (elimShiftCompat_unit_eq M (by omega : (e - d) + (c - (e - d)) = c) h₁) (interp M h₂)
      ((M.actMulEq (sub_add_cancel e d)).hom.app (interpTy M A) ≫
        (ρ_ ((M.act e).obj (interpTy M A))).inv)
      (interp M h₃)
    rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
      interp_letUnit_eq_elimAction M c h₁ h_tu (by simpa [List.append_assoc] using hv) h_lhs',
      interp_mkLetBox_eq_elimAction M d e x h₂ h₃ hv_tu h_tu, elimBoxHom_eq,
      interp_cast M hSh.symm rfl h_rhs' ht,
      interp_mkLetBox_eq_elimAction M d e x h_st h₃ (hSh ▸ hv) h_rhs', elimBoxHom_eq,
      interp_letUnit_eq_elimAction M (c - (e - d)) h₁ h₂ hv_st h_st]
    simpa only [eqToHom_refl, Category.id_comp, List.nil_append, Category.assoc] using hEl
  | @comm_unit_letBox_r Γ Δ Θ s t u A B c d e x h₁ h₂ h₃ hxΓ hv =>
    have hv_tu : CtxValid (shiftCtx (e - d) Δ ++ Θ) := ctxValid_drop_left3 hv
    have h_tu : HasType chip (shiftCtx (e - d) Δ ++ Θ) (Term.mkLetBox d x t u) B :=
      HasType.mkLetBox d e h₂ h₃ hv_tu
    have hxΘ : x ∉ ctxVars Θ := (ctxValid_cons_iff.mp h₃.ctxValid).1
    have hp_QS : ((x, e, A) :: (shiftCtx c Γ ++ Θ)).Perm (shiftCtx c Γ ++ (x, e, A) :: Θ) :=
      List.perm_middle.symm
    have hv_su : CtxValid (shiftCtx c Γ ++ (x, e, A) :: Θ) := by
      have h1 : CtxValid ((x, e, A) :: (shiftCtx c Γ ++ Θ)) := by
        rw [ctxValid_cons_iff]
        exact ⟨by simp [ctxVars_append, ctxVars_shiftCtx, hxΓ, hxΘ], ctxValid_drop_mid3 hv⟩
      exact ctxValid_of_perm hp_QS h1
    have h_su : HasType chip ((x, e, A) :: (shiftCtx c Γ ++ Θ)) (.letUnit s u) B :=
      (HasType.letUnit c h₁ h₃ hv_su).perm hp_QS.symm
    have hp_ST : (shiftCtx c Γ ++ shiftCtx (e - d) Δ ++ Θ).Perm
        (shiftCtx (e - d) Δ ++ (shiftCtx c Γ ++ Θ)) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := shiftCtx c Γ) (l₂ := shiftCtx (e - d) Δ)).append_right Θ
    have h_lhs' : HasType chip (shiftCtx c Γ ++ (shiftCtx (e - d) Δ ++ Θ))
        (.letUnit s (Term.mkLetBox d x t u)) B := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (shiftCtx (e - d) Δ ++ (shiftCtx c Γ ++ Θ))
        (Term.mkLetBox d x t (.letUnit s u)) B := HasType.perm hp_ST ht
    have hEl := elimAction_elim_r M (S := shiftCtx c Γ) (P := []) (T := shiftCtx (e - d) Δ)
      (Q := [(x, e, A)]) (Θ := Θ)
      (elimUnitHom M c h₁) (elimBoxHom M d e x h₂) (interp M h₃)
      (ctxValid_nodup hv) (ctxValid_nodup hv_tu) (ctxValid_nodup h_su.ctxValid)
      (ctxValid_nodup h₃.ctxValid) hp_ST (List.Perm.refl _) hp_QS (List.Perm.refl _)
    rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
      interp_letUnit_eq_elimAction M c h₁ h_tu (by simpa [List.append_assoc] using hv) h_lhs',
      interp_mkLetBox_eq_elimAction M d e x h₂ h₃ hv_tu h_tu,
      interp_perm M hp_ST ht h_rhs',
      interp_mkLetBox_eq_elimAction M d e x h₂ h_su (ctxValid_of_perm hp_ST hv) h_rhs',
      interp_perm M hp_QS h_su (HasType.letUnit c h₁ h₃ hv_su),
      interp_letUnit_eq_elimAction M c h₁ h₃ hv_su (HasType.letUnit c h₁ h₃ hv_su)]
    simpa only [ctxPermIso_refl, Iso.refl_hom, eqToHom_refl, Category.id_comp,
      List.nil_append] using hEl
  -- Commuting conversions, Group 2: `let (x, y)` outer
  | @comm_pair_letUnit_l Γ Δ Θ s t u A B C c d x y hxy h₁ h₂ h₃ hxΘ hyΘ hv =>
    have hxΔ : x ∉ ctxVars Δ := fun hmem ↦
      (ctxValid_cons_iff.mp h₂.ctxValid).1 (by simp [ctxVars_cons, hmem])
    have hyΔ : y ∉ ctxVars Δ := (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp h₂.ctxValid).2).1
    have hv_tu : CtxValid (shiftCtx d ((x, c, A) :: (y, c, B) :: Δ) ++ Θ) := by
      simp only [shiftCtx_cons, List.cons_append, ctxValid_cons_iff]
      refine ⟨by simp [ctxVars_cons, ctxVars_append, ctxVars_shiftCtx, hxy, hxΔ, hxΘ],
        by simp [ctxVars_append, ctxVars_shiftCtx, hyΔ, hyΘ], ctxValid_drop_left3 hv⟩
    have h_tu_raw : HasType chip (shiftCtx d ((x, c, A) :: (y, c, B) :: Δ) ++ Θ)
        (.letUnit t u) C := HasType.letUnit d h₂ h₃ hv_tu
    have h_tu : HasType chip ((x, d + c, A) :: (y, d + c, B) :: (shiftCtx d Δ ++ Θ))
        (.letUnit t u) C := by simpa [shiftCtx_cons] using h_tu_raw
    have hv_st : CtxValid (shiftCtx c Γ ++ Δ) := by
      have h1 : CtxValid (shiftCtx (d + c) Γ ++ shiftCtx d Δ) := ctxValid_append_left hv
      have heq : shiftCtx d (shiftCtx c Γ ++ Δ) = shiftCtx (d + c) Γ ++ shiftCtx d Δ := by
        simp [shiftCtx_append, shiftCtx_add]
      exact (ctxValid_shiftCtx_iff d _).mp (heq ▸ h1)
    have h_st : HasType chip (shiftCtx c Γ ++ Δ) (Term.mkLetPair x y s t) .unit :=
      HasType.mkLetPair c hxy h₁ h₂ hv_st
    have hSh : shiftCtx (d + c) Γ ++ shiftCtx d Δ ++ Θ =
        shiftCtx d (shiftCtx c Γ ++ Δ) ++ Θ := by simp [shiftCtx_append, shiftCtx_add]
    have h_lhs' : HasType chip (shiftCtx (d + c) Γ ++ (shiftCtx d Δ ++ Θ))
        (Term.mkLetPair x y s (.letUnit t u)) C := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (shiftCtx d (shiftCtx c Γ ++ Δ) ++ Θ)
        (.letUnit (Term.mkLetPair x y s t) u) C := hSh ▸ ht
    have hEl := elimAction_elim_l M d (Q := []) (shiftCtx_add d c Γ).symm
      (show [(x, d + c, A), (y, d + c, B)] = shiftCtx d [(x, c, A), (y, c, B)] by simp)
      (elimPairHom M c x y h₁) (elimPairHom M (d + c) x y h₁)
      (elimShiftCompat_pair M d c x y h₁) (interp M h₂)
      (Functor.OplaxMonoidal.η (M.act d)) (interp M h₃)
    rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
      interp_mkLetPair_eq_elimAction M (d + c) x y hxy h₁ h_tu
        (by simpa [List.append_assoc] using hv) h_lhs',
      interp_cast M (by simp [shiftCtx_cons]) rfl h_tu_raw h_tu,
      interp_letUnit_eq_elimAction M d h₂ h₃ hv_tu h_tu_raw, elimUnitHom_eq,
      interp_cast M hSh.symm rfl h_rhs' ht,
      interp_letUnit_eq_elimAction M d h_st h₃ (hSh ▸ hv) h_rhs', elimUnitHom_eq,
      interp_mkLetPair_eq_elimAction M c x y hxy h₁ h₂ hv_st h_st]
    simpa only [eqToHom_trans_assoc, Category.assoc, List.cons_append, List.nil_append] using hEl
  | @comm_pair_letUnit_r Γ Δ Θ s t u A B C c d x y hxy h₁ h₂ h₃ hxΔ hyΔ hv =>
    have hxΘ : x ∉ ctxVars Θ := fun hmem ↦
      (ctxValid_cons_iff.mp h₃.ctxValid).1 (by simp [ctxVars_cons, hmem])
    have hyΘ : y ∉ ctxVars Θ := (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp h₃.ctxValid).2).1
    have hp_PT : ((x, c, A) :: (y, c, B) :: (shiftCtx d Δ ++ Θ)).Perm
        (shiftCtx d Δ ++ (x, c, A) :: (y, c, B) :: Θ) :=
      ((List.perm_middle (a := (y, c, B))).symm.cons _).trans
        (List.perm_middle (a := (x, c, A))).symm
    have hv_tu_mid : CtxValid ((x, c, A) :: (y, c, B) :: (shiftCtx d Δ ++ Θ)) := by
      rw [ctxValid_cons_iff, ctxValid_cons_iff]
      refine ⟨by simp [ctxVars_cons, ctxVars_append, ctxVars_shiftCtx, hxy, hxΔ, hxΘ],
        by simp [ctxVars_append, ctxVars_shiftCtx, hyΔ, hyΘ], ctxValid_drop_left3 hv⟩
    have hv_tu : CtxValid (shiftCtx d Δ ++ (x, c, A) :: (y, c, B) :: Θ) :=
      ctxValid_of_perm hp_PT hv_tu_mid
    have h_tu_raw : HasType chip (shiftCtx d Δ ++ (x, c, A) :: (y, c, B) :: Θ)
        (.letUnit t u) C := HasType.letUnit d h₂ h₃ hv_tu
    have h_tu : HasType chip ((x, c, A) :: (y, c, B) :: (shiftCtx d Δ ++ Θ))
        (.letUnit t u) C := h_tu_raw.perm hp_PT.symm
    have hv_su : CtxValid (shiftCtx c Γ ++ Θ) := ctxValid_drop_mid3 hv
    have h_su : HasType chip (shiftCtx c Γ ++ Θ) (Term.mkLetPair x y s u) C :=
      HasType.mkLetPair c hxy h₁ h₃ hv_su
    have hp_ST : (shiftCtx c Γ ++ shiftCtx d Δ ++ Θ).Perm
        (shiftCtx d Δ ++ (shiftCtx c Γ ++ Θ)) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := shiftCtx c Γ) (l₂ := shiftCtx d Δ)).append_right Θ
    have h_lhs' : HasType chip (shiftCtx c Γ ++ (shiftCtx d Δ ++ Θ))
        (Term.mkLetPair x y s (.letUnit t u)) C := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (shiftCtx d Δ ++ (shiftCtx c Γ ++ Θ))
        (.letUnit t (Term.mkLetPair x y s u)) C := HasType.perm hp_ST ht
    have hEl := elimAction_elim_r M (S := shiftCtx c Γ) (P := [(x, c, A), (y, c, B)])
      (T := shiftCtx d Δ) (Q := []) (Θ := Θ)
      (elimPairHom M c x y h₁) (elimUnitHom M d h₂) (interp M h₃)
      (ctxValid_nodup hv) (ctxValid_nodup hv_tu_mid) (ctxValid_nodup hv_su)
      (ctxValid_nodup h₃.ctxValid) hp_ST hp_PT (List.Perm.refl _) (List.Perm.refl _)
    rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
      interp_mkLetPair_eq_elimAction M c x y hxy h₁ h_tu
        (by simpa [List.append_assoc] using hv) h_lhs',
      interp_perm M hp_PT h_tu h_tu_raw,
      interp_letUnit_eq_elimAction M d h₂ h₃ hv_tu h_tu_raw,
      interp_perm M hp_ST ht h_rhs',
      interp_letUnit_eq_elimAction M d h₂ h_su (ctxValid_of_perm hp_ST hv) h_rhs',
      interp_mkLetPair_eq_elimAction M c x y hxy h₁ h₃ hv_su h_su]
    simpa only [ctxPermIso_refl, Iso.refl_hom, eqToHom_refl, Category.id_comp,
      List.nil_append] using hEl
  | @comm_pair_gate g i₀ Γ Δs s ts A B c x y hxy h₁ h_i₀ h_rest hxy_rest hv =>
    let dg : ℤ := -(chip.duration g : ℤ)
    have hP : [(x, dg + c, A), (y, dg + c, B)] = shiftCtx dg [(x, c, A), (y, c, B)] := by
      simp
    have hp_P : ([(x, dg + c, A), (y, dg + c, B)] ++
        concatCtx fun i ↦ shiftCtx dg (Δs i)).Perm
        (concatCtx fun i ↦ shiftCtx dg (Function.update Δs i₀
          ((x, c, A) :: (y, c, B) :: Δs i₀) i)) :=
      (concatCtx_update_perm (fun i ↦ shiftCtx dg (Δs i)) i₀
        [(x, dg + c, A), (y, dg + c, B)]).trans (by
        have hEq : Function.update (fun i ↦ shiftCtx dg (Δs i)) i₀
            ([(x, dg + c, A), (y, dg + c, B)] ++ shiftCtx dg (Δs i₀)) =
            fun i ↦ shiftCtx dg (Function.update Δs i₀
              ((x, c, A) :: (y, c, B) :: Δs i₀) i) := by
          funext i; by_cases hi : i = i₀
          · subst hi; simp [shiftCtx_cons]
          · simp [Function.update_of_ne hi]
        rw [hEq])
    have hx_i₀ : x ∉ ctxVars (Δs i₀) := fun hmem ↦
      (ctxValid_cons_iff.mp h_i₀.ctxValid).1 (by simp [ctxVars_cons, hmem])
    have hy_i₀ : y ∉ ctxVars (Δs i₀) :=
      (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp h_i₀.ctxValid).2).1
    have hxy_all : x ∉ ctxVars (concatCtx fun i ↦ shiftCtx dg (Δs i)) ∧
        y ∉ ctxVars (concatCtx fun i ↦ shiftCtx dg (Δs i)) := by
      constructor
      · intro hmem
        rw [ctxVars_concatCtx, List.mem_flatten] at hmem
        rcases hmem with ⟨l, hl, hmem'⟩
        rcases List.mem_ofFn.mp hl with ⟨i, rfl⟩
        rw [ctxVars_shiftCtx] at hmem'
        by_cases hi : i = i₀
        · subst hi; exact hx_i₀ hmem'
        · exact (hxy_rest i hi).1 hmem'
      · intro hmem
        rw [ctxVars_concatCtx, List.mem_flatten] at hmem
        rcases hmem with ⟨l, hl, hmem'⟩
        rcases List.mem_ofFn.mp hl with ⟨i, rfl⟩
        rw [ctxVars_shiftCtx] at hmem'
        by_cases hi : i = i₀
        · subst hi; exact hy_i₀ hmem'
        · exact (hxy_rest i hi).2 hmem'
    have hv_gP : CtxValid ([(x, dg + c, A), (y, dg + c, B)] ++
        concatCtx fun i ↦ shiftCtx dg (Δs i)) := by
      simp only [List.cons_append, List.nil_append, ctxValid_cons_iff]
      exact ⟨by simp [ctxVars_cons, hxy, hxy_all.1], hxy_all.2, ctxValid_append_right hv⟩
    have hts_P : ∀ i, HasType chip (Function.update Δs i₀ ((x, c, A) :: (y, c, B) :: Δs i₀) i)
        (ts i) (.qubit (chip.qubits g i)) := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simpa using h_i₀
      · simp only [Function.update_of_ne hi]; exact h_rest i hi
    have h_gP : HasType chip ((x, dg + c, A) :: (y, dg + c, B) ::
        concatCtx fun i ↦ shiftCtx dg (Δs i)) (.gate g ts) (gateOutTy g) :=
      (HasType.gate g _ ts hts_P (ctxValid_of_perm hp_P hv_gP)).perm hp_P.symm
    have hp_S : (shiftCtx (dg + c) Γ ++ concatCtx fun i ↦ shiftCtx dg (Δs i)).Perm
        (concatCtx fun i ↦ shiftCtx dg
          (Function.update Δs i₀ (shiftCtx c Γ ++ Δs i₀) i)) :=
      (concatCtx_update_perm (fun i ↦ shiftCtx dg (Δs i)) i₀ (shiftCtx (dg + c) Γ)).trans (by
        have hEq : Function.update (fun i ↦ shiftCtx dg (Δs i)) i₀
            (shiftCtx (dg + c) Γ ++ shiftCtx dg (Δs i₀)) =
            fun i ↦ shiftCtx dg (Function.update Δs i₀ (shiftCtx c Γ ++ Δs i₀) i) := by
          funext i; by_cases hi : i = i₀
          · subst hi; simp [shiftCtx_append, shiftCtx_add]
          · simp [Function.update_of_ne hi]
        rw [hEq])
    have hv_i₀ : CtxValid (shiftCtx c Γ ++ Δs i₀) := by
      have h1 := ctxValid_of_concat_elem' (ctxValid_of_perm hp_S hv) i₀
      rw [ctxValid_shiftCtx_iff] at h1; simpa using h1
    have he_i₀ : HasType chip (shiftCtx c Γ ++ Δs i₀)
        (Term.mkLetPair x y s (ts i₀)) (.qubit (chip.qubits g i₀)) :=
      HasType.mkLetPair c hxy h₁ h_i₀ hv_i₀
    exact sound_comm_gate M g i₀ Δs ts (Term.mkLetPair x y s (ts i₀))
      (shiftCtx_add dg c Γ).symm hP (elimPairHom M c x y h₁) (elimPairHom M (dg + c) x y h₁)
      (elimShiftCompat_pair M dg c x y h₁) h_i₀ h_rest he_i₀
      (interp_mkLetPair_eq_elimAction M c x y hxy h₁ h_i₀ hv_i₀ he_i₀)
      h_gP hs ht (interp_mkLetPair_eq_elimAction M (dg + c) x y hxy h₁ h_gP hv hs)
  | @comm_pair_pair_l Γ Δ Θ s t u A B C D c x y hxy h₁ h₂ h₃ hxΘ hyΘ hv =>
    have hxΔ : x ∉ ctxVars Δ := fun hmem ↦
      (ctxValid_cons_iff.mp h₂.ctxValid).1 (by simp [ctxVars_cons, hmem])
    have hyΔ : y ∉ ctxVars Δ := (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp h₂.ctxValid).2).1
    have hv_tu : CtxValid (((x, c, A) :: (y, c, B) :: Δ) ++ Θ) := by
      simp only [List.cons_append, ctxValid_cons_iff]
      exact ⟨by simp [ctxVars_cons, ctxVars_append, hxy, hxΔ, hxΘ],
        by simp [ctxVars_append, hyΔ, hyΘ], ctxValid_drop_left3 hv⟩
    have h_tu : HasType chip ((x, c, A) :: (y, c, B) :: (Δ ++ Θ)) (.pair t u) (.tensor C D) := by
      simpa [List.cons_append] using HasType.pair h₂ h₃ hv_tu
    have hv_st : CtxValid (shiftCtx c Γ ++ Δ) := ctxValid_append_left hv
    have h_st : HasType chip (shiftCtx c Γ ++ Δ) (Term.mkLetPair x y s t) C :=
      HasType.mkLetPair c hxy h₁ h₂ hv_st
    have h_lhs' : HasType chip (shiftCtx c Γ ++ (Δ ++ Θ))
        (Term.mkLetPair x y s (.pair t u)) (.tensor C D) := by simpa [List.append_assoc] using hs
    exact sound_comm_pair_l M (S := shiftCtx c Γ) (P := [(x, c, A), (y, c, B)])
      (elimPairHom M c x y h₁) h₂ h₃ h_tu hs ht
      (by rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
        interp_mkLetPair_eq_elimAction M c x y hxy h₁ h_tu
          (by simpa [List.append_assoc] using hv) h_lhs'])
      (by rw [interp_pair M h_st h₃ hv ht,
        interp_mkLetPair_eq_elimAction M c x y hxy h₁ h₂ hv_st h_st])
  | @comm_pair_pair_r Γ Δ Θ s t u A B C D c x y hxy h₁ h₂ h₃ hxΔ hyΔ hv =>
    have hxΘ : x ∉ ctxVars Θ := fun hmem ↦
      (ctxValid_cons_iff.mp h₃.ctxValid).1 (by simp [ctxVars_cons, hmem])
    have hyΘ : y ∉ ctxVars Θ := (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp h₃.ctxValid).2).1
    have hpP : ((x, c, A) :: (y, c, B) :: (Δ ++ Θ)).Perm (Δ ++ (x, c, A) :: (y, c, B) :: Θ) :=
      ((List.perm_middle (a := (y, c, B))).symm.cons _).trans
        (List.perm_middle (a := (x, c, A))).symm
    have hv_tu_mid : CtxValid ((x, c, A) :: (y, c, B) :: (Δ ++ Θ)) := by
      rw [ctxValid_cons_iff, ctxValid_cons_iff]
      exact ⟨by simp [ctxVars_cons, ctxVars_append, hxy, hxΔ, hxΘ],
        by simp [ctxVars_append, hyΔ, hyΘ], ctxValid_drop_left3 hv⟩
    have h_tu : HasType chip ((x, c, A) :: (y, c, B) :: (Δ ++ Θ)) (.pair t u) (.tensor C D) :=
      (HasType.pair h₂ h₃ (ctxValid_of_perm hpP hv_tu_mid)).perm hpP.symm
    have hv_su : CtxValid (shiftCtx c Γ ++ Θ) := ctxValid_drop_mid3 hv
    have h_su : HasType chip (shiftCtx c Γ ++ Θ) (Term.mkLetPair x y s u) D :=
      HasType.mkLetPair c hxy h₁ h₃ hv_su
    have hpS : (shiftCtx c Γ ++ Δ ++ Θ).Perm (Δ ++ (shiftCtx c Γ ++ Θ)) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := shiftCtx c Γ) (l₂ := Δ)).append_right Θ
    have h_lhs' : HasType chip (shiftCtx c Γ ++ (Δ ++ Θ))
        (Term.mkLetPair x y s (.pair t u)) (.tensor C D) := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (Δ ++ (shiftCtx c Γ ++ Θ))
        (.pair t (Term.mkLetPair x y s u)) (.tensor C D) := HasType.perm hpS ht
    exact sound_comm_pair_r M (S := shiftCtx c Γ) (P := [(x, c, A), (y, c, B)])
      (elimPairHom M c x y h₁) h₂ h₃ h_tu hs ht hpS hpP
      (by rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
        interp_mkLetPair_eq_elimAction M c x y hxy h₁ h_tu
          (by simpa [List.append_assoc] using hv) h_lhs'])
      (by rw [interp_perm M hpS ht h_rhs', interp_pair M h₂ h_su (ctxValid_of_perm hpS hv) h_rhs',
        interp_mkLetPair_eq_elimAction M c x y hxy h₁ h₃ hv_su h_su])
  | @comm_pair_letPair_l Γ Δ Θ s t u A B C D E c d x y z w hxy hzw h₁ h₂ h₃
      hxΘ hyΘ _ _ _ _ hv =>
    have hxΔ : x ∉ ctxVars Δ := fun hmem ↦
      (ctxValid_cons_iff.mp h₂.ctxValid).1 (by simp [ctxVars_cons, hmem])
    have hyΔ : y ∉ ctxVars Δ := (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp h₂.ctxValid).2).1
    have hv_tu : CtxValid (shiftCtx d ((x, c, A) :: (y, c, B) :: Δ) ++ Θ) := by
      simp only [shiftCtx_cons, List.cons_append, ctxValid_cons_iff]
      exact ⟨by simp [ctxVars_cons, ctxVars_append, ctxVars_shiftCtx, hxy, hxΔ, hxΘ],
        by simp [ctxVars_append, ctxVars_shiftCtx, hyΔ, hyΘ], ctxValid_drop_left3 hv⟩
    have h_tu_raw : HasType chip (shiftCtx d ((x, c, A) :: (y, c, B) :: Δ) ++ Θ)
        (Term.mkLetPair z w t u) E := HasType.mkLetPair d hzw h₂ h₃ hv_tu
    have h_tu : HasType chip ((x, d + c, A) :: (y, d + c, B) :: (shiftCtx d Δ ++ Θ))
        (Term.mkLetPair z w t u) E := by simpa [shiftCtx_cons] using h_tu_raw
    have hv_st : CtxValid (shiftCtx c Γ ++ Δ) := by
      have h1 : CtxValid (shiftCtx (d + c) Γ ++ shiftCtx d Δ) := ctxValid_append_left hv
      have heq : shiftCtx d (shiftCtx c Γ ++ Δ) = shiftCtx (d + c) Γ ++ shiftCtx d Δ := by
        simp [shiftCtx_append, shiftCtx_add]
      exact (ctxValid_shiftCtx_iff d _).mp (heq ▸ h1)
    have h_st : HasType chip (shiftCtx c Γ ++ Δ) (Term.mkLetPair x y s t) (.tensor C D) :=
      HasType.mkLetPair c hxy h₁ h₂ hv_st
    have hSh : shiftCtx (d + c) Γ ++ shiftCtx d Δ ++ Θ =
        shiftCtx d (shiftCtx c Γ ++ Δ) ++ Θ := by simp [shiftCtx_append, shiftCtx_add]
    have h_lhs' : HasType chip (shiftCtx (d + c) Γ ++ (shiftCtx d Δ ++ Θ))
        (Term.mkLetPair x y s (Term.mkLetPair z w t u)) E := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (shiftCtx d (shiftCtx c Γ ++ Δ) ++ Θ)
        (Term.mkLetPair z w (Term.mkLetPair x y s t) u) E := hSh ▸ ht
    have hEl := elimAction_elim_l M d (Q := [(z, d, C), (w, d, D)]) (shiftCtx_add d c Γ).symm
      (show [(x, d + c, A), (y, d + c, B)] = shiftCtx d [(x, c, A), (y, c, B)] by simp)
      (elimPairHom M c x y h₁) (elimPairHom M (d + c) x y h₁)
      (elimShiftCompat_pair M d c x y h₁) (interp M h₂)
      (Functor.OplaxMonoidal.δ (M.act d) (interpTy M C) (interpTy M D) ≫
        ((M.act d).obj (interpTy M C) ◁ (ρ_ ((M.act d).obj (interpTy M D))).inv))
      (interp M h₃)
    have hL_tu : elimPairHom M d z w h₂ =
        (ctxShiftIso M d ((x, c, A) :: (y, c, B) :: Δ)).hom ≫ (M.act d).map (interp M h₂) ≫
          Functor.OplaxMonoidal.δ (M.act d) (interpTy M C) (interpTy M D) ≫
          ((M.act d).obj (interpTy M C) ◁ (ρ_ ((M.act d).obj (interpTy M D))).inv) := rfl
    have hR_st : elimPairHom M d z w h_st =
        (ctxShiftIso M d (shiftCtx c Γ ++ Δ)).hom ≫
          (M.act d).map (elimAction M (elimPairHom M c x y h₁) (interp M h₂)) ≫
          Functor.OplaxMonoidal.δ (M.act d) (interpTy M C) (interpTy M D) ≫
          ((M.act d).obj (interpTy M C) ◁ (ρ_ ((M.act d).obj (interpTy M D))).inv) := by
      rw [elimPairHom_eq, interp_mkLetPair_eq_elimAction M c x y hxy h₁ h₂ hv_st h_st]
    rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
      interp_mkLetPair_eq_elimAction M (d + c) x y hxy h₁ h_tu
        (by simpa [List.append_assoc] using hv) h_lhs',
      interp_cast M (by simp [shiftCtx_cons]) rfl h_tu_raw h_tu,
      interp_mkLetPair_eq_elimAction M d z w hzw h₂ h₃ hv_tu h_tu_raw, hL_tu,
      interp_cast M hSh.symm rfl h_rhs' ht,
      interp_mkLetPair_eq_elimAction M d z w hzw h_st h₃ (hSh ▸ hv) h_rhs', hR_st]
    simpa only [eqToHom_trans_assoc, Category.assoc, List.cons_append, List.nil_append] using hEl
  | @comm_pair_letPair_r Γ Δ Θ s t u A B C D E c d x y z w hxy hzw h₁ h₂ h₃
      hxΔ hyΔ hzΓ hwΓ hv =>
    have hv3 := h₃.ctxValid
    have hx_rest := (ctxValid_cons_iff.mp hv3).1
    have hy_rest := (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hv3).2).1
    have hz_rest := (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hv3).2).2).1
    have hw_rest := (ctxValid_cons_iff.mp
      (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hv3).2).2).2).1
    have hp_PT : ((x, c, A) :: (y, c, B) :: (shiftCtx d Δ ++ Θ)).Perm
        (shiftCtx d Δ ++ (x, c, A) :: (y, c, B) :: Θ) :=
      ((List.perm_middle (a := (y, c, B))).symm.cons _).trans
        (List.perm_middle (a := (x, c, A))).symm
    have hp_QP : ((z, d, C) :: (w, d, D) :: (x, c, A) :: (y, c, B) :: Θ).Perm
        ((x, c, A) :: (y, c, B) :: (z, d, C) :: (w, d, D) :: Θ) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := [(z, d, C), (w, d, D)])
          (l₂ := [(x, c, A), (y, c, B)])).append_right Θ
    have hp_QS : ((z, d, C) :: (w, d, D) :: (shiftCtx c Γ ++ Θ)).Perm
        (shiftCtx c Γ ++ (z, d, C) :: (w, d, D) :: Θ) :=
      ((List.perm_middle (a := (w, d, D))).symm.cons _).trans
        (List.perm_middle (a := (z, d, C))).symm
    have hp_ST : (shiftCtx c Γ ++ shiftCtx d Δ ++ Θ).Perm
        (shiftCtx d Δ ++ (shiftCtx c Γ ++ Θ)) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := shiftCtx c Γ) (l₂ := shiftCtx d Δ)).append_right Θ
    have hxΘ : x ∉ ctxVars Θ := fun hmem ↦ hx_rest (by simp [ctxVars_cons, hmem])
    have hyΘ : y ∉ ctxVars Θ := fun hmem ↦ hy_rest (by simp [ctxVars_cons, hmem])
    have hzΘ : z ∉ ctxVars Θ := fun hmem ↦ hz_rest (by simp [ctxVars_cons, hmem])
    have hv_tu_mid : CtxValid ((x, c, A) :: (y, c, B) :: (shiftCtx d Δ ++ Θ)) := by
      rw [ctxValid_cons_iff, ctxValid_cons_iff]
      refine ⟨by simp [ctxVars_cons, ctxVars_append, ctxVars_shiftCtx, hxy, hxΔ, hxΘ],
        by simp [ctxVars_append, ctxVars_shiftCtx, hyΔ, hyΘ], ctxValid_drop_left3 hv⟩
    have hv_tu : CtxValid (shiftCtx d Δ ++ (x, c, A) :: (y, c, B) :: Θ) :=
      ctxValid_of_perm hp_PT hv_tu_mid
    have h_u_swap : HasType chip ((z, d, C) :: (w, d, D) :: (x, c, A) :: (y, c, B) :: Θ) u E :=
      h₃.perm hp_QP.symm
    have h_tu_raw : HasType chip (shiftCtx d Δ ++ (x, c, A) :: (y, c, B) :: Θ)
        (Term.mkLetPair z w t u) E := HasType.mkLetPair d hzw h₂ h_u_swap hv_tu
    have h_tu : HasType chip ((x, c, A) :: (y, c, B) :: (shiftCtx d Δ ++ Θ))
        (Term.mkLetPair z w t u) E := h_tu_raw.perm hp_PT.symm
    have hv_su_mid : CtxValid ((z, d, C) :: (w, d, D) :: (shiftCtx c Γ ++ Θ)) := by
      rw [ctxValid_cons_iff, ctxValid_cons_iff]
      exact ⟨by simp [ctxVars_cons, ctxVars_append, ctxVars_shiftCtx, hzw, hzΓ, hzΘ],
        by simp [ctxVars_append, ctxVars_shiftCtx, hwΓ, hw_rest], ctxValid_drop_mid3 hv⟩
    have hv_su : CtxValid (shiftCtx c Γ ++ (z, d, C) :: (w, d, D) :: Θ) :=
      ctxValid_of_perm hp_QS hv_su_mid
    have h_su_raw : HasType chip (shiftCtx c Γ ++ (z, d, C) :: (w, d, D) :: Θ)
        (Term.mkLetPair x y s u) E := HasType.mkLetPair c hxy h₁ h₃ hv_su
    have h_su : HasType chip ((z, d, C) :: (w, d, D) :: (shiftCtx c Γ ++ Θ))
        (Term.mkLetPair x y s u) E := h_su_raw.perm hp_QS.symm
    have h_lhs' : HasType chip (shiftCtx c Γ ++ (shiftCtx d Δ ++ Θ))
        (Term.mkLetPair x y s (Term.mkLetPair z w t u)) E := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (shiftCtx d Δ ++ (shiftCtx c Γ ++ Θ))
        (Term.mkLetPair z w t (Term.mkLetPair x y s u)) E := HasType.perm hp_ST ht
    have hEl := elimAction_elim_r M (S := shiftCtx c Γ) (P := [(x, c, A), (y, c, B)])
      (T := shiftCtx d Δ) (Q := [(z, d, C), (w, d, D)]) (Θ := Θ)
      (elimPairHom M c x y h₁) (elimPairHom M d z w h₂) (interp M h₃)
      (ctxValid_nodup hv) (ctxValid_nodup hv_tu_mid) (ctxValid_nodup hv_su_mid)
      (ctxValid_nodup h_u_swap.ctxValid) hp_ST hp_PT hp_QS hp_QP
    rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
      interp_mkLetPair_eq_elimAction M c x y hxy h₁ h_tu
        (by simpa [List.append_assoc] using hv) h_lhs',
      interp_perm M hp_PT h_tu h_tu_raw,
      interp_mkLetPair_eq_elimAction M d z w hzw h₂ h_u_swap hv_tu h_tu_raw,
      interp_perm M hp_QP h_u_swap h₃,
      interp_perm M hp_ST ht h_rhs',
      interp_mkLetPair_eq_elimAction M d z w hzw h₂ h_su (ctxValid_of_perm hp_ST hv) h_rhs',
      interp_perm M hp_QS h_su h_su_raw,
      interp_mkLetPair_eq_elimAction M c x y hxy h₁ h₃ hv_su h_su_raw]
    simpa only [eqToHom_refl, Category.id_comp] using hEl
  | @comm_pair_box Γ Δ s t A B C c d x y hxy h₁ h₂ hv =>
    have h_bt_raw : HasType chip (shiftCtx d ((x, c, A) :: (y, c, B) :: Δ))
        (.box d t) (.box d C) := HasType.box d h₂
    have h_bt : HasType chip ((x, d + c, A) :: (y, d + c, B) :: shiftCtx d Δ)
        (.box d t) (.box d C) := by simpa [shiftCtx_cons] using h_bt_raw
    have hv_st : CtxValid (shiftCtx c Γ ++ Δ) := by
      have heq : shiftCtx d (shiftCtx c Γ ++ Δ) = shiftCtx (d + c) Γ ++ shiftCtx d Δ := by
        simp [shiftCtx_append, shiftCtx_add]
      exact (ctxValid_shiftCtx_iff d _).mp (heq ▸ hv)
    have h_st : HasType chip (shiftCtx c Γ ++ Δ) (Term.mkLetPair x y s t) C :=
      HasType.mkLetPair c hxy h₁ h₂ hv_st
    have h_rhs' : HasType chip (shiftCtx d (shiftCtx c Γ ++ Δ))
        (.box d (Term.mkLetPair x y s t)) (.box d C) := HasType.box d h_st
    have hEq : shiftCtx (d + c) Γ ++ shiftCtx d Δ = shiftCtx d (shiftCtx c Γ ++ Δ) := by
      simp [shiftCtx_append, shiftCtx_add]
    exact sound_comm_box M d (shiftCtx_add d c Γ).symm
      (show [(x, d + c, A), (y, d + c, B)] = shiftCtx d [(x, c, A), (y, c, B)] by simp)
      (elimPairHom M c x y h₁) (elimPairHom M (d + c) x y h₁)
      (elimShiftCompat_pair M d c x y h₁) h₂ h_bt hs ht
      (interp_mkLetPair_eq_elimAction M (d + c) x y hxy h₁ h_bt hv hs)
      (by rw [interp_cast M hEq.symm rfl h_rhs' ht, interp_box M d h_st h_rhs',
        interp_mkLetPair_eq_elimAction M c x y hxy h₁ h₂ hv_st h_st])
  | @comm_pair_letBox_l Γ Δ Θ s t u A B C D c d e x y z hxy h₁ h₂ h₃ hxΘ hyΘ _ _ hv =>
    have hxΔ : x ∉ ctxVars Δ := fun hmem ↦
      (ctxValid_cons_iff.mp h₂.ctxValid).1 (by simp [ctxVars_cons, hmem])
    have hyΔ : y ∉ ctxVars Δ := (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp h₂.ctxValid).2).1
    have hv_tu : CtxValid (shiftCtx (e - d) ((x, c, A) :: (y, c, B) :: Δ) ++ Θ) := by
      simp only [shiftCtx_cons, List.cons_append, ctxValid_cons_iff]
      exact ⟨by simp [ctxVars_cons, ctxVars_append, ctxVars_shiftCtx, hxy, hxΔ, hxΘ],
        by simp [ctxVars_append, ctxVars_shiftCtx, hyΔ, hyΘ], ctxValid_drop_left3 hv⟩
    have h_tu_raw : HasType chip (shiftCtx (e - d) ((x, c, A) :: (y, c, B) :: Δ) ++ Θ)
        (Term.mkLetBox d z t u) D := HasType.mkLetBox d e h₂ h₃ hv_tu
    have h_tu : HasType chip ((x, e - d + c, A) :: (y, e - d + c, B) :: (shiftCtx (e - d) Δ ++ Θ))
        (Term.mkLetBox d z t u) D := by simpa [shiftCtx_cons] using h_tu_raw
    have hv_st : CtxValid (shiftCtx c Γ ++ Δ) := by
      have h1 : CtxValid (shiftCtx (e - d + c) Γ ++ shiftCtx (e - d) Δ) := ctxValid_append_left hv
      have heq : shiftCtx (e - d) (shiftCtx c Γ ++ Δ) =
          shiftCtx (e - d + c) Γ ++ shiftCtx (e - d) Δ := by simp [shiftCtx_append, shiftCtx_add]
      exact (ctxValid_shiftCtx_iff (e - d) _).mp (heq ▸ h1)
    have h_st : HasType chip (shiftCtx c Γ ++ Δ) (Term.mkLetPair x y s t) (.box d C) :=
      HasType.mkLetPair c hxy h₁ h₂ hv_st
    have hSh : shiftCtx (e - d + c) Γ ++ shiftCtx (e - d) Δ ++ Θ =
        shiftCtx (e - d) (shiftCtx c Γ ++ Δ) ++ Θ := by simp [shiftCtx_append, shiftCtx_add]
    have h_lhs' : HasType chip (shiftCtx (e - d + c) Γ ++ (shiftCtx (e - d) Δ ++ Θ))
        (Term.mkLetPair x y s (Term.mkLetBox d z t u)) D := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (shiftCtx (e - d) (shiftCtx c Γ ++ Δ) ++ Θ)
        (Term.mkLetBox d z (Term.mkLetPair x y s t) u) D := hSh ▸ ht
    have hEl := elimAction_elim_l M (e - d) (Q := [(z, e, C)]) (shiftCtx_add (e - d) c Γ).symm
      (show [(x, e - d + c, A), (y, e - d + c, B)] = shiftCtx (e - d) [(x, c, A), (y, c, B)] by
        simp)
      (elimPairHom M c x y h₁) (elimPairHom M (e - d + c) x y h₁)
      (elimShiftCompat_pair M (e - d) c x y h₁) (interp M h₂)
      ((M.actMulEq (sub_add_cancel e d)).hom.app (interpTy M C) ≫
        (ρ_ ((M.act e).obj (interpTy M C))).inv)
      (interp M h₃)
    rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
      interp_mkLetPair_eq_elimAction M (e - d + c) x y hxy h₁ h_tu
        (by simpa [List.append_assoc] using hv) h_lhs',
      interp_cast M (by simp [shiftCtx_cons]) rfl h_tu_raw h_tu,
      interp_mkLetBox_eq_elimAction M d e z h₂ h₃ hv_tu h_tu_raw, elimBoxHom_eq,
      interp_cast M hSh.symm rfl h_rhs' ht,
      interp_mkLetBox_eq_elimAction M d e z h_st h₃ (hSh ▸ hv) h_rhs', elimBoxHom_eq,
      interp_mkLetPair_eq_elimAction M c x y hxy h₁ h₂ hv_st h_st]
    simpa only [eqToHom_trans_assoc, Category.assoc, List.cons_append, List.nil_append] using hEl
  | @comm_pair_letBox_r Γ Δ Θ s t u A B C D c d e x y z hxy h₁ h₂ h₃ hxΔ hyΔ hzΓ hv =>
    have hv3 := h₃.ctxValid
    have hx_rest := (ctxValid_cons_iff.mp hv3).1
    have hy_rest := (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hv3).2).1
    have hz_rest := (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hv3).2).2).1
    have hxΘ : x ∉ ctxVars Θ := fun hmem ↦ hx_rest (by simp [ctxVars_cons, hmem])
    have hyΘ : y ∉ ctxVars Θ := fun hmem ↦ hy_rest (by simp [ctxVars_cons, hmem])
    have hp_PT : ((x, c, A) :: (y, c, B) :: (shiftCtx (e - d) Δ ++ Θ)).Perm
        (shiftCtx (e - d) Δ ++ (x, c, A) :: (y, c, B) :: Θ) :=
      ((List.perm_middle (a := (y, c, B))).symm.cons _).trans
        (List.perm_middle (a := (x, c, A))).symm
    have hp_QP : ((z, e, C) :: (x, c, A) :: (y, c, B) :: Θ).Perm
        ((x, c, A) :: (y, c, B) :: (z, e, C) :: Θ) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := [(z, e, C)]) (l₂ := [(x, c, A), (y, c, B)])).append_right Θ
    have hp_QS : ((z, e, C) :: (shiftCtx c Γ ++ Θ)).Perm (shiftCtx c Γ ++ (z, e, C) :: Θ) :=
      List.perm_middle.symm
    have hp_ST : (shiftCtx c Γ ++ shiftCtx (e - d) Δ ++ Θ).Perm
        (shiftCtx (e - d) Δ ++ (shiftCtx c Γ ++ Θ)) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := shiftCtx c Γ) (l₂ := shiftCtx (e - d) Δ)).append_right Θ
    have hv_tu_mid : CtxValid ((x, c, A) :: (y, c, B) :: (shiftCtx (e - d) Δ ++ Θ)) := by
      rw [ctxValid_cons_iff, ctxValid_cons_iff]
      refine ⟨by simp [ctxVars_cons, ctxVars_append, ctxVars_shiftCtx, hxy, hxΔ, hxΘ],
        by simp [ctxVars_append, ctxVars_shiftCtx, hyΔ, hyΘ], ctxValid_drop_left3 hv⟩
    have hv_tu : CtxValid (shiftCtx (e - d) Δ ++ (x, c, A) :: (y, c, B) :: Θ) :=
      ctxValid_of_perm hp_PT hv_tu_mid
    have h_u_swap : HasType chip ((z, e, C) :: (x, c, A) :: (y, c, B) :: Θ) u D :=
      h₃.perm hp_QP.symm
    have h_tu_raw : HasType chip (shiftCtx (e - d) Δ ++ (x, c, A) :: (y, c, B) :: Θ)
        (Term.mkLetBox d z t u) D := HasType.mkLetBox d e h₂ h_u_swap hv_tu
    have h_tu : HasType chip ((x, c, A) :: (y, c, B) :: (shiftCtx (e - d) Δ ++ Θ))
        (Term.mkLetBox d z t u) D := h_tu_raw.perm hp_PT.symm
    have hv_su_mid : CtxValid ((z, e, C) :: (shiftCtx c Γ ++ Θ)) := by
      rw [ctxValid_cons_iff]
      exact ⟨by simp [ctxVars_append, ctxVars_shiftCtx, hzΓ, hz_rest], ctxValid_drop_mid3 hv⟩
    have hv_su : CtxValid (shiftCtx c Γ ++ (z, e, C) :: Θ) := ctxValid_of_perm hp_QS hv_su_mid
    have h_su_raw : HasType chip (shiftCtx c Γ ++ (z, e, C) :: Θ) (Term.mkLetPair x y s u) D :=
      HasType.mkLetPair c hxy h₁ h₃ hv_su
    have h_su : HasType chip ((z, e, C) :: (shiftCtx c Γ ++ Θ)) (Term.mkLetPair x y s u) D :=
      h_su_raw.perm hp_QS.symm
    have h_lhs' : HasType chip (shiftCtx c Γ ++ (shiftCtx (e - d) Δ ++ Θ))
        (Term.mkLetPair x y s (Term.mkLetBox d z t u)) D := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (shiftCtx (e - d) Δ ++ (shiftCtx c Γ ++ Θ))
        (Term.mkLetBox d z t (Term.mkLetPair x y s u)) D := HasType.perm hp_ST ht
    have hEl := elimAction_elim_r M (S := shiftCtx c Γ) (P := [(x, c, A), (y, c, B)])
      (T := shiftCtx (e - d) Δ) (Q := [(z, e, C)]) (Θ := Θ)
      (elimPairHom M c x y h₁) (elimBoxHom M d e z h₂) (interp M h₃)
      (ctxValid_nodup hv) (ctxValid_nodup hv_tu_mid) (ctxValid_nodup hv_su_mid)
      (ctxValid_nodup h_u_swap.ctxValid) hp_ST hp_PT hp_QS hp_QP
    rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
      interp_mkLetPair_eq_elimAction M c x y hxy h₁ h_tu
        (by simpa [List.append_assoc] using hv) h_lhs',
      interp_perm M hp_PT h_tu h_tu_raw,
      interp_mkLetBox_eq_elimAction M d e z h₂ h_u_swap hv_tu h_tu_raw,
      interp_perm M hp_QP h_u_swap h₃,
      interp_perm M hp_ST ht h_rhs',
      interp_mkLetBox_eq_elimAction M d e z h₂ h_su (ctxValid_of_perm hp_ST hv) h_rhs',
      interp_perm M hp_QS h_su h_su_raw,
      interp_mkLetPair_eq_elimAction M c x y hxy h₁ h₃ hv_su h_su_raw]
    simpa only [eqToHom_refl, Category.id_comp] using hEl
  -- Commuting conversions, Group 3: `let box d z` outer
  | @comm_box_letUnit_l Γ Δ Θ s t u A B d c f z h₁ h₂ h₃ hzΘ hv =>
    have hzΔ : z ∉ ctxVars Δ := (ctxValid_cons_iff.mp h₂.ctxValid).1
    have hv_tu : CtxValid (shiftCtx f ((z, c, A) :: Δ) ++ Θ) := by
      simp only [shiftCtx_cons, List.cons_append, ctxValid_cons_iff]
      exact ⟨by simp [ctxVars_append, ctxVars_shiftCtx, hzΔ, hzΘ], ctxValid_drop_left3 hv⟩
    have h_tu_raw : HasType chip (shiftCtx f ((z, c, A) :: Δ) ++ Θ) (.letUnit t u) B :=
      HasType.letUnit f h₂ h₃ hv_tu
    have h_tu : HasType chip ((z, f + c, A) :: (shiftCtx f Δ ++ Θ)) (.letUnit t u) B := by
      simpa [shiftCtx_cons] using h_tu_raw
    have hv_st : CtxValid (shiftCtx (c - d) Γ ++ Δ) := by
      have h1 : CtxValid (shiftCtx (f + c - d) Γ ++ shiftCtx f Δ) := ctxValid_append_left hv
      have heq : shiftCtx f (shiftCtx (c - d) Γ ++ Δ) =
          shiftCtx (f + c - d) Γ ++ shiftCtx f Δ := by
        rw [shiftCtx_append, shiftCtx_add, add_sub_assoc]
      exact (ctxValid_shiftCtx_iff f _).mp (heq ▸ h1)
    have h_st : HasType chip (shiftCtx (c - d) Γ ++ Δ) (Term.mkLetBox d z s t) .unit :=
      HasType.mkLetBox d c h₁ h₂ hv_st
    have hSh : shiftCtx (f + c - d) Γ ++ shiftCtx f Δ ++ Θ =
        shiftCtx f (shiftCtx (c - d) Γ ++ Δ) ++ Θ := by
      rw [shiftCtx_append, shiftCtx_add, add_sub_assoc]
    have h_lhs' : HasType chip (shiftCtx (f + c - d) Γ ++ (shiftCtx f Δ ++ Θ))
        (Term.mkLetBox d z s (.letUnit t u)) B := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (shiftCtx f (shiftCtx (c - d) Γ ++ Δ) ++ Θ)
        (.letUnit (Term.mkLetBox d z s t) u) B := hSh ▸ ht
    have hEl := elimAction_elim_l M f (Q := [])
      (by rw [shiftCtx_add, add_sub_assoc] :
        shiftCtx (f + c - d) Γ = shiftCtx f (shiftCtx (c - d) Γ))
      (show [(z, f + c, A)] = shiftCtx f [(z, c, A)] by simp)
      (elimBoxHom M d c z h₁) (elimBoxHom M d (f + c) z h₁)
      (elimShiftCompat_box M f d c z h₁) (interp M h₂)
      (Functor.OplaxMonoidal.η (M.act f)) (interp M h₃)
    rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
      interp_mkLetBox_eq_elimAction M d (f + c) z h₁ h_tu
        (by simpa [List.append_assoc] using hv) h_lhs',
      interp_cast M (by simp [shiftCtx_cons]) rfl h_tu_raw h_tu,
      interp_letUnit_eq_elimAction M f h₂ h₃ hv_tu h_tu_raw, elimUnitHom_eq,
      interp_cast M hSh.symm rfl h_rhs' ht,
      interp_letUnit_eq_elimAction M f h_st h₃ (hSh ▸ hv) h_rhs', elimUnitHom_eq,
      interp_mkLetBox_eq_elimAction M d c z h₁ h₂ hv_st h_st]
    simpa only [eqToHom_trans_assoc, Category.assoc, List.cons_append, List.nil_append] using hEl
  | @comm_box_letUnit_r Γ Δ Θ s t u A B d c f z h₁ h₂ h₃ hzΔ hv =>
    have hzΘ : z ∉ ctxVars Θ := (ctxValid_cons_iff.mp h₃.ctxValid).1
    have hp_PT : ((z, c, A) :: (shiftCtx f Δ ++ Θ)).Perm (shiftCtx f Δ ++ (z, c, A) :: Θ) :=
      List.perm_middle.symm
    have hv_tu_mid : CtxValid ((z, c, A) :: (shiftCtx f Δ ++ Θ)) := by
      rw [ctxValid_cons_iff]
      exact ⟨by simp [ctxVars_append, ctxVars_shiftCtx, hzΔ, hzΘ], ctxValid_drop_left3 hv⟩
    have hv_tu : CtxValid (shiftCtx f Δ ++ (z, c, A) :: Θ) := ctxValid_of_perm hp_PT hv_tu_mid
    have h_tu_raw : HasType chip (shiftCtx f Δ ++ (z, c, A) :: Θ) (.letUnit t u) B :=
      HasType.letUnit f h₂ h₃ hv_tu
    have h_tu : HasType chip ((z, c, A) :: (shiftCtx f Δ ++ Θ)) (.letUnit t u) B :=
      h_tu_raw.perm hp_PT.symm
    have hv_su : CtxValid (shiftCtx (c - d) Γ ++ Θ) := ctxValid_drop_mid3 hv
    have h_su : HasType chip (shiftCtx (c - d) Γ ++ Θ) (Term.mkLetBox d z s u) B :=
      HasType.mkLetBox d c h₁ h₃ hv_su
    have hp_ST : (shiftCtx (c - d) Γ ++ shiftCtx f Δ ++ Θ).Perm
        (shiftCtx f Δ ++ (shiftCtx (c - d) Γ ++ Θ)) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := shiftCtx (c - d) Γ) (l₂ := shiftCtx f Δ)).append_right Θ
    have h_lhs' : HasType chip (shiftCtx (c - d) Γ ++ (shiftCtx f Δ ++ Θ))
        (Term.mkLetBox d z s (.letUnit t u)) B := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (shiftCtx f Δ ++ (shiftCtx (c - d) Γ ++ Θ))
        (.letUnit t (Term.mkLetBox d z s u)) B := HasType.perm hp_ST ht
    have hEl := elimAction_elim_r M (S := shiftCtx (c - d) Γ) (P := [(z, c, A)])
      (T := shiftCtx f Δ) (Q := []) (Θ := Θ)
      (elimBoxHom M d c z h₁) (elimUnitHom M f h₂) (interp M h₃)
      (ctxValid_nodup hv) (ctxValid_nodup hv_tu_mid) (ctxValid_nodup hv_su)
      (ctxValid_nodup h₃.ctxValid) hp_ST hp_PT (List.Perm.refl _) (List.Perm.refl _)
    rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
      interp_mkLetBox_eq_elimAction M d c z h₁ h_tu
        (by simpa [List.append_assoc] using hv) h_lhs',
      interp_perm M hp_PT h_tu h_tu_raw,
      interp_letUnit_eq_elimAction M f h₂ h₃ hv_tu h_tu_raw,
      interp_perm M hp_ST ht h_rhs',
      interp_letUnit_eq_elimAction M f h₂ h_su (ctxValid_of_perm hp_ST hv) h_rhs',
      interp_mkLetBox_eq_elimAction M d c z h₁ h₃ hv_su h_su]
    simpa only [ctxPermIso_refl, Iso.refl_hom, eqToHom_refl, Category.id_comp,
      List.nil_append] using hEl
  | @comm_box_gate g i₀ Γ Δs s ts A d c z h₁ h_i₀ h_rest hz_rest hv =>
    let dg : ℤ := -(chip.duration g : ℤ)
    have hS : shiftCtx (dg + c - d) Γ = shiftCtx dg (shiftCtx (c - d) Γ) := by
      rw [shiftCtx_add, add_sub_assoc]
    have hP : [(z, dg + c, A)] = shiftCtx dg [(z, c, A)] := by simp
    have hp_P : ([(z, dg + c, A)] ++ concatCtx fun i ↦ shiftCtx dg (Δs i)).Perm
        (concatCtx fun i ↦ shiftCtx dg (Function.update Δs i₀ ((z, c, A) :: Δs i₀) i)) :=
      (concatCtx_update_perm (fun i ↦ shiftCtx dg (Δs i)) i₀ [(z, dg + c, A)]).trans (by
        have hEq : Function.update (fun i ↦ shiftCtx dg (Δs i)) i₀
            ([(z, dg + c, A)] ++ shiftCtx dg (Δs i₀)) =
            fun i ↦ shiftCtx dg (Function.update Δs i₀ ((z, c, A) :: Δs i₀) i) := by
          funext i; by_cases hi : i = i₀
          · subst hi; simp [shiftCtx_cons]
          · simp [Function.update_of_ne hi]
        rw [hEq])
    have hz_i₀ : z ∉ ctxVars (Δs i₀) := (ctxValid_cons_iff.mp h_i₀.ctxValid).1
    have hz_all : z ∉ ctxVars (concatCtx fun i ↦ shiftCtx dg (Δs i)) := by
      intro hmem
      rw [ctxVars_concatCtx, List.mem_flatten] at hmem
      rcases hmem with ⟨l, hl, hmem'⟩
      rcases List.mem_ofFn.mp hl with ⟨i, rfl⟩
      rw [ctxVars_shiftCtx] at hmem'
      by_cases hi : i = i₀
      · subst hi; exact hz_i₀ hmem'
      · exact hz_rest i hi hmem'
    have hv_gP : CtxValid ([(z, dg + c, A)] ++ concatCtx fun i ↦ shiftCtx dg (Δs i)) := by
      simp only [List.cons_append, List.nil_append, ctxValid_cons_iff]
      exact ⟨hz_all, ctxValid_append_right hv⟩
    have hts_P : ∀ i, HasType chip (Function.update Δs i₀ ((z, c, A) :: Δs i₀) i)
        (ts i) (.qubit (chip.qubits g i)) := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simpa using h_i₀
      · simp only [Function.update_of_ne hi]; exact h_rest i hi
    have h_gP : HasType chip ((z, dg + c, A) :: concatCtx fun i ↦ shiftCtx dg (Δs i))
        (.gate g ts) (gateOutTy g) :=
      (HasType.gate g _ ts hts_P (ctxValid_of_perm hp_P hv_gP)).perm hp_P.symm
    have hp_S : (shiftCtx (dg + c - d) Γ ++ concatCtx fun i ↦ shiftCtx dg (Δs i)).Perm
        (concatCtx fun i ↦ shiftCtx dg
          (Function.update Δs i₀ (shiftCtx (c - d) Γ ++ Δs i₀) i)) :=
      (concatCtx_update_perm (fun i ↦ shiftCtx dg (Δs i)) i₀ (shiftCtx (dg + c - d) Γ)).trans (by
        have hEq : Function.update (fun i ↦ shiftCtx dg (Δs i)) i₀
            (shiftCtx (dg + c - d) Γ ++ shiftCtx dg (Δs i₀)) =
            fun i ↦ shiftCtx dg (Function.update Δs i₀ (shiftCtx (c - d) Γ ++ Δs i₀) i) := by
          funext i; by_cases hi : i = i₀
          · subst hi; simp [hS, shiftCtx_append]
          · simp [Function.update_of_ne hi]
        rw [hEq])
    have hv_i₀ : CtxValid (shiftCtx (c - d) Γ ++ Δs i₀) := by
      have h1 := ctxValid_of_concat_elem' (ctxValid_of_perm hp_S hv) i₀
      rw [ctxValid_shiftCtx_iff] at h1; simpa using h1
    have he_i₀ : HasType chip (shiftCtx (c - d) Γ ++ Δs i₀)
        (Term.mkLetBox d z s (ts i₀)) (.qubit (chip.qubits g i₀)) :=
      HasType.mkLetBox d c h₁ h_i₀ hv_i₀
    exact sound_comm_gate M g i₀ Δs ts (Term.mkLetBox d z s (ts i₀))
      hS hP (elimBoxHom M d c z h₁) (elimBoxHom M d (dg + c) z h₁)
      (elimShiftCompat_box M dg d c z h₁) h_i₀ h_rest he_i₀
      (interp_mkLetBox_eq_elimAction M d c z h₁ h_i₀ hv_i₀ he_i₀)
      h_gP hs ht (interp_mkLetBox_eq_elimAction M d (dg + c) z h₁ h_gP hv hs)
  | @comm_box_pair_l Γ Δ Θ s t u A B C d c z h₁ h₂ h₃ hzΘ hv =>
    have hzΔ : z ∉ ctxVars Δ := (ctxValid_cons_iff.mp h₂.ctxValid).1
    have hv_tu : CtxValid (((z, c, A) :: Δ) ++ Θ) := by
      simp only [List.cons_append, ctxValid_cons_iff]
      exact ⟨by simp [ctxVars_append, hzΔ, hzΘ], ctxValid_drop_left3 hv⟩
    have h_tu : HasType chip ((z, c, A) :: (Δ ++ Θ)) (.pair t u) (.tensor B C) := by
      simpa [List.cons_append] using HasType.pair h₂ h₃ hv_tu
    have hv_st : CtxValid (shiftCtx (c - d) Γ ++ Δ) := ctxValid_append_left hv
    have h_st : HasType chip (shiftCtx (c - d) Γ ++ Δ) (Term.mkLetBox d z s t) B :=
      HasType.mkLetBox d c h₁ h₂ hv_st
    have h_lhs' : HasType chip (shiftCtx (c - d) Γ ++ (Δ ++ Θ))
        (Term.mkLetBox d z s (.pair t u)) (.tensor B C) := by simpa [List.append_assoc] using hs
    exact sound_comm_pair_l M (S := shiftCtx (c - d) Γ) (P := [(z, c, A)])
      (elimBoxHom M d c z h₁) h₂ h₃ h_tu hs ht
      (by rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
        interp_mkLetBox_eq_elimAction M d c z h₁ h_tu
          (by simpa [List.append_assoc] using hv) h_lhs'])
      (by rw [interp_pair M h_st h₃ hv ht,
        interp_mkLetBox_eq_elimAction M d c z h₁ h₂ hv_st h_st])
  | @comm_box_pair_r Γ Δ Θ s t u A B C d c z h₁ h₂ h₃ hzΔ hv =>
    have hzΘ : z ∉ ctxVars Θ := (ctxValid_cons_iff.mp h₃.ctxValid).1
    have hpP : ((z, c, A) :: (Δ ++ Θ)).Perm (Δ ++ (z, c, A) :: Θ) := List.perm_middle.symm
    have hv_tu_mid : CtxValid ((z, c, A) :: (Δ ++ Θ)) := by
      rw [ctxValid_cons_iff]
      exact ⟨by simp [ctxVars_append, hzΔ, hzΘ], ctxValid_drop_left3 hv⟩
    have h_tu : HasType chip ((z, c, A) :: (Δ ++ Θ)) (.pair t u) (.tensor B C) :=
      (HasType.pair h₂ h₃ (ctxValid_of_perm hpP hv_tu_mid)).perm hpP.symm
    have hv_su : CtxValid (shiftCtx (c - d) Γ ++ Θ) := ctxValid_drop_mid3 hv
    have h_su : HasType chip (shiftCtx (c - d) Γ ++ Θ) (Term.mkLetBox d z s u) C :=
      HasType.mkLetBox d c h₁ h₃ hv_su
    have hpS : (shiftCtx (c - d) Γ ++ Δ ++ Θ).Perm (Δ ++ (shiftCtx (c - d) Γ ++ Θ)) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := shiftCtx (c - d) Γ) (l₂ := Δ)).append_right Θ
    have h_lhs' : HasType chip (shiftCtx (c - d) Γ ++ (Δ ++ Θ))
        (Term.mkLetBox d z s (.pair t u)) (.tensor B C) := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (Δ ++ (shiftCtx (c - d) Γ ++ Θ))
        (.pair t (Term.mkLetBox d z s u)) (.tensor B C) := HasType.perm hpS ht
    exact sound_comm_pair_r M (S := shiftCtx (c - d) Γ) (P := [(z, c, A)])
      (elimBoxHom M d c z h₁) h₂ h₃ h_tu hs ht hpS hpP
      (by rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
        interp_mkLetBox_eq_elimAction M d c z h₁ h_tu
          (by simpa [List.append_assoc] using hv) h_lhs'])
      (by rw [interp_perm M hpS ht h_rhs', interp_pair M h₂ h_su (ctxValid_of_perm hpS hv) h_rhs',
        interp_mkLetBox_eq_elimAction M d c z h₁ h₃ hv_su h_su])
  | @comm_box_letPair_l Γ Δ Θ s t u A B C D d c f z x y hxy h₁ h₂ h₃ hzΘ _ _ hv =>
    have hzΔ : z ∉ ctxVars Δ := (ctxValid_cons_iff.mp h₂.ctxValid).1
    have hv_tu : CtxValid (shiftCtx f ((z, c, A) :: Δ) ++ Θ) := by
      simp only [shiftCtx_cons, List.cons_append, ctxValid_cons_iff]
      exact ⟨by simp [ctxVars_append, ctxVars_shiftCtx, hzΔ, hzΘ], ctxValid_drop_left3 hv⟩
    have h_tu_raw : HasType chip (shiftCtx f ((z, c, A) :: Δ) ++ Θ)
        (Term.mkLetPair x y t u) D := HasType.mkLetPair f hxy h₂ h₃ hv_tu
    have h_tu : HasType chip ((z, f + c, A) :: (shiftCtx f Δ ++ Θ))
        (Term.mkLetPair x y t u) D := by simpa [shiftCtx_cons] using h_tu_raw
    have hv_st : CtxValid (shiftCtx (c - d) Γ ++ Δ) := by
      have h1 : CtxValid (shiftCtx (f + c - d) Γ ++ shiftCtx f Δ) := ctxValid_append_left hv
      have heq : shiftCtx f (shiftCtx (c - d) Γ ++ Δ) =
          shiftCtx (f + c - d) Γ ++ shiftCtx f Δ := by
        rw [shiftCtx_append, shiftCtx_add, add_sub_assoc]
      exact (ctxValid_shiftCtx_iff f _).mp (heq ▸ h1)
    have h_st : HasType chip (shiftCtx (c - d) Γ ++ Δ) (Term.mkLetBox d z s t) (.tensor B C) :=
      HasType.mkLetBox d c h₁ h₂ hv_st
    have hSh : shiftCtx (f + c - d) Γ ++ shiftCtx f Δ ++ Θ =
        shiftCtx f (shiftCtx (c - d) Γ ++ Δ) ++ Θ := by
      rw [shiftCtx_append, shiftCtx_add, add_sub_assoc]
    have h_lhs' : HasType chip (shiftCtx (f + c - d) Γ ++ (shiftCtx f Δ ++ Θ))
        (Term.mkLetBox d z s (Term.mkLetPair x y t u)) D := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (shiftCtx f (shiftCtx (c - d) Γ ++ Δ) ++ Θ)
        (Term.mkLetPair x y (Term.mkLetBox d z s t) u) D := hSh ▸ ht
    have hEl := elimAction_elim_l M f (Q := [(x, f, B), (y, f, C)])
      (by rw [shiftCtx_add, add_sub_assoc] :
        shiftCtx (f + c - d) Γ = shiftCtx f (shiftCtx (c - d) Γ))
      (show [(z, f + c, A)] = shiftCtx f [(z, c, A)] by simp)
      (elimBoxHom M d c z h₁) (elimBoxHom M d (f + c) z h₁)
      (elimShiftCompat_box M f d c z h₁) (interp M h₂)
      (Functor.OplaxMonoidal.δ (M.act f) (interpTy M B) (interpTy M C) ≫
        ((M.act f).obj (interpTy M B) ◁ (ρ_ ((M.act f).obj (interpTy M C))).inv))
      (interp M h₃)
    rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
      interp_mkLetBox_eq_elimAction M d (f + c) z h₁ h_tu
        (by simpa [List.append_assoc] using hv) h_lhs',
      interp_cast M (by simp [shiftCtx_cons]) rfl h_tu_raw h_tu,
      interp_mkLetPair_eq_elimAction M f x y hxy h₂ h₃ hv_tu h_tu_raw, elimPairHom_eq,
      interp_cast M hSh.symm rfl h_rhs' ht,
      interp_mkLetPair_eq_elimAction M f x y hxy h_st h₃ (hSh ▸ hv) h_rhs', elimPairHom_eq,
      interp_mkLetBox_eq_elimAction M d c z h₁ h₂ hv_st h_st]
    simpa only [eqToHom_trans_assoc, Category.assoc, List.cons_append, List.nil_append] using hEl
  | @comm_box_letPair_r Γ Δ Θ s t u A B C D d c f z x y hxy h₁ h₂ h₃ hzΔ hxΓ hyΓ hv =>
    have hv3 := h₃.ctxValid
    have hz_rest := (ctxValid_cons_iff.mp hv3).1
    have hx_rest := (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hv3).2).1
    have hy_rest := (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hv3).2).2).1
    have hzΘ : z ∉ ctxVars Θ := fun hmem ↦ hz_rest (by simp [ctxVars_cons, hmem])
    have hxΘ : x ∉ ctxVars Θ := fun hmem ↦ hx_rest (by simp [ctxVars_cons, hmem])
    have hp_PT : ((z, c, A) :: (shiftCtx f Δ ++ Θ)).Perm (shiftCtx f Δ ++ (z, c, A) :: Θ) :=
      List.perm_middle.symm
    have hp_QP : ((x, f, B) :: (y, f, C) :: (z, c, A) :: Θ).Perm
        ((z, c, A) :: (x, f, B) :: (y, f, C) :: Θ) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := [(x, f, B), (y, f, C)]) (l₂ := [(z, c, A)])).append_right Θ
    have hp_QS : ((x, f, B) :: (y, f, C) :: (shiftCtx (c - d) Γ ++ Θ)).Perm
        (shiftCtx (c - d) Γ ++ (x, f, B) :: (y, f, C) :: Θ) :=
      ((List.perm_middle (a := (y, f, C))).symm.cons _).trans
        (List.perm_middle (a := (x, f, B))).symm
    have hp_ST : (shiftCtx (c - d) Γ ++ shiftCtx f Δ ++ Θ).Perm
        (shiftCtx f Δ ++ (shiftCtx (c - d) Γ ++ Θ)) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := shiftCtx (c - d) Γ) (l₂ := shiftCtx f Δ)).append_right Θ
    have hv_tu_mid : CtxValid ((z, c, A) :: (shiftCtx f Δ ++ Θ)) := by
      rw [ctxValid_cons_iff]
      exact ⟨by simp [ctxVars_append, ctxVars_shiftCtx, hzΔ, hzΘ], ctxValid_drop_left3 hv⟩
    have hv_tu : CtxValid (shiftCtx f Δ ++ (z, c, A) :: Θ) := ctxValid_of_perm hp_PT hv_tu_mid
    have h_u_swap : HasType chip ((x, f, B) :: (y, f, C) :: (z, c, A) :: Θ) u D :=
      h₃.perm hp_QP.symm
    have h_tu_raw : HasType chip (shiftCtx f Δ ++ (z, c, A) :: Θ) (Term.mkLetPair x y t u) D :=
      HasType.mkLetPair f hxy h₂ h_u_swap hv_tu
    have h_tu : HasType chip ((z, c, A) :: (shiftCtx f Δ ++ Θ)) (Term.mkLetPair x y t u) D :=
      h_tu_raw.perm hp_PT.symm
    have hv_su_mid : CtxValid ((x, f, B) :: (y, f, C) :: (shiftCtx (c - d) Γ ++ Θ)) := by
      rw [ctxValid_cons_iff, ctxValid_cons_iff]
      exact ⟨by simp [ctxVars_cons, ctxVars_append, ctxVars_shiftCtx, hxy, hxΓ, hxΘ],
        by simp [ctxVars_append, ctxVars_shiftCtx, hyΓ, hy_rest], ctxValid_drop_mid3 hv⟩
    have hv_su : CtxValid (shiftCtx (c - d) Γ ++ (x, f, B) :: (y, f, C) :: Θ) :=
      ctxValid_of_perm hp_QS hv_su_mid
    have h_su_raw : HasType chip (shiftCtx (c - d) Γ ++ (x, f, B) :: (y, f, C) :: Θ)
        (Term.mkLetBox d z s u) D := HasType.mkLetBox d c h₁ h₃ hv_su
    have h_su : HasType chip ((x, f, B) :: (y, f, C) :: (shiftCtx (c - d) Γ ++ Θ))
        (Term.mkLetBox d z s u) D := h_su_raw.perm hp_QS.symm
    have h_lhs' : HasType chip (shiftCtx (c - d) Γ ++ (shiftCtx f Δ ++ Θ))
        (Term.mkLetBox d z s (Term.mkLetPair x y t u)) D := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (shiftCtx f Δ ++ (shiftCtx (c - d) Γ ++ Θ))
        (Term.mkLetPair x y t (Term.mkLetBox d z s u)) D := HasType.perm hp_ST ht
    have hEl := elimAction_elim_r M (S := shiftCtx (c - d) Γ) (P := [(z, c, A)])
      (T := shiftCtx f Δ) (Q := [(x, f, B), (y, f, C)]) (Θ := Θ)
      (elimBoxHom M d c z h₁) (elimPairHom M f x y h₂) (interp M h₃)
      (ctxValid_nodup hv) (ctxValid_nodup hv_tu_mid) (ctxValid_nodup hv_su_mid)
      (ctxValid_nodup h_u_swap.ctxValid) hp_ST hp_PT hp_QS hp_QP
    rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
      interp_mkLetBox_eq_elimAction M d c z h₁ h_tu
        (by simpa [List.append_assoc] using hv) h_lhs',
      interp_perm M hp_PT h_tu h_tu_raw,
      interp_mkLetPair_eq_elimAction M f x y hxy h₂ h_u_swap hv_tu h_tu_raw,
      interp_perm M hp_QP h_u_swap h₃,
      interp_perm M hp_ST ht h_rhs',
      interp_mkLetPair_eq_elimAction M f x y hxy h₂ h_su (ctxValid_of_perm hp_ST hv) h_rhs',
      interp_perm M hp_QS h_su h_su_raw,
      interp_mkLetBox_eq_elimAction M d c z h₁ h₃ hv_su h_su_raw]
    simpa only [eqToHom_refl, Category.id_comp] using hEl
  | @comm_box_box Γ Δ s t A B d e c z h₁ h₂ hv =>
    have h_bt_raw : HasType chip (shiftCtx e ((z, c, A) :: Δ)) (.box e t) (.box e B) :=
      HasType.box e h₂
    have h_bt : HasType chip ((z, e + c, A) :: shiftCtx e Δ) (.box e t) (.box e B) := by
      simpa [shiftCtx_cons] using h_bt_raw
    have hv_st : CtxValid (shiftCtx (c - d) Γ ++ Δ) := by
      have heq : shiftCtx e (shiftCtx (c - d) Γ ++ Δ) =
          shiftCtx (e + c - d) Γ ++ shiftCtx e Δ := by
        rw [shiftCtx_append, shiftCtx_add, add_sub_assoc]
      exact (ctxValid_shiftCtx_iff e _).mp (heq ▸ hv)
    have h_st : HasType chip (shiftCtx (c - d) Γ ++ Δ) (Term.mkLetBox d z s t) B :=
      HasType.mkLetBox d c h₁ h₂ hv_st
    have h_rhs' : HasType chip (shiftCtx e (shiftCtx (c - d) Γ ++ Δ))
        (.box e (Term.mkLetBox d z s t)) (.box e B) := HasType.box e h_st
    have hEq : shiftCtx (e + c - d) Γ ++ shiftCtx e Δ =
        shiftCtx e (shiftCtx (c - d) Γ ++ Δ) := by
      rw [shiftCtx_append, shiftCtx_add, add_sub_assoc]
    exact sound_comm_box M e
      (by rw [shiftCtx_add, add_sub_assoc] :
        shiftCtx (e + c - d) Γ = shiftCtx e (shiftCtx (c - d) Γ))
      (show [(z, e + c, A)] = shiftCtx e [(z, c, A)] by simp)
      (elimBoxHom M d c z h₁) (elimBoxHom M d (e + c) z h₁)
      (elimShiftCompat_box M e d c z h₁) h₂ h_bt hs ht
      (interp_mkLetBox_eq_elimAction M d (e + c) z h₁ h_bt hv hs)
      (by rw [interp_cast M hEq.symm rfl h_rhs' ht, interp_box M e h_st h_rhs',
        interp_mkLetBox_eq_elimAction M d c z h₁ h₂ hv_st h_st])
  | @comm_box_letBox_l Γ Δ Θ s t u A B C d e c f z x h₁ h₂ h₃ hzΘ _ hv =>
    have hzΔ : z ∉ ctxVars Δ := (ctxValid_cons_iff.mp h₂.ctxValid).1
    have hv_tu : CtxValid (shiftCtx (f - e) ((z, c, A) :: Δ) ++ Θ) := by
      simp only [shiftCtx_cons, List.cons_append, ctxValid_cons_iff]
      exact ⟨by simp [ctxVars_append, ctxVars_shiftCtx, hzΔ, hzΘ], ctxValid_drop_left3 hv⟩
    have h_tu_raw : HasType chip (shiftCtx (f - e) ((z, c, A) :: Δ) ++ Θ)
        (Term.mkLetBox e x t u) C := HasType.mkLetBox e f h₂ h₃ hv_tu
    have h_tu : HasType chip ((z, f - e + c, A) :: (shiftCtx (f - e) Δ ++ Θ))
        (Term.mkLetBox e x t u) C := by simpa [shiftCtx_cons] using h_tu_raw
    have hv_st : CtxValid (shiftCtx (c - d) Γ ++ Δ) := by
      have h1 : CtxValid (shiftCtx (f - e + c - d) Γ ++ shiftCtx (f - e) Δ) :=
        ctxValid_append_left hv
      have heq : shiftCtx (f - e) (shiftCtx (c - d) Γ ++ Δ) =
          shiftCtx (f - e + c - d) Γ ++ shiftCtx (f - e) Δ := by
        rw [shiftCtx_append, shiftCtx_add, add_sub_assoc]
      exact (ctxValid_shiftCtx_iff (f - e) _).mp (heq ▸ h1)
    have h_st : HasType chip (shiftCtx (c - d) Γ ++ Δ) (Term.mkLetBox d z s t) (.box e B) :=
      HasType.mkLetBox d c h₁ h₂ hv_st
    have hSh : shiftCtx (f - e + c - d) Γ ++ shiftCtx (f - e) Δ ++ Θ =
        shiftCtx (f - e) (shiftCtx (c - d) Γ ++ Δ) ++ Θ := by
      rw [shiftCtx_append, shiftCtx_add, add_sub_assoc]
    have h_lhs' : HasType chip (shiftCtx (f - e + c - d) Γ ++ (shiftCtx (f - e) Δ ++ Θ))
        (Term.mkLetBox d z s (Term.mkLetBox e x t u)) C := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (shiftCtx (f - e) (shiftCtx (c - d) Γ ++ Δ) ++ Θ)
        (Term.mkLetBox e x (Term.mkLetBox d z s t) u) C := hSh ▸ ht
    have hEl := elimAction_elim_l M (f - e) (Q := [(x, f, B)])
      (by rw [shiftCtx_add, add_sub_assoc] :
        shiftCtx (f - e + c - d) Γ = shiftCtx (f - e) (shiftCtx (c - d) Γ))
      (show [(z, f - e + c, A)] = shiftCtx (f - e) [(z, c, A)] by simp)
      (elimBoxHom M d c z h₁) (elimBoxHom M d (f - e + c) z h₁)
      (elimShiftCompat_box M (f - e) d c z h₁) (interp M h₂)
      ((M.actMulEq (sub_add_cancel f e)).hom.app (interpTy M B) ≫
        (ρ_ ((M.act f).obj (interpTy M B))).inv)
      (interp M h₃)
    have hL_tu : elimBoxHom M e f x h₂ =
        (ctxShiftIso M (f - e) ((z, c, A) :: Δ)).hom ≫ (M.act (f - e)).map (interp M h₂) ≫
          (M.actMulEq (sub_add_cancel f e)).hom.app (interpTy M B) ≫
          (ρ_ ((M.act f).obj (interpTy M B))).inv := rfl
    have hR_st : elimBoxHom M e f x h_st =
        (ctxShiftIso M (f - e) (shiftCtx (c - d) Γ ++ Δ)).hom ≫
          (M.act (f - e)).map (elimAction M (elimBoxHom M d c z h₁) (interp M h₂)) ≫
          (M.actMulEq (sub_add_cancel f e)).hom.app (interpTy M B) ≫
          (ρ_ ((M.act f).obj (interpTy M B))).inv := by
      rw [elimBoxHom_eq, interp_mkLetBox_eq_elimAction M d c z h₁ h₂ hv_st h_st]
    rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
      interp_mkLetBox_eq_elimAction M d (f - e + c) z h₁ h_tu
        (by simpa [List.append_assoc] using hv) h_lhs',
      interp_cast M (by simp [shiftCtx_cons]) rfl h_tu_raw h_tu,
      interp_mkLetBox_eq_elimAction M e f x h₂ h₃ hv_tu h_tu_raw, hL_tu,
      interp_cast M hSh.symm rfl h_rhs' ht,
      interp_mkLetBox_eq_elimAction M e f x h_st h₃ (hSh ▸ hv) h_rhs', hR_st]
    simpa only [eqToHom_trans_assoc, Category.assoc, List.cons_append, List.nil_append] using hEl
  | @comm_box_letBox_r Γ Δ Θ s t u A B C d e c f z x h₁ h₂ h₃ hzΔ hxΓ hv =>
    have hv3 := h₃.ctxValid
    have hz_rest := (ctxValid_cons_iff.mp hv3).1
    have hx_rest := (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hv3).2).1
    have hzΘ : z ∉ ctxVars Θ := fun hmem ↦ hz_rest (by simp [ctxVars_cons, hmem])
    have hp_PT : ((z, c, A) :: (shiftCtx (f - e) Δ ++ Θ)).Perm
        (shiftCtx (f - e) Δ ++ (z, c, A) :: Θ) := List.perm_middle.symm
    have hp_QP : ((x, f, B) :: (z, c, A) :: Θ).Perm ((z, c, A) :: (x, f, B) :: Θ) :=
      List.Perm.swap (z, c, A) (x, f, B) Θ
    have hp_QS : ((x, f, B) :: (shiftCtx (c - d) Γ ++ Θ)).Perm
        (shiftCtx (c - d) Γ ++ (x, f, B) :: Θ) := List.perm_middle.symm
    have hp_ST : (shiftCtx (c - d) Γ ++ shiftCtx (f - e) Δ ++ Θ).Perm
        (shiftCtx (f - e) Δ ++ (shiftCtx (c - d) Γ ++ Θ)) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := shiftCtx (c - d) Γ) (l₂ := shiftCtx (f - e) Δ)).append_right
          Θ
    have hv_tu_mid : CtxValid ((z, c, A) :: (shiftCtx (f - e) Δ ++ Θ)) := by
      rw [ctxValid_cons_iff]
      exact ⟨by simp [ctxVars_append, ctxVars_shiftCtx, hzΔ, hzΘ], ctxValid_drop_left3 hv⟩
    have hv_tu : CtxValid (shiftCtx (f - e) Δ ++ (z, c, A) :: Θ) :=
      ctxValid_of_perm hp_PT hv_tu_mid
    have h_u_swap : HasType chip ((x, f, B) :: (z, c, A) :: Θ) u C := h₃.perm hp_QP.symm
    have h_tu_raw : HasType chip (shiftCtx (f - e) Δ ++ (z, c, A) :: Θ)
        (Term.mkLetBox e x t u) C := HasType.mkLetBox e f h₂ h_u_swap hv_tu
    have h_tu : HasType chip ((z, c, A) :: (shiftCtx (f - e) Δ ++ Θ))
        (Term.mkLetBox e x t u) C := h_tu_raw.perm hp_PT.symm
    have hv_su_mid : CtxValid ((x, f, B) :: (shiftCtx (c - d) Γ ++ Θ)) := by
      rw [ctxValid_cons_iff]
      exact ⟨by simp [ctxVars_append, ctxVars_shiftCtx, hxΓ, hx_rest], ctxValid_drop_mid3 hv⟩
    have hv_su : CtxValid (shiftCtx (c - d) Γ ++ (x, f, B) :: Θ) :=
      ctxValid_of_perm hp_QS hv_su_mid
    have h_su_raw : HasType chip (shiftCtx (c - d) Γ ++ (x, f, B) :: Θ)
        (Term.mkLetBox d z s u) C := HasType.mkLetBox d c h₁ h₃ hv_su
    have h_su : HasType chip ((x, f, B) :: (shiftCtx (c - d) Γ ++ Θ))
        (Term.mkLetBox d z s u) C := h_su_raw.perm hp_QS.symm
    have h_lhs' : HasType chip (shiftCtx (c - d) Γ ++ (shiftCtx (f - e) Δ ++ Θ))
        (Term.mkLetBox d z s (Term.mkLetBox e x t u)) C := by simpa [List.append_assoc] using hs
    have h_rhs' : HasType chip (shiftCtx (f - e) Δ ++ (shiftCtx (c - d) Γ ++ Θ))
        (Term.mkLetBox e x t (Term.mkLetBox d z s u)) C := HasType.perm hp_ST ht
    have hEl := elimAction_elim_r M (S := shiftCtx (c - d) Γ) (P := [(z, c, A)])
      (T := shiftCtx (f - e) Δ) (Q := [(x, f, B)]) (Θ := Θ)
      (elimBoxHom M d c z h₁) (elimBoxHom M e f x h₂) (interp M h₃)
      (ctxValid_nodup hv) (ctxValid_nodup hv_tu_mid) (ctxValid_nodup hv_su_mid)
      (ctxValid_nodup h_u_swap.ctxValid) hp_ST hp_PT hp_QS hp_QP
    rw [interp_cast M (List.append_assoc _ _ _).symm rfl h_lhs' hs,
      interp_mkLetBox_eq_elimAction M d c z h₁ h_tu
        (by simpa [List.append_assoc] using hv) h_lhs',
      interp_perm M hp_PT h_tu h_tu_raw,
      interp_mkLetBox_eq_elimAction M e f x h₂ h_u_swap hv_tu h_tu_raw,
      interp_perm M hp_QP h_u_swap h₃,
      interp_perm M hp_ST ht h_rhs',
      interp_mkLetBox_eq_elimAction M e f x h₂ h_su (ctxValid_of_perm hp_ST hv) h_rhs',
      interp_perm M hp_QS h_su h_su_raw,
      interp_mkLetBox_eq_elimAction M d c z h₁ h₃ hv_su h_su_raw]
    simpa only [eqToHom_refl, Category.id_comp] using hEl

end Papers.arxiv_2510_03130
