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

public import Papers.arxiv_2510_03130.SyntacticActionIso

/-!
# The Syntactic Model `Syntax` of PSTT (`main.tex:491-538`)

This module proves the `ℤ`-action coherence laws (`syntaxActMul_zero_left`,
`syntaxActMul_zero_right`, `syntaxActMul_assoc`), constructs the syntactic gate morphisms
`syntaxGateHom` by unpacking `n`-ary tensor tuples via `unpackTuple`, and assembles the syntactic
model `syntaxModel (chip : QuantumChip.{u}) : ChipModel.{u, u, u} chip` (`main.tex:491-538`).

## Main definitions

- `tupleLeafVar`, `unpackTuple`, `syntaxGateHom`: syntactic gate morphism interpretation.
- `syntaxModel`: the syntactic `ChipModel chip` (`main.tex:491-538`).

## Main results

- `syntaxActMul_zero_left`, `syntaxActMul_zero_right`, `syntaxActMul_assoc`: `ℤ`-action coherence
  laws for `syntaxActUnit` and `syntaxActMul`.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u

variable {chip : QuantumChip.{u}}

attribute [local instance] syntaxCat syntaxMon syntaxSym syntaxActMon syntaxActBraided

/-! ### `ℤ`-action coherence laws (`actMul_zero_left`, `actMul_zero_right`, `actMul_assoc`) -/

private lemma syntaxActMul_zero_left_aux (d k : ℤ) (hk : d = k) (A : Ty chip)
    (ht : HasType chip [(0, 0, .box 0 (.box d A))]
      (Term.mkLetBox 0 1 (.fvar 0) (Term.mkLetBox d 2 (.fvar 1) (.box k (.fvar 2)))) (.box k A)) :
    SyntaxHom.mk _ ht =
      SyntaxHom.comp (syntaxActUnitInv (.box d A))
        (eqToHom (congrArg (fun n ↦ Ty.box n A) hk)) := by
  subst hk
  rw [eqToHom_refl]
  change SyntaxHom.mk _ ht = SyntaxHom.comp (syntaxActUnitInv (.box d A)) (SyntaxHom.id _)
  rw [SyntaxHom.comp_id]
  apply SyntaxHom.sound
  exact defEq_mkLetBox_same_cong 0 (DefEq.refl (HasType.var 0 _))
    (DefEq.eta_box_mk d 2 (HasType.var 1 _)) (by simp [ctxValid_cons_iff])

lemma syntaxActMul_zero_left (d : ℤ) (A : Ty chip) :
    (syntaxActMul chip 0 d).hom.app A =
      (syntaxActUnit chip).inv.app ((syntaxAct chip d).obj A) ≫
        eqToHom (by simp [zero_add]) :=
  syntaxActMul_zero_left_aux d (0 + d) (zero_add d).symm A (hasType_syntaxActMulHomTerm 0 d A)

private lemma syntaxActMul_zero_right_aux (c k : ℤ) (hk : c = k) (A : Ty chip)
    (ht : HasType chip [(0, 0, .box c (.box 0 A))]
      (Term.mkLetBox c 1 (.fvar 0) (Term.mkLetBox 0 2 (.fvar 1) (.box k (.fvar 2)))) (.box k A)) :
    SyntaxHom.mk _ ht =
      SyntaxHom.comp (syntaxActMap c (syntaxActUnitInv A))
        (eqToHom (congrArg (fun n ↦ Ty.box n A) hk)) := by
  subst hk
  rw [eqToHom_refl]
  change SyntaxHom.mk _ ht = SyntaxHom.comp (syntaxActMap c (syntaxActUnitInv A)) (SyntaxHom.id _)
  rw [SyntaxHom.comp_id]
  apply SyntaxHom.sound
  have h1 : DefEq chip [(1, c, .box 0 A)]
      (Term.mkLetBox 0 2 (.fvar 1) (.box c (.fvar 2)))
      (.box c (Term.subst (syntaxActUnitInvTerm chip) 0 (.fvar 1))) (.box c A) := by
    have hsu : Term.subst (syntaxActUnitInvTerm chip) 0 (.fvar 1) =
        Term.mkLetBox 0 2 (.fvar 1) (.fvar 2) := by
      simp [syntaxActUnitInvTerm_eq, Term.mkLetBox_eq]
    rw [hsu]
    have h0 := DefEq.comm_box_box 0 c 0 2 (HasType.var 1 (.box 0 A)) (HasType.var 2 A)
      (by simp [ctxValid_cons_iff])
    simpa [add_zero, sub_zero] using h0
  exact defEq_mkLetBox_same_cong c (DefEq.refl (HasType.var 0 _)) h1 (by simp [ctxValid_cons_iff])

lemma syntaxActMul_zero_right (c : ℤ) (A : Ty chip) :
    (syntaxActMul chip c 0).hom.app A =
      (syntaxAct chip c).map ((syntaxActUnit chip).inv.app A) ≫
        eqToHom (by simp [add_zero]) :=
  syntaxActMul_zero_right_aux c (c + 0) (add_zero c).symm A (hasType_syntaxActMulHomTerm c 0 A)

private lemma syntaxActMul_assoc_aux (m n p k₁ k₂ : ℤ)
    (hk₁ : m + (n + p) = k₁) (hk₂ : (m + n) + p = k₂) (hkk : k₁ = k₂) (A : Ty chip)
    (ht₁ : HasType chip [(0, 0, .box m (.box (n + p) A))]
      (Term.mkLetBox m 1 (.fvar 0) (Term.mkLetBox (n + p) 2 (.fvar 1) (.box k₁ (.fvar 2))))
      (.box k₁ A))
    (ht₂ : HasType chip [(0, 0, .box (m + n) (.box p A))]
      (Term.mkLetBox (m + n) 1 (.fvar 0) (Term.mkLetBox p 2 (.fvar 1) (.box k₂ (.fvar 2))))
      (.box k₂ A)) :
    SyntaxHom.comp (syntaxActMap m (syntaxActMulHom n p A))
        (SyntaxHom.comp (SyntaxHom.mk _ ht₁) (eqToHom (congrArg (fun k ↦ Ty.box k A) hkk))) =
      SyntaxHom.comp (syntaxActMulHom m n (.box p A)) (SyntaxHom.mk _ ht₂) := by
  subst hkk
  rw [eqToHom_refl]
  change SyntaxHom.comp (syntaxActMap m (syntaxActMulHom n p A))
      (SyntaxHom.comp (SyntaxHom.mk _ ht₁) (SyntaxHom.id _)) =
    SyntaxHom.comp (syntaxActMulHom m n (.box p A)) (SyntaxHom.mk _ ht₂)
  rw [SyntaxHom.comp_id]
  apply SyntaxHom.sound
  let canon : Term chip :=
    Term.mkLetBox m 1 (.fvar 0)
      (Term.mkLetBox n 2 (.fvar 1)
        (Term.mkLetBox p 3 (.fvar 2) (.box k₁ (.fvar 3))))
  have hLHS : DefEq chip [(0, 0, .box m (.box n (.box p A)))]
      (Term.subst
        (Term.mkLetBox m 1 (.fvar 0) (Term.mkLetBox (n + p) 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
        (syntaxActMapTerm m (syntaxActMulHomTerm chip n p)))
      canon (.box k₁ A) := by
    have h1 : DefEq chip [(0, 0, .box m (.box n (.box p A)))]
        (Term.subst
          (Term.mkLetBox m 1 (.fvar 0) (Term.mkLetBox (n + p) 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
          (syntaxActMapTerm m (syntaxActMulHomTerm chip n p)))
        (Term.mkLetBox m 1 (.fvar 0)
          (Term.subst
            (Term.mkLetBox m 1 (.fvar 0) (Term.mkLetBox (n + p) 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
            (.box m (Term.subst (syntaxActMulHomTerm chip n p) 0 (.fvar 1))))) (.box k₁ A) :=
      DefEq.subst_letBox_same_single m (HasType.var 0 _)
        (hasType_box_single m (hasType_syntaxActMulHomTerm n p A).rename_single)
        ht₁ (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(1, m, .box n (.box p A))]
        (Term.subst
          (Term.mkLetBox m 1 (.fvar 0) (Term.mkLetBox (n + p) 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
          (.box m (Term.subst (syntaxActMulHomTerm chip n p) 0 (.fvar 1))))
        (Term.mkLetBox n 2 (.fvar 1) (Term.mkLetBox p 3 (.fvar 2) (.box k₁ (.fvar 3))))
        (.box k₁ A) := by
      have hsm : Term.subst (syntaxActMulHomTerm chip n p) 0 (.fvar 1) =
          Term.mkLetBox n 2 (.fvar 1) (Term.mkLetBox p 3 (.fvar 2) (.box (n + p) (.fvar 3))) := by
        simp [syntaxActMulHomTerm_eq, Term.mkLetBox_eq]
      rw [hsm]
      have hc1 : DefEq chip [(1, m, .box n (.box p A))]
          (.box m (Term.mkLetBox n 2 (.fvar 1)
            (Term.mkLetBox p 3 (.fvar 2) (.box (n + p) (.fvar 3)))))
          (Term.mkLetBox n 2 (.fvar 1)
            (.box m (Term.mkLetBox p 3 (.fvar 2) (.box (n + p) (.fvar 3)))))
          (.box m (.box (n + p) A)) := by
        have h0 := DefEq.comm_box_box n m n 2 (HasType.var 1 (.box n (.box p A)))
          (hasType_mkLetBox_add n p 2 3 A) (by simp [ctxValid_cons_iff])
        simpa [add_sub_cancel_right] using h0.symm
      have hc2 : DefEq chip [(2, m + n, .box p A)]
          (.box m (Term.mkLetBox p 3 (.fvar 2) (.box (n + p) (.fvar 3))))
          (Term.mkLetBox p 3 (.fvar 2) (.box m (.box (n + p) (.fvar 3))))
          (.box m (.box (n + p) A)) := by
        have h0 := DefEq.comm_box_box p m (n + p) 3 (HasType.var 2 (.box p A))
          (hasType_box_var (n + p) 3 A) (by simp [ctxValid_cons_iff])
        have heq : m + (n + p) - p = m + n := by omega
        simpa [heq] using h0.symm
      have hcb : DefEq chip [(1, m, .box n (.box p A))]
          (.box m (Term.mkLetBox n 2 (.fvar 1)
            (Term.mkLetBox p 3 (.fvar 2) (.box (n + p) (.fvar 3)))))
          (Term.mkLetBox n 2 (.fvar 1)
            (Term.mkLetBox p 3 (.fvar 2) (.box m (.box (n + p) (.fvar 3)))))
          (.box m (.box (n + p) A)) := by
        have hcong := DefEq.mkLetBox_cong n (m + n) (DefEq.refl (HasType.var 1 _)) hc2
          (by simp [ctxValid_cons_iff])
        exact hc1.trans (by simpa [add_sub_cancel_right] using hcong)
      have hf : DefEq chip [(1, m, .box n (.box p A))]
          (Term.subst
            (Term.mkLetBox m 1 (.fvar 0) (Term.mkLetBox (n + p) 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
            (.box m (Term.mkLetBox n 2 (.fvar 1)
              (Term.mkLetBox p 3 (.fvar 2) (.box (n + p) (.fvar 3))))))
          (Term.subst
            (Term.mkLetBox m 1 (.fvar 0) (Term.mkLetBox (n + p) 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
            (Term.mkLetBox n 2 (.fvar 1)
              (Term.mkLetBox p 3 (.fvar 2) (.box m (.box (n + p) (.fvar 3)))))) (.box k₁ A) := by
        simpa [shiftCtx_zero] using DefEq.functionality hcb ht₁ (by simp [ctxValid_cons_iff])
      have hbox_ty : HasType chip [(3, k₁, A)]
          (.box m (.box (n + p) (.fvar 3))) (.box m (.box (n + p) A)) := by
        simpa [hk₁] using hasType_box_box_var m (n + p) 3 A
      have hlb3_ty : HasType chip [(2, m + n, .box p A)]
          (Term.mkLetBox p 3 (.fvar 2) (.box m (.box (n + p) (.fvar 3))))
          (.box m (.box (n + p) A)) := by
        have h0 := HasType.mkLetBox p k₁ (HasType.var 2 (.box p A)) hbox_ty
          (by simp [ctxValid_cons_iff])
        have heq : k₁ - p = m + n := by omega
        simpa [heq] using h0
      have hp1 : DefEq chip [(1, m, .box n (.box p A))]
          (Term.subst
            (Term.mkLetBox m 1 (.fvar 0) (Term.mkLetBox (n + p) 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
            (Term.mkLetBox n 2 (.fvar 1)
              (Term.mkLetBox p 3 (.fvar 2) (.box m (.box (n + p) (.fvar 3))))))
          (Term.mkLetBox n 2 (.fvar 1)
            (Term.subst
              (Term.mkLetBox m 1 (.fvar 0)
                (Term.mkLetBox (n + p) 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
              (Term.mkLetBox p 3 (.fvar 2) (.box m (.box (n + p) (.fvar 3)))))) (.box k₁ A) := by
        have h0 := DefEq.subst_letBox n (m + n) 0 (HasType.var 1 _) hlb3_ty ht₁
          (by simp) (by simp [ctxValid_cons_iff])
        simpa [add_sub_cancel_right] using h0
      have hp2 : DefEq chip [(2, m + n, .box p A)]
          (Term.subst
            (Term.mkLetBox m 1 (.fvar 0) (Term.mkLetBox (n + p) 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
            (Term.mkLetBox p 3 (.fvar 2) (.box m (.box (n + p) (.fvar 3)))))
          (Term.mkLetBox p 3 (.fvar 2)
            (Term.subst
              (Term.mkLetBox m 1 (.fvar 0)
                (Term.mkLetBox (n + p) 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
              (.box m (.box (n + p) (.fvar 3))))) (.box k₁ A) := by
        have h0 := DefEq.subst_letBox p k₁ 0 (HasType.var 2 _) hbox_ty ht₁
          (by simp) (by simp [ctxValid_cons_iff])
        have heq : k₁ - p = m + n := by omega
        simpa [heq] using h0
      have hred : DefEq chip [(3, k₁, A)]
          (Term.subst
            (Term.mkLetBox m 1 (.fvar 0) (Term.mkLetBox (n + p) 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
            (.box m (.box (n + p) (.fvar 3))))
          (.box k₁ (.fvar 3)) (.box k₁ A) := by
        have hsub : Term.subst (chip := chip)
            (Term.mkLetBox m 1 (.fvar 0) (Term.mkLetBox (n + p) 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
            (.box m (.box (n + p) (.fvar 3))) =
            Term.mkLetBox m 4 (.box m (.box (n + p) (.fvar 3)))
              (Term.mkLetBox (n + p) 5 (.fvar 4) (.box k₁ (.fvar 5))) := by
          simp [Term.mkLetBox_eq]
        rw [hsub]
        have hlb5_ty : HasType chip [(4, m, .box (n + p) A)]
            (Term.mkLetBox (n + p) 5 (.fvar 4) (.box k₁ (.fvar 5))) (.box k₁ A) := by
          simpa [hk₁] using hasType_mkLetBox_add m (n + p) 4 5 A
        have hb1 : DefEq chip [(3, k₁, A)]
            (Term.mkLetBox m 4 (.box m (.box (n + p) (.fvar 3)))
              (Term.mkLetBox (n + p) 5 (.fvar 4) (.box k₁ (.fvar 5))))
            (Term.mkLetBox (n + p) 5 (.box (n + p) (.fvar 3)) (.box k₁ (.fvar 5))) (.box k₁ A) := by
          have h0 := DefEq.beta_box m m 4 (hasType_box_var (n + p) 3 A) hlb5_ty
            (by simp [ctxValid_cons_iff])
          simpa [hk₁, Term.mkLetBox_eq] using h0
        have hb2 : DefEq chip [(3, k₁, A)]
            (Term.mkLetBox (n + p) 5 (.box (n + p) (.fvar 3)) (.box k₁ (.fvar 5)))
            (.box k₁ (.fvar 3)) (.box k₁ A) := by
          have h0 := DefEq.beta_box (n + p) k₁ 5 (HasType.var 3 A) (hasType_box_var k₁ 5 A)
            (by simp [ctxValid_cons_iff])
          simpa using h0
        exact hb1.trans hb2
      have hcong2 : DefEq chip [(2, m + n, .box p A)]
          (Term.mkLetBox p 3 (.fvar 2)
            (Term.subst
              (Term.mkLetBox m 1 (.fvar 0)
                (Term.mkLetBox (n + p) 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
              (.box m (.box (n + p) (.fvar 3)))))
          (Term.mkLetBox p 3 (.fvar 2) (.box k₁ (.fvar 3))) (.box k₁ A) := by
        have h0 := DefEq.mkLetBox_cong p k₁ (DefEq.refl (HasType.var 2 (.box p A))) hred
          (by simp [ctxValid_cons_iff])
        have heq : k₁ - p = m + n := by omega
        simpa [heq] using h0
      have hcong1 : DefEq chip [(1, m, .box n (.box p A))]
          (Term.mkLetBox n 2 (.fvar 1)
            (Term.subst
              (Term.mkLetBox m 1 (.fvar 0)
                (Term.mkLetBox (n + p) 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
              (Term.mkLetBox p 3 (.fvar 2) (.box m (.box (n + p) (.fvar 3))))))
          (Term.mkLetBox n 2 (.fvar 1) (Term.mkLetBox p 3 (.fvar 2) (.box k₁ (.fvar 3))))
          (.box k₁ A) := by
        have h0 := DefEq.mkLetBox_cong n (m + n) (DefEq.refl (HasType.var 1 _))
          (hp2.trans hcong2) (by simp [ctxValid_cons_iff])
        simpa [add_sub_cancel_right] using h0
      exact hf.trans (hp1.trans hcong1)
    exact h1.trans (defEq_mkLetBox_same_cong m (DefEq.refl (HasType.var 0 _)) h2
      (by simp [ctxValid_cons_iff]))
  have hRHS : DefEq chip [(0, 0, .box m (.box n (.box p A)))]
      (Term.subst
        (Term.mkLetBox (m + n) 1 (.fvar 0) (Term.mkLetBox p 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
        (syntaxActMulHomTerm chip m n))
      canon (.box k₁ A) := by
    have h1 : DefEq chip [(0, 0, .box m (.box n (.box p A)))]
        (Term.subst
          (Term.mkLetBox (m + n) 1 (.fvar 0) (Term.mkLetBox p 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
          (syntaxActMulHomTerm chip m n))
        (Term.mkLetBox m 1 (.fvar 0)
          (Term.subst
            (Term.mkLetBox (m + n) 1 (.fvar 0) (Term.mkLetBox p 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
            (Term.mkLetBox n 2 (.fvar 1) (.box (m + n) (.fvar 2))))) (.box k₁ A) :=
      DefEq.subst_letBox_same_single m (HasType.var 0 _)
        (hasType_mkLetBox_add m n 1 2 (.box p A)) ht₂ (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(1, m, .box n (.box p A))]
        (Term.subst
          (Term.mkLetBox (m + n) 1 (.fvar 0) (Term.mkLetBox p 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
          (Term.mkLetBox n 2 (.fvar 1) (.box (m + n) (.fvar 2))))
        (Term.mkLetBox n 2 (.fvar 1)
          (Term.subst
            (Term.mkLetBox (m + n) 1 (.fvar 0) (Term.mkLetBox p 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
            (.box (m + n) (.fvar 2)))) (.box k₁ A) := by
      have h0 := DefEq.subst_letBox n (m + n) 0 (HasType.var 1 _)
        (hasType_box_var (m + n) 2 (.box p A)) ht₂ (by simp) (by simp [ctxValid_cons_iff])
      simpa [add_sub_cancel_right] using h0
    have h3 : DefEq chip [(2, m + n, .box p A)]
        (Term.subst
          (Term.mkLetBox (m + n) 1 (.fvar 0) (Term.mkLetBox p 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
          (.box (m + n) (.fvar 2)))
        (Term.mkLetBox p 3 (.fvar 2) (.box k₁ (.fvar 3))) (.box k₁ A) := by
      have hsub : Term.subst (chip := chip)
          (Term.mkLetBox (m + n) 1 (.fvar 0) (Term.mkLetBox p 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
          (.box (m + n) (.fvar 2)) =
          Term.mkLetBox (m + n) 4 (.box (m + n) (.fvar 2))
            (Term.mkLetBox p 3 (.fvar 4) (.box k₁ (.fvar 3))) := by
        simp [Term.mkLetBox_eq]
      rw [hsub]
      have hlb3 : HasType chip [(4, m + n, .box p A)]
          (Term.mkLetBox p 3 (.fvar 4) (.box k₁ (.fvar 3))) (.box k₁ A) := by
        simpa [hk₂] using hasType_mkLetBox_add (m + n) p 4 3 A
      have h0 := DefEq.beta_box (m + n) (m + n) 4 (HasType.var 2 (.box p A)) hlb3
        (by simp [ctxValid_cons_iff])
      simpa [Term.mkLetBox_eq] using h0
    have hcong : DefEq chip [(1, m, .box n (.box p A))]
        (Term.mkLetBox n 2 (.fvar 1)
          (Term.subst
            (Term.mkLetBox (m + n) 1 (.fvar 0) (Term.mkLetBox p 2 (.fvar 1) (.box k₁ (.fvar 2)))) 0
            (.box (m + n) (.fvar 2))))
        (Term.mkLetBox n 2 (.fvar 1) (Term.mkLetBox p 3 (.fvar 2) (.box k₁ (.fvar 3))))
        (.box k₁ A) := by
      have h0 := DefEq.mkLetBox_cong n (m + n) (DefEq.refl (HasType.var 1 _)) h3
        (by simp [ctxValid_cons_iff])
      simpa [add_sub_cancel_right] using h0
    exact h1.trans (defEq_mkLetBox_same_cong m (DefEq.refl (HasType.var 0 _)) (h2.trans hcong)
      (by simp [ctxValid_cons_iff]))
  exact hLHS.trans hRHS.symm

lemma syntaxActMul_assoc (m n p : ℤ) (A : Ty chip) :
    (syntaxAct chip m).map ((syntaxActMul chip n p).hom.app A) ≫
        (syntaxActMul chip m (n + p)).hom.app A ≫ eqToHom (by rw [add_assoc]) =
      (syntaxActMul chip m n).hom.app ((syntaxAct chip p).obj A) ≫
        (syntaxActMul chip (m + n) p).hom.app A :=
  syntaxActMul_assoc_aux m n p (m + (n + p)) ((m + n) + p) rfl rfl (add_assoc m n p).symm A
    (hasType_syntaxActMulHomTerm m (n + p) A) (hasType_syntaxActMulHomTerm (m + n) p A)

/-! ### Syntactic gate morphisms (`syntaxGateHom`) and `syntaxModel` -/

lemma tensorObjList_eq_tensorTyList : ∀ (As : List (Ty chip)),
    tensorObjList As = tensorTyList As
  | [] => rfl
  | [_] => rfl
  | _ :: B :: rest => congrArg (Ty.tensor _) (tensorObjList_eq_tensorTyList (B :: rest))

lemma tensorObjFn_eq_gateOutTy (g : chip.G) :
    tensorObjFn (fun i : Fin (chip.arity g) ↦ Ty.qubit (chip.qubits g i)) = gateOutTy g := by
  rw [tensorObjFn_eq_tensorObjList, tensorObjList_eq_tensorTyList]; rfl

/-- Leaf variable assigned to index `i : Fin n` when unpacking an `n`-ary right-associated tuple
starting at root variable `v`. -/
@[expose] def tupleLeafVar : (n : ℕ) → Var → Fin n → Var
  | 0, _, i => Fin.elim0 i
  | 1, v, _ => v
  | m + 2, v, i => Fin.cases (v + 1) (tupleLeafVar (m + 1) (v + 2)) i

@[simp] lemma tupleLeafVar_one (v : Var) (i : Fin 1) : tupleLeafVar 1 v i = v := rfl

@[simp] lemma tupleLeafVar_succ₂ (m : ℕ) (v : Var) (i : Fin (m + 2)) :
    tupleLeafVar (m + 2) v i = Fin.cases (v + 1) (tupleLeafVar (m + 1) (v + 2)) i := rfl

/-- Context of leaf variables `(tupleLeafVar n v i, d, As i)` in `Fin n` order. -/
def tupleLeafCtx : {n : ℕ} → Var → ℤ → (Fin n → Ty chip) → Ctx chip
  | 0, _, _, _ => []
  | 1, v, d, As => [(v, d, As 0)]
  | _ + 2, v, d, As => (v + 1, d, As 0) :: tupleLeafCtx (v + 2) d (fun i ↦ As i.succ)

/-- Unpack an `n`-ary right-associated tuple held in variable `v` into its leaf variables
`tupleLeafVar n v i` before running `body`. -/
@[expose] def unpackTuple : (n : ℕ) → Var → Term chip → Term chip
  | 0, v, body => .letUnit (.fvar v) body
  | 1, _, body => body
  | m + 2, v, body =>
      Term.mkLetPair (v + 1) (v + 2) (.fvar v) (unpackTuple (m + 1) (v + 2) body)

@[simp] lemma unpackTuple_zero (v : Var) (body : Term chip) :
    unpackTuple 0 v body = .letUnit (.fvar v) body := rfl

@[simp] lemma unpackTuple_one (v : Var) (body : Term chip) :
    unpackTuple 1 v body = body := rfl

@[simp] lemma unpackTuple_succ₂ (m : ℕ) (v : Var) (body : Term chip) :
    unpackTuple (m + 2) v body =
      Term.mkLetPair (v + 1) (v + 2) (.fvar v) (unpackTuple (m + 1) (v + 2) body) := rfl

lemma mem_ctxVars_tupleLeafCtx_ge : ∀ {n : ℕ} (v : Var) (d : ℤ) (As : Fin n → Ty chip) {w : Var},
    w ∈ ctxVars (tupleLeafCtx v d As) → v ≤ w
  | 0, _, _, _, _, hw => by simp [tupleLeafCtx, ctxVars] at hw
  | 1, v, _, _, _, hw => by
    simp only [tupleLeafCtx, ctxVars, List.map_cons, List.map_nil, List.mem_singleton] at hw
    exact Nat.le_of_eq hw.symm
  | _ + 2, v, d, As, w, hw => by
    simp only [tupleLeafCtx, ctxVars, List.map_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact Nat.le_succ v
    · exact le_trans (Nat.le_add_right v 2)
        (mem_ctxVars_tupleLeafCtx_ge (v + 2) d (fun i ↦ As i.succ) hw')

lemma ctxValid_tupleLeafCtx : ∀ {n : ℕ} (v : Var) (d : ℤ) (As : Fin n → Ty chip),
    CtxValid (tupleLeafCtx v d As)
  | 0, _, _, _ => by simp [tupleLeafCtx, CtxValid]
  | 1, _, _, _ => by simp [tupleLeafCtx, CtxValid]
  | _ + 2, v, d, As => by
    rw [tupleLeafCtx, ctxValid_cons_iff]
    refine ⟨fun h ↦ ?_, ctxValid_tupleLeafCtx (v + 2) d (fun i ↦ As i.succ)⟩
    have hle := mem_ctxVars_tupleLeafCtx_ge (v + 2) d (fun i ↦ As i.succ) h
    exact Nat.not_succ_le_self (v + 1) hle

lemma tupleLeafCtx_eq_concatCtx : ∀ {n : ℕ} (v : Var) (d : ℤ) (As : Fin n → Ty chip),
    tupleLeafCtx v d As = concatCtx (fun i : Fin n ↦ [(tupleLeafVar n v i, d, As i)])
  | 0, _, _, _ => rfl
  | 1, v, d, As => by simp [tupleLeafCtx, tupleLeafVar, concatCtx]
  | m + 2, v, d, As => by
    rw [tupleLeafCtx, concatCtx, List.ofFn_succ, List.flatten_cons, List.singleton_append]
    simp only [tupleLeafVar, Fin.cases_zero, Fin.cases_succ]
    congr 1
    exact tupleLeafCtx_eq_concatCtx (v + 2) d (fun i ↦ As i.succ)

lemma hasType_unpackTuple : ∀ {n : ℕ} (v : Var) (d : ℤ) (As : Fin n → Ty chip)
    {Δ : Ctx chip} {body : Term chip} {B : Ty chip},
    HasType chip (tupleLeafCtx v d As ++ Δ) body B →
    (∀ w ∈ ctxVars Δ, w < v) →
    HasType chip ((v, d, tensorObjFn As) :: Δ) (unpackTuple n v body) B
  | 0, v, d, _, Δ, body, B, hbody, hlt => by
    have hv : CtxValid (shiftCtx d [(v, 0, .unit)] ++ Δ) := by
      have hvΔ : CtxValid Δ := by simpa [tupleLeafCtx] using hbody.ctxValid
      rw [shiftCtx_cons, shiftCtx_nil, List.singleton_append, ctxValid_cons_iff]
      exact ⟨fun h ↦ Nat.lt_irrefl v (hlt v h), hvΔ⟩
    have h0 := HasType.letUnit d (HasType.var v .unit) (by simpa [tupleLeafCtx] using hbody) hv
    change HasType chip ((v, d, .unit) :: Δ) (.letUnit (.fvar v) body) B
    simpa using h0
  | 1, _, _, _, _, _, _, hbody, _ => hbody
  | m + 2, v, d, As, Δ, body, B, hbody, hlt => by
    have hbody' : HasType chip
        (tupleLeafCtx (v + 2) d (fun i ↦ As i.succ) ++ (v + 1, d, As 0) :: Δ) body B :=
      hbody.perm List.perm_middle.symm
    have hlt' : ∀ w ∈ ctxVars ((v + 1, d, As 0) :: Δ), w < v + 2 := by
      intro w hw
      simp only [ctxVars_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact Nat.lt_succ_self (v + 1)
      · exact Nat.lt_trans (hlt w hw') (Nat.lt_add_of_pos_right (by decide : 0 < 2))
    have hih := hasType_unpackTuple (v + 2) d (fun i ↦ As i.succ) hbody' hlt'
    have hswap : HasType chip
        ((v + 1, d, As 0) :: (v + 2, d, tensorObjFn (fun i ↦ As i.succ)) :: Δ)
        (unpackTuple (m + 1) (v + 2) body) B :=
      hih.perm (List.Perm.swap _ _ _)
    have hvΔ : CtxValid Δ :=
      (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hswap.ctxValid).2).2
    have hv : CtxValid (shiftCtx d [(v, 0, tensorObjFn As)] ++ Δ) := by
      rw [shiftCtx_cons, shiftCtx_nil, List.singleton_append, ctxValid_cons_iff]
      exact ⟨fun h ↦ Nat.lt_irrefl v (hlt v h), hvΔ⟩
    have h0 := HasType.mkLetPair d (Nat.ne_of_lt (Nat.lt_succ_self (v + 1)))
      (HasType.var v (tensorObjFn As)) hswap hv
    simpa [unpackTuple] using h0

/-- Underlying term for the syntactic gate morphism `[[G]]` on `chip`. -/
@[expose] def syntaxGateTerm (chip : QuantumChip.{u}) (g : chip.G) : Term chip :=
  Term.mkLetBox (-(chip.duration g : ℤ)) 1 (.fvar 0)
    (unpackTuple (chip.arity g) 1
      (.gate g fun i ↦ .fvar (tupleLeafVar (chip.arity g) 1 i)))

lemma hasType_syntaxGateTerm (g : chip.G) :
    HasType chip
      [(0, 0, .box (-(chip.duration g : ℤ))
        (tensorObjFn fun i : Fin (chip.arity g) ↦ Ty.qubit (chip.qubits g i)))]
      (syntaxGateTerm chip g)
      (tensorObjFn fun i : Fin (chip.arity g) ↦ Ty.qubit (chip.qubits g i)) := by
  let d : ℤ := -(chip.duration g : ℤ)
  let As : Fin (chip.arity g) → Ty chip := fun i ↦ .qubit (chip.qubits g i)
  have hctx_eq : (concatCtx fun i : Fin (chip.arity g) ↦
      shiftCtx d [(tupleLeafVar (chip.arity g) 1 i, 0, As i)]) = tupleLeafCtx 1 d As := by
    rw [tupleLeafCtx_eq_concatCtx]
    congr 1; funext i; simp
  have hgate : HasType chip (tupleLeafCtx 1 d As ++ [])
      (.gate g fun i ↦ .fvar (tupleLeafVar (chip.arity g) 1 i)) (gateOutTy g) := by
    rw [List.append_nil, ← hctx_eq]
    exact HasType.gate g
      (fun i ↦ [(tupleLeafVar (chip.arity g) 1 i, 0, As i)])
      (fun i ↦ .fvar (tupleLeafVar (chip.arity g) 1 i))
      (fun i ↦ HasType.var (tupleLeafVar (chip.arity g) 1 i) (As i))
      (by rw [hctx_eq]; exact ctxValid_tupleLeafCtx 1 d As)
  have hunpack : HasType chip [(1, d, tensorObjFn As)]
      (unpackTuple (chip.arity g) 1
        (.gate g fun i ↦ .fvar (tupleLeafVar (chip.arity g) 1 i))) (gateOutTy g) :=
    hasType_unpackTuple 1 d As hgate (by simp)
  have hbox := hasType_mkLetBox_same d (HasType.var 0 (.box d (tensorObjFn As))) hunpack
    (by simp [ctxValid_cons_iff])
  simpa [syntaxGateTerm, d, As, tensorObjFn_eq_gateOutTy] using hbox

/-- Syntactic interpretation of a native gate `g : chip.G`. -/
@[expose] def syntaxGateHom (chip : QuantumChip.{u}) (g : chip.G) :
    SyntaxHom chip
      (.box (-(chip.duration g : ℤ))
        (tensorObjFn fun i : Fin (chip.arity g) ↦ Ty.qubit (chip.qubits g i)))
      (tensorObjFn fun i : Fin (chip.arity g) ↦ Ty.qubit (chip.qubits g i)) :=
  SyntaxHom.mk (syntaxGateTerm chip g) (hasType_syntaxGateTerm g)

/-- The syntactic model `Syntax` of a quantum chip `chip` (`main.tex:491-538`). -/
@[expose] def syntaxModel (chip : QuantumChip.{u}) : ChipModel.{u, u, u} chip where
  Obj := Ty chip
  instCat := syntaxCat chip
  instMon := syntaxMon chip
  instSym := syntaxSym chip
  act := syntaxAct chip
  instBraided := syntaxActBraided chip
  actUnit := syntaxActUnit chip
  instUnitMon := syntaxActUnit_isMonoidal chip
  actMul := syntaxActMul chip
  instMulMon := syntaxActMul_isMonoidal chip
  actMul_zero_left := syntaxActMul_zero_left
  actMul_zero_right := syntaxActMul_zero_right
  actMul_assoc := syntaxActMul_assoc
  interpQubit := Ty.qubit
  interpGate := syntaxGateHom chip

end Papers.arxiv_2510_03130
