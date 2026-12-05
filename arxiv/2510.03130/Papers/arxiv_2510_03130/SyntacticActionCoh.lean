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

public import Papers.arxiv_2510_03130.SyntacticAction

/-!
# Strong Braided Monoidal Coherence for `syntaxAct chip d` (`main.tex:515-529`)

This module proves the associativity and unitality coherence axioms for the graded modality
endofunctor `syntaxAct chip d : Ty chip ⥤ Ty chip` and packages its `Functor.Monoidal` and
`Functor.Braided` structures (`syntaxActMon`, `syntaxActBraided`).

## Main definitions

- `syntaxActCoreMon`: `Functor.CoreMonoidal` structure on `syntaxAct chip d`.
- `syntaxActMon`: strong monoidal functor instance `(syntaxAct chip d).Monoidal`.
- `syntaxActBraided`: braided monoidal functor instance `(syntaxAct chip d).Braided`.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u

variable {chip : QuantumChip.{u}}

attribute [local instance] syntaxCat syntaxMon syntaxSym

/-! ### Helper typing lemmas for associativity and unitality -/

private lemma hasType_box_assoc_body (d : ℤ) (a c x y : Var)
    (hac : a ≠ c) (hxy : x ≠ y) (hxc : x ≠ c) (hyc : y ≠ c) (A B C : Ty chip) :
    HasType chip [(a, d, .tensor A B), (c, d, C)]
      (.box d (Term.mkLetPair x y (.fvar a) (.pair (.fvar x) (.pair (.fvar y) (.fvar c)))))
      (.box d (.tensor A (.tensor B C))) := by
  have hinner : HasType chip [(a, 0, .tensor A B), (c, 0, C)]
      (Term.mkLetPair x y (.fvar a) (.pair (.fvar x) (.pair (.fvar y) (.fvar c))))
      (.tensor A (.tensor B C)) :=
    hasType_mkLetPair0 hxy (HasType.var a _)
      (HasType.pair (HasType.var x A)
        (HasType.pair (HasType.var y B) (HasType.var c C) (by simp [ctxValid_cons_iff, hyc]))
        (by simp [ctxValid_cons_iff, hxy, hxc, hyc]))
      (by simp [ctxValid_cons_iff, hac])
  simpa using HasType.box d hinner

private lemma hasType_box_triple (d : ℤ) (a b c : Var) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (A B C : Ty chip) :
    HasType chip [(a, d, A), (b, d, B), (c, d, C)]
      (.box d (.pair (.fvar a) (.pair (.fvar b) (.fvar c))))
      (.box d (.tensor A (.tensor B C))) := by
  have h0 := HasType.box d (HasType.pair (HasType.var a A)
    (HasType.pair (HasType.var b B) (HasType.var c C) (by simp [ctxValid_cons_iff, hbc]))
    (by simp [ctxValid_cons_iff, hab, hac, hbc]))
  simpa using h0

private lemma hasType_box_letUnit_vars (d : ℤ) (a b : Var) (hab : a ≠ b) (A : Ty chip) :
    HasType chip [(a, d, .unit), (b, d, A)] (.box d (.letUnit (.fvar a) (.fvar b))) (.box d A) := by
  have h0 := HasType.box d (hasType_letUnit0 (HasType.var a .unit) (HasType.var b A)
    (by simp [ctxValid_cons_iff, hab]))
  simpa using h0

/-! ### Associativity coherence for `μ` -/

lemma syntaxActMu_assoc (d : ℤ) (A B C : Ty chip) :
    SyntaxHom.comp (syntaxTensorHom (syntaxActMuHom d A B) (SyntaxHom.id (.box d C)))
        (SyntaxHom.comp (syntaxActMuHom d (.tensor A B) C)
          (syntaxActMap d (syntaxAssocHom A B C))) =
      SyntaxHom.comp (syntaxAssocHom (.box d A) (.box d B) (.box d C))
        (SyntaxHom.comp (syntaxTensorHom (SyntaxHom.id (.box d A)) (syntaxActMuHom d B C))
          (syntaxActMuHom d A (.tensor B C))) := by
  apply SyntaxHom.sound
  let canon : Term chip :=
    Term.mkLetPair 1 2 (.fvar 0)
      (Term.mkLetPair 3 4 (.fvar 1)
        (Term.mkLetBox d 5 (.fvar 3)
          (Term.mkLetBox d 6 (.fvar 4)
            (Term.mkLetBox d 7 (.fvar 2)
              (.box d (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 7))))))))
  let lMid : Term chip :=
    Term.mkLetPair 10 11 (.fvar 0)
      (Term.mkLetBox d 12 (.fvar 10)
        (Term.mkLetBox d 13 (.fvar 11)
          (.box d (Term.mkLetPair 14 15 (.fvar 12)
            (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 13)))))))
  have hL_mid : DefEq chip [(0, 0, .tensor (.box d (.tensor A B)) (.box d C))]
      (Term.subst (syntaxActMapTerm d (syntaxAssocHomTerm chip)) 0 (syntaxActMuHomTerm chip d))
      lMid (.box d (.tensor A (.tensor B C))) := by
    rw [syntaxActMuHomTerm_alpha d 10 11 12 13 (by decide) (by decide) (by decide)]
    have h1 : DefEq chip [(0, 0, .tensor (.box d (.tensor A B)) (.box d C))]
        (Term.subst (syntaxActMapTerm d (syntaxAssocHomTerm chip)) 0
          (Term.mkLetPair 10 11 (.fvar 0)
            (Term.mkLetBox d 12 (.fvar 10)
              (Term.mkLetBox d 13 (.fvar 11) (.box d (.pair (.fvar 12) (.fvar 13)))))))
        (Term.mkLetPair 10 11 (.fvar 0)
          (Term.subst (syntaxActMapTerm d (syntaxAssocHomTerm chip)) 0
            (Term.mkLetBox d 12 (.fvar 10)
              (Term.mkLetBox d 13 (.fvar 11) (.box d (.pair (.fvar 12) (.fvar 13)))))))
        (.box d (.tensor A (.tensor B C))) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        (hasType_box_pair_mkLetBox d 10 11 12 13 (by decide) (by decide) (by decide)
          (.tensor A B) C)
        (hasType_syntaxActMapTerm d (hasType_syntaxAssocHomTerm A B C))
          (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(10, 0, .box d (.tensor A B)), (11, 0, .box d C)]
        (Term.subst (syntaxActMapTerm d (syntaxAssocHomTerm chip)) 0
          (Term.mkLetBox d 12 (.fvar 10)
            (Term.mkLetBox d 13 (.fvar 11) (.box d (.pair (.fvar 12) (.fvar 13))))))
        (Term.mkLetBox d 12 (.fvar 10)
          (Term.subst (syntaxActMapTerm d (syntaxAssocHomTerm chip)) 0
            (Term.mkLetBox d 13 (.fvar 11) (.box d (.pair (.fvar 12) (.fvar 13))))))
        (.box d (.tensor A (.tensor B C))) :=
      DefEq.subst_letBox_same_single d (HasType.var 10 _)
        ((hasType_mkLetBox_same d (HasType.var 11 _)
          ((hasType_box_pair d 12 13 (by decide) (.tensor A B) C).perm (perm_swap2 _ _))
          (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
        (hasType_syntaxActMapTerm d (hasType_syntaxAssocHomTerm A B C))
          (by simp [ctxValid_cons_iff])
    have h3 : DefEq chip [(12, d, .tensor A B), (11, 0, .box d C)]
        (Term.subst (syntaxActMapTerm d (syntaxAssocHomTerm chip)) 0
          (Term.mkLetBox d 13 (.fvar 11) (.box d (.pair (.fvar 12) (.fvar 13)))))
        (Term.mkLetBox d 13 (.fvar 11)
          (Term.subst (syntaxActMapTerm d (syntaxAssocHomTerm chip)) 0
            (.box d (.pair (.fvar 12) (.fvar 13)))))
        (.box d (.tensor A (.tensor B C))) :=
      (DefEq.subst_letBox_same_single d (HasType.var 11 _)
        ((hasType_box_pair d 12 13 (by decide) (.tensor A B) C).perm (perm_swap2 _ _))
        (hasType_syntaxActMapTerm d (hasType_syntaxAssocHomTerm A B C))
        (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)
    have h4 : DefEq chip [(13, d, C), (12, d, .tensor A B)]
        (Term.subst (syntaxActMapTerm d (syntaxAssocHomTerm chip)) 0
          (.box d (.pair (.fvar 12) (.fvar 13))))
        (.box d (Term.mkLetPair 14 15 (.fvar 12) (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 13)))))
        (.box d (.tensor A (.tensor B C))) := by
      have ha : syntaxActMapTerm d (syntaxAssocHomTerm chip) =
          Term.mkLetBox d 16 (.fvar 0)
            (.box d (Term.mkLetPair 17 18 (.fvar 16)
              (Term.mkLetPair 14 15 (.fvar 17)
                (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 18)))))) := by
        simp [syntaxActMapTerm_eq, syntaxAssocHomTerm_eq, Term.mkLetBox_eq, Term.mkLetPair_eq]
      rw [ha]
      have hsub : Term.subst (chip := chip)
          (Term.mkLetBox d 16 (.fvar 0)
            (.box d (Term.mkLetPair 17 18 (.fvar 16)
              (Term.mkLetPair 14 15 (.fvar 17)
                (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 18)))))))
          0 (.box d (.pair (.fvar 12) (.fvar 13))) =
          Term.mkLetBox d 16 (.box d (.pair (.fvar 12) (.fvar 13)))
            (.box d (Term.mkLetPair 17 18 (.fvar 16)
              (Term.mkLetPair 14 15 (.fvar 17)
                (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 18)))))) := by
        simp [Term.mkLetBox_eq, Term.mkLetPair_eq]
      rw [hsub]
      have hb1 : DefEq chip [(12, d, .tensor A B), (13, d, C)]
          (Term.mkLetBox d 16 (.box d (.pair (.fvar 12) (.fvar 13)))
            (.box d (Term.mkLetPair 17 18 (.fvar 16)
              (Term.mkLetPair 14 15 (.fvar 17)
                (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 18)))))))
          (.box d (Term.mkLetPair 17 18 (.pair (.fvar 12) (.fvar 13))
            (Term.mkLetPair 14 15 (.fvar 17)
              (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 18))))))
          (.box d (.tensor A (.tensor B C))) := by
        have h0 := DefEq.beta_box d d 16
          (HasType.pair (HasType.var 12 _) (HasType.var 13 C) (by simp [ctxValid_cons_iff]))
          (hasType_box_single d (hasType_mkLetPair0 (by decide) (HasType.var 16 _)
            (hasType_mkLetPair0 (by decide) (HasType.var 17 _)
              (HasType.pair (HasType.var 14 A)
                (HasType.pair (HasType.var 15 B) (HasType.var 18 C) (by simp [ctxValid_cons_iff]))
                (by simp [ctxValid_cons_iff]))
                  (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff])))
          (by simp [ctxValid_cons_iff])
        simpa [Term.mkLetPair_eq] using h0
      have hb2 : DefEq chip [(12, d, .tensor A B), (13, d, C)]
          (.box d (Term.mkLetPair 17 18 (.pair (.fvar 12) (.fvar 13))
            (Term.mkLetPair 14 15 (.fvar 17)
              (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 18))))))
          (.box d (Term.mkLetPair 14 15 (.fvar 12)
            (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 13)))))
          (.box d (.tensor A (.tensor B C))) := by
        have h0 := DefEq.box_cong d
          (defEq_beta_pair0 (Θ := []) 17 18 (by decide) (by simp)
          (HasType.var 12 (.tensor A B)) (HasType.var 13 C)
          (hasType_mkLetPair0 (by decide) (HasType.var 17 _)
            (HasType.pair (HasType.var 14 A)
              (HasType.pair (HasType.var 15 B) (HasType.var 18 C) (by simp [ctxValid_cons_iff]))
              (by simp [ctxValid_cons_iff]))
                (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff]))
        simpa [Term.mkLetPair_eq] using h0
      exact (hb1.trans hb2).perm (perm_swap2 _ _)
    exact h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
      (h2.trans (defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 10 _))
        (h3.trans ((defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 11 _)) h4
          (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)))
        (by simp [ctxValid_cons_iff])))
      (by simp [ctxValid_cons_iff]))
  have hLHS : DefEq chip [(0, 0, .tensor (.tensor (.box d A) (.box d B)) (.box d C))]
      (Term.subst (Term.subst (syntaxActMapTerm d (syntaxAssocHomTerm chip)) 0
        (syntaxActMuHomTerm chip d))
        0 (syntaxTensorTerm (syntaxActMuHomTerm chip d) (.fvar 0)))
      canon (.box d (.tensor A (.tensor B C))) := by
    have hs1 := DefEq.subst_single
      (hasType_syntaxTensorTerm (hasType_syntaxActMuHomTerm d A B) (HasType.var 0 _)) hL_mid
    have h1 : DefEq chip [(0, 0, .tensor (.tensor (.box d A) (.box d B)) (.box d C))]
        (Term.subst lMid 0 (syntaxTensorTerm (syntaxActMuHomTerm chip d) (.fvar 0)))
        (Term.mkLetPair 1 2 (.fvar 0)
          (Term.subst lMid 0
            (.pair (Term.subst (syntaxActMuHomTerm chip d) 0 (.fvar 1)) (.fvar 2))))
        (.box d (.tensor A (.tensor B C))) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        (HasType.pair (hasType_syntaxActMuHomTerm d A B).rename_single (HasType.var 2 _)
          (by simp [ctxValid_cons_iff])) hL_mid.hasType_right (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(1, 0, .tensor (.box d A) (.box d B)), (2, 0, .box d C)]
        (Term.subst lMid 0 (.pair (Term.subst (syntaxActMuHomTerm chip d) 0 (.fvar 1)) (.fvar 2)))
        (Term.mkLetPair 3 4 (.fvar 1)
          (Term.mkLetBox d 5 (.fvar 3)
            (Term.mkLetBox d 6 (.fvar 4)
              (Term.mkLetBox d 7 (.fvar 2)
                (.box d (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 7))))))))
        (.box d (.tensor A (.tensor B C))) := by
      have hsm : Term.subst (syntaxActMuHomTerm chip d) 0 (.fvar 1) =
          Term.mkLetPair 3 4 (.fvar 1)
            (Term.mkLetBox d 5 (.fvar 3)
              (Term.mkLetBox d 6 (.fvar 4) (.box d (.pair (.fvar 5) (.fvar 6))))) := by
        simp [syntaxActMuHomTerm_eq, Term.mkLetPair_eq, Term.mkLetBox_eq]
      rw [hsm]
      have hcp1 : DefEq chip [(1, 0, .tensor (.box d A) (.box d B)), (2, 0, .box d C)]
          (.pair (Term.mkLetPair 3 4 (.fvar 1)
            (Term.mkLetBox d 5 (.fvar 3)
              (Term.mkLetBox d 6 (.fvar 4) (.box d (.pair (.fvar 5) (.fvar 6)))))) (.fvar 2))
          (Term.mkLetPair 3 4 (.fvar 1)
            (.pair (Term.mkLetBox d 5 (.fvar 3)
              (Term.mkLetBox d 6 (.fvar 4) (.box d (.pair (.fvar 5) (.fvar 6))))) (.fvar 2)))
          (.tensor (.box d (.tensor A B)) (.box d C)) := by
        have h0 := DefEq.comm_pair_pair_l 0 3 4 (by decide)
          (HasType.var 1 (.tensor (.box d A) (.box d B)))
          (hasType_box_pair_mkLetBox d 3 4 5 6 (by decide) (by decide) (by decide) A B)
          (HasType.var 2 (.box d C)) (by simp) (by simp) (by simp [ctxValid_cons_iff])
        simpa [shiftCtx_zero] using h0.symm
      have hcp2 : DefEq chip [(3, 0, .box d A), (4, 0, .box d B), (2, 0, .box d C)]
          (.pair (Term.mkLetBox d 5 (.fvar 3)
            (Term.mkLetBox d 6 (.fvar 4) (.box d (.pair (.fvar 5) (.fvar 6))))) (.fvar 2))
          (Term.mkLetBox d 5 (.fvar 3)
            (.pair (Term.mkLetBox d 6 (.fvar 4) (.box d (.pair (.fvar 5) (.fvar 6)))) (.fvar 2)))
          (.tensor (.box d (.tensor A B)) (.box d C)) := by
        have h0 := DefEq.comm_box_pair_l d d 5 (HasType.var 3 (.box d A))
          ((hasType_mkLetBox_same d (HasType.var 4 (.box d B))
            ((hasType_box_pair d 5 6 (by decide) A B).perm (perm_swap2 _ _))
            (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
          (HasType.var 2 (.box d C)) (by simp) (by simp [ctxValid_cons_iff])
        simpa [sub_self, shiftCtx_zero] using h0.symm
      have hcp3 : DefEq chip [(5, d, A), (4, 0, .box d B), (2, 0, .box d C)]
          (.pair (Term.mkLetBox d 6 (.fvar 4) (.box d (.pair (.fvar 5) (.fvar 6)))) (.fvar 2))
          (Term.mkLetBox d 6 (.fvar 4) (.pair (.box d (.pair (.fvar 5) (.fvar 6))) (.fvar 2)))
          (.tensor (.box d (.tensor A B)) (.box d C)) := by
        have h0 := DefEq.comm_box_pair_l d d 6 (HasType.var 4 (.box d B))
          ((hasType_box_pair d 5 6 (by decide) A B).perm (perm_swap2 _ _))
          (HasType.var 2 (.box d C)) (by simp) (by simp [ctxValid_cons_iff])
        simpa [sub_self, shiftCtx_zero] using (h0.perm (perm_swap12_3 _ _ _)).symm
      have hcp : DefEq chip [(1, 0, .tensor (.box d A) (.box d B)), (2, 0, .box d C)]
          (.pair (Term.mkLetPair 3 4 (.fvar 1)
            (Term.mkLetBox d 5 (.fvar 3)
              (Term.mkLetBox d 6 (.fvar 4) (.box d (.pair (.fvar 5) (.fvar 6)))))) (.fvar 2))
          (Term.mkLetPair 3 4 (.fvar 1)
            (Term.mkLetBox d 5 (.fvar 3)
              (Term.mkLetBox d 6 (.fvar 4)
                (.pair (.box d (.pair (.fvar 5) (.fvar 6))) (.fvar 2)))))
          (.tensor (.box d (.tensor A B)) (.box d C)) :=
        hcp1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 1 _))
          (hcp2.trans (defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 3 _))
            hcp3 (by simp [ctxValid_cons_iff]))) (by simp [ctxValid_cons_iff]))
      have hf : DefEq chip [(1, 0, .tensor (.box d A) (.box d B)), (2, 0, .box d C)]
          (Term.subst lMid 0 (.pair (Term.mkLetPair 3 4 (.fvar 1)
            (Term.mkLetBox d 5 (.fvar 3)
              (Term.mkLetBox d 6 (.fvar 4) (.box d (.pair (.fvar 5) (.fvar 6)))))) (.fvar 2)))
          (Term.subst lMid 0 (Term.mkLetPair 3 4 (.fvar 1)
            (Term.mkLetBox d 5 (.fvar 3)
              (Term.mkLetBox d 6 (.fvar 4)
                (.pair (.box d (.pair (.fvar 5) (.fvar 6))) (.fvar 2))))))
          (.box d (.tensor A (.tensor B C))) := by
        simpa [shiftCtx_zero] using
          DefEq.functionality hcp hL_mid.hasType_right (by simp [ctxValid_cons_iff])
      have hp1 : DefEq chip [(1, 0, .tensor (.box d A) (.box d B)), (2, 0, .box d C)]
          (Term.subst lMid 0 (Term.mkLetPair 3 4 (.fvar 1)
            (Term.mkLetBox d 5 (.fvar 3)
              (Term.mkLetBox d 6 (.fvar 4)
                (.pair (.box d (.pair (.fvar 5) (.fvar 6))) (.fvar 2))))))
          (Term.mkLetPair 3 4 (.fvar 1)
            (Term.subst lMid 0 (Term.mkLetBox d 5 (.fvar 3)
              (Term.mkLetBox d 6 (.fvar 4)
                (.pair (.box d (.pair (.fvar 5) (.fvar 6))) (.fvar 2))))))
          (.box d (.tensor A (.tensor B C))) :=
        DefEq.subst_letPair_single 0 (by decide) (HasType.var 1 _)
          (hasType_mkLetBox_same d (HasType.var 3 _)
            ((hasType_mkLetBox_same d (HasType.var 4 _)
              ((HasType.pair (hasType_box_pair d 5 6 (by decide) A B)
                (HasType.var 2 _) (by simp [ctxValid_cons_iff])).perm (perm_swap12_3 _ _ _))
              (by simp [ctxValid_cons_iff])).perm (perm_swap12_3 _ _ _))
            (by simp [ctxValid_cons_iff]))
          hL_mid.hasType_right (by simp [ctxValid_cons_iff])
      have hp2 : DefEq chip [(3, 0, .box d A), (4, 0, .box d B), (2, 0, .box d C)]
          (Term.subst lMid 0 (Term.mkLetBox d 5 (.fvar 3)
            (Term.mkLetBox d 6 (.fvar 4)
              (.pair (.box d (.pair (.fvar 5) (.fvar 6))) (.fvar 2)))))
          (Term.mkLetBox d 5 (.fvar 3)
            (Term.subst lMid 0 (Term.mkLetBox d 6 (.fvar 4)
              (.pair (.box d (.pair (.fvar 5) (.fvar 6))) (.fvar 2)))))
          (.box d (.tensor A (.tensor B C))) :=
        DefEq.subst_letBox_same_single d (HasType.var 3 _)
          ((hasType_mkLetBox_same d (HasType.var 4 _)
            ((HasType.pair (hasType_box_pair d 5 6 (by decide) A B)
              (HasType.var 2 _) (by simp [ctxValid_cons_iff])).perm (perm_swap12_3 _ _ _))
            (by simp [ctxValid_cons_iff])).perm (perm_swap12_3 _ _ _))
          hL_mid.hasType_right (by simp [ctxValid_cons_iff])
      have hp3 : DefEq chip [(5, d, A), (4, 0, .box d B), (2, 0, .box d C)]
          (Term.subst lMid 0 (Term.mkLetBox d 6 (.fvar 4)
            (.pair (.box d (.pair (.fvar 5) (.fvar 6))) (.fvar 2))))
          (Term.mkLetBox d 6 (.fvar 4)
            (Term.subst lMid 0 (.pair (.box d (.pair (.fvar 5) (.fvar 6))) (.fvar 2))))
          (.box d (.tensor A (.tensor B C))) :=
        (DefEq.subst_letBox_same_single d (HasType.var 4 _)
          ((HasType.pair (hasType_box_pair d 5 6 (by decide) A B)
            (HasType.var 2 _) (by simp [ctxValid_cons_iff])).perm (perm_swap12_3 _ _ _))
          hL_mid.hasType_right (by simp [ctxValid_cons_iff])).perm (perm_swap12_3 _ _ _)
      have hred : DefEq chip [(6, d, B), (5, d, A), (2, 0, .box d C)]
          (Term.subst lMid 0 (.pair (.box d (.pair (.fvar 5) (.fvar 6))) (.fvar 2)))
          (Term.mkLetBox d 7 (.fvar 2) (.box d (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 7)))))
          (.box d (.tensor A (.tensor B C))) := by
        have hsub : Term.subst lMid 0 (.pair (.box d (.pair (.fvar 5) (.fvar 6))) (.fvar 2)) =
            Term.mkLetPair 10 11 (.pair (.box d (.pair (.fvar 5) (.fvar 6))) (.fvar 2))
              (Term.mkLetBox d 12 (.fvar 10)
                (Term.mkLetBox d 7 (.fvar 11)
                  (.box d (Term.mkLetPair 14 15 (.fvar 12)
                    (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 7))))))) := by
          simp [lMid, Term.mkLetPair_eq, Term.mkLetBox_eq]
        rw [hsub]
        have hb1 : DefEq chip [(5, d, A), (6, d, B), (2, 0, .box d C)]
            (Term.mkLetPair 10 11 (.pair (.box d (.pair (.fvar 5) (.fvar 6))) (.fvar 2))
              (Term.mkLetBox d 12 (.fvar 10)
                (Term.mkLetBox d 7 (.fvar 11)
                  (.box d (Term.mkLetPair 14 15 (.fvar 12)
                    (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 7))))))))
            (Term.mkLetBox d 12 (.box d (.pair (.fvar 5) (.fvar 6)))
              (Term.mkLetBox d 7 (.fvar 2)
                (.box d (Term.mkLetPair 14 15 (.fvar 12)
                  (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 7)))))))
            (.box d (.tensor A (.tensor B C))) := by
          have h0 := defEq_beta_pair0 (Θ := []) 10 11 (by decide) (by simp)
            (hasType_box_pair d 5 6 (by decide) A B) (HasType.var 2 _)
            (hasType_mkLetBox_same d (HasType.var 10 _)
              ((hasType_mkLetBox_same d (HasType.var 11 _)
                ((hasType_box_assoc_body d 12 7 14 15 (by decide) (by decide) (by decide)
                  (by decide) A B C).perm (perm_swap2 _ _))
                (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
              (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff])
          simpa [Term.mkLetBox_eq, Term.mkLetPair_eq] using h0
        have hb2 : DefEq chip [(5, d, A), (6, d, B), (2, 0, .box d C)]
            (Term.mkLetBox d 12 (.box d (.pair (.fvar 5) (.fvar 6)))
              (Term.mkLetBox d 7 (.fvar 2)
                (.box d (Term.mkLetPair 14 15 (.fvar 12)
                  (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 7)))))))
            (Term.mkLetBox d 7 (.fvar 2)
              (.box d (Term.mkLetPair 14 15 (.pair (.fvar 5) (.fvar 6))
                (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 7))))))
            (.box d (.tensor A (.tensor B C))) := by
          have h0 := DefEq.beta_box d d 12
            (HasType.pair (HasType.var 5 A) (HasType.var 6 B) (by simp [ctxValid_cons_iff]))
            ((hasType_mkLetBox_same d (HasType.var 2 _)
              ((hasType_box_assoc_body d 12 7 14 15 (by decide) (by decide) (by decide)
                (by decide) A B C).perm (perm_swap2 _ _))
              (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
            (by simp [ctxValid_cons_iff])
          simpa [Term.mkLetBox_eq, Term.mkLetPair_eq] using h0
        have hb3 : DefEq chip [(5, d, A), (6, d, B), (2, 0, .box d C)]
            (Term.mkLetBox d 7 (.fvar 2)
              (.box d (Term.mkLetPair 14 15 (.pair (.fvar 5) (.fvar 6))
                (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 7))))))
            (Term.mkLetBox d 7 (.fvar 2)
              (.box d (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 7)))))
            (.box d (.tensor A (.tensor B C))) := by
          have hinner : DefEq chip [(7, d, C), (5, d, A), (6, d, B)]
              (.box d (Term.mkLetPair 14 15 (.pair (.fvar 5) (.fvar 6))
                (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 7)))))
              (.box d (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 7))))
              (.box d (.tensor A (.tensor B C))) := by
            have h0 := DefEq.box_cong d
              (defEq_beta_pair0 (Θ := [(7, 0, C)]) 14 15 (by decide) (by simp)
                (HasType.var 5 A) (HasType.var 6 B)
                (HasType.pair (HasType.var 14 A)
                  (HasType.pair (HasType.var 15 B) (HasType.var 7 C) (by simp [ctxValid_cons_iff]))
                  (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff]))
            simpa using h0.perm (perm_move3_to1 _ _ _)
          have h0 := defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 2 _)) hinner
            (by simp [ctxValid_cons_iff])
          exact h0.perm (perm_move3_to1 _ _ _).symm
        exact (hb1.trans (hb2.trans hb3)).perm (perm_swap12_3 _ _ _)
      exact hf.trans (hp1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 1 _))
        (hp2.trans (defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 3 _))
          (hp3.trans ((defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 4 _)) hred
            (by simp [ctxValid_cons_iff])).perm (perm_swap12_3 _ _ _)))
          (by simp [ctxValid_cons_iff])))
        (by simp [ctxValid_cons_iff])))
    exact hs1.trans (h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
      h2 (by simp [ctxValid_cons_iff])))
  let rMid : Term chip :=
    Term.mkLetPair 10 11 (.fvar 0)
      (Term.mkLetPair 12 13 (.fvar 11)
        (Term.mkLetBox d 15 (.fvar 12)
          (Term.mkLetBox d 16 (.fvar 13)
            (Term.mkLetBox d 14 (.fvar 10)
              (.box d (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 16))))))))
  have hR_mid : DefEq chip [(0, 0, .tensor (.box d A) (.tensor (.box d B) (.box d C)))]
      (Term.subst (syntaxActMuHomTerm chip d) 0
        (syntaxTensorTerm (.fvar 0) (syntaxActMuHomTerm chip d)))
      rMid (.box d (.tensor A (.tensor B C))) := by
    rw [syntaxTensorTerm_alpha (HasType.var 0 (.box d A)) (hasType_syntaxActMuHomTerm d B C)
      (a := 10) (b := 11) (by decide) (by decide)]
    have h1 : DefEq chip [(0, 0, .tensor (.box d A) (.tensor (.box d B) (.box d C)))]
        (Term.subst (syntaxActMuHomTerm chip d) 0
          (Term.mkLetPair 10 11 (.fvar 0)
            (.pair (Term.subst (.fvar 0) 0 (.fvar 10))
              (Term.subst (syntaxActMuHomTerm chip d) 0 (.fvar 11)))))
        (Term.mkLetPair 10 11 (.fvar 0)
          (Term.subst (syntaxActMuHomTerm chip d) 0
            (.pair (.fvar 10) (Term.subst (syntaxActMuHomTerm chip d) 0 (.fvar 11)))))
        (.box d (.tensor A (.tensor B C))) := by
      rw [show Term.subst (chip := chip) (.fvar 0) 0 (.fvar 10) = .fvar 10 by simp]
      exact DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        (HasType.pair (HasType.var 10 _) (hasType_syntaxActMuHomTerm d B C).rename_single
          (by simp [ctxValid_cons_iff]))
        (hasType_syntaxActMuHomTerm d A (.tensor B C)) (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(10, 0, .box d A), (11, 0, .tensor (.box d B) (.box d C))]
        (Term.subst (syntaxActMuHomTerm chip d) 0
          (.pair (.fvar 10) (Term.subst (syntaxActMuHomTerm chip d) 0 (.fvar 11))))
        (Term.mkLetPair 12 13 (.fvar 11)
          (Term.mkLetBox d 15 (.fvar 12)
            (Term.mkLetBox d 16 (.fvar 13)
              (Term.mkLetBox d 14 (.fvar 10)
                (.box d (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 16))))))))
        (.box d (.tensor A (.tensor B C))) := by
      have hsm : Term.subst (syntaxActMuHomTerm chip d) 0 (.fvar 11) =
          Term.mkLetPair 12 13 (.fvar 11)
            (Term.mkLetBox d 15 (.fvar 12)
              (Term.mkLetBox d 16 (.fvar 13) (.box d (.pair (.fvar 15) (.fvar 16))))) := by
        simp [syntaxActMuHomTerm_eq, Term.mkLetPair_eq, Term.mkLetBox_eq]
      rw [hsm]
      have hcp1 : DefEq chip [(10, 0, .box d A), (11, 0, .tensor (.box d B) (.box d C))]
          (.pair (.fvar 10) (Term.mkLetPair 12 13 (.fvar 11)
            (Term.mkLetBox d 15 (.fvar 12)
              (Term.mkLetBox d 16 (.fvar 13) (.box d (.pair (.fvar 15) (.fvar 16)))))))
          (Term.mkLetPair 12 13 (.fvar 11)
            (.pair (.fvar 10) (Term.mkLetBox d 15 (.fvar 12)
              (Term.mkLetBox d 16 (.fvar 13) (.box d (.pair (.fvar 15) (.fvar 16)))))))
          (.tensor (.box d A) (.box d (.tensor B C))) := by
        have h0 := DefEq.comm_pair_pair_r 0 12 13 (by decide)
          (HasType.var 11 (.tensor (.box d B) (.box d C))) (HasType.var 10 (.box d A))
          (hasType_box_pair_mkLetBox d 12 13 15 16 (by decide) (by decide) (by decide) B C)
          (by simp) (by simp) (by simp [ctxValid_cons_iff])
        simpa [shiftCtx_zero] using (h0.perm (perm_swap2 _ _)).symm
      have hcp2 : DefEq chip [(12, 0, .box d B), (13, 0, .box d C), (10, 0, .box d A)]
          (.pair (.fvar 10) (Term.mkLetBox d 15 (.fvar 12)
            (Term.mkLetBox d 16 (.fvar 13) (.box d (.pair (.fvar 15) (.fvar 16))))))
          (Term.mkLetBox d 15 (.fvar 12)
            (.pair (.fvar 10) (Term.mkLetBox d 16 (.fvar 13)
              (.box d (.pair (.fvar 15) (.fvar 16))))))
          (.tensor (.box d A) (.box d (.tensor B C))) := by
        have h0 := DefEq.comm_box_pair_r d d 15 (HasType.var 12 (.box d B))
          (HasType.var 10 (.box d A))
          ((hasType_mkLetBox_same d (HasType.var 13 (.box d C))
            ((hasType_box_pair d 15 16 (by decide) B C).perm (perm_swap2 _ _))
            (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
          (by simp) (by simp [ctxValid_cons_iff])
        simpa [sub_self, shiftCtx_zero] using (h0.perm (perm_swap23 _ _ _)).symm
      have hcp3 : DefEq chip [(15, d, B), (13, 0, .box d C), (10, 0, .box d A)]
          (.pair (.fvar 10) (Term.mkLetBox d 16 (.fvar 13) (.box d (.pair (.fvar 15) (.fvar 16)))))
          (Term.mkLetBox d 16 (.fvar 13) (.pair (.fvar 10) (.box d (.pair (.fvar 15) (.fvar 16)))))
          (.tensor (.box d A) (.box d (.tensor B C))) := by
        have h0 := DefEq.comm_box_pair_r d d 16 (HasType.var 13 (.box d C))
          (HasType.var 10 (.box d A))
          ((hasType_box_pair d 15 16 (by decide) B C).perm (perm_swap2 _ _))
          (by simp) (by simp [ctxValid_cons_iff])
        simpa [sub_self, shiftCtx_zero] using (h0.perm (perm_move3_to1 _ _ _)).symm
      have hcp : DefEq chip [(10, 0, .box d A), (11, 0, .tensor (.box d B) (.box d C))]
          (.pair (.fvar 10) (Term.mkLetPair 12 13 (.fvar 11)
            (Term.mkLetBox d 15 (.fvar 12)
              (Term.mkLetBox d 16 (.fvar 13) (.box d (.pair (.fvar 15) (.fvar 16)))))))
          (Term.mkLetPair 12 13 (.fvar 11)
            (Term.mkLetBox d 15 (.fvar 12)
              (Term.mkLetBox d 16 (.fvar 13)
                (.pair (.fvar 10) (.box d (.pair (.fvar 15) (.fvar 16)))))))
          (.tensor (.box d A) (.box d (.tensor B C))) :=
        hcp1.trans ((defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 11 _))
          (hcp2.trans (defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 12 _))
            hcp3 (by simp [ctxValid_cons_iff])))
              (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
      have hf : DefEq chip [(10, 0, .box d A), (11, 0, .tensor (.box d B) (.box d C))]
          (Term.subst (syntaxActMuHomTerm chip d) 0
            (.pair (.fvar 10) (Term.mkLetPair 12 13 (.fvar 11)
              (Term.mkLetBox d 15 (.fvar 12)
                (Term.mkLetBox d 16 (.fvar 13) (.box d (.pair (.fvar 15) (.fvar 16))))))))
          (Term.subst (syntaxActMuHomTerm chip d) 0
            (Term.mkLetPair 12 13 (.fvar 11)
              (Term.mkLetBox d 15 (.fvar 12)
                (Term.mkLetBox d 16 (.fvar 13)
                  (.pair (.fvar 10) (.box d (.pair (.fvar 15) (.fvar 16))))))))
          (.box d (.tensor A (.tensor B C))) := by
        simpa [shiftCtx_zero] using
          DefEq.functionality hcp (hasType_syntaxActMuHomTerm d A (.tensor B C))
            (by simp [ctxValid_cons_iff])
      have hp1 : DefEq chip [(10, 0, .box d A), (11, 0, .tensor (.box d B) (.box d C))]
          (Term.subst (syntaxActMuHomTerm chip d) 0
            (Term.mkLetPair 12 13 (.fvar 11)
              (Term.mkLetBox d 15 (.fvar 12)
                (Term.mkLetBox d 16 (.fvar 13)
                  (.pair (.fvar 10) (.box d (.pair (.fvar 15) (.fvar 16))))))))
          (Term.mkLetPair 12 13 (.fvar 11)
            (Term.subst (syntaxActMuHomTerm chip d) 0
              (Term.mkLetBox d 15 (.fvar 12)
                (Term.mkLetBox d 16 (.fvar 13)
                  (.pair (.fvar 10) (.box d (.pair (.fvar 15) (.fvar 16))))))))
          (.box d (.tensor A (.tensor B C))) :=
        (DefEq.subst_letPair_single 0 (by decide) (HasType.var 11 _)
          (hasType_mkLetBox_same d (HasType.var 12 _)
            ((hasType_mkLetBox_same d (HasType.var 13 _)
              ((HasType.pair (HasType.var 10 _) (hasType_box_pair d 15 16 (by decide) B C)
                (by simp [ctxValid_cons_iff])).perm (perm_move3_to1 _ _ _))
              (by simp [ctxValid_cons_iff])).perm (perm_move3_to1 _ _ _))
            (by simp [ctxValid_cons_iff]))
          (hasType_syntaxActMuHomTerm d A (.tensor B C))
            (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)
      have hp2 : DefEq chip [(12, 0, .box d B), (13, 0, .box d C), (10, 0, .box d A)]
          (Term.subst (syntaxActMuHomTerm chip d) 0
            (Term.mkLetBox d 15 (.fvar 12)
              (Term.mkLetBox d 16 (.fvar 13)
                (.pair (.fvar 10) (.box d (.pair (.fvar 15) (.fvar 16)))))))
          (Term.mkLetBox d 15 (.fvar 12)
            (Term.subst (syntaxActMuHomTerm chip d) 0
              (Term.mkLetBox d 16 (.fvar 13)
                (.pair (.fvar 10) (.box d (.pair (.fvar 15) (.fvar 16)))))))
          (.box d (.tensor A (.tensor B C))) :=
        DefEq.subst_letBox_same_single d (HasType.var 12 _)
          ((hasType_mkLetBox_same d (HasType.var 13 _)
            ((HasType.pair (HasType.var 10 _) (hasType_box_pair d 15 16 (by decide) B C)
              (by simp [ctxValid_cons_iff])).perm (perm_move3_to1 _ _ _))
            (by simp [ctxValid_cons_iff])).perm (perm_move3_to1 _ _ _))
          (hasType_syntaxActMuHomTerm d A (.tensor B C)) (by simp [ctxValid_cons_iff])
      have hp3 : DefEq chip [(15, d, B), (13, 0, .box d C), (10, 0, .box d A)]
          (Term.subst (syntaxActMuHomTerm chip d) 0
            (Term.mkLetBox d 16 (.fvar 13)
              (.pair (.fvar 10) (.box d (.pair (.fvar 15) (.fvar 16))))))
          (Term.mkLetBox d 16 (.fvar 13)
            (Term.subst (syntaxActMuHomTerm chip d) 0
              (.pair (.fvar 10) (.box d (.pair (.fvar 15) (.fvar 16))))))
          (.box d (.tensor A (.tensor B C))) :=
        (DefEq.subst_letBox_same_single d (HasType.var 13 _)
          ((HasType.pair (HasType.var 10 _) (hasType_box_pair d 15 16 (by decide) B C)
            (by simp [ctxValid_cons_iff])).perm (perm_move3_to1 _ _ _))
          (hasType_syntaxActMuHomTerm d A (.tensor B C))
          (by simp [ctxValid_cons_iff])).perm (perm_move3_to1 _ _ _)
      have hred : DefEq chip [(16, d, C), (15, d, B), (10, 0, .box d A)]
          (Term.subst (syntaxActMuHomTerm chip d) 0
            (.pair (.fvar 10) (.box d (.pair (.fvar 15) (.fvar 16)))))
          (Term.mkLetBox d 14 (.fvar 10) (.box d (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 16)))))
          (.box d (.tensor A (.tensor B C))) := by
        rw [syntaxActMuHomTerm_alpha d 17 18 14 19 (by decide) (by decide) (by decide)]
        have hsub : Term.subst (chip := chip)
            (Term.mkLetPair 17 18 (.fvar 0)
              (Term.mkLetBox d 14 (.fvar 17)
                (Term.mkLetBox d 19 (.fvar 18) (.box d (.pair (.fvar 14) (.fvar 19))))))
            0 (.pair (.fvar 10) (.box d (.pair (.fvar 15) (.fvar 16)))) =
            Term.mkLetPair 17 18 (.pair (.fvar 10) (.box d (.pair (.fvar 15) (.fvar 16))))
              (Term.mkLetBox d 14 (.fvar 17)
                (Term.mkLetBox d 19 (.fvar 18) (.box d (.pair (.fvar 14) (.fvar 19))))) := by
          simp [Term.mkLetPair_eq, Term.mkLetBox_eq]
        rw [hsub]
        have hb1 : DefEq chip [(10, 0, .box d A), (15, d, B), (16, d, C)]
            (Term.mkLetPair 17 18 (.pair (.fvar 10) (.box d (.pair (.fvar 15) (.fvar 16))))
              (Term.mkLetBox d 14 (.fvar 17)
                (Term.mkLetBox d 19 (.fvar 18) (.box d (.pair (.fvar 14) (.fvar 19))))))
            (Term.mkLetBox d 14 (.fvar 10)
              (Term.mkLetBox d 19 (.box d (.pair (.fvar 15) (.fvar 16)))
                (.box d (.pair (.fvar 14) (.fvar 19)))))
            (.box d (.tensor A (.tensor B C))) := by
          have h0 := defEq_beta_pair0 (Θ := []) 17 18 (by decide) (by simp)
            (HasType.var 10 _) (hasType_box_pair d 15 16 (by decide) B C)
            (hasType_box_pair_mkLetBox d 17 18 14 19 (by decide) (by decide) (by decide) A
              (.tensor B C))
            (by simp [ctxValid_cons_iff])
          simpa [Term.mkLetBox_eq] using h0
        have hb2 : DefEq chip [(14, d, A), (15, d, B), (16, d, C)]
            (Term.mkLetBox d 19 (.box d (.pair (.fvar 15) (.fvar 16)))
              (.box d (.pair (.fvar 14) (.fvar 19))))
            (.box d (.pair (.fvar 14) (.pair (.fvar 15) (.fvar 16))))
            (.box d (.tensor A (.tensor B C))) := by
          have h0 := DefEq.beta_box d d 19
            (HasType.pair (HasType.var 15 B) (HasType.var 16 C) (by simp [ctxValid_cons_iff]))
            ((hasType_box_pair d 14 19 (by decide) A (.tensor B C)).perm (perm_swap2 _ _))
            (by simp [ctxValid_cons_iff])
          simpa using h0.perm (perm_move3_to1 _ _ _)
        have h12 := hb1.trans (defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 10 _)) hb2
          (by simp [ctxValid_cons_iff]))
        exact h12.perm ((perm_move3_to1 _ _ _).trans (perm_swap23 _ _ _))
      exact hf.trans (hp1.trans ((defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 11 _))
        (hp2.trans (defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 12 _))
          (hp3.trans ((defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 13 _)) hred
            (by simp [ctxValid_cons_iff])).perm (perm_swap12_3 _ _ _)))
          (by simp [ctxValid_cons_iff])))
        (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)))
    exact h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _)) h2
      (by simp [ctxValid_cons_iff]))
  have hRHS : DefEq chip [(0, 0, .tensor (.tensor (.box d A) (.box d B)) (.box d C))]
      (Term.subst (Term.subst (syntaxActMuHomTerm chip d) 0
        (syntaxTensorTerm (.fvar 0) (syntaxActMuHomTerm chip d)))
        0 (syntaxAssocHomTerm chip))
      canon (.box d (.tensor A (.tensor B C))) := by
    have hs1 := DefEq.subst_single
      (hasType_syntaxAssocHomTerm (.box d A) (.box d B) (.box d C)) hR_mid
    have h1 : DefEq chip [(0, 0, .tensor (.tensor (.box d A) (.box d B)) (.box d C))]
        (Term.subst rMid 0 (syntaxAssocHomTerm chip))
        (Term.mkLetPair 1 2 (.fvar 0)
          (Term.subst rMid 0
            (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))))))
        (.box d (.tensor A (.tensor B C))) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        (hasType_mkLetPair0 (by decide) (HasType.var 1 _)
          (HasType.pair (HasType.var 3 _)
            (HasType.pair (HasType.var 4 _) (HasType.var 2 _) (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff]))
        hR_mid.hasType_right (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(1, 0, .tensor (.box d A) (.box d B)), (2, 0, .box d C)]
        (Term.subst rMid 0
          (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))))
        (Term.mkLetPair 3 4 (.fvar 1)
          (Term.subst rMid 0 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))))
        (.box d (.tensor A (.tensor B C))) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 1 _)
        (HasType.pair (HasType.var 3 _)
          (HasType.pair (HasType.var 4 _) (HasType.var 2 _) (by simp [ctxValid_cons_iff]))
          (by simp [ctxValid_cons_iff]))
        hR_mid.hasType_right (by simp [ctxValid_cons_iff])
    have h3 : DefEq chip [(3, 0, .box d A), (4, 0, .box d B), (2, 0, .box d C)]
        (Term.subst rMid 0 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))))
        (Term.mkLetBox d 5 (.fvar 3)
          (Term.mkLetBox d 6 (.fvar 4)
            (Term.mkLetBox d 7 (.fvar 2)
              (.box d (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 7)))))))
        (.box d (.tensor A (.tensor B C))) := by
      have hsub : Term.subst rMid 0 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))) =
          Term.mkLetPair 10 11 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))
            (Term.mkLetPair 12 13 (.fvar 11)
              (Term.mkLetBox d 6 (.fvar 12)
                (Term.mkLetBox d 7 (.fvar 13)
                  (Term.mkLetBox d 5 (.fvar 10)
                    (.box d (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 7)))))))) := by
        simp [rMid, Term.mkLetPair_eq, Term.mkLetBox_eq]
      rw [hsub]
      have hb1 : DefEq chip [(3, 0, .box d A), (4, 0, .box d B), (2, 0, .box d C)]
          (Term.mkLetPair 10 11 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))
            (Term.mkLetPair 12 13 (.fvar 11)
              (Term.mkLetBox d 6 (.fvar 12)
                (Term.mkLetBox d 7 (.fvar 13)
                  (Term.mkLetBox d 5 (.fvar 10)
                    (.box d (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 7)))))))))
          (Term.mkLetPair 12 13 (.pair (.fvar 4) (.fvar 2))
            (Term.mkLetBox d 6 (.fvar 12)
              (Term.mkLetBox d 7 (.fvar 13)
                (Term.mkLetBox d 5 (.fvar 3)
                  (.box d (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 7))))))))
          (.box d (.tensor A (.tensor B C))) := by
        have h0 := defEq_beta_pair0 (Θ := []) 10 11 (by decide) (by simp)
          (HasType.var 3 _)
          (HasType.pair (HasType.var 4 _) (HasType.var 2 _) (by simp [ctxValid_cons_iff]))
          ((hasType_mkLetPair0 (by decide) (HasType.var 11 _)
            (hasType_mkLetBox_same d (HasType.var 12 _)
              ((hasType_mkLetBox_same d (HasType.var 13 _)
                ((hasType_mkLetBox_same d (HasType.var 10 _)
                  (hasType_box_triple d 5 6 7 (by decide) (by decide) (by decide) A B C)
                  (by simp [ctxValid_cons_iff])).perm (perm_move3_to1 _ _ _))
                (by simp [ctxValid_cons_iff])).perm (perm_move3_to1 _ _ _))
              (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
          (by simp [ctxValid_cons_iff])
        simpa [Term.mkLetPair_eq, Term.mkLetBox_eq] using h0
      have hb2 : DefEq chip [(3, 0, .box d A), (4, 0, .box d B), (2, 0, .box d C)]
          (Term.mkLetPair 12 13 (.pair (.fvar 4) (.fvar 2))
            (Term.mkLetBox d 6 (.fvar 12)
              (Term.mkLetBox d 7 (.fvar 13)
                (Term.mkLetBox d 5 (.fvar 3)
                  (.box d (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 7))))))))
          (Term.mkLetBox d 6 (.fvar 4)
            (Term.mkLetBox d 7 (.fvar 2)
              (Term.mkLetBox d 5 (.fvar 3)
                (.box d (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 7)))))))
          (.box d (.tensor A (.tensor B C))) := by
        have h0 := defEq_beta_pair0 (Θ := [(3, 0, .box d A)]) 12 13 (by decide) (by simp)
          (HasType.var 4 _) (HasType.var 2 _)
          (hasType_mkLetBox_same d (HasType.var 12 _)
            ((hasType_mkLetBox_same d (HasType.var 13 _)
              ((hasType_mkLetBox_same d (HasType.var 3 _)
                (hasType_box_triple d 5 6 7 (by decide) (by decide) (by decide) A B C)
                (by simp [ctxValid_cons_iff])).perm (perm_move3_to1 _ _ _))
              (by simp [ctxValid_cons_iff])).perm (perm_move3_to1 _ _ _))
            (by simp [ctxValid_cons_iff]))
          (by simp [ctxValid_cons_iff])
        simpa [Term.mkLetBox_eq] using h0.perm (perm_move3_to1 _ _ _)
      have hsw1 : DefEq chip [(6, d, B), (2, 0, .box d C), (3, 0, .box d A)]
          (Term.mkLetBox d 7 (.fvar 2)
            (Term.mkLetBox d 5 (.fvar 3) (.box d (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 7))))))
          (Term.mkLetBox d 5 (.fvar 3)
            (Term.mkLetBox d 7 (.fvar 2) (.box d (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 7))))))
          (.box d (.tensor A (.tensor B C))) := by
        have h0 := DefEq.comm_box_letBox_r d d d d 5 7 (HasType.var 3 _) (HasType.var 2 _)
          ((hasType_box_triple d 5 6 7 (by decide) (by decide) (by decide) A B C).perm
            (perm_swap23 _ _ _))
          (by simp) (by simp) (by simp [ctxValid_cons_iff])
        simpa [sub_self, shiftCtx_zero] using
          (h0.perm ((perm_move3_to1 _ _ _).trans (perm_swap23 _ _ _))).symm
      have hsw2 : DefEq chip [(3, 0, .box d A), (4, 0, .box d B), (2, 0, .box d C)]
          (Term.mkLetBox d 6 (.fvar 4)
            (Term.mkLetBox d 5 (.fvar 3)
              (Term.mkLetBox d 7 (.fvar 2)
                (.box d (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 7)))))))
          (Term.mkLetBox d 5 (.fvar 3)
            (Term.mkLetBox d 6 (.fvar 4)
              (Term.mkLetBox d 7 (.fvar 2)
                (.box d (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 7)))))))
          (.box d (.tensor A (.tensor B C))) := by
        have h0 := DefEq.comm_box_letBox_r d d d d 5 6 (HasType.var 3 _) (HasType.var 4 _)
          ((hasType_mkLetBox_same d (HasType.var 2 _)
            ((hasType_box_triple d 5 6 7 (by decide) (by decide) (by decide) A B C).perm
              (perm_move3_to1 _ _ _))
            (by simp [ctxValid_cons_iff])).perm (perm_move3_to1 _ _ _).symm)
          (by simp) (by simp) (by simp [ctxValid_cons_iff])
        simpa [sub_self, shiftCtx_zero] using h0.symm
      have hsw1' : DefEq chip [(3, 0, .box d A), (4, 0, .box d B), (2, 0, .box d C)]
          (Term.mkLetBox d 6 (.fvar 4)
            (Term.mkLetBox d 7 (.fvar 2)
              (Term.mkLetBox d 5 (.fvar 3)
                (.box d (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 7)))))))
          (Term.mkLetBox d 6 (.fvar 4)
            (Term.mkLetBox d 5 (.fvar 3)
              (Term.mkLetBox d 7 (.fvar 2)
                (.box d (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 7)))))))
          (.box d (.tensor A (.tensor B C))) :=
        (defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 4 _)) hsw1
          (by simp [ctxValid_cons_iff])).perm (perm_move3_to1 _ _ _)
      exact hb1.trans (hb2.trans (hsw1'.trans hsw2))
    exact hs1.trans (h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
      (h2.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 1 _)) h3
        (by simp [ctxValid_cons_iff]))) (by simp [ctxValid_cons_iff])))
  exact hLHS.trans hRHS.symm

/-! ### Left and right unitality for `syntaxAct chip d` -/

lemma syntaxAct_left_unitality (d : ℤ) (A : Ty chip) :
    syntaxLeftUnitorHom (.box d A) =
      SyntaxHom.comp (syntaxTensorHom (syntaxActEpsHom chip d) (SyntaxHom.id (.box d A)))
        (SyntaxHom.comp (syntaxActMuHom d .unit A) (syntaxActMap d (syntaxLeftUnitorHom A))) := by
  symm
  apply SyntaxHom.sound
  have hmid : DefEq chip [(0, 0, .tensor (.box d .unit) (.box d A))]
      (Term.subst (syntaxActMapTerm d (syntaxLeftUnitorHomTerm chip)) 0
        (syntaxActMuHomTerm chip d))
      (Term.mkLetPair 5 6 (.fvar 0)
        (Term.mkLetBox d 7 (.fvar 5)
          (Term.mkLetBox d 8 (.fvar 6) (.box d (.letUnit (.fvar 7) (.fvar 8))))))
      (.box d A) := by
    rw [syntaxActMuHomTerm_alpha d 5 6 7 8 (by decide) (by decide) (by decide)]
    have h1 : DefEq chip [(0, 0, .tensor (.box d .unit) (.box d A))]
        (Term.subst (syntaxActMapTerm d (syntaxLeftUnitorHomTerm chip)) 0
          (Term.mkLetPair 5 6 (.fvar 0)
            (Term.mkLetBox d 7 (.fvar 5)
              (Term.mkLetBox d 8 (.fvar 6) (.box d (.pair (.fvar 7) (.fvar 8)))))))
        (Term.mkLetPair 5 6 (.fvar 0)
          (Term.subst (syntaxActMapTerm d (syntaxLeftUnitorHomTerm chip)) 0
            (Term.mkLetBox d 7 (.fvar 5)
              (Term.mkLetBox d 8 (.fvar 6) (.box d (.pair (.fvar 7) (.fvar 8)))))))
        (.box d A) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        (hasType_box_pair_mkLetBox d 5 6 7 8 (by decide) (by decide) (by decide) .unit A)
        (hasType_syntaxActMapTerm d (hasType_syntaxLeftUnitorHomTerm A))
          (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(5, 0, .box d .unit), (6, 0, .box d A)]
        (Term.subst (syntaxActMapTerm d (syntaxLeftUnitorHomTerm chip)) 0
          (Term.mkLetBox d 7 (.fvar 5)
            (Term.mkLetBox d 8 (.fvar 6) (.box d (.pair (.fvar 7) (.fvar 8))))))
        (Term.mkLetBox d 7 (.fvar 5)
          (Term.subst (syntaxActMapTerm d (syntaxLeftUnitorHomTerm chip)) 0
            (Term.mkLetBox d 8 (.fvar 6) (.box d (.pair (.fvar 7) (.fvar 8))))))
        (.box d A) :=
      DefEq.subst_letBox_same_single d (HasType.var 5 _)
        ((hasType_mkLetBox_same d (HasType.var 6 _)
          ((hasType_box_pair d 7 8 (by decide) .unit A).perm (perm_swap2 _ _))
          (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
        (hasType_syntaxActMapTerm d (hasType_syntaxLeftUnitorHomTerm A))
          (by simp [ctxValid_cons_iff])
    have h3 : DefEq chip [(7, d, .unit), (6, 0, .box d A)]
        (Term.subst (syntaxActMapTerm d (syntaxLeftUnitorHomTerm chip)) 0
          (Term.mkLetBox d 8 (.fvar 6) (.box d (.pair (.fvar 7) (.fvar 8)))))
        (Term.mkLetBox d 8 (.fvar 6)
          (Term.subst (syntaxActMapTerm d (syntaxLeftUnitorHomTerm chip)) 0
            (.box d (.pair (.fvar 7) (.fvar 8)))))
        (.box d A) :=
      (DefEq.subst_letBox_same_single d (HasType.var 6 _)
        ((hasType_box_pair d 7 8 (by decide) .unit A).perm (perm_swap2 _ _))
        (hasType_syntaxActMapTerm d (hasType_syntaxLeftUnitorHomTerm A))
        (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)
    have h4 : DefEq chip [(8, d, A), (7, d, .unit)]
        (Term.subst (syntaxActMapTerm d (syntaxLeftUnitorHomTerm chip)) 0
          (.box d (.pair (.fvar 7) (.fvar 8))))
        (.box d (.letUnit (.fvar 7) (.fvar 8))) (.box d A) := by
      have ha : syntaxActMapTerm d (syntaxLeftUnitorHomTerm chip) =
          Term.mkLetBox d 9 (.fvar 0)
            (.box d (Term.mkLetPair 10 11 (.fvar 9) (.letUnit (.fvar 10) (.fvar 11)))) := by
        simp [syntaxActMapTerm_eq, syntaxLeftUnitorHomTerm_eq, Term.mkLetBox_eq, Term.mkLetPair_eq]
      rw [ha]
      have hsub : Term.subst (chip := chip)
          (Term.mkLetBox d 9 (.fvar 0)
            (.box d (Term.mkLetPair 10 11 (.fvar 9) (.letUnit (.fvar 10) (.fvar 11)))))
          0 (.box d (.pair (.fvar 7) (.fvar 8))) =
          Term.mkLetBox d 9 (.box d (.pair (.fvar 7) (.fvar 8)))
            (.box d (Term.mkLetPair 10 11 (.fvar 9) (.letUnit (.fvar 10) (.fvar 11)))) := by
        simp [Term.mkLetBox_eq, Term.mkLetPair_eq]
      rw [hsub]
      have hb1 : DefEq chip [(7, d, .unit), (8, d, A)]
          (Term.mkLetBox d 9 (.box d (.pair (.fvar 7) (.fvar 8)))
            (.box d (Term.mkLetPair 10 11 (.fvar 9) (.letUnit (.fvar 10) (.fvar 11)))))
          (.box d (Term.mkLetPair 10 11 (.pair (.fvar 7) (.fvar 8))
            (.letUnit (.fvar 10) (.fvar 11)))) (.box d A) := by
        have h0 := DefEq.beta_box d d 9
          (HasType.pair (HasType.var 7 .unit) (HasType.var 8 A) (by simp [ctxValid_cons_iff]))
          (hasType_box_single d (hasType_mkLetPair0 (by decide) (HasType.var 9 _)
            (hasType_letUnit0 (HasType.var 10 .unit) (HasType.var 11 A)
              (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff])))
          (by simp [ctxValid_cons_iff])
        simpa [Term.mkLetPair_eq] using h0
      have hb2 : DefEq chip [(7, d, .unit), (8, d, A)]
          (.box d (Term.mkLetPair 10 11 (.pair (.fvar 7) (.fvar 8))
            (.letUnit (.fvar 10) (.fvar 11))))
          (.box d (.letUnit (.fvar 7) (.fvar 8))) (.box d A) := by
        have h0 := DefEq.box_cong d
          (defEq_beta_pair0 (Θ := []) 10 11 (by decide) (by simp)
          (HasType.var 7 .unit) (HasType.var 8 A)
          (hasType_letUnit0 (HasType.var 10 .unit) (HasType.var 11 A) (by simp [ctxValid_cons_iff]))
          (by simp [ctxValid_cons_iff]))
        simpa using h0
      exact (hb1.trans hb2).perm (perm_swap2 _ _)
    exact h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
      (h2.trans (defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 5 _))
        (h3.trans ((defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 6 _)) h4
          (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)))
        (by simp [ctxValid_cons_iff])))
      (by simp [ctxValid_cons_iff]))
  let midT : Term chip :=
    Term.mkLetPair 5 6 (.fvar 0)
      (Term.mkLetBox d 7 (.fvar 5)
        (Term.mkLetBox d 8 (.fvar 6) (.box d (.letUnit (.fvar 7) (.fvar 8)))))
  have hs1 := DefEq.subst_single
    (hasType_syntaxTensorTerm (hasType_syntaxActEpsHomTerm d) (HasType.var 0 (.box d A))) hmid
  have h1 : DefEq chip [(0, 0, .tensor .unit (.box d A))]
      (Term.subst midT 0 (syntaxTensorTerm (syntaxActEpsHomTerm chip d) (.fvar 0)))
      (Term.mkLetPair 1 2 (.fvar 0)
        (Term.subst midT 0 (.pair (.letUnit (.fvar 1) (.box d .unit)) (.fvar 2)))) (.box d A) := by
    have h0 := DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
      (HasType.pair ((hasType_syntaxActEpsHomTerm d).rename_single (y := 1)) (HasType.var 2 _)
        (by simp [ctxValid_cons_iff])) hmid.hasType_right (by simp [ctxValid_cons_iff])
    simpa [syntaxTensorTerm_eq, syntaxActEpsHomTerm_eq] using h0
  have h2 : DefEq chip [(1, 0, .unit), (2, 0, .box d A)]
      (Term.subst midT 0 (.pair (.letUnit (.fvar 1) (.box d .unit)) (.fvar 2)))
      (.letUnit (.fvar 1) (.fvar 2)) (.box d A) := by
    have hcu : DefEq chip [(1, 0, .unit), (2, 0, .box d A)]
        (.pair (.letUnit (.fvar 1) (.box d .unit)) (.fvar 2))
        (.letUnit (.fvar 1) (.pair (.box d .unit) (.fvar 2)))
        (.tensor (.box d .unit) (.box d A)) := by
      have h0 := DefEq.comm_unit_pair_l 0 (HasType.var 1 .unit) (HasType.box d HasType.unit)
        (HasType.var 2 (.box d A)) (by simp [ctxValid_cons_iff])
      simpa [shiftCtx_zero] using h0.symm
    have hf : DefEq chip [(1, 0, .unit), (2, 0, .box d A)]
        (Term.subst midT 0 (.pair (.letUnit (.fvar 1) (.box d .unit)) (.fvar 2)))
        (Term.subst midT 0 (.letUnit (.fvar 1) (.pair (.box d .unit) (.fvar 2)))) (.box d A) := by
      simpa [shiftCtx_zero] using DefEq.functionality hcu hmid.hasType_right
        (by simp [ctxValid_cons_iff])
    have hp : DefEq chip [(1, 0, .unit), (2, 0, .box d A)]
        (Term.subst midT 0 (.letUnit (.fvar 1) (.pair (.box d .unit) (.fvar 2))))
        (.letUnit (.fvar 1) (Term.subst midT 0 (.pair (.box d .unit) (.fvar 2)))) (.box d A) :=
      DefEq.subst_letUnit_single 0 (HasType.var 1 .unit)
        (HasType.pair (HasType.box d HasType.unit) (HasType.var 2 _) (by simp [ctxValid_cons_iff]))
        hmid.hasType_right (by simp [ctxValid_cons_iff])
    have hred : DefEq chip [(2, 0, .box d A)]
        (Term.subst midT 0 (.pair (.box d .unit) (.fvar 2))) (.fvar 2) (.box d A) := by
      have hsub : Term.subst midT 0 (.pair (.box d .unit) (.fvar 2)) =
          Term.mkLetPair 5 6 (.pair (.box d .unit) (.fvar 2))
            (Term.mkLetBox d 7 (.fvar 5)
              (Term.mkLetBox d 8 (.fvar 6) (.box d (.letUnit (.fvar 7) (.fvar 8))))) := by
        simp [midT, Term.mkLetPair_eq, Term.mkLetBox_eq]
      rw [hsub]
      have hb1 : DefEq chip [(2, 0, .box d A)]
          (Term.mkLetPair 5 6 (.pair (.box d .unit) (.fvar 2))
            (Term.mkLetBox d 7 (.fvar 5)
              (Term.mkLetBox d 8 (.fvar 6) (.box d (.letUnit (.fvar 7) (.fvar 8))))))
          (Term.mkLetBox d 7 (.box d .unit)
            (Term.mkLetBox d 8 (.fvar 2) (.box d (.letUnit (.fvar 7) (.fvar 8))))) (.box d A) := by
        have h0 := defEq_beta_pair0 (Θ := []) 5 6 (by decide) (by simp)
          (HasType.box d HasType.unit) (HasType.var 2 _)
          (hasType_mkLetBox_same d (HasType.var 5 _)
            ((hasType_mkLetBox_same d (HasType.var 6 _)
              ((hasType_box_letUnit_vars d 7 8 (by decide) A).perm (perm_swap2 _ _))
              (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
            (by simp [ctxValid_cons_iff]))
          (by simp [ctxValid_cons_iff])
        simpa [Term.mkLetBox_eq] using h0
      have hb2 : DefEq chip [(2, 0, .box d A)]
          (Term.mkLetBox d 7 (.box d .unit)
            (Term.mkLetBox d 8 (.fvar 2) (.box d (.letUnit (.fvar 7) (.fvar 8)))))
          (Term.mkLetBox d 8 (.fvar 2) (.box d (.letUnit .unit (.fvar 8)))) (.box d A) := by
        have h0 := DefEq.beta_box d d 7 HasType.unit
          ((hasType_mkLetBox_same d (HasType.var 2 _)
            ((hasType_box_letUnit_vars d 7 8 (by decide) A).perm (perm_swap2 _ _))
            (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
          (by simp [ctxValid_cons_iff])
        simpa [Term.mkLetBox_eq] using h0
      have hb3 : DefEq chip [(2, 0, .box d A)]
          (Term.mkLetBox d 8 (.fvar 2) (.box d (.letUnit .unit (.fvar 8))))
          (Term.mkLetBox d 8 (.fvar 2) (.box d (.fvar 8))) (.box d A) :=
        defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 2 _))
          (defEq_box_single d (DefEq.beta_unit (HasType.var 8 A))) (by simp [ctxValid_cons_iff])
      exact hb1.trans (hb2.trans (hb3.trans (DefEq.eta_box_mk d 8 (HasType.var 2 _))))
    exact hf.trans (hp.trans (DefEq.letUnit_cong 0 (DefEq.refl (HasType.var 1 .unit)) hred
      (by simp [ctxValid_cons_iff])))
  exact hs1.trans (h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
    h2 (by simp [ctxValid_cons_iff])))

lemma syntaxAct_right_unitality (d : ℤ) (A : Ty chip) :
    syntaxRightUnitorHom (.box d A) =
      SyntaxHom.comp (syntaxTensorHom (SyntaxHom.id (.box d A)) (syntaxActEpsHom chip d))
        (SyntaxHom.comp (syntaxActMuHom d A .unit) (syntaxActMap d (syntaxRightUnitorHom A))) := by
  have hbraid_unitor : ∀ X : Ty chip,
      SyntaxHom.comp (syntaxBraidingHom X .unit) (syntaxLeftUnitorHom X) =
        syntaxRightUnitorHom X := fun X ↦ by
    apply SyntaxHom.sound
    have h1 : DefEq chip [(0, 0, .tensor X .unit)]
        (Term.subst (syntaxLeftUnitorHomTerm chip) 0 (syntaxBraidingTerm chip))
        (Term.mkLetPair 1 2 (.fvar 0)
          (Term.subst (syntaxLeftUnitorHomTerm chip) 0 (.pair (.fvar 2) (.fvar 1)))) X :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        ((HasType.pair (HasType.var 2 .unit) (HasType.var 1 X) (by simp [ctxValid_cons_iff])).perm
          (perm_swap2 _ _))
        (hasType_syntaxLeftUnitorHomTerm X) (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(1, 0, X), (2, 0, .unit)]
        (Term.subst (syntaxLeftUnitorHomTerm chip) 0 (.pair (.fvar 2) (.fvar 1)))
        (.letUnit (.fvar 2) (.fvar 1)) X := by
      rw [syntaxLeftUnitorHomTerm_alpha 3 4 (by decide)]
      have hsub : Term.subst (chip := chip)
          (Term.mkLetPair 3 4 (.fvar 0) (.letUnit (.fvar 3) (.fvar 4))) 0
          (.pair (.fvar 2) (.fvar 1)) =
          Term.mkLetPair 3 4 (.pair (.fvar 2) (.fvar 1)) (.letUnit (.fvar 3) (.fvar 4)) := by
        simp [Term.mkLetPair_eq]
      rw [hsub]
      have hb := (defEq_beta_pair0 (Θ := []) 3 4 (by decide) (by simp)
        (HasType.var 2 .unit) (HasType.var 1 X)
        (hasType_letUnit0 (HasType.var 3 .unit) (HasType.var 4 X) (by simp [ctxValid_cons_iff]))
        (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)
      simpa using hb
    exact h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _)) h2
      (by simp [ctxValid_cons_iff]))
  calc syntaxRightUnitorHom (.box d A)
      = SyntaxHom.comp (syntaxBraidingHom (.box d A) .unit) (syntaxLeftUnitorHom (.box d A)) :=
        (hbraid_unitor (.box d A)).symm
    _ = SyntaxHom.comp (syntaxBraidingHom (.box d A) .unit)
          (SyntaxHom.comp (syntaxTensorHom (syntaxActEpsHom chip d) (SyntaxHom.id (.box d A)))
            (SyntaxHom.comp (syntaxActMuHom d .unit A)
              (syntaxActMap d (syntaxLeftUnitorHom A)))) := by
        rw [syntaxAct_left_unitality d A]
    _ = SyntaxHom.comp (syntaxTensorHom (SyntaxHom.id (.box d A)) (syntaxActEpsHom chip d))
          (SyntaxHom.comp
            (SyntaxHom.comp (syntaxBraidingHom (.box d A) (.box d .unit))
              (syntaxActMuHom d .unit A))
            (syntaxActMap d (syntaxLeftUnitorHom A))) := by
        rw [← SyntaxHom.comp_assoc (syntaxBraidingHom (.box d A) .unit),
          ← syntaxBraiding_naturality_right (.box d A) (syntaxActEpsHom chip d)]
        simp only [SyntaxHom.comp_assoc]
    _ = SyntaxHom.comp (syntaxTensorHom (SyntaxHom.id (.box d A)) (syntaxActEpsHom chip d))
          (SyntaxHom.comp (syntaxActMuHom d A .unit)
            (syntaxActMap d (SyntaxHom.comp (syntaxBraidingHom A .unit)
              (syntaxLeftUnitorHom A)))) := by
        rw [← syntaxActBraided_law d A .unit, SyntaxHom.comp_assoc, ← syntaxActMap_comp]
    _ = SyntaxHom.comp (syntaxTensorHom (SyntaxHom.id (.box d A)) (syntaxActEpsHom chip d))
          (SyntaxHom.comp (syntaxActMuHom d A .unit)
            (syntaxActMap d (syntaxRightUnitorHom A))) := by
        rw [hbraid_unitor A]

/-! ### Strong braided monoidal instances for `syntaxAct chip d` -/

/-- Core strong monoidal structure on `syntaxAct chip d` (`main.tex:515-529`). -/
@[expose] def syntaxActCoreMon (chip : QuantumChip.{u}) (d : ℤ) :
    (syntaxAct chip d).CoreMonoidal where
  εIso :=
    { hom := syntaxActEpsHom chip d
      inv := syntaxActEpsInv chip d
      hom_inv_id := syntaxActEps_hom_inv_id d
      inv_hom_id := syntaxActEps_inv_hom_id d }
  μIso A B :=
    { hom := syntaxActMuHom d A B
      inv := syntaxActMuInv d A B
      hom_inv_id := syntaxActMu_hom_inv_id d A B
      inv_hom_id := syntaxActMu_inv_hom_id d A B }
  μIso_hom_natural_left f B := syntaxActMu_natural_left d f B
  μIso_hom_natural_right A g := syntaxActMu_natural_right d A g
  associativity := syntaxActMu_assoc d
  left_unitality := syntaxAct_left_unitality d
  right_unitality := syntaxAct_right_unitality d

/-- Strong monoidal functor structure on `syntaxAct chip d`. -/
@[instance_reducible, expose] def syntaxActMon (chip : QuantumChip.{u}) (d : ℤ) :
    (syntaxAct chip d).Monoidal :=
  (syntaxActCoreMon chip d).toMonoidal

attribute [local instance] syntaxActMon

/-- Braided monoidal functor structure on `syntaxAct chip d`. -/
@[instance_reducible, expose] def syntaxActBraided (chip : QuantumChip.{u}) (d : ℤ) :
    (syntaxAct chip d).Braided where
  braided := syntaxActBraided_law d

end Papers.arxiv_2510_03130
