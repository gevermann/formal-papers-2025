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

public import Papers.arxiv_2510_03130.SyntacticCategory

/-!
# Symmetric Monoidal Coherence for the Syntactic Category of PSTT (`main.tex:503-511`)

This module proves the remaining monoidal and symmetric coherence laws (associator naturality,
pentagon, triangle, braiding symmetry, braiding naturality, and hexagons) and assembles the
`MonoidalCategory` (`syntaxMon`) and `SymmetricCategory` (`syntaxSym`) instances on `Ty chip`.

## Main definitions

- `syntaxMon`: monoidal category structure on `Ty chip` (`main.tex:503-511`).
- `syntaxSym`: symmetric monoidal category structure on `Ty chip`.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory

universe u

variable {chip : QuantumChip.{u}}

attribute [local instance] syntaxCat

lemma syntaxAssoc_naturality {A₁ A₂ A₃ B₁ B₂ B₃ : Ty chip}
    (f₁ : SyntaxHom chip A₁ B₁) (f₂ : SyntaxHom chip A₂ B₂) (f₃ : SyntaxHom chip A₃ B₃) :
    SyntaxHom.comp (syntaxTensorHom (syntaxTensorHom f₁ f₂) f₃) (syntaxAssocHom B₁ B₂ B₃) =
      SyntaxHom.comp (syntaxAssocHom A₁ A₂ A₃) (syntaxTensorHom f₁ (syntaxTensorHom f₂ f₃)) := by
  refine Quotient.inductionOn₃ f₁ f₂ f₃ fun ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ⟨t₃, ht₃⟩ ↦ ?_
  apply SyntaxHom.sound
  have ht₁3 := ht₁.rename_single (y := 3)
  have ht₂4 := ht₂.rename_single (y := 4)
  have ht₃2 := ht₃.rename_single (y := 2)
  let target : Term chip :=
    Term.mkLetPair 1 2 (.fvar 0)
      (Term.mkLetPair 3 4 (.fvar 1)
        (.pair (Term.subst t₁ 0 (.fvar 3))
          (.pair (Term.subst t₂ 0 (.fvar 4)) (Term.subst t₃ 0 (.fvar 2)))))
  have hLHS : DefEq chip [(0, 0, .tensor (.tensor A₁ A₂) A₃)]
      (Term.subst (syntaxAssocHomTerm chip) 0 (syntaxTensorTerm (syntaxTensorTerm t₁ t₂) t₃))
      target (.tensor B₁ (.tensor B₂ B₃)) := by
    have h1 : DefEq chip [(0, 0, .tensor (.tensor A₁ A₂) A₃)]
        (Term.subst (syntaxAssocHomTerm chip) 0 (syntaxTensorTerm (syntaxTensorTerm t₁ t₂) t₃))
        (Term.mkLetPair 1 2 (.fvar 0)
          (Term.subst (syntaxAssocHomTerm chip) 0
            (.pair (Term.subst (syntaxTensorTerm t₁ t₂) 0 (.fvar 1)) (Term.subst t₃ 0 (.fvar 2)))))
        (.tensor B₁ (.tensor B₂ B₃)) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        (HasType.pair (hasType_syntaxTensorTerm ht₁ ht₂).rename_single ht₃2
          (by simp [ctxValid_cons_iff]))
        (hasType_syntaxAssocHomTerm B₁ B₂ B₃) (by simp [ctxValid_cons_iff])
    have h12_body : DefEq chip [(1, 0, .tensor A₁ A₂), (2, 0, A₃)]
        (Term.subst (syntaxAssocHomTerm chip) 0
          (.pair (Term.subst (syntaxTensorTerm t₁ t₂) 0 (.fvar 1)) (Term.subst t₃ 0 (.fvar 2))))
        (Term.mkLetPair 3 4 (.fvar 1)
          (.pair (Term.subst t₁ 0 (.fvar 3))
            (.pair (Term.subst t₂ 0 (.fvar 4)) (Term.subst t₃ 0 (.fvar 2)))))
        (.tensor B₁ (.tensor B₂ B₃)) := by
      have hst : Term.subst (syntaxTensorTerm t₁ t₂) 0 (.fvar 1) =
          Term.mkLetPair 3 4 (.fvar 1)
            (.pair (Term.subst t₁ 0 (.fvar 3)) (Term.subst t₂ 0 (.fvar 4))) := by
        rw [syntaxTensorTerm_alpha ht₁ ht₂ (a := 3) (b := 4) (by decide) (by decide),
          Term.subst_mkLetPair (by decide) (by decide) (by simp)
            (by simp)]
        simp only [Term.subst_fvar, ↓reduceIte, Term.subst_pair]
        congr 1
        refine congrArg₂ Term.pair ?_ ?_
        · exact Term.subst_eq_of_notMem (by rw [ht₁3.fvSet_eq_ctxVarSet]; simp)
        · exact Term.subst_eq_of_notMem (by rw [ht₂4.fvSet_eq_ctxVarSet]; simp)
      rw [hst]
      have hcomm : DefEq chip [(1, 0, .tensor A₁ A₂), (2, 0, A₃)]
          (.pair (Term.mkLetPair 3 4 (.fvar 1)
            (.pair (Term.subst t₁ 0 (.fvar 3)) (Term.subst t₂ 0 (.fvar 4))))
            (Term.subst t₃ 0 (.fvar 2)))
          (Term.mkLetPair 3 4 (.fvar 1)
            (.pair (.pair (Term.subst t₁ 0 (.fvar 3)) (Term.subst t₂ 0 (.fvar 4)))
              (Term.subst t₃ 0 (.fvar 2)))) (.tensor (.tensor B₁ B₂) B₃) := by
        have h0 := DefEq.comm_pair_pair_l 0 3 4 (by decide)
          (HasType.var 1 (.tensor A₁ A₂)) (HasType.pair ht₁3 ht₂4
            (by simp [ctxValid_cons_iff])) ht₃2
          (by simp) (by simp) (by simp [ctxValid_cons_iff])
        simpa [shiftCtx_zero] using h0.symm
      have hf := DefEq.functionality hcomm (hasType_syntaxAssocHomTerm B₁ B₂ B₃)
        (by simp [ctxValid_cons_iff])
      have hpull2 : DefEq chip [(1, 0, .tensor A₁ A₂), (2, 0, A₃)]
          (Term.subst (syntaxAssocHomTerm chip) 0
            (Term.mkLetPair 3 4 (.fvar 1)
              (.pair (.pair (Term.subst t₁ 0 (.fvar 3)) (Term.subst t₂ 0 (.fvar 4)))
                (Term.subst t₃ 0 (.fvar 2)))))
          (Term.mkLetPair 3 4 (.fvar 1)
            (Term.subst (syntaxAssocHomTerm chip) 0
              (.pair (.pair (Term.subst t₁ 0 (.fvar 3)) (Term.subst t₂ 0 (.fvar 4)))
                (Term.subst t₃ 0 (.fvar 2))))) (.tensor B₁ (.tensor B₂ B₃)) :=
        DefEq.subst_letPair_single 0 (by decide) (HasType.var 1 _)
          (HasType.pair (HasType.pair ht₁3 ht₂4
            (by simp [ctxValid_cons_iff])) ht₃2 (by simp [ctxValid_cons_iff]))
          (hasType_syntaxAssocHomTerm B₁ B₂ B₃) (by simp [ctxValid_cons_iff])
      have hred : DefEq chip [(3, 0, A₁), (4, 0, A₂), (2, 0, A₃)]
          (Term.subst (syntaxAssocHomTerm chip) 0
            (.pair (.pair (Term.subst t₁ 0 (.fvar 3)) (Term.subst t₂ 0 (.fvar 4)))
              (Term.subst t₃ 0 (.fvar 2))))
          (.pair (Term.subst t₁ 0 (.fvar 3))
            (.pair (Term.subst t₂ 0 (.fvar 4)) (Term.subst t₃ 0 (.fvar 2))))
          (.tensor B₁ (.tensor B₂ B₃)) := by
        rw [syntaxAssocHomTerm_alpha]
        rw [Term.subst_mkLetPair (by decide) (by decide)
          (by simp [ht₁3.fvSet_eq_ctxVarSet, ht₂4.fvSet_eq_ctxVarSet,
            ht₃2.fvSet_eq_ctxVarSet])
          (by simp [ht₁3.fvSet_eq_ctxVarSet, ht₂4.fvSet_eq_ctxVarSet,
            ht₃2.fvSet_eq_ctxVarSet])]
        simp only [Term.subst_fvar, ↓reduceIte]
        have hclose_fix : Term.subst (chip := chip)
            (Term.mkLetPair 7 8 (.fvar 5) (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 6)))) 0
            (.pair (.pair (Term.subst t₁ 0 (.fvar 3)) (Term.subst t₂ 0 (.fvar 4)))
              (Term.subst t₃ 0 (.fvar 2))) =
            Term.mkLetPair 7 8 (.fvar 5) (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 6))) := by
          simp [Term.mkLetPair_eq]
        rw [hclose_fix]
        have hb1 := defEq_beta_pair0 (Θ := []) 5 6 (by decide) (by simp)
          (HasType.pair ht₁3 ht₂4 (by simp [ctxValid_cons_iff])) ht₃2
          (hasType_mkLetPair0 (by decide) (HasType.var 5 _)
            (HasType.pair (HasType.var 7 B₁)
              (HasType.pair (HasType.var 8 B₂) (HasType.var 6 B₃) (by simp [ctxValid_cons_iff]))
              (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff])
        have hsub1 : Term.subst (chip := chip)
            (Term.subst (Term.mkLetPair 7 8 (.fvar 5) (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 6))))
              5 (.pair (Term.subst t₁ 0 (.fvar 3)) (Term.subst t₂ 0 (.fvar 4))))
            6 (Term.subst t₃ 0 (.fvar 2)) =
            Term.mkLetPair 7 8 (.pair (Term.subst t₁ 0 (.fvar 3)) (Term.subst t₂ 0 (.fvar 4)))
              (.pair (.fvar 7) (.pair (.fvar 8) (Term.subst t₃ 0 (.fvar 2)))) := by
          rw [Term.subst_mkLetPair (by decide) (by decide)
            (by simp [ht₁3.fvSet_eq_ctxVarSet, ht₂4.fvSet_eq_ctxVarSet])
            (by simp [ht₁3.fvSet_eq_ctxVarSet, ht₂4.fvSet_eq_ctxVarSet])]
          rw [Term.subst_mkLetPair (by decide) (by decide)
            (by simp [ht₃2.fvSet_eq_ctxVarSet])
            (by simp [ht₃2.fvSet_eq_ctxVarSet])]
          simp only [Term.subst_fvar, Term.subst_pair, ↓reduceIte,
            show (7 : Var) ≠ 5 by decide, show (8 : Var) ≠ 5 by decide,
            show (6 : Var) ≠ 5 by decide, show (7 : Var) ≠ 6 by decide,
            show (8 : Var) ≠ 6 by decide]
          congr 1
          refine congrArg₂ Term.pair ?_ ?_
          · exact Term.subst_eq_of_notMem (by rw [ht₁3.fvSet_eq_ctxVarSet]; simp)
          · exact Term.subst_eq_of_notMem (by rw [ht₂4.fvSet_eq_ctxVarSet]; simp)
        rw [hsub1] at hb1
        have hb2 := defEq_beta_pair0 (Θ := [(2, 0, A₃)]) 7 8 (by decide) (by simp)
          ht₁3 ht₂4
          (HasType.pair (HasType.var 7 B₁)
            (HasType.pair (HasType.var 8 B₂) ht₃2
              (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff]))
          (by simp [ctxValid_cons_iff])
        have hsub2 : Term.subst (chip := chip)
            (Term.subst (.pair (.fvar 7) (.pair (.fvar 8) (Term.subst t₃ 0 (.fvar 2))))
              7 (Term.subst t₁ 0 (.fvar 3))) 8 (Term.subst t₂ 0 (.fvar 4)) =
            .pair (Term.subst t₁ 0 (.fvar 3))
              (.pair (Term.subst t₂ 0 (.fvar 4)) (Term.subst t₃ 0 (.fvar 2))) := by
          simp only [Term.subst_pair, Term.subst_fvar, ↓reduceIte, show (8 : Var) ≠ 7 by decide]
          congr 1
          · exact Term.subst_eq_of_notMem (by rw [ht₁3.fvSet_eq_ctxVarSet]; simp)
          · congr 1
            rw [Term.subst_eq_of_notMem (x := 7)
                (by rw [ht₃2.fvSet_eq_ctxVarSet]; simp),
              Term.subst_eq_of_notMem (x := 8)
                (by rw [ht₃2.fvSet_eq_ctxVarSet]; simp)]
        rw [hsub2] at hb2
        exact hb1.trans hb2
      have hf' : DefEq chip [(1, 0, .tensor A₁ A₂), (2, 0, A₃)]
          (Term.subst (syntaxAssocHomTerm chip) 0
            (.pair (Term.mkLetPair 3 4 (.fvar 1)
              (.pair (Term.subst t₁ 0 (.fvar 3)) (Term.subst t₂ 0 (.fvar 4))))
              (Term.subst t₃ 0 (.fvar 2))))
          (Term.subst (syntaxAssocHomTerm chip) 0
            (Term.mkLetPair 3 4 (.fvar 1)
              (.pair (.pair (Term.subst t₁ 0 (.fvar 3)) (Term.subst t₂ 0 (.fvar 4)))
                (Term.subst t₃ 0 (.fvar 2))))) (.tensor B₁ (.tensor B₂ B₃)) := by
        simpa [shiftCtx_zero] using hf
      exact hf'.trans
        (hpull2.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 1 _))
          hred (by simp [ctxValid_cons_iff])))
    exact h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
      h12_body (by simp [ctxValid_cons_iff]))
  have hRHS : DefEq chip [(0, 0, .tensor (.tensor A₁ A₂) A₃)]
      (Term.subst (syntaxTensorTerm t₁ (syntaxTensorTerm t₂ t₃)) 0 (syntaxAssocHomTerm chip))
      target (.tensor B₁ (.tensor B₂ B₃)) := by
    have h1 : DefEq chip [(0, 0, .tensor (.tensor A₁ A₂) A₃)]
        (Term.subst (syntaxTensorTerm t₁ (syntaxTensorTerm t₂ t₃)) 0 (syntaxAssocHomTerm chip))
        (Term.mkLetPair 1 2 (.fvar 0)
          (Term.subst (syntaxTensorTerm t₁ (syntaxTensorTerm t₂ t₃)) 0
            (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))))))
        (.tensor B₁ (.tensor B₂ B₃)) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        (hasType_mkLetPair0 (by decide) (HasType.var 1 _)
          (HasType.pair (HasType.var 3 A₁)
            (HasType.pair (HasType.var 4 A₂) (HasType.var 2 A₃) (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff]))
        (hasType_syntaxTensorTerm ht₁ (hasType_syntaxTensorTerm ht₂ ht₃))
          (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(1, 0, .tensor A₁ A₂), (2, 0, A₃)]
        (Term.subst (syntaxTensorTerm t₁ (syntaxTensorTerm t₂ t₃)) 0
          (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))))
        (Term.mkLetPair 3 4 (.fvar 1)
          (Term.subst (syntaxTensorTerm t₁ (syntaxTensorTerm t₂ t₃)) 0
            (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))))
        (.tensor B₁ (.tensor B₂ B₃)) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 1 _)
        (HasType.pair (HasType.var 3 A₁)
          (HasType.pair (HasType.var 4 A₂) (HasType.var 2 A₃) (by simp [ctxValid_cons_iff]))
          (by simp [ctxValid_cons_iff]))
        (hasType_syntaxTensorTerm ht₁ (hasType_syntaxTensorTerm ht₂ ht₃))
          (by simp [ctxValid_cons_iff])
    have h3 : DefEq chip [(3, 0, A₁), (4, 0, A₂), (2, 0, A₃)]
        (Term.subst (syntaxTensorTerm t₁ (syntaxTensorTerm t₂ t₃)) 0
          (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))))
        (.pair (Term.subst t₁ 0 (.fvar 3))
          (.pair (Term.subst t₂ 0 (.fvar 4)) (Term.subst t₃ 0 (.fvar 2))))
        (.tensor B₁ (.tensor B₂ B₃)) := by
      have ht₁5 := ht₁.rename_single (y := 5)
      have ht₂7 := ht₂.rename_single (y := 7)
      have ht₃8 := ht₃.rename_single (y := 8)
      have hst23 := hasType_syntaxTensorTerm ht₂ ht₃
      have hst23_6 := hst23.rename_single (y := 6)
      rw [syntaxTensorTerm_alpha ht₁ hst23 (a := 5) (b := 6) (by decide) (by decide),
        Term.subst_mkLetPair (by decide) (by decide) (by simp) (by simp)]
      have hfix1 : Term.subst
          (.pair (Term.subst t₁ 0 (.fvar 5)) (Term.subst (syntaxTensorTerm t₂ t₃) 0 (.fvar 6))) 0
          (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))) =
          .pair (Term.subst t₁ 0 (.fvar 5)) (Term.subst (syntaxTensorTerm t₂ t₃) 0 (.fvar 6)) :=
        Term.subst_eq_of_notMem (by
          simp [ht₁5.fvSet_eq_ctxVarSet, hst23_6.fvSet_eq_ctxVarSet])
      rw [hfix1]
      simp only [Term.subst_fvar, ↓reduceIte]
      have hb1 := defEq_beta_pair0 (Θ := []) 5 6 (by decide) (by simp)
        (HasType.var 3 A₁) (HasType.pair (HasType.var 4 A₂) (HasType.var 2 A₃)
          (by simp [ctxValid_cons_iff]))
        (HasType.pair ht₁5 hst23_6 (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff])
      have hsub1 : Term.subst (chip := chip)
          (Term.subst (.pair (Term.subst t₁ 0 (.fvar 5))
            (Term.subst (syntaxTensorTerm t₂ t₃) 0 (.fvar 6))) 5 (.fvar 3))
          6 (.pair (.fvar 4) (.fvar 2)) =
          .pair (Term.subst t₁ 0 (.fvar 3))
            (Term.subst (syntaxTensorTerm t₂ t₃) 0 (.pair (.fvar 4) (.fvar 2))) := by
        simp only [Term.subst_pair]
        congr 1
        · rw [Term.subst_subst_fvar_fresh (by rw [ht₁.fvSet_eq_ctxVarSet]; simp)]
          exact Term.subst_eq_of_notMem (x := 6) (by rw [ht₁3.fvSet_eq_ctxVarSet]; simp)
        · rw [Term.subst_eq_of_notMem (x := 5)
              (by rw [hst23_6.fvSet_eq_ctxVarSet]; simp),
            Term.subst_subst_fvar_fresh (by rw [hst23.fvSet_eq_ctxVarSet]; simp)]
      rw [hsub1] at hb1
      have hsub2 : Term.subst (syntaxTensorTerm t₂ t₃) 0 (.pair (.fvar 4) (.fvar 2)) =
          Term.mkLetPair 7 8 (.pair (.fvar 4) (.fvar 2))
            (.pair (Term.subst t₂ 0 (.fvar 7)) (Term.subst t₃ 0 (.fvar 8))) := by
        rw [syntaxTensorTerm_alpha ht₂ ht₃ (a := 7) (b := 8) (by decide) (by decide),
          Term.subst_mkLetPair (by decide) (by decide) (by simp)
            (by simp)]
        simp only [Term.subst_fvar, ↓reduceIte, Term.subst_pair]
        congr 1
        refine congrArg₂ Term.pair ?_ ?_
        · exact Term.subst_eq_of_notMem (by rw [ht₂7.fvSet_eq_ctxVarSet]; simp)
        · exact Term.subst_eq_of_notMem (by rw [ht₃8.fvSet_eq_ctxVarSet]; simp)
      have hb2 : DefEq chip [(4, 0, A₂), (2, 0, A₃)]
          (Term.subst (syntaxTensorTerm t₂ t₃) 0 (.pair (.fvar 4) (.fvar 2)))
          (.pair (Term.subst t₂ 0 (.fvar 4)) (Term.subst t₃ 0 (.fvar 2))) (.tensor B₂ B₃) := by
        rw [hsub2]
        have hb := defEq_beta_pair0 (Θ := []) 7 8 (by decide) (by simp)
          (HasType.var 4 A₂) (HasType.var 2 A₃) (HasType.pair ht₂7 ht₃8
            (by simp [ctxValid_cons_iff]))
          (by simp [ctxValid_cons_iff])
        have hs : Term.subst (chip := chip)
            (Term.subst (.pair (Term.subst t₂ 0 (.fvar 7)) (Term.subst t₃ 0 (.fvar 8))) 7 (.fvar 4))
            8 (.fvar 2) =
            .pair (Term.subst t₂ 0 (.fvar 4)) (Term.subst t₃ 0 (.fvar 2)) := by
          simp only [Term.subst_pair]
          congr 1
          · rw [Term.subst_subst_fvar_fresh (by rw [ht₂.fvSet_eq_ctxVarSet]; simp)]
            exact Term.subst_eq_of_notMem (x := 8)
              (by rw [ht₂4.fvSet_eq_ctxVarSet]; simp)
          · rw [Term.subst_eq_of_notMem (x := 7)
                (by rw [ht₃8.fvSet_eq_ctxVarSet]; simp),
              Term.subst_subst_fvar_fresh (by rw [ht₃.fvSet_eq_ctxVarSet]; simp)]
        rw [hs] at hb
        exact hb
      have hpc : DefEq chip [(3, 0, A₁), (4, 0, A₂), (2, 0, A₃)]
          (.pair (Term.subst t₁ 0 (.fvar 3))
            (Term.subst (syntaxTensorTerm t₂ t₃) 0 (.pair (.fvar 4) (.fvar 2))))
          (.pair (Term.subst t₁ 0 (.fvar 3))
            (.pair (Term.subst t₂ 0 (.fvar 4)) (Term.subst t₃ 0 (.fvar 2))))
          (.tensor B₁ (.tensor B₂ B₃)) :=
        DefEq.pair_cong (DefEq.refl ht₁3) hb2 (by simp [ctxValid_cons_iff])
      exact hb1.trans hpc
    exact h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
      (h2.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 1 _)) h3
        (by simp [ctxValid_cons_iff]))) (by simp [ctxValid_cons_iff]))
  exact hLHS.trans hRHS.symm

lemma syntaxPentagon (A B C D : Ty chip) :
    SyntaxHom.comp (syntaxTensorHom (syntaxAssocHom A B C) (SyntaxHom.id D))
      (SyntaxHom.comp (syntaxAssocHom A (.tensor B C) D)
        (syntaxTensorHom (SyntaxHom.id A) (syntaxAssocHom B C D))) =
      SyntaxHom.comp (syntaxAssocHom (.tensor A B) C D) (syntaxAssocHom A B (.tensor C D)) := by
  apply SyntaxHom.sound
  let canon : Term chip :=
    Term.mkLetPair 1 2 (.fvar 0)
      (Term.mkLetPair 3 4 (.fvar 1)
        (Term.mkLetPair 5 6 (.fvar 3)
          (.pair (.fvar 5) (.pair (.fvar 6) (.pair (.fvar 4) (.fvar 2))))))
  have hRHS : DefEq chip [(0, 0, .tensor (.tensor (.tensor A B) C) D)]
      (Term.subst (syntaxAssocHomTerm chip) 0 (syntaxAssocHomTerm chip)) canon
      (.tensor A (.tensor B (.tensor C D))) := by
    have h1 : DefEq chip [(0, 0, .tensor (.tensor (.tensor A B) C) D)]
        (Term.subst (syntaxAssocHomTerm chip) 0 (syntaxAssocHomTerm chip))
        (Term.mkLetPair 1 2 (.fvar 0)
          (Term.subst (syntaxAssocHomTerm chip) 0
            (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))))))
        (.tensor A (.tensor B (.tensor C D))) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        (hasType_mkLetPair0 (by decide) (HasType.var 1 _)
          (HasType.pair (HasType.var 3 _)
            (HasType.pair (HasType.var 4 C) (HasType.var 2 D) (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff]))
        (hasType_syntaxAssocHomTerm A B (.tensor C D)) (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(1, 0, .tensor (.tensor A B) C), (2, 0, D)]
        (Term.subst (syntaxAssocHomTerm chip) 0
          (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))))
        (Term.mkLetPair 3 4 (.fvar 1)
          (Term.subst (syntaxAssocHomTerm chip) 0 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))))
        (.tensor A (.tensor B (.tensor C D))) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 1 _)
        (HasType.pair (HasType.var 3 _)
          (HasType.pair (HasType.var 4 C) (HasType.var 2 D) (by simp [ctxValid_cons_iff]))
          (by simp [ctxValid_cons_iff]))
        (hasType_syntaxAssocHomTerm A B (.tensor C D)) (by simp [ctxValid_cons_iff])
    have h3 : DefEq chip [(3, 0, .tensor A B), (4, 0, C), (2, 0, D)]
        (Term.subst (syntaxAssocHomTerm chip) 0 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))))
        (Term.mkLetPair 5 6 (.fvar 3)
          (.pair (.fvar 5) (.pair (.fvar 6) (.pair (.fvar 4) (.fvar 2)))))
        (.tensor A (.tensor B (.tensor C D))) := by
      have ha : syntaxAssocHomTerm chip =
          Term.mkLetPair 7 8 (.fvar 0)
            (Term.mkLetPair 5 6 (.fvar 7) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 8)))) := by
        simp [syntaxAssocHomTerm_eq, Term.mkLetPair_eq]
      rw [ha]
      have hsub : Term.subst (chip := chip)
          (Term.mkLetPair 7 8 (.fvar 0)
            (Term.mkLetPair 5 6 (.fvar 7) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 8)))))
          0 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))) =
          Term.mkLetPair 7 8 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))
            (Term.mkLetPair 5 6 (.fvar 7) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 8)))) := by
        simp [Term.mkLetPair_eq]
      rw [hsub]
      have hb := defEq_beta_pair0 (Θ := []) 7 8 (by decide) (by simp)
        (HasType.var 3 (.tensor A B))
        (HasType.pair (HasType.var 4 C) (HasType.var 2 D) (by simp [ctxValid_cons_iff]))
        (hasType_mkLetPair0 (by decide) (HasType.var 7 _)
          (HasType.pair (HasType.var 5 A)
            (HasType.pair (HasType.var 6 B) (HasType.var 8 _) (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff]))
              (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff])
      have hsub2 : Term.subst (chip := chip)
          (Term.subst (Term.mkLetPair 5 6 (.fvar 7) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 8))))
            7 (.fvar 3)) 8 (.pair (.fvar 4) (.fvar 2)) =
          Term.mkLetPair 5 6 (.fvar 3)
            (.pair (.fvar 5) (.pair (.fvar 6) (.pair (.fvar 4) (.fvar 2)))) := by
        simp [Term.mkLetPair_eq]
      rw [hsub2] at hb
      exact hb
    exact h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
      (h2.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 1 _)) h3
        (by simp [ctxValid_cons_iff]))) (by simp [ctxValid_cons_iff]))
  have hmid : DefEq chip [(0, 0, .tensor (.tensor A (.tensor B C)) D)]
      (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxAssocHomTerm chip)) 0
        (syntaxAssocHomTerm chip))
      (Term.mkLetPair 1 2 (.fvar 0)
        (Term.mkLetPair 3 4 (.fvar 1)
          (Term.mkLetPair 5 6 (.fvar 4)
            (.pair (.fvar 3) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 2)))))))
      (.tensor A (.tensor B (.tensor C D))) := by
    have h1 : DefEq chip [(0, 0, .tensor (.tensor A (.tensor B C)) D)]
        (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxAssocHomTerm chip)) 0
          (syntaxAssocHomTerm chip))
        (Term.mkLetPair 1 2 (.fvar 0)
          (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxAssocHomTerm chip)) 0
            (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))))))
        (.tensor A (.tensor B (.tensor C D))) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        (hasType_mkLetPair0 (by decide) (HasType.var 1 _)
          (HasType.pair (HasType.var 3 A)
            (HasType.pair (HasType.var 4 _) (HasType.var 2 D) (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff]))
        (hasType_syntaxTensorTerm (HasType.var 0 A) (hasType_syntaxAssocHomTerm B C D))
        (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(1, 0, .tensor A (.tensor B C)), (2, 0, D)]
        (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxAssocHomTerm chip)) 0
          (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))))
        (Term.mkLetPair 3 4 (.fvar 1)
          (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxAssocHomTerm chip)) 0
            (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))))
        (.tensor A (.tensor B (.tensor C D))) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 1 _)
        (HasType.pair (HasType.var 3 A)
          (HasType.pair (HasType.var 4 _) (HasType.var 2 D) (by simp [ctxValid_cons_iff]))
          (by simp [ctxValid_cons_iff]))
        (hasType_syntaxTensorTerm (HasType.var 0 A) (hasType_syntaxAssocHomTerm B C D))
        (by simp [ctxValid_cons_iff])
    have h3 : DefEq chip [(3, 0, A), (4, 0, .tensor B C), (2, 0, D)]
        (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxAssocHomTerm chip)) 0
          (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))))
        (Term.mkLetPair 5 6 (.fvar 4)
          (.pair (.fvar 3) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 2)))))
        (.tensor A (.tensor B (.tensor C D))) := by
      have ha : syntaxTensorTerm (.fvar 0) (syntaxAssocHomTerm chip) =
          Term.mkLetPair 7 8 (.fvar 0)
            (.pair (.fvar 7)
              (Term.mkLetPair 9 10 (.fvar 8)
                (Term.mkLetPair 5 6 (.fvar 9)
                  (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 10)))))) := by
        simp [syntaxTensorTerm_eq, syntaxAssocHomTerm_eq, Term.mkLetPair_eq]
      rw [ha]
      have hsub : Term.subst (chip := chip)
          (Term.mkLetPair 7 8 (.fvar 0)
            (.pair (.fvar 7)
              (Term.mkLetPair 9 10 (.fvar 8)
                (Term.mkLetPair 5 6 (.fvar 9)
                  (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 10)))))))
          0 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))) =
          Term.mkLetPair 7 8 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))
            (.pair (.fvar 7)
              (Term.mkLetPair 9 10 (.fvar 8)
                (Term.mkLetPair 5 6 (.fvar 9)
                  (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 10)))))) := by
        simp [Term.mkLetPair_eq]
      rw [hsub]
      have hbody78 : HasType chip [(7, 0, A), (8, 0, .tensor (.tensor B C) D)]
          (.pair (.fvar 7)
            (Term.mkLetPair 9 10 (.fvar 8)
              (Term.mkLetPair 5 6 (.fvar 9) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 10))))))
          (.tensor A (.tensor B (.tensor C D))) :=
        HasType.pair (HasType.var 7 A)
          (hasType_mkLetPair0 (by decide) (HasType.var 8 _)
            (hasType_mkLetPair0 (by decide) (HasType.var 9 _)
              (HasType.pair (HasType.var 5 B)
                (HasType.pair (HasType.var 6 C) (HasType.var 10 D) (by simp [ctxValid_cons_iff]))
                (by simp [ctxValid_cons_iff]))
                  (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff]))
          (by simp [ctxValid_cons_iff])
      have hb1 := defEq_beta_pair0 (Θ := []) 7 8 (by decide) (by simp)
        (HasType.var 3 A) (HasType.pair (HasType.var 4 _) (HasType.var 2 D)
          (by simp [ctxValid_cons_iff]))
        hbody78 (by simp [ctxValid_cons_iff])
      have hsub1 : Term.subst (chip := chip)
          (Term.subst (.pair (.fvar 7)
            (Term.mkLetPair 9 10 (.fvar 8)
              (Term.mkLetPair 5 6 (.fvar 9) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 10))))))
            7 (.fvar 3)) 8 (.pair (.fvar 4) (.fvar 2)) =
          .pair (.fvar 3)
            (Term.mkLetPair 9 10 (.pair (.fvar 4) (.fvar 2))
              (Term.mkLetPair 5 6 (.fvar 9) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 10))))) := by
        simp [Term.mkLetPair_eq]
      rw [hsub1] at hb1
      have hb2 := defEq_beta_pair0 (Θ := []) 9 10 (by decide) (by simp)
        (HasType.var 4 (.tensor B C)) (HasType.var 2 D)
        (hasType_mkLetPair0 (by decide) (HasType.var 9 _)
          (HasType.pair (HasType.var 5 B)
            (HasType.pair (HasType.var 6 C) (HasType.var 10 D) (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff]))
              (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff])
      have hsub2 : Term.subst (chip := chip)
          (Term.subst (Term.mkLetPair 5 6 (.fvar 9) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 10))))
            9 (.fvar 4)) 10 (.fvar 2) =
          Term.mkLetPair 5 6 (.fvar 4) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 2))) := by
        simp [Term.mkLetPair_eq]
      rw [hsub2] at hb2
      have hcp : DefEq chip [(3, 0, A), (4, 0, .tensor B C), (2, 0, D)]
          (.pair (.fvar 3) (Term.mkLetPair 5 6 (.fvar 4)
            (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 2)))))
          (Term.mkLetPair 5 6 (.fvar 4)
            (.pair (.fvar 3) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 2)))))
          (.tensor A (.tensor B (.tensor C D))) := by
        have h0 := DefEq.comm_pair_pair_r 0 5 6 (by decide)
          (HasType.var 4 (.tensor B C)) (HasType.var 3 A)
          (HasType.pair (HasType.var 5 B)
            (HasType.pair (HasType.var 6 C) (HasType.var 2 D) (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff]))
          (by simp) (by simp) (by simp [ctxValid_cons_iff])
        simpa [shiftCtx_zero] using (h0.perm (perm_swap12_3 _ _ _)).symm
      exact hb1.trans ((DefEq.pair_cong (DefEq.refl (HasType.var 3 A)) hb2
        (by simp [ctxValid_cons_iff])).trans hcp)
    exact h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
      (h2.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 1 _)) h3
        (by simp [ctxValid_cons_iff]))) (by simp [ctxValid_cons_iff]))
  have hLHS1 : DefEq chip [(0, 0, .tensor (.tensor (.tensor A B) C) D)]
      (Term.subst (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxAssocHomTerm chip)) 0
        (syntaxAssocHomTerm chip))
        0 (syntaxTensorTerm (syntaxAssocHomTerm chip) (.fvar 0)))
      (Term.subst
        (Term.mkLetPair 1 2 (.fvar 0)
          (Term.mkLetPair 3 4 (.fvar 1)
            (Term.mkLetPair 5 6 (.fvar 4)
              (.pair (.fvar 3) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 2)))))))
        0 (syntaxTensorTerm (syntaxAssocHomTerm chip) (.fvar 0)))
      (.tensor A (.tensor B (.tensor C D))) :=
    DefEq.subst_single
      (hasType_syntaxTensorTerm (hasType_syntaxAssocHomTerm A B C) (HasType.var 0 D)) hmid
  let midTerm : Term chip :=
    Term.mkLetPair 1 2 (.fvar 0)
      (Term.mkLetPair 3 4 (.fvar 1)
        (Term.mkLetPair 5 6 (.fvar 4)
          (.pair (.fvar 3) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 2))))))
  have hmidT : HasType chip [(0, 0, .tensor (.tensor A (.tensor B C)) D)] midTerm
      (.tensor A (.tensor B (.tensor C D))) := hmid.hasType_right
  have hLHS2 : DefEq chip [(0, 0, .tensor (.tensor (.tensor A B) C) D)]
      (Term.subst midTerm 0 (syntaxTensorTerm (syntaxAssocHomTerm chip) (.fvar 0))) canon
      (.tensor A (.tensor B (.tensor C D))) := by
    have h1 : DefEq chip [(0, 0, .tensor (.tensor (.tensor A B) C) D)]
        (Term.subst midTerm 0 (syntaxTensorTerm (syntaxAssocHomTerm chip) (.fvar 0)))
        (Term.mkLetPair 1 2 (.fvar 0)
          (Term.subst midTerm 0
            (.pair (Term.subst (syntaxAssocHomTerm chip) 0 (.fvar 1)) (.fvar 2))))
        (.tensor A (.tensor B (.tensor C D))) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        (HasType.pair (hasType_syntaxAssocHomTerm A B C).rename_single (HasType.var 2 D)
          (by simp [ctxValid_cons_iff])) hmidT (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(1, 0, .tensor (.tensor A B) C), (2, 0, D)]
        (Term.subst midTerm 0 (.pair (Term.subst (syntaxAssocHomTerm chip) 0 (.fvar 1)) (.fvar 2)))
        (Term.mkLetPair 3 4 (.fvar 1)
          (Term.mkLetPair 5 6 (.fvar 3)
            (.pair (.fvar 5) (.pair (.fvar 6) (.pair (.fvar 4) (.fvar 2))))))
        (.tensor A (.tensor B (.tensor C D))) := by
      have hst : Term.subst (syntaxAssocHomTerm chip) 0 (.fvar 1) =
          Term.mkLetPair 3 4 (.fvar 1)
            (Term.mkLetPair 5 6 (.fvar 3) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 4)))) := by
        simp [syntaxAssocHomTerm_eq, Term.mkLetPair_eq]
      rw [hst]
      have hcomm1 : DefEq chip [(1, 0, .tensor (.tensor A B) C), (2, 0, D)]
          (.pair (Term.mkLetPair 3 4 (.fvar 1)
            (Term.mkLetPair 5 6 (.fvar 3) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 4)))))
            (.fvar 2))
          (Term.mkLetPair 3 4 (.fvar 1)
            (.pair (Term.mkLetPair 5 6 (.fvar 3) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 4))))
              (.fvar 2))) (.tensor (.tensor A (.tensor B C)) D) := by
        have h0 := DefEq.comm_pair_pair_l 0 3 4 (by decide)
          (HasType.var 1 (.tensor (.tensor A B) C))
          (hasType_mkLetPair0 (by decide) (HasType.var 3 _)
            (HasType.pair (HasType.var 5 A)
              (HasType.pair (HasType.var 6 B) (HasType.var 4 C) (by simp [ctxValid_cons_iff]))
              (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff]))
          (HasType.var 2 D) (by simp) (by simp) (by simp [ctxValid_cons_iff])
        simpa [shiftCtx_zero] using h0.symm
      have hcomm2 : DefEq chip [(3, 0, .tensor A B), (4, 0, C), (2, 0, D)]
          (.pair (Term.mkLetPair 5 6 (.fvar 3) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 4))))
            (.fvar 2))
          (Term.mkLetPair 5 6 (.fvar 3)
            (.pair (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 4))) (.fvar 2)))
          (.tensor (.tensor A (.tensor B C)) D) := by
        have h0 := DefEq.comm_pair_pair_l 0 5 6 (by decide)
          (HasType.var 3 (.tensor A B))
          (HasType.pair (HasType.var 5 A)
            (HasType.pair (HasType.var 6 B) (HasType.var 4 C) (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff]))
          (HasType.var 2 D) (by simp) (by simp) (by simp [ctxValid_cons_iff])
        simpa [shiftCtx_zero] using h0.symm
      have hcomm : DefEq chip [(1, 0, .tensor (.tensor A B) C), (2, 0, D)]
          (.pair (Term.mkLetPair 3 4 (.fvar 1)
            (Term.mkLetPair 5 6 (.fvar 3) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 4)))))
            (.fvar 2))
          (Term.mkLetPair 3 4 (.fvar 1)
            (Term.mkLetPair 5 6 (.fvar 3)
              (.pair (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 4))) (.fvar 2))))
          (.tensor (.tensor A (.tensor B C)) D) :=
        hcomm1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 1 _))
          hcomm2 (by simp [ctxValid_cons_iff]))
      have hf := DefEq.functionality hcomm hmidT (by simp [ctxValid_cons_iff])
      have hp1 : DefEq chip [(1, 0, .tensor (.tensor A B) C), (2, 0, D)]
          (Term.subst midTerm 0
            (Term.mkLetPair 3 4 (.fvar 1)
              (Term.mkLetPair 5 6 (.fvar 3)
                (.pair (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 4))) (.fvar 2)))))
          (Term.mkLetPair 3 4 (.fvar 1)
            (Term.subst midTerm 0
              (Term.mkLetPair 5 6 (.fvar 3)
                (.pair (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 4))) (.fvar 2)))))
          (.tensor A (.tensor B (.tensor C D))) :=
        DefEq.subst_letPair_single 0 (by decide) (HasType.var 1 _)
          (hasType_mkLetPair0 (by decide) (HasType.var 3 _)
            (HasType.pair
              (HasType.pair (HasType.var 5 A)
                (HasType.pair (HasType.var 6 B) (HasType.var 4 C) (by simp [ctxValid_cons_iff]))
                (by simp [ctxValid_cons_iff]))
              (HasType.var 2 D) (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff]))
          hmidT (by simp [ctxValid_cons_iff])
      have hp2 : DefEq chip [(3, 0, .tensor A B), (4, 0, C), (2, 0, D)]
          (Term.subst midTerm 0
            (Term.mkLetPair 5 6 (.fvar 3)
              (.pair (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 4))) (.fvar 2))))
          (Term.mkLetPair 5 6 (.fvar 3)
            (Term.subst midTerm 0
              (.pair (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 4))) (.fvar 2))))
          (.tensor A (.tensor B (.tensor C D))) :=
        DefEq.subst_letPair_single 0 (by decide) (HasType.var 3 _)
          (HasType.pair
            (HasType.pair (HasType.var 5 A)
              (HasType.pair (HasType.var 6 B) (HasType.var 4 C) (by simp [ctxValid_cons_iff]))
              (by simp [ctxValid_cons_iff]))
            (HasType.var 2 D) (by simp [ctxValid_cons_iff]))
          hmidT (by simp [ctxValid_cons_iff])
      have hred : DefEq chip [(5, 0, A), (6, 0, B), (4, 0, C), (2, 0, D)]
          (Term.subst midTerm 0 (.pair (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 4))) (.fvar 2)))
          (.pair (.fvar 5) (.pair (.fvar 6) (.pair (.fvar 4) (.fvar 2))))
          (.tensor A (.tensor B (.tensor C D))) := by
        have hma : midTerm =
            Term.mkLetPair 7 8 (.fvar 0)
              (Term.mkLetPair 9 10 (.fvar 7)
                (Term.mkLetPair 11 12 (.fvar 10)
                  (.pair (.fvar 9) (.pair (.fvar 11) (.pair (.fvar 12) (.fvar 8)))))) := by
          simp [midTerm, Term.mkLetPair_eq]
        rw [hma]
        have hsub0 : Term.subst (chip := chip)
            (Term.mkLetPair 7 8 (.fvar 0)
              (Term.mkLetPair 9 10 (.fvar 7)
                (Term.mkLetPair 11 12 (.fvar 10)
                  (.pair (.fvar 9) (.pair (.fvar 11) (.pair (.fvar 12) (.fvar 8)))))))
            0 (.pair (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 4))) (.fvar 2)) =
            Term.mkLetPair 7 8 (.pair (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 4))) (.fvar 2))
              (Term.mkLetPair 9 10 (.fvar 7)
                (Term.mkLetPair 11 12 (.fvar 10)
                  (.pair (.fvar 9) (.pair (.fvar 11) (.pair (.fvar 12) (.fvar 8)))))) := by
          simp [Term.mkLetPair_eq]
        rw [hsub0]
        have hbody78 : HasType chip [(7, 0, .tensor A (.tensor B C)), (8, 0, D)]
            (Term.mkLetPair 9 10 (.fvar 7)
              (Term.mkLetPair 11 12 (.fvar 10)
                (.pair (.fvar 9) (.pair (.fvar 11) (.pair (.fvar 12) (.fvar 8))))))
            (.tensor A (.tensor B (.tensor C D))) :=
          hasType_mkLetPair0 (by decide) (HasType.var 7 _)
            ((hasType_mkLetPair0 (by decide) (HasType.var 10 _)
              ((HasType.pair (HasType.var 9 A)
                (HasType.pair (HasType.var 11 B)
                  (HasType.pair (HasType.var 12 C) (HasType.var 8 D) (by simp [ctxValid_cons_iff]))
                  (by simp [ctxValid_cons_iff]))
                (by simp [ctxValid_cons_iff])).perm (perm_4_rot1 _ _ _ _))
              (by simp [ctxValid_cons_iff])).perm (perm_swap12_3 _ _ _))
                (by simp [ctxValid_cons_iff])
        have hb1 := defEq_beta_pair0 (Θ := []) 7 8 (by decide) (by simp)
          (HasType.pair (HasType.var 5 A)
            (HasType.pair (HasType.var 6 B) (HasType.var 4 C) (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff]))
          (HasType.var 2 D) hbody78 (by simp [ctxValid_cons_iff])
        have hsub1 : Term.subst (chip := chip)
            (Term.subst (Term.mkLetPair 9 10 (.fvar 7)
              (Term.mkLetPair 11 12 (.fvar 10)
                (.pair (.fvar 9) (.pair (.fvar 11) (.pair (.fvar 12) (.fvar 8))))))
              7 (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 4)))) 8 (.fvar 2) =
            Term.mkLetPair 9 10 (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 4)))
              (Term.mkLetPair 11 12 (.fvar 10)
                (.pair (.fvar 9) (.pair (.fvar 11) (.pair (.fvar 12) (.fvar 2))))) := by
          simp [Term.mkLetPair_eq]
        rw [hsub1] at hb1
        have hb2 := defEq_beta_pair0 (Θ := [(2, 0, D)]) 9 10 (by decide) (by simp)
          (HasType.var 5 A) (HasType.pair (HasType.var 6 B) (HasType.var 4 C)
            (by simp [ctxValid_cons_iff]))
          ((hasType_mkLetPair0 (by decide) (HasType.var 10 _)
            ((HasType.pair (HasType.var 9 A)
              (HasType.pair (HasType.var 11 B)
                (HasType.pair (HasType.var 12 C) (HasType.var 2 D) (by simp [ctxValid_cons_iff]))
                (by simp [ctxValid_cons_iff]))
              (by simp [ctxValid_cons_iff])).perm (perm_4_rot1 _ _ _ _))
            (by simp [ctxValid_cons_iff])).perm (perm_swap12_3 _ _ _)) (by simp [ctxValid_cons_iff])
        have hsub2 : Term.subst (chip := chip)
            (Term.subst (Term.mkLetPair 11 12 (.fvar 10)
              (.pair (.fvar 9) (.pair (.fvar 11) (.pair (.fvar 12) (.fvar 2)))))
              9 (.fvar 5)) 10 (.pair (.fvar 6) (.fvar 4)) =
            Term.mkLetPair 11 12 (.pair (.fvar 6) (.fvar 4))
              (.pair (.fvar 5) (.pair (.fvar 11) (.pair (.fvar 12) (.fvar 2)))) := by
          simp [Term.mkLetPair_eq]
        rw [hsub2] at hb2
        have hb3 := (defEq_beta_pair0 (Θ := [(5, 0, A), (2, 0, D)]) 11 12 (by decide)
          (by simp) (HasType.var 6 B) (HasType.var 4 C)
          ((HasType.pair (HasType.var 5 A)
            (HasType.pair (HasType.var 11 B)
              (HasType.pair (HasType.var 12 C) (HasType.var 2 D) (by simp [ctxValid_cons_iff]))
              (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff])).perm (perm_4_rot1 _ _ _ _))
          (by simp [ctxValid_cons_iff])).perm (perm_4_rot1 _ _ _ _).symm
        have hsub3 : Term.subst (chip := chip)
            (Term.subst (.pair (.fvar 5) (.pair (.fvar 11) (.pair (.fvar 12) (.fvar 2))))
              11 (.fvar 6)) 12 (.fvar 4) =
            .pair (.fvar 5) (.pair (.fvar 6) (.pair (.fvar 4) (.fvar 2))) := by
          simp
        rw [hsub3] at hb3
        exact hb1.trans (hb2.trans hb3)
      have hf' : DefEq chip [(1, 0, .tensor (.tensor A B) C), (2, 0, D)]
          (Term.subst midTerm 0
            (.pair (Term.mkLetPair 3 4 (.fvar 1)
              (Term.mkLetPair 5 6 (.fvar 3) (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 4)))))
              (.fvar 2)))
          (Term.subst midTerm 0
            (Term.mkLetPair 3 4 (.fvar 1)
              (Term.mkLetPair 5 6 (.fvar 3)
                (.pair (.pair (.fvar 5) (.pair (.fvar 6) (.fvar 4))) (.fvar 2)))))
          (.tensor A (.tensor B (.tensor C D))) := by
        simpa [shiftCtx_zero] using hf
      exact hf'.trans
        (hp1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 1 _))
          (hp2.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 3 _))
            hred (by simp [ctxValid_cons_iff]))) (by simp [ctxValid_cons_iff])))
    exact h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _)) h2
      (by simp [ctxValid_cons_iff]))
  exact (hLHS1.trans hLHS2).trans hRHS.symm

lemma syntaxTriangle (A B : Ty chip) :
    SyntaxHom.comp (syntaxAssocHom A .unit B)
      (syntaxTensorHom (SyntaxHom.id A) (syntaxLeftUnitorHom B)) =
      syntaxTensorHom (syntaxRightUnitorHom A) (SyntaxHom.id B) := by
  apply SyntaxHom.sound
  let canon : Term chip :=
    Term.mkLetPair 1 2 (.fvar 0)
      (Term.mkLetPair 3 4 (.fvar 1) (.letUnit (.fvar 4) (.pair (.fvar 3) (.fvar 2))))
  have hLHS : DefEq chip [(0, 0, .tensor (.tensor A .unit) B)]
      (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxLeftUnitorHomTerm chip)) 0
        (syntaxAssocHomTerm chip))
      canon (.tensor A B) := by
    have h1 : DefEq chip [(0, 0, .tensor (.tensor A .unit) B)]
        (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxLeftUnitorHomTerm chip)) 0
          (syntaxAssocHomTerm chip))
        (Term.mkLetPair 1 2 (.fvar 0)
          (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxLeftUnitorHomTerm chip)) 0
            (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))))))
        (.tensor A B) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        (hasType_mkLetPair0 (by decide) (HasType.var 1 _)
          (HasType.pair (HasType.var 3 A)
            (HasType.pair (HasType.var 4 .unit) (HasType.var 2 B) (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff]))
        (hasType_syntaxTensorTerm (HasType.var 0 A) (hasType_syntaxLeftUnitorHomTerm B))
        (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(1, 0, .tensor A .unit), (2, 0, B)]
        (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxLeftUnitorHomTerm chip)) 0
          (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))))
        (Term.mkLetPair 3 4 (.fvar 1)
          (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxLeftUnitorHomTerm chip)) 0
            (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))))) (.tensor A B) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 1 _)
        (HasType.pair (HasType.var 3 A)
          (HasType.pair (HasType.var 4 .unit) (HasType.var 2 B) (by simp [ctxValid_cons_iff]))
          (by simp [ctxValid_cons_iff]))
        (hasType_syntaxTensorTerm (HasType.var 0 A) (hasType_syntaxLeftUnitorHomTerm B))
        (by simp [ctxValid_cons_iff])
    have h3 : DefEq chip [(3, 0, A), (4, 0, .unit), (2, 0, B)]
        (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxLeftUnitorHomTerm chip)) 0
          (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))))
        (.letUnit (.fvar 4) (.pair (.fvar 3) (.fvar 2))) (.tensor A B) := by
      have ha : syntaxTensorTerm (.fvar 0) (syntaxLeftUnitorHomTerm chip) =
          Term.mkLetPair 5 6 (.fvar 0)
            (.pair (.fvar 5) (Term.mkLetPair 7 8 (.fvar 6) (.letUnit (.fvar 7) (.fvar 8)))) := by
        simp [syntaxTensorTerm_eq, syntaxLeftUnitorHomTerm_eq, Term.mkLetPair_eq]
      rw [ha]
      have hsub : Term.subst (chip := chip)
          (Term.mkLetPair 5 6 (.fvar 0)
            (.pair (.fvar 5) (Term.mkLetPair 7 8 (.fvar 6) (.letUnit (.fvar 7) (.fvar 8)))))
          0 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))) =
          Term.mkLetPair 5 6 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))
            (.pair (.fvar 5) (Term.mkLetPair 7 8 (.fvar 6) (.letUnit (.fvar 7) (.fvar 8)))) := by
        simp [Term.mkLetPair_eq]
      rw [hsub]
      have hb1 := defEq_beta_pair0 (Θ := []) 5 6 (by decide) (by simp)
        (HasType.var 3 A)
        (HasType.pair (HasType.var 4 .unit) (HasType.var 2 B) (by simp [ctxValid_cons_iff]))
        (HasType.pair (HasType.var 5 A)
          (hasType_mkLetPair0 (by decide) (HasType.var 6 _)
            (hasType_letUnit0 (HasType.var 7 .unit) (HasType.var 8 B) (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff]))
              (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff])
      have hsub1 : Term.subst (chip := chip)
          (Term.subst (.pair (.fvar 5)
            (Term.mkLetPair 7 8 (.fvar 6) (.letUnit (.fvar 7) (.fvar 8)))) 5 (.fvar 3))
          6 (.pair (.fvar 4) (.fvar 2)) =
          .pair (.fvar 3)
            (Term.mkLetPair 7 8 (.pair (.fvar 4) (.fvar 2)) (.letUnit (.fvar 7) (.fvar 8))) := by
        simp [Term.mkLetPair_eq]
      rw [hsub1] at hb1
      have hb2 := defEq_beta_pair0 (Θ := []) 7 8 (by decide) (by simp)
        (HasType.var 4 .unit) (HasType.var 2 B)
        (hasType_letUnit0 (HasType.var 7 .unit) (HasType.var 8 B) (by simp [ctxValid_cons_iff]))
        (by simp [ctxValid_cons_iff])
      have hsub2 : Term.subst (chip := chip)
          (Term.subst (.letUnit (.fvar 7) (.fvar 8)) 7 (.fvar 4)) 8 (.fvar 2) =
          .letUnit (.fvar 4) (.fvar 2) := by
        simp
      rw [hsub2] at hb2
      have hcu : DefEq chip [(3, 0, A), (4, 0, .unit), (2, 0, B)]
          (.pair (.fvar 3) (.letUnit (.fvar 4) (.fvar 2)))
          (.letUnit (.fvar 4) (.pair (.fvar 3) (.fvar 2))) (.tensor A B) := by
        have h0 := DefEq.comm_unit_pair_r 0 (HasType.var 4 .unit)
          (HasType.var 3 A) (HasType.var 2 B) (by simp [ctxValid_cons_iff])
        simpa [shiftCtx_zero] using (h0.perm (perm_swap12_3 _ _ _)).symm
      exact hb1.trans ((DefEq.pair_cong (DefEq.refl (HasType.var 3 A)) hb2
        (by simp [ctxValid_cons_iff])).trans hcu)
    exact h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
      (h2.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 1 _)) h3
        (by simp [ctxValid_cons_iff]))) (by simp [ctxValid_cons_iff]))
  have hRHS : DefEq chip [(0, 0, .tensor (.tensor A .unit) B)]
      (syntaxTensorTerm (syntaxRightUnitorHomTerm chip) (.fvar 0)) canon (.tensor A B) := by
    have hbody : DefEq chip [(1, 0, .tensor A .unit), (2, 0, B)]
        (.pair (Term.subst (syntaxRightUnitorHomTerm chip) 0 (.fvar 1)) (.fvar 2))
        (Term.mkLetPair 3 4 (.fvar 1) (.letUnit (.fvar 4) (.pair (.fvar 3) (.fvar 2))))
        (.tensor A B) := by
      have hsr : Term.subst (syntaxRightUnitorHomTerm chip) 0 (.fvar 1) =
          Term.mkLetPair 3 4 (.fvar 1) (.letUnit (.fvar 4) (.fvar 3)) := by
        simp [syntaxRightUnitorHomTerm_eq, Term.mkLetPair_eq]
      rw [hsr]
      have hcp : DefEq chip [(1, 0, .tensor A .unit), (2, 0, B)]
          (.pair (Term.mkLetPair 3 4 (.fvar 1) (.letUnit (.fvar 4) (.fvar 3))) (.fvar 2))
          (Term.mkLetPair 3 4 (.fvar 1) (.pair (.letUnit (.fvar 4) (.fvar 3)) (.fvar 2)))
          (.tensor A B) := by
        have h0 := DefEq.comm_pair_pair_l 0 3 4 (by decide)
          (HasType.var 1 (.tensor A .unit))
          ((hasType_letUnit0 (HasType.var 4 .unit) (HasType.var 3 A)
            (by simp [ctxValid_cons_iff])).perm
            (perm_swap2 _ _))
          (HasType.var 2 B) (by simp) (by simp) (by simp [ctxValid_cons_iff])
        simpa [shiftCtx_zero] using h0.symm
      have hcu : DefEq chip [(3, 0, A), (4, 0, .unit), (2, 0, B)]
          (.pair (.letUnit (.fvar 4) (.fvar 3)) (.fvar 2))
          (.letUnit (.fvar 4) (.pair (.fvar 3) (.fvar 2))) (.tensor A B) := by
        have h0 := DefEq.comm_unit_pair_l 0 (HasType.var 4 .unit)
          (HasType.var 3 A) (HasType.var 2 B) (by simp [ctxValid_cons_iff])
        simpa [shiftCtx_zero] using (h0.perm (perm_swap12_3 _ _ _)).symm
      exact hcp.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 1 _))
        hcu (by simp [ctxValid_cons_iff]))
    rw [syntaxTensorTerm_eq]
    exact defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _)) hbody
      (by simp [ctxValid_cons_iff])
  exact hLHS.trans hRHS.symm

/-- Monoidal category structure on `Ty chip` (`main.tex:503-511`). -/
@[instance_reducible, expose] def syntaxMon (chip : QuantumChip.{u}) :
    MonoidalCategory (Ty chip) where
  tensorObj := Ty.tensor
  tensorUnit := Ty.unit
  tensorHom := syntaxTensorHom
  whiskerLeft A _ _ g := syntaxTensorHom (SyntaxHom.id A) g
  whiskerRight f B := syntaxTensorHom f (SyntaxHom.id B)
  associator A B C :=
    { hom := syntaxAssocHom A B C
      inv := syntaxAssocInv A B C
      hom_inv_id := syntaxAssoc_hom_inv_id A B C
      inv_hom_id := syntaxAssoc_inv_hom_id A B C }
  leftUnitor A :=
    { hom := syntaxLeftUnitorHom A
      inv := syntaxLeftUnitorInv A
      hom_inv_id := syntaxLeftUnitor_hom_inv_id A
      inv_hom_id := syntaxLeftUnitor_inv_hom_id A }
  rightUnitor A :=
    { hom := syntaxRightUnitorHom A
      inv := syntaxRightUnitorInv A
      hom_inv_id := syntaxRightUnitor_hom_inv_id A
      inv_hom_id := syntaxRightUnitor_inv_hom_id A }
  tensorHom_def f g := by
    change syntaxTensorHom f g =
      SyntaxHom.comp (syntaxTensorHom f (SyntaxHom.id _)) (syntaxTensorHom (SyntaxHom.id _) g)
    rw [syntaxTensorHom_comp, SyntaxHom.comp_id, SyntaxHom.id_comp]
  id_tensorHom_id := syntaxTensorHom_id
  tensorHom_comp_tensorHom := syntaxTensorHom_comp
  whiskerLeft_id := syntaxTensorHom_id
  id_whiskerRight := syntaxTensorHom_id
  associator_naturality f₁ f₂ f₃ := syntaxAssoc_naturality f₁ f₂ f₃
  leftUnitor_naturality f := syntaxLeftUnitor_naturality f
  rightUnitor_naturality f := syntaxRightUnitor_naturality f
  pentagon := syntaxPentagon
  triangle := syntaxTriangle

attribute [local instance] syntaxMon

lemma syntaxBraiding_self (A B : Ty chip) :
    SyntaxHom.comp (syntaxBraidingHom A B) (syntaxBraidingHom B A) =
      SyntaxHom.id (.tensor A B) := by
  apply SyntaxHom.sound
  have h1 : DefEq chip [(0, 0, .tensor A B)]
      (Term.subst (syntaxBraidingTerm chip) 0 (syntaxBraidingTerm chip))
      (Term.mkLetPair 1 2 (.fvar 0)
        (Term.subst (syntaxBraidingTerm chip) 0 (.pair (.fvar 2) (.fvar 1)))) (.tensor A B) :=
    DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
      ((HasType.pair (HasType.var 2 B) (HasType.var 1 A) (by simp [ctxValid_cons_iff])).perm
        (perm_swap2 _ _))
      (hasType_syntaxBraidingTerm B A) (by simp [ctxValid_cons_iff])
  have h2 : DefEq chip [(1, 0, A), (2, 0, B)]
      (Term.subst (syntaxBraidingTerm chip) 0 (.pair (.fvar 2) (.fvar 1)))
      (.pair (.fvar 1) (.fvar 2)) (.tensor A B) := by
    rw [syntaxBraidingTerm_alpha 3 4 (by decide)]
    have hsub : Term.subst (chip := chip)
        (Term.mkLetPair 3 4 (.fvar 0) (.pair (.fvar 4) (.fvar 3))) 0
        (.pair (.fvar 2) (.fvar 1)) =
        Term.mkLetPair 3 4 (.pair (.fvar 2) (.fvar 1)) (.pair (.fvar 4) (.fvar 3)) := by
      simp [Term.mkLetPair_eq]
    rw [hsub]
    have hb := (defEq_beta_pair0 (Θ := []) 3 4 (by decide) (by simp)
      (HasType.var 2 B) (HasType.var 1 A)
      ((HasType.pair (HasType.var 4 A) (HasType.var 3 B) (by simp [ctxValid_cons_iff])).perm
        (perm_swap2 _ _))
      (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)
    have hs : Term.subst (chip := chip)
        (Term.subst (.pair (.fvar 4) (.fvar 3)) 3 (.fvar 2)) 4 (.fvar 1) =
        .pair (.fvar 1) (.fvar 2) := by
      simp
    rw [hs] at hb
    exact hb
  exact h1.trans ((defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _)) h2
    (by simp [ctxValid_cons_iff])).trans (DefEq.eta_pair_mk (by decide) (HasType.var 0 _)))

lemma syntaxBraiding_naturality_left {A₁ B₁ : Ty chip} (f : SyntaxHom chip A₁ B₁)
    (A₂ : Ty chip) :
    SyntaxHom.comp (syntaxTensorHom f (SyntaxHom.id A₂)) (syntaxBraidingHom B₁ A₂) =
      SyntaxHom.comp (syntaxBraidingHom A₁ A₂) (syntaxTensorHom (SyntaxHom.id A₂) f) := by
  refine Quotient.inductionOn f fun ⟨t, ht⟩ ↦ ?_
  apply SyntaxHom.sound
  have ht1 := ht.rename_single (y := 1)
  have hL1 : DefEq chip [(0, 0, .tensor A₁ A₂)]
      (Term.subst (syntaxBraidingTerm chip) 0 (syntaxTensorTerm t (.fvar 0)))
      (Term.mkLetPair 1 2 (.fvar 0)
        (Term.subst (syntaxBraidingTerm chip) 0 (.pair (Term.subst t 0 (.fvar 1)) (.fvar 2))))
      (.tensor A₂ B₁) :=
    DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
      (HasType.pair ht1 (HasType.var 2 A₂) (by simp [ctxValid_cons_iff]))
      (hasType_syntaxBraidingTerm B₁ A₂) (by simp [ctxValid_cons_iff])
  have hL2 : DefEq chip [(1, 0, A₁), (2, 0, A₂)]
      (Term.subst (syntaxBraidingTerm chip) 0 (.pair (Term.subst t 0 (.fvar 1)) (.fvar 2)))
      (.pair (.fvar 2) (Term.subst t 0 (.fvar 1))) (.tensor A₂ B₁) := by
    rw [syntaxBraidingTerm_alpha 3 4 (by decide)]
    rw [Term.subst_mkLetPair (by decide) (by decide)
      (by simp [ht1.fvSet_eq_ctxVarSet])
      (by simp [ht1.fvSet_eq_ctxVarSet])]
    simp only [Term.subst_pair, Term.subst_fvar, ↓reduceIte, show (3 : Var) ≠ 0 by decide,
      show (4 : Var) ≠ 0 by decide]
    have hb := defEq_beta_pair0 (Θ := []) 3 4 (by decide) (by simp)
      ht1 (HasType.var 2 A₂)
      ((HasType.pair (HasType.var 4 A₂) (HasType.var 3 B₁) (by simp [ctxValid_cons_iff])).perm
        (perm_swap2 _ _)) (by simp [ctxValid_cons_iff])
    have hs : Term.subst (chip := chip)
        (Term.subst (.pair (.fvar 4) (.fvar 3)) 3 (Term.subst t 0 (.fvar 1)))
        4 (.fvar 2) = .pair (.fvar 2) (Term.subst t 0 (.fvar 1)) := by
      simp only [Term.subst_pair, Term.subst_fvar, ↓reduceIte, show (4 : Var) ≠ 3 by decide]
      congr 1
      exact Term.subst_eq_of_notMem (by rw [ht1.fvSet_eq_ctxVarSet]; simp)
    rw [hs] at hb
    exact hb
  have hR1 : DefEq chip [(0, 0, .tensor A₁ A₂)]
      (Term.subst (syntaxTensorTerm (.fvar 0) t) 0 (syntaxBraidingTerm chip))
      (Term.mkLetPair 1 2 (.fvar 0)
        (Term.subst (syntaxTensorTerm (.fvar 0) t) 0 (.pair (.fvar 2) (.fvar 1))))
      (.tensor A₂ B₁) :=
    DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
      ((HasType.pair (HasType.var 2 A₂) (HasType.var 1 A₁) (by simp [ctxValid_cons_iff])).perm
        (perm_swap2 _ _))
      (hasType_syntaxTensorTerm (HasType.var 0 A₂) ht) (by simp [ctxValid_cons_iff])
  have hR2 : DefEq chip [(1, 0, A₁), (2, 0, A₂)]
      (Term.subst (syntaxTensorTerm (.fvar 0) t) 0 (.pair (.fvar 2) (.fvar 1)))
      (.pair (.fvar 2) (Term.subst t 0 (.fvar 1))) (.tensor A₂ B₁) := by
    have ht4 := ht.rename_single (y := 4)
    rw [syntaxTensorTerm_alpha (HasType.var 0 A₂) ht (a := 3) (b := 4) (by decide) (by decide),
      Term.subst_mkLetPair (by decide) (by decide) (by simp) (by simp)]
    rw [show Term.subst (chip := chip) (.fvar 0) 0 (.fvar 3) = .fvar 3 by simp]
    have hfix : Term.subst (.pair (.fvar 3) (Term.subst t 0 (.fvar 4))) 0
        (.pair (.fvar 2) (.fvar 1)) = .pair (.fvar 3) (Term.subst t 0 (.fvar 4)) :=
      Term.subst_eq_of_notMem (by simp [ht4.fvSet_eq_ctxVarSet])
    rw [hfix]
    simp only [Term.subst_fvar, ↓reduceIte]
    have hb := (defEq_beta_pair0 (Θ := []) 3 4 (by decide) (by simp)
      (HasType.var 2 A₂) (HasType.var 1 A₁)
      (HasType.pair (HasType.var 3 A₂) ht4 (by simp [ctxValid_cons_iff]))
      (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)
    have hs : Term.subst (chip := chip)
        (Term.subst (.pair (.fvar 3) (Term.subst t 0 (.fvar 4))) 3 (.fvar 2))
        4 (.fvar 1) = .pair (.fvar 2) (Term.subst t 0 (.fvar 1)) := by
      simp only [Term.subst_pair, Term.subst_fvar, ↓reduceIte, show (2 : Var) ≠ 4 by decide]
      congr 1
      rw [Term.subst_eq_of_notMem (x := 3) (by rw [ht4.fvSet_eq_ctxVarSet]; simp),
        Term.subst_subst_fvar_fresh (by rw [ht.fvSet_eq_ctxVarSet]; simp)]
    rw [hs] at hb
    exact hb
  exact (hL1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _)) hL2
    (by simp [ctxValid_cons_iff]))).trans
    (hR1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _)) hR2
      (by simp [ctxValid_cons_iff]))).symm

lemma syntaxBraiding_naturality_right (A₁ : Ty chip) {A₂ B₂ : Ty chip}
    (g : SyntaxHom chip A₂ B₂) :
    SyntaxHom.comp (syntaxTensorHom (SyntaxHom.id A₁) g) (syntaxBraidingHom A₁ B₂) =
      SyntaxHom.comp (syntaxBraidingHom A₁ A₂) (syntaxTensorHom g (SyntaxHom.id A₁)) := by
  have h := congrArg (fun k ↦ SyntaxHom.comp (syntaxBraidingHom A₁ A₂)
      (SyntaxHom.comp k (syntaxBraidingHom A₁ B₂)))
    (syntaxBraiding_naturality_left g A₁)
  simp only [← SyntaxHom.comp_assoc] at h
  rw [syntaxBraiding_self, SyntaxHom.id_comp] at h
  rw [SyntaxHom.comp_assoc _ (syntaxBraidingHom B₂ A₁), syntaxBraiding_self,
    SyntaxHom.comp_id] at h
  exact h.symm

lemma syntaxHexagonForward (A B C : Ty chip) :
    SyntaxHom.comp (syntaxAssocHom A B C)
      (SyntaxHom.comp (syntaxBraidingHom A (.tensor B C)) (syntaxAssocHom B C A)) =
      SyntaxHom.comp (syntaxTensorHom (syntaxBraidingHom A B) (SyntaxHom.id C))
        (SyntaxHom.comp (syntaxAssocHom B A C)
          (syntaxTensorHom (SyntaxHom.id B) (syntaxBraidingHom A C))) := by
  apply SyntaxHom.sound
  let canon : Term chip :=
    Term.mkLetPair 1 2 (.fvar 0)
      (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 4) (.pair (.fvar 2) (.fvar 3))))
  have hL_bc : DefEq chip [(0, 0, .tensor A (.tensor B C))]
      (Term.subst (syntaxAssocHomTerm chip) 0 (syntaxBraidingTerm chip))
      (Term.mkLetPair 5 6 (.fvar 0)
        (Term.mkLetPair 7 8 (.fvar 6) (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 5)))))
      (.tensor B (.tensor C A)) := by
    rw [syntaxBraidingTerm_alpha 5 6 (by decide)]
    have h1 : DefEq chip [(0, 0, .tensor A (.tensor B C))]
        (Term.subst (syntaxAssocHomTerm chip) 0
          (Term.mkLetPair 5 6 (.fvar 0) (.pair (.fvar 6) (.fvar 5))))
        (Term.mkLetPair 5 6 (.fvar 0)
          (Term.subst (syntaxAssocHomTerm chip) 0 (.pair (.fvar 6) (.fvar 5))))
        (.tensor B (.tensor C A)) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        ((HasType.pair (HasType.var 6 _) (HasType.var 5 A) (by simp [ctxValid_cons_iff])).perm
          (perm_swap2 _ _))
        (hasType_syntaxAssocHomTerm B C A) (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(5, 0, A), (6, 0, .tensor B C)]
        (Term.subst (syntaxAssocHomTerm chip) 0 (.pair (.fvar 6) (.fvar 5)))
        (Term.mkLetPair 7 8 (.fvar 6) (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 5))))
        (.tensor B (.tensor C A)) := by
      have ha : syntaxAssocHomTerm chip =
          Term.mkLetPair 9 10 (.fvar 0)
            (Term.mkLetPair 7 8 (.fvar 9) (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 10)))) := by
        simp [syntaxAssocHomTerm_eq, Term.mkLetPair_eq]
      rw [ha]
      have hsub : Term.subst (chip := chip)
          (Term.mkLetPair 9 10 (.fvar 0)
            (Term.mkLetPair 7 8 (.fvar 9) (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 10)))))
          0 (.pair (.fvar 6) (.fvar 5)) =
          Term.mkLetPair 9 10 (.pair (.fvar 6) (.fvar 5))
            (Term.mkLetPair 7 8 (.fvar 9) (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 10)))) := by
        simp [Term.mkLetPair_eq]
      rw [hsub]
      have hb := (defEq_beta_pair0 (Θ := []) 9 10 (by decide) (by simp)
        (HasType.var 6 (.tensor B C)) (HasType.var 5 A)
        (hasType_mkLetPair0 (by decide) (HasType.var 9 _)
          (HasType.pair (HasType.var 7 B)
            (HasType.pair (HasType.var 8 C) (HasType.var 10 A) (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff]))
              (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)
      have hs : Term.subst (chip := chip)
          (Term.subst (Term.mkLetPair 7 8 (.fvar 9) (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 10))))
            9 (.fvar 6)) 10 (.fvar 5) =
          Term.mkLetPair 7 8 (.fvar 6) (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 5))) := by
        simp [Term.mkLetPair_eq]
      rw [hs] at hb
      exact hb
    exact h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _)) h2
      (by simp [ctxValid_cons_iff]))
  let lMid : Term chip :=
    Term.mkLetPair 5 6 (.fvar 0)
      (Term.mkLetPair 7 8 (.fvar 6) (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 5))))
  have hLHS : DefEq chip [(0, 0, .tensor (.tensor A B) C)]
      (Term.subst (Term.subst (syntaxAssocHomTerm chip) 0 (syntaxBraidingTerm chip)) 0
        (syntaxAssocHomTerm chip))
      canon (.tensor B (.tensor C A)) := by
    have hs1 := DefEq.subst_single (hasType_syntaxAssocHomTerm A B C) hL_bc
    have h1 : DefEq chip [(0, 0, .tensor (.tensor A B) C)]
        (Term.subst lMid 0 (syntaxAssocHomTerm chip))
        (Term.mkLetPair 1 2 (.fvar 0)
          (Term.subst lMid 0
            (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))))))
        (.tensor B (.tensor C A)) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        (hasType_mkLetPair0 (by decide) (HasType.var 1 _)
          (HasType.pair (HasType.var 3 A)
            (HasType.pair (HasType.var 4 B) (HasType.var 2 C) (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff]))
        hL_bc.hasType_right (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(1, 0, .tensor A B), (2, 0, C)]
        (Term.subst lMid 0
          (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))))
        (Term.mkLetPair 3 4 (.fvar 1)
          (Term.subst lMid 0 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))))
        (.tensor B (.tensor C A)) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 1 _)
        (HasType.pair (HasType.var 3 A)
          (HasType.pair (HasType.var 4 B) (HasType.var 2 C) (by simp [ctxValid_cons_iff]))
          (by simp [ctxValid_cons_iff]))
        hL_bc.hasType_right (by simp [ctxValid_cons_iff])
    have h3 : DefEq chip [(3, 0, A), (4, 0, B), (2, 0, C)]
        (Term.subst lMid 0 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))))
        (.pair (.fvar 4) (.pair (.fvar 2) (.fvar 3))) (.tensor B (.tensor C A)) := by
      have hsub : Term.subst lMid 0 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))) =
          Term.mkLetPair 5 6 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))
            (Term.mkLetPair 7 8 (.fvar 6) (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 5)))) := by
        simp [lMid, Term.mkLetPair_eq]
      rw [hsub]
      have hb1 := defEq_beta_pair0 (Θ := []) 5 6 (by decide) (by simp)
        (HasType.var 3 A) (HasType.pair (HasType.var 4 B) (HasType.var 2 C)
          (by simp [ctxValid_cons_iff]))
        ((hasType_mkLetPair0 (by decide) (HasType.var 6 _)
          (HasType.pair (HasType.var 7 B)
            (HasType.pair (HasType.var 8 C) (HasType.var 5 A) (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
        (by simp [ctxValid_cons_iff])
      have hsub1 : Term.subst (chip := chip)
          (Term.subst (Term.mkLetPair 7 8 (.fvar 6) (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 5))))
            5 (.fvar 3)) 6 (.pair (.fvar 4) (.fvar 2)) =
          Term.mkLetPair 7 8 (.pair (.fvar 4) (.fvar 2))
            (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 3))) := by
        simp [Term.mkLetPair_eq]
      rw [hsub1] at hb1
      have hb2 := (defEq_beta_pair0 (Θ := [(3, 0, A)]) 7 8 (by decide) (by simp)
        (HasType.var 4 B) (HasType.var 2 C)
        (HasType.pair (HasType.var 7 B)
          (HasType.pair (HasType.var 8 C) (HasType.var 3 A) (by simp [ctxValid_cons_iff]))
          (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff])).perm (perm_rot3_r _ _ _)
      have hsub2 : Term.subst (chip := chip)
          (Term.subst (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 3))) 7 (.fvar 4)) 8 (.fvar 2) =
          .pair (.fvar 4) (.pair (.fvar 2) (.fvar 3)) := by
        simp
      rw [hsub2] at hb2
      exact hb1.trans hb2
    exact hs1.trans (h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
      (h2.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 1 _)) h3
        (by simp [ctxValid_cons_iff]))) (by simp [ctxValid_cons_iff])))
  have hR_mid : DefEq chip [(0, 0, .tensor (.tensor B A) C)]
      (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxBraidingTerm chip)) 0
        (syntaxAssocHomTerm chip))
      (Term.mkLetPair 5 6 (.fvar 0)
        (Term.mkLetPair 7 8 (.fvar 5) (.pair (.fvar 7) (.pair (.fvar 6) (.fvar 8)))))
      (.tensor B (.tensor C A)) := by
    have h1 : DefEq chip [(0, 0, .tensor (.tensor B A) C)]
        (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxBraidingTerm chip)) 0
          (syntaxAssocHomTerm chip))
        (Term.mkLetPair 5 6 (.fvar 0)
          (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxBraidingTerm chip)) 0
            (Term.mkLetPair 7 8 (.fvar 5) (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 6))))))
        (.tensor B (.tensor C A)) := by
      rw [syntaxAssocHomTerm_alpha]
      exact DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        (hasType_mkLetPair0 (by decide) (HasType.var 5 _)
          (HasType.pair (HasType.var 7 B)
            (HasType.pair (HasType.var 8 A) (HasType.var 6 C) (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff]))
        (hasType_syntaxTensorTerm (HasType.var 0 B) (hasType_syntaxBraidingTerm A C))
        (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(5, 0, .tensor B A), (6, 0, C)]
        (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxBraidingTerm chip)) 0
          (Term.mkLetPair 7 8 (.fvar 5) (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 6)))))
        (Term.mkLetPair 7 8 (.fvar 5)
          (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxBraidingTerm chip)) 0
            (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 6))))) (.tensor B (.tensor C A)) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 5 _)
        (HasType.pair (HasType.var 7 B)
          (HasType.pair (HasType.var 8 A) (HasType.var 6 C) (by simp [ctxValid_cons_iff]))
          (by simp [ctxValid_cons_iff]))
        (hasType_syntaxTensorTerm (HasType.var 0 B) (hasType_syntaxBraidingTerm A C))
        (by simp [ctxValid_cons_iff])
    have h3 : DefEq chip [(7, 0, B), (8, 0, A), (6, 0, C)]
        (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxBraidingTerm chip)) 0
          (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 6))))
        (.pair (.fvar 7) (.pair (.fvar 6) (.fvar 8))) (.tensor B (.tensor C A)) := by
      have ha : syntaxTensorTerm (.fvar 0) (syntaxBraidingTerm chip) =
          Term.mkLetPair 9 10 (.fvar 0)
            (.pair (.fvar 9) (Term.mkLetPair 11 12 (.fvar 10) (.pair (.fvar 12) (.fvar 11)))) := by
        simp [syntaxTensorTerm_eq, syntaxBraidingTerm_eq, Term.mkLetPair_eq]
      rw [ha]
      have hsub : Term.subst (chip := chip)
          (Term.mkLetPair 9 10 (.fvar 0)
            (.pair (.fvar 9) (Term.mkLetPair 11 12 (.fvar 10) (.pair (.fvar 12) (.fvar 11)))))
          0 (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 6))) =
          Term.mkLetPair 9 10 (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 6)))
            (.pair (.fvar 9) (Term.mkLetPair 11 12 (.fvar 10) (.pair (.fvar 12) (.fvar 11)))) := by
        simp [Term.mkLetPair_eq]
      rw [hsub]
      have hb1 := defEq_beta_pair0 (Θ := []) 9 10 (by decide) (by simp)
        (HasType.var 7 B) (HasType.pair (HasType.var 8 A) (HasType.var 6 C)
          (by simp [ctxValid_cons_iff]))
        (HasType.pair (HasType.var 9 B)
          (hasType_mkLetPair0 (by decide) (HasType.var 10 _)
            ((HasType.pair (HasType.var 12 C) (HasType.var 11 A) (by simp [ctxValid_cons_iff])).perm
              (perm_swap2 _ _)) (by simp [ctxValid_cons_iff]))
                (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff])
      have hsub1 : Term.subst (chip := chip)
          (Term.subst (.pair (.fvar 9)
            (Term.mkLetPair 11 12 (.fvar 10) (.pair (.fvar 12) (.fvar 11)))) 9 (.fvar 7))
          10 (.pair (.fvar 8) (.fvar 6)) =
          .pair (.fvar 7)
            (Term.mkLetPair 11 12 (.pair (.fvar 8) (.fvar 6)) (.pair (.fvar 12) (.fvar 11))) := by
        simp [Term.mkLetPair_eq]
      rw [hsub1] at hb1
      have hb2 := defEq_beta_pair0 (Θ := []) 11 12 (by decide) (by simp)
        (HasType.var 8 A) (HasType.var 6 C)
        ((HasType.pair (HasType.var 12 C) (HasType.var 11 A) (by simp [ctxValid_cons_iff])).perm
          (perm_swap2 _ _)) (by simp [ctxValid_cons_iff])
      have hsub2 : Term.subst (chip := chip)
          (Term.subst (.pair (.fvar 12) (.fvar 11)) 11 (.fvar 8)) 12 (.fvar 6) =
          .pair (.fvar 6) (.fvar 8) := by
        simp
      rw [hsub2] at hb2
      have hpc : DefEq chip [(7, 0, B), (8, 0, A), (6, 0, C)]
          (.pair (.fvar 7)
            (Term.mkLetPair 11 12 (.pair (.fvar 8) (.fvar 6)) (.pair (.fvar 12) (.fvar 11))))
          (.pair (.fvar 7) (.pair (.fvar 6) (.fvar 8))) (.tensor B (.tensor C A)) :=
        DefEq.pair_cong (DefEq.refl (HasType.var 7 B)) hb2 (by simp [ctxValid_cons_iff])
      exact hb1.trans hpc
    exact h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
      (h2.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 5 _)) h3
        (by simp [ctxValid_cons_iff]))) (by simp [ctxValid_cons_iff]))
  let rMid : Term chip :=
    Term.mkLetPair 5 6 (.fvar 0)
      (Term.mkLetPair 7 8 (.fvar 5) (.pair (.fvar 7) (.pair (.fvar 6) (.fvar 8))))
  have hRHS : DefEq chip [(0, 0, .tensor (.tensor A B) C)]
      (Term.subst (Term.subst (syntaxTensorTerm (.fvar 0) (syntaxBraidingTerm chip)) 0
        (syntaxAssocHomTerm chip))
        0 (syntaxTensorTerm (syntaxBraidingTerm chip) (.fvar 0)))
      canon (.tensor B (.tensor C A)) := by
    have hs1 := DefEq.subst_single
      (hasType_syntaxTensorTerm (hasType_syntaxBraidingTerm A B) (HasType.var 0 C)) hR_mid
    have h1 : DefEq chip [(0, 0, .tensor (.tensor A B) C)]
        (Term.subst rMid 0 (syntaxTensorTerm (syntaxBraidingTerm chip) (.fvar 0)))
        (Term.mkLetPair 1 2 (.fvar 0)
          (Term.subst rMid 0 (.pair (Term.subst (syntaxBraidingTerm chip) 0 (.fvar 1)) (.fvar 2))))
        (.tensor B (.tensor C A)) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        (HasType.pair (hasType_syntaxBraidingTerm A B).rename_single (HasType.var 2 C)
          (by simp [ctxValid_cons_iff])) hR_mid.hasType_right (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(1, 0, .tensor A B), (2, 0, C)]
        (Term.subst rMid 0 (.pair (Term.subst (syntaxBraidingTerm chip) 0 (.fvar 1)) (.fvar 2)))
        (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 4) (.pair (.fvar 2) (.fvar 3))))
        (.tensor B (.tensor C A)) := by
      have hsb : Term.subst (syntaxBraidingTerm chip) 0 (.fvar 1) =
          Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 4) (.fvar 3)) := by
        simp [syntaxBraidingTerm_eq, Term.mkLetPair_eq]
      rw [hsb]
      have hcp : DefEq chip [(1, 0, .tensor A B), (2, 0, C)]
          (.pair (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 4) (.fvar 3))) (.fvar 2))
          (Term.mkLetPair 3 4 (.fvar 1) (.pair (.pair (.fvar 4) (.fvar 3)) (.fvar 2)))
          (.tensor (.tensor B A) C) := by
        have h0 := DefEq.comm_pair_pair_l 0 3 4 (by decide)
          (HasType.var 1 (.tensor A B))
          ((HasType.pair (HasType.var 4 B) (HasType.var 3 A) (by simp [ctxValid_cons_iff])).perm
            (perm_swap2 _ _))
          (HasType.var 2 C) (by simp) (by simp) (by simp [ctxValid_cons_iff])
        simpa [shiftCtx_zero] using h0.symm
      have hf := DefEq.functionality hcp hR_mid.hasType_right (by simp [ctxValid_cons_iff])
      have hp : DefEq chip [(1, 0, .tensor A B), (2, 0, C)]
          (Term.subst rMid 0
            (Term.mkLetPair 3 4 (.fvar 1) (.pair (.pair (.fvar 4) (.fvar 3)) (.fvar 2))))
          (Term.mkLetPair 3 4 (.fvar 1)
            (Term.subst rMid 0 (.pair (.pair (.fvar 4) (.fvar 3)) (.fvar 2))))
          (.tensor B (.tensor C A)) :=
        DefEq.subst_letPair_single 0 (by decide) (HasType.var 1 _)
          (HasType.pair
            ((HasType.pair (HasType.var 4 B) (HasType.var 3 A) (by simp [ctxValid_cons_iff])).perm
              (perm_swap2 _ _))
            (HasType.var 2 C)
              (by simp [ctxValid_cons_iff])) hR_mid.hasType_right (by simp [ctxValid_cons_iff])
      have hred : DefEq chip [(3, 0, A), (4, 0, B), (2, 0, C)]
          (Term.subst rMid 0 (.pair (.pair (.fvar 4) (.fvar 3)) (.fvar 2)))
          (.pair (.fvar 4) (.pair (.fvar 2) (.fvar 3))) (.tensor B (.tensor C A)) := by
        have hsub : Term.subst rMid 0 (.pair (.pair (.fvar 4) (.fvar 3)) (.fvar 2)) =
            Term.mkLetPair 5 6 (.pair (.pair (.fvar 4) (.fvar 3)) (.fvar 2))
              (Term.mkLetPair 7 8 (.fvar 5) (.pair (.fvar 7) (.pair (.fvar 6) (.fvar 8)))) := by
          simp [rMid, Term.mkLetPair_eq]
        rw [hsub]
        have hb1 := defEq_beta_pair0 (Θ := []) 5 6 (by decide) (by simp)
          ((HasType.pair (HasType.var 4 B) (HasType.var 3 A) (by simp [ctxValid_cons_iff])).perm
            (perm_swap2 _ _))
          (HasType.var 2 C)
          (hasType_mkLetPair0 (by decide) (HasType.var 5 _)
            ((HasType.pair (HasType.var 7 B)
              (HasType.pair (HasType.var 6 C) (HasType.var 8 A) (by simp [ctxValid_cons_iff]))
              (by simp [ctxValid_cons_iff])).perm (perm_swap23 _ _ _))
            (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff])
        have hsub1 : Term.subst (chip := chip)
            (Term.subst (Term.mkLetPair 7 8 (.fvar 5) (.pair (.fvar 7) (.pair (.fvar 6) (.fvar 8))))
              5 (.pair (.fvar 4) (.fvar 3))) 6 (.fvar 2) =
            Term.mkLetPair 7 8 (.pair (.fvar 4) (.fvar 3))
              (.pair (.fvar 7) (.pair (.fvar 2) (.fvar 8))) := by
          simp [Term.mkLetPair_eq]
        rw [hsub1] at hb1
        have hb2 := (defEq_beta_pair0 (Θ := [(2, 0, C)]) 7 8 (by decide) (by simp)
          (HasType.var 4 B) (HasType.var 3 A)
          ((HasType.pair (HasType.var 7 B)
            (HasType.pair (HasType.var 2 C) (HasType.var 8 A) (by simp [ctxValid_cons_iff]))
            (by simp [ctxValid_cons_iff])).perm (perm_swap23 _ _ _))
          (by simp [ctxValid_cons_iff])).perm (perm_swap12_3 _ _ _)
        have hsub2 : Term.subst (chip := chip)
            (Term.subst (.pair (.fvar 7) (.pair (.fvar 2) (.fvar 8))) 7 (.fvar 4)) 8 (.fvar 3) =
            .pair (.fvar 4) (.pair (.fvar 2) (.fvar 3)) := by
          simp
        rw [hsub2] at hb2
        exact hb1.trans hb2
      have hf' : DefEq chip [(1, 0, .tensor A B), (2, 0, C)]
          (Term.subst rMid 0
            (.pair (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 4) (.fvar 3))) (.fvar 2)))
          (Term.subst rMid 0
            (Term.mkLetPair 3 4 (.fvar 1) (.pair (.pair (.fvar 4) (.fvar 3)) (.fvar 2))))
          (.tensor B (.tensor C A)) := by
        simpa [shiftCtx_zero] using hf
      exact hf'.trans
        (hp.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 1 _)) hred
          (by simp [ctxValid_cons_iff])))
    exact hs1.trans (h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
      h2 (by simp [ctxValid_cons_iff])))
  exact hLHS.trans hRHS.symm

lemma syntaxHexagonReverse (A B C : Ty chip) :
    SyntaxHom.comp (syntaxAssocInv A B C)
      (SyntaxHom.comp (syntaxBraidingHom (.tensor A B) C) (syntaxAssocInv C A B)) =
      SyntaxHom.comp (syntaxTensorHom (SyntaxHom.id A) (syntaxBraidingHom B C))
        (SyntaxHom.comp (syntaxAssocInv A C B)
          (syntaxTensorHom (syntaxBraidingHom A C) (SyntaxHom.id B))) := by
  have hfwd := syntaxHexagonForward C A B
  have step1 : SyntaxHom.comp (syntaxAssocInv C A B)
      (SyntaxHom.comp (syntaxAssocHom C A B)
        (SyntaxHom.comp (syntaxBraidingHom C (.tensor A B)) (syntaxAssocHom A B C))) =
      SyntaxHom.comp (syntaxBraidingHom C (.tensor A B)) (syntaxAssocHom A B C) := by
    rw [← SyntaxHom.comp_assoc (syntaxAssocInv C A B), syntaxAssoc_inv_hom_id, SyntaxHom.id_comp]
  have step2 : SyntaxHom.comp (syntaxBraidingHom (.tensor A B) C)
      (SyntaxHom.comp (syntaxBraidingHom C (.tensor A B)) (syntaxAssocHom A B C)) =
      syntaxAssocHom A B C := by
    rw [← SyntaxHom.comp_assoc, syntaxBraiding_self, SyntaxHom.id_comp]
  have step3 : SyntaxHom.comp (syntaxAssocInv A B C) (syntaxAssocHom A B C) =
      SyntaxHom.id (.tensor A (.tensor B C)) := syntaxAssoc_inv_hom_id A B C
  have hL_eq : SyntaxHom.comp (syntaxAssocInv A B C)
      (SyntaxHom.comp (syntaxBraidingHom (.tensor A B) C)
        (SyntaxHom.comp (syntaxAssocInv C A B)
          (SyntaxHom.comp (syntaxAssocHom C A B)
            (SyntaxHom.comp (syntaxBraidingHom C (.tensor A B)) (syntaxAssocHom A B C))))) =
      SyntaxHom.id (.tensor A (.tensor B C)) := by
    rw [step1, step2, step3]
  have hR_eq : SyntaxHom.comp
      (SyntaxHom.comp (syntaxTensorHom (syntaxBraidingHom C A) (SyntaxHom.id B))
        (SyntaxHom.comp (syntaxAssocHom A C B)
          (syntaxTensorHom (SyntaxHom.id A) (syntaxBraidingHom C B))))
      (SyntaxHom.comp (syntaxTensorHom (SyntaxHom.id A) (syntaxBraidingHom B C))
        (SyntaxHom.comp (syntaxAssocInv A C B)
          (syntaxTensorHom (syntaxBraidingHom A C) (SyntaxHom.id B)))) =
      SyntaxHom.id (.tensor (.tensor C A) B) := by
    calc _ = SyntaxHom.comp (syntaxTensorHom (syntaxBraidingHom C A) (SyntaxHom.id B))
          (SyntaxHom.comp (syntaxAssocHom A C B)
            (SyntaxHom.comp
              (SyntaxHom.comp (syntaxTensorHom (SyntaxHom.id A) (syntaxBraidingHom C B))
                (syntaxTensorHom (SyntaxHom.id A) (syntaxBraidingHom B C)))
              (SyntaxHom.comp (syntaxAssocInv A C B)
                (syntaxTensorHom (syntaxBraidingHom A C) (SyntaxHom.id B))))) := by
          simp only [SyntaxHom.comp_assoc]
      _ = SyntaxHom.comp (syntaxTensorHom (syntaxBraidingHom C A) (SyntaxHom.id B))
          (SyntaxHom.comp (syntaxAssocHom A C B)
            (SyntaxHom.comp (syntaxAssocInv A C B)
              (syntaxTensorHom (syntaxBraidingHom A C) (SyntaxHom.id B)))) := by
          rw [syntaxTensorHom_comp, SyntaxHom.id_comp, syntaxBraiding_self, syntaxTensorHom_id,
            SyntaxHom.id_comp]
      _ = SyntaxHom.comp (syntaxTensorHom (syntaxBraidingHom C A) (SyntaxHom.id B))
          (syntaxTensorHom (syntaxBraidingHom A C) (SyntaxHom.id B)) := by
          rw [← SyntaxHom.comp_assoc (syntaxAssocHom A C B), syntaxAssoc_hom_inv_id,
            SyntaxHom.id_comp]
      _ = SyntaxHom.id (.tensor (.tensor C A) B) := by
          rw [syntaxTensorHom_comp, syntaxBraiding_self, SyntaxHom.id_comp, syntaxTensorHom_id]
  calc SyntaxHom.comp (syntaxAssocInv A B C)
        (SyntaxHom.comp (syntaxBraidingHom (.tensor A B) C) (syntaxAssocInv C A B))
      = SyntaxHom.comp
          (SyntaxHom.comp (syntaxAssocInv A B C)
            (SyntaxHom.comp (syntaxBraidingHom (.tensor A B) C) (syntaxAssocInv C A B)))
          (SyntaxHom.id (.tensor (.tensor C A) B)) := (SyntaxHom.comp_id _).symm
    _ = SyntaxHom.comp
          (SyntaxHom.comp (syntaxAssocInv A B C)
            (SyntaxHom.comp (syntaxBraidingHom (.tensor A B) C) (syntaxAssocInv C A B)))
          (SyntaxHom.comp
            (SyntaxHom.comp (syntaxTensorHom (syntaxBraidingHom C A) (SyntaxHom.id B))
              (SyntaxHom.comp (syntaxAssocHom A C B)
                (syntaxTensorHom (SyntaxHom.id A) (syntaxBraidingHom C B))))
            (SyntaxHom.comp (syntaxTensorHom (SyntaxHom.id A) (syntaxBraidingHom B C))
              (SyntaxHom.comp (syntaxAssocInv A C B)
                (syntaxTensorHom (syntaxBraidingHom A C) (SyntaxHom.id B))))) := by
        rw [← hR_eq]
    _ = SyntaxHom.comp
          (SyntaxHom.comp (syntaxAssocInv A B C)
            (SyntaxHom.comp (syntaxBraidingHom (.tensor A B) C)
              (SyntaxHom.comp (syntaxAssocInv C A B)
                (SyntaxHom.comp (syntaxAssocHom C A B)
                  (SyntaxHom.comp (syntaxBraidingHom C (.tensor A B)) (syntaxAssocHom A B C))))))
          (SyntaxHom.comp (syntaxTensorHom (SyntaxHom.id A) (syntaxBraidingHom B C))
            (SyntaxHom.comp (syntaxAssocInv A C B)
              (syntaxTensorHom (syntaxBraidingHom A C) (SyntaxHom.id B)))) := by
        rw [← hfwd]; simp only [SyntaxHom.comp_assoc]
    _ = SyntaxHom.comp (syntaxTensorHom (SyntaxHom.id A) (syntaxBraidingHom B C))
          (SyntaxHom.comp (syntaxAssocInv A C B)
            (syntaxTensorHom (syntaxBraidingHom A C) (SyntaxHom.id B))) := by
        rw [hL_eq, SyntaxHom.id_comp]

/-- Symmetric monoidal category structure on `Ty chip` (`main.tex:493-511`). -/
@[instance_reducible, expose] def syntaxSym (chip : QuantumChip.{u}) :
    SymmetricCategory (Ty chip) where
  braiding A B :=
    { hom := syntaxBraidingHom A B
      inv := syntaxBraidingHom B A
      hom_inv_id := syntaxBraiding_self A B
      inv_hom_id := syntaxBraiding_self B A }
  braiding_naturality_left f B := syntaxBraiding_naturality_left f B
  braiding_naturality_right A {_ _} g := syntaxBraiding_naturality_right A g
  hexagon_forward := syntaxHexagonForward
  hexagon_reverse := syntaxHexagonReverse
  symmetry := syntaxBraiding_self

end Papers.arxiv_2510_03130
