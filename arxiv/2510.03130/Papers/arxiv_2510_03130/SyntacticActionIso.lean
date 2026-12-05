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

public import Papers.arxiv_2510_03130.SyntacticActionCoh

/-!
# The Syntactic Model `Syntax` of PSTT (`main.tex:530-538`)

This module constructs the unitor and multiplicator natural isomorphisms (`syntaxActUnit`,
`syntaxActMul`) of the syntactic model `Syntax` (`main.tex:530-538`) and proves that both are
monoidal natural transformations.

- Unitor natural isomorphism `syntaxActUnit : 𝟭 ≅ syntaxAct 0` (`main.tex:530-533`) and its
  monoidality `syntaxActUnit_isMonoidal`.
- Multiplicator natural isomorphism `syntaxActMul c d : syntaxAct d ⋙ syntaxAct c ≅ syntaxAct (c+d)`
  (`main.tex:534-537`), its monoidality `syntaxActMul_isMonoidal`, and the `ℤ`-action coherence
  laws (`syntaxActMul_zero_left`, `syntaxActMul_zero_right`, `syntaxActMul_assoc`).
- Syntactic gate morphisms `syntaxGateHom` unpacking an `n`-ary tensor tuple of qubits via
  `unpackTuple` and invoking `Term.gate`.
- The assembled syntactic model `syntaxModel (chip : QuantumChip.{u}) : ChipModel.{u, u, u} chip`.

## Main definitions

- `syntaxActUnit`: unitor natural isomorphism `λ_A : A ≅ 0 ⊙ A` (`main.tex:530-533`).
- `syntaxActMul`: multiplicator natural isomorphism `μ_{c,d,A} : c ⊙ (d ⊙ A) ≅ (c + d) ⊙ A`
  (`main.tex:534-537`).
- `tupleLeafVar`, `unpackTuple`, `syntaxGateHom`: syntactic gate morphism interpretation.
- `syntaxModel`: the syntactic `ChipModel chip` (`main.tex:491-538`).
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u

variable {chip : QuantumChip.{u}}

attribute [local instance] syntaxCat syntaxMon syntaxSym syntaxActMon syntaxActBraided

/-! ### Unitor natural isomorphism `λ_A : A ≅ 0 ⊙ A` (`main.tex:530-533`) -/

/-- Underlying term for `λ_A : A ⟶ 0 ⊙ A` (`main.tex:531`). -/
@[expose] def syntaxActUnitHomTerm (chip : QuantumChip.{u}) : Term chip :=
  .box 0 (.fvar 0)

lemma syntaxActUnitHomTerm_eq (chip : QuantumChip.{u}) :
    syntaxActUnitHomTerm chip = .box 0 (.fvar 0) := rfl

/-- Underlying term for `λ_A⁻¹ : 0 ⊙ A ⟶ A` (`main.tex:533`). -/
@[expose] def syntaxActUnitInvTerm (chip : QuantumChip.{u}) : Term chip :=
  Term.mkLetBox 0 1 (.fvar 0) (.fvar 1)

lemma syntaxActUnitInvTerm_eq (chip : QuantumChip.{u}) :
    syntaxActUnitInvTerm chip = Term.mkLetBox 0 1 (.fvar 0) (.fvar 1) := rfl

lemma hasType_syntaxActUnitHomTerm (A : Ty chip) :
    HasType chip [(0, 0, A)] (syntaxActUnitHomTerm chip) (.box 0 A) :=
  hasType_box_var 0 0 A

lemma hasType_syntaxActUnitInvTerm (A : Ty chip) :
    HasType chip [(0, 0, .box 0 A)] (syntaxActUnitInvTerm chip) A :=
  hasType_mkLetBox_same 0 (HasType.var 0 _) (HasType.var 1 A) (by simp [ctxValid_cons_iff])

/-- Unitor morphism `λ_A : A ⟶ 0 ⊙ A` (`main.tex:530-531`). -/
@[expose] def syntaxActUnitHom (A : Ty chip) : SyntaxHom chip A (.box 0 A) :=
  SyntaxHom.mk (syntaxActUnitHomTerm chip) (hasType_syntaxActUnitHomTerm A)

/-- Unitor inverse `λ_A⁻¹ : 0 ⊙ A ⟶ A` (`main.tex:532-533`). -/
@[expose] def syntaxActUnitInv (A : Ty chip) : SyntaxHom chip (.box 0 A) A :=
  SyntaxHom.mk (syntaxActUnitInvTerm chip) (hasType_syntaxActUnitInvTerm A)

lemma syntaxActUnit_hom_inv_id (A : Ty chip) :
    SyntaxHom.comp (syntaxActUnitHom A) (syntaxActUnitInv A) = SyntaxHom.id A := by
  apply SyntaxHom.sound
  have hsub : Term.subst (syntaxActUnitInvTerm chip) 0 (syntaxActUnitHomTerm chip) =
      Term.mkLetBox 0 1 (.box 0 (.fvar 0)) (.fvar 1) := by
    simp [syntaxActUnitInvTerm, syntaxActUnitHomTerm, Term.mkLetBox_eq]
  rw [hsub]
  have h0 := DefEq.beta_box 0 0 1 (HasType.var 0 A) (HasType.var 1 A) (by simp [ctxValid_cons_iff])
  simpa using h0

lemma syntaxActUnit_inv_hom_id (A : Ty chip) :
    SyntaxHom.comp (syntaxActUnitInv A) (syntaxActUnitHom A) = SyntaxHom.id (.box 0 A) := by
  apply SyntaxHom.sound
  have h1 : DefEq chip [(0, 0, .box 0 A)]
      (Term.subst (syntaxActUnitHomTerm chip) 0 (syntaxActUnitInvTerm chip))
      (Term.mkLetBox 0 1 (.fvar 0) (.box 0 (.fvar 1))) (.box 0 A) := by
    have h0 := DefEq.subst_letBox_same_single 0 (HasType.var 0 (.box 0 A)) (HasType.var 1 A)
      (hasType_syntaxActUnitHomTerm A) (by simp [ctxValid_cons_iff])
    simpa [syntaxActUnitHomTerm, syntaxActUnitInvTerm] using h0
  exact h1.trans (DefEq.eta_box_mk 0 1 (HasType.var 0 _))

lemma syntaxActUnit_naturality {A B : Ty chip} (f : SyntaxHom chip A B) :
    SyntaxHom.comp f (syntaxActUnitHom B) =
      SyntaxHom.comp (syntaxActUnitHom A) (syntaxActMap 0 f) := by
  refine Quotient.inductionOn f fun ⟨t, ht⟩ ↦ ?_
  apply SyntaxHom.sound
  have hL : Term.subst (syntaxActUnitHomTerm chip) 0 t = .box 0 t := by
    simp [syntaxActUnitHomTerm]
  rw [hL]
  have hR_sub : Term.subst (syntaxActMapTerm 0 t) 0 (syntaxActUnitHomTerm chip) =
      Term.mkLetBox 0 1 (.box 0 (.fvar 0)) (.box 0 (Term.subst t 0 (.fvar 1))) := by
    rw [syntaxActMapTerm_eq, syntaxActUnitHomTerm,
      Term.subst_mkLetBox (by decide) (by simp)]
    have ht1 := ht.rename_single (y := 1)
    have hfix : Term.subst (.box 0 (Term.subst t 0 (.fvar 1))) 0 (.box 0 (.fvar 0)) =
        .box 0 (Term.subst t 0 (.fvar 1)) :=
      Term.subst_eq_of_notMem (by simp [ht1.fvSet_eq_ctxVarSet])
    rw [hfix]
    simp
  rw [hR_sub]
  have hb : DefEq chip [(0, 0, A)]
      (Term.mkLetBox 0 1 (.box 0 (.fvar 0)) (.box 0 (Term.subst t 0 (.fvar 1))))
      (.box 0 t) (.box 0 B) := by
    have h0 := DefEq.beta_box 0 0 1 (HasType.var 0 A)
      (hasType_box_single 0 (ht.rename_single (y := 1))) (by simp [ctxValid_cons_iff])
    have hs : Term.subst (.box 0 (Term.subst t 0 (.fvar 1))) 1 (.fvar 0) = .box 0 t := by
      simp only [Term.subst_box]
      congr 1
      rw [Term.subst_subst_fvar_fresh (by rw [ht.fvSet_eq_ctxVarSet]; simp),
        Term.subst_self]
    simpa [hs] using h0
  exact hb.symm

/-- Natural isomorphism `λ : 𝟭 (Ty chip) ≅ syntaxAct chip 0` (`main.tex:530-533`). -/
@[expose] def syntaxActUnit (chip : QuantumChip.{u}) : 𝟭 (Ty chip) ≅ syntaxAct chip 0 :=
  NatIso.ofComponents
    (fun A ↦
      { hom := syntaxActUnitHom A
        inv := syntaxActUnitInv A
        hom_inv_id := syntaxActUnit_hom_inv_id A
        inv_hom_id := syntaxActUnit_inv_hom_id A })
    (fun f ↦ syntaxActUnit_naturality f)

lemma syntaxActUnit_isMonoidal (chip : QuantumChip.{u}) :
    NatTrans.IsMonoidal (syntaxActUnit chip).hom where
  unit := by
    change SyntaxHom.comp (SyntaxHom.id .unit) (syntaxActUnitHom .unit) = syntaxActEpsHom chip 0
    rw [SyntaxHom.id_comp]
    apply SyntaxHom.sound
    have hc : DefEq chip [(0, 0, .unit)] (.letUnit (.fvar 0) (.box 0 .unit))
        (.box 0 (.letUnit (.fvar 0) .unit)) (.box 0 .unit) := by
      have h0 := DefEq.comm_unit_box 0 0 (HasType.var (chip := chip) 0 .unit) HasType.unit
        (by simp [ctxValid_cons_iff])
      simpa using h0
    have he : DefEq chip [(0, 0, .unit)] (.box 0 (.letUnit (.fvar 0) .unit))
        (.box 0 (.fvar 0)) (.box 0 .unit) :=
      defEq_box_single 0 (DefEq.eta_unit (HasType.var 0 .unit))
    exact (hc.trans he).symm
  tensor A B := by
    change SyntaxHom.comp (SyntaxHom.id (.tensor A B)) (syntaxActUnitHom (.tensor A B)) =
      SyntaxHom.comp (syntaxTensorHom (syntaxActUnitHom A) (syntaxActUnitHom B))
        (syntaxActMuHom 0 A B)
    rw [SyntaxHom.id_comp]
    symm
    apply SyntaxHom.sound
    have h1 : DefEq chip [(0, 0, .tensor A B)]
        (Term.subst (syntaxActMuHomTerm chip 0) 0
          (syntaxTensorTerm (syntaxActUnitHomTerm chip) (syntaxActUnitHomTerm chip)))
        (Term.mkLetPair 1 2 (.fvar 0)
          (Term.subst (syntaxActMuHomTerm chip 0) 0
            (.pair (.box 0 (.fvar 1)) (.box 0 (.fvar 2))))) (.box 0 (.tensor A B)) := by
      have h0 := DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        (HasType.pair (hasType_box_var 0 1 A) (hasType_box_var 0 2 B) (by simp [ctxValid_cons_iff]))
        (hasType_syntaxActMuHomTerm 0 A B) (by simp [ctxValid_cons_iff])
      simpa [syntaxTensorTerm_eq, syntaxActUnitHomTerm] using h0
    have h2 : DefEq chip [(1, 0, A), (2, 0, B)]
        (Term.subst (syntaxActMuHomTerm chip 0) 0 (.pair (.box 0 (.fvar 1)) (.box 0 (.fvar 2))))
        (.box 0 (.pair (.fvar 1) (.fvar 2))) (.box 0 (.tensor A B)) := by
      rw [syntaxActMuHomTerm_alpha 0 3 4 5 6 (by decide) (by decide) (by decide)]
      have hsub : Term.subst (chip := chip)
          (Term.mkLetPair 3 4 (.fvar 0)
            (Term.mkLetBox 0 5 (.fvar 3)
              (Term.mkLetBox 0 6 (.fvar 4) (.box 0 (.pair (.fvar 5) (.fvar 6))))))
          0 (.pair (.box 0 (.fvar 1)) (.box 0 (.fvar 2))) =
          Term.mkLetPair 3 4 (.pair (.box 0 (.fvar 1)) (.box 0 (.fvar 2)))
            (Term.mkLetBox 0 5 (.fvar 3)
              (Term.mkLetBox 0 6 (.fvar 4) (.box 0 (.pair (.fvar 5) (.fvar 6))))) := by
        simp [Term.mkLetPair_eq, Term.mkLetBox_eq]
      rw [hsub]
      have hb1 : DefEq chip [(1, 0, A), (2, 0, B)]
          (Term.mkLetPair 3 4 (.pair (.box 0 (.fvar 1)) (.box 0 (.fvar 2)))
            (Term.mkLetBox 0 5 (.fvar 3)
              (Term.mkLetBox 0 6 (.fvar 4) (.box 0 (.pair (.fvar 5) (.fvar 6))))))
          (Term.mkLetBox 0 5 (.box 0 (.fvar 1))
            (Term.mkLetBox 0 6 (.box 0 (.fvar 2)) (.box 0 (.pair (.fvar 5) (.fvar 6)))))
          (.box 0 (.tensor A B)) := by
        have h0 := defEq_beta_pair0 (Θ := []) 3 4 (by decide) (by simp)
          (hasType_box_var 0 1 A) (hasType_box_var 0 2 B)
          (hasType_box_pair_mkLetBox 0 3 4 5 6 (by decide) (by decide) (by decide) A B)
          (by simp [ctxValid_cons_iff])
        simpa [Term.mkLetBox_eq] using h0
      have hb2 : DefEq chip [(1, 0, A), (2, 0, B)]
          (Term.mkLetBox 0 5 (.box 0 (.fvar 1))
            (Term.mkLetBox 0 6 (.box 0 (.fvar 2)) (.box 0 (.pair (.fvar 5) (.fvar 6)))))
          (Term.mkLetBox 0 6 (.box 0 (.fvar 2)) (.box 0 (.pair (.fvar 1) (.fvar 6))))
          (.box 0 (.tensor A B)) := by
        have h0 := DefEq.beta_box 0 0 5 (HasType.var 1 A)
          ((hasType_mkLetBox_same 0 (hasType_box_var 0 2 B)
            ((hasType_box_pair 0 5 6 (by decide) A B).perm (perm_swap2 _ _))
            (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
          (by simp [ctxValid_cons_iff])
        simpa [Term.mkLetBox_eq] using h0
      have hb3 : DefEq chip [(1, 0, A), (2, 0, B)]
          (Term.mkLetBox 0 6 (.box 0 (.fvar 2)) (.box 0 (.pair (.fvar 1) (.fvar 6))))
          (.box 0 (.pair (.fvar 1) (.fvar 2))) (.box 0 (.tensor A B)) := by
        have h0 := DefEq.beta_box 0 0 6 (HasType.var 2 B)
          ((hasType_box_pair 0 1 6 (by decide) A B).perm (perm_swap2 _ _))
          (by simp [ctxValid_cons_iff])
        simpa using h0.perm (perm_swap2 _ _)
      exact hb1.trans (hb2.trans hb3)
    have h3 : DefEq chip [(0, 0, .tensor A B)]
        (Term.mkLetPair 1 2 (.fvar 0) (.box 0 (.pair (.fvar 1) (.fvar 2))))
        (.box 0 (.fvar 0)) (.box 0 (.tensor A B)) := by
      have hc : DefEq chip [(0, 0, .tensor A B)]
          (Term.mkLetPair 1 2 (.fvar 0) (.box 0 (.pair (.fvar 1) (.fvar 2))))
          (.box 0 (Term.mkLetPair 1 2 (.fvar 0) (.pair (.fvar 1) (.fvar 2))))
          (.box 0 (.tensor A B)) := by
        have h0 := DefEq.comm_pair_box 0 0 1 2 (by decide) (HasType.var 0 (.tensor A B))
          (HasType.pair (HasType.var 1 A) (HasType.var 2 B) (by simp [ctxValid_cons_iff]))
          (by simp [ctxValid_cons_iff])
        simpa using h0
      exact hc.trans (defEq_box_single 0 (DefEq.eta_pair_mk (by decide) (HasType.var 0 _)))
    exact h1.trans ((defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _)) h2
      (by simp [ctxValid_cons_iff])).trans h3)

/-! ### Multiplicator natural isomorphism `μ_{c,d,A} : c ⊙ (d ⊙ A) ≅ (c + d) ⊙ A` -/

/-- Underlying term for `μ_{c,d,A} : c ⊙ (d ⊙ A) ⟶ (c + d) ⊙ A` (`main.tex:535`). -/
@[expose] def syntaxActMulHomTerm (chip : QuantumChip.{u}) (c d : ℤ) : Term chip :=
  Term.mkLetBox c 1 (.fvar 0) (Term.mkLetBox d 2 (.fvar 1) (.box (c + d) (.fvar 2)))

lemma syntaxActMulHomTerm_eq (chip : QuantumChip.{u}) (c d : ℤ) :
    syntaxActMulHomTerm chip c d =
      Term.mkLetBox c 1 (.fvar 0) (Term.mkLetBox d 2 (.fvar 1) (.box (c + d) (.fvar 2))) := rfl

/-- Underlying term for `μ_{c,d,A}⁻¹ : (c + d) ⊙ A ⟶ c ⊙ (d ⊙ A)` (`main.tex:537`). -/
@[expose] def syntaxActMulInvTerm (chip : QuantumChip.{u}) (c d : ℤ) : Term chip :=
  Term.mkLetBox (c + d) 1 (.fvar 0) (.box c (.box d (.fvar 1)))

lemma syntaxActMulHomTerm_alpha (c d : ℤ) (a b : Var) :
    syntaxActMulHomTerm chip c d =
      Term.mkLetBox c a (.fvar 0) (Term.mkLetBox d b (.fvar a) (.box (c + d) (.fvar b))) := by
  simp [syntaxActMulHomTerm, Term.mkLetBox_eq]

lemma syntaxActMulInvTerm_alpha (c d : ℤ) (a : Var) :
    syntaxActMulInvTerm chip c d =
      Term.mkLetBox (c + d) a (.fvar 0) (.box c (.box d (.fvar a))) := by
  simp [syntaxActMulInvTerm, Term.mkLetBox_eq]

lemma hasType_mkLetBox_add (c d : ℤ) (x y : Var) (A : Ty chip) :
    HasType chip [(x, c, .box d A)]
      (Term.mkLetBox d y (.fvar x) (.box (c + d) (.fvar y))) (.box (c + d) A) := by
  have h0 := HasType.mkLetBox d (c + d) (HasType.var x (.box d A)) (hasType_box_var (c + d) y A)
    (by simp [ctxValid_cons_iff])
  simpa [add_sub_cancel_right] using h0

lemma hasType_box_box_var (c d : ℤ) (x : Var) (A : Ty chip) :
    HasType chip [(x, c + d, A)] (.box c (.box d (.fvar x))) (.box c (.box d A)) := by
  have h0 := HasType.box c (hasType_box_var d x A)
  simpa using h0

lemma hasType_syntaxActMulHomTerm (c d : ℤ) (A : Ty chip) :
    HasType chip [(0, 0, .box c (.box d A))] (syntaxActMulHomTerm chip c d) (.box (c + d) A) :=
  hasType_mkLetBox_same c (HasType.var 0 _) (hasType_mkLetBox_add c d 1 2 A)
    (by simp [ctxValid_cons_iff])

lemma hasType_syntaxActMulInvTerm (c d : ℤ) (A : Ty chip) :
    HasType chip [(0, 0, .box (c + d) A)] (syntaxActMulInvTerm chip c d) (.box c (.box d A)) :=
  hasType_mkLetBox_same (c + d) (HasType.var 0 _) (hasType_box_box_var c d 1 A)
    (by simp [ctxValid_cons_iff])

/-- Multiplicator morphism `μ_{c,d,A} : c ⊙ (d ⊙ A) ⟶ (c + d) ⊙ A` (`main.tex:534-535`). -/
@[expose] def syntaxActMulHom (c d : ℤ) (A : Ty chip) :
    SyntaxHom chip (.box c (.box d A)) (.box (c + d) A) :=
  SyntaxHom.mk (syntaxActMulHomTerm chip c d) (hasType_syntaxActMulHomTerm c d A)

/-- Multiplicator inverse `μ_{c,d,A}⁻¹ : (c + d) ⊙ A ⟶ c ⊙ (d ⊙ A)` (`main.tex:536-537`). -/
@[expose] def syntaxActMulInv (c d : ℤ) (A : Ty chip) :
    SyntaxHom chip (.box (c + d) A) (.box c (.box d A)) :=
  SyntaxHom.mk (syntaxActMulInvTerm chip c d) (hasType_syntaxActMulInvTerm c d A)

lemma syntaxActMul_hom_inv_id (c d : ℤ) (A : Ty chip) :
    SyntaxHom.comp (syntaxActMulHom c d A) (syntaxActMulInv c d A) =
      SyntaxHom.id (.box c (.box d A)) := by
  apply SyntaxHom.sound
  have h1 : DefEq chip [(0, 0, .box c (.box d A))]
      (Term.subst (syntaxActMulInvTerm chip c d) 0 (syntaxActMulHomTerm chip c d))
      (Term.mkLetBox c 1 (.fvar 0)
        (Term.subst (syntaxActMulInvTerm chip c d) 0
          (Term.mkLetBox d 2 (.fvar 1) (.box (c + d) (.fvar 2))))) (.box c (.box d A)) :=
    DefEq.subst_letBox_same_single c (HasType.var 0 _) (hasType_mkLetBox_add c d 1 2 A)
      (hasType_syntaxActMulInvTerm c d A) (by simp [ctxValid_cons_iff])
  have h2 : DefEq chip [(1, c, .box d A)]
      (Term.subst (syntaxActMulInvTerm chip c d) 0
        (Term.mkLetBox d 2 (.fvar 1) (.box (c + d) (.fvar 2))))
      (Term.mkLetBox d 2 (.fvar 1)
        (Term.subst (syntaxActMulInvTerm chip c d) 0 (.box (c + d) (.fvar 2))))
      (.box c (.box d A)) := by
    have h0 := DefEq.subst_letBox d (c + d) 0 (HasType.var 1 (.box d A))
      (hasType_box_var (c + d) 2 A) (hasType_syntaxActMulInvTerm c d A)
      (by simp) (by simp [ctxValid_cons_iff])
    simpa [add_sub_cancel_right] using h0
  have h3 : DefEq chip [(2, c + d, A)]
      (Term.subst (syntaxActMulInvTerm chip c d) 0 (.box (c + d) (.fvar 2)))
      (.box c (.box d (.fvar 2))) (.box c (.box d A)) := by
    rw [syntaxActMulInvTerm_alpha c d 3]
    have hsub : Term.subst (chip := chip)
        (Term.mkLetBox (c + d) 3 (.fvar 0) (.box c (.box d (.fvar 3))))
        0 (.box (c + d) (.fvar 2)) =
        Term.mkLetBox (c + d) 3 (.box (c + d) (.fvar 2)) (.box c (.box d (.fvar 3))) := by
      simp [Term.mkLetBox_eq]
    rw [hsub]
    have h0 := DefEq.beta_box (c + d) (c + d) 3 (HasType.var 2 A)
      (hasType_box_box_var c d 3 A) (by simp [ctxValid_cons_iff])
    simpa using h0
  have h4 : DefEq chip [(1, c, .box d A)]
      (Term.mkLetBox d 2 (.fvar 1) (.box c (.box d (.fvar 2))))
      (.box c (.fvar 1)) (.box c (.box d A)) := by
    have hc : DefEq chip [(1, c, .box d A)]
        (Term.mkLetBox d 2 (.fvar 1) (.box c (.box d (.fvar 2))))
        (.box c (Term.mkLetBox d 2 (.fvar 1) (.box d (.fvar 2)))) (.box c (.box d A)) := by
      have h0 := DefEq.comm_box_box d c d 2 (HasType.var 1 (.box d A))
        (hasType_box_var d 2 A) (by simp [ctxValid_cons_iff])
      simpa [add_sub_cancel_right] using h0
    exact hc.trans (defEq_box_single c (DefEq.eta_box_mk d 2 (HasType.var 1 _)))
  have h234 : DefEq chip [(1, c, .box d A)]
      (Term.subst (syntaxActMulInvTerm chip c d) 0
        (Term.mkLetBox d 2 (.fvar 1) (.box (c + d) (.fvar 2))))
      (.box c (.fvar 1)) (.box c (.box d A)) := by
    have hcong : DefEq chip [(1, c, .box d A)]
        (Term.mkLetBox d 2 (.fvar 1)
          (Term.subst (syntaxActMulInvTerm chip c d) 0 (.box (c + d) (.fvar 2))))
        (Term.mkLetBox d 2 (.fvar 1) (.box c (.box d (.fvar 2)))) (.box c (.box d A)) := by
      have h0 := DefEq.mkLetBox_cong d (c + d) (DefEq.refl (HasType.var 1 (.box d A))) h3
        (by simp [ctxValid_cons_iff])
      simpa [add_sub_cancel_right] using h0
    exact h2.trans (hcong.trans h4)
  exact h1.trans ((defEq_mkLetBox_same_cong c (DefEq.refl (HasType.var 0 _)) h234
    (by simp [ctxValid_cons_iff])).trans (DefEq.eta_box_mk c 1 (HasType.var 0 _)))

lemma syntaxActMul_inv_hom_id (c d : ℤ) (A : Ty chip) :
    SyntaxHom.comp (syntaxActMulInv c d A) (syntaxActMulHom c d A) =
      SyntaxHom.id (.box (c + d) A) := by
  apply SyntaxHom.sound
  have h1 : DefEq chip [(0, 0, .box (c + d) A)]
      (Term.subst (syntaxActMulHomTerm chip c d) 0 (syntaxActMulInvTerm chip c d))
      (Term.mkLetBox (c + d) 1 (.fvar 0)
        (Term.subst (syntaxActMulHomTerm chip c d) 0 (.box c (.box d (.fvar 1)))))
      (.box (c + d) A) :=
    DefEq.subst_letBox_same_single (c + d) (HasType.var 0 _) (hasType_box_box_var c d 1 A)
      (hasType_syntaxActMulHomTerm c d A) (by simp [ctxValid_cons_iff])
  have h2 : DefEq chip [(1, c + d, A)]
      (Term.subst (syntaxActMulHomTerm chip c d) 0 (.box c (.box d (.fvar 1))))
      (.box (c + d) (.fvar 1)) (.box (c + d) A) := by
    rw [syntaxActMulHomTerm_alpha c d 2 3]
    have hsub : Term.subst (chip := chip)
        (Term.mkLetBox c 2 (.fvar 0) (Term.mkLetBox d 3 (.fvar 2) (.box (c + d) (.fvar 3))))
        0 (.box c (.box d (.fvar 1))) =
        Term.mkLetBox c 2 (.box c (.box d (.fvar 1)))
          (Term.mkLetBox d 3 (.fvar 2) (.box (c + d) (.fvar 3))) := by
      simp [Term.mkLetBox_eq]
    rw [hsub]
    have hb1 : DefEq chip [(1, c + d, A)]
        (Term.mkLetBox c 2 (.box c (.box d (.fvar 1)))
          (Term.mkLetBox d 3 (.fvar 2) (.box (c + d) (.fvar 3))))
        (Term.mkLetBox d 3 (.box d (.fvar 1)) (.box (c + d) (.fvar 3))) (.box (c + d) A) := by
      have h0 := DefEq.beta_box c c 2 (hasType_box_var d 1 A)
        (hasType_mkLetBox_add c d 2 3 A) (by simp [ctxValid_cons_iff])
      simpa [Term.mkLetBox_eq] using h0
    have hb2 : DefEq chip [(1, c + d, A)]
        (Term.mkLetBox d 3 (.box d (.fvar 1)) (.box (c + d) (.fvar 3)))
        (.box (c + d) (.fvar 1)) (.box (c + d) A) := by
      have h0 := DefEq.beta_box d (c + d) 3 (HasType.var 1 A)
        (hasType_box_var (c + d) 3 A) (by simp [ctxValid_cons_iff])
      simpa using h0
    exact hb1.trans hb2
  exact h1.trans ((defEq_mkLetBox_same_cong (c + d) (DefEq.refl (HasType.var 0 _)) h2
    (by simp [ctxValid_cons_iff])).trans (DefEq.eta_box_mk (c + d) 1 (HasType.var 0 _)))

lemma syntaxActMul_naturality (c d : ℤ) {A B : Ty chip} (f : SyntaxHom chip A B) :
    SyntaxHom.comp (syntaxActMap c (syntaxActMap d f)) (syntaxActMulHom c d B) =
      SyntaxHom.comp (syntaxActMulHom c d A) (syntaxActMap (c + d) f) := by
  refine Quotient.inductionOn f fun ⟨t, ht⟩ ↦ ?_
  apply SyntaxHom.sound
  have ht2 := ht.rename_single (y := 2)
  let canon : Term chip :=
    Term.mkLetBox c 1 (.fvar 0)
      (Term.mkLetBox d 2 (.fvar 1) (.box (c + d) (Term.subst t 0 (.fvar 2))))
  have hLHS : DefEq chip [(0, 0, .box c (.box d A))]
      (Term.subst (syntaxActMulHomTerm chip c d) 0 (syntaxActMapTerm c (syntaxActMapTerm d t)))
      canon (.box (c + d) B) := by
    have h1 : DefEq chip [(0, 0, .box c (.box d A))]
        (Term.subst (syntaxActMulHomTerm chip c d) 0 (syntaxActMapTerm c (syntaxActMapTerm d t)))
        (Term.mkLetBox c 1 (.fvar 0)
          (Term.subst (syntaxActMulHomTerm chip c d) 0
            (.box c (Term.subst (syntaxActMapTerm d t) 0 (.fvar 1))))) (.box (c + d) B) :=
      DefEq.subst_letBox_same_single c (HasType.var 0 _)
        (hasType_box_single c (hasType_syntaxActMapTerm d ht).rename_single)
        (hasType_syntaxActMulHomTerm c d B) (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(1, c, .box d A)]
        (Term.subst (syntaxActMulHomTerm chip c d) 0
          (.box c (Term.subst (syntaxActMapTerm d t) 0 (.fvar 1))))
        (Term.mkLetBox d 2 (.fvar 1) (.box (c + d) (Term.subst t 0 (.fvar 2))))
        (.box (c + d) B) := by
      have hsm : Term.subst (syntaxActMapTerm d t) 0 (.fvar 1) =
          Term.mkLetBox d 2 (.fvar 1) (.box d (Term.subst t 0 (.fvar 2))) := by
        rw [syntaxActMapTerm_alpha d ht 2, Term.subst_mkLetBox (by decide) (by simp)]
        have hfix : Term.subst (.box d (Term.subst t 0 (.fvar 2))) 0 (.fvar 1) =
            .box d (Term.subst t 0 (.fvar 2)) :=
          Term.subst_eq_of_notMem (by simp [ht2.fvSet_eq_ctxVarSet])
        rw [hfix]; simp only [Term.subst_fvar, ↓reduceIte]
      rw [hsm]
      have hcb : DefEq chip [(1, c, .box d A)]
          (.box c (Term.mkLetBox d 2 (.fvar 1) (.box d (Term.subst t 0 (.fvar 2)))))
          (Term.mkLetBox d 2 (.fvar 1) (.box c (.box d (Term.subst t 0 (.fvar 2)))))
          (.box c (.box d B)) := by
        have h0 := DefEq.comm_box_box d c d 2 (HasType.var 1 (.box d A))
          (hasType_box_single d ht2) (by simp [ctxValid_cons_iff])
        simpa [add_sub_cancel_right] using h0.symm
      have hf : DefEq chip [(1, c, .box d A)]
          (Term.subst (syntaxActMulHomTerm chip c d) 0
            (.box c (Term.mkLetBox d 2 (.fvar 1) (.box d (Term.subst t 0 (.fvar 2))))))
          (Term.subst (syntaxActMulHomTerm chip c d) 0
            (Term.mkLetBox d 2 (.fvar 1) (.box c (.box d (Term.subst t 0 (.fvar 2))))))
          (.box (c + d) B) := by
        simpa [shiftCtx_zero] using
          DefEq.functionality hcb (hasType_syntaxActMulHomTerm c d B) (by simp [ctxValid_cons_iff])
      have hp : DefEq chip [(1, c, .box d A)]
          (Term.subst (syntaxActMulHomTerm chip c d) 0
            (Term.mkLetBox d 2 (.fvar 1) (.box c (.box d (Term.subst t 0 (.fvar 2))))))
          (Term.mkLetBox d 2 (.fvar 1)
            (Term.subst (syntaxActMulHomTerm chip c d) 0
              (.box c (.box d (Term.subst t 0 (.fvar 2)))))) (.box (c + d) B) := by
        have h0 := DefEq.subst_letBox d (c + d) 0 (HasType.var 1 (.box d A))
          (by simpa using HasType.box c (hasType_box_single d ht2))
          (hasType_syntaxActMulHomTerm c d B) (by simp) (by simp [ctxValid_cons_iff])
        simpa [add_sub_cancel_right] using h0
      have hred : DefEq chip [(2, c + d, A)]
          (Term.subst (syntaxActMulHomTerm chip c d) 0 (.box c (.box d (Term.subst t 0 (.fvar 2)))))
          (.box (c + d) (Term.subst t 0 (.fvar 2))) (.box (c + d) B) := by
        rw [syntaxActMulHomTerm_alpha c d 3 4]
        rw [Term.subst_mkLetBox (by decide)
          (by simp [ht2.fvSet_eq_ctxVarSet])]
        have hfix : Term.subst (chip := chip)
            (Term.mkLetBox d 4 (.fvar 3) (.box (c + d) (.fvar 4))) 0
            (.box c (.box d (Term.subst t 0 (.fvar 2)))) =
            Term.mkLetBox d 4 (.fvar 3) (.box (c + d) (.fvar 4)) := by
          simp [Term.mkLetBox_eq]
        rw [hfix]; simp only [Term.subst_fvar, ↓reduceIte]
        have hb1 : DefEq chip [(2, c + d, A)]
            (Term.mkLetBox c 3 (.box c (.box d (Term.subst t 0 (.fvar 2))))
              (Term.mkLetBox d 4 (.fvar 3) (.box (c + d) (.fvar 4))))
            (Term.mkLetBox d 4 (.box d (Term.subst t 0 (.fvar 2))) (.box (c + d) (.fvar 4)))
            (.box (c + d) B) := by
          have h0 := DefEq.beta_box c c 3 (hasType_box_single d ht2)
            (hasType_mkLetBox_add c d 3 4 B) (by simp [ctxValid_cons_iff])
          have hs : Term.subst (Term.mkLetBox d 4 (.fvar 3) (.box (c + d) (.fvar 4))) 3
              (.box d (Term.subst t 0 (.fvar 2))) =
              Term.mkLetBox d 4 (.box d (Term.subst t 0 (.fvar 2))) (.box (c + d) (.fvar 4)) := by
            rw [Term.subst_mkLetBox (by decide)
              (by simp [ht2.fvSet_eq_ctxVarSet])]
            simp
          simpa [hs] using h0
        have hb2 : DefEq chip [(2, c + d, A)]
            (Term.mkLetBox d 4 (.box d (Term.subst t 0 (.fvar 2))) (.box (c + d) (.fvar 4)))
            (.box (c + d) (Term.subst t 0 (.fvar 2))) (.box (c + d) B) := by
          have h0 := DefEq.beta_box d (c + d) 4 ht2 (hasType_box_var (c + d) 4 B)
            (by simp [ctxValid_cons_iff])
          simpa using h0
        exact hb1.trans hb2
      have hcong : DefEq chip [(1, c, .box d A)]
          (Term.mkLetBox d 2 (.fvar 1)
            (Term.subst (syntaxActMulHomTerm chip c d) 0
              (.box c (.box d (Term.subst t 0 (.fvar 2))))))
          (Term.mkLetBox d 2 (.fvar 1) (.box (c + d) (Term.subst t 0 (.fvar 2))))
          (.box (c + d) B) := by
        have h0 := DefEq.mkLetBox_cong d (c + d) (DefEq.refl (HasType.var 1 (.box d A))) hred
          (by simp [ctxValid_cons_iff])
        simpa [add_sub_cancel_right] using h0
      exact hf.trans (hp.trans hcong)
    exact h1.trans (defEq_mkLetBox_same_cong c (DefEq.refl (HasType.var 0 _)) h2
      (by simp [ctxValid_cons_iff]))
  have hRHS : DefEq chip [(0, 0, .box c (.box d A))]
      (Term.subst (syntaxActMapTerm (c + d) t) 0 (syntaxActMulHomTerm chip c d))
      canon (.box (c + d) B) := by
    have h1 : DefEq chip [(0, 0, .box c (.box d A))]
        (Term.subst (syntaxActMapTerm (c + d) t) 0 (syntaxActMulHomTerm chip c d))
        (Term.mkLetBox c 1 (.fvar 0)
          (Term.subst (syntaxActMapTerm (c + d) t) 0
            (Term.mkLetBox d 2 (.fvar 1) (.box (c + d) (.fvar 2))))) (.box (c + d) B) :=
      DefEq.subst_letBox_same_single c (HasType.var 0 _) (hasType_mkLetBox_add c d 1 2 A)
        (hasType_syntaxActMapTerm (c + d) ht) (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(1, c, .box d A)]
        (Term.subst (syntaxActMapTerm (c + d) t) 0
          (Term.mkLetBox d 2 (.fvar 1) (.box (c + d) (.fvar 2))))
        (Term.mkLetBox d 2 (.fvar 1)
          (Term.subst (syntaxActMapTerm (c + d) t) 0 (.box (c + d) (.fvar 2))))
        (.box (c + d) B) := by
      have h0 := DefEq.subst_letBox d (c + d) 0 (HasType.var 1 (.box d A))
        (hasType_box_var (c + d) 2 A) (hasType_syntaxActMapTerm (c + d) ht)
        (by simp) (by simp [ctxValid_cons_iff])
      simpa [add_sub_cancel_right] using h0
    have h3 : DefEq chip [(2, c + d, A)]
        (Term.subst (syntaxActMapTerm (c + d) t) 0 (.box (c + d) (.fvar 2)))
        (.box (c + d) (Term.subst t 0 (.fvar 2))) (.box (c + d) B) := by
      have ht3 := ht.rename_single (y := 3)
      rw [syntaxActMapTerm_alpha (c + d) ht 3,
        Term.subst_mkLetBox (by decide) (by simp)]
      have hfix : Term.subst (.box (c + d) (Term.subst t 0 (.fvar 3))) 0 (.box (c + d) (.fvar 2)) =
          .box (c + d) (Term.subst t 0 (.fvar 3)) :=
        Term.subst_eq_of_notMem (by simp [ht3.fvSet_eq_ctxVarSet])
      rw [hfix]; simp only [Term.subst_fvar, ↓reduceIte]
      have h0 := DefEq.beta_box (c + d) (c + d) 3 (HasType.var 2 A)
        (hasType_box_single (c + d) ht3) (by simp [ctxValid_cons_iff])
      have hs : Term.subst (.box (c + d) (Term.subst t 0 (.fvar 3))) 3 (.fvar 2) =
          .box (c + d) (Term.subst t 0 (.fvar 2)) := by
        simp only [Term.subst_box]
        congr 1
        exact Term.subst_subst_fvar_fresh (by rw [ht.fvSet_eq_ctxVarSet]; simp)
      simpa [hs] using h0
    have hcong : DefEq chip [(1, c, .box d A)]
        (Term.mkLetBox d 2 (.fvar 1)
          (Term.subst (syntaxActMapTerm (c + d) t) 0 (.box (c + d) (.fvar 2))))
        (Term.mkLetBox d 2 (.fvar 1) (.box (c + d) (Term.subst t 0 (.fvar 2))))
        (.box (c + d) B) := by
      have h0 := DefEq.mkLetBox_cong d (c + d) (DefEq.refl (HasType.var 1 (.box d A))) h3
        (by simp [ctxValid_cons_iff])
      simpa [add_sub_cancel_right] using h0
    exact h1.trans (defEq_mkLetBox_same_cong c (DefEq.refl (HasType.var 0 _)) (h2.trans hcong)
      (by simp [ctxValid_cons_iff]))
  exact hLHS.trans hRHS.symm

/-- Natural isomorphism `μ_{c,d} : syntaxAct d ⋙ syntaxAct c ≅ syntaxAct (c + d)`
(`main.tex:534-537`). -/
@[expose] def syntaxActMul (chip : QuantumChip.{u}) (c d : ℤ) :
    syntaxAct chip d ⋙ syntaxAct chip c ≅ syntaxAct chip (c + d) :=
  NatIso.ofComponents
    (fun A ↦
      { hom := syntaxActMulHom c d A
        inv := syntaxActMulInv c d A
        hom_inv_id := syntaxActMul_hom_inv_id c d A
        inv_hom_id := syntaxActMul_inv_hom_id c d A })
    (fun f ↦ syntaxActMul_naturality c d f)

lemma syntaxActMul_isMonoidal (chip : QuantumChip.{u}) (c d : ℤ) :
    NatTrans.IsMonoidal (syntaxActMul chip c d).hom where
  unit := by
    change SyntaxHom.comp
        (SyntaxHom.comp (syntaxActEpsHom chip c) (syntaxActMap c (syntaxActEpsHom chip d)))
        (syntaxActMulHom c d .unit) = syntaxActEpsHom chip (c + d)
    rw [SyntaxHom.comp_assoc]
    apply SyntaxHom.sound
    have hmid : DefEq chip [(0, 0, .box c .unit)]
        (Term.subst (syntaxActMulHomTerm chip c d) 0
          (syntaxActMapTerm c (syntaxActEpsHomTerm chip d)))
        (Term.mkLetBox c 1 (.fvar 0) (.letUnit (.fvar 1) (.box (c + d) .unit)))
        (.box (c + d) .unit) := by
      have h1 : DefEq chip [(0, 0, .box c .unit)]
          (Term.subst (syntaxActMulHomTerm chip c d) 0
            (syntaxActMapTerm c (syntaxActEpsHomTerm chip d)))
          (Term.mkLetBox c 1 (.fvar 0)
            (Term.subst (syntaxActMulHomTerm chip c d) 0
              (.box c (.letUnit (.fvar 1) (.box d .unit))))) (.box (c + d) .unit) := by
        have h0 := DefEq.subst_letBox_same_single c (HasType.var (chip := chip) 0 (.box c .unit))
          (hasType_box_single c ((hasType_syntaxActEpsHomTerm d).rename_single (y := 1)))
          (hasType_syntaxActMulHomTerm c d .unit) (by simp [ctxValid_cons_iff])
        simpa [syntaxActMapTerm_eq, syntaxActEpsHomTerm_eq] using h0
      have h2 : DefEq chip [(1, c, .unit)]
          (Term.subst (syntaxActMulHomTerm chip c d) 0
            (.box c (.letUnit (.fvar 1) (.box d .unit))))
          (.letUnit (.fvar 1) (.box (c + d) .unit)) (.box (c + d) .unit) := by
        have hcb : DefEq chip [(1, c, .unit)]
            (.box c (.letUnit (.fvar 1) (.box d .unit)))
            (.letUnit (.fvar 1) (.box c (.box d .unit))) (.box c (.box d .unit)) := by
          have h0 := DefEq.comm_unit_box 0 c (HasType.var (chip := chip) 1 .unit)
            (HasType.box d HasType.unit) (by simp [ctxValid_cons_iff])
          simpa using h0.symm
        have hf : DefEq chip [(1, c, .unit)]
            (Term.subst (syntaxActMulHomTerm chip c d) 0
              (.box c (.letUnit (.fvar 1) (.box d .unit))))
            (Term.subst (syntaxActMulHomTerm chip c d) 0
              (.letUnit (.fvar 1) (.box c (.box d .unit)))) (.box (c + d) .unit) := by
          simpa [shiftCtx_zero] using
            DefEq.functionality hcb (hasType_syntaxActMulHomTerm c d .unit)
              (by simp [ctxValid_cons_iff])
        have hp : DefEq chip [(1, c, .unit)]
            (Term.subst (syntaxActMulHomTerm chip c d) 0
              (.letUnit (.fvar 1) (.box c (.box d .unit))))
            (.letUnit (.fvar 1)
              (Term.subst (syntaxActMulHomTerm chip c d) 0 (.box c (.box d .unit))))
            (.box (c + d) .unit) := by
          have h0 := DefEq.subst_letUnit_single c (HasType.var (chip := chip) 1 .unit)
            (HasType.box c (HasType.box d HasType.unit))
            (hasType_syntaxActMulHomTerm c d .unit) (by simp [ctxValid_cons_iff])
          simpa using h0
        have hred : DefEq chip []
            (Term.subst (syntaxActMulHomTerm chip c d) 0 (.box c (.box d .unit)))
            (.box (c + d) .unit) (.box (c + d) .unit) := by
          have hsub : Term.subst (syntaxActMulHomTerm chip c d) 0 (.box c (.box d .unit)) =
              Term.mkLetBox c 1 (.box c (.box d .unit))
                (Term.mkLetBox d 2 (.fvar 1) (.box (c + d) (.fvar 2))) := by
            simp [syntaxActMulHomTerm, Term.mkLetBox_eq]
          rw [hsub]
          have hb1 : DefEq chip []
              (Term.mkLetBox c 1 (.box c (.box d .unit))
                (Term.mkLetBox d 2 (.fvar 1) (.box (c + d) (.fvar 2))))
              (Term.mkLetBox d 2 (.box d .unit) (.box (c + d) (.fvar 2))) (.box (c + d) .unit) := by
            have h0 := DefEq.beta_box (chip := chip) c c 1 (HasType.box d HasType.unit)
              (hasType_mkLetBox_add c d 1 2 .unit) (by simp)
            simpa [Term.mkLetBox_eq] using h0
          have hb2 : DefEq chip []
              (Term.mkLetBox d 2 (.box d .unit) (.box (c + d) (.fvar 2)))
              (.box (c + d) .unit) (.box (c + d) .unit) := by
            have h0 := DefEq.beta_box (chip := chip) d (c + d) 2 HasType.unit
              (hasType_box_var (c + d) 2 .unit) (by simp)
            simpa using h0
          exact hb1.trans hb2
        have hcong : DefEq chip [(1, c, .unit)]
            (.letUnit (.fvar 1)
              (Term.subst (syntaxActMulHomTerm chip c d) 0 (.box c (.box d .unit))))
            (.letUnit (.fvar 1) (.box (c + d) .unit)) (.box (c + d) .unit) := by
          have h0 := DefEq.letUnit_cong c (DefEq.refl (HasType.var (chip := chip) 1 .unit)) hred
            (by simp [ctxValid_cons_iff])
          simpa using h0
        exact hf.trans (hp.trans hcong)
      exact h1.trans (defEq_mkLetBox_same_cong c (DefEq.refl (HasType.var 0 _)) h2
        (by simp [ctxValid_cons_iff]))
    have hs1 := DefEq.subst_single (hasType_syntaxActEpsHomTerm c) hmid
    have h1 : DefEq chip [(0, 0, .unit)]
        (Term.subst (Term.mkLetBox c 1 (.fvar 0) (.letUnit (.fvar 1) (.box (c + d) .unit)))
          0 (syntaxActEpsHomTerm chip c))
        (.letUnit (.fvar 0)
          (Term.subst (Term.mkLetBox c 1 (.fvar 0) (.letUnit (.fvar 1) (.box (c + d) .unit)))
            0 (.box c .unit))) (.box (c + d) .unit) :=
      DefEq.subst_letUnit_single 0 (HasType.var 0 .unit) (HasType.box c HasType.unit)
        hmid.hasType_right (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip []
        (Term.subst (Term.mkLetBox c 1 (.fvar 0) (.letUnit (.fvar 1) (.box (c + d) .unit)))
          0 (.box c .unit)) (.box (c + d) .unit) (.box (c + d) .unit) := by
      have hsub : Term.subst (chip := chip)
          (Term.mkLetBox c 1 (.fvar 0) (.letUnit (.fvar 1) (.box (c + d) .unit)))
          0 (.box c .unit) =
          Term.mkLetBox c 1 (.box c .unit) (.letUnit (.fvar 1) (.box (c + d) .unit)) := by
        simp [Term.mkLetBox_eq]
      rw [hsub]
      have hb : DefEq chip []
          (Term.mkLetBox c 1 (.box c .unit) (.letUnit (.fvar 1) (.box (c + d) .unit)))
          (.letUnit .unit (.box (c + d) .unit)) (.box (c + d) .unit) := by
        have ht1 : HasType chip [(1, c, .unit)] (.letUnit (.fvar 1) (.box (c + d) .unit))
            (.box (c + d) .unit) := by
          have h0 := HasType.letUnit c (HasType.var (chip := chip) 1 .unit)
            (HasType.box (c + d) HasType.unit) (by simp [ctxValid_cons_iff])
          simpa using h0
        have h0 := DefEq.beta_box c c 1 HasType.unit ht1 (by simp)
        simpa using h0
      exact hb.trans (DefEq.beta_unit (HasType.box (c + d) HasType.unit))
    exact hs1.trans (h1.trans (DefEq.letUnit_cong 0 (DefEq.refl (HasType.var 0 .unit)) h2
      (by simp [ctxValid_cons_iff])))
  tensor A B := by
    change SyntaxHom.comp
        (SyntaxHom.comp (syntaxActMuHom c (.box d A) (.box d B))
          (syntaxActMap c (syntaxActMuHom d A B)))
        (syntaxActMulHom c d (.tensor A B)) =
      SyntaxHom.comp (syntaxTensorHom (syntaxActMulHom c d A) (syntaxActMulHom c d B))
        (syntaxActMuHom (c + d) A B)
    rw [SyntaxHom.comp_assoc]
    apply SyntaxHom.sound
    let canon : Term chip :=
      Term.mkLetPair 1 2 (.fvar 0)
        (Term.mkLetBox c 3 (.fvar 1)
          (Term.mkLetBox d 4 (.fvar 3)
            (Term.mkLetBox c 5 (.fvar 2)
              (Term.mkLetBox d 6 (.fvar 5) (.box (c + d) (.pair (.fvar 4) (.fvar 6)))))))
    -- Helper: typing of `(4, c+d, A), (6, c+d, B) ⊢ box (c+d) (4, 6)`
    -- LHS: first reduce `syntaxActMap c (syntaxActMuHom d A B) ≫ syntaxActMulHom c d (A ⊗ B)`
    let lMid : Term chip :=
      Term.mkLetBox c 10 (.fvar 0)
        (Term.mkLetPair 11 12 (.fvar 10)
          (Term.mkLetBox d 13 (.fvar 11)
            (Term.mkLetBox d 14 (.fvar 12) (.box (c + d) (.pair (.fvar 13) (.fvar 14))))))
    have hL_mid : DefEq chip [(0, 0, .box c (.tensor (.box d A) (.box d B)))]
        (Term.subst (syntaxActMulHomTerm chip c d) 0
          (syntaxActMapTerm c (syntaxActMuHomTerm chip d)))
        lMid (.box (c + d) (.tensor A B)) := by
      rw [syntaxActMapTerm_alpha c (hasType_syntaxActMuHomTerm d A B) 10]
      have h1 : DefEq chip [(0, 0, .box c (.tensor (.box d A) (.box d B)))]
          (Term.subst (syntaxActMulHomTerm chip c d) 0
            (Term.mkLetBox c 10 (.fvar 0)
              (.box c (Term.subst (syntaxActMuHomTerm chip d) 0 (.fvar 10)))))
          (Term.mkLetBox c 10 (.fvar 0)
            (Term.subst (syntaxActMulHomTerm chip c d) 0
              (.box c (Term.subst (syntaxActMuHomTerm chip d) 0 (.fvar 10)))))
          (.box (c + d) (.tensor A B)) :=
        DefEq.subst_letBox_same_single c (HasType.var 0 _)
          (hasType_box_single c ((hasType_syntaxActMuHomTerm d A B).rename_single (y := 10)))
          (hasType_syntaxActMulHomTerm c d (.tensor A B)) (by simp [ctxValid_cons_iff])
      have h2 : DefEq chip [(10, c, .tensor (.box d A) (.box d B))]
          (Term.subst (syntaxActMulHomTerm chip c d) 0
            (.box c (Term.subst (syntaxActMuHomTerm chip d) 0 (.fvar 10))))
          (Term.mkLetPair 11 12 (.fvar 10)
            (Term.mkLetBox d 13 (.fvar 11)
              (Term.mkLetBox d 14 (.fvar 12) (.box (c + d) (.pair (.fvar 13) (.fvar 14))))))
          (.box (c + d) (.tensor A B)) := by
        have hsm : Term.subst (syntaxActMuHomTerm chip d) 0 (.fvar 10) =
            Term.mkLetPair 11 12 (.fvar 10)
              (Term.mkLetBox d 13 (.fvar 11)
                (Term.mkLetBox d 14 (.fvar 12) (.box d (.pair (.fvar 13) (.fvar 14))))) := by
          simp [syntaxActMuHomTerm_eq, Term.mkLetPair_eq, Term.mkLetBox_eq]
        rw [hsm]
        have hc1 : DefEq chip [(10, c, .tensor (.box d A) (.box d B))]
            (.box c (Term.mkLetPair 11 12 (.fvar 10)
              (Term.mkLetBox d 13 (.fvar 11)
                (Term.mkLetBox d 14 (.fvar 12) (.box d (.pair (.fvar 13) (.fvar 14)))))))
            (Term.mkLetPair 11 12 (.fvar 10)
              (.box c (Term.mkLetBox d 13 (.fvar 11)
                (Term.mkLetBox d 14 (.fvar 12) (.box d (.pair (.fvar 13) (.fvar 14)))))))
            (.box c (.box d (.tensor A B))) := by
          have h0 := DefEq.comm_pair_box 0 c 11 12 (by decide) (HasType.var 10 _)
            (hasType_box_pair_mkLetBox d 11 12 13 14 (by decide) (by decide) (by decide) A B)
            (by simp [ctxValid_cons_iff])
          simpa using h0.symm
        have hc2 : DefEq chip [(11, c, .box d A), (12, c, .box d B)]
            (.box c (Term.mkLetBox d 13 (.fvar 11)
              (Term.mkLetBox d 14 (.fvar 12) (.box d (.pair (.fvar 13) (.fvar 14))))))
            (Term.mkLetBox d 13 (.fvar 11)
              (.box c (Term.mkLetBox d 14 (.fvar 12) (.box d (.pair (.fvar 13) (.fvar 14))))))
            (.box c (.box d (.tensor A B))) := by
          have h0 := DefEq.comm_box_box d c d 13 (HasType.var 11 (.box d A))
            ((hasType_mkLetBox_same d (HasType.var 12 (.box d B))
              ((hasType_box_pair d 13 14 (by decide) A B).perm (perm_swap2 _ _))
              (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
            (by simp [ctxValid_cons_iff])
          simpa [add_sub_cancel_right] using h0.symm
        have hc3 : DefEq chip [(13, c + d, A), (12, c, .box d B)]
            (.box c (Term.mkLetBox d 14 (.fvar 12) (.box d (.pair (.fvar 13) (.fvar 14)))))
            (Term.mkLetBox d 14 (.fvar 12) (.box c (.box d (.pair (.fvar 13) (.fvar 14)))))
            (.box c (.box d (.tensor A B))) := by
          have h0 := DefEq.comm_box_box d c d 14 (HasType.var 12 (.box d B))
            ((hasType_box_pair d 13 14 (by decide) A B).perm (perm_swap2 _ _))
            (by simp [ctxValid_cons_iff])
          simpa [add_sub_cancel_right] using (h0.perm (perm_swap2 _ _)).symm
        have hbox_all : DefEq chip [(10, c, .tensor (.box d A) (.box d B))]
            (.box c (Term.mkLetPair 11 12 (.fvar 10)
              (Term.mkLetBox d 13 (.fvar 11)
                (Term.mkLetBox d 14 (.fvar 12) (.box d (.pair (.fvar 13) (.fvar 14)))))))
            (Term.mkLetPair 11 12 (.fvar 10)
              (Term.mkLetBox d 13 (.fvar 11)
                (Term.mkLetBox d 14 (.fvar 12) (.box c (.box d (.pair (.fvar 13) (.fvar 14)))))))
            (.box c (.box d (.tensor A B))) := by
          have hc23 : DefEq chip [(11, c, .box d A), (12, c, .box d B)]
              (.box c (Term.mkLetBox d 13 (.fvar 11)
                (Term.mkLetBox d 14 (.fvar 12) (.box d (.pair (.fvar 13) (.fvar 14))))))
              (Term.mkLetBox d 13 (.fvar 11)
                (Term.mkLetBox d 14 (.fvar 12) (.box c (.box d (.pair (.fvar 13) (.fvar 14))))))
              (.box c (.box d (.tensor A B))) := by
            have hcong := DefEq.mkLetBox_cong d (c + d) (DefEq.refl (HasType.var 11 (.box d A)))
              hc3 (by simp [ctxValid_cons_iff])
            exact hc2.trans (by simpa [add_sub_cancel_right] using hcong)
          have hcong2 := DefEq.mkLetPair_cong c (by decide)
            (DefEq.refl (HasType.var 10 (.tensor (.box d A) (.box d B)))) hc23
              (by simp [ctxValid_cons_iff])
          exact hc1.trans (by simpa using hcong2)
        have hf : DefEq chip [(10, c, .tensor (.box d A) (.box d B))]
            (Term.subst (syntaxActMulHomTerm chip c d) 0
              (.box c (Term.mkLetPair 11 12 (.fvar 10)
                (Term.mkLetBox d 13 (.fvar 11)
                  (Term.mkLetBox d 14 (.fvar 12) (.box d (.pair (.fvar 13) (.fvar 14))))))))
            (Term.subst (syntaxActMulHomTerm chip c d) 0
              (Term.mkLetPair 11 12 (.fvar 10)
                (Term.mkLetBox d 13 (.fvar 11)
                  (Term.mkLetBox d 14 (.fvar 12) (.box c (.box d (.pair (.fvar 13) (.fvar 14))))))))
            (.box (c + d) (.tensor A B)) := by
          simpa [shiftCtx_zero] using
            DefEq.functionality hbox_all (hasType_syntaxActMulHomTerm c d (.tensor A B))
              (by simp [ctxValid_cons_iff])
        have hbox2_ty : HasType chip [(13, c + d, A), (14, c + d, B)]
            (.box c (.box d (.pair (.fvar 13) (.fvar 14)))) (.box c (.box d (.tensor A B))) := by
          simpa using HasType.box c (hasType_box_pair d 13 14 (by decide) A B)
        have hlb14_ty : HasType chip [(13, c + d, A), (12, c, .box d B)]
            (Term.mkLetBox d 14 (.fvar 12) (.box c (.box d (.pair (.fvar 13) (.fvar 14)))))
            (.box c (.box d (.tensor A B))) := by
          have h0 := HasType.mkLetBox d (c + d) (HasType.var 12 (.box d B))
            (hbox2_ty.perm (perm_swap2 _ _)) (by simp [ctxValid_cons_iff])
          simpa [add_sub_cancel_right] using h0.perm (perm_swap2 _ _)
        have hlb13_ty : HasType chip [(11, c, .box d A), (12, c, .box d B)]
            (Term.mkLetBox d 13 (.fvar 11)
              (Term.mkLetBox d 14 (.fvar 12) (.box c (.box d (.pair (.fvar 13) (.fvar 14))))))
            (.box c (.box d (.tensor A B))) := by
          have h0 := HasType.mkLetBox d (c + d) (HasType.var 11 (.box d A)) hlb14_ty
            (by simp [ctxValid_cons_iff])
          simpa [add_sub_cancel_right] using h0
        have hp1 : DefEq chip [(10, c, .tensor (.box d A) (.box d B))]
            (Term.subst (syntaxActMulHomTerm chip c d) 0
              (Term.mkLetPair 11 12 (.fvar 10)
                (Term.mkLetBox d 13 (.fvar 11)
                  (Term.mkLetBox d 14 (.fvar 12) (.box c (.box d (.pair (.fvar 13) (.fvar 14))))))))
            (Term.mkLetPair 11 12 (.fvar 10)
              (Term.subst (syntaxActMulHomTerm chip c d) 0
                (Term.mkLetBox d 13 (.fvar 11)
                  (Term.mkLetBox d 14 (.fvar 12) (.box c (.box d (.pair (.fvar 13) (.fvar 14))))))))
            (.box (c + d) (.tensor A B)) := by
          have h0 := DefEq.subst_letPair_single c (by decide) (HasType.var 10 _) hlb13_ty
            (hasType_syntaxActMulHomTerm c d (.tensor A B)) (by simp [ctxValid_cons_iff])
          simpa using h0
        have hp2 : DefEq chip [(11, c, .box d A), (12, c, .box d B)]
            (Term.subst (syntaxActMulHomTerm chip c d) 0
              (Term.mkLetBox d 13 (.fvar 11)
                (Term.mkLetBox d 14 (.fvar 12) (.box c (.box d (.pair (.fvar 13) (.fvar 14)))))))
            (Term.mkLetBox d 13 (.fvar 11)
              (Term.subst (syntaxActMulHomTerm chip c d) 0
                (Term.mkLetBox d 14 (.fvar 12) (.box c (.box d (.pair (.fvar 13) (.fvar 14)))))))
            (.box (c + d) (.tensor A B)) := by
          have h0 := DefEq.subst_letBox d (c + d) 0 (HasType.var 11 _) hlb14_ty
            (hasType_syntaxActMulHomTerm c d (.tensor A B)) (by simp) (by simp [ctxValid_cons_iff])
          simpa [add_sub_cancel_right] using h0
        have hp3 : DefEq chip [(13, c + d, A), (12, c, .box d B)]
            (Term.subst (syntaxActMulHomTerm chip c d) 0
              (Term.mkLetBox d 14 (.fvar 12) (.box c (.box d (.pair (.fvar 13) (.fvar 14))))))
            (Term.mkLetBox d 14 (.fvar 12)
              (Term.subst (syntaxActMulHomTerm chip c d) 0
                (.box c (.box d (.pair (.fvar 13) (.fvar 14))))))
            (.box (c + d) (.tensor A B)) := by
          have h0 := DefEq.subst_letBox d (c + d) 0 (HasType.var 12 _)
            (hbox2_ty.perm (perm_swap2 _ _)) (hasType_syntaxActMulHomTerm c d (.tensor A B))
            (by simp) (by simp [ctxValid_cons_iff])
          simpa [add_sub_cancel_right] using h0.perm (perm_swap2 _ _)
        have hred : DefEq chip [(14, c + d, B), (13, c + d, A)]
            (Term.subst (syntaxActMulHomTerm chip c d) 0
              (.box c (.box d (.pair (.fvar 13) (.fvar 14)))))
            (.box (c + d) (.pair (.fvar 13) (.fvar 14))) (.box (c + d) (.tensor A B)) := by
          rw [syntaxActMulHomTerm_alpha c d 15 16]
          have hsub : Term.subst (chip := chip)
              (Term.mkLetBox c 15 (.fvar 0)
                (Term.mkLetBox d 16 (.fvar 15) (.box (c + d) (.fvar 16))))
              0 (.box c (.box d (.pair (.fvar 13) (.fvar 14)))) =
              Term.mkLetBox c 15 (.box c (.box d (.pair (.fvar 13) (.fvar 14))))
                (Term.mkLetBox d 16 (.fvar 15) (.box (c + d) (.fvar 16))) := by
            simp [Term.mkLetBox_eq]
          rw [hsub]
          have hb1 : DefEq chip [(13, c + d, A), (14, c + d, B)]
              (Term.mkLetBox c 15 (.box c (.box d (.pair (.fvar 13) (.fvar 14))))
                (Term.mkLetBox d 16 (.fvar 15) (.box (c + d) (.fvar 16))))
              (Term.mkLetBox d 16 (.box d (.pair (.fvar 13) (.fvar 14))) (.box (c + d) (.fvar 16)))
              (.box (c + d) (.tensor A B)) := by
            have h0 := DefEq.beta_box c c 15 (hasType_box_pair d 13 14 (by decide) A B)
              (hasType_mkLetBox_add c d 15 16 (.tensor A B)) (by simp [ctxValid_cons_iff])
            simpa [Term.mkLetBox_eq] using h0
          have hb2 : DefEq chip [(13, c + d, A), (14, c + d, B)]
              (Term.mkLetBox d 16 (.box d (.pair (.fvar 13) (.fvar 14))) (.box (c + d) (.fvar 16)))
              (.box (c + d) (.pair (.fvar 13) (.fvar 14))) (.box (c + d) (.tensor A B)) := by
            have h0 := DefEq.beta_box d (c + d) 16
              (HasType.pair (HasType.var 13 A) (HasType.var 14 B) (by simp [ctxValid_cons_iff]))
              (hasType_box_var (c + d) 16 (.tensor A B)) (by simp [ctxValid_cons_iff])
            simpa using h0
          exact (hb1.trans hb2).perm (perm_swap2 _ _)
        have hcong3 : DefEq chip [(13, c + d, A), (12, c, .box d B)]
            (Term.mkLetBox d 14 (.fvar 12)
              (Term.subst (syntaxActMulHomTerm chip c d) 0
                (.box c (.box d (.pair (.fvar 13) (.fvar 14))))))
            (Term.mkLetBox d 14 (.fvar 12) (.box (c + d) (.pair (.fvar 13) (.fvar 14))))
            (.box (c + d) (.tensor A B)) := by
          have h0 := DefEq.mkLetBox_cong d (c + d) (DefEq.refl (HasType.var 12 (.box d B))) hred
            (by simp [ctxValid_cons_iff])
          simpa [add_sub_cancel_right] using h0.perm (perm_swap2 _ _)
        have hcong2 : DefEq chip [(11, c, .box d A), (12, c, .box d B)]
            (Term.mkLetBox d 13 (.fvar 11)
              (Term.subst (syntaxActMulHomTerm chip c d) 0
                (Term.mkLetBox d 14 (.fvar 12) (.box c (.box d (.pair (.fvar 13) (.fvar 14)))))))
            (Term.mkLetBox d 13 (.fvar 11)
              (Term.mkLetBox d 14 (.fvar 12) (.box (c + d) (.pair (.fvar 13) (.fvar 14)))))
            (.box (c + d) (.tensor A B)) := by
          have h0 := DefEq.mkLetBox_cong d (c + d) (DefEq.refl (HasType.var 11 (.box d A)))
            (hp3.trans hcong3) (by simp [ctxValid_cons_iff])
          simpa [add_sub_cancel_right] using h0
        have hcong1 : DefEq chip [(10, c, .tensor (.box d A) (.box d B))]
            (Term.mkLetPair 11 12 (.fvar 10)
              (Term.subst (syntaxActMulHomTerm chip c d) 0
                (Term.mkLetBox d 13 (.fvar 11)
                  (Term.mkLetBox d 14 (.fvar 12) (.box c (.box d (.pair (.fvar 13) (.fvar 14))))))))
            (Term.mkLetPair 11 12 (.fvar 10)
              (Term.mkLetBox d 13 (.fvar 11)
                (Term.mkLetBox d 14 (.fvar 12) (.box (c + d) (.pair (.fvar 13) (.fvar 14))))))
            (.box (c + d) (.tensor A B)) := by
          have h0 := DefEq.mkLetPair_cong c (by decide)
            (DefEq.refl (HasType.var 10 _)) (hp2.trans hcong2) (by simp [ctxValid_cons_iff])
          simpa using h0
        exact hf.trans (hp1.trans hcong1)
      exact h1.trans (defEq_mkLetBox_same_cong c (DefEq.refl (HasType.var 0 _)) h2
        (by simp [ctxValid_cons_iff]))
    have hLHS : DefEq chip [(0, 0, .tensor (.box c (.box d A)) (.box c (.box d B)))]
        (Term.subst (Term.subst (syntaxActMulHomTerm chip c d) 0
          (syntaxActMapTerm c (syntaxActMuHomTerm chip d)))
          0 (syntaxActMuHomTerm chip c))
        canon (.box (c + d) (.tensor A B)) := by
      have hs1 := DefEq.subst_single (hasType_syntaxActMuHomTerm c (.box d A) (.box d B)) hL_mid
      have h1 : DefEq chip [(0, 0, .tensor (.box c (.box d A)) (.box c (.box d B)))]
          (Term.subst lMid 0 (syntaxActMuHomTerm chip c))
          (Term.mkLetPair 1 2 (.fvar 0)
            (Term.subst lMid 0 (Term.mkLetBox c 3 (.fvar 1)
              (Term.mkLetBox c 5 (.fvar 2) (.box c (.pair (.fvar 3) (.fvar 5)))))))
          (.box (c + d) (.tensor A B)) := by
        rw [syntaxActMuHomTerm_alpha c 1 2 3 5 (by decide) (by decide) (by decide)]
        exact DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
          (hasType_box_pair_mkLetBox c 1 2 3 5 (by decide) (by decide) (by decide)
            (.box d A) (.box d B))
          hL_mid.hasType_right (by simp [ctxValid_cons_iff])
      have h2 : DefEq chip [(1, 0, .box c (.box d A)), (2, 0, .box c (.box d B))]
          (Term.subst lMid 0 (Term.mkLetBox c 3 (.fvar 1)
            (Term.mkLetBox c 5 (.fvar 2) (.box c (.pair (.fvar 3) (.fvar 5))))))
          (Term.mkLetBox c 3 (.fvar 1)
            (Term.subst lMid 0 (Term.mkLetBox c 5 (.fvar 2) (.box c (.pair (.fvar 3) (.fvar 5))))))
          (.box (c + d) (.tensor A B)) :=
        DefEq.subst_letBox_same_single c (HasType.var 1 _)
          ((hasType_mkLetBox_same c (HasType.var 2 _)
            ((hasType_box_pair c 3 5 (by decide) (.box d A) (.box d B)).perm (perm_swap2 _ _))
            (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
          hL_mid.hasType_right (by simp [ctxValid_cons_iff])
      have h3 : DefEq chip [(3, c, .box d A), (2, 0, .box c (.box d B))]
          (Term.subst lMid 0 (Term.mkLetBox c 5 (.fvar 2) (.box c (.pair (.fvar 3) (.fvar 5)))))
          (Term.mkLetBox c 5 (.fvar 2)
            (Term.subst lMid 0 (.box c (.pair (.fvar 3) (.fvar 5)))))
          (.box (c + d) (.tensor A B)) :=
        (DefEq.subst_letBox_same_single c (HasType.var 2 _)
          ((hasType_box_pair c 3 5 (by decide) (.box d A) (.box d B)).perm (perm_swap2 _ _))
          hL_mid.hasType_right (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)
      have h4 : DefEq chip [(5, c, .box d B), (3, c, .box d A)]
          (Term.subst lMid 0 (.box c (.pair (.fvar 3) (.fvar 5))))
          (Term.mkLetBox d 4 (.fvar 3)
            (Term.mkLetBox d 6 (.fvar 5) (.box (c + d) (.pair (.fvar 4) (.fvar 6)))))
          (.box (c + d) (.tensor A B)) := by
        have hsub : Term.subst lMid 0 (.box c (.pair (.fvar 3) (.fvar 5))) =
            Term.mkLetBox c 10 (.box c (.pair (.fvar 3) (.fvar 5)))
              (Term.mkLetPair 11 12 (.fvar 10)
                (Term.mkLetBox d 4 (.fvar 11)
                  (Term.mkLetBox d 6 (.fvar 12) (.box (c + d) (.pair (.fvar 4) (.fvar 6)))))) := by
          simp [lMid, Term.mkLetBox_eq, Term.mkLetPair_eq]
        rw [hsub]
        have hlp_ty : HasType chip [(10, c, .tensor (.box d A) (.box d B))]
            (Term.mkLetPair 11 12 (.fvar 10)
              (Term.mkLetBox d 4 (.fvar 11)
                (Term.mkLetBox d 6 (.fvar 12) (.box (c + d) (.pair (.fvar 4) (.fvar 6))))))
            (.box (c + d) (.tensor A B)) := by
          have hb6 : HasType chip [(4, c + d, A), (12, c, .box d B)]
              (Term.mkLetBox d 6 (.fvar 12) (.box (c + d) (.pair (.fvar 4) (.fvar 6))))
              (.box (c + d) (.tensor A B)) := by
            have h0 := HasType.mkLetBox d (c + d) (HasType.var 12 (.box d B))
              ((hasType_box_pair (c + d) 4 6 (by decide) A B).perm (perm_swap2 _ _))
              (by simp [ctxValid_cons_iff])
            simpa [add_sub_cancel_right] using h0.perm (perm_swap2 _ _)
          have hb4 : HasType chip [(11, c, .box d A), (12, c, .box d B)]
              (Term.mkLetBox d 4 (.fvar 11)
                (Term.mkLetBox d 6 (.fvar 12) (.box (c + d) (.pair (.fvar 4) (.fvar 6)))))
              (.box (c + d) (.tensor A B)) := by
            have h0 := HasType.mkLetBox d (c + d) (HasType.var 11 (.box d A)) hb6
              (by simp [ctxValid_cons_iff])
            simpa [add_sub_cancel_right] using h0
          have h0 := HasType.mkLetPair c (by decide) (HasType.var 10 _) hb4
            (by simp [ctxValid_cons_iff])
          simpa using h0
        have hb1 : DefEq chip [(3, c, .box d A), (5, c, .box d B)]
            (Term.mkLetBox c 10 (.box c (.pair (.fvar 3) (.fvar 5)))
              (Term.mkLetPair 11 12 (.fvar 10)
                (Term.mkLetBox d 4 (.fvar 11)
                  (Term.mkLetBox d 6 (.fvar 12) (.box (c + d) (.pair (.fvar 4) (.fvar 6)))))))
            (Term.mkLetPair 11 12 (.pair (.fvar 3) (.fvar 5))
              (Term.mkLetBox d 4 (.fvar 11)
                (Term.mkLetBox d 6 (.fvar 12) (.box (c + d) (.pair (.fvar 4) (.fvar 6))))))
            (.box (c + d) (.tensor A B)) := by
          have h0 := DefEq.beta_box c c 10
            (HasType.pair (HasType.var 3 _) (HasType.var 5 _) (by simp [ctxValid_cons_iff]))
            hlp_ty (by simp [ctxValid_cons_iff])
          simpa [Term.mkLetPair_eq, Term.mkLetBox_eq] using h0
        have hb2 : DefEq chip [(3, c, .box d A), (5, c, .box d B)]
            (Term.mkLetPair 11 12 (.pair (.fvar 3) (.fvar 5))
              (Term.mkLetBox d 4 (.fvar 11)
                (Term.mkLetBox d 6 (.fvar 12) (.box (c + d) (.pair (.fvar 4) (.fvar 6))))))
            (Term.mkLetBox d 4 (.fvar 3)
              (Term.mkLetBox d 6 (.fvar 5) (.box (c + d) (.pair (.fvar 4) (.fvar 6)))))
            (.box (c + d) (.tensor A B)) := by
          have hb6 : HasType chip [(4, c + d, A), (12, c, .box d B)]
              (Term.mkLetBox d 6 (.fvar 12) (.box (c + d) (.pair (.fvar 4) (.fvar 6))))
              (.box (c + d) (.tensor A B)) := by
            have h0 := HasType.mkLetBox d (c + d) (HasType.var 12 (.box d B))
              ((hasType_box_pair (c + d) 4 6 (by decide) A B).perm (perm_swap2 _ _))
              (by simp [ctxValid_cons_iff])
            simpa [add_sub_cancel_right] using h0.perm (perm_swap2 _ _)
          have hb4 : HasType chip [(11, c, .box d A), (12, c, .box d B)]
              (Term.mkLetBox d 4 (.fvar 11)
                (Term.mkLetBox d 6 (.fvar 12) (.box (c + d) (.pair (.fvar 4) (.fvar 6)))))
              (.box (c + d) (.tensor A B)) := by
            have h0 := HasType.mkLetBox d (c + d) (HasType.var 11 (.box d A)) hb6
              (by simp [ctxValid_cons_iff])
            simpa [add_sub_cancel_right] using h0
          have h0 := DefEq.beta_pair c 11 12 (by decide) (by simp)
            (HasType.var 3 (.box d A)) (HasType.var 5 (.box d B)) hb4 (by simp [ctxValid_cons_iff])
          simpa [Term.mkLetBox_eq] using h0
        exact (hb1.trans hb2).perm (perm_swap2 _ _)
      have hswap : DefEq chip [(3, c, .box d A), (2, 0, .box c (.box d B))]
          (Term.mkLetBox c 5 (.fvar 2)
            (Term.mkLetBox d 4 (.fvar 3)
              (Term.mkLetBox d 6 (.fvar 5) (.box (c + d) (.pair (.fvar 4) (.fvar 6))))))
          (Term.mkLetBox d 4 (.fvar 3)
            (Term.mkLetBox c 5 (.fvar 2)
              (Term.mkLetBox d 6 (.fvar 5) (.box (c + d) (.pair (.fvar 4) (.fvar 6))))))
          (.box (c + d) (.tensor A B)) := by
        have hb6 : HasType chip [(4, c + d, A), (5, c, .box d B)]
            (Term.mkLetBox d 6 (.fvar 5) (.box (c + d) (.pair (.fvar 4) (.fvar 6))))
            (.box (c + d) (.tensor A B)) := by
          have h0 := HasType.mkLetBox d (c + d) (HasType.var 5 (.box d B))
            ((hasType_box_pair (c + d) 4 6 (by decide) A B).perm (perm_swap2 _ _))
            (by simp [ctxValid_cons_iff])
          simpa [add_sub_cancel_right] using h0.perm (perm_swap2 _ _)
        have h0 := DefEq.comm_box_letBox_r d c (c + d) c 4 5 (HasType.var 3 (.box d A))
          (HasType.var 2 (.box c (.box d B))) hb6 (by simp) (by simp)
          (by simp [ctxValid_cons_iff])
        simpa [sub_self, add_sub_cancel_right] using h0.symm
      exact hs1.trans (h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
        (h2.trans (defEq_mkLetBox_same_cong c (DefEq.refl (HasType.var 1 _))
          ((h3.trans ((defEq_mkLetBox_same_cong c (DefEq.refl (HasType.var 2 _)) h4
            (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))).trans hswap)
          (by simp [ctxValid_cons_iff])))
        (by simp [ctxValid_cons_iff])))
    have hRHS : DefEq chip [(0, 0, .tensor (.box c (.box d A)) (.box c (.box d B)))]
        (Term.subst (syntaxActMuHomTerm chip (c + d)) 0
          (syntaxTensorTerm (syntaxActMulHomTerm chip c d) (syntaxActMulHomTerm chip c d)))
        canon (.box (c + d) (.tensor A B)) := by
      have h1 : DefEq chip [(0, 0, .tensor (.box c (.box d A)) (.box c (.box d B)))]
          (Term.subst (syntaxActMuHomTerm chip (c + d)) 0
            (syntaxTensorTerm (syntaxActMulHomTerm chip c d) (syntaxActMulHomTerm chip c d)))
          (Term.mkLetPair 1 2 (.fvar 0)
            (Term.subst (syntaxActMuHomTerm chip (c + d)) 0
              (.pair (Term.subst (syntaxActMulHomTerm chip c d) 0 (.fvar 1))
                (Term.subst (syntaxActMulHomTerm chip c d) 0 (.fvar 2)))))
          (.box (c + d) (.tensor A B)) :=
        DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
          (HasType.pair (hasType_syntaxActMulHomTerm c d A).rename_single
            (hasType_syntaxActMulHomTerm c d B).rename_single (by simp [ctxValid_cons_iff]))
          (hasType_syntaxActMuHomTerm (c + d) A B) (by simp [ctxValid_cons_iff])
      have h2 : DefEq chip [(1, 0, .box c (.box d A)), (2, 0, .box c (.box d B))]
          (Term.subst (syntaxActMuHomTerm chip (c + d)) 0
            (.pair (Term.subst (syntaxActMulHomTerm chip c d) 0 (.fvar 1))
              (Term.subst (syntaxActMulHomTerm chip c d) 0 (.fvar 2))))
          (Term.mkLetBox c 3 (.fvar 1)
            (Term.mkLetBox d 4 (.fvar 3)
              (Term.mkLetBox c 5 (.fvar 2)
                (Term.mkLetBox d 6 (.fvar 5) (.box (c + d) (.pair (.fvar 4) (.fvar 6)))))))
          (.box (c + d) (.tensor A B)) := by
        have hs1 : Term.subst (syntaxActMulHomTerm chip c d) 0 (.fvar 1) =
            Term.mkLetBox c 3 (.fvar 1) (Term.mkLetBox d 4 (.fvar 3) (.box (c + d) (.fvar 4))) := by
          simp [syntaxActMulHomTerm, Term.mkLetBox_eq]
        have hs2 : Term.subst (syntaxActMulHomTerm chip c d) 0 (.fvar 2) =
            Term.mkLetBox c 5 (.fvar 2) (Term.mkLetBox d 6 (.fvar 5) (.box (c + d) (.fvar 6))) := by
          simp [syntaxActMulHomTerm, Term.mkLetBox_eq]
        rw [hs1, hs2]
        let tB : Term chip :=
          Term.mkLetBox c 5 (.fvar 2) (Term.mkLetBox d 6 (.fvar 5) (.box (c + d) (.fvar 6)))
        have htB : HasType chip [(2, 0, .box c (.box d B))] tB (.box (c + d) B) :=
          hasType_mkLetBox_same c (HasType.var 2 _) (hasType_mkLetBox_add c d 5 6 B)
            (by simp [ctxValid_cons_iff])
        have hcp1 : DefEq chip [(1, 0, .box c (.box d A)), (2, 0, .box c (.box d B))]
            (.pair (Term.mkLetBox c 3 (.fvar 1)
              (Term.mkLetBox d 4 (.fvar 3) (.box (c + d) (.fvar 4)))) tB)
            (Term.mkLetBox c 3 (.fvar 1)
              (.pair (Term.mkLetBox d 4 (.fvar 3) (.box (c + d) (.fvar 4))) tB))
            (.tensor (.box (c + d) A) (.box (c + d) B)) := by
          have h0 := DefEq.comm_box_pair_l c c 3 (HasType.var 1 _) (hasType_mkLetBox_add c d 3 4 A)
            htB (by simp) (by simp [ctxValid_cons_iff])
          simpa [sub_self, shiftCtx_zero] using h0.symm
        have hcp2 : DefEq chip [(3, c, .box d A), (2, 0, .box c (.box d B))]
            (.pair (Term.mkLetBox d 4 (.fvar 3) (.box (c + d) (.fvar 4))) tB)
            (Term.mkLetBox d 4 (.fvar 3) (.pair (.box (c + d) (.fvar 4)) tB))
            (.tensor (.box (c + d) A) (.box (c + d) B)) := by
          have h0 := DefEq.comm_box_pair_l d (c + d) 4 (HasType.var 3 (.box d A))
            (hasType_box_var (c + d) 4 A) htB (by simp) (by simp [ctxValid_cons_iff])
          simpa [add_sub_cancel_right] using h0.symm
        have hcp3 : DefEq chip [(4, c + d, A), (2, 0, .box c (.box d B))]
            (.pair (.box (c + d) (.fvar 4)) tB)
            (Term.mkLetBox c 5 (.fvar 2)
              (.pair (.box (c + d) (.fvar 4))
                (Term.mkLetBox d 6 (.fvar 5) (.box (c + d) (.fvar 6)))))
            (.tensor (.box (c + d) A) (.box (c + d) B)) := by
          have h0 := DefEq.comm_box_pair_r c c 5 (HasType.var 2 _) (hasType_box_var (c + d) 4 A)
            (hasType_mkLetBox_add c d 5 6 B) (by simp) (by simp [ctxValid_cons_iff])
          simpa [sub_self, shiftCtx_zero] using (h0.perm (perm_swap2 _ _)).symm
        have hcp4 : DefEq chip [(4, c + d, A), (5, c, .box d B)]
            (.pair (.box (c + d) (.fvar 4))
              (Term.mkLetBox d 6 (.fvar 5) (.box (c + d) (.fvar 6))))
            (Term.mkLetBox d 6 (.fvar 5)
              (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6))))
            (.tensor (.box (c + d) A) (.box (c + d) B)) := by
          have h0 := DefEq.comm_box_pair_r d (c + d) 6 (HasType.var 5 (.box d B))
            (hasType_box_var (c + d) 4 A) (hasType_box_var (c + d) 6 B)
            (by simp) (by simp [ctxValid_cons_iff])
          simpa [add_sub_cancel_right] using (h0.perm (perm_swap2 _ _)).symm
        have hcp34 : DefEq chip [(4, c + d, A), (2, 0, .box c (.box d B))]
            (.pair (.box (c + d) (.fvar 4)) tB)
            (Term.mkLetBox c 5 (.fvar 2)
              (Term.mkLetBox d 6 (.fvar 5)
                (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6)))))
            (.tensor (.box (c + d) A) (.box (c + d) B)) :=
          hcp3.trans ((defEq_mkLetBox_same_cong c (DefEq.refl (HasType.var 2 _))
            (hcp4.perm (perm_swap2 _ _)) (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
        have hcp234 : DefEq chip [(3, c, .box d A), (2, 0, .box c (.box d B))]
            (.pair (Term.mkLetBox d 4 (.fvar 3) (.box (c + d) (.fvar 4))) tB)
            (Term.mkLetBox d 4 (.fvar 3)
              (Term.mkLetBox c 5 (.fvar 2)
                (Term.mkLetBox d 6 (.fvar 5)
                  (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6))))))
            (.tensor (.box (c + d) A) (.box (c + d) B)) := by
          have h0 := DefEq.mkLetBox_cong d (c + d) (DefEq.refl (HasType.var 3 (.box d A)))
            hcp34 (by simp [ctxValid_cons_iff])
          exact hcp2.trans (by simpa [add_sub_cancel_right] using h0)
        have hcp : DefEq chip [(1, 0, .box c (.box d A)), (2, 0, .box c (.box d B))]
            (.pair (Term.mkLetBox c 3 (.fvar 1)
              (Term.mkLetBox d 4 (.fvar 3) (.box (c + d) (.fvar 4)))) tB)
            (Term.mkLetBox c 3 (.fvar 1)
              (Term.mkLetBox d 4 (.fvar 3)
                (Term.mkLetBox c 5 (.fvar 2)
                  (Term.mkLetBox d 6 (.fvar 5)
                    (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6)))))))
            (.tensor (.box (c + d) A) (.box (c + d) B)) :=
          hcp1.trans (defEq_mkLetBox_same_cong c (DefEq.refl (HasType.var 1 _)) hcp234
            (by simp [ctxValid_cons_iff]))
        have hf : DefEq chip [(1, 0, .box c (.box d A)), (2, 0, .box c (.box d B))]
            (Term.subst (syntaxActMuHomTerm chip (c + d)) 0
              (.pair (Term.mkLetBox c 3 (.fvar 1)
                (Term.mkLetBox d 4 (.fvar 3) (.box (c + d) (.fvar 4)))) tB))
            (Term.subst (syntaxActMuHomTerm chip (c + d)) 0
              (Term.mkLetBox c 3 (.fvar 1)
                (Term.mkLetBox d 4 (.fvar 3)
                  (Term.mkLetBox c 5 (.fvar 2)
                    (Term.mkLetBox d 6 (.fvar 5)
                      (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6))))))))
            (.box (c + d) (.tensor A B)) := by
          simpa [shiftCtx_zero] using
            DefEq.functionality hcp (hasType_syntaxActMuHomTerm (c + d) A B)
              (by simp [ctxValid_cons_iff])
        have hpair_ty : HasType chip [(4, c + d, A), (6, c + d, B)]
            (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6)))
            (.tensor (.box (c + d) A) (.box (c + d) B)) :=
          HasType.pair (hasType_box_var (c + d) 4 A) (hasType_box_var (c + d) 6 B)
            (by simp [ctxValid_cons_iff])
        have hlb6_ty : HasType chip [(4, c + d, A), (5, c, .box d B)]
            (Term.mkLetBox d 6 (.fvar 5)
              (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6))))
            (.tensor (.box (c + d) A) (.box (c + d) B)) := by
          have h0 := HasType.mkLetBox d (c + d) (HasType.var 5 (.box d B))
            (hpair_ty.perm (perm_swap2 _ _)) (by simp [ctxValid_cons_iff])
          simpa [add_sub_cancel_right] using h0.perm (perm_swap2 _ _)
        have hlb5_ty : HasType chip [(4, c + d, A), (2, 0, .box c (.box d B))]
            (Term.mkLetBox c 5 (.fvar 2)
              (Term.mkLetBox d 6 (.fvar 5)
                (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6)))))
            (.tensor (.box (c + d) A) (.box (c + d) B)) :=
          (hasType_mkLetBox_same c (HasType.var 2 _) (hlb6_ty.perm (perm_swap2 _ _))
            (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)
        have hlb4_ty : HasType chip [(3, c, .box d A), (2, 0, .box c (.box d B))]
            (Term.mkLetBox d 4 (.fvar 3)
              (Term.mkLetBox c 5 (.fvar 2)
                (Term.mkLetBox d 6 (.fvar 5)
                  (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6))))))
            (.tensor (.box (c + d) A) (.box (c + d) B)) := by
          have h0 := HasType.mkLetBox d (c + d) (HasType.var 3 (.box d A)) hlb5_ty
            (by simp [ctxValid_cons_iff])
          simpa [add_sub_cancel_right] using h0
        have hp1 := DefEq.subst_letBox_same_single c (HasType.var 1 _) hlb4_ty
          (hasType_syntaxActMuHomTerm (c + d) A B) (by simp [ctxValid_cons_iff])
        have hp2 : DefEq chip [(3, c, .box d A), (2, 0, .box c (.box d B))]
            (Term.subst (syntaxActMuHomTerm chip (c + d)) 0
              (Term.mkLetBox d 4 (.fvar 3)
                (Term.mkLetBox c 5 (.fvar 2)
                  (Term.mkLetBox d 6 (.fvar 5)
                    (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6)))))))
            (Term.mkLetBox d 4 (.fvar 3)
              (Term.subst (syntaxActMuHomTerm chip (c + d)) 0
                (Term.mkLetBox c 5 (.fvar 2)
                  (Term.mkLetBox d 6 (.fvar 5)
                    (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6)))))))
            (.box (c + d) (.tensor A B)) := by
          have h0 := DefEq.subst_letBox d (c + d) 0 (HasType.var 3 _) hlb5_ty
            (hasType_syntaxActMuHomTerm (c + d) A B) (by simp) (by simp [ctxValid_cons_iff])
          simpa [add_sub_cancel_right] using h0
        have hp3 : DefEq chip [(4, c + d, A), (2, 0, .box c (.box d B))]
            (Term.subst (syntaxActMuHomTerm chip (c + d)) 0
              (Term.mkLetBox c 5 (.fvar 2)
                (Term.mkLetBox d 6 (.fvar 5)
                  (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6))))))
            (Term.mkLetBox c 5 (.fvar 2)
              (Term.subst (syntaxActMuHomTerm chip (c + d)) 0
                (Term.mkLetBox d 6 (.fvar 5)
                  (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6))))))
            (.box (c + d) (.tensor A B)) :=
          (DefEq.subst_letBox_same_single c (HasType.var 2 _) (hlb6_ty.perm (perm_swap2 _ _))
            (hasType_syntaxActMuHomTerm (c + d) A B)
              (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)
        have hp4 : DefEq chip [(5, c, .box d B), (4, c + d, A)]
            (Term.subst (syntaxActMuHomTerm chip (c + d)) 0
              (Term.mkLetBox d 6 (.fvar 5)
                (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6)))))
            (Term.mkLetBox d 6 (.fvar 5)
              (Term.subst (syntaxActMuHomTerm chip (c + d)) 0
                (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6)))))
            (.box (c + d) (.tensor A B)) := by
          have h0 := DefEq.subst_letBox d (c + d) 0 (HasType.var 5 _)
            (hpair_ty.perm (perm_swap2 _ _)) (hasType_syntaxActMuHomTerm (c + d) A B)
            (by simp) (by simp [ctxValid_cons_iff])
          simpa [add_sub_cancel_right] using h0
        have hred : DefEq chip [(6, c + d, B), (4, c + d, A)]
            (Term.subst (syntaxActMuHomTerm chip (c + d)) 0
              (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6))))
            (.box (c + d) (.pair (.fvar 4) (.fvar 6))) (.box (c + d) (.tensor A B)) := by
          rw [syntaxActMuHomTerm_alpha (c + d) 10 11 12 13 (by decide) (by decide) (by decide)]
          have hsub : Term.subst (chip := chip)
              (Term.mkLetPair 10 11 (.fvar 0)
                (Term.mkLetBox (c + d) 12 (.fvar 10)
                  (Term.mkLetBox (c + d) 13 (.fvar 11)
                    (.box (c + d) (.pair (.fvar 12) (.fvar 13))))))
              0 (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6))) =
              Term.mkLetPair 10 11 (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6)))
                (Term.mkLetBox (c + d) 12 (.fvar 10)
                  (Term.mkLetBox (c + d) 13 (.fvar 11)
                    (.box (c + d) (.pair (.fvar 12) (.fvar 13))))) := by
            simp [Term.mkLetPair_eq, Term.mkLetBox_eq]
          rw [hsub]
          have hb1 : DefEq chip [(4, c + d, A), (6, c + d, B)]
              (Term.mkLetPair 10 11 (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6)))
                (Term.mkLetBox (c + d) 12 (.fvar 10)
                  (Term.mkLetBox (c + d) 13 (.fvar 11)
                    (.box (c + d) (.pair (.fvar 12) (.fvar 13))))))
              (Term.mkLetBox (c + d) 12 (.box (c + d) (.fvar 4))
                (Term.mkLetBox (c + d) 13 (.box (c + d) (.fvar 6))
                  (.box (c + d) (.pair (.fvar 12) (.fvar 13)))))
              (.box (c + d) (.tensor A B)) := by
            have h0 := defEq_beta_pair0 (Θ := []) 10 11 (by decide) (by simp)
              (hasType_box_var (c + d) 4 A) (hasType_box_var (c + d) 6 B)
              (hasType_box_pair_mkLetBox (c + d) 10 11 12 13 (by decide) (by decide) (by decide)
                A B)
              (by simp [ctxValid_cons_iff])
            simpa [Term.mkLetBox_eq] using h0
          have hb2 : DefEq chip [(4, c + d, A), (6, c + d, B)]
              (Term.mkLetBox (c + d) 12 (.box (c + d) (.fvar 4))
                (Term.mkLetBox (c + d) 13 (.box (c + d) (.fvar 6))
                  (.box (c + d) (.pair (.fvar 12) (.fvar 13)))))
              (Term.mkLetBox (c + d) 13 (.box (c + d) (.fvar 6))
                (.box (c + d) (.pair (.fvar 4) (.fvar 13)))) (.box (c + d) (.tensor A B)) := by
            have h0 := DefEq.beta_box (c + d) (c + d) 12 (HasType.var 4 A)
              ((hasType_mkLetBox_same (c + d) (hasType_box_var (c + d) 6 B)
                ((hasType_box_pair (c + d) 12 13 (by decide) A B).perm (perm_swap2 _ _))
                (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
              (by simp [ctxValid_cons_iff])
            simpa [Term.mkLetBox_eq] using h0
          have hb3 : DefEq chip [(4, c + d, A), (6, c + d, B)]
              (Term.mkLetBox (c + d) 13 (.box (c + d) (.fvar 6))
                (.box (c + d) (.pair (.fvar 4) (.fvar 13))))
              (.box (c + d) (.pair (.fvar 4) (.fvar 6))) (.box (c + d) (.tensor A B)) := by
            have h0 := DefEq.beta_box (c + d) (c + d) 13 (HasType.var 6 B)
              ((hasType_box_pair (c + d) 4 13 (by decide) A B).perm (perm_swap2 _ _))
              (by simp [ctxValid_cons_iff])
            simpa using h0.perm (perm_swap2 _ _)
          exact (hb1.trans (hb2.trans hb3)).perm (perm_swap2 _ _)
        have hcong4 : DefEq chip [(5, c, .box d B), (4, c + d, A)]
            (Term.mkLetBox d 6 (.fvar 5)
              (Term.subst (syntaxActMuHomTerm chip (c + d)) 0
                (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6)))))
            (Term.mkLetBox d 6 (.fvar 5) (.box (c + d) (.pair (.fvar 4) (.fvar 6))))
            (.box (c + d) (.tensor A B)) := by
          have h0 := DefEq.mkLetBox_cong d (c + d) (DefEq.refl (HasType.var 5 (.box d B))) hred
            (by simp [ctxValid_cons_iff])
          simpa [add_sub_cancel_right] using h0
        have hcong3 : DefEq chip [(4, c + d, A), (2, 0, .box c (.box d B))]
            (Term.mkLetBox c 5 (.fvar 2)
              (Term.subst (syntaxActMuHomTerm chip (c + d)) 0
                (Term.mkLetBox d 6 (.fvar 5)
                  (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6))))))
            (Term.mkLetBox c 5 (.fvar 2)
              (Term.mkLetBox d 6 (.fvar 5) (.box (c + d) (.pair (.fvar 4) (.fvar 6)))))
            (.box (c + d) (.tensor A B)) :=
          (defEq_mkLetBox_same_cong c (DefEq.refl (HasType.var 2 _)) (hp4.trans hcong4)
            (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)
        have hcong2 : DefEq chip [(3, c, .box d A), (2, 0, .box c (.box d B))]
            (Term.mkLetBox d 4 (.fvar 3)
              (Term.subst (syntaxActMuHomTerm chip (c + d)) 0
                (Term.mkLetBox c 5 (.fvar 2)
                  (Term.mkLetBox d 6 (.fvar 5)
                    (.pair (.box (c + d) (.fvar 4)) (.box (c + d) (.fvar 6)))))))
            (Term.mkLetBox d 4 (.fvar 3)
              (Term.mkLetBox c 5 (.fvar 2)
                (Term.mkLetBox d 6 (.fvar 5) (.box (c + d) (.pair (.fvar 4) (.fvar 6))))))
            (.box (c + d) (.tensor A B)) := by
          have h0 := DefEq.mkLetBox_cong d (c + d) (DefEq.refl (HasType.var 3 (.box d A)))
            (hp3.trans hcong3) (by simp [ctxValid_cons_iff])
          simpa [add_sub_cancel_right] using h0
        exact hf.trans (hp1.trans (defEq_mkLetBox_same_cong c (DefEq.refl (HasType.var 1 _))
          (hp2.trans hcong2) (by simp [ctxValid_cons_iff])))
      exact h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _)) h2
        (by simp [ctxValid_cons_iff]))
    exact hLHS.trans hRHS.symm

end Papers.arxiv_2510_03130
