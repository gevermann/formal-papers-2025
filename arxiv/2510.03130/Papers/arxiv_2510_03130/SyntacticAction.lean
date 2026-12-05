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

public import Papers.arxiv_2510_03130.SyntacticMonoidal

/-!
# Graded Modality Functor `d ⊙ -` and Monoidal Structure Maps (`main.tex:512-529`)

This module constructs the endofunctor `syntaxAct chip d : Ty chip ⥤ Ty chip` implementing the
graded modality `d ⊙ A = ⊞ d A` on the syntactic category `Syntax` (`main.tex:512-514`), the
unit comparison isomorphism `I ≅ d ⊙ I` (`main.tex:515-518`, with the sharp well-typed repair for
`main.tex:516`), the tensor comparison isomorphism `d ⊙ A ⊗ d ⊙ B ≅ d ⊙ (A ⊗ B)`
(`main.tex:519-529`), braided compatibility (`syntaxActBraided_law`), and naturality of `μ`.

## Main definitions

- `syntaxAct`: the functor `d ⊙ - : Ty chip ⥤ Ty chip` (`main.tex:512-514`).
- `syntaxActEpsHom`, `syntaxActEpsInv`: unit comparison isomorphism `I ≅ d ⊙ I`
  (`main.tex:515-518`, with the sharp repair `let * = x in box d *` for `main.tex:516`).
- `syntaxActMuHom`, `syntaxActMuInv`: tensor comparison isomorphism
  `d ⊙ A ⊗ d ⊙ B ≅ d ⊙ (A ⊗ B)` (`main.tex:519-529`).

## Main results

- `syntaxActEps_hom_inv_id`, `syntaxActEps_inv_hom_id`: inverse laws for `εIso`.
- `syntaxActMu_hom_inv_id`, `syntaxActMu_inv_hom_id`: inverse laws for `μIso`.
- `syntaxActBraided_law`, `syntaxActMu_natural_left`, `syntaxActMu_natural_right`: braided and
  naturality axioms for `μIso`.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u

variable {chip : QuantumChip.{u}}

attribute [local instance] syntaxCat syntaxMon syntaxSym

/-! ### Helper wrappers for `box` and `let box` -/

lemma hasType_mkLetBox_same {Γ Δ : Ctx chip} {s t : Term chip} {A B : Ty chip} {x : Var} (d : ℤ)
    (hs : HasType chip Γ s (.box d A)) (ht : HasType chip ((x, d, A) :: Δ) t B)
    (hv : CtxValid (Γ ++ Δ)) :
    HasType chip (Γ ++ Δ) (Term.mkLetBox d x s t) B := by
  simpa [sub_self, shiftCtx_zero] using
    HasType.mkLetBox d d hs ht (by simpa [sub_self, shiftCtx_zero] using hv)

lemma defEq_mkLetBox_same_cong {Γ Δ : Ctx chip} {s₁ s₂ t₁ t₂ : Term chip} {A B : Ty chip}
    {x : Var} (d : ℤ)
    (hs : DefEq chip Γ s₁ s₂ (.box d A)) (ht : DefEq chip ((x, d, A) :: Δ) t₁ t₂ B)
    (hv : CtxValid (Γ ++ Δ)) :
    DefEq chip (Γ ++ Δ) (Term.mkLetBox d x s₁ t₁) (Term.mkLetBox d x s₂ t₂) B := by
  simpa [sub_self, shiftCtx_zero] using
    DefEq.mkLetBox_cong d d hs ht (by simpa [sub_self, shiftCtx_zero] using hv)

lemma DefEq.subst_letBox_same_single {Γ Δ : Ctx chip} {s t u : Term chip} {A B C : Ty chip}
    {x z : Var} (d : ℤ)
    (hs : HasType chip Γ s (.box d A)) (ht : HasType chip ((x, d, A) :: Δ) t B)
    (hu : HasType chip [(z, 0, B)] u C) (hv : CtxValid (Γ ++ Δ)) :
    DefEq chip (Γ ++ Δ)
      (Term.subst u z (Term.mkLetBox d x s t)) (Term.mkLetBox d x s (Term.subst u z t)) C := by
  have h0 := DefEq.subst_letBox d d 0 hs ht hu (by simp)
    (by simpa [sub_self, shiftCtx_zero] using hv)
  simpa [sub_self, shiftCtx_zero] using h0

lemma hasType_box_single (d : ℤ) {x : Var} {A B : Ty chip} {t : Term chip}
    (ht : HasType chip [(x, 0, A)] t B) :
    HasType chip [(x, d, A)] (.box d t) (.box d B) := by
  simpa using HasType.box d ht

lemma defEq_box_single (d : ℤ) {x : Var} {A B : Ty chip} {s t : Term chip}
    (h : DefEq chip [(x, 0, A)] s t B) :
    DefEq chip [(x, d, A)] (.box d s) (.box d t) (.box d B) := by
  simpa using DefEq.box_cong d h

lemma hasType_box_var (d : ℤ) (x : Var) (A : Ty chip) :
    HasType chip [(x, d, A)] (.box d (.fvar x)) (.box d A) :=
  hasType_box_single d (HasType.var x A)

lemma hasType_letUnit_d (d : ℤ) (x : Var) :
    HasType chip [(x, d, .unit)] (.letUnit (.fvar x) .unit) .unit := by
  have h0 := HasType.letUnit d (HasType.var (chip := chip) x .unit) HasType.unit
    (by simp [ctxValid_cons_iff])
  simpa using h0

lemma hasType_box_pair (d : ℤ) (x y : Var) (hxy : x ≠ y) (A B : Ty chip) :
    HasType chip [(x, d, A), (y, d, B)] (.box d (.pair (.fvar x) (.fvar y)))
      (.box d (.tensor A B)) := by
  have h0 := HasType.box d (HasType.pair (HasType.var x A) (HasType.var y B)
    (by simp [ctxValid_cons_iff, hxy]))
  simpa using h0

lemma hasType_box_pair_mkLetBox (d : ℤ) (x y a b : Var) (hxy : x ≠ y) (hya : y ≠ a)
    (hab : a ≠ b) (A B : Ty chip) :
    HasType chip [(x, 0, .box d A), (y, 0, .box d B)]
      (Term.mkLetBox d a (.fvar x)
        (Term.mkLetBox d b (.fvar y) (.box d (.pair (.fvar a) (.fvar b)))))
      (.box d (.tensor A B)) :=
  hasType_mkLetBox_same d (HasType.var x _)
    ((hasType_mkLetBox_same d (HasType.var y _)
      ((hasType_box_pair d a b hab A B).perm (perm_swap2 _ _))
      (by simp [ctxValid_cons_iff, hya])).perm (perm_swap2 _ _))
    (by simp [ctxValid_cons_iff, hxy])

lemma hasType_mkLetPair_box (d : ℤ) (x a b : Var) (hab : a ≠ b) (A B : Ty chip) :
    HasType chip [(x, d, .tensor A B)]
      (Term.mkLetPair a b (.fvar x) (.pair (.box d (.fvar a)) (.box d (.fvar b))))
      (.tensor (.box d A) (.box d B)) := by
  have h0 := HasType.mkLetPair d hab (HasType.var x (.tensor A B))
    (HasType.pair (hasType_box_var d a A) (hasType_box_var d b B)
      (by simp [ctxValid_cons_iff, hab]))
    (by simp [ctxValid_cons_iff])
  simpa using h0

lemma perm_move3_to1 (a b c : CtxEntry chip) :
    ([a, b, c] : Ctx chip).Perm [c, a, b] :=
  (perm_swap23 a b c).trans (perm_swap12_3 a c b)

/-! ### Action functor `syntaxAct chip d : Ty chip ⥤ Ty chip` (`main.tex:512-514`) -/

/-- Underlying term for `d ⊙ (x :^0 A ⊢ t : B)` (`main.tex:514`). -/
@[expose] def syntaxActMapTerm (d : ℤ) (t : Term chip) : Term chip :=
  Term.mkLetBox d 1 (.fvar 0) (.box d (Term.subst t 0 (.fvar 1)))

lemma syntaxActMapTerm_eq (d : ℤ) (t : Term chip) :
    syntaxActMapTerm d t = Term.mkLetBox d 1 (.fvar 0) (.box d (Term.subst t 0 (.fvar 1))) := rfl

lemma syntaxActMapTerm_alpha (d : ℤ) {A B : Ty chip} {t : Term chip}
    (ht : HasType chip [(0, 0, A)] t B) (a : Var) :
    syntaxActMapTerm d t = Term.mkLetBox d a (.fvar 0) (.box d (Term.subst t 0 (.fvar a))) := by
  by_cases ha : a = 1
  · subst ha; rfl
  · have ht1 := ht.rename_single (y := 1)
    have ha_fv : a ∉ Term.fvSet (.box d (Term.subst t 0 (.fvar 1))) := by
      simp [ht1.fvSet_eq_ctxVarSet, ha]
    have hα := Term.mkLetBox_alpha (d := d) (x := 1) (s := (.fvar 0 : Term chip)) ha_fv
    simp only [Term.subst_box] at hα
    rw [Term.subst_subst_fvar_fresh (by rw [ht.fvSet_eq_ctxVarSet]; simp)] at hα
    exact hα.symm

lemma hasType_syntaxActMapTerm (d : ℤ) {A B : Ty chip} {t : Term chip}
    (ht : HasType chip [(0, 0, A)] t B) :
    HasType chip [(0, 0, .box d A)] (syntaxActMapTerm d t) (.box d B) :=
  hasType_mkLetBox_same d (HasType.var 0 (.box d A)) (hasType_box_single d ht.rename_single)
    (by simp [ctxValid_cons_iff])

lemma defEq_syntaxActMapTerm (d : ℤ) {A B : Ty chip} {s t : Term chip}
    (h : DefEq chip [(0, 0, A)] s t B) :
    DefEq chip [(0, 0, .box d A)] (syntaxActMapTerm d s) (syntaxActMapTerm d t) (.box d B) :=
  defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 0 (.box d A)))
    (defEq_box_single d h.rename_single) (by simp [ctxValid_cons_iff])

/-- Action of `d ⊙ -` on syntactic morphisms (`main.tex:514`). -/
@[expose] def syntaxActMap (d : ℤ) {A B : Ty chip} (f : SyntaxHom chip A B) :
    SyntaxHom chip (.box d A) (.box d B) :=
  Quotient.liftOn f (fun a ↦ SyntaxHom.mk (syntaxActMapTerm d a.1)
      (hasType_syntaxActMapTerm d a.2)) fun _ _ h ↦
    SyntaxHom.sound (defEq_syntaxActMapTerm d h)

lemma syntaxActMap_id (d : ℤ) (A : Ty chip) :
    syntaxActMap d (SyntaxHom.id A) = SyntaxHom.id (.box d A) := by
  apply SyntaxHom.sound
  simpa [syntaxActMapTerm] using DefEq.eta_box_mk d 1 (HasType.var 0 (.box d A))

lemma syntaxActMap_comp (d : ℤ) {A B C : Ty chip}
    (f : SyntaxHom chip A B) (g : SyntaxHom chip B C) :
    syntaxActMap d (SyntaxHom.comp f g) =
      SyntaxHom.comp (syntaxActMap d f) (syntaxActMap d g) := by
  refine Quotient.inductionOn₂ f g fun ⟨s, hs⟩ ⟨t, ht⟩ ↦ ?_
  apply SyntaxHom.sound
  have hs1 := hs.rename_single (y := 1)
  have ht2 := ht.rename_single (y := 2)
  have h1 : DefEq chip [(0, 0, .box d A)]
      (Term.subst (syntaxActMapTerm d t) 0 (syntaxActMapTerm d s))
      (Term.mkLetBox d 1 (.fvar 0)
        (Term.subst (syntaxActMapTerm d t) 0 (.box d (Term.subst s 0 (.fvar 1))))) (.box d C) :=
    DefEq.subst_letBox_same_single d (HasType.var 0 _) (hasType_box_single d hs1)
      (hasType_syntaxActMapTerm d ht) (by simp [ctxValid_cons_iff])
  have h2 : DefEq chip [(1, d, A)]
      (Term.subst (syntaxActMapTerm d t) 0 (.box d (Term.subst s 0 (.fvar 1))))
      (.box d (Term.subst (Term.subst t 0 s) 0 (.fvar 1))) (.box d C) := by
    rw [syntaxActMapTerm_alpha d ht 2,
      Term.subst_mkLetBox (by decide)
        (by simp [hs1.fvSet_eq_ctxVarSet])]
    have hfix : Term.subst (.box d (Term.subst t 0 (.fvar 2))) 0
        (.box d (Term.subst s 0 (.fvar 1))) = .box d (Term.subst t 0 (.fvar 2)) :=
      Term.subst_eq_of_notMem (by simp [ht2.fvSet_eq_ctxVarSet])
    rw [hfix]
    simp only [Term.subst_fvar, ↓reduceIte]
    have hb : DefEq chip [(1, d, A)]
        (Term.mkLetBox d 2 (.box d (Term.subst s 0 (.fvar 1)))
          (.box d (Term.subst t 0 (.fvar 2))))
        (Term.subst (.box d (Term.subst t 0 (.fvar 2))) 2 (Term.subst s 0 (.fvar 1)))
        (.box d C) := by
      have h0 := DefEq.beta_box d d 2 hs1 (hasType_box_single d ht2) (by simp [ctxValid_cons_iff])
      simpa using h0
    have hsub : Term.subst (.box d (Term.subst t 0 (.fvar 2))) 2 (Term.subst s 0 (.fvar 1)) =
        .box d (Term.subst (Term.subst t 0 s) 0 (.fvar 1)) := by
      simp only [Term.subst_box]
      congr 1
      rw [Term.subst_subst_fvar_fresh (by rw [ht.fvSet_eq_ctxVarSet]; simp)]
      exact Term.subst_subst_self.symm
    rw [hsub] at hb
    exact hb
  exact (h1.trans (defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 0 _)) h2
    (by simp [ctxValid_cons_iff]))).symm

/-- The endofunctor `d ⊙ - : Ty chip ⥤ Ty chip` (`main.tex:512-514`). -/
@[expose] def syntaxAct (chip : QuantumChip.{u}) (d : ℤ) : Ty chip ⥤ Ty chip where
  obj := Ty.box d
  map := syntaxActMap d
  map_id := syntaxActMap_id d
  map_comp := syntaxActMap_comp d

/-! ### Unit comparison isomorphism `I ≅ d ⊙ I` (`main.tex:515-518`) -/

/-- Well-typed syntactic morphism `I ⟶ d ⊙ I` (sharp repair of `main.tex:516`). -/
@[expose] def syntaxActEpsHomTerm (chip : QuantumChip.{u}) (d : ℤ) : Term chip :=
  .letUnit (.fvar 0) (.box d .unit)

lemma syntaxActEpsHomTerm_eq (chip : QuantumChip.{u}) (d : ℤ) :
    syntaxActEpsHomTerm chip d = .letUnit (.fvar 0) (.box d .unit) := rfl

/-- Syntactic inverse morphism `d ⊙ I ⟶ I` (`main.tex:518`). -/
@[expose] def syntaxActEpsInvTerm (chip : QuantumChip.{u}) (d : ℤ) : Term chip :=
  Term.mkLetBox d 1 (.fvar 0) (.letUnit (.fvar 1) .unit)

lemma syntaxActEpsInvTerm_eq (chip : QuantumChip.{u}) (d : ℤ) :
    syntaxActEpsInvTerm chip d = Term.mkLetBox d 1 (.fvar 0) (.letUnit (.fvar 1) .unit) := rfl

lemma hasType_syntaxActEpsHomTerm (d : ℤ) :
    HasType chip [(0, 0, .unit)] (syntaxActEpsHomTerm chip d) (.box d .unit) :=
  hasType_unit_to_box_unit d 0

lemma hasType_syntaxActEpsInvTerm (d : ℤ) :
    HasType chip [(0, 0, .box d .unit)] (syntaxActEpsInvTerm chip d) .unit :=
  hasType_mkLetBox_same d (HasType.var 0 (.box d .unit)) (hasType_letUnit_d d 1)
    (by simp [ctxValid_cons_iff])

/-- Unit comparison morphism `I ⟶ d ⊙ I` in `Syntax`. -/
@[expose] def syntaxActEpsHom (chip : QuantumChip.{u}) (d : ℤ) :
    SyntaxHom chip .unit (.box d .unit) :=
  SyntaxHom.mk (syntaxActEpsHomTerm chip d) (hasType_syntaxActEpsHomTerm d)

/-- Unit comparison inverse `d ⊙ I ⟶ I` in `Syntax`. -/
@[expose] def syntaxActEpsInv (chip : QuantumChip.{u}) (d : ℤ) :
    SyntaxHom chip (.box d .unit) .unit :=
  SyntaxHom.mk (syntaxActEpsInvTerm chip d) (hasType_syntaxActEpsInvTerm d)

lemma syntaxActEps_hom_inv_id (d : ℤ) :
    SyntaxHom.comp (syntaxActEpsHom chip d) (syntaxActEpsInv chip d) = SyntaxHom.id .unit := by
  apply SyntaxHom.sound
  have h1 : DefEq chip [(0, 0, .unit)]
      (Term.subst (syntaxActEpsInvTerm chip d) 0 (syntaxActEpsHomTerm chip d))
      (.letUnit (.fvar 0) (Term.subst (syntaxActEpsInvTerm chip d) 0 (.box d .unit))) .unit :=
    DefEq.subst_letUnit_single 0 (HasType.var 0 .unit) (HasType.box d HasType.unit)
      (hasType_syntaxActEpsInvTerm d) (by simp [ctxValid_cons_iff])
  have h2 : DefEq chip []
      (Term.subst (syntaxActEpsInvTerm chip d) 0 (.box d .unit)) .unit .unit := by
    have hsub : Term.subst (syntaxActEpsInvTerm chip d) 0 (.box d .unit) =
        Term.mkLetBox d 1 (.box d .unit) (.letUnit (.fvar 1) .unit) := by
      simp [syntaxActEpsInvTerm, Term.mkLetBox_eq]
    rw [hsub]
    have hb : DefEq chip []
        (Term.mkLetBox d 1 (.box d .unit) (.letUnit (.fvar 1) .unit))
        (.letUnit .unit .unit) .unit := by
      have h0 := DefEq.beta_box (chip := chip) d d 1 HasType.unit (hasType_letUnit_d d 1)
        (by simp)
      simpa using h0
    exact hb.trans (DefEq.beta_unit HasType.unit)
  exact h1.trans
    ((DefEq.letUnit_cong 0 (DefEq.refl (HasType.var 0 .unit)) h2
      (by simp [ctxValid_cons_iff])).trans
      (DefEq.eta_unit (HasType.var 0 .unit)))

lemma syntaxActEps_inv_hom_id (d : ℤ) :
    SyntaxHom.comp (syntaxActEpsInv chip d) (syntaxActEpsHom chip d) =
      SyntaxHom.id (.box d .unit) := by
  apply SyntaxHom.sound
  have h1 : DefEq chip [(0, 0, .box d .unit)]
      (Term.subst (syntaxActEpsHomTerm chip d) 0 (syntaxActEpsInvTerm chip d))
      (Term.mkLetBox d 1 (.fvar 0)
        (Term.subst (syntaxActEpsHomTerm chip d) 0 (.letUnit (.fvar 1) .unit))) (.box d .unit) :=
    DefEq.subst_letBox_same_single d (HasType.var 0 _) (hasType_letUnit_d d 1)
      (hasType_syntaxActEpsHomTerm d) (by simp [ctxValid_cons_iff])
  have h2 : DefEq chip [(1, d, .unit)]
      (Term.subst (syntaxActEpsHomTerm chip d) 0 (.letUnit (.fvar 1) .unit))
      (.box d (.fvar 1)) (.box d .unit) := by
    have h2a : DefEq chip [(1, d, .unit)]
        (Term.subst (syntaxActEpsHomTerm chip d) 0 (.letUnit (.fvar 1) .unit))
        (.letUnit (.fvar 1) (.letUnit .unit (.box d .unit))) (.box d .unit) := by
      have h0 := DefEq.subst_letUnit_single d (HasType.var (chip := chip) 1 .unit) HasType.unit
        (hasType_syntaxActEpsHomTerm d) (by simp [ctxValid_cons_iff])
      simpa [syntaxActEpsHomTerm] using h0
    have h2b : DefEq chip [(1, d, .unit)]
        (.letUnit (.fvar 1) (.letUnit .unit (.box d .unit)))
        (.letUnit (.fvar 1) (.box d .unit)) (.box d .unit) := by
      have h0 := DefEq.letUnit_cong d (DefEq.refl (HasType.var (chip := chip) 1 .unit))
        (DefEq.beta_unit (HasType.box d HasType.unit)) (by simp [ctxValid_cons_iff])
      simpa using h0
    have h2c : DefEq chip [(1, d, .unit)]
        (.letUnit (.fvar 1) (.box d .unit))
        (.box d (.letUnit (.fvar 1) .unit)) (.box d .unit) := by
      have h0 := DefEq.comm_unit_box 0 d (HasType.var (chip := chip) 1 .unit) HasType.unit
        (by simp [ctxValid_cons_iff])
      simpa using h0
    have h2d : DefEq chip [(1, d, .unit)]
        (.box d (.letUnit (.fvar 1) .unit)) (.box d (.fvar 1)) (.box d .unit) :=
      defEq_box_single d (DefEq.eta_unit (HasType.var 1 .unit))
    exact h2a.trans (h2b.trans (h2c.trans h2d))
  exact h1.trans ((defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 0 _)) h2
    (by simp [ctxValid_cons_iff])).trans (DefEq.eta_box_mk d 1 (HasType.var 0 _)))

/-! ### Tensor comparison isomorphism `d ⊙ A ⊗ d ⊙ B ≅ d ⊙ (A ⊗ B)` (`main.tex:519-529`) -/

/-- Underlying term for `d ⊙ A ⊗ d ⊙ B ⟶ d ⊙ (A ⊗ B)` (`main.tex:520-524`). -/
@[expose] def syntaxActMuHomTerm (chip : QuantumChip.{u}) (d : ℤ) : Term chip :=
  Term.mkLetPair 1 2 (.fvar 0)
    (Term.mkLetBox d 3 (.fvar 1) (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 3) (.fvar 4)))))

lemma syntaxActMuHomTerm_eq (chip : QuantumChip.{u}) (d : ℤ) :
    syntaxActMuHomTerm chip d =
      Term.mkLetPair 1 2 (.fvar 0)
        (Term.mkLetBox d 3 (.fvar 1)
          (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 3) (.fvar 4))))) := rfl

/-- Underlying term for `d ⊙ (A ⊗ B) ⟶ d ⊙ A ⊗ d ⊙ B` (`main.tex:526-529`). -/
@[expose] def syntaxActMuInvTerm (chip : QuantumChip.{u}) (d : ℤ) : Term chip :=
  Term.mkLetBox d 1 (.fvar 0)
    (Term.mkLetPair 2 3 (.fvar 1) (.pair (.box d (.fvar 2)) (.box d (.fvar 3))))

lemma syntaxActMuHomTerm_alpha (d : ℤ) (a b c e : Var)
    (hab : a ≠ b) (hbc : b ≠ c) (hce : c ≠ e) :
    syntaxActMuHomTerm chip d =
      Term.mkLetPair a b (.fvar 0)
        (Term.mkLetBox d c (.fvar a)
          (Term.mkLetBox d e (.fvar b) (.box d (.pair (.fvar c) (.fvar e))))) := by
  simp [syntaxActMuHomTerm, Term.mkLetPair_eq, Term.mkLetBox_eq,
    hbc, hce, hab.symm]

lemma syntaxActMuInvTerm_alpha (d : ℤ) (a b c : Var) (hbc : b ≠ c) :
    syntaxActMuInvTerm chip d =
      Term.mkLetBox d a (.fvar 0)
        (Term.mkLetPair b c (.fvar a) (.pair (.box d (.fvar b)) (.box d (.fvar c)))) := by
  simp [syntaxActMuInvTerm, Term.mkLetPair_eq, Term.mkLetBox_eq, hbc.symm]

lemma hasType_syntaxActMuHomTerm (d : ℤ) (A B : Ty chip) :
    HasType chip [(0, 0, .tensor (.box d A) (.box d B))]
      (syntaxActMuHomTerm chip d) (.box d (.tensor A B)) :=
  hasType_mkLetPair0 (by decide) (HasType.var 0 _)
    (hasType_box_pair_mkLetBox d 1 2 3 4 (by decide) (by decide) (by decide) A B)
    (by simp [ctxValid_cons_iff])

lemma hasType_syntaxActMuInvTerm (d : ℤ) (A B : Ty chip) :
    HasType chip [(0, 0, .box d (.tensor A B))]
      (syntaxActMuInvTerm chip d) (.tensor (.box d A) (.box d B)) :=
  hasType_mkLetBox_same d (HasType.var 0 _) (hasType_mkLetPair_box d 1 2 3 (by decide) A B)
    (by simp [ctxValid_cons_iff])

/-- Tensor comparison morphism `d ⊙ A ⊗ d ⊙ B ⟶ d ⊙ (A ⊗ B)` (`main.tex:520-524`). -/
@[expose] def syntaxActMuHom (d : ℤ) (A B : Ty chip) :
    SyntaxHom chip (.tensor (.box d A) (.box d B)) (.box d (.tensor A B)) :=
  SyntaxHom.mk (syntaxActMuHomTerm chip d) (hasType_syntaxActMuHomTerm d A B)

/-- Tensor comparison inverse `d ⊙ (A ⊗ B) ⟶ d ⊙ A ⊗ d ⊙ B` (`main.tex:526-529`). -/
@[expose] def syntaxActMuInv (d : ℤ) (A B : Ty chip) :
    SyntaxHom chip (.box d (.tensor A B)) (.tensor (.box d A) (.box d B)) :=
  SyntaxHom.mk (syntaxActMuInvTerm chip d) (hasType_syntaxActMuInvTerm d A B)

lemma syntaxActMu_hom_inv_id (d : ℤ) (A B : Ty chip) :
    SyntaxHom.comp (syntaxActMuHom d A B) (syntaxActMuInv d A B) =
      SyntaxHom.id (.tensor (.box d A) (.box d B)) := by
  apply SyntaxHom.sound
  have h1 : DefEq chip [(0, 0, .tensor (.box d A) (.box d B))]
      (Term.subst (syntaxActMuInvTerm chip d) 0 (syntaxActMuHomTerm chip d))
      (Term.mkLetPair 1 2 (.fvar 0)
        (Term.subst (syntaxActMuInvTerm chip d) 0
          (Term.mkLetBox d 3 (.fvar 1)
            (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 3) (.fvar 4)))))))
      (.tensor (.box d A) (.box d B)) :=
    DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
      (hasType_box_pair_mkLetBox d 1 2 3 4 (by decide) (by decide) (by decide) A B)
      (hasType_syntaxActMuInvTerm d A B) (by simp [ctxValid_cons_iff])
  have h2 : DefEq chip [(1, 0, .box d A), (2, 0, .box d B)]
      (Term.subst (syntaxActMuInvTerm chip d) 0
        (Term.mkLetBox d 3 (.fvar 1)
          (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 3) (.fvar 4))))))
      (Term.mkLetBox d 3 (.fvar 1)
        (Term.subst (syntaxActMuInvTerm chip d) 0
          (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 3) (.fvar 4))))))
      (.tensor (.box d A) (.box d B)) :=
    DefEq.subst_letBox_same_single d (HasType.var 1 _)
      ((hasType_mkLetBox_same d (HasType.var 2 _)
        ((hasType_box_pair d 3 4 (by decide) A B).perm (perm_swap2 _ _))
        (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
      (hasType_syntaxActMuInvTerm d A B) (by simp [ctxValid_cons_iff])
  have h3 : DefEq chip [(3, d, A), (2, 0, .box d B)]
      (Term.subst (syntaxActMuInvTerm chip d) 0
        (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 3) (.fvar 4)))))
      (Term.mkLetBox d 4 (.fvar 2)
        (Term.subst (syntaxActMuInvTerm chip d) 0 (.box d (.pair (.fvar 3) (.fvar 4)))))
      (.tensor (.box d A) (.box d B)) :=
    (DefEq.subst_letBox_same_single d (HasType.var 2 _)
      ((hasType_box_pair d 3 4 (by decide) A B).perm (perm_swap2 _ _))
      (hasType_syntaxActMuInvTerm d A B) (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)
  have h4 : DefEq chip [(4, d, B), (3, d, A)]
      (Term.subst (syntaxActMuInvTerm chip d) 0 (.box d (.pair (.fvar 3) (.fvar 4))))
      (.pair (.box d (.fvar 3)) (.box d (.fvar 4))) (.tensor (.box d A) (.box d B)) := by
    rw [syntaxActMuInvTerm_alpha d 5 6 7 (by decide)]
    have hsub : Term.subst (chip := chip)
        (Term.mkLetBox d 5 (.fvar 0)
          (Term.mkLetPair 6 7 (.fvar 5) (.pair (.box d (.fvar 6)) (.box d (.fvar 7)))))
        0 (.box d (.pair (.fvar 3) (.fvar 4))) =
        Term.mkLetBox d 5 (.box d (.pair (.fvar 3) (.fvar 4)))
          (Term.mkLetPair 6 7 (.fvar 5) (.pair (.box d (.fvar 6)) (.box d (.fvar 7)))) := by
      simp [Term.mkLetBox_eq, Term.mkLetPair_eq]
    rw [hsub]
    have hb1 : DefEq chip [(3, d, A), (4, d, B)]
        (Term.mkLetBox d 5 (.box d (.pair (.fvar 3) (.fvar 4)))
          (Term.mkLetPair 6 7 (.fvar 5) (.pair (.box d (.fvar 6)) (.box d (.fvar 7)))))
        (Term.mkLetPair 6 7 (.pair (.fvar 3) (.fvar 4))
          (.pair (.box d (.fvar 6)) (.box d (.fvar 7)))) (.tensor (.box d A) (.box d B)) := by
      have h0 := DefEq.beta_box d d 5
        (HasType.pair (HasType.var 3 A) (HasType.var 4 B) (by simp [ctxValid_cons_iff]))
        (hasType_mkLetPair_box d 5 6 7 (by decide) A B) (by simp [ctxValid_cons_iff])
      simpa [Term.mkLetPair_eq] using h0
    have hb2 : DefEq chip [(3, d, A), (4, d, B)]
        (Term.mkLetPair 6 7 (.pair (.fvar 3) (.fvar 4))
          (.pair (.box d (.fvar 6)) (.box d (.fvar 7))))
        (.pair (.box d (.fvar 3)) (.box d (.fvar 4))) (.tensor (.box d A) (.box d B)) := by
      have h0 := DefEq.beta_pair d 6 7 (by decide) (by simp)
        (HasType.var 3 A) (HasType.var 4 B)
        (HasType.pair (hasType_box_var d 6 A) (hasType_box_var d 7 B) (by simp [ctxValid_cons_iff]))
        (by simp [ctxValid_cons_iff])
      simpa using h0
    exact (hb1.trans hb2).perm (perm_swap2 _ _)
  have h5 : DefEq chip [(1, 0, .box d A), (2, 0, .box d B)]
      (Term.mkLetBox d 3 (.fvar 1)
        (Term.mkLetBox d 4 (.fvar 2) (.pair (.box d (.fvar 3)) (.box d (.fvar 4)))))
      (.pair (.fvar 1) (.fvar 2)) (.tensor (.box d A) (.box d B)) := by
    have h5a : DefEq chip [(3, d, A), (2, 0, .box d B)]
        (Term.mkLetBox d 4 (.fvar 2) (.pair (.box d (.fvar 3)) (.box d (.fvar 4))))
        (.pair (.box d (.fvar 3)) (.fvar 2)) (.tensor (.box d A) (.box d B)) := by
      have hc : DefEq chip [(3, d, A), (2, 0, .box d B)]
          (Term.mkLetBox d 4 (.fvar 2) (.pair (.box d (.fvar 3)) (.box d (.fvar 4))))
          (.pair (.box d (.fvar 3)) (Term.mkLetBox d 4 (.fvar 2) (.box d (.fvar 4))))
          (.tensor (.box d A) (.box d B)) := by
        have h0 := DefEq.comm_box_pair_r d d 4 (HasType.var 2 _) (hasType_box_var d 3 A)
          (hasType_box_var d 4 B) (by simp) (by simp [ctxValid_cons_iff])
        simpa [sub_self, shiftCtx_zero] using h0.perm (perm_swap2 _ _)
      exact hc.trans (DefEq.pair_cong (DefEq.refl (hasType_box_var d 3 A))
        (DefEq.eta_box_mk d 4 (HasType.var 2 _)) (by simp [ctxValid_cons_iff]))
    have h5b : DefEq chip [(1, 0, .box d A), (2, 0, .box d B)]
        (Term.mkLetBox d 3 (.fvar 1) (.pair (.box d (.fvar 3)) (.fvar 2)))
        (.pair (.fvar 1) (.fvar 2)) (.tensor (.box d A) (.box d B)) := by
      have hc : DefEq chip [(1, 0, .box d A), (2, 0, .box d B)]
          (Term.mkLetBox d 3 (.fvar 1) (.pair (.box d (.fvar 3)) (.fvar 2)))
          (.pair (Term.mkLetBox d 3 (.fvar 1) (.box d (.fvar 3))) (.fvar 2))
          (.tensor (.box d A) (.box d B)) := by
        have h0 := DefEq.comm_box_pair_l d d 3 (HasType.var 1 (.box d A))
          (hasType_box_var d 3 A) (HasType.var 2 (.box d B))
          (by simp) (by simp [ctxValid_cons_iff])
        simpa [sub_self, shiftCtx_zero] using h0
      exact hc.trans (DefEq.pair_cong (DefEq.eta_box_mk d 3 (HasType.var 1 _))
        (DefEq.refl (HasType.var 2 _)) (by simp [ctxValid_cons_iff]))
    exact (defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 1 _)) h5a
      (by simp [ctxValid_cons_iff])).trans h5b
  have hbody : DefEq chip [(1, 0, .box d A), (2, 0, .box d B)]
      (Term.subst (syntaxActMuInvTerm chip d) 0
        (Term.mkLetBox d 3 (.fvar 1)
          (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 3) (.fvar 4))))))
      (.pair (.fvar 1) (.fvar 2)) (.tensor (.box d A) (.box d B)) :=
    h2.trans ((defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 1 _))
      (h3.trans ((defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 2 _)) h4
        (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)))
      (by simp [ctxValid_cons_iff])).trans h5)
  exact h1.trans ((defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _)) hbody
    (by simp [ctxValid_cons_iff])).trans (DefEq.eta_pair_mk (by decide) (HasType.var 0 _)))

lemma syntaxActMu_inv_hom_id (d : ℤ) (A B : Ty chip) :
    SyntaxHom.comp (syntaxActMuInv d A B) (syntaxActMuHom d A B) =
      SyntaxHom.id (.box d (.tensor A B)) := by
  apply SyntaxHom.sound
  have h1 : DefEq chip [(0, 0, .box d (.tensor A B))]
      (Term.subst (syntaxActMuHomTerm chip d) 0 (syntaxActMuInvTerm chip d))
      (Term.mkLetBox d 1 (.fvar 0)
        (Term.subst (syntaxActMuHomTerm chip d) 0
          (Term.mkLetPair 2 3 (.fvar 1) (.pair (.box d (.fvar 2)) (.box d (.fvar 3))))))
      (.box d (.tensor A B)) :=
    DefEq.subst_letBox_same_single d (HasType.var 0 _)
      (hasType_mkLetPair_box d 1 2 3 (by decide) A B)
      (hasType_syntaxActMuHomTerm d A B) (by simp [ctxValid_cons_iff])
  have h2 : DefEq chip [(1, d, .tensor A B)]
      (Term.subst (syntaxActMuHomTerm chip d) 0
        (Term.mkLetPair 2 3 (.fvar 1) (.pair (.box d (.fvar 2)) (.box d (.fvar 3)))))
      (Term.mkLetPair 2 3 (.fvar 1)
        (Term.subst (syntaxActMuHomTerm chip d) 0 (.pair (.box d (.fvar 2)) (.box d (.fvar 3)))))
      (.box d (.tensor A B)) := by
    have h0 := DefEq.subst_letPair_single d (by decide) (HasType.var 1 (.tensor A B))
      (HasType.pair (hasType_box_var d 2 A) (hasType_box_var d 3 B) (by simp [ctxValid_cons_iff]))
      (hasType_syntaxActMuHomTerm d A B) (by simp [ctxValid_cons_iff])
    simpa using h0
  have h3 : DefEq chip [(2, d, A), (3, d, B)]
      (Term.subst (syntaxActMuHomTerm chip d) 0 (.pair (.box d (.fvar 2)) (.box d (.fvar 3))))
      (.box d (.pair (.fvar 2) (.fvar 3))) (.box d (.tensor A B)) := by
    rw [syntaxActMuHomTerm_alpha d 4 5 6 7 (by decide) (by decide) (by decide)]
    have hsub : Term.subst (chip := chip)
        (Term.mkLetPair 4 5 (.fvar 0)
          (Term.mkLetBox d 6 (.fvar 4)
            (Term.mkLetBox d 7 (.fvar 5) (.box d (.pair (.fvar 6) (.fvar 7))))))
        0 (.pair (.box d (.fvar 2)) (.box d (.fvar 3))) =
        Term.mkLetPair 4 5 (.pair (.box d (.fvar 2)) (.box d (.fvar 3)))
          (Term.mkLetBox d 6 (.fvar 4)
            (Term.mkLetBox d 7 (.fvar 5) (.box d (.pair (.fvar 6) (.fvar 7))))) := by
      simp [Term.mkLetPair_eq, Term.mkLetBox_eq]
    rw [hsub]
    have hb1 := defEq_beta_pair0 (Θ := []) 4 5 (by decide) (by simp)
      (hasType_box_var d 2 A) (hasType_box_var d 3 B)
      (hasType_box_pair_mkLetBox d 4 5 6 7 (by decide) (by decide) (by decide) A B)
      (by simp [ctxValid_cons_iff])
    have hsub1 : Term.subst (chip := chip)
        (Term.subst (Term.mkLetBox d 6 (.fvar 4)
          (Term.mkLetBox d 7 (.fvar 5) (.box d (.pair (.fvar 6) (.fvar 7)))))
          4 (.box d (.fvar 2))) 5 (.box d (.fvar 3)) =
        Term.mkLetBox d 6 (.box d (.fvar 2))
          (Term.mkLetBox d 7 (.box d (.fvar 3)) (.box d (.pair (.fvar 6) (.fvar 7)))) := by
      simp [Term.mkLetBox_eq]
    rw [hsub1] at hb1
    have hb2 : DefEq chip [(2, d, A), (3, d, B)]
        (Term.mkLetBox d 6 (.box d (.fvar 2))
          (Term.mkLetBox d 7 (.box d (.fvar 3)) (.box d (.pair (.fvar 6) (.fvar 7)))))
        (Term.mkLetBox d 7 (.box d (.fvar 3)) (.box d (.pair (.fvar 2) (.fvar 7))))
        (.box d (.tensor A B)) := by
      have h0 := DefEq.beta_box d d 6 (HasType.var 2 A)
        ((hasType_mkLetBox_same d (hasType_box_var d 3 B)
          ((hasType_box_pair d 6 7 (by decide) A B).perm (perm_swap2 _ _))
          (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
        (by simp [ctxValid_cons_iff])
      simpa [Term.mkLetBox_eq] using h0
    have hb3 : DefEq chip [(2, d, A), (3, d, B)]
        (Term.mkLetBox d 7 (.box d (.fvar 3)) (.box d (.pair (.fvar 2) (.fvar 7))))
        (.box d (.pair (.fvar 2) (.fvar 3))) (.box d (.tensor A B)) := by
      have h0 := DefEq.beta_box d d 7 (HasType.var 3 B)
        ((hasType_box_pair d 2 7 (by decide) A B).perm (perm_swap2 _ _))
        (by simp [ctxValid_cons_iff])
      simpa using h0.perm (perm_swap2 _ _)
    exact hb1.trans (hb2.trans hb3)
  have h4 : DefEq chip [(1, d, .tensor A B)]
      (Term.mkLetPair 2 3 (.fvar 1) (.box d (.pair (.fvar 2) (.fvar 3))))
      (.box d (.fvar 1)) (.box d (.tensor A B)) := by
    have hc : DefEq chip [(1, d, .tensor A B)]
        (Term.mkLetPair 2 3 (.fvar 1) (.box d (.pair (.fvar 2) (.fvar 3))))
        (.box d (Term.mkLetPair 2 3 (.fvar 1) (.pair (.fvar 2) (.fvar 3))))
        (.box d (.tensor A B)) := by
      have h0 := DefEq.comm_pair_box 0 d 2 3 (by decide) (HasType.var 1 (.tensor A B))
        (HasType.pair (HasType.var 2 A) (HasType.var 3 B)
          (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff])
      simpa using h0
    exact hc.trans (defEq_box_single d (DefEq.eta_pair_mk (by decide) (HasType.var 1 _)))
  have h23 : DefEq chip [(1, d, .tensor A B)]
      (Term.subst (syntaxActMuHomTerm chip d) 0
        (Term.mkLetPair 2 3 (.fvar 1) (.pair (.box d (.fvar 2)) (.box d (.fvar 3)))))
      (.box d (.fvar 1)) (.box d (.tensor A B)) := by
    have hcong : DefEq chip [(1, d, .tensor A B)]
        (Term.mkLetPair 2 3 (.fvar 1)
          (Term.subst (syntaxActMuHomTerm chip d) 0 (.pair (.box d (.fvar 2)) (.box d (.fvar 3)))))
        (Term.mkLetPair 2 3 (.fvar 1) (.box d (.pair (.fvar 2) (.fvar 3))))
        (.box d (.tensor A B)) := by
      have h0 := DefEq.mkLetPair_cong d (by decide) (DefEq.refl (HasType.var 1 _)) h3
        (by simp [ctxValid_cons_iff])
      simpa using h0
    exact h2.trans (hcong.trans h4)
  exact h1.trans ((defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 0 _)) h23
    (by simp [ctxValid_cons_iff])).trans (DefEq.eta_box_mk d 1 (HasType.var 0 _)))

/-! ### Braided compatibility and naturality of `μ` -/

lemma syntaxActBraided_law (d : ℤ) (A B : Ty chip) :
    SyntaxHom.comp (syntaxActMuHom d A B) (syntaxActMap d (syntaxBraidingHom A B)) =
      SyntaxHom.comp (syntaxBraidingHom (.box d A) (.box d B)) (syntaxActMuHom d B A) := by
  apply SyntaxHom.sound
  let canon : Term chip :=
    Term.mkLetPair 1 2 (.fvar 0)
      (Term.mkLetBox d 3 (.fvar 1)
        (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 4) (.fvar 3)))))
  have hLHS : DefEq chip [(0, 0, .tensor (.box d A) (.box d B))]
      (Term.subst (syntaxActMapTerm d (syntaxBraidingTerm chip)) 0 (syntaxActMuHomTerm chip d))
      canon (.box d (.tensor B A)) := by
    have h1 : DefEq chip [(0, 0, .tensor (.box d A) (.box d B))]
        (Term.subst (syntaxActMapTerm d (syntaxBraidingTerm chip)) 0 (syntaxActMuHomTerm chip d))
        (Term.mkLetPair 1 2 (.fvar 0)
          (Term.subst (syntaxActMapTerm d (syntaxBraidingTerm chip)) 0
            (Term.mkLetBox d 3 (.fvar 1)
              (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 3) (.fvar 4)))))))
        (.box d (.tensor B A)) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        (hasType_box_pair_mkLetBox d 1 2 3 4 (by decide) (by decide) (by decide) A B)
        (hasType_syntaxActMapTerm d (hasType_syntaxBraidingTerm A B)) (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(1, 0, .box d A), (2, 0, .box d B)]
        (Term.subst (syntaxActMapTerm d (syntaxBraidingTerm chip)) 0
          (Term.mkLetBox d 3 (.fvar 1)
            (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 3) (.fvar 4))))))
        (Term.mkLetBox d 3 (.fvar 1)
          (Term.subst (syntaxActMapTerm d (syntaxBraidingTerm chip)) 0
            (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 3) (.fvar 4))))))
        (.box d (.tensor B A)) :=
      DefEq.subst_letBox_same_single d (HasType.var 1 _)
        ((hasType_mkLetBox_same d (HasType.var 2 _)
          ((hasType_box_pair d 3 4 (by decide) A B).perm (perm_swap2 _ _))
          (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
        (hasType_syntaxActMapTerm d (hasType_syntaxBraidingTerm A B)) (by simp [ctxValid_cons_iff])
    have h3 : DefEq chip [(3, d, A), (2, 0, .box d B)]
        (Term.subst (syntaxActMapTerm d (syntaxBraidingTerm chip)) 0
          (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 3) (.fvar 4)))))
        (Term.mkLetBox d 4 (.fvar 2)
          (Term.subst (syntaxActMapTerm d (syntaxBraidingTerm chip)) 0
            (.box d (.pair (.fvar 3) (.fvar 4)))))
        (.box d (.tensor B A)) :=
      (DefEq.subst_letBox_same_single d (HasType.var 2 _)
        ((hasType_box_pair d 3 4 (by decide) A B).perm (perm_swap2 _ _))
        (hasType_syntaxActMapTerm d (hasType_syntaxBraidingTerm A B))
        (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)
    have h4 : DefEq chip [(4, d, B), (3, d, A)]
        (Term.subst (syntaxActMapTerm d (syntaxBraidingTerm chip)) 0
          (.box d (.pair (.fvar 3) (.fvar 4))))
        (.box d (.pair (.fvar 4) (.fvar 3))) (.box d (.tensor B A)) := by
      have ha : syntaxActMapTerm d (syntaxBraidingTerm chip) =
          Term.mkLetBox d 5 (.fvar 0)
            (.box d (Term.mkLetPair 6 7 (.fvar 5) (.pair (.fvar 7) (.fvar 6)))) := by
        simp [syntaxActMapTerm, syntaxBraidingTerm_eq, Term.mkLetBox_eq, Term.mkLetPair_eq]
      rw [ha]
      have hsub : Term.subst (chip := chip)
          (Term.mkLetBox d 5 (.fvar 0)
            (.box d (Term.mkLetPair 6 7 (.fvar 5) (.pair (.fvar 7) (.fvar 6)))))
          0 (.box d (.pair (.fvar 3) (.fvar 4))) =
          Term.mkLetBox d 5 (.box d (.pair (.fvar 3) (.fvar 4)))
            (.box d (Term.mkLetPair 6 7 (.fvar 5) (.pair (.fvar 7) (.fvar 6)))) := by
        simp [Term.mkLetBox_eq, Term.mkLetPair_eq]
      rw [hsub]
      have hb1 : DefEq chip [(3, d, A), (4, d, B)]
          (Term.mkLetBox d 5 (.box d (.pair (.fvar 3) (.fvar 4)))
            (.box d (Term.mkLetPair 6 7 (.fvar 5) (.pair (.fvar 7) (.fvar 6)))))
          (.box d (Term.mkLetPair 6 7 (.pair (.fvar 3) (.fvar 4)) (.pair (.fvar 7) (.fvar 6))))
          (.box d (.tensor B A)) := by
        have h0 := DefEq.beta_box d d 5
          (HasType.pair (HasType.var 3 A) (HasType.var 4 B) (by simp [ctxValid_cons_iff]))
          (hasType_box_single d (hasType_mkLetPair0 (by decide) (HasType.var 5 _)
            ((HasType.pair (HasType.var 7 B) (HasType.var 6 A) (by simp [ctxValid_cons_iff])).perm
              (perm_swap2 _ _)) (by simp [ctxValid_cons_iff])))
          (by simp [ctxValid_cons_iff])
        simpa [Term.mkLetPair_eq] using h0
      have hb2 : DefEq chip [(3, d, A), (4, d, B)]
          (.box d (Term.mkLetPair 6 7 (.pair (.fvar 3) (.fvar 4)) (.pair (.fvar 7) (.fvar 6))))
          (.box d (.pair (.fvar 4) (.fvar 3))) (.box d (.tensor B A)) := by
        have h0 := DefEq.box_cong d (defEq_beta_pair0 (Θ := []) 6 7 (by decide) (by simp)
          (HasType.var 3 A) (HasType.var 4 B)
          ((HasType.pair (HasType.var 7 B) (HasType.var 6 A) (by simp [ctxValid_cons_iff])).perm
            (perm_swap2 _ _)) (by simp [ctxValid_cons_iff]))
        simpa using h0
      exact (hb1.trans hb2).perm (perm_swap2 _ _)
    exact h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
      (h2.trans (defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 1 _))
        (h3.trans ((defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 2 _)) h4
          (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)))
        (by simp [ctxValid_cons_iff])))
      (by simp [ctxValid_cons_iff]))
  have hRHS : DefEq chip [(0, 0, .tensor (.box d A) (.box d B))]
      (Term.subst (syntaxActMuHomTerm chip d) 0 (syntaxBraidingTerm chip))
      canon (.box d (.tensor B A)) := by
    have h1 : DefEq chip [(0, 0, .tensor (.box d A) (.box d B))]
        (Term.subst (syntaxActMuHomTerm chip d) 0 (syntaxBraidingTerm chip))
        (Term.mkLetPair 1 2 (.fvar 0)
          (Term.subst (syntaxActMuHomTerm chip d) 0 (.pair (.fvar 2) (.fvar 1))))
        (.box d (.tensor B A)) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        ((HasType.pair (HasType.var 2 _) (HasType.var 1 _) (by simp [ctxValid_cons_iff])).perm
          (perm_swap2 _ _))
        (hasType_syntaxActMuHomTerm d B A) (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(1, 0, .box d A), (2, 0, .box d B)]
        (Term.subst (syntaxActMuHomTerm chip d) 0 (.pair (.fvar 2) (.fvar 1)))
        (Term.mkLetBox d 3 (.fvar 1)
          (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 4) (.fvar 3)))))
        (.box d (.tensor B A)) := by
      rw [syntaxActMuHomTerm_alpha d 5 6 4 3 (by decide) (by decide) (by decide)]
      have hsub : Term.subst (chip := chip)
          (Term.mkLetPair 5 6 (.fvar 0)
            (Term.mkLetBox d 4 (.fvar 5)
              (Term.mkLetBox d 3 (.fvar 6) (.box d (.pair (.fvar 4) (.fvar 3))))))
          0 (.pair (.fvar 2) (.fvar 1)) =
          Term.mkLetPair 5 6 (.pair (.fvar 2) (.fvar 1))
            (Term.mkLetBox d 4 (.fvar 5)
              (Term.mkLetBox d 3 (.fvar 6) (.box d (.pair (.fvar 4) (.fvar 3))))) := by
        simp [Term.mkLetPair_eq, Term.mkLetBox_eq]
      rw [hsub]
      have hb : DefEq chip [(1, 0, .box d A), (2, 0, .box d B)]
          (Term.mkLetPair 5 6 (.pair (.fvar 2) (.fvar 1))
            (Term.mkLetBox d 4 (.fvar 5)
              (Term.mkLetBox d 3 (.fvar 6) (.box d (.pair (.fvar 4) (.fvar 3))))))
          (Term.mkLetBox d 4 (.fvar 2)
            (Term.mkLetBox d 3 (.fvar 1) (.box d (.pair (.fvar 4) (.fvar 3)))))
          (.box d (.tensor B A)) := by
        have h0 := defEq_beta_pair0 (Θ := []) 5 6 (by decide) (by simp)
          (HasType.var 2 (.box d B)) (HasType.var 1 (.box d A))
          (hasType_box_pair_mkLetBox d 5 6 4 3 (by decide) (by decide) (by decide) B A)
          (by simp [ctxValid_cons_iff])
        simpa [Term.mkLetBox_eq] using h0.perm (perm_swap2 _ _)
      have hswap : DefEq chip [(1, 0, .box d A), (2, 0, .box d B)]
          (Term.mkLetBox d 4 (.fvar 2)
            (Term.mkLetBox d 3 (.fvar 1) (.box d (.pair (.fvar 4) (.fvar 3)))))
          (Term.mkLetBox d 3 (.fvar 1)
            (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 4) (.fvar 3)))))
          (.box d (.tensor B A)) := by
        have h0 := DefEq.comm_box_letBox_r d d d d 3 4
          (HasType.var 1 (.box d A)) (HasType.var 2 (.box d B))
          ((hasType_box_pair d 4 3 (by decide) B A).perm (perm_swap2 _ _))
          (by simp) (by simp) (by simp [ctxValid_cons_iff])
        simpa [sub_self, shiftCtx_zero] using h0.symm
      exact hb.trans hswap
    exact h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _)) h2
      (by simp [ctxValid_cons_iff]))
  exact hLHS.trans hRHS.symm

lemma syntaxActMu_natural_left (d : ℤ) {A₁ B₁ : Ty chip} (f : SyntaxHom chip A₁ B₁)
    (A₂ : Ty chip) :
    SyntaxHom.comp (syntaxTensorHom (syntaxActMap d f) (SyntaxHom.id (.box d A₂)))
        (syntaxActMuHom d B₁ A₂) =
      SyntaxHom.comp (syntaxActMuHom d A₁ A₂)
        (syntaxActMap d (syntaxTensorHom f (SyntaxHom.id A₂))) := by
  refine Quotient.inductionOn f fun ⟨t, ht⟩ ↦ ?_
  apply SyntaxHom.sound
  have ht3 := ht.rename_single (y := 3)
  let canon : Term chip :=
    Term.mkLetPair 1 2 (.fvar 0)
      (Term.mkLetBox d 3 (.fvar 1)
        (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (Term.subst t 0 (.fvar 3)) (.fvar 4)))))
  have hLHS : DefEq chip [(0, 0, .tensor (.box d A₁) (.box d A₂))]
      (Term.subst (syntaxActMuHomTerm chip d) 0
        (syntaxTensorTerm (syntaxActMapTerm d t) (.fvar 0)))
      canon (.box d (.tensor B₁ A₂)) := by
    have h1 : DefEq chip [(0, 0, .tensor (.box d A₁) (.box d A₂))]
        (Term.subst (syntaxActMuHomTerm chip d) 0
          (syntaxTensorTerm (syntaxActMapTerm d t) (.fvar 0)))
        (Term.mkLetPair 1 2 (.fvar 0)
          (Term.subst (syntaxActMuHomTerm chip d) 0
            (.pair (Term.subst (syntaxActMapTerm d t) 0 (.fvar 1)) (.fvar 2))))
        (.box d (.tensor B₁ A₂)) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        (HasType.pair (hasType_syntaxActMapTerm d ht).rename_single (HasType.var 2 _)
          (by simp [ctxValid_cons_iff]))
        (hasType_syntaxActMuHomTerm d B₁ A₂) (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(1, 0, .box d A₁), (2, 0, .box d A₂)]
        (Term.subst (syntaxActMuHomTerm chip d) 0
          (.pair (Term.subst (syntaxActMapTerm d t) 0 (.fvar 1)) (.fvar 2)))
        (Term.mkLetBox d 3 (.fvar 1)
          (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (Term.subst t 0 (.fvar 3)) (.fvar 4)))))
        (.box d (.tensor B₁ A₂)) := by
      have hsm : Term.subst (syntaxActMapTerm d t) 0 (.fvar 1) =
          Term.mkLetBox d 3 (.fvar 1) (.box d (Term.subst t 0 (.fvar 3))) := by
        rw [syntaxActMapTerm_alpha d ht 3,
          Term.subst_mkLetBox (by decide) (by simp)]
        have hfix : Term.subst (.box d (Term.subst t 0 (.fvar 3))) 0 (.fvar 1) =
            .box d (Term.subst t 0 (.fvar 3)) :=
          Term.subst_eq_of_notMem (by simp [ht3.fvSet_eq_ctxVarSet])
        rw [hfix]
        simp
      rw [hsm]
      have hcp : DefEq chip [(1, 0, .box d A₁), (2, 0, .box d A₂)]
          (.pair (Term.mkLetBox d 3 (.fvar 1) (.box d (Term.subst t 0 (.fvar 3)))) (.fvar 2))
          (Term.mkLetBox d 3 (.fvar 1) (.pair (.box d (Term.subst t 0 (.fvar 3))) (.fvar 2)))
          (.tensor (.box d B₁) (.box d A₂)) := by
        have h0 := DefEq.comm_box_pair_l d d 3 (HasType.var 1 (.box d A₁))
          (hasType_box_single d ht3) (HasType.var 2 (.box d A₂))
          (by simp) (by simp [ctxValid_cons_iff])
        simpa [sub_self, shiftCtx_zero] using h0.symm
      have hf : DefEq chip [(1, 0, .box d A₁), (2, 0, .box d A₂)]
          (Term.subst (syntaxActMuHomTerm chip d) 0
            (.pair (Term.mkLetBox d 3 (.fvar 1) (.box d (Term.subst t 0 (.fvar 3)))) (.fvar 2)))
          (Term.subst (syntaxActMuHomTerm chip d) 0
            (Term.mkLetBox d 3 (.fvar 1) (.pair (.box d (Term.subst t 0 (.fvar 3))) (.fvar 2))))
          (.box d (.tensor B₁ A₂)) := by
        simpa [shiftCtx_zero] using
          DefEq.functionality hcp (hasType_syntaxActMuHomTerm d B₁ A₂) (by simp [ctxValid_cons_iff])
      have hp : DefEq chip [(1, 0, .box d A₁), (2, 0, .box d A₂)]
          (Term.subst (syntaxActMuHomTerm chip d) 0
            (Term.mkLetBox d 3 (.fvar 1) (.pair (.box d (Term.subst t 0 (.fvar 3))) (.fvar 2))))
          (Term.mkLetBox d 3 (.fvar 1)
            (Term.subst (syntaxActMuHomTerm chip d) 0
              (.pair (.box d (Term.subst t 0 (.fvar 3))) (.fvar 2))))
          (.box d (.tensor B₁ A₂)) :=
        DefEq.subst_letBox_same_single d (HasType.var 1 _)
          (HasType.pair (hasType_box_single d ht3) (HasType.var 2 _) (by simp [ctxValid_cons_iff]))
          (hasType_syntaxActMuHomTerm d B₁ A₂) (by simp [ctxValid_cons_iff])
      have hred : DefEq chip [(3, d, A₁), (2, 0, .box d A₂)]
          (Term.subst (syntaxActMuHomTerm chip d) 0
            (.pair (.box d (Term.subst t 0 (.fvar 3))) (.fvar 2)))
          (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (Term.subst t 0 (.fvar 3)) (.fvar 4))))
          (.box d (.tensor B₁ A₂)) := by
        rw [syntaxActMuHomTerm_alpha d 5 6 7 4 (by decide) (by decide) (by decide)]
        rw [Term.subst_mkLetPair (by decide) (by decide)
          (by simp [ht3.fvSet_eq_ctxVarSet])
          (by simp [ht3.fvSet_eq_ctxVarSet])]
        have hfix : Term.subst (chip := chip)
            (Term.mkLetBox d 7 (.fvar 5)
              (Term.mkLetBox d 4 (.fvar 6) (.box d (.pair (.fvar 7) (.fvar 4)))))
            0 (.pair (.box d (Term.subst t 0 (.fvar 3))) (.fvar 2)) =
            Term.mkLetBox d 7 (.fvar 5)
              (Term.mkLetBox d 4 (.fvar 6) (.box d (.pair (.fvar 7) (.fvar 4)))) := by
          simp [Term.mkLetBox_eq]
        rw [hfix]
        simp only [Term.subst_fvar, ↓reduceIte]
        have hb1 := defEq_beta_pair0 (Θ := []) 5 6 (by decide) (by simp)
          (hasType_box_single d ht3) (HasType.var 2 _)
          (hasType_box_pair_mkLetBox d 5 6 7 4 (by decide) (by decide) (by decide) B₁ A₂)
          (by simp [ctxValid_cons_iff])
        have hsub1 : Term.subst (chip := chip)
            (Term.subst (Term.mkLetBox d 7 (.fvar 5)
              (Term.mkLetBox d 4 (.fvar 6) (.box d (.pair (.fvar 7) (.fvar 4)))))
              5 (.box d (Term.subst t 0 (.fvar 3)))) 6 (.fvar 2) =
            Term.mkLetBox d 7 (.box d (Term.subst t 0 (.fvar 3)))
              (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 7) (.fvar 4)))) := by
          rw [Term.subst_mkLetBox (by decide)
            (by simp [ht3.fvSet_eq_ctxVarSet])]
          rw [Term.subst_mkLetBox (by decide) (by simp)]
          simp only [Term.subst_fvar, ↓reduceIte]
          refine congrArg₂ (Term.mkLetBox d 7) ?_ ?_
          · exact Term.subst_eq_of_notMem (by simp [ht3.fvSet_eq_ctxVarSet])
          · rw [Term.subst_mkLetBox (by decide) (by simp [ht3.fvSet_eq_ctxVarSet]),
              Term.subst_mkLetBox (by decide) (by simp)]
            simp [show (6 : Var) ≠ 5 by decide, show (7 : Var) ≠ 5 by decide,
              show (7 : Var) ≠ 6 by decide]
        rw [hsub1] at hb1
        have hb2 : DefEq chip [(3, d, A₁), (2, 0, .box d A₂)]
            (Term.mkLetBox d 7 (.box d (Term.subst t 0 (.fvar 3)))
              (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 7) (.fvar 4)))))
            (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (Term.subst t 0 (.fvar 3)) (.fvar 4))))
            (.box d (.tensor B₁ A₂)) := by
          have h0 := DefEq.beta_box d d 7 ht3
            ((hasType_mkLetBox_same d (HasType.var 2 _)
              ((hasType_box_pair d 7 4 (by decide) B₁ A₂).perm (perm_swap2 _ _))
              (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
            (by simp [ctxValid_cons_iff])
          have hs : Term.subst
              (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 7) (.fvar 4))))
              7 (Term.subst t 0 (.fvar 3)) =
              Term.mkLetBox d 4 (.fvar 2)
                (.box d (.pair (Term.subst t 0 (.fvar 3)) (.fvar 4))) := by
            rw [Term.subst_mkLetBox (by decide) (by rw [ht3.fvSet_eq_ctxVarSet]; simp)]
            simp
          simpa [hs] using h0
        exact hb1.trans hb2
      exact hf.trans
        (hp.trans (defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 1 _)) hred
          (by simp [ctxValid_cons_iff])))
    exact h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _)) h2
      (by simp [ctxValid_cons_iff]))
  have hRHS : DefEq chip [(0, 0, .tensor (.box d A₁) (.box d A₂))]
      (Term.subst (syntaxActMapTerm d (syntaxTensorTerm t (.fvar 0))) 0 (syntaxActMuHomTerm chip d))
      canon (.box d (.tensor B₁ A₂)) := by
    have hst := hasType_syntaxTensorTerm ht (HasType.var 0 A₂)
    have h1 : DefEq chip [(0, 0, .tensor (.box d A₁) (.box d A₂))]
        (Term.subst (syntaxActMapTerm d (syntaxTensorTerm t (.fvar 0))) 0
          (syntaxActMuHomTerm chip d))
        (Term.mkLetPair 1 2 (.fvar 0)
          (Term.subst (syntaxActMapTerm d (syntaxTensorTerm t (.fvar 0))) 0
            (Term.mkLetBox d 3 (.fvar 1)
              (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 3) (.fvar 4)))))))
        (.box d (.tensor B₁ A₂)) :=
      DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
        (hasType_box_pair_mkLetBox d 1 2 3 4 (by decide) (by decide) (by decide) A₁ A₂)
        (hasType_syntaxActMapTerm d hst) (by simp [ctxValid_cons_iff])
    have h2 : DefEq chip [(1, 0, .box d A₁), (2, 0, .box d A₂)]
        (Term.subst (syntaxActMapTerm d (syntaxTensorTerm t (.fvar 0))) 0
          (Term.mkLetBox d 3 (.fvar 1)
            (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 3) (.fvar 4))))))
        (Term.mkLetBox d 3 (.fvar 1)
          (Term.subst (syntaxActMapTerm d (syntaxTensorTerm t (.fvar 0))) 0
            (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 3) (.fvar 4))))))
        (.box d (.tensor B₁ A₂)) :=
      DefEq.subst_letBox_same_single d (HasType.var 1 _)
        ((hasType_mkLetBox_same d (HasType.var 2 _)
          ((hasType_box_pair d 3 4 (by decide) A₁ A₂).perm (perm_swap2 _ _))
          (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
        (hasType_syntaxActMapTerm d hst) (by simp [ctxValid_cons_iff])
    have h3 : DefEq chip [(3, d, A₁), (2, 0, .box d A₂)]
        (Term.subst (syntaxActMapTerm d (syntaxTensorTerm t (.fvar 0))) 0
          (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 3) (.fvar 4)))))
        (Term.mkLetBox d 4 (.fvar 2)
          (Term.subst (syntaxActMapTerm d (syntaxTensorTerm t (.fvar 0))) 0
            (.box d (.pair (.fvar 3) (.fvar 4)))))
        (.box d (.tensor B₁ A₂)) :=
      (DefEq.subst_letBox_same_single d (HasType.var 2 _)
        ((hasType_box_pair d 3 4 (by decide) A₁ A₂).perm (perm_swap2 _ _))
        (hasType_syntaxActMapTerm d hst) (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)
    have h4 : DefEq chip [(4, d, A₂), (3, d, A₁)]
        (Term.subst (syntaxActMapTerm d (syntaxTensorTerm t (.fvar 0))) 0
          (.box d (.pair (.fvar 3) (.fvar 4))))
        (.box d (.pair (Term.subst t 0 (.fvar 3)) (.fvar 4))) (.box d (.tensor B₁ A₂)) := by
      have hst5 := hst.rename_single (y := 5)
      rw [syntaxActMapTerm_alpha d hst 5,
        Term.subst_mkLetBox (by decide) (by simp)]
      have hfix : Term.subst (.box d (Term.subst (syntaxTensorTerm t (.fvar 0)) 0 (.fvar 5))) 0
          (.box d (.pair (.fvar 3) (.fvar 4))) =
          .box d (Term.subst (syntaxTensorTerm t (.fvar 0)) 0 (.fvar 5)) :=
        Term.subst_eq_of_notMem (by simp [hst5.fvSet_eq_ctxVarSet])
      rw [hfix]
      simp only [Term.subst_fvar, ↓reduceIte]
      have hb1 : DefEq chip [(3, d, A₁), (4, d, A₂)]
          (Term.mkLetBox d 5 (.box d (.pair (.fvar 3) (.fvar 4)))
            (.box d (Term.subst (syntaxTensorTerm t (.fvar 0)) 0 (.fvar 5))))
          (.box d (Term.subst (syntaxTensorTerm t (.fvar 0)) 0 (.pair (.fvar 3) (.fvar 4))))
          (.box d (.tensor B₁ A₂)) := by
        have h0 := DefEq.beta_box d d 5
          (HasType.pair (HasType.var 3 A₁) (HasType.var 4 A₂) (by simp [ctxValid_cons_iff]))
          (hasType_box_single d hst5) (by simp [ctxValid_cons_iff])
        have hs : Term.subst (.box d (Term.subst (syntaxTensorTerm t (.fvar 0)) 0 (.fvar 5)))
            5 (.pair (.fvar 3) (.fvar 4)) =
            .box d (Term.subst (syntaxTensorTerm t (.fvar 0)) 0 (.pair (.fvar 3) (.fvar 4))) := by
          simp only [Term.subst_box]
          congr 1
          exact Term.subst_subst_fvar_fresh (by rw [hst.fvSet_eq_ctxVarSet]; simp)
        simpa [hs] using h0
      have hb2 : DefEq chip [(3, d, A₁), (4, d, A₂)]
          (.box d (Term.subst (syntaxTensorTerm t (.fvar 0)) 0 (.pair (.fvar 3) (.fvar 4))))
          (.box d (.pair (Term.subst t 0 (.fvar 3)) (.fvar 4))) (.box d (.tensor B₁ A₂)) := by
        have ht6 := ht.rename_single (y := 6)
        have hinner : DefEq chip [(3, 0, A₁), (4, 0, A₂)]
            (Term.subst (syntaxTensorTerm t (.fvar 0)) 0 (.pair (.fvar 3) (.fvar 4)))
            (.pair (Term.subst t 0 (.fvar 3)) (.fvar 4)) (.tensor B₁ A₂) := by
          rw [syntaxTensorTerm_alpha ht (HasType.var 0 A₂) (a := 6) (b := 7) (by decide)
            (by decide),
            Term.subst_mkLetPair (by decide) (by decide) (by simp)
              (by simp)]
          rw [show Term.subst (chip := chip) (.fvar 0) 0 (.fvar 7) = .fvar 7 by simp]
          have hfx : Term.subst (.pair (Term.subst t 0 (.fvar 6)) (.fvar 7)) 0
              (.pair (.fvar 3) (.fvar 4)) = .pair (Term.subst t 0 (.fvar 6)) (.fvar 7) :=
            Term.subst_eq_of_notMem (by simp [ht6.fvSet_eq_ctxVarSet])
          rw [hfx]
          simp only [Term.subst_fvar, ↓reduceIte]
          have hb := defEq_beta_pair0 (Θ := []) 6 7 (by decide) (by simp)
            (HasType.var 3 A₁) (HasType.var 4 A₂)
            (HasType.pair ht6 (HasType.var 7 A₂)
              (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff])
          have hs : Term.subst (chip := chip)
              (Term.subst (.pair (Term.subst t 0 (.fvar 6)) (.fvar 7)) 6 (.fvar 3)) 7 (.fvar 4) =
              .pair (Term.subst t 0 (.fvar 3)) (.fvar 4) := by
            simp only [Term.subst_pair, Term.subst_fvar, ↓reduceIte,
              show (7 : Var) ≠ 6 by decide]
            congr 1
            rw [Term.subst_subst_fvar_fresh (by rw [ht.fvSet_eq_ctxVarSet]; simp)]
            exact Term.subst_eq_of_notMem (x := 7)
              (by rw [ht3.fvSet_eq_ctxVarSet]; simp)
          rw [hs] at hb
          exact hb
        simpa using DefEq.box_cong d hinner
      exact (hb1.trans hb2).perm (perm_swap2 _ _)
    exact h1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
      (h2.trans (defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 1 _))
        (h3.trans ((defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var 2 _)) h4
          (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)))
        (by simp [ctxValid_cons_iff])))
      (by simp [ctxValid_cons_iff]))
  exact hLHS.trans hRHS.symm

lemma syntaxActMu_natural_right (d : ℤ) (A₁ : Ty chip) {A₂ B₂ : Ty chip}
    (g : SyntaxHom chip A₂ B₂) :
    SyntaxHom.comp (syntaxTensorHom (SyntaxHom.id (.box d A₁)) (syntaxActMap d g))
        (syntaxActMuHom d A₁ B₂) =
      SyntaxHom.comp (syntaxActMuHom d A₁ A₂)
        (syntaxActMap d (syntaxTensorHom (SyntaxHom.id A₁) g)) := by
  have h1 : SyntaxHom.comp (syntaxTensorHom (SyntaxHom.id (.box d A₁)) (syntaxActMap d g))
      (syntaxBraidingHom (.box d A₁) (.box d B₂)) =
      SyntaxHom.comp (syntaxBraidingHom (.box d A₁) (.box d A₂))
        (syntaxTensorHom (syntaxActMap d g) (SyntaxHom.id (.box d A₁))) :=
    syntaxBraiding_naturality_right (.box d A₁) (syntaxActMap d g)
  calc SyntaxHom.comp (syntaxTensorHom (SyntaxHom.id (.box d A₁)) (syntaxActMap d g))
          (syntaxActMuHom d A₁ B₂)
      = SyntaxHom.comp (syntaxTensorHom (SyntaxHom.id (.box d A₁)) (syntaxActMap d g))
          (SyntaxHom.comp
            (SyntaxHom.comp (syntaxBraidingHom (.box d A₁) (.box d B₂))
              (syntaxBraidingHom (.box d B₂) (.box d A₁)))
            (syntaxActMuHom d A₁ B₂)) := by
        rw [syntaxBraiding_self, SyntaxHom.id_comp]
    _ = SyntaxHom.comp
          (SyntaxHom.comp (syntaxTensorHom (SyntaxHom.id (.box d A₁)) (syntaxActMap d g))
            (syntaxBraidingHom (.box d A₁) (.box d B₂)))
          (SyntaxHom.comp (syntaxBraidingHom (.box d B₂) (.box d A₁))
            (syntaxActMuHom d A₁ B₂)) := by
        simp only [SyntaxHom.comp_assoc]
    _ = SyntaxHom.comp (syntaxBraidingHom (.box d A₁) (.box d A₂))
          (SyntaxHom.comp (syntaxTensorHom (syntaxActMap d g) (SyntaxHom.id (.box d A₁)))
            (SyntaxHom.comp (syntaxActMuHom d B₂ A₁)
              (syntaxActMap d (syntaxBraidingHom B₂ A₁)))) := by
        rw [h1, ← syntaxActBraided_law d B₂ A₁]; simp only [SyntaxHom.comp_assoc]
    _ = SyntaxHom.comp (syntaxBraidingHom (.box d A₁) (.box d A₂))
          (SyntaxHom.comp (syntaxActMuHom d A₂ A₁)
            (SyntaxHom.comp (syntaxActMap d (syntaxTensorHom g (SyntaxHom.id A₁)))
              (syntaxActMap d (syntaxBraidingHom B₂ A₁)))) := by
        rw [← SyntaxHom.comp_assoc (syntaxTensorHom (syntaxActMap d g) _),
          syntaxActMu_natural_left d g A₁]; simp only [SyntaxHom.comp_assoc]
    _ = SyntaxHom.comp
          (SyntaxHom.comp (syntaxBraidingHom (.box d A₁) (.box d A₂)) (syntaxActMuHom d A₂ A₁))
          (syntaxActMap d (SyntaxHom.comp (syntaxTensorHom g (SyntaxHom.id A₁))
            (syntaxBraidingHom B₂ A₁))) := by
        rw [← syntaxActMap_comp]; simp only [SyntaxHom.comp_assoc]
    _ = SyntaxHom.comp (syntaxActMuHom d A₁ A₂)
          (syntaxActMap d
            (SyntaxHom.comp (syntaxBraidingHom A₁ A₂)
              (SyntaxHom.comp (syntaxTensorHom g (SyntaxHom.id A₁))
                (syntaxBraidingHom B₂ A₁)))) := by
        rw [← syntaxActBraided_law d A₁ A₂, SyntaxHom.comp_assoc, ← syntaxActMap_comp]
    _ = SyntaxHom.comp (syntaxActMuHom d A₁ A₂)
          (syntaxActMap d (syntaxTensorHom (SyntaxHom.id A₁) g)) := by
        rw [← SyntaxHom.comp_assoc (syntaxBraidingHom A₁ A₂),
          ← syntaxBraiding_naturality_right A₁ g, SyntaxHom.comp_assoc,
          syntaxBraiding_self, SyntaxHom.comp_id]

end Papers.arxiv_2510_03130
