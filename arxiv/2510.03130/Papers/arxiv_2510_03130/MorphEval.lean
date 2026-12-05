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

public import Papers.arxiv_2510_03130.SyntacticModel
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Judgemental Evaluation of Syntactic Morphisms (`MorphEval`)

This module defines the `MorphEval` relation capturing judgemental evaluation of morphisms in the
syntactic model `syntaxModel chip` on open PSTT terms, and establishes `MorphEval` laws for
composition, monoidal products, the `ℤ`-action, and all monoidal/braided/action structure
isomorphisms of `syntaxModel chip`.

These laws form the algebraic backbone for Proposition 12 ("The Syntax Interprets Itself",
`SelfInterp.lean`).

## Main definitions

- `MorphEval`: judgemental evaluation of a syntactic morphism `f : SyntaxHom chip A B` on an open
  term `s : Term chip`.

## Main results

- `MorphEval.comp_cat`, `MorphEval.tensorHom_cat`, `MorphEval.actMap`: functorial and monoidal
  composition laws.
- `MorphEval.assocHom`, `MorphEval.assocInv`, `MorphEval.leftUnitorHom`, `MorphEval.leftUnitorInv`,
  `MorphEval.rightUnitorHom`, `MorphEval.rightUnitorInv`, `MorphEval.braidingHom`: evaluation on
  monoidal and braiding structure isomorphisms.
- `MorphEval.actEpsHom`, `MorphEval.actEpsInv`, `MorphEval.actMuHom`, `MorphEval.actMuInv`,
  `MorphEval.actUnitHom`, `MorphEval.actUnitInv`, `MorphEval.actMulHom`, `MorphEval.actMulInv`,
  `MorphEval.actMulEq_letBox`: evaluation on graded action structure isomorphisms.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u

variable {chip : QuantumChip.{u}}

attribute [local instance] syntaxCat syntaxMon syntaxSym syntaxActMon syntaxActBraided

lemma lt_freshVar_of_mem {s : Finset Var} {w : Var} (hw : w ∈ s) : w < freshVar s := by
  have hle : w ≤ s.sum id := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hw
  exact Nat.lt_succ_of_le hle

/-! ### `MorphEval`: judgemental evaluation of syntactic morphisms -/

/-- `MorphEval f s u` asserts that `s` is well-typed in `Γ` at `A` and every representative `t` of
`f : SyntaxHom chip A B` evaluates on `s` to `u` up to `DefEq`. -/
structure MorphEval {Γ : Ctx chip} {A B : Ty chip}
    (f : SyntaxHom chip A B) (s u : Term chip) : Prop where
  hasType_in : HasType chip Γ s A
  eval : ∀ (t : Term chip) (ht : HasType chip [(0, 0, A)] t B),
    f = SyntaxHom.mk t ht → DefEq chip Γ (Term.subst t 0 s) u B

namespace MorphEval

lemma of_mk {Γ : Ctx chip} {A B : Ty chip} {s t u : Term chip}
    (hs : HasType chip Γ s A) (ht : HasType chip [(0, 0, A)] t B)
    (hdef : DefEq chip Γ (Term.subst t 0 s) u B) :
    MorphEval (Γ := Γ) (SyntaxHom.mk t ht) s u where
  hasType_in := hs
  eval t' ht' heq := by
    have hdeq : DefEq chip [(0, 0, A)] t t' B := Quotient.exact heq
    have hsub : DefEq chip Γ (Term.subst t 0 s) (Term.subst t' 0 s) B := by
      simpa [shiftCtx_zero] using DefEq.subst hs hdeq (by simpa [shiftCtx_zero] using hs.ctxValid)
    exact hsub.symm.trans hdef

lemma hasType_out {Γ : Ctx chip} {A B : Ty chip} {f : SyntaxHom chip A B} {s u : Term chip}
    (hf : MorphEval (Γ := Γ) f s u) : HasType chip Γ u B := by
  refine Quotient.inductionOn f (fun a h ↦ (h.eval a.1 a.2 rfl).hasType_right) hf

lemma defEq_right {Γ : Ctx chip} {A B : Ty chip} {f : SyntaxHom chip A B} {s u₁ u₂ : Term chip}
    (hf : MorphEval (Γ := Γ) f s u₁) (h : DefEq chip Γ u₁ u₂ B) :
    MorphEval (Γ := Γ) f s u₂ where
  hasType_in := hf.hasType_in
  eval t ht heq := (hf.eval t ht heq).trans h

lemma defEq_left {Γ : Ctx chip} {A B : Ty chip} {f : SyntaxHom chip A B} {s₁ s₂ u : Term chip}
    (h : DefEq chip Γ s₁ s₂ A) (hf : MorphEval (Γ := Γ) f s₂ u) :
    MorphEval (Γ := Γ) f s₁ u where
  hasType_in := h.hasType_left
  eval t ht heq := by
    have hfun : DefEq chip Γ (Term.subst t 0 s₁) (Term.subst t 0 s₂) B := by
      simpa [shiftCtx_zero] using
        DefEq.functionality h ht (by simpa [shiftCtx_zero] using h.hasType_left.ctxValid)
    exact hfun.trans (hf.eval t ht heq)

lemma perm {Γ Δ : Ctx chip} {A B : Ty chip} {f : SyntaxHom chip A B} {s u : Term chip}
    (hp : Γ.Perm Δ) (hf : MorphEval (Γ := Γ) f s u) :
    MorphEval (Γ := Δ) f s u where
  hasType_in := hf.hasType_in.perm hp
  eval t ht heq := (hf.eval t ht heq).perm hp

lemma id {Γ : Ctx chip} {A : Ty chip} {s : Term chip} (hs : HasType chip Γ s A) :
    MorphEval (Γ := Γ) (SyntaxHom.id A) s s :=
  of_mk hs (HasType.var 0 A) (by simpa using DefEq.refl hs)

lemma id_cat {Γ : Ctx chip} {A : Ty chip} {s : Term chip} (hs : HasType chip Γ s A) :
    MorphEval (Γ := Γ) (𝟙 A : SyntaxHom chip A A) s s :=
  MorphEval.id hs

lemma eqToHom_eval {Γ : Ctx chip} {A B : Ty chip} (h : A = B) {s : Term chip}
    (hs : HasType chip Γ s A) :
    MorphEval (Γ := Γ) (eqToHom h : SyntaxHom chip A B) s s := by
  subst h; exact MorphEval.id hs

lemma comp {Γ : Ctx chip} {A B C : Ty chip}
    {f : SyntaxHom chip A B} {g : SyntaxHom chip B C} {s t u : Term chip}
    (hf : MorphEval (Γ := Γ) f s t) (hg : MorphEval (Γ := Γ) g t u) :
    MorphEval (Γ := Γ) (SyntaxHom.comp f g) s u := by
  refine Quotient.inductionOn₂ f g (fun ⟨tf, htf⟩ ⟨tg, htg⟩ hf hg ↦ ?_) hf hg
  have h1 := hf.eval tf htf rfl
  have h2 := hg.eval tg htg rfl
  have hfun : DefEq chip Γ (Term.subst tg 0 (Term.subst tf 0 s)) (Term.subst tg 0 t) C := by
    simpa [shiftCtx_zero] using
      DefEq.functionality h1 htg (by simpa [shiftCtx_zero] using hf.hasType_in.ctxValid)
  have hcomp : DefEq chip Γ (Term.subst (Term.subst tg 0 tf) 0 s) u C := by
    rw [Term.subst_subst_self]
    exact hfun.trans h2
  exact of_mk hf.hasType_in (htf.subst_single htg) hcomp

lemma comp_cat {Γ : Ctx chip} {A B C : Ty chip}
    {f : A ⟶ B} {g : B ⟶ C} {s t u : Term chip}
    (hf : MorphEval (Γ := Γ) f s t) (hg : MorphEval (Γ := Γ) g t u) :
    MorphEval (Γ := Γ) (f ≫ g) s u :=
  MorphEval.comp hf hg

/-- Uniqueness on a single free variable `0`. -/
lemma eq_of_fvar_zero {A B : Ty chip} {f : SyntaxHom chip A B} {u : Term chip}
    (hu : HasType chip [(0, 0, A)] u B)
    (hf : MorphEval (Γ := [(0, 0, A)]) f (.fvar 0) u) :
    f = SyntaxHom.mk u hu := by
  refine Quotient.inductionOn f (fun ⟨t, ht⟩ hf ↦ ?_) hf
  apply SyntaxHom.sound
  simpa [Term.subst_self] using hf.eval t ht rfl

lemma tensorHom {Γ Δ : Ctx chip} {A₁ B₁ A₂ B₂ : Ty chip}
    {f : SyntaxHom chip A₁ B₁} {g : SyntaxHom chip A₂ B₂} {s₁ u₁ s₂ u₂ : Term chip}
    (hf : MorphEval (Γ := Γ) f s₁ u₁) (hg : MorphEval (Γ := Δ) g s₂ u₂)
    (hv : CtxValid (Γ ++ Δ)) :
    MorphEval (Γ := Γ ++ Δ) (syntaxTensorHom f g) (.pair s₁ s₂) (.pair u₁ u₂) := by
  refine Quotient.inductionOn₂ f g (fun ⟨tf, htf⟩ ⟨tg, htg⟩ hf hg ↦ ?_) hf hg
  have hs := HasType.pair hf.hasType_in hg.hasType_in hv
  refine of_mk hs (hasType_syntaxTensorTerm htf htg) ?_
  set a : ℕ := freshVar (ctxVarSet Γ ∪ ctxVarSet Δ ∪ {0, 2})
  set b : ℕ := a + 1
  have hab : a ≠ b := by omega
  have ha0 : a ≠ 0 := Nat.ne_of_gt (lt_freshVar_of_mem (by simp))
  have ha2 : a ≠ 2 := Nat.ne_of_gt (lt_freshVar_of_mem (by simp))
  have hb0 : b ≠ 0 := by omega
  have haΓ : a ∉ ctxVars Γ := fun h ↦
    Nat.lt_irrefl a (lt_freshVar_of_mem (by simp [mem_ctxVarSet_iff.mpr h]))
  have hbΓ : b ∉ ctxVars Γ := fun h ↦
    Nat.lt_irrefl b (Nat.lt_trans (lt_freshVar_of_mem (by simp [mem_ctxVarSet_iff.mpr h]))
      (Nat.lt_succ_self a))
  have haΔ : a ∉ ctxVars Δ := fun h ↦
    Nat.lt_irrefl a (lt_freshVar_of_mem (by simp [mem_ctxVarSet_iff.mpr h]))
  have hbΔ : b ∉ ctxVars Δ := fun h ↦
    Nat.lt_irrefl b (Nat.lt_trans (lt_freshVar_of_mem (by simp [mem_ctxVarSet_iff.mpr h]))
      (Nat.lt_succ_self a))
  have htf_a := htf.rename_single (y := a)
  have htg_b := htg.rename_single (y := b)
  rw [syntaxTensorTerm_alpha htf htg (a := a) (b := b) hab ha2,
    Term.subst_mkLetPair ha0 hb0
      (by simp [hf.hasType_in.fvSet_eq_ctxVarSet, hg.hasType_in.fvSet_eq_ctxVarSet,
        mem_ctxVarSet_iff, haΓ, haΔ])
      (by simp [hf.hasType_in.fvSet_eq_ctxVarSet, hg.hasType_in.fvSet_eq_ctxVarSet,
        mem_ctxVarSet_iff, hbΓ, hbΔ])]
  have hfix : Term.subst (.pair (Term.subst tf 0 (.fvar a)) (Term.subst tg 0 (.fvar b))) 0
      (.pair s₁ s₂) = .pair (Term.subst tf 0 (.fvar a)) (Term.subst tg 0 (.fvar b)) :=
    Term.subst_eq_of_notMem (by
      simp [htf_a.fvSet_eq_ctxVarSet, htg_b.fvSet_eq_ctxVarSet,
        ha0.symm, hb0.symm])
  rw [hfix]; simp only [Term.subst_fvar, ↓reduceIte]
  have hb : DefEq chip (Γ ++ Δ)
      (Term.mkLetPair a b (.pair s₁ s₂)
        (.pair (Term.subst tf 0 (.fvar a)) (Term.subst tg 0 (.fvar b))))
      (.pair (Term.subst tf 0 s₁) (Term.subst tg 0 s₂)) (.tensor B₁ B₂) := by
    have h0 := defEq_beta_pair0 (Θ := []) a b hab hbΓ hf.hasType_in hg.hasType_in
      (HasType.pair htf_a htg_b (by simp [ctxValid_cons_iff, hab])) (by simpa using hv)
    have hsub : Term.subst (Term.subst
          (.pair (Term.subst tf 0 (.fvar a)) (Term.subst tg 0 (.fvar b))) a s₁) b s₂ =
        .pair (Term.subst tf 0 s₁) (Term.subst tg 0 s₂) := by
      simp only [Term.subst_pair]
      congr 1
      · rw [Term.subst_subst_fvar_fresh (by rw [htf.fvSet_eq_ctxVarSet]; simp [ha0])]
        exact Term.subst_eq_of_notMem (by
          have hfv := (hf.eval tf htf rfl).hasType_left.fvSet_eq_ctxVarSet
          rw [hfv, mem_ctxVarSet_iff]; exact hbΓ)
      · rw [Term.subst_eq_of_notMem (x := a)
            (by rw [htg_b.fvSet_eq_ctxVarSet]; simp [hab]),
          Term.subst_subst_fvar_fresh (by rw [htg.fvSet_eq_ctxVarSet]; simp [hb0])]
    rw [hsub] at h0; simpa using h0
  exact hb.trans (DefEq.pair_cong (hf.eval tf htf rfl) (hg.eval tg htg rfl) hv)

lemma tensorHom_cat {Γ Δ : Ctx chip} {A₁ B₁ A₂ B₂ : Ty chip}
    {f : A₁ ⟶ B₁} {g : A₂ ⟶ B₂} {s₁ u₁ s₂ u₂ : Term chip}
    (hf : MorphEval (Γ := Γ) f s₁ u₁) (hg : MorphEval (Γ := Δ) g s₂ u₂)
    (hv : CtxValid (Γ ++ Δ)) :
    MorphEval (Γ := Γ ++ Δ) (f ⊗ₘ g) (.pair s₁ s₂) (.pair u₁ u₂) :=
  MorphEval.tensorHom hf hg hv

lemma whiskerLeft {Γ Δ : Ctx chip} {A B₁ B₂ : Ty chip} {s₁ : Term chip}
    (hs₁ : HasType chip Γ s₁ A) {g : B₁ ⟶ B₂} {s₂ u₂ : Term chip}
    (hg : MorphEval (Γ := Δ) g s₂ u₂) (hv : CtxValid (Γ ++ Δ)) :
    MorphEval (Γ := Γ ++ Δ) (A ◁ g) (.pair s₁ s₂) (.pair s₁ u₂) :=
  MorphEval.tensorHom (MorphEval.id hs₁) hg hv

lemma whiskerRight {Γ Δ : Ctx chip} {A₁ A₂ B : Ty chip}
    {f : A₁ ⟶ A₂} {s₁ u₁ s₂ : Term chip}
    (hf : MorphEval (Γ := Γ) f s₁ u₁) (hs₂ : HasType chip Δ s₂ B) (hv : CtxValid (Γ ++ Δ)) :
    MorphEval (Γ := Γ ++ Δ) (f ▷ B) (.pair s₁ s₂) (.pair u₁ s₂) :=
  MorphEval.tensorHom hf (MorphEval.id hs₂) hv

lemma actMap {Γ : Ctx chip} {A B : Ty chip} (d : ℤ)
    {f : SyntaxHom chip A B} {s u : Term chip}
    (hf : MorphEval (Γ := Γ) f s u) :
    MorphEval (Γ := shiftCtx d Γ) ((syntaxAct chip d).map f) (.box d s) (.box d u) := by
  refine Quotient.inductionOn f (fun ⟨tf, htf⟩ hf ↦ ?_) hf
  refine of_mk (HasType.box d hf.hasType_in) (hasType_syntaxActMapTerm d htf) ?_
  set a : ℕ := freshVar (ctxVarSet Γ ∪ {0})
  have ha0 : a ≠ 0 := Nat.ne_of_gt (lt_freshVar_of_mem (by simp))
  have haΓ : a ∉ ctxVars Γ := fun h ↦
    Nat.lt_irrefl a (lt_freshVar_of_mem (by simp [mem_ctxVarSet_iff.mpr h]))
  have htf_a := htf.rename_single (y := a)
  rw [syntaxActMapTerm_alpha d htf a,
    Term.subst_mkLetBox ha0 (by simp [hf.hasType_in.fvSet_eq_ctxVarSet,
      mem_ctxVarSet_iff, haΓ])]
  have hfix : Term.subst (.box d (Term.subst tf 0 (.fvar a))) 0 (.box d s) =
      .box d (Term.subst tf 0 (.fvar a)) :=
    Term.subst_eq_of_notMem (by simp [htf_a.fvSet_eq_ctxVarSet, ha0.symm])
  rw [hfix]; simp only [Term.subst_fvar, ↓reduceIte]
  have hb : DefEq chip (shiftCtx d Γ)
      (Term.mkLetBox d a (.box d s) (.box d (Term.subst tf 0 (.fvar a))))
      (.box d (Term.subst tf 0 s)) (.box d B) := by
    have h0 := DefEq.beta_box d d a hf.hasType_in (hasType_box_single d htf_a)
      (by simpa [ctxValid_shiftCtx_iff] using hf.hasType_in.ctxValid)
    have hsub : Term.subst (.box d (Term.subst tf 0 (.fvar a))) a s =
        .box d (Term.subst tf 0 s) := by
      simp only [Term.subst_box]
      congr 1
      exact Term.subst_subst_fvar_fresh (by rw [htf.fvSet_eq_ctxVarSet]; simp [ha0])
    simpa [hsub] using h0
  exact hb.trans (DefEq.box_cong d (hf.eval tf htf rfl))

/-! ### `MorphEval` on all structural isomorphisms of `syntaxModel` -/

private lemma freshVar_ctx_spec (Γ : Ctx chip) :
    ∃ a : ℕ, (∀ w ∈ ctxVars Γ, w < a) ∧ a ≠ 0 ∧ a + 1 ≠ 0 ∧ a ≠ a + 1 := by
  let a := freshVar (ctxVarSet Γ ∪ {0})
  have hgt : ∀ w ∈ ctxVars Γ, w < a := fun w hw ↦
    lt_freshVar_of_mem (Finset.mem_union_left _ (mem_ctxVarSet_iff.mpr hw))
  have h0 : 0 < a := lt_freshVar_of_mem (by simp)
  exact ⟨a, hgt, Nat.ne_of_gt h0, Nat.ne_of_gt (by omega), Nat.ne_of_lt (by omega)⟩

private lemma freshVar_ctx_pair_spec (Γ Δ : Ctx chip) :
    ∃ a b : ℕ, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ∉ ctxVars (Γ ++ Δ) ∧
      b ∉ ctxVars (Γ ++ Δ) ∧ b ∉ ctxVars Γ := by
  obtain ⟨a, hgt, ha0, hb0, hab⟩ := freshVar_ctx_spec (Γ ++ Δ)
  have ha_not : a ∉ ctxVars (Γ ++ Δ) := fun h ↦ Nat.lt_irrefl a (hgt a h)
  have hb_not : a + 1 ∉ ctxVars (Γ ++ Δ) := fun h ↦
    Nat.not_le_of_lt (hgt (a + 1) h) (Nat.le_succ a)
  exact ⟨a, a + 1, ha0, hb0, hab, ha_not, hb_not,
    fun h ↦ hb_not (by simp only [ctxVars_append, List.mem_append]; left; exact h)⟩

private lemma subst_ctx1_zero_eq {a : Var} {d : ℤ} {A C : Ty chip}
    {t u : Term chip} (ha0 : a ≠ 0) (ht : HasType chip [(a, d, A)] t C) :
    Term.subst t 0 u = t := by
  refine Term.subst_eq_of_notMem fun h ↦ ?_
  rw [ht.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff] at h
  simp only [ctxVars_cons, ctxVars_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  exact ha0 h.symm

private lemma subst_ctx2_zero_eq {a b : Var} {d₁ d₂ : ℤ} {A B C : Ty chip}
    {t u : Term chip} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ht : HasType chip [(a, d₁, A), (b, d₂, B)] t C) :
    Term.subst t 0 u = t := by
  refine Term.subst_eq_of_notMem fun h ↦ ?_
  rw [ht.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff] at h
  simp only [ctxVars_cons, ctxVars_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · exact ha0 h.symm
  · exact hb0 h.symm

lemma assocHom {Γ₁ Γ₂ Γ₃ : Ctx chip} {A B C : Ty chip} {s₁ s₂ s₃ : Term chip}
    (h₁ : HasType chip Γ₁ s₁ A) (h₂ : HasType chip Γ₂ s₂ B) (h₃ : HasType chip Γ₃ s₃ C)
    (hv : CtxValid (Γ₁ ++ Γ₂ ++ Γ₃)) :
    MorphEval (Γ := Γ₁ ++ Γ₂ ++ Γ₃) (α_ A B C).hom (.pair (.pair s₁ s₂) s₃)
      (.pair s₁ (.pair s₂ s₃)) := by
  have hv12 : CtxValid (Γ₁ ++ Γ₂) := (ctxValid_append_iff.mp hv).1
  have hs := HasType.pair (HasType.pair h₁ h₂ hv12) h₃ hv
  refine of_mk hs (hasType_syntaxAssocHomTerm A B C) ?_
  obtain ⟨a, hgt, ha0, hb0, hab⟩ := freshVar_ctx_spec (Γ₁ ++ Γ₂ ++ Γ₃)
  set b : ℕ := a + 1
  set c : ℕ := a + 2
  set e : ℕ := a + 3
  have hba : (b : Var) ≠ a := hab.symm
  have hca : (c : Var) ≠ a := Nat.ne_of_gt (by omega)
  have hea : (e : Var) ≠ a := Nat.ne_of_gt (by omega)
  have hbc : (b : Var) ≠ c := Nat.ne_of_lt (by omega)
  have hcb : (c : Var) ≠ b := hbc.symm
  have hbe : (b : Var) ≠ e := Nat.ne_of_lt (by omega)
  have heb : (e : Var) ≠ b := hbe.symm
  have hce : (c : Var) ≠ e := Nat.ne_of_lt (by omega)
  have hec : (e : Var) ≠ c := hce.symm
  have hnot : ∀ (k : ℕ) (_ : a ≤ k) (w : ℕ), w = k → w ∉ ctxVars (Γ₁ ++ Γ₂ ++ Γ₃) :=
    fun k hk w hw hmem ↦ Nat.not_le_of_lt (hgt w hmem) (hw ▸ hk)
  have hnot1 : ∀ k, a ≤ k → k ∉ ctxVars Γ₁ := fun k hk h ↦
    hnot k hk k rfl (by simp only [ctxVars_append, List.mem_append]; left; left; exact h)
  have hnot12 : ∀ k, a ≤ k → k ∉ ctxVars (Γ₁ ++ Γ₂) := fun k hk h ↦
    hnot k hk k rfl (by rw [ctxVars_append, List.mem_append]; left; exact h)
  have hnot3 : ∀ k, a ≤ k → k ∉ ctxVars Γ₃ := fun k hk h ↦
    hnot k hk k rfl (by simp only [ctxVars_append, List.mem_append]; right; exact h)
  have ha_eq : syntaxAssocHomTerm chip =
      Term.mkLetPair a b (.fvar 0)
        (Term.mkLetPair c e (.fvar a) (.pair (.fvar c) (.pair (.fvar e) (.fvar b)))) := by
    simp [syntaxAssocHomTerm_eq, Term.mkLetPair_eq, hba, hec, hbc, hbe]
  rw [ha_eq]
  have hfv_in : Term.fvSet (.pair (.pair s₁ s₂) s₃) = ctxVarSet (Γ₁ ++ Γ₂ ++ Γ₃) :=
    hs.fvSet_eq_ctxVarSet
  rw [Term.subst_mkLetPair ha0 hb0
    (by rw [hfv_in, mem_ctxVarSet_iff]; exact hnot a le_rfl a rfl)
    (by rw [hfv_in, mem_ctxVarSet_iff]; exact hnot b (by omega) b rfl)]
  have hty_ab : HasType chip [(a, 0, .tensor A B), (b, 0, C)]
      (Term.mkLetPair c e (.fvar a) (.pair (.fvar c) (.pair (.fvar e) (.fvar b))))
      (.tensor A (.tensor B C)) :=
    hasType_mkLetPair0 hce (HasType.var a _)
      (HasType.pair (HasType.var c A)
        (HasType.pair (HasType.var e B) (HasType.var b C) (by simp [ctxValid_cons_iff, heb]))
        (by simp [ctxValid_cons_iff, hce, hcb, heb]))
      (by simp [ctxValid_cons_iff, hab])
  rw [subst_ctx2_zero_eq ha0 hb0 hty_ab]; simp only [Term.subst_fvar, ↓reduceIte]
  have hb1 := defEq_beta_pair0 (Θ := []) a b hab (hnot12 b (by omega))
    (HasType.pair h₁ h₂ hv12) h₃ hty_ab (by simpa using hv)
  have hsub1 : Term.subst (Term.subst
        (Term.mkLetPair c e (.fvar a) (.pair (.fvar c) (.pair (.fvar e) (.fvar b))))
        a (.pair s₁ s₂)) b s₃ =
      Term.mkLetPair c e (.pair s₁ s₂) (.pair (.fvar c) (.pair (.fvar e) s₃)) := by
    have hfv12 : Term.fvSet (.pair s₁ s₂) = ctxVarSet (Γ₁ ++ Γ₂) :=
      (HasType.pair h₁ h₂ hv12).fvSet_eq_ctxVarSet
    have hfv3 : Term.fvSet s₃ = ctxVarSet Γ₃ := h₃.fvSet_eq_ctxVarSet
    rw [Term.subst_mkLetPair hca hea
      (by rw [hfv12, mem_ctxVarSet_iff]; exact hnot12 c (by omega))
      (by rw [hfv12, mem_ctxVarSet_iff]; exact hnot12 e (by omega))]
    rw [Term.subst_mkLetPair hcb heb
      (by rw [hfv3, mem_ctxVarSet_iff]; exact hnot3 c (by omega))
      (by rw [hfv3, mem_ctxVarSet_iff]; exact hnot3 e (by omega))]
    simp only [Term.subst_pair, Term.subst_fvar, ↓reduceIte, hca, hea, hba, hcb, heb]
    congr 1
    exact Term.subst_eq_of_notMem (by rw [hfv12, mem_ctxVarSet_iff]; exact hnot12 b (by omega))
  rw [hsub1] at hb1
  have hb2 : DefEq chip (Γ₁ ++ Γ₂ ++ Γ₃)
      (Term.mkLetPair c e (.pair s₁ s₂) (.pair (.fvar c) (.pair (.fvar e) s₃)))
      (.pair s₁ (.pair s₂ s₃)) (.tensor A (.tensor B C)) := by
    have hty_ce : HasType chip ((c, 0, A) :: (e, 0, B) :: Γ₃)
        (.pair (.fvar c) (.pair (.fvar e) s₃)) (.tensor A (.tensor B C)) := by
      have hv_e : CtxValid ([(e, 0, B)] ++ Γ₃) := by
        rw [List.singleton_append, ctxValid_cons_iff]
        exact ⟨hnot3 e (by omega), h₃.ctxValid⟩
      have hv_ce : CtxValid ([(c, 0, A)] ++ (e, 0, B) :: Γ₃) := by
        rw [List.singleton_append, ctxValid_cons_iff]
        refine ⟨?_, hv_e⟩
        simp only [ctxVars_cons, List.mem_cons, not_or]
        exact ⟨hce, hnot3 c (by omega)⟩
      exact HasType.pair (HasType.var c A) (HasType.pair (HasType.var e B) h₃ hv_e) hv_ce
    have h0 := defEq_beta_pair0 (Θ := Γ₃) c e hce (hnot1 e (by omega)) h₁ h₂ hty_ce hv
    have hsub2 : Term.subst (Term.subst (.pair (.fvar c) (.pair (.fvar e) s₃)) c s₁) e s₂ =
        .pair s₁ (.pair s₂ s₃) := by
      simp only [Term.subst_pair, Term.subst_fvar, ↓reduceIte, hec]
      congr 1
      · exact Term.subst_eq_of_notMem
          (by rw [h₁.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]; exact hnot1 e (by omega))
      · congr 1
        rw [Term.subst_eq_of_notMem (x := c)
              (by rw [h₃.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]; exact hnot3 c (by omega)),
            Term.subst_eq_of_notMem (x := e)
              (by rw [h₃.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]; exact hnot3 e (by omega))]
    rwa [hsub2] at h0
  have hb1' : DefEq chip (Γ₁ ++ Γ₂ ++ Γ₃)
      (Term.mkLetPair a b (.pair (.pair s₁ s₂) s₃)
        (Term.mkLetPair c e (.fvar a) (.pair (.fvar c) (.pair (.fvar e) (.fvar b)))))
      (Term.mkLetPair c e (.pair s₁ s₂) (.pair (.fvar c) (.pair (.fvar e) s₃)))
      (.tensor A (.tensor B C)) := by simpa using hb1
  exact hb1'.trans hb2

lemma assocInv {Γ₁ Γ₂ Γ₃ : Ctx chip} {A B C : Ty chip} {s₁ s₂ s₃ : Term chip}
    (h₁ : HasType chip Γ₁ s₁ A) (h₂ : HasType chip Γ₂ s₂ B) (h₃ : HasType chip Γ₃ s₃ C)
    (hv : CtxValid (Γ₁ ++ (Γ₂ ++ Γ₃))) :
    MorphEval (Γ := Γ₁ ++ (Γ₂ ++ Γ₃)) (α_ A B C).inv (.pair s₁ (.pair s₂ s₃))
      (.pair (.pair s₁ s₂) s₃) := by
  have hv23 : CtxValid (Γ₂ ++ Γ₃) := (ctxValid_append_iff.mp hv).2.1
  have hs := HasType.pair h₁ (HasType.pair h₂ h₃ hv23) hv
  refine of_mk hs (hasType_syntaxAssocInvTerm A B C) ?_
  obtain ⟨a, hgt, ha0, hb0, hab⟩ := freshVar_ctx_spec (Γ₁ ++ (Γ₂ ++ Γ₃))
  set b : ℕ := a + 1
  set c : ℕ := a + 2
  set e : ℕ := a + 3
  have hba : (b : Var) ≠ a := hab.symm
  have hac : (a : Var) ≠ c := Nat.ne_of_lt (by omega)
  have hca : (c : Var) ≠ a := hac.symm
  have hae : (a : Var) ≠ e := Nat.ne_of_lt (by omega)
  have hea : (e : Var) ≠ a := hae.symm
  have hcb : (c : Var) ≠ b := Nat.ne_of_gt (by omega)
  have heb : (e : Var) ≠ b := Nat.ne_of_gt (by omega)
  have hce : (c : Var) ≠ e := Nat.ne_of_lt (by omega)
  have hec : (e : Var) ≠ c := hce.symm
  have hnot : ∀ k, a ≤ k → k ∉ ctxVars (Γ₁ ++ (Γ₂ ++ Γ₃)) := fun k hk h ↦
    Nat.not_le_of_lt (hgt k h) hk
  have hnot1 : ∀ k, a ≤ k → k ∉ ctxVars Γ₁ := fun k hk h ↦
    hnot k hk (by simp only [ctxVars_append, List.mem_append]; left; exact h)
  have hnot2 : ∀ k, a ≤ k → k ∉ ctxVars Γ₂ := fun k hk h ↦
    hnot k hk (by simp only [ctxVars_append, List.mem_append]; right; left; exact h)
  have hnot23 : ∀ k, a ≤ k → k ∉ ctxVars (Γ₂ ++ Γ₃) := fun k hk h ↦
    hnot k hk (by rw [ctxVars_append, List.mem_append]; right; exact h)
  have ha_eq : syntaxAssocInvTerm chip =
      Term.mkLetPair a b (.fvar 0)
        (Term.mkLetPair c e (.fvar b) (.pair (.pair (.fvar a) (.fvar c)) (.fvar e))) := by
    simp [syntaxAssocInvTerm_eq, Term.mkLetPair_eq, hba, hec, hac, hae]
  rw [ha_eq]
  have hfv_in : Term.fvSet (.pair s₁ (.pair s₂ s₃)) = ctxVarSet (Γ₁ ++ (Γ₂ ++ Γ₃)) :=
    hs.fvSet_eq_ctxVarSet
  rw [Term.subst_mkLetPair ha0 hb0
    (by rw [hfv_in, mem_ctxVarSet_iff]; exact hnot a le_rfl)
    (by rw [hfv_in, mem_ctxVarSet_iff]; exact hnot b (by omega))]
  have hty_ab : HasType chip [(a, 0, A), (b, 0, .tensor B C)]
      (Term.mkLetPair c e (.fvar b) (.pair (.pair (.fvar a) (.fvar c)) (.fvar e)))
      (.tensor (.tensor A B) C) :=
    (hasType_mkLetPair0 hce (HasType.var b _)
      ((HasType.pair (HasType.pair (HasType.var a A) (HasType.var c B)
        (by simp [ctxValid_cons_iff, hac]))
        (HasType.var e C) (by simp [ctxValid_cons_iff, hac, hae, hce])).perm
        (perm_move3_to1 _ _ _).symm)
      (by simp [ctxValid_cons_iff, hba])).perm (perm_swap2 _ _)
  rw [subst_ctx2_zero_eq ha0 hb0 hty_ab]; simp only [Term.subst_fvar, ↓reduceIte]
  have hb1 := defEq_beta_pair0 (Θ := []) a b hab (hnot1 b (by omega))
    h₁ (HasType.pair h₂ h₃ hv23) hty_ab (by simpa using hv)
  have hsub1 : Term.subst (Term.subst
        (Term.mkLetPair c e (.fvar b) (.pair (.pair (.fvar a) (.fvar c)) (.fvar e)))
        a s₁) b (.pair s₂ s₃) =
      Term.mkLetPair c e (.pair s₂ s₃) (.pair (.pair s₁ (.fvar c)) (.fvar e)) := by
    have hfv1 : Term.fvSet s₁ = ctxVarSet Γ₁ := h₁.fvSet_eq_ctxVarSet
    have hfv23 : Term.fvSet (.pair s₂ s₃) = ctxVarSet (Γ₂ ++ Γ₃) :=
      (HasType.pair h₂ h₃ hv23).fvSet_eq_ctxVarSet
    rw [Term.subst_mkLetPair hca hea
      (by rw [hfv1, mem_ctxVarSet_iff]; exact hnot1 c (by omega))
      (by rw [hfv1, mem_ctxVarSet_iff]; exact hnot1 e (by omega))]
    rw [Term.subst_mkLetPair hcb heb
      (by rw [hfv23, mem_ctxVarSet_iff]; exact hnot23 c (by omega))
      (by rw [hfv23, mem_ctxVarSet_iff]; exact hnot23 e (by omega))]
    simp only [Term.subst_pair, Term.subst_fvar, ↓reduceIte, hca, hea, hba, hcb, heb]
    congr 1; congr 1; congr 1
    exact Term.subst_eq_of_notMem (by rw [hfv1, mem_ctxVarSet_iff]; exact hnot1 b (by omega))
  rw [hsub1] at hb1
  have hb2 : DefEq chip (Γ₁ ++ (Γ₂ ++ Γ₃))
      (Term.mkLetPair c e (.pair s₂ s₃) (.pair (.pair s₁ (.fvar c)) (.fvar e)))
      (.pair (.pair s₁ s₂) s₃) (.tensor (.tensor A B) C) := by
    have hty_ce : HasType chip ((c, 0, B) :: (e, 0, C) :: Γ₁)
        (.pair (.pair s₁ (.fvar c)) (.fvar e)) (.tensor (.tensor A B) C) := by
      have hv_c : CtxValid (Γ₁ ++ [(c, 0, B)]) := by
        have hvc : CtxValid ((c, 0, B) :: Γ₁) :=
          ctxValid_cons_iff.mpr ⟨hnot1 c (by omega), h₁.ctxValid⟩
        exact ctxValid_of_perm (List.perm_append_comm (l₁ := [(c, 0, B)]) (l₂ := Γ₁)) hvc
      have hv_ce : CtxValid ((Γ₁ ++ [(c, 0, B)]) ++ [(e, 0, C)]) := by
        have hve : CtxValid ((e, 0, C) :: (Γ₁ ++ [(c, 0, B)])) := by
          refine ctxValid_cons_iff.mpr ⟨?_, hv_c⟩
          simp only [ctxVars_append, ctxVars_cons, ctxVars_nil, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨hnot1 e (by omega), hec⟩
        exact ctxValid_of_perm (List.perm_append_comm (l₁ := [(e, 0, C)])) hve
      have hp := HasType.pair (HasType.pair h₁ (HasType.var c B) hv_c) (HasType.var e C) hv_ce
      have hperm : ((Γ₁ ++ [(c, 0, B)]) ++ [(e, 0, C)]).Perm ((c, 0, B) :: (e, 0, C) :: Γ₁) := by
        rw [List.append_assoc]
        exact List.perm_append_comm
      exact hp.perm hperm
    have hperm_ctx : (Γ₂ ++ Γ₃ ++ Γ₁).Perm (Γ₁ ++ (Γ₂ ++ Γ₃)) := List.perm_append_comm
    have h0 := (defEq_beta_pair0 (Θ := Γ₁) c e hce (hnot2 e (by omega)) h₂ h₃ hty_ce
      (ctxValid_of_perm hperm_ctx.symm hv)).perm hperm_ctx
    have hsub2 : Term.subst (Term.subst (.pair (.pair s₁ (.fvar c)) (.fvar e)) c s₂) e s₃ =
        .pair (.pair s₁ s₂) s₃ := by
      simp only [Term.subst_pair, Term.subst_fvar, ↓reduceIte, hec]
      congr 1; congr 1
      · rw [Term.subst_eq_of_notMem (x := c)
              (by rw [h₁.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]; exact hnot1 c (by omega)),
            Term.subst_eq_of_notMem (x := e)
              (by rw [h₁.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]; exact hnot1 e (by omega))]
      · exact Term.subst_eq_of_notMem
          (by rw [h₂.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]; exact hnot2 e (by omega))
    rwa [hsub2] at h0
  have hb1' : DefEq chip (Γ₁ ++ (Γ₂ ++ Γ₃))
      (Term.mkLetPair a b (.pair s₁ (.pair s₂ s₃))
        (Term.mkLetPair c e (.fvar b) (.pair (.pair (.fvar a) (.fvar c)) (.fvar e))))
      (Term.mkLetPair c e (.pair s₂ s₃) (.pair (.pair s₁ (.fvar c)) (.fvar e)))
      (.tensor (.tensor A B) C) := by simpa using hb1
  exact hb1'.trans hb2

private lemma subst_mkLetPair_pair {Γ Δ : Ctx chip} {A B : Ty chip} {s t body : Term chip}
    {a b : Var} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : a ∉ ctxVars (Γ ++ Δ)) (hb : b ∉ ctxVars (Γ ++ Δ))
    (hs : HasType chip Γ s A) (ht : HasType chip Δ t B) (hv : CtxValid (Γ ++ Δ)) :
    Term.subst (Term.mkLetPair a b (.fvar 0) body) 0 (.pair s t) =
      Term.mkLetPair a b (.pair s t) (Term.subst body 0 (.pair s t)) := by
  have hfv : Term.fvSet (.pair s t) = ctxVarSet (Γ ++ Δ) :=
    (HasType.pair hs ht hv).fvSet_eq_ctxVarSet
  rw [Term.subst_mkLetPair ha0 hb0
    (by rw [hfv, mem_ctxVarSet_iff]; exact ha)
    (by rw [hfv, mem_ctxVarSet_iff]; exact hb)]
  simp

lemma leftUnitorHom {Γ Δ : Ctx chip} {A : Ty chip} {s t : Term chip}
    (hs : HasType chip Γ s .unit) (ht : HasType chip Δ t A) (hv : CtxValid (Γ ++ Δ)) :
    MorphEval (Γ := Γ ++ Δ) (λ_ A).hom (.pair s t) (.letUnit s t) := by
  refine of_mk (HasType.pair hs ht hv) (hasType_syntaxLeftUnitorHomTerm A) ?_
  obtain ⟨a, b, ha0, hb0, hab, ha_not, hb_not, hbΓ⟩ := freshVar_ctx_pair_spec Γ Δ
  have hba : (b : Var) ≠ a := hab.symm
  rw [syntaxLeftUnitorHomTerm_alpha a b hab,
    subst_mkLetPair_pair ha0 hb0 ha_not hb_not hs ht hv]
  simp only [Term.subst_letUnit, Term.subst_fvar, ha0, hb0, ↓reduceIte]
  have h0 := defEq_beta_pair0 (Θ := []) a b hab hbΓ hs ht
    (hasType_letUnit0 (HasType.var a .unit) (HasType.var b A) (by simp [ctxValid_cons_iff, hab]))
    (by simpa using hv)
  have hsub : Term.subst (Term.subst (.letUnit (.fvar a) (.fvar b)) a s) b t = .letUnit s t := by
    simp only [Term.subst_letUnit, Term.subst_fvar, hba, ↓reduceIte]
    congr 1
    exact Term.subst_eq_of_notMem (by rw [hs.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]; exact hbΓ)
  rw [hsub] at h0; simpa using h0

lemma leftUnitorInv {Γ : Ctx chip} {A : Ty chip} {s : Term chip}
    (hs : HasType chip Γ s A) :
    MorphEval (Γ := Γ) (λ_ A).inv s (.pair .unit s) :=
  of_mk hs (hasType_syntaxLeftUnitorInvTerm A)
    (by simpa [syntaxLeftUnitorInvTerm_eq] using
      DefEq.refl (HasType.pair HasType.unit hs (by simpa using hs.ctxValid)))

lemma rightUnitorHom {Γ Δ : Ctx chip} {A : Ty chip} {s t : Term chip}
    (hs : HasType chip Γ s A) (ht : HasType chip Δ t .unit) (hv : CtxValid (Γ ++ Δ)) :
    MorphEval (Γ := Γ ++ Δ) (ρ_ A).hom (.pair s t) (.letUnit t s) := by
  refine of_mk (HasType.pair hs ht hv) (hasType_syntaxRightUnitorHomTerm A) ?_
  obtain ⟨a, b, ha0, hb0, hab, ha_not, hb_not, hbΓ⟩ := freshVar_ctx_pair_spec Γ Δ
  have hba : (b : Var) ≠ a := hab.symm
  rw [syntaxRightUnitorHomTerm_alpha a b hab,
    subst_mkLetPair_pair ha0 hb0 ha_not hb_not hs ht hv]
  simp only [Term.subst_letUnit, Term.subst_fvar, ha0, hb0, ↓reduceIte]
  have h0 := defEq_beta_pair0 (Θ := []) a b hab hbΓ hs ht
    ((hasType_letUnit0 (HasType.var b .unit) (HasType.var a A)
      (by simp [ctxValid_cons_iff, hba])).perm (perm_swap2 _ _)) (by simpa using hv)
  have hsub : Term.subst (Term.subst (.letUnit (.fvar b) (.fvar a)) a s) b t = .letUnit t s := by
    simp only [Term.subst_letUnit, Term.subst_fvar, hba, ↓reduceIte]
    congr 1
    exact Term.subst_eq_of_notMem (by rw [hs.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]; exact hbΓ)
  rw [hsub] at h0; simpa using h0

lemma rightUnitorInv {Γ : Ctx chip} {A : Ty chip} {s : Term chip}
    (hs : HasType chip Γ s A) :
    MorphEval (Γ := Γ) (ρ_ A).inv s (.pair s .unit) :=
  of_mk hs (hasType_syntaxRightUnitorInvTerm A)
    (by simpa [syntaxRightUnitorInvTerm_eq] using
      DefEq.refl (HasType.pair hs HasType.unit (by simpa using hs.ctxValid)))

lemma braidingHom {Γ Δ : Ctx chip} {A B : Ty chip} {s t : Term chip}
    (hs : HasType chip Γ s A) (ht : HasType chip Δ t B) (hv : CtxValid (Γ ++ Δ)) :
    MorphEval (Γ := Γ ++ Δ) (β_ A B).hom (.pair s t) (.pair t s) := by
  refine of_mk (HasType.pair hs ht hv) (hasType_syntaxBraidingTerm A B) ?_
  obtain ⟨a, b, ha0, hb0, hab, ha_not, hb_not, hbΓ⟩ := freshVar_ctx_pair_spec Γ Δ
  have hba : (b : Var) ≠ a := hab.symm
  rw [syntaxBraidingTerm_alpha a b hab,
    subst_mkLetPair_pair ha0 hb0 ha_not hb_not hs ht hv]
  simp only [Term.subst_pair, Term.subst_fvar, ha0, hb0, ↓reduceIte]
  have h0 := defEq_beta_pair0 (Θ := []) a b hab hbΓ hs ht
    ((HasType.pair (HasType.var b B) (HasType.var a A)
      (by simp [ctxValid_cons_iff, hba])).perm (perm_swap2 _ _)) (by simpa using hv)
  have hsub : Term.subst (Term.subst (.pair (.fvar b) (.fvar a)) a s) b t = .pair t s := by
    simp only [Term.subst_pair, Term.subst_fvar, hba, ↓reduceIte]
    congr 1
    exact Term.subst_eq_of_notMem (by rw [hs.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]; exact hbΓ)
  rw [hsub] at h0; simpa using h0

lemma actEpsHom {Γ : Ctx chip} (d : ℤ) {s : Term chip} (hs : HasType chip Γ s .unit) :
    MorphEval (Γ := Γ) (Functor.LaxMonoidal.ε (syntaxAct chip d)) s (.letUnit s (.box d .unit)) :=
  of_mk hs (hasType_syntaxActEpsHomTerm d) (by
    simpa [syntaxActEpsHomTerm_eq] using
      DefEq.refl (HasType.letUnit 0 hs (HasType.box d HasType.unit) (by simpa using hs.ctxValid)))

lemma actEpsInv {Γ : Ctx chip} (d : ℤ) {s : Term chip} (hs : HasType chip Γ s .unit) :
    MorphEval (Γ := shiftCtx d Γ) (Functor.OplaxMonoidal.η (syntaxAct chip d))
      (.box d s) (.letUnit s .unit) := by
  refine of_mk (HasType.box d hs) (hasType_syntaxActEpsInvTerm d) ?_
  obtain ⟨a, hgt, ha0, _, _⟩ := freshVar_ctx_spec Γ
  have haΓ : a ∉ ctxVars Γ := fun h ↦ Nat.lt_irrefl a (hgt a h)
  have ha_eq :
      syntaxActEpsInvTerm chip d = Term.mkLetBox d a (.fvar 0) (.letUnit (.fvar a) .unit) := by
    simp [syntaxActEpsInvTerm_eq, Term.mkLetBox_eq]
  rw [ha_eq, Term.subst_mkLetBox ha0
    (by simp [hs.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff, haΓ])]
  simp only [Term.subst_letUnit, Term.subst_fvar, Term.subst_unit, ha0, ↓reduceIte]
  have h0 := DefEq.beta_box d d a hs (hasType_letUnit_d d a)
    (by simpa [ctxValid_shiftCtx_iff] using hs.ctxValid)
  simpa using h0

lemma actMuHom {Γ Δ : Ctx chip} (d : ℤ) {A B : Ty chip} {s t : Term chip}
    (hs : HasType chip Γ s A) (ht : HasType chip Δ t B) (hv : CtxValid (Γ ++ Δ)) :
    MorphEval (Γ := shiftCtx d Γ ++ shiftCtx d Δ)
      (Functor.LaxMonoidal.μ (syntaxAct chip d) A B)
      (.pair (.box d s) (.box d t)) (.box d (.pair s t)) := by
  have hv_sh : CtxValid (shiftCtx d Γ ++ shiftCtx d Δ) := by
    rw [← shiftCtx_append, ctxValid_shiftCtx_iff]; exact hv
  refine of_mk (HasType.pair (HasType.box d hs) (HasType.box d ht) hv_sh)
    (hasType_syntaxActMuHomTerm d A B) ?_
  obtain ⟨a, hgt, ha0, hb0, hab⟩ := freshVar_ctx_spec (Γ ++ Δ)
  set b : ℕ := a + 1
  set c : ℕ := a + 2
  set e : ℕ := a + 3
  have hba : (b : Var) ≠ a := hab.symm
  have hca : (c : Var) ≠ a := Nat.ne_of_gt (by omega)
  have hea : (e : Var) ≠ a := Nat.ne_of_gt (by omega)
  have hbc : (b : Var) ≠ c := Nat.ne_of_lt (by omega)
  have hcb : (c : Var) ≠ b := hbc.symm
  have heb : (e : Var) ≠ b := Nat.ne_of_gt (by omega)
  have hce : (c : Var) ≠ e := Nat.ne_of_lt (by omega)
  have hec : (e : Var) ≠ c := hce.symm
  have hnot : ∀ k, a ≤ k → k ∉ ctxVars (Γ ++ Δ) := fun k hk h ↦ Nat.not_le_of_lt (hgt k h) hk
  have hnotΓ : ∀ k, a ≤ k → k ∉ ctxVars Γ := fun k hk h ↦
    hnot k hk (by simp only [ctxVars_append, List.mem_append]; left; exact h)
  have hnotΔ : ∀ k, a ≤ k → k ∉ ctxVars Δ := fun k hk h ↦
    hnot k hk (by simp only [ctxVars_append, List.mem_append]; right; exact h)
  rw [syntaxActMuHomTerm_alpha d a b c e hab hbc hce]
  have hfv_in : Term.fvSet (.pair (.box d s) (.box d t)) = ctxVarSet (Γ ++ Δ) := by
    simp [hs.fvSet_eq_ctxVarSet, ht.fvSet_eq_ctxVarSet]
  rw [Term.subst_mkLetPair ha0 hb0
    (by rw [hfv_in, mem_ctxVarSet_iff]; exact hnot a le_rfl)
    (by rw [hfv_in, mem_ctxVarSet_iff]; exact hnot b (by omega))]
  have hty_ab := hasType_box_pair_mkLetBox d a b c e hab hbc hce A B
  rw [subst_ctx2_zero_eq ha0 hb0 hty_ab]; simp only [Term.subst_fvar, ↓reduceIte]
  have hb1 : DefEq chip (shiftCtx d Γ ++ shiftCtx d Δ)
      (Term.mkLetPair a b (.pair (.box d s) (.box d t))
        (Term.mkLetBox d c (.fvar a)
          (Term.mkLetBox d e (.fvar b) (.box d (.pair (.fvar c) (.fvar e))))))
      (Term.mkLetBox d c (.box d s)
        (Term.mkLetBox d e (.box d t) (.box d (.pair (.fvar c) (.fvar e)))))
      (.box d (.tensor A B)) := by
    have h0 := defEq_beta_pair0 (Θ := []) a b hab
      (by rw [ctxVars_shiftCtx]; exact hnotΓ b (by omega))
      (HasType.box d hs) (HasType.box d ht) hty_ab (by simpa using hv_sh)
    have hsub1 : Term.subst (Term.subst
          (Term.mkLetBox d c (.fvar a) (Term.mkLetBox d e (.fvar b)
            (.box d (.pair (.fvar c) (.fvar e))))) a (.box d s)) b (.box d t) =
        Term.mkLetBox d c (.box d s) (Term.mkLetBox d e (.box d t)
          (.box d (.pair (.fvar c) (.fvar e)))) := by
      have hfvs : Term.fvSet (.box d s) = ctxVarSet Γ := by
        simp [hs.fvSet_eq_ctxVarSet]
      have hfvt : Term.fvSet (.box d t) = ctxVarSet Δ := by
        simp [ht.fvSet_eq_ctxVarSet]
      rw [Term.subst_mkLetBox hca (by rw [hfvs, mem_ctxVarSet_iff]; exact hnotΓ c (by omega))]
      rw [Term.subst_mkLetBox hea (by rw [hfvs, mem_ctxVarSet_iff]; exact hnotΓ e (by omega))]
      rw [Term.subst_mkLetBox hcb (by rw [hfvt, mem_ctxVarSet_iff]; exact hnotΔ c (by omega))]
      rw [Term.subst_mkLetBox heb (by rw [hfvt, mem_ctxVarSet_iff]; exact hnotΔ e (by omega))]
      simp only [Term.subst_box, Term.subst_pair, Term.subst_fvar, ↓reduceIte,
        hba, hca, hea, hcb, heb]
      congr 1
      exact Term.subst_eq_of_notMem (by rw [hfvs, mem_ctxVarSet_iff]; exact hnotΓ b (by omega))
    simpa [hsub1] using h0
  have hb2 : DefEq chip (shiftCtx d Γ ++ shiftCtx d Δ)
      (Term.mkLetBox d c (.box d s)
        (Term.mkLetBox d e (.box d t) (.box d (.pair (.fvar c) (.fvar e)))))
      (Term.mkLetBox d e (.box d t) (.box d (.pair s (.fvar e)))) (.box d (.tensor A B)) := by
    have hty_e : HasType chip ((c, d, A) :: shiftCtx d Δ)
        (Term.mkLetBox d e (.box d t) (.box d (.pair (.fvar c) (.fvar e))))
        (.box d (.tensor A B)) := by
      have hv_e : CtxValid (shiftCtx d Δ ++ [(c, d, A)]) := by
        have hvc : CtxValid ((c, d, A) :: shiftCtx d Δ) :=
          ctxValid_cons_iff.mpr ⟨by rw [ctxVars_shiftCtx]; exact hnotΔ c (by omega),
            (ctxValid_append_iff.mp hv_sh).2.1⟩
        exact ctxValid_of_perm (List.perm_append_comm (l₁ := [(c, d, A)])) hvc
      have h0 := hasType_mkLetBox_same d (HasType.box d ht)
        ((hasType_box_pair d c e hce A B).perm (perm_swap2 _ _)) hv_e
      exact h0.perm List.perm_append_comm
    have h0 := DefEq.beta_box d d c hs hty_e hv_sh
    have hsub2 : Term.subst (Term.mkLetBox d e (.box d t) (.box d (.pair (.fvar c) (.fvar e))))
        c s = Term.mkLetBox d e (.box d t) (.box d (.pair s (.fvar e))) := by
      rw [Term.subst_mkLetBox hec
        (by rw [hs.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]; exact hnotΓ e (by omega))]
      simp only [Term.subst_box, Term.subst_pair, Term.subst_fvar, ↓reduceIte, hec]
      congr 1; congr 1
      exact Term.subst_eq_of_notMem
        (by rw [ht.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]; exact hnotΔ c (by omega))
    simpa [hsub2] using h0
  have hb3 : DefEq chip (shiftCtx d Γ ++ shiftCtx d Δ)
      (Term.mkLetBox d e (.box d t) (.box d (.pair s (.fvar e))))
      (.box d (.pair s t)) (.box d (.tensor A B)) := by
    have hty_b : HasType chip ((e, d, B) :: shiftCtx d Γ)
        (.box d (.pair s (.fvar e))) (.box d (.tensor A B)) := by
      have hv_ge : CtxValid (Γ ++ [(e, 0, B)]) := by
        have hve : CtxValid ((e, 0, B) :: Γ) :=
          ctxValid_cons_iff.mpr ⟨hnotΓ e (by omega), hs.ctxValid⟩
        exact ctxValid_of_perm (List.perm_append_comm (l₁ := [(e, 0, B)])) hve
      have h0 := HasType.box d (HasType.pair hs (HasType.var e B) hv_ge)
      rw [shiftCtx_append] at h0
      simp [add_zero] at h0
      exact h0.perm List.perm_append_comm
    have h0 := DefEq.beta_box d d e ht hty_b (ctxValid_of_perm List.perm_append_comm hv_sh)
    have hsub3 : Term.subst (.box d (.pair s (.fvar e))) e t = .box d (.pair s t) := by
      simp only [Term.subst_box, Term.subst_pair, Term.subst_fvar, ↓reduceIte]
      congr 1; congr 1
      exact Term.subst_eq_of_notMem
        (by rw [hs.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]; exact hnotΓ e (by omega))
    simpa [hsub3] using h0.perm List.perm_append_comm
  exact hb1.trans (hb2.trans hb3)

lemma actMuInv {Γ : Ctx chip} (d : ℤ) {A B : Ty chip} {s : Term chip}
    (hs : HasType chip Γ s (.tensor A B)) {x y : Var} (hxy : x ≠ y)
    (hx : x ∉ ctxVars Γ) (hy : y ∉ ctxVars Γ) :
    MorphEval (Γ := shiftCtx d Γ)
      (Functor.OplaxMonoidal.δ (syntaxAct chip d) A B)
      (.box d s) (Term.mkLetPair x y s (.pair (.box d (.fvar x)) (.box d (.fvar y)))) := by
  refine of_mk (HasType.box d hs) (hasType_syntaxActMuInvTerm d A B) ?_
  set a : ℕ := freshVar (ctxVarSet Γ ∪ {0, x, y})
  have hgt : ∀ w ∈ ctxVars Γ, w < a := fun w hw ↦
    lt_freshVar_of_mem (Finset.mem_union_left _ (mem_ctxVarSet_iff.mpr hw))
  have h0_lt : 0 < a := lt_freshVar_of_mem (by simp)
  have hx_lt : (x : ℕ) < a := lt_freshVar_of_mem (by simp)
  have hy_lt : (y : ℕ) < a := lt_freshVar_of_mem (by simp)
  have ha0 : (a : Var) ≠ 0 := Nat.ne_of_gt h0_lt
  have hxa : x ≠ (a : Var) := Nat.ne_of_lt hx_lt
  have hya : y ≠ (a : Var) := Nat.ne_of_lt hy_lt
  rw [syntaxActMuInvTerm_alpha d a x y hxy,
    Term.subst_mkLetBox ha0
      (by simp only [Term.fvSet_box, hs.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          exact fun h ↦ Nat.lt_irrefl a (hgt a h))]
  have hty_a := hasType_mkLetPair_box d a x y hxy A B
  rw [subst_ctx1_zero_eq ha0 hty_a]; simp only [Term.subst_fvar, ↓reduceIte]
  have h0 := DefEq.beta_box d d a hs hty_a (by simpa [ctxValid_shiftCtx_iff] using hs.ctxValid)
  have hsub : Term.subst
      (Term.mkLetPair x y (.fvar a) (.pair (.box d (.fvar x)) (.box d (.fvar y)))) a s =
      Term.mkLetPair x y s (.pair (.box d (.fvar x)) (.box d (.fvar y))) := by
    rw [Term.subst_mkLetPair hxa hya
      (by rw [hs.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]; exact hx)
      (by rw [hs.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]; exact hy)]
    simp [hxa, hya]
  simpa [hsub] using h0

lemma actUnitHom {Γ : Ctx chip} {A : Ty chip} {s : Term chip}
    (hs : HasType chip Γ s A) :
    MorphEval (Γ := Γ) ((syntaxModel chip).actUnit.hom.app A) s (.box 0 s) :=
  of_mk hs (hasType_syntaxActUnitHomTerm A)
    (by simpa [syntaxActUnitHomTerm_eq, shiftCtx_zero] using DefEq.refl (HasType.box 0 hs))

lemma actUnitInv {Γ : Ctx chip} {A : Ty chip} {s : Term chip}
    (hs : HasType chip Γ s A) :
    MorphEval (Γ := Γ) ((syntaxModel chip).actUnit.inv.app A) (.box 0 s) s := by
  refine of_mk (by simpa [shiftCtx_zero] using HasType.box 0 hs)
    (hasType_syntaxActUnitInvTerm A) ?_
  obtain ⟨a, hgt, ha0, _, _⟩ := freshVar_ctx_spec Γ
  have haΓ : a ∉ ctxVars Γ := fun h ↦ Nat.lt_irrefl a (hgt a h)
  have ha_eq : syntaxActUnitInvTerm chip = Term.mkLetBox 0 a (.fvar 0) (.fvar a) := by
    simp [syntaxActUnitInvTerm_eq, Term.mkLetBox_eq]
  rw [ha_eq, Term.subst_mkLetBox ha0
    (by simp [hs.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff, haΓ])]
  simp only [Term.subst_fvar, ha0, ↓reduceIte]
  have h0 := DefEq.beta_box 0 0 a hs (HasType.var a A)
    (by simpa [shiftCtx_zero] using hs.ctxValid)
  simpa [shiftCtx_zero] using h0

lemma actMulHom {Γ : Ctx chip} (c d : ℤ) {A : Ty chip} {s : Term chip}
    (hs : HasType chip Γ s A) :
    MorphEval (Γ := shiftCtx c (shiftCtx d Γ))
      (((syntaxModel chip).actMul c d).hom.app A) (.box c (.box d s)) (.box (c + d) s) := by
  refine of_mk (HasType.box c (HasType.box d hs)) (hasType_syntaxActMulHomTerm c d A) ?_
  set a : ℕ := freshVar (ctxVarSet Γ ∪ {0})
  set b : ℕ := a + 1
  have h0_lt : 0 < a := lt_freshVar_of_mem (by simp)
  have ha0 : (a : Var) ≠ 0 := Nat.ne_of_gt h0_lt
  have hba : (b : Var) ≠ a := Nat.ne_of_gt (Nat.lt_succ_self a)
  have haΓ : a ∉ ctxVars Γ := fun h ↦
    Nat.lt_irrefl a (lt_freshVar_of_mem (Finset.mem_union_left _ (mem_ctxVarSet_iff.mpr h)))
  have hbΓ : b ∉ ctxVars Γ := fun h ↦
    Nat.lt_irrefl b (Nat.lt_trans
      (lt_freshVar_of_mem (Finset.mem_union_left _ (mem_ctxVarSet_iff.mpr h)))
      (Nat.lt_succ_self a))
  rw [syntaxActMulHomTerm_alpha c d a b,
    Term.subst_mkLetBox ha0
      (by simp [hs.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff, haΓ])]
  have hty_a := hasType_mkLetBox_add c d a b A
  rw [subst_ctx1_zero_eq ha0 hty_a]; simp only [Term.subst_fvar, ↓reduceIte]
  have hb1 : DefEq chip (shiftCtx c (shiftCtx d Γ))
      (Term.mkLetBox c a (.box c (.box d s))
        (Term.mkLetBox d b (.fvar a) (.box (c + d) (.fvar b))))
      (Term.mkLetBox d b (.box d s) (.box (c + d) (.fvar b))) (.box (c + d) A) := by
    have h0 := DefEq.beta_box c c a (HasType.box d hs) hty_a
      (by simpa [ctxValid_shiftCtx_iff] using hs.ctxValid)
    have hsub : Term.subst (Term.mkLetBox d b (.fvar a) (.box (c + d) (.fvar b))) a (.box d s) =
        Term.mkLetBox d b (.box d s) (.box (c + d) (.fvar b)) := by
      rw [Term.subst_mkLetBox hba
        (by simp [hs.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff, hbΓ])]
      simp [hba]
    simpa [hsub] using h0
  have hb2 : DefEq chip (shiftCtx c (shiftCtx d Γ))
      (Term.mkLetBox d b (.box d s) (.box (c + d) (.fvar b)))
      (.box (c + d) s) (.box (c + d) A) := by
    have h0 := DefEq.beta_box d (c + d) b hs (hasType_box_var (c + d) b A)
      (by simpa [ctxValid_shiftCtx_iff] using hs.ctxValid)
    simpa [shiftCtx_add] using h0
  exact hb1.trans hb2

lemma actMulEqHom {Γ : Ctx chip} {c d e : ℤ} (h : c + d = e) {A : Ty chip} {s : Term chip}
    (hs : HasType chip Γ s A) :
    MorphEval (Γ := shiftCtx c (shiftCtx d Γ))
      (((syntaxModel chip).actMulEq h).hom.app A) (.box c (.box d s)) (.box e s) := by
  subst h
  simpa [Model.actMulEq_rfl] using actMulHom c d hs

lemma actMulEq_letBox {Γ : Ctx chip} {c d e : ℤ} (h : c + d = e) {A : Ty chip} {s : Term chip}
    (hs : HasType chip Γ s (.box d A)) {x : Var} (hx : x ∉ ctxVars Γ) :
    MorphEval (Γ := shiftCtx c Γ)
      (((syntaxModel chip).actMulEq h).hom.app A)
      (.box c s) (Term.mkLetBox d x s (.box e (.fvar x))) := by
  subst h
  simp only [Model.actMulEq_rfl]
  refine of_mk (HasType.box c hs) (hasType_syntaxActMulHomTerm c d A) ?_
  set a : ℕ := freshVar (ctxVarSet Γ ∪ {0, x})
  have h0_lt : 0 < a := lt_freshVar_of_mem (by simp)
  have hx_lt : (x : ℕ) < a := lt_freshVar_of_mem (by simp)
  have ha0 : (a : Var) ≠ 0 := Nat.ne_of_gt h0_lt
  have hxa : x ≠ (a : Var) := Nat.ne_of_lt hx_lt
  have haΓ : a ∉ ctxVars Γ := fun h ↦
    Nat.lt_irrefl a (lt_freshVar_of_mem (Finset.mem_union_left _ (mem_ctxVarSet_iff.mpr h)))
  rw [syntaxActMulHomTerm_alpha c d a x,
    Term.subst_mkLetBox ha0
      (by simp [hs.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff, haΓ])]
  have hty_a := hasType_mkLetBox_add c d a x A
  rw [subst_ctx1_zero_eq ha0 hty_a]; simp only [Term.subst_fvar, ↓reduceIte]
  have h0 := DefEq.beta_box c c a hs hty_a (by simpa [ctxValid_shiftCtx_iff] using hs.ctxValid)
  have hsub : Term.subst (Term.mkLetBox d x (.fvar a) (.box (c + d) (.fvar x))) a s =
      Term.mkLetBox d x s (.box (c + d) (.fvar x)) := by
    rw [Term.subst_mkLetBox hxa
      (by rw [hs.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]; exact hx)]
    simp [hxa]
  simpa [hsub] using h0

lemma actMulInv {Γ : Ctx chip} (c d : ℤ) {A : Ty chip} {s : Term chip}
    (hs : HasType chip Γ s A) :
    MorphEval (Γ := shiftCtx (c + d) Γ)
      (((syntaxModel chip).actMul c d).inv.app A) (.box (c + d) s) (.box c (.box d s)) := by
  refine of_mk (HasType.box (c + d) hs) (hasType_syntaxActMulInvTerm c d A) ?_
  obtain ⟨a, hgt, ha0, _, _⟩ := freshVar_ctx_spec Γ
  have haΓ : a ∉ ctxVars Γ := fun h ↦ Nat.lt_irrefl a (hgt a h)
  rw [syntaxActMulInvTerm_alpha c d a,
    Term.subst_mkLetBox ha0
      (by simp [hs.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff, haΓ])]
  simp only [Term.subst_box, Term.subst_fvar, ha0, ↓reduceIte]
  have h0 := DefEq.beta_box (c + d) (c + d) a hs (hasType_box_box_var c d a A)
    (by simpa [ctxValid_shiftCtx_iff] using hs.ctxValid)
  simpa using h0

end MorphEval

end Papers.arxiv_2510_03130
