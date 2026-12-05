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

public import Papers.arxiv_2510_03130.WrapCtx
public import Papers.arxiv_2510_03130.Soundness
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Proposition 12: "The Syntax Interprets Itself" (`main.tex:540-557`)

This module proves Proposition 12 (`main.tex:540-557`): interpreting any well-typed PSTT derivation
in the syntactic model `syntaxModel chip` recovers the syntactic term itself, wrapped in the
canonical context-unpacking combinator `wrapCtx` (`WrapCtx.lean`).

Via `MorphEval` (`MorphEval.lean`), we evaluate every context isomorphism (`interpCtxAppendIso`,
`ctxShiftIso`, `ctxPermIso`, `ctxConcatIso`, `tensorObjFnIso`), native gate morphism
(`syntaxGateHom`), and typing derivation (`morphEval_interpDeriv`), yielding both Proposition 12
(`syntax_interprets_itself_ctx`, `syntax_interprets_itself`) and the injectivity theorem
`defEq_of_interp_syntaxModel_eq` needed for Completeness (Corollary 14).

## Main definitions

- `packTupleFn`: right-associated tuple packing matching `tensorObjFn`.

## Main results

- `morphEval_interpDeriv`: every derivation evaluates on `packCtx Γ` to its own term.
- `syntax_interprets_itself_ctx`: generalized Proposition 12 (`main.tex:549-555`).
- `syntax_interprets_itself`: Proposition 12 (`main.tex:540-543`).
- `defEq_of_interp_syntaxModel_eq`: equality in `syntaxModel chip` implies judgemental equality.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u

variable {chip : QuantumChip.{u}}

attribute [local instance] syntaxCat syntaxMon syntaxSym syntaxActMon syntaxActBraided

/-! ### Single-variable commuting-substitution helpers -/

private lemma subst_letUnit_single {Γ Δ : Ctx chip} {s t u : Term chip} {A B : Ty chip}
    (d : ℤ) (hs : HasType chip Γ s .unit) (ht : HasType chip Δ t A)
    (hu : HasType chip [(0, 0, A)] u B) (hv : CtxValid (shiftCtx d Γ ++ Δ)) :
    DefEq chip (shiftCtx d Γ ++ Δ)
      (Term.subst u 0 (.letUnit s t)) (.letUnit s (Term.subst u 0 t)) B := by
  have h0 := DefEq.subst_letUnit (Θ := []) d 0 hs ht hu
    (by simpa [shiftCtx_zero, add_zero] using hv)
  simpa [shiftCtx_zero, add_zero] using h0

private lemma subst_letPair_single {Γ Δ : Ctx chip} {s t u : Term chip} {A B C D : Ty chip}
    {x y : Var} (d : ℤ) (hxy : x ≠ y) (hs : HasType chip Γ s (.tensor A B))
    (ht : HasType chip ((x, d, A) :: (y, d, B) :: Δ) t C) (hu : HasType chip [(0, 0, C)] u D)
    (hv : CtxValid (shiftCtx d Γ ++ Δ)) :
    DefEq chip (shiftCtx d Γ ++ Δ)
      (Term.subst u 0 (Term.mkLetPair x y s t))
      (Term.mkLetPair x y s (Term.subst u 0 t)) D := by
  have h0 := DefEq.subst_letPair (Θ := []) d 0 hxy hs ht hu (by simp) (by simp)
    (by simpa [shiftCtx_zero, add_zero] using hv)
  simpa [shiftCtx_zero, add_zero] using h0

private lemma subst_letBox_single {Γ Δ : Ctx chip} {s t u : Term chip} {A B C : Ty chip}
    {x : Var} (d e : ℤ) (hs : HasType chip Γ s (.box d A))
    (ht : HasType chip ((x, e, A) :: Δ) t B) (hu : HasType chip [(0, 0, B)] u C)
    (hv : CtxValid (shiftCtx (e - d) Γ ++ Δ)) :
    DefEq chip (shiftCtx (e - d) Γ ++ Δ)
      (Term.subst u 0 (Term.mkLetBox d x s t))
      (Term.mkLetBox d x s (Term.subst u 0 t)) C := by
  have h0 := DefEq.subst_letBox (Θ := []) d e 0 hs ht hu (by simp)
    (by simpa [shiftCtx_zero, add_zero] using hv)
  simpa [shiftCtx_zero, add_zero] using h0

/-! ### `MorphEval` for context isomorphisms and gates -/

namespace MorphEval

lemma interpCtxAppendIso_eval : ∀ (Γ Δ : Ctx chip), CtxValid (Γ ++ Δ) →
    MorphEval (Γ := Γ ++ Δ) (interpCtxAppendIso (syntaxModel chip) Γ Δ).hom
      (packCtx (Γ ++ Δ)) (.pair (packCtx Γ) (packCtx Δ))
  | [], Δ, hv => by
    rw [interpCtxAppendIso_nil_hom]
    exact leftUnitorInv (hasType_packCtx hv)
  | (x, d, A) :: Γ, Δ, hv => by
    rw [interpCtxAppendIso_cons_hom]
    have hv' : CtxValid (Γ ++ Δ) := (ctxValid_cons_iff.mp hv).2
    have hx : HasType chip [(x, d, A)] (.box d (.fvar x))
        (interpEntry (syntaxModel chip) (x, d, A)) := by
      rw [interpEntry_syntaxModel]; exact hasType_box_var d x A
    have h1 := whiskerLeft hx (interpCtxAppendIso_eval Γ Δ hv') hv
    have hvΓ : CtxValid Γ := (ctxValid_append_iff.mp hv').1
    have hvΔ : CtxValid Δ := (ctxValid_append_iff.mp hv').2.1
    have h2 := assocInv hx (hasType_packCtx hvΓ) (hasType_packCtx hvΔ) hv
    exact comp_cat h1 h2

lemma ctxShiftIso_eval : ∀ (d : ℤ) (Γ : Ctx chip), CtxValid Γ →
    MorphEval (Γ := shiftCtx d Γ) (ctxShiftIso (syntaxModel chip) d Γ).hom
      (packCtx (shiftCtx d Γ)) (.box d (packCtx Γ))
  | d, [], _ => by
    rw [ctxShiftIso_nil_hom]
    exact (actEpsHom d HasType.unit).defEq_right (DefEq.beta_unit (HasType.box d HasType.unit))
  | d, (x, c, A) :: Γ, hv => by
    rw [ctxShiftIso_cons_hom]
    have hv' := ctxValid_cons_iff.mp hv
    have hmul : MorphEval (Γ := [(x, d + c, A)])
        (((syntaxModel chip).actMul d c).inv.app (interpTy (syntaxModel chip) A))
        (.box (d + c) (.fvar x)) (.box d (.box c (.fvar x))) := by
      have hctx : shiftCtx (d + c) [(x, 0, A)] = [(x, d + c, A)] := by simp
      have h0 : MorphEval (Γ := [(x, d + c, A)])
          (((syntaxModel chip).actMul d c).inv.app A)
          (.box (d + c) (.fvar x)) (.box d (.box c (.fvar x))) :=
        hctx ▸ actMulInv d c (HasType.var x A)
      have hA := interpTy_syntaxModel A
      generalize interpTy (syntaxModel chip) A = A' at hA ⊢
      cases hA
      exact h0
    have hsh : CtxValid (shiftCtx d ((x, c, A) :: Γ)) := by
      rw [ctxValid_shiftCtx_iff]; exact hv
    have h1 := tensorHom_cat hmul (ctxShiftIso_eval d Γ hv'.2) hsh
    have hx : HasType chip [(x, c, A)] (.box c (.fvar x))
        (interpEntry (syntaxModel chip) (x, c, A)) := by
      rw [interpEntry_syntaxModel]; exact hasType_box_var c x A
    have h2 : MorphEval (Γ := shiftCtx d [(x, c, A)] ++ shiftCtx d Γ)
        (Functor.LaxMonoidal.μ (syntaxAct chip d)
          (interpEntry (syntaxModel chip) (x, c, A)) (interpCtx (syntaxModel chip) Γ))
        (.pair (.box d (.box c (.fvar x))) (.box d (packCtx Γ)))
        (.box d (.pair (.box c (.fvar x)) (packCtx Γ))) :=
      actMuHom d hx (hasType_packCtx hv'.2) hv
    exact comp_cat h1 h2

lemma swapHeadIso_eval {Γ₁ Γ₂ Γ₃ : Ctx chip} {A B C : Ty chip} {s₁ s₂ s₃ : Term chip}
    (h₁ : HasType chip Γ₁ s₁ A) (h₂ : HasType chip Γ₂ s₂ B) (h₃ : HasType chip Γ₃ s₃ C)
    (hv : CtxValid (Γ₁ ++ (Γ₂ ++ Γ₃))) :
    MorphEval (Γ := Γ₁ ++ (Γ₂ ++ Γ₃)) (swapHeadIso A B C).hom
      (.pair s₁ (.pair s₂ s₃)) (.pair s₂ (.pair s₁ s₃)) := by
  rw [swapHeadIso_hom_def]
  have hv' : CtxValid (Γ₁ ++ Γ₂ ++ Γ₃) := by simpa [List.append_assoc] using hv
  have hv12 : CtxValid (Γ₁ ++ Γ₂) := (ctxValid_append_iff.mp hv').1
  have h1 := assocInv h₁ h₂ h₃ hv
  have h2 := whiskerRight (braidingHom h₁ h₂ hv12) h₃ hv'
  have hperm : (Γ₁ ++ Γ₂ ++ Γ₃).Perm (Γ₂ ++ Γ₁ ++ Γ₃) :=
    (List.perm_append_comm (l₁ := Γ₁) (l₂ := Γ₂)).append_right Γ₃
  have h3 := (assocHom h₂ h₁ h₃ (ctxValid_of_perm hperm hv')).perm hperm.symm
  exact comp_cat h1 (comp_cat (by simpa [List.append_assoc] using h2)
    (by simpa [List.append_assoc] using h3))

lemma ctxPermIso_swap_eval : ∀ (Γ₁ : Ctx chip) {x y : Var} {d e : ℤ} {A B : Ty chip}
    (Γ₂ : Ctx chip), CtxValid (Γ₁ ++ (y, e, B) :: (x, d, A) :: Γ₂) →
    MorphEval (Γ := Γ₁ ++ (y, e, B) :: (x, d, A) :: Γ₂)
      (ctxPermIso (syntaxModel chip)
        ((List.Perm.swap (x, d, A) (y, e, B) Γ₂).append_left Γ₁)).hom
      (packCtx (Γ₁ ++ (y, e, B) :: (x, d, A) :: Γ₂))
      (packCtx (Γ₁ ++ (x, d, A) :: (y, e, B) :: Γ₂))
  | [], x, y, d, e, A, B, Γ₂, hv => by
    dsimp only [List.nil_append] at hv ⊢
    have hne : (y, e, B) ≠ (x, d, A) := by
      have h1 := (ctxValid_cons_iff.mp hv).1
      intro heq; apply h1
      have hxy : y = x := congrArg Prod.fst heq
      simp [hxy]
    rw [ctxPermIso_swap_head (syntaxModel chip) hne Γ₂]
    have hv1 := ctxValid_cons_iff.mp hv
    have hv2 := ctxValid_cons_iff.mp hv1.2
    have hy : HasType chip [(y, e, B)] (.box e (.fvar y))
        (interpEntry (syntaxModel chip) (y, e, B)) := by
      rw [interpEntry_syntaxModel]; exact hasType_box_var e y B
    have hx : HasType chip [(x, d, A)] (.box d (.fvar x))
        (interpEntry (syntaxModel chip) (x, d, A)) := by
      rw [interpEntry_syntaxModel]; exact hasType_box_var d x A
    exact swapHeadIso_eval hy hx (hasType_packCtx hv2.2) hv
  | (z, f, C) :: Γ₁, x, y, d, e, A, B, Γ₂, hv => by
    dsimp only [List.cons_append]
    rw [ctxPermIso_cons (syntaxModel chip) (z, f, C)]
    have hz : HasType chip [(z, f, C)] (.box f (.fvar z))
        (interpEntry (syntaxModel chip) (z, f, C)) := by
      rw [interpEntry_syntaxModel]; exact hasType_box_var f z C
    exact whiskerLeft hz (ctxPermIso_swap_eval Γ₁ Γ₂ (ctxValid_cons_iff.mp hv).2) hv

/-- Packs a `Fin n`-indexed family of terms into a right-associated nested pair matching
`tensorObjFn`. -/
@[expose] def packTupleFn : {n : ℕ} → (Fin n → Term chip) → Term chip
  | 0, _ => .unit
  | 1, ts => ts 0
  | _ + 2, ts => .pair (ts 0) (packTupleFn fun i ↦ ts i.succ)

lemma hasType_packTupleFn : ∀ {n : ℕ} (Γs : Fin n → Ctx chip) (ts : Fin n → Term chip)
    (As : Fin n → Ty chip),
    (∀ i, HasType chip (Γs i) (ts i) (As i)) →
    CtxValid (concatCtx Γs) →
    HasType chip (concatCtx Γs) (packTupleFn ts) (tensorObjFn As)
  | 0, _, _, _, _, _ => HasType.unit
  | 1, Γs, ts, As, hs, _ => by
    simpa [concatCtx, packTupleFn, tensorObjFn] using hs 0
  | _ + 2, Γs, ts, As, hs, hv => by
    rw [concatCtx_succ] at hv ⊢
    have hvTail : CtxValid (concatCtx fun i ↦ Γs i.succ) := (ctxValid_append_iff.mp hv).2.1
    exact HasType.pair (hs 0)
      (hasType_packTupleFn (fun i ↦ Γs i.succ) (fun i ↦ ts i.succ) (fun i ↦ As i.succ)
        (fun i ↦ hs i.succ) hvTail) hv

lemma ctxConcatIso_eval : ∀ {n : ℕ} (Γs : Fin n → Ctx chip), CtxValid (concatCtx Γs) →
    MorphEval (Γ := concatCtx Γs) (ctxConcatIso (syntaxModel chip) Γs).hom
      (packCtx (concatCtx Γs)) (packTupleFn fun i ↦ packCtx (Γs i))
  | 0, _, _ => by
    rw [ctxConcatIso_zero_hom]
    exact id_cat HasType.unit
  | 1, Γs, hv => by
    rw [ctxConcatIso_one_hom]
    have h1 : concatCtx Γs = Γs 0 := concatCtx_one Γs
    dsimp only [packTupleFn]
    rw [← h1]
    exact eqToHom_eval (by rw [h1]) (hasType_packCtx hv)
  | _ + 2, Γs, hv => by
    rw [ctxConcatIso_succ₂_hom]
    have heq : concatCtx Γs = Γs 0 ++ concatCtx (fun i ↦ Γs i.succ) := concatCtx_succ Γs
    have h0 := eqToHom_eval (congrArg (interpCtx (syntaxModel chip)) heq) (hasType_packCtx hv)
    have hv' : CtxValid (Γs 0 ++ concatCtx fun i ↦ Γs i.succ) := heq ▸ hv
    have hvTail : CtxValid (concatCtx fun i ↦ Γs i.succ) := (ctxValid_append_iff.mp hv').2.1
    have h1 := interpCtxAppendIso_eval (Γs 0) (concatCtx fun i ↦ Γs i.succ) hv'
    have h2 := whiskerLeft (hasType_packCtx (ctxValid_append_iff.mp hv').1)
      (ctxConcatIso_eval (fun i ↦ Γs i.succ) hvTail) hv'
    have h12 := comp_cat h1 h2
    have h12' : MorphEval (Γ := concatCtx Γs)
        ((interpCtxAppendIso (syntaxModel chip) (Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom ≫
          (interpCtx (syntaxModel chip) (Γs 0) ◁
            (ctxConcatIso (syntaxModel chip) fun i ↦ Γs i.succ).hom))
        (packCtx (concatCtx Γs))
        (.pair (packCtx (Γs 0)) (packTupleFn fun i ↦ packCtx (Γs i.succ))) := by
      rw [heq]; exact h12
    exact comp_cat h0 h12'

lemma tensorHomFn_eval : ∀ {n : ℕ} {Γs : Fin n → Ctx chip} {As Bs : Fin n → Ty chip}
    (fs : ∀ i, As i ⟶ Bs i) (ss us : Fin n → Term chip),
    (∀ i, MorphEval (Γ := Γs i) (fs i) (ss i) (us i)) →
    CtxValid (concatCtx Γs) →
    MorphEval (Γ := concatCtx Γs) (tensorHomFn fs) (packTupleFn ss) (packTupleFn us)
  | 0, _, _, _, fs, _, _, _, _ => by
    rw [tensorHomFn_zero]; exact id_cat HasType.unit
  | 1, Γs, _, _, fs, ss, us, hfs, _ => by
    rw [tensorHomFn_one]
    have h1 : concatCtx Γs = Γs 0 := concatCtx_one Γs
    simpa [h1, packTupleFn] using hfs 0
  | _ + 2, Γs, _, _, fs, ss, us, hfs, hv => by
    rw [concatCtx_succ] at hv ⊢
    rw [tensorHomFn_succ₂]
    have hvTail : CtxValid (concatCtx fun i ↦ Γs i.succ) := (ctxValid_append_iff.mp hv).2.1
    exact tensorHom_cat (hfs 0)
      (tensorHomFn_eval (fun i ↦ fs i.succ) (fun i ↦ ss i.succ) (fun i ↦ us i.succ)
        (fun i ↦ hfs i.succ) hvTail) hv

lemma tensorObjFnIso_act_inv_eval : ∀ {n : ℕ} (d : ℤ) (Γs : Fin n → Ctx chip)
    (As : Fin n → Ty chip) (ts : Fin n → Term chip),
    (∀ i, HasType chip (Γs i) (ts i) (As i)) →
    CtxValid (concatCtx fun i ↦ shiftCtx d (Γs i)) →
    MorphEval (Γ := concatCtx fun i ↦ shiftCtx d (Γs i))
      (tensorObjFnIso (syntaxAct chip d)
        (fun i : Fin n ↦ Iso.refl ((syntaxAct chip d).obj (As i)))).inv
      (packTupleFn fun i ↦ .box d (ts i)) (.box d (packTupleFn ts))
  | 0, d, _, _, _, _, _ => by
    rw [tensorObjFnIso_zero_inv]
    exact (actEpsHom d HasType.unit).defEq_right (DefEq.beta_unit (HasType.box d HasType.unit))
  | 1, d, Γs, As, ts, hts, _ => by
    rw [tensorObjFnIso_one_inv]
    have h1 : (concatCtx fun i : Fin 1 ↦ shiftCtx d (Γs i)) = shiftCtx d (Γs 0) := by
      simp [concatCtx]
    rw [h1]
    exact id_cat (HasType.box d (hts 0))
  | _ + 2, d, Γs, As, ts, hts, hv => by
    rw [concatCtx_succ] at hv ⊢
    rw [tensorObjFnIso_succ₂_inv]
    have hvTail : CtxValid (concatCtx fun i ↦ shiftCtx d (Γs i.succ)) :=
      (ctxValid_append_iff.mp hv).2.1
    have h1 : MorphEval (Γ := shiftCtx d (Γs 0) ++ concatCtx fun i ↦ shiftCtx d (Γs i.succ))
        (𝟙 (.box d (As 0)) ⊗ₘ
          (tensorObjFnIso (syntaxAct chip d)
            (fun i ↦ Iso.refl ((syntaxAct chip d).obj (As i.succ)))).inv)
        (.pair (.box d (ts 0)) (packTupleFn fun i ↦ .box d (ts i.succ)))
        (.pair (.box d (ts 0)) (.box d (packTupleFn fun i ↦ ts i.succ))) :=
      tensorHom_cat (id_cat (HasType.box d (hts 0)))
        (tensorObjFnIso_act_inv_eval d (fun i ↦ Γs i.succ) (fun i ↦ As i.succ)
          (fun i ↦ ts i.succ) (fun i ↦ hts i.succ) hvTail) hv
    have hshift : (concatCtx fun i ↦ shiftCtx d (Γs i.succ)) =
        shiftCtx d (concatCtx fun i ↦ Γs i.succ) := (shiftCtx_concatCtx d _).symm
    have hv_unshifted : CtxValid (Γs 0 ++ concatCtx fun i ↦ Γs i.succ) := by
      rw [← ctxValid_shiftCtx_iff (d := d), shiftCtx_append, ← hshift]; exact hv
    have hvTail_unsh : CtxValid (concatCtx fun i ↦ Γs i.succ) :=
      (ctxValid_append_iff.mp hv_unshifted).2.1
    have h2 := actMuHom d (hts 0)
      (hasType_packTupleFn (fun i ↦ Γs i.succ) (fun i ↦ ts i.succ) (fun i ↦ As i.succ)
        (fun i ↦ hts i.succ) hvTail_unsh) hv_unshifted
    rw [← hshift] at h2
    exact comp_cat h1 h2

private lemma closeRec_comm {k₁ k₂ : ℕ} {x₁ x₂ : Var} (h : x₁ ≠ x₂) (t : Term chip) :
    Term.closeRec k₁ x₁ (Term.closeRec k₂ x₂ t) =
      Term.closeRec k₂ x₂ (Term.closeRec k₁ x₁ t) := by
  induction t generalizing k₁ k₂ with
  | bvar _ | unit => rfl
  | fvar y =>
    simp only [Term.closeRec_fvar]
    by_cases h1 : y = x₁
    · subst h1; simp [h]
    · by_cases h2 : y = x₂
      · subst h2; simp [h.symm]
      · simp [h1, h2]
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp [ih₁, ih₂]
  | gate _ _ ih => simp only [Term.closeRec_gate]; congr 1; funext i; exact ih i
  | box _ _ ih => simp [ih]

private lemma tupleLeafVar_ge : ∀ (n : ℕ) (v : Var) (i : Fin n), v ≤ tupleLeafVar n v i
  | 0, _, i => i.elim0
  | 1, _, _ => le_rfl
  | m + 2, v, i => by
    refine Fin.cases ?_ ?_ i
    · exact Nat.le_succ v
    · intro j
      exact Nat.le_trans (Nat.le_add_right v 2) (tupleLeafVar_ge (m + 1) (v + 2) j)

private lemma tupleLeafVar_gt : ∀ (m : ℕ) (v : Var) (i : Fin (m + 2)),
    v < tupleLeafVar (m + 2) v i := by
  intro m v i
  refine Fin.cases (Nat.lt_succ_self v) (fun j ↦ ?_) i
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2))
    (tupleLeafVar_ge (m + 1) (v + 2) j)

private lemma closeRec_unpackTuple_of_lt : ∀ (n k : ℕ) (w v : Var) (body : Term chip),
    w < v →
    Term.closeRec k w (unpackTuple n v body) =
      unpackTuple n v (Term.closeRec (k + 2 * (n - 1)) w body)
  | 0, k, w, v, body, hlt => by
    simp [unpackTuple, Term.closeRec, Nat.ne_of_gt hlt]
  | 1, _, _, _, _, _ => rfl
  | m + 2, k, w, v, body, hlt => by
    have hvw : v ≠ w := Nat.ne_of_gt hlt
    have hw1 : w ≠ v + 1 := Nat.ne_of_lt (Nat.lt_trans hlt (Nat.lt_succ_self v))
    have hw2 : w ≠ v + 2 := Nat.ne_of_lt (Nat.lt_trans hlt (Nat.lt_add_of_pos_right (by decide)))
    simp only [unpackTuple_succ₂, Term.mkLetPair_eq, Term.closeRec_letPair, Term.closeRec_fvar,
      hvw, ↓reduceIte]
    congr 1
    rw [closeRec_comm hw2, closeRec_comm hw1,
      closeRec_unpackTuple_of_lt (m + 1) (k + 2) w (v + 2) body
        (Nat.lt_trans hlt (Nat.lt_add_of_pos_right (by decide)))]
    have hdepth : k + 2 + 2 * (m + 1 - 1) = k + 2 * (m + 2 - 1) := by omega
    rw [hdepth]

private lemma closeRec_unpackTuple_indep : ∀ (n k : ℕ) (v₁ v₂ : Var)
    (f : (Fin n → Term chip) → Term chip)
    (_hf : ∀ (k' : ℕ) (w : Var) (as : Fin n → Term chip),
      Term.closeRec k' w (f as) = f (fun i ↦ Term.closeRec k' w (as i))),
    Term.closeRec k v₁ (unpackTuple n v₁ (f fun i ↦ .fvar (tupleLeafVar n v₁ i))) =
      Term.closeRec k v₂ (unpackTuple n v₂ (f fun i ↦ .fvar (tupleLeafVar n v₂ i)))
  | 0, k, v₁, v₂, f, hf => by
    simp only [unpackTuple, Term.closeRec, ↓reduceIte, hf]
    congr 2; funext i; exact i.elim0
  | 1, k, v₁, v₂, f, hf => by
    simp only [unpackTuple, tupleLeafVar, hf, Term.closeRec, ↓reduceIte]
  | m + 2, k, v₁, v₂, f, hf => by
    have hstep : ∀ (v : Var),
        Term.closeRec k v (unpackTuple (m + 2) v (f fun i ↦ .fvar (tupleLeafVar (m + 2) v i))) =
          .letPair (.bvar k)
            (Term.closeRec 1 (v + 2) (unpackTuple (m + 1) (v + 2)
              (f (Fin.cases (.bvar (2 * m))
                fun j ↦ .fvar (tupleLeafVar (m + 1) (v + 2) j))))) := by
      intro v
      simp only [unpackTuple_succ₂, Term.mkLetPair_eq, Term.closeRec_letPair, Term.closeRec_fvar,
        ↓reduceIte]
      congr 1
      have hv1 : v ≠ v + 1 := Nat.ne_of_lt (Nat.lt_succ_self v)
      have hv2 : v ≠ v + 2 := Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide))
      rw [closeRec_comm hv2, closeRec_comm hv1,
        closeRec_unpackTuple_of_lt (m + 1) (k + 2) v (v + 2) _
          (Nat.lt_add_of_pos_right (by decide)), hf]
      have hfix : (fun i : Fin (m + 2) ↦
          Term.closeRec (k + 2 + 2 * (m + 1 - 1)) v
            (Term.fvar (chip := chip) (tupleLeafVar (m + 2) v i))) =
          (fun i ↦ Term.fvar (chip := chip) (tupleLeafVar (m + 2) v i)) := by
        funext i
        simp only [Term.closeRec_fvar, Nat.ne_of_gt (tupleLeafVar_gt m v i), ↓reduceIte]
      rw [hfix,
        closeRec_unpackTuple_of_lt (m + 1) 0 (v + 1) (v + 2) _ (Nat.lt_succ_self (v + 1)), hf]
      congr 2
      have harg : (fun i : Fin (m + 2) ↦
          Term.closeRec (0 + 2 * (m + 1 - 1)) (v + 1)
            (Term.fvar (chip := chip) (tupleLeafVar (m + 2) v i))) =
          Fin.cases (.bvar (2 * m))
            (fun j ↦ Term.fvar (chip := chip) (tupleLeafVar (m + 1) (v + 2) j)) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          have hgt : v + 1 < tupleLeafVar (m + 1) (v + 2) j :=
            Nat.lt_of_lt_of_le (Nat.lt_succ_self (v + 1)) (tupleLeafVar_ge (m + 1) (v + 2) j)
          simp [Nat.ne_of_gt hgt]
      rw [harg]
    rw [hstep v₁, hstep v₂]
    congr 1
    exact closeRec_unpackTuple_indep (m + 1) 1 (v₁ + 2) (v₂ + 2)
      (fun as ↦ f (Fin.cases (.bvar (2 * m)) as))
      (fun k' w as ↦ by
        rw [hf]; congr 1; funext i; refine Fin.cases rfl (fun _ ↦ rfl) i)

private lemma tupleLeafCtx_zero (v : Var) (d : ℤ) (As : Fin 0 → Ty chip) :
    tupleLeafCtx v d As = [] := by
  rw [tupleLeafCtx_eq_concatCtx]; rfl

private lemma tupleLeafCtx_one (v : Var) (d : ℤ) (As : Fin 1 → Ty chip) :
    tupleLeafCtx v d As = [(v, d, As 0)] := by
  rw [tupleLeafCtx_eq_concatCtx]; simp

private lemma tupleLeafCtx_succ₂ {m : ℕ} (v : Var) (d : ℤ) (As : Fin (m + 2) → Ty chip) :
    tupleLeafCtx v d As = (v + 1, d, As 0) :: tupleLeafCtx (v + 2) d (fun i ↦ As i.succ) := by
  rw [tupleLeafCtx_eq_concatCtx, concatCtx_succ, tupleLeafCtx_eq_concatCtx]
  rfl

private lemma defEq_unpackTuple_packTupleFn : ∀ {n : ℕ} (v : Var) (d : ℤ)
    (Γs : Fin n → Ctx chip) (As : Fin n → Ty chip) (ts : Fin n → Term chip)
    {Δ : Ctx chip} {body : Term chip} {B : Ty chip},
    (∀ i, HasType chip (Γs i) (ts i) (As i)) →
    HasType chip (tupleLeafCtx v d As ++ Δ) body B →
    (∀ w ∈ ctxVars Δ, w < v) →
    (∀ w ∈ ctxVars (concatCtx fun i ↦ shiftCtx d (Γs i)), w < v) →
    CtxValid ((concatCtx fun i ↦ shiftCtx d (Γs i)) ++ Δ) →
    DefEq chip ((concatCtx fun i ↦ shiftCtx d (Γs i)) ++ Δ)
      (Term.subst (unpackTuple n v body) v (packTupleFn ts))
      (Fin.foldl n (fun acc i ↦ Term.subst acc (tupleLeafVar n v i) (ts i)) body) B
  | 0, v, d, Γs, As, ts, Δ, body, B, _, hbody, hltΔ, _, _ => by
    rw [tupleLeafCtx_zero, List.nil_append] at hbody
    have hv_not : v ∉ Term.fvSet body := by
      rw [hbody.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
      exact fun h ↦ Nat.lt_irrefl v (hltΔ v h)
    have hnil : (concatCtx fun i : Fin 0 ↦ shiftCtx d (Γs i)) = [] := rfl
    rw [hnil, List.nil_append]
    simp only [unpackTuple_zero, packTupleFn, Term.subst_letUnit, Term.subst_fvar, ↓reduceIte,
      Term.subst_eq_of_notMem hv_not, Fin.foldl_zero]
    exact DefEq.beta_unit hbody
  | 1, v, d, Γs, As, ts, Δ, body, B, hts, hbody, _, _, hv => by
    rw [tupleLeafCtx_one, List.singleton_append] at hbody
    have h1 : (concatCtx fun i : Fin 1 ↦ shiftCtx d (Γs i)) = shiftCtx d (Γs 0) :=
      concatCtx_one (fun i : Fin 1 ↦ shiftCtx d (Γs i))
    rw [h1] at hv ⊢
    simp only [unpackTuple_one, packTupleFn, Fin.foldl_succ_last, Fin.foldl_zero, Fin.last_zero,
      tupleLeafVar_one]
    exact DefEq.refl (HasType.subst (hts 0) hbody hv)
  | m + 2, v, d, Γs, As, ts, Δ, body, B, hts, hbody, hltΔ, hltΓ, hv => by
    rw [tupleLeafCtx_succ₂, List.cons_append] at hbody
    have hv1v : (v + 1 : Var) ≠ v := Nat.ne_of_gt (Nat.lt_succ_self v)
    have hv2v : (v + 2 : Var) ≠ v := Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide))
    have hv12 : (v + 1 : Var) ≠ v + 2 := Nat.ne_of_lt (Nat.lt_succ_self (v + 1))
    have hv_not_pack : v + 1 ∉ Term.fvSet (packTupleFn ts) ∧
        v + 2 ∉ Term.fvSet (packTupleFn ts) := by
      have hty := hasType_packTupleFn Γs ts As hts (by
        rw [← ctxValid_shiftCtx_iff (d := d), shiftCtx_concatCtx]
        exact (ctxValid_append_iff.mp hv).1)
      rw [hty.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff, mem_ctxVarSet_iff]
      constructor <;> intro h
      · have hsh : v + 1 ∈ ctxVars (concatCtx fun i ↦ shiftCtx d (Γs i)) := by
          rw [← shiftCtx_concatCtx, ctxVars_shiftCtx]; exact h
        exact Nat.not_le_of_lt (hltΓ (v + 1) hsh) (Nat.le_succ v)
      · have hsh : v + 2 ∈ ctxVars (concatCtx fun i ↦ shiftCtx d (Γs i)) := by
          rw [← shiftCtx_concatCtx, ctxVars_shiftCtx]; exact h
        exact Nat.not_le_of_lt (hltΓ (v + 2) hsh) (Nat.le_add_right v 2)
    have hbody' : HasType chip
        (tupleLeafCtx (v + 2) d (fun i ↦ As i.succ) ++ (v + 1, d, As 0) :: Δ) body B :=
      hbody.perm List.perm_middle.symm
    have hlt' : ∀ w ∈ ctxVars ((v + 1, d, As 0) :: Δ), w < v + 2 := by
      intro w hw
      simp only [ctxVars_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact Nat.lt_succ_self (v + 1)
      · exact Nat.lt_trans (hltΔ w hw') (Nat.lt_add_of_pos_right (by decide))
    have hunp_ty : HasType chip
        ((v + 1, d, As 0) :: (v + 2, d, tensorObjFn fun i ↦ As i.succ) :: Δ)
        (unpackTuple (m + 1) (v + 2) body) B :=
      (hasType_unpackTuple (v + 2) d (fun i ↦ As i.succ) hbody' hlt').perm (List.Perm.swap _ _ _)
    have hv_not_unp : v ∉ Term.fvSet (unpackTuple (m + 1) (v + 2) body) := by
      rw [hunp_ty.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
      simp only [ctxVars_cons, List.mem_cons, not_or]
      exact ⟨hv1v.symm, hv2v.symm, fun h ↦ Nat.lt_irrefl v (hltΔ v h)⟩
    have hsub_outer : Term.subst (unpackTuple (m + 2) v body) v (packTupleFn ts) =
        Term.mkLetPair (v + 1) (v + 2) (packTupleFn ts) (unpackTuple (m + 1) (v + 2) body) := by
      dsimp only [unpackTuple_zero, unpackTuple_one, unpackTuple_succ₂]
      rw [Term.subst_mkLetPair hv1v hv2v hv_not_pack.1 hv_not_pack.2]
      simp [Term.subst_eq_of_notMem hv_not_unp]
    rw [hsub_outer]
    rw [concatCtx_succ] at hv hltΓ ⊢
    have htail_ty : HasType chip (concatCtx fun i ↦ Γs i.succ)
        (packTupleFn fun i ↦ ts i.succ) (tensorObjFn fun i ↦ As i.succ) :=
      hasType_packTupleFn (fun i ↦ Γs i.succ) (fun i ↦ ts i.succ) (fun i ↦ As i.succ)
        (fun i ↦ hts i.succ) (by
          rw [← ctxValid_shiftCtx_iff (d := d), shiftCtx_concatCtx]
          exact (ctxValid_append_iff.mp (ctxValid_append_iff.mp hv).1).2.1)
    have hshift_tail : shiftCtx d (concatCtx fun i ↦ Γs i.succ) =
        concatCtx fun i ↦ shiftCtx d (Γs i.succ) := shiftCtx_concatCtx d _
    have hbeta1 : DefEq chip
        (shiftCtx d (Γs 0) ++ (concatCtx fun i ↦ shiftCtx d (Γs i.succ)) ++ Δ)
        (Term.mkLetPair (v + 1) (v + 2) (.pair (ts 0) (packTupleFn fun i ↦ ts i.succ))
          (unpackTuple (m + 1) (v + 2) body))
        (Term.subst (Term.subst (unpackTuple (m + 1) (v + 2) body) (v + 1) (ts 0))
          (v + 2) (packTupleFn fun i ↦ ts i.succ)) B := by
      have hv2_not_Γ0 : v + 2 ∉ ctxVars (Γs 0) := fun h ↦ by
        have hsh :
            v + 2 ∈ ctxVars (shiftCtx d (Γs 0) ++ concatCtx fun i ↦ shiftCtx d (Γs i.succ)) := by
          rw [ctxVars_append, List.mem_append]; left; rw [ctxVars_shiftCtx]; exact h
        exact Nat.not_le_of_lt (hltΓ (v + 2) hsh) (Nat.le_add_right v 2)
      have h0 := DefEq.beta_pair d (v + 1) (v + 2) hv12 hv2_not_Γ0 (hts 0) htail_ty
        hunp_ty (by simpa [hshift_tail, List.append_assoc] using hv)
      simpa [hshift_tail, List.append_assoc] using h0
    have hsub_comm : Term.subst (unpackTuple (m + 1) (v + 2) body) (v + 1) (ts 0) =
        unpackTuple (m + 1) (v + 2) (Term.subst body (v + 1) (ts 0)) := by
      have haux : ∀ (k : ℕ) (w : Var) (u : Term chip),
          v + 1 < w → (∀ z ∈ Term.fvSet (ts 0), z < w) →
          Term.subst (unpackTuple k w u) (v + 1) (ts 0) =
            unpackTuple k w (Term.subst u (v + 1) (ts 0)) := by
        intro k
        induction k with
        | zero =>
          intro w u hlt _
          simp [Nat.ne_of_gt hlt]
        | succ k' ih =>
          cases k' with
          | zero => intro _ _ _ _; rfl
          | succ k'' =>
            intro w u hlt hlt_ts
            dsimp only [unpackTuple_zero, unpackTuple_one, unpackTuple_succ₂]
            have hw1 : (w + 1 : Var) ≠ v + 1 :=
              Nat.ne_of_gt (Nat.lt_trans hlt (Nat.lt_succ_self w))
            have hw2 : (w + 2 : Var) ≠ v + 1 :=
              Nat.ne_of_gt (Nat.lt_trans hlt (Nat.lt_add_of_pos_right (by decide)))
            rw [Term.subst_mkLetPair hw1 hw2
              (fun h ↦ Nat.not_le_of_lt (hlt_ts (w + 1) h) (Nat.le_succ w))
              (fun h ↦ Nat.not_le_of_lt (hlt_ts (w + 2) h) (Nat.le_add_right w 2))]
            simp only [Term.subst_fvar, Nat.ne_of_gt hlt, ↓reduceIte]
            congr 1
            exact ih (w + 2) u (Nat.lt_trans hlt (Nat.lt_add_of_pos_right (by decide)))
              (fun z hz ↦ Nat.lt_trans (hlt_ts z hz) (Nat.lt_add_of_pos_right (by decide)))
      exact haux (m + 1) (v + 2) body (Nat.lt_succ_self (v + 1)) (fun z hz ↦ by
        rw [(hts 0).fvSet_eq_ctxVarSet, mem_ctxVarSet_iff] at hz
        have hsh : z ∈ ctxVars (shiftCtx d (Γs 0) ++ concatCtx fun i ↦ shiftCtx d (Γs i.succ)) := by
          rw [ctxVars_append, List.mem_append]; left; rw [ctxVars_shiftCtx]; exact hz
        exact Nat.lt_trans (hltΓ z hsh) (Nat.lt_add_of_pos_right (by decide)))
    rw [hsub_comm] at hbeta1
    have hbody_sub : HasType chip
        (tupleLeafCtx (v + 2) d (fun i ↦ As i.succ) ++ (shiftCtx d (Γs 0) ++ Δ))
        (Term.subst body (v + 1) (ts 0)) B := by
      have h0 := HasType.subst_mid (hts 0) hbody' (by
        have hvalid_in : CtxValid (tupleLeafCtx (v + 2) d (fun i ↦ As i.succ) ++
            (shiftCtx d (Γs 0) ++ Δ)) := by
          rw [ctxValid_append_iff]
          refine ⟨ctxValid_tupleLeafCtx _ _ _, ?_, ?_⟩
          · rw [ctxValid_append_iff]
            have h1 := ctxValid_append_iff.mp hv
            have h2 := ctxValid_append_iff.mp h1.1
            refine ⟨h2.1, h1.2.1, fun w hw1 hw2 ↦
              h1.2.2 w (by rw [ctxVars_append, List.mem_append]; left; exact hw1) hw2⟩
          · intro w hw1 hw2
            have hge := mem_ctxVars_tupleLeafCtx_ge _ _ _ hw1
            rw [ctxVars_append, List.mem_append] at hw2
            rcases hw2 with hw2 | hw2
            · exact Nat.not_le_of_lt (Nat.lt_trans (hltΓ w
                (by rw [ctxVars_append, List.mem_append]; left; exact hw2))
                (Nat.lt_add_of_pos_right (by decide))) hge
            · exact Nat.not_le_of_lt (Nat.lt_trans (hltΔ w hw2)
                (Nat.lt_add_of_pos_right (by decide))) hge
        simpa [List.append_assoc] using hvalid_in)
      simpa [List.append_assoc] using h0
    have hltΔ' : ∀ w ∈ ctxVars (shiftCtx d (Γs 0) ++ Δ), w < v + 2 := by
      intro w hw
      rw [ctxVars_append, List.mem_append] at hw
      rcases hw with hw | hw
      · exact Nat.lt_trans (hltΓ w (by rw [ctxVars_append, List.mem_append]; left; exact hw))
          (Nat.lt_add_of_pos_right (by decide))
      · exact Nat.lt_trans (hltΔ w hw) (Nat.lt_add_of_pos_right (by decide))
    have hltΓ' : ∀ w ∈ ctxVars (concatCtx fun i ↦ shiftCtx d (Γs i.succ)), w < v + 2 :=
      fun w hw ↦ Nat.lt_trans (hltΓ w (by rw [ctxVars_append, List.mem_append]; right; exact hw))
        (Nat.lt_add_of_pos_right (by decide))
    have hperm_final : ((concatCtx fun i ↦ shiftCtx d (Γs i.succ)) ++
        (shiftCtx d (Γs 0) ++ Δ)).Perm
        ((shiftCtx d (Γs 0) ++ concatCtx fun i ↦ shiftCtx d (Γs i.succ)) ++ Δ) := by
      rw [← List.append_assoc]
      exact (List.perm_append_comm (l₁ := concatCtx fun i ↦ shiftCtx d (Γs i.succ))
        (l₂ := shiftCtx d (Γs 0))).append_right Δ
    have hih := (defEq_unpackTuple_packTupleFn (v + 2) d (fun i ↦ Γs i.succ) (fun i ↦ As i.succ)
      (fun i ↦ ts i.succ) (Δ := shiftCtx d (Γs 0) ++ Δ) (body := Term.subst body (v + 1) (ts 0))
      (fun i ↦ hts i.succ) hbody_sub hltΔ' hltΓ'
      (ctxValid_of_perm hperm_final.symm hv)).perm hperm_final
    have hfold : Fin.foldl (m + 2) (fun acc i ↦ Term.subst acc (tupleLeafVar (m + 2) v i) (ts i))
        body = Fin.foldl (m + 1)
          (fun acc i ↦ Term.subst acc (tupleLeafVar (m + 1) (v + 2) i) (ts i.succ))
          (Term.subst body (v + 1) (ts 0)) := by
      rw [Fin.foldl_succ]
      rfl
    rw [hfold]
    exact hbeta1.trans hih

private lemma foldl_subst_gate_vars : ∀ {n : ℕ} (v : Var) (g : chip.G) (hn : n = chip.arity g)
    (ts : Fin n → Term chip)
    (_hlt : ∀ i, ∀ w ∈ Term.fvSet (ts i), w < v),
    Fin.foldl n (fun acc i ↦ Term.subst acc (tupleLeafVar n v i) (ts i))
      (.gate g fun j ↦ .fvar (tupleLeafVar n v (hn ▸ j))) =
      .gate g fun j ↦ ts (hn ▸ j) := by
  intro n v g hn ts hlt
  have hgen : ∀ (k : ℕ) (hk : k ≤ n) (args : Fin (chip.arity g) → Term chip)
      (_hargs : ∀ j : Fin (chip.arity g),
        let idx : Fin n := hn ▸ j
        if idx.1 < k then args j = ts idx
        else args j = .fvar (tupleLeafVar n v idx)),
      Fin.foldl k (fun acc i ↦ Term.subst acc
          (tupleLeafVar n v ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk⟩)
          (ts ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk⟩))
        (.gate g fun j ↦ .fvar (tupleLeafVar n v (hn ▸ j))) =
      .gate g args := by
    intro k
    induction k with
    | zero =>
      intro _ args hargs
      refine congrArg (Term.gate g) (funext fun j ↦ ?_)
      have hj := hargs j
      simp only [Nat.not_lt_zero, ↓reduceIte] at hj
      exact hj.symm
    | succ k' ih =>
      intro hk args hargs
      rw [Fin.foldl_succ_last]
      let args' : Fin (chip.arity g) → Term chip := fun j ↦
        let idx : Fin n := hn ▸ j
        if idx.1 < k' then ts idx else .fvar (tupleLeafVar n v idx)
      have hstep := ih (Nat.le_of_succ_le hk) args' (fun j ↦ by
        dsimp only [args']; split_ifs <;> rfl)
      change Term.subst (Fin.foldl k' (fun acc i ↦ Term.subst acc
            (tupleLeafVar n v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩)
            (ts ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩))
          (.gate g fun j ↦ .fvar (tupleLeafVar n v (hn ▸ j))))
        (tupleLeafVar n v ⟨k', hk⟩) (ts ⟨k', hk⟩) = .gate g args
      rw [hstep]
      simp only [Term.subst_gate]
      refine congrArg (Term.gate g) (funext fun j ↦ ?_)
      have hj := hargs j
      dsimp only [args']
      set idx : Fin n := hn ▸ j
      by_cases hlt' : idx.1 < k'
      · have hlt2 : idx.1 < k' + 1 := Nat.lt_succ_of_lt hlt'
        simp only [hlt', hlt2, ↓reduceIte] at hj ⊢
        rw [hj]
        refine Term.subst_eq_of_notMem fun hmem ↦ ?_
        exact Nat.not_le_of_lt (hlt idx _ hmem) (tupleLeafVar_ge n v ⟨k', hk⟩)
      · by_cases heq : idx.1 = k'
        · have hidx : idx = ⟨k', hk⟩ := Fin.ext heq
          have hlt2 : idx.1 < k' + 1 := by omega
          simp only [hlt', hlt2, ↓reduceIte] at hj ⊢
          rw [hj, hidx]; simp
        · have hlt2 : ¬ idx.1 < k' + 1 := by omega
          simp only [hlt', hlt2, ↓reduceIte] at hj ⊢
          rw [hj]
          have hne : tupleLeafVar n v idx ≠ tupleLeafVar n v ⟨k', hk⟩ := by
            have hinj : Function.Injective (tupleLeafVar n v) := by
              have hnd :
                  (ctxVars (tupleLeafCtx v 0 (fun _ : Fin n ↦ (.unit : Ty chip)))).Nodup :=
                ctxValid_tupleLeafCtx v 0 _
              rw [tupleLeafCtx_eq_concatCtx] at hnd
              have hmap : ctxVars (concatCtx
                    (fun i : Fin n ↦ [(tupleLeafVar n v i, 0, (.unit : Ty chip))])) =
                  List.ofFn (tupleLeafVar n v) := by
                have hfl : ∀ {m : ℕ} (f : Fin m → Var),
                    (List.ofFn fun i ↦ [f i]).flatten = List.ofFn f := by
                  intro m f
                  induction m with
                  | zero => rfl
                  | succ m' ih =>
                    simp only [List.ofFn_succ, List.flatten_cons, List.singleton_append]
                    exact congrArg (List.cons (f 0)) (ih fun i ↦ f i.succ)
                rw [ctxVars_concatCtx]
                simpa [ctxVars_cons, ctxVars_nil] using hfl (tupleLeafVar n v)
              rw [hmap, List.nodup_ofFn] at hnd
              exact hnd
            intro h; exact heq (congrArg Fin.val (hinj h))
          simp [hne]
  exact hgen n le_rfl (fun j ↦ ts (hn ▸ j)) (fun j ↦ by
    simp only [(hn ▸ j).isLt, ↓reduceIte])

lemma syntaxGateHom_eval (g : chip.G) (Γs : Fin (chip.arity g) → Ctx chip)
    (ts : Fin (chip.arity g) → Term chip)
    (hts : ∀ i, HasType chip (Γs i) (ts i) (.qubit (chip.qubits g i)))
    (hv : CtxValid (concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Γs i))) :
    MorphEval (Γ := concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Γs i))
      (syntaxGateHom chip g ≫ eqToHom (interpTy_gateOutTy (syntaxModel chip) g).symm)
      (.box (-(chip.duration g : ℤ)) (packTupleFn ts)) (.gate g ts) := by
  let d : ℤ := -(chip.duration g : ℤ)
  let As : Fin (chip.arity g) → Ty chip := fun i ↦ .qubit (chip.qubits g i)
  have hshift : (concatCtx fun i ↦ shiftCtx d (Γs i)) = shiftCtx d (concatCtx Γs) :=
    (shiftCtx_concatCtx d Γs).symm
  have hv_unsh : CtxValid (concatCtx Γs) := by
    rw [← ctxValid_shiftCtx_iff (d := d), ← hshift]; exact hv
  have hpack : HasType chip (concatCtx Γs) (packTupleFn ts) (tensorObjFn As) :=
    hasType_packTupleFn Γs ts As hts hv_unsh
  have hgate_only : MorphEval (Γ := concatCtx fun i ↦ shiftCtx d (Γs i))
      (syntaxGateHom chip g) (.box d (packTupleFn ts)) (.gate g ts) := by
    refine of_mk (by rw [hshift]; exact HasType.box d hpack) (hasType_syntaxGateTerm g) ?_
    set v : ℕ := freshVar (ctxVarSet (concatCtx Γs) ∪ {0})
    have h0_lt : 0 < v := lt_freshVar_of_mem (by simp)
    have hv0 : (v : Var) ≠ 0 := Nat.ne_of_gt h0_lt
    have hlt_all : ∀ w ∈ ctxVars (concatCtx fun i ↦ shiftCtx d (Γs i)), w < v := fun w hw ↦ by
      rw [hshift, ctxVars_shiftCtx] at hw
      exact lt_freshVar_of_mem (Finset.mem_union_left _ (mem_ctxVarSet_iff.mpr hw))
    have hctx_eq : (concatCtx fun i : Fin (chip.arity g) ↦
        shiftCtx d [(tupleLeafVar (chip.arity g) v i, 0, As i)]) = tupleLeafCtx v d As := by
      rw [tupleLeafCtx_eq_concatCtx]; congr 1; funext i; simp
    have hgate_v : HasType chip (tupleLeafCtx v d As ++ [])
        (.gate g fun i ↦ .fvar (tupleLeafVar (chip.arity g) v i)) (gateOutTy g) := by
      rw [List.append_nil, ← hctx_eq]
      exact HasType.gate g
        (fun i ↦ [(tupleLeafVar (chip.arity g) v i, 0, As i)])
        (fun i ↦ .fvar (tupleLeafVar (chip.arity g) v i))
        (fun i ↦ HasType.var (tupleLeafVar (chip.arity g) v i) (As i))
        (by rw [hctx_eq]; exact ctxValid_tupleLeafCtx v d As)
    have hunp_v : HasType chip [(v, d, tensorObjFn As)]
        (unpackTuple (chip.arity g) v
          (.gate g fun i ↦ .fvar (tupleLeafVar (chip.arity g) v i))) (tensorObjFn As) := by
      have h0 := hasType_unpackTuple v d As hgate_v (by simp)
      rwa [← tensorObjFn_eq_gateOutTy g] at h0
    have halpha : syntaxGateTerm chip g =
        Term.mkLetBox d v (.fvar 0)
          (unpackTuple (chip.arity g) v
            (.gate g fun i ↦ .fvar (tupleLeafVar (chip.arity g) v i))) :=
      congrArg (Term.letBox d (.fvar 0))
        (closeRec_unpackTuple_indep (chip.arity g) 0 1 v (Term.gate g) fun _ _ _ ↦ rfl)
    rw [halpha, Term.subst_mkLetBox hv0
      (by simp only [Term.fvSet_box, hpack.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          exact fun h ↦ Nat.lt_irrefl v (hlt_all v (by rw [hshift, ctxVars_shiftCtx]; exact h)))]
    have hfix : Term.subst
        (unpackTuple (chip.arity g) v
          (.gate g fun i ↦ .fvar (tupleLeafVar (chip.arity g) v i))) 0 (.box d (packTupleFn ts)) =
        unpackTuple (chip.arity g) v
          (.gate g fun i ↦ .fvar (tupleLeafVar (chip.arity g) v i)) := by
      refine Term.subst_eq_of_notMem fun h ↦ ?_
      rw [hunp_v.fvSet_eq_ctxVarSet] at h
      simp only [ctxVarSet_cons, ctxVarSet_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at h
      exact hv0 h.symm
    rw [hfix]; simp only [Term.subst_fvar, ↓reduceIte]
    have hb1 : DefEq chip (concatCtx fun i ↦ shiftCtx d (Γs i))
        (Term.mkLetBox d v (.box d (packTupleFn ts))
          (unpackTuple (chip.arity g) v
            (.gate g fun i ↦ .fvar (tupleLeafVar (chip.arity g) v i))))
        (Term.subst (unpackTuple (chip.arity g) v
          (.gate g fun i ↦ .fvar (tupleLeafVar (chip.arity g) v i))) v (packTupleFn ts))
        (tensorObjFn As) := by
      have h0 := DefEq.beta_box d d v hpack hunp_v (by rw [← hshift, List.append_nil]; exact hv)
      simpa [← hshift] using h0
    have hb2 := defEq_unpackTuple_packTupleFn v d Γs As ts (Δ := []) hts hgate_v
      (by simp) hlt_all (by rw [List.append_nil]; exact hv)
    have hfold := foldl_subst_gate_vars v g rfl ts (fun i w hw ↦ by
      rw [(hts i).fvSet_eq_ctxVarSet, mem_ctxVarSet_iff] at hw
      have hmem : w ∈ ctxVars (concatCtx fun j ↦ shiftCtx d (Γs j)) := by
        rw [hshift, ctxVars_shiftCtx, ctxVars_concatCtx, List.mem_flatten]
        exact ⟨ctxVars (Γs i), List.mem_ofFn.mpr ⟨i, rfl⟩, hw⟩
      exact hlt_all w hmem)
    rw [hfold] at hb2
    rw [tensorObjFn_eq_gateOutTy] at hb1 ⊢
    exact hb1.trans (by simpa [List.append_nil] using hb2)
  have hgate_ty : HasType chip (concatCtx fun i ↦ shiftCtx d (Γs i)) (.gate g ts)
      (tensorObjFn fun i : Fin (chip.arity g) ↦ (syntaxModel chip).interpQubit (chip.qubits g i)) :=
    by
      change HasType chip _ _ (tensorObjFn As)
      rw [tensorObjFn_eq_gateOutTy]; exact HasType.gate g Γs ts hts hv
  exact comp_cat hgate_only (eqToHom_eval (interpTy_gateOutTy (syntaxModel chip) g).symm hgate_ty)

/-! ### Generalized and headline Proposition 12 (`main.tex:540-557`) -/

private lemma morphEval_rename_ctx {Γ Δ : Ctx chip} {t u : Term chip} {B : Ty chip}
    (σ : Equiv.Perm Var) (hctx : renameCtx σ Γ = Δ) (ht : Term.rename σ t = u)
    (D : Deriv chip Γ t B)
    (hD : MorphEval (Γ := renameCtx σ Γ) (interpDeriv (syntaxModel chip) (renameDeriv σ D))
      (packCtx (renameCtx σ Γ)) (Term.rename σ t)) :
    MorphEval (Γ := Δ) (interpDeriv (syntaxModel chip) D) (packCtx Δ) u := by
  subst hctx; subst ht
  rw [interpDeriv_renameDeriv (syntaxModel chip) σ D] at hD
  have hback : interpCtx (syntaxModel chip) Γ = interpCtx (syntaxModel chip) (renameCtx σ Γ) :=
    (interpCtx_renameCtx (syntaxModel chip) σ Γ).symm
  have hback' : (interpCtx (syntaxModel chip) Γ : Ty chip) =
      interpCtx (syntaxModel chip) (renameCtx σ Γ) := hback
  have hres := comp_cat (eqToHom_eval hback (hback'.symm ▸ hD.hasType_in)) hD
  have hcancel : eqToHom hback ≫
      (eqToHom (interpCtx_renameCtx (syntaxModel chip) σ Γ) ≫
        interpDeriv (syntaxModel chip) D) = interpDeriv (syntaxModel chip) D := by
    rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  exact hcancel ▸ hres

/-- Every derivation `D : Deriv chip Γ t B`, when interpreted in `syntaxModel chip`, evaluates on
`packCtx Γ` to `t` up to judgemental equality. -/
theorem morphEval_interpDeriv : ∀ {Γ : Ctx chip} {t : Term chip} {B : Ty chip}
    (D : Deriv chip Γ t B),
    MorphEval (Γ := Γ) (interpDeriv (syntaxModel chip) D) (packCtx Γ) t
  | _, _, _, .exchange D => by
    rw [interpDeriv_exchange]
    have h1 := ctxPermIso_swap_eval _ _ (Deriv.exchange D).ctxValid
    have h2 := (morphEval_interpDeriv D).perm ((List.Perm.swap _ _ _).append_left _)
    exact comp_cat h1 h2
  | _, _, _, .var x A => by
    rw [interpDeriv_var]
    have hx : HasType chip [(x, 0, A)] (.box 0 (.fvar x))
        (interpEntry (syntaxModel chip) (x, 0, A)) := by
      rw [interpEntry_syntaxModel]; exact hasType_box_var 0 x A
    have h1 : MorphEval (Γ := [(x, 0, A)])
        (ρ_ ((syntaxModel chip).act 0 |>.obj (interpTy (syntaxModel chip) A))).hom
        (.pair (.box 0 (.fvar x)) .unit) (.box 0 (.fvar x)) :=
      (rightUnitorHom hx HasType.unit
        (by simp [ctxValid_cons_iff])).defEq_right (DefEq.beta_unit hx)
    have h2 : MorphEval (Γ := [(x, 0, A)])
        ((syntaxModel chip).actUnit.inv.app (interpTy (syntaxModel chip) A))
        (.box 0 (.fvar x)) (.fvar x) := by
      have hA := interpTy_syntaxModel A
      generalize interpTy (syntaxModel chip) A = A' at hA ⊢
      subst hA
      exact actUnitInv (HasType.var x A')
    exact comp_cat h1 h2
  | _, _, _, .unit => by
    rw [interpDeriv_unit]
    exact id_cat HasType.unit
  | _, _, _, @Deriv.letUnit _ Γ Δ s t A d Ds Dt hv => by
    rw [interpDeriv_letUnit]
    have h1 := interpCtxAppendIso_eval (shiftCtx d Γ) Δ hv
    have hs := morphEval_interpDeriv Ds
    have ht := morphEval_interpDeriv Dt
    have hvΓ : CtxValid Γ := Ds.ctxValid
    have hleft := comp_cat (ctxShiftIso_eval d Γ hvΓ)
      (comp_cat (actMap d hs) (actEpsInv d ⟨Ds⟩))
    have h2 := whiskerRight hleft (hasType_packCtx Dt.ctxValid) hv
    have h3 := leftUnitorHom hleft.hasType_out (hasType_packCtx Dt.ctxValid) hv
    have hlu_eq : DefEq chip (shiftCtx d Γ ++ Δ)
        (.letUnit (.letUnit s .unit) (packCtx Δ)) (.letUnit s (packCtx Δ))
        (interpCtx (syntaxModel chip) Δ) := by
      have hc := DefEq.comm_unit_letUnit_l (Γ := Γ) (Δ := []) (Θ := Δ) d 0
        ⟨Ds⟩ HasType.unit (hasType_packCtx Dt.ctxValid)
        (by simpa [add_zero, shiftCtx_zero] using hv)
      have hc' : DefEq chip (shiftCtx d Γ ++ Δ)
          (.letUnit (.letUnit s .unit) (packCtx Δ)) (.letUnit s (.letUnit .unit (packCtx Δ)))
          (interpCtx (syntaxModel chip) Δ) := by simpa [add_zero, shiftCtx_zero] using hc.symm
      have hb : DefEq chip (shiftCtx d Γ ++ Δ) (.letUnit s (.letUnit .unit (packCtx Δ)))
          (.letUnit s (packCtx Δ)) (interpCtx (syntaxModel chip) Δ) :=
        DefEq.letUnit_cong d (DefEq.refl ⟨Ds⟩) (DefEq.beta_unit (hasType_packCtx Dt.ctxValid)) hv
      exact hc'.trans hb
    have h4 : MorphEval (Γ := shiftCtx d Γ ++ Δ)
        (interpDeriv (syntaxModel chip) Dt) (.letUnit s (packCtx Δ)) (.letUnit s t) := by
      refine Quotient.inductionOn (interpDeriv (syntaxModel chip) Dt)
        (fun ⟨td, htd⟩ ht ↦ ?_) ht
      refine of_mk (HasType.letUnit d ⟨Ds⟩ (hasType_packCtx Dt.ctxValid) hv) htd ?_
      have hpull := subst_letUnit_single d ⟨Ds⟩ (hasType_packCtx Dt.ctxValid) htd hv
      exact hpull.trans (DefEq.letUnit_cong d (DefEq.refl ⟨Ds⟩) (ht.eval td htd rfl) hv)
    exact comp_cat h1 (comp_cat h2 (comp_cat (h3.defEq_right hlu_eq) h4))
  | _, _, _, .gate g Γs ts Ds hv => by
    rw [interpDeriv_gate]
    let d : ℤ := -(chip.duration g : ℤ)
    have h1 := ctxConcatIso_eval (fun i ↦ shiftCtx d (Γs i)) hv
    have h2 := tensorHomFn_eval
      (fun i ↦ (ctxShiftIso (syntaxModel chip) d (Γs i)).hom ≫
        ((syntaxModel chip).act d).map (interpDeriv (syntaxModel chip) (Ds i)))
      (fun i ↦ packCtx (shiftCtx d (Γs i))) (fun i ↦ .box d (ts i))
      (fun i ↦ comp_cat (ctxShiftIso_eval d (Γs i) (Ds i).ctxValid)
        (actMap d (morphEval_interpDeriv (Ds i)))) hv
    have h3 := tensorObjFnIso_act_inv_eval d Γs (fun i ↦ .qubit (chip.qubits g i)) ts
      (fun i ↦ ⟨Ds i⟩) hv
    have h4 := syntaxGateHom_eval g Γs ts (fun i ↦ ⟨Ds i⟩) hv
    exact comp_cat h1 (comp_cat h2 (comp_cat h3 h4))
  | _, _, _, .pair Ds Dt hv => by
    rw [interpDeriv_pair]
    exact comp_cat (interpCtxAppendIso_eval _ _ hv)
      (tensorHom_cat (morphEval_interpDeriv Ds) (morphEval_interpDeriv Dt) hv)
  | _, _, _, @Deriv.letPair _ Γ Δ s t A B C d x y hxy hx hy hxΔ hyΔ Ds Dt hv => by
    rw [interpDeriv_letPair]
    have hvΔ : CtxValid Δ := (ctxValid_append_iff.mp hv).2.1
    have h1 := interpCtxAppendIso_eval (shiftCtx d Γ) Δ hv
    have hs := morphEval_interpDeriv Ds
    set x' : ℕ := freshVar (ctxVarSet Γ ∪ ctxVarSet Δ ∪ Term.fvSet t ∪ {x, y})
    set y' : ℕ := x' + 1
    have hx'y' : (x' : Var) ≠ y' := Nat.ne_of_lt (Nat.lt_succ_self x')
    have hgtΓ : ∀ w ∈ ctxVars Γ, w < x' := fun w hw ↦
      lt_freshVar_of_mem (by simp [mem_ctxVarSet_iff.mpr hw])
    have hgtΔ : ∀ w ∈ ctxVars Δ, w < x' := fun w hw ↦
      lt_freshVar_of_mem (by simp [mem_ctxVarSet_iff.mpr hw])
    have hx'Γ : x' ∉ ctxVars Γ := fun h ↦ Nat.lt_irrefl x' (hgtΓ x' h)
    have hy'Γ : y' ∉ ctxVars Γ := fun h ↦ Nat.not_le_of_lt (hgtΓ y' h) (Nat.le_succ x')
    have hx'Δ : x' ∉ ctxVars Δ := fun h ↦ Nat.lt_irrefl x' (hgtΔ x' h)
    have hy'Δ : y' ∉ ctxVars Δ := fun h ↦ Nat.not_le_of_lt (hgtΔ y' h) (Nat.le_succ x')
    have hx't : x' ∉ Term.fvSet t := fun h ↦
      Nat.lt_irrefl x' (lt_freshVar_of_mem (by simp [h]))
    have hy't : y' ∉ Term.fvSet t := fun h ↦
      Nat.not_le_of_lt (lt_freshVar_of_mem
        (s := ctxVarSet Γ ∪ ctxVarSet Δ ∪ Term.fvSet t ∪ {x, y})
        (Finset.mem_union_left _ (Finset.mem_union_right _ h))) (Nat.le_succ x')
    have hleft : MorphEval (Γ := shiftCtx d Γ)
        ((ctxShiftIso (syntaxModel chip) d Γ).hom ≫
          ((syntaxModel chip).act d).map (interpDeriv (syntaxModel chip) Ds) ≫
          Functor.OplaxMonoidal.δ ((syntaxModel chip).act d)
            (interpTy (syntaxModel chip) A) (interpTy (syntaxModel chip) B))
        (packCtx (shiftCtx d Γ))
        (Term.mkLetPair x' y' s (.pair (.box d (.fvar x')) (.box d (.fvar y')))) := by
      have hact' : MorphEval (Γ := shiftCtx d Γ)
          (Functor.OplaxMonoidal.δ (syntaxAct chip d)
            (interpTy (syntaxModel chip) A) (interpTy (syntaxModel chip) B))
          (.box d s)
          (Term.mkLetPair x' y' s (.pair (.box d (.fvar x')) (.box d (.fvar y')))) := by
        have hA := interpTy_syntaxModel A
        have hB := interpTy_syntaxModel B
        generalize interpTy (syntaxModel chip) A = A' at hA ⊢
        generalize interpTy (syntaxModel chip) B = B' at hB ⊢
        subst hA; subst hB
        exact actMuInv d ⟨Ds⟩ hx'y' hx'Γ hy'Γ
      exact comp_cat (ctxShiftIso_eval d Γ Ds.ctxValid) (comp_cat (actMap d hs) hact')
    have h2 := whiskerRight hleft (hasType_packCtx hvΔ) hv
    have hcomm : DefEq chip (shiftCtx d Γ ++ Δ)
        (.pair (Term.mkLetPair x' y' s (.pair (.box d (.fvar x')) (.box d (.fvar y')))) (packCtx Δ))
        (Term.mkLetPair x' y' s
          (.pair (.pair (.box d (.fvar x')) (.box d (.fvar y'))) (packCtx Δ)))
        ((((syntaxModel chip).act d).obj (interpTy (syntaxModel chip) A) ⊗
            ((syntaxModel chip).act d).obj (interpTy (syntaxModel chip) B)) ⊗
          interpCtx (syntaxModel chip) Δ) := by
      change DefEq chip (shiftCtx d Γ ++ Δ) _ _
        (.tensor (.tensor (.box d (interpTy (syntaxModel chip) A))
            (.box d (interpTy (syntaxModel chip) B)))
          (interpCtx (syntaxModel chip) Δ))
      rw [interpTy_syntaxModel, interpTy_syntaxModel]
      have h0 := (DefEq.comm_pair_pair_l d x' y' hx'y' ⟨Ds⟩
        (HasType.pair (hasType_box_var d x' A) (hasType_box_var d y' B)
          (by simp [ctxValid_cons_iff, hx'y']))
        (hasType_packCtx hvΔ) hx'Δ hy'Δ (by simpa using hv)).symm
      simpa using h0
    have hα : MorphEval (Γ := shiftCtx d Γ ++ Δ)
        (α_ ((syntaxModel chip).act d |>.obj (interpTy (syntaxModel chip) A))
            ((syntaxModel chip).act d |>.obj (interpTy (syntaxModel chip) B))
            (interpCtx (syntaxModel chip) Δ)).hom
        (Term.mkLetPair x' y' s
          (.pair (.pair (.box d (.fvar x')) (.box d (.fvar y'))) (packCtx Δ)))
        (Term.mkLetPair x' y' s
          (.pair (.box d (.fvar x')) (.pair (.box d (.fvar y')) (packCtx Δ)))) := by
      have hv_xy : CtxValid ([(x', d, A)] ++ [(y', d, B)] ++ Δ) := by
        rw [List.singleton_append, List.cons_append, List.singleton_append, ctxValid_cons_iff]
        refine ⟨?_, ctxValid_cons_iff.mpr ⟨hy'Δ, hvΔ⟩⟩
        rw [ctxVars_cons, List.mem_cons, not_or]; exact ⟨hx'y', hx'Δ⟩
      have hA := interpTy_syntaxModel A
      have hB := interpTy_syntaxModel B
      generalize interpTy (syntaxModel chip) A = A' at hA ⊢
      generalize interpTy (syntaxModel chip) B = B' at hB ⊢
      subst hA; subst hB
      have hinner := assocHom (hasType_box_var d x' A') (hasType_box_var d y' B')
        (hasType_packCtx hvΔ) hv_xy
      have hty_lp : HasType chip (shiftCtx d Γ ++ Δ)
          (Term.mkLetPair x' y' s
            (.pair (.pair (.box d (.fvar x')) (.box d (.fvar y'))) (packCtx Δ)))
          (.tensor (.tensor (.box d A') (.box d B')) (interpCtx (syntaxModel chip) Δ)) :=
        HasType.mkLetPair d hx'y' ⟨Ds⟩ hinner.hasType_in hv
      refine of_mk hty_lp (hasType_syntaxAssocHomTerm (.box d A') (.box d B') _) ?_
      have hpull := subst_letPair_single d hx'y' ⟨Ds⟩ hinner.hasType_in
        (hasType_syntaxAssocHomTerm (.box d A') (.box d B') _) hv
      exact hpull.trans (DefEq.mkLetPair_cong d hx'y' (DefEq.refl ⟨Ds⟩)
        (hinner.eval (syntaxAssocHomTerm chip) (hasType_syntaxAssocHomTerm _ _ _) rfl) hv)
    have hDt' : MorphEval (Γ := (x', d, A) :: (y', d, B) :: Δ)
        (interpDeriv (syntaxModel chip) Dt)
        (.pair (.box d (.fvar x')) (.pair (.box d (.fvar y')) (packCtx Δ)))
        (Term.open2 t (.fvar x') (.fvar y')) := by
      let σ₁ : Equiv.Perm Var := Equiv.swap x x'
      let σ₂ : Equiv.Perm Var := Equiv.swap (σ₁ y) y'
      let σ : Equiv.Perm Var := σ₁.trans σ₂
      have hσ₁y : σ₁ y = y := Equiv.swap_apply_of_ne_of_ne hxy.symm
        (Nat.ne_of_lt (lt_freshVar_of_mem (by simp)))
      have hσx : σ x = x' := by
        have hne : (y : Var) ≠ x' := Nat.ne_of_lt (lt_freshVar_of_mem (by simp))
        simp [σ, σ₁, σ₂, hσ₁y, Equiv.swap_apply_of_ne_of_ne hne.symm hx'y']
      have hσy : σ y = y' := by simp [σ, σ₂]
      have hσΔ : renameCtx σ Δ = Δ := renameCtx_eq_self fun w hw ↦ by
        have hwx : w ≠ x := fun h ↦ hxΔ (h ▸ hw)
        have hwy : w ≠ y := fun h ↦ hyΔ (h ▸ hw)
        have hwx' : w ≠ x' := fun h ↦ hx'Δ (h ▸ hw)
        have hwy' : w ≠ y' := fun h ↦ hy'Δ (h ▸ hw)
        have h1 : σ₁ w = w := Equiv.swap_apply_of_ne_of_ne hwx hwx'
        simp [σ, σ₂, h1, hσ₁y, Equiv.swap_apply_of_ne_of_ne hwy hwy']
      have hσt : Term.rename σ (Term.open2 t (.fvar x) (.fvar y)) =
          Term.open2 t (.fvar x') (.fvar y') := by
        rw [Term.rename_open2, Term.rename_fvar, Term.rename_fvar, hσx, hσy]
        congr 1
        refine Term.rename_eq_self fun w hw ↦ ?_
        have hwx : w ≠ x := fun h ↦ hx (h ▸ hw)
        have hwy : w ≠ y := fun h ↦ hy (h ▸ hw)
        have hwx' : w ≠ x' := fun h ↦ hx't (h ▸ hw)
        have hwy' : w ≠ y' := fun h ↦ hy't (h ▸ hw)
        have h1 : σ₁ w = w := Equiv.swap_apply_of_ne_of_ne hwx hwx'
        simp [σ, σ₂, h1, hσ₁y, Equiv.swap_apply_of_ne_of_ne hwy hwy']
      have hctx_ren : renameCtx σ ((x, d, A) :: (y, d, B) :: Δ) =
          (x', d, A) :: (y', d, B) :: Δ := by
        simp [renameCtx_cons, hσx, hσy, hσΔ]
      exact morphEval_rename_ctx σ hctx_ren hσt Dt (morphEval_interpDeriv (renameDeriv σ Dt))
    have h4 : MorphEval (Γ := shiftCtx d Γ ++ Δ)
        (interpDeriv (syntaxModel chip) Dt)
        (Term.mkLetPair x' y' s (.pair (.box d (.fvar x')) (.pair (.box d (.fvar y')) (packCtx Δ))))
        (.letPair s t) := by
      refine Quotient.inductionOn (interpDeriv (syntaxModel chip) Dt)
        (fun ⟨td, htd⟩ hDt' ↦ ?_) hDt'
      have hty_in := HasType.mkLetPair d hx'y' ⟨Ds⟩ hDt'.hasType_in hv
      refine of_mk hty_in htd ?_
      have hpull := subst_letPair_single d hx'y' ⟨Ds⟩ hDt'.hasType_in htd hv
      have hcong := DefEq.mkLetPair_cong d hx'y' (DefEq.refl ⟨Ds⟩) (hDt'.eval td htd rfl) hv
      have hopen_close : Term.mkLetPair x' y' s (Term.open2 t (.fvar x') (.fvar y')) =
          .letPair s t := Term.mkLetPair_open2 hx'y' hx't hy't
      exact hpull.trans (by simpa [hopen_close] using hcong)
    exact comp_cat h1 (comp_cat (h2.defEq_right hcomm) (comp_cat hα h4))
  | _, _, _, .box d Dt => by
    rw [interpDeriv_box]
    exact comp_cat (ctxShiftIso_eval d _ Dt.ctxValid) (actMap d (morphEval_interpDeriv Dt))
  | _, _, _, @Deriv.letBox _ Γ Δ s t A B d e x hx hxΔ Ds Dt hv => by
    rw [interpDeriv_letBox]
    have hvΔ : CtxValid Δ := (ctxValid_append_iff.mp hv).2.1
    have h1 := interpCtxAppendIso_eval (shiftCtx (e - d) Γ) Δ hv
    have hs := morphEval_interpDeriv Ds
    set x' : ℕ := freshVar (ctxVarSet Γ ∪ ctxVarSet Δ ∪ Term.fvSet t ∪ {x})
    have hx'Γ : x' ∉ ctxVars Γ := fun h ↦
      Nat.lt_irrefl x' (lt_freshVar_of_mem (by simp [mem_ctxVarSet_iff.mpr h]))
    have hx'Δ : x' ∉ ctxVars Δ := fun h ↦
      Nat.lt_irrefl x' (lt_freshVar_of_mem (by simp [mem_ctxVarSet_iff.mpr h]))
    have hx't : x' ∉ Term.fvSet t := fun h ↦
      Nat.lt_irrefl x' (lt_freshVar_of_mem (by simp [h]))
    have hmul_step : MorphEval (Γ := shiftCtx (e - d) Γ)
        (((syntaxModel chip).actMulEq (sub_add_cancel e d)).hom.app
          (interpTy (syntaxModel chip) A))
        (.box (e - d) s) (Term.mkLetBox d x' s (.box e (.fvar x'))) := by
      have hA := interpTy_syntaxModel A
      generalize interpTy (syntaxModel chip) A = A' at hA ⊢
      subst hA
      exact actMulEq_letBox (sub_add_cancel e d) ⟨Ds⟩ hx'Γ
    have hleft := comp_cat (ctxShiftIso_eval (e - d) Γ Ds.ctxValid)
      (comp_cat (actMap (e - d) hs) hmul_step)
    have h2 := whiskerRight hleft (hasType_packCtx hvΔ) hv
    have hcomm : DefEq chip (shiftCtx (e - d) Γ ++ Δ)
        (.pair (Term.mkLetBox d x' s (.box e (.fvar x'))) (packCtx Δ))
        (Term.mkLetBox d x' s (.pair (.box e (.fvar x')) (packCtx Δ)))
        (((syntaxModel chip).act e).obj (interpTy (syntaxModel chip) A) ⊗
          interpCtx (syntaxModel chip) Δ) := by
      change DefEq chip (shiftCtx (e - d) Γ ++ Δ) _ _
        (.tensor (.box e (interpTy (syntaxModel chip) A)) (interpCtx (syntaxModel chip) Δ))
      rw [interpTy_syntaxModel]
      have h0 := (DefEq.comm_box_pair_l d e x' ⟨Ds⟩ (hasType_box_var e x' A)
        (hasType_packCtx hvΔ) hx'Δ (by simpa using hv)).symm
      simpa using h0
    have hDt' : MorphEval (Γ := (x', e, A) :: Δ)
        (interpDeriv (syntaxModel chip) Dt)
        (.pair (.box e (.fvar x')) (packCtx Δ)) (Term.open1 t (.fvar x')) := by
      let σ : Equiv.Perm Var := Equiv.swap x x'
      have hσΔ : renameCtx σ Δ = Δ := renameCtx_eq_self fun w hw ↦
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxΔ (h ▸ hw)) (fun h ↦ hx'Δ (h ▸ hw))
      have hσt : Term.rename σ (Term.open1 t (.fvar x)) = Term.open1 t (.fvar x') := by
        rw [Term.rename_open1, Term.rename_fvar, Equiv.swap_apply_left]
        congr 1
        exact Term.rename_eq_self fun w hw ↦
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx (h ▸ hw)) (fun h ↦ hx't (h ▸ hw))
      have hctx_ren : renameCtx σ ((x, e, A) :: Δ) = (x', e, A) :: Δ := by
        simp [renameCtx_cons, σ, hσΔ]
      exact morphEval_rename_ctx σ hctx_ren hσt Dt (morphEval_interpDeriv (renameDeriv σ Dt))
    have h4 : MorphEval (Γ := shiftCtx (e - d) Γ ++ Δ)
        (interpDeriv (syntaxModel chip) Dt)
        (Term.mkLetBox d x' s (.pair (.box e (.fvar x')) (packCtx Δ)))
        (.letBox d s t) := by
      refine Quotient.inductionOn (interpDeriv (syntaxModel chip) Dt)
        (fun ⟨td, htd⟩ hDt' ↦ ?_) hDt'
      have hty_in := HasType.mkLetBox d e ⟨Ds⟩ hDt'.hasType_in hv
      refine of_mk hty_in htd ?_
      have hpull := subst_letBox_single d e ⟨Ds⟩ hDt'.hasType_in htd hv
      have hcong := DefEq.mkLetBox_cong d e (DefEq.refl ⟨Ds⟩) (hDt'.eval td htd rfl) hv
      have hopen_close : Term.mkLetBox d x' s (Term.open1 t (.fvar x')) = .letBox d s t :=
        Term.mkLetBox_open1 hx't
      exact hpull.trans (by simpa [hopen_close] using hcong)
    exact comp_cat h1 (comp_cat (h2.defEq_right hcomm) h4)
termination_by _ _ _ D => D.size
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · have hle : (Ds i).size ≤ ∑ j : Fin (chip.arity g), (Ds j).size :=
      Finset.single_le_sum (f := fun j ↦ (Ds j).size) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  · exact lt_of_eq_of_lt (size_renameDeriv _ Dt) (by omega)
  · exact lt_of_eq_of_lt (size_renameDeriv _ Dt) (by omega)

end MorphEval

private lemma rename_swap_eq_subst (x y : Var) : ∀ (t : Term chip),
    (∀ w ∈ Term.fvSet t, w = x) →
    Term.rename (Equiv.swap x y) t = Term.subst t x (.fvar y)
  | .bvar _, _ => rfl
  | .unit, _ => rfl
  | .fvar w, hw => by
    have hwx : w = x := hw w (by simp)
    subst hwx; simp
  | .letUnit s t, hw => by
    simp only [Term.fvSet_letUnit, Finset.mem_union] at hw
    simp [rename_swap_eq_subst x y s fun w h ↦ hw w (Or.inl h),
      rename_swap_eq_subst x y t fun w h ↦ hw w (Or.inr h)]
  | .gate g ts, hw => by
    simp only [Term.rename_gate, Term.subst_gate]
    refine congrArg (Term.gate g) (funext fun i ↦ rename_swap_eq_subst x y (ts i) fun w h ↦ ?_)
    exact hw w
      (by simp only [Term.fvSet_gate, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨i, h⟩)
  | .pair s t, hw => by
    simp only [Term.fvSet_pair, Finset.mem_union] at hw
    simp [rename_swap_eq_subst x y s fun w h ↦ hw w (Or.inl h),
      rename_swap_eq_subst x y t fun w h ↦ hw w (Or.inr h)]
  | .letPair s t, hw => by
    simp only [Term.fvSet_letPair, Finset.mem_union] at hw
    simp [rename_swap_eq_subst x y s fun w h ↦ hw w (Or.inl h),
      rename_swap_eq_subst x y t fun w h ↦ hw w (Or.inr h)]
  | .box d t, hw => by
    simp [rename_swap_eq_subst x y t hw]
  | .letBox d s t, hw => by
    simp only [Term.fvSet_letBox, Finset.mem_union] at hw
    simp [rename_swap_eq_subst x y s fun w h ↦ hw w (Or.inl h),
      rename_swap_eq_subst x y t fun w h ↦ hw w (Or.inr h)]

/-- **Proposition 12 (generalized, `main.tex:549-555`)**: the interpretation of any typing
derivation `Γ ⊢ t : B` in the syntactic model `syntaxModel chip` coincides with `wrapCtxHom ht`. -/
theorem syntax_interprets_itself_ctx {Γ : Ctx chip} {t : Term chip} {B : Ty chip}
    (ht : HasType chip Γ t B) :
    interp (syntaxModel chip) ht ≫
        (eqToHom (interpTy_syntaxModel B) : SyntaxHom chip _ B) =
      wrapCtxHom ht := by
  obtain ⟨D⟩ := ht
  have hme := MorphEval.comp_cat (MorphEval.morphEval_interpDeriv D)
    (MorphEval.eqToHom_eval (interpTy_syntaxModel B) (by rw [interpTy_syntaxModel]; exact ⟨D⟩))
  have hD : interp (syntaxModel chip) ⟨D⟩ = interpDeriv (syntaxModel chip) D :=
    interp_eq_of_deriv (syntaxModel chip) D ⟨D⟩
  rw [← hD] at hme
  exact syntaxHom_eq_of_morphEval ⟨D⟩ hme

/-- **Proposition 12 ("The Syntax Interprets Itself", `main.tex:540-543`)**: for any single-variable
derivation `x :^0 A ⊢ t : B`, precomposing its interpretation in `syntaxModel chip` with the unit
isomorphism `η_A ≫ ρ_{0 ⊙ A}⁻¹` recovers the syntactic morphism `[x ⊢ t]`. -/
theorem syntax_interprets_itself {x : Var} {A B : Ty chip} {t : Term chip}
    (ht : HasType chip [(x, 0, A)] t B) :
    (eqToHom (interpTy_syntaxModel A).symm : SyntaxHom chip A _) ≫
      (syntaxModel chip).actUnit.hom.app (interpTy (syntaxModel chip) A) ≫
      (ρ_ (((syntaxModel chip).act 0).obj (interpTy (syntaxModel chip) A))).inv ≫
      interp (syntaxModel chip) ht ≫
      (eqToHom (interpTy_syntaxModel B) : SyntaxHom chip _ B) =
      SyntaxHom.mkPair x t ht := by
  have hren_ty : HasType chip [(0, 0, A)] (Term.subst t x (.fvar 0)) B :=
    ht.rename_single (y := 0)
  have hren_eq : interp (syntaxModel chip) hren_ty = interp (syntaxModel chip) ht := by
    let σ : Equiv.Perm Var := Equiv.swap x 0
    have hσ_ctx : renameCtx σ [(x, 0, A)] = [(0, 0, A)] := by simp [renameCtx_cons, σ]
    have hσ_t : Term.rename σ t = Term.subst t x (.fvar 0) :=
      rename_swap_eq_subst x 0 t fun w hw ↦ by
        rw [ht.fvSet_eq_ctxVarSet] at hw; simpa using hw
    have h' : HasType chip (renameCtx σ [(x, 0, A)]) (Term.rename σ t) B := by
      rw [hσ_ctx, hσ_t]; exact hren_ty
    have h0 := interp_rename (syntaxModel chip) σ ht h'
    have hcast := interp_cast (syntaxModel chip) hσ_ctx hσ_t h' hren_ty
    rw [hcast, h0, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  obtain ⟨D⟩ := hren_ty
  have h1 : MorphEval (Γ := [(0, 0, A)])
      (eqToHom (interpTy_syntaxModel A).symm : SyntaxHom chip A (interpTy (syntaxModel chip) A))
      (.fvar 0) (.fvar 0) :=
    MorphEval.eqToHom_eval (interpTy_syntaxModel A).symm (HasType.var 0 A)
  have h2 : MorphEval (Γ := [(0, 0, A)])
      ((syntaxModel chip).actUnit.hom.app (interpTy (syntaxModel chip) A))
      (.fvar 0) (.box 0 (.fvar 0)) := by
    have hA := interpTy_syntaxModel A
    generalize interpTy (syntaxModel chip) A = A' at hA ⊢
    subst hA
    exact MorphEval.actUnitHom (HasType.var 0 A')
  have h3 : MorphEval (Γ := [(0, 0, A)])
      (ρ_ (((syntaxModel chip).act 0).obj (interpTy (syntaxModel chip) A))).inv
      (.box 0 (.fvar 0)) (packCtx [(0, 0, A)]) := by
    have hx : HasType chip [(0, 0, A)] (.box 0 (.fvar 0))
        (((syntaxModel chip).act 0).obj (interpTy (syntaxModel chip) A)) := by
      change HasType chip [(0, 0, A)] (.box 0 (.fvar 0)) (.box 0 (interpTy (syntaxModel chip) A))
      rw [interpTy_syntaxModel]; exact hasType_box_var 0 0 A
    exact MorphEval.rightUnitorInv hx
  have h4 := MorphEval.comp_cat (MorphEval.morphEval_interpDeriv D)
    (MorphEval.eqToHom_eval (interpTy_syntaxModel B) (by rw [interpTy_syntaxModel]; exact ⟨D⟩))
  have hD : interp (syntaxModel chip) ⟨D⟩ = interpDeriv (syntaxModel chip) D :=
    interp_eq_of_deriv (syntaxModel chip) D ⟨D⟩
  rw [← hD, hren_eq] at h4
  have hall := MorphEval.comp_cat h1 (MorphEval.comp_cat h2 (MorphEval.comp_cat h3 h4))
  exact MorphEval.eq_of_fvar_zero (ht.rename_single (y := 0)) hall

/-- Injectivity of interpretation in `syntaxModel chip`: if two derivations have the same
interpretation in the syntactic model, then their terms are judgementally equal. -/
theorem defEq_of_interp_syntaxModel_eq {Γ : Ctx chip} {s t : Term chip} {B : Ty chip}
    (hs : HasType chip Γ s B) (ht : HasType chip Γ t B)
    (heq : interp (syntaxModel chip) hs = interp (syntaxModel chip) ht) :
    DefEq chip Γ s t B := by
  apply defEq_of_wrapCtxHom_eq hs ht
  rw [← syntax_interprets_itself_ctx hs, ← syntax_interprets_itself_ctx ht, heq]

end Papers.arxiv_2510_03130
