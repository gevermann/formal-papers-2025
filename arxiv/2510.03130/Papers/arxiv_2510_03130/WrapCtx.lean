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

public import Papers.arxiv_2510_03130.MorphEval
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Context Packing and Unpacking in the Syntactic Model (`main.tex:549-555`)

This module develops the dual context packing (`packCtx`) and unpacking (`wrapCtx`, `wrapCtxHom`)
operations in the syntactic model `syntaxModel chip`, proving their β-cancellation
(`defEq_wrapCtx_packCtx`), η-cancellation (`wrapCtx_packCtx_eta`), congruence (`wrapCtx_cong`),
and the uniqueness principle `syntaxHom_eq_of_morphEval` used in Proposition 12 (`SelfInterp.lean`).

## Main definitions

- `packCtx`: packs the free variables of `Γ` into a term of type `interpCtx (syntaxModel chip) Γ`.
- `wrapCtx`, `wrapCtxHom`: unpacks a variable `v :^0 [[Γ]]` into the bindings of `Γ` and runs `t`.

## Main results

- `defEq_wrapCtx_packCtx`: `(wrapCtx Γ 0 t)[0 := packCtx Γ] ≡ t`.
- `defEq_of_wrapCtxHom_eq`: `wrapCtxHom hs = wrapCtxHom ht → DefEq chip Γ s t B`.
- `wrapCtx_packCtx_eta`: `wrapCtx Γ v (u[v := packCtx Γ]) ≡ u`.
- `syntaxHom_eq_of_morphEval`: any morphism evaluating on `packCtx Γ` to `t` equals `wrapCtxHom ht`.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u

variable {chip : QuantumChip.{u}}

attribute [local instance] syntaxCat syntaxMon syntaxSym syntaxActMon syntaxActBraided

/-! ### Type and context interpretation in `syntaxModel` -/

lemma interpTy_syntaxModel : ∀ (A : Ty chip), interpTy (syntaxModel chip) A = A
  | .unit => rfl
  | .qubit _ => rfl
  | .tensor A B => congrArg₂ Ty.tensor (interpTy_syntaxModel A) (interpTy_syntaxModel B)
  | .box d A => congrArg (Ty.box d) (interpTy_syntaxModel A)

lemma interpEntry_syntaxModel (x : Var) (d : ℤ) (A : Ty chip) :
    (interpEntry (syntaxModel chip) (x, d, A) : Ty chip) = .box d A :=
  congrArg (Ty.box d) (interpTy_syntaxModel A)

lemma interpCtx_syntaxModel_nil :
    (interpCtx (syntaxModel chip) ([] : Ctx chip) : Ty chip) = .unit := rfl

lemma interpCtx_syntaxModel_cons (x : Var) (d : ℤ) (A : Ty chip) (Γ : Ctx chip) :
    (interpCtx (syntaxModel chip) ((x, d, A) :: Γ) : Ty chip) =
      .tensor (.box d A) (interpCtx (syntaxModel chip) Γ) := by
  change Ty.tensor (interpEntry (syntaxModel chip) (x, d, A))
      (interpCtx (syntaxModel chip) Γ) = _
  rw [interpEntry_syntaxModel]

/-! ### Context packing (`packCtx`) and unpacking (`wrapCtx`) -/

/-- Packs the free variables of a context `Γ` into a single term of type
`interpCtx (syntaxModel chip) Γ`. -/
@[expose] def packCtx : Ctx chip → Term chip
  | [] => .unit
  | (x, d, _) :: Γ => .pair (.box d (.fvar x)) (packCtx Γ)

lemma hasType_packCtx : ∀ {Γ : Ctx chip}, CtxValid Γ →
    HasType chip Γ (packCtx Γ) (interpCtx (syntaxModel chip) Γ)
  | [], _ => HasType.unit
  | (x, d, A) :: Γ, hv => by
    rw [interpCtx_syntaxModel_cons]
    rw [ctxValid_cons_iff] at hv
    exact HasType.pair (hasType_box_var d x A) (hasType_packCtx hv.2) (ctxValid_cons_iff.mpr hv)

lemma packCtx_fvSet : ∀ (Γ : Ctx chip), Term.fvSet (packCtx Γ) = ctxVarSet Γ
  | [] => rfl
  | (x, d, A) :: Γ => by
    simp only [packCtx, Term.fvSet, ctxVarSet, ctxVars, List.map_cons, List.toFinset_cons,
      packCtx_fvSet Γ]
    rfl

/-- Unpacks a single variable `v :^0 interpCtx (syntaxModel chip) Γ` into the bindings of `Γ`
and runs `t` (`main.tex:551-554`). -/
@[expose] def wrapCtx : Ctx chip → Var → Term chip → Term chip
  | [], v, t => .letUnit (.fvar v) t
  | (x, d, _) :: Γ, v, t =>
      let a := freshVar (ctxVarSet ((x, d, .unit) :: Γ) ∪ Term.fvSet t)
      let b := a + 1
      Term.mkLetPair a b (.fvar v) (Term.mkLetBox d x (.fvar a) (wrapCtx Γ b t))

private lemma wrapCtx_fresh_bounds {x : Var} {d : ℤ} {A : Ty chip} {Γ Θ : Ctx chip}
    {t : Term chip} (a b : ℕ)
    (ha : a = freshVar (ctxVarSet ((x, d, .unit) :: Γ) ∪ Term.fvSet t))
    (hb : b = a + 1) (hfv : Term.fvSet t = ctxVarSet (((x, d, A) :: Γ) ++ Θ)) :
    a ≠ x ∧ b ≠ x ∧ a ∉ ctxVars Γ ∧ b ∉ ctxVars Γ ∧ a ∉ ctxVars Θ ∧ b ∉ ctxVars Θ := by
  subst ha hb
  let S := ctxVarSet ((x, d, .unit) :: Γ) ∪ Term.fvSet t
  have hlt : ∀ w ∈ ctxVars (((x, d, A) :: Γ) ++ Θ), w < freshVar S := fun w hw ↦
    lt_freshVar_of_mem (Finset.mem_union_right _ (hfv ▸ mem_ctxVarSet_iff.mpr hw))
  have hx : x < freshVar S :=
    hlt x (by rw [List.cons_append, ctxVars_cons]; exact List.mem_cons_self ..)
  have hΓ : ∀ w ∈ ctxVars Γ, w < freshVar S := fun w hw ↦
    hlt w (by simp [List.cons_append, ctxVars_cons, ctxVars_append, hw])
  have hΘ : ∀ w ∈ ctxVars Θ, w < freshVar S := fun w hw ↦
    hlt w (by simp [List.cons_append, ctxVars_cons, ctxVars_append, hw])
  exact ⟨Nat.ne_of_gt hx, Nat.ne_of_gt (Nat.lt_trans hx (Nat.lt_succ_self _)),
    fun h ↦ Nat.lt_irrefl _ (hΓ _ h),
    fun h ↦ Nat.not_le_of_lt (hΓ _ h) (Nat.le_succ _),
    fun h ↦ Nat.lt_irrefl _ (hΘ _ h),
    fun h ↦ Nat.not_le_of_lt (hΘ _ h) (Nat.le_succ _)⟩

private lemma ctxValid_wrapCtx_pair {a b : Var} {A B : Ty chip} {Θ : Ctx chip}
    (hab : a ≠ b) (haΘ : a ∉ ctxVars Θ) (hbΘ : b ∉ ctxVars Θ) (hvΘ : CtxValid Θ) :
    CtxValid ([(a, 0, A)] ++ (b, 0, B) :: Θ) := by
  rw [List.singleton_append, ctxValid_cons_iff]
  refine ⟨?_, ctxValid_cons_iff.mpr ⟨hbΘ, hvΘ⟩⟩
  simp only [ctxVars_cons, List.mem_cons, not_or]
  exact ⟨hab, haΘ⟩

lemma hasType_wrapCtx_gen : ∀ (Γ : Ctx chip) {Θ : Ctx chip} (v : Var)
    {t : Term chip} {B : Ty chip},
    HasType chip (Γ ++ Θ) t B →
    v ∉ ctxVars Θ →
    HasType chip ((v, 0, (interpCtx (syntaxModel chip) Γ : Ty chip)) :: Θ) (wrapCtx Γ v t) B
  | [], Θ, v, _, _, ht, hvΘ => by
    rw [interpCtx_syntaxModel_nil]
    have hvalid : CtxValid (shiftCtx 0 [(v, 0, .unit)] ++ Θ) := by
      rw [shiftCtx_zero, List.singleton_append, ctxValid_cons_iff]
      exact ⟨hvΘ, ht.ctxValid⟩
    simpa [wrapCtx, shiftCtx_zero] using HasType.letUnit 0 (HasType.var v .unit) ht hvalid
  | (x, d, A) :: Γ, Θ, v, t, B, ht, hvΘ => by
    rw [interpCtx_syntaxModel_cons]
    dsimp only [wrapCtx]
    set S : Finset Var := ctxVarSet ((x, d, .unit) :: Γ) ∪ Term.fvSet t
    set a : ℕ := freshVar S
    set b : ℕ := a + 1
    let CΓ : Ty chip := interpCtx (syntaxModel chip) Γ
    obtain ⟨_, hbx, _, _, haΘ, hbΘ⟩ :=
      wrapCtx_fresh_bounds a b rfl rfl ht.fvSet_eq_ctxVarSet
    have ht_perm : HasType chip (Γ ++ (x, d, A) :: Θ) t B := ht.perm List.perm_middle.symm
    have hih : HasType chip ((b, 0, CΓ) :: (x, d, A) :: Θ) (wrapCtx Γ b t) B :=
      hasType_wrapCtx_gen Γ b ht_perm (by
        simp only [ctxVars_cons, List.mem_cons, not_or]; exact ⟨hbx, hbΘ⟩)
    have hbox_body : HasType chip ((x, d, A) :: (b, 0, CΓ) :: Θ) (wrapCtx Γ b t) B :=
      hih.perm (List.Perm.swap _ _ _)
    have hvΘ_ok : CtxValid Θ :=
      (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hbox_body.ctxValid).2).2
    have hbox : HasType chip ((a, 0, .box d A) :: (b, 0, CΓ) :: Θ)
        (Term.mkLetBox d x (.fvar a) (wrapCtx Γ b t)) B :=
      hasType_mkLetBox_same d (HasType.var a (.box d A)) hbox_body
        (ctxValid_wrapCtx_pair (Nat.ne_of_lt (Nat.lt_succ_self a)) haΘ hbΘ hvΘ_ok)
    have hv2 : CtxValid ([(v, 0, .tensor (.box d A) CΓ)] ++ Θ) := by
      rw [List.singleton_append, ctxValid_cons_iff]; exact ⟨hvΘ, hvΘ_ok⟩
    exact hasType_mkLetPair0 (Nat.ne_of_lt (Nat.lt_succ_self a))
      (HasType.var v (.tensor (.box d A) CΓ)) hbox hv2

lemma hasType_wrapCtx {Γ : Ctx chip} {t : Term chip} {B : Ty chip}
    (ht : HasType chip Γ t B) :
    HasType chip [(0, 0, (interpCtx (syntaxModel chip) Γ : Ty chip))] (wrapCtx Γ 0 t) B :=
  hasType_wrapCtx_gen Γ (Θ := []) 0 (by simpa using ht) (by simp)

/-- Canonical morphism `[[Γ]] ⟶ B` in `Syntax` associated to `ht : HasType chip Γ t B`
(`main.tex:549-555`). -/
@[expose] def wrapCtxHom {Γ : Ctx chip} {t : Term chip} {B : Ty chip}
    (ht : HasType chip Γ t B) :
    SyntaxHom chip (interpCtx (syntaxModel chip) Γ) B :=
  SyntaxHom.mk (wrapCtx Γ 0 t) (hasType_wrapCtx ht)

lemma wrapCtx_cong : ∀ (Γ : Ctx chip) {Θ : Ctx chip} (v : Var) {s t : Term chip} {B : Ty chip},
    DefEq chip (Γ ++ Θ) s t B →
    v ∉ ctxVars Θ →
    DefEq chip ((v, 0, (interpCtx (syntaxModel chip) Γ : Ty chip)) :: Θ)
      (wrapCtx Γ v s) (wrapCtx Γ v t) B
  | [], Θ, v, _, _, _, hst, hvΘ => by
    rw [interpCtx_syntaxModel_nil]
    have hv : CtxValid ([(v, 0, .unit)] ++ Θ) := by
      rw [List.singleton_append, ctxValid_cons_iff]; exact ⟨hvΘ, hst.hasType_left.ctxValid⟩
    simpa [wrapCtx] using defEq_letUnit0_cong (DefEq.refl (HasType.var v .unit)) hst hv
  | (x, d, A) :: Γ, Θ, v, s, t, B, hst, hvΘ => by
    rw [interpCtx_syntaxModel_cons]
    dsimp only [wrapCtx]
    have hfv_eq : Term.fvSet s = Term.fvSet t := by
      rw [hst.hasType_left.fvSet_eq_ctxVarSet, hst.hasType_right.fvSet_eq_ctxVarSet]
    rw [hfv_eq]
    set S : Finset Var := ctxVarSet ((x, d, .unit) :: Γ) ∪ Term.fvSet t
    set a : ℕ := freshVar S
    set b : ℕ := a + 1
    let CΓ : Ty chip := interpCtx (syntaxModel chip) Γ
    obtain ⟨_, hbx, _, _, haΘ, hbΘ⟩ :=
      wrapCtx_fresh_bounds a b rfl rfl hst.hasType_right.fvSet_eq_ctxVarSet
    have hih : DefEq chip ((x, d, A) :: (b, 0, CΓ) :: Θ) (wrapCtx Γ b s) (wrapCtx Γ b t) B :=
      (wrapCtx_cong Γ b (hst.perm List.perm_middle.symm)
        (by simp only [ctxVars_cons, List.mem_cons, not_or]; exact ⟨hbx, hbΘ⟩)).perm
        (List.Perm.swap _ _ _)
    have hvΘ_ok : CtxValid Θ :=
      (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hih.hasType_left.ctxValid).2).2
    have hbox : DefEq chip ((a, 0, .box d A) :: (b, 0, CΓ) :: Θ)
        (Term.mkLetBox d x (.fvar a) (wrapCtx Γ b s))
        (Term.mkLetBox d x (.fvar a) (wrapCtx Γ b t)) B :=
      defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var a (.box d A))) hih
        (ctxValid_wrapCtx_pair (Nat.ne_of_lt (Nat.lt_succ_self a)) haΘ hbΘ hvΘ_ok)
    have hv2 : CtxValid ([(v, 0, .tensor (.box d A) CΓ)] ++ Θ) := by
      rw [List.singleton_append, ctxValid_cons_iff]; exact ⟨hvΘ, hvΘ_ok⟩
    exact defEq_mkLetPair0_cong (Nat.ne_of_lt (Nat.lt_succ_self a))
      (DefEq.refl (HasType.var v (.tensor (.box d A) CΓ))) hbox hv2

lemma defEq_wrapCtx_packCtx_gen : ∀ (Γ : Ctx chip) {Θ : Ctx chip} (v : Var)
    {t : Term chip} {B : Ty chip},
    HasType chip (Γ ++ Θ) t B →
    v ∉ ctxVars Θ →
    DefEq chip (Γ ++ Θ) (Term.subst (wrapCtx Γ v t) v (packCtx Γ)) t B
  | [], Θ, v, t, B, ht, hv => by
    have hv_fv : v ∉ Term.fvSet t := by
      rw [ht.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]; simpa using hv
    simp only [wrapCtx, packCtx, Term.subst_letUnit, Term.subst_fvar, ↓reduceIte,
      Term.subst_eq_of_notMem hv_fv]
    exact DefEq.beta_unit ht
  | (x, d, A) :: Γ, Θ, v, t, B, ht, hv => by
    dsimp only [wrapCtx, packCtx]
    set S : Finset Var := ctxVarSet ((x, d, .unit) :: Γ) ∪ Term.fvSet t
    set a : ℕ := freshVar S
    set b : ℕ := a + 1
    let CΓ : Ty chip := interpCtx (syntaxModel chip) Γ
    obtain ⟨hax, hbx, haΓ, hbΓ, haΘ, hbΘ⟩ :=
      wrapCtx_fresh_bounds a b rfl rfl ht.fvSet_eq_ctxVarSet
    have ha_pack : a ∉ Term.fvSet (Term.pair (.box d (.fvar x)) (packCtx Γ)) := by
      simp only [Term.fvSet_pair, Term.fvSet_box, Term.fvSet_fvar, packCtx_fvSet,
        Finset.mem_union, Finset.mem_singleton, mem_ctxVarSet_iff, not_or]
      exact ⟨hax, haΓ⟩
    have hb_pack : b ∉ Term.fvSet (Term.pair (.box d (.fvar x)) (packCtx Γ)) := by
      simp only [Term.fvSet_pair, Term.fvSet_box, Term.fvSet_fvar, packCtx_fvSet,
        Finset.mem_union, Finset.mem_singleton, mem_ctxVarSet_iff, not_or]
      exact ⟨hbx, hbΓ⟩
    have ht_perm : HasType chip (Γ ++ (x, d, A) :: Θ) t B := ht.perm List.perm_middle.symm
    have hih_ty : HasType chip ((b, 0, CΓ) :: (x, d, A) :: Θ) (wrapCtx Γ b t) B :=
      hasType_wrapCtx_gen Γ b ht_perm (by
        simp only [ctxVars_cons, List.mem_cons, not_or]; exact ⟨hbx, hbΘ⟩)
    have hbox_body : HasType chip ((x, d, A) :: (b, 0, CΓ) :: Θ) (wrapCtx Γ b t) B :=
      hih_ty.perm (List.Perm.swap _ _ _)
    have hvΘ_ok : CtxValid Θ :=
      (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hbox_body.ctxValid).2).2
    have hbox_ty : HasType chip ((a, 0, .box d A) :: (b, 0, CΓ) :: Θ)
        (Term.mkLetBox d x (.fvar a) (wrapCtx Γ b t)) B :=
      hasType_mkLetBox_same d (HasType.var a (.box d A)) hbox_body
        (ctxValid_wrapCtx_pair (Nat.ne_of_lt (Nat.lt_succ_self a)) haΘ hbΘ hvΘ_ok)
    have hsub_outer : Term.subst
        (Term.mkLetPair a b (.fvar v) (Term.mkLetBox d x (.fvar a) (wrapCtx Γ b t))) v
        (.pair (.box d (.fvar x)) (packCtx Γ)) =
        Term.mkLetPair a b (.pair (.box d (.fvar x)) (packCtx Γ))
          (Term.mkLetBox d x (.fvar a) (wrapCtx Γ b t)) := by
      by_cases hva : v = a
      · rw [hva, Term.mkLetPair_eq, Term.subst_letPair]
        simp only [Term.subst_fvar, ↓reduceIte]
        congr 1
        refine Term.subst_eq_of_notMem fun h ↦ ?_
        exact Term.notMem_fvSet_closeRec 0 a _ (Term.fvSet_closeRec_subset 1 b _ h)
      · by_cases hvb : v = b
        · rw [hvb, Term.mkLetPair_eq, Term.subst_letPair]
          simp only [Term.subst_fvar, ↓reduceIte]
          congr 1
          exact Term.subst_eq_of_notMem (Term.notMem_fvSet_closeRec 1 b _)
        · rw [Term.subst_mkLetPair (Ne.symm hva) (Ne.symm hvb) ha_pack hb_pack]
          simp only [Term.subst_fvar, ↓reduceIte]
          congr 1
          refine Term.subst_eq_of_notMem ?_
          rw [hbox_ty.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          simp only [ctxVars_cons, List.mem_cons, not_or]
          exact ⟨hva, hvb, hv⟩
    rw [hsub_outer]
    have hvΓ : CtxValid Γ := (ctxValid_append_iff.mp (ctxValid_cons_iff.mp ht.ctxValid).2).1
    have hbeta1 : DefEq chip (((x, d, A) :: Γ) ++ Θ)
        (Term.mkLetPair a b (.pair (.box d (.fvar x)) (packCtx Γ))
          (Term.mkLetBox d x (.fvar a) (wrapCtx Γ b t)))
        (Term.subst (Term.subst (Term.mkLetBox d x (.fvar a) (wrapCtx Γ b t))
          a (.box d (.fvar x))) b (packCtx Γ)) B := by
      have h0 := defEq_beta_pair0 (Θ := Θ) a b (Nat.ne_of_lt (Nat.lt_succ_self a))
        (by simp [hbx])
        (hasType_box_var d x A) (hasType_packCtx hvΓ) hbox_ty
        (by simpa [List.singleton_append, List.cons_append] using ht.ctxValid)
      simpa [List.singleton_append, List.cons_append] using h0
    have hsub_ab : Term.subst (Term.subst (Term.mkLetBox d x (.fvar a) (wrapCtx Γ b t))
          a (.box d (.fvar x))) b (packCtx Γ) =
        Term.mkLetBox d x (.box d (.fvar x)) (Term.subst (wrapCtx Γ b t) b (packCtx Γ)) := by
      have hx_not_packΓ : x ∉ Term.fvSet (packCtx Γ) := by
        rw [packCtx_fvSet, mem_ctxVarSet_iff]
        have h1 := (ctxValid_cons_iff.mp ht.ctxValid).1
        intro h; exact h1 (ctxVars_append Γ Θ ▸ List.mem_append_left _ h)
      have h1 : Term.subst (Term.mkLetBox d x (.fvar a) (wrapCtx Γ b t)) a (.box d (.fvar x)) =
          Term.mkLetBox d x (.box d (.fvar x)) (wrapCtx Γ b t) := by
        rw [Term.mkLetBox_eq, Term.subst_letBox]
        simp only [Term.subst_fvar, ↓reduceIte]
        congr 1
        refine Term.subst_eq_of_notMem fun h ↦ ?_
        have h2 := Term.fvSet_closeRec_subset 0 x (wrapCtx Γ b t) h
        rw [hbox_body.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff] at h2
        simp only [ctxVars_cons, List.mem_cons] at h2
        rcases h2 with h2 | h2 | h2
        · exact hax h2
        · exact Nat.ne_of_lt (Nat.lt_succ_self a) h2
        · exact haΘ h2
      rw [h1, Term.subst_mkLetBox hbx.symm hx_not_packΓ]
      have hb_not_x : b ∉ Term.fvSet (.box d (.fvar x) : Term chip) := by
        simp [hbx]
      rw [Term.subst_eq_of_notMem hb_not_x]
    rw [hsub_ab] at hbeta1
    have hih := defEq_wrapCtx_packCtx_gen Γ (Θ := (x, d, A) :: Θ) b ht_perm (by
      simp only [ctxVars_cons, List.mem_cons, not_or]; exact ⟨hbx, hbΘ⟩)
    have hbeta2 : DefEq chip (((x, d, A) :: Γ) ++ Θ)
        (Term.mkLetBox d x (.box d (.fvar x)) (Term.subst (wrapCtx Γ b t) b (packCtx Γ)))
        (Term.subst (wrapCtx Γ b t) b (packCtx Γ)) B := by
      have h0 := DefEq.beta_box d d x (HasType.var x A)
        (hih.hasType_left.perm List.perm_middle)
        (by simpa [List.singleton_append, List.cons_append] using ht.ctxValid)
      simpa [Term.subst_self, List.singleton_append, List.cons_append] using h0
    exact hbeta1.trans (hbeta2.trans (hih.perm List.perm_middle))

lemma defEq_wrapCtx_packCtx {Γ : Ctx chip} {t : Term chip} {B : Ty chip}
    (ht : HasType chip Γ t B) :
    DefEq chip Γ (Term.subst (wrapCtx Γ 0 t) 0 (packCtx Γ)) t B := by
  simpa using defEq_wrapCtx_packCtx_gen Γ (Θ := []) 0 (by simpa using ht) (by simp)

lemma defEq_of_wrapCtxHom_eq {Γ : Ctx chip} {s t : Term chip} {B : Ty chip}
    (hs : HasType chip Γ s B) (ht : HasType chip Γ t B)
    (heq : wrapCtxHom hs = wrapCtxHom ht) :
    DefEq chip Γ s t B := by
  have hdef : DefEq chip [(0, 0, (interpCtx (syntaxModel chip) Γ : Ty chip))]
      (wrapCtx Γ 0 s) (wrapCtx Γ 0 t) B := Quotient.exact heq
  have hsub : DefEq chip Γ
      (Term.subst (wrapCtx Γ 0 s) 0 (packCtx Γ))
      (Term.subst (wrapCtx Γ 0 t) 0 (packCtx Γ)) B := by
    simpa [shiftCtx_zero] using
      DefEq.subst (hasType_packCtx hs.ctxValid) hdef (by simpa [shiftCtx_zero] using hs.ctxValid)
  exact (defEq_wrapCtx_packCtx hs).symm.trans (hsub.trans (defEq_wrapCtx_packCtx ht))

/-- Dual η-principle for `wrapCtx` and `packCtx`: unpacking `v` and running `u[v := packCtx Γ]`
is judgementally equal to `u`. -/
lemma wrapCtx_packCtx_eta : ∀ (Γ : Ctx chip) {Θ : Ctx chip} (v : Var)
    {u : Term chip} {B : Ty chip},
    CtxValid Γ →
    HasType chip ((v, 0, (interpCtx (syntaxModel chip) Γ : Ty chip)) :: Θ) u B →
    (∀ w ∈ ctxVars Γ, w ∉ ctxVars Θ) →
    v ∉ ctxVars Γ →
    DefEq chip ((v, 0, (interpCtx (syntaxModel chip) Γ : Ty chip)) :: Θ)
      (wrapCtx Γ v (Term.subst u v (packCtx Γ))) u B
  | [], Θ, v, u, B, _, hu, _, _ => by
    rw [interpCtx_syntaxModel_nil] at hu ⊢
    have hv_valid : CtxValid ([(v, 0, .unit)] ++ Θ) := hu.ctxValid
    have hpull : DefEq chip ((v, 0, .unit) :: Θ)
        (Term.subst u v (.letUnit (.fvar v) .unit))
        (.letUnit (.fvar v) (Term.subst u v .unit)) B := by
      have h0 := DefEq.subst_letUnit (Θ := Θ) 0 0 (HasType.var v .unit) HasType.unit hu
        (by simpa [shiftCtx_zero] using hv_valid)
      simpa [shiftCtx_zero] using h0
    have heta : DefEq chip ((v, 0, .unit) :: Θ)
        (Term.subst u v (.letUnit (.fvar v) .unit)) u B := by
      have h0 := DefEq.functionality (DefEq.eta_unit (HasType.var v .unit)) hu
        (by simpa [shiftCtx_zero] using hv_valid)
      simpa [shiftCtx_zero, Term.subst_self] using h0
    simpa [wrapCtx, packCtx] using hpull.symm.trans heta
  | (x, d, A) :: Γ, Θ, v, u, B, hv_cons, hu, hdisj, hvΓ => by
    rw [interpCtx_syntaxModel_cons] at hu ⊢
    dsimp only [wrapCtx, packCtx]
    let CΓ : Ty chip := interpCtx (syntaxModel chip) Γ
    set t : Term chip := Term.subst u v (.pair (.box d (.fvar x)) (packCtx Γ))
    set S : Finset Var := ctxVarSet ((x, d, .unit) :: Γ) ∪ Term.fvSet t
    set a : ℕ := freshVar S
    set b : ℕ := a + 1
    have hv_split := ctxValid_cons_iff.mp hv_cons
    have hvΘ_cons := ctxValid_cons_iff.mp hu.ctxValid
    have hvΘ : v ∉ ctxVars Θ := hvΘ_cons.1
    have hvΘ_ok : CtxValid Θ := hvΘ_cons.2
    have hxΘ : x ∉ ctxVars Θ := hdisj x (by simp)
    have hΓΘ : ∀ w ∈ ctxVars Γ, w ∉ ctxVars Θ := fun w hw ↦
      hdisj w (by simp only [ctxVars_cons, List.mem_cons]; right; exact hw)
    have hv_all : CtxValid (((x, d, A) :: Γ) ++ Θ) := by
      rw [ctxValid_append_iff]; exact ⟨hv_cons, hvΘ_ok, hdisj⟩
    have ht_ty : HasType chip (((x, d, A) :: Γ) ++ Θ) t B := by
      have hpack : HasType chip ((x, d, A) :: Γ) (.pair (.box d (.fvar x)) (packCtx Γ))
          (.tensor (.box d A) CΓ) := by
        have h := hasType_packCtx hv_cons
        rw [interpCtx_syntaxModel_cons] at h
        exact h
      have h0 := HasType.subst hpack hu (by simpa [shiftCtx_zero] using hv_all)
      simpa [shiftCtx_zero, t] using h0
    obtain ⟨_, hbx, _, hbΓ, haΘ, hbΘ⟩ :=
      wrapCtx_fresh_bounds a b rfl rfl ht_ty.fvSet_eq_ctxVarSet
    have hab : (a : Var) ≠ b := Nat.ne_of_lt (Nat.lt_succ_self a)
    let u'' : Term chip := Term.subst u v (.pair (.fvar a) (.fvar b))
    let u' : Term chip := Term.subst u v (.pair (.box d (.fvar x)) (.fvar b))
    have hu''_ty : HasType chip ((a, 0, .box d A) :: (b, 0, CΓ) :: Θ) u'' B := by
      have hp : HasType chip [(a, 0, .box d A), (b, 0, CΓ)]
          (.pair (.fvar a) (.fvar b)) (.tensor (.box d A) CΓ) :=
        HasType.pair (HasType.var a (.box d A)) (HasType.var b CΓ)
          (by simp [ctxValid_cons_iff, hab])
      have hv_ab : CtxValid ([(a, 0, .box d A), (b, 0, CΓ)] ++ Θ) := by
        rw [List.cons_append, List.singleton_append, ctxValid_cons_iff]
        refine ⟨?_, ctxValid_cons_iff.mpr ⟨hbΘ, hvΘ_ok⟩⟩
        simp only [ctxVars_cons, List.mem_cons, not_or]; exact ⟨hab, haΘ⟩
      simpa [shiftCtx_zero, u''] using HasType.subst hp hu (by simpa [shiftCtx_zero] using hv_ab)
    have hu'_ty : HasType chip ((b, 0, CΓ) :: (x, d, A) :: Θ) u' B := by
      have hp : HasType chip [(x, d, A), (b, 0, CΓ)]
          (.pair (.box d (.fvar x)) (.fvar b)) (.tensor (.box d A) CΓ) :=
        HasType.pair (hasType_box_var d x A) (HasType.var b CΓ)
          (by simp [ctxValid_cons_iff, hbx.symm])
      have hv_xb : CtxValid ([(x, d, A), (b, 0, CΓ)] ++ Θ) := by
        rw [List.cons_append, List.singleton_append, ctxValid_cons_iff]
        refine ⟨?_, ctxValid_cons_iff.mpr ⟨hbΘ, hvΘ_ok⟩⟩
        simp only [ctxVars_cons, List.mem_cons, not_or]; exact ⟨hbx.symm, hxΘ⟩
      have h0 : HasType chip ((x, d, A) :: (b, 0, CΓ) :: Θ) u' B := by
        simpa [shiftCtx_zero, u'] using HasType.subst hp hu (by simpa [shiftCtx_zero] using hv_xb)
      exact h0.perm (List.Perm.swap _ _ _)
    have hv_not_x : v ≠ x := fun h ↦ hvΓ (by simp [h])
    have hv_not_Γ : v ∉ ctxVars Γ := fun h ↦
      hvΓ (by simp only [ctxVars_cons, List.mem_cons]; right; exact h)
    have ht_eq_sub : t = Term.subst u' b (packCtx Γ) := by
      dsimp only [t, u']
      by_cases hbv : b = v
      · rw [hbv, Term.subst_subst_self]
        simp [hv_not_x.symm]
      · have hb_not_u : b ∉ Term.fvSet u := by
          rw [hu.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          simp only [ctxVars_cons, List.mem_cons, not_or]; exact ⟨hbv, hbΘ⟩
        have hv_not_pack : v ∉ Term.fvSet (packCtx Γ) := by
          rw [packCtx_fvSet, mem_ctxVarSet_iff]; exact hv_not_Γ
        rw [Term.subst_subst (Ne.symm hbv) hv_not_pack, Term.subst_eq_of_notMem hb_not_u]
        simp [hbx.symm]
    have hu'_eq_sub : u' = Term.subst u'' a (.box d (.fvar x)) := by
      dsimp only [u', u'']
      by_cases hav : a = v
      · rw [hav, Term.subst_subst_self]
        simp [hab.symm, ← hav]
      · have ha_not_u : a ∉ Term.fvSet u := by
          rw [hu.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          simp only [ctxVars_cons, List.mem_cons, not_or]; exact ⟨hav, haΘ⟩
        have hv_not_bx : v ∉ Term.fvSet (.box d (.fvar x) : Term chip) := by
          simp [hv_not_x]
        rw [Term.subst_subst (Ne.symm hav) hv_not_bx, Term.subst_eq_of_notMem ha_not_u]
        simp [hab.symm]
    have hstep1 : DefEq chip ((x, d, A) :: (b, 0, CΓ) :: Θ) (wrapCtx Γ b t) u' B := by
      rw [ht_eq_sub]
      have h0 := wrapCtx_packCtx_eta Γ (Θ := (x, d, A) :: Θ) b hv_split.2 hu'_ty
        (fun w hw hmem ↦ by
          simp only [ctxVars_cons, List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact hv_split.1 hw
          · exact hΓΘ w hw hmem) hbΓ
      exact h0.perm (List.Perm.swap _ _ _)
    have hstep2 : DefEq chip ((a, 0, .box d A) :: (b, 0, CΓ) :: Θ)
        (Term.mkLetBox d x (.fvar a) (wrapCtx Γ b t)) u'' B := by
      have hv_ab : CtxValid ([(a, 0, .box d A)] ++ (b, 0, CΓ) :: Θ) := by
        rw [List.singleton_append, ctxValid_cons_iff]
        refine ⟨?_, ctxValid_cons_iff.mpr ⟨hbΘ, hvΘ_ok⟩⟩
        simp only [ctxVars_cons, List.mem_cons, not_or]; exact ⟨hab, haΘ⟩
      have hcong := defEq_mkLetBox_same_cong d (DefEq.refl (HasType.var a (.box d A))) hstep1 hv_ab
      have hpull : DefEq chip ((a, 0, .box d A) :: (b, 0, CΓ) :: Θ)
          (Term.subst u'' a (Term.mkLetBox d x (.fvar a) (.box d (.fvar x))))
          (Term.mkLetBox d x (.fvar a) u') B := by
        have h0 := DefEq.subst_letBox (Θ := (b, 0, CΓ) :: Θ)
          d d 0 (HasType.var a (.box d A)) (hasType_box_var d x A) hu''_ty
          (by simp only [ctxVars_cons, List.mem_cons, not_or]; exact ⟨hbx.symm, hxΘ⟩)
          (by simpa [shiftCtx_zero, sub_self] using hv_ab)
        simpa [shiftCtx_zero, sub_self, hu'_eq_sub] using h0
      have heta : DefEq chip ((a, 0, .box d A) :: (b, 0, CΓ) :: Θ)
          (Term.subst u'' a (Term.mkLetBox d x (.fvar a) (.box d (.fvar x)))) u'' B := by
        have h0 := DefEq.functionality (DefEq.eta_box_mk d x (HasType.var a (.box d A))) hu''_ty
          (by simpa [shiftCtx_zero] using hv_ab)
        simpa [shiftCtx_zero, Term.subst_self] using h0
      exact hcong.trans (hpull.symm.trans heta)
    have hv_v : CtxValid ([(v, 0, .tensor (.box d A) CΓ)] ++ Θ) := by
      rw [List.singleton_append, ctxValid_cons_iff]; exact ⟨hvΘ, hvΘ_ok⟩
    have hcong3 := defEq_mkLetPair0_cong hab
      (DefEq.refl (HasType.var v (.tensor (.box d A) CΓ))) hstep2 hv_v
    have hpull3 : DefEq chip ((v, 0, .tensor (.box d A) CΓ) :: Θ)
        (Term.subst u v (Term.mkLetPair a b (.fvar v) (.pair (.fvar a) (.fvar b))))
        (Term.mkLetPair a b (.fvar v) u'') B := by
      have h0 := DefEq.subst_letPair (Θ := Θ) 0 0 hab
        (HasType.var v (.tensor (.box d A) CΓ))
        (HasType.pair (HasType.var a (.box d A)) (HasType.var b CΓ)
          (by simp [ctxValid_cons_iff, hab]))
        hu haΘ hbΘ (by simpa [shiftCtx_zero] using hv_v)
      simpa [shiftCtx_zero, u''] using h0
    have heta3 : DefEq chip ((v, 0, .tensor (.box d A) CΓ) :: Θ)
        (Term.subst u v (Term.mkLetPair a b (.fvar v) (.pair (.fvar a) (.fvar b)))) u B := by
      have h0 := DefEq.functionality
        (DefEq.eta_pair_mk hab (HasType.var v (.tensor (.box d A) CΓ)))
        hu (by simpa [shiftCtx_zero] using hv_v)
      simpa [shiftCtx_zero, Term.subst_self] using h0
    exact hcong3.trans (hpull3.symm.trans heta3)

private lemma subst_wrapCtx_var {Γ : Ctx chip} {t : Term chip} {B : Ty chip}
    (ht : HasType chip Γ t B) {v : Var}
    (hv_ab : ∀ x d A Γ', Γ = (x, d, A) :: Γ' →
      freshVar (ctxVarSet ((x, d, .unit) :: Γ') ∪ Term.fvSet t) + 1 < v) :
    Term.subst (wrapCtx Γ v t) v (.fvar 0) = wrapCtx Γ 0 t := by
  cases Γ with
  | nil =>
    have hv_not : v ∉ Term.fvSet t := by
      rw [ht.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]; simp
    simp [wrapCtx, Term.subst_eq_of_notMem hv_not]
  | cons e Γ' =>
    rcases e with ⟨x, d, A⟩
    dsimp only [wrapCtx]
    set a : ℕ := freshVar (ctxVarSet ((x, d, .unit) :: Γ') ∪ Term.fvSet t)
    set b : ℕ := a + 1
    let CΓ' : Ty chip := interpCtx (syntaxModel chip) Γ'
    have hlt_v : b < v := hv_ab x d A Γ' rfl
    have hav : (a : Var) ≠ v := Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self a) hlt_v)
    have hbv : (b : Var) ≠ v := Nat.ne_of_lt hlt_v
    have ha0 : (a : Var) ≠ 0 := Nat.ne_of_gt (Nat.succ_pos _)
    have hb0 : (b : Var) ≠ 0 := Nat.ne_of_gt (Nat.succ_pos _)
    rw [Term.subst_mkLetPair hav hbv (by simp [ha0]) (by simp [hb0])]
    simp only [Term.subst_fvar, ↓reduceIte]
    congr 1
    have hbody_ty : HasType chip [(a, 0, .box d A), (b, 0, CΓ')]
        (Term.mkLetBox d x (.fvar a) (wrapCtx Γ' b t)) B := by
      have hlt_a : ∀ w ∈ ctxVars ((x, d, A) :: Γ'), w < a := fun w hw ↦
        lt_freshVar_of_mem (Finset.mem_union_right _
          (ht.fvSet_eq_ctxVarSet ▸ mem_ctxVarSet_iff.mpr hw))
      have hbx : (b : Var) ≠ x :=
        Nat.ne_of_gt (Nat.lt_trans (hlt_a x (by simp)) (Nat.lt_succ_self a))
      have hperm : HasType chip (Γ' ++ [(x, d, A)]) t B :=
        ht.perm (List.perm_append_comm (l₁ := [(x, d, A)]))
      have hih : HasType chip [(x, d, A), (b, 0, CΓ')] (wrapCtx Γ' b t) B :=
        (hasType_wrapCtx_gen Γ' (Θ := [(x, d, A)]) b hperm
          (by simp [hbx])).perm (List.Perm.swap _ _ _)
      have hab : (a : Var) ≠ b := Nat.ne_of_lt (Nat.lt_succ_self a)
      exact hasType_mkLetBox_same d (HasType.var a (.box d A)) hih
        (by simp [ctxValid_cons_iff, hab])
    refine Term.subst_eq_of_notMem fun h ↦ ?_
    rw [hbody_ty.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff] at h
    simp only [ctxVars_cons, ctxVars_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact hav h.symm
    · exact hbv h.symm

/-- Uniqueness of syntactic morphisms from `MorphEval` on `packCtx Γ`. -/
lemma syntaxHom_eq_of_morphEval {Γ : Ctx chip} {t : Term chip} {B : Ty chip}
    {f : SyntaxHom chip (interpCtx (syntaxModel chip) Γ) B}
    (ht : HasType chip Γ t B)
    (hf : MorphEval (Γ := Γ) f (packCtx Γ) t) :
    f = wrapCtxHom ht := by
  refine Quotient.inductionOn f (fun ⟨u, hu⟩ hf ↦ ?_) hf
  apply SyntaxHom.sound
  have hev : DefEq chip Γ (Term.subst u 0 (packCtx Γ)) t B := hf.eval u hu rfl
  let CΓ : Ty chip := interpCtx (syntaxModel chip) Γ
  set v : ℕ := freshVar (ctxVarSet Γ ∪ {0}) + 2
  have hv_gt : ∀ w ∈ ctxVars Γ, w < v := fun w hw ↦
    Nat.lt_trans (lt_freshVar_of_mem (s := ctxVarSet Γ ∪ {0})
      (Finset.mem_union_left _ (mem_ctxVarSet_iff.mpr hw)))
      (Nat.lt_add_of_pos_right (by decide : 0 < 2))
  have hv0 : (v : Var) ≠ 0 := Nat.ne_of_gt (Nat.succ_pos _)
  have hvΓ : v ∉ ctxVars Γ := fun h ↦ Nat.lt_irrefl v (hv_gt v h)
  have hv_ab : ∀ x d A Γ', Γ = (x, d, A) :: Γ' →
      freshVar (ctxVarSet ((x, d, .unit) :: Γ') ∪ Term.fvSet t) + 1 < v := by
    intro x d A Γ' hΓ
    have hS : ctxVarSet ((x, d, .unit) :: Γ') ∪ Term.fvSet t = ctxVarSet Γ := by
      rw [ht.fvSet_eq_ctxVarSet, hΓ]
      ext w; simp
    rw [hS]
    have hle : freshVar (ctxVarSet Γ) ≤ freshVar (ctxVarSet Γ ∪ {0}) :=
      freshVar_mono Finset.subset_union_left
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hle 1)
      (Nat.lt_succ_self (freshVar (ctxVarSet Γ ∪ {0}) + 1))
  have hu' : HasType chip [(0, 0, CΓ)] u B := hu
  have hu_v : HasType chip [(v, 0, CΓ)] (Term.subst u 0 (.fvar v)) B :=
    hu'.rename_single (y := v)
  have hsub_uv : Term.subst (Term.subst u 0 (.fvar v)) v (packCtx Γ) = Term.subst u 0 (packCtx Γ) :=
    Term.subst_subst_fvar_fresh (by rw [hu'.fvSet_eq_ctxVarSet]; simp [hv0])
  have heta : DefEq chip [(v, 0, CΓ)]
      (wrapCtx Γ v (Term.subst u 0 (packCtx Γ))) (Term.subst u 0 (.fvar v)) B := by
    rw [← hsub_uv]
    exact wrapCtx_packCtx_eta Γ (Θ := []) v ht.ctxValid hu_v (by simp) hvΓ
  have hcong : DefEq chip [(v, 0, CΓ)]
      (wrapCtx Γ v (Term.subst u 0 (packCtx Γ))) (wrapCtx Γ v t) B :=
    wrapCtx_cong Γ (Θ := []) v (by simpa using hev) (by simp)
  have hdef_v : DefEq chip [(v, 0, CΓ)] (Term.subst u 0 (.fvar v)) (wrapCtx Γ v t) B :=
    heta.symm.trans hcong
  have hback : DefEq chip [(0, 0, CΓ)]
      (Term.subst (Term.subst u 0 (.fvar v)) v (.fvar 0))
      (Term.subst (wrapCtx Γ v t) v (.fvar 0)) B := by
    simpa [shiftCtx_zero] using
      DefEq.subst (HasType.var 0 CΓ) hdef_v (by simp [ctxValid_cons_iff])
  have hlhs : Term.subst (Term.subst u 0 (.fvar v)) v (.fvar 0) = u := by
    rw [Term.subst_subst_fvar_fresh (by rw [hu'.fvSet_eq_ctxVarSet]; simp [hv0]),
      Term.subst_self]
  have hrhs : Term.subst (wrapCtx Γ v t) v (.fvar 0) = wrapCtx Γ 0 t :=
    subst_wrapCtx_var ht hv_ab
  simpa [hlhs, hrhs] using hback

end Papers.arxiv_2510_03130
