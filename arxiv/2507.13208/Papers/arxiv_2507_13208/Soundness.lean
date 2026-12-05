module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Besik Dundua, Temur Kutsia, "Higher-Order
   Pattern Unification Modulo Similarity Relations", arXiv:2507.13208 (v1),
   https://arxiv.org/abs/2507.13208. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13208.SoundnessHelpers

import Mathlib.Tactic

/-!
# Soundness of `varelimsu`, `StepSU`, and `hopsu`

This module formalizes the soundness of variable elimination (`varElimStep_sound`,
`varelimsu_sound`), **Lemma 1** (`stepsu_sound`), and
**Theorem 3** (`hopsu_sound`) from Section 3
(`TR-DK-Fuzzy-hopu.tex`, lines 534–608) of Dundua and Kutsia (`arXiv:2507.13208v1`).

## Main declarations

- `etaLongBetaNorm_compPatternSubst`, `unifDegree_subst_patternSubst`: compatibility of pattern
  substitution composition and unification degree under $\eta$-long $\beta$-normalization.
- `varElimStep_sound`, `varelimsu_sound`: crisp $\alpha\beta\eta$-soundness of `VarElimStep`
  and `varelimsu`.
- `stepsu_sound`: **Lemma 1**, single-step soundness of
  `StepSU` under the Gödel T-norm `TNorm.godel`.
- `hopsu_sound`: **Theorem 3**, soundness of `hopsu` establishing
  that every computed answer `(\sigma, \mathrm{deg})` is an `(R, \mu)`-unifier of the input with
  degree `\mathrm{deg} \ge \mu`.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 3 (`\label{lem:soundness:stepsu}`, lines 534–592): `varElimStep_sound`,
  `varelimsu_sound`, `stepsu_sound`.
- Section 3 (`\label{thm:soundness:hopsu}`, lines 594–608): `hopsu_sound`.

## Formalization Notes

None in this module.
-/

universe u v w

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

/-! ### Unification Degree and Substitution Composition Helpers -/

section DegreeHelpers

variable {B : Type u} {F : Type v} {V : Type w}

lemma PatternUnifProb.toUnifProb_nil {sig : Signature B F V} :
    PatternUnifProb.toUnifProb ([] : PatternUnifProb sig) = [] := rfl

lemma PatternUnifProb.toUnifProb_cons {sig : Signature B F V}
    (eq : PatternUnifEq sig) (P : PatternUnifProb sig) :
    PatternUnifProb.toUnifProb (eq :: P) = eq.toUnifEq :: P.toUnifProb := rfl

lemma PatternUnifProb.toUnifProb_append {sig : Signature B F V}
    (P₁ P₂ : PatternUnifProb sig) :
    PatternUnifProb.toUnifProb (P₁ ++ P₂) = P₁.toUnifProb ++ P₂.toUnifProb :=
  List.map_append

private lemma PatternUnifProb.toUnifProb_def {sig : Signature B F V}
    (P : PatternUnifProb sig) :
    P.toUnifProb = P.map PatternUnifEq.toUnifEq := rfl

private lemma PatternUnifEq.toUnifEq_lhs_def {sig : Signature B F V}
    (eq : PatternUnifEq sig) : eq.toUnifEq.lhs = eq.lhs.toTerm := rfl

private lemma PatternUnifEq.toUnifEq_rhs_def {sig : Signature B F V}
    (eq : PatternUnifEq sig) : eq.toUnifEq.rhs = eq.rhs.toTerm := rfl

lemma unifDegree_nil [DecidableEq B] (T : TNorm) (R_A : FuzzyRel (HeadAtom F V))
    {sig : Signature B F V} {σ : Subst B F V} (hσ : IsWellTypedSubst sig σ) :
    unifDegree T R_A ([] : UnifProb sig) hσ = 1 :=
  rfl

lemma unifDegree_cons [DecidableEq B] (T : TNorm) (R_A : FuzzyRel (HeadAtom F V))
    {sig : Signature B F V} (eq : UnifEq sig) (P : UnifProb sig)
    {σ : Subst B F V} (hσ : IsWellTypedSubst sig σ) :
    unifDegree T R_A (eq :: P) hσ =
      T (termSim T R_A (hasType_subst hσ eq.lhs_wt) (hasType_subst hσ eq.rhs_wt))
        (unifDegree T R_A P hσ) :=
  rfl

lemma unifDegree_append [DecidableEq B] (T : TNorm) (R_A : FuzzyRel (HeadAtom F V))
    {sig : Signature B F V} (P₁ P₂ : UnifProb sig)
    {σ : Subst B F V} (hσ : IsWellTypedSubst sig σ) :
    unifDegree T R_A (P₁ ++ P₂) hσ =
      T (unifDegree T R_A P₁ hσ) (unifDegree T R_A P₂ hσ) := by
  induction P₁ with
  | nil => simp [unifDegree_nil, T.one_left]
  | cons eq P₁ ih =>
    rw [List.cons_append, unifDegree_cons, unifDegree_cons, ih, T.assoc]

lemma unifDegree_irrel [DecidableEq B] (T : TNorm) (R_A : FuzzyRel (HeadAtom F V))
    {sig : Signature B F V} (P : UnifProb sig) {σ : Subst B F V}
    (h₁ h₂ : IsWellTypedSubst sig σ) :
    unifDegree T R_A P h₁ = unifDegree T R_A P h₂ := by
  rw [Subsingleton.elim h₁ h₂]

lemma unifDegree_congr_subst [DecidableEq B] (T : TNorm) (R_A : FuzzyRel (HeadAtom F V))
    {sig : Signature B F V} (P : UnifProb sig) {σ₁ σ₂ : Subst B F V}
    (h₁ : IsWellTypedSubst sig σ₁) (h₂ : IsWellTypedSubst sig σ₂) (heq : σ₁ = σ₂) :
    unifDegree T R_A P h₁ = unifDegree T R_A P h₂ := by
  subst heq
  rw [Subsingleton.elim h₁ h₂]

private lemma etaLongBetaNorm_cast_ty {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t : Term B F V} {τ₁ τ₂ : SimpleType B} (heq : τ₁ = τ₂)
    (ht₁ : HasType sig Γ t τ₁) (ht₂ : HasType sig Γ t τ₂) :
    etaLongBetaNorm ht₁ = etaLongBetaNorm ht₂ := by
  subst heq
  exact etaLongBetaNorm_irrel ht₁ ht₂

private lemma etaLongBetaNorm_cast_ctx_ty {sig : Signature B F V}
    {Γ₁ Γ₂ : List (SimpleType B)} {t : Term B F V} {τ₁ τ₂ : SimpleType B}
    (hΓ : Γ₁ = Γ₂) (hτ : τ₁ = τ₂)
    (ht₁ : HasType sig Γ₁ t τ₁) (ht₂ : HasType sig Γ₂ t τ₂) :
    etaLongBetaNorm ht₁ = etaLongBetaNorm ht₂ := by
  subst hΓ
  subst hτ
  exact etaLongBetaNorm_irrel ht₁ ht₂

lemma termSim_congr_eta [DecidableEq B] (T : TNorm) (R_A : FuzzyRel (HeadAtom F V))
    {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t₁ t₂ t₁' t₂' : Term B F V} {τ₁ τ₂ τ₁' τ₂' : SimpleType B}
    (ht₁ : HasType sig Γ t₁ τ₁) (ht₂ : HasType sig Γ t₂ τ₂)
    (ht₁' : HasType sig Γ t₁' τ₁') (ht₂' : HasType sig Γ t₂' τ₂')
    (h₁ : etaLongBetaNorm ht₁ = etaLongBetaNorm ht₁')
    (h₂ : etaLongBetaNorm ht₂ = etaLongBetaNorm ht₂') :
    termSim T R_A ht₁ ht₂ = termSim T R_A ht₁' ht₂' := by
  change normalTermSim T R_A (etaLongBetaNorm ht₁) (etaLongBetaNorm ht₂) =
    normalTermSim T R_A (etaLongBetaNorm ht₁') (etaLongBetaNorm ht₂')
  rw [h₁, h₂]

lemma etaLongBetaNorm_compPatternSubst {sig : Signature B F V}
    {φ ϑ : PatternSubst B F V} (hφ : IsWellTypedPatternSubst sig φ)
    (hϑ : IsWellTypedPatternSubst sig ϑ) (X : V) :
    etaLongBetaNorm ((hφ.comp hϑ).toSubst X) =
      etaLongBetaNorm ((hφ.toSubst.comp hϑ.toSubst) X) := by
  have hL : (compPatternSubst φ ϑ).toSubst X = match φ X with
      | some u => (u.subst ϑ).toTerm
      | none => ϑ.toSubst X := by
    simp only [PatternSubst.toSubst_apply, compPatternSubst_apply]
    cases φ X <;> rfl
  have hR : (compSubst φ.toSubst ϑ.toSubst) X = match φ X with
      | some u => u.toTerm.subst ϑ.toSubst
      | none => ϑ.toSubst X := by
    simp only [compSubst_apply, PatternSubst.toSubst_apply]
    cases φ X <;> rfl
  cases h : φ X with
  | none =>
    refine etaLongBetaNorm_congr_term ?_ _ _
    rw [hL, hR, h]
  | some u =>
    have hcongrL := etaLongBetaNorm_congr_term (by rw [hL, h])
      ((hφ.comp hϑ).toSubst X) ((hφ X u h).subst hϑ).toTerm_hasType
    have hcongrR := etaLongBetaNorm_congr_term (by rw [hR, h])
      ((hφ.toSubst.comp hϑ.toSubst) X) (hasType_subst hϑ.toSubst (hφ X u h).toTerm_hasType)
    exact hcongrL.trans ((etaLongBetaNorm_toTerm_subst hϑ (hφ X u h)).trans hcongrR.symm)

lemma unifDegree_subst_patternSubst [DecidableEq B] (T : TNorm) (R_A : FuzzyRel (HeadAtom F V))
    {sig : Signature B F V} {ϑ : PatternSubst B F V}
    (hwt : IsWellTypedPatternSubst sig ϑ) (hpat : IsPatternPatternSubst ϑ)
    (P : PatternUnifProb sig) {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ) :
    unifDegree T R_A (PatternUnifProb.subst hwt hpat P).toUnifProb hτ =
      unifDegree T R_A P.toUnifProb (hwt.toSubst.comp hτ) := by
  induction P with
  | nil => rfl
  | cons eq P ih =>
    change unifDegree T R_A
        (PatternUnifProb.toUnifProb (eq.subst hwt hpat :: PatternUnifProb.subst hwt hpat P)) hτ =
      unifDegree T R_A (PatternUnifProb.toUnifProb (eq :: P)) (hwt.toSubst.comp hτ)
    rw [PatternUnifProb.toUnifProb_cons, PatternUnifProb.toUnifProb_cons,
      unifDegree_cons, unifDegree_cons]
    have hsim :
        termSim T R_A (hasType_subst hτ (eq.subst hwt hpat).toUnifEq.lhs_wt)
          (hasType_subst hτ (eq.subst hwt hpat).toUnifEq.rhs_wt) =
        termSim T R_A (hasType_subst (hwt.toSubst.comp hτ) eq.toUnifEq.lhs_wt)
          (hasType_subst (hwt.toSubst.comp hτ) eq.toUnifEq.rhs_wt) :=
      termSim_congr_eta T R_A _ _ _ _
        (etaLongBetaNorm_subst_patternSubst hwt hτ eq.lhs_wt)
        (etaLongBetaNorm_subst_patternSubst hwt hτ eq.rhs_wt)
    rw [hsim, ih]

end DegreeHelpers

/-! ### `instBVar` Identities for `VE1`, `VE2`, and `SV` -/

section PatternRuleIdentities

variable {B : Type u} {F : Type v} {V : Type w}

private lemma liftInLams_bvar_def (xs : List ℕ) (τs : List (SimpleType B)) (i : ℕ) :
    (HeadAtom.bvar (F := F) (V := V) i).liftInLams xs τs =
      .bvar (τs.length - 1 - xs.idxOf i) := rfl

private lemma liftInLams_const_def (xs : List ℕ) (τs : List (SimpleType B)) (c : F) :
    (HeadAtom.const (V := V) c).liftInLams xs τs = .const c := rfl

private lemma instIdx_def (xs : List ℕ) (i : ℕ) :
    NipkowTerm.instIdx xs i =
      if h : i < xs.length then xs[xs.length - 1 - i] else i - xs.length := rfl

private lemma ve1Term_def (xs : List ℕ) (τs : List (SimpleType B)) (a : HeadAtom F V)
    (σs : List (SimpleType B)) (Hs : List V) (hHs_len : Hs.length = σs.length) :
    ve1Term xs τs a σs Hs hHs_len =
      NipkowTerm.lams τs
        (.rigid (a.liftInLams xs τs)
          (List.ofFn fun k : Fin σs.length ↦
            NipkowTerm.etaExpandFlex (Hs[k.1]'(by omega)) (List.range τs.length).reverse
              σs[k.1])) := rfl

private lemma posInBoundVars_def (xs zs : List ℕ) :
    posInBoundVars xs zs = zs.map (fun z ↦ xs.length - 1 - xs.idxOf z) := rfl

private lemma instIdx_liftInLams {xs : List ℕ} {τs : List (SimpleType B)}
    (hlen : xs.length = τs.length) {a : HeadAtom F V} (hin : a.inContext xs) :
    match a.liftInLams xs τs with
    | .bvar j => NipkowTerm.instIdx xs j =
        match a with
        | .bvar i => i
        | _ => j
    | .const c => a = .const c
    | .fvar X => a = .fvar X := by
  cases a with
  | const c => rfl
  | fvar _ => exact False.elim hin
  | bvar i =>
    rw [liftInLams_bvar_def]
    dsimp only
    have hidx_lt : xs.idxOf i < xs.length := List.idxOf_lt_length_iff.mpr hin
    have hilt : τs.length - 1 - xs.idxOf i < xs.length := by omega
    rw [instIdx_def, dite_eq_left hilt]
    have hsub : xs.length - 1 - (τs.length - 1 - xs.idxOf i) = xs.idxOf i := by omega
    simp_rw [hsub]
    exact List.getElem_idxOf hidx_lt

private lemma instBVar_lams (xs : List ℕ) (Δ : List (SimpleType B)) (body : NipkowTerm B F V) :
    NipkowTerm.instBVar xs (NipkowTerm.lams Δ body) =
      NipkowTerm.lams Δ (NipkowTerm.instBVar
        (xs.map (· + Δ.length) ++ (List.range Δ.length).reverse) body) := by
  induction Δ generalizing xs with
  | nil => simp
  | cons τ Δ ih =>
    simp only [NipkowTerm.lams_cons, NipkowTerm.instBVar_lam, ih, List.length_cons,
      List.map_append, List.map_map, List.map_singleton, Nat.zero_add, List.append_assoc]
    congr 3
    congr 1
    · congr 1; funext x; dsimp; omega
    · rw [List.range_succ, List.reverse_append]
      rfl

private lemma instIdx_shift_range_left (xs : List ℕ) (r y : ℕ) (hy : y < xs.length) :
    NipkowTerm.instIdx (xs.map (· + r) ++ (List.range r).reverse) (y + r) =
      xs[xs.length - 1 - y] + r := by
  have hlen : (xs.map (· + r) ++ (List.range r).reverse).length = xs.length + r := by simp
  have hilt : y + r < (xs.map (· + r) ++ (List.range r).reverse).length := by omega
  rw [instIdx_def, dite_eq_left hilt]
  have hsub : (xs.map (· + r) ++ (List.range r).reverse).length - 1 - (y + r) =
      xs.length - 1 - y := by omega
  have hlt_xs : xs.length - 1 - y < (xs.map (· + r)).length := by simp; omega
  simp_rw [hsub]
  rw [List.getElem_append_left hlt_xs, List.getElem_map]

private lemma instIdx_shift_range_right (xs : List ℕ) (r i : ℕ) (hi : i < r) :
    NipkowTerm.instIdx (xs.map (· + r) ++ (List.range r).reverse) i = i := by
  have hlen : (xs.map (· + r) ++ (List.range r).reverse).length = xs.length + r := by simp
  have hilt : i < (xs.map (· + r) ++ (List.range r).reverse).length := by omega
  rw [instIdx_def, dite_eq_left hilt]
  have hpos : (xs.map (· + r) ++ (List.range r).reverse).length - 1 - i =
      xs.length + (r - 1 - i) := by omega
  simp_rw [hpos]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_map, show xs.length + (r - 1 - i) - xs.length = r - 1 - i by omega,
    List.getElem_reverse, List.length_range, List.getElem_range]
  omega

private lemma instBVar_etaExpandFlex_range (H : V) (xs : List ℕ) (σ : SimpleType B) :
    NipkowTerm.instBVar xs (NipkowTerm.etaExpandFlex (F := F) H (List.range xs.length).reverse σ) =
      NipkowTerm.etaExpandFlex H xs σ := by
  simp only [NipkowTerm.etaExpandFlex_def, instBVar_lams, NipkowTerm.instBVar_flex]
  congr 2
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  simp only [List.length_map, List.length_append, List.length_reverse, List.length_range] at hk₁ hk₂
  rw [List.getElem_map]
  rcases Nat.lt_or_ge k xs.length with hlt | hge
  · simp only [List.getElem_append, List.length_map, List.length_reverse, List.length_range,
      dite_eq_left hlt, List.getElem_map, List.getElem_reverse, List.getElem_range]
    exact (instIdx_shift_range_left xs σ.argTypes.length (xs.length - 1 - k) (by omega)).trans
      (by congr 2; omega)
  · have hnot : ¬ k < xs.length := Nat.not_lt.mpr hge
    simp only [List.getElem_append, List.length_map, List.length_reverse, List.length_range,
      dite_eq_right hnot, List.getElem_reverse, List.getElem_range]
    exact instIdx_shift_range_right xs σ.argTypes.length (σ.argTypes.length - 1 - (k - xs.length))
      (by omega)

private lemma ve1Term_subst_lhs [DecidableEq V] {xs : List ℕ} {τs : List (SimpleType B)}
    (hlen_xs : xs.length = τs.length) {a : HeadAtom F V} (hin : a.inContext xs)
    {σs : List (SimpleType B)} {Hs : List V} (hHs_len : Hs.length = σs.length)
    (F₀ : V) :
    (NipkowTerm.flex (B := B) F₀ xs).subst
        (singlePatternSubst F₀ (ve1Term xs τs a σs Hs hHs_len)) =
      .rigid a (List.ofFn fun k : Fin σs.length ↦
        NipkowTerm.etaExpandFlex (Hs[k.1]'(by omega)) xs σs[k.1]) := by
  rw [NipkowTerm.subst_flex, singlePatternSubst_apply, ite_eq_left rfl, ve1Term_def]
  dsimp only
  rw [hlen_xs, NipkowTerm.stripLams_lams]
  have hhead := instIdx_liftInLams hlen_xs hin
  cases a with
  | fvar _ => exact False.elim hin
  | const c =>
    rw [liftInLams_const_def, NipkowTerm.instBVar_rigid_const, NipkowTerm.rigid.injEq]
    refine ⟨rfl, List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_⟩
    simp only [List.getElem_map, List.getElem_ofFn, ← hlen_xs]
    exact instBVar_etaExpandFlex_range _ xs _
  | bvar i =>
    rw [liftInLams_bvar_def] at hhead ⊢
    rw [NipkowTerm.instBVar_rigid_bvar, hhead, NipkowTerm.rigid.injEq]
    refine ⟨rfl, List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_⟩
    simp only [List.getElem_map, List.getElem_ofFn, ← hlen_xs]
    exact instBVar_etaExpandFlex_range _ xs _

private lemma posInBoundVars_map_instIdx_left (xs zs : List ℕ) (hsub : ∀ z ∈ zs, z ∈ xs) :
    (posInBoundVars xs zs).map (NipkowTerm.instIdx xs) = zs := by
  rw [posInBoundVars_def, List.map_map]
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  simp only [List.length_map] at hk₁
  simp only [List.getElem_map, Function.comp_apply]
  have hmem : zs[k] ∈ xs := hsub zs[k] (List.getElem_mem hk₂)
  have hidx : xs.idxOf zs[k] < xs.length := List.idxOf_lt_length_iff.mpr hmem
  have hilt : xs.length - 1 - xs.idxOf zs[k] < xs.length := by omega
  rw [instIdx_def, dite_eq_left hilt]
  have hsub_idx : xs.length - 1 - (xs.length - 1 - xs.idxOf zs[k]) = xs.idxOf zs[k] := by omega
  simp_rw [hsub_idx]
  exact List.getElem_idxOf hidx

private lemma posInBoundVars_commonPosVars_map_instIdx_right {xs ys : List ℕ}
    (hxs : xs.Nodup) (hlen : xs.length = ys.length) :
    (posInBoundVars xs (commonPosVars xs ys)).map (NipkowTerm.instIdx ys) =
      commonPosVars xs ys := by
  rw [posInBoundVars_def, List.map_map]
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  simp only [List.length_map] at hk₁
  simp only [List.getElem_map, Function.comp_apply]
  obtain ⟨i, hi₁, _, hxs_i, hys_i⟩ :=
    commonPosVars_mem_iff.mp (List.getElem_mem hk₂)
  have hidx_eq : xs.idxOf (commonPosVars xs ys)[k] = i := by
    rw [← hxs_i]
    exact List.Nodup.idxOf_getElem hxs i hi₁
  rw [hidx_eq]
  have hilt : xs.length - 1 - i < ys.length := by omega
  rw [instIdx_def, dite_eq_left hilt]
  have hsub : ys.length - 1 - (xs.length - 1 - i) = i := by omega
  simp_rw [hsub]
  exact hys_i

end PatternRuleIdentities

/-! ### Crisp Soundness of `VarElimStep` and `varelimsu` -/

section VarElimSoundness

variable {B : Type u} {F : Type v} {V : Type w}

private lemma lhsVars_cons_def [DecidableEq V] {sig : Signature B F V}
    (e : PatternUnifEq sig) (Q : PatternUnifProb sig) :
    PatternUnifProb.lhsVars (e :: Q) = e.lhs.toTerm.fv ∪ Q.lhsVars := rfl

private lemma rhsVars_cons_def [DecidableEq V] {sig : Signature B F V}
    (e : PatternUnifEq sig) (Q : PatternUnifProb sig) :
    PatternUnifProb.rhsVars (e :: Q) = e.rhs.toTerm.fv ∪ Q.rhsVars := rfl

private lemma ve1SubEqs_def {sig : Signature B F V} (eq : PatternUnifEq sig) (xs : List ℕ)
    (hxs_nodup : xs.Nodup) {τs : List (SimpleType B)} (hlen_xs : xs.length = τs.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), eq.ctx[xs[k]]? = some (τs[k]'(hlen_xs ▸ hk)))
    (ss : List (NipkowTerm B F V)) (σs : List (SimpleType B))
    (hlen_ss : ss.length = σs.length)
    (hss : ∀ (k : ℕ) (hk : k < ss.length), ss[k].WellTyped sig eq.ctx (σs[k]'(hlen_ss ▸ hk)))
    (hss_pat : ∀ u ∈ ss, IsNipkowPattern u)
    (Hs : List V) (hHs_len : Hs.length = σs.length)
    (hHs_ty : ∀ (k : ℕ) (hk : k < Hs.length), sig.varType Hs[k] = (σs.map (mkArrow τs))[k]?) :
    ve1SubEqs eq xs hxs_nodup hlen_xs hxs ss σs hlen_ss hss hss_pat Hs hHs_len hHs_ty =
      List.ofFn fun k : Fin ss.length ↦
        { ctx := eq.ctx
          lhs := NipkowTerm.etaExpandFlex (Hs[k.1]'(by omega)) xs (σs[k.1]'(by omega))
          rhs := ss[k.1]
          ty := σs[k.1]'(by omega)
          lhs_wt := by
            have htyk := hHs_ty k.1 (by omega)
            rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map, Option.some.injEq]
              at htyk
            exact NipkowTerm.WellTyped.etaExpandFlex htyk hlen_xs hxs
          rhs_wt := hss k.1 k.2
          lhs_pat := IsNipkowPattern.etaExpandFlex _ hxs_nodup _
          rhs_pat := hss_pat ss[k.1] (List.getElem_mem k.2) } :=
  rfl

private lemma ve2Subst_apply [DecidableEq V] (F₀ G₀ : V) (tF tG : NipkowTerm B F V) (X : V) :
    ve2Subst F₀ G₀ tF tG X = if X = F₀ then some tF else if X = G₀ then some tG else none :=
  rfl

private lemma projFlexTerm_def (F : Type v) (xs : List ℕ) (τs : List (SimpleType B))
    (H : V) (zs : List ℕ) :
    projFlexTerm F xs τs H zs = NipkowTerm.lams τs (.flex H (posInBoundVars xs zs)) := rfl

private lemma varelimsu_fix_def [DecidableEq V] (sig : Signature B F V) :
    varelimsu sig =
      @WellFounded.fix (PatternUnifProb sig)
        (fun _ ↦ PatternSubst B F V → Finset V →
          PatternUnifProb sig × PatternSubst B F V × Finset V)
        (InvImage Multiset.IsDershowitzMannaLT PatternUnifProb.rhsSizeMultiset)
        (InvImage.wf PatternUnifProb.rhsSizeMultiset Multiset.wellFounded_isDershowitzMannaLT)
        (fun Q rec φ avoid ↦
          match varelimStepDet sig (Q, φ, avoid) with
          | none => (Q, φ, avoid)
          | some ⟨s', hstep⟩ => rec s'.1 (varElimStep_measure_lt hstep) s'.2.1 s'.2.2) :=
  rfl

/-- Unfolding equation for `varelimsu`. -/
lemma varelimsu_eq [DecidableEq V] (sig : Signature B F V)
    (Q : PatternUnifProb sig) (φ : PatternSubst B F V) (avoid : Finset V) :
    varelimsu sig Q φ avoid =
      match varelimStepDet sig (Q, φ, avoid) with
      | none => (Q, φ, avoid)
      | some ⟨s', _⟩ => varelimsu sig s'.1 s'.2.1 s'.2.2 := by
  rw [varelimsu_fix_def]
  have hfix := congrFun (congrFun (@WellFounded.fix_eq (PatternUnifProb sig)
    (fun _ ↦ PatternSubst B F V → Finset V →
      PatternUnifProb sig × PatternSubst B F V × Finset V)
    (InvImage Multiset.IsDershowitzMannaLT PatternUnifProb.rhsSizeMultiset)
    (InvImage.wf PatternUnifProb.rhsSizeMultiset Multiset.wellFounded_isDershowitzMannaLT)
    (fun Q rec φ avoid ↦
      match varelimStepDet sig (Q, φ, avoid) with
      | none => (Q, φ, avoid)
      | some ⟨s', hstep⟩ => rec s'.1 (varElimStep_measure_lt hstep) s'.2.1 s'.2.2) Q) φ) avoid
  rw [hfix]
  cases varelimStepDet sig (Q, φ, avoid) <;> rfl

private lemma mem_lhsVars_of_mem [DecidableEq V] {sig : Signature B F V} :
    ∀ {Q : PatternUnifProb sig} {e : PatternUnifEq sig}, e ∈ Q → e.lhs.toTerm.fv ⊆ Q.lhsVars
  | [], _, he => by cases he
  | e' :: Q, e, he => by
    rw [lhsVars_cons_def]
    rcases List.mem_cons.mp he with rfl | he
    · exact Finset.subset_union_left
    · exact (mem_lhsVars_of_mem he).trans Finset.subset_union_right

private lemma mem_rhsVars_of_mem [DecidableEq V] {sig : Signature B F V} :
    ∀ {Q : PatternUnifProb sig} {e : PatternUnifEq sig}, e ∈ Q → e.rhs.toTerm.fv ⊆ Q.rhsVars
  | [], _, he => by cases he
  | e' :: Q, e, he => by
    rw [rhsVars_cons_def]
    rcases List.mem_cons.mp he with rfl | he
    · exact Finset.subset_union_left
    · exact (mem_rhsVars_of_mem he).trans Finset.subset_union_right

private lemma rigid_eval_etaLongBetaNorm_eq {sig : Signature B F V} {Γ : List (SimpleType B)}
    {a : HeadAtom F V} (hr : IsRigid a) {σs : List (SimpleType B)} {δ : B}
    (ha : a.hasType sig Γ (mkArrow σs (.base δ)))
    {ts₁ ts₂ : List (NipkowTerm B F V)} (hlen₁ : ts₁.length = σs.length)
    (hlen₂ : ts₂.length = σs.length)
    (hts₁ : ∀ (k : ℕ) (hk : k < ts₁.length), ts₁[k].WellTyped sig Γ (σs[k]'(hlen₁ ▸ hk)))
    (hts₂ : ∀ (k : ℕ) (hk : k < ts₂.length), ts₂[k].WellTyped sig Γ (σs[k]'(hlen₂ ▸ hk)))
    (hwt₁ : NipkowTerm.WellTyped sig Γ (.rigid a ts₁) (.base δ))
    (hwt₂ : NipkowTerm.WellTyped sig Γ (.rigid a ts₂) (.base δ))
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    (heq_args : ∀ (k : ℕ) (hk₁ : k < ts₁.length) (hk₂ : k < ts₂.length),
      etaLongBetaNorm (hasType_subst hτ (hts₁ k hk₁).toTerm_hasType) =
        etaLongBetaNorm (hasType_subst hτ (hts₂ k hk₂).toTerm_hasType)) :
    etaLongBetaNorm (hasType_subst hτ hwt₁.toTerm_hasType) =
      etaLongBetaNorm (hasType_subst hτ hwt₂.toTerm_hasType) := by
  have hfa₁ : List.Forall₂ (HasType sig Γ) (ts₁.map NipkowTerm.toTerm) σs := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hlen₁], fun k hk₁ _ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact (hts₁ k (by simpa using hk₁)).toTerm_hasType
  have hfa₂ : List.Forall₂ (HasType sig Γ) (ts₂.map NipkowTerm.toTerm) σs := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hlen₂], fun k hk₁ _ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact (hts₂ k (by simpa using hk₁)).toTerm_hasType
  cases a with
  | fvar _ => exact False.elim hr
  | const c =>
    have hc : sig.constType c = mkArrow σs (.base δ) := ha
    obtain ⟨args₁, hL, hrel₁⟩ := etaLongBetaNorm_subst_const_apps hτ hc hfa₁
    obtain ⟨args₂, hR, hrel₂⟩ := etaLongBetaNorm_subst_const_apps hτ hc hfa₂
    have hL' : etaLongBetaNorm (hasType_subst hτ hwt₁.toTerm_hasType) = .neutral (.const c) args₁ :=
      (etaLongBetaNorm_congr_term (by simp) _ _).trans hL
    have hR' : etaLongBetaNorm (hasType_subst hτ hwt₂.toTerm_hasType) = .neutral (.const c) args₂ :=
      (etaLongBetaNorm_congr_term (by simp) _ _).trans hR
    rw [hL', hR']
    congr 1
    have hlen_a₁ : args₁.length = σs.length := hrel₁.length_eq.symm.trans (by simp [hlen₁])
    have hlen_a₂ : args₂.length = σs.length := hrel₂.length_eq.symm.trans (by simp [hlen₂])
    refine List.ext_getElem (hlen_a₁.trans hlen_a₂.symm) fun k hk₁ hk₂ ↦ ?_
    have hk_ts₁ : k < ts₁.length := by omega
    have hk_ts₂ : k < ts₂.length := by omega
    obtain ⟨τ₁, ht₁, heq₁⟩ := (List.forall₂_iff_get.mp hrel₁).2 k (by simpa using hk_ts₁) hk₁
    obtain ⟨τ₂, ht₂, heq₂⟩ := (List.forall₂_iff_get.mp hrel₂).2 k (by simpa using hk_ts₂) hk₂
    simp only [List.get_eq_getElem, List.getElem_map] at ht₁ heq₁ ht₂ heq₂
    have hτ₁ : τ₁ = σs[k]'(hlen₁ ▸ hk_ts₁) := ht₁.unique (hts₁ k hk_ts₁).toTerm_hasType
    have hτ₂ : τ₂ = σs[k]'(hlen₂ ▸ hk_ts₂) := ht₂.unique (hts₂ k hk_ts₂).toTerm_hasType
    subst hτ₁; subst hτ₂
    exact heq₁.trans ((etaLongBetaNorm_irrel (hasType_subst hτ ht₁)
      (hasType_subst hτ (hts₁ k hk_ts₁).toTerm_hasType)).trans
      ((heq_args k hk_ts₁ hk_ts₂).trans ((etaLongBetaNorm_irrel
        (hasType_subst hτ (hts₂ k hk_ts₂).toTerm_hasType) (hasType_subst hτ ht₂)).trans
          heq₂.symm)))
  | bvar i =>
    have hi : Γ[i]? = some (mkArrow σs (.base δ)) := ha
    obtain ⟨args₁, hL, hrel₁⟩ := etaLongBetaNorm_subst_bvar_apps hτ hi hfa₁
    obtain ⟨args₂, hR, hrel₂⟩ := etaLongBetaNorm_subst_bvar_apps hτ hi hfa₂
    have hL' : etaLongBetaNorm (hasType_subst hτ hwt₁.toTerm_hasType) = .neutral (.bvar i) args₁ :=
      (etaLongBetaNorm_congr_term (by simp) _ _).trans hL
    have hR' : etaLongBetaNorm (hasType_subst hτ hwt₂.toTerm_hasType) = .neutral (.bvar i) args₂ :=
      (etaLongBetaNorm_congr_term (by simp) _ _).trans hR
    rw [hL', hR']
    congr 1
    have hlen_a₁ : args₁.length = σs.length := hrel₁.length_eq.symm.trans (by simp [hlen₁])
    have hlen_a₂ : args₂.length = σs.length := hrel₂.length_eq.symm.trans (by simp [hlen₂])
    refine List.ext_getElem (hlen_a₁.trans hlen_a₂.symm) fun k hk₁ hk₂ ↦ ?_
    have hk_ts₁ : k < ts₁.length := by omega
    have hk_ts₂ : k < ts₂.length := by omega
    obtain ⟨τ₁, ht₁, heq₁⟩ := (List.forall₂_iff_get.mp hrel₁).2 k (by simpa using hk_ts₁) hk₁
    obtain ⟨τ₂, ht₂, heq₂⟩ := (List.forall₂_iff_get.mp hrel₂).2 k (by simpa using hk_ts₂) hk₂
    simp only [List.get_eq_getElem, List.getElem_map] at ht₁ heq₁ ht₂ heq₂
    have hτ₁ : τ₁ = σs[k]'(hlen₁ ▸ hk_ts₁) := ht₁.unique (hts₁ k hk_ts₁).toTerm_hasType
    have hτ₂ : τ₂ = σs[k]'(hlen₂ ▸ hk_ts₂) := ht₂.unique (hts₂ k hk_ts₂).toTerm_hasType
    subst hτ₁; subst hτ₂
    exact heq₁.trans ((etaLongBetaNorm_irrel (hasType_subst hτ ht₁)
      (hasType_subst hτ (hts₁ k hk_ts₁).toTerm_hasType)).trans
      ((heq_args k hk_ts₁ hk_ts₂).trans ((etaLongBetaNorm_irrel
        (hasType_subst hτ (hts₂ k hk_ts₂).toTerm_hasType) (hasType_subst hτ ht₂)).trans
          heq₂.symm)))

/-- Single-step crisp soundness of `VarElimStep` under `VarElimInv`. -/
theorem varElimStep_sound [DecidableEq V] {sig : Signature B F V}
    {V₀ avoid₀ : Finset V} {k : ℕ}
    {Q Q' : PatternUnifProb sig} {φ φ' : PatternSubst B F V} {avoid avoid' : Finset V}
    (hinv : VarElimInv sig V₀ avoid₀ k Q φ avoid)
    (hstep : VarElimStep sig (Q, φ, avoid) (Q', φ', avoid')) :
    ∃ (ϑ : PatternSubst B F V) (hwt : IsWellTypedPatternSubst sig ϑ),
      IsPatternPatternSubst ϑ ∧
      φ' = compPatternSubst φ ϑ ∧
      ∀ {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ),
        (∀ e ∈ Q', etaLongBetaNorm (hasType_subst hτ e.lhs_wt.toTerm_hasType) =
          etaLongBetaNorm (hasType_subst hτ e.rhs_wt.toTerm_hasType)) →
        (∀ e ∈ Q, etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) e.lhs_wt.toTerm_hasType) =
          etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) e.rhs_wt.toTerm_hasType)) := by
  cases hstep with
  | @abs eq Q₀ _ _ τ₁ τ' lhs' rhs' hlhs hrhs hty hlhs_wt hrhs_wt hlhs_pat hrhs_pat =>
    have hwt_id : IsWellTypedPatternSubst sig idPatternSubst :=
      fun _ _ h ↦ by simp [idPatternSubst_apply] at h
    refine ⟨idPatternSubst, hwt_id, fun _ _ h ↦ by simp [idPatternSubst_apply] at h, ?_, ?_⟩
    · funext X
      simp only [compPatternSubst_apply, idPatternSubst_apply]
      cases φ X with
      | none => rfl
      | some u => simp
    · intro τ hτ hQ' e he
      have hcomp_id : compSubst idPatternSubst.toSubst τ = τ := by
        funext X; simp [compSubst_apply, PatternSubst.toSubst_apply, idPatternSubst_apply]
      rcases List.mem_cons.mp he with heq | he
      · let eq' : PatternUnifEq sig := ⟨τ₁ :: eq.ctx, lhs', rhs', τ',
          hlhs_wt, hrhs_wt, hlhs_pat, hrhs_pat⟩
        have heq' := hQ' eq' List.mem_cons_self
        have hL₀ :
            etaLongBetaNorm (hasType_subst (hwt_id.toSubst.comp hτ) e.lhs_wt.toTerm_hasType) =
            etaLongBetaNorm (hasType_subst (hwt_id.toSubst.comp hτ) eq.lhs_wt.toTerm_hasType) := by
          subst heq; rfl
        have hR₀ :
            etaLongBetaNorm (hasType_subst (hwt_id.toSubst.comp hτ) e.rhs_wt.toTerm_hasType) =
            etaLongBetaNorm (hasType_subst (hwt_id.toSubst.comp hτ) eq.rhs_wt.toTerm_hasType) := by
          subst heq; rfl
        have hL_cast :
            etaLongBetaNorm (hasType_subst (hwt_id.toSubst.comp hτ) eq.lhs_wt.toTerm_hasType) =
            etaLongBetaNorm (hasType_subst hτ (HasType.lam hlhs_wt.toTerm_hasType)) :=
          (etaLongBetaNorm_congr_term
            (by rw [show compSubst idPatternSubst.toSubst τ = τ from hcomp_id,
              hlhs, NipkowTerm.toTerm_lam])
            (hasType_subst (hwt_id.toSubst.comp hτ) eq.lhs_wt.toTerm_hasType)
            (hasType_subst hτ (hty ▸ HasType.lam hlhs_wt.toTerm_hasType))).trans
              (etaLongBetaNorm_cast_ty hty _ _)
        have hR_cast :
            etaLongBetaNorm (hasType_subst (hwt_id.toSubst.comp hτ) eq.rhs_wt.toTerm_hasType) =
            etaLongBetaNorm (hasType_subst hτ (HasType.lam hrhs_wt.toTerm_hasType)) :=
          (etaLongBetaNorm_congr_term
            (by rw [show compSubst idPatternSubst.toSubst τ = τ from hcomp_id,
              hrhs, NipkowTerm.toTerm_lam])
            (hasType_subst (hwt_id.toSubst.comp hτ) eq.rhs_wt.toTerm_hasType)
            (hasType_subst hτ (hty ▸ HasType.lam hrhs_wt.toTerm_hasType))).trans
              (etaLongBetaNorm_cast_ty hty _ _)
        rw [hL₀, hR₀, hL_cast, hR_cast,
          etaLongBetaNorm_subst_lam hτ hlhs_wt.toTerm_hasType,
          etaLongBetaNorm_subst_lam hτ hrhs_wt.toTerm_hasType]
        exact congrArg (NormalTerm.lam τ₁) heq'
      · have heq' := hQ' e (List.mem_cons_of_mem _ he)
        have hL_c := etaLongBetaNorm_congr_term (by rw [hcomp_id])
          (hasType_subst (hwt_id.toSubst.comp hτ) e.lhs_wt.toTerm_hasType)
          (hasType_subst hτ e.lhs_wt.toTerm_hasType)
        have hR_c := etaLongBetaNorm_congr_term (by rw [hcomp_id])
          (hasType_subst (hwt_id.toSubst.comp hτ) e.rhs_wt.toTerm_hasType)
          (hasType_subst hτ e.rhs_wt.toTerm_hasType)
        exact hL_c.trans (heq'.trans hR_c.symm)
  | @ve1 eq Q₀ _ _ F₀ xs τs δ a ss σs Hs hlhs hrhs hty hF hlen_xs hxs hr ha hin hlen_ss hss
      hHs_len _ _ hHs_ty hxs_nodup hss_pat =>
    let t₁ := ve1Term xs τs a σs Hs hHs_len
    let ϑ := singlePatternSubst F₀ t₁
    have hwt : IsWellTypedPatternSubst sig ϑ := by
      intro X t ht
      simp only [ϑ, singlePatternSubst_apply] at ht
      split_ifs at ht with hX
      subst hX; cases ht; rw [hF]
      exact ve1Term_wellTyped hlen_xs hxs hr ha hin Hs hHs_len hHs_ty
    have hpat : IsPatternPatternSubst ϑ := by
      intro X t ht
      simp only [ϑ, singlePatternSubst_apply] at ht
      split_ifs at ht with hX
      subst hX; cases ht
      exact ve1Term_isNipkowPattern hr σs Hs hHs_len
    obtain ⟨_, _, hflexs, hcard, hdisj, _⟩ := hinv
    have hcard' : (insert F₀ Q₀.lhsVars).card = Q₀.length + 1 := by
      have hc := hcard
      rw [lhsVars_cons_def, hlhs, nipkowTerm_toTerm_fv_flex, Finset.singleton_union,
        List.length_cons] at hc
      exact hc
    have hF₀_not_Q₀_lhs : F₀ ∉ Q₀.lhsVars := by
      intro hmem
      have h1 := hcard'; rw [Finset.insert_eq_of_mem hmem] at h1
      have hle := PatternUnifProb.lhsVars_card_le fun e he ↦ hflexs e (List.mem_cons_of_mem _ he)
      omega
    have hF₀_not_rhs : F₀ ∉ eq.rhs.toTerm.fv ∧ F₀ ∉ Q₀.rhsVars := by
      have hdis := Finset.disjoint_left.mp hdisj (by
        rw [lhsVars_cons_def, hlhs, nipkowTerm_toTerm_fv_flex]
        exact Finset.mem_union_left _ (Finset.mem_singleton_self _))
      rw [rhsVars_cons_def, Finset.mem_union, not_or] at hdis
      exact hdis
    refine ⟨ϑ, hwt, hpat, rfl, fun {τ} hτ hQ' e he ↦ ?_⟩
    have hcomp_agree : ∀ {t : Term B F V}, F₀ ∉ t.fv →
        t.subst (compSubst ϑ.toSubst τ) = t.subst τ := fun {t} hnot ↦
      subst_eq_of_eqOn_fv fun X hX ↦ by
        have hXF : X ≠ F₀ := fun h ↦ hnot (h ▸ hX)
        simp [compSubst_apply, PatternSubst.toSubst_apply, ϑ, singlePatternSubst_apply, hXF]
    rcases List.mem_cons.mp he with heq | he
    · have hL₀ :
          etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) e.lhs_wt.toTerm_hasType) =
          etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) eq.lhs_wt.toTerm_hasType) := by
        subst heq; rfl
      have hR₀ :
          etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) e.rhs_wt.toTerm_hasType) =
          etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) eq.rhs_wt.toTerm_hasType) := by
        subst heq; rfl
      rw [hL₀, hR₀, ← etaLongBetaNorm_subst_patternSubst hwt hτ eq.lhs_wt]
      have hR_eq :
          etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) eq.rhs_wt.toTerm_hasType) =
          etaLongBetaNorm (hasType_subst hτ eq.rhs_wt.toTerm_hasType) :=
        etaLongBetaNorm_congr_term (hcomp_agree hF₀_not_rhs.1) _ _
      rw [hR_eq]
      let ts₁ : List (NipkowTerm B F V) := List.ofFn fun k : Fin σs.length ↦
        NipkowTerm.etaExpandFlex (Hs[k.1]'(by omega)) xs σs[k.1]
      have hts₁_eq : eq.lhs.subst ϑ = .rigid a ts₁ := by
        rw [hlhs]; exact ve1Term_subst_lhs hlen_xs hin hHs_len F₀
      have hts₁_wt : ∀ (k : ℕ) (hk : k < ts₁.length),
          ts₁[k].WellTyped sig eq.ctx
            (σs[k]'(by simp only [ts₁, List.length_ofFn] at hk; exact hk)) := by
        intro k hk
        simp only [ts₁, List.length_ofFn] at hk
        simp only [ts₁, List.getElem_ofFn]
        have htyk := hHs_ty k (by omega)
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map, Option.some.injEq] at htyk
        exact NipkowTerm.WellTyped.etaExpandFlex htyk hlen_xs hxs
      have hwt_ts₁ : NipkowTerm.WellTyped sig eq.ctx (.rigid a ts₁) (.base δ) :=
        NipkowTerm.WellTyped.rigid hr ha (by simp [ts₁]) hts₁_wt
      have hwt_ss : NipkowTerm.WellTyped sig eq.ctx (.rigid a ss) (.base δ) :=
        NipkowTerm.WellTyped.rigid hr ha hlen_ss hss
      have hL_cast :
          etaLongBetaNorm (hasType_subst hτ (eq.lhs_wt.subst hwt).toTerm_hasType) =
          etaLongBetaNorm (hasType_subst hτ (hty ▸ hwt_ts₁.toTerm_hasType)) :=
        etaLongBetaNorm_congr_term (congrArg (Term.subst τ ∘ NipkowTerm.toTerm) hts₁_eq)
          (hasType_subst hτ (eq.lhs_wt.subst hwt).toTerm_hasType)
          (hasType_subst hτ (hty ▸ hwt_ts₁.toTerm_hasType))
      have hL_irrel :
          etaLongBetaNorm (hasType_subst hτ (eq.lhs_wt.subst hwt).toTerm_hasType) =
          etaLongBetaNorm (hasType_subst hτ hwt_ts₁.toTerm_hasType) :=
        hL_cast.trans (etaLongBetaNorm_cast_ty hty _ _)
      have hR_cast :
          etaLongBetaNorm (hasType_subst hτ eq.rhs_wt.toTerm_hasType) =
          etaLongBetaNorm (hasType_subst hτ (hty ▸ hwt_ss.toTerm_hasType)) :=
        etaLongBetaNorm_congr_term (congrArg (Term.subst τ ∘ NipkowTerm.toTerm) hrhs)
          (hasType_subst hτ eq.rhs_wt.toTerm_hasType)
          (hasType_subst hτ (hty ▸ hwt_ss.toTerm_hasType))
      have hR_irrel :
          etaLongBetaNorm (hasType_subst hτ eq.rhs_wt.toTerm_hasType) =
          etaLongBetaNorm (hasType_subst hτ hwt_ss.toTerm_hasType) :=
        hR_cast.trans (etaLongBetaNorm_cast_ty hty _ _)
      rw [hL_irrel, hR_irrel]
      refine rigid_eval_etaLongBetaNorm_eq hr ha (by simp [ts₁]) hlen_ss hts₁_wt hss
        hwt_ts₁ hwt_ss hτ fun k hk₁ hk₂ ↦ ?_
      simp only [ts₁, List.length_ofFn] at hk₁
      let subEq := (ve1SubEqs eq xs hxs_nodup hlen_xs hxs ss σs hlen_ss hss hss_pat
        Hs hHs_len hHs_ty)[k]'(by rw [ve1SubEqs_def]; simp [hk₂])
      have hsub_mem : subEq ∈ ve1SubEqs eq xs hxs_nodup hlen_xs hxs ss σs hlen_ss hss
          hss_pat Hs hHs_len hHs_ty ++ Q₀ :=
        List.mem_append_left Q₀ (List.getElem_mem _)
      have hsub_eq := hQ' subEq hsub_mem
      have hsubL : subEq.lhs = ts₁[k]'(by simp [ts₁, hk₁]) := by
        dsimp only [subEq]; simp [ve1SubEqs_def, ts₁]
      have hsubR : subEq.rhs = ss[k]'hk₂ := by
        dsimp only [subEq]; simp [ve1SubEqs_def]
      have hsub_ctx : subEq.ctx = eq.ctx := by dsimp only [subEq]; simp [ve1SubEqs_def]
      have hsub_ty : subEq.ty = σs[k]'hk₁ := by dsimp only [subEq]; simp [ve1SubEqs_def]
      have hL_sub :
          etaLongBetaNorm (hasType_subst hτ
            (hts₁_wt k (by simp only [ts₁, List.length_ofFn]; exact hk₁)).toTerm_hasType) =
          etaLongBetaNorm (hasType_subst hτ subEq.lhs_wt.toTerm_hasType) := by
        have ht1 := hasType_subst hτ
          (hts₁_wt k (by simp only [ts₁, List.length_ofFn]; exact hk₁)).toTerm_hasType
        have ht2 := hasType_subst hτ (hsub_ctx ▸ hsub_ty ▸ subEq.lhs_wt.toTerm_hasType)
        have hc := etaLongBetaNorm_congr_term
          (congrArg (Term.subst τ ∘ NipkowTerm.toTerm) hsubL.symm) ht1 ht2
        exact hc.trans (etaLongBetaNorm_cast_ctx_ty hsub_ctx.symm
          hsub_ty.symm ht2 (hasType_subst hτ subEq.lhs_wt.toTerm_hasType))
      have hR_sub :
          etaLongBetaNorm (hasType_subst hτ subEq.rhs_wt.toTerm_hasType) =
          etaLongBetaNorm (hasType_subst hτ (hss k hk₂).toTerm_hasType) := by
        have ht1 := hasType_subst hτ (hsub_ctx ▸ hsub_ty ▸ subEq.rhs_wt.toTerm_hasType)
        have ht2 := hasType_subst hτ (hss k hk₂).toTerm_hasType
        have hc := etaLongBetaNorm_congr_term
          (congrArg (Term.subst τ ∘ NipkowTerm.toTerm) hsubR) ht1 ht2
        exact (etaLongBetaNorm_cast_ctx_ty (by rw [hsub_ctx]) hsub_ty
          (hasType_subst hτ subEq.rhs_wt.toTerm_hasType) ht1).trans hc
      exact hL_sub.trans (hsub_eq.trans hR_sub)
    · have hF₀_eL : F₀ ∉ e.lhs.toTerm.fv := fun h ↦ hF₀_not_Q₀_lhs (mem_lhsVars_of_mem he h)
      have hF₀_eR : F₀ ∉ e.rhs.toTerm.fv := fun h ↦ hF₀_not_rhs.2 (mem_rhsVars_of_mem he h)
      have heq' := hQ' e (List.mem_append_right _ he)
      exact (etaLongBetaNorm_congr_term (hcomp_agree hF₀_eL) _ _).trans
        (heq'.trans (etaLongBetaNorm_congr_term (hcomp_agree hF₀_eR).symm _ _))
  | @ve2 eq Q₀ _ _ F₀ G₀ xs ys τs σs δ H hlhs hrhs _ hF_ne_G _ hlen_xs _ hlen_ys _ hwt hpat =>
    let zs := commonBoundVars xs ys
    let ϑ := ve2Subst F₀ G₀ (projFlexTerm F xs τs H zs) (projFlexTerm F ys σs H zs)
    refine ⟨ϑ, hwt, hpat, rfl, fun {τ} hτ hQ' e he ↦ ?_⟩
    rcases List.mem_cons.mp he with heq | he
    · have hL₀ :
          etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) e.lhs_wt.toTerm_hasType) =
          etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) eq.lhs_wt.toTerm_hasType) := by
        subst heq; rfl
      have hR₀ :
          etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) e.rhs_wt.toTerm_hasType) =
          etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) eq.rhs_wt.toTerm_hasType) := by
        subst heq; rfl
      rw [hL₀, hR₀, ← etaLongBetaNorm_subst_patternSubst hwt hτ eq.lhs_wt,
        ← etaLongBetaNorm_subst_patternSubst hwt hτ eq.rhs_wt]
      have hsub_lhs : eq.lhs.subst ϑ = .flex H zs := by
        rw [hlhs, NipkowTerm.subst_flex]
        have hϑF : ϑ F₀ = some (projFlexTerm F xs τs H zs) := by
          dsimp only [ϑ]; rw [ve2Subst_apply, ite_eq_left rfl]
        rw [hϑF, projFlexTerm_def]
        simp only [hlen_xs, NipkowTerm.stripLams_lams, NipkowTerm.instBVar_flex,
          NipkowTerm.flex.injEq, true_and]
        exact posInBoundVars_map_instIdx_left xs zs fun z hz ↦ (commonBoundVars_mem_iff.mp hz).1
      have hsub_rhs : eq.rhs.subst ϑ = .flex H zs := by
        rw [hrhs, NipkowTerm.subst_flex]
        have hϑG : ϑ G₀ = some (projFlexTerm F ys σs H zs) := by
          dsimp only [ϑ]; rw [ve2Subst_apply, ite_eq_right hF_ne_G.symm, ite_eq_left rfl]
        rw [hϑG, projFlexTerm_def]
        simp only [hlen_ys, NipkowTerm.stripLams_lams, NipkowTerm.instBVar_flex,
          NipkowTerm.flex.injEq, true_and]
        exact posInBoundVars_map_instIdx_left ys zs fun z hz ↦ (commonBoundVars_mem_iff.mp hz).2
      exact etaLongBetaNorm_congr_term
        (congrArg (Term.subst τ ∘ NipkowTerm.toTerm) (hsub_lhs.trans hsub_rhs.symm)) _ _
    · rw [← etaLongBetaNorm_subst_patternSubst hwt hτ e.lhs_wt,
        ← etaLongBetaNorm_subst_patternSubst hwt hτ e.rhs_wt]
      exact hQ' (e.subst hwt hpat) (List.mem_map_of_mem he)

private theorem varelimsu_sound_aux [DecidableEq V] (sig : Signature B F V)
    (V₀ avoid₀ : Finset V) (k : ℕ) :
    ∀ (Q : PatternUnifProb sig) (φ : PatternSubst B F V) (avoid : Finset V)
      (hinv : VarElimInv sig V₀ avoid₀ k Q φ avoid),
      let res := varelimsu sig Q φ avoid
      ∃ (ψ : PatternSubst B F V) (hwt : IsWellTypedPatternSubst sig ψ),
        IsPatternPatternSubst ψ ∧
        (∀ X, etaLongBetaNorm ((varelimsu_inv sig V₀ avoid₀ k Q φ avoid hinv).1.toSubst X) =
          etaLongBetaNorm ((hinv.1.comp hwt).toSubst X)) ∧
        ∀ {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ),
          (∀ e ∈ res.1, etaLongBetaNorm (hasType_subst hτ e.lhs_wt.toTerm_hasType) =
            etaLongBetaNorm (hasType_subst hτ e.rhs_wt.toTerm_hasType)) →
          (∀ e ∈ Q, etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) e.lhs_wt.toTerm_hasType) =
            etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) e.rhs_wt.toTerm_hasType)) := by
  intro Q
  induction Q using (InvImage.wf PatternUnifProb.rhsSizeMultiset
    Multiset.wellFounded_isDershowitzMannaLT).induction with
  | h Q ih =>
    intro φ avoid hinv
    have hres_def := varelimsu_eq sig Q φ avoid
    cases hdet : varelimStepDet sig (Q, φ, avoid) with
    | none =>
      have hve : varelimsu sig Q φ avoid = (Q, φ, avoid) := by rw [hres_def, hdet]
      have hwt_id : IsWellTypedPatternSubst sig idPatternSubst :=
        fun _ _ h ↦ by simp [idPatternSubst_apply] at h
      refine ⟨idPatternSubst, hwt_id, fun _ _ h ↦ by simp [idPatternSubst_apply] at h, ?_, ?_⟩
      · intro X
        refine etaLongBetaNorm_congr_term ?_ _ _
        simp only [PatternSubst.toSubst_apply, hve, compPatternSubst_apply]
        cases φ X with
        | none => rfl
        | some u => simp only [NipkowTerm.subst_id]
      · intro τ hτ hQ e he
        change ∀ e ∈ (varelimsu sig Q φ avoid).1, _ at hQ
        rw [hve] at hQ
        have hcomp_id : compSubst idPatternSubst.toSubst τ = τ := by
          funext X; simp [compSubst_apply, PatternSubst.toSubst_apply, idPatternSubst_apply]
        have hL_c := etaLongBetaNorm_congr_term (by rw [hcomp_id])
          (hasType_subst (hwt_id.toSubst.comp hτ) e.lhs_wt.toTerm_hasType)
          (hasType_subst hτ e.lhs_wt.toTerm_hasType)
        have hR_c := etaLongBetaNorm_congr_term (by rw [hcomp_id])
          (hasType_subst (hwt_id.toSubst.comp hτ) e.rhs_wt.toTerm_hasType)
          (hasType_subst hτ e.rhs_wt.toTerm_hasType)
        exact hL_c.trans ((hQ e he).trans hR_c.symm)
    | some p =>
      rcases p with ⟨s', hstep⟩
      have hve : varelimsu sig Q φ avoid = varelimsu sig s'.1 s'.2.1 s'.2.2 := by
        rw [hres_def, hdet]
      have hinv' := varElimStep_inv hinv hstep
      obtain ⟨ϑ, hwt_ϑ, hpat_ϑ, hφ', hstep_sound⟩ := varElimStep_sound hinv hstep
      obtain ⟨ψ', hwt_ψ', hpat_ψ', hres_eq, hih_sound⟩ :=
        ih s'.1 (varElimStep_measure_lt hstep) s'.2.1 s'.2.2 hinv'
      let ψ := compPatternSubst ϑ ψ'
      have hwt_ψ : IsWellTypedPatternSubst sig ψ := hwt_ϑ.comp hwt_ψ'
      have hpat_ψ : IsPatternPatternSubst ψ :=
        IsPatternPatternSubst.comp hwt_ϑ hpat_ϑ hwt_ψ' hpat_ψ'
      refine ⟨ψ, hwt_ψ, hpat_ψ, ?_, ?_⟩
      · intro X
        have h1 := hres_eq X
        have h0 : etaLongBetaNorm ((varelimsu_inv sig V₀ avoid₀ k Q φ avoid hinv).1.toSubst X) =
            etaLongBetaNorm
              ((varelimsu_inv sig V₀ avoid₀ k s'.1 s'.2.1 s'.2.2 hinv').1.toSubst X) :=
          etaLongBetaNorm_congr_term (by rw [hve]) _ _
        have h2 : etaLongBetaNorm ((hinv'.1.comp hwt_ψ').toSubst X) =
            etaLongBetaNorm (((hinv.1.comp hwt_ϑ).comp hwt_ψ').toSubst X) :=
          etaLongBetaNorm_congr_term (by rw [hφ']) _ _
        have h3 := etaLongBetaNorm_compPatternSubst (hinv.1.comp hwt_ϑ) hwt_ψ' X
        have h5 : etaLongBetaNorm (hasType_subst hwt_ψ'.toSubst
            ((hinv.1.comp hwt_ϑ).toSubst X)) =
          etaLongBetaNorm (hasType_subst hwt_ψ'.toSubst
            ((hinv.1.toSubst.comp hwt_ϑ.toSubst) X)) :=
          etaLongBetaNorm_subst_congr hwt_ψ'.toSubst _ _
            (etaLongBetaNorm_compPatternSubst hinv.1 hwt_ϑ X)
        have h6 : etaLongBetaNorm ((hinv.1.toSubst.comp (hwt_ϑ.toSubst.comp hwt_ψ'.toSubst)) X) =
            etaLongBetaNorm (((hinv.1.toSubst.comp hwt_ϑ.toSubst).comp hwt_ψ'.toSubst) X) :=
          etaLongBetaNorm_congr_term (congrFun (compSubst_assoc _ _ _) X).symm _ _
        have h7 : etaLongBetaNorm
              (hasType_subst hwt_ψ'.toSubst ((hinv.1.toSubst.comp hwt_ϑ.toSubst) X)) =
            etaLongBetaNorm (((hinv.1.toSubst.comp hwt_ϑ.toSubst).comp hwt_ψ'.toSubst) X) := by
          have hc := etaLongBetaNorm_compSubst (hinv.1.toSubst.comp hwt_ϑ.toSubst)
            hwt_ψ'.toSubst (HasType.fvar : HasType sig [] (.fvar X) (sig.varType X))
          refine (etaLongBetaNorm_congr_term rfl _ _).trans
            (hc.symm.trans (etaLongBetaNorm_congr_term rfl _ _))
        have h8 : etaLongBetaNorm ((hinv.1.toSubst.comp hwt_ψ.toSubst) X) =
            etaLongBetaNorm ((hinv.1.toSubst.comp (hwt_ϑ.toSubst.comp hwt_ψ'.toSubst)) X) := by
          have hsub_fv := etaLongBetaNorm_subst_congr_fv hwt_ψ.toSubst
            (hwt_ϑ.toSubst.comp hwt_ψ'.toSubst) (hinv.1.toSubst X)
            fun Y _ ↦ etaLongBetaNorm_compPatternSubst hwt_ϑ hwt_ψ' Y
          exact (etaLongBetaNorm_congr_term rfl _ _).trans
            (hsub_fv.trans (etaLongBetaNorm_congr_term rfl _ _))
        have h9 := etaLongBetaNorm_compPatternSubst hinv.1 hwt_ψ X
        exact h0.trans (h1.trans (h2.trans (h3.trans
          (h5.trans (h7.trans (h6.symm.trans (h8.symm.trans h9.symm)))))))
      · intro τ hτ hQ
        change ∀ e ∈ (varelimsu sig Q φ avoid).1, _ at hQ
        rw [hve] at hQ
        have hstep_res := hstep_sound (hwt_ψ'.toSubst.comp hτ) (hih_sound hτ hQ)
        intro e he
        have hcomp_lhs := etaLongBetaNorm_subst_congr_fv hwt_ψ.toSubst
          (hwt_ϑ.toSubst.comp hwt_ψ'.toSubst) e.lhs_wt.toTerm_hasType
          fun Y _ ↦ etaLongBetaNorm_compPatternSubst hwt_ϑ hwt_ψ' Y
        have hcomp_rhs := etaLongBetaNorm_subst_congr_fv hwt_ψ.toSubst
          (hwt_ϑ.toSubst.comp hwt_ψ'.toSubst) e.rhs_wt.toTerm_hasType
          fun Y _ ↦ etaLongBetaNorm_compPatternSubst hwt_ϑ hwt_ψ' Y
        have hL_tau := etaLongBetaNorm_subst_congr hτ _ _ hcomp_lhs
        have hR_tau := etaLongBetaNorm_subst_congr hτ _ _ hcomp_rhs
        have hL_assoc :=
          (etaLongBetaNorm_compSubst hwt_ψ.toSubst hτ e.lhs_wt.toTerm_hasType).trans
            (hL_tau.trans
              ((etaLongBetaNorm_compSubst (hwt_ϑ.toSubst.comp hwt_ψ'.toSubst) hτ
                e.lhs_wt.toTerm_hasType).symm.trans
                (etaLongBetaNorm_congr_term
                  (congrArg (Term.subst · e.lhs.toTerm) (compSubst_assoc _ _ _))
                  (hasType_subst ((hwt_ϑ.toSubst.comp hwt_ψ'.toSubst).comp hτ)
                    e.lhs_wt.toTerm_hasType)
                  (hasType_subst (hwt_ϑ.toSubst.comp (hwt_ψ'.toSubst.comp hτ))
                    e.lhs_wt.toTerm_hasType))))
        have hR_assoc :=
          (etaLongBetaNorm_compSubst hwt_ψ.toSubst hτ e.rhs_wt.toTerm_hasType).trans
            (hR_tau.trans
              ((etaLongBetaNorm_compSubst (hwt_ϑ.toSubst.comp hwt_ψ'.toSubst) hτ
                e.rhs_wt.toTerm_hasType).symm.trans
                (etaLongBetaNorm_congr_term
                  (congrArg (Term.subst · e.rhs.toTerm) (compSubst_assoc _ _ _))
                  (hasType_subst ((hwt_ϑ.toSubst.comp hwt_ψ'.toSubst).comp hτ)
                    e.rhs_wt.toTerm_hasType)
                  (hasType_subst (hwt_ϑ.toSubst.comp (hwt_ψ'.toSubst.comp hτ))
                    e.rhs_wt.toTerm_hasType))))
        exact hL_assoc.trans ((hstep_res e he).trans hR_assoc.symm)

/-- Crisp $\alpha\beta\eta$-soundness of `varelimsu` (`TR-DK-Fuzzy-hopu.tex`, lines 539–542):
when `varelimsu` succeeds (`res.1 = []`) on `eq : F₀(xs) ≃^? rhs`, the restricted substitution `ϑ`
is a crisp unifier of `eq` (and so is `compSubst ϑ.toSubst τ` for any well-typed `τ`). -/
theorem varelimsu_sound [DecidableEq V] (sig : Signature B F V)
    (eq : PatternUnifEq sig) (F₀ : V) (xs : List ℕ) (avoid₀ : Finset V)
    (hlhs : eq.lhs = .flex F₀ xs) (hnotmem : F₀ ∉ eq.rhs.toTerm.fv)
    (hsub : insert F₀ eq.rhs.toTerm.fv ⊆ avoid₀)
    (hve : (varelimsu sig [eq] idPatternSubst avoid₀).1 = [])
    {ϑ : PatternSubst B F V}
    (hϑ : ϑ = restrictPatternSubst (insert F₀ eq.rhs.toTerm.fv)
      (varelimsu sig [eq] idPatternSubst avoid₀).2.1)
    (hwt : IsWellTypedPatternSubst sig ϑ)
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ) :
    etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) eq.lhs_wt.toTerm_hasType) =
      etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) eq.rhs_wt.toTerm_hasType) := by
  let V₀ := insert F₀ eq.rhs.toTerm.fv
  have hinv := varElimInv_init sig eq F₀ xs avoid₀ hlhs hnotmem hsub
  obtain ⟨ψ, hwt_ψ, _, hres_eq, hsound⟩ :=
    varelimsu_sound_aux sig V₀ avoid₀ eq.rhs.toTerm.fv.card [eq] idPatternSubst avoid₀ hinv
  have hψ_eq := hsound hτ fun e he ↦ by simp [hve] at he
  have hres_ψ : ∀ X, etaLongBetaNorm ((varelimsu_inv sig V₀ avoid₀ eq.rhs.toTerm.fv.card [eq]
      idPatternSubst avoid₀ hinv).1.toSubst X) = etaLongBetaNorm (hwt_ψ.toSubst X) := by
    intro X
    have h1 := hres_eq X
    have hid_comp : (compPatternSubst idPatternSubst ψ).toSubst = ψ.toSubst := by
      funext Y; simp [PatternSubst.toSubst_apply, compPatternSubst_apply, idPatternSubst_apply]
    exact h1.trans (etaLongBetaNorm_congr_term (congrFun hid_comp X) _ _)
  have hagree : ∀ X ∈ eq.fv,
      etaLongBetaNorm (hwt.toSubst X) = etaLongBetaNorm (hwt_ψ.toSubst X) := by
    intro X hX
    have hXV : X ∈ insert F₀ eq.rhs.toTerm.fv := by
      rw [PatternUnifEq.fv_apply, hlhs, nipkowTerm_toTerm_fv_flex, Finset.singleton_union] at hX
      exact hX
    have hϑX : ϑ.toSubst X = (varelimsu sig [eq] idPatternSubst avoid₀).2.1.toSubst X := by
      simp [PatternSubst.toSubst_apply, hϑ, restrictPatternSubst_apply, hXV]
    exact (etaLongBetaNorm_congr_term hϑX _ _).trans (hres_ψ X)
  have hL : etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) eq.lhs_wt.toTerm_hasType) =
      etaLongBetaNorm (hasType_subst (hwt_ψ.toSubst.comp hτ) eq.lhs_wt.toTerm_hasType) := by
    refine (etaLongBetaNorm_compSubst hwt.toSubst hτ eq.lhs_wt.toTerm_hasType).trans ?_
    refine (etaLongBetaNorm_subst_congr hτ
      (hasType_subst hwt.toSubst eq.lhs_wt.toTerm_hasType)
      (hasType_subst hwt_ψ.toSubst eq.lhs_wt.toTerm_hasType) ?_).trans
        (etaLongBetaNorm_compSubst hwt_ψ.toSubst hτ eq.lhs_wt.toTerm_hasType).symm
    exact etaLongBetaNorm_subst_congr_fv hwt.toSubst hwt_ψ.toSubst eq.lhs_wt.toTerm_hasType
      fun X hX ↦ hagree X (by rw [PatternUnifEq.fv_apply]; exact Finset.mem_union_left _ hX)
  have hR : etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) eq.rhs_wt.toTerm_hasType) =
      etaLongBetaNorm (hasType_subst (hwt_ψ.toSubst.comp hτ) eq.rhs_wt.toTerm_hasType) := by
    refine (etaLongBetaNorm_compSubst hwt.toSubst hτ eq.rhs_wt.toTerm_hasType).trans ?_
    refine (etaLongBetaNorm_subst_congr hτ
      (hasType_subst hwt.toSubst eq.rhs_wt.toTerm_hasType)
      (hasType_subst hwt_ψ.toSubst eq.rhs_wt.toTerm_hasType) ?_).trans
        (etaLongBetaNorm_compSubst hwt_ψ.toSubst hτ eq.rhs_wt.toTerm_hasType).symm
    exact etaLongBetaNorm_subst_congr_fv hwt.toSubst hwt_ψ.toSubst eq.rhs_wt.toTerm_hasType
      fun X hX ↦ hagree X (by rw [PatternUnifEq.fv_apply]; exact Finset.mem_union_right _ hX)
  exact hL.trans ((hψ_eq eq List.mem_cons_self).trans hR.symm)

end VarElimSoundness

/-! ### Lemma 1 and Theorem 3: Soundness of `StepSU` and `hopsu` -/

section MainSoundness

variable {B : Type u} {F : Type v} {V : Type w}

private lemma decSubEqs_def {sig : Signature B F V} (ctx : List (SimpleType B))
    (ts ss : List (NipkowTerm B F V)) (σs : List (SimpleType B))
    (hlen_t : ts.length = σs.length) (hlen_s : ss.length = σs.length)
    (hts_wt : ∀ (k : ℕ) (hk : k < ts.length), ts[k].WellTyped sig ctx (σs[k]'(hlen_t ▸ hk)))
    (hss_wt : ∀ (k : ℕ) (hk : k < ss.length), ss[k].WellTyped sig ctx (σs[k]'(hlen_s ▸ hk)))
    (hts_pat : ∀ u ∈ ts, IsNipkowPattern u) (hss_pat : ∀ u ∈ ss, IsNipkowPattern u) :
    decSubEqs ctx ts ss σs hlen_t hlen_s hts_wt hss_wt hts_pat hss_pat =
      List.ofFn fun k : Fin σs.length ↦
        { ctx := ctx
          lhs := ts[k.1]'(by omega)
          rhs := ss[k.1]'(by omega)
          ty := σs[k.1]
          lhs_wt := hts_wt k.1 (by omega)
          rhs_wt := hss_wt k.1 (by omega)
          lhs_pat := hts_pat (ts[k.1]'(by omega)) (List.getElem_mem (by omega))
          rhs_pat := hss_pat (ss[k.1]'(by omega)) (List.getElem_mem (by omega)) } :=
  rfl

private lemma headAtom_toTerm_const_def (c : F) :
    (HeadAtom.const (V := V) c).toTerm = Term.const (B := B) c := rfl

private lemma headAtom_toTerm_bvar_def (i : ℕ) :
    (HeadAtom.bvar (F := F) (V := V) i).toTerm = Term.bvar (B := B) i := rfl

private lemma projFlexTerm_def_main (F : Type v) (xs : List ℕ) (τs : List (SimpleType B))
    (H : V) (zs : List ℕ) :
    projFlexTerm F xs τs H zs = NipkowTerm.lams τs (.flex H (posInBoundVars xs zs)) := rfl

private lemma decSubEqs_zipWith_eq [DecidableEq B] (R_A : FuzzyRel (HeadAtom F V))
    {sig : Signature B F V} (ctx : List (SimpleType B))
    (ts ss : List (NipkowTerm B F V)) (σs : List (SimpleType B))
    (hlen_t : ts.length = σs.length) (hlen_s : ss.length = σs.length)
    (hts_wt : ∀ (k : ℕ) (hk : k < ts.length), ts[k].WellTyped sig ctx (σs[k]'(hlen_t ▸ hk)))
    (hss_wt : ∀ (k : ℕ) (hk : k < ss.length), ss[k].WellTyped sig ctx (σs[k]'(hlen_s ▸ hk)))
    (hts_pat : ∀ u ∈ ts, IsNipkowPattern u) (hss_pat : ∀ u ∈ ss, IsNipkowPattern u)
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    {args₁ args₂ : List (NormalTerm B F V)}
    (hrel₁ : List.Forall₂ (fun t a ↦ ∃ (σ' : SimpleType B) (ht : HasType sig ctx t σ'),
      a = etaLongBetaNorm (hasType_subst hτ ht)) (ts.map NipkowTerm.toTerm) args₁)
    (hrel₂ : List.Forall₂ (fun t a ↦ ∃ (σ' : SimpleType B) (ht : HasType sig ctx t σ'),
      a = etaLongBetaNorm (hasType_subst hτ ht)) (ss.map NipkowTerm.toTerm) args₂) :
    foldTNorm TNorm.godel (List.zipWith (normalTermSim TNorm.godel R_A) args₁ args₂) =
      unifDegree TNorm.godel R_A
        (PatternUnifProb.toUnifProb
          (decSubEqs ctx ts ss σs hlen_t hlen_s hts_wt hss_wt hts_pat hss_pat)) hτ := by
  have hlen₁ : args₁.length = σs.length := hrel₁.length_eq.symm.trans (by simp [hlen_t])
  have hlen₂ : args₂.length = σs.length := hrel₂.length_eq.symm.trans (by simp [hlen_s])
  congr 1
  rw [PatternUnifProb.toUnifProb_def, decSubEqs_def]
  refine List.ext_getElem (by simp [hlen₁, hlen₂]) fun k hk₁ hk₂ ↦ ?_
  simp only [List.length_zipWith, hlen₁, hlen₂, min_self] at hk₁
  simp only [List.getElem_zipWith, List.getElem_map, List.getElem_ofFn]
  have hk_ts : k < ts.length := hlen_t.symm ▸ hk₁
  have hk_ss : k < ss.length := hlen_s.symm ▸ hk₁
  obtain ⟨τ₁, ht₁, heq₁⟩ := (List.forall₂_iff_get.mp hrel₁).2 k (by simpa using hk_ts)
    (by simp [hlen₁, hk₁])
  obtain ⟨τ₂, ht₂, heq₂⟩ := (List.forall₂_iff_get.mp hrel₂).2 k (by simpa using hk_ss)
    (by simp [hlen₂, hk₁])
  simp only [List.get_eq_getElem, List.getElem_map] at ht₁ heq₁ ht₂ heq₂
  have hτ₁ : τ₁ = σs[k]'hk₁ := ht₁.unique (hts_wt k hk_ts).toTerm_hasType
  have hτ₂ : τ₂ = σs[k]'hk₁ := ht₂.unique (hss_wt k hk_ss).toTerm_hasType
  subst hτ₁; subst hτ₂
  change normalTermSim TNorm.godel R_A args₁[k] args₂[k] =
    normalTermSim TNorm.godel R_A
      (etaLongBetaNorm (hasType_subst hτ (hts_wt k hk_ts).toTerm_hasType))
      (etaLongBetaNorm (hasType_subst hτ (hss_wt k hk_ss).toTerm_hasType))
  rw [heq₁, heq₂,
    etaLongBetaNorm_irrel (hasType_subst hτ ht₁) (hasType_subst hτ (hts_wt k hk_ts).toTerm_hasType),
    etaLongBetaNorm_irrel (hasType_subst hτ ht₂) (hasType_subst hτ (hss_wt k hk_ss).toTerm_hasType)]

private lemma rigid_termSim_dec [DecidableEq B] (R_A : FuzzyRel (HeadAtom F V))
    {sig : Signature B F V} {eq : PatternUnifEq sig}
    {h₁ h₂ : HeadAtom F V} {ts ss : List (NipkowTerm B F V)}
    {σs : List (SimpleType B)} {δ : B}
    (hr₁ : IsRigid h₁) (hr₂ : IsRigid h₂)
    (hlhs : eq.lhs = .rigid h₁ ts) (hrhs : eq.rhs = .rigid h₂ ss) (hty : eq.ty = .base δ)
    (hlen_t : ts.length = σs.length) (hlen_s : ss.length = σs.length)
    (hh₁ : h₁.hasType sig eq.ctx (mkArrow σs (.base δ)))
    (hh₂ : h₂.hasType sig eq.ctx (mkArrow σs (.base δ)))
    (hts_wt : ∀ (k : ℕ) (hk : k < ts.length), ts[k].WellTyped sig eq.ctx (σs[k]'(hlen_t ▸ hk)))
    (hss_wt : ∀ (k : ℕ) (hk : k < ss.length), ss[k].WellTyped sig eq.ctx (σs[k]'(hlen_s ▸ hk)))
    (hts_pat : ∀ u ∈ ts, IsNipkowPattern u) (hss_pat : ∀ u ∈ ss, IsNipkowPattern u)
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ) :
    termSim TNorm.godel R_A (hasType_subst hτ eq.toUnifEq.lhs_wt)
        (hasType_subst hτ eq.toUnifEq.rhs_wt) =
      TNorm.godel (R_A h₁ h₂) (unifDegree TNorm.godel R_A
        (PatternUnifProb.toUnifProb
          (decSubEqs eq.ctx ts ss σs hlen_t hlen_s hts_wt hss_wt hts_pat hss_pat)) hτ) := by
  have hfa₁ : List.Forall₂ (HasType sig eq.ctx) (ts.map NipkowTerm.toTerm) σs := by
    rw [List.forall₂_iff_get]; refine ⟨by simp [hlen_t], fun k hk _ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact (hts_wt k (by simpa using hk)).toTerm_hasType
  have hfa₂ : List.Forall₂ (HasType sig eq.ctx) (ss.map NipkowTerm.toTerm) σs := by
    rw [List.forall₂_iff_get]; refine ⟨by simp [hlen_s], fun k hk _ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact (hss_wt k (by simpa using hk)).toTerm_hasType
  have get_norm_head : ∀ {h : HeadAtom F V} {us : List (NipkowTerm B F V)}
      {t' : NipkowTerm B F V} (ht' : t' = .rigid h us)
      (hwt : HasType sig eq.ctx t'.toTerm (.base δ))
      (hr : IsRigid h) (hh : h.hasType sig eq.ctx (mkArrow σs (.base δ)))
      (hfa : List.Forall₂ (HasType sig eq.ctx) (us.map NipkowTerm.toTerm) σs),
      ∃ args', etaLongBetaNorm (hasType_subst hτ hwt) = .neutral h args' ∧
        List.Forall₂ (fun t a ↦ ∃ (σ' : SimpleType B) (ht : HasType sig eq.ctx t σ'),
          a = etaLongBetaNorm (hasType_subst hτ ht)) (us.map NipkowTerm.toTerm) args' := by
    intro h us t' ht' hwt hr hh hfa
    cases h with
    | fvar _ => exact False.elim hr
    | const c =>
      have hc : sig.constType c = mkArrow σs (.base δ) := hh
      obtain ⟨args', heq, hrel⟩ := etaLongBetaNorm_subst_const_apps hτ hc hfa
      have hcongr := etaLongBetaNorm_congr_term
        (by rw [ht', NipkowTerm.toTerm_rigid, headAtom_toTerm_const_def])
        (hasType_subst hτ hwt) (hasType_subst hτ (HasType.apps (hc ▸ HasType.const) hfa))
      exact ⟨args', hcongr.trans heq, hrel⟩
    | bvar i =>
      have hi : eq.ctx[i]? = some (mkArrow σs (.base δ)) := hh
      obtain ⟨args', heq, hrel⟩ := etaLongBetaNorm_subst_bvar_apps hτ hi hfa
      have hcongr := etaLongBetaNorm_congr_term
        (by rw [ht', NipkowTerm.toTerm_rigid, headAtom_toTerm_bvar_def])
        (hasType_subst hτ hwt) (hasType_subst hτ (HasType.apps (HasType.bvar hi) hfa))
      exact ⟨args', hcongr.trans heq, hrel⟩
  have hlhs_wt' : HasType sig eq.ctx eq.lhs.toTerm (.base δ) := hty ▸ eq.toUnifEq.lhs_wt
  have hrhs_wt' : HasType sig eq.ctx eq.rhs.toTerm (.base δ) := hty ▸ eq.toUnifEq.rhs_wt
  obtain ⟨args₁, hL, hrel₁⟩ := get_norm_head hlhs hlhs_wt' hr₁ hh₁ hfa₁
  obtain ⟨args₂, hR, hrel₂⟩ := get_norm_head hrhs hrhs_wt' hr₂ hh₂ hfa₂
  have hlen₁ : args₁.length = σs.length := hrel₁.length_eq.symm.trans (by simp [hlen_t])
  have hlen₂ : args₂.length = σs.length := hrel₂.length_eq.symm.trans (by simp [hlen_s])
  have hL_eq : etaLongBetaNorm (hasType_subst hτ eq.toUnifEq.lhs_wt) = .neutral h₁ args₁ :=
    (etaLongBetaNorm_cast_ty hty _ _).trans hL
  have hR_eq : etaLongBetaNorm (hasType_subst hτ eq.toUnifEq.rhs_wt) = .neutral h₂ args₂ :=
    (etaLongBetaNorm_cast_ty hty _ _).trans hR
  change normalTermSim TNorm.godel R_A
    (etaLongBetaNorm (hasType_subst hτ eq.toUnifEq.lhs_wt))
    (etaLongBetaNorm (hasType_subst hτ eq.toUnifEq.rhs_wt)) = _
  rw [hL_eq, hR_eq, normalTermSim_neutral_neutral]
  simp only [hlen₁, hlen₂, ↓reduceIte]
  rw [decSubEqs_zipWith_eq R_A eq.ctx ts ss σs hlen_t hlen_s hts_wt hss_wt hts_pat hss_pat
    hτ hrel₁ hrel₂]

/-- **Lemma 1** (`\label{lem:soundness:stepsu}`, `TR-DK-Fuzzy-hopu.tex`, lines 534–592):
single-step soundness of `StepSU` under `TNorm.godel`. -/
theorem stepsu_sound [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)} (hR : IsProximityRel R_A)
    {μ : unitInterval} {hfresh : HasFreshVars sig}
    {P P' : PatternUnifProb sig} {σ σ' : Subst B F V} {deg deg' : unitInterval}
    {used used' : Finset V}
    (hstep : StepSU sig TNorm.godel R_A μ hfresh
      (.running P σ deg used) (.running P' σ' deg' used')) :
    ∃ (ϑ : Subst B F V) (deg_step : unitInterval),
      IsWellTypedSubst sig ϑ ∧
      σ' = compSubst σ ϑ ∧
      deg' = TNorm.godel deg deg_step ∧
      ∀ {τ : Subst B F V} {deg'' : unitInterval},
        IsUnifier TNorm.godel R_A μ P'.toUnifProb τ deg'' →
        IsUnifier TNorm.godel R_A μ P.toUnifProb (compSubst ϑ τ) (TNorm.godel deg_step deg'') := by
  cases hstep with
  | @abs eq P₀ _ _ _ τ₁ τ' lhs' rhs' hlhs hrhs hty hlhs_wt hrhs_wt hlhs_pat hrhs_pat =>
    refine ⟨idSubst, 1, isWellTypedSubst_id sig, (comp_idSubst σ).symm,
      (TNorm.godel.one_right deg).symm, ?_⟩
    rintro τ deg'' ⟨hτ, hdeg, hμ⟩
    refine ⟨(isWellTypedSubst_id sig).comp hτ, ?_, ?_⟩
    · rw [unifDegree_congr_subst TNorm.godel R_A _ _ hτ (idSubst_comp τ), TNorm.godel.one_left]
      have hdeg' : unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb
          (PatternUnifEq.mk (τ₁ :: eq.ctx) lhs' rhs' τ'
            hlhs_wt hrhs_wt hlhs_pat hrhs_pat :: P₀)) hτ = deg'' := hdeg
      rw [PatternUnifProb.toUnifProb_cons, unifDegree_cons] at hdeg'
      rw [PatternUnifProb.toUnifProb_cons, unifDegree_cons]
      have h_lam_l : HasType sig eq.ctx (Term.lam τ₁ lhs'.toTerm) eq.ty :=
        hty.symm ▸ HasType.lam hlhs_wt.toTerm_hasType
      have h_lam_r : HasType sig eq.ctx (Term.lam τ₁ rhs'.toTerm) eq.ty :=
        hty.symm ▸ HasType.lam hrhs_wt.toTerm_hasType
      have hL : etaLongBetaNorm (hasType_subst hτ eq.toUnifEq.lhs_wt) =
          .lam τ₁ (etaLongBetaNorm (hasType_subst hτ hlhs_wt.toTerm_hasType)) :=
        (etaLongBetaNorm_congr_term
          (by rw [PatternUnifEq.toUnifEq_lhs_def, hlhs, NipkowTerm.toTerm_lam])
          (hasType_subst hτ eq.toUnifEq.lhs_wt) (hasType_subst hτ h_lam_l)).trans
            ((etaLongBetaNorm_cast_ty hty (hasType_subst hτ h_lam_l)
              (hasType_subst hτ (HasType.lam hlhs_wt.toTerm_hasType))).trans
              (etaLongBetaNorm_subst_lam hτ hlhs_wt.toTerm_hasType))
      have hR : etaLongBetaNorm (hasType_subst hτ eq.toUnifEq.rhs_wt) =
          .lam τ₁ (etaLongBetaNorm (hasType_subst hτ hrhs_wt.toTerm_hasType)) :=
        (etaLongBetaNorm_congr_term
          (by rw [PatternUnifEq.toUnifEq_rhs_def, hrhs, NipkowTerm.toTerm_lam])
          (hasType_subst hτ eq.toUnifEq.rhs_wt) (hasType_subst hτ h_lam_r)).trans
            ((etaLongBetaNorm_cast_ty hty (hasType_subst hτ h_lam_r)
              (hasType_subst hτ (HasType.lam hrhs_wt.toTerm_hasType))).trans
              (etaLongBetaNorm_subst_lam hτ hrhs_wt.toTerm_hasType))
      change TNorm.godel (normalTermSim TNorm.godel R_A
          (etaLongBetaNorm (hasType_subst hτ eq.toUnifEq.lhs_wt))
          (etaLongBetaNorm (hasType_subst hτ eq.toUnifEq.rhs_wt)))
          (unifDegree TNorm.godel R_A P₀.toUnifProb hτ) = deg''
      rw [hL, hR, normalTermSim_lam_lam, ite_eq_left rfl]
      exact hdeg'
    · rw [TNorm.godel.one_left]; exact hμ
  | @dec eq P₀ _ _ _ h₁ h₂ ts ss σs δ hr₁ hr₂ hlhs hrhs hty hlen_t hlen_s hh₁ hh₂ hcut
      hts_wt hss_wt hts_pat hss_pat =>
    refine ⟨idSubst, R_A h₁ h₂, isWellTypedSubst_id sig, (comp_idSubst σ).symm, rfl, ?_⟩
    rintro τ deg'' ⟨hτ, hdeg, hμ⟩
    refine ⟨(isWellTypedSubst_id sig).comp hτ, ?_, ?_⟩
    · rw [unifDegree_congr_subst TNorm.godel R_A _ _ hτ (idSubst_comp τ)]
      have hdeg' : TNorm.godel
          (unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb
            (decSubEqs eq.ctx ts ss σs hlen_t hlen_s hts_wt hss_wt hts_pat hss_pat)) hτ)
          (unifDegree TNorm.godel R_A P₀.toUnifProb hτ) = deg'' := by
        simpa [PatternUnifProb.toUnifProb_append, unifDegree_append] using hdeg
      rw [PatternUnifProb.toUnifProb_cons, unifDegree_cons,
        rigid_termSim_dec R_A hr₁ hr₂ hlhs hrhs hty hlen_t hlen_s hh₁ hh₂
          hts_wt hss_wt hts_pat hss_pat hτ,
        TNorm.godel.assoc, hdeg']
    · rw [TNorm.godel_apply]
      have hcut' : μ ≤ R_A h₁ h₂ := hcut.trans (TNorm.godel.le_right _ _)
      exact le_min hcut' hμ
  | @sv eq P₀ _ _ _ F₀ xs ys τs δ hlhs hrhs _ hF hlen_xs hlen_ys _ ϑ hwt hpat hϑ =>
    refine ⟨ϑ.toSubst, 1, hwt.toSubst, rfl, (TNorm.godel.one_right deg).symm, ?_⟩
    rintro τ deg'' ⟨hτ, hdeg, hμ⟩
    refine ⟨hwt.toSubst.comp hτ, ?_, ?_⟩
    · rw [TNorm.godel.one_left, PatternUnifProb.toUnifProb_cons, unifDegree_cons]
      let H := (hfresh.freshVar
        (mkArrow (svTargetTypes δ xs τs hlen_xs (commonPosVars xs ys)) (.base δ))
        (used ∪ PatternUnifProb.fv (eq :: P₀))).1
      have hxs_nodup : xs.Nodup := by
        have hp := eq.lhs_pat; rw [hlhs, isNipkowPattern_flex] at hp; exact hp
      have hsub_lhs : eq.lhs.subst ϑ = .flex H (commonPosVars xs ys) := by
        rw [hlhs, NipkowTerm.subst_flex, hϑ, singlePatternSubst_apply, ite_eq_left rfl]
        rw [projFlexTerm_def_main]
        simp only [hlen_xs, NipkowTerm.stripLams_lams, NipkowTerm.instBVar_flex,
          NipkowTerm.flex.injEq]
        refine ⟨rfl, posInBoundVars_map_instIdx_left xs (commonPosVars xs ys)
          fun _ hz ↦ commonPosVars_mem_left hz⟩
      have hsub_rhs : eq.rhs.subst ϑ = .flex H (commonPosVars xs ys) := by
        rw [hrhs, NipkowTerm.subst_flex, hϑ, singlePatternSubst_apply, ite_eq_left rfl]
        rw [projFlexTerm_def_main]
        simp only [hlen_ys, NipkowTerm.stripLams_lams, NipkowTerm.instBVar_flex,
          NipkowTerm.flex.injEq]
        refine ⟨rfl, posInBoundVars_commonPosVars_map_instIdx_right hxs_nodup
          (hlen_xs.trans hlen_ys.symm)⟩
      have heq_eta :
          etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) eq.toUnifEq.lhs_wt) =
          etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) eq.toUnifEq.rhs_wt) := by
        change etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) eq.lhs_wt.toTerm_hasType) =
          etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) eq.rhs_wt.toTerm_hasType)
        rw [← etaLongBetaNorm_subst_patternSubst hwt hτ eq.lhs_wt,
          ← etaLongBetaNorm_subst_patternSubst hwt hτ eq.rhs_wt]
        exact etaLongBetaNorm_congr_term
          (congrArg (Term.subst τ ∘ NipkowTerm.toTerm) (hsub_lhs.trans hsub_rhs.symm)) _ _
      have hsim_one :
          termSim TNorm.godel R_A (hasType_subst (hwt.toSubst.comp hτ) eq.toUnifEq.lhs_wt)
            (hasType_subst (hwt.toSubst.comp hτ) eq.toUnifEq.rhs_wt) = 1 :=
        termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel hR _ _ heq_eta
      rw [hsim_one, TNorm.godel.one_left,
        ← unifDegree_subst_patternSubst TNorm.godel R_A hwt hpat P₀ hτ]
      exact hdeg
    · rw [TNorm.godel.one_left]; exact hμ
  | @ori eq P₀ _ _ _ a ss F₀ xs _ _ _ =>
    refine ⟨idSubst, 1, isWellTypedSubst_id sig, (comp_idSubst σ).symm,
      (TNorm.godel.one_right deg).symm, ?_⟩
    rintro τ deg'' ⟨hτ, hdeg, hμ⟩
    refine ⟨(isWellTypedSubst_id sig).comp hτ, ?_, ?_⟩
    · rw [unifDegree_congr_subst TNorm.godel R_A _ _ hτ (idSubst_comp τ), TNorm.godel.one_left]
      have hdeg' : unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb (eq.swap :: P₀)) hτ =
          deg'' := hdeg
      rw [PatternUnifProb.toUnifProb_cons, unifDegree_cons] at hdeg'
      rw [PatternUnifProb.toUnifProb_cons, unifDegree_cons]
      have hsymm := (termSim_proximity TNorm.godel hR
        (hasType_subst hτ eq.toUnifEq.lhs_wt) (hasType_subst hτ eq.toUnifEq.rhs_wt)).2
      change TNorm.godel
        (termSim TNorm.godel R_A (hasType_subst hτ eq.toUnifEq.lhs_wt)
          (hasType_subst hτ eq.toUnifEq.rhs_wt))
        (unifDegree TNorm.godel R_A P₀.toUnifProb hτ) = deg''
      rw [hsymm]
      exact hdeg'
    · rw [TNorm.godel.one_left]; exact hμ
  | @lf eq P₀ _ _ _ F₀ xs hlhs hnotmem hve ϑ hwt hpat hϑ =>
    refine ⟨ϑ.toSubst, 1, hwt.toSubst, rfl, (TNorm.godel.one_right deg).symm, ?_⟩
    rintro τ deg'' ⟨hτ, hdeg, hμ⟩
    refine ⟨hwt.toSubst.comp hτ, ?_, ?_⟩
    · rw [TNorm.godel.one_left, PatternUnifProb.toUnifProb_cons, unifDegree_cons]
      have hsub : insert F₀ eq.rhs.toTerm.fv ⊆ used ∪ PatternUnifProb.fv (eq :: P₀) := by
        intro Z hZ
        refine Finset.mem_union_right _ ?_
        simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs, nipkowTerm_toTerm_fv_flex]
        exact Finset.mem_union_left _ hZ
      have heq_eta := varelimsu_sound sig eq F₀ xs (used ∪ PatternUnifProb.fv (eq :: P₀))
        hlhs hnotmem hsub hve hϑ hwt hτ
      have hsim_one :
          termSim TNorm.godel R_A (hasType_subst (hwt.toSubst.comp hτ) eq.toUnifEq.lhs_wt)
            (hasType_subst (hwt.toSubst.comp hτ) eq.toUnifEq.rhs_wt) = 1 :=
        termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel hR _ _ heq_eta
      rw [hsim_one, TNorm.godel.one_left,
        ← unifDegree_subst_patternSubst TNorm.godel R_A hwt hpat P₀ hτ]
      exact hdeg
    · rw [TNorm.godel.one_left]; exact hμ

private lemma stepsu_chain_sound [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)} (hR : IsProximityRel R_A)
    {μ : unitInterval} {hfresh : HasFreshVars sig}
    {σ_final : Subst B F V} {deg_final : unitInterval} {used_final : Finset V} :
    ∀ {C : UnifConfig sig},
      Relation.ReflTransGen (StepSU sig TNorm.godel R_A μ hfresh)
        C (.running [] σ_final deg_final used_final) →
      ∀ {P : PatternUnifProb sig} {σ : Subst B F V} {deg : unitInterval} {used : Finset V},
        C = .running P σ deg used →
        (∃ _hσ : IsWellTypedSubst sig σ, True) →
        μ ≤ deg →
        ∃ (τ : Subst B F V) (deg_P : unitInterval),
          σ_final = compSubst σ τ ∧
          deg_final = TNorm.godel deg deg_P ∧
          IsUnifier TNorm.godel R_A μ P.toUnifProb τ deg_P := by
  intro C hrtc
  induction hrtc using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro P σ deg used hC _ hμ
    cases hC
    refine ⟨idSubst, 1, (comp_idSubst σ_final).symm, (TNorm.godel.one_right deg_final).symm,
      isWellTypedSubst_id sig, rfl, le_trans hμ le_top⟩
  | @head C₁ C₂ hstep hrest ih =>
    intro P σ₁ deg₁ used₁ hC hσ₁ hμ₁
    subst hC
    cases C₂ with
    | fail =>
      exfalso
      have hnf : Relation.IsNormalForm (StepSU sig TNorm.godel R_A μ hfresh) .fail :=
        (isNormalForm_stepSU_iff sig TNorm.godel R_A μ hfresh .fail).mpr (Or.inl rfl)
      rcases Relation.ReflTransGen.cases_head hrest with h | ⟨C', h, _⟩
      · cases h
      · exact hnf C' h
    | running P₂ σ₂ deg₂ used₂ =>
      obtain ⟨ϑ, deg_step, hϑ, hσ₂, hdeg₂, hsound⟩ := stepsu_sound hR hstep
      have hμ₂ : μ ≤ deg₂ := by
        cases hstep with
        | abs | sv | ori | lf => exact hμ₁
        | dec _ _ _ _ _ _ _ _ _ hcut => exact hcut
      obtain ⟨τ₂, deg_P₂, hfinal_σ, hfinal_deg, huni₂⟩ :=
        ih rfl ⟨hσ₂ ▸ hσ₁.1.comp hϑ, trivial⟩ hμ₂
      refine ⟨compSubst ϑ τ₂, TNorm.godel deg_step deg_P₂, ?_, ?_, hsound huni₂⟩
      · rw [hfinal_σ, hσ₂, compSubst_assoc]
      · rw [hfinal_deg, hdeg₂, TNorm.godel.assoc]

/-- **Theorem 3** (`\label{thm:soundness:hopsu}`, `TR-DK-Fuzzy-hopu.tex`, lines 594–608):
soundness of `hopsu`. If `hopsu` succeeds on `UnifConfig.init eq` with `running [] σ deg used`,
then `μ ≤ deg` and `σ` is an `(R, μ)`-unifier of `[eq]` with unification degree `deg`
(equivalently,
`termSim TNorm.godel R_A (hasType_subst hσ eq.lhs_wt.toTerm_hasType)
  (hasType_subst hσ eq.rhs_wt.toTerm_hasType) = deg`). -/
theorem hopsu_sound [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)} (hR : IsProximityRel R_A)
    {μ : unitInterval} {hfresh : HasFreshVars sig}
    {eq : PatternUnifEq sig} {σ : Subst B F V} {deg : unitInterval} {used : Finset V}
    (hres : hopsu sig TNorm.godel R_A μ hfresh (UnifConfig.init eq) = .running [] σ deg used) :
    μ ≤ deg ∧
    IsUnifier TNorm.godel R_A μ (PatternUnifProb.toUnifProb [eq]) σ deg ∧
    ∃ hσ : IsWellTypedSubst sig σ,
      termSim TNorm.godel R_A (hasType_subst hσ eq.lhs_wt.toTerm_hasType)
        (hasType_subst hσ eq.rhs_wt.toTerm_hasType) = deg := by
  have hterm := (hopsu_termination sig TNorm.godel R_A μ hfresh (UnifConfig.init eq)).2.1.1
  rw [hres] at hterm
  obtain ⟨τ, deg_P, hσ_eq, hdeg_eq, hτ, hdeg_P, hμ_P⟩ :=
    stepsu_chain_sound hR hterm (P := [eq]) (σ := idSubst) (deg := 1) (used := eq.fv)
      rfl ⟨isWellTypedSubst_id sig, trivial⟩ le_top
  rw [idSubst_comp] at hσ_eq
  rw [TNorm.godel.one_left] at hdeg_eq
  have hσ : IsWellTypedSubst sig σ := hσ_eq ▸ hτ
  have hdeg_P' : unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb [eq]) hσ = deg :=
    (unifDegree_congr_subst TNorm.godel R_A _ hσ hτ hσ_eq).trans (hdeg_P.trans hdeg_eq.symm)
  have hμ_P' : μ ≤ deg := hdeg_eq ▸ hμ_P
  have hdeg_single :
      termSim TNorm.godel R_A (hasType_subst hσ eq.lhs_wt.toTerm_hasType)
        (hasType_subst hσ eq.rhs_wt.toTerm_hasType) = deg := by
    rw [PatternUnifProb.toUnifProb_cons, PatternUnifProb.toUnifProb_nil,
      unifDegree_cons, unifDegree_nil, TNorm.godel.one_right] at hdeg_P'
    exact hdeg_P'
  exact ⟨hμ_P', ⟨hσ, hdeg_P', hμ_P'⟩, hσ, hdeg_single⟩

end MainSoundness

end Papers.arxiv_2507_13208
