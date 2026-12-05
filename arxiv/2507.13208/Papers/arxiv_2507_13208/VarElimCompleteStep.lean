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

public import Papers.arxiv_2507_13208.VarElimRange
public import Papers.arxiv_2507_13208.OccursCheck

import Mathlib.Tactic

/-!
# Single-Step Completeness for `VarElimStep.ve1` and Spine Helpers

This module proves degree-congruence helpers (`unifDegree_ge_of_subst_ge`,
`unifDegree_congr_fv`), the normal-form projection identity (`etaLongBetaNorm_subst_projFlexTerm`),
and single-step completeness for the `VE1` variable-elimination rule (`varElimStep_complete_ve1`).

## Main declarations

- `unifDegree_ge_of_subst_ge`, `unifDegree_congr_fv`: transfers `unifDegree TNorm.godel R_A P`
  lower bounds and congruences across pointwise similar substitutions.
- `etaLongBetaNorm_subst_projFlexTerm`: exact normal form of a substituted `projFlexTerm`.
- `varElimStep_complete_ve1`: lifts a `≥ d`-witness `τ` across `VarElimStep.ve1` while
  preserving support containment, range disjointness from `U_avoid \ avoid₀`, and provenance.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 3 (`\label{lem:completeness:stepsu}`, lines 703–710): single-step completeness of
  $\varelimsu$ (`VE1`).

## Formalization Notes

None in this module.
-/

universe u v w

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

/-! ### Degree Congruence and Normal-Form Spine Helpers -/

section CompleteStepHelpers

variable {B : Type u} {F : Type v} {V : Type w}

private lemma posInBoundVars_def' (xs zs : List ℕ) :
    posInBoundVars xs zs = zs.map (fun z ↦ xs.length - 1 - xs.idxOf z) := rfl

private lemma etaLongBetaNorm_cast_ty' {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t : Term B F V} {τ₁ τ₂ : SimpleType B} (heq : τ₁ = τ₂)
    (ht₁ : HasType sig Γ t τ₁) (ht₂ : HasType sig Γ t τ₂) :
    etaLongBetaNorm ht₁ = etaLongBetaNorm ht₂ := by
  subst heq; exact etaLongBetaNorm_irrel ht₁ ht₂

private lemma etaLongBetaNorm_cast_ctx' {sig : Signature B F V} {Γ₁ Γ₂ : List (SimpleType B)}
    (hΓ : Γ₁ = Γ₂) {t : Term B F V} {τ : SimpleType B}
    (ht₁ : HasType sig Γ₁ t τ) (ht₂ : HasType sig Γ₂ t τ) :
    etaLongBetaNorm ht₁ = etaLongBetaNorm ht₂ := by
  subst hΓ; exact etaLongBetaNorm_irrel ht₁ ht₂

private lemma etaLongBetaNorm_subst_cast' {sig : Signature B F V} {τ : Subst B F V}
    (hτ : IsWellTypedSubst sig τ) {Γ₁ Γ₂ : List (SimpleType B)}
    {t₁ t₂ : Term B F V} {τ₁ τ₂ : SimpleType B}
    (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂) (hσ : τ₁ = τ₂)
    (ht₁ : HasType sig Γ₁ t₁ τ₁) (ht₂ : HasType sig Γ₂ t₂ τ₂) :
    etaLongBetaNorm (hasType_subst hτ ht₁) = etaLongBetaNorm (hasType_subst hτ ht₂) := by
  subst hΓ; subst ht; subst hσ; exact etaLongBetaNorm_irrel _ _

private lemma mem_foldr_fv_iff' [DecidableEq V] (Y : V) :
    ∀ (l : List (NipkowTerm B F V)),
      Y ∈ l.foldr (fun a acc ↦ a.toTerm.fv ∪ acc) ∅ ↔ ∃ a ∈ l, Y ∈ a.toTerm.fv
  | [] => by simp
  | a :: l => by simp [mem_foldr_fv_iff' Y l]

private lemma toUnifProb_def' {sig : Signature B F V} (P : PatternUnifProb sig) :
    PatternUnifProb.toUnifProb P = P.map PatternUnifEq.toUnifEq := rfl

private lemma mem_fv_of_mem' [DecidableEq V] {sig : Signature B F V} :
    ∀ {P : PatternUnifProb sig} {e : PatternUnifEq sig},
      e ∈ P → e.fv ⊆ PatternUnifProb.fv P
  | [], _, he => by cases he
  | _ :: _, e, he => by
    rw [PatternUnifProb.fv_cons]
    rcases List.mem_cons.mp he with rfl | he
    · exact Finset.subset_union_left
    · exact (mem_fv_of_mem' he).trans Finset.subset_union_right

private lemma ve1SubEqs_def'' {sig : Signature B F V} (eq : PatternUnifEq sig) (xs : List ℕ)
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

/-- Transferring a lower bound on `unifDegree TNorm.godel R_A P` across pointwise `≥ d₁`-similar
substitutions. -/
theorem unifDegree_ge_of_subst_ge [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    {σ₁ σ₂ : Subst B F V} (hσ₁ : IsWellTypedSubst sig σ₁) (hσ₂ : IsWellTypedSubst sig σ₂) :
    ∀ {P : UnifProb sig} {d₁ d₂ : unitInterval},
      (∀ eq ∈ P, ∀ X ∈ eq.lhs.fv ∪ eq.rhs.fv,
        d₁ ≤ termSim TNorm.godel R_A (hσ₁ X) (hσ₂ X)) →
      d₂ ≤ unifDegree TNorm.godel R_A P hσ₁ →
      min d₁ d₂ ≤ unifDegree TNorm.godel R_A P hσ₂
  | [], _, _, _, _ => by rw [unifDegree_nil]; exact le_top
  | eq :: P, d₁, d₂, hσ, hd => by
    rw [unifDegree_cons] at hd ⊢
    rw [TNorm.godel_apply] at hd ⊢
    have hhead : min d₁ d₂ ≤
        termSim TNorm.godel R_A (hasType_subst hσ₂ eq.lhs_wt) (hasType_subst hσ₂ eq.rhs_wt) := by
      have h1 := termSim_ge_min_subst hA hR hσ₁ hσ₂ eq.lhs_wt eq.rhs_wt
        (hσ eq List.mem_cons_self) (le_rfl)
      have hd_eq : d₂ ≤ termSim TNorm.godel R_A
          (hasType_subst hσ₁ eq.lhs_wt) (hasType_subst hσ₁ eq.rhs_wt) :=
        hd.trans (min_le_left _ _)
      exact (min_le_min le_rfl hd_eq).trans h1
    have htail : min d₁ d₂ ≤ unifDegree TNorm.godel R_A P hσ₂ :=
      unifDegree_ge_of_subst_ge hA hR hσ₁ hσ₂
        (fun e he ↦ hσ e (List.mem_cons_of_mem _ he)) (hd.trans (min_le_right _ _))
    exact le_min hhead htail

lemma unifDegree_congr_fv [DecidableEq B] [DecidableEq V]
    (T : TNorm) (R_A : FuzzyRel (HeadAtom F V)) {sig : Signature B F V}
    {σ₁ σ₂ : Subst B F V} (hσ₁ : IsWellTypedSubst sig σ₁) (hσ₂ : IsWellTypedSubst sig σ₂) :
    ∀ {P : PatternUnifProb sig},
      (∀ eq ∈ P, ∀ X ∈ eq.fv, σ₁ X = σ₂ X) →
      unifDegree T R_A P.toUnifProb hσ₁ = unifDegree T R_A P.toUnifProb hσ₂
  | [], _ => rfl
  | eq :: P, h => by
    rw [PatternUnifProb.toUnifProb_cons, unifDegree_cons, unifDegree_cons]
    have heq :
        termSim T R_A (hasType_subst hσ₁ eq.toUnifEq.lhs_wt)
          (hasType_subst hσ₁ eq.toUnifEq.rhs_wt) =
        termSim T R_A (hasType_subst hσ₂ eq.toUnifEq.lhs_wt)
          (hasType_subst hσ₂ eq.toUnifEq.rhs_wt) := by
      refine termSim_congr_eta T R_A _ _ _ _ ?_ ?_
      · exact etaLongBetaNorm_subst_congr_fv hσ₁ hσ₂ eq.toUnifEq.lhs_wt fun X hX ↦ by
          have h1 := h eq List.mem_cons_self X (by
            rw [PatternUnifEq.fv_apply]; exact Finset.mem_union_left _ hX)
          exact etaLongBetaNorm_congr_term h1 _ _
      · exact etaLongBetaNorm_subst_congr_fv hσ₁ hσ₂ eq.toUnifEq.rhs_wt fun X hX ↦ by
          have h1 := h eq List.mem_cons_self X (by
            rw [PatternUnifEq.fv_apply]; exact Finset.mem_union_right _ hX)
          exact etaLongBetaNorm_congr_term h1 _ _
    rw [heq, unifDegree_congr_fv T R_A hσ₁ hσ₂ fun e he ↦ h e (List.mem_cons_of_mem _ he)]

private lemma unifDegree_eq_one_of_forall [DecidableEq B]
    (T : TNorm) (R_A : FuzzyRel (HeadAtom F V))
    {sig : Signature B F V} {σ : Subst B F V} (hσ : IsWellTypedSubst sig σ) :
    ∀ {P : UnifProb sig},
      (∀ eq ∈ P, termSim T R_A (hasType_subst hσ eq.lhs_wt) (hasType_subst hσ eq.rhs_wt) = 1) →
      unifDegree T R_A P hσ = 1
  | [], _ => rfl
  | eq :: P, h => by
    rw [unifDegree_cons, h eq List.mem_cons_self, T.one_left]
    exact unifDegree_eq_one_of_forall T R_A hσ fun e he ↦ h e (List.mem_cons_of_mem _ he)

/-- Exact $\eta$-long $\beta$-normal form of `(projFlexTerm F xs τs H zs).toTerm` under a
substitution mapping `H` to `(NormalTerm.lams ζs u_H).toTerm`. -/
lemma etaLongBetaNorm_subst_projFlexTerm {sig : Signature B F V}
    {τ₁ : Subst B F V} (hτ₁ : IsWellTypedSubst sig τ₁)
    {xs zs : List ℕ} {τs ζs : List (SimpleType B)} {δ : B} {H : V}
    (hH : sig.varType H = mkArrow ζs (.base δ))
    (hlen_zs : zs.length = ζs.length)
    {u_H : NormalTerm B F V}
    (hu_H_wt : NormalTerm.WellTyped sig ζs.reverse u_H (.base δ))
    (hτ₁H : τ₁ H = (NormalTerm.lams ζs u_H).toTerm)
    (hwt_proj : NipkowTerm.WellTyped sig [] (projFlexTerm F xs τs H zs) (mkArrow τs (.base δ))) :
    etaLongBetaNorm (hasType_subst hτ₁ hwt_proj.toTerm_hasType) =
      NormalTerm.lams τs (u_H.instBVar (posInBoundVars xs zs)) := by
  have hproj : projFlexTerm F xs τs H zs =
      NipkowTerm.lams τs (.flex H (posInBoundVars xs zs)) := rfl
  have hbody : NipkowTerm.WellTyped sig (τs.reverse ++ [])
      (.flex H (posInBoundVars xs zs)) (.base δ) := by
    have hs := hwt_proj.stripLams
    simpa [hproj] using hs
  have hwt_cast : NipkowTerm.WellTyped sig []
      (NipkowTerm.lams τs (.flex H (posInBoundVars xs zs))) (mkArrow τs (.base δ)) :=
    hproj ▸ hwt_proj
  have hlams := etaLongBetaNorm_subst_lams hτ₁ hwt_cast hbody
  have hirrel := etaLongBetaNorm_congr_term (congrArg (fun u ↦ u.toTerm.subst τ₁) hproj)
    (hasType_subst hτ₁ hwt_proj.toTerm_hasType) (hasType_subst hτ₁ hwt_cast.toTerm_hasType)
  rw [hirrel, hlams]
  congr 1
  have hbody' : NipkowTerm.WellTyped sig τs.reverse
      (.flex H (posInBoundVars xs zs)) (.base δ) := by
    simpa using hbody
  have hpos_len : (posInBoundVars xs zs).length = ζs.length := by
    rw [posInBoundVars_def', List.length_map, hlen_zs]
  have hpos_wt : ∀ (k : ℕ) (hk : k < (posInBoundVars xs zs).length),
      τs.reverse[(posInBoundVars xs zs)[k]]? = some (ζs[k]'(hpos_len ▸ hk)) := by
    cases hbody' with
    | @flex _ _ ζs' _ _ hH' hlen' hxs' =>
      have hζ : ζs' = ζs := (mkArrow_base_inj (hH'.symm.trans hH)).1
      subst hζ
      exact hxs'
  have hflex := etaLongBetaNorm_subst_flex hτ₁ hH hpos_len hpos_wt hbody'
  have hirrel_b := etaLongBetaNorm_cast_ctx' (List.append_nil _)
    (hasType_subst hτ₁ hbody.toTerm_hasType) (hasType_subst hτ₁ hbody'.toTerm_hasType)
  rw [hirrel_b, hflex]
  have hlams_wt :
      NormalTerm.WellTyped sig [] (NormalTerm.lams ζs u_H) (mkArrow ζs (.base δ)) :=
    NormalTerm.WellTyped.lams (by simpa using hu_H_wt)
  have hcongrH : etaLongBetaNorm (hτ₁ H) = NormalTerm.lams ζs u_H := by
    have h1 := etaLongBetaNorm_congr_term hτ₁H (hτ₁ H) (hH ▸ hlams_wt.toTerm_hasType)
    have h2 := etaLongBetaNorm_cast_ty' hH (hH ▸ hlams_wt.toTerm_hasType) hlams_wt.toTerm_hasType
    exact h1.trans (h2.trans (etaLongBetaNorm_eq_self hlams_wt))
  rw [hcongrH, NormalTerm.stripLams_lams]

private def substArgList [DecidableEq V] (Hs : List V) (ts : List (Term B F V))
    (τ : Subst B F V) (X : V) : Term B F V :=
  match Hs, ts with
  | [], _ => τ X
  | _, [] => τ X
  | H :: Hs', t :: ts' => if X = H then t else substArgList Hs' ts' τ X

private lemma substArgList_getElem [DecidableEq V] :
    ∀ {Hs : List V} {ts : List (Term B F V)} (τ : Subst B F V),
      Hs.Nodup → ∀ (hlen : Hs.length = ts.length) (k : ℕ) (hk : k < Hs.length),
        substArgList Hs ts τ Hs[k] = ts[k]'(hlen ▸ hk)
  | [], _, _, _, _, _, hk => by simp at hk
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | H :: Hs', t :: ts', τ, hnodup, hlen, k, hk => by
    rw [List.nodup_cons] at hnodup
    cases k with
    | zero => simp [substArgList]
    | succ k =>
      have hk' : k < Hs'.length := by simpa using hk
      have hne : Hs'[k] ≠ H := fun heq ↦ hnodup.1 (heq ▸ List.getElem_mem hk')
      simp only [List.getElem_cons_succ, substArgList, ite_eq_right hne]
      exact substArgList_getElem τ hnodup.2 (Nat.succ.inj hlen) k hk'

private lemma substArgList_not_mem [DecidableEq V] :
    ∀ {Hs : List V} {ts : List (Term B F V)} (τ : Subst B F V) {X : V},
      X ∉ Hs → substArgList Hs ts τ X = τ X
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | H :: Hs', t :: ts', τ, X, hnot => by
    have hne : X ≠ H := fun h ↦ hnot (h ▸ List.mem_cons_self)
    have hnot' : X ∉ Hs' := fun h ↦ hnot (List.mem_cons_of_mem _ h)
    simp only [substArgList, ite_eq_right hne]
    exact substArgList_not_mem τ hnot'

private lemma substArgList_wellTyped [DecidableEq V] {sig : Signature B F V} :
    ∀ {Hs : List V} {ts : List (Term B F V)} {τ : Subst B F V},
      IsWellTypedSubst sig τ → ∀ (hlen : Hs.length = ts.length),
      (∀ (k : ℕ) (hk : k < Hs.length), HasType sig [] (ts[k]'(hlen ▸ hk)) (sig.varType Hs[k])) →
      IsWellTypedSubst sig (substArgList Hs ts τ)
  | [], _, _, hτ, _, _ => hτ
  | _ :: _, [], _, hτ, hlen, _ => by simp at hlen
  | H :: Hs', t :: ts', τ, hτ, hlen, hts => fun X ↦ by
    dsimp only [substArgList]
    by_cases hX : X = H
    · subst hX; rw [ite_eq_left rfl]; exact hts 0 (Nat.zero_lt_succ _)
    · rw [ite_eq_right hX]
      exact substArgList_wellTyped hτ (Nat.succ.inj hlen)
        (fun k hk ↦ hts (k + 1) (Nat.succ_lt_succ hk)) X

private lemma substArgList_fv_mem [DecidableEq V] :
    ∀ {Hs : List V} {ts : List (Term B F V)} {τ : Subst B F V} {X Z : V},
      ∀ (hlen : Hs.length = ts.length),
      Z ∈ (substArgList Hs ts τ X).fv →
      (∃ (k : ℕ) (hk : k < ts.length), X = Hs[k]'(hlen.symm ▸ hk) ∧ Z ∈ ts[k].fv) ∨
        (X ∉ Hs ∧ Z ∈ (τ X).fv)
  | [], _, _, _, _, _, hZ => Or.inr ⟨by simp, hZ⟩
  | _ :: _, [], _, _, _, hlen, _ => by simp at hlen
  | H :: Hs', t :: ts', τ, X, Z, hlen, hZ => by
    dsimp only [substArgList] at hZ
    by_cases hX : X = H
    · subst hX; rw [ite_eq_left rfl] at hZ
      exact Or.inl ⟨0, Nat.zero_lt_succ _, rfl, hZ⟩
    · rw [ite_eq_right hX] at hZ
      rcases substArgList_fv_mem (Nat.succ.inj hlen) hZ with
        ⟨k, hk, hXk, hZk⟩ | ⟨hnot, hZτ⟩
      · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, hXk, hZk⟩
      · refine Or.inr ⟨fun hm ↦ ?_, hZτ⟩
        rcases List.mem_cons.mp hm with rfl | h
        · exact hX rfl
        · exact hnot h

end CompleteStepHelpers

/-! ### `VE1` and `VE2` Completeness Constructions -/

section VarElimCompleteStep

variable {B : Type u} {F : Type v} {V : Type w}

private lemma ve1_rhs_norm_parts {sig : Signature B F V} {Γ : List (SimpleType B)}
    {a : HeadAtom F V} {ss : List (NipkowTerm B F V)} {σs : List (SimpleType B)} {δ : B}
    (hr : IsRigid a) (ha : a.hasType sig Γ (mkArrow σs (.base δ)))
    (hlen_ss : ss.length = σs.length)
    (hss : ∀ (k : ℕ) (hk : k < ss.length), ss[k].WellTyped sig Γ (σs[k]'(hlen_ss ▸ hk)))
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    (hwt_r : HasType sig Γ (NipkowTerm.rigid a ss).toTerm (.base δ)) :
    ∃ args' : List (NormalTerm B F V),
      etaLongBetaNorm (hasType_subst hτ hwt_r) = .neutral a args' ∧
      ∃ (hlen' : args'.length = σs.length),
      ∀ (k : ℕ) (hk : k < σs.length),
        args'[k]'(hlen' ▸ hk) =
          etaLongBetaNorm (hasType_subst hτ (hss k (hlen_ss ▸ hk)).toTerm_hasType) := by
  have hfa : List.Forall₂ (HasType sig Γ) (ss.map NipkowTerm.toTerm) σs := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hlen_ss], fun k hk _ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact (hss k (by simpa using hk)).toTerm_hasType
  have extract_args : ∀ {args' : List (NormalTerm B F V)},
      List.Forall₂ (fun t nt ↦ ∃ (σ' : SimpleType B) (ht : HasType sig Γ t σ'),
        nt = etaLongBetaNorm (hasType_subst hτ ht)) (ss.map NipkowTerm.toTerm) args' →
      ∃ (hlen' : args'.length = σs.length),
      ∀ (k : ℕ) (hk : k < σs.length),
        args'[k]'(hlen' ▸ hk) =
          etaLongBetaNorm (hasType_subst hτ (hss k (hlen_ss ▸ hk)).toTerm_hasType) := by
    intro args' hrel
    have hlen' : args'.length = σs.length := hrel.length_eq.symm.trans (by simp [hlen_ss])
    refine ⟨hlen', fun k hk ↦ ?_⟩
    obtain ⟨σ', ht', heq_k⟩ := (List.forall₂_iff_get.mp hrel).2 k (by simp [hlen_ss, hk])
      (by simp [hlen', hk])
    simp only [List.get_eq_getElem, List.getElem_map] at ht' heq_k
    have hσ' : σ' = σs[k]'hk := ht'.unique (hss k (hlen_ss ▸ hk)).toTerm_hasType
    subst hσ'
    exact heq_k.trans (etaLongBetaNorm_irrel _ _)
  cases a with
  | fvar _ => exact False.elim hr
  | const c =>
    have hc : sig.constType c = mkArrow σs (.base δ) := ha
    obtain ⟨args', heq, hrel⟩ := etaLongBetaNorm_subst_const_apps hτ hc hfa
    have hcongr := etaLongBetaNorm_congr_term
      (by rw [NipkowTerm.toTerm_rigid]; rfl)
      (hasType_subst hτ hwt_r) (hasType_subst hτ (HasType.apps (hc ▸ HasType.const) hfa))
    obtain ⟨hlen', hget⟩ := extract_args hrel
    exact ⟨args', hcongr.trans heq, hlen', hget⟩
  | bvar i =>
    have hi : Γ[i]? = some (mkArrow σs (.base δ)) := ha
    obtain ⟨args', heq, hrel⟩ := etaLongBetaNorm_subst_bvar_apps hτ hi hfa
    have hcongr := etaLongBetaNorm_congr_term
      (by rw [NipkowTerm.toTerm_rigid]; rfl)
      (hasType_subst hτ hwt_r) (hasType_subst hτ (HasType.apps (HasType.bvar hi) hfa))
    obtain ⟨hlen', hget⟩ := extract_args hrel
    exact ⟨args', hcongr.trans heq, hlen', hget⟩

private lemma ve1_normArgs_eq {sig : Signature B F V}
    {Γ : List (SimpleType B)} {xs₁ : List ℕ} {τs : List (SimpleType B)}
    {σs : List (SimpleType B)} {Hs : List V} (hHs_len : Hs.length = σs.length)
    (hHs_ty : ∀ (k : ℕ) (hk : k < Hs.length), sig.varType Hs[k] = (σs.map (mkArrow τs))[k]?)
    (hlen_xs : xs₁.length = τs.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs₁.length), Γ[xs₁[k]]? = some (τs[k]'(hlen_xs ▸ hk)))
    {τ₁ : Subst B F V} (hτ₁ : IsWellTypedSubst sig τ₁)
    {args' : List (NormalTerm B F V)} (hlen_args' : args'.length = σs.length)
    (hargs'_wt : ∀ (k : ℕ) (hk : k < σs.length),
      NormalTerm.WellTyped sig Γ (args'[k]'(by omega)) σs[k])
    (hargs'_sub : ∀ (k : ℕ) (hk : k < σs.length),
      NormalTerm.BVarInSubset xs₁ 0 (args'[k]'(by omega)))
    (hτ₁_Hs : ∀ (k : ℕ) (hk : k < σs.length),
      τ₁ (Hs[k]'(by omega)) =
        (NormalTerm.lams τs ((args'[k]'(by omega)).abstractBVar 0 xs₁)).toTerm)
    {normArgs : List (NormalTerm B F V)}
    (hrel : List.Forall₂ (fun t nt ↦ ∃ (σ' : SimpleType B) (ht : HasType sig τs.reverse t σ'),
        nt = etaLongBetaNorm (hasType_subst hτ₁ ht))
      ((List.ofFn fun k : Fin σs.length ↦
        NipkowTerm.etaExpandFlex (Hs[k.1]'(by omega)) (List.range τs.length).reverse σs[k.1]).map
          NipkowTerm.toTerm)
      normArgs) :
    normArgs = args'.map (NormalTerm.abstractBVar 0 xs₁) := by
  have hlen_n : normArgs.length = σs.length := hrel.length_eq.symm.trans (by simp)
  refine List.ext_getElem (by simp [hlen_n, hlen_args']) fun k hk₁ hk₂ ↦ ?_
  have hk : k < σs.length := hlen_n ▸ hk₁
  simp only [List.getElem_map]
  obtain ⟨σ', ht', heq_k⟩ := (List.forall₂_iff_get.mp hrel).2 k (by simp [hk]) hk₁
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn] at ht' heq_k
  have htyk := hHs_ty k (by omega)
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map, Option.some.injEq] at htyk
  have hrev_len : (List.range τs.length).reverse.length = τs.length := by simp
  have hrev_xs : ∀ (j : ℕ) (hj : j < (List.range τs.length).reverse.length),
      τs.reverse[(List.range τs.length).reverse[j]]? = some (τs[j]'(hrev_len ▸ hj)) := by
    intro j hj
    have hj_lt : j < τs.length := by simpa using hj
    rw [List.getElem_reverse (by simp; omega)]
    simp only [List.length_range, List.getElem_range]
    rw [List.getElem?_reverse (by omega),
      show τs.length - 1 - (τs.length - 1 - j) = j by omega,
      List.getElem?_eq_getElem hj_lt]
  have heta_wt := (NipkowTerm.WellTyped.etaExpandFlex htyk hrev_len hrev_xs).toTerm_hasType
  have hσ' : σ' = σs[k]'hk := ht'.unique heta_wt
  subst hσ'
  rw [heq_k, etaLongBetaNorm_irrel (hasType_subst hτ₁ ht') (hasType_subst hτ₁ heta_wt),
    etaLongBetaNorm_subst_etaExpandFlex hτ₁ htyk hrev_len hrev_xs]
  have habs_wt : NormalTerm.WellTyped sig τs.reverse
      ((args'[k]'(by omega)).abstractBVar 0 xs₁) σs[k] :=
    NormalTerm.WellTyped.abstractBVar_nil hlen_xs hxs (hargs'_wt k hk) (hargs'_sub k hk)
  have hlams_wt : NormalTerm.WellTyped sig []
      (NormalTerm.lams τs ((args'[k]'(by omega)).abstractBVar 0 xs₁)) (mkArrow τs σs[k]) :=
    NormalTerm.WellTyped.lams (by simpa using habs_wt)
  have hnorm_H : etaLongBetaNorm (hτ₁ (Hs[k]'(by omega))) =
      NormalTerm.lams τs ((args'[k]'(by omega)).abstractBVar 0 xs₁) := by
    have h1 := etaLongBetaNorm_congr_term (hτ₁_Hs k hk) (hτ₁ (Hs[k]'(by omega)))
      (htyk ▸ hlams_wt.toTerm_hasType)
    have h2 := etaLongBetaNorm_cast_ty' htyk (htyk ▸ hlams_wt.toTerm_hasType)
      hlams_wt.toTerm_hasType
    exact h1.trans (h2.trans (etaLongBetaNorm_eq_self hlams_wt))
  rw [hnorm_H, NormalTerm.stripLams_lams]
  exact NormalTerm.instBVar_reverse_range habs_wt

private lemma etaLongBetaNorm_subst_ve1Term {sig : Signature B F V} {Γ : List (SimpleType B)}
    {F₁ : V} {xs₁ : List ℕ} {τs : List (SimpleType B)} {δ : B}
    {a : HeadAtom F V} {σs : List (SimpleType B)} {Hs : List V}
    (hF : sig.varType F₁ = mkArrow τs (.base δ))
    (hlen_xs : xs₁.length = τs.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs₁.length), Γ[xs₁[k]]? = some (τs[k]'(hlen_xs ▸ hk)))
    (hr : IsRigid a) (ha : a.hasType sig Γ (mkArrow σs (.base δ))) (hin : a.inContext xs₁)
    (hHs_len : Hs.length = σs.length)
    (hHs_ty : ∀ (k : ℕ) (hk : k < Hs.length), sig.varType Hs[k] = (σs.map (mkArrow τs))[k]?)
    {τ₁ : Subst B F V} (hτ₁ : IsWellTypedSubst sig τ₁)
    {args' : List (NormalTerm B F V)} (hlen_args' : args'.length = σs.length)
    (hargs'_wt : ∀ (k : ℕ) (hk : k < σs.length),
      NormalTerm.WellTyped sig Γ (args'[k]'(by omega)) σs[k])
    (hargs'_sub : ∀ (k : ℕ) (hk : k < σs.length),
      NormalTerm.BVarInSubset xs₁ 0 (args'[k]'(by omega)))
    (hτ₁_Hs : ∀ (k : ℕ) (hk : k < σs.length),
      τ₁ (Hs[k]'(by omega)) =
        (NormalTerm.lams τs ((args'[k]'(by omega)).abstractBVar 0 xs₁)).toTerm)
    (ht₁_wt : NipkowTerm.WellTyped sig [] (ve1Term xs₁ τs a σs Hs hHs_len) (mkArrow τs (.base δ))) :
    etaLongBetaNorm (hasType_subst hτ₁ (hF ▸ ht₁_wt.toTerm_hasType)) =
      NormalTerm.lams τs (.neutral (a.liftInLams xs₁ τs)
        (args'.map (NormalTerm.abstractBVar 0 xs₁))) := by
  have hcastF : etaLongBetaNorm (hasType_subst hτ₁ (hF ▸ ht₁_wt.toTerm_hasType)) =
      etaLongBetaNorm (hasType_subst hτ₁ ht₁_wt.toTerm_hasType) :=
    etaLongBetaNorm_cast_ty' hF _ _
  rw [hcastF]
  let argList : List (NipkowTerm B F V) :=
    List.ofFn fun k : Fin σs.length ↦
      NipkowTerm.etaExpandFlex (Hs[k.1]'(by omega)) (List.range τs.length).reverse σs[k.1]
  have ht₁_eq : ve1Term xs₁ τs a σs Hs hHs_len =
      NipkowTerm.lams τs (.rigid (a.liftInLams xs₁ τs) argList) := rfl
  have hbody_wt : NipkowTerm.WellTyped sig (τs.reverse ++ [])
      (.rigid (a.liftInLams xs₁ τs) argList) (.base δ) := by
    have hs := ht₁_wt.stripLams
    simpa [ht₁_eq] using hs
  have hwt_cast : NipkowTerm.WellTyped sig []
      (NipkowTerm.lams τs (.rigid (a.liftInLams xs₁ τs) argList)) (mkArrow τs (.base δ)) :=
    ht₁_eq ▸ ht₁_wt
  have hlams := etaLongBetaNorm_subst_lams hτ₁ hwt_cast hbody_wt
  rw [etaLongBetaNorm_congr_term (congrArg (fun u ↦ u.toTerm.subst τ₁) ht₁_eq)
    (hasType_subst hτ₁ ht₁_wt.toTerm_hasType)
    (hasType_subst hτ₁ hwt_cast.toTerm_hasType), hlams]
  congr 1
  have hbody_wt' : NipkowTerm.WellTyped sig τs.reverse
      (.rigid (a.liftInLams xs₁ τs) argList) (.base δ) := by
    simpa using hbody_wt
  have harg_wt : ∀ (k : ℕ) (hk : k < argList.length),
      argList[k].WellTyped sig τs.reverse (σs[k]'(by simp [argList] at hk; omega)) := by
    intro k hk
    have hk_σ : k < σs.length := by simpa [argList] using hk
    have htyk := hHs_ty k (by omega)
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map, Option.some.injEq] at htyk
    have hrev_len : (List.range τs.length).reverse.length = τs.length := by simp
    have hrev_xs : ∀ (j : ℕ) (hj : j < (List.range τs.length).reverse.length),
        τs.reverse[(List.range τs.length).reverse[j]]? = some (τs[j]'(hrev_len ▸ hj)) := by
      intro j hj
      have hj_lt : j < τs.length := by simpa using hj
      rw [List.getElem_reverse (by simp; omega)]
      simp only [List.length_range, List.getElem_range]
      rw [List.getElem?_reverse (by omega),
        show τs.length - 1 - (τs.length - 1 - j) = j by omega,
        List.getElem?_eq_getElem hj_lt]
    simpa [argList] using NipkowTerm.WellTyped.etaExpandFlex htyk hrev_len hrev_xs
  have hfa : List.Forall₂ (HasType sig τs.reverse) (argList.map NipkowTerm.toTerm) σs := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [argList], fun k hk _ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact (harg_wt k (by simpa using hk)).toTerm_hasType
  have ha_lift := headAtom_liftInLams_hasType hlen_xs hxs ha hin
  cases a with
  | fvar _ => exact False.elim hr
  | const c =>
    have ha' : (HeadAtom.const (V := V) c).liftInLams xs₁ τs = .const c := rfl
    have hc : sig.constType c = mkArrow σs (.base δ) := by simpa [ha'] using ha_lift
    obtain ⟨normArgs, heq, hrel⟩ := etaLongBetaNorm_subst_const_apps hτ₁ hc hfa
    have hterm_eq : (NipkowTerm.rigid ((HeadAtom.const (V := V) c).liftInLams xs₁ τs)
        argList).toTerm = (Term.const c).apps (argList.map NipkowTerm.toTerm) := by
      rw [ha', NipkowTerm.toTerm_rigid]; rfl
    have hnorm_eq := (etaLongBetaNorm_cast_ctx' (List.append_nil _)
      (hasType_subst hτ₁ hbody_wt.toTerm_hasType)
      (hasType_subst hτ₁ hbody_wt'.toTerm_hasType)).trans
      ((etaLongBetaNorm_congr_term (congrArg (Term.subst τ₁) hterm_eq)
        (hasType_subst hτ₁ hbody_wt'.toTerm_hasType)
        (hasType_subst hτ₁ (HasType.apps (hc ▸ HasType.const) hfa))).trans heq)
    rw [hnorm_eq, ha', ve1_normArgs_eq hHs_len hHs_ty hlen_xs hxs hτ₁ hlen_args'
      hargs'_wt hargs'_sub hτ₁_Hs hrel]
  | bvar i =>
    have ha' : (HeadAtom.bvar (F := F) (V := V) i).liftInLams xs₁ τs =
        .bvar (τs.length - 1 - xs₁.idxOf i) := rfl
    have hi : τs.reverse[τs.length - 1 - xs₁.idxOf i]? = some (mkArrow σs (.base δ)) := by
      simpa [ha', HeadAtom.hasType_bvar] using ha_lift
    obtain ⟨normArgs, heq, hrel⟩ := etaLongBetaNorm_subst_bvar_apps hτ₁ hi hfa
    have hterm_eq : (NipkowTerm.rigid ((HeadAtom.bvar (F := F) (V := V) i).liftInLams xs₁ τs)
        argList).toTerm =
        (Term.bvar (τs.length - 1 - xs₁.idxOf i)).apps (argList.map NipkowTerm.toTerm) := by
      rw [ha', NipkowTerm.toTerm_rigid]; rfl
    have hnorm_eq := (etaLongBetaNorm_cast_ctx' (List.append_nil _)
      (hasType_subst hτ₁ hbody_wt.toTerm_hasType)
      (hasType_subst hτ₁ hbody_wt'.toTerm_hasType)).trans
      ((etaLongBetaNorm_congr_term (congrArg (Term.subst τ₁) hterm_eq)
        (hasType_subst hτ₁ hbody_wt'.toTerm_hasType)
        (hasType_subst hτ₁ (HasType.apps (HasType.bvar hi) hfa))).trans heq)
    rw [hnorm_eq, ha', ve1_normArgs_eq hHs_len hHs_ty hlen_xs hxs hτ₁ hlen_args'
      hargs'_wt hargs'_sub hτ₁_Hs hrel]

private lemma instBVar_lifted_neutral
    {xs₁ : List ℕ} {τs : List (SimpleType B)} {a : HeadAtom F V}
    {σs : List (SimpleType B)}
    (hr : IsRigid a) (hin : a.inContext xs₁) (hlen_xs : xs₁.length = τs.length)
    {args' : List (NormalTerm B F V)} (hlen_args' : args'.length = σs.length)
    (hargs'_sub : ∀ (k : ℕ) (hk : k < σs.length),
      NormalTerm.BVarInSubset xs₁ 0 (args'[k]'(by omega))) :
    (NormalTerm.neutral (a.liftInLams xs₁ τs)
        (args'.map (NormalTerm.abstractBVar 0 xs₁))).instBVar xs₁ =
      .neutral a args' := by
  have hargs :
      (args'.map (NormalTerm.abstractBVar 0 xs₁)).map (NormalTerm.instBVar xs₁) = args' := by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    simp only [List.getElem_map]
    exact NormalTerm.instBVar_abstractBVar xs₁ (hargs'_sub k (hlen_args' ▸ hk₂))
  cases a with
  | fvar _ => exact False.elim hr
  | const c =>
    have ha' : (HeadAtom.const (V := V) c).liftInLams xs₁ τs = .const c := rfl
    rw [ha', NormalTerm.instBVar_neutral_const, hargs]
  | bvar i =>
    have ha' : (HeadAtom.bvar (F := F) (V := V) i).liftInLams xs₁ τs =
        .bvar (τs.length - 1 - xs₁.idxOf i) := rfl
    rw [ha', NormalTerm.instBVar_neutral_bvar, hargs]
    have hidx : xs₁.idxOf i < xs₁.length := List.idxOf_lt_length_iff.mpr hin
    have hilt : τs.length - 1 - xs₁.idxOf i < xs₁.length := by omega
    rw [instIdx_lt xs₁ _ hilt]
    have hsub : xs₁.length - 1 - (τs.length - 1 - xs₁.idxOf i) = xs₁.idxOf i := by omega
    simp_rw [hsub]
    rw [List.getElem_idxOf hidx]

/-- Single-step completeness for `VarElimStep.ve1`. -/
theorem varElimStep_complete_ve1 [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsProximityRel R_A)
    {V₀ avoid₀ : Finset V} {k : ℕ} {eq₁ : PatternUnifEq sig} {Q₀ : PatternUnifProb sig}
    {φ : PatternSubst B F V} {avoid U_avoid : Finset V}
    {F₁ : V} {xs₁ : List ℕ} {τs : List (SimpleType B)} {δ : B}
    {a : HeadAtom F V} {ss : List (NipkowTerm B F V)} {σs : List (SimpleType B)} {Hs : List V}
    (hinv : VarElimInv sig V₀ avoid₀ k (eq₁ :: Q₀) φ avoid)
    (hlhs₁ : eq₁.lhs = .flex F₁ xs₁) (hrhs₁ : eq₁.rhs = .rigid a ss) (hty₁ : eq₁.ty = .base δ)
    (hF : sig.varType F₁ = mkArrow τs (.base δ)) (hlen_xs : xs₁.length = τs.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs₁.length), eq₁.ctx[xs₁[k]]? = some (τs[k]'(hlen_xs ▸ hk)))
    (hr : IsRigid a) (ha : a.hasType sig eq₁.ctx (mkArrow σs (.base δ)))
    (hin : a.inContext xs₁) (hlen_ss : ss.length = σs.length)
    (hss : ∀ (k : ℕ) (hk : k < ss.length), ss[k].WellTyped sig eq₁.ctx (σs[k]'(hlen_ss ▸ hk)))
    (hHs_len : Hs.length = σs.length) (hHs_nodup : Hs.Nodup)
    (hHs_fresh : ∀ H ∈ Hs, H ∉ avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀))
    (hHs_ty : ∀ (k : ℕ) (hk : k < Hs.length), sig.varType Hs[k] = (σs.map (mkArrow τs))[k]?)
    (hxs_nodup : xs₁.Nodup) (hss_pat : ∀ u ∈ ss, IsNipkowPattern u)
    {d : unitInterval} (hd_pos : 0 < d)
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    (hdeg : d ≤ unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb (eq₁ :: Q₀)) hτ)
    (hτ_none : ∀ X ∉ avoid, τ X = .fvar X)
    (hτ_ran : ∀ X ∈ avoid, ∀ Z ∈ (τ X).fv, Z ∈ U_avoid → Z ∈ avoid₀) :
    let t₁ := ve1Term xs₁ τs a σs Hs hHs_len
    let ϑ := singlePatternSubst F₁ t₁
    let subEqs := ve1SubEqs eq₁ xs₁ hxs_nodup hlen_xs hxs ss σs hlen_ss hss hss_pat Hs
      hHs_len hHs_ty
    let avoid' := avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀) ∪ Hs.toFinset
    ∃ (hwt_ϑ : IsWellTypedPatternSubst sig ϑ), IsPatternPatternSubst ϑ ∧
      ∃ (τ₁ : Subst B F V) (hτ₁ : IsWellTypedSubst sig τ₁),
      (∀ X ∈ avoid, (ϑ.toSubst X).fv ⊆ avoid') ∧
      d ≤ unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb (subEqs ++ Q₀)) hτ₁ ∧
      (∀ X ∉ avoid', τ₁ X = .fvar X) ∧
      (∀ X ∈ avoid', ∀ Z ∈ (τ₁ X).fv, Z ∈ U_avoid → Z ∈ avoid₀) ∧
      (∀ X Z, Z ∈ (τ₁ X).fv → ∃ Y, Z ∈ (τ Y).fv) ∧
      (∀ X ∈ avoid, τ₁ X = τ X) ∧
      (∀ X ∈ avoid, d ≤ termSim TNorm.godel R_A (hasType_subst hτ₁ (hwt_ϑ.toSubst X)) (hτ X)) := by
  have hQfv_av : PatternUnifProb.fv (eq₁ :: Q₀) ⊆ avoid := hinv.2.2.2.2.2.2.2.1
  let t₁ := ve1Term xs₁ τs a σs Hs hHs_len
  let ϑ := singlePatternSubst F₁ t₁
  let subEqs := ve1SubEqs eq₁ xs₁ hxs_nodup hlen_xs hxs ss σs hlen_ss hss hss_pat Hs hHs_len hHs_ty
  let avoid' := avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀) ∪ Hs.toFinset
  have ht₁_wt : NipkowTerm.WellTyped sig [] t₁ (mkArrow τs (.base δ)) :=
    ve1Term_wellTyped hlen_xs hxs hr ha hin Hs hHs_len hHs_ty
  have hwt_ϑ : IsWellTypedPatternSubst sig ϑ := fun X u hu ↦ by
    simp only [ϑ, singlePatternSubst_apply] at hu
    split_ifs at hu with hX
    subst hX; cases hu; rw [hF]; exact ht₁_wt
  have hpat_ϑ : IsPatternPatternSubst ϑ := fun X u hu ↦ by
    simp only [ϑ, singlePatternSubst_apply] at hu
    split_ifs at hu with hX
    cases hu; exact ve1Term_isNipkowPattern hr σs Hs hHs_len
  have hdeg' := hdeg
  rw [PatternUnifProb.toUnifProb_cons, unifDegree_cons, TNorm.godel_apply] at hdeg'
  have hd_eq₁ : d ≤ termSim TNorm.godel R_A
      (hasType_subst hτ eq₁.toUnifEq.lhs_wt) (hasType_subst hτ eq₁.toUnifEq.rhs_wt) :=
    hdeg'.trans (min_le_left _ _)
  have hd_Q₀ : d ≤ unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb Q₀) hτ :=
    hdeg'.trans (min_le_right _ _)
  have hwt_l : NipkowTerm.WellTyped sig eq₁.ctx (.flex F₁ xs₁) (.base δ) :=
    hty₁ ▸ hlhs₁ ▸ eq₁.lhs_wt
  have hwt_r : NipkowTerm.WellTyped sig eq₁.ctx (.rigid a ss) (.base δ) :=
    hty₁ ▸ hrhs₁ ▸ eq₁.rhs_wt
  have hL_norm : etaLongBetaNorm (hasType_subst hτ hwt_l.toTerm_hasType) =
      (NormalTerm.stripLams τs.length (etaLongBetaNorm (hτ F₁))).instBVar xs₁ :=
    etaLongBetaNorm_subst_flex hτ hF hlen_xs hxs hwt_l
  obtain ⟨args', hR_norm, hlen_args', hargs'_eq⟩ :=
    ve1_rhs_norm_parts hr ha hlen_ss hss hτ hwt_r.toTerm_hasType
  have hL_eq : etaLongBetaNorm (hasType_subst hτ eq₁.toUnifEq.lhs_wt) =
      etaLongBetaNorm (hasType_subst hτ hwt_l.toTerm_hasType) :=
    etaLongBetaNorm_subst_cast' hτ rfl (by rw [← hlhs₁]; rfl) hty₁
      eq₁.toUnifEq.lhs_wt hwt_l.toTerm_hasType
  have hR_eq : etaLongBetaNorm (hasType_subst hτ eq₁.toUnifEq.rhs_wt) =
      etaLongBetaNorm (hasType_subst hτ hwt_r.toTerm_hasType) :=
    etaLongBetaNorm_subst_cast' hτ rfl (by rw [← hrhs₁]; rfl) hty₁
      eq₁.toUnifEq.rhs_wt hwt_r.toTerm_hasType
  have hpos_sim : 0 < normalTermSim TNorm.godel R_A
      ((NormalTerm.stripLams τs.length (etaLongBetaNorm (hτ F₁))).instBVar xs₁)
      (.neutral a args') := by
    have h0 : 0 < termSim TNorm.godel R_A
        (hasType_subst hτ eq₁.toUnifEq.lhs_wt) (hasType_subst hτ eq₁.toUnifEq.rhs_wt) :=
      lt_of_lt_of_le hd_pos hd_eq₁
    change 0 < normalTermSim TNorm.godel R_A _ _ at h0
    rwa [hL_eq, hL_norm, hR_eq, hR_norm] at h0
  let ntF := etaLongBetaNorm (hτ F₁)
  let bodyF := NormalTerm.stripLams τs.length ntF
  have hntF_wt : NormalTerm.WellTyped sig [] ntF (mkArrow τs (.base δ)) :=
    hF ▸ etaLongBetaNorm_wellTyped (hτ F₁)
  have hbodyF_wt : NormalTerm.WellTyped sig τs.reverse bodyF (.base δ) := by
    simpa [bodyF] using hntF_wt.stripLams
  have hntF_eq : ntF = NormalTerm.lams τs bodyF :=
    NormalTerm.WellTyped.eq_lams_stripLams hntF_wt
  have hsub_all : NormalTerm.BVarInSubset xs₁ 0 (.neutral a args') :=
    normalTerm_bVarInSubset_right_of_instBVar_sim_pos hA hlen_xs hbodyF_wt hpos_sim
  have hargs'_sub : ∀ (k : ℕ) (hk : k < σs.length),
      NormalTerm.BVarInSubset xs₁ 0 (args'[k]'(by omega)) := by
    intro k hk
    have hmem : args'[k]'(by omega) ∈ args' := List.getElem_mem (by omega)
    cases a with
    | fvar _ => exact False.elim hr
    | const c =>
      simp only [NormalTerm.bVarInSubset_neutral_const] at hsub_all
      exact hsub_all _ hmem
    | bvar j =>
      simp only [NormalTerm.bVarInSubset_neutral_bvar] at hsub_all
      exact hsub_all.2 _ hmem
  have hargs'_wt : ∀ (k : ℕ) (hk : k < σs.length),
      NormalTerm.WellTyped sig eq₁.ctx (args'[k]'(by omega)) σs[k] := by
    intro k hk
    rw [hargs'_eq k hk]
    exact etaLongBetaNorm_wellTyped (hasType_subst hτ (hss k (by omega)).toTerm_hasType)
  let ts_Hs : List (Term B F V) := List.ofFn fun k : Fin σs.length ↦
    (NormalTerm.lams τs ((args'[k.1]'(by omega)).abstractBVar 0 xs₁)).toTerm
  have hlen_ts : Hs.length = ts_Hs.length := by simp [ts_Hs, hHs_len]
  have hts_wt : ∀ (k : ℕ) (hk : k < Hs.length),
      HasType sig [] (ts_Hs[k]'(by omega)) (sig.varType Hs[k]) := by
    intro k hk
    have hk_σ : k < σs.length := hHs_len ▸ hk
    have htyk := hHs_ty k hk
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map, Option.some.injEq] at htyk
    have habs_wt := NormalTerm.WellTyped.abstractBVar_nil hlen_xs hxs
      (hargs'_wt k hk_σ) (hargs'_sub k hk_σ)
    have hlams_wt : NormalTerm.WellTyped sig []
        (NormalTerm.lams τs ((args'[k]'(by omega)).abstractBVar 0 xs₁)) (mkArrow τs σs[k]) :=
      NormalTerm.WellTyped.lams (by simpa using habs_wt)
    simp only [ts_Hs, List.getElem_ofFn]
    exact htyk.symm ▸ hlams_wt.toTerm_hasType
  let τ₁ : Subst B F V := substArgList Hs ts_Hs τ
  have hτ₁ : IsWellTypedSubst sig τ₁ := substArgList_wellTyped hτ hlen_ts hts_wt
  have hτ₁_Hs : ∀ (k : ℕ) (hk : k < σs.length),
      τ₁ (Hs[k]'(by omega)) =
        (NormalTerm.lams τs ((args'[k]'(by omega)).abstractBVar 0 xs₁)).toTerm := by
    intro k hk
    dsimp only [τ₁]
    rw [substArgList_getElem τ hHs_nodup hlen_ts k (by omega)]
    simp [ts_Hs]
  have hts_fv_sub : ∀ (k : ℕ) (hk : k < ts_Hs.length) {Z : V},
      Z ∈ ts_Hs[k].fv → ∃ Y ∈ eq₁.rhs.toTerm.fv, Z ∈ (τ Y).fv := by
    intro k hk Z hZ
    have hk_σ : k < σs.length := by simpa [ts_Hs] using hk
    simp only [ts_Hs, List.getElem_ofFn, NormalTerm.fv_toTerm, NormalTerm.fv_lams,
      NormalTerm.fv_abstractBVar, hargs'_eq k hk_σ] at hZ
    have hsub1 := etaLongBetaNorm_fv_subset (hasType_subst hτ (hss k (by omega)).toTerm_hasType) hZ
    obtain ⟨Y, hY, hZY⟩ := Finset.mem_biUnion.mp (fv_subst_subset τ _ hsub1)
    refine ⟨Y, ?_, hZY⟩
    rw [hrhs₁, nipkowTerm_toTerm_fv_rigid]
    refine Finset.mem_union_right _ ?_
    rw [mem_foldr_fv_iff']
    exact ⟨ss[k]'(by omega), List.getElem_mem (by omega), hY⟩
  refine ⟨hwt_ϑ, hpat_ϑ, τ₁, hτ₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    rw [PatternSubst.toSubst_apply]
    simp only [singlePatternSubst_apply]
    split_ifs with hXF
    · exact (ve1Term_fv_subset hr σs Hs hHs_len).trans Finset.subset_union_right
    · simp only [Term.fv_fvar, Finset.singleton_subset_iff]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hX)
  · rw [PatternUnifProb.toUnifProb_append, unifDegree_append]
    have hsub_one : unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb subEqs) hτ₁ = 1 := by
      refine unifDegree_eq_one_of_forall TNorm.godel R_A hτ₁ fun e he ↦ ?_
      rw [toUnifProb_def'] at he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      dsimp only [subEqs] at he₀
      rw [ve1SubEqs_def''] at he₀
      obtain ⟨⟨k, hk_ss⟩, rfl⟩ := List.mem_ofFn.mp he₀
      have hk_σ : k < σs.length := hlen_ss ▸ hk_ss
      have htyk := hHs_ty k (by omega)
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map, Option.some.injEq] at htyk
      have hL_sub :
          etaLongBetaNorm (hasType_subst hτ₁
            (NipkowTerm.WellTyped.etaExpandFlex htyk hlen_xs hxs).toTerm_hasType) =
          args'[k]'(by omega) := by
        rw [etaLongBetaNorm_subst_etaExpandFlex hτ₁ htyk hlen_xs hxs]
        have habs_wt := NormalTerm.WellTyped.abstractBVar_nil hlen_xs hxs
          (hargs'_wt k hk_σ) (hargs'_sub k hk_σ)
        have hlams_wt : NormalTerm.WellTyped sig []
            (NormalTerm.lams τs ((args'[k]'(by omega)).abstractBVar 0 xs₁))
            (mkArrow τs σs[k]) :=
          NormalTerm.WellTyped.lams (by simpa using habs_wt)
        have hnorm_H : etaLongBetaNorm (hτ₁ (Hs[k]'(by omega))) =
            NormalTerm.lams τs ((args'[k]'(by omega)).abstractBVar 0 xs₁) := by
          have h1 := etaLongBetaNorm_congr_term (hτ₁_Hs k hk_σ) (hτ₁ (Hs[k]'(by omega)))
            (htyk ▸ hlams_wt.toTerm_hasType)
          have h2 := etaLongBetaNorm_cast_ty' htyk (htyk ▸ hlams_wt.toTerm_hasType)
            hlams_wt.toTerm_hasType
          exact h1.trans (h2.trans (etaLongBetaNorm_eq_self hlams_wt))
        rw [hnorm_H, NormalTerm.stripLams_lams]
        exact NormalTerm.instBVar_abstractBVar xs₁ (hargs'_sub k hk_σ)
      have hR_sub :
          etaLongBetaNorm (hasType_subst hτ₁ (hss k hk_ss).toTerm_hasType) =
          args'[k]'(by omega) := by
        rw [hargs'_eq k hk_σ]
        refine etaLongBetaNorm_subst_congr_fv hτ₁ hτ (hss k hk_ss).toTerm_hasType fun Y hY ↦ ?_
        have hY_fv : Y ∈ PatternUnifProb.fv (eq₁ :: Q₀) := by
          simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hrhs₁,
            nipkowTerm_toTerm_fv_rigid, headAtom_fv_eq_empty_of_isRigid hr, Finset.empty_union,
            Finset.mem_union]
          left; right; rw [mem_foldr_fv_iff']
          exact ⟨ss[k]'hk_ss, List.getElem_mem hk_ss, hY⟩
        have hY_not_Hs : Y ∉ Hs := fun hmem ↦ hHs_fresh Y hmem (Finset.mem_union_right _ hY_fv)
        exact etaLongBetaNorm_congr_term (substArgList_not_mem τ hY_not_Hs) _ _
      exact termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel hR _ _ (hL_sub.trans hR_sub.symm)
    have hQ₀_eq : unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb Q₀) hτ₁ =
        unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb Q₀) hτ := by
      refine unifDegree_congr_fv TNorm.godel R_A hτ₁ hτ fun e he X hX ↦ ?_
      have hX_fv : X ∈ PatternUnifProb.fv (eq₁ :: Q₀) := by
        rw [PatternUnifProb.fv_cons]; exact Finset.mem_union_right _ (mem_fv_of_mem' he hX)
      exact substArgList_not_mem τ fun hm ↦ hHs_fresh X hm (Finset.mem_union_right _ hX_fv)
    rw [hsub_one, TNorm.godel.one_left, hQ₀_eq]
    exact hd_Q₀
  · intro X hX
    have hX_av : X ∉ avoid := fun h ↦ hX (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hX_Hs : X ∉ Hs := fun h ↦ hX (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
    dsimp only [τ₁]
    rw [substArgList_not_mem τ hX_Hs, hτ_none X hX_av]
  · intro X hX Z hZ hZU
    rcases substArgList_fv_mem hlen_ts hZ with ⟨idx, hidx, rfl, hZ_ts⟩ | ⟨hX_not_Hs, hZ_τ⟩
    · obtain ⟨Y, hY_rhs, hZY⟩ := hts_fv_sub idx hidx hZ_ts
      have hY_av : Y ∈ avoid := hQfv_av (by
        simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, Finset.mem_union]
        exact Or.inl (Or.inr hY_rhs))
      exact hτ_ran Y hY_av Z hZY hZU
    · have hX_av : X ∈ avoid := by
        rcases Finset.mem_union.mp hX with h | hHs
        · rcases Finset.mem_union.mp h with h | hQ
          · exact h
          · exact hQfv_av hQ
        · exact False.elim (hX_not_Hs (List.mem_toFinset.mp hHs))
      exact hτ_ran X hX_av Z hZ_τ hZU
  · intro X Z hZ
    rcases substArgList_fv_mem hlen_ts hZ with ⟨idx, hidx, _, hZ_ts⟩ | ⟨_, hZ_τ⟩
    · obtain ⟨Y, _, hZY⟩ := hts_fv_sub idx hidx hZ_ts
      exact ⟨Y, hZY⟩
    · exact ⟨X, hZ_τ⟩
  · intro X hX
    exact substArgList_not_mem τ fun h ↦ hHs_fresh X h (Finset.mem_union_left _ hX)
  · intro X hX
    by_cases hXF : X = F₁
    · subst hXF
      have hsub_t₁ : ϑ.toSubst X = t₁.toTerm := by
        simp [PatternSubst.toSubst_apply, ϑ, singlePatternSubst_apply]
      have hnorm_L :
          etaLongBetaNorm (hasType_subst hτ₁ (hwt_ϑ.toSubst X)) =
            NormalTerm.lams τs (.neutral (a.liftInLams xs₁ τs)
              (args'.map (NormalTerm.abstractBVar 0 xs₁))) := by
        have h1 := etaLongBetaNorm_subst_congr hτ₁ (hwt_ϑ.toSubst X) (hF ▸ ht₁_wt.toTerm_hasType)
          (etaLongBetaNorm_congr_term hsub_t₁ _ _)
        exact h1.trans (etaLongBetaNorm_subst_ve1Term hF hlen_xs hxs hr ha hin hHs_len hHs_ty
          hτ₁ hlen_args' hargs'_wt hargs'_sub hτ₁_Hs ht₁_wt)
      change d ≤ normalTermSim TNorm.godel R_A
        (etaLongBetaNorm (hasType_subst hτ₁ (hwt_ϑ.toSubst X))) ntF
      rw [hnorm_L, hntF_eq, normalTermSim_lams]
      have hneut_wt : NormalTerm.WellTyped sig τs.reverse
          (.neutral (a.liftInLams xs₁ τs) (args'.map (NormalTerm.abstractBVar 0 xs₁)))
          (.base δ) := by
        refine NormalTerm.WellTyped.neutral
          (headAtom_liftInLams_hasType hlen_xs hxs ha hin)
          (by simp [hlen_args']) fun k hk ↦ ?_
        have hk' : k < σs.length := by simpa [hlen_args'] using hk
        simpa using NormalTerm.WellTyped.abstractBVar_nil hlen_xs hxs
          (hargs'_wt k hk') (hargs'_sub k hk')
      rw [← normalTermSim_instBVar_eq_of_nodup TNorm.godel hA hR hxs_nodup hlen_xs hneut_wt
          hbodyF_wt,
        instBVar_lifted_neutral hr hin hlen_xs hlen_args' hargs'_sub,
        (normalTermSim_proximity TNorm.godel hR).symm, ← hL_norm, ← hR_norm,
        ← hL_eq, ← hR_eq]
      exact hd_eq₁
    · have hX_Hs : X ∉ Hs := fun h ↦ hHs_fresh X h (Finset.mem_union_left _ hX)
      have hsub_id : ϑ.toSubst X = .fvar X := by
        simp [PatternSubst.toSubst_apply, ϑ, singlePatternSubst_apply, hXF]
      have hτ_eq : (ϑ.toSubst X).subst τ₁ = τ X := by
        dsimp only [τ₁]
        rw [hsub_id, Term.subst_fvar, substArgList_not_mem τ hX_Hs]
      have hsim_one :
          termSim TNorm.godel R_A (hasType_subst hτ₁ (hwt_ϑ.toSubst X)) (hτ X) = 1 :=
        termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel hR _ _
          (etaLongBetaNorm_congr_term hτ_eq _ _)
      rw [hsim_one]; exact le_top

end VarElimCompleteStep

end Papers.arxiv_2507_13208
