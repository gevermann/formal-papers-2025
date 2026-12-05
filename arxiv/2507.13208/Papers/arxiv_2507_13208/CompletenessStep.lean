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

public import Papers.arxiv_2507_13208.VarElimComplete

import Mathlib.Tactic

/-!
# Single-Step Completeness of `StepSU` and Idempotence Analysis of Lemma 2

This module formalizes progress (`not_canFail_of_sim_pos`, `exists_stepSU_running_of_sim_pos`),
unconditional single-step completeness of `StepSU` without any idempotence assumption on $\tau$
(`stepsu_complete_step`), the idempotence invariant `StepSUIdemInv`, and the exact repaired
version of **Lemma 2** (`stepsu_complete_idem`).
Compiling counterexamples/witnesses to the two literal defects in `TR-DK-Fuzzy-hopu.tex`
lines 611–750 (`lemma2_nonidem_counterexample`, `lemma2_dom_empty_prob_witness`) live in
`Lemma2Counterexamples.lean`.

## Main declarations

- `not_canFail_of_sim_pos`, `not_stepSU_fail_of_sim_pos`, `exists_stepSU_running_of_sim_pos`:
  solvable non-empty configurations cannot fail under `StepSU`.
- `stepsu_complete_step`: unconditional single-step completeness of `StepSU` under
  `StepSUConfigInv`.
- `StepSUIdemInv`, `stepSUIdemInv_init`, `stepSUIdemInv_step`: idempotence invariant on
  accumulated answer substitutions.
- `stepsu_complete_idem`: repaired literal **Lemma 2** with
  explicit idempotence of $\tau$, `StepSUIdemInv`, and domain `used₁ \ used`.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 3 (`\label{lem:completeness:stepsu}`, lines 610–750): `not_canFail_of_sim_pos`,
  `stepsu_complete_step`, `StepSUIdemInv`, `stepsu_complete_idem`.

## Formalization Notes

- Lemma 2 (`TR-DK-Fuzzy-hopu.tex`, lines 611–627, 651, 692, 705, 745): the proof assumes "without
  loss of generality that $\tau$ is idempotent" (refuted in `Lemma2Counterexamples.lean`),
  implicitly uses idempotence of $\sigma_0$ (`StepSUIdemInv`), and states
  $\mathrm{dom}(\varphi_1) = \mathrm{fv}(P_1) \setminus \mathrm{fv}(P_0)$,
  which fails when $P = \emptyset$ or a fresh variable does not occur in $P\vartheta$
  (witnessed in `Lemma2Counterexamples.lean`). See `Completeness.lean` (`hopsu_complete`) for the
  unconditional completeness proof of **Theorem 4** without idempotence of $\tau$.
-/

universe u v w

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

section CompletenessStepHelpers

variable {B : Type u} {F : Type v} {V : Type w}

private lemma etaLongBetaNorm_cast_ty_cs {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t : Term B F V} {τ₁ τ₂ : SimpleType B} (heq : τ₁ = τ₂)
    (ht₁ : HasType sig Γ t τ₁) (ht₂ : HasType sig Γ t τ₂) :
    etaLongBetaNorm ht₁ = etaLongBetaNorm ht₂ := by
  subst heq; exact etaLongBetaNorm_irrel ht₁ ht₂

private lemma etaLongBetaNorm_subst_cast_cs {sig : Signature B F V} {τ : Subst B F V}
    (hτ : IsWellTypedSubst sig τ) {Γ₁ Γ₂ : List (SimpleType B)}
    {t₁ t₂ : Term B F V} {τ₁ τ₂ : SimpleType B}
    (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂) (hσ : τ₁ = τ₂)
    (ht₁ : HasType sig Γ₁ t₁ τ₁) (ht₂ : HasType sig Γ₂ t₂ τ₂) :
    etaLongBetaNorm (hasType_subst hτ ht₁) = etaLongBetaNorm (hasType_subst hτ ht₂) := by
  subst hΓ; subst ht; subst hσ; exact etaLongBetaNorm_irrel _ _

private lemma toUnifEq_lhs_def_cs {sig : Signature B F V} (eq : PatternUnifEq sig) :
    eq.toUnifEq.lhs = eq.lhs.toTerm := rfl

private lemma toUnifEq_rhs_def_cs {sig : Signature B F V} (eq : PatternUnifEq sig) :
    eq.toUnifEq.rhs = eq.rhs.toTerm := rfl

private lemma toUnifProb_def_cs {sig : Signature B F V} (P : PatternUnifProb sig) :
    PatternUnifProb.toUnifProb P = P.map PatternUnifEq.toUnifEq := rfl

private lemma headAtom_toTerm_const_cs (c : F) :
    (HeadAtom.const (V := V) c).toTerm = Term.const (B := B) c := rfl

private lemma headAtom_toTerm_bvar_cs (i : ℕ) :
    (HeadAtom.bvar (F := F) (V := V) i).toTerm = Term.bvar (B := B) i := rfl

private lemma projFlexTerm_def_cs (F : Type v) (xs : List ℕ) (τs : List (SimpleType B))
    (H : V) (zs : List ℕ) :
    projFlexTerm F xs τs H zs = NipkowTerm.lams τs (.flex H (posInBoundVars xs zs)) := rfl

private lemma lhsVars_nil_cs [DecidableEq V] {sig : Signature B F V} :
    PatternUnifProb.lhsVars ([] : PatternUnifProb sig) = ∅ := rfl

private lemma rhsVars_nil_cs [DecidableEq V] {sig : Signature B F V} :
    PatternUnifProb.rhsVars ([] : PatternUnifProb sig) = ∅ := rfl

private lemma lhsVars_cons_cs [DecidableEq V] {sig : Signature B F V}
    (e : PatternUnifEq sig) (Q : PatternUnifProb sig) :
    PatternUnifProb.lhsVars (e :: Q) = e.lhs.toTerm.fv ∪ Q.lhsVars := rfl

private lemma rhsVars_cons_cs [DecidableEq V] {sig : Signature B F V}
    (e : PatternUnifEq sig) (Q : PatternUnifProb sig) :
    PatternUnifProb.rhsVars (e :: Q) = e.rhs.toTerm.fv ∪ Q.rhsVars := rfl

private lemma decSubEqs_def_cs {sig : Signature B F V} (ctx : List (SimpleType B))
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

private lemma decSubEqs_zipWith_eq' [DecidableEq B] (R_A : FuzzyRel (HeadAtom F V))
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
  rw [toUnifProb_def_cs, decSubEqs_def_cs]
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

private lemma rigid_termSim_dec' [DecidableEq B] (R_A : FuzzyRel (HeadAtom F V))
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
        (by rw [ht', NipkowTerm.toTerm_rigid, headAtom_toTerm_const_cs])
        (hasType_subst hτ hwt) (hasType_subst hτ (HasType.apps (hc ▸ HasType.const) hfa))
      exact ⟨args', hcongr.trans heq, hrel⟩
    | bvar i =>
      have hi : eq.ctx[i]? = some (mkArrow σs (.base δ)) := hh
      obtain ⟨args', heq, hrel⟩ := etaLongBetaNorm_subst_bvar_apps hτ hi hfa
      have hcongr := etaLongBetaNorm_congr_term
        (by rw [ht', NipkowTerm.toTerm_rigid, headAtom_toTerm_bvar_cs])
        (hasType_subst hτ hwt) (hasType_subst hτ (HasType.apps (HasType.bvar hi) hfa))
      exact ⟨args', hcongr.trans heq, hrel⟩
  have hlhs_wt' : HasType sig eq.ctx eq.lhs.toTerm (.base δ) := hty ▸ eq.toUnifEq.lhs_wt
  have hrhs_wt' : HasType sig eq.ctx eq.rhs.toTerm (.base δ) := hty ▸ eq.toUnifEq.rhs_wt
  obtain ⟨args₁, hL, hrel₁⟩ := get_norm_head hlhs hlhs_wt' hr₁ hh₁ hfa₁
  obtain ⟨args₂, hR, hrel₂⟩ := get_norm_head hrhs hrhs_wt' hr₂ hh₂ hfa₂
  have hlen₁ : args₁.length = σs.length := hrel₁.length_eq.symm.trans (by simp [hlen_t])
  have hlen₂ : args₂.length = σs.length := hrel₂.length_eq.symm.trans (by simp [hlen_s])
  have hL_eq : etaLongBetaNorm (hasType_subst hτ eq.toUnifEq.lhs_wt) = .neutral h₁ args₁ :=
    (etaLongBetaNorm_cast_ty_cs hty _ _).trans hL
  have hR_eq : etaLongBetaNorm (hasType_subst hτ eq.toUnifEq.rhs_wt) = .neutral h₂ args₂ :=
    (etaLongBetaNorm_cast_ty_cs hty _ _).trans hR
  change normalTermSim TNorm.godel R_A
    (etaLongBetaNorm (hasType_subst hτ eq.toUnifEq.lhs_wt))
    (etaLongBetaNorm (hasType_subst hτ eq.toUnifEq.rhs_wt)) = _
  rw [hL_eq, hR_eq, normalTermSim_neutral_neutral]
  simp only [hlen₁, hlen₂, ↓reduceIte]
  rw [decSubEqs_zipWith_eq' R_A eq.ctx ts ss σs hlen_t hlen_s hts_wt hss_wt hts_pat hss_pat
    hτ hrel₁ hrel₂]

private lemma mem_fv_of_mem_cs [DecidableEq V] {sig : Signature B F V} :
    ∀ {P : PatternUnifProb sig} {e : PatternUnifEq sig},
      e ∈ P → e.fv ⊆ PatternUnifProb.fv P
  | [], _, he => by cases he
  | _ :: _, e, he => by
    rw [PatternUnifProb.fv_cons]
    rcases List.mem_cons.mp he with rfl | he
    · exact Finset.subset_union_left
    · exact (mem_fv_of_mem_cs he).trans Finset.subset_union_right

private lemma subst_comp_assoc_eta {sig : Signature B F V}
    {σ₁ σ₂ : Subst B F V} (hσ₁ : IsWellTypedSubst sig σ₁) (hσ₂ : IsWellTypedSubst sig σ₂)
    {X : V} :
    etaLongBetaNorm (hasType_subst hσ₂ (hσ₁ X)) =
      etaLongBetaNorm ((hσ₁.comp hσ₂) X) :=
  etaLongBetaNorm_irrel _ _

end CompletenessStepHelpers

/-! ### Progress: Solvable Configurations Cannot Fail -/

section Progress

variable {B : Type u} {F : Type v} {V : Type w}

private lemma rigid_head_sim_of_eq [DecidableEq B] {sig : Signature B F V}
    {R_A : FuzzyRel (HeadAtom F V)} (hA : IsAlphabetFuzzyRel sig R_A)
    {eq : PatternUnifEq sig} {h₁ h₂ : HeadAtom F V}
    {ts ss : List (NipkowTerm B F V)} {δ : B}
    (hr₁ : IsRigid h₁) (hr₂ : IsRigid h₂)
    (hlhs : eq.lhs = .rigid h₁ ts) (hrhs : eq.rhs = .rigid h₂ ss) (hty : eq.ty = .base δ)
    {d : unitInterval} (hd_pos : 0 < d) {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    (hd_eq : d ≤ termSim TNorm.godel R_A (hasType_subst hτ eq.toUnifEq.lhs_wt)
      (hasType_subst hτ eq.toUnifEq.rhs_wt)) :
    ∃ σs : List (SimpleType B),
      ts.length = σs.length ∧ ss.length = σs.length ∧
      h₁.hasType sig eq.ctx (mkArrow σs (.base δ)) ∧
      h₂.hasType sig eq.ctx (mkArrow σs (.base δ)) ∧
      d ≤ R_A h₁ h₂ := by
  have hwt_l : NipkowTerm.WellTyped sig eq.ctx (.rigid h₁ ts) (.base δ) :=
    hty ▸ hlhs ▸ eq.lhs_wt
  have hwt_r : NipkowTerm.WellTyped sig eq.ctx (.rigid h₂ ss) (.base δ) :=
    hty ▸ hrhs ▸ eq.rhs_wt
  obtain ⟨σs₁, hh₁, hlen₁, hts⟩ : ∃ σs₁, h₁.hasType sig eq.ctx (mkArrow σs₁ (.base δ)) ∧
      ts.length = σs₁.length ∧
      ∃ hlen : ts.length = σs₁.length,
        ∀ (k : ℕ) (hk : k < ts.length), ts[k].WellTyped sig eq.ctx (σs₁[k]'(hlen ▸ hk)) := by
    cases hwt_l with | rigid _ hh hlen hargs => exact ⟨_, hh, hlen, hlen, hargs⟩
  obtain ⟨σs₂, hh₂, hlen₂, hss⟩ : ∃ σs₂, h₂.hasType sig eq.ctx (mkArrow σs₂ (.base δ)) ∧
      ss.length = σs₂.length ∧
      ∃ hlen : ss.length = σs₂.length,
        ∀ (k : ℕ) (hk : k < ss.length), ss[k].WellTyped sig eq.ctx (σs₂[k]'(hlen ▸ hk)) := by
    cases hwt_r with | rigid _ hh hlen hargs => exact ⟨_, hh, hlen, hlen, hargs⟩
  have hfa₁ : List.Forall₂ (HasType sig eq.ctx) (ts.map NipkowTerm.toTerm) σs₁ := by
    rw [List.forall₂_iff_get]; refine ⟨by simp [hlen₁], fun k hk _ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact (hts.2 k (by simpa using hk)).toTerm_hasType
  have hfa₂ : List.Forall₂ (HasType sig eq.ctx) (ss.map NipkowTerm.toTerm) σs₂ := by
    rw [List.forall₂_iff_get]; refine ⟨by simp [hlen₂], fun k hk _ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact (hss.2 k (by simpa using hk)).toTerm_hasType
  have norm_head : ∀ {h : HeadAtom F V} {us : List (NipkowTerm B F V)}
      {t' : NipkowTerm B F V} {σs : List (SimpleType B)} (ht' : t' = .rigid h us)
      (hwt : HasType sig eq.ctx t'.toTerm (.base δ)) (hr : IsRigid h)
      (hh : h.hasType sig eq.ctx (mkArrow σs (.base δ)))
      (hfa : List.Forall₂ (HasType sig eq.ctx) (us.map NipkowTerm.toTerm) σs),
      ∃ args', etaLongBetaNorm (hasType_subst hτ hwt) = .neutral h args' := by
    intro h us t' σs ht' hwt hr hh hfa
    cases h with
    | fvar _ => exact False.elim hr
    | const c =>
      have hc : sig.constType c = mkArrow σs (.base δ) := hh
      obtain ⟨args', heq, _⟩ := etaLongBetaNorm_subst_const_apps hτ hc hfa
      have hc2 := etaLongBetaNorm_congr_term
        (by rw [ht', NipkowTerm.toTerm_rigid, headAtom_toTerm_const_cs])
        (hasType_subst hτ hwt) (hasType_subst hτ (HasType.apps (hc ▸ HasType.const) hfa))
      exact ⟨args', hc2.trans heq⟩
    | bvar i =>
      have hi : eq.ctx[i]? = some (mkArrow σs (.base δ)) := hh
      obtain ⟨args', heq, _⟩ := etaLongBetaNorm_subst_bvar_apps hτ hi hfa
      have hc2 := etaLongBetaNorm_congr_term
        (by rw [ht', NipkowTerm.toTerm_rigid, headAtom_toTerm_bvar_cs])
        (hasType_subst hτ hwt) (hasType_subst hτ (HasType.apps (HasType.bvar hi) hfa))
      exact ⟨args', hc2.trans heq⟩
  obtain ⟨args₁, hL⟩ := norm_head hlhs (hty ▸ eq.toUnifEq.lhs_wt) hr₁ hh₁ hfa₁
  obtain ⟨args₂, hR⟩ := norm_head hrhs (hty ▸ eq.toUnifEq.rhs_wt) hr₂ hh₂ hfa₂
  have hL' : etaLongBetaNorm (hasType_subst hτ eq.toUnifEq.lhs_wt) = .neutral h₁ args₁ :=
    (etaLongBetaNorm_cast_ty_cs hty _ _).trans hL
  have hR' : etaLongBetaNorm (hasType_subst hτ eq.toUnifEq.rhs_wt) = .neutral h₂ args₂ :=
    (etaLongBetaNorm_cast_ty_cs hty _ _).trans hR
  have hd_norm :
      d ≤ normalTermSim TNorm.godel R_A (.neutral h₁ args₁) (.neutral h₂ args₂) := by
    change d ≤ normalTermSim TNorm.godel R_A _ _ at hd_eq
    rwa [hL', hR'] at hd_eq
  have hpos : 0 < normalTermSim TNorm.godel R_A (.neutral h₁ args₁) (.neutral h₂ args₂) :=
    lt_of_lt_of_le hd_pos hd_norm
  obtain ⟨hlen_a, hh_pos, _⟩ := neutral_sim_pos_parts hpos
  have hd_head : d ≤ R_A h₁ h₂ := by
    rw [normalTermSim_neutral_neutral, ite_eq_left hlen_a] at hd_norm
    exact hd_norm.trans (TNorm.godel.le_left _ _)
  have hty_eq : mkArrow σs₁ (.base δ) = mkArrow σs₂ (.base δ) := by
    rcases headAtom_eq_of_sim_pos hA hh_pos with
      ⟨i, rfl, rfl⟩ | ⟨X, rfl, rfl⟩ | ⟨f, g, rfl, rfl, hfg⟩
    · rw [HeadAtom.hasType_bvar] at hh₁ hh₂
      rw [hh₁] at hh₂
      exact Option.some.inj hh₂
    · exact False.elim hr₁
    · rw [HeadAtom.hasType_const] at hh₁ hh₂
      exact hh₁.symm.trans (hfg.trans hh₂)
  have hσs_eq : σs₁ = σs₂ := (mkArrow_base_inj hty_eq).1
  subst hσs_eq
  exact ⟨σs₁, hlen₁, hlen₂, hh₁, hh₂, hd_head⟩

private lemma canLF_of_sim_pos [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    (hfresh : HasFreshVars sig)
    {eq₁ : PatternUnifEq sig} {avoid : Finset V} {F₀ : V} {xs : List ℕ}
    (hlhs : eq₁.lhs = .flex F₀ xs) (hnotmem : F₀ ∉ eq₁.rhs.toTerm.fv)
    (heq_sub : eq₁.fv ⊆ avoid)
    {d : unitInterval} (hd_pos : 0 < d) {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    (hd_eq : d ≤ termSim TNorm.godel R_A (hasType_subst hτ eq₁.toUnifEq.lhs_wt)
      (hasType_subst hτ eq₁.toUnifEq.rhs_wt)) :
    CanLF sig avoid eq₁ := by
  let τ' : Subst B F V := restrictSubst eq₁.fv τ
  have hτ' : IsWellTypedSubst sig τ' := hτ.restrict
  have heqL : eq₁.lhs.toTerm.subst τ' = eq₁.lhs.toTerm.subst τ :=
    subst_eq_of_eqOn_fv fun X hX ↦ by
      simp [τ', restrictSubst_apply, PatternUnifEq.fv_apply, hX]
  have heqR : eq₁.rhs.toTerm.subst τ' = eq₁.rhs.toTerm.subst τ :=
    subst_eq_of_eqOn_fv fun X hX ↦ by
      simp [τ', restrictSubst_apply, PatternUnifEq.fv_apply, hX]
  have hdeg' : d ≤ termSim TNorm.godel R_A
      (hasType_subst hτ' eq₁.lhs_wt.toTerm_hasType)
      (hasType_subst hτ' eq₁.rhs_wt.toTerm_hasType) := by
    have hcongr := termSim_congr_eta TNorm.godel R_A
      (hasType_subst hτ' eq₁.lhs_wt.toTerm_hasType)
      (hasType_subst hτ' eq₁.rhs_wt.toTerm_hasType)
      (hasType_subst hτ eq₁.lhs_wt.toTerm_hasType)
      (hasType_subst hτ eq₁.rhs_wt.toTerm_hasType)
      (etaLongBetaNorm_congr_term heqL _ _) (etaLongBetaNorm_congr_term heqR _ _)
    exact hd_eq.trans_eq hcongr.symm
  have hsub : insert F₀ eq₁.rhs.toTerm.fv ⊆ avoid := by
    intro Z hZ
    apply heq_sub
    rw [PatternUnifEq.fv_apply, hlhs, nipkowTerm_toTerm_fv_flex, Finset.singleton_union]
    exact hZ
  have hτ'_none : ∀ X ∉ avoid, τ' X = .fvar X := fun X hX ↦ by
    have hX_eq : X ∉ eq₁.fv := fun h ↦ hX (heq_sub h)
    simp [τ', restrictSubst_apply, hX_eq]
  have hve := (varelimsu_complete hA hR hfresh eq₁ F₀ xs avoid ∅ hlhs hnotmem hsub hd_pos hτ'
    hdeg' hτ'_none (fun _ _ _ _ hmem ↦ by simp at hmem)).1
  exact ⟨F₀, xs, hlhs, hnotmem, hve⟩

/-- If the head equation of a unification configuration has positive similarity under some
well-typed substitution `τ` with `μ ≤ d ≤ termSim` and `μ ≤ deg₀`, then `CanFail` cannot hold. -/
theorem not_canFail_of_sim_pos [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    (hfresh : HasFreshVars sig)
    {μ deg₀ d : unitInterval} (hd_pos : 0 < d) (hμd : μ ≤ d) (hμdeg : μ ≤ deg₀)
    {eq₁ : PatternUnifEq sig} {P₀ : PatternUnifProb sig} {used : Finset V}
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    (hd_eq : d ≤ termSim TNorm.godel R_A (hasType_subst hτ eq₁.toUnifEq.lhs_wt)
      (hasType_subst hτ eq₁.toUnifEq.rhs_wt)) :
    ¬ CanFail sig TNorm.godel R_A μ deg₀ (used ∪ PatternUnifProb.fv (eq₁ :: P₀)) eq₁ := by
  intro hfail
  have heq_sub : eq₁.fv ⊆ used ∪ PatternUnifProb.fv (eq₁ :: P₀) := by
    intro Z hZ
    exact Finset.mem_union_right _
      (by rw [PatternUnifProb.fv_cons]; exact Finset.mem_union_left _ hZ)
  generalize hty : eq₁.ty = ty₀
  generalize hlhs : eq₁.lhs = lhs
  generalize hrhs : eq₁.rhs = rhs
  have hwt_l : NipkowTerm.WellTyped sig eq₁.ctx lhs ty₀ := hty ▸ hlhs ▸ eq₁.lhs_wt
  have hwt_r : NipkowTerm.WellTyped sig eq₁.ctx rhs ty₀ := hty ▸ hrhs ▸ eq₁.rhs_wt
  cases ty₀ with
  | arrow τ₁ τ₂ =>
    cases hwt_l with
    | lam _ =>
      cases hwt_r with
      | lam _ => exact hfail.1 ⟨τ₁, _, _, hlhs, hrhs⟩
  | base δ =>
    cases hwt_l with
    | @rigid _ h₁ _ _ ts hr₁ _ _ _ =>
      cases hwt_r with
      | @rigid _ h₂ _ _ ss hr₂ _ _ _ =>
        obtain ⟨σs, hlen_t, hlen_s, hh₁, hh₂, hd_head⟩ :=
          rigid_head_sim_of_eq hA hr₁ hr₂ hlhs hrhs hty hd_pos hτ hd_eq
        have hcut : μ ≤ TNorm.godel deg₀ (R_A h₁ h₂) := by
          rw [TNorm.godel_apply]
          exact le_min hμdeg (hμd.trans hd_head)
        exact hfail.2.1 ⟨h₁, h₂, ts, ss, σs, δ, hr₁, hr₂, hlhs, hrhs, hty, hlen_t, hlen_s,
          hh₁, hh₂, hcut⟩
      | @flex _ F₀ _ _ xs _ _ _ =>
        exact hfail.2.2.2.1 ⟨h₁, ts, F₀, xs, hr₁, hlhs, hrhs⟩
    | @flex _ F₀ _ _ xs _ _ _ =>
      cases hwt_r with
      | @rigid _ a _ _ ss hr _ _ _ =>
        have hnotmem : F₀ ∉ eq₁.rhs.toTerm.fv := fun hmem ↦
          not_termSim_pos_of_flex_mem_rigid_fv TNorm.godel R_A eq₁ hlhs hrhs hmem hτ
            (lt_of_lt_of_le hd_pos hd_eq)
        exact hfail.2.2.2.2 (canLF_of_sim_pos hA hR hfresh hlhs hnotmem heq_sub hd_pos hτ hd_eq)
      | @flex _ G₀ _ _ ys _ _ _ =>
        by_cases hFG : F₀ = G₀
        · subst hFG
          exact hfail.2.2.1 ⟨F₀, xs, ys, hlhs, hrhs⟩
        · have hnotmem : F₀ ∉ eq₁.rhs.toTerm.fv := by
            rw [hrhs, nipkowTerm_toTerm_fv_flex, Finset.mem_singleton]
            exact hFG
          exact hfail.2.2.2.2 (canLF_of_sim_pos hA hR hfresh hlhs hnotmem heq_sub hd_pos hτ hd_eq)

/-- Under positive similarity of `eq₁ :: P₀` and `μ ≤ d`, `μ ≤ deg₀`, `StepSU` cannot step to
`.fail`. -/
theorem not_stepSU_fail_of_sim_pos [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    {μ deg₀ d : unitInterval} {hfresh : HasFreshVars sig}
    (hd_pos : 0 < d) (hμd : μ ≤ d) (hμdeg : μ ≤ deg₀)
    {eq₁ : PatternUnifEq sig} {P₀ : PatternUnifProb sig}
    {σ₀ : Subst B F V} {used : Finset V}
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    (hdeg : d ≤ unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb (eq₁ :: P₀)) hτ)
    (hstep : StepSU sig TNorm.godel R_A μ hfresh (.running (eq₁ :: P₀) σ₀ deg₀ used) .fail) :
    False := by
  have hd_eq₁ : d ≤ termSim TNorm.godel R_A
      (hasType_subst hτ eq₁.toUnifEq.lhs_wt) (hasType_subst hτ eq₁.toUnifEq.rhs_wt) := by
    rw [PatternUnifProb.toUnifProb_cons, unifDegree_cons, TNorm.godel_apply] at hdeg
    exact hdeg.trans (min_le_left _ _)
  cases hstep with
  | fail hfail =>
    exact not_canFail_of_sim_pos hA hR hfresh hd_pos hμd hμdeg hτ hd_eq₁ hfail

/-- Under positive similarity of `eq₁ :: P₀` and `μ ≤ d`, `μ ≤ deg₀`, `StepSU` takes a step to
another `.running` configuration. -/
theorem exists_stepSU_running_of_sim_pos [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    {μ deg₀ d : unitInterval} {hfresh : HasFreshVars sig}
    (hd_pos : 0 < d) (hμd : μ ≤ d) (hμdeg : μ ≤ deg₀)
    {eq₁ : PatternUnifEq sig} {P₀ : PatternUnifProb sig}
    {σ₀ : Subst B F V} {used : Finset V}
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    (hdeg : d ≤ unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb (eq₁ :: P₀)) hτ) :
    ∃ P₁ σ₁ deg₁ used₁,
      StepSU sig TNorm.godel R_A μ hfresh
        (.running (eq₁ :: P₀) σ₀ deg₀ used) (.running P₁ σ₁ deg₁ used₁) := by
  have hnot_nf : ¬ Relation.IsNormalForm (StepSU sig TNorm.godel R_A μ hfresh)
      (.running (eq₁ :: P₀) σ₀ deg₀ used) := by
    intro hnf
    rcases (isNormalForm_stepSU_iff sig TNorm.godel R_A μ hfresh _).mp hnf with
      h | ⟨_, _, _, h⟩ <;> cases h
  have hstep_ex : ∃ C',
      StepSU sig TNorm.godel R_A μ hfresh (.running (eq₁ :: P₀) σ₀ deg₀ used) C' := by
    by_contra hno
    exact hnot_nf fun C' hstep ↦ hno ⟨C', hstep⟩
  obtain ⟨C', hstep⟩ := hstep_ex
  cases C' with
  | fail =>
    exact False.elim (not_stepSU_fail_of_sim_pos hA hR hd_pos hμd hμdeg hτ hdeg hstep)
  | running P₁ σ₁ deg₁ used₁ =>
    exact ⟨P₁, σ₁, deg₁, used₁, hstep⟩

end Progress

/-! ### Unconditional Single-Step Completeness of `StepSU` -/

section UnconditionalStep

variable {B : Type u} {F : Type v} {V : Type w}

/-- Unconditional single-step completeness of `StepSU` under `StepSUConfigInv`, without assuming
idempotence of `τ`. -/
theorem stepsu_complete_step [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    {μ : unitInterval} {hfresh : HasFreshVars sig} {V_init : Finset V}
    {eq₁ : PatternUnifEq sig} {P₀ P₁ : PatternUnifProb sig}
    {σ₀ σ₁ : Subst B F V} {deg₀ deg₁ : unitInterval} {used used₁ : Finset V}
    (hinv : StepSUConfigInv sig V_init (.running (eq₁ :: P₀) σ₀ deg₀ used))
    (hstep : StepSU sig TNorm.godel R_A μ hfresh
      (.running (eq₁ :: P₀) σ₀ deg₀ used) (.running P₁ σ₁ deg₁ used₁))
    {d : unitInterval} (hd_pos : 0 < d)
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    (hdeg : d ≤ unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb (eq₁ :: P₀)) hτ)
    (hτ_none : ∀ X ∉ used, τ X = .fvar X) :
    ∃ (ϑ : Subst B F V) (deg_step : unitInterval) (τ₁ : Subst B F V)
      (hϑ : IsWellTypedSubst sig ϑ) (hτ₁ : IsWellTypedSubst sig τ₁),
      σ₁ = compSubst σ₀ ϑ ∧
      deg₁ = TNorm.godel deg₀ deg_step ∧
      d ≤ deg_step ∧
      (∀ X ∈ used, (ϑ X).fv ⊆ used₁) ∧
      (∀ X ∉ used, ϑ X = .fvar X) ∧
      (∀ X ∈ used, ϑ X = .fvar X ∨ (ϑ X).fv ⊆ used₁ \ used) ∧
      d ≤ unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb P₁) hτ₁ ∧
      (∀ X ∉ used₁, τ₁ X = .fvar X) ∧
      (∀ X ∈ used, τ₁ X = τ X) ∧
      (∀ X Z, Z ∈ (τ₁ X).fv → ∃ Y, Z ∈ (τ Y).fv) ∧
      (∀ X ∈ used, d ≤ termSim TNorm.godel R_A (hasType_subst hτ₁ (hϑ X)) (hτ X)) := by
  have hQ_fv_used : PatternUnifProb.fv (eq₁ :: P₀) ⊆ used := hinv.2.2.1
  have hdeg' := hdeg
  rw [PatternUnifProb.toUnifProb_cons, unifDegree_cons, TNorm.godel_apply] at hdeg'
  have hd_eq₁ : d ≤ termSim TNorm.godel R_A
      (hasType_subst hτ eq₁.toUnifEq.lhs_wt) (hasType_subst hτ eq₁.toUnifEq.rhs_wt) :=
    hdeg'.trans (min_le_left _ _)
  have hd_P₀ : d ≤ unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb P₀) hτ :=
    hdeg'.trans (min_le_right _ _)
  cases hstep with
  | @abs _ _ _ _ _ τ₁' τ₂' lhs' rhs' hlhs₁ hrhs₁ hty₁ hlhs_wt hrhs_wt hlhs_pat hrhs_pat =>
    refine ⟨idSubst, 1, τ, isWellTypedSubst_id sig, hτ, (comp_idSubst σ₀).symm,
      (TNorm.godel.one_right deg₀).symm, le_top,
      fun X hX ↦ by simp [hX], fun _ _ ↦ rfl, fun _ _ ↦ Or.inl rfl,
      ?_, hτ_none, fun _ _ ↦ rfl, fun X Z hZ ↦ ⟨X, hZ⟩, fun X _ ↦ ?_⟩
    · let eq₁' : PatternUnifEq sig :=
        ⟨τ₁' :: eq₁.ctx, lhs', rhs', τ₂', hlhs_wt, hrhs_wt, hlhs_pat, hrhs_pat⟩
      have hL : etaLongBetaNorm (hasType_subst hτ eq₁.toUnifEq.lhs_wt) =
          .lam τ₁' (etaLongBetaNorm (hasType_subst hτ eq₁'.toUnifEq.lhs_wt)) :=
        (etaLongBetaNorm_subst_cast_cs hτ rfl
          (by rw [toUnifEq_lhs_def_cs, toUnifEq_lhs_def_cs, hlhs₁, NipkowTerm.toTerm_lam])
          hty₁ eq₁.toUnifEq.lhs_wt (HasType.lam eq₁'.toUnifEq.lhs_wt)).trans
          (etaLongBetaNorm_subst_lam hτ eq₁'.toUnifEq.lhs_wt)
      have hR' : etaLongBetaNorm (hasType_subst hτ eq₁.toUnifEq.rhs_wt) =
          .lam τ₁' (etaLongBetaNorm (hasType_subst hτ eq₁'.toUnifEq.rhs_wt)) :=
        (etaLongBetaNorm_subst_cast_cs hτ rfl
          (by rw [toUnifEq_rhs_def_cs, toUnifEq_rhs_def_cs, hrhs₁, NipkowTerm.toTerm_lam])
          hty₁ eq₁.toUnifEq.rhs_wt (HasType.lam eq₁'.toUnifEq.rhs_wt)).trans
          (etaLongBetaNorm_subst_lam hτ eq₁'.toUnifEq.rhs_wt)
      have hsim : termSim TNorm.godel R_A
          (hasType_subst hτ eq₁'.toUnifEq.lhs_wt)
          (hasType_subst hτ eq₁'.toUnifEq.rhs_wt) =
          termSim TNorm.godel R_A
          (hasType_subst hτ eq₁.toUnifEq.lhs_wt)
          (hasType_subst hτ eq₁.toUnifEq.rhs_wt) := by
        change normalTermSim TNorm.godel R_A _ _ = normalTermSim TNorm.godel R_A _ _
        rw [hL, hR', normalTermSim_lam_lam, ite_eq_left rfl]
      rw [PatternUnifProb.toUnifProb_cons, unifDegree_cons, hsim]
      exact hdeg'
    · rw [termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel hR.isProximityRel _ _
        (etaLongBetaNorm_congr_term (by simp) _ _)]
      exact le_top
  | @dec _ _ _ _ _ h₁ h₂ ts ss σs δ hr₁ hr₂ hlhs₁ hrhs₁ hty₁ hlen_t hlen_s hh₁ hh₂ hcut
      hts_wt hss_wt hts_pat hss_pat =>
    have hdec := rigid_termSim_dec' R_A hr₁ hr₂ hlhs₁ hrhs₁ hty₁ hlen_t hlen_s hh₁ hh₂
      hts_wt hss_wt hts_pat hss_pat hτ
    rw [hdec, TNorm.godel_apply] at hd_eq₁
    refine ⟨idSubst, R_A h₁ h₂, τ, isWellTypedSubst_id sig, hτ, (comp_idSubst σ₀).symm, rfl,
      hd_eq₁.trans (min_le_left _ _), fun X hX ↦ by simp [hX], fun _ _ ↦ rfl,
      fun _ _ ↦ Or.inl rfl, ?_, hτ_none, fun _ _ ↦ rfl, fun X Z hZ ↦ ⟨X, hZ⟩, fun X _ ↦ ?_⟩
    · rw [PatternUnifProb.toUnifProb_append, unifDegree_append, TNorm.godel_apply]
      exact le_min (hd_eq₁.trans (min_le_right _ _)) hd_P₀
    · rw [termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel hR.isProximityRel _ _
        (etaLongBetaNorm_congr_term (by simp) _ _)]
      exact le_top
  | @sv _ _ _ _ _ F₀ xs ys τs δ hlhs₁ hrhs₁ hty₁ hF hlen_xs hlen_ys hxs ϑ_pat hwt hpat hϑ =>
    let zs := commonPosVars xs ys
    let avoid₀ := used ∪ PatternUnifProb.fv (eq₁ :: P₀)
    let H_sub := hfresh.freshVar
      (mkArrow (svTargetTypes δ xs τs hlen_xs zs) (.base δ)) avoid₀
    let H := H_sub.1
    let used₁' := insert H avoid₀
    have hH_fresh : H ∉ avoid₀ := H_sub.2.1
    have hH_ty : sig.varType H = mkArrow (svTargetTypes δ xs τs hlen_xs zs) (.base δ) :=
      H_sub.2.2
    have havoid_sub : used ⊆ used₁' := Finset.subset_union_left.trans (Finset.subset_insert _ _)
    have hF₀_used : F₀ ∈ used := hQ_fv_used (by
      rw [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs₁, nipkowTerm_toTerm_fv_flex]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
    have hH_not_used : H ∉ used := fun h ↦ hH_fresh (Finset.mem_union_left _ h)
    have hH_new : H ∈ used₁' \ used :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, hH_not_used⟩
    have hwt_l : NipkowTerm.WellTyped sig eq₁.ctx (.flex F₀ xs) (.base δ) :=
      hty₁ ▸ hlhs₁ ▸ eq₁.lhs_wt
    have hwt_r : NipkowTerm.WellTyped sig eq₁.ctx (.flex F₀ ys) (.base δ) :=
      hty₁ ▸ hrhs₁ ▸ eq₁.rhs_wt
    have hys : ∀ (k : ℕ) (hk : k < ys.length), eq₁.ctx[ys[k]]? = some (τs[k]'(hlen_ys ▸ hk)) := by
      cases hwt_r with
      | @flex _ _ τs' _ _ hF' hlen' hys' =>
        have hτs : τs' = τs := (mkArrow_base_inj (hF'.symm.trans hF)).1
        subst hτs; exact hys'
    have hxs_nodup : xs.Nodup := by
      have hp := eq₁.lhs_pat; rw [hlhs₁, isNipkowPattern_flex] at hp; exact hp
    let ntF := etaLongBetaNorm (hτ F₀)
    let bodyF := NormalTerm.stripLams τs.length ntF
    have hntF_wt : NormalTerm.WellTyped sig [] ntF (mkArrow τs (.base δ)) :=
      hF ▸ etaLongBetaNorm_wellTyped (hτ F₀)
    have hbodyF_wt : NormalTerm.WellTyped sig τs.reverse bodyF (.base δ) := by
      simpa [bodyF] using hntF_wt.stripLams
    have hntF_eq : ntF = NormalTerm.lams τs bodyF :=
      NormalTerm.WellTyped.eq_lams_stripLams hntF_wt
    have hL_norm : etaLongBetaNorm (hasType_subst hτ hwt_l.toTerm_hasType) =
        bodyF.instBVar xs :=
      etaLongBetaNorm_subst_flex hτ hF hlen_xs hxs hwt_l
    have hR_norm : etaLongBetaNorm (hasType_subst hτ hwt_r.toTerm_hasType) =
        bodyF.instBVar ys :=
      etaLongBetaNorm_subst_flex hτ hF hlen_ys hys hwt_r
    have hL_eq : etaLongBetaNorm (hasType_subst hτ eq₁.toUnifEq.lhs_wt) =
        etaLongBetaNorm (hasType_subst hτ hwt_l.toTerm_hasType) :=
      etaLongBetaNorm_subst_cast_cs hτ rfl (by rw [← hlhs₁]; rfl) hty₁
        eq₁.toUnifEq.lhs_wt hwt_l.toTerm_hasType
    have hR_eq : etaLongBetaNorm (hasType_subst hτ eq₁.toUnifEq.rhs_wt) =
        etaLongBetaNorm (hasType_subst hτ hwt_r.toTerm_hasType) :=
      etaLongBetaNorm_subst_cast_cs hτ rfl (by rw [← hrhs₁]; rfl) hty₁
        eq₁.toUnifEq.rhs_wt hwt_r.toTerm_hasType
    have hpos_bodies :
        0 < normalTermSim TNorm.godel R_A (bodyF.instBVar xs) (bodyF.instBVar ys) := by
      have h0 : 0 < termSim TNorm.godel R_A
          (hasType_subst hτ eq₁.toUnifEq.lhs_wt) (hasType_subst hτ eq₁.toUnifEq.rhs_wt) :=
        lt_of_lt_of_le hd_pos hd_eq₁
      change 0 < normalTermSim TNorm.godel R_A _ _ at h0
      rwa [hL_eq, hL_norm, hR_eq, hR_norm] at h0
    have hsub_zs : NormalTerm.BVarInSubset zs 0 (bodyF.instBVar xs) :=
      normalTerm_bVarInSubset_commonPosVars_of_sim_pos hA hlen_xs hlen_ys hbodyF_wt hpos_bodies
    let ζs := svTargetTypes δ xs τs hlen_xs zs
    have hzs_len : zs.length = ζs.length := (svTargetTypes_length δ xs τs hlen_xs zs).symm
    have hzs_sub_xs : ∀ z ∈ zs, z ∈ xs := fun z hz ↦ commonPosVars_mem_left hz
    have hzs : ∀ (k : ℕ) (hk : k < zs.length),
        eq₁.ctx[zs[k]]? = some (ζs[k]'(hzs_len ▸ hk)) :=
      svTargetTypes_lookup hlen_xs hxs zs hzs_sub_xs
    have hinstF_wt : NormalTerm.WellTyped sig eq₁.ctx (bodyF.instBVar xs) (.base δ) :=
      NormalTerm.WellTyped.instBVar hlen_xs hxs hbodyF_wt
    let u_H := (bodyF.instBVar xs).abstractBVar 0 zs
    have hu_H_wt : NormalTerm.WellTyped sig ζs.reverse u_H (.base δ) :=
      NormalTerm.WellTyped.abstractBVar_nil hzs_len hzs hinstF_wt hsub_zs
    have hlams_H_wt : NormalTerm.WellTyped sig [] (NormalTerm.lams ζs u_H) (mkArrow ζs (.base δ)) :=
      NormalTerm.WellTyped.lams (by simpa using hu_H_wt)
    let τ₁ : Subst B F V := fun X ↦ if X = H then (NormalTerm.lams ζs u_H).toTerm else τ X
    have hτ₁ : IsWellTypedSubst sig τ₁ := fun X ↦ by
      dsimp only [τ₁]
      split_ifs with hX
      · subst hX; exact hH_ty.symm ▸ hlams_H_wt.toTerm_hasType
      · exact hτ X
    have hH_fv_sub : (NormalTerm.lams ζs u_H).toTerm.fv ⊆ (τ F₀).fv := by
      intro Z hZ
      simp only [u_H, NormalTerm.fv_toTerm, NormalTerm.fv_lams, NormalTerm.fv_abstractBVar,
        NormalTerm.fv_instBVar] at hZ
      exact etaLongBetaNorm_fv_subset (hτ F₀) (NormalTerm.fv_stripLams_subset τs.length ntF hZ)
    have hwt_proj :
        NipkowTerm.WellTyped sig [] (projFlexTerm F xs τs H zs) (mkArrow τs (.base δ)) :=
      projFlexTerm_wellTyped hH_ty hlen_xs hxs hzs_len hzs_sub_xs hzs
    have hsim_used : ∀ X ∈ used,
        d ≤ termSim TNorm.godel R_A (hasType_subst hτ₁ (hwt.toSubst X)) (hτ X) := by
      intro X hX
      have hτ₁H : τ₁ H = (NormalTerm.lams ζs u_H).toTerm := ite_eq_left rfl
      by_cases hXF : X = F₀
      · subst hXF
        have hsub_F : ϑ_pat.toSubst X = (projFlexTerm F xs τs H zs).toTerm := by
          rw [PatternSubst.toSubst_apply, hϑ, singlePatternSubst_apply, ite_eq_left rfl]
        have hL1 := etaLongBetaNorm_subst_congr hτ₁ (hwt.toSubst X)
          (hF ▸ hwt_proj.toTerm_hasType) (etaLongBetaNorm_congr_term hsub_F _ _)
        have hL15 := etaLongBetaNorm_subst_cast_cs hτ₁ rfl rfl hF
          (hF ▸ hwt_proj.toTerm_hasType) hwt_proj.toTerm_hasType
        have hL2 := etaLongBetaNorm_subst_projFlexTerm hτ₁ hH_ty hzs_len hu_H_wt hτ₁H hwt_proj
        change d ≤ normalTermSim TNorm.godel R_A
          (etaLongBetaNorm (hasType_subst hτ₁ (hwt.toSubst X))) ntF
        rw [hL1, hL15, hL2, hntF_eq, normalTermSim_lams]
        have hinst_wt : NormalTerm.WellTyped sig τs.reverse
            (u_H.instBVar (posInBoundVars xs zs)) (.base δ) := by
          have hs := (etaLongBetaNorm_wellTyped
            (hasType_subst hτ₁ hwt_proj.toTerm_hasType)).stripLams
          rw [hL2, NormalTerm.stripLams_lams, List.append_nil] at hs
          exact hs
        rw [← normalTermSim_instBVar_eq_of_nodup TNorm.godel hA hR.isProximityRel
            hxs_nodup hlen_xs hinst_wt hbodyF_wt,
          show u_H = (bodyF.instBVar xs).abstractBVar 0 zs from rfl,
          NormalTerm.instBVar_posInBoundVars_abstractBVar xs zs hzs_sub_xs hsub_zs,
          (normalTermSim_proximity TNorm.godel hR.isProximityRel).refl _]
        exact le_top
      · have hXH : X ≠ H := fun heq ↦ hH_not_used (heq ▸ hX)
        have hsub_id : ϑ_pat.toSubst X = .fvar X := by
          simp [PatternSubst.toSubst_apply, hϑ, singlePatternSubst_apply, hXF]
        have hτ_eq : (ϑ_pat.toSubst X).subst τ₁ = τ X := by
          dsimp only [τ₁]; rw [hsub_id, Term.subst_fvar, ite_eq_right hXH]
        rw [termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel hR.isProximityRel _ _
          (etaLongBetaNorm_congr_term hτ_eq _ _)]
        exact le_top
    refine ⟨ϑ_pat.toSubst, 1, τ₁, hwt.toSubst, hτ₁, rfl, (TNorm.godel.one_right deg₀).symm,
      le_top, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsim_used⟩
    · intro X hX
      rw [PatternSubst.toSubst_apply, hϑ, singlePatternSubst_apply]
      split_ifs
      · rw [projFlexTerm_toTerm_fv, Finset.singleton_subset_iff]
        exact Finset.mem_insert_self _ _
      · simp only [Term.fv_fvar, Finset.singleton_subset_iff]
        exact havoid_sub hX
    · intro X hX
      have hXF : X ≠ F₀ := fun h ↦ hX (h ▸ hF₀_used)
      simp [PatternSubst.toSubst_apply, hϑ, singlePatternSubst_apply, hXF]
    · intro X _
      rw [PatternSubst.toSubst_apply, hϑ, singlePatternSubst_apply]
      split_ifs
      · right; rw [projFlexTerm_toTerm_fv, Finset.singleton_subset_iff]; exact hH_new
      · left; rfl
    · rw [unifDegree_subst_patternSubst TNorm.godel R_A hwt hpat P₀ hτ₁]
      have hge := unifDegree_ge_of_subst_ge hA hR hτ (hwt.toSubst.comp hτ₁)
        (P := P₀.toUnifProb) (d₁ := d) (d₂ := d) ?_ hd_P₀
      · simpa only [min_self] using hge
      · intro e he X hX
        have hX_used : X ∈ used := by
          apply hQ_fv_used
          rw [PatternUnifProb.fv_cons]
          obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
          exact Finset.mem_union_right _ (mem_fv_of_mem_cs he₀ hX)
        have hsymm := (termSim_proximity TNorm.godel hR.isProximityRel
          (hτ X) ((hwt.toSubst.comp hτ₁) X)).2
        have hirrel := termSim_congr_eta TNorm.godel R_A
          (hasType_subst hτ₁ (hwt.toSubst X)) (hτ X)
          ((hwt.toSubst.comp hτ₁) X) (hτ X)
          (subst_comp_assoc_eta hwt.toSubst hτ₁) rfl
        rw [hsymm, ← hirrel]
        exact hsim_used X hX_used
    · intro X hX
      have hXH : X ≠ H := fun heq ↦ hX (heq ▸ Finset.mem_insert_self _ _)
      have hX_used : X ∉ used := fun h ↦ hX (havoid_sub h)
      dsimp only [τ₁]
      rw [ite_eq_right hXH, hτ_none X hX_used]
    · intro X hX
      have hXH : X ≠ H := fun heq ↦ hH_not_used (heq ▸ hX)
      exact ite_eq_right hXH
    · intro X Z hZ
      dsimp only [τ₁] at hZ
      by_cases hXH : X = H
      · rw [ite_eq_left hXH] at hZ
        exact ⟨F₀, hH_fv_sub hZ⟩
      · rw [ite_eq_right hXH] at hZ
        exact ⟨X, hZ⟩
  | @ori _ _ _ _ _ a ss F₀ xs _ hlhs₁ hrhs₁ =>
    refine ⟨idSubst, 1, τ, isWellTypedSubst_id sig, hτ, (comp_idSubst σ₀).symm,
      (TNorm.godel.one_right deg₀).symm, le_top,
      fun X hX ↦ by simp [hX], fun _ _ ↦ rfl, fun _ _ ↦ Or.inl rfl,
      ?_, hτ_none, fun _ _ ↦ rfl, fun X Z hZ ↦ ⟨X, hZ⟩, fun X _ ↦ ?_⟩
    · rw [PatternUnifProb.toUnifProb_cons, unifDegree_cons, TNorm.godel_apply]
      have hsymm := (termSim_proximity TNorm.godel hR.isProximityRel
        (hasType_subst hτ eq₁.toUnifEq.lhs_wt) (hasType_subst hτ eq₁.toUnifEq.rhs_wt)).2
      have hswap_sim :
          termSim TNorm.godel R_A (hasType_subst hτ eq₁.swap.toUnifEq.lhs_wt)
            (hasType_subst hτ eq₁.swap.toUnifEq.rhs_wt) =
          termSim TNorm.godel R_A (hasType_subst hτ eq₁.toUnifEq.lhs_wt)
            (hasType_subst hτ eq₁.toUnifEq.rhs_wt) :=
        (termSim_congr_eta TNorm.godel R_A _ _ _ _ rfl rfl).trans hsymm.symm
      rw [hswap_sim]
      exact le_min hd_eq₁ hd_P₀
    · rw [termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel hR.isProximityRel _ _
        (etaLongBetaNorm_congr_term (by simp) _ _)]
      exact le_top
  | @lf _ _ _ _ _ F₀ xs hlhs₁ hnotmem hve ϑ_pat hwt hpat hϑ =>
    let avoid₀ := used ∪ PatternUnifProb.fv (eq₁ :: P₀)
    let V₀ := insert F₀ eq₁.rhs.toTerm.fv
    have havoid₀_eq : avoid₀ = used := Finset.union_eq_left.mpr hQ_fv_used
    have hV₀_eq : V₀ = eq₁.fv := by
      rw [PatternUnifEq.fv_apply, hlhs₁, nipkowTerm_toTerm_fv_flex, Finset.singleton_union]
    have hsub : V₀ ⊆ avoid₀ := by
      rw [havoid₀_eq, hV₀_eq]
      exact Finset.Subset.trans (by rw [PatternUnifProb.fv_cons]; exact Finset.subset_union_left)
        hQ_fv_used
    have hτ_none' : ∀ X ∉ avoid₀, τ X = .fvar X := fun X hX ↦
      hτ_none X (by rwa [← havoid₀_eq])
    obtain ⟨_, _, _, τ₁, hτ₁, hϑ_fv, hτ₁_none, _, hτ₁_prov, hτ₁_eq, hsim⟩ :=
      varelimsu_complete hA hR hfresh eq₁ F₀ xs avoid₀ ∅ hlhs₁ hnotmem hsub hd_pos hτ hd_eq₁
        hτ_none' (fun _ _ _ _ hm ↦ by simp at hm)
    have hrange := varelimsu_range_spec sig eq₁ F₀ xs avoid₀ hlhs₁ hnotmem hsub hve
    have hsub_avoid : used ⊆ (varelimsu sig [eq₁] idPatternSubst avoid₀).2.2 := by
      rw [← havoid₀_eq]
      exact avoid_subset_varelimsu sig [eq₁] idPatternSubst avoid₀
    have hcomp_congr : ∀ X ∈ used,
        etaLongBetaNorm (hasType_subst hτ₁ (hwt.toSubst X)) =
        etaLongBetaNorm (hasType_subst hτ₁ ((varelimsu_complete hA hR hfresh eq₁ F₀ xs avoid₀ ∅
          hlhs₁ hnotmem hsub hd_pos hτ hd_eq₁ hτ_none'
          (fun _ _ _ _ hm ↦ by simp at hm)).2.1.toSubst X)) := by
      intro X _
      exact etaLongBetaNorm_congr_term (by rw [hϑ]) _ _
    have hsim_used : ∀ X ∈ used,
        d ≤ termSim TNorm.godel R_A (hasType_subst hτ₁ (hwt.toSubst X)) (hτ X) := by
      intro X hX
      have hcongr := termSim_congr_eta TNorm.godel R_A
        (hasType_subst hτ₁ (hwt.toSubst X)) (hτ X) _ (hτ X) (hcomp_congr X hX) rfl
      exact (hsim X (havoid₀_eq ▸ hX)).trans_eq hcongr.symm
    refine ⟨ϑ_pat.toSubst, 1, τ₁, hwt.toSubst, hτ₁, rfl, (TNorm.godel.one_right deg₀).symm,
      le_top, ?_, ?_, ?_, ?_, hτ₁_none, ?_, hτ₁_prov, hsim_used⟩
    · intro X hX
      have h1 := hϑ_fv X (havoid₀_eq ▸ hX)
      rw [PatternSubst.toSubst_apply, hϑ]
      exact h1
    · intro X hX
      have hXV : X ∉ V₀ := fun h ↦ hX (havoid₀_eq ▸ hsub h)
      simp [PatternSubst.toSubst_apply, hϑ, restrictPatternSubst_apply, V₀, hXV]
    · intro X _
      rw [PatternSubst.toSubst_apply]
      cases h1 : ϑ_pat X with
      | none => left; rfl
      | some u =>
        right
        have hran := hrange.2.1 X u (hϑ ▸ h1)
        intro Z hZ
        have hZd := Finset.mem_sdiff.mp (hran hZ)
        exact Finset.mem_sdiff.mpr ⟨hZd.1, fun h ↦ hZd.2 (Finset.mem_union_left _ h)⟩
    · rw [unifDegree_subst_patternSubst TNorm.godel R_A hwt hpat P₀ hτ₁]
      have hge := unifDegree_ge_of_subst_ge hA hR hτ (hwt.toSubst.comp hτ₁)
        (P := P₀.toUnifProb) (d₁ := d) (d₂ := d) ?_ hd_P₀
      · simpa only [min_self] using hge
      · intro e he X hX
        have hX_used : X ∈ used := by
          apply hQ_fv_used
          rw [PatternUnifProb.fv_cons]
          obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
          exact Finset.mem_union_right _ (mem_fv_of_mem_cs he₀ hX)
        have hsymm := (termSim_proximity TNorm.godel hR.isProximityRel
          (hτ X) ((hwt.toSubst.comp hτ₁) X)).2
        have hirrel := termSim_congr_eta TNorm.godel R_A
          (hasType_subst hτ₁ (hwt.toSubst X)) (hτ X)
          ((hwt.toSubst.comp hτ₁) X) (hτ X)
          (subst_comp_assoc_eta hwt.toSubst hτ₁) rfl
        rw [hsymm, ← hirrel]
        exact hsim_used X hX_used
    · intro X hX
      exact hτ₁_eq X (havoid₀_eq ▸ hX)

end UnconditionalStep

/-! ### `StepSUIdemInv`, Repaired Lemma 2, and Literal Lemma 2 Counterexamples -/

section Lemma2Idem

variable {B : Type u} {F : Type v} {V : Type w}

/-- Idempotence invariant on running `StepSU` configurations (implicitly required in Lemma 2 of
`TR-DK-Fuzzy-hopu.tex`, lines 692 and 745):
1. every free variable occurring in `P` is left unmapped (`σ X = .fvar X`);
2. no variable occurring in the range of `σ` is in `dom(σ)` (`σ Y = .fvar Y`). -/
def StepSUIdemInv [DecidableEq V] {sig : Signature B F V} : UnifConfig sig → Prop
  | .fail => True
  | .running P σ _ _ =>
      (∀ X ∈ PatternUnifProb.fv P, σ X = .fvar X) ∧
      (∀ X Y, Y ∈ (σ X).fv → σ Y = .fvar Y)

lemma stepSUIdemInv_iff [DecidableEq V] {sig : Signature B F V}
    (P : PatternUnifProb sig) (σ : Subst B F V) (deg : unitInterval) (used : Finset V) :
    StepSUIdemInv (.running P σ deg used) ↔
      (∀ X ∈ PatternUnifProb.fv P, σ X = .fvar X) ∧
      (∀ X Y, Y ∈ (σ X).fv → σ Y = .fvar Y) :=
  Iff.rfl

/-- `UnifConfig.init eq` satisfies `StepSUIdemInv`. -/
theorem stepSUIdemInv_init [DecidableEq V] {sig : Signature B F V} (eq : PatternUnifEq sig) :
    StepSUIdemInv (UnifConfig.init eq) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Every `StepSU` transition preserves `StepSUIdemInv` alongside `StepSUConfigInv`. -/
theorem stepSUIdemInv_step [DecidableEq V] {sig : Signature B F V} {T : TNorm}
    {R_A : FuzzyRel (HeadAtom F V)} {μ : unitInterval} {hfresh : HasFreshVars sig}
    {V_init : Finset V} {C₁ C₂ : UnifConfig sig}
    (hinv : StepSUConfigInv sig V_init C₁)
    (hidem : StepSUIdemInv C₁)
    (hstep : StepSU sig T R_A μ hfresh C₁ C₂) :
    StepSUIdemInv C₂ := by
  cases hstep with
  | @abs eq P₀ σ deg used τ τ' lhs' rhs' hlhs hrhs _ _ _ _ _ =>
    refine ⟨fun X hX ↦ hidem.1 X ?_, hidem.2⟩
    simpa [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs, hrhs] using hX
  | @dec eq P₀ σ deg used h₁ h₂ ts ss σs δ hr₁ hr₂ hlhs hrhs _ hlen_t hlen_s _ _ _
      hts_wt hss_wt hts_pat hss_pat =>
    refine ⟨fun X hX ↦ hidem.1 X ?_, hidem.2⟩
    rw [PatternUnifProb.fv_eq_lhsVars_union_rhsVars, PatternUnifProb.lhsVars_append,
      PatternUnifProb.rhsVars_append, Finset.mem_union] at hX
    have hmem_fold : ∀ {l : List (NipkowTerm B F V)},
        X ∈ l.foldr (fun a acc ↦ a.toTerm.fv ∪ acc) ∅ →
        ∃ a ∈ l, X ∈ a.toTerm.fv := by
      intro l hl; induction l with
      | nil => simp at hl
      | cons a l ihl =>
        simp only [List.foldr_cons, Finset.mem_union] at hl
        rcases hl with hl | hl
        · exact ⟨a, List.mem_cons_self, hl⟩
        · obtain ⟨b, hb, hXb⟩ := ihl hl; exact ⟨b, List.mem_cons_of_mem _ hb, hXb⟩
    have hsub : ∀ {Q : PatternUnifProb sig},
        (X ∈ Q.lhsVars ∨ X ∈ Q.rhsVars) → X ∈ Q.fv := fun {Q} h ↦ by
      rw [PatternUnifProb.fv_eq_lhsVars_union_rhsVars, Finset.mem_union]
      exact h
    have hdec_mem :
        X ∈ (decSubEqs eq.ctx ts ss σs hlen_t hlen_s hts_wt hss_wt hts_pat hss_pat).fv →
        X ∈ eq.fv := by
      intro hXd
      rw [PatternUnifProb.fv_eq_lhsVars_union_rhsVars] at hXd
      have hfold_mem : ∀ {us : List (NipkowTerm B F V)} (k : ℕ) (hk : k < us.length),
          us[k].toTerm.fv ⊆ us.foldr (fun a acc ↦ a.toTerm.fv ∪ acc) ∅ := by
        intro us k hk Z hZ
        induction us generalizing k with
        | nil => simp at hk
        | cons u us ihu =>
          cases k with
          | zero => simp only [List.foldr_cons, Finset.mem_union]; exact Or.inl hZ
          | succ k =>
            simp only [List.foldr_cons, Finset.mem_union]
            exact Or.inr (ihu k (by simpa using hk) hZ)
      have hmem_ofFn : ∀ {n : ℕ} {f : Fin n → PatternUnifEq sig} {Q : PatternUnifProb sig},
          Q = List.ofFn f → (X ∈ Q.lhsVars ∨ X ∈ Q.rhsVars) →
          ∃ k : Fin n, X ∈ (f k).fv := by
        intro n f Q hQ hmem
        subst hQ
        induction n with
        | zero => simp [lhsVars_nil_cs, rhsVars_nil_cs] at hmem
        | succ n ihn =>
          simp only [List.ofFn_succ, lhsVars_cons_cs, rhsVars_cons_cs, Finset.mem_union] at hmem
          rcases hmem with (h0 | hrest) | (h0 | hrest)
          · exact ⟨0, by rw [PatternUnifEq.fv_apply]; exact Finset.mem_union_left _ h0⟩
          · obtain ⟨k, hk⟩ := ihn (Or.inl hrest); exact ⟨k.succ, hk⟩
          · exact ⟨0, by rw [PatternUnifEq.fv_apply]; exact Finset.mem_union_right _ h0⟩
          · obtain ⟨k, hk⟩ := ihn (Or.inr hrest); exact ⟨k.succ, hk⟩
      obtain ⟨k, hk⟩ := hmem_ofFn (decSubEqs_def_cs eq.ctx ts ss σs hlen_t hlen_s
        hts_wt hss_wt hts_pat hss_pat) (Finset.mem_union.mp hXd)
      rw [PatternUnifEq.fv_apply, hlhs, hrhs, nipkowTerm_toTerm_fv_rigid,
        nipkowTerm_toTerm_fv_rigid, headAtom_fv_eq_empty_of_isRigid hr₁,
        headAtom_fv_eq_empty_of_isRigid hr₂, Finset.empty_union, Finset.empty_union,
        Finset.mem_union]
      rw [PatternUnifEq.fv_apply, Finset.mem_union] at hk
      rcases hk with hL | hR
      · exact Or.inl (hfold_mem k.1 (by omega) hL)
      · exact Or.inr (hfold_mem k.1 (by omega) hR)
    rw [PatternUnifProb.fv_cons, Finset.mem_union]
    rcases hX with hL | hR
    · rcases Finset.mem_union.mp hL with h1 | h2
      · exact Or.inl (hdec_mem (hsub (Or.inl h1)))
      · exact Or.inr (hsub (Or.inl h2))
    · rcases Finset.mem_union.mp hR with h1 | h2
      · exact Or.inl (hdec_mem (hsub (Or.inr h1)))
      · exact Or.inr (hsub (Or.inr h2))
  | @ori eq P₀ σ deg used a ss F₀ xs _ hlhs hrhs =>
    refine ⟨fun X hX ↦ hidem.1 X ?_, hidem.2⟩
    simpa [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply,
      PatternUnifEq.swap_lhs, PatternUnifEq.swap_rhs, Finset.union_comm] using hX
  | @sv eq P₀ σ deg used F₀ xs ys τs δ hlhs hrhs _ _ hlen_xs _ _ ϑ hwt hpat hϑ =>
    let zs := commonPosVars xs ys
    let avoid₀ := used ∪ PatternUnifProb.fv (eq :: P₀)
    let H := (hfresh.freshVar (mkArrow (svTargetTypes δ xs τs hlen_xs zs) (.base δ)) avoid₀).1
    have hH_fresh : H ∉ avoid₀ := (hfresh.freshVar _ avoid₀).2.1
    have hH_not_used : H ∉ used := fun h ↦ hH_fresh (Finset.mem_union_left _ h)
    have hF₀_mem : F₀ ∈ PatternUnifProb.fv (eq :: P₀) := by
      rw [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs, nipkowTerm_toTerm_fv_flex]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    have hH_ne_F₀ : H ≠ F₀ := fun h ↦ hH_fresh (Finset.mem_union_right _ (h ▸ hF₀_mem))
    have hσH : σ H = .fvar H := hinv.2.2.2.1 H hH_not_used
    have hϑH : ϑ.toSubst H = .fvar H := by
      simp [PatternSubst.toSubst_apply, hϑ, singlePatternSubst_apply, hH_ne_F₀]
    have hcomp_H : compSubst σ ϑ.toSubst H = .fvar H := by
      rw [compSubst_apply, hσH, subst_fvar]
      exact hϑH
    refine ⟨?_, ?_⟩
    · intro X hX
      have hX_sub := P₀.fv_subst_subset hwt hpat hX
      rw [hϑ] at hX_sub
      have hX_mem := PatternSubst.fvOn_singlePatternSubst_subset (PatternUnifProb.fv P₀) F₀
        (by rw [projFlexTerm_toTerm_fv]) hX_sub
      rcases Finset.mem_union.mp hX_mem with hP | hXH
      · obtain ⟨hXP, hX_ne_F₀⟩ := Finset.mem_sdiff.mp hP
        rw [Finset.mem_singleton] at hX_ne_F₀
        have hσX := hidem.1 X (by rw [PatternUnifProb.fv_cons]; exact Finset.mem_union_right _ hXP)
        simp [compSubst_apply, hσX, PatternSubst.toSubst_apply, hϑ,
          singlePatternSubst_apply, hX_ne_F₀]
      · rw [Finset.mem_singleton] at hXH; subst hXH; exact hcomp_H
    · intro X Y hY
      rw [compSubst_apply] at hY
      obtain ⟨Z, hZ, hYZ⟩ := Finset.mem_biUnion.mp (fv_subst_subset ϑ.toSubst (σ X) hY)
      rw [PatternSubst.toSubst_apply, hϑ, singlePatternSubst_apply] at hYZ
      split_ifs at hYZ with hZF
      · rw [projFlexTerm_toTerm_fv, Finset.mem_singleton] at hYZ; subst hYZ
        exact hcomp_H
      · simp only [Term.fv_fvar, Finset.mem_singleton] at hYZ; subst hYZ
        have hσY := hidem.2 X Y hZ
        simp [compSubst_apply, hσY, PatternSubst.toSubst_apply, hϑ, singlePatternSubst_apply, hZF]
  | @lf eq P₀ σ deg used F₀ xs hlhs hnotmem hve ϑ hwt hpat hϑ =>
    let V_lf := insert F₀ eq.rhs.toTerm.fv
    let avoid₀ := used ∪ PatternUnifProb.fv (eq :: P₀)
    have hsub : V_lf ⊆ avoid₀ := fun Z hZ ↦ Finset.mem_union_right _ (by
      simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs,
        nipkowTerm_toTerm_fv_flex, V_lf] at hZ ⊢
      exact Finset.mem_union_left _ hZ)
    have hrange := varelimsu_range_spec sig eq F₀ xs avoid₀ hlhs hnotmem hsub hve
    have hfresh_fix : ∀ Y u, ϑ Y = some u → ∀ W ∈ u.toTerm.fv,
        compSubst σ ϑ.toSubst W = .fvar W := by
      intro Y u hu W hW
      have hW_diff := hrange.2.1 Y u (hϑ ▸ hu) hW
      have hW_not_av : W ∉ avoid₀ := (Finset.mem_sdiff.mp hW_diff).2
      have hW_not_used : W ∉ used := fun h ↦ hW_not_av (Finset.mem_union_left _ h)
      have hσW : σ W = .fvar W := hinv.2.2.2.1 W hW_not_used
      have hϑW : ϑ W = none := hϑ.symm ▸ hrange.2.2 Y u (hϑ ▸ hu) W hW
      have hW_not_V : W ∉ V_lf := fun h ↦ hW_not_av (hsub h)
      have hϑW' : ϑ.toSubst W = .fvar W := by
        simp [PatternSubst.toSubst_apply, hϑ, restrictPatternSubst_apply, V_lf, hW_not_V]
      rw [compSubst_apply, hσW, subst_fvar]
      exact hϑW'
    refine ⟨?_, ?_⟩
    · intro X hX
      obtain ⟨Y, hY, hXY⟩ := Finset.mem_biUnion.mp (P₀.fv_subst_subset hwt hpat hX)
      cases h1 : ϑ Y with
      | some u =>
        rw [h1] at hXY
        exact hfresh_fix Y u h1 X hXY
      | none =>
        rw [h1, Finset.mem_singleton] at hXY; subst hXY
        have hσX := hidem.1 X (by rw [PatternUnifProb.fv_cons]; exact Finset.mem_union_right _ hY)
        simp [compSubst_apply, hσX, PatternSubst.toSubst_apply, h1]
    · intro X Y hY
      rw [compSubst_apply] at hY
      obtain ⟨Z, hZ, hYZ⟩ := Finset.mem_biUnion.mp (fv_subst_subset ϑ.toSubst (σ X) hY)
      rw [PatternSubst.toSubst_apply] at hYZ
      cases h1 : ϑ Z with
      | some u =>
        rw [h1] at hYZ
        exact hfresh_fix Z u h1 Y hYZ
      | none =>
        rw [h1, Term.fv_fvar, Finset.mem_singleton] at hYZ; subst hYZ
        have hσY := hidem.2 X Y hZ
        simp [compSubst_apply, hσY, PatternSubst.toSubst_apply, h1]
  | fail _ => trivial

/-- Repaired **Lemma 2** (`\label{lem:completeness:stepsu}`, `TR-DK-Fuzzy-hopu.tex`, lines
610–750) under explicit idempotence of `τ` and `StepSUIdemInv`, with fresh-variable domain
`used₁ \ used`: for every `StepSU` step from `P₀; σ₀; deg₀` (used set `used`), there exist
`deg_step` and `φ₁` supported on `used₁ \ used` whose range is disjoint from `dom(τ)`, such that
`φ₁ ∘ τ` unifies `P₁` with `deg_τ ≤ deg_step ∧ deg_φ₁τ`, and `σ₁ ≼_{R, μ}^{used₁} φ₁ ∘ τ`. -/
theorem stepsu_complete_idem [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    {μ : unitInterval} {hfresh : HasFreshVars sig} {V_init : Finset V}
    {eq₁ : PatternUnifEq sig} {P₀ : PatternUnifProb sig}
    {σ₀ : Subst B F V} {deg₀ : unitInterval} {used : Finset V}
    (hinv : StepSUConfigInv sig V_init (.running (eq₁ :: P₀) σ₀ deg₀ used))
    (hidem_inv : StepSUIdemInv (.running (eq₁ :: P₀) σ₀ deg₀ used))
    (hμ_pos : 0 < μ) (hμdeg : μ ≤ deg₀)
    {τ : Subst B F V} {deg_τ : unitInterval}
    (huni_τ : IsUnifier TNorm.godel R_A μ (PatternUnifProb.toUnifProb (eq₁ :: P₀)) τ deg_τ)
    (hτ_idem : ∀ X Z, Z ∈ (τ X).fv → τ Z = .fvar Z)
    (hτ_none : ∀ X ∉ used, τ X = .fvar X)
    (hmg : MoreGeneral sig TNorm.godel R_A μ used σ₀ τ) :
    ∃ P₁ σ₁ deg₁ used₁,
      StepSU sig TNorm.godel R_A μ hfresh
        (.running (eq₁ :: P₀) σ₀ deg₀ used) (.running P₁ σ₁ deg₁ used₁) ∧
      ∃ (deg_step : unitInterval) (φ₁ : Subst B F V) (deg_φ₁τ : unitInterval),
        IsWellTypedSubst sig φ₁ ∧
        deg₁ = TNorm.godel deg₀ deg_step ∧
        (∀ X, φ₁ X ≠ .fvar X → X ∈ used₁ \ used) ∧
        (∀ X, φ₁ X ≠ .fvar X → ∀ Z ∈ (φ₁ X).fv, τ Z = .fvar Z) ∧
        IsUnifier TNorm.godel R_A μ P₁.toUnifProb (compSubst φ₁ τ) deg_φ₁τ ∧
        deg_τ ≤ TNorm.godel deg_step deg_φ₁τ ∧
        MoreGeneral sig TNorm.godel R_A μ used₁ σ₁ (compSubst φ₁ τ) := by
  obtain ⟨hτ, hdeg_τ, hμ_τ⟩ := huni_τ
  have hdeg_le : deg_τ ≤ unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb (eq₁ :: P₀)) hτ :=
    hdeg_τ.symm.le
  have hdeg_pos : 0 < deg_τ := lt_of_lt_of_le hμ_pos hμ_τ
  obtain ⟨P₁, σ₁, deg₁, used₁, hstep⟩ :=
    exists_stepSU_running_of_sim_pos hA hR hdeg_pos hμ_τ hμdeg hτ hdeg_le
  obtain ⟨ϑ, deg_step, τ₁, hϑ, hτ₁, hσ₁, hdeg₁, hd_step, hϑ_fv, hϑ_outside, hϑ_split, hd_P₁,
    hτ₁_none, hτ₁_used, hτ₁_prov, hsim_used⟩ :=
    stepsu_complete_step hA hR hinv hstep hdeg_pos hτ hdeg_le hτ_none
  let φ₁ : Subst B F V := fun X ↦ if X ∈ used₁ \ used then τ₁ X else .fvar X
  have hφ₁ : IsWellTypedSubst sig φ₁ := fun X ↦ by
    dsimp only [φ₁]; split_ifs
    · exact hτ₁ X
    · exact HasType.fvar
  have hcomp_eq : compSubst φ₁ τ = τ₁ := by
    funext X
    rw [compSubst_apply]
    dsimp only [φ₁]
    by_cases hX_new : X ∈ used₁ \ used
    · rw [ite_eq_left hX_new]
      refine (subst_eq_of_eqOn_fv (σ₂ := idSubst) fun Z hZ ↦ ?_).trans (subst_id _)
      obtain ⟨Y, hZY⟩ := hτ₁_prov X Z hZ
      exact hτ_idem Y Z hZY
    · rw [ite_eq_right hX_new, subst_fvar]
      by_cases hX_used : X ∈ used
      · exact (hτ₁_used X hX_used).symm
      · have hX_not_used₁ : X ∉ used₁ := fun h ↦ hX_new (Finset.mem_sdiff.mpr ⟨h, hX_used⟩)
        rw [hτ_none X hX_used, hτ₁_none X hX_not_used₁]
  have hdeg_φ₁τ : deg_τ ≤ unifDegree TNorm.godel R_A P₁.toUnifProb (hφ₁.comp hτ) := by
    rwa [unifDegree_congr_subst TNorm.godel R_A P₁.toUnifProb (hφ₁.comp hτ) hτ₁ hcomp_eq]
  have hμ_φ₁τ : μ ≤ unifDegree TNorm.godel R_A P₁.toUnifProb (hφ₁.comp hτ) :=
    hμ_τ.trans hdeg_φ₁τ
  obtain ⟨ψ₀, hψ₀, hmg₀⟩ := hmg
  let ψ₁ : Subst B F V := fun X ↦
    if X ∈ used₁ \ used then τ₁ X else if X ∈ used then ψ₀ X else .fvar X
  have hψ₁ : IsWellTypedSubst sig ψ₁ := fun X ↦ by
    dsimp only [ψ₁]; split_ifs
    · exact hτ₁ X
    · exact hψ₀ X
    · exact HasType.fvar
  have hmg₁ : MoreGeneral sig TNorm.godel R_A μ used₁ σ₁ (compSubst φ₁ τ) := by
    refine ⟨ψ₁, hψ₁, fun X hX₁ ↦ ?_⟩
    have h1 : HasType sig [] ((σ₁ X).subst ψ₁) (sig.varType X) :=
      hasType_subst hψ₁ (hσ₁ ▸ hinv.1.comp hϑ X)
    have h2 : HasType sig [] (compSubst φ₁ τ X) (sig.varType X) :=
      (hφ₁.comp hτ) X
    refine ⟨h1, h2, ?_⟩
    change μ ≤ termSim TNorm.godel R_A h1 h2
    have h2_eq : termSim TNorm.godel R_A h1 h2 = termSim TNorm.godel R_A h1 (hτ₁ X) :=
      termSim_congr_eta TNorm.godel R_A h1 h2 h1 (hτ₁ X) rfl
        (etaLongBetaNorm_congr_term (congrFun hcomp_eq X) h2 (hτ₁ X))
    rw [h2_eq]
    by_cases hX_used : X ∈ used
    · have hσ₀_fv : (σ₀ X).fv ⊆ used := hinv.2.2.2.2 X hX_used
      have h1_comp :
          etaLongBetaNorm h1 =
            etaLongBetaNorm (hasType_subst (hϑ.comp hψ₁) (hinv.1 X)) :=
        etaLongBetaNorm_congr_term
          (by rw [hσ₁, compSubst_apply, subst_comp]) h1 (hasType_subst (hϑ.comp hψ₁) (hinv.1 X))
      have hsim_comp :
          μ ≤ termSim TNorm.godel R_A
            (hasType_subst (hϑ.comp hψ₁) (hinv.1 X)) (hasType_subst hψ₀ (hinv.1 X)) := by
        refine termSim_subst_congr_fv hA hR.isProximityRel (hϑ.comp hψ₁) hψ₀ (hinv.1 X)
          fun Y hY ↦ ?_
        have hY_used : Y ∈ used := hσ₀_fv hY
        have hσ₀Y : σ₀ Y = .fvar Y := hidem_inv.2 X Y hY
        obtain ⟨hb1, hb2, hsimY⟩ := hmg₀ Y hY_used
        have hψ₀_τ : μ ≤ termSim TNorm.godel R_A (hψ₀ Y) (hτ Y) := by
          have hc := termSim_congr_eta TNorm.godel R_A hb1 hb2 (hψ₀ Y) (hτ Y)
            (etaLongBetaNorm_congr_term (by rw [hσ₀Y, subst_fvar]) _ _) rfl
          exact hsimY.trans_eq hc
        rcases hϑ_split Y hY_used with hYf | hY_new
        · have hsub_eq : compSubst ϑ ψ₁ Y = ψ₀ Y := by
            simp [compSubst_apply, hYf, ψ₁, hY_used]
          rw [termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel hR.isProximityRel _ _
            (etaLongBetaNorm_congr_term hsub_eq _ _)]
          exact le_top
        · have hsub_eq : (ϑ Y).subst ψ₁ = (ϑ Y).subst τ₁ :=
            subst_eq_of_eqOn_fv fun Z hZ ↦ by
              simp only [ψ₁, ite_eq_left (hY_new hZ)]
          have hL_sim :
              μ ≤ termSim TNorm.godel R_A ((hϑ.comp hψ₁) Y) (hτ Y) := by
            have hcongr := termSim_congr_eta TNorm.godel R_A
              (hasType_subst hτ₁ (hϑ Y)) (hτ Y) ((hϑ.comp hψ₁) Y) (hτ Y)
              (etaLongBetaNorm_congr_term hsub_eq.symm _ _) rfl
            exact (hμ_τ.trans (hsim_used Y hY_used)).trans_eq hcongr
          have hsymm := (termSim_proximity TNorm.godel hR.isProximityRel (hψ₀ Y) (hτ Y)).2
          have htr := (termSim_similarity TNorm.godel hR
            ((hϑ.comp hψ₁) Y) (hτ Y) (hψ₀ Y)).2.2
          rw [TNorm.godel_apply] at htr
          exact (le_min hL_sim (hψ₀_τ.trans_eq hsymm)).trans htr
      obtain ⟨ha1, ha2, hsimX⟩ := hmg₀ X hX_used
      have hτ₁X_eq : τ₁ X = τ X := hτ₁_used X hX_used
      have hmid : μ ≤ termSim TNorm.godel R_A h1 (hasType_subst hψ₀ (hinv.1 X)) :=
        hsim_comp.trans_eq (termSim_congr_eta TNorm.godel R_A _ _ h1 _ h1_comp.symm rfl)
      have hright : μ ≤ termSim TNorm.godel R_A (hasType_subst hψ₀ (hinv.1 X)) (hτ₁ X) :=
        hsimX.trans_eq (termSim_congr_eta TNorm.godel R_A ha1 ha2 _ (hτ₁ X)
          (etaLongBetaNorm_irrel _ _) (etaLongBetaNorm_congr_term hτ₁X_eq.symm _ _))
      have htr := (termSim_similarity TNorm.godel hR h1 (hasType_subst hψ₀ (hinv.1 X)) (hτ₁ X)).2.2
      rw [TNorm.godel_apply] at htr
      exact (le_min hmid hright).trans htr
    · have hX_new : X ∈ used₁ \ used := Finset.mem_sdiff.mpr ⟨hX₁, hX_used⟩
      have hσ₀X : σ₀ X = .fvar X := hinv.2.2.2.1 X hX_used
      have hϑX : ϑ X = .fvar X := hϑ_outside X hX_used
      have hsub_eq : (σ₁ X).subst ψ₁ = τ₁ X := by
        rw [hσ₁, compSubst_apply, hσ₀X, subst_fvar, hϑX]
        dsimp only [ψ₁]
        exact ite_eq_left hX_new
      rw [termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel hR.isProximityRel _ _
        (etaLongBetaNorm_congr_term hsub_eq _ _)]
      exact le_top
  refine ⟨P₁, σ₁, deg₁, used₁, hstep, deg_step, φ₁,
    unifDegree TNorm.godel R_A P₁.toUnifProb (hφ₁.comp hτ), hφ₁, hdeg₁, ?_, ?_,
    ⟨hφ₁.comp hτ, rfl, hμ_φ₁τ⟩, ?_, hmg₁⟩
  · intro X hX
    by_contra hnot
    apply hX
    dsimp only [φ₁]
    exact ite_eq_right hnot
  · intro X hX Z hZ
    have hX_new : X ∈ used₁ \ used := by
      by_contra hnot
      apply hX
      dsimp only [φ₁]
      exact ite_eq_right hnot
    have hφ₁X : φ₁ X = τ₁ X := ite_eq_left hX_new
    rw [hφ₁X] at hZ
    obtain ⟨Y, hZY⟩ := hτ₁_prov X Z hZ
    exact hτ_idem Y Z hZY
  · rw [TNorm.godel_apply]
    exact le_min hd_step hdeg_φ₁τ

end Lemma2Idem

end Papers.arxiv_2507_13208
