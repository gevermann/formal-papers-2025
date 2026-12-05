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

public import Papers.arxiv_2507_13208.NormalSpine

import Mathlib.Tactic

/-!
# Normal-Form Substitutions for Flexible Patterns and Eta-Expanded Variables

This module proves the exact $\eta$-long $\beta$-normal form equations for bound-variable
instantiation (`etaLongBetaNorm_normalTerm_instBVar`), substituted flexible higher-order
patterns (`etaLongBetaNorm_subst_apps_bvar`, `etaLongBetaNorm_subst_flex`), and $\eta$-expanded
flexible terms (`etaExpandFlex_etaLongBetaNorm_eq`, `etaLongBetaNorm_subst_etaExpandFlex`).

## Main declarations

- `etaLongBetaNorm_normalTerm_instBVar`: normal form of `body.instBVar xs` matches
  `(NormalTerm.lams Δ body).toTerm.apps (xs.map Term.bvar)`.
- `etaLongBetaNorm_subst_apps_bvar`, `etaLongBetaNorm_subst_flex`: exact normal form of
  `F₀(x₁, …, xₙ) • τ`.
- `etaExpandFlex_etaLongBetaNorm_eq`, `etaLongBetaNorm_subst_etaExpandFlex`: exact normal form of
  `η(H(x₁, …, xₙ)) • τ`.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 2 and Section 3:
  substitution and $\eta$-expansion identities for higher-order patterns.

## Formalization Notes

None in this module.
-/

universe u v w

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

section NormalTermSubst

variable {B : Type u} {F : Type v} {V : Type w}

private def pushSemVals {Γ : List (SimpleType B)} (ρ : SemEnv B F V Γ) :
    (Δ : List (SimpleType B)) →
    (∀ (k : ℕ) (hk : k < Δ.length), Sem B F V Δ[k]) →
    SemEnv B F V (Δ.reverse ++ Γ)
  | [], _ => ρ
  | τ :: Δ, vs =>
    fun i σ hi ↦
      have hctx : (τ :: Δ).reverse ++ Γ = Δ.reverse ++ (τ :: Γ) := by
        simp [List.append_assoc]
      pushSemVals (SemEnv.cons (vs 0 (Nat.zero_lt_succ _)) ρ) Δ
        (fun k hk ↦ vs (k + 1) (Nat.succ_lt_succ hk)) i σ (hctx ▸ hi)

private lemma pushSemVals_cons_eq {Γ : List (SimpleType B)} (ρ : SemEnv B F V Γ)
    (τ : SimpleType B) (Δ : List (SimpleType B))
    (vs : ∀ (k : ℕ) (hk : k < (τ :: Δ).length), Sem B F V (τ :: Δ)[k])
    (i : ℕ) (σ' : SimpleType B)
    (hi₁ : (Δ.reverse ++ (τ :: Γ))[i]? = some σ')
    (hi₂ : ((τ :: Δ).reverse ++ Γ)[i]? = some σ') :
    pushSemVals (SemEnv.cons (vs 0 (Nat.zero_lt_succ _)) ρ) Δ
        (fun k hk ↦ vs (k + 1) (Nat.succ_lt_succ hk)) i σ' hi₁ =
      pushSemVals ρ (τ :: Δ) vs i σ' hi₂ := by
  have hctx : (τ :: Δ).reverse ++ Γ = Δ.reverse ++ (τ :: Γ) := by simp [List.append_assoc]
  change pushSemVals (SemEnv.cons (vs 0 (Nat.zero_lt_succ _)) ρ) Δ
      (fun k hk ↦ vs (k + 1) (Nat.succ_lt_succ hk)) i σ' hi₁ =
    pushSemVals (SemEnv.cons (vs 0 (Nat.zero_lt_succ _)) ρ) Δ
      (fun k hk ↦ vs (k + 1) (Nat.succ_lt_succ hk)) i σ' (hctx ▸ hi₂)
  rw [Subsingleton.elim hi₁ (hctx ▸ hi₂)]

private lemma eval_weaken_rel {sig : Signature B F V} {Δ Γ : List (SimpleType B)}
    {t : Term B F V} {τ : SimpleType B}
    (h₀ : HasType sig Δ t τ) (h₁ : HasType sig (Δ ++ Γ) t τ)
    {ρ₀ : SemEnv B F V Δ} {ρ₁ : SemEnv B F V (Δ ++ Γ)}
    (hρ : ∀ (i : ℕ) (σ : SimpleType B) (hi₀ : Δ[i]? = some σ) (hi₁ : (Δ ++ Γ)[i]? = some σ),
      RelSem B F V σ (ρ₀ i σ hi₀) (ρ₁ i σ hi₁)) :
    RelSem B F V τ (eval h₀ ρ₀) (eval h₁ ρ₁) := by
  induction h₀ with
  | bvar hi₀ =>
    cases h₁ with
    | bvar hi₁ => rw [eval_bvar, eval_bvar]; exact hρ _ _ hi₀ hi₁
  | fvar =>
    cases h₁; rw [eval_fvar, eval_fvar]; exact relSem_reflect (fun _ ↦ rfl)
  | const =>
    cases h₁; rw [eval_const, eval_const]; exact relSem_reflect (fun _ ↦ rfl)
  | lam hbody₀ ih =>
    cases h₁ with
    | lam hbody₁ =>
      rw [eval_lam hbody₀ ρ₀, eval_lam hbody₁ ρ₁]
      intro a₀ a₁ ha
      refine ih hbody₁ (ρ₁ := SemEnv.cons a₁ ρ₁) fun i σ hi₀ hi₁ ↦ ?_
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi₀ hi₁
        cases hi₀; exact ha
      | succ k => exact hρ k σ (by simpa using hi₀) (by simpa using hi₁)
  | @app _ _ _ τ₁ _ hf₀ ha₀ ihf iha =>
    cases h₁ with
    | @app _ _ _ τ₁' _ hf₁ ha₁ =>
      have hτ : τ₁ = τ₁' := (SimpleType.arrow_inj.mp ((hf₀.weaken (Δ := Γ)).unique hf₁)).1
      subst hτ
      rw [eval_app hf₀ ha₀, eval_app hf₁ ha₁]
      exact ihf hf₁ hρ _ _ (iha ha₁ hρ)

private lemma pushSemVals_relSem {Γ : List (SimpleType B)} (ρ : SemEnv B F V Γ)
    (hρ : ∀ i σ hi, RelSem B F V σ (ρ i σ hi) (ρ i σ hi)) :
    ∀ (Δ : List (SimpleType B)) (vs : ∀ (k : ℕ) (hk : k < Δ.length), Sem B F V Δ[k]),
      (∀ k hk, RelSem B F V Δ[k] (vs k hk) (vs k hk)) →
      ∀ i σ hi, RelSem B F V σ (pushSemVals ρ Δ vs i σ hi) (pushSemVals ρ Δ vs i σ hi)
  | [], _, _, i, σ, hi => hρ i σ hi
  | _τ :: Δ, vs, hvs, i, σ, _hi =>
    pushSemVals_relSem (SemEnv.cons (vs 0 (Nat.zero_lt_succ _)) ρ)
      (RelSemEnv.cons (hvs 0 (Nat.zero_lt_succ _)) hρ) Δ
      (fun k hk ↦ vs (k + 1) (Nat.succ_lt_succ hk))
      (fun k hk ↦ hvs (k + 1) (Nat.succ_lt_succ hk)) i σ _

private lemma eval_lams_apps_gen {sig : Signature B F V} :
    ∀ {Δ : List (SimpleType B)} {ts : List (Term B F V)}
      {Γ₀ Γ : List (SimpleType B)} {body : Term B F V} {τ : SimpleType B}
      {f : Term B F V}
      (hf : HasType sig Γ f (mkArrow Δ τ))
      (hbody : HasType sig (Δ.reverse ++ Γ₀) body τ)
      (hts : List.Forall₂ (HasType sig Γ) ts Δ)
      (ρ : SemEnv B F V Γ) (ρ₀ : SemEnv B F V Γ₀),
      (∀ i σ hi, RelSem B F V σ (ρ i σ hi) (ρ i σ hi)) →
      (∀ i σ hi, RelSem B F V σ (ρ₀ i σ hi) (ρ₀ i σ hi)) →
      RelSem B F V (mkArrow Δ τ) (eval hf ρ) (eval (HasType.lams hbody) ρ₀) →
      RelSem B F V τ
        (eval (HasType.apps hf hts) ρ)
        (eval hbody (pushSemVals ρ₀ Δ fun k hk ↦
          eval ((List.forall₂_iff_get.mp hts).2 k (hts.length_eq.symm ▸ hk) hk) ρ))
  | [], [], _, _, _, _, _, hf, _, .nil, ρ, _, _, _, hfeq => hfeq
  | σ :: Δ, t :: ts, Γ₀, Γ, body, τ, f, hf, hbody, List.Forall₂.cons ht hts,
      ρ, ρ₀, hρ_rel, hρ₀_rel, hfeq => by
    have hbody' : HasType sig (Δ.reverse ++ (σ :: Γ₀)) body τ := by
      simpa [List.append_assoc] using hbody
    have hlam_eq :
        eval (HasType.lams (Δ := σ :: Δ) hbody) ρ₀ =
        eval (HasType.lam (HasType.lams hbody')) ρ₀ :=
      eval_irrel rfl (HasType.lams hbody) (HasType.lam (HasType.lams hbody')) ρ₀
    have hht_rel : RelSem B F V σ (eval ht ρ) (eval ht ρ) := eval_relSem ht hρ_rel
    have hstep : RelSem B F V (mkArrow Δ τ)
        (eval (HasType.app hf ht) ρ)
        (eval (HasType.lams hbody') (SemEnv.cons (eval ht ρ) ρ₀)) := by
      have hf' : HasType sig Γ f (σ ⟹ mkArrow Δ τ) := hf
      rw [eval_app hf' ht]
      rw [hlam_eq, eval_lam] at hfeq
      exact hfeq _ _ hht_rel
    have ih := eval_lams_apps_gen (HasType.app hf ht) hbody' hts ρ (SemEnv.cons (eval ht ρ) ρ₀)
      hρ_rel (RelSemEnv.cons hht_rel hρ₀_rel) hstep
    have hctx : Δ.reverse ++ (σ :: Γ₀) = (σ :: Δ).reverse ++ Γ₀ := by simp [List.append_assoc]
    let vs' : ∀ (k : ℕ) (hk : k < (σ :: Δ).length), Sem B F V (σ :: Δ)[k] :=
      fun k hk ↦ eval ((List.forall₂_iff_get.mp (List.Forall₂.cons ht hts)).2 k
        ((List.forall₂_iff_get.mp (List.Forall₂.cons ht hts)).1 ▸ hk) hk) ρ
    have hrel_body : RelSem B F V τ
        (eval hbody' (pushSemVals (SemEnv.cons (eval ht ρ) ρ₀) Δ fun k hk ↦
          eval ((List.forall₂_iff_get.mp hts).2 k (hts.length_eq.symm ▸ hk) hk) ρ))
        (eval hbody (pushSemVals ρ₀ (σ :: Δ) vs')) := by
      have hcast :
          ∀ (E : List (SimpleType B)) (hE : E = (σ :: Δ).reverse ++ Γ₀)
            (hbody₁ : HasType sig E body τ) (ρ₁ : SemEnv B F V E),
            (∀ i σ' hi, ρ₁ i σ' hi = pushSemVals ρ₀ (σ :: Δ) vs' i σ' (hE ▸ hi)) →
            (∀ i σ' hi, RelSem B F V σ' (ρ₁ i σ' hi) (ρ₁ i σ' hi)) →
            RelSem B F V τ (eval hbody₁ ρ₁) (eval hbody (pushSemVals ρ₀ (σ :: Δ) vs')) := by
        intro E hE hbody₁ ρ₁ heq_ρ hrel_ρ
        subst hE
        rw [eval_irrel rfl hbody₁ hbody ρ₁]
        exact eval_relSem hbody fun i σ' hi ↦ by
          rw [← heq_ρ i σ' hi]; exact hrel_ρ i σ' hi
      refine hcast (Δ.reverse ++ (σ :: Γ₀)) hctx hbody' _ (fun i σ' hi ↦ ?_) ?_
      · exact pushSemVals_cons_eq ρ₀ σ Δ vs' i σ' hi (hctx ▸ hi)
      · exact pushSemVals_relSem (SemEnv.cons (eval ht ρ) ρ₀)
          (RelSemEnv.cons hht_rel hρ₀_rel) Δ _
          (fun k hk ↦ eval_relSem
            ((List.forall₂_iff_get.mp hts).2 k (hts.length_eq.symm ▸ hk) hk) hρ_rel)
    exact relSem_trans ih hrel_body

private lemma pushSemVals_lookup_ge :
    ∀ (Δ : List (SimpleType B)) {Γ : List (SimpleType B)} (ρ : SemEnv B F V Γ)
      (vs : ∀ (k : ℕ) (hk : k < Δ.length), Sem B F V Δ[k])
      (i : ℕ) (hge : Δ.length ≤ i) (σ : SimpleType B) (hi : (Δ.reverse ++ Γ)[i]? = some σ),
      pushSemVals ρ Δ vs i σ hi =
        ρ (i - Δ.length) σ (by
          have hi_rev : Δ.reverse.length ≤ i := by simpa using hge
          rw [List.getElem?_append_right hi_rev, List.length_reverse] at hi
          exact hi)
  | [], _, ρ, _, _, _, _, _ => rfl
  | τ :: Δ, Γ, ρ, vs, i, hge, σ, hi => by
    have hctx : (τ :: Δ).reverse ++ Γ = Δ.reverse ++ (τ :: Γ) := by simp [List.append_assoc]
    have hge' : Δ.length ≤ i := by simp only [List.length_cons] at hge; omega
    have ih := pushSemVals_lookup_ge Δ (SemEnv.cons (vs 0 (Nat.zero_lt_succ _)) ρ)
      (fun k hk ↦ vs (k + 1) (Nat.succ_lt_succ hk)) i hge' σ (hctx ▸ hi)
    have hstep : pushSemVals ρ (τ :: Δ) vs i σ hi =
        pushSemVals (SemEnv.cons (vs 0 (Nat.zero_lt_succ _)) ρ) Δ
          (fun k hk ↦ vs (k + 1) (Nat.succ_lt_succ hk)) i σ (hctx ▸ hi) := rfl
    rw [hstep, ih]
    have hsub : i - Δ.length = (i - (τ :: Δ).length) + 1 := by
      simp only [List.length_cons] at hge ⊢; omega
    have hi_rev : (τ :: Δ).reverse.length ≤ i := by simpa using hge
    have hi' : Γ[i - (τ :: Δ).length]? = some σ := by
      rw [List.getElem?_append_right hi_rev, List.length_reverse] at hi
      exact hi
    have hi_cons : (τ :: Γ)[(i - (τ :: Δ).length) + 1]? = some σ := by simpa using hi'
    rw [semEnv_apply_congr (SemEnv.cons (vs 0 (Nat.zero_lt_succ _)) ρ) hsub _ hi_cons]
    rfl

private lemma sem_get_heq {Δ : List (SimpleType B)}
    (vs : ∀ (k : ℕ) (hk : k < Δ.length), Sem B F V Δ[k])
    {a b : ℕ} (ha : a < Δ.length) (hb : b < Δ.length) (hab : a = b) :
    HEq (vs a ha) (vs b hb) := by
  subst hab
  exact HEq.rfl

private lemma semEnv_cons_zero_heq {Γ : List (SimpleType B)} {τ₀ : SimpleType B}
    (v : Sem B F V τ₀) (ρ : SemEnv B F V Γ)
    (σ : SimpleType B) (hi : (τ₀ :: Γ)[0]? = some σ) :
    HEq (SemEnv.cons v ρ 0 σ hi) v := by
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
  subst hi
  rfl

private lemma pushSemVals_lookup_lt :
    ∀ (Δ : List (SimpleType B)) {Γ : List (SimpleType B)} (ρ : SemEnv B F V Γ)
      (vs : ∀ (k : ℕ) (hk : k < Δ.length), Sem B F V Δ[k])
      (i : ℕ) (hilt : i < Δ.length) (σ : SimpleType B) (hi : (Δ.reverse ++ Γ)[i]? = some σ),
      HEq (pushSemVals ρ Δ vs i σ hi) (vs (Δ.length - 1 - i) (by omega))
  | [], _, _, _, i, hilt, _, _ => absurd hilt (Nat.not_lt_zero _)
  | τ₀ :: Δ, Γ, ρ, vs, i, hilt', σ, hi => by
    let ρ₁ := SemEnv.cons (vs 0 (Nat.zero_lt_succ _)) ρ
    let vs₁ : ∀ (k : ℕ) (hk : k < Δ.length), Sem B F V Δ[k] :=
      fun k hk ↦ vs (k + 1) (Nat.succ_lt_succ hk)
    have hctx : (τ₀ :: Δ).reverse ++ Γ = Δ.reverse ++ (τ₀ :: Γ) := by
      simp [List.append_assoc]
    have hval : pushSemVals ρ (τ₀ :: Δ) vs i σ hi = pushSemVals ρ₁ Δ vs₁ i σ (hctx ▸ hi) := rfl
    rw [hval]
    by_cases hilt : i < Δ.length
    · refine (pushSemVals_lookup_lt Δ ρ₁ vs₁ i hilt σ (hctx ▸ hi)).trans ?_
      have hidx : (τ₀ :: Δ).length - 1 - i = (Δ.length - 1 - i) + 1 := by
        simp only [List.length_cons]; omega
      exact sem_get_heq vs (by omega) (by omega) hidx.symm
    · have heq_i : i = Δ.length := by simp only [List.length_cons] at hilt'; omega
      subst heq_i
      rw [pushSemVals_lookup_ge Δ ρ₁ vs₁ Δ.length le_rfl σ (hctx ▸ hi)]
      have hi' : (τ₀ :: Γ)[Δ.length - Δ.length]? = some σ := by
        have h1 := hctx ▸ hi
        rw [List.getElem?_append_right (by simp), List.length_reverse] at h1
        exact h1
      have hi₀ : (τ₀ :: Γ)[0]? = some σ := by simpa [Nat.sub_self] using hi'
      rw [semEnv_apply_congr ρ₁ (Nat.sub_self Δ.length) _ hi₀]
      have h1 : HEq (ρ₁ 0 σ hi₀) (vs 0 (Nat.zero_lt_succ _)) :=
        semEnv_cons_zero_heq (vs 0 (Nat.zero_lt_succ _)) ρ σ hi₀
      have hidx0 : (τ₀ :: Δ).length - 1 - Δ.length = 0 := by simp
      exact h1.trans (sem_get_heq vs (Nat.zero_lt_succ _) (by omega) hidx0.symm)

/-- Normalization of `body.instBVar xs` agrees with `(NormalTerm.lams Δ body)` applied to
`xs.map Term.bvar` for any target type `τ`. -/
lemma etaLongBetaNorm_normalTerm_instBVar {sig : Signature B F V} {Γ Δ : List (SimpleType B)}
    {xs : List ℕ} (hlen : xs.length = Δ.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (Δ[k]'(hlen ▸ hk)))
    {body : NormalTerm B F V} {τ : SimpleType B}
    (hbody : NormalTerm.WellTyped sig Δ.reverse body τ) :
    body.instBVar xs =
      etaLongBetaNorm (HasType.apps
        (HasType.weaken (Δ := Γ)
          (NormalTerm.WellTyped.lams (Δ := Δ) (Γ := [])
            ((List.append_nil Δ.reverse).symm ▸ hbody)).toTerm_hasType)
        (bvar_forall₂_of_lookup hlen hxs)) := by
  let ρ := idSemEnv B F V Γ
  have hbody_nil : NormalTerm.WellTyped sig (Δ.reverse ++ []) body τ :=
    (List.append_nil Δ.reverse).symm ▸ hbody
  have h1 : eval (hbody.instBVar hlen hxs).toTerm_hasType ρ =
      eval hbody.toTerm_hasType (instSemEnvRev ρ hlen hxs) :=
    eval_normalTerm_instBVar hbody rfl hlen hxs ρ
  have hlams_rel : RelSem B F V (mkArrow Δ τ)
      (eval (HasType.weaken (Δ := Γ) (NormalTerm.WellTyped.lams hbody_nil).toTerm_hasType) ρ)
      (eval (HasType.lams hbody_nil.toTerm_hasType) (SemEnv.empty B F V)) := by
    have hweak := eval_weaken_rel
      (NormalTerm.WellTyped.lams hbody_nil).toTerm_hasType
      (HasType.weaken (Δ := Γ) (NormalTerm.WellTyped.lams hbody_nil).toTerm_hasType)
      (ρ₀ := SemEnv.empty B F V) (ρ₁ := ρ)
      (fun _ _ h _ ↦ by simp at h)
    rw [eval_irrel (NormalTerm.toTerm_lams Δ body)
      (NormalTerm.WellTyped.lams hbody_nil).toTerm_hasType
      (HasType.lams hbody_nil.toTerm_hasType) (SemEnv.empty B F V)] at hweak
    exact relSem_symm hweak
  let hfa : List.Forall₂ (HasType sig Γ) (xs.map Term.bvar) Δ :=
    bvar_forall₂_of_lookup hlen hxs
  let vs : ∀ (k : ℕ) (hk : k < Δ.length), Sem B F V Δ[k] :=
    fun k hk ↦ eval ((List.forall₂_iff_get.mp hfa).2 k (hfa.length_eq.symm ▸ hk) hk) ρ
  have h2_rel := eval_lams_apps_gen
    (HasType.weaken (Δ := Γ) (NormalTerm.WellTyped.lams hbody_nil).toTerm_hasType)
    hbody_nil.toTerm_hasType hfa ρ (SemEnv.empty B F V)
    (fun _ _ _ ↦ relSem_reflect fun _ ↦ rfl) (fun _ _ h ↦ by simp at h) hlams_rel
  have hrel_env :
      ∀ (i : ℕ) (σ : SimpleType B) (hi₁ : Δ.reverse[i]? = some σ)
        (hi₂ : (Δ.reverse ++ [])[i]? = some σ),
      RelSem B F V σ (instSemEnvRev ρ hlen hxs i σ hi₁)
        (pushSemVals (SemEnv.empty B F V) Δ vs i σ hi₂) := by
    intro i σ hi₁ hi₂
    have hilt : i < Δ.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by simpa using Nat.not_lt.mp hge)] at hi₁
      cases hi₁
    have hl := pushSemVals_lookup_lt Δ (SemEnv.empty B F V) vs i hilt σ hi₂
    have hidx : Δ.length - 1 - i = xs.length - 1 - i := by omega
    have hσ : σ = Δ[Δ.length - 1 - i]'(by omega) := by
      rw [List.getElem?_reverse (by simpa using hilt), List.getElem?_eq_getElem (by omega),
        Option.some.injEq] at hi₁
      exact hi₁.symm
    subst hσ
    have heq_val :
        instSemEnvRev ρ hlen hxs i (Δ[Δ.length - 1 - i]'(by omega)) hi₁ =
          vs (Δ.length - 1 - i) (by omega) := by
      dsimp only [vs]
      rw [eval_irrel (by simp) _ (HasType.bvar (hxs (Δ.length - 1 - i) (by omega))) ρ,
        eval_bvar (hxs (Δ.length - 1 - i) (by omega)) ρ, instSemEnvRev_apply]
      have h_inst : NipkowTerm.instIdx xs i = xs[Δ.length - 1 - i]'(by omega) := by
        refine (instIdx_lt xs i (hlen.symm ▸ hilt)).trans ?_
        simp only [hidx]
      exact semEnv_apply_congr ρ h_inst _ (hxs (Δ.length - 1 - i) (by omega))
    have heq_push :
        pushSemVals (SemEnv.empty B F V) Δ vs i (Δ[Δ.length - 1 - i]'(by omega)) hi₂ =
          vs (Δ.length - 1 - i) (by omega) :=
      eq_of_heq hl
    rw [heq_val, heq_push]
    exact eval_relSem _ (fun _ _ _ ↦ relSem_reflect fun _ ↦ rfl)
  have hrel_eval :
      RelSem B F V τ
        (eval hbody.toTerm_hasType (instSemEnvRev ρ hlen hxs))
        (eval hbody_nil.toTerm_hasType (pushSemVals (SemEnv.empty B F V) Δ vs)) := by
    have hcast :
        ∀ (E : List (SimpleType B)) (hE : E = Δ.reverse)
          (hb : HasType sig E body.toTerm τ) (ρ₁ : SemEnv B F V E),
          (∀ i σ (hi₁ : Δ.reverse[i]? = some σ) (hi₂ : E[i]? = some σ),
            RelSem B F V σ (instSemEnvRev ρ hlen hxs i σ hi₁) (ρ₁ i σ hi₂)) →
          RelSem B F V τ (eval hbody.toTerm_hasType (instSemEnvRev ρ hlen hxs))
            (eval hb ρ₁) := by
      intro E hE hb ρ₁ hrel
      subst hE
      rw [eval_irrel rfl hb hbody.toTerm_hasType ρ₁]
      exact eval_relSem hbody.toTerm_hasType fun i σ hi ↦ hrel i σ hi hi
    exact hcast (Δ.reverse ++ []) (List.append_nil _) hbody_nil.toTerm_hasType _
      fun i σ hi₁ hi₂ ↦ hrel_env i σ hi₁ hi₂
  have hrel_final := relSem_trans hrel_eval (relSem_symm h2_rel)
  have hnorm :
      etaLongBetaNorm (hbody.instBVar hlen hxs).toTerm_hasType =
      etaLongBetaNorm (HasType.apps
        (HasType.weaken (Δ := Γ)
          (NormalTerm.WellTyped.lams (Δ := Δ) (Γ := []) hbody_nil).toTerm_hasType)
        hfa) := by
    change reify B F V τ (eval (hbody.instBVar hlen hxs).toTerm_hasType ρ) Γ.length =
      reify B F V τ (eval (HasType.apps
        (HasType.weaken (Δ := Γ)
          (NormalTerm.WellTyped.lams (Δ := Δ) (Γ := []) hbody_nil).toTerm_hasType)
        hfa) ρ) Γ.length
    rw [h1]
    exact hrel_final.reify_eq Γ.length
  exact (etaLongBetaNorm_eq_self (hbody.instBVar hlen hxs)).symm.trans hnorm

/-- Normal form of `(Term.fvar F₀).apps (xs.map Term.bvar)` under substitution `τ` for any target
type `σ`. -/
lemma etaLongBetaNorm_subst_apps_bvar {sig : Signature B F V}
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    {Γ Δ : List (SimpleType B)} {F₀ : V} {σ : SimpleType B}
    (hF : sig.varType F₀ = mkArrow Δ σ)
    {xs : List ℕ} (hlen : xs.length = Δ.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (Δ[k]'(hlen ▸ hk)))
    (happ_wt : HasType sig Γ ((Term.fvar F₀).apps (xs.map Term.bvar)) σ) :
    etaLongBetaNorm (hasType_subst hτ happ_wt) =
      (NormalTerm.stripLams Δ.length (etaLongBetaNorm (hτ F₀))).instBVar xs := by
  classical
  let ntF := etaLongBetaNorm (hτ F₀)
  have hntF_wt : NormalTerm.WellTyped sig [] ntF (mkArrow Δ σ) :=
    hF ▸ etaLongBetaNorm_wellTyped (hτ F₀)
  let bodyF := NormalTerm.stripLams Δ.length ntF
  have hbodyF_wt : NormalTerm.WellTyped sig Δ.reverse bodyF σ := by
    simpa [bodyF] using hntF_wt.stripLams
  have hntF_eq : ntF = NormalTerm.lams Δ bodyF :=
    NormalTerm.WellTyped.eq_lams_stripLams hntF_wt
  let τ' : Subst B F V := fun Y ↦ if Y = F₀ then ntF.toTerm else τ Y
  have hτ' : IsWellTypedSubst sig τ' := fun Y ↦ by
    dsimp only [τ']
    by_cases hY : Y = F₀
    · subst hY
      rw [ite_eq_left rfl]
      exact (etaLongBetaNorm_wellTyped (hτ Y)).toTerm_hasType
    · rw [ite_eq_right hY]
      exact hτ Y
  have hcongr : etaLongBetaNorm (hasType_subst hτ happ_wt) =
      etaLongBetaNorm (hasType_subst hτ' happ_wt) := by
    refine etaLongBetaNorm_subst_congr_fv hτ hτ' happ_wt fun Y _ ↦ ?_
    by_cases hY : Y = F₀
    · subst hY
      have hτ'Y : τ' Y = ntF.toTerm := by simp [τ']
      exact (etaLongBetaNorm_idem (hτ Y)).symm.trans (etaLongBetaNorm_congr_term hτ'Y.symm _ _)
    · have hτ'Y : τ' Y = τ Y := by simp [τ', hY]
      exact etaLongBetaNorm_congr_term hτ'Y.symm _ _
  have hnorm_inst := etaLongBetaNorm_normalTerm_instBVar hlen hxs hbodyF_wt
  have hterm_eq :
      ((Term.fvar F₀).apps (xs.map Term.bvar)).subst τ' =
        (NormalTerm.lams Δ bodyF).toTerm.apps (xs.map Term.bvar) := by
    simp only [subst_apps, subst_fvar, τ', ↓reduceIte, hntF_eq]
    congr 1
    rw [List.map_map]
    exact List.map_congr_left fun _ _ ↦ rfl
  have hirrel := etaLongBetaNorm_congr_term hterm_eq
    (hasType_subst hτ' happ_wt)
    (HasType.apps
      (HasType.weaken (Δ := Γ)
        (NormalTerm.WellTyped.lams (Δ := Δ) (Γ := [])
          ((List.append_nil Δ.reverse).symm ▸ hbodyF_wt)).toTerm_hasType)
      (bvar_forall₂_of_lookup hlen hxs))
  exact hcongr.trans (hirrel.trans hnorm_inst.symm)

/-- Normal form of `(NipkowTerm.flex F₀ xs).toTerm` under substitution `τ`. -/
lemma etaLongBetaNorm_subst_flex {sig : Signature B F V}
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    {Γ : List (SimpleType B)} {F₀ : V} {τs : List (SimpleType B)} {δ : B}
    {xs : List ℕ} (hF : sig.varType F₀ = mkArrow τs (.base δ))
    (hlen : xs.length = τs.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (τs[k]'(hlen ▸ hk)))
    (hwt : NipkowTerm.WellTyped sig Γ (.flex F₀ xs) (.base δ)) :
    etaLongBetaNorm (hasType_subst hτ hwt.toTerm_hasType) =
      (NormalTerm.stripLams τs.length (etaLongBetaNorm (hτ F₀))).instBVar xs := by
  have happ_wt : HasType sig Γ ((Term.fvar F₀).apps (xs.map Term.bvar)) (.base δ) :=
    HasType.apps (hF ▸ HasType.fvar) (bvar_forall₂_of_lookup hlen hxs)
  have hcongr := etaLongBetaNorm_congr_term (by simp)
    (hasType_subst hτ hwt.toTerm_hasType) (hasType_subst hτ happ_wt)
  exact hcongr.trans (etaLongBetaNorm_subst_apps_bvar hτ hF hlen hxs happ_wt)

private def applySemList :
    (Δ : List (SimpleType B)) → {τ₀ : SimpleType B} →
    Sem B F V (mkArrow Δ τ₀) →
    (∀ (k : ℕ) (hk : k < Δ.length), Sem B F V Δ[k]) →
    Sem B F V τ₀
  | [], _, v, _ => v
  | _ :: Δ, _, f, vs =>
    applySemList Δ (f (vs 0 (Nat.zero_lt_succ _)))
      (fun k hk ↦ vs (k + 1) (Nat.succ_lt_succ hk))

private lemma relSem_applySemList {Δ : List (SimpleType B)} {τ₀ : SimpleType B}
    {f g : Sem B F V (mkArrow Δ τ₀)} (hfg : RelSem B F V (mkArrow Δ τ₀) f g)
    (vs₁ vs₂ : ∀ (k : ℕ) (hk : k < Δ.length), Sem B F V Δ[k])
    (hvs : ∀ k hk, RelSem B F V Δ[k] (vs₁ k hk) (vs₂ k hk)) :
    RelSem B F V τ₀ (applySemList Δ f vs₁) (applySemList Δ g vs₂) := by
  induction Δ with
  | nil => exact hfg
  | cons _ Δ ih =>
    exact ih (hfg _ _ (hvs 0 (Nat.zero_lt_succ _)))
      (fun k hk ↦ vs₁ (k + 1) (Nat.succ_lt_succ hk))
      (fun k hk ↦ vs₂ (k + 1) (Nat.succ_lt_succ hk))
      fun k hk ↦ hvs (k + 1) (Nat.succ_lt_succ hk)

private lemma relSem_lams_vs {sig : Signature B F V} :
    ∀ (Δ : List (SimpleType B)) {Γ : List (SimpleType B)} {τ₀ : SimpleType B}
      {body : Term B F V} (hbody : HasType sig (Δ.reverse ++ Γ) body τ₀)
      (ρ : SemEnv B F V Γ) (v : Sem B F V (mkArrow Δ τ₀)),
      RelSem B F V (mkArrow Δ τ₀) v v →
      (∀ (vs : ∀ (k : ℕ) (hk : k < Δ.length), Sem B F V Δ[k]),
        (∀ k hk, RelSem B F V Δ[k] (vs k hk) (vs k hk)) →
        RelSem B F V τ₀ (eval hbody (pushSemVals ρ Δ vs)) (applySemList Δ v vs)) →
      RelSem B F V (mkArrow Δ τ₀) (eval (HasType.lams hbody) ρ) v
  | [], Γ, τ₀, body, hbody, ρ, v, _, hpush => by
    exact hpush (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
      (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
  | σ :: Δ, Γ, τ₀, body, hbody, ρ, v, hv, hpush => by
    have hbody' : HasType sig (Δ.reverse ++ (σ :: Γ)) body τ₀ := by
      simpa [List.append_assoc] using hbody
    have hlam_eq :
        eval (HasType.lams (Δ := σ :: Δ) hbody) ρ =
        eval (HasType.lam (HasType.lams hbody')) ρ :=
      eval_irrel rfl (HasType.lams hbody) (HasType.lam (HasType.lams hbody')) ρ
    rw [hlam_eq, eval_lam (HasType.lams hbody') ρ]
    intro a₁ a₂ ha
    have ha₁_refl : RelSem B F V σ a₁ a₁ := relSem_trans ha (relSem_symm ha)
    have hrel_sub : RelSem B F V (mkArrow Δ τ₀) (eval (HasType.lams hbody') (SemEnv.cons a₁ ρ))
        (v a₁) := by
      refine relSem_lams_vs Δ hbody' (SemEnv.cons a₁ ρ) (v a₁) (hv a₁ a₁ ha₁_refl)
        fun vs hvs ↦ ?_
      let vs' : ∀ (k : ℕ) (hk : k < (σ :: Δ).length), Sem B F V (σ :: Δ)[k] :=
        fun k hk ↦ match k with
        | 0 => a₁
        | k + 1 => vs k (Nat.succ_lt_succ_iff.mp hk)
      have hvs' : ∀ k hk, RelSem B F V (σ :: Δ)[k] (vs' k hk) (vs' k hk) := by
        intro k hk
        cases k with
        | zero => exact ha₁_refl
        | succ k => exact hvs k (Nat.succ_lt_succ_iff.mp hk)
      have hp := hpush vs' hvs'
      have heq_env : ∀ i σ' hi₁ hi₂,
          (pushSemVals (SemEnv.cons a₁ ρ) Δ vs) i σ' hi₁ =
          (pushSemVals ρ (σ :: Δ) vs') i σ' hi₂ :=
        fun i σ' hi₁ hi₂ ↦ pushSemVals_cons_eq ρ σ Δ vs' i σ' hi₁ hi₂
      have hcast : ∀ (E : List (SimpleType B)) (hE : E = (σ :: Δ).reverse ++ Γ)
          (hb : HasType sig E body τ₀) (ρ₁ : SemEnv B F V E),
          (∀ i σ' hi₁, ρ₁ i σ' hi₁ = pushSemVals ρ (σ :: Δ) vs' i σ' (hE ▸ hi₁)) →
          eval hb ρ₁ = eval hbody (pushSemVals ρ (σ :: Δ) vs') := by
        intro E hE hb ρ₁ heq
        subst hE
        rw [eval_irrel rfl hb hbody ρ₁]
        congr 1; funext i σ' hi; exact heq i σ' hi
      have heq_eval := hcast (Δ.reverse ++ (σ :: Γ)) (by simp [List.append_assoc]) hbody'
        (pushSemVals (SemEnv.cons a₁ ρ) Δ vs)
        (fun i σ' hi₁ ↦ heq_env i σ' hi₁ _)
      rw [heq_eval]
      exact hp
    exact relSem_trans hrel_sub (hv a₁ a₂ ha)

private lemma eval_apps_pushSemVals {sig : Signature B F V} :
    ∀ {Δ : List (SimpleType B)} {Γ : List (SimpleType B)} {h : Term B F V} {τ₀ : SimpleType B}
      {ts : List (Term B F V)}
      (hh : HasType sig Γ h (mkArrow Δ τ₀))
      (hts : List.Forall₂ (HasType sig Γ) ts Δ)
      (ρ : SemEnv B F V Γ),
      eval (HasType.apps hh hts) ρ =
        applySemList Δ (eval hh ρ) (fun k hk ↦
          eval ((List.forall₂_iff_get.mp hts).2 k (hts.length_eq.symm ▸ hk) hk) ρ)
  | [], _, _, _, [], hh, .nil, _ => rfl
  | σ :: Δ, _, _, _, t :: ts, hh, List.Forall₂.cons ht hts, ρ => by
    have hstep := eval_apps_pushSemVals (HasType.app hh ht) hts ρ
    change eval (HasType.apps (HasType.app hh ht) hts) ρ = _
    rw [hstep]
    have hh' : HasType sig _ _ (σ ⟹ mkArrow Δ _) := hh
    simp only [applySemList, eval_app hh' ht]
    congr 1

private lemma etaExpandFlex_etaLongBetaNorm_eq {sig : Signature B F V}
    {Γ : List (SimpleType B)} {H : V} {τs : List (SimpleType B)} {σ : SimpleType B}
    (hH : sig.varType H = mkArrow τs σ)
    {xs : List ℕ} (hlen : xs.length = τs.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (τs[k]'(hlen ▸ hk))) :
    etaLongBetaNorm (NipkowTerm.WellTyped.etaExpandFlex hH hlen hxs).toTerm_hasType =
      etaLongBetaNorm (HasType.apps (HasType.weaken (Δ := Γ) (Γ := [])
        (hH ▸ (HasType.fvar : HasType sig [] (.fvar H) (sig.varType H))))
        (bvar_forall₂_of_lookup hlen hxs)) := by
  let Δ := σ.argTypes
  let δ := σ.target
  let r := Δ.length
  let ρ := idSemEnv B F V Γ
  have hσ_eq : mkArrow Δ (.base δ) = σ := mkArrow_argTypes_target σ
  have hH_ty : sig.varType H = mkArrow τs (mkArrow Δ (.base δ)) := by
    simpa [hσ_eq] using hH
  let hfa : List.Forall₂ (HasType sig Γ) (xs.map Term.bvar) τs :=
    bvar_forall₂_of_lookup hlen hxs
  have hH_wt : HasType sig Γ (.fvar H) (mkArrow τs (mkArrow Δ (.base δ))) :=
    hH_ty ▸ HasType.fvar
  let lhs₀ : Term B F V := (Term.fvar H).apps (xs.map Term.bvar)
  have hlhs₀_wt : HasType sig Γ lhs₀ (mkArrow Δ (.base δ)) := HasType.apps hH_wt hfa
  have hρ_rel : RelSemEnv B F V Γ ρ ρ := fun _ _ _ ↦ relSem_reflect fun _ ↦ rfl
  have hv_rel : RelSem B F V (mkArrow Δ (.base δ)) (eval hlhs₀_wt ρ) (eval hlhs₀_wt ρ) :=
    eval_relSem hlhs₀_wt hρ_rel
  let xs' := xs.map (· + r) ++ (List.range r).reverse
  have hH' : sig.varType H = mkArrow (τs ++ Δ) (.base δ) := by
    rw [hH, mkArrow_append, mkArrow_argTypes_target]
  have hlen' : xs'.length = (τs ++ Δ).length := by simp [xs', r, hlen]
  have hxs' : ∀ (k : ℕ) (hk : k < xs'.length),
      (Δ.reverse ++ Γ)[xs'[k]]? = some ((τs ++ Δ)[k]'(hlen' ▸ hk)) := by
    intro k hk
    have hk_add : k < xs.length + r := by simpa [xs', r] using hk
    rcases Nat.lt_or_ge k xs.length with hlt | hge
    · have h1 : xs'[k] = xs[k] + r := by
        dsimp only [xs']; rw [List.getElem_append_left (by simpa using hlt), List.getElem_map]
      have h2 : (τs ++ Δ)[k]'(hlen' ▸ hk) = τs[k]'(hlen ▸ hlt) :=
        List.getElem_append_left (hlen ▸ hlt)
      rw [h1, h2, List.getElem?_append_right (by simp [r])]
      have hsub : xs[k] + r - Δ.reverse.length = xs[k] := by simp [r]
      rw [hsub]; exact hxs k hlt
    · have hk_sub : k - xs.length < r := by omega
      have h1 : xs'[k] = r - 1 - (k - xs.length) := by
        dsimp only [xs']; rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.getElem_reverse, List.getElem_range, List.length_range]
      have h2 : (τs ++ Δ)[k]'(hlen' ▸ hk) = Δ[k - xs.length]'(by omega) := by
        rw [List.getElem_append_right (hlen ▸ hge)]; congr 1; omega
      rw [h1, h2, List.getElem?_append_left (by simp only [List.length_reverse, r]; omega),
        List.getElem?_reverse (by simp only [r]; omega),
        List.getElem?_eq_getElem (by omega)]
      congr 2; simp only [r]; omega
  let hfa' : List.Forall₂ (HasType sig (Δ.reverse ++ Γ)) (xs'.map Term.bvar) (τs ++ Δ) :=
    bvar_forall₂_of_lookup hlen' hxs'
  let body : Term B F V := (Term.fvar H).apps (xs'.map Term.bvar)
  have hbody_wt : HasType sig (Δ.reverse ++ Γ) body (.base δ) :=
    HasType.apps (hH' ▸ HasType.fvar) hfa'
  have hbody_eq : (NipkowTerm.etaExpandFlex H xs σ).toTerm = Term.lams Δ body := by
    simp [NipkowTerm.etaExpandFlex_def, NipkowTerm.toTerm_lams, NipkowTerm.toTerm_flex,
      Δ, r, xs', body]
  have hrel_lams : RelSem B F V (mkArrow Δ (.base δ))
      (eval (HasType.lams hbody_wt) ρ) (eval hlhs₀_wt ρ) := by
    refine relSem_lams_vs Δ hbody_wt ρ (eval hlhs₀_wt ρ) hv_rel fun vs hvs ↦ ?_
    let ρ_ext := pushSemVals ρ Δ vs
    have hfa_xs : List.Forall₂ (HasType sig (Δ.reverse ++ Γ))
        ((xs.map (· + r)).map Term.bvar) τs := by
      rw [List.forall₂_iff_get]; refine ⟨by simp [hlen], fun k hk _ ↦ ?_⟩
      have hk_xs : k < xs.length := by simpa using hk
      simp only [List.get_eq_getElem, List.getElem_map]
      apply HasType.bvar
      rw [List.getElem?_append_right (by simp [r])]
      have hsub : xs[k] + r - Δ.reverse.length = xs[k] := by simp [r]
      rw [hsub]; exact hxs k hk_xs
    have hfa_Δ : List.Forall₂ (HasType sig (Δ.reverse ++ Γ))
        ((List.range r).reverse.map Term.bvar) Δ := by
      rw [List.forall₂_iff_get]; refine ⟨by simp [r], fun k hk _ ↦ ?_⟩
      have hk_Δ : k < Δ.length := by simpa [r] using hk
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_reverse,
        List.getElem_range, List.length_range]
      apply HasType.bvar
      rw [List.getElem?_append_left (by simp only [List.length_reverse, r]; omega),
        List.getElem?_reverse (by simp only [r]; omega),
        List.getElem?_eq_getElem (by omega)]
      congr 2; simp only [r]; omega
    have hbody_split : body = ((Term.fvar H).apps ((xs.map (· + r)).map Term.bvar)).apps
        ((List.range r).reverse.map Term.bvar) := by
      simp [body, xs', List.map_append, Term.apps_append]
    have hH_split : HasType sig (Δ.reverse ++ Γ)
        ((Term.fvar H).apps ((xs.map (· + r)).map Term.bvar)) (mkArrow Δ (.base δ)) :=
      HasType.apps (hH_ty ▸ HasType.fvar) hfa_xs
    have happs_eq := eval_apps_pushSemVals hH_split hfa_Δ ρ_ext
    rw [eval_irrel hbody_split hbody_wt (HasType.apps hH_split hfa_Δ) ρ_ext, happs_eq]
    refine relSem_applySemList ?_ _ _ fun k hk ↦ ?_
    · have heval_H : eval hH_split ρ_ext = eval hlhs₀_wt ρ := by
        rw [eval_apps_pushSemVals (hH_ty ▸ HasType.fvar) hfa_xs ρ_ext,
          eval_apps_pushSemVals hH_wt hfa ρ]
        have heval_fvar : eval (hH_ty ▸ HasType.fvar :
            HasType sig (Δ.reverse ++ Γ) (.fvar H) (mkArrow τs (mkArrow Δ (.base δ)))) ρ_ext =
            eval hH_wt ρ := by
          rw [eval_fvar_eq hH_ty _ ρ_ext, eval_fvar_eq hH_ty _ ρ]
        rw [heval_fvar]
        congr 1
        funext k hk
        have hk_xs : k < xs.length := hlen.symm ▸ hk
        have hlook1 : (Δ.reverse ++ Γ)[xs[k] + r]? = some (τs[k]'(hlen ▸ hk_xs)) := by
          rw [List.getElem?_append_right (by simp [r])]
          have hsub : xs[k] + r - Δ.reverse.length = xs[k] := by simp [r]
          rw [hsub]; exact hxs k hk_xs
        have hlook2 : Γ[xs[k]]? = some (τs[k]'(hlen ▸ hk_xs)) := hxs k hk_xs
        rw [eval_irrel (by simp) _ (HasType.bvar hlook1) ρ_ext,
          eval_irrel (by simp) _ (HasType.bvar hlook2) ρ,
          eval_bvar hlook1 ρ_ext, eval_bvar hlook2 ρ]
        have hge : Δ.length ≤ xs[k] + r := by simp [r]
        have hpush := pushSemVals_lookup_ge Δ ρ vs (xs[k] + r) hge (τs[k]'(hlen ▸ hk_xs)) hlook1
        dsimp only [ρ_ext]
        rw [hpush]
        exact semEnv_apply_congr ρ (by simp [r]) _ hlook2
      rw [heval_H]
      exact hv_rel
    · have hk_r : k < r := hk
      have hlook : (Δ.reverse ++ Γ)[r - 1 - k]? = some (Δ[k]'hk) := by
        rw [List.getElem?_append_left (by simp only [List.length_reverse, r]; omega),
          List.getElem?_reverse (by simp only [r]; omega),
          List.getElem?_eq_getElem (by omega)]
        congr 2; simp only [r]; omega
      rw [eval_irrel (by simp [r]) _ (HasType.bvar hlook) ρ_ext, eval_bvar hlook ρ_ext]
      have hl := pushSemVals_lookup_lt Δ ρ vs (r - 1 - k) (by simp only [r] at hk_r; omega)
        (Δ[k]'hk) hlook
      have hidx : Δ.length - 1 - (r - 1 - k) = k := by simp only [r]; omega
      have heq_v : pushSemVals ρ Δ vs (r - 1 - k) (Δ[k]'hk) hlook = vs k hk :=
        eq_of_heq (hl.trans (sem_get_heq vs (by omega) hk hidx))
      dsimp only [ρ_ext]
      rw [heq_v]
      exact hvs k hk
  have hreify_eq := hrel_lams.reify_eq Γ.length
  have h1 : etaLongBetaNorm (NipkowTerm.WellTyped.etaExpandFlex hH hlen hxs).toTerm_hasType =
      reify B F V (mkArrow Δ (.base δ)) (eval (HasType.lams hbody_wt) ρ) Γ.length := by
    have hcongr := etaLongBetaNorm_congr_term hbody_eq
      (NipkowTerm.WellTyped.etaExpandFlex hH hlen hxs).toTerm_hasType
      (hσ_eq ▸ HasType.lams hbody_wt)
    rw [hcongr]
    have hcast : ∀ (σ' : SimpleType B) (hσ' : σ' = mkArrow Δ (.base δ))
        (ht' : HasType sig Γ (Term.lams Δ body) σ'),
        etaLongBetaNorm ht' =
          reify B F V (mkArrow Δ (.base δ)) (eval (hσ' ▸ ht') ρ) Γ.length := by
      intro σ' hσ' ht'
      subst hσ'
      rfl
    rw [hcast σ hσ_eq.symm (hσ_eq ▸ HasType.lams hbody_wt)]
  have h2 : etaLongBetaNorm (HasType.apps (HasType.weaken (Δ := Γ) (Γ := [])
        (hH ▸ (HasType.fvar : HasType sig [] (.fvar H) (sig.varType H)))) hfa) =
      reify B F V (mkArrow Δ (.base δ)) (eval hlhs₀_wt ρ) Γ.length := by
    have hcast : ∀ (σ' : SimpleType B) (hσ' : σ' = mkArrow Δ (.base δ))
        (ht' : HasType sig Γ ((Term.fvar H).apps (xs.map Term.bvar)) σ'),
        etaLongBetaNorm ht' =
          reify B F V (mkArrow Δ (.base δ)) (eval (hσ' ▸ ht') ρ) Γ.length := by
      intro σ' hσ' ht'
      subst hσ'
      rfl
    rw [hcast σ hσ_eq.symm _]
  rw [h1, h2]
  exact hreify_eq

/-- Normal form of `(NipkowTerm.etaExpandFlex H xs σ).toTerm` under substitution `τ`. -/
lemma etaLongBetaNorm_subst_etaExpandFlex {sig : Signature B F V}
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    {Γ : List (SimpleType B)} {H : V} {τs : List (SimpleType B)} {σ : SimpleType B}
    (hH : sig.varType H = mkArrow τs σ)
    {xs : List ℕ} (hlen : xs.length = τs.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (τs[k]'(hlen ▸ hk))) :
    etaLongBetaNorm (hasType_subst hτ
        (NipkowTerm.WellTyped.etaExpandFlex hH hlen hxs).toTerm_hasType) =
      (NormalTerm.stripLams τs.length (etaLongBetaNorm (hτ H))).instBVar xs := by
  classical
  have heta := etaExpandFlex_etaLongBetaNorm_eq hH hlen hxs
  have happ_wt : HasType sig Γ ((Term.fvar H).apps (xs.map Term.bvar)) σ :=
    HasType.apps (hH ▸ HasType.fvar) (bvar_forall₂_of_lookup hlen hxs)
  have hcongr := etaLongBetaNorm_subst_congr hτ
    (NipkowTerm.WellTyped.etaExpandFlex hH hlen hxs).toTerm_hasType
    (HasType.apps (HasType.weaken (Δ := Γ) (Γ := [])
      (hH ▸ (HasType.fvar : HasType sig [] (.fvar H) (sig.varType H))))
      (bvar_forall₂_of_lookup hlen hxs))
    heta
  have hirrel := etaLongBetaNorm_irrel
    (hasType_subst hτ (HasType.apps (HasType.weaken (Δ := Γ) (Γ := [])
      (hH ▸ (HasType.fvar : HasType sig [] (.fvar H) (sig.varType H))))
      (bvar_forall₂_of_lookup hlen hxs)))
    (hasType_subst hτ happ_wt)
  exact hcongr.trans (hirrel.trans (etaLongBetaNorm_subst_apps_bvar hτ hH hlen hxs happ_wt))

end NormalTermSubst

end Papers.arxiv_2507_13208
