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

public import Papers.arxiv_2507_13208.PatternUnif
public import Papers.arxiv_2507_13208.SubstitutionSim

import Mathlib.Tactic

/-!
# Eta-Long Normalization Compatibility and `instBVar` Semantics

This module establishes basic $\alpha\beta\eta$-compatibility lemmas (`etaLongBetaNorm_compSubst`,
`termSim_eq_one_of_etaLongBetaNorm_eq`, `etaLongBetaNorm_lam`, `bvar_forall₂_of_lookup`,
`NipkowTerm.WellTyped.eq_lams_stripLams`) together with the NbE semantic $\beta$-reduction
equivalence `etaLongBetaNorm_instBVar` relating `NipkowTerm.instBVar xs body` to
`((NipkowTerm.lams Δ body).toTerm).apps (xs.map Term.bvar)`.

## Main declarations

- `termSim_eq_one_of_etaLongBetaNorm_eq`, `etaLongBetaNorm_compSubst`, `etaLongBetaNorm_lam`:
  basic $\alpha\beta\eta$-compatibility results.
- `NipkowTerm.WellTyped.eq_lams_stripLams`, `bvar_forall₂_of_lookup`: Nipkow $\lambda$-spine and
  bound-variable lookup typing lemmas.
- `etaLongBetaNorm_instBVar`: $\eta$-long $\beta$-normalization commutes with `NipkowTerm.instBVar`.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 2: $\alpha\beta\eta$-equivalence and Nipkow pattern
  instantiation.

## Formalization Notes

None in this module.
-/

universe u v w

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

section EtaLongCompatibility

variable {B : Type u} {F : Type v} {V : Type w}

/-- Crisp $\alpha\beta\eta$-equivalence (`t₁↓ = t₂↓`) implies `termSim = 1` for any T-norm and any
proximity relation. -/
theorem termSim_eq_one_of_etaLongBetaNorm_eq [DecidableEq B] (T : TNorm)
    {R_A : FuzzyRel (HeadAtom F V)} (hR : IsProximityRel R_A)
    {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t₁ t₂ : Term B F V} {τ₁ τ₂ : SimpleType B}
    (ht₁ : HasType sig Γ t₁ τ₁) (ht₂ : HasType sig Γ t₂ τ₂)
    (heq : etaLongBetaNorm ht₁ = etaLongBetaNorm ht₂) :
    termSim T R_A ht₁ ht₂ = 1 := by
  change normalTermSim T R_A (etaLongBetaNorm ht₁) (etaLongBetaNorm ht₂) = 1
  rw [heq]
  exact (normalTermSim_proximity T hR).refl _

/-- Substitution composition commutes with $\eta$-long $\beta$-normalization. -/
theorem etaLongBetaNorm_compSubst {sig : Signature B F V}
    {σ₁ σ₂ : Subst B F V} (hσ₁ : IsWellTypedSubst sig σ₁) (hσ₂ : IsWellTypedSubst sig σ₂)
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) :
    etaLongBetaNorm (hasType_subst (hσ₁.comp hσ₂) ht) =
      etaLongBetaNorm (hasType_subst hσ₂ (hasType_subst hσ₁ ht)) :=
  etaLongBetaNorm_congr_term (subst_comp σ₁ σ₂ t) _ _

/-- Normalization commutes with outer $\lambda$-abstraction. -/
theorem etaLongBetaNorm_lam {sig : Signature B F V} {Γ : List (SimpleType B)}
    {τ₁ τ₂ : SimpleType B} {body : Term B F V}
    (hbody : HasType sig (τ₁ :: Γ) body τ₂) :
    etaLongBetaNorm (HasType.lam hbody) = .lam τ₁ (etaLongBetaNorm hbody) := by
  have h1 := etaLongBetaNorm_subst_lam (isWellTypedSubst_id sig) hbody
  have hL : etaLongBetaNorm (HasType.lam hbody) =
      etaLongBetaNorm (hasType_subst (isWellTypedSubst_id sig) (HasType.lam hbody)) :=
    etaLongBetaNorm_congr_term (subst_id _).symm _ _
  have hR : etaLongBetaNorm hbody =
      etaLongBetaNorm (hasType_subst (isWellTypedSubst_id sig) hbody) :=
    etaLongBetaNorm_congr_term (subst_id _).symm _ _
  rw [hL, h1, hR]

/-- Every well-typed `NipkowTerm` of function type `mkArrow τs (.base δ)` is an explicit
`NipkowTerm.lams τs` abstraction (since `.flex` and `.rigid` only occur at base types). -/
lemma NipkowTerm.WellTyped.eq_lams_stripLams {sig : Signature B F V} :
    ∀ {E : List (SimpleType B)} {τs : List (SimpleType B)} {δ : B}
      {u : NipkowTerm B F V},
      NipkowTerm.WellTyped sig E u (mkArrow τs (.base δ)) →
      u = NipkowTerm.lams τs (NipkowTerm.stripLams τs.length u)
  | _, [], _, _, _ => rfl
  | _, τ :: τs, δ, u, hu => by
    cases hu with
    | lam hbody =>
      have ih := NipkowTerm.WellTyped.eq_lams_stripLams hbody
      simp only [List.length_cons, NipkowTerm.stripLams_succ_lam, NipkowTerm.lams_cons]
      exact congrArg (NipkowTerm.lam τ) ih

/-- Typing list for `xs.map Term.bvar` from pointwise context lookup `hxs`. -/
lemma bvar_forall₂_of_lookup {sig : Signature B F V} {Γ Δ : List (SimpleType B)}
    {xs : List ℕ} (hlen : xs.length = Δ.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (Δ[k]'(hlen ▸ hk))) :
    List.Forall₂ (HasType sig Γ) (xs.map Term.bvar) Δ := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [hlen], fun k hk₁ _ ↦ ?_⟩
  have hk_xs : k < xs.length := by simpa using hk₁
  simp only [List.get_eq_getElem, List.getElem_map]
  exact HasType.bvar (hxs k hk_xs)

end EtaLongCompatibility

/-! ### Semantic Evaluation of `NipkowTerm.instBVar` and `lams` Application -/

section InstBVarNormalization

variable {B : Type u} {F : Type v} {V : Type w}

private lemma eval_irrel {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t₁ t₂ : Term B F V} {τ : SimpleType B} (heq : t₁ = t₂)
    (h₁ : HasType sig Γ t₁ τ) (h₂ : HasType sig Γ t₂ τ) (ρ : SemEnv B F V Γ) :
    eval h₁ ρ = eval h₂ ρ := by
  subst heq
  rw [Subsingleton.elim h₁ h₂]

private lemma eval_const_eq {sig : Signature B F V} {Γ : List (SimpleType B)}
    {c : F} {τ : SimpleType B} (hc : sig.constType c = τ)
    (h : HasType sig Γ (.const c) τ) (ρ : SemEnv B F V Γ) :
    eval h ρ = reflect B F V τ (fun _ ↦ .neutral (.const c) []) := by
  subst hc
  rw [eval_irrel rfl h HasType.const ρ, eval_const]

private lemma eval_fvar_eq {sig : Signature B F V} {Γ : List (SimpleType B)}
    {X : V} {τ : SimpleType B} (hX : sig.varType X = τ)
    (h : HasType sig Γ (.fvar X) τ) (ρ : SemEnv B F V Γ) :
    eval h ρ = reflect B F V τ (fun _ ↦ .neutral (.fvar X) []) := by
  subst hX
  rw [eval_irrel rfl h HasType.fvar ρ, eval_fvar]

private lemma semEnv_apply_congr {Γ : List (SimpleType B)} (ρ : SemEnv B F V Γ)
    {i j : ℕ} (hij : i = j) {σ : SimpleType B}
    (hi : Γ[i]? = some σ) (hj : Γ[j]? = some σ) :
    ρ i σ hi = ρ j σ hj := by
  subst hij
  rfl

private lemma relSem_symm {τ : SimpleType B} {x y : Sem B F V τ}
    (hxy : RelSem B F V τ x y) : RelSem B F V τ y x := by
  induction τ with
  | base _ => intro lvl; exact (hxy lvl).symm
  | arrow _ _ ih₁ ih₂ => intro a₁ a₂ ha; exact ih₂ (hxy a₂ a₁ (ih₁ ha))

private lemma relSem_trans {τ : SimpleType B} {x y z : Sem B F V τ}
    (hxy : RelSem B F V τ x y) (hyz : RelSem B F V τ y z) :
    RelSem B F V τ x z := by
  induction τ with
  | base _ => intro lvl; exact (hxy lvl).trans (hyz lvl)
  | arrow _ _ ih₁ ih₂ =>
    intro a₁ a₂ ha
    have ha_refl := ih₁ (relSem_symm ha) ha
    exact ih₂ (hxy a₁ a₂ ha) (hyz a₂ a₂ ha_refl)

private lemma instIdx_lt (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    NipkowTerm.instIdx xs i = xs[xs.length - 1 - i] :=
  dite_eq_left hi

private lemma instIdx_rev_lookup {Γ Δ : List (SimpleType B)} {xs : List ℕ}
    (hlen : xs.length = Δ.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (Δ[k]'(hlen ▸ hk)))
    {i : ℕ} {σ : SimpleType B} (hi : Δ.reverse[i]? = some σ) :
    Γ[NipkowTerm.instIdx xs i]? = some σ := by
  have hi_lt : i < Δ.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by simpa using Nat.not_lt.mp hge)] at hi
    cases hi
  have hi_xs : i < xs.length := hlen ▸ hi_lt
  rw [instIdx_lt xs i hi_xs]
  rw [List.getElem?_reverse (by simpa using hi_lt), List.getElem?_eq_getElem (by omega),
    Option.some.injEq] at hi
  subst hi
  have hidx : Δ.length - 1 - i = xs.length - 1 - i := by omega
  simpa [hidx] using hxs (xs.length - 1 - i) (by omega)

private def instSemEnvRev {Γ Δ : List (SimpleType B)} (ρ : SemEnv B F V Γ) {xs : List ℕ}
    (hlen : xs.length = Δ.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (Δ[k]'(hlen ▸ hk))) :
    SemEnv B F V Δ.reverse :=
  fun _ _ hi ↦ ρ _ _ (instIdx_rev_lookup hlen hxs hi)

private lemma instIdx_cons_zero (xs : List ℕ) :
    NipkowTerm.instIdx (xs.map (· + 1) ++ [0]) 0 = 0 := by
  rw [instIdx_lt (xs.map (· + 1) ++ [0]) 0 (by simp)]
  simp

private lemma instIdx_cons_succ_of_lt {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    NipkowTerm.instIdx (xs.map (· + 1) ++ [0]) (i + 1) = NipkowTerm.instIdx xs i + 1 := by
  rw [instIdx_lt (xs.map (· + 1) ++ [0]) (i + 1) (by simp; omega), instIdx_lt xs i hi]
  have hsub : xs.length - 1 - i < (xs.map (· + 1)).length := by simp; omega
  have hidx : (xs.map (· + 1) ++ [0]).length - 1 - (i + 1) = xs.length - 1 - i := by simp; omega
  simp only [hidx, List.getElem_append_left hsub, List.getElem_map]

private lemma eval_apps_eq {sig : Signature B F V} {Γ₁ Γ₂ : List (SimpleType B)}
    {h₁ h₂ : Term B F V} :
    ∀ {τs : List (SimpleType B)} {δ : B} {ts₁ ts₂ : List (Term B F V)}
      (hh₁ : HasType sig Γ₁ h₁ (mkArrow τs (.base δ)))
      (hh₂ : HasType sig Γ₂ h₂ (mkArrow τs (.base δ)))
      (hts₁ : List.Forall₂ (HasType sig Γ₁) ts₁ τs)
      (hts₂ : List.Forall₂ (HasType sig Γ₂) ts₂ τs)
      {ρ₁ : SemEnv B F V Γ₁} {ρ₂ : SemEnv B F V Γ₂},
      eval hh₁ ρ₁ = eval hh₂ ρ₂ →
      (∀ (k : ℕ) (hk₁ : k < ts₁.length) (hk₂ : k < ts₂.length) (hkτ : k < τs.length),
        eval ((List.forall₂_iff_get.mp hts₁).2 k hk₁ hkτ) ρ₁ =
          eval ((List.forall₂_iff_get.mp hts₂).2 k hk₂ hkτ) ρ₂) →
      eval (HasType.apps hh₁ hts₁) ρ₁ = eval (HasType.apps hh₂ hts₂) ρ₂
  | [], _, _, _, hh₁, hh₂, .nil, .nil, _, _, hhead, _ => hhead
  | _ :: _, _, _ :: _, _ :: _, hh₁, hh₂,
      .cons ht₁ hts₁, .cons ht₂ hts₂, ρ₁, ρ₂, hhead, hargs => by
    have ht₀ : eval ht₁ ρ₁ = eval ht₂ ρ₂ :=
      hargs 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hhead' : eval (HasType.app hh₁ ht₁) ρ₁ = eval (HasType.app hh₂ ht₂) ρ₂ := by
      rw [eval_app hh₁ ht₁, eval_app hh₂ ht₂]
      exact congrArg₂ (fun f a ↦ f a) hhead ht₀
    exact eval_apps_eq (HasType.app hh₁ ht₁) (HasType.app hh₂ ht₂) hts₁ hts₂ hhead'
      fun k hk₁ hk₂ hkτ ↦ hargs (k + 1) (Nat.succ_lt_succ hk₁)
        (Nat.succ_lt_succ hk₂) (Nat.succ_lt_succ hkτ)

private lemma semEnv_cast_apply {E₁ E₂ : List (SimpleType B)} (hE : E₁ = E₂)
    (ρ : SemEnv B F V E₂) (i : ℕ) (σ : SimpleType B) (hi : E₁[i]? = some σ) :
    (hE ▸ ρ) i σ hi = ρ i σ (hE ▸ hi) := by
  subst hE
  rfl

private lemma eval_instBVar {sig : Signature B F V} :
    ∀ {E : List (SimpleType B)} {body : NipkowTerm B F V} {τ : SimpleType B}
      (hbody : NipkowTerm.WellTyped sig E body τ)
      {Γ Δ : List (SimpleType B)} {xs : List ℕ} (hE : E = Δ.reverse)
      (hlen : xs.length = Δ.length)
      (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (Δ[k]'(hlen ▸ hk)))
      (ρ : SemEnv B F V Γ),
      eval ((hE ▸ hbody).instBVar hlen hxs).toTerm_hasType ρ =
        eval hbody.toTerm_hasType (hE ▸ instSemEnvRev ρ hlen hxs) := by
  intro E body τ hbody
  induction hbody with
  | @lam E τ₁ τ₂ body hbody ih =>
    intro Γ Δ xs hE hlen hxs ρ
    subst hE
    let xs' := xs.map (· + 1) ++ [0]
    let Δ' := Δ ++ [τ₁]
    have hE' : τ₁ :: Δ.reverse = Δ'.reverse := by simp [Δ']
    have hlen' : xs'.length = Δ'.length := by simp [xs', Δ', hlen]
    have hxs' : ∀ (k : ℕ) (hk : k < xs'.length),
        (τ₁ :: Γ)[xs'[k]]? = some (Δ'[k]'(hlen' ▸ hk)) := by
      intro k hk
      have hk_add : k < xs.length + 1 := by simpa [xs'] using hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk_add with hlt | heq_k
      · have h1 : xs'[k] = xs[k] + 1 := by
          dsimp only [xs']
          rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
        have h2 : Δ'[k]'(hlen' ▸ hk) = Δ[k]'(hlen ▸ hlt) :=
          List.getElem_append_left (hlen ▸ hlt)
        rw [h1, h2]
        simpa using hxs k hlt
      · subst heq_k
        have h1 : xs'[xs.length] = 0 := by simp [xs']
        have h2 : Δ'[xs.length]'(hlen' ▸ hk) = τ₁ := by simp [Δ', hlen]
        rw [h1, h2]
        rfl
    have hlam_l :
        eval ((NipkowTerm.WellTyped.lam hbody).instBVar hlen hxs).toTerm_hasType ρ =
        fun a ↦ eval ((hE' ▸ hbody).instBVar hlen' hxs').toTerm_hasType (SemEnv.cons a ρ) := by
      have heq_t :
          (NipkowTerm.instBVar xs (.lam τ₁ body)).toTerm =
            Term.lam τ₁ (NipkowTerm.instBVar xs' body).toTerm := by
        dsimp only [xs']
        simp only [NipkowTerm.instBVar_lam, NipkowTerm.toTerm_lam]
      rw [eval_irrel heq_t
          ((NipkowTerm.WellTyped.lam hbody).instBVar hlen hxs).toTerm_hasType
          (HasType.lam ((hE' ▸ hbody).instBVar hlen' hxs').toTerm_hasType) ρ,
        eval_lam]
    have hlam_r :
        eval (NipkowTerm.WellTyped.lam hbody).toTerm_hasType (instSemEnvRev ρ hlen hxs) =
        fun a ↦ eval hbody.toTerm_hasType (SemEnv.cons a (instSemEnvRev ρ hlen hxs)) := by
      rw [eval_irrel (by simp)
          (NipkowTerm.WellTyped.lam hbody).toTerm_hasType
          (HasType.lam hbody.toTerm_hasType) (instSemEnvRev ρ hlen hxs),
        eval_lam]
    rw [hlam_l, hlam_r]
    funext a
    rw [ih hE' hlen' hxs' (SemEnv.cons a ρ)]
    congr 1
    funext i σ hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      change (hE' ▸ instSemEnvRev (SemEnv.cons a ρ) hlen' hxs') 0 τ₁ hi =
        SemEnv.cons a (instSemEnvRev ρ hlen hxs) 0 τ₁ hi
      rw [semEnv_cast_apply hE' (instSemEnvRev (SemEnv.cons a ρ) hlen' hxs') 0 τ₁ hi]
      dsimp only [instSemEnvRev]
      rw [semEnv_apply_congr (SemEnv.cons a ρ) (instIdx_cons_zero xs)
        (instIdx_rev_lookup hlen' hxs' (hE' ▸ hi))
        ((instIdx_cons_zero xs) ▸ instIdx_rev_lookup hlen' hxs' (hE' ▸ hi))]
      rfl
    | succ i =>
      have hi_lt : i < xs.length := by
        have hi' : Δ.reverse[i]? = some σ := by simpa using hi
        by_contra hge
        rw [List.getElem?_eq_none (by simpa [hlen] using Nat.not_lt.mp hge)] at hi'
        cases hi'
      change (hE' ▸ instSemEnvRev (SemEnv.cons a ρ) hlen' hxs') (i + 1) σ hi =
        SemEnv.cons a (instSemEnvRev ρ hlen hxs) (i + 1) σ hi
      rw [semEnv_cast_apply hE' (instSemEnvRev (SemEnv.cons a ρ) hlen' hxs') (i + 1) σ hi]
      dsimp only [instSemEnvRev]
      rw [semEnv_apply_congr (SemEnv.cons a ρ) (instIdx_cons_succ_of_lt hi_lt)
        (instIdx_rev_lookup hlen' hxs' (hE' ▸ hi))
        ((instIdx_cons_succ_of_lt hi_lt) ▸ instIdx_rev_lookup hlen' hxs' (hE' ▸ hi))]
      rfl
  | @rigid E ha τs δ args hr hh hlen_args hargs ih =>
    intro Γ Δ xs hE hlen hxs ρ
    subst hE
    cases ha with
    | bvar j =>
      have hjb : Δ.reverse[j]? = some (mkArrow τs (.base δ)) := hh
      have hts_l : List.Forall₂ (HasType sig Γ)
          ((args.map (NipkowTerm.instBVar xs)).map NipkowTerm.toTerm) τs := by
        rw [List.forall₂_iff_get]
        refine ⟨by simp [hlen_args], fun k hk₁ _ ↦ ?_⟩
        have hk_args : k < args.length := by simpa using hk₁
        simp only [List.get_eq_getElem, List.getElem_map]
        exact ((hargs k hk_args).instBVar hlen hxs).toTerm_hasType
      have hts_r : List.Forall₂ (HasType sig Δ.reverse) (args.map NipkowTerm.toTerm) τs := by
        rw [List.forall₂_iff_get]
        refine ⟨by simp [hlen_args], fun k hk₁ _ ↦ ?_⟩
        have hk_args : k < args.length := by simpa using hk₁
        simp only [List.get_eq_getElem, List.getElem_map]
        exact (hargs k hk_args).toTerm_hasType
      rw [eval_irrel (by simp)
            ((NipkowTerm.WellTyped.rigid hr hh hlen_args hargs).instBVar hlen hxs).toTerm_hasType
            (HasType.apps (HasType.bvar (instIdx_rev_lookup hlen hxs hjb)) hts_l) ρ,
          eval_irrel (by simp)
            (NipkowTerm.WellTyped.rigid hr hh hlen_args hargs).toTerm_hasType
            (HasType.apps (HasType.bvar hjb) hts_r) (instSemEnvRev ρ hlen hxs)]
      refine eval_apps_eq (HasType.bvar (instIdx_rev_lookup hlen hxs hjb))
        (HasType.bvar hjb) hts_l hts_r ?_ ?_
      · rw [eval_bvar (instIdx_rev_lookup hlen hxs hjb) ρ,
          eval_bvar hjb (instSemEnvRev ρ hlen hxs)]
        rfl
      · intro k hk₁ hk₂ hkτ
        have hk_args : k < args.length := by simpa using hk₁
        rw [eval_irrel (by simp) ((List.forall₂_iff_get.mp hts_l).2 k hk₁ hkτ)
              ((hargs k hk_args).instBVar hlen hxs).toTerm_hasType ρ,
            eval_irrel (by simp) ((List.forall₂_iff_get.mp hts_r).2 k hk₂ hkτ)
              (hargs k hk_args).toTerm_hasType (instSemEnvRev ρ hlen hxs)]
        exact ih k hk_args rfl hlen hxs ρ
    | const c =>
      have hc : sig.constType c = mkArrow τs (.base δ) := hh
      have hts_l : List.Forall₂ (HasType sig Γ)
          ((args.map (NipkowTerm.instBVar xs)).map NipkowTerm.toTerm) τs := by
        rw [List.forall₂_iff_get]
        refine ⟨by simp [hlen_args], fun k hk₁ _ ↦ ?_⟩
        have hk_args : k < args.length := by simpa using hk₁
        simp only [List.get_eq_getElem, List.getElem_map]
        exact ((hargs k hk_args).instBVar hlen hxs).toTerm_hasType
      have hts_r : List.Forall₂ (HasType sig Δ.reverse) (args.map NipkowTerm.toTerm) τs := by
        rw [List.forall₂_iff_get]
        refine ⟨by simp [hlen_args], fun k hk₁ _ ↦ ?_⟩
        have hk_args : k < args.length := by simpa using hk₁
        simp only [List.get_eq_getElem, List.getElem_map]
        exact (hargs k hk_args).toTerm_hasType
      rw [eval_irrel (by simp)
            ((NipkowTerm.WellTyped.rigid hr hh hlen_args hargs).instBVar hlen hxs).toTerm_hasType
            (HasType.apps (hc ▸ HasType.const) hts_l) ρ,
          eval_irrel (by simp)
            (NipkowTerm.WellTyped.rigid hr hh hlen_args hargs).toTerm_hasType
            (HasType.apps (hc ▸ HasType.const) hts_r) (instSemEnvRev ρ hlen hxs)]
      refine eval_apps_eq (hc ▸ HasType.const) (hc ▸ HasType.const) hts_l hts_r ?_ ?_
      · rw [eval_const_eq hc _ ρ, eval_const_eq hc _ (instSemEnvRev ρ hlen hxs)]
      · intro k hk₁ hk₂ hkτ
        have hk_args : k < args.length := by simpa using hk₁
        rw [eval_irrel (by simp) ((List.forall₂_iff_get.mp hts_l).2 k hk₁ hkτ)
              ((hargs k hk_args).instBVar hlen hxs).toTerm_hasType ρ,
            eval_irrel (by simp) ((List.forall₂_iff_get.mp hts_r).2 k hk₂ hkτ)
              (hargs k hk_args).toTerm_hasType (instSemEnvRev ρ hlen hxs)]
        exact ih k hk_args rfl hlen hxs ρ
    | fvar _ => exact False.elim hr
  | @flex E X τs δ ys hX hlen_ys hys =>
    intro Γ Δ xs hE hlen hxs ρ
    subst hE
    have hts_l : List.Forall₂ (HasType sig Γ)
        ((ys.map (NipkowTerm.instIdx xs)).map Term.bvar) τs := by
      rw [List.forall₂_iff_get]
      refine ⟨by simp [hlen_ys], fun k hk₁ _ ↦ ?_⟩
      have hk_ys : k < ys.length := by simpa using hk₁
      simp only [List.get_eq_getElem, List.getElem_map]
      exact HasType.bvar (instIdx_rev_lookup hlen hxs (hys k hk_ys))
    have hts_r : List.Forall₂ (HasType sig Δ.reverse) (ys.map Term.bvar) τs := by
      rw [List.forall₂_iff_get]
      refine ⟨by simp [hlen_ys], fun k hk₁ _ ↦ ?_⟩
      have hk_ys : k < ys.length := by simpa using hk₁
      simp only [List.get_eq_getElem, List.getElem_map]
      exact HasType.bvar (hys k hk_ys)
    rw [eval_irrel (by simp)
          ((NipkowTerm.WellTyped.flex hX hlen_ys hys).instBVar hlen hxs).toTerm_hasType
          (HasType.apps (hX ▸ HasType.fvar) hts_l) ρ,
        eval_irrel (by simp)
          (NipkowTerm.WellTyped.flex hX hlen_ys hys).toTerm_hasType
          (HasType.apps (hX ▸ HasType.fvar) hts_r) (instSemEnvRev ρ hlen hxs)]
    refine eval_apps_eq (hX ▸ HasType.fvar) (hX ▸ HasType.fvar) hts_l hts_r ?_ ?_
    · rw [eval_fvar_eq hX _ ρ, eval_fvar_eq hX _ (instSemEnvRev ρ hlen hxs)]
    · intro k hk₁ hk₂ hkτ
      have hk_ys : k < ys.length := by simpa using hk₁
      rw [eval_irrel (by simp) ((List.forall₂_iff_get.mp hts_l).2 k hk₁ hkτ)
            (HasType.bvar (instIdx_rev_lookup hlen hxs (hys k hk_ys))) ρ,
          eval_irrel (by simp) ((List.forall₂_iff_get.mp hts_r).2 k hk₂ hkτ)
            (HasType.bvar (hys k hk_ys)) (instSemEnvRev ρ hlen hxs),
          eval_bvar (instIdx_rev_lookup hlen hxs (hys k hk_ys)) ρ,
          eval_bvar (hys k hk_ys) (instSemEnvRev ρ hlen hxs)]
      rfl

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

private lemma eval_lams_apps {sig : Signature B F V} :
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
    have ih := eval_lams_apps (HasType.app hf ht) hbody' hts ρ (SemEnv.cons (eval ht ρ) ρ₀)
      hρ_rel (RelSemEnv.cons hht_rel hρ₀_rel) hstep
    have hctx : Δ.reverse ++ (σ :: Γ₀) = (σ :: Δ).reverse ++ Γ₀ := by simp [List.append_assoc]
    let vs' : ∀ (k : ℕ) (hk : k < (σ :: Δ).length), Sem B F V (σ :: Δ)[k] :=
      fun k hk ↦ eval ((List.forall₂_iff_get.mp (List.Forall₂.cons ht hts)).2 k
        ((List.Forall₂.cons ht hts).length_eq.symm ▸ hk) hk) ρ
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

/-- Semantic $\beta$-reduction equivalence of `NipkowTerm.instBVar xs body` and
`(NipkowTerm.lams Δ body)` applied to `xs.map Term.bvar`. -/
lemma etaLongBetaNorm_instBVar {sig : Signature B F V} {Γ Δ : List (SimpleType B)}
    {xs : List ℕ} (hlen : xs.length = Δ.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (Δ[k]'(hlen ▸ hk)))
    {body : NipkowTerm B F V} {τ : SimpleType B}
    (hbody : NipkowTerm.WellTyped sig Δ.reverse body τ) :
    etaLongBetaNorm (hbody.instBVar hlen hxs).toTerm_hasType =
      etaLongBetaNorm (HasType.apps
        (HasType.weaken (Δ := Γ)
          (NipkowTerm.WellTyped.lams (Δ := Δ) (Γ := [])
            ((List.append_nil Δ.reverse).symm ▸ hbody)).toTerm_hasType)
        (bvar_forall₂_of_lookup hlen hxs)) := by
  let ρ := idSemEnv B F V Γ
  have hbody_nil : NipkowTerm.WellTyped sig (Δ.reverse ++ []) body τ :=
    (List.append_nil Δ.reverse).symm ▸ hbody
  have h1 : eval (hbody.instBVar hlen hxs).toTerm_hasType ρ =
      eval hbody.toTerm_hasType (instSemEnvRev ρ hlen hxs) :=
    eval_instBVar hbody rfl hlen hxs ρ
  have hlams_rel : RelSem B F V (mkArrow Δ τ)
      (eval (HasType.weaken (Δ := Γ) (NipkowTerm.WellTyped.lams hbody_nil).toTerm_hasType) ρ)
      (eval (HasType.lams hbody_nil.toTerm_hasType) (SemEnv.empty B F V)) := by
    have hweak := eval_weaken_rel
      (NipkowTerm.WellTyped.lams hbody_nil).toTerm_hasType
      (HasType.weaken (Δ := Γ) (NipkowTerm.WellTyped.lams hbody_nil).toTerm_hasType)
      (ρ₀ := SemEnv.empty B F V) (ρ₁ := ρ)
      (fun _ _ h _ ↦ by simp at h)
    rw [eval_irrel (NipkowTerm.toTerm_lams Δ body)
      (NipkowTerm.WellTyped.lams hbody_nil).toTerm_hasType
      (HasType.lams hbody_nil.toTerm_hasType) (SemEnv.empty B F V)] at hweak
    exact relSem_symm hweak
  let hfa : List.Forall₂ (HasType sig Γ) (xs.map Term.bvar) Δ :=
    bvar_forall₂_of_lookup hlen hxs
  let vs : ∀ (k : ℕ) (hk : k < Δ.length), Sem B F V Δ[k] :=
    fun k hk ↦ eval ((List.forall₂_iff_get.mp hfa).2 k (hfa.length_eq.symm ▸ hk) hk) ρ
  have h2_rel := eval_lams_apps
    (HasType.weaken (Δ := Γ) (NipkowTerm.WellTyped.lams hbody_nil).toTerm_hasType)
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
        eval_bvar (hxs (Δ.length - 1 - i) (by omega)) ρ]
      dsimp only [instSemEnvRev]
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
  change reify B F V τ (eval (hbody.instBVar hlen hxs).toTerm_hasType ρ) Γ.length =
    reify B F V τ (eval (HasType.apps
      (HasType.weaken (Δ := Γ)
        (NipkowTerm.WellTyped.lams (Δ := Δ) (Γ := []) hbody_nil).toTerm_hasType)
      hfa) ρ) Γ.length
  rw [h1]
  exact hrel_final.reify_eq Γ.length

end InstBVarNormalization

end Papers.arxiv_2507_13208
